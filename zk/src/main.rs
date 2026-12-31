//! Proves in zero knowledge that a hidden plan is fair, and that no plan cancels more.
//!
//! Who owes whom is fixed in the circuit, the amounts and the plan stay secret, and the total
//! cancelled is public. The three constraints for the prices are `agree_of_split` in the Lean proof.

use ark_bls12_377::{Bls12_377, Fr};
use ark_ff::Zero;
use ark_groth16::Groth16;
use ark_r1cs_std::{alloc::AllocVar, boolean::Boolean, eq::EqGadget, fields::{FieldVar, fp::FpVar}};
use ark_relations::r1cs::{ConstraintSynthesizer, ConstraintSystem, ConstraintSystemRef, SynthesisError};
use ark_snark::SNARK;
use ark_std::rand::{RngCore, SeedableRng, rngs::StdRng};
use quits::{Debt, Plan, check, clear};
use std::time::Instant;

#[derive(Clone)]
struct Clearing {
    parties: usize,
    debts: Vec<Debt>,
    plan: Plan,
    optimal: bool,
}

/// A secret number below `2^bits`.
fn small(cs: &ConstraintSystemRef<Fr>, value: u64, bits: usize) -> Result<FpVar<Fr>, SynthesisError> {
    let bits: Vec<Boolean<Fr>> = (0..bits)
        .map(|i| Boolean::new_witness(cs.clone(), || Ok(value >> i & 1 == 1)))
        .collect::<Result<_, _>>()?;
    Boolean::le_bits_to_fp(&bits)
}

impl ConstraintSynthesizer<Fr> for Clearing {
    fn generate_constraints(self, cs: ConstraintSystemRef<Fr>) -> Result<(), SynthesisError> {
        let total: Fr = self.plan.cut.iter().map(|&k| Fr::from(k)).sum();
        let total = FpVar::new_input(cs.clone(), || Ok(total))?;
        let zero = FpVar::constant(Fr::zero());
        let mut balance = vec![zero.clone(); self.parties];
        let mut sum = zero.clone();
        let prices: Vec<FpVar<Fr>> = self
            .plan
            .prices
            .iter()
            .map(|&p| FpVar::new_witness(cs.clone(), || Ok(Fr::from(p))))
            .collect::<Result<_, _>>()?;

        for (d, &k) in self.debts.iter().zip(&self.plan.cut) {
            // Fair: what is struck out is no more than the debt, and everyone comes out even.
            let cut = small(&cs, k, 64)?;
            let left = small(&cs, d.amount - k, 64)?;
            balance[d.owes] += &cut;
            balance[d.owed] -= &cut;
            sum += &cut;

            if self.optimal {
                // Best: the prices agree with the plan.
                let gap = self.plan.prices[d.owes] - self.plan.prices[d.owed];
                let over = d.weight as i64 - gap;
                let above = small(&cs, over.max(0) as u64, 32)?;
                let below = small(&cs, (-over).max(0) as u64, 32)?;
                let weight = FpVar::constant(Fr::from(d.weight));
                (weight - &prices[d.owes] + &prices[d.owed]).enforce_equal(&(&above - &below))?;
                above.mul_equals(&left, &zero)?;
                below.mul_equals(&cut, &zero)?;
            }
        }
        for b in balance {
            b.enforce_equal(&zero)?;
        }
        sum.enforce_equal(&total)
    }
}

fn main() {
    let mut rng = StdRng::seed_from_u64(1);
    println!("{:>8} {:>8} {:>12} {:>12} {:>10} {:>10}", "parties", "debts", "fair only", "and best", "prove", "verify");
    for (n, m) in [(20, 50), (50, 200), (200, 1000)] {
        let debts: Vec<Debt> = (0..m)
            .map(|_| {
                let a = rng.next_u32() as usize % n;
                let b = (a + 1 + rng.next_u32() as usize % (n - 1)) % n;
                Debt::new(a, b, 1 + rng.next_u64() % 100_000)
            })
            .collect();
        let plan = clear(n, &debts);
        check(n, &debts, &plan.cut, &plan.prices).unwrap();

        let count = |optimal| {
            let cs = ConstraintSystem::new_ref();
            let c = Clearing { parties: n, debts: debts.clone(), plan: plan.clone(), optimal };
            c.generate_constraints(cs.clone()).unwrap();
            assert!(cs.is_satisfied().unwrap());
            cs.finalize();
            cs.num_constraints()
        };
        let (fair, best) = (count(false), count(true));

        // Striking out nothing is just as fair, and the prices have to refuse it.
        let idle = Plan { cut: vec![0; m], prices: plan.prices.clone() };
        let refused = |optimal| {
            let cs = ConstraintSystem::new_ref();
            let c = Clearing { parties: n, debts: debts.clone(), plan: idle.clone(), optimal };
            c.generate_constraints(cs.clone()).unwrap();
            !cs.is_satisfied().unwrap()
        };
        assert!(!refused(false) && refused(true));

        let circuit = Clearing { parties: n, debts: debts.clone(), plan: plan.clone(), optimal: true };
        let (pk, vk) = Groth16::<Bls12_377>::circuit_specific_setup(circuit.clone(), &mut rng).unwrap();
        let start = Instant::now();
        let proof = Groth16::<Bls12_377>::prove(&pk, circuit, &mut rng).unwrap();
        let proving = start.elapsed();
        let total: Fr = plan.cut.iter().map(|&k| Fr::from(k)).sum();
        let start = Instant::now();
        assert!(Groth16::<Bls12_377>::verify(&vk, &[total], &proof).unwrap());
        println!("{n:>8} {m:>8} {fair:>12} {best:>12} {proving:>10.1?} {:>10.1?}", start.elapsed());
    }
}
