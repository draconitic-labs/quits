//! The engine for the page. Text goes in, JSON comes out.

use quits::{circles, clear, next, text};
use std::cell::RefCell;
use std::fmt::Write;

thread_local! {
    static OUT: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
}

/// Room for `len` bytes of input. The other calls take it back.
#[unsafe(no_mangle)]
pub extern "C" fn room(len: usize) -> *mut u8 {
    Box::into_raw(vec![0u8; len].into_boxed_slice()) as *mut u8
}

/// The length of the last answer.
#[unsafe(no_mangle)]
pub extern "C" fn length() -> usize {
    OUT.with_borrow(|o| o.len())
}

/// # Safety
/// `at` and `len` come from one call to `room`.
unsafe fn answer(at: *mut u8, len: usize, f: fn(&str) -> String) -> *const u8 {
    let input = unsafe { Box::from_raw(std::ptr::slice_from_raw_parts_mut(at, len)) };
    let out = f(&String::from_utf8_lossy(&input)).into_bytes();
    OUT.with_borrow_mut(|o| {
        *o = out;
        o.as_ptr()
    })
}

/// # Safety
/// `at` and `len` come from one call to `room`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn solve(at: *mut u8, len: usize) -> *const u8 {
    unsafe { answer(at, len, solved) }
}

/// # Safety
/// `at` and `len` come from one call to `room`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn proof(at: *mut u8, len: usize) -> *const u8 {
    unsafe { answer(at, len, proved) }
}

/// # Safety
/// `at` and `len` come from one call to `room`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn swap(at: *mut u8, len: usize) -> *const u8 {
    unsafe { answer(at, len, swapped) }
}

/// # Safety
/// `at` and `len` come from one call to `room`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn swap_proof(at: *mut u8, len: usize) -> *const u8 {
    unsafe { answer(at, len, swap_proved) }
}

fn quote(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out += "\\\"",
            '\\' => out += "\\\\",
            c if (c as u32) < 32 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn list<T>(items: impl IntoIterator<Item = T>, f: impl Fn(T) -> String) -> String {
    let all: Vec<String> = items.into_iter().map(f).collect();
    format!("[{}]", all.join(","))
}

/// Amounts are sent as text, because JavaScript rounds large numbers.
fn solved(input: &str) -> String {
    let led = match text::debts(input) {
        Ok(led) => led,
        Err(why) => return format!("{{\"error\":{}}}", quote(&why)),
    };
    let n = led.names.len();
    let plan = clear(n, &led.debts);
    let rings = circles(n, &led.debts, &plan.cut);
    // It searches from every party, so a large ledger would keep the page waiting.
    let more = if n * led.debts.len() < 2_000_000 { next(n, &led.debts, &plan, 40) } else { Vec::new() };
    format!(
        "{{\"places\":{},\"names\":{},\"debts\":{},\"prices\":{},\"circles\":{},\"next\":{}}}",
        led.places,
        list(&led.names, |s| quote(s)),
        list(led.debts.iter().zip(&plan.cut), |(d, k)| {
            format!("[{},{},\"{}\",\"{k}\"]", d.owes, d.owed, d.amount)
        }),
        list(&plan.prices, |p| p.to_string()),
        list(&rings, |r| {
            format!("[\"{}\",{}]", r.amount, list(&r.debts, |i| i.to_string()))
        }),
        list(&more, |m| format!("[{},{},{}]", m.owes, m.owed, m.gain)),
    )
}

fn proved(input: &str) -> String {
    match text::debts(input) {
        Ok(led) => {
            let plan = clear(led.names.len(), &led.debts);
            text::proof(led.names.len(), &led.debts, &plan)
        }
        Err(why) => why,
    }
}

/// Each wish is `[item, thing wished for, place in the list, 1 if it comes true]`.
fn swapped(input: &str) -> String {
    let w = match text::swaps(input) {
        Ok(w) => w,
        Err(why) => return format!("{{\"error\":{}}}", quote(&why)),
    };
    let debts = w.debts();
    let (plan, rings) = w.plan(&debts);
    let sure = quits::check(2 * w.items.len(), &debts, &plan.cut, &plan.prices).is_ok();
    format!(
        "{{\"sure\":{sure},\"items\":{},\"wishes\":{},\"circles\":{},\"unknown\":{}}}",
        list(&w.items, |(who, item)| format!("[{},{}]", quote(who), quote(item))),
        list(w.wishes.iter().zip(&plan.cut[w.items.len()..]), |((i, j, k), cut)| {
            format!("[{i},{j},{k},{cut}]")
        }),
        list(&rings, |r| list(r, |i| i.to_string())),
        list(&w.unknown, |s| quote(s)),
    )
}

fn swap_proved(input: &str) -> String {
    match text::swaps(input) {
        Ok(w) => {
            let debts = w.debts();
            text::proof(2 * w.items.len(), &debts, &w.plan(&debts).0)
        }
        Err(why) => why,
    }
}
