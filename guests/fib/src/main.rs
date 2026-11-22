//! Reads n and commits F(n) mod 2³², where F(0) = 0, F(1) = 1 and F(k + 2) = F(k + 1) + F(k).

#![no_std]
#![no_main]

guest_sdk::entry!(main);

fn main() -> i32 {
    // A missing input word reads as 0.
    let mut n = [0];
    guest_sdk::read_input(&mut n);
    let (mut a, mut b) = (0u32, 1u32);
    for _ in 0..n[0] {
        (a, b) = (b, a.wrapping_add(b));
    }
    guest_sdk::commit(&[a]);
    0
}
