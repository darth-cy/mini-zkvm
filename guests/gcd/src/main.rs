//! Reads (a, b) and commits gcd(a, b) by repeated subtraction, where gcd(a, 0) = gcd(0, a) = a.

#![no_std]
#![no_main]

guest_sdk::entry!(main);

fn main() -> i32 {
    // Missing input words read as 0.
    let mut input = [0; 2];
    guest_sdk::read_input(&mut input);
    let [mut a, mut b] = input;
    while a != 0 && b != 0 {
        if a > b { a -= b } else { b -= a }
    }
    // One of a and b is 0, so a | b is the other.
    guest_sdk::commit(&[a | b]);
    0
}
