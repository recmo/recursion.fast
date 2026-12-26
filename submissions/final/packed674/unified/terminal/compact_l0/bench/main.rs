use fs6::{Digest, Oracle, codec, oracle};
use primitives::field::{F64, F128 as E};
use r3core::open6::balanced::{self as b, reader::dot};
use std::time::Instant;

mod domain;
mod profile;
use profile::{LEVELS, N, QUERY_BITS, ROW};

mod tree {
    include!("tree.rs");
    include!("bench.rs");
}

fn main() {
    tree::bench();
}
