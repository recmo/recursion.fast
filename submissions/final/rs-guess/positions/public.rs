//! Public-position transcript for the 22/20, 31/20, 7/6 development shape.
use super::*;

pub fn expand(o: &dyn Oracle, wire: &[u8]) -> Option<(Vec<Digest>, fs6::Trace)> {
    if wire.len()!=59 {return None;}
    let mut draws=Vec::with_capacity(11);
    let mut calls=Vec::with_capacity(9);
    for (level, count) in [7,4].into_iter().enumerate() {
        let mut digest=[0u8;32];
        for i in 0..236 {
            let from=236*level+i;
            let to=if i<172 {i} else {i+20};
            digest[to/8] |= ((wire[from/8]>>(from%8))&1)<<(to%8);
        }
        draws.push(digest);
        for _ in 1..count {
            let next=oracle::ask(o,&digest);
            calls.push((digest.to_vec(),next));
            draws.push(next);
            digest=next;
        }
    }
    Some((draws,calls))
}

pub fn bind_child(o:&dyn Oracle, tr:&fs6::Trace, wire:&[u8]) -> Option<fs6::Trace> {
    let (draws,calls)=expand(o,wire)?;
    for (start,base,n) in [(1151,0,7),(1451,7,4)] {
        for j in 0..n {
            let (q,a)=tr.get(start+j)?;
            if *a!=draws[base+j] || (j>0 && q.as_slice()!=draws[base+j-1]) {return None;}
        }
    }
    Some(calls)
}

pub fn seed(header:&[u8],wire:&[u8])->Vec<u8> {
    assert_eq!(wire.len(),59);
    [b"WHIR-P76-v1".as_slice(), &header[..56],wire].concat()
}

pub fn disclose(tr:&fs6::Trace)->[u8;59] {
    let mut reveal=[0u8;59];
    for (level,start) in [1151,1451].into_iter().enumerate() {
        let d=tr[start].1;
        for i in 0..236 {
            let from=if i<172 {i} else {i+20};
            let to=236*level+i;
            reveal[to/8]|=((d[from/8]>>(from%8))&1)<<(to%8);
        }
    }
    reveal
}
