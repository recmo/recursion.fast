// Test endpoint storage on the real unsigned child replay. The remaining
// permutation inputs are distinct test vectors, not a WOTS signature.
use keccak256::{RC, PI, RHO};
const PAGE: usize = 4096;
const STRIDE: usize = 2560;

fn round(a: &mut [u64;25], rc: u64) {
    let c: [u64;5] = std::array::from_fn(|i| (0..5).fold(0, |v,y| v^a[5*y+i]));
    let mut b=[0;25];
    for i in 0..25 {
        b[PI[i]]=(a[i]^c[(i+4)%5]^c[(i+1)%5].rotate_left(1)).rotate_left(RHO[i]);
    }
    for i in 0..25 {
        let y=5*(i/5);
        a[i]=b[i]^(!b[y+(i+1)%5]&b[y+(i+2)%5]);
    }
    a[0]^=rc;
}
fn main(){
    let mut data=vec![b'T'];
    data.extend(std::fs::read(std::env::args().nth(1).unwrap()).unwrap());
    assert_eq!(data.len(),277144);
    let digest=keccak256::hash(&data);
    data.push(1);
    data.resize(2038*136,0);
    *data.last_mut().unwrap()|=128;
    let short=match std::env::args().nth(2).as_deref() {
        None => false,
        Some("97") => true,
        _ => panic!("expected 97 or no layout argument")
    };
    let (rounds, columns, low) = if short {(8,16,12416)} else {(5,8,32768)};
    let mut bank=vec![0u64;columns*low*2];
    let x=(25*STRIDE*24usize.div_ceil(rounds)).div_ceil(PAGE);
    let stream=x+2;
    let bits=stream+7;
    let typed=bits+1;
    let used=typed*PAGE+154331;
    assert!(used<=bank.len());
    let mut a=[0u64;25];
    for row in 0..STRIDE {
        if row<2038 {
            for (i,w) in data[136*row..136*(row+1)].chunks_exact(8).enumerate(){
                a[i]^=u64::from_le_bytes(w.try_into().unwrap());
            }
        } else {
            a=[0;25];
            if row<2488 {
                for i in 0..17 { a[i]=(row*17+i) as u64; }
            }
        }
        let mut reference=a;
        keccak256::keccak_f(&mut reference);
        for (seg,rcs) in RC.chunks(rounds).enumerate(){
            for &rc in rcs {round(&mut a,rc);}
            for i in 0..25 {bank[(25*seg+i)*STRIDE+row]=a[i];}
        }
        assert_eq!(a,reference);
        if row==2037 {assert_eq!(keccak256::digest_of(&a),digest);}
    }
    // Page-aligned regions. Use labels for unprojected inputs.
    let compact=std::fs::read("compact.bin").unwrap();
    assert_eq!(compact.len(),26519*8);
    for (i,w) in compact.chunks_exact(8).enumerate(){
        bank[stream*PAGE+i]=u64::from_le_bytes(w.try_into().unwrap());
    }
    for (start,n) in [(x,450*17),(stream,26519+597),(bits,4096),(typed,154331)] {
        for j in 0..n {
            if start!=stream || j>=26519 {bank[start*PAGE+j]=(start*PAGE+j) as u64;}
        }
    }
    // Two K words per coefficient. Contiguous columns become rows.
    let mut rows=vec![0u64;bank.len()];
    let address=|i:usize| (i/2%low*columns+i/(2*low))*2+i%2;
    let mut seen=vec![false;bank.len()];
    for (i,&word) in bank.iter().enumerate(){
        assert!(!std::mem::replace(&mut seen[address(i)],true));
        rows[address(i)]=word;
    }
    for i in 0..bank.len(){assert_eq!(bank[i],rows[address(i)]);}
    println!("{} permutations, {} words, {} spare",STRIDE,used,bank.len()-used);
}
