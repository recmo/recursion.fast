//! Column-major permutation of the exact pairs read by the specialized stack.
include!("bridge_shared.rs");
const TYPED:usize=154601;
fn map() -> &'static [usize] {
    static INDEX:std::sync::OnceLock<Vec<usize>>=std::sync::OnceLock::new();
    INDEX.get_or_init(||{
        let mut v=vec![];
        let mut range=|start:usize,len:usize|{
            v.extend(start/2..(start+len).div_ceil(2));
        };
        range(0,150*stack::ROWS);
        range(stack::moved(0).unwrap(),TYPED);
        range(stack::STREAM,34643+597);
        for lane in 0..17 {range(stack::x_cell(0,lane),449);}
        range(stack::BIT,stack::PAGE/2);
        assert!(v.len()<=144*2048);
        v
    })
}
fn padding(i:usize)->bool {i%16>=12 || (i%16)*LOW[0]+i/16>=map().len()}
fn physical(i:usize)->usize {map()[(i%16)*LOW[0]+i/16]}
pub fn supported()->Vec<bool>{
    let mut used=vec![false;1<<19];
    for i in 0..16*LOW[0] {
        if !padding(i){assert!(!std::mem::replace(&mut used[physical(i)],true));}
    }
    assert_eq!(used.iter().filter(|v|**v).count(), map().len());
    used
}
