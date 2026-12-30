mod tb_primitives;
use std::io::{self, BufRead};
use tb_primitives::*;

fn main() {
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut fields = line.split_whitespace();
        let mid: usize = fields.next().unwrap().parse().unwrap();
        let i: usize = fields.next().unwrap().parse().unwrap();
        let j: usize = fields.next().unwrap().parse().unwrap();
        let v: u32 = fields.next().unwrap().parse().unwrap();
        let a: Vec<u32> = fields.map(|s| s.parse().unwrap()).collect();
        let mut split = a.clone();
        let mut out: Vec<i64> = vec![];
        if let Some((l, r)) = vc_split_at_mut(&mut split, mid) {
            out.extend([l.len() as i64, r.len() as i64]);
            out.extend(l.iter().chain(r.iter()).copied().map(i64::from));
            for x in l {
                *x ^= 1;
            }
            for x in r {
                *x ^= 2;
            }
        } else {
            out.push(-1);
        }
        out.extend(split.into_iter().map(i64::from));
        let mut swapped = a.clone();
        out.push(i64::from(vc_swap_indices(&mut swapped, i, j)));
        out.extend(swapped.into_iter().map(i64::from));
        let cell = VcMyCell::new(!v);
        out.push(cell.set_and_get(v).into());
        let mut backing = vec![0; a.len()];
        if let Some(mut ring) = VcRingCursor::from_slice(&mut backing) {
            assert_eq!(ring.pop(), None);
            for &x in &a {
                assert!(ring.push(x));
            }
            assert!(!ring.push(v));
            out.push(ring.pop().unwrap().into());
            assert!(ring.push(v));
            while let Some(x) = ring.pop() {
                out.push(x.into());
            }
        } else {
            out.push(-1);
        }
        println!(
            "{}",
            out.iter().map(i64::to_string).collect::<Vec<_>>().join(" ")
        );
    }
}
