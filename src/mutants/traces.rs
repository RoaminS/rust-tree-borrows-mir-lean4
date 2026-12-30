// Executable mutation tests. Stop before any invalid pointer operation.
// Each node here is either the root or its direct child, as in the four traces.
#[derive(Clone, Copy)]
enum Permission {
    Reserved,
    Active,
    Frozen,
    Disabled,
}
use Permission::*;
type Fault = &'static str;
struct Allocation {
    data: Vec<u32>,
    nodes: Vec<(bool, Vec<Permission>)>,
}
impl Allocation {
    fn new(data: Vec<u32>) -> Self {
        Self {
            nodes: vec![(false, vec![Active; data.len()])],
            data,
        }
    }
    fn borrow(&mut self, p: Permission, protected: bool) -> usize {
        self.nodes.push((protected, vec![p; self.data.len()]));
        self.nodes.len() - 1
    }
    fn write(&mut self, tag: usize, k: usize, v: u32) -> Result<(), Fault> {
        if tag >= self.nodes.len() {
            return Err("unknownTag");
        }
        if k >= self.data.len() {
            return Err("outOfBounds");
        }
        let mut next = self.nodes.clone();
        for (t, (protected, ps)) in next.iter_mut().enumerate() {
            ps[k] = match (t == 0 || t == tag, ps[k]) {
                (true, Disabled) => return Err("disabledAccess"),
                (true, Frozen) => return Err("frozenWrite"),
                (true, _) => Active,
                (false, Disabled) => Disabled,
                (false, _) if *protected => return Err("protectorViolation"),
                (false, _) => Disabled,
            };
        }
        self.nodes = next;
        self.data[k] = v;
        Ok(())
    }
}
fn run(id: usize, repair: bool) -> (usize, Fault) {
    let mut a = Allocation::new(if id == 4 { vec![1, 2, 3] } else { vec![10, 20] });
    let writes = match id {
        1 => {
            let x = a.borrow(Reserved, false);
            let y = a.borrow(Reserved, false);
            vec![(x, 0, 1), (y, usize::from(repair), 2), (x, 0, 3)]
        }
        2 => vec![(
            a.borrow(if repair { Reserved } else { Frozen }, false),
            0,
            99,
        )],
        3 => {
            let x = a.borrow(Reserved, true);
            vec![(if repair { x } else { 0 }, 0, 55)]
        }
        4 => vec![(0, if repair { 2 } else { 4 }, 7)],
        _ => unreachable!(),
    };
    for (i, (t, k, v)) in writes.iter().copied().enumerate() {
        if let Err(e) = a.write(t, k, v) {
            return (i + 1, e);
        }
    }
    (writes.len(), "ok")
}
fn main() {
    for id in 1..=4 {
        let (step, error) = run(id, false);
        let (count, control) = run(id, true);
        println!("{id} {step} {error} {count} {control}");
    }
}
