"""Install the public evaluator into a staged end/ driver."""
from pathlib import Path
import shutil
import ast

here=Path(__file__).resolve().parent
term=Path('end/src/terminal')
def change(name,*pairs):
    path=term/name
    text=path.read_text()
    for a,b in pairs:
        assert text.count(a)==1,(name,a)
        text=text.replace(a,b)
    path.write_text(text)

shutil.copyfile(here/'dynamic.rs',term/'dynamic.rs')
(term/'constants.in').write_text(repr(ast.literal_eval(Path('cw').read_text())))
change('mod.rs',('mod public;', 'mod public;\nmod dynamic;'),
       ('    matrix: &[u8],\n',''),
       ('let reveal=std::fs::read("../../reveal").unwrap();','let reveal=public::disclose(&packet.tr);'),
       ('let mut position_calls=public::bind_child','let (draws,mut position_calls)=public::bind_child'),
       ('let matrix = typed::Matrix::decode(matrix);','''let values=dynamic::Values::new(&draws);
    let matrix=values.matrix("raw.bin");'''),
       ('placement::project(matrix, witness, &mut q)','placement::project(matrix, witness, &mut q, &values)'),
       ('    if draws.concat()!=std::fs::read("../../chains").ok()? {return None;}',''),
       ('typed::Matrix::decode(&std::fs::read("../../public.bin").ok()?)','dynamic::Values::new(&draws).matrix("public.bin")'))
change('public.rs',('wire:&[u8]) -> Option<fs6::Trace>', 'wire:&[u8]) -> Option<(Vec<Digest>,fs6::Trace)>'),
       ('Some(calls)','Some((draws,calls))'))
change('placement.rs',('q: &mut [u64])','q: &mut [u64], values:&super::dynamic::Values)'),
       ('"../../public.keep"','"../../fixture0/public.keep"'),
       ('Matrix::decode(&std::fs::read("../../public.bin").unwrap())','values.matrix("public.bin")'))
change('../main.rs',(',\n        &std::fs::read("../../raw.bin").unwrap()', ''))
