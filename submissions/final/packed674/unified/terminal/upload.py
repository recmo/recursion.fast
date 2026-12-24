"""Stage the Yukon upload for the season CPU (v2 + PCLMULQDQ or v4)."""
from pathlib import Path
import shutil
import sys


def stage(src, dst):
    omitted = {"unified-portable.s", "prover-v4p.s"}
    assert all((src / f).is_file() for f in omitted)
    dst.mkdir(parents=True)
    for file in sorted(src.glob("*.s")):
        if file.name in omitted:
            continue
        target = dst / file.name
        if file.name == "prover-v2.s":
            prefix, hook = file.read_text().split('    .pushsection .text.unified_v2_step,')
            assert "jmp unified_step_lvm_unifiedportable" in hook
            assert prefix.count("callq\t.Lunified_v2_step")==1
            target.write_text(prefix.replace("callq\t.Lunified_v2_step",
                                             "callq\tunified_step_lvm_unifiedaccelerated"))
        elif file.name == "dispatch.s":
            text = file.read_text()
            assert text.count("0x00982201") == 2 and ".weak\tlvm_main_v4p" in text
            target.write_text(text.replace("0x00982201", "0x00982203").replace(
                "x86-64-v2", "x86-64-v2 + PCLMULQDQ"))
        else:
            shutil.copyfile(file, target)


if __name__ == "__main__":
    stage(Path(sys.argv[1]), Path(sys.argv[2]))
