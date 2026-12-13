"""Build the paper and its standalone, reproducible LaTeX archive."""
import argparse
from io import BytesIO
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "paper"
SOURCE = PAPER / "normalization.tex"
EPOCH = "1797120000"
BUILD = f"""One-redex tests and changing inputs in pure type systems
Marcus Henglein

Unpack the archive. In the extracted directory, run with Tectonic 0.17.0

SOURCE_DATE_EPOCH={EPOCH} tectonic -Z deterministic-mode {SOURCE.name}

The bibliography is included in the LaTeX file. The first run may download
TeX packages. The output is normalization.pdf.
"""


def source_package():
    stream = BytesIO()
    with ZipFile(stream, "w") as archive:
        for name, content in [(SOURCE.name, SOURCE.read_bytes()),
                              ("BUILD.txt", BUILD.encode()),
                              ("LICENSE", (ROOT / "LICENSE").read_bytes())]:
            # Fixed metadata and stored entries make bytes independent of local times and zlib.
            info = ZipInfo(name, date_time=(2026, 12, 13, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            archive.writestr(info, content)
    return stream.getvalue()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify published files without changing them")
    args = parser.parse_args()
    if subprocess.check_output(["tectonic", "--version"], text=True).strip() != "Tectonic 0.17.0":
        raise SystemExit("Use Tectonic 0.17.0 to reproduce the published PDF.")
    work = ROOT / ".work"
    work.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=work) as tmp:
        directory = Path(tmp)
        package = directory / "normalization-source.zip"
        package.write_bytes(source_package())
        with ZipFile(package) as archive:
            archive.extractall(directory)
        env = dict(os.environ, SOURCE_DATE_EPOCH=EPOCH, RAYON_NUM_THREADS="1")
        subprocess.run(["tectonic", "--untrusted", "--keep-logs", "-Z", "deterministic-mode",
                        SOURCE.name], cwd=directory, env=env, check=True, timeout=240)
        log = (directory / "normalization.log").read_text(errors="replace")
        for line in log.splitlines():
            if any(s in line for s in ("Overfull", "Missing character:", "undefined references",
                                       "undefined citations", "multiply defined")):
                raise SystemExit(line)
        for built in (directory / "normalization.pdf", package):
            target = PAPER / built.name
            if args.check:
                if not target.is_file() or built.read_bytes() != target.read_bytes():
                    raise SystemExit(f"Rebuild {target.name} with python3 scripts/paper.py")
                print(f"Verified {target.name}")
            else:
                shutil.copyfile(built, target)
                print(f"Wrote {target.name}")


if __name__ == "__main__":
    main()
