"""Run from a checkout with Python 3.10 or later. Extract and test in a clean temporary directory."""
import hashlib, shutil, subprocess, sys, tempfile, zipfile
from pathlib import Path
root = Path(__file__).resolve().parent
if not __debug__:
    raise SystemExit('Run with assertions enabled.')
with tempfile.TemporaryDirectory() as tmp:
    out = Path(tmp)
    seen = set()
    for line in (root/'SHA256SUMS').read_text().splitlines():
        digest, filename = line.split('  ', 1)
        path = root/filename
        if hashlib.sha256(path.read_bytes()).hexdigest()!=digest:
            raise ValueError(filename)
        if path.suffix != '.zip':
            continue
        with zipfile.ZipFile(path) as z:
            for n in z.namelist():
                if Path(n).is_absolute() or '..' in Path(n).parts or n in seen:
                    raise ValueError(n)
                seen.add(n)
                z.extract(n, out)
    print(f'Verified {len(seen)} archived files by volume digest and CRC.',flush=True)
    for item in root.glob('*/*.tex'):
        if item.parent.name in {'SixCycle','RecursiveBound','LatticeSwitches','StabilityTrees','OutputEntropy'}:
            for ext in ['.pdf','.tex']:
                src=item.with_suffix(ext)
                assert src.read_bytes()==(out/src.relative_to(root)).read_bytes()
    for folder in ('ColumnLoss','HistoryProfiles','InputDependence','ShiftDeletion','SharperDiscount'):
        shutil.copytree(root/folder,out/folder)
    for script in ('ColumnLoss/check.py','ColumnLoss/independent.py','HistoryProfiles/history.py',
                   'HistoryProfiles/check.py','HistoryProfiles/independent.py',
                   'InputDependence/dependent.py','ShiftDeletion/counts.py',
                   'SharperDiscount/verify.py'):
        subprocess.run([sys.executable,'-I',script],cwd=out,check=True)
    subprocess.run([sys.executable,'-I',str(root.parent/'recursive-sac'/'ingleton'/'trace.py')],check=True)
    subprocess.run([sys.executable, '-I', 'replay_ams.py'], cwd=out,check=True)
