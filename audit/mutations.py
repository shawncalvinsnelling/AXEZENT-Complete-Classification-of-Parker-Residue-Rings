"""Fail unless the original certificate checker rejects four damaged archives."""
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parents[1]
with TemporaryDirectory() as tmp:
    for name in ('certificate.py','witnesses.csv','rings.txt','fields.csv'):
        (Path(tmp)/name).write_bytes((root/name).read_bytes())
    def run():
        return subprocess.run([sys.executable, 'certificate.py'], cwd=tmp,
                              text=True, capture_output=True)
    run().check_returncode()
    for name, before, after, reason in [
        ('witnesses.csv', '35,29,21', '35,21,21', 'entries'),
        ('witnesses.csv', '35,29,21', '35,21,29', 'line sums'),
        ('witnesses.csv', '35,29,21,30,16,15,14,0,9,1\n', '', 'incomplete or conflicting'),
        ('rings.txt', ', 3216]', ']', 'incomplete or conflicting'),
    ]:
        path = Path(tmp)/name
        original = path.read_text()
        if original.count(before) != 1:
            raise ValueError(before)
        path.write_text(original.replace(before,after))
        result = run()
        path.write_text(original)
        if result.returncode == 0 or reason not in result.stderr:
            raise ValueError((name,reason,result.stderr))
        print('Rejected',name,before.strip(),reason)
