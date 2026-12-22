"""Run under taskset on eight cores with the directory containing rf-oracle and rf-bench."""
import csv
from pathlib import Path
import subprocess as sp
import sys
import tempfile

bin_dir = Path(sys.argv[1])
out = csv.writer(sys.stdout, lineterminator='\n')
out.writerow(['trial', 'query_bytes', 'calls_per_s'])
with tempfile.TemporaryDirectory() as tmp:
    sock = Path(tmp) / 'oracle.sock'
    with sp.Popen([bin_dir/'rf-oracle', '--socket', sock], stdin=sp.PIPE,
                  stdout=sp.PIPE, text=True) as service:
        while not service.stdout.readline().startswith('ready'):
            if service.poll() is not None:
                raise RuntimeError('service initialization failed')
        for trial in range(3):
            sizes = [64, 69, 128, 261, 512, 768, 784, 16, 2136]
            for n in sizes[trial*3:] + sizes[:trial*3]:
                line = sp.check_output([bin_dir/'rf-bench', sock, 'throughput',
                                        '8', '1024', str(n), '1'], text=True)
                rates = dict(x.split('=', 1) for x in line.split())
                out.writerow([trial+1, n, rates['calls_per_s']])
                sys.stdout.flush()
