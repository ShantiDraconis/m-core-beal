#!/usr/bin/env python3
"""Replay the corrected dependency-free Beal Q10 core with Lean 4.33.1."""
from pathlib import Path
import argparse, hashlib, os, re, subprocess, tempfile

parser = argparse.ArgumentParser()
parser.add_argument('--lean', default='lean')
args = parser.parse_args()
src = Path(__file__).resolve().parents[1]
lean = args.lean
version = subprocess.check_output([lean, '--version'], text=True)
assert 'version 4.33.1' in version, version
print(version.strip())
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
with tempfile.TemporaryDirectory(prefix='beal-q10-') as tmp:
    out = Path(tmp); env = dict(os.environ, LEAN_PATH=str(out))
    done, stack, audited = set(), set(), set()
    def build(m):
        if m in done: return
        p = src/'lean'/Path(m.replace('.', '/')+'.lean')
        if not p.exists(): return
        assert m not in stack, m
        stack.add(m)
        for line in p.read_text().splitlines():
            match = re.match(r'^\s*import\s+(.+?)\s*$', line)
            if match:
                for n in match[1].split():
                    assert not n.startswith(('Mathlib','Theorems.')), (m,n)
                    build(n)
        dst = out/Path(m.replace('.', '/')+'.olean')
        dst.parent.mkdir(parents=True, exist_ok=True)
        print('REPLAY_MODULE', m, hashlib.sha256(p.read_bytes()).hexdigest(), flush=True)
        r = subprocess.run([lean, '--root='+str(src/'lean'), '-o', str(dst), str(p)],
                           cwd=src, env=env, text=True, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT)
        print(r.stdout.replace(str(src)+'/', ''), flush=True)
        assert r.returncode == 0, m
        assert 'sorryAx' not in r.stdout and 'uses `sorry`' not in r.stdout and "uses 'sorry'" not in r.stdout, m
        for name,_,axs in re.findall(r"'([^']+)' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])", r.stdout):
            assert {a.strip() for a in axs.split(',') if a.strip()} <= allowed, name
            audited.add(name)
        done.add(m); stack.remove(m)
    build('MCore.OpenMath.ForcingKernel')
    build('MCore.OpenMath.BealQ10StructuralAll')
    build('MCore.OpenMath.BealQ10TerminalFixedPoint')
    print('CORE_BUILD_PASS', len(done), 'DISTINCT_AXIOM_REPORTS', len(audited))
