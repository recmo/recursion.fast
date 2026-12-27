"""Specialize the bit-packed authentication proofs for the private transcript."""
from hashlib import sha256
from pathlib import Path
import re
import sys

src, dst = map(Path, sys.argv[1:])
pins = {
    'Post': 'b19babd44dd909c6da08d8856b26dfdee524cc3581108fd6dd5e903bc46dfff0',
    'Coverage': '5b88d24bb965bf610b82d92ec68504f98287fdcc239ca4e9c294bfee44552ed8',
    'Visible': '568f39407a4b6f785c5eaa410dd4808bf3da66ebcf211187713cab0ae58ff953',
    'Late': '76962d81d751df9b58d1a2fda24eed15b10f77fe3844bbc11361f36a58a3436b',
    'Freeze': '03c2fbbd3c9e512130af0e96d30d49a4350fbe0a1b1a1ef0a2df4da6eaacf70b',
    'Hits': '639b41d8696c2e913d2b07172165a31d1ecdebdfe02a069746977218fa2ef6eb',
    'Bind': '09a6a1c0d4b844e0ec08fd4ab84cddd6bce97b8f446245150dce02ec010428fb',
}
modules = {}
for part, pin in pins.items():
    path = src / f'Shared{part}.lean'
    raw = path.read_bytes()
    if sha256(raw).hexdigest() != pin:
        raise ValueError(f'Unexpected bit-packed module {path.name}')
    modules[part] = raw.decode()

dst.mkdir(parents=True, exist_ok=True)


def emit(part, source):
    (dst / f'Private{part}.lean').write_text(source.rstrip() + '\n')


def rename(source):
    # Reuse the same label bounds, Merkle tree and rare-event definition.
    # Only the transcript-dependent retroactive charge needs specialization.
    names = {
        'chargedRoot': 'privateChargedRoot', 'obligation': 'privateObligation',
        'pool': 'privatePool', 'pool_bound': 'privatePool_bound', 'pool_rate': 'privatePool_rate',
        'charge': 'privateCharge', 'retro': 'privateRetro', 'retro_of_charge': 'privateRetro_of_charge',
        'retro_last': 'privateRetro_last', 'retro_bound': 'privateRetro_bound', 'retro_law': 'privateRetro_law',
    }
    return re.sub(r'\b\w+\b', lambda m: names.get(m[0], m[0]), source)


s = modules['Late']
s = ('import SharedLate\n\n' +
     s[s.index('section ScopePackedLatePool'):s.index('abbrev Target')] +
     'variable {L : Log} {i : Nat}\n\n' +
     s[s.index('/-- Recover the committed root'):s.index('theorem charge_bound')] +
     s[s.index('theorem pool_bound'):s.index('inductive Linked')] +
     s[s.index('def charge (L : Log)'):s.index('end ScopePackedRetroLaw')] +
     'end ScopePackedRetroLaw\n')
s = s.replace('shared seed query', 'statement-seeded query')
s = s.replace('![2,167,219]', '![2,170,222]')
s = s.replace("theorem pool_bound (target : Target) (hi :", "theorem pool_bound (target : Target) (_hi :")
emit('Late', rename(s))

s = modules['Freeze'].replace('import SharedVisible', 'import PrivateTrail')
emit('Freeze', s)
s = modules['Hits'].replace('import SharedFreeze', 'import PrivateFreeze')
s = s.replace('if_neg (by omega)', 'ite_eq_right (by omega)')
emit('Hits', s)

s = modules['Bind'].replace('import SharedHits', 'import PrivateHits\nimport PrivateLate')
s = s.replace('RootEntry', 'TrialRoot')
s = s.replace('then 271 else', 'then 274 else').replace('At L v 271', 'At L v 274')
s = s.replace('CursorAt L v π 254 13624', 'CursorAt L v π 257 13032')
# This is definitionally equal to the terminal polynomial used by the event route.
s = s.replace('theorem final_draw_history', '''def drawTerminal (t : Log) :=
  let q := (t.head?.getD default).1
  Reader.rawTail (q.extract 32 (32+1616))

theorem final_draw_history''')
s = s.replace('JointDomain.Replay.terminalAt', 'drawTerminal')
emit('Bind', rename(s))

# The guards come from the same three high blocks as in the shared proof.
s = modules['Visible'].replace('import SharedBytes', 'import PrivateStart')
s = s.replace('{r : Compact.Result}', '{r : Compact.Result × Internal.Extra}')
s = s.replace('theorem Start.guards {token : ByteArray} (h : Start token',
              'theorem Start.guards {vk stmt : Digest} {token : ByteArray} (h : Start vk stmt token')
emit('Visible', s)

s = modules['Post'].replace('import SharedQuota', 'import PrivateQuota\nimport PrivateTrail')
s = s.replace('RootEntry', 'TrialRoot').replace('17888 ≤ v.size', '15592 ≤ v.size')
emit('Post', s)

s = modules['Coverage'].replace('import SharedBind', 'import PrivateBind\nimport PrivatePost')
s = s.replace('RootEntry', 'TrialRoot')
s = s.replace('theorem DrawHistory.coverage ', 'theorem DrawHistory.coverage {vk : Digest} ')
s = s.replace('theorem DrawHistory.recover ', 'theorem DrawHistory.recover {vk : Digest} ')
s = s.replace('JointDomain.Replay.route.events', '(JointDomain.Replay.route vk).events')
s = s.replace('Posted JointDomain.Replay.route ', 'Posted (JointDomain.Replay.route vk) ')
# Prove the coordinate identity before marking coordinates irreducible.
s = s.replace('attribute [local irreducible] Table.complete JointDomain.coordinates',
              '''private theorem logged_points (L : Log) (u : Assignment JointDomain.keys) (k : Fin 3) :
    ∀ j : JointDomain.Position k, ∀ z, ((tree k).point j.val).runLog L = some z →
      z = (JointDomain.coordinates (Table.complete L u) k j).toNat := by
  intro j z log
  exact (JointDomain.logged_coordinate (tree k) k (by fin_cases k <;> decide) L u j z log).symm

attribute [local irreducible] Table.complete JointDomain.coordinates''')
s = s.replace('completed_points L u k', 'logged_points L u k')
emit('Coverage', rename(s))
