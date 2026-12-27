"""Print an isolated check of the two encodings of the game, using Lean's Std.
This is a convenience test for offline use. Run CompareGame.lean in the complete
project for the connection to the eventual-value theorem.
"""
from pathlib import Path
root = Path(__file__).resolve().parents[1] / 'lean'
base = (root / 'Book/Base.lean').read_text(encoding='utf8')
full = (root / 'Book/Verified.lean').read_text(encoding='utf8')
compare = (root / 'CompareGame.lean').read_text(encoding='utf8')
def line(key):
    hits = [l for l in base.splitlines() if l.startswith(key)]
    assert len(hits) == 1
    return hits[0]
print('import Std\nnamespace Book')
for key in ['abbrev Row ', 'abbrev Slot ', 'variable {k :', 'def hide ', 'def valid ']:
    print(line(key).replace('ℕ','Nat'))
game = full[full.index('def PaletteWins '):full.index('theorem palette_iff')]
print(game.replace('ℕ','Nat'))
print('end Book')
print(compare.split('-- END OF STANDALONE COMPARISON')[0].removeprefix('import Book'))
print('end VisibleGame')
