from pathlib import Path
import re, hashlib, json
root=Path(__file__).resolve().parents[3]
src=(root/'lefttosolve/NgeSubmission/Disproof.lean').read_text()
src=src.replace('import NgeSubmission.Source','import OMAStatements.S_arxiv_2302_09354',1)
src=src.replace('NgeSubmission.','OMA.S_arxiv_2302_09354.')
src=src.replace('import OMAStatements.S_arxiv_2302_09354\n', '''import OMAStatements.S_arxiv_2302_09354

/-!
Compatibility port of the checked native all-size counterexample proof.
The closed target retains every positive size and one common Jones unit.
Only the actual finite proof closure and its Mathlib-only Fock and matching
suppliers are copied; no unproved positive main value is used.

The four YoungDiagram compatibility lemmas below are copied from Mathlib
65d730f7150f21fdfa32f3e73a3f549c1f96a0e9, Young/YoungDiagram.lean
and Enumerative/Partition/YoungDiagram.lean. Copyright (c) 2022 Jake Levinson;
Copyright (c) 2026 Kevin Gomez. Released under the Apache 2.0 license.
The source statement already supplies the identical ofPartition definition.
-/
''',1)
# Copied declaration doc comments become ordinary comments so scoped options can
# precede declarations without breaking Lean's immediate doc attachment rule.
# Text and all mathematical declaration bodies remain unchanged.
src=src.replace('/--', '/-')
# Official checker permits numeric resource limits only when scoped with `in`.
# Scope identical generous limits to each copied declaration, without changing bodies.
lines=src.splitlines(True)
out=[]
previous_attribute=False
for line in lines:
    if re.match(r'^set_option\s+',line):
        continue
    is_attribute=bool(re.match(r'^@\[',line))
    if is_attribute or (not previous_attribute and re.match(r'^(?:(?:private|noncomputable)\s+)*(?:theorem|lemma|def|abbrev)\b',line)):
        out.extend(['set_option maxHeartbeats 2000000 in\n','set_option maxRecDepth 4000 in\n'])
    out.append(line)
    previous_attribute=is_attribute and not bool(re.search(r'\b(?:theorem|lemma|def)\b',line))
src=''.join(out)
src+='''\n-- This reads only the upstream statement type, never its placeholder proof value.
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2302_09354.main) := by
  exact ngeClosedDisproof
'''
(root/'submission/DisproofCandidate.lean').write_text(src)
