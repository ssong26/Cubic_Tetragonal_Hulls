# Programs of the paper

These programs and data are part of the proof (Section 7.1 of the paper). They need Python 3 and python-flint 0.9.0; `basis_check.py` also needs sympy.

    gunzip -k boxes.jsonl.gz
    python3 verify_all.py cover    # exact rational check that the intervals, together with the four limit ranges, cover (0, infinity) without 1
    python3 verify_all.py K 4      # for K = 0, 1, 2, 3; about one minute each; K = 0 also treats the four limit ranges
    python3 basis_check.py         # exact check of formulas (4.1), (4.2) and (4.4)

`verify_all.py` ends with exit status 1 if a check fails. The programs that searched for the data are not included; the proof does not depend on them.
