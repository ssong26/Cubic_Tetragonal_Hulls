# Second program

A separately written verification (Section 7.2 of the paper). It does not call the programs in `certificate/` and uses its own midpoint-radius arithmetic in double precision (numpy). It takes only the data from there.

    python3 box.py K 4 ../certificate/boxes.jsonl    # for K = 0, 1, 2, 3
    python3 special.py                               # the four limit ranges
    python3 direct.py                                # comparison of formulas with a 40-digit computation
    python3 ctrl.py                                  # control: with wrong data the checks fail

`box.py` prints the number of failing intervals after each halving; the last number must be 0. For large `t`, `special.py` tries finer subdivisions until one succeeds.
