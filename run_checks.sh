#!/bin/sh
# Verifies the computer-assisted part of the proof with the programs of the paper.
# About four minutes of computing time, run here as four parallel processes.
# Pass "second" to run the second program as well (about three more minutes).
set -e
cd "$(dirname "$0")/certificate"
[ -f boxes.jsonl ] || gunzip -k boxes.jsonl.gz
python3 basis_check.py
python3 verify_all.py cover
par() { # par SCRIPT [EXTRA ARGUMENT]: runs parts 0..3 of 4 and fails if one part fails
  script=$1; extra=$2; pids=""; status=0
  for k in 0 1 2 3; do python3 "$script" $k 4 $extra & pids="$pids $!"; done
  for p in $pids; do wait "$p" || status=1; done
  return $status
}
par verify_all.py
if [ "$1" = second ]; then
  cd ../second_program
  par box.py ../certificate/boxes.jsonl
  python3 special.py
fi
echo "all checks finished"
