# The quasiconvex and polyconvex hulls of the three cubic-to-tetragonal wells are different

[![Verify](https://github.com/ssong26/Cubic_Tetragonal_Hulls/actions/workflows/verify.yml/badge.svg)](https://github.com/ssong26/Cubic_Tetragonal_Hulls/actions/workflows/verify.yml)

Siyuan Song. Paper: [`paper/three_well.pdf`](paper/three_well.pdf), source [`paper/three_well.tex`](paper/three_well.tex).

Zenodo record of v1.0.0: [10.5281/zenodo.25839705](https://doi.org/10.5281/zenodo.25839705).

## Result

Let U₁ = diag(η₃, η₁, η₁), let U₂, U₃ be obtained by permuting the axes, and let K = SO(3)U₁ ∪ SO(3)U₂ ∪ SO(3)U₃ be the three martensitic wells of a cubic-to-tetragonal transformation.

- For all η₁, η₃ > 0 with η₁ ≠ η₃ the quasiconvex hull of K is strictly smaller than its polyconvex hull.
- Consequently the formula for the quasiconvex hull conjectured by Muehlemann (thesis, Oxford 2016, Conjecture 3.1) is false for all such lattice parameters.
- The first statement also holds for the four wells SO(3) ∪ K if η₁²η₃ ≠ 1.

The proof is computer-assisted. It uses the zero-one law of Astala and Faraco (2002) for quasiregular gradient Young measures. An explicit description of the quasiconvex hull is not obtained, and the case of four wells with η₁²η₃ = 1 is not decided.

## Contents

| Folder | Content |
|---|---|
| `paper/` | the paper |
| `certificate/` | the programs and data that are part of the proof in the paper (Section 7.1) |
| `second_program/` | a second program with its own interval arithmetic (Section 7.2); it uses the same data |
| `lean/` | Lean 4 proof; see [`lean/README.md`](lean/README.md) for the exact scope |
| `log.md` | work log |

## Reproduce

    pip install -r requirements.txt
    sh run_checks.sh           # programs of the paper, about 4 minutes of computing time
    sh run_checks.sh second    # also the second program
    cd lean && sh build.sh     # Lean 4.37.1, Mathlib v4.37.1; 16 GB of memory recommended

## AI use and review status

The author chose the problem and the direction of the work. The mathematics was found by an AI system, Claude Opus 5.6 (Anthropic), which also wrote the programs and the Lean code, searched the literature and drafted the paper. AI systems (Claude in a separate session, GPT-6 in Codex, Gemini Neon) reviewed the proof; the errors they found have been corrected. The author checked the claims, the overall logic of the proof and the general approach, with the assistance of GPT-6.2 Sol Instant (OpenAI), but did not check the details of the proofs and computations, the programs or the Lean code; see the statement in the paper. The author takes responsibility for the content. The paper has not been peer reviewed.

## Licence

Code (`certificate/`, `second_program/`, `lean/`, scripts): Apache-2.0, see [`LICENSE`](LICENSE). Paper and `lean/lean_check.pdf`: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
