# Work log

All work was done on 2026-12-30 (UTC) unless noted. "Claude" is Claude Opus 5.6 (Anthropic). Reviews by AI systems are not peer review.

1. The author chose the problem and asked for a search for a result at finite strain.
2. Claude, small strain: the two hulls differ to leading order if the strain is small. An earlier version of a related argument at the transformation temperature contained a false lemma, found by a review in a separate session. These notes are not used in the paper.
3. Claude, finite strain: a boundary point of the polyconvex hull carried by one matrix and two circles, combined with the zero-one law; first for η₃/η₁ = 2 and 1/2, then for all ratios with 25075 intervals and four limit ranges.
4. Review by Claude in a separate session, with a second program. One program error for t → 0: two checks had used two slightly different solution branches. Corrected and reviewed again.
5. English manuscript by Claude.
6. Review by GPT-6 (Codex) with the task of refuting the result. No error in the theorem; incomplete explanations and three weaknesses in the programs (rounding bound for extremely small numbers, a choice of sign for t → 0, exit status). Corrected; all intervals were verified again.
7. Lean proof by Claude of Theorem 1.1 and Corollary 1.3, later also Corollary 1.2. Reviewed by Claude in a separate session: clean build, and a replay of Theorem 1.1 and Corollary 1.3 with the checker nanoda.
8. Comparison of the Lean statements with the mathematics by GPT-6 (Codex): faithful. The complete library was not compiled there for lack of memory.
9. Review of the manuscript by Gemini Neon (web version). The proof of Corollary 1.2 was wrong as written if η₁ ≠ 1 (the corollary is true; new proof), and Lemma 5.4 lacked the word "even". Corrected and reviewed again.
10. The author read the paper and `lean/lean_check.pdf`; see the statement in the paper for the scope.
11. Literature search repeated on the day of release (arXiv, OpenAlex, Physics Commons problem list): no earlier proof or refutation found.

Not solved: an explicit description of the quasiconvex hull; the four wells with η₁²η₃ = 1.
