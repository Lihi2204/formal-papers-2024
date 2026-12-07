# Quantum Walk Search on Complete Multipartite Graph with Multiple Marked Vertices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ningxiang Chen, Meng Li, and Xiaoming Sun, *"Quantum Walk Search on Complete Multipartite Graph with Multiple Marked Vertices"* (`arXiv:2410.04924v1`), verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

All sound results from Sections 2, 3.1, 3.2, 4.1, 4.2, and 6—including the full coined quantum walk framework, both non-robust quadratic speedups, a self-contained proof of Yoder–Low–Chuang (2014) fixed-point search, Theorem 1 (Case 1 robust search), the exact Section 4.3 submatrix identities, and the Section 6 quantum circuit decompositions—are formalized unconditionally. Lemma 1 (`main.tex:597-599`) is formally refuted by `Papers.arxiv_2410_04924.not_lemma1` (and `Papers.arxiv_2410_04924.not_lemma1_uniform`), and Theorem 2 (`main.tex:572-575`), whose proof depends on Lemma 1, is intentionally omitted.

## Source & Attribution

- **Title**: *Quantum Walk Search on Complete Multipartite Graph with Multiple Marked Vertices*
- **Author(s)**: Ningxiang Chen, Meng Li, Xiaoming Sun
- **Copyright**: Copyright © 2024 Ningxiang Chen, Meng Li, Xiaoming Sun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.04924v1 (`arXiv:2410.04924v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Refutation of Lemma 1 (`main.tex:597-599`, `arXiv:2410.04924v1`) and omission of Theorem 2 (`main.tex:572-575`)**: Lemma 1 asserts that for sufficiently large $M, N$, any positive integer $k$, and arbitrary phase sequences $(\alpha_i)_{i=1}^k, (\beta_i)_{i=1}^{k+1}$, the state $|\psi_{2k}\rangle = \prod_{i=1}^k U(\alpha_i, \beta_{i+1}) U(\alpha_i, \beta_i) |\bar 0\rangle$ satisfies $|\langle \psi_{2k} | bc \rangle|^2 < s/M$ and $|\langle \psi_{2k} | cb \rangle|^2 < s/M$ for a constant $s$ independent of $M, N, n$. Taking $N = 2m$, $n = m$ ($m \ge 1$) gives equal weights $w_a = w_b = 1/\sqrt{2(M-1)}$. Executing a two-stage schedule with $\alpha_i = \pi$ throughout—Stage 1 of $k_1 = \lfloor \pi / (4\theta_+) \rfloor$ double-steps with $\beta = \pi$ driving $|cc\rangle$ near $(-|ca\rangle + |ac\rangle)/\sqrt{2}$, a single transition double-step $U(\pi, 0) U(\pi, \pi)$ mapping this near $(|ca\rangle + |ac\rangle)/\sqrt{2}$, and Stage 2 of $k_2 = \lfloor \pi / (2\varphi) \rfloor$ double-steps of $U(\pi, 0)^2$ with $\varphi = \arcsin(1/(M-1))$—rotates the symmetric component by $\pi$ relative to the antisymmetric $-1$-eigenvector, placing the state within $O(1/\sqrt{M})$ of $\pm(|bc\rangle + |cb\rangle)/\sqrt{2}$. For every $M \ge 100000$ and $m \ge 1$, both overlaps satisfy $|\langle bc | \psi_{2k} \rangle|^2 \ge 1/4$ and $|\langle cb | \psi_{2k} \rangle|^2 \ge 1/4$ (`Papers.arxiv_2410_04924.case2_counterexample_amplitudes`), contradicting any $s/M$ bound. Thus Lemma 1 is disproved unconditionally under all standing and local hypotheses by `Papers.arxiv_2410_04924.not_lemma1` (from initial state $|{\bar 0}\rangle = |cc\rangle$, `main.tex:610-615`) and `Papers.arxiv_2410_04924.not_lemma1_uniform` (from the uniform superposition initial state), with standing-hypothesis non-vacuity witnessed on $(M, N, n) = (4, 5, 2)$ by `Papers.arxiv_2410_04924.lemma1_hypotheses_nonvacuity`. Downstream results not formalized (depend on Lemma 1): Theorem 2 (`main.tex:572-575`).
- **Non-unitarity of the approximate projected matrix $C'_{\mathrm{sub}}(\alpha)$ (`main.tex:887-891`, `arXiv:2410.04924v1`)**: In the proof of Theorem 2 (`main.tex:764-930`), after dropping $|bc\rangle$ and $|cb\rangle$ via Lemma 1, the truncated $3 \times 3$ product is approximated by $e^{-i\alpha} D_1(\beta_l) A(\alpha) D_2(\beta_r)$ and projected via $P$ to $C'_{\mathrm{sub}}(\alpha) = P A(\alpha) P^\top$. While the algebraic conjugation identities $P A(\alpha) P^\top = C'_{\mathrm{sub}}(\alpha)$ and $P D_{12}(\beta) P^\top = Q'_{\mathrm{sub}}(\beta)$ hold identically (`case2ProjP_mul_approxA_transpose`, `case2ProjP_mul_D12_transpose`), the matrix $C'_{\mathrm{sub}}(\alpha)$ has first-column squared norm $1 + 2\mu^2 |e^{-i\alpha} - 1|^2 > 1$ whenever $\mu > 0$ and $e^{-i\alpha} \neq 1$, so it is not unitary (`Papers.arxiv_2410_04924.case2CsubPrime_not_unitary`, witnessed e.g. at $\mu = 1, \alpha = \pi$). Consequently, Yoder–Low–Chuang fixed-point search does not apply directly to $C'_{\mathrm{sub}}(\alpha) Q'_{\mathrm{sub}}(\beta)$. Because Theorem 2 depends directly on Lemma 1 and this reduction, Theorem 2 is omitted.

## Formalized Results

| Source section / claim (`main.tex`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| §2 & §4.1 Coined quantum walk operators $S, C(\alpha), Q(\beta), U(\alpha, \beta)$, unitarity, $p_{\mathrm{succ}}(t)$ (`124-169, 416-429`) | `shiftMatrix`, `coinMatrix`, `queryMatrix`, `searchMatrix`, `robustWalkMatrix`, `uniformInitialState`, `walkState`, `robustWalkState`, `successProb`, `*_mem_unitaryGroup` | Formalized |
| §3.1 Case 1 invariant 4D subspace, exact eigensystem & $O(\sqrt{N/n})$ speedup (`173-295`) | `case1Basis`, `case1Embed`, `applyMatrix_searchMatrix_case1Embed`, `case1Eigenvector₁..₄`, `case1_bb_amplitude_from_uniform`, `case1_nonrobust_quadratic_speedup` | Formalized |
| §3.2 Case 2 invariant 5D subspace, exact $U(\pi,\pi)$ spectrum & $O(\sqrt{MN/n})$ speedup (`297-409`) | `case2Basis`, `case2Embed`, `applyMatrix_searchMatrix_case2Embed`, `case2Search_eigenvectorNeg1`, `case2Search_eigenvectorTheta`, `case2_pow_cc_proj_err`, `case2_nonrobust_quadratic_speedup` | Formalized |
| Ref. Yoder–Low–Chuang (2014) fixed-point search (`414, 540-548`) | `yoderCsub`, `yoderQsub`, `yoderStep`, `yoderProduct`, `yoder_fixed_point_search` | Formalized |
| §4.2 Theorem 1: Case 1 robust search with $p_{\mathrm{succ}}(2t) > 1 - \epsilon^2$ (`457-564`) | `case1RobustWalkMatrix_shifted_kron4`, `theorem1`, `theorem1_nonvacuity` | Formalized |
| §4.3 Exact submatrix $\tilde U(\alpha)$, $P A(\alpha) P^\top = C'_{\mathrm{sub}}(\alpha)$, $P D_{12}(\beta) P^\top = Q'_{\mathrm{sub}}(\beta)$ (`626-899`) | `case2TildeU_eq_submatrix`, `case2ProjP_mul_approxA_transpose`, `case2ProjP_mul_D12_transpose`, `case2CsubPrime_not_unitary` | Formalized |
| §4.3 Lemma 1: uniform $s/M$ bound on $|bc\rangle, |cb\rangle$ (`597-599`) | `case2_counterexample_amplitudes`, `not_lemma1`, `not_lemma1_uniform`, `lemma1_hypotheses_nonvacuity` | Refuted |
| §4.3 Theorem 2: Case 2 robust search (`572-575`) | *(omitted; depends on refuted Lemma 1)* | Omitted (downstream of refuted Lemma 1) |
| §6 Quantum circuit encoding, shift conjugation, Hadamard coin & ancilla kickback (`966-1067`) | `dartEncodeEquiv`, `shiftMatrix_reindex_dartEncodeEquiv`, `coinMatrix_reindex_dartEncodeEquiv`, `hadamardTensor_coin_conj`, `ancillaQueryCircuit_apply_zero` | Formalized |

## Module Structure

- `Papers/arxiv_2410_04924.lean`: Root export module.
- `Papers/arxiv_2410_04924/Defs.lean`: Graph dart space, walk operators, unitarity, states, and success probability.
- `Papers/arxiv_2410_04924/Case1Subspace.lean`: Section 3.1 invariant 4D subspace, exact spectrum, and non-robust speedup.
- `Papers/arxiv_2410_04924/YoderQSP.lean`: Self-contained Yoder–Low–Chuang fixed-point QSP theorem.
- `Papers/arxiv_2410_04924/Case1Robust.lean`: Section 4.2 Kronecker factorization, `theorem1`, and `theorem1_nonvacuity`.
- `Papers/arxiv_2410_04924/Case2Subspace.lean`: Section 3.2 invariant 5D subspace and reduced operator intertwining.
- `Papers/arxiv_2410_04924/Case2Spectrum.lean`: Section 3.2 exact eigensystem and non-robust quadratic speedup.
- `Papers/arxiv_2410_04924/Case2Algebra.lean`: Section 4.3 exact submatrix `Ũ(α)`, projection identities, `C'_sub` non-unitarity, and two-stage schedule factorization.
- `Papers/arxiv_2410_04924/Case2Refutation.lean`: Stage 1/transition/Stage 2 analysis and formal Lemma 1 refutation (`not_lemma1`, `not_lemma1_uniform`, `lemma1_hypotheses_nonvacuity`).
- `Papers/arxiv_2410_04924/Circuit.lean`: Section 6 register encoding, Hadamard coin, and ancilla phase-kickback identities.
