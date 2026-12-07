# Depth scaling of unstructured search via quantum approximate optimization (`arXiv:2403.15540`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package contains a complete, `sorry`-free Lean 4 (`v4.36.0`) formalization under standard Lean
axioms of all analytical definitions, lemmas, equations, theorems, remarks, and appendices in
Campos, Rabinovich, and Uvarov (`arXiv:2403.15540`), including self-contained proofs of Suzuki's
(1976) order-`2k` product formula theorem and the Childs et al. (2021) commutator-scaling Trotter
error bound.

## Source & Attribution

- **Title**: *Depth scaling of unstructured search via quantum approximate optimization*
- **Author(s)**: Ernesto Campos, Daniil Rabinovich, Alexey Uvarov
- **Copyright**: Copyright © 2024 Ernesto Campos, Daniil Rabinovich, Alexey Uvarov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.15540 (`arXiv:2403.15540v2`); DOI: https://doi.org/10.1103/PhysRevA.110.012428
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Libraries

All mathematical statements and proofs are formalized directly over canonical Hilbert-space quantum
carriers from `Cslib` (`Cslib.Quantum.Qubits`), `CslibFrontier` (`Cslib.Quantum.ket`,
`Cslib.Quantum.measureProb`, `Cslib.Quantum.abs_measureProb_sub_le_norm_sub`,
`Cslib.Quantum.unitaryEquiv`, `Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM`), and
`Mathlib` (`Matrix.toEuclideanCLM`, `NormedSpace.exp`, `Asymptotics.IsBigO`,
`Asymptotics.IsLittleO`, interval integrals).

Section IV and Appendix D report numerical simulation experiments up to 68 qubits verifying the
tightness of the analytical upper bound; those empirical plots are not mathematical theorems and
are outside the formal proof scope.

## Module Overview

All declarations live in `namespace Papers.arxiv_2403_15540` and are re-exported by
`Papers/arxiv_2403_15540.lean`:

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | CTQW & QAOA Hamiltonians, unitaries, states, overlaps, target independence, QAOA angle periodicity (`γ_k ∈ [0, 2π)`, `β_k ∈ [0, π)`), `α*(n)`, `t*(n)` |
| `BinomialMoments.lean` | Exact central moments and inverse binomial moments `S_1, S_2, S_3`, asymptotics (Eqs. 2, A15, B12), and Eq. (2) formalization note |
| `SymmetricSubspace.lean` | Symmetric subspace `H_s` (Def. 1), Dicke basis `|e_k⟩` (Def. 2), Hadamard-Dicke basis `|h_k⟩` (Eqs. A1–A2), tridiagonal `H_x` (Eq. 15), invariant-subspace norm reduction |
| `CtqwSpectrum.lean` | Secular equation (Eqs. A3–A9), interlaced spectrum, orthonormal eigenstates `|ψ_j⟩`, spectral amplitude expansion, Parseval identities |
| `CtqwGap.lean` | Root trapping for `λ_± = n ± δ_±`, quadratic shift cancellation, `Δ = 2 α* ξ + O(2^{-n})` (Eq. A14), `√(2^n) Δ = 2 + O(1/n)` (Eq. A16) |
| `CtqwEigenstates.lean` | Low-energy eigenstate overlaps `⟨+^n \| ψ_±⟩` and `⟨0^n \| ψ_±⟩` (Appendix B Eqs. B1–B9) and Eq. (B7) formalization note |
| `CtqwOverlap.lean` | Optimal CTQW overlap `\|⟨w \| U(α*, t*) \| +^n⟩\|² = 1 + O(1/n)` (Eq. 5), Eq. (3) sharp overlap/norm bounds, and Eq. (3) formalization note |
| `ProductFormula.lean` | Recursive Suzuki-Trotter formulas `S_{2k}(t)` (Eqs. 8–9), `Υ_{2k} = 5^{k-1}`, time-reversal symmetry, and Suzuki's (1976) order-`2k` theorem |
| `TrotterError.lean` | Unconditional proof of the Childs et al. (2021) commutator-scaling Trotter error bound (Eq. 11) via Duhamel's formula and recursive Taylor remainders |
| `CommutatorBounds.lean` | Max-norm and Frobenius-norm nested commutator bounds (Eqs. 16–22), lifted exactly from `(n + 1) × (n + 1)` to `2^n × 2^n` |
| `QaoaRecovery.lean` | Appendix C QAOA angle recovery from `S_{2k}(t/r)^r \|+^n⟩` (Eqs. C1–C6) and Eq. (28) formalization note |
| `DepthScaling.lean` | Prefactor bound `p_0 < 1/2` (Eq. 24), analytic depth bound (Eq. 23), **Theorem 1** (`complexity_search_via_qaoa`), **Remark 1** (`complexity_comparison`), and non-vacuity witnesses |

## Paper-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2403_15540.*`) |
| :--- | :--- |
| CTQW ansatz & target independence (Sec. II.A, Eqs. 1–2, L135–155) | `ctqwHamiltonian`, `ctqwUnitary`, `ctqwOverlap`, `ctqwOverlap_target_indep`, `alphaStar`, `alphaStar_asymptotic` |
| Low-energy eigenstates & optimal CTQW overlap (Sec. II.A, Eqs. 3–5, L157–171) | `ctqwEigenstatePlus`, `ctqwEigenstateMinus`, `eq3_overlap_asymptotic`, `eq3_norm_error_asymptotic`, `one_sub_ctqwOverlap_opt_le`, `ctqwOverlap_opt_target_asymptotic` |
| QAOA ansatz, overlap bounds, target independence & angle range (Sec. II.B, Eqs. 6–7, L174–188) | `qaoaUnitary`, `qaoaState`, `qaoaOverlap`, `qaoaOverlap_nonneg`, `qaoaOverlap_le_one`, `qaoaOverlap_target_indep`, `exists_reduced_qaoa_angles` |
| Suzuki-Trotter formulas & order-`2k` error (Sec. II.C, Eqs. 8–10, L190–205) | `suzukiCoeff`, `suzukiStages`, `suzukiTimes`, `s2Matrix`, `suzukiMatrix`, `suzukiOp_symm`, `suzukiOp_order` |
| Childs et al. commutator-scaling Trotter bound (Sec. II.C, Eqs. 11–12, L207–216) | `nestedCommNormSum`, `suzukiMatrix_trotter_error_le` |
| **Theorem 1: Complexity of search via QAOA** (Sec. III, Eq. 13, L221–229) | `depthScalingBound`, `complexity_search_via_qaoa` |
| **Definition 1: Symmetric subspace** (Sec. III, L243–245) | `symmetricSubspace`, `finrank_symmetricSubspace` |
| **Definition 2: Dicke basis vectors** (Sec. III, L247–249) | `dickeBasisVec`, `orthonormal_dickeBasisVec`, `span_dickeBasisVec` |
| Dicke-subspace matrix elements & commutator bounds (Sec. III, Eqs. 15–22, L251–300) | `inner_dickeBasisVec_mixerMatrix`, `matMaxNorm_dickeH2_le`, `matMaxNorm_comm_dickeH1_le`, `matMaxNorm_comm_dickeH2_le`, `l2OpNorm_le_matFrobNorm`, `nestedCommNormSum_ctqw_eq_dicke`, `nestedCommNormSum_ctqw_le` |
| Analytic depth formula & `p_0 < 1/2` (Sec. III, Eqs. 23–26, L301–321) | `p0Const`, `p0Const_lt_half`, `pReal`, `ctqw_trotter_error_le_of_r_ge` |
| **Remark 1: Complexity comparison** (Sec. III, Eqs. 26–27, L324–335) | `complexity_comparison` |
| Appendix A: Hadamard-Dicke basis, secular equation & spectral gap (Eqs. A1–A16, L532–597) | `hadamardDickeVec`, `pauliZSum_dickeBasisVec`, `mixerMatrix_hadamardDickeVec`, `secularFn_secularRoot`, `spectralGap_sub_main_isBigO`, `spectralGap_asymptotic` |
| Appendix B: Low-energy eigenstates & overlap expansions (Eqs. B1–B12, L599–657) | `inner_plusState_ctqwEigenstatePlus_asymptotic`, `inner_ket_zero_ctqwEigenstatePlus_bound`, `invMoment_one_div_sqrt_invMoment_two_sub_one_isBigO` |
| Appendix C: QAOA sequence recovery from trotterized CTQW (Eqs. C1–C6, L659–683) | `recoveredQaoaGamma`, `recoveredQaoaBeta`, `s2Matrix_list_prod_eq_alternating`, `suzuki_pow_apply_plusState_eq_phase_qaoaState`, `suzuki_pow_overlap_eq_qaoaOverlap` |

## Formalization Notes

During formalization of `arXiv:2403.15540` (`main.tex`), four
localized discrepancies were identified between summary equations in the main text/appendices and
the exact derivations used to prove Theorem 1. None of these affects the truth of Theorem 1 or
Remark 1; in each case we formalize both a disproof of the literal summary formula (under standard
Lean axioms) and the sharp repaired statement used downstream:

1. **Prefactor `1/2` in Eq. (2) (`main.tex:152`) vs. Appendix A Eq. (A10) (`main.tex:575`)**:
   Eq. (2) writes $\alpha^* = \frac{1}{2^n}\sum_{k=1}^n \frac{C_k^n}{k} = \frac{1}{n} + O(\frac{1}{n^2})$,
   omitting the factor $\frac{1}{2}$ that appears in Appendix A Eq. (A10),
   $\alpha^* = \frac{1}{2}\sum_{k=1}^n \frac{P_k}{k}$. Without the $\frac{1}{2}$ factor, the sum
   equals $\frac{2}{n} + O(\frac{1}{n^2})$ rather than $\frac{1}{n} + O(\frac{1}{n^2})$:
   `Papers.arxiv_2403_15540.unscaledAlphaEq2_not_isBigO` disproves the literal Eq. (2)
   asymptotic claim, while `Papers.arxiv_2403_15540.alphaStar_asymptotic` proves the exact
   Appendix A formula $\alpha^*(n) = \frac{1}{n} + O(\frac{1}{n^2})$.

2. **Transposed angles and omitted $\alpha^*$ in Eq. (28) (`main.tex:343`) vs. Appendix C (`main.tex:661–683`)**:
   Eq. (28) prints $\beta_k = t_k$, $\gamma_{k \neq p} = (t_k + t_{k+1})/2$, $\gamma_p = t_p/2$,
   which swaps the roles of $\beta$ and $\gamma$ and omits the mixer scale $\alpha^*$ relative to
   the derivation in Appendix C (Eqs. C3–C6, where $H_1 = -i H_0$ carries $t_k$ and
   $H_2 = -i \alpha^* H_x$ carries the split half-steps). At $n = 2$, $p = 1$, $t_1 = \pi$,
   $\alpha = \alpha^*(2) = 5/16$, `Papers.arxiv_2403_15540.eq28_literal_angles_counterexample`
   proves that the literal Eq. (28) angles yield overlap $1/4$, whereas $S_2(\pi)\ket{+}^{\otimes 2}$
   yields $(1 + \sin^2(5\pi/16))/4 \neq 1/4$. The exact Appendix C angle recovery is proved in
   `Papers.arxiv_2403_15540.suzuki_pow_apply_plusState_eq_phase_qaoaState` and
   `Papers.arxiv_2403_15540.suzuki_pow_overlap_eq_qaoaOverlap`.

3. **Euclidean norm error vs. squared overlap in Section II.A Eq. (3) (`main.tex:159–160`)**:
   Eq. (3) writes $\ket{\psi_\pm} = \frac{1}{\sqrt{2}}(\ket{+}^{\otimes n} \pm \ket{0}^{\otimes n}) + O(1/n)$.
   Because the squared overlap between $\ket{\psi_+}$ and the approximate vector
   $\ket{u_+} = \frac{1}{\sqrt{2}}(\ket{+}^{\otimes n} + \ket{0}^{\otimes n})$ satisfies
   $|\langle u_+ | \psi_+ \rangle|^2 = 1 + O(1/n)$ (`Papers.arxiv_2403_15540.eq3_overlap_asymptotic`),
   the Hilbert-space Euclidean norm distance $\|\ket{\psi_+} - \ket{u_+}\|$ scales as
   $\Theta(1/\sqrt{n})$ rather than $O(1/n)$:
   `Papers.arxiv_2403_15540.eq3_norm_error_asymptotic` proves the sharp $O(1/\sqrt{n})$ norm
   bound, and `Papers.arxiv_2403_15540.eq3_norm_error_not_isBigO_inv_n` proves that for any
   sequence of unit-modulus global phases $c_n$, $\|c_n \ket{\psi_+} - \ket{u_+}\|$ is not
   $O(1/n)$. The resulting CTQW target overlap (Eq. 5) remains $1 + O(1/n)$
   (`Papers.arxiv_2403_15540.ctqwOverlap_opt_target_asymptotic`).

4. **Order of individual eigenstate amplitude corrections in Appendix B Eqs. (B7)–(B9) (`main.tex:635, 639, 643`)**:
   Eq. (B7) writes $\langle h_0 | \psi_\pm \rangle = \frac{1}{\sqrt{2}} + O(2^{-n})$. Because
   $\delta_\pm = \xi \pm \frac{S_3}{4 S_2} \xi^2 + O(\xi^3)$ with $\xi = \Theta(n \cdot 2^{-n/2})$,
   the quadratic shift $\pm \frac{S_3}{4 S_2} \xi^2$ cancels between $\delta_+$ and $\delta_-$ in
   the spectral gap $\Delta = \alpha^*(\delta_+ + \delta_-) = 2 \alpha^* \xi + O(2^{-n})$
   (`Papers.arxiv_2403_15540.spectralGap_sub_main_isBigO`, Eq. A14), but does not cancel in the
   individual eigenstate normalization factors. Consequently,
   $|\langle +^n | \psi_+ \rangle| - \frac{1}{\sqrt{2}} = \Theta(2^{-n/2})$ rather than $O(2^{-n})$:
   `Papers.arxiv_2403_15540.inner_plusState_ctqwEigenstatePlus_asymptotic` establishes the sharp
   $O(2^{-n/2})$ bound, and `Papers.arxiv_2403_15540.eqB7_overlap_error_not_isBigO_two_pow_neg`
   disproves the literal $O(2^{-n})$ remainder in Eq. (B7).
