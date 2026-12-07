# Symmetry-Aware Spectral Bounds for Quantum Phase Estimation (`arXiv:2403.04737`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all analytical definitions, theorems, corollaries, algebraic
identities, variational bounds, and scaling bounds from:

> Cristian L. Cortes, Dario Rocca, Jerome Gonthier, Pauline J. Ollitrault, Robert M. Parrish,
> Gian-Luca R. Anselmetti, Matthias Degroote, Nikolaj Moll, Raffaele Santagati, Michael Streif,
> *"Assessing the query complexity limits of quantum phase estimation using symmetry aware spectral
> bounds"*, `arXiv:2403.04737` (2024).

## Scope & Verification Summary

- **Analytical scope**: Every formalizable mathematical definition, theorem, corollary, identity,
  variational inequality, and asymptotic scaling bound in the compiled source
  `main.tex` (Sections I–IV and Appendices A–B) is formalized and
  proved in `namespace Papers.arxiv_2403_04737` with zero `sorry`s under standard Lean axioms.
- **Empirical results outside formal scope**: Section V (Table 1; Figs. 2–3: FeMoco, P450,
  Heme–Artemisinin, cc-pV*n*Z basis extrapolations, and STO-6G hydrogen chains) and Appendix B
  Tables II–IV / Fig. 4 report numerical electronic-structure computations rather than mathematical
  theorems, and are not reproduced as formal theorems.
- **Upstream reuse**: All Hilbert-space spectral theory, C*-algebra continuous functional calculus,
  matrix exponentials, Euclidean Fock spaces, orthogonal diagonalization, and positive-definite
  matrix inverse square roots build directly on canonical `Mathlib` carriers.
- **Non-vacuity witnesses**: Joint non-vacuity and strict separation of the main results are
  verified on concrete non-degenerate witnesses: a 4-dimensional multi-sector witness exhibiting
  strict hierarchy $\frac{1}{2}\Delta_\mu = 1 < \frac{1}{2}\Delta_s = 2 < \frac{1}{2}\Delta = 5$
  (`Papers.arxiv_2403_04737.strict_hierarchy_witness_four_dim`), and a minimal-basis $N = 2$
  singlet electronic-structure model jointly satisfying Hermiticity, block-diagonality, the
  Majorana decomposition, the ROHF $\langle \hat{S}^2 \rangle = 0$ eigenstate equation, the
  variational bound $\Delta_{(1,1)}^{(\mathrm{HF})} \le \Delta_{(1,1)}^{(\mathrm{FCI})}$, and
  strictly positive gap $\Delta_{(1,1)}(\hat{H}) \ge 4$
  (`Papers.arxiv_2403_04737.minimal_h2_model_witness`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2403_04737.lean` | Top-level export umbrella |
| `Papers/arxiv_2403_04737/SpectralBounds.lean` | Theorem 1, 2-unitary LCU saturation, QPE oracle rescaling, global Weyl bound (Eq. A.1) |
| `Papers/arxiv_2403_04737/SymmetryBounds.lean` | `SymmetryDecomposition`, Defs. 2.1–2.2, Corollary 2, Theorems 3–4, sector Weyl bound (Eq. A.2), $X^2$ semi-norm bound (Eq. A.18), 4D strict hierarchy witness |
| `Papers/arxiv_2403_04737/FermionicFock.lean` | $4^N$-dim fermionic Fock space, Jordan–Wigner CAR, Majorana algebra, spin-free excitations, $(\hat{N}, \hat{S}_z, \hat{S}^2, \hat{N}_\alpha, \hat{N}_\beta)$ algebra, `spinNumberDecomp` |
| `Papers/arxiv_2403_04737/OrbitalRotations.lean` | Givens/Bogoliubov orbital rotations $\hat{G}(K)$, exact conjugation of $\hat{a}^\dagger, \hat{a}, \hat{H}_1$, surjectivity of $\exp$ onto $U(N)$ |
| `Papers/arxiv_2403_04737/ElectronicHamiltonian.lean` | Second-quantized Hamiltonian (Eq. 17), symmetry conservation, sector count (Eq. 23), ROHF $\langle\hat{S}^2\rangle$ (Eq. 29), $E_{\mathrm{HF}}(\kappa)$ (Eqs. 24–26), variational bounds (Eq. 22, App. B), parameter count $N(N-1)/2$, Löwdin pre-orthogonalization (Eqs. 27–28) |
| `Papers/arxiv_2403_04737/MajoranaDecomp.lean` | Majorana representation (Eqs. A.3–A.7), incoherent Majorana bounds (Eq. A.8), ascending eigendecomposition & Givens diagonalization (Eqs. A.9–A.10) |
| `Papers/arxiv_2403_04737/OneBodyScaling.lean` | Exact one-body sector spectral range (Eq. A.11), exact semi-norm & Eq. (A.12) analysis, Eq. (A.13) counterexample & three sharp repairs |
| `Papers/arxiv_2403_04737/DoubleFactorization.lean` | Double factorization $H_{\mathrm{2body}} = \frac{1}{2}\sum_t \hat{v}_t^2$ (Eqs. A.14–A.16), two-body bounds (Eqs. A.17–A.20), unconditional $\mathcal{O}(\eta^2)$ scaling, $N=2$ physical witness |

## Statement-to-Lean Correspondence

| Paper Reference (`main.tex`) | Description | Lean Declaration(s) (`Papers.arxiv_2403_04737.*`) |
| :--- | :--- | :--- |
| Thm. 1 (`main.tex:99-106`, Eq. 1) | General spectral bound $\frac{1}{2}\Delta \le \lambda$ (+ 2-unitary saturation) | `general_spectral_bound`, `general_spectral_bound_shift_invariant`, `exists_two_unitary_lcu_of_norm_le`, `exists_optimal_shift_two_unitary_lcu` |
| Sec. II (`main.tex:117-126`, Eqs. 2–3) | LCU 1-norm, symmetry block-diagonal decomposition | `lcuOneNorm`, `SymmetryDecomposition`, `IsBlockDiagonal`, `sectorBlock` |
| Sec. II (`main.tex:131-156`, Eqs. 4–5) | QPE Hamiltonian evolution & block-encoding rescaling | `hamiltonianEvolution_rescaled_spectrum_subset`, `hamiltonianEvolution_approx_rescaled_spectrum_subset`, `hamiltonianEvolution_reversed_bound_counterexample`, `blockEncoding_rescaled_spectrum_subset`, `half_spectralRange_le_norm` |
| Def. 2.1 (`main.tex:160-166`, Eq. 6) | Symmetry-shifted Hamiltonian $\hat{H}_S = \hat{H} - \hat{f}(\mathbb{S})$ | `SymmetryDecomposition.symmetryFunction`, `SymmetryDecomposition.symmetryShifted` |
| Def. 2.2 (`main.tex:167-174`, Eq. 7) | Block-invariant Hamiltonian $\hat{H}_{\mathrm{BI}} = \hat{H}_S - \hat{B}(\hat{f}(\mathbb{S}) - f_\mu)$ | `SymmetryDecomposition.blockInvariant`, `SymmetryDecomposition.isSelfAdjoint_blockInvariant`, `SymmetryDecomposition.blockInvariant_apply_mem` |
| Cor. 2 (`main.tex:182-206`, Eqs. 8–12) | Hierarchy $\frac{1}{2}\Delta_\mu \le \frac{1}{2}\Delta_s \le \frac{1}{2}\Delta$ | `SymmetryDecomposition.symmetry_aware_spectral_bounds`, `strict_hierarchy_witness_four_dim` |
| Thm. 3 (`main.tex:210-229`, Eqs. 13–15) | Symmetry-shifted 1-norm bound $\frac{1}{2}\Delta_s \le \lambda_S$ (+ saturation) | `SymmetryDecomposition.symmetry_shifted_one_norm_bound`, `SymmetryDecomposition.exists_optimal_symmetryShifted_two_unitary_lcu` |
| Thm. 4 (`main.tex:231-240`, Eq. 16) | Block-invariant 1-norm bound $\frac{1}{2}\Delta_\mu \le \lambda_{\mathrm{BI}}$ (+ saturation) | `SymmetryDecomposition.block_invariant_one_norm_bound`, `SymmetryDecomposition.exists_blockInvariant_saturating_sector_bound` |
| Sec. III.A (`main.tex:244-256`, Eqs. 17–20) | Electronic structure Hamiltonian & $(\hat{N}, \hat{S}_z, \hat{S}^2)$ symmetries | `electronicHamiltonian`, `isSelfAdjoint_electronicHamiltonian`, `totalNumOp`, `spinZOp`, `spinSqOp`, `symmetries_pairwise_commute`, `commute_electronicHamiltonian_*`, `electronicHamiltonian_symmetry_aware_spectral_bounds`, `electronicHamiltonian_symmetry_shifted_bound`, `electronicHamiltonian_block_invariant_bound` |
| Sec. IV (`main.tex:264-272`, Eqs. 22–23) | Variational inequality $\Delta_\mu^{(\mathrm{HF})} \le \Delta_\mu^{(\mathrm{FCI})}$ & sector count $\frac{(N+1)(N+2)}{2}$ | `hfSpectralRange_le_fci`, `local_hf_diff_le_hfSpectralRange`, `validSpinSectors`, `rohfSpinPairs`, `card_rohfSpinPairs_eq_validSpinSectors`, `card_validSpinSectors` |
| Sec. IV.A (`main.tex:282-311`, Eqs. 24–29) | Orbital-optimized $E_{\mathrm{HF}}(\kappa)$, Löwdin $S^{-1/2}$ pre-orthogonalization, parameter count $N(N-1)/2$, negation maximization, ROHF $\langle\hat{S}^2\rangle$ | `hartreeFockEnergy`, `transformedOneBody`, `transformedTwoBody`, `hartreeFockEnergy_eq_expectation`, `hfMaxEnergy_eq_neg_hfMinEnergy_neg`, `finrank_realSkewSymmSubmodule`, `lowdinInvSqrt`, `lowdinInvSqrt_mul_overlap_mul`, `preorthOneBody`, `preorthTwoBody`, `rohf_spinSq_expectation` |
| App. A.1 (`main.tex:413-425`, Eqs. A.1–A.2) | Global and sector incoherent Weyl bounds | `incoherent_spectral_bound`, `SymmetryDecomposition.incoherent_symmetry_sector_bound` |
| App. A.2 (`main.tex:427-447`, Eqs. A.3–A.8) | Majorana representation $\hat{H} + E_{\mathrm{nuc}} = \mathcal{E}_o + H_{\mathrm{1body}} + H_{\mathrm{2body}}$ & incoherent bounds | `coreEnergy`, `dressedOneBody`, `majoranaOneBody`, `majoranaTwoBody`, `electronicHamiltonian_eq_majorana`, `incoherent_majorana_spectral_bound`, `incoherent_majorana_sector_bound` |
| App. A.2.1 (`main.tex:449-473`, Eqs. A.9–A.13) | Givens diagonalization, exact $\frac{1}{2}\Delta_\mu^{\mathrm{1body}}$, fermionic semi-norm $\|H_{\mathrm{1body}}\|_\mu$, scaling bounds | `exists_sorted_eigendecomposition`, `givens_diagonalization_majoranaOneBody`, `half_sectorSpectralRange_majoranaOneBody`, `sectorFermionicSeminorm_majoranaOneBody`, `sectorFermionicSeminorm_majoranaOneBody_closedShell`, `sectorFermionicSeminorm_majoranaOneBody_le_eqA12`, `majoranaOneBody_eqA12_counterexample`, `majoranaOneBody_eqA13_counterexample`, `half_sectorSpectralRange_majoranaOneBody_le`, `sectorFermionicSeminorm_electronicOneBody_le`, `sectorFermionicSeminorm_majoranaOneBody_le_add_trace`, `sectorFermionicSeminorm_majoranaOneBody_le_of_trace_zero` |
| App. A.2.2 (`main.tex:474-506`, Eqs. A.14–A.20) | Double factorization $H_{\mathrm{2body}} = \frac{1}{2}\sum_t \hat{v}_t^2$, two-body bounds, $\mathcal{O}(\eta^2)$ scaling | `dfTensor`, `dfMajoranaLeaf_givens`, `majoranaTwoBody_dfTensor`, `electronicTwoBody_dfTensor`, `half_sectorSpectralRange_majoranaTwoBody_le`, `SymmetryDecomposition.sectorSpectralRange_sq_le_sq_seminorm`, `half_sectorSpectralRange_majoranaTwoBody_eta_sq_of_trace_zero`, `half_sectorSpectralRange_majoranaTwoBody_eta_sq`, `electronicHamiltonian_df_eta_sq_scaling`, `minimal_h2_model_witness` |

## Formalization Notes

Three minor discrepancies in the compiled source `main.tex`
(`arXiv:2403.04737`) were encountered during formalization. Each is repaired cleanly without
affecting the main conclusions of the paper, and each is accompanied by a compiling counterexample
and sharp repair under standard Lean axioms:

1. **QPE approximate lower-bound direction (Section II, `main.tex:138`, `arXiv:2403.04737`)**:
   In the Hamiltonian-evolution rescaling discussion, the condition on approximate spectral bounds
   $\tilde{E}_{\min}, \tilde{E}_{\max}$ is written as $E_{\min} \le \tilde{E}_{\min}$ and
   $E_{\max} \le \tilde{E}_{\max}$. When $E_{\min} < \tilde{E}_{\min}$, the rescaled spectrum
   $c_1 E + c_2$ with $c_1 = \frac{2\pi}{\tilde{E}_{\max} - \tilde{E}_{\min}}$ and
   $c_2 = -c_1 \tilde{E}_{\min}$ can drop below $0$ (violating containment in $[0, 2\pi]$).
   - Counterexample: `Papers.arxiv_2403_04737.hamiltonianEvolution_reversed_bound_counterexample`
     (on $\mathbb{C}$ with $E_{\min} = 0 < \tilde{E}_{\min} = 1 < \tilde{E}_{\max} = 2$, yielding
     rescaled eigenvalue $-2\pi \notin [0, 2\pi]$).
   - Sharp repair: `Papers.arxiv_2403_04737.hamiltonianEvolution_approx_rescaled_spectrum_subset`
     proves $\operatorname{spec}(c_1 \hat{H} + c_2 \mathbb{1}) \subseteq [0, 2\pi]$ under the outer
     enclosure $\tilde{E}_{\min} \le E_{\min}$ and $E_{\max} \le \tilde{E}_{\max}$ with
     $\tilde{E}_{\min} < \tilde{E}_{\max}$.

2. **Open-shell equality in Eq. (A.12) and Eq. (A.19) (Appendix A.2.1–A.2.2, `main.tex:465, 499`,
   `arXiv:2403.04737`)**:
   Equation (A.12) writes
   $\|H_{\mathrm{1body}}\|_\mu = \sum_\sigma \max\bigl(\bigl|\tfrac{1}{2}\sum_k \lambda_k - \sum_{k < \eta_\sigma}\lambda_k\bigr|,\, \bigl|\tfrac{1}{2}\sum_k \lambda_k - \sum_{k \ge N - \eta_\sigma}\lambda_k\bigr|\bigr)$,
   and Eq. (A.19) applies the same formula to each double-factorization leaf $\hat{v}_t$. This
   formula is exact in every closed-shell sector $\eta_\alpha = \eta_\beta$
   (`Papers.arxiv_2403_04737.sectorFermionicSeminorm_majoranaOneBody_closedShell`) and holds as an
   upper bound for all $(\eta_\alpha, \eta_\beta)$
   (`Papers.arxiv_2403_04737.sectorFermionicSeminorm_majoranaOneBody_le_eqA12`), so all downstream
   upper bounds remain valid. However, for open-shell sectors $\eta_\alpha \ne \eta_\beta$, the two
   spin deviations can have opposite signs and cancel inside the single absolute value
   $\max(|E_{\min}^\mu|, |E_{\max}^\mu|)$.
   - Counterexample: `Papers.arxiv_2403_04737.majoranaOneBody_eqA12_counterexample` ($N = 2$,
     $\kappa = I_2$, $(\eta_\alpha, \eta_\beta) = (2, 0)$ gives $\|H_{\mathrm{1body}}\|_{(2,0)} = 0$
     while the spin-split right-hand side equals $2$).
   - Exact general formula:
     `Papers.arxiv_2403_04737.sectorFermionicSeminorm_majoranaOneBody`.

3. **Trace offset in Eq. (A.13) and the Majorana step of Eq. (A.20) (Appendix A.2.1–A.2.2,
   `main.tex:470, 503`, `arXiv:2403.04737`)**:
   Because the Majorana one-body operator satisfies
   $H_{\mathrm{1body}} = \sum_{pq\sigma} \kappa_{pq} \hat{a}^\dagger_{p\sigma}\hat{a}_{q\sigma} - (\operatorname{Tr}\kappa)\mathbb{1}$
   (`Papers.arxiv_2403_04737.majoranaOneBody_eq_electronicOneBody_sub_trace`), its operator norm in
   sector $\mu$ does not generally obey $\|H_{\mathrm{1body}}\|_\mu \le \max|\Lambda| \cdot (\eta_\alpha + \eta_\beta)$
   when $\operatorname{Tr}\kappa \ne 0$.
   - Counterexample: `Papers.arxiv_2403_04737.majoranaOneBody_eqA13_counterexample` ($N = 3$,
     $\kappa = I_3$, $(\eta_\alpha, \eta_\beta) = (1, 0)$ gives $\|H_{\mathrm{1body}}\|_{(1,0)} = 2 > 1 = \max|\Lambda|\cdot\eta$;
     $N = 2$, $\kappa = I_2$, $(0, 0)$ gives $2 > 0$).
   - Sharp repairs:
     1. The spectral-range bound stated in the text (`main.tex:472`),
        $\frac{1}{2}\Delta_\mu^{\mathrm{1body}} \le \max|\Lambda|\cdot(\eta_\alpha + \eta_\beta)$,
        holds unconditionally because the trace shift cancels in $\Delta_\mu$
        (`Papers.arxiv_2403_04737.half_sectorSpectralRange_majoranaOneBody_le`).
     2. For the normal-ordered one-body operator (as in McArdle et al.),
        $\|\hat{H}_{\mathrm{1body}}^{\mathrm{no}}\|_\mu \le \max|\Lambda|\cdot(\eta_\alpha + \eta_\beta)$
        holds unconditionally
        (`Papers.arxiv_2403_04737.sectorFermionicSeminorm_electronicOneBody_le`).
     3. For Majorana $H_{\mathrm{1body}}$ itself,
        $\|H_{\mathrm{1body}}\|_\mu \le \max|\Lambda|\cdot(\eta_\alpha + \eta_\beta) + |\operatorname{Tr}\kappa|$
        holds unconditionally
        (`Papers.arxiv_2403_04737.sectorFermionicSeminorm_majoranaOneBody_le_add_trace`),
        yielding the literal bound whenever $\operatorname{Tr}\kappa = 0$
        (`Papers.arxiv_2403_04737.sectorFermionicSeminorm_majoranaOneBody_le_of_trace_zero`).
     4. For the full double-factorized electronic structure Hamiltonian (`main.tex:260, 503`), the
        normal-ordered double factorization yields the unconditional $\mathcal{O}(\eta^2)$ bound
        `Papers.arxiv_2403_04737.electronicHamiltonian_df_eta_sq_scaling` in every
        $(\eta_\alpha, \eta_\beta)$ sector without any trace hypothesis, alongside the traceless and
        $\eta \ge 1$ Majorana two-body bounds
        `Papers.arxiv_2403_04737.half_sectorSpectralRange_majoranaTwoBody_eta_sq_of_trace_zero` and
        `Papers.arxiv_2403_04737.half_sectorSpectralRange_majoranaTwoBody_eta_sq`.

## Source & Attribution

- **Title**: *Assessing the query complexity limits of quantum phase estimation using symmetry aware spectral bounds*
- **Author(s)**: Cristian L. Cortes, Dario Rocca, Jerome Gonthier, Pauline J. Ollitrault, Robert M. Parrish, Gian-Luca R. Anselmetti, Matthias Degroote, Nikolaj Moll, Raffaele Santagati, Michael Streif
- **Copyright**: Copyright © 2024 Cristian L. Cortes, Dario Rocca, Jerome Gonthier, Pauline J. Ollitrault, Robert M. Parrish, Gian-Luca R. Anselmetti, Matthias Degroote, Nikolaj Moll, Raffaele Santagati, Michael Streif (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.04737 (`arXiv:2403.04737v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
