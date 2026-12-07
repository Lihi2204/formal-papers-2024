# Physical Implementability for Reversible Magic State Manipulation (`arXiv:2405.17356`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Yu-Ao Chen, Gilad Gour, Xin Wang, Lei Zhang, and Chenghong Zhu,
*Physical Implementability for Reversible Magic State Manipulation* (`arXiv:2405.17356`).

## Source & Attribution

- **Title**: *Physical Implementability for Reversible Magic State Manipulation*
- **Author(s)**: Yu-Ao Chen, Gilad Gour, Xin Wang, Lei Zhang, Chenghong Zhu
- **Copyright**: Copyright © 2024 Yu-Ao Chen, Gilad Gour, Xin Wang, Lei Zhang, Chenghong Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.17356 (`arXiv:2405.17356v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

Root export module: `Papers/arxiv_2405_17356.lean` (`namespace Papers.arxiv_2405_17356`).

1. **`Papers/arxiv_2405_17356/ChoiAndMaps.lean`**: Superoperator predicates (`IsHermitianPreserving`,
   `IsPositiveMap`, `IsTracePreserving`, `IsCompletelyPositive`, `IsHPTP`, `IsCPTP`), the
   Choi–Jamiołkowski correspondence (`choiMatrix`, `ofChoiMatrix`), Choi's theorem
   (`isCompletelyPositive_iff_choiMatrix_posSemidef`), complex polarization for PSD matrices, and the
   completely depolarizing channel (`depolarizingMap`).
2. **`Papers/arxiv_2405_17356/DiscreteWigner.lean`**: Odd-dimensional Heisenberg–Weyl operators
   (`shiftOp`, `clockOp`, `heisenbergWeyl`), phase-space point operators (`phaseSpacePoint`,
   `tensorPhaseSpacePoint`) with all six Appendix A properties for both single odd-dimensional
   qudits and composite odd-dimensional systems `⨂_i ℋ_{d_i}`, discrete Wigner functions
   (`wignerFunc`, `tensorWignerFunc`), magic mana (`magicMana`, `tensorMagicMana`), and additivity
   on tensor powers (`tensorMagicMana_tensorPow`).
3. **`Papers/arxiv_2405_17356/StochasticFormalism.lean`**: Stochastic Wigner representation
   (Definition 1: `stochasticWignerVec`, `stochasticWignerMatrix`, `ofStochasticWignerMatrix`,
   and composite versions), all four parts of Lemma 1, bipartite Wigner preservation
   (`IsCompletelyPWP`, `TensorIsCompletelyPWP`), the operation hierarchy `CPTP-PWP ⊆ PWPq ⊆ HPTP`
   (Fig. 1), Proposition 2 (`isPWPq_iff_colStochastic`, `tensorIsPWPq_iff_colStochastic`), and
   monotonicity of mana under `PWPq` (`magicMana_le_of_isPWPq`).
4. **`Papers/arxiv_2405_17356/MagicReversibility.lean`**: Real column-stochastic transfer
   characterization proved both via Farkas' lemma (`exists_realColStochastic_mulVec_eq_iff`) and via
   explicit block-matrix construction (`exists_realColStochastic_mulVec_eq_constructive`), Theorem 3
   (`exists_pwpq_map_iff_magicMana_le`, `exists_tensor_pwpq_map_iff_magicMana_le`), and repaired
   Theorem 4 (`asymptoticPWPqRate_eq`, `asymptoticPWPqRate_mul_symm`, plus free-state boundary
   characterizations).
5. **`Papers/arxiv_2405_17356/PhysicalImplementability.lean`**: Definition 2
   (`HasApproxQuasiProbDecomp`, `HasQuasiProbDecomp`, `physicalImplementabilityApprox`,
   `physicalImplementability`), spectral-norm vs. Loewner interval equivalence
   (`hermitian_l2_opNorm_le_iff_loewner`), the Appendix B two-variable Choi-matrix SDP reduction
   (`hasApproxQuasiProbDecomp_iff_sdpFeasible`), exact feasibility (`exists_exact_sdp_iff_magicMana_le`),
   compactness attainment of the minimum (`exists_attaining_approxQuasiProbDecomp`), the zero-cost
   criterion (`physicalImplementability_eq_zero_iff`), and the Hoeffding sampling overhead bound
   (`quasiProb_hoeffding_sampling_bound`).
6. **`Papers/arxiv_2405_17356/QutritMagicStates.lean`**: The four qutrit magic states `|𝕊⟩`, `|ℕ⟩`,
   `|𝕋⟩`, and `|ℍ⟩` (proved a `+1`-eigenstate of unitary `qft3`), their exact Wigner `ℓ₁`-norms and
   strict mana hierarchy (`magicMana_hierarchy`), the concrete counterexample
   `counterexample_thm_reversible_inverted_ratio` to the inverted ratio at `main.tex:847`, the
   explicit `CPTP-PWP` channel `strangeToNorrellMap` proving `ν(|𝕊⟩ → |ℕ⟩) = 0`, and the exact lower
   bound `1 ≤ ν(|ℕ⟩ → |𝕊⟩)` proving physical asymmetry and non-existence of a `CPTP-PWP` channel
   from `|ℕ⟩` to `|𝕊⟩`.

## Fidelity Correspondence

| Paper Ref | Source Location | Paper Statement | Lean Declaration | Exact / Repaired | Proof Status | Axioms |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Appendix A | `main.tex:958-983` | Heisenberg–Weyl `T_u`, `A_u`, and 6 properties | `heisenbergWeyl`, `phaseSpacePoint`, `phaseSpacePoint_isHermitian`, `sum_phaseSpacePoint`, `trace_phaseSpacePoint_mul`, `trace_phaseSpacePoint`, `eq_sum_wignerFunc_smul_phaseSpacePoint`, `transpose_phaseSpacePoint` (+ `tensor*` versions) | Exact | Proved | Standard Lean axioms |
| §2 Mana | `main.tex:581-585` | Magic mana `ℳ(ρ)`, additivity, monotonicity | `magicMana`, `magicMana_nonneg`, `magicMana_eq_zero_iff`, `tensorMagicMana_tensorPow`, `magicMana_le_of_isPWPq` | Exact | Proved | Standard Lean axioms |
| §2 Rate | `main.tex:590-595` | Asymptotic conversion rate `R_Ω(ρ → σ)` | `IsAchievablePWPqRate`, `asymptoticPWPqRate` | Exact | Proved | Standard Lean axioms |
| Definition 1 | `main.tex:602-608` | Stochastic Wigner representations `W_X`, `W_𝒩`, Choi formula | `stochasticWignerVec`, `stochasticWignerMatrix`, `stochasticWignerMatrix_eq_choi` | Exact | Proved | Standard Lean axioms |
| Lemma 1 | `main.tex:610-658` | 4 properties of `W_X`, `W_𝒩`, and PSD characterization | `stochasticWignerMatrix_mulVec`, `stochasticWignerVec_real_iff_isHermitian`, `stochasticWignerMatrix_real_iff_isHermitianPreserving`, `posSemidef_iff_inner_stochasticWignerVec_nonneg` | Exact | Proved | Standard Lean axioms |
| Proposition 2 & Fig. 1 | `main.tex:666-701` | `𝒩 ∈ PWPq ↔ W_𝒩` column stochastic; `CPTP-PWP ⊆ PWPq ⊆ HPTP` | `isPWPq_iff_colStochastic`, `tensorIsPWPq_iff_colStochastic`, `IsCPTPPWP.isPWPq`, `IsPWPq.isHPTP` | Exact | Proved | Standard Lean axioms |
| Theorem 3 | `main.tex:705-839` | `∃ 𝒩 ∈ PWPq, 𝒩(ρ) = σ ↔ ℳ(ρ) ≥ ℳ(σ)` (Farkas + constructive) | `exists_pwpq_map_iff_magicMana_le`, `exists_pwpq_map_of_magicMana_le_constructive`, `exists_tensor_pwpq_map_iff_magicMana_le` | Exact | Proved | Standard Lean axioms |
| Theorem 4 | `main.tex:844-857` | Asymptotic rate `R_{PWPq}(ρ → σ)` and reversibility `R(ρ→σ) R(σ→ρ) = 1` | `asymptoticPWPqRate_eq`, `asymptoticPWPqRate_mul_symm`, `counterexample_thm_reversible_inverted_ratio` | Repaired (see Notes) | Proved | Standard Lean axioms |
| Definition 2 | `main.tex:863-878` | Physical implementability `ν(ρ → σ)`, `2^ν = γ`, `ν = 0 ↔ CPTP-PWP` | `HasApproxQuasiProbDecomp`, `physicalImplementability`, `exists_attaining_approxQuasiProbDecomp`, `rpow_physicalImplementabilityApprox`, `physicalImplementability_eq_zero_iff` | Exact | Proved | Standard Lean axioms |
| §5 SDP & App. B | `main.tex:870-877, 989-1020` | Two-variable Choi-matrix SDP equivalence and `‖·‖_∞` Loewner form | `IsApproxSDPFeasible`, `hermitian_l2_opNorm_le_iff_loewner`, `hasApproxQuasiProbDecomp_iff_sdpFeasible`, `exists_exact_sdp_iff_magicMana_le` | Exact | Proved | Standard Lean axioms |
| §5 Hoeffding | `main.tex:878` | Sampling overhead `S ≥ 2(2c-1)² log(2/δ) / ε²` | `quasiProbPMF`, `quasiProb_hoeffding_sampling_bound` | Exact | Proved | Standard Lean axioms |
| §5 Qutrit states | `main.tex:860, 881-897` | `|𝕊⟩, |ℕ⟩, |𝕋⟩, |ℍ⟩` mana hierarchy & `ν(|𝕊⟩ → |ℕ⟩) = 0 < ν(|ℕ⟩ → |𝕊⟩)` | `qft3_mulVec_hMagicKet`, `magicMana_hierarchy`, `physicalImplementability_strange_to_norrell`, `one_le_physicalImplementability_norrell_to_strange`, `not_exists_cptpPWP_norrell_to_strange` | Exact | Proved | Standard Lean axioms |

## Upstream Dependencies

- **`CslibFrontier.Foundations.Quantum.DensityMatrix`**: `Cslib.Quantum.IsDensityMatrix`,
  `pureState`, `isDensityMatrix_pureState`, `partialTraceLeft`, `partialTraceRight`,
  `posSemidef_partialTraceLeft`, `posSemidef_partialTraceRight`.
- **`CslibFrontier.Foundations.Quantum.Bell`**: `Cslib.Quantum.maxEntangled`,
  `norm_maxEntangled`, `star_maxEntangled_dotProduct_kronecker_mulVec_eq_trace`.
- **`CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas`**:
  `Matrix.exists_nonneg_mulVec_eq_iff` (Farkas' lemma for Proof 1 of Theorem 3).
- **`CslibFrontier.Probability.Concentration`**:
  `Cslib.Probability.PMF.pi_abs_sum_div_sub_sum_mul_ge_le` (finite-PMF Hoeffding inequality for
  the Section 5 sampling overhead bound).
- **`TauCeti.LinearAlgebra.Matrix.PosSemidef`**: `TauCeti.posSemidef_schur_finset_prod` (Schur
  product positivity for tensor products and tensor powers of density matrices).
- **`Mathlib`**: `Matrix.PosSemidef`, `Matrix.IsHermitian.spectral_theorem`, `MatrixOrder`,
  `Matrix.Norms.L2Operator`, `Real.logb`, `Real.cos`, and compactness (`IsCompact.exists_isMinOn`).

## Formalization Notes

1. **Theorem 4 (`thm:reversible`, `main.tex:844-853`, `arXiv:2405.17356`) — inverted mana ratio
   (repaired)**:
   The asymptotic exact conversion rate from `ρ` to `σ` (`main.tex:590`) is defined as
   `R_Ω(ρ → σ) = sup { r : ∃ n₀, ∀ n ≥ n₀, ∃ Λ_n ∈ Ω, Λ_n(ρ^{⊗ n}) = σ^{⊗ ⌊r n⌋} }`. By Theorem 3
   (`main.tex:705-711`) and additivity of magic mana (`ℳ(ρ^{⊗ n}) = n · ℳ(ρ)`), such a `PWPq`
   operation exists if and only if `⌊r n⌋ · ℳ(σ) ≤ n · ℳ(ρ)`. Consequently, for non-free
   odd-dimensional magic states (`0 < ℳ(ρ)` and `0 < ℳ(σ)`), the exact asymptotic conversion rate
   is `R_{PWPq}(ρ → σ) = ℳ(ρ) / ℳ(σ)` (agreeing with the exchange-rate intuition at
   `main.tex:856`), rather than the inverted ratio `ℳ(σ) / ℳ(ρ)` printed at `main.tex:847`.
   - **Concrete counterexample** (under all standing hypotheses, standard Lean axioms):
     `Papers.arxiv_2405_17356.counterexample_thm_reversible_inverted_ratio` and
     `Papers.arxiv_2405_17356.asymptoticPWPqRate_strange_to_hMagic_gt_one` show that for the
     qutrit magic states `|𝕊⟩` and `|ℍ⟩` (where `0 < ℳ(|ℍ⟩) < ℳ(|𝕊⟩)`), we have
     `R_{PWPq}(|𝕊⟩ → |ℍ⟩) > 1 > ℳ(|ℍ⟩) / ℳ(|𝕊⟩)`, so `R_{PWPq}(|𝕊⟩ → |ℍ⟩) ≠ ℳ(|ℍ⟩) / ℳ(|𝕊⟩)`.
   - **Sharp repair**: `Papers.arxiv_2405_17356.asymptoticPWPqRate_eq` establishes
     `R_{PWPq}(ρ → σ) = ℳ(ρ) / ℳ(σ)` for all odd-dimensional states with `0 < ℳ(ρ)` and
     `0 < ℳ(σ)`, and `Papers.arxiv_2405_17356.asymptoticPWPqRate_mul_symm` proves the
     reversibility identity `R_{PWPq}(ρ → σ) * R_{PWPq}(σ → ρ) = 1`.
