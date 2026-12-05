module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinbo Li and Christopher Phillips, "Detailed
   Error Analysis of the HHL Algorithm", arXiv:2401.17182 (v1),
   https://arxiv.org/abs/2401.17182. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17182.Circuit
public import Papers.arxiv_2401_17182.AmplitudeBounds
public import Papers.arxiv_2401_17182.FilterLipschitz

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Final-State Error Bound Without Post-Selection for HHL

Formalizes Section 4.1 and Theorem 1(1) of *Detailed Error
Analysis of the HHL Algorithm* (`arXiv:2401.17182v1` by Xinbo Li and Christopher Phillips) under
standard Lean axioms:

- Partition of the clock register indices `Fin cfg.dimC` for each eigenstate index
  `j : Fin cfg.dimI` into good phase approximations `goodPhaseFinset cfg j` (`|δ_{k|j}| ≤ 2π`) and
  poor phase approximations `poorPhaseFinset cfg j` (`|δ_{k|j}| > 2π`), together with the disjoint
  decomposition of `poorPhaseFinset cfg j` into unwrapped (`-π T ≤ δ_{k|j}`) and wrapped
  (`δ_{k|j} < -π T`) subsets;
- Lower bound (`term1_re_inner_ge`) on the good-approximation contribution using the $O(\kappa)$
  Lipschitz bound for `flagState`;
- Lower bounds (`unwrappedPoorPhase_re_inner_ge`, `wrappedPoorPhase_re_inner_ge`, and
  `term2_re_inner_ge`) on the poor-approximation contribution for `t₀ ≤ π T` and `λ_j ∈ [1/κ, 1]`,
  combining the inverse-quadratic QPE amplitude bound `|α_{k|j}| < 8π / δ^2` (both unwrapped and
  shifted by one `2π T` period) with the inverse-square tail sums `< 1/12` and `< 1/24`;
- The $1 - O(\kappa^2 / t_0^2)$ fidelity lower bound
  `re_inner_practicalFinalState_idealFinalState_ge` and the $O(\kappa / t_0)$ final-state distance
  upper bound `norm_practicalFinalState_sub_idealFinalState_le`;
- Non-vacuous fidelity and distance bounds for the clock-cutoff circuit
  `practicalFinalStateCutoff` both in the full-range regime `cfg.dimC - 1 ≤ K` and in the strict
  half-spectrum truncation regime `0 < γ < 1/2`, `cfg.t₀ ≤ 2π γ cfg.dimC`, `cfg.dimC ≤ 2 * K`.

## Main declarations

- `Papers.arxiv_2401_17182.goodPhaseFinset`,
  `Papers.arxiv_2401_17182.poorPhaseFinset`,
  `Papers.arxiv_2401_17182.unwrappedPoorPhaseFinset`,
  `Papers.arxiv_2401_17182.wrappedPoorPhaseFinset`: phase-residual partitions of `Fin cfg.dimC`.
- `Papers.arxiv_2401_17182.term1_re_inner_ge`: good-approximation inner-product lower bound.
- `Papers.arxiv_2401_17182.unwrappedPoorPhase_re_inner_ge`,
  `Papers.arxiv_2401_17182.wrappedPoorPhase_re_inner_ge`,
  `Papers.arxiv_2401_17182.term2_re_inner_ge`: poor-approximation inner-product lower bounds.
- `Papers.arxiv_2401_17182.finalStateErrorConst`,
  `Papers.arxiv_2401_17182.cutoffFinalStateErrorConst`: explicit constants in the
  $O(\kappa/t_0)$ error bounds for the full-range and clock-cutoff circuits.
- `Papers.arxiv_2401_17182.re_inner_practicalFinalState_idealFinalState_ge`,
  `Papers.arxiv_2401_17182.norm_practicalFinalState_sub_idealFinalState_le`: fidelity lower
  bound and distance upper bound for `practicalFinalState`.
- `Papers.arxiv_2401_17182.inner_practicalFinalStateCutoff_idealFinalState_eq_of_ge`,
  `Papers.arxiv_2401_17182.norm_practicalFinalStateCutoff_sub_idealFinalState_eq_of_ge`,
  `Papers.arxiv_2401_17182.re_inner_practicalFinalStateCutoff_idealFinalState_ge_of_ge`,
  `Papers.arxiv_2401_17182.norm_practicalFinalStateCutoff_sub_idealFinalState_le_of_ge`:
  full-range (`cfg.dimC - 1 ≤ K`) cutoff inner-product/distance equalities and error bounds.
- `Papers.arxiv_2401_17182.re_inner_practicalFinalStateCutoff_idealFinalState_ge`,
  `Papers.arxiv_2401_17182.norm_practicalFinalStateCutoff_sub_idealFinalState_le`: strict
  half-spectrum (`0 < γ < 1/2`, `cfg.t₀ ≤ 2π γ cfg.dimC`, `cfg.dimC ≤ 2 * K`) cutoff error bounds.

## Source correspondence

- `manuscript.tex` (`arXiv:2401.17182v1`), and `\label{eq: Re(inner product) lower bound}`.

## Formalization Notes

- In `\label{sec: error bound, no post-selection}`, the poor-phase sum over `|δ_{k|j}| > 2π` is
  split into unwrapped indices (`-π T ≤ δ_{k|j}`, where `|δ_{k|j}| ≤ π T` and the two-sided
  inverse-square tail sum is `< 1 / 12`) and wrapped indices (`δ_{k|j} < -π T`, where shifting by
  one `2π T` period places the phase in `(2π, π T)` with one-sided wrapped tail sum `< 1 / 24` and
  `1 / (λ_j t₀ + 2π(T - k))^2 ≤ (κ / t₀)^2`).
-/

public section

open scoped BigOperators ComplexInnerProductSpace

namespace Papers.arxiv_2401_17182

/-! ### Phase-Approximation Partitions of the Clock Register -/

/-- Clock indices `k` with good phase approximation `|cfg.phaseError k j| ≤ 2 * Real.pi` for
eigenstate index `j`. -/
noncomputable def goodPhaseFinset (cfg : HHLCircuit) (j : Fin cfg.dimI) : Finset (Fin cfg.dimC) :=
  Finset.univ.filter fun k : Fin cfg.dimC ↦ |cfg.phaseError k j| ≤ 2 * Real.pi

/-- Clock indices `k` with poor phase approximation `2 * Real.pi < |cfg.phaseError k j|` for
eigenstate index `j`. -/
noncomputable def poorPhaseFinset (cfg : HHLCircuit) (j : Fin cfg.dimI) : Finset (Fin cfg.dimC) :=
  Finset.univ.filter fun k : Fin cfg.dimC ↦ 2 * Real.pi < |cfg.phaseError k j|

/-- Clock indices `k` with poor phase approximation in the unwrapped range
`2 * Real.pi < |cfg.phaseError k j| ∧ -Real.pi * cfg.dimC ≤ cfg.phaseError k j`. -/
noncomputable def unwrappedPoorPhaseFinset (cfg : HHLCircuit) (j : Fin cfg.dimI) :
    Finset (Fin cfg.dimC) :=
  Finset.univ.filter fun k : Fin cfg.dimC ↦
    2 * Real.pi < |cfg.phaseError k j| ∧ -Real.pi * cfg.dimC ≤ cfg.phaseError k j

/-- Clock indices `k` with poor phase approximation in the wrapped range
`cfg.phaseError k j < -Real.pi * cfg.dimC`. -/
noncomputable def wrappedPoorPhaseFinset (cfg : HHLCircuit) (j : Fin cfg.dimI) :
    Finset (Fin cfg.dimC) :=
  Finset.univ.filter fun k : Fin cfg.dimC ↦ cfg.phaseError k j < -Real.pi * cfg.dimC

theorem goodPhaseFinset_def (cfg : HHLCircuit) (j : Fin cfg.dimI) :
    goodPhaseFinset cfg j =
      Finset.univ.filter fun k : Fin cfg.dimC ↦ |cfg.phaseError k j| ≤ 2 * Real.pi := by rfl

theorem poorPhaseFinset_def (cfg : HHLCircuit) (j : Fin cfg.dimI) :
    poorPhaseFinset cfg j =
      Finset.univ.filter fun k : Fin cfg.dimC ↦ 2 * Real.pi < |cfg.phaseError k j| := by rfl

theorem unwrappedPoorPhaseFinset_def (cfg : HHLCircuit) (j : Fin cfg.dimI) :
    unwrappedPoorPhaseFinset cfg j =
      Finset.univ.filter fun k : Fin cfg.dimC ↦
        2 * Real.pi < |cfg.phaseError k j| ∧ -Real.pi * cfg.dimC ≤ cfg.phaseError k j := by rfl

theorem wrappedPoorPhaseFinset_def (cfg : HHLCircuit) (j : Fin cfg.dimI) :
    wrappedPoorPhaseFinset cfg j =
      Finset.univ.filter fun k : Fin cfg.dimC ↦ cfg.phaseError k j < -Real.pi * cfg.dimC := by rfl

@[simp]
theorem mem_goodPhaseFinset {cfg : HHLCircuit} {j : Fin cfg.dimI} {k : Fin cfg.dimC} :
    k ∈ goodPhaseFinset cfg j ↔ |cfg.phaseError k j| ≤ 2 * Real.pi := by
  simp [goodPhaseFinset]

@[simp]
theorem mem_poorPhaseFinset {cfg : HHLCircuit} {j : Fin cfg.dimI} {k : Fin cfg.dimC} :
    k ∈ poorPhaseFinset cfg j ↔ 2 * Real.pi < |cfg.phaseError k j| := by
  simp [poorPhaseFinset]

@[simp]
theorem mem_unwrappedPoorPhaseFinset {cfg : HHLCircuit} {j : Fin cfg.dimI} {k : Fin cfg.dimC} :
    k ∈ unwrappedPoorPhaseFinset cfg j ↔
      2 * Real.pi < |cfg.phaseError k j| ∧ -Real.pi * cfg.dimC ≤ cfg.phaseError k j := by
  simp [unwrappedPoorPhaseFinset]

@[simp]
theorem mem_wrappedPoorPhaseFinset {cfg : HHLCircuit} {j : Fin cfg.dimI} {k : Fin cfg.dimC} :
    k ∈ wrappedPoorPhaseFinset cfg j ↔ cfg.phaseError k j < -Real.pi * cfg.dimC := by
  simp [wrappedPoorPhaseFinset]

/-- Disjointness of `goodPhaseFinset cfg j` and `poorPhaseFinset cfg j`. -/
theorem disjoint_goodPhaseFinset_poorPhaseFinset (cfg : HHLCircuit) (j : Fin cfg.dimI) :
    Disjoint (goodPhaseFinset cfg j) (poorPhaseFinset cfg j) := by
  rw [Finset.disjoint_left]
  intro k hk1 hk2
  rw [mem_goodPhaseFinset] at hk1
  rw [mem_poorPhaseFinset] at hk2
  linarith

/-- Exhaustive partition `goodPhaseFinset cfg j ∪ poorPhaseFinset cfg j = Finset.univ`. -/
theorem goodPhaseFinset_union_poorPhaseFinset (cfg : HHLCircuit) (j : Fin cfg.dimI) :
    goodPhaseFinset cfg j ∪ poorPhaseFinset cfg j = Finset.univ := by
  ext k
  simp only [Finset.mem_union, mem_goodPhaseFinset, mem_poorPhaseFinset, Finset.mem_univ,
    iff_true]
  exact le_or_gt _ _

/-- Splitting a clock sum over `Fin cfg.dimC` into `goodPhaseFinset cfg j` and
`poorPhaseFinset cfg j`. -/
theorem sum_goodPhaseFinset_add_poorPhaseFinset (cfg : HHLCircuit) (j : Fin cfg.dimI)
    (f : Fin cfg.dimC → ℝ) :
    (∑ k ∈ goodPhaseFinset cfg j, f k) + (∑ k ∈ poorPhaseFinset cfg j, f k) =
      ∑ k : Fin cfg.dimC, f k := by
  rw [← Finset.sum_union (disjoint_goodPhaseFinset_poorPhaseFinset cfg j),
    goodPhaseFinset_union_poorPhaseFinset]

/-- Disjointness of `unwrappedPoorPhaseFinset cfg j` and `wrappedPoorPhaseFinset cfg j`. -/
theorem disjoint_unwrappedPoorPhaseFinset_wrappedPoorPhaseFinset (cfg : HHLCircuit)
    (j : Fin cfg.dimI) :
    Disjoint (unwrappedPoorPhaseFinset cfg j) (wrappedPoorPhaseFinset cfg j) := by
  rw [Finset.disjoint_left]
  intro k hk1 hk2
  rw [mem_unwrappedPoorPhaseFinset] at hk1
  rw [mem_wrappedPoorPhaseFinset] at hk2
  linarith

/-- Partition of `poorPhaseFinset cfg j` into `unwrappedPoorPhaseFinset cfg j` and
`wrappedPoorPhaseFinset cfg j`. -/
theorem unwrappedPoorPhaseFinset_union_wrappedPoorPhaseFinset (cfg : HHLCircuit)
    (j : Fin cfg.dimI) :
    unwrappedPoorPhaseFinset cfg j ∪ wrappedPoorPhaseFinset cfg j = poorPhaseFinset cfg j := by
  ext k
  simp only [Finset.mem_union, mem_unwrappedPoorPhaseFinset, mem_wrappedPoorPhaseFinset,
    mem_poorPhaseFinset]
  constructor
  · rintro (⟨h1, _⟩ | h2)
    · exact h1
    · have hT : (2 : ℝ) ≤ cfg.dimC := by exact_mod_cast cfg.two_le_dimC
      have h2pi : 2 * Real.pi ≤ Real.pi * cfg.dimC := by nlinarith [Real.pi_pos]
      have hneg : cfg.phaseError k j < 0 := by linarith [Real.pi_pos]
      rw [abs_of_neg hneg]
      linarith
  · intro h1
    rcases le_or_gt (-Real.pi * cfg.dimC) (cfg.phaseError k j) with hle | hlt
    · exact Or.inl ⟨h1, hle⟩
    · exact Or.inr hlt

/-- Splitting a sum over `poorPhaseFinset cfg j` into `unwrappedPoorPhaseFinset cfg j` and
`wrappedPoorPhaseFinset cfg j`. -/
theorem sum_unwrappedPoorPhaseFinset_add_wrappedPoorPhaseFinset (cfg : HHLCircuit)
    (j : Fin cfg.dimI) (f : Fin cfg.dimC → ℝ) :
    (∑ k ∈ unwrappedPoorPhaseFinset cfg j, f k) + (∑ k ∈ wrappedPoorPhaseFinset cfg j, f k) =
      ∑ k ∈ poorPhaseFinset cfg j, f k := by
  rw [← Finset.sum_union (disjoint_unwrappedPoorPhaseFinset_wrappedPoorPhaseFinset cfg j),
    unwrappedPoorPhaseFinset_union_wrappedPoorPhaseFinset]

/-- When `cfg.dimC = 2`, `cfg.t₀ ≤ Real.pi * cfg.dimC`, and `0 ≤ cfg.eig j ≤ 1`, every clock
index satisfies `|cfg.phaseError k j| ≤ 2 * Real.pi`, so `poorPhaseFinset cfg j` is empty. -/
theorem poorPhaseFinset_eq_empty_of_dimC_eq_two (cfg : HHLCircuit)
    (hdim : cfg.dimC = 2) (ht₀ : cfg.t₀ ≤ Real.pi * cfg.dimC) (j : Fin cfg.dimI)
    (hj0 : 0 ≤ cfg.eig j) (hj1 : cfg.eig j ≤ 1) :
    poorPhaseFinset cfg j = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro k hk
  rw [mem_poorPhaseFinset] at hk
  have hk_le : 2 * (k : ℕ) ≤ cfg.dimC := by omega
  have habs := abs_phaseError_le_pi_mul_of_le_pi_mul cfg ht₀ j hj0 hj1 k hk_le
  rw [hdim] at habs
  norm_num at habs
  linarith

/-! ### Good and Poor Phase-Approximation Inner-Product Bounds -/

private lemma one_sub_re_inner_le_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {φ₁ φ₂ : E} (h₁ : ‖φ₁‖ = 1) (h₂ : ‖φ₂‖ = 1) :
    1 - Complex.re ⟪φ₁, φ₂⟫ ≤ 2 := by
  have hsq_eq := norm_sub_sq_eq_of_norm_eq_one h₁ h₂
  have hnorm_le : ‖φ₁ - φ₂‖ ≤ 2 := by
    calc ‖φ₁ - φ₂‖ ≤ ‖φ₁‖ + ‖φ₂‖ := norm_sub_le _ _
      _ = 2 := by rw [h₁, h₂]; norm_num
  have hnorm_sq : ‖φ₁ - φ₂‖ ^ 2 ≤ 4 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    linarith
  linarith

/-- Lower bound on the good phase-approximation contribution (`|δ_{k|j}| ≤ 2π`) to the real part
of the final-state inner product for eigenstate index `j`. -/
theorem term1_re_inner_ge (cfg : HHLCircuit) (j : Fin cfg.dimI) :
    (∑ k ∈ goodPhaseFinset cfg j, ‖cfg.qpeAmp k j‖ ^ 2) -
        (6 * Real.pi ^ 2 + 1) * Real.pi ^ 2 / 6 * (cfg.κTilde / cfg.t₀) ^ 2 ≤
      ∑ k ∈ goodPhaseFinset cfg j,
        ‖cfg.qpeAmp k j‖ ^ 2 *
          Complex.re
            ⟪flagState cfg.κTilde (cfg.approxEig k), flagState cfg.κTilde (cfg.eig j)⟫ := by
  have hκTilde_pos : 0 < cfg.κTilde := cfg.κTilde_pos
  have hterm : ∀ k ∈ goodPhaseFinset cfg j,
      ‖cfg.qpeAmp k j‖ ^ 2 *
          (1 - (6 * Real.pi ^ 2 + 1) * Real.pi ^ 2 / 6 * (cfg.κTilde / cfg.t₀) ^ 2) ≤
        ‖cfg.qpeAmp k j‖ ^ 2 *
          Complex.re
            ⟪flagState cfg.κTilde (cfg.approxEig k), flagState cfg.κTilde (cfg.eig j)⟫ := by
    intro k hk
    rw [mem_goodPhaseFinset] at hk
    have hre := re_inner_flagState_ge hκTilde_pos (cfg.approxEig k) (cfg.eig j)
    rw [cfg.approxEig_sub_eig k j] at hre
    have hδ_sq : cfg.phaseError k j ^ 2 ≤ 4 * Real.pi ^ 2 := by
      have hsq : |cfg.phaseError k j| ^ 2 ≤ (2 * Real.pi) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hk 2
      linarith [sq_abs (cfg.phaseError k j), show (2 * Real.pi) ^ 2 = 4 * Real.pi ^ 2 by ring]
    have hcoef_nonneg : 0 ≤ (6 * Real.pi ^ 2 + 1) / 24 * (cfg.κTilde / cfg.t₀) ^ 2 := by
      positivity
    have hmul_le : (6 * Real.pi ^ 2 + 1) / 24 * cfg.κTilde ^ 2 *
        (-cfg.phaseError k j / cfg.t₀) ^ 2 ≤
        (6 * Real.pi ^ 2 + 1) * Real.pi ^ 2 / 6 * (cfg.κTilde / cfg.t₀) ^ 2 := by
      calc (6 * Real.pi ^ 2 + 1) / 24 * cfg.κTilde ^ 2 * (-cfg.phaseError k j / cfg.t₀) ^ 2
          = ((6 * Real.pi ^ 2 + 1) / 24 * (cfg.κTilde / cfg.t₀) ^ 2) *
              cfg.phaseError k j ^ 2 := by ring
        _ ≤ ((6 * Real.pi ^ 2 + 1) / 24 * (cfg.κTilde / cfg.t₀) ^ 2) * (4 * Real.pi ^ 2) :=
            mul_le_mul_of_nonneg_left hδ_sq hcoef_nonneg
        _ = (6 * Real.pi ^ 2 + 1) * Real.pi ^ 2 / 6 * (cfg.κTilde / cfg.t₀) ^ 2 := by ring
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have hsum_ge :
      (∑ k ∈ goodPhaseFinset cfg j, ‖cfg.qpeAmp k j‖ ^ 2) *
          (1 - (6 * Real.pi ^ 2 + 1) * Real.pi ^ 2 / 6 * (cfg.κTilde / cfg.t₀) ^ 2) ≤
        ∑ k ∈ goodPhaseFinset cfg j,
          ‖cfg.qpeAmp k j‖ ^ 2 *
            Complex.re
              ⟪flagState cfg.κTilde (cfg.approxEig k), flagState cfg.κTilde (cfg.eig j)⟫ := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum hterm
  have hmass_le : (∑ k ∈ goodPhaseFinset cfg j, ‖cfg.qpeAmp k j‖ ^ 2) ≤ 1 := by
    calc (∑ k ∈ goodPhaseFinset cfg j, ‖cfg.qpeAmp k j‖ ^ 2)
        ≤ ∑ k : Fin cfg.dimC, ‖cfg.qpeAmp k j‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)
      _ = 1 := cfg.sum_norm_sq_qpeAmp j
  have hpen_nonneg :
      0 ≤ (6 * Real.pi ^ 2 + 1) * Real.pi ^ 2 / 6 * (cfg.κTilde / cfg.t₀) ^ 2 := by
    positivity
  have hpen_le :
      (∑ k ∈ goodPhaseFinset cfg j, ‖cfg.qpeAmp k j‖ ^ 2) *
          ((6 * Real.pi ^ 2 + 1) * Real.pi ^ 2 / 6 * (cfg.κTilde / cfg.t₀) ^ 2) ≤
        (6 * Real.pi ^ 2 + 1) * Real.pi ^ 2 / 6 * (cfg.κTilde / cfg.t₀) ^ 2 :=
    mul_le_of_le_one_left hpen_nonneg hmass_le
  have hexpand :
      (∑ k ∈ goodPhaseFinset cfg j, ‖cfg.qpeAmp k j‖ ^ 2) *
          (1 - (6 * Real.pi ^ 2 + 1) * Real.pi ^ 2 / 6 * (cfg.κTilde / cfg.t₀) ^ 2) =
        (∑ k ∈ goodPhaseFinset cfg j, ‖cfg.qpeAmp k j‖ ^ 2) -
          (∑ k ∈ goodPhaseFinset cfg j, ‖cfg.qpeAmp k j‖ ^ 2) *
            ((6 * Real.pi ^ 2 + 1) * Real.pi ^ 2 / 6 * (cfg.κTilde / cfg.t₀) ^ 2) := by
    ring
  linarith

private lemma unwrappedPoorPhase_term_le (cfg : HHLCircuit)
    (ht₀ : cfg.t₀ ≤ Real.pi * cfg.dimC) (j : Fin cfg.dimI) (hj_high : cfg.eig j ≤ 1)
    {k : Fin cfg.dimC} (hk : k ∈ unwrappedPoorPhaseFinset cfg j) :
    ‖cfg.qpeAmp k j‖ ^ 2 ≤ (8 * Real.pi / cfg.phaseError k j ^ 2) ^ 2 ∧
      ‖cfg.qpeAmp k j‖ ^ 2 *
          (1 - Complex.re
            ⟪flagState cfg.κTilde (cfg.approxEig k), flagState cfg.κTilde (cfg.eig j)⟫) ≤
        (6 * Real.pi ^ 2 + 1) * 8 * Real.pi ^ 2 / 3 * (cfg.κTilde / cfg.t₀) ^ 2 *
          (1 / cfg.phaseError k j ^ 2) := by
  have hκTilde_pos : 0 < cfg.κTilde := cfg.κTilde_pos
  rw [mem_unwrappedPoorPhaseFinset] at hk
  obtain ⟨hgt, hlow⟩ := hk
  have hle := abs_phaseError_le_pi_mul_of_neg_pi_mul_le cfg ht₀ j hj_high k hlow
  have htwo_lt : (2 : ℝ) < cfg.dimC :=
    lt_of_mul_lt_mul_left (by linarith : Real.pi * 2 < Real.pi * cfg.dimC) Real.pi_pos.le
  have hT3 : 3 ≤ cfg.dimC := by
    have h2 : 2 < cfg.dimC := by exact_mod_cast htwo_lt
    omega
  have hamp_lt : ‖cfg.qpeAmp k j‖ < 8 * Real.pi / cfg.phaseError k j ^ 2 := by
    rw [qpeAmp_eq_qpeAmpOfPhase]
    exact norm_qpeAmpOfPhase_lt hT3 hgt hle
  have hamp_sq : ‖cfg.qpeAmp k j‖ ^ 2 ≤ (8 * Real.pi / cfg.phaseError k j ^ 2) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hamp_lt.le 2
  refine ⟨hamp_sq, ?_⟩
  have hre := re_inner_flagState_ge hκTilde_pos (cfg.approxEig k) (cfg.eig j)
  rw [cfg.approxEig_sub_eig k j] at hre
  have hinner_le :
      1 - Complex.re
          ⟪flagState cfg.κTilde (cfg.approxEig k), flagState cfg.κTilde (cfg.eig j)⟫ ≤
        (6 * Real.pi ^ 2 + 1) / 24 * (cfg.κTilde / cfg.t₀) ^ 2 * cfg.phaseError k j ^ 2 := by
    have hrew : (6 * Real.pi ^ 2 + 1) / 24 * cfg.κTilde ^ 2 *
        (-cfg.phaseError k j / cfg.t₀) ^ 2 =
        (6 * Real.pi ^ 2 + 1) / 24 * (cfg.κTilde / cfg.t₀) ^ 2 * cfg.phaseError k j ^ 2 := by
      ring
    linarith
  have hδ_ne : cfg.phaseError k j ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hgt
    linarith [Real.pi_pos]
  have hlip_nonneg :
      0 ≤ (6 * Real.pi ^ 2 + 1) / 24 * (cfg.κTilde / cfg.t₀) ^ 2 * cfg.phaseError k j ^ 2 := by
    positivity
  calc ‖cfg.qpeAmp k j‖ ^ 2 *
        (1 - Complex.re
          ⟪flagState cfg.κTilde (cfg.approxEig k), flagState cfg.κTilde (cfg.eig j)⟫)
      ≤ ‖cfg.qpeAmp k j‖ ^ 2 *
          ((6 * Real.pi ^ 2 + 1) / 24 * (cfg.κTilde / cfg.t₀) ^ 2 * cfg.phaseError k j ^ 2) :=
        mul_le_mul_of_nonneg_left hinner_le (sq_nonneg _)
    _ ≤ (8 * Real.pi / cfg.phaseError k j ^ 2) ^ 2 *
          ((6 * Real.pi ^ 2 + 1) / 24 * (cfg.κTilde / cfg.t₀) ^ 2 * cfg.phaseError k j ^ 2) :=
        mul_le_mul_of_nonneg_right hamp_sq hlip_nonneg
    _ = (6 * Real.pi ^ 2 + 1) * 8 * Real.pi ^ 2 / 3 * (cfg.κTilde / cfg.t₀) ^ 2 *
          (1 / cfg.phaseError k j ^ 2) := by
        field_simp [hδ_ne]
        ring

/-- Lower bound on the unwrapped poor phase-approximation contribution
(`2π < |δ_{k|j}|` and `-π T ≤ δ_{k|j}`) when `cfg.t₀ ≤ π * cfg.dimC` and `cfg.eig j ≤ 1`. -/
theorem unwrappedPoorPhase_re_inner_ge (cfg : HHLCircuit)
    (ht₀ : cfg.t₀ ≤ Real.pi * cfg.dimC) (j : Fin cfg.dimI) (hj_high : cfg.eig j ≤ 1) :
    (∑ k ∈ unwrappedPoorPhaseFinset cfg j, ‖cfg.qpeAmp k j‖ ^ 2) -
        (6 * Real.pi ^ 2 + 1) * 2 * Real.pi ^ 2 / 9 * (cfg.κTilde / cfg.t₀) ^ 2 ≤
      ∑ k ∈ unwrappedPoorPhaseFinset cfg j,
        ‖cfg.qpeAmp k j‖ ^ 2 *
          Complex.re
            ⟪flagState cfg.κTilde (cfg.approxEig k), flagState cfg.κTilde (cfg.eig j)⟫ := by
  have hterm : ∀ k ∈ unwrappedPoorPhaseFinset cfg j,
      ‖cfg.qpeAmp k j‖ ^ 2 *
          (1 - Complex.re
            ⟪flagState cfg.κTilde (cfg.approxEig k), flagState cfg.κTilde (cfg.eig j)⟫) ≤
        (6 * Real.pi ^ 2 + 1) * 8 * Real.pi ^ 2 / 3 * (cfg.κTilde / cfg.t₀) ^ 2 *
          (1 / cfg.phaseError k j ^ 2) :=
    fun _ hk ↦ (unwrappedPoorPhase_term_le cfg ht₀ j hj_high hk).2
  have hsub_sum : (∑ k ∈ unwrappedPoorPhaseFinset cfg j, 1 / cfg.phaseError k j ^ 2) ≤
      ∑ k ∈ poorPhaseFinset cfg j, 1 / cfg.phaseError k j ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk ↦ (mem_poorPhaseFinset).mpr (mem_unwrappedPoorPhaseFinset.mp hk).1)
      (fun _ _ _ ↦ by positivity)
  have htail_lt := lt_of_le_of_lt hsub_sum (cfg.sum_inv_sq_phaseError_filter_lt j)
  have hpref_nonneg :
      0 ≤ (6 * Real.pi ^ 2 + 1) * 8 * Real.pi ^ 2 / 3 * (cfg.κTilde / cfg.t₀) ^ 2 := by
    positivity
  have hsum_le :
      (∑ k ∈ unwrappedPoorPhaseFinset cfg j,
        ‖cfg.qpeAmp k j‖ ^ 2 *
          (1 - Complex.re
            ⟪flagState cfg.κTilde (cfg.approxEig k), flagState cfg.κTilde (cfg.eig j)⟫)) ≤
        (6 * Real.pi ^ 2 + 1) * 2 * Real.pi ^ 2 / 9 * (cfg.κTilde / cfg.t₀) ^ 2 := by
    calc (∑ k ∈ unwrappedPoorPhaseFinset cfg j,
          ‖cfg.qpeAmp k j‖ ^ 2 *
            (1 - Complex.re
              ⟪flagState cfg.κTilde (cfg.approxEig k), flagState cfg.κTilde (cfg.eig j)⟫))
        ≤ ∑ k ∈ unwrappedPoorPhaseFinset cfg j,
            (6 * Real.pi ^ 2 + 1) * 8 * Real.pi ^ 2 / 3 * (cfg.κTilde / cfg.t₀) ^ 2 *
              (1 / cfg.phaseError k j ^ 2) :=
          Finset.sum_le_sum hterm
      _ = (6 * Real.pi ^ 2 + 1) * 8 * Real.pi ^ 2 / 3 * (cfg.κTilde / cfg.t₀) ^ 2 *
            ∑ k ∈ unwrappedPoorPhaseFinset cfg j, 1 / cfg.phaseError k j ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ (6 * Real.pi ^ 2 + 1) * 8 * Real.pi ^ 2 / 3 * (cfg.κTilde / cfg.t₀) ^ 2 * (1 / 12) :=
          mul_le_mul_of_nonneg_left htail_lt.le hpref_nonneg
      _ = (6 * Real.pi ^ 2 + 1) * 2 * Real.pi ^ 2 / 9 * (cfg.κTilde / cfg.t₀) ^ 2 := by ring
  simp_rw [mul_one_sub, Finset.sum_sub_distrib] at hsum_le
  linarith

private lemma wrappedPoorPhase_re_inner_flagFn_ge (cfg : HHLCircuit)
    (flagFn : Fin cfg.dimC → EuclideanSpace ℂ FlagQutrit)
    (hflag : ∀ k : Fin cfg.dimC, ‖flagFn k‖ = 1)
    (ht₀ : cfg.t₀ ≤ Real.pi * cfg.dimC) (j : Fin cfg.dimI)
    (hj_low : 1 / cfg.κ ≤ cfg.eig j) (hj_high : cfg.eig j ≤ 1) :
    (∑ k ∈ wrappedPoorPhaseFinset cfg j, ‖cfg.qpeAmp k j‖ ^ 2) -
        16 * Real.pi ^ 2 / 3 * (cfg.κ / cfg.t₀) ^ 2 ≤
      ∑ k ∈ wrappedPoorPhaseFinset cfg j,
        ‖cfg.qpeAmp k j‖ ^ 2 * Complex.re ⟪flagFn k, flagState cfg.κTilde (cfg.eig j)⟫ := by
  have hκ_pos : 0 < cfg.κ := cfg.κ_pos
  have hj_pos : 0 < cfg.eig j := lt_of_lt_of_le (one_div_pos.mpr hκ_pos) hj_low
  let δ' : Fin cfg.dimC → ℝ := fun k ↦
    cfg.eig j * cfg.t₀ + 2 * Real.pi * ((cfg.dimC - (k : ℕ) : ℕ) : ℝ)
  have hterm : ∀ k ∈ wrappedPoorPhaseFinset cfg j,
      ‖cfg.qpeAmp k j‖ ^ 2 *
          (1 - Complex.re ⟪flagFn k, flagState cfg.κTilde (cfg.eig j)⟫) ≤
        128 * Real.pi ^ 2 * (cfg.κ / cfg.t₀) ^ 2 * (1 / (δ' k) ^ 2) := by
    intro k hk
    rw [mem_wrappedPoorPhaseFinset] at hk
    obtain ⟨hδ'_gt, _, _, hamp_lt⟩ := norm_qpeAmp_wrapped_lt cfg ht₀ j hj_pos hj_high k hk
    change ‖cfg.qpeAmp k j‖ < 8 * Real.pi / (δ' k) ^ 2 at hamp_lt
    have hδ'_pos : 0 < δ' k := lt_trans (by positivity) hδ'_gt
    have hamp_sq : ‖cfg.qpeAmp k j‖ ^ 2 ≤ (8 * Real.pi / (δ' k) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hamp_lt.le 2
    have hinner_le : 1 - Complex.re ⟪flagFn k, flagState cfg.κTilde (cfg.eig j)⟫ ≤ 2 :=
      one_sub_re_inner_le_two (hflag k) (norm_flagState cfg.κTilde_pos (cfg.eig j))
    have hsub_pos : (0 : ℝ) < ((cfg.dimC - (k : ℕ) : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt k.isLt
    have hdiv_le : cfg.t₀ / cfg.κ ≤ cfg.eig j * cfg.t₀ := by
      calc cfg.t₀ / cfg.κ = (1 / cfg.κ) * cfg.t₀ := by ring
        _ ≤ cfg.eig j * cfg.t₀ := mul_le_mul_of_nonneg_right hj_low cfg.ht₀.le
    have hratio_le : cfg.t₀ / cfg.κ ≤ δ' k := by
      dsimp [δ']
      linarith [mul_pos (by positivity : (0 : ℝ) < 2 * Real.pi) hsub_pos]
    have hratio_pos : 0 < cfg.t₀ / cfg.κ := div_pos cfg.ht₀ hκ_pos
    have hsq_le : (cfg.t₀ / cfg.κ) ^ 2 ≤ (δ' k) ^ 2 :=
      pow_le_pow_left₀ hratio_pos.le hratio_le 2
    have hinv_le : 1 / (δ' k) ^ 2 ≤ (cfg.κ / cfg.t₀) ^ 2 := by
      have h1 := one_div_le_one_div_of_le (sq_pos_of_pos hratio_pos) hsq_le
      have hrew : 1 / (cfg.t₀ / cfg.κ) ^ 2 = (cfg.κ / cfg.t₀) ^ 2 := by
        field_simp [hκ_pos.ne', cfg.ht₀.ne']
      linarith
    have hcoef_nonneg : 0 ≤ 128 * Real.pi ^ 2 / (δ' k) ^ 2 := by positivity
    calc ‖cfg.qpeAmp k j‖ ^ 2 *
          (1 - Complex.re ⟪flagFn k, flagState cfg.κTilde (cfg.eig j)⟫)
        ≤ ‖cfg.qpeAmp k j‖ ^ 2 * 2 :=
          mul_le_mul_of_nonneg_left hinner_le (sq_nonneg _)
      _ ≤ (8 * Real.pi / (δ' k) ^ 2) ^ 2 * 2 :=
          mul_le_mul_of_nonneg_right hamp_sq (by norm_num)
      _ = (128 * Real.pi ^ 2 / (δ' k) ^ 2) * (1 / (δ' k) ^ 2) := by ring
      _ ≤ (128 * Real.pi ^ 2 / (δ' k) ^ 2) * (cfg.κ / cfg.t₀) ^ 2 :=
          mul_le_mul_of_nonneg_left hinv_le hcoef_nonneg
      _ = 128 * Real.pi ^ 2 * (cfg.κ / cfg.t₀) ^ 2 * (1 / (δ' k) ^ 2) := by ring
  have htail_lt := cfg.sum_inv_sq_wrappedPhaseError_filter_lt j hj_pos
  have hpref_nonneg : 0 ≤ 128 * Real.pi ^ 2 * (cfg.κ / cfg.t₀) ^ 2 := by positivity
  have hsum_le :
      (∑ k ∈ wrappedPoorPhaseFinset cfg j,
        ‖cfg.qpeAmp k j‖ ^ 2 *
          (1 - Complex.re ⟪flagFn k, flagState cfg.κTilde (cfg.eig j)⟫)) ≤
        16 * Real.pi ^ 2 / 3 * (cfg.κ / cfg.t₀) ^ 2 := by
    calc (∑ k ∈ wrappedPoorPhaseFinset cfg j,
          ‖cfg.qpeAmp k j‖ ^ 2 *
            (1 - Complex.re ⟪flagFn k, flagState cfg.κTilde (cfg.eig j)⟫))
        ≤ ∑ k ∈ wrappedPoorPhaseFinset cfg j,
            128 * Real.pi ^ 2 * (cfg.κ / cfg.t₀) ^ 2 * (1 / (δ' k) ^ 2) :=
          Finset.sum_le_sum hterm
      _ = 128 * Real.pi ^ 2 * (cfg.κ / cfg.t₀) ^ 2 *
            ∑ k ∈ wrappedPoorPhaseFinset cfg j, 1 / (δ' k) ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ 128 * Real.pi ^ 2 * (cfg.κ / cfg.t₀) ^ 2 * (1 / 24) :=
          mul_le_mul_of_nonneg_left htail_lt.le hpref_nonneg
      _ = 16 * Real.pi ^ 2 / 3 * (cfg.κ / cfg.t₀) ^ 2 := by ring
  simp_rw [mul_one_sub, Finset.sum_sub_distrib] at hsum_le
  linarith

/-- Lower bound on the wrapped poor phase-approximation contribution (`δ_{k|j} < -π T`) when
`cfg.t₀ ≤ π * cfg.dimC` and `1 / cfg.κ ≤ cfg.eig j ≤ 1`. -/
theorem wrappedPoorPhase_re_inner_ge (cfg : HHLCircuit)
    (ht₀ : cfg.t₀ ≤ Real.pi * cfg.dimC) (j : Fin cfg.dimI)
    (hj_low : 1 / cfg.κ ≤ cfg.eig j) (hj_high : cfg.eig j ≤ 1) :
    (∑ k ∈ wrappedPoorPhaseFinset cfg j, ‖cfg.qpeAmp k j‖ ^ 2) -
        16 * Real.pi ^ 2 / 3 * (cfg.κ / cfg.t₀) ^ 2 ≤
      ∑ k ∈ wrappedPoorPhaseFinset cfg j,
        ‖cfg.qpeAmp k j‖ ^ 2 *
          Complex.re
            ⟪flagState cfg.κTilde (cfg.approxEig k), flagState cfg.κTilde (cfg.eig j)⟫ :=
  wrappedPoorPhase_re_inner_flagFn_ge cfg (fun k ↦ flagState cfg.κTilde (cfg.approxEig k))
    (fun k ↦ norm_flagState cfg.κTilde_pos (cfg.approxEig k)) ht₀ j hj_low hj_high

private lemma term2_re_inner_split_ge (cfg : HHLCircuit)
    (ht₀ : cfg.t₀ ≤ Real.pi * cfg.dimC) (j : Fin cfg.dimI)
    (hj_low : 1 / cfg.κ ≤ cfg.eig j) (hj_high : cfg.eig j ≤ 1) :
    (∑ k ∈ poorPhaseFinset cfg j, ‖cfg.qpeAmp k j‖ ^ 2) -
        ((6 * Real.pi ^ 2 + 1) * 2 * Real.pi ^ 2 / 9 * (cfg.κTilde / cfg.t₀) ^ 2 +
          16 * Real.pi ^ 2 / 3 * (cfg.κ / cfg.t₀) ^ 2) ≤
      ∑ k ∈ poorPhaseFinset cfg j,
        ‖cfg.qpeAmp k j‖ ^ 2 *
          Complex.re
            ⟪flagState cfg.κTilde (cfg.approxEig k), flagState cfg.κTilde (cfg.eig j)⟫ := by
  have hunw := unwrappedPoorPhase_re_inner_ge cfg ht₀ j hj_high
  have hwrap := wrappedPoorPhase_re_inner_ge cfg ht₀ j hj_low hj_high
  have hmass := sum_unwrappedPoorPhaseFinset_add_wrappedPoorPhaseFinset cfg j
    (fun k ↦ ‖cfg.qpeAmp k j‖ ^ 2)
  have hre := sum_unwrappedPoorPhaseFinset_add_wrappedPoorPhaseFinset cfg j
    (fun k ↦ ‖cfg.qpeAmp k j‖ ^ 2 *
      Complex.re ⟪flagState cfg.κTilde (cfg.approxEig k), flagState cfg.κTilde (cfg.eig j)⟫)
  linarith

/-- Lower bound on the poor phase-approximation contribution (`2π < |δ_{k|j}|`) to the real part
of the final-state inner product when `cfg.t₀ ≤ π * cfg.dimC` and `1 / cfg.κ ≤ cfg.eig j ≤ 1`. -/
theorem term2_re_inner_ge (cfg : HHLCircuit)
    (ht₀ : cfg.t₀ ≤ Real.pi * cfg.dimC) (j : Fin cfg.dimI)
    (hj_low : 1 / cfg.κ ≤ cfg.eig j) (hj_high : cfg.eig j ≤ 1) :
    (∑ k ∈ poorPhaseFinset cfg j, ‖cfg.qpeAmp k j‖ ^ 2) -
        ((6 * Real.pi ^ 2 + 1) * 2 * Real.pi ^ 2 / 9 + 16 * Real.pi ^ 2 / 3) *
          (max cfg.κTilde cfg.κ / cfg.t₀) ^ 2 ≤
      ∑ k ∈ poorPhaseFinset cfg j,
        ‖cfg.qpeAmp k j‖ ^ 2 *
          Complex.re
            ⟪flagState cfg.κTilde (cfg.approxEig k), flagState cfg.κTilde (cfg.eig j)⟫ := by
  have hsplit := term2_re_inner_split_ge cfg ht₀ j hj_low hj_high
  have hκTilde_nonneg : 0 ≤ cfg.κTilde / cfg.t₀ :=
    div_nonneg (zero_le_one.trans cfg.hκTilde) cfg.ht₀.le
  have hκ_nonneg : 0 ≤ cfg.κ / cfg.t₀ :=
    div_nonneg (zero_le_one.trans cfg.hκ) cfg.ht₀.le
  have hsq1 : (cfg.κTilde / cfg.t₀) ^ 2 ≤ (max cfg.κTilde cfg.κ / cfg.t₀) ^ 2 :=
    pow_le_pow_left₀ hκTilde_nonneg
      (div_le_div_of_nonneg_right (le_max_left _ _) cfg.ht₀.le) 2
  have hsq2 : (cfg.κ / cfg.t₀) ^ 2 ≤ (max cfg.κTilde cfg.κ / cfg.t₀) ^ 2 :=
    pow_le_pow_left₀ hκ_nonneg
      (div_le_div_of_nonneg_right (le_max_right _ _) cfg.ht₀.le) 2
  have h1 : (6 * Real.pi ^ 2 + 1) * 2 * Real.pi ^ 2 / 9 * (cfg.κTilde / cfg.t₀) ^ 2 ≤
      (6 * Real.pi ^ 2 + 1) * 2 * Real.pi ^ 2 / 9 * (max cfg.κTilde cfg.κ / cfg.t₀) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq1 (by positivity)
  have h2 : 16 * Real.pi ^ 2 / 3 * (cfg.κ / cfg.t₀) ^ 2 ≤
      16 * Real.pi ^ 2 / 3 * (max cfg.κTilde cfg.κ / cfg.t₀) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq2 (by positivity)
  linarith

/-! ### Final-State Fidelity Lower Bound and Distance Upper Bound -/

/-- Explicit universal constant in the $O(\kappa / t_0)$ final-state fidelity and distance bounds
when `cfg.κTilde ≤ Cκ * cfg.κ`. -/
noncomputable def finalStateErrorConst (Cκ : ℝ) : ℝ :=
  7 * (6 * Real.pi ^ 2 + 1) * Real.pi ^ 2 / 18 * Cκ ^ 2 + 16 * Real.pi ^ 2 / 3

theorem finalStateErrorConst_def (Cκ : ℝ) :
    finalStateErrorConst Cκ =
      7 * (6 * Real.pi ^ 2 + 1) * Real.pi ^ 2 / 18 * Cκ ^ 2 + 16 * Real.pi ^ 2 / 3 := by rfl

/-- Strict positivity `0 < finalStateErrorConst Cκ` for all `Cκ : ℝ`. -/
theorem finalStateErrorConst_pos (Cκ : ℝ) : 0 < finalStateErrorConst Cκ := by
  rw [finalStateErrorConst_def]
  positivity

private lemma kappaTilde_div_sq_le (cfg : HHLCircuit) {Cκ : ℝ} (hCκ : 0 < Cκ)
    (hκTilde : cfg.κTilde ≤ Cκ * cfg.κ) :
    (cfg.κTilde / cfg.t₀) ^ 2 ≤ Cκ ^ 2 * (cfg.κ / cfg.t₀) ^ 2 := by
  have hκTilde_nonneg : 0 ≤ cfg.κTilde / cfg.t₀ :=
    div_nonneg (zero_le_one.trans cfg.hκTilde) cfg.ht₀.le
  have hdiv_le : cfg.κTilde / cfg.t₀ ≤ Cκ * (cfg.κ / cfg.t₀) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hκTilde cfg.ht₀.le
  have _hmul_nonneg : 0 ≤ Cκ * (cfg.κ / cfg.t₀) :=
    mul_nonneg hCκ.le (div_nonneg (zero_le_one.trans cfg.hκ) cfg.ht₀.le)
  have h1 := pow_le_pow_left₀ hκTilde_nonneg hdiv_le 2
  linarith [show (Cκ * (cfg.κ / cfg.t₀)) ^ 2 = Cκ ^ 2 * (cfg.κ / cfg.t₀) ^ 2 by ring]

private lemma re_inner_flagState_avg_ge (cfg : HHLCircuit) {Cκ : ℝ} (hCκ : 0 < Cκ)
    (hκTilde : cfg.κTilde ≤ Cκ * cfg.κ) (ht₀ : cfg.t₀ ≤ Real.pi * cfg.dimC)
    (j : Fin cfg.dimI) (hj_low : 1 / cfg.κ ≤ cfg.eig j) (hj_high : cfg.eig j ≤ 1) :
    1 - finalStateErrorConst Cκ * (cfg.κ / cfg.t₀) ^ 2 ≤
      ∑ k : Fin cfg.dimC,
        ‖cfg.qpeAmp k j‖ ^ 2 *
          Complex.re
            ⟪flagState cfg.κTilde (cfg.approxEig k), flagState cfg.κTilde (cfg.eig j)⟫ := by
  have ht1 := term1_re_inner_ge cfg j
  have ht2 := term2_re_inner_split_ge cfg ht₀ j hj_low hj_high
  have hmass := sum_goodPhaseFinset_add_poorPhaseFinset cfg j (fun k ↦ ‖cfg.qpeAmp k j‖ ^ 2)
  have hre := sum_goodPhaseFinset_add_poorPhaseFinset cfg j
    (fun k ↦ ‖cfg.qpeAmp k j‖ ^ 2 *
      Complex.re ⟪flagState cfg.κTilde (cfg.approxEig k), flagState cfg.κTilde (cfg.eig j)⟫)
  rw [cfg.sum_norm_sq_qpeAmp j] at hmass
  have hcomb :
      1 - (7 * (6 * Real.pi ^ 2 + 1) * Real.pi ^ 2 / 18 * (cfg.κTilde / cfg.t₀) ^ 2 +
          16 * Real.pi ^ 2 / 3 * (cfg.κ / cfg.t₀) ^ 2) ≤
        ∑ k : Fin cfg.dimC,
          ‖cfg.qpeAmp k j‖ ^ 2 *
            Complex.re
              ⟪flagState cfg.κTilde (cfg.approxEig k), flagState cfg.κTilde (cfg.eig j)⟫ := by
    linarith
  have hscale :
      7 * (6 * Real.pi ^ 2 + 1) * Real.pi ^ 2 / 18 * (cfg.κTilde / cfg.t₀) ^ 2 ≤
        7 * (6 * Real.pi ^ 2 + 1) * Real.pi ^ 2 / 18 * (Cκ ^ 2 * (cfg.κ / cfg.t₀) ^ 2) :=
    mul_le_mul_of_nonneg_left (kappaTilde_div_sq_le cfg hCκ hκTilde) (by positivity)
  rw [finalStateErrorConst_def]
  linarith

/-- Lower bound `1 - finalStateErrorConst Cκ * (cfg.κ / cfg.t₀) ^ 2 ≤ Re ⟪Φ_f, Φ̄_f⟫` on the real
part of the inner product between the practical and ideal HHL final states. -/
theorem re_inner_practicalFinalState_idealFinalState_ge (cfg : HHLCircuit) {Cκ : ℝ}
    (hCκ : 0 < Cκ) (hκTilde : cfg.κTilde ≤ Cκ * cfg.κ)
    (ht₀ : cfg.t₀ ≤ Real.pi * cfg.dimC)
    (heig : ∀ j : Fin cfg.dimI, 1 / cfg.κ ≤ cfg.eig j ∧ cfg.eig j ≤ 1) :
    1 - finalStateErrorConst Cκ * (cfg.κ / cfg.t₀) ^ 2 ≤
      Complex.re ⟪cfg.practicalFinalState, cfg.idealFinalState⟫ := by
  rw [cfg.re_inner_practicalFinalState_idealFinalState]
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin cfg.dimI)),
      ‖cfg.beta j‖ ^ 2 * (1 - finalStateErrorConst Cκ * (cfg.κ / cfg.t₀) ^ 2) ≤
        ∑ k : Fin cfg.dimC,
          ‖cfg.beta j‖ ^ 2 * ‖cfg.qpeAmp k j‖ ^ 2 *
            Complex.re
              ⟪flagState cfg.κTilde (cfg.approxEig k), flagState cfg.κTilde (cfg.eig j)⟫ := by
    intro j _
    simp_rw [mul_assoc, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (re_inner_flagState_avg_ge cfg hCκ hκTilde ht₀ j (heig j).1 (heig j).2)
      (sq_nonneg _)
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.sum_mul, cfg.sum_norm_sq_beta, one_mul] at hsum
  exact hsum

/-- Upper bound `‖Φ_f - Φ̄_f‖ ≤ √(2 * finalStateErrorConst Cκ) * (cfg.κ / cfg.t₀)` on the
Hilbert-space distance between the practical and ideal HHL final states without post-selection. -/
theorem norm_practicalFinalState_sub_idealFinalState_le (cfg : HHLCircuit) {Cκ : ℝ}
    (hCκ : 0 < Cκ) (hκTilde : cfg.κTilde ≤ Cκ * cfg.κ)
    (ht₀ : cfg.t₀ ≤ Real.pi * cfg.dimC)
    (heig : ∀ j : Fin cfg.dimI, 1 / cfg.κ ≤ cfg.eig j ∧ cfg.eig j ≤ 1) :
    ‖cfg.practicalFinalState - cfg.idealFinalState‖ ≤
      Real.sqrt (2 * finalStateErrorConst Cκ) * (cfg.κ / cfg.t₀) := by
  rw [norm_sub_eq_of_norm_eq_one cfg.norm_practicalFinalState cfg.norm_idealFinalState]
  have hre := re_inner_practicalFinalState_idealFinalState_ge cfg hCκ hκTilde ht₀ heig
  have hrad : 2 * (1 - Complex.re ⟪cfg.practicalFinalState, cfg.idealFinalState⟫) ≤
      (2 * finalStateErrorConst Cκ) * (cfg.κ / cfg.t₀) ^ 2 := by
    linarith
  have hsqrt := Real.sqrt_le_sqrt hrad
  have hconst_nonneg : 0 ≤ 2 * finalStateErrorConst Cκ :=
    mul_nonneg (by norm_num) (finalStateErrorConst_pos Cκ).le
  have hratio_nonneg : 0 ≤ cfg.κ / cfg.t₀ :=
    div_nonneg (zero_le_one.trans cfg.hκ) cfg.ht₀.le
  rw [Real.sqrt_mul hconst_nonneg, Real.sqrt_sq hratio_nonneg] at hsqrt
  exact hsqrt

/-! ### Clock-Cutoff Final-State Error Bounds -/

/-- Exact state-vector equality `cfg.practicalFinalStateCutoff K = cfg.practicalFinalState` in the
full-range regime `cfg.dimC - 1 ≤ K`, where every clock basis index `k : Fin cfg.dimC` satisfies
`(k : ℕ) ≤ K`. -/
theorem practicalFinalStateCutoff_eq_practicalFinalState (cfg : HHLCircuit) (K : ℕ)
    (hK : cfg.dimC - 1 ≤ K) :
    cfg.practicalFinalStateCutoff K = cfg.practicalFinalState := by
  rw [cfg.practicalFinalStateCutoff_def, cfg.practicalFinalState_def,
    cfg.preInvQPEStateCutoff_def, cfg.preInvQPEState_def]
  have hfn : (fun k : Fin cfg.dimC ↦ flagStateCutoff cfg.κTilde K k (cfg.approxEig k)) =
      fun k : Fin cfg.dimC ↦ flagState cfg.κTilde (cfg.approxEig k) := by
    funext k
    have hk : (k : ℕ) ≤ K := Nat.le_trans (Nat.le_sub_one_of_lt k.isLt) hK
    rw [flagStateCutoff_def, ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
  rw [hfn]

/-- Exact inner-product equality
`⟪cfg.practicalFinalStateCutoff K, cfg.idealFinalState⟫ =
⟪cfg.practicalFinalState, cfg.idealFinalState⟫` in the full-range regime `cfg.dimC - 1 ≤ K`, where
every clock basis index `k : Fin cfg.dimC` satisfies `(k : ℕ) ≤ K`. -/
theorem inner_practicalFinalStateCutoff_idealFinalState_eq_of_ge (cfg : HHLCircuit) (K : ℕ)
    (hK : cfg.dimC - 1 ≤ K) :
    ⟪cfg.practicalFinalStateCutoff K, cfg.idealFinalState⟫ =
      ⟪cfg.practicalFinalState, cfg.idealFinalState⟫ := by
  rw [practicalFinalStateCutoff_eq_practicalFinalState cfg K hK]

/-- Exact final-state distance equality
`‖cfg.practicalFinalStateCutoff K - cfg.idealFinalState‖ =
‖cfg.practicalFinalState - cfg.idealFinalState‖` in the full-range regime `cfg.dimC - 1 ≤ K`. -/
theorem norm_practicalFinalStateCutoff_sub_idealFinalState_eq_of_ge (cfg : HHLCircuit) (K : ℕ)
    (hK : cfg.dimC - 1 ≤ K) :
    ‖cfg.practicalFinalStateCutoff K - cfg.idealFinalState‖ =
      ‖cfg.practicalFinalState - cfg.idealFinalState‖ := by
  rw [norm_sub_eq_of_norm_eq_one (cfg.norm_practicalFinalStateCutoff K) cfg.norm_idealFinalState,
    norm_sub_eq_of_norm_eq_one cfg.norm_practicalFinalState cfg.norm_idealFinalState,
    inner_practicalFinalStateCutoff_idealFinalState_eq_of_ge cfg K hK]

/-- Fidelity lower bound for the clock-cutoff HHL circuit in the full-range regime
`cfg.dimC - 1 ≤ K`. -/
theorem re_inner_practicalFinalStateCutoff_idealFinalState_ge_of_ge (cfg : HHLCircuit) (K : ℕ)
    {Cκ : ℝ} (hCκ : 0 < Cκ) (hκTilde : cfg.κTilde ≤ Cκ * cfg.κ)
    (ht₀ : cfg.t₀ ≤ Real.pi * cfg.dimC) (hK : cfg.dimC - 1 ≤ K)
    (heig : ∀ j : Fin cfg.dimI, 1 / cfg.κ ≤ cfg.eig j ∧ cfg.eig j ≤ 1) :
    1 - finalStateErrorConst Cκ * (cfg.κ / cfg.t₀) ^ 2 ≤
      Complex.re ⟪cfg.practicalFinalStateCutoff K, cfg.idealFinalState⟫ := by
  rw [inner_practicalFinalStateCutoff_idealFinalState_eq_of_ge cfg K hK]
  exact re_inner_practicalFinalState_idealFinalState_ge cfg hCκ hκTilde ht₀ heig

/-- Distance upper bound
`‖Φ_f^{cutoff} - Φ̄_f‖ ≤ √(2 * finalStateErrorConst Cκ) * (cfg.κ / cfg.t₀)` for the clock-cutoff
HHL circuit in the full-range regime `cfg.dimC - 1 ≤ K`. -/
theorem norm_practicalFinalStateCutoff_sub_idealFinalState_le_of_ge (cfg : HHLCircuit) (K : ℕ)
    {Cκ : ℝ} (hCκ : 0 < Cκ) (hκTilde : cfg.κTilde ≤ Cκ * cfg.κ)
    (ht₀ : cfg.t₀ ≤ Real.pi * cfg.dimC) (hK : cfg.dimC - 1 ≤ K)
    (heig : ∀ j : Fin cfg.dimI, 1 / cfg.κ ≤ cfg.eig j ∧ cfg.eig j ≤ 1) :
    ‖cfg.practicalFinalStateCutoff K - cfg.idealFinalState‖ ≤
      Real.sqrt (2 * finalStateErrorConst Cκ) * (cfg.κ / cfg.t₀) := by
  rw [norm_practicalFinalStateCutoff_sub_idealFinalState_eq_of_ge cfg K hK]
  exact norm_practicalFinalState_sub_idealFinalState_le cfg hCκ hκTilde ht₀ heig

/-- Explicit universal constant in the $O(\kappa / t_0)$ fidelity and distance bounds for the
strict half-spectrum clock-cutoff circuit (`0 < γ < 1/2`, `t₀ ≤ 2π γ T`, `T ≤ 2 K`). -/
noncomputable def cutoffFinalStateErrorConst (Cκ γ : ℝ) : ℝ :=
  finalStateErrorConst Cκ + 32 * Real.pi ^ 2 / 3 * (2 * γ / (1 - 2 * γ)) ^ 2

theorem cutoffFinalStateErrorConst_def (Cκ γ : ℝ) :
    cutoffFinalStateErrorConst Cκ γ =
      finalStateErrorConst Cκ + 32 * Real.pi ^ 2 / 3 * (2 * γ / (1 - 2 * γ)) ^ 2 := by rfl

/-- Strict positivity `0 < cutoffFinalStateErrorConst Cκ γ` for all `Cκ, γ : ℝ`. -/
theorem cutoffFinalStateErrorConst_pos (Cκ γ : ℝ) : 0 < cutoffFinalStateErrorConst Cκ γ := by
  have h1 := finalStateErrorConst_pos Cκ
  have h2 : 0 ≤ 32 * Real.pi ^ 2 / 3 * (2 * γ / (1 - 2 * γ)) ^ 2 := by positivity
  rw [cutoffFinalStateErrorConst_def]
  linarith

private lemma cutoff_phaseError_lt_of_gt (cfg : HHLCircuit) {K : ℕ} {γ : ℝ}
    (_hγ0 : 0 < γ) (ht₀ : cfg.t₀ ≤ 2 * Real.pi * γ * cfg.dimC) (hK : cfg.dimC ≤ 2 * K)
    {j : Fin cfg.dimI} (hj_low : 1 / cfg.κ ≤ cfg.eig j) (hj_high : cfg.eig j ≤ 1)
    {k : Fin cfg.dimC} (hk : K < (k : ℕ)) :
    cfg.phaseError k j < -Real.pi * ((1 - 2 * γ) * cfg.dimC) := by
  have hj_pos : 0 < cfg.eig j := lt_of_lt_of_le (one_div_pos.mpr cfg.κ_pos) hj_low
  have hk2_nat : cfg.dimC < 2 * (k : ℕ) := by omega
  have hk2 : (cfg.dimC : ℝ) < 2 * (k : ℝ) := by exact_mod_cast hk2_nat
  have hpi_k : Real.pi * cfg.dimC < 2 * Real.pi * (k : ℝ) := by
    nlinarith [Real.pi_pos]
  have heig_t₀ : cfg.eig j * cfg.t₀ ≤ 2 * Real.pi * γ * cfg.dimC := by
    have h := mul_le_mul hj_high ht₀ cfg.ht₀.le zero_le_one
    linarith
  rw [cfg.phaseError_def]
  linarith [hj_pos]

private lemma re_inner_flagStateCutoff_avg_ge_of_two_lt (cfg : HHLCircuit) (K : ℕ) {Cκ γ : ℝ}
    (hCκ : 0 < Cκ) (hκTilde : cfg.κTilde ≤ Cκ * cfg.κ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    (ht₀ : cfg.t₀ ≤ 2 * Real.pi * γ * cfg.dimC) (hK : cfg.dimC ≤ 2 * K)
    (hgap : 2 < (1 - 2 * γ) * cfg.dimC)
    (j : Fin cfg.dimI) (hj_low : 1 / cfg.κ ≤ cfg.eig j) (hj_high : cfg.eig j ≤ 1) :
    1 - cutoffFinalStateErrorConst Cκ γ * (cfg.κ / cfg.t₀) ^ 2 ≤
      ∑ k : Fin cfg.dimC,
        ‖cfg.qpeAmp k j‖ ^ 2 *
          Complex.re ⟪flagStateCutoff cfg.κTilde K k (cfg.approxEig k),
            flagState cfg.κTilde (cfg.eig j)⟫ := by
  have hγ12 : 0 < 1 - 2 * γ := by linarith
  have ht₀_pi : cfg.t₀ ≤ Real.pi * cfg.dimC := by
    have h2γ : 2 * γ ≤ 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_right h2γ (by positivity : (0 : ℝ) ≤ Real.pi * cfg.dimC)
    linarith
  have hgood_eq :
      (∑ k ∈ goodPhaseFinset cfg j,
        ‖cfg.qpeAmp k j‖ ^ 2 *
          Complex.re ⟪flagStateCutoff cfg.κTilde K k (cfg.approxEig k),
            flagState cfg.κTilde (cfg.eig j)⟫) =
      ∑ k ∈ goodPhaseFinset cfg j,
        ‖cfg.qpeAmp k j‖ ^ 2 *
          Complex.re
            ⟪flagState cfg.κTilde (cfg.approxEig k), flagState cfg.κTilde (cfg.eig j)⟫ := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [mem_goodPhaseFinset] at hk
    have hk_le : (k : ℕ) ≤ K := by
      by_contra hnot
      have hk_gt : K < (k : ℕ) := Nat.lt_of_not_ge hnot
      have hlt := cutoff_phaseError_lt_of_gt cfg hγ0 ht₀ hK hj_low hj_high hk_gt
      have h2pi_lt : 2 * Real.pi < Real.pi * ((1 - 2 * γ) * cfg.dimC) := by
        nlinarith [Real.pi_pos]
      have hneg : cfg.phaseError k j < 0 := by linarith [Real.pi_pos]
      rw [abs_of_neg hneg] at hk
      linarith
    rw [flagStateCutoff_def, ite_eq_left_iff.mpr (fun h ↦ absurd hk_le h)]
  have ht1 :
      (∑ k ∈ goodPhaseFinset cfg j, ‖cfg.qpeAmp k j‖ ^ 2) -
          (6 * Real.pi ^ 2 + 1) * Real.pi ^ 2 / 6 * (cfg.κTilde / cfg.t₀) ^ 2 ≤
        ∑ k ∈ goodPhaseFinset cfg j,
          ‖cfg.qpeAmp k j‖ ^ 2 *
            Complex.re ⟪flagStateCutoff cfg.κTilde K k (cfg.approxEig k),
              flagState cfg.κTilde (cfg.eig j)⟫ := by
    rw [hgood_eq]
    exact term1_re_inner_ge cfg j
  have hwrap := wrappedPoorPhase_re_inner_flagFn_ge cfg
    (fun k ↦ flagStateCutoff cfg.κTilde K k (cfg.approxEig k))
    (fun k ↦ norm_flagStateCutoff cfg.κTilde_pos K k (cfg.approxEig k))
    ht₀_pi j hj_low hj_high
  let C_unw : ℝ :=
    (6 * Real.pi ^ 2 + 1) * 8 * Real.pi ^ 2 / 3 * (cfg.κTilde / cfg.t₀) ^ 2 +
      128 * Real.pi ^ 2 * (2 * γ / (1 - 2 * γ)) ^ 2 * (cfg.κ / cfg.t₀) ^ 2
  have hterm_unw : ∀ k ∈ unwrappedPoorPhaseFinset cfg j,
      ‖cfg.qpeAmp k j‖ ^ 2 *
          (1 - Complex.re ⟪flagStateCutoff cfg.κTilde K k (cfg.approxEig k),
            flagState cfg.κTilde (cfg.eig j)⟫) ≤
        C_unw * (1 / cfg.phaseError k j ^ 2) := by
    intro k hk
    obtain ⟨hamp_sq, hlip_term⟩ := unwrappedPoorPhase_term_le cfg ht₀_pi j hj_high hk
    rcases le_or_gt (k : ℕ) K with hk_le | hk_gt
    · rw [flagStateCutoff_def, ite_eq_left_iff.mpr (fun h ↦ absurd hk_le h)]
      have hextra :
          0 ≤ 128 * Real.pi ^ 2 * (2 * γ / (1 - 2 * γ)) ^ 2 * (cfg.κ / cfg.t₀) ^ 2 *
            (1 / cfg.phaseError k j ^ 2) := by positivity
      dsimp [C_unw]
      linarith
    · have hlt := cutoff_phaseError_lt_of_gt cfg hγ0 ht₀ hK hj_low hj_high hk_gt
      have hgap_pos : 0 < Real.pi * ((1 - 2 * γ) * cfg.dimC) := by positivity
      have hneg : cfg.phaseError k j < 0 := by linarith
      have habs_gt : Real.pi * ((1 - 2 * γ) * cfg.dimC) < |cfg.phaseError k j| := by
        rw [abs_of_neg hneg]
        linarith
      let r : ℝ := ((1 - 2 * γ) / (2 * γ)) * (cfg.t₀ / cfg.κ)
      have hκ_pos : 0 < cfg.κ := cfg.κ_pos
      have hr_pos : 0 < r := by dsimp [r]; positivity [cfg.ht₀]
      have hr_le_t₀ : r ≤ ((1 - 2 * γ) / (2 * γ)) * cfg.t₀ := by
        dsimp [r]
        exact mul_le_mul_of_nonneg_left (div_le_self cfg.ht₀.le cfg.hκ) (by positivity)
      have ht₀_scaled : ((1 - 2 * γ) / (2 * γ)) * cfg.t₀ ≤
          Real.pi * ((1 - 2 * γ) * cfg.dimC) := by
        have hmul := mul_le_mul_of_nonneg_left ht₀ (by positivity : 0 ≤ (1 - 2 * γ) / (2 * γ))
        have hrhs : ((1 - 2 * γ) / (2 * γ)) * (2 * Real.pi * γ * cfg.dimC) =
            Real.pi * ((1 - 2 * γ) * cfg.dimC) := by
          field_simp [hγ0.ne']
        linarith
      have hr_le : r ≤ |cfg.phaseError k j| := (hr_le_t₀.trans ht₀_scaled).trans habs_gt.le
      have hsq_r : r ^ 2 ≤ cfg.phaseError k j ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ hr_pos.le hr_le 2
      have hinv_le : 1 / cfg.phaseError k j ^ 2 ≤
          (2 * γ / (1 - 2 * γ)) ^ 2 * (cfg.κ / cfg.t₀) ^ 2 := by
        have h1 := one_div_le_one_div_of_le (sq_pos_of_pos hr_pos) hsq_r
        have hrew : 1 / r ^ 2 = (2 * γ / (1 - 2 * γ)) ^ 2 * (cfg.κ / cfg.t₀) ^ 2 := by
          dsimp [r]
          field_simp [hγ0.ne', hγ12.ne', cfg.ht₀.ne', hκ_pos.ne']
        linarith
      have hinner_le :
          1 - Complex.re ⟪flagStateCutoff cfg.κTilde K k (cfg.approxEig k),
            flagState cfg.κTilde (cfg.eig j)⟫ ≤ 2 :=
        one_sub_re_inner_le_two
          (norm_flagStateCutoff cfg.κTilde_pos K k (cfg.approxEig k))
          (norm_flagState cfg.κTilde_pos (cfg.eig j))
      have hcoef_nonneg : 0 ≤ 128 * Real.pi ^ 2 / cfg.phaseError k j ^ 2 := by positivity
      have hcut_term :
          ‖cfg.qpeAmp k j‖ ^ 2 *
              (1 - Complex.re ⟪flagStateCutoff cfg.κTilde K k (cfg.approxEig k),
                flagState cfg.κTilde (cfg.eig j)⟫) ≤
            128 * Real.pi ^ 2 * (2 * γ / (1 - 2 * γ)) ^ 2 * (cfg.κ / cfg.t₀) ^ 2 *
              (1 / cfg.phaseError k j ^ 2) := by
        calc ‖cfg.qpeAmp k j‖ ^ 2 *
              (1 - Complex.re ⟪flagStateCutoff cfg.κTilde K k (cfg.approxEig k),
                flagState cfg.κTilde (cfg.eig j)⟫)
            ≤ ‖cfg.qpeAmp k j‖ ^ 2 * 2 :=
              mul_le_mul_of_nonneg_left hinner_le (sq_nonneg _)
          _ ≤ (8 * Real.pi / cfg.phaseError k j ^ 2) ^ 2 * 2 :=
              mul_le_mul_of_nonneg_right hamp_sq (by norm_num)
          _ = (128 * Real.pi ^ 2 / cfg.phaseError k j ^ 2) * (1 / cfg.phaseError k j ^ 2) := by
              ring
          _ ≤ (128 * Real.pi ^ 2 / cfg.phaseError k j ^ 2) *
                ((2 * γ / (1 - 2 * γ)) ^ 2 * (cfg.κ / cfg.t₀) ^ 2) :=
              mul_le_mul_of_nonneg_left hinv_le hcoef_nonneg
          _ = 128 * Real.pi ^ 2 * (2 * γ / (1 - 2 * γ)) ^ 2 * (cfg.κ / cfg.t₀) ^ 2 *
                (1 / cfg.phaseError k j ^ 2) := by ring
      have hextra :
          0 ≤ (6 * Real.pi ^ 2 + 1) * 8 * Real.pi ^ 2 / 3 * (cfg.κTilde / cfg.t₀) ^ 2 *
            (1 / cfg.phaseError k j ^ 2) := by positivity
      dsimp [C_unw]
      linarith
  have hsub_sum : (∑ k ∈ unwrappedPoorPhaseFinset cfg j, 1 / cfg.phaseError k j ^ 2) ≤
      ∑ k ∈ poorPhaseFinset cfg j, 1 / cfg.phaseError k j ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk ↦ (mem_poorPhaseFinset).mpr (mem_unwrappedPoorPhaseFinset.mp hk).1)
      (fun _ _ _ ↦ by positivity)
  have htail_lt := lt_of_le_of_lt hsub_sum (cfg.sum_inv_sq_phaseError_filter_lt j)
  have hC_unw_nonneg : 0 ≤ C_unw := by dsimp [C_unw]; positivity
  have hunw_le :
      (∑ k ∈ unwrappedPoorPhaseFinset cfg j,
        ‖cfg.qpeAmp k j‖ ^ 2 *
          (1 - Complex.re ⟪flagStateCutoff cfg.κTilde K k (cfg.approxEig k),
            flagState cfg.κTilde (cfg.eig j)⟫)) ≤ C_unw * (1 / 12) := by
    calc (∑ k ∈ unwrappedPoorPhaseFinset cfg j,
          ‖cfg.qpeAmp k j‖ ^ 2 *
            (1 - Complex.re ⟪flagStateCutoff cfg.κTilde K k (cfg.approxEig k),
              flagState cfg.κTilde (cfg.eig j)⟫))
        ≤ ∑ k ∈ unwrappedPoorPhaseFinset cfg j, C_unw * (1 / cfg.phaseError k j ^ 2) :=
          Finset.sum_le_sum hterm_unw
      _ = C_unw * ∑ k ∈ unwrappedPoorPhaseFinset cfg j, 1 / cfg.phaseError k j ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ C_unw * (1 / 12) := mul_le_mul_of_nonneg_left htail_lt.le hC_unw_nonneg
  simp_rw [mul_one_sub, Finset.sum_sub_distrib] at hunw_le
  have hunw :
      (∑ k ∈ unwrappedPoorPhaseFinset cfg j, ‖cfg.qpeAmp k j‖ ^ 2) -
          ((6 * Real.pi ^ 2 + 1) * 2 * Real.pi ^ 2 / 9 * (cfg.κTilde / cfg.t₀) ^ 2 +
            32 * Real.pi ^ 2 / 3 * (2 * γ / (1 - 2 * γ)) ^ 2 * (cfg.κ / cfg.t₀) ^ 2) ≤
        ∑ k ∈ unwrappedPoorPhaseFinset cfg j,
          ‖cfg.qpeAmp k j‖ ^ 2 *
            Complex.re ⟪flagStateCutoff cfg.κTilde K k (cfg.approxEig k),
              flagState cfg.κTilde (cfg.eig j)⟫ := by
    have hC12 : C_unw * (1 / 12) =
        (6 * Real.pi ^ 2 + 1) * 2 * Real.pi ^ 2 / 9 * (cfg.κTilde / cfg.t₀) ^ 2 +
          32 * Real.pi ^ 2 / 3 * (2 * γ / (1 - 2 * γ)) ^ 2 * (cfg.κ / cfg.t₀) ^ 2 := by
      dsimp [C_unw]; ring
    linarith
  have hmass_poor := sum_unwrappedPoorPhaseFinset_add_wrappedPoorPhaseFinset cfg j
    (fun k ↦ ‖cfg.qpeAmp k j‖ ^ 2)
  have hre_poor := sum_unwrappedPoorPhaseFinset_add_wrappedPoorPhaseFinset cfg j
    (fun k ↦ ‖cfg.qpeAmp k j‖ ^ 2 *
      Complex.re ⟪flagStateCutoff cfg.κTilde K k (cfg.approxEig k),
        flagState cfg.κTilde (cfg.eig j)⟫)
  have hmass_all := sum_goodPhaseFinset_add_poorPhaseFinset cfg j (fun k ↦ ‖cfg.qpeAmp k j‖ ^ 2)
  have hre_all := sum_goodPhaseFinset_add_poorPhaseFinset cfg j
    (fun k ↦ ‖cfg.qpeAmp k j‖ ^ 2 *
      Complex.re ⟪flagStateCutoff cfg.κTilde K k (cfg.approxEig k),
        flagState cfg.κTilde (cfg.eig j)⟫)
  rw [cfg.sum_norm_sq_qpeAmp j] at hmass_all
  have hscale :
      7 * (6 * Real.pi ^ 2 + 1) * Real.pi ^ 2 / 18 * (cfg.κTilde / cfg.t₀) ^ 2 ≤
        7 * (6 * Real.pi ^ 2 + 1) * Real.pi ^ 2 / 18 * (Cκ ^ 2 * (cfg.κ / cfg.t₀) ^ 2) :=
    mul_le_mul_of_nonneg_left (kappaTilde_div_sq_le cfg hCκ hκTilde) (by positivity)
  rw [cutoffFinalStateErrorConst_def, finalStateErrorConst_def]
  linarith

/-- Fidelity lower bound `1 - cutoffFinalStateErrorConst Cκ γ * (cfg.κ / cfg.t₀) ^ 2 ≤
Re ⟪Φ_f^{cutoff}, Φ̄_f⟫` for the clock-cutoff HHL circuit in the strict half-spectrum truncation
regime `0 < γ < 1/2`, `cfg.t₀ ≤ 2π γ cfg.dimC`, and `cfg.dimC ≤ 2 * K`. -/
theorem re_inner_practicalFinalStateCutoff_idealFinalState_ge (cfg : HHLCircuit) (K : ℕ)
    {Cκ γ : ℝ} (hCκ : 0 < Cκ) (hκTilde : cfg.κTilde ≤ Cκ * cfg.κ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    (ht₀ : cfg.t₀ ≤ 2 * Real.pi * γ * cfg.dimC) (hK : cfg.dimC ≤ 2 * K)
    (heig : ∀ j : Fin cfg.dimI, 1 / cfg.κ ≤ cfg.eig j ∧ cfg.eig j ≤ 1) :
    1 - cutoffFinalStateErrorConst Cκ γ * (cfg.κ / cfg.t₀) ^ 2 ≤
      Complex.re ⟪cfg.practicalFinalStateCutoff K, cfg.idealFinalState⟫ := by
  rcases le_or_gt ((1 - 2 * γ) * cfg.dimC) 2 with hsmall | hgap
  · have hγ12 : 0 < 1 - 2 * γ := by linarith
    have ht₀_mul : (1 - 2 * γ) * cfg.t₀ ≤ 4 * Real.pi * γ * cfg.κ := by
      have h1 : (1 - 2 * γ) * cfg.t₀ ≤ (1 - 2 * γ) * (2 * Real.pi * γ * cfg.dimC) :=
        mul_le_mul_of_nonneg_left ht₀ hγ12.le
      have h2 : (1 - 2 * γ) * (2 * Real.pi * γ * cfg.dimC) ≤ 4 * Real.pi * γ := by
        have hmul := mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ 2 * Real.pi * γ)
        linarith
      have h3 : 4 * Real.pi * γ ≤ 4 * Real.pi * γ * cfg.κ :=
        le_mul_of_one_le_right (by positivity) cfg.hκ
      linarith
    have hone_le : 1 ≤ 2 * Real.pi * (2 * γ / (1 - 2 * γ)) * (cfg.κ / cfg.t₀) := by
      have hden_pos : 0 < (1 - 2 * γ) * cfg.t₀ := mul_pos hγ12 cfg.ht₀
      have hdiv : 1 ≤ (4 * Real.pi * γ * cfg.κ) / ((1 - 2 * γ) * cfg.t₀) :=
        (one_le_div hden_pos).mpr ht₀_mul
      have hrew : (4 * Real.pi * γ * cfg.κ) / ((1 - 2 * γ) * cfg.t₀) =
          2 * Real.pi * (2 * γ / (1 - 2 * γ)) * (cfg.κ / cfg.t₀) := by
        field_simp [hγ12.ne', cfg.ht₀.ne']
        ring
      linarith
    have hsq_ge : 1 ≤ 4 * Real.pi ^ 2 * (2 * γ / (1 - 2 * γ)) ^ 2 * (cfg.κ / cfg.t₀) ^ 2 := by
      have h1 := pow_le_pow_left₀ zero_le_one hone_le 2
      linarith [show (2 * Real.pi * (2 * γ / (1 - 2 * γ)) * (cfg.κ / cfg.t₀)) ^ 2 =
        4 * Real.pi ^ 2 * (2 * γ / (1 - 2 * γ)) ^ 2 * (cfg.κ / cfg.t₀) ^ 2 by ring]
    have htwo_le : 2 ≤ cutoffFinalStateErrorConst Cκ γ * (cfg.κ / cfg.t₀) ^ 2 := by
      have hbase_pos := finalStateErrorConst_pos Cκ
      have hbase_nonneg : 0 ≤ finalStateErrorConst Cκ * (cfg.κ / cfg.t₀) ^ 2 := by positivity
      have hextra_nonneg :
          0 ≤ (8 * Real.pi ^ 2 / 3) * (2 * γ / (1 - 2 * γ)) ^ 2 * (cfg.κ / cfg.t₀) ^ 2 := by
        positivity
      rw [cutoffFinalStateErrorConst_def]
      linarith
    have hloss_le :
        1 - Complex.re ⟪cfg.practicalFinalStateCutoff K, cfg.idealFinalState⟫ ≤ 2 :=
      one_sub_re_inner_le_two (cfg.norm_practicalFinalStateCutoff K) cfg.norm_idealFinalState
    linarith
  · rw [cfg.re_inner_practicalFinalStateCutoff_idealFinalState K]
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin cfg.dimI)),
        ‖cfg.beta j‖ ^ 2 * (1 - cutoffFinalStateErrorConst Cκ γ * (cfg.κ / cfg.t₀) ^ 2) ≤
          ∑ k : Fin cfg.dimC,
            ‖cfg.beta j‖ ^ 2 * ‖cfg.qpeAmp k j‖ ^ 2 *
              Complex.re ⟪flagStateCutoff cfg.κTilde K k (cfg.approxEig k),
                flagState cfg.κTilde (cfg.eig j)⟫ := by
      intro j _
      simp_rw [mul_assoc, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (re_inner_flagStateCutoff_avg_ge_of_two_lt cfg K hCκ hκTilde hγ0 hγ1 ht₀ hK hgap
          j (heig j).1 (heig j).2)
        (sq_nonneg _)
    have hsum := Finset.sum_le_sum hterm
    rw [← Finset.sum_mul, cfg.sum_norm_sq_beta, one_mul] at hsum
    exact hsum

/-- Distance upper bound
`‖Φ_f^{cutoff} - Φ̄_f‖ ≤ √(2 * cutoffFinalStateErrorConst Cκ γ) * (cfg.κ / cfg.t₀)` for the
clock-cutoff HHL circuit in the strict half-spectrum truncation regime `0 < γ < 1/2`,
`cfg.t₀ ≤ 2π γ cfg.dimC`, and `cfg.dimC ≤ 2 * K`. -/
theorem norm_practicalFinalStateCutoff_sub_idealFinalState_le (cfg : HHLCircuit) (K : ℕ)
    {Cκ γ : ℝ} (hCκ : 0 < Cκ) (hκTilde : cfg.κTilde ≤ Cκ * cfg.κ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    (ht₀ : cfg.t₀ ≤ 2 * Real.pi * γ * cfg.dimC) (hK : cfg.dimC ≤ 2 * K)
    (heig : ∀ j : Fin cfg.dimI, 1 / cfg.κ ≤ cfg.eig j ∧ cfg.eig j ≤ 1) :
    ‖cfg.practicalFinalStateCutoff K - cfg.idealFinalState‖ ≤
      Real.sqrt (2 * cutoffFinalStateErrorConst Cκ γ) * (cfg.κ / cfg.t₀) := by
  rw [norm_sub_eq_of_norm_eq_one (cfg.norm_practicalFinalStateCutoff K) cfg.norm_idealFinalState]
  have hre := re_inner_practicalFinalStateCutoff_idealFinalState_ge cfg K hCκ hκTilde hγ0 hγ1
    ht₀ hK heig
  have hrad : 2 * (1 - Complex.re ⟪cfg.practicalFinalStateCutoff K, cfg.idealFinalState⟫) ≤
      (2 * cutoffFinalStateErrorConst Cκ γ) * (cfg.κ / cfg.t₀) ^ 2 := by
    linarith
  have hsqrt := Real.sqrt_le_sqrt hrad
  have hconst_nonneg : 0 ≤ 2 * cutoffFinalStateErrorConst Cκ γ :=
    mul_nonneg (by norm_num) (cutoffFinalStateErrorConst_pos Cκ γ).le
  have hratio_nonneg : 0 ≤ cfg.κ / cfg.t₀ :=
    div_nonneg (zero_le_one.trans cfg.hκ) cfg.ht₀.le
  rw [Real.sqrt_mul hconst_nonneg, Real.sqrt_sq hratio_nonneg] at hsqrt
  exact hsqrt

end Papers.arxiv_2401_17182
