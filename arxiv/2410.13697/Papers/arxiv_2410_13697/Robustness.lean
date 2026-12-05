module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davor Dragičević, César M. Silva, Helder
   Vilarinho, "Admissibility and generalized nonuniform dichotomies for nonautonomous random
   dynamical systems", arXiv:2410.13697, https://arxiv.org/abs/2410.13697, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129441. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13697.DichotomyToAdmissibility
public import Papers.arxiv_2410_13697.ConverseDichotomy

import Mathlib.Topology.MetricSpace.Contracting

/-!
# Robustness of $\mu$-Dichotomies Under Small Perturbations

Formalizes Section 4 (`\label{se:robustness}`, `main.tex` lines 1306--1397) of `arXiv:2410.13697`:
persistence of admissibility under small one-step linear cocycle perturbations via Banach's
fixed point theorem on $\mathcal{Y}_C^\Pi(\tilde{\Omega})$,
persistence of bounded $\mu$-growth via variation of constants and discrete Gronwall's inequality,
and concrete witness-level and measure-theoretic robustness of $\mu$-dichotomies, proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_13697.isAdmissible_of_perturbation`: persistence of `IsAdmissible` under
  one-step perturbations bounded by `c ℓ ω / growthRatio μ_rate (ℓ + 1)` with `c ≤ ρ * C` and
  `ρ * ‖admissSolutionOp hadm‖ < 1`.
- `Papers.arxiv_2410_13697.cocycle_variation_of_constants`: discrete variation-of-constants
  formula relating iterates of two linear NRDS `Ψ` and `Φ`.
- `Papers.arxiv_2410_13697.hasBoundedGrowthOn_of_perturbation`: persistence of
  `HasBoundedGrowthOn` under one-step perturbations with `c ℓ ω < 1 / (2 * M ℓ ω)`.
- `Papers.arxiv_2410_13697.HasMuDichotomyOn.exists_perturbation_radius`,
  `Papers.arxiv_2410_13697.muDichotomy_robustness`: concrete witness-level and full-measure
  robustness of $\mu$-dichotomies.
- `Papers.arxiv_2410_13697.HasBoundedGrowthOn.restrict`,
  `Papers.arxiv_2410_13697.HasMuDichotomyOn.restrict`: restriction of bounded growth and
  $\mu$-dichotomy witnesses to smaller $\theta$-invariant subsets.

## Source correspondence

- `main.tex`, lines 1308--1365:
  `isAdmissible_of_perturbation`.
- `main.tex`, lines 1366--1395:
  `cocycle_variation_of_constants`, `hasBoundedGrowthOn_of_perturbation`.
- `main.tex`, lines 1308--1397:
  `HasMuDichotomyOn.exists_perturbation_radius`, `muDichotomy_robustness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_13697

open Filter MeasureTheory Set TopologicalSpace Dynamics

/-! ### Discrete Gronwall inequality -/

private lemma one_add_sum_mul_prod_eq_prod (α : ℕ → ℝ) (n : ℕ) :
    1 + ∑ j ∈ Finset.range n, α j * (∏ i ∈ Finset.range j, (1 + α i)) =
      ∏ i ∈ Finset.range n, (1 + α i) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, Finset.prod_range_succ]
    ring

private lemma prod_one_add_le_exp_sum {α : ℕ → ℝ} (hα : ∀ j, 0 ≤ α j) (n : ℕ) :
    (∏ j ∈ Finset.range n, (1 + α j)) ≤ Real.exp (∑ j ∈ Finset.range n, α j) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, Real.exp_add]
    exact mul_le_mul ih (by linarith [Real.add_one_le_exp (α k)])
      (by linarith [hα k]) (Real.exp_nonneg _)

private lemma discrete_gronwall_le_exp {u α : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A) (hα : ∀ j, 0 ≤ α j)
    (hu : ∀ n, u n ≤ A + ∑ j ∈ Finset.range n, α j * u j) (n : ℕ) :
    u n ≤ A * Real.exp (∑ j ∈ Finset.range n, α j) := by
  have hprod : ∀ m, u m ≤ A * ∏ i ∈ Finset.range m, (1 + α i) := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind k ih =>
      calc u k ≤ A + ∑ j ∈ Finset.range k, α j * u j := hu k
        _ ≤ A + ∑ j ∈ Finset.range k, α j * (A * ∏ i ∈ Finset.range j, (1 + α i)) :=
            add_le_add le_rfl (Finset.sum_le_sum fun j hj ↦
              mul_le_mul_of_nonneg_left (ih j (Finset.mem_range.mp hj)) (hα j))
        _ = A * (1 + ∑ j ∈ Finset.range k, α j * ∏ i ∈ Finset.range j, (1 + α i)) := by
            rw [mul_add, mul_one, Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = A * ∏ i ∈ Finset.range k, (1 + α i) := by rw [one_add_sum_mul_prod_eq_prod]
  exact (hprod n).trans (mul_le_mul_of_nonneg_left (prod_one_add_le_exp_sum hα n) hA)

/-! ### Persistence of admissibility under small one-step perturbations -/

section PerturbationAdmissibility

variable {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {θ : ℤ → Ω → Ω} {μ_meas : Measure Ω} {s : Set Ω} {hs : IsZActionInvariant θ s}
  {Φ Ψ : ℕ → ℕ → Ω → (X →L[ℝ] X)} {μ_rate : ℕ → ℝ}
  {N : RandomNorm ℝ Ω X} {P : ℕ → ↥s → (X →L[ℝ] X)}
  {C : ℕ → ↥s → ℝ} {hC : ∀ (ℓ : ℕ) (ω : ↥s), 0 < C ℓ ω}

private noncomputable def perturbRhsFun (hs : IsZActionInvariant θ s)
    (Φ Ψ : ℕ → ℕ → Ω → (X →L[ℝ] X)) (μ_rate : ℕ → ℝ) (y x : ℕ → ↥s → ℕ → X)
    (ℓ : ℕ) (ω : ↥s) : ℕ → X
  | 0 => 0
  | n + 1 =>
      growthRatio μ_rate (ℓ + n + 1) •
        (Ψ 1 (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (x ℓ ω n) -
          Φ 1 (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (x ℓ ω n)) +
        y ℓ ω (n + 1)

private lemma stronglyMeasurable_perturbRhsFun (hθ : IsMeasurePreservingZAction θ μ_meas)
    (hΦ : IsLinearNRDS θ Φ) (hΨ : IsLinearNRDS θ Ψ) (μ_rate : ℕ → ℝ)
    (y : AdmissZeroSpace hs N) (x : AdmissWeightedSpace hs N P C hC) :
    StronglyMeasurable
      (fun q : (ℕ × ↥s) × ℕ ↦ perturbRhsFun hs Φ Ψ μ_rate y x q.1.1 q.1.2 q.2) := by
  let stepTerm (q : (ℕ × ↥s) × ℕ) : X :=
    growthRatio μ_rate (q.1.1 + (q.2 - 1) + 1) •
      (Ψ 1 (q.1.1 + (q.2 - 1)) (zActionRestrict hs ((q.2 - 1 : ℕ) : ℤ) q.1.2).1
          (x q.1.1 q.1.2 (q.2 - 1)) -
        Φ 1 (q.1.1 + (q.2 - 1)) (zActionRestrict hs ((q.2 - 1 : ℕ) : ℤ) q.1.2).1
          (x q.1.1 q.1.2 (q.2 - 1))) +
      y q.1.1 q.1.2 q.2
  have hm_pred : Measurable (fun q : (ℕ × ↥s) × ℕ ↦ q.2 - 1) :=
    (measurable_from_top : Measurable (· - 1)).comp measurable_snd
  have hm_ell : Measurable (fun q : (ℕ × ↥s) × ℕ ↦ q.1.1 + (q.2 - 1)) :=
    (measurable_fst.comp measurable_fst).add hm_pred
  have hm_z : Measurable
      (fun q : (ℕ × ↥s) × ℕ ↦ zActionRestrict hs ((q.2 - 1 : ℕ) : ℤ) q.1.2) :=
    measurable_from_prod_countable_left fun k ↦
      (measurable_zActionRestrict hθ hs ((k - 1 : ℕ) : ℤ)).comp measurable_snd
  have hx_pred : StronglyMeasurable (fun q : (ℕ × ↥s) × ℕ ↦ x q.1.1 q.1.2 (q.2 - 1)) :=
    x.stronglyMeasurable_toFun.comp_measurable (Measurable.prodMk measurable_fst hm_pred)
  have hΨ_sm := hΨ.stronglyMeasurable_comp_apply (measurable_const (a := 1)) hm_ell
    (measurable_subtype_coe.comp hm_z) hx_pred
  have hΦ_sm := hΦ.stronglyMeasurable_comp_apply (measurable_const (a := 1)) hm_ell
    (measurable_subtype_coe.comp hm_z) hx_pred
  have hrat_sm : StronglyMeasurable
      (fun q : (ℕ × ↥s) × ℕ ↦ growthRatio μ_rate (q.1.1 + (q.2 - 1) + 1)) :=
    ((measurable_from_top : Measurable fun j : ℕ ↦ growthRatio μ_rate (j + 1)).comp
      hm_ell).stronglyMeasurable
  have hstep_sm : StronglyMeasurable stepTerm :=
    (hrat_sm.smul (hΨ_sm.sub hΦ_sm)).add y.stronglyMeasurable_toFun
  have heq : (fun q : (ℕ × ↥s) × ℕ ↦ perturbRhsFun hs Φ Ψ μ_rate y x q.1.1 q.1.2 q.2) =
      ({q : (ℕ × ↥s) × ℕ | 1 ≤ q.2}).indicator stepTerm := by
    ext ⟨⟨ℓ, ω⟩, k⟩
    rcases k with _ | n
    · simp [perturbRhsFun]
    · simp [perturbRhsFun, stepTerm]
  rw [heq]
  exact hstep_sm.indicator (measurable_snd (MeasurableSet.of_discrete (s := {k : ℕ | 1 ≤ k})))

private lemma perturbStep_norm_le (hθ : IsMeasurePreservingZAction θ μ_meas)
    (hμ : IsGrowthRate μ_rate) {c : ℕ → ↥s → ℝ} (hc_rv : IsSkewShiftRV hs c)
    {ρ : ℝ} (hρ_nn : 0 ≤ ρ) (hc_le : ∀ (ℓ : ℕ) (ω : ↥s), c ℓ ω ≤ ρ * C ℓ ω)
    (hpert : ∀ (ℓ : ℕ) (ω : ↥s) (v : X),
      N (ℓ + 1) (zActionRestrict hs 1 ω).1 ((Φ 1 ℓ ω.1 - Ψ 1 ℓ ω.1) v) ≤
        (c ℓ ω / growthRatio μ_rate (ℓ + 1)) * N ℓ ω.1 v)
    (w : AdmissWeightedSpace hs N P C hC) (ℓ : ℕ) (ω : ↥s) (n : ℕ) :
    N (ℓ + (n + 1)) (zActionRestrict hs ((n + 1 : ℕ) : ℤ) ω).1
      (growthRatio μ_rate (ℓ + n + 1) •
        (Ψ 1 (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (w ℓ ω n) -
          Φ 1 (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (w ℓ ω n))) ≤ ρ * ‖w‖ := by
  set ω' := zActionRestrict hs (n : ℤ) ω
  set φ₁ := growthRatio μ_rate (ℓ + n + 1)
  have hφ₁ : 0 < φ₁ := hμ.growthRatio_pos (ℓ + n + 1)
  have hact : zActionRestrict hs ((n + 1 : ℕ) : ℤ) ω = zActionRestrict hs 1 ω' := by
    rw [← zActionRestrict_add hθ hs]; congr 1; omega
  rw [show ℓ + (n + 1) = (ℓ + n) + 1 by omega, hact, N.map_smul, Real.norm_of_nonneg hφ₁.le,
    N.norm_sub_rev, ← sub_apply]
  calc φ₁ * N ((ℓ + n) + 1) (zActionRestrict hs 1 ω').1
        ((Φ 1 (ℓ + n) ω'.1 - Ψ 1 (ℓ + n) ω'.1) (w ℓ ω n))
      ≤ φ₁ * ((c (ℓ + n) ω' / φ₁) * N (ℓ + n) ω'.1 (w ℓ ω n)) :=
        mul_le_mul_of_nonneg_left (hpert (ℓ + n) ω' (w ℓ ω n)) hφ₁.le
    _ = c ℓ ω * N (ℓ + n) ω'.1 (w ℓ ω n) := by
        rw [← mul_assoc, mul_div_cancel₀ _ hφ₁.ne', hc_rv.shift_add hθ n ℓ ω]
    _ ≤ (ρ * C ℓ ω) * N (ℓ + n) ω'.1 (w ℓ ω n) :=
        mul_le_mul_of_nonneg_right (hc_le ℓ ω) (N.nonneg _ _ _)
    _ = ρ * (C ℓ ω * N (ℓ + n) ω'.1 (w ℓ ω n)) := mul_assoc _ _ _
    _ ≤ ρ * ‖w‖ := mul_le_mul_of_nonneg_left (w.pointwise_norm_le ℓ ω n) hρ_nn

private noncomputable def perturbRhsOp (hθ : IsMeasurePreservingZAction θ μ_meas)
    (hΦ : IsLinearNRDS θ Φ) (hΨ : IsLinearNRDS θ Ψ) (hμ : IsGrowthRate μ_rate)
    {c : ℕ → ↥s → ℝ} (hc_rv : IsSkewShiftRV hs c) {ρ : ℝ} (hρ_nn : 0 ≤ ρ)
    (hc_le : ∀ (ℓ : ℕ) (ω : ↥s), c ℓ ω ≤ ρ * C ℓ ω)
    (hpert : ∀ (ℓ : ℕ) (ω : ↥s) (v : X),
      N (ℓ + 1) (zActionRestrict hs 1 ω).1 ((Φ 1 ℓ ω.1 - Ψ 1 ℓ ω.1) v) ≤
        (c ℓ ω / growthRatio μ_rate (ℓ + 1)) * N ℓ ω.1 v)
    (y : AdmissZeroSpace hs N) (x : AdmissWeightedSpace hs N P C hC) : AdmissZeroSpace hs N :=
  ⟨⟨perturbRhsFun hs Φ Ψ μ_rate y x,
    stronglyMeasurable_perturbRhsFun hθ hΦ hΨ μ_rate y x,
    ⟨ρ * ‖x‖ + ‖y‖, fun ℓ ω k ↦ by
      rcases k with _ | n
      · rw [perturbRhsFun, N.norm_zero]
        exact add_nonneg (mul_nonneg hρ_nn x.norm_nonneg) y.norm_nonneg
      · exact (N.add_le _ _ _ _).trans
          (add_le_add (perturbStep_norm_le hθ hμ hc_rv hρ_nn hc_le hpert x ℓ ω n)
            (y.pointwise_norm_le ℓ ω (n + 1)))⟩⟩,
   fun _ _ ↦ rfl⟩

private lemma norm_perturbRhsOp_sub_le (hθ : IsMeasurePreservingZAction θ μ_meas)
    (hΦ : IsLinearNRDS θ Φ) (hΨ : IsLinearNRDS θ Ψ) (hμ : IsGrowthRate μ_rate)
    {c : ℕ → ↥s → ℝ} (hc_rv : IsSkewShiftRV hs c) {ρ : ℝ} (hρ_nn : 0 ≤ ρ)
    (hc_le : ∀ (ℓ : ℕ) (ω : ↥s), c ℓ ω ≤ ρ * C ℓ ω)
    (hpert : ∀ (ℓ : ℕ) (ω : ↥s) (v : X),
      N (ℓ + 1) (zActionRestrict hs 1 ω).1 ((Φ 1 ℓ ω.1 - Ψ 1 ℓ ω.1) v) ≤
        (c ℓ ω / growthRatio μ_rate (ℓ + 1)) * N ℓ ω.1 v)
    (y : AdmissZeroSpace hs N) (x₁ x₂ : AdmissWeightedSpace hs N P C hC) :
    ‖perturbRhsOp hθ hΦ hΨ hμ hc_rv hρ_nn hc_le hpert y x₁ -
      perturbRhsOp hθ hΦ hΨ hμ hc_rv hρ_nn hc_le hpert y x₂‖ ≤ ρ * ‖x₁ - x₂‖ := by
  refine (AdmissZeroSpace.norm_le_iff (mul_nonneg hρ_nn (x₁ - x₂).norm_nonneg)).mpr fun ℓ ω k ↦ ?_
  rcases k with _ | n
  · change N (ℓ + 0) (zActionRestrict hs (0 : ℤ) ω).1 (0 - 0) ≤ _
    rw [sub_self, N.norm_zero]
    exact mul_nonneg hρ_nn (x₁ - x₂).norm_nonneg
  · have hdiff : perturbRhsFun hs Φ Ψ μ_rate y x₁ ℓ ω (n + 1) -
        perturbRhsFun hs Φ Ψ μ_rate y x₂ ℓ ω (n + 1) =
        growthRatio μ_rate (ℓ + n + 1) •
          (Ψ 1 (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 ((x₁ - x₂) ℓ ω n) -
            Φ 1 (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 ((x₁ - x₂) ℓ ω n)) := by
      change perturbRhsFun hs Φ Ψ μ_rate y x₁ ℓ ω (n + 1) -
        perturbRhsFun hs Φ Ψ μ_rate y x₂ ℓ ω (n + 1) =
        growthRatio μ_rate (ℓ + n + 1) •
          (Ψ 1 (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (x₁ ℓ ω n - x₂ ℓ ω n) -
            Φ 1 (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (x₁ ℓ ω n - x₂ ℓ ω n))
      simp only [perturbRhsFun, map_sub, smul_sub]
      abel
    change N (ℓ + (n + 1)) (zActionRestrict hs ((n + 1 : ℕ) : ℤ) ω).1
      (perturbRhsFun hs Φ Ψ μ_rate y x₁ ℓ ω (n + 1) -
        perturbRhsFun hs Φ Ψ μ_rate y x₂ ℓ ω (n + 1)) ≤ _
    rw [hdiff]
    exact perturbStep_norm_le hθ hμ hc_rv hρ_nn hc_le hpert (x₁ - x₂) ℓ ω n

private lemma solvesAdmissEq_perturbRhsFun_iff (hμ : IsGrowthRate μ_rate)
    (y : ℕ → ↥s → ℕ → X) (x : ℕ → ↥s → ℕ → X) :
    SolvesAdmissEq hs Φ μ_rate x (perturbRhsFun hs Φ Ψ μ_rate y x) ↔
      SolvesAdmissEq hs Ψ μ_rate x y := by
  simp only [solvesAdmissEq_iff]
  refine forall₃_congr fun ℓ ω n ↦ ?_
  have hφ₁ : growthRatio μ_rate (ℓ + n + 1) ≠ 0 := hμ.growthRatio_ne_zero (ℓ + n + 1)
  dsimp only [perturbRhsFun]
  rw [smul_add, inv_smul_smul₀ hφ₁]
  constructor <;> intro h <;> (rw [h]; abel)

/-- Persistence of admissibility of `(𝒴_C^Π(s), 𝒴^0(s))` under a small one-step perturbation from
`Φ` to `Ψ` when `c ℓ ω ≤ ρ * C ℓ ω` and `ρ * ‖admissSolutionOp hadm‖ < 1`. -/
theorem isAdmissible_of_perturbation [CompleteSpace X] (hθ : IsMeasurePreservingZAction θ μ_meas)
    (hΦ : IsLinearNRDS θ Φ) (hΨ : IsLinearNRDS θ Ψ) (hμ : IsGrowthRate μ_rate)
    (hadm : IsAdmissible hs Φ μ_rate N P C hC) {c : ℕ → ↥s → ℝ} (hc_rv : IsSkewShiftRV hs c)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρT : ρ * ‖admissSolutionOp hadm‖ < 1)
    (hc_le : ∀ (ℓ : ℕ) (ω : ↥s), c ℓ ω ≤ ρ * C ℓ ω)
    (hpert : ∀ (ℓ : ℕ) (ω : ↥s) (v : X),
      N (ℓ + 1) (zActionRestrict hs 1 ω).1 ((Φ 1 ℓ ω.1 - Ψ 1 ℓ ω.1) v) ≤
        (c ℓ ω / growthRatio μ_rate (ℓ + 1)) * N ℓ ω.1 v) :
    IsAdmissible hs Ψ μ_rate N P C hC := by
  rw [isAdmissible_iff]
  intro y
  let T := admissSolutionOp hadm
  let G : AdmissWeightedSpace hs N P C hC → AdmissZeroSpace hs N :=
    perturbRhsOp hθ hΦ hΨ hμ hc_rv hρ_pos.le hc_le hpert y
  let F : AdmissWeightedSpace hs N P C hC → AdmissWeightedSpace hs N P C hC := fun x ↦ T (G x)
  let K : NNReal := ⟨ρ * ‖T‖, mul_nonneg hρ_pos.le (norm_nonneg T)⟩
  have hK_lt : K < 1 := Subtype.mk_lt_mk.mpr hρT
  have hLip : LipschitzWith K F := LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    calc ‖T (G x₁) - T (G x₂)‖ = ‖T (G x₁ - G x₂)‖ := by rw [← map_sub]
      _ ≤ ‖T‖ * ‖G x₁ - G x₂‖ := T.le_opNorm (G x₁ - G x₂)
      _ ≤ ‖T‖ * (ρ * ‖x₁ - x₂‖) :=
          mul_le_mul_of_nonneg_left
            (norm_perturbRhsOp_sub_le hθ hΦ hΨ hμ hc_rv hρ_pos.le hc_le hpert y x₁ x₂)
            (norm_nonneg T)
      _ = (K : ℝ) * ‖x₁ - x₂‖ := by change ‖T‖ * (ρ * ‖x₁ - x₂‖) = (ρ * ‖T‖) * ‖x₁ - x₂‖; ring
  have hcontr : ContractingWith K F := ⟨hK_lt, hLip⟩
  have : Nonempty (AdmissWeightedSpace hs N P C hC) := ⟨0⟩
  let x₀ := ContractingWith.fixedPoint F hcontr
  have hiff : ∀ x : AdmissWeightedSpace hs N P C hC,
      Function.IsFixedPt F x ↔ SolvesAdmissEq hs Ψ μ_rate x y := fun x ↦ by
    rw [← solvesAdmissEq_perturbRhsFun_iff hμ y x]
    exact ⟨fun hx ↦ by
        have hx' : T (G x) = x := hx
        have hs' := admissSolutionOp_solves hadm (G x)
        rw [show admissSolutionOp hadm (G x) = x from hx'] at hs'
        exact hs',
      fun hs_eq ↦ (eq_admissSolutionOp_of_solves hadm hs_eq).symm⟩
  exact ⟨x₀, (hiff x₀).mp hcontr.fixedPoint_isFixedPt,
    fun x' hx' ↦ hcontr.fixedPoint_unique ((hiff x').mpr hx')⟩

end PerturbationAdmissibility

/-! ### Variation of constants, bounded growth persistence, and robustness of $\mu$-dichotomies -/

section BoundedGrowthAndRobustness

variable {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {θ : ℤ → Ω → Ω} {μ_meas : Measure Ω} {s : Set Ω} {hs : IsZActionInvariant θ s}
  {Φ Ψ : ℕ → ℕ → Ω → (X →L[ℝ] X)}

/-- Discrete variation-of-constants identity expressing `Ψ n ℓ ω` as `Φ n ℓ ω` plus a finite sum of
propagated one-step differences `Ψ 1 - Φ 1`. -/
theorem cocycle_variation_of_constants (hθ : IsMeasurePreservingZAction θ μ_meas)
    (hs : IsZActionInvariant θ s) (hΦ : IsLinearNRDS θ Φ) (hΨ : IsLinearNRDS θ Ψ)
    (n ℓ : ℕ) (ω : ↥s) (v : X) :
    Ψ n ℓ ω.1 v = Φ n ℓ ω.1 v + ∑ j ∈ Finset.range n,
      Φ (n - 1 - j) (ℓ + j + 1) (zActionRestrict hs ((j + 1 : ℕ) : ℤ) ω).1
        ((Ψ 1 (ℓ + j) (zActionRestrict hs (j : ℤ) ω).1 -
          Φ 1 (ℓ + j) (zActionRestrict hs (j : ℤ) ω).1) (Ψ j ℓ ω.1 v)) := by
  induction n with
  | zero => simp [hΨ.zero_apply, hΦ.zero_apply]
  | succ k ih =>
    have hsplit : Ψ (k + 1) ℓ ω.1 v =
        Φ 1 (ℓ + k) (zActionRestrict hs (k : ℤ) ω).1 (Ψ k ℓ ω.1 v) +
          (Ψ 1 (ℓ + k) (zActionRestrict hs (k : ℤ) ω).1 -
            Φ 1 (ℓ + k) (zActionRestrict hs (k : ℤ) ω).1) (Ψ k ℓ ω.1 v) := by
      rw [hΨ.succ_apply, coe_zActionRestrict, sub_apply]
      abel
    have h1 : Φ 1 (ℓ + k) (zActionRestrict hs (k : ℤ) ω).1 (Ψ k ℓ ω.1 v) =
        Φ (k + 1) ℓ ω.1 v + ∑ j ∈ Finset.range k,
          Φ (k + 1 - 1 - j) (ℓ + j + 1) (zActionRestrict hs ((j + 1 : ℕ) : ℤ) ω).1
            ((Ψ 1 (ℓ + j) (zActionRestrict hs (j : ℤ) ω).1 -
              Φ 1 (ℓ + j) (zActionRestrict hs (j : ℤ) ω).1) (Ψ j ℓ ω.1 v)) := by
      rw [ih, map_add, map_sum, coe_zActionRestrict, ← hΦ.succ_apply]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < k := Finset.mem_range.mp hj
      have hact : θ (k : ℤ) ω.1 =
          θ ((k - 1 - j : ℕ) : ℤ) (zActionRestrict hs ((j + 1 : ℕ) : ℤ) ω).1 := by
        rw [coe_zActionRestrict, ← hθ.add_apply]; congr 1; omega
      rw [hact, show ℓ + k = (ℓ + j + 1) + (k - 1 - j) by omega,
        ← hΦ.succ_apply (k - 1 - j) (ℓ + j + 1),
        show k - 1 - j + 1 = k + 1 - 1 - j by omega]
    rw [hsplit, h1, Finset.sum_range_succ, add_assoc]
    congr 2
    simp [hΦ.zero_apply]

/-- Persistence of bounded `μ_rate`-growth under a one-step perturbation from `Φ` to `Ψ` when
`c ℓ ω < 1 / (2 * M ℓ ω)`, increasing the growth exponent by `η / 2` and scaling the prefactor by
`η ^ (η / 2)`. -/
theorem hasBoundedGrowthOn_of_perturbation (hθ : IsMeasurePreservingZAction θ μ_meas)
    (hΦ : IsLinearNRDS θ Φ) (hΨ : IsLinearNRDS θ Ψ) {μ_rate : ℕ → ℝ} {η : ℝ}
    (hμ : IsGrowthRateWith μ_rate η) {N : RandomNorm ℝ Ω X} {lam_bg M c : ℕ → ↥s → ℝ}
    (hbg : HasBoundedGrowthOn hs Φ μ_rate N lam_bg M) (hc_rv : IsSkewShiftRV hs c)
    (hc_pos : ∀ (ℓ : ℕ) (ω : ↥s), 0 < c ℓ ω)
    (hc_lt : ∀ (ℓ : ℕ) (ω : ↥s), c ℓ ω < 1 / (2 * M ℓ ω))
    (hpert : ∀ (ℓ : ℕ) (ω : ↥s) (v : X),
      N (ℓ + 1) (zActionRestrict hs 1 ω).1 ((Φ 1 ℓ ω.1 - Ψ 1 ℓ ω.1) v) ≤
        (c ℓ ω / growthRatio μ_rate (ℓ + 1)) * N ℓ ω.1 v) :
    HasBoundedGrowthOn hs Ψ μ_rate N
      (fun ℓ ω ↦ lam_bg ℓ ω + η / 2) (fun ℓ ω ↦ M ℓ ω * η ^ (η / 2)) := by
  rcases hasBoundedGrowthOn_iff.mp hbg with ⟨hlam_rv, hlam_pos, hM_rv, hM_ge, hbg_est⟩
  have hη2_pos : 0 < η / 2 := half_pos hμ.eta_pos
  have hηpow_ge : 1 ≤ η ^ (η / 2) := Real.one_le_rpow hμ.one_le_eta hη2_pos.le
  refine hasBoundedGrowthOn_iff.mpr
    ⟨hlam_rv.add (IsSkewShiftRV.const hs (η / 2)),
     fun ℓ ω ↦ add_pos (hlam_pos ℓ ω) hη2_pos,
     hM_rv.mul (IsSkewShiftRV.const hs (η ^ (η / 2))),
     fun ℓ ω ↦ one_le_mul_of_one_le_of_one_le (hM_ge ℓ ω) hηpow_ge,
     fun n ℓ ω v ↦ ?_⟩
  have hM_pos : 0 < M ℓ ω := zero_lt_one.trans_le (hM_ge ℓ ω)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.add_zero, Int.natCast_zero, zActionRestrict_zero hθ hs ω, hΨ.zero_apply,
      div_self (hμ.ne_zero ℓ), Real.one_rpow, mul_one]
    exact le_mul_of_one_le_left (N.nonneg ℓ ω.1 v)
      (one_le_mul_of_one_le_of_one_le (hM_ge ℓ ω) hηpow_ge)
  · let u (k : ℕ) : ℝ := (μ_rate (ℓ + k) / μ_rate ℓ) ^ (-lam_bg ℓ ω) *
      N (ℓ + k) (zActionRestrict hs (k : ℤ) ω).1 (Ψ k ℓ ω.1 v)
    let α (j : ℕ) : ℝ := M ℓ ω * c ℓ ω * (growthRatio μ_rate (ℓ + j + 1))⁻¹
    have hα_nn : ∀ j, 0 ≤ α j := fun j ↦ mul_nonneg (mul_nonneg hM_pos.le (hc_pos ℓ ω).le)
      (hμ.isGrowthRate.inv_growthRatio_pos (ℓ + j + 1)).le
    have hu_rec : ∀ k, u k ≤ M ℓ ω * N ℓ ω.1 v + ∑ j ∈ Finset.range k, α j * u j := fun k ↦ by
      have hvoc := cocycle_variation_of_constants hθ hs hΦ hΨ k ℓ ω v
      have htri : N (ℓ + k) (zActionRestrict hs (k : ℤ) ω).1 (Ψ k ℓ ω.1 v) ≤
          N (ℓ + k) (zActionRestrict hs (k : ℤ) ω).1 (Φ k ℓ ω.1 v) +
            ∑ j ∈ Finset.range k, N (ℓ + k) (zActionRestrict hs (k : ℤ) ω).1
              (Φ (k - 1 - j) (ℓ + j + 1) (zActionRestrict hs ((j + 1 : ℕ) : ℤ) ω).1
                ((Ψ 1 (ℓ + j) (zActionRestrict hs (j : ℤ) ω).1 -
                  Φ 1 (ℓ + j) (zActionRestrict hs (j : ℤ) ω).1) (Ψ j ℓ ω.1 v))) := by
        rw [hvoc]
        exact (N.add_le _ _ _ _).trans (add_le_add le_rfl (N.sum_le _ _ _ _))
      set r_k := (μ_rate (ℓ + k) / μ_rate ℓ) ^ (-lam_bg ℓ ω)
      have hr_k_nn : 0 ≤ r_k := Real.rpow_nonneg (hμ.div_pos _ _).le _
      have h1 : r_k * N (ℓ + k) (zActionRestrict hs (k : ℤ) ω).1 (Φ k ℓ ω.1 v) ≤
          M ℓ ω * N ℓ ω.1 v := by
        calc r_k * N (ℓ + k) (zActionRestrict hs (k : ℤ) ω).1 (Φ k ℓ ω.1 v)
            ≤ r_k * (M ℓ ω * (μ_rate (ℓ + k) / μ_rate ℓ) ^ (lam_bg ℓ ω) * N ℓ ω.1 v) :=
              mul_le_mul_of_nonneg_left (hbg_est k ℓ ω v) hr_k_nn
          _ = M ℓ ω * N ℓ ω.1 v *
              ((μ_rate (ℓ + k) / μ_rate ℓ) ^ (-lam_bg ℓ ω) *
                (μ_rate (ℓ + k) / μ_rate ℓ) ^ (lam_bg ℓ ω)) := by dsimp [r_k]; ring
          _ = M ℓ ω * N ℓ ω.1 v := by
              rw [← Real.rpow_add (hμ.div_pos _ _), neg_add_cancel, Real.rpow_zero, mul_one]
      have hsum_est : r_k * ∑ j ∈ Finset.range k, N (ℓ + k) (zActionRestrict hs (k : ℤ) ω).1
          (Φ (k - 1 - j) (ℓ + j + 1) (zActionRestrict hs ((j + 1 : ℕ) : ℤ) ω).1
            ((Ψ 1 (ℓ + j) (zActionRestrict hs (j : ℤ) ω).1 -
              Φ 1 (ℓ + j) (zActionRestrict hs (j : ℤ) ω).1) (Ψ j ℓ ω.1 v))) ≤
          ∑ j ∈ Finset.range k, α j * u j := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjlt : j < k := Finset.mem_range.mp hj
        set m := k - 1 - j
        set ω_j := zActionRestrict hs (j : ℤ) ω
        set ω_j1 := zActionRestrict hs ((j + 1 : ℕ) : ℤ) ω
        set w_j := (Ψ 1 (ℓ + j) ω_j.1 - Φ 1 (ℓ + j) ω_j.1) (Ψ j ℓ ω.1 v)
        have hact_k : zActionRestrict hs (m : ℤ) ω_j1 = zActionRestrict hs (k : ℤ) ω := by
          dsimp [ω_j1]; rw [← zActionRestrict_add hθ hs]; congr 1; omega
        have hact_1 : zActionRestrict hs 1 ω_j = ω_j1 := by
          dsimp [ω_j, ω_j1]; rw [← zActionRestrict_add hθ hs]; congr 1; omega
        have hbg_j := hbg_est m (ℓ + j + 1) ω_j1 w_j
        rw [show (ℓ + j + 1) + m = ℓ + k by omega, hact_k,
          show ℓ + j + 1 = ℓ + (j + 1) by omega,
          hM_rv.shift_add hθ (j + 1) ℓ ω, hlam_rv.shift_add hθ (j + 1) ℓ ω,
          ← show ℓ + j + 1 = ℓ + (j + 1) by omega] at hbg_j
        have hw_est : N (ℓ + j + 1) ω_j1.1 w_j ≤
            (c ℓ ω / growthRatio μ_rate (ℓ + j + 1)) *
              N (ℓ + j) ω_j.1 (Ψ j ℓ ω.1 v) := by
          dsimp [w_j]
          rw [← hact_1, sub_apply, N.norm_sub_rev, ← sub_apply]
          exact (hpert (ℓ + j) ω_j (Ψ j ℓ ω.1 v)).trans_eq
            (by rw [hc_rv.shift_add hθ j ℓ ω])
        have hr_le : (μ_rate (ℓ + k) / μ_rate (ℓ + j + 1)) ^ (lam_bg ℓ ω) ≤
            (μ_rate (ℓ + k) / μ_rate (ℓ + j)) ^ (lam_bg ℓ ω) :=
          Real.rpow_le_rpow (hμ.div_pos _ _).le
            (div_le_div_of_nonneg_left (hμ.nonneg _) (hμ.pos _)
              (hμ.le_of_le (Nat.le_succ _))) (hlam_pos ℓ ω).le
        have hr_canc : r_k * (μ_rate (ℓ + k) / μ_rate (ℓ + j)) ^ (lam_bg ℓ ω) =
            (μ_rate (ℓ + j) / μ_rate ℓ) ^ (-lam_bg ℓ ω) := by
          have hsplit : μ_rate (ℓ + k) / μ_rate ℓ =
              (μ_rate (ℓ + k) / μ_rate (ℓ + j)) * (μ_rate (ℓ + j) / μ_rate ℓ) :=
            (div_mul_div_cancel₀ (hμ.ne_zero (ℓ + j))).symm
          dsimp [r_k]
          rw [hsplit, Real.mul_rpow (hμ.div_pos _ _).le (hμ.div_pos _ _).le, mul_right_comm,
            ← Real.rpow_add (hμ.div_pos _ _), neg_add_cancel, Real.rpow_zero, one_mul]
        have hstep := hbg_j.trans (mul_le_mul (mul_le_mul_of_nonneg_left hr_le hM_pos.le)
          hw_est (N.nonneg _ _ _)
          (mul_nonneg hM_pos.le (Real.rpow_nonneg (hμ.div_pos _ _).le _)))
        have hmul := mul_le_mul_of_nonneg_left hstep hr_k_nn
        refine hmul.trans_eq ?_
        calc r_k * (M ℓ ω * (μ_rate (ℓ + k) / μ_rate (ℓ + j)) ^ (lam_bg ℓ ω) *
              (c ℓ ω / growthRatio μ_rate (ℓ + j + 1) * N (ℓ + j) ω_j.1 (Ψ j ℓ ω.1 v)))
            = (M ℓ ω * c ℓ ω * (growthRatio μ_rate (ℓ + j + 1))⁻¹) *
                ((r_k * (μ_rate (ℓ + k) / μ_rate (ℓ + j)) ^ (lam_bg ℓ ω)) *
                  N (ℓ + j) ω_j.1 (Ψ j ℓ ω.1 v)) := by rw [div_eq_mul_inv]; ring
          _ = α j * u j := by rw [hr_canc]
      exact ((mul_le_mul_of_nonneg_left htri hr_k_nn).trans_eq (mul_add _ _ _)).trans
        (add_le_add h1 hsum_est)
    have hgron := discrete_gronwall_le_exp (mul_nonneg hM_pos.le (N.nonneg ℓ ω.1 v)) hα_nn hu_rec n
    have hMc_le : M ℓ ω * c ℓ ω ≤ 1 / 2 := by
      have hlt := (lt_div_iff₀ (mul_pos zero_lt_two hM_pos)).mp (hc_lt ℓ ω)
      linarith
    have hreindex : ∑ j ∈ Finset.range n, (growthRatio μ_rate (ℓ + j + 1))⁻¹ =
        ∑ k ∈ Finset.Icc (ℓ + 1) (ℓ + n), growthDiff μ_rate k / μ_rate k := by
      refine Finset.sum_bij (fun j _ ↦ ℓ + j + 1)
        (fun j hj ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ ⟨k - ℓ - 1, by simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega,
          by simp only [Finset.mem_Icc] at hk; omega⟩)
        (fun j _ ↦ growthRatio_inv_eq_div μ_rate (ℓ + j + 1))
    have hlog_sum := (sum_growthDiff_div_bounds hμ (Nat.add_le_add_left hn ℓ)).2
    have hlog_mono : Real.log (μ_rate (ℓ + n + 1) / μ_rate (ℓ + 1)) ≤
        Real.log (μ_rate (ℓ + n + 1) / μ_rate ℓ) :=
      Real.log_le_log (hμ.div_pos _ _)
        (div_le_div_of_nonneg_left (hμ.nonneg _) (hμ.pos ℓ) (hμ.le_of_le (Nat.le_succ ℓ)))
    have hlog_nn : 0 ≤ Real.log (μ_rate (ℓ + n + 1) / μ_rate ℓ) :=
      Real.log_nonneg (hμ.one_le_div_of_le (by omega))
    have hsum_α_le : ∑ j ∈ Finset.range n, α j ≤
        Real.log (μ_rate (ℓ + n + 1) / μ_rate ℓ) * (η / 2) := by
      calc ∑ j ∈ Finset.range n, α j
          = (M ℓ ω * c ℓ ω) * ∑ j ∈ Finset.range n, (growthRatio μ_rate (ℓ + j + 1))⁻¹ := by
              rw [Finset.mul_sum]
        _ ≤ (M ℓ ω * c ℓ ω) * (η * Real.log (μ_rate (ℓ + n + 1) / μ_rate ℓ)) := by
            rw [hreindex]
            exact mul_le_mul_of_nonneg_left
              (hlog_sum.trans (mul_le_mul_of_nonneg_left hlog_mono hμ.eta_pos.le))
              (mul_nonneg hM_pos.le (hc_pos ℓ ω).le)
        _ ≤ (1 / 2) * (η * Real.log (μ_rate (ℓ + n + 1) / μ_rate ℓ)) :=
            mul_le_mul_of_nonneg_right hMc_le (mul_nonneg hμ.eta_pos.le hlog_nn)
        _ = Real.log (μ_rate (ℓ + n + 1) / μ_rate ℓ) * (η / 2) := by ring
    have hexp_le : Real.exp (∑ j ∈ Finset.range n, α j) ≤
        η ^ (η / 2) * (μ_rate (ℓ + n) / μ_rate ℓ) ^ (η / 2) := by
      calc Real.exp (∑ j ∈ Finset.range n, α j)
          ≤ Real.exp (Real.log (μ_rate (ℓ + n + 1) / μ_rate ℓ) * (η / 2)) :=
            Real.exp_le_exp.mpr hsum_α_le
        _ = (μ_rate (ℓ + n + 1) / μ_rate ℓ) ^ (η / 2) :=
            (Real.rpow_def_of_pos (hμ.div_pos _ _) (η / 2)).symm
        _ ≤ (η * (μ_rate (ℓ + n) / μ_rate ℓ)) ^ (η / 2) := by
            refine Real.rpow_le_rpow (hμ.div_pos _ _).le ?_ hη2_pos.le
            rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right (hμ.mul_le (ℓ + n)) (hμ.nonneg ℓ)
        _ = η ^ (η / 2) * (μ_rate (ℓ + n) / μ_rate ℓ) ^ (η / 2) :=
            Real.mul_rpow hμ.eta_pos.le (hμ.div_pos _ _).le
    have hu_final : u n ≤
        (M ℓ ω * N ℓ ω.1 v) * (η ^ (η / 2) * (μ_rate (ℓ + n) / μ_rate ℓ) ^ (η / 2)) :=
      hgron.trans (mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hM_pos.le (N.nonneg ℓ ω.1 v)))
    have hr_pos : 0 < (μ_rate (ℓ + n) / μ_rate ℓ) ^ (lam_bg ℓ ω) :=
      Real.rpow_pos_of_pos (hμ.div_pos _ _) _
    have hmul_back := mul_le_mul_of_nonneg_left hu_final hr_pos.le
    have h_lhs : (μ_rate (ℓ + n) / μ_rate ℓ) ^ (lam_bg ℓ ω) * u n =
        N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (Ψ n ℓ ω.1 v) := by
      dsimp [u]
      rw [← mul_assoc, ← Real.rpow_add (hμ.div_pos _ _), add_neg_cancel, Real.rpow_zero, one_mul]
    rw [h_lhs] at hmul_back
    refine hmul_back.trans_eq ?_
    calc (μ_rate (ℓ + n) / μ_rate ℓ) ^ (lam_bg ℓ ω) *
          (M ℓ ω * N ℓ ω.1 v * (η ^ (η / 2) * (μ_rate (ℓ + n) / μ_rate ℓ) ^ (η / 2)))
        = (M ℓ ω * η ^ (η / 2)) *
            ((μ_rate (ℓ + n) / μ_rate ℓ) ^ (lam_bg ℓ ω) *
              (μ_rate (ℓ + n) / μ_rate ℓ) ^ (η / 2)) * N ℓ ω.1 v := by ring
      _ = (M ℓ ω * η ^ (η / 2)) *
            (μ_rate (ℓ + n) / μ_rate ℓ) ^ (lam_bg ℓ ω + η / 2) * N ℓ ω.1 v := by
          rw [← Real.rpow_add (hμ.div_pos _ _)]

/-- Concrete witness-level robustness of $\mu$-dichotomies on a `θ`-invariant set `s ⊆ Ω`: if `Φ`
admits a `μ_rate`-dichotomy and bounded `μ_rate`-growth on `s` and `μ_rate` admits a ratio-step
growth window, there exists a positive forward `Θ`-invariant radius `c` on `s` such that every
measurable linear NRDS `Ψ` within `c ℓ ω / growthRatio μ_rate (ℓ + 1)` at step `1` admits a
`μ_rate`-dichotomy on `s`. -/
theorem HasMuDichotomyOn.exists_perturbation_radius [CompleteSpace X]
    (hθ : IsMeasurePreservingZAction θ μ_meas) {Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)}
    (hΦ : IsLinearNRDS θ Φ) {μ_rate : ℕ → ℝ} {η : ℝ} (hμ : IsGrowthRateWith μ_rate η)
    {q : ℕ → ℕ} {L₁ L₂ : ℝ} (hw : HasGrowthWindow μ_rate q L₁ L₂)
    {N : RandomNorm ℝ Ω X} {P : ℕ → ↥s → (X →L[ℝ] X)} {lam D : ℕ → ↥s → ℝ}
    (hd : HasMuDichotomyOn hs Φ μ_rate N P lam D) {lam_bg M : ℕ → ↥s → ℝ}
    (hbg : HasBoundedGrowthOn hs Φ μ_rate N lam_bg M) :
    ∃ c : ℕ → ↥s → ℝ, IsSkewShiftRV hs c ∧ (∀ (ℓ : ℕ) (ω : ↥s), 0 < c ℓ ω) ∧
      ∀ (Ψ : ℕ → ℕ → Ω → (X →L[ℝ] X)), IsLinearNRDS θ Ψ →
        (∀ (ℓ : ℕ) (ω : ↥s) (v : X),
          N (ℓ + 1) (zActionRestrict hs 1 ω).1 ((Φ 1 ℓ ω.1 - Ψ 1 ℓ ω.1) v) ≤
            (c ℓ ω / growthRatio μ_rate (ℓ + 1)) * N ℓ ω.1 v) →
        ∃ (P' : ℕ → ↥s → (X →L[ℝ] X)) (lam' D' : ℕ → ↥s → ℝ),
          HasMuDichotomyOn hs Ψ μ_rate N P' lam' D' := by
  obtain ⟨C, hC, hC_rv, hadm⟩ := hd.exists_isAdmissible hθ hΦ hμ
  rcases hasBoundedGrowthOn_iff.mp hbg with ⟨_, _, hM_rv, hM_ge, _⟩
  let Tnorm : ℝ := max ‖admissSolutionOp hadm‖ 1
  have hTnorm_pos : 0 < Tnorm := zero_lt_one.trans_le (le_max_right _ 1)
  let ρ : ℝ := (2 * Tnorm)⁻¹
  have hρ_pos : 0 < ρ := inv_pos.mpr (mul_pos zero_lt_two hTnorm_pos)
  have hρT : ρ * ‖admissSolutionOp hadm‖ < 1 := by
    calc ρ * ‖admissSolutionOp hadm‖ ≤ ρ * Tnorm :=
          mul_le_mul_of_nonneg_left (le_max_left _ 1) hρ_pos.le
      _ = 1 / 2 := by dsimp [ρ]; field_simp [hTnorm_pos.ne']
      _ < 1 := by norm_num
  let c : ℕ → ↥s → ℝ := fun ℓ ω ↦ min (ρ * C ℓ ω) (1 / (3 * M ℓ ω))
  have hc_rv : IsSkewShiftRV hs c :=
    ((IsSkewShiftRV.const hs ρ).mul hC_rv).inf
      ((IsSkewShiftRV.const hs 1).div ((IsSkewShiftRV.const hs 3).mul hM_rv))
  have hc_pos : ∀ (ℓ : ℕ) (ω : ↥s), 0 < c ℓ ω := fun ℓ ω ↦
    lt_min (mul_pos hρ_pos (hC ℓ ω))
      (div_pos zero_lt_one (mul_pos (by norm_num) (zero_lt_one.trans_le (hM_ge ℓ ω))))
  have hc_lt : ∀ (ℓ : ℕ) (ω : ↥s), c ℓ ω < 1 / (2 * M ℓ ω) := fun ℓ ω ↦ by
    have hM_pos : 0 < M ℓ ω := zero_lt_one.trans_le (hM_ge ℓ ω)
    refine (min_le_right _ _).trans_lt ?_
    exact div_lt_div_of_pos_left zero_lt_one (mul_pos zero_lt_two hM_pos) (by linarith)
  refine ⟨c, hc_rv, hc_pos, fun Ψ hΨ hpert ↦ ?_⟩
  have hadm_Ψ : IsAdmissible hs Ψ μ_rate N P C hC :=
    isAdmissible_of_perturbation hθ hΦ hΨ hμ.isGrowthRate hadm hc_rv hρ_pos hρT
      (fun _ _ ↦ min_le_left _ _) hpert
  have hbg_Ψ := hasBoundedGrowthOn_of_perturbation hθ hΦ hΨ hμ hbg hc_rv hc_pos hc_lt hpert
  exact exists_hasMuDichotomyOn_of_isAdmissible hθ hΨ hμ hw hC_rv hadm_Ψ hbg_Ψ

private lemma restrict_skewShiftRV_of_subset {s₁ s₂ : Set Ω}
    {hs₁ : IsZActionInvariant θ s₁} {hs₂ : IsZActionInvariant θ s₂} (hsub : s₁ ⊆ s₂)
    {f : ℕ → ↥s₂ → ℝ} (hf : IsSkewShiftRV hs₂ f) :
    IsSkewShiftRV hs₁ (fun ℓ ω ↦ f ℓ ⟨ω.1, hsub ω.2⟩) :=
  isSkewShiftRV_iff.mpr ⟨hf.measurable_uncurry.comp (Measurable.prodMk measurable_fst
    measurable_snd.subtype_val.subtype_mk), isSkewShiftInvariant_iff.mpr fun ℓ ω ↦ by
      have h := isSkewShiftInvariant_iff.mp hf.invariant ℓ ⟨ω.1, hsub ω.2⟩
      rwa [show zActionRestrict hs₂ (ℓ : ℤ) ⟨ω.1, hsub ω.2⟩ =
        ⟨(zActionRestrict hs₁ (ℓ : ℤ) ω).1, hsub (zActionRestrict hs₁ (ℓ : ℤ) ω).2⟩ from
        Subtype.ext (by simp [coe_zActionRestrict])] at h⟩

/-- Restriction of a bounded `μ_rate`-growth witness from `s₂` to a `θ`-invariant subset
`s₁ ⊆ s₂`. -/
lemma HasBoundedGrowthOn.restrict {s₁ s₂ : Set Ω}
    {hs₁ : IsZActionInvariant θ s₁} {hs₂ : IsZActionInvariant θ s₂} (hsub : s₁ ⊆ s₂)
    {μ_rate : ℕ → ℝ} {N : RandomNorm ℝ Ω X} {lam M : ℕ → ↥s₂ → ℝ}
    (hbg : HasBoundedGrowthOn hs₂ Φ μ_rate N lam M) :
    HasBoundedGrowthOn hs₁ Φ μ_rate N
      (fun ℓ ω ↦ lam ℓ ⟨ω.1, hsub ω.2⟩) (fun ℓ ω ↦ M ℓ ⟨ω.1, hsub ω.2⟩) := by
  rcases hasBoundedGrowthOn_iff.mp hbg with ⟨hlam_rv, hlam_pos, hM_rv, hM_ge, hest⟩
  exact hasBoundedGrowthOn_iff.mpr
    ⟨restrict_skewShiftRV_of_subset hsub hlam_rv, fun ℓ ω ↦ hlam_pos ℓ ⟨ω.1, hsub ω.2⟩,
     restrict_skewShiftRV_of_subset hsub hM_rv, fun ℓ ω ↦ hM_ge ℓ ⟨ω.1, hsub ω.2⟩,
     fun n ℓ ω v ↦ by simpa [coe_zActionRestrict] using hest n ℓ ⟨ω.1, hsub ω.2⟩ v⟩

/-- Restriction of a `μ_rate`-dichotomy witness from `s₂` to a `θ`-invariant subset `s₁ ⊆ s₂`. -/
lemma HasMuDichotomyOn.restrict [CompleteSpace X] {s₁ s₂ : Set Ω}
    {hs₁ : IsZActionInvariant θ s₁} {hs₂ : IsZActionInvariant θ s₂} (hsub : s₁ ⊆ s₂)
    {μ_rate : ℕ → ℝ} {N : RandomNorm ℝ Ω X} {P : ℕ → ↥s₂ → (X →L[ℝ] X)} {lam D : ℕ → ↥s₂ → ℝ}
    (hd : HasMuDichotomyOn hs₂ Φ μ_rate N P lam D) :
    HasMuDichotomyOn hs₁ Φ μ_rate N (fun ℓ ω ↦ P ℓ ⟨ω.1, hsub ω.2⟩)
      (fun ℓ ω ↦ lam ℓ ⟨ω.1, hsub ω.2⟩) (fun ℓ ω ↦ D ℓ ⟨ω.1, hsub ω.2⟩) := by
  let ι : ↥s₁ → ↥s₂ := fun ω ↦ ⟨ω.1, hsub ω.2⟩
  have hm_ι : Measurable ι := measurable_subtype_coe.subtype_mk
  have hι_z : ∀ (z : ℤ) (ω : ↥s₁), ι (zActionRestrict hs₁ z ω) = zActionRestrict hs₂ z (ι ω) :=
    fun z ω ↦ Subtype.ext (by simp [ι, coe_zActionRestrict])
  have hback_eq : ∀ (n ℓ : ℕ) (ω : ↥s₁) (v : X),
      cocycleBack Φ hs₁ (fun k x ↦ P k (ι x)) n ℓ ω v = cocycleBack Φ hs₂ P n ℓ (ι ω) v :=
    fun n ℓ ω v ↦ by simp only [cocycleBack_def, hι_z]; rfl
  exact {
    isProj := fun ℓ ω ↦ hd.isProj ℓ (ι ω)
    stronglyMeasurable_proj := fun ℓ v ↦ (hd.stronglyMeasurable_proj ℓ v).comp_measurable hm_ι
    comm_proj := fun n ℓ ω ↦ by
      have h := hd.comm_proj n ℓ (ι ω)
      rw [← hι_z] at h
      exact h
    unstable_bij := fun n ℓ ω ↦ by
      have h := hd.unstable_bij n ℓ (ι ω)
      rw [← hι_z] at h
      exact h
    stronglyMeasurable_back := fun n v ↦ by
      have heq : (fun p : ℕ × ↥s₁ ↦ cocycleBack Φ hs₁ (fun k x ↦ P k (ι x)) n p.1 p.2 v) =
          fun p : ℕ × ↥s₁ ↦ cocycleBack Φ hs₂ P n p.1 (ι p.2) v :=
        funext fun p ↦ hback_eq n p.1 p.2 v
      rw [heq]
      exact (hd.stronglyMeasurable_back n v).comp_measurable
        (Measurable.prodMk measurable_fst (hm_ι.comp measurable_snd))
    rv_lam := restrict_skewShiftRV_of_subset hsub hd.rv_lam
    lam_pos := fun ℓ ω ↦ hd.lam_pos ℓ (ι ω)
    rv_D := restrict_skewShiftRV_of_subset hsub hd.rv_D
    one_le_D := fun ℓ ω ↦ hd.one_le_D ℓ (ι ω)
    stable_est := fun n ℓ ω v ↦ by simpa [ι, coe_zActionRestrict] using hd.stable_est n ℓ (ι ω) v
    unstable_est := fun n ℓ ω v ↦ by
      rw [hback_eq]; simpa [ι, coe_zActionRestrict] using hd.unstable_est n ℓ (ι ω) v
  }

/-- Robustness of $\mu$-dichotomies over a metric dynamical system `(Ω, ℱ, μ_meas, θ)`: if `μ_rate`
is a growth rate admitting a ratio-step growth window `(q, L₁, L₂)`, `Φ` admits a
`μ_rate`-dichotomy with respect to `N`, and `Φ` has bounded `μ_rate`-growth on a full-measure
`θ`-invariant set `s₀ ⊆ Ω`, then there exist a full-measure `θ`-invariant set `s ⊆ Ω` and a
positive forward `Θ`-invariant random variable `c` on `s` such that every measurable linear NRDS
`Ψ` within `c ℓ ω / growthRatio μ_rate (ℓ + 1)` at step `1` on `s` admits a `μ_rate`-dichotomy
with respect to `N`. -/
theorem muDichotomy_robustness [CompleteSpace X] (hMDS : IsMetricDynamicalSystem θ μ_meas)
    (hΦ : IsLinearNRDS θ Φ) {μ_rate : ℕ → ℝ} (hμ : IsGrowthRate μ_rate)
    {q : ℕ → ℕ} {L₁ L₂ : ℝ} (hw : HasGrowthWindow μ_rate q L₁ L₂) {N : RandomNorm ℝ Ω X}
    (hd : HasMuDichotomy θ μ_meas Φ μ_rate N) {s₀ : Set Ω} {hs₀ : IsZActionInvariant θ s₀}
    (hs₀_null : μ_meas s₀ᶜ = 0) {lam_bg M : ℕ → ↥s₀ → ℝ}
    (hbg : HasBoundedGrowthOn hs₀ Φ μ_rate N lam_bg M) :
    ∃ (s : Set Ω) (hs : IsZActionInvariant θ s), μ_meas sᶜ = 0 ∧
      ∃ c : ℕ → ↥s → ℝ, IsSkewShiftRV hs c ∧ (∀ (ℓ : ℕ) (ω : ↥s), 0 < c ℓ ω) ∧
        ∀ (Ψ : ℕ → ℕ → Ω → (X →L[ℝ] X)), IsLinearNRDS θ Ψ →
          (∀ (ℓ : ℕ) (ω : ↥s) (v : X),
            N (ℓ + 1) (zActionRestrict hs 1 ω).1 ((Φ 1 ℓ ω.1 - Ψ 1 ℓ ω.1) v) ≤
              (c ℓ ω / growthRatio μ_rate (ℓ + 1)) * N ℓ ω.1 v) →
          HasMuDichotomy θ μ_meas Ψ μ_rate N := by
  obtain ⟨η, hμ_eta⟩ := isGrowthRate_iff.mp hμ
  obtain ⟨s₁, hs₁, hs₁_null, P₁, lam₁, D₁, hd₁⟩ := hasMuDichotomy_iff.mp hd
  let s : Set Ω := s₁ ∩ s₀
  let hs : IsZActionInvariant θ s := hs₁.inter hs₀
  have hs_null : μ_meas sᶜ = 0 := by
    rw [compl_inter]; exact measure_union_null hs₁_null hs₀_null
  have hd_s := hd₁.restrict (hs₁ := hs) inter_subset_left
  have hbg_s := hbg.restrict (hs₁ := hs) inter_subset_right
  obtain ⟨c, hc_rv, hc_pos, hc_rob⟩ :=
    hd_s.exists_perturbation_radius hMDS.zAction hΦ hμ_eta hw hbg_s
  refine ⟨s, hs, hs_null, c, hc_rv, hc_pos, fun Ψ hΨ hpert ↦ ?_⟩
  obtain ⟨P', lam', D', hd_Ψ⟩ := hc_rob Ψ hΨ hpert
  exact hasMuDichotomy_iff.mpr ⟨s, hs, hs_null, P', lam', D', hd_Ψ⟩

end BoundedGrowthAndRobustness

end Papers.arxiv_2410_13697
