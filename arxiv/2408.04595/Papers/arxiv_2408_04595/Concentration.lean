module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koulik Khamaru, Cun-Hui Zhang, "Inference
   with the Upper Confidence Bound Algorithm", arXiv:2408.04595 (v1),
   https://arxiv.org/abs/2408.04595. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.MartingaleArray
public import PaperLib.Statistics.Sequential.ConfidenceSequence
public import PaperLib.Statistics.Sequential.Ville
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2408_04595.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Order.IntermediateValue

/-!
# Characteristic Equation Analysis and Finite-Sample LIL Concentration

This module establishes the analytical properties of the characteristic equation (`Eq. (3.3)`) for
asymptotic pull counts `n^\star`, proves the finite-sample sub-Gaussian Law of the Iterated
Logarithm (LIL) maximal concentration inequality (`Lemma 5.1`) via exponential mixture
supermartingales and Ville's maximal inequality, and deduces the high-probability bound
`\mathbb{P}(\mathcal{E}_T) \ge 1 - 6 / \log T` for the uniform concentration event (Section 5.1).

## Main declarations

* `Papers.«arxiv-2408.04595».charEq_strictMonoOn`,
  `Papers.«arxiv-2408.04595».charEq_continuousOn`,
  `Papers.«arxiv-2408.04595».charEq_nStarOpt`,
  `Papers.«arxiv-2408.04595».existsUnique_nStarOpt`,
  `Papers.«arxiv-2408.04595».inv_K_le_nStarOpt_div_T`,
  `Papers.«arxiv-2408.04595».nStarOpt_div_T_le_one`,
  `Papers.«arxiv-2408.04595».armTargetPulls_pos`: existence, uniqueness, and `[T/K, T]` bounds for
  the characteristic equation solution `n^\star(T, \{\Delta_a\})` (`Eq. (3.3)` and Section 5.1.5).
* `Papers.«arxiv-2408.04595».lil_concentration_one_sided`,
  `Papers.«arxiv-2408.04595».lil_concentration`: finite-sample sub-Gaussian LIL maximal
  concentration inequality (`Lemma 5.1`, Section 5.1).
* `Papers.«arxiv-2408.04595».measureReal_compl_goodEvent_le`,
  `Papers.«arxiv-2408.04595».measureReal_goodEvent_ge`: uniform concentration bound
  `\mathbb{P}(\mathcal{E}_T) \ge 1 - 6 / \log T` across all `K` arms and rounds `1 \le t \le T`
  (Section 5.1).

## Source correspondence

Corresponds to `arXiv:2408.04595v1`:
* Section 3 & Section 5.1.5 (`Eq. (3.3)`): `charEq_strictMonoOn`, `charEq_nStarOpt`,
  `existsUnique_nStarOpt`, `inv_K_le_nStarOpt_div_T`, `nStarOpt_div_T_le_one`.
* Section 5.1 & Appendix B.1 (`Lemma 5.1`): `lil_concentration_one_sided`, `lil_concentration`
  (using `i = \lfloor \log_2 t \rfloor + 1` so that `i \ge 1` holds at `t = 1` as well, with
  identical constants `9 / (4t)` and `(\log_2(4t))^2`).
* Section 5.1: `measureReal_compl_goodEvent_le`, `measureReal_goodEvent_ge`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2408_04595

/-! ### 1. Characteristic Equation Existence, Uniqueness, and Bounds -/

section CharacteristicEquation

/-- Each summand in `charEq` is monotone in `y > 0`. -/
lemma charEq_term_monotoneOn (T : ℕ) (hT : 2 ≤ T) (d : ℝ) :
    MonotoneOn
      (fun y : ℝ ↦
        1 / (Real.sqrt ((T : ℝ) / y) + Real.sqrt ((T : ℝ) * d ^ 2 / (2 * Real.log T))) ^ 2)
      (Set.Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hy
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have hsq1 : Real.sqrt ((T : ℝ) / y₂) ≤ Real.sqrt ((T : ℝ) / y₁) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hT_pos.le hy₁ hy)
  have hpos2 :
      0 < Real.sqrt ((T : ℝ) / y₂) + Real.sqrt ((T : ℝ) * d ^ 2 / (2 * Real.log T)) := by
    have : 0 < Real.sqrt ((T : ℝ) / y₂) := Real.sqrt_pos.mpr (div_pos hT_pos hy₂)
    linarith [Real.sqrt_nonneg ((T : ℝ) * d ^ 2 / (2 * Real.log T))]
  exact one_div_le_one_div_of_le (sq_pos_of_pos hpos2)
    (pow_le_pow_left₀ hpos2.le (add_le_add_left hsq1 _) 2)

/-- When arm `0` is optimal (`Δ ⟨0, hK⟩ = 0`) and `2 ≤ T`, `charEq K Δ T` is strictly increasing
on `(0, ∞)` (Section 5.1.5). -/
theorem charEq_strictMonoOn {K T : ℕ} (hK : 0 < K) (hT : 2 ≤ T) {Δ : Fin K → ℝ}
    (hΔ₀ : Δ ⟨0, hK⟩ = 0) :
    StrictMonoOn (charEq K Δ T) (Set.Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hy
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  simp only [charEq_def]
  refine Finset.sum_lt_sum (fun a _ ↦ charEq_term_monotoneOn T hT (Δ a) hy₁ hy₂ hy.le)
    ⟨⟨0, hK⟩, Finset.mem_univ _, ?_⟩
  simp only [hΔ₀, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
    Real.sqrt_zero, add_zero, Real.sq_sqrt (div_nonneg hT_pos.le hy₁.le),
    Real.sq_sqrt (div_nonneg hT_pos.le hy₂.le), one_div_div]
  exact div_lt_div_of_pos_right hy hT_pos

/-- Continuity of `charEq K Δ T` on `(0, ∞)`. -/
theorem charEq_continuousOn (K T : ℕ) (Δ : Fin K → ℝ) :
    ContinuousOn (charEq K Δ T) (Set.Ioi 0) := by
  have hfun := funext (charEq_def K Δ T)
  rw [hfun]
  by_cases hT0 : T = 0
  · subst hT0
    simp only [Nat.cast_zero, zero_div, Real.sqrt_zero, zero_mul, add_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, Finset.sum_const_zero]
    exact continuousOn_const
  · have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT0)
    induction (Finset.univ : Finset (Fin K)) using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact continuousOn_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      refine ContinuousOn.add ?_ ih
      refine ContinuousOn.div continuousOn_const ?_ fun y hy ↦ ?_
      · refine ContinuousOn.pow ?_ 2
        refine ContinuousOn.add ?_ continuousOn_const
        exact Real.continuous_sqrt.comp_continuousOn
          (continuousOn_const.div continuousOn_id fun y hy ↦ ne_of_gt hy)
      · have hs : 0 < Real.sqrt ((T : ℝ) / y) := Real.sqrt_pos.mpr (div_pos hT_pos hy)
        have hnn : 0 ≤ Real.sqrt ((T : ℝ) * (Δ a) ^ 2 / (2 * Real.log T)) := Real.sqrt_nonneg _
        exact pow_ne_zero 2 (by linarith)

/-- At `y = T / K`, `charEq K Δ T (T / K) ≤ 1` (Section 5.1.5). -/
theorem charEq_div_K_le_one {K T : ℕ} (hK : 0 < K) (hT : 2 ≤ T) (Δ : Fin K → ℝ) :
    charEq K Δ T ((T : ℝ) / K) ≤ 1 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
  have hdiv : (T : ℝ) / ((T : ℝ) / (K : ℝ)) = (K : ℝ) := by field_simp [hT_ne, hK_ne]
  calc charEq K Δ T ((T : ℝ) / K)
      ≤ ∑ _a : Fin K, 1 / (K : ℝ) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        have hge : Real.sqrt (K : ℝ) ≤
            Real.sqrt ((T : ℝ) / ((T : ℝ) / K)) +
              Real.sqrt ((T : ℝ) * (Δ a) ^ 2 / (2 * Real.log T)) := by
          rw [hdiv]
          linarith [Real.sqrt_nonneg ((T : ℝ) * (Δ a) ^ 2 / (2 * Real.log T))]
        calc 1 / (Real.sqrt ((T : ℝ) / ((T : ℝ) / K)) +
                Real.sqrt ((T : ℝ) * (Δ a) ^ 2 / (2 * Real.log T))) ^ 2
            ≤ 1 / (Real.sqrt (K : ℝ)) ^ 2 :=
              one_div_le_one_div_of_le (sq_pos_of_pos (Real.sqrt_pos.mpr hK_pos))
                (pow_le_pow_left₀ (Real.sqrt_nonneg _) hge 2)
          _ = 1 / (K : ℝ) := by rw [Real.sq_sqrt hK_pos.le]
    _ = 1 := by simp [hK_ne]

/-- At `y = T`, `1 ≤ charEq K Δ T T` when arm `0` is optimal (`Δ ⟨0, hK⟩ = 0`). -/
theorem one_le_charEq_self {K T : ℕ} (hK : 0 < K) (hT : 2 ≤ T) {Δ : Fin K → ℝ}
    (hΔ₀ : Δ ⟨0, hK⟩ = 0) :
    1 ≤ charEq K Δ T (T : ℝ) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
  have hterm0 :
      1 / (Real.sqrt ((T : ℝ) / (T : ℝ)) +
        Real.sqrt ((T : ℝ) * (Δ ⟨0, hK⟩) ^ 2 / (2 * Real.log T))) ^ 2 = 1 := by
    simp [hΔ₀, div_self hT_ne]
  calc (1 : ℝ)
      = 1 / (Real.sqrt ((T : ℝ) / (T : ℝ)) +
          Real.sqrt ((T : ℝ) * (Δ ⟨0, hK⟩) ^ 2 / (2 * Real.log T))) ^ 2 := hterm0.symm
    _ ≤ charEq K Δ T (T : ℝ) :=
        Finset.single_le_sum
          (f := fun a : Fin K ↦
            1 / (Real.sqrt ((T : ℝ) / (T : ℝ)) +
              Real.sqrt ((T : ℝ) * (Δ a) ^ 2 / (2 * Real.log T))) ^ 2)
          (fun a _ ↦ by positivity) (Finset.mem_univ (⟨0, hK⟩ : Fin K))

/-- For any `y > T`, `1 < charEq K Δ T y` when arm `0` is optimal (`Δ ⟨0, hK⟩ = 0`). -/
theorem one_lt_charEq_of_gt {K T : ℕ} (hK : 0 < K) (hT : 2 ≤ T) {Δ : Fin K → ℝ}
    (hΔ₀ : Δ ⟨0, hK⟩ = 0) {y : ℝ} (hy : (T : ℝ) < y) :
    1 < charEq K Δ T y := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hy_pos : 0 < y := hT_pos.trans hy
  have hterm0 :
      1 / (Real.sqrt ((T : ℝ) / y) +
        Real.sqrt ((T : ℝ) * (Δ ⟨0, hK⟩) ^ 2 / (2 * Real.log T))) ^ 2 = y / (T : ℝ) := by
    simp only [hΔ₀, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
      Real.sqrt_zero, add_zero, one_div]
    rw [Real.sq_sqrt (div_nonneg hT_pos.le hy_pos.le), inv_div]
  calc (1 : ℝ)
      < y / (T : ℝ) := (one_lt_div hT_pos).mpr hy
    _ = 1 / (Real.sqrt ((T : ℝ) / y) +
          Real.sqrt ((T : ℝ) * (Δ ⟨0, hK⟩) ^ 2 / (2 * Real.log T))) ^ 2 := hterm0.symm
    _ ≤ charEq K Δ T y :=
        Finset.single_le_sum
          (f := fun a : Fin K ↦
            1 / (Real.sqrt ((T : ℝ) / y) +
              Real.sqrt ((T : ℝ) * (Δ a) ^ 2 / (2 * Real.log T))) ^ 2)
          (fun a _ ↦ by positivity) (Finset.mem_univ (⟨0, hK⟩ : Fin K))

/-- Existence and uniqueness of the positive solution `n^\star` to `charEq K Δ T y = 1`
(`Eq. (3.3)`), together with the bounds `T / K ≤ n^\star ≤ T` (Section 5.1.5). -/
theorem existsUnique_nStarOpt {K T : ℕ} (hK : 0 < K) (hT : 2 ≤ T) {Δ : Fin K → ℝ}
    (hΔ₀ : Δ ⟨0, hK⟩ = 0) :
    ∃! y : ℝ, 0 < y ∧ charEq K Δ T y = 1 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1_le_K : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
  have hlo_le_hi : (T : ℝ) / (K : ℝ) ≤ (T : ℝ) := div_le_self hT_pos.le h1_le_K
  have hsub : Set.Icc ((T : ℝ) / (K : ℝ)) (T : ℝ) ⊆ Set.Ioi 0 := fun y hy ↦
    lt_of_lt_of_le (div_pos hT_pos hK_pos) hy.1
  have h1_mem : (1 : ℝ) ∈ Set.Icc (charEq K Δ T ((T : ℝ) / (K : ℝ))) (charEq K Δ T (T : ℝ)) :=
    ⟨charEq_div_K_le_one hK hT Δ, one_le_charEq_self hK hT hΔ₀⟩
  obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ := intermediate_value_Icc hlo_le_hi
    ((charEq_continuousOn K T Δ).mono hsub) h1_mem
  refine ⟨y₀, ⟨hsub hy₀_mem, hy₀_eq⟩, fun y ⟨hy_pos, hy_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy y y₀ with hlt | rfl | hgt
  · exact absurd (hy_eq.trans hy₀_eq.symm)
      (charEq_strictMonoOn hK hT hΔ₀ hy_pos (hsub hy₀_mem) hlt).ne
  · rfl
  · exact absurd (hy₀_eq.trans hy_eq.symm)
      (charEq_strictMonoOn hK hT hΔ₀ (hsub hy₀_mem) hy_pos hgt).ne

/-- `nStarOpt K Δ T` satisfies the characteristic equation `charEq K Δ T (nStarOpt K Δ T) = 1`. -/
theorem charEq_nStarOpt {K T : ℕ} (hK : 0 < K) (hT : 2 ≤ T) {Δ : Fin K → ℝ}
    (hΔ₀ : Δ ⟨0, hK⟩ = 0) :
    charEq K Δ T (nStarOpt K Δ T) = 1 := by
  obtain ⟨y₀, ⟨hy₀_pos, hy₀_eq⟩, _⟩ := existsUnique_nStarOpt hK hT hΔ₀
  have hset_eq : {y : ℝ | 0 < y ∧ charEq K Δ T y ≤ 1} = Set.Ioc 0 y₀ := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_Ioc]
    refine and_congr_right fun hy_pos ↦ ?_
    constructor
    · intro hle
      by_contra hgt
      push Not at hgt
      have hlt : charEq K Δ T y₀ < charEq K Δ T y :=
        charEq_strictMonoOn hK hT hΔ₀ hy₀_pos hy_pos hgt
      linarith
    · intro hy_le
      rcases hy_le.lt_or_eq with hlt | rfl
      · exact (charEq_strictMonoOn hK hT hΔ₀ hy_pos hy₀_pos hlt).le.trans hy₀_eq.le
      · exact hy₀_eq.le
  have hsup : nStarOpt K Δ T = y₀ := by
    rw [nStarOpt_def, hset_eq, csSup_Ioc hy₀_pos]
  rw [hsup]
  exact hy₀_eq

/-- Lower bound `1 / K ≤ n^\star / T` (Section 5.1.5). -/
theorem inv_K_le_nStarOpt_div_T {K T : ℕ} (hK : 0 < K) (hT : 2 ≤ T) {Δ : Fin K → ℝ}
    (hΔ₀ : Δ ⟨0, hK⟩ = 0) :
    1 / (K : ℝ) ≤ nStarOpt K Δ T / (T : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlo_pos : 0 < (T : ℝ) / (K : ℝ) := div_pos hT_pos hK_pos
  have hlo_mem : (T : ℝ) / (K : ℝ) ∈ {y : ℝ | 0 < y ∧ charEq K Δ T y ≤ 1} :=
    ⟨hlo_pos, charEq_div_K_le_one hK hT Δ⟩
  have hbdd : BddAbove {y : ℝ | 0 < y ∧ charEq K Δ T y ≤ 1} := by
    refine ⟨(T : ℝ), fun y hy ↦ ?_⟩
    by_contra hgt
    push Not at hgt
    have := one_lt_charEq_of_gt hK hT hΔ₀ hgt
    linarith [hy.2]
  have hle : (T : ℝ) / (K : ℝ) ≤ nStarOpt K Δ T := le_csSup hbdd hlo_mem
  have hmul : (T : ℝ) ≤ nStarOpt K Δ T * (K : ℝ) := (div_le_iff₀ hK_pos).mp hle
  rw [div_le_div_iff₀ hK_pos hT_pos]
  linarith

/-- Upper bound `n^\star / T ≤ 1` (Section 5.1.5). -/
theorem nStarOpt_div_T_le_one {K T : ℕ} (hK : 0 < K) (hT : 2 ≤ T) {Δ : Fin K → ℝ}
    (hΔ₀ : Δ ⟨0, hK⟩ = 0) :
    nStarOpt K Δ T / (T : ℝ) ≤ 1 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hne : {y : ℝ | 0 < y ∧ charEq K Δ T y ≤ 1}.Nonempty :=
    ⟨(T : ℝ) / (K : ℝ), div_pos hT_pos hK_pos, charEq_div_K_le_one hK hT Δ⟩
  have hle : nStarOpt K Δ T ≤ (T : ℝ) := by
    refine csSup_le hne fun y hy ↦ ?_
    by_contra hgt
    push Not at hgt
    have := one_lt_charEq_of_gt hK hT hΔ₀ hgt
    linarith [hy.2]
  exact (div_le_one hT_pos).mpr hle

/-- Strict positivity of `nStarOpt K Δ T`. -/
theorem nStarOpt_pos {K T : ℕ} (hK : 0 < K) (hT : 2 ≤ T) {Δ : Fin K → ℝ}
    (hΔ₀ : Δ ⟨0, hK⟩ = 0) :
    0 < nStarOpt K Δ T := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have h := inv_K_le_nStarOpt_div_T hK hT hΔ₀
  rw [div_le_div_iff₀ hK_pos hT_pos] at h
  have : 0 < 1 * (T : ℝ) := by linarith
  nlinarith

/-- Strict positivity of `armTargetPulls K Δ T a`. -/
theorem armTargetPulls_pos {K T : ℕ} (hK : 0 < K) (hT : 2 ≤ T) {Δ : Fin K → ℝ}
    (hΔ₀ : Δ ⟨0, hK⟩ = 0) (a : Fin K) :
    0 < armTargetPulls K Δ T a := by
  rw [armTargetPulls_def]
  have hn : 0 < Real.sqrt (nStarOpt K Δ T) := Real.sqrt_pos.mpr (nStarOpt_pos hK hT hΔ₀)
  have hden : 0 < 1 / Real.sqrt (nStarOpt K Δ T) +
      Real.sqrt ((Δ a) ^ 2 / (2 * Real.log T)) := by
    linarith [one_div_pos.mpr hn, Real.sqrt_nonneg ((Δ a) ^ 2 / (2 * Real.log T))]
  exact one_div_pos.mpr (sq_pos_of_pos hden)

end CharacteristicEquation

/-! ### 2. Finite-Sample Sub-Gaussian LIL Concentration (`Lemma 5.1`) -/

section LILConcentration

private noncomputable def lilWeight (i : ℕ) : ℝ :=
  1 / (((i : ℝ) + 1) * ((i : ℝ) + 2))

private lemma lilWeight_pos (i : ℕ) : 0 < lilWeight i := by
  unfold lilWeight
  positivity

private lemma lilWeight_le_half (i : ℕ) : lilWeight i ≤ 1 / 2 := by
  unfold lilWeight
  have h1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have h2 : (2 : ℝ) ≤ (i : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hmul : (2 : ℝ) ≤ ((i : ℝ) + 1) * ((i : ℝ) + 2) := by nlinarith
  exact one_div_le_one_div_of_le (by norm_num) hmul

private lemma sum_range_lilWeight (n : ℕ) :
    ∑ i ∈ Finset.range n, lilWeight i = 1 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    unfold lilWeight
    push_cast
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp [hk1, hk2]
    ring

private lemma hasSum_lilWeight : HasSum lilWeight 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i ↦ (lilWeight_pos i).le)]
  simp_rw [sum_range_lilWeight]
  have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using tendsto_const_nhds.sub hinv

private noncomputable def lilTilt (δ : ℝ) (i : ℕ) : ℝ :=
  Real.sqrt (2 * Real.log (1 / (δ * lilWeight i)) / (2 : ℝ) ^ (i + 1))

private lemma lilTilt_pos {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (i : ℕ) :
    0 < lilTilt δ i := by
  unfold lilTilt
  refine Real.sqrt_pos.mpr (div_pos (mul_pos two_pos (Real.log_pos ?_)) (by positivity))
  have hprod : δ * lilWeight i < 1 := by
    have := lilWeight_le_half i
    nlinarith
  exact (one_lt_div (mul_pos hδ₀ (lilWeight_pos i))).mpr hprod

private noncomputable def shiftNatFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X : ℕ → Ω → ℝ) (hmeas : ∀ k, Measurable (X k)) : Filtration ℕ mΩ where
  seq
    | 0 => ⊥
    | n + 1 => Filtration.natural X (fun k ↦ (hmeas k).stronglyMeasurable) n
  mono' i j hij := by
    cases i with
    | zero => exact bot_le
    | succ i =>
      cases j with
      | zero => omega
      | succ j => exact (Filtration.natural X _).mono (Nat.le_of_succ_le_succ hij)
  le' j := by
    cases j with
    | zero => exact bot_le
    | succ j => exact (Filtration.natural X _).le j

private lemma condExp_exp_mul_shiftNatFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hsubG : ∀ k, HasSubgaussianMGF (X k) 1 P) (η : ℝ) (n : ℕ) :
    P[fun ω ↦ Real.exp (η * X n ω) | shiftNatFiltration X hmeas n] ≤ᵐ[P]
      fun _ ↦ Real.exp (1 * η ^ 2 / 2) := by
  have hmgf : ∫ ω, Real.exp (η * X n ω) ∂P ≤ Real.exp (1 * η ^ 2 / 2) :=
    (hsubG n).mgf_le η
  cases n with
  | zero =>
    change P[fun ω ↦ Real.exp (η * X 0 ω) | ⊥] ≤ᵐ[P] fun _ ↦ Real.exp (1 * η ^ 2 / 2)
    rw [condExp_bot]
    exact Eventually.of_forall fun _ ↦ hmgf
  | succ m =>
    let ℱnat := Filtration.natural X (fun k ↦ (hmeas k).stronglyMeasurable)
    have hℱeq : shiftNatFiltration X hmeas (m + 1) = ℱnat m := rfl
    rw [hℱeq]
    have hexp_meas : Measurable (fun ω ↦ Real.exp (η * X (m + 1) ω)) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul (hmeas (m + 1)))
    have hiInd : iIndep (fun k ↦ MeasurableSpace.comap (X k) inferInstance) P :=
      (iIndepFun_iff_iIndep _ X P).mp hindep
    have h_iSup := indep_iSup_of_disjoint (fun k ↦ (hmeas k).comap_le) hiInd
      (S := {m + 1}) (T := Set.Iic m) (by simp)
    simp only [_root_.iSup_singleton] at h_iSup
    have hℱeq2 : (⨆ i ∈ Set.Iic m, MeasurableSpace.comap (X i) Real.measurableSpace) = ℱnat m := rfl
    rw [hℱeq2] at h_iSup
    have hf_m1 : @Measurable Ω ℝ (MeasurableSpace.comap (X (m + 1)) Real.measurableSpace)
        Real.measurableSpace (fun ω ↦ Real.exp (η * X (m + 1) ω)) :=
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).comp
        (comap_measurable _)
    have hce_eq : P[fun ω ↦ Real.exp (η * X (m + 1) ω) | ℱnat m] =ᵐ[P]
        fun _ ↦ ∫ ω, Real.exp (η * X (m + 1) ω) ∂P := by
      refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱnat.le m)
        ((hsubG (m + 1)).integrable_exp_mul η)
        (fun s _ hs_fin ↦ integrableOn_const hs_fin.ne)
        (fun s hs _ ↦ ?_) stronglyMeasurable_const.aestronglyMeasurable).symm
      have hind_fun :
          IndepFun (s.indicator (1 : Ω → ℝ)) (fun ω ↦ Real.exp (η * X (m + 1) ω)) P := by
        rw [IndepFun, Kernel.IndepFun]
        intro t1 t2 ht1 ht2
        exact h_iSup.symm t1 t2
          ((measurable_const.indicator hs).comap_le t1 ht1) (hf_m1.comap_le t2 ht2)
      have hprod := hind_fun.integral_fun_mul_eq_mul_integral
        (measurable_const.indicator (ℱnat.le m s hs)).aestronglyMeasurable
        hexp_meas.aestronglyMeasurable
      have h_ind_eq :
          (∫ ω, s.indicator (1 : Ω → ℝ) ω * Real.exp (η * X (m + 1) ω) ∂P) =
            ∫ ω in s, Real.exp (η * X (m + 1) ω) ∂P := by
        rw [← integral_indicator (ℱnat.le m s hs)]
        congr 1 with ω
        by_cases hω : ω ∈ s <;> simp [hω]
      rw [← h_ind_eq, hprod, integral_indicator (ℱnat.le m s hs)]
      simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, one_mul, mul_comm]
    filter_upwards [hce_eq] with ω hω
    rw [hω]
    exact hmgf

private lemma ennreal_toReal_tsum_ofReal {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    (∑' n, ENNReal.ofReal (f n)).toReal = ∑' n, f n := by
  by_cases hs : Summable f
  · rw [← ENNReal.ofReal_tsum_of_nonneg hf hs, ENNReal.toReal_ofReal (tsum_nonneg hf)]
  · have htop : ∑' n, ENNReal.ofReal (f n) = ⊤ := by
      by_contra hne
      have hsumm := ENNReal.summable_toReal hne
      have heq : (fun n ↦ (ENNReal.ofReal (f n)).toReal) = f :=
        funext fun n ↦ ENNReal.toReal_ofReal (hf n)
      rw [heq] at hsumm
      exact hs hsumm
    rw [htop, ENNReal.toReal_top, tsum_eq_zero_of_not_summable hs]

private lemma supermartingale_lilMixture {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hsubG : ∀ k, HasSubgaussianMGF (X k) 1 P) (δ : ℝ) :
    Supermartingale
      (fun t ω ↦ ∑' i : ℕ, lilWeight i * subgaussianExpProcess X 1 (lilTilt δ i) t ω)
      (shiftNatFiltration X hmeas) P := by
  let ℱ := shiftNatFiltration X hmeas
  let M : ℕ → ℕ → Ω → ℝ := fun i ↦ subgaussianExpProcess X 1 (lilTilt δ i)
  have hM_test (i : ℕ) : IsTestSupermartingale (M i) ℱ P := by
    refine isTestSupermartingale_subgaussianExpProcess (ℱ := ℱ) (c := 1) (lam := lilTilt δ i)
      (fun n ↦ ?_) (fun n ↦ (hsubG n).integrable_exp_mul (lilTilt δ i))
      (condExp_exp_mul_shiftNatFiltration hmeas hindep hsubG (lilTilt δ i))
    change StronglyMeasurable[Filtration.natural X (fun k ↦ (hmeas k).stronglyMeasurable) n] (X n)
    exact ((comap_measurable (X n)).mono (le_iSup₂ (f := fun j (_ : j ≤ n) ↦
      MeasurableSpace.comap (X j) inferInstance) n le_rfl) le_rfl).stronglyMeasurable
  have hM_int_le_one (i t : ℕ) : ∫ ω, M i t ω ∂P ≤ 1 := by
    have hcond := (hM_test i).supermartingale.2.1 0 t (Nat.zero_le t)
    calc ∫ ω, M i t ω ∂P
        = ∫ ω, P[M i t | ℱ 0] ω ∂P := (integral_condExp (ℱ.le 0)).symm
      _ ≤ ∫ ω, M i 0 ω ∂P :=
          integral_mono_ae integrable_condExp ((hM_test i).supermartingale.2.2 0) hcond
      _ = 1 := by simp [M]
  have hterm_meas (i t : ℕ) : StronglyMeasurable[ℱ t] (fun ω ↦ lilWeight i * M i t ω) :=
    ((hM_test i).supermartingale.1 t).const_mul (lilWeight i)
  have hterm_nonneg (i t : ℕ) (ω : Ω) : 0 ≤ lilWeight i * M i t ω :=
    mul_nonneg (lilWeight_pos i).le (subgaussianExpProcess_nonneg X 1 (lilTilt δ i) t ω)
  have hterm_int (i t : ℕ) : Integrable (fun ω ↦ lilWeight i * M i t ω) P :=
    ((hM_test i).supermartingale.2.2 t).const_mul (lilWeight i)
  have hsum_int_bdd (t : ℕ) : Summable (fun i : ℕ ↦ ∫ ω, ‖lilWeight i * M i t ω‖ ∂P) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun i ↦ ?_) hasSum_lilWeight.summable
    have hnorm : (fun ω ↦ ‖lilWeight i * M i t ω‖) = fun ω ↦ lilWeight i * M i t ω := by
      ext ω
      exact Real.norm_of_nonneg (hterm_nonneg i t ω)
    rw [hnorm, integral_const_mul]
    exact mul_le_of_le_one_right (lilWeight_pos i).le (hM_int_le_one i t)
  have hZ_adp : StronglyAdapted ℱ (fun t ω ↦ ∑' i : ℕ, lilWeight i * M i t ω) := fun t ↦ by
    dsimp only
    have heq : (fun ω ↦ ∑' i : ℕ, lilWeight i * M i t ω) =
        fun ω ↦ (∑' i : ℕ, ENNReal.ofReal (lilWeight i * M i t ω)).toReal :=
      funext fun ω ↦ (ennreal_toReal_tsum_ofReal (fun i ↦ hterm_nonneg i t ω)).symm
    have hm_enn : Measurable[ℱ t]
        (fun ω ↦ ∑' i : ℕ, ENNReal.ofReal (lilWeight i * M i t ω)) := by
      simp_rw [ENNReal.tsum_eq_iSup_nat]
      exact Measurable.iSup fun N ↦
        Finset.measurable_sum (Finset.range N) fun i _ ↦
          ENNReal.measurable_ofReal.comp (hterm_meas i t).measurable
    rw [heq]
    exact hm_enn.ennreal_toReal.stronglyMeasurable
  have hZ_int (t : ℕ) : Integrable (fun ω ↦ ∑' i : ℕ, lilWeight i * M i t ω) P := by
    refine ⟨((hZ_adp t).mono (ℱ.le t)).aestronglyMeasurable, ?_⟩
    have hsum1 : (∑' i : ℕ, ENNReal.ofReal (lilWeight i)) = ENNReal.ofReal 1 :=
      (ENNReal.ofReal_tsum_of_nonneg (fun i ↦ (lilWeight_pos i).le)
        hasSum_lilWeight.summable).symm.trans (congrArg ENNReal.ofReal hasSum_lilWeight.tsum_eq)
    have h_enorm_le (ω : Ω) :
        ‖∑' i : ℕ, lilWeight i * M i t ω‖ₑ ≤
          ∑' i : ℕ, ENNReal.ofReal (lilWeight i * M i t ω) := by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (tsum_nonneg fun i ↦ hterm_nonneg i t ω)]
      by_cases hs : Summable (fun i ↦ lilWeight i * M i t ω)
      · exact (ENNReal.ofReal_tsum_of_nonneg (fun i ↦ hterm_nonneg i t ω) hs).le
      · rw [tsum_eq_zero_of_not_summable hs, ENNReal.ofReal_zero]
        exact bot_le
    have hlint_le : (∫⁻ ω, ‖∑' i : ℕ, lilWeight i * M i t ω‖ₑ ∂P) ≤ ENNReal.ofReal 1 := by
      calc (∫⁻ ω, ‖∑' i : ℕ, lilWeight i * M i t ω‖ₑ ∂P)
          ≤ ∫⁻ ω, ∑' i : ℕ, ENNReal.ofReal (lilWeight i * M i t ω) ∂P :=
              lintegral_mono h_enorm_le
        _ = ∑' i : ℕ, ∫⁻ ω, ENNReal.ofReal (lilWeight i * M i t ω) ∂P :=
              lintegral_tsum fun i ↦
                ENNReal.measurable_ofReal.comp_aemeasurable (hterm_int i t).aemeasurable
        _ ≤ ∑' i : ℕ, ENNReal.ofReal (lilWeight i) := by
              refine tsum_le_tsum fun i ↦ ?_
              calc ∫⁻ ω, ENNReal.ofReal (lilWeight i * M i t ω) ∂P
                  = ENNReal.ofReal (∫ ω, lilWeight i * M i t ω ∂P) :=
                      (ofReal_integral_eq_lintegral_ofReal (hterm_int i t)
                        (Eventually.of_forall (hterm_nonneg i t))).symm
                _ ≤ ENNReal.ofReal (lilWeight i) := by
                      refine ENNReal.ofReal_le_ofReal ?_
                      rw [integral_const_mul]
                      exact mul_le_of_le_one_right (lilWeight_pos i).le (hM_int_le_one i t)
        _ = ENNReal.ofReal 1 := hsum1
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  refine supermartingale_of_setIntegral_succ_le hZ_adp hZ_int fun t s hs ↦ ?_
  have hs_meas : MeasurableSet s := ℱ.le t s hs
  have hsum_set_succ : Summable (fun i : ℕ ↦ ∫ ω in s, ‖lilWeight i * M i (t + 1) ω‖ ∂P) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ setIntegral_nonneg hs_meas fun _ _ ↦ norm_nonneg _)
      (fun i ↦ ?_) (hsum_int_bdd (t + 1))
    exact setIntegral_le_integral (hterm_int i (t + 1)).norm
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
  have hsum_set_curr : Summable (fun i : ℕ ↦ ∫ ω in s, ‖lilWeight i * M i t ω‖ ∂P) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ setIntegral_nonneg hs_meas fun _ _ ↦ norm_nonneg _)
      (fun i ↦ ?_) (hsum_int_bdd t)
    exact setIntegral_le_integral (hterm_int i t).norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm
      (fun i ↦ (hterm_int i (t + 1)).restrict) hsum_set_succ,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm
      (fun i ↦ (hterm_int i t).restrict) hsum_set_curr]
  refine Summable.tsum_le_tsum (fun i ↦ ?_)
    (hsum_set_succ.of_norm_bounded_eventually
      (Eventually.of_forall fun i ↦ norm_integral_le_integral_norm _))
    (hsum_set_curr.of_norm_bounded_eventually
      (Eventually.of_forall fun i ↦ norm_integral_le_integral_norm _))
  rw [integral_const_mul, integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (lilWeight_pos i).le
  exact (hM_test i).supermartingale.setIntegral_le (Nat.le_succ t) hs

private lemma lil_dyadic_algebra {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) {t : ℕ} (ht : 1 ≤ t)
    {s : ℝ}
    (hs : Real.sqrt ((9 / (4 * (t : ℝ))) * Real.log ((Real.logb 2 (4 * (t : ℝ))) ^ 2 / δ)) ≤
      s / (t : ℝ)) :
    1 / δ ≤ lilWeight (Nat.log 2 t) *
      Real.exp (lilTilt δ (Nat.log 2 t) * s - (t : ℝ) * (lilTilt δ (Nat.log 2 t)) ^ 2 / 2) := by
  let i := Nat.log 2 t
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2pow_le : (2 : ℝ) ^ i ≤ (t : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : t ≠ 0)
  have ht_lt_2pow : (t : ℝ) < (2 : ℝ) ^ (i + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two t
  have hi_le_logb : (i : ℝ) ≤ Real.logb 2 (t : ℝ) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two ht_pos]
    simpa [Real.rpow_natCast] using h2pow_le
  have hlogb4 : Real.logb 2 (4 * (t : ℝ)) = 2 + Real.logb 2 (t : ℝ) := by
    rw [Real.logb_mul (by norm_num) ht_pos.ne']
    have h4 : Real.logb 2 4 = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow]
      simp
    rw [h4]
  have hweight_inv : 1 / (δ * lilWeight i) ≤ (Real.logb 2 (4 * (t : ℝ))) ^ 2 / δ := by
    have hw_inv : 1 / (δ * lilWeight i) = ((i : ℝ) + 1) * ((i : ℝ) + 2) / δ := by
      unfold lilWeight
      field_simp [hδ₀.ne']
    rw [hw_inv]
    have hquad : ((i : ℝ) + 1) * ((i : ℝ) + 2) ≤ (Real.logb 2 (4 * (t : ℝ))) ^ 2 := by
      have hi2 : (i : ℝ) + 2 ≤ Real.logb 2 (4 * (t : ℝ)) := by linarith
      have hi1 : (i : ℝ) + 1 ≤ Real.logb 2 (4 * (t : ℝ)) := by linarith
      nlinarith [show (0 : ℝ) ≤ (i : ℝ) + 1 by positivity]
    exact div_le_div_of_nonneg_right hquad hδ₀.le
  have hlog_le :
      Real.log (1 / (δ * lilWeight i)) ≤ Real.log ((Real.logb 2 (4 * (t : ℝ))) ^ 2 / δ) :=
    Real.log_le_log (div_pos one_pos (mul_pos hδ₀ (lilWeight_pos i))) hweight_inv
  have hlog_nn : 0 ≤ Real.log (1 / (δ * lilWeight i)) := by
    refine Real.log_nonneg ?_
    have := lilWeight_le_half i
    have : δ * lilWeight i ≤ 1 := by nlinarith
    exact (one_le_div (mul_pos hδ₀ (lilWeight_pos i))).mpr this
  let u : ℝ := (2 : ℝ) ^ (i + 1) / (t : ℝ)
  have hu_ge1 : 1 ≤ u := by
    dsimp only [u]
    rw [one_le_div ht_pos]
    exact ht_lt_2pow.le
  have hu_le2 : u ≤ 2 := by
    dsimp only [u]
    rw [div_le_iff₀ ht_pos, pow_succ]
    linarith
  have hsqrt_sum : Real.sqrt u + Real.sqrt (1 / u) ≤ 3 / Real.sqrt 2 := by
    have hsu : Real.sqrt u ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hu_le2
    have h1 : Real.sqrt u - Real.sqrt 2 ≤ 0 := by linarith
    have h2 : 0 ≤ Real.sqrt u * Real.sqrt 2 - 1 := by
      have : 1 ≤ Real.sqrt u := Real.one_le_sqrt.mpr hu_ge1
      have : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
      nlinarith
    have hdiff : (Real.sqrt u - Real.sqrt 2) * (Real.sqrt u * Real.sqrt 2 - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h1 h2
    have hsu_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr (by positivity)
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h_eq : Real.sqrt (1 / u) = 1 / Real.sqrt u := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    rw [h_eq, add_div' _ _ _ hsu_pos.ne', div_le_div_iff₀ hsu_pos hs2_pos]
    have hsq_u : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt (by positivity)
    have hsq_2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  have hη_pos : 0 < lilTilt δ i := lilTilt_pos hδ₀ hδ₁ i
  have hη_sq : (lilTilt δ i) ^ 2 = 2 * Real.log (1 / (δ * lilWeight i)) / (2 : ℝ) ^ (i + 1) :=
    Real.sq_sqrt (by positivity)
  have hthresh :
      lilTilt δ i / 2 + (2 : ℝ) ^ (i + 1) * lilTilt δ i / (2 * (t : ℝ)) ≤ s / (t : ℝ) := by
    have hfactor : lilTilt δ i / 2 + (2 : ℝ) ^ (i + 1) * lilTilt δ i / (2 * (t : ℝ)) =
        (Real.sqrt u + Real.sqrt (1 / u)) *
          Real.sqrt (Real.log (1 / (δ * lilWeight i)) / (2 * (t : ℝ))) := by
      have hu_eq : Real.sqrt u = Real.sqrt ((2 : ℝ) ^ (i + 1)) / Real.sqrt (t : ℝ) :=
        Real.sqrt_div (by positivity) (t : ℝ)
      have hiu_eq : Real.sqrt (1 / u) = Real.sqrt (t : ℝ) / Real.sqrt ((2 : ℝ) ^ (i + 1)) := by
        have : 1 / u = (t : ℝ) / (2 : ℝ) ^ (i + 1) := by dsimp only [u]; rw [one_div_div]
        rw [this, Real.sqrt_div ht_pos.le]
      have hη_eq : lilTilt δ i =
          Real.sqrt (2 * Real.log (1 / (δ * lilWeight i))) / Real.sqrt ((2 : ℝ) ^ (i + 1)) :=
        Real.sqrt_div (by positivity) _
      rw [hu_eq, hiu_eq, hη_eq, Real.sqrt_mul (by norm_num) (Real.log (1 / (δ * lilWeight i))),
        Real.sqrt_div hlog_nn, Real.sqrt_mul (by norm_num) (t : ℝ)]
      have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hst_ne : Real.sqrt (t : ℝ) ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
      have hs2i_ne : Real.sqrt ((2 : ℝ) ^ (i + 1)) ≠ 0 :=
        (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hs2_ne, hst_ne, hs2i_ne]
      rw [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sq_sqrt ht_pos.le,
        Real.sq_sqrt (show (0 : ℝ) ≤ (2 : ℝ) ^ (i + 1) by positivity)]
      ring
    rw [hfactor]
    calc (Real.sqrt u + Real.sqrt (1 / u)) *
            Real.sqrt (Real.log (1 / (δ * lilWeight i)) / (2 * (t : ℝ)))
        ≤ (3 / Real.sqrt 2) *
            Real.sqrt (Real.log ((Real.logb 2 (4 * (t : ℝ))) ^ 2 / δ) / (2 * (t : ℝ))) := by
          refine mul_le_mul hsqrt_sum
            (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hlog_le (by positivity)))
            (Real.sqrt_nonneg _) (by positivity)
      _ = Real.sqrt ((9 / (4 * (t : ℝ))) * Real.log ((Real.logb 2 (4 * (t : ℝ))) ^ 2 / δ)) := by
          rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 3 / Real.sqrt 2 by positivity),
            ← Real.sqrt_mul (by positivity)]
          congr 1
          rw [div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
          ring
      _ ≤ s / (t : ℝ) := hs
  have hexp_ge :
      Real.log (1 / (δ * lilWeight i)) ≤ lilTilt δ i * s - (t : ℝ) * (lilTilt δ i) ^ 2 / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hthresh (mul_pos hη_pos ht_pos).le
    have h_lhs : lilTilt δ i * (t : ℝ) *
        (lilTilt δ i / 2 + (2 : ℝ) ^ (i + 1) * lilTilt δ i / (2 * (t : ℝ))) =
        (t : ℝ) * (lilTilt δ i) ^ 2 / 2 + Real.log (1 / (δ * lilWeight i)) := by
      have h2i_ne : (2 : ℝ) ^ (i + 1) ≠ 0 := by positivity
      calc lilTilt δ i * (t : ℝ) *
              (lilTilt δ i / 2 + (2 : ℝ) ^ (i + 1) * lilTilt δ i / (2 * (t : ℝ)))
          = (t : ℝ) * (lilTilt δ i) ^ 2 / 2 + (2 : ℝ) ^ (i + 1) * lilTilt δ i ^ 2 / 2 := by
            field_simp [ht_pos.ne']
        _ = (t : ℝ) * (lilTilt δ i) ^ 2 / 2 + Real.log (1 / (δ * lilWeight i)) := by
            rw [hη_sq]
            field_simp [h2i_ne]
    have h_rhs : lilTilt δ i * (t : ℝ) * (s / (t : ℝ)) = lilTilt δ i * s := by
      field_simp [ht_pos.ne']
    linarith
  calc 1 / δ
      = lilWeight i * (1 / (δ * lilWeight i)) := by
        have hw_ne : lilWeight i ≠ 0 := (lilWeight_pos i).ne'
        field_simp [hw_ne, hδ₀.ne']
    _ = lilWeight i * Real.exp (Real.log (1 / (δ * lilWeight i))) := by
        rw [Real.exp_log (div_pos one_pos (mul_pos hδ₀ (lilWeight_pos i)))]
    _ ≤ lilWeight i *
          Real.exp (lilTilt δ i * s - (t : ℝ) * (lilTilt δ i) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_ge) (lilWeight_pos i).le

/-- One-sided finite-sample sub-Gaussian LIL maximal inequality (Appendix B.1):
for i.i.d. `1`-sub-Gaussian zero-mean random variables `X_0, X_1, ...` and `0 < δ < 1`,
`\mathbb{P}(\exists t \ge 1, \bar{X}_t > \sqrt{\frac{9}{4t} \log \frac{(\log_2(4t))^2}{\delta}})
\le \delta`. -/
theorem lil_concentration_one_sided {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hsubG : ∀ k, HasSubgaussianMGF (X k) 1 P) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    P.real {ω | ∃ t : ℕ, 1 ≤ t ∧
      Real.sqrt ((9 / (4 * (t : ℝ))) * Real.log ((Real.logb 2 (4 * (t : ℝ))) ^ 2 / δ)) <
        (∑ k ∈ Finset.range t, X k ω) / (t : ℝ)} ≤ δ := by
  let Z : ℕ → Ω → ℝ := fun t ω ↦
    ∑' i : ℕ, lilWeight i * subgaussianExpProcess X 1 (lilTilt δ i) t ω
  have hZ_super := supermartingale_lilMixture hmeas hindep hsubG δ
  have hZ0 : ∀ ω, Z 0 ω = 1 := fun ω ↦ by
    simp only [Z, subgaussianExpProcess_zero, Pi.one_apply, mul_one]
    exact hasSum_lilWeight.tsum_eq
  have hZ0_int : ∫ ω, Z 0 ω ∂P ≤ 1 := by
    simp_rw [hZ0]
    simp
  have hZ_nn : ∀ t ω, 0 ≤ Z t ω := fun t ω ↦
    tsum_nonneg fun i ↦ mul_nonneg (lilWeight_pos i).le
      (subgaussianExpProcess_nonneg X 1 (lilTilt δ i) t ω)
  have hville := hZ_super.measureReal_exists_one_div_le_le (fun n ↦ Eventually.of_forall (hZ_nn n))
    hZ0_int hδ₀
  refine (measureReal_mono ?_).trans hville
  rintro ω ⟨t, ht1, ht_gt⟩
  refine ⟨t, ?_⟩
  let i := Nat.log 2 t
  have hsumm :
      Summable (fun j : ℕ ↦ lilWeight j * subgaussianExpProcess X 1 (lilTilt δ j) t ω) := by
    have h2pow_all : ∀ j : ℕ, ((j : ℝ) + 1) * ((j : ℝ) + 2) ≤ 4 * (2 : ℝ) ^ (j + 1) := by
      intro j
      induction j with
      | zero => norm_num
      | succ k ih =>
        have hpow_ge : (k : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) := by
          have : k + 1 ≤ 2 ^ (k + 1) := Nat.le_of_lt Nat.lt_two_pow_self
          exact_mod_cast this
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
        have hpow_succ : (2 : ℝ) ^ (k + 1 + 1) = 2 * (2 : ℝ) ^ (k + 1) := by ring
        rw [hpow_succ]
        push_cast
        nlinarith
    have hη_bdd : ∀ j : ℕ, lilTilt δ j ≤ Real.sqrt (2 * (4 / δ + 2)) := fun j ↦ by
      unfold lilTilt
      refine Real.sqrt_le_sqrt ?_
      have hlog_le : Real.log (1 / (δ * lilWeight j)) ≤ 1 / (δ * lilWeight j) :=
        (Real.log_le_sub_one_of_pos (div_pos one_pos (mul_pos hδ₀ (lilWeight_pos j)))).trans
          (by linarith)
      have h1 : 1 / (δ * lilWeight j) = ((j : ℝ) + 1) * ((j : ℝ) + 2) / δ := by
        unfold lilWeight
        field_simp [hδ₀.ne']
      have h2pow := h2pow_all j
      have hdiv : 2 * Real.log (1 / (δ * lilWeight j)) / (2 : ℝ) ^ (j + 1) ≤ 8 / δ := by
        have hnum : 2 * Real.log (1 / (δ * lilWeight j)) ≤
            2 * (((j : ℝ) + 1) * ((j : ℝ) + 2) / δ) := by
          linarith
        rw [div_le_div_iff₀ (by positivity) hδ₀]
        have hstep : ((j : ℝ) + 1) * ((j : ℝ) + 2) / δ * δ = ((j : ℝ) + 1) * ((j : ℝ) + 2) :=
          div_mul_cancel₀ _ hδ₀.ne'
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (j + 1) by positivity]
      have h8 : 8 / δ = 2 * (4 / δ) := by ring
      linarith
    let Mmax := Real.exp (Real.sqrt (2 * (4 / δ + 2)) * |∑ k ∈ Finset.range t, X k ω|)
    refine Summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg (lilWeight_pos j).le (subgaussianExpProcess_nonneg X 1 (lilTilt δ j) t ω))
      (fun j ↦ ?_) (hasSum_lilWeight.summable.mul_right Mmax)
    refine mul_le_mul_of_nonneg_left ?_ (lilWeight_pos j).le
    rw [subgaussianExpProcess_def]
    refine Real.exp_le_exp.mpr ?_
    have hη_nn : 0 ≤ lilTilt δ j := (lilTilt_pos hδ₀ hδ₁ j).le
    have h1 : lilTilt δ j * ∑ k ∈ Finset.range t, X k ω ≤
        Real.sqrt (2 * (4 / δ + 2)) * |∑ k ∈ Finset.range t, X k ω| := by
      calc lilTilt δ j * ∑ k ∈ Finset.range t, X k ω
          ≤ lilTilt δ j * |∑ k ∈ Finset.range t, X k ω| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hη_nn
        _ ≤ Real.sqrt (2 * (4 / δ + 2)) * |∑ k ∈ Finset.range t, X k ω| :=
            mul_le_mul_of_nonneg_right (hη_bdd j) (abs_nonneg _)
    have h2 : 0 ≤ (t : ℝ) * (lilTilt δ j) ^ 2 / 2 := by positivity
    linarith
  have h_alg :
      1 / δ ≤ lilWeight i * subgaussianExpProcess X 1 (lilTilt δ i) t ω := by
    dsimp only [i]
    rw [subgaussianExpProcess_def]
    convert lil_dyadic_algebra hδ₀ hδ₁ ht1 ht_gt.le using 3
    ring
  exact h_alg.trans
    (Summable.le_tsum hsumm i fun j _ ↦ mul_nonneg (lilWeight_pos j).le
      (subgaussianExpProcess_nonneg X 1 (lilTilt δ j) t ω))

private lemma measure_ge_null_of_hasSubgaussianMGF_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : HasSubgaussianMGF X 0 P) {c : ℝ} (hc : 0 < c) :
    P {ω | c ≤ X ω} = 0 := by
  have hreal : P.real {ω | c ≤ X ω} = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) measureReal_nonneg
    let u : ℝ := max 1 ((|Real.log (ε / 2)| + 1) / c)
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hmarkov : Real.exp (u * c) * P.real {ω | c ≤ X ω} ≤ 1 := by
      have hm := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
        (hX.integrable_exp_mul u) (Real.exp (u * c))
      have hsub : {ω | Real.exp (u * c) ≤ Real.exp (u * X ω)} = {ω | c ≤ X ω} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Real.exp_le_exp]
        exact mul_le_mul_iff_of_pos_left hu_pos
      rw [hsub] at hm
      have hmgf := hX.mgf_le u
      simp only [NNReal.coe_zero, zero_mul, zero_div, Real.exp_zero] at hmgf
      exact hm.trans hmgf
    have hle_exp : P.real {ω | c ≤ X ω} ≤ Real.exp (-u * c) := by
      have hmul : P.real {ω | c ≤ X ω} ≤ (Real.exp (u * c))⁻¹ * 1 := by
        rw [inv_mul_eq_div, le_div_iff₀' (Real.exp_pos _)]
        exact hmarkov
      rwa [mul_one, ← Real.exp_neg, ← neg_mul] at hmul
    have huc : |Real.log (ε / 2)| + 1 ≤ u * c := by
      have hu_ge : (|Real.log (ε / 2)| + 1) / c ≤ u := le_max_right _ _
      exact (div_le_iff₀ hc).mp hu_ge
    have hexp_le : Real.exp (-u * c) ≤ ε := by
      have hneg_le : -u * c ≤ Real.log (ε / 2) := by
        have := neg_abs_le (Real.log (ε / 2))
        linarith
      calc Real.exp (-u * c) ≤ Real.exp (Real.log (ε / 2)) := Real.exp_le_exp.mpr hneg_le
        _ = ε / 2 := Real.exp_log (half_pos hε)
        _ ≤ ε := by linarith
    linarith
  rwa [measureReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top P _)] at hreal

private lemma ae_eq_zero_of_hasSubgaussianMGF_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : HasSubgaussianMGF X 0 P) :
    X =ᵐ[P] 0 := by
  have hpos_null : P {ω | 0 < X ω} = 0 := by
    have h_eq : {ω | 0 < X ω} = ⋃ n : ℕ, {ω | (1 / ((n : ℝ) + 1)) ≤ X ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro h
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt h
        exact ⟨n, hn.le⟩
      · rintro ⟨n, hn⟩
        exact lt_of_lt_of_le (by positivity) hn
    rw [h_eq, measure_iUnion_null_iff]
    exact fun n ↦ measure_ge_null_of_hasSubgaussianMGF_zero hX (by positivity)
  have hneg_null : P {ω | X ω < 0} = 0 := by
    have h_eq : {ω | X ω < 0} = ⋃ n : ℕ, {ω | (1 / ((n : ℝ) + 1)) ≤ -X ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro h
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.mpr h)
        exact ⟨n, hn.le⟩
      · rintro ⟨n, hn⟩
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    rw [h_eq, measure_iUnion_null_iff]
    exact fun n ↦ measure_ge_null_of_hasSubgaussianMGF_zero hX.neg (by positivity)
  rw [Filter.EventuallyEq, ae_iff]
  have hsub : {ω | X ω ≠ 0} ⊆ {ω | 0 < X ω} ∪ {ω | X ω < 0} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, ne_eq] at hω
    rcases lt_trichotomy (X ω) 0 with hlt | heq | hgt
    · exact Or.inr hlt
    · exact absurd heq hω
    · exact Or.inl hgt
  exact measure_mono_null hsub (measure_union_null hpos_null hneg_null)

/-- Two-sided finite-sample sub-Gaussian LIL maximal inequality (`Lemma 5.1`, Section 5.1):
for i.i.d. `lam`-sub-Gaussian zero-mean random variables `X_0, X_1, ...` and `0 < δ < 1`,
`\mathbb{P}(\exists t \ge 1, |\bar{X}_t| > |\lambda|`
`\sqrt{\frac{9}{4t} \log \frac{(\log_2(4t))^2}{\delta}}) \le 2\delta`. -/
theorem lil_concentration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {lam : ℝ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hsubG : ∀ k, HasSubgaussianMGF (X k) (Real.toNNReal (lam ^ 2)) P)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    P.real {ω | ∃ t : ℕ, 1 ≤ t ∧
      |lam| * Real.sqrt ((9 / (4 * (t : ℝ))) * Real.log ((Real.logb 2 (4 * (t : ℝ))) ^ 2 / δ)) <
        |(∑ k ∈ Finset.range t, X k ω) / (t : ℝ)|} ≤ 2 * δ := by
  by_cases hlam : lam = 0
  · subst hlam
    have hae : ∀ᵐ ω ∂P, ∀ k : ℕ, X k ω = 0 :=
      ae_all_iff.mpr fun k ↦ ae_eq_zero_of_hasSubgaussianMGF_zero (by simpa using hsubG k)
    have hnull : P {ω | ∃ t : ℕ, 1 ≤ t ∧
        |(0 : ℝ)| *
            Real.sqrt ((9 / (4 * (t : ℝ))) * Real.log ((Real.logb 2 (4 * (t : ℝ))) ^ 2 / δ)) <
          |(∑ k ∈ Finset.range t, X k ω) / (t : ℝ)|} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae)
      rcases hω with ⟨t, _, hlt⟩
      simp only [Set.mem_ofPred_eq, not_forall]
      by_contra hall
      push Not at hall
      have hsum0 : (∑ k ∈ Finset.range t, X k ω) / (t : ℝ) = 0 := by
        simp [Finset.sum_eq_zero fun k _ ↦ hall k]
      simp [hsum0] at hlt
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
    exact mul_nonneg zero_le_two hδ₀.le
  · have hlam_pos : 0 < |lam| := abs_pos.mpr hlam
    let Y : ℕ → Ω → ℝ := fun k ω ↦ X k ω / |lam|
    have hY_meas : ∀ k, Measurable (Y k) := fun k ↦ (hmeas k).div_const |lam|
    have hY_indep : iIndepFun Y P :=
      hindep.comp (fun _ x ↦ x / |lam|) (fun _ ↦ measurable_id.div_const |lam|)
    have hY_subG : ∀ k, HasSubgaussianMGF (Y k) 1 P := fun k ↦ by
      refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
      · have heq : (fun ω ↦ Real.exp (u * Y k ω)) = fun ω ↦ Real.exp ((u / |lam|) * X k ω) := by
          ext ω; simp [Y]; ring
        rw [heq]
        exact (hsubG k).integrable_exp_mul (u / |lam|)
      · have heq : mgf (Y k) P u = mgf (X k) P (u / |lam|) := by
          simp only [mgf, Y]
          congr 1 with ω
          congr 1
          ring
        rw [heq]
        refine ((hsubG k).mgf_le (u / |lam|)).trans_eq ?_
        congr 1
        have hlam2 : 0 < lam ^ 2 := sq_pos_of_ne_zero hlam
        have hcoe : ((Real.toNNReal (lam ^ 2) : ℝ≥0) : ℝ) = lam ^ 2 := Real.coe_toNNReal _ hlam2.le
        rw [NNReal.coe_one, hcoe, div_pow, sq_abs]
        field_simp [hlam2.ne']
    have hpos_bound := lil_concentration_one_sided hY_meas hY_indep hY_subG hδ₀ hδ₁
    have hneg_bound := lil_concentration_one_sided (fun k ↦ (hY_meas k).neg)
      (hY_indep.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg))
      (fun k ↦ (hY_subG k).neg) hδ₀ hδ₁
    let Epos := {ω | ∃ t : ℕ, 1 ≤ t ∧
      Real.sqrt ((9 / (4 * (t : ℝ))) * Real.log ((Real.logb 2 (4 * (t : ℝ))) ^ 2 / δ)) <
        (∑ k ∈ Finset.range t, Y k ω) / (t : ℝ)}
    let Eneg := {ω | ∃ t : ℕ, 1 ≤ t ∧
      Real.sqrt ((9 / (4 * (t : ℝ))) * Real.log ((Real.logb 2 (4 * (t : ℝ))) ^ 2 / δ)) <
        (∑ k ∈ Finset.range t, (-Y k ω)) / (t : ℝ)}
    have hsub : {ω | ∃ t : ℕ, 1 ≤ t ∧
        |lam| * Real.sqrt ((9 / (4 * (t : ℝ))) * Real.log ((Real.logb 2 (4 * (t : ℝ))) ^ 2 / δ)) <
          |(∑ k ∈ Finset.range t, X k ω) / (t : ℝ)|} ⊆ Epos ∪ Eneg := by
      rintro ω ⟨t, ht1, ht_gt⟩
      have hY_sum : (∑ k ∈ Finset.range t, Y k ω) / (t : ℝ) =
          ((∑ k ∈ Finset.range t, X k ω) / (t : ℝ)) / |lam| := by
        simp only [Y, ← Finset.sum_div]
        ring
      have hdiv_gt :
          Real.sqrt ((9 / (4 * (t : ℝ))) * Real.log ((Real.logb 2 (4 * (t : ℝ))) ^ 2 / δ)) <
            |(∑ k ∈ Finset.range t, Y k ω) / (t : ℝ)| := by
        rw [hY_sum, abs_div, abs_abs, lt_div_iff₀ hlam_pos, mul_comm]
        exact ht_gt
      rcases lt_abs.mp hdiv_gt with h1 | h2
      · exact Or.inl ⟨t, ht1, h1⟩
      · refine Or.inr ⟨t, ht1, ?_⟩
        simp only [Finset.sum_neg_distrib, neg_div]
        exact h2
    calc P.real {ω | ∃ t : ℕ, 1 ≤ t ∧
          |lam| *
              Real.sqrt ((9 / (4 * (t : ℝ))) * Real.log ((Real.logb 2 (4 * (t : ℝ))) ^ 2 / δ)) <
            |(∑ k ∈ Finset.range t, X k ω) / (t : ℝ)|}
        ≤ P.real (Epos ∪ Eneg) := measureReal_mono hsub
      _ ≤ P.real Epos + P.real Eneg := measureReal_union_le Epos Eneg
      _ ≤ δ + δ := add_le_add hpos_bound hneg_bound
      _ = 2 * δ := by ring

end LILConcentration

/-! ### 3. High-Probability Uniform Concentration Event (`eqn:good-event-prob`) -/

section GoodEventProbability

private lemma lil_log_bound_of_six_lt_log {K T t : ℕ} (hK : 1 ≤ K) (hlogT : 6 < Real.log T)
    (ht1 : 1 ≤ t) (htT : t ≤ T) :
    (9 / 4) * Real.log ((Real.logb 2 (4 * (t : ℝ))) ^ 2 / (3 / ((K : ℝ) * Real.log T))) ≤
      7 * Real.log (Real.log T) + 3 * Real.log K := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by
    have : 2 ≤ T := by
      by_contra hlt
      have hT1 : T ≤ 1 := by omega
      have hlog_le : Real.log T ≤ 0 := Real.log_nonpos (Nat.cast_nonneg T) (by exact_mod_cast hT1)
      linarith
    exact Nat.cast_pos.mpr (by omega)
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
  have hlogK_nn : 0 ≤ Real.log K := Real.log_nonneg hK_ge1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt : (6931 / 10000 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlog2_lt : Real.log 2 < (6932 / 10000 : ℝ) := by
    have := Real.log_two_lt_d9
    linarith
  have hlog4_lt : Real.log 4 < (13864 / 10000 : ℝ) := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    linarith
  have hlogb_pos : 0 < Real.logb 2 (4 * (t : ℝ)) := by
    refine Real.logb_pos one_lt_two ?_
    have : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht1
    linarith
  have hlogb_le : Real.logb 2 (4 * (t : ℝ)) ≤ (178 / 100 : ℝ) * Real.log T := by
    rw [Real.logb, div_le_iff₀ hlog2_pos]
    have hlog4t : Real.log (4 * (t : ℝ)) ≤ Real.log 4 + Real.log T := by
      rw [Real.log_mul (by norm_num) ht_pos.ne']
      gcongr
    have hlogT_pos : 0 < Real.log T := by linarith
    nlinarith
  have hlog_178 : Real.log (178 / 100 : ℝ) < (58 / 100 : ℝ) := by
    have hexp58 : (178 / 100 : ℝ) < Real.exp (58 / 100) := by
      have h1 := Real.sum_le_exp_of_nonneg (x := 58 / 100) (by norm_num) 5
      norm_num [Finset.sum_range_succ, Nat.factorial] at h1
      linarith
    rw [← Real.log_exp (58 / 100)]
    exact Real.log_lt_log (by norm_num) hexp58
  have hlog_logb :
      Real.log (Real.logb 2 (4 * (t : ℝ))) ≤ Real.log (178 / 100 : ℝ) + Real.log (Real.log T) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log hlogb_pos hlogb_le
  have hloglogT_gt : (179 / 100 : ℝ) < Real.log (Real.log T) := by
    have hexp_half : Real.exp (179 / 200) < (2448 / 1000 : ℝ) := by
      have hb := Real.exp_bound (x := 179 / 200) (by norm_num) (n := 6) (by norm_num)
      rw [abs_le] at hb
      norm_num [Finset.sum_range_succ, Nat.factorial] at hb
      linarith
    have hexp : Real.exp (179 / 100) < 6 := by
      have hsq : Real.exp (179 / 100) = Real.exp (179 / 200) * Real.exp (179 / 200) := by
        rw [← Real.exp_add]
        norm_num
      rw [hsq]
      nlinarith [Real.exp_pos (179 / 200)]
    rw [← Real.log_exp (179 / 100)]
    exact Real.log_lt_log (Real.exp_pos _) (hexp.trans hlogT)
  have harg : (Real.logb 2 (4 * (t : ℝ))) ^ 2 / (3 / ((K : ℝ) * Real.log T)) =
      ((Real.logb 2 (4 * (t : ℝ))) ^ 2 * ((K : ℝ) * Real.log T)) / 3 := by
    field_simp
  rw [harg, Real.log_div (by positivity) (by norm_num),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul hK_pos.ne' (by linarith),
    Real.log_pow]
  have hlog3_gt : (1 : ℝ) < Real.log 3 := by
    rw [← Real.log_exp 1]
    have h1 : Real.exp 1 < 3 := by
      have := Real.exp_one_lt_d9
      linarith
    exact Real.log_lt_log (Real.exp_pos 1) h1
  push_cast
  linarith

/-- Probability upper bound `\mathbb{P}(\mathcal{E}_T^c) \le 6 / \log T` on the complement of
the uniform concentration event `\mathcal{E}_T` (Section 5.1). -/
theorem measureReal_compl_goodEvent_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K T : ℕ} (hK : 1 ≤ K) (hT : 2 ≤ T)
    {μ σSq lam : Fin K → ℝ} {Y : Fin K → ℕ → Ω → ℝ}
    (hlam_nn : ∀ a, 0 ≤ lam a) (henv : IsSubgaussianBanditEnv P μ σSq lam Y) :
    P.real (goodEvent Y μ lam T)ᶜ ≤ 6 / Real.log T := by
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  by_cases hlog6 : Real.log T ≤ 6
  · have hge1 : 1 ≤ 6 / Real.log T := (one_le_div hlogT_pos).mpr hlog6
    exact ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans hge1
  · push Not at hlog6
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    let δ : ℝ := 3 / ((K : ℝ) * Real.log T)
    have hδ₀ : 0 < δ := div_pos (by norm_num) (mul_pos hK_pos hlogT_pos)
    have hδ₁ : δ < 1 := by
      dsimp only [δ]
      rw [div_lt_one (mul_pos hK_pos hlogT_pos)]
      have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
      nlinarith
    let BadArm : Fin K → Set Ω := fun a ↦
      {ω | ∃ t : ℕ, 1 ≤ t ∧
        |lam a| * Real.sqrt ((9 / (4 * (t : ℝ))) * Real.log ((Real.logb 2 (4 * (t : ℝ))) ^ 2 / δ)) <
          |(∑ k ∈ Finset.range t, (Y a (k + 1) ω - μ a)) / (t : ℝ)|}
    have hsub_union : (goodEvent Y μ lam T)ᶜ ⊆ ⋃ a : Fin K, BadArm a := by
      intro ω hω
      rw [goodEvent_def] at hω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
      obtain ⟨a, t, ht_mem, hgt⟩ := hω
      obtain ⟨ht1, htT⟩ := Finset.mem_Icc.mp ht_mem
      refine Set.mem_iUnion.mpr ⟨a, t, ht1, ?_⟩
      have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsum_shift :
          (∑ k ∈ Finset.range t, (Y a (k + 1) ω - μ a)) / (t : ℝ) =
            (∑ m ∈ Finset.Icc 1 t, Y a m ω) / (t : ℝ) - μ a := by
        have hIcc_range :
            ∀ s ≤ T, ∑ m ∈ Finset.Icc 1 s, Y a m ω = ∑ k ∈ Finset.range s, Y a (k + 1) ω := by
          intro s
          induction s with
          | zero => intro _; simp
          | succ k ih =>
            intro hkT
            have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
              ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp), Finset.sum_range_succ, ih (by omega), add_comm]
        rw [hIcc_range t htT, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ ht_pos.ne']
      rw [hsum_shift]
      have hrate :
          |lam a| *
              Real.sqrt ((9 / (4 * (t : ℝ))) * Real.log ((Real.logb 2 (4 * (t : ℝ))) ^ 2 / δ)) ≤
            lam a * lilScale K T / Real.sqrt (t : ℝ) := by
        have hlog_le :
            (9 / 4) * Real.log ((Real.logb 2 (4 * (t : ℝ))) ^ 2 / δ) ≤
              7 * Real.log (Real.log T) + 3 * Real.log K := by
          dsimp only [δ]
          exact lil_log_bound_of_six_lt_log hK hlog6 ht1 htT
        have hinner :
            (9 / (4 * (t : ℝ))) * Real.log ((Real.logb 2 (4 * (t : ℝ))) ^ 2 / δ) ≤
              (7 * Real.log (Real.log T) + 3 * Real.log K) / (t : ℝ) := by
          calc (9 / (4 * (t : ℝ))) * Real.log ((Real.logb 2 (4 * (t : ℝ))) ^ 2 / δ)
              = ((9 / 4) * Real.log ((Real.logb 2 (4 * (t : ℝ))) ^ 2 / δ)) / (t : ℝ) := by ring
            _ ≤ (7 * Real.log (Real.log T) + 3 * Real.log K) / (t : ℝ) :=
                  div_le_div_of_nonneg_right hlog_le ht_pos.le
        have hsqrt_le :
            Real.sqrt ((9 / (4 * (t : ℝ))) * Real.log ((Real.logb 2 (4 * (t : ℝ))) ^ 2 / δ)) ≤
              lilScale K T / Real.sqrt (t : ℝ) := by
          rw [lilScale_def]
          rw [← Real.sqrt_div (by
            have hll_nn : 0 ≤ Real.log (Real.log T) := Real.log_nonneg (by linarith)
            have hlK_nn : 0 ≤ Real.log K := Real.log_nonneg (Nat.one_le_cast.mpr hK)
            positivity)]
          exact Real.sqrt_le_sqrt hinner
        rw [abs_of_nonneg (hlam_nn a), mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hsqrt_le (hlam_nn a)
      exact hrate.trans_lt hgt
    have harm_bound (a : Fin K) : P.real (BadArm a) ≤ 2 * δ := by
      let X_a : ℕ → Ω → ℝ := fun k ω ↦ Y a (k + 1) ω - μ a
      have hX_meas : ∀ k, Measurable (X_a k) :=
        fun k ↦ (henv.measurable_reward a (k + 1)).sub_const _
      have hX_indep : iIndepFun X_a P := by
        have h1 : iIndepFun (fun k ↦ Y a (k + 1)) P :=
          (henv.indep_pulls a).precomp fun k₁ k₂ h ↦ Nat.succ.inj h
        exact h1.comp (fun _ x ↦ x - μ a) (fun _ ↦ measurable_id.sub_const _)
      have hX_subG : ∀ k, HasSubgaussianMGF (X_a k) (Real.toNNReal ((lam a) ^ 2)) P := fun k ↦ by
        have hid : IdentDistrib (X_a k) (fun ω ↦ Y a 1 ω - μ a) P P :=
          (henv.ident_pulls a (k + 1)).comp (measurable_id.sub_const _)
        refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
        · have hexp_m : Measurable (fun x : ℝ ↦ Real.exp (u * x)) :=
            Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)
          exact (hid.comp hexp_m).integrable_iff.mpr ((henv.subgaussian a).integrable_exp_mul u)
        · have hexp_m : Measurable (fun x : ℝ ↦ Real.exp (u * x)) :=
            Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)
          have hmgf_eq : mgf (X_a k) P u = mgf (fun ω ↦ Y a 1 ω - μ a) P u :=
            (hid.comp hexp_m).integral_eq
          rw [hmgf_eq]
          exact (henv.subgaussian a).mgf_le u
      exact lil_concentration hX_meas hX_indep hX_subG hδ₀ hδ₁
    calc P.real (goodEvent Y μ lam T)ᶜ
        ≤ P.real (⋃ a : Fin K, BadArm a) := measureReal_mono hsub_union
      _ ≤ ∑ a : Fin K, P.real (BadArm a) := measureReal_iUnion_fintype_le BadArm
      _ ≤ ∑ _a : Fin K, (2 * δ) := Finset.sum_le_sum fun a _ ↦ harm_bound a
      _ = (K : ℝ) * (2 * δ) := by simp
      _ = 6 / Real.log T := by
          dsimp only [δ]
          field_simp [hK_pos.ne', hlogT_pos.ne']
          ring

/-- Probability lower bound `\mathbb{P}(\mathcal{E}_T) \ge 1 - 6 / \log T` on the uniform
concentration event `\mathcal{E}_T` (Section 5.1). -/
theorem measureReal_goodEvent_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K T : ℕ} (hK : 1 ≤ K) (hT : 2 ≤ T)
    {μ σSq lam : Fin K → ℝ} {Y : Fin K → ℕ → Ω → ℝ}
    (hlam_nn : ∀ a, 0 ≤ lam a) (henv : IsSubgaussianBanditEnv P μ σSq lam Y) :
    1 - 6 / Real.log T ≤ P.real (goodEvent Y μ lam T) := by
  have hmeas : MeasurableSet (goodEvent Y μ lam T) := by
    rw [goodEvent_def]
    have hset : {ω | ∀ a : Fin K, ∀ t ∈ Finset.Icc 1 T,
        |(∑ m ∈ Finset.Icc 1 t, Y a m ω) / (t : ℝ) - μ a| ≤
          lam a * lilScale K T / Real.sqrt (t : ℝ)} =
        ⋂ a : Fin K, ⋂ t ∈ Finset.Icc 1 T,
          {ω | |(∑ m ∈ Finset.Icc 1 t, Y a m ω) / (t : ℝ) - μ a| ≤
            lam a * lilScale K T / Real.sqrt (t : ℝ)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_Icc]
    rw [hset]
    refine MeasurableSet.iInter fun a ↦ (Finset.Icc 1 T).measurableSet_biInter fun t _ ↦ ?_
    refine measurableSet_le ?_ measurable_const
    exact (((Finset.measurable_fun_sum (Finset.Icc 1 t) fun m _ ↦
      henv.measurable_reward a m).div_const _).sub_const _).norm
  have hcompl := measureReal_compl_goodEvent_le hK hT hlam_nn henv
  have hsum : P.real (goodEvent Y μ lam T) + P.real (goodEvent Y μ lam T)ᶜ = 1 := by
    rw [measureReal_def, measureReal_def, prob_compl_eq_one_sub hmeas,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    exact add_sub_cancel _ _
  linarith

end GoodEventProbability

end Papers.arxiv_2408_04595

end
