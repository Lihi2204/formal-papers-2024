module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heli Elorreaga, Juan Peña, Gonzalo Robledo,
   "Uniform $h$-dichotomies: noncritical uniformity and expansivity", arXiv:2411.05765,
   https://arxiv.org/abs/2411.05765v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05765.ExpansivityEquivalence

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fin.VecNotation

/-!
# Concrete Two-Dimensional Diagonal Examples (`Section 1.1`)

This module formalizes the two illustrative two-dimensional diagonal linear systems on
`J = (0, +∞)` given in Section `1.1` of Elorreaga, Peña, and Robledo (`arXiv:2411.05765v1`),
and instantiates `uniform_h_dichotomy_tfae` on them to verify joint non-vacuity of the main
equivalence theorems on concrete non-autonomous systems:

- `Papers.arxiv_2411_05765.exampleLogGrowthRate`,
  `Papers.arxiv_2411_05765.exampleLogCoeff`: the logarithmic growth rate `h(t) = ln(1 + t)` on
  `(0, +∞)` and the diagonal system `x' = diag(-(1 + t)⁻¹ ln(1 + t)⁻¹, (1 + t)⁻¹ ln(1 + t)⁻¹) x`.
- `Papers.arxiv_2411_05765.exampleLog_hasUniformHDichotomy`,
  `Papers.arxiv_2411_05765.exampleLog_hasUniformBoundedHGrowth`,
  `Papers.arxiv_2411_05765.exampleLog_expansive_and_noncritical`: verification that the
  logarithmic system has a uniform `h`-dichotomy on `(0, +∞)` with `K = 1`, `α = 1`,
  `P(s) = diag(1, 0)`, satisfies uniform bounded `h`-growth on `[e_*, +∞)`, and hence satisfies
  `h`-expansiveness and uniform `h`-noncriticality via `uniform_h_dichotomy_tfae`.
- `Papers.arxiv_2411_05765.examplePowerGrowthRate`,
  `Papers.arxiv_2411_05765.examplePowerCoeff`,
  `Papers.arxiv_2411_05765.examplePower_hasUniformHDichotomy`,
  `Papers.arxiv_2411_05765.examplePower_counterexample_universal_T1`: the linear growth rate
  `h(t) = t` on `(0, +∞)` and the diagonal system `x' = diag(-α / t, α / t) x` (`α > 0`),
  having a uniform `h`-dichotomy on `(0, +∞)` with `K = 1`, exponent `α`, and `P(s) = diag(1, 0)`,
  together with the `α = 1` counterexample to the literal universal-`T₁` quantifier order of
  Lemma `5.3`.

## Source correspondence

- Section 1.1 (`arXiv:2411.05765`, pp. 3–4, illustrative examples): `exampleLogGrowthRate`,
  `exampleLogCoeff`, `exampleLog_hasUniformHDichotomy`, `examplePowerGrowthRate`,
  `examplePowerCoeff`, `examplePower_hasUniformHDichotomy`.
- Section 5.1 (Lemma `5.3`, quantifier-order counterexample on Section `1.1` system):
  `examplePower_counterexample_universal_T1`.

## Formalization Notes

- `examplePower_counterexample_universal_T1` formalizes the counterexample showing that
  the literal universal-`T₁` quantifier order of Lemma `5.3` (`∃ K ≥ 1, α > 0, T₁ > e_*` outside
  `∀ x` unbounded) fails on `examplePowerCoeff 1` (`A(t) = diag(-1/t, 1/t)` with `h(t) = t`).
-/

public section

open ContinuousLinearMap Filter Real Set Topology

namespace Papers.arxiv_2411_05765

/-! ### Two-Dimensional Diagonal Operator Helpers -/

section Diag2Helpers

/-- Diagonal linear operator `diag(a, b)` on `Fin 2 → ℝ`. -/
@[expose, nolint defsWithUnderscore] noncomputable def diag2 (a b : ℝ) :
    (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ![a * v 0, b * v 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }

@[simp]
lemma diag2_apply_zero (a b : ℝ) (v : Fin 2 → ℝ) : diag2 a b v 0 = a * v 0 := rfl

@[simp]
lemma diag2_apply_one (a b : ℝ) (v : Fin 2 → ℝ) : diag2 a b v 1 = b * v 1 := rfl

lemma diag2_mul (a₁ b₁ a₂ b₂ : ℝ) :
    diag2 a₁ b₁ * diag2 a₂ b₂ = diag2 (a₁ * a₂) (b₁ * b₂) := by
  ext v i
  fin_cases i <;> simp [mul_apply_eq_comp, mul_assoc]

lemma diag2_sub (a₁ b₁ a₂ b₂ : ℝ) :
    diag2 a₁ b₁ - diag2 a₂ b₂ = diag2 (a₁ - a₂) (b₁ - b₂) := by
  ext v i
  fin_cases i <;> simp [sub_apply, sub_mul]

lemma one_sub_diag2_one_zero :
    (1 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) - diag2 1 0 = diag2 0 1 := by
  ext v i
  fin_cases i <;> simp [sub_apply, one_apply_eq_self]

lemma norm_diag2_le (a b : ℝ) : ‖diag2 a b‖ ≤ max |a| |b| := by
  refine opNorm_le_bound _ (le_max_of_le_left (abs_nonneg a)) fun v ↦ ?_
  refine (pi_norm_le_iff_of_nonneg
    (mul_nonneg (le_max_of_le_left (abs_nonneg a)) (norm_nonneg v))).mpr fun i ↦ ?_
  fin_cases i
  · change |a * v 0| ≤ max |a| |b| * ‖v‖
    rw [abs_mul]
    exact mul_le_mul (le_max_left |a| |b|) (norm_le_pi_norm v 0) (abs_nonneg _)
      (le_max_of_le_left (abs_nonneg a))
  · change |b * v 1| ≤ max |a| |b| * ‖v‖
    rw [abs_mul]
    exact mul_le_mul (le_max_right |a| |b|) (norm_le_pi_norm v 1) (abs_nonneg _)
      (le_max_of_le_left (abs_nonneg a))

lemma continuousOn_diag2 {S : Set ℝ} {f g : ℝ → ℝ} (hf : ContinuousOn f S)
    (hg : ContinuousOn g S) : ContinuousOn (fun t ↦ diag2 (f t) (g t)) S := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousOn_iff.mp hf t ht ε hε
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousOn_iff.mp hg t ht ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hdist ↦ ?_⟩
  rw [dist_eq_norm, diag2_sub]
  have h1' : |f s - f t| < ε := by
    simpa [Real.dist_eq] using h1 s hs (lt_of_lt_of_le hdist (min_le_left _ _))
  have h2' : |g s - g t| < ε := by
    simpa [Real.dist_eq] using h2 s hs (lt_of_lt_of_le hdist (min_le_right _ _))
  exact (norm_diag2_le _ _).trans_lt (max_lt h1' h2')

lemma transitionMatrix_diag2_eq {J : Set ℝ} (hJ : IsTimeDomain J)
    {a b φ ψ : ℝ → ℝ} (ha : ContinuousOn a J) (hb : ContinuousOn b J)
    {s : ℝ} (hs : s ∈ J) (hφ_s : φ s = 1) (hψ_s : ψ s = 1)
    (hφ_deriv : ∀ t ∈ J, HasDerivAt φ (a t * φ t) t)
    (hψ_deriv : ∀ t ∈ J, HasDerivAt ψ (b t * ψ t) t)
    {t : ℝ} (ht : t ∈ J) :
    transitionMatrix J (fun r ↦ diag2 (a r) (b r)) t s = diag2 (φ t) (ψ t) := by
  have hA : ContinuousOn (fun r ↦ diag2 (a r) (b r)) J := continuousOn_diag2 ha hb
  ext v i
  let x : ℝ → (Fin 2 → ℝ) := fun r ↦ diag2 (φ r) (ψ r) v
  have hx : IsLinearSolution (fun r ↦ diag2 (a r) (b r)) J x := by
    intro r hr
    have hfd : HasFDerivAt x
        (ContinuousLinearMap.pi fun j : Fin 2 ↦
          if j = 0 then toSpanSingleton ℝ (a r * φ r * v 0)
          else toSpanSingleton ℝ (b r * ψ r * v 1)) r := by
      refine hasFDerivAt_pi.mpr fun j ↦ ?_
      fin_cases j
      · simpa using ((hφ_deriv r hr).mul_const (v 0)).hasFDerivAt
      · simpa using ((hψ_deriv r hr).mul_const (v 1)).hasFDerivAt
    refine hfd.hasDerivAt.congr_deriv ?_
    ext j
    fin_cases j <;> simp [x, mul_assoc]
  have heq := eq_transitionMatrix_apply_of_isLinearSolution hJ hA hx hs ht
  have hxs : x s = v := by
    ext j
    fin_cases j <;> simp [x, hφ_s, hψ_s]
  rw [hxs] at heq
  exact (congrFun heq i).symm

end Diag2Helpers

/-! ### Example 1 (`Section 1.1`): Logarithmic Growth Rate `h(t) = ln(1 + t)` -/

section ExampleLog

/-- Logarithmic growth rate `h(t) = ln(1 + t)` on `J = (0, +∞)` (`Section 1.1`). -/
@[nolint defsWithUnderscore]
noncomputable def exampleLogGrowthRate : GrowthRate (Set.Ioi (0 : ℝ)) where
  toHomeomorph :=
    { toFun := fun t ↦ ⟨Real.log (1 + t), Real.log_pos (lt_add_of_pos_right 1 t.2)⟩
      invFun := fun r ↦ ⟨Real.exp r - 1, sub_pos.mpr (Real.one_lt_exp_iff.mpr r.2)⟩
      left_inv := fun t ↦ by
        ext
        simp [Real.exp_log (add_pos zero_lt_one t.2)]
      right_inv := fun r ↦ by
        ext
        simp [add_sub_cancel, Real.log_exp]
      continuous_toFun := by
        refine Continuous.subtype_mk (Real.continuousOn_log.comp_continuous
          (continuous_const.add continuous_subtype_val) ?_) _
        intro t
        exact (add_pos zero_lt_one t.2).ne'
      continuous_invFun := Continuous.subtype_mk
        ((Real.continuous_exp.comp continuous_subtype_val).sub continuous_const) _ }
  strictMono' s t hst := by
    change Real.log (1 + (s : ℝ)) < Real.log (1 + (t : ℝ))
    exact Real.log_lt_log (add_pos zero_lt_one s.2)
      (add_lt_add_right (show (s : ℝ) < (t : ℝ) from hst) 1)

/-- Coefficient matrix `A(t) = diag(-((1 + t) ln(1 + t))⁻¹, ((1 + t) ln(1 + t))⁻¹)` on
`J = (0, +∞)` (`Section 1.1`). -/
@[nolint defsWithUnderscore]
noncomputable def exampleLogCoeff (t : ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  diag2 (-((1 + t) * Real.log (1 + t))⁻¹) (((1 + t) * Real.log (1 + t))⁻¹)

lemma continuousOn_exampleLogCoeff : ContinuousOn exampleLogCoeff (Set.Ioi (0 : ℝ)) := by
  have h1 : ContinuousOn (fun t : ℝ ↦ 1 + t) (Set.Ioi (0 : ℝ)) :=
    continuousOn_const.add continuousOn_id
  have hlog : ContinuousOn (fun t : ℝ ↦ Real.log (1 + t)) (Set.Ioi (0 : ℝ)) :=
    Real.continuousOn_log.comp h1 fun _ ht ↦ (add_pos zero_lt_one ht).ne'
  have hprod : ContinuousOn (fun t : ℝ ↦ ((1 + t) * Real.log (1 + t))⁻¹) (Set.Ioi (0 : ℝ)) := by
    refine (h1.mul hlog).inv₀ fun _ ht ↦ ?_
    exact mul_ne_zero (add_pos zero_lt_one ht).ne'
      (Real.log_pos (lt_add_of_pos_right 1 ht)).ne'
  exact continuousOn_diag2 hprod.neg hprod

lemma transitionMatrix_exampleLogCoeff {s t : ℝ} (hs : s ∈ Set.Ioi (0 : ℝ))
    (ht : t ∈ Set.Ioi (0 : ℝ)) :
    transitionMatrix (Set.Ioi (0 : ℝ)) exampleLogCoeff t s =
      diag2 (Real.log (1 + s) / Real.log (1 + t)) (Real.log (1 + t) / Real.log (1 + s)) := by
  have hlogs_pos : 0 < Real.log (1 + s) := Real.log_pos (lt_add_of_pos_right 1 hs)
  have hlogs_ne : Real.log (1 + s) ≠ 0 := hlogs_pos.ne'
  have ha : ContinuousOn (fun r : ℝ ↦ -((1 + r) * Real.log (1 + r))⁻¹) (Set.Ioi (0 : ℝ)) := by
    have h1 : ContinuousOn (fun r : ℝ ↦ 1 + r) (Set.Ioi (0 : ℝ)) :=
      continuousOn_const.add continuousOn_id
    have hlog : ContinuousOn (fun r : ℝ ↦ Real.log (1 + r)) (Set.Ioi (0 : ℝ)) :=
      Real.continuousOn_log.comp h1 fun _ hr ↦ (add_pos zero_lt_one hr).ne'
    refine ((h1.mul hlog).inv₀ fun _ hr ↦ ?_).neg
    exact mul_ne_zero (add_pos zero_lt_one hr).ne'
      (Real.log_pos (lt_add_of_pos_right 1 hr)).ne'
  have hb : ContinuousOn (fun r : ℝ ↦ ((1 + r) * Real.log (1 + r))⁻¹) (Set.Ioi (0 : ℝ)) :=
    by simpa using ha.neg
  refine transitionMatrix_diag2_eq
    (φ := fun u ↦ Real.log (1 + s) / Real.log (1 + u))
    (ψ := fun u ↦ Real.log (1 + u) / Real.log (1 + s))
    (IsTimeDomain.ioi 0) ha hb hs (div_self hlogs_ne) (div_self hlogs_ne) ?_ ?_ ht
  · intro r hr
    have h1_ne : 1 + r ≠ 0 := (add_pos zero_lt_one hr).ne'
    have hlogr_ne : Real.log (1 + r) ≠ 0 := (Real.log_pos (lt_add_of_pos_right 1 hr)).ne'
    have hd1 : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 r := by
      simpa using (hasDerivAt_id r).const_add (1 : ℝ)
    have hdlog : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) ((1 + r)⁻¹) r := by
      simpa only [Function.comp_def, mul_one] using (Real.hasDerivAt_log h1_ne).comp r hd1
    have hdinv : HasDerivAt (fun u : ℝ ↦ (Real.log (1 + u))⁻¹)
        (-((1 + r)⁻¹) / (Real.log (1 + r)) ^ 2) r := hdlog.inv hlogr_ne
    have hdquot : HasDerivAt (fun u : ℝ ↦ Real.log (1 + s) / Real.log (1 + u))
        (Real.log (1 + s) * (-((1 + r)⁻¹) / (Real.log (1 + r)) ^ 2)) r := by
      simpa [div_eq_mul_inv] using hdinv.const_mul (Real.log (1 + s))
    refine hdquot.congr_deriv ?_
    field_simp [h1_ne, hlogr_ne]
  · intro r hr
    have h1_ne : 1 + r ≠ 0 := (add_pos zero_lt_one hr).ne'
    have hlogr_ne : Real.log (1 + r) ≠ 0 := (Real.log_pos (lt_add_of_pos_right 1 hr)).ne'
    have hd1 : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 r := by
      simpa using (hasDerivAt_id r).const_add (1 : ℝ)
    have hdlog : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) ((1 + r)⁻¹) r := by
      simpa only [Function.comp_def, mul_one] using (Real.hasDerivAt_log h1_ne).comp r hd1
    have hdquot : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u) / Real.log (1 + s))
        ((1 + r)⁻¹ / Real.log (1 + s)) r := hdlog.div_const (Real.log (1 + s))
    refine hdquot.congr_deriv ?_
    field_simp [h1_ne, hlogr_ne, hlogs_ne]

/-- Section `1.1` Example 1: the system `x' = diag(-((1 + t) ln(1 + t))⁻¹, ((1 + t) ln(1 + t))⁻¹) x`
has a uniform `h`-dichotomy on `(0, +∞)` for `h(t) = ln(1 + t)` with constants `K = 1`, `α = 1`,
and projector `P(s) = diag(1, 0)`. -/
theorem exampleLog_hasUniformHDichotomy :
    HasUniformHDichotomy (Set.Ioi (0 : ℝ)) exampleLogGrowthRate exampleLogCoeff
      (Set.Ioi (0 : ℝ)) := by
  let P : ℝ → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := fun _ ↦ diag2 1 0
  refine ⟨P, 1, 1, le_rfl, zero_lt_one, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro _ _
    simp [P, diag2_mul]
  · intro t ht s hs
    rw [transitionMatrix_exampleLogCoeff hs ht]
    simp [P, diag2_mul, mul_comm]
  · intro s t hs ht hst
    rw [transitionMatrix_exampleLogCoeff hs ht]
    simp only [P, diag2_mul, mul_one, mul_zero]
    have hlogs_pos : 0 < Real.log (1 + s) := Real.log_pos (lt_add_of_pos_right 1 hs)
    have hlogt_pos : 0 < Real.log (1 + t) := Real.log_pos (lt_add_of_pos_right 1 ht)
    have hmono : Real.log (1 + s) ≤ Real.log (1 + t) :=
      Real.log_le_log (add_pos zero_lt_one hs)
        (add_le_add_right (show (s : ℝ) ≤ (t : ℝ) from hst) 1)
    have hratio_nonneg : 0 ≤ Real.log (1 + s) / Real.log (1 + t) :=
      div_nonneg hlogs_pos.le hlogt_pos.le
    calc ‖diag2 (Real.log (1 + s) / Real.log (1 + t)) 0‖
        ≤ max |Real.log (1 + s) / Real.log (1 + t)| |(0 : ℝ)| := norm_diag2_le _ _
      _ = Real.log (1 + s) / Real.log (1 + t) := by
            rw [abs_zero, abs_of_nonneg hratio_nonneg, max_eq_left hratio_nonneg]
      _ = 1 * (exampleLogGrowthRate.val t / exampleLogGrowthRate.val s) ^ (-1 : ℝ) := by
            change Real.log (1 + (s : ℝ)) / Real.log (1 + (t : ℝ)) =
              1 * (Real.log (1 + (t : ℝ)) / Real.log (1 + (s : ℝ))) ^ (-1 : ℝ)
            rw [one_mul, Real.rpow_neg_one, inv_div]
  · intro s t hs ht hts
    rw [transitionMatrix_exampleLogCoeff hs ht, one_sub_diag2_one_zero]
    simp only [diag2_mul, mul_zero, mul_one]
    have hlogs_pos : 0 < Real.log (1 + s) := Real.log_pos (lt_add_of_pos_right 1 hs)
    have hlogt_pos : 0 < Real.log (1 + t) := Real.log_pos (lt_add_of_pos_right 1 ht)
    have hmono : Real.log (1 + t) ≤ Real.log (1 + s) :=
      Real.log_le_log (add_pos zero_lt_one ht)
        (add_le_add_right (show (t : ℝ) ≤ (s : ℝ) from hts) 1)
    have hratio_nonneg : 0 ≤ Real.log (1 + t) / Real.log (1 + s) :=
      div_nonneg hlogt_pos.le hlogs_pos.le
    calc ‖diag2 0 (Real.log (1 + t) / Real.log (1 + s))‖
        ≤ max |(0 : ℝ)| |Real.log (1 + t) / Real.log (1 + s)| := norm_diag2_le _ _
      _ = Real.log (1 + t) / Real.log (1 + s) := by
            rw [abs_zero, abs_of_nonneg hratio_nonneg, max_eq_right hratio_nonneg]
      _ = 1 * (exampleLogGrowthRate.val s / exampleLogGrowthRate.val t) ^ (-1 : ℝ) := by
            change Real.log (1 + (t : ℝ)) / Real.log (1 + (s : ℝ)) =
              1 * (Real.log (1 + (s : ℝ)) / Real.log (1 + (t : ℝ))) ^ (-1 : ℝ)
            rw [one_mul, Real.rpow_neg_one, inv_div]

/-- The logarithmic diagonal system of Section `1.1` satisfies uniform bounded `h`-growth on
`[e_*, +∞)` with `K₀ = 1` and `β = 1`. -/
theorem exampleLog_hasUniformBoundedHGrowth :
    HasUniformBoundedHGrowth (Set.Ioi (0 : ℝ)) exampleLogGrowthRate exampleLogCoeff
      (Set.Ici (exampleLogGrowthRate.one : ℝ)) := by
  rw [hasUniformBoundedHGrowth_iff (IsTimeDomain.ioi 0) exampleLogGrowthRate
    continuousOn_exampleLogCoeff ordConnected_Ici]
  refine ⟨1, 1, le_rfl, zero_le_one, fun s t _ _ hst ↦ ?_⟩
  rw [transitionMatrix_exampleLogCoeff s.2 t.2]
  have hlogs_pos : 0 < Real.log (1 + s) := Real.log_pos (lt_add_of_pos_right 1 s.2)
  have hlogt_pos : 0 < Real.log (1 + t) := Real.log_pos (lt_add_of_pos_right 1 t.2)
  have hmono : Real.log (1 + s) ≤ Real.log (1 + t) :=
    Real.log_le_log (add_pos zero_lt_one s.2)
      (add_le_add_right (show (s : ℝ) ≤ (t : ℝ) from hst) 1)
  have h1 : Real.log (1 + s) / Real.log (1 + t) ≤ 1 := (div_le_one hlogt_pos).mpr hmono
  have h2 : 1 ≤ Real.log (1 + t) / Real.log (1 + s) := (one_le_div hlogs_pos).mpr hmono
  have hpos1 : 0 ≤ Real.log (1 + s) / Real.log (1 + t) := div_nonneg hlogs_pos.le hlogt_pos.le
  have hpos2 : 0 ≤ Real.log (1 + t) / Real.log (1 + s) := div_nonneg hlogt_pos.le hlogs_pos.le
  calc ‖diag2 (Real.log (1 + s) / Real.log (1 + t)) (Real.log (1 + t) / Real.log (1 + s))‖
      ≤ max |Real.log (1 + s) / Real.log (1 + t)| |Real.log (1 + t) / Real.log (1 + s)| :=
          norm_diag2_le _ _
    _ = Real.log (1 + t) / Real.log (1 + s) := by
          rw [abs_of_nonneg hpos1, abs_of_nonneg hpos2, max_eq_right (h1.trans h2)]
    _ = 1 * (exampleLogGrowthRate.val t / exampleLogGrowthRate.val s) ^ (1 : ℝ) := by
          change Real.log (1 + (t : ℝ)) / Real.log (1 + (s : ℝ)) =
            1 * (Real.log (1 + (t : ℝ)) / Real.log (1 + (s : ℝ))) ^ (1 : ℝ)
          rw [one_mul, Real.rpow_one]

/-- Joint non-vacuity corollary: the logarithmic diagonal system satisfies all three equivalent
properties of Theorem `5.2` on `[e_*, +∞)` (`HasUniformHDichotomy`, `IsHExpansive`, and
`IsUniformlyHNoncritical`). -/
theorem exampleLog_expansive_and_noncritical :
    IsHExpansive (Set.Ioi (0 : ℝ)) exampleLogGrowthRate exampleLogCoeff
      (Set.Ici (exampleLogGrowthRate.one : ℝ)) ∧
    IsUniformlyHNoncritical (Set.Ioi (0 : ℝ)) exampleLogGrowthRate exampleLogCoeff := by
  have hdich_Ici : HasUniformHDichotomy (Set.Ioi (0 : ℝ)) exampleLogGrowthRate exampleLogCoeff
      (Set.Ici (exampleLogGrowthRate.one : ℝ)) := by
    rcases exampleLog_hasUniformHDichotomy with ⟨P, K, α, hK, hα, hP, h1, h2⟩
    have hsub : Set.Ici (exampleLogGrowthRate.one : ℝ) ⊆ Set.Ioi (0 : ℝ) :=
      Set.Ici_subset_Ioi.mpr exampleLogGrowthRate.one.2
    exact ⟨P, K, α, hK, hα,
      ⟨fun t ht ↦ hP.idempotent t (hsub ht),
       fun t ht s hs ↦ hP.invariant t (hsub ht) s (hsub hs)⟩,
      fun s t _ _ hst ↦ h1 s t s.2 t.2 hst,
      fun s t _ _ hts ↦ h2 s t s.2 t.2 hts⟩
  have htfae := uniform_h_dichotomy_tfae (IsTimeDomain.ioi 0) exampleLogGrowthRate
    continuousOn_exampleLogCoeff exampleLog_hasUniformBoundedHGrowth
  exact ⟨(htfae.out 1 2).mp hdich_Ici, (htfae.out 1 3).mp hdich_Ici⟩

end ExampleLog

/-! ### Example 2 (`Section 1.1`): Linear Growth Rate `h(t) = t` -/

section ExamplePower

/-- Identity growth rate `h(t) = t` on `J = (0, +∞)` (`Section 1.1`). -/
@[nolint defsWithUnderscore]
def examplePowerGrowthRate : GrowthRate (Set.Ioi (0 : ℝ)) where
  toHomeomorph := Homeomorph.refl (Set.Ioi (0 : ℝ))
  strictMono' _ _ hst := hst

/-- Coefficient matrix `A(t) = diag(-α / t, α / t)` on `J = (0, +∞)` (`Section 1.1`). -/
@[nolint defsWithUnderscore]
noncomputable def examplePowerCoeff (α : ℝ) (t : ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  diag2 (-α / t) (α / t)

lemma continuousOn_examplePowerCoeff (α : ℝ) :
    ContinuousOn (examplePowerCoeff α) (Set.Ioi (0 : ℝ)) := by
  have h1 : ContinuousOn (fun t : ℝ ↦ α / t) (Set.Ioi (0 : ℝ)) :=
    continuousOn_const.div continuousOn_id fun _ ht ↦ (show (0 : ℝ) < _ from ht).ne'
  have h2 : ContinuousOn (fun t : ℝ ↦ -α / t) (Set.Ioi (0 : ℝ)) :=
    continuousOn_const.div continuousOn_id fun _ ht ↦ (show (0 : ℝ) < _ from ht).ne'
  exact continuousOn_diag2 h2 h1

lemma transitionMatrix_examplePowerCoeff (α : ℝ) {s t : ℝ} (hs : s ∈ Set.Ioi (0 : ℝ))
    (ht : t ∈ Set.Ioi (0 : ℝ)) :
    transitionMatrix (Set.Ioi (0 : ℝ)) (examplePowerCoeff α) t s =
      diag2 ((t / s) ^ (-α)) ((t / s) ^ α) := by
  have hs0 : (0 : ℝ) < s := hs
  have ha : ContinuousOn (fun r : ℝ ↦ -α / r) (Set.Ioi (0 : ℝ)) :=
    continuousOn_const.div continuousOn_id fun _ hr ↦ (show (0 : ℝ) < _ from hr).ne'
  have hb : ContinuousOn (fun r : ℝ ↦ α / r) (Set.Ioi (0 : ℝ)) :=
    continuousOn_const.div continuousOn_id fun _ hr ↦ (show (0 : ℝ) < _ from hr).ne'
  refine transitionMatrix_diag2_eq
    (φ := fun u ↦ (u / s) ^ (-α)) (ψ := fun u ↦ (u / s) ^ α)
    (IsTimeDomain.ioi 0) ha hb hs
    (by simp [div_self hs0.ne']) (by simp [div_self hs0.ne']) ?_ ?_ ht
  · intro r hr
    have hr0 : (0 : ℝ) < r := hr
    have hdquot : HasDerivAt (fun u : ℝ ↦ u / s) (1 / s) r := (hasDerivAt_id r).div_const s
    have hdpow := hdquot.rpow_const (p := -α) (Or.inl (div_pos hr0 hs0).ne')
    refine hdpow.congr_deriv ?_
    have hsub : (r / s) ^ (-α - 1) = (r / s) ^ (-α) * (r / s) ^ (-1 : ℝ) := by
      rw [← Real.rpow_add (div_pos hr0 hs0)]
      ring_nf
    rw [hsub, Real.rpow_neg_one, inv_div]
    field_simp [hr0.ne', hs0.ne']
  · intro r hr
    have hr0 : (0 : ℝ) < r := hr
    have hdquot : HasDerivAt (fun u : ℝ ↦ u / s) (1 / s) r := (hasDerivAt_id r).div_const s
    have hdpow := hdquot.rpow_const (p := α) (Or.inl (div_pos hr0 hs0).ne')
    refine hdpow.congr_deriv ?_
    have hsub : (r / s) ^ (α - 1) = (r / s) ^ α * (r / s) ^ (-1 : ℝ) := by
      rw [← Real.rpow_add (div_pos hr0 hs0)]
      ring_nf
    rw [hsub, Real.rpow_neg_one, inv_div]
    field_simp [hr0.ne', hs0.ne']

/-- Section `1.1` Example 2: for any `α > 0`, the system `x' = diag(-α / t, α / t) x` has a
uniform `h`-dichotomy on `(0, +∞)` for `h(t) = t` with constants `K = 1`, exponent `α`, and
projector `P(s) = diag(1, 0)`. -/
theorem examplePower_hasUniformHDichotomy {α : ℝ} (hα : 0 < α) :
    HasUniformHDichotomy (Set.Ioi (0 : ℝ)) examplePowerGrowthRate (examplePowerCoeff α)
      (Set.Ioi (0 : ℝ)) := by
  let P : ℝ → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := fun _ ↦ diag2 1 0
  refine ⟨P, 1, α, le_rfl, hα, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro _ _
    dsimp only [P]
    rw [diag2_mul, mul_one, mul_zero]
  · intro t ht s hs
    rw [transitionMatrix_examplePowerCoeff α hs ht]
    dsimp only [P]
    rw [diag2_mul, diag2_mul, mul_one, one_mul, mul_zero, zero_mul]
  · intro s t hs ht _
    rw [transitionMatrix_examplePowerCoeff α hs ht]
    dsimp only [P]
    rw [diag2_mul, mul_one, mul_zero]
    have hs0 : (0 : ℝ) < s := hs
    have ht0 : (0 : ℝ) < t := ht
    have hrpow_nn : 0 ≤ ((t : ℝ) / (s : ℝ)) ^ (-α) :=
      Real.rpow_nonneg (div_nonneg ht0.le hs0.le) _
    calc ‖diag2 (((t : ℝ) / (s : ℝ)) ^ (-α)) 0‖
        ≤ max |((t : ℝ) / (s : ℝ)) ^ (-α)| |(0 : ℝ)| := norm_diag2_le _ _
      _ = 1 * (examplePowerGrowthRate.val t / examplePowerGrowthRate.val s) ^ (-α) := by
            rw [abs_zero, abs_of_nonneg hrpow_nn, max_eq_left hrpow_nn, one_mul]
            rfl
  · intro s t hs ht _
    rw [transitionMatrix_examplePowerCoeff α hs ht, one_sub_diag2_one_zero,
      diag2_mul, mul_zero, mul_one]
    have hs0 : (0 : ℝ) < s := hs
    have ht0 : (0 : ℝ) < t := ht
    have hrpow_nn : 0 ≤ ((t : ℝ) / (s : ℝ)) ^ α := Real.rpow_nonneg (div_nonneg ht0.le hs0.le) _
    have hinv : ((t : ℝ) / (s : ℝ)) ^ α = ((s : ℝ) / (t : ℝ)) ^ (-α) := by
      rw [Real.rpow_neg (div_nonneg hs0.le ht0.le), ← Real.inv_rpow (div_nonneg hs0.le ht0.le),
        inv_div]
    calc ‖diag2 0 (((t : ℝ) / (s : ℝ)) ^ α)‖
        ≤ max |(0 : ℝ)| |((t : ℝ) / (s : ℝ)) ^ α| := norm_diag2_le _ _
      _ = 1 * (examplePowerGrowthRate.val s / examplePowerGrowthRate.val t) ^ (-α) := by
            rw [abs_zero, abs_of_nonneg hrpow_nn, max_eq_right hrpow_nn, hinv, one_mul]
            rfl

/-- Counterexample to the literal universal-`T₁` quantifier order of Lemma `5.3`: on
`J = (0, +∞)` with `h(t) = t` (`examplePowerGrowthRate`) and `A(t) = diag(-1/t, 1/t)`
(`examplePowerCoeff 1`), the hypotheses `(5.9a)`–`(5.9b)` hold with `T = 2 > 1 = e_*`,
`C_T = 2 > 1`, and `θ = 1 / 2`, yet there do not exist `K ≥ 1`, `α > 0`, and a single
solution-independent `T₁ > e_*` satisfying `(5.13)` for every unbounded solution `x` on
`[e_*, +∞)`. -/
theorem examplePower_counterexample_universal_T1 :
    let J : Set ℝ := Set.Ioi (0 : ℝ)
    let h : GrowthRate J := examplePowerGrowthRate
    let A : ℝ → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := examplePowerCoeff 1
    let T : J := ⟨2, show (0 : ℝ) < 2 by norm_num⟩
    (h.one < T) ∧
    (∀ x : ℝ → (Fin 2 → ℝ), IsLinearSolution A J x →
      ∀ s t : J, h.one ≤ s → s ≤ t → t ≤ h.mul s T → ‖x t‖ ≤ 2 * ‖x s‖) ∧
    (∀ x : ℝ → (Fin 2 → ℝ), IsLinearSolution A J x →
      ∀ t : J, T ≤ t →
        ‖x t‖ ≤ (1 / 2 : ℝ) * sSup { r : ℝ | ∃ u : J, h.dist u t ≤ T ∧ r = ‖x u‖ }) ∧
    ¬ ∃ (K α : ℝ) (T₁ : J), 1 ≤ K ∧ 0 < α ∧ h.one < T₁ ∧
      ∀ x : ℝ → (Fin 2 → ℝ), IsLinearSolution A J x →
        (¬ ∃ M : ℝ, ∀ u : J, h.one ≤ u → ‖x u‖ ≤ M) →
        ∀ t s : J, T₁ ≤ t → t ≤ s →
          ‖x t‖ ≤ K * (h.val s / h.val t) ^ (-α) * ‖x s‖ := by
  intro J h A T
  have hJ : IsTimeDomain J := IsTimeDomain.ioi 0
  have hA : ContinuousOn A J := continuousOn_examplePowerCoeff 1
  have hT_gt : h.one < T := by
    change (1 : ℝ) < (2 : ℝ)
    norm_num
  have hsol_form : ∀ x : ℝ → (Fin 2 → ℝ), IsLinearSolution A J x →
      ∀ s t : J, x t = diag2 ((s : ℝ) / (t : ℝ)) ((t : ℝ) / (s : ℝ)) (x s) := by
    intro x hx s t
    have heq := eq_transitionMatrix_apply_of_isLinearSolution hJ hA hx s.2 t.2
    rw [transitionMatrix_examplePowerCoeff 1 s.2 t.2] at heq
    have h1 : ((t : ℝ) / (s : ℝ)) ^ (-1 : ℝ) = (s : ℝ) / (t : ℝ) := by
      rw [Real.rpow_neg_one, inv_div]
    have h2 : ((t : ℝ) / (s : ℝ)) ^ (1 : ℝ) = (t : ℝ) / (s : ℝ) := Real.rpow_one _
    rwa [h1, h2] at heq
  refine ⟨hT_gt, ?_, ?_, ?_⟩
  · intro x hx s t _ hst htsT
    rw [hsol_form x hx s t]
    have hs0 : (0 : ℝ) < s := s.2
    have ht0 : (0 : ℝ) < t := t.2
    have hst' : (s : ℝ) ≤ (t : ℝ) := hst
    have htsT' : (t : ℝ) ≤ (s : ℝ) * 2 := by
      have hval := h.val_le_iff.mpr htsT
      rw [h.val_mul] at hval
      exact hval
    have h1 : |(s : ℝ) / (t : ℝ)| ≤ 2 := by
      rw [abs_of_pos (div_pos hs0 ht0), div_le_iff₀ ht0]
      linarith
    have h2 : |(t : ℝ) / (s : ℝ)| ≤ 2 := by
      rw [abs_of_pos (div_pos ht0 hs0), div_le_iff₀ hs0]
      linarith
    have hnorm : ‖diag2 ((s : ℝ) / (t : ℝ)) ((t : ℝ) / (s : ℝ))‖ ≤ 2 :=
      (norm_diag2_le _ _).trans (max_le h1 h2)
    calc ‖diag2 ((s : ℝ) / (t : ℝ)) ((t : ℝ) / (s : ℝ)) (x s)‖
        ≤ ‖diag2 ((s : ℝ) / (t : ℝ)) ((t : ℝ) / (s : ℝ))‖ * ‖x s‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ ≤ 2 * ‖x s‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
  · intro x hx t ht
    have ht0 : (0 : ℝ) < t := t.2
    have ht_ge2 : (2 : ℝ) ≤ (t : ℝ) := ht
    have hbdd : BddAbove { r : ℝ | ∃ u : J, h.dist u t ≤ T ∧ r = ‖x u‖ } := by
      refine ⟨2 * ‖x t‖, ?_⟩
      rintro r ⟨u, hdist, rfl⟩
      have hu0 : (0 : ℝ) < u := u.2
      obtain ⟨hlo, hhi⟩ := h.dist_le_iff_between.mp hdist
      have hlo' : (t : ℝ) / 2 ≤ (u : ℝ) := by
        have hval := h.val_le_iff.mpr hlo
        rw [h.val_mul, h.val_inv] at hval
        change (t : ℝ) * (2 : ℝ)⁻¹ ≤ (u : ℝ) at hval
        linarith
      have hhi' : (u : ℝ) ≤ (t : ℝ) * 2 := by
        have hval := h.val_le_iff.mpr hhi
        rw [h.val_mul] at hval
        exact hval
      have h1 : |(t : ℝ) / (u : ℝ)| ≤ 2 := by
        rw [abs_of_pos (div_pos ht0 hu0), div_le_iff₀ hu0]
        linarith
      have h2 : |(u : ℝ) / (t : ℝ)| ≤ 2 := by
        rw [abs_of_pos (div_pos hu0 ht0), div_le_iff₀ ht0]
        linarith
      rw [hsol_form x hx t u]
      calc ‖diag2 ((t : ℝ) / (u : ℝ)) ((u : ℝ) / (t : ℝ)) (x t)‖
          ≤ ‖diag2 ((t : ℝ) / (u : ℝ)) ((u : ℝ) / (t : ℝ))‖ * ‖x t‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ ≤ 2 * ‖x t‖ :=
              mul_le_mul_of_nonneg_right ((norm_diag2_le _ _).trans (max_le h1 h2))
                (norm_nonneg _)
    let u₀ : J := ⟨(t : ℝ) / 2, show (0 : ℝ) < (t : ℝ) / 2 from half_pos ht0⟩
    let u₁ : J := ⟨2 * (t : ℝ), show (0 : ℝ) < 2 * (t : ℝ) from mul_pos zero_lt_two ht0⟩
    have hu₀_dist : h.dist u₀ t ≤ T := by
      refine h.dist_le_iff_between.mpr ⟨?_, ?_⟩
      · rw [← h.val_le_iff, h.val_mul, h.val_inv]
        change (t : ℝ) * (2 : ℝ)⁻¹ ≤ (t : ℝ) / 2
        linarith
      · rw [← h.val_le_iff, h.val_mul]
        change (t : ℝ) / 2 ≤ (t : ℝ) * 2
        linarith
    have hu₁_dist : h.dist u₁ t ≤ T := by
      refine h.dist_le_iff_between.mpr ⟨?_, ?_⟩
      · rw [← h.val_le_iff, h.val_mul, h.val_inv]
        change (t : ℝ) * (2 : ℝ)⁻¹ ≤ 2 * (t : ℝ)
        linarith
      · rw [← h.val_le_iff, h.val_mul]
        change 2 * (t : ℝ) ≤ (t : ℝ) * 2
        linarith
    have hcoord0 : 2 * |(x t) 0| ≤ sSup { r : ℝ | ∃ u : J, h.dist u t ≤ T ∧ r = ‖x u‖ } := by
      have hle : ‖x u₀‖ ≤ sSup { r : ℝ | ∃ u : J, h.dist u t ≤ T ∧ r = ‖x u‖ } :=
        le_csSup hbdd ⟨u₀, hu₀_dist, rfl⟩
      have hx0 : |(x u₀) 0| = 2 * |(x t) 0| := by
        rw [hsol_form x hx t u₀]
        have hratio : (t : ℝ) / (u₀ : ℝ) = 2 := by
          change (t : ℝ) / ((t : ℝ) / 2) = 2
          field_simp [ht0.ne']
        simp [hratio, abs_mul]
      calc 2 * |(x t) 0| = |(x u₀) 0| := hx0.symm
        _ ≤ ‖x u₀‖ := norm_le_pi_norm (x u₀) 0
        _ ≤ sSup { r : ℝ | ∃ u : J, h.dist u t ≤ T ∧ r = ‖x u‖ } := hle
    have hcoord1 : 2 * |(x t) 1| ≤ sSup { r : ℝ | ∃ u : J, h.dist u t ≤ T ∧ r = ‖x u‖ } := by
      have hle : ‖x u₁‖ ≤ sSup { r : ℝ | ∃ u : J, h.dist u t ≤ T ∧ r = ‖x u‖ } :=
        le_csSup hbdd ⟨u₁, hu₁_dist, rfl⟩
      have hx1 : |(x u₁) 1| = 2 * |(x t) 1| := by
        rw [hsol_form x hx t u₁]
        have hratio : (u₁ : ℝ) / (t : ℝ) = 2 := by
          change (2 * (t : ℝ)) / (t : ℝ) = 2
          field_simp [ht0.ne']
        simp [hratio, abs_mul]
      calc 2 * |(x t) 1| = |(x u₁) 1| := hx1.symm
        _ ≤ ‖x u₁‖ := norm_le_pi_norm (x u₁) 1
        _ ≤ sSup { r : ℝ | ∃ u : J, h.dist u t ≤ T ∧ r = ‖x u‖ } := hle
    have hsSup_nonneg : 0 ≤ sSup { r : ℝ | ∃ u : J, h.dist u t ≤ T ∧ r = ‖x u‖ } :=
      le_trans (mul_nonneg (by norm_num) (abs_nonneg _)) hcoord0
    have h2norm : 2 * ‖x t‖ ≤ sSup { r : ℝ | ∃ u : J, h.dist u t ≤ T ∧ r = ‖x u‖ } := by
      have hsmul : ‖(2 : ℝ) • x t‖ = 2 * ‖x t‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      rw [← hsmul]
      refine (pi_norm_le_iff_of_nonneg hsSup_nonneg).mpr fun i ↦ ?_
      fin_cases i
      · simpa [Real.norm_eq_abs, abs_mul] using hcoord0
      · simpa [Real.norm_eq_abs, abs_mul] using hcoord1
    linarith
  · rintro ⟨K, α, T₁, hK, hα, hT₁, hbound⟩
    have hT₁_gt1 : (1 : ℝ) < (T₁ : ℝ) := hT₁
    have hT₁_pos : (0 : ℝ) < (T₁ : ℝ) := T₁.2
    let r : ℝ := 2 * K
    have hr_ge2 : 2 ≤ r := by dsimp only [r]; linarith
    have hr_pos : 0 < r := by linarith
    let s : J := ⟨r * (T₁ : ℝ), show (0 : ℝ) < r * (T₁ : ℝ) from mul_pos hr_pos hT₁_pos⟩
    have hT₁_le_s : T₁ ≤ s := by
      change (T₁ : ℝ) ≤ r * (T₁ : ℝ)
      nlinarith
    let ε : ℝ := ((s : ℝ) ^ 2)⁻¹
    have hε_pos : 0 < ε := inv_pos.mpr (sq_pos_of_pos s.2)
    let x : ℝ → (Fin 2 → ℝ) := fun t ↦ transitionMatrix J A t 1 ![1, ε]
    have hx : IsLinearSolution A J x :=
      isLinearSolution_transitionMatrix_apply hJ hA 1 ![1, ε]
    have hx_eval : ∀ u : J, x u = ![1 / (u : ℝ), ε * (u : ℝ)] := by
      intro u
      have heq := hsol_form x hx ⟨1, show (0 : ℝ) < 1 by norm_num⟩ u
      have hx1 : x 1 = ![1, ε] := by
        dsimp only [x]
        rw [transitionMatrix_self hJ hA 1]
        rfl
      rw [hx1] at heq
      rw [heq]
      ext i
      fin_cases i <;> simp [div_one, mul_one, mul_comm]
    have hx_unb : ¬ ∃ M : ℝ, ∀ u : J, h.one ≤ u → ‖x u‖ ≤ M := by
      rintro ⟨M, hM⟩
      let u_val : ℝ := max 1 ((max M 0 + 1) / ε)
      have hu_ge1 : (1 : ℝ) ≤ u_val := le_max_left _ _
      let u : J := ⟨u_val, show (0 : ℝ) < u_val by linarith⟩
      have hle := hM u hu_ge1
      have hcoord : u_val * ε ≤ ‖x u‖ := by
        rw [hx_eval u]
        have hpos : 0 ≤ ε * u_val := mul_nonneg hε_pos.le (by linarith)
        calc u_val * ε = |ε * u_val| := by rw [mul_comm, abs_of_nonneg hpos]
          _ ≤ ‖![1 / (u : ℝ), ε * (u : ℝ)]‖ := norm_le_pi_norm ![1 / (u : ℝ), ε * (u : ℝ)] 1
      have hbig : max M 0 + 1 ≤ u_val * ε := by
        have h1 : (max M 0 + 1) / ε ≤ u_val := le_max_right _ _
        exact (div_le_iff₀ hε_pos).mp h1
      linarith [le_max_left M 0]
    have h_ineq := hbound x hx hx_unb T₁ s le_rfl hT₁_le_s
    have hT₁_norm : 1 / (T₁ : ℝ) ≤ ‖x T₁‖ := by
      rw [hx_eval T₁]
      have hpos : 0 ≤ 1 / (T₁ : ℝ) := div_nonneg zero_le_one hT₁_pos.le
      calc 1 / (T₁ : ℝ) = |1 / (T₁ : ℝ)| := (abs_of_nonneg hpos).symm
        _ ≤ ‖![1 / (T₁ : ℝ), ε * (T₁ : ℝ)]‖ := norm_le_pi_norm ![1 / (T₁ : ℝ), ε * (T₁ : ℝ)] 0
    have hs_norm : ‖x s‖ = 1 / (s : ℝ) := by
      rw [hx_eval s]
      have hεs : ε * (s : ℝ) = 1 / (s : ℝ) := by
        dsimp only [ε]
        field_simp [s.2.ne']
      rw [hεs]
      have hpos : 0 ≤ 1 / (s : ℝ) := div_nonneg zero_le_one s.2.le
      apply le_antisymm
      · refine (pi_norm_le_iff_of_nonneg hpos).mpr fun i ↦ ?_
        fin_cases i <;> simp [Real.norm_eq_abs, one_div, abs_of_pos s.2]
      · calc 1 / (s : ℝ) = |1 / (s : ℝ)| := (abs_of_nonneg hpos).symm
          _ ≤ ‖![1 / (s : ℝ), 1 / (s : ℝ)]‖ := norm_le_pi_norm ![1 / (s : ℝ), 1 / (s : ℝ)] 0
    have hratio : h.val s / h.val T₁ = r := by
      change (r * (T₁ : ℝ)) / (T₁ : ℝ) = r
      field_simp [hT₁_pos.ne']
    have hrpow_le1 : r ^ (-α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have h_rhs : K * (h.val s / h.val T₁) ^ (-α) * ‖x s‖ ≤ (1 / 2 : ℝ) * (1 / (T₁ : ℝ)) := by
      rw [hratio, hs_norm]
      have h1 : K * r ^ (-α) * (1 / (s : ℝ)) ≤ K * 1 * (1 / (s : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrpow_le1 (by linarith))
          (div_nonneg zero_le_one s.2.le)
      have h2 : K * 1 * (1 / (s : ℝ)) = (1 / 2 : ℝ) * (1 / (T₁ : ℝ)) := by
        change K * 1 * (1 / (r * (T₁ : ℝ))) = (1 / 2 : ℝ) * (1 / (T₁ : ℝ))
        dsimp only [r]
        field_simp [hK, hT₁_pos.ne']
      exact h1.trans_eq h2
    have h_pos_inv : 0 < 1 / (T₁ : ℝ) := div_pos zero_lt_one hT₁_pos
    linarith

end ExamplePower

end Papers.arxiv_2411_05765
