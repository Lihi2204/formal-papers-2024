module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitesh Kumar Singh, Ion Necoara, Vyacheslav
   Kungurtsev, "Mini-batch stochastic subgradient for functional constrained optimization",
   arXiv:2401.10616v1, https://arxiv.org/abs/2401.10616, DOI:
   https://doi.org/10.1080/02331934.2023.2189015. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10616.ConvexConvergence
public import Papers.arxiv_2401_10616.StrongConvexRecurrence
public import PaperLib.Optimization.Minimax.CompactDanskinSubdiff

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.NormNum

/-!
# Counterexamples for Statement Discrepancies and Joint Non-Vacuity Witness

Self-contained mathematical counterexamples on `Vec 1` demonstrating the four compiled-source
discrepancies recorded in `README.md#formalization-notes`, together with a concrete
two-dimensional constrained Lasso benchmark on `Vec 2` simultaneously satisfying all standing
assumptions and mini-batch sampling conditions (`arXiv:2401.10616v1`), proved under standard Lean
axioms.

## Main declarations

- `lem3_4_un_squared_counterexample`: un-squared denominator in Lemma 3.4 fails at `ξ = (1/2, 1/2)`.
- `eq19_weak_ineq_counterexample`: weak inequality `0 < α_k ≤ α_k (2 - α_k L_cal) < 1` at
  `L_cal = 2`, `α_k = 1 / 2` lies outside the strict open interval of Eq. (19).
- `thm4_4_infeasible_obj_counterexample`: dropping `∑ w_t 𝔼[F(x_t) - F^*]` in Theorem 4.4 fails.
- `lem4_5_q2_counterexample`: Lemma 4.5 post-switching recurrence fails when `q = 2` on an actual
  `Mini-batch SSP` trajectory initialized at `x₀ = 0 ∈ Y`.
- `constrained_lasso_joint_witness`: constrained Lasso / SOCP on `Vec 2` with `(1, 1)`-nice
  sampling simultaneously satisfying Assumptions 2.1–2.4 and admissible sampling.

## Source correspondence

- `minibatch_subgradient2022.tex`, Lemma 3.4 (`\label{linearreg_h}`,
  lines 286–305), Eq. (19) (`\label{eq:alk}`, lines 534–541), Theorem 4.4
  (`\label{th:nonstrongconv}`, lines 550–586), Lemma 4.5 (`\label{lem:reccStrongCon}`,
  lines 671–690), and Section 5 Eq. (21).

## Formalization Notes

- Each counterexample witnesses one of the four statement clarifications documented in
  `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2401_10616

open MeasureTheory Set
open scoped BigOperators InnerProductSpace ENNReal

public section

/-! ### 1D Euclidean Coordinate, Subgradient, Proximal, and Projection Helpers -/

private theorem vec1_ext {x y : Vec 1} (h : x 0 = y 0) : x = y := by ext i; fin_cases i; exact h
private theorem vec1_norm_eq (x : Vec 1) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
private theorem vec1_norm_sq (x : Vec 1) : ‖x‖ ^ 2 = (x 0) ^ 2 := by rw [vec1_norm_eq, sq_abs]
private theorem vec1_inner_eq (x y : Vec 1) : ⟪x, y⟫_ℝ = x 0 * y 0 := by
  rw [PiLp.inner_apply]; simp [mul_comm]
private theorem vec1_isClosed_Icc (a b : ℝ) : IsClosed {x : Vec 1 | x 0 ∈ Set.Icc a b} :=
  isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous
private theorem vec1_convex_Icc (a b : ℝ) : Convex ℝ {x : Vec 1 | x 0 ∈ Set.Icc a b} :=
  (convex_Icc a b).linear_preimage (EuclideanSpace.proj (0 : Fin 1)).toLinearMap
private theorem vec1_single_zero (r : ℝ) :
    (EuclideanSpace.single (0 : Fin 1) r : Vec 1) 0 = r := by simp

private theorem metricProj_singleton {n : ℕ} (p z : Vec n) :
    Optimization.metricProj ({p} : Set (Vec n)) z = p := by
  symm; rw [Optimization.eq_metricProj_iff (Set.singleton_nonempty p) isClosed_singleton
    (convex_singleton p)]
  exact ⟨Set.mem_singleton p, fun y hy ↦ by rw [Set.mem_singleton_iff.mp hy, sub_self,
    inner_zero_right]⟩
private theorem vec1_sum_zero {ι : Type*} (s : Finset ι) (v : ι → Vec 1) :
    (∑ i ∈ s, v i) 0 = ∑ i ∈ s, (v i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => simp [Finset.sum_insert hat, ih]
private theorem vec1_metricProj_Icc {a b : ℝ} (hab : a ≤ b) (z : Vec 1) :
    Optimization.metricProj {x : Vec 1 | x 0 ∈ Set.Icc a b} z =
      EuclideanSpace.single 0 (max a (min b (z 0))) := by
  let S : Set (Vec 1) := {x : Vec 1 | x 0 ∈ Set.Icc a b}
  have hne : S.Nonempty := ⟨EuclideanSpace.single 0 a, by simp [S, hab]⟩
  symm; rw [Optimization.eq_metricProj_iff hne (vec1_isClosed_Icc a b) (vec1_convex_Icc a b)]
  refine ⟨⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩, fun y hy ↦ ?_⟩
  rw [vec1_inner_eq]; simp only [PiLp.sub_apply, vec1_single_zero]
  rcases lt_or_ge (z 0) a with hza | hza
  · rw [max_eq_left (le_trans (min_le_right _ _) hza.le)]; nlinarith [hy.1]
  · rcases lt_or_ge b (z 0) with hbz | hbz
    · rw [min_eq_left hbz.le, max_eq_right hab]; nlinarith [hy.2]
    · rw [min_eq_right hbz, max_eq_right hza]; ring_nf; exact le_rfl
private theorem vec1_infDist_Icc {a b : ℝ} (hab : a ≤ b) (z : Vec 1) :
    Metric.infDist z {x : Vec 1 | x 0 ∈ Set.Icc a b} = |z 0 - max a (min b (z 0))| := by
  let S : Set (Vec 1) := {x : Vec 1 | x 0 ∈ Set.Icc a b}
  have hne : S.Nonempty := ⟨EuclideanSpace.single 0 a, by simp [S, hab]⟩
  rw [infDist_eq_norm_sub_metricProj hne (vec1_isClosed_Icc a b) (vec1_convex_Icc a b),
    vec1_metricProj_Icc hab z, vec1_norm_eq]; simp
private theorem quad_deriv_unique {a b x₀ s₀ : ℝ} (ha : 0 ≤ a)
    (h : ∀ δ : ℝ, a * x₀ ^ 2 + b * x₀ + s₀ * δ ≤ a * (x₀ + δ) ^ 2 + b * (x₀ + δ)) :
    s₀ = 2 * a * x₀ + b := by
  set Δ : ℝ := s₀ - (2 * a * x₀ + b)
  have hpos : 0 < 2 * a + 2 := by linarith
  have h1 := h (Δ / (2 * a + 2))
  have hid : a * (x₀ + Δ / (2 * a + 2)) ^ 2 + b * (x₀ + Δ / (2 * a + 2)) -
      (a * x₀ ^ 2 + b * x₀ + s₀ * (Δ / (2 * a + 2))) = -(Δ ^ 2 * (a + 2)) / (2 * a + 2) ^ 2 := by
    dsimp only [Δ]; field_simp [hpos.ne']; ring
  have hmul := mul_nonneg (by linarith : 0 ≤ -(Δ ^ 2 * (a + 2)) / (2 * a + 2) ^ 2)
    (sq_nonneg (2 * a + 2))
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 hpos.ne')] at hmul
  have hΔ0 : Δ = 0 := sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg Δ))
  linarith
private theorem vec1_hilbertSubdiff_quad {a b c : ℝ} (ha : 0 ≤ a) (x : Vec 1) :
    Optimization.hilbertSubdiff (fun z : Vec 1 ↦ a * (z 0) ^ 2 + b * z 0 + c) x =
      {EuclideanSpace.single 0 (2 * a * x 0 + b)} := by
  ext s; rw [Optimization.mem_hilbertSubdiff_iff, Set.mem_singleton_iff]
  refine ⟨fun hs ↦ vec1_ext ?_, fun hs y ↦ ?_⟩
  · rw [vec1_single_zero]; refine quad_deriv_unique ha fun δ ↦ ?_
    have h1 := hs (x + EuclideanSpace.single 0 δ)
    rw [add_sub_cancel_left, vec1_inner_eq] at h1
    simp only [PiLp.add_apply, vec1_single_zero] at h1; linarith
  · rw [hs, vec1_inner_eq]; simp only [PiLp.sub_apply, vec1_single_zero]
    nlinarith [sq_nonneg (y 0 - x 0)]
private theorem vec1_canonicalSubgrad_quad {a b c : ℝ} (ha : 0 ≤ a) (x : Vec 1) :
    canonicalSubgrad (fun z : Vec 1 ↦ a * (z 0) ^ 2 + b * z 0 + c) x =
      EuclideanSpace.single 0 (2 * a * x 0 + b) := by
  rw [canonicalSubgrad_def, vec1_hilbertSubdiff_quad ha x, metricProj_singleton]
private theorem realProx_const {n : ℕ} (c : ℝ) {α : ℝ} (hα : 0 < α) (x : Vec n) :
    realProx (fun _ : Vec n ↦ c) α x = x := by
  have hsub := smul_sub_realProx_mem_hilbertSubdiff (convexOn_const c convex_univ) hα x
  rw [Optimization.mem_hilbertSubdiff_iff] at hsub
  set p := realProx (fun _ : Vec n ↦ c) α x
  have h1 := hsub (p + (1 / α) • (x - p))
  rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at h1
  have h0 : (1 / α) • (x - p) = 0 := norm_eq_zero.mp
    (le_antisymm (by nlinarith [norm_nonneg ((1 / α) • (x - p))]) (norm_nonneg _))
  exact (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left (one_div_ne_zero hα.ne'))).symm

/-! ### 1. Counterexample to Un-squared Denominator in Lemma 3.4 -/

/-- On `Vec 1` with `Y = [-1, 1]`, `h_0(x) = x_0`, `h_1(x) = 0` (`X = [-1, 0]`), `q = 1`,
`c̄ = 1`, and deterministic `ξ = (1/2, 1/2)` under `P₂ = δ_{()}` (`ξ̄ = 1`), both
`HasHolderianGrowth Y h 1 1` and `IsPositiveConstrSample P₂ xi 1` hold, yet at `y = e_0 ∈ Y`,
`(Metric.infDist y X)^2 = 1 > 1/2 = (c̄ / inf_j 𝔼[ξ_j]) * 𝔼[(stochConstr h ξ y)_+^2]`. -/
theorem lem3_4_un_squared_counterexample :
    let Y : Set (Vec 1) := {x | x 0 ∈ Set.Icc (-1 : ℝ) 1}
    let h : Fin 2 → Vec 1 → ℝ := ![fun x ↦ x 0, fun _ ↦ 0]
    let P₂ : Measure Unit := Measure.dirac (); let xi : Unit → Fin 2 → ℝ := fun _ _ ↦ (1 / 2 : ℝ)
    let y : Vec 1 := EuclideanSpace.single 0 1
    IsProbabilityMeasure P₂ ∧ HasHolderianGrowth Y h 1 1 ∧ IsPositiveConstrSample P₂ xi 1 ∧ y ∈ Y ∧
      (Metric.infDist y (feasibleSet Y h)) ^ 2 = 1 ∧
      ((1 : ℝ) / (⨅ j : Fin 2, ∫ ω, xi ω j ∂P₂)) *
          ∫ ω, (max 0 (stochConstr h (xi ω) y)) ^ 2 ∂P₂ = 1 / 2 ∧
      ((1 : ℝ) / (⨅ j : Fin 2, ∫ ω, xi ω j ∂P₂)) *
          ∫ ω, (max 0 (stochConstr h (xi ω) y)) ^ 2 ∂P₂ <
        (Metric.infDist y (feasibleSet Y h)) ^ 2 := by
  intro Y h P₂ xi y
  have hX : feasibleSet Y h = {x : Vec 1 | x 0 ∈ Set.Icc (-1 : ℝ) 0} := by
    ext x; simp only [feasibleSet_def, Y, h, Set.mem_ofPred, Set.mem_Icc, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun ⟨⟨h1, _⟩, h3, _⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, by linarith⟩, h2, le_rfl⟩⟩
  have hmax : ∀ z : Vec 1, maxConstr h z = max (z 0) 0 := fun z ↦ le_antisymm
    (maxConstr_le_iff.mpr fun j ↦ by fin_cases j <;> simp [h])
    (max_le (le_maxConstr h z 0) (le_maxConstr h z 1))
  have hgrowth : HasHolderianGrowth Y h 1 1 := by
    rw [hasHolderianGrowth_def]; refine ⟨zero_lt_one, le_rfl, fun z hz ↦ ?_⟩
    rw [hX, vec1_infDist_Icc (by norm_num : (-1 : ℝ) ≤ 0) z, hmax z,
      show (2 : ℝ) * 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, sq_abs]
    rcases le_or_gt (z 0) 0 with hz0 | hz0
    · rw [min_eq_right hz0, max_eq_right hz.1, max_eq_right hz0]; simp
    · rw [min_eq_left hz0.le, max_eq_right (by norm_num), max_eq_left hz0.le,
        max_eq_right hz0.le]; ring_nf; exact le_rfl
  have hvalid : IsPositiveConstrSample P₂ xi 1 := by
    rw [isPositiveConstrSample_def]
    exact ⟨fun _ _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ by simp [P₂, xi]⟩
  have hdist : (Metric.infDist y (feasibleSet Y h)) ^ 2 = 1 := by
    rw [hX, vec1_infDist_Icc (by norm_num) y]; simp [y]
  have hstoch : stochConstr h (xi ()) y = 1 / 2 := le_antisymm
    (stochConstr_le_iff.mpr fun j ↦ by fin_cases j <;> simp [h, xi, y])
    (by simpa [h, xi, y] using le_stochConstr h (xi ()) y 0)
  have hint_xi : (⨅ j : Fin 2, ∫ ω, xi ω j ∂P₂) = 1 / 2 := by
    have hc : ∀ j : Fin 2, ∫ ω, xi ω j ∂P₂ = (1 / 2 : ℝ) := fun _ ↦ by simp [P₂, xi]
    simp [hc]
  have hrhs : ((1 : ℝ) / (⨅ j : Fin 2, ∫ ω, xi ω j ∂P₂)) *
      ∫ ω, (max 0 (stochConstr h (xi ω) y)) ^ 2 ∂P₂ = 1 / 2 := by
    rw [hint_xi, MeasureTheory.integral_dirac, hstoch]; norm_num
  exact ⟨inferInstance, hgrowth, hvalid, by simp [Y, y], hdist, hrhs, by linarith⟩

/-! ### 2. Endpoint Counterexample for the Quadratic Stepsize Condition -/

/-- At `L_cal = 2` and `α_k = 1 / 2`, the weak inequality `0 < α_k ≤ α_k (2 - α_k L_cal) < 1`
holds (`1/2 ≤ 1/2 < 1`), whereas the strict open-interval upper bound
`α_k < (1 - √((1 - L_cal)_+)) / L_cal = 1/2` fails. -/
theorem eq19_weak_ineq_counterexample :
    let L_cal : ℝ := 2; let α_k : ℝ := 1 / 2
    (0 < α_k ∧ α_k ≤ α_k * (2 - α_k * L_cal) ∧ α_k * (2 - α_k * L_cal) < 1) ∧
      ¬ ((L_cal = 0 ∧ 0 < α_k ∧ α_k < 1 / 2) ∨
        (0 < L_cal ∧ 0 < α_k ∧ α_k < (1 - Real.sqrt (max 0 (1 - L_cal))) / L_cal)) := by
  intro L_cal α_k
  refine ⟨by norm_num [L_cal, α_k], ?_⟩
  rintro (⟨h0, _⟩ | ⟨_, _, hub⟩)
  · norm_num [L_cal] at h0
  · norm_num [L_cal, α_k] at hub

/-! ### Shared 1D Negated-Coordinate Constraint Helpers (`h_0(x) = -x_0`) -/

private theorem vec1_negConstr_feasibleSet {a : ℝ} (ha : a ≤ 0) :
    feasibleSet {x : Vec 1 | x 0 ∈ Set.Icc a 1} (fun _ : Fin 1 ↦ fun x : Vec 1 ↦ -(x 0)) =
      {z : Vec 1 | z 0 ∈ Set.Icc (0 : ℝ) 1} := by
  ext z; simp only [feasibleSet_def, Set.mem_ofPred, Set.mem_Icc, Fin.forall_fin_one]
  exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith, h2⟩, by linarith⟩⟩
private theorem vec1_negConstr_bounded (Y : Set (Vec 1)) :
    HasBoundedConstrSubgrad Y (fun _ : Fin 1 ↦ fun x : Vec 1 ↦ -(x 0)) (fun _ ↦ 1) := by
  rw [hasBoundedConstrSubgrad_def]; intro j; fin_cases j; refine ⟨zero_lt_one, ?_⟩
  rw [Optimization.hasBoundedSubgradOn_iff]; intro z _ s hs
  rw [show (fun x : Vec 1 ↦ -(x 0)) = fun w ↦ 0 * (w 0) ^ 2 + (-1) * w 0 + 0 by ext; simp,
    vec1_hilbertSubdiff_quad le_rfl z, Set.mem_singleton_iff] at hs
  rw [hs, vec1_norm_eq]; simp
private theorem vec1_negConstr_max (z : Vec 1) :
    maxConstr (fun _ : Fin 1 ↦ fun x : Vec 1 ↦ -(x 0)) z = -(z 0) :=
  le_antisymm (maxConstr_le_iff.mpr fun j ↦ by fin_cases j; simp)
    (by simpa using le_maxConstr (fun _ : Fin 1 ↦ fun x : Vec 1 ↦ -(x 0)) z 0)
private theorem vec1_negConstr_stoch :
    stochConstr (fun _ : Fin 1 ↦ fun x : Vec 1 ↦ -(x 0)) (fun _ ↦ (1 : ℝ)) =
      fun z : Vec 1 ↦ 0 * (z 0) ^ 2 + (-1) * z 0 + 0 := by
  ext z; refine le_antisymm (stochConstr_le_iff.mpr fun j ↦ by fin_cases j; simp) ?_
  have h0 := le_stochConstr (fun _ : Fin 1 ↦ fun x : Vec 1 ↦ -(x 0)) (fun _ ↦ (1 : ℝ)) z 0
  simp only [one_mul] at h0; linarith
private theorem dirac_validSamples :
    IsUnbiasedObjSample (Measure.dirac ()) (fun _ : Unit ↦ fun _ : Fin 1 ↦ (1 : ℝ)) ∧
      IsPositiveConstrSample (Measure.dirac ()) (fun _ : Unit ↦ fun _ : Fin 1 ↦ (1 : ℝ)) 1 := by
  rw [isUnbiasedObjSample_def, isPositiveConstrSample_def]
  exact ⟨⟨fun _ _ ↦ zero_le_one, fun _ ↦ by simp⟩,
    ⟨fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ ↦ by simp⟩⟩
private theorem vec1_zero_subdiff_eq {z s : Vec 1}
    (hs : s ∈ Optimization.hilbertSubdiff (fun _ : Vec 1 ↦ (0 : ℝ)) z) : s = 0 := by
  rw [show (fun _ : Vec 1 ↦ (0 : ℝ)) = fun w : Vec 1 ↦ 0 * (w 0) ^ 2 + 0 * w 0 + 0 by ext; simp,
    vec1_hilbertSubdiff_quad le_rfl z, Set.mem_singleton_iff] at hs
  exact vec1_ext (by simpa using congrArg (fun v : Vec 1 ↦ v 0) hs)
private theorem vec1_sspStep_quad_negConstr {adom a b α β : ℝ} (ha : 0 ≤ a)
    (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (z : Vec 1)
    (hlb : adom ≤ z 0 - α * (2 * a * z 0 + b)) (hneg : z 0 - α * (2 * a * z 0 + b) < 0) :
    let Y : Set (Vec 1) := {x | x 0 ∈ Set.Icc adom 1}
    let f : Fin 1 → Vec 1 → ℝ := fun _ x ↦ a * (x 0) ^ 2 + b * x 0
    let g : Fin 1 → Vec 1 → ℝ := fun _ _ ↦ 0; let h : Fin 1 → Vec 1 → ℝ := fun _ x ↦ -(x 0)
    (sspStep Y f g h (fun _ ↦ 1) (fun _ ↦ 1) α β z).2.1 =
        EuclideanSpace.single 0 (z 0 - α * (2 * a * z 0 + b)) ∧
      (sspStep Y f g h (fun _ ↦ 1) (fun _ ↦ 1) α β z).2.2.2 =
        EuclideanSpace.single 0 ((1 - β) * (z 0 - α * (2 * a * z 0 + b))) := by
  intro Y f g h
  have hsf : stochComponent f (fun _ ↦ 1) = fun w : Vec 1 ↦ a * (w 0) ^ 2 + b * w 0 + 0 := by
    ext w; simp [stochComponent_apply, f]
  have hsg : stochComponent g (fun _ ↦ 1) = fun _ : Vec 1 ↦ 0 := by
    ext w; simp [stochComponent_apply, g]
  rw [sspStep_def]; dsimp only; rw [hsf, hsg, realProx_const 0 hα, vec1_canonicalSubgrad_quad ha z]
  set u0 : ℝ := z 0 - α * (2 * a * z 0 + b)
  have hu : z - α • EuclideanSpace.single (0 : Fin 1) (2 * a * z 0 + b) =
      EuclideanSpace.single 0 u0 := vec1_ext (by simp [u0])
  have hv : Optimization.metricProj Y (EuclideanSpace.single 0 u0) =
      EuclideanSpace.single 0 u0 := by
    rw [vec1_metricProj_Icc (by linarith : adom ≤ 1), vec1_single_zero,
      min_eq_right (by linarith), max_eq_right hlb]
  rw [hu, hv]; set v : Vec 1 := EuclideanSpace.single 0 u0
  have hhval : stochConstr h (fun _ ↦ 1) v = -u0 := by
    change stochConstr (fun _ x ↦ -(x 0)) (fun _ ↦ 1) v = _; rw [vec1_negConstr_stoch]; simp [v]
  have hdh : canonicalSubgrad (stochConstr h (fun _ ↦ 1)) v = EuclideanSpace.single 0 (-1) := by
    change canonicalSubgrad (stochConstr (fun _ x ↦ -(x 0)) (fun _ ↦ 1)) v = _
    rw [vec1_negConstr_stoch, vec1_canonicalSubgrad_quad le_rfl v]; simp
  refine ⟨rfl, ?_⟩
  rw [ite_eq_right_iff.mpr (fun hc ↦ by rw [hhval] at hc; linarith), hhval, hdh, vec1_norm_sq]
  have hz_eq : v - (β * -u0 / ((EuclideanSpace.single (0 : Fin 1) (-1 : ℝ) : Vec 1) 0) ^ 2) •
      EuclideanSpace.single (0 : Fin 1) (-1 : ℝ) = EuclideanSpace.single 0 ((1 - β) * u0) :=
    vec1_ext (by simp [v]; ring)
  rw [hz_eq, vec1_metricProj_Icc (by linarith : adom ≤ 1), vec1_single_zero,
    min_eq_right (by nlinarith), max_eq_right (by nlinarith)]

private theorem vec1_sspStep_quad_negConstr_clamp {adom a b α β : ℝ} (ha : 0 ≤ a)
    (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hadom : adom < 0) (z : Vec 1)
    (hle : z 0 - α * (2 * a * z 0 + b) ≤ adom) :
    let Y : Set (Vec 1) := {x | x 0 ∈ Set.Icc adom 1}
    let f : Fin 1 → Vec 1 → ℝ := fun _ x ↦ a * (x 0) ^ 2 + b * x 0
    let g : Fin 1 → Vec 1 → ℝ := fun _ _ ↦ 0; let h : Fin 1 → Vec 1 → ℝ := fun _ x ↦ -(x 0)
    (sspStep Y f g h (fun _ ↦ 1) (fun _ ↦ 1) α β z).2.1 = EuclideanSpace.single 0 adom ∧
      (sspStep Y f g h (fun _ ↦ 1) (fun _ ↦ 1) α β z).2.2.2 =
        EuclideanSpace.single 0 ((1 - β) * adom) := by
  intro Y f g h
  have hsf : stochComponent f (fun _ ↦ 1) = fun w : Vec 1 ↦ a * (w 0) ^ 2 + b * w 0 + 0 := by
    ext w; simp [stochComponent_apply, f]
  have hsg : stochComponent g (fun _ ↦ 1) = fun _ : Vec 1 ↦ 0 := by
    ext w; simp [stochComponent_apply, g]
  rw [sspStep_def]; dsimp only; rw [hsf, hsg, realProx_const 0 hα, vec1_canonicalSubgrad_quad ha z]
  set u0 : ℝ := z 0 - α * (2 * a * z 0 + b)
  have hu : z - α • EuclideanSpace.single (0 : Fin 1) (2 * a * z 0 + b) =
      EuclideanSpace.single 0 u0 := vec1_ext (by simp [u0])
  have hv : Optimization.metricProj Y (EuclideanSpace.single 0 u0) =
      EuclideanSpace.single 0 adom := by
    rw [vec1_metricProj_Icc (by linarith : adom ≤ 1), vec1_single_zero,
      min_eq_right (by linarith), max_eq_left hle]
  rw [hu, hv]; set v : Vec 1 := EuclideanSpace.single 0 adom
  have hhval : stochConstr h (fun _ ↦ 1) v = -adom := by
    change stochConstr (fun _ x ↦ -(x 0)) (fun _ ↦ 1) v = _; rw [vec1_negConstr_stoch]; simp [v]
  have hdh : canonicalSubgrad (stochConstr h (fun _ ↦ 1)) v = EuclideanSpace.single 0 (-1) := by
    change canonicalSubgrad (stochConstr (fun _ x ↦ -(x 0)) (fun _ ↦ 1)) v = _
    rw [vec1_negConstr_stoch, vec1_canonicalSubgrad_quad le_rfl v]; simp
  refine ⟨rfl, ?_⟩
  rw [ite_eq_right_iff.mpr (fun hc ↦ by rw [hhval] at hc; linarith), hhval, hdh, vec1_norm_sq]
  have hz_eq : v - (β * -adom / ((EuclideanSpace.single (0 : Fin 1) (-1 : ℝ) : Vec 1) 0) ^ 2) •
      EuclideanSpace.single (0 : Fin 1) (-1 : ℝ) = EuclideanSpace.single 0 ((1 - β) * adom) :=
    vec1_ext (by simp [v]; ring)
  rw [hz_eq, vec1_metricProj_Icc (by linarith : adom ≤ 1), vec1_single_zero,
    min_eq_right (by nlinarith), max_eq_right (by nlinarith)]

/-! ### 3. Counterexample to Dropped Objective Term in Non-Strongly-Convex Feasibility -/

/-- On `Vec 1` with `Y = [-1000, 1]`, `h_0(x) = -x_0` (`X = [0, 1]`), `f_0(x) = x_0`,
`g_0(x) = 0` (`F^* = 0`, `X^* = {0}`, `B = 1`, `L = 0`), deterministic `(ζ, ξ) = (1, 1)`,
`β = 1 / 1000`, constant `α_k = 2 / 5` satisfying `0 < α_k ≤ α_k (2 - α_k L) < 1`, and `x_0 = 0`,
all standing convex assumptions hold, yet at `k = 500` the unguarded quadratic feasibility bound
fails strictly because `F(x_t) < F^*` on `Y \ X`. -/
theorem thm4_4_infeasible_obj_counterexample :
    let Y : Set (Vec 1) := {x | x 0 ∈ Set.Icc (-1000 : ℝ) 1}
    let f : Fin 1 → Vec 1 → ℝ := fun _ x ↦ x 0; let g : Fin 1 → Vec 1 → ℝ := fun _ _ ↦ 0
    let h : Fin 1 → Vec 1 → ℝ := fun _ x ↦ -(x 0)
    let P₁ : Measure Unit := Measure.dirac (); let P₂ : Measure Unit := Measure.dirac ()
    let zeta : Unit → Fin 1 → ℝ := fun _ _ ↦ 1; let xi : Unit → Fin 1 → ℝ := fun _ _ ↦ 1
    let α : ℕ → ℝ := fun _ ↦ 2 / 5; let β : ℝ := 1 / 1000
    let ω₀ : ℕ → Unit × Unit := fun _ ↦ ((), ())
    let x := sspIter Y f g h zeta xi α β 0 ω₀; let v₀ := sspV Y f g h zeta xi α β 0 ω₀ 0
    let C := constrStepsizeConst β 1 1; let S₅₀₀ := convStepWeightSum 0 α 500
    optimalSet Y f g h 0 = {0} ∧ HasBoundedObjGrad Y f g 0 1 0 ∧
      HasBoundedConstrSubgrad Y h (fun _ ↦ 1) ∧ HasHolderianGrowth Y h 1 1 ∧
      IsUnbiasedObjSample P₁ zeta ∧ IsPositiveConstrSample P₂ xi 1 ∧
      (∀ k, 0 < α k ∧ α k ≤ convStepWeight 0 α k ∧ convStepWeight 0 α k < 1) ∧
      (1 / (C * S₅₀₀)) * (‖v₀ - 0‖ ^ 2 + 1 ^ 2 * ∑ t ∈ Finset.range 500, α (t + 1) ^ 2) <
        (Metric.infDist (convErgodicAvg 0 α x 500) (feasibleSet Y h)) ^ 2 := by
  intro Y f g h P₁ P₂ zeta xi α β ω₀ x v₀ C S₅₀₀
  have hX : feasibleSet Y h = {z : Vec 1 | z 0 ∈ Set.Icc (0 : ℝ) 1} :=
    vec1_negConstr_feasibleSet (by norm_num)
  have hopt : optimalSet Y f g h 0 = {0} := by
    ext z; rw [mem_optimalSet_iff, isOptimalSol_iff, hX, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, hval, _⟩ ↦ vec1_ext (by simpa [objFun_apply, f, g] using hval), ?_⟩
    rintro rfl; exact ⟨by simp, by simp [objFun_apply, f, g], fun w hw ↦
      by simpa [objFun_apply, f, g] using hw.1⟩
  have hbObj : HasBoundedObjGrad Y f g 0 1 0 := by
    rw [hasBoundedObjGrad_def]; refine ⟨zero_le_one, le_rfl, fun z _ df dg hdf hdg ↦ ?_⟩
    have hdf0 : df 0 = EuclideanSpace.single 0 1 := by
      have h1 := hdf 0
      rw [show f 0 = fun w : Vec 1 ↦ 0 * (w 0) ^ 2 + 1 * w 0 + 0 by ext w; simp [f],
        vec1_hilbertSubdiff_quad le_rfl z, Set.mem_singleton_iff] at h1; simpa using h1
    simp [hdf0, vec1_zero_subdiff_eq (hdg 0), vec1_norm_sq]
  have hgrowth : HasHolderianGrowth Y h 1 1 := by
    rw [hasHolderianGrowth_def]; refine ⟨zero_lt_one, le_rfl, fun z hz ↦ ?_⟩
    rw [hX, vec1_infDist_Icc zero_le_one z, vec1_negConstr_max z,
      show (2 : ℝ) * 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, sq_abs]
    rcases le_or_gt 0 (z 0) with hz0 | hz0
    · rw [min_eq_right hz.2, max_eq_right hz0, max_eq_left (by linarith)]; simp
    · rw [min_eq_right hz.2, max_eq_left hz0.le, max_eq_right (by linarith)]; ring_nf; exact le_rfl
  have hα : ∀ k, 0 < α k ∧ α k ≤ convStepWeight 0 α k ∧ convStepWeight 0 α k < 1 :=
    fun k ↦ by rw [convStepWeight_def]; norm_num [α]
  have hf_eq : f = fun _ w ↦ 0 * (w 0) ^ 2 + 1 * w 0 := by ext _ w; simp [f]
  have hx_closed : ∀ k : ℕ, x k =
      EuclideanSpace.single 0 (-(1998 / 5 : ℝ) * (1 - (999 / 1000 : ℝ) ^ k)) := by
    intro k; induction k with
    | zero => exact vec1_ext (by simp [x])
    | succ k ih =>
      have hk0 : 0 ≤ (999 / 1000 : ℝ) ^ k := by positivity
      have hk1 : (999 / 1000 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hstep := (vec1_sspStep_quad_negConstr (adom := -1000) (a := 0) (b := 1) (α := 2 / 5)
        (β := β) le_rfl (by norm_num) (by norm_num [β]) (by norm_num [β]) (x k)
        (by rw [ih, vec1_single_zero]; nlinarith) (by rw [ih, vec1_single_zero]; nlinarith)).2
      change (sspStep Y f g h (fun _ ↦ 1) (fun _ ↦ 1) (2 / 5) β (x k)).2.2.2 = _
      rw [hf_eq, hstep, ih]; exact vec1_ext (by simp [β]; ring)
  have hv0_eq : v₀ = EuclideanSpace.single 0 (-2 / 5) := by
    have h0 := (vec1_sspStep_quad_negConstr (adom := -1000) (a := 0) (b := 1) (α := 2 / 5)
      (β := β) le_rfl (by norm_num) (by norm_num [β]) (by norm_num [β]) (x 0)
      (by simp [x]; norm_num) (by simp [x])).1
    change (sspStep Y f g h (fun _ ↦ 1) (fun _ ↦ 1) (2 / 5) β (x 0)).2.1 = _
    rw [hf_eq, h0]; exact vec1_ext (by simp [x]; ring)
  have hS500 : convStepWeightSum 0 α 500 = 400 := by
    rw [convStepWeightSum_def, Finset.sum_congr rfl fun j _ ↦ show convStepWeight 0 α j = 4 / 5
      by rw [convStepWeight_def]; norm_num [α], Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    norm_num
  have hpow250 : (999 / 1000 : ℝ) ^ 250 ≤ 4 / 5 := by
    have h50 : (999 / 1000 : ℝ) ^ 50 ≤ 956 / 1000 := by
      have h10 := pow_le_pow_left₀ (by positivity)
        (by norm_num : (999 / 1000 : ℝ) ^ 10 ≤ 991 / 1000) 5
      rw [← pow_mul] at h10; exact le_trans h10 (by norm_num)
    have h250 := pow_le_pow_left₀ (by positivity) h50 5
    rw [← pow_mul] at h250; exact le_trans h250 (by norm_num)
  have havg_le : (convErgodicAvg 0 α x 500) 0 ≤ -35 := by
    rw [convErgodicAvg_def, hS500, PiLp.smul_apply, smul_eq_mul, vec1_sum_zero]
    simp only [show ∀ j : ℕ, (convStepWeight 0 α j • x j) 0 = (4 / 5 : ℝ) * (x j) 0 from fun j ↦
      by simp only [PiLp.smul_apply, smul_eq_mul, convStepWeight_def, α]; ring]
    have hnonpos : ∀ j ∈ Finset.Icc 1 500, (4 / 5 : ℝ) * (x j) 0 ≤ 0 := fun j _ ↦ by
      rw [hx_closed j, vec1_single_zero]
      nlinarith [pow_le_one₀ (n := j) (by norm_num : (0 : ℝ) ≤ 999 / 1000) (by norm_num)]
    have hsplit : ∑ j ∈ Finset.Icc 1 500, (4 / 5 : ℝ) * (x j) 0 ≤
        ∑ j ∈ Finset.Icc 251 500, (4 / 5 : ℝ) * (x j) 0 := by
      rw [← Finset.sum_sdiff (Finset.Icc_subset_Icc (by norm_num : 1 ≤ 251) le_rfl)]
      linarith [Finset.sum_nonpos (s := Finset.Icc 1 500 \ Finset.Icc 251 500)
        fun j hj ↦ hnonpos j (Finset.sdiff_subset hj)]
    have htail : ∀ j ∈ Finset.Icc 251 500, (4 / 5 : ℝ) * (x j) 0 ≤ -60 := fun j hj ↦ by
      rw [Finset.mem_Icc] at hj; rw [hx_closed j, vec1_single_zero]
      nlinarith [le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 250 ≤ j))
        hpow250]
    have hsum_tail : ∑ j ∈ Finset.Icc 251 500, (4 / 5 : ℝ) * (x j) 0 ≤ -15000 :=
      le_trans (Finset.sum_le_sum htail)
        (by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; norm_num)
    linarith
  have hdist_avg : 1225 ≤ (Metric.infDist (convErgodicAvg 0 α x 500) (feasibleSet Y h)) ^ 2 := by
    rw [hX, vec1_infDist_Icc zero_le_one, sq_abs, min_eq_right (by linarith),
      max_eq_left (by linarith)]; nlinarith
  have hrhs_lt : (1 / (C * S₅₀₀)) *
      (‖v₀ - 0‖ ^ 2 + 1 ^ 2 * ∑ t ∈ Finset.range 500, α (t + 1) ^ 2) < 1225 := by
    dsimp only [S₅₀₀]
    have hsum_α : ∑ t ∈ Finset.range 500, α (t + 1) ^ 2 = 80 := by
      simp only [α, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num
    rw [hv0_eq, sub_zero, vec1_norm_sq, hS500, hsum_α]
    simp only [C, constrStepsizeConst_def, β, vec1_single_zero]; norm_num
  exact ⟨hopt, hbObj, vec1_negConstr_bounded Y, hgrowth, dirac_validSamples.1,
    dirac_validSamples.2, hα, lt_of_lt_of_le hrhs_lt hdist_avg⟩

/-! ### 4. Counterexample to Post-Switching Strongly Convex Recurrence for `q = 2` -/

/-- On `Vec 1` with `Y = [-1/10, 1]`, `h_0(x) = -x_0` (`X = [0, 1]`),
`f_0(x) = (1/2) x_0^2 + x_0`, `g_0(x) = 0` (`μ = 1, B = 1, L = 2, x^* = 0, F^* = 0`), `q = 2`,
`c̄ = 1 / 100`, `β = 1 / 100`, deterministic `(ζ, ξ) = (1, 1)`, and switching stepsize
`strongStepsize 2 1` starting from `x₀ = 0 ∈ Y`, all standing hypotheses hold with `q = 2`, yet
at `k = 7000 > k_0 = 15` the post-switching recurrence fails strictly along the actual `sspIter`
/ `sspV` trajectory (`v_t = -1 / 10`, `x_{t+1} = -99 / 1000` for `t ≤ 7000`). -/
theorem lem4_5_q2_counterexample :
    let Y : Set (Vec 1) := {x | x 0 ∈ Set.Icc (-1 / 10 : ℝ) 1}
    let f : Fin 1 → Vec 1 → ℝ := fun _ x ↦ (1 / 2) * (x 0) ^ 2 + x 0
    let g : Fin 1 → Vec 1 → ℝ := fun _ _ ↦ 0; let h : Fin 1 → Vec 1 → ℝ := fun _ x ↦ -(x 0)
    let P₁ : Measure Unit := Measure.dirac (); let P₂ : Measure Unit := Measure.dirac ()
    let zeta : Unit → Fin 1 → ℝ := fun _ _ ↦ 1; let xi : Unit → Fin 1 → ℝ := fun _ _ ↦ 1
    let β : ℝ := 1 / 100; let cbar : ℝ := 1 / 100; let C : ℝ := constrStepsizeConst β cbar 1
    let k₀ : ℕ := (strongSwitchIndex 2 1).toNat; let k : ℕ := 7000
    let γ := strongGamma 2 1; let α := strongStepsize 2 1
    let ω₀ : ℕ → Unit × Unit := fun _ ↦ ((), ())
    let x := sspIter Y f g h zeta xi α β 0 ω₀; let v := sspV Y f g h zeta xi α β 0 ω₀
    optimalSet Y f g h 0 = {0} ∧ HasBoundedObjGrad Y f g 0 1 2 ∧
      HasStrongConvexSubgradOn Y 1 (objFun f g) ∧ HasBoundedConstrSubgrad Y h (fun _ ↦ 1) ∧
      HasHolderianGrowth Y h cbar 2 ∧ IsUnbiasedObjSample P₁ zeta ∧ IsPositiveConstrSample P₂ xi 1 ∧
      (0 : Vec 1) ∈ Y ∧ k₀ < k ∧
      (1 - γ k) * ‖v (k - 1) - 0‖ ^ 2 + (1 + 6 / C) * (16 / 1 ^ 2) * (γ k) ^ 2 * 1 ^ 2 <
        ‖v k - 0‖ ^ 2 + γ k * ‖x k - 0‖ ^ 2 +
          (1 / 6) * C * (Metric.infDist (x k) (feasibleSet Y h)) ^ (2 * (2 : ℝ)) := by
  intro Y f g h P₁ P₂ zeta xi β cbar C k₀ k γ α ω₀ x v
  have hX : feasibleSet Y h = {z : Vec 1 | z 0 ∈ Set.Icc (0 : ℝ) 1} :=
    vec1_negConstr_feasibleSet (by norm_num)
  have hopt : optimalSet Y f g h 0 = {0} := by
    ext z; rw [mem_optimalSet_iff, isOptimalSol_iff, hX, Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨hz0, _⟩, hval0, _⟩ ↦ vec1_ext ?_, ?_⟩
    · simp only [objFun_apply, f, g, Fin.sum_univ_one, add_zero, one_div, Nat.cast_one,
        inv_one, one_mul, PiLp.zero_apply] at hval0 ⊢; nlinarith [sq_nonneg (z 0)]
    · rintro rfl; refine ⟨by simp, by simp [objFun_apply, f, g], fun w hw ↦ ?_⟩
      simp only [objFun_apply, f, g, Fin.sum_univ_one, add_zero, one_div, Nat.cast_one,
        inv_one, one_mul]; nlinarith [hw.1, sq_nonneg (w 0)]
  have hbObj : HasBoundedObjGrad Y f g 0 1 2 := by
    rw [hasBoundedObjGrad_def]; refine ⟨zero_le_one, by norm_num, fun z _ df dg hdf hdg ↦ ?_⟩
    have hdf0 : df 0 = EuclideanSpace.single 0 (z 0 + 1) := by
      have h1 := hdf 0
      rw [show f 0 = fun w : Vec 1 ↦ (1 / 2) * (w 0) ^ 2 + 1 * w 0 + 0 by ext w; simp [f],
        vec1_hilbertSubdiff_quad (by norm_num) z, Set.mem_singleton_iff] at h1
      rw [h1]; exact vec1_ext (by simp)
    simp only [hdf0, vec1_zero_subdiff_eq (hdg 0), add_zero, Fin.sum_univ_one, vec1_norm_sq,
      vec1_single_zero, objFun_apply, f, g, one_div, Nat.cast_one, inv_one, one_mul]; linarith
  have hsc : HasStrongConvexSubgradOn Y 1 (objFun f g) := by
    rw [hasStrongConvexSubgradOn_def]; refine ⟨zero_le_one, fun z _ y _ s hs ↦ ?_⟩
    have hF_eq : objFun f g = fun w : Vec 1 ↦ (1 / 2) * (w 0) ^ 2 + 1 * w 0 + 0 := by
      ext w; simp [objFun_apply, f, g]
    rw [hF_eq, vec1_hilbertSubdiff_quad (by norm_num) z, Set.mem_singleton_iff] at hs
    rw [hF_eq, hs, vec1_inner_eq, vec1_norm_sq]
    simp only [PiLp.sub_apply, vec1_single_zero]; linarith [sq_nonneg (y 0 - z 0)]
  have hgrowth : HasHolderianGrowth Y h cbar 2 := by
    rw [hasHolderianGrowth_def]; refine ⟨by norm_num [cbar], by norm_num, fun z hz ↦ ?_⟩
    rw [hX, vec1_infDist_Icc zero_le_one z, vec1_negConstr_max z,
      show (2 : ℝ) * 2 = (4 : ℕ) by norm_num, Real.rpow_natCast]
    rcases le_or_gt 0 (z 0) with hz0 | hz0
    · rw [min_eq_right hz.2, max_eq_right hz0, sub_self, abs_zero, zero_pow (by norm_num)]
      positivity
    · rw [min_eq_right hz.2, max_eq_left hz0.le, sub_zero, abs_of_neg hz0,
        max_eq_right (by linarith : 0 ≤ -(z 0))]
      have hsq_le : (-(z 0)) ^ 2 ≤ 1 / 100 := by nlinarith [hz.1]
      dsimp only [cbar]; nlinarith [sq_nonneg (-(z 0))]
  have hk0_eq : k₀ = 15 := by
    dsimp only [k₀]; rw [strongSwitchIndex_def, show ⌊(8 : ℝ) * 2 / 1 - 1⌋ = 15 by norm_num]; rfl
  have hk0_lt : k₀ < k := by rw [hk0_eq]; norm_num [k]
  have hα_val : ∀ t : ℕ, α t = min (1 / 2) (8 / ((t : ℝ) + 1)) := fun t ↦ by
    dsimp only [α]
    rw [strongStepsize_eq_min (L_cal := 2) (μ := 1) (by norm_num) (by norm_num) t]
    norm_num
  have hα_pos : ∀ t : ℕ, 0 < α t := fun t ↦ by
    rw [hα_val]; exact lt_min (by norm_num) (div_pos (by norm_num) (by positivity))
  have hα_lb : ∀ t ≤ k, (8 : ℝ) / 7001 ≤ α t := fun t ht ↦ by
    rw [hα_val]; refine le_min (by norm_num) ?_
    have ht1 : (t : ℝ) + 1 ≤ 7001 := by exact_mod_cast Nat.succ_le_succ ht
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hf_eq : f = fun _ w ↦ (1 / 2) * (w 0) ^ 2 + 1 * w 0 := by ext _ w; simp [f]
  have htraj : ∀ t ≤ k, v t = EuclideanSpace.single 0 (-1 / 10 : ℝ) ∧
      x (t + 1) = EuclideanSpace.single 0 (-99 / 1000 : ℝ) := by
    intro t; induction t with
    | zero =>
      intro _
      have hα0 : α 0 = 1 / 2 := by rw [hα_val]; norm_num
      have hstep := vec1_sspStep_quad_negConstr_clamp (adom := -1 / 10) (a := 1 / 2) (b := 1)
        (α := α 0) (β := β) (by norm_num) (hα_pos 0) (by norm_num [β]) (by norm_num [β])
        (by norm_num) (x 0) (by simp [x, hα0]; norm_num)
      refine ⟨?_, ?_⟩
      · change (sspStep Y f g h (fun _ ↦ 1) (fun _ ↦ 1) (α 0) β (x 0)).2.1 = _
        rw [hf_eq, hstep.1]
      · change (sspStep Y f g h (fun _ ↦ 1) (fun _ ↦ 1) (α 0) β (x 0)).2.2.2 = _
        rw [hf_eq, hstep.2]; exact vec1_ext (by simp [β]; norm_num)
    | succ t ih =>
      intro ht
      have hx_prev : x (t + 1) = EuclideanSpace.single 0 (-99 / 1000 : ℝ) :=
        (ih (Nat.le_of_succ_le ht)).2
      have hαt_ge : (8 : ℝ) / 7001 ≤ α (t + 1) := hα_lb (t + 1) ht
      have hclamp : (x (t + 1)) 0 - α (t + 1) * (2 * (1 / 2 : ℝ) * (x (t + 1)) 0 + 1) ≤
          (-1 / 10 : ℝ) := by
        rw [hx_prev, vec1_single_zero]; nlinarith
      have hstep := vec1_sspStep_quad_negConstr_clamp (adom := -1 / 10) (a := 1 / 2) (b := 1)
        (α := α (t + 1)) (β := β) (by norm_num) (hα_pos (t + 1)) (by norm_num [β])
        (by norm_num [β]) (by norm_num) (x (t + 1)) hclamp
      refine ⟨?_, ?_⟩
      · change (sspStep Y f g h (fun _ ↦ 1) (fun _ ↦ 1) (α (t + 1)) β (x (t + 1))).2.1 = _
        rw [hf_eq, hstep.1]
      · change (sspStep Y f g h (fun _ ↦ 1) (fun _ ↦ 1) (α (t + 1)) β (x (t + 1))).2.2.2 = _
        rw [hf_eq, hstep.2]; exact vec1_ext (by simp [β]; norm_num)
  have hvk : v k = EuclideanSpace.single 0 (-1 / 10 : ℝ) := (htraj k le_rfl).1
  have hvkm1 : v (k - 1) = EuclideanSpace.single 0 (-1 / 10 : ℝ) :=
    (htraj (k - 1) (Nat.sub_le k 1)).1
  have hxk : x k = EuclideanSpace.single 0 (-99 / 1000 : ℝ) := by
    have h1 := (htraj (k - 1) (Nat.sub_le k 1)).2
    rwa [show k - 1 + 1 = k by omega] at h1
  have hdist_xk : Metric.infDist (x k) (feasibleSet Y h) = 99 / 1000 := by
    rw [hX, hxk, vec1_infDist_Icc zero_le_one]; simp; norm_num
  have hγk : γ k = 2 / ((k : ℝ) + 1) := by
    dsimp only [γ]
    rw [strongGamma_def, ite_eq_right_iff.mpr fun hle ↦ (not_le.mpr hk0_lt hle).elim]
  have hfail : (1 - γ k) * ‖v (k - 1) - 0‖ ^ 2 + (1 + 6 / C) * (16 / 1 ^ 2) * (γ k) ^ 2 * 1 ^ 2 <
      ‖v k - 0‖ ^ 2 + γ k * ‖x k - 0‖ ^ 2 +
        (1 / 6) * C * (Metric.infDist (x k) (feasibleSet Y h)) ^ (2 * (2 : ℝ)) := by
    rw [hdist_xk, hvk, hvkm1, hxk, hγk, sub_zero, vec1_norm_sq, vec1_norm_sq,
      show (2 : ℝ) * 2 = (4 : ℕ) by norm_num, Real.rpow_natCast]
    simp only [vec1_single_zero, C, constrStepsizeConst_def, β, cbar, k]
    norm_num
  exact ⟨hopt, hbObj, hsc, vec1_negConstr_bounded Y, hgrowth, dirac_validSamples.1,
    dirac_validSamples.2, show (0 : Vec 1) ∈ Y by simp [Y]; norm_num, hk0_lt, hfail⟩

/-! ### 5. Joint 2D Constrained Lasso Non-Vacuity Witness (Section 5) -/

private theorem vec2_norm_sq (x : Vec 2) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]; simp
private theorem vec2_inner_eq (x y : Vec 2) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
private theorem vec2_s00 (r : ℝ) : (EuclideanSpace.single (0 : Fin 2) r) 0 = r := by simp
private theorem vec2_s01 (r : ℝ) : (EuclideanSpace.single (0 : Fin 2) r) 1 = 0 := by simp
private theorem vec2_s10 (r : ℝ) : (EuclideanSpace.single (1 : Fin 2) r) 0 = 0 := by simp
private theorem vec2_s11 (r : ℝ) : (EuclideanSpace.single (1 : Fin 2) r) 1 = r := by simp
private theorem vec2_hilbertSubdiff_diagQuad {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (x : Vec 2) :
    Optimization.hilbertSubdiff (fun z : Vec 2 ↦ c₀ * (z 0) ^ 2 + c₁ * (z 1) ^ 2) x =
      {EuclideanSpace.single 0 (2 * c₀ * x 0) + EuclideanSpace.single 1 (2 * c₁ * x 1)} := by
  ext s; rw [Optimization.mem_hilbertSubdiff_iff, Set.mem_singleton_iff]
  constructor
  · intro hs; ext i; fin_cases i
    · have hs0 : s 0 = 2 * c₀ * x 0 + 0 := quad_deriv_unique (b := 0) hc₀ fun δ ↦ by
        have h1 := hs (x + EuclideanSpace.single 0 δ)
        rw [add_sub_cancel_left, vec2_inner_eq] at h1
        simp only [Fin.isValue, PiLp.add_apply, vec2_s00, vec2_s01] at h1; linarith
      simp [add_zero] at hs0; simp [hs0]
    · have hs1 : s 1 = 2 * c₁ * x 1 + 0 := quad_deriv_unique (b := 0) hc₁ fun δ ↦ by
        have h1 := hs (x + EuclideanSpace.single 1 δ)
        rw [add_sub_cancel_left, vec2_inner_eq] at h1
        simp only [Fin.isValue, PiLp.add_apply, vec2_s10, vec2_s11] at h1; linarith
      simp [add_zero] at hs1; simp [hs1]
  · intro hs y; rw [hs, vec2_inner_eq]
    simp only [Fin.isValue, PiLp.add_apply, PiLp.sub_apply, vec2_s00, vec2_s01, vec2_s10, vec2_s11]
    nlinarith [sq_nonneg (y 0 - x 0), sq_nonneg (y 1 - x 1)]

/-- Concrete constrained Lasso / SOCP benchmark on `Vec 2` (`Y = Set.univ`, `N = 2`, `m = 2`,
`f_i(x) = (1/2)(a_i · x)^2`, `g_i(x) = (1/2) ‖x‖^2`, linear constraint `h_0(x) = -x_0`, SOCP
constraint `h_1(x) = ‖x‖ - 1`, and `(1, 1)`-nice mini-batch sampling) simultaneously satisfying
all standing assumptions (`HasBoundedObjGrad`, `HasStrongConvexSubgradOn`,
`HasBoundedConstrSubgrad`, `HasHolderianGrowth` with `q = 1`, `IsUnbiasedObjSample`, and
`IsPositiveConstrSample`). -/
theorem constrained_lasso_joint_witness :
    let a : Fin 2 → Vec 2 := ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
    let f : Fin 2 → Vec 2 → ℝ := fun i x ↦ (1 / 2) * ⟪a i, x⟫_ℝ ^ 2
    let g : Fin 2 → Vec 2 → ℝ := fun _ x ↦ (1 / 2) * ‖x‖ ^ 2
    let h : Fin 2 → Vec 2 → ℝ := ![fun x ↦ -(x 0), fun x ↦ ‖x‖ - 1]
    let P₁ : Measure (Finset (Fin 2)) := niceSamplingMeasure 2 1
    let P₂ : Measure (Finset (Fin 2)) := niceSamplingMeasure 2 1
    let zeta := objSamplingVec P₁; let xi := constrSamplingVec (m := 2)
    IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₂ ∧ IsOptimalSol Set.univ f g h 0 0 ∧
      HasBoundedObjGrad Set.univ f g 0 0 (10 / 3) ∧
      HasStrongConvexSubgradOn Set.univ (3 / 2) (objFun f g) ∧
      HasBoundedConstrSubgrad Set.univ h (fun _ ↦ 1) ∧ HasHolderianGrowth Set.univ h 4 1 ∧
      IsUnbiasedObjSample P₁ zeta ∧ IsPositiveConstrSample P₂ xi 1 := by
  intro a f g h P₁ P₂ zeta xi
  have hf0 : f 0 = fun z : Vec 2 ↦ (1 / 2) * (z 0) ^ 2 + 0 * (z 1) ^ 2 := by
    ext z; simp [f, a, vec2_inner_eq]
  have hf1 : f 1 = fun z : Vec 2 ↦ 0 * (z 0) ^ 2 + (1 / 2) * (z 1) ^ 2 := by
    ext z; simp [f, a, vec2_inner_eq]
  have hg_eq : ∀ i : Fin 2, g i = fun z : Vec 2 ↦ (1 / 2) * (z 0) ^ 2 + (1 / 2) * (z 1) ^ 2 :=
    fun _ ↦ by ext z; simp [g, vec2_norm_sq]; ring
  have hF_eq : objFun f g = fun z : Vec 2 ↦ (3 / 4) * (z 0) ^ 2 + (3 / 4) * (z 1) ^ 2 := by
    ext z; rw [objFun_apply, Fin.sum_univ_two, hf0, hf1, hg_eq 0]; dsimp only; ring
  have hopt : IsOptimalSol Set.univ f g h 0 0 := by
    rw [isOptimalSol_iff, mem_feasibleSet_iff]
    refine ⟨⟨trivial, fun j ↦ by fin_cases j <;> simp [h]⟩, ?_, fun z _ ↦ by rw [hF_eq]; positivity⟩
    rw [hF_eq]; simp
  have hbObj : HasBoundedObjGrad Set.univ f g 0 0 (10 / 3) := by
    rw [hasBoundedObjGrad_def]; refine ⟨le_rfl, by norm_num, fun z _ df dg hdf hdg ↦ ?_⟩
    have hdf0 := hdf 0; rw [hf0, vec2_hilbertSubdiff_diagQuad (by norm_num) le_rfl z,
      Set.mem_singleton_iff] at hdf0
    have hdf1 := hdf 1; rw [hf1, vec2_hilbertSubdiff_diagQuad le_rfl (by norm_num) z,
      Set.mem_singleton_iff] at hdf1
    have hdg0 := hdg 0; rw [hg_eq 0, vec2_hilbertSubdiff_diagQuad (by norm_num) (by norm_num) z,
      Set.mem_singleton_iff] at hdg0
    have hdg1 := hdg 1; rw [hg_eq 1, vec2_hilbertSubdiff_diagQuad (by norm_num) (by norm_num) z,
      Set.mem_singleton_iff] at hdg1
    rw [Fin.sum_univ_two, hdf0, hdf1, hdg0, hdg1, vec2_norm_sq, vec2_norm_sq, hF_eq]
    simp only [Fin.isValue, PiLp.add_apply, vec2_s00, vec2_s01, vec2_s10, vec2_s11]
    linarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  have hsc : HasStrongConvexSubgradOn Set.univ (3 / 2) (objFun f g) := by
    rw [hasStrongConvexSubgradOn_def]; refine ⟨by norm_num, fun z _ y _ s hs ↦ ?_⟩
    rw [hF_eq, vec2_hilbertSubdiff_diagQuad (by norm_num) (by norm_num) z,
      Set.mem_singleton_iff] at hs
    rw [hF_eq, hs, vec2_inner_eq, vec2_norm_sq]
    simp only [Fin.isValue, PiLp.add_apply, PiLp.sub_apply, vec2_s00, vec2_s01, vec2_s10, vec2_s11]
    linarith [sq_nonneg (y 0 - z 0), sq_nonneg (y 1 - z 1)]
  have hbConstr : HasBoundedConstrSubgrad Set.univ h (fun _ ↦ 1) := by
    rw [hasBoundedConstrSubgrad_def]; intro j; fin_cases j
    · refine ⟨zero_lt_one, ?_⟩
      have hlip : LipschitzWith 1 (h 0) := LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [Real.dist_eq, dist_eq_norm]; simp only [h, Fin.isValue, Matrix.cons_val_zero,
          NNReal.coe_one, one_mul]
        rw [show |-(x 0) - -(y 0)| = ‖(x - y) 0‖ by
          rw [Real.norm_eq_abs, PiLp.sub_apply, ← abs_neg]; ring_nf]
        exact PiLp.norm_apply_le (x - y) 0
      simpa using Optimization.hasBoundedSubgradOn_of_lipschitzWith hlip Set.univ
    · refine ⟨zero_lt_one, ?_⟩
      have hlip : LipschitzWith 1 (h 1) := LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [Real.dist_eq, dist_eq_norm]; simp only [h, Fin.isValue, Matrix.cons_val_one,
          NNReal.coe_one, one_mul]
        simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le x y
      simpa using Optimization.hasBoundedSubgradOn_of_lipschitzWith hlip Set.univ
  have hgrowth : HasHolderianGrowth Set.univ h 4 1 := by
    rw [hasHolderianGrowth_def]; refine ⟨by norm_num, le_rfl, fun y _ ↦ ?_⟩
    let yplus : Vec 2 := EuclideanSpace.single 0 (max 0 (y 0)) + EuclideanSpace.single 1 (y 1)
    have hyplus0 : 0 ≤ yplus 0 := by simp [yplus]
    have hyplus_norm_le : ‖yplus‖ ≤ ‖y‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), vec2_norm_sq, vec2_norm_sq]
      simp only [yplus, Fin.isValue, PiLp.add_apply, vec2_s00, vec2_s01, vec2_s10, vec2_s11]
      rcases le_or_gt (y 0) 0 with hy0 | hy0
      · rw [max_eq_left hy0]; nlinarith [sq_nonneg (y 0)]
      · rw [max_eq_right hy0.le]; linarith
    let w : Vec 2 := if ‖yplus‖ ≤ 1 then yplus else ‖yplus‖⁻¹ • yplus
    have hwX : w ∈ feasibleSet Set.univ h := by
      rw [mem_feasibleSet_iff]; refine ⟨trivial, fun j ↦ ?_⟩
      by_cases hn : ‖yplus‖ ≤ 1
      · have hw_eq : w = yplus := ite_eq_left_iff.mpr fun hc ↦ (hc hn).elim
        fin_cases j <;> simp [h, hw_eq, hyplus0, hn]
      · push Not at hn
        have hw_eq : w = ‖yplus‖⁻¹ • yplus := ite_eq_right_iff.mpr fun hc ↦ (hn.not_ge hc).elim
        have hwnorm : ‖w‖ = 1 := by
          rw [hw_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            inv_mul_cancel₀ (by positivity)]
        fin_cases j
        · change -(w 0) ≤ 0; rw [hw_eq, PiLp.smul_apply, smul_eq_mul]
          nlinarith [inv_nonneg.mpr (norm_nonneg yplus)]
        · simp [h, hwnorm]
    have hd1 : ‖y - yplus‖ ≤ max 0 (maxConstr h y) := by
      have hsq : ‖y - yplus‖ ^ 2 = (max 0 (-(y 0))) ^ 2 := by
        rw [vec2_norm_sq]; simp only [yplus, Fin.isValue, PiLp.sub_apply, PiLp.add_apply,
          vec2_s00, vec2_s01, vec2_s10, vec2_s11]
        rcases le_or_gt (y 0) 0 with hy0 | hy0
        · rw [max_eq_left hy0, max_eq_right (by linarith)]; ring
        · rw [max_eq_right hy0.le, max_eq_left (by linarith)]; ring
      rw [(sq_eq_sq₀ (norm_nonneg _) (le_max_left 0 _)).mp hsq]
      exact max_le_max_left 0 (by simpa [h] using le_maxConstr h y 0)
    have hd2 : ‖yplus - w‖ ≤ max 0 (maxConstr h y) := by
      by_cases hn : ‖yplus‖ ≤ 1
      · rw [show w = yplus from ite_eq_left_iff.mpr fun hc ↦ (hc hn).elim, sub_self, norm_zero]
        exact le_max_left 0 _
      · push Not at hn
        have hw_eq : w = ‖yplus‖⁻¹ • yplus := ite_eq_right_iff.mpr fun hc ↦ (hn.not_ge hc).elim
        calc ‖yplus - w‖ = ‖(1 - ‖yplus‖⁻¹) • yplus‖ := by rw [hw_eq, sub_smul, one_smul]
          _ = ‖yplus‖ - 1 := by
              rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hn.le)),
                sub_mul, one_mul, inv_mul_cancel₀ (by positivity)]
          _ ≤ ‖y‖ - 1 := by linarith
          _ ≤ max 0 (maxConstr h y) :=
              le_trans (by simpa [h] using le_maxConstr h y 1) (le_max_right 0 _)
    have hinf_le : Metric.infDist y (feasibleSet Set.univ h) ≤ 2 * max 0 (maxConstr h y) :=
      le_trans (Metric.infDist_le_dist_of_mem hwX)
        (by rw [dist_eq_norm, show y - w = (y - yplus) + (yplus - w) by abel]
            exact le_trans (norm_add_le _ _) (by linarith))
    rw [show (2 : ℝ) * 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    nlinarith [Metric.infDist_nonneg (x := y) (s := feasibleSet Set.univ h),
      le_max_left (0 : ℝ) (maxConstr h y)]
  have hS : (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide
  have hcard : ({{0}, {1}} : Finset (Finset (Fin 2))).card = 2 := by decide
  have hP₁_prob : IsProbabilityMeasure P₁ := by
    constructor; dsimp only [P₁]; rw [niceSamplingMeasure_def, hS, Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, hcard]; exact ENNReal.div_self (by norm_num) (by norm_num)
  have hsum_P₁ : ∀ φ : Finset (Fin 2) → ℝ,
      ∑ I : Finset (Fin 2), P₁.real {I} * φ I = (1 / 2) * φ {0} + (1 / 2) * φ {1} := fun φ ↦ by
    have hite : ∀ I : Finset (Fin 2), P₁.real {I} * φ I =
        if I ∈ ({{0}, {1}} : Finset (Finset (Fin 2))) then (1 / 2) * φ I else 0 := fun I ↦ by
      dsimp only [P₁]; rw [niceSamplingMeasure_def, hS, Measure.real_def,
        Measure.uniformOfFinset_apply_singleton, hcard]; split_ifs <;> norm_num
    simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter]; exact Finset.sum_pair (by decide)
  have hp_inc : ∀ i : Fin 2, subsetInclusionProb P₁ i = 1 / 2 := fun i ↦ by
    rw [subsetInclusionProb_def, Finset.sum_filter]
    have h1 := hsum_P₁ (fun I ↦ if i ∈ I then 1 else 0)
    simp only [mul_boole] at h1; rw [h1]; fin_cases i <;> norm_num [Finset.mem_singleton]
  have hvObj : IsUnbiasedObjSample P₁ zeta := by
    rw [isUnbiasedObjSample_def]; refine ⟨fun I i ↦ ?_, fun i ↦ ?_⟩
    · dsimp only [zeta]; rw [objSamplingVec_def, hp_inc i]; split_ifs <;> norm_num
    · rw [MeasureTheory.integral_fintype Integrable.of_finite]
      simp only [smul_eq_mul, hsum_P₁, zeta, objSamplingVec_def, hp_inc]
      fin_cases i <;> norm_num [Finset.mem_singleton]
  have hvConstr : IsPositiveConstrSample P₂ xi 1 := by
    rw [isPositiveConstrSample_def]; refine ⟨fun I j ↦ ?_, fun j ↦ ?_⟩
    · dsimp only [xi]; rw [constrSamplingVec_def]; split_ifs <;> norm_num
    · change 0 < ∫ ω, xi ω j ∂P₁; rw [MeasureTheory.integral_fintype Integrable.of_finite]
      simp only [smul_eq_mul, hsum_P₁, xi, constrSamplingVec_def]
      fin_cases j <;> norm_num [Finset.mem_singleton]
  exact ⟨hP₁_prob, hP₁_prob, hopt, hbObj, hsc, hbConstr, hgrowth, hvObj, hvConstr⟩
end
end Papers.arxiv_2401_10616
