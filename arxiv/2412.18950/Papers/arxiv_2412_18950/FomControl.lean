module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tobias Breiten, Shubhaditya Burela, and
Philipp Schulze, "Optimal control for a class of linear transport-dominated systems via the
shifted proper orthogonal decomposition", arXiv:2412.18950 (arXiv:2412.18950v1, 2024-12-25),
https://arxiv.org/abs/2412.18950v1. Original paper copyright (c) 2024 Tobias Breiten,
Shubhaditya Burela, and Philipp Schulze, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors or licensor is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal

import PaperLib.Optimization.Control.MaximumPrinciple.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Trapezoidal Spatial Quadrature and Semi-Discrete Full-Order Optimal Control

Formalization of the trapezoidal spatial weighting matrix and semi-discrete full-order model (FOM)
optimal control system of Section 1 of Breiten, Burela, and Schulze (`arXiv:2412.18950v1`):

1. **Trapezoidal spatial weighting matrix (`trapezoidWeightVec`, `trapezoidWeightMatrix`)**:
   symmetry, positive definiteness, `Cᵀ * C` diagonal formula, Euclidean norm-squared identity, and
   bridge to `intervalIntegral.compositeTrapezoidal`.
2. **Semi-discrete FOM optimal control (`IsFomStateSol`, `fomCost`, `IsFomAdjointSol`,
   `fomReducedGrad`, `IsFomOptimalitySystem`)**: Duhamel ODE existence and uniqueness, adjoint
   sensitivity, exact quadratic expansion, directional derivative, first-order necessity
   equivalence, global convex sufficiency, optimal control and trajectory uniqueness, and a
   concrete non-degenerate `Fin 2` witness.

## Main declarations

- Trapezoidal spatial quadrature: `trapezoidWeightVec`, `trapezoidWeightMatrix`,
  `isSymm_trapezoidWeightMatrix`, `posDef_trapezoidWeightMatrix`,
  `transpose_mul_trapezoidWeightMatrix`, `dotProduct_trapezoidWeightMatrix_mulVec`,
  `dotProduct_trapezoidWeightMatrix_eq_compositeTrapezoidal`.
- Semi-discrete FOM optimality: `IsFomStateSol`, `fomCost`, `IsFomAdjointSol`, `fomReducedGrad`,
  `IsFomOptimalitySystem`, `fomStateSol_eqOn_of_u_eq`, `exists_fomStateSol`,
  `exists_fomAdjointSol`, `fom_adjoint_sensitivity_eq`, `fomCost_quadratic_expansion`,
  `hasDerivAt_fomCost`, `fom_first_order_necessity_iff`, `isFomOptimalitySystem_of_isMin_fomCost`,
  `fomCost_le_of_isFomOptimalitySystem`, `fomCost_eq_optimal_iff`,
  `exists_nontrivial_fin2_fomOptimalitySystem`.

## Source correspondence

`arXiv:2412.18950v1` (`template.tex`):
- Line 219 (`C = \mathrm{diag}(...)`): `trapezoidWeightVec`,
  `trapezoidWeightMatrix`, `isSymm_trapezoidWeightMatrix`,
  `posDef_trapezoidWeightMatrix`,
  `transpose_mul_trapezoidWeightMatrix`,
  `dotProduct_trapezoidWeightMatrix_mulVec`,
  `dotProduct_trapezoidWeightMatrix_eq_compositeTrapezoidal`.
- Eqs. `(4)`–`(6e)` (`\label{eq_def:FOM_discrete}`–`\label{eq_def:OC_FOM_5}`):
  `IsFomStateSol`, `fomCost`, `IsFomAdjointSol`,
  `fomReducedGrad`, `IsFomOptimalitySystem`,
  `fomStateSol_eqOn_of_u_eq`, `exists_fomStateSol`,
  `exists_fomAdjointSol`, `fom_adjoint_sensitivity_eq`,
  `fomCost_quadratic_expansion`, `hasDerivAt_fomCost`,
  `fom_first_order_necessity_iff`,
  `isFomOptimalitySystem_of_isMin_fomCost`,
  `fomCost_le_of_isFomOptimalitySystem`, `fomCost_eq_optimal_iff`,
  `exists_nontrivial_fin2_fomOptimalitySystem`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set
open scoped Matrix

namespace Papers.arxiv_2412_18950

/-! ### 0. Shared integration, continuity, and calculus helpers -/

private lemma continuousOn_eq_zero_of_Ioo {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    {a b : ℝ} (hab : a < b) (hcont : ContinuousOn f (Icc a b))
    (hIoo : ∀ t ∈ Ioo a b, f t = 0) : ∀ t ∈ Icc a b, f t = 0 := by
  have hcl : closure (Ioo a b) = Icc a b := closure_Ioo hab.ne
  intro t ht
  have himg := (hcl.symm ▸ hcont).image_closure ⟨t, hcl.symm ▸ ht, rfl⟩
  have hsub : f '' Ioo a b ⊆ {(0 : E)} := fun _ ⟨s, hs, hsq⟩ ↦ hsq ▸ hIoo s hs
  exact Set.mem_singleton_iff.mp
    (((isClosed_singleton (x := (0 : E))).closure_eq ▸ closure_mono hsub) himg)

private lemma subinterval_pos_of_continuousOn_ne {f : ℝ → ℝ} {a b t : ℝ}
    (ht : t ∈ Ioo a b) (hcont : ContinuousOn f (Icc a b)) (hpos : 0 < f t) :
    ∃ c d : ℝ, c < d ∧ Ioo c d ⊆ Ioo a b ∧ ∀ y ∈ Ioo c d, 0 < f y := by
  obtain ⟨r, _, hr⟩ := Metric.continuousAt_iff.mp
    ((hcont t (Ioo_subset_Icc_self ht)).continuousAt (Icc_mem_nhds ht.1 ht.2)) (f t / 2)
    (half_pos hpos)
  refine ⟨max a (t - r / 2), min b (t + r / 2),
    lt_trans (max_lt ht.1 (by linarith)) (lt_min ht.2 (by linarith)),
    fun y hy ↦ ⟨(le_max_left _ _).trans_lt hy.1, hy.2.trans_le (min_le_left _ _)⟩,
    fun y hy ↦ ?_⟩
  have hdiff := @hr y (by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1, le_max_right a (t - r / 2)],
      by linarith [hy.2, min_le_right b (t + r / 2)]⟩)
  rw [Real.dist_eq, abs_lt] at hdiff; linarith

private lemma zero_on_Icc_of_nonneg_integral_eq_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hnn : ∀ t ∈ Icc a b, 0 ≤ f t)
    (hint : ∫ t in a..b, f t = 0) : ∀ t ∈ Icc a b, f t = 0 := by
  refine continuousOn_eq_zero_of_Ioo hab hcont fun t ht ↦ ?_; by_contra hne
  obtain ⟨c, d, hcd, hsub, hpos_on⟩ := subinterval_pos_of_continuousOn_ne ht hcont
    (lt_of_le_of_ne (hnn t (Ioo_subset_Icc_self ht)) (Ne.symm hne))
  have hnonneg_ae : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (uIoc a b)] f := by
    rw [uIoc_of_le hab.le]
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ hnn y (Ioc_subset_Icc_self hy)
  have hint_pos : 0 < ∫ y in a..b, f y := by
    rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hnonneg_ae
      (hcont.intervalIntegrable_of_Icc hab.le)]
    exact ⟨hab, ((Measure.measure_Ioo_pos volume).mpr hcd).trans_le (measure_mono fun y hy ↦
      ⟨Function.mem_support.mpr (hpos_on y hy).ne', Ioo_subset_Ioc_self (hsub hy)⟩)⟩
  linarith

private lemma hasDerivAt_quad_zero (c₀ c₁ c₂ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c₀ + s * c₁ + s ^ 2 * c₂) c₁ 0 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ c₀ + s * c₁) c₁ 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const c₁).const_add c₀
  have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * c₂) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const c₂
  simpa using h1.fun_add h2

/-! ### 1. Trapezoidal Spatial Weighting Matrix -/

section TrapezoidalWeighting

/-- Trapezoidal spatial quadrature weight vector on `m` uniform grid nodes with spacing `dx`. -/
noncomputable def trapezoidWeightVec (m : ℕ) (dx : ℝ) : Fin m → ℝ :=
  fun i ↦ if (i : ℕ) = 0 ∨ (i : ℕ) + 1 = m then Real.sqrt dx / Real.sqrt 2 else Real.sqrt dx

/-- Definitional unfolding of `trapezoidWeightVec`. -/
theorem trapezoidWeightVec_def (m : ℕ) (dx : ℝ) :
    trapezoidWeightVec m dx =
      fun i : Fin m ↦ if (i : ℕ) = 0 ∨ (i : ℕ) + 1 = m then
        Real.sqrt dx / Real.sqrt 2 else Real.sqrt dx := by ext i; rw [trapezoidWeightVec]

@[simp, grind =]
lemma trapezoidWeightVec_apply (m : ℕ) (dx : ℝ) (i : Fin m) :
    trapezoidWeightVec m dx i =
      if (i : ℕ) = 0 ∨ (i : ℕ) + 1 = m then Real.sqrt dx / Real.sqrt 2 else Real.sqrt dx := by
  rw [trapezoidWeightVec]

/-- Diagonal spatial quadrature weighting matrix `C` on `m` uniform grid nodes. -/
noncomputable def trapezoidWeightMatrix (m : ℕ) (dx : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (trapezoidWeightVec m dx)

/-- Definitional unfolding of `trapezoidWeightMatrix`. -/
theorem trapezoidWeightMatrix_def (m : ℕ) (dx : ℝ) :
    trapezoidWeightMatrix m dx = Matrix.diagonal (trapezoidWeightVec m dx) := by
  rw [trapezoidWeightMatrix]

@[simp, grind =]
lemma trapezoidWeightMatrix_apply (m : ℕ) (dx : ℝ) (i j : Fin m) :
    trapezoidWeightMatrix m dx i j = if i = j then trapezoidWeightVec m dx i else 0 := by
  rw [trapezoidWeightMatrix_def, Matrix.diagonal_apply]

/-- The trapezoidal spatial weighting matrix `C` is symmetric for all `m` and `dx`. -/
theorem isSymm_trapezoidWeightMatrix (m : ℕ) (dx : ℝ) : (trapezoidWeightMatrix m dx).IsSymm := by
  rw [trapezoidWeightMatrix_def, Matrix.IsSymm, Matrix.diagonal_transpose]

/-- Positive definiteness of `trapezoidWeightMatrix` for `0 < dx` (in particular for `2 ≤ m`). -/
theorem posDef_trapezoidWeightMatrix {m : ℕ} {dx : ℝ} (hdx : 0 < dx) :
    (trapezoidWeightMatrix m dx).PosDef := by
  rw [trapezoidWeightMatrix_def, Matrix.posDef_diagonal_iff]
  intro i; rw [trapezoidWeightVec_apply]; split_ifs
  · exact div_pos (Real.sqrt_pos.mpr hdx) (by positivity)
  · exact Real.sqrt_pos.mpr hdx

/-- Exact formula for `Cᵀ * C` when `0 ≤ dx`. -/
theorem transpose_mul_trapezoidWeightMatrix (m : ℕ) {dx : ℝ} (hdx : 0 ≤ dx) :
    (trapezoidWeightMatrix m dx)ᵀ * trapezoidWeightMatrix m dx =
      Matrix.diagonal (fun i : Fin m ↦ if (i : ℕ) = 0 ∨ (i : ℕ) + 1 = m then dx / 2 else dx) := by
  rw [trapezoidWeightMatrix_def, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  congr 1 with i; rw [trapezoidWeightVec_apply]; split_ifs
  · rw [div_mul_div_comm, Real.mul_self_sqrt hdx, Real.mul_self_sqrt (by norm_num)]
  · exact Real.mul_self_sqrt hdx

/-- **Trapezoidal Euclidean norm-squared identity** for `v : Fin (n + 2) → ℝ` and `0 ≤ dx`. -/
theorem dotProduct_trapezoidWeightMatrix_mulVec (n : ℕ) {dx : ℝ} (hdx : 0 ≤ dx)
    (v : Fin (n + 2) → ℝ) :
    dotProduct (trapezoidWeightMatrix (n + 2) dx *ᵥ v) (trapezoidWeightMatrix (n + 2) dx *ᵥ v) =
      dx / 2 * (v 0 ^ 2 + v (Fin.last (n + 1)) ^ 2) +
        dx * ∑ i : Fin n, v i.succ.castSucc ^ 2 := by
  have hmul : ∀ i : Fin (n + 2),
      (trapezoidWeightMatrix (n + 2) dx *ᵥ v) i = trapezoidWeightVec (n + 2) dx i * v i := by
    intro i; rw [trapezoidWeightMatrix_def, Matrix.mulVec_diagonal]
  simp only [dotProduct, hmul]
  have hsq : ∀ i : Fin (n + 2),
      trapezoidWeightVec (n + 2) dx i * v i * (trapezoidWeightVec (n + 2) dx i * v i) =
        (if (i : ℕ) = 0 ∨ (i : ℕ) + 1 = n + 2 then dx / 2 else dx) * v i ^ 2 := by
    intro i; rw [trapezoidWeightVec_apply]; split_ifs
    · calc (Real.sqrt dx / Real.sqrt 2 * v i) * (Real.sqrt dx / Real.sqrt 2 * v i)
          = (Real.sqrt dx / Real.sqrt 2) ^ 2 * v i ^ 2 := by ring
        _ = (dx / 2) * v i ^ 2 := by rw [div_pow, Real.sq_sqrt hdx, Real.sq_sqrt (by norm_num)]
    · calc (Real.sqrt dx * v i) * (Real.sqrt dx * v i) = (Real.sqrt dx) ^ 2 * v i ^ 2 := by ring
        _ = dx * v i ^ 2 := by rw [Real.sq_sqrt hdx]
  simp_rw [hsq]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h0 : ((0 : Fin (n + 2)) : ℕ) = 0 ∨ ((0 : Fin (n + 2)) : ℕ) + 1 = n + 2 := Or.inl rfl
  have hlast : (((Fin.last n).succ : Fin (n + 2)) : ℕ) = 0 ∨
      (((Fin.last n).succ : Fin (n + 2)) : ℕ) + 1 = n + 2 := Or.inr (by simp)
  have hint : ∀ i : Fin n, ¬(((i.castSucc.succ : Fin (n + 2)) : ℕ) = 0 ∨
      ((i.castSucc.succ : Fin (n + 2)) : ℕ) + 1 = n + 2) := fun i h ↦ by
    rcases h with h | h
    · simp at h
    · simp [Fin.val_castSucc] at h; omega
  simp only [h0, hlast, ite_true]
  have hsum : ∑ i : Fin n, (if ((i.castSucc.succ : Fin (n + 2)) : ℕ) = 0 ∨
      ((i.castSucc.succ : Fin (n + 2)) : ℕ) + 1 = n + 2 then dx / 2 else dx) *
      v i.castSucc.succ ^ 2 = dx * ∑ i : Fin n, v i.succ.castSucc ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [hint i, ite_false]; rfl
  rw [hsum, show (Fin.last n).succ = Fin.last (n + 1) from rfl]; ring

/-- **Composite trapezoidal quadrature bridge** to `intervalIntegral.compositeTrapezoidal`. -/
theorem dotProduct_trapezoidWeightMatrix_eq_compositeTrapezoidal (g : ℝ → ℝ) (n : ℕ)
    {dx : ℝ} (hdx : 0 ≤ dx) :
    dotProduct
      (trapezoidWeightMatrix (n + 2) dx *ᵥ fun k : Fin (n + 2) ↦ g ((k : ℝ) * dx))
      (trapezoidWeightMatrix (n + 2) dx *ᵥ fun k : Fin (n + 2) ↦ g ((k : ℝ) * dx)) =
      intervalIntegral.compositeTrapezoidal (fun x ↦ g x ^ 2) 0 ((n + 1 : ℝ) * dx) (n + 1) := by
  rw [dotProduct_trapezoidWeightMatrix_mulVec n hdx,
    intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico _ _ _ (Nat.succ_ne_zero n)]
  have hstep : intervalIntegral.trapezoidalStep 0 ((n + 1 : ℝ) * dx) (n + 1) = dx := by
    rw [intervalIntegral.trapezoidalStep_def, sub_zero, Nat.cast_succ]
    field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
  have hsum : ∑ k ∈ Finset.Ico 1 (n + 1),
      g (intervalIntegral.trapezoidalNode 0 ((n + 1 : ℝ) * dx) (n + 1) k) ^ 2 =
      ∑ i : Fin n, g (((i.succ.castSucc : Fin (n + 2)) : ℝ) * dx) ^ 2 := by
    symm
    refine Finset.sum_bij (fun (i : Fin n) _ ↦ (i : ℕ) + 1)
      (fun i _ ↦ Finset.mem_Ico.mpr ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.succ_lt_succ i.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h))
      (fun k hk ↦ ⟨⟨k - 1, by obtain ⟨hk1, hkn⟩ := Finset.mem_Ico.mp hk; omega⟩,
        Finset.mem_univ _, by obtain ⟨hk1, _⟩ := Finset.mem_Ico.mp hk; dsimp; omega⟩)
      (fun i _ ↦ ?_)
    rw [intervalIntegral.trapezoidalNode_def, hstep, zero_add]; simp [Fin.val_castSucc]
  rw [hstep, hsum]
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, zero_mul, Fin.val_last,
    Nat.cast_add, Nat.cast_one]
  ring

end TrapezoidalWeighting

/-! ### 2. Semi-Discrete Full-Order Model (FOM) Optimal Control -/

section SemiDiscreteFom

/-- Semi-discrete FOM state trajectory `q'(t) = A *ᵥ q t + B *ᵥ u t`, `q 0 = q₀`. -/
def IsFomStateSol {m n_c : Type*} [Fintype m] [Fintype n_c]
    (A : Matrix m m ℝ) (B : Matrix m n_c ℝ) (q₀ : m → ℝ) (t_f : ℝ)
    (q : ℝ → m → ℝ) (u : ℝ → n_c → ℝ) : Prop :=
  q 0 = q₀ ∧ ContinuousOn q (Icc 0 t_f) ∧ ContinuousOn u (Icc 0 t_f) ∧
    ∀ t ∈ Icc 0 t_f, HasDerivAt q (A *ᵥ q t + B *ᵥ u t) t

/-- Definitional characterization of `IsFomStateSol`. -/
theorem isFomStateSol_def {m n_c : Type*} [Fintype m] [Fintype n_c]
    (A : Matrix m m ℝ) (B : Matrix m n_c ℝ) (q₀ : m → ℝ) (t_f : ℝ)
    (q : ℝ → m → ℝ) (u : ℝ → n_c → ℝ) :
    IsFomStateSol A B q₀ t_f q u =
      (q 0 = q₀ ∧ ContinuousOn q (Icc 0 t_f) ∧ ContinuousOn u (Icc 0 t_f) ∧
        ∀ t ∈ Icc 0 t_f, HasDerivAt q (A *ᵥ q t + B *ᵥ u t) t) := by rw [IsFomStateSol]

@[simp, grind =]
lemma isFomStateSol_iff {m n_c : Type*} [Fintype m] [Fintype n_c]
    {A : Matrix m m ℝ} {B : Matrix m n_c ℝ} {q₀ : m → ℝ} {t_f : ℝ}
    {q : ℝ → m → ℝ} {u : ℝ → n_c → ℝ} :
    IsFomStateSol A B q₀ t_f q u ↔
      q 0 = q₀ ∧ ContinuousOn q (Icc 0 t_f) ∧ ContinuousOn u (Icc 0 t_f) ∧
        ∀ t ∈ Icc 0 t_f, HasDerivAt q (A *ᵥ q t + B *ᵥ u t) t := by rw [IsFomStateSol]

/-- Adding two semi-discrete FOM state solutions yields a solution for the summed data. -/
theorem IsFomStateSol.add {m n_c : Type*} [Fintype m] [Fintype n_c]
    {A : Matrix m m ℝ} {B : Matrix m n_c ℝ} {q₀ q₀' : m → ℝ} {t_f : ℝ}
    {q q' : ℝ → m → ℝ} {u u' : ℝ → n_c → ℝ}
    (hq : IsFomStateSol A B q₀ t_f q u) (hq' : IsFomStateSol A B q₀' t_f q' u') :
    IsFomStateSol A B (q₀ + q₀') t_f (q + q') (u + u') := by
  rw [isFomStateSol_iff] at hq hq' ⊢
  refine ⟨by simp [hq.1, hq'.1], hq.2.1.add hq'.2.1, hq.2.2.1.add hq'.2.2.1, fun t ht ↦ ?_⟩
  simpa only [Pi.add_apply, Matrix.mulVec_add, add_add_add_comm] using
    (hq.2.2.2 t ht).add (hq'.2.2.2 t ht)

/-- Scaling a semi-discrete FOM state solution scales its initial state and control. -/
theorem IsFomStateSol.smul {m n_c : Type*} [Fintype m] [Fintype n_c]
    {A : Matrix m m ℝ} {B : Matrix m n_c ℝ} {q₀ : m → ℝ} {t_f : ℝ}
    {q : ℝ → m → ℝ} {u : ℝ → n_c → ℝ}
    (hq : IsFomStateSol A B q₀ t_f q u) (s : ℝ) :
    IsFomStateSol A B (s • q₀) t_f (s • q) (s • u) := by
  rw [isFomStateSol_iff] at hq ⊢
  refine ⟨by simp [hq.1], hq.2.1.const_smul s, hq.2.2.1.const_smul s, fun t ht ↦ ?_⟩
  simpa only [Pi.smul_apply, Matrix.mulVec_smul, smul_add] using (hq.2.2.2 t ht).const_smul s

/-- Subtracting two semi-discrete FOM state solutions yields a homogeneous perturbation. -/
theorem IsFomStateSol.sub {m n_c : Type*} [Fintype m] [Fintype n_c]
    {A : Matrix m m ℝ} {B : Matrix m n_c ℝ} {q₀ : m → ℝ} {t_f : ℝ}
    {q q' : ℝ → m → ℝ} {u u' : ℝ → n_c → ℝ}
    (hq' : IsFomStateSol A B q₀ t_f q' u') (hq : IsFomStateSol A B q₀ t_f q u) :
    IsFomStateSol A B 0 t_f (q' - q) (u' - u) := by
  rw [isFomStateSol_iff] at hq hq' ⊢
  refine ⟨by simp [hq'.1, hq.1], hq'.2.1.sub hq.2.1, hq'.2.2.1.sub hq.2.2.1, fun t ht ↦ ?_⟩
  convert (hq'.2.2.2 t ht).sub (hq.2.2.2 t ht) using 1
  simp only [Pi.sub_apply, Matrix.mulVec_sub]; abel

/-- Semi-discrete quadratic FOM cost functional. -/
noncomputable def fomCost {m n_c p : Type*} [Fintype m] [Fintype n_c] [Fintype p]
    (C : Matrix p m ℝ) (q_d : ℝ → m → ℝ) (μ t_f : ℝ)
    (q : ℝ → m → ℝ) (u : ℝ → n_c → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..t_f,
    (dotProduct (C *ᵥ (q t - q_d t)) (C *ᵥ (q t - q_d t)) + μ * dotProduct (u t) (u t))

/-- Definitional unfolding of `fomCost`. -/
theorem fomCost_def {m n_c p : Type*} [Fintype m] [Fintype n_c] [Fintype p]
    (C : Matrix p m ℝ) (q_d : ℝ → m → ℝ) (μ t_f : ℝ) (q : ℝ → m → ℝ) (u : ℝ → n_c → ℝ) :
    fomCost C q_d μ t_f q u = (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..t_f,
      (dotProduct (C *ᵥ (q t - q_d t)) (C *ᵥ (q t - q_d t)) + μ * dotProduct (u t) (u t)) := by
  rw [fomCost]

@[simp, grind =]
lemma fomCost_apply {m n_c p : Type*} [Fintype m] [Fintype n_c] [Fintype p]
    (C : Matrix p m ℝ) (q_d : ℝ → m → ℝ) (μ t_f : ℝ) (q : ℝ → m → ℝ) (u : ℝ → n_c → ℝ) :
    fomCost C q_d μ t_f q u = (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..t_f,
      (dotProduct (C *ᵥ (q t - q_d t)) (C *ᵥ (q t - q_d t)) + μ * dotProduct (u t) (u t)) := by
  rw [fomCost]

private lemma dotProduct_self_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ dotProduct v v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

private lemma dotProduct_self_eq_zero_iff {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    dotProduct v v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by simp [h]⟩
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    mul_self_nonneg (v j)).mp h i (Finset.mem_univ i))

/-- Nonnegativity of `fomCost` when `0 ≤ t_f` and `0 ≤ μ`. -/
theorem fomCost_nonneg {m n_c p : Type*} [Fintype m] [Fintype n_c] [Fintype p]
    (C : Matrix p m ℝ) (q_d : ℝ → m → ℝ) {μ t_f : ℝ} (htf : 0 ≤ t_f) (hμ : 0 ≤ μ)
    (q : ℝ → m → ℝ) (u : ℝ → n_c → ℝ) : 0 ≤ fomCost C q_d μ t_f q u := by
  rw [fomCost_apply]
  exact mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg htf fun t _ ↦
    add_nonneg (dotProduct_self_nonneg _) (mul_nonneg hμ (dotProduct_self_nonneg _)))

/-- Semi-discrete FOM backward adjoint trajectory
`p_adj'(t) = -(Aᵀ *ᵥ p_adj t + (Cᵀ * C) *ᵥ (q t - q_d t))`, `p_adj t_f = 0`. -/
def IsFomAdjointSol {m p : Type*} [Fintype m] [Fintype p]
    (A : Matrix m m ℝ) (C : Matrix p m ℝ) (q_d : ℝ → m → ℝ) (t_f : ℝ)
    (q p_adj : ℝ → m → ℝ) : Prop :=
  p_adj t_f = 0 ∧ ContinuousOn p_adj (Icc 0 t_f) ∧
    ∀ t ∈ Icc 0 t_f, HasDerivAt p_adj (-(Aᵀ *ᵥ p_adj t + (Cᵀ * C) *ᵥ (q t - q_d t))) t

/-- Definitional characterization of `IsFomAdjointSol`. -/
theorem isFomAdjointSol_def {m p : Type*} [Fintype m] [Fintype p]
    (A : Matrix m m ℝ) (C : Matrix p m ℝ) (q_d : ℝ → m → ℝ) (t_f : ℝ) (q p_adj : ℝ → m → ℝ) :
    IsFomAdjointSol A C q_d t_f q p_adj =
      (p_adj t_f = 0 ∧ ContinuousOn p_adj (Icc 0 t_f) ∧
        ∀ t ∈ Icc 0 t_f, HasDerivAt p_adj (-(Aᵀ *ᵥ p_adj t + (Cᵀ * C) *ᵥ (q t - q_d t))) t) := by
  rw [IsFomAdjointSol]

@[simp, grind =]
lemma isFomAdjointSol_iff {m p : Type*} [Fintype m] [Fintype p]
    {A : Matrix m m ℝ} {C : Matrix p m ℝ} {q_d : ℝ → m → ℝ} {t_f : ℝ} {q p_adj : ℝ → m → ℝ} :
    IsFomAdjointSol A C q_d t_f q p_adj ↔
      p_adj t_f = 0 ∧ ContinuousOn p_adj (Icc 0 t_f) ∧
        ∀ t ∈ Icc 0 t_f, HasDerivAt p_adj (-(Aᵀ *ᵥ p_adj t + (Cᵀ * C) *ᵥ (q t - q_d t))) t := by
  rw [IsFomAdjointSol]

/-- Reduced gradient `μ • u t + Bᵀ *ᵥ p_adj t` for the semi-discrete FOM problem. -/
def fomReducedGrad {m n_c : Type*} [Fintype m]
    (B : Matrix m n_c ℝ) (μ : ℝ) (u : ℝ → n_c → ℝ) (p_adj : ℝ → m → ℝ) (t : ℝ) : n_c → ℝ :=
  μ • u t + Bᵀ *ᵥ p_adj t

/-- Definitional unfolding of `fomReducedGrad`. -/
theorem fomReducedGrad_def {m n_c : Type*} [Fintype m]
    (B : Matrix m n_c ℝ) (μ : ℝ) (u : ℝ → n_c → ℝ) (p_adj : ℝ → m → ℝ) :
    fomReducedGrad B μ u p_adj = fun t ↦ μ • u t + Bᵀ *ᵥ p_adj t := by ext t; rw [fomReducedGrad]

@[simp, grind =]
lemma fomReducedGrad_apply {m n_c : Type*} [Fintype m]
    (B : Matrix m n_c ℝ) (μ : ℝ) (u : ℝ → n_c → ℝ) (p_adj : ℝ → m → ℝ) (t : ℝ) :
    fomReducedGrad B μ u p_adj t = μ • u t + Bᵀ *ᵥ p_adj t := by rw [fomReducedGrad]

/-- Semi-discrete FOM first-order optimality system (`OC_FOM`). -/
def IsFomOptimalitySystem {m n_c p : Type*} [Fintype m] [Fintype n_c] [Fintype p]
    (A : Matrix m m ℝ) (B : Matrix m n_c ℝ) (C : Matrix p m ℝ)
    (q₀ : m → ℝ) (q_d : ℝ → m → ℝ) (μ t_f : ℝ) (q p_adj : ℝ → m → ℝ) (u : ℝ → n_c → ℝ) : Prop :=
  IsFomStateSol A B q₀ t_f q u ∧ IsFomAdjointSol A C q_d t_f q p_adj ∧
    ∀ t ∈ Icc 0 t_f, fomReducedGrad B μ u p_adj t = 0

/-- Definitional unfolding of `IsFomOptimalitySystem`. -/
theorem isFomOptimalitySystem_def {m n_c p : Type*} [Fintype m] [Fintype n_c] [Fintype p]
    (A : Matrix m m ℝ) (B : Matrix m n_c ℝ) (C : Matrix p m ℝ)
    (q₀ : m → ℝ) (q_d : ℝ → m → ℝ) (μ t_f : ℝ) (q p_adj : ℝ → m → ℝ) (u : ℝ → n_c → ℝ) :
    IsFomOptimalitySystem A B C q₀ q_d μ t_f q p_adj u =
      (IsFomStateSol A B q₀ t_f q u ∧ IsFomAdjointSol A C q_d t_f q p_adj ∧
        ∀ t ∈ Icc 0 t_f, fomReducedGrad B μ u p_adj t = 0) := by rw [IsFomOptimalitySystem]

@[simp, grind =]
lemma isFomOptimalitySystem_iff {m n_c p : Type*} [Fintype m] [Fintype n_c] [Fintype p]
    {A : Matrix m m ℝ} {B : Matrix m n_c ℝ} {C : Matrix p m ℝ}
    {q₀ : m → ℝ} {q_d : ℝ → m → ℝ} {μ t_f : ℝ} {q p_adj : ℝ → m → ℝ} {u : ℝ → n_c → ℝ} :
    IsFomOptimalitySystem A B C q₀ q_d μ t_f q p_adj u ↔
      IsFomStateSol A B q₀ t_f q u ∧ IsFomAdjointSol A C q_d t_f q p_adj ∧
        ∀ t ∈ Icc 0 t_f, fomReducedGrad B μ u p_adj t = 0 := by rw [IsFomOptimalitySystem]

private noncomputable def matrixToEndCLM {m : Type*} [Fintype m] (M : Matrix m m ℝ) :
    (m → ℝ) →L[ℝ] (m → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ M *ᵥ v
      map_add' := Matrix.mulVec_add M
      map_smul' := fun r v ↦ Matrix.mulVec_smul M r v }

private lemma exp_smul_add_neg_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (L : E →L[ℝ] E) (t : ℝ) :
    NormedSpace.exp (t • L) * NormedSpace.exp ((-t) • L) = 1 := by
  have hcomm : Commute (t • L) ((-t) • L) := ((Commute.refl L).smul_left t).smul_right (-t)
  rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm
      ((NormedSpace.expSeries_radius_eq_top ℝ (E →L[ℝ] E)).symm ▸ edist_lt_top _ _)
      ((NormedSpace.expSeries_radius_eq_top ℝ (E →L[ℝ] E)).symm ▸ edist_lt_top _ _),
    ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]

private lemma exists_linear_ode_sol {m : Type*} [Fintype m]
    (M : Matrix m m ℝ) {t_f : ℝ} (htf : 0 ≤ t_f) (x₀ : m → ℝ)
    {f : ℝ → m → ℝ} (hf_cont : ContinuousOn f (Icc 0 t_f)) :
    ∃ x : ℝ → m → ℝ, x 0 = x₀ ∧ ContinuousOn x (Icc 0 t_f) ∧
      ∀ t ∈ Icc 0 t_f, HasDerivAt x (M *ᵥ x t + f t) t := by
  let M_clm := matrixToEndCLM M
  let f_ext : ℝ → m → ℝ := fun t ↦ f (max 0 (min t t_f))
  have hf_ext_cont : Continuous f_ext :=
    hf_cont.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
      fun t ↦ ⟨le_max_left _ _, max_le htf (min_le_right _ _)⟩
  let g : ℝ → m → ℝ := fun t ↦ NormedSpace.exp ((-t) • M_clm) (f_ext t)
  have hexp_neg : Continuous (fun t : ℝ ↦ NormedSpace.exp ((-t) • M_clm)) :=
    (differentiable_exp_smul_const ℝ M_clm).continuous.comp continuous_neg
  have hg_cont : Continuous g := hexp_neg.clm_apply hf_ext_cont
  let G : ℝ → m → ℝ := fun t ↦ x₀ + ∫ s in (0 : ℝ)..t, g s
  let x : ℝ → m → ℝ := fun t ↦ NormedSpace.exp (t • M_clm) (G t)
  refine ⟨x, by simp [x, G], ?_, fun t ht ↦ ?_⟩
  · exact ((differentiable_exp_smul_const ℝ M_clm).continuous.clm_apply
      (continuous_const.add (intervalIntegral.continuous_primitive
        (fun a b ↦ hg_cont.intervalIntegrable a b) 0))).continuousOn
  · have hF := hasDerivAt_exp_smul_const' M_clm t
    have hG : HasDerivAt G (g t) t := by
      have hint := intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
        (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
      simpa [G] using hint.const_add x₀
    have hx_deriv := hF.clm_apply hG
    have h_eq1 : (M_clm * NormedSpace.exp (t • M_clm)) (G t) = M *ᵥ x t := rfl
    have h_eq2 : NormedSpace.exp (t • M_clm) (g t) = f t := by
      change (NormedSpace.exp (t • M_clm) * NormedSpace.exp ((-t) • M_clm)) (f_ext t) = f t
      rw [exp_smul_add_neg_smul M_clm t, one_apply_eq_self]
      dsimp only [f_ext]; rw [min_eq_left ht.2, max_eq_right ht.1]
    rwa [h_eq1, h_eq2] at hx_deriv

private lemma continuousOn_mulVec {m n : Type*} [Fintype n]
    (M : Matrix m n ℝ) {x : ℝ → n → ℝ} {s : Set ℝ} (hx : ContinuousOn x s) :
    ContinuousOn (fun t ↦ M *ᵥ x t) s := by
  refine continuousOn_pi.mpr fun i ↦ ?_; simp only [Matrix.mulVec, dotProduct]
  exact continuousOn_finsetSum _ fun j _ ↦ continuousOn_const.mul ((continuousOn_pi.mp hx) j)

private lemma continuousOn_dotProduct {m : Type*} [Fintype m]
    {x y : ℝ → m → ℝ} {s : Set ℝ} (hx : ContinuousOn x s) (hy : ContinuousOn y s) :
    ContinuousOn (fun t ↦ dotProduct (x t) (y t)) s := by
  simp only [dotProduct]
  exact continuousOn_finsetSum _ fun i _ ↦
    ((continuousOn_pi.mp hx) i).mul ((continuousOn_pi.mp hy) i)

/-- **Uniqueness of FOM state trajectories** on `[0, t_f]`. -/
theorem fomStateSol_eqOn_of_u_eq {m n_c : Type*} [Fintype m] [Fintype n_c]
    {A : Matrix m m ℝ} {B : Matrix m n_c ℝ} {q₀ : m → ℝ} {t_f : ℝ}
    {q q' : ℝ → m → ℝ} {u u' : ℝ → n_c → ℝ}
    (hq : IsFomStateSol A B q₀ t_f q u) (hq' : IsFomStateSol A B q₀ t_f q' u')
    (hu : ∀ t ∈ Icc 0 t_f, u' t = u t) : ∀ t ∈ Icc 0 t_f, q' t = q t := by
  let A_clm := matrixToEndCLM A; let δq := q' - q
  obtain ⟨hδ0, hδ_cont, -, hδ_deriv⟩ := isFomStateSol_iff.mp (hq'.sub hq)
  let γ : ℝ → m → ℝ := fun t ↦ NormedSpace.exp ((-t) • A_clm) (δq t)
  have hγ_cont : ContinuousOn γ (Icc 0 t_f) :=
    ((differentiable_exp_smul_const ℝ A_clm).continuous.comp continuous_neg).continuousOn.clm_apply
      hδ_cont
  have hγ_deriv : ∀ t ∈ Icc 0 t_f, HasDerivAt γ 0 t := fun t ht ↦ by
    have hE : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • A_clm))
        (-(NormedSpace.exp ((-t) • A_clm) * A_clm)) t := by
      have h := (hasDerivAt_exp_smul_const A_clm (-t)).scomp t (hasDerivAt_neg t)
      convert h using 1; · ext s; simp [neg_smul]
      · simp [neg_smul]
    have hd_t : HasDerivAt δq (A *ᵥ δq t) t := by
      have h := hδ_deriv t ht
      rw [show (u' - u) t = 0 from sub_eq_zero.mpr (hu t ht), Matrix.mulVec_zero, add_zero] at h
      exact h
    convert hE.clm_apply hd_t using 1
    change 0 = -(NormedSpace.exp ((-t) • A_clm) (A *ᵥ δq t)) +
      (NormedSpace.exp ((-t) • A_clm)) (A *ᵥ δq t)
    abel
  intro t ht
  have hzero : ∫ s in (0 : ℝ)..t, (0 : m → ℝ) = γ t - γ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := ∅)
      (hγ_cont.mono (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2))
      (fun s hs ↦ hγ_deriv s ⟨(min_eq_left ht.1 ▸ hs.1.1.le),
        (max_eq_right ht.1 ▸ hs.1.2.le).trans ht.2⟩)
      intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hzero
  have hγ0 : γ 0 = 0 := by dsimp only [γ, δq]; rw [hδ0, map_zero]
  have hγt : γ t = 0 := by rw [hγ0, sub_zero] at hzero; exact hzero.symm
  have hδt : δq t = 0 := by
    have h1 : (NormedSpace.exp (t • A_clm) * NormedSpace.exp ((-t) • A_clm)) (δq t) =
        NormedSpace.exp (t • A_clm) (γ t) := rfl
    rw [exp_smul_add_neg_smul A_clm t, one_apply_eq_self, hγt, map_zero] at h1; exact h1
  exact sub_eq_zero.mp hδt

/-- **Existence of FOM state trajectories** for continuous controls on `[0, t_f]`. -/
theorem exists_fomStateSol {m n_c : Type*} [Fintype m] [Fintype n_c]
    (A : Matrix m m ℝ) (B : Matrix m n_c ℝ) (q₀ : m → ℝ) {t_f : ℝ} (htf : 0 ≤ t_f)
    {u : ℝ → n_c → ℝ} (hu : ContinuousOn u (Icc 0 t_f)) :
    ∃ q : ℝ → m → ℝ, IsFomStateSol A B q₀ t_f q u := by
  obtain ⟨q, hq0, hq_cont, hq_deriv⟩ :=
    exists_linear_ode_sol A htf q₀ (continuousOn_mulVec B hu)
  exact ⟨q, isFomStateSol_iff.mpr ⟨hq0, hq_cont, hu, hq_deriv⟩⟩

/-- **Existence of FOM adjoint trajectories** for continuous `q, q_d` on `[0, t_f]`. -/
theorem exists_fomAdjointSol {m p : Type*} [Fintype m] [Fintype p]
    (A : Matrix m m ℝ) (C : Matrix p m ℝ) {q q_d : ℝ → m → ℝ} {t_f : ℝ} (htf : 0 ≤ t_f)
    (hq : ContinuousOn q (Icc 0 t_f)) (hq_d : ContinuousOn q_d (Icc 0 t_f)) :
    ∃ p_adj : ℝ → m → ℝ, IsFomAdjointSol A C q_d t_f q p_adj := by
  let f_rev : ℝ → m → ℝ := fun s ↦ (Cᵀ * C) *ᵥ (q (t_f - s) - q_d (t_f - s))
  have hf_rev_cont : ContinuousOn f_rev (Icc 0 t_f) :=
    continuousOn_mulVec (Cᵀ * C)
      ((hq.sub hq_d).comp (continuous_const.sub continuous_id).continuousOn
        fun s hs ↦ ⟨sub_nonneg.mpr hs.2, sub_le_self t_f hs.1⟩)
  obtain ⟨r, hr0, hr_cont, hr_deriv⟩ := exists_linear_ode_sol Aᵀ htf 0 hf_rev_cont
  refine ⟨fun t ↦ r (t_f - t), isFomAdjointSol_iff.mpr ⟨by simp [hr0],
    hr_cont.comp (continuous_const.sub continuous_id).continuousOn
      fun t ht ↦ ⟨sub_nonneg.mpr ht.2, sub_le_self t_f ht.1⟩, fun t ht ↦ ?_⟩⟩
  have hd_sub : HasDerivAt (fun s : ℝ ↦ t_f - s) (-1) t :=
    ((hasDerivAt_id' t).const_sub t_f).congr_deriv (by simp)
  have hcomp := (hr_deriv (t_f - t) ⟨sub_nonneg.mpr ht.2, sub_le_self t_f ht.1⟩).scomp t hd_sub
  refine hcomp.congr_deriv ?_
  simp only [f_rev, sub_sub_cancel, neg_smul, one_smul]

/-- **FOM adjoint sensitivity identity**:
`∫ t in 0..t_f, dotProduct (C *ᵥ (q t - q_d t)) (C *ᵥ δq t) =
  ∫ t in 0..t_f, dotProduct (Bᵀ *ᵥ p_adj t) (δu t)`. -/
theorem fom_adjoint_sensitivity_eq {m n_c p : Type*} [Fintype m] [Fintype n_c] [Fintype p]
    {A : Matrix m m ℝ} {B : Matrix m n_c ℝ} {C : Matrix p m ℝ}
    {q q_d p_adj δq : ℝ → m → ℝ} {δu : ℝ → n_c → ℝ} {t_f : ℝ}
    (htf : 0 ≤ t_f) (hq_cont : ContinuousOn q (Icc 0 t_f)) (hqd_cont : ContinuousOn q_d (Icc 0 t_f))
    (hδq : IsFomStateSol A B 0 t_f δq δu) (hpadj : IsFomAdjointSol A C q_d t_f q p_adj) :
    ∫ t in (0 : ℝ)..t_f, dotProduct (C *ᵥ (q t - q_d t)) (C *ᵥ δq t) =
      ∫ t in (0 : ℝ)..t_f, dotProduct (Bᵀ *ᵥ p_adj t) (δu t) := by
  obtain ⟨hδq0, hδq_cont, hδu_cont, hδq_deriv⟩ := isFomStateSol_iff.mp hδq
  obtain ⟨hpadj_tf, hpadj_cont, hpadj_deriv⟩ := isFomAdjointSol_iff.mp hpadj
  let γ : ℝ → ℝ := fun t ↦ dotProduct (p_adj t) (δq t)
  have hγ_deriv : ∀ t ∈ uIcc 0 t_f, HasDerivAt γ
      (dotProduct (-(Aᵀ *ᵥ p_adj t + (Cᵀ * C) *ᵥ (q t - q_d t))) (δq t) +
        dotProduct (p_adj t) (A *ᵥ δq t + B *ᵥ δu t)) t := fun t ht ↦ by
    rw [uIcc_of_le htf] at ht
    have hsum : HasDerivAt (fun s ↦ ∑ i : m, p_adj s i * δq s i)
        (∑ i : m, (-(Aᵀ *ᵥ p_adj t + (Cᵀ * C) *ᵥ (q t - q_d t)) i * δq t i +
          p_adj t i * (A *ᵥ δq t + B *ᵥ δu t) i)) t :=
      HasDerivAt.fun_sum fun i _ ↦
        (((hasDerivAt_pi.mp (hpadj_deriv t ht)) i).fun_mul
          ((hasDerivAt_pi.mp (hδq_deriv t ht)) i)).congr_deriv (by simp only [Pi.neg_apply])
    exact hsum.congr_deriv (by simp [dotProduct, Finset.sum_add_distrib])
  have hqd_sub : ContinuousOn (fun t ↦ q t - q_d t) (Icc 0 t_f) :=
    (hq_cont.sub hqd_cont).congr (fun _ _ ↦ rfl)
  have hint_deriv : IntervalIntegrable
      (fun t ↦ dotProduct (-(Aᵀ *ᵥ p_adj t + (Cᵀ * C) *ᵥ (q t - q_d t))) (δq t) +
        dotProduct (p_adj t) (A *ᵥ δq t + B *ᵥ δu t)) volume 0 t_f :=
    ContinuousOn.intervalIntegrable_of_Icc (μ := volume) htf
      ((continuousOn_dotProduct ((continuousOn_mulVec Aᵀ hpadj_cont).add
        (continuousOn_mulVec (Cᵀ * C) hqd_sub)).neg hδq_cont).add
        (continuousOn_dotProduct hpadj_cont
          ((continuousOn_mulVec A hδq_cont).add (continuousOn_mulVec B hδu_cont))))
  have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt hγ_deriv hint_deriv
  rw [show γ t_f = 0 by simp [γ, hpadj_tf], show γ 0 = 0 by simp [γ, hδq0], sub_zero] at hibp
  have hcongr : ∫ t in (0 : ℝ)..t_f,
      (dotProduct (-(Aᵀ *ᵥ p_adj t + (Cᵀ * C) *ᵥ (q t - q_d t))) (δq t) +
        dotProduct (p_adj t) (A *ᵥ δq t + B *ᵥ δu t)) =
      ∫ t in (0 : ℝ)..t_f,
        (dotProduct (Bᵀ *ᵥ p_adj t) (δu t) - dotProduct (C *ᵥ (q t - q_d t)) (C *ᵥ δq t)) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hA : dotProduct (p_adj t) (A *ᵥ δq t) = dotProduct (Aᵀ *ᵥ p_adj t) (δq t) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    have hB : dotProduct (p_adj t) (B *ᵥ δu t) = dotProduct (Bᵀ *ᵥ p_adj t) (δu t) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    have hC : dotProduct ((Cᵀ * C) *ᵥ (q t - q_d t)) (δq t) =
        dotProduct (C *ᵥ (q t - q_d t)) (C *ᵥ δq t) := by
      rw [← Matrix.mulVec_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, Matrix.transpose_transpose, dotProduct_comm]
    rw [neg_dotProduct, add_dotProduct, dotProduct_add, hA, hB, hC]; ring
  rw [hcongr, intervalIntegral.integral_sub
    (continuousOn_dotProduct (continuousOn_mulVec Bᵀ hpadj_cont) hδu_cont
      |>.intervalIntegrable_of_Icc (μ := volume) htf)
    (continuousOn_dotProduct (continuousOn_mulVec C hqd_sub)
      (continuousOn_mulVec C hδq_cont) |>.intervalIntegrable_of_Icc (μ := volume) htf)] at hibp
  linarith

/-- **Exact quadratic expansion of `fomCost`** along `(δq, δu)`. -/
theorem fomCost_quadratic_expansion {m n_c p : Type*} [Fintype m] [Fintype n_c] [Fintype p]
    {A : Matrix m m ℝ} {B : Matrix m n_c ℝ} {C : Matrix p m ℝ}
    {q q_d p_adj δq : ℝ → m → ℝ} {u δu : ℝ → n_c → ℝ} {μ t_f : ℝ}
    (htf : 0 ≤ t_f)
    (hq_cont : ContinuousOn q (Icc 0 t_f)) (hqd_cont : ContinuousOn q_d (Icc 0 t_f))
    (hu_cont : ContinuousOn u (Icc 0 t_f))
    (hδq : IsFomStateSol A B 0 t_f δq δu) (hpadj : IsFomAdjointSol A C q_d t_f q p_adj) :
    fomCost C q_d μ t_f (q + δq) (u + δu) =
      fomCost C q_d μ t_f q u +
        (∫ t in (0 : ℝ)..t_f, dotProduct (fomReducedGrad B μ u p_adj t) (δu t)) +
        (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..t_f,
          (dotProduct (C *ᵥ δq t) (C *ᵥ δq t) + μ * dotProduct (δu t) (δu t)) := by
  have hδq' := isFomStateSol_iff.mp hδq; have hpadj' := isFomAdjointSol_iff.mp hpadj
  have h_adj := fom_adjoint_sensitivity_eq htf hq_cont hqd_cont hδq hpadj
  have hqd_sub : ContinuousOn (fun t ↦ q t - q_d t) (Icc 0 t_f) :=
    (hq_cont.sub hqd_cont).congr (fun _ _ ↦ rfl)
  have hu_smul : ContinuousOn (fun t ↦ μ • u t) (Icc 0 t_f) :=
    (hu_cont.const_smul μ).congr (fun _ _ ↦ rfl)
  have h_q_base := (continuousOn_dotProduct (continuousOn_mulVec C hqd_sub)
    (continuousOn_mulVec C hqd_sub)).intervalIntegrable_of_Icc (μ := volume) htf
  have h_u_base := ((continuousOn_dotProduct hu_cont hu_cont).const_mul μ).intervalIntegrable_of_Icc
    (μ := volume) htf
  have h_cross_q := (continuousOn_dotProduct (continuousOn_mulVec C hqd_sub)
    (continuousOn_mulVec C hδq'.2.1)).intervalIntegrable_of_Icc (μ := volume) htf
  have h_u_du := (continuousOn_dotProduct hu_smul hδq'.2.2.1).intervalIntegrable_of_Icc
    (μ := volume) htf
  have h_B_du := (continuousOn_dotProduct (continuousOn_mulVec Bᵀ hpadj'.2.1)
    hδq'.2.2.1).intervalIntegrable_of_Icc (μ := volume) htf
  have h_δq_int := (continuousOn_dotProduct (continuousOn_mulVec C hδq'.2.1)
    (continuousOn_mulVec C hδq'.2.1)).intervalIntegrable_of_Icc (μ := volume) htf
  have h_δu_int := ((continuousOn_dotProduct hδq'.2.2.1 hδq'.2.2.1).const_mul
    μ).intervalIntegrable_of_Icc (μ := volume) htf
  have hpt : ∀ t : ℝ,
      dotProduct (C *ᵥ ((q + δq) t - q_d t)) (C *ᵥ ((q + δq) t - q_d t)) +
          μ * dotProduct ((u + δu) t) ((u + δu) t) =
        (dotProduct (C *ᵥ (q t - q_d t)) (C *ᵥ (q t - q_d t)) + μ * dotProduct (u t) (u t)) +
          2 * (dotProduct (C *ᵥ (q t - q_d t)) (C *ᵥ δq t) + dotProduct (μ • u t) (δu t)) +
          (dotProduct (C *ᵥ δq t) (C *ᵥ δq t) + μ * dotProduct (δu t) (δu t)) := fun t ↦ by
    have hC_eq : C *ᵥ ((q + δq) t - q_d t) = C *ᵥ (q t - q_d t) + C *ᵥ δq t := by
      simp only [Pi.add_apply, add_sub_right_comm, Matrix.mulVec_add]
    rw [hC_eq, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_comm (C *ᵥ δq t), Pi.add_apply, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_comm (δu t) (u t), smul_dotProduct, smul_eq_mul]; ring
  rw [fomCost_apply, fomCost_apply, intervalIntegral.integral_congr (fun t _ ↦ hpt t),
    intervalIntegral.integral_add ((h_q_base.add h_u_base).add ((h_cross_q.add h_u_du).const_mul 2))
      (h_δq_int.add h_δu_int),
    intervalIntegral.integral_add (h_q_base.add h_u_base) ((h_cross_q.add h_u_du).const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add h_cross_q h_u_du, h_adj,
    show (∫ t in (0 : ℝ)..t_f, dotProduct (fomReducedGrad B μ u p_adj t) (δu t)) =
      (∫ t in (0 : ℝ)..t_f, dotProduct (μ • u t) (δu t)) +
        ∫ t in (0 : ℝ)..t_f, dotProduct (Bᵀ *ᵥ p_adj t) (δu t) by
      rw [← intervalIntegral.integral_add h_u_du h_B_du]
      exact intervalIntegral.integral_congr fun t _ ↦ by
        simp only [fomReducedGrad_apply, add_dotProduct]]
  ring

/-- **Directional derivative of `fomCost`** at `s = 0` along `(δq, δu)`. -/
theorem hasDerivAt_fomCost {m n_c p : Type*} [Fintype m] [Fintype n_c] [Fintype p]
    {A : Matrix m m ℝ} {B : Matrix m n_c ℝ} {C : Matrix p m ℝ}
    {q q_d p_adj δq : ℝ → m → ℝ} {u δu : ℝ → n_c → ℝ} {μ t_f : ℝ}
    (htf : 0 ≤ t_f)
    (hq_cont : ContinuousOn q (Icc 0 t_f)) (hqd_cont : ContinuousOn q_d (Icc 0 t_f))
    (hu_cont : ContinuousOn u (Icc 0 t_f))
    (hδq : IsFomStateSol A B 0 t_f δq δu) (hpadj : IsFomAdjointSol A C q_d t_f q p_adj) :
    HasDerivAt (fun s : ℝ ↦ fomCost C q_d μ t_f (q + s • δq) (u + s • δu))
      (∫ t in (0 : ℝ)..t_f, dotProduct (fomReducedGrad B μ u p_adj t) (δu t)) 0 := by
  let c₀ := fomCost C q_d μ t_f q u
  let c₁ := ∫ t in (0 : ℝ)..t_f, dotProduct (fomReducedGrad B μ u p_adj t) (δu t)
  let c₂ := (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..t_f,
    (dotProduct (C *ᵥ δq t) (C *ᵥ δq t) + μ * dotProduct (δu t) (δu t))
  have hquad : (fun s : ℝ ↦ fomCost C q_d μ t_f (q + s • δq) (u + s • δu)) =
      fun s : ℝ ↦ c₀ + s * c₁ + s ^ 2 * c₂ := by
    ext s
    have hsmul := hδq.smul s; rw [smul_zero] at hsmul
    have h1 : (∫ t in (0 : ℝ)..t_f, dotProduct (fomReducedGrad B μ u p_adj t) ((s • δu) t)) =
        s * c₁ := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by
        simp only [Pi.smul_apply, dotProduct_smul, smul_eq_mul]
    have h2 : (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..t_f,
          (dotProduct (C *ᵥ (s • δq) t) (C *ᵥ (s • δq) t) +
            μ * dotProduct ((s • δu) t) ((s • δu) t)) = s ^ 2 * c₂ := by
      have hint : ∫ t in (0 : ℝ)..t_f,
            (dotProduct (C *ᵥ (s • δq) t) (C *ᵥ (s • δq) t) +
              μ * dotProduct ((s • δu) t) ((s • δu) t)) =
          s ^ 2 * ∫ t in (0 : ℝ)..t_f,
            (dotProduct (C *ᵥ δq t) (C *ᵥ δq t) + μ * dotProduct (δu t) (δu t)) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun t _ ↦ by
          simp only [Pi.smul_apply, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
            smul_eq_mul]; ring
      dsimp only [c₂]; rw [hint]; ring
    rw [fomCost_quadratic_expansion htf hq_cont hqd_cont hu_cont hsmul hpadj, h1, h2]
  rw [hquad]; exact hasDerivAt_quad_zero c₀ c₁ c₂

/-- **First-order necessity equivalence for the FOM** (`0 < t_f`). -/
theorem fom_first_order_necessity_iff {m n_c : Type*} [Fintype m] [Fintype n_c]
    (B : Matrix m n_c ℝ) (μ : ℝ) {t_f : ℝ} (htf : 0 < t_f)
    {u : ℝ → n_c → ℝ} {p_adj : ℝ → m → ℝ}
    (hu : ContinuousOn u (Icc 0 t_f)) (hpadj : ContinuousOn p_adj (Icc 0 t_f)) :
    (∀ δu : ℝ → n_c → ℝ, ContinuousOn δu (Icc 0 t_f) →
      ∫ t in (0 : ℝ)..t_f, dotProduct (fomReducedGrad B μ u p_adj t) (δu t) = 0) ↔
      ∀ t ∈ Icc 0 t_f, fomReducedGrad B μ u p_adj t = 0 := by
  have hg_cont : ContinuousOn (fomReducedGrad B μ u p_adj) (Icc 0 t_f) :=
    (hu.const_smul μ).add (continuousOn_mulVec Bᵀ hpadj)
  refine ⟨fun h t ht ↦ ?_, fun h0 δu _ ↦ ?_⟩
  · exact (dotProduct_self_eq_zero_iff _).mp
      (zero_on_Icc_of_nonneg_integral_eq_zero htf (continuousOn_dotProduct hg_cont hg_cont)
        (fun s _ ↦ dotProduct_self_nonneg _) (h _ hg_cont) t ht)
  · trans ∫ _ in (0 : ℝ)..t_f, (0 : ℝ)
    · refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le htf.le] at ht; rw [h0 t ht, zero_dotProduct]
    · exact intervalIntegral.integral_zero

private lemma fom_grad_integral_zero {m n_c : Type*} [Fintype m] [Fintype n_c]
    {B : Matrix m n_c ℝ} {μ t_f : ℝ} (htf : 0 ≤ t_f)
    {u δu : ℝ → n_c → ℝ} {p_adj : ℝ → m → ℝ}
    (hgrad : ∀ t ∈ Icc 0 t_f, fomReducedGrad B μ u p_adj t = 0) :
    (∫ t in (0 : ℝ)..t_f, dotProduct (fomReducedGrad B μ u p_adj t) (δu t)) = 0 := by
  trans ∫ _ in (0 : ℝ)..t_f, (0 : ℝ)
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le htf] at ht; rw [hgrad t ht, zero_dotProduct]
  · exact intervalIntegral.integral_zero

/-- **First-order optimality necessity from global minimization** for the semi-discrete FOM. -/
theorem isFomOptimalitySystem_of_isMin_fomCost {m n_c p : Type*} [Fintype m] [Fintype n_c]
    [Fintype p] {A : Matrix m m ℝ} {B : Matrix m n_c ℝ} {C : Matrix p m ℝ}
    {q₀ : m → ℝ} {q_d : ℝ → m → ℝ} {μ t_f : ℝ}
    (htf : 0 < t_f) (hqd_cont : ContinuousOn q_d (Icc 0 t_f))
    {q : ℝ → m → ℝ} {u : ℝ → n_c → ℝ}
    (hq : IsFomStateSol A B q₀ t_f q u)
    (hmin : ∀ q' u', IsFomStateSol A B q₀ t_f q' u' →
      fomCost C q_d μ t_f q u ≤ fomCost C q_d μ t_f q' u') :
    ∃ p_adj : ℝ → m → ℝ, IsFomOptimalitySystem A B C q₀ q_d μ t_f q p_adj u := by
  have hq' := isFomStateSol_iff.mp hq
  obtain ⟨p_adj, hpadj⟩ := exists_fomAdjointSol A C htf.le hq'.2.1 hqd_cont
  have hpadj' := isFomAdjointSol_iff.mp hpadj
  refine ⟨p_adj, isFomOptimalitySystem_iff.mpr ⟨hq, hpadj, ?_⟩⟩
  rw [← fom_first_order_necessity_iff B μ htf hq'.2.2.1 hpadj'.2.1]
  intro δu hδu
  obtain ⟨δq, hδq⟩ := exists_fomStateSol A B 0 htf.le hδu
  have hderiv := hasDerivAt_fomCost (μ := μ) htf.le hq'.2.1 hqd_cont hq'.2.2.1 hδq hpadj
  have hloc : IsLocalMin (fun s : ℝ ↦ fomCost C q_d μ t_f (q + s • δq) (u + s • δu)) 0 :=
    Filter.Eventually.of_forall fun s ↦ by
      simpa using hmin (q + s • δq) (u + s • δu) (by simpa using hq.add (hδq.smul s))
  exact hloc.hasDerivAt_eq_zero hderiv

/-- **Global convex sufficiency** for the semi-discrete FOM (`0 ≤ t_f`, `0 ≤ μ`). -/
theorem fomCost_le_of_isFomOptimalitySystem {m n_c p : Type*} [Fintype m] [Fintype n_c]
    [Fintype p] {A : Matrix m m ℝ} {B : Matrix m n_c ℝ} {C : Matrix p m ℝ}
    {q₀ : m → ℝ} {q_d : ℝ → m → ℝ} {μ t_f : ℝ}
    (htf : 0 ≤ t_f) (hμ : 0 ≤ μ) (hqd_cont : ContinuousOn q_d (Icc 0 t_f))
    {q p_adj q' : ℝ → m → ℝ} {u u' : ℝ → n_c → ℝ}
    (hopt : IsFomOptimalitySystem A B C q₀ q_d μ t_f q p_adj u)
    (hq' : IsFomStateSol A B q₀ t_f q' u') :
    fomCost C q_d μ t_f q u ≤ fomCost C q_d μ t_f q' u' := by
  obtain ⟨hq, hpadj, hgrad⟩ := isFomOptimalitySystem_iff.mp hopt
  have hq_st := isFomStateSol_iff.mp hq
  have hexp := fomCost_quadratic_expansion htf (μ := μ) hq_st.2.1 hqd_cont hq_st.2.2.1
    (hq'.sub hq) hpadj
  have hgrad0 := fom_grad_integral_zero htf (δu := u' - u) hgrad
  rw [show q + (q' - q) = q' by abel, show u + (u' - u) = u' by abel, hgrad0, add_zero] at hexp
  rw [hexp]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg htf
    fun t _ ↦ add_nonneg (dotProduct_self_nonneg _) (mul_nonneg hμ (dotProduct_self_nonneg _))))

/-- **Global uniqueness of FOM optimal controls and trajectories** (`0 < t_f`, `0 < μ`). -/
theorem fomCost_eq_optimal_iff {m n_c p : Type*} [Fintype m] [Fintype n_c] [Fintype p]
    {A : Matrix m m ℝ} {B : Matrix m n_c ℝ} {C : Matrix p m ℝ}
    {q₀ : m → ℝ} {q_d : ℝ → m → ℝ} {μ t_f : ℝ}
    (htf : 0 < t_f) (hμ : 0 < μ) (hqd_cont : ContinuousOn q_d (Icc 0 t_f))
    {q p_adj q' : ℝ → m → ℝ} {u u' : ℝ → n_c → ℝ}
    (hopt : IsFomOptimalitySystem A B C q₀ q_d μ t_f q p_adj u)
    (hq' : IsFomStateSol A B q₀ t_f q' u') :
    fomCost C q_d μ t_f q' u' = fomCost C q_d μ t_f q u ↔
      (∀ t ∈ Icc 0 t_f, u' t = u t) ∧ (∀ t ∈ Icc 0 t_f, q' t = q t) := by
  obtain ⟨hq, hpadj, hgrad⟩ := isFomOptimalitySystem_iff.mp hopt
  have hq_st := isFomStateSol_iff.mp hq
  refine ⟨fun heq ↦ ?_, fun ⟨hu_eq, hq_eq⟩ ↦ ?_⟩
  · have hδ := hq'.sub hq; have hδ_st := isFomStateSol_iff.mp hδ
    have hexp := fomCost_quadratic_expansion htf.le (μ := μ) hq_st.2.1 hqd_cont hq_st.2.2.1
      hδ hpadj
    have hgrad0 := fom_grad_integral_zero htf.le (δu := u' - u) hgrad
    rw [show q + (q' - q) = q' by abel, show u + (u' - u) = u' by abel, hgrad0, add_zero] at hexp
    have hhalf : (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..t_f,
        (dotProduct (C *ᵥ (q' - q) t) (C *ᵥ (q' - q) t) +
          μ * dotProduct ((u' - u) t) ((u' - u) t)) = 0 := by linarith
    have hint0 : ∫ t in (0 : ℝ)..t_f,
        (dotProduct (C *ᵥ (q' - q) t) (C *ᵥ (q' - q) t) +
          μ * dotProduct ((u' - u) t) ((u' - u) t)) = 0 :=
      (mul_eq_zero.mp hhalf).resolve_left (by norm_num)
    have hzero := zero_on_Icc_of_nonneg_integral_eq_zero htf
      ((continuousOn_dotProduct (continuousOn_mulVec C hδ_st.2.1)
        (continuousOn_mulVec C hδ_st.2.1)).add
        ((continuousOn_dotProduct hδ_st.2.2.1 hδ_st.2.2.1).const_mul μ))
      (fun t _ ↦
        add_nonneg (dotProduct_self_nonneg _) (mul_nonneg hμ.le (dotProduct_self_nonneg _)))
      hint0
    have hu_eq : ∀ t ∈ Icc 0 t_f, u' t = u t := fun t ht ↦ by
      have hsum0 := hzero t ht; dsimp only [Pi.add_apply] at hsum0
      have h1 := dotProduct_self_nonneg (C *ᵥ (q' - q) t)
      have h2 := dotProduct_self_nonneg ((u' - u) t)
      have hdu0 : dotProduct ((u' - u) t) ((u' - u) t) = 0 :=
        (mul_eq_zero.mp (by nlinarith : μ * dotProduct ((u' - u) t) ((u' - u) t) = 0)).resolve_left
          hμ.ne'
      exact sub_eq_zero.mp ((dotProduct_self_eq_zero_iff _).mp hdu0)
    exact ⟨hu_eq, fomStateSol_eqOn_of_u_eq hq hq' hu_eq⟩
  · rw [fomCost_apply, fomCost_apply]; congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le htf.le] at ht; rw [hq_eq t ht, hu_eq t ht]

/-- Concrete non-degenerate `Fin 2` witness satisfying `IsFomOptimalitySystem`. -/
theorem exists_nontrivial_fin2_fomOptimalitySystem :
    ∃ (A B C : Matrix (Fin 2) (Fin 2) ℝ) (q₀ : Fin 2 → ℝ) (q_d q p_adj u : ℝ → Fin 2 → ℝ)
      (μ t_f : ℝ),
      0 < μ ∧ 0 < t_f ∧ A ≠ 0 ∧ B ≠ 0 ∧ q₀ ≠ 0 ∧ q_d 0 ≠ 0 ∧
      C = trapezoidWeightMatrix 2 2 ∧ IsFomOptimalitySystem A B C q₀ q_d μ t_f q p_adj u := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 1 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.val = 0 ∨ j.val = 1 then 1 else 0
  let C : Matrix (Fin 2) (Fin 2) ℝ := trapezoidWeightMatrix 2 2
  let q₀ : Fin 2 → ℝ := fun _ ↦ 1
  let q : ℝ → Fin 2 → ℝ := fun t i ↦
    if i.val = 0 then 1 - 2 * t + t ^ 2 / 2 + t ^ 3 / 3 else 1 - 2 * t + t ^ 2
  let p_adj : ℝ → Fin 2 → ℝ := fun t _ ↦ 1 - t
  let u : ℝ → Fin 2 → ℝ := fun t i ↦ if i.val = 0 then -(1 - t) else -2 * (1 - t)
  let q_d : ℝ → Fin 2 → ℝ := fun t i ↦ if i.val = 0 then q t 0 - 1 else q t 1 - t
  refine ⟨A, B, C, q₀, q_d, q, p_adj, u, 1, 1, zero_lt_one, zero_lt_one,
    fun h ↦ by have h01 := congr_fun (congr_fun h 0) 1; simp [A] at h01,
    fun h ↦ by have h00 := congr_fun (congr_fun h 0) 0; simp [B] at h00,
    fun h ↦ by have h0 := congr_fun h 0; simp [q₀] at h0,
    fun h ↦ by have h1 := congr_fun h 1; simp [q_d, q] at h1, rfl, ?_⟩
  have hCTC : Cᵀ * C = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have htm := transpose_mul_trapezoidWeightMatrix 2 (dx := 2) zero_le_two
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, htm]
  rw [isFomOptimalitySystem_iff, isFomStateSol_iff, isFomAdjointSol_iff]
  refine ⟨⟨by ext i; fin_cases i <;> simp [q, q₀], ?_, ?_, ?_⟩,
      ⟨by ext i; simp [p_adj], ?_, ?_⟩, ?_⟩
  · refine continuousOn_pi.mpr fun i ↦ ?_; fin_cases i
    · exact (((continuous_const.sub (continuous_const.mul continuous_id)).add
        ((continuous_id.pow 2).div_const 2)).add
        ((continuous_id.pow 3).div_const 3)).continuousOn
    · exact ((continuous_const.sub (continuous_const.mul continuous_id)).add
        (continuous_id.pow 2)).continuousOn
  · refine continuousOn_pi.mpr fun i ↦ ?_; fin_cases i
    · exact (continuous_const.sub continuous_id).neg.continuousOn
    · exact (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn
  · intro t _; refine hasDerivAt_pi.mpr fun i ↦ ?_; fin_cases i
    · have h0 : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s + s ^ 2 / 2 + s ^ 3 / 3)
          (-2 + t + t ^ 2) t :=
        (((((hasDerivAt_id' t).const_mul 2).const_sub 1).fun_add
          ((hasDerivAt_pow 2 t).div_const 2)).fun_add
          ((hasDerivAt_pow 3 t).div_const 3)).congr_deriv (by ring)
      refine h0.congr_deriv ?_; change _ = (A *ᵥ q t + B *ᵥ u t) 0
      simp [A, B, q, u, Matrix.mulVec, dotProduct]; ring
    · have h1 : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s + s ^ 2) (-2 + 2 * t) t :=
        ((((hasDerivAt_id' t).const_mul 2).const_sub 1).fun_add
          (hasDerivAt_pow 2 t)).congr_deriv (by ring)
      refine h1.congr_deriv ?_; change _ = (A *ᵥ q t + B *ᵥ u t) 1
      simp [A, B, q, u, Matrix.mulVec, dotProduct]; ring
  · exact continuousOn_pi.mpr fun _ ↦ (continuous_const.sub continuous_id).continuousOn
  · intro t _; refine hasDerivAt_pi.mpr fun i ↦ ?_
    have hp : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa only [zero_sub] using (hasDerivAt_id' t).const_sub 1
    fin_cases i
    · refine hp.congr_deriv ?_; rw [hCTC, Matrix.one_mulVec]
      change _ = -(Aᵀ *ᵥ p_adj t + (q t - q_d t)) 0
      simp [A, p_adj, q, q_d, Matrix.mulVec, dotProduct]
    · refine hp.congr_deriv ?_; rw [hCTC, Matrix.one_mulVec]
      change _ = -(Aᵀ *ᵥ p_adj t + (q t - q_d t)) 1
      simp [A, p_adj, q, q_d, Matrix.mulVec, dotProduct]
  · intro t _; ext i; fin_cases i
    · change (fomReducedGrad B 1 u p_adj t) 0 = 0
      simp [fomReducedGrad_apply, B, u, p_adj, Matrix.mulVec, dotProduct]
    · change (fomReducedGrad B 1 u p_adj t) 1 = 0
      simp [fomReducedGrad_apply, B, u, p_adj, Matrix.mulVec, dotProduct]; ring

end SemiDiscreteFom

end Papers.arxiv_2412_18950

end
