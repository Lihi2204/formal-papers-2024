module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Tyurin, Kaja Gruntkowska, Peter
   Richtárik, "Freya PAGE: First Optimal Time Complexity for Large-Scale Nonconvex Finite-Sum
   Optimization with Heterogeneous Asynchronous Computations", arXiv:2405.15545,
   https://arxiv.org/abs/2405.15545. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_15545/README.md.
-/

public import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
public import Papers.arxiv_2405_15545.CarmonPsiPhi

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Carmon–Duchi–Hinder–Sidford Nonconvex Zero-Chain Hard Function

The nonconvex zero-chain hard objective `carmonF` ($F_T$) on `EuclideanSpace ℝ (Fin T)`, its exact
gradient `carmonFGrad`, and all five analytic and zero-chain properties required for nonconvex
first-order lower bounds.

## Main declarations

* `Papers.arxiv_2405_15545.carmonF`, `Papers.arxiv_2405_15545.carmonFGrad`,
  `Papers.arxiv_2405_15545.hasFDerivAt_carmonF`,
  `Papers.arxiv_2405_15545.gradient_carmonF`: zero-chain objective $F_T$ and its Fréchet
  derivative and gradient.
* `Papers.arxiv_2405_15545.bddBelow_range_carmonF`,
  `Papers.arxiv_2405_15545.carmonF_zero_sub_inf_le` ($\Delta^0 = 12$),
  `Papers.arxiv_2405_15545.hasLipschitzGrad_carmonF` ($l_1 = 152$),
  `Papers.arxiv_2405_15545.abs_gradient_carmonF_le` ($\gamma_\infty = 23$),
  `Papers.arxiv_2405_15545.prog_gradient_carmonF_le`, and
  `Papers.arxiv_2405_15545.one_lt_norm_gradient_carmonF_of_prog_lt`.

## Source correspondence

From `neurips_2024.tex` (`arXiv:2405.15545`), Section
`\label{sec:worst_case}`:

* `\label{eq:worst_case}`: `carmonF`.
* `\label{lemma:worst_function}`: `carmonF_zero_sub_inf_le`, `hasLipschitzGrad_carmonF`,
  `abs_gradient_carmonF_le`, `prog_gradient_carmonF_le`,
  `one_lt_norm_gradient_carmonF_of_prog_lt`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2405_15545

/-! ### Carmon hard function `carmonF` and its exact gradient -/

section CarmonF

/-- The Carmon–Duchi–Hinder–Sidford nonconvex zero-chain hard function on
`EuclideanSpace ℝ (Fin T)`:
`F_T(x) = -Ψ(1) Φ(x_0) + ∑_{i=0}^{T-2} (Ψ(-x_i) Φ(-x_{i+1}) - Ψ(x_i) Φ(x_{i+1}))` for `0 < T`,
and `0` for `T = 0`. -/
def carmonF (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) : ℝ :=
  if h : 0 < T then
    -carmonPsi 1 * carmonPhi (x ⟨0, h⟩) +
      ∑ i : Fin (T - 1),
        (carmonPsi (-x ⟨i.1, by omega⟩) * carmonPhi (-x ⟨i.1 + 1, by omega⟩) -
          carmonPsi (x ⟨i.1, by omega⟩) * carmonPhi (x ⟨i.1 + 1, by omega⟩))
  else 0

/-- Defining formula for `carmonF`. -/
theorem carmonF_def (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) :
    carmonF T x =
      if h : 0 < T then
        -carmonPsi 1 * carmonPhi (x ⟨0, h⟩) +
          ∑ i : Fin (T - 1),
            (carmonPsi (-x ⟨i.1, by omega⟩) * carmonPhi (-x ⟨i.1 + 1, by omega⟩) -
              carmonPsi (x ⟨i.1, by omega⟩) * carmonPhi (x ⟨i.1 + 1, by omega⟩))
      else 0 := by rfl

/-- Explicit gradient vector of `carmonF T` at `x`. -/
def carmonFGrad (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) : EuclideanSpace ℝ (Fin T) :=
  WithLp.toLp 2 fun j : Fin T ↦
    (if j.1 = 0 then
      -carmonPsi 1 * carmonPhiDeriv (x j)
    else
      -carmonPsi (-x ⟨j.1 - 1, by omega⟩) * carmonPhiDeriv (-x j) -
        carmonPsi (x ⟨j.1 - 1, by omega⟩) * carmonPhiDeriv (x j)) +
    (if hjn : j.1 + 1 < T then
      -carmonPsiDeriv (-x j) * carmonPhi (-x ⟨j.1 + 1, hjn⟩) -
        carmonPsiDeriv (x j) * carmonPhi (x ⟨j.1 + 1, hjn⟩)
    else 0)

/-- Defining formula for `carmonFGrad`. -/
theorem carmonFGrad_def (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) :
    carmonFGrad T x =
      WithLp.toLp 2 fun j : Fin T ↦
        (if j.1 = 0 then
          -carmonPsi 1 * carmonPhiDeriv (x j)
        else
          -carmonPsi (-x ⟨j.1 - 1, by omega⟩) * carmonPhiDeriv (-x j) -
            carmonPsi (x ⟨j.1 - 1, by omega⟩) * carmonPhiDeriv (x j)) +
        (if hjn : j.1 + 1 < T then
          -carmonPsiDeriv (-x j) * carmonPhi (-x ⟨j.1 + 1, hjn⟩) -
            carmonPsiDeriv (x j) * carmonPhi (x ⟨j.1 + 1, hjn⟩)
        else 0) := by rfl

/-- Coordinatewise formula for `carmonFGrad T x`. -/
@[simp, grind =]
theorem carmonFGrad_apply (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) (j : Fin T) :
    carmonFGrad T x j =
      (if j.1 = 0 then
        -carmonPsi 1 * carmonPhiDeriv (x j)
      else
        -carmonPsi (-x ⟨j.1 - 1, by omega⟩) * carmonPhiDeriv (-x j) -
          carmonPsi (x ⟨j.1 - 1, by omega⟩) * carmonPhiDeriv (x j)) +
      (if hjn : j.1 + 1 < T then
        -carmonPsiDeriv (-x j) * carmonPhi (-x ⟨j.1 + 1, hjn⟩) -
          carmonPsiDeriv (x j) * carmonPhi (x ⟨j.1 + 1, hjn⟩)
      else 0) := by rfl

private lemma hasFDerivAt_coord_comp {T : ℕ} {g : ℝ → ℝ} {g' : ℝ}
    {x : EuclideanSpace ℝ (Fin T)} (i : Fin T) (hg : HasDerivAt g g' (x i)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin T) ↦ g (y i))
      (g' • EuclideanSpace.proj (𝕜 := ℝ) i) x :=
  hg.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

private lemma hasFDerivAt_neg_coord_comp {T : ℕ} {g : ℝ → ℝ} {g' : ℝ}
    {x : EuclideanSpace ℝ (Fin T)} (i : Fin T) (hg : HasDerivAt g g' (-x i)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin T) ↦ g (-y i))
      ((-g') • EuclideanSpace.proj (𝕜 := ℝ) i) x :=
  (hg.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.neg).congr_fderiv
    (by ext v; simp)

/-- Exact Fréchet derivative of `carmonF T` at every point `x`. -/
theorem hasFDerivAt_carmonF (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) :
    HasFDerivAt (carmonF T) (innerSL ℝ (carmonFGrad T x)) x := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · have hf : carmonF 0 = fun _ ↦ (0 : ℝ) := by ext y; simp [carmonF_def]
    have hg : carmonFGrad 0 x = 0 := by ext i; exact Fin.elim0 i
    rw [hf, hg, map_zero]
    exact hasFDerivAt_const (0 : ℝ) x
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
    have hterm0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
        -carmonPsi 1 * carmonPhi (y 0))
        ((-carmonPsi 1 * carmonPhiDeriv (x 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1)))
        x :=
      ((hasFDerivAt_coord_comp (0 : Fin (n + 1)) (hasDerivAt_carmonPhi (x 0))).const_mul
        (-carmonPsi 1)).congr_fderiv (by ext v; simp)
    have hterm : ∀ i : Fin n,
        HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
          carmonPsi (-y i.castSucc) * carmonPhi (-y i.succ) -
            carmonPsi (y i.castSucc) * carmonPhi (y i.succ))
          ((-carmonPsiDeriv (-x i.castSucc) * carmonPhi (-x i.succ) -
              carmonPsiDeriv (x i.castSucc) * carmonPhi (x i.succ)) •
              EuclideanSpace.proj (𝕜 := ℝ) i.castSucc +
            (-carmonPsi (-x i.castSucc) * carmonPhiDeriv (-x i.succ) -
              carmonPsi (x i.castSucc) * carmonPhiDeriv (x i.succ)) •
              EuclideanSpace.proj (𝕜 := ℝ) i.succ) x := by
      intro i
      have h1 := (hasFDerivAt_neg_coord_comp i.castSucc (hasDerivAt_carmonPsi (-x i.castSucc))).mul
        (hasFDerivAt_neg_coord_comp i.succ (hasDerivAt_carmonPhi (-x i.succ)))
      have h2 := (hasFDerivAt_coord_comp i.castSucc (hasDerivAt_carmonPsi (x i.castSucc))).mul
        (hasFDerivAt_coord_comp i.succ (hasDerivAt_carmonPhi (x i.succ)))
      refine (h1.sub h2).congr_fderiv ?_
      ext v
      simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
      ring
    have hall := hterm0.add (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i)
    have hfeq : carmonF (n + 1) = fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
        -carmonPsi 1 * carmonPhi (y 0) +
          ∑ i : Fin n, (carmonPsi (-y i.castSucc) * carmonPhi (-y i.succ) -
            carmonPsi (y i.castSucc) * carmonPhi (y i.succ)) := by
      ext y; rw [carmonF_def, dite_eq_left_of_eq_true (eq_true (Nat.succ_pos n))]; rfl
    rw [hfeq]
    refine hall.congr_fderiv ?_
    ext v
    simp only [innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      FunLike.coe_add, sum_apply, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
    have hinner : ∑ j : Fin (n + 1), v j * carmonFGrad (n + 1) x j =
        (∑ j : Fin (n + 1),
          (if j.1 = 0 then -carmonPsi 1 * carmonPhiDeriv (x j)
           else -carmonPsi (-x ⟨j.1 - 1, by omega⟩) * carmonPhiDeriv (-x j) -
             carmonPsi (x ⟨j.1 - 1, by omega⟩) * carmonPhiDeriv (x j)) * v j) +
        (∑ j : Fin (n + 1),
          (if hjn : j.1 + 1 < n + 1 then
            -carmonPsiDeriv (-x j) * carmonPhi (-x ⟨j.1 + 1, hjn⟩) -
              carmonPsiDeriv (x j) * carmonPhi (x ⟨j.1 + 1, hjn⟩)
           else 0) * v j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [carmonFGrad_apply]; ring
    rw [hinner, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have hlast : ¬((Fin.last n).1 + 1 < n + 1) := by simp
    simp only [Fin.val_zero, ite_true, Fin.val_succ, Nat.succ_ne_zero, ite_false,
      Nat.add_sub_cancel, Fin.val_castSucc, Nat.add_lt_add_iff_right, Fin.is_lt, dite_true,
      hlast, dite_false, zero_mul, add_zero]
    have hcast : ∀ i : Fin n, (⟨i.1, by omega⟩ : Fin (n + 1)) = i.castSucc := fun _ ↦ rfl
    have hsucc : ∀ i : Fin n, (⟨i.1 + 1, by omega⟩ : Fin (n + 1)) = i.succ := fun _ ↦ rfl
    simp only [hcast, hsucc, Finset.sum_add_distrib]
    ring

/-- The Hilbert-space gradient of `carmonF T` equals `carmonFGrad T`. -/
theorem gradient_carmonF (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) :
    gradient (carmonF T) x = carmonFGrad T x :=
  (hasGradientAt_iff_hasFDerivAt.2
    ((hasFDerivAt_carmonF T x).congr_fderiv (by ext v; simp))).gradient

end CarmonF

/-! ### Five properties of `carmonF` -/

section Properties

private lemma sqrt_exp_one_le : Real.sqrt (Real.exp 1) ≤ 16488 / 10000 := by
  rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith [Real.exp_one_lt_d9]⟩

private lemma sqrt_two_pi_exp_one_le :
    Real.sqrt (2 * Real.pi * Real.exp 1) ≤ 41328 / 10000 := by
  rw [Real.sqrt_le_iff]
  exact ⟨by norm_num, by
    nlinarith [Real.exp_one_lt_d9, Real.pi_lt_d4, Real.pi_pos, Real.exp_pos 1]⟩

/-- Pointwise suboptimality bound `carmonF T 0 - carmonF T x ≤ 12 * T`. -/
theorem carmonF_zero_sub_le (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) :
    carmonF T 0 - carmonF T x ≤ 12 * (T : ℝ) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [carmonF_def]
  · have hzero : carmonF T 0 = -carmonPhi 0 := by
      rw [carmonF_def, dite_eq_left_of_eq_true (eq_true hT), carmonPsi_one]
      have hsum : ∑ i : Fin (T - 1),
          (carmonPsi (-(0 : EuclideanSpace ℝ (Fin T)) ⟨i.1, by omega⟩) *
              carmonPhi (-(0 : EuclideanSpace ℝ (Fin T)) ⟨i.1 + 1, by omega⟩) -
            carmonPsi ((0 : EuclideanSpace ℝ (Fin T)) ⟨i.1, by omega⟩) *
              carmonPhi ((0 : EuclideanSpace ℝ (Fin T)) ⟨i.1 + 1, by omega⟩)) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp
      rw [hsum, add_zero]; simp
    rw [hzero, carmonF_def, dite_eq_left_of_eq_true (eq_true hT), carmonPsi_one]
    have hprod12 : Real.exp 1 * Real.sqrt (2 * Real.pi * Real.exp 1) ≤ 12 := by
      nlinarith [sqrt_two_pi_exp_one_le, Real.exp_one_lt_d9, Real.exp_pos 1,
        Real.sqrt_nonneg (2 * Real.pi * Real.exp 1)]
    have hterm0 : carmonPhi (x ⟨0, hT⟩) - carmonPhi 0 ≤ 12 := by
      linarith [carmonPhi_le (x ⟨0, hT⟩), carmonPhi_pos 0, sqrt_two_pi_exp_one_le]
    have hterm_i : ∀ i : Fin (T - 1),
        -(carmonPsi (-x ⟨i.1, by omega⟩) * carmonPhi (-x ⟨i.1 + 1, by omega⟩) -
            carmonPsi (x ⟨i.1, by omega⟩) * carmonPhi (x ⟨i.1 + 1, by omega⟩)) ≤ 12 := by
      intro i
      have hneg_nn := mul_nonneg (carmonPsi_nonneg (-x ⟨i.1, by omega⟩))
        (carmonPhi_pos (-x ⟨i.1 + 1, by omega⟩)).le
      have hpos_le := mul_le_mul (carmonPsi_le_exp_one (x ⟨i.1, by omega⟩))
        (carmonPhi_le (x ⟨i.1 + 1, by omega⟩)) (carmonPhi_pos _).le (Real.exp_pos 1).le
      linarith
    have hsum_le : -(∑ i : Fin (T - 1),
        (carmonPsi (-x ⟨i.1, by omega⟩) * carmonPhi (-x ⟨i.1 + 1, by omega⟩) -
          carmonPsi (x ⟨i.1, by omega⟩) * carmonPhi (x ⟨i.1 + 1, by omega⟩))) ≤
        12 * ((T - 1 : ℕ) : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      calc ∑ i : Fin (T - 1),
            -(carmonPsi (-x ⟨i.1, by omega⟩) * carmonPhi (-x ⟨i.1 + 1, by omega⟩) -
              carmonPsi (x ⟨i.1, by omega⟩) * carmonPhi (x ⟨i.1 + 1, by omega⟩))
          ≤ ∑ _i : Fin (T - 1), (12 : ℝ) := Finset.sum_le_sum fun i _ ↦ hterm_i i
        _ = 12 * ((T - 1 : ℕ) : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    have hTcast : ((T - 1 : ℕ) : ℝ) + 1 = (T : ℝ) := by rw [Nat.cast_sub hT, Nat.cast_one]; ring
    linarith

/-- `carmonF T` is globally bounded below on `EuclideanSpace ℝ (Fin T)`. -/
theorem bddBelow_range_carmonF (T : ℕ) : BddBelow (Set.range (carmonF T)) :=
  ⟨carmonF T 0 - 12 * (T : ℝ), by rintro _ ⟨x, rfl⟩; linarith [carmonF_zero_sub_le T x]⟩

/-- Function-value gap bound `carmonF T 0 - inf_x carmonF T x ≤ 12 * T`. -/
theorem carmonF_zero_sub_inf_le (T : ℕ) :
    carmonF T 0 - sInf (Set.range (carmonF T)) ≤ 12 * (T : ℝ) := by
  have hle : carmonF T 0 - 12 * (T : ℝ) ≤ sInf (Set.range (carmonF T)) :=
    le_csInf (Set.range_nonempty (carmonF T)) fun _ ⟨x, hx⟩ ↦ by
      rw [← hx]; linarith [carmonF_zero_sub_le T x]
  linarith

private lemma carmonPsi_disjoint_support (a : ℝ) : carmonPsi (-a) = 0 ∨ carmonPsi a = 0 := by
  rcases le_total a (1 / 2) with ha | ha
  · exact Or.inr (carmonPsi_of_le_half ha)
  · exact Or.inl (carmonPsi_of_le_half (by linarith))

private lemma carmonPsiDeriv_disjoint_support (a : ℝ) :
    carmonPsiDeriv (-a) = 0 ∨ carmonPsiDeriv a = 0 := by
  rcases le_total a (1 / 2) with ha | ha
  · exact Or.inr (carmonPsiDeriv_of_le_half ha)
  · exact Or.inl (carmonPsiDeriv_of_le_half (by linarith))

private lemma carmonPsiDeriv2_disjoint_support (a : ℝ) :
    carmonPsiDeriv2 (-a) = 0 ∨ carmonPsiDeriv2 a = 0 := by
  rcases le_total a (1 / 2) with ha | ha
  · exact Or.inr (carmonPsiDeriv2_of_le_half ha)
  · exact Or.inl (carmonPsiDeriv2_of_le_half (by linarith))

/-- Coordinatewise infinity-norm bound `|gradient (carmonF T) x i| ≤ 23`. -/
theorem abs_gradient_carmonF_le (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) (i : Fin T) :
    |gradient (carmonF T) x i| ≤ 23 := by
  rw [gradient_carmonF, carmonFGrad_apply]
  have hleft : |if i.1 = 0 then -carmonPsi 1 * carmonPhiDeriv (x i)
      else -carmonPsi (-x ⟨i.1 - 1, by omega⟩) * carmonPhiDeriv (-x i) -
        carmonPsi (x ⟨i.1 - 1, by omega⟩) * carmonPhiDeriv (x i)| ≤
      Real.exp 1 * Real.sqrt (Real.exp 1) := by
    split_ifs with hi
    · rw [carmonPsi_one, neg_one_mul, abs_neg, abs_of_pos (carmonPhiDeriv_pos _)]
      calc carmonPhiDeriv (x i)
          ≤ 1 * Real.sqrt (Real.exp 1) := by rw [one_mul]; exact carmonPhiDeriv_le _
        _ ≤ Real.exp 1 * Real.sqrt (Real.exp 1) := by gcongr; linarith [Real.exp_one_gt_d9]
    · rcases carmonPsi_disjoint_support (x ⟨i.1 - 1, by omega⟩) with h0 | h0
      · rw [h0, neg_zero, zero_mul, zero_sub, abs_neg,
          abs_of_nonneg (mul_nonneg (carmonPsi_nonneg _) (carmonPhiDeriv_pos _).le)]
        exact mul_le_mul (carmonPsi_le_exp_one _) (carmonPhiDeriv_le _)
          (carmonPhiDeriv_pos _).le (Real.exp_pos 1).le
      · rw [h0, zero_mul, sub_zero, neg_mul, abs_neg,
          abs_of_nonneg (mul_nonneg (carmonPsi_nonneg _) (carmonPhiDeriv_pos _).le)]
        exact mul_le_mul (carmonPsi_le_exp_one _) (carmonPhiDeriv_le _)
          (carmonPhiDeriv_pos _).le (Real.exp_pos 1).le
  have hright : |if hin : i.1 + 1 < T then
      -carmonPsiDeriv (-x i) * carmonPhi (-x ⟨i.1 + 1, hin⟩) -
        carmonPsiDeriv (x i) * carmonPhi (x ⟨i.1 + 1, hin⟩)
      else 0| ≤ (446 / 100 : ℝ) * Real.sqrt (2 * Real.pi * Real.exp 1) := by
    split_ifs with hin
    · rcases carmonPsiDeriv_disjoint_support (x i) with h0 | h0
      · rw [h0, neg_zero, zero_mul, zero_sub, abs_neg,
          abs_of_nonneg (mul_nonneg (carmonPsiDeriv_nonneg _) (carmonPhi_pos _).le)]
        exact mul_le_mul (carmonPsiDeriv_le _) (carmonPhi_le _)
          (carmonPhi_pos _).le (by norm_num)
      · rw [h0, zero_mul, sub_zero, neg_mul, abs_neg,
          abs_of_nonneg (mul_nonneg (carmonPsiDeriv_nonneg _) (carmonPhi_pos _).le)]
        exact mul_le_mul (carmonPsiDeriv_le _) (carmonPhi_le _)
          (carmonPhi_pos _).le (by norm_num)
    · rw [abs_zero]; positivity
  have htri := abs_add_le
    (if i.1 = 0 then -carmonPsi 1 * carmonPhiDeriv (x i)
     else -carmonPsi (-x ⟨i.1 - 1, by omega⟩) * carmonPhiDeriv (-x i) -
       carmonPsi (x ⟨i.1 - 1, by omega⟩) * carmonPhiDeriv (x i))
    (if hin : i.1 + 1 < T then
      -carmonPsiDeriv (-x i) * carmonPhi (-x ⟨i.1 + 1, hin⟩) -
        carmonPsiDeriv (x i) * carmonPhi (x ⟨i.1 + 1, hin⟩)
     else 0)
  nlinarith [sqrt_exp_one_le, sqrt_two_pi_exp_one_le, Real.exp_one_lt_d9,
    Real.sqrt_nonneg (Real.exp 1), Real.sqrt_nonneg (2 * Real.pi * Real.exp 1), Real.exp_pos 1]

private def carmonFHessMul (T : ℕ) (x v : EuclideanSpace ℝ (Fin T)) :
    EuclideanSpace ℝ (Fin T) :=
  WithLp.toLp 2 fun j : Fin T ↦
    (if j.1 = 0 then
      -carmonPsi 1 * carmonPhiDeriv2 (x j) * v j
    else
      (carmonPsiDeriv (-x ⟨j.1 - 1, by omega⟩) * carmonPhiDeriv (-x j) -
        carmonPsiDeriv (x ⟨j.1 - 1, by omega⟩) * carmonPhiDeriv (x j)) *
        v ⟨j.1 - 1, by omega⟩ +
      (carmonPsi (-x ⟨j.1 - 1, by omega⟩) * carmonPhiDeriv2 (-x j) -
        carmonPsi (x ⟨j.1 - 1, by omega⟩) * carmonPhiDeriv2 (x j)) * v j) +
    (if hjn : j.1 + 1 < T then
      (carmonPsiDeriv2 (-x j) * carmonPhi (-x ⟨j.1 + 1, hjn⟩) -
        carmonPsiDeriv2 (x j) * carmonPhi (x ⟨j.1 + 1, hjn⟩)) * v j +
      (carmonPsiDeriv (-x j) * carmonPhiDeriv (-x ⟨j.1 + 1, hjn⟩) -
        carmonPsiDeriv (x j) * carmonPhiDeriv (x ⟨j.1 + 1, hjn⟩)) * v ⟨j.1 + 1, hjn⟩
    else 0)

private lemma hasDerivAt_neg_mul_sub {f₁ g₁ f₂ g₂ : ℝ → ℝ} {f₁' g₁' f₂' g₂' t : ℝ}
    (hf₁ : HasDerivAt f₁ f₁' t) (hg₁ : HasDerivAt g₁ g₁' t)
    (hf₂ : HasDerivAt f₂ f₂' t) (hg₂ : HasDerivAt g₂ g₂' t) :
    HasDerivAt (fun s ↦ -f₁ s * g₁ s - f₂ s * g₂ s)
      ((-f₁' * g₁ t - f₁ t * g₁') - (f₂' * g₂ t + f₂ t * g₂')) t := by
  have h1 : HasDerivAt (fun s ↦ -f₁ s * g₁ s) (-f₁' * g₁ t + (-f₁ t) * g₁') t :=
    hf₁.neg.mul hg₁
  have h2 : HasDerivAt (fun s ↦ f₂ s * g₂ s) (f₂' * g₂ t + f₂ t * g₂') t := hf₂.mul hg₂
  exact (h1.sub h2).congr_deriv (by ring)

private lemma hasDerivAt_carmonFGrad_line {T : ℕ} (x v : EuclideanSpace ℝ (Fin T)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ carmonFGrad T (x + s • v))
      (carmonFHessMul T (x + t • v) v) t := by
  have hcoord : ∀ j : Fin T,
      HasDerivAt (fun s : ℝ ↦ carmonFGrad T (x + s • v) j)
        (carmonFHessMul T (x + t • v) v j) t := by
    intro j
    have hline : ∀ k : Fin T, HasDerivAt (fun s : ℝ ↦ (x + s • v) k) (v k) t := by
      intro k
      have heq : (fun s : ℝ ↦ (x + s • v) k) = fun s : ℝ ↦ x k + s * v k := by
        ext s; simp [PiLp.add_apply, PiLp.smul_apply]
      rw [heq]
      simpa using ((hasDerivAt_id t).mul_const (v k)).const_add (x k)
    have hneg : ∀ k : Fin T, HasDerivAt (fun s : ℝ ↦ -(x + s • v) k) (-v k) t :=
      fun k ↦ (hline k).neg
    have hfeq : (fun s : ℝ ↦ carmonFGrad T (x + s • v) j) = fun s : ℝ ↦
        (if j.1 = 0 then
          -carmonPsi 1 * carmonPhiDeriv ((x + s • v) j)
        else
          -carmonPsi (-(x + s • v) ⟨j.1 - 1, by omega⟩) * carmonPhiDeriv (-(x + s • v) j) -
            carmonPsi ((x + s • v) ⟨j.1 - 1, by omega⟩) * carmonPhiDeriv ((x + s • v) j)) +
        (if hjn : j.1 + 1 < T then
          -carmonPsiDeriv (-(x + s • v) j) * carmonPhi (-(x + s • v) ⟨j.1 + 1, hjn⟩) -
            carmonPsiDeriv ((x + s • v) j) * carmonPhi ((x + s • v) ⟨j.1 + 1, hjn⟩)
        else 0) := funext fun s ↦ carmonFGrad_apply T (x + s • v) j
    rw [hfeq]
    have h1 : HasDerivAt (fun s : ℝ ↦
        if j.1 = 0 then -carmonPsi 1 * carmonPhiDeriv ((x + s • v) j)
        else -carmonPsi (-(x + s • v) ⟨j.1 - 1, by omega⟩) * carmonPhiDeriv (-(x + s • v) j) -
          carmonPsi ((x + s • v) ⟨j.1 - 1, by omega⟩) * carmonPhiDeriv ((x + s • v) j))
        (if j.1 = 0 then -carmonPsi 1 * carmonPhiDeriv2 ((x + t • v) j) * v j
        else
          (carmonPsiDeriv (-(x + t • v) ⟨j.1 - 1, by omega⟩) *
              carmonPhiDeriv (-(x + t • v) j) -
            carmonPsiDeriv ((x + t • v) ⟨j.1 - 1, by omega⟩) *
              carmonPhiDeriv ((x + t • v) j)) * v ⟨j.1 - 1, by omega⟩ +
          (carmonPsi (-(x + t • v) ⟨j.1 - 1, by omega⟩) *
              carmonPhiDeriv2 (-(x + t • v) j) -
            carmonPsi ((x + t • v) ⟨j.1 - 1, by omega⟩) *
              carmonPhiDeriv2 ((x + t • v) j)) * v j) t := by
      split_ifs with hj
      · exact (((hasDerivAt_carmonPhiDeriv ((x + t • v) j)).comp t (hline j)).const_mul
          (-carmonPsi 1)).congr_deriv (by ring)
      · have hres := hasDerivAt_neg_mul_sub
          ((hasDerivAt_carmonPsi (-(x + t • v) ⟨j.1 - 1, by omega⟩)).comp t
            (hneg ⟨j.1 - 1, by omega⟩))
          ((hasDerivAt_carmonPhiDeriv (-(x + t • v) j)).comp t (hneg j))
          ((hasDerivAt_carmonPsi ((x + t • v) ⟨j.1 - 1, by omega⟩)).comp t
            (hline ⟨j.1 - 1, by omega⟩))
          ((hasDerivAt_carmonPhiDeriv ((x + t • v) j)).comp t (hline j))
        refine hres.congr_deriv ?_
        dsimp only [Function.comp_def, Pi.mul_apply, Pi.neg_apply, Pi.sub_apply]
        ring
    have h2 : HasDerivAt (fun s : ℝ ↦
        if hjn : j.1 + 1 < T then
          -carmonPsiDeriv (-(x + s • v) j) * carmonPhi (-(x + s • v) ⟨j.1 + 1, hjn⟩) -
            carmonPsiDeriv ((x + s • v) j) * carmonPhi ((x + s • v) ⟨j.1 + 1, hjn⟩)
        else 0)
        (if hjn : j.1 + 1 < T then
          (carmonPsiDeriv2 (-(x + t • v) j) * carmonPhi (-(x + t • v) ⟨j.1 + 1, hjn⟩) -
            carmonPsiDeriv2 ((x + t • v) j) * carmonPhi ((x + t • v) ⟨j.1 + 1, hjn⟩)) * v j +
          (carmonPsiDeriv (-(x + t • v) j) * carmonPhiDeriv (-(x + t • v) ⟨j.1 + 1, hjn⟩) -
            carmonPsiDeriv ((x + t • v) j) * carmonPhiDeriv ((x + t • v) ⟨j.1 + 1, hjn⟩)) *
            v ⟨j.1 + 1, hjn⟩
        else 0) t := by
      split_ifs with hjn
      · have hres := hasDerivAt_neg_mul_sub
          ((hasDerivAt_carmonPsiDeriv (-(x + t • v) j)).comp t (hneg j))
          ((hasDerivAt_carmonPhi (-(x + t • v) ⟨j.1 + 1, hjn⟩)).comp t (hneg ⟨j.1 + 1, hjn⟩))
          ((hasDerivAt_carmonPsiDeriv ((x + t • v) j)).comp t (hline j))
          ((hasDerivAt_carmonPhi ((x + t • v) ⟨j.1 + 1, hjn⟩)).comp t
            (hline ⟨j.1 + 1, hjn⟩))
        refine hres.congr_deriv ?_
        dsimp only [Function.comp_def, Pi.mul_apply, Pi.neg_apply, Pi.sub_apply]
        ring
      · exact hasDerivAt_const t (0 : ℝ)
    exact h1.add h2
  exact (EuclideanSpace.equiv (Fin T) ℝ).symm.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.2 hcoord)

private lemma norm_carmonFHessMul_le {T : ℕ} (x v : EuclideanSpace ℝ (Fin T)) :
    ‖carmonFHessMul T x v‖ ≤ 152 * ‖v‖ := by
  let A : ℝ := Real.exp 1 + (3242 / 100 : ℝ) * Real.sqrt (2 * Real.pi * Real.exp 1)
  let B : ℝ := (446 / 100 : ℝ) * Real.sqrt (Real.exp 1)
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  let u0 : EuclideanSpace ℝ (Fin T) := WithLp.toLp 2 fun j : Fin T ↦ A * |v j|
  let um : EuclideanSpace ℝ (Fin T) := WithLp.toLp 2 fun j : Fin T ↦
    if j.1 = 0 then 0 else B * |v ⟨j.1 - 1, by omega⟩|
  let up : EuclideanSpace ℝ (Fin T) := WithLp.toLp 2 fun j : Fin T ↦
    if hjn : j.1 + 1 < T then B * |v ⟨j.1 + 1, hjn⟩| else 0
  have hcoord : ∀ j : Fin T, |carmonFHessMul T x v j| ≤ (u0 + um + up) j := by
    intro j
    have hdiagL : ∀ a b : ℝ,
        |carmonPsi (-a) * carmonPhiDeriv2 (-b) - carmonPsi a * carmonPhiDeriv2 b| ≤
          Real.exp 1 := by
      intro a b
      rcases carmonPsi_disjoint_support a with h0 | h0
      · rw [h0, zero_mul, zero_sub, abs_neg, abs_mul, abs_of_nonneg (carmonPsi_nonneg _)]
        simpa only [mul_one] using mul_le_mul (carmonPsi_le_exp_one a)
          (abs_carmonPhiDeriv2_le_one b) (abs_nonneg _) (Real.exp_pos 1).le
      · rw [h0, zero_mul, sub_zero, abs_mul, abs_of_nonneg (carmonPsi_nonneg _)]
        simpa only [mul_one] using mul_le_mul (carmonPsi_le_exp_one (-a))
          (abs_carmonPhiDeriv2_le_one (-b)) (abs_nonneg _) (Real.exp_pos 1).le
    have hoff : ∀ a b : ℝ,
        |carmonPsiDeriv (-a) * carmonPhiDeriv (-b) - carmonPsiDeriv a * carmonPhiDeriv b| ≤ B := by
      intro a b
      rcases carmonPsiDeriv_disjoint_support a with h0 | h0
      · rw [h0, zero_mul, zero_sub, abs_neg,
          abs_of_nonneg (mul_nonneg (carmonPsiDeriv_nonneg _) (carmonPhiDeriv_pos _).le)]
        exact mul_le_mul (carmonPsiDeriv_le a) (carmonPhiDeriv_le b)
          (carmonPhiDeriv_pos _).le (by norm_num)
      · rw [h0, zero_mul, sub_zero,
          abs_of_nonneg (mul_nonneg (carmonPsiDeriv_nonneg _) (carmonPhiDeriv_pos _).le)]
        exact mul_le_mul (carmonPsiDeriv_le (-a)) (carmonPhiDeriv_le (-b))
          (carmonPhiDeriv_pos _).le (by norm_num)
    have hdiagR : ∀ a b : ℝ,
        |carmonPsiDeriv2 (-a) * carmonPhi (-b) - carmonPsiDeriv2 a * carmonPhi b| ≤
          (3242 / 100 : ℝ) * Real.sqrt (2 * Real.pi * Real.exp 1) := by
      intro a b
      rcases carmonPsiDeriv2_disjoint_support a with h0 | h0
      · rw [h0, zero_mul, zero_sub, abs_neg, abs_mul, abs_of_pos (carmonPhi_pos _)]
        exact mul_le_mul (abs_carmonPsiDeriv2_le a) (carmonPhi_le b)
          (carmonPhi_pos _).le (by norm_num)
      · rw [h0, zero_mul, sub_zero, abs_mul, abs_of_pos (carmonPhi_pos _)]
        exact mul_le_mul (abs_carmonPsiDeriv2_le (-a)) (carmonPhi_le (-b))
          (carmonPhi_pos _).le (by norm_num)
    have h1 : |if j.1 = 0 then -carmonPsi 1 * carmonPhiDeriv2 (x j) * v j
        else
          (carmonPsiDeriv (-x ⟨j.1 - 1, by omega⟩) * carmonPhiDeriv (-x j) -
            carmonPsiDeriv (x ⟨j.1 - 1, by omega⟩) * carmonPhiDeriv (x j)) *
            v ⟨j.1 - 1, by omega⟩ +
          (carmonPsi (-x ⟨j.1 - 1, by omega⟩) * carmonPhiDeriv2 (-x j) -
            carmonPsi (x ⟨j.1 - 1, by omega⟩) * carmonPhiDeriv2 (x j)) * v j| ≤
        Real.exp 1 * |v j| + um j := by
      split_ifs with hj
      · have hmu : um j = 0 := by simp [um, hj]
        rw [hmu, add_zero, carmonPsi_one, neg_one_mul, abs_mul, abs_neg]
        calc |carmonPhiDeriv2 (x j)| * |v j|
            ≤ 1 * |v j| := mul_le_mul_of_nonneg_right (abs_carmonPhiDeriv2_le_one _) (abs_nonneg _)
          _ ≤ Real.exp 1 * |v j| :=
              mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_gt_d9]) (abs_nonneg _)
      · have hmu : um j = B * |v ⟨j.1 - 1, by omega⟩| := by simp [um, hj]
        rw [hmu]
        have ht := abs_add_le
          ((carmonPsiDeriv (-x ⟨j.1 - 1, by omega⟩) * carmonPhiDeriv (-x j) -
            carmonPsiDeriv (x ⟨j.1 - 1, by omega⟩) * carmonPhiDeriv (x j)) *
            v ⟨j.1 - 1, by omega⟩)
          ((carmonPsi (-x ⟨j.1 - 1, by omega⟩) * carmonPhiDeriv2 (-x j) -
            carmonPsi (x ⟨j.1 - 1, by omega⟩) * carmonPhiDeriv2 (x j)) * v j)
        rw [abs_mul, abs_mul] at ht
        have ha := mul_le_mul_of_nonneg_right (hoff (x ⟨j.1 - 1, by omega⟩) (x j))
          (abs_nonneg (v ⟨j.1 - 1, by omega⟩))
        have hb := mul_le_mul_of_nonneg_right (hdiagL (x ⟨j.1 - 1, by omega⟩) (x j))
          (abs_nonneg (v j))
        linarith
    have h2 : |if hjn : j.1 + 1 < T then
        (carmonPsiDeriv2 (-x j) * carmonPhi (-x ⟨j.1 + 1, hjn⟩) -
          carmonPsiDeriv2 (x j) * carmonPhi (x ⟨j.1 + 1, hjn⟩)) * v j +
        (carmonPsiDeriv (-x j) * carmonPhiDeriv (-x ⟨j.1 + 1, hjn⟩) -
          carmonPsiDeriv (x j) * carmonPhiDeriv (x ⟨j.1 + 1, hjn⟩)) * v ⟨j.1 + 1, hjn⟩
        else 0| ≤
        (3242 / 100 : ℝ) * Real.sqrt (2 * Real.pi * Real.exp 1) * |v j| + up j := by
      split_ifs with hjn
      · have hpu : up j = B * |v ⟨j.1 + 1, hjn⟩| := by simp [up, hjn]
        rw [hpu]
        have ht := abs_add_le
          ((carmonPsiDeriv2 (-x j) * carmonPhi (-x ⟨j.1 + 1, hjn⟩) -
            carmonPsiDeriv2 (x j) * carmonPhi (x ⟨j.1 + 1, hjn⟩)) * v j)
          ((carmonPsiDeriv (-x j) * carmonPhiDeriv (-x ⟨j.1 + 1, hjn⟩) -
            carmonPsiDeriv (x j) * carmonPhiDeriv (x ⟨j.1 + 1, hjn⟩)) * v ⟨j.1 + 1, hjn⟩)
        rw [abs_mul, abs_mul] at ht
        have ha := mul_le_mul_of_nonneg_right (hdiagR (x j) (x ⟨j.1 + 1, hjn⟩)) (abs_nonneg (v j))
        have hb := mul_le_mul_of_nonneg_right (hoff (x j) (x ⟨j.1 + 1, hjn⟩))
          (abs_nonneg (v ⟨j.1 + 1, hjn⟩))
        linarith
      · have hpu : up j = 0 := by simp [up, hjn]
        rw [hpu, abs_zero, add_zero]; positivity
    have hsum_abs : |carmonFHessMul T x v j| ≤
        Real.exp 1 * |v j| + um j +
          ((3242 / 100 : ℝ) * Real.sqrt (2 * Real.pi * Real.exp 1) * |v j| + up j) :=
      (abs_add_le _ _).trans (add_le_add h1 h2)
    have hrhs : (u0 + um + up) j =
        Real.exp 1 * |v j| + um j +
          ((3242 / 100 : ℝ) * Real.sqrt (2 * Real.pi * Real.exp 1) * |v j| + up j) := by
      simp only [PiLp.add_apply, u0, A]; ring
    exact hsum_abs.trans_eq hrhs.symm
  have hnorm_le : ‖carmonFHessMul T x v‖ ≤ ‖u0 + um + up‖ := by
    have hsq : ‖carmonFHessMul T x v‖ ^ 2 ≤ ‖u0 + um + up‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (le_trans (abs_nonneg _) (hcoord j))]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2
    nlinarith [norm_nonneg (carmonFHessMul T x v), norm_nonneg (u0 + um + up)]
  have hu0 : ‖u0‖ ≤ A * ‖v‖ := by
    have hsq : ‖u0‖ ^ 2 ≤ (A * ‖v‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      simp only [u0, Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hA0, mul_pow]; exact le_rfl
    have hAv : 0 ≤ A * ‖v‖ := mul_nonneg hA0 (norm_nonneg v)
    nlinarith [norm_nonneg u0]
  have hum : ‖um‖ ≤ B * ‖v‖ := by
    have hsq : ‖um‖ ^ 2 ≤ (B * ‖v‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      rcases Nat.eq_zero_or_pos T with rfl | hT
      · simp
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
        rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
        have h0 : ‖um 0‖ ^ 2 = 0 := by simp [um]
        rw [h0, zero_add]
        have hstep : ∑ i : Fin n, ‖um i.succ‖ ^ 2 = ∑ i : Fin n, B ^ 2 * ‖v i.castSucc‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hidx : (⟨i.1 + 1 - 1, by omega⟩ : Fin (n + 1)) = i.castSucc := by ext; simp
          simp only [um, Fin.val_succ, Nat.succ_ne_zero, ite_false, hidx, Real.norm_eq_abs,
            abs_mul, abs_abs, abs_of_nonneg hB0, mul_pow]
        rw [hstep]
        linarith [mul_nonneg (sq_nonneg B) (sq_nonneg ‖v (Fin.last n)‖)]
    have hBv : 0 ≤ B * ‖v‖ := mul_nonneg hB0 (norm_nonneg v)
    nlinarith [norm_nonneg um]
  have hup : ‖up‖ ≤ B * ‖v‖ := by
    have hsq : ‖up‖ ^ 2 ≤ (B * ‖v‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      rcases Nat.eq_zero_or_pos T with rfl | hT
      · simp
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
        have hlast : ‖up (Fin.last n)‖ ^ 2 = 0 := by simp [up]
        rw [hlast, add_zero]
        have hstep : ∑ i : Fin n, ‖up i.castSucc‖ ^ 2 = ∑ i : Fin n, B ^ 2 * ‖v i.succ‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hlt : i.castSucc.1 + 1 < n + 1 := by simp [i.2]
          have hidx : (⟨i.castSucc.1 + 1, hlt⟩ : Fin (n + 1)) = i.succ := by ext; simp
          simp only [up, hlt, dite_true, hidx, Real.norm_eq_abs, abs_mul, abs_abs,
            abs_of_nonneg hB0, mul_pow]
        rw [hstep]
        linarith [mul_nonneg (sq_nonneg B) (sq_nonneg ‖v 0‖)]
    have hBv : 0 ≤ B * ‖v‖ := mul_nonneg hB0 (norm_nonneg v)
    nlinarith [norm_nonneg up]
  have hAB : A + 2 * B ≤ 152 := by
    simp only [A, B]; linarith [sqrt_exp_one_le, sqrt_two_pi_exp_one_le, Real.exp_one_lt_d9]
  calc ‖carmonFHessMul T x v‖
      ≤ ‖u0 + um + up‖ := hnorm_le
    _ ≤ ‖u0 + um‖ + ‖up‖ := norm_add_le _ _
    _ ≤ ‖u0‖ + ‖um‖ + ‖up‖ := by linarith [norm_add_le u0 um]
    _ ≤ A * ‖v‖ + B * ‖v‖ + B * ‖v‖ := by linarith
    _ = (A + 2 * B) * ‖v‖ := by ring
    _ ≤ 152 * ‖v‖ := mul_le_mul_of_nonneg_right hAB (norm_nonneg v)

/-- Smoothness of `carmonF T`: global `152`-Lipschitz gradient on `EuclideanSpace ℝ (Fin T)`. -/
theorem hasLipschitzGrad_carmonF (T : ℕ) :
    TauCeti.HasLipschitzGrad 152 (carmonF T) (gradient (carmonF T)) := by
  rw [PaperLib.Optimization.hasLipschitzGrad_gradient_iff]
  refine ⟨by norm_num, fun x ↦ (hasFDerivAt_carmonF T x).differentiableAt, fun x y ↦ ?_⟩
  rw [gradient_carmonF, gradient_carmonF, norm_sub_rev]
  let v : EuclideanSpace ℝ (Fin T) := y - x
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hasDerivAt_carmonFGrad_line x v t).hasDerivWithinAt)
    (fun t _ ↦ norm_carmonFHessMul_le (x + t • v) v)
    (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
  have hγ0 : carmonFGrad T (x + (0 : ℝ) • v) = carmonFGrad T x := by simp
  have hγ1 : carmonFGrad T (x + (1 : ℝ) • v) = carmonFGrad T y := by simp [v]
  rw [hγ1, hγ0, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 0), sub_zero, mul_one] at hmvt
  simpa [v, norm_sub_rev] using hmvt

/-- Zero-chain property: evaluating `gradient (carmonF T)` increases progress by at most `1`. -/
theorem prog_gradient_carmonF_le (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) :
    prog (gradient (carmonF T) x) ≤ prog x + 1 := by
  rw [prog_le_iff]
  intro j hj
  rw [gradient_carmonF, carmonFGrad_apply]
  have hj0 : j.1 ≠ 0 := by omega
  have hprev_ge : prog x ≤ j.1 - 1 := by omega
  have hx_prev : x ⟨j.1 - 1, by omega⟩ = 0 := coord_eq_zero_of_prog_le ⟨j.1 - 1, by omega⟩ hprev_ge
  have hx_curr : x j = 0 := coord_eq_zero_of_prog_le j (by omega)
  rw [ite_eq_right_iff.2 fun h ↦ absurd h hj0, hx_prev, hx_curr]
  split_ifs <;> simp

/-- Large-gradient property: whenever `prog x < T`, `1 < ‖gradient (carmonF T) x‖`. -/
theorem one_lt_norm_gradient_carmonF_of_prog_lt (T : ℕ) (x : EuclideanSpace ℝ (Fin T))
    (hprog : prog x < T) : 1 < ‖gradient (carmonF T) x‖ := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k < T, |x ⟨k, hk⟩| < 1 :=
    ⟨prog x, hprog, by rw [coord_eq_zero_of_prog_le ⟨prog x, hprog⟩ le_rfl, abs_zero]; norm_num⟩
  let k : ℕ := Nat.find hex
  obtain ⟨hkT, hkx⟩ := Nat.find_spec hex
  let j : Fin T := ⟨k, hkT⟩
  have hgrad_lt : gradient (carmonF T) x j < -1 := by
    rw [gradient_carmonF, carmonFGrad_apply]
    have hright_np : (if hjn : j.1 + 1 < T then
        -carmonPsiDeriv (-x j) * carmonPhi (-x ⟨j.1 + 1, hjn⟩) -
          carmonPsiDeriv (x j) * carmonPhi (x ⟨j.1 + 1, hjn⟩)
        else 0) ≤ 0 := by
      split_ifs with hjn
      · linarith [mul_nonneg (carmonPsiDeriv_nonneg (-x j))
            (carmonPhi_pos (-x ⟨j.1 + 1, hjn⟩)).le,
          mul_nonneg (carmonPsiDeriv_nonneg (x j)) (carmonPhi_pos (x ⟨j.1 + 1, hjn⟩)).le]
      · exact le_rfl
    have hleft_lt : (if j.1 = 0 then -carmonPsi 1 * carmonPhiDeriv (x j)
        else -carmonPsi (-x ⟨j.1 - 1, by omega⟩) * carmonPhiDeriv (-x j) -
          carmonPsi (x ⟨j.1 - 1, by omega⟩) * carmonPhiDeriv (x j)) < -1 := by
      split_ifs with hj
      · rw [carmonPsi_one, neg_one_mul]; linarith [one_lt_carmonPhiDeriv_of_abs_lt_one hkx]
      · have hprev_ge : 1 ≤ |x ⟨j.1 - 1, by omega⟩| := by
          have hjm : j.1 - 1 < k := Nat.sub_lt (Nat.pos_of_ne_zero hj) Nat.one_pos
          have hnot := Nat.find_min hex hjm
          push Not at hnot
          exact hnot (by omega)
        have h1_nn := mul_nonneg (carmonPsi_nonneg (-x ⟨j.1 - 1, by omega⟩))
          (carmonPhiDeriv_pos (-x j)).le
        have h2_nn := mul_nonneg (carmonPsi_nonneg (x ⟨j.1 - 1, by omega⟩))
          (carmonPhiDeriv_pos (x j)).le
        rcases le_or_gt 0 (x ⟨j.1 - 1, by omega⟩) with hpos | hneg
        · rw [abs_of_nonneg hpos] at hprev_ge
          have hpsi : 1 ≤ carmonPsi (x ⟨j.1 - 1, by omega⟩) := by
            rw [← carmonPsi_one]; exact carmonPsi_mono hprev_ge
          have hphi := one_lt_carmonPhiDeriv_of_abs_lt_one hkx
          nlinarith [carmonPhiDeriv_pos (x j)]
        · rw [abs_of_neg hneg] at hprev_ge
          have hpsi : 1 ≤ carmonPsi (-x ⟨j.1 - 1, by omega⟩) := by
            rw [← carmonPsi_one]; exact carmonPsi_mono hprev_ge
          have hphi := one_lt_carmonPhiDeriv_of_abs_lt_one (by rwa [abs_neg])
          nlinarith [carmonPhiDeriv_pos (-x j)]
    linarith
  have hcoord_le : |gradient (carmonF T) x j| ≤ ‖gradient (carmonF T) x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient (carmonF T) x) j
  have habs_gt : 1 < |gradient (carmonF T) x j| := by rw [abs_of_neg (by linarith)]; linarith
  exact habs_gt.trans_le hcoord_le

end Properties
end Papers.arxiv_2405_15545
end
