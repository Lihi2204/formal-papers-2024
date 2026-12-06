module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santolo Leveque, James R. Maddison, and
   John W. Pearson, "Automatic Differentiation for All-at-once Systems Arising in Certain
   PDE-Constrained Optimization Problems", arXiv:2408.17312 (v1, Control_Class.tex),
   https://arxiv.org/abs/2408.17312. Original paper copyright (c) 2024 Santolo Leveque,
   James R. Maddison, and John W. Pearson, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.SaddlePoint.Stabilized
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Instationary Optimal Control, Semi-Discrete KKT ODEs, and All-at-Once Discretizations

Formalization of Section 2 (instationary distributed PDE-constrained optimal control,
method-of-lines semi-discrete ODE-constrained KKT conditions, and backward-Euler / trapezoidal
all-at-once space–time discretizations) of Santolo Leveque, James R. Maddison, and John W. Pearson,
*Automatic Differentiation for All-at-once Systems Arising in Certain PDE-Constrained Optimization
Problems* (`arXiv:2408.17312v1`, `Control_Class.tex`):

1. **Continuous space–time distributed cost (`instationaryCostL2`)** on
trajectories in
   `ℝ → MeasureTheory.Lp ℝ 2 (volume.restrict Ω)` for `Ω : Set (EuclideanSpace ℝ (Fin d))`.
2. **Semi-discrete method-of-lines ODE control and continuous-in-time KKT optimality**:
   `semiDiscreteCost`, `IsSemiDiscreteFeasible`,
   and
   `IsSemiDiscreteKKTSol`, with Fundamental-Theorem-of-Calculus
   integration-by-parts
   orthogonality (`integral_cross_eq_zero_of_isSemiDiscreteKKTSol`), exact
   quadratic
   cost expansion (`semiDiscreteCost_eq_add_of_isSemiDiscreteKKTSol`),
   global
   optimality (`semiDiscreteCost_le_of_isSemiDiscreteKKTSol`), and strict
   uniqueness on
   `Set.Icc 0 tf` (`semiDiscreteCost_eq_iff_of_isSemiDiscreteKKTSol`).
3. **All-at-once backward-Euler and trapezoidal KKT systems**:
   `backwardEulerPrimalBlock`,
   `backwardEulerForwardBlock`,
   `backwardEulerKKTMatrix`,
   `trapezoidalWeightDiag`,
   `trapezoidalPrimalBlock`,
   `trapezoidalForwardBlock`, and
   `trapezoidalKKTMatrix`, with Schur-complement positive definiteness,
   invertibility,
   unique solvability, and telescoping mixed-term positive definiteness
   (`posDef_backwardEulerForwardBlock_add_transpose`,
   `posDef_trapezoidalForwardBlock_add_transpose`).
4. **Non-degenerate witnesses**: `K = 2` non-symmetric space–time witness and smooth time-varying
   semi-discrete KKT trajectory witness on `Fin 2`.

## Main declarations

- Continuous cost: `instationaryCostL2`, `instationaryCostL2_def`, `instationaryCostL2_zero_time`,
  `instationaryCostL2_self_zero`, `instationaryCostL2_nonneg`, `instationaryCostL2_eq_zero_iff`.
- Semi-discrete KKT optimality: `semiDiscreteCost`, `semiDiscreteCost_def`,
  `semiDiscreteCost_zero_time`, `semiDiscreteCost_self_zero`, `semiDiscreteCost_nonneg`,
  `semiDiscreteCost_eq_zero_iff`, `IsSemiDiscreteFeasible`, `isSemiDiscreteFeasible_def`,
  `isSemiDiscreteFeasible_iff`, `IsSemiDiscreteKKTSol`, `isSemiDiscreteKKTSol_def`,
  `isSemiDiscreteKKTSol_iff`, `IsSemiDiscreteKKTSol.isSemiDiscreteFeasible`,
  `integral_cross_eq_zero_of_isSemiDiscreteKKTSol`,
  `semiDiscreteCost_eq_add_of_isSemiDiscreteKKTSol`, `semiDiscreteCost_le_of_isSemiDiscreteKKTSol`,
  `semiDiscreteCost_eq_iff_of_isSemiDiscreteKKTSol`, `semiDiscreteCost_lt_of_isSemiDiscreteKKTSol`.
- Backward-Euler operators: `backwardEulerPrimalBlock`, `backwardEulerPrimalBlock_def`,
  `isSymm_backwardEulerPrimalBlock`, `posSemidef_backwardEulerPrimalBlock`,
  `posDef_backwardEulerPrimalBlock`, `backwardEulerForwardBlock`, `backwardEulerForwardBlock_def`,
  `backwardEulerForwardBlock_transpose_apply`, `backwardEulerKKTMatrix`,
  `backwardEulerKKTMatrix_def`, `backwardEulerKKTMatrix_mulVec_sumElim`,
  `isSymm_backwardEulerKKTMatrix`, `posDef_backwardEulerKKTSchur`, `isUnit_backwardEulerKKTMatrix`,
  `det_backwardEulerKKTMatrix`, `existsUnique_backwardEulerKKTMatrix_mulVec`,
  `dotProduct_backwardEulerForwardBlock_add_transpose_succ`,
  `posDef_backwardEulerForwardBlock_add_transpose`.
- Trapezoidal operators: `trapezoidalWeightDiag`, `trapezoidalWeightDiag_def`,
  `isSymm_trapezoidalWeightDiag`, `posDef_trapezoidalWeightDiag`, `trapezoidalPrimalBlock`,
  `trapezoidalPrimalBlock_def`, `isSymm_trapezoidalPrimalBlock`,
  `posSemidef_trapezoidalPrimalBlock`, `posDef_trapezoidalPrimalBlock`, `trapezoidalForwardBlock`,
  `trapezoidalForwardBlock_def`, `trapezoidalForwardBlock_transpose_apply`, `trapezoidalKKTMatrix`,
  `trapezoidalKKTMatrix_def`, `trapezoidalKKTMatrix_mulVec_sumElim`, `isSymm_trapezoidalKKTMatrix`,
  `posDef_trapezoidalKKTSchur`, `isUnit_trapezoidalKKTMatrix`, `det_trapezoidalKKTMatrix`,
  `existsUnique_trapezoidalKKTMatrix_mulVec`,
  `dotProduct_trapezoidalForwardBlock_add_transpose_succ`,
  `posDef_trapezoidalForwardBlock_add_transpose`.
- Witnesses: `exists_backwardEuler_and_trapezoidal_fin_two_witness`,
  `exists_semiDiscreteKKT_optimal_witness`.
## Source correspondence

- Corresponds to `Control_Class.tex`, Section 2:
- Eqs. (3) and (4): `instationaryCostL2`, `instationaryCostL2_nonneg`,
  `instationaryCostL2_eq_zero_iff`.
- Eqs. (6) and (7): `semiDiscreteCost`, `IsSemiDiscreteFeasible`, `IsSemiDiscreteKKTSol`,
  `integral_cross_eq_zero_of_isSemiDiscreteKKTSol`,
  `semiDiscreteCost_eq_add_of_isSemiDiscreteKKTSol`, `semiDiscreteCost_le_of_isSemiDiscreteKKTSol`,
  `semiDiscreteCost_eq_iff_of_isSemiDiscreteKKTSol`.
- Eq. (8) (instationary backward-Euler and trapezoidal all-at-once systems,
  `Control_Class.tex`, lines 386–430 and 561–573): `backwardEulerPrimalBlock`,
  `backwardEulerForwardBlock`, `backwardEulerKKTMatrix`,
  `posDef_backwardEulerForwardBlock_add_transpose`, `trapezoidalWeightDiag`,
  `trapezoidalPrimalBlock`, `trapezoidalForwardBlock`, `trapezoidalKKTMatrix`,
  `posDef_trapezoidalForwardBlock_add_transpose`.
-/

public section

namespace Papers.arxiv_2408_17312

open Matrix MeasureTheory
open scoped Kronecker

/-! ### Private Algebraic, Calculus, and Block-Bidiagonal Helpers -/

section PrivateHelpers

private lemma instat_posSemidef_quad_nonneg {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.PosSemidef) (x : n → ℝ) : 0 ≤ x ⬝ᵥ (M *ᵥ x) := by
  simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg x

private lemma instat_posDef_quad_pos {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.PosDef) {x : n → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ (M *ᵥ x) := by
  simpa only [star_trivial] using hM.dotProduct_mulVec_pos hx

private lemma instat_isSymm_smul {n : Type*} {M : Matrix n n ℝ} (hM : M.IsSymm) (c : ℝ) :
    (c • M).IsSymm := by
  rw [Matrix.IsSymm, transpose_smul, hM.eq]

private lemma instat_mulVec_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

private lemma instat_dotProduct_mulVec_comm {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.IsSymm) (x y : n → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq, dotProduct_comm]

private lemma instat_quadForm_add {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.IsSymm)
    (x y : n → ℝ) :
    (x + y) ⬝ᵥ (M *ᵥ (x + y)) =
      x ⬝ᵥ (M *ᵥ x) + 2 * (x ⬝ᵥ (M *ᵥ y)) + y ⬝ᵥ (M *ᵥ y) := by
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
    instat_dotProduct_mulVec_comm hM y x]
  ring

private lemma instat_quadForm_sub {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.IsSymm)
    (x y : n → ℝ) :
    (x - y) ⬝ᵥ (M *ᵥ (x - y)) =
      x ⬝ᵥ (M *ᵥ x) - 2 * (x ⬝ᵥ (M *ᵥ y)) + y ⬝ᵥ (M *ᵥ y) := by
  have h := instat_quadForm_add hM x (-y)
  simp only [← sub_eq_add_neg, mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg] at h
  linarith

private lemma continuousOn_of_hasDerivWithinAt_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f df : ℝ → E} {a b : ℝ}
    (h : ∀ t ∈ Set.Icc a b, HasDerivWithinAt f (df t) (Set.Icc a b) t) :
    ContinuousOn f (Set.Icc a b) := fun t ht ↦ (h t ht).continuousWithinAt

private lemma continuousOn_const_smul_pi {n : Type*} (c : ℝ) {φ : ℝ → n → ℝ} {s : Set ℝ}
    (hφ : ContinuousOn φ s) : ContinuousOn (fun t ↦ c • φ t) s :=
  continuousOn_pi.mpr fun i ↦ continuousOn_const.mul (continuousOn_pi.mp hφ i)

private lemma continuousOn_dotProduct_mulVec {n : Type*} [Fintype n] (M : Matrix n n ℝ)
    {φ ψ : ℝ → n → ℝ} {s : Set ℝ} (hφ : ContinuousOn φ s) (hψ : ContinuousOn ψ s) :
    ContinuousOn (fun t ↦ φ t ⬝ᵥ (M *ᵥ ψ t)) s := by
  have hsum : (fun t ↦ φ t ⬝ᵥ (M *ᵥ ψ t)) = fun t ↦ ∑ i : n, φ t i * ∑ j : n, M i j * ψ t j := by
    ext t; simp only [dotProduct, mulVec]
  rw [hsum]
  refine continuousOn_finsetSum Finset.univ fun i _ ↦ (continuousOn_pi.mp hφ i).mul ?_
  exact continuousOn_finsetSum Finset.univ fun j _ ↦
    continuousOn_const.mul (continuousOn_pi.mp hψ j)

private lemma hasDerivWithinAt_dotProduct_mulVec {n : Type*} [Fintype n] (M : Matrix n n ℝ)
    {φ ψ : ℝ → n → ℝ} {dφ dψ : n → ℝ} {s : Set ℝ} {t : ℝ}
    (hφ : HasDerivWithinAt φ dφ s t) (hψ : HasDerivWithinAt ψ dψ s t) :
    HasDerivWithinAt (fun τ ↦ φ τ ⬝ᵥ (M *ᵥ ψ τ)) (dφ ⬝ᵥ (M *ᵥ ψ t) + φ t ⬝ᵥ (M *ᵥ dψ)) s t := by
  have hsum : (fun τ ↦ φ τ ⬝ᵥ (M *ᵥ ψ τ)) = fun τ ↦ ∑ i : n, φ τ i * ∑ j : n, M i j * ψ τ j := by
    ext τ; simp only [dotProduct, mulVec]
  have hd : dφ ⬝ᵥ (M *ᵥ ψ t) + φ t ⬝ᵥ (M *ᵥ dψ) =
      ∑ i : n, (dφ i * ∑ j : n, M i j * ψ t j + φ t i * ∑ j : n, M i j * dψ j) := by
    simp only [dotProduct, mulVec, Finset.sum_add_distrib]
  rw [hsum, hd]
  refine HasDerivWithinAt.fun_sum fun i _ ↦ (hasDerivWithinAt_pi.mp hφ i).fun_mul ?_
  exact HasDerivWithinAt.fun_sum fun j _ ↦ (hasDerivWithinAt_pi.mp hψ j).const_mul (M i j)

private lemma eq_zero_on_Icc_of_integral_eq_zero {tf : ℝ} (htf : 0 < tf) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc 0 tf)) (hg_nonneg : ∀ t ∈ Set.Icc 0 tf, 0 ≤ g t)
    (hint : ∫ t in (0 : ℝ)..tf, g t = 0) : ∀ t ∈ Set.Icc 0 tf, g t = 0 := by
  intro t₀ ht₀; by_contra hne
  have hpos_t₀ : 0 < g t₀ := lt_of_le_of_ne (hg_nonneg t₀ ht₀) (Ne.symm hne)
  have hpos_int := intervalIntegral.integral_pos htf hg_cont
    (fun t ht ↦ hg_nonneg t (Set.Ioc_subset_Icc_self ht)) ⟨t₀, ht₀, hpos_t₀⟩
  linarith

private lemma posDef_stabilizedSchur_inv_smul {m : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m m ℝ} (hA : A.PosDef) {β : ℝ} (hβ : 0 < β) :
    (stabilizedSchur A B ((1 / β) • A)).PosDef := by
  have hS := hA.smul (one_div_pos.mpr hβ)
  exact (hA.posDef_stabilizedSchur_iff hS.posSemidef).mpr fun _ _ hSq ↦
    hS.mulVec_injective (by simpa only [mulVec_zero] using hSq)

private lemma existsUnique_mulVec_of_isUnit {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : IsUnit A) (b : m → ℝ) : ∃! x : m → ℝ, A *ᵥ x = b := by
  obtain ⟨M, hM⟩ := hA
  refine ⟨(↑M⁻¹ : Matrix m m ℝ) *ᵥ b, ?_, fun x hx ↦ ?_⟩
  · dsimp only; rw [← hM, mulVec_mulVec, Units.mul_inv, one_mulVec]
  · rw [← hx, ← hM, mulVec_mulVec, Units.inv_mul, one_mulVec]

private lemma dotProduct_add_transpose_eq_two_mul {m : Type*} [Fintype m]
    (B : Matrix m m ℝ) (x : m → ℝ) : x ⬝ᵥ ((B + Bᵀ) *ᵥ x) = 2 * (x ⬝ᵥ (B *ᵥ x)) := by
  have htr : x ⬝ᵥ (Bᵀ *ᵥ x) = x ⬝ᵥ (B *ᵥ x) := by
    rw [← instat_mulVec_dotProduct, dotProduct_comm]
  rw [add_mulVec, dotProduct_add, htr]; ring

private lemma blockLowerBidiag_quadForm {n : Type*} [Fintype n] (P Q : Matrix n n ℝ)
    (m : ℕ) (v : Fin (m + 1) × n → ℝ) :
    v ⬝ᵥ (Matrix.of (fun (ip jq : Fin (m + 1) × n) ↦
      if ip.1.1 = jq.1.1 then P ip.2 jq.2
      else if jq.1.1 + 1 = ip.1.1 then Q ip.2 jq.2
      else 0) *ᵥ v) =
      (∑ k : Fin (m + 1), (fun p ↦ v (k, p)) ⬝ᵥ (P *ᵥ fun p ↦ v (k, p))) +
        ∑ k : Fin m, (fun p ↦ v (k.succ, p)) ⬝ᵥ (Q *ᵥ fun p ↦ v (k.castSucc, p)) := by
  let L : Matrix (Fin (m + 1) × n) (Fin (m + 1) × n) ℝ :=
    Matrix.of fun ip jq ↦
      if ip.1.1 = jq.1.1 then P ip.2 jq.2
      else if jq.1.1 + 1 = ip.1.1 then Q ip.2 jq.2 else 0
  let vk : Fin (m + 1) → n → ℝ := fun k p ↦ v (k, p)
  have hexpand : v ⬝ᵥ (L *ᵥ v) =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (if i.1 = j.1 then vk i ⬝ᵥ (P *ᵥ vk j)
         else if j.1 + 1 = i.1 then vk i ⬝ᵥ (Q *ᵥ vk j) else 0) := by
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, Finset.mul_sum, L, of_apply, vk]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i.1 = j.1
    · simp only [hij, ↓reduceIte]
    · by_cases hji : j.1 + 1 = i.1
      · simp only [hij, hji, ↓reduceIte]
      · simp only [hij, hji, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero]
  change v ⬝ᵥ (L *ᵥ v) = _
  rw [hexpand, Fin.sum_univ_succ]
  have hzero : (∑ j : Fin (m + 1),
      (if (0 : Fin (m + 1)).1 = j.1 then vk 0 ⬝ᵥ (P *ᵥ vk j)
       else if j.1 + 1 = (0 : Fin (m + 1)).1 then vk 0 ⬝ᵥ (Q *ᵥ vk j) else 0)) =
      vk 0 ⬝ᵥ (P *ᵥ vk 0) := by
    have hcongr : ∀ j : Fin (m + 1),
        (if (0 : Fin (m + 1)).1 = j.1 then vk 0 ⬝ᵥ (P *ᵥ vk j)
         else if j.1 + 1 = (0 : Fin (m + 1)).1 then vk 0 ⬝ᵥ (Q *ᵥ vk j) else 0) =
        if j = 0 then vk 0 ⬝ᵥ (P *ᵥ vk 0) else 0 := fun j ↦ by
      by_cases hj : j = 0
      · subst hj; simp only [↓reduceIte]
      · have hj1 : (0 : Fin (m + 1)).1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
        have hj2 : j.1 + 1 ≠ (0 : Fin (m + 1)).1 := Nat.succ_ne_zero j.1
        simp only [hj1, hj2, hj, ↓reduceIte]
    simp_rw [hcongr]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsucc : ∀ k : Fin m,
      (∑ j : Fin (m + 1),
        (if (k.succ).1 = j.1 then vk k.succ ⬝ᵥ (P *ᵥ vk j)
         else if j.1 + 1 = (k.succ).1 then vk k.succ ⬝ᵥ (Q *ᵥ vk j) else 0)) =
        vk k.succ ⬝ᵥ (P *ᵥ vk k.succ) + vk k.succ ⬝ᵥ (Q *ᵥ vk k.castSucc) := fun k ↦ by
    have hcongr : ∀ j : Fin (m + 1),
        (if (k.succ).1 = j.1 then vk k.succ ⬝ᵥ (P *ᵥ vk j)
         else if j.1 + 1 = (k.succ).1 then vk k.succ ⬝ᵥ (Q *ᵥ vk j) else 0) =
        (if j = k.succ then vk k.succ ⬝ᵥ (P *ᵥ vk k.succ) else 0) +
          (if j = k.castSucc then vk k.succ ⬝ᵥ (Q *ᵥ vk k.castSucc) else 0) := fun j ↦ by
      by_cases hj1 : j = k.succ
      · subst hj1
        have hne : k.succ ≠ k.castSucc := fun h ↦ by
          have hv := congrArg Fin.val h; simp only [Fin.val_succ, Fin.val_castSucc] at hv; omega
        simp only [↓reduceIte, hne, add_zero]
      · by_cases hj2 : j = k.castSucc
        · subst hj2
          have h1 : (k.succ).1 ≠ (k.castSucc).1 := by
            simp only [Fin.val_succ, Fin.val_castSucc]; omega
          have h2 : (k.castSucc).1 + 1 = (k.succ).1 := by
            simp only [Fin.val_succ, Fin.val_castSucc]
          simp only [h1, h2, hj1, ↓reduceIte, zero_add]
        · have h1 : (k.succ).1 ≠ j.1 := fun h ↦ hj1 (Fin.ext h.symm)
          have h2 : j.1 + 1 ≠ (k.succ).1 := fun h ↦ hj2 <| Fin.ext <| by
            simp only [Fin.val_succ] at h; simp only [Fin.val_castSucc]; omega
          simp only [h1, h2, hj1, hj2, ↓reduceIte, add_zero]
    simp_rw [hcongr, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hzero]
  simp_rw [hsucc, Finset.sum_add_distrib]
  rw [Fin.sum_univ_succ]
  dsimp only [vk]
  ring

private lemma sum_quadForm_sub_telescoping {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.IsSymm) (m : ℕ) (vk : Fin (m + 1) → n → ℝ) :
    vk 0 ⬝ᵥ (M *ᵥ vk 0) +
      (∑ k : Fin m, (vk k.succ - vk k.castSucc) ⬝ᵥ (M *ᵥ (vk k.succ - vk k.castSucc))) +
      vk (Fin.last m) ⬝ᵥ (M *ᵥ vk (Fin.last m)) =
    2 * (∑ k : Fin (m + 1), vk k ⬝ᵥ (M *ᵥ vk k)) -
      2 * ∑ k : Fin m, vk k.succ ⬝ᵥ (M *ᵥ vk k.castSucc) := by
  have hdiff := fun k : Fin m ↦ instat_quadForm_sub hM (vk k.succ) (vk k.castSucc)
  simp_rw [hdiff, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum]
  have h1 := Fin.sum_univ_succ (fun k : Fin (m + 1) ↦ vk k ⬝ᵥ (M *ᵥ vk k))
  have h2 := Fin.sum_univ_castSucc (fun k : Fin (m + 1) ↦ vk k ⬝ᵥ (M *ᵥ vk k))
  linarith

private lemma sum_quadForm_add_telescoping {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.IsSymm) (m : ℕ) (vk : Fin (m + 1) → n → ℝ) :
    vk 0 ⬝ᵥ (M *ᵥ vk 0) +
      (∑ k : Fin m, (vk k.succ + vk k.castSucc) ⬝ᵥ (M *ᵥ (vk k.succ + vk k.castSucc))) +
      vk (Fin.last m) ⬝ᵥ (M *ᵥ vk (Fin.last m)) =
    2 * (∑ k : Fin (m + 1), vk k ⬝ᵥ (M *ᵥ vk k)) +
      2 * ∑ k : Fin m, vk k.succ ⬝ᵥ (M *ᵥ vk k.castSucc) := by
  have hadd := fun k : Fin m ↦ instat_quadForm_add hM (vk k.succ) (vk k.castSucc)
  simp_rw [hadd, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 := Fin.sum_univ_succ (fun k : Fin (m + 1) ↦ vk k ⬝ᵥ (M *ᵥ vk k))
  have h2 := Fin.sum_univ_castSucc (fun k : Fin (m + 1) ↦ vk k ⬝ᵥ (M *ᵥ vk k))
  linarith

private lemma eq_zero_of_telescoping_quadForm_eq_zero {n : Type*} [Fintype n]
    {Mv : Matrix n n ℝ} (hMv : Mv.PosDef) {m : ℕ} {v : Fin (m + 1) × n → ℝ}
    (hz0 : (fun p ↦ v (0, p)) ⬝ᵥ (Mv *ᵥ fun p ↦ v (0, p)) = 0)
    (hzmid : (∑ k : Fin m,
      ((fun p ↦ v (k.succ, p)) - fun p ↦ v (k.castSucc, p)) ⬝ᵥ
        (Mv *ᵥ ((fun p ↦ v (k.succ, p)) - fun p ↦ v (k.castSucc, p)))) = 0) :
    v = 0 := by
  let vk : Fin (m + 1) → n → ℝ := fun k p ↦ v (k, p)
  have hvk0 : vk 0 = 0 := by
    by_contra hne; linarith [instat_posDef_quad_pos hMv hne, hz0]
  have hstep : ∀ k : Fin m, vk k.succ = vk k.castSucc := fun k ↦ by
    have hk0 : (vk k.succ - vk k.castSucc) ⬝ᵥ (Mv *ᵥ (vk k.succ - vk k.castSucc)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        instat_posSemidef_quad_nonneg hMv.posSemidef (vk i.succ - vk i.castSucc)).mp hzmid k
        (Finset.mem_univ k)
    refine sub_eq_zero.mp ?_
    by_contra hne; linarith [instat_posDef_quad_pos hMv hne]
  have hall : ∀ k : Fin (m + 1), vk k = 0 :=
    Fin.induction hvk0 fun k ih ↦ by rw [hstep k, ih]
  ext ⟨k, p⟩
  exact congrFun (hall k) p

end PrivateHelpers

/-! ### 1. Continuous Space–Time Distributed Cost Functional -/

section ContinuousInstationaryCost

/-- Continuous space–time distributed $L^2(\Omega)$ optimal control cost functional
`J_t(v, u) = ∫ t in 0..tf, ((1 / 2) * ‖v t - vd t‖ ^ 2 + (β / 2) * ‖u t‖ ^ 2)` on
`ℝ → MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict Ω)`. -/
@[nolint defsWithUnderscore]
noncomputable def instationaryCostL2 {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (tf : ℝ)
    (vd : ℝ → Lp ℝ 2 (volume.restrict Ω)) (β : ℝ)
    (v u : ℝ → Lp ℝ 2 (volume.restrict Ω)) : ℝ :=
  ∫ t in (0 : ℝ)..tf, ((1 / 2 : ℝ) * ‖v t - vd t‖ ^ 2 + (β / 2 : ℝ) * ‖u t‖ ^ 2)

/-- Definitional unfolding of `instationaryCostL2`. -/
theorem instationaryCostL2_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (tf : ℝ)
    (vd : ℝ → Lp ℝ 2 (volume.restrict Ω)) (β : ℝ)
    (v u : ℝ → Lp ℝ 2 (volume.restrict Ω)) :
    instationaryCostL2 Ω tf vd β v u =
      ∫ t in (0 : ℝ)..tf, ((1 / 2 : ℝ) * ‖v t - vd t‖ ^ 2 + (β / 2 : ℝ) * ‖u t‖ ^ 2) := by rfl

@[simp] theorem instationaryCostL2_zero_time {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (vd v u : ℝ → Lp ℝ 2 (volume.restrict Ω)) (β : ℝ) :
    instationaryCostL2 Ω 0 vd β v u = 0 := by
  rw [instationaryCostL2_def, intervalIntegral.integral_same]

@[simp] theorem instationaryCostL2_self_zero {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (tf : ℝ)
    (vd : ℝ → Lp ℝ 2 (volume.restrict Ω)) (β : ℝ) :
    instationaryCostL2 Ω tf vd β vd 0 = 0 := by
  simp only [instationaryCostL2_def, Pi.zero_apply, sub_self, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
    intervalIntegral.integral_zero]

/-- Nonnegativity of `instationaryCostL2` for `0 ≤ tf` and `0 ≤ β`. -/
theorem instationaryCostL2_nonneg {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) {tf : ℝ}
    (htf : 0 ≤ tf) (vd : ℝ → Lp ℝ 2 (volume.restrict Ω)) {β : ℝ} (hβ : 0 ≤ β)
    (v u : ℝ → Lp ℝ 2 (volume.restrict Ω)) :
    0 ≤ instationaryCostL2 Ω tf vd β v u := by
  rw [instationaryCostL2_def]
  exact intervalIntegral.integral_nonneg htf fun _ _ ↦ by positivity

/-- For `0 < tf`, `0 < β`, and trajectories continuous on `Set.Icc 0 tf`,
`instationaryCostL2 Ω tf vd β v u = 0` holds if and only if `v t = vd t` and `u t = 0` for all
`t ∈ Set.Icc 0 tf`. -/
theorem instationaryCostL2_eq_zero_iff {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) {tf : ℝ}
    (htf : 0 < tf) {vd v u : ℝ → Lp ℝ 2 (volume.restrict Ω)} {β : ℝ} (hβ : 0 < β)
    (hvd : ContinuousOn vd (Set.Icc 0 tf)) (hv : ContinuousOn v (Set.Icc 0 tf))
    (hu : ContinuousOn u (Set.Icc 0 tf)) :
    instationaryCostL2 Ω tf vd β v u = 0 ↔
      ∀ t ∈ Set.Icc 0 tf, v t = vd t ∧ u t = 0 := by
  rw [instationaryCostL2_def]
  constructor
  · intro hint t ht
    have hcont : ContinuousOn
        (fun s ↦ (1 / 2 : ℝ) * ‖v s - vd s‖ ^ 2 + (β / 2 : ℝ) * ‖u s‖ ^ 2) (Set.Icc 0 tf) :=
      (continuousOn_const.mul (((hv.sub hvd).norm).pow 2)).add
        (continuousOn_const.mul ((hu.norm).pow 2))
    have hzero := eq_zero_on_Icc_of_integral_eq_zero htf hcont (fun _ _ ↦ by positivity) hint t ht
    have h1 : 0 ≤ (1 / 2 : ℝ) * ‖v t - vd t‖ ^ 2 := by positivity
    have h2 : 0 ≤ (β / 2 : ℝ) * ‖u t‖ ^ 2 := by positivity
    have hz1 : (1 / 2 : ℝ) * ‖v t - vd t‖ ^ 2 = 0 := by linarith
    have hz2 : (β / 2 : ℝ) * ‖u t‖ ^ 2 = 0 := by linarith
    have hvt : ‖v t - vd t‖ = 0 := by nlinarith
    have hut : ‖u t‖ = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hz2).resolve_left (by positivity))
    exact ⟨sub_eq_zero.mp (norm_eq_zero.mp hvt), norm_eq_zero.mp hut⟩
  · intro h
    have hcongr : Set.EqOn
        (fun t ↦ (1 / 2 : ℝ) * ‖v t - vd t‖ ^ 2 + (β / 2 : ℝ) * ‖u t‖ ^ 2)
        (fun _ ↦ (0 : ℝ)) (Set.uIcc 0 tf) := by
      rw [Set.uIcc_of_le htf.le]
      intro t ht
      rcases h t ht with ⟨hvt, hut⟩
      simp only [hvt, hut, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, add_zero]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]

end ContinuousInstationaryCost

/-! ### 2. Semi-Discrete Method-of-Lines Control & Continuous-in-Time KKT Optimality -/

section SemiDiscreteKKT

variable {n : Type*} [Fintype n]

/-- Semi-discrete method-of-lines space–time cost functional on `[0, tf]`, integrating the
`Mv`-weighted state tracking and `β`-weighted control quadratic forms. -/
@[nolint defsWithUnderscore]
noncomputable def semiDiscreteCost (Mv : Matrix n n ℝ) (tf : ℝ) (vd : ℝ → n → ℝ) (β : ℝ)
    (v u : ℝ → n → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..tf,
    ((1 / 2 : ℝ) * ((v t - vd t) ⬝ᵥ (Mv *ᵥ (v t - vd t))) +
      (β / 2 : ℝ) * (u t ⬝ᵥ (Mv *ᵥ u t)))

/-- Definitional unfolding of `semiDiscreteCost`. -/
theorem semiDiscreteCost_def (Mv : Matrix n n ℝ) (tf : ℝ) (vd : ℝ → n → ℝ) (β : ℝ)
    (v u : ℝ → n → ℝ) :
    semiDiscreteCost Mv tf vd β v u =
      ∫ t in (0 : ℝ)..tf,
        ((1 / 2 : ℝ) * ((v t - vd t) ⬝ᵥ (Mv *ᵥ (v t - vd t))) +
          (β / 2 : ℝ) * (u t ⬝ᵥ (Mv *ᵥ u t))) := by rfl

@[simp] theorem semiDiscreteCost_zero_time (Mv : Matrix n n ℝ) (vd v u : ℝ → n → ℝ) (β : ℝ) :
    semiDiscreteCost Mv 0 vd β v u = 0 := by
  rw [semiDiscreteCost_def, intervalIntegral.integral_same]

@[simp] theorem semiDiscreteCost_self_zero (Mv : Matrix n n ℝ) (tf : ℝ) (vd : ℝ → n → ℝ) (β : ℝ) :
    semiDiscreteCost Mv tf vd β vd 0 = 0 := by
  simp only [semiDiscreteCost_def, Pi.zero_apply, sub_self, mulVec_zero, dotProduct_zero,
    mul_zero, add_zero, intervalIntegral.integral_zero]

/-- Nonnegativity of `semiDiscreteCost` when `Mv.PosSemidef`, `0 ≤ tf`,
and `0 ≤ β`. -/
theorem semiDiscreteCost_nonneg {Mv : Matrix n n ℝ} (hMv : Mv.PosSemidef) {tf : ℝ}
    (htf : 0 ≤ tf) (vd : ℝ → n → ℝ) {β : ℝ} (hβ : 0 ≤ β) (v u : ℝ → n → ℝ) :
    0 ≤ semiDiscreteCost Mv tf vd β v u := by
  rw [semiDiscreteCost_def]
  refine intervalIntegral.integral_nonneg htf fun t _ ↦ ?_
  have h1 := instat_posSemidef_quad_nonneg hMv (v t - vd t)
  have h2 := instat_posSemidef_quad_nonneg hMv (u t)
  positivity

/-- For `0 < tf`, `Mv.PosDef`, `0 < β`, and trajectories continuous on `Set.Icc 0 tf`,
`semiDiscreteCost Mv tf vd β v u = 0` holds if and only if `v t = vd t` and `u t = 0` for all
`t ∈ Set.Icc 0 tf`. -/
theorem semiDiscreteCost_eq_zero_iff {Mv : Matrix n n ℝ} (hMv : Mv.PosDef) {tf : ℝ}
    (htf : 0 < tf) {vd v u : ℝ → n → ℝ} {β : ℝ} (hβ : 0 < β)
    (hvd : ContinuousOn vd (Set.Icc 0 tf)) (hv : ContinuousOn v (Set.Icc 0 tf))
    (hu : ContinuousOn u (Set.Icc 0 tf)) :
    semiDiscreteCost Mv tf vd β v u = 0 ↔
      ∀ t ∈ Set.Icc 0 tf, v t = vd t ∧ u t = 0 := by
  rw [semiDiscreteCost_def]
  constructor
  · intro hint t ht
    have hcont : ContinuousOn
        (fun s ↦ (1 / 2 : ℝ) * ((v s - vd s) ⬝ᵥ (Mv *ᵥ (v s - vd s))) +
          (β / 2 : ℝ) * (u s ⬝ᵥ (Mv *ᵥ u s))) (Set.Icc 0 tf) :=
      (continuousOn_const.mul (continuousOn_dotProduct_mulVec Mv (hv.sub hvd) (hv.sub hvd))).add
        (continuousOn_const.mul (continuousOn_dotProduct_mulVec Mv hu hu))
    have hnonneg : ∀ s ∈ Set.Icc 0 tf,
        0 ≤ (1 / 2 : ℝ) * ((v s - vd s) ⬝ᵥ (Mv *ᵥ (v s - vd s))) +
          (β / 2 : ℝ) * (u s ⬝ᵥ (Mv *ᵥ u s)) := fun s _ ↦ by
      have h1 := instat_posSemidef_quad_nonneg hMv.posSemidef (v s - vd s)
      have h2 := instat_posSemidef_quad_nonneg hMv.posSemidef (u s)
      positivity
    have hzero := eq_zero_on_Icc_of_integral_eq_zero htf hcont hnonneg hint t ht
    have h1 : 0 ≤ (1 / 2 : ℝ) * ((v t - vd t) ⬝ᵥ (Mv *ᵥ (v t - vd t))) := by
      have := instat_posSemidef_quad_nonneg hMv.posSemidef (v t - vd t); positivity
    have h2 : 0 ≤ (β / 2 : ℝ) * (u t ⬝ᵥ (Mv *ᵥ u t)) := by
      have := instat_posSemidef_quad_nonneg hMv.posSemidef (u t); positivity
    have hq1 : (v t - vd t) ⬝ᵥ (Mv *ᵥ (v t - vd t)) = 0 := by linarith
    have hq2 : u t ⬝ᵥ (Mv *ᵥ u t) = 0 := by nlinarith
    have hvt : v t - vd t = 0 := by
      by_contra hne; linarith [instat_posDef_quad_pos hMv hne]
    have hut : u t = 0 := by
      by_contra hne; linarith [instat_posDef_quad_pos hMv hne]
    exact ⟨sub_eq_zero.mp hvt, hut⟩
  · intro h
    have hcongr : Set.EqOn
        (fun s ↦ (1 / 2 : ℝ) * ((v s - vd s) ⬝ᵥ (Mv *ᵥ (v s - vd s))) +
          (β / 2 : ℝ) * (u s ⬝ᵥ (Mv *ᵥ u s)))
        (fun _ ↦ (0 : ℝ)) (Set.uIcc 0 tf) := by
      rw [Set.uIcc_of_le htf.le]
      intro s hs
      rcases h s hs with ⟨hvs, hus⟩
      simp only [hvs, hus, sub_self, mulVec_zero, dotProduct_zero, mul_zero, add_zero]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]

/-- Method-of-lines semi-discrete ODE state constraint on `[0, tf]` with initial state `v₀`:
`v 0 = v₀` and `Mv *ᵥ dv t + D *ᵥ v t = Mv *ᵥ u t + f t` with `HasDerivWithinAt v (dv t)` on
`Set.Icc 0 tf`. -/
@[nolint defsWithUnderscore]
def IsSemiDiscreteFeasible (Mv D : Matrix n n ℝ) (f : ℝ → n → ℝ) (tf : ℝ) (v₀ : n → ℝ)
    (v dv u : ℝ → n → ℝ) : Prop :=
  v 0 = v₀ ∧ ∀ t ∈ Set.Icc 0 tf,
    HasDerivWithinAt v (dv t) (Set.Icc 0 tf) t ∧
      Mv *ᵥ dv t + D *ᵥ v t = Mv *ᵥ u t + f t

/-- Definitional unfolding of `IsSemiDiscreteFeasible`. -/
theorem isSemiDiscreteFeasible_def (Mv D : Matrix n n ℝ) (f : ℝ → n → ℝ) (tf : ℝ) (v₀ : n → ℝ)
    (v dv u : ℝ → n → ℝ) :
    IsSemiDiscreteFeasible Mv D f tf v₀ v dv u ↔
      v 0 = v₀ ∧ ∀ t ∈ Set.Icc 0 tf,
        HasDerivWithinAt v (dv t) (Set.Icc 0 tf) t ∧ Mv *ᵥ dv t + D *ᵥ v t = Mv *ᵥ u t + f t := by
  rfl

@[grind =] theorem isSemiDiscreteFeasible_iff (Mv D : Matrix n n ℝ) (f : ℝ → n → ℝ)
    (tf : ℝ) (v₀ : n → ℝ) (v dv u : ℝ → n → ℝ) :
    IsSemiDiscreteFeasible Mv D f tf v₀ v dv u ↔
      v 0 = v₀ ∧ ∀ t ∈ Set.Icc 0 tf,
        HasDerivWithinAt v (dv t) (Set.Icc 0 tf) t ∧ Mv *ᵥ dv t + D *ᵥ v t = Mv *ᵥ u t + f t := by
  rfl

private lemma IsSemiDiscreteFeasible.continuousOn_state {Mv D : Matrix n n ℝ}
    {f : ℝ → n → ℝ} {tf : ℝ} {v₀ : n → ℝ} {v dv u : ℝ → n → ℝ}
    (h : IsSemiDiscreteFeasible Mv D f tf v₀ v dv u) : ContinuousOn v (Set.Icc 0 tf) :=
  continuousOn_of_hasDerivWithinAt_Icc fun t ht ↦ (h.2 t ht).1

/-- Semi-discrete continuous-in-time KKT system on `[0, tf]` with initial state `v 0 = v₀` and
homogeneous terminal adjoint condition `ζ tf = 0`. -/
@[nolint defsWithUnderscore]
def IsSemiDiscreteKKTSol (Mv D : Matrix n n ℝ) (vd f : ℝ → n → ℝ) (tf : ℝ) (v₀ : n → ℝ)
    (β : ℝ) (v dv ζ dζ : ℝ → n → ℝ) : Prop :=
  v 0 = v₀ ∧ ζ tf = 0 ∧ ∀ t ∈ Set.Icc 0 tf,
    HasDerivWithinAt v (dv t) (Set.Icc 0 tf) t ∧
    HasDerivWithinAt ζ (dζ t) (Set.Icc 0 tf) t ∧
    Mv *ᵥ (v t - vd t) - Mv *ᵥ dζ t + Dᵀ *ᵥ ζ t = 0 ∧
    Mv *ᵥ dv t + D *ᵥ v t - (1 / β) • (Mv *ᵥ ζ t) - f t = 0

/-- Definitional unfolding of `IsSemiDiscreteKKTSol`. -/
theorem isSemiDiscreteKKTSol_def (Mv D : Matrix n n ℝ) (vd f : ℝ → n → ℝ) (tf : ℝ)
    (v₀ : n → ℝ) (β : ℝ) (v dv ζ dζ : ℝ → n → ℝ) :
    IsSemiDiscreteKKTSol Mv D vd f tf v₀ β v dv ζ dζ ↔
      v 0 = v₀ ∧ ζ tf = 0 ∧ ∀ t ∈ Set.Icc 0 tf,
        HasDerivWithinAt v (dv t) (Set.Icc 0 tf) t ∧
        HasDerivWithinAt ζ (dζ t) (Set.Icc 0 tf) t ∧
        Mv *ᵥ (v t - vd t) - Mv *ᵥ dζ t + Dᵀ *ᵥ ζ t = 0 ∧
        Mv *ᵥ dv t + D *ᵥ v t - (1 / β) • (Mv *ᵥ ζ t) - f t = 0 := by rfl

@[grind =] theorem isSemiDiscreteKKTSol_iff (Mv D : Matrix n n ℝ) (vd f : ℝ → n → ℝ)
    (tf : ℝ) (v₀ : n → ℝ) (β : ℝ) (v dv ζ dζ : ℝ → n → ℝ) :
    IsSemiDiscreteKKTSol Mv D vd f tf v₀ β v dv ζ dζ ↔
      v 0 = v₀ ∧ ζ tf = 0 ∧ ∀ t ∈ Set.Icc 0 tf,
        HasDerivWithinAt v (dv t) (Set.Icc 0 tf) t ∧
        HasDerivWithinAt ζ (dζ t) (Set.Icc 0 tf) t ∧
        Mv *ᵥ (v t - vd t) - Mv *ᵥ dζ t + Dᵀ *ᵥ ζ t = 0 ∧
        Mv *ᵥ dv t + D *ᵥ v t - (1 / β) • (Mv *ᵥ ζ t) - f t = 0 := by rfl

private lemma IsSemiDiscreteKKTSol.continuousOn_state {Mv D : Matrix n n ℝ}
    {vd f : ℝ → n → ℝ} {tf : ℝ} {v₀ : n → ℝ} {β : ℝ} {v dv ζ dζ : ℝ → n → ℝ}
    (h : IsSemiDiscreteKKTSol Mv D vd f tf v₀ β v dv ζ dζ) :
    ContinuousOn v (Set.Icc 0 tf) :=
  continuousOn_of_hasDerivWithinAt_Icc fun t ht ↦ (h.2.2 t ht).1

private lemma IsSemiDiscreteKKTSol.continuousOn_adjoint {Mv D : Matrix n n ℝ}
    {vd f : ℝ → n → ℝ} {tf : ℝ} {v₀ : n → ℝ} {β : ℝ} {v dv ζ dζ : ℝ → n → ℝ}
    (h : IsSemiDiscreteKKTSol Mv D vd f tf v₀ β v dv ζ dζ) :
    ContinuousOn ζ (Set.Icc 0 tf) :=
  continuousOn_of_hasDerivWithinAt_Icc fun t ht ↦ (h.2.2 t ht).2.1

/-- Every solution `(vStar, dvStar, ζStar, dζStar)` of `IsSemiDiscreteKKTSol` yields a feasible
state-control trajectory `(vStar, dvStar, uStar)` with `uStar = fun t ↦ (1 / β) • ζStar t`. -/
theorem IsSemiDiscreteKKTSol.isSemiDiscreteFeasible {Mv D : Matrix n n ℝ}
    {vd f : ℝ → n → ℝ} {tf : ℝ} {v₀ : n → ℝ} {β : ℝ}
    {vStar dvStar ζStar dζStar uStar : ℝ → n → ℝ}
    (hKKT : IsSemiDiscreteKKTSol Mv D vd f tf v₀ β vStar dvStar ζStar dζStar)
    (huStar : uStar = fun t ↦ (1 / β) • ζStar t) :
    IsSemiDiscreteFeasible Mv D f tf v₀ vStar dvStar uStar := by
  refine ⟨hKKT.1, fun t ht ↦ ?_⟩
  rcases hKKT.2.2 t ht with ⟨hdv, _, _, hstate⟩
  refine ⟨hdv, ?_⟩
  rw [huStar, mulVec_smul]
  linear_combination hstate

/-- **Semi-discrete integration-by-parts orthogonality identity**: for `0 ≤ tf`, `Mv.PosDef`,
`0 < β`, a KKT trajectory `(vStar, dvStar, ζStar, dζStar)` with
`uStar = fun t ↦ (1 / β) • ζStar t`, and any feasible `(v, dv, u)`, if `dvStar`, `dζStar`, and
`dv` are continuous on `Set.Icc 0 tf`, then the first-variation cross integral vanishes. -/
theorem integral_cross_eq_zero_of_isSemiDiscreteKKTSol {Mv : Matrix n n ℝ} (hMv : Mv.PosDef)
    (D : Matrix n n ℝ) (vd f : ℝ → n → ℝ) {tf : ℝ} (htf : 0 ≤ tf) (v₀ : n → ℝ)
    {β : ℝ} (hβ : 0 < β) {vStar dvStar ζStar dζStar uStar v dv u : ℝ → n → ℝ}
    (huStar : uStar = fun t ↦ (1 / β) • ζStar t)
    (hKKT : IsSemiDiscreteKKTSol Mv D vd f tf v₀ β vStar dvStar ζStar dζStar)
    (hfeas : IsSemiDiscreteFeasible Mv D f tf v₀ v dv u)
    (hdvStar : ContinuousOn dvStar (Set.Icc 0 tf))
    (hdζStar : ContinuousOn dζStar (Set.Icc 0 tf))
    (hdv : ContinuousOn dv (Set.Icc 0 tf)) :
    ∫ t in (0 : ℝ)..tf,
      ((vStar t - vd t) ⬝ᵥ (Mv *ᵥ (v t - vStar t)) +
        β * (uStar t ⬝ᵥ (Mv *ᵥ (u t - uStar t)))) = 0 := by
  have hsymm : Mv.IsSymm := hMv.isHermitian.isSymm
  have hfeasStar := hKKT.isSemiDiscreteFeasible huStar
  let Φ : ℝ → ℝ := fun t ↦ ζStar t ⬝ᵥ (Mv *ᵥ (v t - vStar t))
  let dΦ : ℝ → ℝ := fun t ↦
    dζStar t ⬝ᵥ (Mv *ᵥ (v t - vStar t)) + ζStar t ⬝ᵥ (Mv *ᵥ (dv t - dvStar t))
  have hderivΦ : ∀ t ∈ Set.Icc 0 tf, HasDerivWithinAt Φ (dΦ t) (Set.Icc 0 tf) t := fun t ht ↦ by
    have hdiff_v : HasDerivWithinAt (fun τ ↦ v τ - vStar τ) (dv t - dvStar t) (Set.Icc 0 tf) t :=
      hasDerivWithinAt_pi.mpr fun i ↦
        (hasDerivWithinAt_pi.mp (hfeas.2 t ht).1 i).fun_sub
          (hasDerivWithinAt_pi.mp (hKKT.2.2 t ht).1 i)
    exact hasDerivWithinAt_dotProduct_mulVec Mv (hKKT.2.2 t ht).2.1 hdiff_v
  have hdΦ_cont : ContinuousOn dΦ (Set.Icc 0 tf) :=
    (continuousOn_dotProduct_mulVec Mv hdζStar
      (hfeas.continuousOn_state.sub hKKT.continuousOn_state)).add
      (continuousOn_dotProduct_mulVec Mv hKKT.continuousOn_adjoint (hdv.sub hdvStar))
  have hftc : ∫ t in (0 : ℝ)..tf, dΦ t = Φ tf - Φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htf
      (continuousOn_of_hasDerivWithinAt_Icc hderivΦ)
      (fun t ht ↦ (hderivΦ t (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      (hdΦ_cont.intervalIntegrable_of_Icc htf)
  have hΦ_tf : Φ tf = 0 := by simp only [Φ, hKKT.2.1, zero_dotProduct]
  have hΦ_0 : Φ 0 = 0 := by simp only [Φ, hfeas.1, hKKT.1, sub_self, mulVec_zero, dotProduct_zero]
  have hpointwise : Set.EqOn
      (fun t ↦ (vStar t - vd t) ⬝ᵥ (Mv *ᵥ (v t - vStar t)) +
        β * (uStar t ⬝ᵥ (Mv *ᵥ (u t - uStar t))))
      dΦ (Set.uIcc 0 tf) := by
    rw [Set.uIcc_of_le htf]
    intro t ht
    have hadj : Mv *ᵥ dζStar t = Mv *ᵥ (vStar t - vd t) + Dᵀ *ᵥ ζStar t := by
      linear_combination -((hKKT.2.2 t ht).2.2.1)
    have hdiff_ode : Mv *ᵥ (dv t - dvStar t) =
        Mv *ᵥ (u t - uStar t) - D *ᵥ (v t - vStar t) := by
      rw [mulVec_sub, mulVec_sub, mulVec_sub]
      linear_combination (hfeas.2 t ht).2 - (hfeasStar.2 t ht).2
    have hterm1 : dζStar t ⬝ᵥ (Mv *ᵥ (v t - vStar t)) =
        (vStar t - vd t) ⬝ᵥ (Mv *ᵥ (v t - vStar t)) + ζStar t ⬝ᵥ (D *ᵥ (v t - vStar t)) := by
      calc dζStar t ⬝ᵥ (Mv *ᵥ (v t - vStar t))
          = (v t - vStar t) ⬝ᵥ (Mv *ᵥ dζStar t) :=
              instat_dotProduct_mulVec_comm hsymm (dζStar t) (v t - vStar t)
        _ = (v t - vStar t) ⬝ᵥ (Mv *ᵥ (vStar t - vd t)) + (v t - vStar t) ⬝ᵥ (Dᵀ *ᵥ ζStar t) := by
              rw [hadj, dotProduct_add]
        _ = (vStar t - vd t) ⬝ᵥ (Mv *ᵥ (v t - vStar t)) + ζStar t ⬝ᵥ (D *ᵥ (v t - vStar t)) := by
              rw [instat_dotProduct_mulVec_comm hsymm (v t - vStar t) (vStar t - vd t),
                ← instat_mulVec_dotProduct D, dotProduct_comm _ (ζStar t)]
    have hterm2 : ζStar t ⬝ᵥ (Mv *ᵥ (dv t - dvStar t)) =
        β * (uStar t ⬝ᵥ (Mv *ᵥ (u t - uStar t))) - ζStar t ⬝ᵥ (D *ᵥ (v t - vStar t)) := by
      have hζ_eq : ζStar t = β • uStar t := by
        rw [huStar, smul_smul, mul_one_div_cancel hβ.ne', one_smul]
      rw [hdiff_ode, dotProduct_sub]
      conv_lhs => enter [1]; rw [hζ_eq, smul_dotProduct, smul_eq_mul]
    dsimp only [dΦ]
    linarith
  rw [intervalIntegral.integral_congr hpointwise, hftc, hΦ_tf, hΦ_0, sub_self]

/-- **Exact semi-discrete quadratic cost expansion**: for `0 ≤ tf`, `Mv.PosDef`, `0 < β`, a KKT
trajectory `(vStar, dvStar, ζStar, dζStar)` with `uStar = fun t ↦ (1 / β) • ζStar t`, and any
feasible `(v, dv, u)` with `vd`, `dvStar`, `dζStar`, `dv`, `u` continuous on `Set.Icc 0 tf`,
`semiDiscreteCost Mv tf vd β v u` equals `semiDiscreteCost Mv tf vd β vStar uStar` plus the
quadratic tracking-and-control excess integral. -/
theorem semiDiscreteCost_eq_add_of_isSemiDiscreteKKTSol {Mv : Matrix n n ℝ} (hMv : Mv.PosDef)
    (D : Matrix n n ℝ) (vd f : ℝ → n → ℝ) {tf : ℝ} (htf : 0 ≤ tf) (v₀ : n → ℝ)
    {β : ℝ} (hβ : 0 < β) {vStar dvStar ζStar dζStar uStar v dv u : ℝ → n → ℝ}
    (huStar : uStar = fun t ↦ (1 / β) • ζStar t)
    (hKKT : IsSemiDiscreteKKTSol Mv D vd f tf v₀ β vStar dvStar ζStar dζStar)
    (hfeas : IsSemiDiscreteFeasible Mv D f tf v₀ v dv u)
    (hvd : ContinuousOn vd (Set.Icc 0 tf)) (hdvStar : ContinuousOn dvStar (Set.Icc 0 tf))
    (hdζStar : ContinuousOn dζStar (Set.Icc 0 tf)) (hdv : ContinuousOn dv (Set.Icc 0 tf))
    (hu : ContinuousOn u (Set.Icc 0 tf)) :
    semiDiscreteCost Mv tf vd β v u =
      semiDiscreteCost Mv tf vd β vStar uStar +
        ∫ t in (0 : ℝ)..tf,
          ((1 / 2 : ℝ) * ((v t - vStar t) ⬝ᵥ (Mv *ᵥ (v t - vStar t))) +
            (β / 2 : ℝ) * ((u t - uStar t) ⬝ᵥ (Mv *ᵥ (u t - uStar t)))) := by
  have hsymm : Mv.IsSymm := hMv.isHermitian.isSymm
  have hv_cont := hfeas.continuousOn_state
  have hvS_cont := hKKT.continuousOn_state
  have huS_cont : ContinuousOn uStar (Set.Icc 0 tf) := by
    rw [huStar]; exact continuousOn_const_smul_pi (1 / β) hKKT.continuousOn_adjoint
  let gStar : ℝ → ℝ := fun t ↦
    (1 / 2 : ℝ) * ((vStar t - vd t) ⬝ᵥ (Mv *ᵥ (vStar t - vd t))) +
      (β / 2 : ℝ) * (uStar t ⬝ᵥ (Mv *ᵥ uStar t))
  let gCross : ℝ → ℝ := fun t ↦
    (vStar t - vd t) ⬝ᵥ (Mv *ᵥ (v t - vStar t)) + β * (uStar t ⬝ᵥ (Mv *ᵥ (u t - uStar t)))
  let gExc : ℝ → ℝ := fun t ↦
    (1 / 2 : ℝ) * ((v t - vStar t) ⬝ᵥ (Mv *ᵥ (v t - vStar t))) +
      (β / 2 : ℝ) * ((u t - uStar t) ⬝ᵥ (Mv *ᵥ (u t - uStar t)))
  have hgStar_int : IntervalIntegrable gStar volume 0 tf :=
    ((continuousOn_const.mul
      (continuousOn_dotProduct_mulVec Mv (hvS_cont.sub hvd) (hvS_cont.sub hvd))).add
      (continuousOn_const.mul
        (continuousOn_dotProduct_mulVec Mv huS_cont huS_cont))).intervalIntegrable_of_Icc htf
  have hgCross_int : IntervalIntegrable gCross volume 0 tf :=
    ((continuousOn_dotProduct_mulVec Mv (hvS_cont.sub hvd) (hv_cont.sub hvS_cont)).add
      (continuousOn_const.mul
        (continuousOn_dotProduct_mulVec Mv huS_cont (hu.sub huS_cont)))).intervalIntegrable_of_Icc
      htf
  have hgExc_int : IntervalIntegrable gExc volume 0 tf :=
    ((continuousOn_const.mul
      (continuousOn_dotProduct_mulVec Mv (hv_cont.sub hvS_cont) (hv_cont.sub hvS_cont))).add
      (continuousOn_const.mul
        (continuousOn_dotProduct_mulVec Mv (hu.sub huS_cont)
          (hu.sub huS_cont)))).intervalIntegrable_of_Icc htf
  have hsplit : ∀ t : ℝ,
      (1 / 2 : ℝ) * ((v t - vd t) ⬝ᵥ (Mv *ᵥ (v t - vd t))) +
        (β / 2 : ℝ) * (u t ⬝ᵥ (Mv *ᵥ u t)) = gStar t + gCross t + gExc t := fun t ↦ by
    have hv_eq : v t - vd t = (vStar t - vd t) + (v t - vStar t) := by abel
    have hu_eq : u t = uStar t + (u t - uStar t) := by abel
    have hq1 := instat_quadForm_add hsymm (vStar t - vd t) (v t - vStar t)
    have hq2 := instat_quadForm_add hsymm (uStar t) (u t - uStar t)
    rw [hv_eq, hq1]
    conv_lhs => enter [2, 2]; rw [hu_eq]
    rw [hq2]; dsimp only [gStar, gCross, gExc]; ring
  rw [semiDiscreteCost_def, semiDiscreteCost_def]
  simp_rw [hsplit]
  rw [intervalIntegral.integral_add (hgStar_int.add hgCross_int) hgExc_int,
    intervalIntegral.integral_add hgStar_int hgCross_int,
    integral_cross_eq_zero_of_isSemiDiscreteKKTSol hMv D vd f htf v₀ hβ huStar hKKT hfeas
      hdvStar hdζStar hdv, add_zero]

/-- **Global constrained optimality of the semi-discrete KKT trajectory**: under `0 ≤ tf`,
`Mv.PosDef`, and `0 < β`, `(vStar, uStar)` minimizes `semiDiscreteCost Mv tf vd β` among all
smoothly feasible state-control trajectories `(v, dv, u)`. -/
theorem semiDiscreteCost_le_of_isSemiDiscreteKKTSol {Mv : Matrix n n ℝ} (hMv : Mv.PosDef)
    (D : Matrix n n ℝ) (vd f : ℝ → n → ℝ) {tf : ℝ} (htf : 0 ≤ tf) (v₀ : n → ℝ)
    {β : ℝ} (hβ : 0 < β) {vStar dvStar ζStar dζStar uStar v dv u : ℝ → n → ℝ}
    (huStar : uStar = fun t ↦ (1 / β) • ζStar t)
    (hKKT : IsSemiDiscreteKKTSol Mv D vd f tf v₀ β vStar dvStar ζStar dζStar)
    (hfeas : IsSemiDiscreteFeasible Mv D f tf v₀ v dv u)
    (hvd : ContinuousOn vd (Set.Icc 0 tf)) (hdvStar : ContinuousOn dvStar (Set.Icc 0 tf))
    (hdζStar : ContinuousOn dζStar (Set.Icc 0 tf)) (hdv : ContinuousOn dv (Set.Icc 0 tf))
    (hu : ContinuousOn u (Set.Icc 0 tf)) :
    semiDiscreteCost Mv tf vd β vStar uStar ≤ semiDiscreteCost Mv tf vd β v u := by
  rw [semiDiscreteCost_eq_add_of_isSemiDiscreteKKTSol hMv D vd f htf v₀ hβ huStar hKKT hfeas
    hvd hdvStar hdζStar hdv hu]
  have hexcess := semiDiscreteCost_nonneg hMv.posSemidef htf vStar hβ.le v (u - uStar)
  rw [semiDiscreteCost_def] at hexcess
  exact le_add_of_nonneg_right (by simpa only [Pi.sub_apply] using hexcess)

/-- **Strict uniqueness of the semi-discrete optimal control on `[0, tf]`**: for `0 < tf`,
`Mv.PosDef`, and `0 < β`, a feasible trajectory `(v, dv, u)` attains the optimal cost
`semiDiscreteCost Mv tf vd β vStar uStar` if and only if `v t = vStar t` and `u t = uStar t` for
every `t ∈ Set.Icc 0 tf`. -/
theorem semiDiscreteCost_eq_iff_of_isSemiDiscreteKKTSol {Mv : Matrix n n ℝ} (hMv : Mv.PosDef)
    (D : Matrix n n ℝ) (vd f : ℝ → n → ℝ) {tf : ℝ} (htf : 0 < tf) (v₀ : n → ℝ)
    {β : ℝ} (hβ : 0 < β) {vStar dvStar ζStar dζStar uStar v dv u : ℝ → n → ℝ}
    (huStar : uStar = fun t ↦ (1 / β) • ζStar t)
    (hKKT : IsSemiDiscreteKKTSol Mv D vd f tf v₀ β vStar dvStar ζStar dζStar)
    (hfeas : IsSemiDiscreteFeasible Mv D f tf v₀ v dv u)
    (hvd : ContinuousOn vd (Set.Icc 0 tf)) (hdvStar : ContinuousOn dvStar (Set.Icc 0 tf))
    (hdζStar : ContinuousOn dζStar (Set.Icc 0 tf)) (hdv : ContinuousOn dv (Set.Icc 0 tf))
    (hu : ContinuousOn u (Set.Icc 0 tf)) :
    semiDiscreteCost Mv tf vd β v u = semiDiscreteCost Mv tf vd β vStar uStar ↔
      ∀ t ∈ Set.Icc 0 tf, v t = vStar t ∧ u t = uStar t := by
  have hexp := semiDiscreteCost_eq_add_of_isSemiDiscreteKKTSol hMv D vd f htf.le v₀ hβ huStar
    hKKT hfeas hvd hdvStar hdζStar hdv hu
  have huS_cont : ContinuousOn uStar (Set.Icc 0 tf) := by
    rw [huStar]; exact continuousOn_const_smul_pi (1 / β) hKKT.continuousOn_adjoint
  have hzero_iff := semiDiscreteCost_eq_zero_iff hMv htf hβ hKKT.continuousOn_state
    hfeas.continuousOn_state (hu.sub huS_cont)
  have hexc_eq : semiDiscreteCost Mv tf vStar β v (u - uStar) =
      semiDiscreteCost Mv tf vd β v u - semiDiscreteCost Mv tf vd β vStar uStar := by
    rw [hexp, add_sub_cancel_left, semiDiscreteCost_def]; rfl
  calc semiDiscreteCost Mv tf vd β v u = semiDiscreteCost Mv tf vd β vStar uStar
      ↔ semiDiscreteCost Mv tf vStar β v (u - uStar) = 0 := by rw [hexc_eq, sub_eq_zero]
    _ ↔ ∀ t ∈ Set.Icc 0 tf, v t = vStar t ∧ (u - uStar) t = 0 := hzero_iff
    _ ↔ ∀ t ∈ Set.Icc 0 tf, v t = vStar t ∧ u t = uStar t := by
          simp only [Pi.sub_apply, sub_eq_zero]

/-- **Strict semi-discrete cost inequality**: if `(v, dv, u)` is feasible and differs from
`(vStar, uStar)` at some `t ∈ Set.Icc 0 tf`, then `semiDiscreteCost Mv tf vd β vStar uStar <
semiDiscreteCost Mv tf vd β v u`. -/
theorem semiDiscreteCost_lt_of_isSemiDiscreteKKTSol {Mv : Matrix n n ℝ} (hMv : Mv.PosDef)
    (D : Matrix n n ℝ) (vd f : ℝ → n → ℝ) {tf : ℝ} (htf : 0 < tf) (v₀ : n → ℝ)
    {β : ℝ} (hβ : 0 < β) {vStar dvStar ζStar dζStar uStar v dv u : ℝ → n → ℝ}
    (huStar : uStar = fun t ↦ (1 / β) • ζStar t)
    (hKKT : IsSemiDiscreteKKTSol Mv D vd f tf v₀ β vStar dvStar ζStar dζStar)
    (hfeas : IsSemiDiscreteFeasible Mv D f tf v₀ v dv u)
    (hvd : ContinuousOn vd (Set.Icc 0 tf)) (hdvStar : ContinuousOn dvStar (Set.Icc 0 tf))
    (hdζStar : ContinuousOn dζStar (Set.Icc 0 tf)) (hdv : ContinuousOn dv (Set.Icc 0 tf))
    (hu : ContinuousOn u (Set.Icc 0 tf))
    (hne : ∃ t ∈ Set.Icc 0 tf, v t ≠ vStar t ∨ u t ≠ uStar t) :
    semiDiscreteCost Mv tf vd β vStar uStar < semiDiscreteCost Mv tf vd β v u := by
  have hle := semiDiscreteCost_le_of_isSemiDiscreteKKTSol hMv D vd f htf.le v₀ hβ huStar hKKT
    hfeas hvd hdvStar hdζStar hdv hu
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hall := (semiDiscreteCost_eq_iff_of_isSemiDiscreteKKTSol hMv D vd f htf v₀ hβ huStar hKKT
    hfeas hvd hdvStar hdζStar hdv hu).mp heq.symm
  rcases hne with ⟨t, ht, hvt | hut⟩
  · exact hvt (hall t ht).1
  · exact hut (hall t ht).2

end SemiDiscreteKKT

/-! ### 3. Backward-Euler All-at-Once Space–Time KKT System & Mixed-Term Positive Definiteness -/

section BackwardEulerKKT

/-- Backward-Euler space–time primal `(1, 1)` mass block `τ • (I_K ⊗ₖ Mv)` on `Fin K × n`. -/
@[nolint defsWithUnderscore]
def backwardEulerPrimalBlock {n : Type*} (Mv : Matrix n n ℝ) (τ : ℝ) (K : ℕ) :
    Matrix (Fin K × n) (Fin K × n) ℝ :=
  τ • ((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ Mv)

/-- Definitional unfolding of `backwardEulerPrimalBlock`. -/
theorem backwardEulerPrimalBlock_def {n : Type*} (Mv : Matrix n n ℝ) (τ : ℝ) (K : ℕ) :
    backwardEulerPrimalBlock Mv τ K = τ • ((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ Mv) := by rfl

@[simp, grind =] theorem backwardEulerPrimalBlock_apply {n : Type*} (Mv : Matrix n n ℝ) (τ : ℝ)
    (K : ℕ) (i j : Fin K) (p q : n) :
    backwardEulerPrimalBlock Mv τ K (i, p) (j, q) = if i = j then τ * Mv p q else 0 := by
  rw [backwardEulerPrimalBlock_def, Matrix.smul_apply, kroneckerMap_apply, Matrix.one_apply,
    smul_eq_mul]
  split_ifs <;> ring

/-- Symmetry of `backwardEulerPrimalBlock` when `Mv` is symmetric. -/
theorem isSymm_backwardEulerPrimalBlock {n : Type*} {Mv : Matrix n n ℝ} (hMv : Mv.IsSymm)
    (τ : ℝ) (K : ℕ) : (backwardEulerPrimalBlock Mv τ K).IsSymm := by
  ext ⟨i, p⟩ ⟨j, q⟩
  simp only [transpose_apply, backwardEulerPrimalBlock_apply, eq_comm, hMv.apply]

/-- Positive semidefiniteness of `backwardEulerPrimalBlock` when `Mv.PosSemidef` and `0 ≤ τ`. -/
theorem posSemidef_backwardEulerPrimalBlock {n : Type*} {Mv : Matrix n n ℝ}
    (hMv : Mv.PosSemidef) {τ : ℝ} (hτ : 0 ≤ τ) (K : ℕ) :
    (backwardEulerPrimalBlock Mv τ K).PosSemidef := by
  rw [backwardEulerPrimalBlock_def]
  exact ((PosDef.one (n := Fin K) (R := ℝ)).posSemidef.kronecker hMv).smul hτ

/-- Positive definiteness of `backwardEulerPrimalBlock` when `Mv.PosDef`
and `0 < τ`. -/
theorem posDef_backwardEulerPrimalBlock {n : Type*} {Mv : Matrix n n ℝ}
    (hMv : Mv.PosDef) {τ : ℝ} (hτ : 0 < τ) (K : ℕ) :
    (backwardEulerPrimalBlock Mv τ K).PosDef := by
  rw [backwardEulerPrimalBlock_def]
  exact ((PosDef.one (n := Fin K) (R := ℝ)).kronecker hMv).smul hτ

/-- Backward-Euler space–time forward PDE block on `Fin K × n`: block lower-bidiagonal with
diagonal blocks `Mv + τ • D` (`i.1 = j.1`) and subdiagonal blocks `-Mv` (`j.1 + 1 = i.1`). -/
@[nolint defsWithUnderscore]
def backwardEulerForwardBlock {n : Type*} (Mv D : Matrix n n ℝ) (τ : ℝ) (K : ℕ) :
    Matrix (Fin K × n) (Fin K × n) ℝ :=
  Matrix.of fun (ip jq : Fin K × n) ↦
    if ip.1.1 = jq.1.1 then (Mv + τ • D) ip.2 jq.2
    else if jq.1.1 + 1 = ip.1.1 then -Mv ip.2 jq.2 else 0

/-- Definitional unfolding of `backwardEulerForwardBlock`. -/
theorem backwardEulerForwardBlock_def {n : Type*} (Mv D : Matrix n n ℝ) (τ : ℝ) (K : ℕ) :
    backwardEulerForwardBlock Mv D τ K =
      Matrix.of fun (ip jq : Fin K × n) ↦
        if ip.1.1 = jq.1.1 then (Mv + τ • D) ip.2 jq.2
        else if jq.1.1 + 1 = ip.1.1 then -Mv ip.2 jq.2 else 0 := by rfl

@[simp, grind =] theorem backwardEulerForwardBlock_apply {n : Type*} (Mv D : Matrix n n ℝ)
    (τ : ℝ) (K : ℕ) (i j : Fin K) (p q : n) :
    backwardEulerForwardBlock Mv D τ K (i, p) (j, q) =
      if i.1 = j.1 then Mv p q + τ * D p q else if j.1 + 1 = i.1 then -Mv p q else 0 := by
  simp only [backwardEulerForwardBlock_def, of_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]

/-- The transpose `(backwardEulerForwardBlock Mv D τ K)ᵀ` is block upper-bidiagonal with diagonal
blocks `Mvᵀ + τ • Dᵀ` (`i.1 = j.1`) and superdiagonal blocks `-Mvᵀ` (`i.1 + 1 = j.1`),
representing the backward-in-time Euler discretization of the adjoint ODE. -/
theorem backwardEulerForwardBlock_transpose_apply {n : Type*} (Mv D : Matrix n n ℝ) (τ : ℝ)
    (K : ℕ) (i j : Fin K) (p q : n) :
    (backwardEulerForwardBlock Mv D τ K)ᵀ (i, p) (j, q) =
      if i.1 = j.1 then (Mvᵀ + τ • Dᵀ) p q else if i.1 + 1 = j.1 then -(Mvᵀ p q) else 0 := by
  simp only [transpose_apply, backwardEulerForwardBlock_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, eq_comm]

/-- All-at-once backward-Euler KKT saddle-point matrix on `(Fin K × n) ⊕ (Fin K × n)`. -/
@[nolint defsWithUnderscore]
noncomputable def backwardEulerKKTMatrix {n : Type*} (Mv D : Matrix n n ℝ) (τ β : ℝ) (K : ℕ) :
    Matrix ((Fin K × n) ⊕ (Fin K × n)) ((Fin K × n) ⊕ (Fin K × n)) ℝ :=
  Matrix.stabilizedSaddleMatrix (backwardEulerPrimalBlock Mv τ K)
    (backwardEulerForwardBlock Mv D τ K) ((1 / β) • backwardEulerPrimalBlock Mv τ K)

/-- Definitional unfolding of `backwardEulerKKTMatrix`. -/
theorem backwardEulerKKTMatrix_def {n : Type*} (Mv D : Matrix n n ℝ) (τ β : ℝ) (K : ℕ) :
    backwardEulerKKTMatrix Mv D τ β K =
      Matrix.stabilizedSaddleMatrix (backwardEulerPrimalBlock Mv τ K)
        (backwardEulerForwardBlock Mv D τ K) ((1 / β) • backwardEulerPrimalBlock Mv τ K) := by rfl

@[simp, grind =] theorem backwardEulerKKTMatrix_apply₁₁ {n : Type*} (Mv D : Matrix n n ℝ)
    (τ β : ℝ) (K : ℕ) (x y : Fin K × n) :
    backwardEulerKKTMatrix Mv D τ β K (Sum.inl x) (Sum.inl y) =
      backwardEulerPrimalBlock Mv τ K x y := by
  rw [backwardEulerKKTMatrix_def, stabilizedSaddleMatrix_apply₁₁]

@[simp, grind =] theorem backwardEulerKKTMatrix_apply₁₂ {n : Type*} (Mv D : Matrix n n ℝ)
    (τ β : ℝ) (K : ℕ) (x y : Fin K × n) :
    backwardEulerKKTMatrix Mv D τ β K (Sum.inl x) (Sum.inr y) =
      backwardEulerForwardBlock Mv D τ K y x := by
  rw [backwardEulerKKTMatrix_def, stabilizedSaddleMatrix_apply₁₂]

@[simp, grind =] theorem backwardEulerKKTMatrix_apply₂₁ {n : Type*} (Mv D : Matrix n n ℝ)
    (τ β : ℝ) (K : ℕ) (x y : Fin K × n) :
    backwardEulerKKTMatrix Mv D τ β K (Sum.inr x) (Sum.inl y) =
      backwardEulerForwardBlock Mv D τ K x y := by
  rw [backwardEulerKKTMatrix_def, stabilizedSaddleMatrix_apply₂₁]

@[simp, grind =] theorem backwardEulerKKTMatrix_apply₂₂ {n : Type*} (Mv D : Matrix n n ℝ)
    (τ β : ℝ) (K : ℕ) (x y : Fin K × n) :
    backwardEulerKKTMatrix Mv D τ β K (Sum.inr x) (Sum.inr y) =
      -(β⁻¹ * backwardEulerPrimalBlock Mv τ K x y) := by
  rw [backwardEulerKKTMatrix_def, stabilizedSaddleMatrix_apply₂₂, Matrix.smul_apply, smul_eq_mul,
    one_div]

/-- Block matrix-vector multiplication for `backwardEulerKKTMatrix`. -/
theorem backwardEulerKKTMatrix_mulVec_sumElim {n : Type*} [Fintype n] (Mv D : Matrix n n ℝ)
    (τ β : ℝ) (K : ℕ) (v ζ : Fin K × n → ℝ) :
    backwardEulerKKTMatrix Mv D τ β K *ᵥ Sum.elim v ζ =
      Sum.elim
        (backwardEulerPrimalBlock Mv τ K *ᵥ v + (backwardEulerForwardBlock Mv D τ K)ᵀ *ᵥ ζ)
        (backwardEulerForwardBlock Mv D τ K *ᵥ v -
          (1 / β) • (backwardEulerPrimalBlock Mv τ K *ᵥ ζ)) := by
  rw [backwardEulerKKTMatrix_def, stabilizedSaddleMatrix_mulVec_sumElim, smul_mulVec]

/-- Symmetry of `backwardEulerKKTMatrix` when `Mv` is positive definite.
-/
theorem isSymm_backwardEulerKKTMatrix {n : Type*} {Mv : Matrix n n ℝ} (hMv : Mv.PosDef)
    (D : Matrix n n ℝ) (τ β : ℝ) (K : ℕ) :
    (backwardEulerKKTMatrix Mv D τ β K).IsSymm := by
  have hA := isSymm_backwardEulerPrimalBlock hMv.isHermitian.isSymm τ K
  rw [backwardEulerKKTMatrix_def]
  exact isSymm_stabilizedSaddleMatrix hA (instat_isSymm_smul hA (1 / β)) _

/-- Positive definiteness of the negative Schur complement of `backwardEulerKKTMatrix` for
`Mv.PosDef`, `0 < τ`, `0 < β`, and arbitrary `D : Matrix n n ℝ`. -/
theorem posDef_backwardEulerKKTSchur {n : Type*} [Fintype n] [DecidableEq n]
    {Mv : Matrix n n ℝ} (hMv : Mv.PosDef) (D : Matrix n n ℝ) {τ β : ℝ}
    (hτ : 0 < τ) (hβ : 0 < β) (K : ℕ) :
    (stabilizedSchur (backwardEulerPrimalBlock Mv τ K)
      (backwardEulerForwardBlock Mv D τ K)
      ((1 / β) • backwardEulerPrimalBlock Mv τ K)).PosDef :=
  posDef_stabilizedSchur_inv_smul (posDef_backwardEulerPrimalBlock hMv hτ K) hβ

/-- Invertibility of `backwardEulerKKTMatrix` for `Mv.PosDef`, `0 < τ`, `0
< β`, and
arbitrary `D : Matrix n n ℝ`. -/
theorem isUnit_backwardEulerKKTMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {Mv : Matrix n n ℝ} (hMv : Mv.PosDef) (D : Matrix n n ℝ) {τ β : ℝ}
    (hτ : 0 < τ) (hβ : 0 < β) (K : ℕ) :
    IsUnit (backwardEulerKKTMatrix Mv D τ β K) := by
  have hA := posDef_backwardEulerPrimalBlock hMv hτ K
  rw [backwardEulerKKTMatrix_def, isUnit_stabilizedSaddleMatrix_iff _ _ hA.isUnit]
  exact (posDef_backwardEulerKKTSchur hMv D hτ hβ K).isUnit

/-- Determinant factorization of `backwardEulerKKTMatrix` via its
stabilized Schur
complement when `Mv.PosDef` and `0 < τ`. -/
theorem det_backwardEulerKKTMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {Mv : Matrix n n ℝ} (hMv : Mv.PosDef) (D : Matrix n n ℝ) {τ : ℝ} (hτ : 0 < τ)
    (β : ℝ) (K : ℕ) :
    (backwardEulerKKTMatrix Mv D τ β K).det =
      (backwardEulerPrimalBlock Mv τ K).det *
        (-stabilizedSchur (backwardEulerPrimalBlock Mv τ K)
          (backwardEulerForwardBlock Mv D τ K)
          ((1 / β) • backwardEulerPrimalBlock Mv τ K)).det := by
  have hA := posDef_backwardEulerPrimalBlock hMv hτ K
  rw [backwardEulerKKTMatrix_def, det_stabilizedSaddleMatrix _ _ hA.isUnit]

/-- Unique solvability of the backward-Euler all-at-once KKT linear system for every right-hand
side `b` when `Mv.PosDef`, `0 < τ`, and `0 < β`. -/
theorem existsUnique_backwardEulerKKTMatrix_mulVec {n : Type*} [Fintype n]
    {Mv : Matrix n n ℝ} (hMv : Mv.PosDef) (D : Matrix n n ℝ) {τ β : ℝ}
    (hτ : 0 < τ) (hβ : 0 < β) (K : ℕ)
    (b : (Fin K × n) ⊕ (Fin K × n) → ℝ) :
    ∃! x : (Fin K × n) ⊕ (Fin K × n) → ℝ,
      backwardEulerKKTMatrix Mv D τ β K *ᵥ x = b := by
  classical
  exact existsUnique_mulVec_of_isUnit (isUnit_backwardEulerKKTMatrix hMv D hτ hβ K) b

/-- **Exact telescoping quadratic-form identity for `B + Bᵀ` in backward Euler**: for `K = m + 1`
time steps and symmetric `Mv`, the symmetric part of `backwardEulerForwardBlock Mv D τ (m + 1)`
decomposes into endpoint `Mv`-norms, step-difference `Mv`-norms, and `τ`-weighted `D + Dᵀ`
forms. -/
theorem dotProduct_backwardEulerForwardBlock_add_transpose_succ {n : Type*} [Fintype n]
    {Mv : Matrix n n ℝ} (hMv : Mv.IsSymm) (D : Matrix n n ℝ) (τ : ℝ) (m : ℕ)
    (v : Fin (m + 1) × n → ℝ) :
    let B := backwardEulerForwardBlock Mv D τ (m + 1)
    let vk : Fin (m + 1) → n → ℝ := fun k p ↦ v (k, p)
    v ⬝ᵥ ((B + Bᵀ) *ᵥ v) =
      vk 0 ⬝ᵥ (Mv *ᵥ vk 0) +
        (∑ k : Fin m,
          (vk k.succ - vk k.castSucc) ⬝ᵥ (Mv *ᵥ (vk k.succ - vk k.castSucc))) +
        vk (Fin.last m) ⬝ᵥ (Mv *ᵥ vk (Fin.last m)) +
        τ * ∑ k : Fin (m + 1), vk k ⬝ᵥ ((D + Dᵀ) *ᵥ vk k) := by
  intro B vk
  rw [dotProduct_add_transpose_eq_two_mul]
  have hB : v ⬝ᵥ (B *ᵥ v) =
      (∑ k : Fin (m + 1), vk k ⬝ᵥ ((Mv + τ • D) *ᵥ vk k)) +
        ∑ k : Fin m, vk k.succ ⬝ᵥ ((-Mv) *ᵥ vk k.castSucc) := by
    dsimp only [B, vk]; rw [backwardEulerForwardBlock_def]
    exact blockLowerBidiag_quadForm (Mv + τ • D) (-Mv) m v
  have hdiag : (∑ k : Fin (m + 1), vk k ⬝ᵥ ((Mv + τ • D) *ᵥ vk k)) =
      (∑ k : Fin (m + 1), vk k ⬝ᵥ (Mv *ᵥ vk k)) + τ * ∑ k : Fin (m + 1), vk k ⬝ᵥ (D *ᵥ vk k) := by
    simp_rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
  have hsub : (∑ k : Fin m, vk k.succ ⬝ᵥ ((-Mv) *ᵥ vk k.castSucc)) =
      -∑ k : Fin m, vk k.succ ⬝ᵥ (Mv *ᵥ vk k.castSucc) := by
    simp_rw [neg_mulVec, dotProduct_neg, Finset.sum_neg_distrib]
  have hD_symm : 2 * ∑ k : Fin (m + 1), vk k ⬝ᵥ (D *ᵥ vk k) =
      ∑ k : Fin (m + 1), vk k ⬝ᵥ ((D + Dᵀ) *ᵥ vk k) := by
    rw [two_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have htr : vk k ⬝ᵥ (Dᵀ *ᵥ vk k) = vk k ⬝ᵥ (D *ᵥ vk k) := by
      rw [← instat_mulVec_dotProduct, dotProduct_comm]
    rw [add_mulVec, dotProduct_add, htr]
  have htele := sum_quadForm_sub_telescoping hMv m vk
  rw [hB, hdiag, hsub, htele, ← hD_symm]
  ring

/-- **Telescoping mixed-term positive definiteness theorem**: if `Mv.PosDef`, `(D + Dᵀ).PosSemidef`,
and `0 < τ`, then `backwardEulerForwardBlock Mv D τ K + (backwardEulerForwardBlock Mv D τ K)ᵀ` is
symmetric positive definite for every `K : ℕ`. -/
theorem posDef_backwardEulerForwardBlock_add_transpose {n : Type*} [Finite n]
    {Mv D : Matrix n n ℝ} (hMv : Mv.PosDef) (hD : (D + Dᵀ).PosSemidef)
    {τ : ℝ} (hτ : 0 < τ) (K : ℕ) :
    (backwardEulerForwardBlock Mv D τ K + (backwardEulerForwardBlock Mv D τ K)ᵀ).PosDef := by
  have := Fintype.ofFinite n
  let B := backwardEulerForwardBlock Mv D τ K
  have hHerm : (B + Bᵀ).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_add, transpose_transpose,
      add_comm]
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun v hv ↦ ?_⟩
  rw [star_trivial]
  cases K with
  | zero => exact False.elim (hv (funext fun x ↦ Fin.elim0 x.1))
  | succ m =>
    let vk : Fin (m + 1) → n → ℝ := fun k p ↦ v (k, p)
    have htele := dotProduct_backwardEulerForwardBlock_add_transpose_succ
      hMv.isHermitian.isSymm D τ m v
    dsimp only at htele
    change 0 < v ⬝ᵥ ((backwardEulerForwardBlock Mv D τ (m + 1) +
      (backwardEulerForwardBlock Mv D τ (m + 1))ᵀ) *ᵥ v)
    rw [htele]
    have h0 := instat_posSemidef_quad_nonneg hMv.posSemidef (vk 0)
    have hmid : 0 ≤ ∑ k : Fin m,
        (vk k.succ - vk k.castSucc) ⬝ᵥ (Mv *ᵥ (vk k.succ - vk k.castSucc)) :=
      Finset.sum_nonneg fun k _ ↦
        instat_posSemidef_quad_nonneg hMv.posSemidef (vk k.succ - vk k.castSucc)
    have hlast := instat_posSemidef_quad_nonneg hMv.posSemidef (vk (Fin.last m))
    have hDsum : 0 ≤ τ * ∑ k : Fin (m + 1), vk k ⬝ᵥ ((D + Dᵀ) *ᵥ vk k) :=
      mul_nonneg hτ.le (Finset.sum_nonneg fun k _ ↦ instat_posSemidef_quad_nonneg hD (vk k))
    refine lt_of_le_of_ne (by linarith) fun heq ↦ hv ?_
    exact eq_zero_of_telescoping_quadForm_eq_zero hMv (by linarith) (by linarith)

end BackwardEulerKKT

/-! ### 4. Trapezoidal-Rule (Crank–Nicolson) All-at-Once Space–Time KKT System -/

section TrapezoidalKKT

/-- Composite trapezoidal quadrature diagonal weight matrix on `Fin K`, assigning weight `1 / 2`
to boundary time indices (`i.1 = 0 ∨ i.1 + 1 = K`) and weight `1` to interior time indices. -/
@[nolint defsWithUnderscore]
noncomputable def trapezoidalWeightDiag (K : ℕ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.diagonal fun i : Fin K ↦ if i.1 = 0 ∨ i.1 + 1 = K then (1 / 2 : ℝ) else 1

/-- Definitional unfolding of `trapezoidalWeightDiag`. -/
theorem trapezoidalWeightDiag_def (K : ℕ) :
    trapezoidalWeightDiag K =
      Matrix.diagonal fun i : Fin K ↦ if i.1 = 0 ∨ i.1 + 1 = K then (1 / 2 : ℝ) else 1 := by rfl

@[simp, grind =] theorem trapezoidalWeightDiag_apply_self (K : ℕ) (i : Fin K) :
    trapezoidalWeightDiag K i i = if i.1 = 0 ∨ i.1 + 1 = K then (1 / 2 : ℝ) else 1 := by
  rw [trapezoidalWeightDiag_def, diagonal_apply_eq]

/-- Symmetry of `trapezoidalWeightDiag` for all `K : ℕ`. -/
theorem isSymm_trapezoidalWeightDiag (K : ℕ) : (trapezoidalWeightDiag K).IsSymm := by
  rw [trapezoidalWeightDiag_def]; exact isSymm_diagonal _

/-- Unconditional positive definiteness of `trapezoidalWeightDiag` for all
`K : ℕ`. -/
theorem posDef_trapezoidalWeightDiag (K : ℕ) : (trapezoidalWeightDiag K).PosDef := by
  rw [trapezoidalWeightDiag_def]; exact PosDef.diagonal fun i ↦ by split_ifs <;> norm_num

/-- Trapezoidal-rule space–time primal `(1, 1)` mass block
`τ • (trapezoidalWeightDiag K ⊗ₖ Mv)` on `Fin K × n`. -/
@[nolint defsWithUnderscore]
noncomputable def trapezoidalPrimalBlock {n : Type*} (Mv : Matrix n n ℝ) (τ : ℝ) (K : ℕ) :
    Matrix (Fin K × n) (Fin K × n) ℝ :=
  τ • (trapezoidalWeightDiag K ⊗ₖ Mv)

/-- Definitional unfolding of `trapezoidalPrimalBlock`. -/
theorem trapezoidalPrimalBlock_def {n : Type*} (Mv : Matrix n n ℝ) (τ : ℝ) (K : ℕ) :
    trapezoidalPrimalBlock Mv τ K = τ • (trapezoidalWeightDiag K ⊗ₖ Mv) := by rfl

@[simp, grind =] theorem trapezoidalPrimalBlock_apply {n : Type*} (Mv : Matrix n n ℝ) (τ : ℝ)
    (K : ℕ) (i j : Fin K) (p q : n) :
    trapezoidalPrimalBlock Mv τ K (i, p) (j, q) =
      if i = j then τ * (if i.1 = 0 ∨ i.1 + 1 = K then (1 / 2 : ℝ) else 1) * Mv p q else 0 := by
  rw [trapezoidalPrimalBlock_def, Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul,
    trapezoidalWeightDiag_def]
  by_cases hij : i = j
  · subst hij; simp only [diagonal_apply_eq, ↓reduceIte, mul_assoc]
  · simp only [diagonal_apply_ne _ hij, hij, ↓reduceIte, zero_mul, mul_zero]

/-- Symmetry of `trapezoidalPrimalBlock` when `Mv` is symmetric. -/
theorem isSymm_trapezoidalPrimalBlock {n : Type*} {Mv : Matrix n n ℝ} (hMv : Mv.IsSymm)
    (τ : ℝ) (K : ℕ) : (trapezoidalPrimalBlock Mv τ K).IsSymm := by
  ext ⟨i, p⟩ ⟨j, q⟩
  simp only [transpose_apply, trapezoidalPrimalBlock_apply, hMv.apply]
  by_cases hij : j = i
  · subst hij; rfl
  · simp only [hij, Ne.symm hij, ↓reduceIte]

/-- Positive semidefiniteness of `trapezoidalPrimalBlock` when `Mv.PosSemidef` and `0 ≤ τ`. -/
theorem posSemidef_trapezoidalPrimalBlock {n : Type*} {Mv : Matrix n n ℝ}
    (hMv : Mv.PosSemidef) {τ : ℝ} (hτ : 0 ≤ τ) (K : ℕ) :
    (trapezoidalPrimalBlock Mv τ K).PosSemidef := by
  rw [trapezoidalPrimalBlock_def]
  exact ((posDef_trapezoidalWeightDiag K).posSemidef.kronecker hMv).smul hτ

/-- Positive definiteness of `trapezoidalPrimalBlock` when `Mv.PosDef` and
`0 < τ`. -/
theorem posDef_trapezoidalPrimalBlock {n : Type*} {Mv : Matrix n n ℝ}
    (hMv : Mv.PosDef) {τ : ℝ} (hτ : 0 < τ) (K : ℕ) :
    (trapezoidalPrimalBlock Mv τ K).PosDef := by
  rw [trapezoidalPrimalBlock_def]
  exact ((posDef_trapezoidalWeightDiag K).kronecker hMv).smul hτ

/-- Trapezoidal-rule (Crank–Nicolson) space–time forward PDE block on `Fin K × n`: block
lower-bidiagonal with diagonal blocks `Mv + (τ / 2) • D` (`i.1 = j.1`) and subdiagonal blocks
`-Mv + (τ / 2) • D` (`j.1 + 1 = i.1`). -/
@[nolint defsWithUnderscore]
noncomputable def trapezoidalForwardBlock {n : Type*} (Mv D : Matrix n n ℝ) (τ : ℝ) (K : ℕ) :
    Matrix (Fin K × n) (Fin K × n) ℝ :=
  Matrix.of fun (ip jq : Fin K × n) ↦
    if ip.1.1 = jq.1.1 then (Mv + (τ / 2) • D) ip.2 jq.2
    else if jq.1.1 + 1 = ip.1.1 then (-Mv + (τ / 2) • D) ip.2 jq.2 else 0

/-- Definitional unfolding of `trapezoidalForwardBlock`. -/
theorem trapezoidalForwardBlock_def {n : Type*} (Mv D : Matrix n n ℝ) (τ : ℝ) (K : ℕ) :
    trapezoidalForwardBlock Mv D τ K =
      Matrix.of fun (ip jq : Fin K × n) ↦
        if ip.1.1 = jq.1.1 then (Mv + (τ / 2) • D) ip.2 jq.2
        else if jq.1.1 + 1 = ip.1.1 then (-Mv + (τ / 2) • D) ip.2 jq.2 else 0 := by rfl

@[simp, grind =] theorem trapezoidalForwardBlock_apply {n : Type*} (Mv D : Matrix n n ℝ)
    (τ : ℝ) (K : ℕ) (i j : Fin K) (p q : n) :
    trapezoidalForwardBlock Mv D τ K (i, p) (j, q) =
      if i.1 = j.1 then Mv p q + (τ / 2) * D p q
      else if j.1 + 1 = i.1 then -Mv p q + (τ / 2) * D p q else 0 := by
  simp only [trapezoidalForwardBlock_def, of_apply, Matrix.add_apply, Matrix.neg_apply,
    Matrix.smul_apply, smul_eq_mul]

/-- The transpose `(trapezoidalForwardBlock Mv D τ K)ᵀ` is block upper-bidiagonal with diagonal
blocks `Mvᵀ + (τ / 2) • Dᵀ` (`i.1 = j.1`) and superdiagonal blocks `-Mvᵀ + (τ / 2) • Dᵀ`
(`i.1 + 1 = j.1`). -/
theorem trapezoidalForwardBlock_transpose_apply {n : Type*} (Mv D : Matrix n n ℝ) (τ : ℝ)
    (K : ℕ) (i j : Fin K) (p q : n) :
    (trapezoidalForwardBlock Mv D τ K)ᵀ (i, p) (j, q) =
      if i.1 = j.1 then (Mvᵀ + (τ / 2) • Dᵀ) p q
      else if i.1 + 1 = j.1 then (-Mvᵀ + (τ / 2) • Dᵀ) p q else 0 := by
  simp only [transpose_apply, trapezoidalForwardBlock_apply, Matrix.add_apply, Matrix.neg_apply,
    Matrix.smul_apply, smul_eq_mul, eq_comm]

/-- All-at-once trapezoidal-rule KKT saddle-point matrix on `(Fin K × n) ⊕ (Fin K × n)`. -/
@[nolint defsWithUnderscore]
noncomputable def trapezoidalKKTMatrix {n : Type*} (Mv D : Matrix n n ℝ) (τ β : ℝ) (K : ℕ) :
    Matrix ((Fin K × n) ⊕ (Fin K × n)) ((Fin K × n) ⊕ (Fin K × n)) ℝ :=
  Matrix.stabilizedSaddleMatrix (trapezoidalPrimalBlock Mv τ K)
    (trapezoidalForwardBlock Mv D τ K) ((1 / β) • trapezoidalPrimalBlock Mv τ K)

/-- Definitional unfolding of `trapezoidalKKTMatrix`. -/
theorem trapezoidalKKTMatrix_def {n : Type*} (Mv D : Matrix n n ℝ) (τ β : ℝ) (K : ℕ) :
    trapezoidalKKTMatrix Mv D τ β K =
      Matrix.stabilizedSaddleMatrix (trapezoidalPrimalBlock Mv τ K)
        (trapezoidalForwardBlock Mv D τ K) ((1 / β) • trapezoidalPrimalBlock Mv τ K) := by rfl

@[simp, grind =] theorem trapezoidalKKTMatrix_apply₁₁ {n : Type*} (Mv D : Matrix n n ℝ)
    (τ β : ℝ) (K : ℕ) (x y : Fin K × n) :
    trapezoidalKKTMatrix Mv D τ β K (Sum.inl x) (Sum.inl y) =
      trapezoidalPrimalBlock Mv τ K x y := by
  rw [trapezoidalKKTMatrix_def, stabilizedSaddleMatrix_apply₁₁]

@[simp, grind =] theorem trapezoidalKKTMatrix_apply₁₂ {n : Type*} (Mv D : Matrix n n ℝ)
    (τ β : ℝ) (K : ℕ) (x y : Fin K × n) :
    trapezoidalKKTMatrix Mv D τ β K (Sum.inl x) (Sum.inr y) =
      trapezoidalForwardBlock Mv D τ K y x := by
  rw [trapezoidalKKTMatrix_def, stabilizedSaddleMatrix_apply₁₂]

@[simp, grind =] theorem trapezoidalKKTMatrix_apply₂₁ {n : Type*} (Mv D : Matrix n n ℝ)
    (τ β : ℝ) (K : ℕ) (x y : Fin K × n) :
    trapezoidalKKTMatrix Mv D τ β K (Sum.inr x) (Sum.inl y) =
      trapezoidalForwardBlock Mv D τ K x y := by
  rw [trapezoidalKKTMatrix_def, stabilizedSaddleMatrix_apply₂₁]

@[simp, grind =] theorem trapezoidalKKTMatrix_apply₂₂ {n : Type*} (Mv D : Matrix n n ℝ)
    (τ β : ℝ) (K : ℕ) (x y : Fin K × n) :
    trapezoidalKKTMatrix Mv D τ β K (Sum.inr x) (Sum.inr y) =
      -(β⁻¹ * trapezoidalPrimalBlock Mv τ K x y) := by
  rw [trapezoidalKKTMatrix_def, stabilizedSaddleMatrix_apply₂₂, Matrix.smul_apply, smul_eq_mul,
    one_div]

/-- Block matrix-vector multiplication for `trapezoidalKKTMatrix`. -/
theorem trapezoidalKKTMatrix_mulVec_sumElim {n : Type*} [Fintype n] (Mv D : Matrix n n ℝ)
    (τ β : ℝ) (K : ℕ) (v ζ : Fin K × n → ℝ) :
    trapezoidalKKTMatrix Mv D τ β K *ᵥ Sum.elim v ζ =
      Sum.elim
        (trapezoidalPrimalBlock Mv τ K *ᵥ v + (trapezoidalForwardBlock Mv D τ K)ᵀ *ᵥ ζ)
        (trapezoidalForwardBlock Mv D τ K *ᵥ v -
          (1 / β) • (trapezoidalPrimalBlock Mv τ K *ᵥ ζ)) := by
  rw [trapezoidalKKTMatrix_def, stabilizedSaddleMatrix_mulVec_sumElim, smul_mulVec]

/-- Symmetry of `trapezoidalKKTMatrix` when `Mv` is positive definite. -/
theorem isSymm_trapezoidalKKTMatrix {n : Type*} {Mv : Matrix n n ℝ} (hMv : Mv.PosDef)
    (D : Matrix n n ℝ) (τ β : ℝ) (K : ℕ) :
    (trapezoidalKKTMatrix Mv D τ β K).IsSymm := by
  have hA := isSymm_trapezoidalPrimalBlock hMv.isHermitian.isSymm τ K
  rw [trapezoidalKKTMatrix_def]
  exact isSymm_stabilizedSaddleMatrix hA (instat_isSymm_smul hA (1 / β)) _

/-- Positive definiteness of the negative Schur complement of `trapezoidalKKTMatrix` for
`Mv.PosDef`, `0 < τ`, `0 < β`, and arbitrary `D : Matrix n n ℝ`. -/
theorem posDef_trapezoidalKKTSchur {n : Type*} [Fintype n] [DecidableEq n]
    {Mv : Matrix n n ℝ} (hMv : Mv.PosDef) (D : Matrix n n ℝ) {τ β : ℝ}
    (hτ : 0 < τ) (hβ : 0 < β) (K : ℕ) :
    (stabilizedSchur (trapezoidalPrimalBlock Mv τ K)
      (trapezoidalForwardBlock Mv D τ K)
      ((1 / β) • trapezoidalPrimalBlock Mv τ K)).PosDef :=
  posDef_stabilizedSchur_inv_smul (posDef_trapezoidalPrimalBlock hMv hτ K) hβ

/-- Invertibility of `trapezoidalKKTMatrix` for `Mv.PosDef`, `0 < τ`, `0 <
β`, and
arbitrary `D : Matrix n n ℝ`. -/
theorem isUnit_trapezoidalKKTMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {Mv : Matrix n n ℝ} (hMv : Mv.PosDef) (D : Matrix n n ℝ) {τ β : ℝ}
    (hτ : 0 < τ) (hβ : 0 < β) (K : ℕ) :
    IsUnit (trapezoidalKKTMatrix Mv D τ β K) := by
  have hA := posDef_trapezoidalPrimalBlock hMv hτ K
  rw [trapezoidalKKTMatrix_def, isUnit_stabilizedSaddleMatrix_iff _ _ hA.isUnit]
  exact (posDef_trapezoidalKKTSchur hMv D hτ hβ K).isUnit

/-- Determinant factorization of `trapezoidalKKTMatrix` via its stabilized
Schur
complement when `Mv.PosDef` and `0 < τ`. -/
theorem det_trapezoidalKKTMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {Mv : Matrix n n ℝ} (hMv : Mv.PosDef) (D : Matrix n n ℝ) {τ : ℝ} (hτ : 0 < τ)
    (β : ℝ) (K : ℕ) :
    (trapezoidalKKTMatrix Mv D τ β K).det =
      (trapezoidalPrimalBlock Mv τ K).det *
        (-stabilizedSchur (trapezoidalPrimalBlock Mv τ K)
          (trapezoidalForwardBlock Mv D τ K)
          ((1 / β) • trapezoidalPrimalBlock Mv τ K)).det := by
  have hA := posDef_trapezoidalPrimalBlock hMv hτ K
  rw [trapezoidalKKTMatrix_def, det_stabilizedSaddleMatrix _ _ hA.isUnit]

/-- Unique solvability of the trapezoidal-rule all-at-once KKT linear system for every right-hand
side `b` when `Mv.PosDef`, `0 < τ`, and `0 < β`. -/
theorem existsUnique_trapezoidalKKTMatrix_mulVec {n : Type*} [Fintype n]
    {Mv : Matrix n n ℝ} (hMv : Mv.PosDef) (D : Matrix n n ℝ) {τ β : ℝ}
    (hτ : 0 < τ) (hβ : 0 < β) (K : ℕ)
    (b : (Fin K × n) ⊕ (Fin K × n) → ℝ) :
    ∃! x : (Fin K × n) ⊕ (Fin K × n) → ℝ,
      trapezoidalKKTMatrix Mv D τ β K *ᵥ x = b := by
  classical
  exact existsUnique_mulVec_of_isUnit (isUnit_trapezoidalKKTMatrix hMv D hτ hβ K) b

/-- **Exact telescoping quadratic-form identity for `B + Bᵀ` in the trapezoidal rule**: for
`K = m + 1` time steps and symmetric `Mv` and `D`, the symmetric part of
`trapezoidalForwardBlock Mv D τ (m + 1)` decomposes into step-difference `Mv`-norms and
`(τ / 2)`-weighted step-average `D`-norms. -/
theorem dotProduct_trapezoidalForwardBlock_add_transpose_succ {n : Type*} [Fintype n]
    {Mv D : Matrix n n ℝ} (hMv : Mv.IsSymm) (hD : D.IsSymm) (τ : ℝ) (m : ℕ)
    (v : Fin (m + 1) × n → ℝ) :
    let B := trapezoidalForwardBlock Mv D τ (m + 1)
    let vk : Fin (m + 1) → n → ℝ := fun k p ↦ v (k, p)
    v ⬝ᵥ ((B + Bᵀ) *ᵥ v) =
      (vk 0 ⬝ᵥ (Mv *ᵥ vk 0) +
        (∑ k : Fin m,
          (vk k.succ - vk k.castSucc) ⬝ᵥ (Mv *ᵥ (vk k.succ - vk k.castSucc))) +
        vk (Fin.last m) ⬝ᵥ (Mv *ᵥ vk (Fin.last m))) +
      (τ / 2) *
        (vk 0 ⬝ᵥ (D *ᵥ vk 0) +
          (∑ k : Fin m,
            (vk k.succ + vk k.castSucc) ⬝ᵥ (D *ᵥ (vk k.succ + vk k.castSucc))) +
          vk (Fin.last m) ⬝ᵥ (D *ᵥ vk (Fin.last m))) := by
  intro B vk
  rw [dotProduct_add_transpose_eq_two_mul]
  have hB : v ⬝ᵥ (B *ᵥ v) =
      (∑ k : Fin (m + 1), vk k ⬝ᵥ ((Mv + (τ / 2) • D) *ᵥ vk k)) +
        ∑ k : Fin m, vk k.succ ⬝ᵥ ((-Mv + (τ / 2) • D) *ᵥ vk k.castSucc) := by
    dsimp only [B, vk]; rw [trapezoidalForwardBlock_def]
    exact blockLowerBidiag_quadForm (Mv + (τ / 2) • D) (-Mv + (τ / 2) • D) m v
  have hdiag : (∑ k : Fin (m + 1), vk k ⬝ᵥ ((Mv + (τ / 2) • D) *ᵥ vk k)) =
      (∑ k : Fin (m + 1), vk k ⬝ᵥ (Mv *ᵥ vk k)) +
        (τ / 2) * ∑ k : Fin (m + 1), vk k ⬝ᵥ (D *ᵥ vk k) := by
    simp_rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
  have hsub : (∑ k : Fin m, vk k.succ ⬝ᵥ ((-Mv + (τ / 2) • D) *ᵥ vk k.castSucc)) =
      -(∑ k : Fin m, vk k.succ ⬝ᵥ (Mv *ᵥ vk k.castSucc)) +
        (τ / 2) * ∑ k : Fin m, vk k.succ ⬝ᵥ (D *ᵥ vk k.castSucc) := by
    simp_rw [add_mulVec, neg_mulVec, smul_mulVec, dotProduct_add, dotProduct_neg, dotProduct_smul,
      smul_eq_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
  have hteleM := sum_quadForm_sub_telescoping hMv m vk
  have hteleD := sum_quadForm_add_telescoping hD m vk
  rw [hB, hdiag, hsub, hteleM, hteleD]
  ring

/-- **Trapezoidal mixed-term positive definiteness for self-adjoint coercive operators**: if
`Mv.PosDef`, `D.PosSemidef`, and `0 < τ`, then
`trapezoidalForwardBlock Mv D τ K + (trapezoidalForwardBlock Mv D τ K)ᵀ` is symmetric positive
definite for every `K : ℕ`. -/
theorem posDef_trapezoidalForwardBlock_add_transpose {n : Type*} [Finite n]
    {Mv D : Matrix n n ℝ} (hMv : Mv.PosDef) (hD : D.PosSemidef)
    {τ : ℝ} (hτ : 0 < τ) (K : ℕ) :
    (trapezoidalForwardBlock Mv D τ K + (trapezoidalForwardBlock Mv D τ K)ᵀ).PosDef := by
  have := Fintype.ofFinite n
  have hHerm : (trapezoidalForwardBlock Mv D τ K +
      (trapezoidalForwardBlock Mv D τ K)ᵀ).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_add, transpose_transpose,
      add_comm]
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun v hv ↦ ?_⟩
  rw [star_trivial]
  cases K with
  | zero => exact False.elim (hv (funext fun x ↦ Fin.elim0 x.1))
  | succ m =>
    let vk : Fin (m + 1) → n → ℝ := fun k p ↦ v (k, p)
    have htele := dotProduct_trapezoidalForwardBlock_add_transpose_succ
      hMv.isHermitian.isSymm hD.isHermitian.isSymm τ m v
    dsimp only at htele
    change 0 < v ⬝ᵥ ((trapezoidalForwardBlock Mv D τ (m + 1) +
      (trapezoidalForwardBlock Mv D τ (m + 1))ᵀ) *ᵥ v)
    rw [htele]
    have h0 := instat_posSemidef_quad_nonneg hMv.posSemidef (vk 0)
    have hmid : 0 ≤ ∑ k : Fin m,
        (vk k.succ - vk k.castSucc) ⬝ᵥ (Mv *ᵥ (vk k.succ - vk k.castSucc)) :=
      Finset.sum_nonneg fun k _ ↦
        instat_posSemidef_quad_nonneg hMv.posSemidef (vk k.succ - vk k.castSucc)
    have hlast := instat_posSemidef_quad_nonneg hMv.posSemidef (vk (Fin.last m))
    have hDblock : 0 ≤ (τ / 2) * (vk 0 ⬝ᵥ (D *ᵥ vk 0) +
        (∑ k : Fin m, (vk k.succ + vk k.castSucc) ⬝ᵥ (D *ᵥ (vk k.succ + vk k.castSucc))) +
        vk (Fin.last m) ⬝ᵥ (D *ᵥ vk (Fin.last m))) := by
      refine mul_nonneg (by positivity) ?_
      have hd0 := instat_posSemidef_quad_nonneg hD (vk 0)
      have hdmid : 0 ≤ ∑ k : Fin m,
          (vk k.succ + vk k.castSucc) ⬝ᵥ (D *ᵥ (vk k.succ + vk k.castSucc)) :=
        Finset.sum_nonneg fun k _ ↦ instat_posSemidef_quad_nonneg hD (vk k.succ + vk k.castSucc)
      have hdlast := instat_posSemidef_quad_nonneg hD (vk (Fin.last m))
      linarith
    refine lt_of_le_of_ne (by linarith) fun heq ↦ hv ?_
    exact eq_zero_of_telescoping_quadForm_eq_zero hMv (by linarith) (by linarith)

end TrapezoidalKKT

/-! ### 5. Concrete Non-Degenerate Space–Time and Trajectory Witnesses -/

section Witnesses

private def instatWitnessMv : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 1

private def instatWitnessD : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else if i = 0 then 1 else -1

private lemma instatWitnessMv_posDef : instatWitnessMv.PosDef := by
  have hHerm : instatWitnessMv.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [instatWitnessMv]
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun x hx ↦ ?_⟩
  have hx_cases : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h0; push Not at h0; apply hx; ext i; fin_cases i <;> [exact h0.1; exact h0.2]
  have hval : star x ⬝ᵥ (instatWitnessMv *ᵥ x) = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, instatWitnessMv, of_apply,
      Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]; ring
  rw [hval]
  rcases hx_cases with h0 | h1
  · have := sq_pos_of_ne_zero h0; positivity
  · have := sq_pos_of_ne_zero h1; positivity

private lemma instatWitnessMv_offDiag : instatWitnessMv 0 1 ≠ 0 := by simp [instatWitnessMv]

private lemma instatWitnessD_nonsymm : instatWitnessD ≠ instatWitnessDᵀ := by
  intro heq; have h01 := congrFun (congrFun heq 0) 1
  simp [instatWitnessD] at h01; norm_num at h01

private lemma instatWitnessD_add_posSemidef : (instatWitnessD + instatWitnessDᵀ).PosSemidef := by
  have hDD : instatWitnessD + instatWitnessDᵀ = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [instatWitnessD, Function.swap] <;> norm_num
  rw [hDD]
  exact ((PosDef.one (n := Fin 2) (R := ℝ)).smul (by norm_num : (0 : ℝ) < 4)).posSemidef

/-- **Concrete `K = 2` time-step non-symmetric space–time KKT witness**: on `Fin 2`, there exist a
non-diagonal SPD mass matrix `Mv` (`Mv 0 1 ≠ 0`), a non-symmetric convection–diffusion matrix
`D ≠ Dᵀ` with `(D + Dᵀ).PosSemidef`, and `τ > 0`, `β > 0` such that both forward blocks are
non-symmetric while both KKT matrices are symmetric and invertible and `B + Bᵀ` is SPD. -/
theorem exists_backwardEuler_and_trapezoidal_fin_two_witness :
    ∃ (Mv D : Matrix (Fin 2) (Fin 2) ℝ) (τ β : ℝ),
      Mv.PosDef ∧ Mv 0 1 ≠ 0 ∧ D ≠ Dᵀ ∧ (D + Dᵀ).PosSemidef ∧ 0 < τ ∧ 0 < β ∧
      backwardEulerForwardBlock Mv D τ 2 ≠ (backwardEulerForwardBlock Mv D τ 2)ᵀ ∧
      trapezoidalForwardBlock Mv D τ 2 ≠ (trapezoidalForwardBlock Mv D τ 2)ᵀ ∧
      (backwardEulerKKTMatrix Mv D τ β 2).IsSymm ∧ IsUnit (backwardEulerKKTMatrix Mv D τ β 2) ∧
      (backwardEulerForwardBlock Mv D τ 2 + (backwardEulerForwardBlock Mv D τ 2)ᵀ).PosDef ∧
      (trapezoidalKKTMatrix Mv D τ β 2).IsSymm ∧ IsUnit (trapezoidalKKTMatrix Mv D τ β 2) := by
  have hτ : (0 : ℝ) < 1 / 2 := by norm_num
  have hβ : (0 : ℝ) < 1 := by norm_num
  have hBE_nonsymm :
      backwardEulerForwardBlock instatWitnessMv instatWitnessD (1 / 2) 2 ≠
        (backwardEulerForwardBlock instatWitnessMv instatWitnessD (1 / 2) 2)ᵀ := fun heq ↦ by
    have h := congrFun (congrFun heq ((1 : Fin 2), (0 : Fin 2))) ((0 : Fin 2), (0 : Fin 2))
    simp [instatWitnessMv, instatWitnessD] at h
  have hCN_nonsymm :
      trapezoidalForwardBlock instatWitnessMv instatWitnessD (1 / 2) 2 ≠
        (trapezoidalForwardBlock instatWitnessMv instatWitnessD (1 / 2) 2)ᵀ := fun heq ↦ by
    have h := congrFun (congrFun heq ((1 : Fin 2), (0 : Fin 2))) ((0 : Fin 2), (0 : Fin 2))
    simp [instatWitnessMv, instatWitnessD] at h; norm_num at h
  exact ⟨instatWitnessMv, instatWitnessD, 1 / 2, 1, instatWitnessMv_posDef, instatWitnessMv_offDiag,
    instatWitnessD_nonsymm, instatWitnessD_add_posSemidef, hτ, hβ, hBE_nonsymm, hCN_nonsymm,
    isSymm_backwardEulerKKTMatrix instatWitnessMv_posDef instatWitnessD (1 / 2) 1 2,
    isUnit_backwardEulerKKTMatrix instatWitnessMv_posDef instatWitnessD hτ hβ 2,
    posDef_backwardEulerForwardBlock_add_transpose instatWitnessMv_posDef
      instatWitnessD_add_posSemidef hτ 2,
    isSymm_trapezoidalKKTMatrix instatWitnessMv_posDef instatWitnessD (1 / 2) 1 2,
    isUnit_trapezoidalKKTMatrix instatWitnessMv_posDef instatWitnessD hτ hβ 2⟩

/-- **Concrete non-stationary semi-discrete KKT trajectory witness**: on `[0, 1]` with `Fin 2`,
non-diagonal SPD `Mv` (`Mv 0 1 ≠ 0`), and non-symmetric `D ≠ Dᵀ`, there exist an explicit
time-varying KKT solution `(vStar, dvStar, ζStar, dζStar)` and a distinct competing feasible
trajectory `(0, 0, uAlt)` with strictly higher `semiDiscreteCost`. -/
theorem exists_semiDiscreteKKT_optimal_witness :
    ∃ (Mv D : Matrix (Fin 2) (Fin 2) ℝ)
      (vd f vStar dvStar ζStar dζStar uStar uAlt : ℝ → Fin 2 → ℝ),
      Mv.PosDef ∧ Mv 0 1 ≠ 0 ∧ D ≠ Dᵀ ∧ uStar = (fun t ↦ (1 / (1 : ℝ)) • ζStar t) ∧
      IsSemiDiscreteKKTSol Mv D vd f 1 0 1 vStar dvStar ζStar dζStar ∧
      IsSemiDiscreteFeasible Mv D f 1 0 0 0 uAlt ∧
      semiDiscreteCost Mv 1 vd 1 vStar uStar < semiDiscreteCost Mv 1 vd 1 0 uAlt := by
  let z₀ : Fin 2 → ℝ := fun _ ↦ 3
  let yAdj : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 5
  let yFwd : Fin 2 → ℝ := fun i ↦ if i = 0 then 5 else -1
  let vStar : ℝ → Fin 2 → ℝ := fun t i ↦ t * z₀ i
  let dvStar : ℝ → Fin 2 → ℝ := fun _ i ↦ z₀ i
  let ζStar : ℝ → Fin 2 → ℝ := fun t i ↦ (1 - t) * z₀ i
  let dζStar : ℝ → Fin 2 → ℝ := fun _ i ↦ -z₀ i
  let uStar : ℝ → Fin 2 → ℝ := fun t ↦ (1 / (1 : ℝ)) • ζStar t
  let vd : ℝ → Fin 2 → ℝ := fun t i ↦ vStar t i - dζStar t i + (1 - t) * yAdj i
  let f : ℝ → Fin 2 → ℝ := fun t ↦
    instatWitnessMv *ᵥ dvStar t + instatWitnessD *ᵥ vStar t - instatWitnessMv *ᵥ ζStar t
  let uAlt : ℝ → Fin 2 → ℝ := fun t i ↦ -z₀ i - t * yFwd i + (1 - t) * z₀ i
  have hKKT : IsSemiDiscreteKKTSol instatWitnessMv instatWitnessD vd f 1 0 1
      vStar dvStar ζStar dζStar := by
    refine ⟨by ext i; simp [vStar], by ext i; simp [ζStar],
      fun t _ ↦ ⟨?_, ?_, ?_, by ext i; simp [f]⟩⟩
    · exact hasDerivWithinAt_pi.mpr fun i ↦ (hasDerivAt_mul_const (z₀ i)).hasDerivWithinAt
    · refine hasDerivWithinAt_pi.mpr fun i ↦ ?_
      have hd1 : HasDerivAt (fun s : ℝ ↦ (1 - s) * z₀ i) (-z₀ i) t := by
        simpa only [zero_sub, neg_one_mul] using
          (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).mul_const (z₀ i))
      exact hd1.hasDerivWithinAt
    · ext i; fin_cases i <;>
        simp [instatWitnessMv, instatWitnessD, vd, vStar, dζStar, ζStar, z₀, yAdj, mulVec,
          dotProduct, Fin.sum_univ_two] <;> ring
  have hfeasAlt : IsSemiDiscreteFeasible instatWitnessMv instatWitnessD f 1 0 0 0 uAlt := by
    refine ⟨rfl, fun t _ ↦ ⟨?_, ?_⟩⟩
    · exact hasDerivWithinAt_pi.mpr fun _ ↦ hasDerivWithinAt_const t (Set.Icc 0 1) (0 : ℝ)
    · ext i; fin_cases i <;>
        simp [instatWitnessMv, instatWitnessD, f, dvStar, vStar, ζStar, uAlt, z₀, yFwd, mulVec,
          dotProduct, Fin.sum_univ_two] <;> ring
  have hvd_cont : ContinuousOn vd (Set.Icc 0 1) := by
    rw [continuousOn_pi]; intro i; dsimp only [vd, vStar, dζStar]; fun_prop
  have huAlt_cont : ContinuousOn uAlt (Set.Icc 0 1) := by
    rw [continuousOn_pi]; intro i; dsimp only [uAlt]; fun_prop
  have hne : ∃ t ∈ Set.Icc (0 : ℝ) 1, (0 : ℝ → Fin 2 → ℝ) t ≠ vStar t ∨ uAlt t ≠ uStar t :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, Or.inl fun heq ↦ by
      have h0 := congrFun heq 0; simp [vStar, z₀] at h0⟩
  have hstrict := semiDiscreteCost_lt_of_isSemiDiscreteKKTSol instatWitnessMv_posDef
    instatWitnessD vd f zero_lt_one 0 zero_lt_one rfl hKKT hfeasAlt hvd_cont
    continuousOn_const continuousOn_const continuousOn_const huAlt_cont hne
  exact ⟨instatWitnessMv, instatWitnessD, vd, f, vStar, dvStar, ζStar, dζStar, uStar, uAlt,
    instatWitnessMv_posDef, instatWitnessMv_offDiag, instatWitnessD_nonsymm,
    rfl, hKKT, hfeasAlt, hstrict⟩

end Witnesses

end Papers.arxiv_2408_17312
