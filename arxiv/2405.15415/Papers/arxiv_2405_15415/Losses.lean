module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Houssem Sifaou, Osvaldo Simeone,
   "Semi-Supervised Learning via Cross-Prediction-Powered Inference for Wireless Systems",
   arXiv:2405.15415 (v1), https://arxiv.org/abs/2405.15415v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2405_15415.Defs

import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Measure.Count
import TauCeti.Probability.Independence.Map

/-!
# Empirical, Semi-Supervised, and Cross-Prediction-Powered Loss Functionals

This module formalizes the algebraic reductions, unbiasedness theorems, and convexity guarantees
for the finite-sample and population loss functionals (defined in
`Papers.arxiv_2405_15415.Defs`) from Sections I–IV-A (and the GLM convexity remark in
Section IV-B) of Sifaou and Simeone, *Semi-Supervised Learning via Cross-Prediction-Powered
Inference for Wireless Systems* (`arXiv:2405.15415v1`), in Lean under standard Lean axioms.

## Main declarations

* `isEqualSizeFold_finProdFold`, `IsEqualSizeFold.pos_of_pos`, `IsEqualSizeFold.inv_mul_card`:
  equal-sized fold properties.
* `ppRectifier_eq_sub_ermLoss`, `cpRectifier_eq_sub_ermLoss`, `tunedPpiLoss_zero`,
  `tunedPpiLoss_one`, `tunedPpiLoss_eq_weighted_sum`, `tunedCppiLoss_zero`, `tunedCppiLoss_one`,
  `tunedCppiLoss_const_predictor`, `tunedCppiLoss_eq_weighted_sum`: algebraic reductions.
* `integral_ermLoss`, `integral_ssLoss`, `integral_ssLoss_sub_populationLoss`,
  `integral_ppRectifier`, `integral_ppiLoss`, `integral_tunedPpiLoss`, `integral_cpRectifier`,
  `integral_cppiLoss`, `integral_tunedCppiLoss`, `integral_ppiLoss_of_indepFun`,
  `integral_tunedPpiLoss_of_indepFun`, `integral_cpRectifier_of_indepFun`,
  `integral_cppiLoss_of_indepFun`, `integral_tunedCppiLoss_of_indepFun`: expectation, SS bias,
  and unbiasedness for deterministic and independent random fold-trained predictors.
* `ermLoss_convexOn`, `ssLoss_convexOn`, `tunedPpiLoss_convexOn_of_glm`,
  `tunedCppiLoss_convexOn_of_glm`, `tunedCppiLoss_strictConvexOn_of_glm`,
  `not_convexOn_tunedCppiLoss_of_general_convex_witness`,
  `exists_tunedCppiLoss_unbiased_convex_witness`: ERM/SS/GLM convexity, non-GLM counterexample,
  and simultaneous non-vacuity witness (`K = 2`, `lam ∈ (0, 1)`, unbiasedness, strict convexity).

## Source correspondence

From `arxiv_version.tex` (arXiv:2405.15415v1):

* Section II (`\label{problem_def}`, `\eqref{estimand}`, `\eqref{classic_loss}`,
  `\eqref{SS_loss}`): `integral_ermLoss`, `integral_ssLoss`,
  `integral_ssLoss_sub_populationLoss`, `ermLoss_convexOn`, `ssLoss_convexOn`.
* Sections I & III-A–B (`\eqref{loss_ppi_intro}`, `\eqref{ppi_loss}`, `\eqref{tunedppi_loss}`):
  `ppRectifier_eq_sub_ermLoss`, `tunedPpiLoss_zero`, `tunedPpiLoss_one`,
  `tunedPpiLoss_eq_weighted_sum`, `integral_ppRectifier`, `integral_ppiLoss`,
  `integral_tunedPpiLoss`, `tunedPpiLoss_convexOn_of_glm`.
* Sections I, III-C, & IV-A (`\label{cp_sec}`, `\eqref{cppi_loss_intro}`, `\eqref{cp_loss}`,
  `\eqref{tcploss}`, `\eqref{unbiased}`): `isEqualSizeFold_finProdFold`,
  `cpRectifier_eq_sub_ermLoss`, `tunedCppiLoss_zero`, `tunedCppiLoss_one`,
  `tunedCppiLoss_const_predictor`, `tunedCppiLoss_eq_weighted_sum`, `integral_cpRectifier`,
  `integral_cppiLoss`, `integral_tunedCppiLoss`, `integral_cpRectifier_of_indepFun`,
  `integral_cppiLoss_of_indepFun`, `integral_tunedCppiLoss_of_indepFun`.
* Section IV-B (line 554): `tunedPpiLoss_convexOn_of_glm`, `tunedCppiLoss_convexOn_of_glm`,
  `tunedCppiLoss_strictConvexOn_of_glm`, `not_convexOn_tunedCppiLoss_of_general_convex_witness`,
  `exists_tunedCppiLoss_unbiased_convex_witness`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_15415

open MeasureTheory ProbabilityTheory Set

/-! ### Fold Partition Properties -/

section Folds

variable {n K : ℕ}

/-- The contiguous block partition `finProdFold K m` always has equal-sized folds. -/
theorem isEqualSizeFold_finProdFold (K m : ℕ) : IsEqualSizeFold (finProdFold K m) := by
  intro k
  have hcard : (Finset.univ.filter fun i : Fin (K * m) ↦ finProdFold K m i = k).card = m := by
    calc (Finset.univ.filter fun i : Fin (K * m) ↦ finProdFold K m i = k).card
        = (Finset.univ.filter fun p : Fin K × Fin m ↦ p.1 = k).card := by
          refine Finset.card_bij (fun i _ ↦ finProdFinEquiv.symm i) ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
          · exact fun _ _ _ _ h ↦ finProdFinEquiv.symm.injective h
          · intro p hp; refine ⟨finProdFinEquiv p, ?_, finProdFinEquiv.left_inv p⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            rw [finProdFold_def]; dsimp only; rw [Equiv.symm_apply_apply]; exact hp
      _ = m := by
          rw [show (Finset.univ.filter fun p : Fin K × Fin m ↦ p.1 = k) =
              Finset.image (fun j : Fin m ↦ (k, j)) Finset.univ by ext ⟨k', j⟩; simp [eq_comm]]
          rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2),
            Finset.card_univ, Fintype.card_fin]
  rw [hcard, mul_comm]

/-- If `fold : Fin n → Fin K` has equal-sized folds and `0 < n`, then `0 < K`. -/
lemma IsEqualSizeFold.pos_of_pos {fold : Fin n → Fin K}
    (_hfold : IsEqualSizeFold fold) (hn : 0 < n) : 0 < K := (fold ⟨0, hn⟩).pos

/-- For an equal-sized fold assignment with `0 < n`, `(n : ℝ)⁻¹ * (fold_k).card = (K : ℝ)⁻¹`. -/
lemma IsEqualSizeFold.inv_mul_card {fold : Fin n → Fin K} (hfold : IsEqualSizeFold fold)
    (hn : 0 < n) (k : Fin K) :
    (n : ℝ)⁻¹ * ((Finset.univ.filter fun i ↦ fold i = k).card : ℝ) = (K : ℝ)⁻¹ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hfold.pos_of_pos hn).ne'
  have hEq : ((Finset.univ.filter fun i ↦ fold i = k).card : ℝ) * (K : ℝ) = (n : ℝ) := by
    exact_mod_cast hfold k
  field_simp [hn0, hK0]; linarith

end Folds

/-! ### Algebraic Reductions and Fiberwise Fold Identities -/

section Algebra

variable {Θ 𝒳 𝒴 : Type*} {n N K : ℕ} (loss : Θ → 𝒳 → 𝒴 → ℝ)
  (X : Fin n → 𝒳) (Y : Fin n → 𝒴)

private lemma sum_filter_fold_eq_sum {M : Type*} [AddCommMonoid M]
    (fold : Fin n → Fin K) (g : Fin n → M) :
    ∑ k : Fin K, ∑ i ∈ Finset.univ.filter (fun i ↦ fold i = k), g i = ∑ i : Fin n, g i :=
  Finset.sum_fiberwise Finset.univ fold g

/-- Splitting the difference in `ppRectifier` yields the predicted labeled loss minus `ermLoss`. -/
theorem ppRectifier_eq_sub_ermLoss (f : 𝒳 → 𝒴) (θ : Θ) : ppRectifier loss X Y f θ =
    (n : ℝ)⁻¹ * ∑ i : Fin n, loss θ (X i) (f (X i)) - ermLoss loss X Y θ := by
  simp [ppRectifier_apply, Finset.sum_sub_distrib, mul_sub]

/-- Splitting the difference in `cpRectifier` yields fold-wise predicted loss minus `ermLoss`. -/
theorem cpRectifier_eq_sub_ermLoss (fold : Fin n → Fin K) (f : Fin K → 𝒳 → 𝒴) (θ : Θ) :
    cpRectifier loss X Y fold f θ = (n : ℝ)⁻¹ * ∑ k : Fin K,
        ∑ i ∈ Finset.univ.filter (fun i ↦ fold i = k), loss θ (X i) (f k (X i)) -
      ermLoss loss X Y θ := by
  have hsum : ∑ k : Fin K, ∑ i ∈ Finset.univ.filter (fun i ↦ fold i = k), loss θ (X i) (Y i) =
      ∑ i : Fin n, loss θ (X i) (Y i) := sum_filter_fold_eq_sum fold _
  simp [cpRectifier_apply, Finset.sum_sub_distrib, mul_sub, hsum]

/-- At `lam = 0`, `tunedPpiLoss` reduces to `ermLoss`. -/
theorem tunedPpiLoss_zero (Xtilde : Fin N → 𝒳) (f : 𝒳 → 𝒴) (θ : Θ) :
    tunedPpiLoss loss X Y Xtilde f 0 θ = ermLoss loss X Y θ := by simp

/-- At `lam = 1`, `tunedPpiLoss` reduces to `ppiLoss`. -/
theorem tunedPpiLoss_one (Xtilde : Fin N → 𝒳) (f : 𝒳 → 𝒴) (θ : Θ) :
    tunedPpiLoss loss X Y Xtilde f 1 θ = ppiLoss loss X Y Xtilde f θ := by
  simp [Finset.sum_sub_distrib]; ring

/-- `tunedPpiLoss` equals the affine combination `(1 - lam) * ermLoss + lam * ppiLoss`. -/
theorem tunedPpiLoss_eq_weighted_sum (Xtilde : Fin N → 𝒳) (f : 𝒳 → 𝒴) (lam : ℝ) (θ : Θ) :
    tunedPpiLoss loss X Y Xtilde f lam θ =
      (1 - lam) * ermLoss loss X Y θ + lam * ppiLoss loss X Y Xtilde f θ := by
  simp [Finset.sum_sub_distrib]; ring

/-- At `lam = 0`, `tunedCppiLoss` reduces to `ermLoss`. -/
theorem tunedCppiLoss_zero (Xtilde : Fin N → 𝒳) (fold : Fin n → Fin K) (f : Fin K → 𝒳 → 𝒴)
    (θ : Θ) : tunedCppiLoss loss X Y Xtilde fold f 0 θ = ermLoss loss X Y θ := by simp

/-- At `lam = 1`, `tunedCppiLoss` reduces to `cppiLoss`. -/
theorem tunedCppiLoss_one (Xtilde : Fin N → 𝒳) (fold : Fin n → Fin K) (f : Fin K → 𝒳 → 𝒴)
    (θ : Θ) : tunedCppiLoss loss X Y Xtilde fold f 1 θ = cppiLoss loss X Y Xtilde fold f θ := by
  rw [tunedCppiLoss_eq_ermLoss_add, cppiLoss_eq_sub_cpRectifier, cpRectifier_eq_sub_ermLoss]; ring

/-- When all `K > 0` fold predictors equal `g`, `tunedCppiLoss` reduces to `tunedPpiLoss`. -/
theorem tunedCppiLoss_const_predictor (Xtilde : Fin N → 𝒳) (fold : Fin n → Fin K) (g : 𝒳 → 𝒴)
    (hK : 0 < K) (lam : ℝ) (θ : Θ) :
    tunedCppiLoss loss X Y Xtilde fold (fun _ ↦ g) lam θ =
      tunedPpiLoss loss X Y Xtilde g lam θ := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hU : (N : ℝ)⁻¹ * (K : ℝ)⁻¹ *
        ∑ _k : Fin K, ∑ j : Fin N, loss θ (Xtilde j) (g (Xtilde j)) =
      (N : ℝ)⁻¹ * ∑ j : Fin N, loss θ (Xtilde j) (g (Xtilde j)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hK0]
  have hL : ∑ k : Fin K, ∑ i ∈ Finset.univ.filter (fun i ↦ fold i = k),
        loss θ (X i) (g (X i)) = ∑ i : Fin n, loss θ (X i) (g (X i)) :=
    sum_filter_fold_eq_sum fold _
  rw [tunedCppiLoss_apply, tunedPpiLoss_apply, hU, hL]

/-- `tunedCppiLoss` equals the affine combination `(1 - lam) * ermLoss + lam * cppiLoss`. -/
theorem tunedCppiLoss_eq_weighted_sum (Xtilde : Fin N → 𝒳) (fold : Fin n → Fin K)
    (f : Fin K → 𝒳 → 𝒴) (lam : ℝ) (θ : Θ) : tunedCppiLoss loss X Y Xtilde fold f lam θ =
      (1 - lam) * ermLoss loss X Y θ + lam * cppiLoss loss X Y Xtilde fold f θ := by
  rw [tunedCppiLoss_eq_ermLoss_add, cppiLoss_eq_sub_cpRectifier, cpRectifier_eq_sub_ermLoss]; ring

end Algebra

/-! ### Expectation, Semi-Supervised Bias, and Unbiasedness -/

section Expectation

variable {Ω Θ 𝒳 𝒴 ℳ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
  {P : Measure Ω} {P_XY : Measure (𝒳 × 𝒴)}

private lemma integral_loss_of_hasLaw {X : Ω → 𝒳} {Y : Ω → 𝒴} {loss : Θ → 𝒳 → 𝒴 → ℝ}
    {θ : Θ} (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) P_XY P)
    (hInt : Integrable (fun z : 𝒳 × 𝒴 ↦ loss θ z.1 z.2) P_XY) :
    Integrable (fun ω ↦ loss θ (X ω) (Y ω)) P ∧
      ∫ ω, loss θ (X ω) (Y ω) ∂P = populationLoss loss P_XY θ :=
  ⟨hXY.integrable_fun_comp hInt, by simpa [populationLoss_apply] using hXY.integral_comp hInt.1⟩

private lemma integral_pred_of_hasLaw {X : Ω → 𝒳} {loss : Θ → 𝒳 → 𝒴 → ℝ} {f : 𝒳 → 𝒴} {θ : Θ}
    (hX : HasLaw X (P_XY.map Prod.fst) P)
    (hInt : Integrable (fun x : 𝒳 ↦ loss θ x (f x)) (P_XY.map Prod.fst)) :
    Integrable (fun ω ↦ loss θ (X ω) (f (X ω))) P ∧
      ∫ ω, loss θ (X ω) (f (X ω)) ∂P = ∫ x : 𝒳, loss θ x (f x) ∂(P_XY.map Prod.fst) :=
  ⟨hX.integrable_fun_comp hInt, by simpa using hX.integral_comp hInt.1⟩

private lemma integral_pred_of_indepFun [IsProbabilityMeasure P] [MeasurableSpace ℳ]
    {loss : Θ → 𝒳 → 𝒴 → ℝ} {pred : ℳ → 𝒳 → 𝒴} {m : Ω → ℳ} {X : Ω → 𝒳} {θ : Θ}
    (hm : AEMeasurable m P) (hX : HasLaw X (P_XY.map Prod.fst) P) (hIndep : IndepFun m X P)
    (hInt : Integrable (fun p : ℳ × 𝒳 ↦ loss θ p.2 (pred p.1 p.2))
      ((P.map m).prod (P_XY.map Prod.fst))) :
    Integrable (fun ω ↦ loss θ (X ω) (pred (m ω) (X ω))) P ∧
      ∫ ω, loss θ (X ω) (pred (m ω) (X ω)) ∂P =
        ∫ p : ℳ × 𝒳, loss θ p.2 (pred p.1 p.2) ∂((P.map m).prod (P_XY.map Prod.fst)) := by
  have hPair := hIndep.hasLaw_prod (hasLaw_map hm) hX
  exact ⟨hPair.integrable_fun_comp hInt, by simpa using hPair.integral_comp hInt.1⟩

private lemma integral_ermLoss_aux {n : ℕ} (hn : 0 < n) {loss : Θ → 𝒳 → 𝒴 → ℝ}
    {X : Ω → Fin n → 𝒳} {Y : Ω → Fin n → 𝒴} {θ : Θ}
    (hXY : ∀ i : Fin n, HasLaw (fun ω ↦ (X ω i, Y ω i)) P_XY P)
    (hInt : Integrable (fun z : 𝒳 × 𝒴 ↦ loss θ z.1 z.2) P_XY) :
    Integrable (fun ω ↦ ermLoss loss (X ω) (Y ω) θ) P ∧
      ∫ ω, ermLoss loss (X ω) (Y ω) θ ∂P = populationLoss loss P_XY θ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [ermLoss_apply]
  refine ⟨(integrable_finsetSum _ fun i _ ↦ (integral_loss_of_hasLaw (hXY i) hInt).1).const_mul _,
    ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (integral_loss_of_hasLaw (hXY i) hInt).1]
  simp [fun i ↦ (integral_loss_of_hasLaw (hXY i) hInt).2, inv_mul_cancel_left₀ hn0]

private lemma integral_foldSum_eq {n K : ℕ} (hn : 0 < n) {fold : Fin n → Fin K}
    (hfold : IsEqualSizeFold fold) {g : Fin K → Ω → Fin n → ℝ} {μ : Fin K → ℝ}
    (hInt : ∀ k : Fin K, ∀ i ∈ Finset.univ.filter (fun i ↦ fold i = k),
      Integrable (fun ω ↦ g k ω i) P)
    (hEq : ∀ k : Fin K, ∀ i ∈ Finset.univ.filter (fun i ↦ fold i = k),
      ∫ ω, g k ω i ∂P = μ k) :
    Integrable (fun ω ↦ (n : ℝ)⁻¹ * ∑ k : Fin K,
        ∑ i ∈ Finset.univ.filter (fun i ↦ fold i = k), g k ω i) P ∧
      ∫ ω, (n : ℝ)⁻¹ * ∑ k : Fin K,
          ∑ i ∈ Finset.univ.filter (fun i ↦ fold i = k), g k ω i ∂P =
        (K : ℝ)⁻¹ * ∑ k : Fin K, μ k := by
  refine ⟨(integrable_finsetSum _ fun k _ ↦
    integrable_finsetSum _ fun i hi ↦ hInt k i hi).const_mul _, ?_⟩
  rw [integral_const_mul,
    integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun i hi ↦ hInt k i hi]
  have hkEq : ∀ k : Fin K, ∫ ω, ∑ i ∈ Finset.univ.filter (fun i ↦ fold i = k), g k ω i ∂P =
      ((Finset.univ.filter fun i ↦ fold i = k).card : ℝ) * μ k := fun k ↦ by
    rw [integral_finsetSum _ fun i hi ↦ hInt k i hi, Finset.sum_congr rfl (hEq k),
      Finset.sum_const, nsmul_eq_mul]
  simp_rw [hkEq, Finset.mul_sum, ← mul_assoc, hfold.inv_mul_card hn]

private lemma integral_unlabeledSum_eq {N K : ℕ} (hK : 0 < K) (hN : 0 < N)
    {g : Fin K → Ω → Fin N → ℝ} {μ : Fin K → ℝ}
    (hInt : ∀ k : Fin K, ∀ j : Fin N, Integrable (fun ω ↦ g k ω j) P)
    (hEq : ∀ k : Fin K, ∀ j : Fin N, ∫ ω, g k ω j ∂P = μ k) :
    Integrable (fun ω ↦ ((K * N : ℕ) : ℝ)⁻¹ * ∑ k : Fin K, ∑ j : Fin N, g k ω j) P ∧
      ∫ ω, ((K * N : ℕ) : ℝ)⁻¹ * ∑ k : Fin K, ∑ j : Fin N, g k ω j ∂P =
        (K : ℝ)⁻¹ * ∑ k : Fin K, μ k := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  refine ⟨(integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j _ ↦
    hInt k j).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j _ ↦ hInt k j]
  have hkU : ∀ k : Fin K, ∫ ω, ∑ j : Fin N, g k ω j ∂P = (N : ℝ) * μ k := fun k ↦ by
    rw [integral_finsetSum _ fun j _ ↦ hInt k j]; simp [hEq k]
  simp_rw [hkU, ← Finset.mul_sum, Nat.cast_mul, mul_inv]; field_simp [hN0, hK0]

private lemma integral_cpRectifier_gen {n K : ℕ} (hn : 0 < n) {loss : Θ → 𝒳 → 𝒴 → ℝ}
    {X : Ω → Fin n → 𝒳} {Y : Ω → Fin n → 𝒴} {fold : Fin n → Fin K} (hfold : IsEqualSizeFold fold)
    (f : Ω → Fin K → 𝒳 → 𝒴) {θ : Θ} {μ : Fin K → ℝ}
    (hXY : ∀ i : Fin n, HasLaw (fun ω ↦ (X ω i, Y ω i)) P_XY P)
    (hInt : Integrable (fun z : 𝒳 × 𝒴 ↦ loss θ z.1 z.2) P_XY)
    (hPred : ∀ k : Fin K, ∀ i : Fin n, fold i = k →
      Integrable (fun ω ↦ loss θ (X ω i) (f ω k (X ω i))) P ∧
        ∫ ω, loss θ (X ω i) (f ω k (X ω i)) ∂P = μ k) :
    Integrable (fun ω ↦ cpRectifier loss (X ω) (Y ω) fold (f ω) θ) P ∧
      ∫ ω, cpRectifier loss (X ω) (Y ω) fold (f ω) θ ∂P =
        (K : ℝ)⁻¹ * ∑ k : Fin K, μ k - populationLoss loss P_XY θ := by
  have hFold := integral_foldSum_eq hn hfold (g := fun k ω i ↦ loss θ (X ω i) (f ω k (X ω i)))
    (fun k i hi ↦ (hPred k i (Finset.mem_filter.mp hi).2).1)
    (fun k i hi ↦ (hPred k i (Finset.mem_filter.mp hi).2).2)
  have hErm := integral_ermLoss_aux hn hXY hInt
  simp_rw [cpRectifier_eq_sub_ermLoss]
  exact ⟨hFold.1.sub hErm.1, by rw [integral_sub hFold.1 hErm.1, hFold.2, hErm.2]⟩

private lemma integral_cppiLoss_gen {n N K : ℕ} (hn : 0 < n) (hN : 0 < N)
    {loss : Θ → 𝒳 → 𝒴 → ℝ} {X : Ω → Fin n → 𝒳} {Y : Ω → Fin n → 𝒴}
    {Xtilde : Ω → Fin N → 𝒳} {fold : Fin n → Fin K} (hfold : IsEqualSizeFold fold)
    (f : Ω → Fin K → 𝒳 → 𝒴) {θ : Θ} {μ : Fin K → ℝ}
    (hXY : ∀ i : Fin n, HasLaw (fun ω ↦ (X ω i, Y ω i)) P_XY P)
    (hInt : Integrable (fun z : 𝒳 × 𝒴 ↦ loss θ z.1 z.2) P_XY)
    (hPredX : ∀ k : Fin K, ∀ i : Fin n, fold i = k →
      Integrable (fun ω ↦ loss θ (X ω i) (f ω k (X ω i))) P ∧
        ∫ ω, loss θ (X ω i) (f ω k (X ω i)) ∂P = μ k)
    (hPredU : ∀ k : Fin K, ∀ j : Fin N,
      Integrable (fun ω ↦ loss θ (Xtilde ω j) (f ω k (Xtilde ω j))) P ∧
        ∫ ω, loss θ (Xtilde ω j) (f ω k (Xtilde ω j)) ∂P = μ k) :
    Integrable (fun ω ↦ cppiLoss loss (X ω) (Y ω) (Xtilde ω) fold (f ω) θ) P ∧
      ∫ ω, cppiLoss loss (X ω) (Y ω) (Xtilde ω) fold (f ω) θ ∂P = populationLoss loss P_XY θ := by
  have hU := integral_unlabeledSum_eq (hfold.pos_of_pos hn) hN
    (g := fun k ω j ↦ loss θ (Xtilde ω j) (f ω k (Xtilde ω j)))
    (fun k j ↦ (hPredU k j).1) (fun k j ↦ (hPredU k j).2)
  have hRect := integral_cpRectifier_gen hn hfold f hXY hInt hPredX
  simp_rw [cppiLoss_eq_sub_cpRectifier]
  exact ⟨hU.1.sub hRect.1, by rw [integral_sub hU.1 hRect.1, hU.2, hRect.2]; ring⟩

private lemma integral_tunedCppiLoss_gen {n N K : ℕ} (hn : 0 < n) (hN : 0 < N)
    {loss : Θ → 𝒳 → 𝒴 → ℝ} {X : Ω → Fin n → 𝒳} {Y : Ω → Fin n → 𝒴}
    {Xtilde : Ω → Fin N → 𝒳} {fold : Fin n → Fin K} (hfold : IsEqualSizeFold fold)
    (f : Ω → Fin K → 𝒳 → 𝒴) (lam : ℝ) {θ : Θ} {μ : Fin K → ℝ}
    (hXY : ∀ i : Fin n, HasLaw (fun ω ↦ (X ω i, Y ω i)) P_XY P)
    (hInt : Integrable (fun z : 𝒳 × 𝒴 ↦ loss θ z.1 z.2) P_XY)
    (hPredX : ∀ k : Fin K, ∀ i : Fin n, fold i = k →
      Integrable (fun ω ↦ loss θ (X ω i) (f ω k (X ω i))) P ∧
        ∫ ω, loss θ (X ω i) (f ω k (X ω i)) ∂P = μ k)
    (hPredU : ∀ k : Fin K, ∀ j : Fin N,
      Integrable (fun ω ↦ loss θ (Xtilde ω j) (f ω k (Xtilde ω j))) P ∧
        ∫ ω, loss θ (Xtilde ω j) (f ω k (Xtilde ω j)) ∂P = μ k) :
    ∫ ω, tunedCppiLoss loss (X ω) (Y ω) (Xtilde ω) fold (f ω) lam θ ∂P =
      populationLoss loss P_XY θ := by
  have hErm := integral_ermLoss_aux hn hXY hInt
  have hCppi := integral_cppiLoss_gen hn hN hfold f hXY hInt hPredX hPredU
  simp_rw [tunedCppiLoss_eq_weighted_sum]
  rw [integral_add (hErm.1.const_mul _) (hCppi.1.const_mul _),
    integral_const_mul, integral_const_mul, hErm.2, hCppi.2]; ring

/-- For `0 < n` identically distributed labeled pairs `(X_i, Y_i) ~ P_XY`, ERM is unbiased. -/
theorem integral_ermLoss {n : ℕ} (hn : 0 < n) {loss : Θ → 𝒳 → 𝒴 → ℝ} {X : Ω → Fin n → 𝒳}
    {Y : Ω → Fin n → 𝒴} {θ : Θ} (hXY : ∀ i : Fin n, HasLaw (fun ω ↦ (X ω i, Y ω i)) P_XY P)
    (hInt : Integrable (fun z : 𝒳 × 𝒴 ↦ loss θ z.1 z.2) P_XY) :
    ∫ ω, ermLoss loss (X ω) (Y ω) θ ∂P = populationLoss loss P_XY θ :=
  (integral_ermLoss_aux hn hXY hInt).2

/-- Expected value of the conventional semi-supervised loss `ssLoss`. -/
theorem integral_ssLoss {n N : ℕ} {loss : Θ → 𝒳 → 𝒴 → ℝ} {X : Ω → Fin n → 𝒳}
    {Y : Ω → Fin n → 𝒴} {Xtilde : Ω → Fin N → 𝒳} (f : 𝒳 → 𝒴) (γ : ℝ) {θ : Θ}
    (hXY : ∀ i : Fin n, HasLaw (fun ω ↦ (X ω i, Y ω i)) P_XY P)
    (hXtilde : ∀ j : Fin N, HasLaw (fun ω ↦ Xtilde ω j) (P_XY.map Prod.fst) P)
    (hInt : Integrable (fun z : 𝒳 × 𝒴 ↦ loss θ z.1 z.2) P_XY)
    (hIntf : Integrable (fun x : 𝒳 ↦ loss θ x (f x)) (P_XY.map Prod.fst)) :
    ∫ ω, ssLoss loss (X ω) (Y ω) (Xtilde ω) f γ θ ∂P =
      ((n : ℝ) / ((n : ℝ) + (N : ℝ))) * populationLoss loss P_XY θ +
        (γ * (N : ℝ) / ((n : ℝ) + (N : ℝ))) *
          ∫ x : 𝒳, loss θ x (f x) ∂(P_XY.map Prod.fst) := by
  have hErmInt : Integrable (fun ω ↦ ermLoss loss (X ω) (Y ω) θ) P := by
    simp only [ermLoss_apply]
    exact (integrable_finsetSum _ fun i _ ↦ (integral_loss_of_hasLaw (hXY i) hInt).1).const_mul _
  have hInt2 : Integrable (fun ω ↦ (γ / ((n : ℝ) + (N : ℝ))) *
      ∑ j : Fin N, loss θ (Xtilde ω j) (f (Xtilde ω j))) P :=
    (integrable_finsetSum _ fun j _ ↦ (integral_pred_of_hasLaw (hXtilde j) hIntf).1).const_mul _
  simp_rw [ssLoss_eq_ermLoss]
  rw [integral_add (hErmInt.const_mul _) hInt2, integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun j _ ↦ (integral_pred_of_hasLaw (hXtilde j) hIntf).1]
  have hFirst : ((n : ℝ) / ((n : ℝ) + (N : ℝ))) * ∫ ω, ermLoss loss (X ω) (Y ω) θ ∂P =
      ((n : ℝ) / ((n : ℝ) + (N : ℝ))) * populationLoss loss P_XY θ := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [integral_ermLoss hn hXY hInt]
  have hSecond : ∑ j : Fin N, ∫ ω, loss θ (Xtilde ω j) (f (Xtilde ω j)) ∂P =
      (N : ℝ) * ∫ x : 𝒳, loss θ x (f x) ∂(P_XY.map Prod.fst) := by
    simp [fun j ↦ (integral_pred_of_hasLaw (hXtilde j) hIntf).2]
  rw [hFirst, hSecond]; ring

/-- Exact bias formula for the conventional semi-supervised loss when `0 < n + N`. -/
theorem integral_ssLoss_sub_populationLoss {n N : ℕ} (hnN : 0 < n + N) {loss : Θ → 𝒳 → 𝒴 → ℝ}
    {X : Ω → Fin n → 𝒳} {Y : Ω → Fin n → 𝒴} {Xtilde : Ω → Fin N → 𝒳} (f : 𝒳 → 𝒴) (γ : ℝ)
    {θ : Θ} (hXY : ∀ i : Fin n, HasLaw (fun ω ↦ (X ω i, Y ω i)) P_XY P)
    (hXtilde : ∀ j : Fin N, HasLaw (fun ω ↦ Xtilde ω j) (P_XY.map Prod.fst) P)
    (hInt : Integrable (fun z : 𝒳 × 𝒴 ↦ loss θ z.1 z.2) P_XY)
    (hIntf : Integrable (fun x : 𝒳 ↦ loss θ x (f x)) (P_XY.map Prod.fst)) :
    ∫ ω, ssLoss loss (X ω) (Y ω) (Xtilde ω) f γ θ ∂P - populationLoss loss P_XY θ =
      ((N : ℝ) / ((n : ℝ) + (N : ℝ))) *
        (γ * ∫ x : 𝒳, loss θ x (f x) ∂(P_XY.map Prod.fst) - populationLoss loss P_XY θ) := by
  have hden : (n : ℝ) + (N : ℝ) ≠ 0 := by exact_mod_cast hnN.ne'
  rw [integral_ssLoss f γ hXY hXtilde hInt hIntf]; field_simp [hden]; ring

private lemma isEqualSizeFold_constZero (n : ℕ) :
    IsEqualSizeFold (fun _ : Fin n ↦ (0 : Fin 1)) := fun k ↦ by fin_cases k; simp

/-- Expected value of `cpRectifier` for deterministic fold predictors `f : Fin K → 𝒳 → 𝒴`
under an equal-sized fold partition. -/
theorem integral_cpRectifier {n K : ℕ} (hn : 0 < n) {loss : Θ → 𝒳 → 𝒴 → ℝ} {X : Ω → Fin n → 𝒳}
    {Y : Ω → Fin n → 𝒴} {fold : Fin n → Fin K} (hfold : IsEqualSizeFold fold)
    (f : Fin K → 𝒳 → 𝒴) {θ : Θ} (hXY : ∀ i : Fin n, HasLaw (fun ω ↦ (X ω i, Y ω i)) P_XY P)
    (hInt : Integrable (fun z : 𝒳 × 𝒴 ↦ loss θ z.1 z.2) P_XY)
    (hIntf : ∀ k : Fin K, Integrable (fun x : 𝒳 ↦ loss θ x (f k x)) (P_XY.map Prod.fst)) :
    ∫ ω, cpRectifier loss (X ω) (Y ω) fold f θ ∂P =
      (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ x : 𝒳, loss θ x (f k x) ∂(P_XY.map Prod.fst) -
        populationLoss loss P_XY θ :=
  (integral_cpRectifier_gen hn hfold (fun _ ↦ f) hXY hInt fun k i _ ↦
    integral_pred_of_hasLaw ((hasLaw_map measurable_fst.aemeasurable).comp (hXY i)) (hIntf k)).2

/-- Unbiasedness of `cppiLoss` for deterministic fold predictors `f : Fin K → 𝒳 → 𝒴` under an
equal-sized fold partition. -/
theorem integral_cppiLoss {n N K : ℕ} (hn : 0 < n) (hN : 0 < N) {loss : Θ → 𝒳 → 𝒴 → ℝ}
    {X : Ω → Fin n → 𝒳} {Y : Ω → Fin n → 𝒴} {Xtilde : Ω → Fin N → 𝒳}
    {fold : Fin n → Fin K} (hfold : IsEqualSizeFold fold) (f : Fin K → 𝒳 → 𝒴) {θ : Θ}
    (hXY : ∀ i : Fin n, HasLaw (fun ω ↦ (X ω i, Y ω i)) P_XY P)
    (hXtilde : ∀ j : Fin N, HasLaw (fun ω ↦ Xtilde ω j) (P_XY.map Prod.fst) P)
    (hInt : Integrable (fun z : 𝒳 × 𝒴 ↦ loss θ z.1 z.2) P_XY)
    (hIntf : ∀ k : Fin K, Integrable (fun x : 𝒳 ↦ loss θ x (f k x)) (P_XY.map Prod.fst)) :
    ∫ ω, cppiLoss loss (X ω) (Y ω) (Xtilde ω) fold f θ ∂P = populationLoss loss P_XY θ :=
  (integral_cppiLoss_gen hn hN hfold (fun _ ↦ f) hXY hInt
    (fun k i _ ↦ integral_pred_of_hasLaw
      ((hasLaw_map measurable_fst.aemeasurable).comp (hXY i)) (hIntf k))
    (fun k j ↦ integral_pred_of_hasLaw (hXtilde j) (hIntf k))).2

/-- Unbiasedness of `tunedCppiLoss` for every `lam : ℝ` and deterministic fold predictors
`f : Fin K → 𝒳 → 𝒴` under an equal-sized fold partition. -/
theorem integral_tunedCppiLoss {n N K : ℕ} (hn : 0 < n) (hN : 0 < N) {loss : Θ → 𝒳 → 𝒴 → ℝ}
    {X : Ω → Fin n → 𝒳} {Y : Ω → Fin n → 𝒴} {Xtilde : Ω → Fin N → 𝒳}
    {fold : Fin n → Fin K} (hfold : IsEqualSizeFold fold) (f : Fin K → 𝒳 → 𝒴)
    (lam : ℝ) {θ : Θ} (hXY : ∀ i : Fin n, HasLaw (fun ω ↦ (X ω i, Y ω i)) P_XY P)
    (hXtilde : ∀ j : Fin N, HasLaw (fun ω ↦ Xtilde ω j) (P_XY.map Prod.fst) P)
    (hInt : Integrable (fun z : 𝒳 × 𝒴 ↦ loss θ z.1 z.2) P_XY)
    (hIntf : ∀ k : Fin K, Integrable (fun x : 𝒳 ↦ loss θ x (f k x)) (P_XY.map Prod.fst)) :
    ∫ ω, tunedCppiLoss loss (X ω) (Y ω) (Xtilde ω) fold f lam θ ∂P =
      populationLoss loss P_XY θ :=
  integral_tunedCppiLoss_gen hn hN hfold (fun _ ↦ f) lam hXY hInt
    (fun k i _ ↦ integral_pred_of_hasLaw
      ((hasLaw_map measurable_fst.aemeasurable).comp (hXY i)) (hIntf k))
    (fun k j ↦ integral_pred_of_hasLaw (hXtilde j) (hIntf k))

/-- Expected value of `ppRectifier` for a deterministic predictor `f`. -/
theorem integral_ppRectifier {n : ℕ} (hn : 0 < n) {loss : Θ → 𝒳 → 𝒴 → ℝ}
    {X : Ω → Fin n → 𝒳} {Y : Ω → Fin n → 𝒴} (f : 𝒳 → 𝒴) {θ : Θ}
    (hXY : ∀ i : Fin n, HasLaw (fun ω ↦ (X ω i, Y ω i)) P_XY P)
    (hInt : Integrable (fun z : 𝒳 × 𝒴 ↦ loss θ z.1 z.2) P_XY)
    (hIntf : Integrable (fun x : 𝒳 ↦ loss θ x (f x)) (P_XY.map Prod.fst)) :
    ∫ ω, ppRectifier loss (X ω) (Y ω) f θ ∂P =
      ∫ x : 𝒳, loss θ x (f x) ∂(P_XY.map Prod.fst) - populationLoss loss P_XY θ := by
  have hEq : ∀ ω, ppRectifier loss (X ω) (Y ω) f θ =
      cpRectifier loss (X ω) (Y ω) (fun _ ↦ (0 : Fin 1)) (fun _ ↦ f) θ := fun ω ↦ by simp
  simp_rw [hEq]
  simpa using integral_cpRectifier hn (isEqualSizeFold_constZero n) (fun _ ↦ f) hXY hInt
    (fun _ ↦ hIntf)

/-- Unbiasedness of `ppiLoss` for a deterministic predictor `f`. -/
theorem integral_ppiLoss {n N : ℕ} (hn : 0 < n) (hN : 0 < N) {loss : Θ → 𝒳 → 𝒴 → ℝ}
    {X : Ω → Fin n → 𝒳} {Y : Ω → Fin n → 𝒴} {Xtilde : Ω → Fin N → 𝒳} (f : 𝒳 → 𝒴) {θ : Θ}
    (hXY : ∀ i : Fin n, HasLaw (fun ω ↦ (X ω i, Y ω i)) P_XY P)
    (hXtilde : ∀ j : Fin N, HasLaw (fun ω ↦ Xtilde ω j) (P_XY.map Prod.fst) P)
    (hInt : Integrable (fun z : 𝒳 × 𝒴 ↦ loss θ z.1 z.2) P_XY)
    (hIntf : Integrable (fun x : 𝒳 ↦ loss θ x (f x)) (P_XY.map Prod.fst)) :
    ∫ ω, ppiLoss loss (X ω) (Y ω) (Xtilde ω) f θ ∂P = populationLoss loss P_XY θ := by
  have hEq : ∀ ω, ppiLoss loss (X ω) (Y ω) (Xtilde ω) f θ =
      cppiLoss loss (X ω) (Y ω) (Xtilde ω) (fun _ ↦ (0 : Fin 1)) (fun _ ↦ f) θ :=
    fun ω ↦ by simp
  simp_rw [hEq]
  exact integral_cppiLoss hn hN (isEqualSizeFold_constZero n) (fun _ ↦ f) hXY hXtilde hInt
    (fun _ ↦ hIntf)

/-- Unbiasedness of `tunedPpiLoss` for every `lam : ℝ` and deterministic predictor `f`. -/
theorem integral_tunedPpiLoss {n N : ℕ} (hn : 0 < n) (hN : 0 < N) {loss : Θ → 𝒳 → 𝒴 → ℝ}
    {X : Ω → Fin n → 𝒳} {Y : Ω → Fin n → 𝒴} {Xtilde : Ω → Fin N → 𝒳}
    (f : 𝒳 → 𝒴) (lam : ℝ) {θ : Θ} (hXY : ∀ i : Fin n, HasLaw (fun ω ↦ (X ω i, Y ω i)) P_XY P)
    (hXtilde : ∀ j : Fin N, HasLaw (fun ω ↦ Xtilde ω j) (P_XY.map Prod.fst) P)
    (hInt : Integrable (fun z : 𝒳 × 𝒴 ↦ loss θ z.1 z.2) P_XY)
    (hIntf : Integrable (fun x : 𝒳 ↦ loss θ x (f x)) (P_XY.map Prod.fst)) :
    ∫ ω, tunedPpiLoss loss (X ω) (Y ω) (Xtilde ω) f lam θ ∂P =
      populationLoss loss P_XY θ := by
  simp_rw [← tunedCppiLoss_const_predictor loss (X _) (Y _) (Xtilde _)
    (fun _ ↦ (0 : Fin 1)) f Nat.one_pos lam θ]
  exact integral_tunedCppiLoss hn hN (isEqualSizeFold_constZero n) (fun _ ↦ f) lam hXY hXtilde
    hInt (fun _ ↦ hIntf)

/-- Expected value of `cpRectifier` for random fold-trained models `model : Fin K → Ω → ℳ`
independent of held-out labeled covariates `X i` (`fold i = k`). -/
theorem integral_cpRectifier_of_indepFun [IsProbabilityMeasure P] [MeasurableSpace ℳ]
    {n K : ℕ} (hn : 0 < n) {loss : Θ → 𝒳 → 𝒴 → ℝ} {X : Ω → Fin n → 𝒳} {Y : Ω → Fin n → 𝒴}
    {fold : Fin n → Fin K} (hfold : IsEqualSizeFold fold) {model : Fin K → Ω → ℳ}
    (pred : ℳ → 𝒳 → 𝒴) {θ : Θ} (hXY : ∀ i : Fin n, HasLaw (fun ω ↦ (X ω i, Y ω i)) P_XY P)
    (hm : ∀ k : Fin K, AEMeasurable (model k) P)
    (hIndepX : ∀ k : Fin K, ∀ i : Fin n, fold i = k → IndepFun (model k) (fun ω ↦ X ω i) P)
    (hInt : Integrable (fun z : 𝒳 × 𝒴 ↦ loss θ z.1 z.2) P_XY)
    (hIntPred : ∀ k : Fin K, Integrable (fun p : ℳ × 𝒳 ↦ loss θ p.2 (pred p.1 p.2))
      ((P.map (model k)).prod (P_XY.map Prod.fst))) :
    ∫ ω, cpRectifier loss (X ω) (Y ω) fold (fun k x ↦ pred (model k ω) x) θ ∂P =
      (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ p : ℳ × 𝒳, loss θ p.2 (pred p.1 p.2)
          ∂((P.map (model k)).prod (P_XY.map Prod.fst)) - populationLoss loss P_XY θ :=
  (integral_cpRectifier_gen hn hfold (fun ω k x ↦ pred (model k ω) x) hXY hInt fun k i hik ↦
    integral_pred_of_indepFun (hm k) ((hasLaw_map measurable_fst.aemeasurable).comp (hXY i))
      (hIndepX k i hik) (hIntPred k)).2

/-- Unbiasedness of `cppiLoss` for random fold-trained predictors `model : Fin K → Ω → ℳ`
independent of held-out `X i` (`fold i = k`) and unlabeled `Xtilde j`. -/
theorem integral_cppiLoss_of_indepFun [IsProbabilityMeasure P] [MeasurableSpace ℳ]
    {n N K : ℕ} (hn : 0 < n) (hN : 0 < N) {loss : Θ → 𝒳 → 𝒴 → ℝ} {X : Ω → Fin n → 𝒳}
    {Y : Ω → Fin n → 𝒴} {Xtilde : Ω → Fin N → 𝒳} {fold : Fin n → Fin K}
    (hfold : IsEqualSizeFold fold) {model : Fin K → Ω → ℳ} (pred : ℳ → 𝒳 → 𝒴) {θ : Θ}
    (hXY : ∀ i : Fin n, HasLaw (fun ω ↦ (X ω i, Y ω i)) P_XY P)
    (hXtilde : ∀ j : Fin N, HasLaw (fun ω ↦ Xtilde ω j) (P_XY.map Prod.fst) P)
    (hm : ∀ k : Fin K, AEMeasurable (model k) P)
    (hIndepX : ∀ k : Fin K, ∀ i : Fin n, fold i = k → IndepFun (model k) (fun ω ↦ X ω i) P)
    (hIndepXtilde : ∀ k : Fin K, ∀ j : Fin N, IndepFun (model k) (fun ω ↦ Xtilde ω j) P)
    (hInt : Integrable (fun z : 𝒳 × 𝒴 ↦ loss θ z.1 z.2) P_XY)
    (hIntPred : ∀ k : Fin K, Integrable (fun p : ℳ × 𝒳 ↦ loss θ p.2 (pred p.1 p.2))
      ((P.map (model k)).prod (P_XY.map Prod.fst))) :
    ∫ ω, cppiLoss loss (X ω) (Y ω) (Xtilde ω) fold (fun k x ↦ pred (model k ω) x) θ ∂P =
      populationLoss loss P_XY θ :=
  (integral_cppiLoss_gen hn hN hfold (fun ω k x ↦ pred (model k ω) x) hXY hInt
    (fun k i hik ↦ integral_pred_of_indepFun (hm k)
      ((hasLaw_map measurable_fst.aemeasurable).comp (hXY i)) (hIndepX k i hik) (hIntPred k))
    (fun k j ↦ integral_pred_of_indepFun (hm k) (hXtilde j) (hIndepXtilde k j) (hIntPred k))).2

/-- Unbiasedness of `tunedCppiLoss` for every `lam : ℝ` and random fold-trained predictors
`model : Fin K → Ω → ℳ` independent of held-out `X i` (`fold i = k`) and unlabeled `Xtilde j`. -/
theorem integral_tunedCppiLoss_of_indepFun [IsProbabilityMeasure P] [MeasurableSpace ℳ]
    {n N K : ℕ} (hn : 0 < n) (hN : 0 < N) {loss : Θ → 𝒳 → 𝒴 → ℝ} {X : Ω → Fin n → 𝒳}
    {Y : Ω → Fin n → 𝒴} {Xtilde : Ω → Fin N → 𝒳} {fold : Fin n → Fin K}
    (hfold : IsEqualSizeFold fold) {model : Fin K → Ω → ℳ} (pred : ℳ → 𝒳 → 𝒴) (lam : ℝ)
    {θ : Θ} (hXY : ∀ i : Fin n, HasLaw (fun ω ↦ (X ω i, Y ω i)) P_XY P)
    (hXtilde : ∀ j : Fin N, HasLaw (fun ω ↦ Xtilde ω j) (P_XY.map Prod.fst) P)
    (hm : ∀ k : Fin K, AEMeasurable (model k) P)
    (hIndepX : ∀ k : Fin K, ∀ i : Fin n, fold i = k → IndepFun (model k) (fun ω ↦ X ω i) P)
    (hIndepXtilde : ∀ k : Fin K, ∀ j : Fin N, IndepFun (model k) (fun ω ↦ Xtilde ω j) P)
    (hInt : Integrable (fun z : 𝒳 × 𝒴 ↦ loss θ z.1 z.2) P_XY)
    (hIntPred : ∀ k : Fin K, Integrable (fun p : ℳ × 𝒳 ↦ loss θ p.2 (pred p.1 p.2))
      ((P.map (model k)).prod (P_XY.map Prod.fst))) :
    ∫ ω, tunedCppiLoss loss (X ω) (Y ω) (Xtilde ω) fold
        (fun k x ↦ pred (model k ω) x) lam θ ∂P = populationLoss loss P_XY θ :=
  integral_tunedCppiLoss_gen hn hN hfold (fun ω k x ↦ pred (model k ω) x) lam hXY hInt
    (fun k i hik ↦ integral_pred_of_indepFun (hm k)
      ((hasLaw_map measurable_fst.aemeasurable).comp (hXY i)) (hIndepX k i hik) (hIntPred k))
    (fun k j ↦ integral_pred_of_indepFun (hm k) (hXtilde j) (hIndepXtilde k j) (hIntPred k))

/-- Unbiasedness of `ppiLoss` for a random predictor `model : Ω → ℳ` independent of `X i`
and `Xtilde j`. -/
theorem integral_ppiLoss_of_indepFun [IsProbabilityMeasure P] [MeasurableSpace ℳ]
    {n N : ℕ} (hn : 0 < n) (hN : 0 < N) {loss : Θ → 𝒳 → 𝒴 → ℝ} {X : Ω → Fin n → 𝒳}
    {Y : Ω → Fin n → 𝒴} {Xtilde : Ω → Fin N → 𝒳} {model : Ω → ℳ} (pred : ℳ → 𝒳 → 𝒴) {θ : Θ}
    (hXY : ∀ i : Fin n, HasLaw (fun ω ↦ (X ω i, Y ω i)) P_XY P)
    (hXtilde : ∀ j : Fin N, HasLaw (fun ω ↦ Xtilde ω j) (P_XY.map Prod.fst) P)
    (hm : AEMeasurable model P) (hIndepX : ∀ i : Fin n, IndepFun model (fun ω ↦ X ω i) P)
    (hIndepXtilde : ∀ j : Fin N, IndepFun model (fun ω ↦ Xtilde ω j) P)
    (hInt : Integrable (fun z : 𝒳 × 𝒴 ↦ loss θ z.1 z.2) P_XY)
    (hIntPred : Integrable (fun p : ℳ × 𝒳 ↦ loss θ p.2 (pred p.1 p.2))
      ((P.map model).prod (P_XY.map Prod.fst))) :
    ∫ ω, ppiLoss loss (X ω) (Y ω) (Xtilde ω) (fun x ↦ pred (model ω) x) θ ∂P =
      populationLoss loss P_XY θ := by
  have hEq : ∀ ω, ppiLoss loss (X ω) (Y ω) (Xtilde ω) (fun x ↦ pred (model ω) x) θ =
      cppiLoss loss (X ω) (Y ω) (Xtilde ω) (fun _ ↦ (0 : Fin 1))
        (fun _ x ↦ pred (model ω) x) θ := fun ω ↦ by simp
  simp_rw [hEq]
  exact integral_cppiLoss_of_indepFun hn hN (isEqualSizeFold_constZero n) pred hXY hXtilde
    (fun _ ↦ hm) (fun _ i _ ↦ hIndepX i) (fun _ j ↦ hIndepXtilde j) hInt (fun _ ↦ hIntPred)

/-- Unbiasedness of `tunedPpiLoss` for every `lam : ℝ` and a random predictor `model : Ω → ℳ`
independent of `X i` and `Xtilde j`. -/
theorem integral_tunedPpiLoss_of_indepFun [IsProbabilityMeasure P] [MeasurableSpace ℳ]
    {n N : ℕ} (hn : 0 < n) (hN : 0 < N) {loss : Θ → 𝒳 → 𝒴 → ℝ} {X : Ω → Fin n → 𝒳}
    {Y : Ω → Fin n → 𝒴} {Xtilde : Ω → Fin N → 𝒳} {model : Ω → ℳ} (pred : ℳ → 𝒳 → 𝒴)
    (lam : ℝ) {θ : Θ} (hXY : ∀ i : Fin n, HasLaw (fun ω ↦ (X ω i, Y ω i)) P_XY P)
    (hXtilde : ∀ j : Fin N, HasLaw (fun ω ↦ Xtilde ω j) (P_XY.map Prod.fst) P)
    (hm : AEMeasurable model P) (hIndepX : ∀ i : Fin n, IndepFun model (fun ω ↦ X ω i) P)
    (hIndepXtilde : ∀ j : Fin N, IndepFun model (fun ω ↦ Xtilde ω j) P)
    (hInt : Integrable (fun z : 𝒳 × 𝒴 ↦ loss θ z.1 z.2) P_XY)
    (hIntPred : Integrable (fun p : ℳ × 𝒳 ↦ loss θ p.2 (pred p.1 p.2))
      ((P.map model).prod (P_XY.map Prod.fst))) :
    ∫ ω, tunedPpiLoss loss (X ω) (Y ω) (Xtilde ω) (fun x ↦ pred (model ω) x) lam θ ∂P =
      populationLoss loss P_XY θ := by
  have hEq : ∀ ω, tunedPpiLoss loss (X ω) (Y ω) (Xtilde ω) (fun x ↦ pred (model ω) x) lam θ =
      tunedCppiLoss loss (X ω) (Y ω) (Xtilde ω) (fun _ ↦ (0 : Fin 1))
        (fun _ x ↦ pred (model ω) x) lam θ := fun ω ↦ by simp
  simp_rw [hEq]
  exact integral_tunedCppiLoss_of_indepFun hn hN (isEqualSizeFold_constZero n) pred lam hXY
    hXtilde (fun _ ↦ hm) (fun _ i _ ↦ hIndepX i) (fun _ j ↦ hIndepXtilde j) hInt (fun _ ↦ hIntPred)

end Expectation

/-! ### Convexity, Non-GLM Counterexample, and Simultaneous Non-Vacuity Witness -/

section Convexity

variable {Θ 𝒳 𝒴 : Type*} [AddCommMonoid Θ] [Module ℝ Θ]

private lemma convexOn_univ_finset_sum {ι : Type*} (s : Finset ι) {g : ι → Θ → ℝ}
    (hg : ∀ i ∈ s, ConvexOn ℝ Set.univ (g i)) : ConvexOn ℝ Set.univ (fun θ ↦ ∑ i ∈ s, g i θ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | @insert a s ha ih =>
    have hsum : (fun θ ↦ ∑ i ∈ insert a s, g i θ) = g a + fun θ ↦ ∑ i ∈ s, g i θ := by
      ext θ; simp [Finset.sum_insert ha]
    rw [hsum]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma strictConvexOn_univ_finset_sum_of_nonempty {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {g : ι → Θ → ℝ} (hg : ∀ i ∈ s, StrictConvexOn ℝ Set.univ (g i)) :
    StrictConvexOn ℝ Set.univ (fun θ ↦ ∑ i ∈ s, g i θ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · simpa [Finset.sum_singleton] using hg a (Finset.mem_insert_self a ∅)
    · have hsum : (fun θ ↦ ∑ i ∈ insert a s, g i θ) = g a + fun θ ↦ ∑ i ∈ s, g i θ := by
        ext θ; simp [Finset.sum_insert ha]
      rw [hsum]
      exact (hg a (Finset.mem_insert_self a s)).add
        (ih hsne fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma strictConvexOn_smul {c : ℝ} (hc : 0 < c) {g : Θ → ℝ}
    (hg : StrictConvexOn ℝ Set.univ g) : StrictConvexOn ℝ Set.univ (fun θ ↦ c * g θ) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hlt := hg.2 (Set.mem_univ x) (Set.mem_univ y) hxy ha hb hab
  simpa [smul_eq_mul, mul_add, mul_left_comm] using mul_lt_mul_of_pos_left hlt hc

/-- Convexity of `ermLoss` whenever the per-sample loss is convex in `θ`. -/
theorem ermLoss_convexOn {n : ℕ} {loss : Θ → 𝒳 → 𝒴 → ℝ}
    (hconv : ∀ x y, ConvexOn ℝ Set.univ (fun θ ↦ loss θ x y))
    (X : Fin n → 𝒳) (Y : Fin n → 𝒴) : ConvexOn ℝ Set.univ (ermLoss loss X Y) := by
  rw [ermLoss_def]
  exact (convexOn_univ_finset_sum Finset.univ fun i _ ↦ hconv (X i) (Y i)).smul
    (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- Convexity of `ssLoss` whenever `0 ≤ γ` and the per-sample loss is convex in `θ`. -/
theorem ssLoss_convexOn {n N : ℕ} {loss : Θ → 𝒳 → 𝒴 → ℝ}
    (hconv : ∀ x y, ConvexOn ℝ Set.univ (fun θ ↦ loss θ x y)) (X : Fin n → 𝒳) (Y : Fin n → 𝒴)
    (Xtilde : Fin N → 𝒳) (f : 𝒳 → 𝒴) {γ : ℝ} (hγ : 0 ≤ γ) :
    ConvexOn ℝ Set.univ (ssLoss loss X Y Xtilde f γ) := by
  rw [ssLoss_def]
  exact ((ermLoss_convexOn hconv X Y).smul (by positivity)).add
    ((convexOn_univ_finset_sum Finset.univ fun j _ ↦ hconv (Xtilde j) (f (Xtilde j))).smul
      (div_nonneg hγ (by positivity)))

private lemma tunedCppiLoss_glm_decomp {n N K : ℕ} {loss : Θ → 𝒳 → 𝒴 → ℝ}
    (base : 𝒳 → Θ → ℝ) (lin : 𝒳 → 𝒴 → Θ →ₗ[ℝ] ℝ) (c : 𝒳 → 𝒴 → ℝ)
    (hloss : ∀ θ x y, loss θ x y = base x θ + lin x y θ + c x y) (X : Fin n → 𝒳)
    (Y : Fin n → 𝒴) (Xtilde : Fin N → 𝒳) (fold : Fin n → Fin K) (f : Fin K → 𝒳 → 𝒴)
    (lam : ℝ) : ∃ (L : Θ →ₗ[ℝ] ℝ) (c0 : ℝ), tunedCppiLoss loss X Y Xtilde fold f lam = fun θ ↦
      ((1 - lam) * (n : ℝ)⁻¹) * (∑ i : Fin n, base (X i) θ) +
        (lam * ((K : ℝ) * (N : ℝ))⁻¹) * (∑ _k : Fin K, ∑ j : Fin N, base (Xtilde j) θ) +
        (L θ + c0) := by
  let L : Θ →ₗ[ℝ] ℝ := (n : ℝ)⁻¹ • ∑ i : Fin n, lin (X i) (Y i) +
    lam • (((K : ℝ) * (N : ℝ))⁻¹ • ∑ k : Fin K, ∑ j : Fin N, lin (Xtilde j) (f k (Xtilde j)) -
      (n : ℝ)⁻¹ • ∑ k : Fin K, ∑ i ∈ Finset.univ.filter (fun i ↦ fold i = k),
        lin (X i) (f k (X i)))
  let c0 : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, c (X i) (Y i) +
    lam * (((K : ℝ) * (N : ℝ))⁻¹ * ∑ k : Fin K, ∑ j : Fin N, c (Xtilde j) (f k (Xtilde j)) -
      (n : ℝ)⁻¹ * ∑ k : Fin K, ∑ i ∈ Finset.univ.filter (fun i ↦ fold i = k),
        c (X i) (f k (X i)))
  refine ⟨L, c0, ?_⟩; ext θ
  have hBaseFold : ∑ k : Fin K, ∑ i ∈ Finset.univ.filter (fun i ↦ fold i = k), base (X i) θ =
      ∑ i : Fin n, base (X i) θ := sum_filter_fold_eq_sum fold (fun i ↦ base (X i) θ)
  simp only [tunedCppiLoss_apply, hloss, Finset.sum_add_distrib, hBaseFold, L, c0,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    smul_eq_mul]; ring

/-- Global convexity of `tunedCppiLoss` for generalized linear model (GLM) losses
`loss θ x y = base x θ + lin x y θ + c x y` when `lam ∈ [0, 1]`. -/
theorem tunedCppiLoss_convexOn_of_glm {n N K : ℕ} {loss : Θ → 𝒳 → 𝒴 → ℝ}
    {base : 𝒳 → Θ → ℝ} (hbase : ∀ x, ConvexOn ℝ Set.univ (base x))
    (lin : 𝒳 → 𝒴 → Θ →ₗ[ℝ] ℝ) (c : 𝒳 → 𝒴 → ℝ)
    (hloss : ∀ θ x y, loss θ x y = base x θ + lin x y θ + c x y)
    (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (Xtilde : Fin N → 𝒳)
    (fold : Fin n → Fin K) (f : Fin K → 𝒳 → 𝒴) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    ConvexOn ℝ Set.univ (tunedCppiLoss loss X Y Xtilde fold f lam) := by
  obtain ⟨L, c0, hEq⟩ := tunedCppiLoss_glm_decomp base lin c hloss X Y Xtilde fold f lam
  rw [hEq]
  have hB1 := (convexOn_univ_finset_sum Finset.univ fun i _ ↦ hbase (X i)).smul
    (mul_nonneg (sub_nonneg.mpr hlam.2) (inv_nonneg.mpr (Nat.cast_nonneg n)))
  have hB2 := (convexOn_univ_finset_sum (Finset.univ : Finset (Fin K)) fun _ _ ↦
    convexOn_univ_finset_sum Finset.univ fun j _ ↦ hbase (Xtilde j)).smul
    (mul_nonneg hlam.1 (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg K) (Nat.cast_nonneg N))))
  exact (hB1.add hB2).add ((L.convexOn convex_univ).add_const c0)

/-- Global convexity of `tunedPpiLoss` for generalized linear model (GLM) losses
`loss θ x y = base x θ + lin x y θ + c x y` when `lam ∈ [0, 1]`. -/
theorem tunedPpiLoss_convexOn_of_glm {n N : ℕ} {loss : Θ → 𝒳 → 𝒴 → ℝ}
    {base : 𝒳 → Θ → ℝ} (hbase : ∀ x, ConvexOn ℝ Set.univ (base x))
    (lin : 𝒳 → 𝒴 → Θ →ₗ[ℝ] ℝ) (c : 𝒳 → 𝒴 → ℝ)
    (hloss : ∀ θ x y, loss θ x y = base x θ + lin x y θ + c x y)
    (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (Xtilde : Fin N → 𝒳) (f : 𝒳 → 𝒴)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    ConvexOn ℝ Set.univ (tunedPpiLoss loss X Y Xtilde f lam) := by
  have hEq : tunedPpiLoss loss X Y Xtilde f lam =
      tunedCppiLoss loss X Y Xtilde (fun _ ↦ (0 : Fin 1)) (fun _ ↦ f) lam := by
    ext θ; exact (tunedCppiLoss_const_predictor loss X Y Xtilde _ f Nat.one_pos lam θ).symm
  rw [hEq]; exact tunedCppiLoss_convexOn_of_glm hbase lin c hloss X Y Xtilde _ (fun _ ↦ f) hlam

/-- Global strict convexity of `tunedCppiLoss` for GLM losses with strictly convex base
`base`, `0 < n`, `0 < N`, `0 < K`, and `lam ∈ (0, 1)`. -/
theorem tunedCppiLoss_strictConvexOn_of_glm {n N K : ℕ} (hn : 0 < n) (hN : 0 < N) (hK : 0 < K)
    {loss : Θ → 𝒳 → 𝒴 → ℝ} {base : 𝒳 → Θ → ℝ}
    (hbase : ∀ x, StrictConvexOn ℝ Set.univ (base x)) (lin : 𝒳 → 𝒴 → Θ →ₗ[ℝ] ℝ)
    (c : 𝒳 → 𝒴 → ℝ) (hloss : ∀ θ x y, loss θ x y = base x θ + lin x y θ + c x y)
    (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (Xtilde : Fin N → 𝒳) (fold : Fin n → Fin K)
    (f : Fin K → 𝒳 → 𝒴) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    StrictConvexOn ℝ Set.univ (tunedCppiLoss loss X Y Xtilde fold f lam) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  obtain ⟨L, c0, hEq⟩ := tunedCppiLoss_glm_decomp base lin c hloss X Y Xtilde fold f lam
  rw [hEq]
  have hB1 := strictConvexOn_smul (mul_pos (sub_pos.mpr hlam.2) (inv_pos.mpr (Nat.cast_pos.mpr hn)))
    (strictConvexOn_univ_finset_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hbase (X i))
  have hB2 := strictConvexOn_smul
    (mul_pos hlam.1 (inv_pos.mpr (mul_pos (Nat.cast_pos.mpr hK) (Nat.cast_pos.mpr hN))))
    (strictConvexOn_univ_finset_sum_of_nonempty (Finset.univ_nonempty :
      (Finset.univ : Finset (Fin K)).Nonempty) fun _ _ ↦
      strictConvexOn_univ_finset_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hbase (Xtilde j))
  exact (hB1.add hB2).add_convexOn ((L.convexOn convex_univ).add_const c0)

/-- Concrete 1D counterexample showing that pointwise convexity of `loss θ x y = y ^ 2 * θ ^ 2`
does not guarantee convexity of `tunedCppiLoss` at `lam = 1`, explaining why predictor-independent
curvature (such as GLM structure) is required. -/
theorem not_convexOn_tunedCppiLoss_of_general_convex_witness :
    ∃ (n N K : ℕ) (loss : ℝ → ℝ → ℝ → ℝ) (X : Fin n → ℝ) (Y : Fin n → ℝ)
      (Xtilde : Fin N → ℝ) (fold : Fin n → Fin K) (f : Fin K → ℝ → ℝ),
      0 < n ∧ 0 < N ∧ 1 < K ∧ IsEqualSizeFold fold ∧
        (∀ x y, ConvexOn ℝ Set.univ (fun θ ↦ loss θ x y)) ∧
        (∀ θ x y, loss θ x y = y ^ 2 * θ ^ 2) ∧
        ¬ ConvexOn ℝ Set.univ (tunedCppiLoss loss X Y Xtilde fold f 1) := by
  let loss : ℝ → ℝ → ℝ → ℝ := fun θ _ y ↦ y ^ 2 * θ ^ 2
  let X : Fin 2 → ℝ := fun _ ↦ 1
  let Y : Fin 2 → ℝ := fun _ ↦ 0
  let Xtilde : Fin 1 → ℝ := fun _ ↦ 0
  let fold : Fin 2 → Fin 2 := finProdFold 2 1
  let f : Fin 2 → ℝ → ℝ := fun _ x ↦ x
  refine ⟨2, 1, 2, loss, X, Y, Xtilde, fold, f, by decide, by decide, by decide,
    isEqualSizeFold_finProdFold 2 1,
    fun _ y ↦ (Even.convexOn_pow (by decide : Even 2)).smul (sq_nonneg y),
    fun _ _ _ ↦ rfl, fun hconv ↦ ?_⟩
  have hval : ∀ θ : ℝ, tunedCppiLoss loss X Y Xtilde fold f 1 θ = -(θ ^ 2) := fun θ ↦ by
    have hfoldSum : ∑ k : Fin 2, ∑ i ∈ Finset.univ.filter (fun i ↦ fold i = k),
          loss θ (X i) (f k (X i)) = 2 * θ ^ 2 := by
      calc ∑ k : Fin 2, ∑ i ∈ Finset.univ.filter (fun i ↦ fold i = k),
              loss θ (X i) (f k (X i))
          = ∑ k : Fin 2, ∑ i ∈ Finset.univ.filter (fun i ↦ fold i = k), θ ^ 2 := by
            simp [loss, X, f]
        _ = ∑ _i : Fin 2, θ ^ 2 := sum_filter_fold_eq_sum fold (fun _ ↦ θ ^ 2)
        _ = 2 * θ ^ 2 := by simp [two_mul]
    simp only [tunedCppiLoss_apply, hfoldSum]; simp [loss, X, Y, Xtilde, f]
  have hineq := hconv.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul, hval] at hineq; norm_num at hineq

private lemma strictConvexOn_sq_univ : StrictConvexOn ℝ Set.univ (fun θ : ℝ ↦ θ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hpos : 0 < a * b * (x - y) ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
  have hid : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    calc a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
        = (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 := by rw [hab, one_mul]
      _ = a * b * (x - y) ^ 2 := by ring
  dsimp only; simp only [smul_eq_mul]; linarith

private lemma indepFun_boolProd_fst_snd {μ₀ : Measure Bool} [IsProbabilityMeasure μ₀]
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {g : Bool → α} {h : Bool → β} :
    IndepFun (fun ω : Bool × Bool × Bool ↦ g ω.2.1)
      (fun ω : Bool × Bool × Bool ↦ h ω.2.2) (μ₀.prod (μ₀.prod μ₀)) := by
  have hBase : IndepFun (fun p : Bool × Bool ↦ g p.1) (fun p : Bool × Bool ↦ h p.2)
      (μ₀.prod μ₀) := indepFun_prod (measurable_of_finite g) (measurable_of_finite h)
  have hSnd : (μ₀.prod (μ₀.prod μ₀)).map Prod.snd = μ₀.prod μ₀ := measurePreserving_snd.map_eq
  rw [← hSnd, indepFun_map_iff_comp measurable_snd.aemeasurable
    (measurable_of_finite _).aemeasurable (measurable_of_finite _).aemeasurable] at hBase
  exact hBase

/-- Positive non-vacuity witness simultaneously exhibiting `K = 2`, `lam ∈ (0, 1)`, equal-sized
folds, genuine cross-fitted random predictors `model : Fin 2 → Ω → Bool` independent of held-out
labeled and unlabeled covariates, pointwise strict convexity, and exact unbiasedness. -/
theorem exists_tunedCppiLoss_unbiased_convex_witness :
    ∃ (n N : ℕ) (loss : ℝ → ℝ → ℝ → ℝ) (P_XY : Measure (ℝ × ℝ))
      (X : (Bool × Bool × Bool) → Fin n → ℝ) (Y : (Bool × Bool × Bool) → Fin n → ℝ)
      (Xtilde : (Bool × Bool × Bool) → Fin N → ℝ) (fold : Fin n → Fin 2)
      (model : Fin 2 → (Bool × Bool × Bool) → Bool) (pred : Bool → ℝ → ℝ)
      (P : Measure (Bool × Bool × Bool)) (lam : ℝ),
      IsProbabilityMeasure P ∧ 0 < n ∧ 0 < N ∧ IsEqualSizeFold fold ∧
      lam ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ i : Fin n, HasLaw (fun ω ↦ (X ω i, Y ω i)) P_XY P) ∧
      (∀ j : Fin N, HasLaw (fun ω ↦ Xtilde ω j) (P_XY.map Prod.fst) P) ∧
      (∀ k : Fin 2, ∀ i : Fin n, fold i = k → IndepFun (model k) (fun ω ↦ X ω i) P) ∧
      (∀ k : Fin 2, ∀ j : Fin N, IndepFun (model k) (fun ω ↦ Xtilde ω j) P) ∧
      (∀ ω, StrictConvexOn ℝ Set.univ
        (tunedCppiLoss loss (X ω) (Y ω) (Xtilde ω) fold (fun k x ↦ pred (model k ω) x) lam)) ∧
      (∀ θ : ℝ, ∫ ω, tunedCppiLoss loss (X ω) (Y ω) (Xtilde ω) fold
        (fun k x ↦ pred (model k ω) x) lam θ ∂P = populationLoss loss P_XY θ) := by
  let μ₀ : Measure Bool := (2 : ENNReal)⁻¹ • Measure.count
  have hProb₀ : IsProbabilityMeasure μ₀ :=
    ⟨by simp [μ₀, Measure.count_apply_finite, ENNReal.inv_mul_cancel]⟩
  let P : Measure (Bool × Bool × Bool) := μ₀.prod (μ₀.prod μ₀)
  let xVal : Bool → ℝ := fun b ↦ if b then 1 else -1
  let X : (Bool × Bool × Bool) → Fin 2 → ℝ := fun ω i ↦ if i = 0 then xVal ω.1 else xVal ω.2.1
  let Y : (Bool × Bool × Bool) → Fin 2 → ℝ := fun ω i ↦ 2 * X ω i
  let Xtilde : (Bool × Bool × Bool) → Fin 1 → ℝ := fun ω _ ↦ xVal ω.2.2
  let fold : Fin 2 → Fin 2 := finProdFold 2 1
  let model : Fin 2 → (Bool × Bool × Bool) → Bool := fun k ω ↦ if k = 0 then ω.2.1 else ω.1
  let pred : Bool → ℝ → ℝ := fun m x ↦ xVal m + x
  let loss : ℝ → ℝ → ℝ → ℝ := fun θ _ y ↦ (y - θ) ^ 2
  let P_XY : Measure (ℝ × ℝ) := μ₀.map (fun b ↦ (xVal b, 2 * xVal b))
  have hmXY : Measurable (fun b : Bool ↦ (xVal b, 2 * xVal b)) := measurable_of_finite _
  have hmX : Measurable xVal := measurable_of_finite _
  have h2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  have hXY : ∀ i : Fin 2, HasLaw (fun ω ↦ (X ω i, Y ω i)) P_XY P := fun i ↦ by
    rcases h2 i with rfl | rfl
    · exact (hasLaw_map hmXY.aemeasurable).fun_comp
        ⟨measurable_fst.aemeasurable, measurePreserving_fst.map_eq⟩
    · exact (hasLaw_map hmXY.aemeasurable).fun_comp
        ⟨(measurable_fst.comp measurable_snd).aemeasurable, by
          rw [← Function.comp_def, ← Measure.map_map measurable_fst measurable_snd,
            measurePreserving_snd.map_eq, measurePreserving_fst.map_eq]⟩
  have hPX_eq : P_XY.map Prod.fst = μ₀.map xVal := by
    dsimp [P_XY]; rw [Measure.map_map measurable_fst hmXY]; rfl
  have hXtilde : ∀ j : Fin 1, HasLaw (fun ω ↦ Xtilde ω j) (P_XY.map Prod.fst) P := fun _ ↦ by
    rw [hPX_eq]
    exact (hasLaw_map hmX.aemeasurable).fun_comp
      ⟨(measurable_snd.comp measurable_snd).aemeasurable, by
        rw [← Function.comp_def, ← Measure.map_map measurable_snd measurable_snd,
          measurePreserving_snd.map_eq, measurePreserving_snd.map_eq]⟩
  have hIndepX : ∀ k : Fin 2, ∀ i : Fin 2, fold i = k →
      IndepFun (model k) (fun ω ↦ X ω i) P := fun k i hik ↦ by
    rcases h2 k with rfl | rfl <;> rcases h2 i with rfl | rfl
    · exact (indepFun_prod hmX (measurable_fst : Measurable (fun p : Bool × Bool ↦ p.1))).symm
    · exfalso; revert hik; decide
    · exfalso; revert hik; decide
    · exact indepFun_prod (measurable_id : Measurable (id : Bool → Bool)) (hmX.comp measurable_fst)
  have hIndepXtilde : ∀ k : Fin 2, ∀ j : Fin 1, IndepFun (model k) (fun ω ↦ Xtilde ω j) P := by
    intro k _; rcases h2 k with rfl | rfl
    · exact indepFun_boolProd_fst_snd (g := id) (h := xVal)
    · exact indepFun_prod (measurable_id : Measurable (id : Bool → Bool)) (hmX.comp measurable_snd)
  refine ⟨2, 1, loss, P_XY, X, Y, Xtilde, fold, model, pred, P, (1 / 2 : ℝ),
    inferInstance, by decide, by decide, isEqualSizeFold_finProdFold 2 1,
    ⟨by norm_num, by norm_num⟩, hXY, hXtilde, hIndepX, hIndepXtilde, ?_, ?_⟩
  · intro ω
    let lin : ℝ → ℝ → ℝ →ₗ[ℝ] ℝ := fun _ y ↦ (-2 * y) • LinearMap.id
    refine tunedCppiLoss_strictConvexOn_of_glm (by decide) (by decide) (by decide)
      (fun _ ↦ strictConvexOn_sq_univ) lin (fun _ y ↦ y ^ 2) (fun θ _ y ↦ ?_)
      (X ω) (Y ω) (Xtilde ω) fold (fun k x ↦ pred (model k ω) x) ⟨by norm_num, by norm_num⟩
    simp only [loss, lin, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]; ring
  · intro θ
    have hm : ∀ k : Fin 2, AEMeasurable (model k) P := fun k ↦ (measurable_of_finite _).aemeasurable
    have hInt : Integrable (fun z : ℝ × ℝ ↦ loss θ z.1 z.2) P_XY :=
      (integrable_map_measure (by fun_prop) hmXY.aemeasurable).mpr Integrable.of_finite
    have hIntPred : ∀ k : Fin 2, Integrable (fun p : Bool × ℝ ↦ loss θ p.2 (pred p.1 p.2))
        ((P.map (model k)).prod (P_XY.map Prod.fst)) := fun k ↦ by
      rw [hPX_eq, Measure.map_prod_map P μ₀ (measurable_of_finite _) hmX]
      have hMeas : Measurable (fun p : Bool × ℝ ↦ loss θ p.2 (pred p.1 p.2)) :=
        ((hmX.comp measurable_fst).add measurable_snd |>.sub measurable_const).pow_const 2
      exact (integrable_map_measure hMeas.aestronglyMeasurable
        ((measurable_of_finite _).prodMap hmX).aemeasurable).mpr Integrable.of_finite
    exact integral_tunedCppiLoss_of_indepFun (by decide) (by decide)
      (isEqualSizeFold_finProdFold 2 1) pred (1 / 2) hXY hXtilde hm hIndepX hIndepXtilde
      hInt hIntPred

end Convexity

end Papers.arxiv_2405_15415
