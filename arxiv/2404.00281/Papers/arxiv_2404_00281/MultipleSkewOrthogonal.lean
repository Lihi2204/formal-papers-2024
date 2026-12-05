/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2404_00281.SkewOrthogonalBrownian

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Multiple Skew-Orthogonal and Multiple Partial-Skew-Orthogonal Functions

Formalization of Section 4.2 of Zong-Jun Yao and Shi-Hao Li, *Non-intersecting path explanation
for block Pfaffians and applications into skew-orthogonal polynomials* (`arXiv:2404.00281v1`,
`stembridge_Mar29.tex`, lines 802–944):

1. **Confluent 2-source basis and partition function `Z_{n₁,n₂}`**:
   `confluentBasis`, `brownianConfluentPsi`, `brownianConfluentBasis`, `confluentSkewZ`,
   `confluentSkewBlockMatrix`, de Bruijn integral identities, positivity witnesses, and the
   printed line 824 block sign counterexample.
2. **Proposition 4.4 (lines 837–914)**: multiple skew-orthogonal functions `multiSkewR`,
   `multiSkewRStep1`, `multiSkewRStep2`, repaired skew-orthogonality identities, Brownian
   specializations, and counterexamples to the printed signs on lines 824 and 910–911.
3. **Proposition 4.5 (lines 919–942)**: multiple partial-skew-orthogonal functions
   `multiPartialSkewR1`, `multiPartialSkewR2`, repaired identities via transvection congruence,
   Brownian specializations, and counterexamples to lines 929–940.

## Main declarations

* Confluent basis & `Z_{n₁,n₂}`: `SkewOrthogonal.confluentBasis`,
  `SkewOrthogonal.brownianConfluentPsi`, `SkewOrthogonal.brownianConfluentBasis`,
  `SkewOrthogonal.confluentSkewZ`, `SkewOrthogonal.confluentSkewBlockMatrix`,
  `SkewOrthogonal.confluentSkewZ_eq_pfaffian_skewBlock`,
  `SkewOrthogonal.confluentSkewZ_eq_integral`, `SkewOrthogonal.brownianConfluentZ*`,
  `SkewOrthogonal.confluentSkewZ_printed_block_counterexample`
* Proposition 4.4: `SkewOrthogonal.multiSkewR`, `SkewOrthogonal.multiSkewRStep1`,
  `SkewOrthogonal.multiSkewRStep2`, `SkewOrthogonal.integrable_multiSkewR*`,
  `SkewOrthogonal.realSkewInner_multiSkewR*`, `SkewOrthogonal.brownianMultiSkewR*`,
  `SkewOrthogonal.multiSkewR*_printed_sign_counterexample`
* Proposition 4.5: `SkewOrthogonal.multiPartialTop{1,2}`,
  `SkewOrthogonal.multiPartialMatrix{1,2}`, `SkewOrthogonal.multiPartialSkewR{1,2}`,
  `SkewOrthogonal.integrable_multiPartialSkewR{1,2}`,
  `SkewOrthogonal.realSkewInner_multiPartialSkewR*`, `SkewOrthogonal.brownianMultiPartialSkewR*`,
  `SkewOrthogonal.multiPartialSkewR{1,2}_printed_counterexample`

## Source correspondence & errata

* `stembridge_Mar29.tex`, Section 4.2 (lines 802–944).
* Source discrepancies repaired:
  (1) line 824 writes `-H(v^{(i)}, u^{(j)})` where `-Hᵀ` equals `+H(v^{(i)}, u^{(j)})`;
  (2) lines 910–911 omit `(-1)^{n₂}`, `(-1)^{n₂+1}`, and `-1` signs;
  (3) line 929 prints `\tilde{R}_{n₁+1,n₂}` instead of `\tilde{R}_{n₁,n₂+1}` and line 932
  swaps `(v^{(k)}, v^{(l)})`;
  (4) lines 939–940 omit `-1`, print `R` for `\tilde{R}` and `Z_{\vec{n}+e_1}` for
  `Z_{\vec{n}+e_2}`, and omit orthogonality against the other source.
-/

@[expose] public section

namespace Papers.arxiv_2404_00281

open Finset Filter MeasureTheory
open scoped BigOperators

namespace SkewOrthogonal

open scoped _root_.Matrix

/-! ### 1. Private Helpers for Bordered Pfaffians and Permutations -/

private noncomputable def snocFn {N : ℕ} (φ : Fin N → ℝ → ℝ) (g : ℝ → ℝ) :
    Fin (N + 1) → ℝ → ℝ :=
  Fin.lastCases (motive := fun _ ↦ ℝ → ℝ) g φ

private lemma snocFn_last {N : ℕ} (φ : Fin N → ℝ → ℝ) (g : ℝ → ℝ) :
    snocFn φ g (Fin.last N) = g := Fin.lastCases_last

private lemma snocFn_castSucc {N : ℕ} (φ : Fin N → ℝ → ℝ) (g : ℝ → ℝ) (i : Fin N) :
    snocFn φ g i.castSucc = φ i := Fin.lastCases_castSucc i

private lemma integrable_snocFn {N : ℕ} {φ : Fin N → ℝ → ℝ}
    (hφ : ∀ i, Integrable (φ i)) {g : ℝ → ℝ} (hg : Integrable g) (i : Fin (N + 1)) :
    Integrable (snocFn φ g i) :=
  Fin.lastCases (by rw [snocFn_last]; exact hg) (fun j ↦ by rw [snocFn_castSucc]; exact hφ j) i

private lemma integrable_det_of_integrable {N : ℕ} {f : Fin N → ℝ → ℝ}
    (hf : ∀ i, Integrable (f i)) :
    Integrable fun x : Fin N → ℝ ↦ (_root_.Matrix.of fun i j : Fin N ↦ f i (x j)).det := by
  simp_rw [_root_.Matrix.det_apply', _root_.Matrix.of_apply]
  exact integrable_finsetSum _ fun σ _ ↦ (Integrable.fintype_prod fun j ↦ hf (σ j)).const_mul _

private lemma measurableSet_orderedChamber_local (N : ℕ) :
    MeasurableSet (NonIntersectingWalks.orderedChamber N) := by
  rw [show NonIntersectingWalks.orderedChamber N =
      ⋂ (a : Fin N) (b : Fin N) (_ : a < b), {x : Fin N → ℝ | x a < x b}
      by ext x; simp [StrictMono]]
  exact MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_lt (measurable_pi_apply a) (measurable_pi_apply b)

private lemma pfaffian_skewEvalMatrix_eq_sum {m : ℕ} {φ : Fin (2 * m + 1) → ℝ → ℝ}
    (hφ : ∀ i, Integrable (φ i)) (x : ℝ) :
    (skewEvalMatrix φ x).pfaffian = ∑ k : Fin (2 * m + 1), (-1 : ℝ) ^ (k : ℕ) *
      ((isAlternating_realSkewGram hφ).submatrix k.succAbove).pfaffian * φ k x := by
  have hdim : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  let hA := (Matrix.IsAlternating.skewBlock (isAlternating_realSkewGram hφ)
    (_root_.Matrix.of fun i (_ : Fin 1) ↦ φ i x) _root_.Matrix.isAlternating_zero).submatrix
    (finCongr hdim)
  have hse : skewEvalMatrix φ x = (Matrix.skewBlock (realSkewGram φ)
      (_root_.Matrix.of fun i (_ : Fin 1) ↦ φ i x) 0).submatrix
      (finCongr hdim) (finCongr hdim) := rfl
  rw [hse, ← PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian hA,
    Matrix.IsAlternating.pfaffian_col_last]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : ((Matrix.skewBlock (realSkewGram φ)
      (_root_.Matrix.of fun i (_ : Fin 1) ↦ φ i x) 0).submatrix
      (finCongr hdim) (finCongr hdim)) k.castSucc (Fin.last (2 * m + 1)) = φ k x := by
    change Matrix.skewBlock _ _ _ (Fin.castAdd 1 k) (Fin.natAdd (2 * m + 1) 0) = _; simp
  have hsub : (hA.submatrix (Fin.castSucc ∘ k.succAbove)).pfaffian =
      ((isAlternating_realSkewGram hφ).submatrix k.succAbove).pfaffian :=
    _root_.Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun a b ↦ by
      change Matrix.skewBlock _ _ _ (Fin.castAdd 1 _) (Fin.castAdd 1 _) = _; simp
  rw [hk, hsub]; ring

private lemma realSkewInner_pfaffian_skewEvalMatrix {m : ℕ} {φ : Fin (2 * m + 1) → ℝ → ℝ}
    (hφ : ∀ i, Integrable (φ i)) {g : ℝ → ℝ} (hg : Integrable g) :
    realSkewInner (fun x ↦ (skewEvalMatrix φ x).pfaffian) g =
      ((realSkewGram (snocFn φ g)).submatrix
        (finCongr (by omega : 2 * (m + 1) = (2 * m + 1) + 1))
        (finCongr (by omega : 2 * (m + 1) = (2 * m + 1) + 1))).pfaffian := by
  have hdim : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  let hM := (isAlternating_realSkewGram (integrable_snocFn hφ hg)).submatrix (finCongr hdim)
  rw [← PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian hM,
    Matrix.IsAlternating.pfaffian_col_last]
  simp_rw [pfaffian_skewEvalMatrix_eq_sum hφ]
  rw [realSkewInner_finset_sum_left univ (fun k _ ↦ (hφ k).const_mul _) hg]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [realSkewInner_smul_left]
  have hk : (realSkewGram (snocFn φ g)).submatrix (finCongr hdim) (finCongr hdim)
      k.castSucc (Fin.last (2 * m + 1)) = realSkewInner (φ k) g := by
    change realSkewInner (snocFn φ g k.castSucc) (snocFn φ g (Fin.last (2 * m + 1))) = _
    rw [snocFn_castSucc, snocFn_last]
  have hsub : (hM.submatrix (Fin.castSucc ∘ k.succAbove)).pfaffian =
      ((isAlternating_realSkewGram hφ).submatrix k.succAbove).pfaffian :=
    _root_.Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun a b ↦ by
      change realSkewInner (snocFn φ g (k.succAbove a).castSucc)
        (snocFn φ g (k.succAbove b).castSucc) = _
      rw [snocFn_castSucc, snocFn_castSucc]; rfl
  rw [hk, hsub]; ring

private lemma pfaffian_realSkewGram_snocFn_eq_zero {m : ℕ} {φ : Fin (2 * m + 1) → ℝ → ℝ}
    (hφ : ∀ i, Integrable (φ i)) {g : ℝ → ℝ} (hg : Integrable g) (i₀ : Fin (2 * m + 1))
    (heq : φ i₀ = g) :
    ((isAlternating_realSkewGram (integrable_snocFn hφ hg)).submatrix
      (finCongr (by omega : 2 * (m + 1) = (2 * m + 1) + 1))).pfaffian = 0 := by
  have hi₀ := i₀.isLt
  refine Matrix.IsAlternating.pfaffian_eq_zero_of_col_eq _
    (Fin.ne_of_val_ne (by simp; omega) :
      (⟨i₀.1, by omega⟩ : Fin (2 * (m + 1))) ≠ Fin.last (2 * m + 1)) fun _ ↦ ?_
  change realSkewInner _ (snocFn φ g i₀.castSucc) =
    realSkewInner _ (snocFn φ g (Fin.last (2 * m + 1)))
  rw [snocFn_castSucc, snocFn_last, heq]

/-- Cycle-insert permutation sending `Fin.last (2 * m + 1)` to `k` and preserving order. -/
private lemma pfaffian_snocFn_insertAt {m : ℕ} {φ : Fin (2 * m + 1) → ℝ → ℝ}
    (hφ : ∀ i, Integrable (φ i)) {g : ℝ → ℝ} (hg : Integrable g)
    (k : Fin (2 * (m + 1))) {ψ : Fin (2 * (m + 1)) → ℝ → ℝ}
    (hψ : ∀ i, Integrable (ψ i)) (hk : ψ k = g)
    (hrest : ∀ j : Fin (2 * m + 1), ψ (k.succAbove j) = φ j) :
    ((isAlternating_realSkewGram (integrable_snocFn hφ hg)).submatrix
      (finCongr (by omega : 2 * (m + 1) = (2 * m + 1) + 1))).pfaffian =
      (-1 : ℝ) ^ (2 * m + 1 - (k : ℕ)) * (isAlternating_realSkewGram hψ).pfaffian := by
  have hdim : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  let σ : _root_.Equiv.Perm (Fin (2 * (m + 1))) := k.cycleRange.symm * finRotate (2 * (m + 1))
  have hσ_last : σ (Fin.last (2 * m + 1)) = k := by
    dsimp only [σ]; rw [_root_.Equiv.Perm.mul_apply,
      show finRotate (2 * (m + 1)) (Fin.last (2 * m + 1)) = 0 from finRotate_last,
      Fin.cycleRange_symm_zero]
  have hσ_cast (j : Fin (2 * m + 1)) : σ j.castSucc = k.succAbove j := by
    dsimp only [σ]
    have hrot : finRotate (2 * (m + 1)) j.castSucc = j.succ := by
      ext; exact _root_.coe_finRotate_of_ne_last (Fin.castSucc_ne_last j)
    rw [_root_.Equiv.Perm.mul_apply, hrot, Fin.cycleRange_symm_succ]
  have hsub : ((isAlternating_realSkewGram hψ).submatrix σ).pfaffian =
      ((isAlternating_realSkewGram (integrable_snocFn hφ hg)).submatrix
        (finCongr hdim)).pfaffian := by
    refine _root_.Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun a b ↦ ?_
    have hfn (c : Fin (2 * (m + 1))) : ψ (σ c) = snocFn φ g (finCongr hdim c) := by
      obtain ⟨c', hc'⟩ := (finCongr hdim).symm.surjective c
      rw [← hc', Equiv.apply_symm_apply]
      refine Fin.lastCases ?_ (fun j ↦ ?_) c'
      · rw [show (finCongr hdim).symm (Fin.last (2 * m + 1)) = Fin.last (2 * m + 1) from
            Fin.ext rfl, hσ_last, hk, snocFn_last]
      · rw [show (finCongr hdim).symm j.castSucc = j.castSucc from Fin.ext rfl,
          hσ_cast, hrest j, snocFn_castSucc]
    change realSkewInner (ψ (σ a)) (ψ (σ b)) =
      realSkewInner (snocFn φ g (finCongr hdim a)) (snocFn φ g (finCongr hdim b))
    rw [hfn a, hfn b]
  have hperm := Matrix.IsAlternating.pfaffian_submatrix_perm (isAlternating_realSkewGram hψ) σ
  have hsign : ((_root_.Equiv.Perm.sign σ : ℤ) : ℝ) = (-1 : ℝ) ^ (2 * m + 1 - (k : ℕ)) := by
    dsimp only [σ]
    rw [map_mul, _root_.Equiv.Perm.sign_symm, Fin.sign_cycleRange, _root_.sign_finRotate]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
      Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
    rw [← pow_add, show (k : ℕ) + (2 * m + 1) = (2 * m + 1 - (k : ℕ)) + 2 * (k : ℕ) by omega,
      pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [← hsub, hperm, hsign]

private noncomputable def borderedEvalMatrix {m : ℕ} (w : Fin (2 * m) → ℝ)
    (φ : Fin (2 * m) → ℝ → ℝ) (x : ℝ) :
    _root_.Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ :=
  let top := (Matrix.skewBlock (0 : _root_.Matrix (Fin 1) (Fin 1) ℝ)
    (_root_.Matrix.of fun (_ : Fin 1) (j : Fin (2 * m)) ↦ w j) (realSkewGram φ)).submatrix
    (finCongr (by omega : 2 * m + 1 = 1 + 2 * m))
    (finCongr (by omega : 2 * m + 1 = 1 + 2 * m))
  (Matrix.skewBlock top
    (_root_.Matrix.of fun (idx : Fin (2 * m + 1)) (_ : Fin 1) ↦
      Fin.cases (motive := fun _ ↦ ℝ) 0 (fun j : Fin (2 * m) ↦ φ j x) idx) 0).submatrix
    (finCongr (by omega : 2 * (m + 1) = (2 * m + 1) + 1))
    (finCongr (by omega : 2 * (m + 1) = (2 * m + 1) + 1))

private lemma borderedEvalMatrix_zero_succ {m : ℕ} (w : Fin (2 * m) → ℝ)
    (φ : Fin (2 * m) → ℝ → ℝ) (x : ℝ) (j : Fin (2 * m)) :
    borderedEvalMatrix w φ x 0 (finCongr (by omega : 2 * (m + 1) = (2 * m + 1) + 1).symm
      j.succ.castSucc) = w j := by
  dsimp only [borderedEvalMatrix]; rw [_root_.Matrix.submatrix_apply,
    show finCongr (by omega : 2 * (m + 1) = (2 * m + 1) + 1) 0 = Fin.castAdd 1 0 from Fin.ext rfl,
    show finCongr (by omega : 2 * (m + 1) = (2 * m + 1) + 1)
      (finCongr (by omega : 2 * (m + 1) = (2 * m + 1) + 1).symm j.succ.castSucc) =
      Fin.castAdd 1 j.succ from Fin.ext rfl, Matrix.skewBlock_castAdd_castAdd,
    _root_.Matrix.submatrix_apply,
    show finCongr (by omega : 2 * m + 1 = 1 + 2 * m) 0 = Fin.castAdd (2 * m) 0 from Fin.ext rfl,
    show finCongr (by omega : 2 * m + 1 = 1 + 2 * m) j.succ = Fin.natAdd 1 j from
      Fin.ext (by simp [add_comm]), Matrix.skewBlock_castAdd_natAdd, _root_.Matrix.of_apply]

private lemma borderedEvalMatrix_zero_last {m : ℕ} (w : Fin (2 * m) → ℝ)
    (φ : Fin (2 * m) → ℝ → ℝ) (x : ℝ) :
    borderedEvalMatrix w φ x 0 (Fin.last (2 * m + 1)) = 0 := by
  dsimp only [borderedEvalMatrix]
  change Matrix.skewBlock _ _ _ (Fin.castAdd 1 0) (Fin.natAdd (2 * m + 1) 0) = 0; simp

private lemma borderedEvalMatrix_succ_last {m : ℕ} (w : Fin (2 * m) → ℝ)
    (φ : Fin (2 * m) → ℝ → ℝ) (x : ℝ) (j : Fin (2 * m)) :
    borderedEvalMatrix w φ x (finCongr (by omega : 2 * (m + 1) = (2 * m + 1) + 1).symm
      j.succ.castSucc) (Fin.last (2 * m + 1)) = φ j x := by
  dsimp only [borderedEvalMatrix]
  change Matrix.skewBlock _ _ _ (Fin.castAdd 1 j.succ) (Fin.natAdd (2 * m + 1) 0) = _; simp

private lemma isAlternating_borderedTop {m : ℕ} (w : Fin (2 * m) → ℝ)
    {φ : Fin (2 * m) → ℝ → ℝ} (hφ : ∀ i, Integrable (φ i)) :
    ((Matrix.skewBlock (0 : _root_.Matrix (Fin 1) (Fin 1) ℝ)
      (_root_.Matrix.of fun (_ : Fin 1) (j : Fin (2 * m)) ↦ w j) (realSkewGram φ)).submatrix
      (finCongr (by omega : 2 * m + 1 = 1 + 2 * m))
      (finCongr (by omega : 2 * m + 1 = 1 + 2 * m))).IsAlternating :=
  (Matrix.IsAlternating.skewBlock _root_.Matrix.isAlternating_zero _
    (isAlternating_realSkewGram hφ)).submatrix _

private lemma pfaffian_borderedEvalMatrix_expand {m : ℕ} (w : Fin (2 * m) → ℝ)
    {φ : Fin (2 * m) → ℝ → ℝ} (hφ : ∀ i, Integrable (φ i)) (v : Fin (2 * m) → ℝ) :
    let top := (Matrix.skewBlock (0 : _root_.Matrix (Fin 1) (Fin 1) ℝ)
      (_root_.Matrix.of fun (_ : Fin 1) (j : Fin (2 * m)) ↦ w j) (realSkewGram φ)).submatrix
      (finCongr (by omega : 2 * m + 1 = 1 + 2 * m))
      (finCongr (by omega : 2 * m + 1 = 1 + 2 * m))
    ((Matrix.skewBlock top
      (_root_.Matrix.of fun (idx : Fin (2 * m + 1)) (_ : Fin 1) ↦
        Fin.cases (motive := fun _ ↦ ℝ) 0 v idx) 0).submatrix
      (finCongr (by omega : 2 * (m + 1) = (2 * m + 1) + 1))
      (finCongr (by omega : 2 * (m + 1) = (2 * m + 1) + 1))).pfaffian =
      ∑ j : Fin (2 * m), (-1 : ℝ) ^ ((j : ℕ) + 1) *
        ((isAlternating_borderedTop w hφ).submatrix j.succ.succAbove).pfaffian * v j := by
  intro top; have hdim : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  have hA := (Matrix.IsAlternating.skewBlock (isAlternating_borderedTop w hφ)
    (_root_.Matrix.of fun (idx : Fin (2 * m + 1)) (_ : Fin 1) ↦
      Fin.cases (motive := fun _ ↦ ℝ) 0 v idx) _root_.Matrix.isAlternating_zero).submatrix
    (finCongr hdim)
  rw [← PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian hA,
    Matrix.IsAlternating.pfaffian_col_last, Fin.sum_univ_succ]
  have h0 : ((Matrix.skewBlock top (_root_.Matrix.of fun (idx : Fin (2 * m + 1)) (_ : Fin 1) ↦
      Fin.cases (motive := fun _ ↦ ℝ) 0 v idx) 0).submatrix (finCongr hdim) (finCongr hdim))
      (0 : Fin (2 * m + 1)).castSucc (Fin.last (2 * m + 1)) = 0 := by
    change Matrix.skewBlock _ _ _ (Fin.castAdd 1 (0 : Fin (2 * m + 1)))
      (Fin.natAdd (2 * m + 1) 0) = 0; simp
  rw [h0, mul_zero, zero_mul, zero_add]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : ((Matrix.skewBlock top (_root_.Matrix.of fun (idx : Fin (2 * m + 1)) (_ : Fin 1) ↦
      Fin.cases (motive := fun _ ↦ ℝ) 0 v idx) 0).submatrix (finCongr hdim) (finCongr hdim))
      j.succ.castSucc (Fin.last (2 * m + 1)) = v j := by
    change Matrix.skewBlock _ _ _ (Fin.castAdd 1 j.succ) (Fin.natAdd (2 * m + 1) 0) = v j; simp
  have hsub : (hA.submatrix (Fin.castSucc ∘ j.succ.succAbove)).pfaffian =
      ((isAlternating_borderedTop w hφ).submatrix j.succ.succAbove).pfaffian :=
    _root_.Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun a b ↦ by
      change Matrix.skewBlock _ _ _ (Fin.castAdd 1 (j.succ.succAbove a))
        (Fin.castAdd 1 (j.succ.succAbove b)) = _; simp
  rw [hj, hsub, Fin.val_succ]; ring

private lemma integrable_borderedEvalMatrix {m : ℕ} (w : Fin (2 * m) → ℝ)
    {φ : Fin (2 * m) → ℝ → ℝ} (hφ : ∀ i, Integrable (φ i)) :
    Integrable fun x ↦ (borderedEvalMatrix w φ x).pfaffian := by
  simp_rw [borderedEvalMatrix, pfaffian_borderedEvalMatrix_expand w hφ]
  exact integrable_finsetSum (univ : Finset (Fin (2 * m))) fun j _ ↦ (hφ j).const_mul _

private lemma transvection_conj_apply {d : ℕ} (A : _root_.Matrix (Fin d) (Fin d) ℝ)
    (p q : Fin d) (c : ℝ) (r s : Fin d) :
    let P := _root_.Matrix.transvection p q c
    (Pᵀ * A * P) r s = A r s + (if s = q then c * A r p else 0) +
      (if r = q then c * A p s else 0) + (if r = q ∧ s = q then c ^ 2 * A p p else 0) := by
  intro P
  have hP (k t : Fin d) :
      P k t = (if k = t then 1 else 0) + (if k = p ∧ t = q then c else 0) := by
    simp only [P, _root_.Matrix.transvection, _root_.Matrix.add_apply, _root_.Matrix.one_apply,
      _root_.Matrix.single_apply]; congr 1; simp [eq_comm]
  have hAP (k : Fin d) : (A * P) k s = A k s + if s = q then c * A k p else 0 := by
    rw [_root_.Matrix.mul_apply]; simp_rw [hP, mul_add, sum_add_distrib]
    rw [Finset.sum_eq_single s (fun _ _ h ↦ by simp [h]) (fun h ↦ (h (mem_univ _)).elim)]
    by_cases hsq : s = q
    · rw [Finset.sum_eq_single p (fun _ _ h ↦ by simp [h]) (fun h ↦ (h (mem_univ _)).elim)]
      simp [hsq, mul_comm]
    · simp [hsq]
  rw [_root_.Matrix.mul_assoc, _root_.Matrix.mul_apply]
  simp_rw [_root_.Matrix.transpose_apply, hP, add_mul, sum_add_distrib, hAP]
  rw [Finset.sum_eq_single r (fun _ _ h ↦ by simp [h]) (fun h ↦ (h (mem_univ _)).elim)]
  by_cases hrq : r = q
  · rw [Finset.sum_eq_single p (fun _ _ h ↦ by simp [h]) (fun h ↦ (h (mem_univ _)).elim)]
    by_cases hsq : s = q <;> simp [hrq, hsq]; ring
  · simp [hrq]

private lemma realSkewInner_pfaffian_borderedEvalMatrix {m : ℕ} (w : Fin (2 * m) → ℝ)
    {φ : Fin (2 * m) → ℝ → ℝ} (hφ : ∀ i, Integrable (φ i)) (c : Fin (2 * m)) :
    realSkewInner (fun x ↦ (borderedEvalMatrix w φ x).pfaffian) (φ c) =
      -w c * (realSkewGram φ).pfaffian := by
  cases m with
  | zero => exact Fin.elim0 c
  | succ m =>
    have hdim1 : 2 * (m + 1) + 1 = 1 + 2 * (m + 1) := by omega
    have hdim2 : 2 * ((m + 1) + 1) = (2 * (m + 1) + 1) + 1 := by omega
    let top := (Matrix.skewBlock (0 : _root_.Matrix (Fin 1) (Fin 1) ℝ)
      (_root_.Matrix.of fun (_ : Fin 1) (j : Fin (2 * (m + 1))) ↦ w j) (realSkewGram φ)).submatrix
      (finCongr hdim1) (finCongr hdim1)
    let A : _root_.Matrix (Fin (2 * ((m + 1) + 1))) (Fin (2 * ((m + 1) + 1))) ℝ :=
      (Matrix.skewBlock top (_root_.Matrix.of fun (idx : Fin (2 * (m + 1) + 1)) (_ : Fin 1) ↦
          Fin.cases (motive := fun _ ↦ ℝ) 0
            (fun j : Fin (2 * (m + 1)) ↦ realSkewInner (φ j) (φ c)) idx) 0).submatrix
        (finCongr hdim2) (finCongr hdim2)
    have hA : A.IsAlternating := (Matrix.IsAlternating.skewBlock
      (isAlternating_borderedTop w hφ) _ _root_.Matrix.isAlternating_zero).submatrix _
    have hinner_A : realSkewInner (fun x ↦ (borderedEvalMatrix w φ x).pfaffian) (φ c) =
        hA.pfaffian := by
      rw [PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian hA,
        pfaffian_borderedEvalMatrix_expand w hφ]
      simp_rw [borderedEvalMatrix, pfaffian_borderedEvalMatrix_expand w hφ]
      rw [realSkewInner_finset_sum_left (univ : Finset (Fin (2 * (m + 1))))
        (fun j _ ↦ (hφ j).const_mul _) (hφ c)]
      exact Finset.sum_congr rfl fun j _ ↦ realSkewInner_smul_left _ _ _
    let colC : Fin (2 * ((m + 1) + 1)) := ⟨(c : ℕ) + 1, by omega⟩
    let colLast : Fin (2 * ((m + 1) + 1)) := Fin.last (2 * (m + 1) + 1)
    have hcol_ne : colLast ≠ colC := Fin.ne_of_val_ne (by simp [colLast, colC]; omega)
    have h0c : (0 : Fin (2 * ((m + 1) + 1))) ≠ colC := Fin.ne_of_val_ne (by simp [colC])
    have hlast0 : colLast ≠ 0 := Fin.ne_of_val_ne (by simp [colLast])
    let P := _root_.Matrix.transvection colLast colC (-1 : ℝ)
    have hcongr := hA.pfaffian_congr P
    rw [_root_.Matrix.det_transvection_of_ne colLast colC hcol_ne (-1), one_mul] at hcongr
    let hB := hA.congr P
    have htop_0 (j : Fin (2 * (m + 1))) : top 0 j.succ = w j := by
      dsimp only [top]; rw [_root_.Matrix.submatrix_apply,
        show finCongr hdim1 0 = Fin.castAdd (2 * (m + 1)) 0 from Fin.ext rfl,
        show finCongr hdim1 j.succ = Fin.natAdd 1 j from Fin.ext (by simp [add_comm]),
        Matrix.skewBlock_castAdd_natAdd, _root_.Matrix.of_apply]
    have htop_ij (i j : Fin (2 * (m + 1))) : top i.succ j.succ = realSkewInner (φ i) (φ j) := by
      dsimp only [top]; rw [_root_.Matrix.submatrix_apply,
        show finCongr hdim1 i.succ = Fin.natAdd 1 i from Fin.ext (by simp [add_comm]),
        show finCongr hdim1 j.succ = Fin.natAdd 1 j from Fin.ext (by simp [add_comm]),
        Matrix.skewBlock_natAdd_natAdd, realSkewGram_apply]
    have hcolC_eq : finCongr hdim2 colC = Fin.castAdd 1 c.succ := Fin.ext (by simp [colC])
    have hcolL_eq : finCongr hdim2 colLast = Fin.natAdd (2 * (m + 1) + 1) 0 :=
      Fin.ext (by simp [colLast])
    have hA_col (r : Fin (2 * ((m + 1) + 1))) :
        A r colC - A r colLast = if r = 0 then w c else 0 := by
      rcases Nat.eq_zero_or_pos r.1 with hr0 | hrpos
      · rw [(Fin.ext hr0 : r = 0), ite_eq_left rfl]; dsimp only [A]
        rw [_root_.Matrix.submatrix_apply, _root_.Matrix.submatrix_apply,
          show finCongr hdim2 0 = Fin.castAdd 1 0 from Fin.ext rfl, hcolC_eq, hcolL_eq,
          Matrix.skewBlock_castAdd_castAdd, Matrix.skewBlock_castAdd_natAdd,
          _root_.Matrix.of_apply, Fin.cases_zero, htop_0 c, sub_zero]
      · by_cases hrlast : r.1 = 2 * (m + 1) + 1
        · rw [(Fin.ext (by simp [colLast, hrlast]) : r = colLast), ite_eq_right hlast0,
            hA.diag_eq_zero, sub_zero]; dsimp only [A]
          rw [_root_.Matrix.submatrix_apply, hcolL_eq, hcolC_eq, Matrix.skewBlock_natAdd_castAdd,
            _root_.Matrix.of_apply, Fin.cases_succ, realSkewInner_self, neg_zero]
        · rw [ite_eq_right (fun h ↦ by simp [h] at hrpos : r ≠ 0)]
          let j : Fin (2 * (m + 1)) := ⟨r.1 - 1, by have := r.isLt; omega⟩
          have hr_eq : finCongr hdim2 r = Fin.castAdd 1 j.succ := by ext; simp [j]; omega
          dsimp only [A]; rw [_root_.Matrix.submatrix_apply, _root_.Matrix.submatrix_apply,
            hr_eq, hcolC_eq, hcolL_eq, Matrix.skewBlock_castAdd_castAdd,
            Matrix.skewBlock_castAdd_natAdd, _root_.Matrix.of_apply, Fin.cases_succ,
            htop_ij j c, sub_self]
    have hB_col (r : Fin (2 * ((m + 1) + 1))) :
        (Pᵀ * A * P) r colC = if r = 0 then w c else 0 := by
      rw [transvection_conj_apply A colLast colC (-1) r colC, ite_eq_left rfl, neg_one_mul]
      have hlast : A colLast colC = 0 := by
        have := hA_col colLast; rwa [hA.diag_eq_zero, sub_zero, ite_eq_right hlast0] at this
      by_cases hrq : r = colC
      · subst hrq; rw [ite_eq_left rfl, ite_eq_left ⟨rfl, rfl⟩, ite_eq_right h0c.symm,
          hA.diag_eq_zero, hA.apply_symm colLast colC, hlast, neg_zero, hA.diag_eq_zero]; ring
      · rw [ite_eq_right hrq, ite_eq_right (fun h ↦ hrq h.1), add_zero, add_zero,
          ← sub_eq_add_neg, hA_col r]
    have hB_pf := Matrix.IsAlternating.pfaffian_col_single_nonzero hB h0c fun r hr0 _ ↦ by
      change (Pᵀ * A * P) r colC = 0; rw [hB_col, ite_eq_right hr0]
    rw [ite_eq_left (by simp [colC, Fin.lt_def] : (0 : Fin (2 * ((m + 1) + 1))) < colC)] at hB_pf
    let emb := Matrix.erasePairEmb (m := m + 1) h0c
    let σ : _root_.Equiv.Perm (Fin (2 * (m + 1))) := c.cycleRange.symm * finRotate (2 * (m + 1))
    have hB_sub : (hB.submatrix emb).pfaffian =
        ((isAlternating_realSkewGram hφ).submatrix σ).pfaffian := by
      refine _root_.Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun a b ↦ ?_
      have hB_eq (u v : Fin (2 * (m + 1))) :
          (Pᵀ * A * P) (emb u) (emb v) = A (emb u) (emb v) := by
        rw [transvection_conj_apply A colLast colC (-1),
          ite_eq_right (Matrix.erasePairEmb_ne_right h0c v),
          ite_eq_right (Matrix.erasePairEmb_ne_right h0c u),
          ite_eq_right (fun h ↦ Matrix.erasePairEmb_ne_right h0c u h.1),
          add_zero, add_zero, add_zero]
      have hpa : Matrix.predAboveIdx (n := 2 * (m + 1) + 1) h0c = c.castSucc := by
        ext; simp [Matrix.predAboveIdx_def, colC]
      have hemb_val (u : Fin (2 * (m + 1))) : emb u = Fin.succ (c.castSucc.succAbove u) := by
        simp [emb, Matrix.coe_erasePairEmb, hpa, Fin.succAbove_zero]
      have hemb_last : emb (Fin.last (2 * m + 1)) = colLast := by
        rw [hemb_val, Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]
        ext; simp [colLast]; omega
      have hσ_last : σ (Fin.last (2 * m + 1)) = c := by
        dsimp only [σ]; rw [_root_.Equiv.Perm.mul_apply,
          show finRotate (2 * (m + 1)) (Fin.last (2 * m + 1)) = 0 from finRotate_last,
          Fin.cycleRange_symm_zero]
      have hemb_lt (u : Fin (2 * (m + 1))) (hu : u ≠ Fin.last (2 * m + 1)) :
          emb u = finCongr hdim2.symm (Fin.castAdd 1 (σ u).succ) := by
        have hult : (u : ℕ) < 2 * m + 1 := by
          have := u.isLt; have hne : (u : ℕ) ≠ 2 * m + 1 := fun h ↦ hu (Fin.ext h); omega
        let r : Fin (2 * m + 1) := ⟨u.1, hult⟩
        have hrot : finRotate (2 * (m + 1)) u = r.succ := by
          apply Fin.ext; rw [show u = r.castSucc from Fin.ext rfl]
          exact _root_.coe_finRotate_of_ne_last (Fin.castSucc_ne_last r)
        have hσu : σ u = c.succAbove r := by
          dsimp only [σ]; rw [_root_.Equiv.Perm.mul_apply, hrot, Fin.cycleRange_symm_succ]
        apply Fin.ext; rw [hemb_val, hσu]
        by_cases hur : u.1 < (c : ℕ)
        · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simpa using hur)),
            Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simpa [r] using hur))]; rfl
        · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega)),
            Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp [r]; omega))]; rfl
      change (Pᵀ * A * P) (emb a) (emb b) = realSkewInner (φ (σ a)) (φ (σ b))
      rw [hB_eq a b]
      have hfc (x : Fin (2 * (m + 1))) :
          finCongr hdim2 (finCongr hdim2.symm (Fin.castAdd 1 x.succ)) = Fin.castAdd 1 x.succ :=
        Fin.ext rfl
      rcases eq_or_ne a (Fin.last (2 * m + 1)) with rfl | ha <;>
        rcases eq_or_ne b (Fin.last (2 * m + 1)) with rfl | hb
      · rw [hemb_last, hσ_last, realSkewInner_self]; exact hA.diag_eq_zero _
      · rw [hemb_last, hemb_lt b hb, hσ_last]; dsimp only [A]
        rw [_root_.Matrix.submatrix_apply, hfc, hcolL_eq, Matrix.skewBlock_natAdd_castAdd,
          _root_.Matrix.of_apply, Fin.cases_succ, realSkewInner_swap (hφ (σ b)) (hφ c), neg_neg]
      · rw [hemb_lt a ha, hemb_last, hσ_last]; dsimp only [A]
        rw [_root_.Matrix.submatrix_apply, hfc, hcolL_eq, Matrix.skewBlock_castAdd_natAdd,
          _root_.Matrix.of_apply, Fin.cases_succ]
      · rw [hemb_lt a ha, hemb_lt b hb]; dsimp only [A]
        rw [_root_.Matrix.submatrix_apply, hfc, hfc, Matrix.skewBlock_castAdd_castAdd, htop_ij]
    have hperm_pf :=
      Matrix.IsAlternating.pfaffian_submatrix_perm (isAlternating_realSkewGram hφ) σ
    have hsign : ((_root_.Equiv.Perm.sign σ : ℤ) : ℝ) = -(-1 : ℝ) ^ (c : ℕ) := by
      dsimp only [σ]
      rw [map_mul, _root_.Equiv.Perm.sign_symm, Fin.sign_cycleRange, _root_.sign_finRotate]
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
        Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
        show 2 * (m + 1) - 1 = 2 * m + 1 by omega, pow_succ, pow_mul]; ring
    rw [hsign,
      PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian (isAlternating_realSkewGram hφ)]
      at hperm_pf
    rw [hinner_A, ← hcongr]; change hB.pfaffian = _
    rw [hB_pf, show (Pᵀ * A * P) 0 colC = w c by rw [hB_col]; simp, hB_sub, hperm_pf,
      show ((0 : Fin (2 * ((m + 1) + 1))) : ℕ) + (colC : ℕ) - 1 = (c : ℕ) by simp [colC]]
    rw [show (-1 : ℝ) ^ (c : ℕ) * w c * (-(-1 : ℝ) ^ (c : ℕ) * (realSkewGram φ).pfaffian) =
      -(((-1 : ℝ) ^ (c : ℕ)) ^ 2) * w c * (realSkewGram φ).pfaffian by ring,
      ← pow_mul, mul_comm (c : ℕ) 2, pow_mul, neg_one_sq, one_pow]; ring

/-! ### 2. Confluent 2-Source Basis and Partition Function `Z_{n₁,n₂}` -/

/-- Concatenates `ψ₁ 0 .. ψ₁ (n₁ - 1)` and `ψ₂ 0 .. ψ₂ (n₂ - 1)` into a single family indexed
by `Fin (n₁ + n₂)`. -/
def confluentBasis (ψ₁ ψ₂ : ℕ → ℝ → ℝ) (n₁ n₂ : ℕ) : Fin (n₁ + n₂) → ℝ → ℝ :=
  Fin.addCases (motive := fun _ ↦ ℝ → ℝ) (fun i ↦ ψ₁ i) (fun j ↦ ψ₂ j)

/-- Definitional expansion of `confluentBasis`. -/
theorem confluentBasis_def (ψ₁ ψ₂ : ℕ → ℝ → ℝ) (n₁ n₂ : ℕ) :
    confluentBasis ψ₁ ψ₂ n₁ n₂ =
      Fin.addCases (motive := fun _ ↦ ℝ → ℝ) (fun i ↦ ψ₁ i) (fun j ↦ ψ₂ j) := rfl

@[simp]
theorem confluentBasis_castAdd (ψ₁ ψ₂ : ℕ → ℝ → ℝ) (n₁ n₂ : ℕ) (i : Fin n₁) :
    confluentBasis ψ₁ ψ₂ n₁ n₂ (Fin.castAdd n₂ i) = ψ₁ i := Fin.addCases_left i

@[simp]
theorem confluentBasis_natAdd (ψ₁ ψ₂ : ℕ → ℝ → ℝ) (n₁ n₂ : ℕ) (j : Fin n₂) :
    confluentBasis ψ₁ ψ₂ n₁ n₂ (Fin.natAdd n₁ j) = ψ₂ j := Fin.addCases_right j

private lemma integrable_confluentBasis {ψ₁ ψ₂ : ℕ → ℝ → ℝ}
    (hψ₁ : ∀ i, Integrable (ψ₁ i)) (hψ₂ : ∀ j, Integrable (ψ₂ j)) (n₁ n₂ : ℕ)
    (k : Fin (n₁ + n₂)) : Integrable (confluentBasis ψ₁ ψ₂ n₁ n₂ k) :=
  Fin.addCases (fun i ↦ by rw [confluentBasis_castAdd]; exact hψ₁ i)
    (fun j ↦ by rw [confluentBasis_natAdd]; exact hψ₂ j) k

private lemma confluentBasis_finCongr_lt {ψ₁ ψ₂ : ℕ → ℝ → ℝ} {n₁ n₂ N : ℕ}
    (h : n₁ + n₂ = N) {i : Fin N} (hi : (i : ℕ) < n₁) :
    confluentBasis ψ₁ ψ₂ n₁ n₂ (finCongr h.symm i) = ψ₁ (i : ℕ) := by
  rw [show finCongr h.symm i = Fin.castAdd n₂ ⟨i.1, hi⟩ from Fin.ext rfl,
    confluentBasis_castAdd]

private lemma confluentBasis_finCongr_ge {ψ₁ ψ₂ : ℕ → ℝ → ℝ} {n₁ n₂ N : ℕ}
    (h : n₁ + n₂ = N) {i : Fin N} (hi : n₁ ≤ (i : ℕ)) :
    confluentBasis ψ₁ ψ₂ n₁ n₂ (finCongr h.symm i) = ψ₂ ((i : ℕ) - n₁) := by
  rw [show finCongr h.symm i = Fin.natAdd n₁ ⟨i.1 - n₁, by omega⟩ from
    Fin.ext (by simp; omega), confluentBasis_natAdd]

/-- Confluent Brownian basis function `x ^ i * brownianKernel a x T`. -/
noncomputable def brownianConfluentPsi (a T : ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  x ^ i * NonIntersectingWalks.brownianKernel a x T

/-- Definitional expansion of `brownianConfluentPsi`. -/
theorem brownianConfluentPsi_def (a T : ℝ) (i : ℕ) (x : ℝ) :
    brownianConfluentPsi a T i x = x ^ i * NonIntersectingWalks.brownianKernel a x T := rfl

/-- Integrability of `brownianConfluentPsi a T i` for `0 < T`. -/
theorem integrable_brownianConfluentPsi (a : ℝ) {T : ℝ} (hT : 0 < T) (i : ℕ) :
    Integrable (brownianConfluentPsi a T i) :=
  NonIntersectingWalks.integrable_pow_mul_brownianKernel i a hT

/-- Confluent 2-source Brownian basis concatenating `x ^ i * p(a₁, x; T)` (`i < n₁`) and
`x ^ j * p(a₂, x; T)` (`j < n₂`). -/
noncomputable def brownianConfluentBasis (a₁ a₂ T : ℝ) (n₁ n₂ : ℕ) : Fin (n₁ + n₂) → ℝ → ℝ :=
  confluentBasis (brownianConfluentPsi a₁ T) (brownianConfluentPsi a₂ T) n₁ n₂

/-- Definitional expansion of `brownianConfluentBasis`. -/
theorem brownianConfluentBasis_def (a₁ a₂ T : ℝ) (n₁ n₂ : ℕ) :
    brownianConfluentBasis a₁ a₂ T n₁ n₂ =
      confluentBasis (brownianConfluentPsi a₁ T) (brownianConfluentPsi a₂ T) n₁ n₂ := rfl

@[simp]
theorem brownianConfluentBasis_castAdd (a₁ a₂ T : ℝ) (n₁ n₂ : ℕ) (i : Fin n₁) (x : ℝ) :
    brownianConfluentBasis a₁ a₂ T n₁ n₂ (Fin.castAdd n₂ i) x =
      x ^ (i : ℕ) * NonIntersectingWalks.brownianKernel a₁ x T := by
  rw [brownianConfluentBasis_def, confluentBasis_castAdd, brownianConfluentPsi_def]

@[simp]
theorem brownianConfluentBasis_natAdd (a₁ a₂ T : ℝ) (n₁ n₂ : ℕ) (j : Fin n₂) (x : ℝ) :
    brownianConfluentBasis a₁ a₂ T n₁ n₂ (Fin.natAdd n₁ j) x =
      x ^ (j : ℕ) * NonIntersectingWalks.brownianKernel a₂ x T := by
  rw [brownianConfluentBasis_def, confluentBasis_natAdd, brownianConfluentPsi_def]

/-- Even-order confluent 2-source partition function `Z_{n₁,n₂}(ψ₁, ψ₂)`. -/
noncomputable def confluentSkewZ (ψ₁ ψ₂ : ℕ → ℝ → ℝ) (n₁ n₂ : ℕ) {M : ℕ}
    (heven : n₁ + n₂ = 2 * M) : ℝ :=
  ((realSkewGram (confluentBasis ψ₁ ψ₂ n₁ n₂)).submatrix
    (finCongr heven.symm) (finCongr heven.symm)).pfaffian

/-- Block-form skew-symmetric matrix `[[Q, H], [-Hᵀ, Q̃]]` for two function families `ψ₁`, `ψ₂`,
repairing the printed bottom-left block sign `-H(v^{(i)}, u^{(j)})` on line 824 to
`+H(v^{(i)}, u^{(j)}) = -(Hᵀ)_{ij}`. -/
noncomputable def confluentSkewBlockMatrix (ψ₁ ψ₂ : ℕ → ℝ → ℝ) (n₁ n₂ : ℕ) :
    _root_.Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℝ :=
  Matrix.skewBlock (realSkewGram (fun i : Fin n₁ ↦ ψ₁ i))
    (_root_.Matrix.of fun (i : Fin n₁) (j : Fin n₂) ↦ realSkewInner (ψ₁ i) (ψ₂ j))
    (realSkewGram (fun j : Fin n₂ ↦ ψ₂ j))

/-- Equality of `confluentSkewBlockMatrix ψ₁ ψ₂ n₁ n₂` with `realSkewGram (confluentBasis ...)`
whenever `ψ₁`, `ψ₂` are integrable. -/
theorem confluentSkewBlockMatrix_eq_realSkewGram {ψ₁ ψ₂ : ℕ → ℝ → ℝ}
    (hψ₁ : ∀ i, Integrable (ψ₁ i)) (hψ₂ : ∀ j, Integrable (ψ₂ j)) (n₁ n₂ : ℕ) :
    confluentSkewBlockMatrix ψ₁ ψ₂ n₁ n₂ = realSkewGram (confluentBasis ψ₁ ψ₂ n₁ n₂) := by
  ext a b; refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) a <;>
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) b <;>
    simp [confluentSkewBlockMatrix, realSkewInner_swap (hψ₂ _) (hψ₁ _)]

/-- Block-Pfaffian evaluation of `confluentSkewZ`: `Z_{n₁,n₂} = Pf [[Q, H], [-Hᵀ, Q̃]]`. -/
theorem confluentSkewZ_eq_pfaffian_skewBlock {ψ₁ ψ₂ : ℕ → ℝ → ℝ}
    (hψ₁ : ∀ i, Integrable (ψ₁ i)) (hψ₂ : ∀ j, Integrable (ψ₂ j)) {n₁ n₂ M : ℕ}
    (heven : n₁ + n₂ = 2 * M) :
    confluentSkewZ ψ₁ ψ₂ n₁ n₂ heven =
      ((confluentSkewBlockMatrix ψ₁ ψ₂ n₁ n₂).submatrix
        (finCongr heven.symm) (finCongr heven.symm)).pfaffian := by
  rw [confluentSkewZ, confluentSkewBlockMatrix_eq_realSkewGram hψ₁ hψ₂]

/-- General confluent de Bruijn ordered-chamber integral identity. -/
theorem confluentSkewZ_eq_integral {ψ₁ ψ₂ : ℕ → ℝ → ℝ}
    (hψ₁ : ∀ i, Integrable (ψ₁ i)) (hψ₂ : ∀ j, Integrable (ψ₂ j)) {n₁ n₂ M : ℕ}
    (heven : n₁ + n₂ = 2 * M) :
    confluentSkewZ ψ₁ ψ₂ n₁ n₂ heven =
      ∫ x in NonIntersectingWalks.orderedChamber (2 * M),
        (_root_.Matrix.of fun i j : Fin (2 * M) ↦
          confluentBasis ψ₁ ψ₂ n₁ n₂ (finCongr heven.symm i) (x j)).det := by
  let φ : Fin (2 * M) → ℝ → ℝ := fun i ↦ confluentBasis ψ₁ ψ₂ n₁ n₂ (finCongr heven.symm i)
  have hφ : ∀ i, Integrable (φ i) := fun i ↦ integrable_confluentBasis hψ₁ hψ₂ n₁ n₂ _
  rw [setIntegral_orderedChamber_det_even hφ,
    PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian (isAlternating_realSkewGram hφ)]; rfl

/-- Brownian confluent 2-source partition function `Z_{n₁,n₂}(a₁, a₂; T)`. -/
noncomputable def brownianConfluentZ (a₁ a₂ T : ℝ) (n₁ n₂ : ℕ) {M : ℕ}
    (heven : n₁ + n₂ = 2 * M) : ℝ :=
  confluentSkewZ (brownianConfluentPsi a₁ T) (brownianConfluentPsi a₂ T) n₁ n₂ heven

/-- Confluent de Bruijn integral representation for `brownianConfluentZ`. -/
theorem brownianConfluentZ_eq_integral (a₁ a₂ : ℝ) {T : ℝ} (hT : 0 < T) (n₁ n₂ : ℕ) {M : ℕ}
    (heven : n₁ + n₂ = 2 * M) :
    brownianConfluentZ a₁ a₂ T n₁ n₂ heven =
      ∫ x in NonIntersectingWalks.orderedChamber (2 * M),
        (_root_.Matrix.of fun i j : Fin (2 * M) ↦
          brownianConfluentBasis a₁ a₂ T n₁ n₂ (finCongr heven.symm i) (x j)).det :=
  confluentSkewZ_eq_integral (integrable_brownianConfluentPsi a₁ hT)
    (integrable_brownianConfluentPsi a₂ hT) heven

/-- Positive non-vanishing witness for `brownianConfluentZ`: at `n₁ = 1, n₂ = 1`, `a₁ < a₂`,
and `0 < T`, `brownianConfluentZ a₁ a₂ T 1 1 rfl = brownianQ a₁ a₂ T > 0`. -/
theorem brownianConfluentZ_one_one_pos {a₁ a₂ T : ℝ} (hT : 0 < T) (ha : a₁ < a₂) :
    0 < brownianConfluentZ a₁ a₂ T 1 1 (M := 1) rfl := by
  have heq : brownianConfluentZ a₁ a₂ T 1 1 (M := 1) rfl = brownianQ a₁ a₂ T := by
    rw [brownianConfluentZ, confluentSkewZ, _root_.Matrix.pfaffian_fin_two]
    change realSkewInner (confluentBasis (brownianConfluentPsi a₁ T)
        (brownianConfluentPsi a₂ T) 1 1 (Fin.castAdd 1 0))
      (confluentBasis (brownianConfluentPsi a₁ T)
        (brownianConfluentPsi a₂ T) 1 1 (Fin.natAdd 1 0)) = _
    rw [confluentBasis_castAdd, confluentBasis_natAdd]
    have h0 (a : ℝ) : brownianConfluentPsi a T (0 : Fin 1) =
        fun x ↦ NonIntersectingWalks.brownianKernel a x T := by
      ext x; rw [brownianConfluentPsi_def, Fin.val_zero, pow_zero, one_mul]
    rw [h0 a₁, h0 a₂]; rfl
  rw [heq]; exact brownianQ_pos_of_lt hT ha

/-- Positive non-vanishing witness for `brownianConfluentZ` at `n₁ = 2, n₂ = 0`, `0 < T`. -/
theorem brownianConfluentZ_two_zero_pos (a₁ a₂ : ℝ) {T : ℝ} (hT : 0 < T) :
    0 < brownianConfluentZ a₁ a₂ T 2 0 (M := 1) rfl := by
  rw [brownianConfluentZ_eq_integral a₁ a₂ hT 2 0 (M := 1) rfl]
  let f : Fin (2 * 1) → ℝ → ℝ := fun i ↦ brownianConfluentBasis a₁ a₂ T 2 0 (finCongr rfl i)
  have hf : ∀ i, Integrable (f i) := fun i ↦ integrable_confluentBasis
    (integrable_brownianConfluentPsi a₁ hT) (integrable_brownianConfluentPsi a₂ hT) 2 0 _
  let g : (Fin 2 → ℝ) → ℝ := fun x ↦ (_root_.Matrix.of fun i j : Fin 2 ↦ f i (x j)).det
  have hpos : ∀ x ∈ NonIntersectingWalks.orderedChamber 2, 0 < g x := fun x hx ↦ by
    have h0 (y : ℝ) : f 0 y = NonIntersectingWalks.brownianKernel a₁ y T := by
      change brownianConfluentBasis a₁ a₂ T 2 0 (Fin.castAdd 0 0) y = _
      rw [brownianConfluentBasis_castAdd, Fin.val_zero, pow_zero, one_mul]
    have h1 (y : ℝ) : f 1 y = y * NonIntersectingWalks.brownianKernel a₁ y T := by
      change brownianConfluentBasis a₁ a₂ T 2 0 (Fin.castAdd 0 1) y = _
      rw [brownianConfluentBasis_castAdd, Fin.val_one, pow_one]
    dsimp only [g]; rw [_root_.Matrix.det_fin_two]; simp only [_root_.Matrix.of_apply, h0, h1]
    rw [show NonIntersectingWalks.brownianKernel a₁ (x 0) T * (x 1 *
        NonIntersectingWalks.brownianKernel a₁ (x 1) T) - NonIntersectingWalks.brownianKernel a₁
        (x 1) T * (x 0 * NonIntersectingWalks.brownianKernel a₁ (x 0) T) =
      (x 1 - x 0) * NonIntersectingWalks.brownianKernel a₁ (x 0) T *
        NonIntersectingWalks.brownianKernel a₁ (x 1) T by ring]
    exact mul_pos (mul_pos (sub_pos.mpr (hx (by decide : (0 : Fin 2) < 1)))
      (NonIntersectingWalks.brownianKernel_pos _ _ hT))
      (NonIntersectingWalks.brownianKernel_pos _ _ hT)
  have hopen : IsOpen (NonIntersectingWalks.orderedChamber 2) := by
    rw [show NonIntersectingWalks.orderedChamber 2 = {x : Fin 2 → ℝ | x 0 < x 1} by
      ext x; exact ⟨fun h ↦ h (by decide),
        fun h i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩]
    exact isOpen_lt (continuous_apply 0) (continuous_apply 1)
  have hnonneg : ∀ᵐ x ∂volume.restrict (NonIntersectingWalks.orderedChamber 2), 0 ≤ g x :=
    (ae_restrict_iff' (measurableSet_orderedChamber_local 2)).mpr
      (Eventually.of_forall fun x hx ↦ (hpos x hx).le)
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg
      (integrable_det_of_integrable hf).integrableOn,
    Set.inter_eq_right.mpr fun x hx ↦ (hpos x hx).ne']
  exact hopen.measure_pos volume
    ⟨![0, 1], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Counterexample to the printed sign `-H(v^{(i)}, u^{(j)})` on line 824 of
`stembridge_Mar29.tex`. -/
theorem confluentSkewZ_printed_block_counterexample :
    let ψ₁ := brownianConfluentPsi 0 1
    let ψ₂ := brownianConfluentPsi 1 1
    let MPrinted : _root_.Matrix (Fin 2) (Fin 2) ℝ :=
      _root_.Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 1 then realSkewInner (ψ₁ 0) (ψ₂ 0)
        else if i = 1 ∧ j = 0 then -realSkewInner (ψ₂ 0) (ψ₁ 0) else 0
    MPrinted 0 1 = brownianQ 0 1 1 ∧ MPrinted 1 0 = brownianQ 0 1 1 ∧
      MPrintedᵀ ≠ -MPrinted := by
  intro ψ₁ ψ₂ MPrinted
  have hq0 : realSkewInner (ψ₁ 0) (ψ₂ 0) = brownianQ 0 1 1 := by
    have h (a : ℝ) :
        brownianConfluentPsi a 1 0 = fun x ↦ NonIntersectingWalks.brownianKernel a x 1 := by
      ext x; rw [brownianConfluentPsi_def, pow_zero, one_mul]
    change realSkewInner (brownianConfluentPsi 0 1 0) (brownianConfluentPsi 1 1 0) = _
    rw [h 0, h 1]; rfl
  have hq1 : -realSkewInner (ψ₂ 0) (ψ₁ 0) = brownianQ 0 1 1 := by
    rw [realSkewInner_swap (integrable_brownianConfluentPsi 1 zero_lt_one 0)
      (integrable_brownianConfluentPsi 0 zero_lt_one 0), neg_neg, hq0]
  have h01 : MPrinted 0 1 = brownianQ 0 1 1 := by simp [MPrinted, hq0]
  have h10 : MPrinted 1 0 = brownianQ 0 1 1 := by simp [MPrinted, hq1]
  have hpos : 0 < brownianQ 0 1 1 := brownianQ_pos_of_lt zero_lt_one zero_lt_one
  refine ⟨h01, h10, fun h ↦ ?_⟩
  have h1 := congrFun (congrFun h 0) 1
  simp only [_root_.Matrix.transpose_apply, _root_.Matrix.neg_apply, h10, h01] at h1; linarith

/-! ### 3. Multiple Skew-Orthogonal Functions (Proposition 4.4) -/

/-- Multiple skew-orthogonal function `R_{n₁,n₂}(x)` when `n₁ + n₂ = 2 * M + 1` is odd
(Proposition 4.4, lines 841–868). -/
noncomputable def multiSkewR (ψ₁ ψ₂ : ℕ → ℝ → ℝ) (n₁ n₂ : ℕ) {M : ℕ}
    (hodd : n₁ + n₂ = 2 * M + 1) (x : ℝ) : ℝ :=
  (skewEvalMatrix (fun i : Fin (2 * M + 1) ↦
    confluentBasis ψ₁ ψ₂ n₁ n₂ (finCongr hodd.symm i)) x).pfaffian

/-- Multiple skew-orthogonal function `R_{n₁+1,n₂}(x)` skipping index `n₁ - 1` of `ψ₁` and
appending `ψ₁ n₁` (Proposition 4.4, lines 869–883; requires `1 ≤ n₁`). -/
noncomputable def multiSkewRStep1 (ψ₁ ψ₂ : ℕ → ℝ → ℝ) (n₁ n₂ : ℕ) {M : ℕ}
    (hodd : n₁ + n₂ = 2 * M + 1) (x : ℝ) : ℝ :=
  (skewEvalMatrix (fun i : Fin (2 * M + 1) ↦
    confluentBasis (fun k ↦ if k < n₁ - 1 then ψ₁ k else ψ₁ (k + 1)) ψ₂
      n₁ n₂ (finCongr hodd.symm i)) x).pfaffian

/-- Multiple skew-orthogonal function `R_{n₁,n₂+1}(x)` skipping index `n₂ - 1` of `ψ₂` and
appending `ψ₂ n₂` (Proposition 4.4, lines 884–906; requires `1 ≤ n₂`). -/
noncomputable def multiSkewRStep2 (ψ₁ ψ₂ : ℕ → ℝ → ℝ) (n₁ n₂ : ℕ) {M : ℕ}
    (hodd : n₁ + n₂ = 2 * M + 1) (x : ℝ) : ℝ :=
  (skewEvalMatrix (fun i : Fin (2 * M + 1) ↦
    confluentBasis ψ₁ (fun k ↦ if k < n₂ - 1 then ψ₂ k else ψ₂ (k + 1))
      n₁ n₂ (finCongr hodd.symm i)) x).pfaffian

private lemma integrable_skewEval_confluent {f₁ f₂ : ℕ → ℝ → ℝ}
    (hf₁ : ∀ i, Integrable (f₁ i)) (hf₂ : ∀ j, Integrable (f₂ j))
    {n₁ n₂ M : ℕ} (hodd : n₁ + n₂ = 2 * M + 1) :
    Integrable fun x ↦ (skewEvalMatrix (fun i : Fin (2 * M + 1) ↦
      confluentBasis f₁ f₂ n₁ n₂ (finCongr hodd.symm i)) x).pfaffian := by
  have hφ : ∀ i : Fin (2 * M + 1),
      Integrable (confluentBasis f₁ f₂ n₁ n₂ (finCongr hodd.symm i)) :=
    fun i ↦ integrable_confluentBasis hf₁ hf₂ n₁ n₂ _
  simp_rw [pfaffian_skewEvalMatrix_eq_sum hφ]
  exact integrable_finsetSum univ fun k _ ↦ (hφ k).const_mul _

/-- Integrability of `multiSkewR ψ₁ ψ₂ n₁ n₂ hodd`. -/
theorem integrable_multiSkewR {ψ₁ ψ₂ : ℕ → ℝ → ℝ}
    (hψ₁ : ∀ i, Integrable (ψ₁ i)) (hψ₂ : ∀ j, Integrable (ψ₂ j))
    {n₁ n₂ M : ℕ} (hodd : n₁ + n₂ = 2 * M + 1) :
    Integrable (multiSkewR ψ₁ ψ₂ n₁ n₂ hodd) :=
  integrable_skewEval_confluent hψ₁ hψ₂ hodd

/-- Integrability of `multiSkewRStep1 ψ₁ ψ₂ n₁ n₂ hodd`. -/
theorem integrable_multiSkewRStep1 {ψ₁ ψ₂ : ℕ → ℝ → ℝ}
    (hψ₁ : ∀ i, Integrable (ψ₁ i)) (hψ₂ : ∀ j, Integrable (ψ₂ j))
    {n₁ n₂ M : ℕ} (hodd : n₁ + n₂ = 2 * M + 1) :
    Integrable (multiSkewRStep1 ψ₁ ψ₂ n₁ n₂ hodd) :=
  integrable_skewEval_confluent (fun k ↦ by split_ifs <;> exact hψ₁ _) hψ₂ hodd

/-- Integrability of `multiSkewRStep2 ψ₁ ψ₂ n₁ n₂ hodd`. -/
theorem integrable_multiSkewRStep2 {ψ₁ ψ₂ : ℕ → ℝ → ℝ}
    (hψ₁ : ∀ i, Integrable (ψ₁ i)) (hψ₂ : ∀ j, Integrable (ψ₂ j))
    {n₁ n₂ M : ℕ} (hodd : n₁ + n₂ = 2 * M + 1) :
    Integrable (multiSkewRStep2 ψ₁ ψ₂ n₁ n₂ hodd) :=
  integrable_skewEval_confluent hψ₁ (fun k ↦ by split_ifs <;> exact hψ₂ _) hodd

private lemma realSkewInner_skewEval_confluent_zero {f₁ f₂ : ℕ → ℝ → ℝ}
    (hf₁ : ∀ i, Integrable (f₁ i)) (hf₂ : ∀ j, Integrable (f₂ j))
    {n₁ n₂ M : ℕ} (hodd : n₁ + n₂ = 2 * M + 1)
    {g : ℝ → ℝ} (hg : Integrable g) (i₀ : Fin (2 * M + 1))
    (heq : confluentBasis f₁ f₂ n₁ n₂ (finCongr hodd.symm i₀) = g) :
    realSkewInner (fun x ↦ (skewEvalMatrix (fun i : Fin (2 * M + 1) ↦
      confluentBasis f₁ f₂ n₁ n₂ (finCongr hodd.symm i)) x).pfaffian) g = 0 := by
  let φ : Fin (2 * M + 1) → ℝ → ℝ :=
    fun i ↦ confluentBasis f₁ f₂ n₁ n₂ (finCongr hodd.symm i)
  have hφ : ∀ i, Integrable (φ i) := fun i ↦ integrable_confluentBasis hf₁ hf₂ n₁ n₂ _
  rw [realSkewInner_pfaffian_skewEvalMatrix hφ hg,
    ← PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian
      ((isAlternating_realSkewGram (integrable_snocFn hφ hg)).submatrix
        (finCongr (by omega : 2 * (M + 1) = (2 * M + 1) + 1)))]
  exact pfaffian_realSkewGram_snocFn_eq_zero hφ hg i₀ heq

private lemma realSkewInner_skewEval_confluent_insert {f₁ f₂ : ℕ → ℝ → ℝ}
    (hf₁ : ∀ i, Integrable (f₁ i)) (hf₂ : ∀ j, Integrable (f₂ j))
    {n₁ n₂ M : ℕ} (hodd : n₁ + n₂ = 2 * M + 1)
    {g : ℝ → ℝ} (hg : Integrable g) (k : Fin (2 * (M + 1)))
    {m₁ m₂ : ℕ} (hev : m₁ + m₂ = 2 * (M + 1)) {ψ₁ ψ₂ : ℕ → ℝ → ℝ}
    (hψ₁ : ∀ i, Integrable (ψ₁ i)) (hψ₂ : ∀ j, Integrable (ψ₂ j))
    (hk : confluentBasis ψ₁ ψ₂ m₁ m₂ (finCongr hev.symm k) = g)
    (hrest : ∀ r : Fin (2 * M + 1),
      confluentBasis ψ₁ ψ₂ m₁ m₂ (finCongr hev.symm (k.succAbove r)) =
        confluentBasis f₁ f₂ n₁ n₂ (finCongr hodd.symm r)) :
    realSkewInner (fun x ↦ (skewEvalMatrix (fun i : Fin (2 * M + 1) ↦
      confluentBasis f₁ f₂ n₁ n₂ (finCongr hodd.symm i)) x).pfaffian) g =
      (-1 : ℝ) ^ (2 * M + 1 - (k : ℕ)) * confluentSkewZ ψ₁ ψ₂ m₁ m₂ (M := M + 1) hev := by
  let φ : Fin (2 * M + 1) → ℝ → ℝ := fun i ↦ confluentBasis f₁ f₂ n₁ n₂ (finCongr hodd.symm i)
  let ψ : Fin (2 * (M + 1)) → ℝ → ℝ := fun i ↦ confluentBasis ψ₁ ψ₂ m₁ m₂ (finCongr hev.symm i)
  have hφ : ∀ i, Integrable (φ i) := fun i ↦ integrable_confluentBasis hf₁ hf₂ n₁ n₂ _
  have hψ : ∀ i, Integrable (ψ i) := fun i ↦ integrable_confluentBasis hψ₁ hψ₂ m₁ m₂ _
  rw [realSkewInner_pfaffian_skewEvalMatrix hφ hg,
    ← PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian
      ((isAlternating_realSkewGram (integrable_snocFn hφ hg)).submatrix
        (finCongr (by omega : 2 * (M + 1) = (2 * M + 1) + 1))),
    pfaffian_snocFn_insertAt hφ hg k hψ hk hrest, confluentSkewZ,
    ← PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian
      ((isAlternating_realSkewGram (integrable_confluentBasis hψ₁ hψ₂ m₁ m₂)).submatrix
        (finCongr hev.symm))]; congr 1

/-- **Proposition 4.4 (first source, `R_{n₁,n₂}`)**: for `j ≤ n₁`,
`⟨R_{n₁,n₂}, ψ₁ j⟩_ℝ = (-1) ^ n₂ * Z_{n₁+1,n₂} * δ_{j,n₁}` (repairing line 910). -/
theorem realSkewInner_multiSkewR_psi₁ {ψ₁ ψ₂ : ℕ → ℝ → ℝ}
    (hψ₁ : ∀ i, Integrable (ψ₁ i)) (hψ₂ : ∀ j, Integrable (ψ₂ j))
    {n₁ n₂ M : ℕ} (hodd : n₁ + n₂ = 2 * M + 1) {j : ℕ} (hj : j ≤ n₁) :
    realSkewInner (multiSkewR ψ₁ ψ₂ n₁ n₂ hodd) (ψ₁ j) =
      if j = n₁ then (-1 : ℝ) ^ n₂ * confluentSkewZ ψ₁ ψ₂ (n₁ + 1) n₂ (M := M + 1) (by omega)
      else 0 := by
  rcases Nat.lt_or_eq_of_le hj with hlt | hjeq
  · rw [ite_eq_right hlt.ne]
    exact realSkewInner_skewEval_confluent_zero hψ₁ hψ₂ hodd (hψ₁ j) ⟨j, by omega⟩
      (confluentBasis_finCongr_lt hodd hlt)
  · rw [hjeq, ite_eq_left rfl]; have hev : n₁ + 1 + n₂ = 2 * (M + 1) := by omega
    let k : Fin (2 * (M + 1)) := ⟨n₁, by omega⟩
    have hpf := realSkewInner_skewEval_confluent_insert hψ₁ hψ₂ hodd (hψ₁ n₁) k hev hψ₁ hψ₂
      (confluentBasis_finCongr_lt hev (by simp [k]))
      (fun r ↦ by
        by_cases hr : (r : ℕ) < n₁
        · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simpa [k] using hr)),
            confluentBasis_finCongr_lt hev (by simp; omega), confluentBasis_finCongr_lt hodd hr,
            Fin.val_castSucc]
        · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp [k]; omega)),
            confluentBasis_finCongr_ge hev (by simp; omega),
            confluentBasis_finCongr_ge hodd (by omega),
            show (r.succ : ℕ) - (n₁ + 1) = (r : ℕ) - n₁ by simp])
    rwa [show 2 * M + 1 - (k : ℕ) = n₂ by simp [k]; omega] at hpf

/-- **Proposition 4.4 (second source, `R_{n₁,n₂}`)**: for `j ≤ n₂`,
`⟨R_{n₁,n₂}, ψ₂ j⟩_ℝ = Z_{n₁,n₂+1} * δ_{j,n₂}`. -/
theorem realSkewInner_multiSkewR_psi₂ {ψ₁ ψ₂ : ℕ → ℝ → ℝ}
    (hψ₁ : ∀ i, Integrable (ψ₁ i)) (hψ₂ : ∀ j, Integrable (ψ₂ j))
    {n₁ n₂ M : ℕ} (hodd : n₁ + n₂ = 2 * M + 1) {j : ℕ} (hj : j ≤ n₂) :
    realSkewInner (multiSkewR ψ₁ ψ₂ n₁ n₂ hodd) (ψ₂ j) =
      if j = n₂ then confluentSkewZ ψ₁ ψ₂ n₁ (n₂ + 1) (M := M + 1) (by omega) else 0 := by
  rcases Nat.lt_or_eq_of_le hj with hlt | hjeq
  · rw [ite_eq_right hlt.ne]
    exact realSkewInner_skewEval_confluent_zero hψ₁ hψ₂ hodd (hψ₂ j) ⟨n₁ + j, by omega⟩ (by
      rw [confluentBasis_finCongr_ge hodd (by simp), Nat.add_sub_cancel_left])
  · rw [hjeq, ite_eq_left rfl]; have hev : n₁ + (n₂ + 1) = 2 * (M + 1) := by omega
    let k : Fin (2 * (M + 1)) := Fin.last (2 * M + 1)
    have hpf := realSkewInner_skewEval_confluent_insert hψ₁ hψ₂ hodd (hψ₂ n₂) k hev hψ₁ hψ₂
      (by rw [confluentBasis_finCongr_ge hev (by simp [k]; omega),
          show (k : ℕ) - n₁ = n₂ by simp [k]; omega])
      (fun r ↦ by
        rw [Fin.succAbove_of_castSucc_lt k r (Fin.lt_def.mpr (by simpa [k] using r.isLt))]
        by_cases hr : (r : ℕ) < n₁
        · rw [confluentBasis_finCongr_lt hev (by simp [hr]), confluentBasis_finCongr_lt hodd hr,
            Fin.val_castSucc]
        · rw [confluentBasis_finCongr_ge hev (by simp; omega),
            confluentBasis_finCongr_ge hodd (by omega), Fin.val_castSucc])
    rwa [show 2 * M + 1 - (k : ℕ) = 0 by simp [k], pow_zero, one_mul] at hpf

/-- **Proposition 4.4 (first source, `R_{n₁+1,n₂}`)**: for `1 ≤ n₁` and `j ≤ n₁`,
`⟨R_{n₁+1,n₂}, ψ₁ j⟩_ℝ = (-1) ^ (n₂ + 1) * Z_{n₁+1,n₂} * δ_{j,n₁-1}` (repairing line 911). -/
theorem realSkewInner_multiSkewRStep1_psi₁ {ψ₁ ψ₂ : ℕ → ℝ → ℝ}
    (hψ₁ : ∀ i, Integrable (ψ₁ i)) (hψ₂ : ∀ j, Integrable (ψ₂ j))
    {n₁ n₂ M : ℕ} (hn₁ : 1 ≤ n₁) (hodd : n₁ + n₂ = 2 * M + 1) {j : ℕ} (hj : j ≤ n₁) :
    realSkewInner (multiSkewRStep1 ψ₁ ψ₂ n₁ n₂ hodd) (ψ₁ j) =
      if j = n₁ - 1 then
        (-1 : ℝ) ^ (n₂ + 1) * confluentSkewZ ψ₁ ψ₂ (n₁ + 1) n₂ (M := M + 1) (by omega)
      else 0 := by
  let skip1 : ℕ → ℝ → ℝ := fun k ↦ if k < n₁ - 1 then ψ₁ k else ψ₁ (k + 1)
  have hskip1 : ∀ k, Integrable (skip1 k) := fun k ↦ by dsimp [skip1]; split_ifs <;> exact hψ₁ _
  by_cases hj_eq : j = n₁ - 1
  · rw [hj_eq, ite_eq_left rfl]; have hev : n₁ + 1 + n₂ = 2 * (M + 1) := by omega
    let k : Fin (2 * (M + 1)) := ⟨n₁ - 1, by omega⟩
    have hpf := realSkewInner_skewEval_confluent_insert hskip1 hψ₂ hodd (hψ₁ (n₁ - 1)) k hev
      hψ₁ hψ₂ (confluentBasis_finCongr_lt hev (by simp [k]))
      (fun r ↦ by
        by_cases hr1 : (r : ℕ) < n₁ - 1
        · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simpa [k] using hr1)),
            confluentBasis_finCongr_lt hev (by simp; omega),
            confluentBasis_finCongr_lt hodd (by omega), Fin.val_castSucc]
          dsimp [skip1]; rw [ite_eq_left hr1]
        · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp [k]; omega))]
          by_cases hr2 : (r : ℕ) < n₁
          · rw [confluentBasis_finCongr_lt hev (by simp; omega),
              confluentBasis_finCongr_lt hodd hr2]
            dsimp [skip1]; rw [ite_eq_right hr1]
          · rw [confluentBasis_finCongr_ge hev (by simp; omega),
              confluentBasis_finCongr_ge hodd (by omega),
              show (r.succ : ℕ) - (n₁ + 1) = (r : ℕ) - n₁ by simp])
    rwa [show 2 * M + 1 - (k : ℕ) = n₂ + 1 by simp [k]; omega] at hpf
  · rw [ite_eq_right hj_eq]
    rcases Nat.lt_or_eq_of_le hj with hlt | hjeq
    · exact realSkewInner_skewEval_confluent_zero hskip1 hψ₂ hodd (hψ₁ j) ⟨j, by omega⟩ (by
        rw [confluentBasis_finCongr_lt hodd hlt]; dsimp [skip1]; rw [ite_eq_left (by omega)])
    · rw [hjeq]; exact realSkewInner_skewEval_confluent_zero hskip1 hψ₂ hodd (hψ₁ n₁)
        ⟨n₁ - 1, by omega⟩ (by
        rw [confluentBasis_finCongr_lt hodd (by simp; omega)]
        dsimp [skip1]; rw [ite_eq_right (lt_irrefl _), show n₁ - 1 + 1 = n₁ by omega])

/-- **Proposition 4.4 (second source orthogonality for `R_{n₁+1,n₂}`)**: for `j < n₂`,
`⟨R_{n₁+1,n₂}, ψ₂ j⟩_ℝ = 0`. -/
theorem realSkewInner_multiSkewRStep1_psi₂ {ψ₁ ψ₂ : ℕ → ℝ → ℝ}
    (hψ₁ : ∀ i, Integrable (ψ₁ i)) (hψ₂ : ∀ j, Integrable (ψ₂ j))
    {n₁ n₂ M : ℕ} (hodd : n₁ + n₂ = 2 * M + 1) {j : ℕ} (hj : j < n₂) :
    realSkewInner (multiSkewRStep1 ψ₁ ψ₂ n₁ n₂ hodd) (ψ₂ j) = 0 :=
  realSkewInner_skewEval_confluent_zero (fun k ↦ by split_ifs <;> exact hψ₁ _) hψ₂ hodd
    (hψ₂ j) ⟨n₁ + j, by omega⟩ (by
      rw [confluentBasis_finCongr_ge hodd (by simp), Nat.add_sub_cancel_left])

/-- **Proposition 4.4 (second source, `R_{n₁,n₂+1}`)**: for `1 ≤ n₂` and `j ≤ n₂`,
`⟨R_{n₁,n₂+1}, ψ₂ j⟩_ℝ = -Z_{n₁,n₂+1} * δ_{j,n₂-1}` (repairing line 911). -/
theorem realSkewInner_multiSkewRStep2_psi₂ {ψ₁ ψ₂ : ℕ → ℝ → ℝ}
    (hψ₁ : ∀ i, Integrable (ψ₁ i)) (hψ₂ : ∀ j, Integrable (ψ₂ j))
    {n₁ n₂ M : ℕ} (hn₂ : 1 ≤ n₂) (hodd : n₁ + n₂ = 2 * M + 1) {j : ℕ} (hj : j ≤ n₂) :
    realSkewInner (multiSkewRStep2 ψ₁ ψ₂ n₁ n₂ hodd) (ψ₂ j) =
      if j = n₂ - 1 then -confluentSkewZ ψ₁ ψ₂ n₁ (n₂ + 1) (M := M + 1) (by omega) else 0 := by
  let skip2 : ℕ → ℝ → ℝ := fun k ↦ if k < n₂ - 1 then ψ₂ k else ψ₂ (k + 1)
  have hskip2 : ∀ k, Integrable (skip2 k) := fun k ↦ by dsimp [skip2]; split_ifs <;> exact hψ₂ _
  by_cases hj_eq : j = n₂ - 1
  · rw [hj_eq, ite_eq_left rfl]; have hev : n₁ + (n₂ + 1) = 2 * (M + 1) := by omega
    let k : Fin (2 * (M + 1)) := ⟨n₁ + (n₂ - 1), by omega⟩
    have hpf := realSkewInner_skewEval_confluent_insert hψ₁ hskip2 hodd (hψ₂ (n₂ - 1)) k hev
      hψ₁ hψ₂ (by rw [confluentBasis_finCongr_ge hev (by simp [k]),
        show (k : ℕ) - n₁ = n₂ - 1 by simp [k]])
      (fun r ↦ by
        by_cases hr1 : (r : ℕ) < n₁
        · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp [k]; omega)),
            confluentBasis_finCongr_lt hev (by simp [hr1]), confluentBasis_finCongr_lt hodd hr1,
            Fin.val_castSucc]
        · by_cases hr2 : (r : ℕ) < n₁ + (n₂ - 1)
          · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simpa [k] using hr2)),
              confluentBasis_finCongr_ge hev (by simp; omega),
              confluentBasis_finCongr_ge hodd (by omega), Fin.val_castSucc]
            dsimp [skip2]; rw [ite_eq_left (by omega)]
          · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp [k]; omega)),
              confluentBasis_finCongr_ge hev (by simp; omega),
              confluentBasis_finCongr_ge hodd (by omega),
              show (r.succ : ℕ) - n₁ = (r : ℕ) - n₁ + 1 by simp; omega]
            dsimp [skip2]; rw [ite_eq_right (by omega)])
    rwa [show 2 * M + 1 - (k : ℕ) = 1 by simp [k]; omega, pow_one, neg_one_mul] at hpf
  · rw [ite_eq_right hj_eq]
    rcases Nat.lt_or_eq_of_le hj with hlt | hjeq
    · exact realSkewInner_skewEval_confluent_zero hψ₁ hskip2 hodd (hψ₂ j) ⟨n₁ + j, by omega⟩ (by
        rw [confluentBasis_finCongr_ge hodd (by simp), Nat.add_sub_cancel_left]
        dsimp [skip2]; rw [ite_eq_left (by omega)])
    · rw [hjeq]; exact realSkewInner_skewEval_confluent_zero hψ₁ hskip2 hodd (hψ₂ n₂)
        ⟨n₁ + (n₂ - 1), by omega⟩ (by
          rw [confluentBasis_finCongr_ge hodd (by simp), Nat.add_sub_cancel_left]
          dsimp [skip2]; rw [ite_eq_right (lt_irrefl _), show n₂ - 1 + 1 = n₂ by omega])

/-- **Proposition 4.4 (first source orthogonality for `R_{n₁,n₂+1}`)**: for `j < n₁`,
`⟨R_{n₁,n₂+1}, ψ₁ j⟩_ℝ = 0`. -/
theorem realSkewInner_multiSkewRStep2_psi₁ {ψ₁ ψ₂ : ℕ → ℝ → ℝ}
    (hψ₁ : ∀ i, Integrable (ψ₁ i)) (hψ₂ : ∀ j, Integrable (ψ₂ j))
    {n₁ n₂ M : ℕ} (hodd : n₁ + n₂ = 2 * M + 1) {j : ℕ} (hj : j < n₁) :
    realSkewInner (multiSkewRStep2 ψ₁ ψ₂ n₁ n₂ hodd) (ψ₁ j) = 0 :=
  realSkewInner_skewEval_confluent_zero hψ₁ (fun k ↦ by split_ifs <;> exact hψ₂ _) hodd
    (hψ₁ j) ⟨j, by omega⟩ (confluentBasis_finCongr_lt hodd hj)

private lemma brownian_symm_psi (a T : ℝ) (j : ℕ) :
    (fun y ↦ y ^ j * NonIntersectingWalks.brownianKernel y a T) = brownianConfluentPsi a T j := by
  ext y; rw [NonIntersectingWalks.brownianKernel_symm, brownianConfluentPsi_def]

/-- Brownian specialization of Proposition 4.4 for `R_{n₁,n₂}` against `y ^ j * p(y, a₁; T)`. -/
theorem brownianMultiSkewR_psi₁ (a₁ a₂ : ℝ) {T : ℝ} (hT : 0 < T)
    {n₁ n₂ M : ℕ} (hodd : n₁ + n₂ = 2 * M + 1) {j : ℕ} (hj : j ≤ n₁) :
    realSkewInner (multiSkewR (brownianConfluentPsi a₁ T) (brownianConfluentPsi a₂ T)
        n₁ n₂ hodd) (fun y ↦ y ^ j * NonIntersectingWalks.brownianKernel y a₁ T) =
      if j = n₁ then
        (-1 : ℝ) ^ n₂ * brownianConfluentZ a₁ a₂ T (n₁ + 1) n₂ (M := M + 1) (by omega)
      else 0 := by
  rw [brownian_symm_psi]; exact realSkewInner_multiSkewR_psi₁
    (integrable_brownianConfluentPsi a₁ hT) (integrable_brownianConfluentPsi a₂ hT) hodd hj

/-- Brownian specialization of Proposition 4.4 for `R_{n₁,n₂}` against `y ^ j * p(y, a₂; T)`. -/
theorem brownianMultiSkewR_psi₂ (a₁ a₂ : ℝ) {T : ℝ} (hT : 0 < T)
    {n₁ n₂ M : ℕ} (hodd : n₁ + n₂ = 2 * M + 1) {j : ℕ} (hj : j ≤ n₂) :
    realSkewInner (multiSkewR (brownianConfluentPsi a₁ T) (brownianConfluentPsi a₂ T)
        n₁ n₂ hodd) (fun y ↦ y ^ j * NonIntersectingWalks.brownianKernel y a₂ T) =
      if j = n₂ then brownianConfluentZ a₁ a₂ T n₁ (n₂ + 1) (M := M + 1) (by omega) else 0 := by
  rw [brownian_symm_psi]; exact realSkewInner_multiSkewR_psi₂
    (integrable_brownianConfluentPsi a₁ hT) (integrable_brownianConfluentPsi a₂ hT) hodd hj

/-- Brownian specialization of Proposition 4.4 for `R_{n₁+1,n₂}` against `y ^ j * p(y, a₁; T)`.
-/
theorem brownianMultiSkewRStep1_psi₁ (a₁ a₂ : ℝ) {T : ℝ} (hT : 0 < T)
    {n₁ n₂ M : ℕ} (hn₁ : 1 ≤ n₁) (hodd : n₁ + n₂ = 2 * M + 1) {j : ℕ} (hj : j ≤ n₁) :
    realSkewInner (multiSkewRStep1 (brownianConfluentPsi a₁ T) (brownianConfluentPsi a₂ T)
        n₁ n₂ hodd) (fun y ↦ y ^ j * NonIntersectingWalks.brownianKernel y a₁ T) =
      if j = n₁ - 1 then
        (-1 : ℝ) ^ (n₂ + 1) * brownianConfluentZ a₁ a₂ T (n₁ + 1) n₂ (M := M + 1) (by omega)
      else 0 := by
  rw [brownian_symm_psi]; exact realSkewInner_multiSkewRStep1_psi₁
    (integrable_brownianConfluentPsi a₁ hT) (integrable_brownianConfluentPsi a₂ hT) hn₁ hodd hj

/-- Brownian specialization of Proposition 4.4 for `R_{n₁,n₂+1}` against `y ^ j * p(y, a₂; T)`.
-/
theorem brownianMultiSkewRStep2_psi₂ (a₁ a₂ : ℝ) {T : ℝ} (hT : 0 < T)
    {n₁ n₂ M : ℕ} (hn₂ : 1 ≤ n₂) (hodd : n₁ + n₂ = 2 * M + 1) {j : ℕ} (hj : j ≤ n₂) :
    realSkewInner (multiSkewRStep2 (brownianConfluentPsi a₁ T) (brownianConfluentPsi a₂ T)
        n₁ n₂ hodd) (fun y ↦ y ^ j * NonIntersectingWalks.brownianKernel y a₂ T) =
      if j = n₂ - 1 then -brownianConfluentZ a₁ a₂ T n₁ (n₂ + 1) (M := M + 1) (by omega)
      else 0 := by
  rw [brownian_symm_psi]; exact realSkewInner_multiSkewRStep2_psi₂
    (integrable_brownianConfluentPsi a₁ hT) (integrable_brownianConfluentPsi a₂ hT) hn₂ hodd hj

/-- Counterexample to the printed `(-1)^n₂`-less line 910 relation: at `n₁ = 0, n₂ = 1`,
`a₁ = 0, a₂ = 1, T = 1`, `⟨R_{0,1}, p(·, 0; 1)⟩_ℝ = -Z_{1,1} < 0 < Z_{1,1}`. -/
theorem multiSkewR_printed_sign_counterexample :
    realSkewInner (multiSkewR (brownianConfluentPsi 0 1) (brownianConfluentPsi 1 1)
        0 1 (M := 0) rfl) (fun y ↦ y ^ 0 * NonIntersectingWalks.brownianKernel y 0 1) =
      -brownianConfluentZ 0 1 1 1 1 (M := 1) rfl ∧
    0 < brownianConfluentZ 0 1 1 1 1 (M := 1) rfl ∧
    realSkewInner (multiSkewR (brownianConfluentPsi 0 1) (brownianConfluentPsi 1 1)
        0 1 (M := 0) rfl) (fun y ↦ y ^ 0 * NonIntersectingWalks.brownianKernel y 0 1) ≠
      brownianConfluentZ 0 1 1 1 1 (M := 1) rfl := by
  have hval := brownianMultiSkewR_psi₁ 0 1 zero_lt_one (n₁ := 0) (n₂ := 1) (M := 0) rfl
    (j := 0) le_rfl
  simp only [↓reduceIte, pow_one, neg_one_mul] at hval
  have hpos := brownianConfluentZ_one_one_pos zero_lt_one zero_lt_one
  refine ⟨hval, hpos, ne_of_lt ?_⟩; rw [hval]; linarith

/-- Counterexample to the printed sign on line 911: at `n₁ = 1, n₂ = 0`, `a₁ = 0, a₂ = 1, T = 1`,
`⟨R_{2,0}, p(·, 0; 1)⟩_ℝ = -Z_{2,0} < 0 < Z_{2,0}`. -/
theorem multiSkewRStep1_printed_sign_counterexample :
    realSkewInner (multiSkewRStep1 (brownianConfluentPsi 0 1) (brownianConfluentPsi 1 1)
        1 0 (M := 0) rfl) (fun y ↦ y ^ 0 * NonIntersectingWalks.brownianKernel y 0 1) =
      -brownianConfluentZ 0 1 1 2 0 (M := 1) rfl ∧
    0 < brownianConfluentZ 0 1 1 2 0 (M := 1) rfl ∧
    realSkewInner (multiSkewRStep1 (brownianConfluentPsi 0 1) (brownianConfluentPsi 1 1)
        1 0 (M := 0) rfl) (fun y ↦ y ^ 0 * NonIntersectingWalks.brownianKernel y 0 1) ≠
      brownianConfluentZ 0 1 1 2 0 (M := 1) rfl := by
  have hval := brownianMultiSkewRStep1_psi₁ 0 1 zero_lt_one (n₁ := 1) (n₂ := 0) (M := 0)
    le_rfl rfl (j := 0) (by omega)
  simp only [Nat.sub_self, ↓reduceIte, zero_add, pow_one, neg_one_mul] at hval
  have hpos := brownianConfluentZ_two_zero_pos 0 1 zero_lt_one
  refine ⟨hval, hpos, ne_of_lt ?_⟩; rw [hval]; linarith

/-! ### 4. Multiple Partial-Skew-Orthogonal Functions (Proposition 4.5) -/

/-- Bordered top-left `(2M + 3) × (2M + 3)` matrix for `R̃_{n₁+1,n₂}`. -/
noncomputable def multiPartialTop1 (ψ₁ ψ₂ : ℕ → ℝ → ℝ) (n₁ n₂ : ℕ) {M : ℕ}
    (hodd : n₁ + n₂ = 2 * M + 1) :
    _root_.Matrix (Fin (2 * (M + 1) + 1)) (Fin (2 * (M + 1) + 1)) ℝ :=
  let hev : n₁ + 1 + n₂ = 2 * (M + 1) := by omega
  let φ : Fin (2 * (M + 1)) → ℝ → ℝ :=
    fun i ↦ confluentBasis ψ₁ ψ₂ (n₁ + 1) n₂ (finCongr hev.symm i)
  let w : Fin (2 * (M + 1)) → ℝ := fun i ↦
    Fin.addCases (motive := fun _ ↦ ℝ) (fun k ↦ ∫ x : ℝ, ψ₁ k x) (fun _ ↦ 0) (finCongr hev.symm i)
  (Matrix.skewBlock (0 : _root_.Matrix (Fin 1) (Fin 1) ℝ)
    (_root_.Matrix.of fun (_ : Fin 1) (j : Fin (2 * (M + 1))) ↦ w j) (realSkewGram φ)).submatrix
    (finCongr (by omega : 2 * (M + 1) + 1 = 1 + 2 * (M + 1)))
    (finCongr (by omega : 2 * (M + 1) + 1 = 1 + 2 * (M + 1)))

/-- Bordered `(2M + 4) × (2M + 4)` matrix defining `R̃_{n₁+1,n₂}(x)` (lines 922–928). -/
noncomputable def multiPartialMatrix1 (ψ₁ ψ₂ : ℕ → ℝ → ℝ) (n₁ n₂ : ℕ) {M : ℕ}
    (hodd : n₁ + n₂ = 2 * M + 1) (x : ℝ) :
    _root_.Matrix (Fin (2 * (M + 2))) (Fin (2 * (M + 2))) ℝ :=
  let hev : n₁ + 1 + n₂ = 2 * (M + 1) := by omega
  let φ : Fin (2 * (M + 1)) → ℝ → ℝ :=
    fun i ↦ confluentBasis ψ₁ ψ₂ (n₁ + 1) n₂ (finCongr hev.symm i)
  (Matrix.skewBlock (multiPartialTop1 ψ₁ ψ₂ n₁ n₂ hodd)
    (_root_.Matrix.of fun (idx : Fin (2 * (M + 1) + 1)) (_ : Fin 1) ↦
      Fin.cases (motive := fun _ ↦ ℝ) 0 (fun j : Fin (2 * (M + 1)) ↦ φ j x) idx) 0).submatrix
    (finCongr (by omega : 2 * (M + 2) = (2 * (M + 1) + 1) + 1))
    (finCongr (by omega : 2 * (M + 2) = (2 * (M + 1) + 1) + 1))

/-- Multiple partial-skew-orthogonal function `R̃_{n₁+1,n₂}(x)` (lines 922–928). -/
noncomputable def multiPartialSkewR1 (ψ₁ ψ₂ : ℕ → ℝ → ℝ) (n₁ n₂ : ℕ) {M : ℕ}
    (hodd : n₁ + n₂ = 2 * M + 1) (x : ℝ) : ℝ :=
  (multiPartialMatrix1 ψ₁ ψ₂ n₁ n₂ hodd x).pfaffian

/-- Bordered top-left `(2M + 3) × (2M + 3)` matrix for `R̃_{n₁,n₂+1}`, repairing line 932. -/
noncomputable def multiPartialTop2 (ψ₁ ψ₂ : ℕ → ℝ → ℝ) (n₁ n₂ : ℕ) {M : ℕ}
    (hodd : n₁ + n₂ = 2 * M + 1) :
    _root_.Matrix (Fin (2 * (M + 1) + 1)) (Fin (2 * (M + 1) + 1)) ℝ :=
  let hev : n₁ + (n₂ + 1) = 2 * (M + 1) := by omega
  let φ : Fin (2 * (M + 1)) → ℝ → ℝ :=
    fun i ↦ confluentBasis ψ₁ ψ₂ n₁ (n₂ + 1) (finCongr hev.symm i)
  let w : Fin (2 * (M + 1)) → ℝ := fun i ↦
    Fin.addCases (motive := fun _ ↦ ℝ) (fun _ ↦ 0) (fun k ↦ ∫ x : ℝ, ψ₂ k x) (finCongr hev.symm i)
  (Matrix.skewBlock (0 : _root_.Matrix (Fin 1) (Fin 1) ℝ)
    (_root_.Matrix.of fun (_ : Fin 1) (j : Fin (2 * (M + 1))) ↦ w j) (realSkewGram φ)).submatrix
    (finCongr (by omega : 2 * (M + 1) + 1 = 1 + 2 * (M + 1)))
    (finCongr (by omega : 2 * (M + 1) + 1 = 1 + 2 * (M + 1)))

/-- Bordered `(2M + 4) × (2M + 4)` matrix defining `R̃_{n₁,n₂+1}(x)` (lines 929–935). -/
noncomputable def multiPartialMatrix2 (ψ₁ ψ₂ : ℕ → ℝ → ℝ) (n₁ n₂ : ℕ) {M : ℕ}
    (hodd : n₁ + n₂ = 2 * M + 1) (x : ℝ) :
    _root_.Matrix (Fin (2 * (M + 2))) (Fin (2 * (M + 2))) ℝ :=
  let hev : n₁ + (n₂ + 1) = 2 * (M + 1) := by omega
  let φ : Fin (2 * (M + 1)) → ℝ → ℝ :=
    fun i ↦ confluentBasis ψ₁ ψ₂ n₁ (n₂ + 1) (finCongr hev.symm i)
  (Matrix.skewBlock (multiPartialTop2 ψ₁ ψ₂ n₁ n₂ hodd)
    (_root_.Matrix.of fun (idx : Fin (2 * (M + 1) + 1)) (_ : Fin 1) ↦
      Fin.cases (motive := fun _ ↦ ℝ) 0 (fun j : Fin (2 * (M + 1)) ↦ φ j x) idx) 0).submatrix
    (finCongr (by omega : 2 * (M + 2) = (2 * (M + 1) + 1) + 1))
    (finCongr (by omega : 2 * (M + 2) = (2 * (M + 1) + 1) + 1))

/-- Multiple partial-skew-orthogonal function `R̃_{n₁,n₂+1}(x)` (repairing lines 929–935). -/
noncomputable def multiPartialSkewR2 (ψ₁ ψ₂ : ℕ → ℝ → ℝ) (n₁ n₂ : ℕ) {M : ℕ}
    (hodd : n₁ + n₂ = 2 * M + 1) (x : ℝ) : ℝ :=
  (multiPartialMatrix2 ψ₁ ψ₂ n₁ n₂ hodd x).pfaffian

private lemma multiPartialSkewR1_eq_bordered (ψ₁ ψ₂ : ℕ → ℝ → ℝ) (n₁ n₂ : ℕ) {M : ℕ}
    (hodd : n₁ + n₂ = 2 * M + 1) :
    let hev : n₁ + 1 + n₂ = 2 * (M + 1) := by omega
    let φ : Fin (2 * (M + 1)) → ℝ → ℝ :=
      fun i ↦ confluentBasis ψ₁ ψ₂ (n₁ + 1) n₂ (finCongr hev.symm i)
    let w : Fin (2 * (M + 1)) → ℝ := fun i ↦ Fin.addCases (motive := fun _ ↦ ℝ)
      (fun k ↦ ∫ t : ℝ, ψ₁ k t) (fun _ ↦ 0) (finCongr hev.symm i)
    multiPartialSkewR1 ψ₁ ψ₂ n₁ n₂ hodd = fun x ↦ (borderedEvalMatrix w φ x).pfaffian := rfl

private lemma multiPartialSkewR2_eq_bordered (ψ₁ ψ₂ : ℕ → ℝ → ℝ) (n₁ n₂ : ℕ) {M : ℕ}
    (hodd : n₁ + n₂ = 2 * M + 1) :
    let hev : n₁ + (n₂ + 1) = 2 * (M + 1) := by omega
    let φ : Fin (2 * (M + 1)) → ℝ → ℝ :=
      fun i ↦ confluentBasis ψ₁ ψ₂ n₁ (n₂ + 1) (finCongr hev.symm i)
    let w : Fin (2 * (M + 1)) → ℝ := fun i ↦ Fin.addCases (motive := fun _ ↦ ℝ)
      (fun _ ↦ 0) (fun k ↦ ∫ t : ℝ, ψ₂ k t) (finCongr hev.symm i)
    multiPartialSkewR2 ψ₁ ψ₂ n₁ n₂ hodd = fun x ↦ (borderedEvalMatrix w φ x).pfaffian := rfl

/-- Integrability of `multiPartialSkewR1 ψ₁ ψ₂ n₁ n₂ hodd`. -/
theorem integrable_multiPartialSkewR1 {ψ₁ ψ₂ : ℕ → ℝ → ℝ}
    (hψ₁ : ∀ i, Integrable (ψ₁ i)) (hψ₂ : ∀ j, Integrable (ψ₂ j))
    {n₁ n₂ M : ℕ} (hodd : n₁ + n₂ = 2 * M + 1) :
    Integrable (multiPartialSkewR1 ψ₁ ψ₂ n₁ n₂ hodd) := by
  rw [multiPartialSkewR1_eq_bordered]
  exact integrable_borderedEvalMatrix _ fun _ ↦ integrable_confluentBasis hψ₁ hψ₂ (n₁ + 1) n₂ _

/-- Integrability of `multiPartialSkewR2 ψ₁ ψ₂ n₁ n₂ hodd`. -/
theorem integrable_multiPartialSkewR2 {ψ₁ ψ₂ : ℕ → ℝ → ℝ}
    (hψ₁ : ∀ i, Integrable (ψ₁ i)) (hψ₂ : ∀ j, Integrable (ψ₂ j))
    {n₁ n₂ M : ℕ} (hodd : n₁ + n₂ = 2 * M + 1) :
    Integrable (multiPartialSkewR2 ψ₁ ψ₂ n₁ n₂ hodd) := by
  rw [multiPartialSkewR2_eq_bordered]
  exact integrable_borderedEvalMatrix _ fun _ ↦ integrable_confluentBasis hψ₁ hψ₂ n₁ (n₂ + 1) _

private lemma realSkewInner_multiPartial_eval {ψ₁ ψ₂ : ℕ → ℝ → ℝ}
    (hψ₁ : ∀ i, Integrable (ψ₁ i)) (hψ₂ : ∀ j, Integrable (ψ₂ j))
    {m₁ m₂ M : ℕ} (hev : m₁ + m₂ = 2 * (M + 1))
    (w : Fin (2 * (M + 1)) → ℝ) (c : Fin (2 * (M + 1))) {g : ℝ → ℝ} {ret : ℝ}
    (hφc : confluentBasis ψ₁ ψ₂ m₁ m₂ (finCongr hev.symm c) = g) (hwc : w c = ret) :
    realSkewInner (fun x ↦ (borderedEvalMatrix w
      (fun i ↦ confluentBasis ψ₁ ψ₂ m₁ m₂ (finCongr hev.symm i)) x).pfaffian) g =
      -ret * confluentSkewZ ψ₁ ψ₂ m₁ m₂ (M := M + 1) hev := by
  let φ : Fin (2 * (M + 1)) → ℝ → ℝ := fun i ↦ confluentBasis ψ₁ ψ₂ m₁ m₂ (finCongr hev.symm i)
  have hφ : ∀ i, Integrable (φ i) := fun _ ↦ integrable_confluentBasis hψ₁ hψ₂ m₁ m₂ _
  have hpf : (realSkewGram φ).pfaffian = confluentSkewZ ψ₁ ψ₂ m₁ m₂ (M := M + 1) hev := by
    rw [confluentSkewZ,
      ← PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian (isAlternating_realSkewGram hφ),
      ← PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian
        ((isAlternating_realSkewGram (integrable_confluentBasis hψ₁ hψ₂ m₁ m₂)).submatrix
          (finCongr hev.symm))]
    exact _root_.Matrix.IsAlternating.pfaffian_eq_of_eq (isAlternating_realSkewGram hφ)
      ((isAlternating_realSkewGram (integrable_confluentBasis hψ₁ hψ₂ m₁ m₂)).submatrix
        (finCongr hev.symm)) rfl fun _ _ ↦ rfl
  have hev_pf := realSkewInner_pfaffian_borderedEvalMatrix w hφ c
  rw [← hφc]; change realSkewInner (fun x ↦ (borderedEvalMatrix w φ x).pfaffian) (φ c) = _
  rw [hev_pf, hwc, hpf]

/-- **Proposition 4.5 (`R̃_{n₁+1,n₂}` against `ψ₁ j`)**: for `j < n₁ + 1`,
`⟨R̃_{n₁+1,n₂}, ψ₁ j⟩_ℝ = -(∫ ψ₁ j) * Z_{n₁+1,n₂}` (repairing line 939). -/
theorem realSkewInner_multiPartialSkewR1_psi₁ {ψ₁ ψ₂ : ℕ → ℝ → ℝ}
    (hψ₁ : ∀ i, Integrable (ψ₁ i)) (hψ₂ : ∀ j, Integrable (ψ₂ j))
    {n₁ n₂ M : ℕ} (hodd : n₁ + n₂ = 2 * M + 1) {j : ℕ} (hj : j < n₁ + 1) :
    realSkewInner (multiPartialSkewR1 ψ₁ ψ₂ n₁ n₂ hodd) (ψ₁ j) =
      -(∫ x : ℝ, ψ₁ j x) * confluentSkewZ ψ₁ ψ₂ (n₁ + 1) n₂ (M := M + 1) (by omega) := by
  have hev : n₁ + 1 + n₂ = 2 * (M + 1) := by omega
  let c : Fin (2 * (M + 1)) := ⟨j, by omega⟩
  have hidx : finCongr hev.symm c = Fin.castAdd n₂ ⟨j, hj⟩ := Fin.ext rfl
  let w : Fin (2 * (M + 1)) → ℝ := fun i ↦ Fin.addCases (motive := fun _ ↦ ℝ)
    (fun k ↦ ∫ t : ℝ, ψ₁ k t) (fun _ ↦ 0) (finCongr hev.symm i)
  rw [multiPartialSkewR1_eq_bordered]
  exact realSkewInner_multiPartial_eval hψ₁ hψ₂ hev w c
    (by rw [hidx, confluentBasis_castAdd]) (by simp only [w, hidx, Fin.addCases_left])

/-- **Proposition 4.5 (`R̃_{n₁+1,n₂}` against `ψ₂ j`)**: for `j < n₂`,
`⟨R̃_{n₁+1,n₂}, ψ₂ j⟩_ℝ = 0`. -/
theorem realSkewInner_multiPartialSkewR1_psi₂ {ψ₁ ψ₂ : ℕ → ℝ → ℝ}
    (hψ₁ : ∀ i, Integrable (ψ₁ i)) (hψ₂ : ∀ j, Integrable (ψ₂ j))
    {n₁ n₂ M : ℕ} (hodd : n₁ + n₂ = 2 * M + 1) {j : ℕ} (hj : j < n₂) :
    realSkewInner (multiPartialSkewR1 ψ₁ ψ₂ n₁ n₂ hodd) (ψ₂ j) = 0 := by
  have hev : n₁ + 1 + n₂ = 2 * (M + 1) := by omega
  let c : Fin (2 * (M + 1)) := ⟨n₁ + 1 + j, by omega⟩
  have hidx : finCongr hev.symm c = Fin.natAdd (n₁ + 1) ⟨j, hj⟩ := Fin.ext rfl
  let w : Fin (2 * (M + 1)) → ℝ := fun i ↦ Fin.addCases (motive := fun _ ↦ ℝ)
    (fun k ↦ ∫ t : ℝ, ψ₁ k t) (fun _ ↦ 0) (finCongr hev.symm i)
  rw [multiPartialSkewR1_eq_bordered]
  have hres := realSkewInner_multiPartial_eval hψ₁ hψ₂ hev w c (ret := 0)
    (by rw [hidx, confluentBasis_natAdd]) (by simp only [w, hidx, Fin.addCases_right])
  rwa [neg_zero, zero_mul] at hres

/-- **Proposition 4.5 (`R̃_{n₁,n₂+1}` against `ψ₂ j`)**: for `j < n₂ + 1`,
`⟨R̃_{n₁,n₂+1}, ψ₂ j⟩_ℝ = -(∫ ψ₂ j) * Z_{n₁,n₂+1}` (repairing line 940). -/
theorem realSkewInner_multiPartialSkewR2_psi₂ {ψ₁ ψ₂ : ℕ → ℝ → ℝ}
    (hψ₁ : ∀ i, Integrable (ψ₁ i)) (hψ₂ : ∀ j, Integrable (ψ₂ j))
    {n₁ n₂ M : ℕ} (hodd : n₁ + n₂ = 2 * M + 1) {j : ℕ} (hj : j < n₂ + 1) :
    realSkewInner (multiPartialSkewR2 ψ₁ ψ₂ n₁ n₂ hodd) (ψ₂ j) =
      -(∫ x : ℝ, ψ₂ j x) * confluentSkewZ ψ₁ ψ₂ n₁ (n₂ + 1) (M := M + 1) (by omega) := by
  have hev : n₁ + (n₂ + 1) = 2 * (M + 1) := by omega
  let c : Fin (2 * (M + 1)) := ⟨n₁ + j, by omega⟩
  have hidx : finCongr hev.symm c = Fin.natAdd n₁ ⟨j, hj⟩ := Fin.ext rfl
  let w : Fin (2 * (M + 1)) → ℝ := fun i ↦ Fin.addCases (motive := fun _ ↦ ℝ)
    (fun _ ↦ 0) (fun k ↦ ∫ t : ℝ, ψ₂ k t) (finCongr hev.symm i)
  rw [multiPartialSkewR2_eq_bordered]
  exact realSkewInner_multiPartial_eval hψ₁ hψ₂ hev w c
    (by rw [hidx, confluentBasis_natAdd]) (by simp only [w, hidx, Fin.addCases_right])

/-- **Proposition 4.5 (`R̃_{n₁,n₂+1}` against `ψ₁ j`)**: for `j < n₁`,
`⟨R̃_{n₁,n₂+1}, ψ₁ j⟩_ℝ = 0`. -/
theorem realSkewInner_multiPartialSkewR2_psi₁ {ψ₁ ψ₂ : ℕ → ℝ → ℝ}
    (hψ₁ : ∀ i, Integrable (ψ₁ i)) (hψ₂ : ∀ j, Integrable (ψ₂ j))
    {n₁ n₂ M : ℕ} (hodd : n₁ + n₂ = 2 * M + 1) {j : ℕ} (hj : j < n₁) :
    realSkewInner (multiPartialSkewR2 ψ₁ ψ₂ n₁ n₂ hodd) (ψ₁ j) = 0 := by
  have hev : n₁ + (n₂ + 1) = 2 * (M + 1) := by omega
  let c : Fin (2 * (M + 1)) := ⟨j, by omega⟩
  have hidx : finCongr hev.symm c = Fin.castAdd (n₂ + 1) ⟨j, hj⟩ := Fin.ext rfl
  let w : Fin (2 * (M + 1)) → ℝ := fun i ↦ Fin.addCases (motive := fun _ ↦ ℝ)
    (fun _ ↦ 0) (fun k ↦ ∫ t : ℝ, ψ₂ k t) (finCongr hev.symm i)
  rw [multiPartialSkewR2_eq_bordered]
  have hres := realSkewInner_multiPartial_eval hψ₁ hψ₂ hev w c (ret := 0)
    (by rw [hidx, confluentBasis_castAdd]) (by simp only [w, hidx, Fin.addCases_left])
  rwa [neg_zero, zero_mul] at hres

/-- Brownian specialization of Proposition 4.5 for `R̃_{n₁+1,n₂}` against `y ^ j * p(y, a₁; T)`.
-/
theorem brownianMultiPartialSkewR1_psi₁ (a₁ a₂ : ℝ) {T : ℝ} (hT : 0 < T)
    {n₁ n₂ M : ℕ} (hodd : n₁ + n₂ = 2 * M + 1) {j : ℕ} (hj : j < n₁ + 1) :
    realSkewInner (multiPartialSkewR1 (brownianConfluentPsi a₁ T)
        (brownianConfluentPsi a₂ T) n₁ n₂ hodd)
        (fun y ↦ y ^ j * NonIntersectingWalks.brownianKernel y a₁ T) =
      -(∫ x : ℝ, x ^ j * NonIntersectingWalks.brownianKernel a₁ x T) *
        brownianConfluentZ a₁ a₂ T (n₁ + 1) n₂ (M := M + 1) (by omega) := by
  rw [brownian_symm_psi]; exact realSkewInner_multiPartialSkewR1_psi₁
    (integrable_brownianConfluentPsi a₁ hT) (integrable_brownianConfluentPsi a₂ hT) hodd hj

/-- Brownian specialization of Proposition 4.5 for `R̃_{n₁+1,n₂}` against `y ^ j * p(y, a₂; T)`.
-/
theorem brownianMultiPartialSkewR1_psi₂ (a₁ a₂ : ℝ) {T : ℝ} (hT : 0 < T)
    {n₁ n₂ M : ℕ} (hodd : n₁ + n₂ = 2 * M + 1) {j : ℕ} (hj : j < n₂) :
    realSkewInner (multiPartialSkewR1 (brownianConfluentPsi a₁ T)
        (brownianConfluentPsi a₂ T) n₁ n₂ hodd)
        (fun y ↦ y ^ j * NonIntersectingWalks.brownianKernel y a₂ T) = 0 := by
  rw [brownian_symm_psi]; exact realSkewInner_multiPartialSkewR1_psi₂
    (integrable_brownianConfluentPsi a₁ hT) (integrable_brownianConfluentPsi a₂ hT) hodd hj

/-- Brownian specialization of Proposition 4.5 for `R̃_{n₁,n₂+1}` against `y ^ j * p(y, a₂; T)`.
-/
theorem brownianMultiPartialSkewR2_psi₂ (a₁ a₂ : ℝ) {T : ℝ} (hT : 0 < T)
    {n₁ n₂ M : ℕ} (hodd : n₁ + n₂ = 2 * M + 1) {j : ℕ} (hj : j < n₂ + 1) :
    realSkewInner (multiPartialSkewR2 (brownianConfluentPsi a₁ T)
        (brownianConfluentPsi a₂ T) n₁ n₂ hodd)
        (fun y ↦ y ^ j * NonIntersectingWalks.brownianKernel y a₂ T) =
      -(∫ x : ℝ, x ^ j * NonIntersectingWalks.brownianKernel a₂ x T) *
        brownianConfluentZ a₁ a₂ T n₁ (n₂ + 1) (M := M + 1) (by omega) := by
  rw [brownian_symm_psi]; exact realSkewInner_multiPartialSkewR2_psi₂
    (integrable_brownianConfluentPsi a₁ hT) (integrable_brownianConfluentPsi a₂ hT) hodd hj

/-- Brownian specialization of Proposition 4.5 for `R̃_{n₁,n₂+1}` against `y ^ j * p(y, a₁; T)`.
-/
theorem brownianMultiPartialSkewR2_psi₁ (a₁ a₂ : ℝ) {T : ℝ} (hT : 0 < T)
    {n₁ n₂ M : ℕ} (hodd : n₁ + n₂ = 2 * M + 1) {j : ℕ} (hj : j < n₁) :
    realSkewInner (multiPartialSkewR2 (brownianConfluentPsi a₁ T)
        (brownianConfluentPsi a₂ T) n₁ n₂ hodd)
        (fun y ↦ y ^ j * NonIntersectingWalks.brownianKernel y a₁ T) = 0 := by
  rw [brownian_symm_psi]; exact realSkewInner_multiPartialSkewR2_psi₁
    (integrable_brownianConfluentPsi a₁ hT) (integrable_brownianConfluentPsi a₂ hT) hodd hj

private lemma hasDerivAt_brownianKernel_one (a x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NonIntersectingWalks.brownianKernel a u 1)
      (-(x - a) * NonIntersectingWalks.brownianKernel a x 1) x := by
  have hsub : HasDerivAt (fun u : ℝ ↦ u - a) 1 x := (hasDerivAt_id x).sub_const a
  have hsq : HasDerivAt (fun u : ℝ ↦ (u - a) ^ 2) (2 * (x - a)) x := by
    have hp := HasDerivAt.pow hsub 2; convert hp using 1; ring
  have h1 : HasDerivAt (fun u : ℝ ↦ -(u - a) ^ 2 / 2) (-(x - a)) x := by
    convert hsq.neg.div_const 2 using 1; ring
  convert h1.exp.const_mul (Real.sqrt (2 * Real.pi * 1))⁻¹ using 1
  · ext u; rw [NonIntersectingWalks.brownianKernel_eq_of_pos a u zero_lt_one, mul_one, mul_one]
  · rw [NonIntersectingWalks.brownianKernel_eq_of_pos a x zero_lt_one, mul_one, mul_one]; ring

private lemma integrable_sub_mul_brownianKernel_one (a : ℝ) :
    Integrable (fun x : ℝ ↦ (x - a) * NonIntersectingWalks.brownianKernel a x 1) := by
  rw [show (fun x : ℝ ↦ (x - a) * NonIntersectingWalks.brownianKernel a x 1) =
      fun x ↦ x ^ 1 * NonIntersectingWalks.brownianKernel a x 1 -
        a * (x ^ 0 * NonIntersectingWalks.brownianKernel a x 1) by ext x; ring]
  exact (NonIntersectingWalks.integrable_pow_mul_brownianKernel 1 a zero_lt_one).sub
    ((NonIntersectingWalks.integrable_pow_mul_brownianKernel 0 a zero_lt_one).const_mul a)

private lemma realSkewInner_sub_mul_brownianKernel_eq (a b : ℝ) :
    realSkewInner (fun x : ℝ ↦ (x - a) * NonIntersectingWalks.brownianKernel a x 1)
        (fun y : ℝ ↦ NonIntersectingWalks.brownianKernel b y 1) =
      -2 * NonIntersectingWalks.brownianKernel a b 2 := by
  let f (x : ℝ) : ℝ := NonIntersectingWalks.brownianKernel a x 1
  have hxa := integrable_sub_mul_brownianKernel_one a
  have hdf : Integrable (fun x : ℝ ↦ -(x - a) * f x) := by
    rw [show (fun x : ℝ ↦ -(x - a) * f x) = fun x ↦ -((x - a) * f x) by ext x; ring]
    exact hxa.neg
  have hbot : Tendsto f atBot (nhds 0) := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic
    (a := 0) (fun x _ ↦ hasDerivAt_brownianKernel_one a x) hdf.integrableOn
    (NonIntersectingWalks.integrable_brownianKernel a zero_lt_one).integrableOn
  have htop : Tendsto f atTop (nhds 0) := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
    (a := 0) (fun x _ ↦ hasDerivAt_brownianKernel_one a x) hdf.integrableOn
    (NonIntersectingWalks.integrable_brownianKernel a zero_lt_one).integrableOn
  have hinner (y : ℝ) :
      ∫ x : ℝ, (x - a) * f x * ProbabilityTheory.realSign (y - x) = -2 * f y := by
    have hint1 : Integrable (fun x : ℝ ↦ (x - a) * f x * ProbabilityTheory.realSign (y - x)) :=
      hxa.mono (hxa.aestronglyMeasurable.mul (ProbabilityTheory.measurable_realSign.comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable) (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (ProbabilityTheory.abs_realSign_le_one _))
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := y), setIntegral_union
      (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint1.integrableOn hint1.integrableOn]
    have hleft :
        (∫ x in Set.Iic y, (x - a) * f x * ProbabilityTheory.realSign (y - x)) = -f y := by
      have hsub := integral_Iic_of_hasDerivAt_of_tendsto' (a := y)
        (fun x _ ↦ hasDerivAt_brownianKernel_one a x) hdf.integrableOn hbot
      rw [sub_zero] at hsub
      have hcongr : ∫ x in Set.Iic y, (x - a) * f x * ProbabilityTheory.realSign (y - x) =
          -∫ x in Set.Iic y, -(x - a) * f x := by
        rw [← integral_neg]; refine setIntegral_congr_ae measurableSet_Iic ?_
        filter_upwards [ae_iff.mpr (by simp : volume {x : ℝ | ¬x ≠ y} = 0)] with x hne hle
        rw [ProbabilityTheory.realSign_of_pos (sub_pos.mpr (lt_of_le_of_ne hle hne))]; ring
      rw [hcongr, hsub]
    have hright :
        (∫ x in Set.Ioi y, (x - a) * f x * ProbabilityTheory.realSign (y - x)) = -f y := by
      have hsub := integral_Ioi_of_hasDerivAt_of_tendsto' (a := y)
        (fun x _ ↦ hasDerivAt_brownianKernel_one a x) hdf.integrableOn htop
      rw [zero_sub] at hsub
      have hcongr : ∫ x in Set.Ioi y, (x - a) * f x * ProbabilityTheory.realSign (y - x) =
          ∫ x in Set.Ioi y, -(x - a) * f x :=
        setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
          rw [ProbabilityTheory.realSign_of_neg (sub_neg.mpr hx)]; ring
      rw [hcongr, hsub]
    rw [hleft, hright]; ring
  have hb := NonIntersectingWalks.integrable_brownianKernel b zero_lt_one
  have hprod : Integrable (fun p : ℝ × ℝ ↦
      ((p.1 - a) * f p.1) * ProbabilityTheory.realSign (p.2 - p.1) *
        NonIntersectingWalks.brownianKernel b p.2 1) (volume.prod volume) :=
    (hxa.mul_prod hb).mono (((ProbabilityTheory.measurable_realSign.comp
      (measurable_snd.sub measurable_fst)).aestronglyMeasurable.mul
      (hxa.mul_prod hb).aestronglyMeasurable).congr (.of_forall fun p ↦ by
        simp only [Pi.mul_apply, Function.comp_apply, Pi.sub_apply]; ring))
      (.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
        calc |p.1 - a| * |f p.1| * |ProbabilityTheory.realSign (p.2 - p.1)| *
              |NonIntersectingWalks.brownianKernel b p.2 1|
            ≤ |p.1 - a| * |f p.1| * 1 * |NonIntersectingWalks.brownianKernel b p.2 1| := by
              gcongr; exact ProbabilityTheory.abs_realSign_le_one _
          _ = |(p.1 - a) * NonIntersectingWalks.brownianKernel a p.1 1 *
                NonIntersectingWalks.brownianKernel b p.2 1| := by simp [f, abs_mul])
  rw [realSkewInner_def, integral_integral_swap hprod]
  have heq : (fun y : ℝ ↦
      ∫ x : ℝ, (x - a) * f x * ProbabilityTheory.realSign (y - x) *
        NonIntersectingWalks.brownianKernel b y 1) =
      fun y ↦ -2 * (NonIntersectingWalks.brownianKernel a y 1 *
        NonIntersectingWalks.brownianKernel y b 1) := by
    ext y; rw [integral_mul_const, hinner y, NonIntersectingWalks.brownianKernel_symm b y 1]; ring
  have hck := NonIntersectingWalks.integral_brownianKernel_mul_brownianKernel a b zero_lt_one
    zero_lt_one
  rw [show (1 : ℝ) + 1 = 2 by norm_num] at hck
  change (∫ y : ℝ, ∫ x : ℝ, (x - a) * f x * ProbabilityTheory.realSign (y - x) *
    NonIntersectingWalks.brownianKernel b y 1) = _
  rw [heq, integral_const_mul, hck]

/-- Counterexample to the printed line 939 relation (missing `-1` sign): at `n₁ = 0, n₂ = 1`,
`a₁ = 0, a₂ = 1, T = 1`, `⟨R̃_{1,1}, p(·, 0; 1)⟩_ℝ = -Z_{1,1} < 0 < Z_{1,1}`. -/
theorem multiPartialSkewR1_printed_counterexample :
    realSkewInner (multiPartialSkewR1 (brownianConfluentPsi 0 1)
        (brownianConfluentPsi 1 1) 0 1 (M := 0) rfl)
        (fun y ↦ y ^ 0 * NonIntersectingWalks.brownianKernel y 0 1) =
      -brownianConfluentZ 0 1 1 1 1 (M := 1) rfl ∧
    0 < brownianConfluentZ 0 1 1 1 1 (M := 1) rfl ∧
    realSkewInner (multiPartialSkewR1 (brownianConfluentPsi 0 1)
        (brownianConfluentPsi 1 1) 0 1 (M := 0) rfl)
        (fun y ↦ y ^ 0 * NonIntersectingWalks.brownianKernel y 0 1) ≠
      brownianConfluentZ 0 1 1 1 1 (M := 1) rfl := by
  have hval := brownianMultiPartialSkewR1_psi₁ 0 1 zero_lt_one (n₁ := 0) (n₂ := 1) (M := 0)
    rfl (j := 0) one_pos
  simp only [pow_zero, one_mul, NonIntersectingWalks.integral_brownianKernel 0 zero_lt_one,
    neg_one_mul] at hval
  have hpos := brownianConfluentZ_one_one_pos zero_lt_one zero_lt_one
  refine ⟨by simpa using hval, hpos, ne_of_lt ?_⟩
  rw [show realSkewInner (multiPartialSkewR1 (brownianConfluentPsi 0 1)
      (brownianConfluentPsi 1 1) 0 1 (M := 0) rfl)
      (fun y ↦ y ^ 0 * NonIntersectingWalks.brownianKernel y 0 1) =
    -brownianConfluentZ 0 1 1 1 1 (M := 1) rfl by simpa using hval]
  linarith

/-- Counterexample to the printed line 940 claims (missing `-1` sign, wrong `Z_{\vec{n}+e_1}`,
and failure against `ψ₁`): at `n₁ = 0, n₂ = 1`, `a₁ = 0, a₂ = 1, T = 1`,
`⟨R̃_{0,2}, p(·, 1; 1)⟩_ℝ = -Z_{0,2} < 0` and `⟨R̃_{0,2}, p(·, 0; 1)⟩_ℝ = -2 p(1, 0; 2) ≠ 0`. -/
theorem multiPartialSkewR2_printed_counterexample :
    realSkewInner (multiPartialSkewR2 (brownianConfluentPsi 0 1)
        (brownianConfluentPsi 1 1) 0 1 (M := 0) rfl)
        (fun y ↦ y ^ 0 * NonIntersectingWalks.brownianKernel y 1 1) =
      -brownianConfluentZ 0 1 1 0 2 (M := 1) rfl ∧
    0 < brownianConfluentZ 0 1 1 0 2 (M := 1) rfl ∧
    realSkewInner (multiPartialSkewR2 (brownianConfluentPsi 0 1)
        (brownianConfluentPsi 1 1) 0 1 (M := 0) rfl)
        (fun y ↦ y ^ 0 * NonIntersectingWalks.brownianKernel y 0 1) =
      -2 * NonIntersectingWalks.brownianKernel 1 0 2 ∧
    realSkewInner (multiPartialSkewR2 (brownianConfluentPsi 0 1)
        (brownianConfluentPsi 1 1) 0 1 (M := 0) rfl)
        (fun y ↦ y ^ 0 * NonIntersectingWalks.brownianKernel y 0 1) ≠ 0 := by
  have hval2 := brownianMultiPartialSkewR2_psi₂ 0 1 zero_lt_one (n₁ := 0) (n₂ := 1) (M := 0)
    rfl (j := 0) (by omega)
  simp only [pow_zero, one_mul, NonIntersectingWalks.integral_brownianKernel 1 zero_lt_one,
    neg_one_mul] at hval2
  have hval2' : realSkewInner (multiPartialSkewR2 (brownianConfluentPsi 0 1)
        (brownianConfluentPsi 1 1) 0 1 (M := 0) rfl)
        (fun y ↦ y ^ 0 * NonIntersectingWalks.brownianKernel y 1 1) =
      -brownianConfluentZ 0 1 1 0 2 (M := 1) rfl := by simpa using hval2
  have hpos02 : 0 < brownianConfluentZ 0 1 1 0 2 (M := 1) rfl := by
    rw [show brownianConfluentZ 0 1 1 0 2 (M := 1) rfl =
        brownianConfluentZ 1 0 1 2 0 (M := 1) rfl by
      rw [brownianConfluentZ, brownianConfluentZ, confluentSkewZ, confluentSkewZ,
        _root_.Matrix.pfaffian_fin_two, _root_.Matrix.pfaffian_fin_two]
      change realSkewInner (confluentBasis (brownianConfluentPsi 0 1)
            (brownianConfluentPsi 1 1) 0 2 (Fin.natAdd 0 0))
          (confluentBasis (brownianConfluentPsi 0 1)
            (brownianConfluentPsi 1 1) 0 2 (Fin.natAdd 0 1)) =
        realSkewInner (confluentBasis (brownianConfluentPsi 1 1)
            (brownianConfluentPsi 0 1) 2 0 (Fin.castAdd 0 0))
          (confluentBasis (brownianConfluentPsi 1 1)
            (brownianConfluentPsi 0 1) 2 0 (Fin.castAdd 0 1))
      rw [confluentBasis_natAdd, confluentBasis_natAdd, confluentBasis_castAdd,
        confluentBasis_castAdd]]
    exact brownianConfluentZ_two_zero_pos 1 0 zero_lt_one
  have hint1 : ∫ x : ℝ, (x - 1) * NonIntersectingWalks.brownianKernel 1 x 1 = 0 := by
    have hdf : Integrable (fun x : ℝ ↦ -(x - 1) * NonIntersectingWalks.brownianKernel 1 x 1) := by
      rw [show (fun x : ℝ ↦ -(x - 1) * NonIntersectingWalks.brownianKernel 1 x 1) =
          fun x ↦ -((x - 1) * NonIntersectingWalks.brownianKernel 1 x 1) by ext x; ring]
      exact (integrable_sub_mul_brownianKernel_one 1).neg
    have hzero := integral_eq_zero_of_hasDerivAt_of_integrable
      (hasDerivAt_brownianKernel_one 1) hdf
      (NonIntersectingWalks.integrable_brownianKernel 1 zero_lt_one)
    rw [show (∫ x : ℝ, (x - 1) * NonIntersectingWalks.brownianKernel 1 x 1) =
        -∫ x : ℝ, -(x - 1) * NonIntersectingWalks.brownianKernel 1 x 1 by
      rw [← integral_neg]; exact integral_congr_ae <| .of_forall fun x ↦ by ring, hzero, neg_zero]
  have hint_x : ∫ x : ℝ, brownianConfluentPsi 1 1 1 x = 1 := by
    rw [show (fun x : ℝ ↦ brownianConfluentPsi 1 1 1 x) =
        fun x ↦ (x - 1) * NonIntersectingWalks.brownianKernel 1 x 1 +
          NonIntersectingWalks.brownianKernel 1 x 1 by
      ext x; rw [brownianConfluentPsi_def, pow_one]; ring,
      integral_add (integrable_sub_mul_brownianKernel_one 1)
        (NonIntersectingWalks.integrable_brownianKernel 1 zero_lt_one),
      hint1, zero_add, NonIntersectingWalks.integral_brownianKernel 1 zero_lt_one]
  have hR_eq (x : ℝ) : multiPartialSkewR2 (brownianConfluentPsi 0 1)
      (brownianConfluentPsi 1 1) 0 1 (M := 0) rfl x =
      (x - 1) * NonIntersectingWalks.brownianKernel 1 x 1 := by
    rw [funext_iff.mp (multiPartialSkewR2_eq_bordered (brownianConfluentPsi 0 1)
        (brownianConfluentPsi 1 1) 0 1 rfl) x, _root_.Matrix.pfaffian_fin_four]
    let w4 : Fin (2 * 1) → ℝ := fun i ↦ Fin.addCases (motive := fun _ ↦ ℝ) (fun _ ↦ 0)
      (fun k ↦ ∫ t : ℝ, brownianConfluentPsi 1 1 k t) (finCongr rfl i)
    let φ4 : Fin (2 * 1) → ℝ → ℝ := fun i ↦
      confluentBasis (brownianConfluentPsi 0 1) (brownianConfluentPsi 1 1) 0 2 (finCongr rfl i)
    let M4 := borderedEvalMatrix w4 φ4 x
    change M4 0 1 * M4 2 3 - M4 0 2 * M4 1 3 + M4 0 3 * M4 1 2 = _
    have h01 : M4 0 1 = 1 := by
      have h : M4 0 1 = w4 0 := borderedEvalMatrix_zero_succ w4 φ4 x 0
      rw [h]; dsimp only [w4]
      rw [show finCongr (rfl : 0 + 2 = 2 * 1) (0 : Fin (2 * 1)) = Fin.natAdd 0 0 from Fin.ext rfl,
        Fin.addCases_right]
      simp [brownianConfluentPsi_def, NonIntersectingWalks.integral_brownianKernel 1 zero_lt_one]
    have h02 : M4 0 2 = 1 := by
      have h : M4 0 2 = w4 1 := borderedEvalMatrix_zero_succ w4 φ4 x 1
      rw [h]; dsimp only [w4]
      rw [show finCongr (rfl : 0 + 2 = 2 * 1) (1 : Fin (2 * 1)) = Fin.natAdd 0 1 from Fin.ext rfl,
        Fin.addCases_right]; exact hint_x
    have h03 : M4 0 3 = 0 := borderedEvalMatrix_zero_last w4 φ4 x
    have h13 : M4 1 3 = NonIntersectingWalks.brownianKernel 1 x 1 := by
      have h : M4 1 3 = φ4 0 x := borderedEvalMatrix_succ_last w4 φ4 x 0
      rw [h]; dsimp only [φ4]
      rw [show finCongr (rfl : 0 + 2 = 2 * 1) (0 : Fin (2 * 1)) = Fin.natAdd 0 0 from Fin.ext rfl,
        confluentBasis_natAdd, brownianConfluentPsi_def, Fin.val_zero, pow_zero, one_mul]
    have h23 : M4 2 3 = x * NonIntersectingWalks.brownianKernel 1 x 1 := by
      have h : M4 2 3 = φ4 1 x := borderedEvalMatrix_succ_last w4 φ4 x 1
      rw [h]; dsimp only [φ4]
      rw [show finCongr (rfl : 0 + 2 = 2 * 1) (1 : Fin (2 * 1)) = Fin.natAdd 0 1 from Fin.ext rfl,
        confluentBasis_natAdd, brownianConfluentPsi_def, Fin.val_one, pow_one]
    rw [h01, h23, h02, h13, h03]; ring
  have hval1 : realSkewInner (multiPartialSkewR2 (brownianConfluentPsi 0 1)
      (brownianConfluentPsi 1 1) 0 1 (M := 0) rfl)
      (fun y ↦ y ^ 0 * NonIntersectingWalks.brownianKernel y 0 1) =
      -2 * NonIntersectingWalks.brownianKernel 1 0 2 := by
    rw [show multiPartialSkewR2 (brownianConfluentPsi 0 1) (brownianConfluentPsi 1 1) 0 1
        (M := 0) rfl = fun x ↦ (x - 1) * NonIntersectingWalks.brownianKernel 1 x 1 from
        funext hR_eq,
      show (fun y : ℝ ↦ y ^ 0 * NonIntersectingWalks.brownianKernel y 0 1) =
        fun y ↦ NonIntersectingWalks.brownianKernel 0 y 1 by
        ext y; rw [pow_zero, one_mul, NonIntersectingWalks.brownianKernel_symm],
      realSkewInner_sub_mul_brownianKernel_eq 1 0]
  have hk := NonIntersectingWalks.brownianKernel_pos 1 0 (by norm_num : (0 : ℝ) < 2)
  exact ⟨hval2', hpos02, hval1, by linarith⟩

end SkewOrthogonal

end Papers.arxiv_2404_00281
