/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.SkewOrthogonalPfaffian
public import Papers.arxiv_2404_00281.LGVAndOrthogonal
public import Papers.arxiv_2404_00281.PfaffianBlocks

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Even/Odd de Bruijn Identities and Brownian Skew-Orthogonal Functions

Formalization of Section 3.4 of Zong-Jun Yao and Shi-Hao Li, *Non-intersecting path explanation
for block Pfaffians and applications into skew-orthogonal polynomials* (`arXiv:2404.00281v1`,
`stembridge_Mar29.tex`, lines 571–648):

* Real skew inner product `realSkewInner`, alternating Gram matrices `realSkewGram`/`oddSkewGram`,
  and general even/odd de Bruijn identities on `NonIntersectingWalks.orderedChamber`.
* Partition functions `skewZEven`, `skewZOdd`, `brownianZEven`, `brownianZOdd`, and strict
  positivity `brownianQ_pos_of_lt`.
* Proposition 3.10 (`skewOrthoPEven`, `skewOrthoPOdd`) and Proposition 3.11
  (`partialSkewOrthoREven`, `partialSkewOrthoROdd`), both in general and specialized to
  `brownianPsi`, together with genuine Brownian counterexamples to the printed `P_{2n+1}` and
  `R_{2n}` formulas.
-/

@[expose] public section

namespace Papers.arxiv_2404_00281

namespace SkewOrthogonal

open Finset Filter MeasureTheory
open scoped BigOperators

/-! ### 1. Real Skew Inner Product and Alternating Gram Matrices -/

/-- The real skew-symmetric inner product `⟨f, g⟩_ℝ = ∫ x, ∫ y, f x * realSign (y - x) * g y`. -/
noncomputable def realSkewInner (f g : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, ∫ y : ℝ, f x * ProbabilityTheory.realSign (y - x) * g y

/-- Definitional expansion of `realSkewInner`. -/
theorem realSkewInner_def (f g : ℝ → ℝ) :
    realSkewInner f g = ∫ x : ℝ, ∫ y : ℝ, f x * ProbabilityTheory.realSign (y - x) * g y := rfl

private lemma integrable_realSign_mul {g : ℝ → ℝ} (hg : Integrable g) (x : ℝ) :
    Integrable fun y : ℝ ↦ ProbabilityTheory.realSign (y - x) * g y :=
  hg.mono ((ProbabilityTheory.measurable_realSign.comp
    (measurable_id.sub measurable_const)).aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (ProbabilityTheory.abs_realSign_le_one (y - x)))

private lemma integrable_realSkewInner_prod {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun p : ℝ × ℝ ↦ f p.1 * ProbabilityTheory.realSign (p.2 - p.1) * g p.2)
      (volume.prod volume) :=
  (hf.mul_prod hg).mono (((ProbabilityTheory.measurable_realSign.comp
    (measurable_snd.sub measurable_fst)).aestronglyMeasurable.mul
    (hf.mul_prod hg).aestronglyMeasurable).congr (Eventually.of_forall fun p ↦ by
      simp only [Pi.mul_apply, Function.comp_apply, Pi.sub_apply]; ring))
    (Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, mul_right_comm]
      exact mul_le_of_le_one_right (by positivity)
        (ProbabilityTheory.abs_realSign_le_one (p.2 - p.1)))

/-- Comparison with `ProbabilityTheory.skewGram` on `Set.univ`. -/
theorem realSkewInner_eq_two_mul_skewGram {N : ℕ} (f : Fin N → ℝ → ℝ) (i j : Fin N) :
    realSkewInner (f i) (f j) = 2 * ProbabilityTheory.skewGram Set.univ f i j := by
  rw [realSkewInner_def, ProbabilityTheory.skewGram_def, ← mul_assoc]; norm_num
  exact integral_congr_ae <| .of_forall fun _ ↦ integral_congr_ae <| .of_forall fun _ ↦ by
    dsimp only; ring

/-- Skew-symmetry `realSkewInner f g = -realSkewInner g f` for integrable `f` and `g`. -/
theorem realSkewInner_swap {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    realSkewInner f g = -realSkewInner g f := by
  rw [realSkewInner_def, realSkewInner_def,
    integral_integral_swap (integrable_realSkewInner_prod hf hg), ← integral_neg]
  refine integral_congr_ae <| .of_forall fun y ↦ ?_; dsimp only; rw [← integral_neg]
  exact integral_congr_ae <| .of_forall fun x ↦ by
    dsimp only; rw [← neg_sub x y, ProbabilityTheory.realSign_neg]; ring

/-- Alternating property `realSkewInner f f = 0`. -/
@[simp] theorem realSkewInner_self (f : ℝ → ℝ) : realSkewInner f f = 0 := by
  by_cases hf : Integrable f; · linarith [realSkewInner_swap hf hf]
  refine integral_eq_zero_of_ae <| .of_forall fun x ↦ ?_
  by_cases hfx : f x = 0; · simp [hfx]
  refine integral_undef fun hint ↦ hf ((integrable_realSign_mul (by
    simpa [mul_assoc, inv_mul_cancel_left₀ hfx] using hint.const_mul (f x)⁻¹) x).congr ?_)
  filter_upwards [ae_iff.mpr (by simp : volume {y : ℝ | ¬ y ≠ x} = 0)] with y hy
  rcases lt_or_gt_of_ne hy with h | h <;>
    simp [ProbabilityTheory.realSign_of_neg, ProbabilityTheory.realSign_of_pos,
      sub_neg.mpr, sub_pos.mpr, h]

/-- Left scalar linearity of `realSkewInner`. -/
theorem realSkewInner_smul_left (c : ℝ) (f g : ℝ → ℝ) :
    realSkewInner (fun x ↦ c * f x) g = c * realSkewInner f g := by
  simp only [realSkewInner_def, mul_assoc, integral_const_mul]

/-- Right scalar linearity of `realSkewInner`. -/
theorem realSkewInner_smul_right (c : ℝ) (f g : ℝ → ℝ) :
    realSkewInner f (fun y ↦ c * g y) = c * realSkewInner f g := by
  simp only [realSkewInner_def, mul_left_comm _ c (g _), integral_const_mul]

/-- Left additivity of `realSkewInner` for integrable functions. -/
theorem realSkewInner_add_left {f₁ f₂ g : ℝ → ℝ}
    (hf₁ : Integrable f₁) (hf₂ : Integrable f₂) (hg : Integrable g) :
    realSkewInner (fun x ↦ f₁ x + f₂ x) g = realSkewInner f₁ g + realSkewInner f₂ g := by
  simp_rw [realSkewInner_def, add_mul]
  rw [← integral_add (integrable_realSkewInner_prod hf₁ hg).integral_prod_left
    (integrable_realSkewInner_prod hf₂ hg).integral_prod_left]
  refine integral_congr_ae <| .of_forall fun x ↦ integral_add ?_ ?_ <;>
    simpa [mul_assoc] using (integrable_realSign_mul hg x).const_mul _

/-- Finite-sum left linearity of `realSkewInner` for integrable functions. -/
theorem realSkewInner_finset_sum_left {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i)) (hg : Integrable g) :
    realSkewInner (fun x ↦ ∑ i ∈ s, f i x) g = ∑ i ∈ s, realSkewInner (f i) g := by
  classical
  induction s using Finset.induction with
  | empty => simp [realSkewInner_def]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [realSkewInner_add_left (hf a (mem_insert_self a s))
      (integrable_finsetSum s fun i hi ↦ hf i (mem_insert_of_mem hi)) hg,
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)]

/-- Finite-sum right linearity of `realSkewInner` for integrable functions. -/
theorem realSkewInner_finset_sum_right {ι : Type*} (s : Finset ι) {f : ℝ → ℝ} {g : ι → ℝ → ℝ}
    (hf : Integrable f) (hg : ∀ i ∈ s, Integrable (g i)) :
    realSkewInner f (fun y ↦ ∑ i ∈ s, g i y) = ∑ i ∈ s, realSkewInner f (g i) := by
  rw [realSkewInner_swap hf (integrable_finsetSum s hg), realSkewInner_finset_sum_left s hg hf,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [realSkewInner_swap (hg i hi) hf, neg_neg]

/-- The `N × N` skew-symmetric Gram matrix with entries `realSkewInner (f i) (f j)`. -/
noncomputable def realSkewGram {N : ℕ} (f : Fin N → ℝ → ℝ) : _root_.Matrix (Fin N) (Fin N) ℝ :=
  _root_.Matrix.of fun i j ↦ realSkewInner (f i) (f j)

@[simp, grind =] theorem realSkewGram_apply {N : ℕ} (f : Fin N → ℝ → ℝ) (i j : Fin N) :
    realSkewGram f i j = realSkewInner (f i) (f j) := rfl

/-- `realSkewGram f` is alternating whenever every `f i` is integrable on `ℝ`. -/
theorem isAlternating_realSkewGram {N : ℕ} {f : Fin N → ℝ → ℝ} (hf : ∀ i, Integrable (f i)) :
    (realSkewGram f).IsAlternating :=
  _root_.Matrix.isAlternating_iff.mpr
    ⟨by ext i j; simp [realSkewInner_swap (hf j) (hf i)], fun i ↦ by simp⟩

/-- The `(N + 1) × (N + 1)` bordered skew-symmetric matrix for odd-order de Bruijn integrals
(note: the bottom-left block is `-(∫ f_j)ᵀ`, correcting the missing minus sign on line 599). -/
noncomputable def oddSkewGram {N : ℕ} (f : Fin N → ℝ → ℝ) :
    _root_.Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.skewBlock (realSkewGram f) (_root_.Matrix.of fun i (_ : Fin 1) ↦ ∫ x : ℝ, f i x) 0

@[simp, grind =] theorem oddSkewGram_castSucc_castSucc {N : ℕ} (f : Fin N → ℝ → ℝ) (i j : Fin N) :
    oddSkewGram f i.castSucc j.castSucc = realSkewInner (f i) (f j) := by
  change Matrix.skewBlock _ _ _ (Fin.castAdd 1 i) (Fin.castAdd 1 j) = _; simp
@[simp, grind =] theorem oddSkewGram_castSucc_last {N : ℕ} (f : Fin N → ℝ → ℝ) (i : Fin N) :
    oddSkewGram f i.castSucc (Fin.last N) = ∫ x : ℝ, f i x := by
  change Matrix.skewBlock _ _ _ (Fin.castAdd 1 i) (Fin.natAdd N 0) = _; simp
@[simp, grind =] theorem oddSkewGram_last_castSucc {N : ℕ} (f : Fin N → ℝ → ℝ) (j : Fin N) :
    oddSkewGram f (Fin.last N) j.castSucc = -∫ x : ℝ, f j x := by
  change Matrix.skewBlock _ _ _ (Fin.natAdd N 0) (Fin.castAdd 1 j) = _; simp
@[simp, grind =] theorem oddSkewGram_last_last {N : ℕ} (f : Fin N → ℝ → ℝ) :
    oddSkewGram f (Fin.last N) (Fin.last N) = 0 := by
  change Matrix.skewBlock _ _ _ (Fin.natAdd N 0) (Fin.natAdd N 0) = _; simp

/-- `oddSkewGram f` is alternating whenever every `f i` is integrable on `ℝ`. -/
theorem isAlternating_oddSkewGram {N : ℕ} {f : Fin N → ℝ → ℝ} (hf : ∀ i, Integrable (f i)) :
    (oddSkewGram f).IsAlternating :=
  Matrix.IsAlternating.skewBlock (isAlternating_realSkewGram hf) _ _root_.Matrix.isAlternating_zero

/-! ### 2. General Even and Odd de Bruijn Identities on the Ordered Chamber -/

private noncomputable def snocFn {N : ℕ} (φ : Fin N → ℝ → ℝ) (g : ℝ → ℝ) : Fin (N + 1) → ℝ → ℝ :=
  Fin.lastCases (motive := fun _ ↦ ℝ → ℝ) g φ
private lemma snocFn_last {N : ℕ} (φ : Fin N → ℝ → ℝ) (g : ℝ → ℝ) :
    snocFn φ g (Fin.last N) = g := Fin.lastCases_last
private lemma snocFn_castSucc {N : ℕ} (φ : Fin N → ℝ → ℝ) (g : ℝ → ℝ) (i : Fin N) :
    snocFn φ g i.castSucc = φ i := Fin.lastCases_castSucc i
private lemma integrable_snocFn {N : ℕ} {φ : Fin N → ℝ → ℝ} (hφ : ∀ i, Integrable (φ i))
    {g : ℝ → ℝ} (hg : Integrable g) (i : Fin (N + 1)) : Integrable (snocFn φ g i) :=
  Fin.lastCases (by rw [snocFn_last]; exact hg) (fun j ↦ by rw [snocFn_castSucc]; exact hφ j) i

private lemma measurableSet_orderedChamber_local (N : ℕ) :
    MeasurableSet (NonIntersectingWalks.orderedChamber N) := by
  rw [show NonIntersectingWalks.orderedChamber N =
      ⋂ (a : Fin N) (b : Fin N) (_ : a < b), {x : Fin N → ℝ | x a < x b}
      by ext x; simp [StrictMono]]
  exact MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_lt (measurable_pi_apply a) (measurable_pi_apply b)

private lemma integrable_det_of_integrable {N : ℕ} {f : Fin N → ℝ → ℝ}
    (hf : ∀ i, Integrable (f i)) :
    Integrable fun x : Fin N → ℝ ↦ (_root_.Matrix.of fun i j : Fin N ↦ f i (x j)).det := by
  simp_rw [_root_.Matrix.det_apply', _root_.Matrix.of_apply]
  exact integrable_finsetSum _ fun σ _ ↦ (Integrable.fintype_prod fun j ↦ hf (σ j)).const_mul _

private lemma prod_realSign_comp_perm_local {N : ℕ} (x : Fin N → ℝ)
    (τ : _root_.Equiv.Perm (Fin N)) :
    (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ProbabilityTheory.realSign (x (τ j) - x (τ i))) =
      (_root_.Equiv.Perm.sign τ : ℝ) *
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ProbabilityTheory.realSign (x j - x i) := by
  by_cases hinj : Function.Injective x
  · have hv (y : Fin N → ℝ) :
        (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ProbabilityTheory.realSign (y j - y i)) *
          (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |y j - y i|) = (_root_.Matrix.vandermonde y).det := by
      simp_rw [_root_.Matrix.det_vandermonde, ← Finset.prod_mul_distrib,
        ProbabilityTheory.realSign_mul_abs]
    have hvτ : (_root_.Matrix.vandermonde (x ∘ τ)).det =
        (_root_.Equiv.Perm.sign τ : ℝ) * (_root_.Matrix.vandermonde x).det := by
      rw [show _root_.Matrix.vandermonde (x ∘ τ) = (_root_.Matrix.vandermonde x).submatrix τ id from
        rfl, _root_.Matrix.det_permute]
    have habs_eq : (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x (τ j) - x (τ i)|) =
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x j - x i| :=
      (sq_eq_sq₀ (by positivity) (by positivity)).mp <| by
        have hsq (y : Fin N → ℝ) : (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |y j - y i|) ^ 2 =
            (_root_.Matrix.vandermonde y).det ^ 2 := by
          rw [← hv y, mul_pow]; simp_rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by
            rcases lt_trichotomy (y j - y i) 0 with h | h | h <;>
              simp [ProbabilityTheory.realSign_of_neg, ProbabilityTheory.realSign_of_pos, h]
        have hL := hsq (x ∘ τ); dsimp only [Function.comp_apply] at hL
        rw [hL, hvτ, mul_pow, show ((_root_.Equiv.Perm.sign τ : ℤ) : ℝ) ^ 2 = 1 by
          rcases Int.units_eq_one_or (_root_.Equiv.Perm.sign τ) with h | h <;> simp [h],
          one_mul, ← hsq x]
    have habs_pos : 0 < ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x j - x i| := Finset.prod_pos fun i _ ↦
      Finset.prod_pos fun j hj ↦ abs_pos.mpr (sub_ne_zero.mpr (hinj.ne (Finset.mem_Ioi.mp hj).ne'))
    have hv1 := hv (x ∘ τ); dsimp only [Function.comp_apply] at hv1
    rw [habs_eq, hvτ, ← hv x] at hv1; exact mul_right_cancel₀ habs_pos.ne' (by linarith)
  · rw [Function.Injective] at hinj; push Not at hinj; obtain ⟨a, b, hab, hne⟩ := hinj
    have hz (y : Fin N → ℝ) (c d : Fin N) (hcd : c ≠ d) (hy : y c = y d) :
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ProbabilityTheory.realSign (y j - y i) = 0 := by
      rcases lt_or_gt_of_ne hcd with h | h <;>
        exact prod_eq_zero (mem_univ _) (prod_eq_zero (mem_Ioi.mpr h) (by simp [hy]))
    change ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ProbabilityTheory.realSign ((x ∘ τ) j - (x ∘ τ) i) = _
    rw [hz (x ∘ τ) (τ.symm a) (τ.symm b) (τ.symm.injective.ne hne) (by simp [hab]),
      hz x a b hne hab, mul_zero]

private lemma integral_eq_factorial_mul_setIntegral_orderedChamber {N : ℕ}
    {F : (Fin N → ℝ) → ℝ} (hF : Integrable F)
    (hsym : ∀ (τ : _root_.Equiv.Perm (Fin N)) (x : Fin N → ℝ), F (x ∘ τ) = F x) :
    ∫ x : Fin N → ℝ, F x =
      (N.factorial : ℝ) * ∫ x in NonIntersectingWalks.orderedChamber N, F x := by
  classical
  let Δ : _root_.Equiv.Perm (Fin N) → Set (Fin N → ℝ) := fun τ ↦ {x | StrictMono (x ∘ τ)}
  have he_app (τ : _root_.Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
      (MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℝ) τ.symm) x = x ∘ τ := funext fun i ↦ by
    change (Equiv.piCongrLeft (fun _ : Fin N ↦ ℝ) τ.symm x) i = x (τ i)
    simpa using Equiv.piCongrLeft_apply_apply (P := fun _ : Fin N ↦ ℝ) τ.symm x (τ i)
  have hpre (τ : _root_.Equiv.Perm (Fin N)) : Δ τ =
      (MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℝ) τ.symm) ⁻¹'
        NonIntersectingWalks.orderedChamber N := by ext x; simp [Δ, he_app]
  have hΔm (τ : _root_.Equiv.Perm (Fin N)) : MeasurableSet (Δ τ) :=
    hpre τ ▸ (measurableSet_orderedChamber_local N).preimage (MeasurableEquiv.measurable _)
  have hdisj : ((univ : Finset (_root_.Equiv.Perm (Fin N))) : Set _).PairwiseDisjoint Δ := by
    intro τ₁ _ τ₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro x h₁ h₂
    let ρ : _root_.Equiv.Perm (Fin N) := τ₁.symm * τ₂
    have hρ : StrictMono (ρ : Fin N → Fin N) := fun a b hab ↦
      h₁.lt_iff_lt.mp (by simpa [ρ, _root_.Equiv.Perm.coe_mul] using h₂ hab)
    refine hne (inv_mul_eq_one.mp (?_ : ρ = 1)); ext i; by_contra hne'
    have hs1 : ∑ k : Fin N, (ρ k).val = ∑ k : Fin N, k.val := Equiv.sum_comp ρ Fin.val
    have hs2 := Finset.sum_lt_sum (fun k _ ↦ show k.val ≤ (ρ k).val from hρ.id_le k)
      ⟨i, mem_univ i, lt_of_le_of_ne (hρ.id_le i) (Ne.symm hne')⟩; omega
  have hcompl : volume (⋃ τ ∈ (univ : Finset (_root_.Equiv.Perm (Fin N))), Δ τ)ᶜ = 0 := by
    let diag := ⋃ p : {p : Fin N × Fin N // p.1 ≠ p.2}, {x : Fin N → ℝ | x p.1.1 = x p.1.2}
    have hdiag : volume diag = 0 := measure_iUnion_null fun ⟨⟨i, j⟩, hij⟩ ↦ by
      let S : Submodule ℝ (Fin N → ℝ) :=
        { carrier := {x | x i = x j}
          add_mem' := fun ha hb ↦ by
            simp only [Set.mem_ofPred_eq, Pi.add_apply] at ha hb ⊢; linarith
          zero_mem' := rfl
          smul_mem' := fun _ _ ha ↦ by
            simp only [Set.mem_ofPred_eq, Pi.smul_apply] at ha ⊢; rw [ha] }
      exact Measure.addHaar_submodule volume S fun htop ↦ by
        have hv : Function.update (0 : Fin N → ℝ) i 1 ∈ S := htop ▸ Submodule.mem_top
        simp [S, hij.symm] at hv
    refine measure_mono_null (fun x hx ↦ ?_) hdiag
    rw [Set.mem_compl_iff] at hx; by_contra hno
    simp only [diag, Set.mem_iUnion, Set.mem_ofPred_eq, Subtype.exists, Prod.exists,
      not_exists] at hno
    have hinj : Function.Injective x := fun a b hab ↦ by by_contra hne; exact hno a b hne hab
    exact hx (Set.mem_biUnion (mem_univ (Tuple.sort x))
      ((Tuple.monotone_sort x).strictMono_of_injective (hinj.comp (Tuple.sort x).injective)))
  have hterm (τ : _root_.Equiv.Perm (Fin N)) :
      ∫ x in Δ τ, F x = ∫ x in NonIntersectingWalks.orderedChamber N, F x := by
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℝ) τ.symm
    have hmp := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin N ↦ ℝ) τ.symm
    rw [hpre τ]
    exact (setIntegral_congr_fun (hpre τ ▸ hΔm τ) fun x _ ↦ by rw [he_app, hsym τ x]).trans
      (hmp.setIntegral_preimage_emb e.measurableEmbedding F (NonIntersectingWalks.orderedChamber N))
  rw [← setIntegral_univ, ← setIntegral_congr_set (ae_eq_univ.mpr hcompl),
    integral_biUnion_finset univ (fun τ _ ↦ hΔm τ) hdisj (fun _ _ ↦ hF.integrableOn)]
  simp_rw [hterm]; rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

private lemma abs_finset_prod_le_one {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (hu : ∀ a ∈ s, |u a| ≤ 1) : |∏ a ∈ s, u a| ≤ 1 :=
  Finset.prod_induction _ (fun v : ℝ ↦ |v| ≤ 1)
    (fun _ _ ha hb ↦ by
      rw [abs_mul]; exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans_eq (mul_one 1))
    (by simp) hu

/-- **General Even de Bruijn Identity on the Ordered Chamber**. -/
theorem setIntegral_orderedChamber_det_even {n : ℕ} {f : Fin (2 * n) → ℝ → ℝ}
    (hf : ∀ i, Integrable (f i)) :
    ∫ x in NonIntersectingWalks.orderedChamber (2 * n),
        (_root_.Matrix.of fun i j : Fin (2 * n) ↦ f i (x j)).det =
      (isAlternating_realSkewGram hf).pfaffian := by
  let F : (Fin (2 * n) → ℝ) → ℝ := fun x ↦ (_root_.Matrix.of fun i j ↦ f i (x j)).det *
    ∏ i : Fin (2 * n), ∏ j ∈ Finset.Ioi i, ProbabilityTheory.realSign (x j - x i)
  have hdeb := ProbabilityTheory.debruijn_integral_eq_pfaffian MeasurableSet.univ
    (f := f) (fun i ↦ (hf i).integrableOn)
  rw [show (Set.univ.pi fun _ : Fin (2 * n) ↦ (Set.univ : Set ℝ)) = Set.univ by ext x; simp,
    setIntegral_univ] at hdeb
  have hF_int : Integrable F := by
    have hdet := integrable_det_of_integrable hf
    have hms : Measurable fun x : Fin (2 * n) → ℝ ↦
        ∏ i : Fin (2 * n), ∏ j ∈ Finset.Ioi i, ProbabilityTheory.realSign (x j - x i) :=
      Finset.measurable_prod _ fun i _ ↦ Finset.measurable_prod _ fun j _ ↦
        ProbabilityTheory.measurable_realSign.comp
          ((measurable_pi_apply j).sub (measurable_pi_apply i))
    refine hdet.mono (hdet.aestronglyMeasurable.mul hms.aestronglyMeasurable)
      (.of_forall fun x ↦ ?_)
    dsimp only [F]; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) <|
      abs_finset_prod_le_one _ _ fun _ _ ↦ abs_finset_prod_le_one _ _ fun _ _ ↦
        ProbabilityTheory.abs_realSign_le_one _
  have hF_sym (τ : _root_.Equiv.Perm (Fin (2 * n))) (x : Fin (2 * n) → ℝ) : F (x ∘ τ) = F x := by
    dsimp only [F, Function.comp_apply]
    rw [show (_root_.Matrix.of fun i j ↦ f i (x (τ j))) =
      (_root_.Matrix.of fun i j ↦ f i (x j)).submatrix id τ from rfl, _root_.Matrix.det_permute',
      prod_realSign_comp_perm_local]
    have hsq : ((_root_.Equiv.Perm.sign τ : ℤ) : ℝ) ^ 2 = 1 := by
      rcases Int.units_eq_one_or (_root_.Equiv.Perm.sign τ) with h | h <;> simp [h]
    linear_combination ((_root_.Matrix.of fun i j ↦ f i (x j)).det *
      ∏ i : Fin (2 * n), ∏ j ∈ Finset.Ioi i, ProbabilityTheory.realSign (x j - x i)) * hsq
  change ((2 : ℝ) ^ n * ((2 * n).factorial : ℝ))⁻¹ * ∫ x : Fin (2 * n) → ℝ, F x = _ at hdeb
  rw [integral_eq_factorial_mul_setIntegral_orderedChamber hF_int hF_sym] at hdeb
  have hcham : ∫ x in NonIntersectingWalks.orderedChamber (2 * n), F x =
      ∫ x in NonIntersectingWalks.orderedChamber (2 * n),
        (_root_.Matrix.of fun i j : Fin (2 * n) ↦ f i (x j)).det :=
    setIntegral_congr_fun (measurableSet_orderedChamber_local (2 * n)) fun x hx ↦ by
      dsimp only [F]
      have h1 : (∏ i : Fin (2 * n),
          ∏ j ∈ Finset.Ioi i, ProbabilityTheory.realSign (x j - x i)) = 1 :=
        Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j hj ↦
          ProbabilityTheory.realSign_of_pos (sub_pos.mpr (hx (Finset.mem_Ioi.mp hj)))
      rw [h1, mul_one]
  have hSG_alt : (ProbabilityTheory.skewGram Set.univ f).IsAlternating := by
    have hT := ProbabilityTheory.skewGram_transpose (s := Set.univ) (f := f)
      fun i ↦ (hf i).integrableOn
    refine _root_.Matrix.isAlternating_iff.mpr ⟨hT, fun i ↦ ?_⟩
    have hi := congrFun (congrFun hT i) i; simp at hi; linarith
  have h2smul : realSkewGram f = (2 : ℝ) • ProbabilityTheory.skewGram Set.univ f := by
    ext i j; simp [realSkewInner_eq_two_mul_skewGram]
  rw [hcham] at hdeb
  rw [PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian (isAlternating_realSkewGram hf),
    h2smul, _root_.Matrix.pfaffian_smul,
    Matrix.pfaffian_eq_probabilityTheory_pfaffian hSG_alt, ← hdeb]
  have : ((2 * n).factorial : ℝ) ≠ 0 := by positivity
  have : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp

private noncomputable def unitBoxInd (R : ℕ) : ℝ → ℝ :=
  Set.indicator (Set.Ioo (R : ℝ) ((R : ℝ) + 1)) (fun _ ↦ (1 : ℝ))

private lemma integrable_unitBoxInd (R : ℕ) : Integrable (unitBoxInd R) :=
  (integrableOn_const (hs := by simp)).integrable_indicator measurableSet_Ioo

private lemma tendsto_realSkewInner_unitBoxInd {g : ℝ → ℝ} (hg : Integrable g) :
    Tendsto (fun R : ℕ ↦ realSkewInner g (unitBoxInd R)) atTop (nhds (∫ x : ℝ, g x)) := by
  have hF (R : ℕ) (x : ℝ) : (∫ y : ℝ, g x * ProbabilityTheory.realSign (y - x) * unitBoxInd R y) =
      g x * ∫ y in Set.Ioo (R : ℝ) ((R : ℝ) + 1), ProbabilityTheory.realSign (y - x) := by
    rw [← integral_indicator measurableSet_Ioo, ← integral_const_mul]
    exact integral_congr_ae <| .of_forall fun y ↦ by
      by_cases hy : y ∈ Set.Ioo (R : ℝ) ((R : ℝ) + 1) <;> simp [unitBoxInd, hy]
  refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖)
    (fun R ↦ (integrable_realSkewInner_prod hg (integrable_unitBoxInd R)).integral_prod_left
      |>.aestronglyMeasurable) hg.norm
    (fun R ↦ .of_forall fun x ↦ by
      rw [hF, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _)
        ((MeasureTheory.norm_setIntegral_le_of_norm_le_const (by simp) fun y _ ↦ by
          simpa using ProbabilityTheory.abs_realSign_le_one (y - x)).trans_eq
          (by simp [Real.volume_real_Ioo])))
    (.of_forall fun x ↦ tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨Nat.ceil x, fun R hR ↦ by
      have hxR : x ≤ (R : ℝ) := (Nat.le_ceil x).trans (by exact_mod_cast hR)
      dsimp only; rw [hF, setIntegral_congr_fun measurableSet_Ioo fun y hy ↦
        ProbabilityTheory.realSign_of_pos (sub_pos.mpr (hxR.trans_lt hy.1))]
      simp [Real.volume_real_Ioo]⟩))

private lemma tendsto_slice_integral {N : ℕ} {f : Fin N → ℝ → ℝ} (hf : ∀ i, Integrable (f i))
    (k : Fin (N + 1)) {L : (Fin N → ℝ) → ℝ}
    (hlim : ∀ y : Fin N → ℝ, ∃ R₀ : ℕ, ∀ R ≥ R₀,
      (∫ t : ℝ, Set.indicator (NonIntersectingWalks.orderedChamber (N + 1)) (fun _ ↦ (1 : ℝ))
        (Fin.insertNth (α := fun _ ↦ ℝ) k t y) * unitBoxInd R t) *
        (_root_.Matrix.of fun i j : Fin N ↦ f i (y j)).det = L y) :
    Tendsto (fun R : ℕ ↦ ∫ x in NonIntersectingWalks.orderedChamber (N + 1),
      unitBoxInd R (x k) * (_root_.Matrix.of fun i j : Fin N ↦ f i (x (k.succAbove j))).det)
      atTop (nhds (∫ y : Fin N → ℝ, L y)) := by
  let D : (Fin N → ℝ) → ℝ := fun y ↦ (_root_.Matrix.of fun i j : Fin N ↦ f i (y j)).det
  have hD_int : Integrable D volume := integrable_det_of_integrable hf
  let ek := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) k
  have hmp := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) k).symm
  have hslice (R : ℕ) : ∫ x in NonIntersectingWalks.orderedChamber (N + 1),
      unitBoxInd R (x k) * D (fun j ↦ x (k.succAbove j)) =
      ∫ y : Fin N → ℝ, (∫ t : ℝ, Set.indicator (NonIntersectingWalks.orderedChamber (N + 1))
        (fun _ ↦ (1 : ℝ)) (Fin.insertNth (α := fun _ ↦ ℝ) k t y) * unitBoxInd R t) * D y := by
    let H : ℝ × (Fin N → ℝ) → ℝ := fun p ↦
      (Set.indicator (NonIntersectingWalks.orderedChamber (N + 1))
        (fun _ ↦ (1 : ℝ)) (Fin.insertNth (α := fun _ ↦ ℝ) k p.1 p.2) * unitBoxInd R p.1) * D p.2
    have hH_int : Integrable H (volume.prod volume) := by
      have hbase := (integrable_unitBoxInd R).mul_prod hD_int
      have hmeas : Measurable fun p : ℝ × (Fin N → ℝ) ↦ Set.indicator
          (NonIntersectingWalks.orderedChamber (N + 1)) (fun _ ↦ (1 : ℝ))
          (Fin.insertNth (α := fun _ ↦ ℝ) k p.1 p.2) :=
        (measurable_const.indicator (measurableSet_orderedChamber_local (N + 1))).comp
          ek.symm.measurable
      refine hbase.mono ((hmeas.aestronglyMeasurable.mul hbase.aestronglyMeasurable).congr
        (.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)) (.of_forall fun p ↦ ?_)
      dsimp only [H]; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, mul_assoc]
      refine mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ?_
      by_cases hp : Fin.insertNth (α := fun _ ↦ ℝ) k p.1 p.2 ∈
        NonIntersectingWalks.orderedChamber (N + 1) <;> simp [hp]
    rw [← integral_indicator (measurableSet_orderedChamber_local (N + 1)),
      ← hmp.integral_comp ek.symm.measurableEmbedding]
    have hcomp : (fun p : ℝ × (Fin N → ℝ) ↦ Set.indicator
        (NonIntersectingWalks.orderedChamber (N + 1))
        (fun x ↦ unitBoxInd R (x k) * D (fun j ↦ x (k.succAbove j))) (ek.symm p)) = H := by
      ext ⟨t, y⟩; change Set.indicator _ _ (Fin.insertNth (α := fun _ ↦ ℝ) k t y) = _
      by_cases hm : Fin.insertNth (α := fun _ ↦ ℝ) k t y ∈
        NonIntersectingWalks.orderedChamber (N + 1) <;> simp [H, hm, D]
    rw [hcomp, show (volume : Measure (ℝ × (Fin N → ℝ))) = volume.prod volume from rfl,
      MeasureTheory.integral_prod_symm H hH_int]
    exact integral_congr_ae <| .of_forall fun y ↦ integral_mul_const (D y) _
  change Tendsto (fun R : ℕ ↦ ∫ x in NonIntersectingWalks.orderedChamber (N + 1),
    unitBoxInd R (x k) * D (fun j ↦ x (k.succAbove j))) atTop _; simp_rw [hslice]
  refine tendsto_integral_of_dominated_convergence (fun y ↦ ‖D y‖)
    (fun R ↦ (((measurable_const.indicator (measurableSet_orderedChamber_local (N + 1))).comp
      (ek.symm.measurable.comp measurable_swap)).mul
      ((measurable_const.indicator measurableSet_Ioo).comp measurable_snd)
      |>.stronglyMeasurable.integral_prod_right.aestronglyMeasurable.mul
      hD_int.aestronglyMeasurable)) hD_int.norm
    (fun R ↦ .of_forall fun y ↦ by
      rw [norm_mul]; refine mul_le_of_le_one_left (norm_nonneg _) ?_
      have heq : (fun t : ℝ ↦ Set.indicator (NonIntersectingWalks.orderedChamber (N + 1))
          (fun _ ↦ (1 : ℝ)) (Fin.insertNth (α := fun _ ↦ ℝ) k t y) * unitBoxInd R t) =
          Set.indicator (Set.Ioo (R : ℝ) ((R : ℝ) + 1)) fun t ↦ Set.indicator
            (NonIntersectingWalks.orderedChamber (N + 1)) (fun _ ↦ (1 : ℝ))
            (Fin.insertNth (α := fun _ ↦ ℝ) k t y) := by
        ext t; by_cases ht : t ∈ Set.Ioo (R : ℝ) ((R : ℝ) + 1) <;> simp [unitBoxInd, ht]
      rw [heq, integral_indicator measurableSet_Ioo]
      refine (MeasureTheory.norm_setIntegral_le_of_norm_le_const (C := 1) (by simp) fun t _ ↦ ?_)
        |>.trans (by simp [Real.volume_real_Ioo])
      by_cases h : Fin.insertNth (α := fun _ ↦ ℝ) k t y ∈
        NonIntersectingWalks.orderedChamber (N + 1) <;> simp [h])
    (.of_forall fun y ↦ let ⟨R₀, hR₀⟩ := hlim y
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨R₀, fun R hR ↦ (hR₀ R hR).symm⟩))

/-- **General Odd de Bruijn Identity on the Ordered Chamber**. -/
theorem setIntegral_orderedChamber_det_odd {n : ℕ} {f : Fin (2 * n + 1) → ℝ → ℝ}
    (hf : ∀ i, Integrable (f i)) :
    ∫ x in NonIntersectingWalks.orderedChamber (2 * n + 1),
        (_root_.Matrix.of fun i j : Fin (2 * n + 1) ↦ f i (x j)).det =
      ((isAlternating_oddSkewGram hf).submatrix
        (finCongr (by omega : 2 * (n + 1) = (2 * n + 1) + 1))).pfaffian := by
  let N := 2 * n + 1; have hdim : 2 * (n + 1) = N + 1 := by omega
  let g : ℕ → Fin (2 * (n + 1)) → ℝ → ℝ := fun R i ↦ snocFn f (unitBoxInd R) (finCongr hdim i)
  have hg (R : ℕ) : ∀ i, Integrable (g R i) :=
    fun i ↦ integrable_snocFn hf (integrable_unitBoxInd R) (finCongr hdim i)
  have hrhs : Tendsto (fun R : ℕ ↦ (isAlternating_realSkewGram (hg R)).pfaffian) atTop
      (nhds (((isAlternating_oddSkewGram hf).submatrix (finCongr hdim)).pfaffian)) := by
    have hentry (a b : Fin (2 * (n + 1))) : Tendsto (fun R : ℕ ↦ realSkewGram (g R) a b) atTop
        (nhds ((oddSkewGram f).submatrix (finCongr hdim) (finCongr hdim) a b)) := by
      change Tendsto (fun R ↦ realSkewInner (snocFn f (unitBoxInd R) (finCongr hdim a))
        (snocFn f (unitBoxInd R) (finCongr hdim b))) atTop
        (nhds (oddSkewGram f (finCongr hdim a) (finCongr hdim b)))
      refine Fin.lastCases ?_ (fun i ↦ ?_) (finCongr hdim a) <;>
        refine Fin.lastCases ?_ (fun j ↦ ?_) (finCongr hdim b)
      · rw [oddSkewGram_last_last]; exact tendsto_const_nhds.congr fun R ↦ by
          rw [snocFn_last, realSkewInner_self]
      · rw [oddSkewGram_last_castSucc]
        refine (tendsto_realSkewInner_unitBoxInd (hf j)).neg.congr fun R ↦ ?_
        rw [snocFn_last, snocFn_castSucc, realSkewInner_swap (integrable_unitBoxInd R) (hf j)]
      · rw [oddSkewGram_castSucc_last]; exact (tendsto_realSkewInner_unitBoxInd (hf i)).congr
          fun R ↦ by rw [snocFn_last, snocFn_castSucc]
      · rw [oddSkewGram_castSucc_castSucc]; simp_rw [snocFn_castSucc]; exact tendsto_const_nhds
    simp_rw [← Matrix.IsAlternating.oneFactorPfaffian_eq_pfaffian, Matrix.oneFactorPfaffian_def]
    exact tendsto_finsetSum _ fun π _ ↦ (tendsto_finsetProd _ fun p _ ↦ hentry p.1 p.2).const_mul _
  let D : (Fin N → ℝ) → ℝ := fun y ↦ (_root_.Matrix.of fun i j : Fin N ↦ f i (y j)).det
  have hD_int : Integrable D volume := integrable_det_of_integrable hf
  let lastN : Fin N := Fin.last (2 * n)
  have hca (y : Fin N → ℝ) (t : ℝ) (c : Fin N) :
      Fin.insertNth (α := fun _ ↦ ℝ) (Fin.last N) t y c.castSucc = y c := by
    rw [show c.castSucc = (Fin.last N).succAbove c from
      (Fin.succAbove_of_castSucc_lt (Fin.last N) c c.isLt).symm, Fin.insertNth_apply_succAbove]
  have hterm_last : Tendsto (fun R : ℕ ↦ (-1 : ℝ) ^ (N + (Fin.last N : ℕ)) *
      ∫ x in NonIntersectingWalks.orderedChamber (N + 1),
        unitBoxInd R (x (Fin.last N)) * D (fun j ↦ x ((Fin.last N).succAbove j)))
      atTop (nhds (∫ y in NonIntersectingWalks.orderedChamber N, D y)) := by
    have hsign : (-1 : ℝ) ^ (N + (Fin.last N : ℕ)) = 1 := by
      rw [Fin.val_last, show N + N = 2 * N by omega, pow_mul, neg_one_sq, one_pow]
    simp_rw [hsign, one_mul]; rw [← integral_indicator (measurableSet_orderedChamber_local N)]
    refine tendsto_slice_integral hf (Fin.last N) fun y ↦ ⟨Nat.ceil (y lastN), fun R hR ↦ ?_⟩
    have hyR : y lastN ≤ (R : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hR)
    by_cases hy : y ∈ NonIntersectingWalks.orderedChamber N
    · have heq : (fun t : ℝ ↦ Set.indicator (NonIntersectingWalks.orderedChamber (N + 1))
          (fun _ ↦ (1 : ℝ)) (Fin.insertNth (α := fun _ ↦ ℝ) (Fin.last N) t y) *
            unitBoxInd R t) = unitBoxInd R := by
        ext t; dsimp only [unitBoxInd]; by_cases ht : t ∈ Set.Ioo (R : ℝ) ((R : ℝ) + 1)
        · have hmem : Fin.insertNth (α := fun _ ↦ ℝ) (Fin.last N) t y ∈
              NonIntersectingWalks.orderedChamber (N + 1) := fun a b hab ↦ by
            rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl
            · rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
              · rw [hca y t a', hca y t b']; exact hy (Fin.castSucc_lt_castSucc_iff.mp hab)
              · rw [hca y t a', Fin.insertNth_apply_same]
                exact (hy.monotone (Fin.le_last a')).trans_lt (hyR.trans_lt ht.1)
            · exact (not_lt.mpr (Fin.le_last b) hab).elim
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem ht, one_mul]
        · rw [Set.indicator_of_notMem ht, mul_zero]
      rw [heq, show ∫ t : ℝ, unitBoxInd R t = 1 by simp [unitBoxInd, Real.volume_real_Ioo],
        one_mul, Set.indicator_of_mem hy]
    · have hnot (t : ℝ) : Fin.insertNth (α := fun _ ↦ ℝ) (Fin.last N) t y ∉
          NonIntersectingWalks.orderedChamber (N + 1) := fun hm ↦ hy fun a b hab ↦ by
        simpa [hca y t] using hm (Fin.castSucc_lt_castSucc_iff.mpr hab)
      rw [show (fun t : ℝ ↦ Set.indicator (NonIntersectingWalks.orderedChamber (N + 1))
          (fun _ ↦ (1 : ℝ)) (Fin.insertNth (α := fun _ ↦ ℝ) (Fin.last N) t y) * unitBoxInd R t) =
        fun _ ↦ 0 from funext fun t ↦ by rw [Set.indicator_of_notMem (hnot t), zero_mul],
        integral_zero, zero_mul, Set.indicator_of_notMem hy]
  have hterm_lt (m : Fin N) : Tendsto (fun R : ℕ ↦ (-1 : ℝ) ^ (N + (m.castSucc : ℕ)) *
      ∫ x in NonIntersectingWalks.orderedChamber (N + 1),
        unitBoxInd R (x m.castSucc) * D (fun j ↦ x (m.castSucc.succAbove j))) atTop (nhds 0) := by
    rw [← mul_zero ((-1 : ℝ) ^ (N + (m.castSucc : ℕ))), ← integral_zero (Fin N → ℝ) ℝ]
    refine (tendsto_slice_integral hf m.castSucc fun y ↦
      ⟨Nat.ceil (y lastN), fun R hR ↦ ?_⟩).const_mul _
    have hyR : y lastN ≤ (R : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hR)
    have hz (t : ℝ) : Set.indicator (NonIntersectingWalks.orderedChamber (N + 1)) (fun _ ↦ (1 : ℝ))
        (Fin.insertNth (α := fun _ ↦ ℝ) m.castSucc t y) * unitBoxInd R t = 0 := by
      dsimp only [unitBoxInd]; by_cases ht : t ∈ Set.Ioo (R : ℝ) ((R : ℝ) + 1)
      · have hnot : Fin.insertNth (α := fun _ ↦ ℝ) m.castSucc t y ∉
            NonIntersectingWalks.orderedChamber (N + 1) := fun hm ↦ by
          have hle := Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last m)
          have hlt := hm (lt_of_le_of_lt hle (Fin.castSucc_lt_succ (i := lastN)))
          rw [Fin.insertNth_apply_same, ← Fin.succAbove_of_le_castSucc m.castSucc lastN hle,
            Fin.insertNth_apply_succAbove] at hlt; linarith [ht.1]
        rw [Set.indicator_of_notMem hnot, zero_mul]
      · rw [Set.indicator_of_notMem ht, mul_zero]
    rw [show (fun t : ℝ ↦ Set.indicator (NonIntersectingWalks.orderedChamber (N + 1))
        (fun _ ↦ (1 : ℝ)) (Fin.insertNth (α := fun _ ↦ ℝ) m.castSucc t y) * unitBoxInd R t) =
      fun _ ↦ 0 from funext hz, integral_zero, zero_mul]
  have hlhs_sum (R : ℕ) : (∫ x in NonIntersectingWalks.orderedChamber (2 * (n + 1)),
      (_root_.Matrix.of fun i j : Fin (2 * (n + 1)) ↦ g R i (x j)).det) =
      ∑ k : Fin (N + 1), (-1 : ℝ) ^ (N + (k : ℕ)) *
        ∫ x in NonIntersectingWalks.orderedChamber (N + 1),
          unitBoxInd R (x k) * D (fun j ↦ x (k.succAbove j)) := by
    have hexp (x : Fin (N + 1) → ℝ) :
        (_root_.Matrix.of fun i j : Fin (N + 1) ↦ snocFn f (unitBoxInd R) i (x j)).det =
        ∑ k : Fin (N + 1), (-1 : ℝ) ^ (N + (k : ℕ)) * unitBoxInd R (x k) *
          (_root_.Matrix.of fun i j : Fin N ↦ f i (x (k.succAbove j))).det := by
      rw [_root_.Matrix.det_succ_row _ (Fin.last N)]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsa : (Fin.last N).succAbove = Fin.castSucc :=
        funext fun i ↦ Fin.succAbove_of_castSucc_lt (Fin.last N) i i.isLt
      simp only [Fin.val_last, _root_.Matrix.of_apply, hsa]
      rw [snocFn_last, show (_root_.Matrix.of fun i j : Fin (N + 1) ↦
        snocFn f (unitBoxInd R) i (x j)).submatrix Fin.castSucc k.succAbove =
        _root_.Matrix.of fun i j : Fin N ↦ f i (x (k.succAbove j)) from by
          ext i j; simp [snocFn_castSucc]]
    change (∫ x in NonIntersectingWalks.orderedChamber (N + 1),
      (_root_.Matrix.of fun i j : Fin (N + 1) ↦ snocFn f (unitBoxInd R) i (x j)).det) = _
    simp_rw [hexp]
    let ek (k : Fin (N + 1)) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) k
    rw [integral_finsetSum univ fun k _ ↦
      ((((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) k
        |>.integrable_comp_emb (ek k).measurableEmbedding).mpr
        ((integrable_unitBoxInd R).mul_prod hD_int)).const_mul ((-1 : ℝ) ^ (N + (k : ℕ)))).congr
        (.of_forall fun x ↦ by
          change (-1 : ℝ) ^ (N + (k : ℕ)) * (unitBoxInd R (x k) * D fun j ↦ x (k.succAbove j)) = _
          ring)).integrableOn]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; simp_rw [mul_assoc, integral_const_mul]; rfl
  have hlhs : Tendsto (fun R : ℕ ↦ ∫ x in NonIntersectingWalks.orderedChamber (2 * (n + 1)),
      (_root_.Matrix.of fun i j : Fin (2 * (n + 1)) ↦ g R i (x j)).det) atTop
      (nhds (∫ y in NonIntersectingWalks.orderedChamber N, D y)) := by
    simp_rw [hlhs_sum, Fin.sum_univ_castSucc]
    simpa using (tendsto_finsetSum univ fun m _ ↦ hterm_lt m).add hterm_last
  exact tendsto_nhds_unique (hlhs.congr fun R ↦ setIntegral_orderedChamber_det_even (hg R)) hrhs

/-! ### 3. Partition Functions and Non-Intersecting Brownian Specialization -/

/-- Even-order normalization factor `Z_{2n}(ψ) = Pf(realSkewGram (ψ_0, ..., ψ_{2n-1}))`. -/
noncomputable def skewZEven (ψ : ℕ → ℝ → ℝ) (n : ℕ) : ℝ :=
  (realSkewGram (fun i : Fin (2 * n) ↦ ψ i)).pfaffian

@[simp] theorem skewZEven_zero (ψ : ℕ → ℝ → ℝ) : skewZEven ψ 0 = 1 :=
  _root_.Matrix.pfaffian_zero_dim _

theorem skewZEven_one (ψ : ℕ → ℝ → ℝ) : skewZEven ψ 1 = realSkewInner (ψ 0) (ψ 1) :=
  _root_.Matrix.pfaffian_fin_two _

/-- Odd-order normalization factor `Z_{2n+1}(ψ) = Pf(oddSkewGram (ψ_0, ..., ψ_{2n}))`. -/
noncomputable def skewZOdd (ψ : ℕ → ℝ → ℝ) (n : ℕ) : ℝ :=
  ((oddSkewGram (fun i : Fin (2 * n + 1) ↦ ψ i)).submatrix
    (finCongr (by omega : 2 * (n + 1) = (2 * n + 1) + 1))
    (finCongr (by omega : 2 * (n + 1) = (2 * n + 1) + 1))).pfaffian

/-- Family of 1D Brownian transition densities `ψ_i(x) = p(α_i, x; T)`. -/
noncomputable def brownianPsi (α : ℕ → ℝ) (T : ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  NonIntersectingWalks.brownianKernel (α i) x T

@[simp, grind =] theorem brownianPsi_apply (α : ℕ → ℝ) (T : ℝ) (i : ℕ) (x : ℝ) :
    brownianPsi α T i x = NonIntersectingWalks.brownianKernel (α i) x T := rfl

/-- Integrability of `brownianPsi α T i` for `0 < T`. -/
theorem integrable_brownianPsi (α : ℕ → ℝ) {T : ℝ} (hT : 0 < T) (i : ℕ) :
    Integrable (brownianPsi α T i) := NonIntersectingWalks.integrable_brownianKernel (α i) hT

/-- Unit integral `∫ x : ℝ, brownianPsi α T i x = 1` for `0 < T`. -/
theorem integral_brownianPsi (α : ℕ → ℝ) {T : ℝ} (hT : 0 < T) (i : ℕ) :
    ∫ x : ℝ, brownianPsi α T i x = 1 := NonIntersectingWalks.integral_brownianKernel (α i) hT

/-- Two-point Brownian skew weight `Q_ℝ(a, b; T) = ⟨p(a, ·; T), p(b, ·; T)⟩_ℝ`. -/
noncomputable def brownianQ (a b T : ℝ) : ℝ :=
  realSkewInner (fun x ↦ NonIntersectingWalks.brownianKernel a x T)
    (fun y ↦ NonIntersectingWalks.brownianKernel b y T)

@[simp] theorem brownianQ_self (a T : ℝ) : brownianQ a a T = 0 := realSkewInner_self _

/-- Skew-symmetry `brownianQ a b T = -brownianQ b a T` for `0 < T`. -/
theorem brownianQ_swap (a b : ℝ) {T : ℝ} (hT : 0 < T) : brownianQ a b T = -brownianQ b a T :=
  realSkewInner_swap (NonIntersectingWalks.integrable_brownianKernel a hT)
    (NonIntersectingWalks.integrable_brownianKernel b hT)

/-- Even Brownian partition function `Z_{2n}` as the Pfaffian of `(Q_ℝ(α_i, α_j; T))`. -/
noncomputable def brownianZEven (α : ℕ → ℝ) (T : ℝ) (n : ℕ) : ℝ := skewZEven (brownianPsi α T) n

/-- Odd Brownian partition function `Z_{2n+1}` as the bordered `(2n + 2) × (2n + 2)` Pfaffian
(with bottom-left block `-Q_ℝ(α_k)`, correcting the missing minus sign on line 599). -/
noncomputable def brownianZOdd (α : ℕ → ℝ) (T : ℝ) (n : ℕ) : ℝ := skewZOdd (brownianPsi α T) n

/-- Ordered-chamber determinant integral representation of `brownianZEven α T n` for `0 < T`. -/
theorem brownianZEven_eq_integral (α : ℕ → ℝ) {T : ℝ} (hT : 0 < T) (n : ℕ) :
    brownianZEven α T n = ∫ x in NonIntersectingWalks.orderedChamber (2 * n),
      (_root_.Matrix.of fun i j : Fin (2 * n) ↦
        NonIntersectingWalks.brownianKernel (α i) (x j) T).det := by
  have hf := fun i : Fin (2 * n) ↦ integrable_brownianPsi α hT i
  rw [brownianZEven, skewZEven,
    ← PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian (isAlternating_realSkewGram hf),
    ← setIntegral_orderedChamber_det_even hf]; rfl

/-- Ordered-chamber determinant integral representation of `brownianZOdd α T n` for `0 < T`. -/
theorem brownianZOdd_eq_integral (α : ℕ → ℝ) {T : ℝ} (hT : 0 < T) (n : ℕ) :
    brownianZOdd α T n = ∫ x in NonIntersectingWalks.orderedChamber (2 * n + 1),
      (_root_.Matrix.of fun i j : Fin (2 * n + 1) ↦
        NonIntersectingWalks.brownianKernel (α i) (x j) T).det := by
  have hf := fun i : Fin (2 * n + 1) ↦ integrable_brownianPsi α hT i
  rw [brownianZOdd, skewZOdd, ← PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian
    ((isAlternating_oddSkewGram hf).submatrix
      (finCongr (by omega : 2 * (n + 1) = (2 * n + 1) + 1))),
    ← setIntegral_orderedChamber_det_odd hf]; rfl

/-- Strict positivity `0 < brownianQ a b T` whenever `0 < T` and `a < b`. -/
theorem brownianQ_pos_of_lt {a b T : ℝ} (hT : 0 < T) (hab : a < b) : 0 < brownianQ a b T := by
  let f : Fin (2 * 1) → ℝ → ℝ := ![fun x ↦ NonIntersectingWalks.brownianKernel a x T,
    fun y ↦ NonIntersectingWalks.brownianKernel b y T]
  have hf : ∀ i : Fin (2 * 1), Integrable (f i) := fun i ↦ by
    fin_cases i <;> exact NonIntersectingWalks.integrable_brownianKernel _ hT
  have heq : brownianQ a b T = ∫ x in NonIntersectingWalks.orderedChamber 2,
      (_root_.Matrix.of fun i j : Fin 2 ↦ f i (x j)).det := by
    rw [setIntegral_orderedChamber_det_even (n := 1) hf,
      PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian (isAlternating_realSkewGram hf),
      _root_.Matrix.pfaffian_fin_two]; rfl
  let g : (Fin 2 → ℝ) → ℝ := fun x ↦ (_root_.Matrix.of fun i j : Fin 2 ↦ f i (x j)).det
  have hpos : ∀ x ∈ NonIntersectingWalks.orderedChamber 2, 0 < g x := fun x hx ↦ by
    have hxlt : x 0 < x 1 := hx (by decide : (0 : Fin 2) < 1)
    dsimp only [g, f]; rw [_root_.Matrix.det_fin_two]
    simp only [_root_.Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, NonIntersectingWalks.brownianKernel_eq_of_pos _ _ hT]
    set c := (Real.sqrt (2 * Real.pi * T))⁻¹
    have h1 (u v : ℝ) : (c * Real.exp (-(u - a) ^ 2 / (2 * T))) *
        (c * Real.exp (-(v - b) ^ 2 / (2 * T))) =
        c ^ 2 * Real.exp ((-(u - a) ^ 2 - (v - b) ^ 2) / (2 * T)) := by
      rw [mul_mul_mul_comm, ← Real.exp_add, ← add_div]; ring_nf
    rw [h1 (x 0) (x 1), h1 (x 1) (x 0), ← mul_sub]
    refine mul_pos (by positivity) (sub_pos.mpr (Real.exp_lt_exp.mpr ?_))
    rw [div_lt_div_iff_of_pos_right (by positivity : 0 < 2 * T)]
    have := mul_pos (mul_pos zero_lt_two (sub_pos.mpr hab)) (sub_pos.mpr hxlt); linarith
  have hopen : IsOpen (NonIntersectingWalks.orderedChamber 2) := by
    rw [show NonIntersectingWalks.orderedChamber 2 = {x : Fin 2 → ℝ | x 0 < x 1} by
      ext x; exact ⟨fun h ↦ h (by decide),
        fun h i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩]
    exact isOpen_lt (continuous_apply 0) (continuous_apply 1)
  rw [heq, setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff'
      (measurableSet_orderedChamber_local 2)).mpr (Eventually.of_forall fun x hx ↦ (hpos x hx).le))
      (integrable_det_of_integrable hf).integrableOn,
    Set.inter_eq_right.mpr fun x hx ↦ (hpos x hx).ne']
  exact hopen.measure_pos volume
    ⟨![0, 1], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩

/-! ### 4. Skew-Orthogonal and Partial-Skew-Orthogonal Functions (Propositions 3.10 & 3.11) -/

/-- Bordered `(2m + 2) × (2m + 2)` skew-symmetric evaluation matrix
`[[realSkewGram φ, φ(x)], ...]`. -/
noncomputable def skewEvalMatrix {m : ℕ} (φ : Fin (2 * m + 1) → ℝ → ℝ) (x : ℝ) :
    _root_.Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ :=
  (Matrix.skewBlock (realSkewGram φ) (_root_.Matrix.of fun i (_ : Fin 1) ↦ φ i x) 0).submatrix
    (finCongr (by omega : 2 * (m + 1) = (2 * m + 1) + 1))
    (finCongr (by omega : 2 * (m + 1) = (2 * m + 1) + 1))

private lemma pfaffian_skewEvalMatrix_eq_sum {m : ℕ} {φ : Fin (2 * m + 1) → ℝ → ℝ}
    (hφ : ∀ i, Integrable (φ i)) (x : ℝ) :
    (skewEvalMatrix φ x).pfaffian = ∑ k : Fin (2 * m + 1), (-1 : ℝ) ^ (k : ℕ) *
      ((isAlternating_realSkewGram hφ).submatrix k.succAbove).pfaffian * φ k x := by
  have hdim : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  let hA := (Matrix.IsAlternating.skewBlock (isAlternating_realSkewGram hφ)
    (_root_.Matrix.of fun i (_ : Fin 1) ↦ φ i x) _root_.Matrix.isAlternating_zero).submatrix
    (finCongr hdim)
  rw [skewEvalMatrix, ← PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian hA,
    Matrix.IsAlternating.pfaffian_col_last]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : ((Matrix.skewBlock (realSkewGram φ) (_root_.Matrix.of fun i (_ : Fin 1) ↦ φ i x) 0)
      |>.submatrix (finCongr hdim) (finCongr hdim)) k.castSucc (Fin.last (2 * m + 1)) = φ k x := by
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

/-- Monic even-order skew-orthogonal function `P_{2n}(x)` (0-indexed). -/
noncomputable def skewOrthoPEven (ψ : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (skewZEven ψ n)⁻¹ * (skewEvalMatrix (fun i : Fin (2 * n + 1) ↦ ψ i) x).pfaffian

/-- Monic odd-order skew-orthogonal function `P_{2n+1}(x)` (repaired from lines 613–618). -/
noncomputable def skewOrthoPOdd (ψ : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (skewZEven ψ n)⁻¹ *
    (skewEvalMatrix
      (Fin.lastCases (motive := fun _ ↦ ℝ → ℝ) (ψ (2 * n + 1)) (fun i : Fin (2 * n) ↦ ψ i))
      x).pfaffian

/-- Integrability of `skewOrthoPEven ψ n`. -/
theorem integrable_skewOrthoPEven {ψ : ℕ → ℝ → ℝ} (hψ : ∀ i, Integrable (ψ i)) (n : ℕ) :
    Integrable (skewOrthoPEven ψ n) := by
  change Integrable fun x ↦ (skewZEven ψ n)⁻¹ *
    (skewEvalMatrix (fun i : Fin (2 * n + 1) ↦ ψ i) x).pfaffian
  simp_rw [pfaffian_skewEvalMatrix_eq_sum (fun i : Fin (2 * n + 1) ↦ hψ i)]
  exact (integrable_finsetSum (univ : Finset (Fin (2 * n + 1)))
    fun k _ ↦ (hψ k).const_mul _).const_mul _

/-- Integrability of `skewOrthoPOdd ψ n`. -/
theorem integrable_skewOrthoPOdd {ψ : ℕ → ℝ → ℝ} (hψ : ∀ i, Integrable (ψ i)) (n : ℕ) :
    Integrable (skewOrthoPOdd ψ n) := by
  let hbase := integrable_snocFn (fun i : Fin (2 * n) ↦ hψ i) (hψ (2 * n + 1))
  change Integrable fun x ↦ (skewZEven ψ n)⁻¹ * (skewEvalMatrix (snocFn _ _) x).pfaffian
  simp_rw [pfaffian_skewEvalMatrix_eq_sum hbase]
  exact (integrable_finsetSum univ fun k _ ↦ (hbase k).const_mul _).const_mul _

private lemma pfaffian_realSkewGram_snocFn_eq_zero {m : ℕ} {φ : Fin (2 * m + 1) → ℝ → ℝ}
    (hφ : ∀ i, Integrable (φ i)) {g : ℝ → ℝ} (hg : Integrable g) (i₀ : Fin (2 * m + 1))
    (heq : φ i₀ = g) :
    ((isAlternating_realSkewGram (integrable_snocFn hφ hg)).submatrix
      (finCongr (by omega : 2 * (m + 1) = (2 * m + 1) + 1))).pfaffian = 0 := by
  have hi₀ := i₀.isLt
  refine Matrix.IsAlternating.pfaffian_eq_zero_of_col_eq _
    (Fin.ne_of_val_ne (by simp; omega) : (⟨i₀.1, by omega⟩ : Fin (2 * (m + 1))) ≠
      Fin.last (2 * m + 1)) fun _ ↦ ?_
  change realSkewInner _ (snocFn φ g i₀.castSucc) =
    realSkewInner _ (snocFn φ g (Fin.last (2 * m + 1)))
  rw [snocFn_castSucc, snocFn_last, heq]

/-- Skew inner product of `skewOrthoPEven ψ n` with `ψ k` for `k ≤ 2 * n + 1`. -/
theorem realSkewInner_skewOrthoPEven_psi {ψ : ℕ → ℝ → ℝ} (hψ : ∀ i, Integrable (ψ i))
    {n : ℕ} (hZ : skewZEven ψ n ≠ 0) {k : ℕ} (hk : k ≤ 2 * n + 1) :
    realSkewInner (skewOrthoPEven ψ n) (ψ k) =
      if k = 2 * n + 1 then skewZEven ψ (n + 1) / skewZEven ψ n else 0 := by
  have hdim : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
  let hM := (isAlternating_realSkewGram
    (integrable_snocFn (fun i : Fin (2 * n + 1) ↦ hψ i) (hψ k))).submatrix (finCongr hdim)
  change realSkewInner (fun x ↦ _ * _) _ = _
  rw [realSkewInner_smul_left, realSkewInner_pfaffian_skewEvalMatrix (fun i ↦ hψ i) (hψ k),
    ← PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian hM]
  rcases Nat.lt_or_eq_of_le hk with hlt | rfl
  · rw [ite_eq_right hlt.ne,
      pfaffian_realSkewGram_snocFn_eq_zero (fun i ↦ hψ i) (hψ k) ⟨k, hlt⟩ rfl, mul_zero]
  · rw [ite_eq_left rfl]
    have hpf : hM.pfaffian = skewZEven ψ (n + 1) := by
      rw [skewZEven, ← PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian
        (isAlternating_realSkewGram fun i : Fin (2 * (n + 1)) ↦ hψ i)]
      refine _root_.Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun a b ↦ ?_
      have hφ (c : Fin (2 * (n + 1))) :
          snocFn (fun i : Fin (2 * n + 1) ↦ ψ i) (ψ (2 * n + 1)) (finCongr hdim c) = ψ c :=
        Fin.lastCases (by change snocFn _ _ (Fin.last _) = _; rw [snocFn_last]; rfl)
          (fun r ↦ by change snocFn _ _ r.castSucc = _; rw [snocFn_castSucc]; rfl) c
      change realSkewInner (snocFn _ _ (finCongr hdim a)) (snocFn _ _ (finCongr hdim b)) = _
      rw [hφ a, hφ b]; rfl
    rw [hpf]; field_simp [hZ]

/-- Skew inner product of `skewOrthoPOdd ψ n` with `ψ k` for `k ≤ 2 * n + 1`. -/
theorem realSkewInner_skewOrthoPOdd_psi {ψ : ℕ → ℝ → ℝ} (hψ : ∀ i, Integrable (ψ i))
    {n : ℕ} (hZ : skewZEven ψ n ≠ 0) {k : ℕ} (hk : k ≤ 2 * n + 1) :
    realSkewInner (skewOrthoPOdd ψ n) (ψ k) =
      if k = 2 * n then -skewZEven ψ (n + 1) / skewZEven ψ n else 0 := by
  let base := snocFn (fun i : Fin (2 * n) ↦ ψ i) (ψ (2 * n + 1))
  have hbase := integrable_snocFn (fun i : Fin (2 * n) ↦ hψ i) (hψ (2 * n + 1))
  have hdim : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
  let hM := (isAlternating_realSkewGram (integrable_snocFn hbase (hψ k))).submatrix (finCongr hdim)
  change realSkewInner (fun x ↦ (skewZEven ψ n)⁻¹ * (skewEvalMatrix base x).pfaffian) (ψ k) = _
  rw [realSkewInner_smul_left, realSkewInner_pfaffian_skewEvalMatrix hbase (hψ k),
    ← PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian hM]
  by_cases hk_eq : k = 2 * n
  · subst hk_eq; rw [ite_eq_left rfl]
    let a : Fin (2 * (n + 1)) := ⟨2 * n, by omega⟩
    let b : Fin (2 * (n + 1)) := Fin.last (2 * n + 1)
    have hcongr : (hM.submatrix (_root_.Equiv.swap a b)).pfaffian = skewZEven ψ (n + 1) := by
      rw [skewZEven, ← PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian
        (isAlternating_realSkewGram fun i : Fin (2 * (n + 1)) ↦ hψ i)]
      refine _root_.Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun u v ↦ ?_
      have hφ (c : Fin (2 * (n + 1))) :
          snocFn base (ψ (2 * n)) (finCongr hdim (_root_.Equiv.swap a b c)) = ψ c := by
        rcases eq_or_ne c a with rfl | hca
        · rw [_root_.Equiv.swap_apply_left]; exact snocFn_last _ _
        · rcases eq_or_ne c b with rfl | hcb
          · rw [_root_.Equiv.swap_apply_right]; change snocFn base _ (Fin.last _).castSucc = _
            rw [snocFn_castSucc]; exact snocFn_last _ _
          · rw [_root_.Equiv.swap_apply_of_ne_of_ne hca hcb]
            have hc_lt : c.1 < 2 * n := by
              have := c.isLt; have : c.1 ≠ 2 * n := fun h ↦ hca (Fin.ext h)
              have : c.1 ≠ 2 * n + 1 := fun h ↦ hcb (Fin.ext h); omega
            rw [show finCongr hdim c = (⟨c.1, hc_lt⟩ : Fin (2 * n)).castSucc.castSucc from
              Fin.ext rfl, snocFn_castSucc]; exact snocFn_castSucc _ _ _
      change realSkewInner (snocFn base _ (finCongr hdim (_root_.Equiv.swap a b u)))
        (snocFn base _ (finCongr hdim (_root_.Equiv.swap a b v))) = _; rw [hφ u, hφ v]; rfl
    have hswap := Matrix.IsAlternating.pfaffian_congr_swap hM
      (Fin.ne_of_val_ne (by simp [a, b]) : a ≠ b)
    rw [hcongr] at hswap
    rw [show hM.pfaffian = -skewZEven ψ (n + 1) by linarith]; field_simp [hZ]
  · rw [ite_eq_right hk_eq]
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · rw [pfaffian_realSkewGram_snocFn_eq_zero hbase (hψ k)
        (⟨k, by omega⟩ : Fin (2 * n)).castSucc (snocFn_castSucc _ _ _), mul_zero]
    · rw [pfaffian_realSkewGram_snocFn_eq_zero hbase (hψ (2 * n + 1))
        (Fin.last (2 * n)) (snocFn_last _ _), mul_zero]

private lemma realSkewInner_skewEvalMatrix_eq_zero {m : ℕ} {φ : Fin (2 * m + 1) → ℝ → ℝ}
    (hφ : ∀ i, Integrable (φ i)) (c : ℝ) {g : ℝ → ℝ} (hg : Integrable g)
    (horth : ∀ i : Fin (2 * m + 1), realSkewInner g (φ i) = 0) :
    realSkewInner (fun x ↦ c * (skewEvalMatrix φ x).pfaffian) g = 0 := by
  simp_rw [pfaffian_skewEvalMatrix_eq_sum hφ]
  rw [realSkewInner_smul_left, realSkewInner_finset_sum_left univ (fun k _ ↦ (hφ k).const_mul _) hg]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ ↦ ?_)
  rw [realSkewInner_smul_left, realSkewInner_swap (hφ k) hg, horth k, neg_zero, mul_zero]

/-- **Proposition 3.10 (even-even orthogonality)**: `⟨P_{2n}, P_{2m}⟩_ℝ = 0`. -/
theorem realSkewInner_skewOrthoPEven_even {ψ : ℕ → ℝ → ℝ} (hψ : ∀ i, Integrable (ψ i))
    {n m : ℕ} (hZn : skewZEven ψ n ≠ 0) (hZm : skewZEven ψ m ≠ 0) :
    realSkewInner (skewOrthoPEven ψ n) (skewOrthoPEven ψ m) = 0 := by
  have hstep {a b : ℕ} (hab : a < b) (hZb : skewZEven ψ b ≠ 0) :
      realSkewInner (skewOrthoPEven ψ a) (skewOrthoPEven ψ b) = 0 :=
    realSkewInner_skewEvalMatrix_eq_zero (fun i ↦ hψ i) _ (integrable_skewOrthoPEven hψ b)
      fun i ↦ by rw [realSkewInner_skewOrthoPEven_psi hψ hZb (by omega), ite_eq_right (by omega)]
  rcases lt_trichotomy n m with hlt | rfl | hgt
  · exact hstep hlt hZm
  · exact realSkewInner_self _
  · rw [realSkewInner_swap (integrable_skewOrthoPEven hψ n) (integrable_skewOrthoPEven hψ m),
      hstep hgt hZn, neg_zero]

/-- **Proposition 3.10 (odd-odd orthogonality)**: `⟨P_{2n+1}, P_{2m+1}⟩_ℝ = 0`. -/
theorem realSkewInner_skewOrthoPOdd_odd {ψ : ℕ → ℝ → ℝ} (hψ : ∀ i, Integrable (ψ i))
    {n m : ℕ} (hZn : skewZEven ψ n ≠ 0) (hZm : skewZEven ψ m ≠ 0) :
    realSkewInner (skewOrthoPOdd ψ n) (skewOrthoPOdd ψ m) = 0 := by
  have hstep {a b : ℕ} (hab : a < b) (hZb : skewZEven ψ b ≠ 0) :
      realSkewInner (skewOrthoPOdd ψ a) (skewOrthoPOdd ψ b) = 0 :=
    realSkewInner_skewEvalMatrix_eq_zero
      (integrable_snocFn (fun i : Fin (2 * a) ↦ hψ i) (hψ (2 * a + 1))) _
      (integrable_skewOrthoPOdd hψ b) fun i ↦ Fin.lastCases
        (by rw [snocFn_last, realSkewInner_skewOrthoPOdd_psi hψ hZb (by omega),
          ite_eq_right (by omega)])
        (fun r ↦ by rw [snocFn_castSucc, realSkewInner_skewOrthoPOdd_psi hψ hZb (by omega),
          ite_eq_right (by omega)]) i
  rcases lt_trichotomy n m with hlt | rfl | hgt
  · exact hstep hlt hZm
  · exact realSkewInner_self _
  · rw [realSkewInner_swap (integrable_skewOrthoPOdd hψ n) (integrable_skewOrthoPOdd hψ m),
      hstep hgt hZn, neg_zero]

/-- **Proposition 3.10 (even-odd skew-orthogonality)**:
`⟨P_{2n}, P_{2m+1}⟩_ℝ = (Z_{2n+2} / Z_{2n}) δ_{n,m}`. -/
theorem realSkewInner_skewOrthoPEven_odd {ψ : ℕ → ℝ → ℝ} (hψ : ∀ i, Integrable (ψ i))
    {n m : ℕ} (hZn : skewZEven ψ n ≠ 0) (hZm : skewZEven ψ m ≠ 0) :
    realSkewInner (skewOrthoPEven ψ n) (skewOrthoPOdd ψ m) =
      if n = m then skewZEven ψ (n + 1) / skewZEven ψ n else 0 := by
  rcases lt_trichotomy n m with hlt | rfl | hgt
  · rw [ite_eq_right hlt.ne]
    exact realSkewInner_skewEvalMatrix_eq_zero (fun i ↦ hψ i) _ (integrable_skewOrthoPOdd hψ m)
      fun i ↦ by rw [realSkewInner_skewOrthoPOdd_psi hψ hZm (by omega), ite_eq_right (by omega)]
  · rw [ite_eq_left rfl]
    let base := snocFn (fun i : Fin (2 * n) ↦ ψ i) (ψ (2 * n + 1))
    have hbase := integrable_snocFn (fun i : Fin (2 * n) ↦ hψ i) (hψ (2 * n + 1))
    change realSkewInner (skewOrthoPEven ψ n)
      (fun x ↦ (skewZEven ψ n)⁻¹ * (skewEvalMatrix base x).pfaffian) = _
    have hsum : (fun x ↦ (skewZEven ψ n)⁻¹ * (skewEvalMatrix base x).pfaffian) =
        fun x ↦ (skewZEven ψ n)⁻¹ * ∑ k : Fin (2 * n + 1), (-1 : ℝ) ^ (k : ℕ) *
          ((isAlternating_realSkewGram hbase).submatrix k.succAbove).pfaffian * base k x := by
      ext x; rw [pfaffian_skewEvalMatrix_eq_sum hbase]
    rw [hsum, realSkewInner_smul_right, realSkewInner_finset_sum_right univ
      (integrable_skewOrthoPEven hψ n) (fun k _ ↦ (hbase k).const_mul _), Fin.sum_univ_castSucc]
    have hzero : ∑ i : Fin (2 * n), realSkewInner (skewOrthoPEven ψ n) (fun x ↦
        (-1 : ℝ) ^ (i.castSucc : ℕ) *
          ((isAlternating_realSkewGram hbase).submatrix i.castSucc.succAbove).pfaffian *
            base i.castSucc x) = 0 := Finset.sum_eq_zero fun r _ ↦ by
      rw [realSkewInner_smul_right, show base r.castSucc = ψ r.1 from snocFn_castSucc _ _ r,
        realSkewInner_skewOrthoPEven_psi hψ hZn (k := r.1) (by omega), ite_eq_right (by omega),
        mul_zero]
    have hsub : ((isAlternating_realSkewGram hbase).submatrix
        (Fin.last (2 * n)).succAbove).pfaffian = skewZEven ψ n := by
      rw [skewZEven, ← PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian
        (isAlternating_realSkewGram fun i : Fin (2 * n) ↦ hψ i)]
      refine _root_.Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun a b ↦ ?_
      have hsa : (Fin.last (2 * n)).succAbove = Fin.castSucc :=
        funext fun i ↦ Fin.succAbove_of_castSucc_lt (Fin.last (2 * n)) i i.isLt
      change realSkewInner (base ((Fin.last (2 * n)).succAbove a))
        (base ((Fin.last (2 * n)).succAbove b)) = _
      rw [hsa, show base a.castSucc = ψ a.1 from snocFn_castSucc _ _ a,
        show base b.castSucc = ψ b.1 from snocFn_castSucc _ _ b]; rfl
    rw [hzero, zero_add, realSkewInner_smul_right, snocFn_last, Fin.val_last,
      show (-1 : ℝ) ^ (2 * n) = 1 by rw [pow_mul, neg_one_sq, one_pow], one_mul, hsub,
      realSkewInner_skewOrthoPEven_psi hψ hZn (k := 2 * n + 1) le_rfl, ite_eq_left rfl,
      inv_mul_cancel_left₀ hZn]
  · rw [ite_eq_right hgt.ne',
      realSkewInner_swap (integrable_skewOrthoPEven hψ n) (integrable_skewOrthoPOdd hψ m)]
    change -realSkewInner (fun x ↦ _ * (skewEvalMatrix (snocFn _ _) x).pfaffian) _ = 0
    rw [realSkewInner_skewEvalMatrix_eq_zero
      (integrable_snocFn (fun i : Fin (2 * m) ↦ hψ i) (hψ (2 * m + 1))) _
      (integrable_skewOrthoPEven hψ n) fun i ↦ Fin.lastCases
        (by rw [snocFn_last, realSkewInner_skewOrthoPEven_psi hψ hZn (by omega),
          ite_eq_right (by omega)])
        (fun r ↦ by rw [snocFn_castSucc, realSkewInner_skewOrthoPEven_psi hψ hZn (by omega),
          ite_eq_right (by omega)]) i, neg_zero]

/-- Brownian specialization of Proposition 3.10 (`⟨P_{2n}, P_{2m}⟩_ℝ = 0`). -/
theorem brownianSkewOrthoP_even_even (α : ℕ → ℝ) {T : ℝ} (hT : 0 < T) {n m : ℕ}
    (hZn : brownianZEven α T n ≠ 0) (hZm : brownianZEven α T m ≠ 0) :
    realSkewInner (skewOrthoPEven (brownianPsi α T) n)
      (skewOrthoPEven (brownianPsi α T) m) = 0 :=
  realSkewInner_skewOrthoPEven_even (integrable_brownianPsi α hT) hZn hZm

/-- Brownian specialization of Proposition 3.10 (`⟨P_{2n+1}, P_{2m+1}⟩_ℝ = 0`). -/
theorem brownianSkewOrthoP_odd_odd (α : ℕ → ℝ) {T : ℝ} (hT : 0 < T) {n m : ℕ}
    (hZn : brownianZEven α T n ≠ 0) (hZm : brownianZEven α T m ≠ 0) :
    realSkewInner (skewOrthoPOdd (brownianPsi α T) n)
      (skewOrthoPOdd (brownianPsi α T) m) = 0 :=
  realSkewInner_skewOrthoPOdd_odd (integrable_brownianPsi α hT) hZn hZm

/-- Brownian specialization of Proposition 3.10
(`⟨P_{2n}, P_{2m+1}⟩_ℝ = (Z_{2n+2} / Z_{2n}) δ_{n,m}`). -/
theorem brownianSkewOrthoP_even_odd (α : ℕ → ℝ) {T : ℝ} (hT : 0 < T) {n m : ℕ}
    (hZn : brownianZEven α T n ≠ 0) (hZm : brownianZEven α T m ≠ 0) :
    realSkewInner (skewOrthoPEven (brownianPsi α T) n)
      (skewOrthoPOdd (brownianPsi α T) m) =
      if n = m then brownianZEven α T (n + 1) / brownianZEven α T n else 0 :=
  realSkewInner_skewOrthoPEven_odd (integrable_brownianPsi α hT) hZn hZm

/-- Verbatim printed definition of `P_{2n+1}(x)` from lines 613–618 of `stembridge_Mar29.tex`. -/
noncomputable def skewOrthoPOddPrinted (ψ : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (skewZEven ψ n)⁻¹ *
    (Matrix.skewBlock
      (Matrix.skewBlock (realSkewGram (fun i : Fin (2 * n) ↦ ψ i))
        (_root_.Matrix.of fun i (_ : Fin 1) ↦ ψ i x) 0)
      (_root_.Matrix.of fun idx (_ : Fin 1) ↦ Fin.lastCases (motive := fun _ ↦ ℝ)
        (ψ (2 * n + 1) x) (fun i ↦ realSkewInner (ψ i) (ψ (2 * n + 1))) idx) 0 |>.submatrix
      (finCongr (by omega : 2 * (n + 1) = (2 * n + 1) + 1))
      (finCongr (by omega : 2 * (n + 1) = (2 * n + 1) + 1))).pfaffian

/-- Counterexample to the printed `P_{2n+1}(x)` formula (lines 613–618) on Brownian kernels. -/
theorem skewOrthoPOddPrinted_counterexample :
    let α : ℕ → ℝ := fun k ↦ (k : ℝ)
    brownianZEven α 1 1 ≠ 0 ∧
      realSkewInner (skewOrthoPEven (brownianPsi α 1) 0)
        (skewOrthoPOddPrinted (brownianPsi α 1) 1) = 2 * brownianQ 0 3 1 ∧
      realSkewInner (skewOrthoPEven (brownianPsi α 1) 0)
        (skewOrthoPOddPrinted (brownianPsi α 1) 1) ≠ 0 := by
  intro α; let ψ := brownianPsi α 1
  have hψ : ∀ i, Integrable (ψ i) := integrable_brownianPsi α zero_lt_one
  have hq (i j : ℕ) : realSkewInner (ψ i) (ψ j) = brownianQ (i : ℝ) (j : ℝ) 1 := rfl
  have hZ1 : brownianZEven α 1 1 = brownianQ 0 1 1 := by
    rw [brownianZEven, skewZEven_one]; simpa using hq 0 1
  have hQ01 : 0 < brownianQ 0 1 1 := brownianQ_pos_of_lt zero_lt_one zero_lt_one
  have hQ03 : 0 < brownianQ 0 3 1 := brownianQ_pos_of_lt zero_lt_one (by norm_num)
  have hP0 : skewOrthoPEven ψ 0 = ψ 0 := by
    ext x; rw [skewOrthoPEven, skewZEven_zero, inv_one, one_mul, _root_.Matrix.pfaffian_fin_two,
      skewEvalMatrix, _root_.Matrix.submatrix_apply,
      show finCongr (by omega : 2 * 1 = 1 + 1) 0 = Fin.castAdd 1 0 from rfl,
      show finCongr (by omega : 2 * 1 = 1 + 1) 1 = Fin.natAdd 1 0 from rfl,
      Matrix.skewBlock_castAdd_natAdd, _root_.Matrix.of_apply]; rfl
  have hP3 : skewOrthoPOddPrinted ψ 1 = fun x ↦ (brownianQ 0 1 1)⁻¹ *
      (brownianQ 0 1 1 * ψ 3 x - ψ 0 x * brownianQ 1 3 1 + brownianQ 0 3 1 * ψ 1 x) := by
    ext x; rw [skewOrthoPOddPrinted, show skewZEven ψ 1 = brownianQ 0 1 1 from hZ1,
      _root_.Matrix.pfaffian_fin_four]; congr 1
    let N3 := (Matrix.skewBlock (Matrix.skewBlock (realSkewGram (fun i : Fin 2 ↦ ψ i))
      (_root_.Matrix.of fun i (_ : Fin 1) ↦ ψ i x) 0)
      (_root_.Matrix.of fun idx (_ : Fin 1) ↦
        Fin.lastCases (motive := fun _ ↦ ℝ) (ψ 3 x) (fun i ↦ realSkewInner (ψ i) (ψ 3)) idx) 0)
      |>.submatrix (finCongr (by omega : 4 = (2 + 1) + 1)) (finCongr (by omega : 4 = (2 + 1) + 1))
    have hc (k : Fin 4) : finCongr (by omega : 4 = (2 + 1) + 1) k = match k with
        | 0 => Fin.castAdd 1 (Fin.castAdd 1 (0 : Fin 2))
        | 1 => Fin.castAdd 1 (Fin.castAdd 1 (1 : Fin 2))
        | 2 => Fin.castAdd 1 (Fin.natAdd 2 (0 : Fin 1))
        | 3 => Fin.natAdd 3 (0 : Fin 1) := by fin_cases k <;> rfl
    change N3 0 1 * N3 2 3 - N3 0 2 * N3 1 3 + N3 0 3 * N3 1 2 = _
    have h01 : N3 0 1 = brownianQ 0 1 1 := by
      dsimp only [N3]; rw [_root_.Matrix.submatrix_apply, hc 0, hc 1,
        Matrix.skewBlock_castAdd_castAdd, Matrix.skewBlock_castAdd_castAdd, realSkewGram_apply]
      simpa using hq 0 1
    have h02 : N3 0 2 = ψ 0 x := by
      dsimp only [N3]; rw [_root_.Matrix.submatrix_apply, hc 0, hc 2,
        Matrix.skewBlock_castAdd_castAdd, Matrix.skewBlock_castAdd_natAdd]; rfl
    have h12 : N3 1 2 = ψ 1 x := by
      dsimp only [N3]; rw [_root_.Matrix.submatrix_apply, hc 1, hc 2,
        Matrix.skewBlock_castAdd_castAdd, Matrix.skewBlock_castAdd_natAdd]; rfl
    have h03 : N3 0 3 = brownianQ 0 3 1 := by
      dsimp only [N3]; rw [_root_.Matrix.submatrix_apply, hc 0, hc 3,
        Matrix.skewBlock_castAdd_natAdd, _root_.Matrix.of_apply,
        show Fin.castAdd 1 (0 : Fin 2) = (0 : Fin 2).castSucc from Fin.ext rfl,
        Fin.lastCases_castSucc]; simpa using hq 0 3
    have h13 : N3 1 3 = brownianQ 1 3 1 := by
      dsimp only [N3]; rw [_root_.Matrix.submatrix_apply, hc 1, hc 3,
        Matrix.skewBlock_castAdd_natAdd, _root_.Matrix.of_apply,
        show Fin.castAdd 1 (1 : Fin 2) = (1 : Fin 2).castSucc from Fin.ext rfl,
        Fin.lastCases_castSucc]; simpa using hq 1 3
    have h23 : N3 2 3 = ψ 3 x := by
      dsimp only [N3]; rw [_root_.Matrix.submatrix_apply, hc 2, hc 3,
        Matrix.skewBlock_castAdd_natAdd, _root_.Matrix.of_apply,
        show Fin.natAdd 2 (0 : Fin 1) = Fin.last 2 from Fin.ext rfl, Fin.lastCases_last]
    rw [h01, h23, h02, h13, h03, h12]
  have hinner : realSkewInner (skewOrthoPEven ψ 0) (skewOrthoPOddPrinted ψ 1) =
      2 * brownianQ 0 3 1 := by
    rw [hP0, hP3, realSkewInner_smul_right]
    let t : Fin 3 → ℝ → ℝ := ![fun x ↦ brownianQ 0 1 1 * ψ 3 x,
      fun x ↦ (-brownianQ 1 3 1) * ψ 0 x, fun x ↦ brownianQ 0 3 1 * ψ 1 x]
    rw [show (fun x ↦ brownianQ 0 1 1 * ψ 3 x - ψ 0 x * brownianQ 1 3 1 +
        brownianQ 0 3 1 * ψ 1 x) = fun x ↦ ∑ i : Fin 3, t i x by
          ext x; simp [Fin.sum_univ_three, t]; ring,
      realSkewInner_finset_sum_right univ (hψ 0) fun i _ ↦ by
        fin_cases i <;> exact (hψ _).const_mul _]
    simp only [Fin.sum_univ_three, t, Matrix.cons_val_zero, Matrix.cons_val_one,
      show (![fun x ↦ brownianQ 0 1 1 * ψ 3 x, fun x ↦ (-brownianQ 1 3 1) * ψ 0 x,
        fun x ↦ brownianQ 0 3 1 * ψ 1 x] : Fin 3 → ℝ → ℝ) 2 =
        fun x ↦ brownianQ 0 3 1 * ψ 1 x from rfl,
      realSkewInner_smul_right, realSkewInner_self, hq 0 1, hq 0 3,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    have : brownianQ 0 1 1 ≠ 0 := hQ01.ne'; field_simp; ring
  exact ⟨hZ1 ▸ hQ01.ne', hinner, hinner ▸ (mul_pos zero_lt_two hQ03).ne'⟩

/-- Monic even-order partial-skew-orthogonal function `R_{2n}(x)` (identical to `P_{2n}(x)`). -/
noncomputable def partialSkewOrthoREven (ψ : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  skewOrthoPEven ψ n x

/-- Definitional unfolding of `partialSkewOrthoREven` matching lines 631–634. -/
theorem partialSkewOrthoREven_def (ψ : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) :
    partialSkewOrthoREven ψ n x =
      (skewZEven ψ n)⁻¹ * (skewEvalMatrix (fun i : Fin (2 * n + 1) ↦ ψ i) x).pfaffian := rfl

/-- Top-left `(2n + 3) × (2n + 3)` bordered matrix `[[0, w_{2n+2}], [-w_{2n+2}ᵀ, Q_{2n+2}]]`. -/
noncomputable def partialROddTopMatrix (ψ : ℕ → ℝ → ℝ) (n : ℕ) :
    _root_.Matrix (Fin (2 * n + 3)) (Fin (2 * n + 3)) ℝ :=
  (Matrix.skewBlock (0 : _root_.Matrix (Fin 1) (Fin 1) ℝ)
    (_root_.Matrix.of fun (_ : Fin 1) (j : Fin (2 * (n + 1))) ↦ ∫ x : ℝ, ψ j x)
    (realSkewGram (fun i : Fin (2 * (n + 1)) ↦ ψ i))).submatrix
    (finCongr (by omega : 2 * n + 3 = 1 + 2 * (n + 1)))
    (finCongr (by omega : 2 * n + 3 = 1 + 2 * (n + 1)))

/-- Bordered `(2n + 4) × (2n + 4)` matrix defining `R_{2n+1}(x)` (lines 635–640). -/
noncomputable def partialROddMatrix (ψ : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) :
    _root_.Matrix (Fin (2 * (n + 2))) (Fin (2 * (n + 2))) ℝ :=
  (Matrix.skewBlock (partialROddTopMatrix ψ n)
    (_root_.Matrix.of fun (idx : Fin (2 * n + 3)) (_ : Fin 1) ↦
      Fin.cases (motive := fun _ ↦ ℝ) 0 (fun j : Fin (2 * (n + 1)) ↦ ψ j x)
        (finCongr (by omega : 2 * n + 3 = (2 * (n + 1)) + 1) idx)) 0).submatrix
    (finCongr (by omega : 2 * (n + 2) = (2 * n + 3) + 1))
    (finCongr (by omega : 2 * (n + 2) = (2 * n + 3) + 1))

/-- Monic odd-order partial-skew-orthogonal function `R_{2n+1}(x)` (lines 635–640). -/
noncomputable def partialSkewOrthoROdd (ψ : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (skewZOdd ψ n)⁻¹ * (partialROddMatrix ψ n x).pfaffian

private lemma isAlternating_partialROddTopMatrix {ψ : ℕ → ℝ → ℝ}
    (hψ : ∀ i, Integrable (ψ i)) (n : ℕ) : (partialROddTopMatrix ψ n).IsAlternating :=
  (Matrix.IsAlternating.skewBlock _root_.Matrix.isAlternating_zero _
    (isAlternating_realSkewGram fun i : Fin (2 * (n + 1)) ↦ hψ i)).submatrix _

private lemma pfaffian_partialROdd_expand {ψ : ℕ → ℝ → ℝ} (hψ : ∀ i, Integrable (ψ i)) (n : ℕ)
    (w : Fin (2 * (n + 1)) → ℝ) :
    ((Matrix.skewBlock (partialROddTopMatrix ψ n)
      (_root_.Matrix.of fun (idx : Fin (2 * n + 3)) (_ : Fin 1) ↦
        Fin.cases (motive := fun _ ↦ ℝ) 0 w
          (finCongr (by omega : 2 * n + 3 = (2 * (n + 1)) + 1) idx)) 0).submatrix
      (finCongr (by omega : 2 * (n + 2) = (2 * n + 3) + 1))
      (finCongr (by omega : 2 * (n + 2) = (2 * n + 3) + 1))).pfaffian =
      ∑ j : Fin (2 * (n + 1)), (-1 : ℝ) ^ ((j : ℕ) + 1) *
        ((isAlternating_partialROddTopMatrix hψ n).submatrix
          (finCongr (by omega : 2 * n + 3 = (2 * (n + 1)) + 1).symm ∘ j.succ.succAbove)).pfaffian *
        w j := by
  have h1 : 2 * n + 3 = 2 * (n + 1) + 1 := by omega
  have h2 : 2 * (n + 2) = (2 * n + 3) + 1 := by omega
  have hM := isAlternating_partialROddTopMatrix hψ n
  let B := Matrix.skewBlock (partialROddTopMatrix ψ n)
    (_root_.Matrix.of fun (idx : Fin (2 * n + 3)) (_ : Fin 1) ↦
      Fin.cases (motive := fun _ ↦ ℝ) 0 w (finCongr h1 idx)) 0
  have hA := (Matrix.IsAlternating.skewBlock hM
    (_root_.Matrix.of fun (idx : Fin (2 * n + 3)) (_ : Fin 1) ↦
      Fin.cases (motive := fun _ ↦ ℝ) 0 w (finCongr h1 idx))
    _root_.Matrix.isAlternating_zero).submatrix (finCongr h2)
  rw [← PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian hA,
    Matrix.IsAlternating.pfaffian_col_last, Fin.sum_univ_succ]
  have h0 : B.submatrix (finCongr h2) (finCongr h2)
      (0 : Fin (2 * (n + 1) + 1)).castSucc (Fin.last (2 * (n + 1) + 1)) = 0 := by
    change B (Fin.castAdd 1 (0 : Fin (2 * n + 3))) (Fin.natAdd (2 * n + 3) 0) = 0; simp [B]
  rw [h0, mul_zero, zero_mul, zero_add]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : B.submatrix (finCongr h2) (finCongr h2) j.succ.castSucc
      (Fin.last (2 * (n + 1) + 1)) = w j := by
    change B (Fin.castAdd 1 (finCongr h1.symm j.succ)) (Fin.natAdd (2 * n + 3) 0) = w j; simp [B]
  have hsub : (hA.submatrix (Fin.castSucc ∘ j.succ.succAbove)).pfaffian =
      (hM.submatrix (finCongr h1.symm ∘ j.succ.succAbove)).pfaffian :=
    _root_.Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun a b ↦ by
      change B (Fin.castAdd 1 (finCongr h1.symm (j.succ.succAbove a)))
        (Fin.castAdd 1 (finCongr h1.symm (j.succ.succAbove b))) = _
      simp [B]
  rw [hj, hsub, Fin.val_succ]; ring

/-- Integrability of `partialSkewOrthoROdd ψ n`. -/
theorem integrable_partialSkewOrthoROdd {ψ : ℕ → ℝ → ℝ} (hψ : ∀ i, Integrable (ψ i)) (n : ℕ) :
    Integrable (partialSkewOrthoROdd ψ n) := by
  change Integrable fun x ↦ (skewZOdd ψ n)⁻¹ * (partialROddMatrix ψ n x).pfaffian
  simp_rw [partialROddMatrix, pfaffian_partialROdd_expand hψ n]
  exact (integrable_finsetSum (univ : Finset (Fin (2 * (n + 1))))
    fun j _ ↦ (hψ j).const_mul _).const_mul _

/-- **Proposition 3.11 (even partial-skew-orthogonality)**:
for `m ≤ 2 * n + 1`, `⟨R_{2n}, ψ_m⟩_ℝ = (Z_{2n+2} / Z_{2n}) δ_{2n+1, m}`
(0-indexed; correcting the printed `δ_{2n+1, m}` to `δ_{2n+2, m}` in 1-indexed notation). -/
theorem realSkewInner_partialSkewOrthoREven {ψ : ℕ → ℝ → ℝ} (hψ : ∀ i, Integrable (ψ i))
    {n : ℕ} (hZ : skewZEven ψ n ≠ 0) {m : ℕ} (hm : m ≤ 2 * n + 1) :
    realSkewInner (partialSkewOrthoREven ψ n) (ψ m) =
      if m = 2 * n + 1 then skewZEven ψ (n + 1) / skewZEven ψ n else 0 :=
  realSkewInner_skewOrthoPEven_psi hψ hZ hm

private lemma transvection_conj_apply {d : ℕ} (A : _root_.Matrix (Fin d) (Fin d) ℝ)
    (p q : Fin d) (c : ℝ) (r s : Fin d) :
    let P := _root_.Matrix.transvection p q c
    (_root_.Matrix.transpose P * A * P) r s =
      A r s + (if s = q then c * A r p else 0) + (if r = q then c * A p s else 0) +
        (if r = q ∧ s = q then c ^ 2 * A p p else 0) := by
  intro P
  have hP (k t : Fin d) : P k t = (if k = t then 1 else 0) + (if k = p ∧ t = q then c else 0) := by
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
    by_cases hsq : s = q
    · simp [hrq, hsq]; ring
    · simp [hrq, hsq]
  · simp [hrq]

private lemma partialROddTopMatrix_succ (ψ : ℕ → ℝ → ℝ) (n : ℕ) :
    (∀ j : Fin (2 * (n + 1)),
      partialROddTopMatrix ψ n (finCongr (by omega : 2 * n + 3 = 2 * (n + 1) + 1).symm 0)
        (finCongr (by omega : 2 * n + 3 = 2 * (n + 1) + 1).symm j.succ) = ∫ x : ℝ, ψ j x) ∧
    (∀ i j : Fin (2 * (n + 1)),
      partialROddTopMatrix ψ n (finCongr (by omega : 2 * n + 3 = 2 * (n + 1) + 1).symm i.succ)
        (finCongr (by omega : 2 * n + 3 = 2 * (n + 1) + 1).symm j.succ) =
        realSkewInner (ψ i) (ψ j)) := by
  have h0 : finCongr (by omega : 2 * n + 3 = 1 + 2 * (n + 1))
      (finCongr (by omega : 2 * n + 3 = 2 * (n + 1) + 1).symm 0) = Fin.castAdd (2 * (n + 1)) 0 :=
    Fin.ext rfl
  have hs (j : Fin (2 * (n + 1))) : finCongr (by omega : 2 * n + 3 = 1 + 2 * (n + 1))
      (finCongr (by omega : 2 * n + 3 = 2 * (n + 1) + 1).symm j.succ) = Fin.natAdd 1 j :=
    Fin.ext (by simp [add_comm])
  exact ⟨fun j ↦ by
    rw [partialROddTopMatrix, _root_.Matrix.submatrix_apply, h0, hs j,
      Matrix.skewBlock_castAdd_natAdd, _root_.Matrix.of_apply],
    fun i j ↦ by
      rw [partialROddTopMatrix, _root_.Matrix.submatrix_apply, hs i, hs j,
        Matrix.skewBlock_natAdd_natAdd, realSkewGram_apply]⟩

/-- **Proposition 3.11 (odd partial-skew-orthogonality)**:
for `m ≤ 2 * n + 1`, `⟨R_{2n+1}, ψ_m⟩_ℝ = -(Z_{2n+2} / Z_{2n+1}) ∫ ψ_m`. -/
theorem realSkewInner_partialSkewOrthoROdd {ψ : ℕ → ℝ → ℝ} (hψ : ∀ i, Integrable (ψ i))
    {n : ℕ} (hZ : skewZOdd ψ n ≠ 0) {m : ℕ} (hm : m ≤ 2 * n + 1) :
    realSkewInner (partialSkewOrthoROdd ψ n) (ψ m) =
      -(skewZEven ψ (n + 1) / skewZOdd ψ n) * ∫ x : ℝ, ψ m x := by
  have hdim1 : 2 * n + 3 = (2 * (n + 1)) + 1 := by omega
  have hdim2 : 2 * (n + 2) = (2 * n + 3) + 1 := by omega
  let A : _root_.Matrix (Fin (2 * (n + 2))) (Fin (2 * (n + 2))) ℝ :=
    (Matrix.skewBlock (partialROddTopMatrix ψ n)
      (_root_.Matrix.of fun (idx : Fin (2 * n + 3)) (_ : Fin 1) ↦
        Fin.cases (motive := fun _ ↦ ℝ) 0 (fun j : Fin (2 * (n + 1)) ↦ realSkewInner (ψ j) (ψ m))
          (finCongr hdim1 idx)) 0).submatrix (finCongr hdim2) (finCongr hdim2)
  have hA : A.IsAlternating :=
    (Matrix.IsAlternating.skewBlock (isAlternating_partialROddTopMatrix hψ n) _
      _root_.Matrix.isAlternating_zero).submatrix _
  have hinner_A : realSkewInner (fun x ↦ (partialROddMatrix ψ n x).pfaffian) (ψ m) =
      hA.pfaffian := by
    rw [PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian hA,
      pfaffian_partialROdd_expand hψ n]
    simp_rw [partialROddMatrix, pfaffian_partialROdd_expand hψ n]
    rw [realSkewInner_finset_sum_left (univ : Finset (Fin (2 * (n + 1))))
      (fun j _ ↦ (hψ j).const_mul _) (hψ m)]
    exact Finset.sum_congr rfl fun j _ ↦ realSkewInner_smul_left _ _ _
  let m' : Fin (2 * (n + 1)) := ⟨m, by omega⟩
  let colM : Fin (2 * (n + 2)) := ⟨m + 1, by omega⟩
  let colLast : Fin (2 * (n + 2)) := Fin.last (2 * n + 3)
  have hcol_ne : colLast ≠ colM := Fin.ne_of_val_ne (by simp [colLast, colM]; omega)
  have h0m : (0 : Fin (2 * (n + 2))) ≠ colM := Fin.ne_of_val_ne (by simp [colM])
  have hlast0 : colLast ≠ 0 := Fin.ne_of_val_ne (by simp [colLast])
  let P := _root_.Matrix.transvection colLast colM (-1 : ℝ)
  have hcongr := hA.pfaffian_congr P
  rw [_root_.Matrix.det_transvection_of_ne colLast colM hcol_ne (-1), one_mul] at hcongr
  let hB := hA.congr P; have htop := partialROddTopMatrix_succ ψ n
  have hcolM_eq : finCongr hdim2 colM = Fin.castAdd 1 (finCongr hdim1.symm m'.succ) :=
    Fin.ext (by simp [colM, m'])
  have hcolL_eq : finCongr hdim2 colLast = Fin.natAdd (2 * n + 3) 0 := Fin.ext (by simp [colLast])
  have hA_col (r : Fin (2 * (n + 2))) :
      A r colM - A r colLast = if r = 0 then ∫ x : ℝ, ψ m x else 0 := by
    rcases Nat.eq_zero_or_pos r.1 with hr0 | hrpos
    · rw [(Fin.ext hr0 : r = 0), ite_eq_left rfl]
      have hr0_eq : finCongr hdim2 0 = Fin.castAdd 1 (finCongr hdim1.symm 0) := Fin.ext rfl
      dsimp only [A]; rw [_root_.Matrix.submatrix_apply, _root_.Matrix.submatrix_apply, hr0_eq,
        hcolM_eq, hcolL_eq, Matrix.skewBlock_castAdd_castAdd, Matrix.skewBlock_castAdd_natAdd,
        _root_.Matrix.of_apply, show finCongr hdim1 ((finCongr hdim1.symm) 0) = 0 from Fin.ext rfl,
        Fin.cases_zero, htop.1 m', sub_zero]
    · by_cases hrlast : r.1 = 2 * n + 3
      · rw [(Fin.ext (by simp [colLast, hrlast]) : r = colLast), ite_eq_right hlast0,
          hA.diag_eq_zero, sub_zero]
        dsimp only [A]; rw [_root_.Matrix.submatrix_apply, hcolL_eq, hcolM_eq,
          Matrix.skewBlock_natAdd_castAdd, _root_.Matrix.of_apply,
          show finCongr hdim1 ((finCongr hdim1.symm) m'.succ) = m'.succ from Fin.ext rfl,
          Fin.cases_succ, show (m' : ℕ) = m from rfl, realSkewInner_self, neg_zero]
      · rw [ite_eq_right (fun h ↦ by simp [h] at hrpos : r ≠ 0)]
        let j : Fin (2 * (n + 1)) := ⟨r.1 - 1, by have := r.isLt; omega⟩
        have hr_eq : finCongr hdim2 r = Fin.castAdd 1 (finCongr hdim1.symm j.succ) := by
          ext; simp [j]; omega
        dsimp only [A]; rw [_root_.Matrix.submatrix_apply, _root_.Matrix.submatrix_apply, hr_eq,
          hcolM_eq, hcolL_eq, Matrix.skewBlock_castAdd_castAdd, Matrix.skewBlock_castAdd_natAdd,
          _root_.Matrix.of_apply, show finCongr hdim1 ((finCongr hdim1.symm) j.succ) = j.succ from
            Fin.ext rfl, Fin.cases_succ, htop.2 j m', sub_self]
  have hB_col (r : Fin (2 * (n + 2))) :
      (_root_.Matrix.transpose P * A * P) r colM = if r = 0 then ∫ x : ℝ, ψ m x else 0 := by
    rw [transvection_conj_apply A colLast colM (-1) r colM, ite_eq_left rfl, neg_one_mul]
    have hlast : A colLast colM = 0 := by
      have := hA_col colLast
      rw [hA.diag_eq_zero, sub_zero, ite_eq_right hlast0] at this; exact this
    by_cases hrq : r = colM
    · subst hrq; rw [ite_eq_left rfl, ite_eq_left ⟨rfl, rfl⟩, ite_eq_right h0m.symm,
        hA.diag_eq_zero, hA.apply_symm colLast colM, hlast, neg_zero,
        show A colLast colLast = 0 from hA.diag_eq_zero _]; ring
    · rw [ite_eq_right hrq, ite_eq_right (fun h ↦ hrq h.1), add_zero, add_zero, ← sub_eq_add_neg,
        hA_col r]
  have hB_pf := Matrix.IsAlternating.pfaffian_col_single_nonzero hB h0m fun r hr0 _ ↦ by
    change (_root_.Matrix.transpose P * A * P) r colM = 0; rw [hB_col, ite_eq_right hr0]
  rw [ite_eq_left (by simp [colM, Fin.lt_def] : (0 : Fin (2 * (n + 2))) < colM)] at hB_pf
  let emb := Matrix.erasePairEmb (m := n + 1) h0m
  let σ : _root_.Equiv.Perm (Fin (2 * (n + 1))) := m'.cycleRange.symm * finRotate (2 * (n + 1))
  have hB_sub : (hB.submatrix emb).pfaffian =
      ((isAlternating_realSkewGram (f := fun i : Fin (2 * (n + 1)) ↦ ψ i.1)
        fun i ↦ hψ i.1).submatrix σ).pfaffian := by
    refine _root_.Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun a b ↦ ?_
    have hB_eq (u v : Fin (2 * (n + 1))) :
        (_root_.Matrix.transpose P * A * P) (emb u) (emb v) = A (emb u) (emb v) := by
      rw [transvection_conj_apply A colLast colM (-1),
        ite_eq_right (Matrix.erasePairEmb_ne_right h0m v),
        ite_eq_right (Matrix.erasePairEmb_ne_right h0m u),
        ite_eq_right (fun h ↦ Matrix.erasePairEmb_ne_right h0m u h.1), add_zero, add_zero, add_zero]
    have hpa : Matrix.predAboveIdx (n := 2 * (n + 1) + 1) h0m = ⟨m, by omega⟩ := by
      ext; simp [Matrix.predAboveIdx_def, colM]
    have hemb_val (w : Fin (2 * (n + 1))) :
        emb w = Fin.succ ((⟨m, by omega⟩ : Fin (2 * (n + 1) + 1)).succAbove w) := by
      simp [emb, Matrix.coe_erasePairEmb, hpa, Fin.succAbove_zero]
    have hemb_last : emb (Fin.last (2 * n + 1)) = colLast := by
      rw [hemb_val, Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]
      ext; simp [colLast]
    have hσ_last : σ (Fin.last (2 * n + 1)) = m' := by
      dsimp only [σ]; rw [_root_.Equiv.Perm.mul_apply,
        show finRotate (2 * (n + 1)) (Fin.last (2 * n + 1)) = 0 from finRotate_last,
        Fin.cycleRange_symm_zero]
    have hemb_lt (w : Fin (2 * (n + 1))) (hw : w ≠ Fin.last (2 * n + 1)) :
        emb w = (finCongr hdim1.symm (σ w).succ).castSucc := by
      have hwlt : w.1 < 2 * n + 1 := by
        have := w.isLt; have : w.1 ≠ 2 * n + 1 := fun h ↦ hw (Fin.ext h); omega
      let r : Fin (2 * n + 1) := ⟨w.1, hwlt⟩
      have hrot : finRotate (2 * (n + 1)) w = r.succ := by
        apply Fin.ext; rw [show w = r.castSucc from Fin.ext rfl]
        exact _root_.coe_finRotate_of_ne_last (Fin.castSucc_ne_last r)
      have hσw : σ w = m'.succAbove r := by
        dsimp only [σ]; rw [_root_.Equiv.Perm.mul_apply, hrot, Fin.cycleRange_symm_succ]
      apply Fin.ext; rw [hemb_val, hσw]
      by_cases hrm : w.1 < m
      · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simpa using hrm)),
          Fin.succAbove_of_castSucc_lt m' r (Fin.lt_def.mpr (by simpa [r, m'] using hrm))]; rfl
      · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega)),
          Fin.succAbove_of_le_castSucc m' r (Fin.le_def.mpr (by simp [r, m']; omega))]; rfl
    have hfc (j : Fin (2 * (n + 1))) : finCongr hdim2 ((finCongr hdim1.symm j.succ).castSucc) =
        Fin.castAdd 1 (finCongr hdim1.symm j.succ) := Fin.ext rfl
    change (_root_.Matrix.transpose P * A * P) (emb a) (emb b) = realSkewInner (ψ (σ a)) (ψ (σ b))
    rw [hB_eq a b]
    rcases eq_or_ne a (Fin.last (2 * n + 1)) with rfl | ha <;>
      rcases eq_or_ne b (Fin.last (2 * n + 1)) with rfl | hb
    · rw [hemb_last, hσ_last, realSkewInner_self]; exact hA.diag_eq_zero _
    · rw [hemb_last, hemb_lt b hb, hσ_last]
      dsimp only [A]; rw [_root_.Matrix.submatrix_apply, hcolL_eq, hfc (σ b),
        Matrix.skewBlock_natAdd_castAdd, _root_.Matrix.of_apply,
        show finCongr hdim1 ((finCongr hdim1.symm) (σ b).succ) = (σ b).succ from Fin.ext rfl,
        Fin.cases_succ, show (m' : ℕ) = m from rfl, realSkewInner_swap (hψ (σ b)) (hψ m), neg_neg]
    · rw [hemb_lt a ha, hemb_last, hσ_last]
      dsimp only [A]; rw [_root_.Matrix.submatrix_apply, hcolL_eq, hfc (σ a),
        Matrix.skewBlock_castAdd_natAdd, _root_.Matrix.of_apply,
        show finCongr hdim1 ((finCongr hdim1.symm) (σ a).succ) = (σ a).succ from Fin.ext rfl,
        Fin.cases_succ]
    · rw [hemb_lt a ha, hemb_lt b hb]
      dsimp only [A]; rw [_root_.Matrix.submatrix_apply, hfc (σ a), hfc (σ b),
        Matrix.skewBlock_castAdd_castAdd, htop.2]
  have hperm_pf := Matrix.IsAlternating.pfaffian_submatrix_perm
    (isAlternating_realSkewGram (f := fun i : Fin (2 * (n + 1)) ↦ ψ i.1) fun i ↦ hψ i.1) σ
  have hsign : ((_root_.Equiv.Perm.sign σ : ℤ) : ℝ) = -(-1 : ℝ) ^ (m : ℕ) := by
    dsimp only [σ]
    rw [map_mul, _root_.Equiv.Perm.sign_symm, Fin.sign_cycleRange, _root_.sign_finRotate]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_mul,
      Int.cast_pow, Int.cast_neg, Int.cast_one, show 2 * (n + 1) - 1 = 2 * n + 1 by omega,
      pow_succ, pow_mul]; ring
  rw [hsign, PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian
      (isAlternating_realSkewGram fun i : Fin (2 * (n + 1)) ↦ hψ i.1)]
    at hperm_pf
  change realSkewInner (fun x ↦ (skewZOdd ψ n)⁻¹ * (partialROddMatrix ψ n x).pfaffian) (ψ m) = _
  rw [realSkewInner_smul_left, hinner_A, ← hcongr]; change (skewZOdd ψ n)⁻¹ * hB.pfaffian = _
  rw [hB_pf, show (_root_.Matrix.transpose P * A * P) 0 colM = ∫ x : ℝ, ψ m x by rw [hB_col]; simp,
    hB_sub, hperm_pf, show ((0 : Fin (2 * (n + 2))) : ℕ) + (colM : ℕ) - 1 = m by simp [colM],
    ← skewZEven]
  have hneg : (-1 : ℝ) ^ m * (-(-1 : ℝ) ^ m) = -1 := by
    rw [mul_neg, ← sq, ← pow_mul, mul_comm m 2, pow_mul, neg_one_sq, one_pow]
  calc (skewZOdd ψ n)⁻¹ * ((-1 : ℝ) ^ m * (∫ x : ℝ, ψ m x) * (-(-1 : ℝ) ^ m * skewZEven ψ (n + 1)))
      = (skewZOdd ψ n)⁻¹ * (((-1 : ℝ) ^ m * (-(-1 : ℝ) ^ m)) * skewZEven ψ (n + 1) *
          ∫ x : ℝ, ψ m x) := by ring
    _ = -(skewZEven ψ (n + 1) / skewZOdd ψ n) * ∫ x : ℝ, ψ m x := by rw [hneg]; field_simp [hZ]

/-- Brownian specialization of Proposition 3.11 for `R_{2n}`. -/
theorem brownianPartialSkewOrthoREven_skewInner (α : ℕ → ℝ) {T : ℝ} (hT : 0 < T)
    {n : ℕ} (hZ : brownianZEven α T n ≠ 0) {m : ℕ} (hm : m ≤ 2 * n + 1) :
    realSkewInner (partialSkewOrthoREven (brownianPsi α T) n) (brownianPsi α T m) =
      if m = 2 * n + 1 then brownianZEven α T (n + 1) / brownianZEven α T n else 0 :=
  realSkewInner_partialSkewOrthoREven (integrable_brownianPsi α hT) hZ hm

/-- Brownian specialization of Proposition 3.11 for `R_{2n+1}` (using `∫ p(α_m, x; T) dx = 1`). -/
theorem brownianPartialSkewOrthoROdd_skewInner (α : ℕ → ℝ) {T : ℝ} (hT : 0 < T)
    {n : ℕ} (hZ : brownianZOdd α T n ≠ 0) {m : ℕ} (hm : m ≤ 2 * n + 1) :
    realSkewInner (partialSkewOrthoROdd (brownianPsi α T) n) (brownianPsi α T m) =
      -(brownianZEven α T (n + 1) / brownianZOdd α T n) := by
  rw [realSkewInner_partialSkewOrthoROdd (integrable_brownianPsi α hT) hZ hm,
    integral_brownianPsi α hT m, mul_one]; rfl

/-- Counterexample to the printed `R_{2n}` relation (line 644): at `n = 0`, `m = 0`,
`⟨R_0, p(α_0, ·; 1)⟩_ℝ = 0` whereas `Z_2 / Z_0 = Q_ℝ(0, 1; 1) > 0`. -/
theorem partialSkewOrthoREven_printed_counterexample :
    let α : ℕ → ℝ := fun k ↦ (k : ℝ)
    realSkewInner (partialSkewOrthoREven (brownianPsi α 1) 0) (brownianPsi α 1 0) = 0 ∧
      0 < brownianZEven α 1 1 / brownianZEven α 1 0 ∧
      realSkewInner (partialSkewOrthoREven (brownianPsi α 1) 0) (brownianPsi α 1 0) ≠
        brownianZEven α 1 1 / brownianZEven α 1 0 := by
  intro α
  have hZ0 : brownianZEven α 1 0 = 1 := skewZEven_zero _
  have hZ1 : brownianZEven α 1 1 = brownianQ 0 1 1 := by
    rw [brownianZEven, skewZEven_one]
    have : realSkewInner (brownianPsi α 1 0) (brownianPsi α 1 1) =
        brownianQ ((0 : ℕ) : ℝ) ((1 : ℕ) : ℝ) 1 := rfl
    simpa using this
  have h0 : realSkewInner (partialSkewOrthoREven (brownianPsi α 1) 0) (brownianPsi α 1 0) = 0 := by
    have hZ0' : skewZEven (brownianPsi α 1) 0 ≠ 0 := by rw [← brownianZEven, hZ0]; exact one_ne_zero
    rw [realSkewInner_partialSkewOrthoREven (integrable_brownianPsi α zero_lt_one)
      hZ0' (by omega), ite_eq_right (by omega)]
  have hdiv : 0 < brownianZEven α 1 1 / brownianZEven α 1 0 := by
    rw [hZ0, hZ1, div_one]; exact brownianQ_pos_of_lt zero_lt_one zero_lt_one
  exact ⟨h0, hdiv, ne_of_lt (h0 ▸ hdiv)⟩

end SkewOrthogonal

end Papers.arxiv_2404_00281
