module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Lotter, Rosa Preiß, "Cyclic
   polytopes through the lens of iterated integrals", arXiv:2412.11283v1,
   https://arxiv.org/abs/2412.11283v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11283.PositiveMatrices
public import Papers.arxiv_2412_11283.SignedVolume
public import PaperLib.AlgebraicGeometry.Variety.AffineZariski

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import TauCeti.Data.ZMod.Two
import TauCeti.RingTheory.MvPolynomial.ZariskiClosure

/-!
# Even-Dimension Positive-Matrix Stabilizers and Zariski Density of Positive Matrices

Formalization of `prop:convex autos even` (L431–449) and `cor:ev dim conv pres` (L453–458) from
Section 3, together with Zariski density of `PositiveMatrices` and
`signedVolWord d ∈ Inv^d_n(C^d_n)` (L138, L472) from Felix Lotter and Rosa Preiß,
*Cyclic polytopes through the lens of iterated integrals* (`arXiv:2412.11283v1`,
Le Matematiche 80(1), 2025, 365–385).

## Main declarations

- `evenWreathBaseSignHom`, `evenWreathSignHom`, `permTwoActEvenBase`,
  `even_succ_wreath_minor_sign`, `posMatStabEvenSuccEvenEquiv`, `posMatStabEvenSuccOddEquiv`:
  exact kernel/semidirect-product descriptions of `posMatStab d (d + 2)` for even `d`.
- `posMatStab_even_ge_even`, `posMatStabEvenGeEvenEquiv`, `posMatStab_even_ge_odd`,
  `posMatStabEvenGeOddEquiv`, `prop_convex_autos_even`, `cor_ev_dim_conv_pres`:
  full classification of `C^d_n` for even `d` and minor-sign-constancy preservation by `Aut(P)`.
- `positiveMatrixCoords`, `vanishingIdeal_positiveMatrixCoords_eq_bot`,
  `zariskiClosure_positiveMatrixCoords`, `dense_affineZariski_positiveMatrixCoords`,
  `signedVolWord_mem_posMatStab`: Zariski density of positive matrices in `(ℝ^d)^n` and
  invariance `vol_d ∈ Inv^d_n(C^d_n)`.

## Source correspondence

Corresponds to `lotter-preiss.tex` lines 138, 431–458
(`prop:convex autos even`, `cor:ev dim conv pres`), and 472.

## Formalization Notes

Part (iv) of `prop:convex autos even` requires `2 ≤ d`: for `d = 0, n ≥ 4`,
`posMatStab 0 n = ⊤ ≅ S_n` is strictly larger than `DihedralGroup n` (`n! > 2n`); see
`README.md#formalization-notes` §11 and `Papers/arxiv_2412_11283/LowDimErrata.lean`.
-/

public section

namespace Papers.arxiv_2412_11283

open Set
open Affine.Simplex (borderedVertexMatrix)

private abbrev Pt (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Even-dimension stabilizers (`prop:convex autos even`, `cor:ev dim conv pres`) -/
section EvenStabilizer

private lemma fin_two_eq_one_or_swap (τ : Equiv.Perm (Fin 2)) :
    τ = 1 ∨ τ = Equiv.swap 0 1 := by
  by_cases h0 : τ 0 = 0
  · left; refine Equiv.Perm.ext fun i ↦ ?_; fin_cases i
    · exact h0
    · by_contra h1
      have hne : τ 1 = 0 := Fin.ext (by
        have hlt := (τ 1).isLt; have hv : (τ 1).1 ≠ 1 := fun h ↦ h1 (Fin.ext h); omega)
      exact absurd (τ.injective (hne.trans h0.symm)) (by decide)
  · right
    have h01 : τ 0 = 1 := Fin.ext (by
      have hlt := (τ 0).isLt; have hv : (τ 0).1 ≠ 0 := fun h ↦ h0 (Fin.ext h); omega)
    refine Equiv.Perm.ext fun i ↦ ?_; fin_cases i
    · simp [h01]
    · by_contra h1
      have h1' : τ 1 = 1 := Fin.ext (by
        have hlt := (τ 1).isLt; have hv : (τ 1).1 ≠ 0 := fun h ↦ h1 (Fin.ext h); omega)
      exact absurd (τ.injective (h1'.trans h01.symm)) (by decide)

private def reflectCoordZeroEven {d n : ℕ} (x : Fin n → Pt d) : Fin n → Pt d :=
  fun c ↦ WithLp.toLp 2 fun i ↦ if i.1 = 0 then -(x c i) else x c i

private lemma reflectCoordZeroEven_det {d : ℕ} (hd : 1 ≤ d) (y : Fin (d + 1) → Pt d) :
    (borderedVertexMatrix (reflectCoordZeroEven y)).det = -(borderedVertexMatrix y).det := by
  let i0 : Fin (d + 1) := (⟨0, hd⟩ : Fin d).succ
  have hrow : borderedVertexMatrix (reflectCoordZeroEven y) =
      (borderedVertexMatrix y).updateRow i0 ((-1 : ℝ) • borderedVertexMatrix y i0) := by
    ext r c; rcases eq_or_ne r i0 with rfl | hne
    · rw [Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul,
        Affine.Simplex.borderedVertexMatrix_succ_apply,
        Affine.Simplex.borderedVertexMatrix_succ_apply, neg_one_mul]
      simp [reflectCoordZeroEven]
    · rw [Matrix.updateRow_ne hne]; cases r using Fin.cases with
      | zero => simp [Affine.Simplex.borderedVertexMatrix_zero_apply]
      | succ i =>
        have hi : i.1 ≠ 0 := fun h ↦ hne (Fin.ext (by simp [i0, h]))
        simp [Affine.Simplex.borderedVertexMatrix_succ_apply, reflectCoordZeroEven, hi]
  rw [hrow, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, neg_one_mul]

private lemma hasConstMinorSign_permPts_finRotate_of_even {d n : ℕ} (hd : Even d) (hn : 1 ≤ n)
    {x : Fin n → Pt d} (hx : HasConstMinorSign x) :
    HasConstMinorSign (permPts (finRotate n) x) := by
  rw [hasConstMinorSign_iff] at hx ⊢
  rcases hx with hp | hn'
  · exact Or.inl (isPositiveMatrix_iff.mpr (isPositive_permPts_finRotate_of_even hd hn
      (isPositiveMatrix_iff.mp hp)))
  · rcases Nat.eq_zero_or_pos d with rfl | hd1
    · exact Or.inl (isPositiveMatrix_iff.mpr fun _ ↦ by
        rw [Matrix.det_fin_one, Affine.Simplex.borderedVertexMatrix_zero_apply]; norm_num)
    · right; intro f
      have hpos : ∀ g : Fin (d + 1) ↪o Fin n,
          0 < (borderedVertexMatrix (reflectCoordZeroEven x ∘ g)).det := fun g ↦ by
        rw [show reflectCoordZeroEven x ∘ g = reflectCoordZeroEven (x ∘ g) from rfl,
          reflectCoordZeroEven_det hd1]
        exact neg_pos.mpr (hn' g)
      have hpos' := isPositive_permPts_finRotate_of_even hd hn hpos f
      rw [show permPts (finRotate n) (reflectCoordZeroEven x) ∘ f =
          reflectCoordZeroEven (permPts (finRotate n) x ∘ f) from funext fun r ↦ by
        ext i; simp [permPts_apply, reflectCoordZeroEven],
        reflectCoordZeroEven_det hd1] at hpos'
      exact neg_pos.mp hpos'

private lemma hasConstMinorSign_permPts_revPerm {d n : ℕ}
    {x : Fin n → Pt d} (hx : HasConstMinorSign x) : HasConstMinorSign (permPts Fin.revPerm x) := by
  rw [hasConstMinorSign_iff] at hx ⊢
  rcases Nat.even_or_odd ((d + 1).choose 2) with he | ho
  · have hpow : (-1 : ℝ) ^ ((d + 1).choose 2) = 1 := he.neg_one_pow
    refine hx.imp (fun hp ↦ isPositiveMatrix_iff.mpr fun f ↦ ?_) (fun hn f ↦ ?_)
    · obtain ⟨g, hg⟩ := borderedVertexMatrix_permPts_revPerm x f
      rw [hg, hpow, one_mul]; exact isPositiveMatrix_iff.mp hp g
    · obtain ⟨g, hg⟩ := borderedVertexMatrix_permPts_revPerm x f
      rw [hg, hpow, one_mul]; exact hn g
  · have hpow : (-1 : ℝ) ^ ((d + 1).choose 2) = -1 := ho.neg_one_pow
    rcases hx with hp | hn
    · right; intro f; obtain ⟨g, hg⟩ := borderedVertexMatrix_permPts_revPerm x f
      rw [hg, hpow, neg_one_mul]; exact neg_lt_zero.mpr (isPositiveMatrix_iff.mp hp g)
    · left; refine isPositiveMatrix_iff.mpr fun f ↦ ?_
      obtain ⟨g, hg⟩ := borderedVertexMatrix_permPts_revPerm x f
      rw [hg, hpow, neg_one_mul]; exact neg_pos.mpr (hn g)

private lemma hasConstMinorSign_permPts_simplex {d : ℕ} (σ : Equiv.Perm (Fin (d + 1)))
    {x : Fin (d + 1) → Pt d} (hx : HasConstMinorSign x) :
    HasConstMinorSign (permPts σ x) := by
  rw [hasConstMinorSign_iff] at hx ⊢
  have hdet (y : Fin (d + 1) → Pt d) (f : Fin (d + 1) ↪o Fin (d + 1)) :
      (borderedVertexMatrix (permPts σ y ∘ f)).det =
        (Equiv.Perm.sign σ : ℝ) * (borderedVertexMatrix (y ∘ f)).det := by
    let idEmb : Fin (d + 1) ↪o Fin (d + 1) := OrderEmbedding.ofStrictMono id fun _ _ h ↦ h
    have hf : f = idEmb := RelEmbedding.ext fun r ↦
      congrArg (fun h : Fin (d + 1) ↪o Fin (d + 1) ↦ h r)
        ((Finset.orderEmbOfFin_unique' (f := f) (by simp) fun _ ↦ Finset.mem_univ _).trans
        (Finset.orderEmbOfFin_unique' (f := idEmb) (by simp) fun _ ↦ Finset.mem_univ _).symm)
    subst hf
    have hcomp : borderedVertexMatrix (permPts σ y ∘ idEmb) =
        (borderedVertexMatrix (y ∘ idEmb)).submatrix id ⇑σ⁻¹ := by
      ext r c; refine Fin.cases (by simp) (fun _ ↦ ?_) r
      simp [Affine.Simplex.borderedVertexMatrix_succ_apply, permPts_apply,
        show ∀ k, idEmb k = k from fun _ ↦ rfl]
    rw [hcomp, Matrix.det_permute', Equiv.Perm.sign_inv]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · refine hx.imp (fun hp ↦ isPositiveMatrix_iff.mpr fun f ↦ ?_) (fun hn f ↦ ?_)
    · rw [hdet, hs]; simpa using isPositiveMatrix_iff.mp hp f
    · rw [hdet, hs]; simpa using hn f
  · rcases hx with hp | hn
    · right; intro f; rw [hdet, hs]
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
      exact neg_lt_zero.mpr (isPositiveMatrix_iff.mp hp f)
    · left; refine isPositiveMatrix_iff.mpr fun f ↦ ?_; rw [hdet, hs]
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
      exact neg_pos.mpr (hn f)

/-- Product-of-base-signs homomorphism on `S_m ≀ S_2`: `w ↦ sgn(w.left 0) * sgn(w.left 1)`. -/
def evenWreathBaseSignHom (m : ℕ) :
    TauCeti.WreathProduct (Equiv.Perm (Fin m)) (Fin 2) →* ℤˣ where
  toFun w := Equiv.Perm.sign (w.left 0) * Equiv.Perm.sign (w.left 1)
  map_one' := by simp
  map_mul' a b := by
    simp only [TauCeti.PermutationWreathProduct.mul_left, map_mul]
    rcases fin_two_eq_one_or_swap a.right with h1 | hsw
    · simp only [h1, inv_one]; ac_rfl
    · simp only [hsw, Equiv.swap_inv, Equiv.Perm.smul_def, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      ac_rfl

/-- Pointwise formula for `evenWreathBaseSignHom m`. -/
@[simp] theorem evenWreathBaseSignHom_apply (m : ℕ)
    (w : TauCeti.WreathProduct (Equiv.Perm (Fin m)) (Fin 2)) :
    evenWreathBaseSignHom m w = Equiv.Perm.sign (w.left 0) * Equiv.Perm.sign (w.left 1) := by rfl

/-- Full wreath sign homomorphism `φ(ω, π, τ) = sgn(ω) * sgn(π) * sgn(τ)` on `S_m ≀ S_2`
(`prop:convex autos even` (iii), L436). -/
def evenWreathSignHom (m : ℕ) :
    TauCeti.WreathProduct (Equiv.Perm (Fin m)) (Fin 2) →* ℤˣ where
  toFun w := evenWreathBaseSignHom m w * Equiv.Perm.sign w.right
  map_one' := by simp
  map_mul' a b := by
    simp only [map_mul, SemidirectProduct.mul_right]
    exact mul_mul_mul_comm _ _ _ _

/-- Pointwise formula for `evenWreathSignHom m`. -/
@[simp] theorem evenWreathSignHom_apply (m : ℕ)
    (w : TauCeti.WreathProduct (Equiv.Perm (Fin m)) (Fin 2)) :
    evenWreathSignHom m w =
      Equiv.Perm.sign (w.left 0) * Equiv.Perm.sign (w.left 1) * Equiv.Perm.sign w.right := by rfl

/-- Action of `Equiv.Perm (Fin 2)` on `evenSignProdSubgroup m m` by coordinate swap, forming
`(A_{2m} ∩ (S_m × S_m)) ⋊ ℤ/2` (`prop:convex autos even` (ii), L435). -/
def permTwoActEvenBase (m : ℕ) :
    Equiv.Perm (Fin 2) →* MulAut (evenSignProdSubgroup m m) where
  toFun τ :=
    { toFun := fun p ↦ if τ 0 = 0 then p else ⟨(p.1.2, p.1.1), by
        rw [mem_evenSignProdSubgroup_iff, mul_comm]
        exact (mem_evenSignProdSubgroup_iff p.1).mp p.2⟩
      invFun := fun p ↦ if τ 0 = 0 then p else ⟨(p.1.2, p.1.1), by
        rw [mem_evenSignProdSubgroup_iff, mul_comm]
        exact (mem_evenSignProdSubgroup_iff p.1).mp p.2⟩
      left_inv := fun p ↦ by split_ifs <;> rfl
      right_inv := fun p ↦ by split_ifs <;> rfl
      map_mul' := fun p q ↦ by split_ifs <;> rfl }
  map_one' := MulEquiv.ext fun _ ↦ by simp
  map_mul' τ₁ τ₂ := MulEquiv.ext fun p ↦ by
    rcases fin_two_eq_one_or_swap τ₁ with rfl | rfl <;>
      rcases fin_two_eq_one_or_swap τ₂ with rfl | rfl <;> simp

/-- Minor-sign scaling law for `cyclicPolytopeAut d (d + 2)` when `d` is even (`L445`). -/
theorem even_succ_wreath_minor_sign {d : ℕ} (hd : Even d)
    (σ : cyclicPolytopeAut d (d + 2)) {x : Fin (d + 2) → EuclideanSpace ℝ (Fin d)}
    (hx : HasConstMinorSign x) :
    let w := cyclicPolytopeAutEvenSuccEquiv hd σ
    let s : ℤˣ := if Even (d / 2) then evenWreathBaseSignHom ((d + 2) / 2) w
      else evenWreathSignHom ((d + 2) / 2) w
    ∀ f : Fin (d + 1) ↪o Fin (d + 2),
      (0 < (borderedVertexMatrix (x ∘ f)).det →
        0 < (s : ℝ) * (borderedVertexMatrix (permPts σ.1 x ∘ f)).det) ∧
      ((borderedVertexMatrix (x ∘ f)).det < 0 →
        (s : ℝ) * (borderedVertexMatrix (permPts σ.1 x ∘ f)).det < 0) := by
  intro w s f
  rcases fin_two_eq_one_or_swap w.right with h1 | hsw
  · have hpar (i : Fin (d + 2)) : (σ.1 i).1 % 2 = i.1 % 2 := by
      rw [cyclicPolytopeAutEvenSuccEquiv_fst_mod hd σ i]
      change (w.right ⟨i.1 % 2, Nat.mod_lt _ two_pos⟩).1 = _
      rw [h1, Equiv.Perm.one_apply]
    have hsgn : Equiv.Perm.sign σ.1 = s := by
      have hss := sign_cyclicPolytopeAutEvenSuccEquiv_of_right_eq_one hd h1
      dsimp only [s, w]; split_ifs with hd2
      · rw [evenWreathBaseSignHom_apply, hss]
      · rw [evenWreathSignHom_apply, show w.right = 1 from h1, Equiv.Perm.sign_one, mul_one, hss]
    have hm := minor_sign_of_parity_pres hpar x hx f
    rcases Int.units_eq_one_or s with hs1 | hs1 <;> rw [hsgn] at * <;> rw [hs1]
    · exact ⟨fun h ↦ by simpa using hm.1 (by simp [hs1]) h,
        fun h ↦ by simpa using hm.2.2.1 (by simp [hs1]) h⟩
    · exact ⟨fun h ↦ by
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
          neg_pos]; exact hm.2.1 (by simp [hs1]) h,
        fun h ↦ by
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
          neg_lt_zero]; exact hm.2.2.2 (by simp [hs1]) h⟩
  · let revA : cyclicPolytopeAut d (d + 2) :=
      ⟨Fin.revPerm, revPerm_mem_cyclicPolytopeAut d (d + 2)⟩
    let τ : cyclicPolytopeAut d (d + 2) := revA * σ
    let wτ := cyclicPolytopeAutEvenSuccEquiv hd τ
    have hrevW := cyclicPolytopeAutEvenSuccEquiv_revPerm hd
    have hτr : wτ.right = 1 := by
      have hwτ : wτ = cyclicPolytopeAutEvenSuccEquiv hd revA * w := map_mul _ revA σ
      rw [show wτ.right = (cyclicPolytopeAutEvenSuccEquiv hd revA * w).right from
        congrArg SemidirectProduct.right hwτ, SemidirectProduct.mul_right, hrevW.1, hsw,
        Equiv.swap_mul_self]
    have hparτ (i : Fin (d + 2)) : (τ.1 i).1 % 2 = i.1 % 2 := by
      rw [cyclicPolytopeAutEvenSuccEquiv_fst_mod hd τ i]
      change (wτ.right ⟨i.1 % 2, Nat.mod_lt _ two_pos⟩).1 = _
      rw [hτr, Equiv.Perm.one_apply]
    have hsτ : Equiv.Perm.sign τ.1 = evenWreathBaseSignHom ((d + 2) / 2) w := by
      rw [sign_cyclicPolytopeAutEvenSuccEquiv_of_right_eq_one hd hτr]
      change evenWreathBaseSignHom _ wτ = _
      rw [show wτ = cyclicPolytopeAutEvenSuccEquiv hd revA * w from map_mul _ revA σ, map_mul]
      have hrevb : evenWreathBaseSignHom ((d + 2) / 2)
          (cyclicPolytopeAutEvenSuccEquiv hd revA) = 1 := by
        rw [evenWreathBaseSignHom_apply, hrevW.2.1, hrevW.2.2]
        exact Int.units_mul_self _
      rw [hrevb, one_mul]
    have hσeq : σ.1 = Fin.revPerm * τ.1 := by
      change σ.1 = Fin.revPerm * (Fin.revPerm * σ.1)
      rw [← mul_assoc, show (Fin.revPerm : Equiv.Perm (Fin (d + 2))) * Fin.revPerm = 1 from
        Equiv.Perm.ext Fin.rev_rev, one_mul]
    obtain ⟨g, hdet⟩ := borderedVertexMatrix_permPts_revPerm (permPts τ.1 x) f
    rw [← permPts_mul, ← hσeq] at hdet
    rw [neg_one_pow_succ_choose_two_even hd] at hdet
    have hm := minor_sign_of_parity_pres hparτ x hx g
    have hsrev : (if Even (d / 2) then (1 : ℝ) else -1) *
        (Equiv.Perm.sign τ.1 : ℝ) = (s : ℝ) := by
      rw [hsτ]; dsimp only [s]; split_ifs with hd2
      · ring
      · rw [evenWreathSignHom_apply, evenWreathBaseSignHom_apply, hsw,
          Equiv.Perm.sign_swap (by decide)]; push_cast; ring
    have hs_pm : (Equiv.Perm.sign τ.1 : ℝ) = 1 ∨ (Equiv.Perm.sign τ.1 : ℝ) = -1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ.1) with h | h <;> simp [h]
    rw [hdet]
    constructor <;> intro hf
    · rcases hasConstMinorSign_iff.mp hx with hp | hn
      · rcases hs_pm with h1 | h1
        · have hpos := hm.1 h1 (isPositiveMatrix_iff.mp hp g)
          have hm1 : 0 < (s : ℝ) * ((if Even (d / 2) then (1 : ℝ) else -1) *
              (borderedVertexMatrix (permPts τ.1 x ∘ g)).det) := by
            have : (s : ℝ) * (if Even (d / 2) then (1 : ℝ) else -1) = 1 := by
              rw [← hsrev, h1, mul_one]; split_ifs <;> ring
            rw [← mul_assoc, this, one_mul]; exact hpos
          exact hm1
        · have hneg := hm.2.1 h1 (isPositiveMatrix_iff.mp hp g)
          have hm1 : 0 < (s : ℝ) * ((if Even (d / 2) then (1 : ℝ) else -1) *
              (borderedVertexMatrix (permPts τ.1 x ∘ g)).det) := by
            have : (s : ℝ) * (if Even (d / 2) then (1 : ℝ) else -1) = -1 := by
              rw [← hsrev, h1, mul_neg_one]; split_ifs <;> ring
            rw [← mul_assoc, this, neg_one_mul]; exact neg_pos.mpr hneg
          exact hm1
      · exfalso; linarith [hn f]
    · rcases hasConstMinorSign_iff.mp hx with hp | hn
      · exfalso; linarith [isPositiveMatrix_iff.mp hp f]
      · rcases hs_pm with h1 | h1
        · have hneg := hm.2.2.1 h1 (hn g)
          have : (s : ℝ) * (if Even (d / 2) then (1 : ℝ) else -1) = 1 := by
            rw [← hsrev, h1, mul_one]; split_ifs <;> ring
          rw [← mul_assoc, this, one_mul]; exact hneg
        · have hpos := hm.2.2.2 h1 (hn g)
          have : (s : ℝ) * (if Even (d / 2) then (1 : ℝ) else -1) = -1 := by
            rw [← hsrev, h1, mul_neg_one]; split_ifs <;> ring
          rw [← mul_assoc, this, neg_one_mul]; exact neg_lt_zero.mpr hpos

private lemma posMatStab_even_succ_eq_ker {d : ℕ} (hd : Even d) :
    posMatStab d (d + 2) =
      (Subgroup.comap (cyclicPolytopeAutEvenSuccEquiv hd).toMonoidHom
        (if Even (d / 2) then MonoidHom.ker (evenWreathBaseSignHom ((d + 2) / 2))
         else MonoidHom.ker (evenWreathSignHom ((d + 2) / 2)))).map
        (cyclicPolytopeAut d (d + 2)).subtype := by
  ext σ; simp only [Subgroup.mem_map, Subgroup.mem_comap, Subgroup.coe_subtype,
    MulEquiv.coe_toMonoidHom]
  refine ⟨fun hσ ↦ ?_, fun ⟨τ, hτ, hteq⟩ ↦ ?_⟩
  · let τ : cyclicPolytopeAut d (d + 2) := ⟨σ, posMatStab_le_cyclicPolytopeAut d (d + 2) hσ⟩
    refine ⟨τ, ?_, rfl⟩
    obtain ⟨x₀, hx₀⟩ := nonempty_positiveMatrices d (d + 2)
    rw [mem_positiveMatrices_iff] at hx₀
    have hs := (even_succ_wreath_minor_sign hd τ (hasConstMinorSign_iff.mpr (Or.inl hx₀))
      (OrderEmbedding.ofStrictMono Fin.castSucc fun _ _ h ↦ h)).1 (isPositiveMatrix_iff.mp hx₀ _)
    have hp := isPositiveMatrix_iff.mp ((mem_posMatStab_iff.mp hσ) x₀ hx₀)
      (OrderEmbedding.ofStrictMono Fin.castSucc fun _ _ h ↦ h)
    have hs_eq : (if Even (d / 2) then evenWreathBaseSignHom ((d + 2) / 2)
        (cyclicPolytopeAutEvenSuccEquiv hd τ) else evenWreathSignHom ((d + 2) / 2)
        (cyclicPolytopeAutEvenSuccEquiv hd τ)) = 1 := by
      rcases Int.units_eq_one_or (if Even (d / 2) then evenWreathBaseSignHom ((d + 2) / 2)
          (cyclicPolytopeAutEvenSuccEquiv hd τ) else evenWreathSignHom ((d + 2) / 2)
          (cyclicPolytopeAutEvenSuccEquiv hd τ)) with h | h
      · exact h
      · exfalso; rw [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
          neg_one_mul] at hs; linarith
    split_ifs with he <;> simp only [he, ↓reduceIte] at hs_eq <;> exact hs_eq
  · subst hteq; rw [mem_posMatStab_iff]; intro x hx
    refine isPositiveMatrix_iff.mpr fun f ↦ ?_
    have hs := (even_succ_wreath_minor_sign hd τ (hasConstMinorSign_iff.mpr (Or.inl hx)) f).1
      (isPositiveMatrix_iff.mp hx f)
    have h1 : (if Even (d / 2) then evenWreathBaseSignHom ((d + 2) / 2)
        (cyclicPolytopeAutEvenSuccEquiv hd τ) else evenWreathSignHom ((d + 2) / 2)
        (cyclicPolytopeAutEvenSuccEquiv hd τ)) = 1 := by
      split_ifs at hτ ⊢ with he <;> exact hτ
    rw [h1] at hs; simpa using hs

/-- For even `d` with `Even (d / 2)`,
`posMatStab d (d + 2) ≃* (A_{d+2} ∩ (S_{(d+2)/2} × S_{(d+2)/2})) ⋊ S_2`
(`prop:convex autos even` (ii), L435). -/
noncomputable def posMatStabEvenSuccEvenEquiv {d : ℕ} (hd : Even d) (hdiv : Even (d / 2)) :
    posMatStab d (d + 2) ≃*
      SemidirectProduct (evenSignProdSubgroup ((d + 2) / 2) ((d + 2) / 2))
        (Equiv.Perm (Fin 2)) (permTwoActEvenBase ((d + 2) / 2)) := by
  let m := (d + 2) / 2
  let K := MonoidHom.ker (evenWreathBaseSignHom m)
  let e1 : posMatStab d (d + 2) ≃* K :=
    { toFun := fun σ ↦ ⟨cyclicPolytopeAutEvenSuccEquiv hd
          ⟨σ.1, posMatStab_le_cyclicPolytopeAut d (d + 2) σ.2⟩, by
        have hmem := (posMatStab_even_succ_eq_ker hd).le σ.2
        simp only [hdiv, ↓reduceIte, Subgroup.mem_map, Subgroup.mem_comap, Subgroup.coe_subtype,
          MulEquiv.coe_toMonoidHom] at hmem
        obtain ⟨τ, hτ, hteq⟩ := hmem
        have : τ = ⟨σ.1, posMatStab_le_cyclicPolytopeAut d (d + 2) σ.2⟩ := Subtype.ext hteq
        rw [← this]; exact hτ⟩
      invFun := fun w ↦ ⟨((cyclicPolytopeAutEvenSuccEquiv hd).symm w.1).1, by
        rw [posMatStab_even_succ_eq_ker hd]
        refine ⟨(cyclicPolytopeAutEvenSuccEquiv hd).symm w.1, ?_, rfl⟩
        change (cyclicPolytopeAutEvenSuccEquiv hd).symm w.1 ∈
          Subgroup.comap (cyclicPolytopeAutEvenSuccEquiv hd).toMonoidHom _
        rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply,
          ite_eq_left hdiv]
        exact w.2⟩
      left_inv := fun σ ↦ Subtype.ext (by
        change ((cyclicPolytopeAutEvenSuccEquiv hd).symm (cyclicPolytopeAutEvenSuccEquiv hd _)).1
          = σ.1
        rw [(cyclicPolytopeAutEvenSuccEquiv hd).symm_apply_apply])
      right_inv := fun w ↦ Subtype.ext (by
        change cyclicPolytopeAutEvenSuccEquiv hd
          ((cyclicPolytopeAutEvenSuccEquiv hd).symm w.1) = w.1
        exact (cyclicPolytopeAutEvenSuccEquiv hd).apply_symm_apply w.1)
      map_mul' := fun a b ↦ Subtype.ext (by
        have hmul : (⟨(a * b).1, posMatStab_le_cyclicPolytopeAut d (d + 2) (a * b).2⟩ :
            cyclicPolytopeAut d (d + 2)) =
            ⟨a.1, posMatStab_le_cyclicPolytopeAut d (d + 2) a.2⟩ *
            ⟨b.1, posMatStab_le_cyclicPolytopeAut d (d + 2) b.2⟩ := Subtype.ext rfl
        change (cyclicPolytopeAutEvenSuccEquiv hd
            ⟨(a * b).1, posMatStab_le_cyclicPolytopeAut d (d + 2) (a * b).2⟩ :
            TauCeti.WreathProduct (Equiv.Perm (Fin m)) (Fin 2)) =
          (cyclicPolytopeAutEvenSuccEquiv hd
            ⟨a.1, posMatStab_le_cyclicPolytopeAut d (d + 2) a.2⟩ :
            TauCeti.WreathProduct (Equiv.Perm (Fin m)) (Fin 2)) *
          (cyclicPolytopeAutEvenSuccEquiv hd
            ⟨b.1, posMatStab_le_cyclicPolytopeAut d (d + 2) b.2⟩ :
            TauCeti.WreathProduct (Equiv.Perm (Fin m)) (Fin 2))
        rw [hmul, map_mul]) }
  let e2 : K ≃* SemidirectProduct (evenSignProdSubgroup m m)
      (Equiv.Perm (Fin 2)) (permTwoActEvenBase m) :=
    { toFun := fun w ↦ ⟨⟨(w.1.left 0, w.1.left 1),
        (mem_evenSignProdSubgroup_iff _).mpr w.2⟩, w.1.right⟩
      invFun := fun p ↦ ⟨⟨fun i ↦ if i = 0 then p.left.1.1 else p.left.1.2, p.right⟩, by
        rw [MonoidHom.mem_ker, evenWreathBaseSignHom_apply]
        exact (mem_evenSignProdSubgroup_iff p.left.1).mp p.left.2⟩
      left_inv := fun w ↦ Subtype.ext (SemidirectProduct.ext
        (funext fun i ↦ by fin_cases i <;> rfl) rfl)
      right_inv := fun p ↦ SemidirectProduct.ext (Subtype.ext (Prod.ext rfl rfl)) rfl
      map_mul' := fun a b ↦ by
        refine SemidirectProduct.ext (Subtype.ext (Prod.ext ?_ ?_)) rfl
        · change (a.1 * b.1).left 0 = a.1.left 0 * (permTwoActEvenBase m a.1.right
            ⟨(b.1.left 0, b.1.left 1), (mem_evenSignProdSubgroup_iff _).mpr b.2⟩).1.1
          rw [TauCeti.PermutationWreathProduct.mul_left]
          rcases fin_two_eq_one_or_swap a.1.right with ha | ha <;>
            simp [permTwoActEvenBase, ha, Equiv.Perm.smul_def]
        · change (a.1 * b.1).left 1 = a.1.left 1 * (permTwoActEvenBase m a.1.right
            ⟨(b.1.left 0, b.1.left 1), (mem_evenSignProdSubgroup_iff _).mpr b.2⟩).1.2
          rw [TauCeti.PermutationWreathProduct.mul_left]
          rcases fin_two_eq_one_or_swap a.1.right with ha | ha <;>
            simp [permTwoActEvenBase, ha, Equiv.Perm.smul_def] }
  exact e1.trans e2

/-- For even `d` with `Odd (d / 2)`, `posMatStab d (d + 2) ≃* ker(evenWreathSignHom ((d+2)/2))`
(`prop:convex autos even` (iii), L436). -/
noncomputable def posMatStabEvenSuccOddEquiv {d : ℕ} (hd : Even d) (hdiv : Odd (d / 2)) :
    posMatStab d (d + 2) ≃* MonoidHom.ker (evenWreathSignHom ((d + 2) / 2)) :=
  have hnot : ¬ Even (d / 2) := Nat.not_even_iff_odd.mpr hdiv
  { toFun := fun σ ↦ ⟨cyclicPolytopeAutEvenSuccEquiv hd
        ⟨σ.1, posMatStab_le_cyclicPolytopeAut d (d + 2) σ.2⟩, by
      have hmem := (posMatStab_even_succ_eq_ker hd).le σ.2
      simp only [hnot, ↓reduceIte, Subgroup.mem_map, Subgroup.mem_comap, Subgroup.coe_subtype,
        MulEquiv.coe_toMonoidHom] at hmem
      obtain ⟨τ, hτ, hteq⟩ := hmem
      have : τ = ⟨σ.1, posMatStab_le_cyclicPolytopeAut d (d + 2) σ.2⟩ := Subtype.ext hteq
      rw [← this]; exact hτ⟩
    invFun := fun w ↦ ⟨((cyclicPolytopeAutEvenSuccEquiv hd).symm w.1).1, by
      rw [posMatStab_even_succ_eq_ker hd]
      refine ⟨(cyclicPolytopeAutEvenSuccEquiv hd).symm w.1, ?_, rfl⟩
      change (cyclicPolytopeAutEvenSuccEquiv hd).symm w.1 ∈
        Subgroup.comap (cyclicPolytopeAutEvenSuccEquiv hd).toMonoidHom _
      rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply,
        ite_eq_right hnot]
      exact w.2⟩
    left_inv := fun σ ↦ Subtype.ext (by
      change ((cyclicPolytopeAutEvenSuccEquiv hd).symm (cyclicPolytopeAutEvenSuccEquiv hd _)).1
        = σ.1
      rw [(cyclicPolytopeAutEvenSuccEquiv hd).symm_apply_apply])
    right_inv := fun w ↦ Subtype.ext (by
      change cyclicPolytopeAutEvenSuccEquiv hd
        ((cyclicPolytopeAutEvenSuccEquiv hd).symm w.1) = w.1
      exact (cyclicPolytopeAutEvenSuccEquiv hd).apply_symm_apply w.1)
    map_mul' := fun a b ↦ Subtype.ext (by
      have hmul : (⟨(a * b).1, posMatStab_le_cyclicPolytopeAut d (d + 2) (a * b).2⟩ :
          cyclicPolytopeAut d (d + 2)) =
          ⟨a.1, posMatStab_le_cyclicPolytopeAut d (d + 2) a.2⟩ *
          ⟨b.1, posMatStab_le_cyclicPolytopeAut d (d + 2) b.2⟩ := Subtype.ext rfl
      change (cyclicPolytopeAutEvenSuccEquiv hd
          ⟨(a * b).1, posMatStab_le_cyclicPolytopeAut d (d + 2) (a * b).2⟩ :
          TauCeti.WreathProduct (Equiv.Perm (Fin ((d + 2) / 2))) (Fin 2)) =
        (cyclicPolytopeAutEvenSuccEquiv hd
          ⟨a.1, posMatStab_le_cyclicPolytopeAut d (d + 2) a.2⟩ :
          TauCeti.WreathProduct (Equiv.Perm (Fin ((d + 2) / 2))) (Fin 2)) *
        (cyclicPolytopeAutEvenSuccEquiv hd
          ⟨b.1, posMatStab_le_cyclicPolytopeAut d (d + 2) b.2⟩ :
          TauCeti.WreathProduct (Equiv.Perm (Fin ((d + 2) / 2))) (Fin 2))
      rw [hmul, map_mul]) }

/-- For even `d`, `d + 3 ≤ n`, and `Even (d / 2)`, `posMatStab d n = cyclicPolytopeAut d n`. -/
theorem posMatStab_even_ge_even {d n : ℕ} (hd2 : 2 ≤ d) (hd : Even d) (hdn : d + 3 ≤ n)
    (hdiv : Even (d / 2)) : posMatStab d n = cyclicPolytopeAut d n := by
  refine le_antisymm (posMatStab_le_cyclicPolytopeAut d n) ?_
  have hrev : (Fin.revPerm : Equiv.Perm (Fin n)) ∈ posMatStab d n := by
    rw [revPerm_mem_posMatStab_iff (by omega), neg_one_pow_succ_choose_two_even hd]; simp [hdiv]
  have hrot : finRotate n ∈ posMatStab d n := mem_posMatStab_iff.mpr fun x hx ↦
    isPositiveMatrix_iff.mpr (isPositive_permPts_finRotate_of_even hd (by omega)
      (isPositiveMatrix_iff.mp hx))
  refine (cyclicPolytopeAut_even_ge_le_closure hd2 hd hdn).trans
    ((Subgroup.closure_le (posMatStab d n)).mpr ?_)
  rintro σ (rfl | rfl) <;> assumption

/-- Isomorphism `posMatStab d n ≃* DihedralGroup n` for even `d ≥ 2`, `n ≥ d + 3`,
`Even (d / 2)` (`prop:convex autos even` (iv), L437). -/
noncomputable def posMatStabEvenGeEvenEquiv {d n : ℕ} (hd2 : 2 ≤ d) (hd : Even d)
    (hdn : d + 3 ≤ n) (hdiv : Even (d / 2)) : posMatStab d n ≃* DihedralGroup n :=
  (MulEquiv.subgroupCongr (posMatStab_even_ge_even hd2 hd hdn hdiv)).trans
    (cyclicPolytopeAutEvenGeEquiv hd2 hd hdn)

private lemma revPerm_mul_finRotate_eq {n : ℕ} (hn : 1 ≤ n) :
    (Fin.revPerm : Equiv.Perm (Fin n)) * finRotate n * Fin.revPerm = (finRotate n)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left (Equiv.Perm.ext fun i ↦ ?_)
  rcases n with _ | m; · omega
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Fin.revPerm_apply]
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [finRotate_last, Fin.rev_zero, finRotate_last, Fin.rev_zero]
  · have hsucc : finRotate (m + 1) j.castSucc = j.succ := by simp
    rw [hsucc]
    let k : Fin m := ⟨m - (j.1 + 1), by omega⟩
    have hk : j.succ.rev = k.castSucc := Fin.ext (by simp [k, Fin.val_rev])
    rw [hk, show finRotate (m + 1) k.castSucc = k.succ by simp]
    exact Fin.ext (by simp [k, Fin.val_rev]; omega)

private lemma mem_closure_revPerm_finRotate_split {n : ℕ} (hn : 1 ≤ n)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Subgroup.closure ({Fin.revPerm, finRotate n} : Set (Equiv.Perm (Fin n)))) :
    σ ∈ Subgroup.zpowers (finRotate n) ∨
      (Fin.revPerm : Equiv.Perm (Fin n)) * σ ∈ Subgroup.zpowers (finRotate n) := by
  let H := Subgroup.zpowers (finRotate n)
  have hrev2 : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 :=
    Equiv.Perm.ext Fin.rev_rev
  have hconj (g : Equiv.Perm (Fin n)) (hg : g ∈ H) :
      Fin.revPerm * g * Fin.revPerm ∈ H := by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    have hinv_rev : (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ = Fin.revPerm :=
      inv_eq_of_mul_eq_one_left hrev2
    have hc : Fin.revPerm * (finRotate n ^ k) * Fin.revPerm =
        (Fin.revPerm * finRotate n * Fin.revPerm) ^ k := by
      have hmap := map_zpow (MulAut.conj (Fin.revPerm : Equiv.Perm (Fin n))) (finRotate n) k
      simpa only [MulAut.conj_apply, hinv_rev] using hmap
    rw [hc, revPerm_mul_finRotate_eq hn]
    exact Subgroup.zpow_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers _)) k
  induction hσ using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · right; rw [hrev2]; exact H.one_mem
    · left; exact Subgroup.mem_zpowers _
  | one => left; exact H.one_mem
  | mul x y _ _ ihx ihy =>
    rcases ihx with hx | hx <;> rcases ihy with hy | hy
    · left; exact H.mul_mem hx hy
    · right
      have h1 : (Fin.revPerm : Equiv.Perm (Fin n)) * (x * y) =
          (Fin.revPerm * x * Fin.revPerm) * (Fin.revPerm * y) := by
        calc (Fin.revPerm : Equiv.Perm (Fin n)) * (x * y)
            = Fin.revPerm * x * 1 * y := by rw [mul_one, mul_assoc]
          _ = Fin.revPerm * x * (Fin.revPerm * Fin.revPerm) * y := by rw [hrev2]
          _ = (Fin.revPerm * x * Fin.revPerm) * (Fin.revPerm * y) := by
              simp only [mul_assoc]
      rw [h1]; exact H.mul_mem (hconj x hx) hy
    · right
      rw [← mul_assoc]; exact H.mul_mem hx hy
    · left
      have h1 : x * y = (Fin.revPerm * (Fin.revPerm * x) * Fin.revPerm) *
          (Fin.revPerm * y) := by
        have hx' : Fin.revPerm * (Fin.revPerm * x) = x := by
          rw [← mul_assoc, hrev2, one_mul]
        have hy' : Fin.revPerm * (Fin.revPerm * y) = y := by
          rw [← mul_assoc, hrev2, one_mul]
        calc x * y
            = (Fin.revPerm * (Fin.revPerm * x)) * (Fin.revPerm * (Fin.revPerm * y)) := by
              rw [hx', hy']
          _ = (Fin.revPerm * (Fin.revPerm * x) * Fin.revPerm) * (Fin.revPerm * y) := by
              simp only [mul_assoc]
      rw [h1]; exact H.mul_mem (hconj _ hx) hy
  | inv x _ ihx =>
    rcases ihx with hx | hx
    · left; exact H.inv_mem hx
    · right
      have h1 : (Fin.revPerm : Equiv.Perm (Fin n)) * x⁻¹ =
          Fin.revPerm * (Fin.revPerm * x)⁻¹ * Fin.revPerm := by
        simp only [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      rw [h1]; exact hconj _ (H.inv_mem hx)

/-- For even `d ≥ 2`, `d + 3 ≤ n`, and `Odd (d / 2)`,
`posMatStab d n = Subgroup.zpowers (finRotate n)`. -/
theorem posMatStab_even_ge_odd {d n : ℕ} (hd2 : 2 ≤ d) (hd : Even d) (hdn : d + 3 ≤ n)
    (hdiv : Odd (d / 2)) : posMatStab d n = Subgroup.zpowers (finRotate n) := by
  have hrot : finRotate n ∈ posMatStab d n := mem_posMatStab_iff.mpr fun x hx ↦
    isPositiveMatrix_iff.mpr (isPositive_permPts_finRotate_of_even hd (by omega)
      (isPositiveMatrix_iff.mp hx))
  have hrev_not : (Fin.revPerm : Equiv.Perm (Fin n)) ∉ posMatStab d n := by
    rw [revPerm_mem_posMatStab_iff (by omega), neg_one_pow_succ_choose_two_even hd]
    simp [Nat.not_even_iff_odd.mpr hdiv]; norm_num
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr hrot)
  intro σ hσ
  have hc := cyclicPolytopeAut_even_ge_le_closure hd2 hd hdn
    (posMatStab_le_cyclicPolytopeAut d n hσ)
  rcases mem_closure_revPerm_finRotate_split (by omega) hc with hmem | hmem
  · exact hmem
  · exfalso
    have h1 := (posMatStab d n).mul_mem (Subgroup.zpowers_le.mpr hrot hmem)
      ((posMatStab d n).inv_mem hσ)
    rw [mul_assoc, mul_inv_cancel, mul_one] at h1
    exact hrev_not h1

private lemma finRotate_pow_val {m : ℕ} (k : ℕ) (i : Fin (m + 1)) :
    ((finRotate (m + 1) ^ k) i).1 = (i.1 + k) % (m + 1) := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp ((finRotate (m + 1) ^ k) i).isLt) with hlast | hlt
    · have hfn : (finRotate (m + 1) ^ k) i = Fin.last m := Fin.ext hlast
      rw [hfn, finRotate_last, Fin.val_zero]
      have hmod : (i.1 + k) % (m + 1) = m := ih.symm.trans hlast
      rw [show i.1 + (k + 1) = i.1 + k + 1 by omega, Nat.add_mod, hmod]
      simp
    · let j : Fin m := ⟨((finRotate (m + 1) ^ k) i).1, hlt⟩
      have hfn : (finRotate (m + 1) ^ k) i = j.castSucc := Fin.ext rfl
      have hsucc (u : Fin m) : finRotate (m + 1) u.castSucc = u.succ := by simp
      have hrot := hsucc j
      rw [hfn, hrot, Fin.val_succ, ih]
      have h1 : (i.1 + k) % (m + 1) + 1 < m + 1 := by omega
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · fin_cases i; simp at hlt
      · have hmod1 : 1 % (m + 1) = 1 := Nat.mod_eq_of_lt (by omega)
        conv_rhs => rw [show i.1 + (k + 1) = (i.1 + k) + 1 by omega, Nat.add_mod, hmod1,
          Nat.mod_eq_of_lt h1]

private lemma orderOf_finRotate {n : ℕ} (hn : 1 ≤ n) : orderOf (finRotate n) = n := by
  rcases n with _ | m; · omega
  refine orderOf_eq_of_pow_and_pow_div_prime (Equiv.Perm.ext fun i ↦ Fin.ext <| by
      rw [finRotate_pow_val, Equiv.Perm.one_apply, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])
    fun p hp hpn heq ↦ ?_
  have h0 := congrArg (fun σ : Equiv.Perm (Fin (m + 1)) ↦ (σ 0).1) heq
  rw [finRotate_pow_val, Fin.val_zero, zero_add, Equiv.Perm.one_apply, Fin.val_zero,
    Nat.mod_eq_of_lt (Nat.div_lt_self (Nat.succ_pos m) hp.one_lt)] at h0
  exact absurd h0 (Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos m) hpn) hp.pos).ne'

/-- Isomorphism `posMatStab d n ≃* Multiplicative (ZMod n)` for even `d ≥ 2`, `n ≥ d + 3`,
`Odd (d / 2)` (`prop:convex autos even` (v), L438). -/
noncomputable def posMatStabEvenGeOddEquiv {d n : ℕ} (hd2 : 2 ≤ d) (hd : Even d)
    (hdn : d + 3 ≤ n) (hdiv : Odd (d / 2)) :
    posMatStab d n ≃* Multiplicative (ZMod n) := by
  have : NeZero n := ⟨by omega⟩
  have hord : orderOf (finRotate n) = n := orderOf_finRotate (by omega)
  have hsub : posMatStab d n = Subgroup.zpowers (finRotate n) :=
    posMatStab_even_ge_odd hd2 hd hdn hdiv
  let φ : Multiplicative (ZMod n) →* posMatStab d n :=
    { toFun := fun x ↦ ⟨finRotate n ^ (Multiplicative.toAdd x).val,
        hsub ▸ Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y ↦ Subtype.ext <| by
        change finRotate n ^ ((Multiplicative.toAdd x + Multiplicative.toAdd y).val) =
          finRotate n ^ (Multiplicative.toAdd x).val * finRotate n ^ (Multiplicative.toAdd y).val
        calc finRotate n ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val
            = finRotate n ^ (((Multiplicative.toAdd x).val +
                (Multiplicative.toAdd y).val) % n) := by rw [ZMod.val_add]
          _ = finRotate n ^ ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) := by
              conv_rhs => rw [← pow_mod_orderOf, hord]
          _ = finRotate n ^ (Multiplicative.toAdd x).val *
                finRotate n ^ (Multiplicative.toAdd y).val := pow_add _ _ _ }
  refine (MulEquiv.ofBijective φ ⟨fun x y hxy ↦ ?_, fun σ ↦ ?_⟩).symm
  · have hpow : finRotate n ^ (Multiplicative.toAdd x).val =
        finRotate n ^ (Multiplicative.toAdd y).val := congrArg Subtype.val hxy
    have hx := (Multiplicative.toAdd x).val_lt
    have hy := (Multiplicative.toAdd y).val_lt
    have hmod : (Multiplicative.toAdd x).val = (Multiplicative.toAdd y).val := by
      have hz1 : (finRotate n : Equiv.Perm (Fin n)) ^
          ((Multiplicative.toAdd x).val : ℤ) =
          finRotate n ^ ((Multiplicative.toAdd y).val : ℤ) := by norm_cast
      have hdv' : (orderOf (finRotate n) : ℤ) ∣
          ((Multiplicative.toAdd x).val : ℤ) - (Multiplicative.toAdd y).val := by
        rw [orderOf_dvd_iff_zpow_eq_one, zpow_sub, hz1, mul_inv_cancel]
      rw [hord] at hdv'
      obtain ⟨q, hq⟩ := hdv'
      rcases le_or_gt q (-1) with hq1 | hq0
      · nlinarith
      · rcases eq_or_lt_of_le (Int.lt_iff_add_one_le.mp hq0) with rfl | hq1
        · omega
        · nlinarith
    exact Multiplicative.toAdd.injective (ZMod.val_injective n hmod)
  · have hmem : σ.1 ∈ Subgroup.zpowers (finRotate n) := hsub ▸ σ.2
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    let a : ZMod n := (k : ZMod n)
    refine ⟨Multiplicative.ofAdd a, Subtype.ext ?_⟩
    change finRotate n ^ a.val = σ.1
    have hmod : ((a.val : ℕ) : ℤ) = k % (n : ℤ) := ZMod.val_intCast (n := n) k
    calc finRotate n ^ a.val
        = finRotate n ^ ((a.val : ℕ) : ℤ) := (zpow_natCast _ _).symm
      _ = finRotate n ^ (k % (orderOf (finRotate n) : ℤ)) := by rw [hord, hmod]
      _ = finRotate n ^ k := zpow_mod_orderOf (finRotate n) k
      _ = σ.1 := hk

/-- **Classification of `C^d_n` for even `d` (`prop:convex autos even`, L431–439)**. Part (iv)
adds `2 ≤ d` (since `d = 0, n ≥ 4` gives `posMatStab 0 n = ⊤ ≅ S_n ≇ D_n`; see
`README.md#formalization-notes` §11 and `LowDimErrata.lean`). -/
theorem prop_convex_autos_even {d n : ℕ} (hd : Even d) :
    (n = d + 1 → posMatStab d n = alternatingGroup (Fin n)) ∧
    (n = d + 2 → Even (d / 2) → Nonempty (posMatStab d n ≃*
      SemidirectProduct (evenSignProdSubgroup (n / 2) (n / 2))
        (Equiv.Perm (Fin 2)) (permTwoActEvenBase (n / 2)))) ∧
    (n = d + 2 → Odd (d / 2) → Nonempty (posMatStab d n ≃*
      MonoidHom.ker (evenWreathSignHom (n / 2)))) ∧
    (2 ≤ d → d + 3 ≤ n → Even (d / 2) → Nonempty (posMatStab d n ≃* DihedralGroup n)) ∧
    (d + 3 ≤ n → Odd (d / 2) →
      Nonempty (posMatStab d n ≃* Multiplicative (ZMod n))) :=
  ⟨by rintro rfl; exact posMatStab_simplex_eq_alternating d,
   by rintro rfl hdiv; exact ⟨posMatStabEvenSuccEvenEquiv hd hdiv⟩,
   by rintro rfl hdiv; exact ⟨posMatStabEvenSuccOddEquiv hd hdiv⟩,
   fun hd2 hdn hdiv ↦ ⟨posMatStabEvenGeEvenEquiv hd2 hd hdn hdiv⟩,
   fun hdn hdiv ↦ by
     have hd2 : 2 ≤ d := by
       obtain ⟨k, rfl⟩ := hd; by_contra hlt; have : k = 0 := by omega
       subst this; exact Nat.not_even_iff_odd.mpr hdiv Even.zero
     exact ⟨posMatStabEvenGeOddEquiv hd2 hd hdn hdiv⟩⟩

/-- **Corollary (`cor:ev dim conv pres`, L453–458)**: for even `d`, every permutation in
`cyclicPolytopeAut d n` (and hence every combinatorial automorphism of a cyclic `d`-polytope
`conv(x)`) preserves constant minor sign `HasConstMinorSign`. -/
theorem cor_ev_dim_conv_pres {d n : ℕ} (hd : Even d) :
    (∀ σ ∈ cyclicPolytopeAut d n, ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      HasConstMinorSign x → HasConstMinorSign (permPts σ x)) ∧
    (d + 1 ≤ n → ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      IsPositiveMatrix x → ∀ φ : CombAut (convexHull ℝ (Set.range x)),
        ∃ σ ∈ cyclicPolytopeAut d n,
          (∀ F : {F // Convex.IsFace (convexHull ℝ (Set.range x)) F},
            (φ F).1 = convexHull ℝ (x '' (σ '' {i : Fin n | x i ∈ F.1}))) ∧
          HasConstMinorSign (permPts σ x)) := by
  have hperm : ∀ σ ∈ cyclicPolytopeAut d n, ∀ x : Fin n → Pt d,
      HasConstMinorSign x → HasConstMinorSign (permPts σ x) := by
    intro σ hσ x hx
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · exact hasConstMinorSign_iff.mpr (Or.inl (isPositiveMatrix_iff.mpr fun _ ↦ by
        rw [Matrix.det_fin_one, Affine.Simplex.borderedVertexMatrix_zero_apply]; norm_num))
    have hd2 : 2 ≤ d := by obtain ⟨k, rfl⟩ := hd; omega
    by_cases hle : n ≤ d
    · exact hasConstMinorSign_iff.mpr (Or.inl (isPositiveMatrix_iff.mpr fun f ↦ by
        have hcard := Fintype.card_le_of_injective f f.injective
        simp only [Fintype.card_fin] at hcard
        omega))
    rcases lt_trichotomy n (d + 2) with hlt | heq | hgt
    · obtain rfl : n = d + 1 := by omega
      exact hasConstMinorSign_permPts_simplex σ hx
    · subst heq
      let τ : cyclicPolytopeAut d (d + 2) := ⟨σ, hσ⟩
      let w := cyclicPolytopeAutEvenSuccEquiv hd τ
      let s : ℤˣ := if Even (d / 2) then evenWreathBaseSignHom ((d + 2) / 2) w
        else evenWreathSignHom ((d + 2) / 2) w
      have hmin := even_succ_wreath_minor_sign hd τ hx
      rw [hasConstMinorSign_iff] at hx ⊢
      rcases Int.units_eq_one_or s with hs1 | hs1 <;> dsimp only [s, w] at hs1
      · rcases hx with hp | hn
        · exact Or.inl (isPositiveMatrix_iff.mpr fun f ↦ by
            have h := (hmin f).1 (isPositiveMatrix_iff.mp hp f)
            rwa [hs1, Units.val_one, Int.cast_one, one_mul] at h)
        · exact Or.inr fun f ↦ by
            have h := (hmin f).2 (hn f)
            rwa [hs1, Units.val_one, Int.cast_one, one_mul] at h
      · rcases hx with hp | hn
        · exact Or.inr fun f ↦ by
            have h := (hmin f).1 (isPositiveMatrix_iff.mp hp f)
            rw [hs1, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
              neg_one_mul, neg_pos] at h
            exact h
        · exact Or.inl (isPositiveMatrix_iff.mpr fun f ↦ by
            have h := (hmin f).2 (hn f)
            rw [hs1, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
              neg_one_mul, neg_lt_zero] at h
            exact h)
    · have hdn : d + 3 ≤ n := hgt
      have hc := cyclicPolytopeAut_even_ge_le_closure hd2 hd hdn hσ
      clear hσ
      induction hc using Subgroup.closure_induction generalizing x with
      | mem g hg =>
        rcases hg with rfl | rfl
        · exact hasConstMinorSign_permPts_revPerm hx
        · exact hasConstMinorSign_permPts_finRotate_of_even hd (by omega) hx
      | one => simpa only [permPts_one] using hx
      | mul a b _ _ iha ihb =>
        rw [permPts_mul]; exact iha (permPts b x) (ihb x hx)
      | inv g _ ih =>
        have hpres : ∀ y : Fin n → Pt d, HasConstMinorSign y →
            HasConstMinorSign (permPts g y) := fun y hy ↦ ih y hy
        have hpow (k : ℕ) : HasConstMinorSign (permPts (g ^ k) x) :=
          Nat.rec (by simpa only [pow_zero, permPts_one] using hx)
            (fun _ ihk ↦ by rw [pow_succ', permPts_mul]; exact hpres _ ihk) k
        have hg_inv : g⁻¹ = g ^ (orderOf g - 1) := inv_eq_iff_mul_eq_one.mpr (by
          rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one])
        rw [hg_inv]
        exact hpow (orderOf g - 1)
  refine ⟨hperm, fun hdn x hx φ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · refine ⟨1, (cyclicPolytopeAut 0 n).one_mem, fun F ↦ ?_,
      hperm 1 (cyclicPolytopeAut 0 n).one_mem x (hasConstMinorSign_iff.mpr (Or.inl hx))⟩
    let P := convexHull ℝ (Set.range x)
    rcases Set.eq_empty_or_nonempty F.1 with hF | ⟨y, hy⟩
    · have hbot : F ≤ φ.symm ⟨∅, Convex.isFace_empty P⟩ := by
        change F.1 ⊆ (φ.symm ⟨∅, Convex.isFace_empty P⟩).1
        rw [hF]; exact Set.empty_subset _
      have hφbot : φ F ≤ ⟨∅, Convex.isFace_empty P⟩ := φ.le_symm_apply.mp hbot
      have hφbot' : (φ F).1 ⊆ ∅ := hφbot
      rw [hF, Set.subset_empty_iff.mp hφbot']; simp
    · have hFu : F.1 = Set.univ := Set.eq_univ_iff_forall.mpr fun z ↦
        (Subsingleton.elim z y).symm ▸ hy
      have hPu : P = Set.univ := Set.eq_univ_iff_forall.mpr fun z ↦
        (Subsingleton.elim z (x ⟨0, hdn⟩)).symm ▸ subset_convexHull ℝ _ ⟨⟨0, hdn⟩, rfl⟩
      have htop : φ.symm ⟨P, Convex.isFace_self P⟩ ≤ F := fun z _ ↦ hFu ▸ Set.mem_univ z
      have hφtop : ⟨P, Convex.isFace_self P⟩ ≤ φ F := φ.symm_apply_le.mp htop
      have hφtop' : P ⊆ (φ F).1 := hφtop
      have hφeq : (φ F).1 = P := Set.Subset.antisymm (φ F).2.subset hφtop'
      rw [hφeq]
      simp [P, hFu]
  · have hd2 : 2 ≤ d := by obtain ⟨k, rfl⟩ := hd; omega
    let σ := combAutEquivCyclicPolytopeAut_of_isPositiveMatrix hd2 hdn hx φ
    exact ⟨σ.1, σ.2,
      combAutEquivCyclicPolytopeAut_of_isPositiveMatrix_apply_face hd2 hdn hx φ,
      hperm σ.1 σ.2 x (hasConstMinorSign_iff.mpr (Or.inl hx))⟩

end EvenStabilizer

/-! ### 2. Zariski density of `PositiveMatrices` and `signedVolWord d ∈ posMatStab` -/
section ZariskiDensity

/-- Positive `(d + 1) × n` configurations viewed as a subset of coordinate space
`Fin n × Fin d → ℝ`. -/
def positiveMatrixCoords (d n : ℕ) : Set (Fin n × Fin d → ℝ) :=
  {z | IsPositiveMatrix fun i ↦ WithLp.toLp 2 fun j ↦ z (i, j)}

/-- Only the zero polynomial vanishes on all positive matrix coordinate tuples. -/
theorem vanishingIdeal_positiveMatrixCoords_eq_bot (d n : ℕ) :
    MvPolynomial.vanishingIdeal ℝ (positiveMatrixCoords d n) = ⊥ := by
  rw [eq_bot_iff]; intro P hP
  refine aeval_eq_zero_of_forall_isPositive P fun x hx ↦ ?_
  let z : Fin n × Fin d → ℝ := fun p ↦ x p.1 p.2
  have hz : z ∈ positiveMatrixCoords d n := isPositiveMatrix_iff.mpr hx
  simpa [z, MvPolynomial.aeval_eq_eval] using hP z hz

/-- The Zariski closure of `positiveMatrixCoords d n` in `(ℝ^d)^n` is the whole space
(`L138`, `L472`). -/
theorem zariskiClosure_positiveMatrixCoords (d n : ℕ) :
    MvPolynomial.zariskiClosure ℝ (positiveMatrixCoords d n) = Set.univ := by
  rw [MvPolynomial.zariskiClosure_apply, vanishingIdeal_positiveMatrixCoords_eq_bot,
    MvPolynomial.zeroLocus_bot, Set.top_eq_univ]

/-- `positiveMatrixCoords d n` is dense in the affine Zariski topology on `Fin n × Fin d → ℝ`. -/
theorem dense_affineZariski_positiveMatrixCoords (d n : ℕ) :
    @Dense (Fin n × Fin d → ℝ) (AlgebraicGeometry.affineZariskiTopology ℝ (Fin n × Fin d))
      (positiveMatrixCoords d n) :=
  AlgebraicGeometry.dense_affineZariski_of_vanishingIdeal_eq_bot
    (vanishingIdeal_positiveMatrixCoords_eq_bot d n)

/-- **Volume invariance (`L138`)**: for `1 ≤ d`, `d + 1 ≤ n`, `signedVolWord d` lies in
`invWords d n (posMatStab d n)`. -/
theorem signedVolWord_mem_posMatStab {d n : ℕ} (hd : 1 ≤ d) (hdn : d + 1 ≤ n) :
    signedVolWord d ∈ invWords d n (posMatStab d n) :=
  signedVolWord_mem_invWords_of_stabilizes hd hdn (posMatStab d n) fun _ hσ _ hx ↦
    isPositiveMatrix_iff.mp ((mem_posMatStab_iff.mp hσ) _ (isPositiveMatrix_iff.mpr hx))

end ZariskiDensity

end Papers.arxiv_2412_11283

