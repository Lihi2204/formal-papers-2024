module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Mu, Volkmar Welker, "Total positivity
   and two inequalities by Athanasiadis and Tzanaki", arXiv:2404.03500 (arXiv:2404.03500v2),
   https://arxiv.org/abs/2404.03500. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.HVector
public import PaperLib.Analysis.TotalPositivity.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Edgewise.Basic

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Edgewise Subdivision `h`-Vector Matrix and Boehm Knot Insertion

Formalization under standard Lean axioms of the combinatorial `h`-vector transformation matrix
`edgewiseHMatrix` for `TauCeti`'s `PreAbstractSimplicialComplex.edgewiseSubdivision K r` together
with divided differences and Boehm's multi-step knot-insertion transition theorem, supporting
Theorem 2.5 (`\label{thm:edge}`, Mao–Wang `[MW22]` and Diaconis–Fulman `[DF09]`, `main.tex`
lines 365–376) from Lili Mu and Volkmar Welker, *Total positivity and two inequalities by
Athanasiadis and Tzanaki* (`arXiv:2404.03500v2`):

1. **Edgewise `h`-vector transformation matrix**: `edgewiseHMatrix R r d` of size
   `(d + 1) × (d + 1)` has `(i, j)` entry equal to the `X^(r * i - j)` coefficient of
   `(∑ a < r, X^a)^d`, satisfying `edgewiseHMatrix R r 0 = 1`, `edgewiseHMatrix R 1 d = 1`,
   and reversal symmetry `h_{d - i, d - j} = h_{i, j}`.
2. **Edgewise subdivision `h`-vector transformation**: for any finite ordered simplicial precomplex
   `K` with `∀ σ ∈ K, σ.card ≤ d` and `1 ≤ r`, `h^{\mathrm{esd}_r(K)} = H_{\mathrm{esd}_r} h^K`.
3. **Divided differences and Boehm's knot insertion**: one-step knot insertion produces
   nonnegative upper two-banded transition matrices, yielding rectangularly totally nonnegative
   multi-step transition matrices across refined knot sequences.

## Main declarations

* `Papers.«arxiv-2404.03500».edgewiseHMatrix`, `edgewiseHMatrix_rev`
* `Papers.«arxiv-2404.03500».edgewiseSubdivision_faces_finite`,
  `card_le_of_mem_edgewiseSubdivision`, `sum_choose_mul_edgewiseSubdivision_augFaceCount`
* `Papers.«arxiv-2404.03500».edgewiseSubdivision_hVector_eq_mulVec_int`,
  `edgewiseSubdivision_hNumber_eq_sum`, `edgewiseSubdivision_hVector_eq_mulVec_real`,
  `edgewiseSubdivision_top_hNumber_eq`
* `Papers.«arxiv-2404.03500».divDiffList`, `divDiff`, `divDiffList_perm`,
  `isTotallyNonnegRect_of_upperTwoBanded`, `exists_step_upperTwoBanded_of_insert`

## Source correspondence

* `main.tex` (`arXiv:2404.03500v2`), lines 365–376, Theorem 2.5
  (`\label{thm:edge}`, Mao–Wang `[MW22]` and Diaconis–Fulman `[DF09]`).

-/

@[expose] public section

open scoped Matrix BigOperators Polynomial

namespace Papers.arxiv_2404_03500

/-! ### 1. The edgewise `h`-vector transformation matrix -/

section EdgewiseMatrix

/-- The `(d + 1) × (d + 1)` edgewise `h`-vector transformation matrix over a semiring `R`:
for `0 ≤ i, j ≤ d`, its `(i, j)` entry is the coefficient of `X^(r * i - j)` in
`(∑ a ∈ Finset.range r, X^a)^d` when `j ≤ r * i`, and `0` otherwise. -/
noncomputable def edgewiseHMatrix (R : Type*) [Semiring R] (r d : ℕ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
  Matrix.of fun i j ↦
    if j.val ≤ r * i.val then
      (((∑ a ∈ Finset.range r, (Polynomial.X : Polynomial ℕ) ^ a) ^ d).coeff
        (r * i.val - j.val) : R)
    else 0

/-- Definitional expansion of `edgewiseHMatrix`. -/
theorem edgewiseHMatrix_def (R : Type*) [Semiring R] (r d : ℕ) :
    edgewiseHMatrix R r d = Matrix.of fun i j ↦
      if j.val ≤ r * i.val then
        (((∑ a ∈ Finset.range r, (Polynomial.X : Polynomial ℕ) ^ a) ^ d).coeff
          (r * i.val - j.val) : R)
      else 0 := rfl

/-- Entry formula for `edgewiseHMatrix`. -/
@[simp, grind =]
theorem edgewiseHMatrix_apply (R : Type*) [Semiring R] (r d : ℕ) (i j : Fin (d + 1)) :
    edgewiseHMatrix R r d i j =
      if j.val ≤ r * i.val then
        (((∑ a ∈ Finset.range r, (Polynomial.X : Polynomial ℕ) ^ a) ^ d).coeff
          (r * i.val - j.val) : R)
      else 0 := rfl

/-- Casting `edgewiseHMatrix ℕ r d` entrywise into any semiring `R` recovers
`edgewiseHMatrix R r d`. -/
theorem edgewiseHMatrix_natCast_eq (R : Type*) [Semiring R] (r d : ℕ) (i j : Fin (d + 1)) :
    (edgewiseHMatrix ℕ r d i j : R) = edgewiseHMatrix R r d i j := by
  simp only [edgewiseHMatrix_apply]; split_ifs <;> simp

/-- For `d = 0`, `edgewiseHMatrix R r 0` is the `1 × 1` identity matrix. -/
@[simp, grind =]
theorem edgewiseHMatrix_zero_dim (R : Type*) [Semiring R] (r : ℕ) :
    edgewiseHMatrix R r 0 = 1 := by
  ext i j; fin_cases i; fin_cases j; simp [edgewiseHMatrix_apply]

/-- For `r = 1`, `edgewiseHMatrix R 1 d` is the `(d + 1) × (d + 1)` identity matrix. -/
@[simp, grind =]
theorem edgewiseHMatrix_one (R : Type*) [Semiring R] (d : ℕ) :
    edgewiseHMatrix R 1 d = 1 := by
  ext i j
  simp only [edgewiseHMatrix_apply, Finset.range_one, Finset.sum_singleton, pow_zero, one_pow,
    Polynomial.coeff_one, one_mul, Matrix.one_apply, Fin.ext_iff]
  by_cases hij : i.val = j.val
  · simp [hij]
  · split_ifs with h1 <;> [exact False.elim (hij (by omega)); simp; simp]

/-- For `1 ≤ r`, row `0` of `edgewiseHMatrix R r d` has `1` in column `0` and `0` elsewhere. -/
theorem edgewiseHMatrix_zero_left (R : Type*) [Semiring R] {r : ℕ} (hr : 1 ≤ r) (d : ℕ)
    (j : Fin (d + 1)) :
    edgewiseHMatrix R r d 0 j = if j = 0 then 1 else 0 := by
  simp only [edgewiseHMatrix_apply, Fin.val_zero, mul_zero, Nat.le_zero, Fin.ext_iff]
  by_cases hj : j.val = 0
  · obtain ⟨r₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have heval : (∑ a ∈ Finset.range (r₁ + 1), (Polynomial.X : Polynomial ℕ) ^ a).eval 0 = 1 := by
      rw [← Polynomial.coe_evalRingHom, map_sum, Finset.sum_range_succ']
      simp
    simp [hj, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, heval]
  · simp [hj]

/-- All entries of `edgewiseHMatrix ℝ r d` are nonnegative. -/
theorem edgewiseHMatrix_nonneg (r d : ℕ) (i j : Fin (d + 1)) :
    0 ≤ edgewiseHMatrix ℝ r d i j := by
  rw [← edgewiseHMatrix_natCast_eq]; exact Nat.cast_nonneg _

private noncomputable def geomPoly (n : ℕ) : Polynomial ℕ :=
  ∑ t ∈ Finset.range n, (Polynomial.X : Polynomial ℕ) ^ t

private lemma coeff_mul_geomPoly (p : Polynomial ℕ) (r t : ℕ) :
    (p * geomPoly r).coeff t = ∑ b ∈ Finset.range r, if b ≤ t then p.coeff (t - b) else 0 := by
  rw [geomPoly, Finset.mul_sum, Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl fun b _ ↦ Polynomial.coeff_mul_X_pow' p b t

private lemma coeff_geomPoly_pow_deg_lt {r n s : ℕ} (hs : n * (r - 1) < s) :
    ((geomPoly r) ^ n).coeff s = 0 := by
  induction n generalizing s with
  | zero => rw [pow_zero, Polynomial.coeff_one, ite_eq_right]; omega
  | succ n ih =>
    rw [pow_succ, coeff_mul_geomPoly]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hbr := Finset.mem_range.mp hb; rw [Nat.add_one_mul] at hs
    split_ifs with hbt <;> [exact ih (by omega); rfl]

private lemma coeff_geomPoly_pow_symm {r : ℕ} (hr : 1 ≤ r) (n k : ℕ) (hk : k ≤ n * (r - 1)) :
    ((geomPoly r) ^ n).coeff (n * (r - 1) - k) = ((geomPoly r) ^ n).coeff k := by
  obtain ⟨r₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [Nat.succ_sub_one] at hk ⊢; induction n generalizing k with
  | zero => rw [show k = 0 by omega]; simp
  | succ n ih =>
    rw [pow_succ, coeff_mul_geomPoly, coeff_mul_geomPoly,
      ← Finset.sum_range_reflect (fun b ↦ if b ≤ (n + 1) * r₁ - k then
        ((geomPoly r₁.succ) ^ n).coeff ((n + 1) * r₁ - k - b) else 0) (r₁ + 1)]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hbr := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hmul : (n + 1) * r₁ = n * r₁ + r₁ := Nat.succ_mul n r₁
    rw [show r₁ + 1 - 1 - b = r₁ - b by omega]
    by_cases hbk : b ≤ k
    · rw [ite_eq_left hbk]; by_cases hkn : k - b ≤ n * r₁
      · rw [ite_eq_left (by omega : r₁ - b ≤ (n + 1) * r₁ - k),
          show (n + 1) * r₁ - k - (r₁ - b) = n * r₁ - (k - b) by omega, ih (k - b) hkn]
      · rw [ite_eq_right (by omega : ¬ r₁ - b ≤ (n + 1) * r₁ - k),
          coeff_geomPoly_pow_deg_lt (by rw [Nat.succ_sub_one]; omega)]
    · rw [ite_eq_right hbk, ite_eq_left (by omega : r₁ - b ≤ (n + 1) * r₁ - k),
        coeff_geomPoly_pow_deg_lt (by rw [Nat.succ_sub_one]; omega)]

private lemma edgewiseHMatrix_rev_nat {r : ℕ} (hr : 1 ≤ r) (d : ℕ) (i j : Fin (d + 1)) :
    edgewiseHMatrix ℕ r d i.rev j.rev = edgewiseHMatrix ℕ r d i j := by
  obtain ⟨r₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simp only [edgewiseHMatrix_apply, Fin.val_rev, Nat.succ_sub_succ]
  have hi := Nat.lt_succ_iff.mp i.isLt; have hj := Nat.lt_succ_iff.mp j.isLt
  have hmul_le := Nat.mul_le_mul_left r₁.succ hi
  have hmul_sub := Nat.mul_sub_left_distrib r₁.succ d i.val
  have hmul_add : r₁.succ * d = d * r₁ + d := by
    rw [Nat.succ_eq_add_one, Nat.add_one_mul, Nat.mul_comm r₁ d]
  change (if d - j.val ≤ r₁.succ * (d - i.val) then
      ((geomPoly r₁.succ) ^ d).coeff (r₁.succ * (d - i.val) - (d - j.val)) else 0) =
    if j.val ≤ r₁.succ * i.val then
      ((geomPoly r₁.succ) ^ d).coeff (r₁.succ * i.val - j.val) else 0
  by_cases hij : j.val ≤ r₁.succ * i.val
  · rw [ite_eq_left hij]; by_cases hdeg : r₁.succ * i.val - j.val ≤ d * r₁
    · rw [ite_eq_left (by omega : d - j.val ≤ r₁.succ * (d - i.val)),
        show r₁.succ * (d - i.val) - (d - j.val) = d * r₁ - (r₁.succ * i.val - j.val) by omega]
      simpa [Nat.succ_sub_one] using coeff_geomPoly_pow_symm hr d (r₁.succ * i.val - j.val)
        (by rw [Nat.succ_sub_one]; exact hdeg)
    · rw [coeff_geomPoly_pow_deg_lt (s := r₁.succ * i.val - j.val)
        (by rw [Nat.succ_sub_one]; omega)]
      split_ifs with hrev
      · exact coeff_geomPoly_pow_deg_lt (by rw [Nat.succ_sub_one]; omega)
      · rfl
  · rw [ite_eq_right hij, ite_eq_left (by omega : d - j.val ≤ r₁.succ * (d - i.val))]
    exact coeff_geomPoly_pow_deg_lt (by rw [Nat.succ_sub_one]; omega)

/-- Reversal symmetry of `edgewiseHMatrix` (`1 ≤ r`):
`h_{d - i, d - j} = h_{i, j}` for all `i, j : Fin (d + 1)`. -/
theorem edgewiseHMatrix_rev (R : Type*) [Semiring R] {r : ℕ} (hr : 1 ≤ r) (d : ℕ)
    (i j : Fin (d + 1)) :
    edgewiseHMatrix R r d i.rev j.rev = edgewiseHMatrix R r d i j := by
  rw [← edgewiseHMatrix_natCast_eq R r d i.rev j.rev,
    ← edgewiseHMatrix_natCast_eq R r d i j, edgewiseHMatrix_rev_nat hr]

end EdgewiseMatrix

/-! ### 2. Edgewise subdivision enumeration and `h`-vector transformation -/

section EdgewiseHVector

/-- If a simplicial precomplex `K` on a linearly ordered vertex type has finitely many faces, then
its `r`-th edgewise subdivision `K.edgewiseSubdivision r` also has finitely many faces. -/
theorem edgewiseSubdivision_faces_finite {ι : Type*} [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite) (r : ℕ) :
    (K.edgewiseSubdivision r).faces.Finite := by
  classical
  let V : Finset ι := hK.toFinset.biUnion id
  refine (K.finite_edgewiseVertex_entries_subset r V).toFinset.powerset.finite_toSet.subset
    fun ρ hρ ↦ ?_
  simp only [Finset.mem_coe, Finset.mem_powerset, Finset.subset_iff, Set.Finite.mem_toFinset,
    Set.mem_ofPred_eq]
  exact fun u hu l ↦ Finset.mem_biUnion.mpr ⟨_, hK.mem_toFinset.mpr
    (PreAbstractSimplicialComplex.biUnion_image_mem_of_mem_edgewiseSubdivision hρ),
    Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_image_of_mem _ (Finset.mem_univ l)⟩⟩

private noncomputable def chainOrderIso {ι : Type*} [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} {r : ℕ} {ρ : Finset (K.EdgewiseVertex r)}
    (hchain : IsChain (· ≤ ·) (ρ : Set (K.EdgewiseVertex r))) :
    Fin ρ.card ≃o ↥ρ := by
  classical
  let _lin : LinearOrder ↥ρ :=
    { toPartialOrder := inferInstance, le_total := fun a b ↦ hchain.total a.2 b.2
      toDecidableLE := Classical.decRel _, toDecidableEq := Classical.decEq _
      toDecidableLT := Classical.decRel _ }
  exact ((Finset.univ : Finset ↥ρ).orderIsoOfFin (Fintype.card_coe ρ)).trans
    ⟨⟨fun x ↦ x.1, fun x ↦ ⟨x, Finset.mem_univ x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩

/-- If `1 ≤ r` and every face of `K` has cardinality at most `d`, then every face of
`K.edgewiseSubdivision r` also has cardinality at most `d`. -/
theorem card_le_of_mem_edgewiseSubdivision {ι : Type*} [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} {r d : ℕ} (hr : 1 ≤ r)
    (hd : ∀ σ ∈ K, σ.card ≤ d) {ρ : Finset (K.EdgewiseVertex r)}
    (hρ : ρ ∈ K.edgewiseSubdivision r) : ρ.card ≤ d := by
  classical
  obtain ⟨hne, hσK, hchain, hinter⟩ :=
    PreAbstractSimplicialComplex.mem_edgewiseSubdivision_iff.mp hρ
  let σ : Finset ι := ρ.biUnion (fun w ↦ Finset.univ.image w.1)
  suffices h : ρ.card ≤ σ.card from h.trans (hd σ hσK)
  let s := ρ.card; have hs_pos : 0 < s := Finset.card_pos.mpr hne
  let e := chainOrderIso hchain; let z : Fin r × Fin s → ι := fun p ↦ (e p.2).1.1 p.1
  have hz_mem : ∀ p, z p ∈ σ := fun p ↦
    Finset.mem_biUnion.mpr ⟨(e p.2).1, (e p.2).2, Finset.mem_image_of_mem _ (Finset.mem_univ p.1)⟩
  have hz_mono : ∀ p q : Fin r × Fin s, (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)) → z p ≤ z q := by
    rintro ⟨j₁, a₁⟩ ⟨j₂, a₂⟩ (hj | ⟨rfl, ha⟩)
    · exact hinter (e a₁).1 (e a₁).2 (e a₂).1 (e a₂).2 j₁ j₂ hj
    · exact (e.monotone ha) j₁
  have hj_exists : ∀ a : Fin (s - 1),
      ∃ j : Fin r, z (j, ⟨a.val, by omega⟩) < z (j, ⟨a.val + 1, by omega⟩) := fun a ↦ by
    have hlt := e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self a.val) :
      (⟨a.val, by omega⟩ : Fin s) < ⟨a.val + 1, by omega⟩)
    have hnot : ¬ ∀ j : Fin r, z (j, ⟨a.val + 1, by omega⟩) ≤ z (j, ⟨a.val, by omega⟩) :=
      fun hall ↦ hlt.ne (Subtype.ext (Subtype.ext (funext fun j ↦ le_antisymm (hlt.le j) (hall j))))
    push Not at hnot; exact hnot
  choose jOf hjOf using hj_exists
  let jOf' : Fin s → Fin r := fun k ↦
    if hk : k.val = 0 then ⟨0, hr⟩ else jOf ⟨k.val - 1, by omega⟩
  have hj_lt : ∀ {a b : Fin s}, 0 < b.val →
      (jOf' a < jOf' b ∨ (jOf' a = jOf' b ∧ a < b)) → z (jOf' a, a) < z (jOf' b, b) := by
    intro a b hb hab; let b' : Fin (s - 1) := ⟨b.val - 1, by omega⟩
    have hjb : jOf' b = jOf b' := by simp [jOf', Nat.ne_of_gt hb, b']
    have hstep := hjOf b'
    rw [show (⟨b'.val + 1, by omega⟩ : Fin s) = b from Fin.ext (Nat.sub_add_cancel hb)] at hstep
    rw [hjb]; exact lt_of_le_of_lt (hz_mono _ _ (by
      rw [← hjb]; exact hab.elim Or.inl fun ⟨heq, hab⟩ ↦
        Or.inr ⟨heq, Fin.mk_le_mk.mpr (by have : a.val < b.val := hab; dsimp [b']; omega)⟩))
      hstep
  have hneq_lt : ∀ {a b : Fin s}, a < b →
      z (jOf' a, a) < z (jOf' b, b) ∨ z (jOf' b, b) < z (jOf' a, a) := fun {a b} hlt ↦ by
    rcases lt_trichotomy (jOf' a) (jOf' b) with hj | hj | hj
    · exact Or.inl (hj_lt (by omega) (Or.inl hj))
    · exact Or.inl (hj_lt (by omega) (Or.inr ⟨hj, hlt⟩))
    · exact Or.inr (hj_lt (Nat.pos_of_ne_zero fun ha0 ↦ by
        have h0 : (jOf' a).val = 0 := by simp [jOf', ha0]
        have : (jOf' b).val < (jOf' a).val := hj; omega) (Or.inl hj))
  simpa [s, Fintype.card_coe] using Fintype.card_le_of_injective
    (fun k : Fin s ↦ (⟨z (jOf' k, k), hz_mem (jOf' k, k)⟩ : ↥σ)) fun a b hab ↦ by
      have hval := congrArg Subtype.val hab
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact False.elim ((hneq_lt hlt).elim (fun h ↦ h.ne hval) (fun h ↦ h.ne hval.symm))
      · rfl
      · exact False.elim ((hneq_lt hgt).elim (fun h ↦ h.ne hval.symm) (fun h ↦ h.ne hval))

private def lexFinEquiv (r m : ℕ) : Fin r × Fin m ≃ Fin (r * m) where
  toFun p := ⟨p.1.val * m + p.2.val, by nlinarith [p.1.isLt, p.2.isLt]⟩
  invFun k :=
    have hm : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by subst hm0; exact Fin.elim0 k
    (⟨k.val / m, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt (Nat.mul_comm r m))⟩,
      ⟨k.val % m, Nat.mod_lt _ hm⟩)
  left_inv p := by
    ext <;> dsimp only
    · rw [Nat.mul_comm p.1.val m, Nat.mul_add_div p.2.pos, Nat.div_eq_of_lt p.2.isLt, add_zero]
    · rw [Nat.mul_comm p.1.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv k := Fin.ext (Nat.div_add_mod' k.val m)

private lemma lexFinEquiv_le_iff {r m : ℕ} (p q : Fin r × Fin m) :
    lexFinEquiv r m p ≤ lexFinEquiv r m q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2) := by
  change p.1.val * m + p.2.val ≤ q.1.val * m + q.2.val ↔
    p.1.val < q.1.val ∨ (p.1 = q.1 ∧ p.2.val ≤ q.2.val)
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases lt_trichotomy p.1.val q.1.val with hlt | heq | hgt
    · exact Or.inl hlt
    · exact Or.inr ⟨Fin.ext heq, by rw [heq] at h; omega⟩
    · have h1 := Nat.mul_le_mul_right m hgt; nlinarith [q.2.isLt]
  · rintro (hlt | ⟨hpq, hle⟩)
    · have h1 := Nat.mul_le_mul_right m hlt; nlinarith [p.2.isLt]
    · rw [congrArg Fin.val hpq]; omega

private def jumpFinset {α : Type*} [Preorder α] [DecidableRel ((· < ·) : α → α → Prop)]
    {m : ℕ} (f : Fin m → α) : Finset (Fin (m - 1)) :=
  Finset.univ.filter fun a : Fin (m - 1) ↦ f ⟨a.val, by omega⟩ < f ⟨a.val + 1, by omega⟩

private lemma mem_jumpFinset_iff {α : Type*} [Preorder α]
    [DecidableRel ((· < ·) : α → α → Prop)] {m : ℕ} (f : Fin m → α) (a : Fin (m - 1)) :
    a ∈ jumpFinset f ↔ f ⟨a.val, by omega⟩ < f ⟨a.val + 1, by omega⟩ := by
  simp [jumpFinset]

private lemma card_image_eq_card_jumpFinset_add_one {α : Type*} [PartialOrder α]
    [DecidableEq α] [DecidableRel ((· < ·) : α → α → Prop)] :
    ∀ {m : ℕ}, 1 ≤ m → ∀ {f : Fin m → α}, Monotone f →
      (Finset.univ.image f).card = (jumpFinset f).card + 1
  | 0, hm, _, _ => absurd hm (by omega)
  | 1, _, f, _ => by
    have he : jumpFinset f = ∅ := Finset.eq_empty_of_forall_notMem fun a ↦ Fin.elim0 a
    have hi : Finset.univ.image f = {f 0} := Finset.ext fun x ↦ by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨a, ha⟩ ↦ Subsingleton.elim a 0 ▸ ha.symm, fun hx ↦ ⟨0, hx.symm⟩⟩
    rw [he, hi, Finset.card_singleton, Finset.card_empty]
  | m + 2, _, f, hf => by
    let f' : Fin (m + 1) → α := f ∘ Fin.castSucc
    have ih := card_image_eq_card_jumpFinset_add_one (Nat.succ_pos m)
      (show Monotone f' from fun _ _ hab ↦ hf (Fin.castSucc_le_castSucc_iff.mpr hab))
    let lastIdx : Fin (m + 1) := Fin.last m
    have hsub : (jumpFinset f).erase lastIdx =
        (jumpFinset f').map ⟨Fin.castSucc, Fin.castSucc_injective m⟩ := by
      ext a; simp only [Finset.mem_erase, Finset.mem_map, Function.Embedding.coeFn_mk]
      refine ⟨fun ⟨hane, hlt⟩ ↦ ?_, fun ⟨b, hlt, hba⟩ ↦ ?_⟩
      · rw [mem_jumpFinset_iff] at hlt
        have ha : a.val < m := by
          have := a.isLt; have : a.val ≠ m := fun h ↦ hane (Fin.ext h); omega
        exact ⟨⟨a.val, ha⟩, (mem_jumpFinset_iff f' ⟨a.val, ha⟩).mpr hlt, Fin.ext rfl⟩
      · rw [mem_jumpFinset_iff] at hlt ⊢
        exact ⟨hba ▸ Fin.ne_of_lt b.isLt, by simpa [f', ← hba] using hlt⟩
    by_cases heq : f ⟨m, by omega⟩ = f ⟨m + 1, by omega⟩
    · have himg : Finset.univ.image f = Finset.univ.image f' := Finset.ext fun x ↦ by
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ⟨i.castSucc, hi⟩⟩
        by_cases hil : i.val = m + 1
        · exact ⟨⟨m, by omega⟩, by rwa [show i = ⟨m + 1, by omega⟩ from Fin.ext hil, ← heq] at hi⟩
        · exact ⟨⟨i.val, by omega⟩, hi⟩
      have hnot : lastIdx ∉ jumpFinset f := by rw [mem_jumpFinset_iff]; simp [lastIdx, heq]
      rw [himg, ih, ← Finset.erase_eq_of_notMem hnot, hsub, Finset.card_map]
    · have hlt : f ⟨m, by omega⟩ < f ⟨m + 1, by omega⟩ :=
        lt_of_le_of_ne (hf (Fin.mk_le_mk.mpr (Nat.le_succ m))) heq
      have hnot_img : f ⟨m + 1, by omega⟩ ∉ Finset.univ.image f' := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and]; rintro ⟨i, hi⟩
        exact (lt_of_le_of_lt (hi ▸ hf (Nat.lt_succ_iff.mp i.isLt)) hlt).ne rfl
      have himg : Finset.univ.image f = insert (f ⟨m + 1, by omega⟩) (Finset.univ.image f') := by
        ext x; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ ↦ if hil : i.val = m + 1
            then Or.inl (by rw [← hi, show i = ⟨m + 1, by omega⟩ from Fin.ext hil])
            else Or.inr ⟨⟨i.val, by omega⟩, hi⟩,
          fun h ↦ h.elim (fun h ↦ ⟨⟨m + 1, by omega⟩, h.symm⟩) fun ⟨i, hi⟩ ↦ ⟨i.castSucc, hi⟩⟩
      rw [himg, Finset.card_insert_of_notMem hnot_img, ih,
        ← Finset.card_erase_add_one ((mem_jumpFinset_iff f lastIdx).mpr hlt), hsub, Finset.card_map]

private def stepIndex (m : ℕ) (S : Finset (Fin (m - 1))) (a : Fin m) : ℕ :=
  (S.filter fun j ↦ j.val < a.val).card

private lemma stepIndex_zero {m : ℕ} (hm : 1 ≤ m) (S : Finset (Fin (m - 1))) :
    stepIndex m S ⟨0, hm⟩ = 0 := by simp [stepIndex]

private lemma stepIndex_le_card {m : ℕ} (S : Finset (Fin (m - 1))) (a : Fin m) :
    stepIndex m S a ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)

private lemma stepIndex_last {m : ℕ} (hm : 1 ≤ m) (S : Finset (Fin (m - 1))) :
    stepIndex m S ⟨m - 1, by omega⟩ = S.card := by
  rw [stepIndex, Finset.filter_eq_self.mpr fun j _ ↦ j.isLt]

private lemma stepIndex_succ {m : ℕ} (S : Finset (Fin (m - 1))) (a : Fin (m - 1)) :
    stepIndex m S ⟨a.val + 1, by omega⟩ =
      stepIndex m S ⟨a.val, by omega⟩ + if a ∈ S then 1 else 0 := by
  by_cases ha : a ∈ S
  · have hflt : (S.filter fun j ↦ j.val < a.val + 1) =
        insert a (S.filter fun j ↦ j.val < a.val) := Finset.ext fun j ↦ by
      simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
      refine ⟨fun ⟨hjS, hlt⟩ ↦ if hja : j.val = a.val then Or.inl hja else Or.inr ⟨hjS, by omega⟩,
        fun h ↦ h.elim (fun hja ↦ by
          have hjeq : j = a := Fin.ext hja; subst hjeq; exact ⟨ha, by omega⟩)
          fun ⟨hjS, hlt⟩ ↦ ⟨hjS, by omega⟩⟩
    rw [stepIndex, hflt, Finset.card_insert_of_notMem (by simp), ite_eq_left ha, stepIndex]
  · have hflt : (S.filter fun j ↦ j.val < a.val + 1) = S.filter fun j ↦ j.val < a.val :=
      Finset.ext fun j ↦ by
        simp only [Finset.mem_filter]
        refine ⟨fun ⟨hjS, hlt⟩ ↦ ⟨hjS, ?_⟩, fun ⟨hjS, hlt⟩ ↦ ⟨hjS, by omega⟩⟩
        by_contra hge; exact ha (Fin.ext (by omega : j.val = a.val) ▸ hjS)
    rw [stepIndex, hflt, ite_eq_right ha, add_zero, stepIndex]

private lemma stepIndex_mono {m : ℕ} (S : Finset (Fin (m - 1))) : Monotone (stepIndex m S) :=
  fun _ _ hab ↦
    Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h ↦ lt_of_lt_of_le h hab)

private lemma stepIndex_surj_aux {m : ℕ} (S : Finset (Fin (m - 1))) :
    ∀ (t : ℕ) (ht : t < m) {k : ℕ}, k ≤ stepIndex m S ⟨t, ht⟩ → ∃ a : Fin m, stepIndex m S a = k
  | 0, hm, k, hk => ⟨⟨0, hm⟩, by rw [stepIndex_zero hm] at hk ⊢; omega⟩
  | t + 1, ht, k, hk => by
    have hsucc := stepIndex_succ S ⟨t, by omega⟩; dsimp only at hsucc
    have hle : stepIndex m S ⟨t + 1, ht⟩ ≤ stepIndex m S ⟨t, by omega⟩ + 1 := by
      rw [hsucc]; split_ifs <;> omega
    exact if hk' : k ≤ stepIndex m S ⟨t, by omega⟩ then stepIndex_surj_aux S t (by omega) hk'
      else ⟨⟨t + 1, ht⟩, by omega⟩

private lemma stepIndex_surj {m : ℕ} (hm : 1 ≤ m) (S : Finset (Fin (m - 1)))
    {k : ℕ} (hk : k ≤ S.card) : ∃ a : Fin m, stepIndex m S a = k :=
  stepIndex_surj_aux S (m - 1) (by omega) (by simpa [stepIndex_last hm S] using hk)

private lemma monotone_surjective_eq_stepIndex {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s)
    {g : Fin m → Fin s} (hg_mono : Monotone g) (hg_surj : Function.Surjective g) :
    ∀ a : Fin m, (g a).val = stepIndex m (jumpFinset g) a := by
  have hg0 : (g ⟨0, hm⟩).val = 0 := by
    obtain ⟨b, hb⟩ := hg_surj ⟨0, hs⟩
    have hle : g ⟨0, hm⟩ ≤ g b := hg_mono (Nat.zero_le b.val)
    rw [hb] at hle; exact Nat.eq_zero_of_le_zero hle
  have hstep : ∀ i : Fin (m - 1), (g ⟨i.val + 1, by omega⟩).val =
      (g ⟨i.val, by omega⟩).val + if i ∈ jumpFinset g then 1 else 0 := fun i ↦ by
    by_cases hi : i ∈ jumpFinset g
    · have hlt : g ⟨i.val, by omega⟩ < g ⟨i.val + 1, by omega⟩ := (mem_jumpFinset_iff g i).mp hi
      rw [ite_eq_left hi]; by_contra hne
      have hle : (g ⟨i.val, by omega⟩).val + 1 ≤ (g ⟨i.val + 1, by omega⟩).val := hlt
      obtain ⟨b, hb⟩ := hg_surj (⟨(g ⟨i.val, by omega⟩).val + 1, by omega⟩ : Fin s)
      rcases le_or_gt b.val i.val with hbi | hib
      · have hle' : g b ≤ g ⟨i.val, by omega⟩ := hg_mono hbi; rw [hb] at hle'
        change (g ⟨i.val, by omega⟩).val + 1 ≤ (g ⟨i.val, by omega⟩).val at hle'; omega
      · have hge' : g ⟨i.val + 1, by omega⟩ ≤ g b := hg_mono hib; rw [hb] at hge'
        change (g ⟨i.val + 1, by omega⟩).val ≤ (g ⟨i.val, by omega⟩).val + 1 at hge'; omega
    · rw [ite_eq_right hi, add_zero]
      exact congrArg Fin.val (le_antisymm (hg_mono (Fin.mk_le_mk.mpr (Nat.le_succ i.val)))
        (le_of_not_gt fun h ↦ hi ((mem_jumpFinset_iff g i).mpr h))).symm
  have hnat : ∀ (t : ℕ) (ht : t < m), (g ⟨t, ht⟩).val = stepIndex m (jumpFinset g) ⟨t, ht⟩ := by
    intro t; induction t with
    | zero => intro ht; rw [hg0, stepIndex_zero ht]
    | succ t ih =>
      intro ht; have hst := hstep ⟨t, by omega⟩
      have hsi := stepIndex_succ (jumpFinset g) ⟨t, by omega⟩
      dsimp only at hst hsi; rw [hst, hsi, ih (by omega)]
  exact fun a ↦ hnat a.val a.isLt

private lemma card_filter_monotone_surjective {N u : ℕ} (hN : 1 ≤ N) (hu : 1 ≤ u) :
    (Finset.univ.filter fun z : Fin N → Fin u ↦ Monotone z ∧ Function.Surjective z).card =
      (N - 1).choose (u - 1) := by
  classical
  rw [← Fintype.card_fin (N - 1), ← Finset.card_univ, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun z _ ↦ jumpFinset z) (fun z hz ↦ ?_) (fun z₁ hz₁ z₂ hz₂ h ↦ ?_)
    (fun S hS ↦ ?_)
  · rw [Finset.mem_filter] at hz; rw [Finset.mem_powersetCard]
    have himg : Finset.univ.image z = Finset.univ := Finset.eq_univ_iff_forall.mpr fun y ↦ by
      obtain ⟨x, rfl⟩ := hz.2.2 y; exact Finset.mem_image_of_mem z (Finset.mem_univ x)
    have hcard := card_image_eq_card_jumpFinset_add_one hN hz.2.1
    rw [himg, Finset.card_univ, Fintype.card_fin] at hcard; exact ⟨Finset.subset_univ _, by omega⟩
  · rw [Finset.mem_filter] at hz₁ hz₂
    ext a; rw [monotone_surjective_eq_stepIndex hN hu hz₁.2.1 hz₁.2.2 a,
      monotone_surjective_eq_stepIndex hN hu hz₂.2.1 hz₂.2.2 a, h]
  · rw [Finset.mem_powersetCard] at hS
    refine ⟨fun i ↦ ⟨stepIndex N S i, by have := stepIndex_le_card S i; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ hab ↦ stepIndex_mono S hab, fun y ↦ ?_⟩, ?_⟩
    · obtain ⟨a, ha⟩ := stepIndex_surj hN S (show y.val ≤ S.card by omega); exact ⟨a, Fin.ext ha⟩
    · ext a; rw [mem_jumpFinset_iff]
      change stepIndex N S ⟨a.val, by omega⟩ < stepIndex N S ⟨a.val + 1, by omega⟩ ↔ a ∈ S
      rw [stepIndex_succ]; split_ifs with ha <;> simp [ha]

private noncomputable def esdAt {ι : Type*} [LinearOrder ι] {K : PreAbstractSimplicialComplex ι}
    {r m : ℕ} (ρ : Finset (K.EdgewiseVertex r))
    (hchain : IsChain (· ≤ ·) (ρ : Set (K.EdgewiseVertex r))) (hne : ρ.Nonempty)
    (S : Finset (Fin (m - 1))) (hS : S.card = ρ.card - 1) (a : Fin m) : ↥ρ :=
  have hρ_pos : 0 < ρ.card := Finset.card_pos.mpr hne
  chainOrderIso hchain ⟨stepIndex m S a, by have := stepIndex_le_card S a; omega⟩

private lemma esdAt_surj {ι : Type*} [LinearOrder ι] {K : PreAbstractSimplicialComplex ι}
    {r m : ℕ} (hm : 1 ≤ m) (ρ : Finset (K.EdgewiseVertex r))
    (hchain : IsChain (· ≤ ·) (ρ : Set (K.EdgewiseVertex r))) (hne : ρ.Nonempty)
    (S : Finset (Fin (m - 1))) (hS : S.card = ρ.card - 1) (v : ↥ρ) :
    ∃ a : Fin m, esdAt ρ hchain hne S hS a = v := by
  have hρ_pos : 0 < ρ.card := Finset.card_pos.mpr hne
  let k := (chainOrderIso hchain).symm v
  obtain ⟨a, ha⟩ := stepIndex_surj hm S (show k.val ≤ S.card by omega)
  exact ⟨a, by dsimp only [esdAt]; rw [show (⟨stepIndex m S a, _⟩ : Fin ρ.card) = k from Fin.ext ha,
    (chainOrderIso hchain).apply_symm_apply]⟩

private lemma esdFaces_props {ι : Type*} [LinearOrder ι] {K : PreAbstractSimplicialComplex ι}
    (hK : K.faces.Finite) {r m : ℕ} {σ : Finset ι}
    {p : Σ _ρ : Finset (K.EdgewiseVertex r), Finset (Fin (m - 1))}
    (hp : p ∈ ((edgewiseSubdivision_faces_finite hK r).toFinset.filter
        (fun ρ ↦ ρ.biUnion (fun w ↦ Finset.univ.image w.1) = σ)).sigma
      fun _ρ ↦ (Finset.univ : Finset (Fin (m - 1))).powersetCard (_ρ.card - 1)) :
    p.1 ∈ K.edgewiseSubdivision r ∧ p.1.biUnion (fun w ↦ Finset.univ.image w.1) = σ ∧
      p.2.card = p.1.card - 1 := by
  have h1 := Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1
  exact ⟨(edgewiseSubdivision_faces_finite hK r).mem_toFinset.mp h1.1, h1.2,
    (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp).2).2⟩

private lemma sum_esdFaces_choose_eq {ι : Type*} [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite) {r m : ℕ}
    (hr : 1 ≤ r) (hm : 1 ≤ m) {σ : Finset ι} (hσK : σ ∈ K) :
    ∑ ρ ∈ (edgewiseSubdivision_faces_finite hK r).toFinset.filter
        (fun ρ ↦ ρ.biUnion (fun w ↦ Finset.univ.image w.1) = σ),
        (m - 1).choose (ρ.card - 1) =
      (r * m - 1).choose (σ.card - 1) := by
  classical
  let u := σ.card; have hu : 1 ≤ u := Finset.card_pos.mpr (K.isRelLowerSet_faces.prop_of_mem hσK)
  let eσ : Fin u ≃o ↥σ := σ.orderIsoOfFin rfl
  let esdFaces := (edgewiseSubdivision_faces_finite hK r).toFinset.filter
    fun ρ ↦ ρ.biUnion (fun w ↦ Finset.univ.image w.1) = σ
  rw [show ∑ ρ ∈ esdFaces, (m - 1).choose (ρ.card - 1) =
      (esdFaces.sigma fun ρ ↦
        (Finset.univ : Finset (Fin (m - 1))).powersetCard (ρ.card - 1)).card by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl fun ρ _ ↦ by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin],
    ← card_filter_monotone_surjective (Nat.mul_pos hr hm) hu]
  let fwd (p : Σ ρ : Finset (K.EdgewiseVertex r), Finset (Fin (m - 1)))
      (hp : p ∈ esdFaces.sigma fun ρ ↦
        (Finset.univ : Finset (Fin (m - 1))).powersetCard (ρ.card - 1)) : Fin (r * m) → Fin u :=
    fun k ↦
      have ⟨hmem, hbi, hS⟩ := esdFaces_props hK hp
      have hc := PreAbstractSimplicialComplex.mem_edgewiseSubdivision_iff.mp hmem
      let ja := (lexFinEquiv r m).symm k
      let v := esdAt p.1 hc.2.2.1 hc.1 p.2 hS ja.2
      eσ.symm ⟨v.1.1 ja.1, hbi ▸ Finset.mem_biUnion.mpr
        ⟨v.1, v.2, Finset.mem_image_of_mem _ (Finset.mem_univ ja.1)⟩⟩
  refine Finset.card_bij fwd (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun z hz ↦ ?_)
  · have ⟨hmem, hbi, hS⟩ := esdFaces_props hK hp
    have hc := PreAbstractSimplicialComplex.mem_edgewiseSubdivision_iff.mp hmem
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun k₁ k₂ hk ↦ eσ.symm.monotone ?_, fun y ↦ ?_⟩
    · let ja₁ := (lexFinEquiv r m).symm k₁; let ja₂ := (lexFinEquiv r m).symm k₂
      rcases (lexFinEquiv_le_iff ja₁ ja₂).mp (by
          rw [(lexFinEquiv r m).apply_symm_apply, (lexFinEquiv r m).apply_symm_apply]; exact hk)
        with hj | ⟨hj, ha⟩
      · exact hc.2.2.2 _ (esdAt _ _ _ _ _ _).2 _ (esdAt _ _ _ _ _ _).2 ja₁.1 ja₂.1 hj
      · rw [hj]; have hp_pos : 0 < p.1.card := Finset.card_pos.mpr hc.1
        exact (chainOrderIso hc.2.2.1).monotone (stepIndex_mono p.2 ha) ja₂.1
    · have hyσ : (eσ y).1 ∈ p.1.biUnion (fun w ↦ Finset.univ.image w.1) := hbi ▸ (eσ y).2
      obtain ⟨w, hwρ, hjw⟩ := Finset.mem_biUnion.mp hyσ
      obtain ⟨j, -, hjw'⟩ := Finset.mem_image.mp hjw
      obtain ⟨a, ha⟩ := esdAt_surj hm p.1 hc.2.2.1 hc.1 p.2 hS ⟨w, hwρ⟩
      refine ⟨lexFinEquiv r m (j, a), eσ.injective (Subtype.ext ?_)⟩
      simp only [fwd, (lexFinEquiv r m).symm_apply_apply, eσ.apply_symm_apply]
      exact (congrArg (fun x : ↥p.1 ↦ x.1.1 j) ha).trans hjw'
  · have ⟨hmem₁, _, hS₁⟩ := esdFaces_props hK hp₁; have ⟨hmem₂, _, hS₂⟩ := esdFaces_props hK hp₂
    have hc₁ := PreAbstractSimplicialComplex.mem_edgewiseSubdivision_iff.mp hmem₁
    have hc₂ := PreAbstractSimplicialComplex.mem_edgewiseSubdivision_iff.mp hmem₂
    have hw_eq : ∀ a : Fin m, (esdAt p₁.1 hc₁.2.2.1 hc₁.1 p₁.2 hS₁ a).1 =
        (esdAt p₂.1 hc₂.2.2.1 hc₂.1 p₂.2 hS₂ a).1 := fun a ↦ by
      ext j; simpa [fwd, (lexFinEquiv r m).symm_apply_apply] using
        congrArg (fun y ↦ (eσ y).1) (congrFun h (lexFinEquiv r m (j, a)))
    have himg : ∀ (p : Finset (K.EdgewiseVertex r))
        (hch : IsChain (· ≤ ·) (p : Set (K.EdgewiseVertex r)))
        (hne : p.Nonempty) (S : Finset (Fin (m - 1))) (hS : S.card = p.card - 1),
        p = Finset.univ.image (fun a : Fin m ↦ (esdAt p hch hne S hS a).1) :=
      fun p hch hne S hS ↦ Finset.ext fun v ↦ by
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun hv ↦ let ⟨a, ha⟩ := esdAt_surj hm p hch hne S hS ⟨v, hv⟩
          ⟨a, congrArg Subtype.val ha⟩, fun ⟨a, ha⟩ ↦ ha ▸ (esdAt p hch hne S hS a).2⟩
    have hρ_eq : p₁.1 = p₂.1 := by
      rw [himg p₁.1 hc₁.2.2.1 hc₁.1 p₁.2 hS₁, himg p₂.1 hc₂.2.2.1 hc₂.1 p₂.2 hS₂]
      exact Finset.image_congr fun a _ ↦ hw_eq a
    have hS_eq : p₁.2 = p₂.2 := Finset.ext fun a ↦ by
      have hlt_iff : ∀ (p : Finset (K.EdgewiseVertex r))
          (hch : IsChain (· ≤ ·) (p : Set (K.EdgewiseVertex r)))
          (hne : p.Nonempty) (S : Finset (Fin (m - 1))) (hS : S.card = p.card - 1),
          a ∈ S ↔ (esdAt p hch hne S hS ⟨a.val, by omega⟩).1 <
            (esdAt p hch hne S hS ⟨a.val + 1, by omega⟩).1 := fun p hch hne S hS ↦ by
        have hp_pos : 0 < p.card := Finset.card_pos.mpr hne
        change a ∈ S ↔ esdAt p hch hne S hS ⟨a.val, by omega⟩ <
          esdAt p hch hne S hS ⟨a.val + 1, by omega⟩
        dsimp only [esdAt]; rw [(chainOrderIso hch).lt_iff_lt, Fin.mk_lt_mk, stepIndex_succ]
        split_ifs with ha <;> simp [ha]
      rw [hlt_iff p₁.1 hc₁.2.2.1 hc₁.1 p₁.2 hS₁,
        hlt_iff p₂.1 hc₂.2.2.1 hc₂.1 p₂.2 hS₂, hw_eq, hw_eq]
    cases p₁; cases p₂; simp only at hρ_eq hS_eq; subst hρ_eq; subst hS_eq; rfl
  · rw [Finset.mem_filter] at hz; rcases hz with ⟨_, hz_mono, hz_surj⟩
    let w : Fin m → K.EdgewiseVertex r := fun a ↦
      ⟨fun j ↦ (eσ (z (lexFinEquiv r m (j, a)))).1,
       fun j₁ j₂ hj ↦ (eq_or_lt_of_le hj).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
         eσ.monotone (hz_mono ((lexFinEquiv_le_iff (j₁, a) (j₂, a)).mpr (Or.inl hlt))),
       (K.isRelLowerSet_faces hσK).2 (Finset.image_subset_iff.mpr fun j _ ↦ (eσ _).2)
         ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hr⟩)⟩⟩
    have hw_mono : Monotone w := fun _ _ ha j ↦
      eσ.monotone (hz_mono ((lexFinEquiv_le_iff (j, _) (j, _)).mpr (Or.inr ⟨rfl, ha⟩)))
    let ρ := Finset.univ.image w; let S := jumpFinset w
    have hρ_bi : ρ.biUnion (fun v ↦ Finset.univ.image v.1) = σ := Finset.ext fun x ↦ by
      simp only [ρ, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨_, ⟨a, rfl⟩, j, hx⟩ ↦ hx ▸ (eσ _).2, fun hx ↦ ?_⟩
      obtain ⟨k, hk⟩ := hz_surj (eσ.symm ⟨x, hx⟩)
      obtain ⟨⟨j, a⟩, rfl⟩ := (lexFinEquiv r m).surjective k
      exact ⟨w a, ⟨a, rfl⟩, j, by simpa [w] using congrArg (fun y ↦ (eσ y).1) hk⟩
    have hρ_mem : ρ ∈ K.edgewiseSubdivision r := by
      rw [PreAbstractSimplicialComplex.mem_edgewiseSubdivision_iff]
      refine ⟨⟨w ⟨0, hm⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, hρ_bi ▸ hσK,
        fun v₁ hv₁ v₂ hv₂ _ ↦ ?_, fun v₁ hv₁ v₂ hv₂ j₁ j₂ hj ↦ ?_⟩
      · simp only [ρ, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hv₁ hv₂
        obtain ⟨a₁, rfl⟩ := hv₁; obtain ⟨a₂, rfl⟩ := hv₂
        exact (le_total a₁ a₂).imp (fun h ↦ hw_mono h) (fun h ↦ hw_mono h)
      · simp only [ρ, Finset.mem_image, Finset.mem_univ, true_and] at hv₁ hv₂
        obtain ⟨a₁, rfl⟩ := hv₁; obtain ⟨a₂, rfl⟩ := hv₂
        exact eσ.monotone (hz_mono ((lexFinEquiv_le_iff (j₁, a₁) (j₂, a₂)).mpr (Or.inl hj)))
    have hS_card : S.card = ρ.card - 1 := by
      have hcard := card_image_eq_card_jumpFinset_add_one hm hw_mono
      change ρ.card = S.card + 1 at hcard; omega
    refine ⟨⟨ρ, S⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
      ⟨(edgewiseSubdivision_faces_finite hK r).mem_toFinset.mpr hρ_mem, hρ_bi⟩,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS_card⟩⟩, ?_⟩
    have hc := PreAbstractSimplicialComplex.mem_edgewiseSubdivision_iff.mp hρ_mem
    let g : Fin m → Fin ρ.card := fun a ↦
      (chainOrderIso hc.2.2.1).symm ⟨w a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
    have hg_surj : Function.Surjective g := fun k ↦ by
      have hk := (chainOrderIso hc.2.2.1 k).2
      simp only [ρ, Finset.mem_image, Finset.mem_univ, true_and] at hk; obtain ⟨a, ha⟩ := hk
      exact ⟨a, (chainOrderIso hc.2.2.1).injective (Subtype.ext (by simp [g, ha]))⟩
    have hjump_g : jumpFinset g = S := Finset.ext fun a ↦ by
      rw [mem_jumpFinset_iff, mem_jumpFinset_iff]; exact (chainOrderIso hc.2.2.1).symm.lt_iff_lt
    funext k; obtain ⟨⟨j, a⟩, rfl⟩ := (lexFinEquiv r m).surjective k
    have hga : (g a).val = stepIndex m S a := by
      rw [← hjump_g]
      exact monotone_surjective_eq_stepIndex hm (Finset.card_pos.mpr hc.1) (fun _ _ ha ↦
        (chainOrderIso hc.2.2.1).symm.monotone (hw_mono ha)) hg_surj a
    have hes : esdAt ρ hc.2.2.1 hc.1 S hS_card a =
        ⟨w a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩ := by
      dsimp only [esdAt]
      rw [show (⟨stepIndex m S a, _⟩ : Fin ρ.card) = g a from Fin.ext hga.symm,
        (chainOrderIso hc.2.2.1).apply_symm_apply]
    apply eσ.injective; ext
    simp only [fwd, (lexFinEquiv r m).symm_apply_apply, eσ.apply_symm_apply, hes]; rfl

private lemma sum_Icc_choose_augFaceCount_eq {α : Type*} (L : PreAbstractSimplicialComplex α)
    (hL : L.faces.Finite) (N d : ℕ) (hb : ∀ τ ∈ L, τ.card ≤ d) :
    ∑ s ∈ Finset.Icc 1 d, (N - 1).choose (s - 1) * L.augFaceCount s =
      ∑ τ ∈ hL.toFinset, (N - 1).choose (τ.card - 1) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := hL.toFinset) (t := Finset.Icc 1 d) (g := Finset.card)]
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    obtain ⟨s₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    rw [PreAbstractSimplicialComplex.augFaceCount_succ,
      PreAbstractSimplicialComplex.faceCount_eq_card_filter hL s₀, Nat.succ_sub_one,
      Finset.sum_congr rfl fun τ hτ ↦ by rw [(Finset.mem_filter.mp hτ).2, Nat.succ_sub_one],
      Finset.sum_const, smul_eq_mul, mul_comm]
  · intro τ hτ; have hτm := hL.mem_toFinset.mp hτ
    exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (L.isRelLowerSet_faces.prop_of_mem hτm),
      hb τ hτm⟩

/-- Stars-and-bars / interleaving face-number relation for the `r`-th edgewise subdivision:
for `1 ≤ r`, `1 ≤ m`, and `K` finite with `∀ σ ∈ K, σ.card ≤ d`,
`∑ s ∈ Finset.Icc 1 d, (m - 1).choose (s - 1) * (K.edgewiseSubdivision r).augFaceCount s`
`= ∑ u ∈ Finset.Icc 1 d, (r * m - 1).choose (u - 1) * K.augFaceCount u`. -/
theorem sum_choose_mul_edgewiseSubdivision_augFaceCount {ι : Type*} [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} {r m d : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    (hK : K.faces.Finite) (hd : ∀ σ ∈ K, σ.card ≤ d) :
    ∑ s ∈ Finset.Icc 1 d,
        (m - 1).choose (s - 1) *
          (K.edgewiseSubdivision r).toPreAbstractSimplicialComplex.augFaceCount s =
      ∑ u ∈ Finset.Icc 1 d, (r * m - 1).choose (u - 1) * K.augFaceCount u := by
  classical
  have hEsd := edgewiseSubdivision_faces_finite hK r
  rw [sum_Icc_choose_augFaceCount_eq _ hEsd m d
        fun _ hρ ↦ card_le_of_mem_edgewiseSubdivision hr hd hρ,
      sum_Icc_choose_augFaceCount_eq _ hK (r * m) d hd,
      ← Finset.sum_fiberwise_of_maps_to (s := hEsd.toFinset) (t := hK.toFinset)
        (g := fun ρ ↦ ρ.biUnion (fun w ↦ Finset.univ.image w.1))]
  · exact Finset.sum_congr rfl fun σ hσ ↦ sum_esdFaces_choose_eq hK hr hm (hK.mem_toFinset.mp hσ)
  · exact fun ρ hρ ↦ hK.mem_toFinset.mpr
      (PreAbstractSimplicialComplex.biUnion_image_mem_of_mem_edgewiseSubdivision
        (hEsd.mem_toFinset.mp hρ))

private lemma sum_Icc_choose_mul_choose_eq {d N j : ℕ} (hd : 1 ≤ d) (hj : j ≤ d) :
    (∑ u ∈ Finset.Icc 1 d,
        if j ≤ u then (N - 1).choose (u - 1) * (d - j).choose (u - j) else 0) =
      (N - 1 + (d - j)).choose (d - 1) := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ (N - 1).choose a * (d - j).choose b), show (d - 1).succ = d by omega]
  symm
  refine Finset.sum_bij (fun a _ ↦ a + 1)
    (fun a ha ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at ha; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun u hu ↦ ⟨u - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hu; omega),
      by rw [Finset.mem_Icc] at hu; omega⟩)
    (fun a ha ↦ ?_)
  have had : a < d := Finset.mem_range.mp ha
  rw [Nat.add_sub_cancel]
  by_cases hju : j ≤ a + 1
  · rw [ite_eq_left hju, ← Nat.choose_symm (by omega : d - 1 - a ≤ d - j)]
    congr 2; omega
  · rw [ite_eq_right hju, Nat.choose_eq_zero_of_lt (by omega : d - j < d - 1 - a), mul_zero]

private lemma sum_Icc_choose_mul_augFaceCount_eq_sum_hNumber {ι : Type*}
    (K : PreAbstractSimplicialComplex ι) {d N : ℕ} (hd : 1 ≤ d) :
    (∑ u ∈ Finset.Icc 1 d, ((N - 1).choose (u - 1) : ℤ) * (K.augFaceCount u : ℤ)) =
      ∑ j ∈ Finset.range (d + 1), ((N - 1 + (d - j)).choose (d - 1) : ℤ) * K.hNumber d j := by
  have hexpand : ∀ u ∈ Finset.Icc 1 d,
      ((N - 1).choose (u - 1) : ℤ) * (K.augFaceCount u : ℤ) =
        ∑ j ∈ Finset.range (d + 1),
          if j ≤ u then
            ((N - 1).choose (u - 1) : ℤ) * ((d - j).choose (u - j) : ℤ) * K.hNumber d j
          else 0 := fun u hu ↦ by
    have hud : u ≤ d := (Finset.mem_Icc.mp hu).2
    rw [PreAbstractSimplicialComplex.augFaceCount_eq_sum_hNumber hud, Finset.mul_sum,
      ← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hud 1))]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]; ring
    · intro j _ hj; rw [ite_eq_right fun h ↦ hj (Finset.mem_range.mpr (Nat.lt_succ_of_le h))]
  rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hpull : (∑ u ∈ Finset.Icc 1 d, if j ≤ u then
        ((N - 1).choose (u - 1) : ℤ) * ((d - j).choose (u - j) : ℤ) * K.hNumber d j else 0) =
      ((∑ u ∈ Finset.Icc 1 d,
        if j ≤ u then (N - 1).choose (u - 1) * (d - j).choose (u - j) else 0 : ℕ) : ℤ) *
        K.hNumber d j := by
    push_cast; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ ↦ ?_; split_ifs <;> simp
  rw [hpull, sum_Icc_choose_mul_choose_eq hd hjd]

private noncomputable def geomStepPoly (r n : ℕ) : Polynomial ℕ :=
  ∑ k ∈ Finset.range n, (Polynomial.X : Polynomial ℕ) ^ (r * k)

private lemma geomPoly_mul_geomStepPoly (r n : ℕ) :
    geomPoly r * geomStepPoly r n = geomPoly (r * n) := by
  rw [geomPoly, geomStepPoly, geomPoly, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij (fun p _ ↦ p.1 + r * p.2)
    (fun p hp ↦ by
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      rw [Finset.mem_range]; nlinarith)
    (fun p₁ hp₁ p₂ hp₂ h ↦ by
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp₁ hp₂
      have hr : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by subst hr0; omega
      have hq : p₁.2 = p₂.2 := by
        have h1 := congrArg (· / r) h
        rwa [Nat.add_mul_div_left _ _ hr, Nat.add_mul_div_left _ _ hr,
          Nat.div_eq_of_lt hp₁.1, Nat.div_eq_of_lt hp₂.1, zero_add, zero_add] at h1
      exact Prod.ext (by rw [hq] at h; omega) hq)
    (fun t ht ↦ by
      rw [Finset.mem_range] at ht
      have hr : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by subst hr0; simp at ht
      exact ⟨(t % r, t / r), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt t hr),
        Finset.mem_range.mpr (Nat.div_lt_of_lt_mul ht)⟩,
        by rw [add_comm, Nat.mul_comm r _, Nat.div_add_mod']⟩)
    (fun p _ ↦ by rw [pow_add])

private lemma coeff_geomPoly_pow (N : ℕ) :
    ∀ {d t : ℕ}, 1 ≤ d → t < N → ((geomPoly N) ^ d).coeff t = (t + d - 1).choose (d - 1)
  | 0, _, hd, _ => absurd hd (by omega)
  | 1, t, _, ht => by
    simp only [pow_one, geomPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow,
      Nat.add_sub_cancel]
    rw [Finset.sum_eq_single t] <;> [simp; exact fun _ _ h ↦ ite_eq_right h.symm;
      exact fun h ↦ absurd (Finset.mem_range.mpr ht) h]
  | d + 2, t, _, ht => by
    rw [pow_succ, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ ((geomPoly N) ^ (d + 1)).coeff a * (geomPoly N).coeff b)]
    have hcoeff : ∀ a ∈ Finset.range (t + 1),
        ((geomPoly N) ^ (d + 1)).coeff a * (geomPoly N).coeff (t - a) = (a + d).choose d := by
      intro a ha; have hat := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have h1 := coeff_geomPoly_pow N (d := d + 1) (t := a) (Nat.succ_pos d) (lt_of_le_of_lt hat ht)
      have h2 := coeff_geomPoly_pow N (d := 1) (t := t - a) (le_refl 1) (by omega)
      rw [pow_one] at h2; rw [h1, h2]; simp
    rw [Finset.sum_congr rfl hcoeff, Nat.sum_range_add_choose]; congr 1

/-- Below degree `N`, the `X^t` coefficient of `(∑ k < N, X^k)^d` (`1 ≤ d`) equals
`(t + d - 1).choose (d - 1)`. -/
theorem coeff_sum_range_X_pow_pow {N d t : ℕ} (hd : 1 ≤ d) (ht : t < N) :
    ((∑ k ∈ Finset.range N, (Polynomial.X : Polynomial ℕ) ^ k) ^ d).coeff t =
      (t + d - 1).choose (d - 1) :=
  coeff_geomPoly_pow N hd ht

private lemma coeff_comp_X_pow (p : Polynomial ℕ) {r : ℕ} (hr : 1 ≤ r) (s : ℕ) :
    (p.comp ((Polynomial.X : Polynomial ℕ) ^ r)).coeff s =
      if r ∣ s then p.coeff (s / r) else 0 := by
  nth_rw 1 [p.as_sum_range]; simp_rw [← Polynomial.C_mul_X_pow_eq_monomial]
  rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, ← pow_mul,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hdiv : r ∣ s
  · rw [ite_eq_left hdiv]; obtain ⟨u, rfl⟩ := hdiv; rw [Nat.mul_div_cancel_left u hr]
    by_cases hu : u < p.natDegree + 1
    · rw [Finset.sum_eq_single u]
      · simp
      · intro k _ hku; split_ifs with h
        · exact False.elim (hku (Nat.eq_of_mul_eq_mul_left hr h.symm))
        · exact mul_zero _
      · exact fun h ↦ absurd (Finset.mem_range.mpr hu) h
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      exact Finset.sum_eq_zero fun k hk ↦ by
        have := Finset.mem_range.mp hk; split_ifs with h
        · exact False.elim (hu (by have := Nat.eq_of_mul_eq_mul_left hr h; omega))
        · exact mul_zero _
  · rw [ite_eq_right hdiv]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with h
    · exact False.elim (hdiv ⟨k, h⟩)
    · exact mul_zero _

private lemma coeff_geomStepPoly_pow {r N d s : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) (hs : s < r * N) :
    ((geomStepPoly r N) ^ d).coeff s =
      if r ∣ s then (s / r + d - 1).choose (d - 1) else 0 := by
  have hcomp : geomStepPoly r N = (geomPoly N).comp ((Polynomial.X : Polynomial ℕ) ^ r) := by
    rw [geomPoly, geomStepPoly, Polynomial.sum_comp]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Polynomial.X_pow_comp, ← pow_mul]
  rw [hcomp, ← Polynomial.pow_comp, coeff_comp_X_pow _ hr s]; split_ifs with hdiv
  · exact coeff_geomPoly_pow N hd ((Nat.div_lt_iff_lt_mul hr).mpr (by rw [mul_comm]; exact hs))
  · rfl

private lemma sum_range_dvd_eq {r m N : ℕ} (hr : 1 ≤ r) (hN : N ≤ r * m) (g : ℕ → ℕ) :
    (∑ k ∈ Finset.range (N + 1), if r ∣ k then g k else 0) =
      ∑ s ∈ Finset.range (m + 1), if r * s ≤ N then g (r * s) else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun k _ ↦ k / r) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
    (fun s hs ↦ ?_) (fun k hk ↦ ?_)
  · rw [Finset.mem_filter, Finset.mem_range] at hk ⊢; have hkN := Nat.lt_succ_iff.mp hk.1
    exact ⟨Nat.lt_succ_of_le (Nat.div_le_of_le_mul (hkN.trans hN)),
      by rw [Nat.mul_div_cancel' hk.2]; exact hkN⟩
  · rw [Finset.mem_filter] at hk₁ hk₂
    rw [← Nat.mul_div_cancel' hk₁.2, ← Nat.mul_div_cancel' hk₂.2, h]
  · rw [Finset.mem_filter, Finset.mem_range] at hs
    exact ⟨r * s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hs.2),
      dvd_mul_right r s⟩, Nat.mul_div_cancel_left s hr⟩
  · rw [Finset.mem_filter] at hk; rw [Nat.mul_div_cancel' hk.2]

private lemma sum_edgewiseHMatrix_mul_choose {r d m j : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d)
    (hm : 1 ≤ m) (hj : j ≤ d) :
    ∑ i ∈ Finset.range (d + 1),
        (if j ≤ r * i then ((geomPoly r) ^ d).coeff (r * i - j) else 0) *
          (m - 1 + (d - i)).choose (d - 1) =
      (r * m - 1 + (d - j)).choose (d - 1) := by
  have hrm : 1 ≤ r * m := Nat.mul_pos hr hm
  have hdeg_gt : ∀ {i : ℕ}, d < i → j ≤ r * i →
      ((geomPoly r) ^ d).coeff (r * i - j) = 0 := fun {i} hdi _ ↦ by
    apply coeff_geomPoly_pow_deg_lt
    have hrmul : r * (d + 1) ≤ r * i := Nat.mul_le_mul_left r hdi
    obtain ⟨r₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have : r₁.succ * (d + 1) = d * r₁ + d + r₁.succ := by rw [Nat.succ_eq_add_one]; ring
    rw [Nat.succ_sub_one]; omega
  by_cases hjrm : r * m < j
  · rw [Nat.choose_eq_zero_of_lt (by omega : r * m - 1 + (d - j) < d - 1)]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases him : i ≤ m
    · rw [ite_eq_right (by nlinarith : ¬ j ≤ r * i), zero_mul]
    · rw [Nat.choose_eq_zero_of_lt (by omega : m - 1 + (d - i) < d - 1), mul_zero]
  · have hjle : j ≤ r * m := not_lt.mp hjrm
    have hstep0 : (∑ x ∈ Finset.range (r * m - j + 1),
        ((geomPoly r) ^ d).coeff x * ((geomStepPoly r (m + 1)) ^ d).coeff (r * m - j - x)) =
        ∑ k ∈ Finset.range (r * m - j + 1), if r ∣ k then
          ((geomPoly r) ^ d).coeff (r * m - j - k) * (k / r + d - 1).choose (d - 1) else 0 := by
      trans ∑ k ∈ Finset.range (r * m - j + 1),
        ((geomPoly r) ^ d).coeff (r * m - j - k) * ((geomStepPoly r (m + 1)) ^ d).coeff k
      · rw [← Finset.sum_range_reflect (fun k ↦ ((geomPoly r) ^ d).coeff (r * m - j - k) *
          ((geomStepPoly r (m + 1)) ^ d).coeff k) (r * m - j + 1)]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [Nat.add_sub_cancel, Nat.sub_sub_self hk']
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [coeff_geomStepPoly_pow hr hd (by rw [Nat.mul_add, mul_one]; omega)]
        split_ifs <;> simp
    rw [show (r * m - 1 + (d - j)).choose (d - 1) =
          ((geomPoly (r * (m + 1))) ^ d).coeff (r * m - j) by
        rw [coeff_geomPoly_pow (r * (m + 1)) hd (by rw [Nat.mul_add, mul_one]; omega)]
        congr 1; omega,
      ← geomPoly_mul_geomStepPoly r (m + 1), mul_pow, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ ((geomPoly r) ^ d).coeff a * ((geomStepPoly r (m + 1)) ^ d).coeff b),
      Nat.succ_eq_add_one, hstep0, sum_range_dvd_eq hr (by omega : r * m - j ≤ r * m),
      ← Finset.sum_range_reflect (fun s ↦ if r * s ≤ r * m - j then
        ((geomPoly r) ^ d).coeff (r * m - j - r * s) * (r * s / r + d - 1).choose (d - 1) else 0)
        (m + 1)]
    have hstep2 : (∑ i ∈ Finset.range (m + 1),
        if r * (m + 1 - 1 - i) ≤ r * m - j then
          ((geomPoly r) ^ d).coeff (r * m - j - r * (m + 1 - 1 - i)) *
            (r * (m + 1 - 1 - i) / r + d - 1).choose (d - 1) else 0) =
        ∑ i ∈ Finset.range (m + 1),
          (if j ≤ r * i then ((geomPoly r) ^ d).coeff (r * i - j) else 0) *
            (m - 1 + (d - i)).choose (d - 1) := Finset.sum_congr rfl fun i hi ↦ by
      have him := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hr]
      have hmul_sub := Nat.mul_sub_left_distrib r m i
      have hmul_le := Nat.mul_le_mul_left r him
      have hiff : r * (m - i) ≤ r * m - j ↔ j ≤ r * i := by rw [hmul_sub]; omega
      by_cases hij : j ≤ r * i
      · rw [ite_eq_left (hiff.mpr hij), ite_eq_left hij,
          show r * m - j - r * (m - i) = r * i - j by rw [hmul_sub]; omega]
        by_cases hid : i ≤ d
        · rw [show m - i + d - 1 = m - 1 + (d - i) by omega]
        · rw [hdeg_gt (by omega) hij, zero_mul, zero_mul]
      · rw [ite_eq_right (fun h ↦ hij (hiff.mp h)), ite_eq_right hij, zero_mul]
    rw [hstep2, Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right (le_max_left m d) 1))
        (fun i hiM hi ↦ by
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hiM)
          have : ¬ i < m + 1 := fun h ↦ hi (Finset.mem_range.mpr h)
          rw [Nat.choose_eq_zero_of_lt (by omega : m - 1 + (d - i) < d - 1), mul_zero]),
      ← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right (le_max_right m d) 1))
        (fun i _ hi ↦ by
          have : ¬ i < d + 1 := fun h ↦ hi (Finset.mem_range.mpr h)
          by_cases hij : j ≤ r * i
          · rw [ite_eq_left hij, hdeg_gt (by omega) hij, zero_mul]
          · rw [ite_eq_right hij, zero_mul])]

/-- Integer `h`-vector transformation form for the `r`-th edgewise subdivision (`1 ≤ r`):
`h^{\mathrm{esd}_r(K)} = H_{\mathrm{esd}_r} h^K` in `Fin (d + 1) → ℤ`. -/
theorem edgewiseSubdivision_hVector_eq_mulVec_int {ι : Type*} [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} {r d : ℕ} (hr : 1 ≤ r) (hK : K.faces.Finite)
    (hd : ∀ σ ∈ K, σ.card ≤ d) :
    (fun i : Fin (d + 1) ↦
        (K.edgewiseSubdivision r).toPreAbstractSimplicialComplex.hNumber d i.val) =
      edgewiseHMatrix ℤ r d *ᵥ (fun j : Fin (d + 1) ↦ K.hNumber d j.val) := by
  classical
  let K' := (K.edgewiseSubdivision r).toPreAbstractSimplicialComplex
  let diff : Fin (d + 1) → ℤ := fun i ↦
    K'.hNumber d i.val - ∑ j : Fin (d + 1), edgewiseHMatrix ℤ r d i j * K.hNumber d j.val
  have hdiff0 : diff 0 = 0 := by
    simp only [diff, Fin.val_zero, PreAbstractSimplicialComplex.hNumber_zero,
      edgewiseHMatrix_zero_left ℤ hr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, sub_self]
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · ext i; fin_cases i; exact sub_eq_zero.mp hdiff0
  · have htri : ∀ m ∈ Finset.Icc 1 d,
        ∑ i : Fin (d + 1), ((m - 1 + (d - i.val)).choose (d - 1) : ℤ) * diff i = 0 := by
      intro m hm; have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hface := congrArg (Nat.cast : ℕ → ℤ)
        (sum_choose_mul_edgewiseSubdivision_augFaceCount hr hm1 hK hd)
      push_cast at hface
      rw [sum_Icc_choose_mul_augFaceCount_eq_sum_hNumber K' hdpos,
        sum_Icc_choose_mul_augFaceCount_eq_sum_hNumber K hdpos,
        ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at hface
      have hsub_eq : (∑ i : Fin (d + 1), ((m - 1 + (d - i.val)).choose (d - 1) : ℤ) *
          ∑ j : Fin (d + 1), edgewiseHMatrix ℤ r d i j * K.hNumber d j.val) =
          ∑ j : Fin (d + 1),
            ((r * m - 1 + (d - j.val)).choose (d - 1) : ℤ) * K.hNumber d j.val := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsum_nat := congrArg (Nat.cast : ℕ → ℤ)
          (sum_edgewiseHMatrix_mul_choose hr hdpos hm1 (Nat.lt_succ_iff.mp j.isLt))
        push_cast at hsum_nat; rw [← Fin.sum_univ_eq_sum_range] at hsum_nat
        rw [show (∑ i : Fin (d + 1), ((m - 1 + (d - i.val)).choose (d - 1) : ℤ) *
            (edgewiseHMatrix ℤ r d i j * K.hNumber d j.val)) =
            (∑ i : Fin (d + 1), (edgewiseHMatrix ℕ r d i j : ℤ) *
              ((m - 1 + (d - i.val)).choose (d - 1) : ℤ)) * K.hNumber d j.val by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [edgewiseHMatrix_natCast_eq]; ring]
        congr 1; simpa [edgewiseHMatrix_apply, geomPoly] using hsum_nat
      simp_rw [diff, mul_sub, Finset.sum_sub_distrib, hsub_eq, hface, sub_self]
    have hvanish : ∀ m : ℕ, m ≤ d → ∀ i : Fin (d + 1), i.val ≤ m → diff i = 0 := by
      intro m; induction m with
      | zero => intro _ i hi; exact (show i = 0 from Fin.ext (Nat.eq_zero_of_le_zero hi)) ▸ hdiff0
      | succ m ih =>
        intro hmd i hi
        by_cases him : i.val ≤ m
        · exact ih (by omega) i him
        · have hieq : i.val = m + 1 := by omega
          have hzero := htri (m + 1) (Finset.mem_Icc.mpr ⟨by omega, hmd⟩)
          rwa [Finset.sum_eq_single i (fun k _ hki ↦ by
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hki) with hlt | hgt
            · rw [ih (by omega) k (by omega), mul_zero]
            · rw [Nat.add_sub_cancel, Nat.choose_eq_zero_of_lt (by omega : m + (d - k.val) < d - 1),
                Nat.cast_zero, zero_mul]) (fun h ↦ absurd (Finset.mem_univ i) h),
            hieq, Nat.add_sub_cancel, show m + (d - (m + 1)) = d - 1 by omega, Nat.choose_self,
            Nat.cast_one, one_mul] at hzero
    ext i; exact sub_eq_zero.mp (hvanish d le_rfl i (Nat.lt_succ_iff.mp i.isLt))

/-- Entrywise `h`-vector transformation for the `r`-th edgewise subdivision (`1 ≤ r`):
for any finite ordered simplicial precomplex `K` with `∀ σ ∈ K, σ.card ≤ d` and any `i ≤ d`,
`(K.edgewiseSubdivision r).hNumber d i = ∑ j ∈ Finset.range (d + 1), h_{i, j} * K.hNumber d j`. -/
theorem edgewiseSubdivision_hNumber_eq_sum {ι : Type*} [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} {r d : ℕ} (hr : 1 ≤ r) (hK : K.faces.Finite)
    (hd : ∀ σ ∈ K, σ.card ≤ d) {i : ℕ} (hi : i ≤ d) :
    (K.edgewiseSubdivision r).toPreAbstractSimplicialComplex.hNumber d i =
      ∑ j ∈ Finset.range (d + 1),
        (if j ≤ r * i then
          ((((∑ a ∈ Finset.range r, (Polynomial.X : Polynomial ℕ) ^ a) ^ d).coeff
            (r * i - j) : ℕ) : ℤ)
        else 0) * K.hNumber d j := by
  have hZ := congrFun (edgewiseSubdivision_hVector_eq_mulVec_int hr hK hd) ⟨i, Nat.lt_succ_of_le hi⟩
  dsimp only [Matrix.mulVec, dotProduct] at hZ
  rw [hZ, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [edgewiseHMatrix_apply]

/-- Real `h`-vector transformation form for the `r`-th edgewise subdivision (`1 ≤ r`):
`h^{\mathrm{esd}_r(K)} = H_{\mathrm{esd}_r} h^K` in `Fin (d + 1) → ℝ`. -/
theorem edgewiseSubdivision_hVector_eq_mulVec_real {ι : Type*} [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} {r d : ℕ} (hr : 1 ≤ r) (hK : K.faces.Finite)
    (hd : ∀ σ ∈ K, σ.card ≤ d) :
    (fun i : Fin (d + 1) ↦
        (((K.edgewiseSubdivision r).toPreAbstractSimplicialComplex.hNumber d i.val : ℤ) : ℝ)) =
      edgewiseHMatrix ℝ r d *ᵥ (fun j : Fin (d + 1) ↦ ((K.hNumber d j.val : ℤ) : ℝ)) := by
  ext i
  have hZ := congrFun (edgewiseSubdivision_hVector_eq_mulVec_int hr hK hd) i
  have hR := congrArg (Int.cast : ℤ → ℝ) hZ
  simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul] at hR ⊢
  refine hR.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [← edgewiseHMatrix_natCast_eq ℤ, ← edgewiseHMatrix_natCast_eq ℝ]
  simp

/-- Benchmark check on the `(d - 1)`-simplex (`⊤ : PreAbstractSimplicialComplex (Fin d)`):
since its `h`-vector is `(1, 0, …, 0)`, its `r`-th edgewise subdivision has `h`-vector equal to
column `0` of `edgewiseHMatrix`. -/
theorem edgewiseSubdivision_top_hNumber_eq {r d : ℕ} (hr : 1 ≤ r) (i : Fin (d + 1)) :
    ((⊤ : PreAbstractSimplicialComplex (Fin d)).edgewiseSubdivision
        r).toPreAbstractSimplicialComplex.hNumber d i.val =
      edgewiseHMatrix ℤ r d i 0 := by
  classical
  let K := (⊤ : PreAbstractSimplicialComplex (Fin d))
  have hK : K.faces.Finite := Set.toFinite _
  have hbound : ∀ σ ∈ K, σ.card ≤ d := fun σ _ ↦ by simpa using Finset.card_le_univ σ
  have hpoly : K.hPolynomial d = 1 := by
    rw [PreAbstractSimplicialComplex.hPolynomial_eq_sum_augFaces
      (A := (Finset.univ : Finset (Fin d)).powerset) (fun ω ↦ by
        simp only [Finset.mem_powerset, Finset.subset_univ, true_iff]
        exact Finset.eq_empty_or_nonempty ω) hbound,
      Finset.sum_powerset_apply_card (fun k ↦ Polynomial.X ^ k * (1 - Polynomial.X) ^ (d - k))]
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_congr rfl (fun m _ ↦ mul_comm (d.choose m : Polynomial ℤ) _),
      ← (Commute.all (Polynomial.X : Polynomial ℤ) (1 - Polynomial.X)).add_pow]
    simp
  have hZ := congrFun (edgewiseSubdivision_hVector_eq_mulVec_int hr hK hbound) i
  rw [hZ, Matrix.mulVec, dotProduct, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj0
    have hhj : K.hNumber d j.val = 0 := by
      rw [PreAbstractSimplicialComplex.hNumber_def, hpoly, Polynomial.coeff_one,
        ite_eq_right (by simpa using Fin.val_ne_of_ne hj0)]
    rw [hhj, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ 0) h

end EdgewiseHVector

/-! ### 3. Divided differences, Boehm's knot insertion, and upper two-banded total nonnegativity -/

section DividedDiffBoehm

open scoped Matrix

/-- Divided difference `f[z_0, …, z_n]` on a list of real nodes `z`. -/
noncomputable def divDiffList : List ℝ → (ℝ → ℝ) → ℝ
  | [], _ => 0
  | [x], f => f x
  | x :: y :: xs, f => (divDiffList (y :: xs) f - divDiffList (x :: xs) f) / (y - x)

/-- Divided difference on the empty node list is `0`. -/
@[simp]
theorem divDiffList_nil (f : ℝ → ℝ) : divDiffList [] f = 0 := by simp [divDiffList]

/-- Divided difference on a single node `[x]` evaluates `f x`. -/
@[simp]
theorem divDiffList_singleton (x : ℝ) (f : ℝ → ℝ) : divDiffList [x] f = f x := by
  simp [divDiffList]

/-- Two-head divided-difference recurrence on `x :: y :: xs`. -/
@[simp]
theorem divDiffList_cons_cons (x y : ℝ) (xs : List ℝ) (f : ℝ → ℝ) :
    divDiffList (x :: y :: xs) f =
      (divDiffList (y :: xs) f - divDiffList (x :: xs) f) / (y - x) := by
  simp [divDiffList]

/-- Divided difference `f[z_0, …, z_n]` on an indexed tuple `z : Fin (n + 1) → ℝ`. -/
noncomputable def divDiff {n : ℕ} (z : Fin (n + 1) → ℝ) (f : ℝ → ℝ) : ℝ :=
  divDiffList (List.ofFn z) f

/-- Definitional unfolding of `divDiff` in terms of `divDiffList`. -/
theorem divDiff_def {n : ℕ} (z : Fin (n + 1) → ℝ) (f : ℝ → ℝ) :
    divDiff z f = divDiffList (List.ofFn z) f := rfl

private lemma divDiffList_perm_aux {l₁ l₂ : List ℝ} (hp : l₁.Perm l₂) (f : ℝ → ℝ) :
    (l₁.Nodup → divDiffList l₁ f = divDiffList l₂ f) ∧
    (∀ w, (w :: l₁).Nodup → divDiffList (w :: l₁) f = divDiffList (w :: l₂) f) := by
  induction hp with
  | nil => exact ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  | cons z hp ih =>
    refine ⟨fun hl ↦ ih.2 z hl, fun w hwl ↦ ?_⟩
    simp only [List.nodup_cons, List.mem_cons, not_or] at hwl
    obtain ⟨⟨_, hwl₁⟩, hzl₁, hl₁⟩ := hwl
    simp only [divDiffList, ih.2 z (List.nodup_cons.mpr ⟨hzl₁, hl₁⟩),
      ih.2 w (List.nodup_cons.mpr ⟨hwl₁, hl₁⟩)]
  | swap x y zs =>
    refine ⟨fun _ ↦ by
        simp only [divDiffList]
        rw [← neg_sub (divDiffList (x :: zs) f), ← neg_sub x y, neg_div_neg_eq],
      fun w hwl ↦ ?_⟩
    simp only [List.nodup_cons, List.mem_cons, not_or] at hwl
    obtain ⟨⟨hwy, hwx, _⟩, ⟨hyx, _⟩, _⟩ := hwl; simp only [divDiffList]
    have h1 : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyx)
    have h2 : y - x ≠ 0 := sub_ne_zero.mpr hyx
    have h3 : y - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hwy)
    have h4 : x - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hwx)
    field_simp; ring
  | trans hp₁ _ ih₁ ih₂ =>
    exact ⟨fun hl ↦ (ih₁.1 hl).trans (ih₂.1 (hp₁.nodup_iff.mp hl)),
      fun w hwl ↦ (ih₁.2 w hwl).trans (ih₂.2 w ((hp₁.cons w).nodup_iff.mp hwl))⟩

/-- Symmetry of divided differences on duplicate-free node lists under permutation. -/
theorem divDiffList_perm {l₁ l₂ : List ℝ} (hl : l₁.Nodup) (hp : l₁.Perm l₂) (f : ℝ → ℝ) :
    divDiffList l₁ f = divDiffList l₂ f :=
  (divDiffList_perm_aux hp f).1 hl

private lemma boehm_divDiff_identity (x y t : ℝ) (ys : List ℝ) (f : ℝ → ℝ)
    (hn : (x :: y :: t :: ys).Nodup) :
    divDiffList (x :: (ys ++ [y])) f =
      ((t - x) / (y - x)) * divDiffList (x :: (ys ++ [t])) f +
      ((y - t) / (y - x)) * divDiffList (t :: (ys ++ [y])) f := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at hn
  obtain ⟨⟨hxy, hxt, hxs⟩, ⟨hyt, hys⟩, hts, hys_nd⟩ := hn
  have h1 : (x :: (ys ++ [y])).Perm (x :: y :: ys) := .cons x (List.perm_append_singleton y ys)
  have h2 : (x :: (ys ++ [t])).Perm (x :: t :: ys) := .cons x (List.perm_append_singleton t ys)
  have h3 : (t :: (ys ++ [y])).Perm (t :: y :: ys) := .cons t (List.perm_append_singleton y ys)
  rw [divDiffList_perm (h1.nodup_iff.mpr (List.nodup_cons.mpr ⟨by simp [hxy, hxs],
        List.nodup_cons.mpr ⟨hys, hys_nd⟩⟩)) h1 f,
      divDiffList_perm (h2.nodup_iff.mpr (List.nodup_cons.mpr ⟨by simp [hxt, hxs],
        List.nodup_cons.mpr ⟨hts, hys_nd⟩⟩)) h2 f,
      divDiffList_perm (h3.nodup_iff.mpr (List.nodup_cons.mpr ⟨by simp [Ne.symm hyt, hts],
        List.nodup_cons.mpr ⟨hys, hys_nd⟩⟩)) h3 f]
  simp only [divDiffList]
  have h1' : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have h2' : t - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxt)
  have h3' : y - t ≠ 0 := sub_ne_zero.mpr hyt
  field_simp; ring

private lemma strictMono_fin_val_add_le {k m : ℕ} {f : Fin (k + 1) → Fin m} (hf : StrictMono f) :
    ∀ a : Fin (k + 1), (f 0).val + a.val ≤ (f a).val
  | ⟨0, _⟩ => Nat.le_refl _
  | ⟨a + 1, ha⟩ => Nat.lt_of_le_of_lt (strictMono_fin_val_add_le hf ⟨a, by omega⟩)
      (hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self a)))

/-- Every entrywise nonnegative upper two-banded matrix (`C_{i, j} = 0` unless `j = i` or
`j = i + 1`) is rectangularly totally nonnegative (`IsTotallyNonnegRect`). -/
theorem isTotallyNonnegRect_of_upperTwoBanded {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ)
    (hnn : ∀ i j, 0 ≤ C i j)
    (hband : ∀ i j, C i j ≠ 0 → j.val = i.val ∨ j.val = i.val + 1) :
    C.IsTotallyNonnegRect := by
  intro k; induction k with
  | zero => intro _ _ _ _; simp [Matrix.det_isEmpty]
  | succ k ih =>
    intro rows cols hrows hcols
    let B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := C.submatrix rows cols; change 0 ≤ B.det
    rcases lt_trichotomy (cols 0).val (rows 0).val with hlt | heq | hgt
    · rw [Matrix.det_eq_zero_of_column_eq_zero 0 fun a ↦ by
        by_contra h; have := strictMono_fin_val_add_le hrows a
        rcases hband (rows a) (cols 0) h with he | he <;> omega]
    · rw [Matrix.det_succ_column_zero B, Finset.sum_eq_single 0]
      · simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
        exact mul_nonneg (hnn _ _)
          (ih (hrows.comp Fin.strictMono_succ) (hcols.comp Fin.strictMono_succ))
      · intro a _ ha0; simp [show B a 0 = 0 from by
          by_contra h; have := hrows (Fin.pos_of_ne_zero ha0)
          rcases hband (rows a) (cols 0) h with he | he <;> omega]
      · exact fun h ↦ absurd (Finset.mem_univ 0) h
    · by_cases hstep : (cols 0).val = (rows 0).val + 1
      · rw [Matrix.det_succ_row_zero B, Finset.sum_eq_single 0]
        · simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
          exact mul_nonneg (hnn _ _)
            (ih (hrows.comp Fin.strictMono_succ) (hcols.comp Fin.strictMono_succ))
        · intro b _ hb0; simp [show B 0 b = 0 from by
            by_contra h; have := hcols (Fin.pos_of_ne_zero hb0)
            rcases hband (rows 0) (cols b) h with he | he <;> omega]
        · exact fun h ↦ absurd (Finset.mem_univ 0) h
      · rw [Matrix.det_eq_zero_of_row_eq_zero 0 fun b ↦ by
          by_contra h; have := strictMono_fin_val_add_le hcols b
          rcases hband (rows 0) (cols b) h with he | he <;> omega]

private lemma perm_ofFn_insertNth : ∀ {n : ℕ} (p : Fin (n + 1)) (x : ℝ) (g : Fin n → ℝ),
    (List.ofFn (Fin.insertNth p x g)).Perm (x :: List.ofFn g)
  | 0, p, x, g => by fin_cases p; simp [Fin.insertNth_zero']
  | n + 1, p, x, g => by
    refine Fin.cases (by simp [Fin.insertNth_zero']) (fun p' ↦ ?_) p
    have hg : g = Fin.cons (g 0) (fun k : Fin n ↦ g k.succ) := by
      ext k; exact Fin.cases (by simp) (fun _ ↦ by simp) k
    rw [hg, Fin.insertNth_succ_cons]
    conv_lhs => rw [List.ofFn_succ]
    conv_rhs => rw [List.ofFn_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    exact ((perm_ofFn_insertNth p' x _).cons (g 0)).trans (List.Perm.swap _ _ _)

private lemma insertNth_const_below {n : ℕ} {i j : Fin (n + 1)} (h : j < i) (x : ℝ)
    (p : Fin n → ℝ) : @Fin.insertNth n (fun _ ↦ ℝ) i x p j = p ⟨j.val, by omega⟩ :=
  (show @Fin.insertNth n (fun _ ↦ ℝ) i x p j = p (j.castPred (ne_of_lt (lt_of_lt_of_le h
    (Fin.le_last i)))) by simpa using Fin.insertNth_apply_below (α := fun _ ↦ ℝ) h x p).trans
    (congrArg p (Fin.ext rfl))

private lemma insertNth_const_above {n : ℕ} {i j : Fin (n + 1)} (h : i < j) (x : ℝ)
    (p : Fin n → ℝ) : @Fin.insertNth n (fun _ ↦ ℝ) i x p j = p ⟨j.val - 1, by omega⟩ :=
  (show @Fin.insertNth n (fun _ ↦ ℝ) i x p j = p (j.pred (Fin.pos_iff_ne_zero.mp
    (lt_of_le_of_lt (Fin.zero_le i) h))) by
      simpa using Fin.insertNth_apply_above (α := fun _ ↦ ℝ) h x p).trans
    (congrArg p (Fin.ext rfl))

/-- One-step Boehm knot insertion: inserting a new knot `t ∉ Set.range u` into a strictly
increasing sequence `u : Fin (m + 1) → ℝ` (`d ≤ m`) produces a strictly increasing sequence
`v : Fin (m + 2) → ℝ` and a rectangularly totally nonnegative upper two-banded matrix `C`
expressing consecutive `(d + 1)`-point divided differences on `u` in terms of those on `v`. -/
theorem exists_step_upperTwoBanded_of_insert {m d : ℕ} (hd : d ≤ m)
    {u : Fin (m + 1) → ℝ} (hu : StrictMono u) {t : ℝ} (ht : t ∉ Set.range u) :
    ∃ (v : Fin (m + 2) → ℝ) (C : Matrix (Fin (m - d + 1)) (Fin (m + 1 - d + 1)) ℝ),
      StrictMono v ∧ Set.range v = insert t (Set.range u) ∧ C.IsTotallyNonnegRect ∧
      ∀ (f : ℝ → ℝ) (i : Fin (m - d + 1)),
        divDiffList (List.ofFn fun a : Fin (d + 1) ↦ u ⟨i.val + a.val, by omega⟩) f =
          ∑ j : Fin (m + 1 - d + 1), C i j *
            divDiffList (List.ofFn fun a : Fin (d + 1) ↦ v ⟨j.val + a.val, by omega⟩) f := by
  classical
  let S := Finset.univ.filter fun a : Fin (m + 1) ↦ u a < t
  let q := S.card; have hq_le : q ≤ m + 1 := by simpa using Finset.card_le_univ S
  have hpref : ∀ (k : ℕ) (hk : k ≤ m + 1),
      (Finset.univ.filter fun a : Fin (m + 1) ↦ a.val < k).card = k := fun k hk ↦ by
    conv_rhs => rw [← Finset.card_range k]
    exact Finset.card_bij (fun a _ ↦ a.val)
      (fun _ ha ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun b hb ↦ ⟨⟨b, by rw [Finset.mem_range] at hb; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hb⟩, rfl⟩)
  have hq_iff : ∀ a : Fin (m + 1), a.val < q ↔ u a < t := fun a ↦ ⟨fun haq ↦ by
    by_contra hge
    have := (Finset.card_le_card (show S ⊆ Finset.univ.filter fun b : Fin (m + 1) ↦ b.val < a.val
      from fun b hb ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hu.lt_iff_lt.mp (lt_of_lt_of_le (Finset.mem_filter.mp hb).2 (not_lt.mp hge))⟩)).trans_eq
      (hpref a.val a.isLt.le)
    omega, fun hat ↦ by
    have := (hpref (a.val + 1) a.isLt).symm.trans_le (Finset.card_le_card
      (show Finset.univ.filter (fun b : Fin (m + 1) ↦ b.val < a.val + 1) ⊆ S from fun b hb ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt (hu.monotone (Fin.mk_le_mk.mpr
          (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hb).2))) hat⟩))
    omega⟩
  let qIdx : Fin (m + 2) := ⟨q, by omega⟩; let v : Fin (m + 2) → ℝ := Fin.insertNth qIdx t u
  have hv_below : ∀ (k : Fin (m + 2)) (hk : k.val < q),
      v k = u ⟨k.val, lt_of_lt_of_le hk hq_le⟩ := fun k hk ↦
    insertNth_const_below (show k < qIdx from hk) t u
  have hv_same : v qIdx = t := Fin.insertNth_apply_same (α := fun _ ↦ ℝ) qIdx t u
  have hv_above : ∀ (k : Fin (m + 2)) (hk : q < k.val),
      v k = u ⟨k.val - 1, by omega⟩ := fun k hk ↦
    insertNth_const_above (show qIdx < k from hk) t u
  have hv_mono : StrictMono v := fun k₁ k₂ hk ↦ by
    have hk' : k₁.val < k₂.val := hk
    have hgt_t : ∀ (k : Fin (m + 2)), q < k.val → t < u ⟨k.val - 1, by omega⟩ := fun k hkq ↦
      lt_of_le_of_ne (not_lt.mp ((hq_iff ⟨k.val - 1, by omega⟩).not.mp (by dsimp; omega)))
        (fun h ↦ ht ⟨_, h.symm⟩)
    by_cases h1 : k₁.val < q <;> by_cases h2 : k₂.val < q
    · rw [hv_below k₁ h1, hv_below k₂ h2]; exact hu (Fin.mk_lt_mk.mpr hk')
    · have h1u : u ⟨k₁.val, by omega⟩ < t := (hq_iff ⟨k₁.val, by omega⟩).mp h1
      rw [hv_below k₁ h1]; by_cases h2e : k₂.val = q
      · rw [show k₂ = qIdx from Fin.ext h2e, hv_same]; exact h1u
      · rw [hv_above k₂ (by omega)]; exact h1u.trans (hgt_t k₂ (by omega))
    · omega
    · by_cases h1e : k₁.val = q
      · rw [show k₁ = qIdx from Fin.ext h1e, hv_same, hv_above k₂ (by omega)]
        exact hgt_t k₂ (by omega)
      · rw [hv_above k₁ (by omega), hv_above k₂ (by omega)]
        exact hu (Fin.mk_lt_mk.mpr (by omega))
  let C : Matrix (Fin (m - d + 1)) (Fin (m + 1 - d + 1)) ℝ := Matrix.of fun i j ↦
    if i.val + d < q then if j.val = i.val then 1 else 0
    else if q ≤ i.val then if j.val = i.val + 1 then 1 else 0
    else if j.val = i.val then
      (t - u ⟨i.val, by omega⟩) / (u ⟨i.val + d, by omega⟩ - u ⟨i.val, by omega⟩)
    else if j.val = i.val + 1 then
      (u ⟨i.val + d, by omega⟩ - t) / (u ⟨i.val + d, by omega⟩ - u ⟨i.val, by omega⟩)
    else 0
  have hC_nn : ∀ i j, 0 ≤ C i j := fun i j ↦ by
    dsimp only [C, Matrix.of_apply]
    by_cases h1 : i.val + d < q
    · rw [ite_eq_left h1]; split_ifs <;> norm_num
    · rw [ite_eq_right h1]; by_cases h2 : q ≤ i.val
      · rw [ite_eq_left h2]; split_ifs <;> norm_num
      · rw [ite_eq_right h2]
        have hiq : u ⟨i.val, by omega⟩ < t := (hq_iff ⟨i.val, by omega⟩).mp (by dsimp; omega)
        have hnot : ¬ (⟨i.val + d, by omega⟩ : Fin (m + 1)).val < q := by dsimp; omega
        have hidt : t < u ⟨i.val + d, by omega⟩ := lt_of_le_of_ne
          (not_lt.mp ((hq_iff ⟨i.val + d, by omega⟩).not.mp hnot)) (fun h ↦ ht ⟨_, h.symm⟩)
        have hid : u ⟨i.val, by omega⟩ < u ⟨i.val + d, by omega⟩ := hiq.trans hidt
        split_ifs
        · exact div_nonneg (sub_nonneg.mpr hiq.le) (sub_nonneg.mpr hid.le)
        · exact div_nonneg (sub_nonneg.mpr hidt.le) (sub_nonneg.mpr hid.le)
        · exact le_refl 0
  have hC_band : ∀ i j, C i j ≠ 0 → j.val = i.val ∨ j.val = i.val + 1 := fun i j h ↦ by
    dsimp only [C, Matrix.of_apply] at h; split_ifs at h with h1 h2 h3 h4 h5 h6
    all_goals first | exact Or.inl ‹_› | exact Or.inr ‹_› | exact False.elim (h rfl)
  refine ⟨v, C, hv_mono, Fin.range_insertNth qIdx t u,
    isTotallyNonnegRect_of_upperTwoBanded C hC_nn hC_band, fun f i ↦ ?_⟩
  by_cases h1 : i.val + d < q
  · rw [Finset.sum_eq_single ⟨i.val, by omega⟩]
    · simp only [C, Matrix.of_apply, ite_eq_left h1, ↓reduceIte, one_mul]
      congr 1; exact List.ofFn_inj.mpr (funext fun a ↦
        (hv_below ⟨i.val + a.val, by omega⟩ (by dsimp; omega)).symm)
    · intro j _ hj; simp [C, h1, Fin.val_ne_of_ne hj]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · by_cases h2 : q ≤ i.val
    · rw [Finset.sum_eq_single ⟨i.val + 1, by omega⟩]
      · simp only [C, Matrix.of_apply, ite_eq_right h1, ite_eq_left h2, ↓reduceIte, one_mul]
        congr 1; refine List.ofFn_inj.mpr (funext fun a ↦ ?_)
        rw [hv_above ⟨i.val + 1 + a.val, by omega⟩ (by dsimp; omega)]
        exact congrArg u (Fin.ext (by dsimp; omega))
      · intro j _ hj; simp [C, h1, h2, Fin.val_ne_of_ne hj]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · have hiq : i.val < q := by omega
      have hqd : q ≤ i.val + d := by omega
      obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      let i0 : Fin (m + 1 - (d' + 1) + 1) := ⟨i.val, by omega⟩
      let i1 : Fin (m + 1 - (d' + 1) + 1) := ⟨i.val + 1, by omega⟩
      have hsub_sum : ∑ j : Fin (m + 1 - (d' + 1) + 1), C i j *
            divDiffList (List.ofFn fun a : Fin (d' + 2) ↦ v ⟨j.val + a.val, by omega⟩) f =
          C i i0 * divDiffList (List.ofFn fun a : Fin (d' + 2) ↦ v ⟨i0.val + a.val, by omega⟩) f +
            C i i1 *
              divDiffList (List.ofFn fun a : Fin (d' + 2) ↦ v ⟨i1.val + a.val, by omega⟩) f := by
        rw [← Finset.sum_subset (Finset.subset_univ {i0, i1}), Finset.sum_pair
          (by intro h; have := congrArg Fin.val h; simp [i0, i1] at this)]
        intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [C, h1, h2, show j.val ≠ i.val from fun h ↦ hj.1 (Fin.ext h),
          show j.val ≠ i.val + 1 from fun h ↦ hj.2 (Fin.ext h)]
      rw [hsub_sum]
      simp only [C, Matrix.of_apply, ite_eq_right h1, ite_eq_right h2, i0, i1, ↓reduceIte,
        show i.val + 1 ≠ i.val by omega]
      let x := u ⟨i.val, by omega⟩; let y := u ⟨i.val + (d' + 1), by omega⟩
      let ys := List.ofFn fun a : Fin d' ↦ u ⟨i.val + 1 + a.val, by omega⟩
      let g₀ : Fin (d' + 1) → ℝ := fun a ↦ u ⟨i.val + a.val, by omega⟩
      let g₁ : Fin (d' + 1) → ℝ := fun a ↦ u ⟨i.val + 1 + a.val, by omega⟩
      have inj_u : ∀ {K s : ℕ} (hs : s + K ≤ m + 1),
          Function.Injective (fun a : Fin K ↦ u ⟨s + a.val, by omega⟩) := fun hs a b hab ↦
        Fin.ext (by have h := congrArg Fin.val (hu.injective hab); dsimp at h; omega)
      have inj_v : ∀ {K s : ℕ} (hs : s + K ≤ m + 2),
          Function.Injective (fun a : Fin K ↦ v ⟨s + a.val, by omega⟩) := fun hs a b hab ↦
        Fin.ext (by have h := congrArg Fin.val (hv_mono.injective hab); dsimp at h; omega)
      have hnd : (x :: y :: t :: ys).Nodup := by
        refine List.nodup_cons.mpr ⟨by simp only [List.mem_cons, not_or]; exact
          ⟨(hu (Fin.mk_lt_mk.mpr (by omega))).ne, fun h ↦ ht ⟨_, h⟩, fun h ↦ by
            obtain ⟨a, ha⟩ := List.mem_ofFn.mp h
            exact (hu (Fin.mk_lt_mk.mpr (show (⟨i.val, by omega⟩ : Fin (m + 1)) <
              ⟨i.val + 1 + a.val, by omega⟩ from Fin.mk_lt_mk.mpr (by omega)))).ne ha.symm⟩,
          List.nodup_cons.mpr ⟨by simp only [List.mem_cons, not_or]; exact
            ⟨fun h ↦ ht ⟨_, h⟩, fun h ↦ by
              obtain ⟨a, ha⟩ := List.mem_ofFn.mp h
              exact (hu (Fin.mk_lt_mk.mpr (show (⟨i.val + 1 + a.val, by omega⟩ : Fin (m + 1)) <
                ⟨i.val + (d' + 1), by omega⟩ from Fin.mk_lt_mk.mpr (by omega)))).ne ha⟩,
            List.nodup_cons.mpr ⟨fun h ↦ by obtain ⟨a, ha⟩ := List.mem_ofFn.mp h; exact ht ⟨_, ha⟩,
              List.nodup_ofFn.mpr (inj_u (by omega))⟩⟩⟩
      have hg₀ : List.ofFn g₀ = x :: ys := by
        rw [List.ofFn_succ]
        exact congrArg (x :: ·) (List.ofFn_inj.mpr (funext fun a ↦
          congrArg u (Fin.ext (by dsimp; omega))))
      have hg₁ : List.ofFn g₁ = ys ++ [y] := by
        rw [List.ofFn_succ', List.concat_eq_append]
        exact congrArg₂ (· ++ [·]) (List.ofFn_inj.mpr (funext fun _ ↦ rfl))
          (congrArg u (Fin.ext (by dsimp; omega)))
      have hu_eq : List.ofFn (fun a : Fin (d' + 2) ↦ u ⟨i.val + a.val, by omega⟩) =
          x :: (ys ++ [y]) := by
        rw [List.ofFn_succ, ← hg₁]
        exact congrArg (x :: ·) (List.ofFn_inj.mpr (funext fun a ↦
          congrArg u (Fin.ext (by dsimp [g₁]; omega))))
      let p₀ : Fin (d' + 2) := ⟨q - i.val, by omega⟩
      let p₁ : Fin (d' + 2) := ⟨q - (i.val + 1), by omega⟩
      have hv0_eq : (fun a : Fin (d' + 2) ↦ v ⟨i.val + a.val, by omega⟩) =
          Fin.insertNth p₀ t g₀ := by
        ext a; rcases lt_trichotomy a p₀ with hlt | rfl | hgt
        · have hlt' : a.val < q - i.val := hlt
          rw [insertNth_const_below hlt, hv_below ⟨i.val + a.val, by omega⟩ (by dsimp; omega)]
        · rw [Fin.insertNth_apply_same]
          simpa [p₀, Nat.add_sub_cancel' hiq.le, qIdx] using hv_same
        · have hgt' : q - i.val < a.val := hgt
          rw [insertNth_const_above hgt, hv_above ⟨i.val + a.val, by omega⟩ (by dsimp; omega)]
          exact congrArg u (Fin.ext (by dsimp; omega))
      have hv1_eq : (fun a : Fin (d' + 2) ↦ v ⟨i.val + 1 + a.val, by omega⟩) =
          Fin.insertNth p₁ t g₁ := by
        ext a; rcases lt_trichotomy a p₁ with hlt | rfl | hgt
        · have hlt' : a.val < q - (i.val + 1) := hlt
          rw [insertNth_const_below hlt, hv_below ⟨i.val + 1 + a.val, by omega⟩ (by dsimp; omega)]
        · rw [Fin.insertNth_apply_same]
          simpa [p₁, show i.val + 1 + (q - (i.val + 1)) = q by omega, qIdx] using hv_same
        · have hgt' : q - (i.val + 1) < a.val := hgt
          rw [insertNth_const_above hgt, hv_above ⟨i.val + 1 + a.val, by omega⟩ (by dsimp; omega)]
          exact congrArg u (Fin.ext (by dsimp; omega))
      have hperm_v0 : (List.ofFn fun a : Fin (d' + 2) ↦ v ⟨i.val + a.val, by omega⟩).Perm
          (x :: (ys ++ [t])) := by
        rw [hv0_eq]; refine (perm_ofFn_insertNth p₀ t g₀).trans ?_
        rw [hg₀]; exact (List.Perm.swap x t ys).trans
          (List.Perm.cons x (List.perm_append_singleton t ys).symm)
      have hperm_v1 : (List.ofFn fun a : Fin (d' + 2) ↦ v ⟨i.val + 1 + a.val, by omega⟩).Perm
          (t :: (ys ++ [y])) := by rw [hv1_eq, ← hg₁]; exact perm_ofFn_insertNth p₁ t g₁
      rw [hu_eq, divDiffList_perm (List.nodup_ofFn.mpr (inj_v (by omega))) hperm_v0 f,
        divDiffList_perm (List.nodup_ofFn.mpr (inj_v (by omega))) hperm_v1 f,
        boehm_divDiff_identity x y t ys f hnd]

end DividedDiffBoehm

end Papers.arxiv_2404_03500

