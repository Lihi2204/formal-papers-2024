module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Pan, Hao Chen, Hongwei Liu, Shengwei
   Liu, "Optimal Few-GHW Linear Codes and Their Subcode Support Weight Distributions",
   arXiv:2408.10005 (v1), https://arxiv.org/abs/2408.10005. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_10005/README.md.
-/

public import PaperLib.InformationTheory.Coding.MDSWeightDistribution
public import PaperLib.InformationTheory.Coding.ProjectiveHamming
public import PaperLib.InformationTheory.Coding.ReedSolomon
public import PaperLib.InformationTheory.Coding.SingletonBound
public import PaperLib.InformationTheory.GeneralizedHammingWeight.Hierarchy
public import PaperLib.InformationTheory.GeneralizedHammingWeight.SupportWeightDistribution
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import PaperLib.InformationTheory.Coding.GriesmerSums
import PaperLib.InformationTheory.Coding.ShortenedMDS
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Simplex Complement Codes of Generalized Reed–Solomon Codes

This module formalizes Section 5 of Xu Pan, Hao Chen, Hongwei Liu, and Shengwei Liu,
*Optimal Few-GHW Linear Codes and Their Subcode Support Weight Distributions* (arXiv:2408.10005v1):

1. **Simplex-complement GRS construction**: for a finite field `F` of order `q`, integers
   `3 ≤ k ≤ m ≤ q`, and `m` distinct evaluation points `γ : Fin m → F`, `rsPoint` embeds `Fin m`
   injectively into `Projectivization F (Fin k → F)`. Puncturing those `m` points produces
   `simplexComplementGRSGen` and the `[(q ^ k - 1) / (q - 1) - m, k]_q` code
   `simplexComplementGRSCode`.
2. **Repaired Theorem 5.1**:
   - Exact generalized Hamming weights `d_r(C) = (q ^ k - q ^ (k - r)) / (q - 1) - m` for
     `1 ≤ r ≤ k` (`generalizedHammingWeight_simplexComplementGRSCode`) and minimum distance
     `q ^ (k - 1) - m` (`hammingMinDist_simplexComplementGRSCode`).
   - Repaired `r`-subcode support weight distribution
     (`subcodeSupportWeightDist_simplexComplementGRSCode`), correcting `q ^ r` to `q ^ (k - r)`
     and the upper cutoff to `(q ^ k - q ^ (k - r)) / (q - 1) - m + k - r`.
   - Griesmer optimality for `m < q` (`isRGriesmerCode_simplexComplementGRSCode_of_lt`) and
     `2`-Griesmer, almost Griesmer, and distance optimality for `m = q`
     (`isRGriesmerCode_simplexComplementGRSCode_of_eq`).
   - Repaired weight distribution (`weightDistribution_simplexComplementGRSCode`), restoring
     `A_0(C) = 1` alongside the Huffman–Pless MDS alternating sum on
     `q ^ (k - 1) - m ≤ j ≤ q ^ (k - 1) + k - m - 1`.
3. **Repaired Corollary 5.2 and Example 5.3**:
   - Repaired `(k - 1)`-SSWD (`subcodeSupportWeightDist_simplexComplementGRSCode_finrank_sub_one`)
     with disjoint branches `j = n`, `j = n - 1`, and `j ∉ {n - 1, n}`.
   - Repaired `(k - 2)`-SSWD (`subcodeSupportWeightDist_simplexComplementGRSCode_finrank_sub_two`)
     with the true weight shift `(q ^ k - q ^ 2) / (q - 1) - m`.
   - Verification of Example 5.3 (`example53_C1_table4` for `C₁` and `example53_C2_table4` for
     `C₂`).

## Source correspondence

* `main.tex` (arXiv:2408.10005v1), Section 5:
  * Theorem `\label{chen}`(a)–(d) (repaired): `generalizedHammingWeight_simplexComplementGRSCode`,
    `subcodeSupportWeightDist_simplexComplementGRSCode`,
    `isRGriesmerCode_simplexComplementGRSCode_of_lt`,
    `isRGriesmerCode_simplexComplementGRSCode_of_eq`, `weightDistribution_simplexComplementGRSCode`.
  * Corollary `\label{rr3}`(a)–(b) (repaired):
    `subcodeSupportWeightDist_simplexComplementGRSCode_finrank_sub_one`,
    `subcodeSupportWeightDist_simplexComplementGRSCode_finrank_sub_two`.
  * Example `\label{ee132}`, Table `\label{t6}`: `example53_C1_table4`, `example53_C2_table4`.

## Formalization notes

* Theorem 5.1(b) (`\label{chen}`(b)) writes `q ^ r` instead of `q ^ (k - r)` and writes the
  third-branch cutoff as `... - m + k - 1 < j ≤ (q ^ k - 1) / (q - 1)` instead of `0` outside
  `[(q ^ k - q ^ (k - r)) / (q - 1) - m, (q ^ k - q ^ (k - r)) / (q - 1) - m + k - r]`.
* Theorem 5.1(d) (`\label{chen}`(d)) omits `A_0(C) = 1` from its `"otherwise A_j(C) = 0"` clause.
* Corollary 5.2(a) (`\label{rr3}`(a)) writes `0` for `1 ≤ j ≤ n - 1`, overlapping `j = n - 1`
  where `A_{n - 1}^{k - 1}(C) = n > 0` (and omitting `j = 0`).
* Corollary 5.2(b) (`\label{rr3}`(b)) writes weight shifts `q ^ (k - 2) * (q + 1) - m` in the
  statement and `q ^ (k - 2) * (q - 1) - m` in the proof instead of `(q ^ k - q ^ 2) / (q - 1) - m`.
-/

@[expose] public section

open Finset Function Matrix InformationTheory TauCeti

namespace Papers.arxiv_2408_10005

/-! ### Projective GRS columns, simplex-complement index, and generator matrix -/

section Construction

/-- Column vector `(a ^ (k - 1), a ^ (k - 2), ..., a, 1)` of length `k` over `F`. -/
def rsColumnVec (F : Type*) [Semiring F] (k : ℕ) (a : F) : Fin k → F := fun r ↦ a ^ (k - 1 - r.1)

/-- Definitional equation for `rsColumnVec`. -/
theorem rsColumnVec_def (F : Type*) [Semiring F] (k : ℕ) (a : F) :
    rsColumnVec F k a = fun r ↦ a ^ (k - 1 - r.1) := rfl

/-- Coordinate evaluation of `rsColumnVec F k a` at row `r : Fin k`. -/
@[simp, grind =]
theorem rsColumnVec_apply (F : Type*) [Semiring F] (k : ℕ) (a : F) (r : Fin k) :
    rsColumnVec F k a r = a ^ (k - 1 - r.1) := rfl

/-- Whenever `0 < k`, `rsColumnVec F k a` is nonzero since its last coordinate equals `1`. -/
theorem rsColumnVec_ne_zero {F : Type*} [Field F] {k : ℕ} (hk : 0 < k) (a : F) :
    rsColumnVec F k a ≠ 0 := by
  intro h; have hlast := congrFun h ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
  simp [rsColumnVec_apply] at hlast

/-- Projective point in `ℙ^{k - 1}(F)` represented by `rsColumnVec F k (γ i)`. -/
def rsPoint (F : Type*) [Field F] (k : ℕ) [NeZero k] {m : ℕ} (γ : Fin m → F) (i : Fin m) :
    Projectivization F (Fin k → F) :=
  Projectivization.mk F (rsColumnVec F k (γ i)) (rsColumnVec_ne_zero (NeZero.pos k) (γ i))

/-- Definitional equation for `rsPoint`. -/
theorem rsPoint_def (F : Type*) [Field F] (k : ℕ) [NeZero k] {m : ℕ} (γ : Fin m → F) (i : Fin m) :
    rsPoint F k γ i = Projectivization.mk F (rsColumnVec F k (γ i))
      (rsColumnVec_ne_zero (NeZero.pos k) (γ i)) := rfl

/-- For `2 ≤ k` and injective evaluation points `γ : Fin m → F`, the projective points
`rsPoint F k γ i` are pairwise distinct. -/
theorem rsPoint_injective {F : Type*} [Field F] {k m : ℕ} (hk : 2 ≤ k) {γ : Fin m → F}
    (hγ : Function.Injective γ) :
    let _ : NeZero k := ⟨by omega⟩
    Function.Injective (rsPoint F k γ) := by
  intro _ i j hij; rw [rsPoint_def, rsPoint_def, Projectivization.mk_eq_mk_iff] at hij
  obtain ⟨c, hc⟩ := hij
  have hc1 : (c : F) = 1 := by simpa [Units.smul_def] using congrFun hc ⟨k - 1, by omega⟩
  have hpen := congrFun hc ⟨k - 2, by omega⟩
  simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, rsColumnVec_apply,
    show k - 1 - (k - 2) = 1 by omega, pow_one, hc1, one_mul] at hpen
  exact hγ hpen.symm

/-- Line representatives on `Projectivization F (Fin k → F)` agreeing with `rsColumnVec F k (γ i)`
on the image of `rsPoint F k γ`. -/
noncomputable def simplexComplRep (F : Type*) [Field F] (k : ℕ) [NeZero k] {m : ℕ}
    (γ : Fin m → F) (q : Projectivization F (Fin k → F)) : Fin k → F :=
  let _ := Classical.propDecidable
  if h : ∃ i : Fin m, rsPoint F k γ i = q then rsColumnVec F k (γ (Classical.choose h)) else q.rep

/-- Definitional equation for `simplexComplRep`. -/
theorem simplexComplRep_def (F : Type*) [Field F] (k : ℕ) [NeZero k] {m : ℕ}
    (γ : Fin m → F) (q : Projectivization F (Fin k → F)) :
    simplexComplRep F k γ q =
      let _ := Classical.propDecidable
      if h : ∃ i : Fin m, rsPoint F k γ i = q then
        rsColumnVec F k (γ (Classical.choose h))
      else q.rep := rfl

/-- Every representative `simplexComplRep F k γ q` is nonzero. -/
theorem simplexComplRep_ne_zero (F : Type*) [Field F] (k : ℕ) [NeZero k] {m : ℕ}
    (γ : Fin m → F) (q : Projectivization F (Fin k → F)) : simplexComplRep F k γ q ≠ 0 := by
  classical
  rw [simplexComplRep_def]; split_ifs
  · exact rsColumnVec_ne_zero (NeZero.pos k) _
  · exact q.rep_ne_zero

/-- Projectivizing `simplexComplRep F k γ q` recovers `q`. -/
@[simp]
theorem mk_simplexComplRep (F : Type*) [Field F] (k : ℕ) [NeZero k] {m : ℕ}
    (γ : Fin m → F) (q : Projectivization F (Fin k → F)) :
    Projectivization.mk F (simplexComplRep F k γ q) (simplexComplRep_ne_zero F k γ q) = q := by
  classical
  simp_rw [simplexComplRep_def]; split_ifs with h
  · exact Classical.choose_spec h
  · exact q.mk_rep

/-- On `rsPoint F k γ i` (`2 ≤ k`, `γ` injective), `simplexComplRep` equals
`rsColumnVec F k (γ i)`. -/
@[simp]
theorem simplexComplRep_rsPoint {F : Type*} [Field F] {k m : ℕ} (hk : 2 ≤ k)
    {γ : Fin m → F} (hγ : Function.Injective γ) (i : Fin m) :
    let _ : NeZero k := ⟨by omega⟩
    simplexComplRep F k γ (rsPoint F k γ i) = rsColumnVec F k (γ i) := by
  classical
  intro _; have h : ∃ j : Fin m, rsPoint F k γ j = rsPoint F k γ i := ⟨i, rfl⟩
  rw [simplexComplRep_def, dite_eq_left h, rsPoint_injective hk hγ (Classical.choose_spec h)]

/-- Coordinate index type for the simplex complement code of a GRS code: projective points of
`ℙ^{k - 1}(F)` outside the image of `rsPoint F k γ`. -/
def SimplexComplementGRSIdx (F : Type*) [Field F] (k : ℕ) [NeZero k] {m : ℕ}
    (γ : Fin m → F) : Type _ :=
  {q : Projectivization F (Fin k → F) // q ∉ Set.range (rsPoint F k γ)}

/-- Definitional equation for `SimplexComplementGRSIdx`. -/
theorem SimplexComplementGRSIdx_def (F : Type*) [Field F] (k : ℕ) [NeZero k] {m : ℕ}
    (γ : Fin m → F) :
    SimplexComplementGRSIdx F k γ =
      {q : Projectivization F (Fin k → F) // q ∉ Set.range (rsPoint F k γ)} := rfl

/-- `SimplexComplementGRSIdx F k γ` is finite over any finite field `F`. -/
noncomputable instance instFintypeSimplexComplementGRSIdx
    {F : Type*} [Field F] [Fintype F] (k : ℕ) [NeZero k] {m : ℕ} (γ : Fin m → F) :
    Fintype (SimplexComplementGRSIdx F k γ) :=
  @Fintype.ofFinite _ (@Subtype.finite _ (@Projectivization.finite_of_finite F (Fin k → F) _ _ _
    (Module.finite_of_finite F)) _)

/-- The `k × m` evaluation matrix `G(γ₁, ..., γₘ)` with columns `rsColumnVec F k (γ i)`. -/
def grsEvalMatrix (F : Type*) [Semiring F] (k : ℕ) {m : ℕ} (γ : Fin m → F) :
    Matrix (Fin k) (Fin m) F := Matrix.of fun r i ↦ rsColumnVec F k (γ i) r

/-- Definitional equation for `grsEvalMatrix`. -/
theorem grsEvalMatrix_def (F : Type*) [Semiring F] (k : ℕ) {m : ℕ} (γ : Fin m → F) :
    grsEvalMatrix F k γ = Matrix.of fun r i ↦ rsColumnVec F k (γ i) r := rfl

/-- Entry evaluation of `grsEvalMatrix F k γ`. -/
@[simp, grind =]
theorem grsEvalMatrix_apply (F : Type*) [Semiring F] (k : ℕ) {m : ℕ} (γ : Fin m → F)
    (r : Fin k) (i : Fin m) : grsEvalMatrix F k γ r i = γ i ^ (k - 1 - r.1) := rfl

private def revEquiv (k : ℕ) : Fin k ≃ Fin k := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩

/-- The row space `(grsEvalMatrix F k γ).generatedBy` equals `reedSolomonCode γ k`. -/
@[simp]
theorem generatedBy_grsEvalMatrix (F : Type*) [Field F] (k : ℕ) {m : ℕ} (γ : Fin m → F) :
    (grsEvalMatrix F k γ).generatedBy = reedSolomonCode γ k := by
  rw [reedSolomonCode_def, ← generatedBy_grsVandermonde γ 1 k]
  ext x; rw [Matrix.mem_generatedBy_iff, Matrix.mem_generatedBy_iff]
  constructor <;> rintro ⟨a, rfl⟩ <;> refine ⟨a ∘ Fin.rev, funext fun i ↦ ?_⟩ <;>
    refine Fintype.sum_equiv (revEquiv k) _ _ fun r ↦ ?_ <;> have hr : r.1 < k := r.2
  · simp only [revEquiv, Equiv.coe_fn_mk, Fin.val_rev, grsEvalMatrix_apply,
      grsVandermonde_apply, Pi.one_apply, Units.val_one, one_mul, Function.comp_apply]
    rw [show k - 1 - (k - (r.1 + 1)) = r.1 by omega]
  · simp only [revEquiv, Equiv.coe_fn_mk, Fin.val_rev, grsEvalMatrix_apply,
      grsVandermonde_apply, Pi.one_apply, Units.val_one, one_mul, Function.comp_apply]
    rw [show k - (r.1 + 1) = k - 1 - r.1 by omega]

/-- When `k ≤ m` and `γ : Fin m → F` is injective, `(grsEvalMatrix F k γ).vecMulLinear` is
injective. -/
theorem injective_vecMulLinear_grsEvalMatrix {F : Type*} [Field F] {k m : ℕ}
    (hkm : k ≤ m) {γ : Fin m → F} (hγ : Function.Injective γ) :
    Function.Injective (grsEvalMatrix F k γ).vecMulLinear := by
  have hli := linearIndependent_row_grsVandermonde hγ 1 (by simpa using hkm)
  rw [injective_iff_map_eq_zero]; intro a ha
  have ha' : ∑ r : Fin k, a (Fin.rev r) • (grsVandermonde γ 1 k).row r = 0 := by
    ext i; have hi := congrFun ha i
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul_apply, dotProduct, Pi.zero_apply] at hi
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul, Pi.zero_apply]
    rw [← hi]; refine Fintype.sum_equiv (revEquiv k) _ _ fun r ↦ ?_; have hr : r.1 < k := r.2
    simp only [revEquiv, Equiv.coe_fn_mk, Matrix.col_apply, grsEvalMatrix_apply,
      grsVandermonde_apply, Fin.val_rev, Pi.one_apply, Units.val_one, one_mul]
    rw [show k - 1 - (k - (r.1 + 1)) = r.1 by omega]
  have hzero := Fintype.linearIndependent_iff.mp hli (a ∘ Fin.rev) ha'
  ext r; simpa using hzero (Fin.rev r)

/-- Generator matrix `S_{q,k} \ G(γ₁, ..., γₘ)` of the simplex complement GRS code. -/
noncomputable def simplexComplementGRSGen (F : Type*) [Field F] (k : ℕ) [NeZero k] {m : ℕ}
    (γ : Fin m → F) : Matrix (Fin k) (SimplexComplementGRSIdx F k γ) F :=
  Matrix.of fun r q ↦ simplexComplRep F k γ q.1 r

/-- Definitional equation for `simplexComplementGRSGen`. -/
theorem simplexComplementGRSGen_def (F : Type*) [Field F] (k : ℕ) [NeZero k] {m : ℕ}
    (γ : Fin m → F) :
    simplexComplementGRSGen F k γ = Matrix.of fun r q ↦ simplexComplRep F k γ q.1 r := rfl

/-- Entry evaluation of `simplexComplementGRSGen F k γ`. -/
@[simp, grind =]
theorem simplexComplementGRSGen_apply (F : Type*) [Field F] (k : ℕ) [NeZero k] {m : ℕ}
    (γ : Fin m → F) (r : Fin k) (q : SimplexComplementGRSIdx F k γ) :
    simplexComplementGRSGen F k γ r q = simplexComplRep F k γ q.1 r := rfl

/-- The simplex complement GRS code generated by `simplexComplementGRSGen F k γ`. -/
noncomputable def simplexComplementGRSCode (F : Type*) [Field F] (k : ℕ) [NeZero k] {m : ℕ}
    (γ : Fin m → F) : LinearCode F (SimplexComplementGRSIdx F k γ) :=
  (simplexComplementGRSGen F k γ).generatedBy

/-- Definitional equation for `simplexComplementGRSCode`. -/
theorem simplexComplementGRSCode_def (F : Type*) [Field F] (k : ℕ) [NeZero k] {m : ℕ}
    (γ : Fin m → F) :
    simplexComplementGRSCode F k γ = (simplexComplementGRSGen F k γ).generatedBy := rfl

/-- Cardinality of `SimplexComplementGRSIdx F k γ` expressed as the geometric sum
`∑ i ∈ Finset.range k, |F| ^ i - m`. -/
theorem card_simplexComplementGRSIdx_eq_sum_range {F : Type*} [Field F] [Fintype F]
    {k m : ℕ} (hk : 2 ≤ k) {γ : Fin m → F} (hγ : Function.Injective γ) :
    let _ : NeZero k := ⟨by omega⟩
    Fintype.card (SimplexComplementGRSIdx F k γ) =
      ∑ i ∈ Finset.range k, Fintype.card F ^ i - m := by
  intro _
  have hcard_proj : Nat.card (Projectivization F (Fin k → F)) =
      ∑ i ∈ Finset.range k, Fintype.card F ^ i := by
    rw [Projectivization.card_of_finrank F (Fin k → F) (Module.finrank_fin_fun F),
      Nat.card_eq_fintype_card]
  have hcard_range : (Set.range (rsPoint F k γ)).ncard = m := by
    rw [← Set.image_univ, Set.ncard_image_of_injective Set.univ (rsPoint_injective hk hγ),
      Set.ncard_univ, Nat.card_fin]
  have hadd := Set.ncard_add_ncard_compl (Set.range (rsPoint F k γ))
  rw [hcard_proj, hcard_range] at hadd
  have hcompl : (Set.range (rsPoint F k γ))ᶜ.ncard =
      Fintype.card (SimplexComplementGRSIdx F k γ) := by
    rw [Fintype.card_eq_nat_card, ← Nat.card_coe_set_eq]; rfl
  omega

/-- Cardinality `(|F| ^ k - 1) / (|F| - 1) - m` of `SimplexComplementGRSIdx F k γ`. -/
theorem card_simplexComplementGRSIdx {F : Type*} [Field F] [Fintype F]
    {k m : ℕ} (hk : 2 ≤ k) {γ : Fin m → F} (hγ : Function.Injective γ) :
    let _ : NeZero k := ⟨by omega⟩
    Fintype.card (SimplexComplementGRSIdx F k γ) =
      (Fintype.card F ^ k - 1) / (Fintype.card F - 1) - m := by
  intro _
  rw [card_simplexComplementGRSIdx_eq_sum_range hk hγ, ← qBinom_one_right,
    ← qBinom_one_right_mul_sub_one (Fintype.card F) k,
    Nat.mul_div_cancel _ (by have := Fintype.one_lt_card (α := F); omega)]

end Construction

/-! ### Support complementation across projective space and code parameters -/

section SupportComplementation

/-- Quotient identity `(q ^ k - q ^ (k - r)) / (q - 1) = q ^ (k - r) * qBinom q r 1` for
`2 ≤ q` and `r ≤ k`. -/
lemma div_sub_one_eq_pow_mul_qBinom_one {q k r : ℕ} (hq : 2 ≤ q) (hrk : r ≤ k) :
    (q ^ k - q ^ (k - r)) / (q - 1) = q ^ (k - r) * qBinom q r 1 := by
  have hpow : q ^ k - q ^ (k - r) = q ^ (k - r) * qBinom q r 1 * (q - 1) := by
    rw [mul_assoc, qBinom_one_right_mul_sub_one, Nat.mul_sub_left_distrib, mul_one, ← pow_add,
      Nat.sub_add_cancel hrk]
  rw [hpow, Nat.mul_div_cancel _ (by omega)]

/-- Interval sum identity `(q ^ k - q ^ (k - r)) / (q - 1) = ∑ a ∈ Ico (k - r) k, q ^ a` for
`2 ≤ q` and `r ≤ k`. -/
lemma div_sub_one_eq_sum_Ico {q k r : ℕ} (hq : 2 ≤ q) (hrk : r ≤ k) :
    (q ^ k - q ^ (k - r)) / (q - 1) = ∑ a ∈ Finset.Ico (k - r) k, q ^ a := by
  rw [div_sub_one_eq_pow_mul_qBinom_one hq hrk, qBinom_one_right, Finset.sum_Ico_eq_sum_range,
    Nat.sub_sub_self hrk, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ (pow_add q (k - r) b).symm

/-- Strict lower bound `m < (q ^ k - q ^ (k - r)) / (q - 1)` for `3 ≤ k ≤ m ≤ q` and
`1 ≤ r ≤ k`. -/
lemma lt_div_sub_one_of_le {q k m r : ℕ} (hk : 3 ≤ k) (hkm : k ≤ m) (hmq : m ≤ q)
    (hr1 : 1 ≤ r) (hrk : r ≤ k) : m < (q ^ k - q ^ (k - r)) / (q - 1) := by
  have hq : 3 ≤ q := by omega
  rw [div_sub_one_eq_pow_mul_qBinom_one (by omega) hrk, qBinom_one_right]
  rcases eq_or_lt_of_le hrk with rfl | hr_lt
  · rw [Nat.sub_self, pow_zero, one_mul]
    have hle := Finset.sum_le_sum_of_subset (f := fun a ↦ q ^ a) (Finset.range_mono hk)
    have hsum3 : ∑ a ∈ Finset.range 3, q ^ a = 1 + q + q ^ 2 := by
      simp [Finset.sum_range_succ, add_assoc]
    have hq2 : 9 ≤ q ^ 2 := by nlinarith
    omega
  · rcases eq_or_lt_of_le (by omega : 1 ≤ k - r) with hkr1 | hkr_gt
    · have hle := Finset.sum_le_sum_of_subset (f := fun a ↦ q ^ a)
        (Finset.range_mono (by omega : 2 ≤ r))
      have hsum2 : ∑ a ∈ Finset.range 2, q ^ a = 1 + q := by simp [Finset.sum_range_succ]
      rw [← hkr1, pow_one]; nlinarith
    · have hpos : 1 ≤ ∑ a ∈ Finset.range r, q ^ a := by
        simpa using Finset.single_le_sum (f := fun a ↦ q ^ a) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_range.mpr hr1)
      have hpow : q ^ 2 ≤ q ^ (k - r) := Nat.pow_le_pow_right (by omega) hkr_gt
      nlinarith

private noncomputable def projectiveRepMatrix (F : Type*) [Field F] (k : ℕ) [NeZero k] {m : ℕ}
    (γ : Fin m → F) : Matrix (Fin k) (Projectivization F (Fin k → F)) F :=
  Matrix.of fun r q ↦ simplexComplRep F k γ q r

private lemma colMemSubspaceCount_projectiveRepMatrix
    {F : Type*} [Field F] [Fintype F] (k : ℕ) [NeZero k] {m : ℕ} (γ : Fin m → F)
    (W : Submodule F (Fin k → F)) :
    colMemSubspaceCount (projectiveRepMatrix F k γ) W =
      ∑ i ∈ Finset.range (Module.finrank F W), Fintype.card F ^ i := by
  classical
  have : Finite (Fin k → F) := Module.finite_of_finite F
  have : Fintype (Projectivization F (Fin k → F)) := Fintype.ofFinite _
  let ιW := Projectivization.map W.subtype W.subtype_injective
  have hιW_inj : Function.Injective ιW :=
    Projectivization.map_injective W.subtype W.subtype_injective
  have : Finite (Projectivization F W) := Finite.of_injective ιW hιW_inj
  have : Fintype (Projectivization F W) := Fintype.ofFinite _
  have himg : Finset.univ.image ιW = Finset.univ.filter
      (fun q : Projectivization F (Fin k → F) ↦ (projectiveRepMatrix F k γ).col q ∈ W) := by
    ext q; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨p, rfl⟩; induction p using Projectivization.ind with | h w hw =>
      dsimp only [ιW]; rw [Projectivization.map_mk]
      have hrep_eq : Projectivization.mk F (simplexComplRep F k γ
          (Projectivization.mk F (W.subtype w) (by simpa using hw)))
          (simplexComplRep_ne_zero F k γ _) =
          Projectivization.mk F (W.subtype w) (by simpa using hw) := mk_simplexComplRep F k γ _
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).mp hrep_eq
      have hcol : (projectiveRepMatrix F k γ).col
          (Projectivization.mk F (W.subtype w) (by simpa using hw)) = (a : F) • w.1 := ha.symm
      rw [hcol]; exact W.smul_mem (a : F) w.2
    · intro hq
      have hne : (⟨simplexComplRep F k γ q, hq⟩ : W) ≠ 0 :=
        fun h0 ↦ simplexComplRep_ne_zero F k γ q (congrArg Subtype.val h0)
      exact ⟨Projectivization.mk F ⟨simplexComplRep F k γ q, hq⟩ hne,
        by simp [ιW, Projectivization.map_mk]⟩
  rw [colMemSubspaceCount_eq_card_filter, ← himg, Finset.card_image_of_injective _ hιW_inj,
    Finset.card_univ, Fintype.card_eq_nat_card, Projectivization.card_of_finrank F W rfl,
    Nat.card_eq_fintype_card]

private lemma ncard_subcodeSupport_add_eq
    {F : Type*} [Field F] [Fintype F] {k m : ℕ} [NeZero k] (hk : 2 ≤ k)
    {γ : Fin m → F} (hγ : Function.Injective γ) (V : Submodule F (Fin k → F)) :
    (subcodeSupport (V.map (simplexComplementGRSGen F k γ).vecMulLinear)).ncard +
      (subcodeSupport (V.map (grsEvalMatrix F k γ).vecMulLinear)).ncard =
      (Fintype.card F ^ k - Fintype.card F ^ (k - Module.finrank F V)) /
        (Fintype.card F - 1) := by
  classical
  have : Finite (Fin k → F) := Module.finite_of_finite F
  have : Fintype (Projectivization F (Fin k → F)) := Fintype.ofFinite _
  let S := projectiveRepMatrix F k γ
  let P : Set (Projectivization F (Fin k → F)) := Set.range (rsPoint F k γ)
  let W := Submodule.euclideanDual V
  have hcol_add := colMemSubspaceCount_submatrix_subtype_add_compl S P W
  let eP : Fin m ≃ ↥P := Equiv.ofInjective (rsPoint F k γ) (rsPoint_injective hk hγ)
  have hsubP : S.submatrix id (Subtype.val : ↥P → Projectivization F (Fin k → F)) =
      (grsEvalMatrix F k γ).submatrix id eP.symm := by
    ext r q; obtain ⟨i, hi⟩ := q.2
    have hsymm : eP.symm q = i := eP.symm_apply_eq.mpr (Subtype.ext hi.symm)
    simp only [S, projectiveRepMatrix, Matrix.submatrix_apply, id_eq, Matrix.of_apply,
      grsEvalMatrix_apply, hsymm, ← hi]
    exact congrFun (simplexComplRep_rsPoint hk hγ i) r
  have hcolP : colMemSubspaceCount
      (S.submatrix id (Subtype.val : ↥P → Projectivization F (Fin k → F))) W =
      colMemSubspaceCount (grsEvalMatrix F k γ) W := by
    rw [hsubP, colMemSubspaceCount_submatrix_equiv]
  have hcolC : colMemSubspaceCount
      (S.submatrix id (Subtype.val : ↥Pᶜ → Projectivization F (Fin k → F))) W =
      colMemSubspaceCount (simplexComplementGRSGen F k γ) W := rfl
  change colMemSubspaceCount
      (S.submatrix id (Subtype.val : ↥P → Projectivization F (Fin k → F))) W +
      colMemSubspaceCount
        (S.submatrix id (Subtype.val : ↥Pᶜ → Projectivization F (Fin k → F))) W =
      colMemSubspaceCount S W at hcol_add
  rw [hcolP, hcolC] at hcol_add
  have hcard_split : Fintype.card (Projectivization F (Fin k → F)) =
      m + Fintype.card (SimplexComplementGRSIdx F k γ) := by
    have h1 : Fintype.card {x // x ∈ P} = m := by rw [← Fintype.card_congr eP, Fintype.card_fin]
    have h2 := Fintype.card_subtype_compl (fun q ↦ q ∈ P)
    have hleP : Fintype.card {x // x ∈ P} ≤ Fintype.card (Projectivization F (Fin k → F)) :=
      Fintype.card_subtype_le _
    have h3 : Fintype.card (SimplexComplementGRSIdx F k γ) = Fintype.card {x // x ∉ P} :=
      Fintype.card_congr (Equiv.refl _)
    omega
  have hle1 : colMemSubspaceCount (grsEvalMatrix F k γ) W ≤ m := by
    simpa using colMemSubspaceCount_le_card (grsEvalMatrix F k γ) W
  have hle2 : colMemSubspaceCount (simplexComplementGRSGen F k γ) W ≤
      Fintype.card (SimplexComplementGRSIdx F k γ) :=
    colMemSubspaceCount_le_card (simplexComplementGRSGen F k γ) W
  have hleS : colMemSubspaceCount S W ≤ Fintype.card (Projectivization F (Fin k → F)) :=
    colMemSubspaceCount_le_card S W
  have hcard_proj : Fintype.card (Projectivization F (Fin k → F)) =
      ∑ i ∈ Finset.range k, Fintype.card F ^ i := by
    rw [Fintype.card_eq_nat_card,
      Projectivization.card_of_finrank F (Fin k → F) (Module.finrank_fin_fun F),
      Nat.card_eq_fintype_card]
  have hdual : Module.finrank F W = k - Module.finrank F V := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual V
    rw [Fintype.card_fin] at hsum
    dsimp only [W]
    omega
  have hV_le : Module.finrank F V ≤ k := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le V
  have hS_sub : Fintype.card (Projectivization F (Fin k → F)) - colMemSubspaceCount S W =
      (Fintype.card F ^ k - Fintype.card F ^ (k - Module.finrank F V)) /
        (Fintype.card F - 1) := by
    rw [hcard_proj, colMemSubspaceCount_projectiveRepMatrix, hdual,
      div_sub_one_eq_sum_Ico Fintype.one_lt_card hV_le]
    exact Nat.sub_eq_of_eq_add
      ((Finset.sum_range_add_sum_Ico (fun a ↦ Fintype.card F ^ a)
        (by omega : k - Module.finrank F V ≤ k)).symm.trans (add_comm _ _))
  rw [ncard_subcodeSupport_map_vecMulLinear, ncard_subcodeSupport_map_vecMulLinear,
    Fintype.card_fin]
  have h1 : Fintype.card (SimplexComplementGRSIdx F k γ) -
      colMemSubspaceCount (simplexComplementGRSGen F k γ) W +
      (m - colMemSubspaceCount (grsEvalMatrix F k γ) W) =
      Fintype.card (Projectivization F (Fin k → F)) - colMemSubspaceCount S W := by
    omega
  exact h1.trans hS_sub

/-- When `3 ≤ k ≤ m ≤ |F|` and `γ : Fin m → F` is injective, the linear map
`(simplexComplementGRSGen F k γ).vecMulLinear` is injective. -/
theorem injective_vecMulLinear_simplexComplementGRSGen
    {F : Type*} [Field F] [Fintype F] {k m : ℕ}
    (hk : 3 ≤ k) (hkm : k ≤ m) (hmq : m ≤ Fintype.card F)
    {γ : Fin m → F} (hγ : Function.Injective γ) :
    let _ : NeZero k := ⟨by omega⟩
    Function.Injective (simplexComplementGRSGen F k γ).vecMulLinear := by
  intro _; rw [injective_iff_map_eq_zero]; intro y hy; by_contra hy0
  let V : Submodule F (Fin k → F) := Submodule.span F ({y} : Set (Fin k → F))
  have hVdim : Module.finrank F V = 1 := finrank_span_singleton hy0
  have hmap_bot : V.map (simplexComplementGRSGen F k γ).vecMulLinear = ⊥ := by
    rw [Submodule.map_span, Set.image_singleton]
    have h0 : ((simplexComplementGRSGen F k γ).vecMulLinear : (Fin k → F) →
        (SimplexComplementGRSIdx F k γ → F)) y = 0 := hy
    rw [h0, Set.singleton_zero, Submodule.span_zero]
  have hadd := ncard_subcodeSupport_add_eq (by omega : 2 ≤ k) hγ V
  rw [hmap_bot, subcodeSupport_bot, Set.ncard_empty, zero_add, hVdim] at hadd
  have hle : (subcodeSupport (V.map (grsEvalMatrix F k γ).vecMulLinear)).ncard ≤ m := by
    simpa using ncard_subcodeSupport_le_card (V.map (grsEvalMatrix F k γ).vecMulLinear)
  have hlt := lt_div_sub_one_of_le hk hkm hmq le_rfl (by omega : 1 ≤ k)
  omega

/-- The simplex complement GRS code has exact dimension `k`. -/
@[simp]
theorem finrank_simplexComplementGRSCode
    {F : Type*} [Field F] [Fintype F] {k m : ℕ}
    (hk : 3 ≤ k) (hkm : k ≤ m) (hmq : m ≤ Fintype.card F)
    {γ : Fin m → F} (hγ : Function.Injective γ) :
    let _ : NeZero k := ⟨by omega⟩
    Module.finrank F (simplexComplementGRSCode F k γ) = k := by
  intro _
  have hinj := injective_vecMulLinear_simplexComplementGRSGen hk hkm hmq hγ
  have hrange : LinearMap.range (simplexComplementGRSGen F k γ).vecMulLinear =
      simplexComplementGRSCode F k γ := by
    rw [simplexComplementGRSCode_def, Matrix.generatedBy_def]
  let e : (Fin k → F) ≃ₗ[F] simplexComplementGRSCode F k γ :=
    (LinearEquiv.ofInjective (simplexComplementGRSGen F k γ).vecMulLinear hinj).trans
      (LinearEquiv.ofEq _ _ hrange)
  rw [← e.finrank_eq, Module.finrank_fin_fun]

/-- The simplex complement GRS code is nonzero (`≠ ⊥`). -/
theorem simplexComplementGRSCode_ne_bot
    {F : Type*} [Field F] [Fintype F] {k m : ℕ}
    (hk : 3 ≤ k) (hkm : k ≤ m) (hmq : m ≤ Fintype.card F)
    {γ : Fin m → F} (hγ : Function.Injective γ) :
    let _ : NeZero k := ⟨by omega⟩
    simplexComplementGRSCode F k γ ≠ ⊥ := by
  intro _ hbot
  have hdim := finrank_simplexComplementGRSCode hk hkm hmq hγ
  dsimp only at hdim; rw [hbot, finrank_bot] at hdim; omega

/-- Canonical linear isomorphism between `simplexComplementGRSCode F k γ` and
`reedSolomonCode γ k`, matching `(simplexComplementGRSGen F k γ).vecMulLinear y` with
`(grsEvalMatrix F k γ).vecMulLinear y`. -/
noncomputable def simplexComplementGRSEquiv
    {F : Type*} [Field F] [Fintype F] {k m : ℕ} [NeZero k]
    (hk : 3 ≤ k) (hkm : k ≤ m) (hmq : m ≤ Fintype.card F)
    {γ : Fin m → F} (hγ : Function.Injective γ) :
    simplexComplementGRSCode F k γ ≃ₗ[F] reedSolomonCode γ k :=
  let eC : (Fin k → F) ≃ₗ[F] simplexComplementGRSCode F k γ :=
    (LinearEquiv.ofInjective (simplexComplementGRSGen F k γ).vecMulLinear
      (injective_vecMulLinear_simplexComplementGRSGen hk hkm hmq hγ)).trans
      (LinearEquiv.ofEq _ _ (by rw [simplexComplementGRSCode_def, Matrix.generatedBy_def]))
  let eRS : (Fin k → F) ≃ₗ[F] reedSolomonCode γ k :=
    (LinearEquiv.ofInjective (grsEvalMatrix F k γ).vecMulLinear
      (injective_vecMulLinear_grsEvalMatrix hkm hγ)).trans
      (LinearEquiv.ofEq _ _ (by rw [← Matrix.generatedBy_def, generatedBy_grsEvalMatrix]))
  eC.symm.trans eRS

private noncomputable def subcodeEquiv
    {F : Type*} [Field F] [Fintype F] {k m : ℕ} [NeZero k]
    (hk : 3 ≤ k) (hkm : k ≤ m) (hmq : m ≤ Fintype.card F)
    {γ : Fin m → F} (hγ : Function.Injective γ) :
    {U : LinearCode F (SimplexComplementGRSIdx F k γ) // U ≤ simplexComplementGRSCode F k γ} ≃
      {tildeU : LinearCode F (Fin m) // tildeU ≤ reedSolomonCode γ k} :=
  let C := simplexComplementGRSCode F k γ
  let tildeC := reedSolomonCode γ k
  let equiv := simplexComplementGRSEquiv hk hkm hmq hγ
  let φ : C →ₗ[F] (Fin m → F) := tildeC.subtype.comp equiv.toLinearMap
  let ψ : tildeC →ₗ[F] (SimplexComplementGRSIdx F k γ → F) :=
    C.subtype.comp equiv.symm.toLinearMap
  { toFun := fun U ↦ ⟨(U.1.comap C.subtype).map φ, by rintro _ ⟨x, _, rfl⟩; exact (equiv x).2⟩
    invFun := fun tildeU ↦ ⟨(tildeU.1.comap tildeC.subtype).map ψ,
      by rintro _ ⟨x, _, rfl⟩; exact (equiv.symm x).2⟩
    left_inv := fun U ↦ Subtype.ext (by
      ext x; simp only [φ, ψ, Submodule.mem_map, Submodule.mem_comap, LinearMap.comp_apply,
        Submodule.coe_subtype, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨w, ⟨⟨u, huC⟩, huU, hwu⟩, rfl⟩
        have hw : equiv ⟨u, huC⟩ = w := Subtype.ext hwu
        rw [← hw, equiv.symm_apply_apply]; exact huU
      · intro hxU
        exact ⟨equiv ⟨x, U.2 hxU⟩, ⟨⟨x, U.2 hxU⟩, hxU, rfl⟩,
          congrArg Subtype.val (equiv.symm_apply_apply ⟨x, U.2 hxU⟩)⟩)
    right_inv := fun tildeU ↦ Subtype.ext (by
      ext x; simp only [φ, ψ, Submodule.mem_map, Submodule.mem_comap, LinearMap.comp_apply,
        Submodule.coe_subtype, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨w, ⟨⟨t, htC⟩, htU, hwt⟩, rfl⟩
        have hw : equiv.symm ⟨t, htC⟩ = w := Subtype.ext hwt
        rw [← hw, equiv.apply_symm_apply]; exact htU
      · intro hxU
        exact ⟨equiv.symm ⟨x, tildeU.2 hxU⟩, ⟨⟨x, tildeU.2 hxU⟩, hxU, rfl⟩,
          congrArg Subtype.val (equiv.apply_symm_apply ⟨x, tildeU.2 hxU⟩)⟩) }

private lemma finrank_and_ncard_subcodeEquiv
    {F : Type*} [Field F] [Fintype F] {k m : ℕ} [NeZero k]
    (hk : 3 ≤ k) (hkm : k ≤ m) (hmq : m ≤ Fintype.card F)
    {γ : Fin m → F} (hγ : Function.Injective γ)
    (U : {U : LinearCode F (SimplexComplementGRSIdx F k γ) //
      U ≤ simplexComplementGRSCode F k γ}) :
    let tildeU := (subcodeEquiv hk hkm hmq hγ U).1
    Module.finrank F tildeU = Module.finrank F U.1 ∧
      (subcodeSupport U.1).ncard + (subcodeSupport tildeU).ncard =
        (Fintype.card F ^ k - Fintype.card F ^ (k - Module.finrank F U.1)) /
          (Fintype.card F - 1) := by
  intro tildeU
  have hinjC := injective_vecMulLinear_simplexComplementGRSGen hk hkm hmq hγ
  have hinjRS := injective_vecMulLinear_grsEvalMatrix hkm hγ
  have hUC' : U.1 ≤ LinearMap.range (simplexComplementGRSGen F k γ).vecMulLinear := by
    have h2 := U.2; rwa [← Matrix.generatedBy_def, ← simplexComplementGRSCode_def]
  let V : Submodule F (Fin k → F) := U.1.comap (simplexComplementGRSGen F k γ).vecMulLinear
  have hUV : V.map (simplexComplementGRSGen F k γ).vecMulLinear = U.1 :=
    Submodule.map_comap_eq_self hUC'
  have hVdim : Module.finrank F V = Module.finrank F U.1 := by
    rw [← hUV]; exact (Submodule.equivMapOfInjective _ hinjC V).finrank_eq
  have hψ_eq : tildeU = V.map (grsEvalMatrix F k γ).vecMulLinear := by
    ext x; simp only [tildeU, subcodeEquiv, Equiv.coe_fn_mk, V, Submodule.mem_map,
      Submodule.mem_comap, LinearMap.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_coe]
    have hap : ∀ (y : Fin k → F)
        (hy : (simplexComplementGRSGen F k γ).vecMulLinear y ∈ simplexComplementGRSCode F k γ),
        ((simplexComplementGRSEquiv hk hkm hmq hγ ⟨_, hy⟩ : reedSolomonCode γ k) : Fin m → F) =
          (grsEvalMatrix F k γ).vecMulLinear y := by
      intro y hy
      let eC : (Fin k → F) ≃ₗ[F] simplexComplementGRSCode F k γ :=
        (LinearEquiv.ofInjective (simplexComplementGRSGen F k γ).vecMulLinear
          (injective_vecMulLinear_simplexComplementGRSGen hk hkm hmq hγ)).trans
          (LinearEquiv.ofEq _ _ (by rw [simplexComplementGRSCode_def, Matrix.generatedBy_def]))
      have heCy : (⟨_, hy⟩ : simplexComplementGRSCode F k γ) = eC y := rfl
      rw [heCy]
      change ((simplexComplementGRSEquiv hk hkm hmq hγ (eC y) : reedSolomonCode γ k) :
        Fin m → F) = (grsEvalMatrix F k γ).vecMulLinear y
      dsimp only [simplexComplementGRSEquiv, LinearEquiv.trans_apply]
      rw [LinearEquiv.symm_apply_apply]; rfl
    constructor
    · rintro ⟨⟨u, huC⟩, huU, rfl⟩
      have huC' : u ∈ LinearMap.range (simplexComplementGRSGen F k γ).vecMulLinear := by
        rwa [← Matrix.generatedBy_def, ← simplexComplementGRSCode_def]
      obtain ⟨y, rfl⟩ := huC'
      exact ⟨y, huU, (hap y huC).symm⟩
    · rintro ⟨y, hyV, rfl⟩
      have hyC : (simplexComplementGRSGen F k γ).vecMulLinear y ∈
          simplexComplementGRSCode F k γ := by
        rw [simplexComplementGRSCode_def, Matrix.generatedBy_def]; exact ⟨y, rfl⟩
      exact ⟨⟨_, hyC⟩, hyV, hap y hyC⟩
  refine ⟨?_, ?_⟩
  · rw [hψ_eq, (Submodule.equivMapOfInjective _ hinjRS V).symm.finrank_eq, hVdim]
  · have hadd := ncard_subcodeSupport_add_eq (by omega : 2 ≤ k) hγ V
    rw [hUV, ← hψ_eq, hVdim] at hadd; exact hadd

end SupportComplementation

/-! ### Generalized Hamming weights, $r$-SSWDs, optimality, and weight distribution -/

section Theorem51

/-- For `3 ≤ k ≤ m ≤ |F|`, injective `γ : Fin m → F`, and `1 ≤ r ≤ k`, the `r`-th generalized
Hamming weight of `simplexComplementGRSCode F k γ` is
`(|F| ^ k - |F| ^ (k - r)) / (|F| - 1) - m`. -/
theorem generalizedHammingWeight_simplexComplementGRSCode
    {F : Type*} [Field F] [Fintype F] {k m : ℕ}
    (hk : 3 ≤ k) (hkm : k ≤ m) (hmq : m ≤ Fintype.card F)
    {γ : Fin m → F} (hγ : Function.Injective γ) {r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    let _ : NeZero k := ⟨by omega⟩
    generalizedHammingWeight (simplexComplementGRSCode F k γ) r =
      (Fintype.card F ^ k - Fintype.card F ^ (k - r)) / (Fintype.card F - 1) - m := by
  classical
  intro _
  let C := simplexComplementGRSCode F k γ
  let tildeC := reedSolomonCode γ k
  have hCdim : Module.finrank F C = k := finrank_simplexComplementGRSCode hk hkm hmq hγ
  have hMDS : IsMDS tildeC := isMDS_reedSolomonCode hγ (by omega : 1 ≤ k) (by simpa using hkm)
  have htilde_dim : Module.finrank F tildeC = k := finrank_reedSolomonCode hγ (by simpa using hkm)
  let iso := subcodeEquiv hk hkm hmq hγ
  apply le_antisymm
  · obtain ⟨tildeU, htildeUC, htildeUdim, htildeUsupp⟩ :=
      exists_subcode_ncard_subcodeSupport_eq_card_of_isMDS hMDS (by simpa using hmq) hr1
        (by rw [htilde_dim]; exact hrk)
    rw [Fintype.card_fin] at htildeUsupp
    let U := iso.symm ⟨tildeU, htildeUC⟩
    have hmap_eq : (iso U).1 = tildeU :=
      congrArg Subtype.val (iso.apply_symm_apply ⟨tildeU, htildeUC⟩)
    obtain ⟨hdim_eq, hadd⟩ := finrank_and_ncard_subcodeEquiv hk hkm hmq hγ U
    rw [hmap_eq, htildeUdim] at hdim_eq; rw [hmap_eq, htildeUsupp] at hadd
    have hUdim : Module.finrank F U.1 = r := hdim_eq.symm
    have hle := generalizedHammingWeight_le_ncard_subcodeSupport U.2 hUdim
    rw [hUdim] at hadd; omega
  · obtain ⟨U, hUC, hUdim, hUsupp⟩ :=
      exists_subcode_ncard_subcodeSupport_eq C (r := r) (by rw [hCdim]; exact hrk)
    have hpair := finrank_and_ncard_subcodeEquiv hk hkm hmq hγ ⟨U, hUC⟩
    change Module.finrank F (iso ⟨U, hUC⟩).1 = Module.finrank F U ∧
      (subcodeSupport U).ncard + (subcodeSupport (iso ⟨U, hUC⟩).1).ncard =
        (Fintype.card F ^ k - Fintype.card F ^ (k - Module.finrank F U)) /
          (Fintype.card F - 1) at hpair
    have hle : (subcodeSupport (iso ⟨U, hUC⟩).1).ncard ≤ m := by
      simpa using ncard_subcodeSupport_le_card ((iso ⟨U, hUC⟩).1)
    have hadd := hpair.2; rw [hUsupp, hUdim] at hadd
    change _ ≤ generalizedHammingWeight C r; omega

/-- Minimum Hamming distance of `simplexComplementGRSCode F k γ`: `|F| ^ (k - 1) - m`. -/
@[simp]
theorem hammingMinDist_simplexComplementGRSCode
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k m : ℕ}
    (hk : 3 ≤ k) (hkm : k ≤ m) (hmq : m ≤ Fintype.card F)
    {γ : Fin m → F} (hγ : Function.Injective γ) :
    let _ : NeZero k := ⟨by omega⟩
    (simplexComplementGRSCode F k γ :
      Set (SimplexComplementGRSIdx F k γ → F)).hammingMinDist = Fintype.card F ^ (k - 1) - m := by
  intro _; have hne := simplexComplementGRSCode_ne_bot hk hkm hmq hγ
  rw [← generalizedHammingWeight_one_eq_hammingMinDist hne,
    generalizedHammingWeight_simplexComplementGRSCode hk hkm hmq hγ le_rfl (by omega),
    div_sub_one_eq_pow_mul_qBinom_one Fintype.one_lt_card (by omega), qBinom_one_right,
    Finset.sum_range_one, pow_zero, mul_one]

/-- For `3 ≤ k ≤ m ≤ |F|`, injective `γ : Fin m → F`, `1 ≤ r ≤ k`, and any `j : ℕ`, the
`r`-subcode support weight distribution `A_j^r(C)` equals `A_{(q^k - q^(k-r))/(q-1) - j}^r(tildeC)`
for `(q^k - q^(k-r))/(q-1) - m ≤ j ≤ (q^k - q^(k-r))/(q-1) - m + k - r`, and `0` otherwise. -/
theorem subcodeSupportWeightDist_simplexComplementGRSCode
    {F : Type*} [Field F] [Fintype F] {k m : ℕ}
    (hk : 3 ≤ k) (hkm : k ≤ m) (hmq : m ≤ Fintype.card F)
    {γ : Fin m → F} (hγ : Function.Injective γ) {r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) (j : ℕ) :
    let _ : NeZero k := ⟨by omega⟩
    subcodeSupportWeightDist (simplexComplementGRSCode F k γ) r j =
      if (Fintype.card F ^ k - Fintype.card F ^ (k - r)) / (Fintype.card F - 1) - m ≤ j ∧
          j ≤ (Fintype.card F ^ k - Fintype.card F ^ (k - r)) / (Fintype.card F - 1) - m + k - r
        then subcodeSupportWeightDist (reedSolomonCode γ k) r
          ((Fintype.card F ^ k - Fintype.card F ^ (k - r)) / (Fintype.card F - 1) - j)
        else 0 := by
  classical
  intro _
  let C := simplexComplementGRSCode F k γ
  let tildeC := reedSolomonCode γ k
  let S := (Fintype.card F ^ k - Fintype.card F ^ (k - r)) / (Fintype.card F - 1)
  have hS_gt : m < S := lt_div_sub_one_of_le hk hkm hmq hr1 hrk
  have hMDS : IsMDS tildeC := isMDS_reedSolomonCode hγ (by omega : 1 ≤ k) (by simpa using hkm)
  have htilde_dim : Module.finrank F tildeC = k := finrank_reedSolomonCode hγ (by simpa using hkm)
  have hdr : generalizedHammingWeight tildeC r = m - k + r := by
    rw [generalizedHammingWeight_eq_of_isMDS hMDS hr1 (by rw [htilde_dim]; exact hrk),
      Fintype.card_fin, htilde_dim]
  let iso := subcodeEquiv hk hkm hmq hγ
  split_ifs with hj
  · rw [subcodeSupportWeightDist_def, subcodeSupportWeightDist_def]
    refine Nat.card_congr
      { toFun := fun U ↦ by
          rcases U with ⟨U, hUC, hUdim, hUsupp⟩
          have hpair := finrank_and_ncard_subcodeEquiv hk hkm hmq hγ ⟨U, hUC⟩
          change Module.finrank F (iso ⟨U, hUC⟩).1 = Module.finrank F U ∧
            (subcodeSupport U).ncard + (subcodeSupport (iso ⟨U, hUC⟩).1).ncard =
              (Fintype.card F ^ k - Fintype.card F ^ (k - Module.finrank F U)) /
                (Fintype.card F - 1) at hpair
          have hadd := hpair.2; rw [hUdim, hUsupp] at hadd
          exact ⟨(iso ⟨U, hUC⟩).1, (iso ⟨U, hUC⟩).2, hpair.1.trans hUdim, by omega⟩
        invFun := fun tildeU ↦ by
          rcases tildeU with ⟨tildeU, htildeUC, htildeUdim, htildeUsupp⟩
          let U := iso.symm ⟨tildeU, htildeUC⟩
          have hmap_eq : (iso U).1 = tildeU :=
            congrArg Subtype.val (iso.apply_symm_apply ⟨tildeU, htildeUC⟩)
          obtain ⟨hdim_eq, hadd⟩ := finrank_and_ncard_subcodeEquiv hk hkm hmq hγ U
          rw [hmap_eq, htildeUdim] at hdim_eq; rw [hmap_eq, htildeUsupp] at hadd
          have hUdim : Module.finrank F U.1 = r := hdim_eq.symm
          rw [hUdim] at hadd; exact ⟨U.1, U.2, hUdim, by omega⟩
        left_inv := fun U ↦ by
          rcases U with ⟨U, hUC, hUdim, hUsupp⟩; apply Subtype.ext; dsimp only [id]
          have h1 : (⟨(iso ⟨U, hUC⟩).1, (iso ⟨U, hUC⟩).2⟩ :
              {V : LinearCode F (Fin m) // V ≤ tildeC}) = iso ⟨U, hUC⟩ := rfl
          rw [h1]; exact congrArg Subtype.val (iso.symm_apply_apply ⟨U, hUC⟩)
        right_inv := fun tildeU ↦ by
          rcases tildeU with ⟨tildeU, htildeUC, htildeUdim, htildeUsupp⟩
          apply Subtype.ext; dsimp only [id]
          have h1 : (⟨(iso.symm ⟨tildeU, htildeUC⟩).1, (iso.symm ⟨tildeU, htildeUC⟩).2⟩ :
              {V : LinearCode F (SimplexComplementGRSIdx F k γ) // V ≤ C}) =
              iso.symm ⟨tildeU, htildeUC⟩ := rfl
          rw [h1]; exact congrArg Subtype.val (iso.apply_symm_apply ⟨tildeU, htildeUC⟩) }
  · rw [subcodeSupportWeightDist_def, Nat.card_eq_zero]
    refine .inl ⟨fun U ↦ hj ?_⟩
    rcases U with ⟨U, hUC, hUdim, hUsupp⟩
    have hpair := finrank_and_ncard_subcodeEquiv hk hkm hmq hγ ⟨U, hUC⟩
    change Module.finrank F (iso ⟨U, hUC⟩).1 = Module.finrank F U ∧
      (subcodeSupport U).ncard + (subcodeSupport (iso ⟨U, hUC⟩).1).ncard =
        (Fintype.card F ^ k - Fintype.card F ^ (k - Module.finrank F U)) /
          (Fintype.card F - 1) at hpair
    set tildeU := (iso ⟨U, hUC⟩).1
    have htildeU_dim : Module.finrank F tildeU = r := hpair.1.trans hUdim
    have hlb : m - k + r ≤ (subcodeSupport tildeU).ncard := by
      rw [← hdr]
      exact generalizedHammingWeight_le_ncard_subcodeSupport (iso ⟨U, hUC⟩).2 htildeU_dim
    have hub : (subcodeSupport tildeU).ncard ≤ m := by
      simpa using ncard_subcodeSupport_le_card tildeU
    have hadd := hpair.2; rw [hUdim, hUsupp] at hadd; omega

private lemma griesmerBound_simplexComplementGRS_one {q k m : ℕ}
    (hk : 3 ≤ k) (hkm : k ≤ m) (hmq : m ≤ q) :
    griesmerBound q k (q ^ (k - 1) - m) =
      if m < q then ∑ i ∈ Finset.range k, q ^ i - m
      else ∑ i ∈ Finset.range k, q ^ i - m - 1 := by
  rcases lt_or_eq_of_le hmq with hlt | rfl
  · rw [ite_eq_left hlt]
    simpa using griesmerBound_mul_pow_sub_of_lt (by omega : 2 ≤ k) le_rfl hlt
  · rw [ite_eq_right (lt_irrefl m)]
    simpa using griesmerBound_mul_pow_sub_self (by omega : 2 ≤ m) (by omega : 2 ≤ k) le_rfl

private lemma mul_ceilDiv_mul_cancel {c a b : ℕ} (hc : 0 < c) (hb : 0 < b) :
    CeilDiv.ceilDiv (c * a) (c * b) = CeilDiv.ceilDiv a b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · rw [Nat.ceilDiv_eq_add_pred_div, Nat.ceilDiv_eq_add_pred_div]
    set q0 := (a + b - 1) / b
    set r0 := (a + b - 1) % b
    have hr0 : r0 < b := Nat.mod_lt _ hb
    have hdiv : r0 + b * q0 = a + b - 1 := Nat.mod_add_div (a + b - 1) b
    have hdecomp : c * a + c * b - 1 = (c * r0 + (c - 1)) + (c * b) * q0 := by
      have hab1 : 1 ≤ a + b := by omega
      have h1 : r0 + b * q0 + 1 = a + b := by omega
      have h2 : c * (r0 + b * q0 + 1) = c * (a + b) := congrArg (c * ·) h1
      ring_nf at h2 ⊢
      omega
    have hrem : c * r0 + (c - 1) < c * b := by
      have h1 : r0 + 1 ≤ b := hr0
      have h2 : c * (r0 + 1) ≤ c * b := Nat.mul_le_mul_left c h1
      ring_nf at h2 ⊢
      omega
    rw [hdecomp, Nat.add_mul_div_left _ _ (Nat.mul_pos hc hb), Nat.div_eq_of_lt hrem, zero_add]

private lemma sum_ceilDiv_simplexComplementGRS_two {q k m : ℕ}
    (hk : 3 ≤ k) (hkm : k ≤ m) (hmq : m ≤ q) :
    (q ^ (k - 1) + q ^ (k - 2) - m) +
      ∑ i ∈ Finset.Icc 1 (k - 2),
        ((q - 1) * (q ^ (k - 1) + q ^ (k - 2) - m)) ⌈/⌉ (q ^ i * (q ^ 2 - 1)) =
      ∑ i ∈ Finset.range k, q ^ i - m := by
  have hq : 3 ≤ q := by omega
  have hq1_pos : 0 < q - 1 := by omega
  have hq2_sub : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    zify [show 1 ≤ q ^ 2 by nlinarith, show 1 ≤ q by omega]; ring
  have hpow_add : q ^ (k - 1) + q ^ (k - 2) = 1 * q ^ (k - 2) * (q + 1) := by
    rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
    ring
  have hterm : ∀ i ∈ Finset.Icc 1 (k - 2),
      ((q - 1) * (q ^ (k - 1) + q ^ (k - 2) - m)) ⌈/⌉ (q ^ i * (q ^ 2 - 1)) =
      (1 * q ^ (k - 2) * (q + 1) - m) ⌈/⌉ (q ^ i * (q + 1)) := by
    intro i _
    rw [hq2_sub, hpow_add,
      show q ^ i * ((q - 1) * (q + 1)) = (q - 1) * (q ^ i * (q + 1)) by ring]
    exact mul_ceilDiv_mul_cancel hq1_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega))
  rw [Finset.sum_congr rfl hterm,
    sum_ceilDiv_mul_pow_sub_of_lt (q := q) (b := q + 1) (r := m) 1 (k - 2) (by nlinarith),
    one_mul, hpow_add]
  have hrange : ∑ a ∈ Finset.range k, q ^ a =
      (∑ a ∈ Finset.range (k - 2), q ^ a) + q ^ (k - 2) + q ^ (k - 1) := by
    have hk_eq : k = (k - 2) + 1 + 1 := by omega
    conv_lhs => rw [hk_eq, Finset.sum_range_succ, Finset.sum_range_succ]
    rw [show k - 2 + 1 = k - 1 by omega]
  have hm_le : m ≤ 1 * q ^ (k - 2) * (q + 1) := by
    have hq_le : q ≤ q ^ (k - 2) := Nat.le_self_pow (by omega) q
    nlinarith
  omega

/-- When `3 ≤ k ≤ m < |F|` and `γ : Fin m → F` is injective, `simplexComplementGRSCode F k γ` is
a `1`-Griesmer code and a distance-optimal code. -/
theorem isRGriesmerCode_simplexComplementGRSCode_of_lt
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k m : ℕ}
    (hk : 3 ≤ k) (hkm : k ≤ m) (hmq : m < Fintype.card F)
    {γ : Fin m → F} (hγ : Function.Injective γ) :
    let _ : NeZero k := ⟨by omega⟩
    IsRGriesmerCode (simplexComplementGRSCode F k γ) 1 ∧
      IsDistanceOptimalCode (simplexComplementGRSCode F k γ) := by
  intro _
  let W := SimplexComplementGRSIdx F k γ
  let C : LinearCode F W := simplexComplementGRSCode F k γ
  have hne := simplexComplementGRSCode_ne_bot hk hkm hmq.le hγ
  have hdim := finrank_simplexComplementGRSCode hk hkm hmq.le hγ
  have hd := hammingMinDist_simplexComplementGRSCode hk hkm hmq.le hγ
  have hcard := card_simplexComplementGRSIdx_eq_sum_range (by omega : 2 ≤ k) hγ
  have hg : griesmerBound (Fintype.card F) (Module.finrank F C)
      (C : Set (W → F)).hammingMinDist = Fintype.card W := by
    rw [hdim, hd, hcard]
    exact (griesmerBound_simplexComplementGRS_one hk hkm hmq.le).trans (ite_eq_left hmq)
  refine ⟨(isRGriesmerCode_one_iff C).mpr ⟨hne, hg⟩, ?_⟩
  apply isDistanceOptimalCode_of_lt_griesmerBound_succ
  obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_le' (by rw [hdim]; omega : 1 ≤ Module.finrank F C)
  rw [hm'] at hg
  dsimp only [C] at hg ⊢
  rw [← hg, hm', griesmerBound_def, griesmerBound_def,
    Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [pow_zero, Nat.add_sub_cancel, Nat.div_one]
  have hrest :
      (∑ x ∈ Finset.range m',
        ((simplexComplementGRSCode F k γ : Set (W → F)).hammingMinDist +
          Fintype.card F ^ (x + 1) - 1) / Fintype.card F ^ (x + 1)) ≤
      ∑ x ∈ Finset.range m',
        ((simplexComplementGRSCode F k γ : Set (W → F)).hammingMinDist + 1 +
          Fintype.card F ^ (x + 1) - 1) / Fintype.card F ^ (x + 1) :=
    Finset.sum_le_sum fun j _ ↦ Nat.div_le_div_right (by omega)
  omega

/-- When `3 ≤ k ≤ m = |F|` and `γ : Fin m → F` is injective, `simplexComplementGRSCode F k γ` is
a `2`-Griesmer code, an almost Griesmer code, and a distance-optimal code. -/
theorem isRGriesmerCode_simplexComplementGRSCode_of_eq
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k m : ℕ}
    (hk : 3 ≤ k) (hkm : k ≤ m) (hmq : m = Fintype.card F)
    {γ : Fin m → F} (hγ : Function.Injective γ) :
    let _ : NeZero k := ⟨by omega⟩
    IsRGriesmerCode (simplexComplementGRSCode F k γ) 2 ∧
      IsAlmostGriesmerCode (simplexComplementGRSCode F k γ) ∧
      IsDistanceOptimalCode (simplexComplementGRSCode F k γ) := by
  intro _
  let W := SimplexComplementGRSIdx F k γ
  let C : LinearCode F W := simplexComplementGRSCode F k γ
  have hne := simplexComplementGRSCode_ne_bot hk hkm hmq.le hγ
  have hdim := finrank_simplexComplementGRSCode hk hkm hmq.le hγ
  have hd := hammingMinDist_simplexComplementGRSCode hk hkm hmq.le hγ
  have hcard := card_simplexComplementGRSIdx_eq_sum_range (by omega : 2 ≤ k) hγ
  have hsum_gt : m < ∑ i ∈ Finset.range k, Fintype.card F ^ i := by
    have h1 := lt_div_sub_one_of_le hk hkm hmq.le (by omega : 1 ≤ k) (le_refl k)
    rw [Nat.sub_self, pow_zero,
      show (Fintype.card F ^ k - 1) / (Fintype.card F - 1) = qBinom (Fintype.card F) k 1 by
        rw [← qBinom_one_right_mul_sub_one (Fintype.card F) k,
          Nat.mul_div_cancel _ (by have := Fintype.one_lt_card (α := F); omega)],
      qBinom_one_right] at h1
    exact h1
  have hAG : IsAlmostGriesmerCode C := by
    rw [isAlmostGriesmerCode_iff_griesmerBound]; refine ⟨hne, ?_⟩
    rw [hdim, hd, hcard, griesmerBound_simplexComplementGRS_one hk hkm hmq.le,
      ite_eq_right (by omega)]
    omega
  have hdef1 : rGriesmerDefect C 1 = 1 := hAG.2
  have hd2 : generalizedHammingWeight C 2 =
      Fintype.card F ^ (k - 1) + Fintype.card F ^ (k - 2) - m := by
    rw [generalizedHammingWeight_simplexComplementGRSCode hk hkm hmq.le hγ (by decide) (by omega),
      div_sub_one_eq_pow_mul_qBinom_one Fintype.one_lt_card (by omega), qBinom_one_right,
      Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, mul_add, mul_one,
      show Fintype.card F ^ (k - 2) * Fintype.card F = Fintype.card F ^ (k - 1) by
        rw [mul_comm, ← pow_succ', show k - 2 + 1 = k - 1 by omega], add_comm]
  have hdef2 : rGriesmerDefect C 2 = 0 := by
    rw [rGriesmerDefect_eq_zero_iff (by decide) (by rw [hdim]; omega), hdim, hd2, hcard,
      rGriesmerBound_def]
    exact sum_ceilDiv_simplexComplementGRS_two hk hkm hmq.le
  have h2G : IsRGriesmerCode C 2 := by
    rw [isRGriesmerCode_iff]
    refine ⟨by decide, by rw [hdim]; omega, hdef2, fun j hj1 hj2 ↦ ?_⟩
    obtain rfl : j = 1 := by omega
    rw [hdef1]; decide
  have hdvd : Fintype.card F ∣ (C : Set (W → F)).hammingMinDist := by
    rw [hd, hmq, show k - 1 = (k - 2) + 1 by omega, pow_succ', ← Nat.mul_sub_one]
    exact dvd_mul_right _ _
  exact ⟨h2G, hAG,
    isDistanceOptimalCode_of_isAlmostGriesmerCode_of_dvd hAG (by rw [hdim]; omega) hdvd⟩

/-- For `3 ≤ k ≤ m ≤ |F|` and injective `γ : Fin m → F`, the weight distribution of
`simplexComplementGRSCode F k γ` satisfies `A_0(C) = 1`,
`(A_j(C) : ℤ) = mdsWeightCount q m (m - k + 1) (q ^ (k - 1) - j)` for
`q ^ (k - 1) - m ≤ j ≤ q ^ (k - 1) + k - m - 1`, and `A_j(C) = 0` otherwise. -/
theorem weightDistribution_simplexComplementGRSCode
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k m : ℕ}
    (hk : 3 ≤ k) (hkm : k ≤ m) (hmq : m ≤ Fintype.card F)
    {γ : Fin m → F} (hγ : Function.Injective γ) (j : ℕ) :
    let _ : NeZero k := ⟨by omega⟩
    ((simplexComplementGRSCode F k γ :
      Set (SimplexComplementGRSIdx F k γ → F)).weightDistribution j : ℤ) =
      if j = 0 then 1
      else if Fintype.card F ^ (k - 1) - m ≤ j ∧
          j ≤ Fintype.card F ^ (k - 1) + k - m - 1 then
        mdsWeightCount (Fintype.card F) m (m - k + 1) (Fintype.card F ^ (k - 1) - j)
      else 0 := by
  intro _
  let C := simplexComplementGRSCode F k γ
  let tildeC := reedSolomonCode γ k
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · simp
  · rw [ite_eq_right (by omega),
      weightDistribution_eq_sub_one_mul_subcodeSupportWeightDist_one C hj1,
      subcodeSupportWeightDist_simplexComplementGRSCode hk hkm hmq hγ le_rfl (by omega) j]
    have hpow1 : (Fintype.card F ^ k - Fintype.card F ^ (k - 1)) / (Fintype.card F - 1) =
        Fintype.card F ^ (k - 1) := by
      rw [div_sub_one_eq_pow_mul_qBinom_one Fintype.one_lt_card (by omega), qBinom_one_right,
        Finset.sum_range_one, pow_zero, mul_one]
    have hS_gt : m < Fintype.card F ^ (k - 1) := by
      rw [← hpow1]; exact lt_div_sub_one_of_le hk hkm hmq le_rfl (by omega)
    have hiff : (Fintype.card F ^ (k - 1) - m ≤ j ∧
        j ≤ Fintype.card F ^ (k - 1) - m + k - 1) ↔
        (Fintype.card F ^ (k - 1) - m ≤ j ∧ j ≤ Fintype.card F ^ (k - 1) + k - m - 1) := by omega
    rw [hpow1]
    split_ifs with h1 h2 h2
    · set w := Fintype.card F ^ (k - 1) - j
      have hw1 : 1 ≤ w := by omega
      have hMDS : IsMDS tildeC :=
        isMDS_reedSolomonCode hγ (by omega : 1 ≤ k) (by simpa using hkm)
      have htilde_dim : Module.finrank F tildeC = k :=
        finrank_reedSolomonCode hγ (by simpa using hkm)
      have hmul : ((Fintype.card F : ℤ) - 1) * (subcodeSupportWeightDist tildeC 1 w : ℤ) =
          ((tildeC : Set (Fin m → F)).weightDistribution w : ℤ) := by
        rw [← Nat.cast_one, ← Nat.cast_sub Fintype.card_pos, ← Nat.cast_mul,
          ← weightDistribution_eq_sub_one_mul_subcodeSupportWeightDist_one tildeC hw1]
      have hd_mds : (tildeC : Set (Fin m → F)).hammingMinDist = m - k + 1 := by
        rw [hMDS.hammingMinDist_eq, Fintype.card_fin, htilde_dim]
      have hmds_eq := TauCeti.LinearCode.int_weightDistribution_eq_of_isMDS tildeC hMDS hw1
      rw [Fintype.card_fin, hd_mds] at hmds_eq
      rw [Nat.cast_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
      exact hmul.trans hmds_eq
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · simp

end Theorem51

end Papers.arxiv_2408_10005
