/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. Riley Casper, Ignacio Zurrián, "The
   Pascal matrix, commuting tridiagonal operators and Fourier algebras", arXiv:2407.21680,
   https://arxiv.org/abs/2407.21680, DOI: https://doi.org/10.1016/j.laa.2025.09.023. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PascalMatrix

/-!
# Difference Operators and Semi-Infinite Matrix Representations

Formalization of discrete difference operators on `ℕ → R`, their semi-infinite finite-bandwidth
matrix representation `π(L)`, normalized diagonal coefficient extraction and reconstruction, and the
transpose `*`-anti-involution on `differenceSubalgebra R`.

## Main declarations

* `extendZeroSeq`, `mulSeqEnd`, `shiftSeqEnd`, `adjShiftSeqEnd`: zero-extended sequence lookup,
  pointwise multiplication, forward shift `δ`, and truncated backward shift `δ^*` on `ℕ → R`.
* `differenceSubalgebra`, `mulDiffOp`, `coordDiffOp`, `shiftDiffOp`, `adjShiftDiffOp`: the
  `R`-subalgebra of difference operators inside `Module.End R (ℕ → R)` and its canonical generators
  `a(x)`, `x`, `δ`, and `δ^*`.
* `diffOpMatrix`, `diffOpRcfAlgEquiv`, `diffOpCoeff`, `instStarRingDifferenceSubalgebra`,
  `eq_sum_diffOpCoeff_of_bound`, `exists_eq_sum_diffOpCoeff`: semi-infinite matrix representation
  `π(L)`, `R`-algebra equivalence with `Matrix.finiteBandwidthSubalgebra R`, normalized `k`-th
  diagonal coefficients, finite-bandwidth coefficient reconstruction, and transpose
  `*`-anti-involution.

## Source correspondence

Corresponds to W. R. Casper and I. Zurrián, *The Pascal Matrix, Commuting Tridiagonal Operators
and Fourier Algebras* (`main.tex`), Section 2.1 (lines 407–428):
difference operators, semi-infinite matrix representation `π`, diagonal coefficients `a_k(x)`, and
the transpose `*`-anti-involution `π(L^*) = π(L)^T`.
-/

namespace Papers.arxiv_2407_21680

open scoped Matrix

/-! ### 1. Zero-extended sequences, shift endomorphisms, and the difference operator subalgebra -/

@[expose] public section

section ExtendZeroSeq
variable {R : Type*} [Zero R]

/-- Zero-extension of a sequence `f : ℕ → R` to `ℤ`, vanishing on negative integers. -/
def extendZeroSeq (f : ℕ → R) (z : ℤ) : R := if 0 ≤ z then f z.toNat else 0
theorem extendZeroSeq_def (f : ℕ → R) (z : ℤ) :
    extendZeroSeq f z = if 0 ≤ z then f z.toNat else 0 := rfl
@[simp, grind =] theorem extendZeroSeq_natCast (f : ℕ → R) (n : ℕ) :
    extendZeroSeq f (n : ℤ) = f n := by simp [extendZeroSeq_def]
theorem extendZeroSeq_of_nonneg {f : ℕ → R} {z : ℤ} (hz : 0 ≤ z) :
    extendZeroSeq f z = f z.toNat := by simp [extendZeroSeq_def, hz]
@[simp, grind =] theorem extendZeroSeq_of_neg {f : ℕ → R} {z : ℤ} (hz : z < 0) :
    extendZeroSeq f z = 0 := by simp [extendZeroSeq_def, not_le.mpr hz]
@[simp] theorem extendZeroSeq_zero (z : ℤ) : extendZeroSeq (0 : ℕ → R) z = 0 := by
  simp [extendZeroSeq_def]

end ExtendZeroSeq

section SeqEndExplicitR
variable (R : Type*) [CommRing R]

/-- The forward shift endomorphism `δ` on sequences `ℕ → R`, sending `f` to `x ↦ f (x + 1)`. -/
def shiftSeqEnd : Module.End R (ℕ → R) where
  toFun f x := f (x + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shiftSeqEnd_def : (shiftSeqEnd R : (ℕ → R) → ℕ → R) = fun f x ↦ f (x + 1) := rfl

/-- The truncated backward shift endomorphism `δ^*` on sequences `ℕ → R`, sending `f` to `0` at `0`
and `f (x - 1)` at `x ≥ 1`. -/
def adjShiftSeqEnd : Module.End R (ℕ → R) where
  toFun f x := if x = 0 then 0 else f (x - 1)
  map_add' f g := funext fun x ↦ by by_cases hx : x = 0 <;> simp [hx]
  map_smul' c f := funext fun x ↦ by by_cases hx : x = 0 <;> simp [hx]

theorem adjShiftSeqEnd_def :
    (adjShiftSeqEnd R : (ℕ → R) → ℕ → R) = fun f x ↦ if x = 0 then 0 else f (x - 1) := rfl

end SeqEndExplicitR

section SeqEnd
variable {R : Type*} [CommRing R]

/-- The `R`-linear sequence endomorphism multiplying pointwise by `a : ℕ → R`. -/
def mulSeqEnd (a : ℕ → R) : Module.End R (ℕ → R) where
  toFun f x := a x * f x
  map_add' f g := funext fun x ↦ mul_add (a x) (f x) (g x)
  map_smul' c f := funext fun x ↦ by simp [mul_left_comm]

theorem mulSeqEnd_def (a : ℕ → R) : (mulSeqEnd a : (ℕ → R) → ℕ → R) = fun f x ↦ a x * f x := rfl
@[simp, grind =] theorem mulSeqEnd_apply (a f : ℕ → R) (x : ℕ) : mulSeqEnd a f x = a x * f x := rfl
@[simp] theorem mulSeqEnd_zero : mulSeqEnd (0 : ℕ → R) = 0 := by ext f x; simp
@[simp] theorem mulSeqEnd_one : mulSeqEnd (1 : ℕ → R) = 1 := by ext f x; simp
@[simp, grind =] theorem shiftSeqEnd_apply (f : ℕ → R) (x : ℕ) :
    shiftSeqEnd R f x = f (x + 1) := rfl
@[simp, grind =] theorem adjShiftSeqEnd_apply (f : ℕ → R) (x : ℕ) :
    adjShiftSeqEnd R f x = if x = 0 then 0 else f (x - 1) := rfl

/-- Iterates of `shiftSeqEnd R` shift the argument forward by `k`. -/
@[simp, grind =] theorem shiftSeqEnd_pow_apply (k : ℕ) (f : ℕ → R) (x : ℕ) :
    (shiftSeqEnd R ^ k) f x = f (x + k) := by
  induction k generalizing f x with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_apply_eq_comp, ih, shiftSeqEnd_apply]; ac_rfl

/-- Iterates of `adjShiftSeqEnd R` shift the argument backward by `k`, vanishing for `x < k`. -/
@[simp, grind =] theorem adjShiftSeqEnd_pow_apply (k : ℕ) (f : ℕ → R) (x : ℕ) :
    (adjShiftSeqEnd R ^ k) f x = if x < k then 0 else f (x - k) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, adjShiftSeqEnd_apply]
    by_cases hx : x = 0
    · subst hx; simp
    · simp only [hx, ↓reduceIte, ih]
      by_cases hlt : x - 1 < k
      · have hlt' : x < k + 1 := by omega
        simp [hlt, hlt']
      · have hlt' : ¬ x < k + 1 := by omega
        simp [hlt, hlt', Nat.sub_sub, Nat.add_comm 1 k]

/-- Action formula for a formal difference-operator sum in terms of `extendZeroSeq`. -/
theorem sum_shiftSeqEnd_add_adjShiftSeqEnd_apply (n : ℕ) (a : ℤ → ℕ → R) (f : ℕ → R) (x : ℕ) :
    (∑ k ∈ Finset.Icc (0 : ℤ) n, mulSeqEnd (a k) * shiftSeqEnd R ^ k.toNat +
      ∑ k ∈ Finset.Icc (1 : ℤ) n, mulSeqEnd (a (-k)) * adjShiftSeqEnd R ^ k.toNat) f x =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n, a k x * extendZeroSeq f ((x : ℤ) + k) := by
  have hunion : Finset.Icc (0 : ℤ) n ∪ Finset.Icc (-(n : ℤ)) (-1) = Finset.Icc (-(n : ℤ)) n := by
    ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc (0 : ℤ) n) (Finset.Icc (-(n : ℤ)) (-1)) :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
  rw [← hunion, Finset.sum_union hdisj]
  simp only [LinearMap.add_apply, Pi.add_apply, LinearMap.sum_apply, Finset.sum_apply,
    mul_apply_eq_comp, mulSeqEnd_apply, shiftSeqEnd_pow_apply, adjShiftSeqEnd_pow_apply]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : 0 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [extendZeroSeq_of_nonneg (by omega), show ((x : ℤ) + k).toNat = x + k.toNat by omega]
  · refine Finset.sum_bij (fun k _ ↦ -k)
      (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
      (fun _ _ _ _ h ↦ neg_inj.mp h)
      (fun j hj ↦ ⟨-j, by simp only [Finset.mem_Icc] at hj ⊢; omega, neg_neg j⟩) fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    by_cases hlt : x < k.toNat
    · simp [hlt, extendZeroSeq_of_neg (show (x : ℤ) + -k < 0 by omega)]
    · simp only [hlt, ↓reduceIte, extendZeroSeq_of_nonneg (show 0 ≤ (x : ℤ) + -k by omega)]
      rw [show ((x : ℤ) + -k).toNat = x - k.toNat by omega]

private noncomputable def rcfToSeqEnd :
    Matrix.RcfMatrix ℕ R →ₐ[R] Module.End R (ℕ → R) where
  toFun M :=
    { toFun := fun f x ↦ ∑ y ∈ M.rowSupport x, M.entry x y * f y
      map_add' := fun f g ↦ funext fun x ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ funext fun x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _ }
  map_one' := LinearMap.ext fun f ↦ funext fun x ↦ by
    change (∑ y ∈ (1 : Matrix.RcfMatrix ℕ R).rowSupport x,
      (1 : Matrix.RcfMatrix ℕ R).entry x y * f y) = f x
    have hsub : (1 : Matrix.RcfMatrix ℕ R).rowSupport x ⊆ {x} := fun y hy ↦ by
      rw [Finset.mem_singleton]; by_contra hne
      exact (Matrix.RcfMatrix.mem_rowSupport_iff.mp hy)
        (Matrix.RcfMatrix.entry_one_of_ne (Ne.symm hne))
    rw [Finset.sum_subset hsub fun y _ hy ↦ by
      rw [Matrix.RcfMatrix.entry_eq_zero_of_notMem_rowSupport hy, zero_mul]]
    simp
  map_mul' M N := LinearMap.ext fun f ↦ funext fun x ↦ by
    change (∑ y ∈ (M * N).rowSupport x, (M * N).entry x y * f y) =
      ∑ z ∈ M.rowSupport x, M.entry x z * ∑ y ∈ N.rowSupport z, N.entry z y * f y
    let S := (M.rowSupport x).biUnion fun z ↦ N.rowSupport z
    have hsubMN : (M * N).rowSupport x ⊆ S := fun y hy ↦ by
      have hne := Matrix.RcfMatrix.mem_rowSupport_iff.mp hy
      rw [Matrix.RcfMatrix.entry_mul_eq_sum_rowSupport] at hne
      obtain ⟨z, hz, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      exact Finset.mem_biUnion.mpr ⟨z, hz,
        Matrix.RcfMatrix.mem_rowSupport_iff.mpr fun h0 ↦ hterm (by rw [h0, mul_zero])⟩
    rw [Finset.sum_subset hsubMN fun y _ hy ↦ by
      rw [Matrix.RcfMatrix.entry_eq_zero_of_notMem_rowSupport hy, zero_mul]]
    have hRHS : (∑ z ∈ M.rowSupport x, M.entry x z * ∑ y ∈ N.rowSupport z, N.entry z y * f y) =
        ∑ z ∈ M.rowSupport x, M.entry x z * ∑ y ∈ S, N.entry z y * f y :=
      Finset.sum_congr rfl fun z hz ↦ congr_arg (M.entry x z * ·)
        (Finset.sum_subset (Finset.subset_biUnion_of_mem (fun w ↦ N.rowSupport w) hz)
          fun y _ hy ↦ by rw [Matrix.RcfMatrix.entry_eq_zero_of_notMem_rowSupport hy, zero_mul])
    rw [hRHS]; simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Matrix.RcfMatrix.entry_mul_eq_sum_rowSupport, Finset.sum_mul]
  map_zero' := LinearMap.ext fun f ↦ funext fun x ↦ by
    change (∑ y ∈ (0 : Matrix.RcfMatrix ℕ R).rowSupport x,
      (0 : Matrix.RcfMatrix ℕ R).entry x y * f y) = 0
    simp
  map_add' M N := LinearMap.ext fun f ↦ funext fun x ↦ by
    change (∑ y ∈ (M + N).rowSupport x, (M + N).entry x y * f y) =
      (∑ y ∈ M.rowSupport x, M.entry x y * f y) + ∑ y ∈ N.rowSupport x, N.entry x y * f y
    let S := M.rowSupport x ∪ N.rowSupport x
    have hsub : (M + N).rowSupport x ⊆ S := fun y hy ↦ by
      have hne := Matrix.RcfMatrix.mem_rowSupport_iff.mp hy
      rw [Matrix.RcfMatrix.entry_add] at hne; by_contra hnot
      rw [Finset.mem_union, not_or] at hnot
      exact hne (by rw [Matrix.RcfMatrix.entry_eq_zero_of_notMem_rowSupport hnot.1,
        Matrix.RcfMatrix.entry_eq_zero_of_notMem_rowSupport hnot.2, add_zero])
    have hsubM : M.rowSupport x ⊆ S := Finset.subset_union_left
    have hsubN : N.rowSupport x ⊆ S := Finset.subset_union_right
    rw [Finset.sum_subset hsub fun y _ hy ↦ by
        rw [Matrix.RcfMatrix.entry_eq_zero_of_notMem_rowSupport hy, zero_mul],
      Finset.sum_subset hsubM fun y _ hy ↦ by
        rw [Matrix.RcfMatrix.entry_eq_zero_of_notMem_rowSupport hy, zero_mul],
      Finset.sum_subset hsubN fun y _ hy ↦ by
        rw [Matrix.RcfMatrix.entry_eq_zero_of_notMem_rowSupport hy, zero_mul],
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [Matrix.RcfMatrix.entry_add, add_mul]
  commutes' r := LinearMap.ext fun f ↦ funext fun x ↦ by
    change (∑ y ∈ (algebraMap R (Matrix.RcfMatrix ℕ R) r).rowSupport x,
      (algebraMap R (Matrix.RcfMatrix ℕ R) r).entry x y * f y) = r * f x
    have hsub : (algebraMap R (Matrix.RcfMatrix ℕ R) r).rowSupport x ⊆ {x} := fun y hy ↦ by
      rw [Finset.mem_singleton]; by_contra hne
      have h0 : (algebraMap R (Matrix.RcfMatrix ℕ R) r).entry x y = 0 := by
        simp [Matrix.RcfMatrix.entry_algebraMap, Ne.symm hne]
      exact (Matrix.RcfMatrix.mem_rowSupport_iff.mp hy) h0
    rw [Finset.sum_subset hsub fun y _ hy ↦ by
      rw [Matrix.RcfMatrix.entry_eq_zero_of_notMem_rowSupport hy, zero_mul]]
    simp [Matrix.RcfMatrix.entry_algebraMap]

private lemma rcfToSeqEnd_apply_finsum (M : Matrix.RcfMatrix ℕ R) (f : ℕ → R) (x : ℕ) :
    rcfToSeqEnd M f x = ∑ᶠ y : ℕ, M.entry x y * f y := by
  change (∑ y ∈ M.rowSupport x, M.entry x y * f y) = ∑ᶠ y : ℕ, M.entry x y * f y
  refine (finsum_eq_sum_of_support_subset _ fun y hy ↦ ?_).symm
  rw [Finset.mem_coe, Matrix.RcfMatrix.mem_rowSupport_iff]
  exact fun h0 ↦ hy (by dsimp only; rw [h0, zero_mul])

private lemma rcfToSeqEnd_single_apply (M : Matrix.RcfMatrix ℕ R) (i j : ℕ) :
    rcfToSeqEnd M (Pi.single j 1) i = M.entry i j := by
  rw [rcfToSeqEnd_apply_finsum, finsum_eq_sum_of_support_subset _ (s := {j}) fun y hy ↦ by
    rw [Finset.mem_coe, Finset.mem_singleton]; by_contra hne
    exact hy (by dsimp only; rw [Pi.single_eq_of_ne hne, mul_zero])]
  simp

private lemma rcfToSeqEnd_injective : Function.Injective (rcfToSeqEnd (R := R)) := fun M N h ↦ by
  ext i j; rw [← rcfToSeqEnd_single_apply M i j, ← rcfToSeqEnd_single_apply N i j, h]

private noncomputable def fbToSeqEnd :
    Matrix.finiteBandwidthSubalgebra R →ₐ[R] Module.End R (ℕ → R) :=
  (rcfToSeqEnd (R := R)).comp (Matrix.finiteBandwidthSubalgebra R).val

private lemma fbToSeqEnd_injective : Function.Injective (fbToSeqEnd (R := R)) :=
  rcfToSeqEnd_injective.comp Subtype.val_injective

private lemma sum_band_eq_sum_Icc (n : ℕ) (A : Matrix ℕ ℕ R)
    (hA : ∀ i j : ℕ, n < Int.natAbs ((j : ℤ) - (i : ℤ)) → A i j = 0) (f : ℕ → R) (x : ℕ) :
    (∑ᶠ y : ℕ, A x y * f y) =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        (if 0 ≤ (x : ℤ) + k then A x ((x : ℤ) + k).toNat else 0) *
          extendZeroSeq f ((x : ℤ) + k) := by
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.Icc (x - n) (x + n)) fun y hy ↦ by
    rw [Finset.mem_coe, Finset.mem_Icc]; by_contra hnot
    exact hy (by dsimp only; rw [hA x y (by omega), zero_mul])]
  let S := Finset.Icc (max (-(n : ℤ)) (-(x : ℤ))) (n : ℤ)
  have hsub : S ⊆ Finset.Icc (-(n : ℤ)) n := fun k hk ↦ by
    simp only [S, Finset.mem_Icc, max_le_iff] at hk ⊢; omega
  rw [← Finset.sum_subset hsub fun k hk hkS ↦ by
    simp only [S, Finset.mem_Icc, max_le_iff] at hk hkS
    simp [show ¬ 0 ≤ (x : ℤ) + k by omega]]
  refine Finset.sum_bij (fun y _ ↦ (y : ℤ) - (x : ℤ))
    (fun y hy ↦ by simp only [S, Finset.mem_Icc, max_le_iff] at hy ⊢; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ ⟨((x : ℤ) + k).toNat,
      by simp only [S, Finset.mem_Icc, max_le_iff] at hk ⊢; omega,
      by simp only [S, Finset.mem_Icc, max_le_iff] at hk; omega⟩) fun y _ ↦ ?_
  have hnn : 0 ≤ (x : ℤ) + ((y : ℤ) - (x : ℤ)) := by omega
  have hnat : ((x : ℤ) + ((y : ℤ) - (x : ℤ))).toNat = y := by omega
  simp only [hnn, ↓reduceIte, extendZeroSeq_of_nonneg hnn, hnat]

private lemma range_fbToSeqEnd_eq :
    ((fbToSeqEnd (R := R)).range : Set (Module.End R (ℕ → R))) =
      {L : Module.End R (ℕ → R) | ∃ (n : ℕ) (a : ℤ → ℕ → R),
        L = ∑ k ∈ Finset.Icc (0 : ℤ) n, mulSeqEnd (a k) * shiftSeqEnd R ^ k.toNat +
            ∑ k ∈ Finset.Icc (1 : ℤ) n, mulSeqEnd (a (-k)) * adjShiftSeqEnd R ^ k.toNat} := by
  ext L; simp only [AlgHom.coe_range, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨M, rfl⟩
    obtain ⟨n, hn⟩ := Matrix.hasFiniteBandwidth_iff.mp
      ((Matrix.mem_finiteBandwidthSubalgebra_iff R).mp M.2)
    refine ⟨n, fun k x ↦ if 0 ≤ (x : ℤ) + k then M.1.entry x ((x : ℤ) + k).toNat else 0, ?_⟩
    ext f x; rw [sum_shiftSeqEnd_add_adjShiftSeqEnd_apply]
    exact (rcfToSeqEnd_apply_finsum M.1 f x).trans (sum_band_eq_sum_Icc n M.1.entry hn f x)
  · rintro ⟨n, a, rfl⟩
    let A : Matrix ℕ ℕ R := Matrix.of fun i j ↦
      if (j : ℤ) - (i : ℤ) ∈ Finset.Icc (-(n : ℤ)) n then a ((j : ℤ) - (i : ℤ)) i else 0
    have hAband : ∀ i j : ℕ, n < Int.natAbs ((j : ℤ) - (i : ℤ)) → A i j = 0 := fun i j hij ↦ by
      change (if (j : ℤ) - (i : ℤ) ∈ Finset.Icc (-(n : ℤ)) n then _ else 0) = 0
      simp [show (j : ℤ) - (i : ℤ) ∉ Finset.Icc (-(n : ℤ)) n by simp only [Finset.mem_Icc]; omega]
    have hA : A.HasFiniteBandwidth := Matrix.hasFiniteBandwidth_iff.mpr ⟨n, hAband⟩
    refine ⟨⟨hA.toRcfMatrix, (Matrix.mem_finiteBandwidthSubalgebra_iff R).mpr hA⟩, ?_⟩
    ext f x; rw [sum_shiftSeqEnd_add_adjShiftSeqEnd_apply]
    refine ((rcfToSeqEnd_apply_finsum hA.toRcfMatrix f x).trans
      (sum_band_eq_sum_Icc n A hAband f x)).trans (Finset.sum_congr rfl fun k hk ↦ ?_)
    by_cases hnn : 0 ≤ (x : ℤ) + k
    · simp only [hnn, ↓reduceIte]
      have hAeval : A x ((x : ℤ) + k).toNat = a k x := by
        change (if ((((x : ℤ) + k).toNat : ℤ) - (x : ℤ)) ∈ Finset.Icc (-(n : ℤ)) n
          then a ((((x : ℤ) + k).toNat : ℤ) - (x : ℤ)) x else 0) = a k x
        have hsub : ((((x : ℤ) + k).toNat : ℤ) - (x : ℤ)) = k := by omega
        simp only [hsub, hk, ↓reduceIte]
      rw [hAeval]
    · simp [hnn, extendZeroSeq_of_neg (not_le.mp hnn)]

end SeqEnd

section DiffSubalgebraExplicitR
variable (R : Type*) [CommRing R]

/-- The `R`-subalgebra of `Module.End R (ℕ → R)` consisting of finite-order difference operators
`∑_{k=0}^n a_k(x) δ^k + ∑_{k=1}^n a_{-k}(x) (δ^*)^k`. -/
def differenceSubalgebra : Subalgebra R (Module.End R (ℕ → R)) where
  carrier := {L : Module.End R (ℕ → R) | ∃ (n : ℕ) (a : ℤ → ℕ → R),
    L = ∑ k ∈ Finset.Icc (0 : ℤ) n, mulSeqEnd (a k) * shiftSeqEnd R ^ k.toNat +
        ∑ k ∈ Finset.Icc (1 : ℤ) n, mulSeqEnd (a (-k)) * adjShiftSeqEnd R ^ k.toNat}
  mul_mem' {x y} hx hy := by
    rw [← range_fbToSeqEnd_eq (R := R)] at hx hy ⊢
    exact (fbToSeqEnd (R := R)).range.mul_mem hx hy
  one_mem' := by rw [← range_fbToSeqEnd_eq (R := R)]; exact (fbToSeqEnd (R := R)).range.one_mem
  add_mem' {x y} hx hy := by
    rw [← range_fbToSeqEnd_eq (R := R)] at hx hy ⊢
    exact (fbToSeqEnd (R := R)).range.add_mem hx hy
  zero_mem' := by rw [← range_fbToSeqEnd_eq (R := R)]; exact (fbToSeqEnd (R := R)).range.zero_mem
  algebraMap_mem' r := by
    rw [← range_fbToSeqEnd_eq (R := R)]; exact (fbToSeqEnd (R := R)).range.algebraMap_mem r

end DiffSubalgebraExplicitR

section DiffOpsImplicitR
variable {R : Type*} [CommRing R]

theorem mem_differenceSubalgebra_iff {L : Module.End R (ℕ → R)} :
    L ∈ differenceSubalgebra R ↔
      ∃ (n : ℕ) (a : ℤ → ℕ → R),
        L = ∑ k ∈ Finset.Icc (0 : ℤ) n, mulSeqEnd (a k) * shiftSeqEnd R ^ k.toNat +
            ∑ k ∈ Finset.Icc (1 : ℤ) n, mulSeqEnd (a (-k)) * adjShiftSeqEnd R ^ k.toNat :=
  Iff.rfl

/-- Pointwise multiplication by `a : ℕ → R` as an element of `differenceSubalgebra R`. -/
def mulDiffOp (a : ℕ → R) : differenceSubalgebra R := ⟨mulSeqEnd a, 0, fun _ ↦ a, by simp⟩
theorem mulDiffOp_def (a : ℕ → R) : (mulDiffOp a).1 = mulSeqEnd a := rfl
@[simp, grind =] theorem coe_mulDiffOp (a : ℕ → R) :
    (mulDiffOp a : Module.End R (ℕ → R)) = mulSeqEnd a := rfl
@[simp, grind =] theorem mulDiffOp_apply (a f : ℕ → R) (x : ℕ) :
    (mulDiffOp a).1 f x = a x * f x := rfl
@[simp] theorem mulDiffOp_zero : mulDiffOp (0 : ℕ → R) = 0 := by ext f x; simp
@[simp] theorem mulDiffOp_one : mulDiffOp (1 : ℕ → R) = 1 := by ext f x; simp
theorem mulDiffOp_add (a b : ℕ → R) : mulDiffOp (a + b) = mulDiffOp a + mulDiffOp b := by
  ext f x; simp [add_mul]
theorem mulDiffOp_sub (a b : ℕ → R) : mulDiffOp (a - b) = mulDiffOp a - mulDiffOp b := by
  ext f x; simp [sub_mul]
theorem mulDiffOp_mul (a b : ℕ → R) : mulDiffOp (a * b) = mulDiffOp a * mulDiffOp b := by
  ext f x; simp [mul_assoc]
theorem mulDiffOp_const (c : R) :
    mulDiffOp (fun _ : ℕ ↦ c) = algebraMap R (differenceSubalgebra R) c := by
  ext f x; simp [Algebra.algebraMap_eq_smul_one]

end DiffOpsImplicitR

section DiffOpsExplicitR
variable (R : Type*) [CommRing R]

/-- The coordinate multiplication difference operator `x ↦ x * f x` in `differenceSubalgebra R`. -/
def coordDiffOp : differenceSubalgebra R := mulDiffOp fun x : ℕ ↦ (x : R)
theorem coordDiffOp_def : coordDiffOp R = mulDiffOp fun x : ℕ ↦ (x : R) := rfl

/-- The forward shift operator `δ` in `differenceSubalgebra R`. -/
def shiftDiffOp : differenceSubalgebra R :=
  ⟨shiftSeqEnd R, 1, fun k ↦ if k = 1 then 1 else 0, by
    have h01 : Finset.Icc (0 : ℤ) 1 = {0, 1} := by decide
    have h11 : Finset.Icc (1 : ℤ) 1 = {1} := by decide
    simp only [Nat.cast_one, h01, h11]; simp⟩

theorem shiftDiffOp_def : (shiftDiffOp R).1 = shiftSeqEnd R := rfl

/-- The adjoint backward shift operator `δ^*` in `differenceSubalgebra R`. -/
def adjShiftDiffOp : differenceSubalgebra R :=
  ⟨adjShiftSeqEnd R, 1, fun k ↦ if k = -1 then 1 else 0, by
    have h01 : Finset.Icc (0 : ℤ) 1 = {0, 1} := by decide
    have h11 : Finset.Icc (1 : ℤ) 1 = {1} := by decide
    simp only [Nat.cast_one, h01, h11]; simp⟩

theorem adjShiftDiffOp_def : (adjShiftDiffOp R).1 = adjShiftSeqEnd R := rfl

end DiffOpsExplicitR

section DiffOpsIdentities
variable {R : Type*} [CommRing R]

@[simp, grind =] theorem coordDiffOp_apply (f : ℕ → R) (x : ℕ) :
    (coordDiffOp R).1 f x = (x : R) * f x := rfl
theorem coordDiffOp_add_one : coordDiffOp R + 1 = mulDiffOp fun x : ℕ ↦ (x : R) + 1 := by
  ext f x; simp [add_mul]
@[simp, grind =] theorem coe_shiftDiffOp :
    (shiftDiffOp R : Module.End R (ℕ → R)) = shiftSeqEnd R := rfl
@[simp, grind =] theorem shiftDiffOp_apply (f : ℕ → R) (x : ℕ) :
    (shiftDiffOp R).1 f x = f (x + 1) := rfl
@[simp, grind =] theorem coe_adjShiftDiffOp :
    (adjShiftDiffOp R : Module.End R (ℕ → R)) = adjShiftSeqEnd R := rfl
@[simp, grind =] theorem adjShiftDiffOp_apply (f : ℕ → R) (x : ℕ) :
    (adjShiftDiffOp R).1 f x = if x = 0 then 0 else f (x - 1) := rfl

/-- Right-inverse identity `δ δ^* = 1` in `differenceSubalgebra R`. -/
@[simp] theorem shiftDiffOp_mul_adjShiftDiffOp : shiftDiffOp R * adjShiftDiffOp R = 1 := by
  ext f x; change shiftSeqEnd R (adjShiftSeqEnd R f) x = f x; simp

/-- Commutation rule `δ a(x) = a(x + 1) δ` in `differenceSubalgebra R`. -/
theorem shiftDiffOp_mul_mulDiffOp (a : ℕ → R) :
    shiftDiffOp R * mulDiffOp a = mulDiffOp (fun x ↦ a (x + 1)) * shiftDiffOp R := by
  ext f x
  change shiftSeqEnd R (mulSeqEnd a f) x = mulSeqEnd (fun y ↦ a (y + 1)) (shiftSeqEnd R f) x
  simp

/-- Commutation rule `δ^* a(x + 1) = a(x) δ^*` in `differenceSubalgebra R`. -/
theorem adjShiftDiffOp_mul_mulDiffOp_shift (a : ℕ → R) :
    adjShiftDiffOp R * mulDiffOp (fun x ↦ a (x + 1)) = mulDiffOp a * adjShiftDiffOp R := by
  ext f x
  change adjShiftSeqEnd R (mulSeqEnd (fun y ↦ a (y + 1)) f) x =
    mulSeqEnd a (adjShiftSeqEnd R f) x
  by_cases hx : x = 0
  · subst hx; simp
  · simp [hx, Nat.sub_add_cancel (Nat.pos_of_ne_zero hx)]

/-- Coordinate shift commutation rule `δ x = (x + 1) δ` in `differenceSubalgebra R`. -/
theorem shiftDiffOp_mul_coordDiffOp :
    shiftDiffOp R * coordDiffOp R = (coordDiffOp R + 1) * shiftDiffOp R := by
  nth_rw 1 [coordDiffOp_def]
  rw [shiftDiffOp_mul_mulDiffOp, coordDiffOp_add_one]
  simp only [Nat.cast_add, Nat.cast_one]

/-- Adjoint coordinate shift commutation rule `δ^* (x + 1) = x δ^*` in `differenceSubalgebra R`. -/
theorem adjShiftDiffOp_mul_coordDiffOp_add_one :
    adjShiftDiffOp R * (coordDiffOp R + 1) = coordDiffOp R * adjShiftDiffOp R := by
  rw [coordDiffOp_add_one, coordDiffOp_def]
  simpa only [Nat.cast_add, Nat.cast_one] using
    adjShiftDiffOp_mul_mulDiffOp_shift (fun x : ℕ ↦ (x : R))

/-! ### 2. Semi-infinite matrix representation, diagonal coefficients, and `*`-anti-involution -/

/-- The semi-infinite matrix representation `π(L)` of a difference operator `L`, with `(i, j)`-entry
`L(e_j)(i)`. -/
def diffOpMatrix (L : differenceSubalgebra R) : Matrix ℕ ℕ R :=
  Matrix.of fun i j ↦ L.1 (Pi.single j 1) i

theorem diffOpMatrix_def (L : differenceSubalgebra R) :
    diffOpMatrix L = Matrix.of fun i j ↦ L.1 (Pi.single j 1) i := rfl
@[simp, grind =] theorem diffOpMatrix_apply (L : differenceSubalgebra R) (i j : ℕ) :
    diffOpMatrix L i j = L.1 (Pi.single j 1) i := rfl

end DiffOpsIdentities

end

public section

section RcfAlgEquivOpaque
variable (R : Type*) [CommRing R]

/-- Bundled `R`-algebra equivalence between `differenceSubalgebra R` and
`Matrix.finiteBandwidthSubalgebra R`. -/
noncomputable def diffOpRcfAlgEquiv :
    differenceSubalgebra R ≃ₐ[R] Matrix.finiteBandwidthSubalgebra R :=
  (Subalgebra.equivOfEq (fbToSeqEnd (R := R)).range (differenceSubalgebra R)
    (Subalgebra.ext fun L ↦ Set.ext_iff.mp range_fbToSeqEnd_eq L)).symm.trans
    (AlgEquiv.ofInjective (fbToSeqEnd (R := R)) fbToSeqEnd_injective).symm

end RcfAlgEquivOpaque

section MatrixRep
variable {R : Type*} [CommRing R]

private lemma fbToSeqEnd_diffOpRcfAlgEquiv (L : differenceSubalgebra R) :
    fbToSeqEnd (diffOpRcfAlgEquiv R L) = L.1 := by
  rw [diffOpRcfAlgEquiv, AlgEquiv.trans_apply]
  exact congr_arg Subtype.val
    ((AlgEquiv.ofInjective (fbToSeqEnd (R := R)) fbToSeqEnd_injective).apply_symm_apply _)

@[simp, grind =] theorem entry_diffOpRcfAlgEquiv (L : differenceSubalgebra R) :
    (diffOpRcfAlgEquiv R L).1.entry = diffOpMatrix L := by
  ext i j; rw [diffOpMatrix_apply, ← fbToSeqEnd_diffOpRcfAlgEquiv L]
  exact (rcfToSeqEnd_single_apply (diffOpRcfAlgEquiv R L).1 i j).symm

@[simp, grind =] theorem diffOpMatrix_symm_diffOpRcfAlgEquiv
    (M : Matrix.finiteBandwidthSubalgebra R) :
    diffOpMatrix ((diffOpRcfAlgEquiv R).symm M) = M.1.entry := by
  rw [← entry_diffOpRcfAlgEquiv, AlgEquiv.apply_symm_apply]

/-- The matrix representation `diffOpMatrix` is injective on `differenceSubalgebra R`. -/
theorem diffOpMatrix_injective : Function.Injective (diffOpMatrix (R := R)) := fun L₁ L₂ h ↦ by
  apply (diffOpRcfAlgEquiv R).injective; apply Subtype.ext; apply Matrix.RcfMatrix.ext; intro i j
  have h' : (diffOpRcfAlgEquiv R L₁).1.entry = (diffOpRcfAlgEquiv R L₂).1.entry := by
    rw [entry_diffOpRcfAlgEquiv, entry_diffOpRcfAlgEquiv, h]
  exact congr_fun (congr_fun h' i) j

/-- Every difference operator matrix `π(L)` has finite bandwidth. -/
theorem hasFiniteBandwidth_diffOpMatrix (L : differenceSubalgebra R) :
    (diffOpMatrix L).HasFiniteBandwidth := by
  rw [← entry_diffOpRcfAlgEquiv]
  exact (Matrix.mem_finiteBandwidthSubalgebra_iff R).mp (diffOpRcfAlgEquiv R L).2

/-- Every difference operator matrix `π(L)` is row-finite. -/
theorem isRowFiniteMatrix_diffOpMatrix (L : differenceSubalgebra R) :
    (diffOpMatrix L).IsRowFiniteMatrix :=
  (hasFiniteBandwidth_diffOpMatrix L).isRowFiniteMatrix

/-- Every difference operator matrix `π(L)` is column-finite. -/
theorem isColFiniteMatrix_diffOpMatrix (L : differenceSubalgebra R) :
    (diffOpMatrix L).IsColFiniteMatrix :=
  (hasFiniteBandwidth_diffOpMatrix L).isColFiniteMatrix

/-- `diffOpMatrix` sends operator multiplication to `Matrix.semiInfMul`. -/
theorem diffOpMatrix_mul (L₁ L₂ : differenceSubalgebra R) :
    diffOpMatrix (L₁ * L₂) = Matrix.semiInfMul (diffOpMatrix L₁) (diffOpMatrix L₂) := by
  rw [← entry_diffOpRcfAlgEquiv, map_mul, Subalgebra.coe_mul,
    Matrix.RcfMatrix.entry_mul_eq_semiInfMul, entry_diffOpRcfAlgEquiv, entry_diffOpRcfAlgEquiv]

@[simp] theorem diffOpMatrix_zero : diffOpMatrix (0 : differenceSubalgebra R) = 0 := by
  ext i j; simp
@[simp] theorem diffOpMatrix_one : diffOpMatrix (1 : differenceSubalgebra R) = 1 := by
  ext i j; simp only [diffOpMatrix_apply, Subalgebra.coe_one, one_apply_eq_self, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

@[simp] theorem diffOpMatrix_add (L₁ L₂ : differenceSubalgebra R) :
    diffOpMatrix (L₁ + L₂) = diffOpMatrix L₁ + diffOpMatrix L₂ := by ext i j; simp
@[simp] theorem diffOpMatrix_sub (L₁ L₂ : differenceSubalgebra R) :
    diffOpMatrix (L₁ - L₂) = diffOpMatrix L₁ - diffOpMatrix L₂ := by ext i j; simp
@[simp] theorem diffOpMatrix_neg (L : differenceSubalgebra R) :
    diffOpMatrix (-L) = -diffOpMatrix L := by ext i j; simp
@[simp] theorem diffOpMatrix_smul (c : R) (L : differenceSubalgebra R) :
    diffOpMatrix (c • L) = c • diffOpMatrix L := by ext i j; simp
theorem diffOpMatrix_algebraMap (c : R) :
    diffOpMatrix (algebraMap R (differenceSubalgebra R) c) = c • (1 : Matrix ℕ ℕ R) := by
  rw [Algebra.algebraMap_eq_smul_one, diffOpMatrix_smul, diffOpMatrix_one]

/-- The action of a difference operator `L` on `f : ℕ → R` agrees with the semi-infinite
matrix-vector product `∑ᶠ y, π(L)_{x, y} f(y)`. -/
theorem diffOp_apply_eq_finsum (L : differenceSubalgebra R) (f : ℕ → R) (x : ℕ) :
    L.1 f x = ∑ᶠ y : ℕ, diffOpMatrix L x y * f y := by
  rw [← fbToSeqEnd_diffOpRcfAlgEquiv L]
  exact (rcfToSeqEnd_apply_finsum (diffOpRcfAlgEquiv R L).1 f x).trans
    (finsum_congr fun _ ↦ by rw [entry_diffOpRcfAlgEquiv])

private lemma diffOpMatrix_star_aux (L : differenceSubalgebra R) :
    diffOpMatrix ((diffOpRcfAlgEquiv R).symm
      ⟨(diffOpRcfAlgEquiv R L).1.transpose,
        Matrix.transpose_mem_finiteBandwidthSubalgebra R (diffOpRcfAlgEquiv R L).2⟩) =
      (diffOpMatrix L)ᵀ := by
  ext i j
  rw [diffOpMatrix_symm_diffOpRcfAlgEquiv, Matrix.RcfMatrix.entry_transpose,
    entry_diffOpRcfAlgEquiv, Matrix.transpose_apply]

/-- The transpose `*`-anti-involution on `differenceSubalgebra R`, transporting matrix transposition
across `diffOpRcfAlgEquiv R`. -/
noncomputable instance instStarRingDifferenceSubalgebra : StarRing (differenceSubalgebra R) where
  star L := (diffOpRcfAlgEquiv R).symm
    ⟨(diffOpRcfAlgEquiv R L).1.transpose,
      Matrix.transpose_mem_finiteBandwidthSubalgebra R (diffOpRcfAlgEquiv R L).2⟩
  star_involutive L := diffOpMatrix_injective <| by
    rw [diffOpMatrix_star_aux, diffOpMatrix_star_aux, Matrix.transpose_transpose]
  star_mul L₁ L₂ := diffOpMatrix_injective <| by
    rw [diffOpMatrix_star_aux, diffOpMatrix_mul, Matrix.transpose_semiInfMul,
      diffOpMatrix_mul, diffOpMatrix_star_aux, diffOpMatrix_star_aux]
  star_add L₁ L₂ := diffOpMatrix_injective <| by
    rw [diffOpMatrix_star_aux, diffOpMatrix_add, Matrix.transpose_add,
      diffOpMatrix_add, diffOpMatrix_star_aux, diffOpMatrix_star_aux]

/-- The matrix representation of `star L` is the transpose of `π(L)`. -/
@[simp] theorem diffOpMatrix_star (L : differenceSubalgebra R) :
    diffOpMatrix (star L) = (diffOpMatrix L)ᵀ :=
  diffOpMatrix_star_aux L

end MatrixRep

end

@[expose] public section

section MatrixEntriesAndCoeffs
variable {R : Type*} [CommRing R]

/-- Entry formula for `π(L)` when `L` is presented in standard band-`n` form. -/
theorem diffOpMatrix_apply_of_eq_sum {L : differenceSubalgebra R} {n : ℕ} {a : ℤ → ℕ → R}
    (hL : L.1 = ∑ k ∈ Finset.Icc (0 : ℤ) n, mulSeqEnd (a k) * shiftSeqEnd R ^ k.toNat +
      ∑ k ∈ Finset.Icc (1 : ℤ) n, mulSeqEnd (a (-k)) * adjShiftSeqEnd R ^ k.toNat)
    (i j : ℕ) :
    diffOpMatrix L i j =
      if (j : ℤ) - (i : ℤ) ∈ Finset.Icc (-(n : ℤ)) n then a ((j : ℤ) - (i : ℤ)) i else 0 := by
  rw [diffOpMatrix_apply, hL, sum_shiftSeqEnd_add_adjShiftSeqEnd_apply]
  by_cases hmem : (j : ℤ) - (i : ℤ) ∈ Finset.Icc (-(n : ℤ)) n
  · simp only [hmem, ↓reduceIte]
    rw [Finset.sum_eq_single ((j : ℤ) - (i : ℤ))]
    · rw [extendZeroSeq_of_nonneg (by omega),
        show ((i : ℤ) + ((j : ℤ) - (i : ℤ))).toNat = j by omega, Pi.single_eq_same, mul_one]
    · intro k _ hk
      by_cases hnn : 0 ≤ (i : ℤ) + k
      · rw [extendZeroSeq_of_nonneg hnn, Pi.single_eq_of_ne (by omega), mul_zero]
      · rw [extendZeroSeq_of_neg (not_le.mp hnn), mul_zero]
    · intro hnot; exact (hnot hmem).elim
  · simp only [hmem, ↓reduceIte]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hne : k ≠ (j : ℤ) - (i : ℤ) := fun heq ↦ hmem (heq ▸ hk)
    by_cases hnn : 0 ≤ (i : ℤ) + k
    · rw [extendZeroSeq_of_nonneg hnn, Pi.single_eq_of_ne (by omega), mul_zero]
    · rw [extendZeroSeq_of_neg (not_le.mp hnn), mul_zero]

theorem diffOpMatrix_mulDiffOp_apply (a : ℕ → R) (i j : ℕ) :
    diffOpMatrix (mulDiffOp a) i j = if i = j then a i else 0 := by
  rw [diffOpMatrix_apply, mulDiffOp_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

theorem diffOpMatrix_shiftDiffOp_apply (i j : ℕ) :
    diffOpMatrix (shiftDiffOp R) i j = if i + 1 = j then 1 else 0 := by
  rw [diffOpMatrix_apply, shiftDiffOp_apply]
  by_cases hij : i + 1 = j
  · subst hij; simp
  · simp [hij]

theorem diffOpMatrix_adjShiftDiffOp_apply (i j : ℕ) :
    diffOpMatrix (adjShiftDiffOp R) i j = if j + 1 = i then 1 else 0 := by
  rw [diffOpMatrix_apply, adjShiftDiffOp_apply]
  by_cases hi : i = 0
  · subst hi; simp
  · simp only [hi, ↓reduceIte]
    by_cases hij : j + 1 = i
    · subst hij; simp
    · simp [hij, Pi.single_eq_of_ne (show i - 1 ≠ j by omega)]

@[simp] theorem star_mulDiffOp (a : ℕ → R) : star (mulDiffOp a) = mulDiffOp a :=
  diffOpMatrix_injective <| Matrix.ext fun i j ↦ by
    rw [diffOpMatrix_star, Matrix.transpose_apply, diffOpMatrix_mulDiffOp_apply,
      diffOpMatrix_mulDiffOp_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]

@[simp] theorem star_coordDiffOp : star (coordDiffOp R) = coordDiffOp R := star_mulDiffOp _

@[simp] theorem star_shiftDiffOp : star (shiftDiffOp R) = adjShiftDiffOp R :=
  diffOpMatrix_injective <| Matrix.ext fun i j ↦ by
    rw [diffOpMatrix_star, Matrix.transpose_apply, diffOpMatrix_shiftDiffOp_apply,
      diffOpMatrix_adjShiftDiffOp_apply]

@[simp] theorem star_adjShiftDiffOp : star (adjShiftDiffOp R) = shiftDiffOp R := by
  rw [← star_shiftDiffOp, star_star]

theorem star_smul_diffOp (c : R) (L : differenceSubalgebra R) : star (c • L) = c • star L :=
  diffOpMatrix_injective <| by
    rw [diffOpMatrix_star, diffOpMatrix_smul, Matrix.transpose_smul, diffOpMatrix_smul,
      diffOpMatrix_star]

/-- The normalized `k`-th diagonal coefficient sequence `a_k(x)` of a difference operator `L`,
vanishing whenever `x + k < 0`. -/
def diffOpCoeff (L : differenceSubalgebra R) (k : ℤ) (x : ℕ) : R :=
  if 0 ≤ (x : ℤ) + k then diffOpMatrix L x ((x : ℤ) + k).toNat else 0

theorem diffOpCoeff_def (L : differenceSubalgebra R) (k : ℤ) (x : ℕ) :
    diffOpCoeff L k x =
      if 0 ≤ (x : ℤ) + k then diffOpMatrix L x ((x : ℤ) + k).toNat else 0 := rfl

@[simp, grind =] theorem diffOpCoeff_natCast (L : differenceSubalgebra R) (k x : ℕ) :
    diffOpCoeff L (k : ℤ) x = diffOpMatrix L x (x + k) := by
  rw [diffOpCoeff_def]
  simp only [show 0 ≤ (x : ℤ) + (k : ℤ) by omega, ↓reduceIte,
    show ((x : ℤ) + (k : ℤ)).toNat = x + k by omega]

/-- Boundary vanishing of negative-index diagonal coefficients: `a_{-n}(x) = 0` for `x < n`. -/
@[simp, grind =] theorem diffOpCoeff_neg_of_lt (L : differenceSubalgebra R) {n x : ℕ}
    (hx : x < n) : diffOpCoeff L (-(n : ℤ)) x = 0 := by
  rw [diffOpCoeff_def]; simp [show ¬ 0 ≤ (x : ℤ) + -(n : ℤ) by omega]

theorem diffOpCoeff_neg_of_le (L : differenceSubalgebra R) {n x : ℕ} (hx : n ≤ x) :
    diffOpCoeff L (-(n : ℤ)) x = diffOpMatrix L x (x - n) := by
  rw [diffOpCoeff_def]
  simp only [show 0 ≤ (x : ℤ) + -(n : ℤ) by omega, ↓reduceIte,
    show ((x : ℤ) + -(n : ℤ)).toNat = x - n by omega]

/-- Recovery of `diffOpMatrix L` entries from `diffOpCoeff L`. -/
theorem diffOpMatrix_eq_diffOpCoeff (L : differenceSubalgebra R) (i j : ℕ) :
    diffOpMatrix L i j = diffOpCoeff L ((j : ℤ) - (i : ℤ)) i := by
  rw [diffOpCoeff_def]
  simp only [show 0 ≤ (i : ℤ) + ((j : ℤ) - (i : ℤ)) by omega, ↓reduceIte,
    show ((i : ℤ) + ((j : ℤ) - (i : ℤ))).toNat = j by omega]

@[simp] theorem diffOpCoeff_zero (k : ℤ) (x : ℕ) :
    diffOpCoeff (0 : differenceSubalgebra R) k x = 0 := by simp [diffOpCoeff_def]
@[simp] theorem diffOpCoeff_add (L₁ L₂ : differenceSubalgebra R) (k : ℤ) (x : ℕ) :
    diffOpCoeff (L₁ + L₂) k x = diffOpCoeff L₁ k x + diffOpCoeff L₂ k x := by
  by_cases hnn : 0 ≤ (x : ℤ) + k <;> simp [diffOpCoeff_def, hnn]
@[simp] theorem diffOpCoeff_sub (L₁ L₂ : differenceSubalgebra R) (k : ℤ) (x : ℕ) :
    diffOpCoeff (L₁ - L₂) k x = diffOpCoeff L₁ k x - diffOpCoeff L₂ k x := by
  by_cases hnn : 0 ≤ (x : ℤ) + k <;> simp [diffOpCoeff_def, hnn]
@[simp] theorem diffOpCoeff_smul (c : R) (L : differenceSubalgebra R) (k : ℤ) (x : ℕ) :
    diffOpCoeff (c • L) k x = c * diffOpCoeff L k x := by
  by_cases hnn : 0 ≤ (x : ℤ) + k <;> simp [diffOpCoeff_def, hnn]
@[simp] theorem diffOpCoeff_sum {ι : Type*} (s : Finset ι) (F : ι → differenceSubalgebra R)
    (k : ℤ) (x : ℕ) : diffOpCoeff (∑ i ∈ s, F i) k x = ∑ i ∈ s, diffOpCoeff (F i) k x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]
@[simp] theorem diffOpCoeff_mulDiffOp_mul_shiftDiffOp_pow (a : ℕ → R) (m : ℕ) (k : ℤ) (x : ℕ) :
    diffOpCoeff (mulDiffOp a * shiftDiffOp R ^ m) k x = if k = (m : ℤ) then a x else 0 := by
  rw [diffOpCoeff_def]
  by_cases hnn : 0 ≤ (x : ℤ) + k
  · simp only [hnn, ↓reduceIte, diffOpMatrix_apply, Subalgebra.coe_mul, SubmonoidClass.coe_pow,
      mul_apply_eq_comp, coe_mulDiffOp, coe_shiftDiffOp, mulSeqEnd_apply, shiftSeqEnd_pow_apply]
    by_cases hkm : k = (m : ℤ)
    · subst hkm; rw [show ((x : ℤ) + (m : ℤ)).toNat = x + m by omega]; simp
    · simp [hkm, Pi.single_eq_of_ne (show x + m ≠ ((x : ℤ) + k).toNat by omega)]
  · simp [hnn, show k ≠ (m : ℤ) by omega]

/-- Extensionality of difference operators by their normalized diagonal coefficients. -/
theorem diffOp_ext_coeff {L₁ L₂ : differenceSubalgebra R}
    (h : ∀ k x, diffOpCoeff L₁ k x = diffOpCoeff L₂ k x) : L₁ = L₂ :=
  diffOpMatrix_injective <| Matrix.ext fun i j ↦ by
    rw [diffOpMatrix_eq_diffOpCoeff, diffOpMatrix_eq_diffOpCoeff, h]

/-- Every difference operator has finite diagonal support: `diffOpCoeff L k = 0` for `|k| > m`. -/
theorem exists_bandwidth_diffOpCoeff (L : differenceSubalgebra R) :
    ∃ m : ℕ, ∀ k : ℤ, m < k.natAbs → diffOpCoeff L k = 0 := by
  obtain ⟨m, hm⟩ := Matrix.hasFiniteBandwidth_iff.mp (hasFiniteBandwidth_diffOpMatrix L)
  refine ⟨m, fun k hk ↦ funext fun x ↦ ?_⟩
  rw [diffOpCoeff_def]; split_ifs with hnn
  · exact hm x ((x : ℤ) + k).toNat (by omega)
  · rfl

end MatrixEntriesAndCoeffs

end

public section

section CoeffReconstruction
variable {R : Type*} [CommRing R]

/-- Action of `L` expressed as a finite sum against `diffOpCoeff L` for any bandwidth bound `m`. -/
theorem diffOp_apply_eq_sum_diffOpCoeff {L : differenceSubalgebra R} {m : ℕ}
    (hm : ∀ k : ℤ, m < k.natAbs → diffOpCoeff L k = 0) (f : ℕ → R) (x : ℕ) :
    L.1 f x = ∑ k ∈ Finset.Icc (-(m : ℤ)) m, diffOpCoeff L k x * extendZeroSeq f ((x : ℤ) + k) := by
  have hband : ∀ i j : ℕ, m < Int.natAbs ((j : ℤ) - (i : ℤ)) → diffOpMatrix L i j = 0 := by
    intro i j hij
    rw [diffOpMatrix_eq_diffOpCoeff, congr_fun (hm ((j : ℤ) - (i : ℤ)) hij) i, Pi.zero_apply]
  exact (diffOp_apply_eq_finsum L f x).trans (sum_band_eq_sum_Icc m (diffOpMatrix L) hband f x)

/-- Canonical reconstruction of `L` from `diffOpCoeff L` for any bandwidth bound `m`. -/
theorem eq_sum_diffOpCoeff_of_bound {L : differenceSubalgebra R} {m : ℕ}
    (hm : ∀ k : ℤ, m < k.natAbs → diffOpCoeff L k = 0) :
    L = ∑ k ∈ Finset.Icc (0 : ℤ) m, mulDiffOp (diffOpCoeff L k) * shiftDiffOp R ^ k.toNat +
        ∑ k ∈ Finset.Icc (1 : ℤ) m,
          mulDiffOp (diffOpCoeff L (-k)) * adjShiftDiffOp R ^ k.toNat := by
  apply Subtype.ext; ext f x; rw [diffOp_apply_eq_sum_diffOpCoeff hm]
  have hcoe1 :
      (∑ k ∈ Finset.Icc (0 : ℤ) m, mulDiffOp (diffOpCoeff L k) * shiftDiffOp R ^ k.toNat).1 =
        ∑ k ∈ Finset.Icc (0 : ℤ) m, mulSeqEnd (diffOpCoeff L k) * shiftSeqEnd R ^ k.toNat := by
    rw [AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Subalgebra.coe_mul, SubmonoidClass.coe_pow, coe_mulDiffOp, coe_shiftDiffOp]
  have hcoe2 :
      (∑ k ∈ Finset.Icc (1 : ℤ) m,
        mulDiffOp (diffOpCoeff L (-k)) * adjShiftDiffOp R ^ k.toNat).1 =
        ∑ k ∈ Finset.Icc (1 : ℤ) m,
          mulSeqEnd (diffOpCoeff L (-k)) * adjShiftSeqEnd R ^ k.toNat := by
    rw [AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Subalgebra.coe_mul, SubmonoidClass.coe_pow, coe_mulDiffOp, coe_adjShiftDiffOp]
  rw [Subalgebra.coe_add, hcoe1, hcoe2, sum_shiftSeqEnd_add_adjShiftSeqEnd_apply]

/-- Canonical finite-sum decomposition of any difference operator in terms of `diffOpCoeff L`. -/
theorem exists_eq_sum_diffOpCoeff (L : differenceSubalgebra R) :
    ∃ m : ℕ,
      L = ∑ k ∈ Finset.Icc (0 : ℤ) m, mulDiffOp (diffOpCoeff L k) * shiftDiffOp R ^ k.toNat +
          ∑ k ∈ Finset.Icc (1 : ℤ) m,
            mulDiffOp (diffOpCoeff L (-k)) * adjShiftDiffOp R ^ k.toNat := by
  obtain ⟨m, hm⟩ := exists_bandwidth_diffOpCoeff L
  exact ⟨m, eq_sum_diffOpCoeff_of_bound hm⟩

end CoeffReconstruction

end

end Papers.arxiv_2407_21680
