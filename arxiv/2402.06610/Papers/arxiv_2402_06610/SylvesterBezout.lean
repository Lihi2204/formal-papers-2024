module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoon Hong, Irina A. Kogan, "Equi-affine
   minimal-degree moving frames for polynomial curves", arXiv:2402.06610 (v2),
   https://arxiv.org/abs/2402.06610. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Lattice.Nat
public import Papers.arxiv_2402_06610.Defs
public import Papers.arxiv_2402_06610.SylvesterMatrix

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Finset.Max
import Papers.arxiv_2402_06610.GenericCurves

/-!
# Bézout Vectors, Sylvester Correspondence, and Degree Invariance

Formalization of `def-bez`, Appendix `ssect-bez` (`lem-bez`, `thm-bez`), and Section `subs-mind`
degree-invariance results (`lem-deg-inv`, `cor-deg-inv`, `lem-bez-deg-inv`) of Hong and Kogan
(`arXiv:2402.06610v2`), using standard Lean axioms only.

## Main declarations

- `IsBezoutVector`, `IsNormalizedBezoutVector`, `IsMinDegBezoutVector`: Bézout vector
  definitions (`def-bez`) with normalization and coprimality API (`normalizeBezout`,
  `vecGcd_eq_one_of_isBezoutVector`).
- `stdBasisZero`, `lem_bez_sharp`, `lem_bez_flat`, `lem_bez`: correspondence between bounded-degree
  normalized Bézout vectors and solutions to `sylvesterMatrix v d *ᵥ h = stdBasisZero`
  (`lem-bez`).
- `minBezoutCoeffVec`, `minBezoutVec`, `thm_bez`, `thm_bez_dim_erratum`,
  `exists_minDegBezoutVector`, `minBezoutDeg`: construction of a minimal-degree Bézout vector via
  pivotal columns of `sylvesterMatrix v d` (`thm-bez`), explicit witness of the `K^{2d+1}` vs.
  `K^{n(d+1)}` ambient-dimension typo in `\label{thm-bez}`, and minimal Bézout degree API.
- `lem_deg_inv`, `cor_deg_inv`, `lem_bez_deg_inv`: invariance of polynomial vector degree,
  matrix degree, and minimal Bézout degree under the `SL_n(K) × K` action (`lem-deg-inv`,
  `cor-deg-inv`, `lem-bez-deg-inv`).

## Source correspondence

Corresponds to `arXiv:2402.06610v2` (`arXiv-2024-07-11.tex`), `\label{def-bez}`,
`\label{lem-deg-inv}`, `\label{cor-deg-inv}`, `\label{lem-bez-deg-inv}`, `\label{ssect-bez}`,
`\label{eq-bezA}`, `\label{lem-bez}`, `\label{eq-e1comb}`, and `\label{thm-bez}`.

-/

public section

namespace Papers.arxiv_2402_06610

open Polynomial Matrix

noncomputable section

section BezoutDefinitions

variable {K : Type*} [Field K]

/-- A polynomial vector `b ∈ K[t]^n` is a Bézout vector of `w` (`def-bez`) if
`⟨w, b⟩ = λ * gcd(w)` for some nonzero scalar `λ ∈ K`. -/
def IsBezoutVector {n : ℕ} (w b : Fin n → K[X]) : Prop :=
  ∃ lam : K, lam ≠ 0 ∧ vecDot w b = C lam * vecGcd w

theorem isBezoutVector_def {n : ℕ} (w b : Fin n → K[X]) :
    IsBezoutVector w b ↔ ∃ lam : K, lam ≠ 0 ∧ vecDot w b = C lam * vecGcd w := by
  unfold IsBezoutVector
  rfl

/-- A polynomial vector `b ∈ K[t]^n` is a normalized Bézout vector of `w` (`def-bez`) if
`⟨w, b⟩ = gcd(w)`. -/
def IsNormalizedBezoutVector {n : ℕ} (w b : Fin n → K[X]) : Prop :=
  vecDot w b = vecGcd w

theorem isNormalizedBezoutVector_def {n : ℕ} (w b : Fin n → K[X]) :
    IsNormalizedBezoutVector w b ↔ vecDot w b = vecGcd w := by
  unfold IsNormalizedBezoutVector
  rfl

/-- A Bézout vector `b` of `w` has minimal degree (`def-bez`) if `vecDeg b ≤ vecDeg b'` for
every Bézout vector `b'` of `w`. -/
def IsMinDegBezoutVector {n : ℕ} (w b : Fin n → K[X]) : Prop :=
  IsBezoutVector w b ∧ ∀ b' : Fin n → K[X], IsBezoutVector w b' → vecDeg b ≤ vecDeg b'

theorem isMinDegBezoutVector_def {n : ℕ} (w b : Fin n → K[X]) :
    IsMinDegBezoutVector w b ↔
      IsBezoutVector w b ∧ ∀ b' : Fin n → K[X], IsBezoutVector w b' → vecDeg b ≤ vecDeg b' := by
  unfold IsMinDegBezoutVector
  rfl

lemma IsNormalizedBezoutVector.isBezoutVector {n : ℕ} {w b : Fin n → K[X]}
    (h : IsNormalizedBezoutVector w b) : IsBezoutVector w b := by
  rw [isNormalizedBezoutVector_def] at h
  rw [isBezoutVector_def]
  exact ⟨1, one_ne_zero, by rw [C_1, one_mul, h]⟩

lemma isNormalizedBezoutVector_of_vecGcd_eq_one {n : ℕ} {w b : Fin n → K[X]}
    (hw : vecGcd w = 1) : IsNormalizedBezoutVector w b ↔ vecDot w b = 1 := by
  rw [isNormalizedBezoutVector_def, hw]

lemma vecDeg_smul {n : ℕ} {c : K} (hc : c ≠ 0) (b : Fin n → K[X]) :
    vecDeg (c • b) = vecDeg b := by
  simp only [vecDeg_def]
  congr 1
  funext i
  change (c • b i).natDegree = (b i).natDegree
  rw [Polynomial.smul_eq_C_mul]
  by_cases hbi : b i = 0
  · simp [hbi]
  · rw [Polynomial.natDegree_mul (C_ne_zero.mpr hc) hbi, natDegree_C, zero_add]

lemma vecDot_smul_right {n : ℕ} (w b : Fin n → K[X]) (c : K) :
    vecDot w (c • b) = C c * vecDot w b := by
  simp only [vecDot_def, Pi.smul_apply, Polynomial.smul_eq_C_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

lemma isBezoutVector_smul {n : ℕ} {w b : Fin n → K[X]} {c : K} (hc : c ≠ 0)
    (h : IsBezoutVector w b) : IsBezoutVector w (c • b) := by
  rw [isBezoutVector_def] at h ⊢
  rcases h with ⟨lam, hlam, hdot⟩
  refine ⟨c * lam, mul_ne_zero hc hlam, ?_⟩
  rw [vecDot_smul_right, hdot, C_mul, mul_assoc]

lemma isMinDegBezoutVector_smul {n : ℕ} {w b : Fin n → K[X]} {c : K} (hc : c ≠ 0)
    (h : IsMinDegBezoutVector w b) : IsMinDegBezoutVector w (c • b) := by
  rw [isMinDegBezoutVector_def] at h ⊢
  refine ⟨isBezoutVector_smul hc h.1, fun b' hb' ↦ ?_⟩
  rw [vecDeg_smul hc]
  exact h.2 b' hb'

/-- Any Bézout vector can be scaled by a nonzero constant to a normalized Bézout vector of the
same degree, preserving minimality of degree (`def-bez`). -/
theorem normalizeBezout {n : ℕ} {w b : Fin n → K[X]} (h : IsBezoutVector w b) :
    ∃ lam : K, lam ≠ 0 ∧ IsNormalizedBezoutVector w (lam⁻¹ • b) ∧
      vecDeg (lam⁻¹ • b) = vecDeg b ∧
      (IsMinDegBezoutVector w b → IsMinDegBezoutVector w (lam⁻¹ • b)) := by
  rw [isBezoutVector_def] at h
  rcases h with ⟨lam, hlam, hdot⟩
  have hinv : lam⁻¹ ≠ 0 := inv_ne_zero hlam
  refine ⟨lam, hlam, ?_, vecDeg_smul hinv b, fun hmin ↦ isMinDegBezoutVector_smul hinv hmin⟩
  rw [isNormalizedBezoutVector_def, vecDot_smul_right, hdot, ← mul_assoc, ← C_mul,
    inv_mul_cancel₀ hlam, C_1, one_mul]

lemma neZero_of_vecGcd_eq_one {n : ℕ} {v : Fin n → K[X]} (hgcd : vecGcd v = 1) : NeZero n := by
  refine ⟨fun hn ↦ ?_⟩
  subst hn
  have hv0 : v = 0 := funext fun i ↦ Fin.elim0 i
  rw [(vecGcd_eq_zero_iff v).mpr hv0] at hgcd
  exact zero_ne_one hgcd

lemma vecGcd_eq_one_of_vecDot_eq_C {n : ℕ} {w b : Fin n → K[X]} {lam : K} (hlam : lam ≠ 0)
    (hdot : vecDot w b = C lam) : vecGcd w = 1 ∧ vecGcd b = 1 := by
  have hone_b : (1 : K[X]) ∈ Ideal.span (Set.range b) := by
    have hmem : C lam ∈ Ideal.span (Set.range b) := by
      rw [← hdot, vecDot_def]
      exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ (w i) (Ideal.subset_span ⟨i, rfl⟩)
    simpa [← C_mul, inv_mul_cancel₀ hlam] using Ideal.mul_mem_left _ (C lam⁻¹) hmem
  have hone_w : (1 : K[X]) ∈ Ideal.span (Set.range w) := by
    have hmem : C lam ∈ Ideal.span (Set.range w) := by
      rw [← hdot, vecDot_def]
      exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_right (b i) _ (Ideal.subset_span ⟨i, rfl⟩)
    simpa [← C_mul, inv_mul_cancel₀ hlam] using Ideal.mul_mem_left _ (C lam⁻¹) hmem
  exact ⟨(vecGcd_eq_one_iff_span_eq_top w).mpr ((Ideal.eq_top_iff_one _).mpr hone_w),
    (vecGcd_eq_one_iff_span_eq_top b).mpr ((Ideal.eq_top_iff_one _).mpr hone_b)⟩

/-- If `vecGcd w = 1` and `b` is a Bézout vector of `w`, then `vecGcd b = 1`. -/
theorem vecGcd_eq_one_of_isBezoutVector {n : ℕ} {w b : Fin n → K[X]}
    (hw : vecGcd w = 1) (hb : IsBezoutVector w b) : vecGcd b = 1 := by
  rw [isBezoutVector_def] at hb
  rcases hb with ⟨lam, hlam, hdot⟩
  rw [hw, mul_one] at hdot
  exact (vecGcd_eq_one_of_vecDot_eq_C hlam hdot).2

end BezoutDefinitions

section SylvesterBezoutCorrespondence

variable {K : Type*} [Field K]

/-- First standard basis vector `e₁ = [1, 0, …, 0]ᵀ` in `K^{2d + 1}` (`eq-bezA`). -/
def stdBasisZero {d : ℕ} : Fin (2 * d + 1) → K :=
  Pi.single 0 1

theorem stdBasisZero_def {d : ℕ} :
    (stdBasisZero (K := K) (d := d)) = Pi.single 0 1 := by
  unfold stdBasisZero
  rfl

@[simp]
lemma stdBasisZero_apply {d : ℕ} (i : Fin (2 * d + 1)) :
    stdBasisZero (K := K) (d := d) i = if i = 0 then 1 else 0 := by
  rw [stdBasisZero_def, Pi.single_apply]

@[simp]
lemma flatScalar_stdBasisZero {d : ℕ} :
    flatScalar (2 * d) (stdBasisZero (K := K) (d := d)) = 1 := by
  rw [flatScalar_def]
  rw [Finset.sum_eq_single (0 : Fin (2 * d + 1))]
  · simp [stdBasisZero_apply]
  · intro i _ hi
    simp [stdBasisZero_apply, hi]
  · intro hnot
    exact absurd (Finset.mem_univ (0 : Fin (2 * d + 1))) hnot

@[simp]
lemma sharpScalar_one {d : ℕ} :
    sharpScalar (2 * d) (1 : K[X]) = stdBasisZero (K := K) (d := d) := by
  rw [← flatScalar_stdBasisZero (K := K) (d := d), sharpScalar_flatScalar]

/-- First equivalence of `lem-bez`: for `b` of degree `≤ d`, `b` is a normalized Bézout vector
of `v` iff `sylvesterMatrix v d *ᵥ sharpVec d b = stdBasisZero`. -/
theorem lem_bez_sharp {n d : ℕ} [NeZero n] {v : Fin n → K[X]}
    (hv : vecDeg v ≤ d) (hgcd : vecGcd v = 1) {b : Fin n → K[X]} (hb : vecDeg b ≤ d) :
    IsNormalizedBezoutVector v b ↔ sylvesterMatrix v d *ᵥ sharpVec d b = stdBasisZero := by
  rw [isNormalizedBezoutVector_of_vecGcd_eq_one hgcd]
  constructor
  · intro hdot
    rw [← lem_aA_sharp hv hb, hdot, sharpScalar_one]
  · intro hmul
    have hflat := lem_aA_flat hv (sharpVec d b)
    rw [flatVec_sharpVec d hb, hmul, flatScalar_stdBasisZero] at hflat
    exact hflat

/-- Second equivalence of `lem-bez`: `h ∈ K^{n(d+1)}` solves `sylvesterMatrix v d *ᵥ h = e₁`
iff `flatVec d h` is a normalized Bézout vector of `v`. -/
theorem lem_bez_flat {n d : ℕ} [NeZero n] {v : Fin n → K[X]}
    (hv : vecDeg v ≤ d) (hgcd : vecGcd v = 1) (h : Fin (n * (d + 1)) → K) :
    sylvesterMatrix v d *ᵥ h = stdBasisZero ↔ IsNormalizedBezoutVector v (flatVec d h) := by
  rw [isNormalizedBezoutVector_of_vecGcd_eq_one hgcd]
  constructor
  · intro hmul
    have hflat := lem_aA_flat hv h
    rw [hmul, flatScalar_stdBasisZero] at hflat
    exact hflat
  · intro hdot
    have hsharp := lem_aA_sharp hv (vecDeg_flatVec_le d h)
    rw [sharpVec_flatVec, hdot, sharpScalar_one] at hsharp
    exact hsharp.symm

/-- Equivalence between bounded-degree normalized Bézout vectors of `v` and solutions to
`sylvesterMatrix v d *ᵥ h = stdBasisZero` (`lem-bez`). -/
theorem lem_bez {n d : ℕ} [NeZero n] {v : Fin n → K[X]}
    (hv : vecDeg v ≤ d) (hgcd : vecGcd v = 1) :
    (∀ b : Fin n → K[X], vecDeg b ≤ d →
      (IsNormalizedBezoutVector v b ↔ sylvesterMatrix v d *ᵥ sharpVec d b = stdBasisZero)) ∧
    (∀ h : Fin (n * (d + 1)) → K,
      sylvesterMatrix v d *ᵥ h = stdBasisZero ↔ IsNormalizedBezoutVector v (flatVec d h)) :=
  ⟨fun _ hb ↦ lem_bez_sharp hv hgcd hb, fun h ↦ lem_bez_flat hv hgcd h⟩

end SylvesterBezoutCorrespondence

section MinimalBezoutTheorem

variable {K : Type*} [Field K]

private lemma mulVec_eq_sum_col {r c : ℕ} (N : Matrix (Fin r) (Fin c) K) (x : Fin c → K) :
    N *ᵥ x = ∑ j : Fin c, x j • N.col j := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, Matrix.col_apply,
    smul_eq_mul, mul_comm]

/-- Unique representation (`eq-e1comb`) of `stdBasisZero` as a linear combination of the pivotal
columns of `sylvesterMatrix v d` when `vecDeg v = d` and `vecGcd v = 1`. -/
theorem existsUnique_pivotal_comb_stdBasisZero {n d : ℕ} [NeZero n] {v : Fin n → K[X]}
    (hdeg : vecDeg v = d) (hgcd : vecGcd v = 1) :
    ∃! α : Fin (n * (d + 1)) → K,
      (∀ j ∉ pivotalIndices (sylvesterMatrix v d), α j = 0) ∧
      sylvesterMatrix v d *ᵥ α = stdBasisZero := by
  classical
  let A := sylvesterMatrix v d
  have hrank : A.rank = 2 * d + 1 := lem_rank hdeg hgcd
  have hspan : Submodule.span K (Set.range (fun j : pivotalIndices A ↦ A.col j.1)) = ⊤ :=
    span_pivotalIndices_eq_top_of_rank_eq hrank
  have hmem : (stdBasisZero (K := K) (d := d)) ∈
      Submodule.span K (Set.range (fun j : pivotalIndices A ↦ A.col j.1)) := by
    rw [hspan]
    trivial
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
  rcases hmem with ⟨f, hf⟩
  let α : Fin (n * (d + 1)) → K := fun j ↦
    if hj : j ∈ pivotalIndices A then f ⟨j, hj⟩ else 0
  have hα_mul : A *ᵥ α = stdBasisZero := by
    rw [mulVec_eq_sum_col]
    have hsplit : ∑ j : Fin (n * (d + 1)), α j • A.col j =
        ∑ j ∈ pivotalIndices A, α j • A.col j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnj ↦ ?_
      dsimp only [α]
      rw [dite_eq_right_iff.mpr fun h ↦ absurd h hnj, zero_smul]
    rw [hsplit, ← Finset.sum_coe_sort (pivotalIndices A), ← hf,
      Finsupp.sum_fintype f (fun j a ↦ a • A.col j.1) (fun _ ↦ zero_smul K _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [α]
    split_ifs with hj
    · rfl
    · exact absurd j.2 hj
  refine ⟨α, ⟨fun j hj ↦ dite_eq_right_iff.mpr fun h ↦ absurd h hj, hα_mul⟩, ?_⟩
  rintro β ⟨hβ_supp, hβ_mul⟩
  have hzero : ∑ j : pivotalIndices A, (β j.1 - α j.1) • A.col j.1 = 0 := by
    have hmul_sub : A *ᵥ (β - α) = 0 := by
      rw [Matrix.mulVec_sub, hβ_mul, hα_mul, sub_self]
    rw [mulVec_eq_sum_col] at hmul_sub
    have hsplit : ∑ j : Fin (n * (d + 1)), (β - α) j • A.col j =
        ∑ j ∈ pivotalIndices A, (β - α) j • A.col j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnj ↦ ?_
      have h1 : β j = 0 := hβ_supp j hnj
      have h2 : α j = 0 := dite_eq_right_iff.mpr fun h ↦ absurd h hnj
      simp [Pi.sub_apply, h1, h2]
    rw [hsplit, ← Finset.sum_coe_sort (pivotalIndices A)] at hmul_sub
    exact hmul_sub
  have hcoeff := Fintype.linearIndependent_iff.mp (linearIndependent_pivotalIndices A)
    (fun j ↦ β j.1 - α j.1) hzero
  ext j
  by_cases hj : j ∈ pivotalIndices A
  · exact sub_eq_zero.mp (hcoeff ⟨j, hj⟩)
  · dsimp only [α]
    rw [hβ_supp j hj, dite_eq_right_iff.mpr fun h ↦ absurd h hj]

/-- Coefficient vector `b ∈ K^{n(d+1)}` (`thm-bez`) obtained by expressing `stdBasisZero`
in the pivotal columns of `sylvesterMatrix v d` (and `0` outside pivotal indices). -/
def minBezoutCoeffVec {n : ℕ} [NeZero n] (v : Fin n → K[X]) (d : ℕ) :
    Fin (n * (d + 1)) → K :=
  @dite _ (∃ α : Fin (n * (d + 1)) → K,
      (∀ j ∉ pivotalIndices (sylvesterMatrix v d), α j = 0) ∧
      sylvesterMatrix v d *ᵥ α = stdBasisZero)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)

theorem minBezoutCoeffVec_def {n : ℕ} [NeZero n] (v : Fin n → K[X]) (d : ℕ) :
    minBezoutCoeffVec v d =
      @dite _ (∃ α : Fin (n * (d + 1)) → K,
          (∀ j ∉ pivotalIndices (sylvesterMatrix v d), α j = 0) ∧
          sylvesterMatrix v d *ᵥ α = stdBasisZero)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0) := by
  unfold minBezoutCoeffVec
  rfl

lemma minBezoutCoeffVec_eq_zero_of_not_mem {n d : ℕ} [NeZero n] (v : Fin n → K[X])
    {j : Fin (n * (d + 1))} (hj : j ∉ pivotalIndices (sylvesterMatrix v d)) :
    minBezoutCoeffVec v d j = 0 := by
  rw [minBezoutCoeffVec_def]
  split_ifs with h
  · exact (Classical.choose_spec h).1 j hj
  · rfl

lemma sylvesterMatrix_mulVec_minBezoutCoeffVec {n d : ℕ} [NeZero n] {v : Fin n → K[X]}
    (hdeg : vecDeg v = d) (hgcd : vecGcd v = 1) :
    sylvesterMatrix v d *ᵥ minBezoutCoeffVec v d = stdBasisZero := by
  obtain ⟨α, hα, _⟩ := existsUnique_pivotal_comb_stdBasisZero hdeg hgcd
  have hex : ∃ β : Fin (n * (d + 1)) → K,
      (∀ j ∉ pivotalIndices (sylvesterMatrix v d), β j = 0) ∧
      sylvesterMatrix v d *ᵥ β = stdBasisZero := ⟨α, hα⟩
  rw [minBezoutCoeffVec_def, dite_eq_left hex]
  exact (Classical.choose_spec hex).2

lemma stdBasisZero_eq_sum_pivotal_minBezoutCoeffVec {n d : ℕ} [NeZero n] {v : Fin n → K[X]}
    (hdeg : vecDeg v = d) (hgcd : vecGcd v = 1) :
    stdBasisZero = ∑ j ∈ pivotalIndices (sylvesterMatrix v d),
      minBezoutCoeffVec v d j • (sylvesterMatrix v d).col j := by
  rw [← sylvesterMatrix_mulVec_minBezoutCoeffVec hdeg hgcd, mulVec_eq_sum_col]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnj ↦ ?_
  rw [minBezoutCoeffVec_eq_zero_of_not_mem v hnj, zero_smul]

lemma minBezoutCoeffVec_unique {n d : ℕ} [NeZero n] {v : Fin n → K[X]}
    (hdeg : vecDeg v = d) (hgcd : vecGcd v = 1)
    {α : Fin (n * (d + 1)) → K}
    (hsupp : ∀ j ∉ pivotalIndices (sylvesterMatrix v d), α j = 0)
    (hmul : sylvesterMatrix v d *ᵥ α = stdBasisZero) :
    α = minBezoutCoeffVec v d := by
  obtain ⟨β, _, huniq⟩ := existsUnique_pivotal_comb_stdBasisZero hdeg hgcd
  have h1 : α = β := huniq α ⟨hsupp, hmul⟩
  have h2 : minBezoutCoeffVec v d = β := huniq (minBezoutCoeffVec v d)
    ⟨fun _ hj ↦ minBezoutCoeffVec_eq_zero_of_not_mem v hj,
      sylvesterMatrix_mulVec_minBezoutCoeffVec hdeg hgcd⟩
  exact h1.trans h2.symm

/-- Minimal-degree Bézout vector `b^♭` constructed from `minBezoutCoeffVec` (`thm-bez`). -/
def minBezoutVec {n : ℕ} [NeZero n] (v : Fin n → K[X]) (d : ℕ) : Fin n → K[X] :=
  flatVec d (minBezoutCoeffVec v d)

theorem minBezoutVec_def {n : ℕ} [NeZero n] (v : Fin n → K[X]) (d : ℕ) :
    minBezoutVec v d = flatVec d (minBezoutCoeffVec v d) := by
  unfold minBezoutVec
  rfl

/-- Minimal-Degree Bézout Vector Theorem (`thm-bez`): for `v` with `vecDeg v = d` and
`vecGcd v = 1`, `minBezoutVec v d` is a normalized Bézout vector of `v` of degree `≤ d` and has
minimal degree among all Bézout vectors of `v`. -/
theorem thm_bez {n d : ℕ} [NeZero n] {v : Fin n → K[X]}
    (hdeg : vecDeg v = d) (hgcd : vecGcd v = 1) :
    vecDeg (minBezoutVec v d) ≤ d ∧
    IsNormalizedBezoutVector v (minBezoutVec v d) ∧
    IsMinDegBezoutVector v (minBezoutVec v d) := by
  classical
  let b := minBezoutCoeffVec v d
  let bb := minBezoutVec v d
  have hbb_eq : bb = flatVec d b := minBezoutVec_def v d
  have hdeg_le : vecDeg bb ≤ d := by
    rw [hbb_eq]
    exact vecDeg_flatVec_le d b
  have hnorm : IsNormalizedBezoutVector v bb := by
    rw [hbb_eq, ← lem_bez_flat (le_of_eq hdeg) hgcd b]
    exact sylvesterMatrix_mulVec_minBezoutCoeffVec hdeg hgcd
  refine ⟨hdeg_le, hnorm, hnorm.isBezoutVector, fun b' hb' ↦ ?_⟩
  by_contra hnot
  have hlt : vecDeg b' < vecDeg bb := Nat.lt_of_not_ge hnot
  obtain ⟨lam, _, hb''_norm, hb''_deg, _⟩ := normalizeBezout hb'
  let b'' := lam⁻¹ • b'
  have hb''_lt : vecDeg b'' < vecDeg bb := hb''_deg.symm ▸ hlt
  have hb''_le : vecDeg b'' ≤ d := le_trans (le_of_lt hb''_lt) hdeg_le
  have hb_ne : b ≠ 0 := by
    intro hb0
    have hbb0 : bb = 0 := by
      rw [hbb_eq, hb0]
      ext i
      simp [flatVec_apply]
    rw [hbb0, vecDeg_zero] at hlt
    exact Nat.not_lt_zero _ hlt
  let S : Finset (Fin (n * (d + 1))) := Finset.univ.filter fun j ↦ b j ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hb_ne
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let p_k : Fin (n * (d + 1)) := S.max' hS
  have hp_k_mem : p_k ∈ S := S.max'_mem hS
  have hp_k_ne : b p_k ≠ 0 := (Finset.mem_filter.mp hp_k_mem).2
  have hp_k_piv : p_k ∈ pivotalIndices (sylvesterMatrix v d) := by
    by_contra hnp
    exact hp_k_ne (minBezoutCoeffVec_eq_zero_of_not_mem v hnp)
  have hdeg_bb_eq : vecDeg bb = p_k.1 / n := by
    refine le_antisymm ?_ ?_
    · rw [hbb_eq]
      refine vecDeg_flatVec_le_of_forall b fun j hj ↦ ?_
      have hj_le : j ≤ p_k := S.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
      exact Nat.div_le_div_right (Fin.le_def.mp hj_le)
    · rw [hbb_eq]
      exact div_le_vecDeg_flatVec_of_ne_zero d hp_k_ne
  let u : Fin (n * (d + 1)) → K := sharpVec d b''
  have hu_mul : sylvesterMatrix v d *ᵥ u = stdBasisZero :=
    (lem_bez_sharp (le_of_eq hdeg) hgcd hb''_le).mp hb''_norm
  have hu_lt : ∀ j : Fin (n * (d + 1)), u j ≠ 0 → j < p_k := by
    intro j hj
    have hj_div : j.1 / n ≤ vecDeg b'' := by
      let r : Fin n := ⟨j.1 % n, mod_lt_of_lt_mul j.2⟩
      have hcoeff : (b'' r).coeff (j.1 / n) ≠ 0 := by
        simpa [u, sharpVec_apply] using hj
      exact le_trans (Polynomial.le_natDegree_of_ne_zero hcoeff) (natDegree_le_vecDeg b'' r)
    have hdiv_lt : j.1 / n < p_k.1 / n := lt_of_le_of_lt hj_div (hdeg_bb_eq ▸ hb''_lt)
    rw [Fin.lt_def]
    by_contra hge
    have hle : p_k.1 ≤ j.1 := Nat.le_of_not_lt hge
    exact Nat.not_lt_of_ge (Nat.div_le_div_right hle) hdiv_lt
  let A := sylvesterMatrix v d
  let spanLt := Submodule.span K (Set.image (fun m : Fin (n * (d + 1)) ↦ fun i ↦ A i m)
    { m : Fin (n * (d + 1)) | m < p_k })
  have he1_mem : stdBasisZero ∈ spanLt := by
    rw [← hu_mul, mulVec_eq_sum_col]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hj0 : u j = 0
    · simp [hj0]
    · exact Submodule.smul_mem _ (u j) (Submodule.subset_span ⟨j, hu_lt j hj0, rfl⟩)
  have hsum_mem : (∑ j ∈ Finset.univ.erase p_k, b j • A.col j) ∈ spanLt := by
    refine Submodule.sum_mem _ fun j hj ↦ ?_
    by_cases hbj0 : b j = 0
    · simp [hbj0]
    · have hj_ne : j ≠ p_k := (Finset.mem_erase.mp hj).1
      have hj_le : j ≤ p_k := S.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hbj0⟩)
      exact Submodule.smul_mem _ (b j) (Submodule.subset_span ⟨j, lt_of_le_of_ne hj_le hj_ne, rfl⟩)
  have hb_mul : A *ᵥ b = stdBasisZero := sylvesterMatrix_mulVec_minBezoutCoeffVec hdeg hgcd
  have hcol_eq : b p_k • A.col p_k = stdBasisZero - ∑ j ∈ Finset.univ.erase p_k, b j • A.col j := by
    have hsum : b p_k • A.col p_k + ∑ j ∈ Finset.univ.erase p_k, b j • A.col j = stdBasisZero := by
      rw [Finset.add_sum_erase Finset.univ (fun j ↦ b j • A.col j) (Finset.mem_univ p_k),
        ← mulVec_eq_sum_col, hb_mul]
    exact eq_sub_of_add_eq hsum
  have hcol_mem : A.col p_k ∈ spanLt := by
    have hscaled : b p_k • A.col p_k ∈ spanLt := hcol_eq ▸ Submodule.sub_mem _ he1_mem hsum_mem
    have hsmul : (b p_k)⁻¹ • (b p_k • A.col p_k) ∈ spanLt := Submodule.smul_mem _ _ hscaled
    rwa [smul_smul, inv_mul_cancel₀ hp_k_ne, one_smul] at hsmul
  exact ((isPivotalCol_def A p_k).mp ((mem_pivotalIndices A p_k).mp hp_k_piv)) hcol_mem

/-- Existence of a normalized minimal-degree Bézout vector for any `v` with `vecGcd v = 1`. -/
theorem exists_minDegBezoutVector {n : ℕ} {v : Fin n → K[X]} (hgcd : vecGcd v = 1) :
    ∃ b : Fin n → K[X], IsNormalizedBezoutVector v b ∧ IsMinDegBezoutVector v b := by
  have hne : NeZero n := neZero_of_vecGcd_eq_one hgcd
  exact ⟨minBezoutVec v (vecDeg v), (thm_bez rfl hgcd).2⟩

/-- Minimal degree among all Bézout vectors of `v : Fin n → K[X]`. -/
def minBezoutDeg {n : ℕ} (v : Fin n → K[X]) : ℕ :=
  sInf { d : ℕ | ∃ b : Fin n → K[X], IsBezoutVector v b ∧ vecDeg b = d }

theorem minBezoutDeg_def {n : ℕ} (v : Fin n → K[X]) :
    minBezoutDeg v = sInf { d : ℕ | ∃ b : Fin n → K[X], IsBezoutVector v b ∧ vecDeg b = d } := by
  unfold minBezoutDeg
  rfl

lemma exists_isNormalizedBezoutVector {n : ℕ} (v : Fin n → K[X]) :
    ∃ b : Fin n → K[X], IsNormalizedBezoutVector v b := by
  have hmem : vecGcd v ∈ Ideal.span (Set.range v) := by
    rw [vecGcd_def]
    exact Ideal.mul_mem_left _ _ (Submodule.IsPrincipal.generator_mem _)
  obtain ⟨q, hq⟩ := Ideal.mem_span_range_iff_exists_fun.mp hmem
  refine ⟨q, ?_⟩
  rw [isNormalizedBezoutVector_def, vecDot_def]
  simpa only [mul_comm] using hq

lemma minBezoutDeg_le {n : ℕ} {v b : Fin n → K[X]} (hb : IsBezoutVector v b) :
    minBezoutDeg v ≤ vecDeg b := by
  rw [minBezoutDeg_def]
  exact Nat.sInf_le ⟨b, hb, rfl⟩

lemma exists_isMinDegBezoutVector_vecDeg_eq {n : ℕ} (v : Fin n → K[X]) :
    ∃ b : Fin n → K[X],
      IsNormalizedBezoutVector v b ∧ IsMinDegBezoutVector v b ∧ vecDeg b = minBezoutDeg v := by
  let S : Set ℕ := { d : ℕ | ∃ b : Fin n → K[X], IsBezoutVector v b ∧ vecDeg b = d }
  obtain ⟨b₀, hb₀⟩ := exists_isNormalizedBezoutVector v
  have hne : S.Nonempty := ⟨vecDeg b₀, b₀, hb₀.isBezoutVector, rfl⟩
  obtain ⟨b₁, hb₁, hdeg₁⟩ := Nat.sInf_mem hne
  obtain ⟨lam, _, hnorm, hdeg_eq, _⟩ := normalizeBezout hb₁
  have hdeg_min : vecDeg (lam⁻¹ • b₁) = minBezoutDeg v := by
    rw [hdeg_eq, hdeg₁, minBezoutDeg_def]
  refine ⟨lam⁻¹ • b₁, hnorm, ⟨hnorm.isBezoutVector, fun b' hb' ↦ ?_⟩, hdeg_min⟩
  rw [hdeg_min]
  exact minBezoutDeg_le hb'

lemma IsMinDegBezoutVector.vecDeg_eq_minBezoutDeg {n : ℕ} {v b : Fin n → K[X]}
    (hb : IsMinDegBezoutVector v b) : vecDeg b = minBezoutDeg v := by
  obtain ⟨b₀, _, hb₀_min, hb₀_deg⟩ := exists_isMinDegBezoutVector_vecDeg_eq v
  exact le_antisymm (hb₀_deg ▸ hb.2 b₀ hb₀_min.1) (minBezoutDeg_le hb.1)

lemma minBezoutDeg_le_vecDeg {n : ℕ} {v : Fin n → K[X]} (hgcd : vecGcd v = 1) :
    minBezoutDeg v ≤ vecDeg v := by
  have hne : NeZero n := neZero_of_vecGcd_eq_one hgcd
  have h := thm_bez (n := n) (v := v) rfl hgcd
  rw [← h.2.2.vecDeg_eq_minBezoutDeg]
  exact h.1

end MinimalBezoutTheorem

section AmbientDimErratum

/-- Explicit witness for the ambient-dimension typo in Theorem 83 (`\label{thm-bez}`,
`arXiv-2024-07-11.tex:2306–2307`), which prints `b ∈ K^{2d+1}` instead of `b ∈ K^{n(d+1)}`:
for `n = 4`, `d = 1`, and `v = ![X, X, X, 1]`, we have `vecDeg v = 1`, `vecGcd v = 1`, and
`2 * 1 + 1 = 3 < 4 * (1 + 1) = 8`, yet every solution `h` to `sylvesterMatrix v 1 *ᵥ h =
stdBasisZero` (and in particular `minBezoutCoeffVec v 1`) satisfies `h 3 = 1 ≠ 0` at index
`3 ≥ 2 * 1 + 1`. -/
theorem thm_bez_dim_erratum (K : Type*) [Field K] :
    let v : Fin 4 → K[X] := ![X, X, X, 1]
    vecDeg v = 1 ∧ vecGcd v = 1 ∧ 2 * 1 + 1 < 4 * (1 + 1) ∧
      (∀ h : Fin (4 * (1 + 1)) → K,
        sylvesterMatrix v 1 *ᵥ h = stdBasisZero →
          h ⟨3, by decide⟩ = 1 ∧ h ⟨3, by decide⟩ ≠ 0) ∧
      minBezoutCoeffVec v 1 ⟨3, by decide⟩ ≠ 0 := by
  intro v
  have hdeg : vecDeg v = 1 := by
    refine le_antisymm ?_ ?_
    · rw [vecDeg_le_iff]
      rintro ⟨i, hi⟩
      rcases i with _ | _ | _ | _ | i
      · change (X : K[X]).natDegree ≤ 1; simp
      · change (X : K[X]).natDegree ≤ 1; simp
      · change (X : K[X]).natDegree ≤ 1; simp
      · change (1 : K[X]).natDegree ≤ 1; simp
      · omega
    · simpa [v] using natDegree_le_vecDeg v 0
  have hgcd : vecGcd v = 1 := by
    have hdot : vecDot v ![0, 0, 0, 1] = C (1 : K) := by
      rw [vecDot_def, Finset.sum_eq_single (3 : Fin 4)]
      · simp [v]
      · rintro ⟨j, hj⟩ _ hne
        rcases j with _ | _ | _ | _ | j
        · simp
        · simp
        · simp
        · exact absurd rfl hne
        · omega
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    exact (vecGcd_eq_one_of_vecDot_eq_C one_ne_zero hdot).1
  have hsol : ∀ h : Fin (4 * (1 + 1)) → K,
      sylvesterMatrix v 1 *ᵥ h = stdBasisZero → h ⟨3, by decide⟩ = 1 ∧ h ⟨3, by decide⟩ ≠ 0 := by
    intro h hh
    have h0 := congrFun hh 0
    rw [Matrix.mulVec, dotProduct, stdBasisZero_apply] at h0
    simp only [↓reduceIte] at h0
    have hsum : (∑ j : Fin (4 * (1 + 1)), sylvesterMatrix v 1 0 j * h j) =
        h ⟨3, by decide⟩ := by
      rw [Finset.sum_eq_single ⟨3, by decide⟩]
      · rw [sylvesterMatrix_apply]
        simp [v]
      · rintro ⟨j, hj⟩ _ hne
        rw [sylvesterMatrix_apply]
        dsimp only
        split_ifs with hdiv
        · change j / 4 ≤ 0 at hdiv
          have hj_lt : j < 4 := by omega
          have hmod_ne : j ≠ 3 := fun heq ↦ hne (Fin.ext heq)
          rcases j with _ | _ | _ | _ | j
          · simp [v]
          · simp [v]
          · simp [v]
          · exact absurd rfl hmod_ne
          · omega
        · exact zero_mul _
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hval : h ⟨3, by decide⟩ = 1 := hsum.symm.trans h0
    exact ⟨hval, hval ▸ one_ne_zero⟩
  refine ⟨hdeg, hgcd, by decide, hsol, ?_⟩
  exact (hsol (minBezoutCoeffVec v 1) (sylvesterMatrix_mulVec_minBezoutCoeffVec hdeg hgcd)).2

end AmbientDimErratum

section DegreeInvariance

variable {K : Type*} [Field K]

/-- Degree invariance of polynomial vectors under `SL_n(K) × K` (`lem-deg-inv`). -/
theorem lem_deg_inv {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) K × Multiplicative K)
    (v : Fin n → K[X]) : vecDeg (lsActVec g v) = vecDeg v :=
  vecDeg_lsActVec g v

/-- Degree invariance of polynomial matrices under `SL_n(K) × K` (`cor-deg-inv`). -/
theorem cor_deg_inv {n l : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) K × Multiplicative K)
    (W : Matrix (Fin n) (Fin l) K[X]) : matDeg (lsActMat g W) = matDeg W := by
  simp only [matDeg_def, lsActMat_col, lem_deg_inv]

lemma vecDot_lsActVec_transpose {n : ℕ} (L : Matrix.SpecialLinearGroup (Fin n) K)
    (s : Multiplicative K) (v b : Fin n → K[X]) :
    vecDot (lsActVec (L, s) v)
        (lsActVec (⟨L⁻¹.1ᵀ, (Matrix.det_transpose _).trans L⁻¹.2⟩, s) b) =
      shiftPoly (Multiplicative.toAdd s) (vecDot v b) := by
  let a := Multiplicative.toAdd s
  let L' : Matrix.SpecialLinearGroup (Fin n) K :=
    ⟨L⁻¹.1ᵀ, (Matrix.det_transpose _).trans L⁻¹.2⟩
  calc
    vecDot (lsActVec (L, s) v) (lsActVec (L', s) b)
        = ∑ i : Fin n, (∑ j : Fin n, C (L.1 i j) * shiftPoly a (v j)) *
            (∑ k : Fin n, C (L⁻¹.1 k i) * shiftPoly a (b k)) := by
          simp only [vecDot_def, lsActVec_apply, slActVec_apply, shiftActVec_apply]
          rfl
    _ = ∑ j : Fin n, ∑ k : Fin n,
          C (∑ i : Fin n, L⁻¹.1 k i * L.1 i j) * (shiftPoly a (v j) * shiftPoly a (b k)) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_mul]
          ring
    _ = ∑ j : Fin n, ∑ k : Fin n,
          C ((1 : Matrix (Fin n) (Fin n) K) k j) * (shiftPoly a (v j) * shiftPoly a (b k)) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          have hmul : (∑ i : Fin n, L⁻¹.1 k i * L.1 i j) =
              (1 : Matrix (Fin n) (Fin n) K) k j := by
            rw [← Matrix.mul_apply, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
              Matrix.SpecialLinearGroup.coe_one]
          rw [hmul]
    _ = ∑ j : Fin n, shiftPoly a (v j) * shiftPoly a (b j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj
            simp [hkj]
          · intro hnot
            exact absurd (Finset.mem_univ j) hnot
    _ = shiftPoly a (vecDot v b) := by
          simp only [vecDot_def, shiftPoly_apply, sum_comp, mul_comp]

lemma vecGcd_lsActVec_eq_one {n : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin n) K × Multiplicative K)
    {v : Fin n → K[X]} (hgcd : vecGcd v = 1) : vecGcd (lsActVec g v) = 1 := by
  rcases g with ⟨L, s⟩
  obtain ⟨b, hb⟩ := exists_isNormalizedBezoutVector v
  rw [isNormalizedBezoutVector_of_vecGcd_eq_one hgcd] at hb
  let L' : Matrix.SpecialLinearGroup (Fin n) K :=
    ⟨L⁻¹.1ᵀ, (Matrix.det_transpose _).trans L⁻¹.2⟩
  have hdot : vecDot (lsActVec (L, s) v) (lsActVec (L', s) b) = C (1 : K) := by
    rw [vecDot_lsActVec_transpose, hb, shiftPoly_apply, one_comp, C_1]
  exact (vecGcd_eq_one_of_vecDot_eq_C one_ne_zero hdot).1

lemma isBezoutVector_lsActVec_transpose {n : ℕ}
    (L : Matrix.SpecialLinearGroup (Fin n) K) (s : Multiplicative K)
    {v b : Fin n → K[X]} (hgcd : vecGcd v = 1) (hb : IsBezoutVector v b) :
    IsBezoutVector (lsActVec (L, s) v)
      (lsActVec (⟨L⁻¹.1ᵀ, (Matrix.det_transpose _).trans L⁻¹.2⟩, s) b) := by
  rw [isBezoutVector_def] at hb ⊢
  rcases hb with ⟨lam, hlam, hdot⟩
  rw [hgcd, mul_one] at hdot
  refine ⟨lam, hlam, ?_⟩
  rw [vecGcd_lsActVec_eq_one (L, s) hgcd, mul_one, vecDot_lsActVec_transpose, hdot,
    shiftPoly_apply, C_comp]

lemma minBezoutDeg_lsActVec {n : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin n) K × Multiplicative K)
    {v : Fin n → K[X]} (hgcd : vecGcd v = 1) :
    minBezoutDeg (lsActVec g v) = minBezoutDeg v := by
  rcases g with ⟨L, s⟩
  obtain ⟨b, _, hb_min, hb_deg⟩ := exists_isMinDegBezoutVector_vecDeg_eq v
  obtain ⟨bbar, _, hbbar_min, hbbar_deg⟩ :=
    exists_isMinDegBezoutVector_vecDeg_eq (lsActVec (L, s) v)
  have hb_act : IsBezoutVector (lsActVec (L, s) v)
      (lsActVec (⟨L⁻¹.1ᵀ, (Matrix.det_transpose _).trans L⁻¹.2⟩, s) b) :=
    isBezoutVector_lsActVec_transpose L s hgcd hb_min.1
  have h1 : minBezoutDeg (lsActVec (L, s) v) ≤ minBezoutDeg v := by
    calc
      minBezoutDeg (lsActVec (L, s) v)
          ≤ vecDeg (lsActVec (⟨L⁻¹.1ᵀ, (Matrix.det_transpose _).trans L⁻¹.2⟩, s) b) :=
            minBezoutDeg_le hb_act
      _ = vecDeg b := lem_deg_inv _ b
      _ = minBezoutDeg v := hb_deg
  have hgcd' : vecGcd (lsActVec (L, s) v) = 1 := vecGcd_lsActVec_eq_one (L, s) hgcd
  let L_inv := L⁻¹
  have hbbar_act : IsBezoutVector (lsActVec (L_inv, s⁻¹) (lsActVec (L, s) v))
      (lsActVec (⟨L_inv⁻¹.1ᵀ, (Matrix.det_transpose _).trans L_inv⁻¹.2⟩, s⁻¹) bbar) :=
    isBezoutVector_lsActVec_transpose L_inv s⁻¹ hgcd' hbbar_min.1
  have hback : lsActVec (L_inv, s⁻¹) (lsActVec (L, s) v) = v := by
    rw [← isGroupAction_lsActVec.mul]
    have hinv : (L_inv, s⁻¹) * (L, s) = 1 := by
      ext <;> simp [L_inv]
    rw [hinv, isGroupAction_lsActVec.one]
  rw [hback] at hbbar_act
  have h2 : minBezoutDeg v ≤ minBezoutDeg (lsActVec (L, s) v) := by
    calc
      minBezoutDeg v
          ≤ vecDeg (lsActVec (⟨L_inv⁻¹.1ᵀ, (Matrix.det_transpose _).trans L_inv⁻¹.2⟩, s⁻¹) bbar) :=
            minBezoutDeg_le hbbar_act
      _ = vecDeg bbar := lem_deg_inv _ bbar
      _ = minBezoutDeg (lsActVec (L, s) v) := hbbar_deg
  exact le_antisymm h1 h2

/-- Degree invariance of minimal Bézout vectors under `SL_n(K) × K` (`lem-bez-deg-inv`). -/
theorem lem_bez_deg_inv {n : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin n) K × Multiplicative K)
    {v b bbar : Fin n → K[X]} (hgcd : vecGcd v = 1)
    (hb : IsMinDegBezoutVector v b) (hbbar : IsMinDegBezoutVector (lsActVec g v) bbar) :
    vecGcd (lsActVec g v) = 1 ∧ vecDeg b = vecDeg bbar := by
  refine ⟨vecGcd_lsActVec_eq_one g hgcd, ?_⟩
  rw [hb.vecDeg_eq_minBezoutDeg, hbbar.vecDeg_eq_minBezoutDeg, minBezoutDeg_lsActVec g hgcd]

end DegreeInvariance

end

end Papers.arxiv_2402_06610
