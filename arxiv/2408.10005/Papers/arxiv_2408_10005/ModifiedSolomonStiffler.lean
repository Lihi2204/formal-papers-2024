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

public import PaperLib.InformationTheory.GeneralizedHammingWeight.SubspaceIntersection
public import PaperLib.InformationTheory.GeneralizedHammingWeight.SupportWeightDistribution
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Projectivization.Basic

import PaperLib.InformationTheory.Coding.GriesmerSums
import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Modified Solomon–Stiffler Code Construction and Column Counting

This module formalizes the code construction, block length, full row rank, dimension, and
subspace column-counting formula for Section 4 of Xu Pan, Hao Chen, Hongwei Liu, and Shengwei Liu,
*"Optimal Few-GHW Linear Codes and Their Subcode Support Weight Distributions"*
(`arXiv:2408.10005v1`).

## Main declarations

* `Papers.arxiv_2408_10005.coordSubspace`, `Papers.arxiv_2408_10005.mssSubspace1`,
  `Papers.arxiv_2408_10005.mssSubspace2`, `Papers.arxiv_2408_10005.mssSubspace3`: coordinate
  subspaces $U_1, U_2, U_3 \le \mathbb{F}_q^k$ of dimensions $1, u_2, u_3$ with
  $U_2 \sqcap U_3 = U_1$.
* `Papers.arxiv_2408_10005.ModifiedSolomonStifflerIdx`,
  `Papers.arxiv_2408_10005.modifiedSolomonStifflerGen`,
  `Papers.arxiv_2408_10005.modifiedSolomonStifflerCode`: projective column index set
  $\mathbb{P}(\mathbb{F}_q^k) \setminus (\mathbb{P}(U_2) \cup \mathbb{P}(U_3))$, generator
  matrix $G$, and linear code $C$ of length
  $n = \frac{q^k - 1}{q - 1} - \frac{q^{u_2} - 1}{q - 1} - \frac{q^{u_3} - 1}{q - 1} + 1$ and
  dimension $k$.
* `Papers.arxiv_2408_10005.colMemSubspaceCount_modifiedSolomonStifflerGen`,
  `Papers.arxiv_2408_10005.card_modifiedSolomonStifflerIdx`,
  `Papers.arxiv_2408_10005.finrank_modifiedSolomonStifflerCode`: column-counting identity,
  block length, and dimension.

## Source correspondence

* `main.tex` (`arXiv:2408.10005v1`), Section 4,
  Theorem `\label{xxd4}` code construction and Equalities `(\ref{uu61})`–`(\ref{oo61})`.
-/

@[expose] public section

open Finset Function Matrix InformationTheory TauCeti

namespace Papers.arxiv_2408_10005

/-! ### Elementary $q$-adic quotients and coordinate subspaces -/

section CoordinateSubspaces

/-- Geometric sum identity `(q ^ m - 1) / (q - 1) = ∑ i ∈ Finset.range m, q ^ i` for `2 ≤ q`. -/
lemma pow_sub_one_div_sub_one_eq_sum_range {q m : ℕ} (hq : 2 ≤ q) :
    (q ^ m - 1) / (q - 1) = ∑ i ∈ Finset.range m, q ^ i := by
  symm
  exact Nat.eq_div_of_mul_eq_right (by omega) (sub_one_mul_sum_range_pow q m)

/-- Difference of `q`-adic quotients `(q ^ b - q ^ a) / (q - 1)` for `2 ≤ q` and `a ≤ b`. -/
lemma pow_sub_pow_div_sub_one_eq_sub {q a b : ℕ} (hq : 2 ≤ q) (hab : a ≤ b) :
    (q ^ b - q ^ a) / (q - 1) = (q ^ b - 1) / (q - 1) - (q ^ a - 1) / (q - 1) := by
  have h1 : 1 ≤ q ^ a := Nat.one_le_pow _ _ (by omega)
  have h2 : q ^ a ≤ q ^ b := Nat.pow_le_pow_right (by omega) hab
  have hb : (q - 1) * ((q ^ b - 1) / (q - 1)) = q ^ b - 1 := by
    rw [pow_sub_one_div_sub_one_eq_sum_range hq, sub_one_mul_sum_range_pow]
  have ha : (q - 1) * ((q ^ a - 1) / (q - 1)) = q ^ a - 1 := by
    rw [pow_sub_one_div_sub_one_eq_sum_range hq, sub_one_mul_sum_range_pow]
  have hmul : (q - 1) * ((q ^ b - 1) / (q - 1) - (q ^ a - 1) / (q - 1)) = q ^ b - q ^ a := by
    rw [Nat.mul_sub_left_distrib, hb, ha]
    omega
  exact (Nat.eq_div_of_mul_eq_right (by omega) hmul).symm

/-- Monotonicity of `(q ^ m - 1) / (q - 1)` in `m` for `2 ≤ q`. -/
lemma pow_sub_one_div_sub_one_mono {q a b : ℕ} (hq : 2 ≤ q) (hab : a ≤ b) :
    (q ^ a - 1) / (q - 1) ≤ (q ^ b - 1) / (q - 1) := by
  rw [pow_sub_one_div_sub_one_eq_sum_range hq, pow_sub_one_div_sub_one_eq_sum_range hq]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)

/-- Coordinate subspace of `Fin k → F` spanned by the standard basis vectors `Pi.single i 1`
for `i ∈ S`. -/
def coordSubspace (F : Type*) [Field F] (k : ℕ) (S : Finset (Fin k)) :
    Submodule F (Fin k → F) :=
  Submodule.span F ((fun i : Fin k ↦ Pi.single i (1 : F)) '' (S : Set (Fin k)))

/-- Defining equation for `coordSubspace`. -/
theorem coordSubspace_def (F : Type*) [Field F] (k : ℕ) (S : Finset (Fin k)) :
    coordSubspace F k S =
      Submodule.span F ((fun i : Fin k ↦ Pi.single i (1 : F)) '' (S : Set (Fin k))) :=
  rfl

/-- Membership characterization for `coordSubspace`: a vector lies in `coordSubspace F k S` iff
all of its coordinates outside `S` vanish. -/
@[simp, grind =]
theorem mem_coordSubspace {F : Type*} [Field F] {k : ℕ} {S : Finset (Fin k)} {x : Fin k → F} :
    x ∈ coordSubspace F k S ↔ ∀ i : Fin k, i ∉ S → x i = 0 := by
  rw [coordSubspace_def]
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, hj, rfl⟩ := hy
      intro i hi
      exact Pi.single_eq_of_ne (fun h ↦ by subst h; exact hi hj) _
    | zero => intro _ _; rfl
    | add x y _ _ hx hy => intro i hi; simp [hx i hi, hy i hi]
    | smul c x _ hx => intro i hi; simp [hx i hi]
  · intro hx
    have hsum : x = ∑ i : Fin k, x i • Pi.single i (1 : F) := by
      ext j
      simp [Pi.single_apply]
    rw [hsum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i ∈ S
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem _ hi))
    · simp [hx i hi]

/-- Dimension of `coordSubspace F k S`. -/
theorem finrank_coordSubspace (F : Type*) [Field F] (k : ℕ) (S : Finset (Fin k)) :
    Module.finrank F (coordSubspace F k S) = S.card := by
  rw [coordSubspace_def]
  have hli := Pi.linearIndependent_single_one (Fin k) F
  have himg : ((fun i : Fin k ↦ Pi.single i (1 : F)) '' (S : Set (Fin k))) =
      Set.range ((fun i : Fin k ↦ Pi.single i (1 : F)) ∘ (Subtype.val : S → Fin k)) := by
    ext x
    simp
  rw [himg, finrank_span_eq_card (hli.comp (Subtype.val : S → Fin k) Subtype.val_injective)]
  simp

/-- Intersection of two coordinate subspaces corresponds to the intersection of their supports. -/
theorem coordSubspace_inf (F : Type*) [Field F] (k : ℕ) (S₁ S₂ : Finset (Fin k)) :
    coordSubspace F k S₁ ⊓ coordSubspace F k S₂ = coordSubspace F k (S₁ ∩ S₂) := by
  ext x
  rw [Submodule.mem_inf, mem_coordSubspace, mem_coordSubspace, mem_coordSubspace]
  simp only [Finset.mem_inter]
  constructor
  · intro ⟨h₁, h₂⟩ i hi
    by_cases hi₁ : i ∈ S₁
    · exact h₂ i fun hi₂ ↦ hi ⟨hi₁, hi₂⟩
    · exact h₁ i hi₁
  · intro h
    exact ⟨fun i hi₁ ↦ h i fun h12 ↦ hi₁ h12.1, fun i hi₂ ↦ h i fun h12 ↦ hi₂ h12.2⟩

/-- Linear independence and coordinate-subspace intersection dimension for a family of vectors
with pairwise disjoint nonempty supports. -/
lemma finrank_inter_disjointSupportSpan {F : Type*} [Field F] {m k : ℕ}
    (v : Fin m → (Fin k → F)) (supp : Fin m → Finset (Fin k))
    (hsupp : ∀ a i, v a i ≠ 0 ↔ i ∈ supp a) (hne : ∀ a, (supp a).Nonempty)
    (hdisj : Pairwise fun a b ↦ Disjoint (supp a) (supp b)) :
    LinearIndependent F v ∧
      Module.finrank F (Submodule.span F (Set.range v)) = m ∧
      ∀ S : Finset (Fin k),
        Module.finrank F ↥(coordSubspace F k S ⊓ Submodule.span F (Set.range v)) =
          (Finset.univ.filter fun a : Fin m ↦ supp a ⊆ S).card := by
  have hli : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a₀
    obtain ⟨i, hi⟩ := hne a₀
    have hvi : v a₀ i ≠ 0 := (hsupp a₀ i).mpr hi
    have hzero : (∑ a : Fin m, c a • v a) i = 0 := by rw [hc]; rfl
    rw [Finset.sum_apply] at hzero
    have hsingle : ∑ a : Fin m, (c a • v a) i = c a₀ * v a₀ i := by
      refine Finset.sum_eq_single a₀ (fun a _ ha ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
      have hnot : i ∉ supp a := Finset.disjoint_right.mp (hdisj ha) hi
      have hv0 : v a i = 0 := by by_contra h; exact hnot ((hsupp a i).mp h)
      simp [hv0]
    rw [hsingle] at hzero
    exact (mul_eq_zero.mp hzero).resolve_right hvi
  refine ⟨hli, by rw [finrank_span_eq_card hli, Fintype.card_fin], fun S ↦ ?_⟩
  let A : Finset (Fin m) := Finset.univ.filter fun a : Fin m ↦ supp a ⊆ S
  have heq : coordSubspace F k S ⊓ Submodule.span F (Set.range v) =
      Submodule.span F (v '' (A : Set (Fin m))) := by
    refine le_antisymm ?_ (le_inf
      (Submodule.span_le.mpr (Set.image_subset_iff.mpr fun a ha ↦
        mem_coordSubspace.mpr fun i hiS ↦ by
          have haS : supp a ⊆ S := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
          by_contra hne0
          exact hiS (haS ((hsupp a i).mp hne0))))
      (Submodule.span_mono (Set.image_subset_range v A)))
    intro x ⟨hx_coord, hx_span⟩
    change x ∈ coordSubspace F k S at hx_coord
    rw [mem_coordSubspace] at hx_coord
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx_span
    have hsum_c : (c.sum fun i a ↦ a • v i) = ∑ i : Fin m, c i • v i :=
      Finsupp.sum_fintype c (fun i a ↦ a • v i) (fun _ ↦ zero_smul F _)
    rw [hsum_c] at hx_coord ⊢
    have hc_zero : ∀ a ∉ A, c a = 0 := by
      intro a₀ ha₀
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_subset] at ha₀
      obtain ⟨i, hi_supp, hiS⟩ := ha₀
      have hxi : (∑ a : Fin m, c a • v a) i = 0 := hx_coord i hiS
      have hval : (∑ a : Fin m, c a • v a) i = c a₀ * v a₀ i := by
        rw [Finset.sum_apply]
        refine Finset.sum_eq_single a₀ (fun a _ ha ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
        have hnot : i ∉ supp a := Finset.disjoint_right.mp (hdisj ha) hi_supp
        have hv0 : v a i = 0 := by by_contra h; exact hnot ((hsupp a i).mp h)
        simp [hv0]
      rw [hval] at hxi
      exact (mul_eq_zero.mp hxi).resolve_right ((hsupp a₀ i).mpr hi_supp)
    refine Submodule.sum_mem _ fun a _ ↦ ?_
    by_cases ha : a ∈ A
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem v ha))
    · simp [hc_zero a ha]
  have himg : v '' (A : Set (Fin m)) = Set.range (v ∘ (Subtype.val : A → Fin m)) := by
    ext x
    simp
  rw [heq, himg, finrank_span_eq_card (hli.comp (Subtype.val : A → Fin m) Subtype.val_injective),
    Fintype.card_subtype, Finset.filter_univ_mem]

end CoordinateSubspaces

/-! ### Modified Solomon–Stiffler code construction and column counting -/

section CodeConstruction

/-- First coordinate subspace $U_1 = \mathrm{span}\{\mathbf{e}_0\} \le \mathbb{F}_q^k$ of
dimension $1$. -/
def mssSubspace1 (F : Type*) [Field F] (k : ℕ) : Submodule F (Fin k → F) :=
  coordSubspace F k (Finset.univ.filter fun i : Fin k ↦ i.1 = 0)

/-- Second coordinate subspace $U_2 = \mathrm{span}\{\mathbf{e}_0, \dots, \mathbf{e}_{u_2 - 1}\}
\le \mathbb{F}_q^k$ of dimension $u_2$. -/
def mssSubspace2 (F : Type*) [Field F] (u₂ k : ℕ) : Submodule F (Fin k → F) :=
  coordSubspace F k (Finset.univ.filter fun i : Fin k ↦ i.1 < u₂)

/-- Third coordinate subspace $U_3 = \mathrm{span}(\{\mathbf{e}_0\} \cup
\{\mathbf{e}_{k + 1 - u_3}, \dots, \mathbf{e}_{k - 1}\}) \le \mathbb{F}_q^k$ of dimension
$u_3$. -/
def mssSubspace3 (F : Type*) [Field F] (u₃ k : ℕ) : Submodule F (Fin k → F) :=
  coordSubspace F k (Finset.univ.filter fun i : Fin k ↦ i.1 = 0 ∨ k + 1 - u₃ ≤ i.1)

/-- Defining equation for `mssSubspace1`. -/
theorem mssSubspace1_def (F : Type*) [Field F] (k : ℕ) :
    mssSubspace1 F k = coordSubspace F k (Finset.univ.filter fun i : Fin k ↦ i.1 = 0) :=
  rfl

/-- Defining equation for `mssSubspace2`. -/
theorem mssSubspace2_def (F : Type*) [Field F] (u₂ k : ℕ) :
    mssSubspace2 F u₂ k = coordSubspace F k (Finset.univ.filter fun i : Fin k ↦ i.1 < u₂) :=
  rfl

/-- Defining equation for `mssSubspace3`. -/
theorem mssSubspace3_def (F : Type*) [Field F] (u₃ k : ℕ) :
    mssSubspace3 F u₃ k =
      coordSubspace F k (Finset.univ.filter fun i : Fin k ↦ i.1 = 0 ∨ k + 1 - u₃ ≤ i.1) :=
  rfl

/-- Membership characterization for `mssSubspace1`. -/
@[simp, grind =]
theorem mem_mssSubspace1 {F : Type*} [Field F] {k : ℕ} {x : Fin k → F} :
    x ∈ mssSubspace1 F k ↔ ∀ i : Fin k, i.1 ≠ 0 → x i = 0 := by
  rw [mssSubspace1_def, mem_coordSubspace]
  simp

/-- Membership characterization for `mssSubspace2`. -/
@[simp, grind =]
theorem mem_mssSubspace2 {F : Type*} [Field F] {u₂ k : ℕ} {x : Fin k → F} :
    x ∈ mssSubspace2 F u₂ k ↔ ∀ i : Fin k, u₂ ≤ i.1 → x i = 0 := by
  rw [mssSubspace2_def, mem_coordSubspace]
  simp

/-- Membership characterization for `mssSubspace3`. -/
@[simp, grind =]
theorem mem_mssSubspace3 {F : Type*} [Field F] {u₃ k : ℕ} {x : Fin k → F} :
    x ∈ mssSubspace3 F u₃ k ↔ ∀ i : Fin k, i.1 ≠ 0 → i.1 < k + 1 - u₃ → x i = 0 := by
  rw [mssSubspace3_def, mem_coordSubspace]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_le, and_imp]

/-- Cardinality of `{i : Fin k | i.1 < u}` equals `u` when `u ≤ k`. -/
lemma card_filter_lt_fin {k u : ℕ} (huk : u ≤ k) :
    (Finset.univ.filter fun i : Fin k ↦ i.1 < u).card = u := by
  rw [← Fintype.card_coe]
  refine (Fintype.card_congr ?_).trans (Fintype.card_fin u)
  exact
    { toFun := fun i ↦ ⟨i.1.1, (Finset.mem_filter.mp i.2).2⟩
      invFun := fun j ↦ ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩
      left_inv := fun i ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun j ↦ Fin.ext rfl }

private lemma card_filter_zero_fin {k : ℕ} (hk : 1 ≤ k) :
    (Finset.univ.filter fun i : Fin k ↦ i.1 = 0).card = 1 := by
  have heq : (Finset.univ.filter fun i : Fin k ↦ i.1 = 0) = {⟨0, by omega⟩} := by
    ext i
    simp [Fin.ext_iff]
  rw [heq, Finset.card_singleton]

private lemma card_filter_tail_fin {k u₃ : ℕ} (hu₃1 : 1 ≤ u₃) (hu₃k : u₃ ≤ k) :
    (Finset.univ.filter fun i : Fin k ↦ i.1 = 0 ∨ k + 1 - u₃ ≤ i.1).card = u₃ := by
  let S_tail : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ k + 1 - u₃ ≤ i.1
  let z : Fin k := ⟨0, by omega⟩
  have hz_not : z ∉ S_tail := by
    simp only [S_tail, Finset.mem_filter, Finset.mem_univ, true_and, z]
    omega
  have hunion : (Finset.univ.filter fun i : Fin k ↦ i.1 = 0 ∨ k + 1 - u₃ ≤ i.1) =
      insert z S_tail := by
    ext i
    simp only [S_tail, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, z]
  have htail : S_tail.card = u₃ - 1 := by
    rw [← Fintype.card_coe]
    refine (Fintype.card_congr ?_).trans (Fintype.card_fin (u₃ - 1))
    exact
      { toFun := fun i ↦ ⟨i.1.1 - (k + 1 - u₃),
          Nat.sub_lt_left_of_lt_add (Finset.mem_filter.mp i.2).2
            (by have := i.1.isLt; omega)⟩
        invFun := fun j ↦ ⟨⟨k + 1 - u₃ + j.1,
          Nat.add_lt_of_lt_sub (by have := j.2; omega)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _⟩⟩
        left_inv := fun i ↦ by
          have hge := (Finset.mem_filter.mp i.2).2
          exact Subtype.ext (Fin.ext (Nat.add_sub_cancel' hge))
        right_inv := fun j ↦ Fin.ext (Nat.add_sub_cancel_left _ _) }
  rw [hunion, Finset.card_insert_of_notMem hz_not, htail]
  omega

/-- Dimension of `mssSubspace1 F k` is `1` when `1 ≤ k`. -/
@[simp]
theorem finrank_mssSubspace1 (F : Type*) [Field F] {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank F (mssSubspace1 F k) = 1 := by
  rw [mssSubspace1_def, finrank_coordSubspace, card_filter_zero_fin hk]

/-- Dimension of `mssSubspace2 F u₂ k` is `u₂` when `u₂ ≤ k`. -/
@[simp]
theorem finrank_mssSubspace2 (F : Type*) [Field F] {u₂ k : ℕ} (hu₂ : u₂ ≤ k) :
    Module.finrank F (mssSubspace2 F u₂ k) = u₂ := by
  rw [mssSubspace2_def, finrank_coordSubspace, card_filter_lt_fin hu₂]

/-- Dimension of `mssSubspace3 F u₃ k` is `u₃` when `1 ≤ u₃ ≤ k`. -/
@[simp]
theorem finrank_mssSubspace3 (F : Type*) [Field F] {u₃ k : ℕ} (hu₃1 : 1 ≤ u₃) (hu₃k : u₃ ≤ k) :
    Module.finrank F (mssSubspace3 F u₃ k) = u₃ := by
  rw [mssSubspace3_def, finrank_coordSubspace, card_filter_tail_fin hu₃1 hu₃k]

/-- Intersection identity $U_2 \sqcap U_3 = U_1$ whenever $1 \le u_2$, $u_3 \le k$, and
$u_2 + u_3 \le k + 1$. -/
theorem mssSubspace2_inf_mssSubspace3 (F : Type*) [Field F] {u₂ u₃ k : ℕ}
    (hu₂ : 1 ≤ u₂) (hu₃ : u₃ ≤ k) (hsum : u₂ + u₃ ≤ k + 1) :
    mssSubspace2 F u₂ k ⊓ mssSubspace3 F u₃ k = mssSubspace1 F k := by
  rw [mssSubspace2_def, mssSubspace3_def, mssSubspace1_def, coordSubspace_inf]
  congr 1
  ext i
  simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- Column index set of the modified Solomon–Stiffler code: projective points
$p \in \mathbb{P}(\mathbb{F}_q^k)$ whose representatives lie outside $U_2 \cup U_3$. -/
def ModifiedSolomonStifflerIdx (F : Type*) [Field F] (u₂ u₃ k : ℕ) : Type _ :=
  {p : Projectivization F (Fin k → F) // p.rep ∉ mssSubspace2 F u₂ k ∧ p.rep ∉ mssSubspace3 F u₃ k}

/-- Defining equation for `ModifiedSolomonStifflerIdx`. -/
theorem modifiedSolomonStifflerIdx_def (F : Type*) [Field F] (u₂ u₃ k : ℕ) :
    ModifiedSolomonStifflerIdx F u₂ u₃ k =
      {p : Projectivization F (Fin k → F) //
        p.rep ∉ mssSubspace2 F u₂ k ∧ p.rep ∉ mssSubspace3 F u₃ k} :=
  rfl

/-- `ModifiedSolomonStifflerIdx F u₂ u₃ k` is finite over any finite field `F`. -/
noncomputable instance instFintypeModifiedSolomonStifflerIdx
    (F : Type*) [Field F] [Finite F] (u₂ u₃ k : ℕ) :
    Fintype (ModifiedSolomonStifflerIdx F u₂ u₃ k) :=
  let _ : Finite (Fin k → F) := Pi.finite
  let _ : Finite (Projectivization F (Fin k → F)) := Projectivization.finite_of_finite F _
  let _ : Finite (ModifiedSolomonStifflerIdx F u₂ u₃ k) := Subtype.finite
  Fintype.ofFinite _

/-- Generator matrix $G$ of the modified Solomon–Stiffler code: its columns are the canonical
representatives `p.rep` for $p \in \mathbb{P}(\mathbb{F}_q^k) \setminus (\mathbb{P}(U_2) \cup
\mathbb{P}(U_3))$. -/
noncomputable def modifiedSolomonStifflerGen (F : Type*) [Field F] (u₂ u₃ k : ℕ) :
    Matrix (Fin k) (ModifiedSolomonStifflerIdx F u₂ u₃ k) F :=
  fun r p ↦ p.1.rep r

/-- Defining equation for `modifiedSolomonStifflerGen`. -/
theorem modifiedSolomonStifflerGen_def (F : Type*) [Field F] (u₂ u₃ k : ℕ) :
    modifiedSolomonStifflerGen F u₂ u₃ k = fun r p ↦ p.1.rep r :=
  rfl

/-- Entrywise evaluation of `modifiedSolomonStifflerGen`. -/
@[simp, grind =]
theorem modifiedSolomonStifflerGen_apply (F : Type*) [Field F] (u₂ u₃ k : ℕ)
    (r : Fin k) (p : ModifiedSolomonStifflerIdx F u₂ u₃ k) :
    modifiedSolomonStifflerGen F u₂ u₃ k r p = p.1.rep r :=
  rfl

/-- Column evaluation of `modifiedSolomonStifflerGen`. -/
@[simp, grind =]
theorem modifiedSolomonStifflerGen_col (F : Type*) [Field F] (u₂ u₃ k : ℕ)
    (p : ModifiedSolomonStifflerIdx F u₂ u₃ k) :
    (modifiedSolomonStifflerGen F u₂ u₃ k).col p = p.1.rep :=
  rfl

/-- The modified Solomon–Stiffler linear code $C \le \mathbb{F}_q^n$ generated by the rows of
`modifiedSolomonStifflerGen F u₂ u₃ k`. -/
noncomputable def modifiedSolomonStifflerCode (F : Type*) [Field F] (u₂ u₃ k : ℕ) :
    LinearCode F (ModifiedSolomonStifflerIdx F u₂ u₃ k) :=
  (modifiedSolomonStifflerGen F u₂ u₃ k).generatedBy

/-- Defining equation for `modifiedSolomonStifflerCode`. -/
theorem modifiedSolomonStifflerCode_def (F : Type*) [Field F] (u₂ u₃ k : ℕ) :
    modifiedSolomonStifflerCode F u₂ u₃ k = (modifiedSolomonStifflerGen F u₂ u₃ k).generatedBy :=
  rfl

/-- Membership characterization for `modifiedSolomonStifflerCode`. -/
@[simp, grind =]
theorem mem_modifiedSolomonStifflerCode_iff (F : Type*) [Field F] (u₂ u₃ k : ℕ)
    (x : ModifiedSolomonStifflerIdx F u₂ u₃ k → F) :
    x ∈ modifiedSolomonStifflerCode F u₂ u₃ k ↔
      ∃ y : Fin k → F, y ᵥ* modifiedSolomonStifflerGen F u₂ u₃ k = x := by
  rw [modifiedSolomonStifflerCode_def, Matrix.mem_generatedBy_iff]

private lemma ncard_projSet_eq {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] (U : Submodule F V) :
    {p : Projectivization F V | p.rep ∈ U}.ncard =
      (Fintype.card F ^ Module.finrank F U - 1) / (Fintype.card F - 1) := by
  let f : Projectivization F U → Projectivization F V :=
    Projectivization.map U.subtype U.subtype_injective
  have hf_inj : Function.Injective f :=
    Projectivization.map_injective U.subtype U.subtype_injective
  have hrange : Set.range f = {p : Projectivization F V | p.rep ∈ U} := by
    ext p
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨q, rfl⟩
      induction q using Projectivization.ind with | h w hw =>
      dsimp only [f]
      rw [Projectivization.map_mk]
      obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F (U.subtype w) (by simpa using hw)
      have hrep : (Projectivization.mk F (U.subtype w) (by simpa using hw)).rep =
          (a : F) • w.1 := by
        simpa [Units.smul_def] using ha.symm
      rw [hrep]
      exact U.smul_mem _ w.2
    · intro hp
      have hw0 : (⟨p.rep, hp⟩ : U) ≠ 0 := by simpa [Subtype.ext_iff] using p.rep_ne_zero
      refine ⟨Projectivization.mk F ⟨p.rep, hp⟩ hw0, ?_⟩
      dsimp only [f]
      rw [Projectivization.map_mk]
      exact p.mk_rep
  rw [← hrange, Set.ncard_range_of_injective hf_inj,
    Projectivization.card_of_finrank F U rfl, Nat.card_eq_fintype_card,
    pow_sub_one_div_sub_one_eq_sum_range Fintype.one_lt_card]

private lemma colMemSubspaceCount_mss_aux {F : Type*} [Field F] [Fintype F]
    {u₂ u₃ k : ℕ} (hu₂ : 1 ≤ u₂) (hu₃ : u₃ ≤ k) (hsum : u₂ + u₃ ≤ k + 1)
    (W : Submodule F (Fin k → F)) :
    colMemSubspaceCount (modifiedSolomonStifflerGen F u₂ u₃ k) W +
        (Fintype.card F ^ Module.finrank F ↥(mssSubspace2 F u₂ k ⊓ W) - 1) /
          (Fintype.card F - 1) +
        (Fintype.card F ^ Module.finrank F ↥(mssSubspace3 F u₃ k ⊓ W) - 1) /
          (Fintype.card F - 1) =
      (Fintype.card F ^ Module.finrank F W - 1) / (Fintype.card F - 1) +
        (Fintype.card F ^ Module.finrank F ↥(mssSubspace1 F k ⊓ W) - 1) /
          (Fintype.card F - 1) := by
  set q := Fintype.card F
  set U₁ := mssSubspace1 F k
  set U₂ := mssSubspace2 F u₂ k
  set U₃ := mssSubspace3 F u₃ k
  have hq : 2 ≤ q := Fintype.one_lt_card
  let _ : Finite (Fin k → F) := Pi.finite
  let _ : Finite (Projectivization F (Fin k → F)) := Projectivization.finite_of_finite F _
  let SW : Set (Projectivization F (Fin k → F)) := {p | p.rep ∈ W}
  let S₂ : Set (Projectivization F (Fin k → F)) := {p | p.rep ∈ U₂ ⊓ W}
  let S₃ : Set (Projectivization F (Fin k → F)) := {p | p.rep ∈ U₃ ⊓ W}
  let S₁ : Set (Projectivization F (Fin k → F)) := {p | p.rep ∈ U₁ ⊓ W}
  have hinter : S₂ ∩ S₃ = S₁ := by
    ext p
    simp only [S₂, S₃, S₁, Set.mem_inter_iff, Set.mem_ofPred_eq, Submodule.mem_inf]
    have hinf : U₂ ⊓ U₃ = U₁ := mssSubspace2_inf_mssSubspace3 F hu₂ hu₃ hsum
    have hmem : p.rep ∈ U₂ ∧ p.rep ∈ U₃ ↔ p.rep ∈ U₁ := by
      rw [← Submodule.mem_inf, hinf]
    tauto
  have hunion_sub : S₂ ∪ S₃ ⊆ SW := by
    rintro p (hp | hp) <;> exact hp.2
  have hbij : Nat.card {p : ModifiedSolomonStifflerIdx F u₂ u₃ k //
      (modifiedSolomonStifflerGen F u₂ u₃ k).col p ∈ W} = (SW \ (S₂ ∪ S₃)).ncard := by
    rw [Set.ncard_def]
    refine Nat.card_congr ?_
    exact
      { toFun := fun p ↦ ⟨p.1.1, by
          simp only [SW, S₂, S₃, Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq,
            Submodule.mem_inf, not_or, not_and]
          exact ⟨p.2, fun h2 _ ↦ p.1.2.1 h2, fun h3 _ ↦ p.1.2.2 h3⟩⟩
        invFun := fun p ↦ ⟨⟨p.1,
          fun h2 ↦ p.2.2 (Or.inl ⟨h2, p.2.1⟩),
          fun h3 ↦ p.2.2 (Or.inr ⟨h3, p.2.1⟩)⟩, p.2.1⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hdiff : (SW \ (S₂ ∪ S₃)).ncard + (S₂ ∪ S₃).ncard = SW.ncard :=
    Set.ncard_sdiff_add_ncard_of_subset hunion_sub (Set.toFinite SW)
  have hunion : (S₂ ∪ S₃).ncard + S₁.ncard = S₂.ncard + S₃.ncard := by
    rw [← hinter]
    exact Set.ncard_union_add_ncard_inter S₂ S₃ (Set.toFinite S₂) (Set.toFinite S₃)
  rw [colMemSubspaceCount_def, hbij]
  have hSW : SW.ncard = (q ^ Module.finrank F W - 1) / (q - 1) := ncard_projSet_eq W
  have hS₂ : S₂.ncard = (q ^ Module.finrank F ↥(U₂ ⊓ W) - 1) / (q - 1) :=
    ncard_projSet_eq (U₂ ⊓ W)
  have hS₃ : S₃.ncard = (q ^ Module.finrank F ↥(U₃ ⊓ W) - 1) / (q - 1) :=
    ncard_projSet_eq (U₃ ⊓ W)
  have hS₁ : S₁.ncard = (q ^ Module.finrank F ↥(U₁ ⊓ W) - 1) / (q - 1) :=
    ncard_projSet_eq (U₁ ⊓ W)
  omega

/-- Column-counting identity for `modifiedSolomonStifflerGen`: for any subspace
$W \le \mathbb{F}_q^k$,
$$m_G(W) = \frac{q^{\dim W} - 1}{q - 1} - \frac{q^{\dim(U_2 \sqcap W)} - 1}{q - 1} -
\frac{q^{\dim(U_3 \sqcap W)} - 1}{q - 1} + \frac{q^{\dim(U_1 \sqcap W)} - 1}{q - 1}.$$ -/
theorem colMemSubspaceCount_modifiedSolomonStifflerGen {F : Type*} [Field F] [Fintype F]
    {u₂ u₃ k : ℕ} (hu₂ : 1 ≤ u₂) (hu₃ : u₃ ≤ k) (hsum : u₂ + u₃ ≤ k + 1)
    (W : Submodule F (Fin k → F)) :
    colMemSubspaceCount (modifiedSolomonStifflerGen F u₂ u₃ k) W =
      (Fintype.card F ^ Module.finrank F W - 1) / (Fintype.card F - 1) +
        (Fintype.card F ^ Module.finrank F ↥(mssSubspace1 F k ⊓ W) - 1) /
          (Fintype.card F - 1) -
        (Fintype.card F ^ Module.finrank F ↥(mssSubspace2 F u₂ k ⊓ W) - 1) /
          (Fintype.card F - 1) -
        (Fintype.card F ^ Module.finrank F ↥(mssSubspace3 F u₃ k ⊓ W) - 1) /
          (Fintype.card F - 1) := by
  have h := colMemSubspaceCount_mss_aux hu₂ hu₃ hsum W
  omega

/-- Upper bound `(q ^ u₂ - 1) / (q - 1) + (q ^ u₃ - 1) / (q - 1) ≤ (q ^ k - 1) / (q - 1)` for
`2 ≤ q` and `u₂, u₃ < k`. -/
lemma pow_div_add_pow_div_le {q u₂ u₃ k : ℕ} (hq : 2 ≤ q)
    (hu₂k : u₂ < k) (hu₃k : u₃ < k) :
    (q ^ u₂ - 1) / (q - 1) + (q ^ u₃ - 1) / (q - 1) ≤ (q ^ k - 1) / (q - 1) := by
  have h1 : q ^ u₂ ≤ q ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : q ^ u₃ ≤ q ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 2 * q ^ (k - 1) ≤ q * q ^ (k - 1) := Nat.mul_le_mul_right _ hq
  have hsucc : q * q ^ (k - 1) = q ^ k := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hu₂_one : 1 ≤ q ^ u₂ := Nat.one_le_pow _ _ (by omega)
  have hu₃_one : 1 ≤ q ^ u₃ := Nat.one_le_pow _ _ (by omega)
  have hk_one : 1 ≤ q ^ k := Nat.one_le_pow _ _ (by omega)
  have hu₂ : (q - 1) * ((q ^ u₂ - 1) / (q - 1)) = q ^ u₂ - 1 := by
    rw [pow_sub_one_div_sub_one_eq_sum_range hq, sub_one_mul_sum_range_pow]
  have hu₃ : (q - 1) * ((q ^ u₃ - 1) / (q - 1)) = q ^ u₃ - 1 := by
    rw [pow_sub_one_div_sub_one_eq_sum_range hq, sub_one_mul_sum_range_pow]
  have hkq : (q - 1) * ((q ^ k - 1) / (q - 1)) = q ^ k - 1 := by
    rw [pow_sub_one_div_sub_one_eq_sum_range hq, sub_one_mul_sum_range_pow]
  have hmul : (q - 1) * ((q ^ u₂ - 1) / (q - 1) + (q ^ u₃ - 1) / (q - 1)) ≤
      (q - 1) * ((q ^ k - 1) / (q - 1)) := by
    rw [Nat.mul_add, hu₂, hu₃, hkq]
    omega
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-- Block length $n$ of the modified Solomon–Stiffler code:
$$n = \frac{q^k - 1}{q - 1} - \frac{q^{u_2} - 1}{q - 1} - \frac{q^{u_3} - 1}{q - 1} + 1.$$ -/
theorem card_modifiedSolomonStifflerIdx (F : Type*) [Field F] [Fintype F]
    {u₂ u₃ k : ℕ} (hu₂1 : 1 ≤ u₂) (hu₂k : u₂ < k) (hu₃1 : 1 ≤ u₃) (hu₃k : u₃ < k)
    (hsum : u₂ + u₃ ≤ k + 1) :
    Fintype.card (ModifiedSolomonStifflerIdx F u₂ u₃ k) =
      (Fintype.card F ^ k - 1) / (Fintype.card F - 1) -
        (Fintype.card F ^ u₂ - 1) / (Fintype.card F - 1) -
        (Fintype.card F ^ u₃ - 1) / (Fintype.card F - 1) + 1 := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hk1 : 1 ≤ k := by omega
  have htop := colMemSubspaceCount_mss_aux hu₂1 hu₃k.le hsum (⊤ : Submodule F (Fin k → F))
  rw [colMemSubspaceCount_top, finrank_top, Module.finrank_fin_fun,
    inf_top_eq, inf_top_eq, inf_top_eq,
    finrank_mssSubspace1 F hk1, finrank_mssSubspace2 F hu₂k.le,
    finrank_mssSubspace3 F hu₃1 hu₃k.le] at htop
  have h1 : (Fintype.card F ^ 1 - 1) / (Fintype.card F - 1) = 1 := by
    rw [pow_one]
    exact Nat.div_self (by omega)
  have hle := pow_div_add_pow_div_le hq hu₂k hu₃k
  rw [h1] at htop
  have hsub : Fintype.card (ModifiedSolomonStifflerIdx F u₂ u₃ k) =
      (Fintype.card F ^ k - 1) / (Fintype.card F - 1) -
        (Fintype.card F ^ u₂ - 1) / (Fintype.card F - 1) -
        (Fintype.card F ^ u₃ - 1) / (Fintype.card F - 1) + 1 := by
    have hle1 : (Fintype.card F ^ u₂ - 1) / (Fintype.card F - 1) +
        (Fintype.card F ^ u₃ - 1) / (Fintype.card F - 1) ≤
        (Fintype.card F ^ k - 1) / (Fintype.card F - 1) := hle
    refine Nat.eq_of_mul_eq_mul_left (by omega : 0 < 1) ?_
    omega
  exact hsub

/-- Consecutive `q`-adic quotient difference
`(q ^ m - 1) / (q - 1) - (q ^ (m - 1) - 1) / (q - 1) = q ^ (m - 1)` for `2 ≤ q` and `1 ≤ m`. -/
lemma pow_sub_one_div_sub_pred {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    (q ^ m - 1) / (q - 1) - (q ^ (m - 1) - 1) / (q - 1) = q ^ (m - 1) := by
  rw [← pow_sub_pow_div_sub_one_eq_sub hq (by omega : m - 1 ≤ m)]
  have hpow : q ^ m - q ^ (m - 1) = (q - 1) * q ^ (m - 1) := by
    have hsucc : q ^ m = q * q ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm]
    rw [hsucc, Nat.mul_sub_right_distrib, one_mul]
  rw [hpow, Nat.mul_div_cancel_left _ (by omega)]

/-- Strict inequality `q ^ (u₂ - 1) + q ^ (u₃ - 1) < q ^ (k - 1)` for `2 ≤ q` and
`1 ≤ u₂ < u₃ < k`. -/
lemma pow_sub_add_pow_sub_lt {q u₂ u₃ k : ℕ} (hq : 2 ≤ q)
    (hu₂ : 1 ≤ u₂) (hu₂₃ : u₂ < u₃) (hu₃k : u₃ < k) :
    q ^ (u₂ - 1) + q ^ (u₃ - 1) < q ^ (k - 1) := by
  have h1 : q ^ (u₂ - 1) < q ^ (k - 2) := Nat.pow_lt_pow_right (by omega) (by omega)
  have h2 : q ^ (u₃ - 1) ≤ q ^ (k - 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 2 * q ^ (k - 2) ≤ q * q ^ (k - 2) := Nat.mul_le_mul_right _ hq
  have hpow : q * q ^ (k - 2) = q ^ (k - 1) := by
    rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
  omega

private lemma finrank_inter_hyperplane_ge {F : Type*} [Field F] {k : ℕ}
    (U W : Submodule F (Fin k → F)) (hW : Module.finrank F W = k - 1) :
    Module.finrank F U - 1 ≤ Module.finrank F ↥(U ⊓ W) := by
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq U W
  have hle : Module.finrank F ↥(U ⊔ W) ≤ k := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_mono (le_top : U ⊔ W ≤ ⊤)
  omega

/-- Injectivity of the encoding map `y ↦ y ᵥ* G` for `modifiedSolomonStifflerGen`. -/
theorem injective_vecMulLinear_modifiedSolomonStifflerGen (F : Type*) [Field F] [Finite F]
    {u₂ u₃ k : ℕ} (hu₂1 : 1 < u₂) (hu₂₃ : u₂ < u₃) (hu₃k : u₃ < k) (hsum : u₂ + u₃ ≤ k + 1) :
    Function.Injective (modifiedSolomonStifflerGen F u₂ u₃ k).vecMulLinear := by
  cases nonempty_fintype F
  rw [injective_iff_map_eq_zero]
  intro y hy
  by_contra hy0
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hk1 : 1 ≤ k := by omega
  let W : Submodule F (Fin k → F) := Submodule.euclideanDual (Submodule.span F {y})
  have hWdim : Module.finrank F W = k - 1 := by
    have hadd := Submodule.finrank_add_finrank_euclideanDual (Submodule.span F {y})
    rw [finrank_span_singleton hy0, Fintype.card_fin] at hadd
    change 1 + Module.finrank F W = k at hadd
    omega
  have hall : colMemSubspaceCount (modifiedSolomonStifflerGen F u₂ u₃ k) W =
      Fintype.card (ModifiedSolomonStifflerIdx F u₂ u₃ k) := by
    rw [colMemSubspaceCount_def]
    have heq : {p : ModifiedSolomonStifflerIdx F u₂ u₃ k //
        (modifiedSolomonStifflerGen F u₂ u₃ k).col p ∈ W} ≃
        ModifiedSolomonStifflerIdx F u₂ u₃ k :=
      { toFun := Subtype.val
        invFun := fun p ↦ ⟨p, (Submodule.mem_euclideanDual).mpr fun z hz ↦ by
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
          have hp0 : (modifiedSolomonStifflerGen F u₂ u₃ k).vecMulLinear y p = 0 :=
            congrFun hy p
          rw [Matrix.vecMulLinear_apply, Matrix.vecMul_eq_sum] at hp0
          have hdot : y ⬝ᵥ p.1.rep = 0 := by
            simpa [dotProduct] using hp0
          rw [modifiedSolomonStifflerGen_col, smul_dotProduct, hdot, smul_zero]⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card]
  have hm := colMemSubspaceCount_mss_aux (by omega : 1 ≤ u₂) hu₃k.le hsum W
  rw [hall, card_modifiedSolomonStifflerIdx F (by omega) (by omega) (by omega) hu₃k hsum,
    hWdim] at hm
  set q := Fintype.card F
  have hv₁ : Module.finrank F ↥(mssSubspace1 F k ⊓ W) ≤ 1 :=
    (Submodule.finrank_mono inf_le_left).trans (finrank_mssSubspace1 F hk1).le
  have hv₂ : u₂ - 1 ≤ Module.finrank F ↥(mssSubspace2 F u₂ k ⊓ W) := by
    have hge := finrank_inter_hyperplane_ge (mssSubspace2 F u₂ k) W hWdim
    rwa [finrank_mssSubspace2 F (by omega : u₂ ≤ k)] at hge
  have hv₃ : u₃ - 1 ≤ Module.finrank F ↥(mssSubspace3 F u₃ k ⊓ W) := by
    have hge := finrank_inter_hyperplane_ge (mssSubspace3 F u₃ k) W hWdim
    rwa [finrank_mssSubspace3 F (by omega : 1 ≤ u₃) hu₃k.le] at hge
  have h1_le : (q ^ Module.finrank F ↥(mssSubspace1 F k ⊓ W) - 1) / (q - 1) ≤ 1 := by
    calc (q ^ Module.finrank F ↥(mssSubspace1 F k ⊓ W) - 1) / (q - 1)
        ≤ (q ^ 1 - 1) / (q - 1) := pow_sub_one_div_sub_one_mono hq hv₁
      _ = 1 := by rw [pow_one]; exact Nat.div_self (by omega)
  have h2_ge : (q ^ (u₂ - 1) - 1) / (q - 1) ≤
      (q ^ Module.finrank F ↥(mssSubspace2 F u₂ k ⊓ W) - 1) / (q - 1) :=
    pow_sub_one_div_sub_one_mono hq hv₂
  have h3_ge : (q ^ (u₃ - 1) - 1) / (q - 1) ≤
      (q ^ Module.finrank F ↥(mssSubspace3 F u₃ k ⊓ W) - 1) / (q - 1) :=
    pow_sub_one_div_sub_one_mono hq hv₃
  have hk_sub := pow_sub_one_div_sub_pred hq hk1
  have hu₂_sub := pow_sub_one_div_sub_pred hq (by omega : 1 ≤ u₂)
  have hu₃_sub := pow_sub_one_div_sub_pred hq (by omega : 1 ≤ u₃)
  have hlt := pow_sub_add_pow_sub_lt hq (by omega : 1 ≤ u₂) hu₂₃ hu₃k
  have hmono_k : (q ^ (k - 1) - 1) / (q - 1) ≤ (q ^ k - 1) / (q - 1) :=
    pow_sub_one_div_sub_one_mono hq (by omega)
  have hmono_u₂ : (q ^ (u₂ - 1) - 1) / (q - 1) ≤ (q ^ u₂ - 1) / (q - 1) :=
    pow_sub_one_div_sub_one_mono hq (by omega)
  have hmono_u₃ : (q ^ (u₃ - 1) - 1) / (q - 1) ≤ (q ^ u₃ - 1) / (q - 1) :=
    pow_sub_one_div_sub_one_mono hq (by omega)
  omega

/-- Dimension of the modified Solomon–Stiffler code `modifiedSolomonStifflerCode F u₂ u₃ k`
equals `k`. -/
@[simp]
theorem finrank_modifiedSolomonStifflerCode (F : Type*) [Field F] [Finite F]
    {u₂ u₃ k : ℕ} (hu₂1 : 1 < u₂) (hu₂₃ : u₂ < u₃) (hu₃k : u₃ < k) (hsum : u₂ + u₃ ≤ k + 1) :
    Module.finrank F (modifiedSolomonStifflerCode F u₂ u₃ k) = k := by
  have hinj := injective_vecMulLinear_modifiedSolomonStifflerGen F hu₂1 hu₂₃ hu₃k hsum
  rw [modifiedSolomonStifflerCode_def, Matrix.generatedBy_def,
    LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

end CodeConstruction

end Papers.arxiv_2408_10005
