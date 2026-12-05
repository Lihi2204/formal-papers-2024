module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Reiher and Sofia Zotova,
   "Large sum-free sets in finite vector spaces I", arXiv:2408.11232 (v1),
   https://arxiv.org/abs/2408.11232. Original paper copyright (c) 2024 Christian Reiher and
   Sofia Zotova, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11232.FiberUniformity
public import Papers.arxiv_2408_11232.HierarchyDefs

import Mathlib.Algebra.Field.ZMod
import Papers.arxiv_2408_11232.FirstSteps

/-!
# Sparse Coordinate-Support Rigidity in Prime Vector Spaces

This module formalizes Proposition 4.1 from Section 4 of
Christian Reiher and Sofia Zotova, *Large sum-free sets in finite vector spaces I*
(`arXiv:2408.11232v1`):

For a prime $p = 6m - 1 \ge 11$ ($m \ge 2$), dimension $n \ge 2$, and a level-one sum-free set
$A \in \mathrm{SF}_1(\mathbb{F}_p^n)$ of size $|A| \ge (2m - 1) p^{n-1}$, if all first coordinates
of elements of $A$ lie in a subset $I \subseteq \mathbb{F}_p$ of cardinality $|I| \le p - 3$ (that
is, $A \subseteq I \times \mathbbF_p^{n-1}$), then $A$ is structured.

## Main declarations

- `Set.isStructured_of_mem_sumFreeHierarchy_one_of_support_le_of_eq_six_mul_sub_one`:
  Proposition 4.1 in `p = 6 * m - 1` (`2 ≤ m`) coordinates.
- `Set.isStructured_of_mem_sumFreeHierarchy_one_of_support_le`:
  parameter-free `p ≥ 11`, `p % 3 = 2`, `(p - 2) / 3 * p ^ (n - 1) ≤ A.ncard` form of
  Proposition 4.1.
- `Set.isStructured_of_mem_sumFreeHierarchy_one_of_subset_fiberUnion_support_le`:
  fiber-union product form `A ⊆ ZMod.fiberUnion hn1 (fun k ↦ if k ∈ I then Set.univ else ∅)`.
- `ZMod.exists_sparse_support_structured_fin_two_zmod_eleven`:
  concrete non-vacuity witness in `Fin 2 → ZMod 11` satisfying all hypotheses and conclusion of
  Proposition 4.1.

## Source correspondence

Formalizes Proposition 4.1 of `main.tex`
(`arXiv:2408.11232v1`, Section 4, pp. 9–11), combining the prefix sum-free extraction from
`FiberUniformity` with the one-dimensional classification and middle-third
rigidity from `FirstSteps`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_11232

open scoped Pointwise

namespace ZMod

section ModularCovers

private def scaleAddEquiv (p n : ℕ) (hp : p.Prime) (u : ZMod p) (hu : u ≠ 0) :
    (Fin n → ZMod p) ≃+ (Fin n → ZMod p) :=
  let _ : Fact p.Prime := ⟨hp⟩
  { toFun := fun x ↦ u • x
    invFun := fun x ↦ u⁻¹ • x
    left_inv := fun x ↦ inv_smul_smul₀ hu x
    right_inv := fun x ↦ smul_inv_smul₀ hu x
    map_add' := fun x y ↦ smul_add u x y }

private lemma univ_eq_iccSet_union_add_sub {p m : ℕ} (hm : 2 ≤ m) (hp_eq : p = 6 * m - 1) :
    let C := iccSet p (2 * m - 1) (4 * m - 3)
    Set.univ ⊆ C ∪ (C + C) ∪ (C - C) := by
  intro C z _
  have : NeZero p := ⟨by omega⟩
  have hz_lt : z.val < 6 * m - 1 := hp_eq ▸ z.val_lt
  by_cases h1 : z.val ≤ 2 * m - 2
  · right
    have ha : ((2 * m - 1 : ℕ) : ZMod p) ∈ C :=
      natCast_mem_iccSet (a := 2 * m - 1) (b := 4 * m - 3) (le_refl _) (by omega)
    have hb : ((2 * m - 1 + z.val : ℕ) : ZMod p) ∈ C :=
      natCast_mem_iccSet (a := 2 * m - 1) (b := 4 * m - 3) (by omega) (by omega)
    refine Set.mem_sub.mpr
      ⟨((2 * m - 1 + z.val : ℕ) : ZMod p), hb, ((2 * m - 1 : ℕ) : ZMod p), ha, ?_⟩
    push_cast
    ring_nf
    exact ZMod.natCast_zmod_val z
  · by_cases h2 : z.val ≤ 4 * m - 3
    · left; left
      exact ZMod.natCast_zmod_val z ▸
        natCast_mem_iccSet (a := 2 * m - 1) (b := 4 * m - 3) (by omega) h2
    · left; right
      by_cases h3 : z.val ≤ 6 * m - 4
      · have ha : ((2 * m - 1 : ℕ) : ZMod p) ∈ C :=
          natCast_mem_iccSet (a := 2 * m - 1) (b := 4 * m - 3) (le_refl _) (by omega)
        have hb : ((z.val - (2 * m - 1) : ℕ) : ZMod p) ∈ C :=
          natCast_mem_iccSet (a := 2 * m - 1) (b := 4 * m - 3) (by omega) (by omega)
        refine Set.mem_add.mpr
          ⟨((2 * m - 1 : ℕ) : ZMod p), ha, ((z.val - (2 * m - 1) : ℕ) : ZMod p), hb, ?_⟩
        have hcast : ((2 * m - 1 : ℕ) : ZMod p) + ((z.val - (2 * m - 1) : ℕ) : ZMod p) =
            ((z.val : ℕ) : ZMod p) := by
          rw [← Nat.cast_add, Nat.add_sub_of_le (by omega)]
        exact hcast.trans (ZMod.natCast_zmod_val z)
      · have ha : ((4 * m - 3 : ℕ) : ZMod p) ∈ C :=
          natCast_mem_iccSet (a := 2 * m - 1) (b := 4 * m - 3) (by omega) (le_refl _)
        have hb : ((z.val - (4 * m - 3) : ℕ) : ZMod p) ∈ C :=
          natCast_mem_iccSet (a := 2 * m - 1) (b := 4 * m - 3) (by omega) (by omega)
        refine Set.mem_add.mpr
          ⟨((4 * m - 3 : ℕ) : ZMod p), ha, ((z.val - (4 * m - 3) : ℕ) : ZMod p), hb, ?_⟩
        have hcast : ((4 * m - 3 : ℕ) : ZMod p) + ((z.val - (4 * m - 3) : ℕ) : ZMod p) =
            ((z.val : ℕ) : ZMod p) := by
          rw [← Nat.cast_add, Nat.add_sub_of_le (by omega)]
        exact hcast.trans (ZMod.natCast_zmod_val z)

private lemma iccSet_two_mul_subset_union_neg {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m)
    (hp_eq : p = 6 * m - 1) {C : Set (ZMod p)}
    (hsub : C ⊆ iccSet p (2 * m) (4 * m - 1)) (hcard : C.ncard = 2 * m - 1) :
    iccSet p (2 * m) (4 * m - 1) ⊆ C ∪ -C := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let I₀ := iccSet p (2 * m) (4 * m - 1)
  have hI₀_card : I₀.ncard = 2 * m := by
    rw [ncard_iccSet (by omega) (by omega)]
    omega
  have hdiff_card : (I₀ \ C).ncard = 1 := by
    rw [Set.ncard_sdiff hsub, hI₀_card, hcard]
    omega
  obtain ⟨d, hd_eq⟩ := Set.ncard_eq_one.mp hdiff_card
  intro y hyI₀
  by_cases hyC : y ∈ C
  · exact Or.inl hyC
  · right
    have hyd : y = d := by
      have hy_diff : y ∈ I₀ \ C := ⟨hyI₀, hyC⟩
      rw [hd_eq] at hy_diff
      exact hy_diff
    have hneg_mem : -y ∈ I₀ := by
      have hnegI₀ : -I₀ = I₀ := neg_iccSet_two_mul_four_mul_sub_one (by omega) hp_eq
      rw [← hnegI₀]
      exact Set.neg_mem_neg.mpr hyI₀
    have hneg_ne_d : -y ≠ d := by
      intro hneg_eq
      have h2y : (2 : ZMod p) * y = 0 := by
        have hny : -y = y := hneg_eq.trans hyd.symm
        have hyy : y + y = 0 := neg_eq_iff_add_eq_zero.mp hny
        rwa [← two_mul] at hyy
      have h2_ne : (2 : ZMod p) ≠ 0 := by
        intro h20
        have h20' : ((2 : ℕ) : ZMod p) = 0 := by simpa using h20
        have hval := congrArg ZMod.val h20'
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
        omega
      have hy0 : y = 0 := (mul_eq_zero.mp h2y).resolve_left h2_ne
      obtain ⟨k, ⟨hk1, hk2⟩, hky⟩ := mem_iccSet_iff.mp hyI₀
      have hval := congrArg ZMod.val (hky.trans hy0)
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
      omega
    have hneg_in_C : -y ∈ C := by
      by_contra hnotC
      have hmem_diff : -y ∈ I₀ \ C := ⟨hneg_mem, hnotC⟩
      rw [hd_eq] at hmem_diff
      exact hneg_ne_d hmem_diff
    simpa using Set.neg_mem_neg.mpr hneg_in_C

private lemma compl_iccSet_subset_add_iccSet {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m)
    (hp_eq : p = 6 * m - 1) {C : Set (ZMod p)}
    (hsub : C ⊆ iccSet p (2 * m) (4 * m - 1)) (hcard : C.ncard = 2 * m - 1)
    (h2m : ((2 * m : ℕ) : ZMod p) ∈ C) :
    (iccSet p (2 * m - 1) (4 * m - 1))ᶜ ⊆ C + iccSet p (2 * m) (4 * m - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let I₀ := iccSet p (2 * m) (4 * m - 1)
  have hI₀_card : I₀.ncard = 2 * m := by
    rw [ncard_iccSet (by omega) (by omega)]
    omega
  have hdiff_card : (I₀ \ C).ncard = 1 := by
    rw [Set.ncard_sdiff hsub, hI₀_card, hcard]
    omega
  obtain ⟨d, hd_eq⟩ := Set.ncard_eq_one.mp hdiff_card
  have hnat_sum : ∀ w : ℕ, 4 * m ≤ w → w ≤ 8 * m - 3 → (w : ZMod p) ∈ C + I₀ := by
    intro w hw1 hw2
    by_cases hw_le : w ≤ 6 * m - 1
    · have hb : ((w - 2 * m : ℕ) : ZMod p) ∈ I₀ :=
        natCast_mem_iccSet (a := 2 * m) (b := 4 * m - 1) (by omega) (by omega)
      refine Set.mem_add.mpr ⟨((2 * m : ℕ) : ZMod p), h2m, ((w - 2 * m : ℕ) : ZMod p), hb, ?_⟩
      rw [← Nat.cast_add, Nat.add_sub_of_le (by omega)]
    · let a₁ : ℕ := w - (4 * m - 1)
      by_cases ha₁_eq : (a₁ : ZMod p) = d
      · let a₂ : ℕ := w - (4 * m - 2)
        have ha₂_I₀ : (a₂ : ZMod p) ∈ I₀ :=
          natCast_mem_iccSet (a := 2 * m) (b := 4 * m - 1) (by omega) (by omega)
        have ha₂_ne_d : (a₂ : ZMod p) ≠ d := by
          intro h2d
          have hstep : (a₂ : ZMod p) = (a₁ : ZMod p) + 1 := by
            have : a₂ = a₁ + 1 := by omega
            rw [this, Nat.cast_add, Nat.cast_one]
          rw [h2d, ha₁_eq] at hstep
          exact one_ne_zero (add_left_cancel ((add_zero d).trans hstep)).symm
        have ha₂_C : (a₂ : ZMod p) ∈ C := by
          by_contra hnotC
          have hmem : (a₂ : ZMod p) ∈ I₀ \ C := ⟨ha₂_I₀, hnotC⟩
          rw [hd_eq] at hmem
          exact ha₂_ne_d hmem
        have hb₂ : ((4 * m - 2 : ℕ) : ZMod p) ∈ I₀ :=
          natCast_mem_iccSet (a := 2 * m) (b := 4 * m - 1) (by omega) (by omega)
        refine Set.mem_add.mpr ⟨(a₂ : ZMod p), ha₂_C, ((4 * m - 2 : ℕ) : ZMod p), hb₂, ?_⟩
        rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
      · have ha₁_I₀ : (a₁ : ZMod p) ∈ I₀ :=
          natCast_mem_iccSet (a := 2 * m) (b := 4 * m - 1) (by omega) (by omega)
        have ha₁_C : (a₁ : ZMod p) ∈ C := by
          by_contra hnotC
          have hmem : (a₁ : ZMod p) ∈ I₀ \ C := ⟨ha₁_I₀, hnotC⟩
          rw [hd_eq] at hmem
          exact ha₁_eq hmem
        have hb₁ : ((4 * m - 1 : ℕ) : ZMod p) ∈ I₀ :=
          natCast_mem_iccSet (a := 2 * m) (b := 4 * m - 1) (by omega) (le_refl _)
        refine Set.mem_add.mpr ⟨(a₁ : ZMod p), ha₁_C, ((4 * m - 1 : ℕ) : ZMod p), hb₁, ?_⟩
        rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
  intro z hz_not
  have hz_lt : z.val < 6 * m - 1 := hp_eq ▸ z.val_lt
  have hz_out : z.val < 2 * m - 1 ∨ 4 * m - 1 < z.val := by
    by_contra h_in
    push Not at h_in
    exact hz_not (ZMod.natCast_zmod_val z ▸ natCast_mem_iccSet h_in.1 h_in.2)
  rcases hz_out with h_lo | h_hi
  · have hmem := hnat_sum (z.val + p) (by omega) (by omega)
    rw [Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val] at hmem
    exact hmem
  · have hmem := hnat_sum z.val (by omega) (by omega)
    rwa [ZMod.natCast_zmod_val] at hmem

end ModularCovers

end ZMod

namespace Set

section SparseSupport

private lemma coordProj_smul_image {p n : ℕ} (hn1 : 1 ≤ n) (u : ZMod p)
    (A : Set (Fin n → ZMod p)) :
    (fun x : Fin n → ZMod p ↦ x ⟨0, hn1⟩) '' ((u • ·) '' A) =
      (u * ·) '' ((fun x : Fin n → ZMod p ↦ x ⟨0, hn1⟩) '' A) := by
  ext z
  simp only [Set.mem_image, Pi.smul_apply, smul_eq_mul, exists_exists_and_eq_and]

private lemma image_mul_add_set {p : ℕ} (u : ZMod p) (X Y : Set (ZMod p)) :
    (u * ·) '' (X + Y) = (u * ·) '' X + (u * ·) '' Y := by
  ext z
  simp only [Set.mem_image, Set.mem_add]
  constructor
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨u * x, ⟨x, hx, rfl⟩, u * y, ⟨y, hy, rfl⟩, (mul_add u x y).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, mul_add u x y⟩

private lemma image_mul_sub_set {p : ℕ} (u : ZMod p) (X Y : Set (ZMod p)) :
    (u * ·) '' (X - Y) = (u * ·) '' X - (u * ·) '' Y := by
  ext z
  simp only [Set.mem_image, Set.mem_sub]
  constructor
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨u * x, ⟨x, hx, rfl⟩, u * y, ⟨y, hy, rfl⟩, (mul_sub u x y).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x - y, ⟨x, hx, y, hy, rfl⟩, mul_sub u x y⟩

private lemma disjoint_image_mul_of_ne_zero {p : ℕ} (hp : p.Prime) {u : ZMod p} (hu : u ≠ 0)
    {X Y : Set (ZMod p)} (hdisj : Disjoint X Y) :
    Disjoint ((u * ·) '' X) ((u * ·) '' Y) := by
  have : Fact p.Prime := ⟨hp⟩
  refine Set.disjoint_left.mpr fun z hzX hzY ↦ ?_
  obtain ⟨x, hx, rfl⟩ := hzX
  obtain ⟨y, hy, hyx⟩ := hzY
  have hxy : x = y := mul_left_cancel₀ hu hyx.symm
  exact Set.disjoint_left.mp hdisj hx (hxy ▸ hy)

/-- **Proposition 4.1 (`\label{prop:22}`, `p = 6 * m - 1`, `2 ≤ m` form)**:
if `p = 6 * m - 1` (`2 ≤ m`) is prime, `2 ≤ n`, `A ∈ sumFreeHierarchy (Fin n → ZMod p) 1` satisfies
`(2 * m - 1) * p ^ (n - 1) ≤ A.ncard`, and all first coordinates of `A` belong to a subset
`I : Set (ZMod p)` of size `I.ncard ≤ p - 3`, then `A` is structured. -/
theorem isStructured_of_mem_sumFreeHierarchy_one_of_support_le_of_eq_six_mul_sub_one
    {p m n : ℕ} (hp : p.Prime) (hm : 2 ≤ m) (hp_eq : p = 6 * m - 1) (hn : 2 ≤ n)
    {A : Set (Fin n → ZMod p)} (hA_sf1 : A ∈ sumFreeHierarchy (Fin n → ZMod p) 1)
    (hA_card : (2 * m - 1) * p ^ (n - 1) ≤ A.ncard)
    {I : Set (ZMod p)} (hIA : ∀ x ∈ A, x ⟨0, Nat.zero_lt_of_lt hn⟩ ∈ I)
    (hI_card : I.ncard ≤ p - 3) :
    IsStructured A := by
  have hn1 : 1 ≤ n := by omega
  have hmod : p % 3 = 2 := by omega
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hA_sf : A.IsSumFree := ((mem_sumFreeHierarchy_one_fin_zmod_iff hp hmod hn1).mp hA_sf1).1
  obtain ⟨C, hCS, hC_card, hC_sf, hdisj_add, hdisj_sub⟩ :=
    ZMod.exists_isSumFree_subset_coord_proj_disjoint_add_sub (hn1 := hn1) hm hp_eq hp hn hA_sf
      hA_card hIA hI_card
  rcases ZMod.exists_mul_image_subset_or_eq_of_isSumFree_of_eq_six_mul_sub_one hp hm hp_eq hC_sf
      hC_card with ⟨u, hu, huC⟩ | ⟨u, hu, huC⟩
  · let e := ZMod.scaleAddEquiv p n hp u hu
    let A₁ : Set (Fin n → ZMod p) := e '' A
    have hAA₁ : IsAddAutIso A A₁ := ⟨e, rfl⟩
    have hA₁_sf1 : A₁ ∈ sumFreeHierarchy (Fin n → ZMod p) 1 :=
      (AddEquiv.mem_sumFreeHierarchy_image_iff (k := 1) e).mpr hA_sf1
    have hA₁_card : (2 * m - 1) * p ^ (n - 1) ≤ A₁.ncard := by
      rwa [Set.ncard_image_of_injective A e.injective]
    let S₁ : Set (ZMod p) := (fun x : Fin n → ZMod p ↦ x ⟨0, hn1⟩) '' A₁
    let C₁ : Set (ZMod p) := (u * ·) '' C
    have hS₁_eq : S₁ = (u * ·) '' ((fun x : Fin n → ZMod p ↦ x ⟨0, hn1⟩) '' A) :=
      coordProj_smul_image hn1 u A
    have hC₁_card : C₁.ncard = 2 * m - 1 := by
      rw [Set.ncard_image_of_injective C (mul_right_injective₀ hu), hC_card]
    have hdisj₁_add : Disjoint (C₁ + C₁) S₁ := by
      rw [← image_mul_add_set, hS₁_eq]
      exact disjoint_image_mul_of_ne_zero hp hu hdisj_add
    have hdisj₁_sub : Disjoint (C₁ - C₁) S₁ := by
      rw [← image_mul_sub_set, hS₁_eq]
      exact disjoint_image_mul_of_ne_zero hp hu hdisj_sub
    have h2m_or_neg :
        ∃ ε : ZMod p, ε ≠ 0 ∧ ((2 * m : ℕ) : ZMod p) ∈ (ε * ·) '' C₁ ∧
          (ε * ·) '' C₁ ⊆ ZMod.iccSet p (2 * m) (4 * m - 1) := by
      let I₀ := ZMod.iccSet p (2 * m) (4 * m - 1)
      have hI₀_card : I₀.ncard = 2 * m := by
        rw [ZMod.ncard_iccSet (by omega) (by omega)]; omega
      have hdiff_card : (I₀ \ C₁).ncard = 1 := by
        rw [Set.ncard_sdiff huC, hI₀_card, hC₁_card]; omega
      obtain ⟨d, hd_eq⟩ := Set.ncard_eq_one.mp hdiff_card
      by_cases h2m_in : ((2 * m : ℕ) : ZMod p) ∈ C₁
      · refine ⟨1, one_ne_zero, ?_, ?_⟩
        · simpa using h2m_in
        · intro x hx
          rcases hx with ⟨y, hy, rfl⟩
          dsimp only
          rw [one_mul]
          exact huC hy
      · refine ⟨-1, neg_ne_zero.mpr one_ne_zero, ?_, ?_⟩
        · have h2m_I₀ : ((2 * m : ℕ) : ZMod p) ∈ I₀ :=
            ZMod.natCast_mem_iccSet (a := 2 * m) (b := 4 * m - 1) (le_refl _) (by omega)
          have h2m_d : ((2 * m : ℕ) : ZMod p) = d := by
            have hmem : ((2 * m : ℕ) : ZMod p) ∈ I₀ \ C₁ := ⟨h2m_I₀, h2m_in⟩
            rw [hd_eq] at hmem; exact hmem
          have h4m1_I₀ : ((4 * m - 1 : ℕ) : ZMod p) ∈ I₀ :=
            ZMod.natCast_mem_iccSet (a := 2 * m) (b := 4 * m - 1) (by omega) (le_refl _)
          have hneg_4m1 : -((4 * m - 1 : ℕ) : ZMod p) = ((2 * m : ℕ) : ZMod p) := by
            rw [neg_eq_iff_add_eq_zero, ← Nat.cast_add,
              show 4 * m - 1 + 2 * m = p by omega, ZMod.natCast_self]
          have h4m1_ne_d : ((4 * m - 1 : ℕ) : ZMod p) ≠ d := by
            intro h4d
            have hsum0 : ((2 * m : ℕ) : ZMod p) + ((2 * m : ℕ) : ZMod p) = 0 := by
              have h1 := h4d.trans h2m_d.symm
              calc ((2 * m : ℕ) : ZMod p) + ((2 * m : ℕ) : ZMod p)
                _ = -((4 * m - 1 : ℕ) : ZMod p) + ((4 * m - 1 : ℕ) : ZMod p) := by
                  rw [hneg_4m1, h1]
                _ = 0 := neg_add_cancel _
            have hval := congrArg ZMod.val hsum0
            rw [← Nat.cast_add, ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
            omega
          have h4m1_in : ((4 * m - 1 : ℕ) : ZMod p) ∈ C₁ := by
            by_contra hnotC
            have hmem : ((4 * m - 1 : ℕ) : ZMod p) ∈ I₀ \ C₁ := ⟨h4m1_I₀, hnotC⟩
            rw [hd_eq] at hmem; exact h4m1_ne_d hmem
          refine ⟨((4 * m - 1 : ℕ) : ZMod p), h4m1_in, ?_⟩
          simpa [neg_one_mul] using hneg_4m1
        · have hnegI₀ : -I₀ = I₀ := ZMod.neg_iccSet_two_mul_four_mul_sub_one (by omega) hp_eq
          rintro _ ⟨x, hx, rfl⟩
          dsimp only
          rw [neg_one_mul]
          change -x ∈ I₀
          rw [← hnegI₀]
          exact Set.neg_mem_neg.mpr (huC hx)
    obtain ⟨ε, hε, h2m_C₂, hC₂_I₀⟩ := h2m_or_neg
    let e₂ := ZMod.scaleAddEquiv p n hp ε hε
    let A₂ : Set (Fin n → ZMod p) := e₂ '' A₁
    have hA₁A₂ : IsAddAutIso A₁ A₂ := ⟨e₂, rfl⟩
    have hA₂_sf1 : A₂ ∈ sumFreeHierarchy (Fin n → ZMod p) 1 :=
      (AddEquiv.mem_sumFreeHierarchy_image_iff (k := 1) e₂).mpr hA₁_sf1
    have hA₂_card : (2 * m - 1) * p ^ (n - 1) ≤ A₂.ncard := by
      rwa [Set.ncard_image_of_injective A₁ e₂.injective]
    let S₂ : Set (ZMod p) := (fun x : Fin n → ZMod p ↦ x ⟨0, hn1⟩) '' A₂
    let C₂ : Set (ZMod p) := (ε * ·) '' C₁
    have hS₂_eq : S₂ = (ε * ·) '' S₁ := coordProj_smul_image hn1 ε A₁
    have hC₂_card : C₂.ncard = 2 * m - 1 := by
      rw [Set.ncard_image_of_injective C₁ (mul_right_injective₀ hε), hC₁_card]
    have hdisj₂_add : Disjoint (C₂ + C₂) S₂ := by
      rw [← image_mul_add_set, hS₂_eq]
      exact disjoint_image_mul_of_ne_zero hp hε hdisj₁_add
    have hdisj₂_sub : Disjoint (C₂ - C₂) S₂ := by
      rw [← image_mul_sub_set, hS₂_eq]
      exact disjoint_image_mul_of_ne_zero hp hε hdisj₁_sub
    have hI₀_union : ZMod.iccSet p (2 * m) (4 * m - 1) ⊆ C₂ ∪ -C₂ :=
      ZMod.iccSet_two_mul_subset_union_neg hp hm hp_eq hC₂_I₀ hC₂_card
    have hcompl_cov :
        (ZMod.iccSet p (2 * m - 1) (4 * m - 1))ᶜ ⊆ (C₂ + C₂) ∪ (C₂ - C₂) := by
      intro z hz
      have hmem1 := ZMod.compl_iccSet_subset_add_iccSet hp hm hp_eq hC₂_I₀ hC₂_card h2m_C₂ hz
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hmem1
      rcases hI₀_union hb with hbC₂ | hbNeg
      · exact Or.inl (Set.mem_add.mpr ⟨a, ha, b, hbC₂, rfl⟩)
      · rw [Set.mem_neg] at hbNeg
        exact Or.inr (Set.mem_sub.mpr ⟨a, ha, -b, hbNeg, by ring⟩)
    have hA₂_supp : ∀ x ∈ A₂, x ⟨0, hn1⟩ ∈ ZMod.iccSet p (2 * m - 1) (4 * m - 1) := by
      intro x hx
      by_contra hnot
      have hxS₂ : x ⟨0, hn1⟩ ∈ S₂ := ⟨x, hx, rfl⟩
      rcases hcompl_cov hnot with hadd | hsub
      · exact Set.disjoint_left.mp hdisj₂_add hadd hxS₂
      · exact Set.disjoint_left.mp hdisj₂_sub hsub hxS₂
    have hA₂_struct : IsStructured A₂ :=
      isStructured_of_mem_sumFreeHierarchy_one_of_forall_mem_iccSet_of_eq_six_mul_sub_one
        hp hm hp_eq hn1 hA₂_sf1 hA₂_supp hA₂_card
    exact (IsAddAutIso.isStructured_iff (IsAddAutIso.trans hAA₁ hA₁A₂)).mpr hA₂_struct
  · let e := ZMod.scaleAddEquiv p n hp u hu
    let A₁ : Set (Fin n → ZMod p) := e '' A
    have hAA₁ : IsAddAutIso A A₁ := ⟨e, rfl⟩
    have hA₁_sf1 : A₁ ∈ sumFreeHierarchy (Fin n → ZMod p) 1 :=
      (AddEquiv.mem_sumFreeHierarchy_image_iff (k := 1) e).mpr hA_sf1
    have hA₁_card : (2 * m - 1) * p ^ (n - 1) ≤ A₁.ncard := by
      rwa [Set.ncard_image_of_injective A e.injective]
    let S₁ : Set (ZMod p) := (fun x : Fin n → ZMod p ↦ x ⟨0, hn1⟩) '' A₁
    let C₁ : Set (ZMod p) := ZMod.iccSet p (2 * m - 1) (4 * m - 3)
    have hS₁_eq : S₁ = (u * ·) '' ((fun x : Fin n → ZMod p ↦ x ⟨0, hn1⟩) '' A) :=
      coordProj_smul_image hn1 u A
    have hdisj₁_add : Disjoint (C₁ + C₁) S₁ := by
      dsimp only [C₁]
      rw [← huC, ← image_mul_add_set, hS₁_eq]
      exact disjoint_image_mul_of_ne_zero hp hu hdisj_add
    have hdisj₁_sub : Disjoint (C₁ - C₁) S₁ := by
      dsimp only [C₁]
      rw [← huC, ← image_mul_sub_set, hS₁_eq]
      exact disjoint_image_mul_of_ne_zero hp hu hdisj_sub
    have hA₁_supp : ∀ x ∈ A₁, x ⟨0, hn1⟩ ∈ ZMod.iccSet p (2 * m - 1) (4 * m - 1) := by
      intro x hx
      have hxS₁ : x ⟨0, hn1⟩ ∈ S₁ := ⟨x, hx, rfl⟩
      rcases ZMod.univ_eq_iccSet_union_add_sub hm hp_eq (Set.mem_univ (x ⟨0, hn1⟩)) with
        (hc | hadd) | hsub
      · exact ZMod.iccSet_mono (le_refl _) (by omega) hc
      · exact False.elim (Set.disjoint_left.mp hdisj₁_add hadd hxS₁)
      · exact False.elim (Set.disjoint_left.mp hdisj₁_sub hsub hxS₁)
    have hA₁_struct : IsStructured A₁ :=
      isStructured_of_mem_sumFreeHierarchy_one_of_forall_mem_iccSet_of_eq_six_mul_sub_one
        hp hm hp_eq hn1 hA₁_sf1 hA₁_supp hA₁_card
    exact (IsAddAutIso.isStructured_iff hAA₁).mpr hA₁_struct

/-- **Proposition 4.1 (`\label{prop:22}`, parameter-free `p ≥ 11`, `p % 3 = 2` form)**:
for a prime `p ≥ 11` with `p % 3 = 2` and `2 ≤ n`, every `A ∈ sumFreeHierarchy (Fin n → ZMod p) 1`
of size `(p - 2) / 3 * p ^ (n - 1) ≤ A.ncard` whose first coordinates lie in a subset
`I : Set (ZMod p)` with `I.ncard ≤ p - 3` is structured. -/
theorem isStructured_of_mem_sumFreeHierarchy_one_of_support_le {p n : ℕ} (hp : p.Prime)
    (hp11 : 11 ≤ p) (hmod : p % 3 = 2) (hn : 2 ≤ n) {A : Set (Fin n → ZMod p)}
    (hA_sf1 : A ∈ sumFreeHierarchy (Fin n → ZMod p) 1)
    (hA_card : (p - 2) / 3 * p ^ (n - 1) ≤ A.ncard)
    {I : Set (ZMod p)} (hIA : ∀ x ∈ A, x ⟨0, Nat.zero_lt_of_lt hn⟩ ∈ I)
    (hI_card : I.ncard ≤ p - 3) :
    IsStructured A := by
  obtain ⟨m, hm, hp_eq⟩ := Nat.exists_eq_six_mul_sub_one hp hp11 hmod
  have hlo : (p - 2) / 3 = 2 * m - 1 := by omega
  rw [hlo] at hA_card
  exact isStructured_of_mem_sumFreeHierarchy_one_of_support_le_of_eq_six_mul_sub_one hp hm hp_eq hn
    hA_sf1 hA_card hIA hI_card

/-- **Proposition 4.1 (`\label{prop:22}`, fiber-union product form)**:
if `A ⊆ ZMod.fiberUnion hn1 (fun k ↦ if k ∈ I then Set.univ else ∅)` with `I.ncard ≤ p - 3`
belongs to `sumFreeHierarchy (Fin n → ZMod p) 1` and has cardinality
`(p - 2) / 3 * p ^ (n - 1) ≤ A.ncard` (`p ≥ 11` prime, `p % 3 = 2`, `2 ≤ n`), then `A` is
structured. -/
theorem isStructured_of_mem_sumFreeHierarchy_one_of_subset_fiberUnion_support_le {p n : ℕ}
    (hp : p.Prime) (hp11 : 11 ≤ p) (hmod : p % 3 = 2) (hn : 2 ≤ n)
    {A : Set (Fin n → ZMod p)} (hA_sf1 : A ∈ sumFreeHierarchy (Fin n → ZMod p) 1)
    (hA_card : (p - 2) / 3 * p ^ (n - 1) ≤ A.ncard)
    {I : Set (ZMod p)}
    (hsub : A ⊆ ZMod.fiberUnion (by omega : 1 ≤ n)
      (fun k ↦ by classical exact if k ∈ I then Set.univ else ∅))
    (hI_card : I.ncard ≤ p - 3) :
    IsStructured A := by
  classical
  refine isStructured_of_mem_sumFreeHierarchy_one_of_support_le hp hp11 hmod hn hA_sf1 hA_card
    (fun x hx ↦ ?_) hI_card
  have hx' := ZMod.mem_fiberUnion_iff.mp (hsub hx)
  rw [ZMod.headTailLinearEquiv_apply] at hx'
  by_cases hk : x ⟨0, Nat.zero_lt_of_lt hn⟩ ∈ I
  · exact hk
  · exfalso
    simp [hk] at hx'

end SparseSupport

end Set

namespace ZMod

/-- Concrete intended-domain witness in `Fin 2 → ZMod 11` (`p = 11`, `n = 2`) confirming joint
non-vacuity of the hypotheses and conclusion of Proposition 4.1:
`A = canonicalVeryStructured 11 2 ∅` belongs to `sumFreeHierarchy (Fin 2 → ZMod 11) 1`, has
cardinality `33 = 3 * 11 ^ 1`, has first coordinates contained in `I = iccSet 11 3 7` of size
`5 ≤ 11 - 3`, and is structured. -/
theorem exists_sparse_support_structured_fin_two_zmod_eleven :
    ∃ (A : Set (Fin 2 → ZMod 11)) (I : Set (ZMod 11)),
      A ∈ sumFreeHierarchy (Fin 2 → ZMod 11) 1 ∧
        (11 - 2) / 3 * 11 ^ (2 - 1) ≤ A.ncard ∧
        (∀ x ∈ A, x ⟨0, by decide⟩ ∈ I) ∧
        I.ncard ≤ 11 - 3 ∧
        Set.IsStructured A := by
  let A := canonicalVeryStructured 11 2 ∅
  let I := iccSet 11 3 7
  have hp11 : Nat.Prime 11 := by decide
  have hA_vstruct : Set.IsVeryStructured A :=
    Set.isVeryStructured_canonicalVeryStructured (by decide) (by simp)
  have hA_struct : Set.IsStructured A := Set.IsVeryStructured.isStructured hA_vstruct
  have hA_sf1 : A ∈ sumFreeHierarchy (Fin 2 → ZMod 11) 1 :=
    Set.IsStructured.mem_sumFreeHierarchy_one hp11 (by decide) (by decide) hA_struct
  have hA_card : (11 - 2) / 3 * 11 ^ (2 - 1) ≤ A.ncard := by
    rw [Set.IsStructured.ncard_eq hp11 (by decide) (by decide) hA_struct]
  have hIA : ∀ x ∈ A, x ⟨0, by decide⟩ ∈ I := by
    intro x hx
    rw [mem_canonicalVeryStructured_iff_of_one_le (by decide)] at hx
    dsimp only at hx
    rw [headTailLinearEquiv_apply] at hx
    dsimp only at hx
    rcases hx with ⟨h0, _⟩ | ⟨h0, _⟩ | hmid | ⟨h0, _⟩ | ⟨_, hP⟩
    · rw [h0]; exact natCast_mem_iccSet (a := 3) (b := 7) (by decide) (by decide)
    · rw [h0]; exact natCast_mem_iccSet (a := 3) (b := 7) (by decide) (by decide)
    · exact iccSet_mono (by decide) (by decide) hmid
    · rw [h0]; exact natCast_mem_iccSet (a := 3) (b := 7) (by decide) (by decide)
    · exact False.elim hP
  have hI_card : I.ncard ≤ 11 - 3 := by
    rw [ncard_iccSet (by decide) (by decide)]
    decide
  exact ⟨A, I, hA_sf1, hA_card, hIA, hI_card, hA_struct⟩

end ZMod

end Papers.arxiv_2408_11232

end
