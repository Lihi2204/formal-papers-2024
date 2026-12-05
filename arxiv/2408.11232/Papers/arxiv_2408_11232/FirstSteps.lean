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
public import Papers.arxiv_2408_11232.HierarchyDefs

import PaperLib.Combinatorics.Additive.Vosper
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Papers.arxiv_2408_11232.KneserConsequences

/-!
# First Steps: Extremal Sum-Free Cuboids, One-Dimensional Classification, and Middle-Third Structure

This module formalizes Section 3 (`First steps`) of Christian Reiher and Sofia
Zotova, *Large sum-free sets in finite vector spaces I* (`arXiv:2408.11232v1`):

1. **Classification of $\widetilde{\mathrm{SF}}_0(\mathbb{F}_p^n)$ when $p \equiv 2 \pmod{3}$**:
   Using Vosper's theorem in dimension $1$ and the codimension-one Kneser stability theorem in
   dimension $n \ge 1$, we prove that every sum-free subset $A \subseteq \mathbb{F}_p^n$ of size at
   least $\frac{1}{3}(p + 1)p^{n - 1}$ is isomorphic up to automorphisms to the middle-third cuboid
   $Q = \bigl[\frac{p + 1}{3}, \frac{2p - 1}{3}\bigr] \times \mathbb{F}_p^{n - 1}$. Consequently,
   $\mathrm{sf}_0(\mathbb{F}_p^n) = \frac{1}{3}(p + 1)p^{n - 1}$,
   $\widetilde{\mathrm{SF}}_0(\mathbb{F}_p^n)$ consists precisely of all subsets isomorphic to $Q$,
   and $\mathrm{SF}_1(\mathbb{F}_p^n)$ consists of all sum-free subsets not isomorphic to a subset
   of $Q$.
2. **Non-covering of structured sets by $\widetilde{\mathrm{SF}}_0(\mathbb{F}_p^n)$ (Section 3
   unlabelled lemma)**:
   For primes $p = 6m - 1 \ge 11$ and $n \ge 1$, no structured subset $A \subseteq \mathbb{F}_p^n$
   is covered by a member of $\widetilde{\mathrm{SF}}_0(\mathbb{F}_p^n)$, hence every structured
   subset belongs to $\mathrm{SF}_1(\mathbb{F}_p^n)$.
3. **One-dimensional classification at size $2m - 1$**:
   For a prime $p = 6m - 1$ with $m \ge 2$, every sum-free subset $A \subseteq \mathbb{F}_p$ of
   cardinality $2m - 1$ is isomorphic either to a subset of $[2m, 4m - 1]$ or to $[2m - 1, 4m - 3]$
   (equivalently, in $\mathbb{F}_p^1$, either isomorphic to a subset of the middle cuboid or
   structured).
4. **Rigidity of large $\mathrm{SF}_1(\mathbb{F}_p^n)$ subsets in the middle third**:
   For a prime $p = 6m - 1 \ge 11$ and $n \ge 1$, every subset
   $A \subseteq [2m - 1, 4m - 1] \times \mathbb{F}_p^{n - 1}$ belonging to
   $\mathrm{SF}_1(\mathbb{F}_p^n)$ of cardinality at least $(2m - 1)p^{n - 1}$ is structured.

## Main declarations

- `ZMod.isAddAutIso_iff_exists_mul_image`, `ZMod.isAddAutSubiso_iff_exists_mul_image`:
  characterizations of `Set.IsAddAutIso` and `Set.IsAddAutSubiso` in `ZMod p` (`p` prime) via
  nonzero scalar dilations.
- `ZMod.isAddAutIso_iccSet_middle_of_isSumFree`,
  `ZMod.exists_mul_image_eq_iccSet_middle_of_isSumFree`, `ZMod.sumFreeHierarchyCard_zero`,
  `ZMod.mem_extremalSumFreeHierarchy_zero_iff`:
  one-dimensional extremal sum-free classification in `ZMod p` for `p % 3 = 2`.
- `Set.isAddAutIso_middleCuboid_of_isSumFree`, `sumFreeHierarchyCard_zero_fin_zmod`,
  `mem_extremalSumFreeHierarchy_zero_fin_zmod_iff`, `mem_sumFreeHierarchy_one_fin_zmod_iff`:
  `n`-dimensional extremal classification and characterization of
  `sumFreeHierarchy (Fin n → ZMod p) 1`.
- `Set.IsStructured.not_exists_mem_extremalSumFreeHierarchy_zero_superset`,
  `Set.IsStructured.not_exists_mem_extremalSumFreeHierarchy_zero_superset_of_eq_six_mul_sub_one`,
  `Set.IsStructured.mem_sumFreeHierarchy_one`,
  `Set.IsStructured.mem_sumFreeHierarchy_one_of_eq_six_mul_sub_one`:
  non-covering of structured sets by $\widetilde{\mathrm{SF}}_0(\mathbb{F}_p^n)$ and membership in
  $\mathrm{SF}_1(\mathbb{F}_p^n)$.
- `ZMod.isAddAutSubiso_or_isAddAutIso_of_isSumFree_of_eq_six_mul_sub_one`,
  `ZMod.exists_mul_image_subset_or_eq_of_isSumFree_of_eq_six_mul_sub_one`,
  `ZMod.isAddAutSubiso_or_isAddAutIso_of_isSumFree`,
  `Set.isAddAutSubiso_middleCuboid_or_isStructured_fin_one_of_eq_six_mul_sub_one`,
  `Set.isAddAutSubiso_middleCuboid_or_isStructured_fin_one`:
  one-dimensional classification at cardinality $2m - 1 = (p - 2) / 3$.
- `Set.isStructured_of_mem_sumFreeHierarchy_one_of_forall_mem_iccSet`,
  `Set.isStructured_of_mem_sumFreeHierarchy_one_of_forall_mem_iccSet_of_eq_six_mul_sub_one`:
  structure theorem for subsets in $\mathrm{SF}_1(\mathbb{F}_p^n)$ supported on
  $[2m - 1, 4m - 1] \times \mathbb{F}_p^{n - 1}$.

## Source correspondence

Formalizes Section 3 (`\label{sec:3}`, lines 670--896) of `main.tex`
(`arXiv:2408.11232v1`):
- `\label{lem:5}`: `ZMod.isAddAutIso_iff_exists_mul_image`,
  `ZMod.isAddAutSubiso_iff_exists_mul_image`, `ZMod.isAddAutIso_iccSet_middle_of_isSumFree`,
  `ZMod.exists_mul_image_eq_iccSet_middle_of_isSumFree`, `ZMod.sumFreeHierarchyCard_zero`,
  `ZMod.mem_extremalSumFreeHierarchy_zero_iff`, `Set.isAddAutIso_middleCuboid_of_isSumFree`,
  `sumFreeHierarchyCard_zero_fin_zmod`, `mem_extremalSumFreeHierarchy_zero_fin_zmod_iff`,
  `mem_sumFreeHierarchy_one_fin_zmod_iff`.
- Unlabelled non-covering lemma (Section 3, lines 720--762):
  `Set.IsStructured.not_exists_mem_extremalSumFreeHierarchy_zero_superset`,
  `Set.IsStructured.not_exists_mem_extremalSumFreeHierarchy_zero_superset_of_eq_six_mul_sub_one`,
  `Set.IsStructured.mem_sumFreeHierarchy_one`,
  `Set.IsStructured.mem_sumFreeHierarchy_one_of_eq_six_mul_sub_one`.
- `\label{lem:6}`:
  `ZMod.isAddAutSubiso_or_isAddAutIso_of_isSumFree_of_eq_six_mul_sub_one`,
  `ZMod.exists_mul_image_subset_or_eq_of_isSumFree_of_eq_six_mul_sub_one`,
  `ZMod.isAddAutSubiso_or_isAddAutIso_of_isSumFree`,
  `Set.isAddAutSubiso_middleCuboid_or_isStructured_fin_one_of_eq_six_mul_sub_one`,
  `Set.isAddAutSubiso_middleCuboid_or_isStructured_fin_one`.
- `\label{prop:21}`:
  `Set.isStructured_of_mem_sumFreeHierarchy_one_of_forall_mem_iccSet`,
  `Set.isStructured_of_mem_sumFreeHierarchy_one_of_forall_mem_iccSet_of_eq_six_mul_sub_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_11232

open _root_.Set
open scoped Finset Pointwise

/-! ### 1. Automorphisms of `ZMod p` and interval arithmetic helpers -/

namespace ZMod

/-- Every additive automorphism of `ZMod p` (`p` prime) is left multiplication by a nonzero element
`u = e 1 ≠ 0`. -/
private lemma exists_ne_zero_mul_eq_of_addEquiv {p : ℕ} (hp : p.Prime) (e : ZMod p ≃+ ZMod p) :
    ∃ u : ZMod p, u ≠ 0 ∧ ∀ x : ZMod p, e x = u * x := by
  have : Fact p.Prime := ⟨hp⟩
  let φ := AddEquiv.toZModLinearEquiv p e
  refine ⟨e 1, fun h0 ↦ one_ne_zero (e.injective (h0.trans (map_zero e).symm)), fun x ↦ ?_⟩
  calc e x = φ (x • (1 : ZMod p)) := by rw [smul_eq_mul, mul_one]; rfl
    _ = x • φ 1 := φ.map_smul x 1
    _ = e 1 * x := by change x * e 1 = e 1 * x; exact mul_comm x (e 1)

/-- In `ZMod p` (`p` prime), two subsets are isomorphic up to additive automorphisms if and only if
one is the image of the other under left multiplication by a nonzero residue `u ≠ 0`. -/
theorem isAddAutIso_iff_exists_mul_image {p : ℕ} (hp : p.Prime) {A B : Set (ZMod p)} :
    Set.IsAddAutIso A B ↔ ∃ u : ZMod p, u ≠ 0 ∧ (fun x ↦ u * x) '' A = B := by
  rw [Set.isAddAutIso_iff]
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun ⟨u, hu, huB⟩ ↦ ⟨_root_.ZMod.mulLeftAddEquiv hp hu, huB⟩⟩
  obtain ⟨u, hu, hux⟩ := exists_ne_zero_mul_eq_of_addEquiv hp e
  refine ⟨u, hu, ?_⟩
  rw [← he]
  exact Set.image_congr fun x _ ↦ (hux x).symm

/-- In `ZMod p` (`p` prime), `A` is isomorphic up to additive automorphisms to a subset of `B` if
and only if some nonzero dilation `(u * ·) '' A` (`u ≠ 0`) is contained in `B`. -/
theorem isAddAutSubiso_iff_exists_mul_image {p : ℕ} (hp : p.Prime) {A B : Set (ZMod p)} :
    Set.IsAddAutSubiso A B ↔ ∃ u : ZMod p, u ≠ 0 ∧ (fun x ↦ u * x) '' A ⊆ B := by
  rw [Set.isAddAutSubiso_iff]
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun ⟨u, hu, huB⟩ ↦ ⟨_root_.ZMod.mulLeftAddEquiv hp hu, huB⟩⟩
  obtain ⟨u, hu, hux⟩ := exists_ne_zero_mul_eq_of_addEquiv hp e
  refine ⟨u, hu, ?_⟩
  rwa [show (fun x ↦ u * x) '' A = e '' A from Set.image_congr fun x _ ↦ (hux x).symm]

/-- Converting a consecutive modular interval `{a₀ + i | i < k}` (`1 ≤ k`) avoiding `0` into
`ZMod.iccSet p a₀.val (a₀.val + k - 1)`. -/
private lemma image_add_natCast_Iio_eq_iccSet {p k : ℕ} [NeZero p] (hk1 : 1 ≤ k)
    {a₀ : ZMod p} (h0 : (0 : ZMod p) ∉ (fun i : ℕ ↦ a₀ + (i : ZMod p)) '' Set.Iio k) :
    1 ≤ a₀.val ∧ a₀.val + k - 1 ≤ p - 1 ∧
      (fun i : ℕ ↦ a₀ + (i : ZMod p)) '' Set.Iio k =
        iccSet p a₀.val (a₀.val + k - 1) := by
  have ha_lt : a₀.val < p := ZMod.val_lt a₀
  have ha_pos : 1 ≤ a₀.val := by
    by_contra hle
    have ha0 : a₀ = 0 := (ZMod.val_eq_zero a₀).mp (by omega)
    exact h0 ⟨0, hk1, by simp [ha0]⟩
  have hbound : a₀.val + k - 1 ≤ p - 1 := by
    by_contra hgt
    have hi_lt : p - a₀.val < k := by omega
    apply h0 ⟨p - a₀.val, hi_lt, ?_⟩
    calc a₀ + ((p - a₀.val : ℕ) : ZMod p)
        = ((a₀.val + (p - a₀.val) : ℕ) : ZMod p) := by
            rw [Nat.cast_add, ZMod.natCast_zmod_val]
      _ = (p : ZMod p) := by congr 1; omega
      _ = 0 := ZMod.natCast_self p
  refine ⟨ha_pos, hbound, ?_⟩
  ext x
  simp only [Set.mem_image, Set.mem_Iio, mem_iccSet_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨a₀.val + i, ⟨by omega, by omega⟩, ?_⟩
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
  · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
    refine ⟨m - a₀.val, by omega, ?_⟩
    calc a₀ + ((m - a₀.val : ℕ) : ZMod p)
        = ((a₀.val + (m - a₀.val) : ℕ) : ZMod p) := by
            rw [Nat.cast_add, ZMod.natCast_zmod_val]
      _ = (m : ZMod p) := by congr 1; omega

/-- If `1 ≤ a` and `2 * a ≤ b`, then `ZMod.iccSet p a b` is not sum-free because
`a + a = 2 * a ∈ [a, b]`. -/
private lemma not_isSumFree_iccSet_of_two_mul_le {p a b : ℕ} (ha : 1 ≤ a) (hab : 2 * a ≤ b) :
    ¬ (iccSet p a b).IsSumFree := by
  intro hsf
  have ha_mem : (a : ZMod p) ∈ iccSet p a b := natCast_mem_iccSet le_rfl (by omega)
  have h2a_mem : (((2 * a : ℕ) : ZMod p)) ∈ iccSet p a b := natCast_mem_iccSet (by omega) hab
  have hsum : (a : ZMod p) + (a : ZMod p) = ((2 * a : ℕ) : ZMod p) := by
    rw [← Nat.cast_add, two_mul]
  exact hsf ha_mem ha_mem (hsum ▸ h2a_mem)

/-- One-dimensional classification of extremal sum-free sets: for a prime `p` with `p % 3 = 2`,
every sum-free subset `A ⊆ ZMod p` of cardinality `(p + 1) / 3 ≤ A.ncard` is isomorphic up to
automorphisms to `ZMod.iccSet p ((p + 1) / 3) ((2 * p - 1) / 3)`. -/
theorem isAddAutIso_iccSet_middle_of_isSumFree {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 2)
    {A : Set (ZMod p)} (hA : A.IsSumFree) (hcard : (p + 1) / 3 ≤ A.ncard) :
    Set.IsAddAutIso A (iccSet p ((p + 1) / 3) ((2 * p - 1) / 3)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp2 := hp.two_le
  have hA_ne : A.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have h0_notMem : (0 : ZMod p) ∉ A := hA.zero_notMem hA_ne
  by_cases hp_eq2 : p = 2
  · subst hp_eq2
    have hsub : A ⊆ {(1 : ZMod 2)} := fun x hx ↦ by
      fin_cases x
      · exact (h0_notMem hx).elim
      · rfl
    have hA_eq : A = {(1 : ZMod 2)} :=
      Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_singleton]; omega)
    have hicc_eq : iccSet 2 ((2 + 1) / 3) ((2 * 2 - 1) / 3) = {(1 : ZMod 2)} := by
      change iccSet 2 1 1 = {(1 : ZMod 2)}
      ext x
      rw [mem_iccSet_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨k, ⟨h1, h2⟩, hk⟩
        have hk1 : k = 1 := by omega
        rw [← hk, hk1, Nat.cast_one]
      · rintro rfl
        exact ⟨1, ⟨le_rfl, le_rfl⟩, Nat.cast_one⟩
    rw [hA_eq, hicc_eq]
    exact Set.IsAddAutIso.refl _
  · have hp5 : 5 ≤ p := by
      have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp_eq2
      omega
    have hdisj : Disjoint (A + A) A := Set.isSumFree_iff_disjoint_add.mp hA
    have hunion_le : ((A + A) ∪ A).ncard ≤ p :=
      (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq (by rw [Set.ncard_univ, Nat.card_zmod])
    rw [Set.ncard_union_eq hdisj] at hunion_le
    have hA_two : 2 ≤ A.ncard := by omega
    have hAA_top : (A + A).ncard ≤ p - 2 := by omega
    have hAA_vosper : (A + A).ncard ≤ A.ncard + A.ncard - 1 := by omega
    obtain ⟨d, hd, hA_ap, -⟩ := _root_.ZMod.vosper_set hp hA_two hA_two hAA_top hAA_vosper
    obtain ⟨a₀, ha₀_img⟩ :=
      _root_.ZMod.exists_mulLeftAddEquiv_symm_image_eq_Iio_ncard hp hd hA_ap
    let e := (_root_.ZMod.mulLeftAddEquiv hp hd).symm
    have hA'_sf : (e '' A).IsSumFree := e.isSumFree_image_iff.mpr hA
    have hA'_ne : (e '' A).Nonempty := hA_ne.image e
    have h0_notMem' : (0 : ZMod p) ∉ e '' A := hA'_sf.zero_notMem hA'_ne
    have hA_le : A.ncard ≤ (p + 1) / 3 := by
      classical
      have hAf_ne : A.toFinset.Nonempty := Set.toFinset_nonempty.mpr hA_ne
      have hcd := ZMod.cauchy_davenport hp hAf_ne hAf_ne
      have hAf_card : #A.toFinset = A.ncard := (Set.ncard_eq_toFinset_card' A).symm
      have hAAf_card : #(A.toFinset + A.toFinset) = (A + A).ncard := by
        rw [← Set.toFinset_add, Set.ncard_eq_toFinset_card']
      omega
    have hA_card_eq : A.ncard = (p + 1) / 3 := le_antisymm hA_le hcard
    rw [hA_card_eq] at ha₀_img
    obtain ⟨ha_lo, ha_hi, hicc⟩ :=
      image_add_natCast_Iio_eq_iccSet (by omega) (ha₀_img ▸ h0_notMem')
    rw [hicc] at ha₀_img
    have hicc_sf : (iccSet p a₀.val (a₀.val + (p + 1) / 3 - 1)).IsSumFree :=
      ha₀_img ▸ hA'_sf
    have ha_ge : (p + 1) / 3 ≤ a₀.val := by
      by_contra hlt
      exact not_isSumFree_iccSet_of_two_mul_le ha_lo (by omega) hicc_sf
    have ha_le : a₀.val ≤ (p + 1) / 3 := by
      by_contra hgt
      have hneg_sf : (-(iccSet p a₀.val (a₀.val + (p + 1) / 3 - 1))).IsSumFree := by
        have hneg_eq : -(iccSet p a₀.val (a₀.val + (p + 1) / 3 - 1)) =
            (AddEquiv.neg (ZMod p)) '' iccSet p a₀.val (a₀.val + (p + 1) / 3 - 1) := by
          ext x; simp
        rw [hneg_eq]
        exact (AddEquiv.neg (ZMod p)).isSumFree_image_iff.mpr hicc_sf
      rw [neg_iccSet ha_lo (by omega) (by omega)] at hneg_sf
      exact not_isSumFree_iccSet_of_two_mul_le (by omega) (by omega) hneg_sf
    have ha_eq : a₀.val = (p + 1) / 3 := le_antisymm ha_le ha_ge
    have hhi_eq : (p + 1) / 3 + (p + 1) / 3 - 1 = (2 * p - 1) / 3 := by omega
    rw [ha_eq, hhi_eq] at ha₀_img
    exact ⟨e, ha₀_img⟩

/-- Explicit unit-dilation form of the 1D extremal sum-free classification in `ZMod p` for
`p.Prime` and `p % 3 = 2`. -/
theorem exists_mul_image_eq_iccSet_middle_of_isSumFree {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 2)
    {A : Set (ZMod p)} (hA : A.IsSumFree) (hcard : (p + 1) / 3 ≤ A.ncard) :
    ∃ u : ZMod p, u ≠ 0 ∧
      (fun x ↦ u * x) '' A = iccSet p ((p + 1) / 3) ((2 * p - 1) / 3) :=
  (isAddAutIso_iff_exists_mul_image hp).mp
    (isAddAutIso_iccSet_middle_of_isSumFree hp hmod hA hcard)

/-- For a prime `p` with `p % 3 = 2`, the maximum sum-free size in `ZMod p` is `(p + 1) / 3`. -/
theorem sumFreeHierarchyCard_zero {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 2) :
    sumFreeHierarchyCard (ZMod p) 0 = (p + 1) / 3 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  apply le_antisymm
  · refine sumFreeHierarchyCard_le_of_forall fun A hA ↦ ?_
    by_contra hgt
    have hiso := isAddAutIso_iccSet_middle_of_isSumFree hp hmod hA (by omega)
    have hcard := hiso.ncard_eq.trans (ncard_iccSet_middle hmod)
    omega
  · have hmem : iccSet p ((p + 1) / 3) ((2 * p - 1) / 3) ∈ sumFreeHierarchy (ZMod p) 0 :=
      isSumFree_iccSet_middle hmod
    exact (ncard_iccSet_middle hmod).symm.trans_le (le_sumFreeHierarchyCard hmem)

/-- For a prime `p` with `p % 3 = 2`, the extremal sum-free subsets of `ZMod p` are precisely
those isomorphic up to automorphisms to `ZMod.iccSet p ((p + 1) / 3) ((2 * p - 1) / 3)`. -/
theorem mem_extremalSumFreeHierarchy_zero_iff {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 2)
    {A : Set (ZMod p)} :
    A ∈ extremalSumFreeHierarchy (ZMod p) 0 ↔
      Set.IsAddAutIso A (iccSet p ((p + 1) / 3) ((2 * p - 1) / 3)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [mem_extremalSumFreeHierarchy_iff, mem_sumFreeHierarchy_zero_iff,
    sumFreeHierarchyCard_zero hp hmod]
  refine ⟨fun ⟨hA, hcard⟩ ↦ isAddAutIso_iccSet_middle_of_isSumFree hp hmod hA hcard.ge,
    fun hiso ↦ ⟨hiso.isSumFree_iff.mpr (isSumFree_iccSet_middle hmod),
      hiso.ncard_eq.trans (ncard_iccSet_middle hmod)⟩⟩

end ZMod

/-! ### 2. Classification of level-zero extremals and level-one sum-free sets -/

namespace Set

/-- Classification of large sum-free subsets of `Fin n → ZMod p`: if `p` is prime with
`p % 3 = 2`, `1 ≤ n`, and `A ⊆ Fin n → ZMod p` is sum-free of cardinality
`(p + 1) / 3 * p ^ (n - 1) ≤ A.ncard`, then `A` is isomorphic up to automorphisms to
`ZMod.middleCuboid p n`. -/
theorem isAddAutIso_middleCuboid_of_isSumFree {p n : ℕ} (hp : p.Prime) (hmod : p % 3 = 2)
    (hn : 1 ≤ n) {A : Set (Fin n → ZMod p)} (hA : A.IsSumFree)
    (hcard : (p + 1) / 3 * p ^ (n - 1) ≤ A.ncard) :
    Set.IsAddAutIso A (ZMod.middleCuboid p n) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp2 := hp.two_le
  have hpow_pos : 1 ≤ p ^ (n - 1) := Nat.one_le_pow (n - 1) p hp.pos
  have hdiv_pos : 1 ≤ (p + 1) / 3 := by omega
  have hcard_pos : 1 ≤ (p + 1) / 3 * p ^ (n - 1) := Nat.mul_pos hdiv_pos hpow_pos
  have hdiv_mul : 3 * ((p + 1) / 3) = p + 1 := by omega
  have hA_ne : A.Nonempty := nonempty_of_ncard_ne_zero (by omega)
  have hdisj : Disjoint (A + A) A := isSumFree_iff_disjoint_add.mp hA
  have htriple := ncard_add_ncard_add_ncard_le_of_disjoint_add hp hn hA_ne hA_ne hA_ne hdisj
  have hcard_eq : A.ncard = (p + 1) / 3 * p ^ (n - 1) := by
    have h3 : 3 * ((p + 1) / 3 * p ^ (n - 1)) = (p + 1) * p ^ (n - 1) := by
      rw [← mul_assoc, hdiv_mul]
    omega
  have hlt_mul : (p ^ 2 + 1) * p ^ (n - 1) < p * (A.ncard + A.ncard + A.ncard) := by
    have hsum3 : A.ncard + A.ncard + A.ncard = (p + 1) * p ^ (n - 1) := by
      rw [hcard_eq]
      calc (p + 1) / 3 * p ^ (n - 1) + (p + 1) / 3 * p ^ (n - 1) + (p + 1) / 3 * p ^ (n - 1)
          = (3 * ((p + 1) / 3)) * p ^ (n - 1) := by ring
        _ = (p + 1) * p ^ (n - 1) := by rw [hdiv_mul]
    rw [hsum3, ← mul_assoc]
    exact (Nat.mul_lt_mul_right hpow_pos).mpr (by nlinarith)
  obtain ⟨φ, A₀, B₀, C₀, -, -, -, hfibA, hfibB, hfibC, hsum₀, -, -⟩ :=
    exists_linearEquiv_and_subsets_zmod_of_disjoint_add_of_lt_mul hp hn hA_ne hA_ne hA_ne
      hdisj hlt_mul
  set A' := φ '' A
  have hA'_card : A'.ncard = (p + 1) / 3 * p ^ (n - 1) :=
    (ncard_image_of_injective A φ.injective).trans hcard_eq
  have hA'_sf : A'.IsSumFree := φ.toAddEquiv.isSumFree_image_iff.mpr hA
  let ht := ZMod.headTailLinearEquiv p hn
  let W := Fin (n - 1) → ZMod p
  have hW_card : Nat.card W = p ^ (n - 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ZMod.card]
  have hprod_card : ∀ S : Set (ZMod p), (S ×ˢ (Set.univ : Set W)).ncard = S.ncard * p ^ (n - 1) :=
    fun S ↦ by rw [ncard_prod, ncard_univ, hW_card]
  have hsub_prod : ∀ S : Set (ZMod p), (∀ x ∈ A', x ⟨0, hn⟩ ∈ S) →
      ht '' A' ⊆ S ×ˢ (Set.univ : Set W) := by
    rintro S hS _ ⟨x, hx, rfl⟩
    exact ⟨hS x hx, mem_univ _⟩
  have hS_lower : ∀ S : Set (ZMod p), (∀ x ∈ A', x ⟨0, hn⟩ ∈ S) → (p + 1) / 3 ≤ S.ncard := by
    intro S hS
    have hle := ncard_le_ncard (hsub_prod S hS)
    rw [ncard_image_of_injective A' ht.injective, hA'_card, hprod_card] at hle
    exact Nat.le_of_mul_le_mul_right hle hpow_pos
  have hA₀_ge := hS_lower A₀ hfibA
  have hB₀_ge := hS_lower B₀ hfibB
  have hC₀_ge := hS_lower C₀ hfibC
  have hA₀_card : A₀.ncard = (p + 1) / 3 := by omega
  have hht_eq : ht '' A' = A₀ ×ˢ (Set.univ : Set W) :=
    eq_of_subset_of_ncard_le (hsub_prod A₀ hfibA)
      (by rw [hprod_card, hA₀_card, ncard_image_of_injective A' ht.injective, hA'_card])
  have hA₀_sf : A₀.IsSumFree := by
    rw [isSumFree_iff]
    intro a ha b hb hab
    have hx : ht.symm (a, 0) ∈ A' := by
      have : (a, (0 : W)) ∈ ht '' A' := hht_eq ▸ ⟨ha, mem_univ 0⟩
      obtain ⟨x, hx, hxe⟩ := this
      exact (ht.symm_apply_apply x ▸ congrArg ht.symm hxe) ▸ hx
    have hy : ht.symm (b, 0) ∈ A' := by
      have : (b, (0 : W)) ∈ ht '' A' := hht_eq ▸ ⟨hb, mem_univ 0⟩
      obtain ⟨x, hx, hxe⟩ := this
      exact (ht.symm_apply_apply x ▸ congrArg ht.symm hxe) ▸ hx
    have hxy : ht.symm (a, 0) + ht.symm (b, 0) ∈ A' := by
      rw [← map_add ht.symm, Prod.mk_add_mk, add_zero]
      have : (a + b, (0 : W)) ∈ ht '' A' := hht_eq ▸ ⟨hab, mem_univ 0⟩
      obtain ⟨x, hx, hxe⟩ := this
      exact (ht.symm_apply_apply x ▸ congrArg ht.symm hxe) ▸ hx
    exact hA'_sf hx hy hxy
  obtain ⟨e₀, he₀⟩ :=
    ZMod.isAddAutIso_iccSet_middle_of_isSumFree hp hmod hA₀_sf hA₀_card.symm.le
  let eProd : ZMod p × W ≃+ ZMod p × W := AddEquiv.prodCongr e₀ (AddEquiv.refl W)
  let ψ : (Fin n → ZMod p) ≃+ (Fin n → ZMod p) :=
    φ.toAddEquiv.trans ((ht.toAddEquiv.trans eProd).trans ht.symm.toAddEquiv)
  refine ⟨ψ, ?_⟩
  have himg1 : ψ '' A = ht.symm '' (eProd '' (ht '' A')) := by
    ext z
    simp [ψ, A', mem_image]
  have himg2 : eProd '' (A₀ ×ˢ (Set.univ : Set W)) =
      (e₀ '' A₀) ×ˢ (Set.univ : Set W) := by
    ext ⟨c, y⟩
    constructor
    · rintro ⟨⟨a, _⟩, ⟨ha, _⟩, h_eq⟩
      exact ⟨⟨a, ha, congrArg Prod.fst h_eq⟩, mem_univ y⟩
    · rintro ⟨⟨a, ha, hac⟩, _⟩
      exact ⟨(a, y), ⟨ha, mem_univ y⟩, Prod.ext hac rfl⟩
  rw [himg1, hht_eq, himg2, he₀, ← ZMod.image_headTailLinearEquiv_middleCuboid p hn]
  ext z
  simp only [ht, mem_image]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hzx⟩ ↦
    ((ZMod.headTailLinearEquiv p hn).symm_apply_apply x ▸ hzx) ▸ hx,
    fun hz ↦ ⟨_, ⟨z, hz, rfl⟩, (ZMod.headTailLinearEquiv p hn).symm_apply_apply z⟩⟩

end Set

/-- Exact evaluation of $\mathrm{sf}_0(\mathbb{F}_p^n)$ when `p` is prime with `p % 3 = 2` and
`1 ≤ n`: `sumFreeHierarchyCard (Fin n → ZMod p) 0 = (p + 1) / 3 * p ^ (n - 1)`. -/
theorem sumFreeHierarchyCard_zero_fin_zmod {p n : ℕ} (hp : p.Prime) (hmod : p % 3 = 2)
    (hn : 1 ≤ n) :
    sumFreeHierarchyCard (Fin n → ZMod p) 0 = (p + 1) / 3 * p ^ (n - 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  apply le_antisymm
  · refine sumFreeHierarchyCard_le_of_forall fun A hA ↦ ?_
    by_contra hgt
    have hiso := Set.isAddAutIso_middleCuboid_of_isSumFree hp hmod hn hA (by omega)
    have hcard := hiso.ncard_eq.trans (ZMod.ncard_middleCuboid hmod hn)
    omega
  · have hmem : ZMod.middleCuboid p n ∈ sumFreeHierarchy (Fin n → ZMod p) 0 :=
      ZMod.isSumFree_middleCuboid hmod hn
    exact (ZMod.ncard_middleCuboid hmod hn).symm.trans_le (le_sumFreeHierarchyCard hmem)

/-- Characterization of $\widetilde{\mathrm{SF}}_0(\mathbb{F}_p^n)$ for prime `p` with `p % 3 = 2`
and `1 ≤ n`: a subset belongs to `extremalSumFreeHierarchy (Fin n → ZMod p) 0` if and only if it is
isomorphic up to automorphisms to `ZMod.middleCuboid p n`. -/
theorem mem_extremalSumFreeHierarchy_zero_fin_zmod_iff {p n : ℕ} (hp : p.Prime) (hmod : p % 3 = 2)
    (hn : 1 ≤ n) {A : Set (Fin n → ZMod p)} :
    A ∈ extremalSumFreeHierarchy (Fin n → ZMod p) 0 ↔
      Set.IsAddAutIso A (ZMod.middleCuboid p n) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [mem_extremalSumFreeHierarchy_iff, mem_sumFreeHierarchy_zero_iff,
    sumFreeHierarchyCard_zero_fin_zmod hp hmod hn]
  refine ⟨fun ⟨hA, hcard⟩ ↦ Set.isAddAutIso_middleCuboid_of_isSumFree hp hmod hn hA hcard.ge,
    fun hiso ↦ ⟨hiso.isSumFree_iff.mpr (ZMod.isSumFree_middleCuboid hmod hn),
      hiso.ncard_eq.trans (ZMod.ncard_middleCuboid hmod hn)⟩⟩

/-- For prime `p` with `p % 3 = 2` and `1 ≤ n`, a subset `A ⊆ Fin n → ZMod p` belongs to
`sumFreeHierarchy (Fin n → ZMod p) 1` if and only if `A` is sum-free and not isomorphic up to
automorphisms to a subset of `ZMod.middleCuboid p n`. -/
theorem mem_sumFreeHierarchy_one_fin_zmod_iff {p n : ℕ} (hp : p.Prime) (hmod : p % 3 = 2)
    (hn : 1 ≤ n) {A : Set (Fin n → ZMod p)} :
    A ∈ sumFreeHierarchy (Fin n → ZMod p) 1 ↔
      A.IsSumFree ∧ ¬ Set.IsAddAutSubiso A (ZMod.middleCuboid p n) := by
  rw [mem_sumFreeHierarchy_succ_iff, mem_sumFreeHierarchy_zero_iff,
    Set.isAddAutSubiso_iff_exists_superset]
  refine and_congr_right fun _ ↦ not_congr <| exists_congr fun B ↦ ?_
  rw [mem_extremalSumFreeHierarchy_zero_fin_zmod_iff hp hmod hn]

/-! ### 3. Non-covering of structured sets by level-zero extremals -/

namespace Set

/-- Non-covering of structured sets: for a prime `p ≥ 11` with `p % 3 = 2`, if
`A ⊆ Fin n → ZMod p` is structured, then there is no extremal sum-free subset
`B ∈ extremalSumFreeHierarchy (Fin n → ZMod p) 0` covering `A`. -/
theorem IsStructured.not_exists_mem_extremalSumFreeHierarchy_zero_superset {p n : ℕ} (hp : p.Prime)
    (hp11 : 11 ≤ p) (hmod : p % 3 = 2) {A : Set (Fin n → ZMod p)} (hA : Set.IsStructured A) :
    ¬ ∃ B ∈ extremalSumFreeHierarchy (Fin n → ZMod p) 0, A ⊆ B := by
  rintro ⟨B, hB, hAB⟩
  rw [mem_extremalSumFreeHierarchy_zero_fin_zmod_iff hp hmod hA.one_le] at hB
  exact hA.not_exists_isAddAutIso_middleCuboid_superset hp hp11 hmod ⟨B, hB, hAB⟩

/-- Parameterized `p = 6 * m - 1` (`2 ≤ m`) form of non-covering: if `p = 6 * m - 1` is prime with
`2 ≤ m` and `A ⊆ Fin n → ZMod p` is structured, then no
`B ∈ extremalSumFreeHierarchy (Fin n → ZMod p) 0` satisfies `A ⊆ B`. -/
theorem IsStructured.not_exists_mem_extremalSumFreeHierarchy_zero_superset_of_eq_six_mul_sub_one
    {p m n : ℕ} (hp : p.Prime) (hm : 2 ≤ m) (hp_eq : p = 6 * m - 1)
    {A : Set (Fin n → ZMod p)} (hA : Set.IsStructured A) :
    ¬ ∃ B ∈ extremalSumFreeHierarchy (Fin n → ZMod p) 0, A ⊆ B :=
  hA.not_exists_mem_extremalSumFreeHierarchy_zero_superset hp (by omega) (by omega)

/-- Every structured subset `A ⊆ Fin n → ZMod p` (`p ≥ 11` prime, `p % 3 = 2`) belongs to
`sumFreeHierarchy (Fin n → ZMod p) 1`. -/
theorem IsStructured.mem_sumFreeHierarchy_one {p n : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    (hmod : p % 3 = 2) {A : Set (Fin n → ZMod p)} (hA : Set.IsStructured A) :
    A ∈ sumFreeHierarchy (Fin n → ZMod p) 1 :=
  (mem_sumFreeHierarchy_one_fin_zmod_iff hp hmod hA.one_le).mpr
    ⟨hA.isSumFree hp hp11 hmod, hA.not_isAddAutSubiso_middleCuboid hp hp11 hmod⟩

/-- Parameterized `p = 6 * m - 1` (`2 ≤ m`) form of `Set.IsStructured.mem_sumFreeHierarchy_one`. -/
theorem IsStructured.mem_sumFreeHierarchy_one_of_eq_six_mul_sub_one {p m n : ℕ} (hp : p.Prime)
    (hm : 2 ≤ m) (hp_eq : p = 6 * m - 1) {A : Set (Fin n → ZMod p)} (hA : Set.IsStructured A) :
    A ∈ sumFreeHierarchy (Fin n → ZMod p) 1 :=
  hA.mem_sumFreeHierarchy_one hp (by omega) (by omega)

end Set

/-! ### 4. One-dimensional classification at size `2m - 1` -/

namespace ZMod

/-- In `ZMod p` for an odd prime `p`, every finite symmetric subset `X` (`-X = X`) avoiding `0` has
even cardinality. -/
private lemma even_ncard_of_neg_eq_self_of_zero_notMem {p : ℕ} (hp : p.Prime) (hp_ne2 : p ≠ 2)
    {X : Set (ZMod p)} (hneg : -X = X) (h0 : (0 : ZMod p) ∉ X) :
    Even X.ncard := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp_ne2
  let X₁ : Set (ZMod p) := {x ∈ X | x.val ≤ (p - 1) / 2}
  let X₂ : Set (ZMod p) := {x ∈ X | (p - 1) / 2 < x.val}
  have hunion : X₁ ∪ X₂ = X := by
    ext x
    simp only [X₁, X₂, Set.mem_union, Set.mem_sep_iff]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hx ↦ (le_or_gt x.val ((p - 1) / 2)).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩)⟩
  have hdisj : Disjoint X₁ X₂ :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ not_lt_of_ge hx₁.2 hx₂.2
  have hneg_val : ∀ x : ZMod p, x ≠ 0 → (-x).val = p - x.val := fun x hx0 ↦ by
    rw [ZMod.neg_val, ite_eq_right_iff.mpr fun h ↦ absurd h hx0]
  have himg : Neg.neg '' X₁ = X₂ := by
    ext y
    simp only [X₁, X₂, Set.mem_image, Set.mem_sep_iff]
    constructor
    · rintro ⟨x, ⟨hxX, hx_le⟩, rfl⟩
      have hx0 : x ≠ 0 := fun h ↦ h0 (h ▸ hxX)
      have hx_pos : 1 ≤ x.val := ZMod.val_pos.mpr hx0
      refine ⟨hneg ▸ Set.neg_mem_neg.mpr hxX, ?_⟩
      rw [hneg_val x hx0]
      omega
    · rintro ⟨hyX, hy_gt⟩
      refine ⟨-y, ⟨hneg ▸ Set.neg_mem_neg.mpr hyX, ?_⟩, neg_neg y⟩
      have hy0 : y ≠ 0 := fun h ↦ h0 (h ▸ hyX)
      have hy_lt : y.val < p := ZMod.val_lt y
      rw [hneg_val y hy0]
      omega
  rw [← hunion, Set.ncard_union_eq hdisj, ← himg, Set.ncard_image_of_injective X₁ neg_injective]
  exact ⟨X₁.ncard, rfl⟩

/-- Classification of sum-free consecutive intervals of length `2 * m - 1` in `ZMod p` for
`p = 6 * m - 1` (`2 ≤ m`). -/
private lemma iccSet_two_mul_sub_one_classification {p m a : ℕ} (hm : 2 ≤ m) (hp_eq : p = 6 * m - 1)
    (ha1 : 1 ≤ a) (ha2 : a ≤ 4 * m)
    (hsf : (iccSet p a (a + 2 * m - 2)).IsSumFree) :
    Set.IsAddAutSubiso (iccSet p a (a + 2 * m - 2)) (iccSet p (2 * m) (4 * m - 1)) ∨
      Set.IsAddAutIso (iccSet p a (a + 2 * m - 2)) (iccSet p (2 * m - 1) (4 * m - 3)) := by
  have ha_ge : 2 * m - 1 ≤ a := by
    by_contra hlt
    exact not_isSumFree_iccSet_of_two_mul_le ha1 (by omega) hsf
  have ha_le : a ≤ 2 * m + 2 := by
    by_contra hgt
    have hneg_sf : (-(iccSet p a (a + 2 * m - 2))).IsSumFree := by
      have hneg_eq : -(iccSet p a (a + 2 * m - 2)) =
          (AddEquiv.neg (ZMod p)) '' iccSet p a (a + 2 * m - 2) := by ext x; simp
      rw [hneg_eq]
      exact (AddEquiv.neg (ZMod p)).isSumFree_image_iff.mpr hsf
    rw [neg_iccSet ha1 (by omega) (by omega)] at hneg_sf
    exact not_isSumFree_iccSet_of_two_mul_le (by omega) (by omega) hneg_sf
  by_cases ha_case1 : a = 2 * m - 1
  · subst ha_case1
    refine Or.inr ?_
    have hhi : 2 * m - 1 + 2 * m - 2 = 4 * m - 3 := by omega
    rw [hhi]
    exact Set.IsAddAutIso.refl _
  · by_cases ha_case2 : a = 2 * m + 2
    · subst ha_case2
      refine Or.inr ⟨AddEquiv.neg (ZMod p), ?_⟩
      have himg : (AddEquiv.neg (ZMod p)) '' iccSet p (2 * m + 2) (2 * m + 2 + 2 * m - 2) =
          -(iccSet p (2 * m + 2) (4 * m)) := by
        have hhi : 2 * m + 2 + 2 * m - 2 = 4 * m := by omega
        rw [hhi]
        ext x; simp
      rw [himg, neg_iccSet (by omega) (by omega) (by omega)]
      congr 1 <;> omega
    · refine Or.inl (Set.IsAddAutSubiso.of_subset ?_)
      exact iccSet_mono (by omega) (by omega)

/-- One-dimensional classification at size `2 * m - 1` in `ZMod p`: if `p = 6 * m - 1` is prime
with `2 ≤ m` and `A ⊆ ZMod p` is sum-free of size `A.ncard = 2 * m - 1`, then `A` is isomorphic up
to automorphisms either to a subset of `ZMod.iccSet p (2 * m) (4 * m - 1)` or to
`ZMod.iccSet p (2 * m - 1) (4 * m - 3)`. -/
theorem isAddAutSubiso_or_isAddAutIso_of_isSumFree_of_eq_six_mul_sub_one {p m : ℕ} (hp : p.Prime)
    (hm : 2 ≤ m) (hp_eq : p = 6 * m - 1) {A : Set (ZMod p)} (hA : A.IsSumFree)
    (hcard : A.ncard = 2 * m - 1) :
    Set.IsAddAutSubiso A (iccSet p (2 * m) (4 * m - 1)) ∨
      Set.IsAddAutIso A (iccSet p (2 * m - 1) (4 * m - 3)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hA_ne : A.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have h0_notMem_A : (0 : ZMod p) ∉ A := hA.zero_notMem hA_ne
  let X : Set (ZMod p) := A ∪ -A
  have h0_notMem_X : (0 : ZMod p) ∉ X := by
    rintro (h0 | h0)
    · exact h0_notMem_A h0
    · exact h0_notMem_A (by simpa using h0)
  have hAX_sub : A ⊆ X := Set.subset_union_left
  by_cases hX_case : 2 * m + 2 ≤ X.ncard
  · have hdisj_AX : Disjoint (A + X) A := by
      refine Set.disjoint_left.mpr fun z hzAX hzA ↦ ?_
      obtain ⟨a₁, ha₁, x, hxX, rfl⟩ := Set.mem_add.mp hzAX
      rcases hxX with hxA | hx_negA
      · exact hA ha₁ hxA hzA
      · have ha₂ : -x ∈ A := Set.mem_neg.mp hx_negA
        have hsum : (a₁ + x) + (-x) = a₁ := by abel
        exact hA hzA ha₂ (hsum.symm ▸ ha₁)
    have hunion_le : ((A + X) ∪ A).ncard ≤ p :=
      (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq (by rw [Set.ncard_univ, Nat.card_zmod])
    rw [Set.ncard_union_eq hdisj_AX] at hunion_le
    obtain ⟨d, hd, hA_ap, -⟩ :=
      _root_.ZMod.vosper_set hp (A := A) (B := X) (by omega) (by omega) (by omega) (by omega)
    let e := (_root_.ZMod.mulLeftAddEquiv hp hd).symm
    obtain ⟨a₀, ha₀_img⟩ :=
      _root_.ZMod.exists_mulLeftAddEquiv_symm_image_eq_Iio_ncard hp hd hA_ap
    have hA'_sf : (e '' A).IsSumFree := e.isSumFree_image_iff.mpr hA
    have h0_notMem' : (0 : ZMod p) ∉ e '' A := hA'_sf.zero_notMem (hA_ne.image e)
    rw [hcard] at ha₀_img
    obtain ⟨ha_lo, ha_hi, hicc⟩ :=
      image_add_natCast_Iio_eq_iccSet (by omega) (ha₀_img ▸ h0_notMem')
    rw [hicc] at ha₀_img
    have hhi_eq : a₀.val + (2 * m - 1) - 1 = a₀.val + 2 * m - 2 := by omega
    rw [hhi_eq] at ha₀_img
    have hiso_A : Set.IsAddAutIso A (iccSet p a₀.val (a₀.val + 2 * m - 2)) := ⟨e, ha₀_img⟩
    rcases iccSet_two_mul_sub_one_classification hm hp_eq ha_lo (by omega) (ha₀_img ▸ hA'_sf) with
      hsub | hiso
    · exact Or.inl (hiso_A.isAddAutSubiso.trans hsub)
    · exact Or.inr (hiso_A.trans hiso)
  · have hneg_X : -X = X := by
      ext z
      simp only [X, Set.mem_neg, Set.mem_union, neg_neg]
      exact Or.comm
    have heven_X : Even X.ncard :=
      even_ncard_of_neg_eq_self_of_zero_notMem hp (by omega) hneg_X h0_notMem_X
    have hAX_card : A.ncard ≤ X.ncard := Set.ncard_le_ncard hAX_sub
    obtain ⟨r, hr⟩ := heven_X
    have hX_card : X.ncard = 2 * m := by omega
    have hmid_lo : (p + 1) / 3 = 2 * m := by omega
    have hmid_hi : (2 * p - 1) / 3 = 4 * m - 1 := by omega
    have hmod : p % 3 = 2 := by omega
    by_cases hX_sf : X.IsSumFree
    · have hX_iso :=
        isAddAutIso_iccSet_middle_of_isSumFree hp hmod hX_sf (by omega)
      rw [hmid_lo, hmid_hi] at hX_iso
      exact Or.inl ((Set.IsAddAutSubiso.of_subset hAX_sub).trans hX_iso.isAddAutSubiso)
    · exfalso
      obtain ⟨y₁, hy₁, y₂, hy₂, hy₁₂⟩ := Set.not_isSumFree_iff.mp hX_sf
      have hex_triple : ∃ x₁ ∈ X, ∃ x₂ ∈ X, x₁ + x₂ ∈ A ∧ x₁ ∉ A := by
        by_cases hy₃A : y₁ + y₂ ∈ A
        · by_cases hy₁A : y₁ ∈ A
          · have hy₂_notA : y₂ ∉ A := fun hy₂A ↦ hA hy₁A hy₂A hy₃A
            exact ⟨y₂, hy₂, y₁, hy₁, by rwa [add_comm], hy₂_notA⟩
          · exact ⟨y₁, hy₁, y₂, hy₂, hy₃A, hy₁A⟩
        · have hny₃A : -(y₁ + y₂) ∈ A := by
            rcases hy₁₂ with h | h
            · exact (hy₃A h).elim
            · exact Set.mem_neg.mp h
          have hny₁X : -y₁ ∈ X := hneg_X ▸ Set.neg_mem_neg.mpr hy₁
          have hny₂X : -y₂ ∈ X := hneg_X ▸ Set.neg_mem_neg.mpr hy₂
          have hnsum : (-y₁) + (-y₂) = -(y₁ + y₂) := by abel
          by_cases hny₁A : -y₁ ∈ A
          · have hny₂_notA : -y₂ ∉ A := fun hny₂A ↦ hA hny₁A hny₂A (hnsum ▸ hny₃A)
            exact ⟨-y₂, hny₂X, -y₁, hny₁X, by rw [add_comm, hnsum]; exact hny₃A, hny₂_notA⟩
          · exact ⟨-y₁, hny₁X, -y₂, hny₂X, hnsum ▸ hny₃A, hny₁A⟩
      obtain ⟨x₁, hx₁X, x₂, hx₂X, hx₃A, hx₁_notA⟩ := hex_triple
      set x₃ := x₁ + x₂
      have hsdiff_card : (X \ A).ncard = 1 := by
        have h := Set.ncard_sdiff_add_ncard_of_subset hAX_sub (Set.toFinite X)
        omega
      obtain ⟨w, hw_eq⟩ := Set.ncard_eq_one.mp hsdiff_card
      have hx₁_eq_w : x₁ = w := Set.mem_singleton_iff.mp (hw_eq ▸ ⟨hx₁X, hx₁_notA⟩)
      have hsdiff_eq : X \ A = {x₁} := hx₁_eq_w ▸ hw_eq
      have hnx₁_A : -x₁ ∈ A := by
        rcases hx₁X with h | h
        · exact (hx₁_notA h).elim
        · exact Set.mem_neg.mp h
      have hx₂_notA : x₂ ∉ A := by
        have hx₂_eq : (-x₁) + x₃ = x₂ := by dsimp [x₃]; abel
        exact fun hx₂A ↦ hA hnx₁_A hx₃A (hx₂_eq ▸ hx₂A)
      have hx₂_eq_x₁ : x₂ = x₁ :=
        Set.mem_singleton_iff.mp (hsdiff_eq ▸ ⟨hx₂X, hx₂_notA⟩)
      have hnx₃_X : -x₃ ∈ X := hneg_X ▸ Set.neg_mem_neg.mpr (hAX_sub hx₃A)
      have hnx₃_notA : -x₃ ∉ A := by
        have hnx₃_eq : (-x₁) + (-x₁) = -x₃ := by dsimp [x₃]; rw [hx₂_eq_x₁]; abel
        exact fun hnx₃A ↦ hA hnx₁_A hnx₁_A (hnx₃_eq ▸ hnx₃A)
      have hnx₃_eq_x₁ : -x₃ = x₁ :=
        Set.mem_singleton_iff.mp (hsdiff_eq ▸ ⟨hnx₃_X, hnx₃_notA⟩)
      have h3x₁ : (3 : ZMod p) * x₁ = 0 := by
        have hsum0 : x₁ + x₂ + (-x₃) = 0 := add_neg_cancel x₃
        rw [hx₂_eq_x₁, hnx₃_eq_x₁] at hsum0
        calc (3 : ZMod p) * x₁ = x₁ + x₁ + x₁ := by ring
          _ = 0 := hsum0
      have h3_ne : (3 : ZMod p) ≠ 0 := by
        change ((3 : ℕ) : ZMod p) ≠ 0
        intro h0
        have hp_dvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h0
        have hp_le3 : p ≤ 3 := Nat.le_of_dvd (by omega) hp_dvd
        omega
      exact h0_notMem_X ((mul_eq_zero.mp h3x₁).resolve_left h3_ne ▸ hx₁X)

/-- Explicit unit-dilation form of the one-dimensional classification at size `2 * m - 1` in
`ZMod p` for prime `p = 6 * m - 1` (`2 ≤ m`). -/
theorem exists_mul_image_subset_or_eq_of_isSumFree_of_eq_six_mul_sub_one {p m : ℕ} (hp : p.Prime)
    (hm : 2 ≤ m) (hp_eq : p = 6 * m - 1) {A : Set (ZMod p)} (hA : A.IsSumFree)
    (hcard : A.ncard = 2 * m - 1) :
    (∃ u : ZMod p, u ≠ 0 ∧ (fun x ↦ u * x) '' A ⊆ iccSet p (2 * m) (4 * m - 1)) ∨
      ∃ u : ZMod p, u ≠ 0 ∧ (fun x ↦ u * x) '' A = iccSet p (2 * m - 1) (4 * m - 3) := by
  rw [← isAddAutSubiso_iff_exists_mul_image hp, ← isAddAutIso_iff_exists_mul_image hp]
  exact isAddAutSubiso_or_isAddAutIso_of_isSumFree_of_eq_six_mul_sub_one hp hm hp_eq hA hcard

/-- Parameter-free `p ≥ 11`, `p % 3 = 2` form of the one-dimensional classification in `ZMod p`:
every sum-free subset `A ⊆ ZMod p` of size `(p - 2) / 3` is isomorphic up to automorphisms either
to a subset of `ZMod.iccSet p ((p + 1) / 3) ((2 * p - 1) / 3)` or to
`ZMod.iccSet p ((p - 2) / 3) ((2 * p - 7) / 3)`. -/
theorem isAddAutSubiso_or_isAddAutIso_of_isSumFree {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    (hmod : p % 3 = 2) {A : Set (ZMod p)} (hA : A.IsSumFree) (hcard : A.ncard = (p - 2) / 3) :
    Set.IsAddAutSubiso A (iccSet p ((p + 1) / 3) ((2 * p - 1) / 3)) ∨
      Set.IsAddAutIso A (iccSet p ((p - 2) / 3) ((2 * p - 7) / 3)) := by
  obtain ⟨m, hm, hp_eq⟩ := Nat.exists_eq_six_mul_sub_one hp hp11 hmod
  have h1 : (p + 1) / 3 = 2 * m := by omega
  have h2 : (2 * p - 1) / 3 = 4 * m - 1 := by omega
  have h3 : (p - 2) / 3 = 2 * m - 1 := by omega
  have h4 : (2 * p - 7) / 3 = 4 * m - 3 := by omega
  rw [h1, h2, h3, h4]
  rw [h3] at hcard
  exact isAddAutSubiso_or_isAddAutIso_of_isSumFree_of_eq_six_mul_sub_one hp hm hp_eq hA hcard

end ZMod

namespace Set

/-- `Fin 1 → ZMod p` form of the one-dimensional classification for `p = 6 * m - 1` (`2 ≤ m`):
every sum-free subset `A ⊆ Fin 1 → ZMod p` of size `2 * m - 1` is either isomorphic up to
automorphisms to a subset of `ZMod.middleCuboid p 1` or structured. -/
theorem isAddAutSubiso_middleCuboid_or_isStructured_fin_one_of_eq_six_mul_sub_one {p m : ℕ}
    (hp : p.Prime) (hm : 2 ≤ m) (hp_eq : p = 6 * m - 1) {A : Set (Fin 1 → ZMod p)}
    (hA : A.IsSumFree) (hcard : A.ncard = 2 * m - 1) :
    Set.IsAddAutSubiso A (ZMod.middleCuboid p 1) ∨ Set.IsStructured A := by
  let ev : (Fin 1 → ZMod p) ≃+ ZMod p :=
    { toFun := fun x ↦ x 0
      invFun := fun c _ ↦ c
      left_inv := fun x ↦ by ext i; rw [Subsingleton.elim i 0]
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have hA₀_sf : (ev '' A).IsSumFree := ev.isSumFree_image_iff.mpr hA
  have hA₀_card : (ev '' A).ncard = 2 * m - 1 :=
    (ncard_image_of_injective A ev.injective).trans hcard
  have hmid_lo : (p + 1) / 3 = 2 * m := by omega
  have hmid_hi : (2 * p - 1) / 3 = 4 * m - 1 := by omega
  rcases ZMod.isAddAutSubiso_or_isAddAutIso_of_isSumFree_of_eq_six_mul_sub_one hp hm hp_eq
      hA₀_sf hA₀_card with ⟨e₀, he₀⟩ | ⟨e₀, he₀⟩
  · refine Or.inl ⟨(ev.trans e₀).trans ev.symm, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [ZMod.mem_middleCuboid_iff_of_one_le le_rfl, hmid_lo, hmid_hi]
    exact he₀ ⟨x 0, ⟨x, hx, rfl⟩, rfl⟩
  · refine Or.inr ((isStructured_fin_one_iff_of_eq_six_mul_sub_one hm hp_eq).mpr ?_)
    refine ⟨(ev.trans e₀).trans ev.symm, ?_⟩
    ext x
    simp only [mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [← he₀]
      exact ⟨w 0, ⟨w, hw, rfl⟩, rfl⟩
    · intro hx0
      have hx_mem : x 0 ∈ e₀ '' (ev '' A) := he₀ ▸ hx0
      obtain ⟨_, ⟨w, hw, rfl⟩, hw_eq⟩ := hx_mem
      refine ⟨w, hw, ?_⟩
      ext i
      rw [Subsingleton.elim i 0]
      exact hw_eq

/-- `Fin 1 → ZMod p` form of the one-dimensional classification for prime `p ≥ 11` with
`p % 3 = 2`: every sum-free subset `A ⊆ Fin 1 → ZMod p` of size at least `(p - 2) / 3` is either
isomorphic up to automorphisms to a subset of `ZMod.middleCuboid p 1` or structured. -/
theorem isAddAutSubiso_middleCuboid_or_isStructured_fin_one {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    (hmod : p % 3 = 2) {A : Set (Fin 1 → ZMod p)} (hA : A.IsSumFree)
    (hcard : (p - 2) / 3 ≤ A.ncard) :
    Set.IsAddAutSubiso A (ZMod.middleCuboid p 1) ∨ Set.IsStructured A := by
  obtain ⟨m, hm, hp_eq⟩ := Nat.exists_eq_six_mul_sub_one hp hp11 hmod
  by_cases hgt : (p + 1) / 3 * p ^ (1 - 1) ≤ A.ncard
  · exact Or.inl (isAddAutIso_middleCuboid_of_isSumFree hp hmod le_rfl hA hgt).isAddAutSubiso
  · have hcard_eq : A.ncard = 2 * m - 1 := by
      simp only [Nat.sub_self, pow_zero, mul_one] at hgt
      omega
    exact isAddAutSubiso_middleCuboid_or_isStructured_fin_one_of_eq_six_mul_sub_one hp hm hp_eq hA
      hcard_eq

end Set

/-! ### 5. Structure of large level-one sum-free subsets in the middle third -/

namespace Set

/-- In a finite group `G`, if `(0 : G) ∈ S` and `(S + S).ncard ≤ S.ncard`, then `S` is the carrier
of an additive subgroup of `G`. -/
private lemma exists_addSubgroup_coe_eq_of_zero_mem_of_ncard_add_le {G : Type*} [AddCommGroup G]
    [Finite G] {S : Set G} (h0 : (0 : G) ∈ S) (hcard : (S + S).ncard ≤ S.ncard) :
    ∃ K : AddSubgroup G, (K : Set G) = S := by
  have hsub_add : S ⊆ S + S := fun x hx ↦ ⟨x, hx, 0, h0, add_zero x⟩
  have hSS_eq : S + S = S := (eq_of_subset_of_ncard_le hsub_add hcard (toFinite _)).symm
  refine ⟨{
    carrier := S
    zero_mem' := h0
    add_mem' := fun {a b} ha hb ↦ hSS_eq ▸ add_mem_add ha hb
    neg_mem' := fun {a} ha ↦ ?_ }, rfl⟩
  by_cases ha0 : a = 0
  · simpa [ha0] using h0
  · have hnsmul_mem : ∀ k : ℕ, 1 ≤ k → k • a ∈ S := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
        · simpa using ha
        · rw [succ_nsmul, ← hSS_eq]
          exact add_mem_add (ih hk_pos) ha
    have hinj_not : ¬ Function.Injective (fun k : ℕ ↦ k • a) := fun hinj ↦ by
      have : Infinite G := Infinite.of_injective _ hinj
      exact _root_.not_finite G
    rw [Function.not_injective_iff] at hinj_not
    obtain ⟨i, j, hij_eq, hij_ne⟩ := hinj_not
    have hex_order : ∃ n : ℕ, 1 ≤ n ∧ n • a = 0 := by
      rcases lt_or_gt_of_ne hij_ne with hlt | hgt
      · refine ⟨j - i, by omega, ?_⟩
        have hadd : (j - i) • a + i • a = j • a := by
          rw [← add_nsmul, Nat.sub_add_cancel hlt.le]
        exact add_right_cancel (hadd.trans (hij_eq.symm.trans (zero_add (i • a)).symm))
      · refine ⟨i - j, by omega, ?_⟩
        have hadd : (i - j) • a + j • a = i • a := by
          rw [← add_nsmul, Nat.sub_add_cancel hgt.le]
        exact add_right_cancel (hadd.trans (hij_eq.trans (zero_add (j • a)).symm))
    obtain ⟨n, hn_pos, hn_eq⟩ := hex_order
    have hn2 : 2 ≤ n := by
      by_contra hlt2
      have hn1 : n = 1 := by omega
      rw [hn1, one_nsmul] at hn_eq
      exact ha0 hn_eq
    have hmem : (n - 1) • a ∈ S := hnsmul_mem (n - 1) (by omega)
    have hneg_eq : (n - 1) • a = -a := by
      apply eq_neg_of_add_eq_zero_left
      calc (n - 1) • a + a = ((n - 1) + 1) • a := (succ_nsmul a (n - 1)).symm
        _ = n • a := by congr 1; omega
        _ = 0 := hn_eq
    rwa [← hneg_eq]

/-- Shear automorphism `(c, x) ↦ (c, x - c • y)` on `ZMod p × W` preserving first coordinates. -/
private def shearLinearEquiv (p : ℕ) {W : Type*} [AddCommGroup W] [Module (ZMod p) W] (y : W) :
    (ZMod p × W) ≃ₗ[ZMod p] (ZMod p × W) where
  toFun cx := (cx.1, cx.2 - cx.1 • y)
  invFun cx := (cx.1, cx.2 + cx.1 • y)
  left_inv := fun ⟨c, x⟩ ↦ by simp [sub_add_cancel]
  right_inv := fun ⟨c, x⟩ ↦ by simp [add_sub_cancel_right]
  map_add' := fun ⟨c₁, x₁⟩ ⟨c₂, x₂⟩ ↦ by ext <;> [rfl; (dsimp; rw [add_smul]; abel)]
  map_smul' := fun r ⟨c, x⟩ ↦ by ext <;> [rfl; (dsimp; rw [smul_sub, mul_smul])]

/-- Decomposing `A'.ncard` into slices over `ZMod.iccSet p a b` when `b < p` and `1 ≤ n`. -/
private lemma ncard_eq_sum_icc_slices {p n a b : ℕ} [NeZero p] (hb : b < p) (hn : 1 ≤ n)
    {A' : Set (Fin n → ZMod p)} (hsupp : ∀ x ∈ A', x ⟨0, hn⟩ ∈ ZMod.iccSet p a b) :
    A'.ncard = ∑ k ∈ Finset.Icc a b,
      {y : Fin (n - 1) → ZMod p |
        (ZMod.headTailLinearEquiv p hn).symm ((k : ZMod p), y) ∈ A'}.ncard := by
  classical
  let ht := ZMod.headTailLinearEquiv p hn
  let S : ZMod p → Set (Fin (n - 1) → ZMod p) := fun c ↦ {y | ht.symm (c, y) ∈ A'}
  have hinj_cast : Set.InjOn (Nat.cast : ℕ → ZMod p) (Finset.Icc a b) := by
    intro u hu v hv huv
    rw [Finset.coe_Icc, Set.mem_Icc] at hu hv
    have hval := congrArg ZMod.val huv
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  have hbij : (ht '' A').toFinset =
      ((Finset.Icc a b).image (Nat.cast : ℕ → ZMod p)).biUnion
        (fun c ↦ ({c} : Finset (ZMod p)) ×ˢ (S c).toFinset) := by
    ext ⟨c, y⟩
    simp only [mem_toFinset, mem_image, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc,
      Finset.mem_product, Finset.mem_singleton]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun ⟨_, ⟨_, _, _⟩, rfl, hyS⟩ ↦
      ⟨ht.symm (c, y), hyS, ht.apply_symm_apply (c, y)⟩⟩
    have hc : x ⟨0, hn⟩ = c := congrArg Prod.fst hxy
    obtain ⟨k, ⟨hk1, hk2⟩, hkc⟩ := ZMod.mem_iccSet_iff.mp (hc ▸ hsupp x hx)
    have hsymm : ht.symm (c, y) ∈ A' := by rw [← hxy, ht.symm_apply_apply]; exact hx
    exact ⟨c, ⟨k, ⟨hk1, hk2⟩, hkc⟩, rfl, hsymm⟩
  have hdisj_bi : (((Finset.Icc a b).image (Nat.cast : ℕ → ZMod p) :
      Finset (ZMod p)) : Set (ZMod p)).PairwiseDisjoint
      (fun c ↦ ({c} : Finset (ZMod p)) ×ˢ (S c).toFinset) := by
    intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun ⟨c, y⟩ h₁ h₂ ↦ hne ?_
    exact (Finset.mem_singleton.mp (Finset.mem_product.mp h₁).1).symm.trans
      (Finset.mem_singleton.mp (Finset.mem_product.mp h₂).1)
  calc A'.ncard = (ht '' A').ncard := (ncard_image_of_injective A' ht.injective).symm
    _ = #(ht '' A').toFinset := ncard_eq_toFinset_card' _
    _ = ∑ c ∈ (Finset.Icc a b).image (Nat.cast : ℕ → ZMod p),
          #(({c} : Finset (ZMod p)) ×ˢ (S c).toFinset) := by
        rw [hbij, Finset.card_biUnion hdisj_bi]
    _ = ∑ k ∈ Finset.Icc a b,
          #(({(k : ZMod p)} : Finset (ZMod p)) ×ˢ (S (k : ZMod p)).toFinset) :=
        Finset.sum_image hinj_cast
    _ = ∑ k ∈ Finset.Icc a b, (S (k : ZMod p)).ncard := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.card_product, Finset.card_singleton, one_mul, ← ncard_eq_toFinset_card']

/-- Splitting a sum over `Finset.Icc (2 * m - 1) (4 * m - 1)` (`2 ≤ m`) into its four boundary
terms and the interior `Finset.Icc (2 * m + 1) (4 * m - 3)`. -/
private lemma sum_Icc_two_mul_sub_one_four_mul_sub_one {m : ℕ} (hm : 2 ≤ m) (f : ℕ → ℕ) :
    ∑ k ∈ Finset.Icc (2 * m - 1) (4 * m - 1), f k =
      (f (2 * m - 1) + f (4 * m - 2)) + (f (2 * m) + f (4 * m - 1)) +
        ∑ k ∈ Finset.Icc (2 * m + 1) (4 * m - 3), f k := by
  have h1 : Finset.Icc (2 * m - 1) (4 * m - 1) =
      insert (2 * m - 1) (Finset.Icc (2 * m) (4 * m - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h2 : Finset.Icc (2 * m) (4 * m - 1) =
      insert (2 * m) (Finset.Icc (2 * m + 1) (4 * m - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h3 : Finset.Icc (2 * m + 1) (4 * m - 1) =
      insert (4 * m - 1) (Finset.Icc (2 * m + 1) (4 * m - 2)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h4 : Finset.Icc (2 * m + 1) (4 * m - 2) =
      insert (4 * m - 2) (Finset.Icc (2 * m + 1) (4 * m - 3)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hm1 : 2 * m - 1 ∉ Finset.Icc (2 * m) (4 * m - 1) := by rw [Finset.mem_Icc]; omega
  have hm2 : 2 * m ∉ Finset.Icc (2 * m + 1) (4 * m - 1) := by rw [Finset.mem_Icc]; omega
  have hm3 : 4 * m - 1 ∉ Finset.Icc (2 * m + 1) (4 * m - 2) := by rw [Finset.mem_Icc]; omega
  have hm4 : 4 * m - 2 ∉ Finset.Icc (2 * m + 1) (4 * m - 3) := by rw [Finset.mem_Icc]; omega
  rw [h1, Finset.sum_insert hm1, h2, Finset.sum_insert hm2,
    h3, Finset.sum_insert hm3, h4, Finset.sum_insert hm4]
  ring

/-- Splitting `Fin (n - 1) → ZMod p` (`1 ≤ n`) along a submodule `K` into
`(Fin (ℓ - 1) → ZMod p) × (Fin (n - ℓ) → ZMod p)` so that `K` corresponds to `{0} × univ`. -/
private lemma exists_split_submodule_fin_zmod {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (K : Submodule (ZMod p) (Fin (n - 1) → ZMod p)) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ n ∧
      ∃ ψW : (Fin (n - 1) → ZMod p) ≃ₗ[ZMod p]
          (Fin (ℓ - 1) → ZMod p) × (Fin (n - ℓ) → ZMod p),
        ∀ w : Fin (n - 1) → ZMod p, w ∈ K ↔ (ψW w).1 = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨U, hKU⟩ := Submodule.exists_isCompl K
  have hUK : IsCompl U K := hKU.symm
  let d := Module.finrank (ZMod p) U
  have hdK : d + Module.finrank (ZMod p) K = n - 1 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq U K
    rw [hUK.sup_eq_top, hUK.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_fin_fun] at hsum
    exact hsum.symm
  let ℓ := d + 1
  have h1ℓ : 1 ≤ ℓ := by omega
  have hℓn : ℓ ≤ n := by omega
  have hk_eq : Module.finrank (ZMod p) K = n - ℓ := by omega
  let eU : U ≃ₗ[ZMod p] (Fin (ℓ - 1) → ZMod p) :=
    LinearEquiv.ofFinrankEq U (Fin (ℓ - 1) → ZMod p) (by simp [ℓ, d])
  let eK : K ≃ₗ[ZMod p] (Fin (n - ℓ) → ZMod p) :=
    LinearEquiv.ofFinrankEq K (Fin (n - ℓ) → ZMod p) (by simp [hk_eq])
  let ψW := (U.prodEquivOfIsCompl K hUK).symm.trans (eU.prodCongr eK)
  refine ⟨ℓ, h1ℓ, hℓn, ψW, fun w ↦ ?_⟩
  obtain ⟨⟨u, k⟩, rfl⟩ := (U.prodEquivOfIsCompl K hUK).surjective w
  have happ : ψW ((U.prodEquivOfIsCompl K hUK) (u, k)) = (eU u, eK k) := by simp [ψW]
  rw [happ]
  change (u : Fin (n - 1) → ZMod p) + (k : Fin (n - 1) → ZMod p) ∈ K ↔ eU u = 0
  rw [Submodule.add_mem_iff_left K k.2, map_eq_zero_iff eU eU.injective]
  refine ⟨fun huK ↦ Subtype.ext ?_, fun hu0 ↦ by rw [hu0]; exact K.zero_mem⟩
  have hmem_inf : (u : Fin (n - 1) → ZMod p) ∈ U ⊓ K := ⟨u.2, huK⟩
  rwa [hUK.inf_eq_bot, Submodule.mem_bot] at hmem_inf

/-- Structure of large $\mathrm{SF}_1(\mathbb{F}_p^n)$ subsets in the middle third (`p = 6 * m - 1`,
`2 ≤ m` form): if `p = 6 * m - 1` is prime with `2 ≤ m` and `1 ≤ n`, then every subset
`A ⊆ Fin n → ZMod p` belonging to `sumFreeHierarchy (Fin n → ZMod p) 1` with first coordinates in
`ZMod.iccSet p (2 * m - 1) (4 * m - 1)` and cardinality `(2 * m - 1) * p ^ (n - 1) ≤ A.ncard` is
structured. -/
theorem isStructured_of_mem_sumFreeHierarchy_one_of_forall_mem_iccSet_of_eq_six_mul_sub_one
    {p m n : ℕ} (hp : p.Prime) (hm : 2 ≤ m) (hp_eq : p = 6 * m - 1) (hn : 1 ≤ n)
    {A : Set (Fin n → ZMod p)} (hA_sf1 : A ∈ sumFreeHierarchy (Fin n → ZMod p) 1)
    (hA_supp : ∀ x ∈ A, x ⟨0, hn⟩ ∈ ZMod.iccSet p (2 * m - 1) (4 * m - 1))
    (hA_card : (2 * m - 1) * p ^ (n - 1) ≤ A.ncard) :
    Set.IsStructured A := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hmod : p % 3 = 2 := by omega
  have hm_div : (p + 1) / 6 = m := by omega
  obtain ⟨hA_sf, hA_not_sub⟩ := (mem_sumFreeHierarchy_one_fin_zmod_iff hp hmod hn).mp hA_sf1
  let ht := ZMod.headTailLinearEquiv p hn
  let W := Fin (n - 1) → ZMod p
  have hW_card : Nat.card W = p ^ (n - 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ZMod.card]
  let c_lo : ZMod p := ((2 * m - 1 : ℕ) : ZMod p)
  have hc_lo_ne : c_lo ≠ 0 := fun h0 ↦ by
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval; omega
  have hex_y₀ : ∃ y₀ : W, ht.symm (c_lo, y₀) ∈ A := by
    by_contra hno; push Not at hno; apply hA_not_sub
    refine IsAddAutSubiso.of_subset fun x hx ↦ ?_
    rw [ZMod.mem_middleCuboid_iff_of_one_le hn, show (p + 1) / 3 = 2 * m by omega,
      show (2 * p - 1) / 3 = 4 * m - 1 by omega]
    obtain ⟨k, ⟨hk1, hk2⟩, hkx⟩ := ZMod.mem_iccSet_iff.mp (hA_supp x hx)
    by_cases hk_lo : k = 2 * m - 1
    · exfalso
      have hx_c : (ht x).1 = c_lo := by change x ⟨0, hn⟩ = c_lo; rw [← hkx, hk_lo]
      have hpair : (c_lo, (ht x).2) = ht x := Prod.ext hx_c.symm rfl
      exact hno (ht x).2 (by rw [hpair, ht.symm_apply_apply]; exact hx)
    · exact ⟨k, ⟨by omega, hk2⟩, hkx⟩
  obtain ⟨y₀, hy₀⟩ := hex_y₀
  let sh : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin n → ZMod p) :=
    ht.trans ((shearLinearEquiv p (c_lo⁻¹ • y₀)).trans ht.symm)
  let A' : Set (Fin n → ZMod p) := sh '' A
  have hAA'_iso : Set.IsAddAutIso A A' := ⟨sh.toAddEquiv, rfl⟩
  suffices hA'_struct : Set.IsStructured A' from hAA'_iso.isStructured_iff.mpr hA'_struct
  have hA'_sf : A'.IsSumFree := sh.toAddEquiv.isSumFree_image_iff.mpr hA_sf
  have hA'_card : (2 * m - 1) * p ^ (n - 1) ≤ A'.ncard :=
    hA_card.trans_eq (ncard_image_of_injective A sh.injective).symm
  have hA'_supp : ∀ x ∈ A', x ⟨0, hn⟩ ∈ ZMod.iccSet p (2 * m - 1) (4 * m - 1) := by
    rintro _ ⟨x, hx, rfl⟩
    have h0_eq : (sh x) ⟨0, hn⟩ = x ⟨0, hn⟩ :=
      ZMod.headTailLinearEquiv_symm_apply_zero p hn ((shearLinearEquiv p (c_lo⁻¹ • y₀)) (ht x))
    exact h0_eq ▸ hA_supp x hx
  let S : ZMod p → Set W := fun c ↦ {y : W | ht.symm (c, y) ∈ A'}
  have h0_S_lo : (0 : W) ∈ S c_lo := by
    refine ⟨ht.symm (c_lo, y₀), hy₀, ?_⟩
    change ht.symm ((shearLinearEquiv p (c_lo⁻¹ • y₀)) (ht (ht.symm (c_lo, y₀)))) =
      ht.symm (c_lo, 0)
    rw [ht.apply_symm_apply]; congr 1
    change (c_lo, y₀ - c_lo • (c_lo⁻¹ • y₀)) = (c_lo, 0)
    rw [← mul_smul, mul_inv_cancel₀ hc_lo_ne, one_smul, sub_self]
  have hslice_disj : ∀ c₁ c₂ : ZMod p, Disjoint (S c₁ + S c₂) (S (c₁ + c₂)) := fun c₁ c₂ ↦
    disjoint_left.mpr fun _ hz12 hz3 ↦ by
      obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := mem_add.mp hz12
      have hsum : ht.symm (c₁, y₁) + ht.symm (c₂, y₂) = ht.symm (c₁ + c₂, y₁ + y₂) := by
        rw [← map_add ht.symm, Prod.mk_add_mk]
      exact hA'_sf hy₁ hy₂ (hsum ▸ hz3)
  have hslice_le : ∀ c : ZMod p, (S c).ncard ≤ p ^ (n - 1) := fun _ ↦
    (ncard_le_ncard (subset_univ _)).trans_eq (by rw [ncard_univ, hW_card])
  have hdisj_compl : ∀ X Y : Set W, Disjoint X Y →
      X.ncard + Y.ncard ≤ p ^ (n - 1) ∧ (X.ncard + Y.ncard = p ^ (n - 1) → Y = Xᶜ) := by
    intro X Y hXY
    refine ⟨?_, fun hsum ↦ ?_⟩
    · rw [← ncard_union_eq hXY]
      exact (ncard_le_ncard (subset_univ _)).trans_eq (by rw [ncard_univ, hW_card])
    · have hXc : Xᶜ.ncard = p ^ (n - 1) - X.ncard := by rw [ncard_compl, hW_card]
      exact eq_of_subset_of_ncard_le (disjoint_left.mp hXY.symm) (by omega)
  let c_2m : ZMod p := ((2 * m : ℕ) : ZMod p)
  let c_4m2 : ZMod p := ((4 * m - 2 : ℕ) : ZMod p)
  let c_4m1 : ZMod p := ((4 * m - 1 : ℕ) : ZMod p)
  have hadd_lo_lo : c_lo + c_lo = c_4m2 := by
    dsimp only [c_lo, c_4m2]; rw [← Nat.cast_add]; congr 1; omega
  have hadd_lo_2m : c_lo + c_2m = c_4m1 := by
    dsimp only [c_lo, c_2m, c_4m1]; rw [← Nat.cast_add]; congr 1; omega
  have hadd_4m1_4m1 : c_4m1 + c_4m1 = c_lo := by
    dsimp only [c_4m1, c_lo]
    rw [← Nat.cast_add, show (4 * m - 1) + (4 * m - 1) = p + (2 * m - 1) by omega,
      Nat.cast_add, ZMod.natCast_self, zero_add]
  have hsub_lo_lo : S c_lo ⊆ S c_lo + S c_lo := fun y hy ↦ ⟨y, hy, 0, h0_S_lo, add_zero y⟩
  have hsub_lo_2m : S c_2m ⊆ S c_lo + S c_2m := fun y hy ↦ ⟨0, h0_S_lo, y, hy, zero_add y⟩
  have hle_lo_lo : (S c_lo).ncard ≤ (S c_lo + S c_lo).ncard := ncard_le_ncard hsub_lo_lo
  have hle_lo_2m : (S c_2m).ncard ≤ (S c_lo + S c_2m).ncard := ncard_le_ncard hsub_lo_2m
  have hpair1 := hdisj_compl _ _ (hadd_lo_lo ▸ hslice_disj c_lo c_lo)
  have hpair2 := hdisj_compl _ _ (hadd_lo_2m ▸ hslice_disj c_lo c_2m)
  have hA'_sum : A'.ncard =
      ((S c_lo).ncard + (S c_4m2).ncard) + ((S c_2m).ncard + (S c_4m1).ncard) +
        ∑ k ∈ Finset.Icc (2 * m + 1) (4 * m - 3), (S (k : ZMod p)).ncard :=
    (ncard_eq_sum_icc_slices (by omega) hn hA'_supp).trans
      (sum_Icc_two_mul_sub_one_four_mul_sub_one hm fun k ↦ (S (k : ZMod p)).ncard)
  have hmid_sum_le :
      ∑ k ∈ Finset.Icc (2 * m + 1) (4 * m - 3), (S (k : ZMod p)).ncard ≤
        (2 * m - 3) * p ^ (n - 1) := by
    refine (Finset.sum_le_sum (s := Finset.Icc (2 * m + 1) (4 * m - 3))
      fun k _ ↦ hslice_le (k : ZMod p)).trans_eq ?_
    rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc]; congr 1; omega
  have htot_rhs :
      p ^ (n - 1) + p ^ (n - 1) + (2 * m - 3) * p ^ (n - 1) = (2 * m - 1) * p ^ (n - 1) := by
    calc p ^ (n - 1) + p ^ (n - 1) + (2 * m - 3) * p ^ (n - 1)
        = (2 + (2 * m - 3)) * p ^ (n - 1) := by ring
      _ = (2 * m - 1) * p ^ (n - 1) := by congr 1; omega
  have heq_all :
      (S c_lo + S c_lo).ncard = (S c_lo).ncard ∧
      (S c_lo + S c_lo).ncard + (S c_4m2).ncard = p ^ (n - 1) ∧
      (S c_lo + S c_2m).ncard = (S c_2m).ncard ∧
      (S c_lo + S c_2m).ncard + (S c_4m1).ncard = p ^ (n - 1) ∧
      ∑ k ∈ Finset.Icc (2 * m + 1) (4 * m - 3), (S (k : ZMod p)).ncard =
        (2 * m - 3) * p ^ (n - 1) := by
    rw [hA'_sum] at hA'_card; have := hpair1.1; have := hpair2.1; omega
  obtain ⟨heq_lo_d, heq_p1, heq_2m_d, heq_p2, heq_mid⟩ := heq_all
  have hS_mid_univ : ∀ k ∈ Finset.Icc (2 * m + 1) (4 * m - 3), S (k : ZMod p) = Set.univ := by
    intro k hk
    refine eq_of_subset_of_ncard_le (subset_univ _) ?_
    rw [ncard_univ, hW_card]
    by_contra hgt
    have hlt : (S (k : ZMod p)).ncard < p ^ (n - 1) := lt_of_le_of_ne (hslice_le _) (by omega)
    have hsum_lt :
        ∑ j ∈ Finset.Icc (2 * m + 1) (4 * m - 3), (S (j : ZMod p)).ncard <
          ∑ _ ∈ Finset.Icc (2 * m + 1) (4 * m - 3), p ^ (n - 1) :=
      Finset.sum_lt_sum (fun j _ ↦ hslice_le (j : ZMod p)) ⟨k, hk, hlt⟩
    rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc,
      show 4 * m - 3 + 1 - (2 * m + 1) = 2 * m - 3 by omega] at hsum_lt; omega
  obtain ⟨K_add, hK_coe⟩ :=
    exists_addSubgroup_coe_eq_of_zero_mem_of_ncard_add_le h0_S_lo heq_lo_d.le
  let K : Submodule (ZMod p) W := AddSubgroup.toZModSubmodule p K_add
  have hK_set : (K : Set W) = S c_lo := hK_coe
  have hK_add_self : S c_lo + S c_lo = S c_lo :=
    (eq_of_subset_of_ncard_le hsub_lo_lo heq_lo_d.le).symm
  have hK_add_2m : S c_lo + S c_2m = S c_2m :=
    (eq_of_subset_of_ncard_le hsub_lo_2m heq_2m_d.le).symm
  have hS_4m2 : S c_4m2 = (S c_lo)ᶜ := hK_add_self ▸ hpair1.2 heq_p1
  have hS_4m1 : S c_4m1 = (S c_2m)ᶜ := hK_add_2m ▸ hpair2.2 heq_p2
  obtain ⟨ℓ, h1ℓ, hℓn, ψW, hψW_mem_K_iff⟩ := exists_split_submodule_fin_zmod hp hn K
  let P : Set (Fin (ℓ - 1) → ZMod p) := {u | ψW.symm (u, 0) ∈ S c_4m1}
  have hS_2m_K_inv : ∀ k ∈ K, ∀ w : W, k + w ∈ S c_2m ↔ w ∈ S c_2m := fun k hk w ↦
    ⟨fun hkw ↦ neg_add_cancel_left k w ▸ hK_add_2m ▸ ⟨-k, hK_set ▸ K.neg_mem hk, k + w, hkw, rfl⟩,
      fun hw ↦ hK_add_2m ▸ ⟨k, hK_set ▸ hk, w, hw, rfl⟩⟩
  have hψW_mem_4m1_iff : ∀ w : W, w ∈ S c_4m1 ↔ (ψW w).1 ∈ P := fun w ↦ by
    let w₀ := ψW.symm ((ψW w).1, 0)
    have hw_diff : w - w₀ ∈ K := by
      rw [hψW_mem_K_iff, map_sub, ψW.apply_symm_apply]; exact sub_self (ψW w).1
    have hiff : (w - w₀) + w₀ ∈ S c_4m1 ↔ w₀ ∈ S c_4m1 := by
      rw [hS_4m1, mem_compl_iff, mem_compl_iff, hS_2m_K_inv (w - w₀) hw_diff w₀]
    rwa [sub_add_cancel] at hiff
  have h0_notMem_PP : (0 : Fin (ℓ - 1) → ZMod p) ∉ P + P := fun h0P ↦ by
    obtain ⟨u₁, hu₁, u₂, hu₂, hu_sum⟩ := mem_add.mp h0P
    have hw_sum : ψW.symm (u₁, 0) + ψW.symm (u₂, 0) = 0 := by
      rw [← map_add ψW.symm, Prod.mk_add_mk, hu_sum, add_zero, Prod.mk_zero_zero, map_zero]
    have h0_in_sum : (0 : W) ∈ S c_4m1 + S c_4m1 :=
      mem_add.mpr ⟨ψW.symm (u₁, 0), hu₁, ψW.symm (u₂, 0), hu₂, hw_sum⟩
    exact disjoint_left.mp (hadd_4m1_4m1 ▸ hslice_disj c_4m1 c_4m1) h0_in_sum h0_S_lo
  let assocEquiv :
      (ZMod p × ((Fin (ℓ - 1) → ZMod p) × (Fin (n - ℓ) → ZMod p))) ≃ₗ[ZMod p]
        ((ZMod p × (Fin (ℓ - 1) → ZMod p)) × (Fin (n - ℓ) → ZMod p)) :=
    { toFun := fun ⟨c, u, z⟩ ↦ ((c, u), z), invFun := fun ⟨⟨c, u⟩, z⟩ ↦ (c, (u, z)),
      left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let htℓ := ZMod.headTailLinearEquiv p h1ℓ
  let Φ : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin ℓ → ZMod p) × (Fin (n - ℓ) → ZMod p) :=
    ht.trans (((LinearEquiv.refl (ZMod p) (ZMod p)).prodCongr ψW).trans
      (assocEquiv.trans (htℓ.symm.prodCongr
        (LinearEquiv.refl (ZMod p) (Fin (n - ℓ) → ZMod p)))))
  rw [isStructured_iff_exists_prod_univ]
  refine ⟨ℓ, h1ℓ, hℓn, ZMod.canonicalVeryStructured p ℓ P,
    isVeryStructured_canonicalVeryStructured h1ℓ h0_notMem_PP, Φ, ?_⟩
  ext ⟨v, z⟩; simp only [mem_prod, mem_univ, and_true]
  let c := (htℓ v).1; let u := (htℓ v).2; let w := ψW.symm (u, z)
  have hmem_img : (v, z) ∈ Φ '' A' ↔ ht.symm (c, w) ∈ A' :=
    ⟨fun ⟨x, hx, hxe⟩ ↦ (Φ.symm_apply_apply x ▸ congrArg Φ.symm hxe) ▸ hx,
      fun hx ↦ ⟨ht.symm (c, w), hx, Φ.apply_symm_apply (v, z)⟩⟩
  rw [hmem_img]
  change w ∈ S c ↔ v ∈ ZMod.canonicalVeryStructured p ℓ P
  rw [ZMod.mem_canonicalVeryStructured_iff_of_one_le h1ℓ]; dsimp only; rw [hm_div]
  change w ∈ S c ↔
    (c = c_lo ∧ u = 0) ∨ (c = c_2m ∧ u ∉ P) ∨
      c ∈ ZMod.iccSet p (2 * m + 1) (4 * m - 3) ∨
      (c = c_4m2 ∧ u ≠ 0) ∨ (c = c_4m1 ∧ u ∈ P)
  have hψW_fst : (ψW w).1 = u := by dsimp [w]; rw [ψW.apply_symm_apply]
  have hw_lo : w ∈ S c_lo ↔ u = 0 := by rw [← hK_set, SetLike.mem_coe, hψW_mem_K_iff, hψW_fst]
  have hw_4m1 : w ∈ S c_4m1 ↔ u ∈ P := by rw [hψW_mem_4m1_iff, hψW_fst]
  have hw_2m : w ∈ S c_2m ↔ u ∉ P := by rw [← compl_compl (S c_2m), ← hS_4m1, mem_compl_iff, hw_4m1]
  have hw_4m2 : w ∈ S c_4m2 ↔ u ≠ 0 := by rw [hS_4m2, mem_compl_iff, hw_lo]
  constructor
  · intro hwS
    have hc_supp : c ∈ ZMod.iccSet p (2 * m - 1) (4 * m - 1) := by
      have h0_eq : (ht.symm (c, w)) ⟨0, hn⟩ = c := ZMod.headTailLinearEquiv_symm_apply_zero p hn _
      exact h0_eq ▸ hA'_supp _ hwS
    obtain ⟨k, ⟨hk1, hk2⟩, hkc⟩ := ZMod.mem_iccSet_iff.mp hc_supp
    by_cases hk_1 : k = 2 * m - 1
    · subst hk_1; have hce : c = c_lo := hkc.symm; rw [hce] at hwS
      exact Or.inl ⟨hce, hw_lo.mp hwS⟩
    · by_cases hk_2 : k = 2 * m
      · subst hk_2; have hce : c = c_2m := hkc.symm; rw [hce] at hwS
        exact Or.inr (Or.inl ⟨hce, hw_2m.mp hwS⟩)
      · by_cases hk_4 : k = 4 * m - 1
        · subst hk_4; have hce : c = c_4m1 := hkc.symm; rw [hce] at hwS
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hce, hw_4m1.mp hwS⟩)))
        · by_cases hk_3 : k = 4 * m - 2
          · subst hk_3; have hce : c = c_4m2 := hkc.symm; rw [hce] at hwS
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hce, hw_4m2.mp hwS⟩)))
          · exact Or.inr (Or.inr (Or.inl ⟨k, ⟨by omega, by omega⟩, hkc⟩))
  · rintro (⟨hce, hu0⟩ | ⟨hce, huP⟩ | hc_mid | ⟨hce, hu0⟩ | ⟨hce, huP⟩)
    · rw [hce]; exact hw_lo.mpr hu0
    · rw [hce]; exact hw_2m.mpr huP
    · obtain ⟨k, ⟨hk1, hk2⟩, hkc⟩ := ZMod.mem_iccSet_iff.mp hc_mid
      rw [← hkc, hS_mid_univ k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩)]; exact mem_univ w
    · rw [hce]; exact hw_4m2.mpr hu0
    · rw [hce]; exact hw_4m1.mpr huP

/-- Structure of large $\mathrm{SF}_1(\mathbb{F}_p^n)$ subsets in the middle third (`p ≥ 11`,
`p % 3 = 2` form): if `p ≥ 11` is prime with `p % 3 = 2` and `1 ≤ n`, then every subset
`A ⊆ Fin n → ZMod p` belonging to `sumFreeHierarchy (Fin n → ZMod p) 1` with first coordinates in
`ZMod.iccSet p ((p - 2) / 3) ((2 * p - 1) / 3)` and cardinality
`(p - 2) / 3 * p ^ (n - 1) ≤ A.ncard` is structured. -/
theorem isStructured_of_mem_sumFreeHierarchy_one_of_forall_mem_iccSet {p n : ℕ} (hp : p.Prime)
    (hp11 : 11 ≤ p) (hmod : p % 3 = 2) (hn : 1 ≤ n) {A : Set (Fin n → ZMod p)}
    (hA_sf1 : A ∈ sumFreeHierarchy (Fin n → ZMod p) 1)
    (hA_supp : ∀ x ∈ A, x ⟨0, hn⟩ ∈ ZMod.iccSet p ((p - 2) / 3) ((2 * p - 1) / 3))
    (hA_card : (p - 2) / 3 * p ^ (n - 1) ≤ A.ncard) :
    Set.IsStructured A := by
  obtain ⟨m, hm, hp_eq⟩ := Nat.exists_eq_six_mul_sub_one hp hp11 hmod
  have hlo : (p - 2) / 3 = 2 * m - 1 := by omega
  have hhi : (2 * p - 1) / 3 = 4 * m - 1 := by omega
  rw [hlo, hhi] at hA_supp
  rw [hlo] at hA_card
  exact isStructured_of_mem_sumFreeHierarchy_one_of_forall_mem_iccSet_of_eq_six_mul_sub_one hp hm
    hp_eq hn hA_sf1 hA_supp hA_card

end Set

end Papers.arxiv_2408_11232

end
