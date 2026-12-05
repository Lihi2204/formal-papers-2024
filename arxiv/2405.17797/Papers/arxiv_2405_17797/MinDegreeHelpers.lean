module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dania Mezher, Moussa Daamouch, "A note on
   the second neighborhood problem for $k$-anti-transitive and $m$-free digraphs",
   arXiv:2405.17797, https://arxiv.org/abs/2405.17797. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_17797.RequisiteResults

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Neighborhood and Degree-Sum Helpers for the Minimum Out-Degree Bound

This module develops auxiliary neighborhood partitions, double-counting identities, and local
second-neighborhood expansion bounds used in `MinDegreeBound.lean` to prove the Kaneko–Locke
minimum out-degree `≤ 6` theorem (`hasSeymourVertex_of_minOutDegree_le_six`).

## Main declarations

All declarations in this module are internal (`public` within `Papers.arxiv_2405_17797`)
supporting `hasSeymourVertex_of_minOutDegree_le_six`:

- `secondLayerIn`, `toFinsetUniv`, `inDegreeFrom`
- `two_mul_sum_outDegreeIn_le`, `sum_outDegreeIn_compl_le_mul`,
  `sum_outDegreeIn_eq_sum_inDegreeFrom`
- `exists_min_outDegreeIn`, `exists_adj_R2_bound`
- `extOutSet`, `unionExtOutSet`, `secondLayerX`, `reachBackR`
- `master_bound_R`, `master_bound_y_in_ext`
-/

public section

open Digraph Finset Function

namespace Papers.arxiv_2405_17797

section MinDegreeBaseHelpers

variable {V : Type*}

/-- The second-layer subset `R₂(r)` inside `R` from `r`: vertices `r' ∈ R \ ({r} ∪ N^+_R(r))`
reachable in two steps `r → r'' → r'` inside `R`. -/
def secondLayerIn (D : Digraph V) (R : Set V) (r : V) : Set V :=
  {r' ∈ R | r' ≠ r ∧ ¬ D.Adj r r' ∧ ∃ r'' ∈ outNeighborIn D R r, D.Adj r'' r'}

@[simp] lemma mem_secondLayerIn_iff {D : Digraph V} {R : Set V} {r r' : V} :
    r' ∈ secondLayerIn D R r ↔
      r' ∈ R ∧ r' ≠ r ∧ ¬ D.Adj r r' ∧ ∃ r'' ∈ outNeighborIn D R r, D.Adj r'' r' := .rfl

lemma secondLayerIn_subset_R {D : Digraph V} {R : Set V} {r : V} :
    secondLayerIn D R r ⊆ R := fun _ h ↦ h.1

lemma not_mem_secondLayerIn_self {D : Digraph V} {R : Set V} {r : V} :
    r ∉ secondLayerIn D R r := fun h ↦ h.2.1 rfl

lemma secondLayerIn_subset_secondOutNeighborSet {D : Digraph V} (hD : D.IsOriented)
    {R : Set V} {r : V} :
    secondLayerIn D R r ⊆ secondOutNeighborSet D r := by
  intro r' ⟨_, _, hnot, r'', hr'', hr''r'⟩
  exact (mem_secondOutNeighborSet_iff_of_isOriented hD).mpr ⟨⟨r'', hr''.1, hr''r'⟩, hnot⟩

lemma secondLayerIn_disjoint_outNeighborIn {D : Digraph V} {R : Set V} {r : V} :
    Disjoint (secondLayerIn D R r) (outNeighborIn D R r) := by
  rw [Set.disjoint_left]
  intro r' hr'2 hr'1
  exact hr'2.2.2.1 hr'1.1

lemma outNeighborIn_diff_subset_secondLayerIn {D : Digraph V} (hD : D.IsOriented)
    {R : Set V} {r r₁ : V} (hr₁ : r₁ ∈ outNeighborIn D R r) :
    outNeighborIn D R r₁ \ outNeighborIn D R r ⊆ secondLayerIn D R r := by
  intro r' ⟨⟨hr₁r', hr'R⟩, hnot⟩
  refine ⟨hr'R, ?_, fun hrr' ↦ hnot ⟨hrr', hr'R⟩, r₁, hr₁, hr₁r'⟩
  rintro rfl
  exact hD hr₁.1 hr₁r'

lemma secondLayerIn_eq_of_outNeighborIn_singleton {D : Digraph V} (hD : D.IsOriented)
    {R : Set V} {r r₁ : V} (hr₁ : outNeighborIn D R r = {r₁}) :
    secondLayerIn D R r = outNeighborIn D R r₁ := by
  have hr₁_mem : r₁ ∈ outNeighborIn D R r := hr₁ ▸ Set.mem_singleton r₁
  ext w
  simp only [mem_secondLayerIn_iff, mem_outNeighborIn_iff]
  refine ⟨fun ⟨hwR, _, _, r'', hr'', hr''w⟩ ↦ ?_, fun ⟨hr₁w, hwR⟩ ↦ ?_⟩
  · have hEq : r'' = r₁ := Set.mem_singleton_iff.mp (hr₁ ▸ hr'')
    exact ⟨hEq ▸ hr''w, hwR⟩
  · refine ⟨hwR, ?_, ?_, r₁, hr₁_mem, hr₁w⟩
    · rintro rfl
      exact hD hr₁_mem.1 hr₁w
    · intro hrrw
      have hw_eq : w = r₁ := Set.mem_singleton_iff.mp (hr₁ ▸ ⟨hrrw, hwR⟩)
      exact hD.isLoopless.not_adj_self r₁ (hw_eq ▸ hr₁w)

/-- Classical `Finset` conversion of a `Set V` on a `Fintype V`. -/
noncomputable def toFinsetUniv [Fintype V] (S : Set V) : Finset V := by
  classical exact Finset.univ.filter (· ∈ S)

@[simp] lemma mem_toFinsetUniv [Fintype V] {S : Set V} {x : V} :
    x ∈ toFinsetUniv S ↔ x ∈ S := by
  classical simp [toFinsetUniv]

lemma coe_toFinsetUniv [Fintype V] (S : Set V) :
    ((toFinsetUniv S : Finset V) : Set V) = S := by
  ext x; exact mem_toFinsetUniv

lemma card_toFinsetUniv [Fintype V] (S : Set V) :
    #(toFinsetUniv S) = S.ncard := by
  rw [← Set.ncard_coe_finset, coe_toFinsetUniv]

/-- The restricted in-neighborhood `{u ∈ A | D.Adj u w}` of `w` from `A : Set V`. -/
def inNeighborFrom (D : Digraph V) (A : Set V) (w : V) : Set V :=
  {u ∈ A | D.Adj u w}

@[simp] lemma mem_inNeighborFrom_iff {D : Digraph V} {A : Set V} {w u : V} :
    u ∈ inNeighborFrom D A w ↔ u ∈ A ∧ D.Adj u w := .rfl

/-- The restricted in-degree `d^-_A(w) = |{u ∈ A | D.Adj u w}|` of `w` from `A : Set V`. -/
noncomputable def inDegreeFrom (D : Digraph V) (A : Set V) (w : V) : ℕ :=
  (inNeighborFrom D A w).ncard

lemma inDegreeFrom_def (D : Digraph V) (A : Set V) (w : V) :
    inDegreeFrom D A w = (inNeighborFrom D A w).ncard := by rfl

lemma outDegreeIn_add_inDegreeFrom_le [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    (A : Set V) (w : V) :
    outDegreeIn D A w + inDegreeFrom D A w ≤ A.ncard := by
  have hdisj : Disjoint (outNeighborIn D A w) (inNeighborFrom D A w) := by
    rw [Set.disjoint_left]
    intro u hu1 hu2
    exact hD hu1.1 hu2.2
  have hsub : outNeighborIn D A w ∪ inNeighborFrom D A w ⊆ A := by
    rintro u (hu | hu)
    exacts [hu.2, hu.1]
  have hle := Set.ncard_le_ncard hsub (Set.toFinite A)
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), ← outDegreeIn_def,
    ← inDegreeFrom_def] at hle
  exact hle

lemma outDegreeIn_add_inDegreeFrom_eq_of_tournament [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    {A : Set V} (htourn : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → D.Adj x y ∨ D.Adj y x) {w : V} (hw : w ∈ A) :
    outDegreeIn D A w + inDegreeFrom D A w + 1 = A.ncard := by
  have hdisj : Disjoint (outNeighborIn D A w) (inNeighborFrom D A w) := by
    rw [Set.disjoint_left]
    intro u hu1 hu2
    exact hD hu1.1 hu2.2
  have heq : outNeighborIn D A w ∪ inNeighborFrom D A w = A \ {w} := by
    ext u
    simp only [Set.mem_union, mem_outNeighborIn_iff, mem_inNeighborFrom_iff,
      Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨?_, fun ⟨huA, huw⟩ ↦ ?_⟩
    · rintro (⟨hwu, huA⟩ | ⟨huA, huw⟩)
      · exact ⟨huA, (hD.isLoopless.ne_of_adj hwu).symm⟩
      · exact ⟨huA, hD.isLoopless.ne_of_adj huw⟩
    · rcases htourn w hw u huA (Ne.symm huw) with hwu | huw'
      · exact .inl ⟨hwu, huA⟩
      · exact .inr ⟨huA, huw'⟩
  have h1 : (outNeighborIn D A w ∪ inNeighborFrom D A w).ncard = (A \ {w}).ncard := by rw [heq]
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), ← outDegreeIn_def,
    ← inDegreeFrom_def] at h1
  have h2 := Set.ncard_inter_add_ncard_sdiff_eq_ncard A {w} (Set.toFinite A)
  have h3 : A ∩ {w} = {w} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hw)
  rw [h3, Set.ncard_singleton] at h2
  omega

lemma sum_outDegreeIn_eq_arcCountBetween [Fintype V] (D : Digraph V) (A B : Set V) :
    ∑ u ∈ toFinsetUniv A, outDegreeIn D B u =
      D.arcCountBetween (toFinsetUniv A) (toFinsetUniv B) := by
  rw [D.arcCountBetween_eq_sum_outNeighbor]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [outDegreeIn_def, outNeighborIn_def, coe_toFinsetUniv]

lemma sum_outDegreeIn_eq_sum_inDegreeFrom [Fintype V] (D : Digraph V) (A B : Set V) :
    ∑ u ∈ toFinsetUniv A, outDegreeIn D B u = ∑ w ∈ toFinsetUniv B, inDegreeFrom D A w := by
  classical
  have h1 : ∀ u, outDegreeIn D B u = ∑ w ∈ toFinsetUniv B, if D.Adj u w then 1 else 0 := by
    intro u
    rw [outDegreeIn_def, ← card_toFinsetUniv, Finset.sum_boole]
    simp only [Nat.cast_id]
    congr 1
    ext w
    simp [outNeighborIn_def, and_comm]
  have h2 : ∀ w, inDegreeFrom D A w = ∑ u ∈ toFinsetUniv A, if D.Adj u w then 1 else 0 := by
    intro w
    rw [inDegreeFrom_def, ← card_toFinsetUniv, Finset.sum_boole]
    simp only [Nat.cast_id]
    congr 1
    ext u
    simp
  simp_rw [h1, h2]
  exact Finset.sum_comm

lemma two_mul_sum_outDegreeIn_le [Fintype V] {D : Digraph V} (hD : D.IsOriented) (S : Set V) :
    2 * ∑ u ∈ toFinsetUniv S, outDegreeIn D S u ≤ S.ncard * (S.ncard - 1) := by
  rw [sum_outDegreeIn_eq_arcCountBetween, ← card_toFinsetUniv]
  exact D.two_mul_arcCountBetween_self_le hD (toFinsetUniv S)

lemma tournament_of_two_mul_sum_outDegreeIn_eq [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    {S : Set V} (heq : 2 * ∑ u ∈ toFinsetUniv S, outDegreeIn D S u = S.ncard * (S.ncard - 1)) :
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → D.Adj x y ∨ D.Adj y x := by
  classical
  intro x hx y hy hxy
  by_contra hnone
  push Not at hnone
  let F := toFinsetUniv S
  have hxF : x ∈ F := mem_toFinsetUniv.mpr hx
  have hyF : y ∈ F := mem_toFinsetUniv.mpr hy
  have hsum_in_out : ∑ u ∈ F, (outDegreeIn D S u + inDegreeFrom D S u) =
      2 * ∑ u ∈ F, outDegreeIn D S u := by
    rw [Finset.sum_add_distrib, ← sum_outDegreeIn_eq_sum_inDegreeFrom, two_mul]
  have hle_each : ∀ u ∈ F, outDegreeIn D S u + inDegreeFrom D S u ≤ S.ncard - 1 := by
    intro u huF
    have huS : u ∈ S := mem_toFinsetUniv.mp huF
    have hdisj : Disjoint (outNeighborIn D S u) (inNeighborFrom D S u) :=
      Set.disjoint_left.mpr fun w hw1 hw2 ↦ hD hw1.1 hw2.2
    have hsub : outNeighborIn D S u ∪ inNeighborFrom D S u ⊆ S \ {u} := by
      rintro w (⟨huw, hwS⟩ | ⟨hwS, hwu⟩)
      · exact ⟨hwS, (hD.isLoopless.ne_of_adj huw).symm⟩
      · exact ⟨hwS, hD.isLoopless.ne_of_adj hwu⟩
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), ← outDegreeIn_def,
      ← inDegreeFrom_def] at h1
    have h2 := Set.ncard_inter_add_ncard_sdiff_eq_ncard S {u} (Set.toFinite S)
    have h3 : S ∩ {u} = {u} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr huS)
    rw [h3, Set.ncard_singleton] at h2
    omega
  have hlt_x : outDegreeIn D S x + inDegreeFrom D S x < S.ncard - 1 := by
    have hdisj : Disjoint (outNeighborIn D S x) (inNeighborFrom D S x) :=
      Set.disjoint_left.mpr fun w hw1 hw2 ↦ hD hw1.1 hw2.2
    have hsub : insert y (outNeighborIn D S x ∪ inNeighborFrom D S x) ⊆ S \ {x} := by
      intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl | (⟨hxw, hwS⟩ | ⟨hwS, hwx⟩)
      · exact ⟨hy, hxy.symm⟩
      · exact ⟨hwS, (hD.isLoopless.ne_of_adj hxw).symm⟩
      · exact ⟨hwS, hD.isLoopless.ne_of_adj hwx⟩
    have hnot : y ∉ outNeighborIn D S x ∪ inNeighborFrom D S x := by
      rintro (⟨hxy', _⟩ | ⟨_, hyx'⟩)
      · exact hnone.1 hxy'
      · exact hnone.2 hyx'
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_insert_of_notMem hnot (Set.toFinite _),
      Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), ← outDegreeIn_def,
      ← inDegreeFrom_def] at h1
    have h2 := Set.ncard_inter_add_ncard_sdiff_eq_ncard S {x} (Set.toFinite S)
    have h3 : S ∩ {x} = {x} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hx)
    rw [h3, Set.ncard_singleton] at h2
    omega
  have hsum_lt : ∑ u ∈ F, (outDegreeIn D S u + inDegreeFrom D S u) <
      ∑ _u ∈ F, (S.ncard - 1) :=
    Finset.sum_lt_sum hle_each ⟨x, hxF, hlt_x⟩
  rw [Finset.sum_const, smul_eq_mul, card_toFinsetUniv, hsum_in_out, heq] at hsum_lt
  exact lt_irrefl _ hsum_lt

lemma sum_outDegreeIn_compl_le_mul [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    (A B : Set V) :
    (∑ u ∈ toFinsetUniv A, outDegreeIn D B u) +
      (∑ z ∈ toFinsetUniv B, outDegreeIn D A z) ≤ A.ncard * B.ncard := by
  rw [sum_outDegreeIn_eq_arcCountBetween, sum_outDegreeIn_eq_arcCountBetween,
    ← card_toFinsetUniv A, ← card_toFinsetUniv B]
  exact D.arcCountBetween_add_symm_le_mul hD (toFinsetUniv A) (toFinsetUniv B)

lemma exists_min_outDegreeIn [Fintype V] (D : Digraph V) {S : Set V} (hS : S.Nonempty) :
    ∃ u ∈ S, ∀ w ∈ S, outDegreeIn D S u ≤ outDegreeIn D S w := by
  classical
  let F : Finset V := Finset.univ.filter (· ∈ S)
  have hFne : F.Nonempty := by
    obtain ⟨x, hx⟩ := hS
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  obtain ⟨u, huF, hmin⟩ := Finset.exists_min_image F (fun x ↦ outDegreeIn D S x) hFne
  exact ⟨u, (Finset.mem_filter.mp huF).2,
    fun w hw ↦ hmin w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩)⟩

lemma exists_adj_R2_bound [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    {R : Set V} {r : V} (hpos : 1 ≤ outDegreeIn D R r) :
    ∃ r₁ ∈ outNeighborIn D R r,
      outDegreeIn D R r₁ ≤ (secondLayerIn D R r).ncard + (outDegreeIn D R r - 1) / 2 := by
  classical
  let N : Set V := outNeighborIn D R r
  have hNne : N.Nonempty := (Set.ncard_pos (Set.toFinite N)).mp (by rwa [← outDegreeIn_def])
  obtain ⟨r₁, hr₁N, hmin⟩ := exists_min_outDegreeIn D hNne
  have hsum := two_mul_sum_outDegreeIn_le hD N
  have hFcard : #(toFinsetUniv N) = N.ncard := card_toFinsetUniv N
  have hle_sum : N.ncard * outDegreeIn D N r₁ ≤ ∑ x ∈ toFinsetUniv N, outDegreeIn D N x := by
    rw [← hFcard, ← smul_eq_mul]
    exact Finset.card_nsmul_le_sum (toFinsetUniv N) _ _ fun x hx ↦
      hmin x (mem_toFinsetUniv.mp hx)
  have hNcard : N.ncard = outDegreeIn D R r := (outDegreeIn_def D R r).symm
  have hmin_bound : outDegreeIn D N r₁ ≤ (outDegreeIn D R r - 1) / 2 := by
    have hmul : 2 * (N.ncard * outDegreeIn D N r₁) ≤ N.ncard * (N.ncard - 1) :=
      (Nat.mul_le_mul_left 2 hle_sum).trans hsum
    rw [hNcard] at hmul
    have h2 : 2 * outDegreeIn D N r₁ ≤ outDegreeIn D R r - 1 := by
      have : outDegreeIn D R r * (2 * outDegreeIn D N r₁) ≤
          outDegreeIn D R r * (outDegreeIn D R r - 1) := by linarith
      exact Nat.le_of_mul_le_mul_left this hpos
    omega
  have hsub := outNeighborIn_diff_subset_secondLayerIn hD hr₁N
  have hle1 : (outNeighborIn D R r₁ \ N).ncard ≤ (secondLayerIn D R r).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  have hpart := Set.ncard_inter_add_ncard_sdiff_eq_ncard
    (outNeighborIn D R r₁) N (Set.toFinite _)
  have hinter : outNeighborIn D R r₁ ∩ N = outNeighborIn D N r₁ := by
    ext w; simp [N, outNeighborIn_def, Set.inter_assoc]
  rw [hinter, ← outDegreeIn_def, ← outDegreeIn_def] at hpart
  exact ⟨r₁, hr₁N, by omega⟩

lemma outDegreeIn_add_secondLayerIn_le_R [Fintype V] {D : Digraph V} {R : Set V}
    {r : V} (hr : r ∈ R) (hD : D.IsOriented) :
    outDegreeIn D R r + (secondLayerIn D R r).ncard + 1 ≤ R.ncard := by
  have hdisj := secondLayerIn_disjoint_outNeighborIn (D := D) (R := R) (r := r)
  have hsub : (secondLayerIn D R r ∪ outNeighborIn D R r) ⊆ R \ {r} := by
    intro w hw
    rcases hw with hw2 | hw1
    · exact ⟨hw2.1, hw2.2.1⟩
    · exact ⟨hw1.2, (hD.isLoopless.ne_of_adj hw1.1).symm⟩
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), ← outDegreeIn_def] at h1
  have h2 := Set.ncard_inter_add_ncard_sdiff_eq_ncard R {r} (Set.toFinite _)
  have h3 : R ∩ {r} = {r} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hr)
  rw [h3, Set.ncard_singleton] at h2
  omega

/-- External out-neighbors of `u` outside `R ∪ X`, where `R = N^+(v)` and `X = N^{++}(v)`. -/
def extOutSet (D : Digraph V) (v u : V) : Set V :=
  D.outNeighborSet u \ (D.outNeighborSet v ∪ D.secondOutNeighborSet v)

@[simp] lemma mem_extOutSet_iff {D : Digraph V} {v u y : V} :
    y ∈ extOutSet D v u ↔
      D.Adj u y ∧ y ∉ D.outNeighborSet v ∪ D.secondOutNeighborSet v := .rfl

/-- External out-degree `e(u) = |N^+(u) \ (R ∪ X)|`. -/
noncomputable def extOutDegree (D : Digraph V) (v u : V) : ℕ :=
  (extOutSet D v u).ncard

lemma extOutDegree_def (D : Digraph V) (v u : V) :
    extOutDegree D v u = (extOutSet D v u).ncard := by rfl

lemma outDegree_eq_sum_three [Fintype V] {D : Digraph V} (hD : D.IsOriented) (v u : V) :
    D.outDegree u = outDegreeIn D (D.outNeighborSet v) u +
      outDegreeIn D (D.secondOutNeighborSet v) u + extOutDegree D v u := by
  let R := D.outNeighborSet v
  let X := D.secondOutNeighborSet v
  have hdisjRX : Disjoint R X := (secondOutNeighborSet_disjoint_of_isOriented hD v).symm
  have hdisj12 : Disjoint (outNeighborIn D R u) (outNeighborIn D X u) :=
    Set.disjoint_left.mpr fun w hw1 hw2 ↦ Set.disjoint_left.mp hdisjRX hw1.2 hw2.2
  have hunion : outNeighborIn D R u ∪ outNeighborIn D X u = D.outNeighborSet u ∩ (R ∪ X) := by
    ext w; simp [outNeighborIn_def, Set.inter_union_distrib_left]
  have hpart := Set.ncard_inter_add_ncard_sdiff_eq_ncard
    (D.outNeighborSet u) (R ∪ X) (Set.toFinite _)
  rw [← hunion, Set.ncard_union_eq hdisj12 (Set.toFinite _) (Set.toFinite _),
    ← outDegreeIn_def, ← outDegreeIn_def, ← D.outDegree_def] at hpart
  dsimp only [R, X] at hpart
  have hpart' : outDegreeIn D (D.outNeighborSet v) u +
      outDegreeIn D (D.secondOutNeighborSet v) u + extOutDegree D v u = D.outDegree u := by
    rw [extOutDegree_def]; exact hpart
  omega

lemma outNeighborCompl_eq_outNeighborIn_X {D : Digraph V} (hD : D.IsOriented) {v r : V}
    (hr : r ∈ D.outNeighborSet v) :
    outNeighborCompl D (D.outNeighborSet v) r =
      outNeighborIn D (D.secondOutNeighborSet v) r := by
  ext w
  simp only [mem_outNeighborCompl_iff, mem_outNeighborIn_iff]
  refine ⟨fun h ↦ ⟨h.1, outNeighborCompl_subset_secondOutNeighborSet hD hr h⟩, fun ⟨hrw, hwX⟩ ↦ ?_⟩
  exact ⟨hrw, fun hwR ↦
    Set.disjoint_left.mp (secondOutNeighborSet_disjoint_of_isOriented hD v) hwX hwR⟩

lemma extOutDegree_eq_zero_of_mem_R {D : Digraph V} (hD : D.IsOriented) {v r : V}
    (hr : r ∈ D.outNeighborSet v) :
    extOutDegree D v r = 0 := by
  have hemp : extOutSet D v r = ∅ := by
    ext w
    simp only [mem_extOutSet_iff, Set.mem_union, Set.mem_empty_iff_false, iff_false, not_and]
    intro hrw hnot
    by_cases hwR : w ∈ D.outNeighborSet v
    · exact hnot (.inl hwR)
    · exact hnot (.inr (outNeighborCompl_subset_secondOutNeighborSet hD hr ⟨hrw, hwR⟩))
  rw [extOutDegree_def, hemp, Set.ncard_empty]

lemma outDegree_eq_R_add_X_of_mem_R [Fintype V] {D : Digraph V} (hD : D.IsOriented) {v r : V}
    (hr : r ∈ D.outNeighborSet v) :
    D.outDegree r = outDegreeIn D (D.outNeighborSet v) r +
      outDegreeIn D (D.secondOutNeighborSet v) r := by
  rw [outDegree_eq_sum_three hD v r, extOutDegree_eq_zero_of_mem_R hD hr, add_zero]

lemma inDegreeFrom_R_le_X_add_ext [Fintype V] {D : Digraph V} (hD : D.IsOriented) {v : V}
    (hv : D.outDegree v = D.minOutDegree) (z : V) :
    inDegreeFrom D (D.outNeighborSet v) z ≤
      outDegreeIn D (D.secondOutNeighborSet v) z + extOutDegree D v z := by
  have hRcard : (D.outNeighborSet v).ncard = D.minOutDegree := by rw [← D.outDegree_def, hv]
  have h1 := outDegreeIn_add_inDegreeFrom_le hD (D.outNeighborSet v) z
  have h2 := outDegree_eq_sum_three hD v z
  have h3 := D.minOutDegree_le z
  omega

/-- Union of external out-neighborhoods `⋃ z ∈ S, extOutSet D v z`. -/
def unionExtOutSet (D : Digraph V) (v : V) (S : Set V) : Set V :=
  {y | ∃ z ∈ S, y ∈ extOutSet D v z}

@[simp] lemma mem_unionExtOutSet_iff {D : Digraph V} {v : V} {S : Set V} {y : V} :
    y ∈ unionExtOutSet D v S ↔ ∃ z ∈ S, y ∈ extOutSet D v z := .rfl

/-- Second-layer vertices in `X \ N^+_X(r)` reachable from `r` via `N^+_R(r) ∪ N^+_X(r)`. -/
def secondLayerX (D : Digraph V) (v r : V) : Set V :=
  let R := D.outNeighborSet v
  let X := D.secondOutNeighborSet v
  {z ∈ X | ¬ D.Adj r z ∧ ∃ u ∈ outNeighborIn D R r ∪ outNeighborIn D X r, D.Adj u z}

@[simp] lemma mem_secondLayerX_iff {D : Digraph V} {v r z : V} :
    z ∈ secondLayerX D v r ↔
      z ∈ D.secondOutNeighborSet v ∧ ¬ D.Adj r z ∧
        ∃ u ∈ outNeighborIn D (D.outNeighborSet v) r ∪
          outNeighborIn D (D.secondOutNeighborSet v) r, D.Adj u z := .rfl

/-- Vertices in `R \ ({r} ∪ N^+_R(r) ∪ R₂(r))` reachable from `r` via `N^+_X(r)`. -/
def reachBackR (D : Digraph V) (v r : V) : Set V :=
  let R := D.outNeighborSet v
  let X := D.secondOutNeighborSet v
  {w ∈ R | w ≠ r ∧ ¬ D.Adj r w ∧ w ∉ secondLayerIn D R r ∧
    ∃ z ∈ outNeighborIn D X r, D.Adj z w}

@[simp] lemma mem_reachBackR_iff {D : Digraph V} {v r w : V} :
    w ∈ reachBackR D v r ↔
      w ∈ D.outNeighborSet v ∧ w ≠ r ∧ ¬ D.Adj r w ∧
        w ∉ secondLayerIn D (D.outNeighborSet v) r ∧
        ∃ z ∈ outNeighborIn D (D.secondOutNeighborSet v) r, D.Adj z w := .rfl

/-- Master decomposition bound for `r ∈ N^+(v)` when `¬ HasSeymourVertex D`: the four pairwise
disjoint second-neighborhood pieces `secondLayerIn`, `reachBackR`, `secondLayerX`, and
`unionExtOutSet` on `N^+_X(r)` satisfy
`|R₂(r)| + |R_reach(r)| + |X₂(r)| + |E_r(r)| + 1 ≤ d^+_R(r) + d^+_X(r)`. -/
lemma master_bound_R [Fintype V] {D : Digraph V} (hD : D.IsOriented) (hno : ¬ HasSeymourVertex D)
    {v r : V} (hr : r ∈ D.outNeighborSet v) :
    (secondLayerIn D (D.outNeighborSet v) r).ncard + (reachBackR D v r).ncard +
      (secondLayerX D v r).ncard +
      (unionExtOutSet D v (outNeighborIn D (D.secondOutNeighborSet v) r)).ncard + 1 ≤
      outDegreeIn D (D.outNeighborSet v) r + outDegreeIn D (D.secondOutNeighborSet v) r := by
  let R := D.outNeighborSet v
  let X := D.secondOutNeighborSet v
  let A₁ := secondLayerIn D R r
  let A₂ := reachBackR D v r
  let A₃ := secondLayerX D v r
  let A₄ := unionExtOutSet D v (outNeighborIn D X r)
  have hdisjRX : Disjoint R X := (secondOutNeighborSet_disjoint_of_isOriented hD v).symm
  have h1 : A₁ ⊆ D.secondOutNeighborSet r := secondLayerIn_subset_secondOutNeighborSet hD
  have h2 : A₂ ⊆ D.secondOutNeighborSet r := by
    intro w ⟨_, _, hnot, _, z, hz, hzw⟩
    exact (mem_secondOutNeighborSet_iff_of_isOriented hD).mpr ⟨⟨z, hz.1, hzw⟩, hnot⟩
  have h3 : A₃ ⊆ D.secondOutNeighborSet r := by
    rintro z ⟨_, hnot, u, (hu | hu), huz⟩
    · exact (mem_secondOutNeighborSet_iff_of_isOriented hD).mpr ⟨⟨u, hu.1, huz⟩, hnot⟩
    · exact (mem_secondOutNeighborSet_iff_of_isOriented hD).mpr ⟨⟨u, hu.1, huz⟩, hnot⟩
  have h4 : A₄ ⊆ D.secondOutNeighborSet r := by
    intro y ⟨z, hz, hyz, hy_not⟩
    refine (mem_secondOutNeighborSet_iff_of_isOriented hD).mpr ⟨⟨z, hz.1, hyz⟩, ?_⟩
    intro hry
    by_cases hyR : y ∈ R
    · exact hy_not (.inl hyR)
    · exact hy_not (.inr (outNeighborCompl_subset_secondOutNeighborSet hD hr ⟨hry, hyR⟩))
  have hd12 : Disjoint A₁ A₂ := Set.disjoint_left.mpr fun w hw1 hw2 ↦ hw2.2.2.2.1 hw1
  have hd12_3 : Disjoint (A₁ ∪ A₂) A₃ := by
    refine Set.disjoint_left.mpr fun w hw12 hw3 ↦ Set.disjoint_left.mp hdisjRX ?_ hw3.1
    rcases hw12 with hw1 | hw2
    exacts [hw1.1, hw2.1]
  have hd123_4 : Disjoint (A₁ ∪ A₂ ∪ A₃) A₄ := by
    refine Set.disjoint_left.mpr fun w hw123 ⟨_, _, _, hnot⟩ ↦ hnot ?_
    rcases hw123 with (hw1 | hw2) | hw3
    · exact .inl hw1.1
    · exact .inl hw2.1
    · exact .inr hw3.1
  have hsub : A₁ ∪ A₂ ∪ A₃ ∪ A₄ ⊆ D.secondOutNeighborSet r :=
    Set.union_subset (Set.union_subset (Set.union_subset h1 h2) h3) h4
  have hnc := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_union_eq hd123_4 (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq hd12_3 (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq hd12 (Set.toFinite _) (Set.toFinite _),
    ← D.secondOutDegree_def] at hnc
  have hr_not : ¬ D.IsSeymourVertex r := fun h ↦ hno ⟨r, h⟩
  rw [Digraph.isSeymourVertex_iff, outDegree_eq_R_add_X_of_mem_R hD hr] at hr_not
  dsimp only [A₁, A₂, A₃, A₄, R, X] at hnc hr_not ⊢
  omega

/-- Master second-neighborhood bound for `z ∈ X` and `y ∈ E_X` with `z → y`:
`|X₂'(z)| + (δ + d^-_X(y) - |X| - d^+_{E_X}(y)) + 1 ≤ 2 d^+_R(z) + d^+_X(z) + e(z)`. -/
lemma master_bound_y_in_ext [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    (hno : ¬ HasSeymourVertex D) {v z y : V} (hz : z ∈ D.secondOutNeighborSet v)
    (hzy : D.Adj z y) :
    (secondLayerIn D (D.secondOutNeighborSet v) z).ncard + D.minOutDegree +
      inDegreeFrom D (D.secondOutNeighborSet v) y + 1 ≤
      (D.secondOutNeighborSet v).ncard +
        outDegreeIn D (unionExtOutSet D v (D.secondOutNeighborSet v)) y +
        2 * outDegreeIn D (D.outNeighborSet v) z + outDegreeIn D (D.secondOutNeighborSet v) z +
        extOutDegree D v z := by
  let R := D.outNeighborSet v
  let X := D.secondOutNeighborSet v
  let EX := unionExtOutSet D v X
  have hdisjXEX : Disjoint X EX := by
    refine Set.disjoint_left.mpr fun w hwX ⟨_, _, _, hnot⟩ ↦ hnot (.inr hwX)
  let W : Set V := D.outNeighborSet y \ (X ∪ EX)
  have hy_part : D.outDegree y = outDegreeIn D X y + outDegreeIn D EX y + W.ncard := by
    have hd : Disjoint (outNeighborIn D X y) (outNeighborIn D EX y) :=
      Set.disjoint_left.mpr fun w hw1 hw2 ↦ Set.disjoint_left.mp hdisjXEX hw1.2 hw2.2
    have hun : outNeighborIn D X y ∪ outNeighborIn D EX y = D.outNeighborSet y ∩ (X ∪ EX) := by
      ext w; simp [outNeighborIn_def, Set.inter_union_distrib_left]
    have hp := Set.ncard_inter_add_ncard_sdiff_eq_ncard
      (D.outNeighborSet y) (X ∪ EX) (Set.toFinite _)
    rw [← hun, Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _),
      ← outDegreeIn_def, ← outDegreeIn_def, ← D.outDegree_def] at hp
    dsimp only [W]
    omega
  have hy_deg : D.minOutDegree ≤ D.outDegree y := D.minOutDegree_le y
  have hy_inX := outDegreeIn_add_inDegreeFrom_le hD X y
  let Q : Set V := W \ outNeighborIn D R z
  have hQ_sub : Q ⊆ D.secondOutNeighborSet z := by
    intro w ⟨⟨hyw, hw_not⟩, hw_notR⟩
    refine (mem_secondOutNeighborSet_iff_of_isOriented hD).mpr ⟨⟨y, hzy, hyw⟩, ?_⟩
    intro hzw
    by_cases hwR : w ∈ R
    · exact hw_notR ⟨hzw, hwR⟩
    · by_cases hwX : w ∈ X
      · exact hw_not (.inl hwX)
      · exact hw_not (.inr ⟨z, hz, hzw, fun hRX ↦ hRX.elim hwR hwX⟩)
  have hX2_sub : secondLayerIn D X z ⊆ D.secondOutNeighborSet z :=
    secondLayerIn_subset_secondOutNeighborSet hD
  have hdisj_X2_Q : Disjoint (secondLayerIn D X z) Q :=
    Set.disjoint_left.mpr fun w hw1 hw2 ↦ hw2.1.2 (.inl hw1.1)
  have hnc := Set.ncard_le_ncard (Set.union_subset hX2_sub hQ_sub) (Set.toFinite _)
  rw [Set.ncard_union_eq hdisj_X2_Q (Set.toFinite _) (Set.toFinite _),
    ← D.secondOutDegree_def] at hnc
  have hW_le : W.ncard ≤ Q.ncard + outDegreeIn D R z := by
    have hp := Set.ncard_inter_add_ncard_sdiff_eq_ncard W (outNeighborIn D R z) (Set.toFinite _)
    have hi : (W ∩ outNeighborIn D R z).ncard ≤ outDegreeIn D R z := by
      rw [outDegreeIn_def]
      exact Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
    dsimp only [Q]
    omega
  have hz_not : ¬ D.IsSeymourVertex z := fun h ↦ hno ⟨z, h⟩
  rw [Digraph.isSeymourVertex_iff, outDegree_eq_sum_three hD v z] at hz_not
  dsimp only [R, X, EX] at hy_part hy_inX hnc hW_le ⊢
  omega

end MinDegreeBaseHelpers

end Papers.arxiv_2405_17797
