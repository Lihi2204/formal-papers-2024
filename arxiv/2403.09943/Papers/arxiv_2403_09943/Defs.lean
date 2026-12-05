module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kada Williams, "The Width of a Ball in a
   Hypercube", arXiv:2403.09943, https://arxiv.org/abs/2403.09943v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Order.UpperLower.CompactPoset
public import PaperLib.Order.UpperLower.KlymPoset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Hypercube Sublayers, Balls, Spheres, and Height-Layer Structure

Core definitions and API for sublayers $X_{i,j}$, balls $B_r[p,q]$, and spheres $S_r[p,q]$ centered
at $[p]$ in $\mathcal{P}([p+q])$ (`Finset (Fin p ⊕ Fin q)`), together with coordinate-swap
duality, product-symmetric-group transitivity on sublayers, exact `Order.strictPointHeight` and
`Order.heightLayer` characterizations on `↥(ball p q r)`, and Conjecture 2
(`BallUniqueLargestAntichain`).

## Main declarations

- `Papers.arxiv_2403_09943.removedElems`, `Papers.arxiv_2403_09943.addedElems`,
  `Papers.arxiv_2403_09943.removedCount`, `Papers.arxiv_2403_09943.addedCount`,
  `Papers.arxiv_2403_09943.decompEquiv`: canonical decomposition of `Finset (Fin p ⊕ Fin q)`
  into removed elements from `Fin p` and added elements from `Fin q`.
- `Papers.arxiv_2403_09943.sublayer`, `Papers.arxiv_2403_09943.ball`,
  `Papers.arxiv_2403_09943.sphere`, `Papers.arxiv_2403_09943.card_sublayer`:
  sublayers $X_{i,j}$, balls $B_r[p,q]$, and spheres $S_r[p,q]$.
- `Papers.arxiv_2403_09943.permAct`, `Papers.arxiv_2403_09943.exists_permAct_eq`:
  `Equiv.Perm (Fin p) × Equiv.Perm (Fin q)` order automorphisms acting transitively on each
  sublayer.
- `Papers.arxiv_2403_09943.swapDual`, `Papers.arxiv_2403_09943.antichainWidth_ball_comm`,
  `Papers.arxiv_2403_09943.antichainWidth_sphere_comm`: complement-swap anti-automorphism
  exchanging `p` and `q`.
- `Papers.arxiv_2403_09943.strictPointHeight_ball_eq`,
  `Papers.arxiv_2403_09943.mem_heightLayer_ball_iff`: exact height and layer formulas in
  `↥(ball p q r)`.
- `Papers.arxiv_2403_09943.BallUniqueLargestAntichain`: formalization of Conjecture 2.

## Source correspondence

- `main.tex`:
  - Section 2 (`main.tex:50-51`): `sublayer` ($X_{i,j}$), `card_sublayer`.
  - Definition (`main.tex:85-88`): `ball` ($B_r[p,q]$).
  - Conjecture (`main.tex:90-92`): `BallUniqueLargestAntichain`.
  - Corollary (`main.tex:121`): `sphere` ($S_r[p,q]$).

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2403_09943

open Finset Order

/-! ### Decomposition into removed `Fin p` and added `Fin q` elements -/

section Decomposition

/-- Elements of `Fin p` omitted from `s : Finset (Fin p ⊕ Fin q)`. -/
def removedElems (p q : ℕ) (s : Finset (Fin p ⊕ Fin q)) : Finset (Fin p) :=
  Finset.univ.filter fun a : Fin p ↦ Sum.inl a ∉ s

/-- Elements of `Fin q` included in `s : Finset (Fin p ⊕ Fin q)`. -/
def addedElems (p q : ℕ) (s : Finset (Fin p ⊕ Fin q)) : Finset (Fin q) :=
  Finset.univ.filter fun b : Fin q ↦ Sum.inr b ∈ s

/-- Number of elements of `Fin p` removed from `[p]` to obtain `s`. -/
def removedCount (p q : ℕ) (s : Finset (Fin p ⊕ Fin q)) : ℕ :=
  (removedElems p q s).card

/-- Number of elements of `Fin q` added to `[p]` to obtain `s`. -/
def addedCount (p q : ℕ) (s : Finset (Fin p ⊕ Fin q)) : ℕ :=
  (addedElems p q s).card

/-- Definitional characterization of `removedElems`. -/
theorem removedElems_def (p q : ℕ) (s : Finset (Fin p ⊕ Fin q)) :
    removedElems p q s = Finset.univ.filter fun a : Fin p ↦ Sum.inl a ∉ s := by
  unfold removedElems; rfl

/-- Definitional characterization of `addedElems`. -/
theorem addedElems_def (p q : ℕ) (s : Finset (Fin p ⊕ Fin q)) :
    addedElems p q s = Finset.univ.filter fun b : Fin q ↦ Sum.inr b ∈ s := by
  unfold addedElems; rfl

/-- Definitional characterization of `removedCount`. -/
theorem removedCount_def (p q : ℕ) (s : Finset (Fin p ⊕ Fin q)) :
    removedCount p q s = (removedElems p q s).card := by
  unfold removedCount; rfl

/-- Definitional characterization of `addedCount`. -/
theorem addedCount_def (p q : ℕ) (s : Finset (Fin p ⊕ Fin q)) :
    addedCount p q s = (addedElems p q s).card := by
  unfold addedCount; rfl

@[simp, grind =] theorem mem_removedElems_iff {p q : ℕ} {s : Finset (Fin p ⊕ Fin q)}
    {a : Fin p} : a ∈ removedElems p q s ↔ Sum.inl a ∉ s := by
  simp [removedElems_def]

@[simp, grind =] theorem mem_addedElems_iff {p q : ℕ} {s : Finset (Fin p ⊕ Fin q)}
    {b : Fin q} : b ∈ addedElems p q s ↔ Sum.inr b ∈ s := by
  simp [addedElems_def]

/-- `removedCount p q s ≤ p`. -/
theorem removedCount_le (p q : ℕ) (s : Finset (Fin p ⊕ Fin q)) :
    removedCount p q s ≤ p := by
  simpa [removedCount_def] using (removedElems p q s).card_le_univ

/-- `addedCount p q s ≤ q`. -/
theorem addedCount_le (p q : ℕ) (s : Finset (Fin p ⊕ Fin q)) :
    addedCount p q s ≤ q := by
  simpa [addedCount_def] using (addedElems p q s).card_le_univ

/-- Explicit bijection `Finset (Fin p ⊕ Fin q) ≃ Finset (Fin p) × Finset (Fin q)` via
`(removedElems, addedElems)`. -/
def decompEquiv (p q : ℕ) : Finset (Fin p ⊕ Fin q) ≃ Finset (Fin p) × Finset (Fin q) where
  toFun s := (removedElems p q s, addedElems p q s)
  invFun ra :=
    ((Finset.univ \ ra.1).map ⟨Sum.inl, Sum.inl_injective⟩) ∪
      (ra.2.map ⟨Sum.inr, Sum.inr_injective⟩)
  left_inv s := by
    ext x
    rcases x with a | b <;> simp
  right_inv ra := by
    rcases ra with ⟨r, a⟩
    ext x
    · simp
    · simp

@[simp, grind =] theorem decompEquiv_apply (p q : ℕ) (s : Finset (Fin p ⊕ Fin q)) :
    decompEquiv p q s = (removedElems p q s, addedElems p q s) := by
  unfold decompEquiv; rfl

/-- Characterization of `s ⊆ t` via `removedElems` and `addedElems`. -/
theorem subset_iff_removed_added {p q : ℕ} {s t : Finset (Fin p ⊕ Fin q)} :
    s ⊆ t ↔ removedElems p q t ⊆ removedElems p q s ∧ addedElems p q s ⊆ addedElems p q t := by
  constructor
  · intro hst
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · simp only [mem_removedElems_iff] at ha ⊢
      exact fun h ↦ ha (hst h)
    · simp only [mem_addedElems_iff] at hb ⊢
      exact hst hb
  · rintro ⟨hr, ha⟩ x hx
    rcases x with a | b
    · by_contra hnt
      exact (mem_removedElems_iff.mp (hr (mem_removedElems_iff.mpr hnt))) hx
    · exact mem_addedElems_iff.mp (ha (mem_addedElems_iff.mpr hx))

/-- Characterization of `s ⊂ t` via `removedElems` and `addedElems`. -/
theorem ssubset_iff_removed_added {p q : ℕ} {s t : Finset (Fin p ⊕ Fin q)} :
    s ⊂ t ↔ (removedElems p q t ⊆ removedElems p q s ∧ addedElems p q s ⊆ addedElems p q t) ∧
      (removedElems p q t ⊂ removedElems p q s ∨ addedElems p q s ⊂ addedElems p q t) := by
  rw [ssubset_iff_subset_ne]
  constructor
  · rintro ⟨hst, hne⟩
    obtain ⟨hr, ha⟩ := subset_iff_removed_added.mp hst
    refine ⟨⟨hr, ha⟩, ?_⟩
    by_contra hnot
    push Not at hnot
    have hreq : removedElems p q t = removedElems p q s := by
      by_contra hne'
      exact hnot.1 (Finset.ssubset_iff_subset_ne.mpr ⟨hr, hne'⟩)
    have haeq : addedElems p q s = addedElems p q t := by
      by_contra hne'
      exact hnot.2 (Finset.ssubset_iff_subset_ne.mpr ⟨ha, hne'⟩)
    exact hne (subset_antisymm hst
      (subset_iff_removed_added.mpr ⟨hreq.symm.subset, haeq.symm.subset⟩))
  · rintro ⟨⟨hr, ha⟩, hlt⟩
    refine ⟨subset_iff_removed_added.mpr ⟨hr, ha⟩, fun heq ↦ ?_⟩
    subst heq
    rcases hlt with h | h <;> exact h.ne rfl

/-- Cardinality of `s : Finset (Fin p ⊕ Fin q)` equals `p - removedCount s + addedCount s`. -/
theorem card_eq_sub_add (p q : ℕ) (s : Finset (Fin p ⊕ Fin q)) :
    s.card = p - removedCount p q s + addedCount p q s := by
  let L := Finset.univ.filter (fun a : Fin p ↦ Sum.inl a ∈ s)
  have hpart : s = L.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      (addedElems p q s).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x
    rcases x with a | b <;> simp [L]
  have hdisj : Disjoint (L.map ⟨Sum.inl, Sum.inl_injective⟩)
      ((addedElems p q s).map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx1
    obtain ⟨_, _, h⟩ := Finset.mem_map.mp hx2
    cases h
  have hL : L.card + removedCount p q s = p := by
    rw [removedCount_def, removedElems_def]
    simpa [L] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin p)))
      (p := fun a ↦ Sum.inl a ∈ s)
  conv_lhs =>
    rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
      ← addedCount_def]
  omega

/-- Canonical order isomorphism between `Finset (Fin p ⊕ Fin q)` and `Finset (Fin (p + q))`. -/
def hypercubeOrderIso (p q : ℕ) : Finset (Fin p ⊕ Fin q) ≃o Finset (Fin (p + q)) where
  toEquiv := Equiv.finsetCongr finSumFinEquiv
  map_rel_iff' := by
    intro s t
    simp [Equiv.finsetCongr_apply, Finset.map_subset_map]

end Decomposition

/-! ### Sublayers, balls, and spheres -/

section SublayersAndBalls

/-- The sublayer $X_{i,j}$: subsets obtained by removing `i` elements of `Fin p` and adding `j`
elements of `Fin q`. -/
def sublayer (p q i j : ℕ) : Finset (Finset (Fin p ⊕ Fin q)) :=
  Finset.univ.filter fun s ↦ removedCount p q s = i ∧ addedCount p q s = j

/-- The ball $B_r[p, q]$ of radius `r` centered at `[p]` in `Finset (Fin p ⊕ Fin q)`. -/
def ball (p q r : ℕ) : Finset (Finset (Fin p ⊕ Fin q)) :=
  Finset.univ.filter fun s ↦ removedCount p q s + addedCount p q s ≤ r

/-- The sphere $S_r[p, q]$ of radius `r` centered at `[p]` in `Finset (Fin p ⊕ Fin q)`. -/
def sphere (p q r : ℕ) : Finset (Finset (Fin p ⊕ Fin q)) :=
  Finset.univ.filter fun s ↦ removedCount p q s + addedCount p q s = r

theorem sublayer_def (p q i j : ℕ) :
    sublayer p q i j =
      Finset.univ.filter fun s ↦ removedCount p q s = i ∧ addedCount p q s = j := by
  unfold sublayer; rfl

theorem ball_def (p q r : ℕ) :
    ball p q r = Finset.univ.filter fun s ↦ removedCount p q s + addedCount p q s ≤ r := by
  unfold ball; rfl

theorem sphere_def (p q r : ℕ) :
    sphere p q r = Finset.univ.filter fun s ↦ removedCount p q s + addedCount p q s = r := by
  unfold sphere; rfl

@[simp, grind =] theorem mem_sublayer_iff {p q i j : ℕ} {s : Finset (Fin p ⊕ Fin q)} :
    s ∈ sublayer p q i j ↔ removedCount p q s = i ∧ addedCount p q s = j := by
  simp [sublayer_def]

@[simp, grind =] theorem mem_ball_iff {p q r : ℕ} {s : Finset (Fin p ⊕ Fin q)} :
    s ∈ ball p q r ↔ removedCount p q s + addedCount p q s ≤ r := by
  simp [ball_def]

@[simp, grind =] theorem mem_sphere_iff {p q r : ℕ} {s : Finset (Fin p ⊕ Fin q)} :
    s ∈ sphere p q r ↔ removedCount p q s + addedCount p q s = r := by
  simp [sphere_def]

/-- Distinct index pairs give disjoint sublayers. -/
theorem disjoint_sublayer {p q i₁ j₁ i₂ j₂ : ℕ} (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    Disjoint (sublayer p q i₁ j₁) (sublayer p q i₂ j₂) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
    rw [mem_sublayer_iff] at h₁ h₂
    exact hne (Prod.ext (h₁.1.symm.trans h₂.1) (h₁.2.symm.trans h₂.2))

/-- Distinct radii give disjoint spheres. -/
theorem disjoint_sphere {p q r₁ r₂ : ℕ} (hne : r₁ ≠ r₂) :
    Disjoint (sphere p q r₁) (sphere p q r₂) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
    rw [mem_sphere_iff] at h₁ h₂
    exact hne (h₁.symm.trans h₂)

/-- Every sphere of radius `k ≤ r` is contained in `ball p q r`. -/
theorem sphere_subset_ball {p q k r : ℕ} (hkr : k ≤ r) : sphere p q k ⊆ ball p q r :=
  fun _ hs ↦ mem_ball_iff.mpr ((mem_sphere_iff.mp hs).le.trans hkr)

/-- `sublayer p q i j ⊆ ball p q r` when `i + j ≤ r`. -/
theorem sublayer_subset_ball {p q i j r : ℕ} (hij : i + j ≤ r) :
    sublayer p q i j ⊆ ball p q r :=
  fun _ hs ↦
    mem_ball_iff.mpr (by rw [(mem_sublayer_iff.mp hs).1, (mem_sublayer_iff.mp hs).2]; exact hij)

/-- `sublayer p q i j ⊆ sphere p q r` when `i + j = r`. -/
theorem sublayer_subset_sphere {p q i j r : ℕ} (hij : i + j = r) :
    sublayer p q i j ⊆ sphere p q r :=
  fun _ hs ↦
    mem_sphere_iff.mpr (by rw [(mem_sublayer_iff.mp hs).1, (mem_sublayer_iff.mp hs).2]; exact hij)

/-- The cardinality of $X_{i,j}$ is $\binom{p}{i} \binom{q}{j}$. -/
@[simp, grind =] theorem card_sublayer (p q i j : ℕ) :
    (sublayer p q i j).card = p.choose i * q.choose j := by
  let P := (Finset.univ : Finset (Fin p)).powersetCard i ×ˢ
    (Finset.univ : Finset (Fin q)).powersetCard j
  have hbij : (sublayer p q i j).card = P.card := by
    refine Finset.card_bij (fun s _ ↦ decompEquiv p q s) (fun s hs ↦ ?_)
      (fun _ _ _ _ h ↦ (decompEquiv p q).injective h) (fun x hx ↦ ?_)
    · rw [mem_sublayer_iff, removedCount_def, addedCount_def] at hs
      exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs.1⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs.2⟩⟩
    · refine ⟨(decompEquiv p q).symm x, mem_sublayer_iff.mpr ?_,
        (decompEquiv p q).apply_symm_apply x⟩
      obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
      have heq := (decompEquiv p q).apply_symm_apply x
      rw [decompEquiv_apply, Prod.ext_iff] at heq
      dsimp only at heq
      rw [removedCount_def, addedCount_def, heq.1, heq.2]
      exact ⟨(Finset.mem_powersetCard.mp hx1).2, (Finset.mem_powersetCard.mp hx2).2⟩
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]

/-- A sublayer `sublayer p q i j` is nonempty iff `i ≤ p ∧ j ≤ q`. -/
theorem sublayer_nonempty_iff {p q i j : ℕ} :
    (sublayer p q i j).Nonempty ↔ i ≤ p ∧ j ≤ q := by
  rw [← Finset.card_pos, card_sublayer, Nat.pos_iff_ne_zero, Nat.mul_ne_zero_iff,
    ← Nat.pos_iff_ne_zero, ← Nat.pos_iff_ne_zero]
  exact and_congr
    ⟨fun h ↦ by by_contra hlt; exact h.ne' (Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hlt)),
      Nat.choose_pos⟩
    ⟨fun h ↦ by by_contra hlt; exact h.ne' (Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hlt)),
      Nat.choose_pos⟩

/-- `ball p q r` is the union of `sphere p q k` for `k ≤ r`. -/
theorem ball_eq_biUnion_sphere (p q r : ℕ) :
    ball p q r = (Finset.range (r + 1)).biUnion (sphere p q) := by
  ext s
  simp only [mem_ball_iff, Finset.mem_biUnion, Finset.mem_range, mem_sphere_iff]
  exact ⟨fun h ↦ ⟨_, Nat.lt_succ_of_le h, rfl⟩, fun ⟨k, hk, heq⟩ ↦ heq ▸ Nat.lt_succ_iff.mp hk⟩

/-- `sphere p q r` is the union of `sublayer p q i (r - i)` for `i ≤ r`. -/
theorem sphere_eq_biUnion_sublayer (p q r : ℕ) :
    sphere p q r = (Finset.range (r + 1)).biUnion fun i ↦ sublayer p q i (r - i) := by
  ext s
  simp only [mem_sphere_iff, Finset.mem_biUnion, Finset.mem_range, mem_sublayer_iff]
  constructor
  · intro h
    refine ⟨removedCount p q s, Nat.lt_succ_of_le (by omega), rfl, by omega⟩
  · rintro ⟨i, _, hi, hj⟩
    omega

/-- `ball p q r` is always nonempty (`[p]` lies in `sublayer p q 0 0 ⊆ ball p q r`). -/
theorem ball_nonempty (p q r : ℕ) : (ball p q r).Nonempty := by
  let center : Finset (Fin p ⊕ Fin q) := (Finset.univ : Finset (Fin p)).map
    ⟨Sum.inl, Sum.inl_injective⟩
  refine ⟨center, mem_ball_iff.mpr ?_⟩
  have hr : removedCount p q center = 0 := by
    rw [removedCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro a ha
    simp [center] at ha
  have ha : addedCount p q center = 0 := by
    rw [addedCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro b hb
    simp [center] at hb
  rw [hr, ha]
  exact Nat.zero_le r

/-- `ball p q 0` is a singleton consisting of `[p]`. -/
theorem ball_zero_eq_singleton (p q : ℕ) :
    ball p q 0 = {(Finset.univ : Finset (Fin p)).map ⟨Sum.inl, Sum.inl_injective⟩} := by
  ext s
  simp only [mem_ball_iff, Nat.le_zero, Nat.add_eq_zero_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hr, ha⟩
    rw [removedCount_def, Finset.card_eq_zero] at hr
    rw [addedCount_def, Finset.card_eq_zero] at ha
    ext x
    rcases x with a | b
    · simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, Sum.inl.injEq,
        exists_eq_right, iff_true]
      by_contra hna
      have hmem : a ∈ removedElems p q s := mem_removedElems_iff.mpr hna
      rw [hr] at hmem
      exact Finset.notMem_empty a hmem
    · simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, reduceCtorEq,
        and_false, exists_false, iff_false]
      intro hb
      have hmem : b ∈ addedElems p q s := mem_addedElems_iff.mpr hb
      rw [ha] at hmem
      exact Finset.notMem_empty b hmem
  · rintro rfl
    constructor
    · rw [removedCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro a ha; simp at ha
    · rw [addedCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro b hb; simp at hb

/-- Inductive decomposition `ball p q (r + 1) = ball p q r ∪ sphere p q (r + 1)`. -/
theorem ball_succ_eq_union_sphere (p q r : ℕ) :
    ball p q (r + 1) = ball p q r ∪ sphere p q (r + 1) := by
  ext s
  simp only [mem_ball_iff, Finset.mem_union, mem_sphere_iff]
  omega

/-- Two-step decomposition:
`ball p q (r + 2) = ball p q r ∪ (sphere p q (r + 2) ∪ sphere p q (r + 1))`. -/
theorem ball_add_two_eq_union (p q r : ℕ) :
    ball p q (r + 2) = ball p q r ∪ (sphere p q (r + 2) ∪ sphere p q (r + 1)) := by
  ext s
  simp only [mem_ball_iff, Finset.mem_union, mem_sphere_iff]
  omega

end SublayersAndBalls

/-! ### Symmetry actions (`Perm (Fin p) × Perm (Fin q)`) and swap duality -/

section SymmetryAndDuality

/-- Order automorphism of `Finset (Fin p ⊕ Fin q)` induced by permuting `Fin p` and `Fin q`. -/
def permAct {p q : ℕ} (σ : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) :
    Finset (Fin p ⊕ Fin q) ≃o Finset (Fin p ⊕ Fin q) where
  toEquiv := Equiv.finsetCongr (Equiv.sumCongr σ.1 σ.2)
  map_rel_iff' := by
    intro s t
    simp [Equiv.finsetCongr_apply, Finset.map_subset_map]

@[grind =] theorem permAct_apply {p q : ℕ}
    (σ : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) (s : Finset (Fin p ⊕ Fin q)) :
    permAct σ s = s.map (Equiv.sumCongr σ.1 σ.2).toEmbedding := by
  unfold permAct; rfl

@[simp, grind =] theorem removedCount_permAct {p q : ℕ}
    (σ : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) (s : Finset (Fin p ⊕ Fin q)) :
    removedCount p q (permAct σ s) = removedCount p q s := by
  rw [removedCount_def, removedCount_def]
  refine Finset.card_bij (fun a _ ↦ σ.1.symm a) (fun a ha ↦ ?_)
    (fun _ _ _ _ h ↦ σ.1.symm.injective h) (fun a ha ↦ ?_)
  · simp only [mem_removedElems_iff, permAct_apply, Finset.mem_map, Equiv.toEmbedding_apply,
      Equiv.sumCongr_apply] at ha ⊢
    intro hmem
    exact ha ⟨Sum.inl (σ.1.symm a), hmem, by simp⟩
  · refine ⟨σ.1 a, ?_, by simp⟩
    simp only [mem_removedElems_iff, permAct_apply, Finset.mem_map, Equiv.toEmbedding_apply]
    rintro ⟨x, hx, hxeq⟩
    rcases x with a' | b'
    · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.inl.injEq] at hxeq
      rw [σ.1.injective hxeq] at hx
      exact (mem_removedElems_iff.mp ha) hx
    · simp at hxeq

@[simp, grind =] theorem addedCount_permAct {p q : ℕ}
    (σ : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) (s : Finset (Fin p ⊕ Fin q)) :
    addedCount p q (permAct σ s) = addedCount p q s := by
  rw [addedCount_def, addedCount_def]
  refine Finset.card_bij (fun b _ ↦ σ.2.symm b) (fun b hb ↦ ?_)
    (fun _ _ _ _ h ↦ σ.2.symm.injective h) (fun b hb ↦ ?_)
  · simp only [mem_addedElems_iff, permAct_apply, Finset.mem_map, Equiv.toEmbedding_apply] at hb ⊢
    obtain ⟨x, hx, hxeq⟩ := hb
    rcases x with a' | b'
    · simp at hxeq
    · simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.inr.injEq] at hxeq
      rw [← hxeq]
      simpa using hx
  · refine ⟨σ.2 b, ?_, by simp⟩
    simp only [mem_addedElems_iff, permAct_apply, Finset.mem_map, Equiv.toEmbedding_apply]
    exact ⟨Sum.inr b, mem_addedElems_iff.mp hb, rfl⟩

theorem permAct_mem_sublayer_iff {p q i j : ℕ}
    (σ : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) {s : Finset (Fin p ⊕ Fin q)} :
    permAct σ s ∈ sublayer p q i j ↔ s ∈ sublayer p q i j := by
  rw [mem_sublayer_iff, removedCount_permAct, addedCount_permAct, ← mem_sublayer_iff]

theorem permAct_mem_ball_iff {p q r : ℕ}
    (σ : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) {s : Finset (Fin p ⊕ Fin q)} :
    permAct σ s ∈ ball p q r ↔ s ∈ ball p q r := by
  rw [mem_ball_iff, removedCount_permAct, addedCount_permAct, ← mem_ball_iff]

theorem permAct_mem_sphere_iff {p q r : ℕ}
    (σ : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) {s : Finset (Fin p ⊕ Fin q)} :
    permAct σ s ∈ sphere p q r ↔ s ∈ sphere p q r := by
  rw [mem_sphere_iff, removedCount_permAct, addedCount_permAct, ← mem_sphere_iff]

private noncomputable def cardEquivIn {α : Type*}
    {A B : Finset α} (hcard : A.card = B.card) : ↥A ≃ ↥B :=
  Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hcard)

private noncomputable def cardEquivOut {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Finset α} (hcard : A.card = B.card) :
    ↥(Finset.univ \ A) ≃ ↥(Finset.univ \ B) :=
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_coe]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A),
      Finset.card_sdiff_of_subset (Finset.subset_univ B), hcard])

private noncomputable def permOfCardEq {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Finset α} (hcard : A.card = B.card) : Equiv.Perm α := by
  classical
  let e1 : ↥A ≃ ↥B := cardEquivIn hcard
  let e2 : ↥(Finset.univ \ A) ≃ ↥(Finset.univ \ B) := cardEquivOut hcard
  let eA : α ≃ ↥A ⊕ ↥(Finset.univ \ A) :=
    ⟨fun x ↦ if hx : x ∈ A then Sum.inl ⟨x, hx⟩
        else Sum.inr ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩,
      Sum.elim Subtype.val Subtype.val,
      fun x ↦ by by_cases hx : x ∈ A <;> simp [hx],
      by
        rintro (⟨x, hx⟩ | ⟨x, hx⟩)
        · simp [hx]
        · simp [(Finset.mem_sdiff.mp hx).2]⟩
  let eB : ↥B ⊕ ↥(Finset.univ \ B) ≃ α :=
    ⟨Sum.elim Subtype.val Subtype.val,
      fun x ↦ if hx : x ∈ B then Sum.inl ⟨x, hx⟩
        else Sum.inr ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩,
      by
        rintro (⟨x, hx⟩ | ⟨x, hx⟩)
        · simp [hx]
        · simp [(Finset.mem_sdiff.mp hx).2],
      fun x ↦ by by_cases hx : x ∈ B <;> simp [hx]⟩
  exact eA.trans ((Equiv.sumCongr e1 e2).trans eB)

private lemma permOfCardEq_mem_iff {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Finset α} (hcard : A.card = B.card) (x : α) :
    permOfCardEq hcard x ∈ B ↔ x ∈ A := by
  classical
  simp only [permOfCardEq, Equiv.trans_apply, Equiv.coe_fn_mk]
  split_ifs with hx
  · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl, hx, iff_true]
    exact (cardEquivIn hcard ⟨x, hx⟩).2
  · simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.elim_inr, hx, iff_false]
    exact (Finset.mem_sdiff.mp
      (cardEquivOut hcard ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).2).2

/-- `Equiv.Perm (Fin p) × Equiv.Perm (Fin q)` acts transitively on each sublayer
`sublayer p q i j`. -/
theorem exists_permAct_eq {p q i j : ℕ} {s t : Finset (Fin p ⊕ Fin q)}
    (hs : s ∈ sublayer p q i j) (ht : t ∈ sublayer p q i j) :
    ∃ σ : Equiv.Perm (Fin p) × Equiv.Perm (Fin q), permAct σ s = t := by
  rw [mem_sublayer_iff] at hs ht
  have hr : (removedElems p q s).card = (removedElems p q t).card := by
    rw [← removedCount_def, ← removedCount_def, hs.1, ht.1]
  have ha : (addedElems p q s).card = (addedElems p q t).card := by
    rw [← addedCount_def, ← addedCount_def, hs.2, ht.2]
  let σ : Equiv.Perm (Fin p) × Equiv.Perm (Fin q) := (permOfCardEq hr, permOfCardEq ha)
  refine ⟨σ, ?_⟩
  ext x
  rcases x with a | b
  · simp only [permAct_apply, Finset.mem_map, Equiv.toEmbedding_apply, Equiv.sumCongr_apply]
    constructor
    · rintro ⟨x', hx', hxeq⟩
      rcases x' with a' | b'
      · simp only [Sum.map_inl, Sum.inl.injEq] at hxeq
        rw [← hxeq]
        by_contra hnt
        have h1 : permOfCardEq hr a' ∈ removedElems p q t := mem_removedElems_iff.mpr hnt
        rw [permOfCardEq_mem_iff] at h1
        exact (mem_removedElems_iff.mp h1) hx'
      · simp at hxeq
    · intro hat
      refine ⟨Sum.inl ((permOfCardEq hr).symm a), ?_, by simp [σ]⟩
      by_contra hns
      have h1 : (permOfCardEq hr).symm a ∈ removedElems p q s := mem_removedElems_iff.mpr hns
      have h2 := (permOfCardEq_mem_iff hr ((permOfCardEq hr).symm a)).mpr h1
      simp only [Equiv.apply_symm_apply, mem_removedElems_iff] at h2
      exact h2 hat
  · simp only [permAct_apply, Finset.mem_map, Equiv.toEmbedding_apply, Equiv.sumCongr_apply]
    constructor
    · rintro ⟨x', hx', hxeq⟩
      rcases x' with a' | b'
      · simp at hxeq
      · simp only [Sum.map_inr, Sum.inr.injEq] at hxeq
        rw [← hxeq]
        exact mem_addedElems_iff.mp
          ((permOfCardEq_mem_iff ha b').mpr (mem_addedElems_iff.mpr hx'))
    · intro hbt
      refine ⟨Sum.inr ((permOfCardEq ha).symm b), ?_, by simp [σ]⟩
      have h1 : permOfCardEq ha ((permOfCardEq ha).symm b) ∈ addedElems p q t := by
        simpa using mem_addedElems_iff.mpr hbt
      exact mem_addedElems_iff.mp ((permOfCardEq_mem_iff ha _).mp h1)

private lemma permAct_cancel {p q : ℕ}
    (σ τ : Equiv.Perm (Fin p) × Equiv.Perm (Fin q))
    (h1 : σ.1 * τ.1 = 1) (h2 : σ.2 * τ.2 = 1) (s : Finset (Fin p ⊕ Fin q)) :
    permAct σ (permAct τ s) = s := by
  ext z
  simp only [permAct_apply, Finset.mem_map, Equiv.toEmbedding_apply, Equiv.sumCongr_apply]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rcases w with a | b
    · have ha : σ.1 (τ.1 a) = a := by
        simpa [Equiv.Perm.mul_apply] using congrArg (fun f : Equiv.Perm (Fin p) ↦ f a) h1
      simpa [ha] using hw
    · have hb : σ.2 (τ.2 b) = b := by
        simpa [Equiv.Perm.mul_apply] using congrArg (fun f : Equiv.Perm (Fin q) ↦ f b) h2
      simpa [hb] using hw
  · intro hz
    refine ⟨(Equiv.sumCongr τ.1 τ.2) z, ⟨z, hz, rfl⟩, ?_⟩
    rcases z with a | b
    · have ha : σ.1 (τ.1 a) = a := by
        simpa [Equiv.Perm.mul_apply] using congrArg (fun f : Equiv.Perm (Fin p) ↦ f a) h1
      simp [ha]
    · have hb : σ.2 (τ.2 b) = b := by
        simpa [Equiv.Perm.mul_apply] using congrArg (fun f : Equiv.Perm (Fin q) ↦ f b) h2
      simp [hb]

/-- Induced order automorphism of a `permAct`-invariant subtype `↥S`. -/
def permActSubtype {p q : ℕ} {S : Finset (Finset (Fin p ⊕ Fin q))}
    (σ : Equiv.Perm (Fin p) × Equiv.Perm (Fin q))
    (hinv : ∀ s, permAct σ s ∈ S ↔ s ∈ S) : ↥S ≃o ↥S where
  toEquiv :=
    { toFun := fun x ↦ ⟨permAct σ x.1, (hinv x.1).mpr x.2⟩
      invFun := fun x ↦ ⟨permAct (σ.1⁻¹, σ.2⁻¹) x.1, by
        have h := permAct_cancel σ (σ.1⁻¹, σ.2⁻¹) (mul_inv_cancel σ.1) (mul_inv_cancel σ.2) x.1
        rw [← hinv, h]
        exact x.2⟩
      left_inv := fun x ↦ Subtype.ext
        (permAct_cancel (σ.1⁻¹, σ.2⁻¹) σ (inv_mul_cancel σ.1) (inv_mul_cancel σ.2) x.1)
      right_inv := fun x ↦ Subtype.ext
        (permAct_cancel σ (σ.1⁻¹, σ.2⁻¹) (mul_inv_cancel σ.1) (mul_inv_cancel σ.2) x.1) }
  map_rel_iff' := fun {x y} ↦ by
    change permAct σ x.1 ⊆ permAct σ y.1 ↔ x.1 ⊆ y.1
    exact (permAct σ).map_rel_iff

private lemma sum_swap_injective {α β : Type*} : Function.Injective (Sum.swap : α ⊕ β → β ⊕ α) :=
  fun _ _ h ↦ by simpa using congrArg Sum.swap h

/-- Complement-and-swap involution `s ↦ (sᶜ).map Sum.swap`, an order anti-automorphism exchanging
`p` and `q`. -/
def swapDual (p q : ℕ) (s : Finset (Fin p ⊕ Fin q)) : Finset (Fin q ⊕ Fin p) :=
  sᶜ.map ⟨Sum.swap, sum_swap_injective⟩

@[simp, grind =] theorem mem_swapDual_iff {p q : ℕ} {s : Finset (Fin p ⊕ Fin q)}
    {x : Fin q ⊕ Fin p} : x ∈ swapDual p q s ↔ Sum.swap x ∉ s := by
  unfold swapDual
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_compl]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨Sum.swap x, by simpa using h, by simp⟩

@[simp, grind =] theorem swapDual_involutive (p q : ℕ) (s : Finset (Fin p ⊕ Fin q)) :
    swapDual q p (swapDual p q s) = s := by
  ext x
  simp

@[simp] theorem swapDual_subset_iff {p q : ℕ} {s t : Finset (Fin p ⊕ Fin q)} :
    swapDual p q t ⊆ swapDual p q s ↔ s ⊆ t := by
  constructor
  · intro h x hx
    by_contra hnt
    have h1 : Sum.swap x ∈ swapDual p q t := mem_swapDual_iff.mpr (by simpa using hnt)
    have h2 : Sum.swap (Sum.swap x) ∉ s := mem_swapDual_iff.mp (h h1)
    exact h2 (by simpa using hx)
  · intro h x hx
    rw [mem_swapDual_iff] at hx ⊢
    exact fun hs ↦ hx (h hs)

@[simp, grind =] theorem removedCount_swapDual (p q : ℕ) (s : Finset (Fin p ⊕ Fin q)) :
    removedCount q p (swapDual p q s) = addedCount p q s := by
  rw [removedCount_def, addedCount_def]
  congr 1
  ext b
  simp

@[simp, grind =] theorem addedCount_swapDual (p q : ℕ) (s : Finset (Fin p ⊕ Fin q)) :
    addedCount q p (swapDual p q s) = removedCount p q s := by
  rw [addedCount_def, removedCount_def]
  congr 1
  ext a
  simp

theorem swapDual_mem_ball_iff {p q r : ℕ} {s : Finset (Fin p ⊕ Fin q)} :
    swapDual p q s ∈ ball q p r ↔ s ∈ ball p q r := by
  simp [mem_ball_iff, Nat.add_comm]

theorem swapDual_mem_sphere_iff {p q r : ℕ} {s : Finset (Fin p ⊕ Fin q)} :
    swapDual p q s ∈ sphere q p r ↔ s ∈ sphere p q r := by
  simp [mem_sphere_iff, Nat.add_comm]

/-- For any finite poset `P`, `antichainWidth Pᵒᵈ = antichainWidth P`. -/
theorem antichainWidth_orderDual (P : Type*) [PartialOrder P] [Fintype P] :
    antichainWidth Pᵒᵈ = antichainWidth P := by
  classical
  apply le_antisymm
  · obtain ⟨A, hA, hcard⟩ := exists_isAntichain_card_eq_antichainWidth Pᵒᵈ
    let B : Finset P := A.image OrderDual.ofDual
    have hB : IsAntichain (· ≤ ·) (B : Set P) := by
      rintro _ hx _ hy hne hle
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      exact hA hb ha (fun h ↦ hne (congrArg OrderDual.ofDual h.symm))
        (OrderDual.ofDual_le_ofDual.mp hle)
    rw [← hcard, ← Finset.card_image_of_injective A OrderDual.ofDual.injective]
    exact card_le_antichainWidth hB
  · obtain ⟨A, hA, hcard⟩ := exists_isAntichain_card_eq_antichainWidth P
    let B : Finset Pᵒᵈ := A.image OrderDual.toDual
    have hB : IsAntichain (· ≤ ·) (B : Set Pᵒᵈ) := by
      rintro _ hx _ hy hne hle
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      exact hA hb ha (fun h ↦ hne (congrArg OrderDual.toDual h.symm))
        (OrderDual.toDual_le_toDual.mp hle)
    rw [← hcard, ← Finset.card_image_of_injective A OrderDual.toDual.injective]
    exact card_le_antichainWidth hB

/-- Order isomorphism `(↥(ball p q r))ᵒᵈ ≃o ↥(ball q p r)` via `swapDual`. -/
def ballDualOrderIso (p q r : ℕ) : (↥(ball p q r))ᵒᵈ ≃o ↥(ball q p r) where
  toFun x := ⟨swapDual p q (OrderDual.ofDual x).1, swapDual_mem_ball_iff.mpr (OrderDual.ofDual x).2⟩
  invFun y := OrderDual.toDual ⟨swapDual q p y.1, swapDual_mem_ball_iff.mpr y.2⟩
  left_inv x := by
    apply OrderDual.ofDual.injective
    exact Subtype.ext (swapDual_involutive p q _)
  right_inv y := Subtype.ext (swapDual_involutive q p _)
  map_rel_iff' := fun {x y} ↦ by
    change swapDual p q (OrderDual.ofDual x).1 ⊆ swapDual p q (OrderDual.ofDual y).1 ↔
      (OrderDual.ofDual y).1 ⊆ (OrderDual.ofDual x).1
    exact swapDual_subset_iff

/-- Order isomorphism `(↥(sphere p q r))ᵒᵈ ≃o ↥(sphere q p r)` via `swapDual`. -/
def sphereDualOrderIso (p q r : ℕ) : (↥(sphere p q r))ᵒᵈ ≃o ↥(sphere q p r) where
  toFun x :=
    ⟨swapDual p q (OrderDual.ofDual x).1, swapDual_mem_sphere_iff.mpr (OrderDual.ofDual x).2⟩
  invFun y := OrderDual.toDual ⟨swapDual q p y.1, swapDual_mem_sphere_iff.mpr y.2⟩
  left_inv x := by
    apply OrderDual.ofDual.injective
    exact Subtype.ext (swapDual_involutive p q _)
  right_inv y := Subtype.ext (swapDual_involutive q p _)
  map_rel_iff' := fun {x y} ↦ by
    change swapDual p q (OrderDual.ofDual x).1 ⊆ swapDual p q (OrderDual.ofDual y).1 ↔
      (OrderDual.ofDual y).1 ⊆ (OrderDual.ofDual x).1
    exact swapDual_subset_iff

/-- Symmetry of `antichainWidth ↥(ball p q r)` under exchanging `p` and `q`. -/
theorem antichainWidth_ball_comm (p q r : ℕ) :
    antichainWidth ↥(ball p q r) = antichainWidth ↥(ball q p r) :=
  (antichainWidth_orderDual ↥(ball p q r)).symm.trans (ballDualOrderIso p q r).antichainWidth_eq

/-- Symmetry of `antichainWidth ↥(sphere p q r)` under exchanging `p` and `q`. -/
theorem antichainWidth_sphere_comm (p q r : ℕ) :
    antichainWidth ↥(sphere p q r) = antichainWidth ↥(sphere q p r) :=
  (antichainWidth_orderDual ↥(sphere p q r)).symm.trans (sphereDualOrderIso p q r).antichainWidth_eq

end SymmetryAndDuality

/-! ### Exact strict point height and height layers on `↥(ball p q r)` -/

section BallHeightLayers

/-- Exact formula for `Order.strictPointHeight` in `↥(ball p q r)`:
`strictPointHeight x = min r p - removedCount p q x.1 + addedCount p q x.1`. -/
theorem strictPointHeight_ball_eq {p q r : ℕ} (x : ↥(ball p q r)) :
    strictPointHeight x = min r p - removedCount p q x.1 + addedCount p q x.1 := by
  let d : ↥(ball p q r) → ℕ :=
    fun y ↦ min r p - removedCount p q y.1 + addedCount p q y.1
  have hd_mono : ∀ {u v : ↥(ball p q r)}, u < v → d u + 1 ≤ d v := by
    intro u v huv
    have hss : u.1 ⊂ v.1 := huv
    rw [ssubset_iff_removed_added] at hss
    have hur : removedCount p q v.1 ≤ removedCount p q u.1 :=
      Finset.card_le_card hss.1.1
    have hua : addedCount p q u.1 ≤ addedCount p q v.1 :=
      Finset.card_le_card hss.1.2
    have hstrict : removedCount p q v.1 < removedCount p q u.1 ∨
        addedCount p q u.1 < addedCount p q v.1 := by
      rcases hss.2 with hr | ha
      · exact Or.inl (Finset.card_lt_card hr)
      · exact Or.inr (Finset.card_lt_card ha)
    have hum := mem_ball_iff.mp u.2
    have hvm := mem_ball_iff.mp v.2
    have hup := removedCount_le p q u.1
    have hvp := removedCount_le p q v.1
    dsimp only [d]
    omega
  apply le_antisymm
  · obtain ⟨f, hlt, hf⟩ := exists_strictMono_lt_strictPointHeight x
    let m := strictPointHeight x
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · change m ≤ d x
      rw [hm0]; exact Nat.zero_le _
    · have hchain : ∀ k : Fin m, d (f ⟨0, hmpos⟩) + k.1 ≤ d (f k) := by
        intro ⟨k, hk⟩
        induction k with
        | zero => simp
        | succ k ih =>
          have hk' : k < m := Nat.lt_of_succ_lt hk
          have h1 := ih hk'
          have hltk : (⟨k, hk'⟩ : Fin m) < ⟨k + 1, hk⟩ := Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)
          have h2 := hd_mono (hf hltk)
          dsimp only [Fin.val_mk] at h1 ⊢
          omega
      have hlast := hchain ⟨m - 1, Nat.sub_lt hmpos Nat.zero_lt_one⟩
      have htop := hd_mono (hlt ⟨m - 1, Nat.sub_lt hmpos Nat.zero_lt_one⟩)
      dsimp only [Fin.val_mk] at hlast
      change m ≤ d x
      omega
  · suffices hgen : ∀ n : ℕ, ∀ y : ↥(ball p q r), n ≤ d y → n ≤ strictPointHeight y from
      hgen _ x le_rfl
    intro n
    induction n with
    | zero => intro _ _; exact Nat.zero_le _
    | succ n ih =>
      intro y hy
      have hym := mem_ball_iff.mp y.2
      have hyp := removedCount_le p q y.1
      by_cases had : 0 < addedCount p q y.1
      · obtain ⟨b, hb⟩ := Finset.card_pos.mp had
        let zS : Finset (Fin p ⊕ Fin q) := y.1.erase (Sum.inr b)
        have hz_rem : removedElems p q zS = removedElems p q y.1 := by
          ext a; simp [zS]
        have hz_add : addedElems p q zS = (addedElems p q y.1).erase b := by
          ext b'; simp [zS, Finset.mem_erase]
        have hz_rc : removedCount p q zS = removedCount p q y.1 := by
          rw [removedCount_def, removedCount_def, hz_rem]
        have hz_ac : addedCount p q zS = addedCount p q y.1 - 1 := by
          rw [addedCount_def, addedCount_def, hz_add, Finset.card_erase_of_mem hb]
        have hz_ball : zS ∈ ball p q r := mem_ball_iff.mpr (by omega)
        let z : ↥(ball p q r) := ⟨zS, hz_ball⟩
        have hzy : z < y := Finset.erase_ssubset (mem_addedElems_iff.mp hb)
        have hdz : n ≤ d z := by
          dsimp only [d, z] at hy ⊢
          omega
        have hih := ih z hdz
        have hst := strictPointHeight_strict_mono hzy
        omega
      · have had0 : addedCount p q y.1 = 0 := Nat.eq_zero_of_not_pos had
        have hrm_lt : removedCount p q y.1 < min r p := by
          dsimp only [d] at hy; omega
        have hcomp_pos : 0 < (Finset.univ \ removedElems p q y.1).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, ← removedCount_def]
          omega
        obtain ⟨a, ha⟩ := Finset.card_pos.mp hcomp_pos
        have ha_not : a ∉ removedElems p q y.1 := (Finset.mem_sdiff.mp ha).2
        have ha_mem : Sum.inl a ∈ y.1 := by
          by_contra hna
          exact ha_not (mem_removedElems_iff.mpr hna)
        let zS : Finset (Fin p ⊕ Fin q) := y.1.erase (Sum.inl a)
        have hz_rem : removedElems p q zS = insert a (removedElems p q y.1) := by
          ext a'
          simp only [mem_removedElems_iff, zS, Finset.mem_erase, Sum.inl.injEq, ne_eq,
            Finset.mem_insert, not_and]
          by_cases haa' : a' = a
          · subst haa'; simp
          · simp [haa']
        have hz_add : addedElems p q zS = addedElems p q y.1 := by
          ext b; simp [zS]
        have hz_rc : removedCount p q zS = removedCount p q y.1 + 1 := by
          rw [removedCount_def, removedCount_def, hz_rem,
            Finset.card_insert_of_notMem ha_not]
        have hz_ac : addedCount p q zS = addedCount p q y.1 := by
          rw [addedCount_def, addedCount_def, hz_add]
        have hz_ball : zS ∈ ball p q r := mem_ball_iff.mpr (by omega)
        let z : ↥(ball p q r) := ⟨zS, hz_ball⟩
        have hzy : z < y := Finset.erase_ssubset ha_mem
        have hdz : n ≤ d z := by
          dsimp only [d, z] at hy ⊢
          omega
        have hih := ih z hdz
        have hst := strictPointHeight_strict_mono hzy
        omega

/-- Membership in `Order.heightLayer ↥(ball p q r) h`: `min r p + addedCount = h + removedCount`. -/
@[grind =] theorem mem_heightLayer_ball_iff {p q r h : ℕ} {x : ↥(ball p q r)} :
    x ∈ heightLayer ↥(ball p q r) h ↔
      min r p + addedCount p q x.1 = h + removedCount p q x.1 := by
  have hx := mem_ball_iff.mp x.2
  have hrm_le : removedCount p q x.1 ≤ min r p := le_min (by omega) (removedCount_le p q x.1)
  rw [mem_heightLayer_iff, strictPointHeight_ball_eq]
  omega

/-- Every `heightLayer ↥(ball p q r) h` is the disjoint union of sublayers `sublayer p q i j`
with `i + j ≤ r` and `min r p + j = h + i`. -/
theorem card_heightLayer_ball_eq_sum (p q r h : ℕ) :
    (heightLayer ↥(ball p q r) h).card =
      ∑ i ∈ Finset.range (min r p + 1),
        if h + i ≥ min r p ∧ i + (h + i - min r p) ≤ r then
          p.choose i * q.choose (h + i - min r p)
        else 0 := by
  let S : Finset (Finset (Fin p ⊕ Fin q)) :=
    (Finset.range (min r p + 1)).biUnion fun i ↦
      if h + i ≥ min r p ∧ i + (h + i - min r p) ≤ r then
        sublayer p q i (h + i - min r p)
      else ∅
  have hbij : (heightLayer ↥(ball p q r) h).card = S.card := by
    refine Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ ?_) (fun _ _ _ _ heq ↦ Subtype.ext heq)
      (fun s hs ↦ ?_)
    · have hx' := mem_heightLayer_ball_iff.mp hx
      have hxb := mem_ball_iff.mp x.2
      have hrm : removedCount p q x.1 ≤ min r p := le_min (by omega) (removedCount_le p q x.1)
      have hcond : h + removedCount p q x.1 ≥ min r p ∧
          removedCount p q x.1 + (h + removedCount p q x.1 - min r p) ≤ r := ⟨by omega, by omega⟩
      refine Finset.mem_biUnion.mpr ⟨removedCount p q x.1, Finset.mem_range.mpr (by omega), ?_⟩
      split_ifs
      exact mem_sublayer_iff.mpr ⟨rfl, by omega⟩
    · obtain ⟨i, _, hs'⟩ := Finset.mem_biUnion.mp hs
      split_ifs at hs' with hcond
      · rw [mem_sublayer_iff] at hs'
        have hball : s ∈ ball p q r := mem_ball_iff.mpr (by omega)
        refine ⟨⟨s, hball⟩, mem_heightLayer_ball_iff.mpr ?_, rfl⟩
        change min r p + addedCount p q s = h + removedCount p q s
        omega
      · exact (Finset.notMem_empty _ hs').elim
  have hdisj : (Finset.range (min r p + 1) : Set ℕ).PairwiseDisjoint fun i ↦
      if h + i ≥ min r p ∧ i + (h + i - min r p) ≤ r then
        sublayer p q i (h + i - min r p)
      else ∅ := by
    intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    split_ifs
    · exact disjoint_sublayer (fun hp ↦ hne (congrArg Prod.fst hp))
    · simp
    · simp
    · simp
  rw [hbij, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp [card_sublayer]

/-- Under `ballDualOrderIso`, height layers of `ball p q r` and `ball q p r` correspond via
`h ↦ min r p + min r q - h` whenever `h ≤ min r p + min r q`. -/
theorem card_heightLayer_ball_swap (p q r h : ℕ) (hh : h ≤ min r p + min r q) :
    (heightLayer ↥(ball p q r) h).card =
      (heightLayer ↥(ball q p r) (min r p + min r q - h)).card := by
  refine Finset.card_bij (fun x _ ↦ ⟨swapDual p q x.1, swapDual_mem_ball_iff.mpr x.2⟩)
    (fun x hx ↦ ?_) (fun x y _ _ heq ↦ ?_) (fun y hy ↦ ?_)
  · rw [mem_heightLayer_ball_iff] at hx ⊢
    have hx' := mem_ball_iff.mp x.2
    have hrm : removedCount p q x.1 ≤ min r p := le_min (by omega) (removedCount_le p q x.1)
    have had : addedCount p q x.1 ≤ min r q := le_min (by omega) (addedCount_le p q x.1)
    simp only [removedCount_swapDual, addedCount_swapDual]
    omega
  · exact Subtype.ext (by simpa using congrArg (swapDual q p ∘ Subtype.val) heq)
  · rw [mem_heightLayer_ball_iff] at hy
    have hy' := mem_ball_iff.mp y.2
    have hrm : removedCount q p y.1 ≤ min r q := le_min (by omega) (removedCount_le q p y.1)
    have had : addedCount q p y.1 ≤ min r p := le_min (by omega) (addedCount_le q p y.1)
    refine ⟨⟨swapDual q p y.1, swapDual_mem_ball_iff.mpr y.2⟩,
      mem_heightLayer_ball_iff.mpr ?_, Subtype.ext (swapDual_involutive q p y.1)⟩
    simp only [removedCount_swapDual, addedCount_swapDual]
    omega

/-- Symmetry of `maxHeightLayerCard ↥(ball p q r)` under exchanging `p` and `q`. -/
theorem maxHeightLayerCard_ball_comm (p q r : ℕ) :
    maxHeightLayerCard ↥(ball p q r) = maxHeightLayerCard ↥(ball q p r) := by
  suffices h : ∀ a b : ℕ, maxHeightLayerCard ↥(ball a b r) ≤ maxHeightLayerCard ↥(ball b a r) from
    le_antisymm (h p q) (h q p)
  intro a b
  obtain ⟨h, _, hcard⟩ := exists_heightLayer_card_eq_maxHeightLayerCard ↥(ball a b r)
  by_cases hle : h ≤ min r a + min r b
  · rw [← hcard, card_heightLayer_ball_swap a b r h hle]
    exact card_heightLayer_le_maxHeightLayerCard _
  · have hemp : heightLayer ↥(ball a b r) h = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [mem_heightLayer_ball_iff] at hx
      have hx' := mem_ball_iff.mp x.2
      have had : addedCount a b x.1 ≤ min r b := le_min (by omega) (addedCount_le a b x.1)
      omega
    rw [← hcard, hemp, Finset.card_empty]
    exact Nat.zero_le _

end BallHeightLayers

/-! ### Conjecture 2 (`BallUniqueLargestAntichain`) -/

section ConjectureTwo

/-- Conjecture 2 of Williams (2024): the largest height layer of $B_r[p, q]$ is its unique largest
antichain. -/
def BallUniqueLargestAntichain (p q r : ℕ) : Prop :=
  ∃ h : ℕ, (heightLayer ↥(ball p q r) h).card = maxHeightLayerCard ↥(ball p q r) ∧
    ∀ A : Finset ↥(ball p q r), IsAntichain (· ≤ ·) (A : Set ↥(ball p q r)) →
      antichainWidth ↥(ball p q r) ≤ A.card → A = heightLayer ↥(ball p q r) h

theorem ballUniqueLargestAntichain_def (p q r : ℕ) :
    BallUniqueLargestAntichain p q r ↔
      ∃ h : ℕ, (heightLayer ↥(ball p q r) h).card = maxHeightLayerCard ↥(ball p q r) ∧
        ∀ A : Finset ↥(ball p q r), IsAntichain (· ≤ ·) (A : Set ↥(ball p q r)) →
          antichainWidth ↥(ball p q r) ≤ A.card → A = heightLayer ↥(ball p q r) h := by
  unfold BallUniqueLargestAntichain; rfl

/-- `BallUniqueLargestAntichain p q r` implies `IsSpernerPoset ↥(ball p q r)`. -/
theorem BallUniqueLargestAntichain.isSpernerPoset {p q r : ℕ}
    (hconj : BallUniqueLargestAntichain p q r) : IsSpernerPoset ↥(ball p q r) := by
  obtain ⟨h, hcard, huniq⟩ := hconj
  obtain ⟨A, hA, hAcard⟩ := exists_isAntichain_card_eq_antichainWidth ↥(ball p q r)
  have hAe : A = heightLayer ↥(ball p q r) h := huniq A hA hAcard.ge
  rw [isSpernerPoset_iff, ← hAcard, hAe, hcard]

/-- Equivalence with the Sperner + unique-largest-antichain formulation. -/
theorem ballUniqueLargestAntichain_iff_unique (p q r : ℕ) :
    BallUniqueLargestAntichain p q r ↔
      ∃ h : ℕ, (heightLayer ↥(ball p q r) h).card = maxHeightLayerCard ↥(ball p q r) ∧
        IsSpernerPoset ↥(ball p q r) ∧
        ∀ A : Finset ↥(ball p q r), IsAntichain (· ≤ ·) (A : Set ↥(ball p q r)) →
          A.card = antichainWidth ↥(ball p q r) → A = heightLayer ↥(ball p q r) h := by
  constructor
  · intro hconj
    have hsp := BallUniqueLargestAntichain.isSpernerPoset hconj
    obtain ⟨h, hcard, huniq⟩ := hconj
    exact ⟨h, hcard, hsp, fun A hA hAc ↦ huniq A hA hAc.ge⟩
  · rintro ⟨h, hcard, _, huniq⟩
    refine ⟨h, hcard, fun A hA hge ↦ huniq A hA (le_antisymm (card_le_antichainWidth hA) hge)⟩

/-- Symmetry of `BallUniqueLargestAntichain p q r` under exchanging `p` and `q`. -/
theorem ballUniqueLargestAntichain_comm (p q r : ℕ) :
    BallUniqueLargestAntichain p q r ↔ BallUniqueLargestAntichain q p r := by
  suffices h : ∀ a b : ℕ, BallUniqueLargestAntichain a b r → BallUniqueLargestAntichain b a r from
    ⟨h p q, h q p⟩
  intro a b ⟨h, hcard, huniq⟩
  have hle : h ≤ min r a + min r b := by
    by_contra hgt
    have hemp : heightLayer ↥(ball a b r) h = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [mem_heightLayer_ball_iff] at hx
      have hx' := mem_ball_iff.mp x.2
      have had : addedCount a b x.1 ≤ min r b := le_min (by omega) (addedCount_le a b x.1)
      omega
    rw [hemp, Finset.card_empty] at hcard
    obtain ⟨s₀, hs₀⟩ := ball_nonempty a b r
    have hpos : 0 < maxHeightLayerCard ↥(ball a b r) :=
      lt_of_lt_of_le (card_heightLayer_strictPointHeight_pos (⟨s₀, hs₀⟩ : ↥(ball a b r)))
        (card_heightLayer_le_maxHeightLayerCard _)
    omega
  let h' := min r a + min r b - h
  refine ⟨h', ?_, fun B hB hBge ↦ ?_⟩
  · rw [← card_heightLayer_ball_swap a b r h hle, hcard, maxHeightLayerCard_ball_comm]
  · let emb : ↥(ball b a r) ↪ ↥(ball a b r) :=
      ⟨fun y ↦ ⟨swapDual b a y.1, swapDual_mem_ball_iff.mpr y.2⟩,
        fun y₁ y₂ heq ↦ Subtype.ext (by simpa using congrArg (swapDual a b ∘ Subtype.val) heq)⟩
    let A : Finset ↥(ball a b r) := B.map emb
    have hA : IsAntichain (· ≤ ·) (A : Set ↥(ball a b r)) := by
      rintro _ hx _ hy hne hrel
      obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
      obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
      have hne' : y₁ ≠ y₂ := fun heq ↦ hne (by subst heq; rfl)
      have hrel' : y₂ ≤ y₁ := by
        change y₂.1 ⊆ y₁.1
        rw [← swapDual_subset_iff]
        exact hrel
      exact hB hy₂ hy₁ hne'.symm hrel'
    have hAcard : antichainWidth ↥(ball a b r) ≤ A.card := by
      rw [Finset.card_map, antichainWidth_ball_comm]
      exact hBge
    have hAe := huniq A hA hAcard
    ext y
    constructor
    · intro hyB
      have hyA : emb y ∈ A := Finset.mem_map.mpr ⟨y, hyB, rfl⟩
      rw [hAe, mem_heightLayer_ball_iff] at hyA
      rw [mem_heightLayer_ball_iff]
      have hy' := mem_ball_iff.mp y.2
      have hrm : removedCount b a y.1 ≤ min r b := le_min (by omega) (removedCount_le b a y.1)
      have had : addedCount b a y.1 ≤ min r a := le_min (by omega) (addedCount_le b a y.1)
      change min r a + addedCount a b (swapDual b a y.1) =
        h + removedCount a b (swapDual b a y.1) at hyA
      rw [removedCount_swapDual, addedCount_swapDual] at hyA
      omega
    · intro hyL
      rw [mem_heightLayer_ball_iff] at hyL
      have hy' := mem_ball_iff.mp y.2
      have hrm : removedCount b a y.1 ≤ min r b := le_min (by omega) (removedCount_le b a y.1)
      have had : addedCount b a y.1 ≤ min r a := le_min (by omega) (addedCount_le b a y.1)
      have hyA : emb y ∈ A := by
        rw [hAe, mem_heightLayer_ball_iff]
        change min r a + addedCount a b (swapDual b a y.1) =
          h + removedCount a b (swapDual b a y.1)
        rw [removedCount_swapDual, addedCount_swapDual]
        omega
      obtain ⟨y', hy'B, hy'eq⟩ := Finset.mem_map.mp hyA
      have hyeq : y' = y := emb.injective hy'eq
      rwa [← hyeq]

end ConjectureTwo

end Papers.arxiv_2403_09943
