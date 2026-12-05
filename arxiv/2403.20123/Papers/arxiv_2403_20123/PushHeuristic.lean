module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guilherme D. da Fonseca, Yan Gerard,
   "Shadoks Approach to Knapsack Polygonal Packing", arXiv:2403.20123,
   https://arxiv.org/abs/2403.20123, DOI: https://doi.org/10.4230/LIPIcs.SoCG.2024.84. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_20123.Defs

import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Relation

/-!
# Greedy Heuristic, Push Routine, Binary-Jump Translation, and Rounding Issues (§2.2 & §4.3)

This module formalizes the geometric greedy heuristic and the discrete push routine from
da Fonseca and Gerard (`arXiv:2403.20123`, Section 2.2 `main.tex:109-128` and Section 4.3
`main.tex:377-400`):

1. **Greedy insertion & repositioning (`main.tex:117-123`)**: adding a non-overlapping item inside
   the container within quantity limits preserves feasibility and increases `totalValue`; sliding a
   packed item to a valid obstacle-free position preserves feasibility and `totalValue`.
2. **Push acyclicity & termination (`main.tex:125`)**: translating in directions `v` with
   `u · v > 0` strictly increases `u · p`, preventing loops, inducing a well-founded relation on
   valid positions, and guaranteeing termination in finitely many steps.
3. **Perpendicular fan directions (`main.tex:383`)**: for any `u ≠ 0` and perpendicular `u'`, every
   fan vector `v = u + α u'` (in particular `α ∈ [-8, 8]`) satisfies `u · v = ‖u‖² > 0`.
4. **Binary-jump translation (`main.tex:387-390`)**: existence of the smallest `2^k` leaving the
   container, exact optimality of a single decrementing pass inside any convex container without
   obstacles, and termination at a blocked position (`p* + v` invalid) even with arbitrary
   obstacles.
5. **Negative-`k` rounding pitfalls (`main.tex:391-399`)**:
   - Direction alteration on `v = (2, 3)` (`main.tex:396`): no nonzero integer vector in
     `(-2, 2) × (-3, 3)` is collinear with `(2, 3)`, and `⌊2⁻¹ (2, 3)⌋ = (1, 1)` is non-collinear
     with `(2, 3)`.
   - Dot-product sign reversal (`main.tex:399`): explicit fan-direction witness `u = (10, 1)`,
     `v = u - 8 u' = (18, -79)` (`u · v = 101 > 0`), `k = -6`, where `u · round(2^k v) < 0` under
     nearest-integer rounding, truncation toward zero, and floor.

## Main definitions

- `Papers.arxiv_2403_20123.CanPlaceItem`, `ValidItemPos`, `PushStep`
- `Papers.arxiv_2403_20123.fanDir`, `binaryJumpPass`
- `Papers.arxiv_2403_20123.roundVec`, `floorVec`, `truncVec`

## Main results

- `Papers.arxiv_2403_20123.greedyInsert_feasible`, `reposition_feasible`
- `Papers.arxiv_2403_20123.push_chain_strictMono_dot`, `push_chain_nodup`,
  `pushStep_wellFounded`, `exists_push_terminal_pos`
- `Papers.arxiv_2403_20123.gridDot_fanDir_pos`
- `Papers.arxiv_2403_20123.exists_smallest_pow_two_outside`,
  `binaryJumpPass_exact_of_convex`, `exists_ray_blocked_pos`
- `Papers.arxiv_2403_20123.rounding_alters_direction_two_three`,
  `rounding_dot_product_negative`
-/

public section

namespace Papers.arxiv_2403_20123

/-! ### Greedy Insertion and Repositioning Invariants (`main.tex:117-123`) -/

/-- A candidate placement `p` can be greedily added to packing `S` when it fits in the container,
does not overlap any item in `S`, and its item type has remaining multiplicity
(`main.tex:117-123`). -/
public def CanPlaceItem {ι : Type*} [DecidableEq ι] (I : PackingInstance ι)
    (S : Finset (Placement ι)) (p : Placement ι) : Prop :=
  FitsInContainer I p ∧ (∀ q ∈ S, ¬ ItemsOverlap I p q) ∧ itemCount S p.item < I.quantity p.item

/-- Characterization of `CanPlaceItem`. -/
public theorem canPlaceItem_iff {ι : Type*} [DecidableEq ι] {I : PackingInstance ι}
    {S : Finset (Placement ι)} {p : Placement ι} :
    CanPlaceItem I S p ↔
      FitsInContainer I p ∧ (∀ q ∈ S, ¬ ItemsOverlap I p q) ∧
        itemCount S p.item < I.quantity p.item := by
  rfl

/-- Any placement satisfying `CanPlaceItem I S p` is not already in `S`. -/
public theorem notMem_of_canPlaceItem {ι : Type*} [DecidableEq ι] {I : PackingInstance ι}
    {S : Finset (Placement ι)} {p : Placement ι} (hp : CanPlaceItem I S p) : p ∉ S :=
  fun hmem ↦ hp.2.1 p hmem (itemsOverlap_self I p)

/-- Greedy insertion preserves packing feasibility (`main.tex:123`). -/
public theorem greedyInsert_feasible {ι : Type*} [DecidableEq ι] {I : PackingInstance ι}
    {S : Finset (Placement ι)} {p : Placement ι}
    (hS : IsFeasiblePacking I S) (hp : CanPlaceItem I S p) :
    IsFeasiblePacking I (insert p S) := by
  have hS' := isFeasiblePacking_iff.mp hS
  have hpnot : p ∉ S := notMem_of_canPlaceItem hp
  rw [isFeasiblePacking_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hqS
    · exact hp.1
    · exact hS'.1 q hqS
  · intro q hq r hr hqr
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hq) with rfl | hqS
    · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hr) with rfl | hrS
      · exact (hqr rfl).elim
      · exact hp.2.1 r hrS
    · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hr) with rfl | hrS
      · exact fun hover ↦ hp.2.1 q hqS (itemsOverlap_symm hover)
      · exact hS'.2.1 hqS hrS hqr
  · intro i
    rw [itemCount_insert_of_notMem hpnot i]
    split_ifs with hi
    · rw [← hi]
      exact hp.2.2
    · exact Nat.le_trans (by omega) (hS'.2.2 i)

/-- Greedy insertion adds the new item's value to `totalValue`. -/
public theorem greedyInsert_totalValue {ι : Type*} [DecidableEq ι] {I : PackingInstance ι}
    {S : Finset (Placement ι)} {p : Placement ι} (hp : CanPlaceItem I S p) :
    totalValue I (insert p S) = I.value p.item + totalValue I S :=
  totalValue_insert_of_notMem I (notMem_of_canPlaceItem hp)

/-- Validity of placing item `i` at integer position `p` with respect to obstacle placements `obs`
(`main.tex:123-125`). -/
public def ValidItemPos {ι : Type*} (I : PackingInstance ι) (obs : Finset (Placement ι))
    (i : ι) (p : ℤ × ℤ) : Prop :=
  FitsInContainer I ⟨i, p⟩ ∧ ∀ q ∈ obs, ¬ ItemsOverlap I ⟨i, p⟩ q

/-- Characterization of `ValidItemPos`. -/
public theorem validItemPos_iff {ι : Type*} {I : PackingInstance ι} {obs : Finset (Placement ι)}
    {i : ι} {p : ℤ × ℤ} :
    ValidItemPos I obs i p ↔ FitsInContainer I ⟨i, p⟩ ∧ ∀ q ∈ obs, ¬ ItemsOverlap I ⟨i, p⟩ q := by
  rfl

/-- Repositioning a packed item `⟨i, p⟩ ∈ S` to another valid position `p'` avoiding
`S.erase ⟨i, p⟩` preserves packing feasibility and leaves `totalValue` unchanged
(`main.tex:123-125,244`). -/
public theorem reposition_feasible {ι : Type*} [DecidableEq ι] {I : PackingInstance ι}
    {S : Finset (Placement ι)} {i : ι} {p p' : ℤ × ℤ}
    (hS : IsFeasiblePacking I S) (hpS : Placement.mk i p ∈ S)
    (hvalid : ValidItemPos I (S.erase ⟨i, p⟩) i p') :
    IsFeasiblePacking I (insert ⟨i, p'⟩ (S.erase ⟨i, p⟩)) ∧
      totalValue I (insert ⟨i, p'⟩ (S.erase ⟨i, p⟩)) = totalValue I S := by
  have hS' : IsFeasiblePacking I (S.erase ⟨i, p⟩) :=
    isFeasiblePacking_subset hS (Finset.erase_subset _ _)
  have hcnt : itemCount (S.erase ⟨i, p⟩) i < I.quantity i :=
    lt_of_lt_of_le (itemCount_erase_lt_of_mem hpS) ((isFeasiblePacking_iff.mp hS).2.2 i)
  have hcan : CanPlaceItem I (S.erase ⟨i, p⟩) ⟨i, p'⟩ := ⟨hvalid.1, hvalid.2, hcnt⟩
  refine ⟨greedyInsert_feasible hS' hcan, ?_⟩
  rw [greedyInsert_totalValue hcan]
  exact totalValue_add_erase I hpS

/-! ### Push Step Relation, Acyclicity, and Termination (`main.tex:125`) -/

/-- One step of the push routine in direction `u`: moving item `i` from a valid position `p` to a
valid position `p'` with strictly positive dot product `(p' - p) · u > 0` (`main.tex:125`). -/
public def PushStep {ι : Type*} (I : PackingInstance ι) (obs : Finset (Placement ι))
    (i : ι) (u : ℤ × ℤ) (p p' : ℤ × ℤ) : Prop :=
  ValidItemPos I obs i p ∧ ValidItemPos I obs i p' ∧ 0 < gridDot u (p' - p)

/-- Characterization of `PushStep`. -/
public theorem pushStep_iff {ι : Type*} {I : PackingInstance ι} {obs : Finset (Placement ι)}
    {i : ι} {u p p' : ℤ × ℤ} :
    PushStep I obs i u p p' ↔
      ValidItemPos I obs i p ∧ ValidItemPos I obs i p' ∧ 0 < gridDot u (p' - p) := by
  rfl

/-- Every push step strictly increases the dot product `u · p` (`main.tex:125`). -/
public theorem pushStep_dot_lt {ι : Type*} {I : PackingInstance ι} {obs : Finset (Placement ι)}
    {i : ι} {u p p' : ℤ × ℤ} (h : PushStep I obs i u p p') :
    gridDot u p < gridDot u p' := by
  have hpos := h.2.2
  rw [gridDot_sub_right] at hpos
  omega

/-- Along any chain of push steps `seq 0 → seq 1 → ... → seq n`, the dot product `k ↦ u · seq k` is
strictly increasing (`main.tex:125`). -/
public theorem push_chain_strictMono_dot {ι : Type*} {I : PackingInstance ι}
    {obs : Finset (Placement ι)} {i : ι} {u : ℤ × ℤ} {n : ℕ} {seq : ℕ → ℤ × ℤ}
    (hchain : ∀ k < n, PushStep I obs i u (seq k) (seq (k + 1))) :
    ∀ a b : ℕ, a < b → b ≤ n → gridDot u (seq a) < gridDot u (seq b) := by
  intro a b hab hbn
  induction b with
  | zero => omega
  | succ m ih =>
    have hstep : gridDot u (seq m) < gridDot u (seq (m + 1)) :=
      pushStep_dot_lt (hchain m (by omega))
    by_cases ham : a = m
    · rw [ham]
      exact hstep
    · exact lt_trans (ih (by omega) (by omega)) hstep

/-- Loop-freedom of pushing (`main.tex:125`: "Since the dot product of the item's position with `u`
always increases during the process, the possibility of loops is avoided."): all positions visited
along a push chain are pairwise distinct. -/
public theorem push_chain_nodup {ι : Type*} {I : PackingInstance ι}
    {obs : Finset (Placement ι)} {i : ι} {u : ℤ × ℤ} {n : ℕ} {seq : ℕ → ℤ × ℤ}
    (hchain : ∀ k < n, PushStep I obs i u (seq k) (seq (k + 1))) :
    ∀ a b : ℕ, a ≤ n → b ≤ n → a ≠ b → seq a ≠ seq b := by
  intro a b han hbn hab heq
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hdot := push_chain_strictMono_dot hchain a b hlt hbn
    rw [heq] at hdot
    exact lt_irrefl _ hdot
  · have hdot := push_chain_strictMono_dot hchain b a hgt han
    rw [heq] at hdot
    exact lt_irrefl _ hdot

/-- Uniform upper bound on `u · p` over all integer placements of item `i` inside the container. -/
public theorem exists_dot_upper_bound {ι : Type*} (I : PackingInstance ι) (i : ι) (u : ℤ × ℤ) :
    ∃ M : ℤ, ∀ p : ℤ × ℤ, FitsInContainer I ⟨i, p⟩ → gridDot u p ≤ M := by
  have hfin := finite_fitsInContainer_shifts I i
  let F : Finset (ℤ × ℤ) := hfin.toFinset
  by_cases hne : F.Nonempty
  · obtain ⟨p₀, _, hmax⟩ := Finset.exists_max_image F (gridDot u) hne
    exact ⟨gridDot u p₀, fun p hp ↦ hmax p (hfin.mem_toFinset.mpr hp)⟩
  · refine ⟨0, fun p hp ↦ ?_⟩
    exact (hne ⟨p, hfin.mem_toFinset.mpr hp⟩).elim

/-- Explicit finite step-count bound for any push chain inside the container (`main.tex:125`). -/
public theorem push_chain_length_le {ι : Type*} {I : PackingInstance ι}
    {obs : Finset (Placement ι)} {i : ι} {u : ℤ × ℤ} {n : ℕ} {seq : ℕ → ℤ × ℤ}
    (hchain : ∀ k < n, PushStep I obs i u (seq k) (seq (k + 1))) :
    n ≤ (finite_fitsInContainer_shifts I i).toFinset.card := by
  by_cases hn : n = 0
  · simp [hn]
  · let F := (finite_fitsInContainer_shifts I i).toFinset
    let f : Fin n → ℤ × ℤ := fun k ↦ seq k.1
    have hf_mem : ∀ k : Fin n, f k ∈ F := by
      intro k
      exact (finite_fitsInContainer_shifts I i).mem_toFinset.mpr (hchain k.1 k.2).1.1
    have hf_inj : Function.Injective f := by
      intro a b hab
      by_contra hne
      exact push_chain_nodup hchain a.1 b.1 (le_of_lt a.2) (le_of_lt b.2)
        (fun h ↦ hne (Fin.ext h)) hab
    have hcard := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin n))) (t := F) f
      (fun k _ ↦ hf_mem k) (fun a _ b _ h ↦ hf_inj h)
    simpa using hcard

/-- Termination of pushing (`main.tex:125`): the reverse push-step relation is well-founded, so no
infinite sequence of push steps can exist. -/
public theorem pushStep_wellFounded {ι : Type*} (I : PackingInstance ι)
    (obs : Finset (Placement ι)) (i : ι) (u : ℤ × ℤ) :
    WellFounded (fun p' p : ℤ × ℤ ↦ PushStep I obs i u p p') := by
  obtain ⟨M, hM⟩ := exists_dot_upper_bound I i u
  let measure : ℤ × ℤ → ℕ := fun p ↦ (M - gridDot u p).toNat
  refine Subrelation.wf (r := InvImage (· < ·) measure) ?_ (InvImage.wf measure wellFounded_lt)
  intro p' p hstep
  change (M - gridDot u p').toNat < (M - gridDot u p).toNat
  have hlt : gridDot u p < gridDot u p' := pushStep_dot_lt hstep
  have hle : gridDot u p' ≤ M := hM p' hstep.2.1.1
  omega

/-- Starting from any valid position `p₀`, the push routine can always reach a terminal valid
position `p*` from which no further push step in direction `u` is possible (`main.tex:125`). -/
public theorem exists_push_terminal_pos {ι : Type*} (I : PackingInstance ι)
    (obs : Finset (Placement ι)) (i : ι) (u : ℤ × ℤ) {p₀ : ℤ × ℤ}
    (hp₀ : ValidItemPos I obs i p₀) :
    ∃ p : ℤ × ℤ, Relation.ReflTransGen (PushStep I obs i u) p₀ p ∧
      ValidItemPos I obs i p ∧ ∀ p' : ℤ × ℤ, ¬ PushStep I obs i u p p' := by
  refine (pushStep_wellFounded I obs i u).induction
    (C := fun q₀ ↦ ValidItemPos I obs i q₀ →
      ∃ p : ℤ × ℤ, Relation.ReflTransGen (PushStep I obs i u) q₀ p ∧
        ValidItemPos I obs i p ∧ ∀ p' : ℤ × ℤ, ¬ PushStep I obs i u p p') p₀ ?_ hp₀
  intro p ih hp
  by_cases hex : ∃ p' : ℤ × ℤ, PushStep I obs i u p p'
  · rcases hex with ⟨p', hstep⟩
    obtain ⟨q, hreach, hqvalid, hqterm⟩ := ih p' hstep hstep.2.1
    exact ⟨q, Relation.ReflTransGen.head hstep hreach, hqvalid, hqterm⟩
  · push Not at hex
    exact ⟨p, Relation.ReflTransGen.refl, hp, hex⟩

/-! ### Perpendicular Fan Directions (`main.tex:383`) -/

/-- Fan direction `v = u + α u'` generated from integer direction `u` and perpendicular vector
`u' = (-u_y, u_x)` (`main.tex:383`). -/
@[expose]
public def fanDir (u : ℤ × ℤ) (α : ℤ) : ℤ × ℤ :=
  u + gridSmul α (gridPerp u)

/-- Dot product identity `u · (u + α u') = u · u` (`main.tex:383`). -/
@[simp]
public theorem gridDot_fanDir (u : ℤ × ℤ) (α : ℤ) :
    gridDot u (fanDir u α) = gridDot u u := by
  simp [fanDir]

/-- Every fan direction `v = u + α u'` (in particular for `α ∈ {-8, ..., 8}`) satisfies `u · v > 0`
whenever `u ≠ (0, 0)` (`main.tex:381-383`). -/
public theorem gridDot_fanDir_pos {u : ℤ × ℤ} (hu : u ≠ (0, 0)) (α : ℤ) :
    0 < gridDot u (fanDir u α) := by
  rw [gridDot_fanDir]
  exact gridDot_self_pos hu

/-! ### Binary-Jump Translation Along a Direction `v` (`main.tex:387-390`) -/

/-- For any nonzero integer direction `v` and starting position `p`, there exists a smallest
exponent `k : ℕ` such that `p + 2^k v` does not fit inside the bounded container
(`main.tex:387`). -/
public theorem exists_smallest_pow_two_outside {ι : Type*} (I : PackingInstance ι) (i : ι)
    (p : ℤ × ℤ) {v : ℤ × ℤ} (hv : v ≠ (0, 0)) :
    ∃ k : ℕ, ¬ FitsInContainer I ⟨i, p + gridSmul ((2 : ℤ) ^ k) v⟩ ∧
      ∀ j < k, FitsInContainer I ⟨i, p + gridSmul ((2 : ℤ) ^ j) v⟩ := by
  classical
  have hex : ∃ k : ℕ, ¬ FitsInContainer I ⟨i, p + gridSmul ((2 : ℤ) ^ k) v⟩ := by
    obtain ⟨M, hM⟩ := exists_dot_upper_bound I i v
    have hvv : 0 < gridDot v v := gridDot_self_pos hv
    let k : ℕ := (M - gridDot v p).toNat + 1
    refine ⟨k, fun hfit ↦ ?_⟩
    have hle := hM _ hfit
    rw [gridDot_add_right, gridDot_smul_right] at hle
    have hpow : (k : ℤ) < (2 : ℤ) ^ k := by
      have hnat : k < 2 ^ k := Nat.lt_two_pow_self
      exact_mod_cast hnat
    have hmul : (k : ℤ) * 1 ≤ (2 : ℤ) ^ k * gridDot v v := by
      have h1 : (k : ℤ) ≤ (2 : ℤ) ^ k := le_of_lt hpow
      have h2 : (1 : ℤ) ≤ gridDot v v := by omega
      nlinarith
    have hk_ge : M - gridDot v p < (k : ℤ) := by
      dsimp only [k]
      omega
    omega
  exact ⟨Nat.find hex, Nat.find_spec hex, fun j hj ↦ by
    have h := Nat.find_min hex hj
    exact not_not.mp h⟩

/-- One decrementing binary-jump pass testing steps `2^(k-1) v, 2^(k-2) v, ..., 2^0 v` in order
(`main.tex:388-389`). -/
public def binaryJumpPass (valid : ℤ × ℤ → Prop) [DecidablePred valid] (v : ℤ × ℤ) :
    ℕ → ℤ × ℤ → ℤ × ℤ
  | 0, p => p
  | k + 1, p =>
      let p' := p + gridSmul ((2 : ℤ) ^ k) v
      if valid p' then binaryJumpPass valid v k p' else binaryJumpPass valid v k p

/-- `binaryJumpPass` preserves validity of the current position (`main.tex:389`). -/
public theorem binaryJumpPass_valid (valid : ℤ × ℤ → Prop) [DecidablePred valid] (v : ℤ × ℤ) :
    ∀ (k : ℕ) {p : ℤ × ℤ}, valid p → valid (binaryJumpPass valid v k p)
  | 0, _, hp => hp
  | k + 1, p, hp => by
      simp only [binaryJumpPass]
      split_ifs with h
      · exact binaryJumpPass_valid valid v k h
      · exact binaryJumpPass_valid valid v k hp

/-- Every position reached by `binaryJumpPass valid v k p` lies on the ray `p + m • v` with
`0 ≤ m < 2^k` (`main.tex:387-389`). -/
public theorem binaryJumpPass_ray_form (valid : ℤ × ℤ → Prop) [DecidablePred valid] (v : ℤ × ℤ) :
    ∀ (k : ℕ) (p : ℤ × ℤ), ∃ m : ℕ, m < 2 ^ k ∧
      binaryJumpPass valid v k p = p + gridSmul (m : ℤ) v
  | 0, p => ⟨0, by norm_num, by simp [binaryJumpPass]⟩
  | k + 1, p => by
      simp only [binaryJumpPass]
      split_ifs with h
      · obtain ⟨m, hm, heq⟩ := binaryJumpPass_ray_form valid v k (p + gridSmul ((2 : ℤ) ^ k) v)
        refine ⟨2 ^ k + m, by rw [pow_succ']; omega, ?_⟩
        rw [heq]
        ext <;> simp <;> ring
      · obtain ⟨m, hm, heq⟩ := binaryJumpPass_ray_form valid v k p
        refine ⟨m, by rw [pow_succ']; omega, heq⟩

/-- Convexity of container containment along integer rays: because the container is convex, if both
`p` and `p + n • v` place item `i` inside the container, then every intermediate step `p + m • v`
(`0 ≤ m ≤ n`) also places item `i` inside the container. -/
public theorem fitsInContainer_ray_convex {ι : Type*} (I : PackingInstance ι) (i : ι)
    (p v : ℤ × ℤ) {m n : ℕ} (hmn : m ≤ n)
    (h0 : FitsInContainer I ⟨i, p⟩)
    (hn : FitsInContainer I ⟨i, p + gridSmul (n : ℤ) v⟩) :
    FitsInContainer I ⟨i, p + gridSmul (m : ℤ) v⟩ := by
  by_cases hn0 : n = 0
  · have hm0 : m = 0 := by omega
    subst hm0
    convert h0 using 2
    ext <;> simp
  · rw [fitsInContainer_iff] at h0 hn ⊢
    intro z hz
    have hw : z - gridVecToComplex (p + gridSmul (m : ℤ) v) ∈ polyClosed (I.shape i) :=
      mem_translatedClosed_iff.mp hz
    set w : ℂ := z - gridVecToComplex (p + gridSmul (m : ℤ) v)
    have hw0 : w + gridVecToComplex p ∈ polyClosed I.container :=
      h0 (mem_translatedClosed_iff.mpr (by simpa using hw))
    have hwn : w + gridVecToComplex (p + gridSmul (n : ℤ) v) ∈ polyClosed I.container :=
      hn (mem_translatedClosed_iff.mpr (by simpa using hw))
    let t : ℝ := (m : ℝ) / (n : ℝ)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg m) (le_of_lt hn_pos)
    have ht1 : t ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hmn)
    have hconv := isConvexSimplePolygon_iff.mp I.container_convex
    have hcomb := hconv hw0 hwn (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
    have heq : (1 - t) • (w + gridVecToComplex p) +
        t • (w + gridVecToComplex (p + gridSmul (n : ℤ) v)) = z := by
      simp only [t, w, Complex.real_smul, gridVecToComplex_add, gridVecToComplex_gridSmul]
      have hn_ne : ((n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
      push_cast
      field_simp [hn_ne]
      ring
    rwa [heq] at hcomb

/-- Exactness of a single binary-jump pass for any downward-closed ray predicate (in particular,
obstacle-free container containment in a convex container): if `valid p` and `¬ valid (p + 2^k v)`,
then `p* = binaryJumpPass valid v k p` satisfies `valid p*` and `¬ valid (p* + v)`
(`main.tex:387-390`). -/
public theorem binaryJumpPass_exact_of_downward_closed (valid : ℤ × ℤ → Prop) [DecidablePred valid]
    (v : ℤ × ℤ) :
    ∀ (k : ℕ) {p : ℤ × ℤ},
      (∀ q : ℤ × ℤ, ∀ a b : ℕ, a ≤ b → valid q →
        valid (q + gridSmul (b : ℤ) v) → valid (q + gridSmul (a : ℤ) v)) →
      valid p → ¬ valid (p + gridSmul ((2 : ℤ) ^ k) v) →
      valid (binaryJumpPass valid v k p) ∧ ¬ valid (binaryJumpPass valid v k p + v)
  | 0, p, _, hp, hout => by
      have hout' : ¬ valid (p + v) := by
        convert hout using 2
        ext <;> simp
      exact ⟨hp, hout'⟩
  | k + 1, p, hdown, hp, hout => by
      simp only [binaryJumpPass]
      split_ifs with hmid
      · have hout' : ¬ valid ((p + gridSmul ((2 : ℤ) ^ k) v) + gridSmul ((2 : ℤ) ^ k) v) := by
          convert hout using 2
          ext <;> simp [pow_succ'] <;> ring
        exact binaryJumpPass_exact_of_downward_closed valid v k hdown hmid hout'
      · exact binaryJumpPass_exact_of_downward_closed valid v k hdown hp hmid

/-- Corollary for obstacle-free convex container containment: a single binary-jump pass from the
smallest escaping power `2^k` finds an exact boundary-touching integer position `p*` where `p*` fits
inside `I.container` and `p* + v` does not (`main.tex:387-390`). -/
public theorem binaryJumpPass_exact_container {ι : Type*} (I : PackingInstance ι) (i : ι)
    [DecidablePred (fun q : ℤ × ℤ ↦ FitsInContainer I ⟨i, q⟩)]
    {p v : ℤ × ℤ} (hp : FitsInContainer I ⟨i, p⟩) {k : ℕ}
    (hout : ¬ FitsInContainer I ⟨i, p + gridSmul ((2 : ℤ) ^ k) v⟩) :
    let p' := binaryJumpPass (fun q ↦ FitsInContainer I ⟨i, q⟩) v k p
    FitsInContainer I ⟨i, p'⟩ ∧ ¬ FitsInContainer I ⟨i, p' + v⟩ :=
  binaryJumpPass_exact_of_downward_closed (fun q ↦ FitsInContainer I ⟨i, q⟩) v k
    (fun q _ _ hab hq hb ↦ fitsInContainer_ray_convex I i q v hab hq hb) hp hout

/-- Even with arbitrary packed obstacles, iterating valid translations along a nonzero direction `v`
terminates at a valid position `p* = p + m • v` where `p* + v` is no longer valid
(`main.tex:389`). -/
public theorem exists_ray_blocked_pos {ι : Type*} (I : PackingInstance ι)
    (obs : Finset (Placement ι)) (i : ι) {p v : ℤ × ℤ} (hv : v ≠ (0, 0))
    (hp : ValidItemPos I obs i p) :
    ∃ m : ℕ, ValidItemPos I obs i (p + gridSmul (m : ℤ) v) ∧
      ¬ ValidItemPos I obs i (p + gridSmul (m : ℤ) v + v) := by
  obtain ⟨M, hM⟩ := exists_dot_upper_bound I i v
  have hvv : 0 < gridDot v v := gridDot_self_pos hv
  have hbound : ∀ m : ℕ, ValidItemPos I obs i (p + gridSmul (m : ℤ) v) →
      (m : ℤ) ≤ M - gridDot v p := by
    intro m hm
    have hle := hM _ hm.1
    rw [gridDot_add_right, gridDot_smul_right] at hle
    nlinarith
  have hfin : { m : ℕ | ValidItemPos I obs i (p + gridSmul (m : ℤ) v) }.Finite := by
    refine (Set.finite_Iic (M - gridDot v p).toNat).subset fun m hm ↦ ?_
    have hle := hbound m hm
    change m ≤ (M - gridDot v p).toNat
    omega
  have hne : hfin.toFinset.Nonempty := by
    refine ⟨0, hfin.mem_toFinset.mpr ?_⟩
    change ValidItemPos I obs i (p + gridSmul ((0 : ℕ) : ℤ) v)
    convert hp using 1
    ext <;> simp
  let mMax := hfin.toFinset.max' hne
  have hmMax_valid : ValidItemPos I obs i (p + gridSmul (mMax : ℤ) v) :=
    hfin.mem_toFinset.mp (Finset.max'_mem _ hne)
  refine ⟨mMax, hmMax_valid, fun hnext ↦ ?_⟩
  have hnext' : ValidItemPos I obs i (p + gridSmul ((mMax + 1 : ℕ) : ℤ) v) := by
    convert hnext using 1
    ext <;> simp [Nat.cast_add, Nat.cast_one] <;> ring
  have hle : mMax + 1 ≤ mMax :=
    Finset.le_max' _ (mMax + 1) (hfin.mem_toFinset.mpr hnext')
  omega

/-! ### Negative-`k` Rounding Pitfalls (`main.tex:391-399`) -/

/-- Nearest-integer rounding of `2^(-n) • v` (`main.tex:393-399`). -/
public noncomputable def roundVec (n : ℕ) (v : ℤ × ℤ) : ℤ × ℤ :=
  (round ((v.1 : ℝ) / (2 : ℝ) ^ n), round ((v.2 : ℝ) / (2 : ℝ) ^ n))

/-- Floor rounding `⌊2^(-n) • v⌋` (`main.tex:393-399`). -/
public noncomputable def floorVec (n : ℕ) (v : ℤ × ℤ) : ℤ × ℤ :=
  (⌊(v.1 : ℝ) / (2 : ℝ) ^ n⌋, ⌊(v.2 : ℝ) / (2 : ℝ) ^ n⌋)

/-- Truncation toward zero of `2^(-n) • v` (`Int.tdiv`, `main.tex:396`). -/
@[expose]
public def truncVec (n : ℕ) (v : ℤ × ℤ) : ℤ × ℤ :=
  (Int.tdiv v.1 ((2 : ℤ) ^ n), Int.tdiv v.2 ((2 : ℤ) ^ n))

/-- 2D determinant (cross product) `v.1 * w.2 - v.2 * w.1` detecting collinearity of integer
vectors. -/
@[expose]
public def gridCross (v w : ℤ × ℤ) : ℤ :=
  v.1 * w.2 - v.2 * w.1

/-- First rounding issue (`main.tex:396`): for `v = (2, 3)` and `k = -1`, both floor and
truncation toward zero yield `(1, 1)`, which is not collinear with `(2, 3)`; moreover, no nonzero
integer vector strictly shorter in both coordinates than `(2, 3)` can be collinear with `(2, 3)`. -/
public theorem rounding_alters_direction_two_three :
    floorVec 1 (2, 3) = (1, 1) ∧
    truncVec 1 (2, 3) = (1, 1) ∧
    gridCross (2, 3) (1, 1) ≠ 0 ∧
    ∀ w : ℤ × ℤ, w ≠ (0, 0) → |w.1| < 2 → |w.2| < 3 → gridCross (2, 3) w ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Prod.ext
    · change ⌊((2 : ℤ) : ℝ) / (2 : ℝ) ^ 1⌋ = 1
      rw [Int.floor_eq_iff]
      norm_num
    · change ⌊((3 : ℤ) : ℝ) / (2 : ℝ) ^ 1⌋ = 1
      rw [Int.floor_eq_iff]
      norm_num
  · decide
  · decide
  · rintro ⟨wx, wy⟩ hne hwx hwy hcross
    simp only [gridCross] at hcross
    have hwx' : -2 < wx ∧ wx < 2 := abs_lt.mp hwx
    have hwy' : -3 < wy ∧ wy < 3 := abs_lt.mp hwy
    have : wx = 0 ∧ wy = 0 := by omega
    exact hne (Prod.ext this.1 this.2)

/-- Second rounding issue (`main.tex:399`): even for a fan direction `v = u + α u'` with `u ≠ 0`,
`|α| ≤ 8`, and `u · v > 0`, rounding `2^k v` for negative `k` can make `u · round(2^k v)` strictly
negative. Witnessed by `u = (10, 1)`, `α = -8`, `v = (18, -79)`, and `k = -6` under nearest-integer
rounding, truncation toward zero, and floor. -/
public theorem rounding_dot_product_negative :
    let u : ℤ × ℤ := (10, 1)
    let v : ℤ × ℤ := fanDir u (-8)
    u ≠ (0, 0) ∧
    0 < gridDot u v ∧
    roundVec 6 v = (0, -1) ∧
    gridDot u (roundVec 6 v) < 0 ∧
    truncVec 6 v = (0, -1) ∧
    gridDot u (truncVec 6 v) < 0 ∧
    floorVec 6 v = (0, -2) ∧
    gridDot u (floorVec 6 v) < 0 := by
  have hv : fanDir (10, 1) (-8) = (18, -79) := by decide
  have hround : roundVec 6 (18, -79) = (0, -1) := by
    apply Prod.ext
    · change round (((18 : ℤ) : ℝ) / (2 : ℝ) ^ 6) = 0
      rw [round_eq]
      rw [Int.floor_eq_iff]
      norm_num
    · change round (((-79 : ℤ) : ℝ) / (2 : ℝ) ^ 6) = -1
      rw [round_eq]
      rw [Int.floor_eq_iff]
      norm_num
  have hfloor : floorVec 6 (18, -79) = (0, -2) := by
    apply Prod.ext
    · change ⌊((18 : ℤ) : ℝ) / (2 : ℝ) ^ 6⌋ = 0
      rw [Int.floor_eq_iff]
      norm_num
    · change ⌊((-79 : ℤ) : ℝ) / (2 : ℝ) ^ 6⌋ = -2
      rw [Int.floor_eq_iff]
      norm_num
  have htrunc : truncVec 6 (18, -79) = (0, -1) := by decide
  refine ⟨by decide, by rw [hv]; decide, by rw [hv]; exact hround,
    by rw [hv, hround]; decide, by rw [hv]; exact htrunc, by rw [hv, htrunc]; decide,
    by rw [hv]; exact hfloor, by rw [hv, hfloor]; decide⟩

end Papers.arxiv_2403_20123
