module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Bringmann, Nick Fischer, Vasileios
   Nakos, "Beating Bellman's Algorithm for Subset Sum", arXiv:2410.21942,
   https://arxiv.org/abs/2410.21942. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_21942.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Coordinate Partitioning and Chain Decomposition for Prefix-Restricted Sumsets

Implements the coordinate-`k` block partitioning construction of Section 4.1
(`thm:prefix-sumset-high-dim`, `main.tex:510-538`):

- `CoordPartition`: a partition of `A` and `B` into at most `g` nonempty disjoint blocks
  satisfying Properties (1), (2) (strict separation on `B`), (3) (`|A_i| ≤ 6 |A| / g + 1`),
  and (4)(i)–(ii) (each `B_j` is either light of size `≤ 12 |B| / g + 2`, or heavy with
  constant `k`-th coordinate and no `A_i` straddling the threshold `t - z`).
- `buildCoordPartition`: explicit `SumsetProg d` algorithm constructing the partition in
  $O((|A| + |B| + 1) \log(|A| + |B| + 2) + g)$ elementary steps with zero sparse-sumset queries.
- Chain decomposition lemmas: at most one partially-but-not-totally relevant pair per chain
  (which is necessarily light), and pairwise disjointness of totally relevant subproblems
  `C_{i, j}` along any chain.
-/

public section

namespace Papers.arxiv_2410_21942

open scoped Pointwise

/-! ### Coordinate partition structure and relevance predicates -/

/-- A coordinate-`k` block partition of `A` and `B` into at most `g` parts satisfying Properties
(1)–(4) of Theorem 4.1 (`main.tex:510-520`). -/
structure CoordPartition (d k : ℕ) (hk : k < d) (A B : Finset (Fin d → ℕ)) (t g : ℕ) where
  /-- Blocks partitioning `A`. -/
  blocksA : List (Finset (Fin d → ℕ))
  /-- Blocks partitioning `B`. -/
  blocksB : List (Finset (Fin d → ℕ))
  /-- Every `A`-block is nonempty. -/
  nonemptyA : ∀ i (hi : i < blocksA.length), blocksA[i].Nonempty
  /-- Every `B`-block is nonempty. -/
  nonemptyB : ∀ j (hj : j < blocksB.length), blocksB[j].Nonempty
  /-- `A`-blocks are pairwise disjoint. -/
  disjointA : blocksA.Pairwise Disjoint
  /-- `B`-blocks are pairwise disjoint. -/
  disjointB : blocksB.Pairwise Disjoint
  /-- The union of `A`-blocks equals `A`. -/
  unionA : blocksA.foldr (· ∪ ·) ∅ = A
  /-- The union of `B`-blocks equals `B`. -/
  unionB : blocksB.foldr (· ∪ ·) ∅ = B
  /-- At most `g` blocks for `A`. -/
  lenA_le : blocksA.length ≤ g
  /-- At most `g` blocks for `B`. -/
  lenB_le : blocksB.length ≤ g
  /-- Property (1): `A`-blocks are weakly ordered in coordinate `k`. -/
  prop1 : ∀ i₁ i₂ (h₁ : i₁ < blocksA.length) (h₂ : i₂ < blocksA.length), i₁ < i₂ →
    ∀ a₁ ∈ blocksA[i₁], ∀ a₂ ∈ blocksA[i₂], a₁ ⟨k, hk⟩ ≤ a₂ ⟨k, hk⟩
  /-- Property (2): `B`-blocks are strictly ordered in coordinate `k`. -/
  prop2 : ∀ j₁ j₂ (h₁ : j₁ < blocksB.length) (h₂ : j₂ < blocksB.length), j₁ < j₂ →
    ∀ b₁ ∈ blocksB[j₁], ∀ b₂ ∈ blocksB[j₂], b₁ ⟨k, hk⟩ < b₂ ⟨k, hk⟩
  /-- Property (3): every `A`-block has size `≤ 6 * |A| / g + 1`. -/
  prop3 : ∀ i (hi : i < blocksA.length), blocksA[i].card ≤ 6 * A.card / g + 1
  /-- Property (4): every `B`-block is either light (`≤ 12 * |B| / g + 2`) or heavy
  (constant coordinate `k`, and no `A`-block straddles the threshold `t - z`). -/
  prop4 : ∀ j (hj : j < blocksB.length),
    blocksB[j].card ≤ 12 * B.card / g + 2 ∨
    ((∀ b₁ ∈ blocksB[j], ∀ b₂ ∈ blocksB[j], b₁ ⟨k, hk⟩ = b₂ ⟨k, hk⟩) ∧
     ∀ i (hi : i < blocksA.length),
       (∀ a ∈ blocksA[i], ∀ b ∈ blocksB[j], a ⟨k, hk⟩ + b ⟨k, hk⟩ ≤ t) ∨
       (∀ a ∈ blocksA[i], ∀ b ∈ blocksB[j], t < a ⟨k, hk⟩ + b ⟨k, hk⟩))

/-- A pair `(i, j)` of blocks is *partially relevant* (`main.tex:523`) if some `a ∈ A_i, b ∈ B_j`
satisfies `a[k] + b[k] ≤ t`. -/
@[expose]
def CoordPartition.IsPartiallyRelevant {d k : ℕ} {hk : k < d} {A B : Finset (Fin d → ℕ)}
    {t g : ℕ} (P : CoordPartition d k hk A B t g)
    (i j : ℕ) (hi : i < P.blocksA.length) (hj : j < P.blocksB.length) : Prop :=
  ∃ a ∈ P.blocksA[i], ∃ b ∈ P.blocksB[j], a ⟨k, hk⟩ + b ⟨k, hk⟩ ≤ t

/-- A pair `(i, j)` of blocks is *totally relevant* (`main.tex:523`) if every `a ∈ A_i, b ∈ B_j`
satisfies `a[k] + b[k] ≤ t`. -/
@[expose]
def CoordPartition.IsTotallyRelevant {d k : ℕ} {hk : k < d} {A B : Finset (Fin d → ℕ)}
    {t g : ℕ} (P : CoordPartition d k hk A B t g)
    (i j : ℕ) (hi : i < P.blocksA.length) (hj : j < P.blocksB.length) : Prop :=
  ∀ a ∈ P.blocksA[i], ∀ b ∈ P.blocksB[j], a ⟨k, hk⟩ + b ⟨k, hk⟩ ≤ t

private theorem mem_foldr_union_iff {α : Type*} [DecidableEq α]
    (l : List (Finset α)) (x : α) :
    x ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ i, ∃ hi : i < l.length, x ∈ l[i] := by
  induction l with
  | nil => simp
  | cons s ls ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih]
    constructor
    · rintro (hx | ⟨i, hi, hx⟩)
      · exact ⟨0, Nat.zero_lt_succ _, hx⟩
      · exact ⟨i + 1, Nat.succ_lt_succ hi, hx⟩
    · rintro ⟨i, hi, hx⟩
      cases i with
      | zero => left; exact hx
      | succ i => right; exact ⟨i, Nat.lt_of_succ_lt_succ hi, hx⟩

private theorem card_foldr_union_of_pairwise {α : Type*} [DecidableEq α]
    (l : List (Finset α)) (hdisj : l.Pairwise Disjoint) :
    (l.foldr (· ∪ ·) (∅ : Finset α)).card = (l.map Finset.card).sum := by
  induction l with
  | nil => simp
  | cons s ls ih =>
    obtain ⟨hs, hls⟩ := List.pairwise_cons.1 hdisj
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    have hd : Disjoint s (ls.foldr (· ∪ ·) (∅ : Finset α)) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨i, hi, hxi⟩ := (mem_foldr_union_iff ls x).1 hx'
      exact Finset.disjoint_left.1 (hs ls[i] (List.getElem_mem hi)) hx hxi
    rw [Finset.card_union_of_disjoint hd, ih hls]

/-- Membership in `A` via `P.blocksA`. -/
theorem CoordPartition.mem_A_iff {d k : ℕ} {hk : k < d} {A B : Finset (Fin d → ℕ)}
    {t g : ℕ} (P : CoordPartition d k hk A B t g) (a : Fin d → ℕ) :
    a ∈ A ↔ ∃ i, ∃ hi : i < P.blocksA.length, a ∈ P.blocksA[i] := by
  conv_lhs => rw [← P.unionA]
  exact mem_foldr_union_iff P.blocksA a

/-- Membership in `B` via `P.blocksB`. -/
theorem CoordPartition.mem_B_iff {d k : ℕ} {hk : k < d} {A B : Finset (Fin d → ℕ)}
    {t g : ℕ} (P : CoordPartition d k hk A B t g) (b : Fin d → ℕ) :
    b ∈ B ↔ ∃ j, ∃ hj : j < P.blocksB.length, b ∈ P.blocksB[j] := by
  conv_lhs => rw [← P.unionB]
  exact mem_foldr_union_iff P.blocksB b

/-- Every block `P.blocksA[i]` is a subset of `A`. -/
theorem CoordPartition.blockA_subset {d k : ℕ} {hk : k < d} {A B : Finset (Fin d → ℕ)}
    {t g : ℕ} (P : CoordPartition d k hk A B t g) {i : ℕ} (hi : i < P.blocksA.length) :
    P.blocksA[i] ⊆ A :=
  fun _ ha ↦ (P.mem_A_iff _).2 ⟨i, hi, ha⟩

/-- Every block `P.blocksB[j]` is a subset of `B`. -/
theorem CoordPartition.blockB_subset {d k : ℕ} {hk : k < d} {A B : Finset (Fin d → ℕ)}
    {t g : ℕ} (P : CoordPartition d k hk A B t g) {j : ℕ} (hj : j < P.blocksB.length) :
    P.blocksB[j] ⊆ B :=
  fun _ hb ↦ (P.mem_B_iff _).2 ⟨j, hj, hb⟩

/-- Sum of cardinalities of `A`-blocks equals `A.card`. -/
theorem CoordPartition.sum_card_blocksA {d k : ℕ} {hk : k < d} {A B : Finset (Fin d → ℕ)}
    {t g : ℕ} (P : CoordPartition d k hk A B t g) :
    (P.blocksA.map Finset.card).sum = A.card := by
  rw [← card_foldr_union_of_pairwise P.blocksA P.disjointA, P.unionA]

/-- Sum of cardinalities of `B`-blocks equals `B.card`. -/
theorem CoordPartition.sum_card_blocksB {d k : ℕ} {hk : k < d} {A B : Finset (Fin d → ℕ)}
    {t g : ℕ} (P : CoordPartition d k hk A B t g) :
    (P.blocksB.map Finset.card).sum = B.card := by
  rw [← card_foldr_union_of_pairwise P.blocksB P.disjointB, P.unionB]

/-- Every totally relevant pair is partially relevant. -/
theorem CoordPartition.IsTotallyRelevant.partiallyRelevant {d k : ℕ} {hk : k < d}
    {A B : Finset (Fin d → ℕ)} {t g : ℕ} {P : CoordPartition d k hk A B t g}
    {i j : ℕ} {hi : i < P.blocksA.length} {hj : j < P.blocksB.length}
    (h : P.IsTotallyRelevant i j hi hj) :
    P.IsPartiallyRelevant i j hi hj := by
  obtain ⟨a, ha⟩ := P.nonemptyA i hi
  obtain ⟨b, hb⟩ := P.nonemptyB j hj
  exact ⟨a, ha, b, hb, h a ha b hb⟩

/-- In any chain `i - j = Δ`, there is at most one pair that is partially relevant but not totally
relevant (`main.tex:529`). -/
theorem CoordPartition.chain_at_most_one_boundary {d k : ℕ} {hk : k < d}
    {A B : Finset (Fin d → ℕ)} {t g : ℕ} (P : CoordPartition d k hk A B t g)
    {i₁ j₁ i₂ j₂ : ℕ} {hi₁ : i₁ < P.blocksA.length} {hj₁ : j₁ < P.blocksB.length}
    {hi₂ : i₂ < P.blocksA.length} {hj₂ : j₂ < P.blocksB.length}
    (hchain : (i₁ : ℤ) - (j₁ : ℤ) = (i₂ : ℤ) - (j₂ : ℤ))
    (hp₁ : P.IsPartiallyRelevant i₁ j₁ hi₁ hj₁) (hnt₁ : ¬P.IsTotallyRelevant i₁ j₁ hi₁ hj₁)
    (hp₂ : P.IsPartiallyRelevant i₂ j₂ hi₂ hj₂) (hnt₂ : ¬P.IsTotallyRelevant i₂ j₂ hi₂ hj₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have haux : ∀ (a₁ b₁ a₂ b₂ : ℕ) (ha₁ : a₁ < P.blocksA.length) (hb₁ : b₁ < P.blocksB.length)
      (ha₂ : a₂ < P.blocksA.length) (hb₂ : b₂ < P.blocksB.length),
      a₁ < a₂ → b₁ < b₂ → ¬P.IsTotallyRelevant a₁ b₁ ha₁ hb₁ →
      P.IsPartiallyRelevant a₂ b₂ ha₂ hb₂ → False := by
    intro a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ hltA hltB hnt hp
    simp only [CoordPartition.IsTotallyRelevant, not_forall, not_le] at hnt
    obtain ⟨x₁, hx₁, y₁, hy₁, hgt⟩ := hnt
    obtain ⟨x₂, hx₂, y₂, hy₂, hle⟩ := hp
    have h1 := P.prop1 a₁ a₂ ha₁ ha₂ hltA x₁ hx₁ x₂ hx₂
    have h2 := P.prop2 b₁ b₂ hb₁ hb₂ hltB y₁ hy₁ y₂ hy₂
    omega
  rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
  · exact absurd (by omega : j₁ < j₂) fun hj ↦ haux i₁ j₁ i₂ j₂ hi₁ hj₁ hi₂ hj₂ hlt hj hnt₁ hp₂
  · exact ⟨heq, by omega⟩
  · exact absurd (by omega : j₂ < j₁) fun hj ↦ haux i₂ j₂ i₁ j₁ hi₂ hj₂ hi₁ hj₁ hgt hj hnt₂ hp₁

/-- Any partially-but-not-totally relevant pair `(i, j)` has a light `B_j` (`main.tex:529`). -/
theorem CoordPartition.boundary_is_light {d k : ℕ} {hk : k < d}
    {A B : Finset (Fin d → ℕ)} {t g : ℕ} (P : CoordPartition d k hk A B t g)
    {i j : ℕ} {hi : i < P.blocksA.length} {hj : j < P.blocksB.length}
    (hp : P.IsPartiallyRelevant i j hi hj) (hnt : ¬P.IsTotallyRelevant i j hi hj) :
    P.blocksB[j].card ≤ 12 * B.card / g + 2 := by
  rcases P.prop4 j hj with hlight | ⟨_, hnosplit⟩
  · exact hlight
  · exfalso
    rcases hnosplit i hi with hall_le | hall_gt
    · exact hnt hall_le
    · obtain ⟨a, ha, b, hb, hle⟩ := hp
      exact absurd (hall_gt a ha b hb) (not_lt.2 hle)

/-- Along any chain `i - j = Δ`, distinct pairs have disjoint sumsets `A_{i₁} + B_{j₁}` and
`A_{i₂} + B_{j₂}` (and hence disjoint prefix-restricted subproblems `C_{i, j}`, `main.tex:533`). -/
theorem CoordPartition.chain_sumsets_disjoint {d k : ℕ} {hk : k < d}
    {A B : Finset (Fin d → ℕ)} {t g : ℕ} (P : CoordPartition d k hk A B t g)
    {i₁ j₁ i₂ j₂ : ℕ} {hi₁ : i₁ < P.blocksA.length} {hj₁ : j₁ < P.blocksB.length}
    {hi₂ : i₂ < P.blocksA.length} {hj₂ : j₂ < P.blocksB.length}
    (hchain : (i₁ : ℤ) - (j₁ : ℤ) = (i₂ : ℤ) - (j₂ : ℤ)) (hne : i₁ ≠ i₂) :
    Disjoint (prefixRestrict d k t (P.blocksA[i₁] + P.blocksB[j₁]))
      (prefixRestrict d k t (P.blocksA[i₂] + P.blocksB[j₂])) := by
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  obtain ⟨a₁, ha₁, b₁, hb₁, h1⟩ := Finset.mem_add.1 (mem_prefixRestrict_iff.1 hz₁).1
  obtain ⟨a₂, ha₂, b₂, hb₂, h2⟩ := Finset.mem_add.1 (mem_prefixRestrict_iff.1 hz₂).1
  have hz_eq : a₁ ⟨k, hk⟩ + b₁ ⟨k, hk⟩ = a₂ ⟨k, hk⟩ + b₂ ⟨k, hk⟩ := by
    have := congrFun (h1.trans h2.symm) ⟨k, hk⟩
    simpa [Pi.add_apply] using this
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have ha := P.prop1 i₁ i₂ hi₁ hi₂ hlt a₁ ha₁ a₂ ha₂
    have hb := P.prop2 j₁ j₂ hj₁ hj₂ (by omega) b₁ hb₁ b₂ hb₂
    omega
  · have ha := P.prop1 i₂ i₁ hi₂ hi₁ hgt a₂ ha₂ a₁ ha₁
    have hb := P.prop2 j₂ j₁ hj₂ hj₁ (by omega) b₂ hb₂ b₁ hb₁
    omega

/-- Every totally relevant subproblem `C_{i, j}` is a subset of `prefixRestrict d (k + 1) t (A + B)`
(`main.tex:533`). -/
theorem CoordPartition.totallyRelevant_subset {d k : ℕ} {hk : k < d}
    {A B : Finset (Fin d → ℕ)} {t g : ℕ} (P : CoordPartition d k hk A B t g)
    {i j : ℕ} {hi : i < P.blocksA.length} {hj : j < P.blocksB.length}
    (htot : P.IsTotallyRelevant i j hi hj) :
    prefixRestrict d k t (P.blocksA[i] + P.blocksB[j]) ⊆ prefixRestrict d (k + 1) t (A + B) := by
  intro z hz
  obtain ⟨hadd, hlt⟩ := mem_prefixRestrict_iff.1 hz
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 hadd
  refine mem_prefixRestrict_iff.2
    ⟨Finset.add_mem_add (P.blockA_subset hi ha) (P.blockB_subset hj hb), fun r hr ↦ ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | hr
  · exact hlt r hr
  · have hreq : r = ⟨k, hk⟩ := Fin.ext hr
    rw [hreq]
    exact htot a ha b hb

/-! ### Explicit linear-scan partitioning helpers -/

private def sortListByCoord {d : ℕ} (k : Fin d) (pts : List (Fin d → ℕ)) : List (Fin d → ℕ) :=
  pts.mergeSort (fun a b ↦ decide (a k ≤ b k))

private theorem sortListByCoord_perm {d : ℕ} (k : Fin d) (pts : List (Fin d → ℕ)) :
    (sortListByCoord k pts).Perm pts :=
  List.mergeSort_perm pts _

private theorem sortListByCoord_pairwise {d : ℕ} (k : Fin d) (pts : List (Fin d → ℕ)) :
    (sortListByCoord k pts).Pairwise (fun a b ↦ a k ≤ b k) := by
  have hp := List.pairwise_mergeSort (le := fun a b : Fin d → ℕ ↦ decide (a k ≤ b k))
    (fun a b c hab hbc ↦ decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
    (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    pts
  exact hp.imp fun h ↦ of_decide_eq_true h

/-- Group a sorted list into maximal contiguous runs of equal coordinate `k`. -/
private def groupByCoord {d : ℕ} (k : Fin d) :
    List (Fin d → ℕ) → List (List (Fin d → ℕ))
  | [] => []
  | x :: xs =>
      match groupByCoord k xs with
      | [] => [[x]]
      | r :: rs =>
          match r with
          | [] => [x] :: rs
          | y :: _ => if x k = y k then (x :: r) :: rs else [x] :: r :: rs

private theorem groupByCoord_spec {d : ℕ} (k : Fin d) (xs : List (Fin d → ℕ))
    (hsort : xs.Pairwise (fun a b ↦ a k ≤ b k)) :
    (groupByCoord k xs).flatten = xs ∧
    (∀ r ∈ groupByCoord k xs, r ≠ []) ∧
    (∀ r ∈ groupByCoord k xs, ∀ a ∈ r, ∀ b ∈ r, a k = b k) ∧
    (groupByCoord k xs).Pairwise (fun r₁ r₂ ↦ ∀ a ∈ r₁, ∀ b ∈ r₂, a k < b k) := by
  induction xs with
  | nil => simp [groupByCoord]
  | cons x xs ih =>
    obtain ⟨hx_le, hxs_pw⟩ := List.pairwise_cons.1 hsort
    obtain ⟨hflat, hne, hconst, hpw⟩ := ih hxs_pw
    simp only [groupByCoord]
    cases hrest : groupByCoord k xs with
    | nil =>
      have hxs_nil : xs = [] := by rw [← hflat, hrest]; rfl
      subst hxs_nil
      simp
    | cons r rs =>
      rw [hrest] at hflat hne hconst hpw
      have hr_ne : r ≠ [] := hne r (List.mem_cons_self ..)
      cases hr_eq : r with
      | nil => exact absurd hr_eq hr_ne
      | cons y ys =>
        rw [hr_eq] at hflat hne hconst hpw
        have hy_xs : y ∈ xs := by rw [← hflat]; simp
        have hxy : x k ≤ y k := hx_le y hy_xs
        have hr_const : ∀ a ∈ y :: ys, a k = y k := fun a ha ↦
          hconst (y :: ys) (List.mem_cons_self ..) a ha y (List.mem_cons_self ..)
        obtain ⟨hr_lt_rs, hrs_pw⟩ := List.pairwise_cons.1 hpw
        dsimp only
        split_ifs with heq
        · refine ⟨by simpa using hflat, ?_, ?_, ?_⟩
          · intro u hu
            rcases List.mem_cons.1 hu with rfl | hu'
            · simp
            · exact hne u (List.mem_cons_of_mem _ hu')
          · intro u hu a ha b hb
            rcases List.mem_cons.1 hu with rfl | hu'
            · have ha' : a k = y k := by
                rcases List.mem_cons.1 ha with rfl | ha'
                · exact heq
                · exact hr_const a ha'
              have hb' : b k = y k := by
                rcases List.mem_cons.1 hb with rfl | hb'
                · exact heq
                · exact hr_const b hb'
              exact ha'.trans hb'.symm
            · exact hconst u (List.mem_cons_of_mem _ hu') a ha b hb
          · refine List.pairwise_cons.2 ⟨?_, hrs_pw⟩
            intro r' hr' a ha b hb
            have hy_lt : y k < b k := hr_lt_rs r' hr' y (List.mem_cons_self ..) b hb
            rcases List.mem_cons.1 ha with rfl | ha'
            · omega
            · rw [hr_const a ha']; exact hy_lt
        · have hxy_lt : x k < y k := lt_of_le_of_ne hxy heq
          refine ⟨by simpa using hflat, ?_, ?_, ?_⟩
          · intro u hu
            rcases List.mem_cons.1 hu with rfl | hu'
            · simp
            · exact hne u hu'
          · intro u hu a ha b hb
            rcases List.mem_cons.1 hu with rfl | hu'
            · rw [List.mem_singleton.1 ha, List.mem_singleton.1 hb]
            · exact hconst u hu' a ha b hb
          · refine List.pairwise_cons.2 ⟨?_, hpw⟩
            intro r' hr' a ha b hb
            rw [List.mem_singleton.1 ha]
            rcases List.mem_cons.1 hr' with rfl | hr''
            · rw [hr_const b hb]; exact hxy_lt
            · exact hxy_lt.trans (hr_lt_rs r' hr'' y (List.mem_cons_self ..) b hb)

/-- Pack strictly ordered constant-coordinate runs into light blocks (`< 2 * T`) and heavy single
runs (`≥ T`), returning `(blocks, heavyCoords)`. -/
private def packRunsAux {d : ℕ} (k : Fin d) (T : ℕ) :
    List (List (Fin d → ℕ)) → List (Fin d → ℕ) → List (List (Fin d → ℕ)) × List ℕ
  | [], acc => (if acc.isEmpty then [] else [acc], [])
  | r :: rs, acc =>
      if T ≤ r.length then
        let (blks, hvs) := packRunsAux k T rs []
        let z := match r with | [] => 0 | y :: _ => y k
        let out := if acc.isEmpty then r :: blks else acc :: r :: blks
        (out, z :: hvs)
      else
        let acc' := acc ++ r
        if T ≤ acc'.length then
          let (blks, hvs) := packRunsAux k T rs []
          (acc' :: blks, hvs)
        else
          packRunsAux k T rs acc'

private def fullCount {α : Type*} (T : ℕ) (l : List (List α)) : ℕ :=
  (l.filter fun b ↦ decide (T ≤ b.length)).length

private theorem fullCount_mul_le_flatten {α : Type*} (T : ℕ) (l : List (List α)) :
    fullCount T l * T ≤ l.flatten.length := by
  induction l with
  | nil => simp [fullCount]
  | cons b bs ih =>
    simp only [fullCount, List.filter_cons, List.flatten_cons, List.length_append]
    split_ifs with h
    · have hb : T ≤ b.length := of_decide_eq_true h
      simp only [List.length_cons]
      have : fullCount T bs * T ≤ bs.flatten.length := ih
      change (fullCount T bs + 1) * T ≤ b.length + bs.flatten.length
      nlinarith
    · change fullCount T bs * T ≤ b.length + bs.flatten.length
      omega

private theorem packRunsAux_snd_mem {d : ℕ} (k : Fin d) (T : ℕ)
    (l : List (List (Fin d → ℕ))) (a : List (Fin d → ℕ))
    (hl : ∀ u ∈ l, u ≠ []) :
    ∀ z ∈ (packRunsAux k T l a).2, ∃ w ∈ l.flatten, w k = z := by
  induction l generalizing a with
  | nil => intro z hz; simp [packRunsAux] at hz
  | cons u us ihu =>
    intro z hz
    simp only [packRunsAux] at hz
    by_cases hu_h : T ≤ u.length
    · simp only [hu_h, ↓reduceIte] at hz
      rcases List.mem_cons.1 hz with rfl | hz'
      · cases hu_eq : u with
        | nil => exact absurd hu_eq (hl u (List.mem_cons_self ..))
        | cons w ws => exact ⟨w, by simp, rfl⟩
      · obtain ⟨w, hw, rfl⟩ :=
          ihu [] (fun v hv ↦ hl v (List.mem_cons_of_mem _ hv)) z hz'
        obtain ⟨v, hv, hwv⟩ := List.mem_flatten.1 hw
        exact ⟨w, List.mem_flatten.2 ⟨v, List.mem_cons_of_mem _ hv, hwv⟩, rfl⟩
    · simp only [hu_h, ↓reduceIte] at hz
      by_cases hfl : T ≤ (a ++ u).length
      · simp only [hfl, ↓reduceIte] at hz
        obtain ⟨w, hw, rfl⟩ :=
          ihu [] (fun v hv ↦ hl v (List.mem_cons_of_mem _ hv)) z hz
        obtain ⟨v, hv, hwv⟩ := List.mem_flatten.1 hw
        exact ⟨w, List.mem_flatten.2 ⟨v, List.mem_cons_of_mem _ hv, hwv⟩, rfl⟩
      · simp only [hfl, ↓reduceIte] at hz
        obtain ⟨w, hw, rfl⟩ :=
          ihu (a ++ u) (fun v hv ↦ hl v (List.mem_cons_of_mem _ hv)) z hz
        obtain ⟨v, hv, hwv⟩ := List.mem_flatten.1 hw
        exact ⟨w, List.mem_flatten.2 ⟨v, List.mem_cons_of_mem _ hv, hwv⟩, rfl⟩

private theorem fullCount_cons_of_ge {α : Type*} {T : ℕ} {b : List α} {bs : List (List α)}
    (h : T ≤ b.length) : fullCount T (b :: bs) = fullCount T bs + 1 := by
  simp [fullCount, h]

private theorem fullCount_cons_of_lt {α : Type*} {T : ℕ} {b : List α} {bs : List (List α)}
    (h : b.length < T) : fullCount T (b :: bs) = fullCount T bs := by
  have hn : ¬T ≤ b.length := by omega
  simp [fullCount, hn]

private theorem packRunsAux_spec {d : ℕ} (k : Fin d) (T : ℕ) (hT : 1 ≤ T)
    (runs : List (List (Fin d → ℕ))) (acc : List (Fin d → ℕ))
    (hacc_len : acc.length < T)
    (hruns_ne : ∀ r ∈ runs, r ≠ [])
    (hruns_const : ∀ r ∈ runs, ∀ a ∈ r, ∀ b ∈ r, a k = b k)
    (hacc_lt : ∀ a ∈ acc, ∀ r ∈ runs, ∀ b ∈ r, a k < b k)
    (hruns_pw : runs.Pairwise (fun r₁ r₂ ↦ ∀ a ∈ r₁, ∀ b ∈ r₂, a k < b k)) :
    let res := packRunsAux k T runs acc
    res.1.flatten = acc ++ runs.flatten ∧
    (∀ b ∈ res.1, b ≠ []) ∧
    res.1.Pairwise (fun b₁ b₂ ↦ ∀ x ∈ b₁, ∀ y ∈ b₂, x k < y k) ∧
    (∀ b ∈ res.1, b.length < 2 * T ∨
      (∃ z ∈ res.2, ∀ y ∈ b, y k = z)) ∧
    res.2.Pairwise (· < ·) ∧
    (∀ a ∈ acc, ∀ z ∈ res.2, a k < z) ∧
    res.2.length ≤ fullCount T res.1 ∧
    res.1.length ≤ fullCount T res.1 + res.2.length + 1 := by
  induction runs generalizing acc with
  | nil =>
    dsimp only
    simp only [packRunsAux, List.flatten_nil, List.append_nil]
    cases hemp : acc.isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have ha : acc ≠ [] := fun h ↦ by simp [h] at hemp
      refine ⟨by simp, ?_, by simp, ?_, by simp, by simp, by simp, ?_⟩
      · intro b hb; rw [List.mem_singleton.1 hb]; exact ha
      · intro b hb; rw [List.mem_singleton.1 hb]; left; omega
      · simp [fullCount]
    · simp only [↓reduceIte]
      have ha : acc = [] := List.isEmpty_iff.1 hemp
      subst ha; simp [fullCount]
  | cons r rs ih =>
    dsimp only
    obtain ⟨hr_lt_rs, hrs_pw⟩ := List.pairwise_cons.1 hruns_pw
    have hr_ne : r ≠ [] := hruns_ne r (List.mem_cons_self ..)
    have hrs_ne : ∀ u ∈ rs, u ≠ [] := fun u hu ↦ hruns_ne u (List.mem_cons_of_mem _ hu)
    have hr_const : ∀ a ∈ r, ∀ b ∈ r, a k = b k := hruns_const r (List.mem_cons_self ..)
    have hrs_const : ∀ u ∈ rs, ∀ a ∈ u, ∀ b ∈ u, a k = b k :=
      fun u hu ↦ hruns_const u (List.mem_cons_of_mem _ hu)
    simp only [packRunsAux]
    by_cases hheavy : T ≤ r.length
    · simp only [hheavy, ↓reduceIte]
      have hrec := ih [] (by simp; omega) hrs_ne hrs_const (by simp) hrs_pw
      dsimp only at hrec
      obtain ⟨hflat, hne, hpw, hblk, hhvs_pw, _, hhvs_le, hlen_le⟩ := hrec
      set blks := (packRunsAux k T rs []).1
      set hvs := (packRunsAux k T rs []).2
      cases hr_eq : r with
      | nil => exact absurd hr_eq hr_ne
      | cons y ys =>
        dsimp only
        have hy_r : y ∈ r := by rw [hr_eq]; simp
        have hzk : ∀ a ∈ r, a k = y k := fun a ha ↦ hr_const a ha y hy_r
        have hblks_gt : ∀ b ∈ blks, ∀ x ∈ b, y k < x k := by
          intro b hb x hx
          have hx_rs : x ∈ rs.flatten := by
            rw [← List.nil_append rs.flatten, ← hflat]
            exact List.mem_flatten.2 ⟨b, hb, hx⟩
          obtain ⟨u, hu, hxu⟩ := List.mem_flatten.1 hx_rs
          exact hr_lt_rs u hu y hy_r x hxu
        have hhvs_gt : ∀ z ∈ hvs, y k < z := by
          intro z hz
          obtain ⟨w, hw, rfl⟩ := packRunsAux_snd_mem k T rs [] hrs_ne z hz
          obtain ⟨u, hu, hwu⟩ := List.mem_flatten.1 hw
          exact hr_lt_rs u hu y hy_r w hwu
        have hr_full : fullCount T ((y :: ys) :: blks) = fullCount T blks + 1 :=
          fullCount_cons_of_ge (by rwa [← hr_eq])
        cases hemp : acc.isEmpty
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have ha_ne : acc ≠ [] := fun h ↦ by simp [h] at hemp
          have hacc_full : fullCount T (acc :: (y :: ys) :: blks) = fullCount T blks + 1 := by
            rw [fullCount_cons_of_lt hacc_len, hr_full]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [← hr_eq, hflat]
          · intro b hb
            rcases List.mem_cons.1 hb with rfl | hb'
            · exact ha_ne
            · rcases List.mem_cons.1 hb' with rfl | hb''
              · simp
              · exact hne b hb''
          · refine List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 ⟨?_, hpw⟩⟩
            · intro b hb x hx w hw
              rcases List.mem_cons.1 hb with rfl | hb'
              · exact hacc_lt x hx r (List.mem_cons_self ..) w (by rwa [hr_eq])
              · exact (hacc_lt x hx r (List.mem_cons_self ..) y hy_r).trans (hblks_gt b hb' w hw)
            · intro b hb x hx w hw
              have hxk : x k = y k := hzk x (by rwa [hr_eq])
              rw [hxk]; exact hblks_gt b hb w hw
          · intro b hb
            rcases List.mem_cons.1 hb with rfl | hb'
            · left; omega
            · rcases List.mem_cons.1 hb' with rfl | hb''
              · right; exact ⟨y k, List.mem_cons_self .., fun w hw ↦ hzk w (by rwa [hr_eq])⟩
              · rcases hblk b hb'' with hlt | ⟨z, hz, hzc⟩
                · left; exact hlt
                · right; exact ⟨z, List.mem_cons_of_mem _ hz, hzc⟩
          · exact List.pairwise_cons.2 ⟨hhvs_gt, hhvs_pw⟩
          · intro a ha z hz
            rcases List.mem_cons.1 hz with rfl | hz'
            · exact hacc_lt a ha r (List.mem_cons_self ..) y hy_r
            · exact (hacc_lt a ha r (List.mem_cons_self ..) y hy_r).trans (hhvs_gt z hz')
          · simp only [List.length_cons, hacc_full]; omega
          · simp only [List.length_cons, hacc_full]; omega
        · simp only [↓reduceIte]
          have ha_nil : acc = [] := List.isEmpty_iff.1 hemp
          subst ha_nil
          refine ⟨?_, ?_, ?_, ?_, ?_, by simp, ?_, ?_⟩
          · simp [← hr_eq, hflat]
          · intro b hb
            rcases List.mem_cons.1 hb with rfl | hb'
            · simp
            · exact hne b hb'
          · refine List.pairwise_cons.2 ⟨fun b hb x hx w hw ↦ ?_, hpw⟩
            have hxk : x k = y k := hzk x (by rwa [hr_eq])
            rw [hxk]; exact hblks_gt b hb w hw
          · intro b hb
            rcases List.mem_cons.1 hb with rfl | hb'
            · right; exact ⟨y k, List.mem_cons_self .., fun w hw ↦ hzk w (by rwa [hr_eq])⟩
            · rcases hblk b hb' with hlt | ⟨z, hz, hzc⟩
              · left; exact hlt
              · right; exact ⟨z, List.mem_cons_of_mem _ hz, hzc⟩
          · exact List.pairwise_cons.2 ⟨hhvs_gt, hhvs_pw⟩
          · simp only [List.length_cons, hr_full]; omega
          · simp only [List.length_cons, hr_full]; omega
    · simp only [hheavy, ↓reduceIte]
      by_cases hfl : T ≤ (acc ++ r).length
      · simp only [hfl, ↓reduceIte]
        have hrec := ih [] (by simp; omega) hrs_ne hrs_const (by simp) hrs_pw
        dsimp only at hrec
        obtain ⟨hflat, hne, hpw, hblk, hhvs_pw, _, hhvs_le, hlen_le⟩ := hrec
        set blks := (packRunsAux k T rs []).1
        set hvs := (packRunsAux k T rs []).2
        have hacc'_ne : acc ++ r ≠ [] := by intro h; exact hr_ne (List.append_eq_nil_iff.1 h).2
        have hacc'_lt_blks : ∀ b ∈ blks, ∀ x ∈ acc ++ r, ∀ w ∈ b, x k < w k := by
          intro b hb x hx w hw
          have hw_rs : w ∈ rs.flatten := by
            rw [← List.nil_append rs.flatten, ← hflat]
            exact List.mem_flatten.2 ⟨b, hb, hw⟩
          obtain ⟨u, hu, hwu⟩ := List.mem_flatten.1 hw_rs
          rcases List.mem_append.1 hx with hxa | hxr
          · exact hacc_lt x hxa u (List.mem_cons_of_mem _ hu) w hwu
          · exact hr_lt_rs u hu x hxr w hwu
        have hacc'_full : fullCount T ((acc ++ r) :: blks) = fullCount T blks + 1 :=
          fullCount_cons_of_ge hfl
        have hacc_lt_hvs : ∀ a ∈ acc, ∀ z ∈ hvs, a k < z := by
          intro a ha z hz
          obtain ⟨w, hw, rfl⟩ := packRunsAux_snd_mem k T rs [] hrs_ne z hz
          obtain ⟨u, hu, hwu⟩ := List.mem_flatten.1 hw
          exact hacc_lt a ha u (List.mem_cons_of_mem _ hu) w hwu
        refine ⟨?_, ?_, ?_, ?_, hhvs_pw, hacc_lt_hvs, ?_, ?_⟩
        · simp [hflat, List.append_assoc]
        · intro b hb
          rcases List.mem_cons.1 hb with rfl | hb'
          · exact hacc'_ne
          · exact hne b hb'
        · exact List.pairwise_cons.2 ⟨hacc'_lt_blks, hpw⟩
        · intro b hb
          rcases List.mem_cons.1 hb with rfl | hb'
          · left; simp only [List.length_append]; omega
          · exact hblk b hb'
        · rw [hacc'_full]; omega
        · simp only [List.length_cons, hacc'_full]; omega
      · simp only [hfl, ↓reduceIte]
        have hacc'_len : (acc ++ r).length < T := by omega
        have hacc'_lt : ∀ a ∈ acc ++ r, ∀ u ∈ rs, ∀ b ∈ u, a k < b k := by
          intro a ha u hu b hb
          rcases List.mem_append.1 ha with hxa | hxr
          · exact hacc_lt a hxa u (List.mem_cons_of_mem _ hu) b hb
          · exact hr_lt_rs u hu a hxr b hb
        have hrec := ih (acc ++ r) hacc'_len hrs_ne hrs_const hacc'_lt hrs_pw
        dsimp only at hrec
        obtain ⟨hflat, hne, hpw, hblk, hhvs_pw, hacc'_hvs, hhvs_le, hlen_le⟩ := hrec
        refine ⟨?_, hne, hpw, hblk, hhvs_pw, ?_, hhvs_le, hlen_le⟩
        · simpa [List.append_assoc] using hflat
        · intro a ha z hz; exact hacc'_hvs a (List.mem_append_left _ ha) z hz

/-- Linear scan splitting a coordinate-`k`-sorted list at strictly increasing cutpoints `cuts`. -/
private def splitAtCuts {d : ℕ} (k : Fin d) :
    List (Fin d → ℕ) → List ℕ → List (List (Fin d → ℕ))
  | xs, [] => if xs.isEmpty then [] else [xs]
  | xs, c :: cs =>
      let lo := xs.takeWhile (fun a ↦ decide (a k ≤ c))
      let hi := xs.dropWhile (fun a ↦ decide (a k ≤ c))
      if lo.isEmpty then splitAtCuts k hi cs else lo :: splitAtCuts k hi cs

private theorem mem_takeWhile_true {α : Type*} (p : α → Bool) (xs : List α) :
    ∀ a ∈ xs.takeWhile p, p a = true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro a ha
    simp only [List.takeWhile_cons] at ha
    cases hpx : p x
    · simp [hpx] at ha
    · simp only [hpx, ↓reduceIte, List.mem_cons] at ha
      rcases ha with rfl | ha'
      · exact hpx
      · exact ih a ha'

private theorem dropWhile_cons_false {α : Type*} (p : α → Bool) (xs : List α)
    {h : α} {hs : List α} (heq : xs.dropWhile p = h :: hs) :
    p h = false := by
  induction xs with
  | nil => simp at heq
  | cons x xs ih =>
    simp only [List.dropWhile_cons] at heq
    cases hpx : p x
    · simp only [hpx, Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at heq
      rw [← heq.1, hpx]
    · simp only [hpx, ↓reduceIte] at heq
      exact ih heq

private theorem splitAtCuts_spec {d : ℕ} (k : Fin d)
    (xs : List (Fin d → ℕ)) (cuts : List ℕ)
    (hsort : xs.Pairwise (fun a b ↦ a k ≤ b k))
    (hcuts : cuts.Pairwise (· < ·)) :
    (splitAtCuts k xs cuts).flatten = xs ∧
    (∀ seg ∈ splitAtCuts k xs cuts, seg ≠ []) ∧
    (splitAtCuts k xs cuts).length ≤ cuts.length + 1 ∧
    (∀ seg ∈ splitAtCuts k xs cuts, ∀ c ∈ cuts,
      (∀ a ∈ seg, a k ≤ c) ∨ (∀ a ∈ seg, c < a k)) := by
  induction cuts generalizing xs with
  | nil =>
    simp only [splitAtCuts]
    split_ifs with h
    · have hx : xs = [] := List.isEmpty_iff.1 h
      subst hx; simp
    · have hx : xs ≠ [] := fun h0 ↦ h (List.isEmpty_iff.2 h0)
      refine ⟨by simp, fun seg hs ↦ by rw [List.mem_singleton.1 hs]; exact hx, by simp, by simp⟩
  | cons c cs ih =>
    obtain ⟨hc_lt, hcs_pw⟩ := List.pairwise_cons.1 hcuts
    simp only [splitAtCuts]
    set lo := xs.takeWhile (fun a ↦ decide (a k ≤ c))
    set hi := xs.dropWhile (fun a ↦ decide (a k ≤ c))
    have hsplit : lo ++ hi = xs := List.takeWhile_append_dropWhile
    have hpw_app : (lo ++ hi).Pairwise (fun a b ↦ a k ≤ b k) := by rwa [hsplit]
    have hhi_pw : hi.Pairwise (fun a b ↦ a k ≤ b k) := (List.pairwise_append.1 hpw_app).2.1
    have hlo_le : ∀ a ∈ lo, a k ≤ c := fun a ha ↦
      of_decide_eq_true (mem_takeWhile_true _ xs a ha)
    have hhi_gt : ∀ a ∈ hi, c < a k := by
      cases hhi_eq : hi with
      | nil => simp
      | cons h hs =>
        have hnot : decide (h k ≤ c) = false :=
          dropWhile_cons_false (fun a ↦ decide (a k ≤ c)) xs hhi_eq
        have hc_lt_h : c < h k := by
          have := of_decide_eq_false hnot; omega
        intro a ha
        rw [hhi_eq] at hhi_pw
        rcases List.mem_cons.1 ha with rfl | ha'
        · exact hc_lt_h
        · exact lt_of_lt_of_le hc_lt_h ((List.pairwise_cons.1 hhi_pw).1 a ha')
    obtain ⟨hflat, hne, hlen, hnosplit⟩ := ih hi hhi_pw hcs_pw
    split_ifs with hlo
    · have hlo_nil : lo = [] := List.isEmpty_iff.1 hlo
      rw [hlo_nil, List.nil_append] at hsplit
      refine ⟨by rw [hflat, hsplit], hne, by simp; omega, ?_⟩
      intro seg hseg d' hd'
      rcases List.mem_cons.1 hd' with rfl | hd''
      · right
        intro a ha
        have ha_hi : a ∈ hi := by rw [← hflat]; exact List.mem_flatten.2 ⟨seg, hseg, ha⟩
        exact hhi_gt a ha_hi
      · exact hnosplit seg hseg d' hd''
    · have hlo_ne : lo ≠ [] := fun h0 ↦ hlo (List.isEmpty_iff.2 h0)
      refine ⟨by simp [hflat, hsplit], ?_, by simp; omega, ?_⟩
      · intro seg hseg
        rcases List.mem_cons.1 hseg with rfl | hseg'
        · exact hlo_ne
        · exact hne seg hseg'
      · intro seg hseg d' hd'
        rcases List.mem_cons.1 hseg with rfl | hseg'
        · left
          intro a ha
          rcases List.mem_cons.1 hd' with rfl | hd''
          · exact hlo_le a ha
          · exact (hlo_le a ha).trans (hc_lt d' hd'').le
        · rcases List.mem_cons.1 hd' with rfl | hd''
          · right
            intro a ha
            have ha_hi : a ∈ hi := by rw [← hflat]; exact List.mem_flatten.2 ⟨seg, hseg', ha⟩
            exact hhi_gt a ha_hi
          · exact hnosplit seg hseg' d' hd''

/-- Split a list into consecutive nonempty chunks of length at most `s` (`1 ≤ s`). -/
private def chunkBy {α : Type*} (s : ℕ) (hs : 1 ≤ s) (xs : List α) : List (List α) :=
  match xs with
  | [] => []
  | y :: ys => (y :: ys).take s :: chunkBy s hs ((y :: ys).drop s)
termination_by xs.length
decreasing_by
  simp only [List.length_drop, List.length_cons]; omega

private theorem chunkBy_spec {α : Type*} (s : ℕ) (hs : 1 ≤ s) (xs : List α) :
    (chunkBy s hs xs).flatten = xs ∧
    (∀ blk ∈ chunkBy s hs xs, blk ≠ [] ∧ blk.length ≤ s) ∧
    (chunkBy s hs xs).length ≤ xs.length / s + 1 := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | _ n ih =>
    cases xs with
    | nil => simp [chunkBy]
    | cons y ys =>
      rw [chunkBy]
      have hdrop_lt : ((y :: ys).drop s).length < n := by
        simp only [List.length_drop, List.length_cons] at hn ⊢; omega
      obtain ⟨hflat, hblk, hlen⟩ := ih _ hdrop_lt ((y :: ys).drop s) rfl
      refine ⟨by simp [hflat, List.take_append_drop], ?_, ?_⟩
      · intro blk hmem
        rcases List.mem_cons.1 hmem with rfl | hmem'
        · refine ⟨?_, List.length_take_le s (y :: ys)⟩
          intro hemp
          have : ((y :: ys).take s).length = 0 := by simp [hemp]
          simp only [List.length_take, List.length_cons] at this; omega
        · exact hblk blk hmem'
      · simp only [List.length_cons, List.length_drop] at hlen hn ⊢
        by_cases hle : ys.length + 1 ≤ s
        · have hdrop0 : (y :: ys).drop s = [] := List.drop_eq_nil_of_le (by simpa using hle)
          rw [hdrop0, chunkBy]; simp
        · have hdiv : (n - s) / s + 1 = n / s := by
            rw [← Nat.add_div_right (n - s) (by omega), Nat.sub_add_cancel (by omega)]
          rw [hn] at hlen
          omega

private theorem sum_div_le_div_sum {α : Type*} (s : ℕ) (l : List (List α)) :
    (l.map fun seg ↦ seg.length / s).sum ≤ l.flatten.length / s := by
  by_cases hs : s = 0
  · subst hs; simp
  · have hs_pos : 0 < s := Nat.pos_of_ne_zero hs
    rw [Nat.le_div_iff_mul_le hs_pos]
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append, add_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self x.length s) ih

private theorem pairwise_toFinset_disjoint {α : Type*} [DecidableEq α]
    (l : List (List α)) (hnd : l.flatten.Nodup) :
    (l.map List.toFinset).Pairwise Disjoint := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatten_cons, List.nodup_append] at hnd
    obtain ⟨_, hxs_nd, hdisj⟩ := hnd
    simp only [List.map_cons, List.pairwise_cons]
    refine ⟨?_, ih hxs_nd⟩
    intro s hs
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hs
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    have hax : a ∈ x := List.mem_toFinset.1 ha1
    have hay : a ∈ y := List.mem_toFinset.1 ha2
    exact hdisj a hax a (List.mem_flatten.2 ⟨y, hy, hay⟩) rfl

private theorem foldr_union_toFinset {α : Type*} [DecidableEq α] (l : List (List α)) :
    (l.map List.toFinset).foldr (· ∪ ·) ∅ = l.flatten.toFinset := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.foldr_cons, List.flatten_cons, List.toFinset_append, ih]

private theorem pairwise_blocks_of_flatten {α : Type*} {R : α → α → Prop}
    (l : List (List α)) (hpw : l.flatten.Pairwise R) :
    ∀ i₁ i₂ (h₁ : i₁ < l.length) (h₂ : i₂ < l.length), i₁ < i₂ →
      ∀ a ∈ l[i₁], ∀ b ∈ l[i₂], R a b := by
  induction l with
  | nil => intro _ _ h₁; simp at h₁
  | cons x xs ih =>
    simp only [List.flatten_cons, List.pairwise_append] at hpw
    obtain ⟨_, hxs_pw, hcross⟩ := hpw
    intro i₁ i₂ h₁ h₂ hlt a ha b hb
    cases i₁ with
    | zero =>
      cases i₂ with
      | zero => omega
      | succ j₂ =>
        have hj₂ : j₂ < xs.length := Nat.lt_of_succ_lt_succ h₂
        have hb' : b ∈ xs.flatten := List.mem_flatten.2 ⟨xs[j₂]'hj₂, List.getElem_mem hj₂, hb⟩
        exact hcross a ha b hb'
    | succ j₁ =>
      cases i₂ with
      | zero => omega
      | succ j₂ =>
        exact ih hxs_pw j₁ j₂ (Nat.lt_of_succ_lt_succ h₁) (Nat.lt_of_succ_lt_succ h₂)
          (Nat.lt_of_succ_lt_succ hlt) a ha b hb

/-! ### Computable `SumsetProg` coordinate partition builder -/

/-- Build a coordinate-`k` block partition of `(A, B)` with parameter `g`, charging explicit
sorting and linear-scan steps in `SumsetProg d` (zero sparse-sumset queries). -/
noncomputable def buildCoordPartition (d k : ℕ) (hk : k < d)
    (A B : Finset (Fin d → ℕ)) (t g : ℕ) :
    SumsetProg d (List (Finset (Fin d → ℕ)) × List (Finset (Fin d → ℕ))) :=
  if g ≤ 6 then do
    let _ ← chargeSteps (d := d) (A.card + B.card + 1)
    pure (if A.Nonempty then [A] else [], if B.Nonempty then [B] else [])
  else do
    let _ ← chargeSteps (d := d)
      ((A.card + B.card + 1) * (Nat.log 2 (A.card + B.card + 2) + 2) + g)
    let sortedA := sortListByCoord ⟨k, hk⟩ A.toList
    let sortedB := sortListByCoord ⟨k, hk⟩ B.toList
    let runsB := groupByCoord ⟨k, hk⟩ sortedB
    let T := 6 * B.card / g + 1
    let (rawB, heavyVals) := packRunsAux ⟨k, hk⟩ T runsB []
    let cuts := ((heavyVals.filter (· ≤ t)).map (t - ·)).reverse
    let segsA := splitAtCuts ⟨k, hk⟩ sortedA cuts
    let sA := A.card / (g / 2) + 1
    let rawA := (segsA.map (chunkBy sA (Nat.succ_pos _))).flatten
    pure (rawA.map List.toFinset, rawB.map List.toFinset)

/-- Cost bound of `buildCoordPartition`: at most
`(|A| + |B| + 1) * (⌊log₂(|A| + |B| + 2)⌋ + 2) + g` elementary steps and zero sumset queries. -/
theorem buildCoordPartition_cost_le (d k : ℕ) (hk : k < d)
    (convCost : Finset (Fin d → ℕ) → Finset (Fin d → ℕ) → ℕ → ℝ)
    (A B : Finset (Fin d → ℕ)) (t g : ℕ) :
    costProg (sumsetWeightOf convCost) (buildCoordPartition d k hk A B t g) ≤
      ((A.card + B.card + 1 : ℕ) : ℝ) * ((Nat.log 2 (A.card + B.card + 2) + 2 : ℕ) : ℝ) +
        (g : ℝ) := by
  unfold buildCoordPartition
  by_cases hg : g ≤ 6
  · simp only [hg, ↓reduceIte, costProg_bind, costProg_chargeSteps, costProg_pure, add_zero]
    have h1 : A.card + B.card + 1 ≤
        (A.card + B.card + 1) * (Nat.log 2 (A.card + B.card + 2) + 2) + g := by
      have : 1 ≤ Nat.log 2 (A.card + B.card + 2) + 2 := by omega
      nlinarith
    exact_mod_cast h1
  · simp only [hg, ↓reduceIte, costProg_bind, costProg_chargeSteps, costProg_pure, add_zero]
    push_cast
    exact le_rfl

/-- Correctness of `buildCoordPartition`: for every `g ≥ 1`, its output is a valid
`CoordPartition d k hk A B t g`. -/
theorem buildCoordPartition_valid (d k : ℕ) (hk : k < d)
    (A B : Finset (Fin d → ℕ)) (t g : ℕ) (hg : 1 ≤ g) :
    ∃ P : CoordPartition d k hk A B t g,
      evalProg (buildCoordPartition d k hk A B t g) = (P.blocksA, P.blocksB) := by
  unfold buildCoordPartition
  by_cases hgle : g ≤ 6
  · simp only [hgle, ↓reduceIte, evalProg_bind, evalProg_pure]
    refine ⟨{
      blocksA := if A.Nonempty then [A] else []
      blocksB := if B.Nonempty then [B] else []
      nonemptyA := fun i hi ↦ by
        split_ifs at hi ⊢ with hA
        · simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi; exact hA
        · simp at hi
      nonemptyB := fun j hj ↦ by
        split_ifs at hj ⊢ with hB
        · simp only [List.length_singleton, Nat.lt_one_iff] at hj; subst hj; exact hB
        · simp at hj
      disjointA := by split_ifs <;> simp
      disjointB := by split_ifs <;> simp
      unionA := by
        split_ifs with hA
        · simp
        · simp [Finset.not_nonempty_iff_eq_empty.1 hA]
      unionB := by
        split_ifs with hB
        · simp
        · simp [Finset.not_nonempty_iff_eq_empty.1 hB]
      lenA_le := by split_ifs <;> simp; omega
      lenB_le := by split_ifs <;> simp; omega
      prop1 := fun i₁ i₂ h₁ h₂ hlt ↦ by
        split_ifs at h₁ h₂ <;> simp at h₁ h₂; omega
      prop2 := fun j₁ j₂ h₁ h₂ hlt ↦ by
        split_ifs at h₁ h₂ <;> simp at h₁ h₂; omega
      prop3 := fun i hi ↦ by
        split_ifs at hi ⊢ with hA
        · simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
          simp only [List.getElem_cons_zero]
          have hmul : A.card * g ≤ 6 * A.card := by nlinarith
          have hdiv : A.card ≤ 6 * A.card / g := (Nat.le_div_iff_mul_le (by omega)).2 hmul
          omega
        · simp at hi
      prop4 := fun j hj ↦ by
        split_ifs at hj ⊢ with hB
        · simp only [List.length_singleton, Nat.lt_one_iff] at hj; subst hj
          simp only [List.getElem_cons_zero]
          left
          have hmul : B.card * g ≤ 12 * B.card := by nlinarith
          have hdiv : B.card ≤ 12 * B.card / g := (Nat.le_div_iff_mul_le (by omega)).2 hmul
          omega
        · simp at hj
    }, rfl⟩
  · simp only [hgle, ↓reduceIte, evalProg_bind, evalProg_pure]
    have hg7 : 7 ≤ g := by omega
    set sortedA := sortListByCoord ⟨k, hk⟩ A.toList
    set sortedB := sortListByCoord ⟨k, hk⟩ B.toList
    have hpermA : sortedA.Perm A.toList := sortListByCoord_perm ⟨k, hk⟩ A.toList
    have hpermB : sortedB.Perm B.toList := sortListByCoord_perm ⟨k, hk⟩ B.toList
    have hndA : sortedA.Nodup := hpermA.nodup_iff.2 A.nodup_toList
    have hndB : sortedB.Nodup := hpermB.nodup_iff.2 B.nodup_toList
    have hlenA : sortedA.length = A.card := by rw [hpermA.length_eq, Finset.length_toList]
    have hlenB : sortedB.length = B.card := by rw [hpermB.length_eq, Finset.length_toList]
    have hpwA : sortedA.Pairwise (fun a b ↦ a ⟨k, hk⟩ ≤ b ⟨k, hk⟩) :=
      sortListByCoord_pairwise ⟨k, hk⟩ A.toList
    have hpwB : sortedB.Pairwise (fun a b ↦ a ⟨k, hk⟩ ≤ b ⟨k, hk⟩) :=
      sortListByCoord_pairwise ⟨k, hk⟩ B.toList
    set runsB := groupByCoord ⟨k, hk⟩ sortedB
    obtain ⟨hrB_flat, hrB_ne, hrB_const, hrB_pw⟩ := groupByCoord_spec ⟨k, hk⟩ sortedB hpwB
    set T := 6 * B.card / g + 1
    have hT : 1 ≤ T := Nat.succ_pos _
    have hpack := packRunsAux_spec ⟨k, hk⟩ T hT runsB [] (by simp; omega) hrB_ne hrB_const
      (by simp) hrB_pw
    dsimp only at hpack
    obtain ⟨hrawB_flat, hrawB_ne, hrawB_pw, hrawB_blk, hhvs_pw, _, hhvs_le, hrawB_len⟩ := hpack
    set rawB := (packRunsAux ⟨k, hk⟩ T runsB []).1
    set heavyVals := (packRunsAux ⟨k, hk⟩ T runsB []).2
    rw [List.nil_append, hrB_flat] at hrawB_flat
    have hfull_le : fullCount T rawB ≤ g / 6 := by
      have hmul := fullCount_mul_le_flatten T rawB
      rw [hrawB_flat, hlenB] at hmul
      by_cases hB0 : B.card = 0
      · rw [hB0] at hmul
        have : fullCount T rawB = 0 := by nlinarith
        omega
      · have hgt : 6 * B.card < g * T := by
          have hdm := Nat.div_add_mod (6 * B.card) g
          have hmod := Nat.mod_lt (6 * B.card) (by omega : 0 < g)
          dsimp only [T]; nlinarith
        by_cases hf0 : fullCount T rawB = 0
        · omega
        · have h1 : fullCount T rawB * (6 * B.card) < fullCount T rawB * (g * T) :=
            Nat.mul_lt_mul_of_pos_left hgt (by omega)
          have h2 : fullCount T rawB * (g * T) ≤ g * B.card := by
            have := Nat.mul_le_mul_left g hmul; linarith
          have h3 : fullCount T rawB * 6 < g := by nlinarith
          omega
    have hhvs_card_le : heavyVals.length ≤ g / 6 := hhvs_le.trans hfull_le
    set cuts := ((heavyVals.filter (· ≤ t)).map (t - ·)).reverse
    have hcuts_len : cuts.length ≤ g / 6 := by
      dsimp only [cuts]
      rw [List.length_reverse, List.length_map]
      exact (List.length_filter_le _ _).trans hhvs_card_le
    have hcuts_pw : cuts.Pairwise (· < ·) := by
      dsimp only [cuts]
      rw [List.pairwise_reverse, List.pairwise_map]
      have haux : ∀ l : List ℕ, l.Pairwise (· < ·) → (∀ z ∈ l, z ≤ t) →
          l.Pairwise (fun a b ↦ t - b < t - a) := by
        intro l hpw hle
        induction l with
        | nil => simp
        | cons x xs ihf =>
          obtain ⟨hx_lt, hxs_pw⟩ := List.pairwise_cons.1 hpw
          refine List.pairwise_cons.2 ⟨fun y hy ↦ ?_, ihf hxs_pw (fun z hz ↦ hle z (.tail _ hz))⟩
          have hxt := hle x (List.mem_cons_self ..)
          have hyt := hle y (List.mem_cons_of_mem _ hy)
          have hxy := hx_lt y hy
          omega
      exact haux (heavyVals.filter (· ≤ t)) (hhvs_pw.filter _)
        (fun z hz ↦ of_decide_eq_true (List.mem_filter.1 hz).2)
    set segsA := splitAtCuts ⟨k, hk⟩ sortedA cuts
    obtain ⟨hsegs_flat, hsegs_ne, hsegs_len, hsegs_nosplit⟩ :=
      splitAtCuts_spec ⟨k, hk⟩ sortedA cuts hpwA hcuts_pw
    set sA := A.card / (g / 2) + 1
    have hsA : 1 ≤ sA := Nat.succ_pos _
    set rawA := (segsA.map (chunkBy sA hsA)).flatten
    have hrawA_flat : rawA.flatten = sortedA := by
      have h1 : ∀ l : List (List (Fin d → ℕ)), ((l.map (chunkBy sA hsA)).flatten).flatten =
          l.flatten := by
        intro l
        induction l with
        | nil => simp
        | cons seg segs ihs =>
          simp only [List.map_cons, List.flatten_cons, List.flatten_append, ihs,
            (chunkBy_spec sA hsA seg).1]
      rw [h1 segsA, hsegs_flat]
    have hrawA_ne : ∀ blk ∈ rawA, blk ≠ [] := by
      intro blk hblk
      obtain ⟨ch, hch, hmem⟩ := List.mem_flatten.1 hblk
      obtain ⟨seg, _, rfl⟩ := List.mem_map.1 hch
      exact ((chunkBy_spec sA hsA seg).2.1 blk hmem).1
    have hrawA_card_le : ∀ blk ∈ rawA, blk.length ≤ sA := by
      intro blk hblk
      obtain ⟨ch, hch, hmem⟩ := List.mem_flatten.1 hblk
      obtain ⟨seg, _, rfl⟩ := List.mem_map.1 hch
      exact ((chunkBy_spec sA hsA seg).2.1 blk hmem).2
    have hrawA_len_le : rawA.length ≤ g := by
      have hsum_ch : rawA.length ≤ (segsA.map fun seg ↦ seg.length / sA).sum + segsA.length := by
        dsimp only [rawA]
        clear hsegs_flat hsegs_ne hsegs_len hsegs_nosplit hrawA_flat hrawA_ne hrawA_card_le
        induction segsA with
        | nil => simp
        | cons seg segs ihs =>
          simp only [List.map_cons, List.flatten_cons, List.length_append, List.sum_cons,
            List.length_cons]
          have h1 := (chunkBy_spec sA hsA seg).2.2
          omega
      have hdiv_sum : (segsA.map fun seg ↦ seg.length / sA).sum ≤ A.card / sA := by
        have := sum_div_le_div_sum sA segsA
        rwa [hsegs_flat, hlenA] at this
      have hAdiv_le : A.card / sA ≤ g / 2 := by
        have hgt : A.card < (g / 2) * sA := by
          have hdm := Nat.div_add_mod A.card (g / 2)
          have hmod := Nat.mod_lt A.card (by omega : 0 < g / 2)
          dsimp only [sA]; nlinarith
        have h1 : A.card / sA * sA ≤ A.card := Nat.div_mul_le_self A.card sA
        have h2 : A.card / sA < g / 2 := by nlinarith
        omega
      have hsegs_len' : segsA.length ≤ cuts.length + 1 := hsegs_len
      omega
    have hsA_le : sA ≤ 6 * A.card / g + 1 := by
      have h3g : g ≤ 6 * (g / 2) := by omega
      have hmul : (A.card / (g / 2)) * g ≤ 6 * A.card := by
        calc
          (A.card / (g / 2)) * g ≤ (A.card / (g / 2)) * (6 * (g / 2)) :=
            Nat.mul_le_mul_left _ h3g
          _ = 6 * ((A.card / (g / 2)) * (g / 2)) := by ring
          _ ≤ 6 * A.card := Nat.mul_le_mul_left 6 (Nat.div_mul_le_self A.card (g / 2))
      have hdiv := (Nat.le_div_iff_mul_le (by omega : 0 < g)).2 hmul
      dsimp only [sA]; omega
    have hrawA_nosplit : ∀ blk ∈ rawA, ∀ c ∈ cuts,
        (∀ a ∈ blk, a ⟨k, hk⟩ ≤ c) ∨ (∀ a ∈ blk, c < a ⟨k, hk⟩) := by
      intro blk hblk c hc
      obtain ⟨ch, hch, hmem⟩ := List.mem_flatten.1 hblk
      obtain ⟨seg, hseg, rfl⟩ := List.mem_map.1 hch
      have hsub : ∀ a ∈ blk, a ∈ seg := fun a ha ↦ by
        rw [← (chunkBy_spec sA hsA seg).1]
        exact List.mem_flatten.2 ⟨blk, hmem, ha⟩
      rcases hsegs_nosplit seg hseg c hc with h1 | h2
      · left; exact fun a ha ↦ h1 a (hsub a ha)
      · right; exact fun a ha ↦ h2 a (hsub a ha)
    refine ⟨{
      blocksA := rawA.map List.toFinset
      blocksB := rawB.map List.toFinset
      nonemptyA := fun i hi ↦ by
        rw [List.length_map] at hi
        rw [List.getElem_map]
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (hrawA_ne rawA[i] (List.getElem_mem hi))
        exact ⟨x, List.mem_toFinset.2 hx⟩
      nonemptyB := fun j hj ↦ by
        rw [List.length_map] at hj
        rw [List.getElem_map]
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (hrawB_ne rawB[j] (List.getElem_mem hj))
        exact ⟨x, List.mem_toFinset.2 hx⟩
      disjointA := pairwise_toFinset_disjoint rawA (by rwa [hrawA_flat])
      disjointB := pairwise_toFinset_disjoint rawB (by rwa [hrawB_flat])
      unionA := by
        rw [foldr_union_toFinset, hrawA_flat]
        ext x; simp [hpermA.mem_iff]
      unionB := by
        rw [foldr_union_toFinset, hrawB_flat]
        ext x; simp [hpermB.mem_iff]
      lenA_le := by rw [List.length_map]; exact hrawA_len_le
      lenB_le := by rw [List.length_map]; omega
      prop1 := fun i₁ i₂ h₁ h₂ hlt a₁ ha₁ a₂ ha₂ ↦ by
        rw [List.length_map] at h₁ h₂
        rw [List.getElem_map, List.mem_toFinset] at ha₁ ha₂
        exact pairwise_blocks_of_flatten rawA (by rwa [hrawA_flat]) i₁ i₂ h₁ h₂ hlt a₁ ha₁ a₂ ha₂
      prop2 := fun j₁ j₂ h₁ h₂ hlt b₁ hb₁ b₂ hb₂ ↦ by
        rw [List.length_map] at h₁ h₂
        rw [List.getElem_map, List.mem_toFinset] at hb₁ hb₂
        exact List.pairwise_iff_getElem.1 hrawB_pw j₁ j₂ h₁ h₂ hlt b₁ hb₁ b₂ hb₂
      prop3 := fun i hi ↦ by
        rw [List.length_map] at hi
        rw [List.getElem_map]
        have hle := List.toFinset_card_le rawA[i]
        have hlen := hrawA_card_le rawA[i] (List.getElem_mem hi)
        exact (hle.trans hlen).trans hsA_le
      prop4 := fun j hj ↦ by
        rw [List.length_map] at hj
        rw [List.getElem_map]
        rcases hrawB_blk rawB[j] (List.getElem_mem hj) with hlight | ⟨z, hz, hconst⟩
        · left
          have hle := List.toFinset_card_le rawB[j]
          have h2T : 2 * T ≤ 12 * B.card / g + 2 := by
            have hmul : 2 * (6 * B.card / g) * g ≤ 12 * B.card := by
              have h1 := Nat.div_mul_le_self (6 * B.card) g
              linarith
            have hdiv := (Nat.le_div_iff_mul_le (by omega : 0 < g)).2 hmul
            dsimp only [T]; omega
          omega
        · right
          refine ⟨fun b₁ hb₁ b₂ hb₂ ↦ ?_, fun i hi ↦ ?_⟩
          · rw [List.mem_toFinset] at hb₁ hb₂
            rw [hconst b₁ hb₁, hconst b₂ hb₂]
          · rw [List.length_map] at hi
            rw [List.getElem_map]
            by_cases hzt : z ≤ t
            · have hcut : t - z ∈ cuts := by
                dsimp only [cuts]
                rw [List.mem_reverse, List.mem_map]
                exact ⟨z, List.mem_filter.2 ⟨hz, decide_eq_true hzt⟩, rfl⟩
              rcases hrawA_nosplit rawA[i] (List.getElem_mem hi) (t - z) hcut with h1 | h2
              · left
                intro a ha b hb
                rw [List.mem_toFinset] at ha hb
                have := h1 a ha; rw [hconst b hb]; omega
              · right
                intro a ha b hb
                rw [List.mem_toFinset] at ha hb
                have := h2 a ha; rw [hconst b hb]; omega
            · right
              intro a _ b hb
              rw [List.mem_toFinset] at hb
              rw [hconst b hb]; omega
    }, rfl⟩

end Papers.arxiv_2410_21942
