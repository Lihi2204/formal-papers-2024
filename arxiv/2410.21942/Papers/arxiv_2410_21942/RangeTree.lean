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
import Mathlib.Tactic.Ring

/-!
# Orthogonal Range Trees, Capped Dominance Reporting, and the `main.tex:508` Counterexample

Provides two components supporting Section 4.1 (`thm:prefix-sumset-high-dim`, `main.tex:498-551`):

1. **Counterexample (`range_search_not_le_card_C_counterexample`)**:
   Demonstrates that the preprocessing claim at `main.tex:508` — that retaining all $a \in A$
   having some $b \in B$ with $a + b \in [0 \dots t]^k \times [0 \dots \infty)^{d - k}$ (and
   symmetrically for $B$) ensures $|A|, |B| \le |C|$ — does not hold for $k \ge 2$: on the
   anti-diagonal sets $A = \{(i, m - i)\}_{i=0}^m$ and $B = \{(m - i, i)\}_{i=0}^m$ with
   $t = m \ge 1$, every point of $A$ and $B$ has a valid partner in $[0 \dots m]^2$, yet
   $|C| = 1$ while $|A| = |B| = m + 1$.
2. **$k$-Dimensional Orthogonal Range Tree and Capped Reporting (`RangeTree`,
   `buildRangeTree`, `queryRangeTree`, `rangeReportCapped`)**:
   An explicit computable $k$-dimensional orthogonal range tree supporting dominance reporting
   with a pair cap `cap` in time $O((|A| + |B| + 1) \cdot (\lfloor \log_2(|A| + 2) \rfloor + 2)^k
   + \mathrm{cap})$, repairing the `main.tex:508` step in the proof of Theorem 4.1 without adding
   any hypotheses.
-/

public section

namespace Papers.arxiv_2410_21942

open scoped Pointwise

/-! ### Counterexample to the `main.tex:508` preprocessing claim for `k ≥ 2` -/

private def antiDiagVec (m r : ℕ) : Fin 2 → ℕ :=
  fun i ↦ if i.val = 0 then r else m - r

private theorem antiDiagVec_inj (m : ℕ) : Function.Injective (antiDiagVec m) := by
  intro r₁ r₂ h
  have := congrFun h 0
  simpa [antiDiagVec] using this

/-- **Formalization Note Counterexample (`main.tex:508`)**:
For every $m \ge 1$, there exist sets $A, B \subseteq [0 \dots m]^2$ of cardinality $m + 1$ such
that every $a \in A$ has some $b \in B$ with $a + b \in [0 \dots m]^2$ and every $b \in B$ has
some $a \in A$ with $a + b \in [0 \dots m]^2$, yet $C = (A + B) \cap [0 \dots m]^2$ has
cardinality $1 < m + 1 = |A| = |B|$. Thus orthogonal range pruning does not ensure
$|A|, |B| \le |C|$ in dimension $k \ge 2$. -/
theorem range_search_not_le_card_C_counterexample (m : ℕ) (hm : 1 ≤ m) :
    ∃ A B : Finset (Fin 2 → ℕ),
      A ⊆ box 2 m ∧ B ⊆ box 2 m ∧
      (∀ a ∈ A, ∃ b ∈ B, a + b ∈ box 2 m) ∧
      (∀ b ∈ B, ∃ a ∈ A, a + b ∈ box 2 m) ∧
      A.card = m + 1 ∧ B.card = m + 1 ∧
      (prefixRestrict 2 2 m (A + B)).card = 1 ∧
      (prefixRestrict 2 2 m (A + B)).card < A.card := by
  let A : Finset (Fin 2 → ℕ) := (Finset.range (m + 1)).image (antiDiagVec m)
  let B : Finset (Fin 2 → ℕ) :=
    (Finset.range (m + 1)).image (fun r ↦ antiDiagVec m (m - r))
  have hA_sub : A ⊆ box 2 m := by
    intro a ha
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 ha
    have hrm : r ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
    refine mem_box_iff.2 fun i ↦ ?_
    fin_cases i <;> simp [antiDiagVec, hrm]
  have hB_sub : B ⊆ box 2 m := by
    intro b hb
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hb
    have hrm : r ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
    refine mem_box_iff.2 fun i ↦ ?_
    fin_cases i <;> simp [antiDiagVec]
  have hpair : ∀ r ≤ m, antiDiagVec m r + antiDiagVec m (m - r) = fun _ : Fin 2 ↦ m := by
    intro r hrm
    ext i
    fin_cases i
    · simp [antiDiagVec]; omega
    · simp [antiDiagVec]
  have hA_partner : ∀ a ∈ A, ∃ b ∈ B, a + b ∈ box 2 m := by
    intro a ha
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 ha
    have hrm : r ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
    refine ⟨antiDiagVec m (m - r), Finset.mem_image.2 ⟨r, hr, rfl⟩, ?_⟩
    rw [hpair r hrm]
    exact mem_box_iff.2 fun _ ↦ le_rfl
  have hB_partner : ∀ b ∈ B, ∃ a ∈ A, a + b ∈ box 2 m := by
    intro b hb
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hb
    have hrm : r ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
    refine ⟨antiDiagVec m r, Finset.mem_image.2 ⟨r, hr, rfl⟩, ?_⟩
    rw [hpair r hrm]
    exact mem_box_iff.2 fun _ ↦ le_rfl
  have hA_card : A.card = m + 1 := by
    rw [Finset.card_image_of_injective _ (antiDiagVec_inj m), Finset.card_range]
  have hB_card : B.card = m + 1 := by
    have hinj : Set.InjOn (fun r ↦ antiDiagVec m (m - r)) (Finset.range (m + 1) : Set ℕ) := by
      intro r₁ hr₁ r₂ hr₂ h
      have h1 : r₁ ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr₁)
      have h2 : r₂ ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr₂)
      have hsub := antiDiagVec_inj m h
      omega
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hC_eq : prefixRestrict 2 2 m (A + B) = {fun _ : Fin 2 ↦ m} := by
    rw [prefixRestrict_full]
    ext z
    simp only [Finset.mem_inter, Finset.mem_add, Finset.mem_singleton, mem_box_iff]
    constructor
    · rintro ⟨⟨a, ha, b, hb, rfl⟩, hbox⟩
      obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨r₂, hr₂, rfl⟩ := Finset.mem_image.1 hb
      have h1 : r₁ ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr₁)
      have h2 : r₂ ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr₂)
      have hc0 : r₁ + (m - r₂) ≤ m := by
        simpa [antiDiagVec] using hbox 0
      have hc1 : (m - r₁) + (m - (m - r₂)) ≤ m := by
        simpa [antiDiagVec] using hbox 1
      have heq : r₁ = r₂ := by omega
      subst heq
      exact hpair r₁ h1
    · rintro rfl
      refine ⟨⟨antiDiagVec m 0, Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), rfl⟩,
        antiDiagVec m (m - 0), Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), rfl⟩,
        hpair 0 (Nat.zero_le m)⟩, fun _ ↦ le_rfl⟩
  have hC_card : (prefixRestrict 2 2 m (A + B)).card = 1 := by
    rw [hC_eq, Finset.card_singleton]
  exact ⟨A, B, hA_sub, hB_sub, hA_partner, hB_partner, hA_card, hB_card, hC_card, by omega⟩

/-! ### $k$-Dimensional orthogonal range tree for capped dominance reporting -/

/-- A `k`-dimensional orthogonal range tree over `d`-dimensional vectors (`0 ≤ k ≤ d`).
At dimension `0`, stores a flat list of points. At dimension `k + 1`, partitions points by
coordinate `k` into left and right balanced subtrees while storing a `k`-dimensional secondary
range tree `leftSub` on the points of `left`. -/
inductive RangeTree (d : ℕ) : ℕ → Type where
  /-- Base 0-dimensional range tree storing points directly. -/
  | base (pts : List (Fin d → ℕ)) : RangeTree d 0
  /-- Leaf node at dimension `k + 1` (at most one point). -/
  | leaf {k : ℕ} (pts : List (Fin d → ℕ)) : RangeTree d (k + 1)
  /-- Internal node at dimension `k + 1` splitting by coordinate `k` with `maxLeft ≤ minRight`
  and secondary `k`-dimensional tree `leftSub` on `left`. -/
  | node {k : ℕ} (maxLeft minRight : ℕ)
      (left right : RangeTree d (k + 1)) (leftSub : RangeTree d k) : RangeTree d (k + 1)

/-- All points stored in a `RangeTree d k`. -/
def RangeTree.points {d : ℕ} : {k : ℕ} → RangeTree d k → List (Fin d → ℕ)
  | 0, .base pts => pts
  | _ + 1, .leaf pts => pts
  | _ + 1, .node _ _ left right _ => left.points ++ right.points

/-- Height of the primary binary tree of a `RangeTree d k`. -/
def RangeTree.height {d : ℕ} : {k : ℕ} → RangeTree d k → ℕ
  | 0, .base _ => 0
  | _ + 1, .leaf _ => 0
  | _ + 1, .node _ _ left right _ => max left.height right.height + 1

/-- Maximum height across the primary tree and all nested secondary structures. -/
def RangeTree.maxHeight {d : ℕ} : {k : ℕ} → RangeTree d k → ℕ
  | 0, .base _ => 0
  | _ + 1, .leaf _ => 0
  | _ + 1, .node _ _ left right leftSub =>
      max (max left.height right.height + 1)
        (max (max left.maxHeight right.maxHeight) leftSub.maxHeight)

/-- Structural validity invariant of a `RangeTree d k` for `k ≤ d`. -/
def RangeTree.Valid {d : ℕ} : {k : ℕ} → k ≤ d → RangeTree d k → Prop
  | 0, _, .base _ => True
  | _ + 1, _, .leaf pts => pts.length ≤ 1
  | k + 1, hk, .node maxLeft minRight left right leftSub =>
      left.Valid hk ∧ right.Valid hk ∧ leftSub.Valid (Nat.le_of_succ_le hk) ∧
      leftSub.points.Perm left.points ∧
      (∀ x ∈ left.points, x ⟨k, hk⟩ ≤ maxLeft) ∧
      (∀ x ∈ right.points, minRight ≤ x ⟨k, hk⟩) ∧
      maxLeft ≤ minRight

private theorem RangeTree.height_le_maxHeight {d : ℕ} :
    {k : ℕ} → (tr : RangeTree d k) → tr.height ≤ tr.maxHeight
  | 0, .base _ => le_rfl
  | _ + 1, .leaf _ => le_rfl
  | _ + 1, .node _ _ _ _ _ => le_max_left _ _

private def sortByCoord {d : ℕ} (k : Fin d) (pts : List (Fin d → ℕ)) : List (Fin d → ℕ) :=
  pts.mergeSort (fun a b ↦ decide (a k ≤ b k))

private theorem sortByCoord_perm {d : ℕ} (k : Fin d) (pts : List (Fin d → ℕ)) :
    (sortByCoord k pts).Perm pts :=
  List.mergeSort_perm pts _

private theorem sortByCoord_length {d : ℕ} (k : Fin d) (pts : List (Fin d → ℕ)) :
    (sortByCoord k pts).length = pts.length :=
  (sortByCoord_perm k pts).length_eq

private theorem sortByCoord_pairwise {d : ℕ} (k : Fin d) (pts : List (Fin d → ℕ)) :
    (sortByCoord k pts).Pairwise (fun a b ↦ a k ≤ b k) := by
  have hp := List.pairwise_mergeSort (le := fun a b : Fin d → ℕ ↦ decide (a k ≤ b k))
    (fun a b c hab hbc ↦ decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
    (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    pts
  exact hp.imp fun h ↦ of_decide_eq_true h

/-- Recursive builder for a `k + 1`-dimensional range tree from a coordinate-`k`-sorted list. -/
private def buildSorted {d : ℕ} (k : ℕ) (hk : k < d) (buildLower : List (Fin d → ℕ) →
    SumsetProg d (RangeTree d k)) (pts : List (Fin d → ℕ)) :
    SumsetProg d (RangeTree d (k + 1)) :=
  if hlen : pts.length ≤ 1 then do
    let _ ← chargeSteps (d := d) 1
    pure (.leaf pts)
  else
    let mid := pts.length / 2
    let leftPts := pts.take mid
    let rightPts := pts.drop mid
    let maxL := (leftPts.getLast (by
      intro hemp; have : leftPts.length = 0 := by simp [hemp]
      simp only [leftPts, mid, List.length_take] at this; omega)) ⟨k, hk⟩
    let minR := (rightPts.head (by
      intro hemp; have : rightPts.length = 0 := by simp [hemp]
      simp only [rightPts, mid, List.length_drop] at this; omega)) ⟨k, hk⟩
    do
      let _ ← chargeSteps (d := d) (pts.length + 1)
      let left ← buildSorted k hk buildLower leftPts
      let right ← buildSorted k hk buildLower rightPts
      let leftSub ← buildLower leftPts
      pure (.node maxL minR left right leftSub)
termination_by pts.length
decreasing_by
  · simp only [List.length_take]; omega
  · simp only [List.length_drop]; omega

/-- Build a `k`-dimensional orthogonal range tree on `pts : List (Fin d → ℕ)` (`k ≤ d`),
charging sorting and tree construction steps explicitly in `SumsetProg d`. -/
def buildRangeTree (d : ℕ) : (k : ℕ) → k ≤ d → List (Fin d → ℕ) → SumsetProg d (RangeTree d k)
  | 0, _, pts => do
      let _ ← chargeSteps (d := d) (pts.length + 1)
      pure (.base pts)
  | k + 1, hk, pts => do
      let _ ← chargeSteps (d := d) (pts.length * (Nat.log 2 (pts.length + 2) + 1) + 1)
      let sorted := sortByCoord ⟨k, hk⟩ pts
      buildSorted k hk (buildRangeTree d k (Nat.le_of_succ_le hk)) sorted

private theorem buildSorted_points {d : ℕ} (k : ℕ) (hk : k < d)
    (buildLower : List (Fin d → ℕ) → SumsetProg d (RangeTree d k))
    (pts : List (Fin d → ℕ)) :
    (evalProg (buildSorted k hk buildLower pts)).points = pts := by
  induction hn : pts.length using Nat.strong_induction_on generalizing pts with
  | _ n ih =>
    rw [buildSorted]
    split_ifs with hlen
    · simp [RangeTree.points]
    · simp only [evalProg_bind, evalProg_pure, RangeTree.points]
      have hL : (pts.take (pts.length / 2)).length < n := by rw [List.length_take]; omega
      have hR : (pts.drop (pts.length / 2)).length < n := by rw [List.length_drop]; omega
      rw [ih _ hL _ rfl, ih _ hR _ rfl, List.take_append_drop]

/-- The points stored in `evalProg (buildRangeTree d k hk pts)` are a permutation of `pts`. -/
theorem buildRangeTree_points_perm (d k : ℕ) (hk : k ≤ d) (pts : List (Fin d → ℕ)) :
    (evalProg (buildRangeTree d k hk pts)).points.Perm pts := by
  cases k with
  | zero => simp [buildRangeTree, RangeTree.points]
  | succ k =>
    simp only [buildRangeTree, evalProg_bind]
    rw [buildSorted_points]
    exact sortByCoord_perm ⟨k, hk⟩ pts

private theorem clog_split_le {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ (n + 1) / 2) :
    Nat.clog 2 (max m 1) + 1 ≤ Nat.clog 2 n := by
  rw [Nat.clog_of_one_lt Nat.one_lt_two (by omega : 1 < n)]
  exact Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1

private theorem height_buildSorted_le {d : ℕ} (k : ℕ) (hk : k < d)
    (buildLower : List (Fin d → ℕ) → SumsetProg d (RangeTree d k))
    (pts : List (Fin d → ℕ)) :
    (evalProg (buildSorted k hk buildLower pts)).height ≤ Nat.clog 2 (max pts.length 1) := by
  induction hn : pts.length using Nat.strong_induction_on generalizing pts with
  | _ n ih =>
    rw [buildSorted]
    split_ifs with hlen
    · simp [RangeTree.height]
    · simp only [evalProg_bind, evalProg_pure, RangeTree.height]
      have hLlen : (pts.take (pts.length / 2)).length = n / 2 := by rw [List.length_take, hn]; omega
      have hRlen : (pts.drop (pts.length / 2)).length = n - n / 2 := by rw [List.length_drop, hn]
      have hL := ih _ (by omega) (pts.take (pts.length / 2)) rfl
      have hR := ih _ (by omega) (pts.drop (pts.length / 2)) rfl
      have h1 : Nat.clog 2 (max (pts.take (pts.length / 2)).length 1) + 1 ≤ Nat.clog 2 n :=
        clog_split_le (by omega) (by omega)
      have h2 : Nat.clog 2 (max (pts.drop (pts.length / 2)).length 1) + 1 ≤ Nat.clog 2 n :=
        clog_split_le (by omega) (by omega)
      have hmax : max n 1 = n := by omega
      rw [hmax]
      omega

private theorem maxHeight_buildSorted_le {d : ℕ} (k : ℕ) (hk : k < d)
    (buildLower : List (Fin d → ℕ) → SumsetProg d (RangeTree d k))
    (hLowerH : ∀ l, (evalProg (buildLower l)).maxHeight ≤ Nat.clog 2 (max l.length 1))
    (pts : List (Fin d → ℕ)) :
    (evalProg (buildSorted k hk buildLower pts)).maxHeight ≤ Nat.clog 2 (max pts.length 1) := by
  induction hn : pts.length using Nat.strong_induction_on generalizing pts with
  | _ n ih =>
    rw [buildSorted]
    split_ifs with hlen
    · simp [RangeTree.maxHeight]
    · simp only [evalProg_bind, evalProg_pure, RangeTree.maxHeight]
      have hLlen : (pts.take (pts.length / 2)).length = n / 2 := by rw [List.length_take, hn]; omega
      have hRlen : (pts.drop (pts.length / 2)).length = n - n / 2 := by rw [List.length_drop, hn]
      have hL_mh := ih _ (by omega) (pts.take (pts.length / 2)) rfl
      have hR_mh := ih _ (by omega) (pts.drop (pts.length / 2)) rfl
      have hL_h := height_buildSorted_le k hk buildLower (pts.take (pts.length / 2))
      have hR_h := height_buildSorted_le k hk buildLower (pts.drop (pts.length / 2))
      have hSub := hLowerH (pts.take (pts.length / 2))
      have h1 : Nat.clog 2 (max (pts.take (pts.length / 2)).length 1) + 1 ≤ Nat.clog 2 n :=
        clog_split_le (by omega) (by omega)
      have h2 : Nat.clog 2 (max (pts.drop (pts.length / 2)).length 1) + 1 ≤ Nat.clog 2 n :=
        clog_split_le (by omega) (by omega)
      have hmax : max n 1 = n := by omega
      rw [hmax]
      omega

private theorem buildSorted_valid {d : ℕ} (k : ℕ) (hk : k < d)
    (buildLower : List (Fin d → ℕ) → SumsetProg d (RangeTree d k))
    (hLowerV : ∀ l, (evalProg (buildLower l)).Valid (Nat.le_of_succ_le hk))
    (hLowerP : ∀ l, (evalProg (buildLower l)).points.Perm l)
    (pts : List (Fin d → ℕ)) (hsort : pts.Pairwise (fun a b ↦ a ⟨k, hk⟩ ≤ b ⟨k, hk⟩)) :
    (evalProg (buildSorted k hk buildLower pts)).Valid hk := by
  induction hn : pts.length using Nat.strong_induction_on generalizing pts with
  | _ n ih =>
    rw [buildSorted]
    split_ifs with hlen
    · simpa [RangeTree.Valid] using hlen
    · simp only [evalProg_bind, evalProg_pure, RangeTree.Valid]
      set mid := pts.length / 2
      set leftPts := pts.take mid
      set rightPts := pts.drop mid
      have hpw_app : (leftPts ++ rightPts).Pairwise (fun a b ↦ a ⟨k, hk⟩ ≤ b ⟨k, hk⟩) := by
        simpa [leftPts, rightPts, List.take_append_drop] using hsort
      rw [List.pairwise_append] at hpw_app
      obtain ⟨hpwL, hpwR, hcross⟩ := hpw_app
      have hL_lt : leftPts.length < n := by simp only [leftPts, mid, List.length_take]; omega
      have hR_lt : rightPts.length < n := by simp only [rightPts, mid, List.length_drop]; omega
      have hL_ne : leftPts ≠ [] := by
        intro hemp; have : leftPts.length = 0 := by simp [hemp]
        simp only [leftPts, mid, List.length_take] at this; omega
      have hR_ne : rightPts ≠ [] := by
        intro hemp; have : rightPts.length = 0 := by simp [hemp]
        simp only [rightPts, mid, List.length_drop] at this; omega
      have hL_pts : (evalProg (buildSorted k hk buildLower leftPts)).points = leftPts :=
        buildSorted_points k hk buildLower leftPts
      have hR_pts : (evalProg (buildSorted k hk buildLower rightPts)).points = rightPts :=
        buildSorted_points k hk buildLower rightPts
      have hmaxL : ∀ x ∈ leftPts, x ⟨k, hk⟩ ≤ (leftPts.getLast hL_ne) ⟨k, hk⟩ := by
        intro x hx
        have hdl : leftPts = leftPts.dropLast ++ [leftPts.getLast hL_ne] :=
          (List.dropLast_append_getLast hL_ne).symm
        rw [hdl] at hpwL hx
        rcases List.mem_append.1 hx with hx1 | hx2
        · exact (List.pairwise_append.1 hpwL).2.2 x hx1 _ (List.mem_singleton_self _)
        · rw [List.mem_singleton.1 hx2]
      have hminR : ∀ x ∈ rightPts, (rightPts.head hR_ne) ⟨k, hk⟩ ≤ x ⟨k, hk⟩ := by
        intro x hx
        have hct : rightPts = rightPts.head hR_ne :: rightPts.tail :=
          (List.cons_head_tail hR_ne).symm
        rw [hct] at hpwR hx
        rcases List.mem_cons.1 hx with rfl | hx'
        · exact le_rfl
        · exact (List.pairwise_cons.1 hpwR).1 x hx'
      have hmid_le : (leftPts.getLast hL_ne) ⟨k, hk⟩ ≤ (rightPts.head hR_ne) ⟨k, hk⟩ :=
        hcross _ (List.getLast_mem hL_ne) _ (List.head_mem hR_ne)
      refine ⟨ih _ hL_lt leftPts hpwL rfl, ih _ hR_lt rightPts hpwR rfl, hLowerV leftPts, ?_, ?_,
        ?_, hmid_le⟩
      · rw [hL_pts]; exact hLowerP leftPts
      · rwa [hL_pts]
      · rwa [hR_pts]

/-- Every tree built by `buildRangeTree` satisfies `RangeTree.Valid`. -/
theorem buildRangeTree_valid (d k : ℕ) (hk : k ≤ d) (pts : List (Fin d → ℕ)) :
    (evalProg (buildRangeTree d k hk pts)).Valid hk := by
  induction k generalizing pts with
  | zero => simp [buildRangeTree, RangeTree.Valid]
  | succ k ih =>
    simp only [buildRangeTree, evalProg_bind]
    exact buildSorted_valid k hk _ (fun l ↦ ih (Nat.le_of_succ_le hk) l)
      (fun l ↦ buildRangeTree_points_perm d k (Nat.le_of_succ_le hk) l)
      (sortByCoord ⟨k, hk⟩ pts) (sortByCoord_pairwise ⟨k, hk⟩ pts)

/-- Maximum height bound across all primary and secondary trees built by `buildRangeTree`. -/
theorem buildRangeTree_maxHeight_le (d k : ℕ) (hk : k ≤ d) (pts : List (Fin d → ℕ)) :
    (evalProg (buildRangeTree d k hk pts)).maxHeight ≤ Nat.clog 2 (max pts.length 1) := by
  induction k generalizing pts with
  | zero => simp [buildRangeTree, RangeTree.maxHeight]
  | succ k ih =>
    simp only [buildRangeTree, evalProg_bind]
    have h := maxHeight_buildSorted_le k hk _ (fun l ↦ ih (Nat.le_of_succ_le hk) l)
      (sortByCoord ⟨k, hk⟩ pts)
    rwa [sortByCoord_length] at h

private theorem clog_max_le_log_add_one (n : ℕ) :
    Nat.clog 2 (max n 1) ≤ Nat.log 2 (n + 2) + 1 := by
  have hlt : max n 1 < 2 ^ (Nat.log 2 (n + 2) + 1) := by
    have := Nat.lt_pow_succ_log_self Nat.one_lt_two (n + 2)
    omega
  exact Nat.clog_le_of_le_pow hlt.le

private theorem buildSorted_cost_le {d : ℕ} (k : ℕ) (hk : k < d)
    (convCost : Finset (Fin d → ℕ) → Finset (Fin d → ℕ) → ℕ → ℝ)
    (buildLower : List (Fin d → ℕ) → SumsetProg d (RangeTree d k))
    {C : ℝ} (hC : 0 ≤ C) {N : ℕ}
    (hLowerC : ∀ l : List (Fin d → ℕ), l.length ≤ N →
      costProg (sumsetWeightOf convCost) (buildLower l) ≤
        C * ((max l.length 1 : ℕ) : ℝ) * ((Nat.log 2 (N + 2) + 2 : ℕ) : ℝ) ^ k)
    (pts : List (Fin d → ℕ)) (hpts : pts.length ≤ N) :
    costProg (sumsetWeightOf convCost) (buildSorted k hk buildLower pts) ≤
      (C + 2) * ((max pts.length 1 : ℕ) : ℝ) *
        ((Nat.clog 2 (max pts.length 1) + 1 : ℕ) : ℝ) *
        ((Nat.log 2 (N + 2) + 2 : ℕ) : ℝ) ^ k := by
  set L : ℝ := ((Nat.log 2 (N + 2) + 2 : ℕ) : ℝ)
  have hL1 : 1 ≤ L := by dsimp only [L]; exact_mod_cast (by omega : 1 ≤ Nat.log 2 (N + 2) + 2)
  have hLk : 1 ≤ L ^ k := one_le_pow₀ hL1
  induction hn : pts.length using Nat.strong_induction_on generalizing pts with
  | _ n ih =>
    rw [buildSorted]
    split_ifs with hlen
    · simp only [costProg_bind, costProg_chargeSteps, costProg_pure, add_zero, Nat.cast_one]
      have hmax1 : (1 : ℝ) ≤ ((max n 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
      have hclog1 : (1 : ℝ) ≤ ((Nat.clog 2 (max n 1) + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ Nat.clog 2 (max n 1) + 1)
      have hprod : (1 : ℝ) ≤ (C + 2) * ((max n 1 : ℕ) : ℝ) := by nlinarith
      have hprod2 : (1 : ℝ) ≤ (C + 2) * ((max n 1 : ℕ) : ℝ) *
          ((Nat.clog 2 (max n 1) + 1 : ℕ) : ℝ) := by nlinarith
      nlinarith
    · simp only [costProg_bind, costProg_chargeSteps, costProg_pure, add_zero]
      set mid := pts.length / 2
      set leftPts := pts.take mid
      set rightPts := pts.drop mid
      have hLlen : leftPts.length = n / 2 := by simp only [leftPts, mid, List.length_take]; omega
      have hRlen : rightPts.length = n - n / 2 := by simp only [rightPts, mid, List.length_drop, hn]
      have hcL := ih _ (by omega) leftPts (by omega) rfl
      have hcR := ih _ (by omega) rightPts (by omega) rfl
      have hcSub := hLowerC leftPts (by omega)
      have hmax_n : max n 1 = n := by omega
      have hmax_L : max leftPts.length 1 = n / 2 := by omega
      have hmax_R : max rightPts.length 1 = n - n / 2 := by omega
      have hclog_L : ((Nat.clog 2 (n / 2) + 1 : ℕ) : ℝ) ≤ (Nat.clog 2 n : ℝ) := by
        have := clog_split_le (n := n) (m := n / 2) (by omega) (by omega)
        have hm1 : max (n / 2) 1 = n / 2 := by omega
        rw [hm1] at this
        exact_mod_cast this
      have hclog_R : ((Nat.clog 2 (n - n / 2) + 1 : ℕ) : ℝ) ≤ (Nat.clog 2 n : ℝ) := by
        have := clog_split_le (n := n) (m := n - n / 2) (by omega) (by omega)
        have hm1 : max (n - n / 2) 1 = n - n / 2 := by omega
        rw [hm1] at this
        exact_mod_cast this
      have hcL' : costProg (sumsetWeightOf convCost) (buildSorted k hk buildLower leftPts) ≤
          (C + 2) * ((n / 2 : ℕ) : ℝ) * (Nat.clog 2 n : ℝ) * L ^ k := by
        rw [hmax_L] at hcL
        refine hcL.trans ?_
        have hnn : 0 ≤ (C + 2) * ((n / 2 : ℕ) : ℝ) := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hclog_L hnn) (by positivity)
      have hcR' : costProg (sumsetWeightOf convCost) (buildSorted k hk buildLower rightPts) ≤
          (C + 2) * ((n - n / 2 : ℕ) : ℝ) * (Nat.clog 2 n : ℝ) * L ^ k := by
        rw [hmax_R] at hcR
        refine hcR.trans ?_
        have hnn : 0 ≤ (C + 2) * ((n - n / 2 : ℕ) : ℝ) := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hclog_R hnn) (by positivity)
      have hsum_lr : ((n / 2 : ℕ) : ℝ) + ((n - n / 2 : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast (by omega : n / 2 + (n - n / 2) = n)
      have hsub_le : costProg (sumsetWeightOf convCost) (buildLower leftPts) ≤
          C * (n : ℝ) * L ^ k := by
        rw [hmax_L] at hcSub
        refine hcSub.trans ?_
        have hle : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_le_self n 2
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hC) (by positivity)
      have hstep : ((pts.length + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) * L ^ k := by
        have h1 : ((pts.length + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
          exact_mod_cast (by omega : pts.length + 1 ≤ 2 * n)
        nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
      rw [hmax_n]
      have hclog_succ : ((Nat.clog 2 n + 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) + 1 := by
        push_cast; rfl
      rw [hclog_succ]
      have hcombine : (C + 2) * ((n / 2 : ℕ) : ℝ) * (Nat.clog 2 n : ℝ) * L ^ k +
          (C + 2) * ((n - n / 2 : ℕ) : ℝ) * (Nat.clog 2 n : ℝ) * L ^ k =
          (C + 2) * (n : ℝ) * (Nat.clog 2 n : ℝ) * L ^ k := by
        calc
          _ = (C + 2) * (((n / 2 : ℕ) : ℝ) + ((n - n / 2 : ℕ) : ℝ)) * (Nat.clog 2 n : ℝ) * L ^ k :=
            by ring
          _ = (C + 2) * (n : ℝ) * (Nat.clog 2 n : ℝ) * L ^ k := by rw [hsum_lr]
      linarith

/-- Explicit build-cost bound for `buildRangeTree d k`:
$O((|A| + 1) \cdot (\lfloor \log_2(|A| + 2) \rfloor + 2)^k)$ with constant `3 * (k + 1)` and zero
sparse-sumset calls. -/
theorem buildRangeTree_cost_le (d k : ℕ) (hk : k ≤ d)
    (convCost : Finset (Fin d → ℕ) → Finset (Fin d → ℕ) → ℕ → ℝ)
    (pts : List (Fin d → ℕ)) :
    costProg (sumsetWeightOf convCost) (buildRangeTree d k hk pts) ≤
      (3 * ((k : ℝ) + 1)) * ((max pts.length 1 : ℕ) : ℝ) *
        ((Nat.log 2 (pts.length + 2) + 2 : ℕ) : ℝ) ^ k := by
  have haux : ∀ (j : ℕ) (hj : j ≤ d) (N : ℕ) (l : List (Fin d → ℕ)), l.length ≤ N →
      costProg (sumsetWeightOf convCost) (buildRangeTree d j hj l) ≤
        (3 * ((j : ℝ) + 1)) * ((max l.length 1 : ℕ) : ℝ) *
          ((Nat.log 2 (N + 2) + 2 : ℕ) : ℝ) ^ j := by
    intro j
    induction j with
    | zero =>
      intro _ N l _
      simp only [buildRangeTree, costProg_bind, costProg_chargeSteps, costProg_pure, add_zero,
        Nat.cast_zero, zero_add, mul_one, pow_zero]
      have : l.length + 1 ≤ 3 * max l.length 1 := by omega
      exact_mod_cast this
    | succ j ih =>
      intro hj N l hl
      simp only [buildRangeTree, costProg_bind, costProg_chargeSteps]
      set L : ℝ := ((Nat.log 2 (N + 2) + 2 : ℕ) : ℝ)
      have hL1 : 1 ≤ L := by dsimp only [L]; exact_mod_cast (by omega : 1 ≤ Nat.log 2 (N + 2) + 2)
      have hLj : 1 ≤ L ^ j := one_le_pow₀ hL1
      have hsort_len : (sortByCoord ⟨j, hj⟩ l).length = l.length := sortByCoord_length _ _
      have hbs := buildSorted_cost_le j hj convCost
        (buildRangeTree d j (Nat.le_of_succ_le hj)) (C := 3 * ((j : ℝ) + 1)) (by positivity)
        (N := N) (fun m hm ↦ ih (Nat.le_of_succ_le hj) N m hm)
        (sortByCoord ⟨j, hj⟩ l) (by omega)
      rw [hsort_len] at hbs
      have hclog_le : ((Nat.clog 2 (max l.length 1) + 1 : ℕ) : ℝ) ≤ L := by
        have h1 := clog_max_le_log_add_one l.length
        have h2 : Nat.log 2 (l.length + 2) ≤ Nat.log 2 (N + 2) := Nat.log_mono_right (by omega)
        dsimp only [L]
        exact_mod_cast (by omega : Nat.clog 2 (max l.length 1) + 1 ≤ Nat.log 2 (N + 2) + 2)
      have hbs' : costProg (sumsetWeightOf convCost)
          (buildSorted j hj (buildRangeTree d j (Nat.le_of_succ_le hj)) (sortByCoord ⟨j, hj⟩ l)) ≤
          (3 * ((j : ℝ) + 1) + 2) * ((max l.length 1 : ℕ) : ℝ) * L ^ (j + 1) := by
        rw [pow_succ']
        refine hbs.trans ?_
        have hnn : 0 ≤ (3 * ((j : ℝ) + 1) + 2) * ((max l.length 1 : ℕ) : ℝ) := by positivity
        have h1 : (3 * ((j : ℝ) + 1) + 2) * ((max l.length 1 : ℕ) : ℝ) *
            ((Nat.clog 2 (max l.length 1) + 1 : ℕ) : ℝ) ≤
            (3 * ((j : ℝ) + 1) + 2) * ((max l.length 1 : ℕ) : ℝ) * L :=
          mul_le_mul_of_nonneg_left hclog_le hnn
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ L ^ j)
        linarith
      have hsort_cost : ((l.length * (Nat.log 2 (l.length + 2) + 1) + 1 : ℕ) : ℝ) ≤
          ((max l.length 1 : ℕ) : ℝ) * L ^ (j + 1) := by
        have h1 : l.length * (Nat.log 2 (l.length + 2) + 1) + 1 ≤
            max l.length 1 * (Nat.log 2 (N + 2) + 2) := by
          have hlog : Nat.log 2 (l.length + 2) ≤ Nat.log 2 (N + 2) :=
            Nat.log_mono_right (by omega)
          have hlen_le : l.length ≤ max l.length 1 := le_max_left _ _
          have hmul : l.length * (Nat.log 2 (l.length + 2) + 1) ≤
              max l.length 1 * (Nat.log 2 (N + 2) + 1) :=
            Nat.mul_le_mul hlen_le (Nat.add_le_add_right hlog 1)
          have h1le : 1 ≤ max l.length 1 := le_max_right _ _
          nlinarith
        have h1r : ((l.length * (Nat.log 2 (l.length + 2) + 1) + 1 : ℕ) : ℝ) ≤
            ((max l.length 1 : ℕ) : ℝ) * L := by
          dsimp only [L]
          exact_mod_cast h1
        rw [pow_succ']
        have h2 : ((max l.length 1 : ℕ) : ℝ) * L ≤ ((max l.length 1 : ℕ) : ℝ) * (L * L ^ j) := by
          have : L ≤ L * L ^ j := le_mul_of_one_le_right (by linarith) hLj
          exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
        exact h1r.trans h2
      have hcoef : (3 * (((j + 1 : ℕ) : ℝ) + 1)) = (3 * ((j : ℝ) + 1) + 2) + 1 := by
        push_cast; ring
      rw [hcoef]
      linarith
  exact haux k hk pts.length pts le_rfl

/-! ### Capped dominance queries on `RangeTree` -/

/-- Decidable check that `x` is coordinatewise bounded by `bound` on coordinates `< k`. -/
def satisfiesBound {d : ℕ} (k : ℕ) (bound x : Fin d → ℕ) : Bool :=
  decide (∀ i : Fin d, i.val < k → x i ≤ bound i)

/-- Capped dominance query on a `RangeTree d k`: reports all stored points `x` satisfying
`∀ i : Fin d, i.val < k → x i ≤ bound i`, aborting with `overflow = true` as soon as the total
number of reported points would exceed `cap`. Returns `(reported, overflow, remCap)`. -/
def queryRangeTree {d : ℕ} : {k : ℕ} → k ≤ d → RangeTree d k → (Fin d → ℕ) → ℕ →
    SumsetProg d (List (Fin d → ℕ) × Bool × ℕ)
  | 0, _, .base pts, _, cap =>
      if pts.length ≤ cap then do
        let _ ← chargeSteps (d := d) (pts.length + 1)
        pure (pts, false, cap - pts.length)
      else do
        let _ ← chargeSteps (d := d) (cap + 1)
        pure (pts.take cap, true, 0)
  | k + 1, _, .leaf pts, bound, cap => do
      let _ ← chargeSteps (d := d) (k + 2)
      let hits := pts.filter (satisfiesBound (k + 1) bound)
      if hits.length ≤ cap then
        pure (hits, false, cap - hits.length)
      else
        pure ([], true, 0)
  | k + 1, hk, .node maxLeft _ left right leftSub, bound, cap => do
      let _ ← chargeSteps (d := d) 1
      if bound ⟨k, hk⟩ < maxLeft then
        queryRangeTree hk left bound cap
      else
        let (resL, ovL, cap1) ← queryRangeTree (Nat.le_of_succ_le hk) leftSub bound cap
        if ovL then
          pure (resL, true, 0)
        else
          let (resR, ovR, cap2) ← queryRangeTree hk right bound cap1
          pure (resL ++ resR, ovR, cap2)

/-- Recursive overhead upper bound `treeQueryOverhead k H` for `queryRangeTree` on a `k`-dim
range tree whose primary and secondary heights are bounded by `H`. -/
def treeQueryOverhead : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, H => (H + 1) * (1 + treeQueryOverhead k H) + (k + 2)

/-- Polynomial-in-`H` upper bound on `treeQueryOverhead k H`:
`treeQueryOverhead k H ≤ (k + 2) * (2 * (H + 1)) ^ k`. -/
theorem treeQueryOverhead_le (k H : ℕ) :
    treeQueryOverhead k H ≤ (k + 2) * (2 * (H + 1)) ^ k := by
  induction k with
  | zero => simp [treeQueryOverhead]
  | succ k ih =>
    simp only [treeQueryOverhead]
    have h1 : 1 ≤ (2 * (H + 1)) ^ k := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 + treeQueryOverhead k H ≤ (k + 3) * (2 * (H + 1)) ^ k := by nlinarith
    have h3 : (H + 1) * (1 + treeQueryOverhead k H) ≤ (H + 1) * ((k + 3) * (2 * (H + 1)) ^ k) :=
      Nat.mul_le_mul_left _ h2
    have h4 : k + 2 ≤ (H + 1) * ((k + 3) * (2 * (H + 1)) ^ k) := by
      have : 1 ≤ H + 1 := by omega
      nlinarith
    have h5 : (2 * (H + 1)) ^ (k + 1) = 2 * (H + 1) * (2 * (H + 1)) ^ k := by
      rw [pow_succ']
    rw [h5]
    nlinarith

/-- Correctness and budget invariant of `queryRangeTree`:
- `remCap ≤ cap`;
- if `overflow = false`, `reported` is a permutation of `tr.points.filter (satisfiesBound k bound)`
  and `reported.length + remCap = cap`;
- if `overflow = true`, `(tr.points.filter (satisfiesBound k bound)).length > cap`. -/
theorem queryRangeTree_spec {d : ℕ} :
    {k : ℕ} → (hk : k ≤ d) → (tr : RangeTree d k) → tr.Valid hk →
    (bound : Fin d → ℕ) → (cap : ℕ) →
    let res := evalProg (queryRangeTree hk tr bound cap)
    res.2.2 ≤ cap ∧
    (res.2.1 = false →
      res.1.Perm (tr.points.filter (satisfiesBound k bound)) ∧ res.1.length + res.2.2 = cap) ∧
    (res.2.1 = true → cap < (tr.points.filter (satisfiesBound k bound)).length)
  | 0, _, .base pts, _, bound, cap => by
    dsimp only
    have hfilt : pts.filter (satisfiesBound 0 bound) = pts := by
      rw [List.filter_eq_self]
      intro x _
      simp [satisfiesBound]
    simp only [queryRangeTree, RangeTree.points, hfilt]
    split_ifs with h
    · simp only [evalProg_bind, evalProg_pure]
      exact ⟨Nat.sub_le _ _, fun _ ↦ ⟨List.Perm.refl _, Nat.add_sub_of_le h⟩,
        fun hc ↦ absurd hc (by decide)⟩
    · simp only [evalProg_bind, evalProg_pure]
      exact ⟨Nat.zero_le _, fun hc ↦ absurd hc (by decide), fun _ ↦ Nat.lt_of_not_ge h⟩
  | k + 1, _, .leaf pts, _, bound, cap => by
    dsimp only
    simp only [queryRangeTree, RangeTree.points, evalProg_bind]
    split_ifs with h
    · simp only [evalProg_pure]
      exact ⟨Nat.sub_le _ _, fun _ ↦ ⟨List.Perm.refl _, Nat.add_sub_of_le h⟩,
        fun hc ↦ absurd hc (by decide)⟩
    · simp only [evalProg_pure]
      exact ⟨Nat.zero_le _, fun hc ↦ absurd hc (by decide), fun _ ↦ Nat.lt_of_not_ge h⟩
  | k + 1, hk, .node maxLeft minRight left right leftSub, hval, bound, cap => by
    dsimp only
    obtain ⟨hVL, hVR, hVSub, hPermSub, hMaxL, hMinR, hLR⟩ := hval
    simp only [queryRangeTree, RangeTree.points, List.filter_append, evalProg_bind]
    split_ifs with hlt
    · have hR_empty : right.points.filter (satisfiesBound (k + 1) bound) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        simp only [satisfiesBound, decide_eq_true_eq, not_forall, not_le]
        exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, lt_of_lt_of_le hlt (hLR.trans (hMinR x hx))⟩
      rw [hR_empty, List.append_nil]
      exact queryRangeTree_spec hk left hVL bound cap
    · have hge : maxLeft ≤ bound ⟨k, hk⟩ := Nat.le_of_not_lt hlt
      have hL_filt_eq : left.points.filter (satisfiesBound (k + 1) bound) =
          left.points.filter (satisfiesBound k bound) := by
        refine List.filter_congr fun x hx ↦ ?_
        simp only [satisfiesBound, decide_eq_decide]
        constructor
        · intro h i hi; exact h i (Nat.lt_succ_of_lt hi)
        · intro h i hi
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
          · exact h i hi
          · have hieq : i = ⟨k, hk⟩ := Fin.ext hi
            rw [hieq]
            exact (hMaxL x hx).trans hge
      have hSub_perm : (leftSub.points.filter (satisfiesBound k bound)).Perm
          (left.points.filter (satisfiesBound (k + 1) bound)) := by
        rw [hL_filt_eq]
        exact hPermSub.filter _
      have ihSub := queryRangeTree_spec (Nat.le_of_succ_le hk) leftSub hVSub bound cap
      dsimp only at ihSub
      simp only [evalProg_bind]
      set rL := evalProg (queryRangeTree (Nat.le_of_succ_le hk) leftSub bound cap)
      cases hovL : rL.2.1
      · have ⟨hLperm, hLcap⟩ := ihSub.2.1 hovL
        have ihR := queryRangeTree_spec hk right hVR bound rL.2.2
        dsimp only at ihR
        simp only [Bool.false_eq_true, ↓reduceIte, evalProg_bind, evalProg_pure]
        refine ⟨ihR.1.trans ihSub.1, ?_, ?_⟩
        · intro hovR
          have ⟨hRperm, hRcap⟩ := ihR.2.1 hovR
          refine ⟨(hLperm.trans hSub_perm).append hRperm, ?_⟩
          rw [List.length_append, Nat.add_assoc, hRcap, hLcap]
        · intro hovR
          have hRgt := ihR.2.2 hovR
          rw [List.length_append, ← hSub_perm.length_eq, ← hLperm.length_eq]
          omega
      · have hLgt := ihSub.2.2 hovL
        simp only [↓reduceIte, evalProg_pure]
        refine ⟨Nat.zero_le _, fun hc ↦ absurd hc (by decide), fun _ ↦ ?_⟩
        rw [List.length_append, ← hSub_perm.length_eq]
        omega

private theorem queryRangeTree_remCap_le {d : ℕ} :
    {k : ℕ} → (hk : k ≤ d) → (tr : RangeTree d k) → (bound : Fin d → ℕ) → (cap : ℕ) →
    (evalProg (queryRangeTree hk tr bound cap)).2.2 ≤ cap
  | 0, _, .base pts, _, cap => by
    simp only [queryRangeTree]; split_ifs <;> simp
  | _ + 1, _, .leaf pts, _, cap => by
    simp only [queryRangeTree, evalProg_bind]; split_ifs <;> simp
  | _ + 1, hk, .node _ _ left right leftSub, bound, cap => by
    simp only [queryRangeTree, evalProg_bind]
    split_ifs
    · exact queryRangeTree_remCap_le hk left bound cap
    · simp only [evalProg_bind]
      have hL := queryRangeTree_remCap_le (Nat.le_of_succ_le hk) leftSub bound cap
      set rL := evalProg (queryRangeTree (Nat.le_of_succ_le hk) leftSub bound cap)
      cases hovL : rL.2.1
      · simp only [Bool.false_eq_true, ↓reduceIte, evalProg_bind, evalProg_pure]
        exact (queryRangeTree_remCap_le hk right bound rL.2.2).trans hL
      · simp only [↓reduceIte, evalProg_pure]
        exact Nat.zero_le _

private theorem queryRangeTree_hits_le {d : ℕ} :
    {k : ℕ} → (hk : k ≤ d) → (tr : RangeTree d k) → (bound : Fin d → ℕ) → (cap : ℕ) →
    (evalProg (queryRangeTree hk tr bound cap)).1.length ≤
      cap - (evalProg (queryRangeTree hk tr bound cap)).2.2
  | 0, _, .base pts, _, cap => by
    simp only [queryRangeTree]
    split_ifs with h
    · simp [Nat.sub_sub_self h]
    · simp
  | _ + 1, _, .leaf pts, _, cap => by
    simp only [queryRangeTree, evalProg_bind]
    split_ifs with h
    · simp [Nat.sub_sub_self h]
    · simp
  | _ + 1, hk, .node _ _ left right leftSub, bound, cap => by
    simp only [queryRangeTree, evalProg_bind]
    split_ifs
    · exact queryRangeTree_hits_le hk left bound cap
    · simp only [evalProg_bind]
      have hL := queryRangeTree_hits_le (Nat.le_of_succ_le hk) leftSub bound cap
      have hLrem := queryRangeTree_remCap_le (Nat.le_of_succ_le hk) leftSub bound cap
      set rL := evalProg (queryRangeTree (Nat.le_of_succ_le hk) leftSub bound cap)
      cases hovL : rL.2.1
      · simp only [Bool.false_eq_true, ↓reduceIte, evalProg_bind, evalProg_pure, List.length_append]
        have hR := queryRangeTree_hits_le hk right bound rL.2.2
        have hRrem := queryRangeTree_remCap_le hk right bound rL.2.2
        have hsub :
            (cap - rL.2.2) + (rL.2.2 - (evalProg (queryRangeTree hk right bound rL.2.2)).2.2) =
              cap - (evalProg (queryRangeTree hk right bound rL.2.2)).2.2 := by
          omega
        exact (Nat.add_le_add hL hR).trans hsub.le
      · simp only [↓reduceIte, evalProg_pure, Nat.sub_zero]
        exact hL.trans (Nat.sub_le cap _)

/-- Cost bound of `queryRangeTree`:
`cost ≤ (cap - remCap) + treeQueryOverhead k H` with zero sparse-sumset queries. -/
theorem queryRangeTree_cost_le {d : ℕ}
    (convCost : Finset (Fin d → ℕ) → Finset (Fin d → ℕ) → ℕ → ℝ) :
    {k : ℕ} → (hk : k ≤ d) → (tr : RangeTree d k) → tr.Valid hk →
    ∀ {H : ℕ}, tr.maxHeight ≤ H →
    (bound : Fin d → ℕ) → (cap : ℕ) →
    costProg (sumsetWeightOf convCost) (queryRangeTree hk tr bound cap) ≤
      ((cap - (evalProg (queryRangeTree hk tr bound cap)).2.2 : ℕ) : ℝ) +
        (treeQueryOverhead k H : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro _ tr _ H _ bound cap
    cases tr with
    | base pts =>
      simp only [queryRangeTree, treeQueryOverhead]
      split_ifs with h
      · simp only [costProg_bind, costProg_chargeSteps, costProg_pure, add_zero, evalProg_bind,
          evalProg_pure]
        have : pts.length + 1 = (cap - (cap - pts.length)) + 1 := by omega
        exact_mod_cast this.le
      · simp only [costProg_bind, costProg_chargeSteps, costProg_pure, add_zero, evalProg_bind,
          evalProg_pure, Nat.sub_zero]
        exact_mod_cast le_rfl
  | succ k ihk =>
    intro hk tr hval H hH bound cap
    have haux : ∀ (h : ℕ) (t : RangeTree d (k + 1)), t.height = h → t.Valid hk → t.maxHeight ≤ H →
        ∀ c : ℕ,
        costProg (sumsetWeightOf convCost) (queryRangeTree hk t bound c) ≤
          ((c - (evalProg (queryRangeTree hk t bound c)).2.2 : ℕ) : ℝ) +
            ((t.height * (1 + treeQueryOverhead k H) + (k + 2) : ℕ) : ℝ) := by
      intro h
      induction h using Nat.strong_induction_on with
      | _ h ihh =>
        intro t hht hvt hHt c
        cases t with
        | leaf pts =>
          simp only [queryRangeTree, RangeTree.height, zero_mul, zero_add, costProg_bind,
            costProg_chargeSteps]
          split_ifs <;> simp only [costProg_pure, add_zero] <;>
            linarith [Nat.cast_nonneg (α := ℝ)
              (c - (evalProg (queryRangeTree hk (.leaf pts) bound c)).2.2)]
        | node maxL minR left right leftSub =>
          obtain ⟨hVL, hVR, hVSub, _, _, _, _⟩ := hvt
          have hH_L : left.maxHeight ≤ H := by simp only [RangeTree.maxHeight] at hHt; omega
          have hH_R : right.maxHeight ≤ H := by simp only [RangeTree.maxHeight] at hHt; omega
          have hH_Sub : leftSub.maxHeight ≤ H := by simp only [RangeTree.maxHeight] at hHt; omega
          have hhtL : left.height + 1 ≤ (RangeTree.node maxL minR left right leftSub).height := by
            simp [RangeTree.height]
          have hhtR : right.height + 1 ≤ (RangeTree.node maxL minR left right leftSub).height := by
            simp [RangeTree.height]
          simp only [queryRangeTree, costProg_bind, costProg_chargeSteps, Nat.cast_one,
            evalProg_bind]
          split_ifs with hlt
          · have hL := ihh left.height (by omega) left rfl hVL hH_L c
            have hstep : 1 + ((left.height * (1 + treeQueryOverhead k H) + (k + 2) : ℕ) : ℝ) ≤
                (((RangeTree.node maxL minR left right leftSub).height *
                  (1 + treeQueryOverhead k H) + (k + 2) : ℕ) : ℝ) := by
              have : 1 + (left.height * (1 + treeQueryOverhead k H) + (k + 2)) ≤
                  (RangeTree.node maxL minR left right leftSub).height *
                    (1 + treeQueryOverhead k H) + (k + 2) := by
                have h1 : (left.height + 1) * (1 + treeQueryOverhead k H) ≤
                    (RangeTree.node maxL minR left right leftSub).height *
                      (1 + treeQueryOverhead k H) := Nat.mul_le_mul_right _ hhtL
                nlinarith
              exact_mod_cast this
            linarith
          · simp only [costProg_bind, evalProg_bind]
            have hSub := ihk (Nat.le_of_succ_le hk) leftSub hVSub hH_Sub bound c
            have hSubRem := queryRangeTree_remCap_le (Nat.le_of_succ_le hk) leftSub bound c
            set rL := evalProg (queryRangeTree (Nat.le_of_succ_le hk) leftSub bound c)
            cases hovL : rL.2.1
            · simp only [Bool.false_eq_true, ↓reduceIte, costProg_bind, costProg_pure, add_zero,
                evalProg_bind, evalProg_pure]
              have hR := ihh right.height (by omega) right rfl hVR hH_R rL.2.2
              have hRRem := queryRangeTree_remCap_le hk right bound rL.2.2
              set rR := evalProg (queryRangeTree hk right bound rL.2.2)
              have hsub_add : ((c - rL.2.2 : ℕ) : ℝ) + ((rL.2.2 - rR.2.2 : ℕ) : ℝ) =
                  ((c - rR.2.2 : ℕ) : ℝ) := by
                exact_mod_cast (by omega : (c - rL.2.2) + (rL.2.2 - rR.2.2) = c - rR.2.2)
              have hoh : (1 : ℝ) + (treeQueryOverhead k H : ℝ) +
                  ((right.height * (1 + treeQueryOverhead k H) + (k + 2) : ℕ) : ℝ) ≤
                  (((RangeTree.node maxL minR left right leftSub).height *
                    (1 + treeQueryOverhead k H) + (k + 2) : ℕ) : ℝ) := by
                have : 1 + treeQueryOverhead k H +
                    (right.height * (1 + treeQueryOverhead k H) + (k + 2)) ≤
                    (RangeTree.node maxL minR left right leftSub).height *
                      (1 + treeQueryOverhead k H) + (k + 2) := by
                  have h1 : (right.height + 1) * (1 + treeQueryOverhead k H) ≤
                      (RangeTree.node maxL minR left right leftSub).height *
                        (1 + treeQueryOverhead k H) := Nat.mul_le_mul_right _ hhtR
                  nlinarith
                exact_mod_cast this
              linarith
            · simp only [↓reduceIte, costProg_pure, add_zero, evalProg_pure, Nat.sub_zero]
              have hcle : ((c - rL.2.2 : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast Nat.sub_le c rL.2.2
              have hoh : (1 : ℝ) + (treeQueryOverhead k H : ℝ) ≤
                  (((RangeTree.node maxL minR left right leftSub).height *
                    (1 + treeQueryOverhead k H) + (k + 2) : ℕ) : ℝ) := by
                have : 1 + treeQueryOverhead k H ≤
                    (RangeTree.node maxL minR left right leftSub).height *
                      (1 + treeQueryOverhead k H) + (k + 2) := by
                  have hpos : 1 ≤ (RangeTree.node maxL minR left right leftSub).height := by
                    simp [RangeTree.height]
                  nlinarith
                exact_mod_cast this
              linarith
    have hres := haux tr.height tr rfl hval hH cap
    have htrH : tr.height ≤ H := (RangeTree.height_le_maxHeight tr).trans hH
    have hfin : ((tr.height * (1 + treeQueryOverhead k H) + (k + 2) : ℕ) : ℝ) ≤
        (treeQueryOverhead (k + 1) H : ℝ) := by
      simp only [treeQueryOverhead]
      have : tr.height * (1 + treeQueryOverhead k H) + (k + 2) ≤
          (H + 1) * (1 + treeQueryOverhead k H) + (k + 2) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
      exact_mod_cast this
    linarith

/-! ### Capped orthogonal range reporting for prefix-restricted sumsets -/

/-- One fold step of `rangeReportCapped`. -/
private def rangeReportStep {d k : ℕ} (hk : k ≤ d) (tr : RangeTree d k) (t : ℕ)
    (st : Finset (Fin d → ℕ) × Bool × ℕ) (b : Fin d → ℕ) :
    SumsetProg d (Finset (Fin d → ℕ) × Bool × ℕ) :=
  if st.2.1 then
    pure st
  else do
    let _ ← chargeSteps (d := d) (k + 1)
    if decide (∀ i : Fin d, i.val < k → b i ≤ t) then
      let (hits, ov, rem) ← queryRangeTree hk tr (fun i ↦ t - b i) st.2.2
      let _ ← chargeSteps (d := d) (hits.length + 1)
      pure (st.1 ∪ (hits.map (· + b)).toFinset, ov, rem)
    else
      pure st

/-- Capped orthogonal range reporting algorithm computing
`(A + B) ∩ ([0 .. t]^k × [0 .. ∞)^{d - k})`, aborting with `none` if the total number of valid
pairs `(a, b) ∈ A × B` exceeds `cap`. Uses zero sparse-sumset queries. -/
noncomputable def rangeReportCapped (d k : ℕ) (hk : k ≤ d)
    (A B : Finset (Fin d → ℕ)) (t cap : ℕ) :
    SumsetProg d (Option (Finset (Fin d → ℕ))) := do
  let tr ← buildRangeTree d k hk A.toList
  let (acc, ov, _) ← B.toList.foldlM (rangeReportStep hk tr t) (∅, false, cap)
  if ov then pure none else pure (some acc)

private theorem rangeReportStep_fold_true {d k : ℕ} (hk : k ≤ d) (tr : RangeTree d k) (t : ℕ)
    (bs : List (Fin d → ℕ)) (s : Finset (Fin d → ℕ)) (c : ℕ) :
    evalProg (d := d) (bs.foldlM (rangeReportStep hk tr t) (s, true, c)) = (s, true, c) := by
  induction bs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldlM_cons, rangeReportStep, ↓reduceIte, evalProg_bind, evalProg_pure]
    exact ih

private theorem rangeReportCapped_fold_spec {d k : ℕ} (hk : k ≤ d)
    (A : Finset (Fin d → ℕ)) (tr : RangeTree d k)
    (hV : tr.Valid hk) (hP : tr.points.Perm A.toList) (t : ℕ)
    (bs : List (Fin d → ℕ)) (acc₀ : Finset (Fin d → ℕ)) (cap₀ : ℕ) :
    let res := evalProg (d := d) (bs.foldlM (rangeReportStep hk tr t) (acc₀, false, cap₀))
    let totalPairs := (bs.map fun b ↦
      (A.filter fun a ↦ ∀ i : Fin d, i.val < k → a i + b i ≤ t).card).sum
    res.2.2 ≤ cap₀ ∧
    (res.2.1 = false →
      res.1 = acc₀ ∪ prefixRestrict d k t (A + bs.toFinset) ∧ totalPairs + res.2.2 = cap₀) ∧
    (res.2.1 = true → cap₀ < totalPairs) := by
  induction bs generalizing acc₀ cap₀ with
  | nil =>
    dsimp only
    have hpr_empty : prefixRestrict d k t ∅ = ∅ := by
      ext x; simp [mem_prefixRestrict_iff]
    simp only [List.foldlM_nil, evalProg_pure, List.map_nil, List.sum_nil, List.toFinset_nil,
      Finset.add_empty, hpr_empty, Finset.union_empty, zero_add]
    exact ⟨le_rfl, fun _ ↦ ⟨trivial, trivial⟩, fun hc ↦ absurd hc (by decide)⟩
  | cons b bs ih =>
    dsimp only
    simp only [List.foldlM_cons, rangeReportStep, List.map_cons, List.sum_cons, List.toFinset_cons,
      Bool.false_eq_true, ↓reduceIte, evalProg_bind]
    have hsplit_C : prefixRestrict d k t (A + insert b bs.toFinset) =
        (A.filter fun a ↦ ∀ i : Fin d, i.val < k → a i + b i ≤ t).image (· + b) ∪
          prefixRestrict d k t (A + bs.toFinset) := by
      ext z
      simp only [mem_prefixRestrict_iff, Finset.mem_add, Finset.mem_insert, Finset.mem_union,
        Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨⟨a, ha, y, rfl | hy, rfl⟩, hle⟩
        · left; exact ⟨a, ⟨ha, hle⟩, rfl⟩
        · right; exact ⟨⟨a, ha, y, hy, rfl⟩, hle⟩
      · rintro (⟨a, ⟨ha, hle⟩, rfl⟩ | ⟨⟨a, ha, y, hy, rfl⟩, hle⟩)
        · exact ⟨⟨a, ha, b, Or.inl rfl, rfl⟩, hle⟩
        · exact ⟨⟨a, ha, y, Or.inr hy, rfl⟩, hle⟩
    split_ifs with hb
    · have hb' : ∀ i : Fin d, i.val < k → b i ≤ t := of_decide_eq_true hb
      have hq := queryRangeTree_spec hk tr hV (fun i ↦ t - b i) cap₀
      dsimp only at hq
      set r := evalProg (queryRangeTree hk tr (fun i ↦ t - b i) cap₀) with hr
      have hfilt_perm : (tr.points.filter (satisfiesBound k (fun i ↦ t - b i))).Perm
          (A.filter fun a ↦ ∀ i : Fin d, i.val < k → a i + b i ≤ t).toList := by
        have h1 := hP.filter (satisfiesBound k (fun i ↦ t - b i))
        have h2 : A.toList.filter (satisfiesBound k (fun i ↦ t - b i)) =
            A.toList.filter (fun a ↦ decide (∀ i : Fin d, i.val < k → a i + b i ≤ t)) := by
          refine List.filter_congr fun a _ ↦ ?_
          simp only [satisfiesBound, decide_eq_decide]
          refine forall₂_congr fun i hi ↦ ?_
          have := hb' i hi
          omega
        rw [h2] at h1
        have hnd1 : (A.toList.filter
            (fun a ↦ decide (∀ i : Fin d, i.val < k → a i + b i ≤ t))).Nodup :=
          A.nodup_toList.filter _
        have hnd2 : (A.filter fun a ↦ ∀ i : Fin d, i.val < k → a i + b i ≤ t).toList.Nodup :=
          Finset.nodup_toList _
        refine h1.trans ((List.perm_ext_iff_of_nodup hnd1 hnd2).2 fun a ↦ ?_)
        simp
      have hfilt_len : (tr.points.filter (satisfiesBound k (fun i ↦ t - b i))).length =
          (A.filter fun a ↦ ∀ i : Fin d, i.val < k → a i + b i ≤ t).card := by
        rw [hfilt_perm.length_eq, Finset.length_toList]
      cases hov : r.2.1
      · have ⟨hperm, hlen⟩ := hq.2.1 hov
        have hhits_toFinset : (r.1.map (· + b)).toFinset =
            (A.filter fun a ↦ ∀ i : Fin d, i.val < k → a i + b i ≤ t).image (· + b) := by
          ext z
          simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨a, ha, rfl⟩
            have ha' : a ∈ (A.filter fun a ↦ ∀ i : Fin d, i.val < k → a i + b i ≤ t).toList :=
              (hperm.trans hfilt_perm).subset ha
            rw [Finset.mem_toList, Finset.mem_filter] at ha'
            exact ⟨a, ha', rfl⟩
          · rintro ⟨a, ha, rfl⟩
            have ha' : a ∈ (A.filter fun a ↦ ∀ i : Fin d, i.val < k → a i + b i ≤ t).toList := by
              rw [Finset.mem_toList, Finset.mem_filter]; exact ha
            exact ⟨a, (hperm.trans hfilt_perm).symm.subset ha', rfl⟩
        simp only [← hr, evalProg_bind, evalProg_pure]
        have hstep_eq : (acc₀ ∪ (r.1.map (· + b)).toFinset, r.2.1, r.2.2) =
            (acc₀ ∪ (A.filter fun a ↦ ∀ i : Fin d, i.val < k → a i + b i ≤ t).image (· + b),
              false, r.2.2) := by
          rw [hhits_toFinset, hov]
        rw [hstep_eq]
        have iht := ih (acc₀ ∪ (A.filter fun a ↦ ∀ i : Fin d, i.val < k → a i + b i ≤ t).image
          (· + b)) r.2.2
        dsimp only at iht
        have hrlen :
            r.1.length = (A.filter fun a ↦ ∀ i : Fin d, i.val < k → a i + b i ≤ t).card := by
          rw [hperm.length_eq, hfilt_len]
        refine ⟨iht.1.trans hq.1, ?_, ?_⟩
        · intro hfin
          have ⟨heq, hsum⟩ := iht.2.1 hfin
          refine ⟨?_, by omega⟩
          rw [heq, hsplit_C, Finset.union_assoc]
        · intro hfin
          have hgt := iht.2.2 hfin
          omega
      · have hgt := hq.2.2 hov
        rw [hfilt_len] at hgt
        simp only [← hr, evalProg_bind, evalProg_pure]
        have hst : (acc₀ ∪ (r.1.map (· + b)).toFinset, r.2.1, r.2.2) =
            (acc₀ ∪ (r.1.map (· + b)).toFinset, true, r.2.2) := by rw [hov]
        rw [hst, rangeReportStep_fold_true]
        exact ⟨hq.1, fun hc ↦ by simp at hc, fun _ ↦ by omega⟩
    · have hAfilt : (A.filter fun a ↦ ∀ i : Fin d, i.val < k → a i + b i ≤ t) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro a _ h
        apply hb
        exact decide_eq_true fun i hi ↦ (Nat.le_add_left (b i) (a i)).trans (h i hi)
      rw [hAfilt] at hsplit_C ⊢
      simp only [Finset.image_empty, Finset.empty_union] at hsplit_C
      simp only [Finset.card_empty, zero_add, evalProg_pure]
      rw [hsplit_C]
      exact ih acc₀ cap₀

/-- Exact correctness of `rangeReportCapped`:
1. Whenever it returns `some C'`, `C' = prefixRestrict d k t (A + B)`.
2. Whenever `B.card * (prefixRestrict d k t (A + B)).card ≤ cap`, it is guaranteed to return
   `some (prefixRestrict d k t (A + B))`. -/
theorem rangeReportCapped_spec (d k : ℕ) (hk : k ≤ d)
    (A B : Finset (Fin d → ℕ)) (t cap : ℕ) :
    (∀ C', evalProg (rangeReportCapped d k hk A B t cap) = some C' →
      C' = prefixRestrict d k t (A + B)) ∧
    (B.card * (prefixRestrict d k t (A + B)).card ≤ cap →
      evalProg (rangeReportCapped d k hk A B t cap) = some (prefixRestrict d k t (A + B))) := by
  have htrV := buildRangeTree_valid d k hk A.toList
  have htrP := buildRangeTree_points_perm d k hk A.toList
  have hfold := rangeReportCapped_fold_spec hk A _ htrV htrP t B.toList ∅ cap
  dsimp only at hfold
  set tr := evalProg (buildRangeTree d k hk A.toList)
  set res := evalProg (d := d) (B.toList.foldlM (rangeReportStep hk tr t) (∅, false, cap))
  have heval : evalProg (rangeReportCapped d k hk A B t cap) =
      if res.2.1 then none else some res.1 := by
    simp only [rangeReportCapped, evalProg_bind, tr, res]
    split_ifs <;> simp
  have hBtoFinset : B.toList.toFinset = B := by ext x; simp
  constructor
  · intro C' hC'
    rw [heval] at hC'
    cases hov : res.2.1
    · rw [hov] at hC'
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hC'
      have ⟨heq, _⟩ := hfold.2.1 hov
      rw [← hC', heq, Finset.empty_union, hBtoFinset]
    · rw [hov] at hC'
      simp only [↓reduceIte, reduceCtorEq] at hC'
  · intro hcap
    have htotal_le : (B.toList.map fun b ↦
        (A.filter fun a ↦ ∀ i : Fin d, i.val < k → a i + b i ≤ t).card).sum ≤
        B.card * (prefixRestrict d k t (A + B)).card := by
      have hper : ∀ b ∈ B.toList,
          (A.filter fun a ↦ ∀ i : Fin d, i.val < k → a i + b i ≤ t).card ≤
            (prefixRestrict d k t (A + B)).card := by
        intro b hb
        have hbB : b ∈ B := Finset.mem_toList.1 hb
        have himg : ((A.filter fun a ↦ ∀ i : Fin d, i.val < k → a i + b i ≤ t).image (· + b)) ⊆
            prefixRestrict d k t (A + B) := by
          intro z hz
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
          obtain ⟨haA, hle⟩ := Finset.mem_filter.1 ha
          exact mem_prefixRestrict_iff.2 ⟨Finset.add_mem_add haA hbB, hle⟩
        calc
          (A.filter fun a ↦ ∀ i : Fin d, i.val < k → a i + b i ≤ t).card
            = ((A.filter fun a ↦ ∀ i : Fin d, i.val < k → a i + b i ≤ t).image (· + b)).card :=
              (Finset.card_image_of_injective _ (fun _ _ h ↦ add_right_cancel h)).symm
          _ ≤ (prefixRestrict d k t (A + B)).card := Finset.card_le_card himg
      have hlist_le : ∀ (l : List (Fin d → ℕ)),
          (∀ b ∈ l, (A.filter fun a ↦ ∀ i : Fin d, i.val < k → a i + b i ≤ t).card ≤
            (prefixRestrict d k t (A + B)).card) →
          (l.map fun b ↦
            (A.filter fun a ↦ ∀ i : Fin d, i.val < k → a i + b i ≤ t).card).sum ≤
          (l.map fun _ ↦ (prefixRestrict d k t (A + B)).card).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons x xs ihx =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (hl x (List.mem_cons_self ..))
            (ihx fun y hy ↦ hl y (List.mem_cons_of_mem x hy))
      calc
        (B.toList.map fun b ↦
            (A.filter fun a ↦ ∀ i : Fin d, i.val < k → a i + b i ≤ t).card).sum
          ≤ (B.toList.map fun _ ↦ (prefixRestrict d k t (A + B)).card).sum :=
            hlist_le B.toList hper
        _ = B.card * (prefixRestrict d k t (A + B)).card := by
            simp [List.sum_replicate, smul_eq_mul, Finset.length_toList]
    have hfalse : res.2.1 = false := by
      cases hov : res.2.1
      · rfl
      · exfalso
        have hgt := hfold.2.2 hov
        omega
    rw [heval, hfalse]
    simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
    have ⟨heq, _⟩ := hfold.2.1 hfalse
    rw [heq, Finset.empty_union, hBtoFinset]

private theorem rangeReportCapped_fold_cost_le {d k : ℕ} (hk : k ≤ d)
    (convCost : Finset (Fin d → ℕ) → Finset (Fin d → ℕ) → ℕ → ℝ)
    (tr : RangeTree d k) (hV : tr.Valid hk) {H : ℕ} (hH : tr.maxHeight ≤ H) (t : ℕ)
    (bs : List (Fin d → ℕ)) (acc₀ : Finset (Fin d → ℕ)) (ov₀ : Bool) (cap₀ : ℕ) :
    costProg (sumsetWeightOf convCost) (bs.foldlM (rangeReportStep hk tr t) (acc₀, ov₀, cap₀)) ≤
      (bs.length : ℝ) * ((k + 2 + treeQueryOverhead k H : ℕ) : ℝ) + 2 * (cap₀ : ℝ) := by
  induction bs generalizing acc₀ ov₀ cap₀ with
  | nil =>
    simp only [List.foldlM_nil, costProg_pure, List.length_nil, Nat.cast_zero, zero_mul, zero_add]
    positivity
  | cons b bs ih =>
    simp only [List.foldlM_cons, rangeReportStep, costProg_bind]
    cases ov₀
    · simp only [Bool.false_eq_true, ↓reduceIte, costProg_bind, costProg_chargeSteps, evalProg_bind]
      split_ifs with hb
      · have hqRem := queryRangeTree_remCap_le hk tr (fun i ↦ t - b i) cap₀
        have hqCost := queryRangeTree_cost_le convCost hk tr hV hH (fun i ↦ t - b i) cap₀
        have hqHits := queryRangeTree_hits_le hk tr (fun i ↦ t - b i) cap₀
        set r := evalProg (queryRangeTree hk tr (fun i ↦ t - b i) cap₀) with hr
        have hhits_le : (r.1.length : ℝ) ≤ ((cap₀ - r.2.2 : ℕ) : ℝ) := by exact_mod_cast hqHits
        simp only [← hr, costProg_bind, costProg_chargeSteps, costProg_pure, add_zero,
          evalProg_bind, evalProg_pure]
        have iht := ih (acc₀ ∪ (r.1.map (· + b)).toFinset) r.2.1 r.2.2
        have hcap_split : ((cap₀ - r.2.2 : ℕ) : ℝ) + (r.2.2 : ℝ) = (cap₀ : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hqRem
        have hlen_cons : ((b :: bs).length : ℝ) = (bs.length : ℝ) + 1 := by simp
        rw [hlen_cons]
        have hcast_oh : ((k + 1 : ℕ) : ℝ) + ((r.1.length + 1 : ℕ) : ℝ) +
            (treeQueryOverhead k H : ℝ) =
            ((k + 2 + treeQueryOverhead k H : ℕ) : ℝ) + (r.1.length : ℝ) := by
          push_cast; ring
        linarith
      · simp only [costProg_pure, add_zero, evalProg_pure]
        have iht := ih acc₀ false cap₀
        have hlen_cons : ((b :: bs).length : ℝ) = (bs.length : ℝ) + 1 := by simp
        rw [hlen_cons]
        have hle : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 + treeQueryOverhead k H : ℕ) : ℝ) := by
          exact_mod_cast (by omega : k + 1 ≤ k + 2 + treeQueryOverhead k H)
        linarith
    · simp only [↓reduceIte, costProg_pure, zero_add, evalProg_pure]
      have iht := ih acc₀ true cap₀
      have hlen_cons : ((b :: bs).length : ℝ) = (bs.length : ℝ) + 1 := by simp
      rw [hlen_cons]
      have hnn : (0 : ℝ) ≤ ((k + 2 + treeQueryOverhead k H : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith

/-- Running-time bound of `rangeReportCapped`:
`cost ≤ (6 * (k + 2) * 2^k) * ((|A| + |B| + 1) * (⌊log₂(|A| + 2)⌋ + 2)^k + cap)`
with zero sparse-sumset calls. -/
theorem rangeReportCapped_cost_le (d k : ℕ) (hk : k ≤ d)
    (convCost : Finset (Fin d → ℕ) → Finset (Fin d → ℕ) → ℕ → ℝ)
    (A B : Finset (Fin d → ℕ)) (t cap : ℕ) :
    costProg (sumsetWeightOf convCost) (rangeReportCapped d k hk A B t cap) ≤
      (6 * ((k : ℝ) + 2) * (2 : ℝ) ^ k) *
        (((A.card : ℝ) + (B.card : ℝ) + 1) *
          ((Nat.log 2 (A.card + 2) + 2 : ℕ) : ℝ) ^ k + (cap : ℝ)) := by
  simp only [rangeReportCapped, costProg_bind]
  have hbuild := buildRangeTree_cost_le d k hk convCost A.toList
  have htrV := buildRangeTree_valid d k hk A.toList
  have htrH := buildRangeTree_maxHeight_le d k hk A.toList
  rw [Finset.length_toList] at hbuild htrH
  set H := Nat.log 2 (A.card + 2) + 1
  have htrH' : (evalProg (buildRangeTree d k hk A.toList)).maxHeight ≤ H :=
    htrH.trans (clog_max_le_log_add_one A.card)
  have hfold := rangeReportCapped_fold_cost_le hk convCost _ htrV htrH' t B.toList ∅ false cap
  rw [Finset.length_toList] at hfold
  set tr := evalProg (buildRangeTree d k hk A.toList)
  set res := evalProg (d := d) (B.toList.foldlM (rangeReportStep hk tr t) (∅, false, cap))
  have htail0 : costProg (sumsetWeightOf convCost)
      (if res.2.1 then (pure none : SumsetProg d (Option (Finset (Fin d → ℕ))))
        else pure (some res.1)) = 0 := by
    split_ifs <;> simp
  change costProg (sumsetWeightOf convCost) (buildRangeTree d k hk A.toList) +
      (costProg (sumsetWeightOf convCost) (B.toList.foldlM (rangeReportStep hk tr t)
        (∅, false, cap)) +
        costProg (sumsetWeightOf convCost)
          (if res.2.1 then (pure none : SumsetProg d (Option (Finset (Fin d → ℕ))))
            else pure (some res.1))) ≤ _
  rw [htail0, add_zero]
  set L : ℝ := ((Nat.log 2 (A.card + 2) + 2 : ℕ) : ℝ)
  have hH1 : (H : ℝ) + 1 = L := by
    dsimp only [H, L]
    push_cast
    ring
  have hL1 : 1 ≤ L := by dsimp only [L]; exact_mod_cast (by omega : 1 ≤ Nat.log 2 (A.card + 2) + 2)
  have hLk : 1 ≤ L ^ k := one_le_pow₀ hL1
  have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hoh_nat := treeQueryOverhead_le k H
  have hoh_r : ((k + 2 + treeQueryOverhead k H : ℕ) : ℝ) ≤
      (2 * ((k : ℝ) + 2) * (2 : ℝ) ^ k) * L ^ k := by
    have h1 : (treeQueryOverhead k H : ℝ) ≤ ((k : ℝ) + 2) * (2 : ℝ) ^ k * L ^ k := by
      have hcast : ((k + 2) * (2 * (H + 1)) ^ k : ℕ) = (k + 2) * 2 ^ k * (H + 1) ^ k := by
        rw [mul_pow, mul_assoc]
      have hnat : treeQueryOverhead k H ≤ (k + 2) * 2 ^ k * (H + 1) ^ k := hoh_nat.trans_eq hcast
      have hr : (treeQueryOverhead k H : ℝ) ≤ (((k + 2) * 2 ^ k * (H + 1) ^ k : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hr
      simpa [hH1] using hr
    have h2 : ((k : ℝ) + 2) ≤ ((k : ℝ) + 2) * (2 : ℝ) ^ k * L ^ k := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ k * L ^ k := by
        simpa using mul_le_mul h2k hLk (by positivity) (by positivity)
      nlinarith [show (0 : ℝ) ≤ (k : ℝ) + 2 by positivity]
    push_cast
    linarith
  have hmaxA : ((max A.card 1 : ℕ) : ℝ) ≤ (A.card : ℝ) + 1 := by
    exact_mod_cast (by omega : max A.card 1 ≤ A.card + 1)
  have hbuild' : costProg (sumsetWeightOf convCost) (buildRangeTree d k hk A.toList) ≤
      (3 * ((k : ℝ) + 2) * (2 : ℝ) ^ k) * ((A.card : ℝ) + 1) * L ^ k := by
    refine hbuild.trans ?_
    have h1 : 3 * ((k : ℝ) + 1) ≤ 3 * ((k : ℝ) + 2) * (2 : ℝ) ^ k := by
      have : (k : ℝ) + 1 ≤ ((k : ℝ) + 2) * (2 : ℝ) ^ k := by nlinarith
      linarith
    have h2 : 3 * ((k : ℝ) + 1) * ((max A.card 1 : ℕ) : ℝ) ≤
        3 * ((k : ℝ) + 2) * (2 : ℝ) ^ k * ((A.card : ℝ) + 1) :=
      mul_le_mul h1 hmaxA (Nat.cast_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hcap_le : 2 * (cap : ℝ) ≤ (6 * ((k : ℝ) + 2) * (2 : ℝ) ^ k) * (cap : ℝ) := by
    have : (2 : ℝ) ≤ 6 * ((k : ℝ) + 2) * (2 : ℝ) ^ k := by nlinarith
    exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
  have hB_le : (B.card : ℝ) * ((k + 2 + treeQueryOverhead k H : ℕ) : ℝ) ≤
      (6 * ((k : ℝ) + 2) * (2 : ℝ) ^ k) * (B.card : ℝ) * L ^ k := by
    have h1 := mul_le_mul_of_nonneg_left hoh_r (Nat.cast_nonneg (α := ℝ) B.card)
    have h2 : (B.card : ℝ) * ((2 * ((k : ℝ) + 2) * (2 : ℝ) ^ k) * L ^ k) ≤
        (6 * ((k : ℝ) + 2) * (2 : ℝ) ^ k) * (B.card : ℝ) * L ^ k := by
      have : (0 : ℝ) ≤ (B.card : ℝ) * ((k : ℝ) + 2) * (2 : ℝ) ^ k * L ^ k := by positivity
      nlinarith
    exact h1.trans h2
  have hA_le : (3 * ((k : ℝ) + 2) * (2 : ℝ) ^ k) * ((A.card : ℝ) + 1) * L ^ k ≤
      (6 * ((k : ℝ) + 2) * (2 : ℝ) ^ k) * ((A.card : ℝ) + 1) * L ^ k := by
    have : (0 : ℝ) ≤ ((k : ℝ) + 2) * (2 : ℝ) ^ k * ((A.card : ℝ) + 1) * L ^ k := by positivity
    nlinarith
  linarith

end Papers.arxiv_2410_21942
