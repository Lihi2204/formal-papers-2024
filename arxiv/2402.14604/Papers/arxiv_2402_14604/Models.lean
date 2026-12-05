module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunku Park, Antoine Vigneron, "Embeddings
   and near-neighbor searching with constant additive error for hyperbolic spaces",
   arXiv:2402.14604, https://arxiv.org/abs/2402.14604. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2402_14604.PoincareModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Models of Hyperbolic Space (`arXiv:2402.14604`, Section 2)

This module formalizes the two discrete models $(\mathbb{B}^D, d_1)$ and $(\mathbb{B}^D, d_2)$
from Section 2 (`sec:models`) of Park and Vigneron (`arXiv:2402.14604`), built on the binary
tiling of $\mathbb{H}^D$ by cells
$\mathcal{C}(k, i) = \prod_{r=1}^{D-1} [k_r 2^i, (k_r+1) 2^i] \times [2^i, 2^{i+1}]$.

## Main definitions

* `DiscPoint`: discrete cell centers $\mathbb{B}^D \cong \mathbb{Z}^{D-1} \times \mathbb{Z}$.
* `DiscPoint.cell`, `DiscPoint.cellProj`, `DiscPoint.toPoincare`: binary tiling cells and centers.
* `DiscPoint.parent`, `DiscPoint.ancestor`, `DiscPoint.IsAncestor`, `DiscPoint.IsHorizNeighbor`,
  `DiscPoint.horizDist`: tree and horizontal-neighbor relations on $\mathbb{B}^D$.
* `discGraph`, `d1`, `d2`, `bridgeLevel`, `bridgeLeft`, `bridgeRight`: move graph, discrete
  distances $d_1, d_2$, and canonical bridge decomposition.

## Main results

* `DiscPoint.card_childrenFinset`, `DiscPoint.card_horizNeighborFinset`: exact branching factor
  $2^{D-1}$ and horizontal degree $3^{D-1} - 1$.
* `discGraph_connected`, `d1_triangle`: connectedness and metric laws of $(\mathbb{B}^D, d_1)$.
* `d2_eq_of_incomparable`, `d2_eq_add_d2_ancestor`, `d2_eq_d2_parent_add_two`: exact
  characterization of $d_2$ via `bridgeLevel`.
* `d2_not_triangle`: Figure 3(a) counterexample showing $d_2$ violates the triangle inequality.
-/

public section

namespace Papers.arxiv_2402_14604

/-- A point of the discrete hyperbolic space `𝔹^D`, uniquely indexing a binary-tiling cell
`𝒞(k, i) = ∏ [k_r 2^i, (k_r + 1) 2^i] × [2^i, 2^{i+1}]` and its center `b(𝒞)`. -/
@[ext]
structure DiscPoint (D : ℕ) where
  /-- Horizontal integer grid coordinates `k₁, …, k_{D-1} ∈ ℤ`. -/
  coord : Fin (D - 1) → ℤ
  /-- Integer level `i = lev(p) ∈ ℤ` (cell width is `2^i`). -/
  level : ℤ
  deriving DecidableEq

instance instInhabitedDiscPoint {D : ℕ} : Inhabited (DiscPoint D) :=
  ⟨⟨fun _ => 0, 0⟩⟩

namespace DiscPoint

/-- The canonical cell `𝒞(p) ⊂ ℍ^D` associated to `p ∈ 𝔹^D`:
`∏ [k_r 2^i, (k_r + 1) 2^i] × [2^i, 2^{i+1}]`. -/
def cell {D : ℕ} (p : DiscPoint D) : Set (PoincareHalfSpace D) :=
  { q | (2 : ℝ) ^ p.level ≤ q.vert ∧ q.vert ≤ (2 : ℝ) ^ (p.level + 1) ∧
    ∀ r : Fin (D - 1),
      (p.coord r : ℝ) * (2 : ℝ) ^ p.level ≤ q.horiz r ∧
      q.horiz r ≤ ((p.coord r + 1 : ℤ) : ℝ) * (2 : ℝ) ^ p.level }

theorem mem_cell_iff {D : ℕ} {p : DiscPoint D} {q : PoincareHalfSpace D} :
    q ∈ p.cell ↔
      (2 : ℝ) ^ p.level ≤ q.vert ∧ q.vert ≤ (2 : ℝ) ^ (p.level + 1) ∧
      ∀ r : Fin (D - 1),
        (p.coord r : ℝ) * (2 : ℝ) ^ p.level ≤ q.horiz r ∧
        q.horiz r ≤ ((p.coord r + 1 : ℤ) : ℝ) * (2 : ℝ) ^ p.level :=
  Iff.rfl

/-- The vertical projection `𝒞_x(p) ⊂ ℝ^{D-1}` (the quadtree box) of `𝒞(p)`. -/
def cellProj {D : ℕ} (p : DiscPoint D) : Set (EuclideanSpace ℝ (Fin (D - 1))) :=
  { x | ∀ r : Fin (D - 1),
    (p.coord r : ℝ) * (2 : ℝ) ^ p.level ≤ x r ∧
    x r ≤ ((p.coord r + 1 : ℤ) : ℝ) * (2 : ℝ) ^ p.level }

theorem mem_cellProj_iff {D : ℕ} {p : DiscPoint D} {x : EuclideanSpace ℝ (Fin (D - 1))} :
    x ∈ p.cellProj ↔
      ∀ r : Fin (D - 1),
        (p.coord r : ℝ) * (2 : ℝ) ^ p.level ≤ x r ∧
        x r ≤ ((p.coord r + 1 : ℤ) : ℝ) * (2 : ℝ) ^ p.level :=
  Iff.rfl

/-- Horizontal center coordinates `x(p) ∈ ℝ^{D-1}` of a discrete point `p ∈ 𝔹^D`. -/
noncomputable def horizCenter {D : ℕ} (p : DiscPoint D) : EuclideanSpace ℝ (Fin (D - 1)) :=
  (EuclideanSpace.equiv (Fin (D - 1)) ℝ).symm fun r =>
    ((p.coord r : ℝ) + 1 / 2) * (2 : ℝ) ^ p.level

/-- Vertical center coordinate `z(p) = 3 · 2^{lev(p) - 1}` of `p ∈ 𝔹^D`. -/
noncomputable def vertCenter {D : ℕ} (p : DiscPoint D) : ℝ :=
  3 * (2 : ℝ) ^ (p.level - 1)

theorem vertCenter_pos {D : ℕ} (p : DiscPoint D) : 0 < p.vertCenter := by
  unfold vertCenter
  positivity

/-- Canonical embedding `𝔹^D ↪ ℍ^D` mapping a cell to its center `b(𝒞)`. -/
noncomputable def toPoincare {D : ℕ} (p : DiscPoint D) : PoincareHalfSpace D :=
  PoincareHalfSpace.mk' p.horizCenter p.vertCenter p.vertCenter_pos

@[simp]
theorem horiz_toPoincare {D : ℕ} (p : DiscPoint D) (r : Fin (D - 1)) :
    p.toPoincare.horiz r = ((p.coord r : ℝ) + 1 / 2) * (2 : ℝ) ^ p.level := by
  simp [toPoincare, horizCenter]

@[simp]
theorem vert_toPoincare {D : ℕ} (p : DiscPoint D) :
    p.toPoincare.vert = 3 * (2 : ℝ) ^ (p.level - 1) := by
  simp [toPoincare, vertCenter]

theorem toPoincare_mem_cell {D : ℕ} (p : DiscPoint D) : p.toPoincare ∈ p.cell := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ p.level := by positivity
  have hhalf : (2 : ℝ) ^ (p.level - 1) = (2 : ℝ) ^ p.level / 2 := by
    rw [zpow_sub_one₀ two_ne_zero]
    ring
  have hnext : (2 : ℝ) ^ (p.level + 1) = 2 * (2 : ℝ) ^ p.level := by
    rw [zpow_add_one₀ two_ne_zero]
    ring
  refine ⟨?_, ?_, fun r => ?_⟩
  · rw [vert_toPoincare, hhalf]; linarith
  · rw [vert_toPoincare, hhalf, hnext]; linarith
  · rw [horiz_toPoincare]
    push_cast
    constructor <;> nlinarith

theorem toPoincare_injective {D : ℕ} : Function.Injective (toPoincare (D := D)) := by
  intro p q h
  have hz : p.toPoincare.vert = q.toPoincare.vert := congrArg PoincareHalfSpace.vert h
  rw [vert_toPoincare, vert_toPoincare] at hz
  have hpow : (2 : ℝ) ^ (p.level - 1) = (2 : ℝ) ^ (q.level - 1) := by linarith
  have hlev : p.level = q.level := by
    have hinj : p.level - 1 = q.level - 1 :=
      (zpow_right_strictMono₀ one_lt_two).injective hpow
    omega
  ext r
  · have hx := congrArg (fun u => u.horiz r) h
    rw [horiz_toPoincare, horiz_toPoincare, hlev] at hx
    have h2 : (0 : ℝ) < (2 : ℝ) ^ q.level := by positivity
    have hcr : (p.coord r : ℝ) = (q.coord r : ℝ) := by nlinarith
    exact Int.cast_injective hcr
  · exact hlev

/-- The parent of a cell `(k, i)` is `(⌊k / 2⌋, i + 1)`. -/
@[expose] def parent {D : ℕ} (p : DiscPoint D) : DiscPoint D where
  coord r := p.coord r / 2
  level := p.level + 1

@[simp]
theorem parent_coord {D : ℕ} (p : DiscPoint D) (r : Fin (D - 1)) :
    p.parent.coord r = p.coord r / 2 := rfl

@[simp]
theorem parent_level {D : ℕ} (p : DiscPoint D) : p.parent.level = p.level + 1 := rfl

/-- The `m`-th iterated parent of `p`:
`ancestor p 0 = p`, `ancestor p (m + 1) = (ancestor p m).parent`. -/
@[expose] def ancestor {D : ℕ} (p : DiscPoint D) : ℕ → DiscPoint D
  | 0 => p
  | m + 1 => (ancestor p m).parent

@[simp]
theorem ancestor_zero {D : ℕ} (p : DiscPoint D) : p.ancestor 0 = p := rfl

@[simp]
theorem ancestor_succ {D : ℕ} (p : DiscPoint D) (m : ℕ) :
    p.ancestor (m + 1) = (p.ancestor m).parent := rfl

theorem ancestor_add {D : ℕ} (p : DiscPoint D) (m n : ℕ) :
    p.ancestor (m + n) = (p.ancestor m).ancestor n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc, ancestor_succ, ancestor_succ, ih]

theorem ancestor_one {D : ℕ} (p : DiscPoint D) : p.ancestor 1 = p.parent := rfl

theorem parent_ancestor {D : ℕ} (p : DiscPoint D) (m : ℕ) :
    p.parent.ancestor m = p.ancestor (m + 1) := by
  rw [← ancestor_one, ← ancestor_add, Nat.add_comm]

@[simp]
theorem ancestor_level {D : ℕ} (p : DiscPoint D) (m : ℕ) :
    (p.ancestor m).level = p.level + m := by
  induction m with
  | zero => simp
  | succ m ih => simp [ih]; omega

theorem ancestor_coord {D : ℕ} (p : DiscPoint D) (m : ℕ) (r : Fin (D - 1)) :
    (p.ancestor m).coord r = p.coord r / (2 ^ m : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [ancestor_succ, parent_coord, ih, pow_succ]
    rw [Int.ediv_ediv_of_nonneg (by positivity)]

/-- Child relation: `p` is a child of `q` iff `p.parent = q`. -/
def IsChild {D : ℕ} (p q : DiscPoint D) : Prop := p.parent = q

theorem isChild_iff {D : ℕ} {p q : DiscPoint D} : IsChild p q ↔ p.parent = q :=
  Iff.rfl

/-- Strict ancestor relation: `q` is an ancestor of `p` iff `q = p.ancestor m` for some `m ≥ 1`. -/
def IsAncestor {D : ℕ} (q p : DiscPoint D) : Prop :=
  ∃ m : ℕ, 0 < m ∧ p.ancestor m = q

/-- Non-strict ancestor relation: `q` is an ancestor of or equal to `p`. -/
def IsAncestorOrEq {D : ℕ} (q p : DiscPoint D) : Prop :=
  ∃ m : ℕ, p.ancestor m = q

/-- Strict descendant relation: `p` is a descendant of `q` iff `q` is a strict ancestor of `p`. -/
def IsDescendant {D : ℕ} (p q : DiscPoint D) : Prop := IsAncestor q p

theorem isDescendant_iff {D : ℕ} {p q : DiscPoint D} :
    IsDescendant p q ↔ IsAncestor q p :=
  Iff.rfl

theorem isAncestorOrEq_of_ancestor {D : ℕ} (p : DiscPoint D) (m : ℕ) :
    IsAncestorOrEq (p.ancestor m) p :=
  ⟨m, rfl⟩

theorem isAncestor_iff_level_lt {D : ℕ} {q p : DiscPoint D} :
    IsAncestor q p ↔ p.level < q.level ∧ p.ancestor (q.level - p.level).toNat = q := by
  constructor
  · rintro ⟨m, hm, rfl⟩
    refine ⟨by simp; omega, ?_⟩
    have : (p.level + ↑m - p.level).toNat = m := by omega
    rw [ancestor_level, this]
  · rintro ⟨hlt, heq⟩
    exact ⟨(q.level - p.level).toNat, by omega, heq⟩

theorem isAncestorOrEq_iff {D : ℕ} {q p : DiscPoint D} :
    IsAncestorOrEq q p ↔ p.level ≤ q.level ∧ p.ancestor (q.level - p.level).toNat = q := by
  constructor
  · rintro ⟨m, rfl⟩
    refine ⟨by simp, ?_⟩
    have : (p.level + ↑m - p.level).toNat = m := by omega
    rw [ancestor_level, this]
  · rintro ⟨hle, heq⟩
    exact ⟨(q.level - p.level).toNat, heq⟩

theorem isAncestorOrEq_iff_eq_or_isAncestor {D : ℕ} {q p : DiscPoint D} :
    IsAncestorOrEq q p ↔ q = p ∨ IsAncestor q p := by
  constructor
  · rintro ⟨m, rfl⟩
    cases m with
    | zero => exact Or.inl rfl
    | succ m => exact Or.inr ⟨m + 1, Nat.succ_pos m, rfl⟩
  · rintro (rfl | ⟨m, _, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨m, rfl⟩

theorem isAncestor_of_parent {D : ℕ} (p : DiscPoint D) : IsAncestor p.parent p :=
  ⟨1, Nat.one_pos, rfl⟩

theorem isAncestorOrEq_of_parent {D : ℕ} (p : DiscPoint D) : IsAncestorOrEq p.parent p :=
  ⟨1, rfl⟩

theorem IsAncestor.level_lt {D : ℕ} {q p : DiscPoint D} (h : IsAncestor q p) :
    p.level < q.level :=
  (isAncestor_iff_level_lt.mp h).1

theorem IsAncestor.ne {D : ℕ} {q p : DiscPoint D} (h : IsAncestor q p) : q ≠ p := by
  intro heq
  have := h.level_lt
  subst heq
  omega

theorem IsAncestor.trans {D : ℕ} {r q p : DiscPoint D}
    (h1 : IsAncestor r q) (h2 : IsAncestor q p) : IsAncestor r p := by
  rcases h1 with ⟨m1, hm1, rfl⟩
  rcases h2 with ⟨m2, hm2, rfl⟩
  exact ⟨m2 + m1, by omega, by rw [ancestor_add]⟩

theorem IsAncestorOrEq.trans {D : ℕ} {r q p : DiscPoint D}
    (h1 : IsAncestorOrEq r q) (h2 : IsAncestorOrEq q p) : IsAncestorOrEq r p := by
  rcases h1 with ⟨m1, rfl⟩
  rcases h2 with ⟨m2, rfl⟩
  exact ⟨m2 + m1, by rw [ancestor_add]⟩

theorem IsAncestorOrEq.antisymm {D : ℕ} {p q : DiscPoint D}
    (h1 : IsAncestorOrEq p q) (h2 : IsAncestorOrEq q p) : p = q := by
  rcases h1 with ⟨m1, rfl⟩
  rcases h2 with ⟨m2, h2⟩
  have hl := congrArg level h2
  simp at hl
  have hm1 : m1 = 0 := by omega
  subst hm1
  rfl

/-- Cell projection monotonicity: if `q` is an ancestor-or-equal of `p`, then `𝒞_x(p) ⊆ 𝒞_x(q)`. -/
theorem cellProj_subset_of_isAncestorOrEq {D : ℕ} {q p : DiscPoint D}
    (h : IsAncestorOrEq q p) : p.cellProj ⊆ q.cellProj := by
  rcases h with ⟨m, rfl⟩
  induction m with
  | zero => exact Set.Subset.rfl
  | succ m ih =>
    intro x hx
    have hxm := ih hx
    intro r
    have ⟨hlo, hhi⟩ := hxm r
    simp only [ancestor_succ, parent_coord, parent_level]
    set k := (p.ancestor m).coord r
    set i := (p.ancestor m).level
    have h2 : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
    have hnext : (2 : ℝ) ^ (i + 1) = 2 * (2 : ℝ) ^ i := by
      rw [zpow_add_one₀ two_ne_zero]; ring
    have hdiv_lo : 2 * (k / 2) ≤ k := by omega
    have hdiv_hi : k + 1 ≤ 2 * (k / 2 + 1) := by omega
    have hdiv_lo' : (2 : ℝ) * (k / 2 : ℤ) ≤ (k : ℝ) := by exact_mod_cast hdiv_lo
    have hdiv_hi' : ((k + 1 : ℤ) : ℝ) ≤ 2 * ((k / 2 + 1 : ℤ) : ℝ) := by exact_mod_cast hdiv_hi
    rw [hnext]
    constructor <;> nlinarith

/-- Horizontal neighbor relation: same level, distinct, and `|k_r - k'_r| ≤ 1` in all
coordinates. -/
@[expose] def IsHorizNeighbor {D : ℕ} (p q : DiscPoint D) : Prop :=
  p.level = q.level ∧ p ≠ q ∧ ∀ r : Fin (D - 1), |p.coord r - q.coord r| ≤ 1

instance instDecidableIsHorizNeighbor {D : ℕ} (p q : DiscPoint D) :
    Decidable (IsHorizNeighbor p q) := by
  change Decidable (p.level = q.level ∧ p ≠ q ∧ ∀ r : Fin (D - 1), |p.coord r - q.coord r| ≤ 1)
  infer_instance

theorem IsHorizNeighbor.symm {D : ℕ} {p q : DiscPoint D} (h : IsHorizNeighbor p q) :
    IsHorizNeighbor q p :=
  ⟨h.1.symm, h.2.1.symm, fun r => by rw [abs_sub_comm]; exact h.2.2 r⟩

theorem IsHorizNeighbor.irrefl {D : ℕ} (p : DiscPoint D) : ¬ IsHorizNeighbor p p :=
  fun h => h.2.1 rfl

/-- If `p` and `q` are horizontal neighbors, their parents are equal or horizontal neighbors. -/
theorem parent_eq_or_horizNeighbor {D : ℕ} {p q : DiscPoint D} (h : IsHorizNeighbor p q) :
    p.parent = q.parent ∨ IsHorizNeighbor p.parent q.parent := by
  by_cases heq : p.parent = q.parent
  · exact Or.inl heq
  · refine Or.inr ⟨by simp [h.1], heq, fun r => ?_⟩
    have hr := h.2.2 r
    simp only [parent_coord]
    have h1 : p.coord r - q.coord r ≤ 1 := (abs_le.mp hr).2
    have h2 : -1 ≤ p.coord r - q.coord r := (abs_le.mp hr).1
    rw [abs_le]
    constructor <;> omega

/-- Same-level horizontal distance `λ(p, q) = max_r |k_r(p) - k_r(q)|`. -/
def horizDist {D : ℕ} (p q : DiscPoint D) : ℕ :=
  Finset.univ.sup fun r : Fin (D - 1) => (p.coord r - q.coord r).natAbs

theorem horizDist_comm {D : ℕ} (p q : DiscPoint D) : horizDist p q = horizDist q p := by
  unfold horizDist
  congr 1
  ext r
  rw [← Int.natAbs_neg, neg_sub]

@[simp]
theorem horizDist_self {D : ℕ} (p : DiscPoint D) : horizDist p p = 0 := by
  simp [horizDist]

theorem horizDist_le_iff {D : ℕ} {p q : DiscPoint D} {m : ℕ} :
    horizDist p q ≤ m ↔ ∀ r : Fin (D - 1), (p.coord r - q.coord r).natAbs ≤ m := by
  simp [horizDist]

theorem le_horizDist {D : ℕ} (p q : DiscPoint D) (r : Fin (D - 1)) :
    (p.coord r - q.coord r).natAbs ≤ horizDist p q :=
  Finset.le_sup (f := fun s : Fin (D - 1) => (p.coord s - q.coord s).natAbs) (Finset.mem_univ r)

theorem exists_coord_eq_horizDist {D : ℕ} {p q : DiscPoint D}
    (hne : 0 < horizDist p q) :
    ∃ r : Fin (D - 1), (p.coord r - q.coord r).natAbs = horizDist p q := by
  have hfin : (Finset.univ : Finset (Fin (D - 1))).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : horizDist p q = 0 := by unfold horizDist; rw [hemp]; simp
    omega
  obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_sup Finset.univ hfin
    (fun s : Fin (D - 1) => (p.coord s - q.coord s).natAbs)
  exact ⟨r, hr.symm⟩

theorem horizDist_eq_zero_iff {D : ℕ} {p q : DiscPoint D} (hlev : p.level = q.level) :
    horizDist p q = 0 ↔ p = q := by
  rw [← Nat.le_zero, horizDist_le_iff]
  constructor
  · intro h
    ext r
    · have hr := Nat.eq_zero_of_le_zero (h r)
      have := Int.natAbs_eq_zero.mp hr
      omega
    · exact hlev
  · rintro rfl r
    simp

theorem isHorizNeighbor_iff_horizDist_eq_one {D : ℕ} {p q : DiscPoint D} :
    IsHorizNeighbor p q ↔ p.level = q.level ∧ horizDist p q = 1 := by
  constructor
  · rintro ⟨hlev, hne, hcoord⟩
    refine ⟨hlev, le_antisymm ?_ ?_⟩
    · rw [horizDist_le_iff]
      intro r
      have hr := abs_le.mp (hcoord r)
      omega
    · by_contra hlt
      have h0 : horizDist p q = 0 := by omega
      exact hne ((horizDist_eq_zero_iff hlev).mp h0)
  · rintro ⟨hlev, h1⟩
    refine ⟨hlev, ?_, fun r => ?_⟩
    · intro heq
      subst heq
      simp at h1
    · have hr : (p.coord r - q.coord r).natAbs ≤ 1 :=
        (horizDist_le_iff.mp h1.le) r
      rw [abs_le]
      omega

/-- Finset of all `2^{D-1}` children of `p ∈ 𝔹^D`. -/
def childrenFinset {D : ℕ} (p : DiscPoint D) : Finset (DiscPoint D) :=
  Finset.univ.image fun b : Fin (D - 1) → Fin 2 =>
    ⟨fun r => 2 * p.coord r + (b r : ℤ), p.level - 1⟩

theorem mem_childrenFinset_iff {D : ℕ} {p c : DiscPoint D} :
    c ∈ p.childrenFinset ↔ IsChild c p := by
  simp only [childrenFinset, Finset.mem_image, Finset.mem_univ, true_and, IsChild]
  constructor
  · rintro ⟨b, rfl⟩
    ext r
    · simp only [parent_coord]
      have hb := (b r).isLt
      omega
    · simp only [parent_level]; omega
  · intro hc
    refine ⟨fun r => ⟨(c.coord r - 2 * p.coord r).toNat, ?_⟩, ?_⟩
    · have hcr := congrArg (fun u => u.coord r) hc
      simp only [parent_coord] at hcr
      omega
    · ext r
      · have hcr := congrArg (fun u => u.coord r) hc
        simp only [parent_coord] at hcr
        dsimp
        omega
      · have hcl := congrArg level hc
        simp only [parent_level] at hcl
        dsimp
        omega

/-- Exact count of children of any cell `p ∈ 𝔹^D`: `2^{D-1}`. -/
theorem card_childrenFinset {D : ℕ} (p : DiscPoint D) :
    p.childrenFinset.card = 2 ^ (D - 1) := by
  unfold childrenFinset
  rw [Finset.card_image_of_injective]
  · simp
  · intro b₁ b₂ h
    ext r
    have hcr := congrArg (fun u => u.coord r) h
    dsimp at hcr
    omega

/-- Finset of all `3^{D-1} - 1` horizontal neighbors of `p ∈ 𝔹^D`. -/
def horizNeighborFinset {D : ℕ} (p : DiscPoint D) : Finset (DiscPoint D) :=
  (Finset.univ.filter (fun δ : Fin (D - 1) → Fin 3 => ∃ r, δ r ≠ ⟨1, by decide⟩)).image
    (fun δ => ⟨fun r => p.coord r + ((δ r : ℤ) - 1), p.level⟩)

theorem mem_horizNeighborFinset_iff {D : ℕ} {p q : DiscPoint D} :
    q ∈ p.horizNeighborFinset ↔ IsHorizNeighbor p q := by
  simp only [horizNeighborFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨δ, ⟨r₀, hr₀⟩, rfl⟩
    refine ⟨rfl, ?_, fun r => ?_⟩
    · intro heq
      have hcr := congrArg (fun u => u.coord r₀) heq
      dsimp at hcr
      have hlt := (δ r₀).isLt
      apply hr₀
      ext
      dsimp
      omega
    · dsimp
      have hlt := (δ r).isLt
      rw [abs_le]
      omega
  · intro hq
    refine ⟨fun r => ⟨(q.coord r - p.coord r + 1).toNat, by
        have hr := hq.2.2 r; rw [abs_le] at hr; omega⟩, ?_, ?_⟩
    · by_contra hall
      push Not at hall
      apply hq.2.1
      ext r
      · have hr0 := congrArg Fin.val (hall r)
        have hr := hq.2.2 r
        rw [abs_le] at hr
        dsimp at hr0
        omega
      · exact hq.1
    · ext r
      · have hr := hq.2.2 r
        rw [abs_le] at hr
        dsimp
        omega
      · exact hq.1

/-- Exact count of horizontal neighbors of any cell `p ∈ 𝔹^D`: `3^{D-1} - 1`. -/
theorem card_horizNeighborFinset {D : ℕ} (p : DiscPoint D) :
    p.horizNeighborFinset.card = 3 ^ (D - 1) - 1 := by
  unfold horizNeighborFinset
  rw [Finset.card_image_of_injective]
  · let z : Fin (D - 1) → Fin 3 := fun _ => ⟨1, by decide⟩
    have hfilt : Finset.univ.filter (fun δ : Fin (D - 1) → Fin 3 => ∃ r, δ r ≠ ⟨1, by decide⟩) =
        Finset.univ.erase z := by
      ext δ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, ne_eq,
        funext_iff, z]
      push Not
      rfl
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ z)]
    simp
  · intro δ₁ δ₂ h
    ext r
    have hcr := congrArg (fun u => u.coord r) h
    dsimp at hcr
    omega

end DiscPoint

/-- Adjacency graph of the discrete model `𝔹^D`: upward, downward, and horizontal moves. -/
@[expose] def discGraph (D : ℕ) : SimpleGraph (DiscPoint D) where
  Adj p q := p.parent = q ∨ q.parent = p ∨ DiscPoint.IsHorizNeighbor p q
  symm := ⟨fun _ _ h => by
    rcases h with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h.symm)⟩
  loopless := ⟨fun _ h => by
    rcases h with h | h | h
    · have := congrArg DiscPoint.level h; simp at this
    · have := congrArg DiscPoint.level h; simp at this
    · exact h.2.1 rfl⟩

theorem discGraph_adj_up {D : ℕ} (p : DiscPoint D) : (discGraph D).Adj p p.parent :=
  Or.inl rfl

theorem discGraph_adj_down {D : ℕ} (p : DiscPoint D) : (discGraph D).Adj p.parent p :=
  Or.inr (Or.inl rfl)

theorem discGraph_adj_horiz {D : ℕ} {p q : DiscPoint D} (h : DiscPoint.IsHorizNeighbor p q) :
    (discGraph D).Adj p q :=
  Or.inr (Or.inr h)

/-- First discrete distance `d_1(p, q)`: shortest-path distance in `discGraph D`. -/
noncomputable def d1 {D : ℕ} (p q : DiscPoint D) : ℕ :=
  (discGraph D).dist p q

/-- Number of horizontal moves in a walk of `discGraph D`. -/
@[expose] def horizMoveCount {D : ℕ} : ∀ {p q : DiscPoint D}, (discGraph D).Walk p q → ℕ
  | _, _, .nil => 0
  | p, _, .cons (v := v) _ w =>
      (if DiscPoint.IsHorizNeighbor p v then 1 else 0) + horizMoveCount w

@[simp]
theorem horizMoveCount_nil {D : ℕ} (p : DiscPoint D) :
    horizMoveCount (.nil : (discGraph D).Walk p p) = 0 := rfl

@[simp]
theorem horizMoveCount_cons {D : ℕ} {p v q : DiscPoint D}
    (h : (discGraph D).Adj p v) (w : (discGraph D).Walk v q) :
    horizMoveCount (.cons h w) =
      (if DiscPoint.IsHorizNeighbor p v then 1 else 0) + horizMoveCount w := rfl

theorem horizMoveCount_append {D : ℕ} {p q r : DiscPoint D}
    (w₁ : (discGraph D).Walk p q) (w₂ : (discGraph D).Walk q r) :
    horizMoveCount (w₁.append w₂) = horizMoveCount w₁ + horizMoveCount w₂ := by
  induction w₁ with
  | nil => simp
  | cons h w ih => simp [ih, Nat.add_assoc]

theorem horizMoveCount_reverse {D : ℕ} {p q : DiscPoint D} (w : (discGraph D).Walk p q) :
    horizMoveCount w.reverse = horizMoveCount w := by
  induction w with
  | nil => simp
  | cons h w ih =>
    rename_i u v _
    rw [SimpleGraph.Walk.reverse_cons, horizMoveCount_append, ih]
    simp only [horizMoveCount_cons, horizMoveCount_nil, Nat.add_zero]
    by_cases hh : DiscPoint.IsHorizNeighbor u v
    · have hh' : DiscPoint.IsHorizNeighbor v u := hh.symm
      simp [hh, hh', Nat.add_comm]
    · have hh' : ¬ DiscPoint.IsHorizNeighbor v u := fun h' => hh h'.symm
      simp [hh, hh']

theorem horizMoveCount_copy {D : ℕ} {p q p' q' : DiscPoint D}
    (w : (discGraph D).Walk p q) (hp : p = p') (hq : q = q') :
    horizMoveCount (w.copy hp hq) = horizMoveCount w := by
  subst hp; subst hq; rfl

/-- Purely upward walk from `p` to `p.ancestor m` of length `m` and `0` horizontal moves. -/
def upwardWalk {D : ℕ} (p : DiscPoint D) : (m : ℕ) → (discGraph D).Walk p (p.ancestor m)
  | 0 => .nil
  | m + 1 =>
    (upwardWalk p m).append (SimpleGraph.Walk.cons (discGraph_adj_up (p.ancestor m)) .nil)

theorem upwardWalk_length {D : ℕ} (p : DiscPoint D) (m : ℕ) :
    (upwardWalk p m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [upwardWalk, SimpleGraph.Walk.length_append, ih]
    rfl

theorem upwardWalk_horizMoveCount {D : ℕ} (p : DiscPoint D) (m : ℕ) :
    horizMoveCount (upwardWalk p m) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [upwardWalk, horizMoveCount_append, ih, Nat.zero_add]
    change horizMoveCount (SimpleGraph.Walk.cons (discGraph_adj_up (p.ancestor m)) .nil) = 0
    rw [horizMoveCount_cons, horizMoveCount_nil, Nat.add_zero]
    have hnot : ¬ DiscPoint.IsHorizNeighbor (p.ancestor m) (p.ancestor m).parent := by
      intro h
      have := h.1
      simp at this
    simp [hnot]

/-- Every pair of discrete points `p, q ∈ 𝔹^D` has ancestors at a common level that are equal or
horizontal neighbors. -/
theorem exists_common_level_horizDist_le_one {D : ℕ} (p q : DiscPoint D) :
    ∃ L : ℤ, p.level ≤ L ∧ q.level ≤ L ∧
      DiscPoint.horizDist
        (p.ancestor (L - p.level).toNat) (q.ancestor (L - q.level).toNat) ≤ 1 := by
  let M : ℕ :=
    Finset.univ.sup (fun r : Fin (D - 1) =>
      max (p.coord r).natAbs (q.coord r).natAbs) + 1
  let L : ℤ := max p.level q.level + (M : ℤ)
  have hpL : p.level ≤ L := by omega
  have hqL : q.level ≤ L := by omega
  refine ⟨L, hpL, hqL, ?_⟩
  rw [DiscPoint.horizDist_le_iff]
  intro r
  rw [DiscPoint.ancestor_coord, DiscPoint.ancestor_coord]
  have hmp : M ≤ (L - p.level).toNat := by omega
  have hmq : M ≤ (L - q.level).toNat := by omega
  have hrp : (p.coord r).natAbs < M := by
    have hle : max (p.coord r).natAbs (q.coord r).natAbs ≤
        Finset.univ.sup (fun s : Fin (D - 1) =>
          max (p.coord s).natAbs (q.coord s).natAbs) :=
      Finset.le_sup (f := fun s : Fin (D - 1) =>
        max (p.coord s).natAbs (q.coord s).natAbs) (Finset.mem_univ r)
    omega
  have hrq : (q.coord r).natAbs < M := by
    have hle : max (p.coord r).natAbs (q.coord r).natAbs ≤
        Finset.univ.sup (fun s : Fin (D - 1) =>
          max (p.coord s).natAbs (q.coord s).natAbs) :=
      Finset.le_sup (f := fun s : Fin (D - 1) =>
        max (p.coord s).natAbs (q.coord s).natAbs) (Finset.mem_univ r)
    omega
  have hpowp : (p.coord r).natAbs < 2 ^ (L - p.level).toNat :=
    lt_of_lt_of_le (lt_of_lt_of_le hrp hmp) (Nat.lt_two_pow_self.le)
  have hpowq : (q.coord r).natAbs < 2 ^ (L - q.level).toNat :=
    lt_of_lt_of_le (lt_of_lt_of_le hrq hmq) (Nat.lt_two_pow_self.le)
  have hdiv_bound : ∀ (a : ℤ) (k : ℕ), a.natAbs < 2 ^ k →
      -1 ≤ a / (2 ^ k : ℤ) ∧ a / (2 ^ k : ℤ) ≤ 0 := by
    intro a k hak
    have hpk : (0 : ℤ) < (2 ^ k : ℤ) := by positivity
    have hak' : (a.natAbs : ℤ) < (2 ^ k : ℤ) := by exact_mod_cast hak
    have hlt1 : -(2 ^ k : ℤ) ≤ a := by omega
    have hlt2 : a < (2 ^ k : ℤ) := by omega
    constructor
    · exact (Int.le_ediv_iff_mul_le hpk).mpr (by linarith)
    · have : a / (2 ^ k : ℤ) < 1 := (Int.ediv_lt_iff_lt_mul hpk).mpr (by linarith)
      omega
  have hp_b := hdiv_bound (p.coord r) (L - p.level).toNat hpowp
  have hq_b := hdiv_bound (q.coord r) (L - q.level).toNat hpowq
  omega

/-- Every pair `p, q ∈ 𝔹^D` is connected by a walk with at most one horizontal move. -/
theorem exists_walk_horizMoveCount_le_one {D : ℕ} (p q : DiscPoint D) :
    ∃ w : (discGraph D).Walk p q, horizMoveCount w ≤ 1 := by
  obtain ⟨L, hpL, hqL, hd⟩ := exists_common_level_horizDist_le_one p q
  set mp := (L - p.level).toNat
  set mq := (L - q.level).toNat
  have hlev : (p.ancestor mp).level = (q.ancestor mq).level := by
    simp [mp, mq]; omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with h0 | h1
  · have heq : p.ancestor mp = q.ancestor mq := (DiscPoint.horizDist_eq_zero_iff hlev).mp h0
    let w : (discGraph D).Walk p q :=
      (upwardWalk p mp).append (((upwardWalk q mq).copy rfl heq.symm).reverse)
    refine ⟨w, ?_⟩
    rw [horizMoveCount_append, upwardWalk_horizMoveCount, horizMoveCount_reverse,
      horizMoveCount_copy, upwardWalk_horizMoveCount]
    omega
  · have hnbr : DiscPoint.IsHorizNeighbor (p.ancestor mp) (q.ancestor mq) :=
      DiscPoint.isHorizNeighbor_iff_horizDist_eq_one.mpr ⟨hlev, h1⟩
    let w : (discGraph D).Walk p q :=
      (upwardWalk p mp).append
        (SimpleGraph.Walk.cons (discGraph_adj_horiz hnbr) (upwardWalk q mq).reverse)
    refine ⟨w, ?_⟩
    rw [horizMoveCount_append, upwardWalk_horizMoveCount, horizMoveCount_cons,
      horizMoveCount_reverse, upwardWalk_horizMoveCount]
    simp [hnbr]

/-- `discGraph D` is connected for all `D`. -/
theorem discGraph_connected (D : ℕ) : (discGraph D).Connected := by
  refine ⟨fun p q => ?_⟩
  obtain ⟨w, _⟩ := exists_walk_horizMoveCount_le_one p q
  exact ⟨w⟩

theorem d1_triangle {D : ℕ} (p q r : DiscPoint D) : d1 p r ≤ d1 p q + d1 q r :=
  (discGraph_connected D).dist_triangle

theorem d1_pos_of_ne {D : ℕ} {p q : DiscPoint D} (hne : p ≠ q) : 0 < d1 p q :=
  (discGraph_connected D).pos_dist_of_ne hne

theorem d1_le_of_walk {D : ℕ} {p q : DiscPoint D} (w : (discGraph D).Walk p q) :
    d1 p q ≤ w.length :=
  SimpleGraph.dist_le w

theorem exists_d1_walk {D : ℕ} (p q : DiscPoint D) :
    ∃ w : (discGraph D).Walk p q, w.length = d1 p q :=
  (discGraph_connected D p q).exists_walk_length_eq_dist

/-- Second discrete distance `d_2(p, q)`: minimum length of a walk in `discGraph D` from `p` to
`q` containing at most one horizontal move. -/
noncomputable def d2 {D : ℕ} (p q : DiscPoint D) : ℕ :=
  sInf { k : ℕ | ∃ w : (discGraph D).Walk p q, horizMoveCount w ≤ 1 ∧ w.length = k }

theorem d2_le_of_walk {D : ℕ} {p q : DiscPoint D} (w : (discGraph D).Walk p q)
    (hw : horizMoveCount w ≤ 1) : d2 p q ≤ w.length :=
  Nat.sInf_le ⟨w, hw, rfl⟩

theorem exists_d2_walk {D : ℕ} (p q : DiscPoint D) :
    ∃ w : (discGraph D).Walk p q, horizMoveCount w ≤ 1 ∧ w.length = d2 p q := by
  obtain ⟨w₀, hw₀⟩ := exists_walk_horizMoveCount_le_one p q
  exact Nat.sInf_mem
    (s := { k | ∃ w : (discGraph D).Walk p q, horizMoveCount w ≤ 1 ∧ w.length = k })
    ⟨w₀.length, w₀, hw₀, rfl⟩

theorem d1_le_d2 {D : ℕ} (p q : DiscPoint D) : d1 p q ≤ d2 p q := by
  obtain ⟨w, _, hw⟩ := exists_d2_walk p q
  rw [← hw]
  exact d1_le_of_walk w

theorem d1_comm {D : ℕ} (p q : DiscPoint D) : d1 p q = d1 q p :=
  SimpleGraph.dist_comm

theorem d2_comm {D : ℕ} (p q : DiscPoint D) : d2 p q = d2 q p := by
  apply le_antisymm
  · obtain ⟨w, hw, hlen⟩ := exists_d2_walk q p
    have hle := d2_le_of_walk w.reverse (by rwa [horizMoveCount_reverse])
    simpa [hlen] using hle
  · obtain ⟨w, hw, hlen⟩ := exists_d2_walk p q
    have hle := d2_le_of_walk w.reverse (by rwa [horizMoveCount_reverse])
    simpa [hlen] using hle

@[simp]
theorem d1_self {D : ℕ} (p : DiscPoint D) : d1 p p = 0 :=
  SimpleGraph.dist_self

@[simp]
theorem d2_self {D : ℕ} (p : DiscPoint D) : d2 p p = 0 :=
  Nat.eq_zero_of_le_zero (d2_le_of_walk .nil (by simp))

/-- Every edge changes level by at most `1`, so `|lev(p) - lev(q)| ≤ w.length`. -/
theorem abs_level_sub_le_walk_length {D : ℕ} {p q : DiscPoint D} (w : (discGraph D).Walk p q) :
    |p.level - q.level| ≤ (w.length : ℤ) := by
  induction w with
  | nil => simp
  | cons h w ih =>
    rename_i u v r
    have hstep : |u.level - v.level| ≤ 1 := by
      rcases h with rfl | rfl | h
      · simp
      · simp
      · simp [h.1]
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    have htri := abs_sub_le u.level v.level r.level
    linarith

/-- Every walk changes level by at most its length, so `|lev(p) - lev(q)| ≤ d_1(p, q)`. -/
theorem abs_level_sub_le_d1 {D : ℕ} (p q : DiscPoint D) :
    |p.level - q.level| ≤ (d1 p q : ℤ) := by
  obtain ⟨w, hw⟩ := (discGraph_connected D p q).exists_walk_length_eq_dist
  change |p.level - q.level| ≤ ((discGraph D).dist p q : ℤ)
  rw [← hw]
  exact abs_level_sub_le_walk_length w

/-- Distance between a point and its ancestor-or-equal equals the level difference. -/
theorem d1_of_isAncestorOrEq {D : ℕ} {q p : DiscPoint D} (h : DiscPoint.IsAncestorOrEq q p) :
    d1 p q = (q.level - p.level).toNat := by
  rcases h with ⟨m, rfl⟩
  have hle : d1 p (p.ancestor m) ≤ m := by
    have := d1_le_of_walk (upwardWalk p m)
    rwa [upwardWalk_length] at this
  have hge : m ≤ d1 p (p.ancestor m) := by
    have h1 := abs_level_sub_le_d1 p (p.ancestor m)
    simp only [DiscPoint.ancestor_level] at h1
    have h2 : |p.level - (p.level + (m : ℤ))| = (m : ℤ) := by
      rw [show p.level - (p.level + (m : ℤ)) = -(m : ℤ) by ring, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg m)]
    rw [h2] at h1
    exact_mod_cast h1
  have hm : (p.level + ↑m - p.level).toNat = m := by omega
  simp only [DiscPoint.ancestor_level, hm]
  omega

theorem d2_of_isAncestorOrEq {D : ℕ} {q p : DiscPoint D} (h : DiscPoint.IsAncestorOrEq q p) :
    d2 p q = (q.level - p.level).toNat := by
  rcases h with ⟨m, rfl⟩
  have hle : d2 p (p.ancestor m) ≤ m := by
    have := d2_le_of_walk (upwardWalk p m) (by simp [upwardWalk_horizMoveCount])
    rwa [upwardWalk_length] at this
  have hge : m ≤ d2 p (p.ancestor m) := by
    have hd := d1_le_d2 p (p.ancestor m)
    have h1 := d1_of_isAncestorOrEq (q := p.ancestor m) (p := p) ⟨m, rfl⟩
    have hm : (p.level + ↑m - p.level).toNat = m := by omega
    simp only [DiscPoint.ancestor_level, hm] at h1
    omega
  have hm : (p.level + ↑m - p.level).toNat = m := by omega
  simp only [DiscPoint.ancestor_level, hm]
  omega

/-! ### Bridge level `lev(p, q)` and canonical `d_2` formula -/

private theorem exists_bridgeOffset {D : ℕ} (p q : DiscPoint D) :
    ∃ k : ℕ, DiscPoint.horizDist
      (p.ancestor ((max p.level q.level - p.level).toNat + k))
      (q.ancestor ((max p.level q.level - q.level).toNat + k)) ≤ 1 := by
  obtain ⟨L, hpL, hqL, hd⟩ := exists_common_level_horizDist_le_one p q
  refine ⟨(L - max p.level q.level).toNat, ?_⟩
  have h1 : (L - p.level).toNat = (max p.level q.level - p.level).toNat +
      (L - max p.level q.level).toNat := by omega
  have h2 : (L - q.level).toNat = (max p.level q.level - q.level).toNat +
      (L - max p.level q.level).toNat := by omega
  rwa [← h1, ← h2]

/-- The minimum offset `k : ℕ` above `max(lev(p), lev(q))` at which the ancestors of `p` and `q`
have horizontal distance `≤ 1`. -/
noncomputable def bridgeOffset {D : ℕ} (p q : DiscPoint D) : ℕ :=
  Nat.find (exists_bridgeOffset p q)

/-- The bridge level `lev(p, q)` (Section 3, lines 516–518). -/
noncomputable def bridgeLevel {D : ℕ} (p q : DiscPoint D) : ℤ :=
  max p.level q.level + (bridgeOffset p q : ℤ)

/-- Left bridge endpoint `p̄`: the ancestor-or-equal of `p` at level `lev(p, q)`. -/
noncomputable def bridgeLeft {D : ℕ} (p q : DiscPoint D) : DiscPoint D :=
  p.ancestor ((bridgeLevel p q - p.level).toNat)

/-- Right bridge endpoint `q̄`: the ancestor-or-equal of `q` at level `lev(p, q)`. -/
noncomputable def bridgeRight {D : ℕ} (p q : DiscPoint D) : DiscPoint D :=
  q.ancestor ((bridgeLevel p q - q.level).toNat)

theorem le_bridgeLevel_left {D : ℕ} (p q : DiscPoint D) : p.level ≤ bridgeLevel p q := by
  unfold bridgeLevel; omega

theorem le_bridgeLevel_right {D : ℕ} (p q : DiscPoint D) : q.level ≤ bridgeLevel p q := by
  unfold bridgeLevel; omega

theorem bridgeLevel_comm {D : ℕ} (p q : DiscPoint D) : bridgeLevel p q = bridgeLevel q p := by
  unfold bridgeLevel bridgeOffset
  have hmax : max p.level q.level = max q.level p.level := max_comm _ _
  have hfind : Nat.find (exists_bridgeOffset p q) = Nat.find (exists_bridgeOffset q p) := by
    apply Nat.find_congr'
    intro k
    rw [hmax, DiscPoint.horizDist_comm]
  exact congrArg₂ (· + ·) hmax (congrArg Nat.cast hfind)

@[simp]
theorem bridgeLeft_level {D : ℕ} (p q : DiscPoint D) :
    (bridgeLeft p q).level = bridgeLevel p q := by
  unfold bridgeLeft
  rw [DiscPoint.ancestor_level]
  have := le_bridgeLevel_left p q
  omega

@[simp]
theorem bridgeRight_level {D : ℕ} (p q : DiscPoint D) :
    (bridgeRight p q).level = bridgeLevel p q := by
  unfold bridgeRight
  rw [DiscPoint.ancestor_level]
  have := le_bridgeLevel_right p q
  omega

theorem bridgeLeft_horizDist_bridgeRight_le_one {D : ℕ} (p q : DiscPoint D) :
    DiscPoint.horizDist (bridgeLeft p q) (bridgeRight p q) ≤ 1 := by
  have hspec := Nat.find_spec (exists_bridgeOffset p q)
  have h1 : (bridgeLevel p q - p.level).toNat =
      (max p.level q.level - p.level).toNat + bridgeOffset p q := by
    unfold bridgeLevel; omega
  have h2 : (bridgeLevel p q - q.level).toNat =
      (max p.level q.level - q.level).toNat + bridgeOffset p q := by
    unfold bridgeLevel; omega
  unfold bridgeLeft bridgeRight
  rw [h1, h2]
  exact hspec

theorem bridgeLeft_isAncestorOrEq {D : ℕ} (p q : DiscPoint D) :
    DiscPoint.IsAncestorOrEq (bridgeLeft p q) p :=
  ⟨_, rfl⟩

theorem bridgeRight_isAncestorOrEq {D : ℕ} (p q : DiscPoint D) :
    DiscPoint.IsAncestorOrEq (bridgeRight p q) q :=
  ⟨_, rfl⟩

theorem bridgeLevel_eq {D : ℕ} (p q : DiscPoint D) :
    bridgeLevel p q = max p.level q.level + bridgeOffset p q := by
  rfl

theorem bridgeLeft_eq {D : ℕ} (p q : DiscPoint D) :
    bridgeLeft p q = p.ancestor (bridgeLevel p q - p.level).toNat := by
  rfl

theorem bridgeRight_eq {D : ℕ} (p q : DiscPoint D) :
    bridgeRight p q = q.ancestor (bridgeLevel p q - q.level).toNat := by
  rfl

/-- When `p` and `q` are comparable, `bridgeOffset p q = 0` and
`bridgeLeft p q = bridgeRight p q`. -/
theorem bridgeOffset_eq_zero_of_comparable {D : ℕ} {p q : DiscPoint D}
    (h : DiscPoint.IsAncestorOrEq q p ∨ DiscPoint.IsAncestorOrEq p q) :
    bridgeOffset p q = 0 ∧ bridgeLeft p q = bridgeRight p q := by
  have h0 : DiscPoint.horizDist
      (p.ancestor ((max p.level q.level - p.level).toNat + 0))
      (q.ancestor ((max p.level q.level - q.level).toNat + 0)) ≤ 1 := by
    rcases h with hqp | hpq
    · obtain ⟨hle, heq⟩ := DiscPoint.isAncestorOrEq_iff.mp hqp
      have hmax : max p.level q.level = q.level := max_eq_right hle
      simp [hmax, heq]
    · obtain ⟨hle, heq⟩ := DiscPoint.isAncestorOrEq_iff.mp hpq
      have hmax : max p.level q.level = p.level := max_eq_left hle
      simp [hmax, heq]
  have hoff : bridgeOffset p q = 0 :=
    Nat.eq_zero_of_le_zero (Nat.find_min' (exists_bridgeOffset p q) h0)
  refine ⟨hoff, ?_⟩
  rcases h with hqp | hpq
  · obtain ⟨hle, heq⟩ := DiscPoint.isAncestorOrEq_iff.mp hqp
    have hbl : bridgeLevel p q = q.level := by unfold bridgeLevel; omega
    unfold bridgeLeft bridgeRight
    simp [hbl, heq]
  · obtain ⟨hle, heq⟩ := DiscPoint.isAncestorOrEq_iff.mp hpq
    have hbl : bridgeLevel p q = p.level := by unfold bridgeLevel; omega
    unfold bridgeLeft bridgeRight
    simp [hbl, heq]

/-- When neither `p` nor `q` is an ancestor-or-equal of the other, `bridgeLeft p q` and
`bridgeRight p q` are horizontal neighbors. -/
theorem bridgeLeft_isHorizNeighbor_bridgeRight {D : ℕ} {p q : DiscPoint D}
    (h1 : ¬ DiscPoint.IsAncestorOrEq q p) (h2 : ¬ DiscPoint.IsAncestorOrEq p q) :
    DiscPoint.IsHorizNeighbor (bridgeLeft p q) (bridgeRight p q) := by
  have hle := bridgeLeft_horizDist_bridgeRight_le_one p q
  have hlev : (bridgeLeft p q).level = (bridgeRight p q).level := by simp
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1'
  · exfalso
    have heq : bridgeLeft p q = bridgeRight p q :=
      (DiscPoint.horizDist_eq_zero_iff hlev).mp h0
    by_cases hoff : bridgeOffset p q = 0
    · have hbl : bridgeLevel p q = max p.level q.level := by unfold bridgeLevel; omega
      rcases le_total p.level q.level with hpq | hqp
      · apply h1
        have : (bridgeLevel p q - q.level).toNat = 0 := by omega
        unfold bridgeLeft bridgeRight at heq
        rw [this, DiscPoint.ancestor_zero] at heq
        exact ⟨_, heq⟩
      · apply h2
        have : (bridgeLevel p q - p.level).toNat = 0 := by omega
        unfold bridgeLeft bridgeRight at heq
        rw [this, DiscPoint.ancestor_zero] at heq
        exact ⟨_, heq.symm⟩
    · set k := bridgeOffset p q - 1
      have hlt : k < Nat.find (exists_bridgeOffset p q) := by
        change bridgeOffset p q - 1 < bridgeOffset p q
        omega
      have hmin := Nat.find_min (exists_bridgeOffset p q) hlt
      apply hmin
      rw [DiscPoint.horizDist_le_iff]
      intro r
      have hpar : (p.ancestor ((max p.level q.level - p.level).toNat + k)).parent =
          (q.ancestor ((max p.level q.level - q.level).toNat + k)).parent := by
        have h1e : (bridgeLevel p q - p.level).toNat =
            (max p.level q.level - p.level).toNat + k + 1 := by unfold bridgeLevel; omega
        have h2e : (bridgeLevel p q - q.level).toNat =
            (max p.level q.level - q.level).toNat + k + 1 := by unfold bridgeLevel; omega
        unfold bridgeLeft bridgeRight at heq
        rw [h1e, h2e, DiscPoint.ancestor_succ, DiscPoint.ancestor_succ] at heq
        exact heq
      have hcr := congrArg (fun u => u.coord r) hpar
      simp only [DiscPoint.parent_coord] at hcr
      omega
  · exact DiscPoint.isHorizNeighbor_iff_horizDist_eq_one.mpr ⟨hlev, h1'⟩

/-- If `bridgeOffset p q > 0`, then one level below the bridge the ancestors of `p` and `q` have
horizontal distance `≥ 2`. -/
theorem horizDist_ge_two_below_bridge {D : ℕ} {p q : DiscPoint D}
    (hoff : 0 < bridgeOffset p q) :
    2 ≤ DiscPoint.horizDist
      (p.ancestor ((bridgeLevel p q - 1 - p.level).toNat))
      (q.ancestor ((bridgeLevel p q - 1 - q.level).toNat)) := by
  set k := bridgeOffset p q - 1
  have hlt : k < Nat.find (exists_bridgeOffset p q) := by
    change bridgeOffset p q - 1 < bridgeOffset p q
    omega
  have hmin := Nat.find_min (exists_bridgeOffset p q) hlt
  have h1 : (bridgeLevel p q - 1 - p.level).toNat =
      (max p.level q.level - p.level).toNat + k := by unfold bridgeLevel; omega
  have h2 : (bridgeLevel p q - 1 - q.level).toNat =
      (max p.level q.level - q.level).toNat + k := by unfold bridgeLevel; omega
  rw [h1, h2]
  omega

/-- If ancestors of `p` and `q` at level `L ≥ max p.level q.level` have horizontal distance `≤ 1`,
then `bridgeLevel p q ≤ L`. -/
theorem bridgeLevel_le_of_horizDist_le_one {D : ℕ} {p q : DiscPoint D} {L : ℤ}
    (hpL : p.level ≤ L) (hqL : q.level ≤ L)
    (hhd : DiscPoint.horizDist (p.ancestor (L - p.level).toNat)
      (q.ancestor (L - q.level).toNat) ≤ 1) :
    bridgeLevel p q ≤ L := by
  have h1 : (max p.level q.level - p.level).toNat + (L - max p.level q.level).toNat =
      (L - p.level).toNat := by omega
  have h2 : (max p.level q.level - q.level).toNat + (L - max p.level q.level).toNat =
      (L - q.level).toNat := by omega
  rw [← h1, ← h2] at hhd
  have hoff : bridgeOffset p q ≤ (L - max p.level q.level).toNat :=
    Nat.find_min' (exists_bridgeOffset p q) hhd
  rw [bridgeLevel_eq]
  omega

private theorem exists_common_ancestor_of_horizMoveCount_zero {D : ℕ} {p q : DiscPoint D}
    (w : (discGraph D).Walk p q) (hw : horizMoveCount w = 0) :
    ∃ a : DiscPoint D, DiscPoint.IsAncestorOrEq a p ∧ DiscPoint.IsAncestorOrEq a q ∧
      (a.level - p.level) + (a.level - q.level) ≤ (w.length : ℤ) := by
  induction w with
  | nil => exact ⟨_, ⟨0, rfl⟩, ⟨0, rfl⟩, by simp⟩
  | cons h w ih =>
    rename_i u v r
    have hwl : ((SimpleGraph.Walk.cons h w).length : ℤ) = (w.length : ℤ) + 1 := by
      simp [SimpleGraph.Walk.length_cons]
    simp only [horizMoveCount_cons, Nat.add_eq_zero_iff] at hw
    have hnot : ¬ DiscPoint.IsHorizNeighbor u v := by
      intro h'; simp [h'] at hw
    obtain ⟨a, hav, har, hlen⟩ := ih hw.2
    rcases h with rfl | hpar | hnbr
    · have hau : DiscPoint.IsAncestorOrEq a u := hav.trans ⟨1, rfl⟩
      refine ⟨a, hau, har, ?_⟩
      simp only [DiscPoint.parent_level] at hlen
      linarith
    · rcases hav with ⟨m, rfl⟩
      cases m with
      | zero =>
        have huv : DiscPoint.IsAncestorOrEq u v := ⟨1, hpar⟩
        have har' : DiscPoint.IsAncestorOrEq v r := har
        refine ⟨u, ⟨0, rfl⟩, huv.trans har', ?_⟩
        simp only [DiscPoint.ancestor_zero] at hlen
        have hl : u.level = v.level + 1 := by rw [← hpar]; simp
        linarith
      | succ m =>
        refine ⟨v.ancestor (m + 1), ⟨m, by rw [← hpar, DiscPoint.parent_ancestor]⟩, har, ?_⟩
        have hl : u.level = v.level + 1 := by rw [← hpar]; simp
        linarith
    · exact absurd hnbr hnot

private theorem split_walk_horizMoveCount_one {D : ℕ} {p q : DiscPoint D}
    (w : (discGraph D).Walk p q) (hw : horizMoveCount w = 1) :
    ∃ (u v : DiscPoint D) (w₁ : (discGraph D).Walk p u) (w₂ : (discGraph D).Walk v q),
      DiscPoint.IsHorizNeighbor u v ∧
      horizMoveCount w₁ = 0 ∧ horizMoveCount w₂ = 0 ∧
      w₁.length + 1 + w₂.length = w.length := by
  induction w with
  | nil => simp at hw
  | cons h w ih =>
    rename_i a b c
    simp only [horizMoveCount_cons] at hw
    by_cases hnbr : DiscPoint.IsHorizNeighbor a b
    · simp only [hnbr, ↓reduceIte] at hw
      have hw0 : horizMoveCount w = 0 := by omega
      exact ⟨a, b, .nil, w, hnbr, rfl, hw0, by simp [Nat.add_comm]⟩
    · simp only [hnbr, ↓reduceIte, Nat.zero_add] at hw
      obtain ⟨u, v, w₁, w₂, huv, h1, h2, hlen⟩ := ih hw
      refine ⟨u, v, .cons h w₁, w₂, huv, ?_, h2, ?_⟩
      · simp [hnbr, h1]
      · simp [← hlen]; omega

/-- Ancestors at any level `L ≥ lev(u)` of horizontal neighbors `u, v` have `horizDist ≤ 1`. -/
theorem horizDist_ancestor_le_one_of_horizNeighbor {D : ℕ} {u v : DiscPoint D}
    (h : DiscPoint.IsHorizNeighbor u v) (m : ℕ) :
    DiscPoint.horizDist (u.ancestor m) (v.ancestor m) ≤ 1 := by
  induction m with
  | zero =>
    exact (DiscPoint.isHorizNeighbor_iff_horizDist_eq_one.mp h).2.le
  | succ m ih =>
    have hlev : (u.ancestor m).level = (v.ancestor m).level := by simp [h.1]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ih with h0 | h1
    · have heq := (DiscPoint.horizDist_eq_zero_iff hlev).mp h0
      simp [heq]
    · have hnbr := DiscPoint.isHorizNeighbor_iff_horizDist_eq_one.mpr ⟨hlev, h1⟩
      rcases DiscPoint.parent_eq_or_horizNeighbor hnbr with heq | hnbr'
      · simp [heq]
      · exact (DiscPoint.isHorizNeighbor_iff_horizDist_eq_one.mp hnbr').2.le

/-- Exact canonical formula for `d_2(p, q)` when neither point is an ancestor-or-equal of the other:
`d_2(p, q) = (lev(p, q) - lev(p)) + 1 + (lev(p, q) - lev(q))`. -/
theorem d2_eq_of_incomparable {D : ℕ} {p q : DiscPoint D}
    (h1 : ¬ DiscPoint.IsAncestorOrEq q p) (h2 : ¬ DiscPoint.IsAncestorOrEq p q) :
    d2 p q = (bridgeLevel p q - p.level).toNat + 1 + (bridgeLevel p q - q.level).toNat := by
  have hnbr := bridgeLeft_isHorizNeighbor_bridgeRight h1 h2
  have hpL := le_bridgeLevel_left p q
  have hqL := le_bridgeLevel_right p q
  have hle :
      d2 p q ≤ (bridgeLevel p q - p.level).toNat + 1 + (bridgeLevel p q - q.level).toNat := by
    have hnbr' : DiscPoint.IsHorizNeighbor
        (p.ancestor (bridgeLevel p q - p.level).toNat)
        (q.ancestor (bridgeLevel p q - q.level).toNat) := hnbr
    let wL := upwardWalk p (bridgeLevel p q - p.level).toNat
    let wR := (upwardWalk q (bridgeLevel p q - q.level).toNat).reverse
    let w : (discGraph D).Walk p q :=
      wL.append (SimpleGraph.Walk.cons (discGraph_adj_horiz hnbr') wR)
    have hwc : horizMoveCount w ≤ 1 := by
      simp only [w, wL, wR, horizMoveCount_append, upwardWalk_horizMoveCount,
        horizMoveCount_cons, horizMoveCount_reverse, hnbr', ↓reduceIte]
      omega
    have hwalk := d2_le_of_walk w hwc
    have hlen : w.length =
        (bridgeLevel p q - p.level).toNat + 1 + (bridgeLevel p q - q.level).toNat := by
      simp only [w, wL, wR, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_reverse, upwardWalk_length]
      omega
    omega
  obtain ⟨w, hwh, hwlen⟩ := exists_d2_walk p q
  have hge :
      (bridgeLevel p q - p.level).toNat + 1 + (bridgeLevel p q - q.level).toNat ≤ w.length := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hwh with h0 | h1'
    · obtain ⟨a, hap, haq, halen⟩ := exists_common_ancestor_of_horizMoveCount_zero w h0
      have hpa : p.level < a.level := by
        have hle' := (DiscPoint.isAncestorOrEq_iff.mp hap).1
        rcases eq_or_lt_of_le hle' with heq | hlt
        · exfalso; apply h2
          obtain ⟨m, hm⟩ := hap
          have hm0 : m = 0 := by have := congrArg DiscPoint.level hm; simp at this; omega
          subst hm0; rw [DiscPoint.ancestor_zero] at hm; rwa [hm]
        · exact hlt
      have hqa : q.level < a.level := by
        have hle' := (DiscPoint.isAncestorOrEq_iff.mp haq).1
        rcases eq_or_lt_of_le hle' with heq | hlt
        · exfalso; apply h1
          obtain ⟨m, hm⟩ := haq
          have hm0 : m = 0 := by have := congrArg DiscPoint.level hm; simp at this; omega
          subst hm0; rw [DiscPoint.ancestor_zero] at hm; rwa [hm]
        · exact hlt
      have hbl_le : bridgeLevel p q ≤ a.level - 1 := by
        set k := (a.level - 1 - max p.level q.level).toNat
        have hpar : (p.ancestor ((max p.level q.level - p.level).toNat + k)).parent =
            (q.ancestor ((max p.level q.level - q.level).toNat + k)).parent := by
          have hp1 : p.ancestor ((a.level - p.level).toNat) = a :=
            (DiscPoint.isAncestorOrEq_iff.mp hap).2
          have hq1 : q.ancestor ((a.level - q.level).toNat) = a :=
            (DiscPoint.isAncestorOrEq_iff.mp haq).2
          have e1 : (a.level - p.level).toNat =
              (max p.level q.level - p.level).toNat + k + 1 := by omega
          have e2 : (a.level - q.level).toNat =
              (max p.level q.level - q.level).toNat + k + 1 := by omega
          rw [e1, DiscPoint.ancestor_succ] at hp1
          rw [e2, DiscPoint.ancestor_succ] at hq1
          rw [hp1, hq1]
        have hd1 : DiscPoint.horizDist
            (p.ancestor ((max p.level q.level - p.level).toNat + k))
            (q.ancestor ((max p.level q.level - q.level).toNat + k)) ≤ 1 := by
          rw [DiscPoint.horizDist_le_iff]
          intro r
          have hcr := congrArg (fun u => u.coord r) hpar
          simp only [DiscPoint.parent_coord] at hcr
          omega
        have hoff : bridgeOffset p q ≤ k := Nat.find_min' (exists_bridgeOffset p q) hd1
        unfold bridgeLevel
        omega
      omega
    · obtain ⟨u, v, w₁, w₂, huv, h10, h20, hsum⟩ := split_walk_horizMoveCount_one w h1'
      obtain ⟨a, hap, hau, ha1⟩ := exists_common_ancestor_of_horizMoveCount_zero w₁ h10
      obtain ⟨b, hbv, hbq, hb2⟩ := exists_common_ancestor_of_horizMoveCount_zero w₂ h20
      let L : ℤ := max a.level b.level
      have hpL' : p.level ≤ L := by
        have := (DiscPoint.isAncestorOrEq_iff.mp hap).1; omega
      have hqL' : q.level ≤ L := by
        have := (DiscPoint.isAncestorOrEq_iff.mp hbq).1; omega
      have huL : u.level ≤ L := by
        have := (DiscPoint.isAncestorOrEq_iff.mp hau).1; omega
      have hvL : v.level ≤ L := by
        have := (DiscPoint.isAncestorOrEq_iff.mp hbv).1; omega
      have hp_eq_u : p.ancestor (L - p.level).toNat = u.ancestor (L - u.level).toNat := by
        have hpa := (DiscPoint.isAncestorOrEq_iff.mp hap).2
        have hua := (DiscPoint.isAncestorOrEq_iff.mp hau).2
        have haL : a.level ≤ L := le_max_left _ _
        have h1a : (L - p.level).toNat = (a.level - p.level).toNat + (L - a.level).toNat := by
          have := (DiscPoint.isAncestorOrEq_iff.mp hap).1; omega
        have h2a : (L - u.level).toNat = (a.level - u.level).toNat + (L - a.level).toNat := by
          have := (DiscPoint.isAncestorOrEq_iff.mp hau).1; omega
        rw [h1a, h2a, DiscPoint.ancestor_add, DiscPoint.ancestor_add, hpa, hua]
      have hq_eq_v : q.ancestor (L - q.level).toNat = v.ancestor (L - v.level).toNat := by
        have hqb := (DiscPoint.isAncestorOrEq_iff.mp hbq).2
        have hvb := (DiscPoint.isAncestorOrEq_iff.mp hbv).2
        have hbL : b.level ≤ L := le_max_right _ _
        have h1b : (L - q.level).toNat = (b.level - q.level).toNat + (L - b.level).toNat := by
          have := (DiscPoint.isAncestorOrEq_iff.mp hbq).1; omega
        have h2b : (L - v.level).toNat = (b.level - v.level).toNat + (L - b.level).toNat := by
          have := (DiscPoint.isAncestorOrEq_iff.mp hbv).1; omega
        rw [h1b, h2b, DiscPoint.ancestor_add, DiscPoint.ancestor_add, hqb, hvb]
      have hdL : DiscPoint.horizDist (p.ancestor (L - p.level).toNat)
          (q.ancestor (L - q.level).toNat) ≤ 1 := by
        rw [hp_eq_u, hq_eq_v]
        have heq_m : (L - u.level).toNat = (L - v.level).toNat := by rw [huv.1]
        rw [heq_m]
        exact horizDist_ancestor_le_one_of_horizNeighbor huv _
      have hbl_le : bridgeLevel p q ≤ L := by
        set k := (L - max p.level q.level).toNat
        have h1e : (L - p.level).toNat = (max p.level q.level - p.level).toNat + k := by omega
        have h2e : (L - q.level).toNat = (max p.level q.level - q.level).toNat + k := by omega
        rw [h1e, h2e] at hdL
        have hoff : bridgeOffset p q ≤ k := Nat.find_min' (exists_bridgeOffset p q) hdL
        unfold bridgeLevel; omega
      have hbv_le : v.level ≤ b.level := (DiscPoint.isAncestorOrEq_iff.mp hbv).1
      have hau_le : u.level ≤ a.level := (DiscPoint.isAncestorOrEq_iff.mp hau).1
      have huv_eq : u.level = v.level := huv.1
      have hLbound : (L - p.level) + (L - q.level) ≤ (w₁.length : ℤ) + (w₂.length : ℤ) := by
        rcases le_total a.level b.level with hab | hba
        · have hL : L = b.level := max_eq_right hab
          rw [hL]; linarith
        · have hL : L = a.level := max_eq_left hba
          rw [hL]; linarith
      omega
  omega

/-- If `lev(p) ≤ lev(q)` and `r` is the ancestor-or-equal of `p` at level `lev(q)`, then
`d_2(p, q) = (lev(q) - lev(p)) + d_2(r, q)`. -/
theorem d2_eq_add_d2_ancestor {D : ℕ} {p q : DiscPoint D} (hlev : p.level ≤ q.level) :
    d2 p q = (q.level - p.level).toNat + d2 (p.ancestor (q.level - p.level).toNat) q := by
  set r := p.ancestor (q.level - p.level).toNat
  have hr_lev : r.level = q.level := by simp [r]; omega
  by_cases hrq : r = q
  · have hqp : DiscPoint.IsAncestorOrEq q p := ⟨(q.level - p.level).toNat, hrq⟩
    rw [hrq, d2_self, Nat.add_zero, d2_of_isAncestorOrEq hqp]
  · have h1 : ¬ DiscPoint.IsAncestorOrEq q p := by
      intro hqp
      exact hrq (DiscPoint.isAncestorOrEq_iff.mp hqp).2
    have h2 : ¬ DiscPoint.IsAncestorOrEq p q := by
      intro hpq
      have hle := (DiscPoint.isAncestorOrEq_iff.mp hpq).1
      have hpeq : p.level = q.level := le_antisymm hlev hle
      have h0 : (q.level - p.level).toNat = 0 := by omega
      have : p = q := by
        obtain ⟨m, hm⟩ := hpq
        have hm0 : m = 0 := by have := congrArg DiscPoint.level hm; simp at this; omega
        subst hm0; exact hm.symm
      apply hrq
      simp [r, this]
    have h1r : ¬ DiscPoint.IsAncestorOrEq q r := by
      intro hqr
      obtain ⟨m, hm⟩ := hqr
      have hm0 : m = 0 := by have := congrArg DiscPoint.level hm; simp [hr_lev] at this; omega
      subst hm0; exact hrq hm
    have h2r : ¬ DiscPoint.IsAncestorOrEq r q := by
      intro hrq'
      obtain ⟨m, hm⟩ := hrq'
      have hm0 : m = 0 := by have := congrArg DiscPoint.level hm; simp [hr_lev] at this; omega
      subst hm0; exact hrq hm.symm
    have hbl : bridgeLevel p q = bridgeLevel r q := by
      unfold bridgeLevel bridgeOffset
      have hmax1 : max p.level q.level = q.level := max_eq_right hlev
      have hmax2 : max r.level q.level = q.level := by simp [hr_lev]
      have hfind : Nat.find (exists_bridgeOffset p q) = Nat.find (exists_bridgeOffset r q) := by
        apply Nat.find_congr'
        intro k
        have hq0 : (q.level - q.level).toNat = 0 := by omega
        have hr0 : (q.level - r.level).toNat = 0 := by omega
        simp only [hmax1, hmax2, hq0, hr0, Nat.zero_add, r, ← DiscPoint.ancestor_add]
      exact congrArg₂ (· + ·) (hmax1.trans hmax2.symm) (congrArg Nat.cast hfind)
    rw [d2_eq_of_incomparable h1 h2, d2_eq_of_incomparable h1r h2r, hbl, hr_lev]
    have hbl_ge := le_bridgeLevel_right r q
    omega

/-- When `lev(p) = lev(q)` and `λ(p, q) ≥ 2`, `d_2(p, q) = d_2(p.parent, q.parent) + 2`. -/
theorem d2_eq_d2_parent_add_two {D : ℕ} {p q : DiscPoint D}
    (hlev : p.level = q.level) (hlam : 2 ≤ DiscPoint.horizDist p q) :
    d2 p q = d2 p.parent q.parent + 2 := by
  have hpq : p ≠ q := by
    intro h; subst h; simp at hlam
  have h1 : ¬ DiscPoint.IsAncestorOrEq q p := by
    intro h; obtain ⟨m, hm⟩ := h
    have : m = 0 := by have := congrArg DiscPoint.level hm; simp [hlev] at this; omega
    subst this; exact hpq hm
  have h2 : ¬ DiscPoint.IsAncestorOrEq p q := by
    intro h; obtain ⟨m, hm⟩ := h
    have : m = 0 := by have := congrArg DiscPoint.level hm; simp [hlev] at this; omega
    subst this; exact hpq hm.symm
  have hpar_ne : p.parent ≠ q.parent := by
    intro heq
    have hle : DiscPoint.horizDist p q ≤ 1 := by
      rw [DiscPoint.horizDist_le_iff]
      intro r
      have hcr := congrArg (fun u => u.coord r) heq
      simp only [DiscPoint.parent_coord] at hcr
      omega
    omega
  have hpar_lev : p.parent.level = q.parent.level := by simp [hlev]
  have h1p : ¬ DiscPoint.IsAncestorOrEq q.parent p.parent := by
    intro h; obtain ⟨m, hm⟩ := h
    have : m = 0 := by have := congrArg DiscPoint.level hm; simp at this; omega
    subst this; exact hpar_ne hm
  have h2p : ¬ DiscPoint.IsAncestorOrEq p.parent q.parent := by
    intro h; obtain ⟨m, hm⟩ := h
    have : m = 0 := by have := congrArg DiscPoint.level hm; simp at this; omega
    subst this; exact hpar_ne hm.symm
  have hbl : bridgeLevel p q = bridgeLevel p.parent q.parent := by
    have hoff_pos : 0 < bridgeOffset p q := by
      by_contra h0
      have hz : bridgeOffset p q = 0 := by omega
      have hspec := bridgeLeft_horizDist_bridgeRight_le_one p q
      unfold bridgeLeft bridgeRight bridgeLevel at hspec
      simp [hz, hlev] at hspec
      omega
    have hoff_eq : bridgeOffset p q = bridgeOffset p.parent q.parent + 1 := by
      apply le_antisymm
      · apply Nat.find_min' (exists_bridgeOffset p q)
        have hspec := bridgeLeft_horizDist_bridgeRight_le_one p.parent q.parent
        have h1e : (bridgeLevel p.parent q.parent - p.parent.level).toNat =
            bridgeOffset p.parent q.parent := by
          unfold bridgeLevel; simp only [DiscPoint.parent_level, hlev, max_self]; omega
        have h2e : (bridgeLevel p.parent q.parent - q.parent.level).toNat =
            bridgeOffset p.parent q.parent := by
          unfold bridgeLevel; simp only [DiscPoint.parent_level, hlev, max_self]; omega
        unfold bridgeLeft bridgeRight at hspec
        rw [h1e, h2e, DiscPoint.parent_ancestor, DiscPoint.parent_ancestor] at hspec
        have h0p : (max p.level q.level - p.level).toNat = 0 := by omega
        have h0q : (max p.level q.level - q.level).toNat = 0 := by omega
        simpa [h0p, h0q] using hspec
      · have hle : bridgeOffset p.parent q.parent ≤ bridgeOffset p q - 1 := by
          apply Nat.find_min' (exists_bridgeOffset p.parent q.parent)
          have hspec := bridgeLeft_horizDist_bridgeRight_le_one p q
          have h1e : (bridgeLevel p q - p.level).toNat = (bridgeOffset p q - 1) + 1 := by
            unfold bridgeLevel; omega
          have h2e : (bridgeLevel p q - q.level).toNat = (bridgeOffset p q - 1) + 1 := by
            unfold bridgeLevel; omega
          unfold bridgeLeft bridgeRight at hspec
          rw [h1e, h2e, ← DiscPoint.parent_ancestor, ← DiscPoint.parent_ancestor] at hspec
          have h0p : (max p.parent.level q.parent.level - p.parent.level).toNat = 0 := by
            simp only [DiscPoint.parent_level, hlev, max_self]; omega
          have h0q : (max p.parent.level q.parent.level - q.parent.level).toNat = 0 := by
            simp only [DiscPoint.parent_level, hlev, max_self]; omega
          rw [h0p, h0q, Nat.zero_add]
          exact hspec
        omega
    unfold bridgeLevel
    simp only [DiscPoint.parent_level, hlev, max_self, hoff_eq, Nat.cast_add, Nat.cast_one]
    omega
  rw [d2_eq_of_incomparable h1 h2, d2_eq_of_incomparable h1p h2p, hbl]
  have hge := le_bridgeLevel_left p.parent q.parent
  simp only [DiscPoint.parent_level] at hge ⊢
  omega

/-- Horizontal path bound: at the same level, `d_1(p, q) ≤ λ(p, q)`. -/
theorem d1_le_horizDist {D : ℕ} {p q : DiscPoint D} (hlev : p.level = q.level) :
    d1 p q ≤ DiscPoint.horizDist p q := by
  suffices h : ∀ m : ℕ, ∀ p q : DiscPoint D, p.level = q.level → DiscPoint.horizDist p q ≤ m →
      d1 p q ≤ m from h _ p q hlev le_rfl
  intro m
  induction m with
  | zero =>
    intro p q hlev h0
    have heq := (DiscPoint.horizDist_eq_zero_iff hlev).mp (Nat.eq_zero_of_le_zero h0)
    subst heq; simp
  | succ m ih =>
    intro p q hlev hm
    by_cases h0 : DiscPoint.horizDist p q = 0
    · have heq := (DiscPoint.horizDist_eq_zero_iff hlev).mp h0
      subst heq; simp
    · let p₁ : DiscPoint D :=
        ⟨fun r =>
          if p.coord r < q.coord r then p.coord r + 1
          else if q.coord r < p.coord r then p.coord r - 1
          else p.coord r, p.level⟩
      have hp₁_ne : p ≠ p₁ := by
        intro heq
        apply h0
        rw [← Nat.le_zero, DiscPoint.horizDist_le_iff]
        intro r
        have hcr := congrArg (fun u => u.coord r) heq
        dsimp [p₁] at hcr
        split_ifs at hcr <;> omega
      have hnbr : DiscPoint.IsHorizNeighbor p p₁ := by
        refine ⟨rfl, hp₁_ne, fun r => ?_⟩
        dsimp [p₁]
        split_ifs <;> simp
      have hd_step : DiscPoint.horizDist p₁ q ≤ m := by
        rw [DiscPoint.horizDist_le_iff]
        intro r
        have hr : (p.coord r - q.coord r).natAbs ≤ m + 1 :=
          (DiscPoint.horizDist_le_iff.mp hm) r
        dsimp [p₁]
        split_ifs <;> omega
      have htri : d1 p q ≤ d1 p p₁ + d1 p₁ q := d1_triangle p p₁ q
      have h1 : d1 p p₁ ≤ 1 := by
        simpa using d1_le_of_walk (SimpleGraph.Walk.cons (discGraph_adj_horiz hnbr) .nil)
      have h2 : d1 p₁ q ≤ m := ih p₁ q hlev hd_step
      omega

/-! ### Figure 3(a) counterexample (`sec:models`) -/

/-- Figure 3(a): `d_2` does not obey the triangle inequality on `𝔹^2`.
For `p = (0, 0)`, `q = (1, 0)`, `r = (2, 0)`, we have `d_2(p, q) = 1`, `d_2(q, r) = 1`,
and `d_2(p, r) = 3 > 1 + 1`. -/
theorem d2_not_triangle :
    ∃ p q r : DiscPoint 2, d2 p q = 1 ∧ d2 q r = 1 ∧ d2 p r = 3 := by
  let p : DiscPoint 2 := ⟨fun _ => 0, 0⟩
  let q : DiscPoint 2 := ⟨fun _ => 1, 0⟩
  let r : DiscPoint 2 := ⟨fun _ => 2, 0⟩
  refine ⟨p, q, r, ?_, ?_, ?_⟩
  · have hnbr : DiscPoint.IsHorizNeighbor p q :=
      ⟨rfl, fun h => by
          have := congrArg (fun u => u.coord ⟨0, by decide⟩) h
          simp [p, q] at this,
        fun i => by fin_cases i; simp [p, q]⟩
    have hle : d2 p q ≤ 1 :=
      d2_le_of_walk (SimpleGraph.Walk.cons (discGraph_adj_horiz hnbr) .nil) (by simp [hnbr])
    have hge : 1 ≤ d2 p q := (d1_pos_of_ne hnbr.2.1).trans_le (d1_le_d2 p q)
    omega
  · have hnbr : DiscPoint.IsHorizNeighbor q r :=
      ⟨rfl, fun h => by
          have := congrArg (fun u => u.coord ⟨0, by decide⟩) h
          simp [q, r] at this,
        fun i => by fin_cases i; simp [q, r]⟩
    have hle : d2 q r ≤ 1 :=
      d2_le_of_walk (SimpleGraph.Walk.cons (discGraph_adj_horiz hnbr) .nil) (by simp [hnbr])
    have hge : 1 ≤ d2 q r := (d1_pos_of_ne hnbr.2.1).trans_le (d1_le_d2 q r)
    omega
  · have hlam : DiscPoint.horizDist p r = 2 := by
      apply le_antisymm
      · rw [DiscPoint.horizDist_le_iff]; intro i; fin_cases i; simp [p, r]
      · exact Finset.le_sup (f := fun i : Fin 1 => (p.coord i - r.coord i).natAbs)
          (Finset.mem_univ ⟨0, by decide⟩)
    rw [d2_eq_d2_parent_add_two (p := p) (q := r) rfl (by omega)]
    have hnbr' : DiscPoint.IsHorizNeighbor p.parent r.parent :=
      ⟨rfl, fun h => by
          have := congrArg (fun u => u.coord ⟨0, by decide⟩) h
          simp [p, r] at this,
        fun i => by fin_cases i; simp [p, r]⟩
    have hle : d2 p.parent r.parent ≤ 1 :=
      d2_le_of_walk (SimpleGraph.Walk.cons (discGraph_adj_horiz hnbr') .nil) (by simp [hnbr'])
    have hge : 1 ≤ d2 p.parent r.parent :=
      (d1_pos_of_ne hnbr'.2.1).trans_le (d1_le_d2 p.parent r.parent)
    omega

end Papers.arxiv_2402_14604
