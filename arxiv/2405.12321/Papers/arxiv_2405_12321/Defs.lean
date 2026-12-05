module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaston A. Brouwer, Jonathan Joe,
   Abby A. Noble, Matt Noble, "Problems on the Triangular Lattice", arXiv:2405.12321 (v1),
   https://arxiv.org/abs/2405.12321v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Grid.TriangularLattice
public import PaperLib.Geometry.Euclidean.EquilateralTriangle

/-!
# Planar Triangular Lattice Regions, Equilateral Triples, and Hypergraph Chromatic Numbers

Foundational geometric and combinatorial objects for Gaston A. Brouwer, Jonathan Joe, Abby A. Noble,
and Matt Noble, *Problems on the Triangular Lattice* (`arXiv:2405.12321v1`), modeled in
`EuclideanSpace ℝ (Fin 2)`:

* **Planar triangular lattice embedding** (`Papers.arxiv_2405_12321.triangularPoint`): embeds
  `(i, j) : ℤ × ℤ` as `(i + j / 2, √3 / 2 · j) ∈ ℝ²`, with additivity, injectivity, quadratic
  distance formula, and unit-distance correspondence with `SimpleGraph.triangularLatticeGraph`.
* **Finite $n$-row lattice $T_n$ and infinite $n$-row stripe $S_n$**
  (`Papers.arxiv_2405_12321.triangularRowCoords`, `Papers.arxiv_2405_12321.triangularRowLattice`,
  `triangularStripe`): coordinate and planar models with $|T_n| = n(n + 1) / 2$.
* **Euclidean equilateral triples and $60^\circ$ lattice rotations**
  (`Papers.arxiv_2405_12321.IsEquilateralTriple`, `Papers.arxiv_2405_12321.latticeRotCCW`,
  `latticeRotCW`, `IsEquilateralCoords`): affine-triangle and
  metric characterizations, isometry invariance, and lattice third-vertex classification.
* **Equilateral triangle enumeration in $T_n$** (`triangularEquilateralCount`,
  `triangularHorizEquilateralCount`, `triangularPairCount`):
  upright minimal bounding subtriangle bijection and closed forms for $\alpha(n), \beta(n),
  \gamma(n)$.
* **Proper colorings and chromatic numbers $f(n)$ and $g(n)$**
  (`IsProperTriangularColoring`, `IsProperStripeColoring`,
  `triangularChromatic`, `stripeChromatic`): planar and
  coordinate colorings, attainment, monotonicity, and bounds $f(n) \le g(n) \le n$.

## Main declarations

* `Papers.arxiv_2405_12321.triangularPoint`, `Papers.arxiv_2405_12321.dist_sq_triangularPoint`,
  `Papers.arxiv_2405_12321.dist_triangularPoint_eq_one_iff`
* `Papers.arxiv_2405_12321.triangularRowCoords`, `Papers.arxiv_2405_12321.triangularRowLattice`,
  `Papers.arxiv_2405_12321.triangularStripe`, `Papers.arxiv_2405_12321.card_triangularRowLattice`
* `Papers.arxiv_2405_12321.latticeRotCCW`, `Papers.arxiv_2405_12321.latticeRotCW`,
  `Papers.arxiv_2405_12321.IsEquilateralTriple`, `Papers.arxiv_2405_12321.IsEquilateralCoords`,
  `Papers.arxiv_2405_12321.isEquilateralTriple_map_triangularPoint_iff`
* `equilateralHyperedges`, `triangularEquilateralCount`,
  `HasHorizontalBottom`, `horizEquilateralHyperedges`,
  `triangularHorizEquilateralCount`, `triangularPairCount`
* `IsProperTriangularColoring`, `IsProperCoordsColoring`,
  `IsProperStripeColoring`, `IsProperStripeCoordsColoring`,
  `Papers.arxiv_2405_12321.triangularChromatic`, `Papers.arxiv_2405_12321.stripeChromatic`

## Source correspondence

* Section 1 (`lines 71–93`): Question 1 (`\label{mainproblem}`), $T_n$, proper colorings, $f(n)$,
  $\alpha(n) = (n^4 + 2n^3 - n^2 - 2n) / 24$, and $\beta(n) = (n^3 - n) / 6$.
* Section 2 (`lines 185–201`): infinite $n$-row stripe $S_n$ and its chromatic number $g(n)$.
* Section 3 (`lines 409–410`): total pair count $\gamma(n) = \binom{|T_n|}{2} = 3\alpha(n)$.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2405_12321

open Combinatorics Combinatorics.Grid

/-! ### Planar triangular lattice embedding -/

/-- Embedding of $(i, j) \in \mathbb{Z} \times \mathbb{Z}$ into $\mathbb{R}^2$ as
$(i + j / 2, \frac{\sqrt{3}}{2} j)$. -/
noncomputable def triangularPoint (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(p.1 : ℝ) + (p.2 : ℝ) / 2, Real.sqrt 3 / 2 * (p.2 : ℝ)]

/-- Definitional unfolding of `Combinatorics.Grid.triangularPoint`. -/
theorem triangularPoint_def (p : ℤ × ℤ) :
    triangularPoint p = !₂[(p.1 : ℝ) + (p.2 : ℝ) / 2, Real.sqrt 3 / 2 * (p.2 : ℝ)] := rfl

@[simp, grind =] theorem triangularPoint_apply_zero (p : ℤ × ℤ) :
    triangularPoint p 0 = (p.1 : ℝ) + (p.2 : ℝ) / 2 := rfl

@[simp, grind =] theorem triangularPoint_apply_one (p : ℤ × ℤ) :
    triangularPoint p 1 = Real.sqrt 3 / 2 * (p.2 : ℝ) := rfl

/-- `Combinatorics.Grid.triangularPoint` maps $(0, 0)$ to $0 \in \mathbb{R}^2$. -/
@[simp, grind =] theorem triangularPoint_zero : triangularPoint 0 = 0 := by
  ext c; fin_cases c <;> simp

/-- `Combinatorics.Grid.triangularPoint` is additive on $\mathbb{Z} \times \mathbb{Z}$. -/
theorem triangularPoint_add (p q : ℤ × ℤ) :
    triangularPoint (p + q) = triangularPoint p + triangularPoint q := by
  ext c; fin_cases c <;> simp <;> ring

/-- `Combinatorics.Grid.triangularPoint` commutes with subtraction. -/
theorem triangularPoint_sub (p q : ℤ × ℤ) :
    triangularPoint (p - q) = triangularPoint p - triangularPoint q := by
  ext c; fin_cases c <;> simp <;> ring

/-- `Combinatorics.Grid.triangularPoint` commutes with negation. -/
theorem triangularPoint_neg (p : ℤ × ℤ) :
    triangularPoint (-p) = -triangularPoint p := by
  ext c; fin_cases c <;> simp; ring

/-- The planar triangular lattice embedding `Combinatorics.Grid.triangularPoint` is injective. -/
theorem triangularPoint_injective : Function.Injective triangularPoint := by
  intro p q hpq
  have h1 : Real.sqrt 3 / 2 * (p.2 : ℝ) = Real.sqrt 3 / 2 * (q.2 : ℝ) := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hpq
  have hp2r : (p.2 : ℝ) = (q.2 : ℝ) := mul_left_cancel₀ (by positivity) h1
  have h0 : (p.1 : ℝ) + (p.2 : ℝ) / 2 = (q.1 : ℝ) + (q.2 : ℝ) / 2 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hpq
  exact Prod.ext (Int.cast_injective (show (p.1 : ℝ) = (q.1 : ℝ) by linarith))
    (Int.cast_injective hp2r)

@[simp, grind =] theorem triangularPoint_inj {p q : ℤ × ℤ} :
    triangularPoint p = triangularPoint q ↔ p = q := triangularPoint_injective.eq_iff

/-- Squared Euclidean distance between `triangularPoint p` and `triangularPoint q`. -/
theorem dist_sq_triangularPoint (p q : ℤ × ℤ) :
    dist (triangularPoint p) (triangularPoint q) ^ 2 =
      (q.1 - p.1 : ℝ) ^ 2 + (q.1 - p.1 : ℝ) * (q.2 - p.2 : ℝ) + (q.2 - p.2 : ℝ) ^ 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  rw [dist_comm, dist_eq_norm, ← triangularPoint_sub, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two]
  simp only [Fin.isValue, triangularPoint_apply_zero, triangularPoint_apply_one, Prod.fst_sub,
    Prod.snd_sub, Int.cast_sub]
  nlinarith [h3]

/-- Two triangular lattice points lie at unit Euclidean distance iff their sheared integer
coordinates $(i + j, j)$ are adjacent in `SimpleGraph.triangularLatticeGraph`. -/
theorem dist_triangularPoint_eq_one_iff {p q : ℤ × ℤ} :
    dist (triangularPoint p) (triangularPoint q) = 1 ↔
      SimpleGraph.triangularLatticeGraph.Adj (p.1 + p.2, p.2) (q.1 + q.2, q.2) := by
  have hdn : 0 ≤ dist (triangularPoint p) (triangularPoint q) := dist_nonneg
  have hsq_one : dist (triangularPoint p) (triangularPoint q) = 1 ↔
      dist (triangularPoint p) (triangularPoint q) ^ 2 = 1 :=
    ⟨fun h ↦ by rw [h, one_pow], fun h ↦ by nlinarith⟩
  rw [hsq_one, dist_sq_triangularPoint, ← Int.cast_sub, ← Int.cast_sub,
    SimpleGraph.triangularLatticeGraph_adj, triangularDist_comm, triangularDist_def,
    Prod.mk_sub_mk, triangularNorm_mk,
    show (q.1 + q.2) - (p.1 + p.2) = (q.1 - p.1) + (q.2 - p.2) by omega]
  generalize q.1 - p.1 = dx, q.2 - p.2 = dy
  have hcast : ((dx : ℝ) ^ 2 + (dx : ℝ) * (dy : ℝ) + (dy : ℝ) ^ 2 = 1) ↔
      dx ^ 2 + dx * dy + dy ^ 2 = 1 := ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩
  rw [hcast, show (dx + dy) - dy = dx by omega]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hdy : -1 ≤ dy ∧ dy ≤ 1 := by
      have h4 : (2 * dx + dy) ^ 2 + 3 * dy ^ 2 = 4 := by linear_combination 4 * h
      constructor <;> nlinarith [sq_nonneg (2 * dx + dy)]
    have hdx : -1 ≤ dx ∧ dx ≤ 1 := by
      have h4 : (dx + 2 * dy) ^ 2 + 3 * dx ^ 2 = 4 := by linear_combination 4 * h
      constructor <;> nlinarith [sq_nonneg (dx + 2 * dy)]
    rcases (show dx = -1 ∨ dx = 0 ∨ dx = 1 by omega) with rfl | rfl | rfl <;>
      rcases (show dy = -1 ∨ dy = 0 ∨ dy = 1 by omega) with rfl | rfl | rfl <;> omega
  · rcases (show dx = -1 ∨ dx = 0 ∨ dx = 1 by omega) with rfl | rfl | rfl <;>
      rcases (show dy = -1 ∨ dy = 0 ∨ dy = 1 by omega) with rfl | rfl | rfl <;> omega

/-! ### Finite $n$-row triangular lattice $T_n$ and infinite $n$-row stripe $S_n$ -/

/-- Coordinate set $\{(i, j) \in \mathbb{Z}^2 \mid 0 \le i, 0 \le j, i + j < n\}$ of $T_n$. -/
def triangularRowCoords (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Ico (0 : ℤ) n) ×ˢ (Finset.Ico (0 : ℤ) n)).filter fun p ↦ p.1 + p.2 < (n : ℤ)

/-- Definitional unfolding of `Combinatorics.Grid.triangularRowCoords`. -/
theorem triangularRowCoords_def (n : ℕ) :
    triangularRowCoords n =
      ((Finset.Ico (0 : ℤ) n) ×ˢ (Finset.Ico (0 : ℤ) n)).filter fun p ↦ p.1 + p.2 < (n : ℤ) := rfl

@[simp, grind =] theorem mem_triangularRowCoords {n : ℕ} {p : ℤ × ℤ} :
    p ∈ triangularRowCoords n ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 < (n : ℤ) := by
  rw [triangularRowCoords_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico,
    Finset.mem_Ico]; omega

/-- The $0$-row coordinate triangle is empty. -/
@[simp, grind =] theorem triangularRowCoords_zero : triangularRowCoords 0 = ∅ := by
  ext p; simp only [mem_triangularRowCoords, Nat.cast_zero, Finset.notMem_empty, iff_false]; omega

/-- Monotonicity of `Combinatorics.Grid.triangularRowCoords` in $n$. -/
theorem triangularRowCoords_mono {m n : ℕ} (h : m ≤ n) :
    triangularRowCoords m ⊆ triangularRowCoords n := by
  intro p hp; rw [mem_triangularRowCoords] at hp ⊢; omega

private lemma card_triangularRowCoords_succ (n : ℕ) :
    #(triangularRowCoords (n + 1)) = #(triangularRowCoords n) + (n + 1) := by
  let g : ℕ → ℤ × ℤ := fun k ↦ ((k : ℤ), (n : ℤ) - (k : ℤ))
  have hginj : Function.Injective g := fun a b hab ↦ Int.ofNat.inj (congrArg Prod.fst hab)
  let diag : Finset (ℤ × ℤ) := (Finset.range (n + 1)).image g
  have hdisj : Disjoint (triangularRowCoords n) diag := by
    rw [Finset.disjoint_left]; intro p hp hdiag
    rw [mem_triangularRowCoords] at hp
    simp only [diag, Finset.mem_image, Finset.mem_range, g] at hdiag
    rcases hdiag with ⟨k, _, rfl⟩; omega
  have hunion : triangularRowCoords (n + 1) = triangularRowCoords n ∪ diag := by
    ext p
    simp only [mem_triangularRowCoords, Finset.mem_union, diag, Finset.mem_image, Finset.mem_range,
      g, Nat.cast_add, Nat.cast_one]
    refine ⟨fun hp ↦ ?_, fun hp ↦ by rcases hp with hp | ⟨k, hk, rfl⟩ <;> omega⟩
    by_cases hlt : p.1 + p.2 < (n : ℤ)
    · exact Or.inl ⟨hp.1, hp.2.1, hlt⟩
    · exact Or.inr ⟨p.1.toNat, by omega, Prod.ext (Int.toNat_of_nonneg hp.1) (by omega)⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hginj,
    Finset.card_range]

/-- Twice the cardinality of `triangularRowCoords n` equals $n(n + 1)$. -/
theorem two_mul_card_triangularRowCoords (n : ℕ) :
    2 * #(triangularRowCoords n) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [card_triangularRowCoords_succ]; linarith

/-- `triangularRowCoords n` has $n(n + 1) / 2$ points. -/
@[simp, grind =] theorem card_triangularRowCoords (n : ℕ) :
    #(triangularRowCoords n) = n * (n + 1) / 2 := by
  have h := two_mul_card_triangularRowCoords n; omega

/-- The $n$-row planar triangular lattice $T_n \subset \mathbb{R}^2$. -/
noncomputable def triangularRowLattice (n : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (triangularRowCoords n).map ⟨triangularPoint, triangularPoint_injective⟩

/-- Definitional unfolding of `Combinatorics.Grid.triangularRowLattice`. -/
theorem triangularRowLattice_def (n : ℕ) :
    triangularRowLattice n =
      (triangularRowCoords n).map ⟨triangularPoint, triangularPoint_injective⟩ := rfl

@[simp, grind =] theorem mem_triangularRowLattice {n : ℕ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ triangularRowLattice n ↔ ∃ p ∈ triangularRowCoords n, triangularPoint p = x := by
  simp [triangularRowLattice_def]

/-- The $0$-row planar triangular lattice $T_0$ is empty. -/
@[simp, grind =] theorem triangularRowLattice_zero : triangularRowLattice 0 = ∅ := by
  simp [triangularRowLattice_def]

/-- Monotonicity of $T_n$ in the row count: $T_m \subseteq T_n$ for $m \le n$. -/
theorem triangularRowLattice_mono {m n : ℕ} (h : m ≤ n) :
    triangularRowLattice m ⊆ triangularRowLattice n :=
  Finset.map_subset_map.mpr (triangularRowCoords_mono h)

/-- The $n$-row triangular lattice $T_n$ contains $n(n + 1) / 2$ points. -/
@[simp, grind =] theorem card_triangularRowLattice (n : ℕ) :
    #(triangularRowLattice n) = n * (n + 1) / 2 := by
  rw [triangularRowLattice_def, Finset.card_map, card_triangularRowCoords]

/-- Twice the cardinality of $T_n$ equals $n(n + 1)$. -/
theorem two_mul_card_triangularRowLattice (n : ℕ) :
    2 * #(triangularRowLattice n) = n * (n + 1) := by
  rw [triangularRowLattice_def, Finset.card_map, two_mul_card_triangularRowCoords]

/-- The infinite $n$-row horizontal stripe $S_n \subset \mathbb{R}^2$. -/
def triangularStripe (n : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ (i : ℤ) (j : ℕ), j < n ∧ x = triangularPoint (i, (j : ℤ))}

/-- Definitional unfolding of `Combinatorics.Grid.triangularStripe`. -/
theorem triangularStripe_def (n : ℕ) :
    triangularStripe n = {x | ∃ (i : ℤ) (j : ℕ), j < n ∧ x = triangularPoint (i, (j : ℤ))} := rfl

@[simp, grind =] theorem mem_triangularStripe {n : ℕ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ triangularStripe n ↔ ∃ (i : ℤ) (j : ℕ), j < n ∧ x = triangularPoint (i, (j : ℤ)) := Iff.rfl

/-- Coordinate membership in `triangularStripe n`: `triangularPoint p ∈ S_n` iff $0 \le p_2 < n$. -/
theorem triangularPoint_mem_triangularStripe {n : ℕ} {p : ℤ × ℤ} :
    triangularPoint p ∈ triangularStripe n ↔ 0 ≤ p.2 ∧ p.2 < (n : ℤ) := by
  rw [mem_triangularStripe]
  refine ⟨fun ⟨i, j, hj, hp⟩ ↦ ?_, fun ⟨h0, hlt⟩ ↦ ⟨p.1, p.2.toNat, by omega, ?_⟩⟩
  · have hp2 : p.2 = (j : ℤ) := congrArg Prod.snd (triangularPoint_injective hp)
    omega
  · exact congrArg triangularPoint (Prod.ext rfl (Int.toNat_of_nonneg h0).symm)

/-- The $0$-row stripe $S_0$ is empty. -/
@[simp, grind =] theorem triangularStripe_zero : triangularStripe 0 = ∅ := by ext x; simp

/-- Monotonicity of $S_n$ in the row count: $S_m \subseteq S_n$ for $m \le n$. -/
theorem triangularStripe_mono {m n : ℕ} (h : m ≤ n) :
    triangularStripe m ⊆ triangularStripe n := by
  rintro x ⟨i, j, hj, rfl⟩; exact ⟨i, j, hj.trans_le h, rfl⟩

/-- Every $n$-row finite triangular lattice $T_n$ embeds as a subset of $S_n$. -/
theorem coe_triangularRowLattice_subset_triangularStripe (n : ℕ) :
    (triangularRowLattice n : Set (EuclideanSpace ℝ (Fin 2))) ⊆ triangularStripe n := by
  intro x hx; rcases mem_triangularRowLattice.mp hx with ⟨p, hp, rfl⟩
  rw [mem_triangularRowCoords] at hp; rw [triangularPoint_mem_triangularStripe]; omega

/-! ### Euclidean equilateral $3$-subsets and $60^\circ$ lattice rotations -/

/-- Counterclockwise $60^\circ$ rotation of $q$ around $p$ in `triangularPoint` coordinates. -/
def latticeRotCCW (p q : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 - (q.2 - p.2), p.2 + (q.1 - p.1) + (q.2 - p.2))

/-- Definitional unfolding of `Combinatorics.Grid.latticeRotCCW`. -/
theorem latticeRotCCW_def (p q : ℤ × ℤ) :
    latticeRotCCW p q = (p.1 - (q.2 - p.2), p.2 + (q.1 - p.1) + (q.2 - p.2)) := rfl

@[simp, grind =] theorem latticeRotCCW_fst (p q : ℤ × ℤ) :
    (latticeRotCCW p q).1 = p.1 - (q.2 - p.2) := rfl

@[simp, grind =] theorem latticeRotCCW_snd (p q : ℤ × ℤ) :
    (latticeRotCCW p q).2 = p.2 + (q.1 - p.1) + (q.2 - p.2) := rfl

/-- Clockwise $60^\circ$ rotation of $q$ around $p$ in `triangularPoint` coordinates. -/
def latticeRotCW (p q : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 + (q.1 - p.1) + (q.2 - p.2), p.2 - (q.1 - p.1))

/-- Definitional unfolding of `Combinatorics.Grid.latticeRotCW`. -/
theorem latticeRotCW_def (p q : ℤ × ℤ) :
    latticeRotCW p q = (p.1 + (q.1 - p.1) + (q.2 - p.2), p.2 - (q.1 - p.1)) := rfl

@[simp, grind =] theorem latticeRotCW_fst (p q : ℤ × ℤ) :
    (latticeRotCW p q).1 = p.1 + (q.1 - p.1) + (q.2 - p.2) := rfl

@[simp, grind =] theorem latticeRotCW_snd (p q : ℤ × ℤ) :
    (latticeRotCW p q).2 = p.2 - (q.1 - p.1) := rfl

/-- Clockwise $60^\circ$ rotation of $q$ around $p$ equals `latticeRotCCW q p`. -/
theorem latticeRotCW_eq_latticeRotCCW_swap (p q : ℤ × ℤ) :
    latticeRotCW p q = latticeRotCCW q p := by ext <;> simp <;> omega

/-- Cyclic three-fold symmetry of `latticeRotCCW`. -/
theorem latticeRotCCW_cycle (p q : ℤ × ℤ) :
    latticeRotCCW q (latticeRotCCW p q) = p := by ext <;> simp <;> omega

/-- For $p \ne q$, `latticeRotCCW p q` is distinct from $p$. -/
theorem latticeRotCCW_ne_left {p q : ℤ × ℤ} (hpq : p ≠ q) : latticeRotCCW p q ≠ p := by
  intro h; apply hpq
  have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
  simp only [latticeRotCCW_fst, latticeRotCCW_snd] at h1 h2
  exact Prod.ext (by omega) (by omega)

/-- For $p \ne q$, `latticeRotCCW p q` is distinct from $q$. -/
theorem latticeRotCCW_ne_right {p q : ℤ × ℤ} (hpq : p ≠ q) : latticeRotCCW p q ≠ q := by
  intro h; apply hpq
  have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
  simp only [latticeRotCCW_fst, latticeRotCCW_snd] at h1 h2
  exact Prod.ext (by omega) (by omega)

/-- A finite subset $E \subset \mathbb{R}^2$ is an equilateral triple if $E$ is the vertex set of a
Euclidean equilateral `Affine.Triangle`. -/
def IsEquilateralTriple (E : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
    T.Equilateral ∧ Set.range T.points = (E : Set (EuclideanSpace ℝ (Fin 2)))

/-- Definitional unfolding of `Combinatorics.Grid.IsEquilateralTriple`. -/
theorem isEquilateralTriple_def (E : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsEquilateralTriple E ↔
      ∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
        T.Equilateral ∧ Set.range T.points = (E : Set (EuclideanSpace ℝ (Fin 2))) := Iff.rfl

/-- Equivalence characterization of `Combinatorics.Grid.IsEquilateralTriple`. -/
@[grind =] theorem isEquilateralTriple_iff {E : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsEquilateralTriple E ↔
      ∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
        T.Equilateral ∧ Set.range T.points = (E : Set (EuclideanSpace ℝ (Fin 2))) := Iff.rfl

/-- Every Euclidean equilateral triple has cardinality $3$. -/
theorem IsEquilateralTriple.card_eq_three {E : Finset (EuclideanSpace ℝ (Fin 2))}
    (hE : IsEquilateralTriple E) : #E = 3 := by
  classical
  rcases hE with ⟨T, _, hrange⟩
  have himg : Finset.univ.image T.points = E :=
    Finset.coe_injective (by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hrange])
  rw [← himg, Finset.card_image_of_injective _ T.independent.injective, Finset.card_fin]

private lemma affineIndependent_of_pairwise_dist_eq
    {a b c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r)
    (hab : dist a b = r) (hac : dist a c = r) (hbc : dist b c = r) :
    AffineIndependent ℝ ![a, b, c] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 1, Fintype.linearIndependent_iff]
  intro g hg i
  have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 1}) =
      {⟨0, by decide⟩, ⟨2, by decide⟩} := by
    ext ⟨x, hx⟩; fin_cases x
    · simp
    · exact (hx rfl).elim
    · simp
  change ∑ x ∈ (Finset.univ : Finset {x : Fin 3 // x ≠ 1}),
    g x • (![a, b, c] x -ᵥ ![a, b, c] 1) = 0 at hg
  rw [huniv, Finset.sum_pair (by decide)] at hg
  have hc0 : g ⟨0, by decide⟩ * (a 0 - b 0) + g ⟨2, by decide⟩ * (c 0 - b 0) = 0 := by
    simpa [vsub_eq_sub] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hg
  have hc1 : g ⟨0, by decide⟩ * (a 1 - b 1) + g ⟨2, by decide⟩ * (c 1 - b 1) = 0 := by
    simpa [vsub_eq_sub] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hg
  have hab2 : (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 = r ^ 2 := by
    have h := congrArg (· ^ 2) hab
    simpa [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using h
  have hcb2 : (c 0 - b 0) ^ 2 + (c 1 - b 1) ^ 2 = r ^ 2 := by
    have h := congrArg (· ^ 2) (dist_comm b c ▸ hbc)
    simpa [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using h
  have hac2 : (a 0 - c 0) ^ 2 + (a 1 - c 1) ^ 2 = r ^ 2 := by
    have h := congrArg (· ^ 2) hac
    simpa [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using h
  have hdot : 2 * ((a 0 - b 0) * (c 0 - b 0) + (a 1 - b 1) * (c 1 - b 1)) = r ^ 2 := by
    linear_combination hab2 + hcb2 - hac2
  have eq1 : g ⟨0, by decide⟩ * r ^ 2 + g ⟨2, by decide⟩ * (r ^ 2 / 2) = 0 := by
    linear_combination (a 0 - b 0) * hc0 + (a 1 - b 1) * hc1 -
      g ⟨0, by decide⟩ * hab2 - (g ⟨2, by decide⟩ / 2) * hdot
  have eq2 : g ⟨0, by decide⟩ * (r ^ 2 / 2) + g ⟨2, by decide⟩ * r ^ 2 = 0 := by
    linear_combination (c 0 - b 0) * hc0 + (c 1 - b 1) * hc1 -
      (g ⟨0, by decide⟩ / 2) * hdot - g ⟨2, by decide⟩ * hcb2
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hg0 : g ⟨0, by decide⟩ = 0 := by nlinarith
  have hg2 : g ⟨2, by decide⟩ = 0 := by nlinarith
  rcases i with ⟨x, hx⟩; fin_cases x
  · exact hg0
  · exact (hx rfl).elim
  · exact hg2

/-- Metric characterization of Euclidean equilateral triples. -/
theorem isEquilateralTriple_iff_exists_dist_pos {E : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsEquilateralTriple E ↔
      #E = 3 ∧ ∃ r > 0, ∀ x ∈ E, ∀ y ∈ E, x ≠ y → dist x y = r := by
  refine ⟨fun hE ↦ ⟨hE.card_eq_three, ?_⟩, fun ⟨hcard, r, hr, hdist⟩ ↦ ?_⟩
  · rcases hE with ⟨T, hEq, hrange⟩
    obtain ⟨r, hr, hT⟩ := hEq.exists_pos_dist_eq
    refine ⟨r, hr, fun x hx y hy hxy ↦ ?_⟩
    rcases (by rwa [hrange, Finset.mem_coe] : x ∈ Set.range T.points) with ⟨i, rfl⟩
    rcases (by rwa [hrange, Finset.mem_coe] : y ∈ Set.range T.points) with ⟨j, rfl⟩
    exact hT i j (fun hij ↦ hxy (congrArg T.points hij))
  · classical
    rcases Finset.card_eq_three.mp hcard with ⟨a, b, c, hab, hac, hbc, rfl⟩
    have ha : a ∈ ({a, b, c} : Finset (EuclideanSpace ℝ (Fin 2))) := by simp
    have hb : b ∈ ({a, b, c} : Finset (EuclideanSpace ℝ (Fin 2))) := by simp
    have hc : c ∈ ({a, b, c} : Finset (EuclideanSpace ℝ (Fin 2))) := by simp
    refine ⟨⟨![a, b, c], affineIndependent_of_pairwise_dist_eq hr (hdist a ha b hb hab)
      (hdist a ha c hc hac) (hdist b hb c hc hbc)⟩, ⟨r, fun i j hij ↦ ?_⟩, ?_⟩
    · fin_cases i <;> fin_cases j
      all_goals try exact (hij rfl).elim
      · exact hdist a ha b hb hab
      · exact hdist a ha c hc hac
      · exact hdist b hb a ha hab.symm
      · exact hdist b hb c hc hbc
      · exact hdist c hc a ha hac.symm
      · exact hdist c hc b hb hbc.symm
    · ext x
      simp only [Set.mem_range, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp at hi <;> tauto, ?_⟩
      rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

/-- Every planar metric isometry preserves equilateral triples. -/
theorem IsEquilateralTriple.map_isometry {E : Finset (EuclideanSpace ℝ (Fin 2))}
    (hE : IsEquilateralTriple E) {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : Isometry f) : IsEquilateralTriple (E.map ⟨f, hf.injective⟩) := by
  rw [isEquilateralTriple_iff_exists_dist_pos] at hE ⊢
  rcases hE with ⟨hcard, r, hr, hdist⟩
  refine ⟨by rw [Finset.card_map, hcard], r, hr, fun x hx y hy hxy ↦ ?_⟩
  rcases Finset.mem_map.mp hx with ⟨x₀, hx₀, rfl⟩
  rcases Finset.mem_map.mp hy with ⟨y₀, hy₀, rfl⟩
  change dist (f x₀) (f y₀) = r; rw [hf.dist_eq]
  exact hdist x₀ hx₀ y₀ hy₀ (fun h ↦ hxy (congrArg f h))

private lemma eq_rot60_of_sq_eq {vx vy tx ty : ℝ} (hr : 0 < vx ^ 2 + vy ^ 2)
    (ht1 : tx ^ 2 + ty ^ 2 = vx ^ 2 + vy ^ 2)
    (ht2 : (tx - vx) ^ 2 + (ty - vy) ^ 2 = vx ^ 2 + vy ^ 2) :
    (tx = (vx - Real.sqrt 3 * vy) / 2 ∧ ty = (vy + Real.sqrt 3 * vx) / 2) ∨
      (tx = (vx + Real.sqrt 3 * vy) / 2 ∧ ty = (vy - Real.sqrt 3 * vx) / 2) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have hdot : 2 * (tx * vx + ty * vy) = vx ^ 2 + vy ^ 2 := by linarith
  have hcross_sq : (2 * (-tx * vy + ty * vx)) ^ 2 = (Real.sqrt 3 * (vx ^ 2 + vy ^ 2)) ^ 2 := by
    linear_combination 4 * (vx ^ 2 + vy ^ 2) * ht1 -
      (2 * (tx * vx + ty * vy) + (vx ^ 2 + vy ^ 2)) * hdot - (vx ^ 2 + vy ^ 2) ^ 2 * h3
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcross_sq with hpos | hneg
  · have hlinx : 2 * (vx ^ 2 + vy ^ 2) * tx = (vx ^ 2 + vy ^ 2) * (vx - Real.sqrt 3 * vy) := by
      linear_combination vx * hdot - vy * hpos
    have hliny : 2 * (vx ^ 2 + vy ^ 2) * ty = (vx ^ 2 + vy ^ 2) * (vy + Real.sqrt 3 * vx) := by
      linear_combination vy * hdot + vx * hpos
    exact Or.inl ⟨by nlinarith, by nlinarith⟩
  · have hlinx : 2 * (vx ^ 2 + vy ^ 2) * tx = (vx ^ 2 + vy ^ 2) * (vx + Real.sqrt 3 * vy) := by
      linear_combination vx * hdot - vy * hneg
    have hliny : 2 * (vx ^ 2 + vy ^ 2) * ty = (vx ^ 2 + vy ^ 2) * (vy - Real.sqrt 3 * vx) := by
      linear_combination vy * hdot + vx * hneg
    exact Or.inr ⟨by nlinarith, by nlinarith⟩

/-- Exact third-vertex characterization in $\mathbb{R}^2$ for distinct lattice points $p \ne q$. -/
theorem dist_triangularPoint_eq_iff_latticeRot {p q : ℤ × ℤ} {z : EuclideanSpace ℝ (Fin 2)}
    (hpq : p ≠ q) :
    (dist (triangularPoint p) z = dist (triangularPoint p) (triangularPoint q) ∧
      dist (triangularPoint q) z = dist (triangularPoint p) (triangularPoint q)) ↔
      z = triangularPoint (latticeRotCCW p q) ∨ z = triangularPoint (latticeRotCW p q) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  refine ⟨fun ⟨hdz1, hdz2⟩ ↦ ?_, fun hrot ↦ ?_⟩
  · have hr_pos : 0 < dist (triangularPoint p) (triangularPoint q) :=
      dist_pos.mpr (triangularPoint_injective.ne hpq)
    have hr_eq : dist (triangularPoint p) (triangularPoint q) ^ 2 =
        (triangularPoint q 0 - triangularPoint p 0) ^ 2 +
          (triangularPoint q 1 - triangularPoint p 1) ^ 2 := by
      rw [dist_comm, dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl
    have hr2_pos : 0 < (triangularPoint q 0 - triangularPoint p 0) ^ 2 +
        (triangularPoint q 1 - triangularPoint p 1) ^ 2 := by linarith [sq_pos_of_pos hr_pos]
    have ht1 : (z 0 - triangularPoint p 0) ^ 2 + (z 1 - triangularPoint p 1) ^ 2 =
        (triangularPoint q 0 - triangularPoint p 0) ^ 2 +
          (triangularPoint q 1 - triangularPoint p 1) ^ 2 := by
      have hs : dist z (triangularPoint p) ^ 2 =
          dist (triangularPoint p) (triangularPoint q) ^ 2 := by rw [dist_comm z, hdz1]
      rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hs
      exact hs.symm ▸ hr_eq ▸ rfl
    have ht2 : ((z 0 - triangularPoint p 0) - (triangularPoint q 0 - triangularPoint p 0)) ^ 2 +
        ((z 1 - triangularPoint p 1) - (triangularPoint q 1 - triangularPoint p 1)) ^ 2 =
        (triangularPoint q 0 - triangularPoint p 0) ^ 2 +
          (triangularPoint q 1 - triangularPoint p 1) ^ 2 := by
      have hs : dist z (triangularPoint q) ^ 2 =
          dist (triangularPoint p) (triangularPoint q) ^ 2 := by rw [dist_comm z, hdz2]
      rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hr_eq] at hs
      simp only [Fin.isValue, PiLp.sub_apply] at hs; linear_combination hs
    rcases eq_rot60_of_sq_eq hr2_pos ht1 ht2 with ⟨htx, hty⟩ | ⟨htx, hty⟩
    · simp only [triangularPoint_apply_zero, triangularPoint_apply_one] at htx hty
      left; ext c; fin_cases c
      · simp only [Fin.zero_eta, Fin.isValue, triangularPoint_apply_zero, latticeRotCCW_fst,
          latticeRotCCW_snd, Int.cast_sub, Int.cast_add]
        linear_combination htx - (q.2 - p.2 : ℝ) / 4 * h3
      · simp only [Fin.mk_one, Fin.isValue, triangularPoint_apply_one, latticeRotCCW_snd,
          Int.cast_add, Int.cast_sub]; linear_combination hty
    · simp only [triangularPoint_apply_zero, triangularPoint_apply_one] at htx hty
      right; ext c; fin_cases c
      · simp only [Fin.zero_eta, Fin.isValue, triangularPoint_apply_zero, latticeRotCW_fst,
          latticeRotCW_snd, Int.cast_add, Int.cast_sub]
        linear_combination htx + (q.2 - p.2 : ℝ) / 4 * h3
      · simp only [Fin.mk_one, Fin.isValue, triangularPoint_apply_one, latticeRotCW_snd,
          Int.cast_sub]; linear_combination hty
  · rcases hrot with rfl | rfl <;> constructor <;> apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp <;>
      simp only [dist_sq_triangularPoint, latticeRotCCW_fst, latticeRotCCW_snd, latticeRotCW_fst,
        latticeRotCW_snd, Int.cast_sub, Int.cast_add] <;> ring

/-- Coordinate predicate characterizing preimages of Euclidean equilateral triples. -/
def IsEquilateralCoords (S : Finset (ℤ × ℤ)) : Prop :=
  ∃ p q : ℤ × ℤ, p ≠ q ∧ (S = {p, q, latticeRotCCW p q} ∨ S = {p, q, latticeRotCW p q})
/-- Definitional unfolding of `Combinatorics.Grid.IsEquilateralCoords`. -/
theorem isEquilateralCoords_def (S : Finset (ℤ × ℤ)) :
    IsEquilateralCoords S ↔
      ∃ p q : ℤ × ℤ, p ≠ q ∧ (S = {p, q, latticeRotCCW p q} ∨ S = {p, q, latticeRotCW p q}) :=
  Iff.rfl

/-- Counterclockwise normal form for `Combinatorics.Grid.IsEquilateralCoords`. -/
theorem isEquilateralCoords_iff_ccw {S : Finset (ℤ × ℤ)} :
    IsEquilateralCoords S ↔ ∃ p q : ℤ × ℤ, p ≠ q ∧ S = {p, q, latticeRotCCW p q} := by
  rw [isEquilateralCoords_def]
  refine ⟨?_, fun ⟨p, q, hpq, hS⟩ ↦ ⟨p, q, hpq, Or.inl hS⟩⟩
  rintro ⟨p, q, hpq, hS | hS⟩
  · exact ⟨p, q, hpq, hS⟩
  · refine ⟨q, p, hpq.symm, ?_⟩; rw [hS, latticeRotCW_eq_latticeRotCCW_swap]; ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Every equilateral coordinate triple has cardinality $3$. -/
theorem IsEquilateralCoords.card_eq_three {S : Finset (ℤ × ℤ)} (hS : IsEquilateralCoords S) :
    #S = 3 := by
  rcases isEquilateralCoords_iff_ccw.mp hS with ⟨p, q, hpq, rfl⟩
  exact Finset.card_eq_three.mpr ⟨p, q, latticeRotCCW p q, hpq, (latticeRotCCW_ne_left hpq).symm,
    (latticeRotCCW_ne_right hpq).symm, rfl⟩

/-- `S` maps under `triangularPoint` to an equilateral triple iff `IsEquilateralCoords S` holds. -/
@[simp, grind =] theorem isEquilateralTriple_map_triangularPoint_iff {S : Finset (ℤ × ℤ)} :
    IsEquilateralTriple (S.map ⟨triangularPoint, triangularPoint_injective⟩) ↔
      IsEquilateralCoords S := by
  rw [isEquilateralTriple_iff_exists_dist_pos]
  refine ⟨fun ⟨hcard, r, hr, hdist⟩ ↦ ?_, fun hS ↦ ?_⟩
  · rw [Finset.card_map] at hcard
    rcases Finset.card_eq_three.mp hcard with ⟨p, q, w, hpq, hpw, hqw, rfl⟩
    have hd1 : dist (triangularPoint p) (triangularPoint w) =
        dist (triangularPoint p) (triangularPoint q) := by
      rw [hdist _ (by simp) _ (by simp) (triangularPoint_injective.ne hpw),
        hdist _ (by simp) _ (by simp) (triangularPoint_injective.ne hpq)]
    have hd2 : dist (triangularPoint q) (triangularPoint w) =
        dist (triangularPoint p) (triangularPoint q) := by
      rw [hdist _ (by simp) _ (by simp) (triangularPoint_injective.ne hqw),
        hdist _ (by simp) _ (by simp) (triangularPoint_injective.ne hpq)]
    rcases (dist_triangularPoint_eq_iff_latticeRot hpq).mp ⟨hd1, hd2⟩ with hw_ccw | hw_cw
    · exact ⟨p, q, hpq, Or.inl (by rw [triangularPoint_inj.mp hw_ccw])⟩
    · exact ⟨p, q, hpq, Or.inr (by rw [triangularPoint_inj.mp hw_cw])⟩
  · rcases isEquilateralCoords_iff_ccw.mp hS with ⟨p, q, hpq, rfl⟩
    set w := latticeRotCCW p q
    have hcard : #(({p, q, w} : Finset (ℤ × ℤ)).map
        ⟨triangularPoint, triangularPoint_injective⟩) = 3 := by
      rw [Finset.card_map]
      exact Finset.card_eq_three.mpr ⟨p, q, w, hpq, (latticeRotCCW_ne_left hpq).symm,
        (latticeRotCCW_ne_right hpq).symm, rfl⟩
    have hd := (dist_triangularPoint_eq_iff_latticeRot hpq).mpr (Or.inl rfl)
    refine ⟨hcard, dist (triangularPoint p) (triangularPoint q),
      dist_pos.mpr (triangularPoint_injective.ne hpq), fun x hx y hy hxy ↦ ?_⟩
    simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
      Function.Embedding.coeFn_mk] at hx hy
    rcases hx with ⟨a, rfl | rfl | rfl, rfl⟩ <;> rcases hy with ⟨b, rfl | rfl | rfl, rfl⟩
    all_goals try exact (hxy rfl).elim
    exacts [rfl, hd.1, dist_comm _ _, hd.2, (dist_comm _ _).trans hd.1, (dist_comm _ _).trans hd.2]

/-! ### Upright minimal bounding subtriangles and $\alpha(n), \beta(n), \gamma(n)$ counts -/

/-- Inscribed equilateral coordinate triple
$\{(i_0 + s, j_0), (i_0 + m - 1 - s, j_0 + s), (i_0, j_0 + m - 1 - s)\}$ inside the $m$-row
upright subtriangle anchored at $(i_0, j_0)$ at offset $s$. -/
def boundingEquilateralCoords (i₀ j₀ m s : ℤ) : Finset (ℤ × ℤ) :=
  {(i₀ + s, j₀), (i₀ + m - 1 - s, j₀ + s), (i₀, j₀ + m - 1 - s)}

/-- Definitional unfolding of `Combinatorics.Grid.boundingEquilateralCoords`. -/
theorem boundingEquilateralCoords_def (i₀ j₀ m s : ℤ) :
    boundingEquilateralCoords i₀ j₀ m s =
      {(i₀ + s, j₀), (i₀ + m - 1 - s, j₀ + s), (i₀, j₀ + m - 1 - s)} := rfl

private lemma boundingEquilateralCoords_eq_ccw (i₀ j₀ m s : ℤ) :
    boundingEquilateralCoords i₀ j₀ m s =
      {(i₀ + s, j₀), (i₀ + m - 1 - s, j₀ + s),
        latticeRotCCW (i₀ + s, j₀) (i₀ + m - 1 - s, j₀ + s)} := by
  have h3 : (i₀, j₀ + m - 1 - s) = latticeRotCCW (i₀ + s, j₀) (i₀ + m - 1 - s, j₀ + s) :=
    Prod.ext (by rw [latticeRotCCW_fst]; omega) (by rw [latticeRotCCW_snd]; omega)
  rw [boundingEquilateralCoords_def, h3]

private lemma isEquilateralCoords_bounding {i₀ j₀ m s : ℤ} (hsm : s ≤ m - 2) :
    IsEquilateralCoords (boundingEquilateralCoords i₀ j₀ m s) := by
  rw [isEquilateralCoords_iff_ccw]
  refine ⟨(i₀ + s, j₀), (i₀ + m - 1 - s, j₀ + s), ?_, boundingEquilateralCoords_eq_ccw i₀ j₀ m s⟩
  intro h; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
  dsimp only at h1 h2; omega

private lemma boundingEquilateralCoords_inj {i₀ j₀ m s i₀' j₀' m' s' : ℤ}
    (hm : 2 ≤ m) (hs0 : 0 ≤ s) (hsm : s ≤ m - 2) (hm' : 2 ≤ m') (hs0' : 0 ≤ s') (hsm' : s' ≤ m' - 2)
    (heq : boundingEquilateralCoords i₀ j₀ m s = boundingEquilateralCoords i₀' j₀' m' s') :
    i₀ = i₀' ∧ j₀ = j₀' ∧ m = m' ∧ s = s' := by
  rw [boundingEquilateralCoords_def, boundingEquilateralCoords_def, Finset.Subset.antisymm_iff]
    at heq
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq] at heq; omega

/-- Parameter finset $\{(m, s, i_0, j_0)\}$ indexing upright minimal bounding subtriangles. -/
def equilateralParamFinset (n : ℕ) : Finset (ℕ × ℕ × ℤ × ℤ) :=
  (Finset.Icc 2 n).biUnion fun m ↦
    (Finset.range (m - 1)).biUnion fun s ↦
      (triangularRowCoords (n + 1 - m)).map
        ⟨fun p ↦ (m, s, p.1, p.2),
          fun _ _ h ↦ Prod.ext (congrArg (fun z ↦ z.2.2.1) h) (congrArg (fun z ↦ z.2.2.2) h)⟩

/-- Definitional unfolding of `Combinatorics.Grid.equilateralParamFinset`. -/
theorem equilateralParamFinset_def (n : ℕ) :
    equilateralParamFinset n =
      (Finset.Icc 2 n).biUnion fun m ↦
        (Finset.range (m - 1)).biUnion fun s ↦
          (triangularRowCoords (n + 1 - m)).map
            ⟨fun p ↦ (m, s, p.1, p.2),
              fun _ _ h ↦ Prod.ext (congrArg (fun z ↦ z.2.2.1) h)
                (congrArg (fun z ↦ z.2.2.2) h)⟩ := rfl

@[simp, grind =] theorem mem_equilateralParamFinset {n : ℕ} {x : ℕ × ℕ × ℤ × ℤ} :
    x ∈ equilateralParamFinset n ↔
      2 ≤ x.1 ∧ x.1 ≤ n ∧ x.2.1 + 2 ≤ x.1 ∧ 0 ≤ x.2.2.1 ∧ 0 ≤ x.2.2.2 ∧
        x.2.2.1 + x.2.2.2 + (x.1 : ℤ) ≤ (n : ℤ) := by
  rcases x with ⟨m, s, i₀, j₀⟩
  simp only [equilateralParamFinset_def, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_range,
    Finset.mem_map, mem_triangularRowCoords]
  refine ⟨?_, fun ⟨hm2, hmn, hs, hi, hj, hij⟩ ↦ ⟨m, ⟨hm2, hmn⟩, s, by omega, (i₀, j₀), ?_, rfl⟩⟩
  · rintro ⟨m', ⟨hm2, hmn⟩, s', hs', ⟨i', j'⟩, ⟨hi, hj, hij⟩, heq⟩
    have hm_eq : m' = m := congrArg Prod.fst heq
    have hs_eq : s' = s := congrArg (fun z ↦ z.2.1) heq
    have hi_eq : i' = i₀ := congrArg (fun z ↦ z.2.2.1) heq
    have hj_eq : j' = j₀ := congrArg (fun z ↦ z.2.2.2) heq
    subst hm_eq hs_eq hi_eq hj_eq
    have hcast : ((n + 1 - m' : ℕ) : ℤ) = (n : ℤ) + 1 - (m' : ℤ) := by omega
    omega
  · have hcast : ((n + 1 - m : ℕ) : ℤ) = (n : ℤ) + 1 - (m : ℤ) := by omega
    omega

/-- Finset of all equilateral coordinate triples contained in `triangularRowCoords n`. -/
def equilateralCoordsHyperedges (n : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (equilateralParamFinset n).image fun x ↦
    boundingEquilateralCoords x.2.2.1 x.2.2.2 (x.1 : ℤ) (x.2.1 : ℤ)

/-- Definitional unfolding of `Combinatorics.Grid.equilateralCoordsHyperedges`. -/
theorem equilateralCoordsHyperedges_def (n : ℕ) :
    equilateralCoordsHyperedges n =
      (equilateralParamFinset n).image fun x ↦
        boundingEquilateralCoords x.2.2.1 x.2.2.2 (x.1 : ℤ) (x.2.1 : ℤ) := rfl

private lemma exists_bounding_of_subset_coords {n : ℕ} {S : Finset (ℤ × ℤ)}
    (hsub : S ⊆ triangularRowCoords n) (hEq : IsEquilateralCoords S) :
    ∃ x ∈ equilateralParamFinset n,
      boundingEquilateralCoords x.2.2.1 x.2.2.2 (x.1 : ℤ) (x.2.1 : ℤ) = S := by
  rcases isEquilateralCoords_iff_ccw.mp hEq with ⟨p, q, hpq, rfl⟩
  let r := latticeRotCCW p q
  have hcone : ∀ a b : ℤ × ℤ, 0 ≤ b.2 - a.2 → 0 < (b.1 - a.1) + (b.2 - a.2) →
      ({a, b, latticeRotCCW a b} : Finset (ℤ × ℤ)) ⊆ triangularRowCoords n →
      ∃ x ∈ equilateralParamFinset n,
        boundingEquilateralCoords x.2.2.1 x.2.2.2 (x.1 : ℤ) (x.2.1 : ℤ) =
          {a, b, latticeRotCCW a b} := by
    intro a b hdy hdxy hab_sub
    have ha := mem_triangularRowCoords.mp (hab_sub (Finset.mem_insert_self a _))
    have hb := mem_triangularRowCoords.mp
      (hab_sub (Finset.mem_insert_of_mem (Finset.mem_insert_self b _)))
    have hc := mem_triangularRowCoords.mp (hab_sub
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
    simp only [latticeRotCCW_fst, latticeRotCCW_snd] at hc
    let m : ℕ := ((b.1 - a.1) + 2 * (b.2 - a.2) + 1).toNat
    let s : ℕ := (b.2 - a.2).toNat
    refine ⟨(m, s, a.1 - (b.2 - a.2), a.2), ?_, ?_⟩
    · rw [mem_equilateralParamFinset]; dsimp only [m, s]; omega
    · rw [boundingEquilateralCoords_eq_ccw]; dsimp only [m, s]
      rw [(Prod.ext (by omega) rfl : (a.1 - (b.2 - a.2) + ↑(b.2 - a.2).toNat, a.2) = a),
        (Prod.ext (by omega) (by omega) :
          (a.1 - (b.2 - a.2) + ↑((b.1 - a.1) + 2 * (b.2 - a.2) + 1).toNat - 1 -
            ↑(b.2 - a.2).toNat, a.2 + ↑(b.2 - a.2).toNat) = b)]
  by_cases h1 : 0 ≤ q.2 - p.2 ∧ 0 < (q.1 - p.1) + (q.2 - p.2)
  · exact hcone p q h1.1 h1.2 hsub
  · by_cases h2 : 0 ≤ q.1 - p.1 ∧ q.2 - p.2 < 0
    · have hset : ({q, r, latticeRotCCW q r} : Finset (ℤ × ℤ)) = {p, q, r} := by
        rw [latticeRotCCW_cycle p q]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      obtain ⟨x, hx, hbx⟩ := hcone q r (by simp [r]; omega) (by simp [r]; omega) (hset.symm ▸ hsub)
      exact ⟨x, hx, hbx.trans hset⟩
    · have hcyc : latticeRotCCW r p = q := by
        have hc2 := latticeRotCCW_cycle q r; rwa [latticeRotCCW_cycle p q] at hc2
      have hset : ({r, p, latticeRotCCW r p} : Finset (ℤ × ℤ)) = {p, q, r} := by
        rw [hcyc]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have hpq_ne : q.1 - p.1 ≠ 0 ∨ q.2 - p.2 ≠ 0 := by
        by_contra h0; exact hpq (Prod.ext (by omega) (by omega))
      obtain ⟨x, hx, hbx⟩ := hcone r p (by simp [r]; omega) (by simp [r]; omega) (hset.symm ▸ hsub)
      exact ⟨x, hx, hbx.trans hset⟩

@[simp, grind =] theorem mem_equilateralCoordsHyperedges {n : ℕ} {S : Finset (ℤ × ℤ)} :
    S ∈ equilateralCoordsHyperedges n ↔ S ⊆ triangularRowCoords n ∧ IsEquilateralCoords S := by
  rw [equilateralCoordsHyperedges_def, Finset.mem_image]
  refine ⟨fun ⟨⟨m, s, i₀, j₀⟩, hx, hS⟩ ↦ ?_, fun ⟨hsub, hEq⟩ ↦
    exists_bounding_of_subset_coords hsub hEq⟩
  rw [mem_equilateralParamFinset] at hx; subst hS
  have hsm : (s : ℤ) ≤ (m : ℤ) - 2 := by have := hx.2.2.1; dsimp at this; omega
  refine ⟨fun p hp ↦ ?_, isEquilateralCoords_bounding hsm⟩
  rw [boundingEquilateralCoords_def] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rw [mem_triangularRowCoords]
  rcases hp with rfl | rfl | rfl <;> dsimp only at hx ⊢ <;> omega

/-- Upright minimal bounding subtriangle bijection for `equilateralCoordsHyperedges n`. -/
theorem mem_equilateralCoordsHyperedges_iff_existsUnique_bounding {n : ℕ} {S : Finset (ℤ × ℤ)} :
    S ∈ equilateralCoordsHyperedges n ↔
      ∃! x : ℕ × ℕ × ℤ × ℤ,
        (2 ≤ x.1 ∧ x.1 ≤ n ∧ x.2.1 + 2 ≤ x.1 ∧ 0 ≤ x.2.2.1 ∧ 0 ≤ x.2.2.2 ∧
          x.2.2.1 + x.2.2.2 + (x.1 : ℤ) ≤ (n : ℤ)) ∧
        boundingEquilateralCoords x.2.2.1 x.2.2.2 (x.1 : ℤ) (x.2.1 : ℤ) = S := by
  refine ⟨fun hS ↦ ?_, fun ⟨x, ⟨hx, hbx⟩, _⟩ ↦ ?_⟩
  · rw [equilateralCoordsHyperedges_def, Finset.mem_image] at hS
    rcases hS with ⟨x, hx, hbx⟩; rw [mem_equilateralParamFinset] at hx
    refine ⟨x, ⟨hx, hbx⟩, fun y ⟨hy, hby⟩ ↦ ?_⟩
    have hinj := boundingEquilateralCoords_inj (i₀ := y.2.2.1) (j₀ := y.2.2.2) (m := (y.1 : ℤ))
      (s := (y.2.1 : ℤ)) (i₀' := x.2.2.1) (j₀' := x.2.2.2) (m' := (x.1 : ℤ)) (s' := (x.2.1 : ℤ))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (hby.trans hbx.symm)
    rcases x with ⟨m, s, i₀, j₀⟩; rcases y with ⟨m', s', i₀', j₀'⟩; dsimp only at hinj
    exact Prod.ext (Int.ofNat.inj hinj.2.2.1) (Prod.ext (Int.ofNat.inj hinj.2.2.2)
      (Prod.ext hinj.1 hinj.2.1))
  · rw [equilateralCoordsHyperedges_def, Finset.mem_image]
    exact ⟨x, mem_equilateralParamFinset.mpr hx, hbx⟩

/-- Mapping coordinate finsets by `triangularPoint` is injective. -/
theorem map_triangularPoint_injective :
    Function.Injective fun S : Finset (ℤ × ℤ) ↦
      S.map ⟨triangularPoint, triangularPoint_injective⟩ := by
  intro a b h; ext p; simpa using congrArg (fun E ↦ triangularPoint p ∈ E) h

/-- Finset of all equilateral $3$-subsets of $T_n \subset \mathbb{R}^2$. -/
noncomputable def equilateralHyperedges (n : ℕ) :
    Finset (Finset (EuclideanSpace ℝ (Fin 2))) :=
  (equilateralCoordsHyperedges n).map
    ⟨fun S ↦ S.map ⟨triangularPoint, triangularPoint_injective⟩, map_triangularPoint_injective⟩

/-- Definitional unfolding of `Combinatorics.Grid.equilateralHyperedges`. -/
theorem equilateralHyperedges_def (n : ℕ) :
    equilateralHyperedges n =
      (equilateralCoordsHyperedges n).map
        ⟨fun S ↦ S.map ⟨triangularPoint, triangularPoint_injective⟩,
          map_triangularPoint_injective⟩ := rfl

@[simp, grind =] theorem mem_equilateralHyperedges {n : ℕ} {E : Finset (EuclideanSpace ℝ (Fin 2))} :
    E ∈ equilateralHyperedges n ↔ E ⊆ triangularRowLattice n ∧ IsEquilateralTriple E := by
  rw [equilateralHyperedges_def, Finset.mem_map]
  refine ⟨?_, fun ⟨hsub, hE⟩ ↦ ?_⟩
  · rintro ⟨S, hS, rfl⟩; rw [mem_equilateralCoordsHyperedges] at hS
    exact ⟨Finset.map_subset_map.mpr hS.1, isEquilateralTriple_map_triangularPoint_iff.mpr hS.2⟩
  · classical
    let S : Finset (ℤ × ℤ) := (triangularRowCoords n).filter fun p ↦ triangularPoint p ∈ E
    have hmap : S.map ⟨triangularPoint, triangularPoint_injective⟩ = E := by
      ext x; simp only [S, Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk]
      refine ⟨fun ⟨p, ⟨_, hpE⟩, hpx⟩ ↦ hpx ▸ hpE, fun hxE ↦ ?_⟩
      rcases mem_triangularRowLattice.mp (hsub hxE) with ⟨p, hp, hpx⟩
      exact ⟨p, ⟨hp, hpx.symm ▸ hxE⟩, hpx⟩
    refine ⟨S, mem_equilateralCoordsHyperedges.mpr ⟨Finset.filter_subset _ _, ?_⟩, hmap⟩
    exact isEquilateralTriple_map_triangularPoint_iff.mp (hmap.symm ▸ hE)

/-- Total number $\alpha(n)$ of equilateral triangles with vertices in $T_n$. -/
noncomputable def triangularEquilateralCount (n : ℕ) : ℕ := #(equilateralHyperedges n)

/-- Definitional unfolding of `Combinatorics.Grid.triangularEquilateralCount`. -/
theorem triangularEquilateralCount_def (n : ℕ) :
    triangularEquilateralCount n = #(equilateralHyperedges n) := rfl

/-- Predicate that an equilateral triple $E \subset \mathbb{R}^2$ has a horizontal bottom side. -/
def HasHorizontalBottom (E : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  IsEquilateralTriple E ∧
    ∃ a b c : EuclideanSpace ℝ (Fin 2),
      a ≠ b ∧ (E : Set (EuclideanSpace ℝ (Fin 2))) = {a, b, c} ∧ a 1 = b 1 ∧ a 1 < c 1

/-- Definitional unfolding of `Combinatorics.Grid.HasHorizontalBottom`. -/
theorem hasHorizontalBottom_def (E : Finset (EuclideanSpace ℝ (Fin 2))) :
    HasHorizontalBottom E ↔
      IsEquilateralTriple E ∧
        ∃ a b c : EuclideanSpace ℝ (Fin 2),
          a ≠ b ∧ (E : Set (EuclideanSpace ℝ (Fin 2))) = {a, b, c} ∧ a 1 = b 1 ∧ a 1 < c 1 :=
  Iff.rfl

/-- `boundingEquilateralCoords i₀ j₀ m s` ($2 \le m$, $0 \le s \le m - 2$) has a horizontal bottom
side if and only if $s = 0$. -/
theorem hasHorizontalBottom_boundingEquilateralCoords_iff {i₀ j₀ m s : ℤ}
    (hm : 2 ≤ m) (hs0 : 0 ≤ s) (hsm : s ≤ m - 2) :
    HasHorizontalBottom
      ((boundingEquilateralCoords i₀ j₀ m s).map ⟨triangularPoint, triangularPoint_injective⟩) ↔
      s = 0 := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  refine ⟨fun ⟨_, a, b, c, hab, hset, hab1, hac1⟩ ↦ ?_, fun hs ↦ ?_⟩
  · by_contra hs_ne
    have ha_mem : a ∈ (boundingEquilateralCoords i₀ j₀ m s).map
        ⟨triangularPoint, triangularPoint_injective⟩ := by rw [← Finset.mem_coe, hset]; simp
    have hb_mem : b ∈ (boundingEquilateralCoords i₀ j₀ m s).map
        ⟨triangularPoint, triangularPoint_injective⟩ := by rw [← Finset.mem_coe, hset]; simp
    have hc_mem : c ∈ (boundingEquilateralCoords i₀ j₀ m s).map
        ⟨triangularPoint, triangularPoint_injective⟩ := by rw [← Finset.mem_coe, hset]; simp
    rcases Finset.mem_map.mp ha_mem with ⟨pa, hpa, rfl⟩
    rcases Finset.mem_map.mp hb_mem with ⟨pb, hpb, rfl⟩
    rcases Finset.mem_map.mp hc_mem with ⟨pc, hpc, rfl⟩
    change triangularPoint pa ≠ triangularPoint pb at hab
    have hpab_ne : pa ≠ pb := fun h ↦ hab (congrArg triangularPoint h)
    change triangularPoint pa 1 = triangularPoint pb 1 at hab1
    change triangularPoint pa 1 < triangularPoint pc 1 at hac1
    simp only [triangularPoint_apply_one] at hab1 hac1
    have hpab2 : pa.2 = pb.2 := Int.cast_injective (mul_left_cancel₀ hs3_pos.ne' hab1)
    have hpac2 : pa.2 < pc.2 := Int.cast_lt.mp (show (pa.2 : ℝ) < (pc.2 : ℝ) by nlinarith)
    rw [boundingEquilateralCoords_def] at hpa hpb hpc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpa hpb hpc
    rcases hpa with rfl | rfl | rfl <;> rcases hpb with rfl | rfl | rfl <;>
      rcases hpc with rfl | rfl | rfl
    all_goals try exact (hpab_ne rfl).elim
    all_goals dsimp only at hpab2 hpac2; omega
  · subst hs
    refine ⟨isEquilateralTriple_map_triangularPoint_iff.mpr (isEquilateralCoords_bounding hsm),
      triangularPoint (i₀, j₀), triangularPoint (i₀ + m - 1, j₀),
      triangularPoint (i₀, j₀ + m - 1), ?_, ?_, by simp, ?_⟩
    · exact triangularPoint_injective.ne
        (by intro h; have h1 := congrArg Prod.fst h; dsimp at h1; omega)
    · ext x
      simp only [boundingEquilateralCoords_def, add_zero, sub_zero, Finset.coe_map,
        Function.Embedding.coeFn_mk, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
        Set.image_singleton]
    · simp only [triangularPoint_apply_one]
      have hlt : (j₀ : ℝ) < ((j₀ + m - 1 : ℤ) : ℝ) :=
        by exact_mod_cast (by omega : j₀ < j₀ + m - 1)
      nlinarith

/-- Finset of all horizontal-bottom equilateral $3$-subsets of $T_n \subset \mathbb{R}^2$. -/
noncomputable def horizEquilateralHyperedges (n : ℕ) :
    Finset (Finset (EuclideanSpace ℝ (Fin 2))) :=
  (((equilateralParamFinset n).filter fun x ↦ x.2.1 = 0).image fun x ↦
    boundingEquilateralCoords x.2.2.1 x.2.2.2 (x.1 : ℤ) (x.2.1 : ℤ)).map
      ⟨fun S ↦ S.map ⟨triangularPoint, triangularPoint_injective⟩, map_triangularPoint_injective⟩

/-- Definitional unfolding of `Combinatorics.Grid.horizEquilateralHyperedges`. -/
theorem horizEquilateralHyperedges_def (n : ℕ) :
    horizEquilateralHyperedges n =
      (((equilateralParamFinset n).filter fun x ↦ x.2.1 = 0).image fun x ↦
        boundingEquilateralCoords x.2.2.1 x.2.2.2 (x.1 : ℤ) (x.2.1 : ℤ)).map
          ⟨fun S ↦ S.map ⟨triangularPoint, triangularPoint_injective⟩,
            map_triangularPoint_injective⟩ := rfl

@[simp, grind =] theorem mem_horizEquilateralHyperedges {n : ℕ}
    {E : Finset (EuclideanSpace ℝ (Fin 2))} :
    E ∈ horizEquilateralHyperedges n ↔ E ⊆ triangularRowLattice n ∧ HasHorizontalBottom E := by
  rw [horizEquilateralHyperedges_def, Finset.mem_map]
  refine ⟨?_, fun ⟨hsub, hHoriz⟩ ↦ ?_⟩
  · rintro ⟨S, hS, rfl⟩; rw [Finset.mem_image] at hS
    rcases hS with ⟨⟨m, s, i₀, j₀⟩, hx, rfl⟩
    rw [Finset.mem_filter, mem_equilateralParamFinset] at hx
    rcases hx with ⟨hx, hs0⟩; dsimp only at hx hs0; subst hs0
    have hmem : boundingEquilateralCoords i₀ j₀ (m : ℤ) 0 ∈ equilateralCoordsHyperedges n :=
      Finset.mem_image.mpr ⟨(m, 0, i₀, j₀), mem_equilateralParamFinset.mpr hx, rfl⟩
    exact ⟨Finset.map_subset_map.mpr (mem_equilateralCoordsHyperedges.mp hmem).1,
      (hasHorizontalBottom_boundingEquilateralCoords_iff (by omega) (le_refl 0) (by omega)).mpr rfl⟩
  · have hmemE : E ∈ equilateralHyperedges n := mem_equilateralHyperedges.mpr ⟨hsub, hHoriz.1⟩
    rw [equilateralHyperedges_def, Finset.mem_map] at hmemE; rcases hmemE with ⟨S, hS, rfl⟩
    rw [equilateralCoordsHyperedges_def, Finset.mem_image] at hS
    rcases hS with ⟨⟨m, s, i₀, j₀⟩, hx, rfl⟩; rw [mem_equilateralParamFinset] at hx
    dsimp only at hx
    have hs_nat : s = 0 := Int.ofNat.inj
      ((hasHorizontalBottom_boundingEquilateralCoords_iff (i₀ := i₀) (j₀ := j₀) (m := (m : ℤ))
        (s := (s : ℤ)) (by omega) (by omega) (by omega)).mp hHoriz)
    subst hs_nat
    exact ⟨boundingEquilateralCoords i₀ j₀ (m : ℤ) 0, Finset.mem_image.mpr
      ⟨(m, 0, i₀, j₀), Finset.mem_filter.mpr ⟨mem_equilateralParamFinset.mpr hx, rfl⟩, rfl⟩, rfl⟩

/-- Total number $\beta(n)$ of horizontal-bottom equilateral triangles in $T_n$. -/
noncomputable def triangularHorizEquilateralCount (n : ℕ) : ℕ := #(horizEquilateralHyperedges n)
/-- Definitional unfolding of `Combinatorics.Grid.triangularHorizEquilateralCount`. -/
theorem triangularHorizEquilateralCount_def (n : ℕ) :
    triangularHorizEquilateralCount n = #(horizEquilateralHyperedges n) := rfl

/-- Total number $\gamma(n) = \binom{|T_n|}{2}$ of unordered point pairs in $T_n$. -/
noncomputable def triangularPairCount (n : ℕ) : ℕ := (#(triangularRowLattice n)).choose 2
/-- Definitional unfolding of `Combinatorics.Grid.triangularPairCount`. -/
theorem triangularPairCount_def (n : ℕ) :
    triangularPairCount n = (#(triangularRowLattice n)).choose 2 := rfl

private lemma sum_Icc_two_eq_sum_range (n : ℕ) (g : ℕ → ℕ) (hg0 : g 0 = 0) :
    ∑ m ∈ Finset.Icc 2 n, g (n + 1 - m) = ∑ j ∈ Finset.range n, g j := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hbij : ∑ m ∈ Finset.Icc 2 n, g (n + 1 - m) = ∑ j ∈ Finset.Ico 1 n, g j :=
      Finset.sum_nbij' (fun m ↦ n + 1 - m) (fun j ↦ n + 1 - j)
        (fun m hm ↦ by rw [Finset.mem_Icc] at hm; rw [Finset.mem_Ico]; omega)
        (fun j hj ↦ by rw [Finset.mem_Ico] at hj; rw [Finset.mem_Icc]; omega)
        (fun m hm ↦ by rw [Finset.mem_Icc] at hm; omega)
        (fun j hj ↦ by rw [Finset.mem_Ico] at hj; omega) (fun _ _ ↦ rfl)
    have hsplit : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hbij, hsplit, Finset.sum_insert (by simp), hg0, zero_add]

private lemma injOn_equilateralParamFinset (n : ℕ) :
    Set.InjOn (fun x : ℕ × ℕ × ℤ × ℤ ↦
      boundingEquilateralCoords x.2.2.1 x.2.2.2 (x.1 : ℤ) (x.2.1 : ℤ))
      (equilateralParamFinset n) := by
  intro x hx y hy heq
  rw [Finset.mem_coe, mem_equilateralParamFinset] at hx hy
  have hinj := boundingEquilateralCoords_inj (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) heq
  rcases x with ⟨m₁, s₁, i₁, j₁⟩; rcases y with ⟨m₂, s₂, i₂, j₂⟩; dsimp only at hinj
  exact Prod.ext (Int.ofNat.inj hinj.2.2.1) (Prod.ext (Int.ofNat.inj hinj.2.2.2)
    (Prod.ext hinj.1 hinj.2.1))

private lemma card_horizEquilateralHyperedges_eq_sum (n : ℕ) :
    triangularHorizEquilateralCount n = ∑ j ∈ Finset.range n, #(triangularRowCoords j) := by
  rw [triangularHorizEquilateralCount_def, horizEquilateralHyperedges_def, Finset.card_map,
    Finset.card_image_of_injOn ((injOn_equilateralParamFinset n).mono
      (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
  have heq : ((equilateralParamFinset n).filter fun x ↦ x.2.1 = 0) =
      (Finset.Icc 2 n).biUnion fun m ↦
        (triangularRowCoords (n + 1 - m)).image fun p ↦ (m, 0, p.1, p.2) := by
    ext ⟨m, s, i₀, j₀⟩
    simp only [Finset.mem_filter, mem_equilateralParamFinset, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_image, mem_triangularRowCoords]
    refine ⟨fun ⟨hx, hs0⟩ ↦ ?_, fun ⟨m', ⟨hm2, hmn⟩, ⟨i', j'⟩, hp, heq⟩ ↦ ?_⟩
    · subst hs0; refine ⟨m, ⟨hx.1, hx.2.1⟩, (i₀, j₀), ?_, rfl⟩
      have hcast : ((n + 1 - m : ℕ) : ℤ) = (n : ℤ) + 1 - (m : ℤ) := by dsimp at hx; omega
      dsimp at hx; omega
    · injection heq with hm_eq hrest; injection hrest with hs_eq hp_eq
      injection hp_eq with hi_eq hj_eq; subst hm_eq hs_eq hi_eq hj_eq
      have hcast : ((n + 1 - m' : ℕ) : ℤ) = (n : ℤ) + 1 - (m' : ℤ) := by omega
      dsimp only; omega
  rw [heq, Finset.card_biUnion]
  · have hcard : ∀ m ∈ Finset.Icc 2 n,
        #((triangularRowCoords (n + 1 - m)).image fun p ↦ (m, 0, p.1, p.2)) =
          #(triangularRowCoords (n + 1 - m)) := fun m _ ↦
      Finset.card_image_of_injective _ fun a b h ↦
        Prod.ext (congrArg (fun z ↦ z.2.2.1) h) (congrArg (fun z ↦ z.2.2.2) h)
    rw [Finset.sum_congr rfl hcard]
    exact sum_Icc_two_eq_sum_range n (fun j ↦ #(triangularRowCoords j)) (by simp)
  · intro m₁ _ m₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro x hx1 hx2; simp only [Finset.mem_image] at hx1 hx2
    rcases hx1 with ⟨_, _, rfl⟩; rcases hx2 with ⟨_, _, h⟩
    exact hne (congrArg Prod.fst h).symm

private lemma card_equilateralHyperedges_eq_sum (n : ℕ) :
    triangularEquilateralCount n = ∑ j ∈ Finset.range n, (n - j) * #(triangularRowCoords j) := by
  rw [triangularEquilateralCount_def, equilateralHyperedges_def, Finset.card_map,
    equilateralCoordsHyperedges_def, Finset.card_image_of_injOn (injOn_equilateralParamFinset n),
    equilateralParamFinset_def, Finset.card_biUnion]
  · have hinner : ∀ m ∈ Finset.Icc 2 n,
        #((Finset.range (m - 1)).biUnion fun s ↦
          (triangularRowCoords (n + 1 - m)).map
            ⟨fun p ↦ (m, s, p.1, p.2),
              fun _ _ h ↦ Prod.ext (congrArg (fun z ↦ z.2.2.1) h)
                (congrArg (fun z ↦ z.2.2.2) h)⟩) =
        (n - (n + 1 - m)) * #(triangularRowCoords (n + 1 - m)) := by
      intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.card_biUnion]
      · simp only [Finset.card_map, Finset.sum_const, Finset.card_range, smul_eq_mul]
        rw [show m - 1 = n - (n + 1 - m) by omega]
      · intro s₁ _ s₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
        intro x hx1 hx2; simp only [Finset.mem_map] at hx1 hx2
        rcases hx1 with ⟨_, _, rfl⟩; rcases hx2 with ⟨_, _, heq⟩
        exact hne (congrArg (fun z ↦ z.2.1) heq).symm
    rw [Finset.sum_congr rfl hinner]
    exact sum_Icc_two_eq_sum_range n (fun j ↦ (n - j) * #(triangularRowCoords j)) (by simp)
  · intro m₁ _ m₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro x hx1 hx2; simp only [Finset.mem_biUnion, Finset.mem_map] at hx1 hx2
    rcases hx1 with ⟨_, _, _, _, rfl⟩; rcases hx2 with ⟨_, _, _, _, heq⟩
    exact hne (congrArg Prod.fst heq).symm

private lemma triangularEquilateralCount_succ (n : ℕ) :
    triangularEquilateralCount (n + 1) =
      triangularEquilateralCount n + triangularHorizEquilateralCount (n + 1) := by
  rw [card_equilateralHyperedges_eq_sum, card_equilateralHyperedges_eq_sum,
    card_horizEquilateralHyperedges_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ]
  have hsplit : ∑ j ∈ Finset.range n, (n + 1 - j) * #(triangularRowCoords j) =
      (∑ j ∈ Finset.range n, (n - j) * #(triangularRowCoords j)) +
        ∑ j ∈ Finset.range n, #(triangularRowCoords j) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj; rw [show n + 1 - j = (n - j) + 1 by omega, add_mul, one_mul]
  rw [hsplit]; simp [add_assoc]

/-- Non-truncation bound $n \le n^3$ for all $n \in \mathbb{N}$. -/
theorem self_le_cube (n : ℕ) : n ≤ n ^ 3 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have h1 : 1 ≤ n ^ 2 := by nlinarith [Nat.pos_of_ne_zero hn]
    nlinarith

/-- Sixfold identity $6 \beta(n) = n^3 - n$ for horizontal-bottom equilateral triangles in $T_n$. -/
theorem six_mul_triangularHorizEquilateralCount (n : ℕ) :
    6 * triangularHorizEquilateralCount n = n ^ 3 - n := by
  induction n with
  | zero => simp [card_horizEquilateralHyperedges_eq_sum]
  | succ n ih =>
    rw [card_horizEquilateralHyperedges_eq_sum, Finset.sum_range_succ,
      ← card_horizEquilateralHyperedges_eq_sum, mul_add, ih]
    have hc := two_mul_card_triangularRowCoords n
    zify [self_le_cube n, self_le_cube (n + 1)] at ih hc ⊢; linarith

/-- Divisibility $6 \mid n^3 - n$ for all $n \in \mathbb{N}$. -/
theorem six_dvd_cube_sub_self (n : ℕ) : 6 ∣ n ^ 3 - n :=
  ⟨triangularHorizEquilateralCount n, (six_mul_triangularHorizEquilateralCount n).symm⟩

/-- Exact closed form $\beta(n) = (n^3 - n) / 6$. -/
theorem triangularHorizEquilateralCount_eq (n : ℕ) :
    triangularHorizEquilateralCount n = (n ^ 3 - n) / 6 := by
  rw [← six_mul_triangularHorizEquilateralCount n, Nat.mul_div_right _ (by decide)]

/-- Binomial closed form $\beta(n) = \binom{n + 1}{3}$. -/
theorem triangularHorizEquilateralCount_eq_choose (n : ℕ) :
    triangularHorizEquilateralCount n = (n + 1).choose 3 := by
  induction n with
  | zero => rw [card_horizEquilateralHyperedges_eq_sum]; decide
  | succ n ih =>
    rw [card_horizEquilateralHyperedges_eq_sum, Finset.sum_range_succ,
      ← card_horizEquilateralHyperedges_eq_sum, ih, Nat.choose_succ_succ (n + 1) 2, add_comm]
    congr 1; rw [card_triangularRowCoords, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

/-- Non-truncation bound $n^2 + 2n \le n^4 + 2n^3$ for all $n \in \mathbb{N}$. -/
theorem sq_add_two_mul_le_pow_four_add_two_mul_cube (n : ℕ) :
    n ^ 2 + 2 * n ≤ n ^ 4 + 2 * n ^ 3 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have h1 : 1 ≤ n ^ 2 := by nlinarith [Nat.pos_of_ne_zero hn]
    nlinarith

/-- Exact identity $24 \alpha(n) = n^4 + 2n^3 - n^2 - 2n$. -/
theorem twentyFour_mul_triangularEquilateralCount (n : ℕ) :
    24 * triangularEquilateralCount n = n ^ 4 + 2 * n ^ 3 - n ^ 2 - 2 * n := by
  induction n with
  | zero => simp [card_equilateralHyperedges_eq_sum]
  | succ n ih =>
    rw [triangularEquilateralCount_succ, mul_add, ih]
    have hb := six_mul_triangularHorizEquilateralCount (n + 1)
    rw [Nat.sub_sub, Nat.sub_sub]
    zify [sq_add_two_mul_le_pow_four_add_two_mul_cube n,
      sq_add_two_mul_le_pow_four_add_two_mul_cube (n + 1), self_le_cube (n + 1)] at hb ⊢
    linarith

/-- Divisibility $24 \mid n^4 + 2n^3 - n^2 - 2n$ for all $n \in \mathbb{N}$. -/
theorem twentyFour_dvd_triangularEquilateralNumer (n : ℕ) :
    24 ∣ n ^ 4 + 2 * n ^ 3 - n ^ 2 - 2 * n :=
  ⟨triangularEquilateralCount n, (twentyFour_mul_triangularEquilateralCount n).symm⟩

/-- Exact closed form $\alpha(n) = (n^4 + 2n^3 - n^2 - 2n) / 24$. -/
theorem triangularEquilateralCount_eq (n : ℕ) :
    triangularEquilateralCount n = (n ^ 4 + 2 * n ^ 3 - n ^ 2 - 2 * n) / 24 := by
  rw [← twentyFour_mul_triangularEquilateralCount n, Nat.mul_div_right _ (by decide)]

/-- Binomial closed form $\alpha(n) = \binom{n + 2}{4}$. -/
theorem triangularEquilateralCount_eq_choose (n : ℕ) :
    triangularEquilateralCount n = (n + 2).choose 4 := by
  induction n with
  | zero => rw [card_equilateralHyperedges_eq_sum]; decide
  | succ n ih =>
    rw [triangularEquilateralCount_succ, ih, triangularHorizEquilateralCount_eq_choose,
      Nat.choose_succ_succ (n + 2) 3, add_comm]

/-- Exact identity $8 \gamma(n) = n^4 + 2n^3 - n^2 - 2n$ for unordered point pairs in $T_n$. -/
theorem eight_mul_triangularPairCount (n : ℕ) :
    8 * triangularPairCount n = n ^ 4 + 2 * n ^ 3 - n ^ 2 - 2 * n := by
  rw [triangularPairCount_def, Nat.sub_sub]
  generalize hk_eq : #(triangularRowLattice n) = k
  have hk : 2 * k = n * (n + 1) := hk_eq ▸ two_mul_card_triangularRowLattice n
  have hc2 : 2 * (k.choose 2 : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
    rw [Nat.choose_two_right]; rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · set q : ℕ := k * (k - 1) / 2
      have hmul : 2 * q = k * (k - 1) := Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
      zify [Nat.pos_of_ne_zero hk0] at hmul; exact hmul
  zify [sq_add_two_mul_le_pow_four_add_two_mul_cube n] at hk ⊢; nlinarith

/-- Divisibility $8 \mid n^4 + 2n^3 - n^2 - 2n$ for all $n \in \mathbb{N}$. -/
theorem eight_dvd_triangularPairNumer (n : ℕ) : 8 ∣ n ^ 4 + 2 * n ^ 3 - n ^ 2 - 2 * n :=
  ⟨triangularPairCount n, (eight_mul_triangularPairCount n).symm⟩

/-- Exact closed form $\gamma(n) = (n^4 + 2n^3 - n^2 - 2n) / 8$. -/
theorem triangularPairCount_eq (n : ℕ) :
    triangularPairCount n = (n ^ 4 + 2 * n ^ 3 - n ^ 2 - 2 * n) / 8 := by
  rw [← eight_mul_triangularPairCount n, Nat.mul_div_right _ (by decide)]

/-- Average-incidence identity $\gamma(n) = 3 \alpha(n)$. -/
theorem triangularPairCount_eq_three_mul_triangularEquilateralCount (n : ℕ) :
    triangularPairCount n = 3 * triangularEquilateralCount n := by
  have h8 := eight_mul_triangularPairCount n
  have h24 := twentyFour_mul_triangularEquilateralCount n; omega

/-! ### Proper colorings and chromatic numbers $f(n)$ and $g(n)$ -/

/-- A coloring $c : \mathbb{R}^2 \to \kappa$ is proper on $T_n$ if no equilateral triple in $T_n$
is monochromatic. -/
def IsProperTriangularColoring {κ : Type*} (n : ℕ) (c : EuclideanSpace ℝ (Fin 2) → κ) : Prop :=
  ∀ E ∈ equilateralHyperedges n, ¬ ∃ k : κ, ∀ p ∈ E, c p = k

/-- Definitional unfolding of `Combinatorics.Grid.IsProperTriangularColoring`. -/
theorem isProperTriangularColoring_def {κ : Type*} (n : ℕ) (c : EuclideanSpace ℝ (Fin 2) → κ) :
    IsProperTriangularColoring n c ↔
      ∀ E ∈ equilateralHyperedges n, ¬ ∃ k : κ, ∀ p ∈ E, c p = k := Iff.rfl

/-- Coordinate formulation of a proper coloring of $T_n$ on $\mathbb{Z} \times \mathbb{Z}$. -/
def IsProperCoordsColoring {κ : Type*} (n : ℕ) (c : ℤ × ℤ → κ) : Prop :=
  ∀ p ∈ triangularRowCoords n, ∀ q ∈ triangularRowCoords n,
    p ≠ q → latticeRotCCW p q ∈ triangularRowCoords n →
      ¬ (c p = c q ∧ c q = c (latticeRotCCW p q))

/-- Definitional unfolding of `Combinatorics.Grid.IsProperCoordsColoring`. -/
theorem isProperCoordsColoring_def {κ : Type*} (n : ℕ) (c : ℤ × ℤ → κ) :
    IsProperCoordsColoring n c ↔
      ∀ p ∈ triangularRowCoords n, ∀ q ∈ triangularRowCoords n,
        p ≠ q → latticeRotCCW p q ∈ triangularRowCoords n →
          ¬ (c p = c q ∧ c q = c (latticeRotCCW p q)) := Iff.rfl

/-- Pulling back $c : \mathbb{R}^2 \to \kappa$ along `triangularPoint` yields a proper coordinate
coloring iff $c$ is a proper coloring of $T_n$. -/
theorem isProperCoordsColoring_comp_triangularPoint {κ : Type*} {n : ℕ}
    {c : EuclideanSpace ℝ (Fin 2) → κ} :
    IsProperCoordsColoring n (c ∘ triangularPoint) ↔ IsProperTriangularColoring n c := by
  refine ⟨fun hc E hE ⟨k, hk⟩ ↦ ?_, fun hc p hp q hq hpq hr ⟨hpq_c, hqr_c⟩ ↦ ?_⟩
  · rw [equilateralHyperedges_def, Finset.mem_map] at hE; rcases hE with ⟨S, hS, rfl⟩
    rw [mem_equilateralCoordsHyperedges] at hS
    rcases isEquilateralCoords_iff_ccw.mp hS.2 with ⟨p, q, hpq, rfl⟩
    have hcp : c (triangularPoint p) = k := hk _ (by simp)
    have hcq : c (triangularPoint q) = k := hk _ (by simp)
    have hcr : c (triangularPoint (latticeRotCCW p q)) = k := hk _ (by simp)
    exact hc p (hS.1 (by simp)) q (hS.1 (by simp)) hpq (hS.1 (by simp))
      ⟨hcp.trans hcq.symm, hcq.trans hcr.symm⟩
  · let S : Finset (ℤ × ℤ) := {p, q, latticeRotCCW p q}
    have hsub : S ⊆ triangularRowCoords n := by
      intro z hz; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hmem : S.map ⟨triangularPoint, triangularPoint_injective⟩ ∈ equilateralHyperedges n :=
      Finset.mem_map.mpr ⟨S, mem_equilateralCoordsHyperedges.mpr
        ⟨hsub, isEquilateralCoords_iff_ccw.mpr ⟨p, q, hpq, rfl⟩⟩, rfl⟩
    refine hc _ hmem ⟨c (triangularPoint p), fun x hx ↦ ?_⟩
    rcases Finset.mem_map.mp hx with ⟨z, hz, rfl⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
    change c (triangularPoint z) = c (triangularPoint p)
    rcases hz with rfl | rfl | rfl; exacts [rfl, hpq_c.symm, (hpq_c.trans hqr_c).symm]

/-- Explicit left inverse of `triangularPoint` on $\mathbb{R}^2$. -/
noncomputable def invTriangularPoint (x : EuclideanSpace ℝ (Fin 2)) : ℤ × ℤ :=
  (⌊x 0 - x 1 / Real.sqrt 3⌋, ⌊x 1 * (2 / Real.sqrt 3)⌋)
/-- Definitional unfolding of `Combinatorics.Grid.invTriangularPoint`. -/
theorem invTriangularPoint_def (x : EuclideanSpace ℝ (Fin 2)) :
    invTriangularPoint x = (⌊x 0 - x 1 / Real.sqrt 3⌋, ⌊x 1 * (2 / Real.sqrt 3)⌋) := rfl

@[simp, grind =] theorem invTriangularPoint_triangularPoint (p : ℤ × ℤ) :
    invTriangularPoint (triangularPoint p) = p := by
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have h0 : triangularPoint p 0 - triangularPoint p 1 / Real.sqrt 3 = (p.1 : ℝ) := by
    rw [triangularPoint_apply_zero, triangularPoint_apply_one]; field_simp [hs3]; ring
  have h1 : triangularPoint p 1 * (2 / Real.sqrt 3) = (p.2 : ℝ) := by
    rw [triangularPoint_apply_one]; field_simp [hs3]
  rw [invTriangularPoint_def, h0, h1, Int.floor_intCast, Int.floor_intCast]

/-- Extending a proper coordinate coloring of $T_n$ along `invTriangularPoint`. -/
theorem isProperTriangularColoring_comp_invTriangularPoint {κ : Type*} {n : ℕ}
    {c₀ : ℤ × ℤ → κ} (hc₀ : IsProperCoordsColoring n c₀) :
    IsProperTriangularColoring n (c₀ ∘ invTriangularPoint) := by
  rw [← isProperCoordsColoring_comp_triangularPoint]
  have hcomp : (c₀ ∘ invTriangularPoint) ∘ triangularPoint = c₀ := by ext p; simp
  rwa [hcomp]

/-- A coloring $c : \mathbb{R}^2 \to \kappa$ is proper on $S_n$ if no equilateral triple in $S_n$
is monochromatic. -/
def IsProperStripeColoring {κ : Type*} (n : ℕ) (c : EuclideanSpace ℝ (Fin 2) → κ) : Prop :=
  ∀ E : Finset (EuclideanSpace ℝ (Fin 2)),
    (E : Set (EuclideanSpace ℝ (Fin 2))) ⊆ triangularStripe n →
      IsEquilateralTriple E → ¬ ∃ k : κ, ∀ p ∈ E, c p = k
/-- Definitional unfolding of `Combinatorics.Grid.IsProperStripeColoring`. -/
theorem isProperStripeColoring_def {κ : Type*} (n : ℕ) (c : EuclideanSpace ℝ (Fin 2) → κ) :
    IsProperStripeColoring n c ↔
      ∀ E : Finset (EuclideanSpace ℝ (Fin 2)),
        (E : Set (EuclideanSpace ℝ (Fin 2))) ⊆ triangularStripe n →
          IsEquilateralTriple E → ¬ ∃ k : κ, ∀ p ∈ E, c p = k := Iff.rfl

/-- Coordinate formulation of a proper coloring of the $n$-row stripe $S_n$. -/
def IsProperStripeCoordsColoring {κ : Type*} (n : ℕ) (c : ℤ × ℤ → κ) : Prop :=
  ∀ p q : ℤ × ℤ, p ≠ q →
    0 ≤ p.2 → p.2 < (n : ℤ) → 0 ≤ q.2 → q.2 < (n : ℤ) →
    0 ≤ (latticeRotCCW p q).2 → (latticeRotCCW p q).2 < (n : ℤ) →
      ¬ (c p = c q ∧ c q = c (latticeRotCCW p q))
/-- Definitional unfolding of `Combinatorics.Grid.IsProperStripeCoordsColoring`. -/
theorem isProperStripeCoordsColoring_def {κ : Type*} (n : ℕ) (c : ℤ × ℤ → κ) :
    IsProperStripeCoordsColoring n c ↔
      ∀ p q : ℤ × ℤ, p ≠ q →
        0 ≤ p.2 → p.2 < (n : ℤ) → 0 ≤ q.2 → q.2 < (n : ℤ) →
        0 ≤ (latticeRotCCW p q).2 → (latticeRotCCW p q).2 < (n : ℤ) →
          ¬ (c p = c q ∧ c q = c (latticeRotCCW p q)) := Iff.rfl

/-- Pulling back $c : \mathbb{R}^2 \to \kappa$ along `triangularPoint` yields a proper stripe
coordinate coloring iff $c$ is a proper stripe coloring of $S_n$. -/
theorem isProperStripeCoordsColoring_comp_triangularPoint {κ : Type*} {n : ℕ}
    {c : EuclideanSpace ℝ (Fin 2) → κ} :
    IsProperStripeCoordsColoring n (c ∘ triangularPoint) ↔ IsProperStripeColoring n c := by
  refine ⟨fun hc E hsub hE ⟨k, hk⟩ ↦ ?_, fun hc p q hpq hp0 hpn hq0 hqn hr0 hrn ⟨hpq_c, hqr_c⟩ ↦ ?_⟩
  · classical
    rcases Finset.card_eq_three.mp hE.card_eq_three with ⟨a, b, w, hab, haw, hbw, rfl⟩
    have ha_mem : a ∈ triangularStripe n := hsub (by simp)
    have hb_mem : b ∈ triangularStripe n := hsub (by simp)
    have hw_mem : w ∈ triangularStripe n := hsub (by simp)
    rcases ha_mem with ⟨ia, ja, hja, rfl⟩; rcases hb_mem with ⟨ib, jb, hjb, rfl⟩
    rcases hw_mem with ⟨iw, jw, hjw, rfl⟩
    let pa : ℤ × ℤ := (ia, (ja : ℤ)); let pb : ℤ × ℤ := (ib, (jb : ℤ))
    let pw : ℤ × ℤ := (iw, (jw : ℤ)); let S : Finset (ℤ × ℤ) := {pa, pb, pw}
    have hmap : S.map ⟨triangularPoint, triangularPoint_injective⟩ =
        {triangularPoint pa, triangularPoint pb, triangularPoint pw} := by simp [S]
    rcases isEquilateralCoords_iff_ccw.mp
        (isEquilateralTriple_map_triangularPoint_iff.mp (hmap.symm ▸ hE)) with ⟨p, q, hpq, hS_eq⟩
    have hp_mem : p ∈ S := hS_eq ▸ Finset.mem_insert_self p _
    have hq_mem : q ∈ S := hS_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self q _)
    have hr_mem : latticeRotCCW p q ∈ S := hS_eq ▸
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hbnd : ∀ z ∈ S, 0 ≤ z.2 ∧ z.2 < (n : ℤ) := by
      intro z hz; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> dsimp only [pa, pb, pw] <;> omega
    have hcol : ∀ z ∈ S, c (triangularPoint z) = k :=
      fun z hz ↦ hk _ (hmap ▸ Finset.mem_map_of_mem _ hz)
    exact hc p q hpq (hbnd p hp_mem).1 (hbnd p hp_mem).2 (hbnd q hq_mem).1 (hbnd q hq_mem).2
      (hbnd _ hr_mem).1 (hbnd _ hr_mem).2
      ⟨(hcol p hp_mem).trans (hcol q hq_mem).symm, (hcol q hq_mem).trans (hcol _ hr_mem).symm⟩
  · let S : Finset (ℤ × ℤ) := {p, q, latticeRotCCW p q}
    let E := S.map ⟨triangularPoint, triangularPoint_injective⟩
    have hsub : (E : Set (EuclideanSpace ℝ (Fin 2))) ⊆ triangularStripe n := by
      intro x hx; rcases Finset.mem_map.mp hx with ⟨z, hz, rfl⟩
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
      change triangularPoint z ∈ triangularStripe n; rw [triangularPoint_mem_triangularStripe]
      rcases hz with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩
    refine hc E hsub (isEquilateralTriple_map_triangularPoint_iff.mpr
      (isEquilateralCoords_iff_ccw.mpr ⟨p, q, hpq, rfl⟩)) ⟨c (triangularPoint p), fun x hx ↦ ?_⟩
    rcases Finset.mem_map.mp hx with ⟨z, hz, rfl⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
    change c (triangularPoint z) = c (triangularPoint p)
    rcases hz with rfl | rfl | rfl; exacts [rfl, hpq_c.symm, (hpq_c.trans hqr_c).symm]

/-- Extending a proper coordinate coloring of $S_n$ along `invTriangularPoint`. -/
theorem isProperStripeColoring_comp_invTriangularPoint {κ : Type*} {n : ℕ}
    {c₀ : ℤ × ℤ → κ} (hc₀ : IsProperStripeCoordsColoring n c₀) :
    IsProperStripeColoring n (c₀ ∘ invTriangularPoint) := by
  rw [← isProperStripeCoordsColoring_comp_triangularPoint]
  have hcomp : (c₀ ∘ invTriangularPoint) ∘ triangularPoint = c₀ := by ext p; simp
  rwa [hcomp]

/-- Every proper coloring of $S_n$ restricts to a proper coloring of $T_n$. -/
theorem IsProperStripeColoring.isProperTriangularColoring {κ : Type*} {n : ℕ}
    {c : EuclideanSpace ℝ (Fin 2) → κ} (hc : IsProperStripeColoring n c) :
    IsProperTriangularColoring n c := fun E hE ↦
  hc E ((Finset.coe_subset.mpr (mem_equilateralHyperedges.mp hE).1).trans
    (coe_triangularRowLattice_subset_triangularStripe n)) (mem_equilateralHyperedges.mp hE).2

/-- Chromatic number $f(n)$ of the $n$-row triangular lattice $T_n$. -/
noncomputable def triangularChromatic (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ c : EuclideanSpace ℝ (Fin 2) → ℕ,
    (∀ x ∈ triangularRowLattice n, c x < k) ∧ IsProperTriangularColoring n c}
/-- Definitional unfolding of `Combinatorics.Grid.triangularChromatic`. -/
theorem triangularChromatic_def (n : ℕ) :
    triangularChromatic n =
      sInf {k : ℕ | ∃ c : EuclideanSpace ℝ (Fin 2) → ℕ,
        (∀ x ∈ triangularRowLattice n, c x < k) ∧ IsProperTriangularColoring n c} := rfl

/-- Chromatic number $g(n)$ of the infinite $n$-row stripe $S_n$. -/
noncomputable def stripeChromatic (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ c : EuclideanSpace ℝ (Fin 2) → ℕ,
    (∀ x ∈ triangularStripe n, c x < k) ∧ IsProperStripeColoring n c}
/-- Definitional unfolding of `Combinatorics.Grid.stripeChromatic`. -/
theorem stripeChromatic_def (n : ℕ) :
    stripeChromatic n =
      sInf {k : ℕ | ∃ c : EuclideanSpace ℝ (Fin 2) → ℕ,
        (∀ x ∈ triangularStripe n, c x < k) ∧ IsProperStripeColoring n c} := rfl

private noncomputable def rowColoring (x : EuclideanSpace ℝ (Fin 2)) : ℕ :=
  (invTriangularPoint x).2.toNat

private lemma isProperStripeColoring_rowColoring (n : ℕ) :
    (∀ x ∈ triangularStripe n, rowColoring x < n) ∧ IsProperStripeColoring n rowColoring := by
  refine ⟨?_, ?_⟩
  · rintro x ⟨i, j, hj, rfl⟩
    simp only [rowColoring, invTriangularPoint_triangularPoint]; omega
  · rw [← isProperStripeCoordsColoring_comp_triangularPoint]
    intro p q hpq hp0 _ hq0 _ hr0 _ ⟨hc1, hc2⟩
    simp only [Function.comp_apply, rowColoring, invTriangularPoint_triangularPoint] at hc1 hc2
    have hpq2 : p.2 = q.2 := by omega
    have hqr2 : q.2 = (latticeRotCCW p q).2 := by omega
    rw [latticeRotCCW_snd] at hqr2; exact hpq (Prod.ext (by omega) hpq2)

/-- Nonemptiness of the set of valid color counts for $S_n$. -/
theorem stripeColoringSet_nonempty (n : ℕ) :
    {k : ℕ | ∃ c : EuclideanSpace ℝ (Fin 2) → ℕ,
      (∀ x ∈ triangularStripe n, c x < k) ∧ IsProperStripeColoring n c}.Nonempty :=
  ⟨n, rowColoring, isProperStripeColoring_rowColoring n⟩

/-- Nonemptiness of the set of valid color counts for $T_n$. -/
theorem triangularColoringSet_nonempty (n : ℕ) :
    {k : ℕ | ∃ c : EuclideanSpace ℝ (Fin 2) → ℕ,
      (∀ x ∈ triangularRowLattice n, c x < k) ∧ IsProperTriangularColoring n c}.Nonempty := by
  have h := isProperStripeColoring_rowColoring n
  exact ⟨n, rowColoring, fun x hx ↦ h.1 x (coe_triangularRowLattice_subset_triangularStripe n hx),
    h.2.isProperTriangularColoring⟩

/-- Attainment for $f(n)$: $T_n$ admits a proper coloring with at most $f(n)$ colors. -/
theorem exists_isProperTriangularColoring_triangularChromatic (n : ℕ) :
    ∃ c : EuclideanSpace ℝ (Fin 2) → ℕ,
      (∀ x ∈ triangularRowLattice n, c x < triangularChromatic n) ∧
        IsProperTriangularColoring n c :=
  Nat.sInf_mem (triangularColoringSet_nonempty n)

/-- Attainment for $g(n)$: $S_n$ admits a proper coloring with at most $g(n)$ colors. -/
theorem exists_isProperStripeColoring_stripeChromatic (n : ℕ) :
    ∃ c : EuclideanSpace ℝ (Fin 2) → ℕ,
      (∀ x ∈ triangularStripe n, c x < stripeChromatic n) ∧ IsProperStripeColoring n c :=
  Nat.sInf_mem (stripeColoringSet_nonempty n)

@[simp, grind =] theorem triangularChromatic_le_iff {n k : ℕ} :
    triangularChromatic n ≤ k ↔
      ∃ c : EuclideanSpace ℝ (Fin 2) → ℕ,
        (∀ x ∈ triangularRowLattice n, c x < k) ∧ IsProperTriangularColoring n c := by
  refine ⟨fun hle ↦ ?_, fun hmem ↦ Nat.sInf_le hmem⟩
  rcases exists_isProperTriangularColoring_triangularChromatic n with ⟨c, hlt, hc⟩
  exact ⟨c, fun x hx ↦ (hlt x hx).trans_le hle, hc⟩

/-- Lower-bound characterization for $f(n)$. -/
theorem le_triangularChromatic_iff {n k : ℕ} :
    k ≤ triangularChromatic n ↔
      ∀ k' < k, ¬ ∃ c : EuclideanSpace ℝ (Fin 2) → ℕ,
        (∀ x ∈ triangularRowLattice n, c x < k') ∧ IsProperTriangularColoring n c := by
  refine ⟨fun h k' hk' hmem ↦ hk'.not_ge (h.trans (Nat.sInf_le hmem)), fun hall ↦ ?_⟩
  by_contra hlt; push Not at hlt
  exact hall _ hlt (exists_isProperTriangularColoring_triangularChromatic n)

@[simp, grind =] theorem stripeChromatic_le_iff {n k : ℕ} :
    stripeChromatic n ≤ k ↔
      ∃ c : EuclideanSpace ℝ (Fin 2) → ℕ,
        (∀ x ∈ triangularStripe n, c x < k) ∧ IsProperStripeColoring n c := by
  refine ⟨fun hle ↦ ?_, fun hmem ↦ Nat.sInf_le hmem⟩
  rcases exists_isProperStripeColoring_stripeChromatic n with ⟨c, hlt, hc⟩
  exact ⟨c, fun x hx ↦ (hlt x hx).trans_le hle, hc⟩

/-- Any `Fin k`-valued proper planar coloring of $T_n$ gives $f(n) \le k$. -/
theorem triangularChromatic_le_of_isProperTriangularColoring {n k : ℕ}
    {c : EuclideanSpace ℝ (Fin 2) → Fin k} (hc : IsProperTriangularColoring n c) :
    triangularChromatic n ≤ k := by
  rw [triangularChromatic_le_iff]
  refine ⟨fun x ↦ (c x).1, fun x _ ↦ (c x).2, fun E hE ⟨m, hm⟩ ↦ ?_⟩
  rcases Finset.card_pos.mp (by rw [(mem_equilateralHyperedges.mp hE).2.card_eq_three]; decide)
    with ⟨p₀, hp₀⟩
  exact hc E hE ⟨c p₀, fun p hp ↦ Fin.ext ((hm p hp).trans (hm p₀ hp₀).symm)⟩

/-- Any `Fin k`-valued proper coordinate coloring of $T_n$ gives $f(n) \le k$. -/
theorem triangularChromatic_le_of_isProperCoordsColoring {n k : ℕ}
    {c : ℤ × ℤ → Fin k} (hc : IsProperCoordsColoring n c) : triangularChromatic n ≤ k :=
  triangularChromatic_le_of_isProperTriangularColoring
    (isProperTriangularColoring_comp_invTriangularPoint hc)

/-- Any `Fin k`-valued proper planar coloring of $S_n$ gives $g(n) \le k$. -/
theorem stripeChromatic_le_of_isProperStripeColoring {n k : ℕ}
    {c : EuclideanSpace ℝ (Fin 2) → Fin k} (hc : IsProperStripeColoring n c) :
    stripeChromatic n ≤ k := by
  rw [stripeChromatic_le_iff]
  refine ⟨fun x ↦ (c x).1, fun x _ ↦ (c x).2, fun E hsub hE ⟨m, hm⟩ ↦ ?_⟩
  rcases Finset.card_pos.mp (by rw [hE.card_eq_three]; decide) with ⟨p₀, hp₀⟩
  exact hc E hsub hE ⟨c p₀, fun p hp ↦ Fin.ext ((hm p hp).trans (hm p₀ hp₀).symm)⟩

/-- Any `Fin k`-valued proper coordinate coloring of $S_n$ gives $g(n) \le k$. -/
theorem stripeChromatic_le_of_isProperStripeCoordsColoring {n k : ℕ}
    {c : ℤ × ℤ → Fin k} (hc : IsProperStripeCoordsColoring n c) : stripeChromatic n ≤ k :=
  stripeChromatic_le_of_isProperStripeColoring (isProperStripeColoring_comp_invTriangularPoint hc)

/-- For $n \ge 1$ (or $k \ge 1$), $f(n) \le k$ iff $T_n$ admits a `Fin k`-valued proper coloring. -/
theorem triangularChromatic_le_iff_fin {n k : ℕ} (h : 0 < n ∨ 0 < k) :
    triangularChromatic n ≤ k ↔
      ∃ c : EuclideanSpace ℝ (Fin 2) → Fin k, IsProperTriangularColoring n c := by
  refine ⟨fun hle ↦ ?_, fun ⟨c, hc⟩ ↦ triangularChromatic_le_of_isProperTriangularColoring hc⟩
  rcases triangularChromatic_le_iff.mp hle with ⟨c, hlt, hc⟩
  have hk : 0 < k := by
    rcases h with hn | hk
    · exact (Nat.zero_le _).trans_lt (hlt _ (mem_triangularRowLattice.mpr ⟨(0, 0),
        mem_triangularRowCoords.mpr ⟨le_refl 0, le_refl 0, by simpa using hn⟩, rfl⟩))
    · exact hk
  let c' : EuclideanSpace ℝ (Fin 2) → Fin k :=
    fun x ↦ if hx : c x < k then ⟨c x, hx⟩ else ⟨0, hk⟩
  refine ⟨c', fun E hE ⟨col, hcol⟩ ↦ hc E hE ⟨col.1, fun p hp ↦ ?_⟩⟩
  have hp_lt : c p < k := hlt p ((mem_equilateralHyperedges.mp hE).1 hp)
  simpa [c', hp_lt] using congrArg Fin.val (hcol p hp)

/-- For $n \ge 1$ (or $k \ge 1$), $g(n) \le k$ iff $S_n$ admits a `Fin k`-valued proper coloring. -/
theorem stripeChromatic_le_iff_fin {n k : ℕ} (h : 0 < n ∨ 0 < k) :
    stripeChromatic n ≤ k ↔ ∃ c : EuclideanSpace ℝ (Fin 2) → Fin k, IsProperStripeColoring n c := by
  refine ⟨fun hle ↦ ?_, fun ⟨c, hc⟩ ↦ stripeChromatic_le_of_isProperStripeColoring hc⟩
  rcases stripeChromatic_le_iff.mp hle with ⟨c, hlt, hc⟩
  have hk : 0 < k := by
    rcases h with hn | hk
    · exact (Nat.zero_le _).trans_lt (hlt _ ⟨0, 0, hn, rfl⟩)
    · exact hk
  let c' : EuclideanSpace ℝ (Fin 2) → Fin k :=
    fun x ↦ if hx : c x < k then ⟨c x, hx⟩ else ⟨0, hk⟩
  refine ⟨c', fun E hsub hE ⟨col, hcol⟩ ↦ hc E hsub hE ⟨col.1, fun p hp ↦ ?_⟩⟩
  have hp_lt : c p < k := hlt p (hsub hp)
  simpa [c', hp_lt] using congrArg Fin.val (hcol p hp)

/-- The $0$-row triangular lattice $T_0 = \emptyset$ has chromatic number $f(0) = 0$. -/
@[simp, grind =] theorem triangularChromatic_zero : triangularChromatic 0 = 0 := by
  rw [← Nat.le_zero, triangularChromatic_le_iff]
  exact ⟨fun _ ↦ 0, by simp, fun E hE ↦ by
    have hcard := (mem_equilateralHyperedges.mp hE).2.card_eq_three
    have hsub := (mem_equilateralHyperedges.mp hE).1
    rw [triangularRowLattice_zero, Finset.subset_empty] at hsub; simp [hsub] at hcard⟩

/-- The $0$-row stripe $S_0 = \emptyset$ has chromatic number $g(0) = 0$. -/
@[simp, grind =] theorem stripeChromatic_zero : stripeChromatic 0 = 0 := by
  rw [← Nat.le_zero, stripeChromatic_le_iff]
  exact ⟨fun _ ↦ 0, by simp, fun E hsub hE ↦ by
    rw [triangularStripe_zero, Set.subset_empty_iff, Finset.coe_eq_empty] at hsub
    have hcard := hE.card_eq_three; simp [hsub] at hcard⟩

/-- Row-coloring bound $g(n) \le n$ for every $n \in \mathbb{N}$. -/
theorem stripeChromatic_le_self (n : ℕ) : stripeChromatic n ≤ n :=
  stripeChromatic_le_iff.mpr ⟨rowColoring, isProperStripeColoring_rowColoring n⟩

/-- Monotonicity of $f(n)$ in the row count: $m \le n$ implies $f(m) \le f(n)$. -/
theorem triangularChromatic_mono {m n : ℕ} (h : m ≤ n) :
    triangularChromatic m ≤ triangularChromatic n := by
  rw [triangularChromatic_le_iff]
  rcases exists_isProperTriangularColoring_triangularChromatic n with ⟨c, hlt, hc⟩
  refine ⟨c, fun x hx ↦ hlt x (triangularRowLattice_mono h hx), fun E hE ↦ hc E ?_⟩
  rw [mem_equilateralHyperedges] at hE ⊢
  exact ⟨hE.1.trans (triangularRowLattice_mono h), hE.2⟩

/-- Monotonicity of $g(n)$ in the row count: $m \le n$ implies $g(m) \le g(n)$. -/
theorem stripeChromatic_mono {m n : ℕ} (h : m ≤ n) : stripeChromatic m ≤ stripeChromatic n := by
  rw [stripeChromatic_le_iff]
  rcases exists_isProperStripeColoring_stripeChromatic n with ⟨c, hlt, hc⟩
  exact ⟨c, fun x hx ↦ hlt x (triangularStripe_mono h hx),
    fun E hsub hE ↦ hc E (hsub.trans (triangularStripe_mono h)) hE⟩

/-- Because $T_n \subseteq S_n$, $f(n) \le g(n)$ for every $n \in \mathbb{N}$. -/
theorem triangularChromatic_le_stripeChromatic (n : ℕ) :
    triangularChromatic n ≤ stripeChromatic n := by
  rw [triangularChromatic_le_iff]
  rcases exists_isProperStripeColoring_stripeChromatic n with ⟨c, hlt, hc⟩
  exact ⟨c, fun x hx ↦ hlt x (coe_triangularRowLattice_subset_triangularStripe n hx),
    hc.isProperTriangularColoring⟩

/-- Row-coloring bound $f(n) \le n$ for every $n \in \mathbb{N}$. -/
theorem triangularChromatic_le_self (n : ℕ) : triangularChromatic n ≤ n :=
  (triangularChromatic_le_stripeChromatic n).trans (stripeChromatic_le_self n)

end Papers.arxiv_2405_12321
