module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariana Sarkociová Remešíková, Peter
   Sarkoci, Mária Trnovská, "Length-minimizing LED Trees", arXiv:2408.11385,
   https://arxiv.org/abs/2408.11385. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Connected.PathConnected
public import Papers.arxiv_2408_11385.Basic

/-!
# Feasible Set Topology Examples: Empty and Half-Line Cases

Section 6 (`secTheFeasibleSet`) of the paper: canonical 3-leaf and 4-leaf configurations together
with the empty feasible set (`FigEmptyFeasibleSet`) and half-line feasible set
(`FigFeasibleHalfLine`) examples. The disconnected hyperbola example and the remaining 2D
connectivity regions live in `FeasibleSetHyperbola` and `FeasibleSetRegions`.

## Main declarations

- `Papers.«arxiv-2408.11385».treeThree`, `Papers.«arxiv-2408.11385».treeFourCat`,
  `Papers.«arxiv-2408.11385».treeFour`: canonical 3-leaf and 4-leaf full binary trees.
- `Papers.«arxiv-2408.11385».leaves3`, `Papers.«arxiv-2408.11385».beta3`,
  `Papers.«arxiv-2408.11385».leaves4Cat`, `Papers.«arxiv-2408.11385».beta4Cat`,
  `Papers.«arxiv-2408.11385».leaves4`, `Papers.«arxiv-2408.11385».beta4`,
  `Papers.«arxiv-2408.11385».mem_feasibleSet_treeThree_iff`,
  `Papers.«arxiv-2408.11385».totalLen_treeThree`,
  `Papers.«arxiv-2408.11385».mem_feasibleSet_treeFourCat_iff`,
  `Papers.«arxiv-2408.11385».mem_feasibleSet_treeFour_iff`,
  `Papers.«arxiv-2408.11385».exists_root_hyperbola_iff`,
  `Papers.«arxiv-2408.11385».exists_root_treeFour_iff`: canonical coordinate realizations and
  feasible set characterizations.
- `Papers.«arxiv-2408.11385».feasibleSet_emptyFeasibleLeaves_eq_empty`,
  `Papers.«arxiv-2408.11385».feasibleSet_collinear_two_eq_empty`,
  `Papers.«arxiv-2408.11385».feasibleSet_collinear_one_eq_empty`: empty feasible set for three
  collinear leaves.
- `Papers.«arxiv-2408.11385».halfLineLeaves`,
  `Papers.«arxiv-2408.11385».mem_feasibleSet_halfLineLeaves_iff`,
  `Papers.«arxiv-2408.11385».feasibleSet_halfLineLeaves_homeomorph`,
  `Papers.«arxiv-2408.11385».isPathConnected_feasibleSet_halfLineLeaves`,
  `Papers.«arxiv-2408.11385».exists_mem_feasibleSet_balanced_four_halfLine_leaves`: exact half-line
  characterization and homeomorphism to `[0, ∞)` on the 4-leaf caterpillar tree.

## Source correspondence

- `secTheFeasibleSet`, `FigEmptyFeasibleSet` (`arXiv:2408.11385v1`,
  `Length-minimizing_LED_Trees_0824.tex`): `feasibleSet_emptyFeasibleLeaves_eq_empty`,
  `feasibleSet_collinear_two_eq_empty`, `feasibleSet_collinear_one_eq_empty`.
- `secTheFeasibleSet`, `FigFeasibleHalfLine` (`arXiv:2408.11385v1`,
  `Length-minimizing_LED_Trees_0824.tex`): `mem_feasibleSet_halfLineLeaves_iff`,
  `feasibleSet_halfLineLeaves_homeomorph`, `isPathConnected_feasibleSet_halfLineLeaves`,
  `exists_mem_feasibleSet_balanced_four_halfLine_leaves`.
-/

@[expose] public section

namespace Papers.arxiv_2408_11385

/-! ### 1. Canonical 3-Leaf and 4-Leaf Trees and Common Lemmas -/

section TreeConfigs

/-- Canonical 3-leaf full binary tree `((A, B), C)`. -/
abbrev treeThree : BinaryTree Unit := .node () (.node () .nil .nil) .nil

/-- Canonical 4-leaf caterpillar tree `(((A, B), C), D)`. -/
abbrev treeFourCat : BinaryTree Unit := .node () (.node () (.node () .nil .nil) .nil) .nil

/-- Canonical balanced 4-leaf full binary tree `((A, B), (C, D))`. -/
abbrev treeFour : BinaryTree Unit := .node () (.node () .nil .nil) (.node () .nil .nil)

/-- Leaf placement on `treeThree` assigning `A, B, C` in left-to-right order. -/
def leaves3 (A B C : EuclideanSpace ℝ (Fin 2)) :
    LeafVertex treeThree → EuclideanSpace ℝ (Fin 2)
  | .left (.left .here) => A
  | .left (.right .here) => B
  | .right .here => C

/-- Inner vertex placement on `treeThree` assigning root `r` and left child `x`. -/
def beta3 (r x : EuclideanSpace ℝ (Fin 2)) :
    InnerVertex treeThree → EuclideanSpace ℝ (Fin 2)
  | .root => r
  | .left .root => x

/-- Leaf placement on `treeFourCat` assigning `A, B, C, D` in depth-decreasing order. -/
def leaves4Cat (A B C D : EuclideanSpace ℝ (Fin 2)) :
    LeafVertex treeFourCat → EuclideanSpace ℝ (Fin 2)
  | .left (.left (.left .here)) => A
  | .left (.left (.right .here)) => B
  | .left (.right .here) => C
  | .right .here => D

/-- Inner vertex placement on `treeFourCat` assigning root `r`, left child `y`, and grandchild
`x`. -/
def beta4Cat (r y x : EuclideanSpace ℝ (Fin 2)) :
    InnerVertex treeFourCat → EuclideanSpace ℝ (Fin 2)
  | .root => r
  | .left .root => y
  | .left (.left .root) => x

/-- Leaf placement on `treeFour` assigning `A, B` to the left pair and `C, D` to the right
pair. -/
def leaves4 (A B C D : EuclideanSpace ℝ (Fin 2)) :
    LeafVertex treeFour → EuclideanSpace ℝ (Fin 2)
  | .left (.left .here) => A
  | .left (.right .here) => B
  | .right (.left .here) => C
  | .right (.right .here) => D

/-- Inner vertex placement on `treeFour` assigning root `r`, left child `x`, and right child
`y`. -/
def beta4 (r x y : EuclideanSpace ℝ (Fin 2)) :
    InnerVertex treeFour → EuclideanSpace ℝ (Fin 2)
  | .root => r
  | .left .root => x
  | .right .root => y

@[simp] lemma beta3_root (r x : EuclideanSpace ℝ (Fin 2)) : beta3 r x .root = r := rfl
@[simp] lemma beta3_left (r x : EuclideanSpace ℝ (Fin 2)) : beta3 r x (.left .root) = x := rfl
@[simp] lemma beta4Cat_root (r y x : EuclideanSpace ℝ (Fin 2)) : beta4Cat r y x .root = r := rfl
@[simp] lemma beta4Cat_left (r y x : EuclideanSpace ℝ (Fin 2)) :
    beta4Cat r y x (.left .root) = y := rfl
@[simp] lemma beta4Cat_left_left (r y x : EuclideanSpace ℝ (Fin 2)) :
    beta4Cat r y x (.left (.left .root)) = x := rfl
@[simp] lemma beta4_root (r x y : EuclideanSpace ℝ (Fin 2)) : beta4 r x y .root = r := rfl
@[simp] lemma beta4_left (r x y : EuclideanSpace ℝ (Fin 2)) : beta4 r x y (.left .root) = x := rfl
@[simp] lemma beta4_right (r x y : EuclideanSpace ℝ (Fin 2)) : beta4 r x y (.right .root) = y := rfl

private lemma treeThree_elim {P : InnerVertex treeThree → Prop}
    (h0 : P .root) (h1 : P (.left .root)) : ∀ i, P i
  | .root => h0
  | .left .root => h1

private lemma treeFourCat_elim {P : InnerVertex treeFourCat → Prop}
    (h0 : P .root) (h1 : P (.left .root)) (h2 : P (.left (.left .root))) : ∀ i, P i
  | .root => h0
  | .left .root => h1
  | .left (.left .root) => h2

/-- Case-splitting eliminator for `InnerVertex treeFour`. -/
lemma treeFour_elim {P : InnerVertex treeFour → Prop}
    (h0 : P .root) (h1 : P (.left .root)) (h2 : P (.right .root)) : ∀ i, P i
  | .root => h0
  | .left .root => h1
  | .right .root => h2

/-- Feasible set characterization on `treeThree`. -/
theorem mem_feasibleSet_treeThree_iff (A B C : EuclideanSpace ℝ (Fin 2))
    (β : InnerVertex treeThree → EuclideanSpace ℝ (Fin 2)) :
    β ∈ feasibleSet (leaves3 A B C) ↔
      dist (β (.left .root)) A = dist (β (.left .root)) B ∧
        dist (β .root) (β (.left .root)) + dist (β (.left .root)) A = dist (β .root) C := by
  have hp0 : leftLeafPath (.root : InnerVertex treeThree) = {(.root, false), (.left .root, false)} ∧
      rightLeafPath (.root : InnerVertex treeThree) = {(.root, true)} := by decide
  have hp1 : leftLeafPath (.left .root : InnerVertex treeThree) = {(.left .root, false)} ∧
      rightLeafPath (.left .root : InnerVertex treeThree) = {(.left .root, true)} := by decide
  rw [mem_feasibleSet_iff]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h0⟩ ↦ treeThree_elim ?_ ?_⟩
  · have h' := h (.left .root)
    rwa [hp1.1, hp1.2, Finset.sum_singleton, Finset.sum_singleton] at h'
  · have h' := h .root
    rwa [hp0.1, hp0.2, Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_singleton] at h'
  · rwa [hp0.1, hp0.2, Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_singleton]
  · rwa [hp1.1, hp1.2, Finset.sum_singleton, Finset.sum_singleton]

/-- Explicit total-length formula on `treeThree`. -/
theorem totalLen_treeThree (A B C : EuclideanSpace ℝ (Fin 2))
    (β : InnerVertex treeThree → EuclideanSpace ℝ (Fin 2)) :
    totalLen (leaves3 A B C) β = dist (β .root) (β (.left .root)) +
      dist (β (.left .root)) A + dist (β (.left .root)) B + dist (β .root) C := by
  rw [totalLen_def, show (Finset.univ : Finset (TreeEdge treeThree)) =
      {(.root, false), (.root, true), (.left .root, false), (.left .root, true)} from by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]; simp only [edgeLen_def]
  change dist (β .root) (β (.left .root)) +
      (dist (β .root) C + (dist (β (.left .root)) A + dist (β (.left .root)) B)) = _; ring

/-- Feasible set characterization on `treeFourCat`. -/
theorem mem_feasibleSet_treeFourCat_iff (A B C D : EuclideanSpace ℝ (Fin 2))
    (β : InnerVertex treeFourCat → EuclideanSpace ℝ (Fin 2)) :
    β ∈ feasibleSet (leaves4Cat A B C D) ↔
      dist (β (.left (.left .root))) A = dist (β (.left (.left .root))) B ∧
        dist (β (.left .root)) (β (.left (.left .root))) + dist (β (.left (.left .root))) A =
          dist (β (.left .root)) C ∧
        dist (β .root) (β (.left .root)) + (dist (β (.left .root)) (β (.left (.left .root))) +
          dist (β (.left (.left .root))) A) = dist (β .root) D := by
  have hp0 : leftLeafPath (.root : InnerVertex treeFourCat) =
      {(.root, false), (.left .root, false), (.left (.left .root), false)} ∧
      rightLeafPath (.root : InnerVertex treeFourCat) = {(.root, true)} := by decide
  have hp1 : leftLeafPath (.left .root : InnerVertex treeFourCat) =
      {(.left .root, false), (.left (.left .root), false)} ∧
      rightLeafPath (.left .root : InnerVertex treeFourCat) = {(.left .root, true)} := by decide
  have hp2 : leftLeafPath (.left (.left .root) : InnerVertex treeFourCat) =
      {(.left (.left .root), false)} ∧
      rightLeafPath (.left (.left .root) : InnerVertex treeFourCat) =
      {(.left (.left .root), true)} := by decide
  rw [mem_feasibleSet_iff]
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨h2, h1, h0⟩ ↦ treeFourCat_elim ?_ ?_ ?_⟩
  · have h' := h (.left (.left .root))
    rwa [hp2.1, hp2.2, Finset.sum_singleton, Finset.sum_singleton] at h'
  · have h' := h (.left .root)
    rwa [hp1.1, hp1.2, Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_singleton] at h'
  · have h' := h .root
    rwa [hp0.1, hp0.2, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, Finset.sum_singleton] at h'
  · rwa [hp0.1, hp0.2, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, Finset.sum_singleton]
  · rwa [hp1.1, hp1.2, Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_singleton]
  · rwa [hp2.1, hp2.2, Finset.sum_singleton, Finset.sum_singleton]

/-- Feasible set characterization on `treeFour`. -/
theorem mem_feasibleSet_treeFour_iff (A B C D : EuclideanSpace ℝ (Fin 2))
    (β : InnerVertex treeFour → EuclideanSpace ℝ (Fin 2)) :
    β ∈ feasibleSet (leaves4 A B C D) ↔
      dist (β (.left .root)) A = dist (β (.left .root)) B ∧
        dist (β (.right .root)) C = dist (β (.right .root)) D ∧
        dist (β .root) (β (.left .root)) + dist (β (.left .root)) A =
          dist (β .root) (β (.right .root)) + dist (β (.right .root)) C := by
  have hp0 : leftLeafPath (.root : InnerVertex treeFour) = {(.root, false), (.left .root, false)} ∧
      rightLeafPath (.root : InnerVertex treeFour) = {(.root, true), (.right .root, false)} := by
    decide
  have hp1 : leftLeafPath (.left .root : InnerVertex treeFour) = {(.left .root, false)} ∧
      rightLeafPath (.left .root : InnerVertex treeFour) = {(.left .root, true)} := by decide
  have hp2 : leftLeafPath (.right .root : InnerVertex treeFour) = {(.right .root, false)} ∧
      rightLeafPath (.right .root : InnerVertex treeFour) = {(.right .root, true)} := by decide
  rw [mem_feasibleSet_iff]
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨h1, h2, h0⟩ ↦ treeFour_elim ?_ ?_ ?_⟩
  · have h' := h (.left .root)
    rwa [hp1.1, hp1.2, Finset.sum_singleton, Finset.sum_singleton] at h'
  · have h' := h (.right .root)
    rwa [hp2.1, hp2.2, Finset.sum_singleton, Finset.sum_singleton] at h'
  · have h' := h .root
    rwa [hp0.1, hp0.2, Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_singleton] at h'
  · rwa [hp0.1, hp0.2, Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_singleton]
  · rwa [hp1.1, hp1.2, Finset.sum_singleton, Finset.sum_singleton]
  · rwa [hp2.1, hp2.2, Finset.sum_singleton, Finset.sum_singleton]

private lemma dist_fin2_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y = √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [Real.dist_eq, sq_abs]

private lemma dist_fin2_sq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [Real.dist_eq, sq_abs]

/-- Existence of a point `r` on the hyperboloid sheet `dist r x - dist r y = d` in any real
normed space holds if and only if `|d| ≤ dist x y`. -/
theorem exists_root_hyperbola_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) (d : ℝ) :
    (∃ r : E, dist r x - dist r y = d) ↔ |d| ≤ dist x y := by
  constructor
  · rintro ⟨r, rfl⟩; rw [abs_sub_le_iff]
    exact ⟨by linarith [dist_triangle r y x, dist_comm y x], by linarith [dist_triangle r x y]⟩
  · intro hd; set L := dist x y
    by_cases hL : L = 0
    · have hxy := dist_eq_zero.1 hL; have hd0 := abs_nonpos_iff.1 (hL ▸ hd)
      subst hxy; subst hd0; exact ⟨x, by simp⟩
    · have hLpos : 0 < L := lt_of_le_of_ne dist_nonneg (Ne.symm hL)
      obtain ⟨hd1, hd2⟩ := abs_le.1 hd; set t := (L + d) / (2 * L)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (by positivity)
      have ht1 : t ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      refine ⟨x + t • (y - x), ?_⟩
      have hx : dist (x + t • (y - x)) x = t * L := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0,
          norm_sub_rev, ← dist_eq_norm]
      have hy : dist (x + t • (y - x)) y = (1 - t) * L := by
        have hvec : x + t • (y - x) - y = (t - 1) • (y - x) := by module
        rw [dist_eq_norm, hvec, norm_smul, Real.norm_of_nonpos (sub_nonpos.2 ht1), neg_sub,
          norm_sub_rev, ← dist_eq_norm]
      rw [hx, hy]; dsimp [t]; field_simp; ring

/-- Admissibility of `(x, y)` on `treeFour`: existence of a feasible root `r` is equivalent to
the bisector equalities for `x, y` together with `|dist y C - dist x A| ≤ dist x y`. -/
theorem exists_root_treeFour_iff (A B C D x y : EuclideanSpace ℝ (Fin 2)) :
    (∃ r : EuclideanSpace ℝ (Fin 2), beta4 r x y ∈ feasibleSet (leaves4 A B C D)) ↔
      dist x A = dist x B ∧ dist y C = dist y D ∧ |dist y C - dist x A| ≤ dist x y := by
  simp only [mem_feasibleSet_treeFour_iff, beta4_root, beta4_left, beta4_right]
  constructor
  · rintro ⟨r, hAB, hCD, hR⟩
    exact ⟨hAB, hCD, (exists_root_hyperbola_iff x y (dist y C - dist x A)).1 ⟨r, by linarith⟩⟩
  · rintro ⟨hAB, hCD, htri⟩
    obtain ⟨r, hr⟩ := (exists_root_hyperbola_iff x y (dist y C - dist x A)).2 htri
    exact ⟨r, hAB, hCD, by linarith⟩

/-- Any point equidistant from `(-a, 0)` and `(a, 0)` (`a ≠ 0`) lies on `x 0 = 0`. -/
theorem bisector_vertical_eq_zero {a : ℝ} (ha : a ≠ 0) {x : EuclideanSpace ℝ (Fin 2)}
    (h : dist x !₂[-a, 0] = dist x !₂[a, 0]) : x 0 = 0 := by
  have hsq : dist x !₂[-a, 0] ^ 2 = dist x !₂[a, 0] ^ 2 := by rw [h]
  rw [dist_fin2_sq, dist_fin2_sq] at hsq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsq
  exact (mul_eq_zero.1 (by linarith : a * x 0 = 0)).resolve_left ha

/-- Any point equidistant from `(0, -a)` and `(0, a)` (`a ≠ 0`) lies on `y 1 = 0`. -/
theorem bisector_horizontal_eq_zero {a : ℝ} (ha : a ≠ 0) {y : EuclideanSpace ℝ (Fin 2)}
    (h : dist y !₂[0, -a] = dist y !₂[0, a]) : y 1 = 0 := by
  have hsq : dist y !₂[0, -a] ^ 2 = dist y !₂[0, a] ^ 2 := by rw [h]
  rw [dist_fin2_sq, dist_fin2_sq] at hsq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsq
  exact (mul_eq_zero.1 (by linarith : a * y 1 = 0)).resolve_left ha

private lemma fin2_eq_vec {x : EuclideanSpace ℝ (Fin 2)} {u v : ℝ}
    (h0 : x 0 = u) (h1 : x 1 = v) : x = !₂[u, v] := by
  ext i; fin_cases i <;> assumption

private lemma vec_zero_fin2 : (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by
  ext i; fin_cases i <;> rfl

private lemma norm_fin2_y_pos {y : ℝ} (hy : 0 ≤ y) :
    ‖(!₂[0, y] : EuclideanSpace ℝ (Fin 2))‖ = y := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  change √(‖(0 : ℝ)‖ ^ 2 + ‖y‖ ^ 2) = y
  rw [norm_zero, zero_pow two_ne_zero, zero_add, Real.norm_eq_abs, sq_abs,
    Real.sqrt_sq_eq_abs, abs_of_nonneg hy]

private lemma norm_fin2_y_eq {y : ℝ} (hy : y ≤ 0) :
    ‖(!₂[0, y] : EuclideanSpace ℝ (Fin 2))‖ = -y := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  change √(‖(0 : ℝ)‖ ^ 2 + ‖y‖ ^ 2) = -y
  rw [norm_zero, zero_pow two_ne_zero, zero_add, Real.norm_eq_abs, sq_abs,
    Real.sqrt_sq_eq_abs, abs_of_nonpos hy]

private lemma dist_vec_sq_eq (u v x y z : ℝ) (h : (u - x) ^ 2 + (v - y) ^ 2 = z) :
    dist (!₂[u, v] : EuclideanSpace ℝ (Fin 2)) !₂[x, y] = √z := by
  rw [dist_fin2_eq]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rw [h]

private lemma dist_zero_axis_eq {a : ℝ} (ha : 0 ≤ a) :
    dist (0 : EuclideanSpace ℝ (Fin 2)) !₂[-a, 0] = a ∧
      dist (0 : EuclideanSpace ℝ (Fin 2)) !₂[a, 0] = a ∧
      dist (0 : EuclideanSpace ℝ (Fin 2)) !₂[0, a] = a := by
  refine ⟨?_, ?_, ?_⟩ <;> [rw [dist_fin2_eq]; rw [dist_fin2_eq]; rw [dist_fin2_eq]] <;>
    simp [Real.sqrt_sq ha]

end TreeConfigs

/-! ### 2. Empty Feasible Set (`FigEmptyFeasibleSet`) -/

section EmptyFeasible

/-- Collinear 3-leaf placement `A = (-a, 0)`, `B = (a, 0)`, `C = (0, 0)` on `treeThree`. -/
def emptyFeasibleLeaves (a : ℝ) : LeafVertex treeThree → EuclideanSpace ℝ (Fin 2) :=
  leaves3 !₂[-a, 0] !₂[a, 0] !₂[0, 0]

/-- For three collinear leaves `(-a, 0)`, `(a, 0)`, `(0, 0)` (`a ≠ 0`) on `treeThree`, the
feasible set is empty. -/
theorem feasibleSet_emptyFeasibleLeaves_eq_empty {a : ℝ} (ha : a ≠ 0) :
    feasibleSet (emptyFeasibleLeaves a) = ∅ := by
  ext β; simp only [Set.mem_empty_iff_false, iff_false]; intro hβ
  have hmem := (mem_feasibleSet_treeThree_iff _ _ _ β).1 hβ
  have hx0 : β (.left .root) 0 = 0 := bisector_vertical_eq_zero ha hmem.1
  have htri : dist (β (.left .root)) !₂[-a, 0] ≤ dist (β (.left .root)) !₂[0, 0] := by
    have := (exists_root_hyperbola_iff (β (.left .root)) !₂[0, 0]
      (-dist (β (.left .root)) !₂[-a, 0])).1 ⟨β .root, by linarith [hmem.2]⟩
    simpa [abs_neg, abs_of_nonneg dist_nonneg] using this
  have hsq := pow_le_pow_left₀ dist_nonneg htri 2
  rw [dist_fin2_sq, dist_fin2_sq, hx0] at hsq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsq
  exact ha (sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg a)))

/-- Concrete empty feasible set witness with `A = (-2, 0)`, `B = (2, 0)`, `C = (0, 0)`. -/
theorem feasibleSet_collinear_two_eq_empty : feasibleSet (emptyFeasibleLeaves 2) = ∅ :=
  feasibleSet_emptyFeasibleLeaves_eq_empty (by norm_num)

/-- Concrete empty feasible set witness with `A = (-1, 0)`, `B = (1, 0)`, `C = (0, 0)`. -/
theorem feasibleSet_collinear_one_eq_empty : feasibleSet (emptyFeasibleLeaves 1) = ∅ :=
  feasibleSet_emptyFeasibleLeaves_eq_empty one_ne_zero

end EmptyFeasible

/-! ### 3. Half-Line Feasible Set (`FigFeasibleHalfLine`) -/

section HalfLine

/-- Leaf placement `A = (-a, 0)`, `B = (a, 0)`, `C = (0, a)`, `D = (0, -a)` on `treeFourCat`. -/
def halfLineLeaves (a : ℝ) : LeafVertex treeFourCat → EuclideanSpace ℝ (Fin 2) :=
  leaves4Cat !₂[-a, 0] !₂[a, 0] !₂[0, a] !₂[0, -a]

/-- Exact characterization of the feasible set on `treeFourCat` for leaves `(-a, 0)`, `(a, 0)`,
`(0, a)`, `(0, -a)` (`a > 0`): `X = 0`, `Y = 0`, and `R = s • (0, a)` with `s ≥ 0`. -/
theorem mem_feasibleSet_halfLineLeaves_iff {a : ℝ} (ha : 0 < a)
    (β : InnerVertex treeFourCat → EuclideanSpace ℝ (Fin 2)) :
    β ∈ feasibleSet (halfLineLeaves a) ↔
      β (.left (.left .root)) = 0 ∧
        β (.left .root) = 0 ∧
        ∃ s : ℝ, 0 ≤ s ∧ β .root = s • (!₂[0, a]) := by
  rw [halfLineLeaves, mem_feasibleSet_treeFourCat_iff]
  rcases dist_zero_axis_eq ha.le with ⟨d0A, d0B, d0C⟩
  constructor
  · rintro ⟨hAB, hYC, hRD⟩
    have hx0 : β (.left (.left .root)) 0 = 0 := bisector_vertical_eq_zero ha.ne' hAB
    set t := β (.left (.left .root)) 1
    have hX : β (.left (.left .root)) = !₂[0, t] := fin2_eq_vec hx0 rfl
    have hXC_tri : dist (β (.left (.left .root))) !₂[-a, 0] ≤
        dist (β (.left (.left .root))) !₂[0, a] := by
      have := (exists_root_hyperbola_iff (β (.left (.left .root))) !₂[0, a]
        (-dist (β (.left (.left .root))) !₂[-a, 0])).1 ⟨β (.left .root), by linarith⟩
      simpa [abs_neg, abs_of_nonneg dist_nonneg] using this
    have ht_nonpos : t ≤ 0 := by
      have hsq := pow_le_pow_left₀ dist_nonneg hXC_tri 2
      rw [hX, dist_fin2_sq, dist_fin2_sq] at hsq
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsq; nlinarith
    set y1 := β (.left .root) 0; set y2 := β (.left .root) 1
    have hY_vec : β (.left .root) = !₂[y1, y2] := fin2_eq_vec rfl rfl
    have hYD_tri : dist (β (.left .root)) !₂[0, a] ≤ dist (β (.left .root)) !₂[0, -a] := by
      have := (exists_root_hyperbola_iff (β (.left .root)) !₂[0, -a]
        (-dist (β (.left .root)) !₂[0, a])).1 ⟨β .root, by linarith⟩
      simpa [abs_neg, abs_of_nonneg dist_nonneg] using this
    have hy2_nonneg : 0 ≤ y2 := by
      have hsq := pow_le_pow_left₀ dist_nonneg hYD_tri 2
      rw [hY_vec, dist_fin2_sq, dist_fin2_sq] at hsq
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsq; nlinarith
    have hYC_sq : dist (β (.left .root)) !₂[0, a] ^ 2 =
        (dist (β (.left .root)) (β (.left (.left .root))) +
          dist (β (.left (.left .root))) !₂[-a, 0]) ^ 2 := by rw [hYC]
    rw [hY_vec, hX, dist_fin2_sq, dist_fin2_eq, dist_fin2_eq] at hYC_sq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, zero_sub, neg_sq] at hYC_sq
    set dYX := √(y1 ^ 2 + (y2 - t) ^ 2)
    set dXA := √(a ^ 2 + t ^ 2)
    have hdYX_sq : dYX ^ 2 = y1 ^ 2 + (y2 - t) ^ 2 := Real.sq_sqrt (by positivity)
    have hdXA_sq : dXA ^ 2 = a ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
    have hdXA_pos : 0 < dXA := Real.sqrt_pos.2 (by positivity)
    have hprod_eq : 2 * (dYX * dXA) = 2 * (t - a) * y2 - 2 * t ^ 2 := by
      nlinarith [hdYX_sq, hdXA_sq]
    have hprod_zero : dYX * dXA = 0 :=
      le_antisymm (by nlinarith) (mul_nonneg (Real.sqrt_nonneg _) hdXA_pos.le)
    have hty2_eq : (t - a) * y2 = t ^ 2 := by linarith [hprod_eq, hprod_zero]
    have hy2_zero : y2 = 0 := by
      have hle : (t - a) * y2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hy2_nonneg
      have hge : 0 ≤ (t - a) * y2 := by rw [hty2_eq]; exact sq_nonneg t
      exact (mul_eq_zero.1 (le_antisymm hle hge)).resolve_left (by linarith)
    have ht_zero : t = 0 := sq_eq_zero_iff.1 (by rw [← hty2_eq, hy2_zero, mul_zero])
    have hdYX_zero : dYX = 0 := (mul_eq_zero.1 hprod_zero).resolve_right hdXA_pos.ne'
    have hy1_zero : y1 = 0 := by
      have : y1 ^ 2 + (y2 - t) ^ 2 = 0 := by rw [← hdYX_sq, hdYX_zero]; ring
      nlinarith
    have hX0 : β (.left (.left .root)) = 0 := by rw [hX, ht_zero, vec_zero_fin2]
    have hY0 : β (.left .root) = 0 := by rw [hY_vec, hy1_zero, hy2_zero, vec_zero_fin2]
    refine ⟨hX0, hY0, ?_⟩; rw [hX0, hY0] at hYC hRD
    have hR0 : dist (β .root) 0 + a = dist (β .root) !₂[0, -a] := by
      linarith [hRD, d0A, dist_self (0 : EuclideanSpace ℝ (Fin 2))]
    set rx := β .root 0; set ry := β .root 1
    have hRvec : β .root = !₂[rx, ry] := fin2_eq_vec rfl rfl
    have hRsq : (dist (β .root) 0 + a) ^ 2 = dist (β .root) !₂[0, -a] ^ 2 := by rw [hR0]
    rw [hRvec, dist_fin2_eq, dist_fin2_sq] at hRsq
    simp only [PiLp.zero_apply, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_neg_eq_add] at hRsq
    set dR0 := √(rx ^ 2 + ry ^ 2)
    have hdR0_sq : dR0 ^ 2 = rx ^ 2 + ry ^ 2 := Real.sq_sqrt (by positivity)
    have hdR0_eq : dR0 = ry := by
      have hlin : 2 * a * (dR0 - ry) = 0 := by linarith [hRsq, hdR0_sq]
      linarith [(mul_eq_zero.1 hlin).resolve_left (by positivity)]
    have hrx_zero : rx = 0 := sq_eq_zero_iff.1 (by
      have : dR0 ^ 2 = ry ^ 2 := by rw [hdR0_eq]
      linarith [hdR0_sq, this])
    have hry_nonneg : 0 ≤ ry := by rw [← hdR0_eq]; exact Real.sqrt_nonneg _
    refine ⟨ry / a, div_nonneg hry_nonneg ha.le, ?_⟩
    rw [hRvec, hrx_zero]; ext i; fin_cases i <;> simp [div_mul_cancel₀ _ ha.ne']
  · rintro ⟨hX0, hY0, s, hs, hR⟩; rw [hX0, hY0, hR]
    have hR0 : dist (s • (!₂[0, a] : EuclideanSpace ℝ (Fin 2))) 0 = s * a := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hs, norm_fin2_y_pos ha.le]
    have hRD : dist (s • (!₂[0, a] : EuclideanSpace ℝ (Fin 2))) !₂[0, -a] = (s + 1) * a := by
      rw [dist_fin2_eq]
      simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_zero, sub_zero,
        Matrix.cons_val_one, sub_neg_eq_add, zero_pow two_ne_zero, zero_add]
      rw [show s * a + a = (s + 1) * a by ring, Real.sqrt_sq (mul_nonneg (by linarith) ha.le)]
    refine ⟨by rw [d0A, d0B], by rw [dist_self, zero_add, d0A, d0C], ?_⟩
    rw [hR0, dist_self, zero_add, d0A, hRD]; ring

/-- Explicit homeomorphism between `feasibleSet (halfLineLeaves a)` and `[0, ∞)`. -/
noncomputable def feasibleSet_halfLineLeaves_homeomorph {a : ℝ} (ha : 0 < a) :
    feasibleSet (halfLineLeaves a) ≃ₜ Set.Ici (0 : ℝ) where
  toFun β := ⟨β.1 .root 1 / a, by
    obtain ⟨_, _, s, hs, hR⟩ := (mem_feasibleSet_halfLineLeaves_iff ha β.1).1 β.2
    have h1 : β.1 .root 1 = s * a := by simp [hR]
    rw [h1, mul_div_cancel_right₀ _ ha.ne']; exact hs⟩
  invFun s := ⟨beta4Cat (s.1 • !₂[0, a]) 0 0,
    (mem_feasibleSet_halfLineLeaves_iff ha _).2 ⟨rfl, rfl, s.1, s.2, rfl⟩⟩
  left_inv β := by
    obtain ⟨hX, hY, s, _, hR⟩ := (mem_feasibleSet_halfLineLeaves_iff ha β.1).1 β.2
    have h1 : β.1 .root 1 / a = s := by simp [hR, ha.ne']
    refine Subtype.ext (funext (treeFourCat_elim ?_ hY.symm hX.symm))
    change (β.1 .root 1 / a) • !₂[0, a] = β.1 .root; rw [h1, ← hR]
  right_inv s := by
    ext
    change (beta4Cat (s.1 • !₂[0, a]) 0 0) .root 1 / a = s.1
    rw [beta4Cat_root, PiLp.smul_apply, smul_eq_mul]
    simp [ha.ne']
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hc : Continuous (fun β : InnerVertex treeFourCat → EuclideanSpace ℝ (Fin 2) ↦
        β (.root : InnerVertex treeFourCat) 1 / a) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp
        (continuous_apply (.root : InnerVertex treeFourCat))).div_const a
    exact hc.comp continuous_subtype_val
  continuous_invFun := by
    exact Continuous.subtype_mk (continuous_pi (treeFourCat_elim
      (continuous_subtype_val.smul continuous_const) continuous_const continuous_const)) _

/-- Path-connectedness of `feasibleSet (halfLineLeaves a)`. -/
theorem isPathConnected_feasibleSet_halfLineLeaves {a : ℝ} (ha : 0 < a) :
    IsPathConnected (feasibleSet (halfLineLeaves a)) := by
  have hIci : IsPathConnected (Set.Ici (0 : ℝ)) := ⟨0, by simp, fun y hy ↦
    ⟨⟨⟨fun t ↦ t.1 * y, by fun_prop⟩, by simp, by simp⟩, fun t ↦ mul_nonneg t.2.1 hy⟩⟩
  let φ : ℝ → InnerVertex treeFourCat → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ beta4Cat (s • !₂[0, a]) 0 0
  have hcont : Continuous φ := continuous_pi (treeFourCat_elim
    (continuous_id.smul continuous_const) continuous_const continuous_const)
  have him : φ '' Set.Ici (0 : ℝ) = feasibleSet (halfLineLeaves a) := by
    ext β; simp only [Set.mem_image, Set.mem_Ici, mem_feasibleSet_halfLineLeaves_iff ha]
    exact ⟨fun ⟨s, hs, hβeq⟩ ↦ hβeq ▸ ⟨rfl, rfl, s, hs, rfl⟩,
      fun ⟨hX, hY, s, hs, hR⟩ ↦ ⟨s, hs, funext (treeFourCat_elim hR.symm hY.symm hX.symm)⟩⟩
  rw [← him]; exact hIci.image hcont

/-- Comparison between `treeFourCat` and `treeFour` for the leaves `(-a, 0)`, `(a, 0)`,
`(0, a)`, `(0, -a)`: on the balanced 4-leaf tree `treeFour`, unlike on the caterpillar tree
`treeFourCat`, there exist feasible points with `β (.right .root) ≠ 0`. -/
theorem exists_mem_feasibleSet_balanced_four_halfLine_leaves {a : ℝ} (ha : 0 < a) :
    ∃ β ∈ feasibleSet (leaves4 (!₂[-a, 0]) (!₂[a, 0]) (!₂[0, a]) (!₂[0, -a])),
      β (.right .root) ≠ 0 := by
  have hex : ∃ r : EuclideanSpace ℝ (Fin 2),
      beta4 r 0 !₂[a, 0] ∈
        feasibleSet (leaves4 (!₂[-a, 0]) (!₂[a, 0]) (!₂[0, a]) (!₂[0, -a])) := by
    rw [exists_root_treeFour_iff]
    rcases dist_zero_axis_eq ha.le with ⟨d0A, d0B, _⟩
    have dYC : dist (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) !₂[0, a] = √(2 * a ^ 2) :=
      dist_vec_sq_eq a 0 0 a (2 * a ^ 2) (by ring)
    have dYD : dist (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) !₂[0, -a] = √(2 * a ^ 2) :=
      dist_vec_sq_eq a 0 0 (-a) (2 * a ^ 2) (by ring)
    refine ⟨by rw [d0A, d0B], by rw [dYC, dYD], ?_⟩
    rw [dYC, d0A, d0B, abs_le]
    have h1 : a ≤ √(2 * a ^ 2) := by
      conv_lhs => rw [← Real.sqrt_sq ha.le]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have h2 : √(2 * a ^ 2) ≤ 2 * a := by
      conv_rhs => rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * a)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    exact ⟨by linarith, by linarith⟩
  obtain ⟨r, hr⟩ := hex
  refine ⟨beta4 r 0 !₂[a, 0], hr, fun hzero ↦ ?_⟩
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hzero
  simp at h0; linarith

end HalfLine

end Papers.arxiv_2408_11385
