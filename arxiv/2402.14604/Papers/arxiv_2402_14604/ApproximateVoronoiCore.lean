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

public import Papers.arxiv_2402_14604.DiscreteSpannerCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Geometry, Repaired Adjacency Lemmas, and Bridge Optimality (`arXiv:2402.14604`, §8)

This module establishes the geometric and combinatorial foundations of Section 8 of Park and
Vigneron (`arXiv:2402.14604`):
- **Topological box geometry**: `RegionsAdjacent` (`main.tex:1086-1087`), exact `closure` and
  `interior` characterizations of dyadic boxes `DiscPoint.cellProj`, and open-orthant cube
  containment for `CompressedQuadtree.geomRegion`.
- **Repaired Lemmas `lem:adj1` and `lem:adj2`** (`main.tex:1091-1127`):
  `card_compressed_geomRegion_adj_leaf_le` (`≤ 3^{D-1}`) and
  `card_compressed_geomRegion_adj_compressed_le` (`≤ 3^{D-1}`) prove the sharp geometric adjacency
  bounds using compressed regions `T.geomRegion ν` (`rg(ν)`) for `ν ∈ T.nodes`. (Disproofs of the
  literal `𝒞_x(ν)` statements live in `AdjacencyCounterexamples.lean`.)
- **Refined multi-orthant roots and exact `d_2` optimality lemmas**:
  - `refRoots D M` (`4^{D-1}` roots in `{-2, -1, 0, 1}^{D-1} × {M}`) covering all base nodes and
    all their horizontal neighbors;
  - `discrete_bridge_compressed_mem_cands`: exact discrete bridge adjacency lemma bounding
    compressed-node candidates by `3^{D-1}` (`w ∈ insert ν' ν'.horizNeighborFinset`);
  - `d2_le_of_exterior_highest`, `d2_le_d1_add_d2_of_not_strictDesc`,
    `d2_eq_d1_add_d2_of_bridgeLevel_ge`, `d2_le_of_bridge_compressed_highest`,
    `d2_le_of_root_other_orthant_highest`, and `d2_le_of_horizNeighbor_highest`.
-/

public section

namespace Papers.arxiv_2402_14604

open Cslib.Algorithms.Lean

/-! ### Topological box geometry and `RegionsAdjacent` (`main.tex:1086-1087`) -/

/-- Two regions in `ℝ^{D-1}` are *adjacent* (`main.tex:1086-1087`) if they intersect along their
boundaries (`frontier`) and are disjoint in their interiors (`interior`). -/
def RegionsAdjacent {D : ℕ} (A B : Set (EuclideanSpace ℝ (Fin (D - 1)))) : Prop :=
  (frontier A ∩ frontier B).Nonempty ∧ Disjoint (interior A) (interior B)

theorem regionsAdjacent_iff {D : ℕ} {A B : Set (EuclideanSpace ℝ (Fin (D - 1)))} :
    RegionsAdjacent A B ↔
      (frontier A ∩ frontier B).Nonempty ∧ Disjoint (interior A) (interior B) := by
  rfl

/-- Open dyadic box corresponding to `p.cellProj`. -/
def DiscPoint.cellProjOpen {D : ℕ} (p : DiscPoint D) :
    Set (EuclideanSpace ℝ (Fin (D - 1))) :=
  { x | ∀ r : Fin (D - 1),
    (p.coord r : ℝ) * (2 : ℝ) ^ p.level < x r ∧
    x r < ((p.coord r : ℝ) + 1) * (2 : ℝ) ^ p.level }

theorem DiscPoint.mem_cellProjOpen_iff {D : ℕ} {p : DiscPoint D}
    {x : EuclideanSpace ℝ (Fin (D - 1))} :
    x ∈ p.cellProjOpen ↔ ∀ r : Fin (D - 1),
      (p.coord r : ℝ) * (2 : ℝ) ^ p.level < x r ∧
      x r < ((p.coord r : ℝ) + 1) * (2 : ℝ) ^ p.level := by
  rfl

theorem DiscPoint.cellProjOpen_subset_cellProj {D : ℕ} (p : DiscPoint D) :
    p.cellProjOpen ⊆ p.cellProj := fun _ hx =>
  DiscPoint.mem_cellProj_iff.mpr fun r => by
    have hr := (DiscPoint.mem_cellProjOpen_iff.mp hx) r
    push_cast
    exact ⟨hr.1.le, hr.2.le⟩

theorem DiscPoint.isClosed_cellProj {D : ℕ} (p : DiscPoint D) : IsClosed p.cellProj := by
  have heq : p.cellProj = ⋂ r : Fin (D - 1),
      ({ x : EuclideanSpace ℝ (Fin (D - 1)) | (p.coord r : ℝ) * (2 : ℝ) ^ p.level ≤ x r } ∩
       { x : EuclideanSpace ℝ (Fin (D - 1)) |
         x r ≤ ((p.coord r + 1 : ℤ) : ℝ) * (2 : ℝ) ^ p.level }) := by
    ext x; simp [DiscPoint.mem_cellProj_iff]
  rw [heq]
  refine isClosed_iInter fun r => IsClosed.inter ?_ ?_
  · exact isClosed_le continuous_const (EuclideanSpace.proj r).continuous
  · exact isClosed_le (EuclideanSpace.proj r).continuous continuous_const

theorem DiscPoint.isOpen_cellProjOpen {D : ℕ} (p : DiscPoint D) : IsOpen p.cellProjOpen := by
  have heq : p.cellProjOpen = ⋂ r : Fin (D - 1),
      ({ x : EuclideanSpace ℝ (Fin (D - 1)) | (p.coord r : ℝ) * (2 : ℝ) ^ p.level < x r } ∩
       { x : EuclideanSpace ℝ (Fin (D - 1)) |
         x r < ((p.coord r : ℝ) + 1) * (2 : ℝ) ^ p.level }) := by
    ext x; simp [DiscPoint.mem_cellProjOpen_iff]
  rw [heq]
  refine isOpen_iInter_of_finite fun r => IsOpen.inter ?_ ?_
  · exact isOpen_lt continuous_const (EuclideanSpace.proj r).continuous
  · exact isOpen_lt (EuclideanSpace.proj r).continuous continuous_const

theorem DiscPoint.interior_cellProj_eq {D : ℕ} (p : DiscPoint D) :
    interior p.cellProj = p.cellProjOpen := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    obtain ⟨ε, hε, hball⟩ := hx
    rw [DiscPoint.mem_cellProjOpen_iff]
    intro r
    let e : EuclideanSpace ℝ (Fin (D - 1)) := EuclideanSpace.single r (ε / 2)
    have he_norm : ‖e‖ = ε / 2 := by
      simp [e, hε.le]
    have hplus : x + e ∈ p.cellProj := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, he_norm]
      linarith
    have hminus : x - e ∈ p.cellProj := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, he_norm]
      linarith
    have hp := (DiscPoint.mem_cellProj_iff.mp hplus) r
    have hm := (DiscPoint.mem_cellProj_iff.mp hminus) r
    have her : e r = ε / 2 := by simp [e]
    have h1 : (x + e) r = x r + ε / 2 := by simp [her]
    have h2 : (x - e) r = x r - ε / 2 := by simp [her]
    rw [h1] at hp
    rw [h2] at hm
    push_cast at hp hm
    constructor <;> linarith
  · exact interior_maximal p.cellProjOpen_subset_cellProj p.isOpen_cellProjOpen

theorem DiscPoint.closure_cellProj_eq {D : ℕ} (p : DiscPoint D) :
    closure p.cellProj = p.cellProj :=
  p.isClosed_cellProj.closure_eq

theorem DiscPoint.horizCenter_mem_cellProjOpen {D : ℕ} (p : DiscPoint D) :
    p.toPoincare.horiz ∈ p.cellProjOpen := by
  rw [DiscPoint.mem_cellProjOpen_iff]
  intro r
  have h2 : (0 : ℝ) < (2 : ℝ) ^ p.level := by positivity
  rw [DiscPoint.horiz_toPoincare]
  constructor <;> nlinarith

theorem DiscPoint.closure_cellProjOpen_eq {D : ℕ} (p : DiscPoint D) :
    closure p.cellProjOpen = p.cellProj := by
  apply Set.Subset.antisymm
  · exact closure_minimal p.cellProjOpen_subset_cellProj p.isClosed_cellProj
  · intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    let c := p.toPoincare.horiz
    let t : ℝ := min (1 / 2) (ε / (2 * (‖c - x‖ + 1)))
    have ht_pos : 0 < t := lt_min (by positivity) (div_pos hε (by positivity))
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let y : EuclideanSpace ℝ (Fin (D - 1)) := (1 - t) • x + t • c
    refine ⟨y, ?_, ?_⟩
    · rw [DiscPoint.mem_cellProjOpen_iff]
      intro r
      have hxr := (DiscPoint.mem_cellProj_iff.mp hx) r
      have hcr := (DiscPoint.mem_cellProjOpen_iff.mp p.horizCenter_mem_cellProjOpen) r
      have hyr : y r = (1 - t) * x r + t * c r := by simp [y]
      rw [hyr]
      push_cast at hxr
      constructor <;> nlinarith
    · rw [dist_comm, dist_eq_norm]
      have hsub : y - x = t • (c - x) := by
        simp only [y]; module
      rw [hsub, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have ht_le : t ≤ ε / (2 * (‖c - x‖ + 1)) := min_le_right _ _
      have hden : 0 < ‖c - x‖ + 1 := by positivity
      calc t * ‖c - x‖ ≤ (ε / (2 * (‖c - x‖ + 1))) * ‖c - x‖ :=
            mul_le_mul_of_nonneg_right ht_le (norm_nonneg _)
        _ < (ε / (2 * (‖c - x‖ + 1))) * (‖c - x‖ + 1) := by
            apply mul_lt_mul_of_pos_left (by linarith) (div_pos hε (by positivity))
        _ = ε / 2 := by field_simp
        _ < ε := half_lt_self hε

/-- If two open dyadic boxes intersect and `p.level ≤ q.level`, then `q` is an ancestor-or-equal
of `p`. -/
theorem isAncestorOrEq_of_cellProjOpen_inter {D : ℕ} {p q : DiscPoint D}
    {x : EuclideanSpace ℝ (Fin (D - 1))}
    (hp : x ∈ p.cellProjOpen) (hq : x ∈ q.cellProjOpen) (hlev : p.level ≤ q.level) :
    DiscPoint.IsAncestorOrEq q p := by
  rw [DiscPoint.isAncestorOrEq_iff]
  refine ⟨hlev, ?_⟩
  set k := (q.level - p.level).toNat
  have hk_eq : q.level = p.level + (k : ℤ) := by omega
  have h2p : (0 : ℝ) < (2 : ℝ) ^ p.level := by positivity
  have h2q : (2 : ℝ) ^ q.level = (2 : ℝ) ^ p.level * ((2 ^ k : ℕ) : ℝ) := by
    rw [hk_eq, zpow_add₀ two_ne_zero]; push_cast; rfl
  ext r
  · rw [DiscPoint.ancestor_coord]
    have hpr := (DiscPoint.mem_cellProjOpen_iff.mp hp) r
    have hqr := (DiscPoint.mem_cellProjOpen_iff.mp hq) r
    rw [h2q] at hqr
    have hlt1 : (q.coord r : ℝ) * ((2 ^ k : ℕ) : ℝ) < (p.coord r : ℝ) + 1 := by
      nlinarith
    have hlt2 : (p.coord r : ℝ) < ((q.coord r : ℝ) + 1) * ((2 ^ k : ℕ) : ℝ) := by
      nlinarith
    have hi1 : q.coord r * (2 ^ k : ℤ) < p.coord r + 1 := by exact_mod_cast hlt1
    have hi2 : p.coord r < (q.coord r + 1) * (2 ^ k : ℤ) := by exact_mod_cast hlt2
    have hpow : (0 : ℤ) < (2 ^ k : ℤ) := by positivity
    have hge : q.coord r ≤ p.coord r / (2 ^ k : ℤ) :=
      (Int.le_ediv_iff_mul_le hpow).mpr (by linarith)
    have hlt : p.coord r / (2 ^ k : ℤ) < q.coord r + 1 :=
      (Int.ediv_lt_iff_lt_mul hpow).mpr (by linarith)
    omega
  · simp [k]; omega

/-- Same-level dyadic boxes with nonempty intersection have `horizDist ≤ 1`. -/
theorem horizDist_le_one_of_cellProj_inter {D : ℕ} {p q : DiscPoint D}
    (hlev : p.level = q.level) (hne : (p.cellProj ∩ q.cellProj).Nonempty) :
    DiscPoint.horizDist p q ≤ 1 := by
  obtain ⟨x, hxp, hxq⟩ := hne
  rw [DiscPoint.horizDist_le_iff]
  intro r
  have hpr := (DiscPoint.mem_cellProj_iff.mp hxp) r
  have hqr := (DiscPoint.mem_cellProj_iff.mp hxq) r
  rw [← hlev] at hqr
  push_cast at hpr hqr
  have h2 : (0 : ℝ) < (2 : ℝ) ^ p.level := by positivity
  have h1 : (p.coord r : ℝ) ≤ (q.coord r : ℝ) + 1 := by nlinarith
  have h2' : (q.coord r : ℝ) ≤ (p.coord r : ℝ) + 1 := by nlinarith
  have hi1 : p.coord r ≤ q.coord r + 1 := by exact_mod_cast h1
  have hi2 : q.coord r ≤ p.coord r + 1 := by exact_mod_cast h2'
  omega

/-- Two incomparable dyadic boxes have disjoint open interiors. -/
theorem disjoint_cellProjOpen_of_incomparable {D : ℕ} {p q : DiscPoint D}
    (h1 : ¬ DiscPoint.IsAncestorOrEq p q) (h2 : ¬ DiscPoint.IsAncestorOrEq q p) :
    Disjoint p.cellProjOpen q.cellProjOpen := by
  rw [Set.disjoint_left]
  intro x hxp hxq
  rcases le_total p.level q.level with hle | hle
  · exact h2 (isAncestorOrEq_of_cellProjOpen_inter hxp hxq hle)
  · exact h1 (isAncestorOrEq_of_cellProjOpen_inter hxq hxp hle)

/-! ### Open-orthant cubes and geometric-region adjacency -/

/-- Open axis-aligned orthant cube of side `ε` anchored at `x` in sign direction `σ`. -/
def orthantCube {D : ℕ} (x : EuclideanSpace ℝ (Fin (D - 1)))
    (σ : Fin (D - 1) → Bool) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin (D - 1))) :=
  { y | ∀ r : Fin (D - 1),
    if σ r then x r < y r ∧ y r < x r + ε else x r - ε < y r ∧ y r < x r }

theorem orthantCube_nonempty {D : ℕ} (x : EuclideanSpace ℝ (Fin (D - 1)))
    (σ : Fin (D - 1) → Bool) {ε : ℝ} (hε : 0 < ε) :
    (orthantCube x σ ε).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun r => if σ r then x r + ε / 2 else x r - ε / 2), fun r => ?_⟩
  cases h : σ r <;> simp only [h, ↓reduceIte, Bool.false_eq_true] <;>
    constructor <;> linarith

theorem orthantCube_mono {D : ℕ} {x : EuclideanSpace ℝ (Fin (D - 1))}
    {σ : Fin (D - 1) → Bool} {ε₁ ε₂ : ℝ} (hle : ε₁ ≤ ε₂) :
    orthantCube x σ ε₁ ⊆ orthantCube x σ ε₂ := by
  intro y hy r
  have hr := hy r
  cases h : σ r <;> simp only [h, ↓reduceIte, Bool.false_eq_true] at hr ⊢ <;>
    exact ⟨by linarith, by linarith⟩

/-- Every point in `closure (p.cellProj \ c.cellProj)` has a small open-orthant cube contained
inside `p.cellProjOpen \ c.cellProj`. -/
private theorem exists_orthantCube_subset_diff {D : ℕ} {p c : DiscPoint D}
    {x : EuclideanSpace ℝ (Fin (D - 1))}
    (hx : x ∈ closure (p.cellProj \ c.cellProj)) :
    ∃ (σ : Fin (D - 1) → Bool) (ε : ℝ),
      0 < ε ∧ orthantCube x σ ε ⊆ p.cellProjOpen \ c.cellProj := by
  -- Collect all nonzero coordinate gaps from `x r` to the 4 endpoints of `p` and `c`.
  let loP : Fin (D - 1) → ℝ := fun r => (p.coord r : ℝ) * (2 : ℝ) ^ p.level
  let hiP : Fin (D - 1) → ℝ := fun r => ((p.coord r : ℝ) + 1) * (2 : ℝ) ^ p.level
  let loC : Fin (D - 1) → ℝ := fun r => (c.coord r : ℝ) * (2 : ℝ) ^ c.level
  let hiC : Fin (D - 1) → ℝ := fun r => ((c.coord r : ℝ) + 1) * (2 : ℝ) ^ c.level
  let gap1 (a b : ℝ) : ℝ := if a = b then 1 else |a - b|
  have hgap1_pos : ∀ a b, 0 < gap1 a b := fun a b => by
    unfold gap1; split_ifs with h
    · norm_num
    · exact abs_pos.mpr (sub_ne_zero.mpr h)
  have hgap1_le : ∀ a b, a ≠ b → gap1 a b = |a - b| := fun a b h => by
    unfold gap1; simp [h]
  let coordGap (r : Fin (D - 1)) : ℝ :=
    min (min (gap1 (x r) (loP r)) (gap1 (x r) (hiP r)))
        (min (gap1 (x r) (loC r)) (gap1 (x r) (hiC r)))
  have hcoordGap_pos : ∀ r, 0 < coordGap r := fun r =>
    lt_min (lt_min (hgap1_pos _ _) (hgap1_pos _ _)) (lt_min (hgap1_pos _ _) (hgap1_pos _ _))
  have hneU : (Finset.univ : Finset (Option (Fin (D - 1)))).Nonempty := ⟨none, Finset.mem_univ none⟩
  let δ : ℝ := Finset.univ.inf' hneU
    (fun o => match o with | none => 1 | some r => coordGap r)
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hneU).mpr fun o _ => by
    cases o with
    | none => norm_num
    | some r => exact hcoordGap_pos r
  have hδ_le : ∀ r, δ ≤ coordGap r := fun r =>
    Finset.inf'_le (f := fun o => match o with | none => 1 | some r => coordGap r)
      (Finset.mem_univ (some r))
  -- Step 1: find `y ∈ p.cellProj \ c.cellProj` inside `Metric.ball x (δ / 2)`.
  obtain ⟨y, hy_diff, hy_dist⟩ := Metric.mem_closure_iff.mp hx (δ / 2) (half_pos hδ_pos)
  -- Step 2: perturb `y` into the open set `p.cellProjOpen \ c.cellProj ∩ Metric.ball x (δ / 2)`.
  have hU_open : IsOpen ((c.cellProj)ᶜ ∩ Metric.ball x (δ / 2)) :=
    c.isClosed_cellProj.isOpen_compl.inter Metric.isOpen_ball
  have hy_U : y ∈ (c.cellProj)ᶜ ∩ Metric.ball x (δ / 2) :=
    ⟨hy_diff.2, by simpa [Metric.mem_ball, dist_comm] using hy_dist⟩
  have hy_cl : y ∈ closure p.cellProjOpen := by
    rw [p.closure_cellProjOpen_eq]; exact hy_diff.1
  obtain ⟨y', hy'_U, hy'_open⟩ := mem_closure_iff.mp hy_cl _ hU_open hy_U
  -- Step 3: perturb `y'` slightly off every coordinate hyperplane `{z | z r = x r}`.
  have hV_open : IsOpen (p.cellProjOpen ∩ ((c.cellProj)ᶜ ∩ Metric.ball x (δ / 2))) :=
    p.isOpen_cellProjOpen.inter hU_open
  obtain ⟨η, hη_pos, hη_ball⟩ := Metric.isOpen_iff.mp hV_open y' ⟨hy'_open, hy'_U⟩
  let step : ℝ := η / (2 * ((D : ℝ) + 1))
  have hstep_pos : 0 < step := div_pos hη_pos (by positivity)
  let z : EuclideanSpace ℝ (Fin (D - 1)) :=
    WithLp.toLp 2 fun r => if y' r = x r then y' r + step else y' r
  have hz_dist : dist z y' < η := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have hsum : ∑ r : Fin (D - 1), ‖(z - y') r‖ ^ 2 ≤ ((D : ℝ)) * step ^ 2 := by
      have hterm : ∀ r : Fin (D - 1), ‖(z - y') r‖ ^ 2 ≤ step ^ 2 := fun r => by
        have hdiff : (z - y') r = if y' r = x r then step else 0 := by
          simp only [PiLp.sub_apply, z]; split_ifs <;> ring
        rw [hdiff]
        split_ifs
        · rw [Real.norm_of_nonneg hstep_pos.le]
        · simp only [norm_zero, zero_pow two_ne_zero]; positivity
      calc ∑ r : Fin (D - 1), ‖(z - y') r‖ ^ 2
          ≤ ∑ _r : Fin (D - 1), step ^ 2 := Finset.sum_le_sum fun r _ => hterm r
        _ = ((D - 1 : ℕ) : ℝ) * step ^ 2 := by simp
        _ ≤ (D : ℝ) * step ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast Nat.sub_le D 1
    have hsq : ((D : ℝ)) * step ^ 2 < η ^ 2 := by
      have hD1 : (0 : ℝ) < (D : ℝ) + 1 := by positivity
      have hstep_sq : step ^ 2 = η ^ 2 / (4 * ((D : ℝ) + 1) ^ 2) := by
        dsimp only [step]; rw [div_pow]; ring
      rw [hstep_sq]
      have hlt : (D : ℝ) < 4 * ((D : ℝ) + 1) ^ 2 := by nlinarith
      have hdiv : (D : ℝ) / (4 * ((D : ℝ) + 1) ^ 2) < 1 :=
        (div_lt_one (by positivity)).mpr hlt
      calc (D : ℝ) * (η ^ 2 / (4 * ((D : ℝ) + 1) ^ 2))
          = ((D : ℝ) / (4 * ((D : ℝ) + 1) ^ 2)) * η ^ 2 := by ring
        _ < 1 * η ^ 2 := mul_lt_mul_of_pos_right hdiv (sq_pos_of_pos hη_pos)
        _ = η ^ 2 := one_mul _
    exact (Real.sqrt_lt' hη_pos).mpr (lt_of_le_of_lt hsum hsq)
  have hz_mem := hη_ball hz_dist
  have hz_ne : ∀ r, z r ≠ x r := fun r => by
    simp only [z]
    split_ifs with heq
    · linarith
    · exact heq
  have hz_coord_lt : ∀ r, |z r - x r| < δ / 2 := fun r => by
    have hle : |z r - x r| ≤ dist z x := by
      rw [dist_eq_norm]
      exact Real.norm_eq_abs (z r - x r) ▸ PiLp.norm_apply_le (z - x) r
    exact lt_of_le_of_lt hle (Metric.mem_ball.mp hz_mem.2.2)
  -- Step 4: sign vector `σ` gives `orthantCube x σ (δ / 2) ⊆ p.cellProjOpen \ c.cellProj`.
  let σ : Fin (D - 1) → Bool := fun r => decide (x r < z r)
  refine ⟨σ, δ / 2, half_pos hδ_pos, fun w hw => ?_⟩
  -- Key transfer lemma: for any boundary value `b` with `b ≠ x r → δ ≤ |x r - b|`,
  -- `w r` and `z r` have the exact same strict comparisons against `b`.
  have hsame : ∀ (r : Fin (D - 1)) (b : ℝ),
      (x r ≠ b → δ ≤ |x r - b|) →
      (b < z r → b < w r) ∧ (z r < b → w r < b) := by
    intro r b hb
    have hwr := hw r
    have hzr := hz_coord_lt r
    have hzne := hz_ne r
    by_cases hpos : x r < z r
    · have hσ : σ r = true := decide_eq_true hpos
      simp only [hσ, ↓reduceIte] at hwr
      have hz_bd : z r < x r + δ / 2 := by linarith [(abs_lt.mp hzr).2]
      constructor
      · intro hbz
        by_cases hxb : x r = b
        · linarith
        · have hgap := hb hxb
          rcases le_or_gt b (x r) with hle | hgt
          · linarith
          · rw [abs_of_neg (by linarith)] at hgap; linarith
      · intro hzb
        by_cases hxb : x r = b
        · linarith
        · have hgap := hb hxb
          rcases le_or_gt (x r) b with hle | hgt
          · rw [abs_of_neg (by linarith)] at hgap; linarith
          · linarith
    · have hσ : σ r = false := decide_eq_false hpos
      simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hwr
      have hz_lt : z r < x r := lt_of_le_of_ne (not_lt.mp hpos) hzne
      have hz_bd : x r - δ / 2 < z r := by linarith [(abs_lt.mp hzr).1]
      constructor
      · intro hbz
        by_cases hxb : x r = b
        · linarith
        · have hgap := hb hxb
          rcases le_or_gt b (x r) with hle | hgt
          · rw [abs_of_pos (by linarith)] at hgap; linarith
          · linarith
      · intro hzb
        by_cases hxb : x r = b
        · linarith
        · have hgap := hb hxb
          rcases le_or_gt (x r) b with hle | hgt
          · linarith
          · rw [abs_of_pos (by linarith)] at hgap; linarith
  refine ⟨?_, ?_⟩
  · rw [DiscPoint.mem_cellProjOpen_iff]
    intro r
    have hzp := (DiscPoint.mem_cellProjOpen_iff.mp hz_mem.1) r
    have hlo := (hsame r (loP r) fun hne => by
      have := hδ_le r
      have h1 : coordGap r ≤ gap1 (x r) (loP r) :=
        (min_le_left _ _).trans (min_le_left _ _)
      rw [hgap1_le _ _ hne] at h1; linarith).1 hzp.1
    have hhi := (hsame r (hiP r) fun hne => by
      have := hδ_le r
      have h1 : coordGap r ≤ gap1 (x r) (hiP r) :=
        (min_le_left _ _).trans (min_le_right _ _)
      rw [hgap1_le _ _ hne] at h1; linarith).2 hzp.2
    exact ⟨hlo, hhi⟩
  · intro hwc
    apply hz_mem.2.1
    rw [DiscPoint.mem_cellProj_iff]
    intro r
    have hwcr := (DiscPoint.mem_cellProj_iff.mp hwc) r
    push_cast at hwcr ⊢
    constructor
    · by_contra hlt; push Not at hlt
      have := (hsame r (loC r) fun hne => by
        have := hδ_le r
        have h1 : coordGap r ≤ gap1 (x r) (loC r) :=
          (min_le_right _ _).trans (min_le_left _ _)
        rw [hgap1_le _ _ hne] at h1; linarith).2 hlt
      linarith
    · by_contra hlt; push Not at hlt
      have := (hsame r (hiC r) fun hne => by
        have := hδ_le r
        have h1 : coordGap r ≤ gap1 (x r) (hiC r) :=
          (min_le_right _ _).trans (min_le_right _ _)
        rw [hgap1_le _ _ hne] at h1; linarith).1 hlt
      linarith

/-- Every point `x ∈ p.cellProj` has an open-orthant cube inside `p.cellProjOpen`. -/
private theorem exists_orthantCube_subset_cellProjOpen {D : ℕ} {p : DiscPoint D}
    {x : EuclideanSpace ℝ (Fin (D - 1))} (hx : x ∈ p.cellProj) :
    ∃ (σ : Fin (D - 1) → Bool) (ε : ℝ), 0 < ε ∧ orthantCube x σ ε ⊆ p.cellProjOpen := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ p.level := by positivity
  let σ : Fin (D - 1) → Bool := fun r =>
    decide (x r < ((p.coord r : ℝ) + 1 / 2) * (2 : ℝ) ^ p.level)
  refine ⟨σ, (2 : ℝ) ^ p.level / 2, half_pos h2, fun w hw r => ?_⟩
  have hxr := (DiscPoint.mem_cellProj_iff.mp hx) r
  push_cast at hxr
  have hwr := hw r
  by_cases hlt : x r < ((p.coord r : ℝ) + 1 / 2) * (2 : ℝ) ^ p.level
  · have hσ : σ r = true := decide_eq_true hlt
    simp only [hσ, ↓reduceIte] at hwr
    constructor <;> linarith
  · have hσ : σ r = false := decide_eq_false hlt
    simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hwr
    push Not at hlt
    constructor <;> linarith

/-- Given any anchor `x`, sign vector `σ`, and level `ℓ`, there is a level-`ℓ` dyadic cell `u`
containing `x` and a smaller radius `ε' > 0` such that `orthantCube x σ ε' ⊆ u.cellProjOpen`. -/
private theorem exists_dyadic_cell_containing_orthantCube {D : ℕ}
    (x : EuclideanSpace ℝ (Fin (D - 1))) (σ : Fin (D - 1) → Bool) (ℓ : ℤ) :
    ∃ (u : DiscPoint D) (ε' : ℝ),
      u.level = ℓ ∧ x ∈ u.cellProj ∧ 0 < ε' ∧ orthantCube x σ ε' ⊆ u.cellProjOpen := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  let k : Fin (D - 1) → ℤ := fun r =>
    if σ r then ⌊x r / (2 : ℝ) ^ ℓ⌋ else ⌈x r / (2 : ℝ) ^ ℓ⌉ - 1
  let u : DiscPoint D := { coord := k, level := ℓ }
  let gap : Fin (D - 1) → ℝ := fun r =>
    if σ r then ((k r : ℝ) + 1) * (2 : ℝ) ^ ℓ - x r
    else x r - (k r : ℝ) * (2 : ℝ) ^ ℓ
  have hgap_pos : ∀ r, 0 < gap r := fun r => by
    simp only [gap, k]
    split_ifs
    · have hlt := Int.lt_floor_add_one (x r / (2 : ℝ) ^ ℓ)
      have hmul := (div_lt_iff₀ h2).mp hlt
      linarith
    · have hlt : ((⌈x r / (2 : ℝ) ^ ℓ⌉ - 1 : ℤ) : ℝ) < x r / (2 : ℝ) ^ ℓ := by
        push_cast; linarith [Int.ceil_lt_add_one (x r / (2 : ℝ) ^ ℓ)]
      have hmul := (lt_div_iff₀ h2).mp hlt
      linarith
  have hneU : (Finset.univ : Finset (Option (Fin (D - 1)))).Nonempty := ⟨none, Finset.mem_univ none⟩
  let ε' : ℝ := Finset.univ.inf' hneU
    (fun o => match o with | none => 1 | some r => gap r)
  have hε'_pos : 0 < ε' := (Finset.lt_inf'_iff hneU).mpr fun o _ => by
    cases o with
    | none => norm_num
    | some r => exact hgap_pos r
  refine ⟨u, ε', rfl, ?_, hε'_pos, ?_⟩
  · rw [DiscPoint.mem_cellProj_iff]
    intro r
    simp only [u, k]
    split_ifs
    · have h1 := (le_div_iff₀ h2).mp (Int.floor_le (x r / (2 : ℝ) ^ ℓ))
      have h2' := (div_lt_iff₀ h2).mp (Int.lt_floor_add_one (x r / (2 : ℝ) ^ ℓ))
      push_cast; exact ⟨h1, h2'.le⟩
    · have h1 : ((⌈x r / (2 : ℝ) ^ ℓ⌉ - 1 : ℤ) : ℝ) < x r / (2 : ℝ) ^ ℓ := by
        push_cast; linarith [Int.ceil_lt_add_one (x r / (2 : ℝ) ^ ℓ)]
      have h1' := (lt_div_iff₀ h2).mp h1
      have h2' : x r / (2 : ℝ) ^ ℓ ≤ ((⌈x r / (2 : ℝ) ^ ℓ⌉ - 1 : ℤ) : ℝ) + 1 := by
        push_cast; linarith [Int.le_ceil (x r / (2 : ℝ) ^ ℓ)]
      have h2'' := (div_le_iff₀ h2).mp h2'
      push_cast at h1' h2'' ⊢; exact ⟨h1'.le, h2''⟩
  · intro w hw r
    have hwr := hw r
    have hε'_le : ε' ≤ gap r :=
      Finset.inf'_le (f := fun o => match o with | none => 1 | some r => gap r)
        (Finset.mem_univ (some r))
    simp only [u, gap, k] at hε'_le ⊢
    cases hσ : σ r <;> simp only [hσ, ↓reduceIte, Bool.false_eq_true] at hwr hε'_le ⊢
    · have h2' : x r / (2 : ℝ) ^ ℓ ≤ ((⌈x r / (2 : ℝ) ^ ℓ⌉ - 1 : ℤ) : ℝ) + 1 := by
        push_cast; linarith [Int.le_ceil (x r / (2 : ℝ) ^ ℓ)]
      have h2'' := (div_le_iff₀ h2).mp h2'
      exact ⟨by linarith, by linarith⟩
    · have h1 := (le_div_iff₀ h2).mp (Int.floor_le (x r / (2 : ℝ) ^ ℓ))
      exact ⟨by linarith, by linarith⟩

/-! ### Helper: `nonEmptyChildCount` in terms of `T.points` -/

/-- For any node `ν ∈ T.nodes`, a child `ch` contains a skeleton node iff it contains a point
in `T.points`. -/
theorem CompressedQuadtree.nonEmptyChildCount_eq_points {D : ℕ} (T : CompressedQuadtree D)
    {ν : DiscPoint D} (hν : ν ∈ T.nodes) :
    T.nonEmptyChildCount ν =
      (ν.childrenFinset.filter fun ch => ∃ p ∈ T.points, DiscPoint.IsAncestorOrEq ch p).card := by
  rw [T.nonEmptyChildCount_eq]
  congr 1
  ext ch
  simp only [Finset.mem_filter, DiscPoint.mem_childrenFinset_iff, DiscPoint.isChild_iff]
  refine and_congr_right fun hpar => ⟨?_, ?_⟩
  · rintro ⟨x, hx_sk, hchx⟩
    have hx_ne_root : x ≠ T.root := by
      intro heq; subst x
      have h1 := (DiscPoint.isAncestorOrEq_iff.mp (T.nodes_sub hν)).1
      have h2 := (DiscPoint.isAncestorOrEq_iff.mp hchx).1
      have h3 : ch.level = ν.level - 1 := by rw [← hpar]; simp
      omega
    obtain ⟨p, hp, hxp⟩ := T.skeleton_nonempty_of_ne_root x hx_sk hx_ne_root
    exact ⟨p, hp, hchx.trans hxp⟩
  · rintro ⟨p, hp, hchp⟩
    exact ⟨p, T.points_subset_skeleton hp, hchp⟩

/-- Every compressed node `ν` of `T` contains at least one point of `T.points`. -/
theorem CompressedQuadtree.exists_point_of_isCompressed {D : ℕ} (T : CompressedQuadtree D)
    {ν : DiscPoint D} (hco : T.IsCompressed ν) :
    ∃ p ∈ T.points, DiscPoint.IsAncestor ν p := by
  have hspec := T.compChild_spec hco
  have hν_mem : ν ∈ T.nodes := (T.isCompressed_iff ν).mp hco |>.1
  have hne : T.compChild ν ≠ T.root := by
    intro heq
    have h1 := (DiscPoint.isAncestorOrEq_iff.mp (T.nodes_sub hν_mem)).1
    have h2 := hspec.2.1.level_lt
    rw [heq] at h2
    omega
  obtain ⟨p, hp, hcp⟩ := T.skeleton_nonempty_of_ne_root _ hspec.1 hne
  exact ⟨p, hp,
    (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp
      ((DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr
        (Or.inr hspec.2.1)).trans hcp)).resolve_left
      (fun h => by
        have l1 := hspec.2.1.level_lt
        have l2 := (DiscPoint.isAncestorOrEq_iff.mp hcp).1
        rw [← h] at l2; omega)⟩

/-! ### Repaired Lemmas `lem:adj1` and `lem:adj2` (`main.tex:1091-1127`) -/

/-- Exact refinement condition from `main.tex:1071-1078`: `T'` is a compressed quadtree on the same
root (or any root covering a refined region) containing every node of `T` inside `subtree(T'.root)`
together with all horizontal neighbors (inside `subtree(T'.root)`) of every nonempty node of `T`. -/
def IsRefinementOf {D : ℕ} (T' T : CompressedQuadtree D) : Prop :=
  (∀ u ∈ T.nodes, DiscPoint.IsAncestorOrEq T'.root u → u ∈ T'.nodes) ∧
  (∀ u ∈ T.nodes, (∃ p ∈ T.points, DiscPoint.IsAncestorOrEq u p) →
    ∀ w ∈ u.horizNeighborFinset, DiscPoint.IsAncestorOrEq T'.root w → w ∈ T'.nodes)

theorem isRefinementOf_iff {D : ℕ} {T' T : CompressedQuadtree D} :
    IsRefinementOf T' T ↔
      (∀ u ∈ T.nodes, DiscPoint.IsAncestorOrEq T'.root u → u ∈ T'.nodes) ∧
      (∀ u ∈ T.nodes, (∃ p ∈ T.points, DiscPoint.IsAncestorOrEq u p) →
        ∀ w ∈ u.horizNeighborFinset, DiscPoint.IsAncestorOrEq T'.root w → w ∈ T'.nodes) := by
  rfl

/-- Core geometric adjacency lemma: for any compressed node `ν ∈ T.nodes` whose compressed region
`T.geomRegion ν` is adjacent to `T'.geomRegion ν'` (for a leaf or compressed node `ν'` of a
refinement `T'`), there exists `w ∈ insert ν' ν'.horizNeighborFinset` lying in `T.discRegion ν`. -/
private theorem exists_neighbor_mem_discRegion_of_geomRegion_adj {D : ℕ}
    {T T' : CompressedQuadtree D} (href : IsRefinementOf T' T) {ν' ν : DiscPoint D}
    (hν'_type : T'.IsLeaf ν' ∨ T'.IsCompressed ν')
    (hν_co : T.IsCompressed ν)
    (hadj : RegionsAdjacent (T.geomRegion ν) (T'.geomRegion ν')) :
    ∃ w ∈ insert ν' ν'.horizNeighborFinset, w ∈ T.discRegion ν := by
  have hν'_mem : ν' ∈ T'.nodes :=
    hν'_type.elim (fun h => ((T'.isLeaf_iff ν').mp h).1)
      (fun h => ((T'.isCompressed_iff ν').mp h).1)
  have hν_mem : ν ∈ T.nodes := ((T.isCompressed_iff ν).mp hν_co).1
  have hν_reg : T.geomRegion ν = ν.cellProj \ (T.compChild ν).cellProj :=
    T.geomRegion_of_isCompressed hν_co
  have hsub' : T'.geomRegion ν' ⊆ ν'.cellProj := by
    rcases hν'_type with hleaf | hco'
    · rw [T'.geomRegion_of_isLeaf hleaf]
    · rw [T'.geomRegion_of_isCompressed hco']; exact Set.sdiff_subset
  obtain ⟨⟨x, hxν, hxν'⟩, _⟩ := hadj
  have hxν_cl : x ∈ closure (ν.cellProj \ (T.compChild ν).cellProj) := by
    rw [← hν_reg]; exact hxν.1
  obtain ⟨σ, ε, hε_pos, hcube⟩ := exists_orthantCube_subset_diff hxν_cl
  have hcube' : ∃ (σ' : Fin (D - 1) → Bool) (ε' : ℝ),
      0 < ε' ∧ orthantCube x σ' ε' ⊆ interior (T'.geomRegion ν') := by
    rcases hν'_type with hleaf | hco'
    · have hreg' : T'.geomRegion ν' = ν'.cellProj := T'.geomRegion_of_isLeaf hleaf
      have hx_in : x ∈ ν'.cellProj := by
        have := hxν'.1; rw [hreg', ν'.closure_cellProj_eq] at this; exact this
      obtain ⟨σ', ε', hε', hsub⟩ := exists_orthantCube_subset_cellProjOpen hx_in
      exact ⟨σ', ε', hε', hsub.trans (by rw [hreg', ν'.interior_cellProj_eq])⟩
    · have hreg' : T'.geomRegion ν' = ν'.cellProj \ (T'.compChild ν').cellProj :=
        T'.geomRegion_of_isCompressed hco'
      have hx_cl' : x ∈ closure (ν'.cellProj \ (T'.compChild ν').cellProj) := by
        rw [← hreg']; exact hxν'.1
      obtain ⟨σ', ε', hε', hsub⟩ := exists_orthantCube_subset_diff hx_cl'
      refine ⟨σ', ε', hε', hsub.trans ?_⟩
      rw [hreg']
      exact interior_maximal (Set.sdiff_subset_sdiff_left ν'.cellProjOpen_subset_cellProj)
        (ν'.isOpen_cellProjOpen.sdiff (T'.compChild ν').isClosed_cellProj)
  rcases le_or_gt ν'.level ν.level with hle | hlt
  · obtain ⟨w, ε₁, hw_lev, hxw, hε₁_pos, hcube_w⟩ :=
      exists_dyadic_cell_containing_orthantCube x σ ν'.level
    have hεm_pos : 0 < min ε ε₁ := lt_min hε_pos hε₁_pos
    obtain ⟨y, hy⟩ := orthantCube_nonempty x σ hεm_pos
    have hy_diff : y ∈ ν.cellProjOpen \ (T.compChild ν).cellProj :=
      hcube (orthantCube_mono (min_le_left _ _) hy)
    have hy_w : y ∈ w.cellProjOpen :=
      hcube_w (orthantCube_mono (min_le_right _ _) hy)
    have hνw : DiscPoint.IsAncestorOrEq ν w :=
      isAncestorOrEq_of_cellProjOpen_inter hy_w hy_diff.1 (by omega)
    have hnot_cc : ¬ DiscPoint.IsAncestorOrEq (T.compChild ν) w := by
      intro hcc
      exact hy_diff.2 (DiscPoint.cellProj_subset_of_isAncestorOrEq hcc
        (w.cellProjOpen_subset_cellProj hy_w))
    have hxν'_box : x ∈ ν'.cellProj :=
      closure_minimal hsub' ν'.isClosed_cellProj hxν'.1
    have hhd : DiscPoint.horizDist ν' w ≤ 1 :=
      horizDist_le_one_of_cellProj_inter hw_lev.symm ⟨x, hxν'_box, hxw⟩
    have hw_in : w ∈ insert ν' ν'.horizNeighborFinset := by
      rw [Finset.mem_insert, DiscPoint.mem_horizNeighborFinset_iff]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hhd with h0 | h1
      · left; exact ((DiscPoint.horizDist_eq_zero_iff hw_lev.symm).mp h0).symm
      · right; exact DiscPoint.isHorizNeighbor_iff_horizDist_eq_one.mpr ⟨hw_lev.symm, h1⟩
    have hw_reg : w ∈ T.discRegion ν :=
      (T.mem_discRegion_of_isCompressed hν_co).mpr ⟨hνw, hnot_cc⟩
    exact ⟨w, hw_in, hw_reg⟩
  · exfalso
    obtain ⟨σ', ε', hε'_pos, hcube_int'⟩ := hcube'
    obtain ⟨u, ε₂, hu_lev, hxu, hε₂_pos, hcube_u⟩ :=
      exists_dyadic_cell_containing_orthantCube x σ' ν.level
    have hεm_pos : 0 < min ε' ε₂ := lt_min hε'_pos hε₂_pos
    obtain ⟨y, hy⟩ := orthantCube_nonempty x σ' hεm_pos
    have hy_int' : y ∈ interior (T'.geomRegion ν') :=
      hcube_int' (orthantCube_mono (min_le_left _ _) hy)
    have hy_u : y ∈ u.cellProjOpen :=
      hcube_u (orthantCube_mono (min_le_right _ _) hy)
    have hy_ν'open : y ∈ ν'.cellProjOpen := by
      rw [← ν'.interior_cellProj_eq]
      exact interior_mono hsub' hy_int'
    have hν'u_anc : DiscPoint.IsAncestor ν' u :=
      (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp
        (isAncestorOrEq_of_cellProjOpen_inter hy_u hy_ν'open (by omega))).resolve_left
        (fun h => by subst h; omega)
    have hroot_u : DiscPoint.IsAncestorOrEq T'.root u :=
      (T'.nodes_sub hν'_mem).trans
        (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hν'u_anc))
    have hxν_box : x ∈ ν.cellProj :=
      closure_minimal Set.sdiff_subset ν.isClosed_cellProj hxν_cl
    have hhd : DiscPoint.horizDist ν u ≤ 1 :=
      horizDist_le_one_of_cellProj_inter hu_lev.symm ⟨x, hxν_box, hxu⟩
    have hu_in_T' : u ∈ T'.nodes := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hhd with h0 | h1
      · have heq : ν = u := (DiscPoint.horizDist_eq_zero_iff hu_lev.symm).mp h0
        rw [← heq] at hroot_u ⊢
        exact href.1 ν hν_mem hroot_u
      · have hnbr : DiscPoint.IsHorizNeighbor ν u :=
          DiscPoint.isHorizNeighbor_iff_horizDist_eq_one.mpr ⟨hu_lev.symm, h1⟩
        obtain ⟨p, hp, hνp⟩ := T.exists_point_of_isCompressed hν_co
        exact href.2 ν hν_mem
          ⟨p, hp, DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hνp)⟩
          u (DiscPoint.mem_horizNeighborFinset_iff.mpr hnbr) hroot_u
    rcases hν'_type with hleaf | hco'
    · exact (T'.isLeaf_iff_no_descendant_nodes hν'_mem).mp hleaf ⟨u, hu_in_T', hν'u_anc⟩
    · have hcc_u : DiscPoint.IsAncestorOrEq (T'.compChild ν') u :=
        (T'.compChild_spec hco').2.2 u hu_in_T' hν'u_anc
      have hy_not_cc : y ∉ (T'.compChild ν').cellProj := by
        have hreg' : T'.geomRegion ν' = ν'.cellProj \ (T'.compChild ν').cellProj :=
          T'.geomRegion_of_isCompressed hco'
        have := interior_subset hy_int'
        rw [hreg'] at this
        exact this.2
      exact hy_not_cc (DiscPoint.cellProj_subset_of_isAncestorOrEq hcc_u
        (u.cellProjOpen_subset_cellProj hy_u))

/-- **Repaired Lemma `lem:adj1` (`main.tex:1091-1095`)**: for every leaf node `ν'` of a refined
compressed quadtree `T'`, the number of compressed nodes `ν` of `T` whose compressed region
`T.geomRegion ν` (`rg(ν)`) is adjacent to `ν'.cellProj` is at most `3 ^ (D - 1)` (`= 2^{O(D)}`). -/
theorem card_compressed_geomRegion_adj_leaf_le {D : ℕ} {T T' : CompressedQuadtree D}
    (href : IsRefinementOf T' T) {ν' : DiscPoint D} (hleaf : T'.IsLeaf ν') :
    (@Finset.filter _ (fun ν => T.IsCompressed ν ∧ RegionsAdjacent (T.geomRegion ν) ν'.cellProj)
      (Classical.decPred _) T.nodes).card ≤ 3 ^ (D - 1) := by
  have hreg' : T'.geomRegion ν' = ν'.cellProj := T'.geomRegion_of_isLeaf hleaf
  let S := @Finset.filter _
    (fun ν => T.IsCompressed ν ∧ RegionsAdjacent (T.geomRegion ν) ν'.cellProj)
    (Classical.decPred _) T.nodes
  let W := insert ν' ν'.horizNeighborFinset
  have hmap : ∀ ν ∈ S, ∃ w ∈ W, w ∈ T.discRegion ν := by
    intro ν hν
    rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hν
    exact exists_neighbor_mem_discRegion_of_geomRegion_adj href (Or.inl hleaf) hν.2.1
      (by rw [hreg']; exact hν.2.2)
  let f : DiscPoint D → DiscPoint D := fun ν =>
    if h : ν ∈ S then Classical.choose (hmap ν h) else ν
  have hf_mem : ∀ ν ∈ S, f ν ∈ W := fun ν hν => by
    simp only [f, hν, ↓reduceDIte]
    exact (Classical.choose_spec (hmap ν hν)).1
  have hf_inj : Set.InjOn f S := by
    intro ν₁ hν₁ ν₂ hν₂ heq
    have hm₁ : ν₁ ∈ S := Finset.mem_coe.mp hν₁
    have hm₂ : ν₂ ∈ S := Finset.mem_coe.mp hν₂
    have h1 := (Classical.choose_spec (hmap ν₁ hm₁)).2
    have h2 := (Classical.choose_spec (hmap ν₂ hm₂)).2
    simp only [f, hm₁, hm₂, ↓reduceDIte] at heq
    rw [heq] at h1
    have hmem₁ := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hm₁).1
    have hmem₂ := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hm₂).1
    have hroot := (T.nodes_sub hmem₁).trans (T.mem_discRegion_iff_deepest.mp h1).2.1
    exact (T.discRegion_partition hroot).unique ⟨hmem₁, h1⟩ ⟨hmem₂, h2⟩
  have hcard_le : S.card ≤ W.card := Finset.card_le_card_of_injOn f hf_mem hf_inj
  have hW_card : W.card ≤ 3 ^ (D - 1) := by
    dsimp only [W]
    have h1 := Finset.card_insert_le ν' ν'.horizNeighborFinset
    have h2 := DiscPoint.card_horizNeighborFinset ν'
    have h3 : 1 ≤ 3 ^ (D - 1) := Nat.one_le_pow _ _ (by omega)
    omega
  exact hcard_le.trans hW_card

/-- **Repaired Lemma `lem:adj2` (`main.tex:1118-1122`)**: for every compressed node `ν'` of a
refined compressed quadtree `T'`, the number of compressed nodes `ν` of `T` whose compressed region
`T.geomRegion ν` (`rg(ν)`) is adjacent to `T'.geomRegion ν'` (`rg(ν')`) is at most `3 ^ (D - 1)`
(`= 2^{O(D)}`). -/
theorem card_compressed_geomRegion_adj_compressed_le {D : ℕ} {T T' : CompressedQuadtree D}
    (href : IsRefinementOf T' T) {ν' : DiscPoint D} (hco' : T'.IsCompressed ν') :
    (@Finset.filter _
      (fun ν => T.IsCompressed ν ∧ RegionsAdjacent (T.geomRegion ν) (T'.geomRegion ν'))
      (Classical.decPred _) T.nodes).card ≤ 3 ^ (D - 1) := by
  let S := @Finset.filter _
    (fun ν => T.IsCompressed ν ∧ RegionsAdjacent (T.geomRegion ν) (T'.geomRegion ν'))
    (Classical.decPred _) T.nodes
  let W := insert ν' ν'.horizNeighborFinset
  have hmap : ∀ ν ∈ S, ∃ w ∈ W, w ∈ T.discRegion ν := by
    intro ν hν
    rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hν
    exact exists_neighbor_mem_discRegion_of_geomRegion_adj href (Or.inr hco') hν.2.1 hν.2.2
  let f : DiscPoint D → DiscPoint D := fun ν =>
    if h : ν ∈ S then Classical.choose (hmap ν h) else ν
  have hf_mem : ∀ ν ∈ S, f ν ∈ W := fun ν hν => by
    simp only [f, hν, ↓reduceDIte]
    exact (Classical.choose_spec (hmap ν hν)).1
  have hf_inj : Set.InjOn f S := by
    intro ν₁ hν₁ ν₂ hν₂ heq
    have hm₁ : ν₁ ∈ S := Finset.mem_coe.mp hν₁
    have hm₂ : ν₂ ∈ S := Finset.mem_coe.mp hν₂
    have h1 := (Classical.choose_spec (hmap ν₁ hm₁)).2
    have h2 := (Classical.choose_spec (hmap ν₂ hm₂)).2
    simp only [f, hm₁, hm₂, ↓reduceDIte] at heq
    rw [heq] at h1
    have hmem₁ := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hm₁).1
    have hmem₂ := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hm₂).1
    have hroot := (T.nodes_sub hmem₁).trans (T.mem_discRegion_iff_deepest.mp h1).2.1
    exact (T.discRegion_partition hroot).unique ⟨hmem₁, h1⟩ ⟨hmem₂, h2⟩
  have hcard_le : S.card ≤ W.card := Finset.card_le_card_of_injOn f hf_mem hf_inj
  have hW_card : W.card ≤ 3 ^ (D - 1) := by
    dsimp only [W]
    have h1 := Finset.card_insert_le ν' ν'.horizNeighborFinset
    have h2 := DiscPoint.card_horizNeighborFinset ν'
    have h3 : 1 ≤ 3 ^ (D - 1) := Nat.one_le_pow _ _ (by omega)
    omega
  exact hcard_le.trans hW_card

/-! ### Refined multi-orthant roots `refRoots` and exact `d_2` optimality lemmas -/

/-- The `4^{D-1}` refined root cells `{-2, -1, 0, 1}^{D-1} × {M}` at level `M`, containing every
orthant root in `orthantRoots D M` together with all horizontal neighbors of every node inside
those orthant trees. -/
def refRoots (D : ℕ) (M : ℤ) : Finset (DiscPoint D) :=
  Finset.univ.image fun σ : Fin (D - 1) → Fin 4 =>
    { coord := fun r => (σ r : ℤ) - 2, level := M }

theorem card_refRoots (D : ℕ) (M : ℤ) : (refRoots D M).card = 4 ^ (D - 1) := by
  unfold refRoots
  rw [Finset.card_image_of_injective]
  · simp
  · intro σ₁ σ₂ h
    funext r
    have hr := congrArg (fun p => p.coord r) h
    dsimp only at hr
    apply Fin.ext
    omega

theorem refRoots_level {D : ℕ} {M : ℤ} {r : DiscPoint D} (hr : r ∈ refRoots D M) :
    r.level = M := by
  rw [refRoots, Finset.mem_image] at hr
  obtain ⟨_, -, rfl⟩ := hr
  rfl

theorem mem_refRoots_iff {D : ℕ} {M : ℤ} {r : DiscPoint D} :
    r ∈ refRoots D M ↔ r.level = M ∧ ∀ i : Fin (D - 1), -2 ≤ r.coord i ∧ r.coord i ≤ 1 := by
  rw [refRoots, Finset.mem_image]
  constructor
  · rintro ⟨σ, -, rfl⟩
    refine ⟨rfl, fun i => ?_⟩
    have hi := (σ i).isLt
    dsimp only
    omega
  · rintro ⟨hlev, hcoord⟩
    refine ⟨fun i => ⟨(r.coord i + 2).toNat, by have := hcoord i; omega⟩, Finset.mem_univ _, ?_⟩
    ext i
    · have := hcoord i; dsimp only; omega
    · exact hlev.symm

theorem orthantRoots_subset_refRoots (D : ℕ) (M : ℤ) :
    orthantRoots D M ⊆ refRoots D M := by
  intro r hr
  obtain ⟨hlev, hcoord⟩ := mem_orthantRoots_iff.mp hr
  rw [mem_refRoots_iff]
  refine ⟨hlev, fun i => ?_⟩
  rcases hcoord i with h0 | hm1 <;> omega

/-- Every horizontal neighbor `w` of any cell `u` lying under an orthant root `r ∈ orthantRoots D M`
has its level-`M` ancestor in `refRoots D M`. -/
theorem horizNeighbor_ancestor_mem_refRoots {D : ℕ} {M : ℤ} {r u w : DiscPoint D}
    (hr : r ∈ orthantRoots D M) (hru : DiscPoint.IsAncestorOrEq r u)
    (hnbr : DiscPoint.IsHorizNeighbor u w) :
    w.ancestor (M - w.level).toNat ∈ refRoots D M := by
  obtain ⟨hr_lev, hcoord⟩ := mem_orthantRoots_iff.mp hr
  have hu_lev : u.level ≤ M := hr_lev ▸ (DiscPoint.isAncestorOrEq_iff.mp hru).1
  have hw_lev : w.level = u.level := hnbr.1.symm
  have hru_eq : u.ancestor (M - u.level).toNat = r := by
    have := (DiscPoint.isAncestorOrEq_iff.mp hru).2
    rwa [hr_lev] at this
  have hhd : DiscPoint.horizDist r (w.ancestor (M - w.level).toNat) ≤ 1 := by
    rw [← hru_eq, hw_lev]
    exact horizDist_ancestor_le_one_of_horizNeighbor hnbr (M - u.level).toNat
  rw [mem_refRoots_iff]
  refine ⟨by simp; omega, fun i => ?_⟩
  have hi := (DiscPoint.horizDist_le_iff.mp hhd) i
  rcases hcoord i with h0 | hm1 <;> omega

/-- Common-descendant ancestor ordering: if `a` and `b` both ancestor `c` with `a.level ≤ b.level`,
then `b.IsAncestorOrEq a`. -/
theorem isAncestorOrEq_of_common_desc {D : ℕ} {c a b : DiscPoint D}
    (ha : DiscPoint.IsAncestorOrEq a c) (hb : DiscPoint.IsAncestorOrEq b c)
    (hle : a.level ≤ b.level) : DiscPoint.IsAncestorOrEq b a := by
  obtain ⟨ha_lev, ha_eq⟩ := DiscPoint.isAncestorOrEq_iff.mp ha
  obtain ⟨hb_lev, hb_eq⟩ := DiscPoint.isAncestorOrEq_iff.mp hb
  rw [DiscPoint.isAncestorOrEq_iff]
  refine ⟨hle, ?_⟩
  have hsum : (a.level - c.level).toNat + (b.level - a.level).toNat =
      (b.level - c.level).toNat := by omega
  rw [← hsum, DiscPoint.ancestor_add, ha_eq] at hb_eq
  exact hb_eq

/-- Strict version of `isAncestorOrEq_of_common_desc`. -/
theorem isAncestor_of_common_desc {D : ℕ} {c a b : DiscPoint D}
    (ha : DiscPoint.IsAncestorOrEq a c) (hb : DiscPoint.IsAncestorOrEq b c)
    (hlt : a.level < b.level) : DiscPoint.IsAncestor b a :=
  (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp
    (isAncestorOrEq_of_common_desc ha hb hlt.le)).resolve_left (fun h => by subst h; omega)

/-- **Exact Discrete Bridge Adjacency Lemma**:
Suppose `r' ∈ T'.discRegion ν'` (`r'.level < ν'.level`), `DiscPoint.IsHorizNeighbor r' r`,
`r ∈ T.discRegion ν` with `r ∉ T.nodes` (so `ν` is a strict ancestor of `r` in `T.nodes`), and `T'`
contains all nodes of `T` and all their horizontal neighbors that lie inside `subtree(T'.root)`.
Then:
1. `ν'.level ≤ ν.level`, and
2. `w := r.ancestor (ν'.level - r.level).toNat` belongs to `insert ν' ν'.horizNeighborFinset` AND
   satisfies `w ∈ T.discRegion ν`. -/
theorem discrete_bridge_compressed_mem_cands {D : ℕ} {T T' : CompressedQuadtree D}
    (hsub_nodes : ∀ u ∈ T.nodes, DiscPoint.IsAncestorOrEq T'.root u → u ∈ T'.nodes)
    (hsub_nbrs : ∀ u ∈ T.nodes, ∀ w ∈ u.horizNeighborFinset,
      DiscPoint.IsAncestorOrEq T'.root w → w ∈ T'.nodes)
    {ν' r' r ν : DiscPoint D}
    (hr'_reg : r' ∈ T'.discRegion ν') (hr'_lt : r'.level < ν'.level)
    (hnbr : DiscPoint.IsHorizNeighbor r' r)
    (hr_reg : r ∈ T.discRegion ν) (hr_not : r ∉ T.nodes) :
    ν'.level ≤ ν.level ∧
    let w := r.ancestor (ν'.level - r.level).toNat
    w ∈ insert ν' ν'.horizNeighborFinset ∧ w ∈ T.discRegion ν := by
  have hdeep' := T'.mem_discRegion_iff_deepest.mp hr'_reg
  have hdeep := T.mem_discRegion_iff_deepest.mp hr_reg
  have hν_strict_r : DiscPoint.IsAncestor ν r :=
    (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp hdeep.2.1).resolve_left
      (fun h => hr_not (h ▸ hdeep.1))
  have hr_lt_ν : r.level < ν.level := hν_strict_r.level_lt
  have hr'_lev_eq : r'.level = r.level := hnbr.1
  -- Step 1: prove `ν'.level ≤ ν.level` by contradiction.
  have hle : ν'.level ≤ ν.level := by
    by_contra hlt; push Not at hlt
    let u := r'.ancestor (ν.level - r'.level).toNat
    have hu_lev : u.level = ν.level := by simp [u]; omega
    have hur' : DiscPoint.IsAncestorOrEq u r' := DiscPoint.isAncestorOrEq_of_ancestor r' _
    have hν'u : DiscPoint.IsAncestor ν' u :=
      isAncestor_of_common_desc hur' hdeep'.2.1 (by omega)
    have hroot_u : DiscPoint.IsAncestorOrEq T'.root u :=
      (T'.nodes_sub hdeep'.1).trans
        (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hν'u))
    -- `u` cannot be in `T'.nodes` (since `r' ∈ T'.discRegion ν'` and `ν'.IsAncestor u`).
    have hu_not : u ∉ T'.nodes := by
      intro hu_in
      have := (DiscPoint.isAncestorOrEq_iff.mp (hdeep'.2.2 u hu_in hur')).1
      omega
    -- Yet `horizDist u ν ≤ 1`, so either `u = ν ∈ T.nodes` or `IsHorizNeighbor ν u`.
    have hν_eq : r.ancestor (ν.level - r.level).toNat = ν :=
      (DiscPoint.isAncestorOrEq_iff.mp hdeep.2.1).2
    have hhd : DiscPoint.horizDist u ν ≤ 1 := by
      rw [← hν_eq]
      dsimp only [u]
      rw [← hr'_lev_eq]
      exact horizDist_ancestor_le_one_of_horizNeighbor hnbr _
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hhd with h0 | h1
    · have heq : u = ν := (DiscPoint.horizDist_eq_zero_iff hu_lev).mp h0
      exact hu_not (heq ▸ hsub_nodes ν hdeep.1 (heq ▸ hroot_u))
    · have hnbr_u : DiscPoint.IsHorizNeighbor ν u :=
        (DiscPoint.isHorizNeighbor_iff_horizDist_eq_one.mpr ⟨hu_lev, h1⟩).symm
      exact hu_not
        (hsub_nbrs ν hdeep.1 u (DiscPoint.mem_horizNeighborFinset_iff.mpr hnbr_u) hroot_u)
  -- Step 2: `w := r.ancestor (ν'.level - r.level).toNat` lies in `T.discRegion ν`.
  refine ⟨hle, ?_, ?_⟩
  · set w := r.ancestor (ν'.level - r.level).toNat
    have hw_lev : w.level = ν'.level := by simp [w]; omega
    have hν'_eq : r'.ancestor (ν'.level - r'.level).toNat = ν' :=
      (DiscPoint.isAncestorOrEq_iff.mp hdeep'.2.1).2
    have hhd : DiscPoint.horizDist ν' w ≤ 1 := by
      rw [← hν'_eq]
      dsimp only [w]
      rw [← hr'_lev_eq]
      exact horizDist_ancestor_le_one_of_horizNeighbor hnbr _
    rw [Finset.mem_insert, DiscPoint.mem_horizNeighborFinset_iff]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hhd with h0 | h1
    · left; exact ((DiscPoint.horizDist_eq_zero_iff hw_lev.symm).mp h0).symm
    · right; exact DiscPoint.isHorizNeighbor_iff_horizDist_eq_one.mpr ⟨hw_lev.symm, h1⟩
  · set w := r.ancestor (ν'.level - r.level).toNat
    have hwr : DiscPoint.IsAncestorOrEq w r := DiscPoint.isAncestorOrEq_of_ancestor r _
    have hw_lev : w.level = ν'.level := by simp [w]; omega
    have hνw : DiscPoint.IsAncestorOrEq ν w :=
      isAncestorOrEq_of_common_desc hwr hdeep.2.1 (by omega)
    rw [T.mem_discRegion_iff_deepest]
    exact ⟨hdeep.1, hνw, fun μ hμ hμw => hdeep.2.2 μ hμ (hμw.trans hwr)⟩

/-- **Exact exterior `d_2` optimality**: if `r ∈ orthantRoots D M`, `q` is exterior to `r` AND to
every horizontal neighbor of `r` at level `M`, and `p, h` both lie in `subtree(r)` with
`p.level ≤ h.level`, then `d2 q h ≤ d2 q p`. -/
theorem d2_le_of_exterior_highest {D : ℕ} {M : ℤ} {r q p h : DiscPoint D}
    (hr_lev : r.level = M)
    (hq_not_r : ¬ DiscPoint.IsAncestorOrEq r q)
    (hq_not_nbr : ∀ w ∈ r.horizNeighborFinset, ¬ DiscPoint.IsAncestorOrEq w q)
    (hrp : DiscPoint.IsAncestorOrEq r p) (hrh : DiscPoint.IsAncestorOrEq r h)
    (hlev_ph : p.level ≤ h.level) :
    d2 q h ≤ d2 q p := by
  by_cases hqr : DiscPoint.IsAncestorOrEq q r
  · have hqp : DiscPoint.IsAncestorOrEq q p := hqr.trans hrp
    have hqh : DiscPoint.IsAncestorOrEq q h := hqr.trans hrh
    rw [d2_comm q h, d2_of_isAncestorOrEq hqh, d2_comm q p, d2_of_isAncestorOrEq hqp]
    have h1 := (DiscPoint.isAncestorOrEq_iff.mp hqp).1
    have h2 := (DiscPoint.isAncestorOrEq_iff.mp hqh).1
    omega
  · -- `q` is incomparable with every `x ∈ subtree(r)`, and `bridgeLevel q x > M`!
    have hincomp : ∀ x, DiscPoint.IsAncestorOrEq r x →
        ¬ DiscPoint.IsAncestorOrEq x q ∧ ¬ DiscPoint.IsAncestorOrEq q x := by
      intro x hrx
      refine ⟨fun hxq => hq_not_r (hrx.trans hxq), fun hqx => ?_⟩
      rcases le_total r.level q.level with hle | hle
      · exact hqr (isAncestorOrEq_of_common_desc hrx hqx hle)
      · exact hq_not_r (isAncestorOrEq_of_common_desc hqx hrx hle)
    have hgt_M : ∀ x, DiscPoint.IsAncestorOrEq r x → M < bridgeLevel q x := by
      intro x hrx
      by_contra hle; push Not at hle
      have hqL : q.level ≤ M := (le_bridgeLevel_left q x).trans hle
      let qM := q.ancestor (M - q.level).toNat
      have hqM_lev : qM.level = M := by simp [qM]; omega
      have hqM_q : DiscPoint.IsAncestorOrEq qM q := DiscPoint.isAncestorOrEq_of_ancestor q _
      have hbl := le_bridgeLevel_left q x
      have hbr := le_bridgeLevel_right q x
      have hrx_eq : x.ancestor (M - x.level).toNat = r := by
        have := (DiscPoint.isAncestorOrEq_iff.mp hrx).2
        rwa [hr_lev] at this
      have hinc := hincomp x hrx
      have hnbr := bridgeLeft_isHorizNeighbor_bridgeRight hinc.1 hinc.2
      have hsumL : (bridgeLevel q x - q.level).toNat + (M - bridgeLevel q x).toNat =
          (M - q.level).toNat := by omega
      have hsumR : (bridgeLevel q x - x.level).toNat + (M - bridgeLevel q x).toNat =
          (M - x.level).toNat := by
        have := (DiscPoint.isAncestorOrEq_iff.mp hrx).1; omega
      have hhd : DiscPoint.horizDist qM r ≤ 1 := by
        rw [← hrx_eq]
        dsimp only [qM]
        rw [← hsumL, ← hsumR, DiscPoint.ancestor_add, DiscPoint.ancestor_add,
          ← bridgeLeft_eq q x, ← bridgeRight_eq q x]
        exact horizDist_ancestor_le_one_of_horizNeighbor hnbr _
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hhd with h0 | h1
      · have heq : qM = r := (DiscPoint.horizDist_eq_zero_iff (by omega)).mp h0
        exact hq_not_r (heq ▸ hqM_q)
      · have hnbr' : DiscPoint.IsHorizNeighbor r qM :=
          (DiscPoint.isHorizNeighbor_iff_horizDist_eq_one.mpr ⟨by omega, h1⟩).symm
        exact hq_not_nbr qM (DiscPoint.mem_horizNeighborFinset_iff.mpr hnbr') hqM_q
    have hinc_p := hincomp p hrp
    have hinc_h := hincomp h hrh
    have hgt_p := hgt_M p hrp
    have hgt_h := hgt_M h hrh
    -- `bridgeLevel q h ≤ bridgeLevel q p` since both are `> M` and `p, h` share `r` at level `M`.
    have hbl_le : bridgeLevel q h ≤ bridgeLevel q p := by
      have hqL := le_bridgeLevel_left q p
      have hhL : h.level ≤ bridgeLevel q p := by
        have := (DiscPoint.isAncestorOrEq_iff.mp hrh).1; omega
      apply bridgeLevel_le_of_horizDist_le_one hqL hhL
      have h1 : (M - p.level).toNat + (bridgeLevel q p - M).toNat =
          (bridgeLevel q p - p.level).toNat := by
        have := (DiscPoint.isAncestorOrEq_iff.mp hrp).1; omega
      have h2 : (M - h.level).toNat + (bridgeLevel q p - M).toNat =
          (bridgeLevel q p - h.level).toNat := by
        have := (DiscPoint.isAncestorOrEq_iff.mp hrh).1; omega
      have hp_eq : p.ancestor (M - p.level).toNat = r := by
        have := (DiscPoint.isAncestorOrEq_iff.mp hrp).2; rwa [hr_lev] at this
      have hh_eq : h.ancestor (M - h.level).toNat = r := by
        have := (DiscPoint.isAncestorOrEq_iff.mp hrh).2; rwa [hr_lev] at this
      rw [← h2, DiscPoint.ancestor_add, hh_eq, ← hp_eq, ← DiscPoint.ancestor_add, h1,
        ← bridgeLeft_eq q p, ← bridgeRight_eq q p]
      exact bridgeLeft_horizDist_bridgeRight_le_one q p
    rw [d2_eq_of_incomparable hinc_h.1 hinc_h.2, d2_eq_of_incomparable hinc_p.1 hinc_p.2]
    have := le_bridgeLevel_left q h
    have := le_bridgeLevel_right q h
    have := le_bridgeLevel_left q p
    have := le_bridgeLevel_right q p
    omega

/-- **Upper `d_2` decomposition for `q` below `ν'` and `p ∉ strictSubtree(ν')`**:
`d2 q p ≤ (ν'.level - q.level).toNat + d2 ν' p`. -/
theorem d2_le_d1_add_d2_of_not_strictDesc {D : ℕ} {ν' q p : DiscPoint D}
    (hν'q : DiscPoint.IsAncestorOrEq ν' q) (hnot : ¬ DiscPoint.IsAncestor ν' p) :
    d2 q p ≤ (ν'.level - q.level).toNat + d2 ν' p := by
  by_cases hpν' : DiscPoint.IsAncestorOrEq p ν'
  · have hqp : DiscPoint.IsAncestorOrEq p q := hpν'.trans hν'q
    rw [d2_of_isAncestorOrEq hqp, d2_of_isAncestorOrEq hpν']
    have h1 := (DiscPoint.isAncestorOrEq_iff.mp hν'q).1
    have h2 := (DiscPoint.isAncestorOrEq_iff.mp hpν').1
    omega
  · have hν'p : ¬ DiscPoint.IsAncestorOrEq ν' p := fun h => by
      rcases DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp h with rfl | hstrict
      · exact hpν' (DiscPoint.isAncestorOrEq_of_ancestor _ 0)
      · exact hnot hstrict
    have hpq : ¬ DiscPoint.IsAncestorOrEq p q := fun h => by
      rcases le_total ν'.level p.level with hle | hle
      · exact hpν' (isAncestorOrEq_of_common_desc hν'q h hle)
      · exact hν'p (isAncestorOrEq_of_common_desc h hν'q hle)
    have hqp : ¬ DiscPoint.IsAncestorOrEq q p := fun h => hν'p (hν'q.trans h)
    rw [d2_eq_of_incomparable hpq hqp, d2_eq_of_incomparable hpν' hν'p]
    have hq_lev := (DiscPoint.isAncestorOrEq_iff.mp hν'q).1
    have hLν' := le_bridgeLevel_left ν' p
    have hLp := le_bridgeLevel_right ν' p
    have hbl_le : bridgeLevel q p ≤ bridgeLevel ν' p := by
      apply bridgeLevel_le_of_horizDist_le_one (by omega) hLp
      have hsum : (ν'.level - q.level).toNat + (bridgeLevel ν' p - ν'.level).toNat =
          (bridgeLevel ν' p - q.level).toNat := by omega
      rw [← hsum, DiscPoint.ancestor_add, (DiscPoint.isAncestorOrEq_iff.mp hν'q).2,
        ← bridgeLeft_eq ν' p, ← bridgeRight_eq ν' p]
      exact bridgeLeft_horizDist_bridgeRight_le_one ν' p
    have := le_bridgeLevel_left q p
    have := le_bridgeLevel_right q p
    omega

/-- **Exact `d_2` equality when `p` is above `ν'` or `bridgeLevel q p ≥ ν'.level`**. -/
theorem d2_eq_d1_add_d2_of_bridgeLevel_ge {D : ℕ} {ν' q p : DiscPoint D}
    (hν'q : DiscPoint.IsAncestorOrEq ν' q) (hnot : ¬ DiscPoint.IsAncestor ν' p)
    (hge : DiscPoint.IsAncestorOrEq p ν' ∨ ν'.level ≤ bridgeLevel q p) :
    d2 q p = (ν'.level - q.level).toNat + d2 ν' p := by
  by_cases hpν' : DiscPoint.IsAncestorOrEq p ν'
  · have hqp : DiscPoint.IsAncestorOrEq p q := hpν'.trans hν'q
    rw [d2_of_isAncestorOrEq hqp, d2_of_isAncestorOrEq hpν']
    have h1 := (DiscPoint.isAncestorOrEq_iff.mp hν'q).1
    have h2 := (DiscPoint.isAncestorOrEq_iff.mp hpν').1
    omega
  · have hν'L : ν'.level ≤ bridgeLevel q p := hge.resolve_left hpν'
    have hν'p : ¬ DiscPoint.IsAncestorOrEq ν' p := fun h => by
      rcases DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp h with rfl | hstrict
      · exact hpν' (DiscPoint.isAncestorOrEq_of_ancestor _ 0)
      · exact hnot hstrict
    have hpq : ¬ DiscPoint.IsAncestorOrEq p q := fun h => by
      rcases le_total ν'.level p.level with hle | hle
      · exact hpν' (isAncestorOrEq_of_common_desc hν'q h hle)
      · exact hν'p (isAncestorOrEq_of_common_desc h hν'q hle)
    have hqp : ¬ DiscPoint.IsAncestorOrEq q p := fun h => hν'p (hν'q.trans h)
    have hle1 := d2_le_d1_add_d2_of_not_strictDesc hν'q hnot
    -- Reverse inequality: `bridgeLevel ν' p ≤ bridgeLevel q p`!
    have hq_lev := (DiscPoint.isAncestorOrEq_iff.mp hν'q).1
    have hLp := le_bridgeLevel_right q p
    have hbl_rev : bridgeLevel ν' p ≤ bridgeLevel q p := by
      apply bridgeLevel_le_of_horizDist_le_one hν'L hLp
      have hsum : (ν'.level - q.level).toNat + (bridgeLevel q p - ν'.level).toNat =
          (bridgeLevel q p - q.level).toNat := by omega
      have heq := (DiscPoint.isAncestorOrEq_iff.mp hν'q).2
      have hL_anc : ν'.ancestor (bridgeLevel q p - ν'.level).toNat = bridgeLeft q p := by
        calc ν'.ancestor (bridgeLevel q p - ν'.level).toNat
            = (q.ancestor (ν'.level - q.level).toNat).ancestor
                (bridgeLevel q p - ν'.level).toNat := by
              rw [heq]
          _ = bridgeLeft q p := by
              rw [← DiscPoint.ancestor_add, hsum, ← bridgeLeft_eq q p]
      rw [hL_anc, ← bridgeRight_eq q p]
      exact bridgeLeft_horizDist_bridgeRight_le_one q p
    rw [d2_eq_of_incomparable hpq hqp, d2_eq_of_incomparable hpν' hν'p] at hle1 ⊢
    have := le_bridgeLevel_left ν' p
    have := le_bridgeLevel_right ν' p
    omega

/-- **Exact `d_2` optimality of `h(T.compChild ν)` across a compressed bridge**:
if `q, p` are incomparable with bridge `(r', r)`, `r.IsAncestorOrEq h`, and `p.level ≤ h.level`,
then `d2 q h ≤ d2 q p`. -/
theorem d2_le_of_bridge_right_highest {D : ℕ} {q p h : DiscPoint D}
    (hpq : ¬ DiscPoint.IsAncestorOrEq p q) (hqp : ¬ DiscPoint.IsAncestorOrEq q p)
    (hrh : DiscPoint.IsAncestorOrEq (bridgeRight q p) h)
    (hlev : p.level ≤ h.level) :
    d2 q h ≤ d2 q p := by
  have hnbr := bridgeLeft_isHorizNeighbor_bridgeRight hpq hqp
  have hL_eq : (bridgeRight q p).level = bridgeLevel q p := bridgeRight_level q p
  have hL'_eq : (bridgeLeft q p).level = bridgeLevel q p := bridgeLeft_level q p
  have hqL := le_bridgeLevel_left q p
  have hhL : h.level ≤ bridgeLevel q p := hL_eq ▸ (DiscPoint.isAncestorOrEq_iff.mp hrh).1
  have hhq : ¬ DiscPoint.IsAncestorOrEq h q := fun h1 => by
    have h2 := hrh.trans h1
    have h3 : (bridgeLeft q p).level = (bridgeRight q p).level := hnbr.1
    have h4 := isAncestorOrEq_of_common_desc (bridgeLeft_isAncestorOrEq q p) h2 h3.le
    have heq := DiscPoint.IsAncestorOrEq.antisymm h4
      (isAncestorOrEq_of_common_desc h2 (bridgeLeft_isAncestorOrEq q p) h3.ge)
    exact hnbr.2.1 heq.symm
  have hqh : ¬ DiscPoint.IsAncestorOrEq q h := fun h1 => by
    have h2 := (bridgeLeft_isAncestorOrEq q p).trans h1
    have h3 : (bridgeLeft q p).level = (bridgeRight q p).level := hnbr.1
    have h4 := isAncestorOrEq_of_common_desc hrh h2 h3.ge
    have heq := DiscPoint.IsAncestorOrEq.antisymm h4
      (isAncestorOrEq_of_common_desc h2 hrh h3.le)
    exact hnbr.2.1 heq
  have hbl_le : bridgeLevel q h ≤ bridgeLevel q p := by
    apply bridgeLevel_le_of_horizDist_le_one hqL hhL
    have heq_h : h.ancestor (bridgeLevel q p - h.level).toNat = bridgeRight q p := by
      have := (DiscPoint.isAncestorOrEq_iff.mp hrh).2
      rwa [hL_eq] at this
    rw [heq_h, ← bridgeLeft_eq q p]
    exact bridgeLeft_horizDist_bridgeRight_le_one q p
  rw [d2_eq_of_incomparable hhq hqh, d2_eq_of_incomparable hpq hqp]
  have := le_bridgeLevel_left q h
  have := le_bridgeLevel_right q h
  have := le_bridgeLevel_right q p
  omega

/-- **Exact `d_2` optimality of `h(r)` from any distinct same-level cell `r'`**:
if `r'.level = r.level`, `r' ≠ r`, `r.IsAncestorOrEq p`, `r.IsAncestorOrEq h`, and
`p.level ≤ h.level`, then `d2 r' h ≤ d2 r' p`. -/
theorem d2_le_of_same_level_other_highest {D : ℕ} {r' r p h : DiscPoint D}
    (hlev_eq : r'.level = r.level) (hne : r' ≠ r)
    (hrp : DiscPoint.IsAncestorOrEq r p) (hrh : DiscPoint.IsAncestorOrEq r h)
    (hlev : p.level ≤ h.level) :
    d2 r' h ≤ d2 r' p := by
  have hincomp : ∀ x, DiscPoint.IsAncestorOrEq r x →
      ¬ DiscPoint.IsAncestorOrEq x r' ∧ ¬ DiscPoint.IsAncestorOrEq r' x := by
    intro x hrx
    refine ⟨fun hxr' => ?_, fun hr'x => ?_⟩
    · have h1 := (DiscPoint.isAncestorOrEq_iff.mp hrx).1
      have h2 := (DiscPoint.isAncestorOrEq_iff.mp hxr').1
      have heq_rx : r = x := by
        have h0 : (r.level - x.level).toNat = 0 := by omega
        have he := (DiscPoint.isAncestorOrEq_iff.mp hrx).2
        rw [h0, DiscPoint.ancestor_zero] at he; exact he.symm
      have heq_xr' : x = r' := by
        have h0 : (x.level - r'.level).toNat = 0 := by omega
        have he := (DiscPoint.isAncestorOrEq_iff.mp hxr').2
        rw [h0, DiscPoint.ancestor_zero] at he; exact he.symm
      exact hne (heq_rx.trans heq_xr').symm
    · have h1 := isAncestorOrEq_of_common_desc hrx hr'x hlev_eq.ge
      have h2 := isAncestorOrEq_of_common_desc hr'x hrx hlev_eq.le
      exact hne (DiscPoint.IsAncestorOrEq.antisymm h1 h2)
  have hinc_p := hincomp p hrp
  have hinc_h := hincomp h hrh
  have hbl_ge : r.level ≤ bridgeLevel r' p := hlev_eq ▸ le_bridgeLevel_left r' p
  have hbl_le : bridgeLevel r' h ≤ bridgeLevel r' p := by
    have hr'L := le_bridgeLevel_left r' p
    have hhL : h.level ≤ bridgeLevel r' p := (DiscPoint.isAncestorOrEq_iff.mp hrh).1.trans hbl_ge
    apply bridgeLevel_le_of_horizDist_le_one hr'L hhL
    have hsum_p : (r.level - p.level).toNat + (bridgeLevel r' p - r.level).toNat =
        (bridgeLevel r' p - p.level).toNat := by
      have := (DiscPoint.isAncestorOrEq_iff.mp hrp).1; omega
    have hsum_h : (r.level - h.level).toNat + (bridgeLevel r' p - r.level).toNat =
        (bridgeLevel r' p - h.level).toNat := by
      have := (DiscPoint.isAncestorOrEq_iff.mp hrh).1; omega
    have hR_eq : h.ancestor (bridgeLevel r' p - h.level).toNat = bridgeRight r' p := by
      calc h.ancestor (bridgeLevel r' p - h.level).toNat
          = (h.ancestor (r.level - h.level).toNat).ancestor (bridgeLevel r' p - r.level).toNat := by
            rw [← DiscPoint.ancestor_add, hsum_h]
        _ = (p.ancestor (r.level - p.level).toNat).ancestor (bridgeLevel r' p - r.level).toNat := by
            rw [(DiscPoint.isAncestorOrEq_iff.mp hrh).2, (DiscPoint.isAncestorOrEq_iff.mp hrp).2]
        _ = bridgeRight r' p := by
            rw [← DiscPoint.ancestor_add, hsum_p, ← bridgeRight_eq r' p]
    rw [hR_eq, ← bridgeLeft_eq r' p]
    exact bridgeLeft_horizDist_bridgeRight_le_one r' p
  rw [d2_eq_of_incomparable hinc_h.1 hinc_h.2, d2_eq_of_incomparable hinc_p.1 hinc_p.2]
  have := le_bridgeLevel_left r' h
  have := le_bridgeLevel_right r' h
  have := le_bridgeLevel_left r' p
  have := le_bridgeLevel_right r' p
  omega

/-- Special case of `d2_le_of_same_level_other_highest` for a horizontal neighbor `w` of `ν'`. -/
theorem d2_le_of_horizNeighbor_highest {D : ℕ} {ν' w p h : DiscPoint D}
    (hnbr : DiscPoint.IsHorizNeighbor ν' w)
    (hwp : DiscPoint.IsAncestorOrEq w p) (hwh : DiscPoint.IsAncestorOrEq w h)
    (hlev : p.level ≤ h.level) :
    d2 ν' h ≤ d2 ν' p :=
  d2_le_of_same_level_other_highest hnbr.1 hnbr.2.1 hwp hwh hlev

end Papers.arxiv_2402_14604
