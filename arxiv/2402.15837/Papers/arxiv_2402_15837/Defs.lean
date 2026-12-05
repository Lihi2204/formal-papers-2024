module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, Jie Xue, "An $O(n \log
   n)$-Time Approximation Scheme for Geometric Many-to-Many Matching", arXiv:2402.15837,
   https://arxiv.org/abs/2402.15837. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Sym.Sym2
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Penalized Formulation for Geometric Many-to-Many Matching

This module defines the geometric many-to-many matching problem in `ℝ^d` under any `L_p`-norm
(`1 ≤ p ≤ ∞`, using `PiLp p (fun _ : Fin d => ℝ)`, which coincides with `EuclideanSpace ℝ (Fin d)`
when `p = 2`), together with the penalized formulation, grids, aspect parameters, and the
fundamental structural lemmas from Sections 2, 3, and 3.4 of `arXiv:2402.15837` (`main.tex`).

## Main definitions

- `LpPoint`: points in `ℝ^d` endowed with the `L_p`-norm (`PiLp p (fun _ : Fin d => ℝ)`).
- `edgeSet`, `edgeLen`, `endpoints`, `edgeCost`, `IsEdgeCover`, `origOpt`: the original geometric
  many-to-many matching problem (`main.tex:172-182, 209-214`).
- `IsApproxNearestForeign`, `exactPhi`, `IsApproxPenalty`: foreign neighbors and exact/approximate
  penalty functions (`main.tex:218-221, 267-273, 719-721`).
- `penCost`, `penOpt`, `IsOptimalPen`: the penalized formulation and subproblems `Prob(R)`
  (`main.tex:275-303, 327`).
- `gridCell1D`, `gridCellIdx1D`, `gridCell`, `gridCellIdx`: axis-parallel grids (`main.tex:243`).
- `phiRatio`, `boxSide`: aspect parameters `Δ_R` and `W_Q` (`main.tex:336, 441`).
- `IndexedPointSet`, `edgesOfIndexList`, `completeToCover`: RAM-faithful indexed point sets and
  linear-time completion to full edge covers.

## Main results

- `completeToCover_exact_spec` (Lemma 3 / `lem-penalized`, `main.tex:282-290`) and
  `penOpt_eq_origOpt_exact`: equivalence of the original and penalized formulations.
- `edgeLen_le_add_pen_of_isOptimalPen` (Fact 4 / `fact-edgelen`, `main.tex:312-323`): every edge
  `(p, q)` in an optimal solution of `Prob(R)` satisfies `|e| ≤ φ(p) + φ(q)`.
- `completeToCover_approx_spec` (Lemma 17, `main.tex:724-735`): completion using `(1 + ε)`-approx
  nearest foreign neighbors.
-/

public section

namespace Papers.arxiv_2402_15837

open scoped ENNReal
open Cslib.Algorithms.Lean

private theorem sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s₁ s₂ : Finset α}
    {f : α → ℝ} (hf : ∀ x ∈ s₁ ∪ s₂, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ (∑ x ∈ s₁, f x) + ∑ x ∈ s₂, f x := by
  have hinter : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x :=
    Finset.sum_nonneg fun x hx => hf x (Finset.mem_union_left _ (Finset.mem_inter.mp hx).1)
  linarith [Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)]

/-! ### Points in `ℝ^d` under the `L_p`-norm -/

/-- A point in `ℝ^d` endowed with the `L_p`-norm (`PiLp p (fun _ : Fin d => ℝ)`). For `p = 2` this
is definitionally `EuclideanSpace ℝ (Fin d)`. -/
public abbrev LpPoint (d : ℕ) (p : ℝ≥0∞) := PiLp p (fun _ : Fin d => ℝ)

/-- Every coordinate difference is bounded above by the `L_p`-distance for any `1 ≤ p ≤ ∞`. -/
theorem abs_sub_le_dist {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (x y : LpPoint d p) (i : Fin d) :
    |x i - y i| ≤ dist x y := by
  simpa [Real.dist_eq] using PiLp.dist_apply_le x y i

/-- The `L_p`-distance is bounded above by the `L_1`-distance for any `1 ≤ p ≤ ∞`. -/
theorem dist_le_sum_abs_sub {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (x y : LpPoint d p) :
    dist x y ≤ ∑ i : Fin d, |x i - y i| := by
  rw [dist_eq_norm]
  let term : Fin d → LpPoint d p := fun i => PiLp.single (β := fun _ : Fin d => ℝ) p i (x i - y i)
  have hsum : x - y = ∑ i : Fin d, term i := by
    ext j
    simp [term, Finset.sum_apply]
  rw [hsum]
  calc ‖∑ i : Fin d, term i‖
      ≤ ∑ i : Fin d, ‖term i‖ := norm_sum_le _ _
    _ = ∑ i : Fin d, |x i - y i| := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change ‖PiLp.single (β := fun _ : Fin d => ℝ) p i (x i - y i)‖ = |x i - y i|
      rw [PiLp.norm_single, Real.norm_eq_abs]

/-- If every coordinate difference is at most `M`, then the `L_p`-distance is at most `d * M`. -/
theorem dist_le_dim_mul_of_forall_abs_sub_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {x y : LpPoint d p} {M : ℝ} (hM : ∀ i : Fin d, |x i - y i| ≤ M) :
    dist x y ≤ (d : ℝ) * M := by
  calc dist x y ≤ ∑ i : Fin d, |x i - y i| := dist_le_sum_abs_sub x y
    _ ≤ ∑ _i : Fin d, M := Finset.sum_le_sum fun i _ => hM i
    _ = (d : ℝ) * M := by simp

/-! ### Combinatorial edges, endpoints, grids, and aspect parameters -/

section CombinatorialDefs

variable {d : ℕ} {p : ℝ≥0∞} {C : Type*}

/-- Every point in `S` has at least one foreign neighbor (a point in `S` of a different color). -/
public def HasForeignNeighbor (S : Finset (LpPoint d p)) (cl : LpPoint d p → C) : Prop :=
  ∀ x ∈ S, ∃ y ∈ S, cl y ≠ cl x

/-- Characterization of `HasForeignNeighbor`. -/
theorem hasForeignNeighbor_iff {S : Finset (LpPoint d p)} {cl : LpPoint d p → C} :
    HasForeignNeighbor S cl ↔ ∀ x ∈ S, ∃ y ∈ S, cl y ≠ cl x := by
  rfl

/-- The unordered edge set `E(S) = {(p, q) : p, q ∈ S, cl(p) ≠ cl(q)}` (`main.tex:173, 211`). -/
public noncomputable def edgeSet (S : Finset (LpPoint d p)) (cl : LpPoint d p → C) :
    Finset (Sym2 (LpPoint d p)) := by
  classical
  exact ((S ×ˢ S).filter (fun xy => cl xy.1 ≠ cl xy.2)).image (fun xy => s(xy.1, xy.2))

/-- Membership characterization for `edgeSet S cl`. -/
theorem mem_edgeSet_iff {S : Finset (LpPoint d p)} {cl : LpPoint d p → C} {x y : LpPoint d p} :
    s(x, y) ∈ edgeSet S cl ↔ x ∈ S ∧ y ∈ S ∧ cl x ≠ cl y := by
  classical
  simp only [edgeSet, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists,
    Sym2.eq_iff]
  constructor
  · rintro ⟨a, b, ⟨⟨ha, hb⟩, hcl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨ha, hb, hcl⟩
    · exact ⟨hb, ha, hcl.symm⟩
  · rintro ⟨hx, hy, hcl⟩
    exact ⟨x, y, ⟨⟨hx, hy⟩, hcl⟩, Or.inl ⟨rfl, rfl⟩⟩

/-- Monotonicity of `edgeSet` under subset inclusion. -/
theorem edgeSet_mono {R S : Finset (LpPoint d p)} {cl : LpPoint d p → C} (hRS : R ⊆ S) :
    edgeSet R cl ⊆ edgeSet S cl := by
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    rw [mem_edgeSet_iff] at he ⊢
    exact ⟨hRS he.1, hRS he.2.1, he.2.2⟩

/-- The set of endpoints `V(E)` of a set of edges `E` (`main.tex:214`). -/
public noncomputable def endpoints (E : Finset (Sym2 (LpPoint d p))) : Finset (LpPoint d p) := by
  classical
  exact E.biUnion (fun e => Sym2.lift ⟨fun x y => ({x, y} : Finset (LpPoint d p)),
    fun x y => Finset.pair_comm x y⟩ e)

/-- Characterization of membership in `endpoints E`. -/
theorem mem_endpoints_iff {E : Finset (Sym2 (LpPoint d p))} {x : LpPoint d p} :
    x ∈ endpoints E ↔ ∃ e ∈ E, x ∈ e := by
  classical
  simp only [endpoints, Finset.mem_biUnion]
  constructor
  · rintro ⟨e, he, hx⟩
    refine ⟨e, he, ?_⟩
    induction e using Sym2.ind with
    | _ a b => simpa using hx
  · rintro ⟨e, he, hx⟩
    refine ⟨e, he, ?_⟩
    induction e using Sym2.ind with
    | _ a b => simpa using hx

/-- The empty edge set has empty endpoint set. -/
@[simp]
theorem endpoints_empty : endpoints (∅ : Finset (Sym2 (LpPoint d p))) = ∅ := by
  classical
  simp [endpoints]

/-- Endpoints distribute over union. -/
theorem endpoints_union (E₁ E₂ : Finset (Sym2 (LpPoint d p))) :
    endpoints (E₁ ∪ E₂) = endpoints E₁ ∪ endpoints E₂ := by
  classical
  ext x
  simp only [mem_endpoints_iff, Finset.mem_union]
  constructor
  · rintro ⟨e, he | he, hx⟩
    · exact Or.inl ⟨e, he, hx⟩
    · exact Or.inr ⟨e, he, hx⟩
  · rintro (⟨e, he, hx⟩ | ⟨e, he, hx⟩)
    · exact ⟨e, Or.inl he, hx⟩
    · exact ⟨e, Or.inr he, hx⟩

/-- Inserting an edge `s(x, y)` inserts `x` and `y` into `endpoints`. -/
theorem endpoints_insert (x y : LpPoint d p) (E : Finset (Sym2 (LpPoint d p))) :
    endpoints (insert s(x, y) E) = insert x (insert y (endpoints E)) := by
  classical
  ext z
  simp only [mem_endpoints_iff, Finset.mem_insert]
  constructor
  · rintro ⟨e, rfl | he, hz⟩
    · rw [Sym2.mem_iff] at hz
      rcases hz with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨e, he, hz⟩)
  · rintro (h | h | ⟨e, he, hz⟩)
    · subst h; exact ⟨s(z, y), Or.inl rfl, Sym2.mem_mk_left z y⟩
    · subst h; exact ⟨s(x, z), Or.inl rfl, Sym2.mem_mk_right x z⟩
    · exact ⟨e, Or.inr he, hz⟩

/-- If `E ⊆ edgeSet S cl`, then all endpoints of `E` lie in `S`. -/
theorem endpoints_subset_of_subset_edgeSet {S : Finset (LpPoint d p)} {cl : LpPoint d p → C}
    {E : Finset (Sym2 (LpPoint d p))} (hE : E ⊆ edgeSet S cl) : endpoints E ⊆ S := by
  intro x hx
  rw [mem_endpoints_iff] at hx
  rcases hx with ⟨e, he, hxe⟩
  have he' := hE he
  induction e using Sym2.ind with
  | _ a b =>
    rw [mem_edgeSet_iff] at he'
    rw [Sym2.mem_iff] at hxe
    rcases hxe with rfl | rfl
    · exact he'.1
    · exact he'.2.1

/-- Monotonicity of `endpoints`. -/
theorem endpoints_mono {E₁ E₂ : Finset (Sym2 (LpPoint d p))} (h : E₁ ⊆ E₂) :
    endpoints E₁ ⊆ endpoints E₂ := by
  intro x hx
  rw [mem_endpoints_iff] at hx ⊢
  rcases hx with ⟨e, he, hxe⟩
  exact ⟨e, h he, hxe⟩

/-- A subset `E ⊆ E(S)` is a feasible geometric many-to-many matching (edge cover) of `S` if
`V(E) = S` (`main.tex:181, 274`). -/
public def IsEdgeCover (S : Finset (LpPoint d p)) (cl : LpPoint d p → C)
    (E : Finset (Sym2 (LpPoint d p))) : Prop :=
  E ⊆ edgeSet S cl ∧ endpoints E = S

/-- Characterization of `IsEdgeCover`. -/
theorem isEdgeCover_iff {S : Finset (LpPoint d p)} {cl : LpPoint d p → C}
    {E : Finset (Sym2 (LpPoint d p))} :
    IsEdgeCover S cl E ↔ E ⊆ edgeSet S cl ∧ endpoints E = S := by
  rfl

/-- Under `HasForeignNeighbor S cl`, the full edge set `edgeSet S cl` is an edge cover of `S`. -/
theorem isEdgeCover_edgeSet {S : Finset (LpPoint d p)} {cl : LpPoint d p → C}
    (hfn : HasForeignNeighbor S cl) : IsEdgeCover S cl (edgeSet S cl) := by
  refine ⟨Finset.Subset.rfl, Finset.Subset.antisymm (endpoints_subset_of_subset_edgeSet
    Finset.Subset.rfl) ?_⟩
  intro x hx
  rw [mem_endpoints_iff]
  obtain ⟨y, hy, hcl⟩ := hfn x hx
  exact ⟨s(x, y), mem_edgeSet_iff.mpr ⟨hx, hy, hcl.symm⟩, Sym2.mem_mk_left x y⟩

/-- A 1-dimensional grid cell `[t * w + k, (t + 1) * w + k)` of `Γ_w(k)` (`main.tex:258`). -/
public def gridCell1D (w k : ℝ) (t : ℤ) : Set ℝ :=
  Set.Ico ((t : ℝ) * w + k) (((t : ℝ) + 1) * w + k)

/-- The 1-dimensional grid cell index `⌊(x - k) / w⌋` containing `x` in `Γ_w(k)`. -/
public noncomputable def gridCellIdx1D (w k x : ℝ) : ℤ :=
  ⌊(x - k) / w⌋

/-- Explicit floor formula for `gridCellIdx1D`. -/
theorem gridCellIdx1D_eq_floor (w k x : ℝ) : gridCellIdx1D w k x = ⌊(x - k) / w⌋ := by
  rfl

/-- For `w > 0`, `x` belongs to `gridCell1D w k t` iff `gridCellIdx1D w k x = t`. -/
theorem mem_gridCell1D_iff {w k x : ℝ} (hw : 0 < w) (t : ℤ) :
    x ∈ gridCell1D w k t ↔ gridCellIdx1D w k x = t := by
  simp only [gridCell1D, gridCellIdx1D, Set.mem_Ico, Int.floor_eq_iff, le_div_iff₀ hw,
    div_lt_iff₀ hw]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- A `d`-dimensional grid cell `∏_i [t_i w + k_i, (t_i + 1) w + k_i)` (`main.tex:258`). -/
public def gridCell (d : ℕ) (p : ℝ≥0∞) (w : ℝ) (offset : Fin d → ℝ) (t : Fin d → ℤ) :
    Set (LpPoint d p) :=
  {x | ∀ i : Fin d, x i ∈ gridCell1D w (offset i) (t i)}

/-- The `d`-dimensional grid cell index of `x` in `Γ_w(offset)`. -/
public noncomputable def gridCellIdx (d : ℕ) (p : ℝ≥0∞) (w : ℝ) (offset : Fin d → ℝ)
    (x : LpPoint d p) : Fin d → ℤ :=
  fun i => gridCellIdx1D w (offset i) (x i)

/-- Coordinate evaluation of `gridCellIdx`. -/
theorem gridCellIdx_apply (w : ℝ) (offset : Fin d → ℝ) (x : LpPoint d p) (i : Fin d) :
    gridCellIdx d p w offset x i = gridCellIdx1D w (offset i) (x i) := by
  rfl

/-- For `w > 0`, `x` belongs to `gridCell d p w offset t` iff `gridCellIdx d p w offset x = t`. -/
theorem mem_gridCell_iff {w : ℝ} (hw : 0 < w) (offset : Fin d → ℝ) (t : Fin d → ℤ)
    (x : LpPoint d p) :
    x ∈ gridCell d p w offset t ↔ gridCellIdx d p w offset x = t := by
  simp only [gridCell, Set.mem_ofPred_eq, funext_iff, gridCellIdx, mem_gridCell1D_iff hw]

/-- Minimum penalty `min_{p ∈ R} pen(p)` over a nonempty finite set `R`. -/
public noncomputable def minPen (R : Finset (LpPoint d p)) (pen : LpPoint d p → ℝ) : ℝ :=
  if h : R.Nonempty then R.inf' h pen else 0

/-- Maximum penalty `max_{p ∈ R} pen(p)` over a nonempty finite set `R`. -/
public noncomputable def maxPen (R : Finset (LpPoint d p)) (pen : LpPoint d p → ℝ) : ℝ :=
  if h : R.Nonempty then R.sup' h pen else 0

/-- Every `x ∈ R` satisfies `minPen R pen ≤ pen x`. -/
theorem minPen_le {R : Finset (LpPoint d p)} {pen : LpPoint d p → ℝ} {x : LpPoint d p}
    (hx : x ∈ R) : minPen R pen ≤ pen x := by
  have hne : R.Nonempty := ⟨x, hx⟩
  rw [minPen, dite_eq_left hne]
  exact Finset.inf'_le pen hx

/-- Every `x ∈ R` satisfies `pen x ≤ maxPen R pen`. -/
theorem le_maxPen {R : Finset (LpPoint d p)} {pen : LpPoint d p → ℝ} {x : LpPoint d p}
    (hx : x ∈ R) : pen x ≤ maxPen R pen := by
  have hne : R.Nonempty := ⟨x, hx⟩
  rw [maxPen, dite_eq_left hne]
  exact Finset.le_sup' pen hx

/-- Some point in a nonempty set `R` attains `minPen R pen`. -/
theorem exists_eq_minPen {R : Finset (LpPoint d p)} (hR : R.Nonempty) (pen : LpPoint d p → ℝ) :
    ∃ x ∈ R, pen x = minPen R pen := by
  obtain ⟨x, hx, hmin⟩ := Finset.exists_mem_eq_inf' hR pen
  exact ⟨x, hx, by rw [minPen, dite_eq_left hR, hmin]⟩

/-- Some point in a nonempty set `R` attains `maxPen R pen`. -/
theorem exists_eq_maxPen {R : Finset (LpPoint d p)} (hR : R.Nonempty) (pen : LpPoint d p → ℝ) :
    ∃ x ∈ R, pen x = maxPen R pen := by
  obtain ⟨x, hx, hmax⟩ := Finset.exists_mem_eq_sup' hR pen
  exact ⟨x, hx, by rw [maxPen, dite_eq_left hR, hmax]⟩

/-- `minPen` is antitone on nonempty subsets. -/
theorem minPen_le_minPen_of_subset {Q R : Finset (LpPoint d p)} (hQR : Q ⊆ R)
    (hQ : Q.Nonempty) (pen : LpPoint d p → ℝ) : minPen R pen ≤ minPen Q pen := by
  obtain ⟨x, hxQ, hxmin⟩ := exists_eq_minPen hQ pen
  rw [← hxmin]
  exact minPen_le (hQR hxQ)

/-- The penalty aspect ratio `Δ_R = max_{p ∈ R} pen(p) / min_{p ∈ R} pen(p)` (`main.tex:336`). -/
public noncomputable def phiRatio (R : Finset (LpPoint d p)) (pen : LpPoint d p → ℝ) : ℝ :=
  maxPen R pen / minPen R pen

/-- Explicit quotient formula for `phiRatio`. -/
theorem phiRatio_eq_div (R : Finset (LpPoint d p)) (pen : LpPoint d p → ℝ) :
    phiRatio R pen = maxPen R pen / minPen R pen := by
  rfl

/-- Side-length `W_Q` of the smallest axis-parallel hypercube containing `Q` (`main.tex:441`). -/
public noncomputable def boxSide (Q : Finset (LpPoint d p)) : ℝ :=
  if hQ : Q.Nonempty then
    if hd : (Finset.univ : Finset (Fin d)).Nonempty then
      (Finset.univ : Finset (Fin d)).sup' hd fun i =>
        Q.sup' hQ (fun x => x i) - Q.inf' hQ (fun x => x i)
    else 0
  else 0

/-- For any `x, y ∈ Q` and any coordinate `i`, `|x i - y i| ≤ boxSide Q`. -/
theorem abs_sub_le_boxSide {Q : Finset (LpPoint d p)} {x y : LpPoint d p}
    (hx : x ∈ Q) (hy : y ∈ Q) (i : Fin d) : |x i - y i| ≤ boxSide Q := by
  have hQ : Q.Nonempty := ⟨x, hx⟩
  have hd : (Finset.univ : Finset (Fin d)).Nonempty := ⟨i, Finset.mem_univ i⟩
  rw [boxSide, dite_eq_left hQ, dite_eq_left hd]
  have hle : Q.sup' hQ (fun z => z i) - Q.inf' hQ (fun z => z i) ≤
      (Finset.univ : Finset (Fin d)).sup' hd fun j =>
        Q.sup' hQ (fun z => z j) - Q.inf' hQ (fun z => z j) :=
    Finset.le_sup' (f := fun j => Q.sup' hQ (fun z => z j) - Q.inf' hQ (fun z => z j))
      (Finset.mem_univ i)
  have h1 : x i ≤ Q.sup' hQ (fun z => z i) := Finset.le_sup' (fun z => z i) hx
  have h2 : Q.inf' hQ (fun z => z i) ≤ y i := Finset.inf'_le (fun z => z i) hy
  have h3 : y i ≤ Q.sup' hQ (fun z => z i) := Finset.le_sup' (fun z => z i) hy
  have h4 : Q.inf' hQ (fun z => z i) ≤ x i := Finset.inf'_le (fun z => z i) hx
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- If `Q` is contained in a single grid cell of side length `w ≥ 0`, then `boxSide Q ≤ w`. -/
theorem boxSide_le_of_forall_mem_gridCell {Q : Finset (LpPoint d p)} {w : ℝ} (hw : 0 ≤ w)
    {offset : Fin d → ℝ} {t : Fin d → ℤ}
    (hQcell : ∀ x ∈ Q, x ∈ gridCell d p w offset t) :
    boxSide Q ≤ w := by
  unfold boxSide
  split_ifs with hQ hd
  · rw [Finset.sup'_le_iff]
    intro i _
    obtain ⟨x, hx, hxmax⟩ := Finset.exists_mem_eq_sup' hQ (fun z => z i)
    obtain ⟨y, hy, hymin⟩ := Finset.exists_mem_eq_inf' hQ (fun z => z i)
    have hx' := hQcell x hx i
    have hy' := hQcell y hy i
    simp only [gridCell1D, Set.mem_Ico] at hx' hy'
    linarith
  · exact hw
  · exact hw

/-- `boxSide Q` is nonnegative. -/
theorem boxSide_nonneg (Q : Finset (LpPoint d p)) : 0 ≤ boxSide Q := by
  unfold boxSide
  by_cases hQ : Q.Nonempty
  · rw [dite_eq_left hQ]
    by_cases hd : (Finset.univ : Finset (Fin d)).Nonempty
    · rw [dite_eq_left hd]
      obtain ⟨i, hi⟩ := id hd
      obtain ⟨x, hx⟩ := id hQ
      have h1 : Q.inf' hQ (fun z => z i) ≤ Q.sup' hQ (fun z => z i) :=
        (Finset.inf'_le (fun z => z i) hx).trans (Finset.le_sup' (fun z => z i) hx)
      have h2 : Q.sup' hQ (fun z => z i) - Q.inf' hQ (fun z => z i) ≤
          Finset.univ.sup' hd fun j => Q.sup' hQ (fun z => z j) - Q.inf' hQ (fun z => z j) :=
        Finset.le_sup' (f := fun j => Q.sup' hQ (fun z => z j) - Q.inf' hQ (fun z => z j)) hi
      linarith
    · rw [dite_eq_right hd]
  · rw [dite_eq_right hQ]

end CombinatorialDefs

/-! ### Metric edge costs, foreign neighbors, and penalized subproblems -/

section MetricDefs

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Type*}

/-- The `L_p`-length `|e|` of an unordered edge `e = (p, q)` (`main.tex:174, 277`). -/
public noncomputable def edgeLen (e : Sym2 (LpPoint d p)) : ℝ :=
  Sym2.lift ⟨dist, dist_comm⟩ e

/-- The length of `s(x, y)` is `dist x y`. -/
@[simp]
theorem edgeLen_mk (x y : LpPoint d p) : edgeLen s(x, y) = dist x y := by
  simp [edgeLen]

/-- Every edge has nonnegative length. -/
theorem edgeLen_nonneg (e : Sym2 (LpPoint d p)) : 0 ≤ edgeLen e := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [edgeLen_mk]
    exact dist_nonneg

/-- Every edge in `edgeSet S cl` has strictly positive length because its endpoints have distinct
colors and are therefore distinct points in `ℝ^d`. -/
theorem edgeLen_pos_of_mem_edgeSet {S : Finset (LpPoint d p)}
    {cl : LpPoint d p → C} {e : Sym2 (LpPoint d p)} (he : e ∈ edgeSet S cl) :
    0 < edgeLen e := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [mem_edgeSet_iff] at he
    rw [edgeLen_mk]
    exact dist_pos.mpr fun h => he.2.2 (congrArg cl h)

/-- Total `L_p`-cost of a subset of edges (`main.tex:174`). -/
public noncomputable def edgeCost (E : Finset (Sym2 (LpPoint d p))) : ℝ :=
  ∑ e ∈ E, edgeLen e

/-- Edge cost is nonnegative. -/
theorem edgeCost_nonneg (E : Finset (Sym2 (LpPoint d p))) : 0 ≤ edgeCost E :=
  Finset.sum_nonneg fun e _ => edgeLen_nonneg e

/-- Edge cost of the empty set is zero. -/
@[simp]
theorem edgeCost_empty : edgeCost (∅ : Finset (Sym2 (LpPoint d p))) = 0 := by
  simp [edgeCost]

/-- Edge cost is subadditive under union. -/
theorem edgeCost_union_le (E₁ E₂ : Finset (Sym2 (LpPoint d p))) :
    edgeCost (E₁ ∪ E₂) ≤ edgeCost E₁ + edgeCost E₂ := by
  classical
  simpa [edgeCost] using sum_union_le_of_nonneg (s₁ := E₁) (s₂ := E₂) (f := edgeLen)
    (fun e _ => edgeLen_nonneg e)

/-- Edge cost is additive on disjoint edge sets. -/
theorem edgeCost_union_of_disjoint {E₁ E₂ : Finset (Sym2 (LpPoint d p))} (h : Disjoint E₁ E₂) :
    edgeCost (E₁ ∪ E₂) = edgeCost E₁ + edgeCost E₂ := by
  classical
  simpa [edgeCost] using Finset.sum_union h

/-- The finite collection of all feasible edge covers of `S`. -/
noncomputable def feasibleCovers (S : Finset (LpPoint d p)) (cl : LpPoint d p → C) :
    Finset (Finset (Sym2 (LpPoint d p))) := by
  classical
  exact (edgeSet S cl).powerset.filter (fun E => endpoints E = S)

/-- Minimum cost `opt` of the original geometric many-to-many matching problem (`main.tex:278`). -/
public noncomputable def origOpt (S : Finset (LpPoint d p)) (cl : LpPoint d p → C) : ℝ :=
  if h : (feasibleCovers S cl).Nonempty then
    (feasibleCovers S cl).inf' h edgeCost
  else 0

/-- Every feasible edge cover has cost at least `origOpt S cl`. -/
theorem origOpt_le_of_isEdgeCover {S : Finset (LpPoint d p)} {cl : LpPoint d p → C}
    {E : Finset (Sym2 (LpPoint d p))} (hE : IsEdgeCover S cl E) :
    origOpt S cl ≤ edgeCost E := by
  classical
  have hmem : E ∈ feasibleCovers S cl := by
    simp [feasibleCovers, hE.1, hE.2]
  have hne : (feasibleCovers S cl).Nonempty := ⟨E, hmem⟩
  rw [origOpt, dite_eq_left hne]
  exact Finset.inf'_le edgeCost hmem

/-- When every point has a foreign neighbor, `origOpt S cl` is attained by an optimal edge cover. -/
theorem exists_isEdgeCover_eq_origOpt {S : Finset (LpPoint d p)} {cl : LpPoint d p → C}
    (hfn : HasForeignNeighbor S cl) :
    ∃ E, IsEdgeCover S cl E ∧ edgeCost E = origOpt S cl := by
  classical
  have hfull : edgeSet S cl ∈ feasibleCovers S cl := by
    have hc := isEdgeCover_edgeSet hfn
    simp [feasibleCovers, hc.2]
  have hne : (feasibleCovers S cl).Nonempty := ⟨_, hfull⟩
  obtain ⟨E, hEmem, hEmin⟩ := Finset.exists_mem_eq_inf' hne edgeCost
  simp only [feasibleCovers, Finset.mem_filter, Finset.mem_powerset] at hEmem
  refine ⟨E, hEmem, ?_⟩
  rw [origOpt, dite_eq_left hne, hEmin]

/-- `origOpt S cl` is nonnegative. -/
theorem origOpt_nonneg (S : Finset (LpPoint d p)) (cl : LpPoint d p → C) :
    0 ≤ origOpt S cl := by
  unfold origOpt
  split_ifs with h
  · rw [Finset.le_inf'_iff]
    intro E _
    exact edgeCost_nonneg E
  · exact le_rfl

/-- `y` is a `c`-approximate nearest foreign neighbor of `x` in `S` (`main.tex:219-220`). -/
public def IsApproxNearestForeign (S : Finset (LpPoint d p)) (cl : LpPoint d p → C)
    (c : ℝ) (x y : LpPoint d p) : Prop :=
  y ∈ S ∧ cl y ≠ cl x ∧ ∀ z ∈ S, cl z ≠ cl x → dist x y ≤ c * dist x z

omit [Fact (1 ≤ p)] in
/-- Characterization of `IsApproxNearestForeign`. -/
theorem isApproxNearestForeign_iff {S : Finset (LpPoint d p)} {cl : LpPoint d p → C}
    {c : ℝ} {x y : LpPoint d p} :
    IsApproxNearestForeign S cl c x y ↔
      y ∈ S ∧ cl y ≠ cl x ∧ ∀ z ∈ S, cl z ≠ cl x → dist x y ≤ c * dist x z := by
  rfl

/-- The exact distance `φ(x)` from `x` to its nearest foreign neighbor in `S` (`main.tex:273`). -/
public noncomputable def exactPhi (S : Finset (LpPoint d p)) (cl : LpPoint d p → C)
    (x : LpPoint d p) : ℝ := by
  classical
  let F := S.filter (fun y => cl y ≠ cl x)
  exact if h : F.Nonempty then F.inf' h (dist x) else 0

omit [Fact (1 ≤ p)] in
/-- For any foreign neighbor `y ∈ S` of `x`, `exactPhi S cl x ≤ dist x y`. -/
theorem exactPhi_le_dist {S : Finset (LpPoint d p)} {cl : LpPoint d p → C}
    {x y : LpPoint d p} (hy : y ∈ S) (hcl : cl y ≠ cl x) :
    exactPhi S cl x ≤ dist x y := by
  classical
  have hmem : y ∈ S.filter (fun z => cl z ≠ cl x) := Finset.mem_filter.mpr ⟨hy, hcl⟩
  have hne : (S.filter (fun z => cl z ≠ cl x)).Nonempty := ⟨y, hmem⟩
  simp only [exactPhi, dite_eq_left hne]
  exact Finset.inf'_le (dist x) hmem

omit [Fact (1 ≤ p)] in
/-- When `x` has a foreign neighbor in `S`, some foreign neighbor attains `exactPhi S cl x`. -/
theorem exists_foreign_dist_eq_exactPhi {S : Finset (LpPoint d p)} {cl : LpPoint d p → C}
    {x : LpPoint d p} (h : ∃ y ∈ S, cl y ≠ cl x) :
    ∃ y ∈ S, cl y ≠ cl x ∧ dist x y = exactPhi S cl x := by
  classical
  obtain ⟨y₀, hy₀, hcl₀⟩ := h
  have hne : (S.filter (fun z => cl z ≠ cl x)).Nonempty := ⟨y₀, Finset.mem_filter.mpr ⟨hy₀, hcl₀⟩⟩
  obtain ⟨y, hy, hymin⟩ := Finset.exists_mem_eq_inf' hne (dist x)
  rw [Finset.mem_filter] at hy
  exact ⟨y, hy.1, hy.2, by simp only [exactPhi, dite_eq_left hne, hymin]⟩

/-- `exactPhi S cl x` is nonnegative. -/
theorem exactPhi_nonneg (S : Finset (LpPoint d p)) (cl : LpPoint d p → C)
    (x : LpPoint d p) : 0 ≤ exactPhi S cl x := by
  classical
  simp only [exactPhi]
  split_ifs with h
  · rw [Finset.le_inf'_iff]
    intro y _
    exact dist_nonneg
  · exact le_rfl

/-- If `x` has a foreign neighbor in `S`, then `exactPhi S cl x > 0`. -/
theorem exactPhi_pos {S : Finset (LpPoint d p)} {cl : LpPoint d p → C}
    {x : LpPoint d p} (h : ∃ y ∈ S, cl y ≠ cl x) :
    0 < exactPhi S cl x := by
  obtain ⟨y, _, hcl, heq⟩ := exists_foreign_dist_eq_exactPhi h
  rw [← heq]
  exact dist_pos.mpr fun hxy => hcl (congrArg cl hxy.symm)

/-- Same-color points satisfy the 1-Lipschitz bound `|φ(x) - φ(y)| ≤ dist x y` (`main.tex:618`). -/
theorem exactPhi_sub_le_dist {S : Finset (LpPoint d p)} {cl : LpPoint d p → C}
    (hfn : HasForeignNeighbor S cl) {x y : LpPoint d p}
    (hx : x ∈ S) (hy : y ∈ S) (hcl : cl x = cl y) :
    |exactPhi S cl x - exactPhi S cl y| ≤ dist x y := by
  rw [abs_sub_le_iff]
  constructor
  · obtain ⟨z, hz, hclz, heqz⟩ := exists_foreign_dist_eq_exactPhi (hfn y hy)
    have hclxz : cl z ≠ cl x := by rwa [hcl]
    have hle : exactPhi S cl x ≤ dist x z := exactPhi_le_dist hz hclxz
    linarith [dist_triangle x y z]
  · obtain ⟨z, hz, hclz, heqz⟩ := exists_foreign_dist_eq_exactPhi (hfn x hx)
    have hclyz : cl z ≠ cl y := by rwa [← hcl]
    have hle : exactPhi S cl y ≤ dist y z := exactPhi_le_dist hz hclyz
    have htri := dist_triangle y x z
    rw [dist_comm y x] at htri
    linarith

/-- A penalty function `pen` is a `δ`-approximate penalty on `S` if
`pen(x) ≤ φ(x) ≤ (1 + δ) · pen(x)` for every `x ∈ S` (`main.tex:721`). Taking `δ = 0` recovers the
exact penalty `φ`. -/
public def IsApproxPenalty (S : Finset (LpPoint d p)) (cl : LpPoint d p → C)
    (δ : ℝ) (pen : LpPoint d p → ℝ) : Prop :=
  ∀ x ∈ S, pen x ≤ exactPhi S cl x ∧ exactPhi S cl x ≤ (1 + δ) * pen x

omit [Fact (1 ≤ p)] in
/-- Characterization of `IsApproxPenalty`. -/
theorem isApproxPenalty_iff {S : Finset (LpPoint d p)} {cl : LpPoint d p → C}
    {δ : ℝ} {pen : LpPoint d p → ℝ} :
    IsApproxPenalty S cl δ pen ↔
      ∀ x ∈ S, pen x ≤ exactPhi S cl x ∧ exactPhi S cl x ≤ (1 + δ) * pen x := by
  rfl

omit [Fact (1 ≤ p)] in
/-- The exact penalty `exactPhi S cl` is a `0`-approximate penalty. -/
theorem isApproxPenalty_exactPhi (S : Finset (LpPoint d p)) (cl : LpPoint d p → C) :
    IsApproxPenalty S cl 0 (exactPhi S cl) := fun _ _ => by simp

omit [Fact (1 ≤ p)] in
/-- Rescaling `(1 + δ)`-approximate nearest foreign neighbor distances by `1 / (1 + δ)` produces a
`δ`-approximate penalty (`main.tex:720-721`). -/
theorem isApproxPenalty_of_approxNearestForeign {S : Finset (LpPoint d p)} {cl : LpPoint d p → C}
    {δ : ℝ} (hδ : 0 ≤ δ) {ann : LpPoint d p → LpPoint d p}
    (hann : ∀ x ∈ S, IsApproxNearestForeign S cl (1 + δ) x (ann x)) :
    IsApproxPenalty S cl δ (fun x => dist x (ann x) / (1 + δ)) := by
  intro x hx
  have h1δ : (0 : ℝ) < 1 + δ := by linarith
  obtain ⟨hyS, hcl, hmin⟩ := hann x hx
  obtain ⟨z, hzS, hclz, heqz⟩ := exists_foreign_dist_eq_exactPhi ⟨ann x, hyS, hcl⟩
  constructor
  · rw [div_le_iff₀ h1δ, ← heqz]
    simpa [mul_comm] using hmin z hzS hclz
  · rw [mul_div_cancel₀ _ h1δ.ne']
    exact exactPhi_le_dist hyS hcl

/-- Every `δ`-approximate penalty with `δ ≥ 0` is strictly positive on `S` under
`HasForeignNeighbor S cl`. -/
theorem IsApproxPenalty.pos {S : Finset (LpPoint d p)} {cl : LpPoint d p → C}
    {δ : ℝ} {pen : LpPoint d p → ℝ} (hpen : IsApproxPenalty S cl δ pen)
    (hfn : HasForeignNeighbor S cl) (hδ : 0 ≤ δ) {x : LpPoint d p} (hx : x ∈ S) :
    0 < pen x := by
  have hφ : 0 < exactPhi S cl x := exactPhi_pos (hfn x hx)
  have hle := (hpen x hx).2
  have h1δ : (0 : ℝ) < 1 + δ := by linarith
  nlinarith

omit [Fact (1 ≤ p)] in
/-- Every `δ`-approximate penalty satisfies `pen x ≤ dist x y` for every foreign pair `s(x, y)`. -/
theorem IsApproxPenalty.le_dist {S : Finset (LpPoint d p)} {cl : LpPoint d p → C}
    {δ : ℝ} {pen : LpPoint d p → ℝ} (hpen : IsApproxPenalty S cl δ pen)
    {x y : LpPoint d p} (hx : x ∈ S) (hy : y ∈ S) (hcl : cl x ≠ cl y) :
    pen x ≤ dist x y :=
  (hpen x hx).1.trans (exactPhi_le_dist hy hcl.symm)

/-- For every edge `e = s(x, y) ∈ E(S)`, `pen x + pen y ≤ 2 * |e|` (`main.tex:401, 493`). -/
theorem IsApproxPenalty.add_le_two_mul_dist {S : Finset (LpPoint d p)}
    {cl : LpPoint d p → C} {δ : ℝ} {pen : LpPoint d p → ℝ} (hpen : IsApproxPenalty S cl δ pen)
    {x y : LpPoint d p} (hx : x ∈ S) (hy : y ∈ S) (hcl : cl x ≠ cl y) :
    pen x + pen y ≤ 2 * dist x y := by
  have h1 := hpen.le_dist hx hy hcl
  have h2 := hpen.le_dist hy hx hcl.symm
  rw [dist_comm] at h2
  linarith

/-- Penalized cost `cost_R(E) = ∑_{e ∈ E} |e| + ∑_{p ∈ R \ V(E)} pen(p)` (`main.tex:300`). -/
public noncomputable def penCost (R : Finset (LpPoint d p)) (pen : LpPoint d p → ℝ)
    (E : Finset (Sym2 (LpPoint d p))) : ℝ := by
  classical
  exact edgeCost E + ∑ x ∈ R \ endpoints E, pen x

/-- Explicit sum formula for `edgeCost`. -/
theorem edgeCost_eq_sum (E : Finset (Sym2 (LpPoint d p))) :
    edgeCost E = ∑ e ∈ E, edgeLen e := by
  rfl

/-- Explicit formula for `penCost`. -/
theorem penCost_eq_edgeCost_add_sum [DecidableEq (LpPoint d p)]
    (R : Finset (LpPoint d p)) (pen : LpPoint d p → ℝ) (E : Finset (Sym2 (LpPoint d p))) :
    penCost R pen E = edgeCost E + ∑ x ∈ R \ endpoints E, pen x := by
  unfold penCost
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp

/-- Optimum `opt(R) = min_{E ⊆ E(R)} cost_R(E)` of subproblem `Prob(R)` (`main.tex:327`). -/
public noncomputable def penOpt (R : Finset (LpPoint d p)) (cl : LpPoint d p → C)
    (pen : LpPoint d p → ℝ) : ℝ :=
  (edgeSet R cl).powerset.inf' ⟨∅, Finset.empty_mem_powerset _⟩ (penCost R pen)

/-- `E` is an optimal solution of subproblem `Prob(R)`. -/
public def IsOptimalPen (R : Finset (LpPoint d p)) (cl : LpPoint d p → C)
    (pen : LpPoint d p → ℝ) (E : Finset (Sym2 (LpPoint d p))) : Prop :=
  E ⊆ edgeSet R cl ∧ penCost R pen E = penOpt R cl pen

/-- Characterization of `IsOptimalPen`. -/
theorem isOptimalPen_iff {R : Finset (LpPoint d p)} {cl : LpPoint d p → C}
    {pen : LpPoint d p → ℝ} {E : Finset (Sym2 (LpPoint d p))} :
    IsOptimalPen R cl pen E ↔ E ⊆ edgeSet R cl ∧ penCost R pen E = penOpt R cl pen := by
  rfl

/-- Removing a subset of edges `D ⊆ E` from `E` increases `penCost R pen` by at most
`∑ x ∈ endpoints D, pen x - edgeCost D` (`main.tex:398, 491`). -/
theorem penCost_sdiff_le [DecidableEq (Sym2 (LpPoint d p))]
    {R : Finset (LpPoint d p)} {pen : LpPoint d p → ℝ}
    {E D : Finset (Sym2 (LpPoint d p))} (hDE : D ⊆ E) (hpen : ∀ x, 0 ≤ pen x) :
    penCost R pen (E \ D) ≤ penCost R pen E - edgeCost D + ∑ x ∈ endpoints D, pen x := by
  have hE_split : edgeCost E = edgeCost (E \ D) + edgeCost D := by
    simp only [edgeCost]
    rw [← Finset.sum_sdiff hDE]
  classical
  have hsub : R \ endpoints (E \ D) ⊆ (R \ endpoints E) ∪ endpoints D := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    rw [Finset.mem_union, Finset.mem_sdiff]
    by_cases hD : x ∈ endpoints D
    · exact Or.inr hD
    · refine Or.inl ⟨hx.1, fun hxE => hx.2 ?_⟩
      rw [mem_endpoints_iff] at hxE ⊢
      obtain ⟨e, heE, hxe⟩ := hxE
      refine ⟨e, Finset.mem_sdiff.mpr ⟨heE, fun heD => hD ?_⟩, hxe⟩
      exact mem_endpoints_iff.mpr ⟨e, heD, hxe⟩
  have hsum_le : ∑ x ∈ R \ endpoints (E \ D), pen x ≤
      (∑ x ∈ R \ endpoints E, pen x) + ∑ x ∈ endpoints D, pen x := by
    calc ∑ x ∈ R \ endpoints (E \ D), pen x
        ≤ ∑ x ∈ (R \ endpoints E) ∪ endpoints D, pen x :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hpen x
      _ ≤ (∑ x ∈ R \ endpoints E, pen x) + ∑ x ∈ endpoints D, pen x := by
          have h := Finset.sum_union_inter (s₁ := R \ endpoints E) (s₂ := endpoints D) (f := pen)
          have hnn : 0 ≤ ∑ x ∈ (R \ endpoints E) ∩ endpoints D, pen x :=
            Finset.sum_nonneg fun x _ => hpen x
          linarith
  simp only [penCost]
  linarith

/-- For any edge subset `D ⊆ E(S)` and `δ`-approximate penalty `pen`, the sum of penalties on
`endpoints D` is at most `2 * edgeCost D` (`main.tex:402, 494`). -/
theorem sum_pen_endpoints_le_two_mul_edgeCost {S : Finset (LpPoint d p)} {cl : LpPoint d p → C}
    {δ : ℝ} {pen : LpPoint d p → ℝ} (hpen : IsApproxPenalty S cl δ pen)
    (hpen_nn : ∀ x ∈ S, 0 ≤ pen x) {D : Finset (Sym2 (LpPoint d p))} (hD : D ⊆ edgeSet S cl) :
    ∑ x ∈ endpoints D, pen x ≤ 2 * edgeCost D := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [endpoints_empty, edgeCost_empty]
  | @insert e D' heD' ih =>
    have hD'_sub : D' ⊆ edgeSet S cl := (Finset.subset_insert e D').trans hD
    have he_mem : e ∈ edgeSet S cl := hD (Finset.mem_insert_self e D')
    have ih' := ih hD'_sub
    have hcost : edgeCost (insert e D') = edgeLen e + edgeCost D' := by
      simp [edgeCost, Finset.sum_insert heD']
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeSet_iff] at he_mem
      have h2 := hpen.add_le_two_mul_dist he_mem.1 he_mem.2.1 he_mem.2.2
      rw [edgeLen_mk] at hcost
      have hend : endpoints (insert s(x, y) D') = insert x (insert y (endpoints D')) :=
        endpoints_insert x y D'
      have hsum_le : ∑ z ∈ insert x (insert y (endpoints D')), pen z ≤
          pen x + pen y + ∑ z ∈ endpoints D', pen z := by
        have h1 : ∑ z ∈ insert x (insert y (endpoints D')), pen z ≤
            pen x + ∑ z ∈ insert y (endpoints D'), pen z := by
          by_cases hx : x ∈ insert y (endpoints D')
          · rw [Finset.insert_eq_of_mem hx]; linarith [hpen_nn x he_mem.1]
          · rw [Finset.sum_insert hx]
        have h2' : ∑ z ∈ insert y (endpoints D'), pen z ≤
            pen y + ∑ z ∈ endpoints D', pen z := by
          by_cases hy : y ∈ endpoints D'
          · rw [Finset.insert_eq_of_mem hy]; linarith [hpen_nn y he_mem.2.1]
          · rw [Finset.sum_insert hy]
        linarith
      rw [hend, hcost]
      linarith

/-- Every subset `E ⊆ E(R)` has penalized cost at least `penOpt R cl pen`. -/
theorem penOpt_le {R : Finset (LpPoint d p)} {cl : LpPoint d p → C} {pen : LpPoint d p → ℝ}
    {E : Finset (Sym2 (LpPoint d p))} (hE : E ⊆ edgeSet R cl) :
    penOpt R cl pen ≤ penCost R pen E :=
  Finset.inf'_le (penCost R pen) (Finset.mem_powerset.mpr hE)

/-- Every subproblem `Prob(R)` admits an optimal solution. -/
theorem exists_isOptimalPen (R : Finset (LpPoint d p)) (cl : LpPoint d p → C)
    (pen : LpPoint d p → ℝ) :
    ∃ E, IsOptimalPen R cl pen E := by
  obtain ⟨E, hE, hmin⟩ := Finset.exists_mem_eq_inf'
    (⟨∅, Finset.empty_mem_powerset (edgeSet R cl)⟩ : (edgeSet R cl).powerset.Nonempty)
    (penCost R pen)
  exact ⟨E, Finset.mem_powerset.mp hE, hmin.symm⟩

/-- If `pen ≥ 0` on `R`, then `penCost R pen E ≥ 0`. -/
theorem penCost_nonneg {R : Finset (LpPoint d p)} {pen : LpPoint d p → ℝ}
    (hpen : ∀ x ∈ R, 0 ≤ pen x) (E : Finset (Sym2 (LpPoint d p))) :
    0 ≤ penCost R pen E := by
  classical
  exact add_nonneg (edgeCost_nonneg E)
    (Finset.sum_nonneg fun x hx => hpen x (Finset.mem_sdiff.mp hx).1)

/-- If `pen ≥ 0` on `R`, then `penOpt R cl pen ≥ 0`. -/
theorem penOpt_nonneg {R : Finset (LpPoint d p)} {cl : LpPoint d p → C}
    {pen : LpPoint d p → ℝ} (hpen : ∀ x ∈ R, 0 ≤ pen x) : 0 ≤ penOpt R cl pen := by
  obtain ⟨E, _, hE⟩ := exists_isOptimalPen R cl pen
  rw [← hE]
  exact penCost_nonneg hpen E

/-- If `E` covers `R`, then `penCost R pen E = edgeCost E`. -/
theorem penCost_of_endpoints_eq {R : Finset (LpPoint d p)} {pen : LpPoint d p → ℝ}
    {E : Finset (Sym2 (LpPoint d p))} (hcov : endpoints E = R) :
    penCost R pen E = edgeCost E := by
  classical
  simp [penCost, hcov]

/-- Every feasible edge cover of `S` gives an upper bound on `penOpt S cl pen`, so
`penOpt S cl pen ≤ origOpt S cl` (`main.tex:279`). -/
theorem penOpt_le_origOpt {S : Finset (LpPoint d p)} {cl : LpPoint d p → C}
    (hfn : HasForeignNeighbor S cl) (pen : LpPoint d p → ℝ) :
    penOpt S cl pen ≤ origOpt S cl := by
  obtain ⟨E, hEcov, hEcost⟩ := exists_isEdgeCover_eq_origOpt hfn
  calc penOpt S cl pen ≤ penCost S pen E := penOpt_le hEcov.1
    _ = edgeCost E := penCost_of_endpoints_eq hEcov.2
    _ = origOpt S cl := hEcost

/-- **Fact 4 (`fact-edgelen`, `main.tex:312-323`)**: In any optimal solution `E* ⊆ E(R)` of
`Prob(R)`, every edge `e = (x, y) ∈ E*` satisfies `|e| ≤ pen(x) + pen(y)`. -/
theorem edgeLen_le_add_pen_of_isOptimalPen {R : Finset (LpPoint d p)} {cl : LpPoint d p → C}
    {pen : LpPoint d p → ℝ} (hpen : ∀ x ∈ R, 0 ≤ pen x)
    {E : Finset (Sym2 (LpPoint d p))} (hE : IsOptimalPen R cl pen E)
    {x y : LpPoint d p} (hxy : s(x, y) ∈ E) :
    dist x y ≤ pen x + pen y := by
  classical
  by_contra hgt
  push Not at hgt
  let E' := E.erase s(x, y)
  have hE'_sub : E' ⊆ edgeSet R cl := (Finset.erase_subset _ _).trans hE.1
  have hcost_E : edgeCost E = edgeCost E' + dist x y := by
    have hsum := Finset.add_sum_erase E edgeLen hxy
    simp only [edgeCost, edgeLen_mk, E'] at hsum ⊢
    linarith
  have hxR : x ∈ R := (mem_edgeSet_iff.mp (hE.1 hxy)).1
  have hyR : y ∈ R := (mem_edgeSet_iff.mp (hE.1 hxy)).2.1
  have hne : x ≠ y := fun h => (mem_edgeSet_iff.mp (hE.1 hxy)).2.2 (congrArg cl h)
  have hsdiff_sub : R \ endpoints E' ⊆ (R \ endpoints E) ∪ ({x, y} : Finset _) := by
    intro z hz
    rw [Finset.mem_sdiff] at hz
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    by_cases hze : z ∈ endpoints E
    · rw [mem_endpoints_iff] at hze
      rcases hze with ⟨e, he, hze⟩
      by_cases heq : e = s(x, y)
      · subst heq
        rw [Sym2.mem_iff] at hze
        exact Or.inr hze
      · exfalso
        apply hz.2
        rw [mem_endpoints_iff]
        exact ⟨e, Finset.mem_erase.mpr ⟨heq, he⟩, hze⟩
    · exact Or.inl ⟨hz.1, hze⟩
  have hnonneg_u : ∀ z ∈ (R \ endpoints E) ∪ ({x, y} : Finset _), 0 ≤ pen z := by
    intro z hz
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with ⟨hzR, _⟩ | hzx | hzy
    · exact hpen z hzR
    · subst hzx; exact hpen z hxR
    · subst hzy; exact hpen z hyR
  have hpen_diff : ∑ z ∈ R \ endpoints E', pen z ≤
      (∑ z ∈ R \ endpoints E, pen z) + (pen x + pen y) := by
    calc ∑ z ∈ R \ endpoints E', pen z
        ≤ ∑ z ∈ (R \ endpoints E) ∪ ({x, y} : Finset _), pen z :=
          Finset.sum_le_sum_of_subset_of_nonneg hsdiff_sub fun z hz _ => hnonneg_u z hz
      _ ≤ (∑ z ∈ R \ endpoints E, pen z) + ∑ z ∈ ({x, y} : Finset _), pen z :=
          sum_union_le_of_nonneg hnonneg_u
      _ = (∑ z ∈ R \ endpoints E, pen z) + (pen x + pen y) := by
          rw [Finset.sum_pair hne]
  have hlt : penCost R pen E' < penCost R pen E := by
    simp only [penCost]
    linarith
  have hle : penOpt R cl pen ≤ penCost R pen E' := penOpt_le hE'_sub
  linarith [hE.2]

/-- Additivity of `penCost` across a pairwise-disjoint partition of `R` when edges stay inside
individual parts (`main.tex:420, 512`). -/
theorem penCost_biUnion_of_partition {ι : Type*} {I : Finset ι}
    {R : Finset (LpPoint d p)} {part : ι → Finset (LpPoint d p)}
    {cl : LpPoint d p → C} {pen : LpPoint d p → ℝ}
    {Epart : ι → Finset (Sym2 (LpPoint d p))}
    (hdisj : (I : Set ι).PairwiseDisjoint part)
    (hcover : I.biUnion part = R)
    (hsub : ∀ i ∈ I, Epart i ⊆ edgeSet (part i) cl) :
    penCost R pen (I.biUnion Epart) = ∑ i ∈ I, penCost (part i) pen (Epart i) := by
  classical
  have hEdisj : (I : Set ι).PairwiseDisjoint Epart := by
    intro i hi j hj hij
    change Disjoint (Epart i) (Epart j)
    rw [Finset.disjoint_left]
    intro e hei hej
    have hi' := hsub i hi hei
    have hj' := hsub j hj hej
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeSet_iff] at hi' hj'
      exact Finset.disjoint_left.mp (hdisj hi hj hij) hi'.1 hj'.1
  have hedge : edgeCost (I.biUnion Epart) = ∑ i ∈ I, edgeCost (Epart i) := by
    simp only [edgeCost]
    exact Finset.sum_biUnion hEdisj
  have hend : ∀ i ∈ I, endpoints (Epart i) ⊆ part i :=
    fun i hi => endpoints_subset_of_subset_edgeSet (hsub i hi)
  have hend_biUnion : endpoints (I.biUnion Epart) = I.biUnion (fun i => endpoints (Epart i)) := by
    ext x
    simp only [mem_endpoints_iff, Finset.mem_biUnion]
    constructor
    · rintro ⟨e, ⟨i, hi, hei⟩, hxe⟩
      exact ⟨i, hi, e, hei, hxe⟩
    · rintro ⟨i, hi, e, hei, hxe⟩
      exact ⟨e, ⟨i, hi, hei⟩, hxe⟩
  have hsdiff : R \ endpoints (I.biUnion Epart) =
      I.biUnion (fun i => part i \ endpoints (Epart i)) := by
    rw [← hcover, hend_biUnion]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, not_exists, not_and]
    constructor
    · rintro ⟨⟨i, hi, hxi⟩, hnot⟩
      exact ⟨i, hi, hxi, hnot i hi⟩
    · rintro ⟨i, hi, hxi, hxni⟩
      refine ⟨⟨i, hi, hxi⟩, fun j hj hxj => ?_⟩
      by_cases hij : i = j
      · subst hij; exact hxni hxj
      · exact Finset.disjoint_left.mp (hdisj hi hj hij) hxi (hend j hj hxj)
  have hsdiff_disj : (I : Set ι).PairwiseDisjoint (fun i => part i \ endpoints (Epart i)) := by
    intro i hi j hj hij
    exact (hdisj hi hj hij).mono Finset.sdiff_subset Finset.sdiff_subset
  simp only [penCost, hedge, hsdiff, Finset.sum_biUnion hsdiff_disj, Finset.sum_add_distrib]

end MetricDefs

/-! ### RAM-faithful indexed point sets and linear-time completion to edge covers -/

section IndexedCompletion

variable {d : ℕ} {p : ℝ≥0∞} {C : Type*}

private theorem getElem_setIfInBounds_eq {α : Type*} (a : Array α) (i j : ℕ) (v : α)
    (hj : j < (a.setIfInBounds i v).size) :
    (a.setIfInBounds i v)[j]'hj =
      if i = j then v else a[j]'(by simpa using hj) := by
  rw [Array.getElem_setIfInBounds]

/-- An indexed finite set of `n` distinct colored points in `ℝ^d` (`L_p`-norm). -/
@[ext]
public structure IndexedPointSet (d : ℕ) (p : ℝ≥0∞) (C : Type*) where
  /-- The array of distinct point coordinates. -/
  pts : Array (LpPoint d p)
  /-- All points in the array are pairwise distinct. -/
  nodup : pts.toList.Nodup
  /-- The color assigned to each point in `ℝ^d`. -/
  cl : LpPoint d p → C

/-- Number of input points `n = |S|`. -/
public def IndexedPointSet.size (I : IndexedPointSet d p C) : ℕ := I.pts.size

/-- `I.size` equals the underlying array size `I.pts.size`. -/
theorem IndexedPointSet.size_eq_pts_size (I : IndexedPointSet d p C) : I.size = I.pts.size := by
  rfl

/-- Point at index `i : Fin I.size`. -/
public def IndexedPointSet.pt (I : IndexedPointSet d p C) (i : Fin I.size) : LpPoint d p :=
  I.pts[i.1]'i.2

/-- `I.pt i` equals array lookup `I.pts[i.1]`. -/
theorem IndexedPointSet.pt_eq_getElem (I : IndexedPointSet d p C) (i : Fin I.size) :
    I.pt i = I.pts[i.1]'(by rw [← I.size_eq_pts_size]; exact i.2) := by
  rfl

/-- Underlying finite set `S ⊆ ℝ^d` of an indexed point set. -/
public noncomputable def IndexedPointSet.toFinset (I : IndexedPointSet d p C) :
    Finset (LpPoint d p) := by
  classical
  exact I.pts.toList.toFinset

/-- Point lookup is injective because `I.pts` has no duplicates. -/
theorem IndexedPointSet.pt_injective (I : IndexedPointSet d p C) : Function.Injective I.pt := by
  intro i j hij
  have hlen : I.pts.toList.length = I.size := I.pts.length_toList
  have hi : i.1 < I.pts.toList.length := by omega
  have hj : j.1 < I.pts.toList.length := by omega
  have heq : I.pts.toList[i.1]'hi = I.pts.toList[j.1]'hj := hij
  exact Fin.ext ((List.Nodup.getElem_inj_iff I.nodup).mp heq)

/-- Membership in `I.toFinset` is equivalent to being `I.pt i` for some `i`. -/
theorem IndexedPointSet.mem_toFinset_iff (I : IndexedPointSet d p C) (x : LpPoint d p) :
    x ∈ I.toFinset ↔ ∃ i : Fin I.size, I.pt i = x := by
  classical
  simp only [IndexedPointSet.toFinset, List.mem_toFinset, List.mem_iff_getElem,
    Array.length_toList, Array.getElem_toList, IndexedPointSet.size, IndexedPointSet.pt]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, rfl⟩
  · rintro ⟨⟨i, hi⟩, rfl⟩
    exact ⟨i, hi, rfl⟩

/-- Every indexed point `I.pt i` lies in `I.toFinset`. -/
theorem IndexedPointSet.pt_mem_toFinset (I : IndexedPointSet d p C) (i : Fin I.size) :
    I.pt i ∈ I.toFinset :=
  (I.mem_toFinset_iff _).mpr ⟨i, rfl⟩

/-- The cardinality of `I.toFinset` equals `I.size`. -/
theorem IndexedPointSet.card_toFinset (I : IndexedPointSet d p C) :
    I.toFinset.card = I.size := by
  classical
  rw [IndexedPointSet.toFinset, List.toFinset_card_of_nodup I.nodup, Array.length_toList,
    IndexedPointSet.size]

/-- Convert a list of index pairs `(i, j)` to a `Finset` of unordered geometric edges. -/
public noncomputable def edgesOfIndexList (I : IndexedPointSet d p C)
    (E : List (Fin I.size × Fin I.size)) : Finset (Sym2 (LpPoint d p)) := by
  classical
  exact (E.map fun ij => s(I.pt ij.1, I.pt ij.2)).toFinset

/-- Membership characterization for `edgesOfIndexList`. -/
theorem mem_edgesOfIndexList_iff (I : IndexedPointSet d p C)
    (E : List (Fin I.size × Fin I.size)) (e : Sym2 (LpPoint d p)) :
    e ∈ edgesOfIndexList I E ↔ ∃ ij ∈ E, s(I.pt ij.1, I.pt ij.2) = e := by
  classical
  simp [edgesOfIndexList]

/-- `edgesOfIndexList` of the empty list is empty. -/
@[simp]
theorem edgesOfIndexList_nil (I : IndexedPointSet d p C) :
    edgesOfIndexList I [] = ∅ := by
  classical
  simp [edgesOfIndexList]

/-- `edgesOfIndexList` distributes over list append. -/
theorem edgesOfIndexList_append (I : IndexedPointSet d p C)
    (E₁ E₂ : List (Fin I.size × Fin I.size)) :
    edgesOfIndexList I (E₁ ++ E₂) = edgesOfIndexList I E₁ ∪ edgesOfIndexList I E₂ := by
  classical
  simp [edgesOfIndexList]

/-- `edgesOfIndexList` of cons inserts the corresponding unordered edge. -/
theorem edgesOfIndexList_cons (I : IndexedPointSet d p C)
    (ij : Fin I.size × Fin I.size) (E : List (Fin I.size × Fin I.size)) :
    edgesOfIndexList I (ij :: E) = insert s(I.pt ij.1, I.pt ij.2) (edgesOfIndexList I E) := by
  classical
  simp [edgesOfIndexList]

/-- Helper loop marking endpoints of edges in `E` as covered in an `Array Bool` of size `n`,
charging 1 tick per edge. -/
def markEdgesCovered {n : ℕ} (E : List (Fin n × Fin n)) (cov : Array Bool) : TimeM ℕ (Array Bool) :=
  match E with
  | [] => pure cov
  | (u, v) :: rest => do
    TimeM.tick 1
    let cov₁ := cov.setIfInBounds u.1 true
    let cov₂ := cov₁.setIfInBounds v.1 true
    markEdgesCovered rest cov₂

private theorem markEdgesCovered_time {n : ℕ} (E : List (Fin n × Fin n)) (cov : Array Bool) :
    (markEdgesCovered E cov).time = E.length := by
  induction E generalizing cov with
  | nil => simp [markEdgesCovered]
  | cons uv rest ih =>
    rcases uv with ⟨u, v⟩
    simp [markEdgesCovered, ih, Nat.add_comm]

private theorem markEdgesCovered_size {n : ℕ} (E : List (Fin n × Fin n)) (cov : Array Bool) :
    (markEdgesCovered E cov).ret.size = cov.size := by
  induction E generalizing cov with
  | nil => simp [markEdgesCovered]
  | cons uv rest ih =>
    rcases uv with ⟨u, v⟩
    simp [markEdgesCovered, ih]

private theorem markEdgesCovered_getElem {n : ℕ} (E : List (Fin n × Fin n)) (cov : Array Bool)
    (hsize : cov.size = n) (i : Fin n) :
    (markEdgesCovered E cov).ret[i.1]'(by rw [markEdgesCovered_size, hsize]; exact i.2) =
      (cov[i.1]'(by omega) || E.any (fun uv => uv.1 == i || uv.2 == i)) := by
  induction E generalizing cov with
  | nil => simp [markEdgesCovered]
  | cons uv rest ih =>
    rcases uv with ⟨u, v⟩
    simp only [markEdgesCovered, TimeM.ret_bind, List.any_cons]
    have hs1 : (cov.setIfInBounds u.1 true).size = n := by simp [hsize]
    have hs2 : ((cov.setIfInBounds u.1 true).setIfInBounds v.1 true).size = n := by simp [hs1]
    rw [ih _ hs2, getElem_setIfInBounds_eq, getElem_setIfInBounds_eq]
    by_cases hvi : v.1 = i.1
    · have hveq : v = i := Fin.ext hvi
      simp [hveq]
    · by_cases hui : u.1 = i.1
      · have hueq : u = i := Fin.ext hui
        simp [hvi, hueq]
      · have hvne : (v == i) = false := beq_false_of_ne fun h => hvi (congrArg Fin.val h)
        have hune : (u == i) = false := beq_false_of_ne fun h => hui (congrArg Fin.val h)
        simp [hvi, hui, hvne, hune]

/-- Helper loop scanning indices `k, k+1, ..., n-1`: for each uncovered index `i`, adds edge
`(i, nbr i)` and marks both endpoints covered, charging 1 tick per step. -/
def addUncoveredLoop {n : ℕ} (nbr : Fin n → Fin n) (k : ℕ) (cov : Array Bool)
    (acc : List (Fin n × Fin n)) : TimeM ℕ (Array Bool × List (Fin n × Fin n)) :=
  if hk : k < n then do
    TimeM.tick 1
    let i : Fin n := ⟨k, hk⟩
    if cov.getD k false then
      addUncoveredLoop nbr (k + 1) cov acc
    else
      let j := nbr i
      let cov₁ := (cov.setIfInBounds k true).setIfInBounds j.1 true
      addUncoveredLoop nbr (k + 1) cov₁ ((i, j) :: acc)
  else
    pure (cov, acc)
termination_by n - k

private theorem addUncoveredLoop_time {n : ℕ} (nbr : Fin n → Fin n) (k : ℕ) (cov : Array Bool)
    (acc : List (Fin n × Fin n)) :
    (addUncoveredLoop nbr k cov acc).time = n - k := by
  unfold addUncoveredLoop
  split_ifs with hk hcov
  · simp only [TimeM.time_bind, TimeM.time_tick]
    rw [addUncoveredLoop_time]
    omega
  · simp only [TimeM.time_bind, TimeM.time_tick]
    rw [addUncoveredLoop_time]
    omega
  · simp only [TimeM.time_pure]
    omega
termination_by n - k

/-- Linear-time completion of an edge list `E` into a full edge cover by connecting every uncovered
point `i` to `nbr i` (`main.tex:286, 730`). -/
public def completeToCover {n : ℕ} (nbr : Fin n → Fin n) (E : List (Fin n × Fin n)) :
    TimeM ℕ (List (Fin n × Fin n)) := do
  TimeM.tick n
  let cov0 := Array.replicate n false
  let cov1 ← markEdgesCovered E cov0
  let res ← addUncoveredLoop nbr 0 cov1 E
  pure res.2

/-- Exact time bound for `completeToCover`: `2 * n + E.length` ticks (`O(n + |E|)`). -/
theorem completeToCover_time {n : ℕ} (nbr : Fin n → Fin n) (E : List (Fin n × Fin n)) :
    (completeToCover nbr E).time = 2 * n + E.length := by
  simp only [completeToCover, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
    markEdgesCovered_time, addUncoveredLoop_time, Nat.sub_zero]
  omega

private theorem addUncoveredLoop_spec [Fact (1 ≤ p)]
    (I : IndexedPointSet d p C) (nbr : Fin I.size → Fin I.size)
    (hnbr : ∀ i : Fin I.size, I.cl (I.pt (nbr i)) ≠ I.cl (I.pt i))
    (k : ℕ) (cov : Array Bool) (hcov_size : cov.size = I.size)
    (acc : List (Fin I.size × Fin I.size))
    (hacc_sub : edgesOfIndexList I acc ⊆ edgeSet I.toFinset I.cl)
    (hcov_sound : ∀ i : Fin I.size,
      cov[i.1]'(by omega) = true → I.pt i ∈ endpoints (edgesOfIndexList I acc))
    (hcov_done : ∀ i : Fin I.size, i.1 < k → cov[i.1]'(by omega) = true) :
    let res := (addUncoveredLoop nbr k cov acc).ret
    edgesOfIndexList I res.2 ⊆ edgeSet I.toFinset I.cl ∧
    endpoints (edgesOfIndexList I res.2) = I.toFinset ∧
    edgeCost (edgesOfIndexList I res.2) ≤
      edgeCost (edgesOfIndexList I acc) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin I.size =>
          k ≤ i.1 ∧ cov[i.1]'(by omega) = false), dist (I.pt i) (I.pt (nbr i)) := by
  classical
  unfold addUncoveredLoop
  split_ifs with hk hget
  · have hcovk : cov[k]'(by omega) = true := by
      simpa [Array.getD, hcov_size, hk] using hget
    have hdone' : ∀ i : Fin I.size, i.1 < k + 1 → cov[i.1]'(by omega) = true := by
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact hcov_done i hlt
      · simpa [heq] using hcovk
    have ih := addUncoveredLoop_spec I nbr hnbr (k + 1) cov hcov_size acc hacc_sub
      hcov_sound hdone'
    simp only [TimeM.ret_bind]
    refine ⟨ih.1, ih.2.1, ih.2.2.trans ?_⟩
    have hsub_sum :
        ∑ i ∈ Finset.univ.filter (fun i : Fin I.size =>
          k + 1 ≤ i.1 ∧ cov[i.1]'(by omega) = false), dist (I.pt i) (I.pt (nbr i)) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin I.size =>
          k ≤ i.1 ∧ cov[i.1]'(by omega) = false), dist (I.pt i) (I.pt (nbr i)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => dist_nonneg)
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨by omega, hi.2⟩
    linarith
  · have hcovk : cov[k]'(by omega) = false := by
      simpa [Array.getD, hcov_size, hk] using hget
    let ik : Fin I.size := ⟨k, hk⟩
    let j := nbr ik
    let cov₁ := (cov.setIfInBounds k true).setIfInBounds j.1 true
    have hcov₁_size : cov₁.size = I.size := by simp [cov₁, hcov_size]
    have hacc'_sub : edgesOfIndexList I ((ik, j) :: acc) ⊆ edgeSet I.toFinset I.cl := by
      rw [edgesOfIndexList_cons]
      intro e he
      rw [Finset.mem_insert] at he
      rcases he with rfl | he
      · exact mem_edgeSet_iff.mpr ⟨I.pt_mem_toFinset ik, I.pt_mem_toFinset j, (hnbr ik).symm⟩
      · exact hacc_sub he
    have hget_cov₁ : ∀ i : Fin I.size,
        cov₁[i.1]'(by omega) =
          if j.1 = i.1 then true else if k = i.1 then true else cov[i.1]'(by omega) := by
      intro i
      simp only [cov₁]
      rw [getElem_setIfInBounds_eq, getElem_setIfInBounds_eq]
    have hcov₁_sound : ∀ i : Fin I.size,
        cov₁[i.1]'(by omega) = true →
          I.pt i ∈ endpoints (edgesOfIndexList I ((ik, j) :: acc)) := by
      intro i hi
      rw [hget_cov₁ i] at hi
      rw [edgesOfIndexList_cons, endpoints_insert]
      split_ifs at hi with h1 h2
      · have : i = j := Fin.ext h1.symm
        subst this
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · have : i = ik := Fin.ext h2.symm
        subst this
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hcov_sound i hi))
    have hcov₁_done : ∀ i : Fin I.size, i.1 < k + 1 → cov₁[i.1]'(by omega) = true := by
      intro i hi
      rw [hget_cov₁ i]
      split_ifs with h1 h2
      · rfl
      · rfl
      · exact hcov_done i (by omega)
    have ih := addUncoveredLoop_spec I nbr hnbr (k + 1) cov₁ hcov₁_size ((ik, j) :: acc)
      hacc'_sub hcov₁_sound hcov₁_done
    simp only [TimeM.ret_bind]
    refine ⟨ih.1, ih.2.1, ih.2.2.trans ?_⟩
    have hedge_add : edgeCost (edgesOfIndexList I ((ik, j) :: acc)) ≤
        edgeCost (edgesOfIndexList I acc) + dist (I.pt ik) (I.pt j) := by
      rw [edgesOfIndexList_cons]
      by_cases hmem : s(I.pt ik, I.pt j) ∈ edgesOfIndexList I acc
      · rw [Finset.insert_eq_of_mem hmem]
        linarith [dist_nonneg (x := I.pt ik) (y := I.pt j)]
      · simp only [edgeCost, Finset.sum_insert hmem, edgeLen_mk]
        linarith
    let S_old := Finset.univ.filter (fun i : Fin I.size =>
      k ≤ i.1 ∧ cov[i.1]'(by omega) = false)
    let S_new := Finset.univ.filter (fun i : Fin I.size =>
      k + 1 ≤ i.1 ∧ cov₁[i.1]'(by omega) = false)
    have hik_mem : ik ∈ S_old := by
      simp [S_old, ik, hcovk]
    have hS_sub : S_new ⊆ S_old.erase ik := by
      intro i hi
      simp only [S_new, S_old, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
        true_and] at hi ⊢
      have hne_ik : i ≠ ik := fun h => by
        have := congrArg Fin.val h
        simp only [ik] at this
        omega
      have hfalse : cov[i.1]'(by omega) = false := by
        have h := hget_cov₁ i
        rw [hi.2] at h
        split_ifs at h; exact h.symm
      exact ⟨hne_ik, by omega, hfalse⟩
    have hsum_le : dist (I.pt ik) (I.pt j) + ∑ i ∈ S_new, dist (I.pt i) (I.pt (nbr i)) ≤
        ∑ i ∈ S_old, dist (I.pt i) (I.pt (nbr i)) := by
      calc dist (I.pt ik) (I.pt j) + ∑ i ∈ S_new, dist (I.pt i) (I.pt (nbr i))
          ≤ dist (I.pt ik) (I.pt (nbr ik)) +
              ∑ i ∈ S_old.erase ik, dist (I.pt i) (I.pt (nbr i)) :=
            add_le_add le_rfl
              (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ => dist_nonneg)
        _ = ∑ i ∈ S_old, dist (I.pt i) (I.pt (nbr i)) :=
            Finset.add_sum_erase S_old (fun i => dist (I.pt i) (I.pt (nbr i))) hik_mem
    linarith
  · simp only [TimeM.ret_pure]
    refine ⟨hacc_sub, Finset.Subset.antisymm (endpoints_subset_of_subset_edgeSet hacc_sub) ?_, ?_⟩
    · intro x hx
      obtain ⟨i, rfl⟩ := (I.mem_toFinset_iff x).mp hx
      exact hcov_sound i (hcov_done i (by omega))
    · have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin I.size =>
          k ≤ i.1 ∧ cov[i.1]'(by omega) = false), dist (I.pt i) (I.pt (nbr i)) :=
        Finset.sum_nonneg fun _ _ => dist_nonneg
      linarith
termination_by I.size - k

/-- General correctness theorem for `completeToCover`: covers all points in `S` and bounds the
resulting edge cost by `edgeCost E + ∑_{x ∈ S \ V(E)} dist(x, nbr(x))`. -/
theorem completeToCover_spec [Fact (1 ≤ p)]
    (I : IndexedPointSet d p C) (nbr : Fin I.size → Fin I.size)
    (hnbr : ∀ i : Fin I.size, I.cl (I.pt (nbr i)) ≠ I.cl (I.pt i))
    (E : List (Fin I.size × Fin I.size))
    (hE : edgesOfIndexList I E ⊆ edgeSet I.toFinset I.cl) :
    let res := completeToCover nbr E
    IsEdgeCover I.toFinset I.cl (edgesOfIndexList I res.ret) ∧
    edgeCost (edgesOfIndexList I res.ret) ≤
      edgeCost (edgesOfIndexList I E) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin I.size =>
          I.pt i ∉ endpoints (edgesOfIndexList I E)), dist (I.pt i) (I.pt (nbr i)) ∧
    res.time = 2 * I.size + E.length := by
  classical
  let cov0 := Array.replicate I.size false
  let cov1 := (markEdgesCovered E cov0).ret
  have hcov0_size : cov0.size = I.size := by simp [cov0]
  have hcov1_size : cov1.size = I.size := by
    rw [markEdgesCovered_size, hcov0_size]
  have hcov1_iff : ∀ i : Fin I.size,
      cov1[i.1]'(by omega) = true ↔ I.pt i ∈ endpoints (edgesOfIndexList I E) := by
    intro i
    have hget := markEdgesCovered_getElem E cov0 hcov0_size i
    change cov1[i.1]'(by omega) = true ↔ _
    rw [hget]
    have h0 : cov0[i.1]'(by omega) = false := by simp [cov0]
    rw [h0, Bool.false_or, List.any_eq_true]
    simp only [Bool.or_eq_true, beq_iff_eq, mem_endpoints_iff, mem_edgesOfIndexList_iff,
      Prod.exists]
    constructor
    · rintro ⟨u, v, huv, rfl | rfl⟩
      · exact ⟨s(I.pt u, I.pt v), ⟨u, v, huv, rfl⟩, Sym2.mem_mk_left _ _⟩
      · exact ⟨s(I.pt u, I.pt v), ⟨u, v, huv, rfl⟩, Sym2.mem_mk_right _ _⟩
    · rintro ⟨e, ⟨u, v, huv, rfl⟩, hmem⟩
      rw [Sym2.mem_iff] at hmem
      rcases hmem with h1 | h2
      · exact ⟨u, v, huv, Or.inl (I.pt_injective h1.symm)⟩
      · exact ⟨u, v, huv, Or.inr (I.pt_injective h2.symm)⟩
  have hloop := addUncoveredLoop_spec I nbr hnbr 0 cov1 hcov1_size E hE
    (fun i hi => (hcov1_iff i).mp hi) (fun i hi => absurd hi (Nat.not_lt_zero _))
  refine ⟨⟨?_, ?_⟩, ?_, completeToCover_time nbr E⟩
  · simpa [completeToCover, cov0, cov1] using hloop.1
  · simpa [completeToCover, cov0, cov1] using hloop.2.1
  · have hfilt : Finset.univ.filter (fun i : Fin I.size =>
        0 ≤ i.1 ∧ cov1[i.1]'(by omega) = false) =
        Finset.univ.filter (fun i : Fin I.size => I.pt i ∉ endpoints (edgesOfIndexList I E)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, Nat.zero_le, true_and]
      rw [← hcov1_iff i, Bool.eq_false_iff]
    have hbound := hloop.2.2
    rw [hfilt] at hbound
    simpa [completeToCover, cov0, cov1] using hbound

/-- **Lemma 3 (`lem-penalized`, `main.tex:282-290`)**: Given `E ⊆ E(S)` and exact nearest foreign
neighbors `nn`, `completeToCover nn E` computes in `O(n + |E|)` time a full edge cover `E'` of `S`
with `edgeCost E' ≤ penCost S (exactPhi S cl) E`. -/
theorem completeToCover_exact_spec [Fact (1 ≤ p)]
    (I : IndexedPointSet d p C) (nn : Fin I.size → Fin I.size)
    (hnn : ∀ i : Fin I.size,
      I.cl (I.pt (nn i)) ≠ I.cl (I.pt i) ∧
        dist (I.pt i) (I.pt (nn i)) = exactPhi I.toFinset I.cl (I.pt i))
    (E : List (Fin I.size × Fin I.size))
    (hE : edgesOfIndexList I E ⊆ edgeSet I.toFinset I.cl) :
    let res := completeToCover nn E
    IsEdgeCover I.toFinset I.cl (edgesOfIndexList I res.ret) ∧
    edgeCost (edgesOfIndexList I res.ret) ≤
      penCost I.toFinset (exactPhi I.toFinset I.cl) (edgesOfIndexList I E) ∧
    res.time = 2 * I.size + E.length := by
  classical
  have hspec := completeToCover_spec I nn (fun i => (hnn i).1) E hE
  refine ⟨hspec.1, ?_, hspec.2.2⟩
  have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin I.size =>
        I.pt i ∉ endpoints (edgesOfIndexList I E)), dist (I.pt i) (I.pt (nn i)) =
      ∑ x ∈ I.toFinset \ endpoints (edgesOfIndexList I E), exactPhi I.toFinset I.cl x := by
    refine Finset.sum_bij (fun i _ => I.pt i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_sdiff.mpr ⟨I.pt_mem_toFinset i, hi⟩
    · intro i _ j _ hij
      exact I.pt_injective hij
    · intro x hx
      rw [Finset.mem_sdiff] at hx
      obtain ⟨i, rfl⟩ := (I.mem_toFinset_iff x).mp hx.1
      exact ⟨i, by simp [hx.2], rfl⟩
    · intro i _
      exact (hnn i).2
  simpa [penCost, hsum] using hspec.2.1

/-- Equivalence of the exact penalized optimum and original optimum (`main.tex:278-294`):
`penOpt S cl (exactPhi S cl) = origOpt S cl`. -/
theorem penOpt_eq_origOpt_exact [Fact (1 ≤ p)]
    (S : Finset (LpPoint d p)) (cl : LpPoint d p → C)
    (hfn : HasForeignNeighbor S cl) :
    penOpt S cl (exactPhi S cl) = origOpt S cl := by
  classical
  apply le_antisymm (penOpt_le_origOpt hfn (exactPhi S cl))
  obtain ⟨E, hEsub, hEopt⟩ := exists_isOptimalPen S cl (exactPhi S cl)
  rw [← hEopt]
  have hchoose : ∀ x : LpPoint d p, x ∈ S → ∃ y ∈ S, cl y ≠ cl x ∧ dist x y = exactPhi S cl x :=
    fun x hx => exists_foreign_dist_eq_exactPhi (hfn x hx)
  let addEdges : Finset (Sym2 (LpPoint d p)) :=
    (S \ endpoints E).attach.image fun x =>
      s(x.1, (hchoose x.1 (Finset.mem_sdiff.mp x.2).1).choose)
  let E' := E ∪ addEdges
  have hE'sub : E' ⊆ edgeSet S cl := by
    refine Finset.union_subset hEsub ?_
    intro e he
    simp only [addEdges, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at he
    rcases he with ⟨x, hx, rfl⟩
    have hxS := (Finset.mem_sdiff.mp hx).1
    have hc := (hchoose x hxS).choose_spec
    exact mem_edgeSet_iff.mpr ⟨hxS, hc.1, hc.2.1.symm⟩
  have hE'cov : IsEdgeCover S cl E' := by
    refine ⟨hE'sub, Finset.Subset.antisymm (endpoints_subset_of_subset_edgeSet hE'sub) ?_⟩
    intro x hxS
    rw [endpoints_union, Finset.mem_union]
    by_cases hxE : x ∈ endpoints E
    · exact Or.inl hxE
    · right
      rw [mem_endpoints_iff]
      refine ⟨s(x, (hchoose x hxS).choose), ?_, Sym2.mem_mk_left _ _⟩
      simp only [addEdges, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨x, Finset.mem_sdiff.mpr ⟨hxS, hxE⟩, rfl⟩
  have hcost : edgeCost E' ≤ penCost S (exactPhi S cl) E := by
    calc edgeCost E' ≤ edgeCost E + edgeCost addEdges := edgeCost_union_le E addEdges
      _ ≤ edgeCost E + ∑ x ∈ (S \ endpoints E).attach,
            edgeLen s(x.1, (hchoose x.1 (Finset.mem_sdiff.mp x.2).1).choose) := by
          gcongr
          exact Finset.sum_image_le_of_nonneg (f := edgeLen (d := d) (p := p))
            (fun e _ => edgeLen_nonneg e)
      _ = edgeCost E + ∑ x ∈ S \ endpoints E, exactPhi S cl x := by
          congr 1
          rw [← Finset.sum_attach (s := S \ endpoints E) (f := exactPhi S cl)]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [edgeLen_mk]
          exact (hchoose x.1 (Finset.mem_sdiff.mp x.2).1).choose_spec.2.2
      _ = penCost S (exactPhi S cl) E := rfl
  exact (origOpt_le_of_isEdgeCover hE'cov).trans hcost

/-- **Lemma 17 (`main.tex:724-735`)**: Given `E ⊆ E(S)` and `(1 + ε)`-approximate nearest foreign
neighbors `ann` with scaled penalty `φ'(x) = dist(x, ann(x)) / (1 + ε)`, `completeToCover ann E`
computes in `O(n + |E|)` time a full edge cover `E'` of `S` with
`edgeCost E' ≤ (1 + ε) · penCost S φ' E`. -/
theorem completeToCover_approx_spec [Fact (1 ≤ p)]
    (I : IndexedPointSet d p C) {ε : ℝ} (hε : 0 ≤ ε)
    (ann : Fin I.size → Fin I.size)
    (hann : ∀ i : Fin I.size,
      IsApproxNearestForeign I.toFinset I.cl (1 + ε) (I.pt i) (I.pt (ann i)))
    (E : List (Fin I.size × Fin I.size))
    (hE : edgesOfIndexList I E ⊆ edgeSet I.toFinset I.cl) :
    let res := completeToCover ann E
    let pen' : LpPoint d p → ℝ := fun x =>
      if h : ∃ i : Fin I.size, I.pt i = x then
        dist x (I.pt (ann h.choose)) / (1 + ε)
      else 0
    IsEdgeCover I.toFinset I.cl (edgesOfIndexList I res.ret) ∧
    edgeCost (edgesOfIndexList I res.ret) ≤
      (1 + ε) * penCost I.toFinset pen' (edgesOfIndexList I E) ∧
    res.time = 2 * I.size + E.length := by
  classical
  have h1ε : (0 : ℝ) < 1 + ε := by linarith
  have hspec := completeToCover_spec I ann (fun i => (hann i).2.1) E hE
  refine ⟨hspec.1, ?_, hspec.2.2⟩
  let pen' : LpPoint d p → ℝ := fun x =>
    if h : ∃ i : Fin I.size, I.pt i = x then
      dist x (I.pt (ann h.choose)) / (1 + ε)
    else 0
  have hpen'_pt : ∀ i : Fin I.size, pen' (I.pt i) = dist (I.pt i) (I.pt (ann i)) / (1 + ε) := by
    intro i
    have hex : ∃ j : Fin I.size, I.pt j = I.pt i := ⟨i, rfl⟩
    simp only [pen', dite_eq_left hex]
    have hch : hex.choose = i := I.pt_injective hex.choose_spec
    rw [hch]
  have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin I.size =>
        I.pt i ∉ endpoints (edgesOfIndexList I E)), dist (I.pt i) (I.pt (ann i)) =
      (1 + ε) * ∑ x ∈ I.toFinset \ endpoints (edgesOfIndexList I E), pen' x := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun i _ => I.pt i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_sdiff.mpr ⟨I.pt_mem_toFinset i, hi⟩
    · intro i _ j _ hij
      exact I.pt_injective hij
    · intro x hx
      rw [Finset.mem_sdiff] at hx
      obtain ⟨i, rfl⟩ := (I.mem_toFinset_iff x).mp hx.1
      exact ⟨i, by simp [hx.2], rfl⟩
    · intro i _
      rw [hpen'_pt i, mul_div_cancel₀ _ h1ε.ne']
  have hcost_nonneg : 0 ≤ edgeCost (edgesOfIndexList I E) := edgeCost_nonneg _
  have hbound : edgeCost (edgesOfIndexList I (completeToCover ann E).ret) ≤
      edgeCost (edgesOfIndexList I E) +
        (1 + ε) * ∑ x ∈ I.toFinset \ endpoints (edgesOfIndexList I E), pen' x := by
    simpa [hsum] using hspec.2.1
  calc edgeCost (edgesOfIndexList I (completeToCover ann E).ret)
      ≤ edgeCost (edgesOfIndexList I E) +
          (1 + ε) * ∑ x ∈ I.toFinset \ endpoints (edgesOfIndexList I E), pen' x := hbound
    _ ≤ (1 + ε) * edgeCost (edgesOfIndexList I E) +
          (1 + ε) * ∑ x ∈ I.toFinset \ endpoints (edgesOfIndexList I E), pen' x := by
        nlinarith
    _ = (1 + ε) * penCost I.toFinset pen' (edgesOfIndexList I E) := by
        simp [penCost, mul_add]

end IndexedCompletion

end Papers.arxiv_2402_15837
