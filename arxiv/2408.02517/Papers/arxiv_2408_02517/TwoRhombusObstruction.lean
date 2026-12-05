module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Miranda, "Cobordism of domes over
   curves", arXiv:2408.02517, https://arxiv.org/abs/2408.02517, DOI:
   https://doi.org/10.1090/proc/17333. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_02517/README.md.
-/

public import Papers.arxiv_2408_02517.Defs
public import Papers.arxiv_2408_02517.SurfaceGluing
public import Papers.arxiv_2408_02517.MeasureZero
public import Papers.arxiv_2408_02517.BridgeGluing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.IntermediateValue

/-!
# Two-Rhombus Measure-Zero Obstruction and Counterexample to the Orientable Glazyrin–Pak Conjecture

This module formalizes Section 4 and Theorem 1.2 of Robert Miranda's *Cobordism of Domes Over
Curves* (arXiv:2408.02517), proving under standard Lean axioms that the set of pairs of unit
rhombi orientably cobordant to a third unit rhombus has Lebesgue measure zero on the full
bijective smooth-chart domain `rhombusPairChartDomain = ((0, π) × (-π, π])²` (including all
acutely folded rhombi with $\cos \varphi \le 0$) and across all four charts of the $2 \times 2$
smooth atlas covering all smooth points of $M_4^{\mathrm{sm}} \times M_4^{\mathrm{sm}}$,
constructing an integral curve of length $5$ not orientably cobordant to any unit rhombus, and
refuting the orientable Glazyrin–Pak conjecture.

## Main declarations

* Countable combinatorial genus-$3$ graph surfaces and measure-zero obstruction:
  `CombinatorialSurface3`, `CombinatorialSurface3.toSamplePolyhedronOption`,
  `AreRhombusModuliCobordantToOne`, `two_rhombi_moduli_cobordant_to_one_measure_zero`,
  `two_rhombi_cobordant_to_one_measure_zero`, `rhombusPairAtlasChart`,
  `areRhombusModuliCobordantToOne_shift_left`, `areRhombusModuliCobordantToOne_shift_right`,
  and `two_rhombi_moduli_cobordant_to_one_measure_zero_atlas`.
* $\mathrm{SO}(3)$ rotation of integral curves and $x$-axis hinge alignment: `rotateIntegralCurve`,
  `rhombusPairWitnessOpen`.
* Length-$5$ integral curve not orientably cobordant to any unit rhombus and refutation of the
  orientable Glazyrin–Pak conjecture: `exists_integralCurve_five_not_orientablyCobordant_rhombus`
  and `not_orientableGlazyrinPakConjecture`.
* Non-degeneracy witnesses: `exists_nonplanar_unitRhombus`,
  `exists_mem_rhombusPairChartDomain_cobordantToOne`, and
  `exists_mem_rhombusPairChartDomain_acute_cobordantToOne`.

## Source correspondence

Corresponds to `dome-cobordism.tex`:
* Section 1 (`lines 75–85`):
  `exists_integralCurve_five_not_orientablyCobordant_rhombus`,
  `not_orientableGlazyrinPakConjecture`.
* Section 4 (`lines 319–340`):
  `CombinatorialSurface3`, `AreRhombusModuliCobordantToOne`,
  `two_rhombi_moduli_cobordant_to_one_measure_zero`,
  `two_rhombi_cobordant_to_one_measure_zero`,
  `two_rhombi_moduli_cobordant_to_one_measure_zero_atlas`,
  `exists_integralCurve_five_not_orientablyCobordant_rhombus`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2408_02517

open scoped InnerProductSpace ContDiff Topology

/-! ### 1. Countability of Combinatorial Genus-3 Graph Surfaces and Measure-Zero Obstruction -/

section TwoRhombusMeasureZero

/-- Raw combinatorial data of a genus-$3$ oriented graph surface before imposing incidence and
orientability axioms. -/
structure CombinatorialSurface3 where
  /-- Number of vertices. -/
  numVerts : ℕ
  /-- Number of oriented half-edges. -/
  numEdges : ℕ
  /-- Edge-reversal map on half-edges. -/
  rev : Fin numEdges → Fin numEdges
  /-- Source vertex map. -/
  src : Fin numEdges → Fin numVerts
  /-- Target vertex map. -/
  dst : Fin numEdges → Fin numVerts
  /-- Number of triangular faces. -/
  numTris : ℕ
  /-- Boundary half-edges of each triangle. -/
  tri : Fin numTris → Fin 3 → Fin numEdges
  /-- Boundary half-edge lists of the three boundary components. -/
  bdry : Fin 3 → List (Fin numEdges)

instance : Countable CombinatorialSurface3 := by
  let enc : CombinatorialSurface3 →
      (nV : ℕ) × (nE : ℕ) × (nT : ℕ) × (Fin nE → Fin nE) × (Fin nE → Fin nV) ×
        (Fin nE → Fin nV) × (Fin nT → Fin 3 → Fin nE) × (Fin 3 → List (Fin nE)) :=
    fun c ↦ ⟨c.numVerts, c.numEdges, c.numTris, c.rev, c.src, c.dst, c.tri, c.bdry⟩
  refine Function.Injective.countable (f := enc) ?_
  intro a b h
  rcases a with ⟨nV₁, nE₁, rev₁, src₁, dst₁, nT₁, tri₁, bdry₁⟩
  rcases b with ⟨nV₂, nE₂, rev₂, src₂, dst₂, nT₂, tri₂, bdry₂⟩
  simp only [enc, Sigma.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rfl

/-- Convert a valid combinatorial surface whose three boundary components all have length $4$ into a
unit-edge-length `SamplePolyhedron 3`. -/
noncomputable def CombinatorialSurface3.toSamplePolyhedronOption (c : CombinatorialSurface3) :
    Option (SamplePolyhedron 3) := by
  classical
  exact if h :
      (∀ e, c.rev (c.rev e) = e) ∧
      (∀ e, c.rev e ≠ e) ∧
      (∀ e, c.src (c.rev e) = c.dst e) ∧
      (∀ t (k : Fin 3), c.dst (c.tri t k) = c.src (c.tri t (nextIdx k))) ∧
      (∀ i, c.bdry i ≠ []) ∧
      (∀ i (j : Fin (c.bdry i).length),
        c.dst ((c.bdry i)[j]) = c.src ((c.bdry i)[nextIdx j])) ∧
      (∀ e : Fin c.numEdges,
        (∑ t : Fin c.numTris, ∑ k : Fin 3, if c.tri t k = e then 1 else 0) +
          (∑ i : Fin 3, ((c.bdry i).map c.rev).count e) = 1) ∧
      (∀ i : Fin 3, (c.bdry i).length = 4) then
    some
      { surface :=
          { numVerts := c.numVerts
            numEdges := c.numEdges
            rev := c.rev
            rev_rev := h.1
            rev_ne := h.2.1
            src := c.src
            dst := c.dst
            src_rev := h.2.2.1
            numTris := c.numTris
            tri := c.tri
            tri_closed := h.2.2.2.1
            bdry := c.bdry
            bdry_nonempty := h.2.2.2.2.1
            bdry_closed := h.2.2.2.2.2.1
            oriented_edge_count := h.2.2.2.2.2.2.1 }
        len := fun _ ↦ 1
        len_pos := fun _ ↦ zero_lt_one
        len_rev := fun _ ↦ rfl
        tri_ineq := fun _ _ ↦ by norm_num
        bdry_nondeg := fun i _ ↦ by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          have hi : ((c.bdry i).length : ℝ) = 4 := by exact_mod_cast h.2.2.2.2.2.2.2 i
          linarith }
  else none

private theorem bdryPolygon_eq_rhombus_of_length_four (S : SamplePolyhedron 3)
    (hlen : ∀ i : Fin 3, (S.surface.bdry i).length = 4)
    (hunit : ∀ e : Fin S.surface.numEdges, S.len e = 1) (i : Fin 3) :
    S.bdryPolygon i = rhombusSamplePolygon := by
  ext
  · exact hlen i
  · refine Function.hfunext (by simp [hlen i]) fun j₁ j₂ _ ↦ ?_
    exact heq_of_eq (hunit _)

private noncomputable def badImageOfComb (c : CombinatorialSurface3) (ε₀ ε₁ : ℝ) :
    Set (Fin 4 → ℝ) := by
  classical
  exact match c.toSamplePolyhedronOption with
  | none => ∅
  | some S =>
    if hpoly : ∀ i : Fin 3, S.bdryPolygon i = rhombusSamplePolygon then
      (fun q : PolyhedronScheme S ↦
        ![⟪(polyhedronBoundaryMap S q 0).1 ⟨0, by rw [hpoly 0]; decide⟩,
            (polyhedronBoundaryMap S q 0).1 ⟨1, by rw [hpoly 0]; decide⟩⟫_ℝ,
          ε₀ * det3 ((polyhedronBoundaryMap S q 0).1 ⟨0, by rw [hpoly 0]; decide⟩)
            ((polyhedronBoundaryMap S q 0).1 ⟨1, by rw [hpoly 0]; decide⟩)
            ((polyhedronBoundaryMap S q 0).1 ⟨2, by rw [hpoly 0]; decide⟩),
          ⟪(polyhedronBoundaryMap S q 1).1 ⟨0, by rw [hpoly 1]; decide⟩,
            (polyhedronBoundaryMap S q 1).1 ⟨1, by rw [hpoly 1]; decide⟩⟫_ℝ,
          ε₁ * det3 ((polyhedronBoundaryMap S q 1).1 ⟨0, by rw [hpoly 1]; decide⟩)
            ((polyhedronBoundaryMap S q 1).1 ⟨1, by rw [hpoly 1]; decide⟩)
            ((polyhedronBoundaryMap S q 1).1 ⟨2, by rw [hpoly 1]; decide⟩)]) ''
          Set.univ
    else ∅

private theorem volume_badImageOfComb_eq_zero (c : CombinatorialSurface3) (ε₀ ε₁ : ℝ) :
    MeasureTheory.volume (badImageOfComb c ε₀ ε₁) = 0 := by
  unfold badImageOfComb
  cases h : c.toSamplePolyhedronOption with
  | none => simp
  | some S =>
    dsimp only
    split_ifs with hpoly
    · exact lemma_two_one_rhombus_measure_zero S hpoly ε₀ ε₁
    · simp

private theorem inv_mem_badImageOfComb_of_hasOrientableDome {σ₁ σ₂ σ₃ : UnitRhombus}
    (hdome : HasOrientableDome ![σ₁, σ₂, σ₃]) :
    ∃ (c : CombinatorialSurface3) (ε₀ : ({1, -1} : Finset ℝ)) (ε₁ : ({1, -1} : Finset ℝ)),
      ![rhombusInv4 (σ₁.toPolygonScheme (by omega)) 0,
        rhombusInv4 (σ₁.toPolygonScheme (by omega)) 1,
        rhombusInv4 (σ₂.toPolygonScheme (by omega)) 0,
        rhombusInv4 (σ₂.toPolygonScheme (by omega)) 1] ∈
        badImageOfComb c ε₀ ε₁ := by
  classical
  rcases hdome with ⟨S, v, hunit, hbdry⟩
  obtain ⟨hlen₀, rev₀, hv₀⟩ := hbdry 0
  obtain ⟨hlen₁, rev₁, hv₁⟩ := hbdry 1
  obtain ⟨hlen₂, _, _⟩ := hbdry 2
  have hlen_all : ∀ i : Fin 3, (S.bdry i).length = 4 := fun i ↦ by
    fin_cases i <;> assumption
  let c : CombinatorialSurface3 :=
    { numVerts := S.numVerts
      numEdges := S.numEdges
      rev := S.rev
      src := S.src
      dst := S.dst
      numTris := S.numTris
      tri := S.tri
      bdry := S.bdry }
  have hvalid :
      (∀ e, c.rev (c.rev e) = e) ∧
      (∀ e, c.rev e ≠ e) ∧
      (∀ e, c.src (c.rev e) = c.dst e) ∧
      (∀ t (k : Fin 3), c.dst (c.tri t k) = c.src (c.tri t (nextIdx k))) ∧
      (∀ i, c.bdry i ≠ []) ∧
      (∀ i (j : Fin (c.bdry i).length),
        c.dst ((c.bdry i)[j]) = c.src ((c.bdry i)[nextIdx j])) ∧
      (∀ e : Fin c.numEdges,
        (∑ t : Fin c.numTris, ∑ k : Fin 3, if c.tri t k = e then 1 else 0) +
          (∑ i : Fin 3, ((c.bdry i).map c.rev).count e) = 1) ∧
      (∀ i : Fin 3, (c.bdry i).length = 4) :=
    ⟨S.rev_rev, S.rev_ne, S.src_rev, S.tri_closed, S.bdry_nonempty, S.bdry_closed,
      S.oriented_edge_count, hlen_all⟩
  have hopt : ∃ S_poly : SamplePolyhedron 3,
      c.toSamplePolyhedronOption = some S_poly ∧
      S_poly.surface = S ∧
      ∀ e : Fin S_poly.surface.numEdges, S_poly.len e = 1 := by
    refine ⟨_, dite_eq_left hvalid, rfl, fun _ ↦ rfl⟩
  rcases hopt with ⟨S_poly, hc_opt, hsurf, hlen_one⟩
  have hpoly : ∀ i : Fin 3, S_poly.bdryPolygon i = rhombusSamplePolygon :=
    bdryPolygon_eq_rhombus_of_length_four S_poly (fun i ↦ by rw [hsurf]; exact hlen_all i) hlen_one
  let v' : Fin S_poly.surface.numVerts → E3 := hsurf ▸ v
  let q_edge : Fin S_poly.surface.numEdges → E3 :=
    fun e ↦ v' (S_poly.surface.dst e) - v' (S_poly.surface.src e)
  have hq_valid :
      (∀ e, ⟪q_edge e, q_edge e⟫_ℝ = S_poly.len e ^ 2) ∧
      (∀ e, q_edge (S_poly.surface.rev e) = -q_edge e) ∧
      (∀ t, q_edge (S_poly.surface.tri t 0) + q_edge (S_poly.surface.tri t 1) +
        q_edge (S_poly.surface.tri t 2) = 0) ∧
      (∀ h : Fin S_poly.surface.numEdges → ℤ,
        S_poly.surface.IsOneCycle h → ∑ e, (h e : ℝ) • q_edge e = 0) :=
    (polyhedronScheme_iff_exists_vertexMap S_poly q_edge).mpr ⟨v', fun _ ↦ rfl, fun e ↦ by
      rw [hlen_one e]
      cases hsurf
      exact hunit e⟩
  let q : PolyhedronScheme S_poly := ⟨q_edge, hq_valid⟩
  let p₁ : PolygonScheme rhombusSamplePolygon := σ₁.toPolygonScheme (by omega)
  let p₁r : PolygonScheme rhombusSamplePolygon := σ₁.reverse.toPolygonScheme (by omega)
  let p₂ : PolygonScheme rhombusSamplePolygon := σ₂.toPolygonScheme (by omega)
  let p₂r : PolygonScheme rhombusSamplePolygon := σ₂.reverse.toPolygonScheme (by omega)
  have hbdry_edge : ∀ (i : Fin 3) (hlen_i : (S.bdry i).length = 4) (rev_i : Bool)
      (hv_i : ∀ j : Fin 4,
        v (S.src ((S.bdry i)[hlen_i.symm ▸ j])) =
          (if rev_i then (![σ₁, σ₂, σ₃] i).reverse else ![σ₁, σ₂, σ₃] i).vertex j)
      (k : Fin (S_poly.bdryPolygon i).numEdges) (j : Fin 4) (hkj : k.1 = j.1),
      (polyhedronBoundaryMap S_poly q i).1 k =
        ((if rev_i then (![σ₁, σ₂, σ₃] i).reverse else ![σ₁, σ₂, σ₃] i).toPolygonScheme
          (by omega) : PolygonScheme rhombusSamplePolygon).1 ⟨j.1, j.2⟩ := by
    intro i hlen_i rev_i hv_i k j hkj
    cases hsurf
    have hval_cast : ∀ (m : ℕ) (hm : m = 4) (x : Fin 4), (hm.symm ▸ x : Fin m).1 = x.1 := by
      rintro _ rfl _; rfl
    have hk_eq : k = (hlen_i.symm ▸ j : Fin (S_poly.surface.bdry i).length) :=
      Fin.ext (hkj.trans (hval_cast _ hlen_i j).symm)
    rw [hk_eq]
    change v (S_poly.surface.dst ((S_poly.surface.bdry i)[hlen_i.symm ▸ j])) -
        v (S_poly.surface.src ((S_poly.surface.bdry i)[hlen_i.symm ▸ j])) =
      (if rev_i then (![σ₁, σ₂, σ₃] i).reverse else ![σ₁, σ₂, σ₃] i).vertex (nextIdx j) -
        (if rev_i then (![σ₁, σ₂, σ₃] i).reverse else ![σ₁, σ₂, σ₃] i).vertex j
    have hnext_cast : nextIdx (hlen_i.symm ▸ j : Fin (S_poly.surface.bdry i).length) =
        (hlen_i.symm ▸ nextIdx j : Fin (S_poly.surface.bdry i).length) :=
      Fin.ext (by
        rw [nextIdx_val, hval_cast _ hlen_i j, hval_cast _ hlen_i (nextIdx j), hlen_i,
          nextIdx_val])
    simp only [S_poly.surface.bdry_closed i (hlen_i.symm ▸ j), hnext_cast, hv_i (nextIdx j), hv_i j]
  let ε₀ : ({1, -1} : Finset ℝ) :=
    if rev₀ then ⟨-1, by simp⟩ else ⟨1, by simp⟩
  let ε₁ : ({1, -1} : Finset ℝ) :=
    if rev₁ then ⟨-1, by simp⟩ else ⟨1, by simp⟩
  refine ⟨c, ε₀, ε₁, ?_⟩
  unfold badImageOfComb
  rw [hc_opt]
  dsimp only
  rw [dite_eq_left hpoly]
  refine ⟨q, Set.mem_univ q, ?_⟩
  let j0 : Fin rhombusSamplePolygon.numEdges := ⟨0, by decide⟩
  let j1 : Fin rhombusSamplePolygon.numEdges := ⟨1, by decide⟩
  let j2 : Fin rhombusSamplePolygon.numEdges := ⟨2, by decide⟩
  have hinv_def0 : ∀ r : PolygonScheme rhombusSamplePolygon,
      ⟪r.1 j0, r.1 j1⟫_ℝ = rhombusInv4 r 0 := fun _ ↦ rfl
  have hinv_def1 : ∀ r : PolygonScheme rhombusSamplePolygon,
      det3 (r.1 j0) (r.1 j1) (r.1 j2) = rhombusInv4 r 1 := fun _ ↦ rfl
  have he0₀ : (polyhedronBoundaryMap S_poly q 0).1 ⟨0, by rw [hpoly 0]; decide⟩ =
      (if rev₀ then p₁r else p₁).1 j0 := by
    have h := hbdry_edge 0 hlen₀ rev₀ hv₀ ⟨0, by rw [hpoly 0]; decide⟩ 0 rfl
    cases rev₀ <;> exact h
  have he0₁ : (polyhedronBoundaryMap S_poly q 0).1 ⟨1, by rw [hpoly 0]; decide⟩ =
      (if rev₀ then p₁r else p₁).1 j1 := by
    have h := hbdry_edge 0 hlen₀ rev₀ hv₀ ⟨1, by rw [hpoly 0]; decide⟩ 1 rfl
    cases rev₀ <;> exact h
  have he0₂ : (polyhedronBoundaryMap S_poly q 0).1 ⟨2, by rw [hpoly 0]; decide⟩ =
      (if rev₀ then p₁r else p₁).1 j2 := by
    have h := hbdry_edge 0 hlen₀ rev₀ hv₀ ⟨2, by rw [hpoly 0]; decide⟩ 2 rfl
    cases rev₀ <;> exact h
  have he1₀ : (polyhedronBoundaryMap S_poly q 1).1 ⟨0, by rw [hpoly 1]; decide⟩ =
      (if rev₁ then p₂r else p₂).1 j0 := by
    have h := hbdry_edge 1 hlen₁ rev₁ hv₁ ⟨0, by rw [hpoly 1]; decide⟩ 0 rfl
    cases rev₁ <;> exact h
  have he1₁ : (polyhedronBoundaryMap S_poly q 1).1 ⟨1, by rw [hpoly 1]; decide⟩ =
      (if rev₁ then p₂r else p₂).1 j1 := by
    have h := hbdry_edge 1 hlen₁ rev₁ hv₁ ⟨1, by rw [hpoly 1]; decide⟩ 1 rfl
    cases rev₁ <;> exact h
  have he1₂ : (polyhedronBoundaryMap S_poly q 1).1 ⟨2, by rw [hpoly 1]; decide⟩ =
      (if rev₁ then p₂r else p₂).1 j2 := by
    have h := hbdry_edge 1 hlen₁ rev₁ hv₁ ⟨2, by rw [hpoly 1]; decide⟩ 2 rfl
    cases rev₁ <;> exact h
  have hc0 : ⟪(polyhedronBoundaryMap S_poly q 0).1 ⟨0, by rw [hpoly 0]; decide⟩,
      (polyhedronBoundaryMap S_poly q 0).1 ⟨1, by rw [hpoly 0]; decide⟩⟫_ℝ =
      rhombusInv4 p₁ 0 := by
    rw [he0₀, he0₁]
    cases rev₀
    · rw [ite_eq_right Bool.false_ne_true]
      exact hinv_def0 p₁
    · rw [ite_eq_left rfl, hinv_def0 p₁r]
      have hrev := congrFun (rhombusInv4_reverse σ₁) 0
      simpa only [Matrix.cons_val_zero] using hrev
  have hc1 : (ε₀ : ℝ) * det3
      ((polyhedronBoundaryMap S_poly q 0).1 ⟨0, by rw [hpoly 0]; decide⟩)
      ((polyhedronBoundaryMap S_poly q 0).1 ⟨1, by rw [hpoly 0]; decide⟩)
      ((polyhedronBoundaryMap S_poly q 0).1 ⟨2, by rw [hpoly 0]; decide⟩) =
      rhombusInv4 p₁ 1 := by
    rw [he0₀, he0₁, he0₂]
    cases rev₀
    · rw [ite_eq_right Bool.false_ne_true, hinv_def1 p₁]
      have hε : (ε₀ : ℝ) = 1 := by simp [ε₀]
      rw [hε, one_mul]
    · rw [ite_eq_left rfl, hinv_def1 p₁r]
      have hε : (ε₀ : ℝ) = -1 := by simp [ε₀]
      have hrev := congrFun (rhombusInv4_reverse σ₁) 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hrev
      rw [hε, hrev]
      ring
  have hc2 : ⟪(polyhedronBoundaryMap S_poly q 1).1 ⟨0, by rw [hpoly 1]; decide⟩,
      (polyhedronBoundaryMap S_poly q 1).1 ⟨1, by rw [hpoly 1]; decide⟩⟫_ℝ =
      rhombusInv4 p₂ 0 := by
    rw [he1₀, he1₁]
    cases rev₁
    · rw [ite_eq_right Bool.false_ne_true]
      exact hinv_def0 p₂
    · rw [ite_eq_left rfl, hinv_def0 p₂r]
      have hrev := congrFun (rhombusInv4_reverse σ₂) 0
      simpa only [Matrix.cons_val_zero] using hrev
  have hc3 : (ε₁ : ℝ) * det3
      ((polyhedronBoundaryMap S_poly q 1).1 ⟨0, by rw [hpoly 1]; decide⟩)
      ((polyhedronBoundaryMap S_poly q 1).1 ⟨1, by rw [hpoly 1]; decide⟩)
      ((polyhedronBoundaryMap S_poly q 1).1 ⟨2, by rw [hpoly 1]; decide⟩) =
      rhombusInv4 p₂ 1 := by
    rw [he1₀, he1₁, he1₂]
    cases rev₁
    · rw [ite_eq_right Bool.false_ne_true, hinv_def1 p₂]
      have hε : (ε₁ : ℝ) = 1 := by simp [ε₁]
      rw [hε, one_mul]
    · rw [ite_eq_left rfl, hinv_def1 p₂r]
      have hε : (ε₁ : ℝ) = -1 := by simp [ε₁]
      have hrev := congrFun (rhombusInv4_reverse σ₂) 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hrev
      rw [hε, hrev]
      ring
  dsimp only
  rw [hc0, hc1, hc2, hc3]

/-- A pair of unit rhombus moduli `(m₁, m₂)` is *orientably cobordant to a single unit rhombus*
if there exist representative unit rhombi `ρ₁, ρ₂, ρ₃` with moduli `m₁, m₂` (respectively) admitting
an orientable dome over `![ρ₁, ρ₂, ρ₃]`. -/
def AreRhombusModuliCobordantToOne
    (m : PolygonModuli rhombusSamplePolygon × PolygonModuli rhombusSamplePolygon) : Prop :=
  ∃ ρ₁ ρ₂ ρ₃ : UnitRhombus,
    polygonModuliMk (ρ₁.toPolygonScheme (by omega)) = m.1 ∧
    polygonModuliMk (ρ₂.toPolygonScheme (by omega)) = m.2 ∧
    HasOrientableDome ![ρ₁, ρ₂, ρ₃]

private theorem rhombusPairInvMap_mem_union_of_areRhombusModuliCobordantToOne
    {x : Fin 4 → ℝ} (hx : AreRhombusModuliCobordantToOne (rhombusPairModuliChart x)) :
    rhombusPairInvMap x ∈
      ⋃ (c : CombinatorialSurface3) (ε₀ : ({1, -1} : Finset ℝ))
        (ε₁ : ({1, -1} : Finset ℝ)),
        badImageOfComb c ε₀ ε₁ := by
  rcases hx with ⟨σ₁, σ₂, σ₃, hm₁, hm₂, hdome⟩
  have hinv₁ :
      rhombusInv4 (σ₁.toPolygonScheme (by omega)) = rhombusInv4 (rhombusChart (x 0) (x 1)) :=
    congrArg rhombusModuliInv4 hm₁
  have hinv₂ :
      rhombusInv4 (σ₂.toPolygonScheme (by omega)) = rhombusInv4 (rhombusChart (x 2) (x 3)) :=
    congrArg rhombusModuliInv4 hm₂
  rcases inv_mem_badImageOfComb_of_hasOrientableDome hdome with ⟨c, ε₀, ε₁, hmem⟩
  refine Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨ε₀, Set.mem_iUnion.mpr ⟨ε₁, ?_⟩⟩⟩
  rwa [hinv₁, hinv₂, ← rhombusPairInvMap_eq x] at hmem

/-- In the bijective smooth chart `rhombusPairModuliChart` on the full smooth-chart domain
`rhombusPairChartDomain = ((0, π) × (-π, π])²` (parametrizing the full generic smooth locus of
unit rhombus pairs, including all acutely folded rhombi with $\cos \varphi \le 0$), the pullback
of pairs of unit rhombus moduli orientably cobordant to a single unit rhombus has Lebesgue measure
zero. -/
theorem two_rhombi_moduli_cobordant_to_one_measure_zero :
    MeasureTheory.volume
      (rhombusPairChartDomain ∩
        rhombusPairModuliChart ⁻¹' {m | AreRhombusModuliCobordantToOne m}) = 0 := by
  let badUnion : Set (Fin 4 → ℝ) :=
    ⋃ (c : CombinatorialSurface3) (ε₀ : ({1, -1} : Finset ℝ)) (ε₁ : ({1, -1} : Finset ℝ)),
      badImageOfComb c ε₀ ε₁
  have hbadUnion_null : MeasureTheory.volume badUnion = 0 := by
    refine MeasureTheory.measure_iUnion_null fun c ↦ ?_
    refine MeasureTheory.measure_iUnion_null fun ε₀ ↦ ?_
    refine MeasureTheory.measure_iUnion_null fun ε₁ ↦ ?_
    exact volume_badImageOfComb_eq_zero c ε₀ ε₁
  have himg_sub :
      rhombusPairInvMap ''
        (rhombusPairChartDomain ∩
          rhombusPairModuliChart ⁻¹' {m | AreRhombusModuliCobordantToOne m}) ⊆
      badUnion := by
    rintro y ⟨x, ⟨_, hx⟩, rfl⟩
    exact rhombusPairInvMap_mem_union_of_areRhombusModuliCobordantToOne hx
  exact measure_preimage_rhombusPairInvMap_eq_zero Set.inter_subset_left
    (MeasureTheory.measure_mono_null himg_sub hbadUnion_null)

/-- The set of parameters `x ∈ rhombusPairChartDomain` (where
`rhombusPairChartDomain = ((0, π) × (-π, π])²` bijectively parametrizes the full generic smooth
locus of unit rhombus pairs, including all acutely folded rhombi with $\cos \varphi \le 0$) for
which the pair of unit rhombi `rhombusChartCurve (x 0) (x 1)` and `rhombusChartCurve (x 2) (x 3)`
is orientably cobordant to some third unit rhombus has Lebesgue measure zero in $\mathbb{R}^4$. -/
theorem two_rhombi_cobordant_to_one_measure_zero :
    MeasureTheory.volume
      {x ∈ rhombusPairChartDomain |
        ∃ ρ₃ : UnitRhombus,
          HasOrientableDome
            ![rhombusChartCurve (x 0) (x 1), rhombusChartCurve (x 2) (x 3), ρ₃]} = 0 := by
  refine MeasureTheory.measure_mono_null (fun x ⟨hxDom, ρ₃, hdome⟩ ↦ ?_)
    two_rhombi_moduli_cobordant_to_one_measure_zero
  refine ⟨hxDom, rhombusChartCurve (x 0) (x 1), rhombusChartCurve (x 2) (x 3), ρ₃, ?_, ?_, hdome⟩
  · change polygonModuliMk ((rhombusChartCurve (x 0) (x 1)).toPolygonScheme (by omega)) =
      rhombusModuliChart (x 0) (x 1)
    rw [rhombusChartCurve_toPolygonScheme]; rfl
  · change polygonModuliMk ((rhombusChartCurve (x 2) (x 3)).toPolygonScheme (by omega)) =
      rhombusModuliChart (x 2) (x 3)
    rw [rhombusChartCurve_toPolygonScheme]; rfl

/-- The $2 \times 2$ smooth atlas of bijective charts on
$M_4^{\mathrm{sm}} \times M_4^{\mathrm{sm}}$ indexed by `(s₁, s₂) : Bool × Bool`, applying the
cyclic edge shift `rhombusModuliShift` on each factor whose flag is `true`. -/
noncomputable def rhombusPairAtlasChart (s₁ s₂ : Bool) (x : Fin 4 → ℝ) :
    PolygonModuli rhombusSamplePolygon × PolygonModuli rhombusSamplePolygon :=
  ((if s₁ then rhombusModuliShift else id) (rhombusModuliChart (x 0) (x 1)),
   (if s₂ then rhombusModuliShift else id) (rhombusModuliChart (x 2) (x 3)))

private def shiftUnitRhombus (ρ : UnitRhombus) : UnitRhombus where
  vertex j := ρ.vertex (prevIdx j)
  unit_edge j := by
    rw [prevIdx_nextIdx]
    simpa [nextIdx_prevIdx] using ρ.unit_edge (prevIdx j)

private theorem shiftUnitRhombus_toPolygonScheme (ρ : UnitRhombus) :
    (shiftUnitRhombus ρ).toPolygonScheme (by omega) =
      rhombusShift (ρ.toPolygonScheme (by omega)) := by
  refine PolygonScheme.ext fun j ↦ ?_
  let j' : Fin 4 := ⟨j.1, j.2⟩
  change ρ.vertex (prevIdx (nextIdx j')) - ρ.vertex (prevIdx j') =
    ρ.vertex (nextIdx (prevIdx j')) - ρ.vertex (prevIdx j')
  rw [prevIdx_nextIdx, nextIdx_prevIdx]

private theorem rhombusShift_iter4 (p : PolygonScheme rhombusSamplePolygon) :
    rhombusShift (rhombusShift (rhombusShift (rhombusShift p))) = p := by
  refine PolygonScheme.ext fun j ↦ ?_
  have hj : prevIdx (prevIdx (prevIdx (prevIdx j))) = j := by
    rcases j with ⟨k, hk⟩
    change k < 4 at hk
    ext
    simp only [prevIdx_val]
    change ((((k + 4 - 1) % 4 + 4 - 1) % 4 + 4 - 1) % 4 + 4 - 1) % 4 = k
    omega
  exact congrArg p.1 hj

private theorem rhombusModuliShift_iter4 (m : PolygonModuli rhombusSamplePolygon) :
    rhombusModuliShift (rhombusModuliShift (rhombusModuliShift (rhombusModuliShift m))) = m := by
  induction m using Quotient.inductionOn with | _ p =>
  change polygonModuliMk (rhombusShift (rhombusShift (rhombusShift (rhombusShift p)))) =
    polygonModuliMk p
  rw [rhombusShift_iter4]

private theorem hasOrientableDome_shift_component (ρ : Fin 3 → UnitRhombus) (i₀ : Fin 3)
    (hdome : HasOrientableDome ρ) :
    HasOrientableDome (fun i ↦ if i = i₀ then shiftUnitRhombus (ρ i) else ρ i) := by
  classical
  rcases hdome with ⟨S, v, hunit, hbdry⟩
  obtain ⟨hlen₀, rev₀, hv₀⟩ := hbdry i₀
  dsimp only at hlen₀ hv₀
  let r : ℕ := if rev₀ then 1 else 3
  let bdry' : Fin 3 → List (Fin S.numEdges) :=
    fun i ↦ if i = i₀ then (S.bdry i).rotate r else S.bdry i
  have hlen_bdry' : ∀ i : Fin 3, (bdry' i).length = (S.bdry i).length := fun i ↦ by
    dsimp only [bdry']
    split_ifs
    · exact List.length_rotate (S.bdry i) r
    · rfl
  let S' : OrientedGraphSurface 3 :=
    { S with
      bdry := bdry'
      bdry_nonempty := fun i ↦ by
        intro hnil
        have hlen0 : (S.bdry i).length = 0 := by
          rw [← hlen_bdry' i, hnil]; rfl
        exact S.bdry_nonempty i (List.eq_nil_of_length_eq_zero hlen0)
      bdry_closed := fun i j ↦ by
        by_cases hi : i = i₀
        · subst hi
          have hpos : 0 < (S.bdry i).length := List.length_pos_iff.mpr (S.bdry_nonempty i)
          let k : Fin (S.bdry i).length := ⟨(j.1 + r) % (S.bdry i).length, Nat.mod_lt _ hpos⟩
          have hget1 : (bdry' i)[j] = (S.bdry i)[k] := by
            change (bdry' i)[j.1] = (S.bdry i)[k.1]
            simp only [bdry', ↓reduceIte, List.getElem_rotate, k]
          have hidx_next : ((nextIdx j).1 + r) % (S.bdry i).length = (nextIdx k).1 := by
            simp only [nextIdx_val, hlen_bdry' i, k]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              Nat.add_mod ((j.1 + r) % (S.bdry i).length) 1, Nat.mod_mod, ← Nat.add_mod,
              Nat.add_right_comm]
          have hget2 : (bdry' i)[nextIdx j] = (S.bdry i)[nextIdx k] := by
            change (bdry' i)[(nextIdx j).1] = (S.bdry i)[(nextIdx k).1]
            simp only [bdry', ↓reduceIte, List.getElem_rotate]
            congr 1
          rw [hget1, hget2]
          exact S.bdry_closed i k
        · have hlen_eq : (bdry' i).length = (S.bdry i).length := hlen_bdry' i
          let k : Fin (S.bdry i).length := ⟨j.1, hlen_eq ▸ j.2⟩
          have hget1 : (bdry' i)[j] = (S.bdry i)[k] := by
            change (bdry' i)[j.1] = (S.bdry i)[k.1]
            simp only [bdry', hi, ↓reduceIte, k]
          have hget2 : (bdry' i)[nextIdx j] = (S.bdry i)[nextIdx k] := by
            change (bdry' i)[(nextIdx j).1] = (S.bdry i)[(nextIdx k).1]
            simp only [bdry', hi, ↓reduceIte, nextIdx_val, k]
          rw [hget1, hget2]
          exact S.bdry_closed i k
      oriented_edge_count := fun e ↦ by
        have hsum : (∑ i : Fin 3, ((bdry' i).map S.rev).count e) =
            ∑ i : Fin 3, ((S.bdry i).map S.rev).count e := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [bdry']
          split_ifs
          · exact ((List.rotate_perm (S.bdry i) r).map S.rev).count_eq e
          · rfl
        rw [hsum]
        exact S.oriented_edge_count e }
  refine ⟨S', v, hunit, fun i ↦ ?_⟩
  have hval_cast : ∀ (m : ℕ) (hm : m = 4) (x : Fin 4), (hm.symm ▸ x : Fin m).1 = x.1 := by
    rintro _ rfl _; rfl
  by_cases hi : i = i₀
  · subst hi
    have hlen' : (S'.bdry i).length = 4 := (hlen_bdry' i).trans hlen₀
    refine ⟨hlen', rev₀, fun j ↦ ?_⟩
    dsimp only
    let j' : Fin 4 := ⟨(j.1 + r) % 4, Nat.mod_lt _ (by omega)⟩
    have hget : (S'.bdry i)[hlen'.symm ▸ j] = (S.bdry i)[hlen₀.symm ▸ j'] := by
      change (bdry' i)[(hlen'.symm ▸ j : Fin (S'.bdry i).length).1] =
        (S.bdry i)[(hlen₀.symm ▸ j' : Fin (S.bdry i).length).1]
      simp only [bdry', ↓reduceIte, List.getElem_rotate, hval_cast _ hlen' j, hlen₀]
      congr 1
      exact (hval_cast _ hlen₀ j').symm
    rw [hget, hv₀ j']
    simp only [↓reduceIte]
    cases rev₀
    · simp only [Bool.false_eq_true, ↓reduceIte, j', r]
      rfl
    · simp only [↓reduceIte, j', r, IntegralCurve.reverse_vertex]
      change (ρ i).vertex (revIdx (nextIdx j)) = (ρ i).vertex (prevIdx (revIdx j))
      rw [revIdx_nextIdx]
  · obtain ⟨hlen, rev, hv⟩ := hbdry i
    dsimp only at hlen hv
    have hlen' : (S'.bdry i).length = 4 := (hlen_bdry' i).trans hlen
    refine ⟨hlen', rev, fun j ↦ ?_⟩
    dsimp only
    have hget : (S'.bdry i)[hlen'.symm ▸ j] = (S.bdry i)[hlen.symm ▸ j] := by
      change (bdry' i)[(hlen'.symm ▸ j : Fin (S'.bdry i).length).1] =
        (S.bdry i)[(hlen.symm ▸ j : Fin (S.bdry i).length).1]
      simp only [bdry', hi, ↓reduceIte, hval_cast _ hlen' j, hval_cast _ hlen j]
    rw [hget, hv j]
    simp only [hi, ↓reduceIte]

private theorem areRhombusModuliCobordantToOne_shift_left_imp
    {m₁ m₂ : PolygonModuli rhombusSamplePolygon}
    (h : AreRhombusModuliCobordantToOne (m₁, m₂)) :
    AreRhombusModuliCobordantToOne (rhombusModuliShift m₁, m₂) := by
  rcases h with ⟨ρ₁, ρ₂, ρ₃, hm₁, hm₂, hdome⟩
  have hdome' : HasOrientableDome ![shiftUnitRhombus ρ₁, ρ₂, ρ₃] := by
    have hsh := hasOrientableDome_shift_component ![ρ₁, ρ₂, ρ₃] 0 hdome
    exact HasOrientableDome.of_equiv (Equiv.refl (Fin 3))
      (fun i ↦ by fin_cases i <;> rfl)
      (fun i j ↦ by fin_cases i <;> rfl) hsh
  refine ⟨shiftUnitRhombus ρ₁, ρ₂, ρ₃, ?_, hm₂, hdome'⟩
  rw [shiftUnitRhombus_toPolygonScheme, ← rhombusModuliShift_mk, hm₁]

private theorem areRhombusModuliCobordantToOne_shift_right_imp
    {m₁ m₂ : PolygonModuli rhombusSamplePolygon}
    (h : AreRhombusModuliCobordantToOne (m₁, m₂)) :
    AreRhombusModuliCobordantToOne (m₁, rhombusModuliShift m₂) := by
  rcases h with ⟨ρ₁, ρ₂, ρ₃, hm₁, hm₂, hdome⟩
  have hdome' : HasOrientableDome ![ρ₁, shiftUnitRhombus ρ₂, ρ₃] := by
    have hsh := hasOrientableDome_shift_component ![ρ₁, ρ₂, ρ₃] 1 hdome
    exact HasOrientableDome.of_equiv (Equiv.refl (Fin 3))
      (fun i ↦ by fin_cases i <;> rfl)
      (fun i j ↦ by fin_cases i <;> rfl) hsh
  refine ⟨ρ₁, shiftUnitRhombus ρ₂, ρ₃, hm₁, ?_, hdome'⟩
  rw [shiftUnitRhombus_toPolygonScheme, ← rhombusModuliShift_mk, hm₂]

/-- `AreRhombusModuliCobordantToOne` is invariant under the cyclic edge shift `rhombusModuliShift`
on the first rhombus factor. -/
theorem areRhombusModuliCobordantToOne_shift_left
    (m₁ m₂ : PolygonModuli rhombusSamplePolygon) :
    AreRhombusModuliCobordantToOne (rhombusModuliShift m₁, m₂) ↔
      AreRhombusModuliCobordantToOne (m₁, m₂) := by
  refine ⟨fun h ↦ ?_, areRhombusModuliCobordantToOne_shift_left_imp⟩
  have h3 := areRhombusModuliCobordantToOne_shift_left_imp
    (areRhombusModuliCobordantToOne_shift_left_imp
      (areRhombusModuliCobordantToOne_shift_left_imp h))
  rwa [rhombusModuliShift_iter4] at h3

/-- `AreRhombusModuliCobordantToOne` is invariant under the cyclic edge shift `rhombusModuliShift`
on the second rhombus factor. -/
theorem areRhombusModuliCobordantToOne_shift_right
    (m₁ m₂ : PolygonModuli rhombusSamplePolygon) :
    AreRhombusModuliCobordantToOne (m₁, rhombusModuliShift m₂) ↔
      AreRhombusModuliCobordantToOne (m₁, m₂) := by
  refine ⟨fun h ↦ ?_, areRhombusModuliCobordantToOne_shift_right_imp⟩
  have h3 := areRhombusModuliCobordantToOne_shift_right_imp
    (areRhombusModuliCobordantToOne_shift_right_imp
      (areRhombusModuliCobordantToOne_shift_right_imp h))
  rwa [rhombusModuliShift_iter4] at h3

/-- In every chart of the $2 \times 2$ smooth atlas `rhombusPairAtlasChart s₁ s₂` covering all
smooth points of $M_4^{\mathrm{sm}} \times M_4^{\mathrm{sm}}$ (including the codimension-$1$
seams where $|\langle p_0, p_1 \rangle| = 1$), the pullback of pairs of unit rhombus moduli
orientably cobordant to a single unit rhombus has Lebesgue measure zero. -/
theorem two_rhombi_moduli_cobordant_to_one_measure_zero_atlas (s₁ s₂ : Bool) :
    MeasureTheory.volume
      (rhombusPairChartDomain ∩
        rhombusPairAtlasChart s₁ s₂ ⁻¹' {m | AreRhombusModuliCobordantToOne m}) = 0 := by
  have heq :
      rhombusPairAtlasChart s₁ s₂ ⁻¹' {m | AreRhombusModuliCobordantToOne m} =
        rhombusPairModuliChart ⁻¹' {m | AreRhombusModuliCobordantToOne m} := by
    ext x
    change AreRhombusModuliCobordantToOne (rhombusPairAtlasChart s₁ s₂ x) ↔
      AreRhombusModuliCobordantToOne
        (rhombusModuliChart (x 0) (x 1), rhombusModuliChart (x 2) (x 3))
    cases s₁ <;> cases s₂ <;>
      simp only [rhombusPairAtlasChart, Bool.false_eq_true, ↓reduceIte, id_eq]
    · exact areRhombusModuliCobordantToOne_shift_right _ _
    · exact areRhombusModuliCobordantToOne_shift_left _ _
    · exact (areRhombusModuliCobordantToOne_shift_left _ _).trans
        (areRhombusModuliCobordantToOne_shift_right _ _)
  rw [heq]
  exact two_rhombi_moduli_cobordant_to_one_measure_zero

end TwoRhombusMeasureZero

/-! ### 2. `SO(3)` Rotation of Integral Curves and Hinge Alignment -/

section HingeAlignment

/-- Rotate all vertices of an integral curve `γ` by `g ∈ SO(3)`. -/
def rotateIntegralCurve {n : ℕ} (g : SO3) (γ : IntegralCurve n) : IntegralCurve n where
  vertex i := so3Act g (γ.vertex i)
  unit_edge i := by
    rw [dist_so3Act]
    exact γ.unit_edge i

@[simp, grind =]
theorem rotateIntegralCurve_vertex {n : ℕ} (g : SO3) (γ : IntegralCurve n) (i : Fin n) :
    (rotateIntegralCurve g γ).vertex i = so3Act g (γ.vertex i) := rfl

@[simp, grind =]
theorem rotateIntegralCurve_toPolygonScheme {n : ℕ} (hn : 3 ≤ n) (g : SO3)
    (γ : IntegralCurve n) :
    (rotateIntegralCurve g γ).toPolygonScheme hn = g • γ.toPolygonScheme hn := by
  ext j c
  change (so3Act g (γ.vertex (nextIdx j)) - so3Act g (γ.vertex j)).ofLp c =
    (so3Act g (γ.vertex (nextIdx j) - γ.vertex j)).ofLp c
  rw [so3Act_sub]

private noncomputable def rotXMat (ψ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0],
    ![0, Real.cos ψ, -Real.sin ψ],
    ![0, Real.sin ψ, Real.cos ψ]]

private noncomputable def rotX (ψ : ℝ) : SO3 :=
  ⟨rotXMat ψ, by
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    refine ⟨Matrix.mem_unitaryGroup_iff'.mpr ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j
      · simp [rotXMat, Matrix.mul_apply, Fin.sum_univ_three]
      · simp [rotXMat, Matrix.mul_apply, Fin.sum_univ_three]
      · simp [rotXMat, Matrix.mul_apply, Fin.sum_univ_three]
      · simp [rotXMat, Matrix.mul_apply, Fin.sum_univ_three]
      · simp [rotXMat, Matrix.mul_apply, Fin.sum_univ_three, ← sq]
      · simp [rotXMat, Matrix.mul_apply, Fin.sum_univ_three, mul_comm (Real.sin ψ)]
      · simp [rotXMat, Matrix.mul_apply, Fin.sum_univ_three]
      · simp [rotXMat, Matrix.mul_apply, Fin.sum_univ_three, mul_comm (Real.sin ψ)]
      · simp [rotXMat, Matrix.mul_apply, Fin.sum_univ_three, ← sq]
    · rw [Matrix.det_fin_three]
      simp [rotXMat, ← sq]⟩

private theorem rhombusChartCurve_vertex_zero (θ φ : ℝ) :
    (rhombusChartCurve θ φ).vertex 0 = 0 := by
  change (0 : E3) + ∑ k ∈ Finset.univ.filter (fun k : Fin 4 ↦ k.1 < (0 : Fin 4).1),
    (rhombusChart θ φ).1 ⟨k.1, k.2⟩ = 0
  simp

private theorem rhombusChartCurve_vertex_one (θ φ : ℝ) :
    (rhombusChartCurve θ φ).vertex 1 = WithLp.toLp 2 ![1, 0, 0] := by
  have hfilt : Finset.univ.filter (fun k : Fin 4 ↦ k.1 < (1 : Fin 4).1) = {0} := by
    ext k; fin_cases k <;> simp
  change (0 : E3) + ∑ k ∈ Finset.univ.filter (fun k : Fin 4 ↦ k.1 < (1 : Fin 4).1),
    (rhombusChart θ φ).1 ⟨k.1, k.2⟩ = _
  rw [hfilt, Finset.sum_singleton, zero_add]
  change rhombusEdgeVec θ φ 0 = _
  have he0 : rhombusEdgeVec θ φ 0 = WithLp.toLp 2 ![1, 0, 0] := rfl
  rw [he0]

private theorem rhombusChartCurve_vertex_two (θ φ : ℝ) :
    (rhombusChartCurve θ φ).vertex 2 = WithLp.toLp 2 ![1 + Real.cos θ, Real.sin θ, 0] := by
  have hfilt : Finset.univ.filter (fun k : Fin 4 ↦ k.1 < (2 : Fin 4).1) = {0, 1} := by
    ext k; fin_cases k <;> simp
  change (0 : E3) + ∑ k ∈ Finset.univ.filter (fun k : Fin 4 ↦ k.1 < (2 : Fin 4).1),
    (rhombusChart θ φ).1 ⟨k.1, k.2⟩ = _
  rw [hfilt]
  let i0 : Fin rhombusSamplePolygon.numEdges := ⟨0, by decide⟩
  let i1 : Fin rhombusSamplePolygon.numEdges := ⟨1, by decide⟩
  have hne : i0 ≠ i1 := by decide
  have hpair : ∑ k ∈ ({i0, i1} : Finset (Fin rhombusSamplePolygon.numEdges)),
      (rhombusChart θ φ).1 k = (rhombusChart θ φ).1 i0 + (rhombusChart θ φ).1 i1 :=
    Finset.sum_pair hne
  change 0 + ∑ k ∈ ({i0, i1} : Finset (Fin rhombusSamplePolygon.numEdges)),
    (rhombusChart θ φ).1 k = _
  rw [hpair]
  have he0 : (rhombusChart θ φ).1 i0 = WithLp.toLp 2 ![1, 0, 0] := rfl
  have he1 : (rhombusChart θ φ).1 i1 = WithLp.toLp 2 ![Real.cos θ, Real.sin θ, 0] := rfl
  rw [he0, he1]
  ext c
  fin_cases c <;> simp

private theorem rotX_rhombusChartCurve_vertex_zero (ψ θ φ : ℝ) :
    (rotateIntegralCurve (rotX ψ) (rhombusChartCurve θ φ)).vertex 0 = 0 := by
  simp [rhombusChartCurve_vertex_zero]

private theorem rotX_rhombusChartCurve_vertex_one (ψ θ φ : ℝ) :
    (rotateIntegralCurve (rotX ψ) (rhombusChartCurve θ φ)).vertex 1 =
      WithLp.toLp 2 ![1, 0, 0] := by
  rw [rotateIntegralCurve_vertex, rhombusChartCurve_vertex_one]
  change WithLp.toLp 2 (Matrix.mulVec (rotXMat ψ) ![1, 0, 0]) = _
  ext c
  fin_cases c <;> simp [rotXMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem rotX_rhombusChartCurve_vertex_two (ψ θ φ : ℝ) :
    (rotateIntegralCurve (rotX ψ) (rhombusChartCurve θ φ)).vertex 2 =
      WithLp.toLp 2 ![1 + Real.cos θ, Real.sin θ * Real.cos ψ, Real.sin θ * Real.sin ψ] := by
  rw [rotateIntegralCurve_vertex, rhombusChartCurve_vertex_two]
  change WithLp.toLp 2 (Matrix.mulVec (rotXMat ψ) ![1 + Real.cos θ, Real.sin θ, 0]) = _
  ext c
  fin_cases c <;> simp [rotXMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- Open subset of `rhombusPairOpenChartDomain` where the two rhombus angles `θ₁ = x 0` and
`θ₂ = x 2` satisfy `|θ₁ - θ₂| < π/3` and `π/3 < θ₁ + θ₂ < 5π/3`. -/
noncomputable def rhombusPairWitnessOpen : Set (Fin 4 → ℝ) :=
  {x ∈ rhombusPairOpenChartDomain |
    |x 0 - x 2| < Real.pi / 3 ∧ Real.pi / 3 < x 0 + x 2 ∧ x 0 + x 2 < 5 * Real.pi / 3}

private theorem isOpen_rhombusPairWitnessOpen : IsOpen rhombusPairWitnessOpen := by
  have hp0 : Continuous (fun x : Fin 4 → ℝ ↦ x 0) := continuous_apply 0
  have hp2 : Continuous (fun x : Fin 4 → ℝ ↦ x 2) := continuous_apply 2
  have hc1 : IsOpen {x : Fin 4 → ℝ | |x 0 - x 2| < Real.pi / 3} :=
    isOpen_lt (hp0.sub hp2).abs continuous_const
  have hc2 : IsOpen {x : Fin 4 → ℝ | Real.pi / 3 < x 0 + x 2} :=
    isOpen_lt continuous_const (hp0.add hp2)
  have hc3 : IsOpen {x : Fin 4 → ℝ | x 0 + x 2 < 5 * Real.pi / 3} :=
    isOpen_lt (hp0.add hp2) continuous_const
  exact isOpen_rhombusPairOpenChartDomain.inter (hc1.inter (hc2.inter hc3))

private theorem nonempty_rhombusPairWitnessOpen : rhombusPairWitnessOpen.Nonempty := by
  refine ⟨![Real.pi / 2, 0, Real.pi / 2, 0], ?_⟩
  have hpi := Real.pi_pos
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp <;> linarith

private theorem dist_vertex_two_rotX_sq (θ₁ φ₁ θ₂ φ₂ ψ : ℝ) :
    dist ((rhombusChartCurve θ₁ φ₁).vertex 2)
      ((rotateIntegralCurve (rotX ψ) (rhombusChartCurve θ₂ φ₂)).vertex 2) ^ 2 =
      2 - 2 * Real.cos θ₁ * Real.cos θ₂ - 2 * Real.sin θ₁ * Real.sin θ₂ * Real.cos ψ := by
  rw [rhombusChartCurve_vertex_two, rotX_rhombusChartCurve_vertex_two, EuclideanSpace.dist_eq,
    Real.sq_sqrt (by positivity)]
  simp only [Fin.sum_univ_three, Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  rw [sq_abs, sq_abs, sq_abs]
  have hs1 := Real.sin_sq_add_cos_sq θ₁
  have hs2 := Real.sin_sq_add_cos_sq θ₂
  have hsp := Real.sin_sq_add_cos_sq ψ
  calc (1 + Real.cos θ₁ - (1 + Real.cos θ₂)) ^ 2 +
        (Real.sin θ₁ - Real.sin θ₂ * Real.cos ψ) ^ 2 +
        (0 - Real.sin θ₂ * Real.sin ψ) ^ 2
      = (Real.sin θ₁ ^ 2 + Real.cos θ₁ ^ 2) +
          (Real.sin θ₂ ^ 2 * (Real.sin ψ ^ 2 + Real.cos ψ ^ 2) + Real.cos θ₂ ^ 2) -
          2 * Real.cos θ₁ * Real.cos θ₂ - 2 * Real.sin θ₁ * Real.sin θ₂ * Real.cos ψ := by ring
    _ = 2 - 2 * Real.cos θ₁ * Real.cos θ₂ - 2 * Real.sin θ₁ * Real.sin θ₂ * Real.cos ψ := by
        rw [hs1, hsp, mul_one, hs2]; ring

private theorem exists_rotX_dist_vertex_two_eq_one {x : Fin 4 → ℝ}
    (hx : x ∈ rhombusPairWitnessOpen) :
    ∃ ψ : ℝ, dist ((rhombusChartCurve (x 0) (x 1)).vertex 2)
      ((rotateIntegralCurve (rotX ψ) (rhombusChartCurve (x 2) (x 3))).vertex 2) = 1 := by
  let f : ℝ → ℝ := fun ψ ↦
    dist ((rhombusChartCurve (x 0) (x 1)).vertex 2)
      ((rotateIntegralCurve (rotX ψ) (rhombusChartCurve (x 2) (x 3))).vertex 2) ^ 2
  have hf_eq : ∀ ψ, f ψ =
      2 - 2 * Real.cos (x 0) * Real.cos (x 2) -
        2 * Real.sin (x 0) * Real.sin (x 2) * Real.cos ψ :=
    fun ψ ↦ dist_vertex_two_rotX_sq (x 0) (x 1) (x 2) (x 3) ψ
  have hf_cont : Continuous f := by
    rw [show f = fun ψ ↦
        2 - 2 * Real.cos (x 0) * Real.cos (x 2) -
          2 * Real.sin (x 0) * Real.sin (x 2) * Real.cos ψ from funext hf_eq]
    fun_prop
  have hpi := Real.pi_pos
  have hf0 : f 0 < 1 := by
    rw [hf_eq 0, Real.cos_zero, mul_one]
    have hcos_sub : Real.cos (x 0 - x 2) =
        Real.cos (x 0) * Real.cos (x 2) + Real.sin (x 0) * Real.sin (x 2) :=
      Real.cos_sub (x 0) (x 2)
    have habs_mem : |x 0 - x 2| ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨abs_nonneg _, by linarith [hx.2.1]⟩
    have hpi3_mem : Real.pi / 3 ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith, by linarith⟩
    have hlt : Real.cos (Real.pi / 3) < Real.cos |x 0 - x 2| :=
      Real.strictAntiOn_cos habs_mem hpi3_mem hx.2.1
    rw [Real.cos_abs, Real.cos_pi_div_three] at hlt
    linarith
  have hfpi : 1 < f Real.pi := by
    rw [hf_eq Real.pi, Real.cos_pi]
    have hcos_add : Real.cos (x 0 + x 2) =
        Real.cos (x 0) * Real.cos (x 2) - Real.sin (x 0) * Real.sin (x 2) :=
      Real.cos_add (x 0) (x 2)
    have hpi3_mem : Real.pi / 3 ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith, by linarith⟩
    have hcos_lt : Real.cos (x 0 + x 2) < 1 / 2 := by
      by_cases hle : x 0 + x 2 ≤ Real.pi
      · have hmem : x 0 + x 2 ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith [hx.2.2.1], hle⟩
        have hlt := Real.strictAntiOn_cos hpi3_mem hmem hx.2.2.1
        rwa [Real.cos_pi_div_three] at hlt
      · push Not at hle
        have hmem : 2 * Real.pi - (x 0 + x 2) ∈ Set.Icc (0 : ℝ) Real.pi :=
          ⟨by linarith [hx.2.2.2], by linarith⟩
        have hlt := Real.strictAntiOn_cos hpi3_mem hmem (by linarith [hx.2.2.2])
        rw [Real.cos_pi_div_three, Real.cos_two_pi_sub] at hlt
        exact hlt
    linarith
  have hivt : (1 : ℝ) ∈ Set.Icc (f 0) (f Real.pi) := ⟨le_of_lt hf0, le_of_lt hfpi⟩
  obtain ⟨ψ, _, hψ⟩ := intermediate_value_Icc (le_of_lt hpi) hf_cont.continuousOn hivt
  refine ⟨ψ, ?_⟩
  have hsq : dist ((rhombusChartCurve (x 0) (x 1)).vertex 2)
      ((rotateIntegralCurve (rotX ψ) (rhombusChartCurve (x 2) (x 3))).vertex 2) ^ 2 = 1 ^ 2 := by
    simpa [f] using hψ
  exact (sq_eq_sq₀ dist_nonneg zero_le_one).mp hsq

end HingeAlignment

/-! ### 3. Single-Triangle Pentagon Cobordism (Theorem 1.2) and Conjecture 1.1 Refutation -/

section PentagonObstruction


private theorem not_exists_areOrientablyCobordant_rhombus_of_glued
    {x : Fin 4 → ℝ} (hx_not_bad : ¬ AreRhombusModuliCobordantToOne (rhombusPairModuliChart x))
    (ψ : ℝ)
    (h22 : dist ((rhombusChartCurve (x 0) (x 1)).vertex 2)
      ((rotateIntegralCurve (rotX ψ) (rhombusChartCurve (x 2) (x 3))).vertex 2) = 1) :
    ∀ ρ₃ : UnitRhombus,
      ¬ AreOrientablyCobordant
        (glueTwoRhombiPentagon (rhombusChartCurve (x 0) (x 1))
          (rotateIntegralCurve (rotX ψ) (rhombusChartCurve (x 2) (x 3)))
          ((rhombusChartCurve_vertex_zero (x 0) (x 1)).trans
            (rotX_rhombusChartCurve_vertex_zero ψ (x 2) (x 3)).symm)
          h22)
        ρ₃ := by
  let ρ₁ := rhombusChartCurve (x 0) (x 1)
  let ρ₂' := rotateIntegralCurve (rotX ψ) (rhombusChartCurve (x 2) (x 3))
  have h0 : ρ₁.vertex 0 = ρ₂'.vertex 0 :=
    (rhombusChartCurve_vertex_zero (x 0) (x 1)).trans
      (rotX_rhombusChartCurve_vertex_zero ψ (x 2) (x 3)).symm
  have h1 : ρ₁.vertex 1 = ρ₂'.vertex 1 :=
    (rhombusChartCurve_vertex_one (x 0) (x 1)).trans
      (rotX_rhombusChartCurve_vertex_one ψ (x 2) (x 3)).symm
  intro ρ₃ hcob
  have hdome : HasOrientableDome ![ρ₁, ρ₂', ρ₃] :=
    glue_cobordism_with_bridge h0 h1 h22 rfl hcob
  apply hx_not_bad
  refine ⟨ρ₁, ρ₂', ρ₃, ?_, ?_, hdome⟩
  · dsimp only [ρ₁]
    rw [rhombusChartCurve_toPolygonScheme]
    rfl
  · dsimp only [ρ₂']
    rw [rotateIntegralCurve_toPolygonScheme, polygonModuliMk_smul,
      rhombusChartCurve_toPolygonScheme]
    rfl

/-- There exists an integral curve $\gamma$ of length $5$ which is not orientably cobordant to
any unit rhombus. -/
theorem exists_integralCurve_five_not_orientablyCobordant_rhombus :
    ∃ γ : IntegralCurve 5, ∀ ρ : UnitRhombus, ¬ AreOrientablyCobordant γ ρ := by
  have hvol_pos : MeasureTheory.volume rhombusPairWitnessOpen ≠ 0 :=
    isOpen_rhombusPairWitnessOpen.measure_ne_zero MeasureTheory.volume
      nonempty_rhombusPairWitnessOpen
  have hnot_sub : ¬ rhombusPairWitnessOpen ⊆
      rhombusPairChartDomain ∩
        rhombusPairModuliChart ⁻¹' {m | AreRhombusModuliCobordantToOne m} := by
    intro hsub
    exact hvol_pos (MeasureTheory.measure_mono_null hsub
      two_rhombi_moduli_cobordant_to_one_measure_zero)
  obtain ⟨x, hxW, hx_not_mem⟩ := Set.not_subset.mp hnot_sub
  have hx_not_bad : ¬ AreRhombusModuliCobordantToOne (rhombusPairModuliChart x) :=
    fun hbad ↦ hx_not_mem ⟨rhombusPairOpenChartDomain_subset hxW.1, hbad⟩
  obtain ⟨ψ, h22⟩ := exists_rotX_dist_vertex_two_eq_one hxW
  exact ⟨_, not_exists_areOrientablyCobordant_rhombus_of_glued hx_not_bad ψ h22⟩

/-- The orientable version of the Glazyrin–Pak conjecture is false: there exists a nonempty
integral curve (of length $5$) that is not orientably cobordant to any unit rhombus. -/
theorem not_orientableGlazyrinPakConjecture : ¬ OrientableGlazyrinPakConjecture := by
  intro hConj
  obtain ⟨γ, hγ⟩ := exists_integralCurve_five_not_orientablyCobordant_rhombus
  obtain ⟨ρ, hρ⟩ := hConj (n := 5) (by omega) γ
  exact hγ ρ hρ

end PentagonObstruction

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete non-planar $3\mathrm{D}$ unit rhombus witness: the folded unit rhombus
`rhombusChartCurve (π / 2) (π / 4)` does not lie in any affine plane in $\mathbb{E}$. -/
theorem exists_nonplanar_unitRhombus : ∃ ρ : UnitRhombus, ¬ ρ.IsPlanar := by
  let ρ : UnitRhombus := rhombusChartCurve (Real.pi / 2) (Real.pi / 4)
  refine ⟨ρ, fun hpl ↦ ?_⟩
  obtain ⟨p₀, u, hu_ne, horth_v⟩ := (IntegralCurve.isPlanar_iff_exists_normal ρ).mp hpl
  have horth_e : ∀ j : Fin 4, ⟪ρ.edgeVec j, u⟫_ℝ = 0 := fun j ↦ by
    have hdiff : ρ.edgeVec j = (ρ.vertex (nextIdx j) - p₀) - (ρ.vertex j - p₀) := by
      rw [IntegralCurve.edgeVec_def]; abel
    rw [hdiff, inner_sub_left, horth_v (nextIdx j), horth_v j, sub_zero]
  have hcr : cross3 u (cross3 (ρ.edgeVec 0) (ρ.edgeVec 1)) = 0 := by
    rw [cross3_cross3, real_inner_comm (ρ.edgeVec 1) u, real_inner_comm (ρ.edgeVec 0) u,
      horth_e 1, horth_e 0, zero_smul, zero_smul, sub_zero]
  obtain ⟨c, hc⟩ := exists_smul_eq_of_cross3_eq_zero hu_ne hcr
  have hdet0 : det3 (ρ.edgeVec 0) (ρ.edgeVec 1) (ρ.edgeVec 2) = 0 := by
    rw [det3_eq_inner_cross3, hc, inner_smul_left, RCLike.conj_to_real,
      real_inner_comm (ρ.edgeVec 2) u, horth_e 2, mul_zero]
  have hinv := congrFun (rhombusInv4_rhombusChart (Real.pi / 2) (Real.pi / 4)) 1
  rw [← rhombusChartCurve_toPolygonScheme] at hinv
  change det3 (ρ.edgeVec 0) (ρ.edgeVec 1) (ρ.edgeVec 2) =
    Real.sin (Real.pi / 2) * Real.sin ((Real.pi / 2) / 2) * Real.sin (Real.pi / 4) at hinv
  rw [hdet0] at hinv
  have hs1 : 0 < Real.sin (Real.pi / 2) := by rw [Real.sin_pi_div_two]; norm_num
  have hs2 : 0 < Real.sin ((Real.pi / 2) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hs3 : 0 < Real.sin (Real.pi / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hpos :
      0 < Real.sin (Real.pi / 2) * Real.sin ((Real.pi / 2) / 2) * Real.sin (Real.pi / 4) :=
    mul_pos (mul_pos hs1 hs2) hs3
  linarith

/-- Non-emptiness witness inside the measure-zero locus of
`two_rhombi_moduli_cobordant_to_one_measure_zero` and `two_rhombi_cobordant_to_one_measure_zero`:
there exists a non-planar parameter point `x ∈ rhombusPairChartDomain` whose corresponding pair of
unit rhombi is orientably cobordant to a third unit rhombus. -/
theorem exists_mem_rhombusPairChartDomain_cobordantToOne :
    ∃ x ∈ rhombusPairChartDomain,
      (∃ ρ₃ : UnitRhombus,
        HasOrientableDome ![rhombusChartCurve (x 0) (x 1), rhombusChartCurve (x 2) (x 3), ρ₃]) ∧
      AreRhombusModuliCobordantToOne (rhombusPairModuliChart x) := by
  let x : Fin 4 → ℝ := ![Real.pi / 2, Real.pi / 4, Real.pi / 2, Real.pi / 4]
  have hx : x ∈ rhombusPairChartDomain := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [x] <;> linarith [Real.pi_pos]
  let ρ : UnitRhombus := rhombusChartCurve (Real.pi / 2) (Real.pi / 4)
  obtain ⟨σ, hdome0⟩ :=
    IsOrientablyRhombusEquiv.add_one (isOrientablyRhombusEquiv_refl (by omega : 1 ≤ 4) ρ)
  have hdome : HasOrientableDome ![ρ, ρ, σ 0] :=
    HasOrientableDome.of_equiv (Equiv.refl (Fin 3))
      (fun i ↦ by fin_cases i <;> rfl)
      (fun i j ↦ by fin_cases i <;> rfl) hdome0
  refine ⟨x, hx, ⟨σ 0, hdome⟩, ρ, ρ, σ 0, ?_, ?_, hdome⟩
  · change polygonModuliMk (ρ.toPolygonScheme (by omega)) =
      rhombusModuliChart (Real.pi / 2) (Real.pi / 4)
    rw [rhombusChartCurve_toPolygonScheme]; rfl
  · change polygonModuliMk (ρ.toPolygonScheme (by omega)) =
      rhombusModuliChart (Real.pi / 2) (Real.pi / 4)
    rw [rhombusChartCurve_toPolygonScheme]; rfl

/-- Explicit acutely folded regular-tetrahedron skew rhombus witness inside
`rhombusPairChartDomain`: at `θ = 2π / 3` and `φ = arccos (-1 / 3)` (so `cos φ = -1 / 3 < 0`),
all adjacent directed edges meet at inner product `-1 / 2` and the pair of identical rhombi is
orientably cobordant to a third unit rhombus. -/
theorem exists_mem_rhombusPairChartDomain_acute_cobordantToOne :
    ∃ x ∈ rhombusPairChartDomain,
      Real.cos (x 1) < 0 ∧ Real.cos (x 3) < 0 ∧
      rhombusInv4 (rhombusChart (x 0) (x 1)) 0 = -(1 / 2 : ℝ) ∧
      rhombusAdjInner (rhombusChart (x 0) (x 1)) = -(1 / 2 : ℝ) ∧
      (∃ ρ₃ : UnitRhombus,
        HasOrientableDome ![rhombusChartCurve (x 0) (x 1), rhombusChartCurve (x 2) (x 3), ρ₃]) ∧
      AreRhombusModuliCobordantToOne (rhombusPairModuliChart x) := by
  let θ : ℝ := 2 * Real.pi / 3
  let φ : ℝ := Real.arccos (-(1 / 3 : ℝ))
  let x : Fin 4 → ℝ := ![θ, φ, θ, φ]
  have hθ_mem : θ ∈ Set.Ioo (0 : ℝ) Real.pi :=
    ⟨by dsimp only [θ]; linarith [Real.pi_pos], by dsimp only [θ]; linarith [Real.pi_pos]⟩
  have hφ_mem : φ ∈ Set.Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [Real.pi_pos, Real.arccos_nonneg (-(1 / 3 : ℝ))],
      Real.arccos_le_pi _⟩
  have hx : x ∈ rhombusPairChartDomain := ⟨hθ_mem, hφ_mem, hθ_mem, hφ_mem⟩
  have hcos_φ : Real.cos φ = -(1 / 3 : ℝ) :=
    Real.cos_arccos (by norm_num) (by norm_num)
  have hcos_φ_neg : Real.cos φ < 0 := by linarith
  have hinv0 : rhombusInv4 (rhombusChart θ φ) 0 = -(1 / 2 : ℝ) := by
    rw [rhombusInv4_rhombusChart]
    change Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ)
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hadj : rhombusAdjInner (rhombusChart θ φ) = -(1 / 2 : ℝ) := by
    rw [rhombusAdjInner_rhombusChart, hcos_φ]
    have hhalf : θ / 2 = Real.pi / 3 := by dsimp only [θ]; ring
    rw [hhalf]
    have hcos3 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
    have hsin3_sq : Real.sin (Real.pi / 3) ^ 2 = 3 / 4 := by
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi / 3), hcos3]
    rw [hcos3, hsin3_sq]
    norm_num
  let ρ : UnitRhombus := rhombusChartCurve θ φ
  obtain ⟨σ, hdome0⟩ :=
    IsOrientablyRhombusEquiv.add_one (isOrientablyRhombusEquiv_refl (by omega : 1 ≤ 4) ρ)
  have hdome : HasOrientableDome ![ρ, ρ, σ 0] :=
    HasOrientableDome.of_equiv (Equiv.refl (Fin 3))
      (fun i ↦ by fin_cases i <;> rfl)
      (fun i j ↦ by fin_cases i <;> rfl) hdome0
  refine ⟨x, hx, hcos_φ_neg, hcos_φ_neg, hinv0, hadj, ⟨σ 0, hdome⟩, ρ, ρ, σ 0, ?_, ?_, hdome⟩
  · change polygonModuliMk (ρ.toPolygonScheme (by omega)) = rhombusModuliChart θ φ
    rw [rhombusChartCurve_toPolygonScheme]; rfl
  · change polygonModuliMk (ρ.toPolygonScheme (by omega)) = rhombusModuliChart θ φ
    rw [rhombusChartCurve_toPolygonScheme]; rfl

end Witnesses

end Papers.arxiv_2408_02517
