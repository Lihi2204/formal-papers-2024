module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Beck, W. W. L. Chen, Y. Yang,
   "Irreversible and dissipative systems", arXiv:2404.00078, https://arxiv.org/abs/2404.00078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Surface.Polysquare
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Tactic.Linarith

/-!
# Shared Definitions for Irreversible and Dissipative Polysquare Systems

This module establishes the foundational mathematical definitions for `arXiv:2404.00078`
(*Irreversible and dissipative systems*, J. Beck, W. W. L. Chen, Y. Yang) over canonical
`PaperLib.Dynamics.Surface.Origami` and `PaperLib.Dynamics.Surface.Polysquare` carriers:

- **Discretized origami and dissipative edge maps** (`origamiEdgeMap`, `origamiEdgeInv`,
  `edgeMapWith`, `dissipativeEdgeMap`): left-edge return maps on `Sq × [0, 1)` for ordinary and
  barrier-modified geodesic flow of arbitrary slope `α ≥ 0`.
- **Dissipative polysquare systems** (`DissipativeSystem`): arbitrary finite connected polysquare
  translation surface (`Dynamics.Origami Sq`, including non-perpendicular edge identifications as
  in Figures 27–28) modified by a one-sided vertical barrier `B` (finite union of vertical
  intervals) on a common vertical edge and corresponding jump target `A` on the same horizontal
  street.
- **Continuous-time dissipative semiflow** (`flowWithHoriz`, `flowWithTime`, `dissipativeFlow`):
  unit-speed slope-`α` flow parameterized by Euclidean arc-length time `t ≥ 0` (with horizontal
  displacement `t / √(1 + α²)`), satisfying the exact semigroup property for all `t₁, t₂ ≥ 0`
  and projecting onto linear geodesic flow on `[0, 1)²`.
- **Surface topology, Birkhoff partitioning, and seam-glued slope-`α` polygons** (`SystemDomain`,
  `wanderingSet`, `recurrentSet`, `noGoZone`, `reverseFlowZone`, `reverseFlowComplement`,
  `slopeStrip`, `IsSlopePolygonUnion`, `IsExactSlopePolygonUnion`).
-/

public section

namespace Papers.arxiv_2404_00078

open Set MeasureTheory

section OrigamiEdgeMap

variable {Sq : Type*}

/-- Discretized left-edge geodesic map `f_α(c, y)` for ordinary slope-`α` flow on an origami `O`.
Starting from `(c, y)` on the left edge of square `c` with `y ∈ [0, 1)`, the unit horizontal step
crosses `⌊y + α⌋.toNat` horizontal boundaries (`O.σb`) and then one vertical right edge (`O.σa`). -/
@[expose]
noncomputable def origamiEdgeMap (O : Dynamics.Origami Sq) (α : ℝ) (p : Sq × ℝ) : Sq × ℝ :=
  (O.σa ((O.σb ^ ⌊p.2 + α⌋.toNat) p.1), Int.fract (p.2 + α))

/-- Definitional formula for `origamiEdgeMap`. -/
lemma origamiEdgeMap_def (O : Dynamics.Origami Sq) (α : ℝ) (p : Sq × ℝ) :
    origamiEdgeMap O α p = (O.σa ((O.σb ^ ⌊p.2 + α⌋.toNat) p.1), Int.fract (p.2 + α)) := rfl

/-- Explicit inverse of `origamiEdgeMap` on `Sq × [0, 1)` for `α ≥ 0`. -/
@[expose]
noncomputable def origamiEdgeInv (O : Dynamics.Origami Sq) (α : ℝ) (p : Sq × ℝ) : Sq × ℝ :=
  ((O.σb ^ (-⌊p.2 - α⌋).toNat)⁻¹ (O.σa⁻¹ p.1), Int.fract (p.2 - α))

/-- Definitional formula for `origamiEdgeInv`. -/
lemma origamiEdgeInv_def (O : Dynamics.Origami Sq) (α : ℝ) (p : Sq × ℝ) :
    origamiEdgeInv O α p =
      ((O.σb ^ (-⌊p.2 - α⌋).toNat)⁻¹ (O.σa⁻¹ p.1), Int.fract (p.2 - α)) := rfl

/-- The second coordinate of `origamiEdgeMap O α p` lies in `[0, 1)`. -/
lemma origamiEdgeMap_snd_mem_Ico (O : Dynamics.Origami Sq) (α : ℝ) (p : Sq × ℝ) :
    (origamiEdgeMap O α p).2 ∈ Ico 0 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- The second coordinate of `origamiEdgeInv O α p` lies in `[0, 1)`. -/
lemma origamiEdgeInv_snd_mem_Ico (O : Dynamics.Origami Sq) (α : ℝ) (p : Sq × ℝ) :
    (origamiEdgeInv O α p).2 ∈ Ico 0 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

private lemma floor_sub_int_of_mem_Ico {y : ℝ} (hy : y ∈ Ico 0 1) (k : ℤ) :
    ⌊y - (k : ℝ)⌋ = -k := by
  have hy0 : ⌊y⌋ = 0 := Int.floor_eq_zero_iff.mpr hy
  rw [sub_eq_add_neg, ← Int.cast_neg, Int.floor_add_intCast, hy0, zero_add]

private lemma fract_sub_int_of_mem_Ico {y : ℝ} (hy : y ∈ Ico 0 1) (k : ℤ) :
    Int.fract (y - (k : ℝ)) = y := by
  rw [sub_eq_add_neg, ← Int.cast_neg, Int.fract_add_intCast, Int.fract_eq_self.mpr hy]

private lemma perm_inv_apply {Sq : Type*} (σ : Equiv.Perm Sq) (x : Sq) : σ⁻¹ (σ x) = x := by
  rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]

private lemma perm_apply_inv {Sq : Type*} (σ : Equiv.Perm Sq) (x : Sq) : σ (σ⁻¹ x) = x := by
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

/-- Left-inverse identity `origamiEdgeInv O α (origamiEdgeMap O α p) = p` on `Sq × [0, 1)`. -/
theorem origamiEdgeInv_origamiEdgeMap (O : Dynamics.Origami Sq) (α : ℝ)
    {p : Sq × ℝ} (hp : p.2 ∈ Ico 0 1) :
    origamiEdgeInv O α (origamiEdgeMap O α p) = p := by
  rcases p with ⟨c, y⟩
  dsimp only at hp
  have hsub : Int.fract (y + α) - α = y - (⌊y + α⌋ : ℝ) := by
    rw [Int.fract]; ring
  have hfl : ⌊Int.fract (y + α) - α⌋ = -⌊y + α⌋ := by
    rw [hsub]; exact floor_sub_int_of_mem_Ico hp ⌊y + α⌋
  have hfr : Int.fract (Int.fract (y + α) - α) = y := by
    rw [hsub]; exact fract_sub_int_of_mem_Ico hp ⌊y + α⌋
  ext
  · simp only [origamiEdgeInv_def, origamiEdgeMap_def, hfl, neg_neg, perm_inv_apply]
  · simp only [origamiEdgeInv_def, origamiEdgeMap_def, hfr]

/-- Right-inverse identity `origamiEdgeMap O α (origamiEdgeInv O α p) = p` on `Sq × [0, 1)`. -/
theorem origamiEdgeMap_origamiEdgeInv (O : Dynamics.Origami Sq) (α : ℝ)
    {p : Sq × ℝ} (hp : p.2 ∈ Ico 0 1) :
    origamiEdgeMap O α (origamiEdgeInv O α p) = p := by
  rcases p with ⟨c, y⟩
  dsimp only at hp
  have hadd : Int.fract (y - α) + α = y - (⌊y - α⌋ : ℝ) := by
    rw [Int.fract]; ring
  have hfl : ⌊Int.fract (y - α) + α⌋ = -⌊y - α⌋ := by
    rw [hadd]; exact floor_sub_int_of_mem_Ico hp ⌊y - α⌋
  have hfr : Int.fract (Int.fract (y - α) + α) = y := by
    rw [hadd]; exact fract_sub_int_of_mem_Ico hp ⌊y - α⌋
  ext
  · simp only [origamiEdgeMap_def, origamiEdgeInv_def, hfl, perm_apply_inv]
  · simp only [origamiEdgeMap_def, origamiEdgeInv_def, hfr]

/-- Discretized left-edge map with a general vertical-edge transition map `edgeTarget`. -/
@[expose]
noncomputable def edgeMapWith (O : Dynamics.Origami Sq) (edgeTarget : Sq → ℝ → Sq) (α : ℝ)
    (p : Sq × ℝ) : Sq × ℝ :=
  let c' := (O.σb ^ ⌊p.2 + α⌋.toNat) p.1
  let y' := Int.fract (p.2 + α)
  (edgeTarget c' y', y')

/-- Definitional formula for `edgeMapWith`. -/
lemma edgeMapWith_def (O : Dynamics.Origami Sq) (edgeTarget : Sq → ℝ → Sq) (α : ℝ)
    (p : Sq × ℝ) :
    edgeMapWith O edgeTarget α p =
      (edgeTarget ((O.σb ^ ⌊p.2 + α⌋.toNat) p.1) (Int.fract (p.2 + α)), Int.fract (p.2 + α)) :=
  rfl

/-- `edgeMapWith` using `fun c _ ↦ O.σa c` equals `origamiEdgeMap O α`. -/
@[simp]
lemma edgeMapWith_σa (O : Dynamics.Origami Sq) (α : ℝ) :
    edgeMapWith O (fun c _ ↦ O.σa c) α = origamiEdgeMap O α := rfl

end OrigamiEdgeMap

section DissipativeSystemDef

/-- A finite union of intervals in `[0, 1)`: existence of a finite family of `Set.OrdConnected`
subsets of `Set.Ico 0 1` whose union is `B`. -/
@[expose]
def IsFiniteIntervalUnion (B : Set ℝ) : Prop :=
  ∃ (n : ℕ) (I : Fin n → Set ℝ), (∀ k, (I k).OrdConnected ∧ I k ⊆ Ico 0 1) ∧ B = ⋃ k, I k

lemma isFiniteIntervalUnion_def (B : Set ℝ) :
    IsFiniteIntervalUnion B ↔
      ∃ (n : ℕ) (I : Fin n → Set ℝ), (∀ k, (I k).OrdConnected ∧ I k ⊆ Ico 0 1) ∧ B = ⋃ k, I k :=
  Iff.rfl

lemma IsFiniteIntervalUnion.subset_Ico {B : Set ℝ} (h : IsFiniteIntervalUnion B) :
    B ⊆ Ico 0 1 := by
  rcases h with ⟨n, I, hI, rfl⟩
  exact iUnion_subset fun k ↦ (hI k).2

lemma IsFiniteIntervalUnion.measurableSet {B : Set ℝ} (h : IsFiniteIntervalUnion B) :
    MeasurableSet B := by
  rcases h with ⟨n, I, hI, rfl⟩
  exact MeasurableSet.iUnion fun k ↦ (hI k).1.measurableSet

lemma IsFiniteIntervalUnion.finite_frontier {B : Set ℝ} (h : IsFiniteIntervalUnion B) :
    (frontier B).Finite := by
  rcases h with ⟨n, I, hI, rfl⟩
  have hsub : frontier (⋃ k, I k) ⊆ ⋃ k, frontier (I k) := by
    intro x hx
    have hcl : x ∈ ⋃ k, closure (I k) := by
      have hsub_cl : closure (⋃ k, I k) ⊆ ⋃ k, closure (I k) :=
        closure_minimal (iUnion_mono fun _ ↦ subset_closure)
          (isClosed_iUnion_of_finite fun _ ↦ isClosed_closure)
      exact hsub_cl hx.1
    rw [mem_iUnion] at hcl ⊢
    obtain ⟨k, hxk⟩ := hcl
    exact ⟨k, hxk, fun hxi ↦ hx.2 (interior_mono (subset_iUnion I k) hxi)⟩
  refine (Set.finite_iUnion fun k ↦ ?_).subset hsub
  have hsubI : frontier (I k) ⊆ {sInf (I k), sSup (I k)} := fun x hx ↦ by
    by_cases hne : (I k).Nonempty
    · have hbddBelow : BddBelow (I k) := ⟨0, fun y hy ↦ ((hI k).2 hy).1⟩
      have hbddAbove : BddAbove (I k) := ⟨1, fun y hy ↦ ((hI k).2 hy).2.le⟩
      have hcl : closure (I k) ⊆ Icc (sInf (I k)) (sSup (I k)) :=
        closure_minimal (fun y hy ↦ ⟨csInf_le hbddBelow hy, le_csSup hbddAbove hy⟩)
          isClosed_Icc
      have hIoo : Ioo (sInf (I k)) (sSup (I k)) ⊆ interior (I k) :=
        interior_maximal (fun y hy ↦ by
          obtain ⟨z₁, hz₁, hzy⟩ := exists_lt_of_csInf_lt hne hy.1
          obtain ⟨z₂, hz₂, hyz⟩ := exists_lt_of_lt_csSup hne hy.2
          exact (hI k).1.out hz₁ hz₂ ⟨hzy.le, hyz.le⟩) isOpen_Ioo
      rcases hcl hx.1 with ⟨h1, h2⟩
      by_cases hlt1 : sInf (I k) < x
      · by_cases hlt2 : x < sSup (I k)
        · exact absurd (hIoo ⟨hlt1, hlt2⟩) hx.2
        · exact Or.inr (le_antisymm h2 (not_lt.mp hlt2))
      · exact Or.inl (le_antisymm (not_lt.mp hlt1) h1)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, frontier_empty] at hx
      exact hx.elim
  exact (Set.finite_singleton _).insert _ |>.subset hsubI

/-- A dissipative polysquare system `P` obtained from an arbitrary finite connected polysquare
translation surface (`Dynamics.Origami Sq`, allowing both perpendicular-translation regions and
non-perpendicular edge identifications as in Figures 27–28) modified by a one-sided vertical
barrier `B` on the common vertical edge between `barrierSquare` and `origami.σa barrierSquare`,
with corresponding jump target `A` on the left vertical edge of `jumpTargetSquare` in the same
horizontal street (`jumpTargetSquare ≠ origami.σa barrierSquare`). -/
structure DissipativeSystem (Sq : Type*) where
  /-- Underlying connected polysquare translation surface (square-tiled surface / origami). -/
  origami : Dynamics.Origami Sq
  /-- Connectivity of the underlying polysquare translation surface. -/
  connected : origami.IsConnected
  /-- Atomic square whose right vertical edge carries the one-sided barrier `B`. -/
  barrierSquare : Sq
  /-- Atomic square whose left vertical edge carries the corresponding jump target `A`. -/
  jumpTargetSquare : Sq
  /-- `A` lies on the same horizontal street as `B`. -/
  sameHorizStreet : jumpTargetSquare ∈ origami.horizStreet barrierSquare
  /-- `A` lies on a different vertical edge from `B`
  (`jumpTargetSquare ≠ origami.σa barrierSquare`). -/
  distinctVertEdge : jumpTargetSquare ≠ origami.σa barrierSquare
  /-- Vertical cross-section `B ⊆ [0, 1)` of the one-sided barrier. -/
  barrierSet : Set ℝ
  /-- `B` is a finite union of vertical intervals in `[0, 1)`. -/
  barrierFiniteUnion : IsFiniteIntervalUnion barrierSet

namespace DissipativeSystem

/-- Construct a `DissipativeSystem` from a planar perpendicular-translation `PolysquareRegion`. -/
@[expose]
def ofPolysquareRegion (region : Dynamics.PolysquareRegion) (connected : region.IsConnected)
    (barrierSquare : region.squares) (jumpTargetSquare : region.squares)
    (sameHorizStreet : jumpTargetSquare ∈ region.toOrigami.horizStreet barrierSquare)
    (distinctVertEdge : jumpTargetSquare ≠ region.toOrigami.σa barrierSquare)
    (barrierSet : Set ℝ) (barrierFiniteUnion : IsFiniteIntervalUnion barrierSet) :
    DissipativeSystem region.squares where
  origami := region.toOrigami
  connected := connected.isConnected_toOrigami
  barrierSquare := barrierSquare
  jumpTargetSquare := jumpTargetSquare
  sameHorizStreet := sameHorizStreet
  distinctVertEdge := distinctVertEdge
  barrierSet := barrierSet
  barrierFiniteUnion := barrierFiniteUnion

variable {Sq : Type*}

lemma isConnected_origami (P : DissipativeSystem Sq) : P.origami.IsConnected :=
  P.connected

/-- The barrier lies on the common vertical edge of two distinct neighbouring atomic squares
(`P.origami.σa P.barrierSquare ≠ P.barrierSquare`), automatic from `sameHorizStreet` and
`distinctVertEdge`. -/
lemma σa_barrierSquare_ne (P : DissipativeSystem Sq) :
    P.origami.σa P.barrierSquare ≠ P.barrierSquare := by
  intro hfix
  rcases P.sameHorizStreet with ⟨n, hn⟩
  have hpow : ∀ k : ℤ, (P.origami.σa ^ k) P.barrierSquare = P.barrierSquare := by
    intro k
    induction k using Int.induction_on with
    | zero => rfl
    | succ m ih =>
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, hfix]
    | pred m ih =>
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih]
      exact (Equiv.Perm.inv_eq_iff_eq.mpr hfix.symm)
  exact P.distinctVertEdge (hn.symm.trans ((hpow n).trans hfix.symm))

/-- Every `DissipativeSystem` has at least two distinct atomic squares. -/
lemma two_le_card_sq [Fintype Sq] (P : DissipativeSystem Sq) : 2 ≤ Fintype.card Sq := by
  classical
  have h2 : ({P.barrierSquare, P.origami.σa P.barrierSquare} : Finset Sq).card = 2 :=
    Finset.card_pair P.σa_barrierSquare_ne.symm
  exact h2 ▸ Finset.card_le_univ _

/-- Left-edge square receiving trajectories after crossing or jumping at a vertical edge. -/
@[expose]
noncomputable def edgeTarget (P : DissipativeSystem Sq) (c : Sq) (y : ℝ) : Sq :=
  by classical
     exact if c = P.barrierSquare ∧ y ∈ P.barrierSet then P.jumpTargetSquare else P.origami.σa c

lemma edgeTarget_def (P : DissipativeSystem Sq) (c : Sq) (y : ℝ) :
    P.edgeTarget c y =
      by classical
         exact if c = P.barrierSquare ∧ y ∈ P.barrierSet then P.jumpTargetSquare
           else P.origami.σa c := rfl

lemma edgeTarget_of_mem (P : DissipativeSystem Sq) {c : Sq} {y : ℝ}
    (hc : c = P.barrierSquare) (hy : y ∈ P.barrierSet) :
    P.edgeTarget c y = P.jumpTargetSquare := by
  classical
  rw [edgeTarget_def, ite_eq_left ⟨hc, hy⟩]

lemma edgeTarget_of_not_and (P : DissipativeSystem Sq) {c : Sq} {y : ℝ}
    (h : ¬ (c = P.barrierSquare ∧ y ∈ P.barrierSet)) :
    P.edgeTarget c y = P.origami.σa c := by
  classical
  rw [P.edgeTarget_def, ite_eq_right h]

/-- Discretized left-edge map `f_α` for the dissipative system `P`. -/
@[expose]
noncomputable def dissipativeEdgeMap (P : DissipativeSystem Sq) (α : ℝ) :
    Sq × ℝ → Sq × ℝ :=
  edgeMapWith P.origami P.edgeTarget α

lemma dissipativeEdgeMap_def (P : DissipativeSystem Sq) (α : ℝ) :
    P.dissipativeEdgeMap α = edgeMapWith P.origami P.edgeTarget α := rfl

/-- Ambient product coordinate space `(c, x, y)` of atomic squares and unit-square coordinates. -/
abbrev PhaseSpace (_P : DissipativeSystem Sq) : Type _ := Sq × ℝ × ℝ

/-- The phase domain `Sq × [0, 1) × [0, 1)` of the dissipative system `P`. -/
@[expose]
def systemDomain (P : DissipativeSystem Sq) : Set P.PhaseSpace :=
  univ ×ˢ (Ico 0 1 ×ˢ Ico 0 1)

lemma systemDomain_def (P : DissipativeSystem Sq) :
    P.systemDomain = univ ×ˢ (Ico 0 1 ×ˢ Ico 0 1) := rfl

/-- Subtype of points in `P.systemDomain`. -/
abbrev SystemDomain (P : DissipativeSystem Sq) : Type _ :=
  { p : P.PhaseSpace // p ∈ P.systemDomain }

@[simp]
lemma mem_systemDomain_iff {P : DissipativeSystem Sq} {p : P.PhaseSpace} :
    p ∈ P.systemDomain ↔ 0 ≤ p.2.1 ∧ p.2.1 < 1 ∧ 0 ≤ p.2.2 ∧ p.2.2 < 1 := by
  simp [systemDomain, mem_prod, mem_Ico, and_assoc]

/-- Planar coordinate projection `(c, x, y) ↦ (c.1.1 + x, c.1.2 + y)` into `ℝ × ℝ` for a
planar `PolysquareRegion`-backed system. -/
@[expose]
def toPlanar {R : Dynamics.PolysquareRegion} {P : DissipativeSystem R.squares}
    (p : P.PhaseSpace) : ℝ × ℝ :=
  ((p.1.1.1 : ℝ) + p.2.1, (p.1.1.2 : ℝ) + p.2.2)

lemma toPlanar_def {R : Dynamics.PolysquareRegion} {P : DissipativeSystem R.squares}
    (p : P.PhaseSpace) :
    toPlanar p = ((p.1.1.1 : ℝ) + p.2.1, (p.1.1.2 : ℝ) + p.2.2) := rfl

/-- Unit-torus `[0, 1)²` modulo-`1` projection `(x, y)` of a phase point. -/
@[expose]
noncomputable def toUnitTorus {P : DissipativeSystem Sq} (p : P.PhaseSpace) : ℝ × ℝ :=
  (Int.fract p.2.1, Int.fract p.2.2)

lemma toUnitTorus_def {P : DissipativeSystem Sq} (p : P.PhaseSpace) :
    toUnitTorus p = (Int.fract p.2.1, Int.fract p.2.2) := rfl

/-- Open barrier set `B° = interior P.barrierSet` (as a subset of `ℝ`). -/
@[expose]
def openBarrierSet (P : DissipativeSystem Sq) : Set ℝ := interior P.barrierSet

lemma openBarrierSet_def (P : DissipativeSystem Sq) : P.openBarrierSet = interior P.barrierSet :=
  rfl

lemma openBarrierSet_subset_Ioo (P : DissipativeSystem Sq) : P.openBarrierSet ⊆ Ioo 0 1 := by
  have hsub := P.barrierFiniteUnion.subset_Ico
  exact (interior_mono hsub).trans (by rw [interior_Ico])

/-- Canonical normalized Lebesgue measure on `P.SystemDomain` with total mass `Fintype.card Sq`. -/
@[expose]
noncomputable def phaseMeasure [MeasurableSpace Sq] (P : DissipativeSystem Sq) :
    Measure P.SystemDomain :=
  (Measure.count.prod volume).comap Subtype.val

lemma phaseMeasure_def [MeasurableSpace Sq] (P : DissipativeSystem Sq) :
    P.phaseMeasure = (Measure.count.prod volume).comap Subtype.val := rfl

lemma phaseMeasure_apply [MeasurableSpace Sq] (P : DissipativeSystem Sq)
    (S : Set P.SystemDomain) :
    P.phaseMeasure S = (Measure.count.prod volume) (Subtype.val '' S) := by
  have hm : MeasurableEmbedding (Subtype.val : P.SystemDomain → P.PhaseSpace) :=
    MeasurableEmbedding.subtype_coe (by
      rw [show P.systemDomain = univ ×ˢ (Ico 0 1 ×ˢ Ico 0 1) from rfl]
      exact MeasurableSet.univ.prod (measurableSet_Ico.prod measurableSet_Ico))
  rw [phaseMeasure, hm.comap_apply]

end DissipativeSystem

end DissipativeSystemDef

section FlowSemiflow

/-- Local flow progression across horizontal displacement `h ≥ 0` on `Origami` with vertical-edge
jump map `edgeTarget` and slope `α ≥ 0`. -/
@[expose]
noncomputable def flowWithHoriz {Sq : Type*} (O : Dynamics.Origami Sq)
    (edgeTarget : Sq → ℝ → Sq) (α : ℝ) (h : ℝ) (p : Sq × ℝ × ℝ) : Sq × ℝ × ℝ :=
  let c := p.1
  let x := p.2.1
  let y := p.2.2
  if x + h < 1 then
    ((O.σb ^ ⌊y + α * h⌋.toNat) c, x + h, Int.fract (y + α * h))
  else
    let y₁_tot := y + α * (1 - x)
    let c₁_edge := (O.σb ^ ⌊y₁_tot⌋.toNat) c
    let y₁ := Int.fract y₁_tot
    let startEdge : Sq × ℝ := (edgeTarget c₁_edge y₁, y₁)
    let k := ⌊x + h⌋.toNat
    let afterSteps := (edgeMapWith O edgeTarget α)^[k - 1] startEdge
    let x' := Int.fract (x + h)
    let y'_tot := afterSteps.2 + α * x'
    ((O.σb ^ ⌊y'_tot⌋.toNat) afterSteps.1, x', Int.fract y'_tot)

/-- Unit-speed continuous-time dissipative flow `T_α^{(t)}` at Euclidean arc-length time `t ≥ 0`
and slope `α`, using horizontal displacement `h = t / √(1 + α²)`. -/
@[expose]
noncomputable def flowWithTime {Sq : Type*} (O : Dynamics.Origami Sq)
    (edgeTarget : Sq → ℝ → Sq) (α t : ℝ) (p : Sq × ℝ × ℝ) : Sq × ℝ × ℝ :=
  flowWithHoriz O edgeTarget α (t / √(1 + α ^ 2)) p

lemma flowWithHoriz_def {Sq : Type*} (O : Dynamics.Origami Sq)
    (edgeTarget : Sq → ℝ → Sq) (α h : ℝ) (p : Sq × ℝ × ℝ) :
    flowWithHoriz O edgeTarget α h p =
      if p.2.1 + h < 1 then
        ((O.σb ^ ⌊p.2.2 + α * h⌋.toNat) p.1, p.2.1 + h, Int.fract (p.2.2 + α * h))
      else
        let y₁_tot := p.2.2 + α * (1 - p.2.1)
        let c₁_edge := (O.σb ^ ⌊y₁_tot⌋.toNat) p.1
        let y₁ := Int.fract y₁_tot
        let startEdge : Sq × ℝ := (edgeTarget c₁_edge y₁, y₁)
        let k := ⌊p.2.1 + h⌋.toNat
        let afterSteps := (edgeMapWith O edgeTarget α)^[k - 1] startEdge
        let x' := Int.fract (p.2.1 + h)
        let y'_tot := afterSteps.2 + α * x'
        ((O.σb ^ ⌊y'_tot⌋.toNat) afterSteps.1, x', Int.fract y'_tot) := rfl

lemma flowWithTime_def {Sq : Type*} (O : Dynamics.Origami Sq)
    (edgeTarget : Sq → ℝ → Sq) (α t : ℝ) (p : Sq × ℝ × ℝ) :
    flowWithTime O edgeTarget α t p = flowWithHoriz O edgeTarget α (t / √(1 + α ^ 2)) p := rfl

/-- `flowWithHoriz` keeps local `(x, y)` coordinates in `[0, 1) × [0, 1)` when `x ∈ [0, 1)`
and `h ≥ 0`. -/
lemma flowWithHoriz_mem_Ico {Sq : Type*} (O : Dynamics.Origami Sq) (edgeTarget : Sq → ℝ → Sq)
    (α : ℝ) {h : ℝ} (hh : 0 ≤ h) {p : Sq × ℝ × ℝ} (hx : p.2.1 ∈ Ico 0 1) :
    (flowWithHoriz O edgeTarget α h p).2.1 ∈ Ico 0 1 ∧
      (flowWithHoriz O edgeTarget α h p).2.2 ∈ Ico 0 1 := by
  dsimp only [flowWithHoriz]
  split_ifs with hlt
  · exact ⟨⟨by linarith [hx.1, hh], hlt⟩, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩
  · exact ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩

/-- `flowWithHoriz` at `h = 0` acts as the identity on `Sq × [0, 1) × [0, 1)`. -/
@[simp]
lemma flowWithHoriz_zero {Sq : Type*} (O : Dynamics.Origami Sq) (edgeTarget : Sq → ℝ → Sq)
    (α : ℝ) {p : Sq × ℝ × ℝ} (hx : p.2.1 ∈ Ico 0 1) (hy : p.2.2 ∈ Ico 0 1) :
    flowWithHoriz O edgeTarget α 0 p = p := by
  rcases p with ⟨c, x, y⟩
  dsimp only at hx hy
  have hlt : x < 1 := hx.2
  dsimp only [flowWithHoriz]
  simp only [add_zero, hlt, ↓reduceIte, mul_zero,
    Int.floor_eq_zero_iff.mpr hy, Int.toNat_zero, pow_zero, Equiv.Perm.one_apply,
    Int.fract_eq_self.mpr hy]

private lemma floor_fract_add_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (⌊Int.fract a + b⌋.toNat : ℤ) + (⌊a⌋.toNat : ℤ) = ⌊a + b⌋.toNat := by
  have ha_fl : 0 ≤ ⌊a⌋ := Int.floor_nonneg.mpr ha
  have hsum_fl : 0 ≤ ⌊a + b⌋ := Int.floor_nonneg.mpr (add_nonneg ha hb)
  have hfab : Int.fract a + b = a + b - (⌊a⌋ : ℝ) := by rw [Int.fract]; ring
  have hfl : ⌊Int.fract a + b⌋ = ⌊a + b⌋ - ⌊a⌋ := by
    rw [hfab, sub_eq_add_neg, ← Int.cast_neg, Int.floor_add_intCast]; ring
  have hfl_nonneg : 0 ≤ ⌊Int.fract a + b⌋ :=
    Int.floor_nonneg.mpr (add_nonneg (Int.fract_nonneg _) hb)
  omega

private lemma floor_fract_add_toNat {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ⌊Int.fract a + b⌋.toNat + ⌊a⌋.toNat = ⌊a + b⌋.toNat := by
  exact_mod_cast floor_fract_add_eq ha hb

private lemma fract_fract_add {a b : ℝ} : Int.fract (Int.fract a + b) = Int.fract (a + b) := by
  have h : Int.fract a + b = a + b + ((-⌊a⌋ : ℤ) : ℝ) := by rw [Int.fract]; push_cast; ring
  rw [h, Int.fract_add_intCast]

private lemma flowWithHoriz_add_of_zero_x {Sq : Type*} (O : Dynamics.Origami Sq)
    (edgeTarget : Sq → ℝ → Sq) {α h₁ h₂ : ℝ} (hα : 0 ≤ α) (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂)
    {c : Sq} {x y : ℝ} (hy : y ∈ Ico 0 1) (hle : x + h₁ < 1) :
    flowWithHoriz O edgeTarget α h₂ (flowWithHoriz O edgeTarget α h₁ (c, x, y)) =
      flowWithHoriz O edgeTarget α (h₁ + h₂) (c, x, y) := by
  have hy₁ : 0 ≤ y + α * h₁ := add_nonneg hy.1 (mul_nonneg hα hh₁)
  by_cases hle₂ : (x + h₁) + h₂ < 1
  · have htot : x + (h₁ + h₂) < 1 := by linarith
    dsimp only [flowWithHoriz]
    simp only [hle, hle₂, htot, ↓reduceIte]
    have hm := floor_fract_add_toNat hy₁ (mul_nonneg hα hh₂)
    have hadd : y + α * h₁ + α * h₂ = y + α * (h₁ + h₂) := by ring
    ext
    · simp only
      rw [← Equiv.Perm.mul_apply, ← pow_add, ← hadd, ← hm]
    · ring
    · simp only [← hadd, fract_fract_add]
  · have htot : ¬ (x + (h₁ + h₂) < 1) := by push Not at hle₂ ⊢; linarith
    dsimp only [flowWithHoriz]
    simp only [hle, hle₂, htot, ↓reduceIte]
    have hy_e : y + α * (1 - x) = (y + α * h₁) + α * (1 - (x + h₁)) := by ring
    have hm : ⌊Int.fract (y + α * h₁) + α * (1 - (x + h₁))⌋.toNat + ⌊y + α * h₁⌋.toNat =
        ⌊y + α * (1 - x)⌋.toNat := by
      rw [hy_e]; exact floor_fract_add_toNat hy₁ (mul_nonneg hα (by linarith [hle]))
    have hfr : Int.fract (Int.fract (y + α * h₁) + α * (1 - (x + h₁))) =
        Int.fract (y + α * (1 - x)) := by
      rw [fract_fract_add, ← hy_e]
    have hc_edge :
        (O.σb ^ ⌊Int.fract (y + α * h₁) + α * (1 - (x + h₁))⌋.toNat)
          ((O.σb ^ ⌊y + α * h₁⌋.toNat) c) =
          (O.σb ^ ⌊y + α * (1 - x)⌋.toNat) c := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, hm]
    have hxadd : x + h₁ + h₂ = x + (h₁ + h₂) := by ring
    simp only [hc_edge, hfr, hxadd]

private lemma flowWithHoriz_add_iterate_part {Sq : Type*} (O : Dynamics.Origami Sq)
    (edgeTarget : Sq → ℝ → Sq) {α h₂ : ℝ} (hα : 0 ≤ α) (hh₂ : 0 ≤ h₂)
    (k : ℕ) {c : Sq} {x' y' : ℝ} (hx' : x' ∈ Ico 0 1) (hy' : y' ∈ Ico 0 1) :
    flowWithHoriz O edgeTarget α h₂
        (let p' := (edgeMapWith O edgeTarget α)^[k] (c, y')
         ((O.σb ^ ⌊p'.2 + α * x'⌋.toNat) p'.1, x', Int.fract (p'.2 + α * x'))) =
      let m := ⌊x' + h₂⌋.toNat
      let x'' := Int.fract (x' + h₂)
      let p'' := (edgeMapWith O edgeTarget α)^[k + m] (c, y')
      ((O.σb ^ ⌊p''.2 + α * x''⌋.toNat) p''.1, x'', Int.fract (p''.2 + α * x'')) := by
  let p' := (edgeMapWith O edgeTarget α)^[k] (c, y')
  have hp'2 : p'.2 ∈ Ico 0 1 := by
    dsimp only [p']
    induction k generalizing c y' with
    | zero => exact hy'
    | succ k _ =>
      rw [Function.iterate_succ_apply']
      exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  by_cases hlt : x' + h₂ < 1
  · have hm : ⌊x' + h₂⌋.toNat = 0 := by
      rw [Int.floor_eq_zero_iff.mpr ⟨add_nonneg hx'.1 hh₂, hlt⟩]; rfl
    have hx'' : Int.fract (x' + h₂) = x' + h₂ :=
      Int.fract_eq_self.mpr ⟨add_nonneg hx'.1 hh₂, hlt⟩
    dsimp only [flowWithHoriz]
    simp only [hlt, ↓reduceIte, hm, add_zero, hx'']
    have hy'p : 0 ≤ p'.2 + α * x' := add_nonneg hp'2.1 (mul_nonneg hα hx'.1)
    have hpow := floor_fract_add_toNat hy'p (mul_nonneg hα hh₂)
    have heq_y : p'.2 + α * x' + α * h₂ = p'.2 + α * (x' + h₂) := by ring
    ext
    · dsimp only
      rw [← Equiv.Perm.mul_apply, ← pow_add, ← heq_y, ← hpow]
    · rfl
    · dsimp only
      rw [fract_fract_add, heq_y]
  · push Not at hlt
    dsimp only [flowWithHoriz]
    simp only [not_lt.mpr hlt, ↓reduceIte]
    have hy'p : 0 ≤ p'.2 + α * x' := add_nonneg hp'2.1 (mul_nonneg hα hx'.1)
    have h1x : 0 ≤ 1 - x' := sub_nonneg.mpr hx'.2.le
    have hpow := floor_fract_add_toNat hy'p (mul_nonneg hα h1x)
    have heq_y : p'.2 + α * x' + α * (1 - x') = p'.2 + α := by ring
    have hstep_c :
        (O.σb ^ ⌊Int.fract (p'.2 + α * x') + α * (1 - x')⌋.toNat)
          ((O.σb ^ ⌊p'.2 + α * x'⌋.toNat) p'.1) =
          (O.σb ^ ⌊p'.2 + α⌋.toNat) p'.1 := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, ← heq_y, hpow]
    have hstep_y : Int.fract (Int.fract (p'.2 + α * x') + α * (1 - x')) = Int.fract (p'.2 + α) := by
      rw [fract_fract_add, heq_y]
    have hpair :
        (edgeTarget ((O.σb ^ ⌊Int.fract (p'.2 + α * x') + α * (1 - x')⌋.toNat)
            ((O.σb ^ ⌊p'.2 + α * x'⌋.toNat) p'.1))
            (Int.fract (Int.fract (p'.2 + α * x') + α * (1 - x'))),
          Int.fract (Int.fract (p'.2 + α * x') + α * (1 - x'))) =
          edgeMapWith O edgeTarget α p' := by
      rw [hstep_c, hstep_y]; rfl
    rw [hpair, ← Function.iterate_succ_apply' (f := edgeMapWith O edgeTarget α) k (c, y'),
      ← Function.iterate_add_apply]
    have hk_fl : 1 ≤ ⌊x' + h₂⌋.toNat := by
      have hfl1 : (1 : ℤ) ≤ ⌊x' + h₂⌋ := Int.le_floor.mpr (by exact_mod_cast hlt)
      omega
    have hidx : ⌊x' + h₂⌋.toNat - 1 + (k + 1) = k + ⌊x' + h₂⌋.toNat := by omega
    rw [hidx]

/-- Exact semigroup property for `flowWithHoriz` on `Sq × [0, 1) × [0, 1)` for `α, h₁, h₂ ≥ 0`. -/
theorem flowWithHoriz_add {Sq : Type*} (O : Dynamics.Origami Sq) (edgeTarget : Sq → ℝ → Sq)
    {α h₁ h₂ : ℝ} (hα : 0 ≤ α) (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂)
    {p : Sq × ℝ × ℝ} (hx : p.2.1 ∈ Ico 0 1) (hy : p.2.2 ∈ Ico 0 1) :
    flowWithHoriz O edgeTarget α h₂ (flowWithHoriz O edgeTarget α h₁ p) =
      flowWithHoriz O edgeTarget α (h₁ + h₂) p := by
  rcases p with ⟨c, x, y⟩
  dsimp only at hx hy
  by_cases hlt₁ : x + h₁ < 1
  · exact flowWithHoriz_add_of_zero_x O edgeTarget hα hh₁ hh₂ hy hlt₁
  · push Not at hlt₁
    have hx' : Int.fract (x + h₁) ∈ Ico 0 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    let y₁_tot := y + α * (1 - x)
    let c₁_edge := (O.σb ^ ⌊y₁_tot⌋.toNat) c
    let y₁ := Int.fract y₁_tot
    let startEdge : Sq × ℝ := (edgeTarget c₁_edge y₁, y₁)
    have hy₁ : y₁ ∈ Ico 0 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have hLHS :
        flowWithHoriz O edgeTarget α h₁ (c, x, y) =
          let p' := (edgeMapWith O edgeTarget α)^[⌊x + h₁⌋.toNat - 1] startEdge
          ((O.σb ^ ⌊p'.2 + α * Int.fract (x + h₁)⌋.toNat) p'.1,
            Int.fract (x + h₁), Int.fract (p'.2 + α * Int.fract (x + h₁))) := by
      dsimp only [flowWithHoriz]
      simp [not_lt.mpr hlt₁, y₁_tot, c₁_edge, y₁, startEdge]
    have htot_ge : ¬ (x + (h₁ + h₂) < 1) := by push Not; linarith
    have hLHS2 :
        flowWithHoriz O edgeTarget α h₂ (flowWithHoriz O edgeTarget α h₁ (c, x, y)) =
          let m := ⌊Int.fract (x + h₁) + h₂⌋.toNat
          let x'' := Int.fract (Int.fract (x + h₁) + h₂)
          let p'' := (edgeMapWith O edgeTarget α)^[(⌊x + h₁⌋.toNat - 1) + m] startEdge
          ((O.σb ^ ⌊p''.2 + α * x''⌋.toNat) p''.1, x'', Int.fract (p''.2 + α * x'')) := by
      rw [hLHS]
      exact flowWithHoriz_add_iterate_part O edgeTarget hα hh₂ _ hx' hy₁
    have h1_ge : 1 ≤ ⌊x + h₁⌋.toNat := by
      have hfl1 : (1 : ℤ) ≤ ⌊x + h₁⌋ := Int.le_floor.mpr (by exact_mod_cast hlt₁)
      omega
    have hsum_k :
        (⌊x + h₁⌋.toNat - 1) + ⌊Int.fract (x + h₁) + h₂⌋.toNat =
          ⌊x + (h₁ + h₂)⌋.toNat - 1 := by
      have hm := floor_fract_add_toNat (add_nonneg hx.1 hh₁) hh₂
      rw [← add_assoc x h₁ h₂]
      omega
    have hsum_fr : Int.fract (Int.fract (x + h₁) + h₂) = Int.fract (x + (h₁ + h₂)) := by
      rw [← add_assoc x h₁ h₂, fract_fract_add]
    rw [hLHS2]
    dsimp only [flowWithHoriz]
    simp only [htot_ge, ↓reduceIte]
    rw [hsum_k, hsum_fr]

private lemma edgeMapWith_iterate_snd {Sq : Type*} (O : Dynamics.Origami Sq)
    (edgeTarget : Sq → ℝ → Sq) (α : ℝ) (n : ℕ) {z : Sq × ℝ} (hz : z.2 ∈ Ico 0 1) :
    ((edgeMapWith O edgeTarget α)^[n] z).2 = Int.fract (z.2 + (n : ℝ) * α) := by
  induction n with
  | zero => simpa using (Int.fract_eq_self.mpr hz).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', edgeMapWith_def, ih, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul, ← add_assoc, fract_fract_add]

/-- Modulo-`1` torus projection of `flowWithHoriz` is pure linear translation
`(x + h, y + α h) mod 1` independent of sheet jumps or barriers. -/
theorem toUnitTorus_flowWithHoriz {Sq : Type*} (O : Dynamics.Origami Sq)
    (edgeTarget : Sq → ℝ → Sq) {α h : ℝ} (hh : 0 ≤ h) {p : Sq × ℝ × ℝ}
    (hx : p.2.1 ∈ Ico 0 1) :
    let q := flowWithHoriz O edgeTarget α h p
    (Int.fract q.2.1, Int.fract q.2.2) = (Int.fract (p.2.1 + h), Int.fract (p.2.2 + α * h)) := by
  rcases p with ⟨c, x, y⟩
  dsimp only at hx
  dsimp only [flowWithHoriz]
  split_ifs with hlt
  · simp [Int.fract_fract, Int.fract_eq_self.mpr ⟨add_nonneg hx.1 hh, hlt⟩]
  · push Not at hlt
    have hk_ge : 1 ≤ ⌊x + h⌋.toNat := by
      have hfl1 : (1 : ℤ) ≤ ⌊x + h⌋ := Int.le_floor.mpr (by exact_mod_cast hlt)
      omega
    have hfl_nonneg : 0 ≤ ⌊x + h⌋ := Int.floor_nonneg.mpr (add_nonneg hx.1 hh)
    let startEdge : Sq × ℝ :=
      (edgeTarget ((O.σb ^ ⌊y + α * (1 - x)⌋.toNat) c) (Int.fract (y + α * (1 - x))),
        Int.fract (y + α * (1 - x)))
    have hy₁ : startEdge.2 ∈ Ico 0 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have hstep := edgeMapWith_iterate_snd O edgeTarget α (⌊x + h⌋.toNat - 1) hy₁
    dsimp only [startEdge] at hstep
    rw [hstep, Int.fract_fract, fract_fract_add, fract_fract_add]
    have hcast : ((⌊x + h⌋.toNat - 1 : ℕ) : ℝ) = (⌊x + h⌋ : ℝ) - 1 := by
      rw [Nat.cast_sub hk_ge, Nat.cast_one, ← Int.cast_natCast, Int.toNat_of_nonneg hfl_nonneg]
    have htot :
        y + α * (1 - x) + ((⌊x + h⌋.toNat - 1 : ℕ) : ℝ) * α + α * Int.fract (x + h) =
          y + α * h := by
      rw [hcast, Int.fract]; ring
    rw [htot]
    dsimp only
    simp [Int.fract_fract]

namespace DissipativeSystem

variable {Sq : Type*}

/-- Continuous-time dissipative semiflow `T_α^{(t)}` on a `DissipativeSystem P`. -/
@[expose]
noncomputable def dissipativeFlow (P : DissipativeSystem Sq) (α t : ℝ) :
    P.PhaseSpace → P.PhaseSpace :=
  flowWithTime P.origami P.edgeTarget α t

lemma dissipativeFlow_def (P : DissipativeSystem Sq) (α t : ℝ) (p : P.PhaseSpace) :
    P.dissipativeFlow α t p = flowWithTime P.origami P.edgeTarget α t p := rfl

/-- Exact semigroup property for `P.dissipativeFlow α` on `P.systemDomain` for `α, t₁, t₂ ≥ 0`. -/
theorem dissipativeFlow_add (P : DissipativeSystem Sq) {α t₁ t₂ : ℝ}
    (hα : 0 ≤ α) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) {p : P.PhaseSpace} (hp : p ∈ P.systemDomain) :
    P.dissipativeFlow α t₂ (P.dissipativeFlow α t₁ p) = P.dissipativeFlow α (t₁ + t₂) p := by
  have hp' := mem_systemDomain_iff.mp hp
  have hden : 0 < √(1 + α ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have heq : t₁ / √(1 + α ^ 2) + t₂ / √(1 + α ^ 2) = (t₁ + t₂) / √(1 + α ^ 2) := by ring
  dsimp only [dissipativeFlow, flowWithTime]
  rw [← heq]
  exact flowWithHoriz_add P.origami P.edgeTarget hα (div_nonneg ht₁ hden.le)
    (div_nonneg ht₂ hden.le) ⟨hp'.1, hp'.2.1⟩ ⟨hp'.2.2.1, hp'.2.2.2⟩

/-- `P.dissipativeFlow α 0` acts as the identity on `P.systemDomain`. -/
@[simp]
theorem dissipativeFlow_zero (P : DissipativeSystem Sq) (α : ℝ) {p : P.PhaseSpace}
    (hp : p ∈ P.systemDomain) : P.dissipativeFlow α 0 p = p := by
  have hp' := mem_systemDomain_iff.mp hp
  simp only [dissipativeFlow, flowWithTime, zero_div]
  exact flowWithHoriz_zero P.origami P.edgeTarget α ⟨hp'.1, hp'.2.1⟩ ⟨hp'.2.2.1, hp'.2.2.2⟩

/-- Forward invariance of `P.systemDomain` under `P.dissipativeFlow α t` for `t ≥ 0`. -/
lemma dissipativeFlow_mem_systemDomain (P : DissipativeSystem Sq) (α : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {p : P.PhaseSpace} (hp : p ∈ P.systemDomain) :
    P.dissipativeFlow α t p ∈ P.systemDomain := by
  have hp' := mem_systemDomain_iff.mp hp
  have hden : 0 ≤ √(1 + α ^ 2) := Real.sqrt_nonneg _
  have hm := flowWithHoriz_mem_Ico P.origami P.edgeTarget α (div_nonneg ht hden)
    ⟨hp'.1, hp'.2.1⟩
  exact mem_systemDomain_iff.mpr ⟨hm.1.1, hm.1.2, hm.2.1, hm.2.2⟩

/-- Restricted semiflow `T_α^{(t)} : P.SystemDomain → P.SystemDomain` on `P.SystemDomain`. -/
@[expose]
noncomputable def dissipativeFlowDom (P : DissipativeSystem Sq) (α t : ℝ)
    (ht : 0 ≤ t) (p : P.SystemDomain) : P.SystemDomain :=
  ⟨P.dissipativeFlow α t p.1, P.dissipativeFlow_mem_systemDomain α ht p.2⟩

lemma dissipativeFlowDom_def (P : DissipativeSystem Sq) (α t : ℝ) (ht : 0 ≤ t)
    (p : P.SystemDomain) :
    P.dissipativeFlowDom α t ht p =
      ⟨P.dissipativeFlow α t p.1, P.dissipativeFlow_mem_systemDomain α ht p.2⟩ := rfl

@[simp]
lemma coe_dissipativeFlowDom (P : DissipativeSystem Sq) (α t : ℝ) (ht : 0 ≤ t)
    (p : P.SystemDomain) :
    (P.dissipativeFlowDom α t ht p : P.PhaseSpace) = P.dissipativeFlow α t p.1 := rfl

end DissipativeSystem

end FlowSemiflow

section TopologyAndBirkhoff

variable {Sq : Type*}

/-- Flat-surface local `r`-ball neighborhood around `p : P.SystemDomain`: an open ball on sheet
`p.1.1`, glued across horizontal seams `y = 0 ↔ y = 1` (`σb⁻¹`) and unblocked vertical seams
`x = 0 ↔ x = 1` (`σa⁻¹`) away from the one-sided barrier `B`. -/
@[expose]
def surfaceBall (P : DissipativeSystem Sq) (p : P.SystemDomain) (r : ℝ) : Set P.SystemDomain :=
  { q |
    (q.1.1 = p.1.1 ∧ dist q.1.2 p.1.2 < r) ∨
    (0 < p.1.2.1 ∧ p.1.2.2 = 0 ∧ q.1.1 = P.origami.σb⁻¹ p.1.1 ∧
      dist q.1.2 (p.1.2.1, 1) < r) ∨
    (p.1.2.1 = 0 ∧ 0 < p.1.2.2 ∧
      ¬ (p.1.1 = P.origami.σa P.barrierSquare ∧ p.1.2.2 ∈ closure P.barrierSet) ∧
      q.1.1 = P.origami.σa⁻¹ p.1.1 ∧ dist q.1.2 (1, p.1.2.2) < r) }

lemma surfaceBall_def (P : DissipativeSystem Sq) (p : P.SystemDomain) (r : ℝ) :
    surfaceBall P p r =
      { q |
        (q.1.1 = p.1.1 ∧ dist q.1.2 p.1.2 < r) ∨
        (0 < p.1.2.1 ∧ p.1.2.2 = 0 ∧ q.1.1 = P.origami.σb⁻¹ p.1.1 ∧
          dist q.1.2 (p.1.2.1, 1) < r) ∨
        (p.1.2.1 = 0 ∧ 0 < p.1.2.2 ∧
          ¬ (p.1.1 = P.origami.σa P.barrierSquare ∧ p.1.2.2 ∈ closure P.barrierSet) ∧
          q.1.1 = P.origami.σa⁻¹ p.1.1 ∧ dist q.1.2 (1, p.1.2.2) < r) } := rfl

lemma mem_surfaceBall_iff {P : DissipativeSystem Sq} {p q : P.SystemDomain} {r : ℝ} :
    q ∈ surfaceBall P p r ↔
      (q.1.1 = p.1.1 ∧ dist q.1.2 p.1.2 < r) ∨
      (0 < p.1.2.1 ∧ p.1.2.2 = 0 ∧ q.1.1 = P.origami.σb⁻¹ p.1.1 ∧
        dist q.1.2 (p.1.2.1, 1) < r) ∨
      (p.1.2.1 = 0 ∧ 0 < p.1.2.2 ∧
        ¬ (p.1.1 = P.origami.σa P.barrierSquare ∧ p.1.2.2 ∈ closure P.barrierSet) ∧
        q.1.1 = P.origami.σa⁻¹ p.1.1 ∧ dist q.1.2 (1, p.1.2.2) < r) := Iff.rfl

lemma mem_surfaceBall_self {P : DissipativeSystem Sq} {p : P.SystemDomain} {r : ℝ} (hr : 0 < r) :
    p ∈ surfaceBall P p r :=
  Or.inl ⟨rfl, by simpa using hr⟩

lemma surfaceBall_mono {P : DissipativeSystem Sq} (p : P.SystemDomain) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    surfaceBall P p r₁ ⊆ surfaceBall P p r₂ := by
  intro q hq
  rcases hq with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩
  · exact Or.inl ⟨h1, h2.trans_le h⟩
  · exact Or.inr (Or.inl ⟨h1, h2, h3, h4.trans_le h⟩)
  · exact Or.inr (Or.inr ⟨h1, h2, h3, h4, h5.trans_le h⟩)

/-- Flat-surface topology on `P.SystemDomain` generated by `surfaceBall`. -/
@[expose, instance_reducible]
def systemTopology (P : DissipativeSystem Sq) : TopologicalSpace P.SystemDomain where
  IsOpen U := ∀ p ∈ U, ∃ r > 0, surfaceBall P p r ⊆ U
  isOpen_univ := fun _ _ ↦ ⟨1, one_pos, fun _ _ ↦ mem_univ _⟩
  isOpen_inter := fun U V hU hV p hp ↦ by
    obtain ⟨r₁, hr₁, hsub₁⟩ := hU p hp.1
    obtain ⟨r₂, hr₂, hsub₂⟩ := hV p hp.2
    exact ⟨min r₁ r₂, lt_min hr₁ hr₂, fun q hq ↦
      ⟨hsub₁ (surfaceBall_mono p (min_le_left _ _) hq),
       hsub₂ (surfaceBall_mono p (min_le_right _ _) hq)⟩⟩
  isOpen_sUnion := fun S hS p ⟨U, hUS, hpU⟩ ↦ by
    obtain ⟨r, hr, hsub⟩ := hS U hUS p hpU
    exact ⟨r, hr, hsub.trans (subset_sUnion_of_mem hUS)⟩

/-- Scoped flat-surface topological space instance on `P.SystemDomain`. -/
scoped instance instTopologicalSpaceSystemDomain (P : DissipativeSystem Sq) :
    TopologicalSpace P.SystemDomain :=
  systemTopology P

lemma isOpen_systemDomain_iff {P : DissipativeSystem Sq} {U : Set P.SystemDomain} :
    IsOpen U ↔ ∀ p ∈ U, ∃ r > 0, surfaceBall P p r ⊆ U := Iff.rfl

/-- Every nonempty open set in `P.SystemDomain` contains an Euclidean open disc inside the interior
`(0, 1)²` of an atomic square, hence has strictly positive `phaseMeasure`. -/
theorem phaseMeasure_pos_of_isOpen_nonempty [MeasurableSpace Sq] [MeasurableSingletonClass Sq]
    {P : DissipativeSystem Sq} {D : Set P.SystemDomain}
    (hD_open : IsOpen D) (hD_ne : D.Nonempty) : 0 < P.phaseMeasure D := by
  obtain ⟨p, hpD⟩ := hD_ne
  obtain ⟨r, hr, hsub⟩ := (isOpen_systemDomain_iff.mp hD_open) p hpD
  let r₀ := min r (1 / 4)
  have hr₀ : 0 < r₀ := lt_min hr (by norm_num)
  have hr₀4 : r₀ ≤ 1 / 4 := min_le_right _ _
  have hr₀_pos : 0 < r₀ / 4 := div_pos hr₀ (by norm_num)
  have hp_dom := DissipativeSystem.mem_systemDomain_iff.mp p.2
  let x₀ : ℝ := if p.1.2.1 < 3 / 4 then p.1.2.1 + r₀ / 4 else p.1.2.1 - r₀ / 4
  let y₀ : ℝ := if p.1.2.2 < 3 / 4 then p.1.2.2 + r₀ / 4 else p.1.2.2 - r₀ / 4
  have hx₀ : x₀ ∈ Ioo 0 1 := by
    dsimp only [x₀]; split_ifs with hlt <;> constructor <;> linarith [hp_dom.1, hp_dom.2.1]
  have hy₀ : y₀ ∈ Ioo 0 1 := by
    dsimp only [y₀]; split_ifs with hlt <;> constructor <;> linarith [hp_dom.2.2.1, hp_dom.2.2.2]
  have hdx : |x₀ - p.1.2.1| = r₀ / 4 := by
    dsimp only [x₀]; split_ifs <;> simp [abs_of_pos hr₀_pos]
  have hdy : |y₀ - p.1.2.2| = r₀ / 4 := by
    dsimp only [y₀]; split_ifs <;> simp [abs_of_pos hr₀_pos]
  let δ := min (r₀ / 4) (min (min x₀ (1 - x₀)) (min y₀ (1 - y₀)))
  have hδ : 0 < δ := lt_min (by positivity)
    (lt_min (lt_min hx₀.1 (sub_pos.mpr hx₀.2)) (lt_min hy₀.1 (sub_pos.mpr hy₀.2)))
  let B₂ : Set (ℝ × ℝ) := Ioo (x₀ - δ / 2) (x₀ + δ / 2) ×ˢ Ioo (y₀ - δ / 2) (y₀ + δ / 2)
  have hB₂_dom : ({p.1.1} : Set Sq) ×ˢ B₂ ⊆ P.systemDomain := by
    rintro ⟨c, u, v⟩ ⟨hc, ⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
    have hδx1 : δ ≤ x₀ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have hδx2 : δ ≤ 1 - x₀ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have hδy1 : δ ≤ y₀ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hδy2 : δ ≤ 1 - y₀ :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    exact DissipativeSystem.mem_systemDomain_iff.mpr ⟨by linarith, by linarith, by linarith,
      by linarith⟩
  have hB₂_sub : ({p.1.1} : Set Sq) ×ˢ B₂ ⊆ Subtype.val '' D := by
    intro q hq
    have hq_dom := hB₂_dom hq
    refine ⟨⟨q, hq_dom⟩, hsub (Or.inl ⟨hq.1, ?_⟩), rfl⟩
    rcases hq with ⟨_, ⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
    have hδr : δ ≤ r₀ / 4 := min_le_left _ _
    have hux : |q.2.1 - p.1.2.1| < r₀ * (3 / 8) := by
      have h1 : |q.2.1 - x₀| < δ / 2 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
      calc |q.2.1 - p.1.2.1| ≤ |q.2.1 - x₀| + |x₀ - p.1.2.1| := abs_sub_le _ _ _
        _ < δ / 2 + r₀ / 4 := by linarith [h1, hdx]
        _ ≤ r₀ / 8 + r₀ / 4 := by linarith
        _ = r₀ * (3 / 8) := by ring
    have huy : |q.2.2 - p.1.2.2| < r₀ * (3 / 8) := by
      have h1 : |q.2.2 - y₀| < δ / 2 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
      calc |q.2.2 - p.1.2.2| ≤ |q.2.2 - y₀| + |y₀ - p.1.2.2| := abs_sub_le _ _ _
        _ < δ / 2 + r₀ / 4 := by linarith [h1, hdy]
        _ ≤ r₀ / 8 + r₀ / 4 := by linarith
        _ = r₀ * (3 / 8) := by ring
    calc dist q.2 p.1.2 = max (dist q.2.1 p.1.2.1) (dist q.2.2 p.1.2.2) := rfl
      _ < r₀ * (3 / 8) := max_lt hux huy
      _ < r := by linarith [min_le_left r (1 / 4)]
  rw [P.phaseMeasure_apply]
  refine lt_of_lt_of_le ?_ (measure_mono hB₂_sub)
  dsimp only [B₂]
  rw [Measure.prod_prod, Measure.count_singleton, one_mul, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
  have hlen : 0 < (x₀ + δ / 2) - (x₀ - δ / 2) := by linarith
  have hlen2 : 0 < (y₀ + δ / 2) - (y₀ - δ / 2) := by linarith
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hlen).ne' (ENNReal.ofReal_pos.mpr hlen2).ne'

/-- Single-square backward step `(x, y) ↦ (0, y - α x) mod 1` onto the left edge along `(-1, -α)`.
-/
@[expose]
noncomputable def origamiBackwardStep {Sq : Type*} (O : Dynamics.Origami Sq) (α : ℝ)
    (p : Sq × ℝ × ℝ) : Sq × ℝ :=
  ((O.σb ^ (-⌊p.2.2 - α * p.2.1⌋).toNat)⁻¹ p.1, Int.fract (p.2.2 - α * p.2.1))

lemma origamiBackwardStep_def {Sq : Type*} (O : Dynamics.Origami Sq) (α : ℝ) (p : Sq × ℝ × ℝ) :
    origamiBackwardStep O α p =
      ((O.σb ^ (-⌊p.2.2 - α * p.2.1⌋).toNat)⁻¹ p.1, Int.fract (p.2.2 - α * p.2.1)) := rfl

namespace DissipativeSystem

/-- Equation (2.1) wandering-point predicate: `p ∈ P.SystemDomain` is wandering if there exists an
open neighborhood `D` of `p` and `t₀ ≥ 0` such that `D ∩ T_α^{(t)}(D) = ∅` for all `t > t₀`. -/
@[expose]
def IsWanderingPoint (P : DissipativeSystem Sq) (α : ℝ) (p : P.SystemDomain) : Prop :=
  ∃ D : Set P.SystemDomain, IsOpen D ∧ p ∈ D ∧
    ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t : ℝ, ∀ ht : 0 ≤ t, t₀ < t →
      Disjoint D ((fun q ↦ P.dissipativeFlowDom α t ht q) '' D)

lemma isWanderingPoint_def (P : DissipativeSystem Sq) (α : ℝ) (p : P.SystemDomain) :
    P.IsWanderingPoint α p ↔
      ∃ D : Set P.SystemDomain, IsOpen D ∧ p ∈ D ∧
        ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t : ℝ, ∀ ht : 0 ≤ t, t₀ < t →
          Disjoint D ((fun q ↦ P.dissipativeFlowDom α t ht q) '' D) := by rfl

/-- The transient set `W(P; α)` of all wandering points of `P` under slope `α`. -/
@[expose]
def transientSet (P : DissipativeSystem Sq) (α : ℝ) : Set P.SystemDomain :=
  { p | P.IsWanderingPoint α p }

lemma transientSet_def (P : DissipativeSystem Sq) (α : ℝ) :
    P.transientSet α = { p | P.IsWanderingPoint α p } := rfl

@[simp]
lemma mem_transientSet_iff {P : DissipativeSystem Sq} {α : ℝ} {p : P.SystemDomain} :
    p ∈ P.transientSet α ↔ P.IsWanderingPoint α p := Iff.rfl

/-- The recurrent set (or attractor) `R(P; α) = P \ W(P; α)` of all non-wandering points of `P`. -/
@[expose]
def recurrentSet (P : DissipativeSystem Sq) (α : ℝ) : Set P.SystemDomain :=
  (P.transientSet α)ᶜ

lemma recurrentSet_def (P : DissipativeSystem Sq) (α : ℝ) :
    P.recurrentSet α = (P.transientSet α)ᶜ := rfl

@[simp]
lemma mem_recurrentSet_iff {P : DissipativeSystem Sq} {α : ℝ} {p : P.SystemDomain} :
    p ∈ P.recurrentSet α ↔ ¬ P.IsWanderingPoint α p := Iff.rfl

lemma transientSet_isOpen (P : DissipativeSystem Sq) (α : ℝ) : IsOpen (P.transientSet α) := by
  rw [isOpen_iff_forall_mem_open]
  intro p ⟨D, hD_open, hpD, t₀, ht₀, hdisj⟩
  exact ⟨D, fun q hqD ↦ ⟨D, hD_open, hqD, t₀, ht₀, hdisj⟩, hD_open, hpD⟩

lemma recurrentSet_isClosed (P : DissipativeSystem Sq) (α : ℝ) : IsClosed (P.recurrentSet α) :=
  (P.transientSet_isOpen α).isClosed_compl

/-- The open no-go zone `N(P; α)` swept immediately from `B°` across the square `σa bSq` toward
its right edge. -/
@[expose]
def noGoZone (P : DissipativeSystem Sq) (α : ℝ) : Set P.SystemDomain :=
  { p | 0 < p.1.2.1 ∧
    (origamiBackwardStep P.origami α p.1).1 = P.origami.σa P.barrierSquare ∧
    (origamiBackwardStep P.origami α p.1).2 ∈ P.openBarrierSet }

lemma noGoZone_def (P : DissipativeSystem Sq) (α : ℝ) :
    P.noGoZone α =
      { p | 0 < p.1.2.1 ∧
        (origamiBackwardStep P.origami α p.1).1 = P.origami.σa P.barrierSquare ∧
        (origamiBackwardStep P.origami α p.1).2 ∈ P.openBarrierSet } := rfl

lemma mem_noGoZone_iff {P : DissipativeSystem Sq} {α : ℝ} {p : P.SystemDomain} :
    p ∈ P.noGoZone α ↔
      0 < p.1.2.1 ∧
      (origamiBackwardStep P.origami α p.1).1 = P.origami.σa P.barrierSquare ∧
      (origamiBackwardStep P.origami α p.1).2 ∈ P.openBarrierSet := Iff.rfl

/-- The `k`-th left-edge hit along ordinary backward geodesic flow `(-1, -α)` from `p`. -/
@[expose]
noncomputable def backwardHit (P : DissipativeSystem Sq) (α : ℝ) (k : ℕ) (p : P.PhaseSpace) :
    Sq × ℝ :=
  (origamiEdgeInv P.origami α)^[k] (origamiBackwardStep P.origami α p)

lemma backwardHit_def (P : DissipativeSystem Sq) (α : ℝ) (k : ℕ) (p : P.PhaseSpace) :
    P.backwardHit α k p = (origamiEdgeInv P.origami α)^[k] (origamiBackwardStep P.origami α p) :=
  rfl

/-- Equation (2.3) reverse-flow zone `M(P; B; α)`: points `p` whose ordinary `(-1, -α)` geodesic
trajectory hits `B°` before hitting `closure B` or `closure A` (and without hitting `y = 0` prior
to `B°`). -/
@[expose]
def reverseFlowZone (P : DissipativeSystem Sq) (α : ℝ) : Set P.SystemDomain :=
  { p | 0 < p.1.2.1 ∧ ∃ k : ℕ,
    (P.backwardHit α k p.1).1 = P.origami.σa P.barrierSquare ∧
    (P.backwardHit α k p.1).2 ∈ P.openBarrierSet ∧
    ∀ j : ℕ, j < k →
      0 < (P.backwardHit α j p.1).2 ∧
      ¬ ((P.backwardHit α j p.1).1 = P.origami.σa P.barrierSquare ∧
          (P.backwardHit α j p.1).2 ∈ closure P.barrierSet) ∧
      ¬ ((P.backwardHit α j p.1).1 = P.jumpTargetSquare ∧
          (P.backwardHit α j p.1).2 ∈ closure P.barrierSet) }

lemma reverseFlowZone_def (P : DissipativeSystem Sq) (α : ℝ) :
    P.reverseFlowZone α =
      { p | 0 < p.1.2.1 ∧ ∃ k : ℕ,
        (P.backwardHit α k p.1).1 = P.origami.σa P.barrierSquare ∧
        (P.backwardHit α k p.1).2 ∈ P.openBarrierSet ∧
        ∀ j : ℕ, j < k →
          0 < (P.backwardHit α j p.1).2 ∧
          ¬ ((P.backwardHit α j p.1).1 = P.origami.σa P.barrierSquare ∧
              (P.backwardHit α j p.1).2 ∈ closure P.barrierSet) ∧
          ¬ ((P.backwardHit α j p.1).1 = P.jumpTargetSquare ∧
              (P.backwardHit α j p.1).2 ∈ closure P.barrierSet) } := rfl

lemma mem_reverseFlowZone_iff {P : DissipativeSystem Sq} {α : ℝ} {p : P.SystemDomain} :
    p ∈ P.reverseFlowZone α ↔
      0 < p.1.2.1 ∧ ∃ k : ℕ,
        (P.backwardHit α k p.1).1 = P.origami.σa P.barrierSquare ∧
        (P.backwardHit α k p.1).2 ∈ P.openBarrierSet ∧
        ∀ j : ℕ, j < k →
          0 < (P.backwardHit α j p.1).2 ∧
          ¬ ((P.backwardHit α j p.1).1 = P.origami.σa P.barrierSquare ∧
              (P.backwardHit α j p.1).2 ∈ closure P.barrierSet) ∧
          ¬ ((P.backwardHit α j p.1).1 = P.jumpTargetSquare ∧
              (P.backwardHit α j p.1).2 ∈ closure P.barrierSet) := Iff.rfl

/-- Complement `M^c(P; B; α) = P \ M(P; B; α)` of the reverse-flow zone. -/
@[expose]
def reverseFlowComplement (P : DissipativeSystem Sq) (α : ℝ) : Set P.SystemDomain :=
  (P.reverseFlowZone α)ᶜ

lemma reverseFlowComplement_def (P : DissipativeSystem Sq) (α : ℝ) :
    P.reverseFlowComplement α = (P.reverseFlowZone α)ᶜ := rfl

@[simp]
lemma mem_reverseFlowComplement_iff {P : DissipativeSystem Sq} {α : ℝ} {p : P.SystemDomain} :
    p ∈ P.reverseFlowComplement α ↔ p ∉ P.reverseFlowZone α := Iff.rfl

/-- `noGoZone P α ⊆ reverseFlowZone P α` (`k = 0`). -/
lemma noGoZone_subset_reverseFlowZone (P : DissipativeSystem Sq) (α : ℝ) :
    P.noGoZone α ⊆ P.reverseFlowZone α :=
  fun _ ⟨hx, hc, hy⟩ ↦ ⟨hx, 0, hc, hy, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩

/-- Horizontal-seam-glued slope-`α` parallelogram (strip piece) rooted at left-edge square `c`:
points `p ∈ P.SystemDomain` with `x ∈ Ix` whose backward slope-`α` ray
`origamiBackwardStep P.origami α p.1` hits the left vertical edge of `c` at height in `Iy`.
Because `origamiBackwardStep` glues `y = 1` on any square seamlessly to `y = 0` on `σb`, every
`slopeStrip` has only vertical and slope-`α` boundary edges on the flat translation surface (zero
horizontal boundary seams). -/
@[expose]
def slopeStrip (P : DissipativeSystem Sq) (α : ℝ) (c : Sq) (Ix Iy : Set ℝ) :
    Set P.SystemDomain :=
  { p | p.1.2.1 ∈ Ix ∧
    (origamiBackwardStep P.origami α p.1).1 = c ∧
    (origamiBackwardStep P.origami α p.1).2 ∈ Iy }

lemma slopeStrip_def (P : DissipativeSystem Sq) (α : ℝ) (c : Sq) (Ix Iy : Set ℝ) :
    P.slopeStrip α c Ix Iy =
      { p | p.1.2.1 ∈ Ix ∧
        (origamiBackwardStep P.origami α p.1).1 = c ∧
        (origamiBackwardStep P.origami α p.1).2 ∈ Iy } :=
  rfl

@[simp]
lemma mem_slopeStrip_iff {P : DissipativeSystem Sq} {α : ℝ} {c : Sq} {Ix Iy : Set ℝ}
    {p : P.SystemDomain} :
    p ∈ P.slopeStrip α c Ix Iy ↔
      p.1.2.1 ∈ Ix ∧
      (origamiBackwardStep P.origami α p.1).1 = c ∧
      (origamiBackwardStep P.origami α p.1).2 ∈ Iy := Iff.rfl

/-- A set `S ⊆ P.SystemDomain` is (up to `phaseMeasure`-null boundaries) a finite union of
horizontal-seam-glued polygons with boundary edges that are vertical or of slope `α`. -/
@[expose]
def IsSlopePolygonUnion [MeasurableSpace Sq] (P : DissipativeSystem Sq) (α : ℝ)
    (S : Set P.SystemDomain) : Prop :=
  ∃ (m : ℕ) (c : Fin m → Sq) (Ix Iy : Fin m → Set ℝ),
    (∀ k, (Ix k).OrdConnected ∧ (Iy k).OrdConnected) ∧
    S =ᵐ[P.phaseMeasure] ⋃ k, P.slopeStrip α (c k) (Ix k) (Iy k)

lemma isSlopePolygonUnion_def [MeasurableSpace Sq] (P : DissipativeSystem Sq) (α : ℝ)
    (S : Set P.SystemDomain) :
    P.IsSlopePolygonUnion α S ↔
      ∃ (m : ℕ) (c : Fin m → Sq) (Ix Iy : Fin m → Set ℝ),
        (∀ k, (Ix k).OrdConnected ∧ (Iy k).OrdConnected) ∧
        S =ᵐ[P.phaseMeasure] ⋃ k, P.slopeStrip α (c k) (Ix k) (Iy k) := by rfl

/-- Exact finite union of horizontal-seam-glued slope-`α` polygons (without null-set slack). -/
@[expose]
def IsExactSlopePolygonUnion (P : DissipativeSystem Sq) (α : ℝ) (S : Set P.SystemDomain) : Prop :=
  ∃ (m : ℕ) (c : Fin m → Sq) (Ix Iy : Fin m → Set ℝ),
    (∀ k, (Ix k).OrdConnected ∧ (Iy k).OrdConnected) ∧
    S = ⋃ k, P.slopeStrip α (c k) (Ix k) (Iy k)

lemma isExactSlopePolygonUnion_def (P : DissipativeSystem Sq) (α : ℝ) (S : Set P.SystemDomain) :
    P.IsExactSlopePolygonUnion α S ↔
      ∃ (m : ℕ) (c : Fin m → Sq) (Ix Iy : Fin m → Set ℝ),
        (∀ k, (Ix k).OrdConnected ∧ (Iy k).OrdConnected) ∧
        S = ⋃ k, P.slopeStrip α (c k) (Ix k) (Iy k) := by rfl

lemma IsExactSlopePolygonUnion.isSlopePolygonUnion [MeasurableSpace Sq]
    {P : DissipativeSystem Sq} {α : ℝ} {S : Set P.SystemDomain}
    (h : P.IsExactSlopePolygonUnion α S) :
    P.IsSlopePolygonUnion α S := by
  rcases h with ⟨m, c, Ix, Iy, hord, hS⟩
  exact ⟨m, c, Ix, Iy, hord, by rw [hS]⟩

end DissipativeSystem

end TopologyAndBirkhoff

end Papers.arxiv_2404_00078
