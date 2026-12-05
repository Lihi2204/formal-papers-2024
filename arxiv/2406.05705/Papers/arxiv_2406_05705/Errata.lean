module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Maslyuchenko, Vadym Myronyk,
   Roman Ivasiuk, "Compact subspaces of the space of separately continuous functions with the
   cross-uniform topology", arXiv:2406.05705 (v1), https://arxiv.org/abs/2406.05705v1, DOI:
   https://doi.org/10.1016/j.topol.2024.109047. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.ContinuousMap.PointwiseConvergence
public import PaperLib.Topology.Metrizable.CardinalInvariants
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2406_05705.CrossTopology

/-!
# Counterexamples and Local Repairs for Statement and Proof-Step Discrepancies

This module records self-contained counterexamples and repaired local formulas on canonical
topological and metric carriers for statement and proof-step discrepancies in O. Maslyuchenko,
V. Myronyk, and R. Ivasiuk, *Compact subspaces of the space of separately continuous functions
with the cross-uniform topology* (`arXiv:2406.05705v1`). All results in this module are proved
unconditionally under standard Lean axioms.

## Main declarations

* `SeparatelyContinuousMap.isOpen_crossOpenTopology_of_isOpen_crossUniformTopology`,
  `SeparatelyContinuousMap.exists_isOpen_crossOpen_not_crossUniform_golombUnitInterval`,
  `SeparatelyContinuousMap.crossUniformTopology_ne_crossOpenTopology_golombUnitInterval`,
  `SeparatelyContinuousMap` witness
  `exists_isPseudocompact_t2Space_secondCountable_crossUniformTopology_ne_crossOpenTopology`:
  cross-uniform-to-cross-open inclusion for arbitrary pseudocompact domains and a Hausdorff
  second-countable pseudocompact counterexample to the reverse inclusion without Tychonoffness.
* `SeparatelyContinuousMap.curryLeft`, `SeparatelyContinuousMap.doubleRatioUnitInterval`,
  `SeparatelyContinuousMap.not_continuousAt_curryLeft_doubleRatioUnitInterval_zero`,
  `SeparatelyContinuousMap.exists_separatelyContinuousMap_not_continuous_curry_supNorm`,
  `SeparatelyContinuousMap.not_exists_curry_into_pointwiseContinuousMap_supMetric_unitInterval`:
  discontinuity at $0$ of currying $s(x, y) = 2xy / (x^2 + y^2)$ into supremum-normed
  $C([0, 1], \mathbb{R})$ and nonexistence of a currying map into
  $C_p([0, 1], C([0, 1], \mathbb{R}))$.
* `SeparatelyContinuousMap.not_exists_disjoint_open_families_of_card_eq_min_cellularityHat`,
  `SeparatelyContinuousMap.not_exists_disjoint_open_family_card_eq_min_cellularityHat_unitInterval`,
  `SeparatelyContinuousMap.tsum_bump_ne_double_diag`,
  `SeparatelyContinuousMap.exists_bump_family_tsum_ne_double_diag_unitInterval`,
  `SeparatelyContinuousMap.tsum_bump_eq_single_on_cross`,
  `SeparatelyContinuousMap.tsum_bump_eq_add_on_cross_of_ne`: nonexistence of cellular families of
  cardinality $\min\{\hat{c}(X), \hat{c}(Y)\}$, diagonal bump-sum double-counting on $[0, 1]^2$,
  and repaired cross-restriction sum formulas.

## Source correspondence & errata

* `main.tex` (`arXiv:2406.05705v1`):
  - Section 2 (`lines 291–303`, Proposition 2.1): $S_{cru} = S_{cro}$
    fails for non-feebly-compact Hausdorff second-countable pseudocompact $X$ (`GolombSpace`
    interval witness) with $Y = [0, 1]$ and $Z = \mathbb{R}$, while $S_{cru} \le S_{cro}$ holds
    unconditionally and equality holds for feebly compact (hence Tychonoff pseudocompact) domains.
  - Section 6 (`lines 532–538`, proof of Theorem 6.2):
    $\Phi(s)(x)(y) = s(x, y)$ does not map $S([0, 1]^2, \mathbb{R})$ into
    $C_p([0, 1], C([0, 1], \mathbb{R}))$ under the supremum metric (`doubleRatioUnitInterval`).
  - Section 7 (`lines 546–560`, proof of Theorem 7.1): $|I| = \min\{\hat{c}(X), \hat{c}(Y)\}$
    admits no cellular family (intended: $\max\{\aleph_0, w(K)\}$), and $u_{i_0} f_{i_0} +
    u_{j_0} f_{j_0}$ double-counts diagonal points where $i_0 = j_0$.
-/

public section

namespace Papers.arxiv_2406_05705

open Filter Function Set TopologicalSpace Topology
open scoped Cardinal ENNReal

namespace SeparatelyContinuousMap

/-! ### 1. Pseudocompactness without complete regularity and cross topologies -/

section PseudocompactCounterexample

private lemma infinite_unitInterval : Infinite unitInterval := by
  refine Infinite.of_injective
    (fun n : ℕ ↦ (⟨((n : ℝ) + 1)⁻¹, inv_nonneg.mpr (by positivity),
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩ : unitInterval))
    fun m n h ↦ ?_
  have hmn : (m : ℝ) + 1 = (n : ℝ) + 1 := inv_injective (congrArg Subtype.val h)
  exact Nat.cast_injective (add_right_cancel hmn)

private lemma infinite_golombIntervalWitnessSet :
    Infinite TopologicalSpace.golombIntervalWitnessSet := by
  have : Infinite unitInterval := infinite_unitInterval
  refine Infinite.of_injective
    (fun t : unitInterval ↦ (⟨(t, GolombSpace.ofNat 1),
      TopologicalSpace.mem_golombIntervalWitnessSet_ofNat_one t⟩ :
      TopologicalSpace.golombIntervalWitnessSet))
    fun s t h ↦ congrArg (fun p : TopologicalSpace.golombIntervalWitnessSet ↦ p.1.1) h

private lemma isPseudocompact_cross_singleton_of_isPseudocompact {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [IsPseudocompact X] [IsPseudocompact Y]
    (a : X) (b : Y) : IsPseudocompact ↥(cross {(a, b)}) := by
  let L : Set (X × Y) := ({a} : Set X) ×ˢ (Set.univ : Set Y)
  let R : Set (X × Y) := (Set.univ : Set X) ×ˢ ({b} : Set Y)
  have hL : IsPseudocompact ↥L := by
    let fL : Y → ↥L := fun y ↦ ⟨(a, y), rfl, trivial⟩
    have hfL_cont : Continuous fL := (continuous_const.prodMk continuous_id).subtype_mk _
    have hfL_surj : Surjective fL := by rintro ⟨⟨_, y⟩, rfl, -⟩; exact ⟨y, rfl⟩
    exact IsPseudocompact.of_continuous_surjective hfL_cont hfL_surj
  have hR : IsPseudocompact ↥R := by
    let fR : X → ↥R := fun x ↦ ⟨(x, b), trivial, rfl⟩
    have hfR_cont : Continuous fR := (continuous_id.prodMk continuous_const).subtype_mk _
    have hfR_surj : Surjective fR := by rintro ⟨⟨x, _⟩, -, rfl⟩; exact ⟨x, rfl⟩
    exact IsPseudocompact.of_continuous_surjective hfR_cont hfR_surj
  rw [cross_singleton_eq]
  exact @IsPseudocompact.union (X × Y) _ L R hL hR

private lemma mem_closure_subtype_iff_mem_closure_amb {E : Type*} [TopologicalSpace E]
    {C G : Set E} (hGC : G ⊆ C) {p : E} (hpC : p ∈ C) :
    (⟨p, hpC⟩ : C) ∈ closure ((↑) ⁻¹' G : Set C) ↔ p ∈ closure G := by
  have himg : ((↑) : C → E) '' ((↑) ⁻¹' G : Set C) = G := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hGC hx, hx⟩⟩
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage, himg]

/-- For arbitrary pseudocompact topological spaces $X$ and $Y$ (with no separation axioms) and any
metric space $Z$, every set open in the cross-uniform topology on $S(X \times Y, Z)$ is also open
in the cross-open topology. -/
theorem isOpen_crossOpenTopology_of_isOpen_crossUniformTopology {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [IsPseudocompact X] [IsPseudocompact Y]
    [MetricSpace Z] {U : Set (SeparatelyContinuousMap X Y Z)}
    (hU : IsOpen[crossUniformTopology] U) :
    IsOpen[crossOpenTopology] U := by
  classical
  rw [@isOpen_iff_mem_nhds _ crossOpenTopology]
  intro s hsU
  have hnhds : U ∈ @nhds (SeparatelyContinuousMap X Y Z) crossUniformTopology s :=
    (@IsOpen.mem_nhds _ crossUniformTopology s U) hU hsU
  obtain ⟨S, hSfin, hSpos, hSU⟩ := mem_nhds_crossUniformTopology_iff.mp hnhds
  refine mem_of_superset ((Filter.biInter_mem hSfin).mpr fun q hqS ↦ ?_) hSU
  let c : X × Y := (q.1, q.2.1)
  let ε : ℝ := q.2.2
  have hε : 0 < ε := hSpos q hqS
  have : IsPseudocompact ↥(cross {c}) := isPseudocompact_cross_singleton_of_isPseudocompact c.1 c.2
  have : IsPseudocompact ↥(s '' cross {c}) := IsPseudocompact.image (s.continuousOn_cross c)
  have hcompImg : CompactSpace ↥(s '' cross {c}) := IsPseudocompact.compactSpace_of_metrizableSpace
  have hcompC : IsCompact (s '' cross {c}) := isCompact_iff_compactSpace.mpr hcompImg
  have hcov : s '' cross {c} ⊆ ⋃ p : cross {c}, Metric.ball (s p.1) (ε / 3) := by
    rintro _ ⟨p, hpC, rfl⟩
    exact Set.mem_iUnion.mpr ⟨⟨p, hpC⟩, Metric.mem_ball_self (by positivity)⟩
  obtain ⟨F, hFcov⟩ := hcompC.elim_finite_subcover
    (fun p : cross {c} ↦ Metric.ball (s p.1) (ε / 3)) (fun _ ↦ Metric.isOpen_ball) hcov
  let G : cross {c} → Set (X × Y) := fun p ↦ cross {c} ∩ s ⁻¹' Metric.ball (s p.1) (ε / 3)
  let K : cross {c} → Set (X × Y) := fun p ↦ closure (G p) ∩ cross {c}
  let W : cross {c} → Set Z := fun p ↦ Metric.ball (s p.1) (ε / 2)
  have hK_cro : ∀ p : cross {c}, K p ∈ croFamily X Y := fun p ↦ by
    refine ⟨cross {c}, cross_singleton_mem_crFamily c, G p, Set.inter_subset_left, ?_, rfl⟩
    have hpre : ((↑) ⁻¹' G p : Set (cross {c})) =
        (fun r : cross {c} ↦ s r.1) ⁻¹' Metric.ball (s p.1) (ε / 3) := by ext ⟨r, _⟩; simp [G]
    exact hpre ▸ Metric.isOpen_ball.preimage (s.continuous_restrict_cross c)
  have hs_mem : ∀ p : cross {c}, s ∈ crossOpenSet (K p) (W p) := fun p r hrK ↦ by
    have hr_cl : (⟨r, hrK.2⟩ : cross {c}) ∈ closure ((↑) ⁻¹' G p : Set (cross {c})) :=
      (mem_closure_subtype_iff_mem_closure_amb Set.inter_subset_left hrK.2).mpr hrK.1
    have hmap : Set.MapsTo (fun w : cross {c} ↦ s w.1) ((↑) ⁻¹' G p : Set (cross {c}))
        (Metric.closedBall (s p.1) (ε / 3)) := fun _ hr ↦ Metric.ball_subset_closedBall hr.2
    have himg : (fun w : cross {c} ↦ s w.1) '' closure ((↑) ⁻¹' G p : Set (cross {c})) ⊆
        Metric.closedBall (s p.1) (ε / 3) :=
      (image_closure_subset_closure_image (s.continuous_restrict_cross c)).trans
        (closure_minimal (Set.image_subset_iff.mpr hmap) Metric.isClosed_closedBall)
    exact Metric.closedBall_subset_ball (by linarith) (himg (Set.mem_image_of_mem _ hr_cl))
  let O : Set (SeparatelyContinuousMap X Y Z) := ⋂ p ∈ F, crossOpenSet (K p) (W p)
  have hO_open : IsOpen[crossOpenTopology] O :=
    F.finite_toSet.isOpen_biInter fun p _ ↦ isOpen_crossOpenSet (hK_cro p) Metric.isOpen_ball
  refine mem_of_superset (hO_open.mem_nhds (Set.mem_iInter₂.mpr fun p _ ↦ hs_mem p))
    fun t ht r hrC ↦ ?_
  obtain ⟨p, hpF, hsr⟩ := Set.mem_iUnion₂.mp (hFcov (Set.mem_image_of_mem s hrC))
  have htr : t r ∈ W p := Set.mem_iInter₂.mp ht p hpF ⟨subset_closure ⟨hrC, hsr⟩, hrC⟩
  have h1 : dist (s r) (s p.1) < ε / 3 := Metric.mem_ball.mp hsr
  have h2 : dist (s p.1) (t r) < ε / 2 := by simpa [W, Metric.mem_ball, dist_comm] using htr
  linarith [dist_triangle (s r) (s p.1) (t r)]

/-- On $X = \mathrm{golombIntervalWitnessSet}$ (a nonempty infinite Hausdorff second-countable
pseudocompact space), $Y = [0, 1]$ (compact metrizable), and $Z = \mathbb{R}$, there exists a
subbasic cross-open set in $S(X \times [0, 1], \mathbb{R})$ that is open in `crossOpenTopology`
but not open in `crossUniformTopology`. -/
theorem exists_isOpen_crossOpen_not_crossUniform_golombUnitInterval :
    ∃ O : Set (SeparatelyContinuousMap
        TopologicalSpace.golombIntervalWitnessSet unitInterval ℝ),
      IsOpen[crossOpenTopology] O ∧ ¬ IsOpen[crossUniformTopology] O := by
  let X := TopologicalSpace.golombIntervalWitnessSet
  let p₀ : GolombSpace := GolombSpace.ofNat 1
  let q₀ : GolombSpace := GolombSpace.ofNat 2
  have hpq : p₀ ≠ q₀ := by decide
  obtain ⟨V₀, U, hV₀o, hUo, hp₀, hq₀, hVU⟩ := t2_separation hpq
  let U_X : Set X := {x : X | (0 : unitInterval) < x.1.1 ∧ x.1.2 ∈ U}
  have hU_X_open : IsOpen U_X := by
    have hpre : U_X = Subtype.val ⁻¹' (Set.Ioi (0 : unitInterval) ×ˢ U) := by ext x; simp [U_X]
    exact hpre ▸ (isOpen_Ioi.prod hUo).preimage continuous_subtype_val
  let bX : X :=
    ⟨((0 : unitInterval), p₀), TopologicalSpace.mem_golombIntervalWitnessSet_ofNat_one 0⟩
  let c : X × unitInterval := (bX, 0)
  let C : Set (X × unitInterval) := cross {c}
  let G : Set (X × unitInterval) := (U_X ×ˢ Set.univ) ∩ C
  have hGo : IsOpen ((↑) ⁻¹' G : Set C) := by
    have hpre : ((↑) ⁻¹' G : Set C) = ((↑) : C → X × unitInterval) ⁻¹' (U_X ×ˢ Set.univ) := by
      ext ⟨p, _⟩; simp [G]
    exact hpre ▸ (hU_X_open.prod isOpen_univ).preimage continuous_subtype_val
  let A : Set (X × unitInterval) := closure G ∩ C
  have hA_cro : A ∈ croFamily X unitInterval :=
    ⟨C, cross_singleton_mem_crFamily c, G, Set.inter_subset_right, hGo, rfl⟩
  let coord : X → ℝ := fun x ↦ (x.1.1 : ℝ)
  have hcoord_cont : Continuous coord :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  let s : SeparatelyContinuousMap X unitInterval ℝ :=
    mk (fun p ↦ coord p.1) (isSeparatelyContinuous_of_continuous (hcoord_cont.comp continuous_fst))
  let W : Set ℝ := Set.Ioo (0 : ℝ) 2
  have hcl_pos : ∀ x : X, x ∈ closure U_X → (0 : ℝ) < (x.1.1 : ℝ) := by
    intro x hx
    by_contra! hle
    have hx0 : x.1.1 = 0 := Subtype.ext (le_antisymm hle x.1.1.2.1)
    have hxp₀ : x.1.2 = p₀ := by
      rcases TopologicalSpace.mem_golombIntervalWitnessSet_iff.mp x.2 with ⟨_, h⟩ | hlt
      · exact h
      · exact False.elim ((lt_irrefl (0 : unitInterval)) (hx0 ▸ hlt))
    let W₀ : Set X := {y : X | y.1.2 ∈ V₀}
    have hW₀o : IsOpen W₀ := by
      have hpre : W₀ = Subtype.val ⁻¹' (Set.univ ×ˢ V₀) := by ext y; simp [W₀]
      exact hpre ▸ (isOpen_univ.prod hV₀o).preimage continuous_subtype_val
    have hxW₀ : x ∈ W₀ := by simpa [W₀, hxp₀] using hp₀
    obtain ⟨y, hyW₀, hyU⟩ := mem_closure_iff.mp hx W₀ hW₀o hxW₀
    exact Set.disjoint_left.mp hVU hyW₀ hyU.2
  have hsA : s ∈ crossOpenSet A W := by
    rintro ⟨x, _⟩ ⟨hxyG, _⟩
    have hmem := closure_mono (Set.inter_subset_left : G ⊆ U_X ×ˢ Set.univ) hxyG
    rw [closure_prod_eq, closure_univ] at hmem
    exact ⟨hcl_pos x hmem.1, lt_of_le_of_lt x.1.1.2.2 one_lt_two⟩
  refine ⟨crossOpenSet A W, isOpen_crossOpenSet hA_cro isOpen_Ioo, fun hopen_cru ↦ ?_⟩
  have hnhds : crossOpenSet A W ∈ @nhds (SeparatelyContinuousMap X unitInterval ℝ)
      crossUniformTopology s :=
    (@IsOpen.mem_nhds _ crossUniformTopology s (crossOpenSet A W)) hopen_cru hsA
  obtain ⟨E, ε, hε, hEO⟩ := mem_nhds_crossUniformTopology_iff_crossEDist.mp hnhds
  obtain ⟨r, -, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hrpos : 0 < r := ENNReal.ofReal_pos.mp hrε.1
  let δ : ℝ := min (r / 2) (1 / 2)
  have hδpos : 0 < δ := lt_min (half_pos hrpos) (by norm_num)
  let t : SeparatelyContinuousMap X unitInterval ℝ :=
    mk (fun p ↦ s p - δ) (isSeparatelyContinuous_of_continuous
      ((hcoord_cont.comp continuous_fst).sub continuous_const))
  have htE : ∀ d ∈ E, crossEDist d s t < ε := fun d _ ↦ by
    have hle : crossEDist d s t ≤ ENNReal.ofReal δ := crossEDist_le_iff.mpr fun p _ ↦ by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (by change dist (s p) (s p - δ) ≤ δ; simp [abs_of_pos hδpos])
    have hlt : ENNReal.ofReal δ < ENNReal.ofReal r :=
      (ENNReal.ofReal_lt_ofReal_iff hrpos).mpr
        (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hrpos))
    exact hle.trans_lt (hlt.trans hrε.2)
  have htA : t ∈ crossOpenSet A W := hEO htE
  let m : ℕ := ⌈1 / δ⌉₊ + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  let tm : unitInterval :=
    ⟨((m : ℝ) + 1)⁻¹, inv_nonneg.mpr hm_pos.le,
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])⟩
  have htm_pos : (0 : unitInterval) < tm := by change (0 : ℝ) < ((m : ℝ) + 1)⁻¹; positivity
  let xm : X := ⟨(tm, q₀), TopologicalSpace.mem_golombIntervalWitnessSet_iff.mpr (Or.inr htm_pos)⟩
  have hxm_C : (xm, (0 : unitInterval)) ∈ C := mem_cross_singleton_iff.mpr (Or.inr rfl)
  have hxm_A : (xm, (0 : unitInterval)) ∈ A :=
    ⟨subset_closure ⟨⟨⟨htm_pos, hq₀⟩, trivial⟩, hxm_C⟩, hxm_C⟩
  have hpos_diff : 0 < ((m : ℝ) + 1)⁻¹ - δ := (htA hxm_A).1
  have h1 : 1 / δ < (m : ℝ) + 1 := by
    have hm_eq : (m : ℝ) = (⌈1 / δ⌉₊ : ℝ) + 1 := by push_cast [m]; rfl
    linarith [Nat.le_ceil (1 / δ)]
  linarith [(inv_lt_iff_one_lt_mul₀ hm_pos).mpr ((div_lt_iff₀' hδpos).mp h1)]

/-- On $X = \mathrm{golombIntervalWitnessSet}$, $Y = [0, 1]$, and $Z = \mathbb{R}$, the
cross-uniform topology and the cross-open topology on $S(X \times [0, 1], \mathbb{R})$ do not
coincide. -/
theorem crossUniformTopology_ne_crossOpenTopology_golombUnitInterval :
    (crossUniformTopology : TopologicalSpace
        (SeparatelyContinuousMap TopologicalSpace.golombIntervalWitnessSet unitInterval ℝ)) ≠
      crossOpenTopology := fun heq ↦ by
  obtain ⟨O, hO_cro, hO_not_cru⟩ := exists_isOpen_crossOpen_not_crossUniform_golombUnitInterval
  exact hO_not_cru (heq ▸ hO_cro)

/-- There exist nonempty infinite Hausdorff second-countable pseudocompact spaces $X$ and $Y$
(with $Y = [0, 1]$ compact metrizable) such that on $S(X \times Y, \mathbb{R})$ the cross-uniform
topology is strictly coarser than the cross-open topology: `crossUniformTopology ≠
crossOpenTopology` and there exists a cross-open set that is not cross-uniform open. -/
theorem exists_isPseudocompact_t2Space_secondCountable_crossUniformTopology_ne_crossOpenTopology :
    ∃ (X Y : Type) (tX : TopologicalSpace X) (tY : TopologicalSpace Y),
      Nonempty X ∧ Infinite X ∧ @T2Space X tX ∧ @SecondCountableTopology X tX ∧
      @IsPseudocompact X tX ∧
      Nonempty Y ∧ Infinite Y ∧ @CompactSpace Y tY ∧ @MetrizableSpace Y tY ∧
      @T2Space Y tY ∧ @SecondCountableTopology Y tY ∧ @IsPseudocompact Y tY ∧
      (@crossUniformTopology X Y ℝ tX tY _ ≠ @crossOpenTopology X Y ℝ tX tY _) ∧
      ∃ O : Set (@SeparatelyContinuousMap X Y ℝ tX tY _),
        @IsOpen _ (@crossOpenTopology X Y ℝ tX tY _) O ∧
        ¬ @IsOpen _ (@crossUniformTopology X Y ℝ tX tY _) O := by
  have : Infinite TopologicalSpace.golombIntervalWitnessSet := infinite_golombIntervalWitnessSet
  have : Infinite unitInterval := infinite_unitInterval
  exact ⟨TopologicalSpace.golombIntervalWitnessSet, unitInterval, inferInstance, inferInstance,
    inferInstance, inferInstance, TopologicalSpace.t2Space_golombIntervalWitnessSet,
    TopologicalSpace.secondCountableTopology_golombIntervalWitnessSet,
    TopologicalSpace.isPseudocompact_golombIntervalWitnessSet,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, FeeblyCompactSpace.toIsPseudocompact,
    crossUniformTopology_ne_crossOpenTopology_golombUnitInterval,
    exists_isOpen_crossOpen_not_crossUniform_golombUnitInterval⟩

end PseudocompactCounterexample

/-! ### 2. Discontinuity of currying into supremum-metric $C(Y, Z)$ -/

section CurrySupMetricCounterexample

/-- Left-curried slice map $x \mapsto (y \mapsto s(x, y))$ from $X$ into $C(Y, Z)$ associated to a
separately continuous map $s \in S(X \times Y, Z)$. -/
@[expose]
def curryLeft {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (s : SeparatelyContinuousMap X Y Z) (x : X) : C(Y, Z) :=
  ⟨fun y ↦ s (x, y), s.continuous_fst_fixed x⟩

/-- Definitional unfolding of `SeparatelyContinuousMap.curryLeft`. -/
theorem curryLeft_def {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (s : SeparatelyContinuousMap X Y Z) (x : X) :
    s.curryLeft x = ⟨fun y ↦ s (x, y), s.continuous_fst_fixed x⟩ := rfl

/-- Pointwise evaluation of `SeparatelyContinuousMap.curryLeft`. -/
@[simp, grind =]
theorem curryLeft_apply {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (s : SeparatelyContinuousMap X Y Z) (x : X) (y : Y) :
    s.curryLeft x y = s (x, y) := rfl

private noncomputable def doubleRatioFun (p : unitInterval × unitInterval) : ℝ :=
  if p.1 = 0 ∧ p.2 = 0 then 0
  else 2 * (p.1 : ℝ) * (p.2 : ℝ) / ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)

private lemma doubleRatioFun_eq_div (p : unitInterval × unitInterval) :
    doubleRatioFun p = 2 * (p.1 : ℝ) * (p.2 : ℝ) / ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
  by_cases hp : p.1 = 0 ∧ p.2 = 0
  · rcases hp with ⟨hp1, hp2⟩; simp [doubleRatioFun, hp1, hp2]
  · simp [doubleRatioFun, hp]

private lemma isSeparatelyContinuous_doubleRatioFun :
    IsSeparatelyContinuous doubleRatioFun := by
  have hslice : ∀ x : unitInterval, Continuous fun y : unitInterval ↦ doubleRatioFun (x, y) :=
    fun x ↦ by
      have hfun : (fun y : unitInterval ↦ doubleRatioFun (x, y)) =
          fun y : unitInterval ↦ 2 * (x : ℝ) * (y : ℝ) / ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) := by
        ext y; exact doubleRatioFun_eq_div (x, y)
      rw [hfun]
      by_cases hx : (x : ℝ) = 0
      · have hzero : (fun y : unitInterval ↦
            2 * (x : ℝ) * (y : ℝ) / ((x : ℝ) ^ 2 + (y : ℝ) ^ 2)) = fun _ ↦ 0 := by
          ext y; simp [hx]
        exact hzero ▸ continuous_const
      · have hpos : ∀ y : unitInterval, (x : ℝ) ^ 2 + (y : ℝ) ^ 2 ≠ 0 := fun y hsum ↦
          hx (sq_eq_zero_iff.mp (by linarith [sq_nonneg (x : ℝ), sq_nonneg (y : ℝ)]))
        exact (continuous_const.mul continuous_subtype_val).div
          (continuous_const.add (continuous_subtype_val.pow 2)) hpos
  refine ⟨hslice, fun y ↦ ?_⟩
  have hsymm : (fun x : unitInterval ↦ doubleRatioFun (x, y)) =
      fun x : unitInterval ↦ doubleRatioFun (y, x) := by
    ext x; rw [doubleRatioFun_eq_div, doubleRatioFun_eq_div]; ring
  exact hsymm ▸ hslice y

/-- The classical separately continuous map $s \in S([0, 1] \times [0, 1], \mathbb{R})$ given by
$s(x, y) = 2xy / (x^2 + y^2)$ for $(x, y) \ne (0, 0)$ and $s(0, 0) = 0$. -/
noncomputable def doubleRatioUnitInterval :
    SeparatelyContinuousMap unitInterval unitInterval ℝ :=
  mk doubleRatioFun isSeparatelyContinuous_doubleRatioFun

/-- Explicit piecewise formula for `SeparatelyContinuousMap.doubleRatioUnitInterval`, avoiding
division by zero at $(0, 0)$ while keeping a strictly positive denominator off $(0, 0)$. -/
theorem doubleRatioUnitInterval_apply (p : unitInterval × unitInterval) :
    doubleRatioUnitInterval p =
      if p.1 = 0 ∧ p.2 = 0 then 0
      else 2 * (p.1 : ℝ) * (p.2 : ℝ) / ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by rfl

/-- `SeparatelyContinuousMap.doubleRatioUnitInterval` vanishes on the vertical axis $x = 0$. -/
@[simp]
theorem doubleRatioUnitInterval_apply_zero_left (y : unitInterval) :
    doubleRatioUnitInterval (0, y) = 0 := by
  change doubleRatioFun (0, y) = 0; rw [doubleRatioFun_eq_div]; simp

/-- `SeparatelyContinuousMap.doubleRatioUnitInterval` vanishes on the horizontal axis $y = 0$. -/
@[simp]
theorem doubleRatioUnitInterval_apply_zero_right (x : unitInterval) :
    doubleRatioUnitInterval (x, 0) = 0 := by
  change doubleRatioFun (x, 0) = 0; rw [doubleRatioFun_eq_div]; simp

/-- Along the positive diagonal $y = x \ne 0$ in $[0, 1]$, `doubleRatioUnitInterval (x, x) = 1`. -/
theorem doubleRatioUnitInterval_apply_diag {x : unitInterval} (hx : x ≠ 0) :
    doubleRatioUnitInterval (x, x) = 1 := by
  have hxr : (x : ℝ) ≠ 0 := fun h ↦ hx (Subtype.ext h)
  change doubleRatioFun (x, x) = 1; rw [doubleRatioFun_eq_div]; field_simp [hxr]; ring

/-- At $x = 0$, the curried slice `doubleRatioUnitInterval.curryLeft 0` is the zero function in
$C([0, 1], \mathbb{R})$. -/
@[simp]
theorem curryLeft_doubleRatioUnitInterval_zero :
    doubleRatioUnitInterval.curryLeft 0 = 0 := by
  ext y; exact doubleRatioUnitInterval_apply_zero_left y

/-- For every nonzero $x \in (0, 1]$, the supremum distance in $C([0, 1], \mathbb{R})$ between the
slice `doubleRatioUnitInterval.curryLeft x` and the slice at $0$ equals $1$. -/
theorem dist_curryLeft_doubleRatioUnitInterval_zero {x : unitInterval} (hx : x ≠ 0) :
    dist (doubleRatioUnitInterval.curryLeft x) (doubleRatioUnitInterval.curryLeft 0) = 1 := by
  rw [curryLeft_doubleRatioUnitInterval_zero, dist_zero_right]
  refine le_antisymm ?_ ?_
  · rw [(doubleRatioUnitInterval.curryLeft x).norm_le zero_le_one]
    intro y
    rw [curryLeft_apply]
    change |doubleRatioFun (x, y)| ≤ 1
    rw [doubleRatioFun_eq_div]
    have hxr : (x : ℝ) ≠ 0 := fun h ↦ hx (Subtype.ext h)
    have hden_pos : 0 < (x : ℝ) ^ 2 + (y : ℝ) ^ 2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hxr) (sq_nonneg _)
    have hnum_nonneg : 0 ≤ 2 * (x : ℝ) * (y : ℝ) :=
      mul_nonneg (mul_nonneg zero_le_two x.2.1) y.2.1
    rw [abs_of_nonneg (div_nonneg hnum_nonneg hden_pos.le), div_le_one hden_pos]
    nlinarith [sq_nonneg ((x : ℝ) - (y : ℝ))]
  · simpa [curryLeft_apply, doubleRatioUnitInterval_apply_diag hx] using
      (doubleRatioUnitInterval.curryLeft x).norm_coe_le_norm x

/-- The curried slice map `doubleRatioUnitInterval.curryLeft : [0, 1] → C([0, 1], ℝ)` into the
supremum-normed space $C([0, 1], \mathbb{R})$ is discontinuous at $0$. -/
theorem not_continuousAt_curryLeft_doubleRatioUnitInterval_zero :
    ¬ ContinuousAt doubleRatioUnitInterval.curryLeft (0 : unitInterval) := by
  intro hcont
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (hcont.preimage_mem_nhds (Metric.ball_mem_nhds _ zero_lt_one))
  let r : ℝ := min (δ / 2) 1
  have hrpos : 0 < r := lt_min (half_pos hδ) zero_lt_one
  let x : unitInterval := ⟨r, hrpos.le, min_le_right _ _⟩
  have hx0 : x ≠ 0 := fun h ↦ hrpos.ne' (congrArg Subtype.val h)
  have hx_ball : x ∈ Metric.ball (0 : unitInterval) δ := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero,
      abs_of_pos hrpos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hlt : dist (doubleRatioUnitInterval.curryLeft x)
      (doubleRatioUnitInterval.curryLeft 0) < 1 := Metric.mem_ball.mp (hball hx_ball)
  exact lt_irrefl 1 (dist_curryLeft_doubleRatioUnitInterval_zero hx0 ▸ hlt)

/-- The curried slice map `doubleRatioUnitInterval.curryLeft : [0, 1] → C([0, 1], ℝ)` (with
$C([0, 1], \mathbb{R})$ carrying its canonical supremum metric) is not continuous. -/
theorem separatelyContinuous_not_continuous_uncurry_supMetric_unitInterval :
    ¬ Continuous doubleRatioUnitInterval.curryLeft := fun h ↦
  not_continuousAt_curryLeft_doubleRatioUnitInterval_zero h.continuousAt

/-- On the infinite compact metrizable spaces $X = Y = [0, 1]$ and $Z = \mathbb{R}$, there exists
$s \in S([0, 1] \times [0, 1], \mathbb{R})$ whose slice map $x \mapsto s^x$ into supremum-normed
$C([0, 1], \mathbb{R})$ is discontinuous at $0$ (with $\sup_{y \in [0, 1]} |s(x, y) - s(0, y)| = 1$
for all $x \ne 0$), and hence admits no representative in $C_p([0, 1], C([0, 1], \mathbb{R}))$. -/
theorem exists_separatelyContinuousMap_not_continuous_curry_supNorm :
    ∃ s : SeparatelyContinuousMap unitInterval unitInterval ℝ,
      (∀ x : unitInterval, x ≠ 0 →
        (⨆ y : unitInterval, dist (s.curryLeft x y) (s.curryLeft 0 y)) = 1) ∧
      ¬ ContinuousAt s.curryLeft (0 : unitInterval) ∧
      ¬ Continuous s.curryLeft ∧
      ¬ ∃ u : PointwiseContinuousMap unitInterval C(unitInterval, ℝ),
        ∀ x y : unitInterval, u x y = s (x, y) := by
  refine ⟨doubleRatioUnitInterval, fun x hx ↦ ?_,
    not_continuousAt_curryLeft_doubleRatioUnitInterval_zero,
    separatelyContinuous_not_continuous_uncurry_supMetric_unitInterval, ?_⟩
  · rw [← ContinuousMap.dist_eq_iSup]
    exact dist_curryLeft_doubleRatioUnitInterval_zero hx
  · rintro ⟨u, hu⟩
    have heq : doubleRatioUnitInterval.curryLeft = fun x ↦ u x := by ext x y; exact (hu x y).symm
    exact separatelyContinuous_not_continuous_uncurry_supMetric_unitInterval (heq ▸ u.continuous)

/-- There does not exist any map
$\Phi : S([0, 1] \times [0, 1], \mathbb{R}) \to C_p([0, 1], C([0, 1], \mathbb{R}))$ (where
$C([0, 1], \mathbb{R})$ carries the supremum metric) satisfying $\Phi(s)(x)(y) = s(x, y)$ for all
$s$, $x$, and $y$. -/
theorem not_exists_curry_into_pointwiseContinuousMap_supMetric_unitInterval :
    ¬ ∃ Φ : SeparatelyContinuousMap unitInterval unitInterval ℝ →
        PointwiseContinuousMap unitInterval C(unitInterval, ℝ),
      ∀ (s : SeparatelyContinuousMap unitInterval unitInterval ℝ)
        (x y : unitInterval), Φ s x y = s (x, y) := by
  rintro ⟨Φ, hΦ⟩
  obtain ⟨s, -, -, -, hno⟩ := exists_separatelyContinuousMap_not_continuous_curry_supNorm
  exact hno ⟨Φ s, hΦ s⟩

end CurrySupMetricCounterexample

/-! ### 3. Cardinal choice and diagonal bump-sum double-counting on crosses -/

section BumpSumAndCellularityCounterexamples

universe u

/-- For any topological spaces $X$ and $Y$ in the same universe and any index type $\iota$ of
cardinality `#ι = min (cellularityHat X) (cellularityHat Y)`, there cannot simultaneously exist
pairwise disjoint families of nonempty open sets indexed by $\iota$ in both $X$ and $Y$. -/
theorem not_exists_disjoint_open_families_of_card_eq_min_cellularityHat
    {X Y ι : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (hι : #ι = min (cellularityHat X) (cellularityHat Y)) :
    ¬ ((∃ U : ι → Set X, (∀ i, IsOpen (U i) ∧ (U i).Nonempty) ∧ Pairwise (Disjoint on U)) ∧
       (∃ V : ι → Set Y, (∀ i, IsOpen (V i) ∧ (V i).Nonempty) ∧ Pairwise (Disjoint on V))) := by
  rintro ⟨⟨U, hUo, hUdisj⟩, ⟨V, hVo, hVdisj⟩⟩
  have hU_inj : Injective U := fun i j hij ↦ by
    by_contra hne
    obtain ⟨x, hx⟩ := (hUo i).2
    exact Set.disjoint_left.mp (hUdisj hne) hx (hij ▸ hx)
  have hV_inj : Injective V := fun i j hij ↦ by
    by_contra hne
    obtain ⟨y, hy⟩ := (hVo i).2
    exact Set.disjoint_left.mp (hVdisj hne) hy (hij ▸ hy)
  have hCU : IsCellularFamily (Set.range U) :=
    ⟨by rintro _ ⟨i, rfl⟩; exact hUo i,
     by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne; exact hUdisj fun hij ↦ hne (congrArg U hij)⟩
  have hCV : IsCellularFamily (Set.range V) :=
    ⟨by rintro _ ⟨i, rfl⟩; exact hVo i,
     by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne; exact hVdisj fun hij ↦ hne (congrArg V hij)⟩
  have hcardU : #(Set.range U) = #ι := by simpa using Cardinal.mk_range_eq_of_injective hU_inj
  have hcardV : #(Set.range V) = #ι := by simpa using Cardinal.mk_range_eq_of_injective hV_inj
  rcases min_choice (cellularityHat X) (cellularityHat Y) with hminX | hminY
  · exact not_exists_isCellularFamily_card_eq_of_cellularityHat_le (hι.trans hminX).symm.le
      ⟨Set.range U, hCU, hcardU⟩
  · exact not_exists_isCellularFamily_card_eq_of_cellularityHat_le (hι.trans hminY).symm.le
      ⟨Set.range V, hCV, hcardV⟩

/-- Concrete instance on $X = Y = [0, 1]$ (`unitInterval`): when $\iota$ has cardinality
`min (cellularityHat unitInterval) (cellularityHat unitInterval)`, $[0, 1]$ admits no
$\iota$-indexed pairwise disjoint family of nonempty open subsets. -/
theorem not_exists_disjoint_open_family_card_eq_min_cellularityHat_unitInterval :
    let m := min (cellularityHat unitInterval) (cellularityHat unitInterval)
    ¬ ∃ U : m.out → Set unitInterval,
      (∀ i, IsOpen (U i) ∧ (U i).Nonempty) ∧ Pairwise (Disjoint on U) := by
  intro m ⟨U, hU⟩
  exact not_exists_disjoint_open_families_of_card_eq_min_cellularityHat
    (X := unitInterval) (Y := unitInterval) (Cardinal.mk_out m) ⟨⟨U, hU⟩, ⟨U, hU⟩⟩

/-- **Diagonal double-counting discrepancy for disjoint rectangle bumps**: given pairwise disjoint
families $(U_i)_{i \in \iota}$ in $X$ and $(V_i)_{i \in \iota}$ in $Y$ with base points
$a_i \in U_i$, $b_i \in V_i$ and functions $f_i : X \times Y \to \mathbb{R}$ vanishing outside
$U_i \times V_i$ with $f_i(a_i, b_i) = 1$, at $c = (a_k, b_k)$ the unique exclusion indices
satisfy $i_0 = k$ and $j_0 = k$, and for $u_k = 1$ the series $\sum_{i \in \iota} u_i f_i(a_k, b_k)$
converges to $1$ whereas $u_{i_0} f_{i_0}(a_k, b_k) + u_{j_0} f_{j_0}(a_k, b_k) = 2 \ne 1$. -/
theorem tsum_bump_ne_double_diag {ι X Y : Type*}
    {U : ι → Set X} {V : ι → Set Y}
    (hU : Pairwise (Disjoint on U)) (hV : Pairwise (Disjoint on V))
    {a : ι → X} {b : ι → Y} (ha : ∀ i, a i ∈ U i) (hb : ∀ i, b i ∈ V i)
    {f : ι → X × Y → ℝ}
    (hf_supp : ∀ i p, p ∉ U i ×ˢ V i → f i p = 0) (hf_peak : ∀ i, f i (a i, b i) = 1)
    {u : ι → ℝ} {k : ι} (hu : u k = 1) (i₀ j₀ : ι) :
    ((∀ i ≠ i₀, a k ∉ U i) ↔ i₀ = k) ∧
    ((∀ j ≠ j₀, b k ∉ V j) ↔ j₀ = k) ∧
    HasSum (fun i ↦ u i * f i (a k, b k)) 1 ∧
    (∑' i, u i * f i (a k, b k)) = 1 ∧
    ((∀ i ≠ i₀, a k ∉ U i) → (∀ j ≠ j₀, b k ∉ V j) →
      i₀ = j₀ ∧
      u i₀ * f i₀ (a k, b k) + u j₀ * f j₀ (a k, b k) = 2 ∧
      (∑' i, u i * f i (a k, b k)) ≠
        u i₀ * f i₀ (a k, b k) + u j₀ * f j₀ (a k, b k)) := by
  have hi_iff : (∀ i ≠ i₀, a k ∉ U i) ↔ i₀ = k :=
    ⟨fun h ↦ by by_contra hne; exact h k (Ne.symm hne) (ha k),
     fun h i hi ↦ by subst h; exact Set.disjoint_left.mp (hU (Ne.symm hi)) (ha i₀)⟩
  have hj_iff : (∀ j ≠ j₀, b k ∉ V j) ↔ j₀ = k :=
    ⟨fun h ↦ by by_contra hne; exact h k (Ne.symm hne) (hb k),
     fun h j hj ↦ by subst h; exact Set.disjoint_left.mp (hV (Ne.symm hj)) (hb j₀)⟩
  have hhasSum : HasSum (fun i ↦ u i * f i (a k, b k)) 1 := by
    have hsingle : ∀ i ≠ k, u i * f i (a k, b k) = 0 := fun i hi ↦ by
      have hnotU : a k ∉ U i := Set.disjoint_left.mp (hU (Ne.symm hi)) (ha k)
      rw [hf_supp i (a k, b k) (fun hmem ↦ hnotU hmem.1), mul_zero]
    have hval : u k * f k (a k, b k) = 1 := by rw [hu, hf_peak k, mul_one]
    exact hval ▸ hasSum_single k hsingle
  have htsum : (∑' i, u i * f i (a k, b k)) = 1 := hhasSum.tsum_eq
  refine ⟨hi_iff, hj_iff, hhasSum, htsum, fun hi₀ hj₀ ↦ ?_⟩
  have hi_eq : i₀ = k := hi_iff.mp hi₀
  have hj_eq : j₀ = k := hj_iff.mp hj₀
  have hdouble : u i₀ * f i₀ (a k, b k) + u j₀ * f j₀ (a k, b k) = 2 := by
    rw [hi_eq, hj_eq, hu, hf_peak k]; norm_num
  exact ⟨hi_eq.trans hj_eq.symm, hdouble, by rw [htsum, hdouble]; norm_num⟩

/-- Concrete realization on $X = Y = [0, 1]$ (`unitInterval`) with $\iota = \mathbb{N}$: there
exist pairwise disjoint nonempty open intervals $(U_n)_{n \in \mathbb{N}}$ and
$(V_n)_{n \in \mathbb{N}}$ in $[0, 1]$, points $a_n \in U_n$ and $b_n \in V_n$, continuous bump
functions $f_n \in C([0, 1] \times [0, 1], \mathbb{R})$ taking values in $[0, 1]$ with
$f_n(a_n, b_n) = 1$ and vanishing outside $U_n \times V_n$, and $u \in [0, 1]^{\mathbb{N}}$ such
that at every $c_n = (a_n, b_n)$ the exclusion indices coincide ($i_0 = j_0 = n$) and
$\sum_{i \in \mathbb{N}} u_i f_i(a_n, b_n) = 1 \ne 2 =
u_{i_0} f_{i_0}(a_n, b_n) + u_{j_0} f_{j_0}(a_n, b_n)$. -/
theorem exists_bump_family_tsum_ne_double_diag_unitInterval :
    ∃ (U V : ℕ → Set unitInterval) (a b : ℕ → unitInterval)
      (f : ℕ → C(unitInterval × unitInterval, ℝ)) (u : ℕ → unitInterval),
      (∀ n, IsOpen (U n) ∧ IsOpen (V n)) ∧
      Pairwise (Disjoint on U) ∧ Pairwise (Disjoint on V) ∧
      (∀ n, a n ∈ U n ∧ b n ∈ V n) ∧
      (∀ n p, f n p ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ n, f n (a n, b n) = 1) ∧
      (∀ n p, p ∉ U n ×ˢ V n → f n p = 0) ∧
      ∀ n i₀ j₀ : ℕ,
        (∀ i ≠ i₀, a n ∉ U i) → (∀ j ≠ j₀, b n ∉ V j) →
        i₀ = n ∧ j₀ = n ∧
        (∑' i, (u i : ℝ) * f i (a n, b n)) = 1 ∧
        (u i₀ : ℝ) * f i₀ (a n, b n) + (u j₀ : ℝ) * f j₀ (a n, b n) = 2 ∧
        (∑' i, (u i : ℝ) * f i (a n, b n)) ≠
          (u i₀ : ℝ) * f i₀ (a n, b n) + (u j₀ : ℝ) * f j₀ (a n, b n) := by
  let lo : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  let hi : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let mid : ℕ → ℝ := fun n ↦ (lo n + hi n) / 2
  let rad : ℕ → ℝ := fun n ↦ (hi n - lo n) / 2
  have hlo_lt_hi : ∀ n : ℕ, lo n < hi n := fun n ↦
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hrad_pos : ∀ n : ℕ, 0 < rad n := fun n ↦ half_pos (sub_pos.mpr (hlo_lt_hi n))
  let U : ℕ → Set unitInterval := fun n ↦ Subtype.val ⁻¹' Set.Ioo (lo n) (hi n)
  have hU_open : ∀ n, IsOpen (U n) := fun n ↦ isOpen_Ioo.preimage continuous_subtype_val
  have hU_disj : Pairwise (Disjoint on U) := by
    intro m n hmn
    refine Set.disjoint_left.mpr fun t htm htn ↦ ?_
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have h1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hhi_le : hi n ≤ lo m := one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith [htm.1, htn.2]
    · have h1 : (n : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hgt
      have hhi_le : hi m ≤ lo n := one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith [htn.1, htm.2]
  have hmid_mem : ∀ n : ℕ, mid n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by
    have hlo_nonneg : 0 ≤ lo n := by positivity
    have hhi_nonneg : 0 ≤ hi n := by positivity
    have hhi_le_one : hi n ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    have hlo_le_one : lo n ≤ 1 := (hlo_lt_hi n).le.trans hhi_le_one
    exact ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  let a : ℕ → unitInterval := fun n ↦ ⟨mid n, hmid_mem n⟩
  have ha_mem : ∀ n : ℕ, a n ∈ U n := fun n ↦
    ⟨by dsimp [U, a, mid]; linarith [hlo_lt_hi n], by dsimp [U, a, mid]; linarith [hlo_lt_hi n]⟩
  let tent : ℕ → C(unitInterval, ℝ) := fun n ↦
    ⟨fun t ↦ max 0 (1 - |(t : ℝ) - mid n| / rad n),
      continuous_const.max (continuous_const.sub
        (((continuous_subtype_val.sub continuous_const).abs).div_const (rad n)))⟩
  have htent_Icc : ∀ (n : ℕ) (t : unitInterval), tent n t ∈ Set.Icc (0 : ℝ) 1 := fun n t ↦
    ⟨le_max_left 0 _, max_le zero_le_one
      (by linarith [div_nonneg (abs_nonneg ((t : ℝ) - mid n)) (hrad_pos n).le])⟩
  have htent_mid : ∀ n : ℕ, tent n (a n) = 1 := fun n ↦ by
    change max (0 : ℝ) (1 - |mid n - mid n| / rad n) = 1; simp
  have htent_out : ∀ (n : ℕ) (t : unitInterval), t ∉ U n → tent n t = 0 := fun n t ht ↦ by
    change max (0 : ℝ) (1 - |(t : ℝ) - mid n| / rad n) = 0
    refine max_eq_left ?_
    have hrad_le : rad n ≤ |(t : ℝ) - mid n| := by
      rw [le_abs]
      by_contra! habs
      exact ht ⟨by dsimp [mid, rad] at habs; linarith [habs.2],
        by dsimp [mid, rad] at habs; linarith [habs.1]⟩
    linarith [(one_le_div (hrad_pos n)).mpr hrad_le]
  let f : ℕ → C(unitInterval × unitInterval, ℝ) := fun n ↦
    ⟨fun p ↦ tent n p.1 * tent n p.2,
      ((tent n).continuous.comp continuous_fst).mul ((tent n).continuous.comp continuous_snd)⟩
  have hf_Icc : ∀ (n : ℕ) (p : unitInterval × unitInterval), f n p ∈ Set.Icc (0 : ℝ) 1 :=
    fun n p ↦ by
      have h1 := htent_Icc n p.1; have h2 := htent_Icc n p.2
      exact ⟨mul_nonneg h1.1 h2.1,
        by change tent n p.1 * tent n p.2 ≤ 1; nlinarith [h1.1, h1.2, h2.1, h2.2]⟩
  have hf_peak : ∀ n : ℕ, f n (a n, a n) = 1 := fun n ↦ by
    change tent n (a n) * tent n (a n) = 1; rw [htent_mid n, mul_one]
  have hf_supp : ∀ (n : ℕ) (p : unitInterval × unitInterval), p ∉ U n ×ˢ U n → f n p = 0 :=
    fun n p hp ↦ by
      change tent n p.1 * tent n p.2 = 0
      by_cases hp1 : p.1 ∈ U n
      · rw [htent_out n p.2 (fun hp2 ↦ hp ⟨hp1, hp2⟩), mul_zero]
      · rw [htent_out n p.1 hp1, zero_mul]
  let u : ℕ → unitInterval := fun _ ↦ 1
  refine ⟨U, U, a, a, f, u, fun n ↦ ⟨hU_open n, hU_open n⟩, hU_disj, hU_disj,
    fun n ↦ ⟨ha_mem n, ha_mem n⟩, hf_Icc, hf_peak, hf_supp, fun n i₀ j₀ hi₀ hj₀ ↦ ?_⟩
  obtain ⟨hi_iff, hj_iff, -, htsum, hdiag⟩ := tsum_bump_ne_double_diag hU_disj hU_disj ha_mem
    ha_mem (f := fun k p ↦ f k p) hf_supp hf_peak (u := fun k ↦ (u k : ℝ)) (k := n) rfl i₀ j₀
  obtain ⟨hiej, hdouble, hne⟩ := hdiag hi₀ hj₀
  exact ⟨hi_iff.mp hi₀, hj_iff.mp hj₀, htsum, by simpa [hiej] using hdouble, hne⟩

/-- **Repaired cross-restriction bump sum (coincident-index case)**: if $c \in X \times Y$ avoids
$U_i$ in the first coordinate and $V_i$ in the second coordinate for every $i \ne i_0$, then on
the entire cross $\mathrm{cr}\{c\}$ the bump sum collapses to the single term
$u_{i_0} f_{i_0}(p)$. -/
theorem tsum_bump_eq_single_on_cross {ι X Y : Type*}
    {U : ι → Set X} {V : ι → Set Y} {f : ι → X × Y → ℝ}
    (hf_supp : ∀ i p, p ∉ U i ×ˢ V i → f i p = 0) {c : X × Y} {i₀ : ι}
    (hi₀ : ∀ i ≠ i₀, c.1 ∉ U i) (hj₀ : ∀ i ≠ i₀, c.2 ∉ V i)
    (u : ι → ℝ) {p : X × Y} (hp : p ∈ cross {c}) :
    HasSum (fun i ↦ u i * f i p) (u i₀ * f i₀ p) ∧
    (∑' i, u i * f i p) = u i₀ * f i₀ p := by
  have hsingle : ∀ i ≠ i₀, u i * f i p = 0 := fun i hi ↦ by
    have hnotUV : p ∉ U i ×ˢ V i := by
      rcases mem_cross_singleton_iff.mp hp with hp1 | hp2
      · exact fun hmem ↦ hi₀ i hi (hp1 ▸ hmem.1)
      · exact fun hmem ↦ hj₀ i hi (hp2 ▸ hmem.2)
    rw [hf_supp i p hnotUV, mul_zero]
  have hhasSum : HasSum (fun i ↦ u i * f i p) (u i₀ * f i₀ p) := hasSum_single i₀ hsingle
  exact ⟨hhasSum, hhasSum.tsum_eq⟩

/-- **Repaired cross-restriction bump sum (distinct-index case)**: if $i_0 \ne j_0$ and $c \in
X \times Y$ avoids $U_i$ for $i \ne i_0$ and $V_j$ for $j \ne j_0$, then on the cross
$\mathrm{cr}\{c\}$ the bump sum equals $u_{i_0} f_{i_0}(p) + u_{j_0} f_{j_0}(p)$. -/
theorem tsum_bump_eq_add_on_cross_of_ne {ι X Y : Type*}
    {U : ι → Set X} {V : ι → Set Y} {f : ι → X × Y → ℝ}
    (hf_supp : ∀ i p, p ∉ U i ×ˢ V i → f i p = 0) {c : X × Y} {i₀ j₀ : ι} (hij : i₀ ≠ j₀)
    (hi₀ : ∀ i ≠ i₀, c.1 ∉ U i) (hj₀ : ∀ j ≠ j₀, c.2 ∉ V j)
    (u : ι → ℝ) {p : X × Y} (hp : p ∈ cross {c}) :
    HasSum (fun i ↦ u i * f i p) (u i₀ * f i₀ p + u j₀ * f j₀ p) ∧
    (∑' i, u i * f i p) = u i₀ * f i₀ p + u j₀ * f j₀ p := by
  classical
  let S : Finset ι := {i₀, j₀}
  have hout : ∀ i ∉ S, u i * f i p = 0 := fun i hiS ↦ by
    have hii₀ : i ≠ i₀ := fun h ↦ hiS (by simp [S, h])
    have hij₀ : i ≠ j₀ := fun h ↦ hiS (by simp [S, h])
    have hnotUV : p ∉ U i ×ˢ V i := by
      rcases mem_cross_singleton_iff.mp hp with hp1 | hp2
      · exact fun hmem ↦ hi₀ i hii₀ (hp1 ▸ hmem.1)
      · exact fun hmem ↦ hj₀ i hij₀ (hp2 ▸ hmem.2)
    rw [hf_supp i p hnotUV, mul_zero]
  have hsumS : ∑ i ∈ S, u i * f i p = u i₀ * f i₀ p + u j₀ * f j₀ p := Finset.sum_pair hij
  have hhasSum : HasSum (fun i ↦ u i * f i p) (u i₀ * f i₀ p + u j₀ * f j₀ p) :=
    hsumS ▸ hasSum_sum_of_ne_finset_zero hout
  exact ⟨hhasSum, hhasSum.tsum_eq⟩

end BumpSumAndCellularityCounterexamples

end SeparatelyContinuousMap

end Papers.arxiv_2406_05705
