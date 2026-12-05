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

public import Papers.arxiv_2404_00078.ExtensionInvariant

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Theorem 4, Iterative Extension Process, and L-Surface Termination

Part 3 of Section 5 of `arXiv:2404.00078` (*Irreversible and dissipative systems*, J. Beck,
W. W. L. Chen, Y. Yang):

- **Theorem 4 and Case 1** (`thm4`, `thm4_case1`): a.e. characterization of `P.recurrentSet α` and
  `P.transientSet α` via `extInfSet P α` and `extStepSet P α`, plus slope-polygonality under
  finite stabilization.
- **3-square and L-surface finite termination** (`threeSquare_extension_finite`,
  `lSurface_extension_finite`): unconditional finite stabilization and slope-polygonality on every
  3-square connected dissipative origami and in particular on `Dynamics.lShapeRegion`.
- **Horizontal-seam sharpness witness** (`not_isSlopePolygonUnion_single_square`): whenever
  `P.origami.σb c₀ ≠ c₀` and `0 < α`, a single atomic square `{ p | p.1.1 = c₀ }` fails
  `IsSlopePolygonUnion`, certifying that horizontal boundary seams are genuinely forbidden.
-/

public section

namespace Papers.arxiv_2404_00078

open Set MeasureTheory Filter
open scoped ENNReal Topology

section Theorem4

private lemma volume_sdiff_interior_ordConnected {J : Set ℝ} (hJ : J.OrdConnected) :
    volume (J \ interior J) = 0 := by
  let L : Set ℝ := { x ∈ J | ∀ y ∈ J, x ≤ y }; let U : Set ℝ := { x ∈ J | ∀ y ∈ J, y ≤ x }
  have hL : L.Subsingleton := fun _ hx _ hy ↦ le_antisymm (hx.2 _ hy.1) (hy.2 _ hx.1)
  have hU : U.Subsingleton := fun _ hx _ hy ↦ le_antisymm (hy.2 _ hx.1) (hx.2 _ hy.1)
  refine measure_mono_null (fun x ⟨hxJ, hx_not⟩ ↦ ?_)
    (measure_union_null (hL.measure_zero volume) (hU.measure_zero volume))
  by_contra hnot; simp only [mem_union, L, U, mem_ofPred_eq, not_or, not_and, not_forall,
    not_le] at hnot
  obtain ⟨y₁, hy₁, h₁⟩ := hnot.1 hxJ; obtain ⟨y₂, hy₂, h₂⟩ := hnot.2 hxJ
  exact hx_not (mem_interior.mpr ⟨Ioo y₁ y₂, fun _ hz ↦ hJ.out hy₁ hy₂ ⟨hz.1.le, hz.2.le⟩,
    isOpen_Ioo, h₁, h₂⟩)

private lemma interior_ae_eq_of_isExactSlopePolygonUnion {Sq : Type*} [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq) (α : ℝ)
    {S : Set P.SystemDomain} (hS : P.IsExactSlopePolygonUnion α S) :
    interior S =ᵐ[P.phaseMeasure] S := by
  rcases (P.isExactSlopePolygonUnion_def α S).mp hS with ⟨m, c, Ix, Iy, hord, rfl⟩
  have hstrip (k : Fin m) : P.phaseMeasure
      (P.slopeStrip α (c k) (Ix k) (Iy k) \ interior (P.slopeStrip α (c k) (Ix k) (Iy k))) = 0 := by
    let Ix' := interior (Ix k) ∩ Ioo (0 : ℝ) 1
    let Iy' := interior (Iy k) ∩ Ioo (0 : ℝ) 1
    let U_k : Set P.SystemDomain := { p | p.1.2.1 ∈ Ix' ∧ p.1.2.2 ∈ Ioo (0 : ℝ) 1 ∧
      (origamiBackwardStep P.origami α p.1).1 = c k ∧
      (origamiBackwardStep P.origami α p.1).2 ∈ Iy' }
    have hU_sub : U_k ⊆ interior (P.slopeStrip α (c k) (Ix k) (Iy k)) := by
      refine interior_maximal (fun p ⟨hx, _, hc, hy⟩ ↦ ⟨interior_subset hx.1, hc,
        interior_subset hy.1⟩) (isOpen_systemDomain_iff.mpr fun p ⟨hx, hy01, hc, hy⟩ ↦ ?_)
      let u : ℝ := p.1.2.2 - α * p.1.2.1
      let z : ℤ := ⌊u⌋
      have hu_mem : u ∈ Ioo (z : ℝ) ((z : ℝ) + 1) ∩ (· - (z : ℝ)) ⁻¹' Iy' := by
        have hfr : Int.fract u ∈ Iy' := by simpa [origamiBackwardStep_def, u] using hy
        have hfr_eq : u - (z : ℝ) = Int.fract u := by rw [Int.fract]
        exact ⟨⟨by linarith [hfr.2.1], by linarith [hfr.2.2]⟩, by simpa [hfr_eq] using hfr⟩
      have hopen_u : IsOpen (Ioo (z : ℝ) ((z : ℝ) + 1) ∩ (· - (z : ℝ)) ⁻¹' Iy') :=
        isOpen_Ioo.inter ((isOpen_interior.inter isOpen_Ioo).preimage (continuous_sub_right _))
      obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp (isOpen_interior.inter isOpen_Ioo) _ hx
      obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.isOpen_iff.mp isOpen_Ioo _ hy01
      obtain ⟨r₃, hr₃, hr₃_sub⟩ := Metric.isOpen_iff.mp hopen_u _ hu_mem
      let r := min r₁ (min r₂ (r₃ / (1 + |α|)))
      refine ⟨r, lt_min hr₁ (lt_min hr₂ (div_pos hr₃ (by positivity))), fun q hq ↦ ?_⟩
      rcases hq with ⟨hqc, hdist⟩ | ⟨_, hy0, _⟩ | ⟨hx0, _⟩
      · have hx_lt : |q.1.2.1 - p.1.2.1| < r := lt_of_le_of_lt (le_max_left _ _) hdist
        have hy_lt : |q.1.2.2 - p.1.2.2| < r := lt_of_le_of_lt (le_max_right _ _) hdist
        have hqu : q.1.2.2 - α * q.1.2.1 ∈ Ioo (z : ℝ) ((z : ℝ) + 1) ∩ (· - (z : ℝ)) ⁻¹' Iy' := by
          refine hr₃_sub (Metric.mem_ball.mpr ?_)
          rw [Real.dist_eq, show (q.1.2.2 - α * q.1.2.1) - u =
              (q.1.2.2 - p.1.2.2) - α * (q.1.2.1 - p.1.2.1) by dsimp only [u]; ring]
          calc |(q.1.2.2 - p.1.2.2) - α * (q.1.2.1 - p.1.2.1)|
              ≤ |q.1.2.2 - p.1.2.2| + |α| * |q.1.2.1 - p.1.2.1| := by
                rw [← abs_mul]; exact abs_sub _ _
            _ < r + |α| * r := add_lt_add_of_lt_of_le hy_lt
                (mul_le_mul_of_nonneg_left hx_lt.le (abs_nonneg _))
            _ ≤ (1 + |α|) * (r₃ / (1 + |α|)) := by
                rw [show r + |α| * r = (1 + |α|) * r by ring]
                exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _))
                  (by positivity)
            _ = r₃ := mul_div_cancel₀ _ (by positivity)
        have hfl_q : ⌊q.1.2.2 - α * q.1.2.1⌋ = z :=
          Int.floor_eq_iff.mpr ⟨hqu.1.1.le, hqu.1.2⟩
        refine ⟨hr₁_sub (Metric.mem_ball.mpr (lt_of_lt_of_le hx_lt (min_le_left _ _))),
          hr₂_sub (Metric.mem_ball.mpr (lt_of_lt_of_le hy_lt ((min_le_right _ _).trans
            (min_le_left _ _)))), ?_, ?_⟩
        · rw [origamiBackwardStep_def, hfl_q, hqc]
          simpa [origamiBackwardStep_def, z, u] using hc
        · rw [origamiBackwardStep_def]; dsimp only; rw [Int.fract, hfl_q]; exact hqu.2
      · exact absurd hy0 hy01.1.ne'
      · exact absurd hx0 hx.2.1.ne'
    let Nx : Set ℝ := (Ix k \ interior (Ix k)) ∪ {0}
    let Ny : Set ℝ := (Iy k \ interior (Iy k)) ∪ {0}
    let Ny' : Set ℝ := Int.fract ⁻¹' Ny
    have hNy0 : volume Ny = 0 :=
      measure_union_null (volume_sdiff_interior_ordConnected (hord k).2) Real.volume_singleton
    have hNy'0 : volume Ny' = 0 := by
      refine measure_mono_null (fun t ht ↦ mem_iUnion.mpr ⟨⌊t⌋, ?_⟩)
        (measure_iUnion_null (s := fun z : ℤ ↦ (fun t : ℝ ↦ t + (-(z : ℝ))) ⁻¹' Ny)
          fun z ↦ by rw [measure_preimage_add_right, hNy0])
      simpa [Ny', mem_preimage, Int.fract, sub_eq_add_neg] using ht
    have hNy'm : MeasurableSet Ny' :=
      (((hord k).2.measurableSet.diff isOpen_interior.measurableSet).union
        (measurableSet_singleton 0)).preimage measurable_fract
    have hm_ny : MeasurableSet { xy : ℝ × ℝ | xy.2 - α * xy.1 ∈ Ny' } :=
      (measurable_snd.sub (measurable_const.mul measurable_fst)) hNy'm
    let BadXY : Set (ℝ × ℝ) :=
      (Nx ×ˢ univ) ∪ (univ ×ˢ {(0 : ℝ)}) ∪ { xy : ℝ × ℝ | xy.2 - α * xy.1 ∈ Ny' }
    have hBadXY0 : volume BadXY = 0 := by
      refine measure_union_null (measure_union_null ?_ ?_) ?_
      · rw [Measure.volume_eq_prod, Measure.prod_prod, measure_union_null
          (volume_sdiff_interior_ordConnected (hord k).1) Real.volume_singleton, zero_mul]
      · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
      · rw [Measure.volume_eq_prod, Measure.prod_apply hm_ny]
        refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun x ↦ ?_)
        change volume (Prod.mk x ⁻¹' { xy : ℝ × ℝ | xy.2 - α * xy.1 ∈ Ny' }) = 0
        rw [show Prod.mk x ⁻¹' { xy : ℝ × ℝ | xy.2 - α * xy.1 ∈ Ny' } =
            (fun y : ℝ ↦ y + (-α * x)) ⁻¹' Ny' from by ext y; simp [sub_eq_add_neg],
          measure_preimage_add_right volume (-α * x) Ny', hNy'0]
    have hBad0 : (Measure.count.prod volume)
        (⋃ n : ℕ, {(P.origami.σb ^ n) (c k)} ×ˢ BadXY) = 0 :=
      measure_iUnion_null fun n ↦ by
        rw [Measure.prod_prod, Measure.count_singleton, one_mul, hBadXY0]
    refine measure_mono_null (sdiff_subset_sdiff_right hU_sub) ?_
    rw [P.phaseMeasure_apply]; refine measure_mono_null ?_ hBad0
    rintro _ ⟨p, ⟨⟨hx, hc, hy⟩, hnot⟩, rfl⟩
    let n : ℕ := (-⌊p.1.2.2 - α * p.1.2.1⌋).toNat
    refine mem_iUnion.mpr ⟨n, ?_, ?_⟩
    · rw [← hc, origamiBackwardStep_def]; dsimp only
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]; rfl
    · have hp := DissipativeSystem.mem_systemDomain_iff.mp p.2
      by_cases hx_int : p.1.2.1 ∈ Ix'
      · by_cases hy0 : p.1.2.2 = 0
        · exact Or.inl (Or.inr ⟨trivial, hy0⟩)
        · refine Or.inr ?_
          change Int.fract (p.1.2.2 - α * p.1.2.1) ∈ Ny
          by_cases hfr0 : Int.fract (p.1.2.2 - α * p.1.2.1) = 0
          · exact Or.inr hfr0
          · refine Or.inl ⟨by simpa [origamiBackwardStep_def] using hy, fun hfr_int ↦ hnot
              ⟨hx_int, ⟨lt_of_le_of_ne hp.2.2.1 (Ne.symm hy0), hp.2.2.2⟩, hc, ?_⟩⟩
            rw [origamiBackwardStep_def]
            exact ⟨hfr_int, lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hfr0), Int.fract_lt_one _⟩
      · refine Or.inl (Or.inl ⟨?_, trivial⟩)
        by_cases hx0 : p.1.2.1 = 0
        · exact Or.inr hx0
        · exact Or.inl ⟨hx, fun hx' ↦ hx_int ⟨hx', lt_of_le_of_ne hp.1 (Ne.symm hx0), hp.2.1⟩⟩
  refine measure_symmDiff_eq_zero_iff.mp ?_
  rw [show symmDiff (interior (⋃ k, P.slopeStrip α (c k) (Ix k) (Iy k)))
      (⋃ k, P.slopeStrip α (c k) (Ix k) (Iy k)) =
      (⋃ k, P.slopeStrip α (c k) (Ix k) (Iy k)) \
        interior (⋃ k, P.slopeStrip α (c k) (Ix k) (Iy k)) from by
    ext x; simp only [mem_symmDiff, Set.mem_sdiff]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ (h1.2 (interior_subset h1.1)).elim) id, Or.inr⟩]
  refine measure_mono_null (fun p ⟨hpU, hnot⟩ ↦ ?_) (measure_iUnion_null hstrip)
  obtain ⟨k, hk⟩ := mem_iUnion.mp hpU
  exact mem_iUnion.mpr ⟨k, hk, fun hki ↦ hnot (interior_mono (subset_iUnion _ k) hki)⟩

private lemma dissipativeEdgeMap_eq_jump_of_edgeSetAB {Sq : Type*} (P : DissipativeSystem Sq)
    (α : ℝ) {r : Sq × ℝ} (hr : origamiEdgeMap P.origami α r ∈ edgeSetAB P) :
    P.dissipativeEdgeMap α r = (P.jumpTargetSquare, (origamiEdgeMap P.origami α r).2) := by
  by_cases hB : origamiEdgeMap P.origami α r ∈ edgeSetB P
  · exact dissipativeEdgeMap_eq_jump_of_mem P α hB
  · rw [dissipativeEdgeMap_eq_origamiEdgeMap_of_not_mem P α hB]
    exact Prod.ext (((mem_edgeSetAB_iff.mp hr).1).resolve_right fun hc ↦
      hB (mem_edgeSetB_iff.mpr ⟨hc, (mem_edgeSetAB_iff.mp hr).2⟩)) rfl

private lemma mem_extStepSet_of_mem_image_inducedAB {Sq : Type*} [Finite Sq]
    (P : DissipativeSystem Sq) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α)
    (hne : P.openBarrierSet.Nonempty) :
    ∀ k s : ℕ, k ≤ s + 1 → ∀ {q : Sq × ℝ},
      q ∈ ({P.jumpTargetSquare} ×ˢ extStepSet P α s) ∩ edgeSetAB P →
      (inducedAB P α q).2 ∈ extStepSet P α k
  | 0, _, _, _, hq => by
    rw [extStepSet_zero]
    exact (mem_edgeSetAB_iff.mp ((bijOn_inducedAB P hα0 hα hne).mapsTo hq.2)).2
  | k + 1, s, hks, q, hq => by
    refine mem_extStepSet_succ_iff.mpr
      ⟨mem_extStepSet_of_mem_image_inducedAB P hα0 hα hne k s (by omega) hq, ?_⟩
    have hAB := (bijOn_inducedAB P hα0 hα hne).mapsTo hq.2
    have hqk : q ∈ {P.jumpTargetSquare} ×ˢ extStepSet P α k :=
      ⟨hq.1.1, extStepSet_antitone P α (Nat.lt_succ_iff.mp hks) hq.1.2⟩
    rcases (mem_edgeSetAB_iff.mp hAB).1 with hc' | hc'
    · exact Or.inl ⟨q, hqk, Prod.ext hc' rfl⟩
    · exact Or.inr ⟨q, hqk, Prod.ext hc' rfl⟩

private lemma dissipativeEdgeMap_mem_sky_of_ge {Sq : Type*} [Finite Sq] (P : DissipativeSystem Sq)
    {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (i m : ℕ) {r₀ : Sq × ℝ}, r₀.2 ∈ Ico 0 1 →
      (i + 1) * N₀ ≤ m →
      ∃ q ∈ ({P.jumpTargetSquare} ×ˢ extStepSet P α i) ∩ edgeSetAB P,
        ∃ j < firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q,
          (P.dissipativeEdgeMap α)^[m] r₀ = (origamiEdgeMap P.origami α)^[j] q := by
  obtain ⟨N₀, hN₀, hfwd, _⟩ := exists_uniform_return_bound_edgeSetAB P hα0 hα hne
  let InSky (s : ℕ) (r : Sq × ℝ) : Prop :=
    ∃ q ∈ ({P.jumpTargetSquare} ×ˢ extStepSet P α s) ∩ edgeSetAB P,
      ∃ j < firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q,
        r = (origamiEdgeMap P.origami α)^[j] q
  have hpre {q : Sq × ℝ} (hqAB : q ∈ edgeSetAB P) {j d : ℕ}
      (hlt : j + d < firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q) :
      (P.dissipativeEdgeMap α)^[d] ((origamiEdgeMap P.origami α)^[j] q) =
        (origamiEdgeMap P.origami α)^[j + d] q := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      have hnotB : origamiEdgeMap P.origami α ((origamiEdgeMap P.origami α)^[j + d] q) ∉
          edgeSetB P := fun hB ↦
        (mem_returnLevelSet_iff.mp (mem_returnLevelSet_firstReturnTime hqAB
          ⟨_, (hfwd q (edgeSetAB_subset_Ico P hqAB).2).1,
             (hfwd q (edgeSetAB_subset_Ico P hqAB).2).2.2⟩)).2.2.2 (j + d + 1) (Nat.succ_pos _)
          (by omega) (by rw [Function.iterate_succ_apply']; exact edgeSetB_subset_edgeSetAB P hB)
      rw [dissipativeEdgeMap_eq_origamiEdgeMap_of_not_mem P α hnotB,
        ← Function.iterate_succ_apply' (origamiEdgeMap P.origami α), Nat.succ_eq_add_one,
        Nat.add_assoc]
  have hjump (s : ℕ) {q : Sq × ℝ}
      (hq : q ∈ ({P.jumpTargetSquare} ×ˢ extStepSet P α s) ∩ edgeSetAB P) {j : ℕ}
      (hj : j < firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q) :
      (P.dissipativeEdgeMap α)^[firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q - j]
          ((origamiEdgeMap P.origami α)^[j] q) ∈
        ({P.jumpTargetSquare} ×ˢ extStepSet P α (s + 1)) ∩ edgeSetAB P := by
    let n := firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q; let d := n - j
    rw [show firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q - j = (d - 1) + 1 from
      (Nat.sub_add_cancel (by omega : 1 ≤ d)).symm, Function.iterate_succ_apply',
      hpre hq.2 (by omega)]
    have hhit : origamiEdgeMap P.origami α ((origamiEdgeMap P.origami α)^[j + (d - 1)] q) =
        inducedAB P α q := by
      rw [← Function.iterate_succ_apply' (origamiEdgeMap P.origami α) (j + (d - 1)) q,
        show (j + (d - 1)).succ = n by omega, inducedAB_def]
    have hAB : inducedAB P α q ∈ edgeSetAB P := (bijOn_inducedAB P hα0 hα hne).mapsTo hq.2
    rw [dissipativeEdgeMap_eq_jump_of_edgeSetAB P α (hhit ▸ hAB), hhit]
    exact ⟨⟨rfl, mem_extStepSet_of_mem_image_inducedAB P hα0 hα hne (s + 1) s le_rfl hq⟩,
      edgeSetA_subset_edgeSetAB P (mem_edgeSetA_iff.mpr ⟨rfl, (mem_edgeSetAB_iff.mp hAB).2⟩)⟩
  have hkeep (s d : ℕ) {r : Sq × ℝ} (hr : InSky s r) :
      InSky s ((P.dissipativeEdgeMap α)^[d] r) := by
    induction d generalizing r s with
    | zero => simpa using hr
    | succ d ih =>
      obtain ⟨q, hq, j, hj, rfl⟩ := hr
      by_cases hlt : j + 1 < firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q
      · rw [Function.iterate_succ_apply, show P.dissipativeEdgeMap α
            ((origamiEdgeMap P.origami α)^[j] q) = (origamiEdgeMap P.origami α)^[j + 1] q from
          hpre hq.2 (d := 1) hlt]
        exact ih s ⟨q, hq, j + 1, hlt, rfl⟩
      · have hjn : firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q - j = 1 := by omega
        have hq' := hjn ▸ hjump s hq hj; rw [Function.iterate_one] at hq'
        rw [Function.iterate_succ_apply]
        exact ih s ⟨_, ⟨⟨hq'.1.1, extStepSet_succ_subset P α s hq'.1.2⟩, hq'.2⟩, 0,
          (hfwd _ (edgeSetAB_subset_Ico P hq'.2).2).1, rfl⟩
  have hstepN (s : ℕ) {r : Sq × ℝ} (hr : InSky s r) :
      InSky (s + 1) ((P.dissipativeEdgeMap α)^[N₀] r) := by
    obtain ⟨q, hq, j, hj, rfl⟩ := hr
    have hn_le := (hfwd q (edgeSetAB_subset_Ico P hq.2).2).2.1
    let d := firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q - j
    rw [show N₀ = (N₀ - d) + d by omega, Function.iterate_add_apply]
    have hq' := hjump s hq hj
    exact hkeep (s + 1) (N₀ - d) ⟨_, hq', 0, (hfwd _ (edgeSetAB_subset_Ico P hq'.2).2).1, rfl⟩
  refine ⟨N₀, hN₀, fun i m r₀ hr₀ hm ↦ ?_⟩
  have hbase : InSky 0 ((P.dissipativeEdgeMap α)^[N₀] r₀) := by
    let n₁ := firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) r₀
    have hret := hfwd r₀ hr₀
    obtain ⟨m₁, hm₁⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n₁ ≠ 0)
    have hstep : ∀ t ≤ m₁,
        (P.dissipativeEdgeMap α)^[t] r₀ = (origamiEdgeMap P.origami α)^[t] r₀ := by
      intro t ht; induction t with
      | zero => rfl
      | succ t ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
        refine dissipativeEdgeMap_eq_origamiEdgeMap_of_not_mem P α fun hB ↦ by
          rw [← Function.iterate_succ_apply' (origamiEdgeMap P.origami α) t r₀] at hB
          have hle : n₁ ≤ t + 1 := Nat.sInf_le ⟨Nat.succ_pos _, edgeSetB_subset_edgeSetAB P hB⟩
          omega
    have hr_hit : (P.dissipativeEdgeMap α)^[n₁] r₀ =
        (P.jumpTargetSquare, ((origamiEdgeMap P.origami α)^[n₁] r₀).2) := by
      rw [hm₁, Function.iterate_succ_apply', hstep m₁ le_rfl,
        dissipativeEdgeMap_eq_jump_of_edgeSetAB P α
          (by rw [← Function.iterate_succ_apply' (origamiEdgeMap P.origami α) m₁ r₀, ← hm₁]
              exact hret.2.2),
        ← Function.iterate_succ_apply' (origamiEdgeMap P.origami α) m₁ r₀, ← hm₁]
    let q₀ : Sq × ℝ :=
      (P.jumpTargetSquare, ((origamiEdgeMap P.origami α)^[n₁] r₀).2)
    have hq₀ : q₀ ∈ ({P.jumpTargetSquare} ×ˢ extStepSet P α 0) ∩ edgeSetAB P :=
      ⟨⟨rfl, extStepSet_zero P α ▸ (mem_edgeSetAB_iff.mp hret.2.2).2⟩,
       edgeSetA_subset_edgeSetAB P (mem_edgeSetA_iff.mpr ⟨rfl, (mem_edgeSetAB_iff.mp hret.2.2).2⟩)⟩
    rw [show N₀ = (N₀ - n₁) + n₁ by omega, Function.iterate_add_apply, hr_hit]
    exact hkeep 0 (N₀ - n₁) ⟨q₀, hq₀, 0, (hfwd q₀ (edgeSetAB_subset_Ico P hq₀.2).2).1, rfl⟩
  have hind (s : ℕ) : InSky s ((P.dissipativeEdgeMap α)^[(s + 1) * N₀] r₀) := by
    induction s with
    | zero => simpa using hbase
    | succ s ih =>
      rw [show (s + 1 + 1) * N₀ = N₀ + (s + 1) * N₀ by rw [add_mul, one_mul, add_comm],
        Function.iterate_add_apply]; exact hstepN s ih
  rw [show m = (m - (i + 1) * N₀) + (i + 1) * N₀ by omega, Function.iterate_add_apply]
  exact hkeep i (m - (i + 1) * N₀) (hind i)

private lemma dissipativeFlowDom_mem_firstReturnStrip_extStepSet {Sq : Type*} [Finite Sq]
    (P : DissipativeSystem Sq) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α)
    (hne : P.openBarrierSet.Nonempty) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (i : ℕ) (p : P.SystemDomain) {t : ℝ} (ht : 0 ≤ t),
      ((i + 1 : ℕ) * N₀ + 1 : ℝ) * √(1 + α ^ 2) < t →
      P.dissipativeFlowDom α t ht p ∈
        firstReturnStrip P α ({P.jumpTargetSquare} ×ˢ extStepSet P α i) := by
  obtain ⟨N₀, hN₀, hsky⟩ := dissipativeEdgeMap_mem_sky_of_ge P hα0 hα hne
  refine ⟨N₀, hN₀, fun i p t ht ht_gt ↦ ?_⟩
  have hden : 0 < √(1 + α ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h_gt : ((i + 1 : ℕ) * N₀ + 1 : ℝ) < t / √(1 + α ^ 2) := (lt_div_iff₀ hden).mpr ht_gt
  have hp0 : 0 ≤ p.1.2.1 := (DissipativeSystem.mem_systemDomain_iff.mp p.2).1
  have hfl0 : 0 ≤ ⌊p.1.2.1 + t / √(1 + α ^ 2)⌋ :=
    Int.floor_nonneg.mpr (add_nonneg hp0 (div_nonneg ht hden.le))
  have hfl : (((i + 1) * N₀ : ℕ) : ℤ) ≤ ⌊p.1.2.1 + t / √(1 + α ^ 2)⌋ :=
    Int.le_floor.mpr (by push_cast at h_gt ⊢; linarith)
  have hm_ge : (i + 1) * N₀ ≤ ⌊p.1.2.1 + t / √(1 + α ^ 2)⌋.toNat := by
    have hto : (⌊p.1.2.1 + t / √(1 + α ^ 2)⌋.toNat : ℤ) = ⌊p.1.2.1 + t / √(1 + α ^ 2)⌋ :=
      Int.toNat_of_nonneg hfl0
    omega
  have hr₀ : (flowCoord P α p).1.2 ∈ Ico 0 1 := by
    rw [flowCoord_def, origamiBackwardStep_def]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  obtain ⟨q, hq, j, hj, hback⟩ := hsky i _ hr₀ hm_ge
  rw [mem_firstReturnStrip_iff_backward hα0.le]
  refine ⟨q, hq, j, hj, ?_⟩
  have hfc := congrArg Prod.fst (flowCoord_dissipativeFlowDom P hα0.le ht p)
  rw [flowCoord_def] at hfc; exact hfc.trans hback

private lemma firstReturnStrip_mono {Sq : Type*} {P : DissipativeSystem Sq} {α : ℝ}
    {E₁ E₂ : Set (Sq × ℝ)} (h : E₁ ⊆ E₂) :
    firstReturnStrip P α E₁ ⊆ firstReturnStrip P α E₂ := by
  intro _ hp; rw [mem_firstReturnStrip_iff] at hp ⊢
  obtain ⟨q, hq, hh⟩ := hp; exact ⟨q, ⟨h hq.1, hq.2⟩, hh⟩

private lemma phaseMeasure_symmDiff_firstReturnStrip_eq_zero {Sq : Type*} [Finite Sq]
    [MeasurableSpace Sq] [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq) {α : ℝ}
    (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty)
    {S₁ S₂ : Set ℝ} (hsub : S₁ ⊆ S₂) (hS₂ : S₂ ⊆ P.barrierSet)
    (hS₁m : MeasurableSet S₁) (hS₂m : MeasurableSet S₂) (h0 : volume (S₂ \ S₁) = 0) :
    firstReturnStrip P α ({P.jumpTargetSquare} ×ˢ S₁) =ᵐ[P.phaseMeasure]
      firstReturnStrip P α ({P.jumpTargetSquare} ×ˢ S₂) := by
  refine measure_symmDiff_eq_zero_iff.mp ?_
  have hsub_s : symmDiff (firstReturnStrip P α ({P.jumpTargetSquare} ×ˢ S₁))
      (firstReturnStrip P α ({P.jumpTargetSquare} ×ˢ S₂)) ⊆
      firstReturnStrip P α ({P.jumpTargetSquare} ×ˢ (S₂ \ S₁)) := by
    rintro p (⟨hp1, hp2⟩ | ⟨hp1, hp2⟩)
    · exact absurd (firstReturnStrip_mono (Set.prod_mono Subset.rfl hsub) hp1) hp2
    · rw [mem_firstReturnStrip_iff] at hp1 ⊢
      obtain ⟨q, ⟨⟨hc, hq2⟩, hqAB⟩, h, hh0, hlt, heq⟩ := hp1
      exact ⟨q, ⟨⟨hc, hq2, fun hq1 ↦ hp2 (mem_firstReturnStrip_iff.mpr
        ⟨q, ⟨⟨hc, hq1⟩, hqAB⟩, h, hh0, hlt, heq⟩)⟩, hqAB⟩, h, hh0, hlt, heq⟩
  refine measure_mono_null hsub_s ?_
  obtain ⟨M₀, _, hfwd, _⟩ := exists_uniform_return_bound_edgeSetAB P hα0 hα hne
  have hEm : MeasurableSet ({P.jumpTargetSquare} ×ˢ (S₂ \ S₁)) :=
    (measurableSet_singleton _).prod (hS₂m.diff hS₁m)
  have hEsub : {P.jumpTargetSquare} ×ˢ (S₂ \ S₁) ⊆ edgeSetAB P :=
    fun ⟨_, _⟩ ⟨hc, hy, _⟩ ↦ edgeSetA_subset_edgeSetAB P (mem_edgeSetA_iff.mpr ⟨hc, hS₂ hy⟩)
  rw [phaseMeasure_firstReturnStrip_eq_lintegral P hα0 hα hne hEm hEsub]
  have hE0 : (Measure.count.prod volume) ({P.jumpTargetSquare} ×ˢ (S₂ \ S₁)) = 0 := by
    rw [count_prod_singleton_prod P, h0]
  exact le_antisymm ((setLIntegral_mono' hEm fun q hq ↦
    Nat.cast_le.mpr (hfwd q (edgeSetAB_subset_Ico P (hEsub hq)).2).2.1).trans
    (by rw [setLIntegral_const, hE0, mul_zero])) bot_le

/-- **Theorem 4**: a.e. characterization of `P.recurrentSet α` and `P.transientSet α` via
`extInfSet P α` and `extStepSet P α`, plus slope-polygonality under finite stabilization. -/
theorem thm4 {Sq : Type*} [Finite Sq] [MeasurableSpace Sq] [MeasurableSingletonClass Sq]
    (P : DissipativeSystem Sq) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α)
    (hne : P.openBarrierSet.Nonempty) :
    (P.recurrentSet α =ᵐ[P.phaseMeasure]
      firstReturnStrip P α ({P.jumpTargetSquare} ×ˢ extInfSet P α)) ∧
    (P.transientSet α =ᵐ[P.phaseMeasure]
      firstReturnStrip P α (edgeSetB P) ∪
        ⋃ i : ℕ, firstReturnStrip P α ({P.jumpTargetSquare} ×ˢ
          (extStepSet P α i \ extStepSet P α (i + 1)))) ∧
    ((∃ N : ℕ, extStepSet P α N =ᵐ[volume] extStepSet P α (N + 1)) →
      P.IsSlopePolygonUnion α (P.recurrentSet α) ∧
      P.IsSlopePolygonUnion α (P.transientSet α)) := by
  let S_rec := infStrip P α
  let S_tr := firstReturnStrip P α (edgeSetB P) ∪
    ⋃ i : ℕ, firstReturnStrip P α ({P.jumpTargetSquare} ×ˢ
      (extStepSet P α i \ extStepSet P α (i + 1)))
  have hrec_sub : P.phaseMeasure (S_rec \ P.recurrentSet α) = 0 := by
    have hae := ae_mem_recurrentSet_of_flow_invariant_measurePreserving P hα0.le
      (measurableSet_infStrip P hα0 hα hne)
      (fun t ht ↦ measurePreserving_dissipativeFlowDom_infStrip P hα0 hα hne ht)
    rw [ae_restrict_iff' (measurableSet_infStrip P hα0 hα hne), ae_iff] at hae
    exact measure_mono_null (fun p ⟨h1, h2⟩ ↦ fun h ↦ h2 (h h1)) hae
  obtain ⟨N₀, _, hflow⟩ := dissipativeFlowDom_mem_firstReturnStrip_extStepSet P hα0 hα hne
  have hUi_sub (i : ℕ) :
      P.phaseMeasure ((firstReturnStrip P α ({P.jumpTargetSquare} ×ˢ extStepSet P α i))ᶜ \
        P.transientSet α) = 0 := by
    let U_i := (firstReturnStrip P α ({P.jumpTargetSquare} ×ˢ extStepSet P α i))ᶜ
    have hU_poly : P.IsExactSlopePolygonUnion α U_i :=
      (firstReturnStrip_isExactSlopePolygonUnion P hα0 hα hne
        (HasFiniteIntervalUnionFibers.singleton_prod P.jumpTargetSquare
          (extStepSet_isFiniteIntervalUnion P hα0 hα hne i))).compl
    have hint_sub : interior U_i ⊆ P.transientSet α := fun p hp ↦ by
      rw [DissipativeSystem.mem_transientSet_iff, DissipativeSystem.isWanderingPoint_def]
      exact ⟨interior U_i, isOpen_interior, hp, ((i + 1 : ℕ) * N₀ + 1 : ℝ) * √(1 + α ^ 2),
        by positivity, fun t ht hgt ↦ disjoint_right.mpr fun _ ⟨q, _, hq⟩ hmem ↦
          (interior_subset hmem) (hq ▸ hflow i q ht hgt)⟩
    refine measure_mono_null (sdiff_subset_sdiff_right hint_sub) ?_
    rw [show U_i \ interior U_i = symmDiff (interior U_i) U_i from by
      ext p; simp only [mem_symmDiff, Set.mem_sdiff]
      exact ⟨fun h ↦ Or.inr h, fun h ↦ h.elim (fun h1 ↦ (h1.2 (interior_subset h1.1)).elim) id⟩]
    exact measure_symmDiff_eq_zero_iff.mpr (interior_ae_eq_of_isExactSlopePolygonUnion P α hU_poly)
  have htr_sub : P.phaseMeasure (S_tr \ P.transientSet α) = 0 := by
    have hsub : S_tr ⊆ ⋃ i : ℕ,
        (firstReturnStrip P α ({P.jumpTargetSquare} ×ˢ extStepSet P α i))ᶜ := by
      rintro p (hpB | hpU)
      · refine mem_iUnion.mpr ⟨0, fun hA ↦ disjoint_left.mp
          (disjoint_firstReturnStrip P hα0.le (disjoint_edgeSetA_edgeSetB P)) ?_ hpB⟩
        exact firstReturnStrip_mono (by rw [edgeSetA_def, extStepSet_zero]) hA
      · obtain ⟨i, hpi⟩ := mem_iUnion.mp hpU
        exact mem_iUnion.mpr ⟨i + 1, fun hAi ↦ disjoint_left.mp
          (disjoint_firstReturnStrip P hα0.le (disjoint_left.mpr fun q hq1 hq2 ↦ by
            simp only [mem_prod, mem_singleton_iff, Set.mem_sdiff] at hq1 hq2
            exact hq1.2.2 hq2.2)) hpi hAi⟩
    refine measure_mono_null (fun p ⟨hpS, hpW⟩ ↦ ?_) (measure_iUnion_null hUi_sub)
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hsub hpS); exact mem_iUnion.mpr ⟨i, hi, hpW⟩
  have huniv : S_rec ∪ S_tr =ᵐ[P.phaseMeasure] univ := by
    have hA_eq : edgeSetA P = ({P.jumpTargetSquare} ×ˢ extInfSet P α) ∪
        ⋃ i : ℕ, {P.jumpTargetSquare} ×ˢ (extStepSet P α i \ extStepSet P α (i + 1)) := by
      ext ⟨c, y⟩; simp only [edgeSetA_def, mem_prod, mem_singleton_iff, mem_union, mem_iUnion,
        Set.mem_sdiff, mem_extInfSet_iff]
      constructor
      · rintro ⟨rfl, hy⟩
        by_cases hinf : ∀ i, y ∈ extStepSet P α i
        · exact Or.inl ⟨rfl, hinf⟩
        · push Not at hinf; obtain ⟨k₀, hk₀⟩ := hinf
          let k := sInf { i : ℕ | y ∉ extStepSet P α i }
          have hk_not : y ∉ extStepSet P α k :=
            Nat.sInf_mem (⟨k₀, hk₀⟩ : { i : ℕ | y ∉ extStepSet P α i }.Nonempty)
          have hk0 : k ≠ 0 := fun h0 ↦ hk_not (by rwa [h0, extStepSet_zero])
          obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hk0
          have hk_eq : k = i + 1 := hi
          have hk_lt : i < k := by rw [hk_eq]; exact Nat.lt_succ_self i
          have hmem : y ∈ extStepSet P α i := not_not.mp fun hi' ↦
            Nat.lt_irrefl k ((Nat.sInf_le (s := { j : ℕ | y ∉ extStepSet P α j }) hi').trans_lt
              hk_lt)
          exact Or.inr ⟨i, rfl, hmem, by rwa [← hk_eq]⟩
      · rintro (⟨rfl, hy⟩ | ⟨i, rfl, hy, _⟩)
        exacts [⟨rfl, extStepSet_zero P α ▸ hy 0⟩, ⟨rfl, extStepSet_subset_barrierSet P α i hy⟩]
    rw [show S_rec ∪ S_tr =
        firstReturnStrip P α (edgeSetA P) ∪ firstReturnStrip P α (edgeSetB P) from by
      rw [hA_eq, firstReturnStrip_union, firstReturnStrip_iUnion]
      dsimp only [S_rec, S_tr]; rw [infStrip_def, infEdgeA_def]
      rw [union_comm (firstReturnStrip P α (edgeSetB P)), ← union_assoc]]
    exact firstReturnStrip_edgeSetA_union_edgeSetB_ae_eq_univ P hα0 hα hne
  have hbad0 : P.phaseMeasure
      ((univ \ (S_rec ∪ S_tr)) ∪ (S_rec \ P.recurrentSet α) ∪ (S_tr \ P.transientSet α)) = 0 :=
    measure_union_null (measure_union_null (by
      rw [← compl_eq_univ_sdiff]; exact ae_eq_univ.mp huniv) hrec_sub) htr_sub
  have hrec_ae : P.recurrentSet α =ᵐ[P.phaseMeasure] S_rec :=
    measure_symmDiff_eq_zero_iff.mp (measure_mono_null (fun p hp ↦ by
      rcases hp with ⟨hpR, hpS⟩ | ⟨hpS, hpR⟩
      · by_cases hpT : p ∈ S_tr
        · exact Or.inr ⟨hpT, fun hpW ↦ hpR hpW⟩
        · exact Or.inl (Or.inl ⟨trivial, fun h ↦ h.elim hpS hpT⟩)
      · exact Or.inl (Or.inr ⟨hpS, hpR⟩)) hbad0)
  have htr_ae : P.transientSet α =ᵐ[P.phaseMeasure] S_tr :=
    measure_symmDiff_eq_zero_iff.mp (measure_mono_null (fun p hp ↦ by
      rcases hp with ⟨hpW, hpT⟩ | ⟨hpT, hpW⟩
      · by_cases hpS : p ∈ S_rec
        · exact Or.inl (Or.inr ⟨hpS, fun hpR ↦ hpR hpW⟩)
        · exact Or.inl (Or.inl ⟨trivial, fun h ↦ h.elim hpS hpT⟩)
      · exact Or.inr ⟨hpT, hpW⟩) hbad0)
  dsimp only [S_rec] at hrec_ae; rw [infStrip_def, infEdgeA_def] at hrec_ae
  refine ⟨hrec_ae, htr_ae, fun ⟨N, hN⟩ ↦ ?_⟩
  have hinf_N := (extInfSet_ae_eq_of_step_ae_eq P hα0 hα hne N hN).2
  have hstrip_ae : firstReturnStrip P α ({P.jumpTargetSquare} ×ˢ extInfSet P α) =ᵐ[P.phaseMeasure]
      firstReturnStrip P α ({P.jumpTargetSquare} ×ˢ extStepSet P α N) :=
    phaseMeasure_symmDiff_firstReturnStrip_eq_zero P hα0 hα hne (extInfSet_subset_extStepSet P α N)
      (extStepSet_subset_barrierSet P α N) (measurableSet_extInfSet P hα0 hα hne)
      (extStepSet_isFiniteIntervalUnion P hα0 hα hne N).measurableSet
      (volume_diff_eq_zero_of_subset_ae_eq (extInfSet_subset_extStepSet P α N) hinf_N)
  have hpoly_rec : P.IsSlopePolygonUnion α (P.recurrentSet α) :=
    (firstReturnStrip_isSlopePolygonUnion P hα0 hα hne
      (HasFiniteIntervalUnionFibers.singleton_prod P.jumpTargetSquare
        (extStepSet_isFiniteIntervalUnion P hα0 hα hne N))).congr_ae
      (hstrip_ae.symm.trans hrec_ae.symm)
  refine ⟨hpoly_rec, ?_⟩
  rw [← compl_compl (P.transientSet α), ← DissipativeSystem.recurrentSet_def]
  exact hpoly_rec.compl

theorem thm4_case1 {Sq : Type*} [Finite Sq] [MeasurableSpace Sq] [MeasurableSingletonClass Sq]
    (P : DissipativeSystem Sq) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α)
    (hne : P.openBarrierSet.Nonempty)
    (hbal : volume (yCoord ((inducedAB P α) '' edgeSetA P ∩ edgeSetA P) ∩
      yCoord ((inducedAB P α) '' edgeSetA P ∩ edgeSetB P)) = 0) :
    P.recurrentSet α =ᵐ[P.phaseMeasure] firstReturnStrip P α (edgeSetA P) ∧
    P.transientSet α =ᵐ[P.phaseMeasure] firstReturnStrip P α (edgeSetB P) ∧
    P.IsSlopePolygonUnion α (P.recurrentSet α) ∧
    P.IsSlopePolygonUnion α (P.transientSet α) := by
  obtain ⟨hstep, hinf⟩ := case1_extStepSet_ae_eq P hα0 hα hne hbal
  obtain ⟨hrec, _, hfin⟩ := thm4 P hα0 hα hne
  have hpoly := hfin ⟨0, (hstep 0).trans (hstep 1).symm⟩
  have hA1 : P.recurrentSet α =ᵐ[P.phaseMeasure] firstReturnStrip P α (edgeSetA P) := by
    refine hrec.trans ?_; rw [edgeSetA_def]
    exact phaseMeasure_symmDiff_firstReturnStrip_eq_zero P hα0 hα hne
      (extInfSet_subset_barrierSet P α) Subset.rfl (measurableSet_extInfSet P hα0 hα hne)
      P.barrierFiniteUnion.measurableSet
      (volume_diff_eq_zero_of_subset_ae_eq (extInfSet_subset_barrierSet P α) hinf)
  have hB1 : P.transientSet α =ᵐ[P.phaseMeasure] firstReturnStrip P α (edgeSetB P) := by
    have htot := firstReturnStrip_edgeSetA_union_edgeSetB_ae_eq_univ P hα0 hα hne
    have hdisj := disjoint_firstReturnStrip P hα0.le (disjoint_edgeSetA_edgeSetB P)
    filter_upwards [hA1, htot] with p hpA hpU
    by_cases hpW : p ∈ P.transientSet α
    · have hp_notA : p ∉ firstReturnStrip P α (edgeSetA P) := fun h ↦
        (DissipativeSystem.mem_recurrentSet_iff.mp (hpA.mpr h)) hpW
      exact ⟨fun _ ↦ ((mem_union _ _ _).mp (hpU.mpr (mem_univ p))).resolve_left hp_notA,
        fun _ ↦ hpW⟩
    · exact ⟨fun h ↦ absurd h hpW, fun hpB ↦
        absurd (disjoint_left.mp hdisj
          (hpA.mp (DissipativeSystem.mem_recurrentSet_iff.mpr hpW)) hpB) id⟩
  exact ⟨hA1, hB1, hpoly⟩

end Theorem4

section LSurfaceTermination

private lemma ae_eq_of_setLIntegral_nat {μ : Measure ℝ} {f g : ℝ → ℕ}
    (hf : Measurable f) (hg : Measurable g) (hfin : ∫⁻ y, (f y : ℝ≥0∞) ∂μ ≠ ∞)
    (heq : ∀ E : Set ℝ, MeasurableSet E →
      ∫⁻ y in E, (f y : ℝ≥0∞) ∂μ = ∫⁻ y in E, (g y : ℝ≥0∞) ∂μ) : f =ᵐ[μ] g := by
  have hle (u v : ℝ → ℕ) (hu : Measurable u) (hv : Measurable v)
      (hufin : ∫⁻ y, (u y : ℝ≥0∞) ∂μ ≠ ∞)
      (huv : ∀ E, MeasurableSet E →
        ∫⁻ y in E, (u y : ℝ≥0∞) ∂μ = ∫⁻ y in E, (v y : ℝ≥0∞) ∂μ) : μ { y | u y < v y } = 0 := by
    let E := { y | u y < v y }; have hEm : MeasurableSet E := measurableSet_lt hu hv
    have hhu : Measurable fun y ↦ (u y : ℝ≥0∞) := (measurable_of_countable _).comp hu
    have hhv : Measurable fun y ↦ (v y : ℝ≥0∞) := (measurable_of_countable _).comp hv
    have h1 : ∫⁻ y in E, ((u y : ℝ≥0∞) + 1) ∂μ ≤ ∫⁻ y in E, (v y : ℝ≥0∞) ∂μ :=
      setLIntegral_mono hhv fun y hy ↦ by exact_mod_cast (hy : u y + 1 ≤ v y)
    rw [lintegral_add_left hhu (fun _ ↦ 1), setLIntegral_const, one_mul, ← huv E hEm] at h1
    conv_rhs at h1 => rw [← add_zero (∫⁻ y in E, (u y : ℝ≥0∞) ∂μ)]
    change μ E = 0
    exact le_antisymm ((ENNReal.add_le_add_iff_left
      (((setLIntegral_le_lintegral E fun x ↦ (u x : ℝ≥0∞)).trans_lt hufin.lt_top).ne)).mp h1) bot_le
  have hgfin : ∫⁻ y, (g y : ℝ≥0∞) ∂μ ≠ ∞ := by
    rwa [← setLIntegral_univ (μ := μ), ← heq univ MeasurableSet.univ, setLIntegral_univ]
  change ∀ᵐ y ∂μ, f y = g y; rw [ae_iff]
  exact measure_mono_null (fun y hy ↦ lt_or_gt_of_ne hy)
    (measure_union_null (hle f g hf hg hfin heq) (hle g f hg hf hgfin fun E hE ↦ (heq E hE).symm))

private lemma infStrip_phaseMeasure_nat {Sq : Type*} [Finite Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) :
    ∃ m : ℕ, P.phaseMeasure (infStrip P α) = m := by
  classical
  let _ : Fintype Sq := Fintype.ofFinite Sq
  have : Nonempty Sq := P.isConnected_origami.nonempty
  let μ₀ : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)
  have hsky_m := measurableSet_infSkyscraper P hα0 hα hne
  let M : ℝ → ℕ := fun y ↦ ∑ c : Sq, if (c, y) ∈ infSkyscraper P α then 1 else 0
  have hMm : Measurable M := measurable_to_countable' fun k ↦ (Finset.measurable_sum _ fun c _ ↦
    Measurable.ite (measurable_prodMk_left hsky_m) measurable_const measurable_const)
    (measurableSet_singleton k)
  let ν : Measure ℝ :=
    Measure.map Prod.snd ((Measure.count.prod volume).restrict (infSkyscraper P α))
  have hν_eq (E : Set ℝ) (hEm : MeasurableSet E) : ν E = ∫⁻ y in E, (M y : ℝ≥0∞) ∂μ₀ := by
    rw [show ν E = _ from rfl, Measure.map_apply measurable_snd hEm,
      Measure.restrict_apply (hEm.preimage measurable_snd),
      Measure.prod_apply ((hEm.preimage measurable_snd).inter hsky_m), lintegral_count,
      tsum_fintype]
    have hsum_fn : (fun y : ℝ ↦ (M y : ℝ≥0∞)) = fun y ↦
        ∑ c : Sq, (Prod.mk c ⁻¹' infSkyscraper P α).indicator (fun _ ↦ 1) y := by
      ext y; simp [M, Set.indicator_apply]
    have hlint_sum (s : Finset Sq) :
        ∫⁻ y in E, (∑ c ∈ s, (Prod.mk c ⁻¹' infSkyscraper P α).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) y) ∂μ₀ =
        ∑ c ∈ s, ∫⁻ y in E, (Prod.mk c ⁻¹' infSkyscraper P α).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) y ∂μ₀ := by
      induction s using Finset.induction with
      | empty => simp
      | @insert a s has ih =>
        simp_rw [Finset.sum_insert has]
        rw [lintegral_add_left (measurable_const.indicator (measurable_prodMk_left hsky_m)) _, ih]
    rw [hsum_fn, hlint_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [lintegral_indicator (measurable_prodMk_left hsky_m), setLIntegral_const, one_mul,
      Measure.restrict_restrict hEm, Measure.restrict_apply (measurable_prodMk_left hsky_m)]
    congr 1; ext y; simp only [mem_inter_iff, mem_preimage, mem_Ico]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1, (infSkyscraper_subset_Ico P α h2).2⟩,
      fun ⟨h2, h1, _⟩ ↦ ⟨h1, h2⟩⟩
  let rot : ℝ → ℝ := fun y ↦ Int.fract (y + α)
  have hrot_m : Measurable rot := measurable_fract.comp (measurable_id.add_const α)
  have hν_inv (E : Set ℝ) (hEm : MeasurableSet E) : ν (rot ⁻¹' E) = ν E := by
    have hpre : Prod.snd ⁻¹' (rot ⁻¹' E) = P.dissipativeEdgeMap α ⁻¹' (Prod.snd ⁻¹' E) := by
      ext p; simp [rot, dissipativeEdgeMap_snd]
    rw [show ν (rot ⁻¹' E) = _ from rfl, Measure.map_apply measurable_snd (hrot_m hEm),
      show ν E = _ from rfl, Measure.map_apply measurable_snd hEm, hpre]
    exact (measurePreserving_dissipativeEdgeMap_infSkyscraper P hα0 hα hne).measure_preimage
      (hEm.preimage measurable_snd).nullMeasurableSet
  have hrot_eq (E : Set ℝ) (hEm : MeasurableSet E) :
      ∫⁻ y in E, (M (rot y) : ℝ≥0∞) ∂μ₀ = ∫⁻ y in E, (M y : ℝ≥0∞) ∂μ₀ := by
    let E' := E ∩ Ico 0 1; have hE'm : MeasurableSet E' := hEm.inter measurableSet_Ico
    let F := (fun y ↦ Int.fract (y - α)) ⁻¹' E' ∩ Ico 0 1
    have hFm : MeasurableSet F :=
      ((measurable_fract.comp (measurable_id.add_const (-α))) hE'm).inter measurableSet_Ico
    let G := rot ⁻¹' F; have hGm : MeasurableSet G := hrot_m hFm
    have hpre_F : G ∩ Ico 0 1 = E' := by
      ext y; simp only [G, F, E', rot, mem_inter_iff, mem_preimage, mem_Ico]
      have hback (hy : y ∈ Ico (0 : ℝ) 1) : Int.fract (Int.fract (y + α) - α) = y := by
        rw [show Int.fract (y + α) - α = y + ((-⌊y + α⌋ : ℤ) : ℝ) by
          rw [Int.fract]; push_cast; ring, Int.fract_add_intCast, Int.fract_eq_self.mpr hy]
      exact ⟨fun ⟨⟨hyE, _⟩, hy01⟩ ↦ by rwa [hback hy01] at hyE,
        fun ⟨hyE, hy01⟩ ↦ ⟨⟨by rwa [hback hy01], Int.fract_nonneg _, Int.fract_lt_one _⟩, hy01⟩⟩
    have hres_E : μ₀.restrict E = μ₀.restrict E' := by
      dsimp only [μ₀]; rw [Measure.restrict_restrict hEm, Measure.restrict_restrict hE'm,
        show E' ∩ Ico 0 1 = E ∩ Ico 0 1 from by ext y; simp [E']]
    have hres_G : μ₀.restrict G = μ₀.restrict E' := by
      dsimp only [μ₀]; rw [Measure.restrict_restrict hGm, hpre_F, Measure.restrict_restrict hE'm,
        inter_eq_left.mpr inter_subset_right]
    have hL1 : ∫⁻ y in E', (M (rot y) : ℝ≥0∞) ∂μ₀ = ∫⁻ z in F, (M z : ℝ≥0∞) ∂μ₀ := by
      rw [← lintegral_indicator hE'm]
      have hae : E'.indicator (fun y ↦ (M (rot y) : ℝ≥0∞)) =ᵐ[μ₀]
          fun y ↦ F.indicator (fun z ↦ (M z : ℝ≥0∞)) (rot y) := by
        filter_upwards [ae_restrict_mem measurableSet_Ico] with y hy
        by_cases hyE : y ∈ E'
        · have hyF : rot y ∈ F := (Set.ext_iff.mp hpre_F y).mpr hyE |>.1
          simp [hyE, hyF]
        · have hyF : rot y ∉ F := fun h ↦ hyE (hpre_F ▸ ⟨h, hy⟩)
          simp [hyE, hyF]
      have hM_cast : Measurable fun z ↦ (M z : ℝ≥0∞) := (measurable_of_countable _).comp hMm
      rw [lintegral_congr_ae hae,
        (measurePreserving_fract_add α).lintegral_comp (hM_cast.indicator hFm),
        lintegral_indicator hFm]
    rw [hres_E, hL1, ← hν_eq F hFm, ← hν_inv F hFm, hν_eq G hGm, hres_G]
  have hfin_M : ∫⁻ y, (M y : ℝ≥0∞) ∂μ₀ ≠ ∞ := by
    rw [← setLIntegral_univ, ← hν_eq univ MeasurableSet.univ]
    dsimp only [ν]; rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ]
    refine ((measure_mono (infSkyscraper_subset_Ico P α)).trans_lt ?_).ne
    rw [Measure.prod_prod, Measure.count_univ, ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe,
      Real.volume_Ico, sub_zero, ENNReal.ofReal_one, mul_one]; exact ENNReal.natCast_lt_top _
  have hM_rot : (M ∘ rot) =ᵐ[μ₀] M := ae_eq_of_setLIntegral_nat (hMm.comp hrot_m) hMm
    (by rw [← setLIntegral_univ (μ := μ₀), show (fun x ↦ ((M ∘ rot) x : ℝ≥0∞)) =
          fun x ↦ (M (rot x) : ℝ≥0∞) from rfl, hrot_eq univ MeasurableSet.univ, setLIntegral_univ]
        exact hfin_M) hrot_eq
  let β := Int.fract α
  have hM_step : (fun y ↦ M (twoIntervalStep 1 β y)) =ᵐ[μ₀] M := by
    filter_upwards [hM_rot, ae_restrict_mem measurableSet_Ico] with y hy hyI
    have h := congrArg Prod.snd (origamiEdgeMap_eq_twoInterval Dynamics.Origami.trivial hα0.le
      (c := ()) hyI)
    rw [show twoIntervalStep 1 β y = rot y by simpa [rot, origamiEdgeMap_def] using h.symm]
    exact hy
  have hle_card (y : ℝ) : M y ≤ Fintype.card Sq :=
    (Finset.sum_le_sum fun (c : Sq) _ ↦
      show (if (c, y) ∈ infSkyscraper P α then 1 else 0) ≤ 1 from by split_ifs <;> decide).trans_eq
      (by simp)
  obtain ⟨m, _, hm_pos⟩ : ∃ m ∈ Finset.range (Fintype.card Sq + 1),
      μ₀ { y | M y = m } ≠ 0 := by
    by_contra! hall
    have hle := (measure_mono (fun y _ ↦ mem_biUnion (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (hle_card y))) rfl : (univ : Set ℝ) ⊆ _)).trans_eq
      ((measure_biUnion_null_iff (Finset.countable_toSet _)).mpr hall)
    dsimp only [μ₀] at hle
    rw [Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one] at hle
    exact one_ne_zero (le_antisymm hle zero_le)
  have hMm_ae : M =ᵐ[μ₀] fun _ ↦ m := ae_iff.mpr ((ergodic_twoIntervalStep
    (fract_pos_of_irrational hα) (Int.fract_lt_one α)
    (hα.sub_intCast ⌊α⌋)).measure_self_or_compl_eq_zero
    (hMm (measurableSet_singleton m)).nullMeasurableSet
    (hM_step.mono fun y hy ↦ by
      change (M (twoIntervalStep 1 (Int.fract α) y) = m) ↔ (M y = m)
      dsimp only [β] at hy; rw [hy]) |>.resolve_left hm_pos)
  refine ⟨m, ?_⟩
  rw [infStrip_eq_preimage_infSkyscraper P hα0 hα hne,
    (measurePreserving_flowCoord P hα0.le).measure_preimage
      (hsky_m.prod MeasurableSet.univ).nullMeasurableSet,
    Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one,
    mul_one, ← count_prod_eq_restrict_Ico hsky_m (infSkyscraper_subset_Ico P α),
    show (Measure.count.prod volume) (infSkyscraper P α) = ν univ from by
      dsimp only [ν]; rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ,
        Measure.restrict_apply_univ],
    hν_eq univ MeasurableSet.univ, setLIntegral_univ,
    lintegral_congr_ae (hMm_ae.mono fun y hy ↦ by rw [hy]),
    lintegral_const]
  dsimp only [μ₀]; rw [Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one,
    mul_one]

private lemma exists_third_square_of_card_three {Sq : Type*} [Fintype Sq]
    (P : DissipativeSystem Sq) (hcard : Fintype.card Sq = 3) :
    ∃ c₃ : Sq, ∀ c : Sq,
      c = P.jumpTargetSquare ∨ c = P.origami.σa P.barrierSquare ∨ c = c₃ := by
  classical
  let S : Finset Sq := {P.jumpTargetSquare, P.origami.σa P.barrierSquare}
  have hScard : S.card = 2 := Finset.card_pair P.distinctVertEdge
  have hcompl_card : (Finset.univ \ S).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard, hScard]
  obtain ⟨c₃, hc₃_eq⟩ := Finset.card_eq_one.mp hcompl_card
  refine ⟨c₃, fun c ↦ ?_⟩
  by_cases hcS : c ∈ S
  · rcases Finset.mem_insert.mp hcS with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (Finset.mem_singleton.mp h))
  · have hc_in : c ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcS⟩
    rw [hc₃_eq, Finset.mem_singleton] at hc_in
    exact Or.inr (Or.inr hc_in)

private lemma origamiEdgeMap_trivial_iterate_snd (α y : ℝ) (hy : y ∈ Ico 0 1) :
    ∀ k : ℕ, ((origamiEdgeMap Dynamics.Origami.trivial α)^[k] ((), y)).2 =
      Int.fract (y + α * (k : ℝ))
  | 0 => by simpa using (Int.fract_eq_self.mpr hy).symm
  | k + 1 => by
    rw [Function.iterate_succ_apply', origamiEdgeMap_def,
      origamiEdgeMap_trivial_iterate_snd α y hy k, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
      ← add_assoc, show Int.fract (y + α * k) + α =
        y + α * k + α + ((-⌊y + α * k⌋ : ℤ) : ℝ) by rw [Int.fract]; push_cast; ring,
      Int.fract_add_intCast]

private lemma dissipativeEdgeMap_iterate_snd {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) :
    ∀ (k : ℕ) {q : Sq × ℝ}, q.2 ∈ Ico 0 1 →
      ((P.dissipativeEdgeMap α)^[k] q).2 =
        ((origamiEdgeMap Dynamics.Origami.trivial α)^[k] ((), q.2)).2
  | 0, _, _ => rfl
  | k + 1, q, hq => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', dissipativeEdgeMap_snd,
      origamiEdgeMap_def, dissipativeEdgeMap_iterate_snd P α k hq]

private lemma isFiniteIntervalUnion_image_add {S : Set ℝ} (hS : IsFiniteIntervalUnion S) (t : ℝ)
    (hsub : (· + t) '' S ⊆ Ico 0 1) : IsFiniteIntervalUnion ((· + t) '' S) := by
  rcases (isFiniteIntervalUnion_def S).mp hS with ⟨n, I, hI, rfl⟩
  rw [show (· + t) '' ⋃ k, I k = ⋃ k, (· - t) ⁻¹' I k from by
    ext y; simp only [mem_image, mem_iUnion, mem_preimage]
    exact ⟨fun ⟨x, ⟨k, hxk⟩, hx⟩ ↦ ⟨k, by simpa [← hx] using hxk⟩,
      fun ⟨k, hyk⟩ ↦ ⟨y - t, ⟨k, hyk⟩, sub_add_cancel y t⟩⟩]
  exact (isFiniteIntervalUnion_def _).mpr ⟨n, fun k ↦ (· - t) ⁻¹' I k, fun k ↦
    ⟨ordConnected_preimage_sub_const (hI k).1 t, fun y hy ↦ hsub ⟨y - t, mem_iUnion.mpr ⟨k, hy⟩,
      sub_add_cancel y t⟩⟩, rfl⟩

private lemma hasFiniteIntervalUnionFibers_image_dissipativeEdgeMap {Sq : Type*} [Finite Sq]
    (P : DissipativeSystem Sq) (α : ℝ) {S : Set (Sq × ℝ)} (hS : HasFiniteIntervalUnionFibers P S) :
    HasFiniteIntervalUnionFibers P ((P.dissipativeEdgeMap α) '' S) := by
  classical
  let _ : Fintype Sq := Fintype.ofFinite Sq
  let β := Int.fract α; have hβ0 : 0 ≤ β := Int.fract_nonneg α
  have hβ1 : β < 1 := Int.fract_lt_one α
  have him_piece (c : Sq) (k : ℤ) (t : ℝ) {T : Set ℝ} (hT : IsFiniteIntervalUnion T)
      (hfl : ∀ y ∈ T, ⌊y + α⌋ = k ∧ Int.fract (y + α) = y + t) :
      HasFiniteIntervalUnionFibers P ((P.dissipativeEdgeMap α) '' ({c} ×ˢ T)) := by
    have hT_sub : (· + t) '' T ⊆ Ico 0 1 := by
      rintro _ ⟨y, hy, rfl⟩; change y + t ∈ Ico 0 1
      rw [← (hfl y hy).2]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have hT' := isFiniteIntervalUnion_image_add hT t hT_sub
    let c_b := (P.origami.σb ^ k.toNat) c
    have hstep {y : ℝ} (hyT : y ∈ T) : P.dissipativeEdgeMap α (c, y) =
        ((if c_b = P.barrierSquare ∧ y + t ∈ P.barrierSet
          then P.jumpTargetSquare else P.origami.σa c_b), y + t) := by
      rw [DissipativeSystem.dissipativeEdgeMap_def, edgeMapWith_def, (hfl y hyT).1, (hfl y hyT).2,
        DissipativeSystem.edgeTarget_def]
    by_cases hcb : c_b = P.barrierSquare
    · rw [show (P.dissipativeEdgeMap α) '' ({c} ×ˢ T) =
          ({P.jumpTargetSquare} ×ˢ (((· + t) '' T) ∩ P.barrierSet)) ∪
          ({P.origami.σa c_b} ×ˢ (((· + t) '' T) \ P.barrierSet)) from by
        ext ⟨c', y'⟩; simp only [mem_image, mem_prod, mem_singleton_iff, mem_union, mem_inter_iff,
          Set.mem_sdiff]
        constructor
        · rintro ⟨⟨_, y⟩, ⟨rfl, hyT⟩, hq⟩; rw [hstep hyT] at hq
          by_cases hyB : y + t ∈ P.barrierSet
          · rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hcb, hyB⟩).elim] at hq
            have hy_eq : y + t = y' := congrArg Prod.snd hq
            exact Or.inl ⟨(congrArg Prod.fst hq).symm, ⟨y, hyT, hy_eq⟩, hy_eq ▸ hyB⟩
          · rw [ite_eq_right_iff.mpr fun h ↦ (hyB h.2).elim] at hq
            have hy_eq : y + t = y' := congrArg Prod.snd hq
            exact Or.inr ⟨(congrArg Prod.fst hq).symm, ⟨y, hyT, hy_eq⟩, hy_eq ▸ hyB⟩
        · rintro (⟨rfl, ⟨y, hyT, hy'⟩, hyB⟩ | ⟨rfl, ⟨y, hyT, hy'⟩, hyB⟩) <;>
            exact ⟨(c, y), ⟨rfl, hyT⟩, by rw [hstep hyT, hy']; simp [hcb, hyB]⟩]
      exact (HasFiniteIntervalUnionFibers.singleton_prod _ (hT'.inter P.barrierFiniteUnion)).union
        (HasFiniteIntervalUnionFibers.singleton_prod _ (hT'.sdiff P.barrierFiniteUnion))
    · rw [show (P.dissipativeEdgeMap α) '' ({c} ×ˢ T) = {P.origami.σa c_b} ×ˢ ((· + t) '' T) from by
        ext ⟨c', y'⟩; simp only [mem_image, mem_prod, mem_singleton_iff]
        exact ⟨fun ⟨⟨_, y⟩, ⟨rfl, hyT⟩, hq⟩ ↦ by
            rw [hstep hyT, ite_eq_right_iff.mpr fun h ↦ (hcb h.1).elim] at hq
            exact ⟨(congrArg Prod.fst hq).symm, y, hyT, congrArg Prod.snd hq⟩,
          fun ⟨hc', y, hyT, hy'⟩ ↦ ⟨(c, y), ⟨rfl, hyT⟩, by rw [hstep hyT, hy', hc']; simp [hcb]⟩⟩]
      exact HasFiniteIntervalUnionFibers.singleton_prod _ hT'
  rw [show (P.dissipativeEdgeMap α) '' S =
      ⋃ c ∈ (Finset.univ : Finset Sq),
        ((P.dissipativeEdgeMap α) '' ({c} ×ˢ ((Prod.mk c ⁻¹' S) ∩ Ico 0 (1 - β)))) ∪
        ((P.dissipativeEdgeMap α) '' ({c} ×ˢ ((Prod.mk c ⁻¹' S) ∩ Ico (1 - β) 1))) from by
    ext r; simp only [mem_image, mem_iUnion, Finset.mem_univ, exists_true_left, mem_union, mem_prod,
      mem_singleton_iff, mem_inter_iff]
    constructor
    · rintro ⟨⟨c, y⟩, hcy, rfl⟩
      by_cases hyb : y < 1 - β
      · exact ⟨c, Or.inl ⟨(c, y), ⟨rfl, hcy, (hS.subset_Ico hcy).2.1, hyb⟩, rfl⟩⟩
      · exact ⟨c, Or.inr ⟨(c, y), ⟨rfl, hcy, not_lt.mp hyb, (hS.subset_Ico hcy).2.2⟩, rfl⟩⟩
    · rintro ⟨c, ⟨_, ⟨rfl, hq, _⟩, rfl⟩ | ⟨_, ⟨rfl, hq, _⟩, rfl⟩⟩ <;> exact ⟨_, hq, rfl⟩]
  refine HasFiniteIntervalUnionFibers.biUnion_finset Finset.univ fun c _ ↦
    (him_piece c ⌊α⌋ β (((hasFiniteIntervalUnionFibers_def P S).mp hS c).inter
      (IsFiniteIntervalUnion.single ordConnected_Ico fun _ h ↦ ⟨h.1, by linarith [h.2, hβ0]⟩))
      fun y hy ↦ by
        have hfl : ⌊y + α⌋ = ⌊α⌋ := Int.floor_eq_iff.mpr
          ⟨by linarith [hy.2.1, Int.floor_le α], by linarith [hy.2.2, Int.floor_add_fract α]⟩
        exact ⟨hfl, by rw [Int.fract, hfl]; linarith [Int.floor_add_fract α]⟩).union
      (him_piece c (⌊α⌋ + 1) (β - 1) (((hasFiniteIntervalUnionFibers_def P S).mp hS c).inter
      (IsFiniteIntervalUnion.single ordConnected_Ico fun _ h ↦ ⟨by linarith [h.1, hβ1], h.2⟩))
      fun y hy ↦ by
        have hfl : ⌊y + α⌋ = ⌊α⌋ + 1 := Int.floor_eq_iff.mpr
          ⟨by push_cast; linarith [hy.2.1, Int.floor_add_fract α],
           by push_cast; linarith [hy.2.2, Int.floor_add_fract α, Int.fract_lt_one α]⟩
        exact ⟨hfl, by rw [Int.fract, hfl]; push_cast; linarith [Int.floor_add_fract α]⟩)

private lemma count_prod_image_dissipativeEdgeMap_null {Sq : Type*} [Countable Sq]
    [MeasurableSpace Sq] [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq) (α : ℝ)
    {S : Set (Sq × ℝ)} (hS : S ⊆ univ ×ˢ Ico 0 1)
    (hS0 : (Measure.count.prod volume) S = 0) :
    (Measure.count.prod volume) ((P.dissipativeEdgeMap α) '' S) = 0 := by
  let β := Int.fract α
  have hY0 : volume (yCoord S) = 0 := by
    rw [show yCoord S = ⋃ c : Sq, Prod.mk c ⁻¹' S from by ext y; simp]
    exact measure_iUnion_null fun c ↦ by
      rw [← count_prod_singleton_prod P c]
      exact measure_mono_null (fun ⟨_, y⟩ ⟨hc, hy⟩ ↦ by rcases hc; exact hy) hS0
  refine measure_mono_null (fun _ ⟨⟨c, y⟩, hcy, hr⟩ ↦ ?_)
    (by rw [Measure.prod_prod, measure_union_null (by rw [measure_preimage_add_right, hY0])
          (by rw [measure_preimage_add_right, hY0]), mul_zero] :
      (Measure.count.prod volume)
        (univ ×ˢ (((· + (-β)) ⁻¹' yCoord S) ∪ ((· + (1 - β)) ⁻¹' yCoord S))) = 0)
  subst hr; refine ⟨trivial, ?_⟩; have hyI := (hS hcy).2
  by_cases hyb : y < 1 - β
  · have hfl : ⌊y + α⌋ = ⌊α⌋ := Int.floor_eq_iff.mpr
      ⟨by linarith [hyI.1, Int.floor_le α], by linarith [Int.floor_add_fract α]⟩
    refine Or.inl ?_; rw [mem_preimage, mem_yCoord_iff]; refine ⟨c, ?_⟩
    rwa [show (P.dissipativeEdgeMap α (c, y)).2 + (-β) = y from by
      rw [dissipativeEdgeMap_snd, Int.fract, hfl]; linarith [Int.floor_add_fract α]]
  · push Not at hyb
    have hfl : ⌊y + α⌋ = ⌊α⌋ + 1 := Int.floor_eq_iff.mpr
      ⟨by push_cast; linarith [Int.floor_add_fract α],
       by push_cast; linarith [hyI.2, Int.floor_add_fract α, Int.fract_lt_one α]⟩
    refine Or.inr ?_; rw [mem_preimage, mem_yCoord_iff]; refine ⟨c, ?_⟩
    rwa [show (P.dissipativeEdgeMap α (c, y)).2 + (1 - β) = y from by
      rw [dissipativeEdgeMap_snd, Int.fract, hfl]; push_cast; linarith [Int.floor_add_fract α]]

/-- On any 3-square connected dissipative origami (`Fintype.card Sq = 3`), the extension process
stabilizes in finitely many steps up to measure `0`, so both `P.recurrentSet α` and
`P.transientSet α` are finite unions of slope-`α` polygons for every positive irrational slope `α`.
-/
theorem threeSquare_extension_finite {Sq : Type*} [Fintype Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq) (hcard : Fintype.card Sq = 3)
    (hne : P.openBarrierSet.Nonempty) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) :
    P.IsSlopePolygonUnion α (P.recurrentSet α) ∧ P.IsSlopePolygonUnion α (P.transientSet α) := by
  classical
  let im₀ := (inducedAB P α) '' edgeSetA P
  let Y_A := yCoord (im₀ ∩ edgeSetA P); let Y_B := yCoord (im₀ ∩ edgeSetB P)
  by_cases hbal : volume (Y_A ∩ Y_B) = 0
  · exact (thm4_case1 P hα0 hα hne hbal).2.2
  · have hov_pos : 0 < volume (Y_A ∩ Y_B) := pos_iff_ne_zero.mpr hbal
    have him_sub : im₀ ⊆ edgeSetAB P := (image_mono (edgeSetA_subset_edgeSetAB P)).trans
      (bijOn_inducedAB P hα0 hα hne).mapsTo.image_subset
    have him₀_m : MeasurableSet im₀ := measurableSet_image_inducedAB P hα0 hα hne
      (measurableSet_edgeSetA P) (edgeSetA_subset_edgeSetAB P)
    have hYB_m : MeasurableSet Y_B := by
      dsimp only [Y_B]; rw [yCoord_inter_edgeSetB_eq P him_sub]; exact measurable_prodMk_left him₀_m
    have hA1_eq : extStepSet P α 1 = Y_A ∪ Y_B := by
      ext y; simp only [mem_extStepSet_succ_iff, extStepSet_zero, mem_union,
        yCoord_inter_edgeSetA_eq P him_sub, yCoord_inter_edgeSetB_eq P him_sub, mem_preimage,
        Y_A, Y_B, im₀, edgeSetA_def]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by rcases h with h | h <;>
        exact (mem_edgeSetAB_iff.mp (him_sub (by simpa [im₀, edgeSetA_def] using h))).2, h⟩⟩
    have hsum : volume Y_A + volume Y_B = volume P.barrierSet := by
      rw [← count_prod_inter_edgeSetA P him_sub, ← count_prod_inter_edgeSetB P him_sub,
        ← measure_union (Disjoint.mono inter_subset_right inter_subset_right
          (disjoint_edgeSetA_edgeSetB P)) (him₀_m.inter (measurableSet_edgeSetB P)),
        show (im₀ ∩ edgeSetA P) ∪ (im₀ ∩ edgeSetB P) = im₀ from by
          rw [← inter_union_distrib_left, ← edgeSetAB_def, inter_eq_left.mpr him_sub],
        show im₀ = (inducedAB P α) '' edgeSetA P from rfl,
        measure_image_inducedAB P hα0 hα hne (measurableSet_edgeSetA P)
          (edgeSetA_subset_edgeSetAB P), edgeSetA_def, count_prod_singleton_prod P]
    have hdiff_pos : 0 < volume (extStepSet P α 0 \ extStepSet P α 1) := by
      have hA0_fin : volume (extStepSet P α 0) ≠ ⊤ :=
        ((measure_mono (extStepSet_isFiniteIntervalUnion P hα0 hα hne 0).subset_Ico).trans_lt
          (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)).ne
      have hA1_fin : volume (Y_A ∪ Y_B) ≠ ⊤ := hA1_eq ▸ ((measure_mono
        (extStepSet_succ_subset P α 0)).trans_lt hA0_fin.lt_top).ne
      have hA1_lt : volume (extStepSet P α 1) < volume (extStepSet P α 0) := by
        rw [hA1_eq, extStepSet_zero, ← hsum, ← measure_union_add_inter (μ := volume) Y_A hYB_m]
        exact ENNReal.lt_add_right hA1_fin hov_pos.ne'
      have hdiff_eq := measure_inter_add_sdiff (μ := volume) (extStepSet P α 0)
        (extStepSet_isFiniteIntervalUnion P hα0 hα hne 1).measurableSet
      rw [inter_eq_right.mpr (extStepSet_succ_subset P α 0), add_comm] at hdiff_eq
      by_contra! h0; rw [le_antisymm h0 bot_le, zero_add] at hdiff_eq; exact hA1_lt.ne hdiff_eq
    have hdiff_fu : IsFiniteIntervalUnion (extStepSet P α 0 \ extStepSet P α 1) :=
      (extStepSet_isFiniteIntervalUnion P hα0 hα hne 0).sdiff
        (extStepSet_isFiniteIntervalUnion P hα0 hα hne 1)
    obtain ⟨y_int, hy_int⟩ := hdiff_fu.volume_pos_iff_interior_nonempty.mp hdiff_pos
    obtain ⟨r_int, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior y_int hy_int
    let u₀ := y_int - r_int / 2; let v₀ := y_int + r_int / 2
    have huv : u₀ < v₀ := by dsimp only [u₀, v₀]; linarith
    have hIoo_sub : Ioo u₀ v₀ ⊆ extStepSet P α 0 \ extStepSet P α 1 := fun y hy ↦
      interior_subset (hr_sub (Metric.mem_ball.mpr (abs_sub_lt_iff.mpr
        ⟨by dsimp only [v₀] at hy; linarith [hy.2], by dsimp only [u₀] at hy; linarith [hy.1]⟩)))
    have hIoo_01 : Ioo u₀ v₀ ⊆ Ioo 0 1 := by
      have h := interior_mono (hIoo_sub.trans (sdiff_subset.trans
        (extStepSet_isFiniteIntervalUnion P hα0 hα hne 0).subset_Ico))
      rwa [interior_Ico, interior_Ioo] at h
    let y_mid := (u₀ + v₀) / 2; let r_y := (v₀ - u₀) / 4
    have hm01 := hIoo_01 ⟨show u₀ < y_mid by dsimp only [y_mid]; linarith,
      show y_mid < v₀ by dsimp only [y_mid]; linarith⟩
    have hu₀ : 0 ≤ u₀ := by
      by_contra! hlt
      exact (hIoo_01 ⟨hlt, by dsimp only [y_mid] at hm01; linarith [hm01.1]⟩).1.false
    have hv₀ : v₀ ≤ 1 := by
      by_contra! hgt
      exact (hIoo_01 ⟨by dsimp only [y_mid] at hm01; linarith [hm01.2], hgt⟩).2.false
    have hr_y : 0 < r_y := by dsimp only [r_y]; linarith
    let δ := min (1 / 4) (r_y / (4 * (α + 1)))
    have hδ : 0 < δ := lt_min (by norm_num) (div_pos hr_y (by positivity))
    have hαδ : α * δ ≤ r_y / 4 := calc
      α * δ ≤ α * (r_y / (4 * (α + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hα0.le
      _ ≤ (α + 1) * (r_y / (4 * (α + 1))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = r_y / 4 := by field_simp
    let B_rect : Set (ℝ × ℝ) := Ioo 0 δ ×ˢ Ioo (y_mid - r_y / 2) (y_mid + r_y / 2)
    let J_base : Set ℝ := Ioo (y_mid - r_y / 4) (y_mid + r_y / 4)
    have hJ_sub : J_base ⊆ Ioo 0 1 := fun y hy ↦
      hIoo_01 ⟨by dsimp only [J_base, y_mid, r_y] at hy ⊢; linarith [hy.1],
        by dsimp only [J_base, y_mid, r_y] at hy ⊢; linarith [hy.2]⟩
    have hJ_Ico : J_base ⊆ Ico 0 1 := hJ_sub.trans Ioo_subset_Ico_self
    obtain ⟨c₃, hcases⟩ := exists_third_square_of_card_three P hcard
    let S_base : Set P.SystemDomain := P.slopeStrip α c₃ (Ioo 0 δ) J_base
    have hS_base_pre : S_base = flowCoord P α ⁻¹' (({c₃} ×ˢ J_base) ×ˢ Ioo 0 δ) := by
      ext p; simp only [S_base, DissipativeSystem.mem_slopeStrip_iff, mem_preimage, flowCoord_def,
        mem_prod, mem_singleton_iff]; tauto
    have hB_twins : ∀ q : P.SystemDomain, q.1.2 ∈ B_rect →
        (q.1.1 = P.origami.σa P.barrierSquare → q ∈ firstReturnStrip P α (edgeSetB P)) ∧
        (q.1.1 = P.jumpTargetSquare →
          q ∈ firstReturnStrip P α
            ({P.jumpTargetSquare} ×ˢ (extStepSet P α 0 \ extStepSet P α 1))) := by
      intro q hqB
      have h1 : α * q.1.2.1 ≤ r_y / 4 := (mul_le_mul_of_nonneg_left hqB.1.2.le hα0.le).trans hαδ
      have hq_sub : q.1.2.2 - α * q.1.2.1 ∈ Ioo u₀ v₀ := by
        dsimp only [B_rect, mem_prod, mem_Ioo, y_mid, r_y] at hqB h1 ⊢
        exact ⟨by linarith [hqB.2.1], by have := mul_pos hα0 hqB.1.1; linarith [hqB.2.2]⟩
      have hq_Ico := Ioo_subset_Ico_self (hIoo_01 hq_sub)
      have hfl0 : ⌊q.1.2.2 - α * q.1.2.1⌋ = 0 := Int.floor_eq_zero_iff.mpr hq_Ico
      have hback : origamiBackwardStep P.origami α q.1 = (q.1.1, q.1.2.2 - α * q.1.2.1) := by
        rw [origamiBackwardStep_def, hfl0, neg_zero, Int.toNat_zero, pow_zero, inv_one,
          Equiv.Perm.one_apply, Int.fract_eq_self.mpr hq_Ico]
      obtain ⟨_, _, hfwd, _⟩ := exists_uniform_return_bound_edgeSetAB P hα0 hα hne
      constructor <;> intro hc <;> rw [mem_firstReturnStrip_iff_backward hα0.le]
      · exact ⟨(q.1.1, q.1.2.2 - α * q.1.2.1),
          ⟨mem_edgeSetB_iff.mpr ⟨hc, extStepSet_zero P α ▸ (hIoo_sub hq_sub).1⟩,
            edgeSetB_subset_edgeSetAB P (mem_edgeSetB_iff.mpr
              ⟨hc, extStepSet_zero P α ▸ (hIoo_sub hq_sub).1⟩)⟩, 0, (hfwd _ hq_Ico).1, hback⟩
      · exact ⟨(q.1.1, q.1.2.2 - α * q.1.2.1),
          ⟨⟨hc, hIoo_sub hq_sub⟩, edgeSetA_subset_edgeSetAB P (mem_edgeSetA_iff.mpr
            ⟨hc, extStepSet_zero P α ▸ (hIoo_sub hq_sub).1⟩)⟩, 0, (hfwd _ hq_Ico).1, hback⟩
    obtain ⟨N₀, _, hflow⟩ := dissipativeFlowDom_mem_firstReturnStrip_extStepSet P hα0 hα hne
    have hc₃_rec : ∀ p₀ : P.SystemDomain, p₀.1.1 = c₃ → p₀.1.2 ∈ B_rect →
        p₀ ∈ P.recurrentSet α := by
      intro p₀ hp₀c hp₀B
      rw [DissipativeSystem.mem_recurrentSet_iff, DissipativeSystem.isWanderingPoint_def]
      rintro ⟨D, hD_open, hp₀D, t₀, _, hdisj⟩
      obtain ⟨r₁, hr₁, hsub₁⟩ := (isOpen_systemDomain_iff.mp hD_open) p₀ hp₀D
      obtain ⟨r₂, hr₂, hsub₂⟩ := Metric.isOpen_iff.mp (isOpen_Ioo.prod isOpen_Ioo) p₀.1.2 hp₀B
      let r := min r₁ r₂; have hr : 0 < r := lt_min hr₁ hr₂
      let y₁ := p₀.1.2.2 - r / 2; let y₂ := p₀.1.2.2 + r / 2
      have hbox_ball : Ioo (p₀.1.2.1 - r / 2) (p₀.1.2.1 + r / 2) ×ˢ Ioo y₁ y₂ ⊆
          Metric.ball p₀.1.2 r := fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ by
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        dsimp only [y₁, y₂] at hy
        exact max_lt (abs_sub_lt_iff.mpr ⟨by linarith [hx.2, hr], by linarith [hx.1, hr]⟩)
          (abs_sub_lt_iff.mpr ⟨by linarith [hy.2, hr], by linarith [hy.1, hr]⟩)
      have hy12_01 : Ioo y₁ y₂ ⊆ Ioo 0 1 := fun y hy ↦ by
        have h := (hsub₂ (Metric.ball_subset_ball (min_le_right r₁ r₂)
          (hbox_ball (show (p₀.1.2.1, y) ∈ _ from
            ⟨⟨by linarith [hr], by linarith [hr]⟩, hy⟩)))).2
        exact hIoo_01 ⟨by dsimp only [y_mid, r_y] at h ⊢; linarith [h.1],
          by dsimp only [y_mid, r_y] at h ⊢; linarith [h.2]⟩
      have hp_dom := DissipativeSystem.mem_systemDomain_iff.mp p₀.2
      have hy_start : p₀.1.2.2 ∈ Ico 0 1 := ⟨hp_dom.2.2.1, hp_dom.2.2.2⟩
      have hden : 0 < √(1 + α ^ 2) := Real.sqrt_pos.mpr (by positivity)
      obtain ⟨K₀, hK₀⟩ := exists_nat_gt
        ((max t₀ (((1 + 1 : ℕ) * N₀ + 1 : ℝ) * √(1 + α ^ 2))) / √(1 + α ^ 2))
      have hq₀I : ((origamiEdgeMap Dynamics.Origami.trivial α)^[K₀] ((), p₀.1.2.2)).2 ∈ Ico 0 1 :=
        Nat.casesOn K₀ hy_start fun _ ↦ by
          rw [Function.iterate_succ_apply']; exact origamiEdgeMap_snd_mem_Ico _ _ _
      have hy1_0 : 0 ≤ y₁ :=
        not_lt.mp fun h ↦ (hy12_01 ⟨h, by dsimp only [y₂]; linarith [hp_dom.2.2.1, hr]⟩).1.false
      have hy2_1 : y₂ ≤ 1 :=
        not_lt.mp fun h ↦ (hy12_01 ⟨by dsimp only [y₁]; linarith [hp_dom.2.2.2, hr], h⟩).2.false
      obtain ⟨n, _, hn_mem⟩ := origamiEdgeMap_exists_iterate_mem Dynamics.Origami.trivial
        Dynamics.Origami.isConnected_trivial hα0 hα () () hq₀I hy1_0
        (by dsimp only [y₁, y₂]; linarith) hy2_1
      let k := n + K₀; let t : ℝ := (k : ℝ) * √(1 + α ^ 2); have ht0 : 0 ≤ t := by positivity
      have hk_gt : max t₀ (((1 + 1 : ℕ) * N₀ + 1 : ℝ) * √(1 + α ^ 2)) / √(1 + α ^ 2) < k :=
        hK₀.trans_le (by exact_mod_cast Nat.le_add_left K₀ n)
      have ht_gt_t0 : t₀ < t := (le_max_left _ _).trans_lt ((div_lt_iff₀ hden).mp hk_gt)
      have ht_gt_N : ((1 + 1 : ℕ) * N₀ + 1 : ℝ) * √(1 + α ^ 2) < t :=
        (le_max_right _ _).trans_lt ((div_lt_iff₀ hden).mp hk_gt)
      let q := P.dissipativeFlowDom α t ht0 p₀
      have hq_val : q.1 = flowWithHoriz P.origami P.edgeTarget α (t / √(1 + α ^ 2)) p₀.1 := by
        rw [DissipativeSystem.coe_dissipativeFlowDom, DissipativeSystem.dissipativeFlow_def,
          flowWithTime_def]
      have htorus := toUnitTorus_flowWithHoriz P.origami P.edgeTarget (α := α) (p := p₀.1)
        (div_nonneg ht0 hden.le) ⟨hp_dom.1, hp_dom.2.1⟩
      rw [← hq_val] at htorus
      have hdiv : t / √(1 + α ^ 2) = (k : ℝ) := mul_div_cancel_right₀ _ hden.ne'
      have hq_dom := DissipativeSystem.mem_systemDomain_iff.mp q.2
      have hq_x : q.1.2.1 = p₀.1.2.1 := by
        have hx_eq := congrArg Prod.fst htorus
        change Int.fract q.1.2.1 = Int.fract (p₀.1.2.1 + t / √(1 + α ^ 2)) at hx_eq
        rwa [Int.fract_eq_self.mpr ⟨hq_dom.1, hq_dom.2.1⟩, hdiv, Int.fract_add_natCast,
          Int.fract_eq_self.mpr ⟨hp_dom.1, hp_dom.2.1⟩] at hx_eq
      have hq_y : q.1.2.2 ∈ Ioo y₁ y₂ := by
        have hy_eq := congrArg Prod.snd htorus
        change Int.fract q.1.2.2 = Int.fract (p₀.1.2.2 + α * (t / √(1 + α ^ 2))) at hy_eq
        rw [Int.fract_eq_self.mpr ⟨hq_dom.2.2.1, hq_dom.2.2.2⟩, hdiv,
          ← origamiEdgeMap_trivial_iterate_snd α p₀.1.2.2 hy_start k,
          show k = n + K₀ from rfl, Function.iterate_add_apply] at hy_eq
        exact hy_eq ▸ hn_mem.2
      have hq_ball : q.1.2 ∈ Metric.ball p₀.1.2 r :=
        hbox_ball ⟨by rw [hq_x]; exact ⟨by linarith [hr], by linarith [hr]⟩, hq_y⟩
      have hq_B : q.1.2 ∈ B_rect := hsub₂ (Metric.ball_subset_ball (min_le_right _ _) hq_ball)
      have hq_ext := hflow 1 p₀ ht0 ht_gt_N
      have hq_notB : q.1.1 ≠ P.origami.σa P.barrierSquare := fun h ↦
        disjoint_left.mp (disjoint_firstReturnStrip P hα0.le
          (E₁ := {P.jumpTargetSquare} ×ˢ extStepSet P α 1) (E₂ := edgeSetB P)
          (disjoint_left.mpr fun _ h1 hB ↦ P.distinctVertEdge
            ((mem_singleton_iff.mp h1.1).symm.trans (mem_edgeSetB_iff.mp hB).1)))
          hq_ext ((hB_twins q hq_B).1 h)
      have hq_notJ : q.1.1 ≠ P.jumpTargetSquare := fun h ↦
        disjoint_left.mp (disjoint_firstReturnStrip P hα0.le
          (E₁ := {P.jumpTargetSquare} ×ˢ extStepSet P α 1)
          (E₂ := {P.jumpTargetSquare} ×ˢ (extStepSet P α 0 \ extStepSet P α 1))
          (disjoint_left.mpr fun _ h1 h2 ↦ h2.2.2 h1.2))
          hq_ext ((hB_twins q hq_B).2 h)
      exact (disjoint_left.mp (hdisj t ht0 ht_gt_t0)) (hsub₁ (Or.inl
        ⟨((hcases q.1.1).resolve_left hq_notJ).resolve_left hq_notB |>.trans hp₀c.symm,
         lt_of_lt_of_le hq_ball (min_le_left _ _)⟩)) ⟨p₀, hp₀D, rfl⟩
    have hS_base_rec : S_base ⊆ P.recurrentSet α := fun p hp ↦ by
      obtain ⟨hx, hc, hq₂⟩ := DissipativeSystem.mem_slopeStrip_iff.mp hp
      have h2 : α * p.1.2.1 ≤ r_y / 4 := (mul_le_mul_of_nonneg_left hx.2.le hα0.le).trans hαδ
      let q := origamiBackwardStep P.origami α p.1
      have hsum_Ico : q.2 + α * p.1.2.1 ∈ Ico (0 : ℝ) 1 := by
        dsimp only [J_base, y_mid, r_y] at hq₂ h2 ⊢
        exact ⟨by linarith [hq₂.1, mul_pos hα0 hx.1], by linarith [hq₂.2]⟩
      have hp_eq := (flowUnstraighten_flowCoord P α p).symm
      rw [flowCoord_def, flowUnstraighten_def] at hp_eq
      change p.1 = ((P.origami.σb ^ ⌊q.2 + α * p.1.2.1⌋.toNat) q.1, p.1.2.1,
        Int.fract (q.2 + α * p.1.2.1)) at hp_eq
      rw [Int.floor_eq_zero_iff.mpr hsum_Ico, Int.toNat_zero, pow_zero, Equiv.Perm.one_apply, hc,
        Int.fract_eq_self.mpr hsum_Ico] at hp_eq
      exact hc₃_rec p (congrArg Prod.fst hp_eq) ⟨hx, by
        rw [congrArg (fun z : P.PhaseSpace ↦ z.2.2) hp_eq]; dsimp only [J_base] at hq₂ h2 ⊢
        exact ⟨by linarith [hq₂.1, mul_pos hα0 hx.1], by linarith [hq₂.2]⟩⟩
    have hS_base_pos : 0 < P.phaseMeasure S_base := by
      have hm_jb : MeasurableSet (({c₃} ×ˢ J_base) ×ˢ Ioo 0 δ) :=
        ((measurableSet_singleton c₃).prod measurableSet_Ioo).prod measurableSet_Ioo
      rw [hS_base_pre,
        (measurePreserving_flowCoord P hα0.le).measure_preimage hm_jb.nullMeasurableSet,
        Measure.prod_prod, Measure.prod_prod, Measure.count_singleton, one_mul,
        Measure.restrict_apply measurableSet_Ioo, Measure.restrict_apply measurableSet_Ioo,
        inter_eq_left.mpr hJ_Ico, inter_eq_left.mpr (Ioo_subset_Ico_self.trans
          (Ico_subset_Ico_right (by linarith [min_le_left (1 / 4 : ℝ) (r_y / (4 * (α + 1)))]))),
        Real.volume_Ioo, Real.volume_Ioo, sub_zero]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by linarith [hr_y])).ne'
        (ENNReal.ofReal_pos.mpr hδ).ne'
    obtain ⟨m, hm_eq⟩ := infStrip_phaseMeasure_nat P hα0 hα hne
    obtain ⟨hrec_ae, _, _⟩ := thm4 P hα0 hα hne
    have hm1 : m = 1 := by
      have hm_ge1 : 1 ≤ m := by
        have hpos : (0 : ℝ≥0∞) < m := by
          rw [← hm_eq, infStrip_def, infEdgeA_def, ← measure_congr hrec_ae]
          exact hS_base_pos.trans_le (measure_mono hS_base_rec)
        exact_mod_cast hpos
      let S_diff := firstReturnStrip P α
        ({P.jumpTargetSquare} ×ˢ (extStepSet P α 0 \ extStepSet P α 1))
      have hd1 : Disjoint (firstReturnStrip P α (edgeSetB P)) S_diff :=
        disjoint_firstReturnStrip P hα0.le (disjoint_left.mpr fun _ hB ⟨hc, _⟩ ↦
          P.distinctVertEdge (hc.symm.trans (mem_edgeSetB_iff.mp hB).1))
      have hd2 : Disjoint (firstReturnStrip P α (edgeSetB P)) (infStrip P α) := by
        rw [infStrip_def, infEdgeA_def]
        exact disjoint_firstReturnStrip P hα0.le (disjoint_left.mpr fun _ hB hinf ↦
          P.distinctVertEdge (hinf.1.symm.trans (mem_edgeSetB_iff.mp hB).1))
      have hd3 : Disjoint S_diff (infStrip P α) := by
        rw [infStrip_def, infEdgeA_def]
        exact disjoint_firstReturnStrip P hα0.le (disjoint_left.mpr fun _ ⟨_, _, hnot⟩ ⟨_, hy⟩ ↦
          hnot (mem_extInfSet_iff.mp hy 1))
      have hsum_le : P.phaseMeasure (firstReturnStrip P α (edgeSetB P)) + P.phaseMeasure S_diff +
          (m : ℝ≥0∞) ≤ 3 := by
        rw [← hm_eq, ← measure_union hd1 (measurableSet_firstReturnStrip P hα0 hα hne
          ((measurableSet_singleton _).prod hdiff_fu.measurableSet)),
          ← measure_union (disjoint_union_left.mpr ⟨hd2, hd3⟩)
            (measurableSet_infStrip P hα0 hα hne)]
        refine (measure_mono (subset_univ _)).trans_eq ?_
        rw [P.phaseMeasure_apply, Subtype.coe_image_univ, P.systemDomain_def, Measure.prod_prod,
          Measure.count_univ, ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe,
          hcard, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, sub_zero,
          ENNReal.ofReal_one, mul_one, mul_one]; norm_num
      have hD_pos : 0 < P.phaseMeasure S_diff := by
        obtain ⟨_, _, hfwd, _⟩ := exists_uniform_return_bound_edgeSetAB P hα0 hα hne
        have hEm : MeasurableSet ({P.jumpTargetSquare} ×ˢ (extStepSet P α 0 \ extStepSet P α 1)) :=
          (measurableSet_singleton _).prod hdiff_fu.measurableSet
        have hEsub : {P.jumpTargetSquare} ×ˢ (extStepSet P α 0 \ extStepSet P α 1) ⊆ edgeSetAB P :=
          fun ⟨_, _⟩ ⟨hc, hy, _⟩ ↦ edgeSetA_subset_edgeSetAB P
            (mem_edgeSetA_iff.mpr ⟨hc, extStepSet_zero P α ▸ hy⟩)
        rw [phaseMeasure_firstReturnStrip_eq_lintegral P hα0 hα hne hEm hEsub]
        exact (by rw [count_prod_singleton_prod P]; exact hdiff_pos :
          0 < (Measure.count.prod volume)
            ({P.jumpTargetSquare} ×ˢ (extStepSet P α 0 \ extStepSet P α 1))).trans_le
          (by rw [← one_mul ((Measure.count.prod volume) _), ← setLIntegral_const]
              exact setLIntegral_mono' hEm fun q hq ↦ Nat.one_le_cast.mpr
                (hfwd q (edgeSetAB_subset_Ico P (hEsub hq)).2).1)
      have h1_le : (1 : ℝ≥0∞) + P.phaseMeasure S_diff + m ≤ 3 :=
        (add_le_add (add_le_add (one_le_phaseMeasure_firstReturnStrip_edgeSetB P hα0 hα hne)
          le_rfl) le_rfl).trans hsum_le
      have hlt : (m : ℝ≥0∞) < 2 := by
        by_contra! hge
        have h12 : (3 : ℝ≥0∞) ≤ 1 + (m : ℝ≥0∞) :=
          (by norm_num : (3 : ℝ≥0∞) = 1 + 2).le.trans (add_le_add le_rfl hge)
        exact (not_lt.mpr h1_le) (by
          simpa [add_assoc, add_comm] using ENNReal.add_lt_add_of_le_of_lt (by norm_num) h12 hD_pos)
      have hlt_nat : m < 2 := by exact_mod_cast hlt
      omega
    have hsky_area : (Measure.count.prod volume) (infSkyscraper P α) = 1 := by
      have hstrip_meas : P.phaseMeasure (infStrip P α) =
          (Measure.count.prod volume) (infSkyscraper P α) := by
        rw [infStrip_eq_preimage_infSkyscraper P hα0 hα hne,
          (measurePreserving_flowCoord P hα0.le).measure_preimage
            ((measurableSet_infSkyscraper P hα0 hα hne).prod MeasurableSet.univ).nullMeasurableSet,
          Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero,
          ENNReal.ofReal_one, mul_one, ← count_prod_eq_restrict_Ico
            (measurableSet_infSkyscraper P hα0 hα hne) (infSkyscraper_subset_Ico P α)]
      rw [← hstrip_meas, hm_eq, hm1, Nat.cast_one]
    have hbase_ae : (Measure.count.prod volume) (({c₃} ×ˢ J_base) \ infSkyscraper P α) = 0 := by
      have hpre_null : P.phaseMeasure (S_base \ infStrip P α) = 0 :=
        measure_mono_null (fun p ⟨hp1, hp2⟩ ↦ Or.inl ⟨hS_base_rec hp1, hp2⟩)
          (measure_symmDiff_eq_zero_iff.mpr (by rw [infStrip_def, infEdgeA_def]; exact hrec_ae))
      have hpre_eq : S_base \ infStrip P α =
          flowCoord P α ⁻¹' (((({c₃} ×ˢ J_base) \ infSkyscraper P α)) ×ˢ Ioo 0 δ) := by
        ext p; simp only [Set.mem_sdiff, mem_preimage, mem_prod, hS_base_pre,
          infStrip_eq_preimage_infSkyscraper P hα0 hα hne, mem_univ, and_true]; tauto
      have hm_diff : MeasurableSet (((({c₃} ×ˢ J_base) \ infSkyscraper P α)) ×ˢ Ioo 0 δ) :=
        (((measurableSet_singleton _).prod measurableSet_Ioo).diff
          (measurableSet_infSkyscraper P hα0 hα hne)).prod measurableSet_Ioo
      rw [hpre_eq,
        (measurePreserving_flowCoord P hα0.le).measure_preimage hm_diff.nullMeasurableSet,
        Measure.prod_prod, Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr
          (Ioo_subset_Ico_self.trans (Ico_subset_Ico_right
            (by linarith [min_le_left (1 / 4 : ℝ) (r_y / (4 * (α + 1)))]))),
        Real.volume_Ioo, sub_zero] at hpre_null
      rcases mul_eq_zero.mp hpre_null with h0 | h0
      · exact (count_prod_eq_restrict_Ico (((measurableSet_singleton _).prod measurableSet_Ioo).diff
          (measurableSet_infSkyscraper P hα0 hα hne))
          (sdiff_subset.trans (Set.prod_mono (subset_univ {c₃}) hJ_Ico))).trans h0
      · exact absurd h0 (ENNReal.ofReal_pos.mpr hδ).ne'
    have hiter_null (k : ℕ) :
        (Measure.count.prod volume)
          ((P.dissipativeEdgeMap α)^[k] '' ({c₃} ×ˢ J_base) \ infSkyscraper P α) = 0 := by
      induction k with
      | zero => simpa using hbase_ae
      | succ k ih =>
        have hstep_sub : (P.dissipativeEdgeMap α)^[k + 1] '' ({c₃} ×ˢ J_base) \ infSkyscraper P α ⊆
            P.dissipativeEdgeMap α ''
              (((P.dissipativeEdgeMap α)^[k] '' ({c₃} ×ˢ J_base)) \ infSkyscraper P α) := by
          rintro _ ⟨⟨q, hq, rfl⟩, hnot⟩; rw [Function.iterate_succ_apply']
          exact ⟨_, ⟨⟨q, hq, rfl⟩, fun hsky ↦ hnot (by
            have h := mapsTo_dissipativeEdgeMap_infSkyscraper P hα0 hα hne hsky
            rwa [← Function.iterate_succ_apply' (P.dissipativeEdgeMap α) k q] at h)⟩, rfl⟩
        refine measure_mono_null hstep_sub (count_prod_image_dissipativeEdgeMap_null P α
          (sdiff_subset.trans ?_) ih)
        cases k with
        | zero => simpa using Set.prod_mono (subset_univ {c₃}) hJ_Ico
        | succ _ =>
          rintro _ ⟨q, _, rfl⟩; rw [Function.iterate_succ_apply']
          exact ⟨trivial, dissipativeEdgeMap_snd P α _ ▸ Int.fract_nonneg _,
            dissipativeEdgeMap_snd P α _ ▸ Int.fract_lt_one _⟩
    obtain ⟨N', hN'⟩ := origamiEdgeInv_uniform_hitting_time Dynamics.Origami.trivial
      Dynamics.Origami.isConnected_trivial hα0 hα () (by linarith [hr_y]) hJ_sub
    let S_fin : Set (Sq × ℝ) :=
      ⋃ k ∈ Finset.Icc 1 (max 1 N'), (P.dissipativeEdgeMap α)^[k] '' ({c₃} ×ˢ J_base)
    have hS_fin_step (k : ℕ) :
        HasFiniteIntervalUnionFibers P ((P.dissipativeEdgeMap α)^[k] '' ({c₃} ×ˢ J_base)) := by
      induction k with
      | zero =>
        simpa using HasFiniteIntervalUnionFibers.singleton_prod (P := P) c₃
          (IsFiniteIntervalUnion.single ordConnected_Ioo hJ_Ico)
      | succ k ih =>
        rw [show (P.dissipativeEdgeMap α)^[k + 1] '' ({c₃} ×ˢ J_base) =
            P.dissipativeEdgeMap α '' ((P.dissipativeEdgeMap α)^[k] '' ({c₃} ×ˢ J_base)) from by
          ext r; simp only [mem_image, Function.iterate_succ_apply']
          exact ⟨fun ⟨q, hq, hqr⟩ ↦ ⟨_, ⟨q, hq, rfl⟩, hqr⟩,
            fun ⟨_, ⟨q, hq, rfl⟩, hqr⟩ ↦ ⟨q, hq, hqr⟩⟩]
        exact hasFiniteIntervalUnionFibers_image_dissipativeEdgeMap P α ih
    have hS_fin_fib : HasFiniteIntervalUnionFibers P S_fin :=
      HasFiniteIntervalUnionFibers.biUnion_finset _ fun k _ ↦ hS_fin_step k
    have hS_fin_ge : 1 ≤ (Measure.count.prod volume) S_fin := by
      have hcover : Ico (0 : ℝ) 1 ⊆ ⋃ c : Sq, Prod.mk c ⁻¹' S_fin := fun y hy ↦ by
        obtain ⟨k, hk1, hkN, hk_hit⟩ := hN' () y hy
        let y' := ((origamiEdgeInv Dynamics.Origami.trivial α)^[k] ((), y)).2
        have hy_back : ((P.dissipativeEdgeMap α)^[k] (c₃, y')).2 = y := by
          rw [dissipativeEdgeMap_iterate_snd P α k (hJ_Ico hk_hit.2)]
          exact congrArg Prod.snd (origamiEdgeMap_iterate_origamiEdgeInv_iterate
            Dynamics.Origami.trivial α k (p := ((), y)) hy)
        exact mem_iUnion.mpr ⟨_, mem_iUnion₂.mpr ⟨k, Finset.mem_Icc.mpr
          ⟨hk1, hkN.trans (le_max_right _ _)⟩, ⟨(c₃, y'), ⟨rfl, hk_hit.2⟩,
            Prod.ext rfl hy_back⟩⟩⟩
      calc (1 : ℝ≥0∞) = volume (Ico (0 : ℝ) 1) := by
            rw [Real.volume_Ico, sub_zero, ENNReal.ofReal_one]
        _ ≤ volume (⋃ c : Sq, Prod.mk c ⁻¹' S_fin) := measure_mono hcover
        _ ≤ ∑ c : Sq, volume (Prod.mk c ⁻¹' S_fin) := measure_iUnion_fintype_le _ _
        _ = (Measure.count.prod volume) S_fin := by
          rw [Measure.prod_apply hS_fin_fib.measurableSet, lintegral_count, tsum_fintype]
    have hS_fin_ae : S_fin =ᵐ[Measure.count.prod volume] infSkyscraper P α := by
      have hS_fin_null : (Measure.count.prod volume) (S_fin \ infSkyscraper P α) = 0 := by
        rw [show S_fin \ infSkyscraper P α = ⋃ k ∈ Finset.Icc 1 (max 1 N'),
            ((P.dissipativeEdgeMap α)^[k] '' ({c₃} ×ˢ J_base) \ infSkyscraper P α) from by
          ext r; simp only [Set.mem_sdiff, S_fin, mem_iUnion, exists_prop]
          exact ⟨fun ⟨⟨k, hk, hr⟩, hnot⟩ ↦ ⟨k, hk, hr, hnot⟩,
            fun ⟨k, hk, hr, hnot⟩ ↦ ⟨⟨k, hk, hr⟩, hnot⟩⟩]
        exact (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun k _ ↦ hiter_null k
      have hfin_ae : S_fin =ᵐ[Measure.count.prod volume] S_fin ∩ infSkyscraper P α :=
        measure_symmDiff_eq_zero_iff.mp (measure_mono_null (fun q hq ↦ by
          rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          exacts [⟨h1, fun hi ↦ h2 ⟨h1, hi⟩⟩, (h2 h1.1).elim]) hS_fin_null)
      exact hfin_ae.trans (ae_eq_of_subset_of_measure_ge inter_subset_right
        (hsky_area ▸ hS_fin_ge.trans_eq (measure_congr hfin_ae))
        (hS_fin_fib.measurableSet.inter
          (measurableSet_infSkyscraper P hα0 hα hne)).nullMeasurableSet
        (by rw [hsky_area]; exact ENNReal.one_ne_top))
    have hrec_fin_ae : { p : P.SystemDomain | origamiBackwardStep P.origami α p.1 ∈ S_fin } =ᵐ[
        P.phaseMeasure] P.recurrentSet α := by
      have hprod_ae : S_fin ×ˢ (univ : Set ℝ) =ᵐ[
          (Measure.count.prod (volume.restrict (Ico (0 : ℝ) 1))).prod (volume.restrict (Ico 0 1))]
          infSkyscraper P α ×ˢ (univ : Set ℝ) := by
        refine measure_symmDiff_eq_zero_iff.mp ?_
        rw [show symmDiff (S_fin ×ˢ (univ : Set ℝ)) (infSkyscraper P α ×ˢ (univ : Set ℝ)) =
            (symmDiff S_fin (infSkyscraper P α)) ×ˢ univ from by
          ext ⟨q, x⟩; simp only [mem_symmDiff, mem_prod, mem_univ, and_true],
          Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero,
          ENNReal.ofReal_one, mul_one, ← count_prod_eq_restrict_Ico
            (hS_fin_fib.measurableSet.symmDiff (measurableSet_infSkyscraper P hα0 hα hne))
            (fun _ h ↦ h.elim (fun h1 ↦ hS_fin_fib.subset_Ico h1.1)
              (fun h2 ↦ infSkyscraper_subset_Ico P α h2.1)),
          measure_symmDiff_eq_zero_iff.mpr hS_fin_ae]
      rw [show { p : P.SystemDomain | origamiBackwardStep P.origami α p.1 ∈ S_fin } =
          flowCoord P α ⁻¹' (S_fin ×ˢ univ) from by ext p; simp [flowCoord_def]]
      have h_inf_eq : flowCoord P α ⁻¹' (infSkyscraper P α ×ˢ (univ : Set ℝ)) =ᵐ[P.phaseMeasure]
          firstReturnStrip P α ({P.jumpTargetSquare} ×ˢ extInfSet P α) := by
        rw [← infStrip_eq_preimage_infSkyscraper P hα0 hα hne, infStrip_def, infEdgeA_def]
      exact (((measurePreserving_flowCoord P hα0.le).quasiMeasurePreserving.preimage_ae_eq
        hprod_ae).trans h_inf_eq).trans hrec_ae.symm
    have hpoly_rec : P.IsSlopePolygonUnion α (P.recurrentSet α) :=
      (isExactSlopePolygonUnion_backwardStep_preimage P α hS_fin_fib).isSlopePolygonUnion.congr_ae
        hrec_fin_ae
    refine ⟨hpoly_rec, ?_⟩
    rw [← compl_compl (P.transientSet α), ← DissipativeSystem.recurrentSet_def]
    exact hpoly_rec.compl

/-- On the 3-square L-surface (`Dynamics.lShapeRegion`), the extension process stabilizes in
finitely many steps up to measure `0`, so both `P.recurrentSet α` and `P.transientSet α` are
finite unions of slope-`α` polygons for every positive irrational slope `α`. -/
theorem lSurface_extension_finite (P : DissipativeSystem Dynamics.lShapeRegion.squares)
    (hne : P.openBarrierSet.Nonempty) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) :
    P.IsSlopePolygonUnion α (P.recurrentSet α) ∧ P.IsSlopePolygonUnion α (P.transientSet α) :=
  threeSquare_extension_finite P (by rw [Fintype.card_coe, Dynamics.lShapeRegion_squares]; decide)
    hne hα0 hα

end LSurfaceTermination

section SeamGluingSharpness

private lemma phaseMeasure_flowCoord_slice_eq_volume {Sq : Type*} [Finite Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq) {α : ℝ} (hα : 0 ≤ α) (c₀ : Sq)
    {A : Set (ℝ × ℝ)} (hAm : MeasurableSet A) (hA : A ⊆ Ico 0 1 ×ˢ Ico 0 1) :
    P.phaseMeasure (flowCoord P α ⁻¹' { qx | qx.1.1 = c₀ ∧ (qx.1.2, qx.2) ∈ A }) = volume A := by
  let W : Set ((Sq × ℝ) × ℝ) := { qx | qx.1.1 = c₀ ∧ (qx.1.2, qx.2) ∈ A }
  have hWm : MeasurableSet W :=
    ((measurableSet_singleton c₀).preimage (measurable_fst.comp measurable_fst)).inter
      (hAm.preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  rw [(measurePreserving_flowCoord P hα).measure_preimage hWm.nullMeasurableSet,
    Measure.prod_apply hWm,
    lintegral_prod _ (measurable_measure_prodMk_left hWm).aemeasurable, lintegral_count,
    tsum_eq_single c₀ (fun c hc ↦ by
      have hemp (u : ℝ) : Prod.mk (c, u) ⁻¹' W = ∅ :=
        eq_empty_of_forall_notMem fun _ hx ↦ hc hx.1
      simp [hemp])]
  have hslice (u : ℝ) : Prod.mk (c₀, u) ⁻¹' W = Prod.mk u ⁻¹' A := by ext x; simp [W]
  have hres (u : ℝ) : (volume.restrict (Ico (0 : ℝ) 1)) (Prod.mk u ⁻¹' A) =
      volume (Prod.mk u ⁻¹' A) := by
    rw [Measure.restrict_apply (measurable_prodMk_left hAm),
      inter_eq_left.mpr (show Prod.mk u ⁻¹' A ⊆ Ico 0 1 from fun _ hx ↦ (hA hx).2)]
  simp_rw [hslice, hres]
  rw [Measure.volume_eq_prod, Measure.prod_apply hAm, ← lintegral_indicator measurableSet_Ico]
  refine lintegral_congr fun u ↦ ?_
  by_cases hu : u ∈ Ico (0 : ℝ) 1
  · simp [hu]
  · have hemp : Prod.mk u ⁻¹' A = ∅ := eq_empty_of_forall_notMem fun _ hx ↦ hu (hA hx).1
    simp [hu, hemp]

/-- Sharpness witness for horizontal seam gluing in `IsSlopePolygonUnion`: whenever `σb c₀ ≠ c₀`
and `0 < α`, a single atomic square `{ p : P.SystemDomain | p.1.1 = c₀ }` is not a finite union
of horizontal-seam-glued slope-`α` polygons (even up to `phaseMeasure`-null sets), confirming that
`IsSlopePolygonUnion` genuinely forbids horizontal boundary seams. -/
theorem not_isSlopePolygonUnion_single_square {Sq : Type*} [Finite Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq) {α : ℝ} (hα : 0 < α)
    {c₀ : Sq} (hσb : P.origami.σb c₀ ≠ c₀) :
    ¬ P.IsSlopePolygonUnion α { p : P.SystemDomain | p.1.1 = c₀ } := by
  classical
  rintro ⟨m, c, Ix, Iy, hord, hae⟩
  let S : Set P.SystemDomain := { p | p.1.1 = c₀ }
  let P_union : Set P.SystemDomain := ⋃ k : Fin m, P.slopeStrip α (c k) (Ix k) (Iy k)
  let δ : ℝ := min (1 / 2) (1 / (4 * α))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hαδ : α * δ ≤ 1 / 4 := (mul_le_mul_of_nonneg_left (min_le_right _ _) hα.le).trans_eq
    (by field_simp)
  let T_below : Set (ℝ × ℝ) :=
    { ux | ux.2 ∈ Ioo 0 δ ∧ 1 - 2 * α * ux.2 < ux.1 ∧ ux.1 < 1 - α * ux.2 }
  let T_above : Set (ℝ × ℝ) :=
    { ux | ux.2 ∈ Ioo 0 δ ∧ 1 - α * ux.2 < ux.1 ∧ ux.1 < 1 }
  have hT_below_open : IsOpen T_below := (isOpen_Ioo.preimage continuous_snd).inter
    ((isOpen_lt (continuous_const.sub (continuous_const.mul continuous_snd)) continuous_fst).inter
      (isOpen_lt continuous_fst (continuous_const.sub (continuous_const.mul continuous_snd))))
  have hT_above_open : IsOpen T_above := (isOpen_Ioo.preimage continuous_snd).inter
    ((isOpen_lt (continuous_const.sub (continuous_const.mul continuous_snd)) continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const))
  have hT_below_sub : T_below ⊆ Ico 0 1 ×ˢ Ico 0 1 := fun ⟨_, x⟩ ⟨⟨hx0, hxδ⟩, h1, h2⟩ ↦ by
    have hαx : α * x ≤ 1 / 4 := (mul_le_mul_of_nonneg_left hxδ.le hα.le).trans hαδ
    exact ⟨⟨by linarith, by linarith [mul_pos hα hx0]⟩, ⟨hx0.le, by linarith⟩⟩
  have hT_above_sub : T_above ⊆ Ico 0 1 ×ˢ Ico 0 1 := fun ⟨_, x⟩ ⟨⟨hx0, hxδ⟩, h1, h2⟩ ↦ by
    have hαx : α * x ≤ 1 / 4 := (mul_le_mul_of_nonneg_left hxδ.le hα.le).trans hαδ
    exact ⟨⟨by linarith, h2⟩, ⟨hx0.le, by linarith⟩⟩
  let R (k : Fin m) : Set (ℝ × ℝ) := if c k = c₀ then Iy k ×ˢ Ix k else ∅
  let R_int (k : Fin m) : Set (ℝ × ℝ) :=
    if c k = c₀ then interior (Iy k) ×ˢ interior (Ix k) else ∅
  let U : Set (ℝ × ℝ) := ⋃ k : Fin m, R k
  let U_int : Set (ℝ × ℝ) := ⋃ k : Fin m, R_int k
  have hUm : MeasurableSet U := MeasurableSet.iUnion fun k ↦ by
    dsimp only [R]; split_ifs
    exacts [(hord k).2.measurableSet.prod (hord k).1.measurableSet, MeasurableSet.empty]
  have hU_int_open : IsOpen U_int := isOpen_iUnion fun k ↦ by
    dsimp only [R_int]; split_ifs; exacts [isOpen_interior.prod isOpen_interior, isOpen_empty]
  have hU_diff_null : volume (U \ U_int) = 0 := by
    refine measure_mono_null (fun ux ⟨huxU, hux_not⟩ ↦ ?_)
      (measure_iUnion_null (s := fun k : Fin m ↦ R k \ R_int k) fun k ↦ ?_)
    · obtain ⟨k, hk⟩ := mem_iUnion.mp huxU
      exact mem_iUnion.mpr ⟨k, hk, fun hki ↦ hux_not (mem_iUnion.mpr ⟨k, hki⟩)⟩
    · dsimp only [R, R_int]; split_ifs
      · refine measure_mono_null (fun ⟨u, x⟩ ⟨⟨hu, hx⟩, hnot⟩ ↦ ?_) (measure_union_null
          (by rw [Measure.volume_eq_prod, Measure.prod_prod,
                volume_sdiff_interior_ordConnected (hord k).2, zero_mul] :
              volume ((Iy k \ interior (Iy k)) ×ˢ (univ : Set ℝ)) = 0)
          (by rw [Measure.volume_eq_prod, Measure.prod_prod,
                volume_sdiff_interior_ordConnected (hord k).1, mul_zero] :
              volume ((univ : Set ℝ) ×ˢ (Ix k \ interior (Ix k))) = 0))
        by_cases hu_int : u ∈ interior (Iy k)
        · exact Or.inr ⟨trivial, hx, fun hx_int ↦ hnot ⟨hu_int, hx_int⟩⟩
        · exact Or.inl ⟨⟨hu, hu_int⟩, trivial⟩
      · simp
  have hmem_P_iff (p : P.SystemDomain) (hc₀ : (flowCoord P α p).1.1 = c₀) :
      p ∈ P_union ↔ ((flowCoord P α p).1.2, (flowCoord P α p).2) ∈ U := by
    simp only [P_union, U, R, mem_iUnion, DissipativeSystem.mem_slopeStrip_iff, flowCoord_def]
      at hc₀ ⊢
    refine ⟨fun ⟨k, hx, hc, hy⟩ ↦ ⟨k, by simp [hc.symm.trans hc₀, hy, hx]⟩, fun ⟨k, hk⟩ ↦ ?_⟩
    by_cases hck : c k = c₀
    · simp only [hck, ↓reduceIte] at hk; exact ⟨k, hk.2, hc₀.trans hck.symm, hk.1⟩
    · simp [hck] at hk
  have hS_of_below {p : P.SystemDomain} (hc₀ : (flowCoord P α p).1.1 = c₀)
      (hb : ((flowCoord P α p).1.2, (flowCoord P α p).2) ∈ T_below) : p ∈ S := by
    rw [flowCoord_def] at hc₀ hb
    have hαx : α * p.1.2.1 ≤ 1 / 4 := (mul_le_mul_of_nonneg_left hb.1.2.le hα.le).trans hαδ
    have hfl0 : ⌊(origamiBackwardStep P.origami α p.1).2 + α * p.1.2.1⌋ = 0 :=
      Int.floor_eq_zero_iff.mpr ⟨by linarith [hb.2.1], by linarith [hb.2.2]⟩
    have hp1 : p.1.1 = (P.origami.σb ^ ⌊(origamiBackwardStep P.origami α p.1).2 +
        α * p.1.2.1⌋.toNat) (origamiBackwardStep P.origami α p.1).1 := by
      have hp_eq := (flowUnstraighten_flowCoord P α p).symm
      rw [flowCoord_def, flowUnstraighten_def] at hp_eq; exact congrArg Prod.fst hp_eq
    rw [hfl0, Int.toNat_zero, pow_zero, Equiv.Perm.one_apply] at hp1; exact hp1.trans hc₀
  have hnotS_of_above {p : P.SystemDomain} (hc₀ : (flowCoord P α p).1.1 = c₀)
      (ha : ((flowCoord P α p).1.2, (flowCoord P α p).2) ∈ T_above) : p ∉ S := by
    rw [flowCoord_def] at hc₀ ha
    have hαx : α * p.1.2.1 ≤ 1 / 4 := (mul_le_mul_of_nonneg_left ha.1.2.le hα.le).trans hαδ
    have hfl1 : ⌊(origamiBackwardStep P.origami α p.1).2 + α * p.1.2.1⌋ = 1 :=
      Int.floor_eq_iff.mpr ⟨by norm_num; linarith [ha.2.1], by norm_num; linarith [ha.2.2]⟩
    have hp1 : p.1.1 = (P.origami.σb ^ ⌊(origamiBackwardStep P.origami α p.1).2 +
        α * p.1.2.1⌋.toNat) (origamiBackwardStep P.origami α p.1).1 := by
      have hp_eq := (flowUnstraighten_flowCoord P α p).symm
      rw [flowCoord_def, flowUnstraighten_def] at hp_eq; exact congrArg Prod.fst hp_eq
    rw [hfl1, show (1 : ℤ).toNat = 1 from rfl, pow_one, hc₀] at hp1
    exact fun hpS ↦ hσb (hp1.symm.trans hpS)
  have hsymm0 : P.phaseMeasure (symmDiff S P_union) = 0 := measure_symmDiff_eq_zero_iff.mpr hae
  have hTabove_U0 : volume (T_above ∩ U) = 0 := by
    rw [← phaseMeasure_flowCoord_slice_eq_volume P hα.le c₀ (hT_above_open.measurableSet.inter hUm)
      (inter_subset_left.trans hT_above_sub)]
    exact measure_mono_null (fun p ⟨hc₀, ha, hU⟩ ↦ Or.inr
      ⟨(hmem_P_iff p hc₀).mpr hU, hnotS_of_above hc₀ ha⟩) hsymm0
  have hTbelow_U0 : volume (T_below \ U) = 0 := by
    rw [← phaseMeasure_flowCoord_slice_eq_volume P hα.le c₀ (hT_below_open.measurableSet.diff hUm)
      (sdiff_subset.trans hT_below_sub)]
    exact measure_mono_null (fun p ⟨hc₀, hb, hnotU⟩ ↦ Or.inl
      ⟨hS_of_below hc₀ hb, fun hpP ↦ hnotU ((hmem_P_iff p hc₀).mp hpP)⟩) hsymm0
  have hTabove_disj (k : Fin m) (hck : c k = c₀) :
      T_above ∩ (interior (Iy k) ×ˢ interior (Ix k)) = ∅ := by
    have hvol0 : volume (T_above ∩ (interior (Iy k) ×ˢ interior (Ix k))) = 0 :=
      measure_mono_null (Set.inter_subset_inter Subset.rfl fun ux hux ↦
        mem_iUnion.mpr ⟨k, by simp [R, hck, interior_subset hux.1, interior_subset hux.2]⟩)
        hTabove_U0
    exact (hT_above_open.inter (isOpen_interior.prod isOpen_interior)).measure_eq_zero_iff
      (μ := volume) |>.mp hvol0
  have hbound_k (k : Fin m) (hck : c k = c₀) {u x : ℝ} (hu : u ∈ interior (Iy k))
      (hx : x ∈ interior (Ix k) ∩ Ioo 0 δ) (hu1 : u < 1) :
      u ≤ 1 - α * sSup (interior (Ix k) ∩ Ioo 0 δ) := by
    by_contra! hgt
    have hlt : (1 - u) / α < sSup (interior (Ix k) ∩ Ioo 0 δ) := (div_lt_iff₀ hα).mpr (by linarith)
    obtain ⟨x', hx', hxx'⟩ := exists_lt_of_lt_csSup ⟨x, hx⟩ hlt
    have h1 : 1 - α * x' < u := by have := (div_lt_iff₀ hα).mp hxx'; linarith
    exact Set.eq_empty_iff_forall_notMem.mp (hTabove_disj k hck) (u, x')
      ⟨⟨hx'.2, h1, hu1⟩, hu, hx'.1⟩
  have hTbelow_Uint0 : volume (T_below \ U_int) = 0 := measure_mono_null (fun ux ⟨hb, hnot⟩ ↦ by
    by_cases hU : ux ∈ U; exacts [Or.inr ⟨hU, hnot⟩, Or.inl ⟨hb, hU⟩])
    (measure_union_null hTbelow_U0 hU_diff_null)
  let F : Set ℝ := (Finset.univ.image fun k : Fin m ↦ sSup (interior (Ix k) ∩ Ioo 0 δ) : Set ℝ)
  have hF0 : volume F = 0 := (Finset.finite_toSet _).measure_zero volume
  have hslice_pos : ∀ x ∈ Ioo 0 δ \ F,
      0 < volume ((fun u : ℝ ↦ (u, x)) ⁻¹' (T_below \ U_int)) := by
    intro x ⟨hx0δ, hxF⟩
    let Sx : Finset ℝ := insert (1 - 2 * α * x)
      ((Finset.univ.filter fun k : Fin m ↦ c k = c₀ ∧ x ∈ interior (Ix k)).image
        fun k ↦ 1 - α * sSup (interior (Ix k) ∩ Ioo 0 δ))
    have hSx_ne : Sx.Nonempty := ⟨1 - 2 * α * x, Finset.mem_insert_self _ _⟩
    let M := Sx.max' hSx_ne
    have hM_lt : M < 1 - α * x := (Finset.max'_lt_iff Sx hSx_ne).mpr fun y hy ↦ by
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · linarith [mul_pos hα hx0δ.1]
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy'
        have hx_le : x ≤ sSup (interior (Ix k) ∩ Ioo 0 δ) :=
          le_csSup ⟨δ, fun _ hz ↦ hz.2.2.le⟩ ⟨(Finset.mem_filter.mp hk).2.2, hx0δ⟩
        have hx_ne : x ≠ sSup (interior (Ix k) ∩ Ioo 0 δ) := fun heq ↦ hxF <| by
          simp only [F, Finset.coe_image, Finset.coe_univ, image_univ, mem_range]; exact ⟨k,
            heq.symm⟩
        linarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne hx_le hx_ne) hα]
    have hIoo_sub : Ioo M (1 - α * x) ⊆ (fun u : ℝ ↦ (u, x)) ⁻¹' (T_below \ U_int) := by
      intro u hu
      refine ⟨⟨hx0δ, lt_of_le_of_lt (Finset.le_max' Sx _ (Finset.mem_insert_self _ _)) hu.1, hu.2⟩,
        fun hUint ↦ ?_⟩
      obtain ⟨k, hk⟩ := mem_iUnion.mp hUint; dsimp only [R_int] at hk
      by_cases hck : c k = c₀
      · simp only [hck, ↓reduceIte] at hk
        have hMk : 1 - α * sSup (interior (Ix k) ∩ Ioo 0 δ) ≤ M := Finset.le_max' Sx _
          (Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hck, hk.2⟩, rfl⟩))
        have hle := hbound_k k hck hk.1 ⟨hk.2, hx0δ⟩ (by linarith [hu.2, mul_pos hα hx0δ.1])
        linarith [hu.1]
      · simp [hck] at hk
    exact (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hM_lt) :
      0 < volume (Ioo M (1 - α * x))).trans_le (measure_mono hIoo_sub)
  have hDiff_m : MeasurableSet (T_below \ U_int) :=
    hT_below_open.measurableSet.diff hU_int_open.measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hDiff_m] at hTbelow_Uint0
  have hIoo_diff0 : volume (Ioo 0 δ \ F) = 0 := measure_mono_null (fun x hx ↦ (hslice_pos x hx).ne')
    (ae_iff.mp ((lintegral_eq_zero_iff (measurable_measure_prodMk_right hDiff_m)).mp hTbelow_Uint0))
  have hIoo0 : volume (Ioo 0 δ) = 0 := measure_mono_null (fun x hx ↦ by
    by_cases hxF : x ∈ F; exacts [Or.inr hxF, Or.inl ⟨hx, hxF⟩]) (measure_union_null hIoo_diff0 hF0)
  rw [Real.volume_Ioo, sub_zero] at hIoo0
  exact (ENNReal.ofReal_pos.mpr hδ_pos).ne' hIoo0

end SeamGluingSharpness

end Papers.arxiv_2404_00078
