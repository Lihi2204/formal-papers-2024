module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Bringmann, Kasper Green Larsen, André
   Nusser, Eva Rotenberg, Yanheng Wang, "Approximating Klee's Measure Problem and a Lower Bound
   for Union Volume Estimation", arXiv:2410.00996, https://arxiv.org/abs/2410.00996. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00996.CrudeApprox
public import Papers.arxiv_2410_00996.Defs

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Section 6: Unit-Cube Blow-Up Embedding and Continuous Union Query Semantics

This module formalizes the geometric blow-up properties of Section 6 (`main-arxiv.tex:780-789`)
and the continuous union volume query execution model for `arXiv:2410.00996`:

* The unit-cube blow-up embedding `φ(x) = ∏_k [x_k, x_k + 1]` satisfying all three properties in
  Section 6: `Vol(φ(X)) = |X|` (`volume_unitCubeBlowUp`), uniform-sampling pushforward
  (`map_uniform_unitCubeBlowUp`), and discrete-box correspondence
  (`unitCubeBlowUp_discreteBox_eq_box`).
* The 2D blow-up `blowUp2D` mapping finite nonempty lattice sets in `ℤ^2` to equiponderous
  axis-aligned polygons in `ℝ^2` with exact 4-neighbor containment characterization
  (`mem_blowUp2D_iff_four`).
* Continuous union volume query execution semantics (`uniformOnSet`, `continuousSampleMeasure`,
  `continuousExecPrefix`, `continuousExecFinish`, `SolvesContinuousUnionVolume`) and Borel
  measurability of query commands, responses, and execution transcripts.

## Main definitions

* `Papers.arxiv_2410_00996.toVec2`, `blowUp2D`: 2D unit-cube blow-up of finite subsets of `ℤ^2`.
* `Papers.arxiv_2410_00996.uniformOnSet`, `ContinuousSampleDraw`, `continuousSampleMeasure`,
  `continuousAnswerCmd`, `continuousExecPrefix`, `continuousExecFinish`,
  `SolvesContinuousUnionVolume`: continuous union volume query semantics.

## Main results

* `Papers.arxiv_2410_00996.volume_unitCubeBlowUp`: `Vol(φ(X)) = |X|` (`main-arxiv.tex:784`).
* `Papers.arxiv_2410_00996.map_uniform_unitCubeBlowUp`: uniform-sampling correspondence
  (`main-arxiv.tex:785`).
* `Papers.arxiv_2410_00996.unitCubeBlowUp_discreteBox_eq_box`: discrete boxes blow up to
  continuous boxes (`main-arxiv.tex:786`).
* `Papers.arxiv_2410_00996.isAxisAlignedPolygon2D_blowUp2D`, `areEquiponderous_blowUp2D`,
  `mem_blowUp2D_iff_four`: 2D polygon and 4-neighbor containment properties.
* `Papers.arxiv_2410_00996.measurable_continuousExecPrefix`, `measurable_continuousExecFinish`:
  Borel measurability of continuous adaptive query executions.
-/

public section

namespace Papers.arxiv_2410_00996

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal BigOperators

/-! ## Section 6: Unit-Cube Blow-Up Embedding (`main-arxiv.tex:780-789`) -/

/-- Every closed unit cube `unitCubeAt z` is Borel measurable. -/
theorem measurableSet_unitCubeAt {d : ℕ} (z : Fin d → ℤ) :
    MeasurableSet (unitCubeAt z) := by
  rw [unitCubeAt_eq_box_toSet]
  exact Box.measurableSet_toSet _

/-- Every closed unit cube `unitCubeAt z` has Lebesgue volume `1`. -/
theorem volume_unitCubeAt {d : ℕ} (z : Fin d → ℤ) :
    volume (unitCubeAt z) = 1 := by
  rw [unitCubeAt_eq_box_toSet, Box.volume_toSet]
  simp

/-- Distinct lattice unit cubes overlap only on a lower-dimensional face of Lebesgue measure `0`. -/
theorem volume_unitCubeAt_inter_zero {d : ℕ} {z₁ z₂ : Fin d → ℤ} (hne : z₁ ≠ z₂) :
    volume (unitCubeAt z₁ ∩ unitCubeAt z₂) = 0 := by
  have hex : ∃ k : Fin d, z₁ k ≠ z₂ k := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  rcases hex with ⟨k, hk⟩
  suffices hlt_case : ∀ a b : Fin d → ℤ, a k < b k →
      volume (unitCubeAt a ∩ unitCubeAt b) = 0 by
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · exact hlt_case z₁ z₂ hlt
    · rw [Set.inter_comm]; exact hlt_case z₂ z₁ hgt
  intro a b hab
  let S : Set (Fin d → ℝ) := Set.univ.pi fun j ↦
    if j = k then Set.Icc (b k : ℝ) (b k : ℝ) else Set.Icc (a j : ℝ) ((a j : ℝ) + 1)
  have hsub : unitCubeAt a ∩ unitCubeAt b ⊆ S := by
    intro x ⟨hx1, hx2⟩ j _
    have h1 := mem_unitCubeAt_iff.mp hx1 j
    have h2 := mem_unitCubeAt_iff.mp hx2 j
    by_cases hjk : j = k
    · subst hjk
      have habR : (a j : ℝ) + 1 ≤ (b j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hab
      simp only [↓reduceIte, Set.mem_Icc]
      exact ⟨h2.1, h1.2.trans habR⟩
    · simp only [hjk, ↓reduceIte, Set.mem_Icc]
      exact h1
  have hS0 : volume S = 0 := by
    rw [MeasureTheory.volume_pi_pi]
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    simp
  exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans_eq hS0)

/-- Every finite blow-up `unitCubeBlowUp X` is Borel measurable. -/
theorem measurableSet_unitCubeBlowUp {d : ℕ} (X : Finset (Fin d → ℤ)) :
    MeasurableSet (unitCubeBlowUp X) := by
  have heq : unitCubeBlowUp X = ⋃ z ∈ X, unitCubeAt z := by
    ext x; simp [mem_unitCubeBlowUp_iff]
  rw [heq]
  exact MeasurableSet.biUnion X.countable_toSet fun z _ ↦ measurableSet_unitCubeAt z

/-- Lebesgue measure on `A ∩ unitCubeBlowUp X` splits additively across cubes `z ∈ X`. -/
theorem volume_inter_unitCubeBlowUp {d : ℕ} (X : Finset (Fin d → ℤ))
    {A : Set (Fin d → ℝ)} (hA : MeasurableSet A) :
    volume (A ∩ unitCubeBlowUp X) = ∑ z ∈ X, volume (A ∩ unitCubeAt z) := by
  classical
  induction X using Finset.induction_on with
  | empty =>
      have hempty : unitCubeBlowUp (∅ : Finset (Fin d → ℤ)) = ∅ := by
        ext x; simp [mem_unitCubeBlowUp_iff]
      rw [hempty]; simp
  | insert z s hz ih =>
      have hunion : A ∩ unitCubeBlowUp (insert z s) =
          (A ∩ unitCubeAt z) ∪ (A ∩ unitCubeBlowUp s) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_union, mem_unitCubeBlowUp_iff, Finset.mem_insert,
          exists_eq_or_imp]
        tauto
      have hinter0 : volume ((A ∩ unitCubeAt z) ∩ (A ∩ unitCubeBlowUp s)) = 0 := by
        have hsub : (A ∩ unitCubeAt z) ∩ (A ∩ unitCubeBlowUp s) ⊆
            ⋃ w ∈ s, unitCubeAt z ∩ unitCubeAt w := by
          intro x ⟨⟨_, hxz⟩, ⟨_, hxs⟩⟩
          rcases mem_unitCubeBlowUp_iff.mp hxs with ⟨w, hws, hxw⟩
          exact Set.mem_iUnion₂.mpr ⟨w, hws, hxz, hxw⟩
        have hle : volume (⋃ w ∈ s, unitCubeAt z ∩ unitCubeAt w) ≤
            ∑ w ∈ s, volume (unitCubeAt z ∩ unitCubeAt w) :=
          measure_biUnion_finset_le s (fun w ↦ unitCubeAt z ∩ unitCubeAt w)
        have hsum0 : (∑ w ∈ s, volume (unitCubeAt z ∩ unitCubeAt w)) = 0 := by
          refine Finset.sum_eq_zero fun w hw ↦ ?_
          exact volume_unitCubeAt_inter_zero (fun h ↦ hz (h ▸ hw))
        exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans (hle.trans_eq hsum0))
      have hadd := measure_union_add_inter (μ := volume) (s := A ∩ unitCubeAt z)
        (hA.inter (measurableSet_unitCubeBlowUp s))
      rw [hinter0, add_zero] at hadd
      rw [hunion, hadd, ih, Finset.sum_insert hz]

/-- **Section 6, Bullet 1 (`main-arxiv.tex:784`)**: `Vol(φ(X)) = |X|` for every finite
`X ⊆ ℤ^d`. -/
theorem volume_unitCubeBlowUp {d : ℕ} (X : Finset (Fin d → ℤ)) :
    volume (unitCubeBlowUp X) = (X.card : ℝ≥0∞) := by
  have h := volume_inter_unitCubeBlowUp X MeasurableSet.univ
  simp only [Set.univ_inter, volume_unitCubeAt, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact h

/-- **Section 6, Bullet 2 (`main-arxiv.tex:785`)**: Sampling `z ∈ X` uniformly and then adding an
independent uniform offset `u ∈ [0, 1]^d` produces the uniform probability measure on `φ(X)`. -/
theorem map_uniform_unitCubeBlowUp {d : ℕ} {X : Finset (Fin d → ℤ)} (hX : X.Nonempty) :
    let μX : Measure (Fin d → ℤ) := (X.card : ℝ≥0∞)⁻¹ • ∑ z ∈ X, Measure.dirac z
    let μU : Measure (Fin d → ℝ) :=
      Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure 0 1
    (μX.prod μU).map (fun p : (Fin d → ℤ) × (Fin d → ℝ) ↦ fun k ↦ (p.1 k : ℝ) + p.2 k) =
      (volume (unitCubeBlowUp X))⁻¹ • volume.restrict (unitCubeBlowUp X) := by
  intro μX μU
  have hμX_prob : IsProbabilityMeasure μX := by
    refine ⟨?_⟩
    rw [_root_.smul_apply, smul_eq_mul]
    have hsum : ∀ S : Finset (Fin d →
      ℤ), (∑ z ∈ S, Measure.dirac z) Set.univ = (S.card : ℝ≥0∞) := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert z s hz ih =>
          rw [Finset.sum_insert hz, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
            Set.indicator_univ, Pi.one_apply, ih, Finset.card_insert_of_notMem hz, Nat.cast_add,
            Nat.cast_one, add_comm]
    rw [hsum X]
    exact ENNReal.inv_mul_cancel (Nat.cast_pos.mpr hX.card_pos).ne' (ENNReal.natCast_ne_top _)
  let f : (Fin d → ℤ) × (Fin d → ℝ) → (Fin d → ℝ) := fun p k ↦ (p.1 k : ℝ) + p.2 k
  have hf_meas : Measurable f := by
    refine measurable_pi_iff.mpr fun k ↦ ?_
    exact ((Measurable.of_discrete (f := fun z : Fin d → ℤ ↦ (z k : ℝ))).comp measurable_fst).add
      ((measurable_pi_apply k).comp measurable_snd)
  ext A hA
  rw [Measure.map_apply hf_meas hA, Measure.prod_apply (hf_meas hA)]
  have hlint_μX : ∀ g : (Fin d → ℤ) → ℝ≥0∞,
      ∫⁻ z, g z ∂μX = (X.card : ℝ≥0∞)⁻¹ * ∑ z ∈ X, g z := by
    intro g
    rw [lintegral_smul_measure, smul_eq_mul]
    congr 1
    have hgen : ∀ S : Finset (Fin d → ℤ), ∫⁻ z, g z ∂(∑ z ∈ S, Measure.dirac z) = ∑ z ∈ S, g z := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert z s hz ih =>
          rw [Finset.sum_insert hz, lintegral_add_measure,
            lintegral_dirac' z Measurable.of_discrete,
            Finset.sum_insert hz, ih]
    exact hgen X
  rw [hlint_μX]
  have hcube (z : Fin d → ℤ) :
      μU (Prod.mk z ⁻¹' (f ⁻¹' A)) = volume (A ∩ unitCubeAt z) := by
    let B : Box d := ⟨fun k ↦ (z k : ℝ), fun k ↦ (z k : ℝ) + 1⟩
    have hBp : B.IsProper := Box.isProper_iff.mpr fun k ↦ by dsimp only [B]; linarith
    have hBvol : B.vol = 1 := by
      rw [Box.vol_eq_toReal, ← unitCubeAt_eq_box_toSet, volume_unitCubeAt]; simp
    have hfun : (fun u ↦ f (z, u)) = sampleInBox B := by
      ext u k
      simp only [f, sampleInBox_apply, Box.sideLength_eq_sub, B]
      ring
    have hpre : Prod.mk z ⁻¹' (f ⁻¹' A) = (sampleInBox B) ⁻¹' A := by
      ext u; simp [← hfun]
    rw [hpre, ← Measure.map_apply (measurable_sampleInBox B) hA, map_sampleInBox_uniform hBp,
      hBvol, ENNReal.ofReal_one, inv_one, one_smul, Measure.restrict_apply hA,
      ← unitCubeAt_eq_box_toSet]
  simp_rw [hcube, ← volume_inter_unitCubeBlowUp X hA, volume_unitCubeBlowUp, _root_.smul_apply,
    smul_eq_mul, Measure.restrict_apply hA]

/-- **Section 6, Bullet 3 (`main-arxiv.tex:786`)**: A nonempty discrete box
`∏_k {a_k, …, b_k} ⊆ ℤ^d` blows up to the continuous closed box `∏_k [a_k, b_k + 1] ⊆ ℝ^d`. -/
theorem unitCubeBlowUp_discreteBox_eq_box {d : ℕ} (a b : Fin d → ℤ) (hab : ∀ k, a k ≤ b k) :
    unitCubeBlowUp (Fintype.piFinset fun k : Fin d ↦ Finset.Icc (a k) (b k)) =
      (Box.mk (fun k ↦ (a k : ℝ)) (fun k ↦ (b k : ℝ) + 1)).toSet := by
  ext x
  rw [mem_unitCubeBlowUp_iff, Box.mem_toSet_iff]
  constructor
  · rintro ⟨z, hz, hxz⟩ k
    have hzk := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hz k)
    have hxk := mem_unitCubeAt_iff.mp hxz k
    have ha : (a k : ℝ) ≤ (z k : ℝ) := by exact_mod_cast hzk.1
    have hb : (z k : ℝ) ≤ (b k : ℝ) := by exact_mod_cast hzk.2
    exact ⟨ha.trans hxk.1, hxk.2.trans (by linarith)⟩
  · intro hx
    let z : Fin d → ℤ := fun k ↦ min (b k) ⌊x k⌋
    refine ⟨z, Fintype.mem_piFinset.mpr fun k ↦ Finset.mem_Icc.mpr ⟨?_, min_le_left _ _⟩,
      mem_unitCubeAt_iff.mpr fun k ↦ ?_⟩
    · exact le_min (hab k) (Int.le_floor.mpr (hx k).1)
    · dsimp only [z]
      by_cases hle : ⌊x k⌋ ≤ b k
      · rw [min_eq_right hle]
        exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
      · rw [min_eq_left (le_of_not_ge hle)]
        have hgt : b k + 1 ≤ ⌊x k⌋ := Int.add_one_le_iff.mpr (not_le.mp hle)
        have hgeR : (b k : ℝ) + 1 ≤ x k := by
          have : ((b k + 1 : ℤ) : ℝ) ≤ (⌊x k⌋ : ℝ) := by exact_mod_cast hgt
          push_cast at this
          exact this.trans (Int.floor_le _)
        exact ⟨by linarith, (hx k).2⟩

/-! ## 2D Blow-Up into Axis-Aligned Polygons (`main-arxiv.tex:782-789`) -/

/-- Canonical embedding `ℤ × ℤ → (Fin 2 → ℤ)`. -/
def toVec2 (p : ℤ × ℤ) : Fin 2 → ℤ := ![p.1, p.2]

/-- Injectivity of `toVec2`. -/
theorem toVec2_injective : Function.Injective toVec2 := by
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have h0 : a₁ = a₂ := congrFun h 0
  have h1 : b₁ = b₂ := congrFun h 1
  exact Prod.ext h0 h1

/-- 2D unit-cube blow-up `φ(X) ⊆ ℝ^2` of a finite subset `X ⊆ ℤ^2`. -/
def blowUp2D (X : Finset (ℤ × ℤ)) : Set (Fin 2 → ℝ) :=
  unitCubeBlowUp (X.image toVec2)

/-- Unfolding formula for `blowUp2D`. -/
theorem blowUp2D_eq (X : Finset (ℤ × ℤ)) :
    blowUp2D X = unitCubeBlowUp (X.image toVec2) := by rfl

/-- Membership characterization of `blowUp2D X`. -/
theorem mem_blowUp2D_iff (X : Finset (ℤ × ℤ)) (x : Fin 2 → ℝ) :
    x ∈ blowUp2D X ↔ ∃ p ∈ X, x ∈ unitCubeAt (toVec2 p) := by
  simp only [blowUp2D, mem_unitCubeBlowUp_iff, Finset.mem_image]
  exact ⟨fun ⟨_, ⟨p, hp, rfl⟩, hxp⟩ ↦ ⟨p, hp, hxp⟩, fun ⟨p, hp, hxp⟩ ↦ ⟨toVec2 p, ⟨p, hp, rfl⟩,
    hxp⟩⟩

/-- `blowUp2D X` is Borel measurable. -/
theorem measurableSet_blowUp2D (X : Finset (ℤ × ℤ)) :
    MeasurableSet (blowUp2D X) :=
  measurableSet_unitCubeBlowUp _

/-- `Vol(blowUp2D X) = |X|` (`main-arxiv.tex:784`). -/
theorem volume_blowUp2D (X : Finset (ℤ × ℤ)) :
    volume (blowUp2D X) = (X.card : ℝ≥0∞) := by
  rw [blowUp2D, volume_unitCubeBlowUp, Finset.card_image_of_injective _ toVec2_injective]

/-- Every nonempty finite `X ⊆ ℤ^2` blows up to an axis-aligned polygon in `ℝ^2`
(`main-arxiv.tex:789`). -/
theorem isAxisAlignedPolygon2D_blowUp2D {X : Finset (ℤ × ℤ)} (hX : X.Nonempty) :
    IsAxisAlignedPolygon2D (blowUp2D X) := by
  rw [isAxisAlignedPolygon2D_iff]
  let e : Fin X.card ≃ { p : ℤ × ℤ // p ∈ X } := X.equivFin.symm
  let R : Fin X.card → Box 2 := fun j ↦
    ⟨fun k ↦ (toVec2 (e j).1 k : ℝ), fun k ↦ (toVec2 (e j).1 k : ℝ) + 1⟩
  refine ⟨X.card, R, hX.card_pos, fun j ↦ Box.isProper_iff.mpr fun k ↦ by dsimp only [R]; linarith,
    ?_⟩
  ext x
  rw [blowUp2D, mem_unitCubeBlowUp_iff, mem_boxUnion_iff]
  constructor
  · rintro ⟨z, hz, hxz⟩
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    refine ⟨e.symm ⟨p, hp⟩, ?_⟩
    simpa only [R, Equiv.apply_symm_apply, ← unitCubeAt_eq_box_toSet] using hxz
  · rintro ⟨j, hxj⟩
    refine ⟨toVec2 (e j).1, Finset.mem_image.mpr ⟨(e j).1, (e j).2, rfl⟩, ?_⟩
    simpa only [R, ← unitCubeAt_eq_box_toSet] using hxj

/-- Equiponderous discrete families blow up to equiponderous families in `ℝ^2`. -/
theorem areEquiponderous_blowUp2D {N : ℕ} (hN : 1 ≤ N)
    {O : Fin N → Finset (ℤ × ℤ)} (hO : ∀ i, (O i).Nonempty)
    (hequip : ∀ i j, (O i).card = (O j).card) :
    AreEquiponderous (fun i ↦ blowUp2D (O i)) := by
  let i0 : Fin N := ⟨0, by omega⟩
  rw [areEquiponderous_iff]
  refine ⟨((O i0).card : ℝ), Nat.cast_pos.mpr (hO i0).card_pos, fun i ↦ ?_⟩
  refine ⟨measurableSet_blowUp2D (O i), ?_, ?_⟩
  · rw [volume_blowUp2D]; exact ENNReal.natCast_lt_top _
  · rw [volume_blowUp2D, ENNReal.toReal_natCast, hequip i i0]

/-- Exact 4-neighbor discrete containment characterization of `x ∈ blowUp2D X`:
`x ∈ φ(X)` iff one of the four lattice points `(⌊x₀⌋ - dx, ⌊x₁⌋ - dy)` (`dx, dy ∈ {0, 1}`)
belongs to `X` and its unit cube contains `x`. -/
theorem mem_blowUp2D_iff_four (X : Finset (ℤ × ℤ)) (x : Fin 2 → ℝ) :
    x ∈ blowUp2D X ↔
      ∃ s : Fin 4,
        let p : ℤ × ℤ := (⌊x 0⌋ - ((s.1 / 2 : ℕ) : ℤ), ⌊x 1⌋ - ((s.1 % 2 : ℕ) : ℤ))
        p ∈ X ∧ x ∈ unitCubeAt (toVec2 p) := by
  rw [blowUp2D, mem_unitCubeBlowUp_iff]
  constructor
  · rintro ⟨z, hz, hxz⟩
    rcases Finset.mem_image.mp hz with ⟨⟨a, b⟩, hab, rfl⟩
    have h0 := mem_unitCubeAt_iff.mp hxz 0
    have h1 := mem_unitCubeAt_iff.mp hxz 1
    simp only [toVec2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    have hfl0_ge : a ≤ ⌊x 0⌋ := Int.le_floor.mpr h0.1
    have hfl0_le : ⌊x 0⌋ ≤ a + 1 := Int.floor_le_iff.mpr (by push_cast; linarith)
    have hfl1_ge : b ≤ ⌊x 1⌋ := Int.le_floor.mpr h1.1
    have hfl1_le : ⌊x 1⌋ ≤ b + 1 := Int.floor_le_iff.mpr (by push_cast; linarith)
    let dx : ℕ := (⌊x 0⌋ - a).toNat
    let dy : ℕ := (⌊x 1⌋ - b).toNat
    have hdx_lt : dx < 2 := by omega
    have hdy_lt : dy < 2 := by omega
    have hdx_eq : (dx : ℤ) = ⌊x 0⌋ - a := Int.toNat_of_nonneg (by omega)
    have hdy_eq : (dy : ℤ) = ⌊x 1⌋ - b := Int.toNat_of_nonneg (by omega)
    refine ⟨⟨2 * dx + dy, by omega⟩, ?_⟩
    have hp_eq : (⌊x 0⌋ - (((2 * dx + dy) / 2 : ℕ) : ℤ), ⌊x 1⌋ - (((2 * dx + dy) % 2 : ℕ) : ℤ)) =
        (a, b) := by
      have hdiv : (2 * dx + dy) / 2 = dx := by omega
      have hmod : (2 * dx + dy) % 2 = dy := by omega
      rw [hdiv, hmod, hdx_eq, hdy_eq]
      exact Prod.ext (by omega) (by omega)
    dsimp only
    rw [hp_eq]
    exact ⟨hab, hxz⟩
  · rintro ⟨s, hp, hxp⟩
    exact ⟨toVec2 _, Finset.mem_image.mpr ⟨_, hp, rfl⟩, hxp⟩

/-! ## Continuous Union Volume Query Execution Semantics (`main-arxiv.tex:102, 145-150`) -/

/-- Normalized Lebesgue uniform probability measure on a measurable set `S ⊆ ℝ^d`. -/
noncomputable def uniformOnSet {d : ℕ} (S : Set (Fin d → ℝ)) : Measure (Fin d → ℝ) :=
  (volume S)⁻¹ • volume.restrict S

/-- Formula for `uniformOnSet S`. -/
theorem uniformOnSet_eq {d : ℕ} (S : Set (Fin d → ℝ)) :
    uniformOnSet S = (volume S)⁻¹ • volume.restrict S := by rfl

/-- `uniformOnSet S` is a probability measure whenever `0 < volume S < ∞`. -/
theorem isProbabilityMeasure_uniformOnSet {d : ℕ} {S : Set (Fin d → ℝ)}
    (hpos : 0 < volume S) (hfin : volume S < ∞) :
    IsProbabilityMeasure (uniformOnSet S) := by
  refine ⟨?_⟩
  rw [uniformOnSet, _root_.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel hpos.ne' hfin.ne]

/-- Continuous sample draw array supplying an independent uniform random point from every object
`O i` at each of the `q` queries. -/
abbrev ContinuousSampleDraw (d N q : ℕ) : Type :=
  Fin q → Fin N → (Fin d → ℝ)

/-- Product probability measure on `ContinuousSampleDraw d N q` drawing independently from
`uniformOnSet (O i)` for each `(t, i)`. -/
noncomputable def continuousSampleMeasure {d N : ℕ} (O : Fin N → Set (Fin d → ℝ)) (q : ℕ) :
    Measure (ContinuousSampleDraw d N q) :=
  Measure.pi fun _ : Fin q ↦ Measure.pi fun i : Fin N ↦ uniformOnSet (O i)

/-- Product-measure representation of `continuousSampleMeasure`. -/
theorem continuousSampleMeasure_eq {d N : ℕ} (O : Fin N → Set (Fin d → ℝ)) (q : ℕ) :
    continuousSampleMeasure O q =
      Measure.pi fun _ : Fin q ↦ Measure.pi fun i : Fin N ↦ uniformOnSet (O i) := by rfl

/-- `continuousSampleMeasure O q` is a probability measure for any equiponderous family `O`. -/
theorem isProbabilityMeasure_continuousSampleMeasure {d N : ℕ} {O : Fin N → Set (Fin d → ℝ)}
    (hEq : AreEquiponderous O) (q : ℕ) :
    IsProbabilityMeasure (continuousSampleMeasure O q) := by
  rcases areEquiponderous_iff.mp hEq with ⟨v, hv, hO⟩
  have hprob : ∀ i : Fin N, IsProbabilityMeasure (uniformOnSet (O i)) := fun i ↦ by
    have hfin := (hO i).2.1
    have hpos : 0 < volume (O i) := by
      by_contra h0
      have hz : volume (O i) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
      have : v = 0 := by rw [← (hO i).2.2, hz]; simp
      linarith
    exact isProbabilityMeasure_uniformOnSet hpos hfin
  unfold continuousSampleMeasure
  infer_instance

/-- Answer a single continuous union query using `O` and the `t`-th sample draw array. -/
noncomputable def continuousAnswerCmd {d N : ℕ} (O : Fin N → Set (Fin d → ℝ))
    (draw : Fin N → (Fin d → ℝ)) :
    UnionQueryCmd N (Fin d → ℝ) → UnionQueryResp (Fin d → ℝ)
  | .askVolume i => .volResp (volume (O i)).toReal
  | .askSample i => .sampleResp (draw i)
  | .askContains pt i => .containsResp (@decide (pt ∈ O i) (Classical.propDecidable _))

/-- `continuousAnswerCmd` on a volume query. -/
theorem continuousAnswerCmd_askVolume {d N : ℕ} (O : Fin N → Set (Fin d → ℝ))
    (draw : Fin N → (Fin d → ℝ)) (i : Fin N) :
    continuousAnswerCmd O draw (.askVolume i) = .volResp (volume (O i)).toReal := by rfl

/-- `continuousAnswerCmd` on a sample query. -/
theorem continuousAnswerCmd_askSample {d N : ℕ} (O : Fin N → Set (Fin d → ℝ))
    (draw : Fin N → (Fin d → ℝ)) (i : Fin N) :
    continuousAnswerCmd O draw (.askSample i) = .sampleResp (draw i) := by rfl

/-- `continuousAnswerCmd` on a containment query. -/
theorem continuousAnswerCmd_askContains {d N : ℕ} (O : Fin N → Set (Fin d → ℝ))
    (draw : Fin N → (Fin d → ℝ)) (pt : Fin d → ℝ) (i : Fin N) :
    continuousAnswerCmd O draw (.askContains pt i) =
      .containsResp (@decide (pt ∈ O i) (Classical.propDecidable _)) := by rfl

/-- Prefix of the first `k ≤ q` continuous oracle responses. -/
noncomputable def continuousExecPrefix {Ω : Type*} [MeasurableSpace Ω] {d N q : ℕ}
    (alg : RandomizedUnionQueryAlg Ω N (Fin d → ℝ) q) (O : Fin N → Set (Fin d → ℝ))
    (ω : Ω) (draws : ContinuousSampleDraw d N q) :
    (k : ℕ) → k ≤ q → (Fin k → UnionQueryResp (Fin d → ℝ))
  | 0, _ => Fin.elim0
  | k + 1, hk =>
      let prev := continuousExecPrefix alg O ω draws k (Nat.le_of_succ_le hk)
      let t : Fin q := ⟨k, hk⟩
      let cmd := alg.step t (ω, prev)
      Fin.snoc prev (continuousAnswerCmd O (draws t) cmd)

/-- Base case (`k = 0`) of `continuousExecPrefix`. -/
theorem continuousExecPrefix_zero {Ω : Type*} [MeasurableSpace Ω] {d N q : ℕ}
    (alg : RandomizedUnionQueryAlg Ω N (Fin d → ℝ) q) (O : Fin N → Set (Fin d → ℝ))
    (ω : Ω) (draws : ContinuousSampleDraw d N q) (h0 : 0 ≤ q) :
    continuousExecPrefix alg O ω draws 0 h0 = Fin.elim0 := by rfl

/-- Step case (`k + 1`) of `continuousExecPrefix`. -/
theorem continuousExecPrefix_succ {Ω : Type*} [MeasurableSpace Ω] {d N q : ℕ}
    (alg : RandomizedUnionQueryAlg Ω N (Fin d → ℝ) q) (O : Fin N → Set (Fin d → ℝ))
    (ω : Ω) (draws : ContinuousSampleDraw d N q) {k : ℕ} (hk : k + 1 ≤ q) :
    continuousExecPrefix alg O ω draws (k + 1) hk =
      Fin.snoc (continuousExecPrefix alg O ω draws k (Nat.le_of_succ_le hk))
        (continuousAnswerCmd O (draws ⟨k, hk⟩)
          (alg.step ⟨k, hk⟩ (ω, continuousExecPrefix alg O ω draws k (Nat.le_of_succ_le hk)))) := by
  rfl

/-- Final volume estimate output by `alg` on continuous objects `O`. -/
noncomputable def continuousExecFinish {Ω : Type*} [MeasurableSpace Ω] {d N q : ℕ}
    (alg : RandomizedUnionQueryAlg Ω N (Fin d → ℝ) q) (O : Fin N → Set (Fin d → ℝ))
    (ω : Ω) (draws : ContinuousSampleDraw d N q) : ℝ :=
  alg.finish (ω, continuousExecPrefix alg O ω draws q le_rfl)

/-- Unfolding lemma for `continuousExecFinish`. -/
theorem continuousExecFinish_eq {Ω : Type*} [MeasurableSpace Ω] {d N q : ℕ}
    (alg : RandomizedUnionQueryAlg Ω N (Fin d → ℝ) q) (O : Fin N → Set (Fin d → ℝ))
    (ω : Ω) (draws : ContinuousSampleDraw d N q) :
    continuousExecFinish alg O ω draws =
      alg.finish (ω, continuousExecPrefix alg O ω draws q le_rfl) := by rfl

/-- A `q`-query `RandomizedUnionQueryAlg` solves continuous union volume estimation on `N`
equiponderous axis-aligned polygons in `ℝ^2` (`main-arxiv.tex:145-150`) if on every such family
it outputs a `(1 + ε)`-approximation to `Vol(⋃ O_i)` with probability at least `2/3`. -/
def SolvesContinuousUnionVolume {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {N q : ℕ}
    (alg : RandomizedUnionQueryAlg Ω N (Fin 2 → ℝ) q) (ε : ℝ) : Prop :=
  ∀ (O : Fin N → Set (Fin 2 → ℝ)),
    (∀ i, IsAxisAlignedPolygon2D (O i)) →
    AreEquiponderous O →
    ENNReal.ofReal (2 / 3) ≤
      (P.prod (continuousSampleMeasure O q))
        {p | IsEpsApprox ε (volume (⋃ i : Fin N, O i)).toReal
          (continuousExecFinish alg O p.1 p.2)}

/-- Instantiating `SolvesContinuousUnionVolume` on a concrete equiponderous polygon family. -/
theorem solvesContinuousUnionVolume_apply {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N q : ℕ}
    {alg : RandomizedUnionQueryAlg Ω N (Fin 2 → ℝ) q} {ε : ℝ}
    (hsolve : SolvesContinuousUnionVolume P alg ε)
    (O : Fin N → Set (Fin 2 → ℝ))
    (hpoly : ∀ i, IsAxisAlignedPolygon2D (O i)) (hequip : AreEquiponderous O) :
    ENNReal.ofReal (2 / 3) ≤
      (P.prod (continuousSampleMeasure O q))
        {p | IsEpsApprox ε (volume (⋃ i : Fin N, O i)).toReal
          (continuousExecFinish alg O p.1 p.2)} :=
  hsolve O hpoly hequip

/-! ## Measurability Helpers for `UnionQueryCmd` and `UnionQueryResp` -/

/-- Measurability of `unionQueryCmdEquiv`. -/
theorem measurable_unionQueryCmdEquiv {N : ℕ} {Point : Type*} [MeasurableSpace Point] :
    let _ : MeasurableSpace (Fin N) := ⊤
    Measurable (unionQueryCmdEquiv N Point) := by
  let _ : MeasurableSpace (Fin N) := ⊤
  exact measurable_iff_comap_le.mpr le_rfl

/-- Measurability of `unionQueryRespEquiv`. -/
theorem measurable_unionQueryRespEquiv {Point : Type*} [MeasurableSpace Point] :
    let _ : MeasurableSpace Bool := ⊤
    Measurable (unionQueryRespEquiv Point) := by
  let _ : MeasurableSpace Bool := ⊤
  exact measurable_iff_comap_le.mpr le_rfl

/-- Criterion for measurability of maps into `UnionQueryCmd N Point`. -/
theorem measurable_to_unionQueryCmd {α : Type*} [MeasurableSpace α]
    {N : ℕ} {Point : Type*} [MeasurableSpace Point] {f : α → UnionQueryCmd N Point}
    (hf : let _ : MeasurableSpace (Fin N) := ⊤
      Measurable (fun a ↦ unionQueryCmdEquiv N Point (f a))) :
    Measurable f := by
  let _ : MeasurableSpace (Fin N) := ⊤
  exact measurable_iff_comap_le.mpr (by
    change MeasurableSpace.comap f (MeasurableSpace.comap (unionQueryCmdEquiv N Point) _) ≤ _
    rw [MeasurableSpace.comap_comp]
    exact measurable_iff_comap_le.mp hf)

/-- Criterion for measurability of maps into `UnionQueryResp Point`. -/
theorem measurable_to_unionQueryResp {α : Type*} [MeasurableSpace α]
    {Point : Type*} [MeasurableSpace Point] {f : α → UnionQueryResp Point}
    (hf : let _ : MeasurableSpace Bool := ⊤
      Measurable (fun a ↦ unionQueryRespEquiv Point (f a))) :
    Measurable f := by
  let _ : MeasurableSpace Bool := ⊤
  exact measurable_iff_comap_le.mpr (by
    change MeasurableSpace.comap f (MeasurableSpace.comap (unionQueryRespEquiv Point) _) ≤ _
    rw [MeasurableSpace.comap_comp]
    exact measurable_iff_comap_le.mp hf)

/-- Criterion for measurability of maps out of `UnionQueryCmd N Point`. -/
theorem measurable_from_unionQueryCmd {β : Type*} [MeasurableSpace β]
    {N : ℕ} {Point : Type*} [MeasurableSpace Point]
    (f : UnionQueryCmd N Point → β)
    (hC : ∀ i : Fin N, Measurable fun pt : Point ↦ f (.askContains pt i)) :
    Measurable f := by
  let _ : MeasurableSpace (Fin N) := ⊤
  have : DiscreteMeasurableSpace (Fin N) := ⟨fun _ ↦ trivial⟩
  have heq : f = (fun s : Fin N ⊕ Fin N ⊕ (Point × Fin N) ↦
      f ((unionQueryCmdEquiv N Point).symm s)) ∘ (unionQueryCmdEquiv N Point) := by
    funext c; simp
  rw [heq]
  have hsum : Measurable (fun s : Fin N ⊕ Fin N ⊕ (Point × Fin N) ↦
      f ((unionQueryCmdEquiv N Point).symm s)) := by
    refine Measurable.sumElim (Measurable.of_discrete (f := fun i ↦ f (.askVolume i)))
      (Measurable.sumElim (Measurable.of_discrete (f := fun i ↦ f (.askSample i))) ?_)
    exact measurable_from_prod_countable_left hC
  exact hsum.comp measurable_unionQueryCmdEquiv

/-- Criterion for measurability of maps out of `UnionQueryResp Point`. -/
theorem measurable_from_unionQueryResp {β : Type*} [MeasurableSpace β]
    {Point : Type*} [MeasurableSpace Point]
    (f : UnionQueryResp Point → β)
    (hV : Measurable fun v : ℝ ↦ f (.volResp v))
    (hS : Measurable fun pt : Point ↦ f (.sampleResp pt)) :
    Measurable f := by
  let _ : MeasurableSpace Bool := ⊤
  have : DiscreteMeasurableSpace Bool := ⟨fun _ ↦ trivial⟩
  have heq : f = (fun s : ℝ ⊕ Point ⊕ Bool ↦
      f ((unionQueryRespEquiv Point).symm s)) ∘ (unionQueryRespEquiv Point) := by
    funext r; simp
  rw [heq]
  have hsum : Measurable (fun s : ℝ ⊕ Point ⊕ Bool ↦ f ((unionQueryRespEquiv Point).symm s)) :=
    Measurable.sumElim hV (Measurable.sumElim hS
      (Measurable.of_discrete (f := fun b ↦ f (.containsResp b))))
  exact hsum.comp measurable_unionQueryRespEquiv

/-- Criterion for measurability of maps out of `α × UnionQueryCmd N Point`. -/
theorem measurable_from_prod_unionQueryCmd {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {N : ℕ} {Point : Type*} [MeasurableSpace Point]
    (f : α × UnionQueryCmd N Point → β)
    (hV : ∀ i : Fin N, Measurable fun a : α ↦ f (a, .askVolume i))
    (hS : ∀ i : Fin N, Measurable fun a : α ↦ f (a, .askSample i))
    (hC : ∀ i : Fin N, Measurable fun p : α × Point ↦ f (p.1, .askContains p.2 i)) :
    Measurable f := by
  let _ : MeasurableSpace (Fin N) := ⊤
  have : DiscreteMeasurableSpace (Fin N) := ⟨fun _ ↦ trivial⟩
  let g : α × (Fin N ⊕ Fin N ⊕ (Point × Fin N)) → β :=
    fun p ↦ f (p.1, (unionQueryCmdEquiv N Point).symm p.2)
  have heq : f = g ∘ (fun p : α × UnionQueryCmd N Point ↦
      (p.1, unionQueryCmdEquiv N Point p.2)) := by
    funext ⟨a, c⟩; simp [g]
  rw [heq]
  have hg : Measurable g := by
    let e : (α × Fin N) ⊕ (α × Fin N) ⊕ ((α × Point) × Fin N) ≃
        α × (Fin N ⊕ Fin N ⊕ (Point × Fin N)) :=
      { toFun := fun s ↦ match s with
          | Sum.inl (a, i) => (a, Sum.inl i)
          | Sum.inr (Sum.inl (a, i)) => (a, Sum.inr (Sum.inl i))
          | Sum.inr (Sum.inr ((a, pt), i)) => (a, Sum.inr (Sum.inr (pt, i)))
        invFun := fun (a, s) ↦ match s with
          | Sum.inl i => Sum.inl (a, i)
          | Sum.inr (Sum.inl i) => Sum.inr (Sum.inl (a, i))
          | Sum.inr (Sum.inr (pt, i)) => Sum.inr (Sum.inr ((a, pt), i))
        left_inv := fun s ↦ by rcases s with ⟨_, _⟩ | (⟨_, _⟩ | ⟨⟨_, _⟩, _⟩) <;> rfl
        right_inv := fun ⟨a, s⟩ ↦ by rcases s with _ | (_ | ⟨_, _⟩) <;> rfl }
    have hcomp : Measurable (g ∘ e) := by
      refine Measurable.sumElim (measurable_from_prod_countable_left hV)
        (Measurable.sumElim (measurable_from_prod_countable_left hS)
          (measurable_from_prod_countable_left hC))
    have hinv_meas : Measurable e.symm := by
      intro S hS'
      have hpre : e.symm ⁻¹' S =
          (⋃ i : Fin N, {a | Sum.inl (a, i) ∈ S} ×ˢ {Sum.inl i}) ∪
          ((⋃ i : Fin N, {a | Sum.inr (Sum.inl (a, i)) ∈ S} ×ˢ {Sum.inr (Sum.inl i)}) ∪
           (⋃ i : Fin N, (fun p : α × (Fin N ⊕ Fin N ⊕ (Point × Fin N)) ↦ p) ⁻¹'
             ((Prod.map id (fun pt : Point ↦ Sum.inr (Sum.inr (pt, i)))) ''
               {q : α × Point | Sum.inr (Sum.inr (q, i)) ∈ S}))) := by
        ext ⟨a, s⟩
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_prod,
          Set.mem_singleton_iff, Set.mem_image, Set.mem_ofPred_eq]
        rcases s with i | (i | ⟨pt, i⟩)
        · simp [e]
        · simp [e]
        · simp only [e, Sum.inr.injEq, false_or, reduceCtorEq, and_false, exists_false]
          constructor
          · intro h; exact ⟨i, (a, pt), h, rfl⟩
          · rintro ⟨i', ⟨a', pt'⟩, h, hEq⟩
            simp only [Prod.map_apply, id_eq, Prod.mk.injEq, Sum.inr.injEq] at hEq
            rcases hEq with ⟨rfl, rfl, rfl⟩
            exact h
      rw [hpre]
      have h1 : MeasurableSet (⋃ i : Fin N, {a | Sum.inl (a, i) ∈ S} ×ˢ
          ({Sum.inl i} : Set (Fin N ⊕ Fin N ⊕ (Point × Fin N)))) := by
        refine MeasurableSet.iUnion fun i ↦ ?_
        have hA : MeasurableSet {a : α | Sum.inl (a, i) ∈ S} :=
          (measurable_inl.comp (measurable_id.prodMk measurable_const)) hS'
        have hB : MeasurableSet ({Sum.inl i} : Set (Fin N ⊕ Fin N ⊕ (Point × Fin N))) := by
          simpa only [Set.image_singleton] using MeasurableSet.inl_image (MeasurableSet.singleton i)
        exact hA.prod hB
      have h2 : MeasurableSet (⋃ i : Fin N, {a | Sum.inr (Sum.inl (a, i)) ∈ S} ×ˢ
          ({Sum.inr (Sum.inl i)} : Set (Fin N ⊕ Fin N ⊕ (Point × Fin N)))) := by
        refine MeasurableSet.iUnion fun i ↦ ?_
        have hA : MeasurableSet {a : α | Sum.inr (Sum.inl (a, i)) ∈ S} :=
          ((measurable_inr.comp measurable_inl).comp (measurable_id.prodMk measurable_const)) hS'
        have hB : MeasurableSet ({Sum.inr (Sum.inl i)} : Set (Fin N ⊕ Fin N ⊕ (Point × Fin N)))
          := by
          simpa only [Set.image_singleton] using
            MeasurableSet.inr_image (MeasurableSet.inl_image (MeasurableSet.singleton i))
        exact hA.prod hB
      have h3 : MeasurableSet (⋃ i : Fin N,
          (Prod.map id (fun pt : Point ↦
              (Sum.inr (Sum.inr (pt, i)) : Fin N ⊕ Fin N ⊕ (Point × Fin N)))) ''
            {q : α × Point | Sum.inr (Sum.inr (q, i)) ∈ S}) := by
        refine MeasurableSet.iUnion fun i ↦ ?_
        have hA : MeasurableSet {q : α × Point | Sum.inr (Sum.inr (q, i)) ∈ S} :=
          ((measurable_inr.comp measurable_inr).comp (measurable_id.prodMk measurable_const)) hS'
        have hemb : MeasurableEmbedding (fun pt : Point ↦
            (Sum.inr (Sum.inr (pt, i)) : Fin N ⊕ Fin N ⊕ (Point × Fin N))) := by
          have h1' : MeasurableEmbedding (fun pt : Point ↦ (pt, i)) := by
            refine ⟨fun _ _ h ↦ (Prod.mk.inj h).1, measurable_id.prodMk measurable_const, ?_⟩
            intro U hU
            have heqU : (fun pt : Point ↦ (pt, i)) '' U = U ×ˢ ({i} : Set (Fin N)) := by
              ext ⟨pt, j⟩; simp [eq_comm]
            rw [heqU]
            exact hU.prod (MeasurableSet.singleton i)
          have hinr1 : MeasurableEmbedding
              (Sum.inr : Point × Fin N → Fin N ⊕ (Point × Fin N)) :=
            ⟨Sum.inr_injective, measurable_inr, fun _ hU ↦ MeasurableSet.inr_image hU⟩
          have hinr2 : MeasurableEmbedding
              (Sum.inr : Fin N ⊕ (Point × Fin N) → Fin N ⊕ Fin N ⊕ (Point × Fin N)) :=
            ⟨Sum.inr_injective, measurable_inr, fun _ hU ↦ MeasurableSet.inr_image hU⟩
          exact (hinr2.comp hinr1).comp h1'
        exact ((MeasurableEmbedding.id (α := α)).prodMap hemb).measurableSet_image.mpr hA
      exact h1.union (h2.union h3)
    have hge : g = (g ∘ e) ∘ e.symm := by funext x; simp
    rw [hge]
    exact hcomp.comp hinv_meas
  exact hg.comp (measurable_fst.prodMk (measurable_unionQueryCmdEquiv.comp measurable_snd))

/-- Measurability of `continuousExecPrefix` in `(ω, draws)`. -/
theorem measurable_continuousExecPrefix {Ω : Type*} [MeasurableSpace Ω] {d N q : ℕ}
    (alg : RandomizedUnionQueryAlg Ω N (Fin d → ℝ) q) (O : Fin N → Set (Fin d → ℝ))
    (hO : ∀ i, MeasurableSet (O i)) :
    ∀ (k : ℕ) (hk : k ≤ q),
      Measurable fun p : Ω × ContinuousSampleDraw d N q ↦ continuousExecPrefix alg O p.1 p.2 k hk
  | 0, _ => measurable_const
  | k + 1, hk => by
      have hprev := measurable_continuousExecPrefix alg O hO k (Nat.le_of_succ_le hk)
      let t : Fin q := ⟨k, hk⟩
      have hcmd : Measurable fun p : Ω × ContinuousSampleDraw d N q ↦
          alg.step t (p.1, continuousExecPrefix alg O p.1 p.2 k (Nat.le_of_succ_le hk)) :=
        (alg.measurable_step t).comp (measurable_fst.prodMk hprev)
      have hans : Measurable fun p : Ω × ContinuousSampleDraw d N q ↦
          continuousAnswerCmd O (p.2 t)
            (alg.step t (p.1, continuousExecPrefix alg O p.1 p.2 k (Nat.le_of_succ_le hk))) := by
        have hpair : Measurable fun p : Ω × ContinuousSampleDraw d N q ↦
            (p.2 t, alg.step t (p.1, continuousExecPrefix alg O p.1 p.2 k
              (Nat.le_of_succ_le hk))) :=
          ((measurable_pi_apply t).comp measurable_snd).prodMk hcmd
        have hfn : Measurable fun z : (Fin N → (Fin d → ℝ)) × UnionQueryCmd N (Fin d → ℝ) ↦
            continuousAnswerCmd O z.1 z.2 := by
          refine measurable_from_prod_unionQueryCmd _ (fun i ↦ measurable_const)
            (fun i ↦ ?_) (fun i ↦ ?_)
          · refine measurable_to_unionQueryResp ?_
            exact (measurable_inr.comp measurable_inl).comp (measurable_pi_apply i)
          · refine measurable_to_unionQueryResp ?_
            have hmem : MeasurableSet {q : (Fin N → (Fin d → ℝ)) × (Fin d → ℝ) | q.2 ∈ O i} :=
              (hO i).preimage measurable_snd
            have hdec : Measurable fun q : (Fin N → (Fin d → ℝ)) × (Fin d → ℝ) ↦
                @decide (q.2 ∈ O i) (Classical.propDecidable _) := by
              classical
              have heq : (fun q : (Fin N → (Fin d → ℝ)) × (Fin d → ℝ) ↦
                  @decide (q.2 ∈ O i) (Classical.propDecidable _)) =
                  fun q ↦ if q.2 ∈ O i then true else false := by
                funext q; by_cases h : q.2 ∈ O i <;> simp [h]
              rw [heq]; exact measurable_const.ite hmem measurable_const
            exact (measurable_inr.comp measurable_inr).comp hdec
        exact hfn.comp hpair
      refine Measurable.of_eval fun j ↦ ?_
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simpa only [continuousExecPrefix, Fin.snoc_last] using hans
      · have heq : (fun p : Ω × ContinuousSampleDraw d N q ↦
            continuousExecPrefix alg O p.1 p.2 (k + 1) hk i.castSucc) =
            fun p ↦ continuousExecPrefix alg O p.1 p.2 k (Nat.le_of_succ_le hk) i := by
          funext p; simp only [continuousExecPrefix, Fin.snoc_castSucc]
        rw [heq]
        exact (measurable_pi_apply i).comp hprev

/-- Measurability of `continuousExecFinish` on `Ω × ContinuousSampleDraw d N q`. -/
theorem measurable_continuousExecFinish {Ω : Type*} [MeasurableSpace Ω] {d N q : ℕ}
    (alg : RandomizedUnionQueryAlg Ω N (Fin d → ℝ) q) (O : Fin N → Set (Fin d → ℝ))
    (hO : ∀ i, MeasurableSet (O i)) :
    Measurable fun p : Ω × ContinuousSampleDraw d N q ↦ continuousExecFinish alg O p.1 p.2 :=
  alg.measurable_finish.comp
    (measurable_fst.prodMk (measurable_continuousExecPrefix alg O hO q le_rfl))

/-- Concrete `(2 * k + 1)`-query inclusion-exclusion estimator on `N = 2` equiponderous sets in
`ℝ^2`: step `0` queries `Volume(O 0)`; steps `2 j + 1, 2 j + 2` (`j : Fin k`) sample `x_j ∼ O 0`
and test `x_j ∈ O 1`, outputting `v * (2 - (1 / k) * ∑ j, 1_{x_j ∈ O 1})`. -/
private noncomputable def twoSetAlg (k : ℕ) :
    RandomizedUnionQueryAlg Unit 2 (Fin 2 → ℝ) (2 * k + 1) where
  step t p :=
    if h0 : t.1 = 0 then .askVolume 0
    else if t.1 % 2 = 1 then .askSample 0
    else
      match p.2 ⟨t.1 - 1, by omega⟩ with
      | .sampleResp pt => .askContains pt 1
      | _ => .askVolume 0
  measurable_step t := by
    by_cases h0 : t.1 = 0
    · simp only [h0, ↓reduceDIte]; exact measurable_const
    · by_cases hodd : t.1 % 2 = 1
      · simp only [h0, ↓reduceDIte, hodd, ↓reduceIte]; exact measurable_const
      · simp only [h0, ↓reduceDIte, hodd, ↓reduceIte]
        have hf : Measurable fun r : UnionQueryResp (Fin 2 → ℝ) ↦
            match r with
            | .sampleResp pt => UnionQueryCmd.askContains (N := 2) pt 1
            | _ => .askVolume 0 := by
          refine measurable_from_unionQueryResp _ measurable_const ?_
          refine measurable_to_unionQueryCmd ?_
          exact (measurable_inr.comp measurable_inr).comp
            (measurable_id.prodMk measurable_const)
        exact hf.comp
          ((measurable_pi_apply (⟨t.1 - 1, by omega⟩ : Fin t.1)).comp measurable_snd)
  finish p :=
    let v : ℝ := match p.2 ⟨0, by omega⟩ with | .volResp r => r | _ => 0
    let hit (j : Fin k) : ℝ :=
      match p.2 ⟨2 * j.1 + 2, by omega⟩ with | .containsResp true => 1 | _ => 0
    v * (2 - (∑ j : Fin k, hit j) / (k : ℝ))
  measurable_finish := by
    have hv_m : Measurable fun p : Unit × (Fin (2 * k + 1) → UnionQueryResp (Fin 2 → ℝ)) ↦
        match p.2 ⟨0, by omega⟩ with | .volResp r => r | _ => (0 : ℝ) :=
      (measurable_from_unionQueryResp
        (fun r : UnionQueryResp (Fin 2 → ℝ) ↦ match r with | .volResp v => v | _ => (0 : ℝ))
        measurable_id measurable_const).comp
        ((measurable_pi_apply (⟨0, by omega⟩ : Fin (2 * k + 1))).comp measurable_snd)
    have hhit_m (j : Fin k) :
        Measurable fun p : Unit × (Fin (2 * k + 1) → UnionQueryResp (Fin 2 → ℝ)) ↦
          match p.2 ⟨2 * j.1 + 2, by omega⟩ with
          | .containsResp true => (1 : ℝ) | _ => 0 :=
      (measurable_from_unionQueryResp
        (fun r : UnionQueryResp (Fin 2 → ℝ) ↦
          match r with | .containsResp true => (1 : ℝ) | _ => 0)
        measurable_const measurable_const).comp
        ((measurable_pi_apply (⟨2 * j.1 + 2, by omega⟩ : Fin (2 * k + 1))).comp measurable_snd)
    exact hv_m.mul (measurable_const.sub
      ((Finset.measurable_sum Finset.univ fun j _ ↦ hhit_m j).div_const (k : ℝ)))

/-- For any `k ≥ 28`, `twoSetAlg k` solves continuous union volume estimation on `2` equiponderous
axis-aligned polygons in `ℝ^2` at precision `ε = 1 / 6`. -/
private theorem solves_twoSetAlg {k : ℕ} (hk : 28 ≤ k) :
    SolvesContinuousUnionVolume (Measure.dirac ()) (twoSetAlg k) (1 / 6) := by
  intro F _ hFeq
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk28 : (28 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rcases areEquiponderous_iff.mp hFeq with ⟨v, hv_pos, hF⟩
  have hF0_pos : 0 < volume (F 0) := by
    by_contra h0
    have hz : volume (F 0) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    have : v = 0 := by rw [← (hF 0).2.2, hz]; simp
    linarith
  have hprob_u0 : IsProbabilityMeasure (uniformOnSet (F 0)) :=
    isProbabilityMeasure_uniformOnSet hF0_pos (hF 0).2.1
  have hprob_F : ∀ i : Fin 2, IsProbabilityMeasure (uniformOnSet (F i)) := fun i ↦ by
    have hpos : 0 < volume (F i) := by
      by_contra h0
      have hz : volume (F i) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
      have : v = 0 := by rw [← (hF i).2.2, hz]; simp
      linarith
    exact isProbabilityMeasure_uniformOnSet hpos (hF i).2.1
  let μ := continuousSampleMeasure F (2 * k + 1)
  have : IsProbabilityMeasure μ := by unfold μ continuousSampleMeasure; infer_instance
  have hpref_spec : ∀ (m : ℕ) (hm : m ≤ 2 * k + 1)
      (draws : ContinuousSampleDraw 2 2 (2 * k + 1)) (i : Fin m),
      continuousExecPrefix (twoSetAlg k) F () draws m hm i =
        if i.1 = 0 then .volResp v
        else if i.1 % 2 = 1 then .sampleResp (draws ⟨i.1, lt_of_lt_of_le i.2 hm⟩ 0)
        else .containsResp (decide (draws ⟨i.1 - 1, by omega⟩ 0 ∈ F 1)) := by
    intro m hm draws
    induction m with
    | zero => intro i; exact i.elim0
    | succ m' ih =>
        intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [continuousExecPrefix, Fin.snoc_last, Fin.val_last]
          by_cases h0 : m' = 0
          · simp [twoSetAlg, h0, continuousAnswerCmd, (hF 0).2.2]
          · by_cases hodd : m' % 2 = 1
            · simp [twoSetAlg, h0, hodd, continuousAnswerCmd]
            · have hprev := ih (Nat.le_of_succ_le hm) ⟨m' - 1, by omega⟩
              have hm1_ne0 : m' - 1 ≠ 0 := by omega
              have hm1_odd : (m' - 1) % 2 = 1 := by omega
              simp only [hm1_ne0, ↓reduceIte, hm1_odd] at hprev
              have hstep : (twoSetAlg k).step ⟨m', hm⟩
                  ((), continuousExecPrefix (twoSetAlg k) F () draws m' (Nat.le_of_succ_le hm)) =
                  .askContains (draws ⟨m' - 1, by omega⟩ 0) 1 := by
                let prev := continuousExecPrefix (twoSetAlg k) F () draws m' (Nat.le_of_succ_le hm)
                change (if h0' : m' = 0 then UnionQueryCmd.askVolume 0
                  else if m' % 2 = 1 then UnionQueryCmd.askSample 0
                  else match prev ⟨m' - 1, by omega⟩ with
                    | .sampleResp pt => UnionQueryCmd.askContains pt 1
                    | _ => UnionQueryCmd.askVolume 0) =
                  UnionQueryCmd.askContains (draws ⟨m' - 1, by omega⟩ 0) 1
                simp only [h0, ↓reduceDIte, hodd, ↓reduceIte]
                change (match prev ⟨m' - 1, by omega⟩ with
                  | .sampleResp pt => UnionQueryCmd.askContains pt 1
                  | _ => UnionQueryCmd.askVolume 0) =
                  UnionQueryCmd.askContains (draws ⟨m' - 1, by omega⟩ 0) 1
                rw [show prev ⟨m' - 1, by omega⟩ = .sampleResp (draws ⟨m' - 1, by omega⟩ 0)
                  from hprev]
              rw [hstep]
              simp only [continuousAnswerCmd, h0, ↓reduceIte, hodd]
        · have hcast := ih (Nat.le_of_succ_le hm) j
          simpa only [continuousExecPrefix, Fin.snoc_castSucc, Fin.val_castSucc] using hcast
  let X (j : Fin k) (draws : ContinuousSampleDraw 2 2 (2 * k + 1)) : ℝ :=
    if draws ⟨2 * j.1 + 1, by omega⟩ 0 ∈ F 1 then 1 else 0
  have hfin_eq (draws : ContinuousSampleDraw 2 2 (2 * k + 1)) :
      continuousExecFinish (twoSetAlg k) F () draws =
        v * (2 - (∑ j : Fin k, X j draws) / (k : ℝ)) := by
    let pref := continuousExecPrefix (twoSetAlg k) F () draws (2 * k + 1) le_rfl
    change (match pref ⟨0, by omega⟩ with | .volResp r => r | _ => 0) *
        (2 - (∑ j : Fin k, match pref ⟨2 * j.1 + 2, by omega⟩ with
          | .containsResp true => (1 : ℝ) | _ => 0) / (k : ℝ)) = _
    have h0 : pref ⟨0, by omega⟩ = .volResp v := by
      simpa [pref] using hpref_spec (2 * k + 1) le_rfl draws ⟨0, by omega⟩
    rw [h0]
    congr 2
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : pref ⟨2 * j.1 + 2, by omega⟩ =
        .containsResp (decide (draws ⟨2 * j.1 + 1, by omega⟩ 0 ∈ F 1)) := by
      have h1 := hpref_spec (2 * k + 1) le_rfl draws ⟨2 * j.1 + 2, by omega⟩
      have hne0 : 2 * j.1 + 2 ≠ 0 := by omega
      have heven : ¬ (2 * j.1 + 2) % 2 = 1 := by omega
      simp only [hne0, ↓reduceIte, heven] at h1
      have hsub : (⟨2 * j.1 + 2 - 1, by omega⟩ : Fin (2 * k + 1)) = ⟨2 * j.1 + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      simpa [pref, hsub] using h1
    rw [hj]
    dsimp only [X]
    by_cases hmem : draws ⟨2 * j.1 + 1, by omega⟩ 0 ∈ F 1 <;> simp [hmem]
  let p : ℝ := (volume (F 0 ∩ F 1)).toReal / v
  have hp_nonneg : 0 ≤ p := div_nonneg ENNReal.toReal_nonneg hv_pos.le
  have hp_le_one : p ≤ 1 := by
    have hle : (volume (F 0 ∩ F 1)).toReal ≤ v := by
      rw [← (hF 0).2.2]
      exact ENNReal.toReal_mono (hF 0).2.1.ne (measure_mono Set.inter_subset_left)
    exact (div_le_one hv_pos).mpr hle
  have hvol_union : (volume (⋃ i : Fin 2, F i)).toReal = v * (2 - p) := by
    have hu : (⋃ i : Fin 2, F i) = F 0 ∪ F 1 := by
      ext x; simp only [Set.mem_iUnion, Set.mem_union]
      exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> [exact Or.inl hi; exact Or.inr hi],
        fun h ↦ h.elim (fun h0 ↦ ⟨0, h0⟩) (fun h1 ↦ ⟨1, h1⟩)⟩
    rw [hu]
    have hadd := measure_union_add_inter (μ := volume) (s := F 0) (hF 1).1
    have hfin_u : volume (F 0 ∪ F 1) ≠ ∞ :=
      ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨(hF 0).2.1, (hF 1).2.1⟩)).ne
    have hfin_i : volume (F 0 ∩ F 1) ≠ ∞ :=
      ((measure_mono Set.inter_subset_left).trans_lt (hF 0).2.1).ne
    have htoReal : (volume (F 0 ∪ F 1)).toReal + (volume (F 0 ∩ F 1)).toReal = v + v := by
      rw [← ENNReal.toReal_add hfin_u hfin_i, hadd, ENNReal.toReal_add (hF 0).2.1.ne
        (hF 1).2.1.ne, (hF 0).2.2, (hF 1).2.2]
    have hmul : p * v = (volume (F 0 ∩ F 1)).toReal := div_mul_cancel₀ _ hv_pos.ne'
    linarith
  have hX_meas (j : Fin k) : Measurable (X j) := by
    have hset : MeasurableSet {d : ContinuousSampleDraw 2 2 (2 * k + 1) |
        d ⟨2 * j.1 + 1, by omega⟩ 0 ∈ F 1} :=
      (hF 1).1.preimage ((measurable_pi_apply 0).comp
        (measurable_pi_apply (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * k + 1))))
    exact measurable_const.ite hset measurable_const
  have hX_int (j : Fin k) : ∫ draws, X j draws ∂μ = p := by
    let νStep : Measure (Fin 2 → Fin 2 → ℝ) := Measure.pi fun i : Fin 2 ↦ uniformOnSet (F i)
    have hmp1 := measurePreserving_eval (fun _ : Fin (2 * k + 1) ↦ νStep) ⟨2 * j.1 + 1, by omega⟩
    have hmp2 := measurePreserving_eval (fun i : Fin 2 ↦ uniformOnSet (F i)) (0 : Fin 2)
    have hcomp := hmp2.comp hmp1
    have hg_meas : Measurable (fun pt : Fin 2 → ℝ ↦ if pt ∈ F 1 then (1 : ℝ) else 0) :=
      measurable_const.ite (hF 1).1 measurable_const
    have h1 : ∫ draws, X j draws ∂μ =
        ∫ pt : Fin 2 → ℝ, (if pt ∈ F 1 then (1 : ℝ) else 0) ∂(uniformOnSet (F 0)) := by
      rw [← hcomp.map_eq, integral_map hcomp.measurable.aemeasurable hg_meas.aestronglyMeasurable]
      rfl
    rw [h1]
    have hind : (fun pt : Fin 2 → ℝ ↦ if pt ∈ F 1 then (1 : ℝ) else 0) =
        (F 1).indicator (fun _ ↦ (1 : ℝ)) := by
      funext pt; simp [Set.indicator]
    rw [hind, integral_indicator_const _ (hF 1).1, smul_eq_mul, mul_one, Measure.real,
      uniformOnSet, _root_.smul_apply, smul_eq_mul, Measure.restrict_apply (hF 1).1,
      Set.inter_comm, ENNReal.toReal_mul, ENNReal.toReal_inv, (hF 0).2.2, inv_mul_eq_div]
  have hX_sq_int (j : Fin k) : ∫ draws, (X j draws - p) ^ 2 ∂μ = p - p ^ 2 := by
    have hexp : (fun draws ↦ (X j draws - p) ^ 2) =
        fun draws ↦ (1 - 2 * p) * X j draws + p ^ 2 := by
      funext draws
      dsimp only [X]
      split_ifs <;> ring
    rw [hexp]
    have hXi : Integrable (X j) μ :=
      (integrable_const (1 : ℝ)).mono' (hX_meas j).aestronglyMeasurable
        (Filter.Eventually.of_forall fun d ↦ by
          rw [Real.norm_eq_abs]; dsimp only [X]; split_ifs <;> norm_num)
    rw [integral_add (hXi.const_mul _) (integrable_const _), integral_const_mul, hX_int j,
      integral_const, probReal_univ, one_smul]
    ring
  have hX_cross (j₁ j₂ : Fin k) (hne : j₁ ≠ j₂) :
      ∫ draws, (X j₁ draws - p) * (X j₂ draws - p) ∂μ = 0 := by
    let t1 : Fin (2 * k + 1) := ⟨2 * j₁.1 + 1, by omega⟩
    let t2 : Fin (2 * k + 1) := ⟨2 * j₂.1 + 1, by omega⟩
    have ht_ne : t2 ≠ t1 := fun h ↦
      hne (Fin.ext (by have := congrArg Fin.val h; dsimp [t1, t2] at this; omega))
    let νStep : Measure (Fin 2 → Fin 2 → ℝ) := Measure.pi fun i : Fin 2 ↦ uniformOnSet (F i)
    let e := MeasurableEquiv.piEquivPiSubtypeProd
      (fun _ : Fin (2 * k + 1) ↦ Fin 2 → Fin 2 → ℝ) (· = t1)
    let μ1 := Measure.pi fun _ : {t : Fin (2 * k + 1) // t = t1} ↦ νStep
    have hmp := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : Fin (2 * k + 1) ↦ νStep) (· = t1)
    let f1 : ({t : Fin (2 * k + 1) // t = t1} → Fin 2 → Fin 2 → ℝ) → ℝ :=
      fun sub ↦ (if sub ⟨t1, rfl⟩ 0 ∈ F 1 then 1 else 0) - p
    let f2 : ({t : Fin (2 * k + 1) // ¬ t = t1} → Fin 2 → Fin 2 → ℝ) → ℝ :=
      fun rest ↦ (if rest ⟨t2, ht_ne⟩ 0 ∈ F 1 then 1 else 0) - p
    have heq_prod : (fun draws : ContinuousSampleDraw 2 2 (2 * k + 1) ↦
          (X j₁ draws - p) * (X j₂ draws - p)) =
        fun draws ↦ f1 (e draws).1 * f2 (e draws).2 := by
      funext draws
      simp [X, f1, f2, e, t1, t2, MeasurableEquiv.piEquivPiSubtypeProd,
        Equiv.piEquivPiSubtypeProd]
    change ∫ draws, (X j₁ draws - p) * (X j₂ draws - p) ∂(Measure.pi fun _ ↦ νStep) = 0
    rw [heq_prod, hmp.integral_comp' (g := fun q ↦ f1 q.1 * f2 q.2),
      MeasureTheory.integral_prod_mul f1 f2]
    have hf1_zero : ∫ sub, f1 sub ∂μ1 = 0 := by
      have hmp1 := measurePreserving_eval
        (fun _ : {t : Fin (2 * k + 1) // t = t1} ↦ νStep) ⟨t1, rfl⟩
      have hmp2 := measurePreserving_eval (fun i : Fin 2 ↦ uniformOnSet (F i)) (0 : Fin 2)
      have hcomp := hmp2.comp hmp1
      have hg_meas : Measurable (fun pt : Fin 2 → ℝ ↦ (if pt ∈ F 1 then (1 : ℝ) else 0) - p) :=
        (measurable_const.ite (hF 1).1 measurable_const).sub measurable_const
      have h1 : ∫ sub, f1 sub ∂μ1 =
          ∫ pt : Fin 2 → ℝ, ((if pt ∈ F 1 then (1 : ℝ) else 0) - p) ∂(uniformOnSet (F 0)) := by
        rw [← hcomp.map_eq, integral_map hcomp.measurable.aemeasurable hg_meas.aestronglyMeasurable]
        rfl
      rw [h1]
      have hi : Integrable (fun pt : Fin 2 → ℝ ↦ if pt ∈ F 1 then (1 : ℝ) else 0)
          (uniformOnSet (F 0)) :=
        (integrable_const (1 : ℝ)).mono'
          (measurable_const.ite (hF 1).1 measurable_const).aestronglyMeasurable
          (Filter.Eventually.of_forall fun pt ↦ by rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
      rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]
      have hind : (fun pt : Fin 2 → ℝ ↦ if pt ∈ F 1 then (1 : ℝ) else 0) =
          (F 1).indicator (fun _ ↦ (1 : ℝ)) := by funext pt; simp [Set.indicator]
      rw [hind, integral_indicator_const _ (hF 1).1, smul_eq_mul, mul_one, Measure.real,
        uniformOnSet, _root_.smul_apply, smul_eq_mul, Measure.restrict_apply (hF 1).1,
        Set.inter_comm, ENNReal.toReal_mul, ENNReal.toReal_inv, (hF 0).2.2, inv_mul_eq_div]
      simp [p]
    exact mul_eq_zero_of_left (by convert hf1_zero) _
  let Z (draws : ContinuousSampleDraw 2 2 (2 * k + 1)) : ℝ :=
    ((∑ j : Fin k, (X j draws - p)) / (k : ℝ)) ^ 2
  have hZ_meas : Measurable Z :=
    (((Finset.measurable_sum Finset.univ fun j _ ↦ (hX_meas j).sub measurable_const).div_const
      (k : ℝ)).pow_const 2)
  have hZ_bd (draws : ContinuousSampleDraw 2 2 (2 * k + 1)) : ‖Z draws‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hterm : ∀ j : Fin k, |X j draws - p| ≤ 1 := fun j ↦ by
      dsimp only [X]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    have hsum : |∑ j : Fin k, (X j draws - p)| ≤ (k : ℝ) := by
      calc |∑ j : Fin k, (X j draws - p)|
          ≤ ∑ j : Fin k, |X j draws - p| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin k, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hterm j
        _ = (k : ℝ) := by simp
    have hdiv : |(∑ j : Fin k, (X j draws - p)) / (k : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hk_pos, div_le_one hk_pos]
      exact hsum
    nlinarith [sq_abs ((∑ j : Fin k, (X j draws - p)) / (k : ℝ)),
      abs_nonneg ((∑ j : Fin k, (X j draws - p)) / (k : ℝ))]
  have hZ_int : Integrable Z μ :=
    (integrable_const (1 : ℝ)).mono' hZ_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall hZ_bd)
  have hZ_exp : ∫ draws, Z draws ∂μ ≤ 1 / 112 := by
    have hexp : Z = fun draws ↦
        (∑ j₁ : Fin k, ∑ j₂ : Fin k, (X j₁ draws - p) * (X j₂ draws - p)) / ((k : ℝ) ^ 2) := by
      funext draws
      dsimp only [Z]
      rw [div_pow, sq, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.mul_sum _ _ _
    have hint_pair (j₁ j₂ : Fin k) :
        Integrable (fun draws ↦ (X j₁ draws - p) * (X j₂ draws - p)) μ :=
      (integrable_const (1 : ℝ)).mono'
        (((hX_meas j₁).sub measurable_const).mul
          ((hX_meas j₂).sub measurable_const)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun draws ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          have h1 : |X j₁ draws - p| ≤ 1 := by
            dsimp only [X]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
          have h2 : |X j₂ draws - p| ≤ 1 := by
            dsimp only [X]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
          nlinarith [abs_nonneg (X j₁ draws - p), abs_nonneg (X j₂ draws - p)])
    rw [hexp, integral_div, integral_finsetSum Finset.univ fun j₁ _ ↦
      integrable_finsetSum Finset.univ fun j₂ _ ↦ hint_pair j₁ j₂]
    have hinner (j₁ : Fin k) :
        (∫ draws, ∑ j₂ : Fin k, (X j₁ draws - p) * (X j₂ draws - p) ∂μ) = p - p ^ 2 := by
      rw [integral_finsetSum Finset.univ fun j₂ _ ↦ hint_pair j₁ j₂,
        Finset.sum_eq_single j₁ (fun j₂ _ hne ↦ hX_cross j₁ j₂ hne.symm)
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simpa only [← sq] using hX_sq_int j₁
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hvar : p - p ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    have hdiv_le : ((k : ℝ) * (p - p ^ 2)) / ((k : ℝ) ^ 2) ≤ 1 / 112 := by
      rw [div_le_div_iff₀ (pow_pos hk_pos 2) (by norm_num)]
      nlinarith
    exact hdiv_le
  let E : Set (ContinuousSampleDraw 2 2 (2 * k + 1)) := {draws | (1 / 36 : ℝ) ≤ Z draws}
  have hE_meas : MeasurableSet E := measurableSet_le measurable_const hZ_meas
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun d ↦ sq_nonneg ((∑ j : Fin k, (X j d - p)) / (k : ℝ)))
    hZ_int (1 / 36 : ℝ)
  have hE_le : μ.real E ≤ 1 / 3 := by
    have h1 : (1 / 36 : ℝ) * μ.real E ≤ 1 / 112 := hmarkov.trans hZ_exp
    linarith
  have hEc_ge : (2 / 3 : ℝ) ≤ μ.real Eᶜ := by
    rw [probReal_compl_eq_one_sub hE_meas]
    linarith
  have hsub : Eᶜ ⊆ {draws | IsEpsApprox (1 / 6) (volume (⋃ i : Fin 2, F i)).toReal
      (continuousExecFinish (twoSetAlg k) F () draws)} := by
    intro draws hdraws
    have hlt : Z draws < 1 / 36 := not_le.mp hdraws
    have habs : |(∑ j : Fin k, (X j draws - p)) / (k : ℝ)| ≤ 1 / 6 := by
      have hsq : ((∑ j : Fin k, (X j draws - p)) / (k : ℝ)) ^ 2 ≤ (1 / 6 : ℝ) ^ 2 := by
        dsimp only [Z] at hlt; linarith
      nlinarith [sq_abs ((∑ j : Fin k, (X j draws - p)) / (k : ℝ)),
        abs_nonneg ((∑ j : Fin k, (X j draws - p)) / (k : ℝ))]
    have hsum_rew : (∑ j : Fin k, (X j draws - p)) / (k : ℝ) =
        (∑ j : Fin k, X j draws) / (k : ℝ) - p := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hk_pos.ne']
    rw [hsum_rew] at habs
    change IsEpsApprox (1 / 6) (volume (⋃ i : Fin 2, F i)).toReal
      (continuousExecFinish (twoSetAlg k) F () draws)
    rw [isEpsApprox_iff, hfin_eq draws, hvol_union]
    have hdiff : v * (2 - (∑ j : Fin k, X j draws) / (k : ℝ)) - v * (2 - p) =
        -(v * ((∑ j : Fin k, X j draws) / (k : ℝ) - p)) := by ring
    rw [hdiff, abs_neg, abs_mul, abs_of_pos hv_pos]
    have hge1 : 1 ≤ 2 - p := by linarith
    nlinarith
  have hprod_eq : ((Measure.dirac ()).prod μ)
        {q : Unit × ContinuousSampleDraw 2 2 (2 * k + 1) |
          IsEpsApprox (1 / 6) (volume (⋃ i : Fin 2, F i)).toReal
            (continuousExecFinish (twoSetAlg k) F q.1 q.2)} =
      μ {draws | IsEpsApprox (1 / 6) (volume (⋃ i : Fin 2, F i)).toReal
        (continuousExecFinish (twoSetAlg k) F () draws)} := by
    have hS_meas : MeasurableSet {q : Unit × ContinuousSampleDraw 2 2 (2 * k + 1) |
        IsEpsApprox (1 / 6) (volume (⋃ i : Fin 2, F i)).toReal
          (continuousExecFinish (twoSetAlg k) F q.1 q.2)} := by
      have hS_eq : {q : Unit × ContinuousSampleDraw 2 2 (2 * k + 1) |
          IsEpsApprox (1 / 6) (volume (⋃ i : Fin 2, F i)).toReal
            (continuousExecFinish (twoSetAlg k) F q.1 q.2)} =
          {q | |continuousExecFinish (twoSetAlg k) F q.1 q.2 -
            (volume (⋃ i : Fin 2, F i)).toReal| ≤
            (1 / 6 : ℝ) * (volume (⋃ i : Fin 2, F i)).toReal} := by
        ext q; exact isEpsApprox_iff
      rw [hS_eq]
      exact measurableSet_le (continuous_abs.measurable.comp
        ((measurable_continuousExecFinish (twoSetAlg k) F fun i ↦ (hF i).1).sub_const _))
        measurable_const
    rw [Measure.prod_apply hS_meas, lintegral_dirac' () Measurable.of_discrete]
    rfl
  rw [hprod_eq]
  calc ENNReal.ofReal (2 / 3)
      ≤ ENNReal.ofReal (μ.real Eᶜ) := ENNReal.ofReal_le_ofReal hEc_ge
    _ = μ Eᶜ := ENNReal.ofReal_toReal (measure_ne_top μ _)
    _ ≤ μ {draws | IsEpsApprox (1 / 6) (volume (⋃ i : Fin 2, F i)).toReal
          (continuousExecFinish (twoSetAlg k) F () draws)} := measure_mono hsub

/-- Intended-domain witness for `SolvesContinuousUnionVolume`: exhibits two disjoint equiponderous
unit squares `[0, 1]^2` and `[1, 2] × [0, 1]` in `ℝ^2` together with a concrete `57`-query
inclusion-exclusion estimator achieving `(1 + 1/6)`-approximation with probability `≥ 2/3` on
every pair of equiponderous axis-aligned polygons in `ℝ^2`. -/
theorem exists_solvesContinuousUnionVolume_two :
    ∃ (O : Fin 2 → Set (Fin 2 → ℝ))
      (alg : RandomizedUnionQueryAlg Unit 2 (Fin 2 → ℝ) 57),
      (∀ i, IsAxisAlignedPolygon2D (O i)) ∧
      AreEquiponderous O ∧
      (volume (⋃ i : Fin 2, O i)).toReal = 2 ∧
      SolvesContinuousUnionVolume (Measure.dirac ()) alg (1 / 6) := by
  let O0 : Finset (ℤ × ℤ) := {(0, 0)}
  let O1 : Finset (ℤ × ℤ) := {(1, 0)}
  let O : Fin 2 → Set (Fin 2 → ℝ) := fun i ↦ if i = 0 then blowUp2D O0 else blowUp2D O1
  have hpoly : ∀ i : Fin 2, IsAxisAlignedPolygon2D (O i) := fun i ↦ by
    fin_cases i
    · exact isAxisAlignedPolygon2D_blowUp2D (Finset.singleton_nonempty _)
    · exact isAxisAlignedPolygon2D_blowUp2D (Finset.singleton_nonempty _)
  have hequip : AreEquiponderous O := by
    have := areEquiponderous_blowUp2D (N := 2) (by omega)
      (O := fun i : Fin 2 ↦ if i = 0 then O0 else O1)
      (fun i ↦ by fin_cases i <;> exact Finset.singleton_nonempty _)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [O0, O1])
    convert this using 1
    funext i; fin_cases i <;> rfl
  have hvol : (volume (⋃ i : Fin 2, O i)).toReal = 2 := by
    have hunion : (⋃ i : Fin 2, O i) = blowUp2D ({(0, 0), (1, 0)} : Finset (ℤ × ℤ)) := by
      ext x
      simp only [Set.mem_iUnion, blowUp2D, mem_unitCubeBlowUp_iff, Finset.mem_image,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨i, hi⟩
        fin_cases i
        · have hi' : x ∈ blowUp2D O0 := by simpa [O] using hi
          rw [blowUp2D, mem_unitCubeBlowUp_iff] at hi'
          rcases hi' with ⟨z, hz, hxz⟩
          rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
          rw [Finset.mem_singleton] at hp; subst hp
          exact ⟨toVec2 (0, 0), ⟨(0, 0), Or.inl rfl, rfl⟩, hxz⟩
        · have hi' : x ∈ blowUp2D O1 := by simpa [O] using hi
          rw [blowUp2D, mem_unitCubeBlowUp_iff] at hi'
          rcases hi' with ⟨z, hz, hxz⟩
          rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
          rw [Finset.mem_singleton] at hp; subst hp
          exact ⟨toVec2 (1, 0), ⟨(1, 0), Or.inr rfl, rfl⟩, hxz⟩
      · rintro ⟨z, ⟨p, rfl | rfl, rfl⟩, hxz⟩
        · exact ⟨0, by simp [O, O0, blowUp2D, mem_unitCubeBlowUp_iff, hxz]⟩
        · exact ⟨1, by simp [O, O1, blowUp2D, mem_unitCubeBlowUp_iff, hxz]⟩
    rw [hunion, volume_blowUp2D]
    have hcard : ({(0, 0), (1, 0)} : Finset (ℤ × ℤ)).card = 2 := by decide
    rw [hcard]; simp
  exact ⟨O, twoSetAlg 28, hpoly, hequip, hvol, solves_twoSetAlg le_rfl⟩

end Papers.arxiv_2410_00996
