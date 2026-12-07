module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. A. Galyaev, Yu. L. Sachkov,
   "Lorentzian problems on the Heisenberg group" ("Лоренцева задача на группе Гейзенберга"),
   arXiv:2407.07379 (2025-07-08), https://arxiv.org/abs/2407.07379. Original paper copyright
   (c) 2024-2025 I. A. Galyaev, Yu. L. Sachkov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07379.Defs
public import Papers.arxiv_2407_07379.FirstProblem
public import Papers.arxiv_2407_07379.SecondReachability
public import PaperLib.Geometry.Lorentzian.LipschitzCausal
public import PaperLib.Geometry.Lorentzian.UnitSpeedCurve

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.Riemannian.Coercive
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Intrinsic Lorentzian Causal Geometry on the Heisenberg Group

Bridges the control-theoretic formalization of I. A. Galyaev and Yu. L. Sachkov, *Lorentzian
problems on the Heisenberg group* (`arXiv:2407.07379`, Sections 1, 2.4, and 3.4), with the
intrinsic differential-geometric Lorentzian causality and unit-speed curve theory in
`TauCeti.Manifold` (`PaperLib.Geometry.Lorentzian.{Basic,LipschitzCausal,UnitSpeedCurve}`):

* **Lie-algebra vs. tangent-space causal character**: exact equivalences between Lie-algebra
  predicates (`IsTimelikeAlg`, `IsSpacelikeAlg`, `IsLightlikeAlg`, `IsNonspacelikeAlg`) and
  intrinsic tangent-vector predicates (`IsTimelikeVector`, `IsSpacelikeVector`, `IsLightlikeVector`,
  `IsCausalVector`, `IsFutureCausalVector`) for `lorentzMetric1`, `lorentzMetric2`, and
  `lorentzMetric3`, plus classification of the center `X₃ = vecT`.
* **Future-directed causal curves and arc-length reparametrization**: equivalences between
  `IsLipFutureCausalCurveOn` and `IsAdmissible1`/`2`/`3` (modulo a.e. nonvanishing velocity),
  specialization to `normTraj1`, and unit-speed reparametrization via
  `exists_unitSpeed_reparam_isLipFutureCausalCurveOn`.
* **Causal past duality**: time-reversal equivalence
  `q₁ ∈ causalPast F U q₀ ↔ q₀ ∈ causalFuture F U q₁` and left-translation equivariance of
  `causalPast`.
* **Causality vs. non-causality and global hyperbolicity**: closed smooth future-directed timelike
  loop for `lorentzMetric1` refuting `IsCausalSpacetime` and `IsLipCausalSpacetime`; causality,
  reachability identification (`CausalLe` / `LipCausalLe` iff `reachableSet2`), compact causal
  segments, and global hyperbolicity (`IsLipGloballyHyperbolic 2` and `IsGloballyHyperbolic 2`)
  for `(ℝ × ℝ × ℝ, lorentzMetric2, timeOrientation2)`.

## Main declarations

In `namespace Papers.arxiv_2407_07379`:

* `isTimelikeVector_lorentzMetric1_iff`, `isSpacelikeVector_lorentzMetric1_iff`,
  `isLightlikeVector_lorentzMetric1_iff`, `isCausalVector_lorentzMetric1_iff`, and analogues for
  `lorentzMetric2` and `lorentzMetric3`.
* `vecT_eq_vecY1_add_vecY3`, `isTimelikeVector_lorentzMetric1_vecT`,
  `isSpacelikeVector_lorentzMetric2_vecT`, `isLightlikeVector_lorentzMetric3_vecT`.
* `mem_controlSet1_iff_isFutureCausalVector`, `mem_controlSet2_iff_isFutureCausalVector`,
  `mem_controlSet3_iff_isFutureCausalVector`.
* `isAdmissible1_of_isLipFutureCausalCurveOn`, `isAdmissible2_of_isLipFutureCausalCurveOn`,
  `isAdmissible3_of_isLipFutureCausalCurveOn`, and converses under a.e. nonzero / timelike velocity.
* `exists_unitSpeed_reparam_lorentzMetric1`, `exists_unitSpeed_reparam_lorentzMetric2`,
  `exists_unitSpeed_reparam_lorentzMetric3`.
* `mem_causalPast_iff_mem_causalFuture`, `mem_causalPast_symmLeftMul_iff`.
* `closedTimelikeLoop1`, `not_isCausalSpacetime_timeOrientation1`,
  `not_isLipCausalSpacetime_timeOrientation1`.
* `isLipCausalSpacetime_timeOrientation2`, `isCausalSpacetime_timeOrientation2`,
  `lipCausalLe_timeOrientation2_iff_mem_reachableSet2`,
  `isCompact_lipCausalSegment_timeOrientation2`, `isLipGloballyHyperbolic_lorentzMetric2`,
  `isGloballyHyperbolic_lorentzMetric2`.

## Source correspondence

* `main.tex` (`arXiv:2407.07379`, 2025-07-08):
  - Section 1 (lines 87–88, 97, 104–109): causal character, arc-length reparametrization, causal
    past/future duality, and Heisenberg left-invariant frame `(X₁, X₂, X₃)`.
  - Section 2.4 (lines 376–391): non-causality of the first Lorentzian problem.
  - Section 3.4 (line 602): causality, compactness of causal segments, and global hyperbolicity of
    the second Lorentzian problem.

## Formalization Notes

* `TauCeti.Manifold.IsCausalVector` and `TauCeti.Manifold.IsLightlikeVector` require `v ≠ 0`,
  whereas `IsNonspacelikeAlg` and `IsLightlikeAlg` allow `u = 0`; the equivalences record `v ≠ 0`
  (and `v = 0 ∨ IsFutureCausalVector ...` for control cones) explicitly.
* In `SecondReachability.lean`, `reachableSet2` restores the future-cone condition `|y| ≤ x` and
  left-translation equivariance by `q₀`, matching `LipCausalLe timeOrientation2 x y` and yielding
  global hyperbolicity of `(ℝ × ℝ × ℝ, lorentzMetric2, timeOrientation2)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_07379

open Bundle Filter MeasureTheory Set Topology Heisenberg TauCeti.Manifold
open scoped ContDiff ENNReal Manifold NNReal

/-! ### 1. Lie-Algebra and Tangent-Space Causal Character Equivalences -/

section CausalCharacter

theorem lorentzMetric1_timeOrientation1_apply (p : ℝ × ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    lorentzMetric1 p (timeOrientation1 p) v = -((frameEquiv12 p).symm v).2.2 := by
  rw [lorentzMetric1_apply, timeOrientation1_apply, lorentzBilin1_def]
  simp only [frameEquiv12_symm_fst, frameEquiv12_symm_snd_fst, frameEquiv12_symm_snd_snd,
    vecT_def]
  ring

theorem lorentzMetric2_timeOrientation2_apply (p : ℝ × ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    lorentzMetric2 p (timeOrientation2 p) v = -((frameEquiv12 p).symm v).1 := by
  rw [lorentzMetric2_apply, timeOrientation2_apply, lorentzBilin23_def]
  simp only [frameEquiv12_symm_fst, frameEquiv12_symm_snd_fst, frameEquiv12_symm_snd_snd,
    vecX_def]
  ring

theorem lorentzMetric3_timeOrientation3_apply (p : ℝ × ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    lorentzMetric3 p (timeOrientation3 p) v = -((frameEquiv3 p).symm v).1 := by
  rw [lorentzMetric3_apply, timeOrientation3_apply, lorentzBilin23_def]
  simp only [frameEquiv3_symm_fst, frameEquiv3_symm_snd_fst, frameEquiv3_symm_snd_snd,
    vecY1_fst, vecY1_snd_fst, vecY1_snd_snd]; ring

theorem isTimelikeVector_lorentzMetric1_iff (p : ℝ × ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    IsTimelikeVector lorentzMetric1 p v ↔ IsTimelikeAlg lorentzQuad1 ((frameEquiv12 p).symm v) := by
  simp only [isTimelikeVector_iff, isTimelikeAlg_iff, lorentzMetric1_apply, lorentzBilin1_self]

theorem isSpacelikeVector_lorentzMetric1_iff (p : ℝ × ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    IsSpacelikeVector lorentzMetric1 p v ↔
      IsSpacelikeAlg lorentzQuad1 ((frameEquiv12 p).symm v) := by
  simp only [isSpacelikeVector_iff, isSpacelikeAlg_iff, lorentzMetric1_apply, lorentzBilin1_self]

theorem isLightlikeVector_lorentzMetric1_iff (p : ℝ × ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    IsLightlikeVector lorentzMetric1 p v ↔
      IsLightlikeAlg lorentzQuad1 ((frameEquiv12 p).symm v) ∧ (v : ℝ × ℝ × ℝ) ≠ 0 := by
  simp only [isLightlikeVector_iff, isLightlikeAlg_iff, lorentzMetric1_apply, lorentzBilin1_self]

theorem isCausalVector_lorentzMetric1_iff (p : ℝ × ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    IsCausalVector lorentzMetric1 p v ↔
      IsNonspacelikeAlg lorentzQuad1 ((frameEquiv12 p).symm v) ∧ (v : ℝ × ℝ × ℝ) ≠ 0 := by
  simp only [isCausalVector_iff, isNonspacelikeAlg_iff, lorentzMetric1_apply, lorentzBilin1_self]

theorem isTimelikeVector_lorentzMetric2_iff (p : ℝ × ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    IsTimelikeVector lorentzMetric2 p v ↔
      IsTimelikeAlg lorentzQuad23 ((frameEquiv12 p).symm v) := by
  simp only [isTimelikeVector_iff, isTimelikeAlg_iff, lorentzMetric2_apply, lorentzBilin23_self]

theorem isSpacelikeVector_lorentzMetric2_iff (p : ℝ × ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    IsSpacelikeVector lorentzMetric2 p v ↔
      IsSpacelikeAlg lorentzQuad23 ((frameEquiv12 p).symm v) := by
  simp only [isSpacelikeVector_iff, isSpacelikeAlg_iff, lorentzMetric2_apply, lorentzBilin23_self]

theorem isLightlikeVector_lorentzMetric2_iff (p : ℝ × ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    IsLightlikeVector lorentzMetric2 p v ↔
      IsLightlikeAlg lorentzQuad23 ((frameEquiv12 p).symm v) ∧ (v : ℝ × ℝ × ℝ) ≠ 0 := by
  simp only [isLightlikeVector_iff, isLightlikeAlg_iff, lorentzMetric2_apply, lorentzBilin23_self]

theorem isCausalVector_lorentzMetric2_iff (p : ℝ × ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    IsCausalVector lorentzMetric2 p v ↔
      IsNonspacelikeAlg lorentzQuad23 ((frameEquiv12 p).symm v) ∧ (v : ℝ × ℝ × ℝ) ≠ 0 := by
  simp only [isCausalVector_iff, isNonspacelikeAlg_iff, lorentzMetric2_apply, lorentzBilin23_self]

theorem isTimelikeVector_lorentzMetric3_iff (p : ℝ × ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    IsTimelikeVector lorentzMetric3 p v ↔ IsTimelikeAlg lorentzQuad23 ((frameEquiv3 p).symm v) := by
  simp only [isTimelikeVector_iff, isTimelikeAlg_iff, lorentzMetric3_apply, lorentzBilin23_self]

theorem isSpacelikeVector_lorentzMetric3_iff (p : ℝ × ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    IsSpacelikeVector lorentzMetric3 p v ↔
      IsSpacelikeAlg lorentzQuad23 ((frameEquiv3 p).symm v) := by
  simp only [isSpacelikeVector_iff, isSpacelikeAlg_iff, lorentzMetric3_apply, lorentzBilin23_self]

theorem isLightlikeVector_lorentzMetric3_iff (p : ℝ × ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    IsLightlikeVector lorentzMetric3 p v ↔
      IsLightlikeAlg lorentzQuad23 ((frameEquiv3 p).symm v) ∧ (v : ℝ × ℝ × ℝ) ≠ 0 := by
  simp only [isLightlikeVector_iff, isLightlikeAlg_iff, lorentzMetric3_apply, lorentzBilin23_self]

theorem isCausalVector_lorentzMetric3_iff (p : ℝ × ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    IsCausalVector lorentzMetric3 p v ↔
      IsNonspacelikeAlg lorentzQuad23 ((frameEquiv3 p).symm v) ∧ (v : ℝ × ℝ × ℝ) ≠ 0 := by
  simp only [isCausalVector_iff, isNonspacelikeAlg_iff, lorentzMetric3_apply, lorentzBilin23_self]

/-- Center identity `X₃ = Y₁ + Y₃`. -/
theorem vecT_eq_vecY1_add_vecY3 (p : ℝ × ℝ × ℝ) : vecT p = vecY1 p + vecY3 p := by
  ext <;> simp [vecT_def, vecY1_def, vecY3_def]; ring

theorem isFutureTimelikeVector_timeOrientation1_vecT (p : ℝ × ℝ × ℝ) :
    IsFutureTimelikeVector timeOrientation1 p (vecT p) := by
  simpa only [timeOrientation1_apply] using timeOrientation1.isFutureTimelikeVector_self p

theorem isTimelikeVector_lorentzMetric1_vecT (p : ℝ × ℝ × ℝ) :
    IsTimelikeVector lorentzMetric1 p (vecT p) :=
  (isFutureTimelikeVector_timeOrientation1_vecT p).isTimelikeVector

theorem isSpacelikeVector_lorentzMetric2_vecT (p : ℝ × ℝ × ℝ) :
    IsSpacelikeVector lorentzMetric2 p (vecT p) := by
  let v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p := vecT p
  change IsSpacelikeVector lorentzMetric2 p v
  rw [isSpacelikeVector_lorentzMetric2_iff, isSpacelikeAlg_iff, lorentzQuad23_def]
  simp [v, vecT_def]

theorem isLightlikeVector_lorentzMetric3_vecT (p : ℝ × ℝ × ℝ) :
    IsLightlikeVector lorentzMetric3 p (vecT p) := by
  let v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p := vecT p
  change IsLightlikeVector lorentzMetric3 p v
  rw [isLightlikeVector_lorentzMetric3_iff, isLightlikeAlg_iff, lorentzQuad23_def]
  refine ⟨by simp [v, vecT_def], fun h0 ↦ ?_⟩
  have h0' : (v : ℝ × ℝ × ℝ) = (0, 0, 0) := h0
  have := congrArg (fun q : ℝ × ℝ × ℝ ↦ q.2.2) h0'
  simp [v, vecT_def] at this

theorem isFutureCausalVector_timeOrientation3_vecT (p : ℝ × ℝ × ℝ) :
    IsFutureCausalVector timeOrientation3 p (vecT p) := by
  let v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p := vecT p
  change IsFutureCausalVector timeOrientation3 p v
  have hv := ((isLightlikeVector_lorentzMetric3_iff p v).mp
    (isLightlikeVector_lorentzMetric3_vecT p)).1
  rw [isLightlikeAlg_iff] at hv
  rw [isFutureCausalVector_iff, lorentzMetric3_apply, lorentzBilin23_self,
    lorentzMetric3_timeOrientation3_apply, hv]
  refine ⟨le_rfl, ?_⟩
  simp [v, vecT_def]

private lemma controlSet_iff_zero_or_future {F : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ)}
    {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (M := ℝ × ℝ × ℝ)}
    {τ : TimeOrientation g} {p : ℝ × ℝ × ℝ} {U : Set (ℝ × ℝ × ℝ)}
    (hiff : ∀ v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p,
      (F.symm v ∈ U ↔ (v : ℝ × ℝ × ℝ) = 0 ∨ IsFutureCausalVector τ p v)) :
    ∀ v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p,
      IsFutureCausalVector τ p v ↔ F.symm v ∈ U ∧ (v : ℝ × ℝ × ℝ) ≠ 0 := by
  intro v; rw [hiff v]
  exact ⟨fun hv ↦ ⟨Or.inr hv, hv.ne_zero⟩, fun ⟨h, hne⟩ ↦ h.resolve_left hne⟩

theorem mem_controlSet1_iff_isFutureCausalVector (p : ℝ × ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    (frameEquiv12 p).symm v ∈ controlSet1 ↔
      (v : ℝ × ℝ × ℝ) = 0 ∨ IsFutureCausalVector timeOrientation1 p v := by
  rw [mem_controlSet1_iff, isFutureCausalVector_iff, lorentzMetric1_apply, lorentzBilin1_self,
    lorentzQuad1_def, lorentzMetric1_timeOrientation1_apply]
  constructor
  · rintro ⟨hq, hu3⟩
    rcases eq_or_lt_of_le hu3 with h0 | hpos
    · left
      exact (LinearEquiv.map_eq_zero_iff (frameEquiv12 p).symm).mp
        (eq_zero_of_mem_controlSet1_of_snd_snd_eq_zero (mem_controlSet1_iff.mpr ⟨hq, hu3⟩) h0.symm)
    · exact Or.inr ⟨hq, neg_lt_zero.mpr hpos⟩
  · rintro (hv0 | ⟨hq, hneg⟩)
    · have hzero : (frameEquiv12 p).symm v = 0 :=
        (LinearEquiv.map_eq_zero_iff (frameEquiv12 p).symm).mpr hv0
      rw [hzero]; simp
    · exact ⟨hq, (neg_lt_zero.mp hneg).le⟩

theorem isFutureCausalVector_timeOrientation1_iff (p : ℝ × ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    IsFutureCausalVector timeOrientation1 p v ↔
      (frameEquiv12 p).symm v ∈ controlSet1 ∧ (v : ℝ × ℝ × ℝ) ≠ 0 :=
  controlSet_iff_zero_or_future (mem_controlSet1_iff_isFutureCausalVector p) v

theorem mem_controlSet2_iff_isFutureCausalVector (p : ℝ × ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    (frameEquiv12 p).symm v ∈ controlSet2 ↔
      (v : ℝ × ℝ × ℝ) = 0 ∨ IsFutureCausalVector timeOrientation2 p v := by
  rw [mem_controlSet2_iff, isFutureCausalVector_iff, lorentzMetric2_apply, lorentzBilin23_self,
    lorentzQuad23_def, lorentzMetric2_timeOrientation2_apply]
  constructor
  · rintro ⟨hq, hu1⟩
    rcases eq_or_lt_of_le hu1 with h0 | hpos
    · left; set u := (frameEquiv12 p).symm v
      have hu0 : u = 0 := Prod.ext h0.symm
        (Prod.ext (show u.2.1 = 0 by nlinarith [sq_nonneg u.2.1, sq_nonneg u.2.2])
          (show u.2.2 = 0 by nlinarith [sq_nonneg u.2.1, sq_nonneg u.2.2]))
      exact (LinearEquiv.map_eq_zero_iff (frameEquiv12 p).symm).mp hu0
    · exact Or.inr ⟨hq, neg_lt_zero.mpr hpos⟩
  · rintro (hv0 | ⟨hq, hneg⟩)
    · have hzero : (frameEquiv12 p).symm v = 0 :=
        (LinearEquiv.map_eq_zero_iff (frameEquiv12 p).symm).mpr hv0
      rw [hzero]; simp
    · exact ⟨hq, (neg_lt_zero.mp hneg).le⟩

theorem isFutureCausalVector_timeOrientation2_iff (p : ℝ × ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    IsFutureCausalVector timeOrientation2 p v ↔
      (frameEquiv12 p).symm v ∈ controlSet2 ∧ (v : ℝ × ℝ × ℝ) ≠ 0 :=
  controlSet_iff_zero_or_future (mem_controlSet2_iff_isFutureCausalVector p) v

theorem mem_controlSet3_iff_isFutureCausalVector (p : ℝ × ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    (frameEquiv3 p).symm v ∈ controlSet3 ↔
      (v : ℝ × ℝ × ℝ) = 0 ∨ IsFutureCausalVector timeOrientation3 p v := by
  rw [mem_controlSet3_iff, isFutureCausalVector_iff, lorentzMetric3_apply, lorentzBilin23_self,
    lorentzQuad23_def, lorentzMetric3_timeOrientation3_apply]
  constructor
  · rintro ⟨hq, hu1⟩
    rcases eq_or_lt_of_le hu1 with h0 | hpos
    · left; set u := (frameEquiv3 p).symm v
      have hu0 : u = 0 := Prod.ext h0.symm
        (Prod.ext (show u.2.1 = 0 by nlinarith [sq_nonneg u.2.1, sq_nonneg u.2.2])
          (show u.2.2 = 0 by nlinarith [sq_nonneg u.2.1, sq_nonneg u.2.2]))
      exact (LinearEquiv.map_eq_zero_iff (frameEquiv3 p).symm).mp hu0
    · exact Or.inr ⟨by linarith, neg_lt_zero.mpr hpos⟩
  · rintro (hv0 | ⟨hq, hneg⟩)
    · have hzero : (frameEquiv3 p).symm v = 0 :=
        (LinearEquiv.map_eq_zero_iff (frameEquiv3 p).symm).mpr hv0
      rw [hzero]; simp
    · exact ⟨by linarith, (neg_lt_zero.mp hneg).le⟩

theorem isFutureCausalVector_timeOrientation3_iff (p : ℝ × ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    IsFutureCausalVector timeOrientation3 p v ↔
      (frameEquiv3 p).symm v ∈ controlSet3 ∧ (v : ℝ × ℝ × ℝ) ≠ 0 :=
  controlSet_iff_zero_or_future (mem_controlSet3_iff_isFutureCausalVector p) v

end CausalCharacter

/-! ### 2. Future-Directed Causal Curves and Arc-Length Reparametrization -/

section CausalCurvesAndArcLength

private lemma extChartAt_prod3_id (p : ℝ × ℝ × ℝ) :
    extChartAt 𝓘(ℝ, ℝ × ℝ × ℝ) p = PartialEquiv.refl (ℝ × ℝ × ℝ) := by
  ext x <;> simp

private lemma edist_prod3_eq (x y : ℝ × ℝ × ℝ) :
    @edist (ℝ × ℝ × ℝ) (MetricSpace.toEMetricSpace (γ := ℝ × ℝ × ℝ)).toPseudoEMetricSpace.toEDist
        x y =
      @edist (ℝ × ℝ × ℝ) (Prod.pseudoEMetricSpaceMax (α := ℝ) (β := ℝ × ℝ)).toEDist x y := by
  rw [@edist_dist (ℝ × ℝ × ℝ) (inferInstanceAs (PseudoMetricSpace (ℝ × ℝ × ℝ)))]

theorem isLocalLipschitzCurveOn_Icc_iff_exists_lipschitzOnWith {γ : ℝ → ℝ × ℝ × ℝ} {a b : ℝ} :
    IsLocalLipschitzCurveOn 𝓘(ℝ, ℝ × ℝ × ℝ) γ (Icc a b) ↔
      ∃ K : NNReal, LipschitzOnWith K γ (Icc a b) := by
  constructor
  · intro hγ
    refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc fun t₀ ht₀ ↦ ?_
    obtain ⟨_, hloc⟩ := (isLocalLipschitzCurveOn_iff _ _ _).mp hγ
    obtain ⟨u, C, hu, _, hlip⟩ := hloc t₀ ht₀
    refine ⟨C, u, hu, fun x hx y hy ↦ ?_⟩
    have hxy := hlip hx hy
    simp only [Function.comp_apply, extChartAt_prod3_id, PartialEquiv.refl_coe, id_eq] at hxy
    rwa [← edist_prod3_eq]
  · rintro ⟨K, hLip⟩
    refine (isLocalLipschitzCurveOn_iff _ _ _).mpr
      ⟨hLip.continuousOn, fun t₀ _ ↦ ⟨Icc a b, K, self_mem_nhdsWithin, ?_, ?_⟩⟩
    · intro t _; simp
    · intro x hx y hy
      simp only [Function.comp_apply, extChartAt_prod3_id, PartialEquiv.refl_coe, id_eq]
      rw [edist_prod3_eq]
      exact hLip hx hy

private lemma isAdmissible_of_isLipFutureCausalCurveOn
    {F : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ)} {U : Set (ℝ × ℝ × ℝ)}
    {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (M := ℝ × ℝ × ℝ)}
    {τ : TimeOrientation g}
    (hFU : ∀ p v, IsFutureCausalVector τ p v → (F p).symm v ∈ U)
    {γ : ℝ → ℝ × ℝ × ℝ} {t₁ : ℝ} (hγ : IsLipFutureCausalCurveOn τ γ 0 t₁) :
    IsAdmissibleTraj F U γ (γ 0) (γ t₁) t₁ := by
  obtain ⟨K, hLip⟩ := isLocalLipschitzCurveOn_Icc_iff_exists_lipschitzOnWith.mp
    hγ.isLocalLipschitzCurveOn
  refine (isAdmissibleTraj_def _ _ _ _ _ _).mpr ⟨hγ.lt.le, ⟨K, hLip⟩, rfl, rfl, ?_⟩
  filter_upwards [((isLipFutureCausalCurveOn_iff _ _ _ _).mp hγ).2.2] with t ⟨_, hfc⟩
  rw [curveVelocity_eq_deriv] at hfc; exact hFU (γ t) (deriv γ t) hfc

private lemma isLipFutureCausalCurveOn_of_isAdmissible
    {F : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ)} {U : Set (ℝ × ℝ × ℝ)}
    {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (M := ℝ × ℝ × ℝ)}
    {τ : TimeOrientation g}
    (hUF : ∀ p v, (F p).symm v ∈ U → v ≠ 0 → IsFutureCausalVector τ p v)
    {γ : ℝ → ℝ × ℝ × ℝ} {q₀ q₁ : ℝ × ℝ × ℝ} {t₁ : ℝ}
    (ht₁ : 0 < t₁) (hγ : IsAdmissibleTraj F U γ q₀ q₁ t₁)
    (hne : ∀ᵐ t ∂(volume.restrict (Icc 0 t₁)), deriv γ t ≠ 0) :
    IsLipFutureCausalCurveOn τ γ 0 t₁ := by
  rcases (isAdmissibleTraj_def _ _ _ _ _ _).mp hγ with ⟨_, ⟨K, hLip⟩, _, _, hae⟩
  rw [isLipFutureCausalCurveOn_iff]
  refine ⟨ht₁, isLocalLipschitzCurveOn_Icc_iff_exists_lipschitzOnWith.mpr ⟨K, hLip⟩, ?_⟩
  filter_upwards [ae_differentiableAt_of_lipschitzOnWith_Icc ht₁.le hLip, hae, hne] with
    t hd hU hne'
  refine ⟨hd.1.mdifferentiableAt, ?_⟩
  rw [curveVelocity_eq_deriv]; exact hUF (γ t) (deriv γ t) hU hne'

theorem isAdmissible1_of_isLipFutureCausalCurveOn {γ : ℝ → ℝ × ℝ × ℝ} {t₁ : ℝ}
    (hγ : IsLipFutureCausalCurveOn timeOrientation1 γ 0 t₁) :
    IsAdmissible1 γ (γ 0) (γ t₁) t₁ :=
  isAdmissible_of_isLipFutureCausalCurveOn
    (fun p v hv ↦ ((isFutureCausalVector_timeOrientation1_iff p v).mp hv).1) hγ

theorem isAdmissible2_of_isLipFutureCausalCurveOn {γ : ℝ → ℝ × ℝ × ℝ} {t₁ : ℝ}
    (hγ : IsLipFutureCausalCurveOn timeOrientation2 γ 0 t₁) :
    IsAdmissible2 γ (γ 0) (γ t₁) t₁ :=
  isAdmissible_of_isLipFutureCausalCurveOn
    (fun p v hv ↦ ((isFutureCausalVector_timeOrientation2_iff p v).mp hv).1) hγ

theorem isAdmissible3_of_isLipFutureCausalCurveOn {γ : ℝ → ℝ × ℝ × ℝ} {t₁ : ℝ}
    (hγ : IsLipFutureCausalCurveOn timeOrientation3 γ 0 t₁) :
    IsAdmissible3 γ (γ 0) (γ t₁) t₁ :=
  isAdmissible_of_isLipFutureCausalCurveOn
    (fun p v hv ↦ ((isFutureCausalVector_timeOrientation3_iff p v).mp hv).1) hγ

theorem isLipFutureCausalCurveOn_timeOrientation1_of_isAdmissible1
    {γ : ℝ → ℝ × ℝ × ℝ} {q₀ q₁ : ℝ × ℝ × ℝ} {t₁ : ℝ}
    (ht₁ : 0 < t₁) (hγ : IsAdmissible1 γ q₀ q₁ t₁)
    (hne : ∀ᵐ t ∂(volume.restrict (Icc 0 t₁)), deriv γ t ≠ 0) :
    IsLipFutureCausalCurveOn timeOrientation1 γ 0 t₁ :=
  isLipFutureCausalCurveOn_of_isAdmissible
    (fun p v hu hv ↦ (isFutureCausalVector_timeOrientation1_iff p v).mpr ⟨hu, hv⟩) ht₁ hγ hne

theorem isLipFutureCausalCurveOn_timeOrientation2_of_isAdmissible2
    {γ : ℝ → ℝ × ℝ × ℝ} {q₀ q₁ : ℝ × ℝ × ℝ} {t₁ : ℝ}
    (ht₁ : 0 < t₁) (hγ : IsAdmissible2 γ q₀ q₁ t₁)
    (hne : ∀ᵐ t ∂(volume.restrict (Icc 0 t₁)), deriv γ t ≠ 0) :
    IsLipFutureCausalCurveOn timeOrientation2 γ 0 t₁ :=
  isLipFutureCausalCurveOn_of_isAdmissible
    (fun p v hu hv ↦ (isFutureCausalVector_timeOrientation2_iff p v).mpr ⟨hu, hv⟩) ht₁ hγ hne

theorem isLipFutureCausalCurveOn_timeOrientation3_of_isAdmissible3
    {γ : ℝ → ℝ × ℝ × ℝ} {q₀ q₁ : ℝ × ℝ × ℝ} {t₁ : ℝ}
    (ht₁ : 0 < t₁) (hγ : IsAdmissible3 γ q₀ q₁ t₁)
    (hne : ∀ᵐ t ∂(volume.restrict (Icc 0 t₁)), deriv γ t ≠ 0) :
    IsLipFutureCausalCurveOn timeOrientation3 γ 0 t₁ :=
  isLipFutureCausalCurveOn_of_isAdmissible
    (fun p v hu hv ↦ (isFutureCausalVector_timeOrientation3_iff p v).mpr ⟨hu, hv⟩) ht₁ hγ hne

theorem isLipFutureCausalCurveOn_timeOrientation1_of_ae_timelike
    {γ : ℝ → ℝ × ℝ × ℝ} {q₀ q₁ : ℝ × ℝ × ℝ} {t₁ : ℝ}
    (ht₁ : 0 < t₁) (hγ : IsAdmissible1 γ q₀ q₁ t₁)
    (htl : ∀ᵐ t ∂(volume.restrict (Icc 0 t₁)), IsTimelikeVector lorentzMetric1 (γ t) (deriv γ t)) :
    IsLipFutureCausalCurveOn timeOrientation1 γ 0 t₁ :=
  isLipFutureCausalCurveOn_timeOrientation1_of_isAdmissible1 ht₁ hγ (htl.mono fun _ h ↦ h.ne_zero)

theorem isLipFutureCausalCurveOn_timeOrientation2_of_ae_timelike
    {γ : ℝ → ℝ × ℝ × ℝ} {q₀ q₁ : ℝ × ℝ × ℝ} {t₁ : ℝ}
    (ht₁ : 0 < t₁) (hγ : IsAdmissible2 γ q₀ q₁ t₁)
    (htl : ∀ᵐ t ∂(volume.restrict (Icc 0 t₁)), IsTimelikeVector lorentzMetric2 (γ t) (deriv γ t)) :
    IsLipFutureCausalCurveOn timeOrientation2 γ 0 t₁ :=
  isLipFutureCausalCurveOn_timeOrientation2_of_isAdmissible2 ht₁ hγ (htl.mono fun _ h ↦ h.ne_zero)

theorem isLipFutureCausalCurveOn_timeOrientation3_of_ae_timelike
    {γ : ℝ → ℝ × ℝ × ℝ} {q₀ q₁ : ℝ × ℝ × ℝ} {t₁ : ℝ}
    (ht₁ : 0 < t₁) (hγ : IsAdmissible3 γ q₀ q₁ t₁)
    (htl : ∀ᵐ t ∂(volume.restrict (Icc 0 t₁)), IsTimelikeVector lorentzMetric3 (γ t) (deriv γ t)) :
    IsLipFutureCausalCurveOn timeOrientation3 γ 0 t₁ :=
  isLipFutureCausalCurveOn_timeOrientation3_of_isAdmissible3 ht₁ hγ (htl.mono fun _ h ↦ h.ne_zero)

/-- Every normal extremal trajectory `normTraj1 a θ₀` is a globally smooth future-pointing timelike
curve for `timeOrientation1`. -/
theorem isFutureTimelikeCurve_timeOrientation1_normTraj1 (a θ₀ : ℝ) :
    IsFutureTimelikeCurve timeOrientation1 (normTraj1 a θ₀) := by
  rw [isFutureTimelikeCurve_iff]; refine ⟨?_, fun t ↦ ?_⟩
  · have hcd : ContDiff ℝ ∞ (normTraj1 a θ₀) := by
      rw [show normTraj1 a θ₀ = fun t ↦
        (Real.tanh a * (Real.sin θ₀ - Real.sin (θ₀ - t * Real.cosh a)),
         Real.tanh a * (Real.cos (θ₀ - t * Real.cosh a) - Real.cos θ₀),
         t * (1 + Real.cosh a ^ 2) / (2 * Real.cosh a) +
           Real.tanh a ^ 2 * Real.sin (t * Real.cosh a) / 2) from funext (normTraj1_def a θ₀)]
      fun_prop
    exact hcd.contMDiff
  · rw [isFutureTimelikeVector_iff]
    let v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (normTraj1 a θ₀ t) :=
      curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) (normTraj1 a θ₀) t
    have hv : (v : ℝ × ℝ × ℝ) = deriv (normTraj1 a θ₀) t := curveVelocity_eq_deriv
    change lorentzMetric1 (normTraj1 a θ₀ t) v v < 0 ∧
      lorentzMetric1 (normTraj1 a θ₀ t) (timeOrientation1 (normTraj1 a θ₀ t)) v < 0
    rw [lorentzMetric1_apply, lorentzBilin1_self, lorentzQuad1_def,
      lorentzMetric1_timeOrientation1_apply, hv, (hasDerivAt_normTraj1 a θ₀ t).deriv,
      LinearEquiv.symm_apply_apply, normControl1_fst, normControl1_snd_fst, normControl1_snd_snd]
    refine ⟨?_, neg_lt_zero.mpr (Real.cosh_pos a)⟩
    have heq : (Real.sinh a * Real.cos (θ₀ - t * Real.cosh a)) ^ 2 +
        (Real.sinh a * Real.sin (θ₀ - t * Real.cosh a)) ^ 2 - Real.cosh a ^ 2 = -1 := by
      linear_combination Real.sinh a ^ 2 * Real.cos_sq_add_sin_sq (θ₀ - t * Real.cosh a) -
        Real.cosh_sq_sub_sinh_sq a
    linarith

theorem isLipFutureCausalCurveOn_timeOrientation1_normTraj1 (a θ₀ : ℝ) {t₁ : ℝ} (ht₁ : 0 < t₁) :
    IsLipFutureCausalCurveOn timeOrientation1 (normTraj1 a θ₀) 0 t₁ :=
  ((isFutureTimelikeCurve_timeOrientation1_normTraj1 a θ₀).isFutureCausalCurveOn
    ht₁).isLipFutureCausalCurveOn

private def eucBilin3 : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  let p1 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let p2 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let p3 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  p1.smulRight p1 + p2.smulRight p2 + p3.smulRight p3

private lemma eucBilin3_apply (v w : ℝ × ℝ × ℝ) :
    eucBilin3 v w = v.1 * w.1 + v.2.1 * w.2.1 + v.2.2 * w.2.2 := by simp [eucBilin3]

/-- Canonical flat Euclidean Riemannian metric on `ℝ × ℝ × ℝ`. -/
def eucRiemannianMetric3 :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (ℝ × ℝ × ℝ)
      (fun x : ℝ × ℝ × ℝ ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x) :=
  TauCeti.coerciveRiemannianMetric (fun _ ↦ eucBilin3) contDiff_const
    (fun _ v w ↦ by simp only [eucBilin3_apply]; ring)
    (fun _ ↦ ⟨1, one_pos, fun v ↦ by
      rw [eucBilin3_apply, one_mul, ← sq]
      have h1 : ‖v.1‖ ^ 2 ≤ v.1 ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      have h2 : ‖v.2.1‖ ^ 2 ≤ v.2.1 ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      have h3 : ‖v.2.2‖ ^ 2 ≤ v.2.2 ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      have h23 : ‖v.2‖ ^ 2 ≤ v.2.1 ^ 2 + v.2.2 ^ 2 := by
        rw [Prod.norm_def]
        rcases le_total ‖v.2.1‖ ‖v.2.2‖ with h | h
        · rw [max_eq_right h]; linarith [sq_nonneg v.2.1]
        · rw [max_eq_left h]; linarith [sq_nonneg v.2.2]
      rw [Prod.norm_def]
      rcases le_total ‖v.1‖ ‖v.2‖ with h | h
      · rw [max_eq_right h]; exact h23.trans (by linarith [sq_nonneg v.1])
      · rw [max_eq_left h]; exact h1.trans (by linarith [sq_nonneg v.2.1, sq_nonneg v.2.2])⟩)

theorem exists_unitSpeed_reparam_lorentzMetric1 {γ : ℝ → ℝ × ℝ × ℝ} {a b : ℝ}
    (hγ : IsLipFutureCausalCurveOn timeOrientation1 γ a b) :
    ∃ γ₀ L φ,
      0 < L ∧ MonotoneOn φ (Icc 0 L) ∧ φ 0 = a ∧ φ L = b ∧
      EqOn γ₀ (γ ∘ φ) (Icc 0 L) ∧ γ₀ 0 = γ a ∧ γ₀ L = γ b ∧
      IsLipFutureCausalCurveOn timeOrientation1 γ₀ 0 L ∧
      (let _ : MetricSpace (TauCeti.WithMetric eucRiemannianMetric3) :=
          TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, ℝ × ℝ × ℝ)
            (TauCeti.WithMetric eucRiemannianMetric3);
        LipschitzOnWith 1 (TauCeti.WithMetric.toWithMetric eucRiemannianMetric3 ∘ γ₀)
          (Icc 0 L)) ∧
      (∀ s t, 0 ≤ s → s ≤ t → t ≤ L →
        Manifold.pathELength 𝓘(ℝ, ℝ × ℝ × ℝ)
          (TauCeti.WithMetric.toWithMetric eucRiemannianMetric3 ∘ γ₀) s t =
            ENNReal.ofReal (t - s)) :=
  exists_unitSpeed_reparam_isLipFutureCausalCurveOn timeOrientation1 eucRiemannianMetric3 hγ

theorem exists_unitSpeed_reparam_lorentzMetric2 {γ : ℝ → ℝ × ℝ × ℝ} {a b : ℝ}
    (hγ : IsLipFutureCausalCurveOn timeOrientation2 γ a b) :
    ∃ γ₀ L φ,
      0 < L ∧ MonotoneOn φ (Icc 0 L) ∧ φ 0 = a ∧ φ L = b ∧
      EqOn γ₀ (γ ∘ φ) (Icc 0 L) ∧ γ₀ 0 = γ a ∧ γ₀ L = γ b ∧
      IsLipFutureCausalCurveOn timeOrientation2 γ₀ 0 L ∧
      (let _ : MetricSpace (TauCeti.WithMetric eucRiemannianMetric3) :=
          TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, ℝ × ℝ × ℝ)
            (TauCeti.WithMetric eucRiemannianMetric3);
        LipschitzOnWith 1 (TauCeti.WithMetric.toWithMetric eucRiemannianMetric3 ∘ γ₀)
          (Icc 0 L)) ∧
      (∀ s t, 0 ≤ s → s ≤ t → t ≤ L →
        Manifold.pathELength 𝓘(ℝ, ℝ × ℝ × ℝ)
          (TauCeti.WithMetric.toWithMetric eucRiemannianMetric3 ∘ γ₀) s t =
            ENNReal.ofReal (t - s)) :=
  exists_unitSpeed_reparam_isLipFutureCausalCurveOn timeOrientation2 eucRiemannianMetric3 hγ

theorem exists_unitSpeed_reparam_lorentzMetric3 {γ : ℝ → ℝ × ℝ × ℝ} {a b : ℝ}
    (hγ : IsLipFutureCausalCurveOn timeOrientation3 γ a b) :
    ∃ γ₀ L φ,
      0 < L ∧ MonotoneOn φ (Icc 0 L) ∧ φ 0 = a ∧ φ L = b ∧
      EqOn γ₀ (γ ∘ φ) (Icc 0 L) ∧ γ₀ 0 = γ a ∧ γ₀ L = γ b ∧
      IsLipFutureCausalCurveOn timeOrientation3 γ₀ 0 L ∧
      (let _ : MetricSpace (TauCeti.WithMetric eucRiemannianMetric3) :=
          TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, ℝ × ℝ × ℝ)
            (TauCeti.WithMetric eucRiemannianMetric3);
        LipschitzOnWith 1 (TauCeti.WithMetric.toWithMetric eucRiemannianMetric3 ∘ γ₀)
          (Icc 0 L)) ∧
      (∀ s t, 0 ≤ s → s ≤ t → t ≤ L →
        Manifold.pathELength 𝓘(ℝ, ℝ × ℝ × ℝ)
          (TauCeti.WithMetric.toWithMetric eucRiemannianMetric3 ∘ γ₀) s t =
            ENNReal.ofReal (t - s)) :=
  exists_unitSpeed_reparam_isLipFutureCausalCurveOn timeOrientation3 eucRiemannianMetric3 hγ

end CausalCurvesAndArcLength

/-! ### 3. Causal Past Duality -/

section CausalPastDuality

private lemma lipschitzOnWith_reverse_Icc {γ : ℝ → ℝ × ℝ × ℝ} {K : NNReal} {t₁ : ℝ}
    (hLip : LipschitzOnWith K γ (Icc 0 t₁)) :
    LipschitzOnWith K (fun t ↦ γ (t₁ - t)) (Icc 0 t₁) := by
  have hrev : LipschitzWith 1 (fun t : ℝ ↦ t₁ - t) := fun x y ↦ by
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
      show (t₁ - x) - (t₁ - y) = -(x - y) by ring, abs_neg]
    simp
  simpa only [mul_one, Function.comp_def] using hLip.comp (hrev.lipschitzOnWith (s := Icc 0 t₁))
    (fun t ht ↦ ⟨sub_nonneg.mpr ht.2, sub_le_self t₁ ht.1⟩)

private lemma reverse_ae_deriv_Icc {γ : ℝ → ℝ × ℝ × ℝ} {K : NNReal} {t₁ : ℝ}
    (ht₁ : 0 ≤ t₁) (hLip : LipschitzOnWith K γ (Icc 0 t₁))
    {P : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → Prop}
    (hae : ∀ᵐ t ∂(volume.restrict (Icc 0 t₁)), P (γ t) (deriv γ t)) :
    ∀ᵐ t ∂(volume.restrict (Icc 0 t₁)),
      P (γ (t₁ - t)) (-deriv (fun s ↦ γ (t₁ - s)) t) := by
  have hmp := volume.measurePreserving_sub_left t₁
  have hdiff := ae_differentiableAt_of_lipschitzOnWith_Icc ht₁ hLip
  rw [ae_restrict_iff' measurableSet_Icc] at hae hdiff ⊢
  filter_upwards [hmp.quasiMeasurePreserving.ae (hae.and hdiff)] with t ht hmem
  obtain ⟨hP_fn, hdt_fn⟩ := ht
  have hmem' : t₁ - t ∈ Icc 0 t₁ := ⟨sub_nonneg.mpr hmem.2, sub_le_self t₁ hmem.1⟩
  have hP := hP_fn hmem'
  obtain ⟨hdt, _⟩ := hdt_fn hmem'
  have hder : HasDerivAt (fun s ↦ γ (t₁ - s)) (-deriv γ (t₁ - t)) t := by
    have hsub : HasDerivAt (fun s : ℝ ↦ t₁ - s) (-1) t :=
      ((hasDerivAt_id' t).const_sub t₁).congr_deriv (by ring)
    have hcomp : HasDerivAt (γ ∘ fun s ↦ t₁ - s) ((-1 : ℝ) • deriv γ (t₁ - t)) t :=
      HasDerivAt.scomp t hdt.hasDerivAt hsub
    simpa only [neg_smul, one_smul, Function.comp_def] using hcomp
  rwa [hder.deriv, neg_neg]

/-- Time reversal relates past-admissible trajectories and future-admissible trajectories. -/
theorem isPastAdmissibleTraj_reverse_iff
    (F : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ)) (U : Set (ℝ × ℝ × ℝ))
    (γ : ℝ → ℝ × ℝ × ℝ) (q₀ q₁ : ℝ × ℝ × ℝ) (t₁ : ℝ) :
    IsPastAdmissibleTraj F U γ q₀ q₁ t₁ ↔
      IsAdmissibleTraj F U (fun t ↦ γ (t₁ - t)) q₁ q₀ t₁ := by
  rw [isPastAdmissibleTraj_def, isAdmissibleTraj_def]
  constructor
  · rintro ⟨ht₁, ⟨K, hLip⟩, h0, h1, hae⟩
    refine ⟨ht₁, ⟨K, lipschitzOnWith_reverse_Icc hLip⟩, by simp [h1], by simp [h0], ?_⟩
    filter_upwards [reverse_ae_deriv_Icc ht₁ hLip
      (P := fun p v ↦ -((F p).symm v) ∈ U) hae] with t ht
    simpa only [map_neg, neg_neg] using ht
  · rintro ⟨ht₁, ⟨K, hLip⟩, h0, h1, hae⟩
    have hLip' : LipschitzOnWith K γ (Icc 0 t₁) := by
      simpa only [sub_sub_cancel] using lipschitzOnWith_reverse_Icc hLip
    refine ⟨ht₁, ⟨K, hLip'⟩, by simpa using h1, by simpa using h0, ?_⟩
    have hae' := reverse_ae_deriv_Icc ht₁ hLip (P := fun p v ↦ (F p).symm v ∈ U) hae
    filter_upwards [hae'] with t ht
    simpa only [sub_sub_cancel, map_neg] using ht

/-- Causal past–future duality: `q₁ ∈ J⁻(q₀) ↔ q₀ ∈ J⁺(q₁)`. -/
theorem mem_causalPast_iff_mem_causalFuture
    (F : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ)) (U : Set (ℝ × ℝ × ℝ))
    (q₀ q₁ : ℝ × ℝ × ℝ) :
    q₁ ∈ causalPast F U q₀ ↔ q₀ ∈ causalFuture F U q₁ := by
  simp only [mem_causalPast_iff, mem_causalFuture_iff]
  constructor
  · rintro ⟨t₁, γ, hγ⟩
    exact ⟨t₁, fun t ↦ γ (t₁ - t), (isPastAdmissibleTraj_reverse_iff F U γ q₀ q₁ t₁).mp hγ⟩
  · rintro ⟨t₁, γ, hγ⟩
    refine ⟨t₁, fun t ↦ γ (t₁ - t),
      (isPastAdmissibleTraj_reverse_iff F U (fun t ↦ γ (t₁ - t)) q₀ q₁ t₁).mpr ?_⟩
    simpa only [sub_sub_cancel] using hγ

/-- Left-translation equivariance of `causalPast` for any left-invariant frame family `F`. -/
theorem mem_causalPast_symmLeftMul_iff
    {F : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ)} {U : Set (ℝ × ℝ × ℝ)}
    (hF : ∀ p q v, (F (symmLeftMul p q)).symm (fderiv ℝ (symmLeftMul p) q v) = (F q).symm v)
    (p q₀ q₁ : ℝ × ℝ × ℝ) :
    symmLeftMul p q₁ ∈ causalPast F U (symmLeftMul p q₀) ↔ q₁ ∈ causalPast F U q₀ := by
  rw [mem_causalPast_iff_mem_causalFuture, mem_causalPast_iff_mem_causalFuture,
    mem_causalFuture_symmLeftMul_iff hF]

end CausalPastDuality

/-! ### 4. Non-Causality of Problem 1 and Causality and Global Hyperbolicity of Problem 2 -/

section CausalityAndGlobalHyperbolicity

/-- Closed smooth future-directed timelike loop
`t ↦ (3 sin t, 3 (cos t - 1), (9 / 2) sin t)` for `lorentzMetric1`. -/
def closedTimelikeLoop1 (t : ℝ) : ℝ × ℝ × ℝ :=
  (3 * Real.sin t, 3 * (Real.cos t - 1), (9 / 2 : ℝ) * Real.sin t)

theorem closedTimelikeLoop1_def (t : ℝ) :
    closedTimelikeLoop1 t = (3 * Real.sin t, 3 * (Real.cos t - 1), (9 / 2 : ℝ) * Real.sin t) := by
  rw [closedTimelikeLoop1]

@[simp] theorem closedTimelikeLoop1_zero : closedTimelikeLoop1 0 = (0, 0, 0) := by
  ext <;> simp [closedTimelikeLoop1_def]

@[simp] theorem closedTimelikeLoop1_two_pi : closedTimelikeLoop1 (2 * Real.pi) = (0, 0, 0) := by
  ext <;> simp [closedTimelikeLoop1_def]

theorem isFutureTimelikeCurve_closedTimelikeLoop1 :
    IsFutureTimelikeCurve timeOrientation1 closedTimelikeLoop1 := by
  rw [isFutureTimelikeCurve_iff]; refine ⟨?_, fun t ↦ ?_⟩
  · have hcd : ContDiff ℝ ∞ closedTimelikeLoop1 := by
      change ContDiff ℝ ∞ (fun t ↦
        (3 * Real.sin t, 3 * (Real.cos t - 1), (9 / 2 : ℝ) * Real.sin t))
      fun_prop
    exact hcd.contMDiff
  · have hder : HasDerivAt closedTimelikeLoop1
        (3 * Real.cos t, -3 * Real.sin t, (9 / 2 : ℝ) * Real.cos t) t := by
      change HasDerivAt (fun s ↦
        (3 * Real.sin s, 3 * (Real.cos s - 1), (9 / 2 : ℝ) * Real.sin s)) _ t
      exact ((Real.hasDerivAt_sin t).const_mul 3).prodMk
        (((((Real.hasDerivAt_cos t).sub_const 1).const_mul 3).congr_deriv (by ring)).prodMk
          ((Real.hasDerivAt_sin t).const_mul (9 / 2 : ℝ)))
    have hcf : (frameEquiv12 (closedTimelikeLoop1 t)).symm (deriv closedTimelikeLoop1 t) =
        (3 * Real.cos t, -3 * Real.sin t, 9 / 2) := by
      rw [hder.deriv]
      ext <;> simp only [frameEquiv12_symm_fst, frameEquiv12_symm_snd_fst,
        frameEquiv12_symm_snd_snd, closedTimelikeLoop1_def]
      linear_combination (9 / 2 : ℝ) * Real.cos_sq_add_sin_sq t
    rw [isFutureTimelikeVector_iff, lorentzMetric1_apply, lorentzBilin1_self, lorentzQuad1_def,
      lorentzMetric1_timeOrientation1_apply, curveVelocity_eq_deriv, hcf]
    exact ⟨by linear_combination 9 * Real.cos_sq_add_sin_sq t, by norm_num⟩

theorem not_isCausalSpacetime_timeOrientation1 : ¬ IsCausalSpacetime timeOrientation1 := by
  rw [isCausalSpacetime_iff_no_closed_futureCausalCurve]; push Not
  refine ⟨closedTimelikeLoop1, 0, 2 * Real.pi,
    isFutureTimelikeCurve_closedTimelikeLoop1.isFutureCausalCurveOn (by positivity), ?_⟩
  simp

theorem not_isLipCausalSpacetime_timeOrientation1 : ¬ IsLipCausalSpacetime timeOrientation1 :=
  fun h ↦ not_isCausalSpacetime_timeOrientation1 h.isCausalSpacetime

theorem not_isGloballyHyperbolic_lorentzMetric1 :
    ¬ IsGloballyHyperbolic 2 lorentzMetric1 timeOrientation1 :=
  fun h ↦ not_isCausalSpacetime_timeOrientation1 ((isGloballyHyperbolic_iff _ _ _).mp h).2.1

theorem not_isLipGloballyHyperbolic_lorentzMetric1 :
    ¬ IsLipGloballyHyperbolic 2 lorentzMetric1 timeOrientation1 :=
  fun h ↦ not_isLipCausalSpacetime_timeOrientation1
    ((isLipGloballyHyperbolic_iff _ _ _).mp h).2.1

theorem fst_strictMono_of_isLipFutureCausalCurveOn_timeOrientation2
    {γ : ℝ → ℝ × ℝ × ℝ} {a b : ℝ} (hγ : IsLipFutureCausalCurveOn timeOrientation2 γ a b) :
    (γ a).1 < (γ b).1 := by
  obtain ⟨K, hLip⟩ := isLocalLipschitzCurveOn_Icc_iff_exists_lipschitzOnWith.mp
    hγ.isLocalLipschitzCurveOn
  let p1 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  have hLip1 : LipschitzOnWith K (p1 ∘ γ) (Icc a b) := by
    have hp1 : LipschitzWith 1 p1 := fun x y ↦ by
      rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm]
      simpa [p1] using ENNReal.ofReal_le_ofReal (norm_fst_le (x - y))
    simpa only [one_mul] using hp1.lipschitzOnWith.comp hLip (mapsTo_univ _ _)
  have hac : AbsolutelyContinuousOnInterval (p1 ∘ γ) a b := by
    rw [← uIcc_of_le hγ.lt.le] at hLip1; exact hLip1.absolutelyContinuousOnInterval
  have hae_pos : ∀ᵐ t ∂(volume.restrict (Icc a b)), 0 < deriv (p1 ∘ γ) t := by
    have hdiff := hγ.isLocalLipschitzCurveOn.ae_hasDerivAt_comp (f := p1) p1.contDiff.contMDiff
    filter_upwards [((isLipFutureCausalCurveOn_iff _ _ _ _).mp hγ).2.2, hdiff] with t ⟨_, hfc⟩ hd
    have hmd : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) p1 (γ t) (curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) γ t) =
        (deriv γ t).1 := by rw [mfderiv_eq_fderiv, p1.fderiv, curveVelocity_eq_deriv]; rfl
    rw [hd.deriv, hmd]
    rw [isFutureCausalVector_iff, lorentzMetric2_apply, lorentzBilin23_self, lorentzQuad23_def,
      lorentzMetric2_timeOrientation2_apply, curveVelocity_eq_deriv, frameEquiv12_symm_fst] at hfc
    linarith [hfc.2]
  have hint_pos : 0 < ∫ t in a..b, deriv (p1 ∘ γ) t := by
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc a b)] deriv (p1 ∘ γ) :=
      Filter.Eventually.mono (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hae_pos)
        fun _ h ↦ h.le
    by_contra hle; push Not at hle
    have hge := intervalIntegral.integral_nonneg_of_ae_restrict hγ.lt.le
      (Filter.Eventually.mono hae_pos fun _ h ↦ h.le)
    have hzero := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hγ.lt.le hnn
      hac.intervalIntegrable_deriv).mp (le_antisymm hle hge)
    have hfalse : ∀ᵐ t ∂(volume.restrict (Ioc a b)), False := by
      filter_upwards [hzero, ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hae_pos]
        with t ht0 htpos
      simp at ht0; linarith
    have : (ae (volume.restrict (Ioc a b))).NeBot := ae_neBot.mpr (by
      simpa [Measure.restrict_apply measurableSet_Ioc, Real.volume_Ioc] using sub_pos.mpr hγ.lt)
    exact hfalse.exists.choose_spec
  have hftc := hac.integral_deriv_eq_sub
  change ∫ t in a..b, deriv (p1 ∘ γ) t = (γ b).1 - (γ a).1 at hftc; linarith

theorem isLipCausalSpacetime_timeOrientation2 : IsLipCausalSpacetime timeOrientation2 := by
  rw [isLipCausalSpacetime_iff_no_closed_lipFutureCausalCurve]
  exact fun γ a b hγ hab ↦
    (fst_strictMono_of_isLipFutureCausalCurveOn_timeOrientation2 hγ).ne (congrArg Prod.fst hab)

theorem isCausalSpacetime_timeOrientation2 : IsCausalSpacetime timeOrientation2 :=
  isLipCausalSpacetime_timeOrientation2.isCausalSpacetime

private lemma isFutureCausalCurveOn_map2 {f : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)}
    (hf_cd : ContDiff ℝ ∞ f)
    (hf_U : ∀ p v, (frameEquiv12 p).symm v ∈ controlSet2 → v ≠ 0 →
      (frameEquiv12 (f p)).symm (fderiv ℝ f p v) ∈ controlSet2 ∧ fderiv ℝ f p v ≠ 0)
    {γ : ℝ → ℝ × ℝ × ℝ} {a b : ℝ} (hγ : IsFutureCausalCurveOn timeOrientation2 γ a b) :
    IsFutureCausalCurveOn timeOrientation2 (fun t ↦ f (γ t)) a b := by
  refine hγ.induction_on
    (P := fun u v ↦ IsFutureCausalCurveOn timeOrientation2 (fun t ↦ f (γ t)) u v)
    (fun u v huv hsm hvel ↦ .of_contMDiffOn huv
      (hf_cd.contMDiff.comp_contMDiffOn hsm) fun t ht ↦ ?_)
    (fun _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂)
  have hmap := curveVelocityWithin_map (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (J := 𝓘(ℝ, ℝ × ℝ × ℝ))
    (f := f) (γ := γ) (s := Icc u v) (t := t)
    ((hf_cd.contMDiff (γ t)).mdifferentiableAt (by simp)) (uniqueDiffOn_Icc huv t ht)
    (hsm.mdifferentiableOn (by simp) t ht)
  change IsFutureCausalVector timeOrientation2 (f (γ t))
    (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (f ∘ γ) (Icc u v) t)
  rw [hmap, mfderiv_eq_fderiv, isFutureCausalVector_timeOrientation2_iff]
  have hf := (isFutureCausalVector_timeOrientation2_iff _ _).mp (hvel t ht)
  exact hf_U (γ t) _ hf.1 hf.2

private lemma isFutureCausalCurveOn_symmLeftMul2 {γ : ℝ → ℝ × ℝ × ℝ} {a b : ℝ}
    (hγ : IsFutureCausalCurveOn timeOrientation2 γ a b) (q₀ : ℝ × ℝ × ℝ) :
    IsFutureCausalCurveOn timeOrientation2 (fun t ↦ symmLeftMul q₀ (γ t)) a b :=
  isFutureCausalCurveOn_map2 (by
    change ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦
      (q₀.1 + p.1, q₀.2.1 + p.2.1, q₀.2.2 + p.2.2 + (q₀.1 * p.2.1 - p.1 * q₀.2.1) / 2))
    fun_prop)
    (fun p v hv hne ↦ ⟨by rwa [frameEquiv12_symm_fderiv_symmLeftMul], fun h0 ↦ by
      have h := congrArg (frameEquiv12 (symmLeftMul q₀ p)).symm h0
      rw [frameEquiv12_symm_fderiv_symmLeftMul, map_zero] at h
      exact hne ((LinearEquiv.map_eq_zero_iff (frameEquiv12 p).symm).mp h)⟩) hγ

private lemma isFutureCausalCurveOn_lorentzBoost2 {γ : ℝ → ℝ × ℝ × ℝ} {a b : ℝ}
    (hγ : IsFutureCausalCurveOn timeOrientation2 γ a b) (β : ℝ) :
    IsFutureCausalCurveOn timeOrientation2 (fun t ↦ lorentzBoost2 β (γ t)) a b := by
  let L : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
    { toFun := lorentzBoost2 β
      map_add' := fun x y ↦ by ext <;> simp <;> ring
      map_smul' := fun c x ↦ by ext <;> simp <;> ring
      cont := by
        rw [show lorentzBoost2 β = fun p : ℝ × ℝ × ℝ ↦
            (p.1 * Real.cosh β + p.2.1 * Real.sinh β,
             p.1 * Real.sinh β + p.2.1 * Real.cosh β, p.2.2) from funext (lorentzBoost2_def β)]
        fun_prop }
  refine isFutureCausalCurveOn_map2 (f := lorentzBoost2 β) L.contDiff (fun p v hv hne ↦ ?_) hγ
  have hfd : fderiv ℝ (lorentzBoost2 β) p v = lorentzBoost2 β v := by
    change fderiv ℝ L p v = L v; rw [L.fderiv]
  rw [hfd]
  have hcf : (frameEquiv12 (lorentzBoost2 β p)).symm (lorentzBoost2 β v) =
      lorentzBoost2 β ((frameEquiv12 p).symm v) := by
    ext
    · simp
    · simp
    · simp only [frameEquiv12_symm_snd_snd, lorentzBoost2_fst, lorentzBoost2_snd_fst,
        lorentzBoost2_snd_snd]
      linear_combination (p.2.1 * v.1 / 2 - p.1 * v.2.1 / 2) * Real.cosh_sq_sub_sinh_sq β
  refine ⟨by rw [hcf]; exact lorentzBoost2_mem_controlSet2 β hv, fun h0 ↦ ?_⟩
  have h1 := congrArg (lorentzBoost2 (-β)) h0
  rw [lorentzBoost2_neg_cancel, lorentzBoost2_def] at h1
  simp only [Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero] at h1
  exact hne h1

private lemma isFutureCausalCurveOn_reflYZ2 {γ : ℝ → ℝ × ℝ × ℝ} {a b : ℝ}
    (hγ : IsFutureCausalCurveOn timeOrientation2 γ a b) :
    IsFutureCausalCurveOn timeOrientation2 (fun t ↦ reflYZ2 (γ t)) a b := by
  let L : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
    { toFun := reflYZ2
      map_add' := fun x y ↦ by ext <;> simp <;> ring
      map_smul' := fun c x ↦ by ext <;> simp
      cont := by
        rw [show reflYZ2 = fun p : ℝ × ℝ × ℝ ↦ (p.1, -p.2.1, -p.2.2) from funext reflYZ2_def]
        fun_prop }
  refine isFutureCausalCurveOn_map2 (f := reflYZ2) L.contDiff (fun p v hv hne ↦ ?_) hγ
  have hfd : fderiv ℝ reflYZ2 p v = reflYZ2 v := by change fderiv ℝ L p v = L v; rw [L.fderiv]
  rw [hfd]
  have hcf : (frameEquiv12 (reflYZ2 p)).symm (reflYZ2 v) =
      reflYZ2 ((frameEquiv12 p).symm v) := by ext <;> simp; ring
  refine ⟨by rw [hcf]; exact reflYZ2_mem_controlSet2 hv, fun h0 ↦ ?_⟩
  have h1 := congrArg reflYZ2 h0
  rw [reflYZ2_reflYZ2, reflYZ2_def] at h1
  simp only [Prod.fst_zero, Prod.snd_zero, neg_zero] at h1
  exact hne h1

private lemma line_causalLe2 {x₁ y₁ : ℝ} (hpos : 0 < x₁) (hxy : |y₁| ≤ x₁) :
    CausalLe timeOrientation2 (0, 0, 0) (x₁, y₁, 0) := by
  let γ : ℝ → ℝ × ℝ × ℝ := fun t ↦ (t * x₁, t * y₁, 0)
  have hcd : ContDiff ℝ ∞ γ := by change ContDiff ℝ ∞ (fun t ↦ (t * x₁, t * y₁, 0)); fun_prop
  have hder (t : ℝ) : HasDerivAt γ (x₁, y₁, 0) t := by
    change HasDerivAt (fun s ↦ (s * x₁, s * y₁, 0)) _ t
    exact (((hasDerivAt_id t).mul_const x₁).congr_deriv (one_mul _)).prodMk
      ((((hasDerivAt_id t).mul_const y₁).congr_deriv (one_mul _)).prodMk (hasDerivAt_const t 0))
  refine (causalLe_iff _ _ _).mpr (Or.inr ⟨γ, 0, 1,
    .of_contMDiffOn zero_lt_one hcd.contMDiff.contMDiffOn fun t ht ↦ ?_,
    by simp [γ], by simp [γ]⟩)
  rw [curveVelocityWithin_subset (subset_univ _) (uniqueDiffOn_Icc zero_lt_one t ht)
    (hcd.contMDiff.mdifferentiable (by simp) t).mdifferentiableWithinAt,
    curveVelocityWithin_univ, curveVelocity_eq_deriv, (hder t).deriv]
  let v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (γ t) := (x₁, y₁, 0)
  change IsFutureCausalVector timeOrientation2 (γ t) v
  rw [isFutureCausalVector_timeOrientation2_iff,
    show (frameEquiv12 (γ t)).symm v = (x₁, y₁, 0) by ext <;> simp [γ, v]; ring,
    mem_controlSet2_iff]
  have hsq : y₁ ^ 2 ≤ x₁ ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg y₁) hxy 2; rwa [sq_abs] at h
  refine ⟨⟨by linarith, hpos.le⟩, fun h0 ↦ ?_⟩
  have h0' : (v : ℝ × ℝ × ℝ) = (0, 0, 0) := h0
  exact hpos.ne' (congrArg Prod.fst h0')

private lemma hypArc_causalLe2 {s : ℝ} (hs : 0 < s) :
    CausalLe timeOrientation2 (0, 0, 0) (2 * Real.sinh (s / 2), 0, (s + Real.sinh s) / 2) := by
  let γ : ℝ → ℝ × ℝ × ℝ := fun t ↦
    (Real.sinh (t - s / 2) + Real.sinh (s / 2),
      Real.cosh (t - s / 2) - Real.cosh (s / 2), (t + Real.sinh t) / 2)
  have hcd : ContDiff ℝ ∞ γ := by
    change ContDiff ℝ ∞ (fun t ↦
      (Real.sinh (t - s / 2) + Real.sinh (s / 2),
        Real.cosh (t - s / 2) - Real.cosh (s / 2), (t + Real.sinh t) / 2))
    fun_prop
  refine (causalLe_iff _ _ _).mpr (Or.inr ⟨γ, 0, s,
    .of_contMDiffOn hs hcd.contMDiff.contMDiffOn fun t ht ↦ ?_,
    by ext <;> simp [γ, Real.sinh_neg, Real.cosh_neg],
    by have hsub : s - s / 2 = s / 2 := by ring
       ext <;> simp [γ, hsub]; ring⟩)
  have hdt : HasDerivAt (fun r : ℝ ↦ r - s / 2) 1 t := (hasDerivAt_id t).sub_const (s / 2)
  have hder : HasDerivAt γ
      (frameEquiv12 (γ t) (Real.cosh (t - s / 2), Real.sinh (t - s / 2), 1)) t := by
    have hframe : frameEquiv12 (γ t) (Real.cosh (t - s / 2), Real.sinh (t - s / 2), 1) =
        (Real.cosh (t - s / 2), Real.sinh (t - s / 2), (1 + Real.cosh t) / 2) := by
      ext <;> simp [γ]
      have hch := Real.cosh_add (t - s / 2) (s / 2)
      rw [show t - s / 2 + s / 2 = t by ring] at hch
      linarith [Real.cosh_sq_sub_sinh_sq (t - s / 2)]
    rw [hframe]
    have hx_d : HasDerivAt (fun r ↦ Real.sinh (r - s / 2) + Real.sinh (s / 2))
        (Real.cosh (t - s / 2)) t := by
      simpa using ((Real.hasDerivAt_sinh _).comp t hdt).add_const (Real.sinh (s / 2))
    have hy_d : HasDerivAt (fun r ↦ Real.cosh (r - s / 2) - Real.cosh (s / 2))
        (Real.sinh (t - s / 2)) t := by
      simpa using ((Real.hasDerivAt_cosh _).comp t hdt).sub_const (Real.cosh (s / 2))
    exact hx_d.prodMk
      (hy_d.prodMk (((hasDerivAt_id t).add (Real.hasDerivAt_sinh t)).div_const 2))
  rw [curveVelocityWithin_subset (subset_univ _) (uniqueDiffOn_Icc hs t ht)
    (hcd.contMDiff.mdifferentiable (by simp) t).mdifferentiableWithinAt,
    curveVelocityWithin_univ, curveVelocity_eq_deriv, hder.deriv]
  let v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (γ t) :=
    frameEquiv12 (γ t) (Real.cosh (t - s / 2), Real.sinh (t - s / 2), 1)
  change IsFutureCausalVector timeOrientation2 (γ t) v
  rw [isFutureCausalVector_timeOrientation2_iff,
    show (frameEquiv12 (γ t)).symm v = (Real.cosh (t - s / 2), Real.sinh (t - s / 2), 1) from
      LinearEquiv.symm_apply_apply _ _,
    mem_controlSet2_iff]
  refine ⟨⟨by linarith [Real.cosh_sq_sub_sinh_sq (t - s / 2)], (Real.cosh_pos _).le⟩, fun h0 ↦ ?_⟩
  have h0' : (v : ℝ × ℝ × ℝ) = (0 : ℝ × ℝ × ℝ) := h0
  have hcon := congrArg (fun p : ℝ × ℝ × ℝ ↦ ((frameEquiv12 (γ t)).symm p).1) h0'
  simp only [v, LinearEquiv.symm_apply_apply] at hcon
  rw [frameEquiv12_symm_fst] at hcon
  exact (Real.cosh_pos _).ne' hcon

private lemma causalLe_timeOrientation2_zero_of_mem {q : ℝ × ℝ × ℝ}
    (hq : q ∈ reachableSet2 (0, 0, 0)) : CausalLe timeOrientation2 (0, 0, 0) q := by
  by_cases hq0 : q = (0, 0, 0)
  · subst hq0; exact CausalLe.refl _ _
  rw [reachableSet2_zero_eq_simple] at hq; rcases hq with ⟨hxy, hz⟩
  by_cases hz0 : q.2.2 = 0
  · have hx_pos : 0 < q.1 := by
      rcases eq_or_lt_of_le ((abs_nonneg _).trans hxy) with hx0 | hxpos
      · exact absurd (Prod.ext hx0.symm (Prod.ext (abs_nonpos_iff.mp (by linarith)) hz0)) hq0
      · exact hxpos
    have hq' : (q.1, q.2.1, 0) = q := Prod.ext rfl (Prod.ext rfl hz0.symm)
    rw [← hq']; exact line_causalLe2 hx_pos hxy
  · have hlt : |q.2.1| < q.1 := by
      rcases eq_or_lt_of_le hxy with heq | hlt
      · rw [show q.1 ^ 2 - q.2.1 ^ 2 = 0 by rw [← sq_abs q.2.1, heq, sub_self]] at hz
        exact absurd (abs_nonpos_iff.mp (by simpa using hz)) hz0
      · exact hlt
    have hq_sq_pos : 0 < q.1 ^ 2 - q.2.1 ^ 2 := by
      have hsq := pow_lt_pow_left₀ hlt (abs_nonneg q.2.1) two_ne_zero; rw [sq_abs] at hsq; linarith
    set L := √(q.1 ^ 2 - q.2.1 ^ 2)
    have hL_pos : 0 < L := Real.sqrt_pos.mpr hq_sq_pos
    have hL_sq : L ^ 2 = q.1 ^ 2 - q.2.1 ^ 2 := Real.sq_sqrt hq_sq_pos.le
    set τ := Real.arcosh ((L ^ 2 + 2) / 2)
    have hτ_nn : 0 ≤ τ := Real.arcosh_nonneg (by nlinarith)
    have hsinh_half : Real.sinh (τ / 2) = L / 2 := by
      have hch : Real.cosh τ = (L ^ 2 + 2) / 2 := Real.cosh_arcosh (by nlinarith)
      have h2 := Real.cosh_two_mul (τ / 2)
      rw [show 2 * (τ / 2) = τ by ring, Real.cosh_sq (τ / 2)] at h2
      have hsh_nn : 0 ≤ Real.sinh (τ / 2) := Real.sinh_nonneg_iff.mpr (by linarith)
      nlinarith
    have hz_bound : |q.2.2| ≤ (τ + Real.sinh τ) / 2 := by
      rwa [show τ = Real.arcosh ((q.1 ^ 2 - q.2.1 ^ 2 + 2) / 2) by dsimp only [τ]; rw [hL_sq]]
    rcases intermediate_value_Icc hτ_nn
        (((continuous_id.add Real.continuous_sinh).div_const 2).continuousOn)
        (⟨by simp [abs_nonneg], hz_bound⟩ :
          |q.2.2| ∈ Icc ((0 + Real.sinh 0) / 2) ((τ + Real.sinh τ) / 2)) with
      ⟨s, ⟨hs0, hsτ⟩, hs_eq⟩
    have hs_pos : 0 < s := by
      rcases eq_or_lt_of_le hs0 with rfl | hpos
      · dsimp only [Pi.add_apply, id_eq] at hs_eq
        simp only [zero_add, Real.sinh_zero, zero_div] at hs_eq
        exact absurd (abs_eq_zero.mp hs_eq.symm) hz0
      · exact hpos
    have hℓ_le : 2 * Real.sinh (s / 2) ≤ L := by
      linarith [Real.sinh_le_sinh.mpr (show s / 2 ≤ τ / 2 by linarith), hsinh_half]
    have hL_abs : CausalLe timeOrientation2 (0, 0, 0) (L, 0, |q.2.2|) := by
      have h_hyp := hypArc_causalLe2 hs_pos
      have hs_eq' : (s + Real.sinh s) / 2 = |q.2.2| := hs_eq
      rcases eq_or_lt_of_le hℓ_le with heq | hlt_len
      · rwa [heq, hs_eq'] at h_hyp
      · rcases (causalLe_iff _ _ _).mp h_hyp with h0 | ⟨γ_b, a_b, b_b, hγ_b, ha_b, hb_b⟩
        · exact absurd (congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) h0) (by linarith [abs_pos.mpr hz0])
        have hmul0 : symmLeftMul (L - 2 * Real.sinh (s / 2), 0, 0) (0, 0, 0) =
            (L - 2 * Real.sinh (s / 2), 0, 0) := by rw [symmLeftMul_def]; ext <;> simp
        have hmul1 : symmLeftMul (L - 2 * Real.sinh (s / 2), 0, 0)
            (2 * Real.sinh (s / 2), 0, (s + Real.sinh s) / 2) = (L, 0, |q.2.2|) := by
          rw [symmLeftMul_def, hs_eq']; ext <;> simp
        exact (line_causalLe2 (x₁ := L - 2 * Real.sinh (s / 2)) (y₁ := 0) (by linarith)
          (by simp; linarith)).trans ((causalLe_iff _ _ _).mpr (Or.inr ⟨fun t ↦
            symmLeftMul (L - 2 * Real.sinh (s / 2), 0, 0) (γ_b t), a_b, b_b,
            isFutureCausalCurveOn_symmLeftMul2 hγ_b _,
            by dsimp only; rw [ha_b, hmul0], by dsimp only; rw [hb_b, hmul1]⟩))
    have hL_z : CausalLe timeOrientation2 (0, 0, 0) (L, 0, q.2.2) := by
      rcases le_or_gt 0 q.2.2 with hznn | hzneg
      · rwa [abs_of_nonneg hznn] at hL_abs
      · rw [abs_of_neg hzneg] at hL_abs
        rcases (causalLe_iff _ _ _).mp hL_abs with h0 | ⟨γ_c, a_c, b_c, hγ_c, ha_c, hb_c⟩
        · exact absurd (congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) h0) (by linarith)
        exact (causalLe_iff _ _ _).mpr (Or.inr ⟨fun t ↦ reflYZ2 (γ_c t), a_c, b_c,
          isFutureCausalCurveOn_reflYZ2 hγ_c,
          by dsimp only; rw [ha_c, reflYZ2_zero], by dsimp only; rw [hb_c]; ext <;> simp⟩)
    rcases (causalLe_iff _ _ _).mp hL_z with h0 | ⟨γ_d, a_d, b_d, hγ_d, ha_d, hb_d⟩
    · exact absurd (congrArg Prod.fst h0) hL_pos.ne
    set β := Real.arsinh (q.2.1 / L)
    have hboost_L : lorentzBoost2 β (L, 0, q.2.2) = q := by
      have hsh : Real.sinh β = q.2.1 / L := Real.sinh_arsinh _
      have hch : Real.cosh β = q.1 / L := by
        have hch_pos := Real.cosh_pos β
        have hsq : Real.cosh β ^ 2 = (q.1 / L) ^ 2 := by
          have := Real.cosh_sq_sub_sinh_sq β; rw [hsh] at this
          field_simp [hL_pos.ne'] at this ⊢; linarith [hL_sq]
        nlinarith [div_pos (lt_of_le_of_lt (abs_nonneg _) hlt) hL_pos]
      ext <;> simp [lorentzBoost2_def, hsh, hch]
      · field_simp [hL_pos.ne']
      · field_simp [hL_pos.ne']
    exact (causalLe_iff _ _ _).mpr (Or.inr ⟨fun t ↦ lorentzBoost2 β (γ_d t), a_d, b_d,
      isFutureCausalCurveOn_lorentzBoost2 hγ_d β,
      by dsimp only; rw [ha_d, lorentzBoost2_zero_apply], by dsimp only; rw [hb_d, hboost_L]⟩)

theorem causalLe_timeOrientation2_iff_mem_reachableSet2 (x y : ℝ × ℝ × ℝ) :
    CausalLe timeOrientation2 x y ↔ y ∈ reachableSet2 x := by
  constructor
  · rw [causalLe_iff]
    rintro (rfl | ⟨γ, a, b, hγ, rfl, rfl⟩)
    · exact (mem_causalFuture_iff (F := frameEquiv12) (U := controlSet2)).mpr
        ⟨0, fun _ ↦ x, isAdmissibleTraj_zero frameEquiv12 zero_mem_controlSet2 x⟩
    · have hshift := hγ.isLipFutureCausalCurveOn.comp_add_const (c := a); rw [sub_self] at hshift
      have hadm := isAdmissible2_of_isLipFutureCausalCurveOn hshift
      simp only [zero_add, sub_add_cancel] at hadm
      exact (mem_causalFuture_iff (F := frameEquiv12) (U := controlSet2)).mpr ⟨b - a, _, hadm⟩
  · intro hy; rw [reachableSet2_eq_image_symmLeftMul] at hy; rcases hy with ⟨r, hr, rfl⟩
    rcases (causalLe_iff _ _ _).mp (causalLe_timeOrientation2_zero_of_mem hr) with
      h0 | ⟨γ, a, b, hγ, ha, hb⟩
    · rw [← h0, symmLeftMul_def, show (0, 0, 0) = (0 : ℝ × ℝ × ℝ) from rfl, symmMul_zero]
      exact CausalLe.refl _ _
    · exact (causalLe_iff _ _ _).mpr (Or.inr ⟨fun t ↦ symmLeftMul x (γ t), a, b,
        isFutureCausalCurveOn_symmLeftMul2 hγ x,
        by dsimp only; rw [ha, symmLeftMul_def, show (0, 0, 0) = (0 : ℝ × ℝ × ℝ) from rfl,
          symmMul_zero],
        by dsimp only; rw [hb]⟩)

theorem lipCausalLe_timeOrientation2_iff_mem_reachableSet2 (x y : ℝ × ℝ × ℝ) :
    LipCausalLe timeOrientation2 x y ↔ y ∈ reachableSet2 x := by
  constructor
  · rw [lipCausalLe_iff]
    rintro (rfl | ⟨γ, a, b, hγ, rfl, rfl⟩)
    · exact (mem_causalFuture_iff (F := frameEquiv12) (U := controlSet2)).mpr
        ⟨0, fun _ ↦ x, isAdmissibleTraj_zero frameEquiv12 zero_mem_controlSet2 x⟩
    · have hshift := hγ.comp_add_const (c := a); rw [sub_self] at hshift
      have hadm := isAdmissible2_of_isLipFutureCausalCurveOn hshift
      simp only [zero_add, sub_add_cancel] at hadm
      exact (mem_causalFuture_iff (F := frameEquiv12) (U := controlSet2)).mpr ⟨b - a, _, hadm⟩
  · exact fun hy ↦ ((causalLe_timeOrientation2_iff_mem_reachableSet2 x y).mpr hy).lipCausalLe

theorem lipCausalSegment_timeOrientation2_eq (x y : ℝ × ℝ × ℝ) :
    lipCausalSegment timeOrientation2 x y =
      {z : ℝ × ℝ × ℝ | z ∈ reachableSet2 x ∧ y ∈ reachableSet2 z} := by
  ext z; simp only [mem_lipCausalSegment_iff, mem_ofPred_eq,
    lipCausalLe_timeOrientation2_iff_mem_reachableSet2]

private lemma isClosed_reachableSet2_zero : IsClosed (reachableSet2 (0, 0, 0)) := by
  rw [reachableSet2_zero_eq_simple]
  let A : Set (ℝ × ℝ × ℝ) := {q : ℝ × ℝ × ℝ | |q.2.1| ≤ q.1}
  have hA_closed : IsClosed A :=
    isClosed_le (continuous_abs.comp (continuous_fst.comp continuous_snd)) continuous_fst
  let φ : ℝ × ℝ × ℝ → ℝ := fun q ↦
    |q.2.2| - (Real.arcosh ((q.1 ^ 2 - q.2.1 ^ 2 + 2) / 2) +
      Real.sinh (Real.arcosh ((q.1 ^ 2 - q.2.1 ^ 2 + 2) / 2))) / 2
  have hφ_cont : ContinuousOn φ A := by
    let ψ : ℝ × ℝ × ℝ → ℝ := fun q ↦ (q.1 ^ 2 - q.2.1 ^ 2 + 2) / 2
    have hψ_maps : MapsTo ψ A (Ici 1) := fun q hq ↦ by
      have hsq := pow_le_pow_left₀ (abs_nonneg q.2.1) hq 2; rw [sq_abs] at hsq
      change 1 ≤ (q.1 ^ 2 - q.2.1 ^ 2 + 2) / 2; linarith
    have harc : ContinuousOn (fun q ↦ Real.arcosh (ψ q)) A :=
      Real.continuousOn_arcosh.comp (by dsimp [ψ]; fun_prop : Continuous ψ).continuousOn hψ_maps
    exact (continuous_abs.comp (continuous_snd.comp continuous_snd)).continuousOn.sub
      ((harc.add (Real.continuous_sinh.comp_continuousOn harc)).div_const 2)
  have hsub : {q : ℝ × ℝ × ℝ | |q.2.1| ≤ q.1 ∧
      |q.2.2| ≤ (Real.arcosh ((q.1 ^ 2 - q.2.1 ^ 2 + 2) / 2) +
        Real.sinh (Real.arcosh ((q.1 ^ 2 - q.2.1 ^ 2 + 2) / 2))) / 2} =
      A ∩ {q | q ∈ A ∧ φ q ≤ 0} := by
    ext q; simp only [mem_inter_iff, mem_ofPred_eq, A, φ, sub_nonpos]; tauto
  rw [hsub]; exact hA_closed.inter (hφ_cont.preimage_isClosed_of_isClosed hA_closed isClosed_Iic)

private lemma mem_reachableSet2_iff_symmLeftMul_mem (x z : ℝ × ℝ × ℝ) :
    z ∈ reachableSet2 x ↔ symmLeftMul (symmInv x) z ∈ reachableSet2 (0, 0, 0) := by
  rw [reachableSet2_eq_image_symmLeftMul x]
  exact ⟨fun ⟨r, hr, h⟩ ↦ h ▸ by simpa only [symmLeftMul_inv_cancel] using hr,
    fun hz ↦ ⟨_, hz, symmLeftMul_cancel_inv x z⟩⟩

theorem isCompact_lipCausalSegment_timeOrientation2 (x y : ℝ × ℝ × ℝ) :
    IsCompact (lipCausalSegment timeOrientation2 x y) := by
  rw [lipCausalSegment_timeOrientation2_eq]
  have hclosed1 : IsClosed {z : ℝ × ℝ × ℝ | z ∈ reachableSet2 x} := by
    rw [show {z : ℝ × ℝ × ℝ | z ∈ reachableSet2 x} =
        (fun z ↦ symmLeftMul (symmInv x) z) ⁻¹' reachableSet2 (0, 0, 0) from
      ext fun z ↦ mem_reachableSet2_iff_symmLeftMul_mem x z]
    exact isClosed_reachableSet2_zero.preimage (by
      change Continuous (fun z : ℝ × ℝ × ℝ ↦ ((-x.1) + z.1, (-x.2.1) + z.2.1,
        (-x.2.2) + z.2.2 + ((-x.1) * z.2.1 - z.1 * (-x.2.1)) / 2)); fun_prop)
  have hclosed2 : IsClosed {z : ℝ × ℝ × ℝ | y ∈ reachableSet2 z} := by
    rw [show {z : ℝ × ℝ × ℝ | y ∈ reachableSet2 z} =
        (fun z ↦ symmLeftMul (symmInv z) y) ⁻¹' reachableSet2 (0, 0, 0) from
      ext fun z ↦ mem_reachableSet2_iff_symmLeftMul_mem z y]
    exact isClosed_reachableSet2_zero.preimage (by
      change Continuous (fun z : ℝ × ℝ × ℝ ↦ ((-z.1) + y.1, (-z.2.1) + y.2.1,
        (-z.2.2) + y.2.2 + ((-z.1) * y.2.1 - y.1 * (-z.2.1)) / 2)); fun_prop)
  let D : ℝ := max (y.1 - x.1) 0
  let B : ℝ := (Real.arcosh ((D ^ 2 + 2) / 2) + Real.sinh (Real.arcosh ((D ^ 2 + 2) / 2))) / 2 +
    (|x.2.2| + (|x.1| * (|x.2.1| + D) + (|x.1| + D) * |x.2.1|) / 2)
  refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset
    (hclosed1.inter hclosed2) (s :=
      Icc x.1 (x.1 + D) ×ˢ (Icc (x.2.1 - D) (x.2.1 + D) ×ˢ Icc (-B) B))
    fun z ⟨hz1, hz2⟩ ↦ ?_
  have h1 := (mem_reachableSet2_iff_symmLeftMul_mem x z).mp hz1
  have h2 := (mem_reachableSet2_iff_symmLeftMul_mem z y).mp hz2
  rw [reachableSet2_zero_eq_simple] at h1 h2
  have hdx1 : |z.2.1 - x.2.1| ≤ z.1 - x.1 := by
    simpa [symmLeftMul_def, symmMul_def, symmInv_def, add_comm, sub_eq_add_neg] using h1.1
  have hdx2 : |y.2.1 - z.2.1| ≤ y.1 - z.1 := by
    simpa [symmLeftMul_def, symmMul_def, symmInv_def, add_comm, sub_eq_add_neg] using h2.1
  have hzx : x.1 ≤ z.1 := by linarith [abs_nonneg (z.2.1 - x.2.1)]
  have hzy : z.1 ≤ y.1 := by linarith [abs_nonneg (y.2.1 - z.2.1)]
  have hz1_le : z.1 - x.1 ≤ D := (sub_le_sub_right hzy x.1).trans (le_max_left _ _)
  have hzy_abs : |z.2.1 - x.2.1| ≤ D := hdx1.trans hz1_le
  have hy_abs : |z.2.1| ≤ |x.2.1| + D := by
    calc |z.2.1| = |(z.2.1 - x.2.1) + x.2.1| := by ring_nf
      _ ≤ |z.2.1 - x.2.1| + |x.2.1| := abs_add_le _ _
      _ ≤ |x.2.1| + D := by linarith
  have hx_abs : |z.1| ≤ |x.1| + D := by
    calc |z.1| = |(z.1 - x.1) + x.1| := by ring_nf
      _ ≤ |z.1 - x.1| + |x.1| := abs_add_le _ _
      _ ≤ |x.1| + D := by rw [abs_of_nonneg (sub_nonneg.mpr hzx)]; linarith
  have harc_le : Real.arcosh (((z.1 - x.1) ^ 2 - (z.2.1 - x.2.1) ^ 2 + 2) / 2) ≤
      Real.arcosh ((D ^ 2 + 2) / 2) := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hdx1 2; rw [sq_abs] at hsq
    have hsq' := pow_le_pow_left₀ (sub_nonneg.mpr hzx) hz1_le 2
    exact (Real.arcosh_le_arcosh (by linarith [sq_nonneg (z.2.1 - x.2.1)])
      (by positivity)).mpr (by linarith [sq_nonneg (z.2.1 - x.2.1)])
  have hsh_le := Real.sinh_le_sinh.mpr harc_le
  have hz_sim : |-x.2.2 + z.2.2 + (-x.1 * z.2.1 - z.1 * -x.2.1) / 2| ≤
      (Real.arcosh ((D ^ 2 + 2) / 2) + Real.sinh (Real.arcosh ((D ^ 2 + 2) / 2))) / 2 := by
    have hz_b := h1.2
    rw [show (symmLeftMul (symmInv x) z).1 = z.1 - x.1 by
          simp [symmLeftMul_def, symmMul_def, symmInv_def]; ring,
      show (symmLeftMul (symmInv x) z).2.1 = z.2.1 - x.2.1 by
          simp [symmLeftMul_def, symmMul_def, symmInv_def]; ring,
      show (symmLeftMul (symmInv x) z).2.2 =
          -x.2.2 + z.2.2 + (-x.1 * z.2.1 - z.1 * -x.2.1) / 2 by
          simp [symmLeftMul_def, symmMul_def, symmInv_def]] at hz_b
    linarith
  have hz_abs : |z.2.2| ≤ B := by
    have htri : |z.2.2| ≤ |-x.2.2 + z.2.2 + (-x.1 * z.2.1 - z.1 * -x.2.1) / 2| +
        |x.2.2 - (-x.1 * z.2.1 - z.1 * -x.2.1) / 2| := by
      calc |z.2.2| = |(-x.2.2 + z.2.2 + (-x.1 * z.2.1 - z.1 * -x.2.1) / 2) +
            (x.2.2 - (-x.1 * z.2.1 - z.1 * -x.2.1) / 2)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have hcor : |x.2.2 - (-x.1 * z.2.1 - z.1 * -x.2.1) / 2| ≤
        |x.2.2| + (|x.1| * (|x.2.1| + D) + (|x.1| + D) * |x.2.1|) / 2 := by
      calc |x.2.2 - (-x.1 * z.2.1 - z.1 * -x.2.1) / 2|
          ≤ |x.2.2| + |(-x.1 * z.2.1 - z.1 * -x.2.1) / 2| := abs_sub _ _
        _ = |x.2.2| + |x.1 * z.2.1 - z.1 * x.2.1| / 2 := by
            rw [abs_div, abs_two, show -x.1 * z.2.1 - z.1 * -x.2.1 = -(x.1 * z.2.1 - z.1 * x.2.1)
              by ring, abs_neg]
        _ ≤ |x.2.2| + (|x.1| * |z.2.1| + |z.1| * |x.2.1|) / 2 := by
            gcongr; exact (abs_sub _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ |x.2.2| + (|x.1| * (|x.2.1| + D) + (|x.1| + D) * |x.2.1|) / 2 := by gcongr
    dsimp only [B]; linarith
  exact ⟨⟨hzx, by linarith⟩,
    ⟨⟨by linarith [neg_abs_le (z.2.1 - x.2.1)], by linarith [le_abs_self (z.2.1 - x.2.1)]⟩,
      abs_le.mp hz_abs⟩⟩

theorem isCompact_causalSegment_timeOrientation2 (x y : ℝ × ℝ × ℝ) :
    IsCompact (causalSegment timeOrientation2 x y) := by
  have heq : causalSegment timeOrientation2 x y = lipCausalSegment timeOrientation2 x y := by
    ext z; simp only [mem_causalSegment_iff, mem_lipCausalSegment_iff,
      causalLe_timeOrientation2_iff_mem_reachableSet2,
      lipCausalLe_timeOrientation2_iff_mem_reachableSet2]
  rw [heq]; exact isCompact_lipCausalSegment_timeOrientation2 x y

theorem isLipGloballyHyperbolic_lorentzMetric2 :
    IsLipGloballyHyperbolic 2 lorentzMetric2 timeOrientation2 :=
  (isLipGloballyHyperbolic_iff _ _ _).mpr
    ⟨isLorentzianMetric_lorentzMetric2, isLipCausalSpacetime_timeOrientation2,
      isCompact_lipCausalSegment_timeOrientation2⟩

theorem isGloballyHyperbolic_lorentzMetric2 :
    IsGloballyHyperbolic 2 lorentzMetric2 timeOrientation2 :=
  (isGloballyHyperbolic_iff _ _ _).mpr
    ⟨isLorentzianMetric_lorentzMetric2, isCausalSpacetime_timeOrientation2,
      isCompact_causalSegment_timeOrientation2⟩

end CausalityAndGlobalHyperbolicity

end Papers.arxiv_2407_07379

end
