module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manas Bhatnagar, Robin Young, "A Convergent
   Front Tracking Scheme", arXiv:2411.09086, https://arxiv.org/abs/2411.09086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2411_09086.BVPartition
public import Papers.arxiv_2411_09086.WaveSpeed

import all Papers.arxiv_2411_09086.ConservationLaw
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Initialization of BV Initial Conditions

Piecewise-continuous and piecewise-constant interpolants, initial wave-sequence construction,
and a $2 \times 2$ genuinely nonlinear BV-norm counterexample from Section 5 of Manas Bhatnagar
and Robin Young, *Weak\* solutions III: A convergent front tracking scheme* (`arXiv:2411.09086`),
formalized on `EuclideanSpace ℝ (Fin N)` under standard Lean axioms.

## Main declarations

* `initMidShift`, `initPiecewiseCont`, `lsqWaveSpeed`, `initLsqSpeeds`, `initWaveSeq`,
  `initPiecewiseConst`, `eVariationOn_centeredWaveInitial_le`.
* `burgers2Domain`, `burgers2Law`, `burgers2WaveFamily`,
  `isGloballyUniquelySolvableGRP_burgers2WaveFamily`, `init_bv_difference_counterexample`.

## Source correspondence

* Initial data discretization (`\eqref{u0h}`): `initMidShift`,
  `initPiecewiseCont`, `initWaveSeq`, `initPiecewiseConst`,
  `init_bv_difference_counterexample`.

## Formalization Notes

* In `\eqref{u0h}` and `\label{lem:init}`, the paper claims `‖u⁰ - û⁰‖_{BV} < C ε^{e_i}` for
  general BV initial data. On the genuinely nonlinear $2 \times 2$ conservation law `burgers2Law`
  with smooth data `u₀(x) = (1 + x, 1 + x)` on `[0, 1]`, any finite gRP partition with positive
  GNL widths satisfies `√2 ≤ ‖u₀ - û⁰‖_{BV([0,1])}` (`init_bv_difference_counterexample`).
-/

public section

namespace Papers.arxiv_2411_09086

open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal InnerProductSpace ContDiff

/-! ### 2. Piecewise Interpolants, Initial Wave Sequence, and Sharp Error Bounds -/

section InitializationConstruction

/-- Midpoint shift $x_j^{(0)} = x_j + \frac{1}{2}(x_{j+1} - x_j - \sum_k w_{j,k})$. -/
noncomputable def initMidShift {m N : ℕ} (x : Fin (m + 1) → ℝ) (w : Fin m → Fin N → ℝ)
    (j : Fin m) : ℝ :=
  x j.castSucc + (x j.succ - x j.castSucc - ∑ k : Fin N, w j k) / 2

theorem initMidShift_def {m N : ℕ} (x : Fin (m + 1) → ℝ) (w : Fin m → Fin N → ℝ) (j : Fin m) :
    initMidShift x w j = x j.castSucc + (x j.succ - x j.castSucc - ∑ k : Fin N, w j k) / 2 := by
  rw [initMidShift]

theorem initMidShift_mem_Ioo {m N : ℕ} {x : Fin (m + 1) → ℝ} {w : Fin m → Fin N → ℝ}
    (j : Fin m) (hw : ∑ k : Fin N, w j k < x j.succ - x j.castSucc) :
    x j.castSucc < initMidShift x w j ∧ initMidShift x w j + ∑ k : Fin N, w j k < x j.succ := by
  rw [initMidShift_def]; constructor <;> linarith

/-- Piecewise-continuous gRP interpolant $\hat u^0$ matching `grpInitial` on each $(x_j, x_{j+1})$
and $u_0$ outside the open partition intervals. -/
noncomputable def initPiecewiseCont {N m : ℕ} {L : ConservationLaw N} (W : WaveCurveFamily L)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin N)) (x : Fin (m + 1) → ℝ) (w : Fin m → Fin N → ℝ)
    (shift : Fin m → ℝ) (ζ : Fin m → Fin N → ℝ) (y : ℝ) : EuclideanSpace ℝ (Fin N) := by
  classical
  exact if h : ∃ j : Fin m, y ∈ Ioo (x j.castSucc) (x j.succ) then
    let j := h.choose
    grpInitial W (w j) (Function.rightLim u₀ (x j.castSucc)) (ζ j) (y - shift j)
  else u₀ y

/-- Evaluation of `initPiecewiseCont` on $(x_j, x_{j+1})$ under `StrictMono x`. -/
theorem initPiecewiseCont_on_Ioo {N m : ℕ} {L : ConservationLaw N} (W : WaveCurveFamily L)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin N)) {x : Fin (m + 1) → ℝ} (hx : StrictMono x)
    (w : Fin m → Fin N → ℝ) (shift : Fin m → ℝ) (ζ : Fin m → Fin N → ℝ) {j : Fin m} {y : ℝ}
    (hy : y ∈ Ioo (x j.castSucc) (x j.succ)) :
    initPiecewiseCont W u₀ x w shift ζ y =
      grpInitial W (w j) (Function.rightLim u₀ (x j.castSucc)) (ζ j) (y - shift j) := by
  classical
  have hex : ∃ j' : Fin m, y ∈ Ioo (x j'.castSucc) (x j'.succ) := ⟨j, hy⟩
  simp only [initPiecewiseCont, hex, ↓reduceDIte]
  have huniq : hex.choose = j := by
    by_contra hne
    have hmem := hex.choose_spec
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : hex.choose.succ ≤ j.castSucc := Fin.le_def.mpr hlt
      linarith [hx.monotone hle, hmem.2, hy.1]
    · have hle : j.succ ≤ hex.choose.castSucc := Fin.le_def.mpr hgt
      linarith [hx.monotone hle, hy.2, hmem.1]
  rw [huniq]

/-- Evaluation of `initPiecewiseCont` at any partition node $x_i$ under `StrictMono x`. -/
theorem initPiecewiseCont_at_partition {N m : ℕ} {L : ConservationLaw N} (W : WaveCurveFamily L)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin N)) {x : Fin (m + 1) → ℝ} (hx : StrictMono x)
    (w : Fin m → Fin N → ℝ) (shift : Fin m → ℝ) (ζ : Fin m → Fin N → ℝ) (i : Fin (m + 1)) :
    initPiecewiseCont W u₀ x w shift ζ (x i) = u₀ (x i) := by
  classical
  have hnot : ¬ ∃ j : Fin m, x i ∈ Ioo (x j.castSucc) (x j.succ) := by
    rintro ⟨j, h1, h2⟩
    have hlt1 := hx.lt_iff_lt.mp h1
    have hlt2 := hx.lt_iff_lt.mp h2
    change j.val < i.val at hlt1; change i.val < j.val + 1 at hlt2; omega
  simp only [initPiecewiseCont, hnot, ↓reduceDIte]

/-- Least-squares wave speed with fallback when $q(u_R) = q(u_L)$. -/
noncomputable def lsqWaveSpeed {N : ℕ} (L : ConservationLaw N)
    (uL uR : EuclideanSpace ℝ (Fin N)) (fallback : ℝ) : ℝ :=
  if L.conserved uR - L.conserved uL = 0 then fallback
  else leastSquaresSpeedVec (L.conserved uR - L.conserved uL) (L.flux uR - L.flux uL)

theorem lsqWaveSpeed_def {N : ℕ} (L : ConservationLaw N)
    (uL uR : EuclideanSpace ℝ (Fin N)) (fallback : ℝ) :
    lsqWaveSpeed L uL uR fallback =
      if L.conserved uR - L.conserved uL = 0 then fallback
      else leastSquaresSpeedVec (L.conserved uR - L.conserved uL) (L.flux uR - L.flux uL) := by
  rw [lsqWaveSpeed]

/-- Least-squares speed assignment for every wave in a discretized gRP block. -/
noncomputable def initLsqSpeeds {N : ℕ} {L : ConservationLaw N} (W : WaveCurveFamily L)
    (uL : EuclideanSpace ℝ (Fin N)) (w ζ : Fin N → ℝ) (M : Fin N → ℕ)
    (subStrength : ∀ k : Fin N, Fin (M k) → ℝ) (k : Fin N) (i : Fin (M k)) : ℝ := by
  classical
  exact if L.IsGenuinelyNonlinear k ∧ 0 < ζ k then
    let u₁ := dgRSSubLevel W w uL ζ M subStrength k i.castSucc
    let u₂ := dgRSSubLevel W w uL ζ M subStrength k i.succ
    lsqWaveSpeed L u₁ u₂ ((L.eigenval k u₁ + L.eigenval k u₂) / 2)
  else
    let u₁ := grpChain W w uL ζ k.castSucc
    let u₂ := grpChain W w uL ζ k.succ
    lsqWaveSpeed L u₁ u₂ (grpWaveLeftSpeed W w k u₁ (ζ k))

private noncomputable def initFamilyFronts {N : ℕ} {L : ConservationLaw N} (W : WaveCurveFamily L)
    (uL : EuclideanSpace ℝ (Fin N)) (x₀ : ℝ) (w ζ : Fin N → ℝ) (M : Fin N → ℕ)
    (subStrength : ∀ k : Fin N, Fin (M k) → ℝ) (s : ∀ k : Fin N, Fin (M k) → ℝ)
    (k : Fin N) : List (WaveFront N) := by
  classical
  exact if ζ k = 0 then []
  else if w k = 0 then
    if L.IsGenuinelyNonlinear k ∧ 0 < ζ k then
      List.ofFn fun i : Fin (M k) ↦
        let u₁ := dgRSSubLevel W w uL ζ M subStrength k i.castSucc
        let u₂ := dgRSSubLevel W w uL ζ M subStrength k i.succ
        { strength := subStrength k i, family := k, leftLevel := u₁, rightLevel := u₂,
          speed := s k i, width := 0, widthRefTime := 0, centerPos := x₀ + grpCumWidth w k,
          centerTime := 0, widthRate := L.eigenval k u₂ - L.eigenval k u₁,
          nextInteractTime := ⊤, precond := ContinuousLinearMap.id ℝ _ }
    else
      let u₁ := grpChain W w uL ζ k.castSucc
      let u₂ := grpChain W w uL ζ k.succ
      [{ strength := ζ k, family := k, leftLevel := u₁, rightLevel := u₂,
         speed := if h0 : 0 < M k then s k ⟨0, h0⟩ else 0, width := 0, widthRefTime := 0,
         centerPos := x₀ + grpCumWidth w k, centerTime := 0,
         widthRate := L.eigenval k u₂ - L.eigenval k u₁,
         nextInteractTime := ⊤, precond := ContinuousLinearMap.id ℝ _ }]
  else
    let u₁ := grpChain W w uL ζ k.castSucc
    let u₂ := grpChain W w uL ζ k.succ
    let tc := simpleWaveCenterTime L k u₁ u₂ (w k)
    let xc := x₀ + grpCumWidth w k + simpleWaveCenterPos L k u₁ u₂ (w k)
    if 0 < ζ k then
      List.ofFn fun i : Fin (M k) ↦
        let a₁ := dgRSSubLevel W w uL ζ M subStrength k i.castSucc
        let a₂ := dgRSSubLevel W w uL ζ M subStrength k i.succ
        { strength := subStrength k i, family := k, leftLevel := a₁, rightLevel := a₂,
          speed := s k i, width := (L.eigenval k a₂ - L.eigenval k a₁) * (-tc),
          widthRefTime := 0, centerPos := xc, centerTime := tc,
          widthRate := L.eigenval k a₂ - L.eigenval k a₁,
          nextInteractTime := ⊤, precond := ContinuousLinearMap.id ℝ _ }
    else
      [{ strength := ζ k, family := k, leftLevel := u₁, rightLevel := u₂,
         speed := if h0 : 0 < M k then s k ⟨0, h0⟩ else 0, width := w k, widthRefTime := 0,
         centerPos := xc, centerTime := tc, widthRate := L.eigenval k u₂ - L.eigenval k u₁,
         nextInteractTime := ⊤, precond := ContinuousLinearMap.id ℝ _ }]

/-- Discretized initial wave sequence $\Gamma^{0+}$ assembling exact RPs at partition points and
discretized gRPs on each interior subinterval. -/
noncomputable def initWaveSeq {N m : ℕ} {L : ConservationLaw N} (W : WaveCurveFamily L)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin N)) (x : Fin (m + 1) → ℝ)
    (w : Fin m → Fin N → ℝ) (shift : Fin m → ℝ) (ζ : Fin m → Fin N → ℝ)
    (MInt : Fin m → Fin N → ℕ) (subInt : ∀ j : Fin m, ∀ k : Fin N, Fin (MInt j k) → ℝ)
    (sInt : ∀ j : Fin m, ∀ k : Fin N, Fin (MInt j k) → ℝ)
    (ζPt : Fin (m + 1) → Fin N → ℝ) (MPt : Fin (m + 1) → Fin N → ℕ)
    (subPt : ∀ i : Fin (m + 1), ∀ k : Fin N, Fin (MPt i k) → ℝ)
    (sPt : ∀ i : Fin (m + 1), ∀ k : Fin N, Fin (MPt i k) → ℝ) : WaveSequence N :=
  let ptL : Fin (m + 1) → EuclideanSpace ℝ (Fin N) := fun i ↦
    if i.val = 0 then u₀ (x 0) else Function.leftLim u₀ (x i)
  let ptR : Fin (m + 1) → EuclideanSpace ℝ (Fin N) := fun i ↦
    if i.val = m then u₀ (x (Fin.last m)) else Function.rightLim u₀ (x i)
  let rp0 := (List.ofFn (initFamilyFronts W (ptL 0) (x 0) 0 (ζPt 0) (MPt 0) (subPt 0)
    (sPt 0))).flatten
  let mid := (List.ofFn fun j : Fin m ↦
    (List.ofFn (initFamilyFronts W (ptR j.castSucc) (shift j) (w j) (ζ j)
      (MInt j) (subInt j) (sInt j))).flatten ++
    (List.ofFn (initFamilyFronts W (ptL j.succ) (x j.succ) 0 (ζPt j.succ)
      (MPt j.succ) (subPt j.succ) (sPt j.succ))).flatten).flatten
  ⟨(rp0 ++ mid).length, fun r ↦ (rp0 ++ mid)[r]⟩

/-- Piecewise-constant approximation $\hat{\hat u}^0$ induced by `Γ` at $t = 0$. -/
noncomputable def initPiecewiseConst {N : ℕ} (uLeft : EuclideanSpace ℝ (Fin N))
    (Γ : WaveSequence N) (y : ℝ) : EuclideanSpace ℝ (Fin N) :=
  piecewiseStepSum uLeft (fun r ↦ (Γ.waves r).pos 0)
    (fun r ↦ (Γ.waves r).rightLevel - (Γ.waves r).leftLevel) y

theorem initPiecewiseConst_def {N : ℕ} (uLeft : EuclideanSpace ℝ (Fin N))
    (Γ : WaveSequence N) (y : ℝ) :
    initPiecewiseConst uLeft Γ y =
      piecewiseStepSum uLeft (fun r ↦ (Γ.waves r).pos 0)
        (fun r ↦ (Γ.waves r).rightLevel - (Γ.waves r).leftLevel) y := by
  rw [initPiecewiseConst]

private lemma compact_lipschitz_of_contDiffOn {N : ℕ} {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {U K : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {f : EuclideanSpace ℝ (Fin N) → E'} (hf : ContDiffOn ℝ 1 f U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ C * ‖x - y‖ := by
  have hloc : LocallyLipschitzOn K f := fun x hx ↦ by
    obtain ⟨C, t, ht, hlip⟩ :=
      ((hf x (hKU hx)).contDiffAt (hU.mem_nhds (hKU hx))).exists_lipschitzOnWith
    exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hlip⟩
  obtain ⟨C, hC⟩ := hloc.exists_lipschitzOnWith_of_compact hK
  exact ⟨C, C.2, fun x hx y hy ↦ by
    simpa only [dist_eq_norm, NNReal.coe_mul] using hC.dist_le_mul x hx y hy⟩

/-- Total variation bound on `centeredWaveInitial` along a simple wave of `L`. -/
theorem eVariationOn_centeredWaveInitial_le {N : ℕ} {L : ConservationLaw N} (W : WaveCurveFamily L)
    {k : Fin N} (hgnl : L.IsGenuinelyNonlinear k) {uL : EuclideanSpace ℝ (Fin N)}
    (huL : uL ∈ L.domain) {ζR : ℝ} (hζR : ζR ∈ W.simpleDomain k uL) {w Mr : ℝ} (hw : 0 < w)
    (hMr0 : 0 ≤ Mr) (hMr : ∀ ζ ∈ uIcc 0 ζR, ‖L.eigenvec k (W.simpleCurve k uL ζ)‖ ≤ Mr) :
    eVariationOn (centeredWaveInitial W k uL ζR w) Set.univ ≤ ENNReal.ofReal (Mr * |ζR|) := by
  by_cases hζ0 : ζR = 0
  · subst hζ0
    have hconst : eVariationOn (centeredWaveInitial W k uL 0 w) Set.univ = 0 :=
      eVariationOn.constant_on fun _ ⟨_, _, hx⟩ _ ⟨_, _, hy⟩ ↦ by
        subst hx hy; rw [centeredWaveInitial_def, centeredWaveInitial_def]; simp
    simp [hconst]
  · let uR := W.simpleCurve k uL ζR
    let tc := simpleWaveCenterTime L k uL uR w
    let xc := simpleWaveCenterPos L k uL uR w
    let param : ℝ → ℝ := fun y ↦
      if y ≤ 0 then 0 else if w ≤ y then ζR else eigenvalSimpleInv W k uL ((xc - y) / tc)
    have hsubD : uIcc 0 ζR ⊆ W.simpleDomain k uL :=
      (W.ordConnected_simpleDomain k uL huL).uIcc_subset (W.zero_mem_simpleDomain k uL huL) hζR
    have hparam_mem : ∀ y : ℝ, param y ∈ uIcc 0 ζR := fun y ↦ by
      dsimp only [param]; split_ifs with hy0 hyw
      · exact left_mem_uIcc
      · exact right_mem_uIcc
      · obtain ⟨ζ, hζm, hxeq⟩ := (bijOn_charFocusMap W hgnl huL hζR hζ0 hw).surjOn
          ⟨(not_le.mp hy0).le, (not_le.mp hyw).le⟩
        have htc_ne := simpleWaveCenterTime_ne_zero W hgnl huL hζR hζ0 hw
        have hval : (xc - y) / tc = L.eigenval k (W.simpleCurve k uL ζ) := by
          rw [← hxeq, charFocusMap_def]; dsimp only [xc, tc, uR]; field_simp; ring
        rwa [hval, eigenvalSimpleInv_apply_eigenval W hgnl huL (hsubD hζm)]
    have hcw_eq : ∀ y : ℝ, centeredWaveInitial W k uL ζR w y = W.simpleCurve k uL (param y) :=
      fun y ↦ by
        rw [centeredWaveInitial_def]; simp only [hζ0, ↓reduceIte]; dsimp only [param]
        split_ifs with hy0 hyw
        · exact (W.simpleCurve_zero k uL huL).symm
        · rfl
        · rfl
    have hcurve_lip : ∀ a b : ℝ, a ∈ uIcc 0 ζR → b ∈ uIcc 0 ζR →
        ‖W.simpleCurve k uL b - W.simpleCurve k uL a‖ ≤ Mr * |b - a| := fun a b ha hb ↦ by
      have hab_sub := ordConnected_uIcc.uIcc_subset ha hb
      have hderiv : ∀ s ∈ uIcc a b, HasDerivAt (W.simpleCurve k uL)
          (L.eigenvec k (W.simpleCurve k uL s)) s :=
        fun s hs ↦ W.hasDerivAt_simpleCurve k uL huL s (hsubD (hab_sub hs))
      have hcont : ContinuousOn (fun s ↦ L.eigenvec k (W.simpleCurve k uL s)) (uIcc a b) :=
        (L.contDiffOn_eigenvec k).continuousOn.comp
          (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
          fun s hs ↦ W.simpleCurve_mem_domain k uL huL s (hsubD (hab_sub hs))
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
      exact intervalIntegral.norm_integral_le_of_norm_le_const
        fun s hs ↦ hMr s (hab_sub (uIoc_subset_uIcc hs))
    have hmono_or_anti : Monotone param ∨ Antitone param := by
      have hsm := W.strictMonoOn_eigenval_simpleCurve hgnl huL
      rcases lt_or_gt_of_ne hζ0 with hneg | hpos
      · right; intro a b hab
        have htc := (compression_iff_centerTime_pos W hgnl huL hζR hw).2.mp
          ((compression_iff_centerTime_pos W hgnl huL hζR hw).1.mp hneg)
        have ha := (antitone_eigenval_centeredWaveInitial W hgnl huL hζR hw htc).1 hab
        dsimp only at ha; rw [hcw_eq a, hcw_eq b] at ha
        exact not_lt.mp fun hlt ↦
          not_lt.mpr ha (hsm (hsubD (hparam_mem a)) (hsubD (hparam_mem b)) hlt)
      · left; intro a b hab
        have htc := (rarefaction_iff_centerTime_neg W hgnl huL hζR hw).2.mp
          ((rarefaction_iff_centerTime_neg W hgnl huL hζR hw).1.mp hpos)
        have ha := (monotone_eigenval_centeredWaveInitial W hgnl huL hζR hw htc).1 hab
        dsimp only at ha; rw [hcw_eq a, hcw_eq b] at ha
        exact not_lt.mp fun hlt ↦
          not_lt.mpr ha (hsm (hsubD (hparam_mem b)) (hsubD (hparam_mem a)) hlt)
    rw [eVariationOn.eVariationOn_eq_strictMonoOn]
    refine iSup_le fun ⟨n, u, hu_mono, _⟩ ↦ ?_
    have hsum_le : ∑ i ∈ Finset.range n,
        edist (centeredWaveInitial W k uL ζR w (u (i + 1)))
          (centeredWaveInitial W k uL ζR w (u i)) ≤
        ENNReal.ofReal (Mr * ∑ i ∈ Finset.range n, |param (u (i + 1)) - param (u i)|) := by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [hcw_eq, hcw_eq, eDist_eq_eNorm_sub, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hcurve_lip _ _ (hparam_mem _) (hparam_mem _))
    have htel : ∑ i ∈ Finset.range n, |param (u (i + 1)) - param (u i)| ≤ |ζR| := by
      have h0 := hparam_mem (u 0); have hn := hparam_mem (u n)
      have hmono_u : ∀ i ∈ Finset.range n, u i ≤ u (i + 1) := fun i hi ↦ hu_mono.monotoneOn
        (Finset.mem_range.mp hi).le (Nat.succ_le_of_lt (Finset.mem_range.mp hi)) (Nat.le_succ i)
      rcases hmono_or_anti with hm | ha
      · rw [Finset.sum_congr rfl fun i hi ↦ abs_of_nonneg (sub_nonneg.mpr (hm (hmono_u i hi))),
          ← Nat.Ico_zero_eq_range, sum_Ico_sub_eq (fun i ↦ param (u i)) (Nat.zero_le n)]
        rcases le_total 0 ζR with h | h <;> [rw [uIcc_of_le h] at h0 hn; rw [uIcc_of_ge h] at h0 hn]
        · rw [abs_of_nonneg h]; linarith [h0.1, hn.2]
        · rw [abs_of_nonpos h]; linarith [h0.1, hn.2]
      · rw [Finset.sum_congr rfl fun i hi ↦
            (abs_of_nonpos (sub_nonpos.mpr (ha (hmono_u i hi)))).trans (neg_sub _ _),
          show (∑ i ∈ Finset.range n, (param (u i) - param (u (i + 1)))) =
            param (u 0) - param (u n) by
            simpa [Nat.Ico_zero_eq_range, sub_eq_add_neg, add_comm] using
              sum_Ico_sub_eq (fun i ↦ -param (u i)) (Nat.zero_le n)]
        rcases le_total 0 ζR with h | h <;> [rw [uIcc_of_le h] at h0 hn; rw [uIcc_of_ge h] at h0 hn]
        · rw [abs_of_nonneg h]; linarith [h0.2, hn.1]
        · rw [abs_of_nonpos h]; linarith [h0.2, hn.1]
    exact hsum_le.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left htel hMr0))

private lemma wfAdjOk_append {α : Type*} {P : α → α → Prop} {l₁ l₂ : List α}
    (h₁ : ∀ (i : ℕ) (hi : i + 1 < l₁.length), P l₁[i] l₁[i + 1])
    (h₂ : ∀ (i : ℕ) (hi : i + 1 < l₂.length), P l₂[i] l₂[i + 1])
    (hbridge : ∀ (hne1 : l₁ ≠ []) (hne2 : l₂ ≠ []), P (l₁.getLast hne1) (l₂.head hne2)) :
    ∀ (i : ℕ) (hi : i + 1 < (l₁ ++ l₂).length), P (l₁ ++ l₂)[i] (l₁ ++ l₂)[i + 1] := by
  intro i hi; simp only [List.length_append] at hi
  by_cases hi1 : i + 1 < l₁.length
  · rw [List.getElem_append_left (Nat.lt_of_succ_lt hi1), List.getElem_append_left hi1]
    exact h₁ i hi1
  · by_cases heq : i + 1 = l₁.length
    · have hne1 : l₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hne2 : l₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hlast : l₁[i] = l₁.getLast hne1 := by rw [List.getLast_eq_getElem]; congr 1; omega
      have hhead : l₂[i + 1 - l₁.length] = l₂.head hne2 := by
        rw [List.head_eq_getElem]; congr 1; omega
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega), hlast, hhead]
      exact hbridge hne1 hne2
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have hl_eq : l₂[i + 1 - l₁.length] = l₂[i - l₁.length + 1] := by congr 1; omega
      rw [hl_eq]; exact h₂ (i - l₁.length) (by omega)

private def WFChainOk {N : ℕ} (uL uR : EuclideanSpace ℝ (Fin N))
    (l : List (WaveFront N)) : Prop :=
  (∀ (i : ℕ) (hi : i + 1 < l.length), l[i].rightLevel = l[i + 1].leftLevel) ∧
  (l = [] → uL = uR) ∧ (∀ h : l ≠ [], (l.head h).leftLevel = uL) ∧
  (∀ h : l ≠ [], (l.getLast h).rightLevel = uR)

private lemma wfChainOk_append {N : ℕ} {uL uM uR : EuclideanSpace ℝ (Fin N)}
    {l₁ l₂ : List (WaveFront N)} (h₁ : WFChainOk uL uM l₁) (h₂ : WFChainOk uM uR l₂) :
    WFChainOk uL uR (l₁ ++ l₂) :=
  ⟨wfAdjOk_append (P := fun x y ↦ x.rightLevel = y.leftLevel) h₁.1 h₂.1
     fun hne1 hne2 ↦ (h₁.2.2.2 hne1).trans (h₂.2.2.1 hne2).symm,
   fun h ↦ let ⟨h1, h2⟩ := List.append_eq_nil_iff.mp h; (h₁.2.1 h1).trans (h₂.2.1 h2),
   fun h ↦ by rcases l₁ with _ | ⟨a, t⟩
              · exact (h₂.2.2.1 (by simpa using h)).trans (h₁.2.1 rfl).symm
              · exact h₁.2.2.1 (List.cons_ne_nil a t),
   fun h ↦ by rcases l₂ with _ | ⟨a, t⟩
              · simp only [List.append_nil] at h ⊢
                exact (h₁.2.2.2 h).trans (h₂.2.1 rfl)
              · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil a t)]
                exact h₂.2.2.2 (List.cons_ne_nil a t)⟩

private lemma wfChainOk_ofFn {N : ℕ} : ∀ {n : ℕ} (u : Fin (n + 1) → EuclideanSpace ℝ (Fin N))
    (f : Fin n → List (WaveFront N)),
    (∀ i : Fin n, WFChainOk (u i.castSucc) (u i.succ) (f i)) →
    WFChainOk (u 0) (u (Fin.last n)) (List.ofFn f).flatten
  | 0, u, _, _ =>
    ⟨fun _ hi ↦ by simp at hi, fun _ ↦ rfl, fun h ↦ by simp at h, fun h ↦ by simp at h⟩
  | n + 1, u, f, hf => by
    rw [List.ofFn_succ, List.flatten_cons]
    exact wfChainOk_append (hf 0) (wfChainOk_ofFn (fun i ↦ u i.succ) (fun i ↦ f i.succ)
      (fun i ↦ hf i.succ))

end InitializationConstruction

/-! ### 3. $2 \times 2$ Genuinely Nonlinear Counterexample to BV Interpolation Bound -/

section Burgers2Counterexample

private noncomputable def mkVec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1

@[simp] private lemma mkVec2_zero (a b : ℝ) : mkVec2 a b 0 = a := by simp [mkVec2]
@[simp] private lemma mkVec2_one (a b : ℝ) : mkVec2 a b 1 = b := by simp [mkVec2]

private lemma ext_vec2 {x y : EuclideanSpace ℝ (Fin 2)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption

private lemma hasFDerivAt_mkVec2 {f0 f1 : EuclideanSpace ℝ (Fin 2) → ℝ}
    {u : EuclideanSpace ℝ (Fin 2)} {a00 a01 a10 a11 : ℝ}
    (h0 : HasFDerivAt f0 (a00 • EuclideanSpace.proj (𝕜 := ℝ) 0 +
      a01 • EuclideanSpace.proj (𝕜 := ℝ) 1) u)
    (h1 : HasFDerivAt f1 (a10 • EuclideanSpace.proj (𝕜 := ℝ) 0 +
      a11 • EuclideanSpace.proj (𝕜 := ℝ) 1) u) :
    HasFDerivAt (fun x ↦ mkVec2 (f0 x) (f1 x))
      ((Matrix.of ![![a00, a01], ![a10, a11]]).toEuclideanLin.toContinuousLinearMap) u := by
  refine ((h0.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
    (h1.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ext_vec2 ?_ ?_ <;>
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]

/-- Open strictly hyperbolic rectangle $\{u \in \mathbb{R}^2 \mid 0 < u_0 < 3,\ 0 < u_1\}$. -/
def burgers2Domain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {u | 0 < u 0 ∧ u 0 < 3 ∧ 0 < u 1}

theorem isOpen_burgers2Domain : IsOpen burgers2Domain := by
  have hc (i : Fin 2) : Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦ u i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  exact (isOpen_lt continuous_const (hc 0)).inter
    ((isOpen_lt (hc 0) continuous_const).inter (isOpen_lt continuous_const (hc 1)))

private lemma hasFDerivAt_burgers2Flux (u : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ mkVec2 (x 0 ^ 2 / 2) (3 * x 1 + x 1 ^ 2 / 2))
      ((Matrix.of ![![u 0, 0], ![0, 3 + u 1]]).toEuclideanLin.toContinuousLinearMap) u := by
  let p (i : Fin 2) := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := u)
  have hd0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 / 2)
      (u 0 • EuclideanSpace.proj (𝕜 := ℝ) 0 + (0 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 1) u := by
    convert ((p 0).pow 2).const_mul (2 : ℝ)⁻¹ using 1
    · ext x; simp [div_eq_inv_mul]
    · ext v; simp; ring
  have hd1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ 3 * x 1 + x 1 ^ 2 / 2)
      ((0 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (3 + u 1) • EuclideanSpace.proj (𝕜 := ℝ) 1) u := by
    convert ((p 1).const_mul 3).add (((p 1).pow 2).const_mul (2 : ℝ)⁻¹) using 1
    · ext x; simp [div_eq_inv_mul]
    · ext v; simp; ring
  exact hasFDerivAt_mkVec2 hd0 hd1

/-- Decoupled $2 \times 2$ genuinely nonlinear strictly hyperbolic conservation law on
`burgers2Domain` with $q(u) = u$ and $f(u) = (u_0^2 / 2,\ 3 u_1 + u_1^2 / 2)$. -/
noncomputable def burgers2Law : ConservationLaw 2 where
  domain := burgers2Domain
  isOpen_domain := isOpen_burgers2Domain
  conserved := id
  flux u := mkVec2 (u 0 ^ 2 / 2) (3 * u 1 + u 1 ^ 2 / 2)
  contDiffOn_conserved := contDiff_id.contDiffOn
  contDiffOn_flux := by
    let p (i : Fin 2) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff (n := 2)
    exact (((((p 0).pow 2).div_const 2).smul (contDiff_const (c := EuclideanSpace.single 0 1))).add
      (((((contDiff_const (c := (3 : ℝ))).mul (p 1)).add
        (((p 1).pow 2).div_const 2))).smul
          (contDiff_const (c := EuclideanSpace.single 1 1)))).contDiffOn
  det_fderiv_conserved_ne_zero := fun _ _ ↦ by
    rw [fderiv_id]
    exact (LinearMap.det_id (A := ℝ) (M := EuclideanSpace ℝ (Fin 2))).trans_ne one_ne_zero
  eigenval k u := match k with | 0 => u 0 | 1 => 3 + u 1
  eigenvec k _ := EuclideanSpace.single k 1
  contDiffOn_eigenval k := by
    let p (i : Fin 2) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff (n := 1)
    fin_cases k
    · exact (p 0).contDiffOn
    · exact ((contDiff_const (c := (3 : ℝ))).add (p 1)).contDiffOn
  contDiffOn_eigenvec _ := contDiff_const.contDiffOn
  eigenvec_ne_zero k _ _ h := by
    have hk := congr_fun (congr_arg WithLp.ofLp h) k; simp at hk
  generalized_eigenvalue k u _ := by
    rw [(hasFDerivAt_burgers2Flux u).fderiv, fderiv_id, ContinuousLinearMap.id_apply]
    fin_cases k <;> (refine ext_vec2 ?_ ?_ <;>
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply])
  strictly_hyperbolic u hu i j hij := by
    fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · exact hu.2.1.trans (by linarith [hu.2.2])
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)

/-- Both characteristic families of `burgers2Law` are genuinely nonlinear. -/
theorem isGenuinelyNonlinear_burgers2Law (k : Fin 2) : burgers2Law.IsGenuinelyNonlinear k := by
  intro u _
  rw [ConservationLaw.charNonlinearity_def]
  fin_cases k
  · change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) u (EuclideanSpace.single 0 1) > 0
    rw [(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.fderiv]; simp
  · have hd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ 3 + x 1)
        (EuclideanSpace.proj (𝕜 := ℝ) 1) u := by
      simpa using ((EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt (x := u)).const_add (3 : ℝ)
    change fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ 3 + x 1) u (EuclideanSpace.single 1 1) > 0
    rw [hd.fderiv]; simp

theorem hasPureFieldTypes_burgers2Law : burgers2Law.HasPureFieldTypes :=
  fun k ↦ Or.inl (isGenuinelyNonlinear_burgers2Law k)

theorem hasExtendedLax_burgers2Law : burgers2Law.HasExtendedLax := by
  intro u_m _ k k' hkk' u_l u_r σ₁ σ₂ h1 h2
  have hk0 : k = 0 := by fin_cases k <;> fin_cases k' <;> simp at hkk' ⊢
  have hk1 : k' = 1 := by fin_cases k <;> fin_cases k' <;> simp at hkk' ⊢
  subst hk0 hk1
  have h1a := h1.2.2.1; have h1b := h1.1.1.2.1
  have h2a := h2.2.1; have h2b := h2.1.2.1.2.2
  dsimp [burgers2Law] at h1a h2a
  linarith

/-- Global decoupled wave-curve family for `burgers2Law`. -/
noncomputable def burgers2WaveFamily : WaveCurveFamily burgers2Law where
  simpleDomain k u := match k with | 0 => Ioo (-u 0) (3 - u 0) | 1 => Ioi (-u 1)
  isOpen_simpleDomain k _ _ := by fin_cases k <;> [exact isOpen_Ioo; exact isOpen_Ioi]
  ordConnected_simpleDomain k _ _ := by
    fin_cases k <;> [exact ordConnected_Ioo; exact ordConnected_Ioi]
  zero_mem_simpleDomain k u hu := by
    fin_cases k
    · exact ⟨by linarith [hu.1], by linarith [hu.2.1]⟩
    · rw [mem_Ioi]; linarith [hu.2.2]
  simpleCurve k u ζ := u + ζ • EuclideanSpace.single k 1
  simpleCurve_mem_domain k u hu ζ hζ := by
    fin_cases k
    · refine ⟨by simp; linarith [hζ.1], by simp; linarith [hζ.2], by simpa using hu.2.2⟩
    · refine ⟨by simpa using hu.1, by simpa using hu.2.1, by simp; linarith [mem_Ioi.mp hζ]⟩
  simpleCurve_zero _ _ _ := by simp
  hasDerivAt_simpleCurve k u _ ζ _ := by
    have hd := ((hasDerivAt_id ζ).smul_const (EuclideanSpace.single k (1 : ℝ))).const_add u
    rwa [one_smul] at hd
  simpleCurve_add _ _ _ _ _ _ _ _ := by rw [add_smul, add_assoc]
  elemDomain k u := match k with | 0 => Ioo (-u 0) (3 - u 0) | 1 => Ioi (-u 1)
  isOpen_elemDomain k _ _ := by fin_cases k <;> [exact isOpen_Ioo; exact isOpen_Ioi]
  ordConnected_elemDomain k _ _ := by
    fin_cases k <;> [exact ordConnected_Ioo; exact ordConnected_Ioi]
  zero_mem_elemDomain k u hu := by
    fin_cases k
    · exact ⟨by linarith [hu.1], by linarith [hu.2.1]⟩
    · rw [mem_Ioi]; linarith [hu.2.2]
  nonneg_simpleDomain_subset_elemDomain k _ _ _ h := h.1
  elemCurve k u ζ := u + ζ • EuclideanSpace.single k 1
  shockSpeed k u ζ := match k with | 0 => u 0 + ζ / 2 | 1 => 3 + u 1 + ζ / 2
  elemCurve_mem_domain k u hu ζ hζ := by
    fin_cases k
    · refine ⟨by simp; linarith [hζ.1], by simp; linarith [hζ.2], by simpa using hu.2.2⟩
    · refine ⟨by simpa using hu.1, by simpa using hu.2.1, by simp; linarith [mem_Ioi.mp hζ]⟩
  elemCurve_zero _ _ _ := by simp
  contDiffOn_elemCurve _ _ _ := (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn
  hasDerivAt_elemCurve_zero k u _ := by
    have hd := ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single k (1 : ℝ))).const_add u
    rwa [one_smul] at hd
  elemCurve_eq_simpleCurve_of_nonneg _ _ _ _ _ _ _ := rfl
  elemCurve_eq_simpleCurve_of_linearlyDegenerate k hld :=
    False.elim (burgers2Law.not_isGenuinelyNonlinear_and_isLinearlyDegenerate
      ⟨mkVec2 1 1, by dsimp [burgers2Law, burgers2Domain]; norm_num⟩
      k ⟨isGenuinelyNonlinear_burgers2Law k, hld⟩)
  isLaxShock_elemCurve_of_neg k _ u hu ζ hζ hneg := by
    fin_cases k
    · refine ⟨⟨hu, ⟨by simp; linarith [hζ.1], by simp; linarith [hζ.2], by simpa using hu.2.2⟩,
          ext_vec2 (by simp [burgers2Law]; ring) (by simp [burgers2Law])⟩,
        by dsimp [burgers2Law]; simp; linarith, by dsimp [burgers2Law]; linarith,
        fun j hj ↦ by fin_cases j <;> simp at hj,
        fun j hj ↦ by
          have : j = 1 := by fin_cases j <;> simp at hj ⊢
          subst this; dsimp [burgers2Law]; simp; linarith [hu.2.1, hu.2.2]⟩
    · refine ⟨⟨hu, ⟨by simpa using hu.1, by simpa using hu.2.1,
          by simp; linarith [mem_Ioi.mp hζ]⟩,
          ext_vec2 (by simp [burgers2Law]) (by simp [burgers2Law]; ring)⟩,
        by dsimp [burgers2Law]; simp; linarith, by dsimp [burgers2Law]; linarith,
        fun j hj ↦ by
          have : j = 0 := by fin_cases j <;> simp at hj ⊢
          subst this; dsimp [burgers2Law]; simp; linarith [hu.2.1, mem_Ioi.mp hζ],
        fun j hj ↦ by fin_cases j <;> simp at hj⟩

@[simp] theorem mem_burgers2Domain_iff (u : EuclideanSpace ℝ (Fin 2)) :
    u ∈ burgers2Domain ↔ 0 < u 0 ∧ u 0 < 3 ∧ 0 < u 1 := by
  rw [burgers2Domain]; rfl

@[simp] theorem burgers2Law_domain : burgers2Law.domain = burgers2Domain := by
  rw [burgers2Law]

@[simp] theorem burgers2Law_eigenval_zero (u : EuclideanSpace ℝ (Fin 2)) :
    burgers2Law.eigenval 0 u = u 0 := by
  rw [burgers2Law]

@[simp] theorem burgers2Law_eigenval_one (u : EuclideanSpace ℝ (Fin 2)) :
    burgers2Law.eigenval 1 u = 3 + u 1 := by
  rw [burgers2Law]

@[simp] theorem burgers2WaveFamily_simpleDomain_zero (u : EuclideanSpace ℝ (Fin 2)) :
    burgers2WaveFamily.simpleDomain 0 u = Ioo (-u 0) (3 - u 0) := by
  rw [burgers2WaveFamily]

@[simp] theorem burgers2WaveFamily_simpleDomain_one (u : EuclideanSpace ℝ (Fin 2)) :
    burgers2WaveFamily.simpleDomain 1 u = Ioi (-u 1) := by
  rw [burgers2WaveFamily]

@[simp] theorem burgers2WaveFamily_simpleCurve (k : Fin 2)
    (u : EuclideanSpace ℝ (Fin 2)) (ζ : ℝ) :
    burgers2WaveFamily.simpleCurve k u ζ = u + ζ • EuclideanSpace.single k 1 := by
  rw [burgers2WaveFamily]

@[simp] theorem burgers2WaveFamily_elemDomain_zero (u : EuclideanSpace ℝ (Fin 2)) :
    burgers2WaveFamily.elemDomain 0 u = Ioo (-u 0) (3 - u 0) := by
  rw [burgers2WaveFamily]

@[simp] theorem burgers2WaveFamily_elemDomain_one (u : EuclideanSpace ℝ (Fin 2)) :
    burgers2WaveFamily.elemDomain 1 u = Ioi (-u 1) := by
  rw [burgers2WaveFamily]

@[simp] theorem burgers2WaveFamily_elemCurve (k : Fin 2)
    (u : EuclideanSpace ℝ (Fin 2)) (ζ : ℝ) :
    burgers2WaveFamily.elemCurve k u ζ = u + ζ • EuclideanSpace.single k 1 := by
  rw [burgers2WaveFamily]

/-- `burgers2WaveFamily` admits a unique global gRP solution on `burgers2Domain`. -/
theorem isGloballyUniquelySolvableGRP_burgers2WaveFamily :
    IsGloballyUniquelySolvableGRP burgers2WaveFamily := by
  intro uL huL uR huR w _
  have hbr (k : Fin 2) (u : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
      grpBranch burgers2WaveFamily w k u z = u + z • EuclideanSpace.single k 1 := by
    by_cases hw : w k = 0 <;> simp [grpBranch_def, hw, burgers2WaveFamily]
  have hchain (ζ : Fin 2 → ℝ) :
      grpChain burgers2WaveFamily w uL ζ (Fin.last 2) = mkVec2 (uL 0 + ζ 0) (uL 1 + ζ 1) := by
    rw [show Fin.last 2 = (1 : Fin 2).succ from rfl, grpChain_succ, hbr,
      show (1 : Fin 2).castSucc = (0 : Fin 2).succ from rfl, grpChain_succ,
      show (0 : Fin 2).castSucc = 0 from rfl, grpChain_zero, hbr]
    refine ext_vec2 ?_ ?_ <;> simp
  refine ⟨![uR 0 - uL 0, uR 1 - uL 1], ⟨huL, fun k ↦ ?_, ?_⟩, fun ζ hsol ↦ ?_⟩
  · fin_cases k
    · change ![uR 0 - uL 0, uR 1 - uL 1] 0 ∈
        grpBranchDomain burgers2WaveFamily w 0
          (grpChain burgers2WaveFamily w uL _ (0 : Fin 2).castSucc)
      have hc0 : grpChain burgers2WaveFamily w uL ![uR 0 - uL 0, uR 1 - uL 1]
          (0 : Fin 2).castSucc = uL := grpChain_zero _ _ _ _
      rw [grpBranchDomain_def, hc0]
      by_cases hw : w 0 = 0 <;>
        simp only [hw, ↓reduceIte, burgers2WaveFamily, mem_Ioo, Matrix.cons_val_zero] <;>
        exact ⟨by linarith [huR.1], by linarith [huR.2.1]⟩
    · change ![uR 0 - uL 0, uR 1 - uL 1] 1 ∈
        grpBranchDomain burgers2WaveFamily w 1
          (grpChain burgers2WaveFamily w uL _ (1 : Fin 2).castSucc)
      have hc1 : grpChain burgers2WaveFamily w uL ![uR 0 - uL 0, uR 1 - uL 1]
          (1 : Fin 2).castSucc = mkVec2 (uR 0) (uL 1) := by
        change grpChain burgers2WaveFamily w uL ![uR 0 - uL 0, uR 1 - uL 1] (0 : Fin 2).succ = _
        rw [grpChain_succ, show (0 : Fin 2).castSucc = 0 from rfl, grpChain_zero, hbr]
        refine ext_vec2 ?_ ?_ <;> simp
      rw [grpBranchDomain_def, hc1]
      by_cases hw : w 1 = 0 <;>
        simp only [hw, ↓reduceIte, burgers2WaveFamily, mem_Ioi, Matrix.cons_val_one,
          Matrix.cons_val_zero, mkVec2_one] <;>
        linarith [huR.2.2]
  · rw [hchain]; refine ext_vec2 ?_ ?_ <;> simp
  · have hlast := hchain ζ; rw [hsol.2.2] at hlast
    ext k; fin_cases k <;> dsimp
    · have h0 := congr_fun (congr_arg WithLp.ofLp hlast) 0; simp at h0; linarith
    · have h1 := congr_fun (congr_arg WithLp.ofLp hlast) 1; simp at h1; linarith

/-- **Initialization $BV$-difference counterexample** (`lem:init`, `\eqref{u0h}`): on `burgers2Law`
with smooth data $u_0(y) = (1 + y, 1 + y) \in BV([0, 1])$, **every** finite partition
$0 = x_0 < \dots < x_m = 1$ and positive GNL widths $w_{j,0}, w_{j,1} > 0$ produces an interpolant
$\hat u^0$ satisfying $\sqrt{2} \le \|u_0 - \hat u^0\|_{BV([0,1])}$. -/
theorem init_bv_difference_counterexample :
    burgers2Law.HasPureFieldTypes ∧ burgers2Law.HasExtendedLax ∧
    (∀ k : Fin 2, burgers2Law.IsGenuinelyNonlinear k) ∧
    IsGloballyUniquelySolvableGRP burgers2WaveFamily ∧
    let u₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun y ↦
      (1 + y) • EuclideanSpace.single (0 : Fin 2) 1 +
      (1 + y) • EuclideanSpace.single (1 : Fin 2) 1
    BoundedVariationOn u₀ (Icc 0 1) ∧
    ∀ {m : ℕ} (_ : 1 ≤ m) (x : Fin (m + 1) → ℝ),
      StrictMono x → x 0 = 0 → x (Fin.last m) = 1 →
      ∀ (w : Fin m → Fin 2 → ℝ), (∀ j k, 0 < w j k) →
      (∀ j, w j 0 + w j 1 < x j.succ - x j.castSucc) →
      ∀ (shift : Fin m → ℝ), (∀ j, shift j ∈ Icc (x j.castSucc) (x j.succ - w j 0 - w j 1)) →
      ∀ (ζ : Fin m → Fin 2 → ℝ),
      (∀ j, IsGRPSolution burgers2WaveFamily
        (Function.rightLim u₀ (x j.castSucc)) (Function.leftLim u₀ (x j.succ)) (w j) (ζ j)) →
      ENNReal.ofReal (Real.sqrt 2) ≤
        eVariationOn (fun y ↦ u₀ y - initPiecewiseCont burgers2WaveFamily u₀ x w shift ζ y)
          (Icc 0 1) := by
  refine ⟨hasPureFieldTypes_burgers2Law, hasExtendedLax_burgers2Law,
    isGenuinelyNonlinear_burgers2Law, isGloballyUniquelySolvableGRP_burgers2WaveFamily, ?_, ?_⟩
  · have hlip : LipschitzWith (Real.sqrt 2).toNNReal (fun y : ℝ ↦ mkVec2 (1 + y) (1 + y)) :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by
        rw [dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg 2), Real.dist_eq,
          EuclideanSpace.norm_eq]
        simp only [PiLp.sub_apply, mkVec2_zero, mkVec2_one, Fin.sum_univ_two, Real.norm_eq_abs,
          sq_abs, show 1 + a - (1 + b) = a - b by ring, ← two_mul,
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq_eq_abs]
        exact le_rfl
    exact hlip.comp_boundedVariationOn (BoundedVariationOn.id_Icc 0 1)
  · intro m hm x hx hx0 hx1 w hw_pos hw_sum shift hshift ζ hsol
    let u₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun y ↦ mkVec2 (1 + y) (1 + y)
    let uHat := initPiecewiseCont burgers2WaveFamily u₀ x w shift ζ
    have hu_cont : Continuous u₀ :=
      ((continuous_const.add continuous_id).smul continuous_const).add
        ((continuous_const.add continuous_id).smul continuous_const)
    have hrlim : ∀ z, Function.rightLim u₀ z = u₀ z := fun z ↦
      rightLim_eq_of_tendsto (hu_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have hllim : ∀ z, Function.leftLim u₀ z = u₀ z := fun z ↦
      leftLim_eq_of_tendsto (hu_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have hbr (j : Fin m) (k : Fin 2) (u : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
        grpBranch burgers2WaveFamily (w j) k u z = u + z • EuclideanSpace.single k 1 := by
      simp [grpBranch_def, (hw_pos j k).ne', burgers2WaveFamily]
    have hζ0_eq (j : Fin m) : ζ j 0 = x j.succ - x j.castSucc := by
      have hs := (hsol j).2.2
      change grpChain burgers2WaveFamily (w j) (Function.rightLim u₀ (x j.castSucc))
        (ζ j) (Fin.last 2) = Function.leftLim u₀ (x j.succ) at hs
      rw [hrlim, hllim, show Fin.last 2 = (1 : Fin 2).succ from rfl, grpChain_succ, hbr,
        show (1 : Fin 2).castSucc = (0 : Fin 2).succ from rfl, grpChain_succ,
        show (0 : Fin 2).castSucc = 0 from rfl, grpChain_zero, hbr] at hs
      have h0 := congr_fun (congr_arg WithLp.ofLp hs) 0
      simp [u₀] at h0
      linarith
    have hchain1 (j : Fin m) :
        grpChain burgers2WaveFamily (w j) (u₀ (x j.castSucc)) (ζ j) 1 =
          mkVec2 (1 + x j.succ) (1 + x j.castSucc) := by
      rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, grpChain_succ,
        show (0 : Fin 2).castSucc = 0 from rfl, grpChain_zero, hbr, hζ0_eq]
      refine ext_vec2 ?_ ?_ <;> simp [u₀]
    let a : Fin m → ℝ := fun j ↦ shift j + w j 0
    have ha_mem (j : Fin m) : a j ∈ Ioo (x j.castSucc) (x j.succ) :=
      ⟨by linarith [(hshift j).1, hw_pos j 0], by linarith [(hshift j).2, hw_pos j 1]⟩
    have huHat_a (j : Fin m) : uHat (a j) = mkVec2 (1 + x j.succ) (1 + x j.castSucc) := by
      rw [show uHat (a j) = _ from
        initPiecewiseCont_on_Ioo burgers2WaveFamily u₀ hx w shift ζ (ha_mem j),
        hrlim, grpInitial_def]
      dsimp only
      have hc1 : grpCumWidth (w j) 1 = w j 0 := by simp [grpCumWidth_def]
      have ha0 : a j - shift j - grpCumWidth (w j) 0 = w j 0 := by simp [a, grpCumWidth_def]
      have ha1 : a j - shift j - grpCumWidth (w j) 1 = 0 := by simp [a, hc1]
      rw [Fin.sum_univ_two, ha0, ha1,
        ite_eq_right_iff.mpr (by intro h; exact absurd h (hw_pos j 0).ne'),
        ite_eq_right_iff.mpr (by intro h; exact absurd h (hw_pos j 1).ne'),
        show (0 : Fin 2).castSucc = 0 from rfl, show (1 : Fin 2).castSucc = 1 from rfl,
        grpChain_zero, hchain1 j]
      have hζ0_ne : ζ j 0 ≠ 0 := by rw [hζ0_eq]; exact sub_ne_zero.mpr (hx j.castSucc_lt_succ).ne'
      have heq1 : burgers2WaveFamily.simpleCurve 0 (u₀ (x j.castSucc)) (ζ j 0) =
          mkVec2 (1 + x j.succ) (1 + x j.castSucc) := by
        have hch := hchain1 j
        rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, grpChain_succ,
          show (0 : Fin 2).castSucc = 0 from rfl, grpChain_zero, hbr] at hch
        exact hch
      simpa [centeredWaveInitial_def, hζ0_ne, not_le.mpr (hw_pos j 0)] using heq1
    let d : ℝ → EuclideanSpace ℝ (Fin 2) := fun y ↦ u₀ y - uHat y
    have hd_x (i : Fin (m + 1)) : d (x i) = 0 := by
      simp [d, uHat, initPiecewiseCont_at_partition burgers2WaveFamily u₀ hx]
    have hd_a (j : Fin m) : Real.sqrt 2 * (x j.succ - x j.castSucc) ≤ 2 * ‖d (a j)‖ := by
      have hd_eq : d (a j) = mkVec2 (a j - x j.succ) (a j - x j.castSucc) := by
        refine ext_vec2 ?_ ?_ <;> simp [d, u₀, huHat_a j]
      rw [hd_eq, EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two, mkVec2_zero, mkVec2_one, Real.norm_eq_abs, sq_abs]
      have hsq : (x j.succ - x j.castSucc) ^ 2 ≤
          2 * ((a j - x j.succ) ^ 2 + (a j - x j.castSucc) ^ 2) := by
        nlinarith [sq_nonneg ((a j - x j.castSucc) - (x j.succ - a j))]
      have hle_sqrt : x j.succ - x j.castSucc ≤
          Real.sqrt 2 * Real.sqrt ((a j - x j.succ) ^ 2 + (a j - x j.castSucc) ^ 2) := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.le_sqrt_of_sq_le hsq
      have hmul := mul_le_mul_of_nonneg_left hle_sqrt (Real.sqrt_nonneg 2)
      rw [← mul_assoc, Real.mul_self_sqrt (by norm_num)] at hmul
      linarith
    have hvar_j (j : Fin m) :
        ENNReal.ofReal (2 * ‖d (a j)‖) ≤ eVariationOn d (Icc (x j.castSucc) (x j.succ)) := by
      have h1 : ‖d (a j)‖ₑ ≤ eVariationOn d (Icc (x j.castSucc) (a j)) := by
        rw [← sub_zero (d (a j)), ← hd_x j.castSucc, ← eDist_eq_eNorm_sub]
        exact eVariationOn.edist_le d ⟨(ha_mem j).1.le, le_rfl⟩ ⟨le_rfl, (ha_mem j).1.le⟩
      have h2 : ‖d (a j)‖ₑ ≤ eVariationOn d (Icc (a j) (x j.succ)) := by
        rw [← sub_zero (d (a j)), ← hd_x j.succ, ← eDist_eq_eNorm_sub]
        exact eVariationOn.edist_le d ⟨le_rfl, (ha_mem j).2.le⟩ ⟨(ha_mem j).2.le, le_rfl⟩
      have hadd := eVariationOn.Icc_add_Icc d (s := Icc (x j.castSucc) (x j.succ))
        (ha_mem j).1.le (ha_mem j).2.le ⟨(ha_mem j).1.le, (ha_mem j).2.le⟩
      rw [inter_eq_right.mpr (Icc_subset_Icc le_rfl (ha_mem j).2.le),
        inter_eq_right.mpr (Icc_subset_Icc (ha_mem j).1.le le_rfl), inter_self] at hadd
      rw [two_mul, ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ← hadd]
      exact add_le_add h1 h2
    have hsum_var : ∑ j : Fin m, eVariationOn d (Icc (x j.castSucc) (x j.succ)) ≤
        eVariationOn d (Icc 0 1) :=
      sum_eVariationOn_Icc_le d 0 1 (fun j ↦ x j.castSucc) (fun j ↦ x j.succ)
        (fun j ↦ ⟨hx0 ▸ hx.monotone (Fin.zero_le _), hx j.castSucc_lt_succ,
          hx1 ▸ hx.monotone (Fin.le_last _)⟩)
        fun i j hij ↦ hx.monotone (Fin.succ_le_castSucc_iff.mpr hij)
    have htel : ∑ j : Fin m, (x j.succ - x j.castSucc) = 1 := by
      suffices ∀ (k : ℕ) (f : Fin (k + 1) → ℝ),
          ∑ j : Fin k, (f j.succ - f j.castSucc) = f (Fin.last k) - f 0 by
        simpa [hx0, hx1] using this m x
      intro k; induction k with
      | zero => intro f; simp
      | succ k ih =>
        intro f; have h := ih (fun i ↦ f i.castSucc)
        simp_rw [show ∀ i : Fin k, i.succ.castSucc = i.castSucc.succ from fun _ ↦ rfl] at h
        rw [Fin.sum_univ_castSucc, h]; simp [Fin.last]
    have hbd : ENNReal.ofReal (Real.sqrt 2) ≤ ∑ j : Fin m, ENNReal.ofReal (2 * ‖d (a j)‖) := by
      rw [← mul_one (Real.sqrt 2), ← htel, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg
        fun j _ ↦ mul_nonneg (Real.sqrt_nonneg 2) (sub_nonneg.mpr (hx j.castSucc_lt_succ).le)]
      exact Finset.sum_le_sum fun j _ ↦ ENNReal.ofReal_le_ofReal (hd_a j)
    exact hbd.trans ((Finset.sum_le_sum fun j _ ↦ hvar_j j).trans hsum_var)

end Burgers2Counterexample

end Papers.arxiv_2411_09086
