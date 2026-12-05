module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Guillemot, Pierre Lairez,
   "Validated numerics for algebraic path tracking", arXiv:2401.17973 (v1),
   https://arxiv.org/abs/2401.17973, DOI: https://doi.org/10.1145/3666000.3669673. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17973.PathTracking
public import Papers.arxiv_2401_17973.PredictorFormulas

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Instances.Matrix
import Papers.arxiv_2401_17973.PredictorUniform

/-!
# Predictor Path Tracking (`algo:track:fast`) and Correctness (`thm:track:fast`)

Formalizes Algorithm 4 (`\label{algo:track:fast}`, `path-continuation.tex:1218-1249`) and
Theorem 6.1 (`path-continuation.tex:1262-1264`) of *Validated numerics for algebraic path
tracking* (`arXiv:2401.17973v1`), incorporating the three verified repairs for the compiled
algorithm:

1. Testing `[0, h_cand / 2]` on the halved interval after `h ← h / 2` rather than `[0, h / 2]`
   twice (`ErratumTrackHalving.lean`).
2. Clamping candidate step size `fastStepCandH = min ((5 / 4) * st.h) (1 - st.t)` so `t` lands
   exactly at `1` without overshooting (`ErratumTrackClamping.lean`).
3. Recertifying the rounded predictor midpoint `fastStepMid` against `evalVecBoxTM` width
   `≤ (1 / 8) * out.s` and `algoM ... (7 / 8) = true` at `st.t + b` (`ErratumTrackMidpoint.lean`).

## Main declarations

- `TrackFastState`, `trackFastInitState`: state structure and initialization (`t = 0`, `h = 1/2`).
- `fastStepRefineOut`, `fastStepVel`, `fastStepCandH`, `fastStepPredTM`, `fastStepKTM`,
  `fastStepMid`, `fastStepAccepts`: components of one Algorithm 4 step.
- `trackFastStep`, `trackFastIter`, `algoTrackFastTerminates`, `trackFastStopStep`,
  `trackFastOutput`: repaired Algorithm 4 transition, iteration, and output.
- `lem_track_fast`, `thm_track_fast`: continuation invariant and Theorem 6.1 (termination iff
  `1 ∈ maximalInterval`, returning a `(7/8)`-Moore box for `F₁` with associated zero `Z₁`).
- `trackFastStep_rep`, `trackFastIter_rep`: representability preservation over `F`.

## Formalization Notes

See `ErratumTrackHalving.lean` (`erratum_algo_track_fast_line1238`),
`ErratumTrackClamping.lean` (`erratum_algo_track_fast_lines1242_1243`), and
`ErratumTrackMidpoint.lean` (`erratum_algo_track_fast_line1243`).
-/

public section

open Filter Metric NumericalAnalysis Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2401_17973

noncomputable section

section StateAndStep

private lemma polyJac_specializeParam_eq' {n : ℕ} (F_circ : ArithCircuit (n + 1) n)
    (t : ℝ) (z : Fin n → ℂ) :
    TauCeti.jacobiMatrixAt (F_circ.specializeParam (t : ℂ)).toMvPolynomial z =
      polyJac F_circ.toMvPolynomial t z := by
  ext i j; rw [ArithCircuit.jacobiMatrixAt_specializeParam, polyJac_circuit_eq]

private lemma mooreBox_param_spec' {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {t r : ℝ}
    {x : Fin n → ℂ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsMooreBox (polyMap F_circ.toMvPolynomial t) (polyJac F_circ.toMvPolynomial t)
      (7 / 8) x r A) :
    IsMooreBox (F_circ.specializeParam (t : ℂ)).eval
      (fun z ↦ TauCeti.jacobiMatrixAt (F_circ.specializeParam (t : ℂ)).toMvPolynomial z)
      (7 / 8) x r A := by
  have heq1 : (F_circ.specializeParam (t : ℂ)).eval = polyMap F_circ.toMvPolynomial t := by
    ext z i; rw [ArithCircuit.eval_specializeParam, polyMap_circuit_eq]
  rwa [heq1, funext (polyJac_specializeParam_eq' F_circ t)]

private lemma isMooreBox_mono_rho {n : ℕ} {f : (Fin n → ℂ) → Fin n → ℂ}
    {df : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ} {ρ₁ ρ₂ : ℝ} {x : Fin n → ℂ} {r : ℝ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ < 1) (hle : ρ₁ ≤ ρ₂)
    (hm : IsMooreBox f df ρ₁ x r A) : IsMooreBox f df ρ₂ x r A :=
  ⟨hρ₁.trans_le hle, hρ₂, hm.2.2.1, fun u v hu hv ↦ (hm.2.2.2 u v hu hv).trans hle⟩

private lemma pos_eighth' : (0 : ℝ) < 1 / 8 := by norm_num
private lemma eighth_lt_one' : (1 / 8 : ℝ) < 1 := by norm_num

/-- Working state of repaired Algorithm 4 (`\label{algo:track:fast}`,
`path-continuation.tex:1227-1245`). Bundles current `(t, h, x, r, A, u)` together with the
last certified continuation interval `T` (ending at `t`) along the linear predictor segment
`τ ↦ xBase + ((τ - T.lo : ℝ) : ℂ) • vBase` and proximity `‖x - x_pred(t)‖ ≤ (1/8) * r`. -/
structure TrackFastState {n : ℕ} (F_circ : ArithCircuit (n + 1) n) where
  /-- Current parameter value `t ∈ ℝ`. -/ t : ℝ
  /-- Current step size `h > 0`. -/ h : ℝ
  /-- Current Moore box center `x ∈ ℂ^n`. -/ x : Fin n → ℂ
  /-- Current Moore box radius `r > 0`. -/ r : ℝ
  /-- Current approximate inverse Jacobian `A ∈ ℂ^{n×n}`. -/ A : Matrix (Fin n) (Fin n) ℂ
  /-- Current working unit roundoff `u ∈ (0, 1)`. -/ u : ℝ
  /-- Certified parameter interval `T` ending at `t`. -/ T : RealInterval
  /-- Base point `xBase` of the linear predictor on `T`. -/ xBase : Fin n → ℂ
  /-- Velocity vector `vBase` of the linear predictor on `T`. -/ vBase : Fin n → ℂ
  /-- Step-size positivity `0 < h`. -/ hh_pos : 0 < h
  /-- Radius positivity `0 < r`. -/ hr_pos : 0 < r
  /-- Unit roundoff positivity `0 < u`. -/ hu_pos : 0 < u
  /-- Unit roundoff upper bound `u < 1`. -/ hu_lt_one : u < 1
  /-- Current parameter `t` belongs to `T`. -/ ht_mem : T.mem t
  /-- Upper endpoint of `T` equals `t`. -/ hT_hi : T.hi = t
  /-- `(x, r, A)` is a `(7/8)`-Moore box for `F_t`. -/
  hm_t : IsMooreBox (polyMap F_circ.toMvPolynomial t) (polyJac F_circ.toMvPolynomial t)
    (7 / 8) x r A
  /-- Along `T`, `(xBase + (τ - T.lo) • vBase, r, A)` is a `(7/8)`-Moore box for `F_τ`. -/
  hm_T : ∀ τ : ℝ, T.mem τ → IsMooreBox (polyMap F_circ.toMvPolynomial τ)
    (polyJac F_circ.toMvPolynomial τ) (7 / 8)
    (xBase + ((τ - T.lo : ℝ) : ℂ) • vBase) r A
  /-- Rounded endpoint `x` stays within `(1 / 8) * r` of the predictor endpoint on `T`. -/
  hx_end_le : realInfNorm (x - (xBase + ((t - T.lo : ℝ) : ℂ) • vBase)) ≤ (1 / 8) * r

/-- Initial state of `algo:track:fast` (`t = 0`, `h = 1 / 2`, `T = [0, 0]`,
`path-continuation.tex:1227`). -/
def trackFastInitState {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {x₀} {r₀} {A₀}
    (hm₀ : IsMooreBox (polyMap F_circ.toMvPolynomial 0) (polyJac F_circ.toMvPolynomial 0)
      (7 / 8) x₀ r₀ A₀) (u₀ : ℝ) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) : TrackFastState F_circ where
  t := 0; h := 1 / 2; x := x₀; r := r₀; A := A₀; u := u₀; T := RealInterval.singleton 0
  xBase := x₀; vBase := 0
  hh_pos := by norm_num
  hr_pos := hm₀.2.2.1; hu_pos := hu₀0; hu_lt_one := hu₀1
  ht_mem := (RealInterval.mem_singleton 0 0).mpr rfl; hT_hi := rfl
  hm_t := hm₀
  hm_T := fun _ hτ ↦ by
    rw [(RealInterval.mem_singleton 0 _).mp hτ]
    simpa using hm₀
  hx_end_le := by
    simp only [RealInterval.singleton_lo, sub_self, Complex.ofReal_zero, zero_smul, add_zero,
      realInfNorm_zero]
    exact mul_nonneg (by norm_num) hm₀.2.2.1.le

/-- Initial parameter `t` of `trackFastInitState`. -/
@[simp] theorem trackFastInitState_t {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {x₀} {r₀} {A₀}
    (hm₀ : IsMooreBox (polyMap F_circ.toMvPolynomial 0) (polyJac F_circ.toMvPolynomial 0)
      (7 / 8) x₀ r₀ A₀) (u₀ : ℝ) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    (trackFastInitState F_circ hm₀ u₀ hu₀0 hu₀1).t = 0 := by dsimp only [trackFastInitState]

/-- Initial step size `h` of `trackFastInitState` (`1 / 2`). -/
@[simp] theorem trackFastInitState_h {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {x₀} {r₀} {A₀}
    (hm₀ : IsMooreBox (polyMap F_circ.toMvPolynomial 0) (polyJac F_circ.toMvPolynomial 0)
      (7 / 8) x₀ r₀ A₀) (u₀ : ℝ) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    (trackFastInitState F_circ hm₀ u₀ hu₀0 hu₀1).h = 1 / 2 := by dsimp only [trackFastInitState]

/-- Initial center `x` of `trackFastInitState`. -/
@[simp] theorem trackFastInitState_x {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {x₀} {r₀} {A₀}
    (hm₀ : IsMooreBox (polyMap F_circ.toMvPolynomial 0) (polyJac F_circ.toMvPolynomial 0)
      (7 / 8) x₀ r₀ A₀) (u₀ : ℝ) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    (trackFastInitState F_circ hm₀ u₀ hu₀0 hu₀1).x = x₀ := by dsimp only [trackFastInitState]

/-- Initial radius `r` of `trackFastInitState`. -/
@[simp] theorem trackFastInitState_r {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {x₀} {r₀} {A₀}
    (hm₀ : IsMooreBox (polyMap F_circ.toMvPolynomial 0) (polyJac F_circ.toMvPolynomial 0)
      (7 / 8) x₀ r₀ A₀) (u₀ : ℝ) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    (trackFastInitState F_circ hm₀ u₀ hu₀0 hu₀1).r = r₀ := by dsimp only [trackFastInitState]

/-- Initial preconditioner `A` of `trackFastInitState`. -/
@[simp] theorem trackFastInitState_A {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {x₀} {r₀} {A₀}
    (hm₀ : IsMooreBox (polyMap F_circ.toMvPolynomial 0) (polyJac F_circ.toMvPolynomial 0)
      (7 / 8) x₀ r₀ A₀) (u₀ : ℝ) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    (trackFastInitState F_circ hm₀ u₀ hu₀0 hu₀1).A = A₀ := by dsimp only [trackFastInitState]

/-- Initial working roundoff `u` of `trackFastInitState`. -/
@[simp] theorem trackFastInitState_u {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {x₀} {r₀} {A₀}
    (hm₀ : IsMooreBox (polyMap F_circ.toMvPolynomial 0) (polyJac F_circ.toMvPolynomial 0)
      (7 / 8) x₀ r₀ A₀) (u₀ : ℝ) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    (trackFastInitState F_circ hm₀ u₀ hu₀0 hu₀1).u = u₀ := by dsimp only [trackFastInitState]

/-- Initial parameter interval `T` of `trackFastInitState`. -/
@[simp] theorem trackFastInitState_T {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {x₀} {r₀} {A₀}
    (hm₀ : IsMooreBox (polyMap F_circ.toMvPolynomial 0) (polyJac F_circ.toMvPolynomial 0)
      (7 / 8) x₀ r₀ A₀) (u₀ : ℝ) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    (trackFastInitState F_circ hm₀ u₀ hu₀0 hu₀1).T = RealInterval.singleton 0 := by
  dsimp only [trackFastInitState]

/-- Initial predictor base `xBase` of `trackFastInitState`. -/
@[simp] theorem trackFastInitState_xBase {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {x₀} {r₀} {A₀}
    (hm₀ : IsMooreBox (polyMap F_circ.toMvPolynomial 0) (polyJac F_circ.toMvPolynomial 0)
      (7 / 8) x₀ r₀ A₀) (u₀ : ℝ) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    (trackFastInitState F_circ hm₀ u₀ hu₀0 hu₀1).xBase = x₀ := by dsimp only [trackFastInitState]

/-- Initial predictor velocity `vBase` of `trackFastInitState`. -/
@[simp] theorem trackFastInitState_vBase {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {x₀} {r₀} {A₀}
    (hm₀ : IsMooreBox (polyMap F_circ.toMvPolynomial 0) (polyJac F_circ.toMvPolynomial 0)
      (7 / 8) x₀ r₀ A₀) (u₀ : ℝ) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    (trackFastInitState F_circ hm₀ u₀ hu₀0 hu₀1).vBase = 0 := by dsimp only [trackFastInitState]

/-- Refined `(1/8)`-Moore box output in Line 1229 of Algorithm 4. -/
def fastStepRefineOut {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (st : TrackFastState F_circ) : RefineOutput n :=
  refineBox (F_circ.specializeParam (st.t : ℂ)) mInt (mooreBox_param_spec' F_circ st.hm_t)
    pos_eighth' eighth_lt_one' st.hu_pos st.hu_lt_one

/-- Refined box `out` passes `algoM` at `st.t` with contraction `1 / 8`. -/
theorem fastStepRefineOut_algoM {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (st : TrackFastState F_circ) :
    let out := fastStepRefineOut F_circ mInt st
    algoM mInt out.u out.hu_pos out.hu_lt_one
      ((F_circ.specializeParam (st.t : ℂ)).evalBox mInt out.u out.hu_pos out.hu_lt_one)
      ((F_circ.specializeParam (st.t : ℂ)).evalJacBox mInt out.u out.hu_pos out.hu_lt_one)
      out.y out.s out.U (1 / 8) = true :=
  refineBox_algoM (F_circ.specializeParam (st.t : ℂ)) mInt (mooreBox_param_spec' F_circ st.hm_t)
    pos_eighth' eighth_lt_one' st.hu_pos st.hu_lt_one

/-- Interval-computed tangent velocity `v = mid(-out.U · □Ḟ_t(out.y))` in Line 1231 of
Algorithm 4. -/
def fastStepVel {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (out : RefineOutput n) (t : ℝ) : Fin n → ℂ :=
  tangentVel F_circ mInt out.u out.hu_pos out.hu_lt_one t out.y out.U

/-- Endpoint-clamped candidate step size `min ((5 / 4) * st.h) (1 - st.t)`
(`ErratumTrackClamping.lean`). -/
def fastStepCandH {n : ℕ} {F_circ : ArithCircuit (n + 1) n} (st : TrackFastState F_circ) : ℝ :=
  min ((5 / 4 : ℝ) * st.h) (1 - st.t)

/-- Positivity of `fastStepCandH st` whenever `st.t < 1`. -/
theorem fastStepCandH_pos {n : ℕ} {F_circ : ArithCircuit (n + 1) n} {st : TrackFastState F_circ}
    (hlt : st.t < 1) : 0 < fastStepCandH st :=
  lt_min (mul_pos (by norm_num) st.hh_pos) (sub_pos.mpr hlt)

/-- Order-2 Taylor model encoding the tangent predictor `out.y + v · η` (`Line 1232`). -/
@[expose] def fastStepPredTM {n : ℕ} (y v : Fin n → ℂ) : Fin n → TaylorModel 2 :=
  polyPredictorTM (linearPredictorCoeffs 2 y v)

/-- Order-2 predictor Taylor model `K` computed on `[0, h_cand]` (`Line 1234`). -/
def fastStepKTM {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (out : RefineOutput n) (t : ℝ) (v : Fin n → ℂ)
    (h_cand : ℝ) (hh_cand : 0 ≤ h_cand) : Fin n → TaylorModel 2 :=
  predictorKTM F_circ mInt out.u out.hu_pos out.hu_lt_one (zeroToInterval h_cand hh_cand)
    t out.s out.U (fastStepPredTM out.y v)

/-- Rounded midpoint `mid(X([b, b]))` at step `b` (`Line 1243`). -/
def fastStepMid {n : ℕ} {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (out : RefineOutput n)
    (v : Fin n → ℂ) (b : ℝ) : Fin n → ℂ :=
  mInt.boxVecMid out.u out.hu_pos out.hu_lt_one
    (evalVecBoxTM mInt out.u out.hu_pos out.hu_lt_one (fastStepPredTM out.y v)
      (RealInterval.singleton b))

/-- Combined acceptance test at sub-step `b ∈ [0, h_cand]`: checks Taylor-model Moore bound on
`[0, b]`, predictor evaluation width `≤ (1/8) * out.s` at `b`, and recertified `algoM` at the
rounded midpoint `fastStepMid mInt out v b` (`ErratumTrackMidpoint.lean`). -/
def fastStepAccepts {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (t : ℝ) (out : RefineOutput n) (v : Fin n → ℂ)
    (h_cand : ℝ) (hh_cand : 0 ≤ h_cand) (b : ℝ) (hb0 : 0 ≤ b) : Bool := by
  classical
  exact decide
    (vecBoxNorm (evalVecBoxTM mInt out.u out.hu_pos out.hu_lt_one
        (fastStepKTM F_circ mInt out t v h_cand hh_cand) (zeroToInterval b hb0)) ≤ 7 / 8 ∧
      vecBoxWidth (evalVecBoxTM mInt out.u out.hu_pos out.hu_lt_one
        (fastStepPredTM out.y v) (RealInterval.singleton b)) ≤ (1 / 8) * out.s ∧
      algoM mInt out.u out.hu_pos out.hu_lt_one
        (paramEvalBox F_circ mInt out.u out.hu_pos out.hu_lt_one (RealInterval.singleton (t + b)))
        (paramEvalJacBox F_circ mInt out.u out.hu_pos out.hu_lt_one
          (RealInterval.singleton (t + b)))
        (fastStepMid mInt out v b) out.s out.U (7 / 8) = true)

/-- Equivalence between `fastStepAccepts ... = true` and the three acceptance inequalities. -/
theorem fastStepAccepts_eq_true_iff {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (t : ℝ) (out : RefineOutput n) (v : Fin n → ℂ)
    (h_cand : ℝ) (hh_cand : 0 ≤ h_cand) (b : ℝ) (hb0 : 0 ≤ b) :
    fastStepAccepts F_circ mInt t out v h_cand hh_cand b hb0 = true ↔
      vecBoxNorm (evalVecBoxTM mInt out.u out.hu_pos out.hu_lt_one
          (fastStepKTM F_circ mInt out t v h_cand hh_cand) (zeroToInterval b hb0)) ≤ 7 / 8 ∧
        vecBoxWidth (evalVecBoxTM mInt out.u out.hu_pos out.hu_lt_one
          (fastStepPredTM out.y v) (RealInterval.singleton b)) ≤ (1 / 8) * out.s ∧
        algoM mInt out.u out.hu_pos out.hu_lt_one
          (paramEvalBox F_circ mInt out.u out.hu_pos out.hu_lt_one
            (RealInterval.singleton (t + b)))
          (paramEvalJacBox F_circ mInt out.u out.hu_pos out.hu_lt_one
            (RealInterval.singleton (t + b)))
          (fastStepMid mInt out v b) out.s out.U (7 / 8) = true := by
  classical
  simp [fastStepAccepts]

private def mkAcceptedTrackFastState {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (st : TrackFastState F_circ) (out : RefineOutput n)
    (v : Fin n → ℂ) (h_cand : ℝ) (hh_cand : 0 ≤ h_cand) (b : ℝ) (hb_pos : 0 < b)
    (hb_le : b ≤ h_cand) (u_next : ℝ) (hu_pos : 0 < u_next) (hu_lt : u_next < 1)
    (hacc : fastStepAccepts F_circ mInt st.t out v h_cand hh_cand b hb_pos.le = true) :
    TrackFastState F_circ :=
  let hc := (fastStepAccepts_eq_true_iff F_circ mInt st.t out v h_cand hh_cand b
    hb_pos.le).mp hacc
  let T' : RealInterval := ⟨st.t, st.t + b, by linarith⟩
  { t := st.t + b
    h := b
    x := fastStepMid mInt out v b
    r := out.s
    A := out.U
    u := u_next
    T := T'
    xBase := out.y
    vBase := v
    hh_pos := hb_pos
    hr_pos := out.hs_pos
    hu_pos := hu_pos
    hu_lt_one := hu_lt
    ht_mem := ⟨by linarith, le_rfl⟩
    hT_hi := rfl
    hm_t := lem_moore_param F_circ mInt out.hu_pos out.hu_lt_one (by norm_num) (by norm_num)
      out.hs_pos hc.2.2 (st.t + b) ((RealInterval.mem_singleton _ _).mpr rfl)
    hm_T := fun τ hτ ↦ by
      have he_mem : (zeroToInterval b hb_pos.le).mem (τ - st.t) := by
        rw [RealInterval.mem_def] at hτ ⊢; exact ⟨sub_nonneg.mpr hτ.1, sub_le_iff_le_add'.mpr hτ.2⟩
      have hm := isMooreBox_of_predictorKTM F_circ mInt out.hu_pos out.hu_lt_one hh_cand
        hb_pos.le hb_le out.hs_pos (by norm_num) (by norm_num)
        (enclosesVec_polyPredictorTM (linearPredictorCoeffs 2 out.y v)
          (zeroToInterval h_cand hh_cand))
        hc.1 (τ - st.t) he_mem
      have htau : st.t + (τ - st.t) = τ := add_sub_cancel _ _
      have hev : (F_circ.specializeParam (τ : ℂ)).eval = polyMap F_circ.toMvPolynomial τ := by
        ext z i; rw [ArithCircuit.eval_specializeParam, polyMap_circuit_eq]
      have hjac : (fun z ↦
          TauCeti.jacobiMatrixAt (F_circ.specializeParam (τ : ℂ)).toMvPolynomial z) =
          polyJac F_circ.toMvPolynomial τ := by
        ext z i j; rw [ArithCircuit.jacobiMatrixAt_specializeParam, polyJac_circuit_eq]
      rw [htau, hev, hjac, evalPolyPredictor_linearPredictorCoeffs] at hm
      exact hm
    hx_end_le := by
      have hsub : ∀ s, (RealInterval.singleton b).mem s → (zeroToInterval h_cand hh_cand).mem s :=
        fun s hs ↦ by
          obtain rfl := (RealInterval.mem_singleton b s).mp hs
          exact ⟨hb_pos.le, hb_le⟩
      have hmem1 := memVecBox_evalVecBoxTM mInt out.hu_pos out.hu_lt_one
        (enclosesVec_polyPredictorTM (linearPredictorCoeffs 2 out.y v)
          (zeroToInterval h_cand hh_cand))
        hsub ((RealInterval.mem_singleton b b).mpr rfl)
      rw [evalPolyPredictor_linearPredictorCoeffs] at hmem1
      have hmem2 := mInt.memVecBox_boxVecMid out.hu_pos out.hu_lt_one
        (evalVecBoxTM mInt out.u out.hu_pos out.hu_lt_one (fastStepPredTM out.y v)
          (RealInterval.singleton b))
      change realInfNorm (fastStepMid mInt out v b -
        (out.y + ((st.t + b - st.t : ℝ) : ℂ) • v)) ≤ (1 / 8) * out.s
      rw [add_sub_cancel_left]
      exact (realInfNorm_sub_le_vecBoxWidth hmem2 hmem1).trans hc.2.1 }

/-- One iteration of repaired Algorithm 4 (`\label{algo:track:fast}`,
`path-continuation.tex:1228-1244`): if `st.t < 1`, refines `(st.x, st.r, st.A)` at `st.t`, forms
the tangent predictor on `[0, h_cand]`, accepts `h_cand` or `h_cand / 2` (updating `u ← min u h'`
on halving), or rejects and restarts at `(st.t, h_cand / 2, out.y, out.s, out.U, u')`. When
`1 ≤ st.t`, leaves `st` unchanged. -/
def trackFastStep {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (st : TrackFastState F_circ) : TrackFastState F_circ :=
  if hlt : st.t < 1 then
    let out := fastStepRefineOut F_circ mInt st
    let v := fastStepVel F_circ mInt out st.t
    let h_cand := fastStepCandH st
    have hh_cand_pos : 0 < h_cand := fastStepCandH_pos hlt
    have hh_cand0 : 0 ≤ h_cand := hh_cand_pos.le
    if hacc1 : fastStepAccepts F_circ mInt st.t out v h_cand hh_cand0 h_cand hh_cand0 = true then
      mkAcceptedTrackFastState F_circ mInt st out v h_cand hh_cand0 h_cand hh_cand_pos le_rfl
        out.u out.hu_pos out.hu_lt_one hacc1
    else
      let h' := h_cand / 2
      have hh' : 0 < h' := half_pos hh_cand_pos
      let u' := min out.u h'
      have hu'_pos : 0 < u' := lt_min out.hu_pos hh'
      have hu'_lt : u' < 1 := (min_le_left _ _).trans_lt out.hu_lt_one
      if hacc2 : fastStepAccepts F_circ mInt st.t out v h_cand hh_cand0 h' hh'.le = true then
        mkAcceptedTrackFastState F_circ mInt st out v h_cand hh_cand0 h' hh'
          (half_le_self hh_cand0) u' hu'_pos hu'_lt hacc2
      else
        { t := st.t
          h := h'
          x := out.y
          r := out.s
          A := out.U
          u := u'
          T := RealInterval.singleton st.t
          xBase := out.y
          vBase := 0
          hh_pos := hh'
          hr_pos := out.hs_pos
          hu_pos := hu'_pos
          hu_lt_one := hu'_lt
          ht_mem := (RealInterval.mem_singleton _ _).mpr rfl
          hT_hi := rfl
          hm_t := by
            have hm := isMooreBox_mono_rho (ρ₂ := 7 / 8) pos_eighth' (by norm_num) (by norm_num)
              (refineBox_isMooreBox (F_circ.specializeParam (st.t : ℂ)) mInt
                (mooreBox_param_spec' F_circ st.hm_t) pos_eighth' eighth_lt_one'
                st.hu_pos st.hu_lt_one)
            have hev : (F_circ.specializeParam (st.t : ℂ)).eval =
                polyMap F_circ.toMvPolynomial st.t := by
              ext z i; rw [ArithCircuit.eval_specializeParam, polyMap_circuit_eq]
            have hjac : (fun z ↦
                TauCeti.jacobiMatrixAt (F_circ.specializeParam (st.t : ℂ)).toMvPolynomial z) =
                polyJac F_circ.toMvPolynomial st.t := by
              ext z i j; rw [ArithCircuit.jacobiMatrixAt_specializeParam, polyJac_circuit_eq]
            rw [hev, hjac] at hm
            exact hm
          hm_T := fun τ hτ ↦ by
            rw [(RealInterval.mem_singleton st.t τ).mp hτ]
            simp only [RealInterval.singleton_lo, sub_self, Complex.ofReal_zero, zero_smul,
              add_zero]
            have hm := isMooreBox_mono_rho (ρ₂ := 7 / 8) pos_eighth' (by norm_num) (by norm_num)
              (refineBox_isMooreBox (F_circ.specializeParam (st.t : ℂ)) mInt
                (mooreBox_param_spec' F_circ st.hm_t) pos_eighth' eighth_lt_one'
                st.hu_pos st.hu_lt_one)
            have hev : (F_circ.specializeParam (st.t : ℂ)).eval =
                polyMap F_circ.toMvPolynomial st.t := by
              ext z i; rw [ArithCircuit.eval_specializeParam, polyMap_circuit_eq]
            have hjac : (fun z ↦
                TauCeti.jacobiMatrixAt (F_circ.specializeParam (st.t : ℂ)).toMvPolynomial z) =
                polyJac F_circ.toMvPolynomial st.t := by
              ext z i j; rw [ArithCircuit.jacobiMatrixAt_specializeParam, polyJac_circuit_eq]
            rw [hev, hjac] at hm
            exact hm
          hx_end_le := by
            simp only [RealInterval.singleton_lo, sub_self, Complex.ofReal_zero, zero_smul,
              add_zero, realInfNorm_zero]
            exact mul_nonneg (by norm_num) out.hs_pos.le }
  else st

/-- When `¬ st.t < 1`, `trackFastStep` leaves `st` unchanged. -/
theorem trackFastStep_of_not_lt {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {st : TrackFastState F_circ} (hnot : ¬ st.t < 1) :
    trackFastStep F_circ mInt st = st := by
  dsimp only [trackFastStep]; rw [dite_eq_right_of_eq_false (eq_false hnot)]

/-- Whenever `st.t < 1`, `trackFastStep` keeps `t' ≤ 1`. -/
theorem trackFastStep_t_le_one {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {st : TrackFastState F_circ} (hlt : st.t < 1) :
    (trackFastStep F_circ mInt st).t ≤ 1 := by
  dsimp only [trackFastStep]; rw [dite_eq_left_of_eq_true (eq_true hlt)]
  split_ifs
  · dsimp only [mkAcceptedTrackFastState, fastStepCandH]
    linarith [min_le_right ((5 / 4 : ℝ) * st.h) (1 - st.t)]
  · dsimp only [mkAcceptedTrackFastState, fastStepCandH]
    have h0 : 0 ≤ 1 - st.t := by linarith
    have hc : min ((5 / 4 : ℝ) * st.h) (1 - st.t) ≤ 1 - st.t := min_le_right _ _
    linarith
  · exact hlt.le

/-- `trackFastStep` never decreases `t` (and when `st.t < 1`, `T'.lo = st.t`). -/
theorem trackFastStep_T_lo {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {st : TrackFastState F_circ} (hlt : st.t < 1) :
    (trackFastStep F_circ mInt st).T.lo = st.t := by
  dsimp only [trackFastStep]; rw [dite_eq_left_of_eq_true (eq_true hlt)]; split_ifs <;> rfl

/-- When `st.t < 1`, `xBase` after `trackFastStep` equals `(fastStepRefineOut F_circ mInt st).y`. -/
theorem trackFastStep_xBase {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {st : TrackFastState F_circ} (hlt : st.t < 1) :
    (trackFastStep F_circ mInt st).xBase = (fastStepRefineOut F_circ mInt st).y := by
  dsimp only [trackFastStep]; rw [dite_eq_left_of_eq_true (eq_true hlt)]; split_ifs <;> rfl

/-- When `st.t < 1`, `r` after `trackFastStep` equals `(fastStepRefineOut F_circ mInt st).s`. -/
theorem trackFastStep_r {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {st : TrackFastState F_circ} (hlt : st.t < 1) :
    (trackFastStep F_circ mInt st).r = (fastStepRefineOut F_circ mInt st).s := by
  dsimp only [trackFastStep]; rw [dite_eq_left_of_eq_true (eq_true hlt)]; split_ifs <;> rfl

/-- When `st.t < 1`, `A` after `trackFastStep` equals `(fastStepRefineOut F_circ mInt st).U`. -/
theorem trackFastStep_A {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {st : TrackFastState F_circ} (hlt : st.t < 1) :
    (trackFastStep F_circ mInt st).A = (fastStepRefineOut F_circ mInt st).U := by
  dsimp only [trackFastStep]; rw [dite_eq_left_of_eq_true (eq_true hlt)]; split_ifs <;> rfl

/-- `trackFastStep` never increases the working unit roundoff `u`. -/
theorem trackFastStep_u_le {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (st : TrackFastState F_circ) :
    (trackFastStep F_circ mInt st).u ≤ st.u := by
  by_cases hlt : st.t < 1
  · have hu_out : (fastStepRefineOut F_circ mInt st).u ≤ st.u :=
      (refineBox_u_bounds (F_circ.specializeParam (st.t : ℂ)) mInt
        (mooreBox_param_spec' F_circ st.hm_t) pos_eighth' eighth_lt_one'
        st.hu_pos st.hu_lt_one).2.2
    dsimp only [trackFastStep]; rw [dite_eq_left_of_eq_true (eq_true hlt)]; split_ifs
    · exact hu_out
    · exact (min_le_left _ _).trans hu_out
    · exact (min_le_left _ _).trans hu_out
  · rw [trackFastStep_of_not_lt F_circ mInt hlt]

/-- Radius after `trackFastStep` is bounded by `max 1 st.r`. -/
theorem trackFastStep_r_le {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (st : TrackFastState F_circ) :
    (trackFastStep F_circ mInt st).r ≤ max 1 st.r := by
  by_cases hlt : st.t < 1
  · rw [trackFastStep_r F_circ mInt hlt]
    exact (refineBox_grow_max (F_circ.specializeParam (st.t : ℂ)) mInt
      (mooreBox_param_spec' F_circ st.hm_t) pos_eighth' eighth_lt_one'
      st.hu_pos st.hu_lt_one).1
  · rw [trackFastStep_of_not_lt F_circ mInt hlt]; exact le_max_right _ _

/-- `trackFastStep` keeps `t` monotone and within `[st.t, 1]`. -/
theorem trackFastStep_t_mono {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (st : TrackFastState F_circ) :
    st.t ≤ (trackFastStep F_circ mInt st).t := by
  by_cases hlt : st.t < 1
  · have hc0 := (fastStepCandH_pos hlt).le
    dsimp only [trackFastStep]; rw [dite_eq_left_of_eq_true (eq_true hlt)]; split_ifs
    · change st.t ≤ st.t + fastStepCandH st; linarith
    · change st.t ≤ st.t + fastStepCandH st / 2; linarith
    · exact le_rfl
  · rw [trackFastStep_of_not_lt F_circ mInt hlt]

/-- Step-size recursion identity for `trackFastStep` when `st.t < 1` and
`(trackFastStep ...).t < 1`: either `fastStepAccepts ... h_cand = true` with `h' = (5 / 4) * st.h`
and `t' - st.t = (5 / 4) * st.h`, or `fastStepAccepts ... h_cand = false` with
`h' = h_cand / 2 ≤ (5 / 8) * st.h`, `u' ≤ h'`, and `0 ≤ t' - st.t`. -/
theorem trackFastStep_branch_bound {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {st : TrackFastState F_circ}
    (hlt' : (trackFastStep F_circ mInt st).t < 1) :
    let st' := trackFastStep F_circ mInt st
    let out := fastStepRefineOut F_circ mInt st
    let v := fastStepVel F_circ mInt out st.t
    let h_cand := fastStepCandH st
    st.t < 1 ∧
      ((fastStepAccepts F_circ mInt st.t out v h_cand (fastStepCandH_pos (by
          by_contra hnot
          rw [trackFastStep_of_not_lt F_circ mInt hnot] at hlt'
          exact hnot hlt')).le h_cand (fastStepCandH_pos (by
            by_contra hnot
            rw [trackFastStep_of_not_lt F_circ mInt hnot] at hlt'
            exact hnot hlt')).le = true ∧
          st'.h = (5 / 4 : ℝ) * st.h ∧ st'.t - st.t = (5 / 4 : ℝ) * st.h) ∨
        (fastStepAccepts F_circ mInt st.t out v h_cand (fastStepCandH_pos (by
          by_contra hnot
          rw [trackFastStep_of_not_lt F_circ mInt hnot] at hlt'
          exact hnot hlt')).le h_cand (fastStepCandH_pos (by
            by_contra hnot
            rw [trackFastStep_of_not_lt F_circ mInt hnot] at hlt'
            exact hnot hlt')).le = false ∧
          st'.h ≤ (5 / 8 : ℝ) * st.h ∧ st'.u ≤ st'.h ∧ 0 ≤ st'.t - st.t)) := by
  have hlt : st.t < 1 := lt_of_le_of_lt (trackFastStep_t_mono F_circ mInt st) hlt'
  refine ⟨hlt, ?_⟩
  dsimp only [trackFastStep] at hlt' ⊢
  rw [dite_eq_left_of_eq_true (eq_true hlt)] at hlt' ⊢
  set out := fastStepRefineOut F_circ mInt st
  set v := fastStepVel F_circ mInt out st.t
  set h_cand := fastStepCandH st
  have hh_pos := fastStepCandH_pos hlt
  by_cases hacc1 : fastStepAccepts F_circ mInt st.t out v h_cand hh_pos.le h_cand hh_pos.le = true
  · rw [dite_eq_left_of_eq_true (eq_true hacc1)] at hlt' ⊢
    change st.t + h_cand < 1 at hlt'
    have hhc : h_cand = (5 / 4 : ℝ) * st.h := by
      dsimp only [h_cand, fastStepCandH] at hlt' ⊢
      exact min_eq_left (le_of_not_gt fun hgt ↦ by rw [min_eq_right hgt.le] at hlt'; linarith)
    exact Or.inl ⟨hacc1, hhc, by change st.t + h_cand - st.t = _; linarith⟩
  · have hacc1f :
        fastStepAccepts F_circ mInt st.t out v h_cand hh_pos.le h_cand hh_pos.le = false :=
      Bool.eq_false_iff.mpr hacc1
    rw [dite_eq_right_of_eq_false (eq_false hacc1)] at hlt' ⊢
    have hle58 : h_cand / 2 ≤ (5 / 8 : ℝ) * st.h := by
      have hm : h_cand ≤ (5 / 4 : ℝ) * st.h := min_le_left _ _
      linarith
    split_ifs
    · refine Or.inr ⟨hacc1f, hle58, min_le_right _ _, ?_⟩
      change 0 ≤ st.t + h_cand / 2 - st.t; linarith
    · exact Or.inr ⟨hacc1f, hle58, min_le_right _ _, by simp⟩

end StateAndStep

section IterationAndTermination

/-- Unterminated trajectory `k ↦ st_k` iterating `trackFastStep` from `trackFastInitState`. -/
def trackFastIter {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {x₀} {r₀} {A₀}
    (hm₀ : IsMooreBox (polyMap F_circ.toMvPolynomial 0) (polyJac F_circ.toMvPolynomial 0)
      (7 / 8) x₀ r₀ A₀) (u₀ : ℝ) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) : ℕ → TrackFastState F_circ
  | 0 => trackFastInitState F_circ hm₀ u₀ hu₀0 hu₀1
  | k + 1 => trackFastStep F_circ mInt (trackFastIter F_circ mInt hm₀ u₀ hu₀0 hu₀1 k)

/-- Base step `k = 0` of `trackFastIter`. -/
@[simp] theorem trackFastIter_zero {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {x₀} {r₀} {A₀}
    (hm₀ : IsMooreBox (polyMap F_circ.toMvPolynomial 0) (polyJac F_circ.toMvPolynomial 0)
      (7 / 8) x₀ r₀ A₀) (u₀ : ℝ) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    trackFastIter F_circ mInt hm₀ u₀ hu₀0 hu₀1 0 =
      trackFastInitState F_circ hm₀ u₀ hu₀0 hu₀1 := by simp [trackFastIter]

/-- Step equation `k + 1` of `trackFastIter`. -/
@[simp] theorem trackFastIter_succ {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {x₀} {r₀} {A₀}
    (hm₀ : IsMooreBox (polyMap F_circ.toMvPolynomial 0) (polyJac F_circ.toMvPolynomial 0)
      (7 / 8) x₀ r₀ A₀) (u₀ : ℝ) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) (k : ℕ) :
    trackFastIter F_circ mInt hm₀ u₀ hu₀0 hu₀1 (k + 1) =
      trackFastStep F_circ mInt (trackFastIter F_circ mInt hm₀ u₀ hu₀0 hu₀1 k) := by
  simp [trackFastIter]

/-- Every iterate of `trackFastIter` satisfies `0 ≤ t ≤ 1`. -/
theorem trackFastIter_t_bounds {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {x₀} {r₀} {A₀}
    (hm₀ : IsMooreBox (polyMap F_circ.toMvPolynomial 0) (polyJac F_circ.toMvPolynomial 0)
      (7 / 8) x₀ r₀ A₀) (u₀ : ℝ) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) (k : ℕ) :
    0 ≤ (trackFastIter F_circ mInt hm₀ u₀ hu₀0 hu₀1 k).t ∧
      (trackFastIter F_circ mInt hm₀ u₀ hu₀0 hu₀1 k).t ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [trackFastIter_succ]
    refine ⟨ih.1.trans (trackFastStep_t_mono F_circ mInt _), ?_⟩
    by_cases hlt : (trackFastIter F_circ mInt hm₀ u₀ hu₀0 hu₀1 k).t < 1
    · exact trackFastStep_t_le_one F_circ mInt hlt
    · rw [trackFastStep_of_not_lt F_circ mInt hlt]; exact ih.2

/-- Termination predicate for Algorithm 4: some iteration reaches
`t ≥ 1` (in fact `t = 1`). -/
def algoTrackFastTerminates {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {x₀} {r₀} {A₀}
    (hm₀ : IsMooreBox (polyMap F_circ.toMvPolynomial 0) (polyJac F_circ.toMvPolynomial 0)
      (7 / 8) x₀ r₀ A₀) (u₀ : ℝ) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) : Prop :=
  ∃ k : ℕ, 1 ≤ (trackFastIter F_circ mInt hm₀ u₀ hu₀0 hu₀1 k).t

/-- Definitional characterization of `algoTrackFastTerminates`. -/
theorem algoTrackFastTerminates_iff {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {x₀} {r₀} {A₀}
    (hm₀ : IsMooreBox (polyMap F_circ.toMvPolynomial 0) (polyJac F_circ.toMvPolynomial 0)
      (7 / 8) x₀ r₀ A₀) (u₀ : ℝ) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    algoTrackFastTerminates F_circ mInt hm₀ u₀ hu₀0 hu₀1 ↔
      ∃ k : ℕ, 1 ≤ (trackFastIter F_circ mInt hm₀ u₀ hu₀0 hu₀1 k).t := Iff.rfl

/-- Stopping step index `N` at which Algorithm 4 reaches `t = 1`. -/
def trackFastStopStep {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {x₀} {r₀} {A₀}
    (hm₀ : IsMooreBox (polyMap F_circ.toMvPolynomial 0) (polyJac F_circ.toMvPolynomial 0)
      (7 / 8) x₀ r₀ A₀) (u₀ : ℝ) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1)
    (hterm : algoTrackFastTerminates F_circ mInt hm₀ u₀ hu₀0 hu₀1) : ℕ := by
  classical
  exact Nat.find hterm

/-- Output `(x, r, A, u, T)` returned upon termination of Algorithm 4. -/
def trackFastOutput {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {x₀} {r₀} {A₀}
    (hm₀ : IsMooreBox (polyMap F_circ.toMvPolynomial 0) (polyJac F_circ.toMvPolynomial 0)
      (7 / 8) x₀ r₀ A₀) (u₀ : ℝ) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1)
    (hterm : algoTrackFastTerminates F_circ mInt hm₀ u₀ hu₀0 hu₀1) : TrackOutput n :=
  let st := trackFastIter F_circ mInt hm₀ u₀ hu₀0 hu₀1
    (trackFastStopStep F_circ mInt hm₀ u₀ hu₀0 hu₀1 hterm)
  ⟨st.x, st.r, st.A, st.u, st.T, st.hr_pos, st.hu_pos, st.hu_lt_one⟩

/-- At `trackFastStopStep`, the endpoint parameter `t` equals `1` (never overshooting). -/
theorem trackFastStopStep_t_eq_one {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {x₀} {r₀} {A₀}
    (hm₀ : IsMooreBox (polyMap F_circ.toMvPolynomial 0) (polyJac F_circ.toMvPolynomial 0)
      (7 / 8) x₀ r₀ A₀) (u₀ : ℝ) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1)
    (hterm : algoTrackFastTerminates F_circ mInt hm₀ u₀ hu₀0 hu₀1) :
    (trackFastIter F_circ mInt hm₀ u₀ hu₀0 hu₀1
      (trackFastStopStep F_circ mInt hm₀ u₀ hu₀0 hu₀1 hterm)).t = 1 := by
  classical
  set N := trackFastStopStep F_circ mInt hm₀ u₀ hu₀0 hu₀1 hterm
  exact le_antisymm (trackFastIter_t_bounds F_circ mInt hm₀ u₀ hu₀0 hu₀1 N).2
    (Nat.find_spec hterm)

/-- At `trackFastStopStep`, the target endpoint `1` belongs to `(trackFastOutput ...).T`. -/
theorem trackFastOutput_one_mem {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {x₀} {r₀} {A₀}
    (hm₀ : IsMooreBox (polyMap F_circ.toMvPolynomial 0) (polyJac F_circ.toMvPolynomial 0)
      (7 / 8) x₀ r₀ A₀) (u₀ : ℝ) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1)
    (hterm : algoTrackFastTerminates F_circ mInt hm₀ u₀ hu₀0 hu₀1) :
    (trackFastOutput F_circ mInt hm₀ u₀ hu₀0 hu₀1 hterm).T.mem 1 := by
  rw [← trackFastStopStep_t_eq_one F_circ mInt hm₀ u₀ hu₀0 hu₀1 hterm]
  exact (trackFastIter F_circ mInt hm₀ u₀ hu₀0 hu₀1
    (trackFastStopStep F_circ mInt hm₀ u₀ hu₀0 hu₀1 hterm)).ht_mem

/-- **Predictor continuation invariant (`\label{lem:track}`, Algorithm 4 variant):**
at every step `k` of `trackFastIter`, `(st_k.t, st_k.x, st_k.r, st_k.A)` and the linear
predictor segment on `st_k.T` stay inside `maximalInterval F_circ.toMvPolynomial ζ` with
associated zero `Z`. -/
theorem lem_track_fast {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {x₀} {r₀} {A₀}
    (hm₀ : IsMooreBox (polyMap F_circ.toMvPolynomial 0) (polyJac F_circ.toMvPolynomial 0)
      (7 / 8) x₀ r₀ A₀) {ζ : Fin n → ℂ} (hζ_mem : realInfNorm (ζ - x₀) ≤ r₀)
    (hζ_zero : polyMap F_circ.toMvPolynomial 0 ζ = 0)
    (u₀ : ℝ) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    ∀ k : ℕ,
      let st := trackFastIter F_circ mInt hm₀ u₀ hu₀0 hu₀1 k
      (st.t ∈ maximalInterval F_circ.toMvPolynomial ζ ∧
        IsMooreBox (polyMap F_circ.toMvPolynomial st.t) (polyJac F_circ.toMvPolynomial st.t)
          (7 / 8) st.x st.r st.A ∧
        realInfNorm (maximalCurve F_circ.toMvPolynomial ζ st.t - st.x) ≤ (7 / 8 : ℝ) * st.r ∧
        (∀ ζ' : Fin n → ℂ, realInfNorm (ζ' - st.x) ≤ st.r →
          polyMap F_circ.toMvPolynomial st.t ζ' = 0 →
          ζ' = maximalCurve F_circ.toMvPolynomial ζ st.t)) ∧
      (∀ τ : ℝ, st.T.mem τ →
        τ ∈ maximalInterval F_circ.toMvPolynomial ζ ∧
        IsMooreBox (polyMap F_circ.toMvPolynomial τ) (polyJac F_circ.toMvPolynomial τ) (7 / 8)
          (st.xBase + ((τ - st.T.lo : ℝ) : ℂ) • st.vBase) st.r st.A ∧
        realInfNorm (maximalCurve F_circ.toMvPolynomial ζ τ -
          (st.xBase + ((τ - st.T.lo : ℝ) : ℂ) • st.vBase)) ≤ (7 / 8 : ℝ) * st.r ∧
        (∀ ζ' : Fin n → ℂ,
          realInfNorm (ζ' - (st.xBase + ((τ - st.T.lo : ℝ) : ℂ) • st.vBase)) ≤ st.r →
          polyMap F_circ.toMvPolynomial τ ζ' = 0 →
          ζ' = maximalCurve F_circ.toMvPolynomial ζ τ)) := by
  have hspec0 (z : Fin n → ℂ) :
      (F_circ.specializeParam 0).eval z = polyMap F_circ.toMvPolynomial 0 z := by
    rw [ArithCircuit.eval_specializeParam, polyMap_circuit_eq, Complex.ofReal_zero]
  obtain ⟨ζ₀, _, _, huniq₀, hloc₀, hpt₀⟩ :=
    mooreBox_criterion (F_circ.specializeParam 0) (mooreBox_param_spec' F_circ hm₀)
  have hζ_eq : ζ = ζ₀ := huniq₀ ζ hζ_mem (by rwa [hspec0])
  have hdet₀ : IsUnit (polyJac F_circ.toMvPolynomial 0 ζ).det :=
    (Complex.ofReal_zero ▸ polyJac_specializeParam_eq' F_circ 0 ζ) ▸ (hpt₀ ζ hζ_mem).2.1
  intro k; induction k with
  | zero =>
    have h0I : (0 : ℝ) ∈ maximalInterval F_circ.toMvPolynomial ζ :=
      zero_mem_maximalInterval hζ_zero hdet₀
    have hZ0 : maximalCurve F_circ.toMvPolynomial ζ 0 = ζ := maximalCurve_zero hζ_zero hdet₀
    have hloc' : realInfNorm (ζ - x₀) ≤ (7 / 8 : ℝ) * r₀ := by
      rw [← hζ_eq, realInfNorm_sub_comm] at hloc₀; exact hloc₀
    have huniq' : ∀ ζ' : Fin n → ℂ, realInfNorm (ζ' - x₀) ≤ r₀ →
        polyMap F_circ.toMvPolynomial 0 ζ' = 0 → ζ' = ζ := fun ζ' hm hf ↦
      hζ_eq ▸ huniq₀ ζ' hm (by rwa [hspec0])
    refine ⟨⟨h0I, hm₀, by simpa [hZ0] using hloc',
      fun ζ' hm hf ↦ by simpa [hZ0] using huniq' ζ' hm hf⟩, fun τ hτ ↦ ?_⟩
    obtain rfl := (RealInterval.mem_singleton 0 τ).mp hτ
    simpa [hZ0] using And.intro h0I (And.intro hm₀ (And.intro hloc' huniq'))
  | succ k ih =>
    set st := trackFastIter F_circ mInt hm₀ u₀ hu₀0 hu₀1 k
    set st' := trackFastIter F_circ mInt hm₀ u₀ hu₀0 hu₀1 (k + 1)
    by_cases hlt : st.t < 1
    · obtain ⟨hstI, hmoore_st, hloc_st, _⟩ := ih.1
      have hZ_zero : (F_circ.specializeParam (st.t : ℂ)).eval
          (maximalCurve F_circ.toMvPolynomial ζ st.t) = 0 := by
        rw [ArithCircuit.eval_specializeParam, ← polyMap_circuit_eq]
        exact (maximalCurve_regular hstI).1
      have hx_s : realInfNorm (maximalCurve F_circ.toMvPolynomial ζ st.t - st'.xBase) ≤ st'.r := by
        dsimp only [st']; rw [trackFastIter_succ, trackFastStep_xBase F_circ mInt hlt,
          trackFastStep_r F_circ mInt hlt]
        exact (refineBox_associatedZero (F_circ.specializeParam (st.t : ℂ)) mInt
          (mooreBox_param_spec' F_circ hmoore_st) (hloc_st.trans (by linarith [st.hr_pos]))
          hZ_zero pos_eighth' eighth_lt_one' st.hu_pos st.hu_lt_one).1
      have hT_lo' : st'.T.lo = st.t := by
        dsimp only [st']; rw [trackFastIter_succ, trackFastStep_T_lo F_circ mInt hlt]
      have hst_mem' : st'.T.mem st.t := by
        rw [RealInterval.mem_def, hT_lo']; exact ⟨le_rfl, hT_lo' ▸ st'.T.le⟩
      have hx_cont : ContinuousOn
          (fun τ : ℝ ↦ st'.xBase + ((τ - st'.T.lo : ℝ) : ℂ) • st'.vBase)
          {τ : ℝ | st'.T.mem τ} := by
        refine (continuousOn_const.add ?_)
        exact ((Complex.continuous_ofReal.comp
          (continuous_id.sub continuous_const)).smul continuous_const).continuousOn
      have hx_s' : realInfNorm (maximalCurve F_circ.toMvPolynomial ζ st.t -
          (st'.xBase + ((st.t - st'.T.lo : ℝ) : ℂ) • st'.vBase)) ≤ st'.r := by
        simpa [hT_lo'] using hx_s
      have hcont := lem_track_interval F_circ hst_mem' hstI hx_cont hx_s' st'.hm_T
      have hint : ∀ τ : ℝ, st'.T.mem τ →
          τ ∈ maximalInterval F_circ.toMvPolynomial ζ ∧
          IsMooreBox (polyMap F_circ.toMvPolynomial τ) (polyJac F_circ.toMvPolynomial τ) (7 / 8)
            (st'.xBase + ((τ - st'.T.lo : ℝ) : ℂ) • st'.vBase) st'.r st'.A ∧
          realInfNorm (maximalCurve F_circ.toMvPolynomial ζ τ -
            (st'.xBase + ((τ - st'.T.lo : ℝ) : ℂ) • st'.vBase)) ≤ (7 / 8 : ℝ) * st'.r ∧
          (∀ ζ' : Fin n → ℂ,
            realInfNorm (ζ' - (st'.xBase + ((τ - st'.T.lo : ℝ) : ℂ) • st'.vBase)) ≤ st'.r →
            polyMap F_circ.toMvPolynomial τ ζ' = 0 →
            ζ' = maximalCurve F_circ.toMvPolynomial ζ τ) := fun τ hτ ↦
        ⟨(hcont τ hτ).1, st'.hm_T τ hτ, (hcont τ hτ).2⟩
      obtain ⟨htI', _, hpred_le, _⟩ := hint st'.t st'.ht_mem
      have hz_tri : realInfNorm (maximalCurve F_circ.toMvPolynomial ζ st'.t - st'.x) ≤ st'.r := by
        set pred_end := st'.xBase + ((st'.t - st'.T.lo : ℝ) : ℂ) • st'.vBase
        have htri := realInfNorm_add_le
          (maximalCurve F_circ.toMvPolynomial ζ st'.t - pred_end) (pred_end - st'.x)
        rw [sub_add_sub_cancel] at htri
        have hend := st'.hx_end_le
        rw [realInfNorm_sub_comm] at hend
        linarith
      obtain ⟨ζ₁, _, _, huniq₁, hloc₁, _⟩ := mooreBox_criterion (F_circ.specializeParam (st'.t : ℂ))
        (mooreBox_param_spec' F_circ st'.hm_t)
      have hev' : ∀ z : Fin n → ℂ,
          (F_circ.specializeParam (st'.t : ℂ)).eval z = polyMap F_circ.toMvPolynomial st'.t z :=
        fun z ↦ by rw [ArithCircuit.eval_specializeParam, polyMap_circuit_eq]
      have hZ_eq : maximalCurve F_circ.toMvPolynomial ζ st'.t = ζ₁ :=
        huniq₁ _ hz_tri (by rw [hev']; exact (maximalCurve_regular htI').1)
      have hloc_end : realInfNorm (maximalCurve F_circ.toMvPolynomial ζ st'.t - st'.x) ≤
          (7 / 8 : ℝ) * st'.r := by
        rw [hZ_eq, realInfNorm_sub_comm]; exact hloc₁
      have huniq_end : ∀ ζ' : Fin n → ℂ, realInfNorm (ζ' - st'.x) ≤ st'.r →
          polyMap F_circ.toMvPolynomial st'.t ζ' = 0 →
          ζ' = maximalCurve F_circ.toMvPolynomial ζ st'.t := fun ζ' hζ' hf' ↦ by
        rw [hZ_eq]; exact huniq₁ ζ' hζ' (by rw [hev']; exact hf')
      exact ⟨⟨htI', st'.hm_t, hloc_end, huniq_end⟩, hint⟩
    · have heq : st' = st := trackFastStep_of_not_lt F_circ mInt hlt
      dsimp only; rw [heq]; exact ih

end IterationAndTermination

section TheoremTrackFast

private lemma continuous_realInfNorm_fast (n : ℕ) :
    Continuous (fun z : Fin n → ℂ ↦ realInfNorm z) := by
  have h1 : Continuous (fun z : Fin n → ℂ ↦ ‖TauCeti.complexToRealPi (Fin n) z‖) :=
    continuous_norm.comp (TauCeti.complexToRealPi (Fin n)).continuous
  simpa [realInfNorm_def] using h1

private def minRSeqFast {n : ℕ} {F_circ : ArithCircuit (n + 1) n}
    (st : ℕ → TrackFastState F_circ) : ℕ → ℝ
  | 0 => (st 0).r
  | m + 1 => min (minRSeqFast st m) (st (m + 1)).r

private lemma minRSeqFast_pos {n : ℕ} {F_circ : ArithCircuit (n + 1) n}
    (st : ℕ → TrackFastState F_circ) : ∀ m, 0 < minRSeqFast st m
  | 0 => (st 0).hr_pos
  | m + 1 => lt_min (minRSeqFast_pos st m) (st (m + 1)).hr_pos

private lemma minRSeqFast_le {n : ℕ} {F_circ : ArithCircuit (n + 1) n}
    (st : ℕ → TrackFastState F_circ) : ∀ m i, i ≤ m → minRSeqFast st m ≤ (st i).r
  | 0, _, hi => by cases Nat.le_zero.mp hi; exact le_rfl
  | m + 1, i, hi => by
    rcases Nat.lt_or_eq_of_le hi with hlt | rfl
    · exact (min_le_left _ _).trans (minRSeqFast_le st m i (Nat.lt_succ_iff.mp hlt))
    · exact min_le_right _ _

private lemma exactAlgoMBox_singleton_le' {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {t u r τ : ℝ} {hu0 : 0 < u} {hu1 : u < 1} (hr : 0 < r)
    {x : Fin n → ℂ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hM : algoM mInt u hu0 hu1 ((F_circ.specializeParam (t : ℂ)).evalBox mInt u hu0 hu1)
      ((F_circ.specializeParam (t : ℂ)).evalJacBox mInt u hu0 hu1) x r A τ = true) :
    vecBoxNorm (exactAlgoMBox F_circ (RealInterval.singleton t) x r A) ≤ τ := by
  refine (vecBoxNorm_exactAlgoMBox_le F_circ mInt hu0 hu1 _ x hr A).trans ?_
  have hb : paramEvalBox F_circ mInt u hu0 hu1 (RealInterval.singleton t) =
      (F_circ.specializeParam (t : ℂ)).evalBox mInt u hu0 hu1 :=
    funext fun X ↦ paramEvalBox_singleton F_circ mInt u hu0 hu1 t X
  have hj : paramEvalJacBox F_circ mInt u hu0 hu1 (RealInterval.singleton t) =
      (F_circ.specializeParam (t : ℂ)).evalJacBox mInt u hu0 hu1 :=
    funext fun X ↦ paramEvalJacBox_singleton F_circ mInt u hu0 hu1 t X
  rw [hb, hj]
  exact (algoM_eq_true_iff mInt hu0 hu1 _ _ _ _ _ _).mp hM

private lemma vecBoxNorm_le_add_vecBoxDist' {n : ℕ} (X Y : Fin n → ComplexRectInterval) :
    vecBoxNorm X ≤ vecBoxNorm Y + vecBoxDist X Y := by
  rw [vecBoxNorm_le_iff (add_nonneg (vecBoxNorm_nonneg Y) (vecBoxDist_nonneg X Y))]; intro i
  have hY := (vecBoxNorm_le_iff (vecBoxNorm_nonneg Y)).mp le_rfl i
  have hd := (vecBoxDist_le_iff (vecBoxDist_nonneg X Y)).mp le_rfl i
  have hri : ∀ P Q : RealInterval, P.abs.hi ≤ Q.abs.hi + realIntervalDist P Q := fun P Q ↦ by
    rw [RealInterval.abs_hi_eq_max_abs, realIntervalDist_def]
    exact max_le
      (by linarith [abs_sub_abs_le_abs_sub P.lo Q.lo, RealInterval.abs_le_of_mem Q.mem_lo,
        le_max_left |P.lo - Q.lo| |P.hi - Q.hi|])
      (by linarith [abs_sub_abs_le_abs_sub P.hi Q.hi, RealInterval.abs_le_of_mem Q.mem_hi,
        le_max_right |P.lo - Q.lo| |P.hi - Q.hi|])
  exact ⟨(hri _ _).trans (add_le_add hY.1 hd.1), (hri _ _).trans (add_le_add hY.2 hd.2)⟩

private lemma realIntervalDist_singleton_shift (t b : ℝ) (hb : 0 ≤ b) :
    realIntervalDist (RealInterval.singleton (t + b)) (RealInterval.singleton t) = b := by
  rw [realIntervalDist_def, RealInterval.singleton_lo, RealInterval.singleton_hi,
    RealInterval.singleton_lo, RealInterval.singleton_hi, add_sub_cancel_left,
    abs_of_nonneg hb, max_self]

private lemma predictor_step_tendsto_zero {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {x₀} {r₀} {A₀}
    (hm₀ : IsMooreBox (polyMap F_circ.toMvPolynomial 0) (polyJac F_circ.toMvPolynomial 0)
      (7 / 8) x₀ r₀ A₀) (u₀ : ℝ) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1)
    (ht_lt1 : ∀ k, (trackFastIter F_circ mInt hm₀ u₀ hu₀0 hu₀1 k).t < 1) :
    let st := trackFastIter F_circ mInt hm₀ u₀ hu₀0 hu₀1
    ∃ s ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ (st k).t) atTop (𝓝 s) ∧
      Tendsto (fun k ↦ (st k).h) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ (st k).u) atTop (𝓝 0) ∧
      ∀ K : ℕ, ∃ k ≥ K,
        fastStepAccepts F_circ mInt (st k).t (fastStepRefineOut F_circ mInt (st k))
          (fastStepVel F_circ mInt (fastStepRefineOut F_circ mInt (st k)) (st k).t)
          (fastStepCandH (st k)) (fastStepCandH_pos (ht_lt1 k)).le
          (fastStepCandH (st k)) (fastStepCandH_pos (ht_lt1 k)).le = false := by
  intro st
  have ht_mono : Monotone (fun k ↦ (st k).t) :=
    monotone_nat_of_le_succ fun k ↦ trackFastStep_t_mono F_circ mInt (st k)
  have ht_bdd : BddAbove (Set.range fun k ↦ (st k).t) :=
    ⟨1, by rintro _ ⟨k, rfl⟩; exact (ht_lt1 k).le⟩
  set s := ⨆ k, (st k).t
  have ht_lim : Tendsto (fun k ↦ (st k).t) atTop (𝓝 s) := tendsto_atTop_ciSup ht_mono ht_bdd
  have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := by
    have h0 : (st 0).t = 0 := by simp [st]
    exact ⟨h0 ▸ le_ciSup ht_bdd 0, ciSup_le fun k ↦ (ht_lt1 k).le⟩
  have hstep_ineq : ∀ k : ℕ,
      (3 / 8 : ℝ) * (st k).h ≤
        ((st k).h - (st (k + 1)).h) + (1 / 2 : ℝ) * ((st (k + 1)).t - (st k).t) := fun k ↦ by
    rcases (trackFastStep_branch_bound F_circ mInt (ht_lt1 (k + 1))).2 with
      ⟨_, hh_eq, ht_eq⟩ | ⟨_, hh_le, _, _⟩
    · have hh_k : (st (k + 1)).h = (5 / 4 : ℝ) * (st k).h := by
        simpa [st, trackIter_succ] using hh_eq
      have ht_k : (st (k + 1)).t - (st k).t = (5 / 4 : ℝ) * (st k).h := by
        simpa [st, trackIter_succ] using ht_eq
      linarith
    · have hh_k : (st (k + 1)).h ≤ (5 / 8 : ℝ) * (st k).h := by
        simpa [st, trackIter_succ] using hh_le
      have ht_ge : (st k).t ≤ (st (k + 1)).t := by
        simpa [st, trackIter_succ] using trackFastStep_t_mono F_circ mInt (st k)
      linarith
  let P : ℕ → ℝ := fun N ↦ ∑ k ∈ Finset.range N, (st k).h
  have hP_mono : Monotone P := monotone_nat_of_le_succ fun N ↦ by
    dsimp only [P]; rw [Finset.sum_range_succ]; linarith [(st N).hh_pos]
  have hP_bdd : BddAbove (Set.range P) := by
    refine ⟨(8 / 3 : ℝ) * ((st 0).h + 1 / 2), ?_⟩
    rintro _ ⟨N, rfl⟩
    have hsum_le : (3 / 8 : ℝ) * P N ≤ (st 0).h + 1 / 2 := by
      calc (3 / 8 : ℝ) * P N
          = ∑ k ∈ Finset.range N, (3 / 8 : ℝ) * (st k).h := by
              dsimp only [P]; rw [Finset.mul_sum]
        _ ≤ ∑ k ∈ Finset.range N,
              (((st k).h - (st (k + 1)).h) + (1 / 2 : ℝ) * ((st (k + 1)).t - (st k).t)) :=
            Finset.sum_le_sum fun k _ ↦ hstep_ineq k
        _ = (∑ k ∈ Finset.range N, ((st k).h - (st (k + 1)).h)) +
              (1 / 2 : ℝ) * ∑ k ∈ Finset.range N, ((st (k + 1)).t - (st k).t) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = ((st 0).h - (st N).h) + (1 / 2 : ℝ) * ((st N).t - (st 0).t) := by
            rw [Finset.sum_range_sub' (fun k ↦ (st k).h) N,
              Finset.sum_range_sub (fun k ↦ (st k).t) N]
        _ ≤ (st 0).h + 1 / 2 := by
            have h0 : (st 0).t = 0 := by simp [st]
            linarith [(st N).hh_pos, ht_lt1 N]
    linarith
  set L_P := ⨆ N, P N
  have hP_lim : Tendsto P atTop (𝓝 L_P) := tendsto_atTop_ciSup hP_mono hP_bdd
  have hh_lim : Tendsto (fun k ↦ (st k).h) atTop (𝓝 0) := by
    have hsub : Tendsto (fun k ↦ P (k + 1) - P k) atTop (𝓝 (L_P - L_P)) :=
      (hP_lim.comp (tendsto_add_atTop_nat 1)).sub hP_lim
    rw [sub_self] at hsub
    exact hsub.congr fun k ↦ by dsimp only [P]; rw [Finset.sum_range_succ, add_sub_cancel_left]
  have hfreq : ∀ K : ℕ, ∃ k ≥ K,
      fastStepAccepts F_circ mInt (st k).t (fastStepRefineOut F_circ mInt (st k))
        (fastStepVel F_circ mInt (fastStepRefineOut F_circ mInt (st k)) (st k).t)
        (fastStepCandH (st k)) (fastStepCandH_pos (ht_lt1 k)).le
        (fastStepCandH (st k)) (fastStepCandH_pos (ht_lt1 k)).le = false := by
    intro K; by_contra hno; push Not at hno
    have htrue : ∀ k ≥ K, (st (k + 1)).h = (5 / 4 : ℝ) * (st k).h := fun k hk ↦ by
      rcases (trackFastStep_branch_bound F_circ mInt (ht_lt1 (k + 1))).2 with
        ⟨_, hh_eq, _⟩ | ⟨haccf, _, _, _⟩
      · exact hh_eq
      · have hnot := hno k hk
        rw [haccf] at hnot
        exact absurd rfl hnot
    have hge : ∀ d : ℕ, (st K).h ≤ (st (K + d)).h := fun d ↦ by
      induction d with
      | zero => simp
      | succ d ih =>
        have hk : K ≤ K + d := Nat.le_add_right K d
        have heq := htrue (K + d) hk
        have hmul : (st (K + d)).h ≤ (5 / 4 : ℝ) * (st (K + d)).h := by
          linarith [(st (K + d)).hh_pos]
        rw [← Nat.add_assoc, heq]
        exact ih.trans hmul
    have hsmall := (Metric.tendsto_nhds.mp hh_lim) (st K).h (st K).hh_pos
    obtain ⟨k, hk, hlt'⟩ := (Filter.eventually_ge_atTop K |>.and hsmall).exists
    rw [Real.dist_eq, sub_zero, abs_of_pos (st k).hh_pos] at hlt'
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    linarith [hge d]
  have hu_anti : Antitone (fun k ↦ (st k).u) :=
    antitone_nat_of_succ_le fun k ↦ trackFastStep_u_le F_circ mInt (st k)
  have hu_bdd : BddBelow (Set.range fun k ↦ (st k).u) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact (st k).hu_pos.le⟩
  set L_u := ⨅ k, (st k).u
  have hu_lim : Tendsto (fun k ↦ (st k).u) atTop (𝓝 L_u) := tendsto_atTop_ciInf hu_anti hu_bdd
  have hu_zero : L_u = 0 := by
    refine le_antisymm ?_ (le_ciInf fun k ↦ (st k).hu_pos.le)
    by_contra hlt
    have hpos : 0 < L_u := lt_of_not_ge hlt
    have hh_succ : Tendsto (fun k ↦ (st (k + 1)).h) atTop (𝓝 0) :=
      hh_lim.comp (tendsto_add_atTop_nat 1)
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hh_succ) L_u hpos
    obtain ⟨k, hkK, haccf⟩ := hfreq K
    have hleL : L_u ≤ (st (k + 1)).u := ciInf_le hu_bdd (k + 1)
    have hu_le_h : (st (k + 1)).u ≤ (st (k + 1)).h := by
      rcases (trackFastStep_branch_bound F_circ mInt (ht_lt1 (k + 1))).2 with
        ⟨hacct, _, _⟩ | ⟨_, _, hu_h, _⟩
      · exfalso; rw [haccf] at hacct; exact Bool.false_ne_true hacct
      · exact hu_h
    have hk' := hK k hkK
    rw [Real.dist_eq, sub_zero, abs_of_pos (st (k + 1)).hh_pos] at hk'
    linarith
  rw [hu_zero] at hu_lim
  exact ⟨s, hs_mem, ht_lim, hh_lim, hu_lim, hfreq⟩

/-- **Theorem 6.1 (`path-continuation.tex:1262-1264`, Correctness and Termination of
`algo:track:fast`):**
Let `F_• : ℂ × ℂ^n → ℂ^n` be a circuit and `(x₀, r₀, A₀)` a `(7/8)`-Moore box for `F₀` with
associated zero `ζ`. Repaired Algorithm 4 (`algo:track:fast`) terminates if and only if
`1 ∈ maximalInterval F_circ.toMvPolynomial ζ`, and upon termination outputs a `(7/8)`-Moore box
for `F₁` with associated zero `Z₁`. -/
theorem thm_track_fast {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {x₀} {r₀} {A₀}
    (hm₀ : IsMooreBox (polyMap F_circ.toMvPolynomial 0) (polyJac F_circ.toMvPolynomial 0)
      (7 / 8) x₀ r₀ A₀) {ζ : Fin n → ℂ} (hζ_mem : realInfNorm (ζ - x₀) ≤ r₀)
    (hζ_zero : polyMap F_circ.toMvPolynomial 0 ζ = 0)
    (u₀ : ℝ) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    (algoTrackFastTerminates F_circ mInt hm₀ u₀ hu₀0 hu₀1 ↔
      (1 : ℝ) ∈ maximalInterval F_circ.toMvPolynomial ζ) ∧
      ∀ hterm : algoTrackFastTerminates F_circ mInt hm₀ u₀ hu₀0 hu₀1,
        let out := trackFastOutput F_circ mInt hm₀ u₀ hu₀0 hu₀1 hterm
        IsMooreBox (polyMap F_circ.toMvPolynomial 1)
          (polyJac F_circ.toMvPolynomial 1) (7 / 8) out.x out.r out.A ∧
        realInfNorm (maximalCurve F_circ.toMvPolynomial ζ 1 - out.x) ≤ (7 / 8) * out.r ∧
        (∀ ζ' : Fin n → ℂ, realInfNorm (ζ' - out.x) ≤ out.r →
          polyMap F_circ.toMvPolynomial 1 ζ' = 0 →
          ζ' = maximalCurve F_circ.toMvPolynomial ζ 1) := by
  classical
  have hout := fun hterm ↦
    (lem_track_fast F_circ mInt hm₀ hζ_mem hζ_zero u₀ hu₀0 hu₀1
      (trackFastStopStep F_circ mInt hm₀ u₀ hu₀0 hu₀1 hterm)).1
  have ht1 : ∀ hterm, (trackFastIter F_circ mInt hm₀ u₀ hu₀0 hu₀1
      (trackFastStopStep F_circ mInt hm₀ u₀ hu₀0 hu₀1 hterm)).t = 1 :=
    fun hterm ↦ trackFastStopStep_t_eq_one F_circ mInt hm₀ u₀ hu₀0 hu₀1 hterm
  refine ⟨⟨fun hterm ↦ by simpa [ht1 hterm] using (hout hterm).1, fun h1I ↦ ?_⟩,
    fun hterm ↦ by simpa [trackFastOutput, ht1 hterm] using (hout hterm).2⟩
  by_contra hnot_term
  set p := F_circ.toMvPolynomial; set I := maximalInterval p ζ; set Z := maximalCurve p ζ
  let st : ℕ → TrackFastState F_circ := trackFastIter F_circ mInt hm₀ u₀ hu₀0 hu₀1
  have ht_lt1 : ∀ k, (st k).t < 1 := fun k ↦ lt_of_not_ge fun hge ↦ hnot_term ⟨k, hge⟩
  have ht_ge0 : ∀ k, 0 ≤ (st k).t := fun k ↦
    (trackFastIter_t_bounds F_circ mInt hm₀ u₀ hu₀0 hu₀1 k).1
  obtain ⟨s, hs_mem, ht_lim, hh_lim, hu_lim, hfreq⟩ :=
    predictor_step_tendsto_zero F_circ mInt hm₀ u₀ hu₀0 hu₀1 ht_lt1
  have hk_track (k : ℕ) :=
    (lem_track_fast F_circ mInt hm₀ hζ_mem hζ_zero u₀ hu₀0 hu₀1 k).1
  have h0I : (0 : ℝ) ∈ I := by simpa [st] using (hk_track 0).1
  have hIcc_sub : Set.Icc (0 : ℝ) 1 ⊆ I :=
    (isPreconnected_iff_ordConnected.mp (isPreconnected_maximalInterval p ζ)).out h0I h1I
  have hsI : s ∈ I := hIcc_sub hs_mem
  have hr_ub : ∀ k, (st k).r ≤ max 1 r₀ := fun k ↦ Nat.rec (le_max_right 1 r₀)
    (fun k ih ↦ (trackFastStep_r_le F_circ mInt (st k)).trans (max_le (le_max_left 1 r₀) ih)) k
  obtain ⟨MZ_raw, hMZ_raw⟩ := (isCompact_Icc.image_of_continuousOn
    ((continuous_realInfNorm_fast n).comp_continuousOn
      ((continuousOn_maximalCurve p ζ).mono hIcc_sub))).bddAbove
  set M_Z : ℝ := max 0 MZ_raw
  have hMZ : ∀ τ ∈ Set.Icc (0 : ℝ) 1, realInfNorm (Z τ) ≤ M_Z := fun τ hτ ↦
    (hMZ_raw ⟨τ, hτ, rfl⟩).trans (le_max_right 0 MZ_raw)
  have hJinv_cont :
      ContinuousOn (fun τ ↦ realInfMatNorm (polyJac p τ (Z τ))⁻¹) (Set.Icc (0 : ℝ) 1) := by
    have hJ_on := (continuous_polyJac p).comp_continuousOn
      (continuousOn_id.prodMk ((continuousOn_maximalCurve p ζ).mono hIcc_sub))
    have hdet_inv := ((Continuous.matrix_det continuous_id).comp_continuousOn hJ_on).inv₀
      fun τ hτ ↦ (maximalCurve_regular (hIcc_sub hτ)).2.ne_zero
    refine (continuous_realInfMatNorm n).comp_continuousOn ((hdet_inv.smul
      ((Continuous.matrix_adjugate continuous_id).comp_continuousOn hJ_on)).congr fun τ _ ↦ by
        change (polyJac p τ (Z τ))⁻¹ = (polyJac p τ (Z τ)).det⁻¹ • (polyJac p τ (Z τ)).adjugate
        rw [Matrix.inv_def, Ring.inverse_eq_inv'])
  obtain ⟨MJ_raw, hMJ_raw⟩ := (isCompact_Icc.image_of_continuousOn hJinv_cont).bddAbove
  set M_Jinv : ℝ := max 0 MJ_raw
  have hMJ : ∀ τ ∈ Set.Icc (0 : ℝ) 1, realInfMatNorm (polyJac p τ (Z τ))⁻¹ ≤ M_Jinv :=
    fun τ hτ ↦ (hMJ_raw ⟨τ, hτ, rfl⟩).trans (le_max_right 0 MJ_raw)
  set R_x : ℝ := max 1 r₀ + M_Z; set R_A : ℝ := (15 / 8 : ℝ) * M_Jinv
  let outOf : ℕ → RefineOutput n := fun k ↦ fastStepRefineOut F_circ mInt (st k)
  have hout_s_eq : ∀ k, (outOf k).s = (st (k + 1)).r := fun k ↦ by
    change (fastStepRefineOut F_circ mInt (st k)).s = (trackFastStep F_circ mInt (st k)).r
    rw [trackFastStep_r F_circ mInt (ht_lt1 k)]
  have hout_s_ub : ∀ k, (outOf k).s ≤ max 1 r₀ := fun k ↦ (hout_s_eq k).symm ▸ hr_ub (k + 1)
  have hout_y_loc : ∀ k, realInfNorm (Z (st k).t - (outOf k).y) ≤ (outOf k).s := fun k ↦ by
    have hZ_zero : (F_circ.specializeParam ((st k).t : ℂ)).eval (Z (st k).t) = 0 := by
      rw [ArithCircuit.eval_specializeParam, ← polyMap_circuit_eq]
      exact (maximalCurve_regular (hk_track k).1).1
    exact (refineBox_associatedZero (F_circ.specializeParam ((st k).t : ℂ)) mInt
      (mooreBox_param_spec' F_circ (hk_track k).2.1)
      ((hk_track k).2.2.1.trans (by linarith [(st k).hr_pos]))
      hZ_zero pos_eighth' eighth_lt_one' (st k).hu_pos (st k).hu_lt_one).1
  have hout_y_bd : ∀ k, realInfNorm (outOf k).y ≤ R_x := fun k ↦ by
    have htri := realInfNorm_add_le ((outOf k).y - Z (st k).t) (Z (st k).t)
    rw [sub_add_cancel, realInfNorm_sub_comm] at htri
    have hloc := hout_y_loc k
    linarith [hout_s_ub k, hMZ _ ⟨ht_ge0 k, (ht_lt1 k).le⟩]
  have hout_U_bd : ∀ k, realInfMatNorm (outOf k).U ≤ R_A := fun k ↦ by
    have hm_out := refineBox_isMooreBox (F_circ.specializeParam ((st k).t : ℂ)) mInt
      (mooreBox_param_spec' F_circ (hk_track k).2.1) pos_eighth' eighth_lt_one'
      (st k).hu_pos (st k).hu_lt_one
    obtain ⟨_, _, _, _, _, hpt⟩ := mooreBox_criterion
      (F_circ.specializeParam ((st k).t : ℂ)) hm_out
    have hU_le := (hpt (Z (st k).t) (hout_y_loc k)).2.2.2.1
    rw [polyJac_specializeParam_eq'] at hU_le
    have hU_le' : realInfMatNorm (outOf k).U ≤
        (1 + 1 / 8 : ℝ) * realInfMatNorm (polyJac p (st k).t (Z (st k).t))⁻¹ := hU_le
    have hJ_le := hMJ (st k).t ⟨ht_ge0 k, (ht_lt1 k).le⟩
    have hMJ0 : 0 ≤ M_Jinv := le_max_left 0 MJ_raw
    dsimp [R_A]; linarith
  have hout_u_le : ∀ k, (outOf k).u ≤ (st k).u := fun k ↦
    (refineBox_u_bounds (F_circ.specializeParam ((st k).t : ℂ)) mInt
      (mooreBox_param_spec' F_circ (hk_track k).2.1) pos_eighth' eighth_lt_one'
      (st k).hu_pos (st k).hu_lt_one).2.2
  have hout_u_lim : Tendsto (fun k ↦ (outOf k).u) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun k ↦ (outOf k).hu_pos.le)
      (Eventually.of_forall hout_u_le) hu_lim
  by_cases hr_lb : ∃ r_lb : ℝ, 0 < r_lb ∧ ∀ k, r_lb ≤ (st k).r
  · obtain ⟨r_lb, hr_lb0, hr_lb_le⟩ := hr_lb
    have hRx0 : 0 ≤ R_x := by dsimp [R_x]; positivity
    have hRA0 : 0 ≤ R_A := by dsimp [R_A]; positivity
    obtain ⟨M_v, hMv0, hMv⟩ := tangentVel_norm_bound F_circ mInt 1 R_x R_A zero_le_one hRx0 hRA0
    set R_X : ℝ := max R_x M_v
    obtain ⟨L₁, hL₁0, hL₁⟩ := vecBoxNorm_evalVecBoxTM_predictorKTM_le F_circ mInt 2
      1 R_X (max 1 r₀) r_lb⁻¹ R_A 2 (by norm_num)
    obtain ⟨L₂, hL₂0, hL₂⟩ :=
      vecBoxWidth_and_mid_evalVecBoxTM_le mInt 2 R_X (by norm_num : (0 : ℝ) ≤ 2)
    obtain ⟨L₃, hL₃0, hL₃⟩ := vecBoxDist_algoMBox_exactAlgoMBox_le F_circ mInt
      (R_x + 1) (max 1 r₀) r_lb⁻¹ R_A 2 (by norm_num)
    obtain ⟨L₄, hL₄0, hL₄⟩ := vecBoxDist_exactAlgoMBox_le F_circ
      (R_x + 1) (max 1 r₀) r_lb⁻¹ R_A 2 (by norm_num)
    let hcand : ℕ → ℝ := fun k ↦ fastStepCandH (st k)
    have hcand_pos : ∀ k, 0 < hcand k := fun k ↦ fastStepCandH_pos (ht_lt1 k)
    have hcand_le : ∀ k, hcand k ≤ (5 / 4 : ℝ) * (st k).h := fun k ↦ min_le_left _ _
    have hcand_lim : Tendsto hcand atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun k ↦ (hcand_pos k).le)
        (Eventually.of_forall hcand_le) (by simpa using hh_lim.const_mul (5 / 4 : ℝ))
    have h54_ev : ∀ᶠ k in atTop, hcand k ≤ 1 := by
      filter_upwards [(Metric.tendsto_nhds.mp hcand_lim) 1 zero_lt_one] with k hk
      rw [Real.dist_eq, sub_zero, abs_of_pos (hcand_pos k)] at hk; exact hk.le
    have h1_ev : ∀ᶠ k in atTop, L₁ * (hcand k + (outOf k).u) ≤ 3 / 4 := by
      have hlim1 : Tendsto (fun k ↦ L₁ * (hcand k + (outOf k).u)) atTop (𝓝 0) := by
        simpa using (hcand_lim.add hout_u_lim).const_mul L₁
      filter_upwards [(Metric.tendsto_nhds.mp hlim1) (3 / 4 : ℝ) (by norm_num)] with k hk
      have hnn := mul_nonneg hL₁0 (add_nonneg (hcand_pos k).le (outOf k).hu_pos.le)
      have h := hk.le; rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
    set δ₂ : ℝ := min 1 ((1 / 8 : ℝ) * r_lb)
    have hδ₂ : 0 < δ₂ := lt_min zero_lt_one (by positivity)
    have h2_ev : ∀ᶠ k in atTop, L₂ * (hcand k + (outOf k).u) ≤ δ₂ := by
      have hlim2 : Tendsto (fun k ↦ L₂ * (hcand k + (outOf k).u)) atTop (𝓝 0) := by
        simpa using (hcand_lim.add hout_u_lim).const_mul L₂
      filter_upwards [(Metric.tendsto_nhds.mp hlim2) δ₂ hδ₂] with k hk
      have hnn := mul_nonneg hL₂0 (add_nonneg (hcand_pos k).le (outOf k).hu_pos.le)
      have h := hk.le; rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
    have h3_ev : ∀ᶠ k in atTop,
        L₃ * (outOf k).u + L₄ * (hcand k + L₂ * (hcand k + (outOf k).u)) ≤ 3 / 4 := by
      have hlim3 : Tendsto (fun k ↦ L₃ * (outOf k).u +
          L₄ * (hcand k + L₂ * (hcand k + (outOf k).u))) atTop (𝓝 0) := by
        simpa using (hout_u_lim.const_mul L₃).add
          ((hcand_lim.add ((hcand_lim.add hout_u_lim).const_mul L₂)).const_mul L₄)
      filter_upwards [(Metric.tendsto_nhds.mp hlim3) (3 / 4 : ℝ) (by norm_num)] with k hk
      have hnn : 0 ≤ L₃ * (outOf k).u + L₄ * (hcand k + L₂ * (hcand k + (outOf k).u)) :=
        add_nonneg (mul_nonneg hL₃0 (outOf k).hu_pos.le)
          (mul_nonneg hL₄0 (add_nonneg (hcand_pos k).le
            (mul_nonneg hL₂0 (add_nonneg (hcand_pos k).le (outOf k).hu_pos.le))))
      have h := hk.le; rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
    obtain ⟨K, hK⟩ := (h54_ev.and (h1_ev.and (h2_ev.and h3_ev))).exists_forall_of_atTop
    obtain ⟨k, hkK, hfail⟩ := hfreq K
    obtain ⟨hc1, hbd1, hbd2, hbd3⟩ := hK k hkK
    set out := outOf k
    set v := fastStepVel F_circ mInt out (st k).t
    set b := hcand k
    have hb0 : 0 ≤ b := (hcand_pos k).le
    have ht_abs : |(st k).t| ≤ 1 := by rw [abs_of_nonneg (ht_ge0 k)]; exact (ht_lt1 k).le
    have hv_bd : realInfNorm v ≤ M_v := hMv out.hu_pos out.hu_lt_one ht_abs (hout_y_bd k)
      (hout_U_bd k)
    have hX_bd : ∀ i l, complexBoxNorm (fastStepPredTM out.y v i l) ≤ R_X := by
      intro i ⟨l, hl⟩; interval_cases l
      · change complexBoxNorm (ComplexRectInterval.singleton (out.y i)) ≤ R_X
        rw [complexBoxNorm_singleton]
        exact (max_le (abs_re_le_realInfNorm out.y i) (abs_im_le_realInfNorm out.y i)).trans
          ((hout_y_bd k).trans (le_max_left _ _))
      · change complexBoxNorm (ComplexRectInterval.singleton (v i)) ≤ R_X
        rw [complexBoxNorm_singleton]
        exact (max_le (abs_re_le_realInfNorm v i) (abs_im_le_realInfNorm v i)).trans
          (hv_bd.trans (le_max_right _ _))
      · change complexBoxNorm (ComplexRectInterval.singleton 0) ≤ R_X
        rw [complexBoxNorm_singleton]
        simp only [Complex.zero_re, Complex.zero_im, abs_zero, max_self]
        exact hRx0.trans (le_max_left _ _)
      · change complexBoxNorm (ComplexRectInterval.singleton 0) ≤ R_X
        rw [complexBoxNorm_singleton]
        simp only [Complex.zero_re, Complex.zero_im, abs_zero, max_self]
        exact hRx0.trans (le_max_left _ _)
    have hX0 : ∀ i, fastStepPredTM out.y v i 0 = ComplexRectInterval.singleton (out.y i) :=
      fun _ ↦ rfl
    have hU_entry : ∀ i j, |(out.U i j).re| ≤ R_A ∧ |(out.U i j).im| ≤ R_A := fun i j ↦ by
      have hej : realInfNorm (Pi.single j (1 : ℂ) : Fin n → ℂ) ≤ 1 := by
        rw [realInfNorm_le_iff zero_le_one]; intro l; by_cases hlj : l = j <;> simp [hlj]
      have hcol := (realInfNorm_mulVec_le out.U (Pi.single j 1)).trans
        ((mul_le_of_le_one_right (realInfMatNorm_nonneg _) hej).trans (hout_U_bd k))
      have hcol_e : (out.U *ᵥ Pi.single j (1 : ℂ)) i = out.U i j := by
        simp [Matrix.mulVec_single]
      exact ⟨hcol_e ▸ (abs_re_le_realInfNorm _ i).trans hcol,
        hcol_e ▸ (abs_im_le_realInfNorm _ i).trans hcol⟩
    have hI_abs : (zeroToInterval b hb0).abs.hi ≤ 2 := by
      rw [RealInterval.abs_hi_eq_max_abs, zeroToInterval_lo, zeroToInterval_hi, abs_zero,
        abs_of_nonneg hb0, max_eq_right hb0]; linarith
    have hs_inv : out.s⁻¹ ≤ r_lb⁻¹ := inv_anti₀ hr_lb0 ((hout_s_eq k).symm ▸ hr_lb_le (k + 1))
    have halgo_out := fastStepRefineOut_algoM F_circ mInt (st k)
    have hB_norm : vecBoxNorm (algoMBox mInt out.u out.hu_pos out.hu_lt_one
        ((F_circ.specializeParam ((st k).t : ℂ)).evalBox mInt out.u out.hu_pos out.hu_lt_one)
        ((F_circ.specializeParam ((st k).t : ℂ)).evalJacBox mInt out.u out.hu_pos out.hu_lt_one)
        out.y out.s out.U) ≤ 1 / 8 :=
      (algoM_eq_true_iff mInt out.hu_pos out.hu_lt_one _ _ _ _ _ _).mp halgo_out
    have hCheck1 : vecBoxNorm (evalVecBoxTM mInt out.u out.hu_pos out.hu_lt_one
        (fastStepKTM F_circ mInt out (st k).t v b hb0) (zeroToInterval b hb0)) ≤ 7 / 8 := by
      have hk_bd := hL₁ out.hu_pos out.hu_lt_one hI_abs hI_abs ht_abs out.hs_pos (hout_s_ub k)
        hs_inv hU_entry hX0 hX_bd
      have hJ0 : (zeroToInterval b hb0).abs.hi = b := by
        rw [RealInterval.abs_hi_eq_max_abs, zeroToInterval_lo, zeroToInterval_hi, abs_zero,
          abs_of_nonneg hb0, max_eq_right hb0]
      rw [hJ0] at hk_bd
      change vecBoxNorm (evalVecBoxTM mInt out.u out.hu_pos out.hu_lt_one
        (predictorKTM F_circ mInt out.u out.hu_pos out.hu_lt_one (zeroToInterval b hb0) (st k).t
          out.s out.U (fastStepPredTM out.y v)) (zeroToInterval b hb0)) ≤ 7 / 8
      linarith
    have hJb_abs : (RealInterval.singleton b).abs.hi ≤ 2 := by
      rw [RealInterval.abs_hi_eq_max_abs, RealInterval.singleton_lo, RealInterval.singleton_hi,
        max_self, abs_of_nonneg hb0]; linarith
    have hwm := hL₂ out.hu_pos out.hu_lt_one hJb_abs hX0 hX_bd
    have hJb_hi : (RealInterval.singleton b).abs.hi = b := by
      rw [RealInterval.abs_hi_eq_max_abs, RealInterval.singleton_lo, RealInterval.singleton_hi,
        max_self, abs_of_nonneg hb0]
    rw [hJb_hi] at hwm
    have hCheck2 : vecBoxWidth (evalVecBoxTM mInt out.u out.hu_pos out.hu_lt_one
        (fastStepPredTM out.y v) (RealInterval.singleton b)) ≤ (1 / 8) * out.s := by
      have hs_lb : r_lb ≤ out.s := (hout_s_eq k).symm ▸ hr_lb_le (k + 1)
      have h1 : δ₂ ≤ (1 / 8 : ℝ) * r_lb := min_le_right _ _
      linarith [hwm.1]
    set mid := fastStepMid mInt out v b
    have hmid_dist : realInfNorm (mid - out.y) ≤ L₂ * (b + out.u) := hwm.2
    have hmid_norm : realInfNorm mid ≤ R_x + 1 := by
      have htri := realInfNorm_add_le (mid - out.y) out.y
      rw [sub_add_cancel] at htri
      have h1 : δ₂ ≤ 1 := min_le_left _ _
      linarith [hout_y_bd k]
    have hT1_abs : (RealInterval.singleton ((st k).t + b)).abs.hi ≤ 2 := by
      rw [RealInterval.abs_hi_eq_max_abs, RealInterval.singleton_lo, RealInterval.singleton_hi,
        max_self, abs_of_nonneg (by linarith [ht_ge0 k])]; linarith [ht_lt1 k]
    have hS1_abs : (RealInterval.singleton (st k).t).abs.hi ≤ 2 := by
      rw [RealInterval.abs_hi_eq_max_abs, RealInterval.singleton_lo, RealInterval.singleton_hi,
        max_self, abs_of_nonneg (ht_ge0 k)]; linarith [ht_lt1 k]
    have hd3 := hL₃ out.hu_pos out.hu_lt_one hT1_abs hT1_abs hmid_norm out.hs_pos (hout_s_ub k)
      hs_inv (hout_U_bd k)
    have hself_d : realIntervalDist (RealInterval.singleton ((st k).t + b))
        (RealInterval.singleton ((st k).t + b)) = 0 := by simp [realIntervalDist_def]
    rw [hself_d, zero_add] at hd3
    have hd4 := hL₄ hT1_abs hS1_abs hmid_norm ((hout_y_bd k).trans (by linarith))
      out.hs_pos (hout_s_ub k) hs_inv (hout_U_bd k)
    rw [realIntervalDist_singleton_shift (st k).t b hb0] at hd4
    have hexact := exactAlgoMBox_singleton_le' F_circ mInt out.hs_pos halgo_out
    have htri_box := vecBoxDist_triangle
      (algoMBox mInt out.u out.hu_pos out.hu_lt_one
        (paramEvalBox F_circ mInt out.u out.hu_pos out.hu_lt_one
          (RealInterval.singleton ((st k).t + b)))
        (paramEvalJacBox F_circ mInt out.u out.hu_pos out.hu_lt_one
          (RealInterval.singleton ((st k).t + b)))
        mid out.s out.U)
      (exactAlgoMBox F_circ (RealInterval.singleton ((st k).t + b)) mid out.s out.U)
      (exactAlgoMBox F_circ (RealInterval.singleton (st k).t) out.y out.s out.U)
    have hCheck3 : algoM mInt out.u out.hu_pos out.hu_lt_one
        (paramEvalBox F_circ mInt out.u out.hu_pos out.hu_lt_one
          (RealInterval.singleton ((st k).t + b)))
        (paramEvalJacBox F_circ mInt out.u out.hu_pos out.hu_lt_one
          (RealInterval.singleton ((st k).t + b)))
        mid out.s out.U (7 / 8) = true := by
      rw [algoM_eq_true_iff]
      have hnb := vecBoxNorm_le_add_vecBoxDist'
        (algoMBox mInt out.u out.hu_pos out.hu_lt_one
          (paramEvalBox F_circ mInt out.u out.hu_pos out.hu_lt_one
            (RealInterval.singleton ((st k).t + b)))
          (paramEvalJacBox F_circ mInt out.u out.hu_pos out.hu_lt_one
            (RealInterval.singleton ((st k).t + b)))
          mid out.s out.U)
        (exactAlgoMBox F_circ (RealInterval.singleton (st k).t) out.y out.s out.U)
      have h4_le : L₄ * (b + realInfNorm (mid - out.y)) ≤
          L₄ * (b + L₂ * (b + out.u)) := mul_le_mul_of_nonneg_left (by linarith) hL₄0
      linarith
    have hacc_true : fastStepAccepts F_circ mInt (st k).t out v b hb0 b hb0 = true :=
      (fastStepAccepts_eq_true_iff F_circ mInt (st k).t out v b hb0 b hb0).mpr
        ⟨hCheck1, hCheck2, hCheck3⟩
    rw [hfail] at hacc_true
    exact Bool.false_ne_true hacc_true
  · push Not at hr_lb
    have hstep : ∀ K : ℕ, ∀ ε : ℝ, 0 < ε →
        ∃ k : ℕ, K ≤ k ∧ (st (k + 1)).r < ε ∧ (st (k + 1)).r < (st k).r := by
      intro K ε hε; set δ : ℝ := min ε (minRSeqFast st K)
      have hex := hr_lb δ (lt_min hε (minRSeqFast_pos st K))
      set m₀ := Nat.find hex; have hm₀ : (st m₀).r < δ := Nat.find_spec hex
      have hm₀_gt : K < m₀ := lt_of_not_ge fun hle ↦
        not_lt_of_ge ((min_le_right _ _).trans (minRSeqFast_le st K m₀ hle)) hm₀
      have hmin := not_lt.mp (Nat.find_min hex (by omega : m₀ - 1 < m₀))
      rw [← Nat.sub_add_cancel (by omega : 1 ≤ m₀)] at hm₀
      exact ⟨m₀ - 1, by omega, hm₀.trans_le (min_le_left _ _), hm₀.trans_le hmin⟩
    let φ : ℕ → ℕ := Nat.rec (hstep 0 (1 / 2) (by norm_num)).choose
      (fun j prev ↦ (hstep (prev + 1) (1 / ((j : ℝ) + 3)) (by positivity)).choose)
    have hφ_spec : ∀ j : ℕ, (st (φ j + 1)).r < 1 / ((j : ℝ) + 2) ∧
        (st (φ j + 1)).r < (st (φ j)).r
      | 0 => let h0 := (hstep 0 (1 / 2) (by norm_num)).choose_spec
          ⟨h0.2.1.trans_eq (by norm_num), h0.2.2⟩
      | j + 1 => let hj := (hstep (φ j + 1) (1 / ((j : ℝ) + 3)) (by positivity)).choose_spec
          ⟨hj.2.1.trans_eq (by push_cast; ring), hj.2.2⟩
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun j ↦
      (hstep (φ j + 1) (1 / ((j : ℝ) + 3)) (by positivity)).choose_spec.1
    let out_j : ℕ → RefineOutput n := fun j ↦ outOf (φ j)
    have ht_sub := ht_lim.comp hφ_mono.tendsto_atTop
    have hr_sub : Tendsto (fun j ↦ (out_j j).s) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun j ↦ (out_j j).hs_pos.le)
        (Eventually.of_forall fun j ↦ by
          rw [hout_s_eq]
          exact (hφ_spec j).1.le.trans
            (one_div_le_one_div_of_le (by positivity) (by linarith)))
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hy_sub : Tendsto (fun j ↦ (out_j j).y) atTop (𝓝 (Z s)) := by
      have hZt : Tendsto (fun j ↦ Z (st (φ j)).t) atTop (𝓝 (Z s)) :=
        ((continuousOn_maximalCurve p ζ).continuousAt
          ((isOpen_maximalInterval p ζ).mem_nhds hsI)).tendsto.comp ht_sub
      have hd_sub : Tendsto (fun j ↦ (out_j j).y - Z (st (φ j)).t) atTop (𝓝 0) :=
        squeeze_zero_norm (a := fun j ↦ 2 * (out_j j).s) (fun j ↦ by
          have hloc := hout_y_loc (φ j)
          have h1 := (realInfNorm_equiv_pi_norm ((out_j j).y - Z (st (φ j)).t)).2
          rw [realInfNorm_sub_comm] at h1; linarith)
          (by simpa using hr_sub.const_mul 2)
      simpa using hd_sub.add hZt
    have hu_sub : Tendsto (fun j ↦ (out_j j).u) atTop (𝓝 0) :=
      hout_u_lim.comp hφ_mono.tendsto_atTop
    have hA_sub : Tendsto (fun j ↦ (out_j j).U) atTop (𝓝 (polyJac p s (Z s))⁻¹) :=
      (tendsto_paramRefinePrecond F_circ mInt (maximalCurve_regular hsI).2
        (fun j ↦ (out_j j).hu_pos) (fun j ↦ (out_j j).hu_lt_one) ht_sub hy_sub
        hu_sub).congr fun j ↦ by
          have hs_lt : (out_j j).s < (st (φ j)).r := by
            rw [hout_s_eq]; exact (hφ_spec j).2
          exact (refineBox_U_of_s_lt (F_circ.specializeParam ((st (φ j)).t : ℂ)) mInt
            (mooreBox_param_spec' F_circ (hk_track (φ j)).2.1) pos_eighth' eighth_lt_one'
            (st (φ j)).hu_pos (st (φ j)).hu_lt_one hs_lt).symm
    have hM_no : ∀ j : ℕ, algoM mInt (out_j j).u (out_j j).hu_pos (out_j j).hu_lt_one
        ((F_circ.specializeParam ((st (φ j)).t : ℂ)).evalBox mInt
          (out_j j).u (out_j j).hu_pos (out_j j).hu_lt_one)
        ((F_circ.specializeParam ((st (φ j)).t : ℂ)).evalJacBox mInt
          (out_j j).u (out_j j).hu_pos (out_j j).hu_lt_one)
        (out_j j).y (2 * (out_j j).s) (out_j j).U (1 / 8) = false := fun j ↦ by
      have hg := (refineBox_grow_max (F_circ.specializeParam ((st (φ j)).t : ℂ)) mInt
        (mooreBox_param_spec' F_circ (hk_track (φ j)).2.1) pos_eighth' eighth_lt_one'
        (st (φ j)).hu_pos (st (φ j)).hu_lt_one).2
      refine hg.resolve_left (not_lt.mpr ?_)
      have hlt : (refineBox (F_circ.specializeParam ((st (φ j)).t : ℂ)) mInt
          (mooreBox_param_spec' F_circ (hk_track (φ j)).2.1) pos_eighth' eighth_lt_one'
          (st (φ j)).hu_pos (st (φ j)).hu_lt_one).s < 1 / ((j : ℝ) + 2) := by
        have hlt0 := (hφ_spec j).1
        rw [← hout_s_eq] at hlt0
        exact hlt0
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
        (by linarith [Nat.cast_nonneg (α := ℝ) j] : (2 : ℝ) ≤ (j : ℝ) + 2)]
    exact eq21_contradiction F_circ mInt hsI (fun j ↦ (out_j j).hs_pos)
      (fun j ↦ (out_j j).hu_pos) (fun j ↦ (out_j j).hu_lt_one) ht_sub hy_sub hr_sub
      hA_sub hu_sub (fun j ↦ fastStepRefineOut_algoM F_circ mInt (st (φ j))) hM_no

end TheoremTrackFast

section Representability

/-- `trackFastStep` preserves representability over `F` of
`(x, r, A, u, t, h, T, xBase, vBase)`. -/
theorem trackFastStep_rep {n : ℕ} {F_circ : ArithCircuit (n + 1) n} {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (hF_rep : F_circ.HasRepConsts F)
    (hF_add : ∀ {a b : ℝ}, a ∈ F → b ∈ F → a + b ∈ F) {st : TrackFastState F_circ}
    (hx : IsRepComplexVecPt F st.x) (hr : st.r ∈ F) (hA : IsRepComplexMatPt F st.A)
    (hu : st.u ∈ F) (ht : st.t ∈ F) (hh : st.h ∈ F) (hT : IsRepReal F st.T)
    (hxB : IsRepComplexVecPt F st.xBase) (hvB : IsRepComplexVecPt F st.vBase) :
    let st' := trackFastStep F_circ mInt st
    IsRepComplexVecPt F st'.x ∧ st'.r ∈ F ∧ IsRepComplexMatPt F st'.A ∧ st'.u ∈ F ∧
      st'.t ∈ F ∧ st'.h ∈ F ∧ IsRepReal F st'.T ∧
      IsRepComplexVecPt F st'.xBase ∧ IsRepComplexVecPt F st'.vBase := by
  by_cases hlt : st.t < 1
  · set out := fastStepRefineOut F_circ mInt st
    obtain ⟨hy, hs, hU, hu_out⟩ := refineBox_rep mInt
      (F_circ.hasRepConsts_specializeParam hF_rep ⟨ht, mInt.zero_mem⟩)
      (mooreBox_param_spec' F_circ st.hm_t) pos_eighth' eighth_lt_one'
      st.hu_pos st.hu_lt_one hx hr hA hu
    have hv : IsRepComplexVecPt F (fastStepVel F_circ mInt out st.t) :=
      rep_tangentVel mInt out.hu_pos out.hu_lt_one hF_rep ht hy hU
    have hcand : fastStepCandH st ∈ F := by
      dsimp only [fastStepCandH]
      rcases min_choice ((5 / 4 : ℝ) * st.h) (1 - st.t) with h | h <;> rw [h]
      · exact mInt.five_quarter_mul_mem hh
      · rw [sub_eq_add_neg]; exact hF_add mInt.one_mem (mInt.neg_mem ht)
    have hhalf : fastStepCandH st / 2 ∈ F := mInt.half_mem hcand
    have hu' : min out.u (fastStepCandH st / 2) ∈ F := by
      rcases min_choice out.u (fastStepCandH st / 2) with h | h <;> rw [h]
      exacts [hu_out, hhalf]
    have hmid_rep : ∀ {b : ℝ}, b ∈ F →
        IsRepComplexVecPt F (fastStepMid mInt out (fastStepVel F_circ mInt out st.t) b) :=
      fun {b} hb ↦ by
        refine mInt.rep_boxVecMid out.hu_pos out.hu_lt_one
          (rep_evalVecBoxTM mInt out.hu_pos out.hu_lt_one
            (rep_polyPredictorTM fun i ⟨k, hk⟩ ↦ ?_) ⟨hb, hb⟩)
        interval_cases k
        · exact hy i
        · exact hv i
        · exact ⟨mInt.zero_mem, mInt.zero_mem⟩
        · exact ⟨mInt.zero_mem, mInt.zero_mem⟩
    dsimp only [trackFastStep]; rw [dite_eq_left_of_eq_true (eq_true hlt)]
    split_ifs
    · have ht' : st.t + fastStepCandH st ∈ F := hF_add ht hcand
      exact ⟨hmid_rep hcand, hs, hU, hu_out, ht', hcand, ⟨ht, ht'⟩, hy, hv⟩
    · have ht' : st.t + fastStepCandH st / 2 ∈ F := hF_add ht hhalf
      exact ⟨hmid_rep hhalf, hs, hU, hu', ht', hhalf, ⟨ht, ht'⟩, hy, hv⟩
    · exact ⟨hy, hs, hU, hu', ht, hhalf, ⟨ht, ht⟩, hy, fun _ ↦ ⟨mInt.zero_mem, mInt.zero_mem⟩⟩
  · rw [trackFastStep_of_not_lt F_circ mInt hlt]
    exact ⟨hx, hr, hA, hu, ht, hh, hT, hxB, hvB⟩

/-- `trackFastIter` preserves representability over `F` at every step `k`. -/
theorem trackFastIter_rep {n : ℕ} {F_circ : ArithCircuit (n + 1) n} {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (hF_rep : F_circ.HasRepConsts F)
    (hF_add : ∀ {a b : ℝ}, a ∈ F → b ∈ F → a + b ∈ F) {x₀} {r₀} {A₀}
    (hm₀ : IsMooreBox (polyMap F_circ.toMvPolynomial 0) (polyJac F_circ.toMvPolynomial 0)
      (7 / 8) x₀ r₀ A₀) {u₀ : ℝ} (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1)
    (hx₀ : IsRepComplexVecPt F x₀) (hr₀ : r₀ ∈ F) (hA₀ : IsRepComplexMatPt F A₀)
    (hu₀ : u₀ ∈ F) (k : ℕ) :
    let st := trackFastIter F_circ mInt hm₀ u₀ hu₀0 hu₀1 k
    IsRepComplexVecPt F st.x ∧ st.r ∈ F ∧ IsRepComplexMatPt F st.A ∧ st.u ∈ F ∧
      st.t ∈ F ∧ st.h ∈ F ∧ IsRepReal F st.T ∧
      IsRepComplexVecPt F st.xBase ∧ IsRepComplexVecPt F st.vBase := by
  induction k with
  | zero =>
    exact ⟨hx₀, hr₀, hA₀, hu₀, mInt.zero_mem, mInt.half_mem mInt.one_mem,
      ⟨mInt.zero_mem, mInt.zero_mem⟩, hx₀, fun _ ↦ ⟨mInt.zero_mem, mInt.zero_mem⟩⟩
  | succ k ih =>
    exact trackFastStep_rep mInt hF_rep hF_add ih.1 ih.2.1 ih.2.2.1 ih.2.2.2.1 ih.2.2.2.2.1
      ih.2.2.2.2.2.1 ih.2.2.2.2.2.2.1 ih.2.2.2.2.2.2.2.1 ih.2.2.2.2.2.2.2.2

end Representability

end

end Papers.arxiv_2401_17973
