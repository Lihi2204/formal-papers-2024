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

public import Papers.arxiv_2401_17973.PathTrackingContraction

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Instances.Matrix

/-!
# Path Tracking Algorithm (`algo:track`) and Correctness (`thm:track`)

Formalizes Sections 5.2 and 5.3 (`\label{algo:track}`,
`path-continuation.tex:859-1091`) of *Validated numerics for algebraic path tracking*
(`arXiv:2401.17973v1`).

## Main declarations

- `TrackState`, `TrackOutput`, `trackInitState`: state/output structures of Algorithm 3.
- `TrackInnerState`, `trackInnerLoopTerminates`: inner step-halving loop and termination.
- `trackStep`, `trackIter`, `algoTrackTerminates`, `trackOutput`: outer tracking loop.
- `lem_track`, `thm_track`: continuation invariant and termination
  iff `1 ∈ I`.
- `trackStep_rep`, `trackIter_rep`: representability preservation over `F`.

## Formalization Notes

None.
-/

public section

open Filter Metric NumericalAnalysis Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2401_17973

noncomputable section

section StateAndOutput

private lemma polyJac_specializeParam_eq {n : ℕ} (F_circ : ArithCircuit (n + 1) n)
    (t : ℝ) (z : Fin n → ℂ) :
    TauCeti.jacobiMatrixAt (F_circ.specializeParam (t : ℂ)).toMvPolynomial z =
      polyJac F_circ.toMvPolynomial t z := by
  ext i j; rw [ArithCircuit.jacobiMatrixAt_specializeParam, polyJac_circuit_eq]

private lemma mooreBox_param_spec {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {t r : ℝ}
    {x : Fin n → ℂ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsMooreBox (polyMap F_circ.toMvPolynomial t) (polyJac F_circ.toMvPolynomial t)
      (7 / 8) x r A) :
    IsMooreBox (F_circ.specializeParam (t : ℂ)).eval
      (fun z ↦ TauCeti.jacobiMatrixAt (F_circ.specializeParam (t : ℂ)).toMvPolynomial z)
      (7 / 8) x r A := by
  have heq1 : (F_circ.specializeParam (t : ℂ)).eval = polyMap F_circ.toMvPolynomial t := by
    ext z i; rw [ArithCircuit.eval_specializeParam, polyMap_circuit_eq]
  rwa [heq1, funext (polyJac_specializeParam_eq F_circ t)]

private lemma paramEvalBox_singleton_fn {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (t : ℝ) :
    paramEvalBox F_circ mInt u hu0 hu1 (RealInterval.singleton t) =
      (F_circ.specializeParam (t : ℂ)).evalBox mInt u hu0 hu1 :=
  funext fun X ↦ paramEvalBox_singleton F_circ mInt u hu0 hu1 t X

private lemma paramEvalJacBox_singleton_fn {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (t : ℝ) :
    paramEvalJacBox F_circ mInt u hu0 hu1 (RealInterval.singleton t) =
      (F_circ.specializeParam (t : ℂ)).evalJacBox mInt u hu0 hu1 :=
  funext fun X ↦ paramEvalJacBox_singleton F_circ mInt u hu0 hu1 t X

private lemma pos_eighth : (0 : ℝ) < 1 / 8 := by norm_num
private lemma eighth_lt_one : (1 / 8 : ℝ) < 1 := by norm_num

/-- Working state of Algorithm 3 (`\label{algo:track}`, `path-continuation.tex:868-877`),
bundling current parameter `t`, step size `h`, `(7/8)`-Moore box `(x, r, A)`, working unit
roundoff `u ∈ (0, 1)`, and certified continuation interval `T ∋ t`. -/
structure TrackState {n : ℕ} (F_circ : ArithCircuit (n + 1) n) where
  /-- Current parameter value `t ∈ ℝ`. -/ t : ℝ
  /-- Current step size `h > 0`. -/ h : ℝ
  /-- Current Moore box center `x ∈ ℂ^n`. -/ x : Fin n → ℂ
  /-- Current Moore box radius `r > 0`. -/ r : ℝ
  /-- Current approximate inverse Jacobian `A ∈ ℂ^{n×n}`. -/ A : Matrix (Fin n) (Fin n) ℂ
  /-- Current working unit roundoff `u ∈ (0, 1)`. -/ u : ℝ
  /-- Certified parameter interval `T` ending at `t`. -/ T : RealInterval
  /-- Step-size positivity `0 < h`. -/ hh_pos : 0 < h
  /-- Radius positivity `0 < r`. -/ hr_pos : 0 < r
  /-- Unit roundoff positivity `0 < u`. -/ hu_pos : 0 < u
  /-- Unit roundoff upper bound `u < 1`. -/ hu_lt_one : u < 1
  /-- Current parameter `t` belongs to `T`. -/ ht_mem : T.mem t
  /-- Upper endpoint of `T` equals `t`. -/ hT_hi : T.hi = t
  /-- `(x, r, A)` is a `(7/8)`-Moore box for `F_τ` for every `τ ∈ T`. -/
  hm_T : ∀ τ : ℝ, T.mem τ → IsMooreBox (polyMap F_circ.toMvPolynomial τ)
    (polyJac F_circ.toMvPolynomial τ) (7 / 8) x r A

/-- Output `(x, r, A, u, T)` returned by Algorithm 3. -/
structure TrackOutput (n : ℕ) where
  /-- Output box center `x ∈ ℂ^n`. -/ x : Fin n → ℂ
  /-- Output box radius `r > 0`. -/ r : ℝ
  /-- Output approximate inverse Jacobian `A ∈ ℂ^{n×n}`. -/ A : Matrix (Fin n) (Fin n) ℂ
  /-- Final working unit roundoff `u ∈ (0, 1)`. -/ u : ℝ
  /-- Final certified parameter interval `T`. -/ T : RealInterval
  /-- Radius positivity `0 < r`. -/ hr_pos : 0 < r
  /-- Unit roundoff positivity `0 < u`. -/ hu_pos : 0 < u
  /-- Unit roundoff upper bound `u < 1`. -/ hu_lt_one : u < 1

/-- Initial state of `algo:track` (`t = 0`, `h = 1`, `T = [0, 0]`,
`path-continuation.tex:868`). -/
def trackInitState {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {x₀} {r₀} {A₀}
    (hm₀ : IsMooreBox (polyMap F_circ.toMvPolynomial 0) (polyJac F_circ.toMvPolynomial 0)
      (7 / 8) x₀ r₀ A₀) (u₀ : ℝ) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) : TrackState F_circ where
  t := 0; h := 1; x := x₀; r := r₀; A := A₀; u := u₀; T := RealInterval.singleton 0
  hh_pos := zero_lt_one; hr_pos := hm₀.2.2.1; hu_pos := hu₀0; hu_lt_one := hu₀1
  ht_mem := (RealInterval.mem_singleton 0 0).mpr rfl; hT_hi := rfl
  hm_T := fun _ hτ ↦ by rw [(RealInterval.mem_singleton 0 _).mp hτ]; exact hm₀

/-- Initial parameter `t` of `trackInitState`. -/
@[simp] theorem trackInitState_t {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {x₀} {r₀} {A₀}
    (hm₀ : IsMooreBox (polyMap F_circ.toMvPolynomial 0) (polyJac F_circ.toMvPolynomial 0)
      (7 / 8) x₀ r₀ A₀) (u₀ : ℝ) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    (trackInitState F_circ hm₀ u₀ hu₀0 hu₀1).t = 0 := by dsimp only [trackInitState]

/-- Initial step size `h` of `trackInitState`. -/
@[simp] theorem trackInitState_h {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {x₀} {r₀} {A₀}
    (hm₀ : IsMooreBox (polyMap F_circ.toMvPolynomial 0) (polyJac F_circ.toMvPolynomial 0)
      (7 / 8) x₀ r₀ A₀) (u₀ : ℝ) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    (trackInitState F_circ hm₀ u₀ hu₀0 hu₀1).h = 1 := by dsimp only [trackInitState]

/-- Initial center `x` of `trackInitState`. -/
@[simp] theorem trackInitState_x {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {x₀} {r₀} {A₀}
    (hm₀ : IsMooreBox (polyMap F_circ.toMvPolynomial 0) (polyJac F_circ.toMvPolynomial 0)
      (7 / 8) x₀ r₀ A₀) (u₀ : ℝ) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    (trackInitState F_circ hm₀ u₀ hu₀0 hu₀1).x = x₀ := by dsimp only [trackInitState]

/-- Initial radius `r` of `trackInitState`. -/
@[simp] theorem trackInitState_r {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {x₀} {r₀} {A₀}
    (hm₀ : IsMooreBox (polyMap F_circ.toMvPolynomial 0) (polyJac F_circ.toMvPolynomial 0)
      (7 / 8) x₀ r₀ A₀) (u₀ : ℝ) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    (trackInitState F_circ hm₀ u₀ hu₀0 hu₀1).r = r₀ := by dsimp only [trackInitState]

/-- Initial preconditioner `A` of `trackInitState`. -/
@[simp] theorem trackInitState_A {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {x₀} {r₀} {A₀}
    (hm₀ : IsMooreBox (polyMap F_circ.toMvPolynomial 0) (polyJac F_circ.toMvPolynomial 0)
      (7 / 8) x₀ r₀ A₀) (u₀ : ℝ) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    (trackInitState F_circ hm₀ u₀ hu₀0 hu₀1).A = A₀ := by dsimp only [trackInitState]

/-- Initial working roundoff `u` of `trackInitState`. -/
@[simp] theorem trackInitState_u {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {x₀} {r₀} {A₀}
    (hm₀ : IsMooreBox (polyMap F_circ.toMvPolynomial 0) (polyJac F_circ.toMvPolynomial 0)
      (7 / 8) x₀ r₀ A₀) (u₀ : ℝ) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    (trackInitState F_circ hm₀ u₀ hu₀0 hu₀1).u = u₀ := by dsimp only [trackInitState]

/-- Initial parameter interval `T` of `trackInitState`. -/
@[simp] theorem trackInitState_T {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {x₀} {r₀} {A₀}
    (hm₀ : IsMooreBox (polyMap F_circ.toMvPolynomial 0) (polyJac F_circ.toMvPolynomial 0)
      (7 / 8) x₀ r₀ A₀) (u₀ : ℝ) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    (trackInitState F_circ hm₀ u₀ hu₀0 hu₀1).T = RealInterval.singleton 0 := by
  dsimp only [trackInitState]

end StateAndOutput

section InnerLoop

/-- Working state `(h, u)` of the inner step-halving loop in `algo:track`
(`path-continuation.tex:871-875`). -/
structure TrackInnerState where
  /-- Current candidate step size `h > 0`. -/ h : ℝ
  /-- Current working unit roundoff `u ∈ (0, 1)`. -/ u : ℝ
  /-- Step-size positivity `0 < h`. -/ hh_pos : 0 < h
  /-- Unit roundoff positivity `0 < u`. -/ hu_pos : 0 < u
  /-- Unit roundoff upper bound `u < 1`. -/ hu_lt_one : u < 1

/-- Initial inner-loop state `(2 * h₀, u₀)` (`path-continuation.tex:871`). -/
def trackInnerInit (h₀ u₀ : ℝ) (hh₀ : 0 < h₀) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    TrackInnerState :=
  ⟨2 * h₀, u₀, mul_pos zero_lt_two hh₀, hu₀0, hu₀1⟩

/-- Initial step size of `trackInnerInit`. -/
@[simp] theorem trackInnerInit_h (h₀ u₀ : ℝ) (hh₀ : 0 < h₀) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    (trackInnerInit h₀ u₀ hh₀ hu₀0 hu₀1).h = 2 * h₀ := by dsimp only [trackInnerInit]

/-- Initial roundoff of `trackInnerInit`. -/
@[simp] theorem trackInnerInit_u (h₀ u₀ : ℝ) (hh₀ : 0 < h₀) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    (trackInnerInit h₀ u₀ hh₀ hu₀0 hu₀1).u = u₀ := by dsimp only [trackInnerInit]

/-- One inner-loop body iteration (`path-continuation.tex:873-875`): halves `h` to `h' = h / 2`,
and when `h' < u` updates `u` to `h' / 2` (so `u' ≤ h'`). -/
def trackInnerStep (s : TrackInnerState) : TrackInnerState :=
  let h' := s.h / 2
  let u' := if h' < s.u then h' / 2 else s.u
  have hh' : 0 < h' := half_pos s.hh_pos
  ⟨h', u', hh', by dsimp only [u']; split_ifs; exacts [half_pos hh', s.hu_pos], by
    dsimp only [u']; split_ifs with hlt
    exacts [lt_trans (half_lt_self hh') (hlt.trans s.hu_lt_one), s.hu_lt_one]⟩

/-- Step size of `trackInnerStep` halves. -/
@[simp] theorem trackInnerStep_h (s : TrackInnerState) :
    (trackInnerStep s).h = s.h / 2 := by dsimp only [trackInnerStep]

/-- Roundoff formula of `trackInnerStep`. -/
@[simp] theorem trackInnerStep_u (s : TrackInnerState) :
    (trackInnerStep s).u = if s.h / 2 < s.u then (s.h / 2) / 2 else s.u := by
  dsimp only [trackInnerStep]

/-- After one `trackInnerStep`, `u' ≤ h'`. -/
theorem trackInnerStep_u_le_h (s : TrackInnerState) :
    (trackInnerStep s).u ≤ (trackInnerStep s).h := by
  rw [trackInnerStep_u, trackInnerStep_h]; split_ifs with hlt
  exacts [(half_lt_self (half_pos s.hh_pos)).le, not_lt.mp hlt]

/-- `trackInnerStep` never increases `u`. -/
theorem trackInnerStep_u_le (s : TrackInnerState) : (trackInnerStep s).u ≤ s.u := by
  rw [trackInnerStep_u]; split_ifs with hlt
  exacts [(half_lt_self (half_pos s.hh_pos)).le.trans hlt.le, le_rfl]

/-- `trackInnerStep` preserves representability of `(h, u)` over `F`. -/
theorem trackInnerStep_rep {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {s : TrackInnerState}
    (hh : s.h ∈ F) (hu : s.u ∈ F) :
    (trackInnerStep s).h ∈ F ∧ (trackInnerStep s).u ∈ F := by
  have hh' := mInt.half_mem hh
  refine ⟨hh', ?_⟩; rw [trackInnerStep_u]; split_ifs; exacts [mInt.half_mem hh', hu]

/-- Iterated inner-loop state after `m` step halvings. -/
def trackInnerIter (s₀ : TrackInnerState) : ℕ → TrackInnerState
  | 0 => s₀
  | m + 1 => trackInnerStep (trackInnerIter s₀ m)

/-- Base step `m = 0` of `trackInnerIter`. -/
@[simp] theorem trackInnerIter_zero (s₀ : TrackInnerState) :
    trackInnerIter s₀ 0 = s₀ := by simp [trackInnerIter]

/-- Step equation `m + 1` of `trackInnerIter`. -/
@[simp] theorem trackInnerIter_succ (s₀ : TrackInnerState) (m : ℕ) :
    trackInnerIter s₀ (m + 1) = trackInnerStep (trackInnerIter s₀ m) := by simp [trackInnerIter]

/-- Closed-form step size along `trackInnerIter`. -/
theorem trackInnerIter_h (s₀ : TrackInnerState) (m : ℕ) :
    (trackInnerIter s₀ m).h = s₀.h * (1 / 2 : ℝ) ^ m := by
  induction m with | zero => simp | succ m ih =>
    rw [trackInnerIter_succ, trackInnerStep_h, ih, pow_succ]; ring

/-- Step size along `trackInnerIter` is bounded by `s₀.h`. -/
theorem trackInnerIter_h_le (s₀ : TrackInnerState) (m : ℕ) : (trackInnerIter s₀ m).h ≤ s₀.h := by
  rw [trackInnerIter_h]
  exact mul_le_of_le_one_right s₀.hh_pos.le (pow_le_one₀ (by norm_num) (by norm_num))

/-- Working roundoff along `trackInnerIter` never exceeds `s₀.u`. -/
theorem trackInnerIter_u_le (s₀ : TrackInnerState) (m : ℕ) :
    (trackInnerIter s₀ m).u ≤ s₀.u := by
  induction m with | zero => simp | succ m ih => exact (trackInnerStep_u_le _).trans ih

/-- At every step `m ≥ 1` of `trackInnerIter`, `u ≤ h`. -/
theorem trackInnerIter_u_le_h_of_pos (s₀ : TrackInnerState) {m : ℕ} (hm : 0 < m) :
    (trackInnerIter s₀ m).u ≤ (trackInnerIter s₀ m).h := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  exact trackInnerStep_u_le_h (trackInnerIter s₀ k)

/-- `trackInnerIter` preserves representability of `(h, u)` over `F`. -/
theorem trackInnerIter_rep {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {s₀ : TrackInnerState}
    (hh : s₀.h ∈ F) (hu : s₀.u ∈ F) (m : ℕ) :
    (trackInnerIter s₀ m).h ∈ F ∧ (trackInnerIter s₀ m).u ∈ F := by
  induction m with | zero => exact ⟨hh, hu⟩ | succ m ih => exact trackInnerStep_rep mInt ih.1 ih.2

/-- Inner-loop stopping test `M(□F_T, □dF_T, out.y, out.s, out.U, 7/8)` on `T = [t, t + s.h]`
(`path-continuation.tex:872`). -/
def trackInnerCond {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (t : ℝ) (out : RefineOutput n)
    (s : TrackInnerState) : Bool :=
  let T : RealInterval := ⟨t, t + s.h, by linarith [s.hh_pos]⟩
  algoM mInt s.u s.hu_pos s.hu_lt_one (paramEvalBox F_circ mInt s.u s.hu_pos s.hu_lt_one T)
    (paramEvalJacBox F_circ mInt s.u s.hu_pos s.hu_lt_one T) out.y out.s out.U (7 / 8)

/-- Equivalence between `trackInnerCond ... = true` and `algoM ... = true`. -/
theorem trackInnerCond_eq_true_iff {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (t : ℝ) (out : RefineOutput n) (s : TrackInnerState) :
    trackInnerCond F_circ mInt t out s = true ↔
      algoM mInt s.u s.hu_pos s.hu_lt_one
        (paramEvalBox F_circ mInt s.u s.hu_pos s.hu_lt_one ⟨t, t + s.h, by linarith [s.hh_pos]⟩)
        (paramEvalJacBox F_circ mInt s.u s.hu_pos s.hu_lt_one
          ⟨t, t + s.h, by linarith [s.hh_pos]⟩) out.y out.s out.U (7 / 8) = true := Iff.rfl

/-- Equivalence between `trackInnerCond ... = false` and `algoM ... = false`. -/
theorem trackInnerCond_eq_false_iff {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (t : ℝ) (out : RefineOutput n) (s : TrackInnerState) :
    trackInnerCond F_circ mInt t out s = false ↔
      algoM mInt s.u s.hu_pos s.hu_lt_one
        (paramEvalBox F_circ mInt s.u s.hu_pos s.hu_lt_one ⟨t, t + s.h, by linarith [s.hh_pos]⟩)
        (paramEvalJacBox F_circ mInt s.u s.hu_pos s.hu_lt_one
          ⟨t, t + s.h, by linarith [s.hh_pos]⟩) out.y out.s out.U (7 / 8) = false := Iff.rfl

private lemma realIntervalDist_abs_hi_le' {P Q : RealInterval} :
    P.abs.hi ≤ Q.abs.hi + realIntervalDist P Q := by
  rw [RealInterval.abs_hi_eq_max_abs, realIntervalDist_def]
  exact max_le
    (by linarith [abs_sub_abs_le_abs_sub P.lo Q.lo, RealInterval.abs_le_of_mem Q.mem_lo,
      le_max_left |P.lo - Q.lo| |P.hi - Q.hi|])
    (by linarith [abs_sub_abs_le_abs_sub P.hi Q.hi, RealInterval.abs_le_of_mem Q.mem_hi,
      le_max_right |P.lo - Q.lo| |P.hi - Q.hi|])

private lemma vecBoxNorm_le_add_vecBoxDist {n : ℕ} (X Y : Fin n → ComplexRectInterval) :
    vecBoxNorm X ≤ vecBoxNorm Y + vecBoxDist X Y := by
  rw [vecBoxNorm_le_iff (add_nonneg (vecBoxNorm_nonneg Y) (vecBoxDist_nonneg X Y))]; intro i
  have hY := (vecBoxNorm_le_iff (vecBoxNorm_nonneg Y)).mp le_rfl i
  have hd := (vecBoxDist_le_iff (vecBoxDist_nonneg X Y)).mp le_rfl i
  exact ⟨realIntervalDist_abs_hi_le'.trans (add_le_add hY.1 hd.1),
    realIntervalDist_abs_hi_le'.trans (add_le_add hY.2 hd.2)⟩

private lemma realIntervalDist_Icc_singleton_left (a δ : ℝ) (hδ : 0 ≤ δ) :
    realIntervalDist ⟨a, a + δ, by linarith⟩ (RealInterval.singleton a) = δ := by
  rw [realIntervalDist_def, RealInterval.singleton_lo, RealInterval.singleton_hi,
    sub_self, abs_zero, add_sub_cancel_left, abs_of_nonneg hδ, max_eq_right hδ]

private lemma realInterval_abs_hi_add_le (a δ : ℝ) (hδ : 0 ≤ δ) :
    (⟨a, a + δ, by linarith⟩ : RealInterval).abs.hi ≤ |a| + δ := by
  rw [RealInterval.abs_hi_eq_max_abs]
  exact max_le (le_add_of_nonneg_right hδ) ((abs_add_le a δ).trans_eq (by rw [abs_of_nonneg hδ]))

private lemma realInterval_singleton_abs_hi (a : ℝ) :
    (RealInterval.singleton a).abs.hi = |a| := by
  rw [RealInterval.abs_hi_eq_max_abs, RealInterval.singleton_lo, RealInterval.singleton_hi,
    max_self]

private lemma exactAlgoMBox_singleton_le {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {t u r τ : ℝ} {hu0 : 0 < u} {hu1 : u < 1} (hr : 0 < r)
    {x : Fin n → ℂ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hM : algoM mInt u hu0 hu1 ((F_circ.specializeParam (t : ℂ)).evalBox mInt u hu0 hu1)
      ((F_circ.specializeParam (t : ℂ)).evalJacBox mInt u hu0 hu1) x r A τ = true) :
    vecBoxNorm (exactAlgoMBox F_circ (RealInterval.singleton t) x r A) ≤ τ := by
  refine (vecBoxNorm_exactAlgoMBox_le F_circ mInt hu0 hu1 _ x hr A).trans ?_
  rw [paramEvalBox_singleton_fn, paramEvalJacBox_singleton_fn]
  exact (algoM_eq_true_iff mInt hu0 hu1 _ _ _ _ _ _).mp hM

/-- Termination of the inner step-halving loop (`path-continuation.tex:970-984`): since `out`
already passes `algoM` at `t` with contraction `1/8`, shrinking `h` and `u` to `0` ensures
`algoM` at `T = [t, t + h_m]` eventually succeeds with contraction `7/8`. -/
theorem trackInnerLoopTerminates {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {t : ℝ} {out : RefineOutput n}
    (hM : algoM mInt out.u out.hu_pos out.hu_lt_one
      ((F_circ.specializeParam (t : ℂ)).evalBox mInt out.u out.hu_pos out.hu_lt_one)
      ((F_circ.specializeParam (t : ℂ)).evalJacBox mInt out.u out.hu_pos out.hu_lt_one)
      out.y out.s out.U (1 / 8) = true)
    {h₀ u₀ : ℝ} (hh₀ : 0 < h₀) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    ∃ m : ℕ, trackInnerCond F_circ mInt t out
      (trackInnerIter (trackInnerInit h₀ u₀ hh₀ hu₀0 hu₀1) m) = true := by
  set s₀ := trackInnerInit h₀ u₀ hh₀ hu₀0 hu₀1; set S := RealInterval.singleton t
  have hexact : vecBoxNorm (exactAlgoMBox F_circ S out.y out.s out.U) ≤ 1 / 8 :=
    exactAlgoMBox_singleton_le F_circ mInt out.hs_pos hM
  set H₀ : ℝ := |t| + 2 * h₀
  obtain ⟨L, hL0, hdist⟩ := vecBoxDist_algoMBox_exactAlgoMBox_le F_circ mInt
    (realInfNorm out.y) out.s out.s⁻¹ (realInfMatNorm out.U) H₀ (by dsimp [H₀]; positivity)
  have hh_lim : Tendsto (fun m ↦ (trackInnerIter s₀ m).h) atTop (𝓝 0) := by
    simpa [trackInnerIter_h] using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).const_mul s₀.h
  have hu_lim : Tendsto (fun m ↦ (trackInnerIter s₀ m).u) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun m ↦ (trackInnerIter s₀ m).hu_pos.le)
      (eventually_ge_atTop 1 |>.mono fun _ hm ↦ trackInnerIter_u_le_h_of_pos s₀ hm) hh_lim
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp
    (by simpa using (hh_lim.add hu_lim).const_mul L) (3 / 4 : ℝ) (by norm_num)
  set sm := trackInnerIter s₀ m
  have hm_bd : L * (sm.h + sm.u) ≤ 3 / 4 := by
    have hnn := mul_nonneg hL0 (add_nonneg sm.hh_pos.le sm.hu_pos.le)
    have hm' := (hm m le_rfl).le; rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hm'
  set Tm : RealInterval := ⟨t, t + sm.h, by linarith [sm.hh_pos]⟩
  have hTm_abs : Tm.abs.hi ≤ H₀ := (realInterval_abs_hi_add_le t sm.h sm.hh_pos.le).trans
    (by dsimp [H₀]; linarith [trackInnerIter_h_le s₀ m, trackInnerInit_h h₀ u₀ hh₀ hu₀0 hu₀1])
  have hS_abs : S.abs.hi ≤ H₀ := by rw [realInterval_singleton_abs_hi]; dsimp [H₀]; linarith
  have hd_bd := hdist sm.hu_pos sm.hu_lt_one hTm_abs hS_abs le_rfl out.hs_pos le_rfl le_rfl le_rfl
  rw [realIntervalDist_Icc_singleton_left t sm.h sm.hh_pos.le] at hd_bd
  refine ⟨m, (trackInnerCond_eq_true_iff F_circ mInt t out sm).mpr
    ((algoM_eq_true_iff mInt sm.hu_pos sm.hu_lt_one _ _ _ _ _ _).mpr ?_)⟩
  exact (vecBoxNorm_le_add_vecBoxDist _ (exactAlgoMBox F_circ S out.y out.s out.U)).trans
    (by linarith)

/-- Stopping step index of the inner loop of `algo:track`. -/
def trackInnerStopStep {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {t : ℝ} {out : RefineOutput n}
    (hM : algoM mInt out.u out.hu_pos out.hu_lt_one
      ((F_circ.specializeParam (t : ℂ)).evalBox mInt out.u out.hu_pos out.hu_lt_one)
      ((F_circ.specializeParam (t : ℂ)).evalJacBox mInt out.u out.hu_pos out.hu_lt_one)
      out.y out.s out.U (1 / 8) = true)
    {h₀ u₀ : ℝ} (hh₀ : 0 < h₀) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) : ℕ := by
  classical
  exact Nat.find (trackInnerLoopTerminates F_circ mInt hM hh₀ hu₀0 hu₀1)

end InnerLoop

section OuterLoop

/-- Refined `(1/8)`-Moore box output in Line 870 of Algorithm 3. -/
def trackStepRefineOut {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (st : TrackState F_circ) : RefineOutput n :=
  refineBox (F_circ.specializeParam (st.t : ℂ)) mInt
    (mooreBox_param_spec F_circ (st.hm_T st.t st.ht_mem)) pos_eighth eighth_lt_one
    st.hu_pos st.hu_lt_one

private lemma trackStep_out_algoM {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (st : TrackState F_circ) :
    let out := trackStepRefineOut F_circ mInt st
    algoM mInt out.u out.hu_pos out.hu_lt_one
      ((F_circ.specializeParam (st.t : ℂ)).evalBox mInt out.u out.hu_pos out.hu_lt_one)
      ((F_circ.specializeParam (st.t : ℂ)).evalJacBox mInt out.u out.hu_pos out.hu_lt_one)
      out.y out.s out.U (1 / 8) = true :=
  refineBox_algoM (F_circ.specializeParam (st.t : ℂ)) mInt
    (mooreBox_param_spec F_circ (st.hm_T st.t st.ht_mem)) pos_eighth eighth_lt_one
    st.hu_pos st.hu_lt_one

/-- Number of inner-loop step halvings executed by `trackStep`. -/
def trackStepInnerCount {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (st : TrackState F_circ) : ℕ :=
  let out := trackStepRefineOut F_circ mInt st
  trackInnerStopStep F_circ mInt (trackStep_out_algoM F_circ mInt st)
    st.hh_pos out.hu_pos out.hu_lt_one

/-- One outer-loop iteration of Algorithm 3 (`\label{algo:track}`,
`path-continuation.tex:870-876`). -/
def trackStep {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (st : TrackState F_circ) : TrackState F_circ :=
  let out := trackStepRefineOut F_circ mInt st
  let s_end := trackInnerIter (trackInnerInit st.h out.u st.hh_pos out.hu_pos out.hu_lt_one)
    (trackStepInnerCount F_circ mInt st)
  let T' : RealInterval := ⟨st.t, st.t + s_end.h, by linarith [s_end.hh_pos]⟩
  have hm_spec : algoM mInt s_end.u s_end.hu_pos s_end.hu_lt_one
      (paramEvalBox F_circ mInt s_end.u s_end.hu_pos s_end.hu_lt_one T')
      (paramEvalJacBox F_circ mInt s_end.u s_end.hu_pos s_end.hu_lt_one T')
      out.y out.s out.U (7 / 8) = true := by
    classical
    exact (trackInnerCond_eq_true_iff F_circ mInt st.t out s_end).mp
      (Nat.find_spec (trackInnerLoopTerminates F_circ mInt (trackStep_out_algoM F_circ mInt st)
        st.hh_pos out.hu_pos out.hu_lt_one))
  ⟨st.t + s_end.h, s_end.h, out.y, out.s, out.U, s_end.u, T', s_end.hh_pos, out.hs_pos,
    s_end.hu_pos, s_end.hu_lt_one, ⟨by linarith [s_end.hh_pos], le_rfl⟩, rfl,
    lem_moore_param F_circ mInt s_end.hu_pos s_end.hu_lt_one (by norm_num) (by norm_num)
      out.hs_pos hm_spec⟩

/-- Center `x` after `trackStep` equals `(trackStepRefineOut ...).y`. -/
@[simp] theorem trackStep_x {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (st : TrackState F_circ) :
    (trackStep F_circ mInt st).x = (trackStepRefineOut F_circ mInt st).y := by
  dsimp only [trackStep]

/-- Radius `r` after `trackStep` equals `(trackStepRefineOut ...).s`. -/
@[simp] theorem trackStep_r {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (st : TrackState F_circ) :
    (trackStep F_circ mInt st).r = (trackStepRefineOut F_circ mInt st).s := by
  dsimp only [trackStep]

/-- Preconditioner `A` after `trackStep` equals `(trackStepRefineOut ...).U`. -/
@[simp] theorem trackStep_A {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (st : TrackState F_circ) :
    (trackStep F_circ mInt st).A = (trackStepRefineOut F_circ mInt st).U := by
  dsimp only [trackStep]

/-- Parameter `t` after `trackStep` advances by `h' = (trackStep ...).h`. -/
theorem trackStep_t {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (st : TrackState F_circ) :
    (trackStep F_circ mInt st).t = st.t + (trackStep F_circ mInt st).h := by
  dsimp only [trackStep]

/-- Certified interval `T` after `trackStep` is `[st.t, st.t + h']`. -/
theorem trackStep_T {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (st : TrackState F_circ) :
    (trackStep F_circ mInt st).T = ⟨st.t, st.t + (trackStep F_circ mInt st).h,
      by linarith [(trackStep F_circ mInt st).hh_pos]⟩ := by dsimp only [trackStep]

/-- Lower endpoint of `(trackStep ...).T` is `st.t`. -/
@[simp] theorem trackStep_T_lo {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (st : TrackState F_circ) :
    (trackStep F_circ mInt st).T.lo = st.t := by dsimp only [trackStep]

/-- Upper endpoint of `(trackStep ...).T` is `st.t + h'`. -/
@[simp] theorem trackStep_T_hi {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (st : TrackState F_circ) :
    (trackStep F_circ mInt st).T.hi = st.t + (trackStep F_circ mInt st).h := by
  dsimp only [trackStep]

/-- Final roundoff after `trackStep` is bounded by the refined roundoff `out.u`. -/
theorem trackStep_u_le_out {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (st : TrackState F_circ) :
    (trackStep F_circ mInt st).u ≤ (trackStepRefineOut F_circ mInt st).u :=
  trackInnerIter_u_le _ _

/-- `trackStep` never increases the working unit roundoff `u`. -/
theorem trackStep_u_le {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (st : TrackState F_circ) :
    (trackStep F_circ mInt st).u ≤ st.u :=
  (trackStep_u_le_out F_circ mInt st).trans
    (refineBox_u_bounds (F_circ.specializeParam (st.t : ℂ)) mInt
      (mooreBox_param_spec F_circ (st.hm_T st.t st.ht_mem)) pos_eighth eighth_lt_one
      st.hu_pos st.hu_lt_one).2.2

/-- Radius after `trackStep` is bounded by `max 1 st.r`. -/
theorem trackStep_r_le {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (st : TrackState F_circ) :
    (trackStep F_circ mInt st).r ≤ max 1 st.r :=
  (refineBox_grow_max (F_circ.specializeParam (st.t : ℂ)) mInt
    (mooreBox_param_spec F_circ (st.hm_T st.t st.ht_mem)) pos_eighth eighth_lt_one
    st.hu_pos st.hu_lt_one).1

/-- The refined triple `(st'.x, st'.r, st'.A)` passes `algoM` at `t = st.t` with `τ = 1 / 8`
at roundoff `(trackStepRefineOut F_circ mInt st).u`. -/
theorem trackStep_algoM {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (st : TrackState F_circ) :
    let out := trackStepRefineOut F_circ mInt st
    algoM mInt out.u out.hu_pos out.hu_lt_one
      ((F_circ.specializeParam (st.t : ℂ)).evalBox mInt out.u out.hu_pos out.hu_lt_one)
      ((F_circ.specializeParam (st.t : ℂ)).evalJacBox mInt out.u out.hu_pos out.hu_lt_one)
      (trackStep F_circ mInt st).x (trackStep F_circ mInt st).r
      (trackStep F_circ mInt st).A (1 / 8) = true :=
  trackStep_out_algoM F_circ mInt st

/-- Grow-loop stopping disjunction at `trackStep`. -/
theorem trackStep_grow_max {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (st : TrackState F_circ) :
    let out := trackStepRefineOut F_circ mInt st
    let st' := trackStep F_circ mInt st
    st'.r ≤ max 1 st.r ∧ (1 < 2 * st'.r ∨
      algoM mInt out.u out.hu_pos out.hu_lt_one
        ((F_circ.specializeParam (st.t : ℂ)).evalBox mInt out.u out.hu_pos out.hu_lt_one)
        ((F_circ.specializeParam (st.t : ℂ)).evalJacBox mInt out.u out.hu_pos out.hu_lt_one)
        st'.x (2 * st'.r) st'.A (1 / 8) = false) :=
  refineBox_grow_max (F_circ.specializeParam (st.t : ℂ)) mInt
    (mooreBox_param_spec F_circ (st.hm_T st.t st.ht_mem)) pos_eighth eighth_lt_one
    st.hu_pos st.hu_lt_one

/-- Whenever `(trackStep F_circ mInt st).r < st.r`, the preconditioner `st'.A` was freshly
computed via `refinePrecond` at `(st.t, out.u, st'.x)`. -/
theorem trackStep_U_of_s_lt {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (st : TrackState F_circ)
    (hr : (trackStep F_circ mInt st).r < st.r) :
    let out := trackStepRefineOut F_circ mInt st
    let st' := trackStep F_circ mInt st
    st'.A = refinePrecond (F_circ.specializeParam (st.t : ℂ)) mInt
      out.u out.hu_pos out.hu_lt_one st'.x :=
  refineBox_U_of_s_lt (F_circ.specializeParam (st.t : ℂ)) mInt
    (mooreBox_param_spec F_circ (st.hm_T st.t st.ht_mem)) pos_eighth eighth_lt_one
    st.hu_pos st.hu_lt_one hr

/-- Step size after `trackStep` is at most `2 * st.h`. -/
theorem trackStep_h_le {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (st : TrackState F_circ) :
    (trackStep F_circ mInt st).h ≤ 2 * st.h := trackInnerIter_h_le _ _

/-- Whenever `h' < 2 * st.h`, the inner loop ran at least one halving step, so `u' ≤ h'`. -/
theorem trackStep_u_drop {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (st : TrackState F_circ)
    (hlt : (trackStep F_circ mInt st).h < 2 * st.h) :
    (trackStep F_circ mInt st).u ≤ (trackStep F_circ mInt st).h := by
  refine trackInnerIter_u_le_h_of_pos _ (Nat.pos_of_ne_zero fun hm0 ↦ ?_)
  change (trackInnerIter _ (trackStepInnerCount F_circ mInt st)).h < 2 * st.h at hlt
  rw [hm0, trackInnerIter_zero, trackInnerInit_h] at hlt; exact lt_irrefl _ hlt

/-- Whenever `h' < 2 * st.h`, the preceding check on `[st.t, st.t + 2 * h']` failed. -/
theorem trackStep_inner_fail {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (st : TrackState F_circ)
    (hlt : (trackStep F_circ mInt st).h < 2 * st.h) :
    ∃ (u_prev : ℝ) (hu0 : 0 < u_prev) (hu1 : u_prev < 1), u_prev ≤ st.u ∧
      algoM mInt u_prev hu0 hu1
        (paramEvalBox F_circ mInt u_prev hu0 hu1
          ⟨st.t, st.t + 2 * (trackStep F_circ mInt st).h,
            by linarith [(trackStep F_circ mInt st).hh_pos]⟩)
        (paramEvalJacBox F_circ mInt u_prev hu0 hu1
          ⟨st.t, st.t + 2 * (trackStep F_circ mInt st).h,
            by linarith [(trackStep F_circ mInt st).hh_pos]⟩)
        (trackStep F_circ mInt st).x (trackStep F_circ mInt st).r
        (trackStep F_circ mInt st).A (7 / 8) = false := by
  classical
  set out := trackStepRefineOut F_circ mInt st
  set s₀ := trackInnerInit st.h out.u st.hh_pos out.hu_pos out.hu_lt_one
  set m := trackStepInnerCount F_circ mInt st
  have hm_ne : m ≠ 0 := fun hm0 ↦ by
    change (trackInnerIter s₀ m).h < 2 * st.h at hlt
    rw [hm0, trackInnerIter_zero, trackInnerInit_h] at hlt; exact lt_irrefl _ hlt
  obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  set sp := trackInnerIter s₀ m'
  have hsp_h : sp.h = 2 * (trackStep F_circ mInt st).h := by
    change sp.h = 2 * (trackInnerIter s₀ m).h
    rw [hm', Nat.succ_eq_add_one, trackInnerIter_succ, trackInnerStep_h]; ring
  have hfail : trackInnerCond F_circ mInt st.t out sp = false := Bool.eq_false_iff.mpr <|
    Nat.find_min (trackInnerLoopTerminates F_circ mInt (trackStep_out_algoM F_circ mInt st)
      st.hh_pos out.hu_pos out.hu_lt_one) (by omega : m' < m)
  have hu_le : sp.u ≤ st.u := (trackInnerIter_u_le s₀ m').trans
    (refineBox_u_bounds (F_circ.specializeParam (st.t : ℂ)) mInt
      (mooreBox_param_spec F_circ (st.hm_T st.t st.ht_mem)) pos_eighth eighth_lt_one
      st.hu_pos st.hu_lt_one).2.2
  refine ⟨sp.u, sp.hu_pos, sp.hu_lt_one, hu_le, ?_⟩
  rw [trackInnerCond_eq_false_iff] at hfail
  have hT_eq : (⟨st.t, st.t + sp.h, by linarith [sp.hh_pos]⟩ : RealInterval) =
      ⟨st.t, st.t + 2 * (trackStep F_circ mInt st).h,
        by linarith [(trackStep F_circ mInt st).hh_pos]⟩ := by ext <;> simp [hsp_h]
  rwa [← hT_eq]

/-- Unterminated trajectory `k ↦ st_k` iterating `trackStep` from `trackInitState`. -/
def trackIter {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {x₀} {r₀} {A₀}
    (hm₀ : IsMooreBox (polyMap F_circ.toMvPolynomial 0) (polyJac F_circ.toMvPolynomial 0)
      (7 / 8) x₀ r₀ A₀) (u₀ : ℝ) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) : ℕ → TrackState F_circ
  | 0 => trackInitState F_circ hm₀ u₀ hu₀0 hu₀1
  | k + 1 => trackStep F_circ mInt (trackIter F_circ mInt hm₀ u₀ hu₀0 hu₀1 k)

/-- Base step `k = 0` of `trackIter`. -/
@[simp] theorem trackIter_zero {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {x₀} {r₀} {A₀}
    (hm₀ : IsMooreBox (polyMap F_circ.toMvPolynomial 0) (polyJac F_circ.toMvPolynomial 0)
      (7 / 8) x₀ r₀ A₀) (u₀ : ℝ) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    trackIter F_circ mInt hm₀ u₀ hu₀0 hu₀1 0 = trackInitState F_circ hm₀ u₀ hu₀0 hu₀1 := by
  simp [trackIter]

/-- Step equation `k + 1` of `trackIter`. -/
@[simp] theorem trackIter_succ {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {x₀} {r₀} {A₀}
    (hm₀ : IsMooreBox (polyMap F_circ.toMvPolynomial 0) (polyJac F_circ.toMvPolynomial 0)
      (7 / 8) x₀ r₀ A₀) (u₀ : ℝ) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) (k : ℕ) :
    trackIter F_circ mInt hm₀ u₀ hu₀0 hu₀1 (k + 1) =
      trackStep F_circ mInt (trackIter F_circ mInt hm₀ u₀ hu₀0 hu₀1 k) := by
  simp [trackIter]

/-- Termination predicate for Algorithm 3: some iteration reaches
`t ≥ 1`. -/
def algoTrackTerminates {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {x₀} {r₀} {A₀}
    (hm₀ : IsMooreBox (polyMap F_circ.toMvPolynomial 0) (polyJac F_circ.toMvPolynomial 0)
      (7 / 8) x₀ r₀ A₀) (u₀ : ℝ) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) : Prop :=
  ∃ k : ℕ, 1 ≤ (trackIter F_circ mInt hm₀ u₀ hu₀0 hu₀1 k).t

/-- Definitional characterization of `algoTrackTerminates`. -/
theorem algoTrackTerminates_iff {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {x₀} {r₀} {A₀}
    (hm₀ : IsMooreBox (polyMap F_circ.toMvPolynomial 0) (polyJac F_circ.toMvPolynomial 0)
      (7 / 8) x₀ r₀ A₀) (u₀ : ℝ) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    algoTrackTerminates F_circ mInt hm₀ u₀ hu₀0 hu₀1 ↔
      ∃ k : ℕ, 1 ≤ (trackIter F_circ mInt hm₀ u₀ hu₀0 hu₀1 k).t := Iff.rfl

/-- Stopping outer step index `N` at which `algo:track` reaches `t ≥ 1`. -/
def trackStopStep {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {x₀} {r₀} {A₀}
    (hm₀ : IsMooreBox (polyMap F_circ.toMvPolynomial 0) (polyJac F_circ.toMvPolynomial 0)
      (7 / 8) x₀ r₀ A₀) (u₀ : ℝ) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1)
    (hterm : algoTrackTerminates F_circ mInt hm₀ u₀ hu₀0 hu₀1) : ℕ := by
  classical
  exact Nat.find hterm

/-- Output `(x, r, A, u, T)` returned upon termination of Algorithm 3. -/
def trackOutput {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {x₀} {r₀} {A₀}
    (hm₀ : IsMooreBox (polyMap F_circ.toMvPolynomial 0) (polyJac F_circ.toMvPolynomial 0)
      (7 / 8) x₀ r₀ A₀) (u₀ : ℝ) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1)
    (hterm : algoTrackTerminates F_circ mInt hm₀ u₀ hu₀0 hu₀1) : TrackOutput n :=
  let st := trackIter F_circ mInt hm₀ u₀ hu₀0 hu₀1
    (trackStopStep F_circ mInt hm₀ u₀ hu₀0 hu₀1 hterm)
  ⟨st.x, st.r, st.A, st.u, st.T, st.hr_pos, st.hu_pos, st.hu_lt_one⟩

/-- At `trackStopStep`, the target endpoint `1` belongs to `(trackOutput ...).T`. -/
theorem trackOutput_one_mem {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {x₀} {r₀} {A₀}
    (hm₀ : IsMooreBox (polyMap F_circ.toMvPolynomial 0) (polyJac F_circ.toMvPolynomial 0)
      (7 / 8) x₀ r₀ A₀) (u₀ : ℝ) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1)
    (hterm : algoTrackTerminates F_circ mInt hm₀ u₀ hu₀0 hu₀1) :
    (trackOutput F_circ mInt hm₀ u₀ hu₀0 hu₀1 hterm).T.mem 1 := by
  classical
  set N := trackStopStep F_circ mInt hm₀ u₀ hu₀0 hu₀1 hterm
  have hN1 : 1 ≤ (trackIter F_circ mInt hm₀ u₀ hu₀0 hu₀1 N).t := Nat.find_spec hterm
  have hN_ne : N ≠ 0 := fun h0 ↦ by
    rw [h0, trackIter_zero, trackInitState_t] at hN1; norm_num at hN1
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hN_ne
  have hk_lt : (trackIter F_circ mInt hm₀ u₀ hu₀0 hu₀1 k).t < 1 :=
    lt_of_not_ge fun hge ↦ Nat.find_min hterm (by omega : k < N) hge
  change (trackIter F_circ mInt hm₀ u₀ hu₀0 hu₀1 N).T.mem 1
  rw [hk, Nat.succ_eq_add_one, RealInterval.mem_def, trackIter_succ, trackStep_T_lo,
    trackStep_T_hi, ← trackStep_t, ← trackIter_succ, ← Nat.succ_eq_add_one, ← hk]
  exact ⟨hk_lt.le, hN1⟩

end OuterLoop

section MainTheorems

/-- **Lemma 5.2 (`\label{lem:track}`, `path-continuation.tex:992-1038`):**
At every step `k` of `trackIter`, the certified interval `st_k.T` is contained in `I`, and for
every `τ ∈ st_k.T`, `(st_k.x, st_k.r, st_k.A)` is a `(7/8)`-Moore box for `F_τ` with
associated zero `Z_τ`. -/
theorem lem_track {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {x₀} {r₀} {A₀}
    (hm₀ : IsMooreBox (polyMap F_circ.toMvPolynomial 0) (polyJac F_circ.toMvPolynomial 0)
      (7 / 8) x₀ r₀ A₀) {ζ : Fin n → ℂ} (hζ_mem : realInfNorm (ζ - x₀) ≤ r₀)
    (hζ_zero : polyMap F_circ.toMvPolynomial 0 ζ = 0)
    (u₀ : ℝ) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    ∀ k : ℕ, ∀ τ : ℝ, (trackIter F_circ mInt hm₀ u₀ hu₀0 hu₀1 k).T.mem τ →
      τ ∈ maximalInterval F_circ.toMvPolynomial ζ ∧
      IsMooreBox (polyMap F_circ.toMvPolynomial τ) (polyJac F_circ.toMvPolynomial τ) (7 / 8)
        (trackIter F_circ mInt hm₀ u₀ hu₀0 hu₀1 k).x
        (trackIter F_circ mInt hm₀ u₀ hu₀0 hu₀1 k).r
        (trackIter F_circ mInt hm₀ u₀ hu₀0 hu₀1 k).A ∧
      realInfNorm (maximalCurve F_circ.toMvPolynomial ζ τ -
        (trackIter F_circ mInt hm₀ u₀ hu₀0 hu₀1 k).x) ≤
        (7 / 8 : ℝ) * (trackIter F_circ mInt hm₀ u₀ hu₀0 hu₀1 k).r ∧
      (∀ ζ' : Fin n → ℂ,
        realInfNorm (ζ' - (trackIter F_circ mInt hm₀ u₀ hu₀0 hu₀1 k).x) ≤
          (trackIter F_circ mInt hm₀ u₀ hu₀0 hu₀1 k).r →
        polyMap F_circ.toMvPolynomial τ ζ' = 0 →
        ζ' = maximalCurve F_circ.toMvPolynomial ζ τ) := by
  have hspec0 (z : Fin n → ℂ) :
      (F_circ.specializeParam 0).eval z = polyMap F_circ.toMvPolynomial 0 z := by
    rw [ArithCircuit.eval_specializeParam, polyMap_circuit_eq, Complex.ofReal_zero]
  obtain ⟨ζ₀, _, _, huniq₀, hloc₀, hpt₀⟩ :=
    mooreBox_criterion (F_circ.specializeParam 0) (mooreBox_param_spec F_circ hm₀)
  have hζ_eq : ζ = ζ₀ := huniq₀ ζ hζ_mem (by rwa [hspec0])
  have hdet₀ : IsUnit (polyJac F_circ.toMvPolynomial 0 ζ).det :=
    (Complex.ofReal_zero ▸ polyJac_specializeParam_eq F_circ 0 ζ) ▸ (hpt₀ ζ hζ_mem).2.1
  intro k; induction k with
  | zero =>
    intro τ hτ; rw [trackIter_zero, trackInitState_T] at hτ
    obtain rfl := (RealInterval.mem_singleton 0 τ).mp hτ
    rw [trackIter_zero, trackInitState_x, trackInitState_r, trackInitState_A,
      maximalCurve_zero hζ_zero hdet₀]
    refine ⟨zero_mem_maximalInterval hζ_zero hdet₀, hm₀, ?_, fun ζ' hm hf ↦ hζ_eq ▸
      huniq₀ ζ' hm (by rwa [hspec0])⟩
    rw [← hζ_eq, realInfNorm_sub_comm] at hloc₀; exact hloc₀
  | succ k ih =>
    set st := trackIter F_circ mInt hm₀ u₀ hu₀0 hu₀1 k
    set st' := trackIter F_circ mInt hm₀ u₀ hu₀0 hu₀1 (k + 1)
    obtain ⟨hstI, hmoore_st, hloc_st, _⟩ := ih st.t st.ht_mem
    have hZ_zero : (F_circ.specializeParam (st.t : ℂ)).eval
        (maximalCurve F_circ.toMvPolynomial ζ st.t) = 0 := by
      rw [ArithCircuit.eval_specializeParam, ← polyMap_circuit_eq]
      exact (maximalCurve_regular hstI).1
    have hx_s : realInfNorm (maximalCurve F_circ.toMvPolynomial ζ st.t - st'.x) ≤ st'.r := by
      dsimp only [st']; rw [trackIter_succ, trackStep_x, trackStep_r]
      exact (refineBox_associatedZero (F_circ.specializeParam (st.t : ℂ)) mInt
        (mooreBox_param_spec F_circ hmoore_st) (hloc_st.trans (by linarith [st.hr_pos]))
        hZ_zero pos_eighth eighth_lt_one st.hu_pos st.hu_lt_one).1
    have hst_mem' : st'.T.mem st.t := by
      dsimp only [st']; rw [trackIter_succ, trackStep_T, RealInterval.mem_def]
      exact ⟨le_rfl, by linarith [(trackStep F_circ mInt st).hh_pos]⟩
    have hcont := lem_track_interval F_circ hst_mem' hstI continuousOn_const hx_s st'.hm_T
    intro τ hτ; exact ⟨(hcont τ hτ).1, st'.hm_T τ hτ, (hcont τ hτ).2⟩

private lemma continuous_realInfNorm_pt (n : ℕ) :
    Continuous (fun z : Fin n → ℂ ↦ realInfNorm z) := by
  have h1 : Continuous (fun z : Fin n → ℂ ↦ ‖TauCeti.complexToRealPi (Fin n) z‖) :=
    continuous_norm.comp (TauCeti.complexToRealPi (Fin n)).continuous
  simpa [realInfNorm_def] using h1

private def minRSeq {n : ℕ} {F_circ : ArithCircuit (n + 1) n}
    (st : ℕ → TrackState F_circ) : ℕ → ℝ
  | 0 => (st 0).r
  | m + 1 => min (minRSeq st m) (st (m + 1)).r

private lemma minRSeq_pos {n : ℕ} {F_circ : ArithCircuit (n + 1) n}
    (st : ℕ → TrackState F_circ) : ∀ m, 0 < minRSeq st m
  | 0 => (st 0).hr_pos
  | m + 1 => lt_min (minRSeq_pos st m) (st (m + 1)).hr_pos

private lemma minRSeq_le {n : ℕ} {F_circ : ArithCircuit (n + 1) n}
    (st : ℕ → TrackState F_circ) : ∀ m i, i ≤ m → minRSeq st m ≤ (st i).r
  | 0, _, hi => by cases Nat.le_zero.mp hi; exact le_rfl
  | m + 1, i, hi => by
    rcases Nat.lt_or_eq_of_le hi with hlt | rfl
    · exact (min_le_left _ _).trans (minRSeq_le st m i (Nat.lt_succ_iff.mp hlt))
    · exact min_le_right _ _

/-- **Theorem 5.1 (`\label{thm:track}`, `path-continuation.tex:959-968`):**
Let `F_• : ℂ × ℂ^n → ℂ^n` be a circuit and `(x₀, r₀, A₀)` a `(7/8)`-Moore box for `F₀` with
associated zero `ζ`. Algorithm 3 (`algo:track`) terminates if and only if `1 ∈ I`, and upon
termination outputs a `(7/8)`-Moore box for `F₁` with associated zero `Z₁`. -/
theorem thm_track {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {x₀} {r₀} {A₀}
    (hm₀ : IsMooreBox (polyMap F_circ.toMvPolynomial 0) (polyJac F_circ.toMvPolynomial 0)
      (7 / 8) x₀ r₀ A₀) {ζ : Fin n → ℂ} (hζ_mem : realInfNorm (ζ - x₀) ≤ r₀)
    (hζ_zero : polyMap F_circ.toMvPolynomial 0 ζ = 0)
    (u₀ : ℝ) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    (algoTrackTerminates F_circ mInt hm₀ u₀ hu₀0 hu₀1 ↔
      (1 : ℝ) ∈ maximalInterval F_circ.toMvPolynomial ζ) ∧
      ∀ hterm : algoTrackTerminates F_circ mInt hm₀ u₀ hu₀0 hu₀1,
        let out := trackOutput F_circ mInt hm₀ u₀ hu₀0 hu₀1 hterm
        IsMooreBox (polyMap F_circ.toMvPolynomial 1)
          (polyJac F_circ.toMvPolynomial 1) (7 / 8) out.x out.r out.A ∧
        realInfNorm (maximalCurve F_circ.toMvPolynomial ζ 1 - out.x) ≤ (7 / 8) * out.r ∧
        (∀ ζ' : Fin n → ℂ, realInfNorm (ζ' - out.x) ≤ out.r →
          polyMap F_circ.toMvPolynomial 1 ζ' = 0 →
          ζ' = maximalCurve F_circ.toMvPolynomial ζ 1) := by
  classical
  have hout := fun hterm ↦ lem_track F_circ mInt hm₀ hζ_mem hζ_zero u₀ hu₀0 hu₀1
    (trackStopStep F_circ mInt hm₀ u₀ hu₀0 hu₀1 hterm) 1
    (trackOutput_one_mem F_circ mInt hm₀ u₀ hu₀0 hu₀1 hterm)
  refine ⟨⟨fun hterm ↦ (hout hterm).1, fun h1I ↦ ?_⟩, fun hterm ↦ (hout hterm).2⟩
  by_contra hnot_term
  set p := F_circ.toMvPolynomial; set I := maximalInterval p ζ; set Z := maximalCurve p ζ
  let st : ℕ → TrackState F_circ := trackIter F_circ mInt hm₀ u₀ hu₀0 hu₀1
  have ht_lt1 : ∀ k, (st k).t < 1 := fun k ↦ lt_of_not_ge fun hge ↦ hnot_term ⟨k, hge⟩
  have ht_ge0 : ∀ k, 0 ≤ (st k).t := Nat.rec le_rfl fun k ih ↦ by
    change 0 ≤ (trackStep F_circ mInt (st k)).t; rw [trackStep_t]
    linarith [(trackStep F_circ mInt (st k)).hh_pos]
  obtain ⟨s, hs_mem, ht_lim, hh_lim, hu_lim, hfreq⟩ :=
    geom_step_tendsto_zero (t := fun k ↦ (st k).t) (h := fun k ↦ (st k).h)
      (u := fun k ↦ (st k).u) (c := 2) (by norm_num) (fun k ↦ (st k).hh_pos)
      (fun k ↦ trackStep_t F_circ mInt (st k)) ht_lt1 (fun k ↦ (st k).hu_pos)
      (fun k ↦ trackStep_u_le F_circ mInt (st k))
      (fun k hlt ↦ (trackStep_u_drop F_circ mInt (st k) hlt).trans (le_max_right _ _))
  dsimp only [st] at hs_mem; rw [trackIter_zero, trackInitState_t] at hs_mem
  have hk_track (k : ℕ) :=
    lem_track F_circ mInt hm₀ hζ_mem hζ_zero u₀ hu₀0 hu₀1 k (st k).t (st k).ht_mem
  have h0I : (0 : ℝ) ∈ I := by simpa [st] using (hk_track 0).1
  have hIcc_sub : Set.Icc (0 : ℝ) 1 ⊆ I :=
    (isPreconnected_iff_ordConnected.mp (isPreconnected_maximalInterval p ζ)).out h0I h1I
  have hsI : s ∈ I := hIcc_sub hs_mem
  have hr_ub : ∀ k, (st k).r ≤ max 1 r₀ := fun k ↦ Nat.rec (le_max_right 1 r₀)
    (fun k ih ↦ (trackStep_r_le F_circ mInt (st k)).trans (max_le (le_max_left 1 r₀) ih)) k
  obtain ⟨MZ_raw, hMZ_raw⟩ := (isCompact_Icc.image_of_continuousOn
    ((continuous_realInfNorm_pt n).comp_continuousOn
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
  have hx_bd : ∀ k, realInfNorm (st k).x ≤ R_x := fun k ↦ by
    have hloc := (hk_track k).2.2.1
    have htri := realInfNorm_add_le ((st k).x - Z (st k).t) (Z (st k).t)
    rw [sub_add_cancel, realInfNorm_sub_comm] at htri
    linarith [hr_ub k, (st k).hr_pos, hMZ _ ⟨ht_ge0 k, (ht_lt1 k).le⟩]
  have hA_bd : ∀ k, realInfMatNorm (st k).A ≤ R_A := fun k ↦ by
    obtain ⟨_, _, _, _, _, hpt⟩ := mooreBox_criterion
      (F_circ.specializeParam ((st k).t : ℂ)) (mooreBox_param_spec F_circ (hk_track k).2.1)
    have hA_le := (hpt (Z (st k).t)
      ((hk_track k).2.2.1.trans (by linarith [(st k).hr_pos]))).2.2.2.1
    rw [polyJac_specializeParam_eq] at hA_le
    have hJ_le := hMJ (st k).t ⟨ht_ge0 k, (ht_lt1 k).le⟩; dsimp [R_A]; linarith
  by_cases hr_lb : ∃ r_lb : ℝ, 0 < r_lb ∧ ∀ k, r_lb ≤ (st k).r
  · obtain ⟨r_lb, hr_lb0, hr_lb_le⟩ := hr_lb
    obtain ⟨L, hL0, hdist⟩ := vecBoxDist_algoMBox_exactAlgoMBox_le F_circ mInt
      R_x (max 1 r₀) r_lb⁻¹ R_A 2 (by norm_num)
    have hh_succ : Tendsto (fun k ↦ (st (k + 1)).h) atTop (𝓝 0) :=
      hh_lim.comp (tendsto_add_atTop_nat 1)
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp (by simpa using hh_succ.const_mul 2) 1 one_pos
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp
      (by simpa using ((hh_succ.const_mul 2).add hu_lim).const_mul L) (1 / 2) (by norm_num)
    obtain ⟨k, hkK, hdrop⟩ := hfreq (max K₁ K₂)
    have h2h_k : 2 * (st (k + 1)).h ≤ 1 := by
      have h := (hK₁ k ((le_max_left K₁ K₂).trans hkK)).le
      rwa [Real.dist_eq, sub_zero, abs_of_pos (mul_pos zero_lt_two (st (k + 1)).hh_pos)] at h
    have hL_k : L * (2 * (st (k + 1)).h + (st k).u) < 1 / 2 := by
      have h := hK₂ k ((le_max_right K₁ K₂).trans hkK)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hL0
        (add_nonneg (mul_nonneg zero_le_two (st (k + 1)).hh_pos.le) (st k).hu_pos.le))] at h
    obtain ⟨u_prev, hu0, hu1, hu_le, hM_fail⟩ := trackStep_inner_fail F_circ mInt (st k) hdrop
    set T_fail : RealInterval :=
      ⟨(st k).t, (st k).t + 2 * (st (k + 1)).h, by linarith [(st (k + 1)).hh_pos]⟩
    set S := RealInterval.singleton (st k).t
    have hTf_abs : T_fail.abs.hi ≤ 2 := (realInterval_abs_hi_add_le (st k).t (2 * (st (k + 1)).h)
      (by linarith [(st (k + 1)).hh_pos])).trans
      (by rw [abs_of_nonneg (ht_ge0 k)]; linarith [ht_lt1 k])
    have hS_abs : S.abs.hi ≤ 2 := by
      rw [realInterval_singleton_abs_hi, abs_of_nonneg (ht_ge0 k)]; linarith [ht_lt1 k]
    have hd_bd := hdist hu0 hu1 hTf_abs hS_abs (hx_bd (k + 1)) (st (k + 1)).hr_pos
      (hr_ub (k + 1)) (inv_anti₀ hr_lb0 (hr_lb_le (k + 1))) (hA_bd (k + 1))
    rw [realIntervalDist_Icc_singleton_left _ _ (by linarith [(st (k + 1)).hh_pos])] at hd_bd
    have hd_lt := hd_bd.trans_lt ((mul_le_mul_of_nonneg_left (by linarith) hL0).trans_lt hL_k)
    have hexact : vecBoxNorm (exactAlgoMBox F_circ S (st (k + 1)).x (st (k + 1)).r
        (st (k + 1)).A) ≤ 1 / 8 := exactAlgoMBox_singleton_le F_circ mInt
      (st (k + 1)).hr_pos (trackStep_algoM F_circ mInt (st k))
    have hM_true : algoM mInt u_prev hu0 hu1 (paramEvalBox F_circ mInt u_prev hu0 hu1 T_fail)
        (paramEvalJacBox F_circ mInt u_prev hu0 hu1 T_fail)
        (st (k + 1)).x (st (k + 1)).r (st (k + 1)).A (7 / 8) = true :=
      (algoM_eq_true_iff mInt hu0 hu1 _ _ _ _ _ _).mpr <| (vecBoxNorm_le_add_vecBoxDist _
        (exactAlgoMBox F_circ S (st (k + 1)).x (st (k + 1)).r (st (k + 1)).A)).trans (by linarith)
    have hT_eq : T_fail = ⟨(st k).t, (st k).t + 2 * (trackStep F_circ mInt (st k)).h,
        by linarith [(trackStep F_circ mInt (st k)).hh_pos]⟩ :=
      RealInterval.ext rfl (by dsimp only [T_fail, st]; rw [trackIter_succ])
    rw [hT_eq] at hM_true; dsimp only [st] at hM_true; rw [trackIter_succ, hM_fail] at hM_true
    exact absurd hM_true (by decide)
  · push Not at hr_lb
    have hstep : ∀ K : ℕ, ∀ ε : ℝ, 0 < ε →
        ∃ k : ℕ, K ≤ k ∧ (st (k + 1)).r < ε ∧ (st (k + 1)).r < (st k).r := by
      intro K ε hε; set δ : ℝ := min ε (minRSeq st K)
      have hex := hr_lb δ (lt_min hε (minRSeq_pos st K))
      set m₀ := Nat.find hex; have hm₀ : (st m₀).r < δ := Nat.find_spec hex
      have hm₀_gt : K < m₀ := lt_of_not_ge fun hle ↦
        not_lt_of_ge ((min_le_right _ _).trans (minRSeq_le st K m₀ hle)) hm₀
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
    let out_j : ℕ → RefineOutput n := fun j ↦ trackStepRefineOut F_circ mInt (st (φ j))
    have ht_sub := ht_lim.comp hφ_mono.tendsto_atTop
    have hr_sub : Tendsto (fun j ↦ (st (φ j + 1)).r) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun j ↦ (st (φ j + 1)).hr_pos.le)
        (Eventually.of_forall fun j ↦ (hφ_spec j).1.le.trans
          (one_div_le_one_div_of_le (by positivity) (by linarith)))
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hy_sub : Tendsto (fun j ↦ (st (φ j + 1)).x) atTop (𝓝 (Z s)) := by
      have hZt : Tendsto (fun j ↦ Z (st (φ j + 1)).t) atTop (𝓝 (Z s)) :=
        ((continuousOn_maximalCurve p ζ).continuousAt
          ((isOpen_maximalInterval p ζ).mem_nhds hsI)).tendsto.comp
          (ht_lim.comp ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop))
      have hd_sub : Tendsto (fun j ↦ (st (φ j + 1)).x - Z (st (φ j + 1)).t) atTop (𝓝 0) :=
        squeeze_zero_norm (a := fun j ↦ 2 * (st (φ j + 1)).r) (fun j ↦ by
          have hloc := (hk_track (φ j + 1)).2.2.1
          have h1 := (realInfNorm_equiv_pi_norm ((st (φ j + 1)).x - Z (st (φ j + 1)).t)).2
          rw [realInfNorm_sub_comm] at h1; linarith [(st (φ j + 1)).hr_pos])
          (by simpa using hr_sub.const_mul 2)
      simpa using hd_sub.add hZt
    have hu_sub : Tendsto (fun j ↦ (out_j j).u) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun j ↦ (out_j j).hu_pos.le)
        (Eventually.of_forall fun j ↦ (refineBox_u_bounds
          (F_circ.specializeParam ((st (φ j)).t : ℂ)) mInt
          (mooreBox_param_spec F_circ (hk_track (φ j)).2.1)
          pos_eighth eighth_lt_one (st (φ j)).hu_pos (st (φ j)).hu_lt_one).2.2)
        (hu_lim.comp hφ_mono.tendsto_atTop)
    have hA_sub : Tendsto (fun j ↦ (st (φ j + 1)).A) atTop (𝓝 (polyJac p s (Z s))⁻¹) :=
      (tendsto_paramRefinePrecond F_circ mInt (maximalCurve_regular hsI).2
        (fun j ↦ (out_j j).hu_pos) (fun j ↦ (out_j j).hu_lt_one) ht_sub hy_sub
        hu_sub).congr fun j ↦ (trackStep_U_of_s_lt F_circ mInt (st (φ j)) (hφ_spec j).2).symm
    have hM_no (j : ℕ) := (trackStep_grow_max F_circ mInt (st (φ j))).2.resolve_left <| not_lt.mpr
      (by have hlt := (hφ_spec j).1; dsimp only [st] at hlt; rw [trackIter_succ] at hlt
          linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
            (by linarith [Nat.cast_nonneg (α := ℝ) j] : (2 : ℝ) ≤ (j : ℝ) + 2)])
    exact eq21_contradiction F_circ mInt hsI (fun j ↦ (st (φ j + 1)).hr_pos)
      (fun j ↦ (out_j j).hu_pos) (fun j ↦ (out_j j).hu_lt_one) ht_sub hy_sub hr_sub
      hA_sub hu_sub (fun j ↦ trackStep_algoM F_circ mInt (st (φ j))) hM_no

end MainTheorems

section Representability

/-- `trackStep` preserves representability over `F` of `(x, r, A, u, t, h, T)`. -/
theorem trackStep_rep {n : ℕ} {F_circ : ArithCircuit (n + 1) n} {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (hF_rep : F_circ.HasRepConsts F)
    (hF_add : ∀ {a b : ℝ}, a ∈ F → b ∈ F → a + b ∈ F) {st : TrackState F_circ}
    (hx : IsRepComplexVecPt F st.x) (hr : st.r ∈ F) (hA : IsRepComplexMatPt F st.A)
    (hu : st.u ∈ F) (ht : st.t ∈ F) (hh : st.h ∈ F) :
    let st' := trackStep F_circ mInt st
    IsRepComplexVecPt F st'.x ∧ st'.r ∈ F ∧ IsRepComplexMatPt F st'.A ∧ st'.u ∈ F ∧
      st'.t ∈ F ∧ st'.h ∈ F ∧ IsRepReal F st'.T := by
  set out := trackStepRefineOut F_circ mInt st
  obtain ⟨hy, hs, hU, hu_out⟩ := refineBox_rep mInt
    (F_circ.hasRepConsts_specializeParam hF_rep ⟨ht, mInt.zero_mem⟩)
    (mooreBox_param_spec F_circ (st.hm_T st.t st.ht_mem)) pos_eighth eighth_lt_one
    st.hu_pos st.hu_lt_one hx hr hA hu
  obtain ⟨hh_end, hu_end⟩ := trackInnerIter_rep mInt
    (s₀ := trackInnerInit st.h out.u st.hh_pos out.hu_pos out.hu_lt_one)
    (by rw [trackInnerInit_h]; exact mInt.two_mul_mem hh)
    (by rw [trackInnerInit_u]; exact hu_out) (trackStepInnerCount F_circ mInt st)
  have ht_end : (trackStep F_circ mInt st).t ∈ F := by rw [trackStep_t]; exact hF_add ht hh_end
  exact ⟨hy, hs, hU, hu_end, ht_end, hh_end, ⟨ht, ht_end⟩⟩

/-- `trackIter` preserves representability over `F` of `(x, r, A, u, t, h, T)` at every step. -/
theorem trackIter_rep {n : ℕ} {F_circ : ArithCircuit (n + 1) n} {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (hF_rep : F_circ.HasRepConsts F)
    (hF_add : ∀ {a b : ℝ}, a ∈ F → b ∈ F → a + b ∈ F) {x₀} {r₀} {A₀}
    (hm₀ : IsMooreBox (polyMap F_circ.toMvPolynomial 0) (polyJac F_circ.toMvPolynomial 0)
      (7 / 8) x₀ r₀ A₀) {u₀ : ℝ} (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1)
    (hx₀ : IsRepComplexVecPt F x₀) (hr₀ : r₀ ∈ F) (hA₀ : IsRepComplexMatPt F A₀)
    (hu₀ : u₀ ∈ F) (k : ℕ) :
    let st := trackIter F_circ mInt hm₀ u₀ hu₀0 hu₀1 k
    IsRepComplexVecPt F st.x ∧ st.r ∈ F ∧ IsRepComplexMatPt F st.A ∧ st.u ∈ F ∧
      st.t ∈ F ∧ st.h ∈ F ∧ IsRepReal F st.T := by
  induction k with
  | zero =>
    exact ⟨hx₀, hr₀, hA₀, hu₀, mInt.zero_mem, mInt.one_mem, ⟨mInt.zero_mem, mInt.zero_mem⟩⟩
  | succ k ih =>
    exact trackStep_rep mInt hF_rep hF_add ih.1 ih.2.1 ih.2.2.1 ih.2.2.2.1 ih.2.2.2.2.1
      ih.2.2.2.2.2.1

end Representability

end

end Papers.arxiv_2401_17973
