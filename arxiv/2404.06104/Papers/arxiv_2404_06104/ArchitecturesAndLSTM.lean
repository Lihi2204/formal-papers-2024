module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Benfenati, Alessio Marta, "A
   singular Riemannian Geometry Approach to Deep Neural Networks III. Piecewise Differentiable
   Layers and Random Walks on $n$-dimensional Classes", arXiv:2404.06104,
   https://arxiv.org/abs/2404.06104v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06104.LevelSetsAndNetworks
public import PaperLib.NumericalAnalysis.NeuralNetwork.Recurrent
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Recurrent Networks and LSTM Geometry (`arXiv:2404.06104`, Section 4.3)

Formalizes Section 4.3 (`\label{sec:extension_c1_layers}`, `def:recurrent_network`,
`def:recurrent_layer`, `fig:recurrent_network_unrolled`, `fig:lstm`) of Alessandro Benfenati and
Alessio Marta, "A singular Riemannian Geometry Approach to Deep Neural Networks III. Piecewise
Differable Layers and Random Walks on $n$-dimensional Classes" (`arXiv:2404.06104v1`), under
standard Lean axioms:

1. Recurrent network unrolling on `RecurrentSpec`: constant-input states (`constState`,
   `constEval`) and time-varying finite-horizon sequences (`seqState`, `seqStateFin`, `seqEval`),
   with `C^1` regularity (`constState_contDiffOn`, `constEval_contDiffOn`,
   `seqStateFin_contDiffOn`, `seqEval_contDiffOn`).
2. Time-dependent equivalence classes and pullback metrics on `Manifold.SingularRiemannianMetric`
   (`recurrentTimeWitness`, `recurrentTimeMetric`, `recurrent_equivClasses_time_dependent`).
3. Euclidean LSTM bridge and witnesses (`lstmStepEuclid`, `lstmRecurrentSpec`,
   `lstmEvalPairsEuclid`, `lstmEvalFinalEuclid`, `lstmStepPullbackMetric`,
   `lstmEvalFinalPullbackMetric`, `lstmWitness`, `lstmWitness_step_isSubmersionOnOpen`,
   `lstmWitness_step_nontrivial_metric_and_ker`, `lstmWitness_seq_nontrivial_metric_and_ker`) built
   on `NeuralNetwork.LstmCell`.

## Formalization notes

None in this module; see `Papers/arxiv_2404_06104/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2404_06104

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold NNReal

noncomputable section

section EuclidHelpers

private def ofLpCLM (d : ℕ) : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap.toContinuousLinearMap

private def toLpCLM (d : ℕ) : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.toContinuousLinearMap

private lemma contDiff_tanh_one : ContDiff ℝ 1 Real.tanh := by
  rw [show Real.tanh = fun t : ℝ ↦ Real.sinh t / Real.cosh t from
    funext Real.tanh_eq_sinh_div_cosh]
  exact (Real.contDiff_sinh.div Real.contDiff_cosh fun t ↦ (Real.cosh_pos t).ne').of_le le_top

private lemma fderiv_along_line_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ 1 f) (p v : E)
    {w : F} (h : HasDerivAt (fun t : ℝ ↦ f (p + t • v)) w 0) : fderiv ℝ f p v = w := by
  have hd : DifferentiableAt ℝ f (p + (0 : ℝ) • v) := by
    simpa using hf.differentiable one_ne_zero p
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (p + t • v)) (fderiv ℝ f p v) 0 := by
    simpa [Function.comp_def] using
      hd.hasFDerivAt.comp_hasDerivAt 0 (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p)
  exact hcomp.unique h

end EuclidHelpers

/-! ### Recurrent Networks, Recurrent Layers, and LSTM (Section 4.3) -/

section RecurrentAndLSTM

section RecurrentEndo

/-- Endomorphic recurrent specification (`R = O`) where `step : U × R → R` maps
`uDom × rDom` into `rDom` and the step output equals the next state
(`def:recurrent_network`, `def:recurrent_layer`, `fig:recurrent_network_unrolled`). -/
def RecurrentSpec.ofEndo {U R : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup R] [NormedSpace ℝ R]
    (uDom : Set U) (isOpen_uDom : IsOpen uDom)
    (rDom : Set R) (isOpen_rDom : IsOpen rDom) (zero_mem_rDom : (0 : R) ∈ rDom)
    (step : U × R → R) (contDiffOn_step : ContDiffOn ℝ 1 step (uDom ×ˢ rDom))
    (mapsTo_state : MapsTo step (uDom ×ˢ rDom) rDom) : RecurrentSpec U R R where
  uDom := uDom
  isOpen_uDom := isOpen_uDom
  rDom := rDom
  isOpen_rDom := isOpen_rDom
  zero_mem_rDom := zero_mem_rDom
  step p := (step p, step p)
  contDiffOn_step := contDiffOn_step.prodMk contDiffOn_step
  mapsTo_state := mapsTo_state

@[simp] lemma RecurrentSpec.ofEndo_uDom {U R : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup R] [NormedSpace ℝ R]
    (uDom : Set U) (isOpen_uDom : IsOpen uDom)
    (rDom : Set R) (isOpen_rDom : IsOpen rDom) (zero_mem_rDom : (0 : R) ∈ rDom)
    (step : U × R → R) (contDiffOn_step : ContDiffOn ℝ 1 step (uDom ×ˢ rDom))
    (mapsTo_state : MapsTo step (uDom ×ˢ rDom) rDom) :
    (RecurrentSpec.ofEndo uDom isOpen_uDom rDom isOpen_rDom zero_mem_rDom step
      contDiffOn_step mapsTo_state).uDom = uDom := by rfl

@[simp] lemma RecurrentSpec.ofEndo_rDom {U R : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup R] [NormedSpace ℝ R]
    (uDom : Set U) (isOpen_uDom : IsOpen uDom)
    (rDom : Set R) (isOpen_rDom : IsOpen rDom) (zero_mem_rDom : (0 : R) ∈ rDom)
    (step : U × R → R) (contDiffOn_step : ContDiffOn ℝ 1 step (uDom ×ˢ rDom))
    (mapsTo_state : MapsTo step (uDom ×ˢ rDom) rDom) :
    (RecurrentSpec.ofEndo uDom isOpen_uDom rDom isOpen_rDom zero_mem_rDom step
      contDiffOn_step mapsTo_state).rDom = rDom := by rfl

lemma RecurrentSpec.ofEndo_step_def {U R : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup R] [NormedSpace ℝ R]
    (uDom : Set U) (isOpen_uDom : IsOpen uDom)
    (rDom : Set R) (isOpen_rDom : IsOpen rDom) (zero_mem_rDom : (0 : R) ∈ rDom)
    (step : U × R → R) (contDiffOn_step : ContDiffOn ℝ 1 step (uDom ×ˢ rDom))
    (mapsTo_state : MapsTo step (uDom ×ˢ rDom) rDom) :
    (RecurrentSpec.ofEndo uDom isOpen_uDom rDom isOpen_rDom zero_mem_rDom step
      contDiffOn_step mapsTo_state).step = fun p ↦ (step p, step p) := by rfl

@[simp] lemma RecurrentSpec.ofEndo_step_apply {U R : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] [NormedAddCommGroup R] [NormedSpace ℝ R]
    (uDom : Set U) (isOpen_uDom : IsOpen uDom)
    (rDom : Set R) (isOpen_rDom : IsOpen rDom) (zero_mem_rDom : (0 : R) ∈ rDom)
    (step : U × R → R) (contDiffOn_step : ContDiffOn ℝ 1 step (uDom ×ˢ rDom))
    (mapsTo_state : MapsTo step (uDom ×ˢ rDom) rDom) (p : U × R) :
    (RecurrentSpec.ofEndo uDom isOpen_uDom rDom isOpen_rDom zero_mem_rDom step
      contDiffOn_step mapsTo_state).step p = (step p, step p) := by rfl

end RecurrentEndo

section RecurrentUnrolling

variable {U R O : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup O] [NormedSpace ℝ O]
  (spec : RecurrentSpec U R O)

/-- Unrolled recurrent state `r_t` under a constant input `u : U` (`r_0 = 0`). -/
def constState : ℕ → U → R
  | 0, _ => 0
  | t + 1, u => (spec.step (u, constState t u)).2

@[simp] lemma constState_zero (u : U) : constState spec 0 u = 0 := by rfl

@[simp] lemma constState_succ (t : ℕ) (u : U) :
    constState spec (t + 1) u = (spec.step (u, constState spec t u)).2 := by rfl

/-- Output at time `t` under a constant input `u : U`. -/
def constEval (t : ℕ) (u : U) : O := (spec.step (u, constState spec t u)).1

lemma constEval_def (t : ℕ) (u : U) :
    constEval spec t u = (spec.step (u, constState spec t u)).1 := by rfl

lemma constState_mem : ∀ (t : ℕ) {u : U}, u ∈ spec.uDom → constState spec t u ∈ spec.rDom
  | 0, _, _ => spec.zero_mem_rDom
  | t + 1, _, hu => spec.mapsTo_state ⟨hu, constState_mem t hu⟩

/-- At every step `t : ℕ`, `constState spec t` is `ContDiffOn ℝ 1` on `spec.uDom`. -/
theorem constState_contDiffOn : ∀ t : ℕ, ContDiffOn ℝ 1 (constState spec t) spec.uDom
  | 0 => contDiffOn_const
  | t + 1 =>
    contDiff_snd.comp_contDiffOn <| spec.contDiffOn_step.comp
      (contDiffOn_id.prodMk (constState_contDiffOn t)) fun _ hu ↦ ⟨hu, constState_mem spec t hu⟩

/-- At every step `t : ℕ`, `constEval spec t` is `ContDiffOn ℝ 1` on `spec.uDom`. -/
theorem constEval_contDiffOn (t : ℕ) : ContDiffOn ℝ 1 (constEval spec t) spec.uDom :=
  contDiff_fst.comp_contDiffOn <| spec.contDiffOn_step.comp
    (contDiffOn_id.prodMk (constState_contDiffOn spec t)) fun _ hu ↦ ⟨hu, constState_mem spec t hu⟩

/-- Unrolled recurrent state `r_t` along a time-varying input sequence `u : ℕ → U`
(`fig:recurrent_network_unrolled`). -/
def seqState (u : ℕ → U) : ℕ → R
  | 0 => 0
  | t + 1 => (spec.step (u t, seqState u t)).2

@[simp] lemma seqState_zero (u : ℕ → U) : seqState spec u 0 = 0 := by rfl

@[simp] lemma seqState_succ (u : ℕ → U) (t : ℕ) :
    seqState spec u (t + 1) = (spec.step (u t, seqState spec u t)).2 := by rfl

/-- Finite-horizon unrolled recurrent states `(r_0, ..., r_{T+1})` on `u : Fin (T + 1) → U`. -/
def seqStateFin (T : ℕ) (u : Fin (T + 1) → U) : Fin (T + 2) → R :=
  Fin.induction (0 : R) (fun t r ↦ (spec.step (u t, r)).2)

@[simp] lemma seqStateFin_zero (T : ℕ) (u : Fin (T + 1) → U) : seqStateFin spec T u 0 = 0 := by
  simp [seqStateFin]

@[simp] lemma seqStateFin_succ (T : ℕ) (u : Fin (T + 1) → U) (t : Fin (T + 1)) :
    seqStateFin spec T u t.succ = (spec.step (u t, seqStateFin spec T u t.castSucc)).2 := by
  simp [seqStateFin]

/-- Output at time `T` produced by unrolling `spec` along `u : Fin (T + 1) → U`. -/
def seqEval (T : ℕ) (u : Fin (T + 1) → U) : O :=
  (spec.step (u (Fin.last T), seqStateFin spec T u (Fin.last T).castSucc)).1

lemma seqEval_def (T : ℕ) (u : Fin (T + 1) → U) :
    seqEval spec T u =
      (spec.step (u (Fin.last T), seqStateFin spec T u (Fin.last T).castSucc)).1 := by rfl

lemma seqStateFin_mem (T : ℕ) {u : Fin (T + 1) → U}
    (hu : u ∈ Set.pi Set.univ fun _ : Fin (T + 1) ↦ spec.uDom) (t : Fin (T + 2)) :
    seqStateFin spec T u t ∈ spec.rDom := by
  refine Fin.induction (motive := fun s ↦ seqStateFin spec T u s ∈ spec.rDom) ?_ (fun s ih ↦ ?_) t
  · simpa using spec.zero_mem_rDom
  · rw [seqStateFin_succ]; exact spec.mapsTo_state ⟨hu s (mem_univ s), ih⟩

lemma seqStateFin_eq_seqState (T : ℕ) (u : Fin (T + 1) → U) (uExt : ℕ → U)
    (huExt : ∀ t : Fin (T + 1), uExt t.1 = u t) (t : Fin (T + 2)) :
    seqStateFin spec T u t = seqState spec uExt t.1 := by
  refine Fin.induction (motive := fun s ↦ seqStateFin spec T u s = seqState spec uExt s.1)
    rfl (fun s ih ↦ ?_) t
  rw [Fin.val_castSucc] at ih
  rw [seqStateFin_succ, Fin.val_succ, seqState, ← ih, huExt s]

/-- Each unrolled state `u ↦ seqStateFin spec T u t` is `ContDiffOn ℝ 1` on the product domain
`Set.pi Set.univ (fun _ ↦ spec.uDom)`. -/
theorem seqStateFin_contDiffOn (T : ℕ) (t : Fin (T + 2)) :
    ContDiffOn ℝ 1 (fun u : Fin (T + 1) → U ↦ seqStateFin spec T u t)
      (Set.pi Set.univ fun _ : Fin (T + 1) ↦ spec.uDom) := by
  let D : Set (Fin (T + 1) → U) := Set.pi Set.univ fun _ : Fin (T + 1) ↦ spec.uDom
  refine Fin.induction (motive := fun s ↦ ContDiffOn ℝ 1 (fun u ↦ seqStateFin spec T u s) D)
    (by simpa only [seqStateFin_zero] using contDiffOn_const) (fun s ih ↦ ?_) t
  simp_rw [seqStateFin_succ]
  exact contDiff_snd.comp_contDiffOn <| spec.contDiffOn_step.comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (T + 1) ↦ U)
      s).contDiff.contDiffOn.prodMk ih)
    fun _ hu ↦ ⟨hu s (mem_univ s), seqStateFin_mem spec T hu s.castSucc⟩

/-- The unrolled sequence output `u ↦ seqEval spec T u` is `ContDiffOn ℝ 1` on
`Set.pi Set.univ (fun _ ↦ spec.uDom)`. -/
theorem seqEval_contDiffOn (T : ℕ) :
    ContDiffOn ℝ 1 (seqEval spec T) (Set.pi Set.univ fun _ : Fin (T + 1) ↦ spec.uDom) :=
  contDiff_fst.comp_contDiffOn <| spec.contDiffOn_step.comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (T + 1) ↦ U)
      (Fin.last T)).contDiff.contDiffOn.prodMk
      (seqStateFin_contDiffOn spec T (Fin.last T).castSucc))
    fun _ hu ↦ ⟨hu (Fin.last T) (mem_univ _), seqStateFin_mem spec T hu (Fin.last T).castSucc⟩

/-- Open product domain `∏_{t=0}^T spec.uDom` in `Fin (T + 1) → U`. -/
lemma isOpen_pi_uDom (T : ℕ) :
    IsOpen (Set.pi Set.univ fun _ : Fin (T + 1) ↦ spec.uDom) :=
  isOpen_set_pi Set.finite_univ fun _ _ ↦ spec.isOpen_uDom

/-- If `⟨spec.uDom, spec.isOpen_uDom⟩` is connected, then the finite-horizon product domain
`⟨Set.pi Set.univ (fun _ : Fin (T + 1) ↦ spec.uDom), isOpen_pi_uDom spec T⟩` is connected. -/
lemma connectedSpace_pi_uDom (T : ℕ)
    [ConnectedSpace (⟨spec.uDom, spec.isOpen_uDom⟩ : TopologicalSpace.Opens U)] :
    ConnectedSpace (⟨Set.pi Set.univ fun _ : Fin (T + 1) ↦ spec.uDom, isOpen_pi_uDom spec T⟩ :
      TopologicalSpace.Opens (Fin (T + 1) → U)) :=
  isConnected_iff_connectedSpace.mp <| isConnected_univ_pi.2 fun _ ↦
    isConnected_iff_connectedSpace.mpr ‹_›

/-- Pullback `Manifold.SingularRiemannianMetric` on `⟨spec.uDom, spec.isOpen_uDom⟩` induced by
`constEval spec t` and an output metric `gOut` on `O`. -/
def constPullbackMetric (t : ℕ) (gOut : Manifold.SingularRiemannianMetric 𝓘(ℝ, O) 0 O) :
    Manifold.SingularRiemannianMetric 𝓘(ℝ, U) 0
      (⟨spec.uDom, spec.isOpen_uDom⟩ : TopologicalSpace.Opens U) :=
  pullbackFromAmbient ⟨spec.uDom, spec.isOpen_uDom⟩ (constEval spec t)
    ((zero_add (1 : ℕ∞ω)).symm ▸ constEval_contDiffOn spec t) gOut

lemma constPullbackMetric_def (t : ℕ) (gOut : Manifold.SingularRiemannianMetric 𝓘(ℝ, O) 0 O) :
    constPullbackMetric spec t gOut =
      pullbackFromAmbient ⟨spec.uDom, spec.isOpen_uDom⟩ (constEval spec t)
        ((zero_add (1 : ℕ∞ω)).symm ▸ constEval_contDiffOn spec t) gOut := by
  rfl

@[simp] lemma constPullbackMetric_form (t : ℕ)
    (gOut : Manifold.SingularRiemannianMetric 𝓘(ℝ, O) 0 O)
    (p : (⟨spec.uDom, spec.isOpen_uDom⟩ : TopologicalSpace.Opens U))
    (v w : TangentSpace 𝓘(ℝ, U) p) :
    (constPullbackMetric spec t gOut).form p v w =
      gOut.form (constEval spec t p.1)
        ((tangentToAmbient (constEval spec t p.1)).symm
          (fderiv ℝ (constEval spec t) p.1 (tangentToAmbient p v)))
        ((tangentToAmbient (constEval spec t p.1)).symm
          (fderiv ℝ (constEval spec t) p.1 (tangentToAmbient p w))) :=
  by rw [constPullbackMetric_def, pullbackFromAmbient_form, restrictToAmbient_apply]

/-- Membership characterization for the null subspace of `constPullbackMetric`. -/
theorem mem_nullSubspace_constPullbackMetric_iff (t : ℕ)
    (gOut : Manifold.SingularRiemannianMetric 𝓘(ℝ, O) 0 O) (hg : gOut.IsPosDef)
    (p : (⟨spec.uDom, spec.isOpen_uDom⟩ : TopologicalSpace.Opens U))
    (v : TangentSpace 𝓘(ℝ, U) p) :
    v ∈ (constPullbackMetric spec t gOut).nullSubspace p ↔
      fderiv ℝ (constEval spec t) p.1 (tangentToAmbient p v) = 0 :=
  mem_nullSubspace_pullbackFromAmbient_iff ⟨spec.uDom, spec.isOpen_uDom⟩ (constEval spec t)
    ((zero_add (1 : ℕ∞ω)).symm ▸ constEval_contDiffOn spec t) gOut hg p v

/-- The null subspace of `constPullbackMetric` at `p` identifies via `tangentToAmbient p` with
`Ker(D(constEval spec t)_p)`. -/
theorem nullSubspace_constPullbackMetric_eq_ker_fderiv (t : ℕ)
    (gOut : Manifold.SingularRiemannianMetric 𝓘(ℝ, O) 0 O) (hg : gOut.IsPosDef)
    (p : (⟨spec.uDom, spec.isOpen_uDom⟩ : TopologicalSpace.Opens U)) :
    Submodule.map (tangentToAmbient p).toLinearMap
        ((constPullbackMetric spec t gOut).nullSubspace p) =
      (fderiv ℝ (constEval spec t) p.1).ker :=
  nullSubspace_pullbackFromAmbient_eq_ker_fderiv ⟨spec.uDom, spec.isOpen_uDom⟩ (constEval spec t)
    ((zero_add (1 : ℕ∞ω)).symm ▸ constEval_contDiffOn spec t) gOut hg p

/-- For positive-definite `gOut` on `O`, points in `spec.uDom` joined by a null curve for
`constPullbackMetric spec t gOut` have equal `constEval spec t` outputs. -/
theorem constEval_eq_of_nullCurveEquiv (t : ℕ)
    (gOut : Manifold.SingularRiemannianMetric 𝓘(ℝ, O) 0 O) (hg : gOut.IsPosDef)
    {x y : (⟨spec.uDom, spec.isOpen_uDom⟩ : TopologicalSpace.Opens U)}
    (h : NullCurveEquiv (constPullbackMetric spec t gOut) x y) :
    constEval spec t x.1 = constEval spec t y.1 :=
  eq_of_nullCurveEquiv_pullbackFromAmbient ⟨spec.uDom, spec.isOpen_uDom⟩ (constEval spec t)
    ((zero_add (1 : ℕ∞ω)).symm ▸ constEval_contDiffOn spec t) gOut hg h

/-- For positive-definite `gOut` on finite-dimensional `O`, metrically equivalent points in a
connected `spec.uDom` have equal `constEval spec t` outputs. -/
theorem constEval_eq_of_metricEquiv [FiniteDimensional ℝ O]
    [ConnectedSpace (⟨spec.uDom, spec.isOpen_uDom⟩ : TopologicalSpace.Opens U)]
    (t : ℕ) (gOut : Manifold.SingularRiemannianMetric 𝓘(ℝ, O) 0 O) (hg : gOut.IsPosDef)
    {x y : (⟨spec.uDom, spec.isOpen_uDom⟩ : TopologicalSpace.Opens U)}
    (h : MetricEquiv (constPullbackMetric spec t gOut) x y) :
    constEval spec t x.1 = constEval spec t y.1 :=
  eq_of_metricEquiv_pullbackFromAmbient ⟨spec.uDom, spec.isOpen_uDom⟩ (constEval spec t)
    ((zero_add (1 : ℕ∞ω)).symm ▸ constEval_contDiffOn spec t) gOut hg h

/-- Pullback `Manifold.SingularRiemannianMetric` on the finite-horizon sequence domain
`∏_{t=0}^T spec.uDom` induced by `seqEval spec T` and an output metric `gOut` on `O`. -/
def seqPullbackMetric (T : ℕ) (gOut : Manifold.SingularRiemannianMetric 𝓘(ℝ, O) 0 O) :
    Manifold.SingularRiemannianMetric 𝓘(ℝ, Fin (T + 1) → U) 0
      (⟨Set.pi Set.univ fun _ : Fin (T + 1) ↦ spec.uDom, isOpen_pi_uDom spec T⟩ :
        TopologicalSpace.Opens (Fin (T + 1) → U)) :=
  pullbackFromAmbient
    ⟨Set.pi Set.univ fun _ : Fin (T + 1) ↦ spec.uDom, isOpen_pi_uDom spec T⟩
    (seqEval spec T) ((zero_add (1 : ℕ∞ω)).symm ▸ seqEval_contDiffOn spec T) gOut

lemma seqPullbackMetric_def (T : ℕ) (gOut : Manifold.SingularRiemannianMetric 𝓘(ℝ, O) 0 O) :
    seqPullbackMetric spec T gOut =
      pullbackFromAmbient
        ⟨Set.pi Set.univ fun _ : Fin (T + 1) ↦ spec.uDom, isOpen_pi_uDom spec T⟩
        (seqEval spec T) ((zero_add (1 : ℕ∞ω)).symm ▸ seqEval_contDiffOn spec T) gOut := by
  rfl

@[simp] lemma seqPullbackMetric_form (T : ℕ)
    (gOut : Manifold.SingularRiemannianMetric 𝓘(ℝ, O) 0 O)
    (p : (⟨Set.pi Set.univ fun _ : Fin (T + 1) ↦ spec.uDom, isOpen_pi_uDom spec T⟩ :
      TopologicalSpace.Opens (Fin (T + 1) → U)))
    (v w : TangentSpace 𝓘(ℝ, Fin (T + 1) → U) p) :
    (seqPullbackMetric spec T gOut).form p v w =
      gOut.form (seqEval spec T p.1)
        ((tangentToAmbient (seqEval spec T p.1)).symm
          (fderiv ℝ (seqEval spec T) p.1 (tangentToAmbient p v)))
        ((tangentToAmbient (seqEval spec T p.1)).symm
          (fderiv ℝ (seqEval spec T) p.1 (tangentToAmbient p w))) :=
  by rw [seqPullbackMetric_def, pullbackFromAmbient_form, restrictToAmbient_apply]

/-- Membership characterization for the null subspace of `seqPullbackMetric`. -/
theorem mem_nullSubspace_seqPullbackMetric_iff (T : ℕ)
    (gOut : Manifold.SingularRiemannianMetric 𝓘(ℝ, O) 0 O) (hg : gOut.IsPosDef)
    (p : (⟨Set.pi Set.univ fun _ : Fin (T + 1) ↦ spec.uDom, isOpen_pi_uDom spec T⟩ :
      TopologicalSpace.Opens (Fin (T + 1) → U)))
    (v : TangentSpace 𝓘(ℝ, Fin (T + 1) → U) p) :
    v ∈ (seqPullbackMetric spec T gOut).nullSubspace p ↔
      fderiv ℝ (seqEval spec T) p.1 (tangentToAmbient p v) = 0 :=
  mem_nullSubspace_pullbackFromAmbient_iff
    ⟨Set.pi Set.univ fun _ : Fin (T + 1) ↦ spec.uDom, isOpen_pi_uDom spec T⟩
    (seqEval spec T) ((zero_add (1 : ℕ∞ω)).symm ▸ seqEval_contDiffOn spec T) gOut hg p v

/-- The null subspace of `seqPullbackMetric` at `p` identifies via `tangentToAmbient p` with
`Ker(D(seqEval spec T)_p)`. -/
theorem nullSubspace_seqPullbackMetric_eq_ker_fderiv (T : ℕ)
    (gOut : Manifold.SingularRiemannianMetric 𝓘(ℝ, O) 0 O) (hg : gOut.IsPosDef)
    (p : (⟨Set.pi Set.univ fun _ : Fin (T + 1) ↦ spec.uDom, isOpen_pi_uDom spec T⟩ :
      TopologicalSpace.Opens (Fin (T + 1) → U))) :
    Submodule.map (tangentToAmbient p).toLinearMap
        ((seqPullbackMetric spec T gOut).nullSubspace p) =
      (fderiv ℝ (seqEval spec T) p.1).ker :=
  nullSubspace_pullbackFromAmbient_eq_ker_fderiv
    ⟨Set.pi Set.univ fun _ : Fin (T + 1) ↦ spec.uDom, isOpen_pi_uDom spec T⟩
    (seqEval spec T) ((zero_add (1 : ℕ∞ω)).symm ▸ seqEval_contDiffOn spec T) gOut hg p

/-- For positive-definite `gOut` on `O`, input sequences joined by a null curve for
`seqPullbackMetric spec T gOut` have equal `seqEval spec T` outputs. -/
theorem seqEval_eq_of_nullCurveEquiv (T : ℕ)
    (gOut : Manifold.SingularRiemannianMetric 𝓘(ℝ, O) 0 O) (hg : gOut.IsPosDef)
    {x y : (⟨Set.pi Set.univ fun _ : Fin (T + 1) ↦ spec.uDom, isOpen_pi_uDom spec T⟩ :
      TopologicalSpace.Opens (Fin (T + 1) → U))}
    (h : NullCurveEquiv (seqPullbackMetric spec T gOut) x y) :
    seqEval spec T x.1 = seqEval spec T y.1 :=
  eq_of_nullCurveEquiv_pullbackFromAmbient
    ⟨Set.pi Set.univ fun _ : Fin (T + 1) ↦ spec.uDom, isOpen_pi_uDom spec T⟩
    (seqEval spec T) ((zero_add (1 : ℕ∞ω)).symm ▸ seqEval_contDiffOn spec T) gOut hg h

/-- For positive-definite `gOut` on finite-dimensional `O`, metrically equivalent sequences in a
connected product domain have equal `seqEval spec T` outputs. -/
theorem seqEval_eq_of_metricEquiv [FiniteDimensional ℝ O] (T : ℕ)
    [ConnectedSpace (⟨Set.pi Set.univ fun _ : Fin (T + 1) ↦ spec.uDom, isOpen_pi_uDom spec T⟩ :
      TopologicalSpace.Opens (Fin (T + 1) → U))]
    (gOut : Manifold.SingularRiemannianMetric 𝓘(ℝ, O) 0 O) (hg : gOut.IsPosDef)
    {x y : (⟨Set.pi Set.univ fun _ : Fin (T + 1) ↦ spec.uDom, isOpen_pi_uDom spec T⟩ :
      TopologicalSpace.Opens (Fin (T + 1) → U))}
    (h : MetricEquiv (seqPullbackMetric spec T gOut) x y) :
    seqEval spec T x.1 = seqEval spec T y.1 :=
  eq_of_metricEquiv_pullbackFromAmbient
    ⟨Set.pi Set.univ fun _ : Fin (T + 1) ↦ spec.uDom, isOpen_pi_uDom spec T⟩
    (seqEval spec T) ((zero_add (1 : ℕ∞ω)).symm ▸ seqEval_contDiffOn spec T) gOut hg h

/-- Convenience corollary of `seqEval_eq_of_metricEquiv` assuming connectedness of `spec.uDom`. -/
theorem seqEval_eq_of_metricEquiv_of_connected_uDom [FiniteDimensional ℝ O]
    [ConnectedSpace (⟨spec.uDom, spec.isOpen_uDom⟩ : TopologicalSpace.Opens U)]
    (T : ℕ) (gOut : Manifold.SingularRiemannianMetric 𝓘(ℝ, O) 0 O) (hg : gOut.IsPosDef)
    {x y : (⟨Set.pi Set.univ fun _ : Fin (T + 1) ↦ spec.uDom, isOpen_pi_uDom spec T⟩ :
      TopologicalSpace.Opens (Fin (T + 1) → U))}
    (h : MetricEquiv (seqPullbackMetric spec T gOut) x y) :
    seqEval spec T x.1 = seqEval spec T y.1 :=
  let _ := connectedSpace_pi_uDom spec T
  seqEval_eq_of_metricEquiv spec T gOut hg h

end RecurrentUnrolling

/-- For `RecurrentSpec.ofEndo`, the output at step `t` under constant input `u` equals the next
state `r_{t+1}` (`fig:recurrent_network_unrolled`). -/
theorem constEval_ofEndo {U R : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup R] [NormedSpace ℝ R]
    (uDom : Set U) (isOpen_uDom : IsOpen uDom)
    (rDom : Set R) (isOpen_rDom : IsOpen rDom) (zero_mem_rDom : (0 : R) ∈ rDom)
    (step : U × R → R) (contDiffOn_step : ContDiffOn ℝ 1 step (uDom ×ˢ rDom))
    (mapsTo_state : MapsTo step (uDom ×ˢ rDom) rDom) (t : ℕ) (u : U) :
    let spec := RecurrentSpec.ofEndo uDom isOpen_uDom rDom isOpen_rDom zero_mem_rDom step
      contDiffOn_step mapsTo_state
    constEval spec t u = constState spec (t + 1) u := by
  intro spec; rw [constEval_def, constState_succ]; simp [spec]

/-- For `RecurrentSpec.ofEndo`, the sequence output at horizon `T` equals the final unrolled
state `r_{T+1}` (`fig:recurrent_network_unrolled`). -/
theorem seqEval_ofEndo {U R : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup R] [NormedSpace ℝ R]
    (uDom : Set U) (isOpen_uDom : IsOpen uDom)
    (rDom : Set R) (isOpen_rDom : IsOpen rDom) (zero_mem_rDom : (0 : R) ∈ rDom)
    (step : U × R → R) (contDiffOn_step : ContDiffOn ℝ 1 step (uDom ×ˢ rDom))
    (mapsTo_state : MapsTo step (uDom ×ˢ rDom) rDom) (T : ℕ) (u : Fin (T + 1) → U) :
    let spec := RecurrentSpec.ofEndo uDom isOpen_uDom rDom isOpen_rDom zero_mem_rDom step
      contDiffOn_step mapsTo_state
    seqEval spec T u = seqStateFin spec T u (Fin.last (T + 1)) := by
  intro spec
  rw [seqEval_def, show Fin.last (T + 1) = (Fin.last T).succ from rfl, seqStateFin_succ]
  simp [spec]

/-! #### Time-Dependent Equivalence Classes and Pullback Metrics Witness -/

/-- Explicit smooth recurrent witness with `U = ℝ²`, `R = ℝ`, `O = ℝ` and step
`((u₀, u₁), r) ↦ (u₀ + r, tanh u₁)`. -/
def recurrentTimeWitness : RecurrentSpec (EuclideanSpace ℝ (Fin 2)) ℝ ℝ where
  uDom := Set.univ; isOpen_uDom := isOpen_univ
  rDom := Set.univ; isOpen_rDom := isOpen_univ; zero_mem_rDom := mem_univ 0
  step p := (p.1 0 + p.2, Real.tanh (p.1 1))
  contDiffOn_step :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_fst).add
      contDiff_snd).prodMk
      (contDiff_tanh_one.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_fst)) |>.contDiffOn
  mapsTo_state := mapsTo_univ _ _

/-- Pullback `Manifold.SingularRiemannianMetric` on `U = ℝ²` induced by
`constEval recurrentTimeWitness t` at step `t`. -/
def recurrentTimeMetric (t : ℕ) :
    Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))) :=
  pullbackFromAmbient ⊤ (constEval recurrentTimeWitness t)
    (by simpa [recurrentTimeWitness] using constEval_contDiffOn recurrentTimeWitness t)
    (ofEuclidean ℝ 0)

lemma recurrentTimeMetric_def (t : ℕ) :
    recurrentTimeMetric t =
      pullbackFromAmbient ⊤ (constEval recurrentTimeWitness t)
        (by simpa [recurrentTimeWitness] using constEval_contDiffOn recurrentTimeWitness t)
        (ofEuclidean ℝ 0) := by
  rfl

private lemma recurrentTimeWitness_eval0 (u : EuclideanSpace ℝ (Fin 2)) :
    constEval recurrentTimeWitness 0 u = u 0 := by simp [constEval, recurrentTimeWitness]

private lemma recurrentTimeWitness_eval1 (u : EuclideanSpace ℝ (Fin 2)) :
    constEval recurrentTimeWitness 1 u = u 0 + Real.tanh (u 1) := by
  simp [constEval, recurrentTimeWitness]

/-- At `t = 0` and `t = 1`, `recurrentTimeWitness` produces `C^1` submersions with strictly
distinct level-set equivalence classes, distinct pullback metrics, and distinct null subspaces at
every point `p : (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))`. -/
theorem recurrent_equivClasses_time_dependent :
    IsSubmersionOnOpen Set.univ (constEval recurrentTimeWitness 0) ∧
    IsSubmersionOnOpen Set.univ (constEval recurrentTimeWitness 1) ∧
    (∃ x y : EuclideanSpace ℝ (Fin 2),
      LevelCurveEquiv Set.univ (constEval recurrentTimeWitness 0) x y ∧
      ¬ LevelCurveEquiv Set.univ (constEval recurrentTimeWitness 1) x y) ∧
    ({y | LevelCurveEquiv Set.univ (constEval recurrentTimeWitness 0) 0 y} ≠
      {y | LevelCurveEquiv Set.univ (constEval recurrentTimeWitness 1) 0 y}) ∧
    (∀ p : (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))),
      (recurrentTimeMetric 0).nullSubspace p ≠ (recurrentTimeMetric 1).nullSubspace p) ∧
    recurrentTimeMetric 0 ≠ recurrentTimeMetric 1 := by
  have hfun0 : constEval recurrentTimeWitness 0 =
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    funext recurrentTimeWitness_eval0
  have hfderiv0 : ∀ p, fderiv ℝ (constEval recurrentTimeWitness 0) p =
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) := fun p ↦ by rw [hfun0, ContinuousLinearMap.fderiv]
  have hhas1 : ∀ p, HasFDerivAt (constEval recurrentTimeWitness 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (1 / Real.cosh (p 1) ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p := fun p ↦ by
    rw [funext recurrentTimeWitness_eval1]
    have ht := (Real.hasDerivAt_tanh (p 1)).comp_hasFDerivAt p
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.add ht
  have hsub0 : IsSubmersionOnOpen Set.univ (constEval recurrentTimeWitness 0) :=
    (isSubmersionOnOpen_iff_surjective_fderiv _).2
      ⟨by simpa [recurrentTimeWitness] using constEval_contDiffOn recurrentTimeWitness 0,
        fun p _ w ↦ ⟨EuclideanSpace.single 0 w, by rw [hfderiv0 p]; simp⟩⟩
  have hsub1 : IsSubmersionOnOpen Set.univ (constEval recurrentTimeWitness 1) :=
    (isSubmersionOnOpen_iff_surjective_fderiv _).2
      ⟨by simpa [recurrentTimeWitness] using constEval_contDiffOn recurrentTimeWitness 1,
        fun p _ w ↦ ⟨EuclideanSpace.single 0 w, by rw [(hhas1 p).fderiv]; simp⟩⟩
  let y0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hlev0 : LevelCurveEquiv Set.univ (constEval recurrentTimeWitness 0) 0 y0 :=
    (levelCurveEquiv_def _ _ _ _).2
      ⟨mem_univ 0, fun t : ℝ ↦ t • y0,
        .of_contMDiffOn zero_lt_one (contDiff_id.smul contDiff_const).contMDiff.contMDiffOn,
        fun _ _ ↦ mem_univ _, zero_smul ℝ y0, one_smul ℝ y0,
        fun s _ ↦ by simp [recurrentTimeWitness_eval0, y0]⟩
  have hnlev1 : ¬ LevelCurveEquiv Set.univ (constEval recurrentTimeWitness 1) 0 y0 := by
    intro h
    obtain ⟨_, γ, _, _, _, h1, hconst⟩ := (levelCurveEquiv_def _ _ _ _).1 h
    have hval := hconst 1 ⟨zero_le_one, le_rfl⟩; rw [h1] at hval
    have hth : Real.tanh (1 : ℝ) ≠ 0 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_ne_zero (Real.sinh_pos_iff.2 one_pos).ne' (Real.cosh_pos 1).ne'
    have h1val : constEval recurrentTimeWitness 1 y0 = Real.tanh 1 := by
      simp [constEval, recurrentTimeWitness, y0]
    have h0val : constEval recurrentTimeWitness 1 0 = 0 := by
      simp [constEval, recurrentTimeWitness, Real.tanh_zero]
    rw [h1val, h0val] at hval; exact hth hval
  have hsetne : {y | LevelCurveEquiv Set.univ (constEval recurrentTimeWitness 0) 0 y} ≠
      {y | LevelCurveEquiv Set.univ (constEval recurrentTimeWitness 1) 0 y} := fun heq ↦
    hnlev1 (((Set.ext_iff.1 heq) y0).1 hlev0)
  have hkerne : ∀ p : (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))),
      (recurrentTimeMetric 0).nullSubspace p ≠ (recurrentTimeMetric 1).nullSubspace p := by
    intro p heq
    have hmap0 := nullSubspace_pullbackFromAmbient_eq_ker_fderiv ⊤
      (constEval recurrentTimeWitness 0)
      (by simpa [recurrentTimeWitness] using constEval_contDiffOn recurrentTimeWitness 0)
      (ofEuclidean ℝ 0) (isPosDef_ofEuclidean 0) p
    have hmap1 := nullSubspace_pullbackFromAmbient_eq_ker_fderiv ⊤
      (constEval recurrentTimeWitness 1)
      (by simpa [recurrentTimeWitness] using constEval_contDiffOn recurrentTimeWitness 1)
      (ofEuclidean ℝ 0) (isPosDef_ofEuclidean 0) p
    have hy0 : y0 ∈ (fderiv ℝ (constEval recurrentTimeWitness 0) p.1).ker := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hfderiv0 p.1]; simp [y0]
    rw [← hmap0, ← recurrentTimeMetric_def 0, heq, recurrentTimeMetric_def 1, hmap1,
      LinearMap.mem_ker, ContinuousLinearMap.coe_coe, (hhas1 p.1).fderiv] at hy0
    have hev : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (1 / Real.cosh (p.1 1) ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) y0 =
        1 / Real.cosh (p.1 1) ^ 2 := by simp [y0]
    rw [hev, one_div, inv_eq_zero, sq_eq_zero_iff] at hy0
    exact (Real.cosh_pos (p.1 1)).ne' hy0
  exact ⟨hsub0, hsub1, ⟨0, y0, hlev0, hnlev1⟩, hsetne, hkerne,
    fun heq ↦ hkerne ⟨0, trivial⟩ (by rw [heq])⟩

/-! #### Euclidean LSTM Bridge and Witness (`fig:lstm`) -/

/-- Euclidean-space wrapper of `NeuralNetwork.LstmCell.step`, mapping `(x, (h, c))` to
`(h', c')`. -/
def lstmStepEuclid {inDim hidDim : ℕ} (cell : NeuralNetwork.LstmCell inDim hidDim)
    (p : EuclideanSpace ℝ (Fin inDim) ×
      (EuclideanSpace ℝ (Fin hidDim) × EuclideanSpace ℝ (Fin hidDim))) :
    EuclideanSpace ℝ (Fin hidDim) × EuclideanSpace ℝ (Fin hidDim) :=
  let res := cell.step p.1.ofLp (p.2.1.ofLp, p.2.2.ofLp)
  (WithLp.toLp 2 res.1, WithLp.toLp 2 res.2)

lemma lstmStepEuclid_def {inDim hidDim : ℕ} (cell : NeuralNetwork.LstmCell inDim hidDim)
    (p : EuclideanSpace ℝ (Fin inDim) ×
      (EuclideanSpace ℝ (Fin hidDim) × EuclideanSpace ℝ (Fin hidDim))) :
    lstmStepEuclid cell p =
      (WithLp.toLp 2 (cell.step p.1.ofLp (p.2.1.ofLp, p.2.2.ofLp)).1,
        WithLp.toLp 2 (cell.step p.1.ofLp (p.2.1.ofLp, p.2.2.ofLp)).2) := by rfl

@[simp] lemma lstmStepEuclid_fst_apply {inDim hidDim : ℕ}
    (cell : NeuralNetwork.LstmCell inDim hidDim)
    (p : EuclideanSpace ℝ (Fin inDim) ×
      (EuclideanSpace ℝ (Fin hidDim) × EuclideanSpace ℝ (Fin hidDim))) (j : Fin hidDim) :
    (lstmStepEuclid cell p).1 j = (cell.step p.1.ofLp (p.2.1.ofLp, p.2.2.ofLp)).1 j := by rfl

@[simp] lemma lstmStepEuclid_snd_apply {inDim hidDim : ℕ}
    (cell : NeuralNetwork.LstmCell inDim hidDim)
    (p : EuclideanSpace ℝ (Fin inDim) ×
      (EuclideanSpace ℝ (Fin hidDim) × EuclideanSpace ℝ (Fin hidDim))) (j : Fin hidDim) :
    (lstmStepEuclid cell p).2 j = (cell.step p.1.ofLp (p.2.1.ofLp, p.2.2.ofLp)).2 j := by rfl

/-- Smoothness (`ContDiff ℝ ⊤`) of `lstmStepEuclid` via `LstmCell.contDiff_step_uncurry`. -/
theorem lstmStepEuclid_contDiff {inDim hidDim : ℕ} (cell : NeuralNetwork.LstmCell inDim hidDim) :
    ContDiff ℝ ⊤ (lstmStepEuclid cell) := by
  have hin : ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin inDim) ×
          (EuclideanSpace ℝ (Fin hidDim) × EuclideanSpace ℝ (Fin hidDim)) ↦
        (ofLpCLM inDim p.1, (ofLpCLM hidDim p.2.1, ofLpCLM hidDim p.2.2))) :=
    (((ofLpCLM inDim).contDiff (n := ⊤)).comp contDiff_fst).prodMk
      ((((ofLpCLM hidDim).contDiff (n := ⊤)).comp (contDiff_fst.comp contDiff_snd)).prodMk
        (((ofLpCLM hidDim).contDiff (n := ⊤)).comp (contDiff_snd.comp contDiff_snd)))
  have hcomp := (cell.contDiff_step_uncurry (k := ⊤)).comp hin
  exact (((toLpCLM hidDim).contDiff (n := ⊤)).comp (contDiff_fst.comp hcomp)).prodMk
    (((toLpCLM hidDim).contDiff (n := ⊤)).comp (contDiff_snd.comp hcomp))

/-- Strict `(-1, 1)` hidden-state bound for `lstmStepEuclid` via
`LstmCell.abs_step_fst_lt_one`. -/
theorem lstmStepEuclid_abs_fst_lt_one {inDim hidDim : ℕ}
    (cell : NeuralNetwork.LstmCell inDim hidDim)
    (p : EuclideanSpace ℝ (Fin inDim) ×
      (EuclideanSpace ℝ (Fin hidDim) × EuclideanSpace ℝ (Fin hidDim))) (j : Fin hidDim) :
    |(lstmStepEuclid cell p).1 j| < 1 :=
  cell.abs_step_fst_lt_one p.1.ofLp (p.2.1.ofLp, p.2.2.ofLp) j

/-- View any `NeuralNetwork.LstmCell` as a `RecurrentSpec` (`fig:lstm`, `def:recurrent_layer`). -/
def lstmRecurrentSpec {inDim hidDim : ℕ} (cell : NeuralNetwork.LstmCell inDim hidDim) :
    RecurrentSpec (EuclideanSpace ℝ (Fin inDim))
      (EuclideanSpace ℝ (Fin hidDim) × EuclideanSpace ℝ (Fin hidDim))
      (EuclideanSpace ℝ (Fin hidDim)) where
  uDom := Set.univ; isOpen_uDom := isOpen_univ
  rDom := Set.univ; isOpen_rDom := isOpen_univ; zero_mem_rDom := mem_univ 0
  step p := ((lstmStepEuclid cell p).1, lstmStepEuclid cell p)
  contDiffOn_step :=
    ((contDiff_fst.comp (lstmStepEuclid_contDiff cell)).prodMk
      (lstmStepEuclid_contDiff cell)).contDiffOn.of_le le_top
  mapsTo_state := mapsTo_univ _ _

/-- Euclidean forward state-pair unrolling of an LSTM cell. -/
def lstmEvalPairsEuclid {inDim hidDim seqLen : ℕ} (cell : NeuralNetwork.LstmCell inDim hidDim)
    (init : EuclideanSpace ℝ (Fin hidDim) × EuclideanSpace ℝ (Fin hidDim))
    (x : Fin seqLen → EuclideanSpace ℝ (Fin inDim)) :
    Fin (seqLen + 1) → EuclideanSpace ℝ (Fin hidDim) × EuclideanSpace ℝ (Fin hidDim) :=
  fun t ↦
    let res := cell.evalForwardPairs (init.1.ofLp, init.2.ofLp) (fun s ↦ (x s).ofLp) t
    (WithLp.toLp 2 res.1, WithLp.toLp 2 res.2)

/-- Zero-initialized Euclidean final forward hidden state `h_T` of an LSTM cell. -/
def lstmEvalFinalEuclid {inDim hidDim seqLen : ℕ} (cell : NeuralNetwork.LstmCell inDim hidDim)
    (x : Fin seqLen → EuclideanSpace ℝ (Fin inDim)) : EuclideanSpace ℝ (Fin hidDim) :=
  WithLp.toLp 2 (cell.evalForwardFinal (fun s ↦ (x s).ofLp))

@[simp] lemma lstmEvalFinalEuclid_apply {inDim hidDim seqLen : ℕ}
    (cell : NeuralNetwork.LstmCell inDim hidDim)
    (x : Fin seqLen → EuclideanSpace ℝ (Fin inDim)) (j : Fin hidDim) :
    lstmEvalFinalEuclid cell x j = cell.evalForwardFinal (fun s ↦ (x s).ofLp) j := by rfl

/-- Smoothness (`ContDiff ℝ ⊤`) of `lstmEvalPairsEuclid` via
`LstmCell.contDiff_evalForwardPairs`. -/
theorem lstmEvalPairsEuclid_contDiff {inDim hidDim seqLen : ℕ}
    (cell : NeuralNetwork.LstmCell inDim hidDim)
    (init : EuclideanSpace ℝ (Fin hidDim) × EuclideanSpace ℝ (Fin hidDim)) :
    ContDiff ℝ ⊤ (lstmEvalPairsEuclid cell init (seqLen := seqLen)) := by
  have hcomp :=
    (cell.contDiff_evalForwardPairs (seqLen := seqLen) (init.1.ofLp, init.2.ofLp) (k := ⊤)).comp <|
      contDiff_pi.2 fun s ↦ ((ofLpCLM inDim).contDiff (n := ⊤)).comp (contDiff_apply ℝ _ s)
  refine contDiff_pi.2 fun t ↦ ?_
  have ht := (contDiff_apply ℝ _ t).comp hcomp
  exact (((toLpCLM hidDim).contDiff (n := ⊤)).comp (contDiff_fst.comp ht)).prodMk
    (((toLpCLM hidDim).contDiff (n := ⊤)).comp (contDiff_snd.comp ht))

/-- Smoothness (`ContDiff ℝ ⊤`) of `lstmEvalFinalEuclid` via
`LstmCell.contDiff_evalForwardFinal`. -/
theorem lstmEvalFinalEuclid_contDiff {inDim hidDim seqLen : ℕ}
    (cell : NeuralNetwork.LstmCell inDim hidDim) :
    ContDiff ℝ ⊤ (lstmEvalFinalEuclid cell (seqLen := seqLen)) :=
  ((toLpCLM hidDim).contDiff (n := ⊤)).comp <|
    (cell.contDiff_evalForwardFinal (seqLen := seqLen) (k := ⊤)).comp <|
      contDiff_pi.2 fun s ↦ ((ofLpCLM inDim).contDiff (n := ⊤)).comp (contDiff_apply ℝ _ s)

/-- Strict `(-1, 1)` bound on `lstmEvalFinalEuclid` via `LstmCell.abs_evalForwardFinal_lt_one`. -/
theorem lstmEvalFinalEuclid_abs_lt_one {inDim hidDim seqLen : ℕ}
    (cell : NeuralNetwork.LstmCell inDim hidDim)
    (x : Fin seqLen → EuclideanSpace ℝ (Fin inDim)) (j : Fin hidDim) :
    |lstmEvalFinalEuclid cell x j| < 1 :=
  cell.abs_evalForwardFinal_lt_one (fun s ↦ (x s).ofLp) j

/-- Pullback `Manifold.SingularRiemannianMetric` on the single-step LSTM manifold
`ℝ^{inDim} × (ℝ^{hidDim} × ℝ^{hidDim})`. -/
def lstmStepPullbackMetric {inDim hidDim : ℕ} (cell : NeuralNetwork.LstmCell inDim hidDim) :
    Manifold.SingularRiemannianMetric
      𝓘(ℝ, EuclideanSpace ℝ (Fin inDim) ×
        (EuclideanSpace ℝ (Fin hidDim) × EuclideanSpace ℝ (Fin hidDim))) 0
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin inDim) ×
        (EuclideanSpace ℝ (Fin hidDim) × EuclideanSpace ℝ (Fin hidDim)))) :=
  pullbackFromAmbient ⊤ (fun p ↦ (lstmStepEuclid cell p).1)
    ((contDiff_fst.comp (lstmStepEuclid_contDiff cell)).contDiffOn.of_le le_top)
    (ofEuclidean (EuclideanSpace ℝ (Fin hidDim)) 0)

lemma lstmStepPullbackMetric_def {inDim hidDim : ℕ} (cell : NeuralNetwork.LstmCell inDim hidDim) :
    lstmStepPullbackMetric cell =
      pullbackFromAmbient ⊤ (fun p ↦ (lstmStepEuclid cell p).1)
        ((contDiff_fst.comp (lstmStepEuclid_contDiff cell)).contDiffOn.of_le le_top)
        (ofEuclidean (EuclideanSpace ℝ (Fin hidDim)) 0) := by
  rfl

/-- Pullback `Manifold.SingularRiemannianMetric` on `Fin seqLen → ℝ^{inDim}` induced by
`lstmEvalFinalEuclid`. -/
def lstmEvalFinalPullbackMetric {inDim hidDim : ℕ} (cell : NeuralNetwork.LstmCell inDim hidDim)
    (seqLen : ℕ) :
    Manifold.SingularRiemannianMetric 𝓘(ℝ, Fin seqLen → EuclideanSpace ℝ (Fin inDim)) 0
      (⊤ : TopologicalSpace.Opens (Fin seqLen → EuclideanSpace ℝ (Fin inDim))) :=
  pullbackFromAmbient ⊤ (lstmEvalFinalEuclid cell (seqLen := seqLen))
    ((lstmEvalFinalEuclid_contDiff cell).contDiffOn.of_le le_top)
    (ofEuclidean (EuclideanSpace ℝ (Fin hidDim)) 0)

lemma lstmEvalFinalPullbackMetric_def {inDim hidDim : ℕ}
    (cell : NeuralNetwork.LstmCell inDim hidDim) (seqLen : ℕ) :
    lstmEvalFinalPullbackMetric cell seqLen =
      pullbackFromAmbient ⊤ (lstmEvalFinalEuclid cell (seqLen := seqLen))
        ((lstmEvalFinalEuclid_contDiff cell).contDiffOn.of_le le_top)
        (ofEuclidean (EuclideanSpace ℝ (Fin hidDim)) 0) := by
  rfl

/-- Concrete non-trivial `1`-input `1`-hidden `LstmCell 1 1` witness. -/
def lstmWitness : NeuralNetwork.LstmCell 1 1 where
  inputGate := ⟨!![1], 0, 0⟩; forgetGate := ⟨0, 0, 0⟩
  cellGate := ⟨!![1], 0, 0⟩; outputGate := ⟨0, 0, 0⟩

private lemma lstmWitness_step_fst_coord
    (p : EuclideanSpace ℝ (Fin 1) × (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) :
    (lstmStepEuclid lstmWitness p).1 0 =
      (1 / 2 : ℝ) * Real.tanh
        ((1 / 2 : ℝ) * p.2.2 0 + Real.sigmoid (p.1 0) * Real.tanh (p.1 0)) := by
  simp [lstmStepEuclid_fst_apply, NeuralNetwork.LstmCell.step_fst,
    NeuralNetwork.LstmCell.stepHidden_apply, NeuralNetwork.LstmCell.stepCell_apply,
    NeuralNetwork.LstmGate.eval_apply, NeuralNetwork.LstmGate.preact_apply,
    lstmWitness, Matrix.mulVec, dotProduct, Real.sigmoid_zero]

private lemma hasDerivAt_sigmoid_mul_tanh (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sigmoid s * Real.tanh s)
      ((Real.sigmoid t * (1 - Real.sigmoid t)) * Real.tanh t +
        Real.sigmoid t * (1 / Real.cosh t ^ 2)) t :=
  (Real.hasDerivAt_sigmoid t).mul (Real.hasDerivAt_tanh t)

/-- The single-step hidden output of `lstmWitness` is a global `C^1` submersion on
`ℝ¹ × (ℝ¹ × ℝ¹)`. -/
theorem lstmWitness_step_isSubmersionOnOpen :
    IsSubmersionOnOpen Set.univ (fun p ↦ (lstmStepEuclid lstmWitness p).1) := by
  have hcd : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 1) ×
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ↦ (lstmStepEuclid lstmWitness p).1) :=
    (contDiff_fst.comp (lstmStepEuclid_contDiff lstmWitness)).of_le le_top
  refine (isSubmersionOnOpen_iff_surjective_fderiv _).2 ⟨hcd.contDiffOn, fun p _ w ↦ ?_⟩
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let vc : EuclideanSpace ℝ (Fin 1) × (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    (0, (0, e0))
  let c₀ := (1 / 2 : ℝ) * p.2.2 0 + Real.sigmoid (p.1 0) * Real.tanh (p.1 0)
  have hline : HasDerivAt (fun t : ℝ ↦ (lstmStepEuclid lstmWitness (p + t • vc)).1 0)
      ((1 / 4 : ℝ) * (1 / Real.cosh c₀ ^ 2)) 0 := by
    rw [show (fun t : ℝ ↦ (lstmStepEuclid lstmWitness (p + t • vc)).1 0) =
        fun t : ℝ ↦ (1 / 2 : ℝ) * Real.tanh
          ((1 / 2 : ℝ) * (p.2.2 0 + t) + Real.sigmoid (p.1 0) * Real.tanh (p.1 0)) from
      funext fun t ↦ by rw [lstmWitness_step_fst_coord]; simp [vc, e0]]
    have hinner : HasDerivAt (fun t : ℝ ↦
        (1 / 2 : ℝ) * (p.2.2 0 + t) + Real.sigmoid (p.1 0) * Real.tanh (p.1 0)) (1 / 2 : ℝ) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add (p.2.2 0)).const_mul (1 / 2 : ℝ)).add_const
        (Real.sigmoid (p.1 0) * Real.tanh (p.1 0))
    have ht : HasDerivAt Real.tanh (1 / Real.cosh c₀ ^ 2)
        ((1 / 2 : ℝ) * (p.2.2 0 + 0) + Real.sigmoid (p.1 0) * Real.tanh (p.1 0)) := by
      simpa [c₀] using Real.hasDerivAt_tanh c₀
    convert (ht.comp 0 hinner).const_mul (1 / 2 : ℝ) using 1
    · ext t; dsimp
    · ring
  have hlineVec : HasDerivAt (fun t : ℝ ↦ (lstmStepEuclid lstmWitness (p + t • vc)).1)
      (((1 / 4 : ℝ) * (1 / Real.cosh c₀ ^ 2)) • e0) 0 := by
    rw [show (fun t : ℝ ↦ (lstmStepEuclid lstmWitness (p + t • vc)).1) =
        fun t : ℝ ↦ ((lstmStepEuclid lstmWitness (p + t • vc)).1 0) • e0 from
      funext fun t ↦ by ext j; fin_cases j; simp [e0]]
    exact hline.smul_const e0
  have hval := fderiv_along_line_eq hcd p vc hlineVec
  have hne : ((1 / 4 : ℝ) * (1 / Real.cosh c₀ ^ 2)) ≠ 0 := by positivity
  refine ⟨(w 0 / ((1 / 4 : ℝ) * (1 / Real.cosh c₀ ^ 2))) • vc, ?_⟩
  rw [map_smul, hval, smul_smul, div_mul_cancel₀ _ hne]; ext j; fin_cases j; simp [e0]

/-- `lstmWitness` has non-zero differential, strictly positive pullback metric along the cell
direction, and a non-trivial null subspace along the unused hidden-state direction at every point
`p`. -/
theorem lstmWitness_step_nontrivial_metric_and_ker :
    let p0 : (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1) ×
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))) := ⟨0, trivial⟩
    let vc : EuclideanSpace ℝ (Fin 1) ×
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
      (0, (0, EuclideanSpace.single 0 1))
    let vh : EuclideanSpace ℝ (Fin 1) ×
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
      (0, (EuclideanSpace.single 0 1, 0))
    fderiv ℝ (fun q ↦ (lstmStepEuclid lstmWitness q).1) p0.1 ≠ 0 ∧
    (lstmStepPullbackMetric lstmWitness).form p0
      ((tangentToAmbient p0).symm vc) ((tangentToAmbient p0).symm vc) = 1 / 16 ∧
    (∀ p : (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1) ×
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))),
      (tangentToAmbient p).symm vh ≠ 0 ∧
      (tangentToAmbient p).symm vh ∈ (lstmStepPullbackMetric lstmWitness).nullSubspace p) := by
  intro p0 vc vh
  have hcd : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin 1) ×
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ↦ (lstmStepEuclid lstmWitness q).1) :=
    (contDiff_fst.comp (lstmStepEuclid_contDiff lstmWitness)).of_le le_top
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hvc_val : fderiv ℝ (fun q ↦ (lstmStepEuclid lstmWitness q).1) p0.1 vc =
    (1 / 4 : ℝ) • e0 := by
    refine fderiv_along_line_eq hcd p0.1 vc ?_
    rw [show (fun t : ℝ ↦ (lstmStepEuclid lstmWitness (p0.1 + t • vc)).1) =
        fun t : ℝ ↦ ((1 / 2 : ℝ) * Real.tanh ((1 / 2 : ℝ) * t)) • e0 from funext fun t ↦ by
      ext j; fin_cases j; change (lstmStepEuclid lstmWitness (p0.1 + t • vc)).1 0 = _
      rw [lstmWitness_step_fst_coord]; simp [p0, vc, e0, Real.tanh_zero]]
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t) (1 / 2 : ℝ) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (1 / 2 : ℝ)
    have ht : HasDerivAt Real.tanh (1 / Real.cosh 0 ^ 2) ((1 / 2 : ℝ) * 0) := by
      simpa using Real.hasDerivAt_tanh 0
    have h3 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.tanh ((1 / 2 : ℝ) * t)) (1 / 4 : ℝ) 0 := by
      convert (ht.comp 0 h1).const_mul (1 / 2 : ℝ) using 1
      · simp
      · simp; norm_num
    exact h3.smul_const e0
  have hfne : fderiv ℝ (fun q ↦ (lstmStepEuclid lstmWitness q).1) p0.1 ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun L ↦ (L vc) 0) h0; rw [hvc_val] at h1; simp [e0] at h1
  have hmet : (lstmStepPullbackMetric lstmWitness).form p0
      ((tangentToAmbient p0).symm vc) ((tangentToAmbient p0).symm vc) = 1 / 16 := by
    rw [lstmStepPullbackMetric_def, pullbackFromAmbient_ofEuclidean_form,
      ContinuousLinearEquiv.apply_symm_apply, hvc_val, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, show ‖e0‖ = 1 by simp [e0, PiLp.norm_single]]
    norm_num
  have hvh_ne : ∀ p : (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1) ×
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))),
      (tangentToAmbient p).symm vh ≠ 0 := fun p h0 ↦ by
    have h0' : vh = 0 := by simpa using congrArg (tangentToAmbient p) h0
    have h1 := congrArg (fun q ↦ q.2.1 0) h0'
    simp [vh] at h1
  have hvh_ker : ∀ p : (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1) ×
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))),
      (tangentToAmbient p).symm vh ∈ (lstmStepPullbackMetric lstmWitness).nullSubspace p := by
    intro p
    have hmap := nullSubspace_pullbackFromAmbient_eq_ker_fderiv ⊤
      (fun q ↦ (lstmStepEuclid lstmWitness q).1)
      ((contDiff_fst.comp (lstmStepEuclid_contDiff lstmWitness)).contDiffOn.of_le le_top)
      (ofEuclidean (EuclideanSpace ℝ (Fin 1)) 0) (isPosDef_ofEuclidean 0) p
    have hfd : fderiv ℝ (fun q ↦ (lstmStepEuclid lstmWitness q).1) p.1 vh = 0 := by
      refine fderiv_along_line_eq hcd p.1 vh ?_
      rw [show (fun t : ℝ ↦ (lstmStepEuclid lstmWitness (p.1 + t • vh)).1) =
          fun _ : ℝ ↦ (lstmStepEuclid lstmWitness p.1).1 from funext fun t ↦ by
        ext j; fin_cases j
        change (lstmStepEuclid lstmWitness (p.1 + t • vh)).1 0 =
          (lstmStepEuclid lstmWitness p.1).1 0
        rw [lstmWitness_step_fst_coord, lstmWitness_step_fst_coord]; simp [vh]]
      exact hasDerivAt_const 0 _
    have hker : vh ∈ Submodule.map (tangentToAmbient p).toLinearMap
        ((lstmStepPullbackMetric lstmWitness).nullSubspace p) := by
      rw [lstmStepPullbackMetric_def, hmap, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      exact hfd
    rcases (Submodule.mem_map).1 hker with ⟨v, hv, hveq⟩
    have hv' : v = (tangentToAmbient p).symm vh :=
      (tangentToAmbient p).injective (by simpa using hveq)
    exact hv' ▸ hv
  exact ⟨hfne, hmet, fun p ↦ ⟨hvh_ne p, hvh_ker p⟩⟩

private lemma lstmWitness_seq2_coord (x : Fin 2 → EuclideanSpace ℝ (Fin 1)) :
    lstmEvalFinalEuclid lstmWitness x 0 =
      (1 / 2 : ℝ) * Real.tanh
        ((1 / 2 : ℝ) * (Real.sigmoid (x 0 0) * Real.tanh (x 0 0)) +
          Real.sigmoid (x 1 0) * Real.tanh (x 1 0)) := by
  have hlast2 : Fin.last 2 = (1 : Fin 2).succ := rfl
  have hcs1 : (1 : Fin 2).castSucc = (0 : Fin 2).succ := rfl
  have hcs0 : (0 : Fin 2).castSucc = 0 := rfl
  rw [lstmEvalFinalEuclid_apply, NeuralNetwork.LstmCell.evalForwardFinal_def, hlast2,
    NeuralNetwork.LstmCell.evalForwardPairs_succ, hcs1,
    NeuralNetwork.LstmCell.evalForwardPairs_succ, hcs0,
    NeuralNetwork.LstmCell.evalForwardPairs_zero]
  simp [NeuralNetwork.LstmCell.step_fst, NeuralNetwork.LstmCell.step_snd,
    NeuralNetwork.LstmCell.stepHidden_apply, NeuralNetwork.LstmCell.stepCell_apply,
    NeuralNetwork.LstmGate.eval_apply, NeuralNetwork.LstmGate.preact_apply,
    lstmWitness, Matrix.mulVec, dotProduct, Real.sigmoid_zero, mul_comm]

/-- Sequence-level witness (`seqLen = 2`) for `lstmWitness`: `lstmEvalFinalEuclid lstmWitness`
has non-zero differential, strictly positive pullback metric along `![0, e₀]`, and a non-trivial
null-subspace vector `![2 • e₀, -e₀]` at `0`. -/
theorem lstmWitness_seq_nontrivial_metric_and_ker :
    let p0 : (⊤ : TopologicalSpace.Opens (Fin 2 → EuclideanSpace ℝ (Fin 1))) := ⟨0, trivial⟩
    let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let vAct : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, e0]
    let vKer : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![2 • e0, -e0]
    fderiv ℝ (lstmEvalFinalEuclid lstmWitness (seqLen := 2)) p0.1 ≠ 0 ∧
    (lstmEvalFinalPullbackMetric lstmWitness 2).form p0
      ((tangentToAmbient p0).symm vAct) ((tangentToAmbient p0).symm vAct) = 1 / 16 ∧
    ((tangentToAmbient p0).symm vKer ≠ 0 ∧
      (tangentToAmbient p0).symm vKer ∈
        (lstmEvalFinalPullbackMetric lstmWitness 2).nullSubspace p0) := by
  intro p0 e0 vAct vKer
  have hcd : ContDiff ℝ 1 (lstmEvalFinalEuclid lstmWitness (seqLen := 2)) :=
    (lstmEvalFinalEuclid_contDiff lstmWitness).of_le le_top
  have hvAct : fderiv ℝ (lstmEvalFinalEuclid lstmWitness (seqLen := 2)) p0.1 vAct =
      (1 / 4 : ℝ) • e0 := by
    refine fderiv_along_line_eq hcd p0.1 vAct ?_
    rw [show (fun t : ℝ ↦ lstmEvalFinalEuclid lstmWitness (p0.1 + t • vAct)) =
        fun t : ℝ ↦ ((1 / 2 : ℝ) * Real.tanh (Real.sigmoid t * Real.tanh t)) • e0 from
      funext fun t ↦ by
        ext j; fin_cases j; change lstmEvalFinalEuclid lstmWitness (p0.1 + t • vAct) 0 = _
        rw [lstmWitness_seq2_coord]; simp [p0, vAct, e0, Real.tanh_zero]]
    have hinner : HasDerivAt (fun t : ℝ ↦ Real.sigmoid t * Real.tanh t) (1 / 2 : ℝ) 0 := by
      simpa [Real.tanh_zero, Real.sigmoid_zero] using hasDerivAt_sigmoid_mul_tanh 0
    have ht : HasDerivAt Real.tanh (1 / Real.cosh 0 ^ 2) (Real.sigmoid 0 * Real.tanh 0) := by
      simpa [Real.tanh_zero] using Real.hasDerivAt_tanh 0
    have houter : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.tanh (Real.sigmoid t * Real.tanh t))
        (1 / 4 : ℝ) 0 := by
      convert (ht.comp 0 hinner).const_mul (1 / 2 : ℝ) using 1
      · simp
      · simp; norm_num
    exact houter.smul_const e0
  have hfne : fderiv ℝ (lstmEvalFinalEuclid lstmWitness (seqLen := 2)) p0.1 ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun L ↦ (L vAct) 0) h0; rw [hvAct] at h1; simp [e0] at h1
  have hmet : (lstmEvalFinalPullbackMetric lstmWitness 2).form p0
      ((tangentToAmbient p0).symm vAct) ((tangentToAmbient p0).symm vAct) = 1 / 16 := by
    rw [lstmEvalFinalPullbackMetric_def, pullbackFromAmbient_ofEuclidean_form,
      ContinuousLinearEquiv.apply_symm_apply, hvAct, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, show ‖e0‖ = 1 by simp [e0, PiLp.norm_single]]
    norm_num
  have hvKer_ne : (tangentToAmbient p0).symm vKer ≠ 0 := fun h0 ↦ by
    have h0' : vKer = 0 := by simpa using congrArg (tangentToAmbient p0) h0
    have h1 := congrArg (fun w ↦ w 1 0) h0'
    simp [vKer, e0] at h1
  have hvKer_mem : (tangentToAmbient p0).symm vKer ∈
      (lstmEvalFinalPullbackMetric lstmWitness 2).nullSubspace p0 := by
    have hmap := nullSubspace_pullbackFromAmbient_eq_ker_fderiv ⊤
      (lstmEvalFinalEuclid lstmWitness (seqLen := 2))
      ((lstmEvalFinalEuclid_contDiff lstmWitness).contDiffOn.of_le le_top)
      (ofEuclidean (EuclideanSpace ℝ (Fin 1)) 0) (isPosDef_ofEuclidean 0) p0
    have hfd : fderiv ℝ (lstmEvalFinalEuclid lstmWitness (seqLen := 2)) p0.1 vKer = 0 := by
      refine fderiv_along_line_eq hcd p0.1 vKer ?_
      rw [show (fun t : ℝ ↦ lstmEvalFinalEuclid lstmWitness (p0.1 + t • vKer)) =
          fun t : ℝ ↦ ((1 / 2 : ℝ) * Real.tanh
            ((1 / 2 : ℝ) * (Real.sigmoid (2 * t) * Real.tanh (2 * t)) +
              Real.sigmoid (-t) * Real.tanh (-t))) • e0 from funext fun t ↦ by
        ext j; fin_cases j; change lstmEvalFinalEuclid lstmWitness (p0.1 + t • vKer) 0 = _
        rw [lstmWitness_seq2_coord]; simp [p0, vKer, e0, smul_eq_mul, mul_comm]]
      have h2t : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
      have hst : HasDerivAt (fun t : ℝ ↦ Real.sigmoid (2 * t) * Real.tanh (2 * t)) 1 0 := by
        simpa [Function.comp_def] using (hasDerivAt_sigmoid_mul_tanh (2 * 0)).comp 0 h2t
      have hd1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (Real.sigmoid (2 * t) * Real.tanh (2 * t)))
          (1 / 2 : ℝ) 0 := by simpa using hst.const_mul (1 / 2 : ℝ)
      have hd2 : HasDerivAt (fun t : ℝ ↦ Real.sigmoid (-t) * Real.tanh (-t)) (-1 / 2 : ℝ) 0 := by
        have hcomp := (hasDerivAt_sigmoid_mul_tanh (-0)).comp 0 (hasDerivAt_id (0 : ℝ)).neg
        change HasDerivAt ((fun s : ℝ ↦ Real.sigmoid s * Real.tanh s) ∘ fun t : ℝ ↦ -t) _ 0
        convert hcomp using 1; simp; norm_num
      have hsum : HasDerivAt (fun t : ℝ ↦
          (1 / 2 : ℝ) * (Real.sigmoid (2 * t) * Real.tanh (2 * t)) +
            Real.sigmoid (-t) * Real.tanh (-t)) 0 0 := by
        convert hd1.add hd2 using 1; norm_num
      have ht : HasDerivAt Real.tanh (1 / Real.cosh 0 ^ 2)
          ((1 / 2 : ℝ) * (Real.sigmoid (2 * 0) * Real.tanh (2 * 0)) +
            Real.sigmoid (-0) * Real.tanh (-0)) := by
        simpa using Real.hasDerivAt_tanh 0
      simpa [Function.comp_def] using ((ht.comp 0 hsum).const_mul (1 / 2 : ℝ)).smul_const e0
    have hker : vKer ∈ Submodule.map (tangentToAmbient p0).toLinearMap
        ((lstmEvalFinalPullbackMetric lstmWitness 2).nullSubspace p0) := by
      rw [lstmEvalFinalPullbackMetric_def, hmap, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      exact hfd
    rcases (Submodule.mem_map).1 hker with ⟨v, hv, hveq⟩
    have hv' : v = (tangentToAmbient p0).symm vKer :=
      (tangentToAmbient p0).injective (by simpa using hveq)
    exact hv' ▸ hv
  exact ⟨hfne, hmet, hvKer_ne, hvKer_mem⟩

end RecurrentAndLSTM

end

end Papers.arxiv_2404_06104
