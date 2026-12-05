module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Schöbi, Nicolas Lanzetti, Florian
   Dörfler, Raffaello D'Andrea, Antonio Terpin, "Distributionally Robust Linear Quadratic
   Gaussian Regulator with Stationary Distributions", arXiv:2410.22826,
   https://arxiv.org/abs/2410.22826. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.GelbrichBall
public import PaperLib.Optimization.Control.GaussianLQGOptimality
public import PaperLib.Optimization.Control.PurifiedOutputEnvelope

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Stationary Distributionally Robust LQG Setup and Covariance Ambiguity Projection

Formalization of the system model, standing assumptions, stationary Wasserstein ambiguity sets,
Gelbrich covariance projection, purified-output policy parameterization, and expected quadratic
cost bridges from Sections I and II.B of `arXiv:2410.22826`:

1. **System & Standing Assumptions (`setting.tex`, `disturbances.tex`)**: `DRLQGSystem` bundles the
   finite-horizon time-varying state-space matrices `(A_t, B_t, C_t)`, stage/terminal quadratic
   costs `(Q_t ⪰ 0, P ⪰ 0, R_t ≻ 0)`, positive-definite nominal Gaussian covariances
   `(shatX ≻ 0, shatV ≻ 0, shatW ≻ 0)`, and strictly positive Wasserstein radii
   `(radiusX, radiusV, radiusW > 0)`.
2. **Stationary Product Sample Space & Wasserstein Ambiguity Sets (`ass:disturbances`,
   `ass:references`)**: `DRLQGSampleSpace`, `productDisturbanceMeasure`,
   `gaussianDisturbanceMeasure`, marginal Wasserstein balls `marginalAmbiguitySet` ($\mathcal{W}_z$)
   and `gaussianMarginalAmbiguitySet`, joint ambiguity set `ambiguitySet` ($\mathcal{W}$) and
   Gaussian subset `gaussianAmbiguitySet` ($\mathcal{W}_{\mathcal{N}}$), together with a concrete
   Rademacher witness proving strict inclusion $\mathcal{W}_{\mathcal{N}} \subsetneq \mathcal{W}$.
3. **Gelbrich Covariance Projection & Positive-Definite Auxiliary Sets (`preliminaries.tex`,
   `technicalities.tex`)**: `gelbrichAmbiguitySet` ($\mathcal{G}$) and
   `reducedGelbrichAmbiguitySet` ($\mathcal{G}'$), proving nonemptiness, convexity, compactness, and
   exact Wasserstein-to-Gelbrich projection and Gaussian lifting bridges.
4. **Policies & Expected Cost Bridges (`preliminaries.tex`)**: measurable causal output-feedback
   policy class `measurablePolicySet` ($\Pi$), linear causal output-feedback policy class
   `linearPolicySet` ($\Pi_{\mathrm{lin}}$), purified-output parameterization `drlqgPolicyOfGain`
   bijecting `causalGainSet` ($\mathcal{K}$) onto $\Pi_{\mathrm{lin}}$, and exact $L^2$ expectation
   identity `drlqgExpectedCost_productDisturbanceMeasure_eq` reducing
   $\mathcal{J}(\pi_K, \mathbb{P})$ to `drlqgLinearCost` on $\mathcal{W}$.

## Axioms

All results in this module rely only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Optimization ProbabilityTheory Set Topology WithLp
open scoped ENNReal InnerProductSpace Matrix.Norms.Elementwise MatrixOrder NNReal

namespace Papers.arxiv_2410_22826

/-! ### 1. Time-Varying DR-LQG System and Standing Assumptions -/

section SystemModel

/-- Finite-horizon time-varying linear-quadratic-Gaussian control system equipped with positive
semidefinite state weights, positive definite input weights, positive definite reference Gaussian
covariances, and strictly positive Wasserstein ambiguity radii (`setting.tex`, `ass:references`). -/
structure DRLQGSystem (T : ℕ) (n m p : Type*) [Fintype n] [Fintype m] [Fintype p] where
  /-- Time-varying state transition matrices $A_t \in \mathbb{R}^{n \times n}$. -/
  A : Fin T → Matrix n n ℝ
  /-- Time-varying control input matrices $B_t \in \mathbb{R}^{n \times m}$. -/
  B : Fin T → Matrix n m ℝ
  /-- Time-varying observation matrices $C_t \in \mathbb{R}^{p \times n}$. -/
  C : Fin T → Matrix p n ℝ
  /-- Stage state cost matrices $Q_t \in \mathbb{S}_+^n$. -/
  Q : Fin T → Matrix n n ℝ
  /-- Terminal state cost matrix $Q_T \in \mathbb{S}_+^n$. -/
  P : Matrix n n ℝ
  /-- Stage control cost matrices $R_t \in \mathbb{S}_{++}^m$. -/
  R : Fin T → Matrix m m ℝ
  /-- Reference initial-state covariance $\widehat{\Sigma}_x \in \mathbb{S}_{++}^n$. -/
  shatX : Matrix n n ℝ
  /-- Reference process-noise covariance $\widehat{\Sigma}_v \in \mathbb{S}_{++}^n$. -/
  shatV : Matrix n n ℝ
  /-- Reference measurement-noise covariance $\widehat{\Sigma}_w \in \mathbb{S}_{++}^p$. -/
  shatW : Matrix p p ℝ
  /-- Initial-state Wasserstein radius $r_x > 0$. -/
  radiusX : ℝ
  /-- Process-noise Wasserstein radius $r_v > 0$. -/
  radiusV : ℝ
  /-- Measurement-noise Wasserstein radius $r_w > 0$. -/
  radiusW : ℝ
  /-- Positive semidefiniteness of stage state costs $Q_t \succeq 0$. -/
  hQ : ∀ t, (Q t).PosSemidef
  /-- Positive semidefiniteness of terminal state cost $Q_T \succeq 0$. -/
  hP : P.PosSemidef
  /-- Positive definiteness of stage input costs $R_t \succ 0$. -/
  hR : ∀ t, (R t).PosDef
  /-- Positive definiteness of reference initial-state covariance $\widehat{\Sigma}_x \succ 0$. -/
  hShatX : shatX.PosDef
  /-- Positive definiteness of reference process-noise covariance $\widehat{\Sigma}_v \succ 0$. -/
  hShatV : shatV.PosDef
  /-- Positive definiteness of reference measurement-noise covariance
  $\widehat{\Sigma}_w \succ 0$. -/
  hShatW : shatW.PosDef
  /-- Strict positivity of initial-state ambiguity radius $r_x > 0$. -/
  hRadiusX : 0 < radiusX
  /-- Strict positivity of process-noise ambiguity radius $r_v > 0$. -/
  hRadiusV : 0 < radiusV
  /-- Strict positivity of measurement-noise ambiguity radius $r_w > 0$. -/
  hRadiusW : 0 < radiusW

/-- Concrete scalar unit DR-LQG system on `n = m = p = Fin 1` with unit matrices and radii
`(radiusX, radiusV, radiusW) = (2, 1, 1)`. -/
def unitDRLQGSystem (T : ℕ) : DRLQGSystem T (Fin 1) (Fin 1) (Fin 1) where
  A _ := 1
  B _ := 1
  C _ := 1
  Q _ := 1
  P := 1
  R _ := 1
  shatX := 1
  shatV := 1
  shatW := 1
  radiusX := 2
  radiusV := 1
  radiusW := 1
  hQ _ := Matrix.PosSemidef.one
  hP := Matrix.PosSemidef.one
  hR _ := Matrix.PosDef.one
  hShatX := Matrix.PosDef.one
  hShatV := Matrix.PosDef.one
  hShatW := Matrix.PosDef.one
  hRadiusX := zero_lt_two
  hRadiusV := zero_lt_one
  hRadiusW := zero_lt_one

/-- State matrix of `unitDRLQGSystem T` is `1`. -/
@[simp] theorem unitDRLQGSystem_A (T : ℕ) (t : Fin T) : (unitDRLQGSystem T).A t = 1 := rfl

/-- Stage state cost matrix of `unitDRLQGSystem T` is `1`. -/
@[simp] theorem unitDRLQGSystem_Q (T : ℕ) (t : Fin T) : (unitDRLQGSystem T).Q t = 1 := rfl

/-- Terminal state cost matrix of `unitDRLQGSystem T` is `1`. -/
@[simp] theorem unitDRLQGSystem_P (T : ℕ) : (unitDRLQGSystem T).P = 1 := rfl

/-- Reference initial-state covariance of `unitDRLQGSystem T` is `1`. -/
@[simp] theorem unitDRLQGSystem_shatX (T : ℕ) : (unitDRLQGSystem T).shatX = 1 := rfl

/-- Reference process-noise covariance of `unitDRLQGSystem T` is `1`. -/
@[simp] theorem unitDRLQGSystem_shatV (T : ℕ) : (unitDRLQGSystem T).shatV = 1 := rfl

/-- Reference measurement-noise covariance of `unitDRLQGSystem T` is `1`. -/
@[simp] theorem unitDRLQGSystem_shatW (T : ℕ) : (unitDRLQGSystem T).shatW = 1 := rfl

/-- Strictly positive uniform Loewner eigenvalue floor associated to a positive definite matrix
`Shat` (`technicalities.tex`: $\lambda_{\min}(\widehat{\Sigma}_z)$ when nonempty, `1` if empty). -/
def eigenvalueFloor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Shat : Matrix ι ι ℝ} (hShat : Shat.PosDef) : ℝ := by
  classical
  exact if h : Nonempty ι then @MeasureTheory.minEigenvalue ι _ _ h Shat hShat.isHermitian else 1

/-- `eigenvalueFloor hShat` is strictly positive. -/
theorem eigenvalueFloor_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Shat : Matrix ι ι ℝ} (hShat : Shat.PosDef) :
    0 < eigenvalueFloor hShat := by
  unfold eigenvalueFloor
  by_cases h : Nonempty ι
  · simp only [dite_eq_left h]
    exact @MeasureTheory.minEigenvalue_pos_of_posDef ι _ _ h Shat hShat
  · simp only [dite_eq_right h]
    exact zero_lt_one

/-- `Shat` dominates `algebraMap ℝ (Matrix ι ι ℝ) (eigenvalueFloor hShat)` in the Loewner order. -/
theorem algebraMap_eigenvalueFloor_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Shat : Matrix ι ι ℝ} (hShat : Shat.PosDef) :
    algebraMap ℝ (Matrix ι ι ℝ) (eigenvalueFloor hShat) ≤ Shat := by
  unfold eigenvalueFloor
  by_cases h : Nonempty ι
  · simp only [dite_eq_left h]
    exact @MeasureTheory.algebraMap_minEigenvalue_le ι _ _ h Shat hShat.isHermitian
  · simp only [dite_eq_right h]
    have : IsEmpty ι := not_nonempty_iff.mp h
    rw [Matrix.le_iff, Subsingleton.elim (Shat - algebraMap ℝ (Matrix ι ι ℝ) 1) 0]
    exact Matrix.PosSemidef.zero

end SystemModel

/-! ### 2. Canonical Sample Space, Product Measures, and Wasserstein Ambiguity Sets -/

section SampleSpaceAndAmbiguity

/-- Canonical product sample space carrying `(x₀, v₀, ..., v_{T-1})` in its first factor and
`(w₀, ..., w_{T-1})` in its second factor, polymorphic across independent universes for `n` and
`p`. -/
abbrev DRLQGSampleSpace (T : ℕ) (n p : Type*) : Type _ :=
  (Option (Fin T) → EuclideanSpace ℝ n) × (Fin T → EuclideanSpace ℝ p)

/-- Initial-state coordinate variable $x_0(\omega)$ on `DRLQGSampleSpace T n p`. -/
def distInitState {T : ℕ} {n p : Type*} (ω : DRLQGSampleSpace T n p) : EuclideanSpace ℝ n :=
  ω.1 none

/-- Process-noise coordinate variable $v_t(\omega)$ on `DRLQGSampleSpace T n p`. -/
def distProcessNoise {T : ℕ} {n p : Type*} (t : Fin T) (ω : DRLQGSampleSpace T n p) :
    EuclideanSpace ℝ n :=
  ω.1 (some t)

/-- Measurement-noise coordinate variable $w_t(\omega)$ on `DRLQGSampleSpace T n p`. -/
def distMeasNoise {T : ℕ} {n p : Type*} (t : Fin T) (ω : DRLQGSampleSpace T n p) :
    EuclideanSpace ℝ p :=
  ω.2 t

/-- Stationary mutually independent joint law $\mu_x \otimes \mu_v^{\otimes T} \otimes
\mu_w^{\otimes T}$ on `DRLQGSampleSpace T n p` (`ass:disturbances`). -/
def productDisturbanceMeasure (T : ℕ) {n p : Type*}
    (μx μv : Measure (EuclideanSpace ℝ n)) (μw : Measure (EuclideanSpace ℝ p)) :
    Measure (DRLQGSampleSpace T n p) :=
  (Measure.pi fun o : Option (Fin T) ↦ Option.elim o μx fun _ ↦ μv).prod
    (Measure.pi fun _ : Fin T ↦ μw)

/-- Stationary centered Gaussian joint disturbance law parameterized by covariance triple
`(Sx, Sv, Sw)`. -/
def gaussianDisturbanceMeasure (T : ℕ) {n p : Type*} [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p]
    (Sx Sv : Matrix n n ℝ) (Sw : Matrix p p ℝ) : Measure (DRLQGSampleSpace T n p) :=
  productDisturbanceMeasure T (multivariateGaussian 0 Sx) (multivariateGaussian 0 Sv)
    (multivariateGaussian 0 Sw)

section ProductProperties

variable {T : ℕ} {n p : Type*}

lemma measurable_distInitState : Measurable (distInitState (T := T) (n := n) (p := p)) :=
  (measurable_pi_apply none).comp measurable_fst

lemma measurable_distProcessNoise (t : Fin T) :
    Measurable (distProcessNoise (T := T) (n := n) (p := p) t) :=
  (measurable_pi_apply (some t)).comp measurable_fst

lemma measurable_distMeasNoise (t : Fin T) :
    Measurable (distMeasNoise (T := T) (n := n) (p := p) t) :=
  (measurable_pi_apply t).comp measurable_snd

private instance instIsProbOptionElim
    (μx μv : Measure (EuclideanSpace ℝ n)) [IsProbabilityMeasure μx] [IsProbabilityMeasure μv]
    (o : Option (Fin T)) : IsProbabilityMeasure (Option.elim o μx fun _ ↦ μv) := by
  cases o
  · exact ‹IsProbabilityMeasure μx›
  · exact ‹IsProbabilityMeasure μv›

/-- `productDisturbanceMeasure` is a probability measure whenever its three marginals are. -/
instance instIsProbabilityMeasureProductDisturbanceMeasure
    (μx μv : Measure (EuclideanSpace ℝ n)) (μw : Measure (EuclideanSpace ℝ p))
    [IsProbabilityMeasure μx] [IsProbabilityMeasure μv] [IsProbabilityMeasure μw] :
    IsProbabilityMeasure (productDisturbanceMeasure T μx μv μw) := by
  dsimp only [productDisturbanceMeasure]
  infer_instance

/-- Law of `(x₀, v)` coordinate `o : Option (Fin T)` under `productDisturbanceMeasure`. -/
theorem hasLaw_stateProcess_productDisturbanceMeasure (T : ℕ)
    (μx μv : Measure (EuclideanSpace ℝ n)) (μw : Measure (EuclideanSpace ℝ p))
    [IsProbabilityMeasure μx] [IsProbabilityMeasure μv] [IsProbabilityMeasure μw]
    (o : Option (Fin T)) :
    HasLaw (fun ω : DRLQGSampleSpace T n p ↦ ω.1 o) (Option.elim o μx fun _ ↦ μv)
      (productDisturbanceMeasure T μx μv μw) :=
  { aemeasurable := ((measurable_pi_apply o).comp measurable_fst).aemeasurable
    map_eq := ((measurePreserving_eval
        (fun q : Option (Fin T) ↦ Option.elim q μx fun _ ↦ μv) o).comp
      measurePreserving_fst).map_eq }

/-- Law of `distInitState` under `productDisturbanceMeasure`. -/
theorem hasLaw_distInitState (T : ℕ)
    (μx μv : Measure (EuclideanSpace ℝ n)) (μw : Measure (EuclideanSpace ℝ p))
    [IsProbabilityMeasure μx] [IsProbabilityMeasure μv] [IsProbabilityMeasure μw] :
    HasLaw (distInitState (T := T) (n := n) (p := p)) μx
      (productDisturbanceMeasure T μx μv μw) :=
  hasLaw_stateProcess_productDisturbanceMeasure T μx μv μw none

/-- Law of `distProcessNoise t` under `productDisturbanceMeasure`. -/
theorem hasLaw_distProcessNoise (T : ℕ)
    (μx μv : Measure (EuclideanSpace ℝ n)) (μw : Measure (EuclideanSpace ℝ p))
    [IsProbabilityMeasure μx] [IsProbabilityMeasure μv] [IsProbabilityMeasure μw] (t : Fin T) :
    HasLaw (distProcessNoise (T := T) (n := n) (p := p) t) μv
      (productDisturbanceMeasure T μx μv μw) :=
  hasLaw_stateProcess_productDisturbanceMeasure T μx μv μw (some t)

/-- Law of `distMeasNoise t` under `productDisturbanceMeasure`. -/
theorem hasLaw_distMeasNoise (T : ℕ)
    (μx μv : Measure (EuclideanSpace ℝ n)) (μw : Measure (EuclideanSpace ℝ p))
    [IsProbabilityMeasure μx] [IsProbabilityMeasure μv] [IsProbabilityMeasure μw] (t : Fin T) :
    HasLaw (distMeasNoise (T := T) (n := n) (p := p) t) μw
      (productDisturbanceMeasure T μx μv μw) :=
  { aemeasurable := (measurable_distMeasNoise t).aemeasurable
    map_eq := ((measurePreserving_eval (fun _ : Fin T ↦ μw) t).comp
      measurePreserving_snd).map_eq }

/-- Mutual independence of `(x₀, v₀, ..., v_{T-1})`, mutual independence of `(w₀, ..., w_{T-1})`,
and block independence `(x₀, v) ⟂ᵢ w` under `productDisturbanceMeasure`. -/
theorem independence_productDisturbanceMeasure (T : ℕ)
    (μx μv : Measure (EuclideanSpace ℝ n)) (μw : Measure (EuclideanSpace ℝ p))
    [IsProbabilityMeasure μx] [IsProbabilityMeasure μv] [IsProbabilityMeasure μw] :
    let μ := productDisturbanceMeasure T μx μv μw
    iIndepFun (fun o : Option (Fin T) ↦
        Option.elim o (distInitState (T := T) (n := n) (p := p))
          (distProcessNoise (T := T) (n := n) (p := p))) μ ∧
      iIndepFun (distMeasNoise (T := T) (n := n) (p := p)) μ ∧
      ((fun ω : DRLQGSampleSpace T n p ↦
          (distInitState ω, fun t ↦ distProcessNoise t ω)) ⟂ᵢ[μ]
        (fun ω : DRLQGSampleSpace T n p ↦ fun t ↦ distMeasNoise t ω)) := by
  intro μ
  have hind_xv : iIndepFun (fun (o : Option (Fin T)) (ω : DRLQGSampleSpace T n p) ↦ ω.1 o) μ := by
    refine (iIndepFun_iff_map_fun_eq_pi_map
      (fun o ↦ ((measurable_pi_apply o).comp measurable_fst).aemeasurable)).mpr ?_
    change μ.map Prod.fst = Measure.pi fun o ↦ μ.map (fun ω ↦ ω.1 o)
    dsimp only [μ, productDisturbanceMeasure]
    rw [measurePreserving_fst.map_eq]
    congr 1; ext o : 1
    exact (hasLaw_stateProcess_productDisturbanceMeasure T μx μv μw o).map_eq.symm
  have hind_xv' : iIndepFun (fun o : Option (Fin T) ↦
      Option.elim o (distInitState (T := T) (n := n) (p := p))
        (distProcessNoise (T := T) (n := n) (p := p))) μ := by
    convert hind_xv using 1
    funext o ω; cases o <;> rfl
  have hind_w : iIndepFun (distMeasNoise (T := T) (n := n) (p := p)) μ := by
    refine (iIndepFun_iff_map_fun_eq_pi_map
      (fun t ↦ (measurable_distMeasNoise t).aemeasurable)).mpr ?_
    change μ.map Prod.snd = Measure.pi fun t ↦ μ.map (distMeasNoise t)
    dsimp only [μ, productDisturbanceMeasure]
    rw [measurePreserving_snd.map_eq]
    congr 1; ext t : 1
    exact (hasLaw_distMeasNoise T μx μv μw t).map_eq.symm
  have hind_xvw : (fun ω : DRLQGSampleSpace T n p ↦
        (distInitState ω, fun t ↦ distProcessNoise t ω)) ⟂ᵢ[μ]
      (fun ω : DRLQGSampleSpace T n p ↦ fun t ↦ distMeasNoise t ω) := by
    let fX : (Option (Fin T) → EuclideanSpace ℝ n) →
        EuclideanSpace ℝ n × (Fin T → EuclideanSpace ℝ n) :=
      fun q ↦ (q none, fun t ↦ q (some t))
    have hfX : Measurable fX :=
      (measurable_pi_apply none).prodMk
        (measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (some t))
    exact indepFun_prod hfX measurable_id
  exact ⟨hind_xv', hind_w, hind_xvw⟩

end ProductProperties

/-- Centered marginal Wasserstein ambiguity ball $\mathcal{W}_z$ around
$\mathcal{N}(0, \widehat{\Sigma})$ of radius `r` (`disturbances.tex`). -/
def marginalAmbiguitySet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (shat : Matrix ι ι ℝ) (r : ℝ) : Set (Measure (EuclideanSpace ℝ ι)) :=
  {μ | IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ ∫ x, x ∂μ = 0 ∧
    TauCeti.wassersteinEDist 2 μ (multivariateGaussian 0 shat) ≤ ENNReal.ofReal r}

/-- Gaussian subset of `marginalAmbiguitySet shat r`. -/
def gaussianMarginalAmbiguitySet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (shat : Matrix ι ι ℝ) (r : ℝ) : Set (Measure (EuclideanSpace ℝ ι)) :=
  {μ ∈ marginalAmbiguitySet shat r | IsGaussian μ}

/-- Stationary joint Wasserstein ambiguity set $\mathcal{W} = \mathcal{W}_x \otimes
\mathcal{W}_v^{\otimes T} \otimes \mathcal{W}_w^{\otimes T}$ (`disturbances.tex`). -/
def ambiguitySet {T : ℕ} {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq n] [DecidableEq p]
    (sys : DRLQGSystem T n m p) : Set (Measure (DRLQGSampleSpace T n p)) :=
  {μ | ∃ μx ∈ marginalAmbiguitySet sys.shatX sys.radiusX,
       ∃ μv ∈ marginalAmbiguitySet sys.shatV sys.radiusV,
       ∃ μw ∈ marginalAmbiguitySet sys.shatW sys.radiusW,
         μ = productDisturbanceMeasure T μx μv μw}

/-- Stationary joint Gaussian Wasserstein ambiguity set $\mathcal{W}_{\mathcal{N}} \subseteq
\mathcal{W}$ (`theorem.tex`). -/
def gaussianAmbiguitySet {T : ℕ} {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq n] [DecidableEq p]
    (sys : DRLQGSystem T n m p) : Set (Measure (DRLQGSampleSpace T n p)) :=
  {μ | ∃ μx ∈ gaussianMarginalAmbiguitySet sys.shatX sys.radiusX,
       ∃ μv ∈ gaussianMarginalAmbiguitySet sys.shatV sys.radiusV,
       ∃ μw ∈ gaussianMarginalAmbiguitySet sys.shatW sys.radiusW,
         μ = productDisturbanceMeasure T μx μv μw}

/-- `gaussianAmbiguitySet sys` is contained in `ambiguitySet sys`. -/
theorem gaussianAmbiguitySet_subset_ambiguitySet
    {T : ℕ} {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq n] [DecidableEq p]
    (sys : DRLQGSystem T n m p) :
    gaussianAmbiguitySet sys ⊆ ambiguitySet sys := by
  rintro _ ⟨μx, hμx, μv, hμv, μw, hμw, rfl⟩
  exact ⟨μx, hμx.1, μv, hμv.1, μw, hμw.1, rfl⟩

/-- Reference centered Gaussian `multivariateGaussian 0 shat` lies in
`gaussianMarginalAmbiguitySet shat r` for `shat.PosSemidef` and `0 ≤ r`. -/
theorem nominalGaussian_mem_gaussianMarginalAmbiguitySet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {shat : Matrix ι ι ℝ} (hshat : shat.PosSemidef) {r : ℝ} (hr : 0 ≤ r) :
    multivariateGaussian 0 shat ∈ gaussianMarginalAmbiguitySet shat r := by
  have hmem := self_mem_gelbrichCovBall hshat hr
  obtain ⟨hm, -, hw⟩ := wassersteinEDist_multivariateGaussian_le_of_mem_gelbrichCovBall hshat hmem
  exact ⟨⟨inferInstance, IsGaussian.memLp_two_id, hm, hw⟩, inferInstance⟩

/-- Nominal Gaussian joint disturbance law $\widehat{\mathbb{P}}$ lies in
`gaussianAmbiguitySet sys` (so `gaussianAmbiguitySet sys` and `ambiguitySet sys` are nonempty). -/
theorem nominal_mem_gaussianAmbiguitySet
    {T : ℕ} {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq n] [DecidableEq p]
    (sys : DRLQGSystem T n m p) :
    gaussianDisturbanceMeasure T sys.shatX sys.shatV sys.shatW ∈ gaussianAmbiguitySet sys :=
  ⟨_, nominalGaussian_mem_gaussianMarginalAmbiguitySet sys.hShatX.posSemidef sys.hRadiusX.le,
    _, nominalGaussian_mem_gaussianMarginalAmbiguitySet sys.hShatV.posSemidef sys.hRadiusV.le,
    _, nominalGaussian_mem_gaussianMarginalAmbiguitySet sys.hShatW.posSemidef sys.hRadiusW.le, rfl⟩

end SampleSpaceAndAmbiguity

/-! ### 3. Gelbrich Covariance Projection, Auxiliary Sets, and Non-Gaussian Witness -/

section GelbrichProjection

variable {T : ℕ} {n m p : Type*} [Fintype n] [Fintype m] [Fintype p] [DecidableEq n] [DecidableEq p]

/-- Gelbrich covariance ambiguity set $\mathcal{G} = \mathcal{G}_x \times \mathcal{G}_v \times
\mathcal{G}_w$ (`preliminaries.tex`). -/
def gelbrichAmbiguitySet (sys : DRLQGSystem T n m p) :
    Set (Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ) :=
  gelbrichCovBall sys.shatX sys.radiusX ×ˢ
    (gelbrichCovBall sys.shatV sys.radiusV ×ˢ gelbrichCovBall sys.shatW sys.radiusW)

/-- Positive-definite auxiliary Gelbrich covariance ambiguity set $\mathcal{G}' = \mathcal{G}_x'
\times \mathcal{G}_v' \times \mathcal{G}_w'$ (`technicalities.tex`). -/
def reducedGelbrichAmbiguitySet (sys : DRLQGSystem T n m p) :
    Set (Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ) :=
  gelbrichCovBallLowerBound sys.shatX sys.radiusX (eigenvalueFloor sys.hShatX) ×ˢ
    (gelbrichCovBallLowerBound sys.shatV sys.radiusV (eigenvalueFloor sys.hShatV) ×ˢ
      gelbrichCovBallLowerBound sys.shatW sys.radiusW (eigenvalueFloor sys.hShatW))

/-- Reference covariance triple $(\widehat{\Sigma}_x, \widehat{\Sigma}_v, \widehat{\Sigma}_w)$ of
`sys`. -/
def nominalCovTriple (sys : DRLQGSystem T n m p) :
    Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ :=
  (sys.shatX, sys.shatV, sys.shatW)

omit [DecidableEq n] [DecidableEq p] in
/-- Definitional tuple formula for `nominalCovTriple`. -/
theorem nominalCovTriple_def (sys : DRLQGSystem T n m p) :
    nominalCovTriple sys = (sys.shatX, sys.shatV, sys.shatW) := rfl

/-- `reducedGelbrichAmbiguitySet sys` is contained in `gelbrichAmbiguitySet sys`. -/
theorem reducedGelbrichAmbiguitySet_subset_gelbrichAmbiguitySet (sys : DRLQGSystem T n m p) :
    reducedGelbrichAmbiguitySet sys ⊆ gelbrichAmbiguitySet sys :=
  fun _ h ↦ ⟨h.1.1, h.2.1.1, h.2.2.1⟩

/-- `nominalCovTriple sys` lies in `reducedGelbrichAmbiguitySet sys`. -/
theorem nominalCovTriple_mem_reducedGelbrichAmbiguitySet (sys : DRLQGSystem T n m p) :
    nominalCovTriple sys ∈ reducedGelbrichAmbiguitySet sys :=
  ⟨self_mem_gelbrichCovBallLowerBound sys.hShatX.posSemidef sys.hRadiusX.le
      (algebraMap_eigenvalueFloor_le sys.hShatX),
    self_mem_gelbrichCovBallLowerBound sys.hShatV.posSemidef sys.hRadiusV.le
      (algebraMap_eigenvalueFloor_le sys.hShatV),
    self_mem_gelbrichCovBallLowerBound sys.hShatW.posSemidef sys.hRadiusW.le
      (algebraMap_eigenvalueFloor_le sys.hShatW)⟩

/-- `nominalCovTriple sys` lies in `gelbrichAmbiguitySet sys`. -/
theorem nominalCovTriple_mem_gelbrichAmbiguitySet (sys : DRLQGSystem T n m p) :
    nominalCovTriple sys ∈ gelbrichAmbiguitySet sys :=
  reducedGelbrichAmbiguitySet_subset_gelbrichAmbiguitySet sys
    (nominalCovTriple_mem_reducedGelbrichAmbiguitySet sys)

/-- Convexity of `gelbrichAmbiguitySet sys`. -/
theorem convex_gelbrichAmbiguitySet (sys : DRLQGSystem T n m p) :
    Convex ℝ (gelbrichAmbiguitySet sys) :=
  (convex_gelbrichCovBall sys.hShatX.posSemidef sys.radiusX).prod
    ((convex_gelbrichCovBall sys.hShatV.posSemidef sys.radiusV).prod
      (convex_gelbrichCovBall sys.hShatW.posSemidef sys.radiusW))

/-- Compactness of `gelbrichAmbiguitySet sys`. -/
theorem isCompact_gelbrichAmbiguitySet (sys : DRLQGSystem T n m p) :
    IsCompact (gelbrichAmbiguitySet sys) :=
  (isCompact_gelbrichCovBall sys.hShatX.posSemidef sys.radiusX).prod
    ((isCompact_gelbrichCovBall sys.hShatV.posSemidef sys.radiusV).prod
      (isCompact_gelbrichCovBall sys.hShatW.posSemidef sys.radiusW))

/-- Convexity of `reducedGelbrichAmbiguitySet sys`. -/
theorem convex_reducedGelbrichAmbiguitySet (sys : DRLQGSystem T n m p) :
    Convex ℝ (reducedGelbrichAmbiguitySet sys) :=
  (convex_gelbrichCovBallLowerBound sys.hShatX.posSemidef sys.radiusX _).prod
    ((convex_gelbrichCovBallLowerBound sys.hShatV.posSemidef sys.radiusV _).prod
      (convex_gelbrichCovBallLowerBound sys.hShatW.posSemidef sys.radiusW _))

/-- Compactness of `reducedGelbrichAmbiguitySet sys`. -/
theorem isCompact_reducedGelbrichAmbiguitySet (sys : DRLQGSystem T n m p) :
    IsCompact (reducedGelbrichAmbiguitySet sys) :=
  (isCompact_gelbrichCovBallLowerBound sys.hShatX.posSemidef sys.radiusX _).prod
    ((isCompact_gelbrichCovBallLowerBound sys.hShatV.posSemidef sys.radiusV _).prod
      (isCompact_gelbrichCovBallLowerBound sys.hShatW.posSemidef sys.radiusW _))

/-- Every `sig ∈ reducedGelbrichAmbiguitySet sys` has all three covariance components positive
definite, with `algebraMap ℝ (Matrix p p ℝ) (eigenvalueFloor sys.hShatW) ≤ sig.2.2`. -/
theorem posDef_of_mem_reducedGelbrichAmbiguitySet {sys : DRLQGSystem T n m p}
    {sig : Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ}
    (hsig : sig ∈ reducedGelbrichAmbiguitySet sys) :
    sig.1.PosDef ∧ sig.2.1.PosDef ∧ sig.2.2.PosDef ∧
      algebraMap ℝ (Matrix p p ℝ) (eigenvalueFloor sys.hShatW) ≤ sig.2.2 :=
  ⟨posDef_of_pos_algebraMap_le (eigenvalueFloor_pos sys.hShatX) hsig.1.2,
    posDef_of_pos_algebraMap_le (eigenvalueFloor_pos sys.hShatV) hsig.2.1.2,
    posDef_of_pos_algebraMap_le (eigenvalueFloor_pos sys.hShatW) hsig.2.2.2,
    hsig.2.2.2⟩

/-- Every covariance triple `sig ∈ gelbrichAmbiguitySet sys` lifts to a Gaussian joint measure
`gaussianDisturbanceMeasure T sig.1 sig.2.1 sig.2.2 ∈ gaussianAmbiguitySet sys`. -/
theorem gaussianDisturbanceMeasure_mem_gaussianAmbiguitySet {sys : DRLQGSystem T n m p}
    {sig : Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ}
    (hsig : sig ∈ gelbrichAmbiguitySet sys) :
    gaussianDisturbanceMeasure T sig.1 sig.2.1 sig.2.2 ∈ gaussianAmbiguitySet sys := by
  obtain ⟨hmX, -, hwX⟩ :=
    wassersteinEDist_multivariateGaussian_le_of_mem_gelbrichCovBall sys.hShatX.posSemidef hsig.1
  obtain ⟨hmV, -, hwV⟩ :=
    wassersteinEDist_multivariateGaussian_le_of_mem_gelbrichCovBall sys.hShatV.posSemidef hsig.2.1
  obtain ⟨hmW, -, hwW⟩ :=
    wassersteinEDist_multivariateGaussian_le_of_mem_gelbrichCovBall sys.hShatW.posSemidef hsig.2.2
  exact ⟨_, ⟨⟨inferInstance, IsGaussian.memLp_two_id, hmX, hwX⟩, inferInstance⟩,
    _, ⟨⟨inferInstance, IsGaussian.memLp_two_id, hmV, hwV⟩, inferInstance⟩,
    _, ⟨⟨inferInstance, IsGaussian.memLp_two_id, hmW, hwW⟩, inferInstance⟩, rfl⟩

end GelbrichProjection

/-! ### 4. Causal Policy Sets, Expected Quadratic Cost, and $L^2$ Expectation Bridges -/

section PolicyAndCostBridges

/-- Class $\Pi$ of all measurable causal output-feedback policies (`setting.tex`). -/
def measurablePolicySet (T : ℕ) (m p : Type*) : Set (CausalOutputPolicy T m p) :=
  {π | ∀ t : Fin T, Measurable (π t)}

/-- Class $\Pi_{\mathrm{lin}}$ of all linear causal output-feedback policies
$\pi_t(y_0, \dots, y_t) = \sum_{\tau=0}^t L_{t,\tau} y_\tau$ (`theorem.tex`). -/
def linearPolicySet (T : ℕ) (m p : Type*) [Fintype p] : Set (CausalOutputPolicy T m p) :=
  Set.range (LinearOutputGain.toPolicy (T := T) (m := m) (p := p))

/-- Every linear causal output-feedback policy is measurable
($\Pi_{\mathrm{lin}} \subseteq \Pi$). -/
theorem linearPolicySet_subset_measurablePolicySet {T : ℕ} {m p : Type*} [Fintype p] :
    linearPolicySet T m p ⊆ measurablePolicySet T m p := by
  rintro _ ⟨G, rfl⟩ t
  exact G.measurable_toPolicy t

variable {T : ℕ} {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]

/-- Expected quadratic cost $\mathcal{J}(\pi, \mathbb{P}) \in [0, \infty]$ of a causal output
policy $\pi$ under joint disturbance measure $\mu$ on `DRLQGSampleSpace T n p` (`eq:the-cost`). -/
def drlqgExpectedCost (sys : DRLQGSystem T n m p) (π : CausalOutputPolicy T m p)
    (μ : Measure (DRLQGSampleSpace T n p)) : ℝ≥0∞ :=
  expectedQuadraticCostENNReal μ sys.P sys.Q sys.R sys.A sys.B sys.C π
    (fun ω ↦ (distInitState ω).ofLp)
    (fun t ω ↦ (distProcessNoise t ω).ofLp)
    (fun t ω ↦ (distMeasNoise t ω).ofLp)

section CostMatrices

variable [DecidableEq n]

/-- Initial-state quadratic cost matrix $P_x(K) \succeq 0$ (`appendix:matrices`). -/
def drlqgInitCostMat (sys : DRLQGSystem T n m p)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ) : Matrix n n ℝ :=
  purifiedInitStateCostMat sys.P sys.Q sys.R sys.A sys.B sys.C K

/-- Process-noise quadratic cost matrix $P_v(K) \succeq 0$ (`appendix:matrices`). -/
def drlqgProcessCostMat (sys : DRLQGSystem T n m p)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ) : Matrix n n ℝ :=
  purifiedProcessCostMat sys.P sys.Q sys.R sys.A sys.B sys.C K

/-- Measurement-noise quadratic cost matrix $P_w(K) \succeq 0$ (`appendix:matrices`). -/
def drlqgMeasCostMat (sys : DRLQGSystem T n m p)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ) : Matrix p p ℝ :=
  purifiedMeasCostMat sys.P sys.Q sys.R sys.A sys.B K

/-- Stationary covariance-space linear cost $\mathcal{J}_{\mathrm{lin}}(K, \Sigma) =
\mathrm{tr}(P_x(K) \Sigma_x) + \mathrm{tr}(P_v(K) \Sigma_v) + \mathrm{tr}(P_w(K) \Sigma_w)$
(`preliminaries.tex`). -/
def drlqgLinearCost (sys : DRLQGSystem T n m p)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ)
    (sig : Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ) : ℝ :=
  purifiedLinearCost sys.P sys.Q sys.R sys.A sys.B sys.C K sig.1 sig.2.1 sig.2.2

/-- Definitional trace expansion of `drlqgLinearCost`. -/
theorem drlqgLinearCost_def (sys : DRLQGSystem T n m p)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ)
    (sig : Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ) :
    drlqgLinearCost sys K sig =
      (drlqgInitCostMat sys K * sig.1).trace +
        (drlqgProcessCostMat sys K * sig.2.1).trace +
        (drlqgMeasCostMat sys K * sig.2.2).trace :=
  purifiedLinearCost_def sys.P sys.Q sys.R sys.A sys.B sys.C K sig.1 sig.2.1 sig.2.2

/-- Nonnegativity of `drlqgLinearCost` whenever `sig` has positive semidefinite components. -/
theorem drlqgLinearCost_nonneg (sys : DRLQGSystem T n m p)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ)
    {sig : Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ}
    (hSx : sig.1.PosSemidef) (hSv : sig.2.1.PosSemidef) (hSw : sig.2.2.PosSemidef) :
    0 ≤ drlqgLinearCost sys K sig :=
  purifiedLinearCost_nonneg sys.hP sys.hQ (fun t ↦ (sys.hR t).posSemidef) sys.A sys.B sys.C K
    hSx hSv hSw

end CostMatrices

section DecidableBridges

variable [DecidableEq n] [DecidableEq p]

/-- Purified-output linear policy $\pi_K$ associated to gain matrix $K$ (`preliminaries.tex`). -/
def drlqgPolicyOfGain (sys : DRLQGSystem T n m p)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ) : CausalOutputPolicy T m p :=
  purifiedToOutputPolicy sys.A sys.B sys.C K

/-- Exact parameterization of $\Pi_{\mathrm{lin}}$ by `causalGainSet T m p` via `drlqgPolicyOfGain`
(`preliminaries.tex`). -/
theorem image_drlqgPolicyOfGain_causalGainSet (sys : DRLQGSystem T n m p) :
    drlqgPolicyOfGain sys '' causalGainSet T m p = linearPolicySet T m p := by
  let : DecidableEq m := Classical.decEq m
  ext π
  constructor
  · rintro ⟨K, -, rfl⟩
    exact ⟨_, (purifiedToOutputPolicy_def sys.A sys.B sys.C K).symm⟩
  · rintro ⟨G, rfl⟩
    exact ⟨outputToPurifiedGain sys.A sys.B sys.C G,
      outputToPurifiedGain_mem_causalGainSet sys.A sys.B sys.C G,
      purifiedToOutputPolicy_outputToPurifiedGain sys.A sys.B sys.C G⟩

/-- **Exact $L^2$ expectation bridge on `productDisturbanceMeasure`**: for any centered
square-integrable marginal laws `μx, μv, μw` and `K ∈ causalGainSet T m p`,
`drlqgExpectedCost sys (drlqgPolicyOfGain sys K) (productDisturbanceMeasure T μx μv μw)` equals
`ENNReal.ofReal (drlqgLinearCost sys K (covMatrix μx, covMatrix μv, covMatrix μw))`. -/
theorem drlqgExpectedCost_productDisturbanceMeasure_eq (sys : DRLQGSystem T n m p)
    {K : Matrix (Fin T × m) (Fin T × p) ℝ} (hK : K ∈ causalGainSet T m p)
    {μx μv : Measure (EuclideanSpace ℝ n)} {μw : Measure (EuclideanSpace ℝ p)}
    [IsProbabilityMeasure μx] [IsProbabilityMeasure μv] [IsProbabilityMeasure μw]
    (hμx : MemLp id 2 μx) (hμv : MemLp id 2 μv) (hμw : MemLp id 2 μw)
    (hmX : ∫ x, x ∂μx = 0) (hmV : ∫ x, x ∂μv = 0) (hmW : ∫ x, x ∂μw = 0) :
    drlqgExpectedCost sys (drlqgPolicyOfGain sys K) (productDisturbanceMeasure T μx μv μw) =
      ENNReal.ofReal (drlqgLinearCost sys K
        (TauCeti.covMatrix μx, TauCeti.covMatrix μv, TauCeti.covMatrix μw)) := by
  let μ := productDisturbanceMeasure T μx μv μw
  obtain ⟨hind_xv, hind_w, -⟩ := independence_productDisturbanceMeasure T μx μv μw
  have hlawX := hasLaw_distInitState T μx μv μw
  have hlawV := hasLaw_distProcessNoise T μx μv μw
  have hlawW := hasLaw_distMeasNoise T μx μv μw
  have hx₀ : MemLp (distInitState (T := T) (n := n) (p := p)) 2 μ :=
    hμx.comp_measurePreserving ⟨measurable_distInitState, hlawX.map_eq⟩
  have hv : ∀ t, MemLp (distProcessNoise (T := T) (n := n) (p := p) t) 2 μ := fun t ↦
    hμv.comp_measurePreserving ⟨measurable_distProcessNoise t, (hlawV t).map_eq⟩
  have hw : ∀ t, MemLp (distMeasNoise (T := T) (n := n) (p := p) t) 2 μ := fun t ↦
    hμw.comp_measurePreserving ⟨measurable_distMeasNoise t, (hlawW t).map_eq⟩
  have hx₀_mean : ∫ ω, distInitState ω ∂μ = 0 := by rw [hlawX.integral_eq, hmX]
  have hv_mean : ∀ t, ∫ ω, distProcessNoise t ω ∂μ = 0 := fun t ↦ by
    rw [(hlawV t).integral_eq, hmV]
  have hw_mean : ∀ t, ∫ ω, distMeasNoise t ω ∂μ = 0 := fun t ↦ by
    rw [(hlawW t).integral_eq, hmW]
  exact expectedQuadraticCostENNReal_purifiedToOutputPolicy_eq
    sys.hP sys.hQ (fun t ↦ (sys.hR t).posSemidef) sys.A sys.B sys.C hK hx₀ hv hw
    hx₀_mean hv_mean hw_mean
    (fun t ↦ crossCovMatrix_eq_zero_of_indepFun
      (hind_xv.indepFun (by simp : (none : Option (Fin T)) ≠ some t)) hx₀ (hv t))
    (fun t ↦ crossCovMatrix_eq_zero_of_indepFun
      (indepFun_prod (measurable_pi_apply none) (measurable_pi_apply t)) hx₀ (hw t))
    (fun t s hts ↦ crossCovMatrix_eq_zero_of_indepFun
      (hind_xv.indepFun (by simp [hts] : (some t : Option (Fin T)) ≠ some s)) (hv t) (hv s))
    (fun t s hts ↦ crossCovMatrix_eq_zero_of_indepFun (hind_w.indepFun hts) (hw t) (hw s))
    (fun t s ↦ crossCovMatrix_eq_zero_of_indepFun
      (indepFun_prod (measurable_pi_apply (some t)) (measurable_pi_apply s)) (hv t) (hw s))
    (congrArg TauCeti.covMatrix hlawX.map_eq)
    (fun t ↦ congrArg TauCeti.covMatrix (hlawV t).map_eq)
    (fun t ↦ congrArg TauCeti.covMatrix (hlawW t).map_eq)

/-- **Wasserstein-to-Gelbrich cost projection (`preliminaries.tex`)**: every `μ ∈ ambiguitySet sys`
projects to a covariance triple `sig ∈ gelbrichAmbiguitySet sys` on which `drlqgExpectedCost` agrees
with `ENNReal.ofReal (drlqgLinearCost sys K sig)` for all `K ∈ causalGainSet T m p`. -/
theorem exists_mem_gelbrichAmbiguitySet_cost_eq {sys : DRLQGSystem T n m p}
    {μ : Measure (DRLQGSampleSpace T n p)} (hμ : μ ∈ ambiguitySet sys) :
    ∃ sig ∈ gelbrichAmbiguitySet sys,
      ∀ K ∈ causalGainSet T m p,
        drlqgExpectedCost sys (drlqgPolicyOfGain sys K) μ =
          ENNReal.ofReal (drlqgLinearCost sys K sig) := by
  obtain ⟨μx, ⟨hprobX, hmemX, hmX, hwX⟩, μv, ⟨hprobV, hmemV, hmV, hwV⟩,
    μw, ⟨hprobW, hmemW, hmW, hwW⟩, rfl⟩ := hμ
  refine ⟨(TauCeti.covMatrix μx, TauCeti.covMatrix μv, TauCeti.covMatrix μw),
    ⟨covMatrix_mem_gelbrichCovBall_of_wassersteinEDist_le hmemX hmX sys.hShatX.posSemidef
        sys.hRadiusX.le hwX,
      covMatrix_mem_gelbrichCovBall_of_wassersteinEDist_le hmemV hmV sys.hShatV.posSemidef
        sys.hRadiusV.le hwV,
      covMatrix_mem_gelbrichCovBall_of_wassersteinEDist_le hmemW hmW sys.hShatW.posSemidef
        sys.hRadiusW.le hwW⟩,
    fun K hK ↦ drlqgExpectedCost_productDisturbanceMeasure_eq sys hK hmemX hmemV hmemW hmX hmV hmW⟩

/-- **Gelbrich-to-Gaussian cost realization (`preliminaries.tex`)**: for any positive semidefinite
covariances `(Sx, Sv, Sw)` and `K ∈ causalGainSet T m p`, `gaussianDisturbanceMeasure T Sx Sv Sw`
realizes `ENNReal.ofReal (drlqgLinearCost sys K (Sx, Sv, Sw))`. -/
theorem drlqgExpectedCost_gaussianDisturbanceMeasure_eq (sys : DRLQGSystem T n m p)
    {K : Matrix (Fin T × m) (Fin T × p) ℝ} (hK : K ∈ causalGainSet T m p)
    {sig : Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ}
    (hSx : sig.1.PosSemidef) (hSv : sig.2.1.PosSemidef) (hSw : sig.2.2.PosSemidef) :
    drlqgExpectedCost sys (drlqgPolicyOfGain sys K)
        (gaussianDisturbanceMeasure T sig.1 sig.2.1 sig.2.2) =
      ENNReal.ofReal (drlqgLinearCost sys K sig) := by
  rw [gaussianDisturbanceMeasure, drlqgExpectedCost_productDisturbanceMeasure_eq sys hK
    IsGaussian.memLp_two_id IsGaussian.memLp_two_id IsGaussian.memLp_two_id
    integral_id_multivariateGaussian integral_id_multivariateGaussian
    integral_id_multivariateGaussian,
    TauCeti.Probability.covMatrix_multivariateGaussian 0 hSx,
    TauCeti.Probability.covMatrix_multivariateGaussian 0 hSv,
    TauCeti.Probability.covMatrix_multivariateGaussian 0 hSw]

/-- **Gaussian LQG optimality on `gaussianAmbiguitySet sys` (`proof.tex:59-65`)**: for every
`μ ∈ gaussianAmbiguitySet sys`, there exists a linear gain `KOpt ∈ causalGainSet T m p` whose
induced policy minimizes `drlqgExpectedCost sys · μ` over all measurable causal policies
`π ∈ measurablePolicySet T m p`. -/
theorem exists_mem_causalGainSet_isMin_measurablePolicySet {sys : DRLQGSystem T n m p}
    {μ : Measure (DRLQGSampleSpace T n p)} (hμ : μ ∈ gaussianAmbiguitySet sys) :
    ∃ KOpt ∈ causalGainSet T m p,
      ∀ π ∈ measurablePolicySet T m p,
        drlqgExpectedCost sys (drlqgPolicyOfGain sys KOpt) μ ≤ drlqgExpectedCost sys π μ := by
  let : DecidableEq m := Classical.decEq m
  obtain ⟨μx, ⟨⟨hprobX, _, hmX, _⟩, hgX⟩, μv, ⟨⟨hprobV, _, hmV, _⟩, hgV⟩,
    μw, ⟨⟨hprobW, _, hmW, _⟩, hgW⟩, rfl⟩ := hμ
  have hlawX := hasLaw_distInitState T μx μv μw
  have hlawV := hasLaw_distProcessNoise T μx μv μw
  have hlawW := hasLaw_distMeasNoise T μx μv μw
  obtain ⟨hind_xv, hind_w, hind_xvw⟩ := independence_productDisturbanceMeasure T μx μv μw
  obtain ⟨GOpt, -, hmin⟩ := exists_linearOutputGain_isMin_expectedQuadraticCostENNReal
    sys.A sys.B sys.C sys.hP sys.hQ sys.hR
    measurable_distInitState measurable_distProcessNoise measurable_distMeasNoise
    hlawX.hasGaussianLaw (fun t ↦ (hlawV t).hasGaussianLaw) (fun t ↦ (hlawW t).hasGaussianLaw)
    (by rw [hlawX.integral_eq, hmX])
    (fun t ↦ by rw [(hlawV t).integral_eq, hmV])
    (fun t ↦ by rw [(hlawW t).integral_eq, hmW])
    hind_xv hind_w hind_xvw
  refine ⟨outputToPurifiedGain sys.A sys.B sys.C GOpt,
    outputToPurifiedGain_mem_causalGainSet sys.A sys.B sys.C GOpt, fun π hπ ↦ ?_⟩
  change expectedQuadraticCostENNReal _ _ _ _ _ _ _
    (purifiedToOutputPolicy sys.A sys.B sys.C (outputToPurifiedGain sys.A sys.B sys.C GOpt))
    _ _ _ ≤ _
  rw [purifiedToOutputPolicy_outputToPurifiedGain]
  exact hmin π hπ

end DecidableBridges

end PolicyAndCostBridges

/-! ### 5. Non-Gaussian Rademacher Witness ($\mathcal{W}_{\mathcal{N}} \subsetneq \mathcal{W}$) -/

section NonGaussianWitness

/-- Symmetric Rademacher distribution $\frac{1}{2} \delta_{e_0} + \frac{1}{2} \delta_{-e_0}$ on
`EuclideanSpace ℝ (Fin 1)`. -/
def rademacherLaw1D : Measure (EuclideanSpace ℝ (Fin 1)) :=
  let e₀ : EuclideanSpace ℝ (Fin 1) := toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  (1 / 2 : ℝ≥0∞) • Measure.dirac e₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac (-e₀)

private lemma not_isGaussian_rademacherLaw1D : ¬ IsGaussian rademacherLaw1D := by
  intro hg
  let e₀ : EuclideanSpace ℝ (Fin 1) := toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hmap := IsGaussian.map_eq_gaussianReal (μ := rademacherLaw1D) L
  set m : ℝ := ∫ x, L x ∂rademacherLaw1D
  set v : ℝ≥0 := Var[L; rademacherLaw1D].toNNReal
  have h1_rad : (rademacherLaw1D.map L) ({1} : Set ℝ) = 1 / 2 := by
    rw [Measure.map_apply L.continuous.measurable (measurableSet_singleton 1)]
    have hs : MeasurableSet (L ⁻¹' ({1} : Set ℝ)) :=
      L.continuous.measurable (measurableSet_singleton 1)
    have he0 : e₀ ∈ L ⁻¹' ({1} : Set ℝ) := by simp [L, e₀]
    have hne0 : -e₀ ∉ L ⁻¹' ({1} : Set ℝ) := by simp [L, e₀]; norm_num
    simp [rademacherLaw1D, e₀, Measure.dirac_apply' _ hs, he0, hne0]
  rw [hmap] at h1_rad
  have h0_ne : (0 : ℝ≥0∞) ≠ 2⁻¹ := (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top).symm
  by_cases hv : v = 0
  · rw [hv, gaussianReal_zero_var, Measure.dirac_apply' m (measurableSet_singleton 1)] at h1_rad
    by_cases hm : m = 1
    · rw [Set.indicator_of_mem (by simp [hm]), one_div] at h1_rad
      have h21 : (2 : ℝ≥0∞) = 1 := ENNReal.inv_eq_one.mp h1_rad.symm
      norm_num at h21
    · rw [Set.indicator_of_notMem (by simpa [Set.mem_singleton_iff] using hm), one_div] at h1_rad
      exact h0_ne h1_rad
  · have := nullSingletonClass_gaussianReal (μ := m) hv
    rw [measure_singleton 1, one_div] at h1_rad
    exact h0_ne h1_rad

/-- **Strict inclusion $\mathcal{W}_{\mathcal{N}} \subsetneq \mathcal{W}$ (`disturbances.tex:87`)**:
on `unitDRLQGSystem T`, replacing the initial-state marginal by `rademacherLaw1D` produces a
centered finite-second-moment non-Gaussian disturbance distribution belonging to
`ambiguitySet (unitDRLQGSystem T) \ gaussianAmbiguitySet (unitDRLQGSystem T)`. -/
theorem exists_nonGaussian_mem_ambiguitySet_diff (T : ℕ) :
    let g1 := multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
    productDisturbanceMeasure T rademacherLaw1D g1 g1 ∈
      ambiguitySet (unitDRLQGSystem T) \ gaussianAmbiguitySet (unitDRLQGSystem T) := by
  intro g1
  let e₀ : EuclideanSpace ℝ (Fin 1) := toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have hhalf_ne : (1 / 2 : ℝ≥0∞) ≠ ∞ := by simp
  have hprob : IsProbabilityMeasure rademacherLaw1D := ⟨by
    simp only [rademacherLaw1D, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.add_halves 1⟩
  have hmem : MemLp id 2 rademacherLaw1D :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr <|
      ((integrable_dirac (a := e₀) eNorm_lt_top).smul_measure hhalf_ne).add_measure
        ((integrable_dirac (a := -e₀) eNorm_lt_top).smul_measure hhalf_ne)
  have hmean : ∫ x, x ∂rademacherLaw1D = 0 := by
    rw [show rademacherLaw1D = (1 / 2 : ℝ≥0∞) • Measure.dirac e₀ +
          (1 / 2 : ℝ≥0∞) • Measure.dirac (-e₀) from rfl,
      integral_add_measure ((integrable_dirac eNorm_lt_top).smul_measure hhalf_ne)
        ((integrable_dirac eNorm_lt_top).smul_measure hhalf_ne),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    module
  have hcov : TauCeti.covMatrix rademacherLaw1D = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have hmk (k : Fin 1) : ∫ x, x k ∂rademacherLaw1D = 0 := by
      have hp := (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm
        (hmem.integrable one_le_two)
      simpa only [id_eq, EuclideanSpace.coe_proj, hmean, PiLp.zero_apply, map_zero] using hp
    ext i j
    rw [TauCeti.covMatrix_apply, covariance]
    simp_rw [hmk, sub_zero]
    rw [show rademacherLaw1D = (1 / 2 : ℝ≥0∞) • Measure.dirac e₀ +
          (1 / 2 : ℝ≥0∞) • Measure.dirac (-e₀) from rfl,
      integral_add_measure ((integrable_dirac eNorm_lt_top).smul_measure hhalf_ne)
        ((integrable_dirac eNorm_lt_top).smul_measure hhalf_ne),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    fin_cases i; fin_cases j
    change (1 / 2 : ℝ≥0∞).toReal * ((1 : ℝ) * 1) + (1 / 2 : ℝ≥0∞).toReal * ((-1 : ℝ) * -1) = 1
    norm_num
  have hg1_memLp : MemLp (id : EuclideanSpace ℝ (Fin 1) → _) 2 g1 := IsGaussian.memLp_two_id
  have hw_le : TauCeti.wassersteinEDist 2 rademacherLaw1D g1 ≤ ENNReal.ofReal 2 := by
    let π := rademacherLaw1D.prod g1
    have hπ : TauCeti.IsCoupling π rademacherLaw1D g1 := TauCeti.isCoupling_prod rademacherLaw1D g1
    have hfst : MemLp (Prod.fst : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → _) 2 π :=
      hmem.comp_measurePreserving hπ.measurePreserving_fst
    have hsnd : MemLp (Prod.snd : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → _) 2 π :=
      hg1_memLp.comp_measurePreserving hπ.measurePreserving_snd
    have hint : Integrable (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        ‖z.1 - z.2‖ ^ 2) π :=
      (memLp_two_iff_integrable_sq_norm (hfst.sub hsnd).aestronglyMeasurable).mp (hfst.sub hsnd)
    have hcross : crossCovMatrix π Prod.fst Prod.snd = 0 :=
      crossCovMatrix_eq_zero_of_indepFun (indepFun_prod measurable_id measurable_id) hfst hsnd
    have hint_eq : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π = 2 := by
      rw [integral_norm_sub_sq_eq_of_isCoupling hπ hmem hg1_memLp, hmean,
        integral_id_multivariateGaussian, hcov,
        TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one, hcross]
      simp [Matrix.trace_one]; norm_num
    have hsq : TauCeti.wassersteinEDist 2 rademacherLaw1D g1 ^ (2 : ℝ) ≤ ENNReal.ofReal 4 := by
      calc TauCeti.wassersteinEDist 2 rademacherLaw1D g1 ^ (2 : ℝ)
          ≤ ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal ∂π := by
            simpa only [ENNReal.toReal_ofNat] using
              TauCeti.wassersteinEDist_rpow_le_lintegral measurable_edist two_ne_zero
                ENNReal.ofNat_ne_top hπ
        _ = ENNReal.ofReal (∫ z, ‖z.1 - z.2‖ ^ 2 ∂π) := by
            simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using
              TauCeti.lintegral_edist_sq_eq_ofReal_integral hint
        _ ≤ ENNReal.ofReal 4 := by rw [hint_eq]; exact ENNReal.ofReal_le_ofReal (by norm_num)
    calc TauCeti.wassersteinEDist 2 rademacherLaw1D g1
        = (TauCeti.wassersteinEDist 2 rademacherLaw1D g1 ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [← ENNReal.rpow_mul]; norm_num
      _ ≤ (ENNReal.ofReal 4) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hsq (by norm_num)
      _ = ENNReal.ofReal 2 := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num),
            ← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hg1_mem := nominalGaussian_mem_gaussianMarginalAmbiguitySet
    (shat := (1 : Matrix (Fin 1) (Fin 1) ℝ)) Matrix.PosSemidef.one zero_le_one
  refine ⟨⟨rademacherLaw1D, ⟨hprob, hmem, hmean, hw_le⟩, g1, hg1_mem.1, g1, hg1_mem.1, rfl⟩, ?_⟩
  rintro ⟨μx, ⟨⟨hprobX, _, _, _⟩, hgX⟩, μv, ⟨⟨hprobV, _, _, _⟩, _⟩,
    μw, ⟨⟨hprobW, _, _, _⟩, _⟩, heq⟩
  have hmap := congrArg (fun ν ↦ ν.map (distInitState (T := T) (n := Fin 1) (p := Fin 1))) heq
  rw [(hasLaw_distInitState T rademacherLaw1D g1 g1).map_eq,
    (hasLaw_distInitState T μx μv μw).map_eq] at hmap
  exact not_isGaussian_rademacherLaw1D (hmap ▸ hgX)

end NonGaussianWitness

end Papers.arxiv_2410_22826

end
