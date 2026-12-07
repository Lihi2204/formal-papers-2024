module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimia Kazemian, Yahya Sattar, Sarah Dean,
   "Random Features Approximation for Control-Affine Systems", arXiv:2406.06514 (v2),
   https://arxiv.org/abs/2406.06514v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.RandomFourier
public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import PaperLib.Statistics.Bayesian.KernelBanditPosterior
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Shared Definitions for Random Features Approximation for Control-Affine Systems

Canonical Euclidean, RKHS, kernel, Gaussian-process, random-feature, certificate-function,
and two-link manipulator definitions for formalizing `arXiv:2406.06514v2`
(*Random Features Approximation for Control-Affine Systems*, Kazemian–Sattar–Dean, L4DC 2024)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_06514.augControl`: augmented control vector `[uᵀ, 1]ᵀ` in
  `EuclideanSpace ℝ (Fin (m + 1))`.
* `Papers.arxiv_2406_06514.ControlAffineDynamics`, `Papers.arxiv_2406_06514.IsAffineInControl`,
  `Papers.arxiv_2406_06514.lieDeriv`, `Papers.arxiv_2406_06514.ridgeLoss`: control-affine
  dynamical systems, control-affineness, certificate function Lie derivatives, and ridge
  regression objective.
* `Papers.arxiv_2406_06514.rffStateBasis`, `Papers.arxiv_2406_06514.adpBasis`,
  `Papers.arxiv_2406_06514.adBasis`, `Papers.arxiv_2406_06514.adpKernel`,
  `Papers.arxiv_2406_06514.adKernelMatrix`, `Papers.arxiv_2406_06514.adKernel`: state-dependent
  random Fourier features and the Affine Dot Product (ADP) and Affine Dense (AD) compound bases
  and compound kernels.
* `Papers.arxiv_2406_06514.kernelGramMatrix`, `Papers.arxiv_2406_06514.kernelEvalVec`,
  `Papers.arxiv_2406_06514.featureDesignMatrix`, `Papers.arxiv_2406_06514.gpPosteriorMean`,
  `Papers.arxiv_2406_06514.gpPosteriorVar`, `Papers.arxiv_2406_06514.gpPosteriorStd`,
  `Papers.arxiv_2406_06514.rfPosteriorMean`, `Papers.arxiv_2406_06514.rfPosteriorVar`,
  `Papers.arxiv_2406_06514.rfPosteriorStd`: GP and random-feature posterior mean, variance, and
  standard deviation estimators.
* `Papers.arxiv_2406_06514.ccfQpObjective`, `Papers.arxiv_2406_06514.ccfQpFeasible`,
  `Papers.arxiv_2406_06514.ceCcfQpFeasible`,
  `Papers.arxiv_2406_06514.residualCeCcfQpFeasible`,
  `Papers.arxiv_2406_06514.blrCcfSocpFeasible`,
  `Papers.arxiv_2406_06514.rfCcfSocpFeasible`: exact and certainty-equivalent CCF-QP and robust
  BLR/RF second-order cone controller objectives and feasible sets.
* `Papers.arxiv_2406_06514.DoublePendulum`, `Papers.arxiv_2406_06514.trueDoublePendulum`,
  `Papers.arxiv_2406_06514.nominalDoublePendulum`,
  `Papers.arxiv_2406_06514.dipKineticEnergy`, `Papers.arxiv_2406_06514.dipPotentialEnergy`,
  `Papers.arxiv_2406_06514.dipLagrangian`, `Papers.arxiv_2406_06514.dipInertiaMatrix`,
  `Papers.arxiv_2406_06514.dipCoriolisMatrix`, `Papers.arxiv_2406_06514.dipGravityVec`,
  `Papers.arxiv_2406_06514.dipInputMatrix`, `Papers.arxiv_2406_06514.dipPaperInputVec`,
  `Papers.arxiv_2406_06514.dipClfMatrix`, `Papers.arxiv_2406_06514.dipQuadClf`: two-link
  double inverted pendulum Lagrangian, manipulator matrices, and quadratic CLF.

## Source correspondence

* `root.tex` (`arXiv:2406.06514v2`).

## Formalization notes

See `Papers/arxiv_2406_06514/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2406_06514

open Finset InnerProductSpace Matrix ProbabilityTheory Real
open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Augmented Control Vectors, Control-Affine Dynamics, and Ridge Regression -/

/-- Augmented control vector `[uᵀ, 1]ᵀ` in `EuclideanSpace ℝ (Fin (m + 1))`. -/
def augControl {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (@Fin.snoc _ (fun _ ↦ ℝ) u.ofLp (1 : ℝ))

/-- Unfolding equation for `augControl`. -/
lemma augControl_def {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    augControl u = WithLp.toLp 2 (@Fin.snoc _ (fun _ ↦ ℝ) u.ofLp (1 : ℝ)) :=
  rfl

/-- Evaluation of `augControl u` on an input coordinate `Fin.castSucc i`. -/
@[simp, grind =]
lemma augControl_castSucc {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (augControl u).ofLp (Fin.castSucc i) = u.ofLp i :=
  @Fin.snoc_castSucc _ (fun _ ↦ ℝ) (1 : ℝ) u.ofLp i

/-- Evaluation of `augControl u` on the homogeneous coordinate `Fin.last m`. -/
@[simp, grind =]
lemma augControl_last {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    (augControl u).ofLp (Fin.last m) = 1 :=
  @Fin.snoc_last _ (fun _ ↦ ℝ) (1 : ℝ) u.ofLp

/-- Inner product identity `⟪augControl u, augControl u'⟫_ℝ = ⟪u, u'⟫_ℝ + 1`. -/
@[simp]
lemma inner_augControl_eq {m : ℕ} (u u' : EuclideanSpace ℝ (Fin m)) :
    ⟪augControl u, augControl u'⟫_ℝ = ⟪u, u'⟫_ℝ + 1 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_castSucc,
    augControl_castSucc, augControl_last, mul_one]

/-- Squared Euclidean norm identity `‖augControl u‖ ^ 2 = ‖u‖ ^ 2 + 1`. -/
@[simp]
lemma norm_sq_augControl {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    ‖augControl u‖ ^ 2 = ‖u‖ ^ 2 + 1 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_augControl_eq]

/-- Control-affine dynamical system with drift `drift : ℝ^n → ℝ^n` and state-dependent actuation
matrix `actuation : ℝ^n → ℝ^{n × m}`. -/
@[ext]
structure ControlAffineDynamics (n m : ℕ) where
  /-- State drift vector field `f(x)`. -/
  drift : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  /-- State-dependent actuation matrix `g(x)`. -/
  actuation : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ

/-- Right-hand side `f(x) + g(x) u` of a control-affine dynamical system. -/
def ControlAffineDynamics.rhs {n m : ℕ} (dyn : ControlAffineDynamics n m)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  dyn.drift x + WithLp.toLp 2 (dyn.actuation x *ᵥ u.ofLp)

/-- Unfolding equation for `ControlAffineDynamics.rhs`. -/
lemma ControlAffineDynamics.rhs_def {n m : ℕ} (dyn : ControlAffineDynamics n m)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    dyn.rhs x u = dyn.drift x + WithLp.toLp 2 (dyn.actuation x *ᵥ u.ofLp) :=
  rfl

/-- Coordinatewise evaluation of `ControlAffineDynamics.rhs`. -/
@[simp, grind =]
lemma ControlAffineDynamics.rhs_apply {n m : ℕ} (dyn : ControlAffineDynamics n m)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    (dyn.rhs x u).ofLp i = (dyn.drift x).ofLp i + (dyn.actuation x *ᵥ u.ofLp) i :=
  rfl

/-- Property that a real-valued model `h : X → ℝ^m → ℝ` is affine in its control argument `u`. -/
def IsAffineInControl {X : Type*} {m : ℕ} (h : X → EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  ∀ x : X, ∃ (a : EuclideanSpace ℝ (Fin m)) (b : ℝ), ∀ u : EuclideanSpace ℝ (Fin m),
    h x u = ⟪a, u⟫_ℝ + b

/-- Unfolding characterization of `IsAffineInControl`. -/
@[simp, grind =]
lemma isAffineInControl_iff {X : Type*} {m : ℕ} (h : X → EuclideanSpace ℝ (Fin m) → ℝ) :
    IsAffineInControl h ↔
      ∀ x : X, ∃ (a : EuclideanSpace ℝ (Fin m)) (b : ℝ), ∀ u : EuclideanSpace ℝ (Fin m),
        h x u = ⟪a, u⟫_ℝ + b :=
  Iff.rfl

/-- Equivalence between `IsAffineInControl` and homogeneous dot-product representation against
`augControl u`. -/
theorem isAffineInControl_iff_augControl {X : Type*} {m : ℕ}
    (h : X → EuclideanSpace ℝ (Fin m) → ℝ) :
    IsAffineInControl h ↔
      ∀ x : X, ∃ w : EuclideanSpace ℝ (Fin (m + 1)), ∀ u : EuclideanSpace ℝ (Fin m),
        h x u = ⟪w, augControl u⟫_ℝ := by
  constructor
  · intro hh x
    obtain ⟨a, b, hab⟩ := hh x
    refine ⟨WithLp.toLp 2 (@Fin.snoc _ (fun _ ↦ ℝ) a.ofLp b), fun u ↦ ?_⟩
    rw [hab u]
    symm
    rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
    simp only [RCLike.inner_apply, conj_trivial, augControl_castSucc, augControl_last,
      @Fin.snoc_castSucc _ (fun _ ↦ ℝ), @Fin.snoc_last _ (fun _ ↦ ℝ), PiLp.inner_apply]
    ring
  · intro hw x
    obtain ⟨w, hwu⟩ := hw x
    refine ⟨WithLp.toLp 2 (fun i : Fin m ↦ w.ofLp (Fin.castSucc i)), w.ofLp (Fin.last m),
      fun u ↦ ?_⟩
    rw [hwu u, PiLp.inner_apply, Fin.sum_univ_castSucc]
    simp only [RCLike.inner_apply, conj_trivial, augControl_castSucc, augControl_last,
      PiLp.inner_apply]
    ring

/-- Lie derivative `∇ C(x)ᵀ (f(x) + g(x) u)` of a certificate function `C : ℝ^n → ℝ` along
control-affine dynamics `dyn`. -/
noncomputable def lieDeriv {n m : ℕ} (C : EuclideanSpace ℝ (Fin n) → ℝ)
    (dyn : ControlAffineDynamics n m)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ⟪gradient C x, dyn.rhs x u⟫_ℝ

/-- Unfolding equation for `lieDeriv`. -/
lemma lieDeriv_def {n m : ℕ} (C : EuclideanSpace ℝ (Fin n) → ℝ) (dyn : ControlAffineDynamics n m)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    lieDeriv C dyn x u = ⟪gradient C x, dyn.rhs x u⟫_ℝ :=
  rfl

/-- Control-affine decomposition of `lieDeriv C dyn x u` into actuation inner product plus drift
Lie derivative. -/
@[simp]
lemma lieDeriv_eq_inner_add {n m : ℕ} (C : EuclideanSpace ℝ (Fin n) → ℝ)
    (dyn : ControlAffineDynamics n m) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) :
    lieDeriv C dyn x u =
      ⟪WithLp.toLp 2 ((dyn.actuation x)ᵀ *ᵥ (gradient C x).ofLp), u⟫_ℝ +
        ⟪gradient C x, dyn.drift x⟫_ℝ := by
  rw [lieDeriv_def, ControlAffineDynamics.rhs_def, inner_add_right]
  have hact : ⟪gradient C x, WithLp.toLp 2 (dyn.actuation x *ᵥ u.ofLp)⟫_ℝ =
      ⟪WithLp.toLp 2 ((dyn.actuation x)ᵀ *ᵥ (gradient C x).ofLp), u⟫_ℝ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mulVec, dotProduct,
      transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hact, add_comm]

/-- The Lie derivative `lieDeriv C dyn` of any certificate function along control-affine dynamics
is affine in control. -/
theorem isAffineInControl_lieDeriv {n m : ℕ} (C : EuclideanSpace ℝ (Fin n) → ℝ)
    (dyn : ControlAffineDynamics n m) :
    IsAffineInControl (lieDeriv C dyn) :=
  fun x ↦ ⟨WithLp.toLp 2 ((dyn.actuation x)ᵀ *ᵥ (gradient C x).ofLp),
    ⟪gradient C x, dyn.drift x⟫_ℝ, fun u ↦ lieDeriv_eq_inner_add C dyn x u⟩

/-- Regularized least-squares (ridge regression) objective
`∑ i, (⟪φ (s i), w⟫_ℝ - z i) ^ 2 + reg * ‖w‖ ^ 2`. -/
noncomputable def ridgeLoss {S : Type*} {N D : ℕ} (φ : S → EuclideanSpace ℝ (Fin D))
    (s : Fin N → S) (z : Fin N → ℝ) (reg : ℝ) (w : EuclideanSpace ℝ (Fin D)) : ℝ :=
  (∑ i : Fin N, (⟪φ (s i), w⟫_ℝ - z i) ^ 2) + reg * ‖w‖ ^ 2

/-- Unfolding equation for `ridgeLoss`. -/
lemma ridgeLoss_def {S : Type*} {N D : ℕ} (φ : S → EuclideanSpace ℝ (Fin D))
    (s : Fin N → S) (z : Fin N → ℝ) (reg : ℝ) (w : EuclideanSpace ℝ (Fin D)) :
    ridgeLoss φ s z reg w = (∑ i : Fin N, (⟪φ (s i), w⟫_ℝ - z i) ^ 2) + reg * ‖w‖ ^ 2 :=
  rfl

/-! ### 2. Compound Control-Affine Bases and Kernels -/

/-- State-dependent trigonometric random Fourier feature map of dimension `K * 2` on `ℝ^n`. -/
noncomputable def rffStateBasis {n K : ℕ} (ω : Fin K → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (K * 2)) :=
  ProbabilityTheory.randomFourierFeature ω x

/-- Unfolding equation for `rffStateBasis`. -/
lemma rffStateBasis_def {n K : ℕ} (ω : Fin K → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    rffStateBasis ω x = ProbabilityTheory.randomFourierFeature ω x :=
  rfl

/-- Affine Dot Product (ADP) compound basis combining `m + 1` state-dependent feature maps
`ψ : Fin (m + 1) → X → EuclideanSpace ℝ (Fin D)` into dimension `(m + 1) * D`. -/
def adpBasis {X : Type*} {m D : ℕ} (ψ : Fin (m + 1) → X → EuclideanSpace ℝ (Fin D))
    (x : X) (u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin ((m + 1) * D)) :=
  WithLp.toLp 2 fun r : Fin ((m + 1) * D) ↦
    let ir := (finProdFinEquiv (m := m + 1) (n := D)).symm r
    (augControl u).ofLp ir.1 * (ψ ir.1 x).ofLp ir.2

/-- Unfolding equation for `adpBasis`. -/
lemma adpBasis_def {X : Type*} {m D : ℕ} (ψ : Fin (m + 1) → X → EuclideanSpace ℝ (Fin D))
    (x : X) (u : EuclideanSpace ℝ (Fin m)) :
    adpBasis ψ x u = WithLp.toLp 2 fun r : Fin ((m + 1) * D) ↦
      let ir := (finProdFinEquiv (m := m + 1) (n := D)).symm r
      (augControl u).ofLp ir.1 * (ψ ir.1 x).ofLp ir.2 :=
  rfl

/-- Block-coordinate evaluation of `adpBasis`. -/
@[simp, grind =]
lemma adpBasis_apply {X : Type*} {m D : ℕ} (ψ : Fin (m + 1) → X → EuclideanSpace ℝ (Fin D))
    (x : X) (u : EuclideanSpace ℝ (Fin m)) (i : Fin (m + 1)) (r : Fin D) :
    (adpBasis ψ x u).ofLp (finProdFinEquiv (i, r)) = (augControl u).ofLp i * (ψ i x).ofLp r := by
  dsimp only [adpBasis_def]
  rw [Equiv.symm_apply_apply]

/-- Inner product identity for `adpBasis`. -/
@[simp]
theorem inner_adpBasis_eq {X : Type*} {m D : ℕ}
    (ψ : Fin (m + 1) → X → EuclideanSpace ℝ (Fin D)) (x x' : X)
    (u u' : EuclideanSpace ℝ (Fin m)) :
    ⟪adpBasis ψ x u, adpBasis ψ x' u'⟫_ℝ =
      ∑ i : Fin (m + 1), (augControl u).ofLp i * ⟪ψ i x, ψ i x'⟫_ℝ * (augControl u').ofLp i := by
  rw [PiLp.inner_apply, ← Equiv.sum_comp (finProdFinEquiv (m := m + 1) (n := D)),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, adpBasis_apply, PiLp.inner_apply, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

/-- Affine Dense (AD) compound basis combining `m + 1` state-dependent feature maps
`ψ : Fin (m + 1) → X → EuclideanSpace ℝ (Fin D)` into dimension `D`. -/
def adBasis {X : Type*} {m D : ℕ} (ψ : Fin (m + 1) → X → EuclideanSpace ℝ (Fin D))
    (x : X) (u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin D) :=
  ∑ i : Fin (m + 1), (augControl u).ofLp i • ψ i x

/-- Unfolding equation for `adBasis`. -/
lemma adBasis_def {X : Type*} {m D : ℕ} (ψ : Fin (m + 1) → X → EuclideanSpace ℝ (Fin D))
    (x : X) (u : EuclideanSpace ℝ (Fin m)) :
    adBasis ψ x u = ∑ i : Fin (m + 1), (augControl u).ofLp i • ψ i x :=
  rfl

/-- Coordinate evaluation of `adBasis`. -/
@[simp, grind =]
lemma adBasis_apply {X : Type*} {m D : ℕ} (ψ : Fin (m + 1) → X → EuclideanSpace ℝ (Fin D))
    (x : X) (u : EuclideanSpace ℝ (Fin m)) (r : Fin D) :
    (adBasis ψ x u).ofLp r = ∑ i : Fin (m + 1), (augControl u).ofLp i * (ψ i x).ofLp r := by
  rw [adBasis_def]
  induction (Finset.univ : Finset (Fin (m + 1))) using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp only [Finset.sum_cons, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ih]

/-- Inner product identity for `adBasis`. -/
@[simp]
theorem inner_adBasis_eq {X : Type*} {m D : ℕ}
    (ψ : Fin (m + 1) → X → EuclideanSpace ℝ (Fin D)) (x x' : X)
    (u u' : EuclideanSpace ℝ (Fin m)) :
    ⟪adBasis ψ x u, adBasis ψ x' u'⟫_ℝ =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (augControl u).ofLp i * ⟪ψ i x, ψ j x'⟫_ℝ * (augControl u').ofLp j := by
  simp only [adBasis_def, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Affine Dot Product (ADP) compound kernel constructed from `m + 1` state kernels. -/
def adpKernel {X : Type*} {m : ℕ} (k : Fin (m + 1) → X → X → ℝ)
    (s s' : X × EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i : Fin (m + 1), (augControl s.2).ofLp i * k i s.1 s'.1 * (augControl s'.2).ofLp i

/-- Unfolding equation for `adpKernel`. -/
lemma adpKernel_def {X : Type*} {m : ℕ} (k : Fin (m + 1) → X → X → ℝ)
    (s s' : X × EuclideanSpace ℝ (Fin m)) :
    adpKernel k s s' =
      ∑ i : Fin (m + 1), (augControl s.2).ofLp i * k i s.1 s'.1 * (augControl s'.2).ofLp i :=
  rfl

/-- Expanded evaluation of `adpKernel`. -/
@[simp, grind =]
lemma adpKernel_apply {X : Type*} {m : ℕ} (k : Fin (m + 1) → X → X → ℝ)
    (x x' : X) (u u' : EuclideanSpace ℝ (Fin m)) :
    adpKernel k (x, u) (x', u') =
      (∑ i : Fin m, u.ofLp i * k (Fin.castSucc i) x x' * u'.ofLp i) +
        k (Fin.last m) x x' := by
  simp only [adpKernel_def, Fin.sum_univ_castSucc, augControl_castSucc, augControl_last, mul_one,
    one_mul]

/-- Diagonal state-kernel matrix `D(x, x')` in the Affine Dense (AD) compound kernel. -/
def adDiagMatrix {V : Type*} [Sub V] {m : ℕ} (κ : Fin (m + 1) → V → ℝ) (x x' : V) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.diagonal fun i : Fin (m + 1) ↦ κ i (x - x')

/-- Off-diagonal cross-kernel matrix `A(x, x')` in the Affine Dense (AD) compound kernel. -/
def adOffDiagMatrix {V : Type*} {m : ℕ} (κ : Fin (m + 1) → V → ℝ) (x x' : V) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j : Fin (m + 1) ↦ if i = j then 0 else κ i x * κ j x'

/-- Combined `(m + 1) × (m + 1)` state-kernel matrix `D(x, x') + A(x, x')` of the AD kernel. -/
def adKernelMatrix {V : Type*} [Sub V] {m : ℕ} (κ : Fin (m + 1) → V → ℝ) (x x' : V) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  adDiagMatrix κ x x' + adOffDiagMatrix κ x x'

/-- Entrywise evaluation of `adKernelMatrix κ x x'`. -/
@[simp, grind =]
lemma adKernelMatrix_apply {V : Type*} [Sub V] {m : ℕ} (κ : Fin (m + 1) → V → ℝ)
    (x x' : V) (i j : Fin (m + 1)) :
    adKernelMatrix κ x x' i j =
      (if i = j then κ i (x - x') else 0) + (if i = j then 0 else κ i x * κ j x') :=
  rfl

/-- Diagonal entry `adKernelMatrix κ x x' i i = κ i (x - x')`. -/
lemma adKernelMatrix_apply_diag {V : Type*} [Sub V] {m : ℕ} (κ : Fin (m + 1) → V → ℝ)
    (x x' : V) (i : Fin (m + 1)) :
    adKernelMatrix κ x x' i i = κ i (x - x') := by
  simp

/-- Off-diagonal entry `adKernelMatrix κ x x' i j = κ i x * κ j x'` for `i ≠ j`. -/
lemma adKernelMatrix_apply_offDiag {V : Type*} [Sub V] {m : ℕ} (κ : Fin (m + 1) → V → ℝ)
    (x x' : V) {i j : Fin (m + 1)} (hij : i ≠ j) :
    adKernelMatrix κ x x' i j = κ i x * κ j x' := by
  simp [hij]

/-- Entrywise decomposition of `adKernelMatrix κ x x'` into centered diagonal remainder plus
rank-one product `κ i x * κ j x'`. -/
lemma adKernelMatrix_apply_eq_centered_add {V : Type*} [Sub V] {m : ℕ}
    (κ : Fin (m + 1) → V → ℝ) (x x' : V) (i j : Fin (m + 1)) :
    adKernelMatrix κ x x' i j =
      (if i = j then κ i (x - x') - κ i x * κ i x' else 0) + κ i x * κ j x' := by
  by_cases hij : i = j
  · subst hij
    simp [adKernelMatrix_apply]
  · simp [adKernelMatrix_apply, hij]

/-- Affine Dense (AD) compound kernel `[uᵀ, 1] (D(x, x') + A(x, x')) [u'ᵀ, 1]ᵀ`. -/
def adKernel {V : Type*} [Sub V] {m : ℕ} (κ : Fin (m + 1) → V → ℝ)
    (s s' : V × EuclideanSpace ℝ (Fin m)) : ℝ :=
  dotProduct (augControl s.2).ofLp ((adKernelMatrix κ s.1 s'.1) *ᵥ (augControl s'.2).ofLp)

/-- Unfolding equation for `adKernel`. -/
lemma adKernel_def {V : Type*} [Sub V] {m : ℕ} (κ : Fin (m + 1) → V → ℝ)
    (s s' : V × EuclideanSpace ℝ (Fin m)) :
    adKernel κ s s' =
      dotProduct (augControl s.2).ofLp ((adKernelMatrix κ s.1 s'.1) *ᵥ (augControl s'.2).ofLp) :=
  rfl

/-- Bilinear sum expansion of `adKernel`. -/
@[simp, grind =]
lemma adKernel_apply {V : Type*} [Sub V] {m : ℕ} (κ : Fin (m + 1) → V → ℝ)
    (x x' : V) (u u' : EuclideanSpace ℝ (Fin m)) :
    adKernel κ (x, u) (x', u') =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (augControl u).ofLp i * adKernelMatrix κ x x' i j * (augControl u').ofLp j := by
  simp only [adKernel_def, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-! ### 3. Gaussian Process and Random-Feature Posterior Estimators -/

/-- Sample Gram matrix `[k (s i) (s j)]` in `Matrix (Fin N) (Fin N) ℝ`, reusing
`ProbabilityTheory.kernelSampleGram`. -/
abbrev kernelGramMatrix {S : Type*} {N : ℕ} (k : S → S → ℝ) (s : Fin N → S) :
    Matrix (Fin N) (Fin N) ℝ :=
  ProbabilityTheory.kernelSampleGram k s

/-- Unfolding equation for `kernelGramMatrix`. -/
lemma kernelGramMatrix_def {S : Type*} {N : ℕ} (k : S → S → ℝ) (s : Fin N → S) :
    kernelGramMatrix k s = Matrix.of fun i j ↦ k (s i) (s j) :=
  rfl

/-- Entrywise evaluation of `kernelGramMatrix`. -/
lemma kernelGramMatrix_apply {S : Type*} {N : ℕ} (k : S → S → ℝ) (s : Fin N → S)
    (i j : Fin N) :
    kernelGramMatrix k s i j = k (s i) (s j) :=
  rfl

/-- Kernel evaluation vector `[k (s i) sTest]` in `Fin N → ℝ`, reusing
`ProbabilityTheory.kernelCrossVec`. -/
abbrev kernelEvalVec {S : Type*} {N : ℕ} (k : S → S → ℝ) (s : Fin N → S) (sTest : S) :
    Fin N → ℝ :=
  ProbabilityTheory.kernelCrossVec k s sTest

/-- Unfolding equation for `kernelEvalVec`. -/
lemma kernelEvalVec_def {S : Type*} {N : ℕ} (k : S → S → ℝ) (s : Fin N → S) (sTest : S) :
    kernelEvalVec k s sTest = fun i ↦ k (s i) sTest :=
  rfl

/-- Entrywise evaluation of `kernelEvalVec`. -/
lemma kernelEvalVec_apply {S : Type*} {N : ℕ} (k : S → S → ℝ) (s : Fin N → S)
    (sTest : S) (i : Fin N) :
    kernelEvalVec k s sTest i = k (s i) sTest :=
  rfl

/-- Feature design matrix `Φ` with rows `φ (s i)` in `Matrix (Fin N) (Fin D) ℝ`. -/
def featureDesignMatrix {S : Type*} {N D : ℕ} (φ : S → EuclideanSpace ℝ (Fin D))
    (s : Fin N → S) : Matrix (Fin N) (Fin D) ℝ :=
  Matrix.of fun i r ↦ (φ (s i)).ofLp r

/-- Unfolding equation for `featureDesignMatrix`. -/
lemma featureDesignMatrix_def {S : Type*} {N D : ℕ} (φ : S → EuclideanSpace ℝ (Fin D))
    (s : Fin N → S) :
    featureDesignMatrix φ s = Matrix.of fun i r ↦ (φ (s i)).ofLp r :=
  rfl

/-- Entrywise evaluation of `featureDesignMatrix`. -/
@[simp, grind =]
lemma featureDesignMatrix_apply {S : Type*} {N D : ℕ} (φ : S → EuclideanSpace ℝ (Fin D))
    (s : Fin N → S) (i : Fin N) (r : Fin D) :
    featureDesignMatrix φ s i r = (φ (s i)).ofLp r :=
  rfl

/-- Gaussian process posterior mean `zᵀ (K + reg • I)⁻¹ k(sTest)`. -/
noncomputable def gpPosteriorMean {S : Type*} {N : ℕ} (k : S → S → ℝ) (s : Fin N → S)
    (z : Fin N → ℝ) (reg : ℝ) (sTest : S) : ℝ :=
  dotProduct z
    ((kernelGramMatrix k s + reg • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ kernelEvalVec k s sTest)

/-- Unfolding equation for `gpPosteriorMean`. -/
lemma gpPosteriorMean_def {S : Type*} {N : ℕ} (k : S → S → ℝ) (s : Fin N → S)
    (z : Fin N → ℝ) (reg : ℝ) (sTest : S) :
    gpPosteriorMean k s z reg sTest = dotProduct z
      ((kernelGramMatrix k s + reg • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ
        kernelEvalVec k s sTest) :=
  rfl

/-- Gaussian process posterior variance `k(sTest, sTest) - k(sTest)ᵀ (K + reg • I)⁻¹ k(sTest)`,
reusing `ProbabilityTheory.kernelRidgeVar`. -/
noncomputable abbrev gpPosteriorVar {S : Type*} {N : ℕ} (k : S → S → ℝ) (s : Fin N → S)
    (reg : ℝ) (sTest : S) : ℝ :=
  ProbabilityTheory.kernelRidgeVar k reg s sTest

/-- Unfolding equation for `gpPosteriorVar`. -/
lemma gpPosteriorVar_def {S : Type*} {N : ℕ} (k : S → S → ℝ) (s : Fin N → S)
    (reg : ℝ) (sTest : S) :
    gpPosteriorVar k s reg sTest = k sTest sTest - dotProduct (kernelEvalVec k s sTest)
      ((kernelGramMatrix k s + reg • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ
        kernelEvalVec k s sTest) :=
  rfl

/-- Gaussian process posterior standard deviation `√(gpPosteriorVar k s reg sTest)`, reusing
`ProbabilityTheory.kernelRidgeStd`. -/
noncomputable abbrev gpPosteriorStd {S : Type*} {N : ℕ} (k : S → S → ℝ) (s : Fin N → S)
    (reg : ℝ) (sTest : S) : ℝ :=
  ProbabilityTheory.kernelRidgeStd k reg s sTest

/-- Unfolding equation for `gpPosteriorStd`. -/
lemma gpPosteriorStd_def {S : Type*} {N : ℕ} (k : S → S → ℝ) (s : Fin N → S)
    (reg : ℝ) (sTest : S) :
    gpPosteriorStd k s reg sTest = Real.sqrt (gpPosteriorVar k s reg sTest) :=
  rfl

/-- Random-feature Bayesian linear regression posterior mean
`φ(sTest)ᵀ (Φᵀ Φ + reg • I)⁻¹ Φᵀ z`. -/
noncomputable def rfPosteriorMean {S : Type*} {N D : ℕ} (φ : S → EuclideanSpace ℝ (Fin D))
    (s : Fin N → S) (z : Fin N → ℝ) (reg : ℝ) (sTest : S) : ℝ :=
  let Φ := featureDesignMatrix φ s
  dotProduct (φ sTest).ofLp ((Φᵀ * Φ + reg • (1 : Matrix (Fin D) (Fin D) ℝ))⁻¹ *ᵥ (Φᵀ *ᵥ z))

/-- Unfolding equation for `rfPosteriorMean`. -/
lemma rfPosteriorMean_def {S : Type*} {N D : ℕ} (φ : S → EuclideanSpace ℝ (Fin D))
    (s : Fin N → S) (z : Fin N → ℝ) (reg : ℝ) (sTest : S) :
    rfPosteriorMean φ s z reg sTest =
      let Φ := featureDesignMatrix φ s
      dotProduct (φ sTest).ofLp
        ((Φᵀ * Φ + reg • (1 : Matrix (Fin D) (Fin D) ℝ))⁻¹ *ᵥ (Φᵀ *ᵥ z)) :=
  rfl

/-- Random-feature Bayesian linear regression posterior variance
`reg * φ(sTest)ᵀ (Φᵀ Φ + reg • I)⁻¹ φ(sTest)`. -/
noncomputable def rfPosteriorVar {S : Type*} {N D : ℕ} (φ : S → EuclideanSpace ℝ (Fin D))
    (s : Fin N → S) (reg : ℝ) (sTest : S) : ℝ :=
  let Φ := featureDesignMatrix φ s
  reg * dotProduct (φ sTest).ofLp
    ((Φᵀ * Φ + reg • (1 : Matrix (Fin D) (Fin D) ℝ))⁻¹ *ᵥ (φ sTest).ofLp)

/-- Unfolding equation for `rfPosteriorVar`. -/
lemma rfPosteriorVar_def {S : Type*} {N D : ℕ} (φ : S → EuclideanSpace ℝ (Fin D))
    (s : Fin N → S) (reg : ℝ) (sTest : S) :
    rfPosteriorVar φ s reg sTest =
      let Φ := featureDesignMatrix φ s
      reg * dotProduct (φ sTest).ofLp
        ((Φᵀ * Φ + reg • (1 : Matrix (Fin D) (Fin D) ℝ))⁻¹ *ᵥ (φ sTest).ofLp) :=
  rfl

/-- Random-feature posterior standard deviation `√(rfPosteriorVar φ s reg sTest)`. -/
noncomputable def rfPosteriorStd {S : Type*} {N D : ℕ} (φ : S → EuclideanSpace ℝ (Fin D))
    (s : Fin N → S) (reg : ℝ) (sTest : S) : ℝ :=
  Real.sqrt (rfPosteriorVar φ s reg sTest)

/-- Unfolding equation for `rfPosteriorStd`. -/
lemma rfPosteriorStd_def {S : Type*} {N D : ℕ} (φ : S → EuclideanSpace ℝ (Fin D))
    (s : Fin N → S) (reg : ℝ) (sTest : S) :
    rfPosteriorStd φ s reg sTest = Real.sqrt (rfPosteriorVar φ s reg sTest) :=
  rfl

/-! ### 4. Certificate Function Control Optimization Problems -/

/-- Objective function `‖u‖ ^ 2 + c₁ * ‖u - u_d‖ ^ 2` of the certainty-equivalent CCF-QP. -/
noncomputable def ccfQpObjective {m : ℕ} (c₁ : ℝ) (u_d u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖u‖ ^ 2 + c₁ * ‖u - u_d‖ ^ 2

/-- Unfolding equation for `ccfQpObjective`. -/
lemma ccfQpObjective_def {m : ℕ} (c₁ : ℝ) (u_d u : EuclideanSpace ℝ (Fin m)) :
    ccfQpObjective c₁ u_d u = ‖u‖ ^ 2 + c₁ * ‖u - u_d‖ ^ 2 :=
  rfl

/-- Feasible control set `{u | lieDeriv C dyn x u + α (C x) ≤ 0}` of the exact CCF-QP at `x`. -/
def ccfQpFeasible {n m : ℕ} (C : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ)
    (dyn : ControlAffineDynamics n m) (x : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {u | lieDeriv C dyn x u + α (C x) ≤ 0}

/-- Membership characterization for `ccfQpFeasible`. -/
@[simp, grind =]
lemma mem_ccfQpFeasible_iff {n m : ℕ} (C : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ)
    (dyn : ControlAffineDynamics n m) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) :
    u ∈ ccfQpFeasible C α dyn x ↔ lieDeriv C dyn x u + α (C x) ≤ 0 :=
  Iff.rfl

/-- Feasible control set `{u | hHat u + αCx ≤ 0}` of the certainty-equivalent data-driven
CCF-QP replacing the true Lie derivative by a control-affine surrogate `hHat`. -/
def ceCcfQpFeasible {m : ℕ} (hHat : EuclideanSpace ℝ (Fin m) → ℝ) (αCx : ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {u | hHat u + αCx ≤ 0}

/-- Membership characterization for `ceCcfQpFeasible`. -/
@[simp, grind =]
lemma mem_ceCcfQpFeasible_iff {m : ℕ} (hHat : EuclideanSpace ℝ (Fin m) → ℝ) (αCx : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    u ∈ ceCcfQpFeasible hHat αCx ↔ hHat u + αCx ≤ 0 :=
  Iff.rfl

/-- Feasible control set `{u | lieDeriv C nomDyn x u + hHat x u + α (C x) ≤ 0}` of the
residual certainty-equivalent CCF-QP combining nominal dynamics `nomDyn` with a learned residual
model `hHat`. -/
def residualCeCcfQpFeasible {n m : ℕ} (C : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ)
    (nomDyn : ControlAffineDynamics n m)
    (hHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin m)) :=
  {u | lieDeriv C nomDyn x u + hHat x u + α (C x) ≤ 0}

/-- Membership characterization for `residualCeCcfQpFeasible`. -/
@[simp, grind =]
lemma mem_residualCeCcfQpFeasible_iff {n m : ℕ} (C : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ)
    (nomDyn : ControlAffineDynamics n m)
    (hHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    u ∈ residualCeCcfQpFeasible C α nomDyn hHat x ↔
      lieDeriv C nomDyn x u + hHat x u + α (C x) ≤ 0 :=
  Iff.rfl

/-- Feasible control set `{u | μ u + β * σ u + αCx ≤ 0}` of the robust BLR-CCF-SOCP. -/
def blrCcfSocpFeasible {m : ℕ} (μ σ : EuclideanSpace ℝ (Fin m) → ℝ) (β αCx : ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {u | μ u + β * σ u + αCx ≤ 0}

/-- Membership characterization for `blrCcfSocpFeasible`. -/
@[simp, grind =]
lemma mem_blrCcfSocpFeasible_iff {m : ℕ} (μ σ : EuclideanSpace ℝ (Fin m) → ℝ) (β αCx : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    u ∈ blrCcfSocpFeasible μ σ β αCx ↔ μ u + β * σ u + αCx ≤ 0 :=
  Iff.rfl

/-- Feasible control set
`{u | μHat u + β * σHat u + ε * (ν * ‖u‖ + ι * ‖u‖ ^ 2 + Δ) + αCx ≤ 0}` of the robust
RF-CCF-SOCP. -/
def rfCcfSocpFeasible {m : ℕ} (μHat σHat : EuclideanSpace ℝ (Fin m) → ℝ)
    (β ε ν ι Δ αCx : ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {u | μHat u + β * σHat u + ε * (ν * ‖u‖ + ι * ‖u‖ ^ 2 + Δ) + αCx ≤ 0}

/-- Membership characterization for `rfCcfSocpFeasible`. -/
@[simp, grind =]
lemma mem_rfCcfSocpFeasible_iff {m : ℕ} (μHat σHat : EuclideanSpace ℝ (Fin m) → ℝ)
    (β ε ν ι Δ αCx : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    u ∈ rfCcfSocpFeasible μHat σHat β ε ν ι Δ αCx ↔
      μHat u + β * σHat u + ε * (ν * ‖u‖ + ι * ‖u‖ ^ 2 + Δ) + αCx ≤ 0 :=
  Iff.rfl

/-! ### 5. Two-Link Double Inverted Pendulum Manipulator and Quadratic CLF -/

/-- Physical parameters `(m₁, m₂, l₁, l₂, g)` of a fully-actuated planar two-link pendulum. -/
@[ext]
structure DoublePendulum where
  /-- Point mass of the first link. -/
  m₁ : ℝ
  /-- Point mass of the second link. -/
  m₂ : ℝ
  /-- Length of the first link. -/
  l₁ : ℝ
  /-- Length of the second link. -/
  l₂ : ℝ
  /-- Gravitational acceleration. -/
  g : ℝ
  /-- Positivity of the first link mass. -/
  hm₁ : 0 < m₁
  /-- Positivity of the second link mass. -/
  hm₂ : 0 < m₂
  /-- Positivity of the first link length. -/
  hl₁ : 0 < l₁
  /-- Positivity of the second link length. -/
  hl₂ : 0 < l₂
  /-- Positivity of gravitational acceleration. -/
  hg : 0 < g

/-- True physical parameters `m₁ = m₂ = l₁ = l₂ = 1` of the double pendulum benchmark. -/
noncomputable def trueDoublePendulum : DoublePendulum where
  m₁ := 1
  m₂ := 1
  l₁ := 1
  l₂ := 1
  g := 981 / 100
  hm₁ := by norm_num
  hm₂ := by norm_num
  hl₁ := by norm_num
  hl₂ := by norm_num
  hg := by norm_num

/-- Nominal model parameters `m₁ = m₂ = l₁ = l₂ = 0.6` of the double pendulum benchmark. -/
noncomputable def nominalDoublePendulum : DoublePendulum where
  m₁ := 3 / 5
  m₂ := 3 / 5
  l₁ := 3 / 5
  l₂ := 3 / 5
  g := 981 / 100
  hm₁ := by norm_num
  hm₂ := by norm_num
  hl₁ := by norm_num
  hl₂ := by norm_num
  hg := by norm_num

/-- Total kinetic energy `T(q, q̇)` of the planar two-link inverted pendulum. -/
noncomputable def dipKineticEnergy (p : DoublePendulum) (θ₂ dθ₁ dθ₂ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((p.m₁ + p.m₂) * p.l₁ ^ 2 + 2 * p.m₂ * p.l₁ * p.l₂ * Real.cos θ₂ +
      p.m₂ * p.l₂ ^ 2) * dθ₁ ^ 2 +
    (p.m₂ * p.l₁ * p.l₂ * Real.cos θ₂ + p.m₂ * p.l₂ ^ 2) * dθ₁ * dθ₂ +
    (1 / 2 : ℝ) * p.m₂ * p.l₂ ^ 2 * dθ₂ ^ 2

/-- Unfolding equation for `dipKineticEnergy`. -/
lemma dipKineticEnergy_def (p : DoublePendulum) (θ₂ dθ₁ dθ₂ : ℝ) :
    dipKineticEnergy p θ₂ dθ₁ dθ₂ =
      (1 / 2 : ℝ) * ((p.m₁ + p.m₂) * p.l₁ ^ 2 + 2 * p.m₂ * p.l₁ * p.l₂ * Real.cos θ₂ +
          p.m₂ * p.l₂ ^ 2) * dθ₁ ^ 2 +
        (p.m₂ * p.l₁ * p.l₂ * Real.cos θ₂ + p.m₂ * p.l₂ ^ 2) * dθ₁ * dθ₂ +
        (1 / 2 : ℝ) * p.m₂ * p.l₂ ^ 2 * dθ₂ ^ 2 :=
  rfl

/-- Gravitational potential energy `U(q)` of the planar two-link inverted pendulum. -/
noncomputable def dipPotentialEnergy (p : DoublePendulum) (θ₁ θ₂ : ℝ) : ℝ :=
  (p.m₁ + p.m₂) * p.g * p.l₁ * Real.cos θ₁ + p.m₂ * p.g * p.l₂ * Real.cos (θ₁ + θ₂)

/-- Unfolding equation for `dipPotentialEnergy`. -/
lemma dipPotentialEnergy_def (p : DoublePendulum) (θ₁ θ₂ : ℝ) :
    dipPotentialEnergy p θ₁ θ₂ =
      (p.m₁ + p.m₂) * p.g * p.l₁ * Real.cos θ₁ + p.m₂ * p.g * p.l₂ * Real.cos (θ₁ + θ₂) :=
  rfl

/-- Lagrangian `L(q, q̇) = T(q, q̇) - U(q)` of the planar two-link inverted pendulum. -/
noncomputable def dipLagrangian (p : DoublePendulum) (θ₁ θ₂ dθ₁ dθ₂ : ℝ) : ℝ :=
  dipKineticEnergy p θ₂ dθ₁ dθ₂ - dipPotentialEnergy p θ₁ θ₂

/-- Unfolding equation for `dipLagrangian`. -/
lemma dipLagrangian_def (p : DoublePendulum) (θ₁ θ₂ dθ₁ dθ₂ : ℝ) :
    dipLagrangian p θ₁ θ₂ dθ₁ dθ₂ =
      dipKineticEnergy p θ₂ dθ₁ dθ₂ - dipPotentialEnergy p θ₁ θ₂ :=
  rfl

/-- Symmetric `2 × 2` manipulator inertia matrix `M(q)` for joint angles `q = (θ₁, θ₂)`. -/
noncomputable def dipInertiaMatrix (p : DoublePendulum) (θ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then (p.m₁ + p.m₂) * p.l₁ ^ 2 + 2 * p.m₂ * p.l₁ * p.l₂ * Real.cos θ₂ +
        p.m₂ * p.l₂ ^ 2
      else p.m₂ * p.l₁ * p.l₂ * Real.cos θ₂ + p.m₂ * p.l₂ ^ 2
    else
      if j = 0 then p.m₂ * p.l₁ * p.l₂ * Real.cos θ₂ + p.m₂ * p.l₂ ^ 2
      else p.m₂ * p.l₂ ^ 2

/-- Entrywise evaluation of `dipInertiaMatrix`. -/
@[simp, grind =]
lemma dipInertiaMatrix_apply (p : DoublePendulum) (θ₂ : ℝ) (i j : Fin 2) :
    dipInertiaMatrix p θ₂ i j =
      if i = 0 then
        if j = 0 then (p.m₁ + p.m₂) * p.l₁ ^ 2 + 2 * p.m₂ * p.l₁ * p.l₂ * Real.cos θ₂ +
          p.m₂ * p.l₂ ^ 2
        else p.m₂ * p.l₁ * p.l₂ * Real.cos θ₂ + p.m₂ * p.l₂ ^ 2
      else
        if j = 0 then p.m₂ * p.l₁ * p.l₂ * Real.cos θ₂ + p.m₂ * p.l₂ ^ 2
        else p.m₂ * p.l₂ ^ 2 :=
  rfl

/-- Coriolis and centripetal `2 × 2` matrix `C(q, q̇)` of the two-link pendulum. -/
noncomputable def dipCoriolisMatrix (p : DoublePendulum) (θ₂ dθ₁ dθ₂ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then -2 * p.m₂ * p.l₁ * p.l₂ * Real.sin θ₂ * dθ₂
      else -p.m₂ * p.l₁ * p.l₂ * Real.sin θ₂ * dθ₂
    else
      if j = 0 then p.m₂ * p.l₁ * p.l₂ * Real.sin θ₂ * dθ₁
      else 0

/-- Entrywise evaluation of `dipCoriolisMatrix`. -/
@[simp, grind =]
lemma dipCoriolisMatrix_apply (p : DoublePendulum) (θ₂ dθ₁ dθ₂ : ℝ) (i j : Fin 2) :
    dipCoriolisMatrix p θ₂ dθ₁ dθ₂ i j =
      if i = 0 then
        if j = 0 then -2 * p.m₂ * p.l₁ * p.l₂ * Real.sin θ₂ * dθ₂
        else -p.m₂ * p.l₁ * p.l₂ * Real.sin θ₂ * dθ₂
      else
        if j = 0 then p.m₂ * p.l₁ * p.l₂ * Real.sin θ₂ * dθ₁
        else 0 :=
  rfl

/-- Gravitational torque vector `τ_g(q)` of the two-link pendulum measured from upright. -/
noncomputable def dipGravityVec (p : DoublePendulum) (θ₁ θ₂ : ℝ) : Fin 2 → ℝ :=
  fun i ↦
    if i = 0 then (p.m₁ + p.m₂) * p.g * p.l₁ * Real.sin θ₁ +
      p.m₂ * p.g * p.l₂ * Real.sin (θ₁ + θ₂)
    else p.m₂ * p.g * p.l₂ * Real.sin (θ₁ + θ₂)

/-- Coordinate evaluation of `dipGravityVec`. -/
@[simp, grind =]
lemma dipGravityVec_apply (p : DoublePendulum) (θ₁ θ₂ : ℝ) (i : Fin 2) :
    dipGravityVec p θ₁ θ₂ i =
      if i = 0 then (p.m₁ + p.m₂) * p.g * p.l₁ * Real.sin θ₁ +
        p.m₂ * p.g * p.l₂ * Real.sin (θ₁ + θ₂)
      else p.m₂ * p.g * p.l₂ * Real.sin (θ₁ + θ₂) :=
  rfl

/-- Repaired full-actuation input matrix `B = I₂` matching independent joint torques `(τ₁, τ₂)`. -/
def dipInputMatrix : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Identity equation `dipInputMatrix = 1`. -/
@[simp]
lemma dipInputMatrix_eq_one : dipInputMatrix = 1 :=
  rfl

/-- Paper's `2 × 1` column vector `[1, 1]ᵀ` written in place of `I₂` in the manipulator equation. -/
def dipPaperInputVec : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1

/-- Entrywise evaluation of `dipPaperInputVec`. -/
@[simp, grind =]
lemma dipPaperInputVec_apply (i : Fin 2) (j : Fin 1) : dipPaperInputVec i j = 1 :=
  rfl

/-- Quadratic control Lyapunov function matrix `P` on `ℝ⁴` from the double pendulum study. -/
noncomputable def dipClfMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then if j = 0 then 12 else if j = 2 then 79 / 25 else 0
    else if i = 1 then if j = 1 then 12 else if j = 3 then 79 / 25 else 0
    else if i = 2 then if j = 0 then 79 / 25 else if j = 2 then 101 / 25 else 0
    else if j = 1 then 79 / 25 else if j = 3 then 101 / 25 else 0

/-- Entrywise evaluation of `dipClfMatrix`. -/
@[simp, grind =]
lemma dipClfMatrix_apply (i j : Fin 4) :
    dipClfMatrix i j =
      if i = 0 then if j = 0 then 12 else if j = 2 then 79 / 25 else 0
      else if i = 1 then if j = 1 then 12 else if j = 3 then 79 / 25 else 0
      else if i = 2 then if j = 0 then 79 / 25 else if j = 2 then 101 / 25 else 0
      else if j = 1 then 79 / 25 else if j = 3 then 101 / 25 else 0 :=
  rfl

/-- Explicit quadratic control Lyapunov function `C(x) = xᵀ P x` on `EuclideanSpace ℝ (Fin 4)`
for the double pendulum study. -/
noncomputable def dipQuadClf (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  dotProduct x.ofLp (dipClfMatrix *ᵥ x.ofLp)

/-- Unfolding equation for `dipQuadClf`. -/
lemma dipQuadClf_def (x : EuclideanSpace ℝ (Fin 4)) :
    dipQuadClf x = dotProduct x.ofLp (dipClfMatrix *ᵥ x.ofLp) :=
  rfl

end Papers.arxiv_2406_06514
