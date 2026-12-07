module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuka Hashimoto, Masahiro Ikeda, Hachem
   Kadri, "$C^*$-Algebraic Machine Learning: Moving in a New Direction", arXiv:2402.02637 (v2),
   https://arxiv.org/abs/2402.02637. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Order.Basic

/-!
# Optimization and Convexity of Averaged $C^*$-Algebra Networks

This module formalizes the optimization framework for $C^*$-algebra neural networks over
commutative $C^*$-algebras $C(\mathcal{Z}, \mathbb{R})$, under standard Lean axioms:

1. **Surjective coordinate parameterization**: Given layer widths $d_0, \ldots, d_L$ and a
   parameter index set of cardinality $N = \sum_{j=1}^L d_j(d_{j-1} + 1)$, surjective
   continuous maps $\alpha_{i,k}^j : \mathcal{W} \to \Omega$ induce continuous weight matrices
   and bias vectors in $C(\mathcal{W}^N, \mathbb{R})$ whose pointwise evaluations realize every
   scalar-valued feedforward network with parameters in $\Omega$.
2. **Function class equivalence**: The set $\mathcal{F}_{\mathcal{Z}}$ of pointwise realizations
   of the $C^*$-algebra network coincides with the standard scalar-valued neural network class
   $\hat{\mathcal{F}}$ with parameters in $\Omega$.
3. **Convexity of averaged $C^*$-algebra networks**: Integrating $z \mapsto f_z(\hat{x})$ against
   a probability measure $P \in \mathcal{P}(\mathcal{Z})$ yields an operator $A_P$ that is affine
   in $P$; consequently, $P \mapsto \mathcal{L}(A_P f(\hat{x}), y)$ is convex whenever
   $\mathcal{L}(\cdot, y)$ is convex.
4. **Dirac specialization and non-convexity**: Choosing $P = \delta_z$ recovers the single network
   $f_z$, while the set of Dirac realizations $\{A_{\delta_z} f \mid z \in \mathcal{Z}\}$ is in
   general non-convex.
5. **Weight-tying interpolation**: Partitioning coordinates into $K \in \{0, \ldots, N\}$ tied
   groups interpolates between fixed scalar weights ($K = 0$, singleton latent space) and full
   distributional convexification ($K = N$).
-/

public section

namespace Papers.arxiv_2402_02637

open scoped BigOperators ContinuousMap ENNReal MeasureTheory

/-! ### Parameter Index Set and Coordinate Parameterization -/

/-- Parameter index type for an `L`-layer feedforward network with layer widths `d 0, ..., d L`,
comprising weight indices `(j, i, k)` and bias indices `(j, i)`. -/
abbrev NetParamIndex (d : ℕ → ℕ) (L : ℕ) : Type :=
  (Σ j : Fin L, Fin (d (j.1 + 1)) × Fin (d j.1)) ⊕ (Σ j : Fin L, Fin (d (j.1 + 1)))

/-- The total number of weight and bias parameters in an `L`-layer network with layer widths
`d 0, ..., d L` equals `∑ j : Fin L, d (j.1 + 1) * (d j.1 + 1)`. -/
theorem card_netParamIndex (d : ℕ → ℕ) (L : ℕ) :
    Fintype.card (NetParamIndex d L) = ∑ j : Fin L, d (j.1 + 1) * (d j.1 + 1) := by
  simp only [NetParamIndex, Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod,
    Fintype.card_fin]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Continuous weight matrix at layer `j` with entries in `C(NetParamIndex d L → W, ℝ)`, defined
on each coordinate by `w^j_{i,k}(z) = α (Sum.inl ⟨j, i, k⟩) (z (Sum.inl ⟨j, i, k⟩))`. -/
@[expose]
def coordWeight {d : ℕ → ℕ} {L : ℕ} {W : Type*} [TopologicalSpace W]
    (α : NetParamIndex d L → C(W, ℝ)) (j : Fin L) :
    Matrix (Fin (d (j.1 + 1))) (Fin (d j.1)) C(NetParamIndex d L → W, ℝ) :=
  fun i k ↦ (α (Sum.inl ⟨j, i, k⟩)).comp ⟨fun z ↦ z (Sum.inl ⟨j, i, k⟩), continuous_apply _⟩

@[simp]
theorem coordWeight_apply {d : ℕ → ℕ} {L : ℕ} {W : Type*} [TopologicalSpace W]
    (α : NetParamIndex d L → C(W, ℝ)) (j : Fin L) (i : Fin (d (j.1 + 1))) (k : Fin (d j.1))
    (z : NetParamIndex d L → W) :
    coordWeight α j i k z = α (Sum.inl ⟨j, i, k⟩) (z (Sum.inl ⟨j, i, k⟩)) :=
  rfl

/-- Continuous bias vector at layer `j` with entries in `C(NetParamIndex d L → W, ℝ)`, defined
on each coordinate by `b^j_i(z) = α (Sum.inr ⟨j, i⟩) (z (Sum.inr ⟨j, i⟩))`. -/
@[expose]
def coordBias {d : ℕ → ℕ} {L : ℕ} {W : Type*} [TopologicalSpace W]
    (α : NetParamIndex d L → C(W, ℝ)) (j : Fin L) :
    Fin (d (j.1 + 1)) → C(NetParamIndex d L → W, ℝ) :=
  fun i ↦ (α (Sum.inr ⟨j, i⟩)).comp ⟨fun z ↦ z (Sum.inr ⟨j, i⟩), continuous_apply _⟩

@[simp]
theorem coordBias_apply {d : ℕ → ℕ} {L : ℕ} {W : Type*} [TopologicalSpace W]
    (α : NetParamIndex d L → C(W, ℝ)) (j : Fin L) (i : Fin (d (j.1 + 1)))
    (z : NetParamIndex d L → W) :
    coordBias α j i z = α (Sum.inr ⟨j, i⟩) (z (Sum.inr ⟨j, i⟩)) :=
  rfl

/-- Forward evaluation of a standard real-valued `L`-layer feedforward neural network with layer
widths `d`, weight matrices `Wmat`, bias vectors `bias`, and layer activations `σHat`. -/
@[expose]
def evalFeedforwardNet (d : ℕ → ℕ) : (L : ℕ) →
    (∀ j : Fin L, Matrix (Fin (d (j.1 + 1))) (Fin (d j.1)) ℝ) →
    (∀ j : Fin L, Fin (d (j.1 + 1)) → ℝ) →
    (∀ j : Fin L, (Fin (d (j.1 + 1)) → ℝ) → (Fin (d (j.1 + 1)) → ℝ)) →
    (Fin (d 0) → ℝ) → (Fin (d L) → ℝ)
  | 0, _, _, _, x => x
  | L + 1, Wmat, bias, σHat, x =>
    let prev := evalFeedforwardNet d L
      (fun j ↦ Wmat j.castSucc) (fun j ↦ bias j.castSucc) (fun j ↦ σHat j.castSucc) x
    σHat (Fin.last L) ((Wmat (Fin.last L)).mulVec prev + bias (Fin.last L))

@[simp]
theorem evalFeedforwardNet_zero (d : ℕ → ℕ)
    (Wmat : ∀ j : Fin 0, Matrix (Fin (d (j.1 + 1))) (Fin (d j.1)) ℝ)
    (bias : ∀ j : Fin 0, Fin (d (j.1 + 1)) → ℝ)
    (σHat : ∀ j : Fin 0, (Fin (d (j.1 + 1)) → ℝ) → (Fin (d (j.1 + 1)) → ℝ))
    (x : Fin (d 0) → ℝ) :
    evalFeedforwardNet d 0 Wmat bias σHat x = x :=
  rfl

@[simp]
theorem evalFeedforwardNet_succ (d : ℕ → ℕ) (L : ℕ)
    (Wmat : ∀ j : Fin (L + 1), Matrix (Fin (d (j.1 + 1))) (Fin (d j.1)) ℝ)
    (bias : ∀ j : Fin (L + 1), Fin (d (j.1 + 1)) → ℝ)
    (σHat : ∀ j : Fin (L + 1), (Fin (d (j.1 + 1)) → ℝ) → (Fin (d (j.1 + 1)) → ℝ))
    (x : Fin (d 0) → ℝ) :
    evalFeedforwardNet d (L + 1) Wmat bias σHat x =
      σHat (Fin.last L)
        ((Wmat (Fin.last L)).mulVec
          (evalFeedforwardNet d L
            (fun j ↦ Wmat j.castSucc) (fun j ↦ bias j.castSucc) (fun j ↦ σHat j.castSucc) x) +
          bias (Fin.last L)) :=
  rfl

/-- Evaluation of the `C(Z, ℝ)`-valued feedforward network on `C(Z, ℝ)`-valued inputs via
pointwise layer activations `σ_j(x)(z) = σHat_j(x(z))`. -/
def evalRealCStarNet (d : ℕ → ℕ) {Z : Type*} [TopologicalSpace Z] : (L : ℕ) →
    (∀ j : Fin L, Matrix (Fin (d (j.1 + 1))) (Fin (d j.1)) C(Z, ℝ)) →
    (∀ j : Fin L, Fin (d (j.1 + 1)) → C(Z, ℝ)) →
    (∀ j : Fin L, (Fin (d (j.1 + 1)) → ℝ) → (Fin (d (j.1 + 1)) → ℝ)) →
    (Fin (d 0) → C(Z, ℝ)) → Z → (Fin (d L) → ℝ)
  | 0, _, _, _, x, z =>
    fun i ↦ x i z
  | L + 1, Wmat, bias, σHat, x, z =>
    let prev := evalRealCStarNet d L
      (fun j ↦ Wmat j.castSucc) (fun j ↦ bias j.castSucc) (fun j ↦ σHat j.castSucc) x z
    σHat (Fin.last L)
      ((Matrix.of fun i k ↦ Wmat (Fin.last L) i k z).mulVec prev +
        (fun i ↦ bias (Fin.last L) i z))

/-- Realized scalar-valued network `f_z : (Fin (d 0) → ℝ) → (Fin (d L) → ℝ)` obtained by
evaluating the coordinate weight matrices `coordWeight α` and bias vectors `coordBias α`
at `z : NetParamIndex d L → W`. -/
@[expose]
def realizedNetAt {d : ℕ → ℕ} {L : ℕ} {W : Type*} [TopologicalSpace W]
    (α : NetParamIndex d L → C(W, ℝ))
    (σHat : ∀ j : Fin L, (Fin (d (j.1 + 1)) → ℝ) → (Fin (d (j.1 + 1)) → ℝ))
    (z : NetParamIndex d L → W) : (Fin (d 0) → ℝ) → (Fin (d L) → ℝ) :=
  evalFeedforwardNet d L
    (fun j ↦ Matrix.of fun i k ↦ coordWeight α j i k z)
    (fun j i ↦ coordBias α j i z)
    σHat

/-- Pointwise congruence for `evalRealCStarNet`: if two `C(Z, ℝ)`-valued networks have equal
evaluated weights, biases, and inputs at `z₁` and `z₂`, their outputs at `z₁` and `z₂` coincide. -/
theorem evalRealCStarNet_congr_eval (d : ℕ → ℕ) {Z₁ Z₂ : Type*}
    [TopologicalSpace Z₁] [TopologicalSpace Z₂] :
    ∀ (L : ℕ)
      (W₁ : ∀ j : Fin L, Matrix (Fin (d (j.1 + 1))) (Fin (d j.1)) C(Z₁, ℝ))
      (b₁ : ∀ j : Fin L, Fin (d (j.1 + 1)) → C(Z₁, ℝ))
      (W₂ : ∀ j : Fin L, Matrix (Fin (d (j.1 + 1))) (Fin (d j.1)) C(Z₂, ℝ))
      (b₂ : ∀ j : Fin L, Fin (d (j.1 + 1)) → C(Z₂, ℝ))
      (σHat : ∀ j : Fin L, (Fin (d (j.1 + 1)) → ℝ) → (Fin (d (j.1 + 1)) → ℝ))
      (x₁ : Fin (d 0) → C(Z₁, ℝ)) (x₂ : Fin (d 0) → C(Z₂, ℝ))
      (z₁ : Z₁) (z₂ : Z₂),
      (∀ j i k, W₁ j i k z₁ = W₂ j i k z₂) →
      (∀ j i, b₁ j i z₁ = b₂ j i z₂) →
      (∀ i, x₁ i z₁ = x₂ i z₂) →
      evalRealCStarNet d L W₁ b₁ σHat x₁ z₁ = evalRealCStarNet d L W₂ b₂ σHat x₂ z₂
  | 0, _, _, _, _, _, _, _, _, _, _, _, hx => funext hx
  | L + 1, W₁, b₁, W₂, b₂, σHat, x₁, x₂, z₁, z₂, hW, hb, hx => by
    have ih := evalRealCStarNet_congr_eval d L
      (fun j ↦ W₁ j.castSucc) (fun j ↦ b₁ j.castSucc)
      (fun j ↦ W₂ j.castSucc) (fun j ↦ b₂ j.castSucc)
      (fun j ↦ σHat j.castSucc) x₁ x₂ z₁ z₂
      (fun j i k ↦ hW j.castSucc i k) (fun j i ↦ hb j.castSucc i) hx
    simp only [evalRealCStarNet]
    rw [ih]
    congr 2
    · exact congrArg (fun M ↦ Matrix.mulVec M _) (Matrix.ext fun i k ↦ hW (Fin.last L) i k)
    · exact funext fun i ↦ hb (Fin.last L) i

/-- Evaluating the `C(Z, ℝ)`-valued network on constant inputs `z ↦ xHat` at `z` agrees with
`realizedNetAt α σHat z xHat`. -/
theorem evalRealCStarNet_const_eq_realizedNetAt {d : ℕ → ℕ} {W : Type*} [TopologicalSpace W] :
    ∀ (L : ℕ) (α : NetParamIndex d L → C(W, ℝ))
      (σHat : ∀ j : Fin L, (Fin (d (j.1 + 1)) → ℝ) → (Fin (d (j.1 + 1)) → ℝ))
      (xHat : Fin (d 0) → ℝ) (z : NetParamIndex d L → W),
      evalRealCStarNet d L (coordWeight α) (coordBias α) σHat
        (fun i ↦ ContinuousMap.const _ (xHat i)) z =
        realizedNetAt α σHat z xHat
  | 0, _, _, _, _ => rfl
  | L + 1, α, σHat, xHat, z => by
    let α' : NetParamIndex d L → C(W, ℝ) := fun idx ↦
      match idx with
      | Sum.inl ⟨j, i, k⟩ => α (Sum.inl ⟨j.castSucc, i, k⟩)
      | Sum.inr ⟨j, i⟩ => α (Sum.inr ⟨j.castSucc, i⟩)
    let z' : NetParamIndex d L → W := fun idx ↦
      match idx with
      | Sum.inl ⟨j, i, k⟩ => z (Sum.inl ⟨j.castSucc, i, k⟩)
      | Sum.inr ⟨j, i⟩ => z (Sum.inr ⟨j.castSucc, i⟩)
    have hcongr := evalRealCStarNet_congr_eval d L
      (fun j ↦ coordWeight α j.castSucc) (fun j ↦ coordBias α j.castSucc)
      (coordWeight α') (coordBias α') (fun j ↦ σHat j.castSucc)
      (fun i ↦ ContinuousMap.const _ (xHat i)) (fun i ↦ ContinuousMap.const _ (xHat i))
      z z'
      (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    have ih := evalRealCStarNet_const_eq_realizedNetAt L α' (fun j ↦ σHat j.castSucc) xHat z'
    simp only [evalRealCStarNet, realizedNetAt]
    rw [hcongr, ih]
    rfl

/-- For continuous layer activations, `z ↦ realizedNetAt α σHat z xHat` is continuous on
`NetParamIndex d L → W`. -/
theorem continuous_realizedNetAt {d : ℕ → ℕ} {W : Type*} [TopologicalSpace W] :
    ∀ (L : ℕ) (α : NetParamIndex d L → C(W, ℝ))
      (σHat : ∀ j : Fin L, (Fin (d (j.1 + 1)) → ℝ) → (Fin (d (j.1 + 1)) → ℝ))
      (_hσ : ∀ j, Continuous (σHat j)) (xHat : Fin (d 0) → ℝ),
      Continuous (fun z : NetParamIndex d L → W ↦ realizedNetAt α σHat z xHat)
  | 0, _, _, _, _ => continuous_const
  | L + 1, α, σHat, hσ, xHat => by
    let α' : NetParamIndex d L → C(W, ℝ) := fun idx ↦
      match idx with
      | Sum.inl ⟨j, i, k⟩ => α (Sum.inl ⟨j.castSucc, i, k⟩)
      | Sum.inr ⟨j, i⟩ => α (Sum.inr ⟨j.castSucc, i⟩)
    have hprev : Continuous (fun z : NetParamIndex d L → W ↦
        realizedNetAt α' (fun j ↦ σHat j.castSucc) z xHat) :=
      continuous_realizedNetAt L α' (fun j ↦ σHat j.castSucc) (fun j ↦ hσ j.castSucc) xHat
    let proj : (NetParamIndex d (L + 1) → W) → (NetParamIndex d L → W) := fun z idx ↦
      match idx with
      | Sum.inl ⟨j, i, k⟩ => z (Sum.inl ⟨j.castSucc, i, k⟩)
      | Sum.inr ⟨j, i⟩ => z (Sum.inr ⟨j.castSucc, i⟩)
    have hproj : Continuous proj := by
      refine continuous_pi fun idx ↦ ?_
      cases idx with
      | inl s => exact continuous_apply _
      | inr s => exact continuous_apply _
    have hrec : Continuous (fun z : NetParamIndex d (L + 1) → W ↦
        evalFeedforwardNet d L
          (fun j i k ↦ coordWeight α j.castSucc i k z)
          (fun j i ↦ coordBias α j.castSucc i z)
          (fun j ↦ σHat j.castSucc) xHat) :=
      hprev.comp hproj
    simp only [realizedNetAt]
    refine (hσ (Fin.last L)).comp (Continuous.add ?_ ?_)
    · refine continuous_pi fun i ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      have hterm : ∀ k : Fin (d (Fin.last L).1),
          Continuous (fun z : NetParamIndex d (L + 1) → W ↦
            coordWeight α (Fin.last L) i k z *
              evalFeedforwardNet d L
                (fun j i k ↦ coordWeight α j.castSucc i k z)
                (fun j i ↦ coordBias α j.castSucc i z)
                (fun j ↦ σHat j.castSucc) xHat k) := fun k ↦
        (coordWeight α (Fin.last L) i k).continuous.mul ((continuous_apply k).comp hrec)
      fun_prop
    · refine continuous_pi fun i ↦ (coordBias α (Fin.last L) i).continuous

/-- When `W` is compact and all layer activations `σHat j` are continuous, `z ↦ realizedNetAt
α σHat z xHat` is uniformly bounded on `NetParamIndex d L → W`. -/
theorem bounded_realizedNetAt {d : ℕ → ℕ} {L : ℕ} {W : Type*}
    [TopologicalSpace W] [CompactSpace W]
    (α : NetParamIndex d L → C(W, ℝ))
    (σHat : ∀ j : Fin L, (Fin (d (j.1 + 1)) → ℝ) → (Fin (d (j.1 + 1)) → ℝ))
    (hσ : ∀ j, Continuous (σHat j)) (xHat : Fin (d 0) → ℝ) :
    ∃ C : ℝ, ∀ z : NetParamIndex d L → W, ‖realizedNetAt α σHat z xHat‖ ≤ C := by
  have hcont : Continuous (fun z : NetParamIndex d L → W ↦ ‖realizedNetAt α σHat z xHat‖) :=
    (continuous_realizedNetAt L α σHat hσ xHat).norm
  obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image hcont.continuousOn
  exact ⟨C, fun z ↦ hC ⟨z, Set.mem_univ z, rfl⟩⟩

/-! ### Function Class Equivalence (`\mathcal{F}_{\mathcal{Z}} = \hat{\mathcal{F}}`) -/

/-- The class `\mathcal{F}_{\mathcal{Z}}` of scalar-valued networks realized by evaluating
the coordinate-parameterized `C(Z, ℝ)`-network at points `z : NetParamIndex d L → W`. -/
def cstarNetFunctionClass {d : ℕ → ℕ} {L : ℕ} {W : Type*} [TopologicalSpace W]
    (α : NetParamIndex d L → C(W, ℝ))
    (σHat : ∀ j : Fin L, (Fin (d (j.1 + 1)) → ℝ) → (Fin (d (j.1 + 1)) → ℝ)) :
    Set ((Fin (d 0) → ℝ) → (Fin (d L) → ℝ)) :=
  Set.range (realizedNetAt α σHat)

/-- The class `\hat{\mathcal{F}}` of standard real-valued feedforward networks whose weight
matrix entries and bias entries all lie in `Ω : Set ℝ`. -/
def scalarNetFunctionClass {d : ℕ → ℕ} {L : ℕ} (Ω : Set ℝ)
    (σHat : ∀ j : Fin L, (Fin (d (j.1 + 1)) → ℝ) → (Fin (d (j.1 + 1)) → ℝ)) :
    Set ((Fin (d 0) → ℝ) → (Fin (d L) → ℝ)) :=
  {g | ∃ (Wmat : ∀ j : Fin L, Matrix (Fin (d (j.1 + 1))) (Fin (d j.1)) ℝ)
         (bias : ∀ j : Fin L, Fin (d (j.1 + 1)) → ℝ),
       (∀ j i k, Wmat j i k ∈ Ω) ∧ (∀ j i, bias j i ∈ Ω) ∧
       g = evalFeedforwardNet d L Wmat bias σHat}

/-- If each coordinate map `α idx : C(W, ℝ)` maps into `Ω` and is surjective onto `Ω`, then the
pointwise realization class `cstarNetFunctionClass α σHat` coincides with the standard
real-valued feedforward network class `scalarNetFunctionClass Ω σHat`. -/
theorem cstarNetFunctionClass_eq_scalarNetFunctionClass {d : ℕ → ℕ} {L : ℕ} {W : Type*}
    [TopologicalSpace W] {Ω : Set ℝ}
    (α : NetParamIndex d L → C(W, ℝ))
    (hMaps : ∀ idx : NetParamIndex d L, Set.MapsTo (α idx) Set.univ Ω)
    (hSurj : ∀ idx : NetParamIndex d L, Set.SurjOn (α idx) Set.univ Ω)
    (σHat : ∀ j : Fin L, (Fin (d (j.1 + 1)) → ℝ) → (Fin (d (j.1 + 1)) → ℝ)) :
    cstarNetFunctionClass α σHat = scalarNetFunctionClass Ω σHat := by
  ext g
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨fun j i k ↦ coordWeight α j i k z, fun j i ↦ coordBias α j i z, ?_, ?_, rfl⟩
    · intro j i k
      exact hMaps (Sum.inl ⟨j, i, k⟩) (Set.mem_univ _)
    · intro j i
      exact hMaps (Sum.inr ⟨j, i⟩) (Set.mem_univ _)
  · rintro ⟨Wmat, bias, hW, hb, rfl⟩
    have hex : ∀ idx : NetParamIndex d L, ∃ w : W, α idx w =
        match idx with
        | Sum.inl ⟨j, i, k⟩ => Wmat j i k
        | Sum.inr ⟨j, i⟩ => bias j i := by
      intro idx
      cases idx with
      | inl s =>
        obtain ⟨w, -, hw⟩ := hSurj (Sum.inl s) (hW s.1 s.2.1 s.2.2)
        exact ⟨w, hw⟩
      | inr s =>
        obtain ⟨w, -, hw⟩ := hSurj (Sum.inr s) (hb s.1 s.2)
        exact ⟨w, hw⟩
    refine ⟨fun idx ↦ Classical.choose (hex idx), ?_⟩
    simp only [realizedNetAt, coordWeight_apply, coordBias_apply]
    congr 1
    · funext j i k
      exact Classical.choose_spec (hex (Sum.inl ⟨j, i, k⟩))
    · funext j i
      exact Classical.choose_spec (hex (Sum.inr ⟨j, i⟩))

/-! ### Averaged $C^*$-Algebra Networks and Convexity in Probability Measures -/

/-- Averaged $C^*$-algebra network `A_P f(xHat) = ∫ z, f z xHat ∂P(z)` obtained by integrating
the family `f : Z → (Fin d₀ → ℝ) → (Fin d_L → ℝ)` against a probability measure `P`. -/
noncomputable def avgCStarNet {d₀ d_L : ℕ} {Z : Type*} [MeasurableSpace Z]
    (f : Z → (Fin d₀ → ℝ) → (Fin d_L → ℝ))
    (P : MeasureTheory.ProbabilityMeasure Z) (xHat : Fin d₀ → ℝ) : Fin d_L → ℝ :=
  ∫ z, f z xHat ∂(P : MeasureTheory.Measure Z)

/-- Convex combination `t • P + (1 - t) • Q` of two probability measures on `Z` for `t ∈ [0, 1]`,
packaged as a `MeasureTheory.ProbabilityMeasure Z`. -/
noncomputable def probMeasureMix {Z : Type*} [MeasurableSpace Z]
    (P Q : MeasureTheory.ProbabilityMeasure Z) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    MeasureTheory.ProbabilityMeasure Z :=
  ⟨ENNReal.ofReal t • (P : MeasureTheory.Measure Z) +
      ENNReal.ofReal (1 - t) • (Q : MeasureTheory.Measure Z),
    ⟨by
      simp only [add_apply, smul_apply,
        MeasureTheory.measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add ht0 (sub_nonneg.mpr ht1), add_sub_cancel, ENNReal.ofReal_one]⟩⟩

@[simp]
theorem probMeasureMix_coe {Z : Type*} [MeasurableSpace Z]
    (P Q : MeasureTheory.ProbabilityMeasure Z) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((probMeasureMix P Q t ht0 ht1 : MeasureTheory.ProbabilityMeasure Z) :
      MeasureTheory.Measure Z) =
      ENNReal.ofReal t • (P : MeasureTheory.Measure Z) +
        ENNReal.ofReal (1 - t) • (Q : MeasureTheory.Measure Z) := by
  unfold probMeasureMix
  rfl

private theorem integrable_eval_of_bound {d₀ d_L : ℕ} {Z : Type*} [MeasurableSpace Z]
    (f : Z → (Fin d₀ → ℝ) → (Fin d_L → ℝ))
    (hMeas : ∀ xHat, Measurable (fun z ↦ f z xHat))
    (hBound : ∀ xHat, ∃ C, ∀ z, ‖f z xHat‖ ≤ C)
    (μ : MeasureTheory.Measure Z) [MeasureTheory.IsFiniteMeasure μ] (xHat : Fin d₀ → ℝ) :
    MeasureTheory.Integrable (fun z ↦ f z xHat) μ := by
  obtain ⟨C, hC⟩ := hBound xHat
  exact MeasureTheory.Integrable.of_bound (hMeas xHat).aestronglyMeasurable C
    (Filter.Eventually.of_forall hC)

/-- The integral operator `P ↦ avgCStarNet f P xHat` preserves convex combinations of probability
measures: `A_{t P + (1 - t) Q} f(xHat) = t • A_P f(xHat) + (1 - t) • A_Q f(xHat)`. -/
theorem avgCStarNet_probMeasureMix {d₀ d_L : ℕ} {Z : Type*} [MeasurableSpace Z]
    (f : Z → (Fin d₀ → ℝ) → (Fin d_L → ℝ))
    (hMeas : ∀ xHat, Measurable (fun z ↦ f z xHat))
    (hBound : ∀ xHat, ∃ C, ∀ z, ‖f z xHat‖ ≤ C)
    (P Q : MeasureTheory.ProbabilityMeasure Z) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (xHat : Fin d₀ → ℝ) :
    avgCStarNet f (probMeasureMix P Q t ht0 ht1) xHat =
      t • avgCStarNet f P xHat + (1 - t) • avgCStarNet f Q xHat := by
  simp only [avgCStarNet, probMeasureMix_coe]
  have hP : MeasureTheory.Integrable (fun z ↦ f z xHat)
      (ENNReal.ofReal t • (P : MeasureTheory.Measure Z)) :=
    (integrable_eval_of_bound f hMeas hBound P xHat).smul_measure ENNReal.ofReal_ne_top
  have hQ : MeasureTheory.Integrable (fun z ↦ f z xHat)
      (ENNReal.ofReal (1 - t) • (Q : MeasureTheory.Measure Z)) :=
    (integrable_eval_of_bound f hMeas hBound Q xHat).smul_measure ENNReal.ofReal_ne_top
  rw [MeasureTheory.integral_add_measure hP hQ,
    MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
    ENNReal.toReal_ofReal ht0, ENNReal.toReal_ofReal (sub_nonneg.mpr ht1)]

/-- If the loss function `L_loss(·, y)` is convex on `ℝ^{d_L}` for every target `y`, then the
expected loss functional `P ↦ L_loss (avgCStarNet f P xHat) y` is convex on probability
measures: `L_loss (A_{t P + (1 - t) Q} f(xHat)) y ≤ t * L_loss (A_P f(xHat)) y +
(1 - t) * L_loss (A_Q f(xHat)) y`. -/
theorem convexOn_loss_avgCStarNet {d₀ d_L : ℕ} {Z : Type*} [MeasurableSpace Z]
    (f : Z → (Fin d₀ → ℝ) → (Fin d_L → ℝ))
    (hMeas : ∀ xHat, Measurable (fun z ↦ f z xHat))
    (hBound : ∀ xHat, ∃ C, ∀ z, ‖f z xHat‖ ≤ C)
    (L_loss : (Fin d_L → ℝ) → (Fin d_L → ℝ) → ℝ)
    (hConv : ∀ y, ConvexOn ℝ Set.univ (fun u ↦ L_loss u y))
    (xHat : Fin d₀ → ℝ) (y : Fin d_L → ℝ)
    (P Q : MeasureTheory.ProbabilityMeasure Z) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    L_loss (avgCStarNet f (probMeasureMix P Q t ht0 ht1) xHat) y ≤
      t * L_loss (avgCStarNet f P xHat) y + (1 - t) * L_loss (avgCStarNet f Q xHat) y := by
  rw [avgCStarNet_probMeasureMix f hMeas hBound P Q t ht0 ht1 xHat]
  have h := (hConv y).2 (Set.mem_univ (avgCStarNet f P xHat))
    (Set.mem_univ (avgCStarNet f Q xHat)) ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1)
  simpa [smul_eq_mul] using h

/-! ### Dirac Specialization and Non-Convexity of Single-Point Realizations -/

/-- Dirac probability measure `δ_z` concentrated at `z : Z`. -/
noncomputable def diracProbMeasure {Z : Type*} [MeasurableSpace Z]
    (z : Z) : MeasureTheory.ProbabilityMeasure Z :=
  ⟨MeasureTheory.Measure.dirac z, MeasureTheory.Measure.dirac.isProbabilityMeasure⟩

/-- Evaluating the averaged $C^*$-algebra network at the Dirac probability measure `δ_z`
recovers the single-point network `f z`. -/
theorem avgCStarNet_dirac {d₀ d_L : ℕ} {Z : Type*}
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (f : Z → (Fin d₀ → ℝ) → (Fin d_L → ℝ)) (z : Z) (xHat : Fin d₀ → ℝ) :
    avgCStarNet f (diracProbMeasure z) xHat = f z xHat := by
  simp [avgCStarNet, diracProbMeasure, MeasureTheory.integral_dirac]

/-- Concrete interval-domain witness (Section 5.2.2 & Remark A.3) that the set of Dirac
realizations `{avgCStarNet f (diracProbMeasure z) | z}` is not convex in
`(Fin 1 → ℝ) → (Fin 1 → ℝ)`: for `L = 1`, `d = fun _ ↦ 1`, the compact interval
`W = Ω = [-1, 1]`, `α = id`, and ReLU activation `σ(u) = max u 0`, both `x ↦ max (x 0) 0` and
`x ↦ max (-x 0) 0` lie in the Dirac realization set, whereas their midpoint `x ↦ |x 0| / 2` is not
realized by any single parameter `z`. -/
theorem not_convex_diracRealizedSet :
    let d : ℕ → ℕ := fun _ ↦ 1
    let W := Set.Icc (-1 : ℝ) 1
    let α : NetParamIndex d 1 → C(W, ℝ) := fun _ ↦ ⟨Subtype.val, continuous_subtype_val⟩
    let σHat : ∀ j : Fin 1, (Fin (d (j.1 + 1)) → ℝ) → (Fin (d (j.1 + 1)) → ℝ) :=
      fun _ u i ↦ max (u i) 0
    let f := realizedNetAt α σHat
    ¬ Convex ℝ
        (Set.range (fun z : NetParamIndex d 1 → W ↦ avgCStarNet f (diracProbMeasure z))) := by
  intro d W α σHat f hConv
  let zPos : NetParamIndex d 1 → W := fun idx ↦
    match idx with
    | Sum.inl _ => ⟨1, by norm_num [W]⟩
    | Sum.inr _ => ⟨0, by norm_num [W]⟩
  let zNeg : NetParamIndex d 1 → W := fun idx ↦
    match idx with
    | Sum.inl _ => ⟨-1, by norm_num [W]⟩
    | Sum.inr _ => ⟨0, by norm_num [W]⟩
  have hzPos : avgCStarNet f (diracProbMeasure zPos) = fun xHat _ ↦ max (xHat 0) 0 := by
    funext xHat i
    fin_cases i
    rw [avgCStarNet_dirac]
    dsimp [f, realizedNetAt, α, σHat, d]
    simp [Matrix.mulVec, dotProduct, zPos]
  have hzNeg : avgCStarNet f (diracProbMeasure zNeg) = fun xHat _ ↦ max (-(xHat 0)) 0 := by
    funext xHat i
    fin_cases i
    rw [avgCStarNet_dirac]
    dsimp [f, realizedNetAt, α, σHat, d]
    simp [Matrix.mulVec, dotProduct, zNeg]
  have hmid := hConv ⟨zPos, hzPos⟩ ⟨zNeg, hzNeg⟩ (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨z, hz⟩ := hmid
  dsimp only at hz
  have eval_z : ∀ x : ℝ,
      max (((z (Sum.inl ⟨0, 0, 0⟩) : ℝ) * x) + (z (Sum.inr ⟨0, 0⟩) : ℝ)) 0 =
        (1 / 2 : ℝ) * max x 0 + (1 / 2 : ℝ) * max (-x) 0 := by
    intro x
    have hval := congrFun (congrFun hz (fun _ ↦ x)) 0
    rw [avgCStarNet_dirac] at hval
    dsimp only [f, realizedNetAt, α, σHat, d] at hval
    rw [evalFeedforwardNet_succ, evalFeedforwardNet_zero] at hval
    simpa [coordWeight_apply, coordBias_apply, Matrix.mulVec, dotProduct,
      Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hval
  have h1 := eval_z 1
  have hm1 := eval_z (-1)
  have h0 := eval_z 0
  norm_num at h1 hm1 h0
  have hw1 : (z (Sum.inl ⟨0, 0, 0⟩) : ℝ) + (z (Sum.inr ⟨0, 0⟩) : ℝ) = 1 / 2 := by
    rcases max_choice ((z (Sum.inl ⟨0, 0, 0⟩) : ℝ) + (z (Sum.inr ⟨0, 0⟩) : ℝ)) 0 with h | h
    · linarith
    · linarith
  have hwm1 : -(z (Sum.inl ⟨0, 0, 0⟩) : ℝ) + (z (Sum.inr ⟨0, 0⟩) : ℝ) = 1 / 2 := by
    rcases max_choice (-(z (Sum.inl ⟨0, 0, 0⟩) : ℝ) + (z (Sum.inr ⟨0, 0⟩) : ℝ)) 0 with h | h
    · linarith
    · linarith
  linarith

/-- Depth-2 linear bottleneck witness over the compact interval `W = Ω = [-1, 1]`: with widths
`d = [2, 1, 2]` and identity activations, the rank-1 projections `(x₀, x₁) ↦ (x₀, 0)` and
`(x₀, x₁) ↦ (0, x₁)` lie in the Dirac realization set, whereas their rank-2 midpoint
`(x₀, x₁) ↦ (x₀ / 2, x₁ / 2)` cannot be realized by any single point `z`. -/
theorem not_convex_diracRealizedSet_linear_twoLayer :
    let d : ℕ → ℕ := fun n ↦ match n with | 0 => 2 | 1 => 1 | _ => 2
    let W := Set.Icc (-1 : ℝ) 1
    let α : NetParamIndex d 2 → C(W, ℝ) := fun _ ↦ ⟨Subtype.val, continuous_subtype_val⟩
    let σHat : ∀ j : Fin 2, (Fin (d (j.1 + 1)) → ℝ) → (Fin (d (j.1 + 1)) → ℝ) := fun _ ↦ id
    let f := realizedNetAt α σHat
    ¬ Convex ℝ
        (Set.range (fun z : NetParamIndex d 2 → W ↦ avgCStarNet f (diracProbMeasure z))) := by
  intro d W α σHat f hConv
  classical
  let z1 : NetParamIndex d 2 → W := fun idx ↦
    if idx = Sum.inl ⟨0, 0, 0⟩ ∨ idx = Sum.inl ⟨1, 0, 0⟩ then ⟨1, by norm_num [W]⟩
    else ⟨0, by norm_num [W]⟩
  let z2 : NetParamIndex d 2 → W := fun idx ↦
    if idx = Sum.inl ⟨0, 0, 1⟩ ∨ idx = Sum.inl ⟨1, 1, 0⟩ then ⟨1, by norm_num [W]⟩
    else ⟨0, by norm_num [W]⟩
  have sum_d0 : ∀ g : Fin (d 0) → ℝ, (∑ k : Fin (d 0), g k) = g 0 + g 1 :=
    fun g ↦ Fin.sum_univ_two g
  have sum_d1 : ∀ g : Fin (d 1) → ℝ, (∑ k : Fin (d 1), g k) = g 0 :=
    fun g ↦ Fin.sum_univ_one g
  have hz1 : avgCStarNet f (diracProbMeasure z1) = fun xHat ↦ ![xHat 0, 0] := by
    funext xHat i
    rw [avgCStarNet_dirac]
    dsimp [f, realizedNetAt, α, σHat]
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Matrix.of_apply, sum_d1, sum_d0, z1]
    fin_cases i <;> norm_num
  have hz2 : avgCStarNet f (diracProbMeasure z2) = fun xHat ↦ ![0, xHat 1] := by
    funext xHat i
    rw [avgCStarNet_dirac]
    dsimp [f, realizedNetAt, α, σHat]
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Matrix.of_apply, sum_d1, sum_d0, z2]
    fin_cases i <;> norm_num
  have hmid := hConv ⟨z1, hz1⟩ ⟨z2, hz2⟩ (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨z, hz⟩ := hmid
  dsimp only at hz
  have eval_z : ∀ (xHat : Fin 2 → ℝ) (i : Fin 2),
      realizedNetAt α σHat z xHat i =
        ((1 / 2 : ℝ) • (fun xHat : Fin 2 → ℝ ↦ ![xHat 0, 0]) +
          (1 / 2 : ℝ) • (fun xHat : Fin 2 → ℝ ↦ ![0, xHat 1])) xHat i := fun xHat i ↦ by
    have hval := congrFun (congrFun hz xHat) i
    rwa [avgCStarNet_dirac] at hval
  let u0 : ℝ := (z (Sum.inl ⟨0, 0, 0⟩) : ℝ)
  let u1 : ℝ := (z (Sum.inl ⟨0, 0, 1⟩) : ℝ)
  let v0 : ℝ := (z (Sum.inl ⟨1, 0, 0⟩) : ℝ)
  let v1 : ℝ := (z (Sum.inl ⟨1, 1, 0⟩) : ℝ)
  have hdiff : ∀ (xHat : Fin 2 → ℝ) (i : Fin 2),
      realizedNetAt α σHat z xHat i - realizedNetAt α σHat z 0 i =
        (match i with | 0 => v0 | 1 => v1) * (u0 * xHat 0 + u1 * xHat 1) := by
    intro xHat i
    dsimp [realizedNetAt, α, σHat]
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Matrix.of_apply, sum_d1, sum_d0,
      Pi.zero_apply, mul_zero, add_zero, zero_add]
    fin_cases i
    · change _ = v0 * (u0 * xHat 0 + u1 * xHat 1)
      dsimp [u0, u1, v0]
      ring
    · change _ = v1 * (u0 * xHat 0 + u1 * xHat 1)
      dsimp [u0, u1, v1]
      ring
  have h10_0 := hdiff ![1, 0] 0
  have h10_1 := hdiff ![1, 0] 1
  have h01_0 := hdiff ![0, 1] 0
  have h01_1 := hdiff ![0, 1] 1
  rw [eval_z ![1, 0] 0, eval_z 0 0] at h10_0
  rw [eval_z ![1, 0] 1, eval_z 0 1] at h10_1
  rw [eval_z ![0, 1] 0, eval_z 0 0] at h01_0
  rw [eval_z ![0, 1] 1, eval_z 0 1] at h01_1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h10_0 h10_1 h01_0 h01_1
  norm_num at h10_0 h10_1 h01_0 h01_1
  rcases h10_1 with h | h <;> rcases h01_0 with h' | h' <;> simp [h, h'] at h10_0 h01_1

/-- Remark A.3 (operator-level non-convexity): on any measurable space `Z` with at least two
distinct measurable points, the set `{A_{δ_z} | z ∈ Z}` of Dirac averaging operators acting on
measurable `Z`-families `Z → (Fin 1 → ℝ) → (Fin 1 → ℝ)` is not convex. -/
theorem not_convex_diracAvgOperator_range {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] [Nontrivial Z] :
    ¬ Convex ℝ (Set.range (fun (z : Z) (f : {f : Z → (Fin 1 → ℝ) → (Fin 1 → ℝ) //
        ∀ xHat, Measurable (fun w ↦ f w xHat)}) ↦
      avgCStarNet f.1 (diracProbMeasure z))) := by
  intro hConv
  obtain ⟨z₁, z₂, hne⟩ := exists_pair_ne Z
  have hmid := hConv ⟨z₁, rfl⟩ ⟨z₂, rfl⟩ (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨z, hz⟩ := hmid
  classical
  let f₀ : {f : Z → (Fin 1 → ℝ) → (Fin 1 → ℝ) // ∀ xHat, Measurable (fun w ↦ f w xHat)} :=
    ⟨fun w _ _ ↦ if w = z₁ then (1 : ℝ) else 0, fun _ ↦ measurable_pi_iff.mpr fun _ ↦
      Measurable.ite (MeasurableSet.singleton z₁) measurable_const measurable_const⟩
  have h1 := congrFun (congrFun (congrFun hz f₀) 0) 0
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, avgCStarNet_dirac, f₀] at h1
  by_cases hzz₁ : z = z₁
  · subst hzz₁
    simp only [↓reduceIte, hne.symm] at h1
    norm_num at h1
  · simp only [hzz₁, ↓reduceIte, hne.symm] at h1
    norm_num at h1

/-! ### Weight-Tying Interpolation Between Fixed Scalar Weights and Full Convexification -/

/-- Partition of network parameter indices into `K` tied coordinate groups (`some l` for
`l : Fin K`) and fixed scalar coordinates (`none`). -/
structure TiedCoordinatePartition (d : ℕ → ℕ) (L K : ℕ) where
  /-- Assignment of each parameter coordinate either to a shared latent group `some l` or to
  `none` for a fixed scalar coordinate. -/
  groupOf : NetParamIndex d L → Option (Fin K)

/-- The `l`-th tied coordinate fiber `M_l = {idx | part.groupOf idx = some l}`. -/
def TiedCoordinatePartition.fiber {d : ℕ → ℕ} {L K : ℕ}
    (part : TiedCoordinatePartition d L K) (l : Fin K) : Set (NetParamIndex d L) :=
  {idx | part.groupOf idx = some l}

/-- Distinct tied coordinate fibers `M_l` and `M_{l'}` are disjoint. -/
theorem TiedCoordinatePartition.pairwise_disjoint_fiber {d : ℕ → ℕ} {L K : ℕ}
    (part : TiedCoordinatePartition d L K) :
    Pairwise fun l₁ l₂ ↦ Disjoint (part.fiber l₁) (part.fiber l₂) := by
  intro l₁ l₂ hne
  rw [Set.disjoint_left]
  intro idx h₁ h₂
  simp only [TiedCoordinatePartition.fiber, Set.mem_ofPred_eq] at h₁ h₂
  rw [h₁] at h₂
  exact hne (Option.some.inj h₂)

/-- Latent parameter space `Fin K → W` (`\mathcal{W}^K`) associated with `K` tied groups. -/
abbrev TiedLatentSpace (W : Type*) (K : ℕ) : Type _ :=
  Fin K → W

/-- Continuous coordinate function on `TiedLatentSpace W K` induced by a tied partition: indices in
group `some l` evaluate `α idx (z l)`, while indices mapped to `none` take the constant value
`fixedVal idx`. -/
def tiedCoordFn {d : ℕ → ℕ} {L K : ℕ} {W : Type*} [TopologicalSpace W]
    (part : TiedCoordinatePartition d L K) (α : NetParamIndex d L → C(W, ℝ))
    (fixedVal : NetParamIndex d L → ℝ) (idx : NetParamIndex d L) :
    C(TiedLatentSpace W K, ℝ) :=
  match part.groupOf idx with
  | some l => (α idx).comp ⟨fun z ↦ z l, continuous_apply l⟩
  | none => ContinuousMap.const (TiedLatentSpace W K) (fixedVal idx)

/-- Realized scalar-valued network at `z : TiedLatentSpace W K` under a tied coordinate
partition. -/
def realizedTiedNetAt {d : ℕ → ℕ} {L K : ℕ} {W : Type*} [TopologicalSpace W]
    (part : TiedCoordinatePartition d L K) (α : NetParamIndex d L → C(W, ℝ))
    (fixedVal : NetParamIndex d L → ℝ)
    (σHat : ∀ j : Fin L, (Fin (d (j.1 + 1)) → ℝ) → (Fin (d (j.1 + 1)) → ℝ))
    (z : TiedLatentSpace W K) : (Fin (d 0) → ℝ) → (Fin (d L) → ℝ) :=
  evalFeedforwardNet d L
    (fun j ↦ Matrix.of fun i k ↦ tiedCoordFn part α fixedVal (Sum.inl ⟨j, i, k⟩) z)
    (fun j i ↦ tiedCoordFn part α fixedVal (Sum.inr ⟨j, i⟩) z)
    σHat

/-- At `K = 0`, `TiedLatentSpace W 0` (`Fin 0 → W`) is a singleton (`Unique`), every tied
coordinate function is constant (`fixedVal idx`), and every probability measure on
`TiedLatentSpace W 0` equals `diracProbMeasure default`. -/
theorem tiedPartition_zero_unique_and_dirac {d : ℕ → ℕ} {L : ℕ} {W : Type*}
    [TopologicalSpace W] [MeasurableSpace W]
    (part : TiedCoordinatePartition d L 0) (α : NetParamIndex d L → C(W, ℝ))
    (fixedVal : NetParamIndex d L → ℝ) (idx : NetParamIndex d L)
    (P : MeasureTheory.ProbabilityMeasure (TiedLatentSpace W 0)) :
    tiedCoordFn part α fixedVal idx = ContinuousMap.const (TiedLatentSpace W 0) (fixedVal idx) ∧
      P = diracProbMeasure default := by
  refine ⟨?_, ?_⟩
  · have hnone : part.groupOf idx = none := by
      cases h : part.groupOf idx with
      | none => rfl
      | some l => exact Fin.elim0 l
    simp [tiedCoordFn, hnone]
  · apply Subtype.ext
    ext s _
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨z, hz⟩
    · simp
    · have hzdef : z = default := Subsingleton.elim z default
      have hs : s = Set.univ := Set.eq_univ_of_forall fun y ↦ by
        rw [Subsingleton.elim y default, ← hzdef]
        exact hz
      subst hs
      simp [diracProbMeasure, MeasureTheory.measure_univ]

/-- Ring isomorphism `C(TiedLatentSpace W 0, ℝ) ≃+* ℝ` given by evaluation at `default` and
constant continuous functions on the singleton latent space `Fin 0 → W`. -/
def tiedZeroContinuousMapRingEquiv (W : Type*) [TopologicalSpace W] :
    C(TiedLatentSpace W 0, ℝ) ≃+* ℝ where
  toFun g := g default
  invFun r := ContinuousMap.const (TiedLatentSpace W 0) r
  left_inv g := by
    ext z
    rw [Subsingleton.elim z default]
    rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- The untied full partition for `K = Fintype.card (NetParamIndex d L)`, assigning each
coordinate index to its own singleton group via `Fintype.equivFin (NetParamIndex d L)`. -/
noncomputable def fullTiedPartition (d : ℕ → ℕ) (L : ℕ) :
    TiedCoordinatePartition d L (Fintype.card (NetParamIndex d L)) where
  groupOf := some ∘ Fintype.equivFin (NetParamIndex d L)

/-- Equivalence identifying `TiedLatentSpace W (Fintype.card (NetParamIndex d L))` with the full
parameter space `NetParamIndex d L → W`. -/
noncomputable def tiedLatentEquivFull (d : ℕ → ℕ) (L : ℕ) (W : Type*) :
    TiedLatentSpace W (Fintype.card (NetParamIndex d L)) ≃ (NetParamIndex d L → W) :=
  ((Fintype.equivFin (NetParamIndex d L)).arrowCongr (Equiv.refl W)).symm

/-- At `K = Fintype.card (NetParamIndex d L)` with `fullTiedPartition d L`, `realizedTiedNetAt`
recovers `realizedNetAt` via `tiedLatentEquivFull`, so its range equals
`cstarNetFunctionClass α σHat`. -/
theorem range_realizedTiedNetAt_full_eq {d : ℕ → ℕ} {L : ℕ} {W : Type*} [TopologicalSpace W]
    (α : NetParamIndex d L → C(W, ℝ)) (fixedVal : NetParamIndex d L → ℝ)
    (σHat : ∀ j : Fin L, (Fin (d (j.1 + 1)) → ℝ) → (Fin (d (j.1 + 1)) → ℝ)) :
    Set.range (realizedTiedNetAt (fullTiedPartition d L) α fixedVal σHat) =
      cstarNetFunctionClass α σHat := by
  have hpoint : ∀ z : TiedLatentSpace W (Fintype.card (NetParamIndex d L)),
      realizedTiedNetAt (fullTiedPartition d L) α fixedVal σHat z =
        realizedNetAt α σHat (tiedLatentEquivFull d L W z) := by
    intro z
    simp [realizedTiedNetAt, realizedNetAt, tiedCoordFn, fullTiedPartition, tiedLatentEquivFull]
  have hfun : realizedTiedNetAt (fullTiedPartition d L) α fixedVal σHat =
      (realizedNetAt α σHat) ∘ (tiedLatentEquivFull d L W) := funext hpoint
  rw [hfun, cstarNetFunctionClass]
  exact (tiedLatentEquivFull d L W).surjective.range_comp _

end Papers.arxiv_2402_02637
