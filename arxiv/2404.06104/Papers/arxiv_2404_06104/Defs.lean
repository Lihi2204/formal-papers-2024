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

public import PaperLib.Geometry.RiemannianMetric.SingularMetric
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Topology.Sets.Opens

/-!
# Core Paper Definitions and Structures (`arXiv:2404.06104v1`)

Thin definition module housing the paper-specific structures, inductive network chains, and
submersion predicate used across `Papers.arxiv_2404_06104`:

- `IsSubmersionOnOpen`: `C^1` map between normed spaces with surjective Fréchet differential on
  a domain `M ⊆ E`.
- `SmoothNet`: `C^1` feedforward neural network with open path-connected layer domains `M_i` and a
  positive-definite `C^0` Riemannian metric (`Manifold.SingularRiemannianMetric`) on the output.
- `SmoothLayer`: affine operator composed with a `C^1` diffeomorphism activation (`def_layer`).
- `SmoothBranchChain`, `ResidualBlock`: cast-free residual branch chains and skip-connection
  blocks (`eq:residual_block`).
- `RecurrentSpec`: `C^1` recurrent cell specification (`def:recurrent_network`,
  `def:recurrent_layer`).
- `ReLUPiece`: open convex polyhedral region with a realizing `NeuralNetwork.AffineLayer`
  (`prop:relu_network_equivalence_classes`).
-/

public section

namespace Papers.arxiv_2404_06104

open Set
open scoped ContDiff Manifold

noncomputable section

section SubmersionPred

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- A `C^1` map `f : E → E'` is a submersion on `M ⊆ E` if it is `ContDiffOn ℝ 1` on `M` and its
Fréchet differential `fderiv ℝ f x` is surjective at every `x ∈ M` (`def:submersion`). -/
def IsSubmersionOnOpen (M : Set E) (f : E → E') : Prop :=
  ContDiffOn ℝ 1 f M ∧ ∀ x ∈ M, Function.Surjective (fderiv ℝ f x)

/-- Unfolding characterization of `IsSubmersionOnOpen`. -/
@[simp]
lemma isSubmersionOnOpen_iff_surjective_fderiv {M : Set E} (f : E → E') :
    IsSubmersionOnOpen M f ↔ ContDiffOn ℝ 1 f M ∧ ∀ x ∈ M, Function.Surjective (fderiv ℝ f x) := by
  rfl

end SubmersionPred

section SmoothNetDefs

/-- Smooth (`C^1`) feedforward neural network with open path-connected layer domains
`M_i : TopologicalSpace.Opens (E i)`, `C^1` surjective submersions `Λ_i`, and a positive-definite
`C^0` Riemannian metric `gOut` (`Manifold.SingularRiemannianMetric`) on `M_n`. -/
structure SmoothNet (n : ℕ) where
  /-- Ambient Euclidean/normed spaces `E_0, ..., E_n` for each layer. -/
  E : Fin (n + 1) → Type*
  /-- Normed additive commutative group structure on each `E_i`. -/
  [instNormedAddCommGroup : ∀ i, NormedAddCommGroup (E i)]
  /-- Real normed vector space structure on each `E_i`. -/
  [instNormedSpace : ∀ i, NormedSpace ℝ (E i)]
  /-- Finite-dimensionality of each ambient space `E_i`. -/
  [instFiniteDimensional : ∀ i, FiniteDimensional ℝ (E i)]
  /-- Open path-connected layer domain `M_i ⊆ E_i` at each layer. -/
  M : ∀ i, TopologicalSpace.Opens (E i)
  /-- Path-connectedness of each layer domain `M_i`. -/
  isPathConnected_M : ∀ i, IsPathConnected (M i : Set (E i))
  /-- Layer transition map `Λ_i : E_i → E_{i+1}`. -/
  Λ : ∀ i : Fin n, E i.castSucc → E i.succ
  /-- Each layer transition `Λ_i` is a `C^1` submersion on `M_i`. -/
  isSubmersion_Λ : ∀ i : Fin n, IsSubmersionOnOpen (M i.castSucc : Set (E i.castSucc)) (Λ i)
  /-- Surjectivity onto the next layer manifold: `Λ_i '' M_i = M_{i+1}`. -/
  image_Λ : ∀ i : Fin n, Λ i '' (M i.castSucc : Set (E i.castSucc)) = (M i.succ : Set (E i.succ))
  /-- Positive-definite `C^0` Riemannian metric on the output manifold `M_n`. -/
  gOut : Manifold.SingularRiemannianMetric 𝓘(ℝ, E (Fin.last n)) 0 (M (Fin.last n))
  /-- Positive-definiteness of the output metric `gOut`. -/
  gOut_posDef : gOut.IsPosDef

/-- Normed additive commutative group instance projected from `SmoothNet`. -/
instance instNormedAddCommGroupSmoothNetE {n : ℕ} (net : SmoothNet n) (i : Fin (n + 1)) :
    NormedAddCommGroup (net.E i) := net.instNormedAddCommGroup i

/-- Real normed vector space instance projected from `SmoothNet`. -/
instance instNormedSpaceSmoothNetE {n : ℕ} (net : SmoothNet n) (i : Fin (n + 1)) :
    NormedSpace ℝ (net.E i) := net.instNormedSpace i

/-- Finite-dimensionality instance projected from `SmoothNet`. -/
instance instFiniteDimensionalSmoothNetE {n : ℕ} (net : SmoothNet n) (i : Fin (n + 1)) :
    FiniteDimensional ℝ (net.E i) := net.instFiniteDimensional i

/-- Smooth feedforward layer `x ↦ F (A x + b)` with surjective `A` and `C^1` diffeomorphism `F`. -/
structure SmoothLayer (E E' : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] where
  /-- Continuous linear weight operator `A : E →L[ℝ] E'`. -/
  A : E →L[ℝ] E'
  /-- Full-rank surjectivity hypothesis on the linear weight operator `A`. -/
  surjective_A : Function.Surjective A
  /-- Bias vector `b ∈ E'`. -/
  b : E'
  /-- Componentwise/nonlinear `C^1` diffeomorphism activation `F : E' ≃ₘ^1 E'`. -/
  F : E' ≃ₘ^1⟮𝓘(ℝ, E'), 𝓘(ℝ, E')⟯ E'

/-- Evaluation of a `SmoothLayer` at `x : E`. -/
def SmoothLayer.apply {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (L : SmoothLayer E E') (x : E) : E' :=
  L.F (L.A x + L.b)

/-- Unfolding formula for `SmoothLayer.apply`. -/
@[simp]
lemma SmoothLayer.apply_def {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (L : SmoothLayer E E') (x : E) :
    L.apply x = L.F (L.A x + L.b) := by
  rfl

end SmoothNetDefs

section ArchitectureDefs

universe u

/-- Non-empty cast-free inductive chain of `C^1` maps `M₀ → M₁ → ... → M_m` (`m ≥ 1`) between open
subsets of real normed spaces. -/
inductive SmoothBranchChain :
    (E₀ : Type u) → [NormedAddCommGroup E₀] → [NormedSpace ℝ E₀] → Set E₀ →
    (E₁ : Type u) → [NormedAddCommGroup E₁] → [NormedSpace ℝ E₁] → Set E₁ → Type (u + 1)
  | single {E₀ E₁ : Type u} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
      [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {M₀ : Set E₀} {M₁ : Set E₁}
      (hM₀ : IsOpen M₀) (hM₁ : IsOpen M₁) (Λ : E₀ → E₁) (hCont : ContDiffOn ℝ 1 Λ M₀)
      (hMap : MapsTo Λ M₀ M₁) : SmoothBranchChain E₀ M₀ E₁ M₁
  | cons {E₀ E₁ E₂ : Type u} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
      [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
      {M₀ : Set E₀} {M₁ : Set E₁} {M₂ : Set E₂} (hM₀ : IsOpen M₀) (Λ : E₀ → E₁)
      (hCont : ContDiffOn ℝ 1 Λ M₀) (hMap : MapsTo Λ M₀ M₁)
      (tail : SmoothBranchChain E₁ M₁ E₂ M₂) : SmoothBranchChain E₀ M₀ E₂ M₂

/-- A `C^1` residual block (`eq:residual_block`) with input open domain `dom ⊆ E₀`, branch target
`outDom ⊆ E₀`, and a non-empty chain of `C^1` branch maps `branch : dom → ... → outDom`. -/
structure ResidualBlock (E₀ : Type u) [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] where
  /-- Input open domain `M₀ ⊆ E₀`. -/
  dom : Set E₀
  /-- Branch output open domain `M_m ⊆ E₀`. -/
  outDom : Set E₀
  /-- Non-empty chain of `C^1` branch maps `dom → ... → outDom`. -/
  branch : SmoothBranchChain E₀ dom E₀ outDom

/-- Specification of a `C^1` recurrent network or recurrent layer (`def:recurrent_network` and
`def:recurrent_layer`) with open domains `uDom ⊆ U`, `rDom ⊆ R` (`0 ∈ rDom`), and `C^1`
transition `step : U × R → O × R` preserving `rDom`. -/
structure RecurrentSpec (U R O : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup O] [NormedSpace ℝ O] where
  /-- Open input domain `M_U ⊆ U`. -/
  uDom : Set U
  /-- Proof that `uDom` is open in `U`. -/
  isOpen_uDom : IsOpen uDom
  /-- Open recurrent state domain `M_R ⊆ R`. -/
  rDom : Set R
  /-- Proof that `rDom` is open in `R`. -/
  isOpen_rDom : IsOpen rDom
  /-- Initial zero state belongs to `rDom`. -/
  zero_mem_rDom : (0 : R) ∈ rDom
  /-- `C^1` step map `(u, r) ↦ (o, r')` on `uDom × rDom`. -/
  step : U × R → O × R
  /-- Proof that `step` is `C^1` on `uDom ×ˢ rDom`. -/
  contDiffOn_step : ContDiffOn ℝ 1 step (uDom ×ˢ rDom)
  /-- State component of `step` preserves `rDom`. -/
  mapsTo_state : MapsTo (Prod.snd ∘ step) (uDom ×ˢ rDom) rDom

end ArchitectureDefs

section ReLUPieceDefs

/-- Open convex polyhedral piece `(α, β)` (`α ≠ 0`) with an affine layer realizing a piecewise
affine network on `region`. -/
structure ReLUPiece (m n : ℕ) where
  /-- Defining strict linear halfspaces `{x | 0 < c.1.1 x + c.1.2}` with nonzero linear parts. -/
  constraints : List {c : (EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ) × ℝ // c.1 ≠ 0}
  /-- Affine transformation matching the network on `region`. -/
  affine : NeuralNetwork.AffineLayer m n

/-- Open polyhedral region associated with a `ReLUPiece`. -/
def ReLUPiece.region {m n : ℕ} (P : ReLUPiece m n) : Set (EuclideanSpace ℝ (Fin m)) :=
  {x | ∀ c ∈ P.constraints, 0 < c.1.1 x + c.1.2}

/-- Unfolding formula for `ReLUPiece.region`. -/
lemma ReLUPiece.region_def {m n : ℕ} (P : ReLUPiece m n) :
    P.region = {x | ∀ c ∈ P.constraints, 0 < c.1.1 x + c.1.2} := by
  rfl

/-- Membership characterization for `ReLUPiece.region`. -/
@[simp]
lemma ReLUPiece.mem_region_iff {m n : ℕ} (P : ReLUPiece m n) (x : EuclideanSpace ℝ (Fin m)) :
    x ∈ P.region ↔ ∀ c ∈ P.constraints, 0 < c.1.1 x + c.1.2 := by
  rfl

end ReLUPieceDefs

end

end Papers.arxiv_2404_06104
