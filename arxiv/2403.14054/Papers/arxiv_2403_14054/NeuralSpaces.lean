module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Badia, Wei Li, Alberto F. Martín,
   "Adaptive Finite Element Interpolated Neural Networks", arXiv:2403.14054 (v1),
   https://arxiv.org/abs/2403.14054v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Papers.arxiv_2403_14054.Defs

/-!
# Feed-Forward Neural Network Last-Layer Spaces and FEINN Quasiminimisers

This module formalizes Sections 2.3 and 2.4 of Badia, Li, and Martín (`arXiv:2403.14054v1`) on
canonical `NeuralNetwork.ANN` carriers, establishing the hidden-layer/last-layer decomposition
`N = ⋃_{θ_{hl}} S(θ_{hl})`, the interpolated finite element subspaces `S_h(θ_{hl})` and manifold
`N_h`, the dual-norm / Riesz-projected FEINN loss functional, global closure minimisers, and
`ε`-quasiminimisers.

## Main declarations

- `Papers.arxiv_2403_14054.HiddenChain`, `Papers.arxiv_2403_14054.HiddenParams`,
  `Papers.arxiv_2403_14054.assembleANN`, `Papers.arxiv_2403_14054.evalHiddenLast`:
  decomposition of `NeuralNetwork.ANN` realizations into hidden-layer feature maps and final affine
  layers.
- `Papers.arxiv_2403_14054.nnManifold`, `Papers.arxiv_2403_14054.lastLayerSpace`,
  `Papers.arxiv_2403_14054.nnManifold_eq_iUnion_lastLayerSpace`: neural network realization
  manifold and union-of-last-layer-subspaces representation.
- `Papers.arxiv_2403_14054.interpLastLayerSpace`, `Papers.arxiv_2403_14054.interpManifold`,
  `Papers.arxiv_2403_14054.interpManifold_eq_iUnion_interpLastLayerSpace`: finite element
  interpolated neural network subspaces and manifold.
- `Papers.arxiv_2403_14054.feinnLoss`, `Papers.arxiv_2403_14054.feinnInfLoss`,
  `Papers.arxiv_2403_14054.IsFEINNMinimizer`, `Papers.arxiv_2403_14054.IsFEINNQuasiminimiser`,
  `Papers.arxiv_2403_14054.exists_feinnQuasiminimiser`,
  `Papers.arxiv_2403_14054.tendsto_feinnLoss_of_quasiminimiser_seq`: FEINN loss, closure infimum,
  and `ε`-quasiminimisers.

## Source correspondence

- `method.tex` (`arXiv:2403.14054v1`):
  - `\label{subsec:method-nn}`, `\label{eq:nn_manifold-span}`:
    `HiddenChain`, `HiddenParams`, `assembleANN`, `nnManifold`, `lastLayerSpace`,
    `lastLayerSpace_eq_span`, `nnManifold_eq_iUnion_lastLayerSpace`, `interpLastLayerSpace`,
    `interpManifold`, `interpManifold_eq_iUnion_interpLastLayerSpace`.
  - `\label{subsec:method-feinn}`, Remark 2.1: `feinnLoss`, `feinnInfLoss`,
    `feinnInfLoss_eq_sInf_interpManifold`, `IsFEINNMinimizer`, `IsFEINNQuasiminimiser`,
    `exists_feinnQuasiminimiser`, `tendsto_feinnLoss_of_quasiminimiser_seq`.

## Formalization Notes

None in Sections 2.3–2.4 (in equation `eq:feinn_quasimin`, `\argmin` over `\overline{\mathcal{N}_h}`
denotes the scalar infimum `\inf` / `\min` of the residual norm on `\overline{\mathcal{N}_h}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2403_14054

open NeuralNetwork

/-! ### 1. Feed-Forward Neural Networks and Last-Layer Vector Spaces (`subsec:method-nn`) -/

section NeuralNetworkSpaces

/-- Hidden-layer parameter chain `θ_{hl}` mapping `ℝ^d` to last-layer feature dimension `ℝ^l` across
hidden-layer widths `ws = [n₁, ..., n_{L-1}]`. -/
inductive HiddenChain : ℕ → ℕ → List ℕ → Type
  /-- Zero hidden layers (`L = 1`, `l = d`). -/
  | nil {d : ℕ} : HiddenChain d d []
  /-- Prepending a hidden affine layer `ℝ^d → ℝ^w` to a hidden chain `ℝ^w → ℝ^l` of widths `ws`. -/
  | cons {d w l : ℕ} {ws : List ℕ} (head : AffineLayer d w) (tail : HiddenChain w l ws) :
      HiddenChain d l (w :: ws)

/-- Bundled hidden-layer parameters `θ_{hl}` for a scalar-output feed-forward architecture with
input dimension `d` and hidden-layer widths `ws`. -/
structure HiddenParams (d : ℕ) (ws : List ℕ) where
  /-- Dimension `n_{L-1}` of the input to the final affine layer. -/
  lastDim : ℕ
  /-- Underlying chain of hidden-layer affine maps. -/
  chain : HiddenChain d lastDim ws

/-- Canonical zero-initialized hidden-layer parameters for any architecture `(d, ws)`. -/
def zeroHiddenParams : (d : ℕ) → (ws : List ℕ) → HiddenParams d ws
  | d, [] => ⟨d, .nil⟩
  | _, w :: ws =>
    let tail := zeroHiddenParams w ws
    ⟨tail.lastDim, .cons ⟨0, 0⟩ tail.chain⟩

instance instInhabitedHiddenParams (d : ℕ) (ws : List ℕ) : Inhabited (HiddenParams d ws) :=
  ⟨zeroHiddenParams d ws⟩

/-- Last-layer feature vector `(Fin d → ℝ) → (Fin l → ℝ)` computed by a `HiddenChain d l ws`
under scalar activation `ρ`. -/
def hiddenFeatures (ρ : ℝ → ℝ) :
    {d l : ℕ} → {ws : List ℕ} → HiddenChain d l ws → (Fin d → ℝ) → (Fin l → ℝ)
  | _, _, _, .nil, x => x
  | _, _, _, .cons head tail, x => hiddenFeatures ρ tail (multidimAct ρ (head.eval x))

@[simp]
lemma hiddenFeatures_nil {d : ℕ} (ρ : ℝ → ℝ) (x : Fin d → ℝ) :
    hiddenFeatures ρ (.nil : HiddenChain d d []) x = x := by rfl

@[simp]
lemma hiddenFeatures_cons {d w l : ℕ} {ws : List ℕ} (head : AffineLayer d w)
    (tail : HiddenChain w l ws) (ρ : ℝ → ℝ) (x : Fin d → ℝ) :
    hiddenFeatures ρ (.cons head tail) x =
      hiddenFeatures ρ tail (multidimAct ρ (head.eval x)) := by rfl

/-- Assemble a `HiddenChain d l ws` and last-layer affine map `AffineLayer l 1` into a canonical
`NeuralNetwork.ANNChain d 1`. -/
def assembleChain :
    {d l : ℕ} → {ws : List ℕ} → HiddenChain d l ws → AffineLayer l 1 → ANNChain d 1
  | _, _, _, .nil, L => .single L
  | _, _, _, .cons head tail, L => .cons head (assembleChain tail L)

@[simp]
lemma dims_assembleChain {d l : ℕ} {ws : List ℕ} (c_hl : HiddenChain d l ws)
    (θ_ll : AffineLayer l 1) :
    (assembleChain c_hl θ_ll).dims = d :: (ws ++ [1]) := by
  induction c_hl with
  | nil => rfl
  | cons _ _ ih =>
    change _ :: (assembleChain _ θ_ll).dims = _
    rw [ih]
    rfl

@[simp]
lemma realize_assembleChain {d l : ℕ} {ws : List ℕ} (c_hl : HiddenChain d l ws)
    (θ_ll : AffineLayer l 1) (ρ : ℝ → ℝ) (x : Fin d → ℝ) :
    (assembleChain c_hl θ_ll).realize ρ x = θ_ll.eval (hiddenFeatures ρ c_hl x) := by
  induction c_hl with
  | nil => rfl
  | cons head tail ih =>
    change (assembleChain tail θ_ll).realize ρ (multidimAct ρ (head.eval x)) = _
    rw [ih]
    rfl

/-- Assemble hidden-layer parameters `θ_{hl}` and last-layer parameters `θ_{ll}` into a bundled
`NeuralNetwork.ANN`. -/
def assembleANN {d : ℕ} {ws : List ℕ} (θ_hl : HiddenParams d ws)
    (θ_ll : AffineLayer θ_hl.lastDim 1) : ANN :=
  ⟨d, 1, assembleChain θ_hl.chain θ_ll⟩

@[simp]
lemma inDim_assembleANN {d : ℕ} {ws : List ℕ} (θ_hl : HiddenParams d ws)
    (θ_ll : AffineLayer θ_hl.lastDim 1) :
    (assembleANN θ_hl θ_ll).inDim = d := by rfl

@[simp]
lemma outDim_assembleANN {d : ℕ} {ws : List ℕ} (θ_hl : HiddenParams d ws)
    (θ_ll : AffineLayer θ_hl.lastDim 1) :
    (assembleANN θ_hl θ_ll).outDim = 1 := by rfl

@[simp]
lemma dims_assembleANN {d : ℕ} {ws : List ℕ} (θ_hl : HiddenParams d ws)
    (θ_ll : AffineLayer θ_hl.lastDim 1) :
    (assembleANN θ_hl θ_ll).dims = d :: (ws ++ [1]) :=
  dims_assembleChain θ_hl.chain θ_ll

@[simp]
lemma hiddenLength_assembleANN {d : ℕ} {ws : List ℕ} (θ_hl : HiddenParams d ws)
    (θ_ll : AffineLayer θ_hl.lastDim 1) :
    (assembleANN θ_hl θ_ll).hiddenLength = ws.length := by
  have hlen := congrArg List.length (dims_assembleANN θ_hl θ_ll)
  rw [ANN.length_dims] at hlen
  rw [ANN.hiddenLength_def]
  simp only [List.length_cons, List.length_append, List.length_nil] at hlen
  omega

/-- Scalar evaluation of a hidden/last-layer parameter pair `(θ_hl, θ_ll)` on `ℝ^d`. -/
def evalHiddenLast {d : ℕ} {ws : List ℕ} (ρ : ℝ → ℝ) (θ_hl : HiddenParams d ws)
    (θ_ll : AffineLayer θ_hl.lastDim 1) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (θ_ll.eval (hiddenFeatures ρ θ_hl.chain x.ofLp)) 0

lemma evalHiddenLast_def {d : ℕ} {ws : List ℕ} (ρ : ℝ → ℝ) (θ_hl : HiddenParams d ws)
    (θ_ll : AffineLayer θ_hl.lastDim 1) (x : EuclideanSpace ℝ (Fin d)) :
    evalHiddenLast ρ θ_hl θ_ll x = (θ_ll.eval (hiddenFeatures ρ θ_hl.chain x.ofLp)) 0 := by rfl

lemma realizeEuclidScalar_assembleANN {d : ℕ} {ws : List ℕ} (θ_hl : HiddenParams d ws)
    (θ_ll : AffineLayer θ_hl.lastDim 1) (ρ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (assembleANN θ_hl θ_ll).realizeEuclidScalar ρ
      (inDim_assembleANN θ_hl θ_ll) (outDim_assembleANN θ_hl θ_ll) x =
      evalHiddenLast ρ θ_hl θ_ll x := by
  change (assembleChain θ_hl.chain θ_ll).realize ρ x.ofLp 0 = _
  rw [realize_assembleChain, evalHiddenLast_def]

private lemma exists_decompose_chain {d : ℕ} {ws : List ℕ} :
    ∀ (c : ANNChain d 1), c.dims = d :: (ws ++ [1]) →
      ∃ (θ_hl : HiddenParams d ws) (θ_ll : AffineLayer θ_hl.lastDim 1),
        c = assembleChain θ_hl.chain θ_ll := by
  induction ws generalizing d with
  | nil =>
    intro c hc
    cases c with
    | single L => exact ⟨⟨d, .nil⟩, L, rfl⟩
    | cons head tail =>
      have hlen := congrArg List.length hc
      have ht := tail.two_le_length_dims
      simp only [ANNChain.dims_cons, List.length_cons, List.nil_append, List.length_nil] at hlen
      omega
  | cons w ws' ih =>
    intro c hc
    cases c with
    | single L =>
      have hlen := congrArg List.length hc
      simp only [ANNChain.dims_single, List.length_cons, List.length_append,
        List.length_nil] at hlen
      omega
    | @cons _ k _ head tail =>
      simp only [ANNChain.dims_cons, List.cons_append, List.cons.injEq] at hc
      have hk : k = w := by
        have hhead := tail.head_dims
        simp [hc.2] at hhead
        exact hhead.symm
      subst hk
      obtain ⟨tail_hl, θ_ll, rfl⟩ := ih tail hc.2
      exact ⟨⟨tail_hl.lastDim, .cons head tail_hl.chain⟩, θ_ll, rfl⟩

/-- Manifold `N` of all scalar neural network realizations `ℝ^d → ℝ` generated by `ANN` instances
with architecture `d :: ws ++ [1]` and activation `ρ`. -/
def nnManifold (d : ℕ) (ws : List ℕ) (ρ : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  { f | ∃ (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
      Φ.dims = d :: (ws ++ [1]) ∧ f = Φ.realizeEuclidScalar ρ hin hout }

lemma nnManifold_def (d : ℕ) (ws : List ℕ) (ρ : ℝ → ℝ) :
    nnManifold d ws ρ =
      { f | ∃ (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
          Φ.dims = d :: (ws ++ [1]) ∧ f = Φ.realizeEuclidScalar ρ hin hout } := by rfl

/-- Characterization of `nnManifold` via hidden-layer parameters `θ_{hl}` and last-layer maps
`θ_{ll}`. -/
theorem mem_nnManifold_iff {d : ℕ} {ws : List ℕ} {ρ : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ nnManifold d ws ρ ↔
      ∃ (θ_hl : HiddenParams d ws) (θ_ll : AffineLayer θ_hl.lastDim 1),
        f = evalHiddenLast ρ θ_hl θ_ll := by
  constructor
  · rintro ⟨⟨m, n, c⟩, hin, hout, hdims, hfeq⟩
    change m = d at hin
    change n = 1 at hout
    subst hin; subst hout
    obtain ⟨θ_hl, θ_ll, rfl⟩ := exists_decompose_chain c hdims
    refine ⟨θ_hl, θ_ll, ?_⟩
    ext x
    rw [hfeq]
    change (assembleChain θ_hl.chain θ_ll).realize ρ x.ofLp 0 = _
    rw [realize_assembleChain, evalHiddenLast_def]
  · rintro ⟨θ_hl, θ_ll, rfl⟩
    refine ⟨assembleANN θ_hl θ_ll, inDim_assembleANN θ_hl θ_ll, outDim_assembleANN θ_hl θ_ll,
      dims_assembleANN θ_hl θ_ll, ?_⟩
    ext x
    exact (realizeEuclidScalar_assembleANN θ_hl θ_ll ρ x).symm

/-- Linear map sending last-layer parameters `(w, b)` to the affine output combination
`x ↦ ∑ j, w j * ϕ_j(x) + b` of the hidden-layer features. -/
private def lastLayerEvalLinear {d : ℕ} {ws : List ℕ} (θ_hl : HiddenParams d ws) (ρ : ℝ → ℝ) :
    ((Fin θ_hl.lastDim → ℝ) × ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ) where
  toFun p x := ∑ j : Fin θ_hl.lastDim, p.1 j * hiddenFeatures ρ θ_hl.chain x.ofLp j + p.2
  map_add' p q := by
    ext x
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c p := by
    ext x
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_add, Finset.mul_sum, mul_assoc]

/-- Last-layer vector space `S(θ_{hl}) ≤ (ℝ^d → ℝ)` spanned by the hidden-layer output features
and the constant bias function `1`. -/
def lastLayerSpace {d : ℕ} {ws : List ℕ} (θ_hl : HiddenParams d ws) (ρ : ℝ → ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) :=
  LinearMap.range (lastLayerEvalLinear θ_hl ρ)

/-- Membership in `lastLayerSpace θ_hl ρ` is equivalent to choosing last-layer affine parameters
`θ_{ll} = (W_L, b_L)`. -/
@[simp]
theorem mem_lastLayerSpace_iff {d : ℕ} {ws : List ℕ} {θ_hl : HiddenParams d ws} {ρ : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ lastLayerSpace θ_hl ρ ↔
      ∃ θ_ll : AffineLayer θ_hl.lastDim 1, f = evalHiddenLast ρ θ_hl θ_ll := by
  constructor
  · rintro ⟨⟨w, b⟩, rfl⟩
    refine ⟨⟨Matrix.of fun _ j ↦ w j, fun _ ↦ b⟩, ?_⟩
    ext x
    simp [lastLayerEvalLinear, evalHiddenLast_def, AffineLayer.eval_apply, Matrix.mulVec,
      dotProduct]
  · rintro ⟨θ_ll, rfl⟩
    refine ⟨⟨fun j ↦ θ_ll.weight 0 j, θ_ll.bias 0⟩, ?_⟩
    ext x
    simp [lastLayerEvalLinear, evalHiddenLast_def, AffineLayer.eval_apply, Matrix.mulVec,
      dotProduct]

/-- `lastLayerSpace θ_hl ρ` equals the `ℝ`-linear span of the `θ_hl.lastDim` last-layer feature
functions together with the constant bias function `1`. -/
theorem lastLayerSpace_eq_span {d : ℕ} {ws : List ℕ} (θ_hl : HiddenParams d ws) (ρ : ℝ → ℝ) :
    lastLayerSpace θ_hl ρ =
      Submodule.span ℝ
        (Set.range (fun (j : Fin θ_hl.lastDim) (x : EuclideanSpace ℝ (Fin d)) ↦
            hiddenFeatures ρ θ_hl.chain x.ofLp j) ∪
          {fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)}) := by
  apply le_antisymm
  · rintro _ ⟨⟨w, b⟩, rfl⟩
    have hsum :
        (fun x : EuclideanSpace ℝ (Fin d) ↦
          ∑ j : Fin θ_hl.lastDim, w j * hiddenFeatures ρ θ_hl.chain x.ofLp j) ∈
        Submodule.span ℝ
          (Set.range (fun (j : Fin θ_hl.lastDim) (x : EuclideanSpace ℝ (Fin d)) ↦
              hiddenFeatures ρ θ_hl.chain x.ofLp j) ∪
            {fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)}) := by
      have hfn :
          (fun x : EuclideanSpace ℝ (Fin d) ↦
            ∑ j : Fin θ_hl.lastDim, w j * hiddenFeatures ρ θ_hl.chain x.ofLp j) =
          ∑ j : Fin θ_hl.lastDim,
            w j • (fun x : EuclideanSpace ℝ (Fin d) ↦ hiddenFeatures ρ θ_hl.chain x.ofLp j) := by
        ext x; simp
      rw [hfn]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (w j)
        (Submodule.subset_span (Set.mem_union_left _ ⟨j, rfl⟩))
    have hconst :
        (fun _ : EuclideanSpace ℝ (Fin d) ↦ b) ∈
        Submodule.span ℝ
          (Set.range (fun (j : Fin θ_hl.lastDim) (x : EuclideanSpace ℝ (Fin d)) ↦
              hiddenFeatures ρ θ_hl.chain x.ofLp j) ∪
            {fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)}) := by
      have hb : (fun _ : EuclideanSpace ℝ (Fin d) ↦ b) =
          b • (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) := by ext; simp
      rw [hb]
      exact Submodule.smul_mem _ b (Submodule.subset_span (Set.mem_union_right _ rfl))
    exact Submodule.add_mem _ hsum hconst
  · rw [Submodule.span_le]
    rintro f (⟨j, rfl⟩ | rfl)
    · classical
      refine ⟨⟨Pi.single j 1, 0⟩, ?_⟩
      ext x
      simp [lastLayerEvalLinear, Pi.single_apply]
    · refine ⟨⟨0, 1⟩, ?_⟩
      ext x
      simp [lastLayerEvalLinear]

/-- The neural network realization manifold `N` equals the union of all last-layer vector spaces
`S(θ_{hl})`. -/
theorem nnManifold_eq_iUnion_lastLayerSpace (d : ℕ) (ws : List ℕ) (ρ : ℝ → ℝ) :
    nnManifold d ws ρ = ⋃ θ_hl : HiddenParams d ws, (lastLayerSpace θ_hl ρ : Set _) := by
  ext f
  simp [mem_nnManifold_iff, mem_lastLayerSpace_iff]

/-- The zero function belongs to `nnManifold d ws ρ`. -/
theorem zero_mem_nnManifold (d : ℕ) (ws : List ℕ) (ρ : ℝ → ℝ) :
    (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ nnManifold d ws ρ := by
  rw [nnManifold_eq_iUnion_lastLayerSpace]
  exact Set.mem_iUnion.mpr ⟨default, (lastLayerSpace default ρ).zero_mem⟩

/-- Every neural network manifold `nnManifold d ws ρ` is nonempty. -/
theorem nnManifold_nonempty (d : ℕ) (ws : List ℕ) (ρ : ℝ → ℝ) :
    (nnManifold d ws ρ).Nonempty :=
  ⟨0, zero_mem_nnManifold d ws ρ⟩

/-- Because each `lastLayerSpace θ_hl ρ` is a linear subspace, `nnManifold d ws ρ` is closed under
scalar multiplication. -/
theorem smul_mem_nnManifold {d : ℕ} {ws : List ℕ} {ρ : ℝ → ℝ} (c : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ nnManifold d ws ρ) :
    c • f ∈ nnManifold d ws ρ := by
  rw [nnManifold_eq_iUnion_lastLayerSpace] at hf ⊢
  rcases Set.mem_iUnion.mp hf with ⟨θ_hl, hf_mem⟩
  exact Set.mem_iUnion.mpr ⟨θ_hl, (lastLayerSpace θ_hl ρ).smul_mem c hf_mem⟩

end NeuralNetworkSpaces

/-! ### 2. Interpolated Spaces, FEINN Loss, and Quasiminimisers (`subsec:method-feinn`) -/

section InterpAlgebraic

variable {U : Type*} [AddCommGroup U] [Module ℝ U]

/-- Last-layer interpolated finite element subspace `S_h(θ_{hl}) = π_h(S(θ_{hl})) ≤ U`. -/
def interpLastLayerSpace {d : ℕ} {ws : List ℕ} (θ_hl : HiddenParams d ws) (ρ : ℝ → ℝ)
    (π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U) : Submodule ℝ U :=
  (lastLayerSpace θ_hl ρ).map π_h

lemma interpLastLayerSpace_def {d : ℕ} {ws : List ℕ} (θ_hl : HiddenParams d ws) (ρ : ℝ → ℝ)
    (π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U) :
    interpLastLayerSpace θ_hl ρ π_h = (lastLayerSpace θ_hl ρ).map π_h := by rfl

@[simp]
lemma mem_interpLastLayerSpace_iff {d : ℕ} {ws : List ℕ} {θ_hl : HiddenParams d ws} {ρ : ℝ → ℝ}
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U} {w_h : U} :
    w_h ∈ interpLastLayerSpace θ_hl ρ π_h ↔
      ∃ w ∈ lastLayerSpace θ_hl ρ, π_h w = w_h := by rfl

/-- Every interpolated last-layer space `S_h(θ_{hl})` is a linear subspace of `U_h` when `π_h`
maps into `U_h`. -/
theorem interpLastLayerSpace_le {d : ℕ} {ws : List ℕ} (θ_hl : HiddenParams d ws) (ρ : ℝ → ℝ)
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U} {U_h : Submodule ℝ U}
    (hπ : ∀ f, π_h f ∈ U_h) :
    interpLastLayerSpace θ_hl ρ π_h ≤ U_h := by
  rintro _ ⟨w, _, rfl⟩
  exact hπ w

/-- Interpolated neural network manifold `N_h = { π_h(v) : v ∈ N } ⊆ U`. -/
def interpManifold (d : ℕ) (ws : List ℕ) (ρ : ℝ → ℝ)
    (π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U) : Set U :=
  π_h '' nnManifold d ws ρ

lemma interpManifold_def (d : ℕ) (ws : List ℕ) (ρ : ℝ → ℝ)
    (π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U) :
    interpManifold d ws ρ π_h = π_h '' nnManifold d ws ρ := by rfl

@[simp]
lemma mem_interpManifold_iff {d : ℕ} {ws : List ℕ} {ρ : ℝ → ℝ}
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U} {w_h : U} :
    w_h ∈ interpManifold d ws ρ π_h ↔ ∃ w ∈ nnManifold d ws ρ, π_h w = w_h := by rfl

/-- The interpolated manifold `N_h` equals the union of all interpolated last-layer subspaces
`S_h(θ_{hl})`. -/
theorem interpManifold_eq_iUnion_interpLastLayerSpace (d : ℕ) (ws : List ℕ) (ρ : ℝ → ℝ)
    (π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U) :
    interpManifold d ws ρ π_h =
      ⋃ θ_hl : HiddenParams d ws, (interpLastLayerSpace θ_hl ρ π_h : Set U) := by
  rw [interpManifold_def, nnManifold_eq_iUnion_lastLayerSpace, Set.image_iUnion]
  rfl

/-- `0 ∈ interpManifold d ws ρ π_h`. -/
theorem zero_mem_interpManifold (d : ℕ) (ws : List ℕ) (ρ : ℝ → ℝ)
    (π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U) :
    (0 : U) ∈ interpManifold d ws ρ π_h :=
  ⟨0, zero_mem_nnManifold d ws ρ, map_zero π_h⟩

/-- `interpManifold d ws ρ π_h` is nonempty. -/
theorem interpManifold_nonempty (d : ℕ) (ws : List ℕ) (ρ : ℝ → ℝ)
    (π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U) :
    (interpManifold d ws ρ π_h).Nonempty :=
  ⟨0, zero_mem_interpManifold d ws ρ π_h⟩

/-- `interpManifold d ws ρ π_h` is closed under scalar multiplication. -/
theorem smul_mem_interpManifold {d : ℕ} {ws : List ℕ} {ρ : ℝ → ℝ}
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U} (c : ℝ) {w_h : U}
    (hw : w_h ∈ interpManifold d ws ρ π_h) :
    c • w_h ∈ interpManifold d ws ρ π_h := by
  rcases hw with ⟨w, hw, rfl⟩
  exact ⟨c • w, smul_mem_nnManifold c hw, map_smul π_h c w⟩

end InterpAlgebraic

section InterpClosure

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- When `π_h` lands in a complete subspace `U_h ≤ U`, both `interpManifold` and its closure lie
inside `U_h`. -/
theorem closure_interpManifold_subset {d : ℕ} {ws : List ℕ} {ρ : ℝ → ℝ}
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U} {U_h : Submodule ℝ U}
    [CompleteSpace U_h] (hπ : ∀ f, π_h f ∈ U_h) :
    closure (interpManifold d ws ρ π_h) ⊆ (U_h : Set U) := by
  have hclosed : IsClosed (U_h : Set U) :=
    (completeSpace_coe_iff_isComplete.mp ‹CompleteSpace U_h›).isClosed
  refine closure_minimal ?_ hclosed
  rintro _ ⟨w, _, rfl⟩
  exact hπ w

end InterpClosure

section FEINN

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Preconditioned / dual-norm FEINN loss `L(w) = ‖B_h⁻¹ R_h(π_h(w))‖_U = ‖R_h(π_h(w))‖_{V_h'}`. -/
def feinnLoss (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U) (V_h : Submodule ℝ U)
    [CompleteSpace V_h] {d : ℕ} (π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U)
    (w : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ‖rieszResidual B ℓbar V_h (π_h w)‖

lemma feinnLoss_def (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U) (V_h : Submodule ℝ U)
    [CompleteSpace V_h] {d : ℕ} (π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U)
    (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    feinnLoss B ℓbar V_h π_h w = ‖rieszResidual B ℓbar V_h (π_h w)‖ := by rfl

@[simp]
lemma feinnLoss_eq_dual_norm (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U)
    (V_h : Submodule ℝ U) [CompleteSpace V_h] {d : ℕ}
    (π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U) (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    feinnLoss B ℓbar V_h π_h w = ‖feResidual B ℓbar V_h (π_h w)‖ :=
  norm_rieszResidual_eq_norm_feResidual B ℓbar V_h (π_h w)

/-- Infimum of the discrete residual norm over the closure `closure N_h` in `U`. -/
def feinnInfLoss (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U) (V_h : Submodule ℝ U)
    [CompleteSpace V_h] (d : ℕ) (ws : List ℕ) (ρ : ℝ → ℝ)
    (π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U) : ℝ :=
  sInf ((fun w_h : U ↦ ‖rieszResidual B ℓbar V_h w_h‖) '' closure (interpManifold d ws ρ π_h))

lemma feinnInfLoss_def (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U) (V_h : Submodule ℝ U)
    [CompleteSpace V_h] (d : ℕ) (ws : List ℕ) (ρ : ℝ → ℝ)
    (π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U) :
    feinnInfLoss B ℓbar V_h d ws ρ π_h =
      sInf ((fun w_h : U ↦ ‖rieszResidual B ℓbar V_h w_h‖) ''
        closure (interpManifold d ws ρ π_h)) := by rfl

/-- Because `w_h ↦ ‖r_h(w_h)‖_U` is continuous on `U`, its infimum over `closure N_h` coincides
with its infimum over `N_h`. -/
theorem feinnInfLoss_eq_sInf_interpManifold (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U)
    (V_h : Submodule ℝ U) [CompleteSpace V_h] (d : ℕ) (ws : List ℕ) (ρ : ℝ → ℝ)
    (π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U) :
    feinnInfLoss B ℓbar V_h d ws ρ π_h =
      sInf ((fun w_h : U ↦ ‖rieszResidual B ℓbar V_h w_h‖) '' interpManifold d ws ρ π_h) := by
  let S := interpManifold d ws ρ π_h
  let g : U → ℝ := fun w_h ↦ ‖feResidual B ℓbar V_h w_h‖
  have hg_eq : (fun w_h : U ↦ ‖rieszResidual B ℓbar V_h w_h‖) = g := by
    ext w_h; exact norm_rieszResidual_eq_norm_feResidual B ℓbar V_h w_h
  rw [feinnInfLoss_def, hg_eq]
  have hcont : Continuous g :=
    continuous_norm.comp (continuous_feResidual B ℓbar V_h)
  have hne : S.Nonempty := interpManifold_nonempty d ws ρ π_h
  have hbdd : BddBelow (g '' closure S) := ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩
  apply le_antisymm
  · exact csInf_le_csInf hbdd (hne.image g) (Set.image_mono subset_closure)
  · refine le_csInf (hne.closure.image g) ?_
    rintro _ ⟨w_h, hw_h, rfl⟩
    have hsub : g '' closure S ⊆ closure (g '' S) := image_closure_subset_closure_image hcont
    have hmem : g w_h ∈ closure (g '' S) := hsub ⟨w_h, hw_h, rfl⟩
    have hlow : ∀ y ∈ g '' S, sInf (g '' S) ≤ y := fun y hy ↦
      csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ hy
    exact mem_closure_iff_seq_limit.mp hmem |>.elim fun seq ⟨hseq, hlim⟩ ↦
      ge_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ hlow _ (hseq n))

/-- Global FEINN minimiser: `u_N ∈ N` attains the infimum loss on `closure N_h`. -/
def IsFEINNMinimizer (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U) (V_h : Submodule ℝ U)
    [CompleteSpace V_h] (d : ℕ) (ws : List ℕ) (ρ : ℝ → ℝ)
    (π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U)
    (u_N : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  u_N ∈ nnManifold d ws ρ ∧
    feinnLoss B ℓbar V_h π_h u_N = feinnInfLoss B ℓbar V_h d ws ρ π_h

@[simp]
lemma isFEINNMinimizer_iff {B : U →L[ℝ] U →L[ℝ] ℝ} {ℓbar : StrongDual ℝ U}
    {V_h : Submodule ℝ U} [CompleteSpace V_h] {d : ℕ} {ws : List ℕ} {ρ : ℝ → ℝ}
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U} {u_N : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsFEINNMinimizer B ℓbar V_h d ws ρ π_h u_N ↔
      u_N ∈ nnManifold d ws ρ ∧
        feinnLoss B ℓbar V_h π_h u_N = feinnInfLoss B ℓbar V_h d ws ρ π_h := by rfl

/-- `ε`-quasiminimiser of the FEINN problem: `u_{N,ε} ∈ N` whose interpolated residual norm exceeds
the closure infimum by at most `ε`. -/
def IsFEINNQuasiminimiser (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U)
    (V_h : Submodule ℝ U) [CompleteSpace V_h] (d : ℕ) (ws : List ℕ) (ρ : ℝ → ℝ)
    (π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U) (ε : ℝ)
    (u_N : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  u_N ∈ nnManifold d ws ρ ∧
    feinnLoss B ℓbar V_h π_h u_N ≤ feinnInfLoss B ℓbar V_h d ws ρ π_h + ε

lemma isFEINNQuasiminimiser_def (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U)
    (V_h : Submodule ℝ U) [CompleteSpace V_h] (d : ℕ) (ws : List ℕ) (ρ : ℝ → ℝ)
    (π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U) (ε : ℝ)
    (u_N : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsFEINNQuasiminimiser B ℓbar V_h d ws ρ π_h ε u_N =
      (u_N ∈ nnManifold d ws ρ ∧
        feinnLoss B ℓbar V_h π_h u_N ≤ feinnInfLoss B ℓbar V_h d ws ρ π_h + ε) := by rfl

@[simp]
lemma isFEINNQuasiminimiser_iff {B : U →L[ℝ] U →L[ℝ] ℝ} {ℓbar : StrongDual ℝ U}
    {V_h : Submodule ℝ U} [CompleteSpace V_h] {d : ℕ} {ws : List ℕ} {ρ : ℝ → ℝ}
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U} {ε : ℝ}
    {u_N : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsFEINNQuasiminimiser B ℓbar V_h d ws ρ π_h ε u_N ↔
      u_N ∈ nnManifold d ws ρ ∧
        feinnLoss B ℓbar V_h π_h u_N ≤ feinnInfLoss B ℓbar V_h d ws ρ π_h + ε := by rfl

/-- Every FEINN realization has loss at least `feinnInfLoss`. -/
theorem feinnInfLoss_le_feinnLoss (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U)
    (V_h : Submodule ℝ U) [CompleteSpace V_h] {d : ℕ} {ws : List ℕ} {ρ : ℝ → ℝ}
    (π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U) {u_N : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u_N ∈ nnManifold d ws ρ) :
    feinnInfLoss B ℓbar V_h d ws ρ π_h ≤ feinnLoss B ℓbar V_h π_h u_N := by
  rw [feinnInfLoss_eq_sInf_interpManifold, feinnLoss_def]
  exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨π_h u_N, ⟨u_N, hu, rfl⟩, rfl⟩

/-- For every tolerance `ε > 0`, an `ε`-quasiminimiser exists in `nnManifold d ws ρ`. -/
theorem exists_feinnQuasiminimiser (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U)
    (V_h : Submodule ℝ U) [CompleteSpace V_h] (d : ℕ) (ws : List ℕ) (ρ : ℝ → ℝ)
    (π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U) {ε : ℝ} (hε : 0 < ε) :
    ∃ u_N, IsFEINNQuasiminimiser B ℓbar V_h d ws ρ π_h ε u_N := by
  have hne : ((fun w_h : U ↦ ‖rieszResidual B ℓbar V_h w_h‖) ''
      interpManifold d ws ρ π_h).Nonempty :=
    (interpManifold_nonempty d ws ρ π_h).image _
  obtain ⟨_, ⟨w_h, ⟨u_N, hu_N, rfl⟩, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
  refine ⟨u_N, hu_N, ?_⟩
  rw [feinnInfLoss_eq_sInf_interpManifold, feinnLoss_def]
  exact hlt.le

/-- Any sequence of `ε_k`-quasiminimisers with `ε_k → 0` has FEINN losses converging to
`feinnInfLoss`. -/
theorem tendsto_feinnLoss_of_quasiminimiser_seq (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U)
    (V_h : Submodule ℝ U) [CompleteSpace V_h] (d : ℕ) (ws : List ℕ) (ρ : ℝ → ℝ)
    (π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U) {ε : ℕ → ℝ}
    {u_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : ∀ k, IsFEINNQuasiminimiser B ℓbar V_h d ws ρ π_h (ε k) (u_seq k))
    (hε : Filter.Tendsto ε Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ feinnLoss B ℓbar V_h π_h (u_seq k)) Filter.atTop
      (nhds (feinnInfLoss B ℓbar V_h d ws ρ π_h)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun k ↦ feinnInfLoss_le_feinnLoss B ℓbar V_h π_h (hq k).1)
    (fun k ↦ (hq k).2)
  simpa using tendsto_const_nhds.add hε

end FEINN

end Papers.arxiv_2403_14054
