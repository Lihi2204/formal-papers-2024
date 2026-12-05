module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kola Ayonrinde, Michael T. Pearce, Lee
   Sharkey, "Interpretability as Compression: Reconsidering SAE Explanations of Neural
   Activations with MDL-SAEs", arXiv:2410.11179 (v1), https://arxiv.org/abs/2410.11179. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# MDL-SAE Communication Framework, Independent Additivity, and Sparsity–Width Bounds

Formalization of the two-part Minimal Description Length (MDL) communication framework for
sparse autoencoders (SAEs), the independent additivity criterion for interpretable decoders
(linear, directed-tree, and group-sparse linear-subspace decoders versus nonlinear decoders),
product-distribution Shannon entropy decomposition, and the combinatorial versus logarithmic
sparsity–width description length trade-offs.

## Main declarations

- `SparseAutoencoder`, `SparseAutoencoder.reconstruct`, `SparseAutoencoder.descriptionLength`,
  `SparseAutoencoder.inputDescriptionLength`, `SparseAutoencoder.WithinTolerance`,
  `minimalDescriptionLength`, `IsEpsMDLOptimal`, `minimalDescriptionLength_le`,
  `isEpsMDLOptimal_iff_le`.
- `IsIndependentlyAdditive`, `IsIndependentlyAdditive.sum`, `IsApproxIndependentlyAdditive`,
  `linearMap_isIndependentlyAdditive`, `linearMap_isApproxIndependentlyAdditive`.
- `DirectedTreeDecoder`, `DirectedTreeDecoder.IsValidActivation`, `DirectedTreeDecoder.decode`,
  `DirectedTreeDecoder.decode_add_of_disjointSupport`,
  `DirectedTreeDecoder.isIndependentlyAdditive_of_linear`,
  `DirectedTreeDecoder.condCodeLength`, `DirectedTreeDecoder.condCodeLength_le_uncond`.
- `SubspaceBlockDecoder`, `SubspaceBlockDecoder.decode`,
  `SubspaceBlockDecoder.isIndependentlyAdditive`,
  `exists_nonlinear_not_independentlyAdditive`, `productPMF_entropyBase2_eq_sum`.
- `sparsityWidthUpperBound`, `exactCombinatorialCodeLength`, `denseCodeLength`,
  `exactCombinatorialCodeLength_le_sparsityWidthUpperBound`, `gpt2_sae_lt_dense`,
  `gpt2_sae_lt_onehot`, `gpt2_onehot_exact_lt_dense`, `gpt2_onehot_unweighted_log_gt`,
  `exampleEuclideanLinearSAE`, `exampleEuclideanLinearSAE_isIndependentlyAdditive`,
  `exampleEuclideanLinearSAE_isEpsMDLOptimal`.

## Source correspondence

In `main.tex` (`arXiv:2410.11179v1`):
- Section 2 (`\label{sec:explanations}`, lines 108–145): two-part communication protocol,
  description length $DL = |z|_{\mathrm{bits}} + |\mathrm{Dec}|_{\mathrm{bits}}$, minimal
  description length $\mathrm{MDL}_\varepsilon(x)$, and $\varepsilon$-MDL-optimality.
- Section 3 (`\label{fig:architectures}`, lines 151–201): independent additivity, linear
  decoders, directed-tree decoders, group-sparse linear-subspace decoders, nonlinear decoder
  entanglement counterexample, and independent product entropy decomposition.
- Section 4 (lines 206–228): sparsity–width upper bound $L_0(B + \log_2 D)$, combinatorial
  subset code length $\log_2 \binom{D}{L_0} + L_0 B$, and GPT-2 hyperparameter regime bounds.

## Formalization Notes

In Section 4 (line 225 of `main.tex`), the one-hot extreme for GPT-2 ($L_0 = 1$,
$D = 50{,}257^{128}$, $B = 7$) is evaluated as $DL = 13{,}993$ bits per token by multiplying
$\log_2 D$ by $B = 7$ rather than $L_0 = 1$; under the paper's formula $L_0(B + \log_2 D)$,
the exact value is $7 + 128 \log_2(50{,}257) \approx 2{,}006 < 5{,}376$, so the qualitative
ordering $1{,}405 < 2{,}006 < 5{,}376$ between the SAE, one-hot, and dense codes remains valid.
-/

public section

namespace Papers.arxiv_2410_11179

/-! ### Two-Part SAE Communication and Minimal Description Length -/

/-- A sparse autoencoder viewed as a two-part communication scheme between an input space `X` and a
latent code space `Z`, equipped with a code bit-length function `codeBits` and a fixed decoder
description cost `decoderBits`. -/
@[ext]
structure SparseAutoencoder (X Z : Type*) where
  /-- Encoder mapping inputs to latent feature activations. -/
  encode : X → Z
  /-- Decoder mapping latent feature activations back to the input space. -/
  decode : Z → X
  /-- Number of bits required to transmit a latent code vector. -/
  codeBits : Z → ℝ
  /-- Number of bits required to specify the decoder itself. -/
  decoderBits : ℝ

/-- Reconstruct an input `x` by encoding to latent space and decoding back to `X`. -/
@[expose] def SparseAutoencoder.reconstruct {X Z : Type*} (sae : SparseAutoencoder X Z)
    (x : X) : X :=
  sae.decode (sae.encode x)

theorem SparseAutoencoder.reconstruct_def {X Z : Type*} (sae : SparseAutoencoder X Z) :
    sae.reconstruct = fun x ↦ sae.decode (sae.encode x) :=
  rfl

@[simp, grind =]
theorem SparseAutoencoder.reconstruct_apply {X Z : Type*} (sae : SparseAutoencoder X Z) (x : X) :
    sae.reconstruct x = sae.decode (sae.encode x) :=
  rfl

/-- Two-part description length `|z|_bits + |Dec|_bits` of a latent code `z` under `sae`. -/
@[expose] def SparseAutoencoder.descriptionLength {X Z : Type*} (sae : SparseAutoencoder X Z)
    (z : Z) : ℝ :=
  sae.codeBits z + sae.decoderBits

theorem SparseAutoencoder.descriptionLength_def {X Z : Type*} (sae : SparseAutoencoder X Z) :
    sae.descriptionLength = fun z ↦ sae.codeBits z + sae.decoderBits :=
  rfl

@[simp, grind =]
theorem SparseAutoencoder.descriptionLength_apply {X Z : Type*} (sae : SparseAutoencoder X Z)
    (z : Z) : sae.descriptionLength z = sae.codeBits z + sae.decoderBits :=
  rfl

/-- Two-part description length of the explanation assigned to input `x` by `sae`. -/
@[expose] def SparseAutoencoder.inputDescriptionLength {X Z : Type*}
    (sae : SparseAutoencoder X Z) (x : X) : ℝ :=
  sae.descriptionLength (sae.encode x)

theorem SparseAutoencoder.inputDescriptionLength_def {X Z : Type*}
    (sae : SparseAutoencoder X Z) :
    sae.inputDescriptionLength = fun x ↦ sae.descriptionLength (sae.encode x) :=
  rfl

@[simp, grind =]
theorem SparseAutoencoder.inputDescriptionLength_apply {X Z : Type*}
    (sae : SparseAutoencoder X Z) (x : X) :
    sae.inputDescriptionLength x = sae.codeBits (sae.encode x) + sae.decoderBits :=
  rfl

/-- Reconstruction fidelity predicate asserting that `sae` reconstructs `x` within strict loss
tolerance `ε` under `loss`. -/
@[expose] def SparseAutoencoder.WithinTolerance {X Z : Type*} (sae : SparseAutoencoder X Z)
    (loss : X → X → ℝ) (ε : ℝ) (x : X) : Prop :=
  loss x (sae.reconstruct x) < ε

theorem SparseAutoencoder.withinTolerance_def {X Z : Type*} (sae : SparseAutoencoder X Z)
    (loss : X → X → ℝ) (ε : ℝ) :
    sae.WithinTolerance loss ε = fun x ↦ loss x (sae.reconstruct x) < ε :=
  rfl

@[simp, grind =]
theorem SparseAutoencoder.withinTolerance_iff {X Z : Type*} (sae : SparseAutoencoder X Z)
    (loss : X → X → ℝ) (ε : ℝ) (x : X) :
    sae.WithinTolerance loss ε x ↔ loss x (sae.reconstruct x) < ε :=
  Iff.rfl

/-- Minimal description length `MDL_ε(x)` over a family of sparse autoencoders achieving
reconstruction loss strictly below `ε` on `x`. -/
@[expose] noncomputable def minimalDescriptionLength {X Z : Type*}
    (family : Set (SparseAutoencoder X Z)) (loss : X → X → ℝ) (ε : ℝ) (x : X) : ℝ :=
  sInf { d : ℝ | ∃ sae ∈ family, sae.WithinTolerance loss ε x ∧ sae.inputDescriptionLength x = d }

theorem minimalDescriptionLength_def {X Z : Type*} (family : Set (SparseAutoencoder X Z))
    (loss : X → X → ℝ) (ε : ℝ) (x : X) :
    minimalDescriptionLength family loss ε x =
      sInf { d : ℝ | ∃ sae ∈ family, sae.WithinTolerance loss ε x ∧
        sae.inputDescriptionLength x = d } :=
  rfl

/-- An autoencoder `sae` in `family` is `ε`-MDL-optimal for input `x` if it satisfies the
tolerance constraint `loss x (sae.reconstruct x) < ε` and attains `minimalDescriptionLength`. -/
@[expose] def IsEpsMDLOptimal {X Z : Type*} (family : Set (SparseAutoencoder X Z))
    (loss : X → X → ℝ) (ε : ℝ) (x : X) (sae : SparseAutoencoder X Z) : Prop :=
  sae ∈ family ∧ sae.WithinTolerance loss ε x ∧
    sae.inputDescriptionLength x = minimalDescriptionLength family loss ε x

theorem isEpsMDLOptimal_def {X Z : Type*} (family : Set (SparseAutoencoder X Z))
    (loss : X → X → ℝ) (ε : ℝ) (x : X) (sae : SparseAutoencoder X Z) :
    IsEpsMDLOptimal family loss ε x sae =
      (sae ∈ family ∧ sae.WithinTolerance loss ε x ∧
        sae.inputDescriptionLength x = minimalDescriptionLength family loss ε x) :=
  rfl

@[simp, grind =]
theorem isEpsMDLOptimal_iff {X Z : Type*} (family : Set (SparseAutoencoder X Z))
    (loss : X → X → ℝ) (ε : ℝ) (x : X) (sae : SparseAutoencoder X Z) :
    IsEpsMDLOptimal family loss ε x sae ↔
      sae ∈ family ∧ sae.WithinTolerance loss ε x ∧
        sae.inputDescriptionLength x = minimalDescriptionLength family loss ε x :=
  Iff.rfl

/-- Any feasible sparse autoencoder in `family` meeting tolerance `ε` on `x` upper-bounds the
minimal description length whenever the feasible description lengths are bounded below. -/
theorem minimalDescriptionLength_le {X Z : Type*} {family : Set (SparseAutoencoder X Z)}
    {loss : X → X → ℝ} {ε : ℝ} {x : X} {sae : SparseAutoencoder X Z}
    (hbdd : BddBelow { d : ℝ | ∃ sae' ∈ family, sae'.WithinTolerance loss ε x ∧
      sae'.inputDescriptionLength x = d })
    (hmem : sae ∈ family) (htol : sae.WithinTolerance loss ε x) :
    minimalDescriptionLength family loss ε x ≤ sae.inputDescriptionLength x :=
  csInf_le hbdd ⟨sae, hmem, htol, rfl⟩

/-- Under a lower bound on feasible description lengths, a feasible autoencoder `sae` is
`ε`-MDL-optimal for `x` if and only if its description length on `x` is minimal among all
feasible autoencoders in `family`. -/
theorem isEpsMDLOptimal_iff_le {X Z : Type*} {family : Set (SparseAutoencoder X Z)}
    {loss : X → X → ℝ} {ε : ℝ} {x : X} {sae : SparseAutoencoder X Z}
    (hbdd : BddBelow { d : ℝ | ∃ sae' ∈ family, sae'.WithinTolerance loss ε x ∧
      sae'.inputDescriptionLength x = d })
    (hmem : sae ∈ family) (htol : sae.WithinTolerance loss ε x) :
    IsEpsMDLOptimal family loss ε x sae ↔
      ∀ sae' ∈ family, sae'.WithinTolerance loss ε x →
        sae.inputDescriptionLength x ≤ sae'.inputDescriptionLength x := by
  refine ⟨fun h sae' hmem' htol' ↦ ?_, fun hmin ↦ ⟨hmem, htol, le_antisymm ?_ ?_⟩⟩
  · rw [h.2.2]
    exact minimalDescriptionLength_le hbdd hmem' htol'
  · exact le_csInf ⟨sae.inputDescriptionLength x, sae, hmem, htol, rfl⟩
      (by rintro d ⟨sae', hmem', htol', rfl⟩; exact hmin sae' hmem' htol')
  · exact minimalDescriptionLength_le hbdd hmem htol

/-! ### Independent Additivity and Decoder Architectures -/

/-- A decoder `decode : Z → X` satisfies independent additivity if it maps the zero activation to
zero and commutes with binary addition of latent feature vectors. -/
@[expose] def IsIndependentlyAdditive {Z X : Type*} [AddCommMonoid Z] [AddCommMonoid X]
    (decode : Z → X) : Prop :=
  decode 0 = 0 ∧ ∀ z₁ z₂ : Z, decode (z₁ + z₂) = decode z₁ + decode z₂

theorem isIndependentlyAdditive_def {Z X : Type*} [AddCommMonoid Z] [AddCommMonoid X]
    (decode : Z → X) :
    IsIndependentlyAdditive decode =
      (decode 0 = 0 ∧ ∀ z₁ z₂ : Z, decode (z₁ + z₂) = decode z₁ + decode z₂) :=
  rfl

@[simp, grind =]
theorem isIndependentlyAdditive_iff {Z X : Type*} [AddCommMonoid Z] [AddCommMonoid X]
    (decode : Z → X) :
    IsIndependentlyAdditive decode ↔
      decode 0 = 0 ∧ ∀ z₁ z₂ : Z, decode (z₁ + z₂) = decode z₁ + decode z₂ :=
  Iff.rfl

/-- An independently additive decoder distributes over arbitrary finite sums of feature
activations. -/
theorem IsIndependentlyAdditive.sum {Z X : Type*} [AddCommMonoid Z] [AddCommMonoid X]
    {decode : Z → X} (h : IsIndependentlyAdditive decode) {ι : Type*} (s : Finset ι)
    (z : ι → Z) :
    decode (∑ i ∈ s, z i) = ∑ i ∈ s, decode (z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.1]
  | @insert a s ha ih => simp [Finset.sum_insert ha, h.2, ih]

universe u in
/-- Approximate independent additivity with tolerance `δ`: for every finite family of latent
activations, the decoder output on the sum differs in norm from the sum of individual decoded
outputs by at most `δ`. -/
@[expose] def IsApproxIndependentlyAdditive {Z X : Type*} [AddCommMonoid Z]
    [SeminormedAddCommGroup X] (decode : Z → X) (δ : ℝ) : Prop :=
  ∀ {ι : Type u} (s : Finset ι) (z : ι → Z),
    ‖decode (∑ i ∈ s, z i) - ∑ i ∈ s, decode (z i)‖ ≤ δ

universe u in
theorem isApproxIndependentlyAdditive_def {Z X : Type*} [AddCommMonoid Z]
    [SeminormedAddCommGroup X] (decode : Z → X) (δ : ℝ) :
    IsApproxIndependentlyAdditive.{u} decode δ =
      (∀ {ι : Type u} (s : Finset ι) (z : ι → Z),
        ‖decode (∑ i ∈ s, z i) - ∑ i ∈ s, decode (z i)‖ ≤ δ) :=
  rfl

/-- Every linear decoder is independently additive. -/
theorem linearMap_isIndependentlyAdditive {R Z X : Type*} [Semiring R] [AddCommMonoid Z]
    [AddCommMonoid X] [Module R Z] [Module R X] (f : Z →ₗ[R] X) :
    IsIndependentlyAdditive f :=
  ⟨map_zero f, map_add f⟩

/-- Every linear decoder is approximately independently additive for every non-negative error
bound `δ ≥ 0`. -/
theorem linearMap_isApproxIndependentlyAdditive {R Z X : Type*} [Semiring R] [AddCommMonoid Z]
    [SeminormedAddCommGroup X] [Module R Z] [Module R X] (f : Z →ₗ[R] X) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    IsApproxIndependentlyAdditive f δ := by
  intro ι s z
  rw [(linearMap_isIndependentlyAdditive f).sum s z, sub_self, norm_zero]
  exact hδ

/-- A directed-tree (forest) sparse autoencoder decoder on `D` dictionary features, where each
node `i` has an optional parent `parent i` and contributes a vector `featureVec i (z i)` with
`featureVec i 0 = 0`. -/
@[ext]
structure DirectedTreeDecoder (D : ℕ) (X : Type*) [AddCommMonoid X] where
  /-- Optional parent index of each feature node (`none` for tree roots). -/
  parent : Fin D → Option (Fin D)
  /-- Feature contribution map sending scalar activation `z i` to a vector in `X`. -/
  featureVec : Fin D → ℝ → X
  /-- Inactive features contribute zero to the reconstruction. -/
  featureVec_zero : ∀ i, featureVec i 0 = 0

/-- A latent activation vector `z` respects the tree hierarchy of `T` if every active child node
has an active parent node. -/
@[expose] def DirectedTreeDecoder.IsValidActivation {D : ℕ} {X : Type*} [AddCommMonoid X]
    (T : DirectedTreeDecoder D X) (z : Fin D → ℝ) : Prop :=
  ∀ (i p : Fin D), T.parent i = some p → z i ≠ 0 → z p ≠ 0

theorem DirectedTreeDecoder.isValidActivation_def {D : ℕ} {X : Type*} [AddCommMonoid X]
    (T : DirectedTreeDecoder D X) (z : Fin D → ℝ) :
    T.IsValidActivation z =
      (∀ (i p : Fin D), T.parent i = some p → z i ≠ 0 → z p ≠ 0) :=
  rfl

@[simp, grind =]
theorem DirectedTreeDecoder.isValidActivation_iff {D : ℕ} {X : Type*} [AddCommMonoid X]
    (T : DirectedTreeDecoder D X) (z : Fin D → ℝ) :
    T.IsValidActivation z ↔
      ∀ (i p : Fin D), T.parent i = some p → z i ≠ 0 → z p ≠ 0 :=
  Iff.rfl

/-- Decode a latent activation vector `z` by summing the feature vector contributions across all
nodes of the directed forest. -/
@[expose] def DirectedTreeDecoder.decode {D : ℕ} {X : Type*} [AddCommMonoid X]
    (T : DirectedTreeDecoder D X) (z : Fin D → ℝ) : X :=
  ∑ i : Fin D, T.featureVec i (z i)

theorem DirectedTreeDecoder.decode_def {D : ℕ} {X : Type*} [AddCommMonoid X]
    (T : DirectedTreeDecoder D X) :
    T.decode = fun z ↦ ∑ i : Fin D, T.featureVec i (z i) :=
  rfl

@[simp, grind =]
theorem DirectedTreeDecoder.decode_apply {D : ℕ} {X : Type*} [AddCommMonoid X]
    (T : DirectedTreeDecoder D X) (z : Fin D → ℝ) :
    T.decode z = ∑ i : Fin D, T.featureVec i (z i) :=
  rfl

/-- For any two latent activation vectors with disjoint active supports (such as activations
supported on distinct trees of the forest), `T.decode` is strictly additive even when individual
feature response maps `featureVec i` are nonlinear. -/
theorem DirectedTreeDecoder.decode_add_of_disjointSupport {D : ℕ} {X : Type*} [AddCommMonoid X]
    (T : DirectedTreeDecoder D X) {z₁ z₂ : Fin D → ℝ}
    (hdisj : ∀ i : Fin D, z₁ i = 0 ∨ z₂ i = 0) :
    T.decode (z₁ + z₂) = T.decode z₁ + T.decode z₂ := by
  simp only [DirectedTreeDecoder.decode_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hdisj i with h1 | h2
  · simp [h1, T.featureVec_zero]
  · simp [h2, T.featureVec_zero]

/-- If every node's feature response `T.featureVec i` is given by an `ℝ`-linear map, then
`T.decode` is globally independently additive. -/
theorem DirectedTreeDecoder.isIndependentlyAdditive_of_linear {D : ℕ} {X : Type*}
    [AddCommMonoid X] [Module ℝ X] (T : DirectedTreeDecoder D X)
    (f : Fin D → (ℝ →ₗ[ℝ] X)) (hf : ∀ i, T.featureVec i = f i) :
    IsIndependentlyAdditive T.decode := by
  refine ⟨?_, fun z₁ z₂ ↦ ?_⟩
  · simp [DirectedTreeDecoder.decode_apply, T.featureVec_zero]
  · simp only [DirectedTreeDecoder.decode_apply, Pi.add_apply, hf, map_add,
      Finset.sum_add_distrib]

/-- Expected conditional description length `p_parent * H(p_i | parent active)` of a child
feature in a directed-tree decoder, accounting for zero transmission cost when the parent
node is inactive. -/
@[expose] def DirectedTreeDecoder.condCodeLength (pParent hCond : ℝ) : ℝ :=
  pParent * hCond

theorem DirectedTreeDecoder.condCodeLength_def :
    DirectedTreeDecoder.condCodeLength = fun pParent hCond ↦ pParent * hCond :=
  rfl

@[simp, grind =]
theorem DirectedTreeDecoder.condCodeLength_apply (pParent hCond : ℝ) :
    DirectedTreeDecoder.condCodeLength pParent hCond = pParent * hCond :=
  rfl

/-- When parent activation probability satisfies `0 ≤ pParent ≤ 1` and conditional child
entropy satisfies `0 ≤ hCond`, the expected conditional description length lies in `[0, hCond]`
and vanishes when `pParent = 0`. -/
theorem DirectedTreeDecoder.condCodeLength_le_uncond {pParent hCond : ℝ}
    (hp0 : 0 ≤ pParent) (hp1 : pParent ≤ 1) (hh : 0 ≤ hCond) :
    0 ≤ DirectedTreeDecoder.condCodeLength pParent hCond ∧
      DirectedTreeDecoder.condCodeLength pParent hCond ≤ hCond ∧
      (pParent = 0 → DirectedTreeDecoder.condCodeLength pParent hCond = 0) := by
  refine ⟨mul_nonneg hp0 hh, ?_, fun h0 ↦ by simp [h0]⟩
  calc DirectedTreeDecoder.condCodeLength pParent hCond
      = pParent * hCond := rfl
    _ ≤ 1 * hCond := mul_le_mul_of_nonneg_right hp1 hh
    _ = hCond := one_mul hCond

/-- A group-sparse linear-subspace autoencoder decoder partitioned into `B` disjoint `d`-dimensional
subspace blocks, each decoded by a linear map into `X`. -/
@[ext]
structure SubspaceBlockDecoder (B d : ℕ) (X : Type*) [AddCommMonoid X] [Module ℝ X] where
  /-- Linear decoder map for each subspace block `b : Fin B`. -/
  blockDecode : Fin B → ((Fin d → ℝ) →ₗ[ℝ] X)

/-- Decode a block-structured latent activation `z : Fin B → Fin d → ℝ` by summing the decoded
subspace contributions across all `B` blocks. -/
@[expose] def SubspaceBlockDecoder.decode {B d : ℕ} {X : Type*} [AddCommMonoid X] [Module ℝ X]
    (S : SubspaceBlockDecoder B d X) (z : Fin B → Fin d → ℝ) : X :=
  ∑ b : Fin B, S.blockDecode b (z b)

theorem SubspaceBlockDecoder.decode_def {B d : ℕ} {X : Type*} [AddCommMonoid X] [Module ℝ X]
    (S : SubspaceBlockDecoder B d X) :
    S.decode = fun z ↦ ∑ b : Fin B, S.blockDecode b (z b) :=
  rfl

@[simp, grind =]
theorem SubspaceBlockDecoder.decode_apply {B d : ℕ} {X : Type*} [AddCommMonoid X] [Module ℝ X]
    (S : SubspaceBlockDecoder B d X) (z : Fin B → Fin d → ℝ) :
    S.decode z = ∑ b : Fin B, S.blockDecode b (z b) :=
  rfl

/-- Every group-sparse linear-subspace block decoder is independently additive across blocks. -/
theorem SubspaceBlockDecoder.isIndependentlyAdditive {B d : ℕ} {X : Type*}
    [AddCommMonoid X] [Module ℝ X] (S : SubspaceBlockDecoder B d X) :
    IsIndependentlyAdditive S.decode := by
  refine ⟨?_, fun z₁ z₂ ↦ ?_⟩
  · simp [SubspaceBlockDecoder.decode_apply]
  · simp [SubspaceBlockDecoder.decode_apply, Finset.sum_add_distrib]

/-- There exist nonlinear decoders on `Fin 2 → ℝ` that fail independent additivity due to
cross-feature interaction terms. -/
theorem exists_nonlinear_not_independentlyAdditive :
    ∃ decode : (Fin 2 → ℝ) → ℝ, ¬ IsIndependentlyAdditive decode := by
  refine ⟨fun z ↦ z 0 * z 1, fun h ↦ ?_⟩
  have h12 := h.2 (fun i ↦ if i = 0 then (1 : ℝ) else 0) (fun i ↦ if i = 1 then (1 : ℝ) else 0)
  norm_num at h12

/-- Under independent feature distributions `p : Fin D → PMF α` on a finite alphabet `α`, the
base-2 Shannon entropy of the joint product distribution equals the sum of the individual feature
entropies `∑ i, H_2(p_i)`. -/
theorem productPMF_entropyBase2_eq_sum {D : ℕ} {α : Type*} [Fintype α] (p : Fin D → PMF α) :
    InformationTheory.pmfEntropyBase 2 (PMF.pi p) =
      ∑ i : Fin D, InformationTheory.pmfEntropyBase 2 (p i) :=
  InformationTheory.pmfEntropyBase_pi 2 p

/-! ### Sparsity vs. Width Trade-off and GPT-2 Regime Bounds -/

/-- Upper bound `L₀ * (B + log₂ D)` on the bit-length required to communicate `L₀` active
features out of a dictionary of width `D` with `B` bits per nonzero activation value. -/
@[expose] noncomputable def sparsityWidthUpperBound (L₀ D : ℕ) (B : ℝ) : ℝ :=
  (L₀ : ℝ) * (B + Real.logb 2 D)

theorem sparsityWidthUpperBound_def (L₀ D : ℕ) (B : ℝ) :
    sparsityWidthUpperBound L₀ D B = (L₀ : ℝ) * (B + Real.logb 2 D) :=
  rfl

/-- Exact combinatorial description length `log₂ (D choose L₀) + L₀ * B` for specifying the
subset of `L₀` active features out of `D` together with `B` bits per active value. -/
@[expose] noncomputable def exactCombinatorialCodeLength (L₀ D : ℕ) (B : ℝ) : ℝ :=
  Real.logb 2 (D.choose L₀) + (L₀ : ℝ) * B

theorem exactCombinatorialCodeLength_def (L₀ D : ℕ) (B : ℝ) :
    exactCombinatorialCodeLength L₀ D B = Real.logb 2 (D.choose L₀) + (L₀ : ℝ) * B :=
  rfl

/-- Description length `d * B` of communicating a dense `d`-dimensional activation vector
directly at `B` bits per coordinate. -/
@[expose] def denseCodeLength (d : ℕ) (B : ℝ) : ℝ :=
  (d : ℝ) * B

theorem denseCodeLength_def (d : ℕ) (B : ℝ) :
    denseCodeLength d B = (d : ℝ) * B :=
  rfl

@[simp, grind =]
theorem denseCodeLength_apply (d : ℕ) (B : ℝ) :
    denseCodeLength d B = (d : ℝ) * B :=
  rfl

/-- For `1 ≤ L₀ ≤ D`, the exact combinatorial code length `log₂ (D choose L₀) + L₀ * B` is
bounded above by `L₀ * (B + log₂ D)`. -/
theorem exactCombinatorialCodeLength_le_sparsityWidthUpperBound {L₀ D : ℕ}
    (hL₀ : 1 ≤ L₀) (hD : L₀ ≤ D) (B : ℝ) :
    exactCombinatorialCodeLength L₀ D B ≤ sparsityWidthUpperBound L₀ D B := by
  rw [exactCombinatorialCodeLength_def, sparsityWidthUpperBound_def]
  have hD_pos : (0 : ℝ) < (D : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (Nat.succ_le_iff.mp hL₀) hD
  have hchoose_pos : (0 : ℝ) < (D.choose L₀ : ℝ) := by
    exact_mod_cast Nat.choose_pos hD
  have hchoose_le : (D.choose L₀ : ℝ) ≤ (D : ℝ) ^ L₀ := by
    exact_mod_cast Nat.choose_le_pow D L₀
  have hlog : Real.logb 2 (D.choose L₀ : ℝ) ≤ (L₀ : ℝ) * Real.logb 2 D := by
    calc Real.logb 2 (D.choose L₀ : ℝ)
        ≤ Real.logb 2 ((D : ℝ) ^ L₀) :=
          (Real.logb_le_logb (by norm_num) hchoose_pos (pow_pos hD_pos L₀)).mpr hchoose_le
      _ = (L₀ : ℝ) * Real.logb 2 D := Real.logb_pow 2 (D : ℝ) L₀
  linarith

private lemma logb2_25000_lt : Real.logb 2 (25000 : ℕ) < 15 := by
  have hlt : ((25000 : ℕ) : ℝ) < (2 : ℝ) ^ (15 : ℕ) := by norm_num
  calc Real.logb 2 (25000 : ℕ)
      < Real.logb 2 ((2 : ℝ) ^ (15 : ℕ)) := Real.logb_lt_logb (by norm_num) (by norm_num) hlt
    _ = 15 := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num

private lemma logb2_50257_pow_128_gt : (1992 : ℝ) < Real.logb 2 ((50257 ^ 128 : ℕ) : ℝ) := by
  have hbase : (2 : ℝ) ^ (249 : ℕ) < (50257 : ℝ) ^ (16 : ℕ) := by norm_num
  have hpow : (2 : ℝ) ^ (1992 : ℕ) < ((50257 ^ 128 : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    calc (2 : ℝ) ^ (1992 : ℕ)
        = ((2 : ℝ) ^ (249 : ℕ)) ^ (8 : ℕ) := by rw [← pow_mul]
      _ < ((50257 : ℝ) ^ (16 : ℕ)) ^ (8 : ℕ) := by gcongr
      _ = (50257 : ℝ) ^ (128 : ℕ) := by rw [← pow_mul]
  calc (1992 : ℝ)
      = Real.logb 2 ((2 : ℝ) ^ (1992 : ℕ)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
    _ < Real.logb 2 ((50257 ^ 128 : ℕ) : ℝ) :=
          Real.logb_lt_logb (by norm_num) (by positivity) hpow

private lemma logb2_50257_pow_128_lt : Real.logb 2 ((50257 ^ 128 : ℕ) : ℝ) < 2048 := by
  have hlt : ((50257 ^ 128 : ℕ) : ℝ) < (2 : ℝ) ^ (2048 : ℕ) := by
    rw [Nat.cast_pow]
    calc (50257 : ℝ) ^ (128 : ℕ)
        = ((50257 : ℝ) ^ (16 : ℕ)) ^ (8 : ℕ) := by rw [← pow_mul]
      _ < ((2 : ℝ) ^ (256 : ℕ)) ^ (8 : ℕ) := by gcongr; norm_num
      _ = (2 : ℝ) ^ (2048 : ℕ) := by rw [← pow_mul]
  calc Real.logb 2 ((50257 ^ 128 : ℕ) : ℝ)
      < Real.logb 2 ((2 : ℝ) ^ (2048 : ℕ)) :=
        Real.logb_lt_logb (by norm_num) (by positivity) hlt
    _ = 2048 := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num

/-- In the GPT-2 layer-8 regime (`L₀ = 65`, `D = 25000`, `B = 7`), the SAE description length
bound is strictly smaller than the dense representation (`d = 768`, `B = 7`, `5376` bits). -/
theorem gpt2_sae_lt_dense :
    sparsityWidthUpperBound 65 25000 7 < denseCodeLength 768 7 := by
  rw [sparsityWidthUpperBound_def, denseCodeLength_apply]
  have h := logb2_25000_lt
  norm_num at *
  linarith

/-- In the GPT-2 regime, the intermediate-sparsity SAE (`L₀ = 65`, `D = 25000`) achieves strictly
lower description length than the extreme one-hot dictionary (`L₀ = 1`, `D = 50257 ^ 128`). -/
theorem gpt2_sae_lt_onehot :
    sparsityWidthUpperBound 65 25000 7 < sparsityWidthUpperBound 1 (50257 ^ 128) 7 := by
  rw [sparsityWidthUpperBound_def, sparsityWidthUpperBound_def]
  have h1 := logb2_25000_lt
  have h2 := logb2_50257_pow_128_gt
  norm_num at *
  linarith

/-- Under the exact sparsity–width formula `L₀ * (B + log₂ D)`, the GPT-2 one-hot extreme
(`L₀ = 1`, `D = 50257 ^ 128`, `B = 7`) evaluates below `2055 < 5376` bits per token, whereas
multiplying `log₂ D` by `B = 7` exceeds `13944` bits (explaining the `13993` arithmetic typo). -/
theorem gpt2_onehot_exact_lt_dense :
    sparsityWidthUpperBound 1 (50257 ^ 128) 7 < denseCodeLength 768 7 := by
  rw [sparsityWidthUpperBound_def, denseCodeLength_apply]
  have h := logb2_50257_pow_128_lt
  norm_num at *
  linarith

/-- Multiplying the one-hot index cost `log₂(50257 ^ 128)` by `B = 7` yields more than `13944`
bits, accounting for the `13993` value reported in the GPT-2 one-hot comparison. -/
theorem gpt2_onehot_unweighted_log_gt :
    (13944 : ℝ) < 7 * Real.logb 2 ((50257 ^ 128 : ℕ) : ℝ) := by
  have h := logb2_50257_pow_128_gt
  linarith

/-! ### Non-Vacuity Witness on Euclidean Activation Space -/

/-- Explicit linear-decoder sparse autoencoder on `EuclideanSpace ℝ (Fin 2)` with latent space
`Fin 2 → ℝ`, charging `7` bits per active coordinate and `14` decoder bits. -/
noncomputable def exampleEuclideanLinearSAE :
    SparseAutoencoder (EuclideanSpace ℝ (Fin 2)) (Fin 2 → ℝ) where
  encode x := x.ofLp
  decode z := WithLp.toLp 2 z
  codeBits z := 7 * ((if z 0 = 0 then (0 : ℝ) else 1) + (if z 1 = 0 then (0 : ℝ) else 1))
  decoderBits := 14

/-- The decoder of `exampleEuclideanLinearSAE` is independently additive. -/
theorem exampleEuclideanLinearSAE_isIndependentlyAdditive :
    IsIndependentlyAdditive exampleEuclideanLinearSAE.decode :=
  linearMap_isIndependentlyAdditive
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap

/-- On a singleton model family, `exampleEuclideanLinearSAE` is `ε`-MDL-optimal for every
input `x : EuclideanSpace ℝ (Fin 2)` and positive squared-error tolerance `0 < ε`. -/
theorem exampleEuclideanLinearSAE_isEpsMDLOptimal
    (x : EuclideanSpace ℝ (Fin 2)) {ε : ℝ} (hε : 0 < ε) :
    IsEpsMDLOptimal {exampleEuclideanLinearSAE}
      (fun u v ↦ ‖u - v‖ ^ 2) ε x exampleEuclideanLinearSAE := by
  have hbdd : BddBelow { d : ℝ | ∃ sae' ∈ ({exampleEuclideanLinearSAE} :
      Set (SparseAutoencoder (EuclideanSpace ℝ (Fin 2)) (Fin 2 → ℝ))),
      sae'.WithinTolerance (fun u v ↦ ‖u - v‖ ^ 2) ε x ∧
        sae'.inputDescriptionLength x = d } := by
    refine ⟨exampleEuclideanLinearSAE.inputDescriptionLength x, ?_⟩
    rintro d ⟨sae', hsae', _, rfl⟩
    rw [Set.mem_singleton_iff] at hsae'
    subst hsae'
    exact le_rfl
  have htol : exampleEuclideanLinearSAE.WithinTolerance (fun u v ↦ ‖u - v‖ ^ 2) ε x := by
    rw [SparseAutoencoder.withinTolerance_iff, SparseAutoencoder.reconstruct_apply]
    change ‖x - WithLp.toLp 2 x.ofLp‖ ^ 2 < ε
    simpa using hε
  rw [isEpsMDLOptimal_iff_le hbdd (Set.mem_singleton _) htol]
  intro sae' hsae' _
  rw [Set.mem_singleton_iff] at hsae'
  subst hsae'
  exact le_rfl

end Papers.arxiv_2410_11179
