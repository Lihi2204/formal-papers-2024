module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanzhe Yang, Youlong Wu, Dingzhu Wen, Yong
   Zhou, Yuanming Shi, "Structured IB: Improving Information Bottleneck with Structured Feature
   Learning", arXiv:2412.08222 (v2), https://arxiv.org/abs/2412.08222, DOI:
   https://doi.org/10.1609/aaai.v39i20.35499. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Structured Information Bottleneck: Objectives, Architecture, and Gaussian Readout

Core definitions and algebraic API for the Information Bottleneck (IB) Lagrangian, Square IB
Lagrangian, Structured Information Bottleneck (SIB) weighted feature aggregation across main and
auxiliary encoders, sequential partial sums, encoder dropout subsets, linear decoders on Euclidean
feature spaces, and one-hot class index readouts.

## Main declarations

- `ibLagrangian`, `sqIBLagrangian`: real-valued IB and Square IB Lagrangian objectives
  $-I(Z, Y) + \beta I(X, Z)$ and $-I(Z, Y) + \beta I(X, Z)^2$.
- `sibAggregate`, `sibEncoderFeature`, `sibPartialFeature`, `sibDropoutFeature`: weighted feature
  aggregation $\hat{Z} = w_0 Z + \sum_{i=1}^K w_i Z_i$, encoder composition, sequential partial
  sums, and active-subset encoder dropout.
- `sibPrediction`, `linearDecoder`, `oneHotArgmax`: decoder composition, linear decoder
  $d(z) = W z$ on `EuclideanSpace ℝ (Fin D)`, and argmax one-hot class index readout.

## Source correspondence

In `Formatting-Instructions-LaTeX-2025.tex` (`arXiv:2412.08222v2`):
- Section 1 (`eq. (2)`), Section 2 (Square IB), Section 3.2 (`\label{sec:training}`,
  `eqs. (7)--(8)`, `(11)`), and Algorithm 1 (`\label{alg:algorithm}`): `ibLagrangian`,
  `sqIBLagrangian`.
- Section 3.1 (`\label{sec:network}`, `eq. (6)` and `Figure \ref{fig:network}`): `sibAggregate`,
  `sibEncoderFeature`, `sibPrediction`.
- Section 3.3 (`\label{section:justification}`, `\label{Theorem}`): `sibPartialFeature`,
  `linearDecoder`, `oneHotArgmax`.
- Section 4.5 (`\label{sec:dropout}`): `sibDropoutFeature`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2412_08222

section Objectives

variable {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace γ]

/-- The Information Bottleneck (IB) Lagrangian objective
$\mathcal{L}_{\mathrm{IB}}(Z; X, Y, \beta) = -I(Z, Y) + \beta I(X, Z)$ evaluated using
real-valued mutual informations `(mutualInfoRV _ _ P).toReal`. -/
def ibLagrangian (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) (β : ℝ) : ℝ :=
  -(mutualInfoRV Z Y P).toReal + β * (mutualInfoRV X Z P).toReal

/-- Definitional unfolding of `ibLagrangian`. -/
lemma ibLagrangian_def (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) (β : ℝ) :
    ibLagrangian X Y Z P β = -(mutualInfoRV Z Y P).toReal + β * (mutualInfoRV X Z P).toReal := rfl

/-- The Square Information Bottleneck (sqIB) Lagrangian objective
$\mathcal{L}_{\mathrm{sqIB}}(Z; X, Y, \beta) = -I(Z, Y) + \beta I(X, Z)^2$. -/
def sqIBLagrangian (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) (β : ℝ) : ℝ :=
  -(mutualInfoRV Z Y P).toReal + β * (mutualInfoRV X Z P).toReal ^ 2

/-- Definitional unfolding of `sqIBLagrangian`. -/
lemma sqIBLagrangian_def (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) (β : ℝ) :
    sqIBLagrangian X Y Z P β =
      -(mutualInfoRV Z Y P).toReal + β * (mutualInfoRV X Z P).toReal ^ 2 := rfl

/-- At `β = 0`, the IB Lagrangian reduces to `-I(Z, Y)`. -/
@[simp] lemma ibLagrangian_zero_right (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) :
    ibLagrangian X Y Z P 0 = -(mutualInfoRV Z Y P).toReal := by
  simp [ibLagrangian_def]

/-- At `β = 0`, the Square IB Lagrangian reduces to `-I(Z, Y)`. -/
@[simp] lemma sqIBLagrangian_zero_right (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) :
    sqIBLagrangian X Y Z P 0 = -(mutualInfoRV Z Y P).toReal := by
  simp [sqIBLagrangian_def]

/-- If `X` and `Z` are independent under probability measure `P`, the compression penalty vanishes
and `ibLagrangian X Y Z P β = -I(Z, Y)`. -/
lemma ibLagrangian_of_indepFun_left {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hZ : AEMeasurable Z P)
    (hind : X ⟂ᵢ[P] Z) (β : ℝ) :
    ibLagrangian X Y Z P β = -(mutualInfoRV Z Y P).toReal := by
  have hmi : mutualInfoRV X Z P = 0 := (mutualInfoRV_eq_zero_iff_indepFun hX hZ).2 hind
  simp [ibLagrangian_def, hmi]

/-- If `Z` and `Y` are independent under probability measure `P`, the relevance term vanishes and
`ibLagrangian X Y Z P β = β * I(X, Z)`. -/
lemma ibLagrangian_of_indepFun_right {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hZ : AEMeasurable Z P) (hY : AEMeasurable Y P)
    (hind : Z ⟂ᵢ[P] Y) (β : ℝ) :
    ibLagrangian X Y Z P β = β * (mutualInfoRV X Z P).toReal := by
  have hmi : mutualInfoRV Z Y P = 0 := (mutualInfoRV_eq_zero_iff_indepFun hZ hY).2 hind
  simp [ibLagrangian_def, hmi]

/-- The IB Lagrangian is monotone nondecreasing in the Lagrange multiplier `β`. -/
lemma ibLagrangian_mono_beta (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω)
    {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) :
    ibLagrangian X Y Z P β₁ ≤ ibLagrangian X Y Z P β₂ := by
  rw [ibLagrangian_def, ibLagrangian_def]
  gcongr

end Objectives

section Architecture

variable {Ω α E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Structured Information Bottleneck (SIB) weighted feature aggregation
$\hat{Z}(\omega) = w_0 Z(\omega) + \sum_{i=1}^K w_i Z_i(\omega)$ combining a primary feature
`Z` with `K` auxiliary features `Zaux`. -/
def sibAggregate {K : ℕ} (w₀ : ℝ) (w : Fin K → ℝ) (Z : Ω → E) (Zaux : Fin K → Ω → E)
    (ω : Ω) : E :=
  w₀ • Z ω + ∑ i : Fin K, w i • Zaux i ω

/-- Definitional unfolding of `sibAggregate`. -/
lemma sibAggregate_def {K : ℕ} (w₀ : ℝ) (w : Fin K → ℝ) (Z : Ω → E) (Zaux : Fin K → Ω → E)
    (ω : Ω) :
    sibAggregate w₀ w Z Zaux ω = w₀ • Z ω + ∑ i : Fin K, w i • Zaux i ω := rfl

/-- Pointwise evaluation of `sibAggregate`. -/
@[simp, grind =] lemma sibAggregate_apply {K : ℕ} (w₀ : ℝ) (w : Fin K → ℝ) (Z : Ω → E)
    (Zaux : Fin K → Ω → E) (ω : Ω) :
    sibAggregate w₀ w Z Zaux ω = w₀ • Z ω + ∑ i : Fin K, w i • Zaux i ω := rfl

/-- End-to-end SIB encoder representation obtained by applying the main encoder `E_main` and
auxiliary encoders `E_aux` to input `X` and forming the weighted sum. -/
def sibEncoderFeature {K : ℕ} (E_main : α → E) (E_aux : Fin K → α → E) (w₀ : ℝ)
    (w : Fin K → ℝ) (X : Ω → α) (ω : Ω) : E :=
  sibAggregate w₀ w (E_main ∘ X) (fun i ↦ E_aux i ∘ X) ω

/-- Definitional unfolding of `sibEncoderFeature`. -/
lemma sibEncoderFeature_def {K : ℕ} (E_main : α → E) (E_aux : Fin K → α → E) (w₀ : ℝ)
    (w : Fin K → ℝ) (X : Ω → α) :
    sibEncoderFeature E_main E_aux w₀ w X =
      sibAggregate w₀ w (E_main ∘ X) (fun i ↦ E_aux i ∘ X) := rfl

/-- Pointwise evaluation of `sibEncoderFeature`. -/
@[simp, grind =] lemma sibEncoderFeature_apply {K : ℕ} (E_main : α → E) (E_aux : Fin K → α → E)
    (w₀ : ℝ) (w : Fin K → ℝ) (X : Ω → α) (ω : Ω) :
    sibEncoderFeature E_main E_aux w₀ w X ω =
      w₀ • E_main (X ω) + ∑ i : Fin K, w i • E_aux i (X ω) := rfl

/-- Partial SIB weighted feature sum using the first `m` auxiliary features (`m ≤ K`),
corresponding to the inductive step $w_0 Z + \sum_{j=1}^{m} w_j Z_j$ in Theorem 1. -/
def sibPartialFeature {K : ℕ} (w₀ : ℝ) (w : Fin K → ℝ) (Z : Ω → E) (Zaux : Fin K → Ω → E)
    (m : ℕ) (hm : m ≤ K) (ω : Ω) : E :=
  w₀ • Z ω +
    ∑ i : Fin m, w ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ • Zaux ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ ω

/-- Definitional unfolding of `sibPartialFeature`. -/
lemma sibPartialFeature_def {K : ℕ} (w₀ : ℝ) (w : Fin K → ℝ) (Z : Ω → E)
    (Zaux : Fin K → Ω → E) (m : ℕ) (hm : m ≤ K) (ω : Ω) :
    sibPartialFeature w₀ w Z Zaux m hm ω =
      w₀ • Z ω + ∑ i : Fin m,
        w ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ • Zaux ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ ω := rfl

/-- At `m = 0`, `sibPartialFeature` equals `w₀ • Z`. -/
@[simp] lemma sibPartialFeature_zero {K : ℕ} (w₀ : ℝ) (w : Fin K → ℝ) (Z : Ω → E)
    (Zaux : Fin K → Ω → E) (hm : 0 ≤ K) (ω : Ω) :
    sibPartialFeature w₀ w Z Zaux 0 hm ω = w₀ • Z ω := by
  simp [sibPartialFeature_def]

/-- At `m = K`, `sibPartialFeature` equals the full aggregated feature `sibAggregate`. -/
@[simp] lemma sibPartialFeature_self {K : ℕ} (w₀ : ℝ) (w : Fin K → ℝ) (Z : Ω → E)
    (Zaux : Fin K → Ω → E) (ω : Ω) :
    sibPartialFeature w₀ w Z Zaux K le_rfl ω = sibAggregate w₀ w Z Zaux ω := by
  simp [sibPartialFeature_def]

/-- SIB feature representation under encoder dropout retaining only the active subset
`active ⊆ Fin K` of auxiliary encoders. -/
def sibDropoutFeature {K : ℕ} (w₀ : ℝ) (w : Fin K → ℝ) (active : Finset (Fin K))
    (Z : Ω → E) (Zaux : Fin K → Ω → E) (ω : Ω) : E :=
  w₀ • Z ω + ∑ i ∈ active, w i • Zaux i ω

/-- Definitional unfolding of `sibDropoutFeature`. -/
lemma sibDropoutFeature_def {K : ℕ} (w₀ : ℝ) (w : Fin K → ℝ) (active : Finset (Fin K))
    (Z : Ω → E) (Zaux : Fin K → Ω → E) (ω : Ω) :
    sibDropoutFeature w₀ w active Z Zaux ω = w₀ • Z ω + ∑ i ∈ active, w i • Zaux i ω := rfl

/-- Pointwise evaluation of `sibDropoutFeature`. -/
@[simp, grind =] lemma sibDropoutFeature_apply {K : ℕ} (w₀ : ℝ) (w : Fin K → ℝ)
    (active : Finset (Fin K)) (Z : Ω → E) (Zaux : Fin K → Ω → E) (ω : Ω) :
    sibDropoutFeature w₀ w active Z Zaux ω = w₀ • Z ω + ∑ i ∈ active, w i • Zaux i ω := rfl

end Architecture

section Prediction

variable {Ω E δ : Type*}

/-- Decoder prediction $\hat{Y} = D(\hat{Z})$ obtained by applying decoder `D` to feature
representation `Zhat`. -/
def sibPrediction (D : E → δ) (Zhat : Ω → E) (ω : Ω) : δ :=
  D (Zhat ω)

/-- Definitional unfolding of `sibPrediction`. -/
lemma sibPrediction_def (D : E → δ) (Zhat : Ω → E) :
    sibPrediction D Zhat = D ∘ Zhat := rfl

/-- Pointwise evaluation of `sibPrediction`. -/
@[simp, grind =] lemma sibPrediction_apply (D : E → δ) (Zhat : Ω → E) (ω : Ω) :
    sibPrediction D Zhat ω = D (Zhat ω) := rfl

end Prediction

section LinearDecoderAndOneHot

/-- Linear decoder $d(z) = W z : \mathbb{R}^D \to \mathbb{R}^D$ parameterized by a square
matrix $W \in \mathbb{R}^{D \times D}$ on `EuclideanSpace ℝ (Fin D)`. -/
def linearDecoder {D : ℕ} (W : Matrix (Fin D) (Fin D) ℝ) (z : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 (W.mulVec z.ofLp)

/-- Definitional unfolding of `linearDecoder`. -/
lemma linearDecoder_def {D : ℕ} (W : Matrix (Fin D) (Fin D) ℝ) (z : EuclideanSpace ℝ (Fin D)) :
    linearDecoder W z = WithLp.toLp 2 (W.mulVec z.ofLp) := rfl

/-- Coordinatewise evaluation of `linearDecoder W z` as matrix-vector multiplication. -/
@[simp, grind =] lemma linearDecoder_apply_coord {D : ℕ} (W : Matrix (Fin D) (Fin D) ℝ)
    (z : EuclideanSpace ℝ (Fin D)) (i : Fin D) :
    linearDecoder W z i = W.mulVec z.ofLp i := rfl

/-- When `W` has invertible determinant (`IsUnit W.det`), `linearDecoder W` is a bijection on
`EuclideanSpace ℝ (Fin D)`. -/
lemma bijective_linearDecoder {D : ℕ} {W : Matrix (Fin D) (Fin D) ℝ} (hW : IsUnit W.det) :
    Function.Bijective (linearDecoder W) := by
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨WithLp.toLp 2 (W⁻¹.mulVec y.ofLp), ?_⟩⟩
  · have hmul : W⁻¹.mulVec (linearDecoder W x).ofLp = W⁻¹.mulVec (linearDecoder W y).ofLp :=
      congrArg (fun v : EuclideanSpace ℝ (Fin D) ↦ W⁻¹.mulVec v.ofLp) hxy
    simp only [linearDecoder_def, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul W hW,
      Matrix.one_mulVec] at hmul
    exact WithLp.ofLp_injective 2 hmul
  · apply WithLp.ofLp_injective 2
    simp [linearDecoder_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv W hW,
      Matrix.one_mulVec]

/-- Deterministic argmax class-index readout $h : \mathbb{R}^D \to \mathrm{Fin}\,D$ selecting the
smallest index maximizing the logit coordinates on `D ≥ 1` classes. -/
def oneHotArgmax {D : ℕ} [NeZero D] (y : EuclideanSpace ℝ (Fin D)) : Fin D :=
  let h_ex : ∃ n : ℕ, ∃ hn : n < D, ∀ i : Fin D, y i ≤ y ⟨n, hn⟩ := by
    obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun i ↦ y i) Finset.univ_nonempty
    exact ⟨k.1, k.2, fun i ↦ hk i (Finset.mem_univ i)⟩
  ⟨Nat.find h_ex, (Nat.find_spec h_ex).1⟩

/-- `oneHotArgmax y` attains the maximum coordinate of `y`. -/
lemma oneHotArgmax_spec {D : ℕ} [NeZero D] (y : EuclideanSpace ℝ (Fin D)) (i : Fin D) :
    y i ≤ y (oneHotArgmax y) := by
  let h_ex : ∃ n : ℕ, ∃ hn : n < D, ∀ j : Fin D, y j ≤ y ⟨n, hn⟩ := by
    obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun j ↦ y j) Finset.univ_nonempty
    exact ⟨k.1, k.2, fun j ↦ hk j (Finset.mem_univ j)⟩
  exact (Nat.find_spec h_ex).2 i

/-- Exact fiber characterization of `oneHotArgmax y = k`: `y k` dominates all coordinates and
strictly dominates all strictly smaller indices. -/
lemma oneHotArgmax_eq_iff {D : ℕ} [NeZero D] (y : EuclideanSpace ℝ (Fin D)) (k : Fin D) :
    oneHotArgmax y = k ↔ (∀ i : Fin D, y i ≤ y k) ∧ (∀ j : Fin D, j < k → y j < y k) := by
  constructor
  · intro hk
    subst hk
    refine ⟨oneHotArgmax_spec y, fun j hj ↦ ?_⟩
    by_contra hle
    push Not at hle
    let h_ex : ∃ n : ℕ, ∃ hn : n < D, ∀ i : Fin D, y i ≤ y ⟨n, hn⟩ := by
      obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ (fun i ↦ y i) Finset.univ_nonempty
      exact ⟨m.1, m.2, fun i ↦ hm i (Finset.mem_univ i)⟩
    have hmin : Nat.find h_ex ≤ j.1 :=
      Nat.find_min' h_ex ⟨j.2, fun i ↦ (oneHotArgmax_spec y i).trans hle⟩
    exact Nat.not_lt.mpr hmin hj
  · rintro ⟨hmax, hstrict⟩
    apply Fin.ext
    let h_ex : ∃ n : ℕ, ∃ hn : n < D, ∀ i : Fin D, y i ≤ y ⟨n, hn⟩ := ⟨k.1, k.2, hmax⟩
    change Nat.find h_ex = k.1
    refine le_antisymm (Nat.find_min' h_ex ⟨k.2, hmax⟩) ?_
    by_contra hlt
    push Not at hlt
    have hlt' : (⟨Nat.find h_ex, (Nat.find_spec h_ex).1⟩ : Fin D) < k := hlt
    exact (hstrict _ hlt').not_ge ((Nat.find_spec h_ex).2 k)

/-- `oneHotArgmax` is measurable with respect to the Borel $\sigma$-algebra on
`EuclideanSpace ℝ (Fin D)`. -/
lemma measurable_oneHotArgmax {D : ℕ} [NeZero D] :
    Measurable (@oneHotArgmax D _) := by
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable s) fun k _ ↦ ?_
  have hpre : (@oneHotArgmax D _) ⁻¹' {k} =
      (⋂ i : Fin D, {y : EuclideanSpace ℝ (Fin D) | y i ≤ y k}) ∩
        (⋂ j : Fin D, ⋂ (_ : j < k), {y : EuclideanSpace ℝ (Fin D) | y j < y k}) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, oneHotArgmax_eq_iff, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_ofPred_eq]
  rw [hpre]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i ↦ ?_)
    (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_)
  · exact measurableSet_le (by fun_prop) (by fun_prop)
  · exact measurableSet_lt (by fun_prop) (by fun_prop)

end LinearDecoderAndOneHot

end Papers.arxiv_2412_08222
