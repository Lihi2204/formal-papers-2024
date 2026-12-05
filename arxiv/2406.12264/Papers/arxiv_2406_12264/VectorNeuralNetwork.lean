module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Zappala, "Projection Methods for
   Operator Learning and Universal Approximation", arXiv:2406.12264 (v5),
   https://arxiv.org/abs/2406.12264. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal

import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Rectangular Euclidean Feedforward Neural Networks and Multi-Output Cybenko Approximation

This module provides rectangular Euclidean realizations and single-hidden-layer vector-output
feedforward neural networks (`ℝ^d → ℝ^N → ℝ^m`) on top of `NeuralNetwork.ANN` and
`NeuralNetwork.exists_singleHiddenLayer_sigmoid_approx_compact`, establishing the multi-output
universal approximation theorem on compact subsets of `EuclideanSpace ℝ (Fin d)` used in Sections 2,
3, and 4 of `arXiv:2406.12264v5`.

## Main declarations

- `Papers.arxiv_2406_12264.realizeEuclid`,
  `Papers.arxiv_2406_12264.continuous_realizeEuclid`,
  `Papers.arxiv_2406_12264.contDiff_realizeEuclid`,
  `Papers.arxiv_2406_12264.contDiff_realizeEuclid_sigmoid`:
  rectangular realization `EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)` of an `ANN` and
  its continuity and `C^k` smoothness.
- `Papers.arxiv_2406_12264.singleHiddenLayerVec`,
  `Papers.arxiv_2406_12264.realize_singleHiddenLayerVec`,
  `Papers.arxiv_2406_12264.realizeEuclid_singleHiddenLayerVec`:
  single-hidden-layer vector-output neural network `ℝ^d → ℝ^N → ℝ^m` and its coordinate evaluation
  formulas.
- `Papers.arxiv_2406_12264.exists_singleHiddenLayerVec_sigmoid_approx_compact`:
  multi-output Cybenko universal approximation theorem on compact subsets of
  `EuclideanSpace ℝ (Fin d)`.

## Source correspondence

From `Projection_operator_arXiv_v5.tex` (`arXiv:2406.12264v5`):

- Vector-valued neural networks `f_{n,m} : ℝ^n → ℝ^m` and single-hidden-layer universal
  approximation on compact sets (Section 2, lines 284–288 and lines 320–325; Section 3, lines
  363 and 384–398):
  `realizeEuclid`, `singleHiddenLayerVec`, `exists_singleHiddenLayerVec_sigmoid_approx_compact`.
-/

public section

open scoped BigOperators ENNReal
open NeuralNetwork

namespace Papers.arxiv_2406_12264

section RectangularEuclid

/-- Rectangular Euclidean realization `EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)` of an
`ANN` with input dimension `Φ.inDim = d` and output dimension `Φ.outDim = m`. -/
@[expose] def realizeEuclid (Φ : ANN) (a : ℝ → ℝ) {d m : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = m)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (Φ.realizeAt a hin hout x.ofLp)

lemma realizeEuclid_def (Φ : ANN) (a : ℝ → ℝ) {d m : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = m)
    (x : EuclideanSpace ℝ (Fin d)) :
    realizeEuclid Φ a hin hout x = WithLp.toLp 2 (Φ.realizeAt a hin hout x.ofLp) := rfl

@[simp, grind =]
lemma ofLp_realizeEuclid (Φ : ANN) (a : ℝ → ℝ) {d m : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = m)
    (x : EuclideanSpace ℝ (Fin d)) :
    (realizeEuclid Φ a hin hout x).ofLp = Φ.realizeAt a hin hout x.ofLp := rfl

@[simp, grind =]
lemma realizeEuclid_apply (Φ : ANN) (a : ℝ → ℝ) {d m : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = m)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    realizeEuclid Φ a hin hout x i = Φ.realize a (castVec hin x.ofLp) (i.cast hout.symm) := rfl

/-- For every continuous scalar activation `a : ℝ → ℝ`, `realizeEuclid Φ a hin hout` is
continuous. -/
theorem continuous_realizeEuclid (Φ : ANN) {a : ℝ → ℝ} (ha : Continuous a) {d m : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = m) :
    Continuous (realizeEuclid Φ a hin hout) :=
  (PiLp.continuous_toLp 2 _).comp
    ((Φ.continuous_realizeAt ha hin hout).comp (PiLp.continuous_ofLp 2 _))

/-- If the activation `a : ℝ → ℝ` is `ContDiff ℝ k`, then `realizeEuclid Φ a hin hout` is
`ContDiff ℝ k`. -/
theorem contDiff_realizeEuclid (Φ : ANN) {k : WithTop ℕ∞} {a : ℝ → ℝ}
    (ha : ContDiff ℝ k a) {d m : ℕ} (hin : Φ.inDim = d) (hout : Φ.outDim = m) :
    ContDiff ℝ k (realizeEuclid Φ a hin hout) :=
  (PiLp.contDiff_toLp (p := 2)).comp
    ((Φ.contDiff_realizeAt ha hin hout).comp (PiLp.contDiff_ofLp (p := 2)))

/-- Every `Real.sigmoid`-activated rectangular Euclidean realization is `C^k` for every
`k : WithTop ℕ∞`. -/
theorem contDiff_realizeEuclid_sigmoid (Φ : ANN) {k : WithTop ℕ∞} {d m : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = m) :
    ContDiff ℝ k (realizeEuclid Φ Real.sigmoid hin hout) :=
  contDiff_realizeEuclid Φ contDiff_sigmoid' hin hout

/-- Canonical single-hidden-layer vector-output feedforward network (`ℝ^d → ℝ^N → ℝ^m`) with
hidden weight matrix `W₁`, hidden bias `b₁`, readout weight matrix `W₂`, and readout bias
vector `b₂`. -/
@[expose] def singleHiddenLayerVec {d N m : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ : Fin N → ℝ)
    (W₂ : Matrix (Fin m) (Fin N) ℝ) (b₂ : Fin m → ℝ) : ANN :=
  ⟨d, m, ANNChain.cons ⟨W₁, b₁⟩ (ANNChain.single ⟨W₂, b₂⟩)⟩

lemma singleHiddenLayerVec_def {d N m : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ : Fin N → ℝ)
    (W₂ : Matrix (Fin m) (Fin N) ℝ) (b₂ : Fin m → ℝ) :
    singleHiddenLayerVec W₁ b₁ W₂ b₂ =
      ⟨d, m, ANNChain.cons ⟨W₁, b₁⟩ (ANNChain.single ⟨W₂, b₂⟩)⟩ := rfl

@[simp, grind =]
lemma inDim_singleHiddenLayerVec {d N m : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ : Fin N → ℝ)
    (W₂ : Matrix (Fin m) (Fin N) ℝ) (b₂ : Fin m → ℝ) :
    (singleHiddenLayerVec W₁ b₁ W₂ b₂).inDim = d := rfl

@[simp, grind =]
lemma outDim_singleHiddenLayerVec {d N m : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ : Fin N → ℝ)
    (W₂ : Matrix (Fin m) (Fin N) ℝ) (b₂ : Fin m → ℝ) :
    (singleHiddenLayerVec W₁ b₁ W₂ b₂).outDim = m := rfl

@[simp, grind =]
lemma length_singleHiddenLayerVec {d N m : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ : Fin N → ℝ)
    (W₂ : Matrix (Fin m) (Fin N) ℝ) (b₂ : Fin m → ℝ) :
    (singleHiddenLayerVec W₁ b₁ W₂ b₂).length = 2 := rfl

@[simp, grind =]
lemma hiddenLength_singleHiddenLayerVec {d N m : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ)
    (b₁ : Fin N → ℝ) (W₂ : Matrix (Fin m) (Fin N) ℝ) (b₂ : Fin m → ℝ) :
    (singleHiddenLayerVec W₁ b₁ W₂ b₂).hiddenLength = 1 := rfl

@[simp, grind =]
lemma dims_singleHiddenLayerVec {d N m : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ : Fin N → ℝ)
    (W₂ : Matrix (Fin m) (Fin N) ℝ) (b₂ : Fin m → ℝ) :
    (singleHiddenLayerVec W₁ b₁ W₂ b₂).dims = [d, N, m] := rfl

/-- Coordinatewise evaluation formula for `singleHiddenLayerVec`. -/
@[simp, grind =]
theorem realize_singleHiddenLayerVec {d N m : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ : Fin N → ℝ)
    (W₂ : Matrix (Fin m) (Fin N) ℝ) (b₂ : Fin m → ℝ) (a : ℝ → ℝ) (x : Fin d → ℝ) (i : Fin m) :
    (singleHiddenLayerVec W₁ b₁ W₂ b₂).realize a x i =
      ∑ k : Fin N, W₂ i k * a ((W₁.mulVec x) k + b₁ k) + b₂ i := rfl

/-- Euclidean coordinate evaluation formula for `singleHiddenLayerVec`. -/
@[grind =]
theorem realizeEuclid_singleHiddenLayerVec {d N m : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ)
    (b₁ : Fin N → ℝ) (W₂ : Matrix (Fin m) (Fin N) ℝ) (b₂ : Fin m → ℝ)
    (a : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    realizeEuclid (singleHiddenLayerVec W₁ b₁ W₂ b₂) a (rfl : _ = d) (rfl : _ = m) x i =
      ∑ k : Fin N, W₂ i k * a ((W₁.mulVec x.ofLp) k + b₁ k) + b₂ i := rfl

/-- **Multi-Output Cybenko Universal Approximation Theorem**: on every compact subset
`K ⊆ EuclideanSpace ℝ (Fin d)`, every continuous vector-valued map
`f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)` on `K` can be uniformly approximated
within any `ε > 0` by a `Real.sigmoid`-activated single-hidden-layer network
`singleHiddenLayerVec`. -/
theorem exists_singleHiddenLayerVec_sigmoid_approx_compact {d m : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} {ε : ℝ}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hε : 0 < ε) :
    ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ : Fin N → ℝ)
      (W₂ : Matrix (Fin m) (Fin N) ℝ) (b₂ : Fin m → ℝ),
      ∀ x ∈ K,
        ‖realizeEuclid (singleHiddenLayerVec W₁ b₁ W₂ b₂) Real.sigmoid
          (rfl : _ = d) (rfl : _ = m) x - f x‖ < ε := by
  induction m generalizing ε with
  | zero =>
    refine ⟨0, 0, 0, 0, 0, fun x _ ↦ ?_⟩
    let v : EuclideanSpace ℝ (Fin 0) :=
      realizeEuclid (singleHiddenLayerVec (0 : Matrix (Fin 0) (Fin d) ℝ) 0 0 0)
        Real.sigmoid (rfl : _ = d) (rfl : _ = 0) x - f x
    change ‖v‖ < ε
    rw [Subsingleton.elim v (0 : EuclideanSpace ℝ (Fin 0)), norm_zero]
    exact hε
  | succ m ih =>
    let fInit : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) :=
      fun x ↦ WithLp.toLp 2 fun i : Fin m ↦ f x i.castSucc
    let fLast : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ f x (Fin.last m)
    have hfInit : ContinuousOn fInit K := by
      refine (PiLp.continuous_toLp 2 _).comp_continuousOn ?_
      rw [continuousOn_pi]
      intro i
      exact ((continuous_apply i.castSucc).comp (PiLp.continuous_ofLp 2 _)).comp_continuousOn hf
    have hfLast : ContinuousOn fLast K :=
      ((continuous_apply (Fin.last m)).comp (PiLp.continuous_ofLp 2 _)).comp_continuousOn hf
    obtain ⟨N₁, W₁, b₁, W₂, b₂, hInit⟩ := ih hfInit (half_pos hε)
    obtain ⟨N₂, W₁', b₁', w₂', b₂', hLast⟩ :=
      exists_singleHiddenLayer_sigmoid_approx_compact hK hfLast (half_pos hε)
    let W₁Tot : Matrix (Fin (N₁ + N₂)) (Fin d) ℝ :=
      Matrix.of fun k j ↦ Fin.addCases (fun k₁ ↦ W₁ k₁ j) (fun k₂ ↦ W₁' k₂ j) k
    let b₁Tot : Fin (N₁ + N₂) → ℝ := Fin.addCases b₁ b₁'
    let W₂Tot : Matrix (Fin (m + 1)) (Fin (N₁ + N₂)) ℝ :=
      Matrix.of fun i k ↦
        Fin.lastCases (Fin.addCases (fun _ ↦ 0) w₂' k)
          (fun i₀ ↦ Fin.addCases (W₂ i₀) (fun _ ↦ 0) k) i
    let b₂Tot : Fin (m + 1) → ℝ := Fin.lastCases b₂' b₂
    refine ⟨N₁ + N₂, W₁Tot, b₁Tot, W₂Tot, b₂Tot, fun x hx ↦ ?_⟩
    have hl : ∀ k₁ : Fin N₁, (W₁Tot.mulVec x.ofLp) (Fin.castAdd N₂ k₁) = (W₁.mulVec x.ofLp) k₁ :=
      fun k₁ ↦ by simp [W₁Tot, Matrix.mulVec, dotProduct]
    have hr : ∀ k₂ : Fin N₂, (W₁Tot.mulVec x.ofLp) (Fin.natAdd N₁ k₂) = (W₁'.mulVec x.ofLp) k₂ :=
      fun k₂ ↦ by simp [W₁Tot, Matrix.mulVec, dotProduct]
    let diffTot : EuclideanSpace ℝ (Fin (m + 1)) :=
      realizeEuclid (singleHiddenLayerVec W₁Tot b₁Tot W₂Tot b₂Tot) Real.sigmoid
        (rfl : _ = d) (rfl : _ = m + 1) x - f x
    let diffInit : EuclideanSpace ℝ (Fin m) :=
      realizeEuclid (singleHiddenLayerVec W₁ b₁ W₂ b₂) Real.sigmoid
        (rfl : _ = d) (rfl : _ = m) x - fInit x
    let diffLast : ℝ :=
      (ANN.singleHiddenLayer W₁' b₁' w₂' b₂').realizeEuclidScalar Real.sigmoid rfl rfl x -
        fLast x
    have hcoord_init : ∀ i₀ : Fin m, diffTot i₀.castSucc = diffInit i₀ := fun i₀ ↦ by
      simp only [diffTot, diffInit, PiLp.sub_apply, realizeEuclid_singleHiddenLayerVec,
        Fin.sum_univ_add, W₂Tot, b₂Tot, b₁Tot, Matrix.of_apply, Fin.lastCases_castSucc,
        Fin.addCases_left, Fin.addCases_right, hl, zero_mul, Finset.sum_const_zero, add_zero,
        fInit]
    have hcoord_last : diffTot (Fin.last m) = diffLast := by
      dsimp only [diffTot, diffLast, fLast]
      rw [PiLp.sub_apply, realizeEuclid_singleHiddenLayerVec,
        ANN.realizeEuclidScalar_singleHiddenLayer]
      simp only [Fin.sum_univ_add, W₂Tot, b₂Tot, b₁Tot, Matrix.of_apply, Fin.lastCases_last,
        Fin.addCases_left, Fin.addCases_right, hr, zero_mul, Finset.sum_const_zero, zero_add]
    have hsq_tot : ‖diffTot‖ ^ 2 = ‖diffInit‖ ^ 2 + |diffLast| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
      simp only [hcoord_init, hcoord_last, Real.norm_eq_abs]
    have h1 : ‖diffInit‖ ^ 2 < (ε / 2) ^ 2 :=
      sq_lt_sq.mpr
        (by rw [abs_of_nonneg (norm_nonneg _), abs_of_pos (half_pos hε)]; exact hInit x hx)
    have h2 : |diffLast| ^ 2 < (ε / 2) ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_abs, abs_of_pos (half_pos hε)]; exact hLast x hx)
    have hsq_lt : ‖diffTot‖ ^ 2 < ε ^ 2 := by
      rw [hsq_tot]
      have hpos : 0 < ε ^ 2 := sq_pos_of_pos hε
      linarith
    have habs_lt : |‖diffTot‖| < |ε| := sq_lt_sq.mp hsq_lt
    rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hε] at habs_lt
    exact habs_lt

end RectangularEuclid

end Papers.arxiv_2406_12264
