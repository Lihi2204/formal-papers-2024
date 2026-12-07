module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Lav R.
   Varshney, "Federated Learning via Lattice Joint Source-Channel Coding", arXiv:2403.01023
   (v1), https://arxiv.org/abs/2403.01023. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.InformationTheory.RateDistortion.LatticeQuantizer.VoronoiCode
public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# FedCPU Definitions: System Model, Lattice Quantization, and Two-Layer Receiver

Core mathematical definitions for the `FedCPU` federated learning framework via lattice joint
source-channel coding from Seyed Mohammad Azimi-Abarghouyi and Lav R. Varshney,
*Federated Learning via Lattice Joint Source-Channel Coding*, `arXiv:2403.01023v1`.

## Main declarations

- `Papers.arxiv_2403_01023.fedAvgLocalIterate`, `Papers.arxiv_2403_01023.fedAvgLocalUpdate`,
  `Papers.arxiv_2403_01023.fedAvgIdealGlobalUpdate`,
  `Papers.arxiv_2403_01023.fedAvgGlobalModel` (Section II-B)
- `Papers.arxiv_2403_01023.generatorLattice`, `Papers.arxiv_2403_01023.latticeQuantizer`,
  `Papers.arxiv_2403_01023.voronoiRegion`,
  `Papers.arxiv_2403_01023.quantizerVoronoiRegion`,
  `Papers.arxiv_2403_01023.latticePerDimSecondMoment`,
  `Papers.arxiv_2403_01023.generatorPerDimSecondMoment` (Section II-C, Definitions 1–4)
- `Papers.arxiv_2403_01023.empiricalMean`, `Papers.arxiv_2403_01023.empiricalVar`,
  `Papers.arxiv_2403_01023.empiricalStd`, `Papers.arxiv_2403_01023.normalizeUpdate`,
  `Papers.arxiv_2403_01023.quantizedUpdate`, `Papers.arxiv_2403_01023.quantizationError`,
  `Papers.arxiv_2403_01023.transmitSignal` (Section III-A)
- `Papers.arxiv_2403_01023.complexToRealMat`,
  `Papers.arxiv_2403_01023.complexToRealSignal`,
  `Papers.arxiv_2403_01023.realReceivedSignal`,
  `Papers.arxiv_2403_01023.equalizeSignal`,
  `Papers.arxiv_2403_01023.equalizedScaledSignal`,
  `Papers.arxiv_2403_01023.decodedLatticePoint`,
  `Papers.arxiv_2403_01023.effectiveDecodingNoise`,
  `Papers.arxiv_2403_01023.dmse`, `Papers.arxiv_2403_01023.optimalEqualizer`,
  `Papers.arxiv_2403_01023.globalUpdateEstimate`, `Papers.arxiv_2403_01023.qmse`,
  `Papers.arxiv_2403_01023.optimalEta`, `Papers.arxiv_2403_01023.coeffObjective`,
  `Papers.arxiv_2403_01023.coeffRelaxedSet` (Section III-B)

## Source correspondence

Corresponds to `isit_arXiv2.tex` (`arXiv:2403.01023v1`):
- `isit_arXiv2.tex:193-214` (Eq. (2)): `fedAvgLocalIterate`, `fedAvgLocalUpdate`,
  `fedAvgIdealGlobalUpdate`, `fedAvgGlobalModel`.
- `isit_arXiv2.tex:218-241` (Definitions 1–4): `generatorLattice`, `latticeQuantizer`,
  `voronoiRegion`, `quantizerVoronoiRegion`, `latticePerDimSecondMoment`,
  `generatorPerDimSecondMoment`.
- `isit_arXiv2.tex:251-274`: `empiricalMean`, `empiricalVar`, `empiricalStd`,
  `normalizeUpdate`, `quantizedUpdate`, `quantizationError`, `transmitSignal`.
- `isit_arXiv2.tex:287-476` (Eqs. (5), (8), (9), (13), (14), (15), (16), (19)):
  `complexToRealMat`, `complexToRealSignal`, `realReceivedSignal`, `equalizeSignal`,
  `equalizedScaledSignal`, `decodedLatticePoint`, `effectiveDecodingNoise`, `dmse`,
  `optimalEqualizer`, `globalUpdateEstimate`, `qmse`, `optimalEta`, `coeffObjective`,
  `coeffRelaxedSet`.
-/

public section

open Filter Function MeasureTheory Module PaperLib Set Submodule
open scoped ENNReal Matrix NNReal Pointwise RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2403_01023

section LearningAlgorithm

/-- Local SGD trajectory `w_{k,t,i}` on device `k` at communication round `t` after `i` local
steps, starting from `w0` with step size `μ` and stochastic mini-batch gradients `grad i w`. -/
def fedAvgLocalIterate {s : ℕ} (grad : ℕ → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s))
    (μ : ℝ) (w0 : EuclideanSpace ℝ (Fin s)) : ℕ → EuclideanSpace ℝ (Fin s)
  | 0 => w0
  | i + 1 => fedAvgLocalIterate grad μ w0 i - μ • grad i (fedAvgLocalIterate grad μ w0 i)

/-- Definitional unfolding of `fedAvgLocalIterate` at `0`. -/
@[simp, grind =]
theorem fedAvgLocalIterate_zero {s : ℕ}
    (grad : ℕ → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s))
    (μ : ℝ) (w0 : EuclideanSpace ℝ (Fin s)) :
    fedAvgLocalIterate grad μ w0 0 = w0 := by rfl

/-- Definitional unfolding of `fedAvgLocalIterate` at `i + 1`. -/
@[simp, grind =]
theorem fedAvgLocalIterate_succ {s : ℕ}
    (grad : ℕ → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s))
    (μ : ℝ) (w0 : EuclideanSpace ℝ (Fin s)) (i : ℕ) :
    fedAvgLocalIterate grad μ w0 (i + 1) =
      fedAvgLocalIterate grad μ w0 i - μ • grad i (fedAvgLocalIterate grad μ w0 i) := by rfl

/-- Local model update `Δw_{k,t} = w_{k,t,τ} - w_{k,t,0}` after `τ` local SGD steps. -/
def fedAvgLocalUpdate {s : ℕ} (grad : ℕ → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s))
    (μ : ℝ) (w0 : EuclideanSpace ℝ (Fin s)) (τ : ℕ) : EuclideanSpace ℝ (Fin s) :=
  fedAvgLocalIterate grad μ w0 τ - fedAvgLocalIterate grad μ w0 0

/-- Definitional unfolding of `fedAvgLocalUpdate`. -/
theorem fedAvgLocalUpdate_def {s : ℕ}
    (grad : ℕ → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s))
    (μ : ℝ) (w0 : EuclideanSpace ℝ (Fin s)) (τ : ℕ) :
    fedAvgLocalUpdate grad μ w0 τ =
      fedAvgLocalIterate grad μ w0 τ - fedAvgLocalIterate grad μ w0 0 := by rfl

/-- Ideal equal-weight global model update `Δw_{G,t+1} = (1 / K) ∑_{k=1}^K Δw_{k,t}`
(Eq. (2)). Requires `0 < K` to avoid division-by-zero totalization. -/
def fedAvgIdealGlobalUpdate {K s : ℕ} (Δw : Fin K → EuclideanSpace ℝ (Fin s)) :
    EuclideanSpace ℝ (Fin s) :=
  ((K : ℝ)⁻¹) • ∑ k : Fin K, Δw k

/-- Definitional unfolding of `fedAvgIdealGlobalUpdate`. -/
theorem fedAvgIdealGlobalUpdate_def {K s : ℕ} (Δw : Fin K → EuclideanSpace ℝ (Fin s)) :
    fedAvgIdealGlobalUpdate Δw = ((K : ℝ)⁻¹) • ∑ k : Fin K, Δw k := by rfl

/-- Global `FedAvg` model trajectory `w_{G,t}` under ideal aggregation and broadcast
`w_{k,t+1,0} = w_{G,t+1}`. -/
def fedAvgGlobalModel {K s : ℕ}
    (grad : ℕ → Fin K → ℕ → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s))
    (μ : ℕ → ℝ) (τ : ℕ) (wG0 : EuclideanSpace ℝ (Fin s)) : ℕ → EuclideanSpace ℝ (Fin s)
  | 0 => wG0
  | t + 1 =>
    let wGt := fedAvgGlobalModel grad μ τ wG0 t
    wGt + fedAvgIdealGlobalUpdate fun k ↦ fedAvgLocalUpdate (grad t k) (μ t) wGt τ

/-- Definitional unfolding of `fedAvgGlobalModel` at `0`. -/
@[simp, grind =]
theorem fedAvgGlobalModel_zero {K s : ℕ}
    (grad : ℕ → Fin K → ℕ → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s))
    (μ : ℕ → ℝ) (τ : ℕ) (wG0 : EuclideanSpace ℝ (Fin s)) :
    fedAvgGlobalModel grad μ τ wG0 0 = wG0 := by rfl

/-- Definitional unfolding of `fedAvgGlobalModel` at `t + 1`. -/
@[simp, grind =]
theorem fedAvgGlobalModel_succ {K s : ℕ}
    (grad : ℕ → Fin K → ℕ → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s))
    (μ : ℕ → ℝ) (τ : ℕ) (wG0 : EuclideanSpace ℝ (Fin s)) (t : ℕ) :
    fedAvgGlobalModel grad μ τ wG0 (t + 1) =
      fedAvgGlobalModel grad μ τ wG0 t +
        fedAvgIdealGlobalUpdate fun k ↦
          fedAvgLocalUpdate (grad t k) (μ t) (fedAvgGlobalModel grad μ τ wG0 t) τ := by rfl

end LearningAlgorithm

section LatticePreliminaries

/-- Definition 1 (`isit_arXiv2.tex:218-224`): the lattice `Λ = {G s : s ∈ ℤ^s}` generated by the
columns of `G ∈ ℝ^{s × s}` in `EuclideanSpace ℝ (Fin s)`. -/
def generatorLattice {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) :
    Submodule ℤ (EuclideanSpace ℝ (Fin s)) :=
  G.euclideanColLattice

/-- Definitional unfolding of `generatorLattice`. -/
theorem generatorLattice_def {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) :
    generatorLattice G = G.euclideanColLattice := by rfl

/-- Membership characterization of `generatorLattice G`. -/
theorem mem_generatorLattice_iff {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ)
    (x : EuclideanSpace ℝ (Fin s)) :
    x ∈ generatorLattice G ↔ ∃ z : Fin s → ℤ, WithLp.toLp 2 (G *ᵥ fun j ↦ (z j : ℝ)) = x :=
  Matrix.mem_euclideanColLattice_iff G x

/-- Definition 2 (`isit_arXiv2.tex:225-229`): Euclidean nearest-point lattice quantizer
`Q_Λ : ℝ^s → Λ` associated to a nonsingular generator matrix `G` (`G.det ≠ 0`). -/
def latticeQuantizer {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) (hG : G.det ≠ 0)
    (x : EuclideanSpace ℝ (Fin s)) : EuclideanSpace ℝ (Fin s) :=
  @InformationTheory.lexVoronoiQuantizer s G.euclideanColLattice
    (Matrix.discreteTopology_euclideanColLattice hG) x

/-- Definitional unfolding of `latticeQuantizer`. -/
theorem latticeQuantizer_def {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) (hG : G.det ≠ 0)
    (x : EuclideanSpace ℝ (Fin s)) :
    latticeQuantizer G hG x =
      @InformationTheory.lexVoronoiQuantizer s G.euclideanColLattice
        (Matrix.discreteTopology_euclideanColLattice hG) x := by rfl

/-- Definition 3 (`isit_arXiv2.tex:232-236`): closed fundamental Voronoi region
`V = {x ∈ ℝ^s : ∀ λ ∈ Λ, ‖x‖ ≤ ‖x - λ‖}` around the origin. -/
def voronoiRegion {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) : Set (EuclideanSpace ℝ (Fin s)) :=
  ZLattice.voronoiCell (generatorLattice G)

/-- Definitional unfolding of `voronoiRegion`. -/
theorem voronoiRegion_def {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) :
    voronoiRegion G = ZLattice.voronoiCell (generatorLattice G) := by rfl

/-- Tie-broken decision region `{x ∈ ℝ^s : Q_Λ(x) = 0}` of `latticeQuantizer G hG`, which agrees
almost everywhere with `voronoiRegion G`. -/
def quantizerVoronoiRegion {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) (hG : G.det ≠ 0) :
    Set (EuclideanSpace ℝ (Fin s)) :=
  InformationTheory.quantizerRegion (latticeQuantizer G hG)

/-- Definitional unfolding of `quantizerVoronoiRegion`. -/
theorem quantizerVoronoiRegion_def {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) (hG : G.det ≠ 0) :
    quantizerVoronoiRegion G hG = InformationTheory.quantizerRegion (latticeQuantizer G hG) := by
  rfl

/-- Definition 4 (`isit_arXiv2.tex:238-241`): per-dimension second moment
`σ_q^2 = (∫_V ‖x‖^2 dx) / (s * ∫_V dx)` of a lattice `L ⊆ ℝ^s` (`0 < s`). -/
def latticePerDimSecondMoment {s : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin s))) : ℝ :=
  InformationTheory.voronoiSecondMoment L / (s : ℝ)

/-- Definitional unfolding of `latticePerDimSecondMoment`. -/
theorem latticePerDimSecondMoment_def {s : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin s))) :
    latticePerDimSecondMoment L = InformationTheory.voronoiSecondMoment L / (s : ℝ) := by rfl

/-- Per-dimension second moment `σ_q^2(G)` of the lattice generated by `G ∈ ℝ^{s × s}`. -/
def generatorPerDimSecondMoment {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) : ℝ :=
  latticePerDimSecondMoment (generatorLattice G)

/-- Definitional unfolding of `generatorPerDimSecondMoment`. -/
theorem generatorPerDimSecondMoment_def {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) :
    generatorPerDimSecondMoment G = latticePerDimSecondMoment (generatorLattice G) := by rfl

end LatticePreliminaries

section TransmissionScheme

/-- Empirical entrywise mean `ϑ_k = (1 / s) ∑_{i=1}^s δw_{k,i}` of a model update vector
`Δw_k ∈ ℝ^s` (`isit_arXiv2.tex:254`). Guarded by `0 < s` in downstream theorems. -/
def empiricalMean {s : ℕ} (Δw : EuclideanSpace ℝ (Fin s)) : ℝ :=
  (∑ i : Fin s, Δw i) / (s : ℝ)

/-- Definitional unfolding of `empiricalMean`. -/
theorem empiricalMean_def {s : ℕ} (Δw : EuclideanSpace ℝ (Fin s)) :
    empiricalMean Δw = (∑ i : Fin s, Δw i) / (s : ℝ) := by rfl

/-- Empirical entrywise variance `σ_k^2 = (1 / s) ∑_{i=1}^s (δw_{k,i} - ϑ_k)^2`
(`isit_arXiv2.tex:255`). -/
def empiricalVar {s : ℕ} (Δw : EuclideanSpace ℝ (Fin s)) : ℝ :=
  (∑ i : Fin s, (Δw i - empiricalMean Δw) ^ 2) / (s : ℝ)

/-- Definitional unfolding of `empiricalVar`. -/
theorem empiricalVar_def {s : ℕ} (Δw : EuclideanSpace ℝ (Fin s)) :
    empiricalVar Δw = (∑ i : Fin s, (Δw i - empiricalMean Δw) ^ 2) / (s : ℝ) := by rfl

/-- Empirical entrywise standard deviation `σ_k = √(σ_k^2)` (`isit_arXiv2.tex:253-256`). -/
def empiricalStd {s : ℕ} (Δw : EuclideanSpace ℝ (Fin s)) : ℝ :=
  Real.sqrt (empiricalVar Δw)

/-- Definitional unfolding of `empiricalStd`. -/
theorem empiricalStd_def {s : ℕ} (Δw : EuclideanSpace ℝ (Fin s)) :
    empiricalStd Δw = Real.sqrt (empiricalVar Δw) := by rfl

/-- Normalized model update `Δŵ_k = (Δw_k - ϑ_k 1) / σ_k` (`isit_arXiv2.tex:253`). Guarded by
`0 < empiricalStd Δw` in downstream theorems. -/
def normalizeUpdate {s : ℕ} (Δw : EuclideanSpace ℝ (Fin s)) : EuclideanSpace ℝ (Fin s) :=
  WithLp.toLp 2 fun i : Fin s ↦ (Δw i - empiricalMean Δw) / empiricalStd Δw

/-- Coordinate evaluation of `normalizeUpdate`. -/
@[simp, grind =]
theorem normalizeUpdate_apply {s : ℕ} (Δw : EuclideanSpace ℝ (Fin s)) (i : Fin s) :
    normalizeUpdate Δw i = (Δw i - empiricalMean Δw) / empiricalStd Δw := by rfl

/-- Dithered lattice-quantized update `Δw̄_k = Q_Λ(Δŵ_k + d_k)` (`isit_arXiv2.tex:263`). -/
def quantizedUpdate {s : ℕ} (Q : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s))
    (ΔwHat d : EuclideanSpace ℝ (Fin s)) : EuclideanSpace ℝ (Fin s) :=
  Q (ΔwHat + d)

/-- Definitional unfolding of `quantizedUpdate`. -/
theorem quantizedUpdate_def {s : ℕ} (Q : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s))
    (ΔwHat d : EuclideanSpace ℝ (Fin s)) :
    quantizedUpdate Q ΔwHat d = Q (ΔwHat + d) := by rfl

/-- Subtractive quantization error `ε_k = Q_Λ(Δŵ_k + d_k) - d_k - Δŵ_k`
(`isit_arXiv2.tex:265`). -/
def quantizationError {s : ℕ} (Q : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s))
    (ΔwHat d : EuclideanSpace ℝ (Fin s)) : EuclideanSpace ℝ (Fin s) :=
  quantizedUpdate Q ΔwHat d - d - ΔwHat

/-- Definitional unfolding of `quantizationError`. -/
theorem quantizationError_def {s : ℕ} (Q : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s))
    (ΔwHat d : EuclideanSpace ℝ (Fin s)) :
    quantizationError Q ΔwHat d = quantizedUpdate Q ΔwHat d - d - ΔwHat := by rfl

/-- Power-scaled transmit signal `x_k = √(P / (1 + 2 σ_q^2)) Δw̄_k` (`isit_arXiv2.tex:269`). -/
def transmitSignal {s : ℕ} (P sq : ℝ) (wBar : EuclideanSpace ℝ (Fin s)) :
    EuclideanSpace ℝ (Fin s) :=
  Real.sqrt (P / (1 + 2 * sq)) • wBar

/-- Definitional unfolding of `transmitSignal`. -/
theorem transmitSignal_def {s : ℕ} (P sq : ℝ) (wBar : EuclideanSpace ℝ (Fin s)) :
    transmitSignal P sq wBar = Real.sqrt (P / (1 + 2 * sq)) • wBar := by rfl

end TransmissionScheme

section AggregationScheme

/-- Stacked real-valued channel matrix `H = [Re(H^c); Im(H^c)] ∈ ℝ^{(M + M) × K}`
(`isit_arXiv2.tex:294-297`). -/
def complexToRealMat {M K : ℕ} (Hc : Matrix (Fin M) (Fin K) ℂ) : Matrix (Fin (M + M)) (Fin K) ℝ :=
  Matrix.of fun r k ↦ Fin.addCases (fun m ↦ (Hc m k).re) (fun m ↦ (Hc m k).im) r

/-- Entry evaluation of `complexToRealMat` on top (real-part) rows. -/
@[simp, grind =]
theorem complexToRealMat_castAdd {M K : ℕ} (Hc : Matrix (Fin M) (Fin K) ℂ)
    (m : Fin M) (k : Fin K) :
    complexToRealMat Hc (Fin.castAdd M m) k = (Hc m k).re := by
  simp [complexToRealMat]

/-- Entry evaluation of `complexToRealMat` on bottom (imaginary-part) rows. -/
@[simp, grind =]
theorem complexToRealMat_addNat {M K : ℕ} (Hc : Matrix (Fin M) (Fin K) ℂ)
    (m : Fin M) (k : Fin K) :
    complexToRealMat Hc (m.addNat M) k = (Hc m k).im := by
  simp [complexToRealMat, Fin.addCases]

/-- Stacked real-valued signal/noise matrix `[Re(V); Im(V)] ∈ ℝ^{(M + M) × s}`
(`isit_arXiv2.tex:293-299`). -/
def complexToRealSignal {M s : ℕ} (Vc : Matrix (Fin M) (Fin s) ℂ) :
    Matrix (Fin (M + M)) (Fin s) ℝ :=
  Matrix.of fun r j ↦ Fin.addCases (fun m ↦ (Vc m j).re) (fun m ↦ (Vc m j).im) r

/-- Entry evaluation of `complexToRealSignal` on top (real-part) rows. -/
@[simp, grind =]
theorem complexToRealSignal_castAdd {M s : ℕ} (Vc : Matrix (Fin M) (Fin s) ℂ)
    (m : Fin M) (j : Fin s) :
    complexToRealSignal Vc (Fin.castAdd M m) j = (Vc m j).re := by
  simp [complexToRealSignal]

/-- Entry evaluation of `complexToRealSignal` on bottom (imaginary-part) rows. -/
@[simp, grind =]
theorem complexToRealSignal_addNat {M s : ℕ} (Vc : Matrix (Fin M) (Fin s) ℂ)
    (m : Fin M) (j : Fin s) :
    complexToRealSignal Vc (m.addNat M) j = (Vc m j).im := by
  simp [complexToRealSignal, Fin.addCases]

/-- Real-valued multiple-access received signal `Y = H X + Z` (Eq. (5),
`isit_arXiv2.tex:291`). -/
def realReceivedSignal {M K s : ℕ} (H : Matrix (Fin (M + M)) (Fin K) ℝ)
    (X : Matrix (Fin K) (Fin s) ℝ) (Z : Matrix (Fin (M + M)) (Fin s) ℝ) :
    Matrix (Fin (M + M)) (Fin s) ℝ :=
  H * X + Z

/-- Definitional unfolding of `realReceivedSignal`. -/
theorem realReceivedSignal_def {M K s : ℕ} (H : Matrix (Fin (M + M)) (Fin K) ℝ)
    (X : Matrix (Fin K) (Fin s) ℝ) (Z : Matrix (Fin (M + M)) (Fin s) ℝ) :
    realReceivedSignal H X Z = H * X + Z := by rfl

/-- Equalized received vector `bᵀ Y ∈ ℝ^s` (`isit_arXiv2.tex:304`). -/
def equalizeSignal {M s : ℕ} (b : Fin (M + M) → ℝ) (Y : Matrix (Fin (M + M)) (Fin s) ℝ) :
    EuclideanSpace ℝ (Fin s) :=
  WithLp.toLp 2 (b ᵥ* Y)

/-- Coordinate evaluation of `equalizeSignal`. -/
@[simp, grind =]
theorem equalizeSignal_apply {M s : ℕ} (b : Fin (M + M) → ℝ)
    (Y : Matrix (Fin (M + M)) (Fin s) ℝ) (j : Fin s) :
    equalizeSignal b Y j = (b ᵥ* Y) j := by rfl

/-- Scaled equalized signal `√((1 + 2 σ_q^2) / P) bᵀ Y ∈ ℝ^s` fed to `Q_Λ`
(`isit_arXiv2.tex:316`). -/
def equalizedScaledSignal {M s : ℕ} (P sq : ℝ) (b : Fin (M + M) → ℝ)
    (Y : Matrix (Fin (M + M)) (Fin s) ℝ) : EuclideanSpace ℝ (Fin s) :=
  Real.sqrt ((1 + 2 * sq) / P) • equalizeSignal b Y

/-- Definitional unfolding of `equalizedScaledSignal`. -/
theorem equalizedScaledSignal_def {M s : ℕ} (P sq : ℝ) (b : Fin (M + M) → ℝ)
    (Y : Matrix (Fin (M + M)) (Fin s) ℝ) :
    equalizedScaledSignal P sq b Y = Real.sqrt ((1 + 2 * sq) / P) • equalizeSignal b Y := by rfl

/-- Layer-1 decoded lattice point `Q_Λ(√((1 + 2 σ_q^2) / P) bᵀ Y)` (`isit_arXiv2.tex:316`). -/
def decodedLatticePoint {M s : ℕ} (Q : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s))
    (P sq : ℝ) (b : Fin (M + M) → ℝ) (Y : Matrix (Fin (M + M)) (Fin s) ℝ) :
    EuclideanSpace ℝ (Fin s) :=
  Q (equalizedScaledSignal P sq b Y)

/-- Definitional unfolding of `decodedLatticePoint`. -/
theorem decodedLatticePoint_def {M s : ℕ}
    (Q : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s))
    (P sq : ℝ) (b : Fin (M + M) → ℝ) (Y : Matrix (Fin (M + M)) (Fin s) ℝ) :
    decodedLatticePoint Q P sq b Y = Q (equalizedScaledSignal P sq b Y) := by rfl

/-- Effective decoding noise `√((1 + 2 σ_q^2)/P) (bᵀ H - aᵀ) X + √((1 + 2 σ_q^2)/P) bᵀ Z`
(`isit_arXiv2.tex:329`). -/
def effectiveDecodingNoise {M K s : ℕ} (P sq : ℝ) (H : Matrix (Fin (M + M)) (Fin K) ℝ)
    (a : Fin K → ℝ) (b : Fin (M + M) → ℝ) (X : Matrix (Fin K) (Fin s) ℝ)
    (Z : Matrix (Fin (M + M)) (Fin s) ℝ) : EuclideanSpace ℝ (Fin s) :=
  Real.sqrt ((1 + 2 * sq) / P) • WithLp.toLp 2 ((b ᵥ* H - a) ᵥ* X) +
    Real.sqrt ((1 + 2 * sq) / P) • WithLp.toLp 2 (b ᵥ* Z)

/-- Definitional unfolding of `effectiveDecodingNoise`. -/
theorem effectiveDecodingNoise_def {M K s : ℕ} (P sq : ℝ)
    (H : Matrix (Fin (M + M)) (Fin K) ℝ) (a : Fin K → ℝ) (b : Fin (M + M) → ℝ)
    (X : Matrix (Fin K) (Fin s) ℝ) (Z : Matrix (Fin (M + M)) (Fin s) ℝ) :
    effectiveDecodingNoise P sq H a b X Z =
      Real.sqrt ((1 + 2 * sq) / P) • WithLp.toLp 2 ((b ᵥ* H - a) ᵥ* X) +
        Real.sqrt ((1 + 2 * sq) / P) • WithLp.toLp 2 (b ᵥ* Z) := by rfl

/-- Decoding mean squared error `DMSE(a, b) = (1 + 2 σ_q^2) (‖bᵀ H - aᵀ‖^2 + (1 / SNR) ‖b‖^2)`
(Eq. (8), `isit_arXiv2.tex:332-335`). Guarded by `0 < snr` in downstream theorems. -/
def dmse {M K : ℕ} (H : Matrix (Fin (M + M)) (Fin K) ℝ) (sq snr : ℝ)
    (a : Fin K → ℝ) (b : Fin (M + M) → ℝ) : ℝ :=
  (1 + 2 * sq) * ((∑ k : Fin K, ((b ᵥ* H) k - a k) ^ 2) + snr⁻¹ * ∑ r : Fin (M + M), b r ^ 2)

/-- Definitional unfolding of `dmse`. -/
theorem dmse_def {M K : ℕ} (H : Matrix (Fin (M + M)) (Fin K) ℝ) (sq snr : ℝ)
    (a : Fin K → ℝ) (b : Fin (M + M) → ℝ) :
    dmse H sq snr a b =
      (1 + 2 * sq) *
        ((∑ k : Fin K, ((b ᵥ* H) k - a k) ^ 2) + snr⁻¹ * ∑ r : Fin (M + M), b r ^ 2) := by
  rfl

/-- Theorem 1 (Eq. (9), `isit_arXiv2.tex:337-343`): optimal MMSE equalization vector
`b_opt = ((1 / SNR) I + H Hᵀ)⁻¹ H a`. -/
def optimalEqualizer {M K : ℕ} (H : Matrix (Fin (M + M)) (Fin K) ℝ) (snr : ℝ)
    (a : Fin K → ℝ) : Fin (M + M) → ℝ :=
  (snr⁻¹ • (1 : Matrix (Fin (M + M)) (Fin (M + M)) ℝ) + H * Hᵀ)⁻¹ *ᵥ (H *ᵥ a)

/-- Definitional unfolding of `optimalEqualizer`. -/
theorem optimalEqualizer_def {M K : ℕ} (H : Matrix (Fin (M + M)) (Fin K) ℝ) (snr : ℝ)
    (a : Fin K → ℝ) :
    optimalEqualizer H snr a =
      (snr⁻¹ • (1 : Matrix (Fin (M + M)) (Fin (M + M)) ℝ) + H * Hᵀ)⁻¹ *ᵥ (H *ᵥ a) := by rfl

/-- Layer-2 receiver global model update estimate (Eq. (13),
`isit_arXiv2.tex:380-387`):
`Δw_G = (u_dec - ∑_k a_k d_k) / (η 1ᵀ a) + (1 / (1ᵀ a)) ∑_k a_k ϑ_k 1`.
Guarded by `∑ k, a k ≠ 0` and `η ≠ 0` in downstream theorems. -/
def globalUpdateEstimate {K s : ℕ} (uDec : EuclideanSpace ℝ (Fin s))
    (d : Fin K → EuclideanSpace ℝ (Fin s)) (ϑ : Fin K → ℝ) (a : Fin K → ℝ) (η : ℝ) :
    EuclideanSpace ℝ (Fin s) :=
  let sumA : ℝ := ∑ k : Fin K, a k
  ((η * sumA)⁻¹) • (uDec - ∑ k : Fin K, a k • d k) +
    ((sumA)⁻¹ * ∑ k : Fin K, a k * ϑ k) • WithLp.toLp 2 (fun _ : Fin s ↦ (1 : ℝ))

/-- Definitional unfolding of `globalUpdateEstimate`. -/
theorem globalUpdateEstimate_def {K s : ℕ} (uDec : EuclideanSpace ℝ (Fin s))
    (d : Fin K → EuclideanSpace ℝ (Fin s)) (ϑ : Fin K → ℝ) (a : Fin K → ℝ) (η : ℝ) :
    globalUpdateEstimate uDec d ϑ a η =
      ((η * ∑ k : Fin K, a k)⁻¹) • (uDec - ∑ k : Fin K, a k • d k) +
        (((∑ k : Fin K, a k)⁻¹) * ∑ k : Fin K, a k * ϑ k) •
          WithLp.toLp 2 (fun _ : Fin s ↦ (1 : ℝ)) := by rfl

/-- Quantization mean squared error (Eq. (15), `isit_arXiv2.tex:400-406`):
`QMSE(a, η) = (1 / (1ᵀ a)^2) (aᵀ ((1/η) I - diag(σ))^2 a + (1/η^2) ‖a‖^2 σ_q^2)`.
Guarded by `∑ k, a k ≠ 0` and `η ≠ 0` in downstream theorems. -/
def qmse {K : ℕ} (sq : ℝ) (σ : Fin K → ℝ) (a : Fin K → ℝ) (η : ℝ) : ℝ :=
  ((∑ k : Fin K, a k) ^ 2)⁻¹ *
    ((∑ k : Fin K, a k ^ 2 * (η⁻¹ - σ k) ^ 2) + (η⁻¹) ^ 2 * (∑ k : Fin K, a k ^ 2) * sq)

/-- Definitional unfolding of `qmse`. -/
theorem qmse_def {K : ℕ} (sq : ℝ) (σ : Fin K → ℝ) (a : Fin K → ℝ) (η : ℝ) :
    qmse sq σ a η =
      ((∑ k : Fin K, a k) ^ 2)⁻¹ *
        ((∑ k : Fin K, a k ^ 2 * (η⁻¹ - σ k) ^ 2) + (η⁻¹) ^ 2 * (∑ k : Fin K, a k ^ 2) * sq) := by
  rfl

/-- Theorem 2 (Eq. (16), `isit_arXiv2.tex:433-438`): optimal receiver normalizing factor
`η_opt = ((1 + σ_q^2) ‖a‖^2) / (aᵀ diag(σ) a)`. Guarded by `∑ k, a k ^ 2 * σ k ≠ 0`. -/
def optimalEta {K : ℕ} (sq : ℝ) (σ : Fin K → ℝ) (a : Fin K → ℝ) : ℝ :=
  ((1 + sq) * ∑ k : Fin K, a k ^ 2) / ∑ k : Fin K, a k ^ 2 * σ k

/-- Definitional unfolding of `optimalEta`. -/
theorem optimalEta_def {K : ℕ} (sq : ℝ) (σ : Fin K → ℝ) (a : Fin K → ℝ) :
    optimalEta sq σ a = ((1 + sq) * ∑ k : Fin K, a k ^ 2) / ∑ k : Fin K, a k ^ 2 * σ k := by rfl

/-- Coefficient selection quadratic objective `aᵀ (I + SNR Hᵀ H)⁻¹ a` (`isit_arXiv2.tex:470-475`).
-/
def coeffObjective {M K : ℕ} (H : Matrix (Fin (M + M)) (Fin K) ℝ) (snr : ℝ)
    (a : Fin K → ℝ) : ℝ :=
  a ⬝ᵥ (((1 : Matrix (Fin K) (Fin K) ℝ) + snr • (Hᵀ * H))⁻¹ *ᵥ a)

/-- Definitional unfolding of `coeffObjective`. -/
theorem coeffObjective_def {M K : ℕ} (H : Matrix (Fin (M + M)) (Fin K) ℝ) (snr : ℝ)
    (a : Fin K → ℝ) :
    coeffObjective H snr a =
      a ⬝ᵥ (((1 : Matrix (Fin K) (Fin K) ℝ) + snr • (Hᵀ * H))⁻¹ *ᵥ a) := by rfl

/-- Convex relaxation feasible set `{a ∈ ℝ^K : ∀ k, 1 ≤ a_k}` (`isit_arXiv2.tex:473-475`). -/
def coeffRelaxedSet (K : ℕ) : Set (Fin K → ℝ) :=
  {a : Fin K → ℝ | ∀ k : Fin K, 1 ≤ a k}

/-- Membership characterization of `coeffRelaxedSet`. -/
@[simp, grind =]
theorem mem_coeffRelaxedSet_iff {K : ℕ} {a : Fin K → ℝ} :
    a ∈ coeffRelaxedSet K ↔ ∀ k : Fin K, 1 ≤ a k := by rfl

end AggregationScheme

end Papers.arxiv_2403_01023

end
