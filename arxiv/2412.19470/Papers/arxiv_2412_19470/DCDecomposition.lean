module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingze Ding, Zijian Zhou, Xiaodan Shao,
   Bingli Jiao, Rui Zhang, "Movable Antenna-Aided Near-Field Integrated Sensing and
   Communication", arXiv:2412.19470 (v1), https://arxiv.org/abs/2412.19470, DOI:
   https://doi.org/10.1109/TWC.2025.3584833. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19470.MetricsAndFormulation
public import Mathlib.Analysis.Convex.Function

import PaperLib.Analysis.Matrix.OperatorInterpolation
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Difference-of-Concave Decomposition and Component Concavity

This module formalizes the first part of Section III-A2 (`MA_ISAC.tex:184-220`) of
`arXiv:2412.19470v1`: rank-one covariance lifting C3 $\leftrightarrow$ C3a--C3c (problems
(20)--(21)), the printed objective $\widetilde{\mathrm{WSR}}$ (equations (22), (23)--(28)) alongside
the repaired coherent difference-of-concave (DC) decomposition matching `weightedSumRateMat`, the
real trace-inner-product linear functional `scaGradCLM`, and concavity of all printed and coherent
logarithmic component functions on the positive semidefinite resource cone `scaCone`.

## Main declarations

- `Papers.arxiv_2412_19470.SCAVars`, `scaCone`, `convex_scaCone`: inner-layer covariance/power
  carrier and convex PSD/nonnegative cone.
- `Papers.arxiv_2412_19470.isFeasibleDLBeamforming_iff_outerProd`,
  `exists_beamformers_of_rankOne_covariance`: exact equivalence between C3 (problem (20)) and
  C3a--C3c (problem (21)).
- `Papers.arxiv_2412_19470.alpha1`, `alpha2`, `alpha3`, `beta1`, `beta2`, `beta3`, `tildeWSR`:
  literal printed DC components (22), (23)--(28).
- `Papers.arxiv_2412_19470.coherentAlpha1`, `coherentAlpha2`, `coherentBeta1`, `coherentBeta2`,
  `coherentTildeWSR`, `weightedSumRateMat_eq_coherent_dc`: repaired coherent DC decomposition
  retaining all echo/SI cross-terms of $\mathbf{A}_l$ and $\mathbf{A}$ so the DC objective matches
  `weightedSumRateMat` identically.
- `Papers.arxiv_2412_19470.scaGradCLM`, `concaveOn_alpha1`--`concaveOn_beta3`,
  `concaveOn_coherentAlpha1`--`concaveOn_coherentBeta2`: real trace-inner-product continuous linear
  functionals and concavity of every component on `scaCone`.

## Source correspondence

- Section III-A2, `MA_ISAC.tex:184-220`, equations (20)--(28) (`\label{max_sca1}`,
  `\label{alpha_1}`--`\label{beta_3}`).

## Formalization Notes

Equations (22), (23)--(28) (`\label{ccv_R}`, `\label{alpha_1}`--`\label{beta_3}`,
`MA_ISAC.tex:204-218`) expand $\mathbf{u}_l^H \mathbf{A}_l \mathbf{R} \mathbf{A}_l^H \mathbf{u}_l$
and $\mathbf{b}_j^H \mathbf{A} \mathbf{R} \mathbf{A}^H \mathbf{b}_j$ incoherently as sums of
individual target and SI terms, omitting the cross-terms of
$\mathbf{A}_l = \sum_{i \ne l} \mathbf{G}_i + \mathbf{H}_{\mathrm{SI}}$ and
$\mathbf{A} = \sum_l \mathbf{G}_l + \mathbf{H}_{\mathrm{SI}}$ present in (9) and (11). Both the
literal printed functions (`alpha1`, `alpha2`, `beta1`, `beta2`, `tildeWSR`) and the repaired
coherent functions (`coherentAlpha1`, `coherentAlpha2`, `coherentBeta1`, `coherentBeta2`,
`coherentTildeWSR`) are formalized here; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2412_19470

open Matrix Complex BigOperators
open scoped ComplexOrder ComplexInnerProductSpace

noncomputable section

/-! ### Part 1: Rank-1 Covariance Lifting Equivalence and Cyclic Trace Identities -/

/-- Tuple of inner-layer transmit variables $(\{\mathbf{S}_l\}, \{\mathbf{W}_k\}, \{p_j\})$. -/
abbrev SCAVars (N K J L : ℕ) : Type :=
  (Fin L → Matrix (Fin N) (Fin N) ℂ) × (Fin K → Matrix (Fin N) (Fin N) ℂ) × (Fin J → ℝ)

/-- PSD covariance and nonnegative uplink power cone $\{(\mathbf{S}, \mathbf{W}, \mathbf{p}) :
\mathbf{S}_l \succeq \mathbf{0}, \mathbf{W}_k \succeq \mathbf{0}, p_j \ge 0\}$. -/
def scaCone (N K J L : ℕ) : Set (SCAVars N K J L) :=
  {x | (∀ l, (x.1 l).PosSemidef) ∧ (∀ k, (x.2.1 k).PosSemidef) ∧ (∀ j, 0 ≤ x.2.2 j)}

@[simp]
theorem mem_scaCone_iff {N K J L : ℕ} (x : SCAVars N K J L) :
    x ∈ scaCone N K J L ↔
      (∀ l, (x.1 l).PosSemidef) ∧ (∀ k, (x.2.1 k).PosSemidef) ∧ (∀ j, 0 ≤ x.2.2 j) := by
  rfl

/-- Under $\mathbf{W}_k = \mathbf{w}_k \mathbf{w}_k^H$, C3a--C3c are equivalent to C3. -/
theorem isFeasibleDLBeamforming_iff_outerProd {N K L : ℕ} (P_D_max : ℝ)
    (S : Fin L → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → EuclideanSpace ℂ (Fin N)) :
    IsFeasibleDLCovariance P_D_max S (fun k => outerProd (w k) (w k)) ∧
        IsRankOneFamily (fun k => outerProd (w k) (w k)) ↔
      IsFeasibleDLBeamforming P_D_max S w := by
  simp only [isFeasibleDLCovariance_iff, isRankOneFamily_iff, isFeasibleDLBeamforming_iff,
    rclike_re_trace_outerProd_self]
  exact ⟨fun ⟨⟨hS, _, hP⟩, _⟩ => ⟨hS, hP⟩, fun ⟨hS, hP⟩ =>
    ⟨⟨hS, fun k => posSemidef_outerProd_self (w k), hP⟩,
      fun k => rank_outerProd_le_one (w k) (w k)⟩⟩

/-- Rank-one covariance lifting equivalence: C3a--C3c hold iff $\mathbf{W}_k =
\mathbf{w}_k \mathbf{w}_k^H$ for some beamformer family $\mathbf{w}$ satisfying C3. -/
theorem exists_beamformers_of_rankOne_covariance {N K L : ℕ} (P_D_max : ℝ)
    (S : Fin L → Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin N) (Fin N) ℂ) :
    IsFeasibleDLCovariance P_D_max S W ∧ IsRankOneFamily W ↔
      ∃ w : Fin K → EuclideanSpace ℂ (Fin N),
        (∀ k, W k = outerProd (w k) (w k)) ∧ IsFeasibleDLBeamforming P_D_max S w := by
  constructor
  · intro h
    rw [isFeasibleDLCovariance_iff, isRankOneFamily_iff] at h
    rcases h with ⟨⟨hS, hW, hP⟩, hRank⟩
    choose z hz using fun k =>
      Matrix.posSemidef_and_rank_le_one_iff_exists_vecMulVec.mp ⟨hW k, hRank k⟩
    let w : Fin K → EuclideanSpace ℂ (Fin N) := fun k => WithLp.toLp 2 (z k)
    have hw : ∀ k, W k = outerProd (w k) (w k) := fun k => by rw [hz k, outerProd_def]
    refine ⟨w, hw, (isFeasibleDLBeamforming_iff_outerProd P_D_max S w).mp ?_⟩
    rw [← funext hw, isFeasibleDLCovariance_iff, isRankOneFamily_iff]
    exact ⟨⟨hS, hW, hP⟩, hRank⟩
  · rintro ⟨w, hw, hFeas⟩
    rw [funext hw]
    exact (isFeasibleDLBeamforming_iff_outerProd P_D_max S w).mpr hFeas

/-- Cyclic trace identity $\mathrm{Re}\,\mathrm{Tr}(\mathbf{R} \mathbf{A}^H \mathbf{u} \mathbf{u}^H
\mathbf{A}) = \mathbf{u}^H (\mathbf{A} \mathbf{R} \mathbf{A}^H) \mathbf{u}$. -/
theorem re_trace_mul_conjTranspose_outerProd_mul {m n : Type*} [Fintype m] [Fintype n]
    (R : Matrix n n ℂ) (A : Matrix m n ℂ) (u : EuclideanSpace ℂ m) :
    RCLike.re (R * (Aᴴ * outerProd u u * A)).trace = quadForm (A * R * Aᴴ) u := by
  have htr : (R * (Aᴴ * outerProd u u * A)).trace = ((A * R * Aᴴ) * outerProd u u).trace := by
    calc (R * (Aᴴ * outerProd u u * A)).trace
      _ = ((R * (Aᴴ * outerProd u u)) * A).trace := by simp only [Matrix.mul_assoc]
      _ = (A * (R * (Aᴴ * outerProd u u))).trace := Matrix.trace_mul_comm _ A
      _ = ((A * R * Aᴴ) * outerProd u u).trace := by simp only [Matrix.mul_assoc]
  rw [htr, quadForm_eq_re_trace_mul_outerProd]

/-- Cyclic trace identity $\mathrm{Re}\,\mathrm{Tr}(\mathbf{R} \mathbf{h} \mathbf{h}^H) =
\mathbf{h}^H \mathbf{R} \mathbf{h}$. -/
theorem re_trace_mul_outerProd {n : Type*} [Fintype n]
    (R : Matrix n n ℂ) (h : EuclideanSpace ℂ n) :
    RCLike.re (R * outerProd h h).trace = quadForm R h :=
  (quadForm_eq_re_trace_mul_outerProd R h).symm

/-! ### Part 2: Printed and Coherent Difference-of-Concave Decompositions -/

/-- Pulled-back rank-one Gram matrix $\mathbf{A}^H \mathbf{u} \mathbf{u}^H \mathbf{A}$. -/
def pullOuterProd {m n : Type*} [Fintype m] (A : Matrix m n ℂ) (u : EuclideanSpace ℂ m) :
    Matrix n n ℂ :=
  Aᴴ * outerProd u u * A

theorem pullOuterProd_def {m n : Type*} [Fintype m] (A : Matrix m n ℂ) (u : EuclideanSpace ℂ m) :
    pullOuterProd A u = Aᴴ * outerProd u u * A := by rfl

/-- `pullOuterProd A u` is Hermitian. -/
theorem isHermitian_pullOuterProd {m n : Type*} [Fintype m] (A : Matrix m n ℂ)
    (u : EuclideanSpace ℂ m) : (pullOuterProd A u).IsHermitian := by
  rw [Matrix.IsHermitian, pullOuterProd_def]; simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Cyclic trace identity for `pullOuterProd` via `RCLike.re`. -/
theorem re_trace_mul_pullOuterProd {m n : Type*} [Fintype m] [Fintype n]
    (R : Matrix n n ℂ) (A : Matrix m n ℂ) (u : EuclideanSpace ℂ m) :
    RCLike.re (R * pullOuterProd A u).trace = quadForm (A * R * Aᴴ) u :=
  re_trace_mul_conjTranspose_outerProd_mul R A u

@[simp]
theorem trace_re_mul_pullOuterProd {m n : Type*} [Fintype m] [Fintype n]
    (R : Matrix n n ℂ) (A : Matrix m n ℂ) (u : EuclideanSpace ℂ m) :
    (R * pullOuterProd A u).trace.re = quadForm (A * R * Aᴴ) u :=
  re_trace_mul_conjTranspose_outerProd_mul R A u

section DCModel

variable {N M K J L : ℕ}

/-- Incoherent sensing interference-plus-noise denominator for target $l$ occurring inside
$\beta_1$ and $\nabla \beta_1$. -/
abbrev beta1Denom (f : Fin J → EuclideanSpace ℂ (Fin M)) (G : Fin L → Matrix (Fin M) (Fin N) ℂ)
    (H_SI : Matrix (Fin M) (Fin N) ℂ) (sigmaBS_sq : ℝ) (u : Fin L → EuclideanSpace ℂ (Fin M))
    (x : SCAVars N K J L) (l : Fin L) : ℝ :=
  (∑ i ∈ Finset.univ.erase l,
      RCLike.re (txCovarianceMat x.1 x.2.1 * pullOuterProd (G i) (u l)).trace) +
    RCLike.re (txCovarianceMat x.1 x.2.1 * pullOuterProd H_SI (u l)).trace +
    (∑ j, x.2.2 j * ‖inner ℂ (u l) (f j)‖ ^ 2) + sigmaBS_sq

/-- Incoherent uplink interference-plus-noise denominator for user $j$ occurring inside $\beta_2$
and $\nabla \beta_2$. -/
abbrev beta2Denom (f : Fin J → EuclideanSpace ℂ (Fin M)) (G : Fin L → Matrix (Fin M) (Fin N) ℂ)
    (H_SI : Matrix (Fin M) (Fin N) ℂ) (sigmaBS_sq : ℝ) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (x : SCAVars N K J L) (j : Fin J) : ℝ :=
  (∑ l, RCLike.re (txCovarianceMat x.1 x.2.1 * pullOuterProd (G l) (b j)).trace) +
    RCLike.re (txCovarianceMat x.1 x.2.1 * pullOuterProd H_SI (b j)).trace +
    (∑ i ∈ Finset.univ.erase j, x.2.2 i * ‖inner ℂ (b j) (f i)‖ ^ 2) + sigmaBS_sq

/-- Downlink interference-plus-noise denominator for user $k$ occurring inside $\beta_3$ and
$\nabla \beta_3$. -/
abbrev beta3Denom (h : Fin K → EuclideanSpace ℂ (Fin N)) (sigmaD_sq : Fin K → ℝ)
    (x : SCAVars N K J L) (k : Fin K) : ℝ :=
  RCLike.re (((∑ l, x.1 l) + ∑ i ∈ Finset.univ.erase k, x.2.1 i) *
    outerProd (h k) (h k)).trace + sigmaD_sq k

/-- Coherent sensing interference-plus-noise denominator for target $l$. -/
abbrev coherentBeta1Denom (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ) (sigmaBS_sq : ℝ)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (x : SCAVars N K J L) (l : Fin L) : ℝ :=
  RCLike.re (txCovarianceMat x.1 x.2.1 *
      pullOuterProd (sensingInterfChannel G H_SI l) (u l)).trace +
    (∑ j, x.2.2 j * ‖inner ℂ (u l) (f j)‖ ^ 2) + sigmaBS_sq

/-- Coherent uplink interference-plus-noise denominator for user $j$. -/
abbrev coherentBeta2Denom (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ) (sigmaBS_sq : ℝ)
    (b : Fin J → EuclideanSpace ℂ (Fin M)) (x : SCAVars N K J L) (j : Fin J) : ℝ :=
  RCLike.re (txCovarianceMat x.1 x.2.1 * pullOuterProd (totalEchoChannel G H_SI) (b j)).trace +
    (∑ i ∈ Finset.univ.erase j, x.2.2 i * ‖inner ℂ (b j) (f i)‖ ^ 2) + sigmaBS_sq

/-- Incoherent concave sensing numerator component $\alpha_1$ omitting cross-terms among
target echoes and self-interference. -/
def alpha1 (wS : Fin L → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (u : Fin L → EuclideanSpace ℂ (Fin M)) (x : SCAVars N K J L) : ℝ :=
  ∑ l, wS l * Real.logb 2
    ((∑ i, RCLike.re (txCovarianceMat x.1 x.2.1 * pullOuterProd (G i) (u l)).trace) +
      RCLike.re (txCovarianceMat x.1 x.2.1 * pullOuterProd H_SI (u l)).trace +
      (∑ j, x.2.2 j * ‖inner ℂ (u l) (f j)‖ ^ 2) + sigmaBS_sq)

theorem alpha1_def (wS : Fin L → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (u : Fin L → EuclideanSpace ℂ (Fin M)) (x : SCAVars N K J L) :
    alpha1 wS f G H_SI sigmaBS_sq u x = ∑ l, wS l * Real.logb 2
      ((∑ i, RCLike.re (txCovarianceMat x.1 x.2.1 * pullOuterProd (G i) (u l)).trace) +
        RCLike.re (txCovarianceMat x.1 x.2.1 * pullOuterProd H_SI (u l)).trace +
        (∑ j, x.2.2 j * ‖inner ℂ (u l) (f j)‖ ^ 2) + sigmaBS_sq) := by rfl

/-- Incoherent concave uplink numerator component $\alpha_2$ omitting cross-terms among
target echoes and self-interference. -/
def alpha2 (wU : Fin J → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (b : Fin J → EuclideanSpace ℂ (Fin M)) (x : SCAVars N K J L) : ℝ :=
  ∑ j, wU j * Real.logb 2
    ((∑ l, RCLike.re (txCovarianceMat x.1 x.2.1 * pullOuterProd (G l) (b j)).trace) +
      RCLike.re (txCovarianceMat x.1 x.2.1 * pullOuterProd H_SI (b j)).trace +
      (∑ i, x.2.2 i * ‖inner ℂ (b j) (f i)‖ ^ 2) + sigmaBS_sq)

theorem alpha2_def (wU : Fin J → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (b : Fin J → EuclideanSpace ℂ (Fin M)) (x : SCAVars N K J L) :
    alpha2 wU f G H_SI sigmaBS_sq b x = ∑ j, wU j * Real.logb 2
      ((∑ l, RCLike.re (txCovarianceMat x.1 x.2.1 * pullOuterProd (G l) (b j)).trace) +
        RCLike.re (txCovarianceMat x.1 x.2.1 * pullOuterProd H_SI (b j)).trace +
        (∑ i, x.2.2 i * ‖inner ℂ (b j) (f i)‖ ^ 2) + sigmaBS_sq) := by rfl

/-- Concave downlink numerator component $\alpha_3$. -/
def alpha3 (wD : Fin K → ℝ) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (sigmaD_sq : Fin K → ℝ) (x : SCAVars N K J L) : ℝ :=
  ∑ k, wD k * Real.logb 2
    (RCLike.re (txCovarianceMat x.1 x.2.1 * outerProd (h k) (h k)).trace + sigmaD_sq k)

theorem alpha3_def (wD : Fin K → ℝ) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (sigmaD_sq : Fin K → ℝ) (x : SCAVars N K J L) :
    alpha3 wD h sigmaD_sq x = ∑ k, wD k * Real.logb 2
      (RCLike.re (txCovarianceMat x.1 x.2.1 * outerProd (h k) (h k)).trace + sigmaD_sq k) := by rfl

/-- Incoherent concave sensing denominator component $\beta_1$. -/
def beta1 (wS : Fin L → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (u : Fin L → EuclideanSpace ℂ (Fin M)) (x : SCAVars N K J L) : ℝ :=
  ∑ l, wS l * Real.logb 2 (beta1Denom f G H_SI sigmaBS_sq u x l)

theorem beta1_def (wS : Fin L → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (u : Fin L → EuclideanSpace ℂ (Fin M)) (x : SCAVars N K J L) :
    beta1 wS f G H_SI sigmaBS_sq u x =
      ∑ l, wS l * Real.logb 2 (beta1Denom f G H_SI sigmaBS_sq u x l) := by rfl

/-- Incoherent concave uplink denominator component $\beta_2$. -/
def beta2 (wU : Fin J → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (b : Fin J → EuclideanSpace ℂ (Fin M)) (x : SCAVars N K J L) : ℝ :=
  ∑ j, wU j * Real.logb 2 (beta2Denom f G H_SI sigmaBS_sq b x j)

theorem beta2_def (wU : Fin J → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (b : Fin J → EuclideanSpace ℂ (Fin M)) (x : SCAVars N K J L) :
    beta2 wU f G H_SI sigmaBS_sq b x =
      ∑ j, wU j * Real.logb 2 (beta2Denom f G H_SI sigmaBS_sq b x j) := by rfl

/-- Concave downlink denominator component $\beta_3$. -/
def beta3 (wD : Fin K → ℝ) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (sigmaD_sq : Fin K → ℝ) (x : SCAVars N K J L) : ℝ :=
  ∑ k, wD k * Real.logb 2 (beta3Denom h sigmaD_sq x k)

theorem beta3_def (wD : Fin K → ℝ) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (sigmaD_sq : Fin K → ℝ) (x : SCAVars N K J L) :
    beta3 wD h sigmaD_sq x = ∑ k, wD k * Real.logb 2 (beta3Denom h sigmaD_sq x k) := by rfl

/-- Incoherent difference-of-concave objective $\widetilde{\mathrm{WSR}} =
\alpha_1 + \alpha_2 + \alpha_3 - \beta_1 - \beta_2 - \beta_3$. -/
def tildeWSR (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (x : SCAVars N K J L) : ℝ :=
  alpha1 wS f G H_SI sigmaBS_sq u x + alpha2 wU f G H_SI sigmaBS_sq b x +
    alpha3 wD h sigmaD_sq x - beta1 wS f G H_SI sigmaBS_sq u x -
    beta2 wU f G H_SI sigmaBS_sq b x - beta3 wD h sigmaD_sq x

theorem tildeWSR_def (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (x : SCAVars N K J L) :
    tildeWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x =
      alpha1 wS f G H_SI sigmaBS_sq u x + alpha2 wU f G H_SI sigmaBS_sq b x +
        alpha3 wD h sigmaD_sq x - beta1 wS f G H_SI sigmaBS_sq u x -
        beta2 wU f G H_SI sigmaBS_sq b x - beta3 wD h sigmaD_sq x := by rfl

/-- Coherent sensing numerator component $\alpha_1^{\mathrm{coh}}$ matching the sensing rate
decomposition. -/
def coherentAlpha1 (wS : Fin L → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (u : Fin L → EuclideanSpace ℂ (Fin M)) (x : SCAVars N K J L) : ℝ :=
  ∑ l, wS l * Real.logb 2
    (RCLike.re (txCovarianceMat x.1 x.2.1 *
        (pullOuterProd (G l) (u l) + pullOuterProd (sensingInterfChannel G H_SI l) (u l))).trace +
      (∑ j, x.2.2 j * ‖inner ℂ (u l) (f j)‖ ^ 2) + sigmaBS_sq)

theorem coherentAlpha1_def (wS : Fin L → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (u : Fin L → EuclideanSpace ℂ (Fin M)) (x : SCAVars N K J L) :
    coherentAlpha1 wS f G H_SI sigmaBS_sq u x = ∑ l, wS l * Real.logb 2
      (RCLike.re (txCovarianceMat x.1 x.2.1 *
          (pullOuterProd (G l) (u l) + pullOuterProd (sensingInterfChannel G H_SI l) (u l))).trace +
        (∑ j, x.2.2 j * ‖inner ℂ (u l) (f j)‖ ^ 2) + sigmaBS_sq) := by rfl

/-- Coherent uplink numerator component $\alpha_2^{\mathrm{coh}}$ matching the uplink rate
decomposition. -/
def coherentAlpha2 (wU : Fin J → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (b : Fin J → EuclideanSpace ℂ (Fin M)) (x : SCAVars N K J L) : ℝ :=
  ∑ j, wU j * Real.logb 2
    (RCLike.re (txCovarianceMat x.1 x.2.1 *
        pullOuterProd (totalEchoChannel G H_SI) (b j)).trace +
      (∑ i, x.2.2 i * ‖inner ℂ (b j) (f i)‖ ^ 2) + sigmaBS_sq)

theorem coherentAlpha2_def (wU : Fin J → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (b : Fin J → EuclideanSpace ℂ (Fin M)) (x : SCAVars N K J L) :
    coherentAlpha2 wU f G H_SI sigmaBS_sq b x = ∑ j, wU j * Real.logb 2
      (RCLike.re (txCovarianceMat x.1 x.2.1 *
          pullOuterProd (totalEchoChannel G H_SI) (b j)).trace +
        (∑ i, x.2.2 i * ‖inner ℂ (b j) (f i)‖ ^ 2) + sigmaBS_sq) := by rfl

/-- Coherent sensing denominator component $\beta_1^{\mathrm{coh}}$ matching the sensing rate
decomposition. -/
def coherentBeta1 (wS : Fin L → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (u : Fin L → EuclideanSpace ℂ (Fin M)) (x : SCAVars N K J L) : ℝ :=
  ∑ l, wS l * Real.logb 2 (coherentBeta1Denom f G H_SI sigmaBS_sq u x l)

theorem coherentBeta1_def (wS : Fin L → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (u : Fin L → EuclideanSpace ℂ (Fin M)) (x : SCAVars N K J L) :
    coherentBeta1 wS f G H_SI sigmaBS_sq u x =
      ∑ l, wS l * Real.logb 2 (coherentBeta1Denom f G H_SI sigmaBS_sq u x l) := by rfl

/-- Coherent uplink denominator component $\beta_2^{\mathrm{coh}}$ matching the uplink rate
decomposition. -/
def coherentBeta2 (wU : Fin J → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (b : Fin J → EuclideanSpace ℂ (Fin M)) (x : SCAVars N K J L) : ℝ :=
  ∑ j, wU j * Real.logb 2 (coherentBeta2Denom f G H_SI sigmaBS_sq b x j)

theorem coherentBeta2_def (wU : Fin J → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (b : Fin J → EuclideanSpace ℂ (Fin M)) (x : SCAVars N K J L) :
    coherentBeta2 wU f G H_SI sigmaBS_sq b x =
      ∑ j, wU j * Real.logb 2 (coherentBeta2Denom f G H_SI sigmaBS_sq b x j) := by rfl

/-- Repaired coherent DC objective matching `weightedSumRateMat` identically. -/
def coherentTildeWSR (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (x : SCAVars N K J L) : ℝ :=
  coherentAlpha1 wS f G H_SI sigmaBS_sq u x + coherentAlpha2 wU f G H_SI sigmaBS_sq b x +
    alpha3 wD h sigmaD_sq x - coherentBeta1 wS f G H_SI sigmaBS_sq u x -
    coherentBeta2 wU f G H_SI sigmaBS_sq b x - beta3 wD h sigmaD_sq x

theorem coherentTildeWSR_def (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (x : SCAVars N K J L) :
    coherentTildeWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x =
      coherentAlpha1 wS f G H_SI sigmaBS_sq u x + coherentAlpha2 wU f G H_SI sigmaBS_sq b x +
        alpha3 wD h sigmaD_sq x - coherentBeta1 wS f G H_SI sigmaBS_sq u x -
        coherentBeta2 wU f G H_SI sigmaBS_sq b x - beta3 wD h sigmaD_sq x := by rfl

private lemma logb_one_add_div {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) :
    Real.logb 2 (1 + a / d) = Real.logb 2 (a + d) - Real.logb 2 d := by
  rw [one_add_div hd.ne', add_comm d a, Real.logb_div (by linarith) hd.ne']

private lemma sum_quadForm_smul_outerProd (s : Finset (Fin J)) (p : Fin J → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (v : EuclideanSpace ℂ (Fin M)) :
    (∑ i ∈ s, quadForm ((p i : ℂ) • outerProd (f i) (f i)) v) =
      ∑ i ∈ s, p i * ‖inner ℂ v (f i)‖ ^ 2 :=
  Finset.sum_congr rfl fun i _ => by
    rw [quadForm_smul_real_left, quadForm_outerProd_self, norm_inner_symm]

/-- Exact coherent DC decomposition of `weightedSumRateMat` under unit-norm receive beamformers and
feasible PSD/nonnegative resources with positive AWGN variances. -/
theorem weightedSumRateMat_eq_coherent_dc
    (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    {sigmaBS_sq : ℝ} {sigmaD_sq : Fin K → ℝ}
    {u : Fin L → EuclideanSpace ℂ (Fin M)} {b : Fin J → EuclideanSpace ℂ (Fin M)}
    (hu : IsUnitNormFamily u) (hb : IsUnitNormFamily b)
    {S : Fin L → Matrix (Fin N) (Fin N) ℂ} {W : Fin K → Matrix (Fin N) (Fin N) ℂ}
    {p : Fin J → ℝ} (hS : ∀ l, (S l).PosSemidef) (hW : ∀ k, (W k).PosSemidef)
    (hp : ∀ j, 0 ≤ p j) (hBS : 0 < sigmaBS_sq) (hD : ∀ k, 0 < sigmaD_sq k) :
    weightedSumRateMat wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b S W p =
      coherentTildeWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b (S, W, p) := by
  have hu' : ∀ l, ‖u l‖ ^ 2 = 1 := (isUnitNormFamily_iff u).mp hu
  have hb' : ∀ j, ‖b j‖ ^ 2 = 1 := (isUnitNormFamily_iff b).mp hb
  have hR : (txCovarianceMat S W).PosSemidef := posSemidef_txCovarianceMat hS hW
  have hSens : ∑ l, wS l * sensingRate f G H_SI (txCovarianceMat S W) p sigmaBS_sq l (u l) =
      coherentAlpha1 wS f G H_SI sigmaBS_sq u (S, W, p) -
        coherentBeta1 wS f G H_SI sigmaBS_sq u (S, W, p) := by
    simp only [coherentAlpha1, coherentBeta1, ← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_congr rfl fun l _ => congrArg (wS l * ·) ?_
    rw [sensingRate_def, sensingSINR_def]
    have hcov : quadForm (sensingInterfCov f G H_SI (txCovarianceMat S W) p sigmaBS_sq l) (u l) =
        coherentBeta1Denom f G H_SI sigmaBS_sq u (S, W, p) l := by
      rw [sensingInterfCov_def, quadForm_add_left, quadForm_add_left, quadForm_sum_left,
        quadForm_smul_real_left, quadForm_one, hu' l, mul_one, sum_quadForm_smul_outerProd]
      dsimp only [coherentBeta1Denom]
      rw [re_trace_mul_pullOuterProd]
      ring
    have ha := quadForm_nonneg_of_posSemidef (hR.mul_mul_conjTranspose_same (G l)) (u l)
    have hd := quadForm_pos_of_posDef (posDef_sensingInterfCov f G H_SI hR hp hBS l) (hu.ne_zero l)
    rw [logb_one_add_div ha hd, hcov, mul_add, Matrix.trace_add, map_add,
      re_trace_mul_pullOuterProd, re_trace_mul_pullOuterProd]
    dsimp only [coherentBeta1Denom]
    rw [re_trace_mul_pullOuterProd]
    congr 2; ring
  have hUL : ∑ j, wU j * ulRate f G H_SI (txCovarianceMat S W) p sigmaBS_sq j (b j) =
      coherentAlpha2 wU f G H_SI sigmaBS_sq b (S, W, p) -
        coherentBeta2 wU f G H_SI sigmaBS_sq b (S, W, p) := by
    simp only [coherentAlpha2, coherentBeta2, ← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_congr rfl fun j _ => congrArg (wU j * ·) ?_
    rw [ulRate_def, ulSINR_def]
    have hcov : quadForm (ulInterfCov f G H_SI (txCovarianceMat S W) p sigmaBS_sq j) (b j) =
        coherentBeta2Denom f G H_SI sigmaBS_sq b (S, W, p) j := by
      rw [ulInterfCov_def, quadForm_add_left, quadForm_add_left, quadForm_sum_left,
        quadForm_smul_real_left, quadForm_one, hb' j, mul_one, sum_quadForm_smul_outerProd]
      dsimp only [coherentBeta2Denom]
      rw [re_trace_mul_pullOuterProd]
      ring
    have ha := mul_nonneg (hp j)
      (quadForm_nonneg_of_posSemidef (posSemidef_outerProd_self (f j)) (b j))
    have hd := quadForm_pos_of_posDef (posDef_ulInterfCov f G H_SI hR hp hBS j) (hb.ne_zero j)
    have hsum_add := Finset.add_sum_erase Finset.univ
      (fun i => p i * ‖inner ℂ (b j) (f i)‖ ^ 2) (Finset.mem_univ j)
    rw [logb_one_add_div ha hd, hcov, quadForm_outerProd_self, norm_inner_symm (f j) (b j),
      re_trace_mul_pullOuterProd]
    dsimp only [coherentBeta2Denom]
    rw [re_trace_mul_pullOuterProd]
    congr 2; linarith [hsum_add]
  have hDL : ∑ k, wD k * dlRateMat h S W sigmaD_sq k =
      alpha3 wD h sigmaD_sq (S, W, p) - beta3 wD h sigmaD_sq (S, W, p) := by
    simp only [alpha3, beta3, ← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_congr rfl fun k _ => congrArg (wD k * ·) ?_
    rw [dlRateMat_def, dlSINRMat_def]
    have ha := quadForm_nonneg_of_posSemidef (hW k) (h k)
    have hd : 0 < (∑ i ∈ Finset.univ.erase k, quadForm (W i) (h k)) +
        (∑ l, quadForm (S l) (h k)) + sigmaD_sq k := by
      have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ.erase k) =>
        quadForm_nonneg_of_posSemidef (hW i) (h k)
      have h2 := Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) =>
        quadForm_nonneg_of_posSemidef (hS l) (h k)
      linarith [hD k]
    dsimp only [beta3Denom]
    rw [logb_one_add_div ha hd, re_trace_mul_outerProd, re_trace_mul_outerProd,
      txCovarianceMat_def, quadForm_add_left, quadForm_add_left, quadForm_sum_left,
      quadForm_sum_left, quadForm_sum_left]
    have hk := Finset.add_sum_erase Finset.univ (fun i => quadForm (W i) (h k)) (Finset.mem_univ k)
    congr 1
    · congr 1; linarith [hk]
    · congr 1; ring
  rw [weightedSumRateMat_def, coherentTildeWSR_def, hSens, hUL, hDL]; ring

/-! ### Part 3: Convexity of `scaCone` and Concavity of Component Functions -/

/-- The PSD/nonnegative transmit resource cone `scaCone N K J L` is convex over $\mathbb{R}$. -/
theorem convex_scaCone : Convex ℝ (scaCone N K J L) := by
  intro x hx y hy a b ha hb _
  exact ⟨fun l => ((hx.1 l).smul ha).add ((hy.1 l).smul hb),
    fun k => ((hx.2.1 k).smul ha).add ((hy.2.1 k).smul hb),
    fun j => add_nonneg (mul_nonneg ha (hx.2.2 j)) (mul_nonneg hb (hy.2.2 j))⟩

private lemma cont_finset_sum {ι α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {g : ι → α → β}
    (hg : ∀ i ∈ s, Continuous (g i)) : Continuous (fun a => ∑ i ∈ s, g i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    have hadd : Continuous (fun a => g i a + ∑ j ∈ s, g j a) :=
      (hg i (Finset.mem_insert_self i s)).add (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))
    exact hadd.congr fun a => (Finset.sum_insert (f := fun j => g j a) hi).symm

/-- Continuous $\mathbb{R}$-linear functional on `SCAVars N K J L` induced by matrix/scalar
gradients $(\mathbf{G}_S, \mathbf{G}_W, g_P)$:
$(\Delta\mathbf{S}, \Delta\mathbf{W}, \Delta\mathbf{p}) \mapsto
\sum_l \mathrm{Re}\,\mathrm{Tr}(\mathbf{G}_{S,l}^H \Delta\mathbf{S}_l) +
\sum_k \mathrm{Re}\,\mathrm{Tr}(\mathbf{G}_{W,k}^H \Delta\mathbf{W}_k) +
\sum_j g_{P,j} \Delta p_j$. -/
def scaGradCLM (G_S : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (G_W : Fin K → Matrix (Fin N) (Fin N) ℂ) (g_P : Fin J → ℝ) : SCAVars N K J L →L[ℝ] ℝ where
  toFun d := (∑ l, RCLike.re ((G_S l)ᴴ * d.1 l).trace) +
    (∑ k, RCLike.re ((G_W k)ᴴ * d.2.1 k).trace) + ∑ j, g_P j * d.2.2 j
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Matrix.trace_add, map_add,
      Finset.sum_add_distrib]; ring
  map_smul' a x := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, mul_smul_comm, Matrix.trace_smul,
      RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul, smul_eq_mul, RingHom.id_apply]
    have hp : (∑ j, g_P j * (a * x.2.2 j)) = a * ∑ j, g_P j * x.2.2 j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    simp only [← Finset.mul_sum, hp]
    ring
  cont := by
    have hmat : ∀ A : Matrix (Fin N) (Fin N) ℂ,
        Continuous fun X : Matrix (Fin N) (Fin N) ℂ => RCLike.re (A * X).trace := fun A => by
      have heq : (fun X : Matrix (Fin N) (Fin N) ℂ => RCLike.re (A * X).trace) =
          fun X => ∑ m, ∑ n, (A m n * X n m).re := by
        ext X; simp [Matrix.trace, Matrix.mul_apply]
      rw [heq]
      exact cont_finset_sum _ fun m _ => cont_finset_sum _ fun n _ =>
        Complex.continuous_re.comp (continuous_const.mul
          ((continuous_apply m).comp (continuous_apply n)))
    exact ((cont_finset_sum _ fun l _ =>
        (hmat (G_S l)ᴴ).comp ((continuous_apply l).comp continuous_fst)).add
      (cont_finset_sum _ fun k _ =>
        (hmat (G_W k)ᴴ).comp ((continuous_apply k).comp (continuous_fst.comp continuous_snd)))).add
      (cont_finset_sum _ fun j _ =>
        continuous_const.mul ((continuous_apply j).comp (continuous_snd.comp continuous_snd)))

@[simp]
theorem scaGradCLM_apply (G_S : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (G_W : Fin K → Matrix (Fin N) (Fin N) ℂ) (g_P : Fin J → ℝ) (d : SCAVars N K J L) :
    scaGradCLM G_S G_W g_P d = (∑ l, RCLike.re ((G_S l)ᴴ * d.1 l).trace) +
      (∑ k, RCLike.re ((G_W k)ᴴ * d.2.1 k).trace) + ∑ j, g_P j * d.2.2 j := by rfl

/-- Evaluation identity for `scaGradCLM` with uniform Hermitian covariance weight `M` and subset
uplink weights. -/
theorem scaGradCLM_txCov_finset {M_mat : Matrix (Fin N) (Fin N) ℂ} (hM : M_mat.IsHermitian)
    (s : Finset (Fin J)) (a : Fin J → ℝ) (x : SCAVars N K J L) :
    scaGradCLM (fun _ : Fin L => M_mat) (fun _ : Fin K => M_mat)
        (fun j => if j ∈ s then a j else 0) x =
      RCLike.re (txCovarianceMat x.1 x.2.1 * M_mat).trace + ∑ j ∈ s, x.2.2 j * a j := by
  have htr : ∀ X : Matrix (Fin N) (Fin N) ℂ, (M_matᴴ * X).trace = (X * M_mat).trace := fun X => by
    rw [hM.eq, Matrix.trace_mul_comm]
  have hp : (∑ j, (if j ∈ s then a j else 0) * x.2.2 j) = ∑ j ∈ s, x.2.2 j * a j := by
    simp only [ite_mul, zero_mul, ← Finset.sum_filter]
    have hflt : Finset.filter (· ∈ s) Finset.univ = s := by ext j; simp
    rw [hflt]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  simp only [scaGradCLM_apply, htr, hp, txCovarianceMat_def, add_mul, Finset.sum_mul,
    Matrix.trace_add, Matrix.trace_sum, map_add, map_sum]

/-- Weighted sums of $\log_2(L_i(x) + c_i)$ with nonnegative continuous linear functionals $L_i$ on
`scaCone` and positive noise constants $c_i > 0$ are concave on `scaCone`. -/
theorem concaveOn_sum_logb_clm {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (L_fam : ι → SCAVars N K J L →L[ℝ] ℝ) (c : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, 0 < c i)
    (hnonneg : ∀ i, ∀ x ∈ scaCone N K J L, 0 ≤ L_fam i x) :
    ConcaveOn ℝ (scaCone N K J L) (fun x => ∑ i, w i * Real.logb 2 (L_fam i x + c i)) := by
  have hterm : ∀ i, ConcaveOn ℝ (scaCone N K J L)
      (fun x => w i * Real.logb 2 (L_fam i x + c i)) := fun i => by
    have hcoef : 0 ≤ w i / Real.log (2 : ℝ) := div_nonneg (hw i) (Real.log_pos one_lt_two).le
    have hbase : ConcaveOn ℝ (scaCone N K J L) (fun x => Real.log (L_fam i x + c i)) := by
      refine ⟨convex_scaCone, fun x hx y hy a b ha hb hab => ?_⟩
      have hx' : L_fam i x + c i ∈ Set.Ioi (0 : ℝ) := by
        rw [Set.mem_Ioi]; linarith [hnonneg i x hx, hc i]
      have hy' : L_fam i y + c i ∈ Set.Ioi (0 : ℝ) := by
        rw [Set.mem_Ioi]; linarith [hnonneg i y hy, hc i]
      have h1 := strictConcaveOn_log_Ioi.concaveOn.2 hx' hy' ha hb hab
      have hlin : a • (L_fam i x + c i) + b • (L_fam i y + c i) =
          L_fam i (a • x + b • y) + c i := by
        simp only [map_add, map_smul, smul_eq_mul]
        calc a * (L_fam i x + c i) + b * (L_fam i y + c i)
          _ = a * L_fam i x + b * L_fam i y + (a + b) * c i := by ring
          _ = a * L_fam i x + b * L_fam i y + c i := by rw [hab, one_mul]
      rwa [hlin] at h1
    refine (hbase.smul hcoef).congr fun x _ => ?_
    simp only [Real.logb, smul_eq_mul]; ring
  classical
  have hrec : ∀ s : Finset ι,
      ConcaveOn ℝ (scaCone N K J L) (fun x => ∑ i ∈ s, w i * Real.logb 2 (L_fam i x + c i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using concaveOn_const (0 : ℝ) convex_scaCone
    | insert a s ha ih =>
      refine ((hterm a).add ih).congr fun x _ => ?_
      simp [Finset.sum_insert ha]
  exact hrec Finset.univ

private lemma concaveOn_txCov_logb {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (M_fam : ι → Matrix (Fin N) (Fin N) ℂ) (hH : ∀ i, (M_fam i).IsHermitian)
    (hM : ∀ i, ∀ x ∈ scaCone N K J L, 0 ≤ RCLike.re (txCovarianceMat x.1 x.2.1 * M_fam i).trace)
    (s : ι → Finset (Fin J)) (a : ι → Fin J → ℝ) (ha : ∀ i j, 0 ≤ a i j)
    (c : ι → ℝ) (hc : ∀ i, 0 < c i) :
    ConcaveOn ℝ (scaCone N K J L) (fun x => ∑ i, w i * Real.logb 2
      (RCLike.re (txCovarianceMat x.1 x.2.1 * M_fam i).trace +
        (∑ j ∈ s i, x.2.2 j * a i j) + c i)) := by
  let L_fam : ι → SCAVars N K J L →L[ℝ] ℝ := fun i =>
    scaGradCLM (fun _ => M_fam i) (fun _ => M_fam i) (fun j => if j ∈ s i then a i j else 0)
  have heq : ∀ i x, L_fam i x = RCLike.re (txCovarianceMat x.1 x.2.1 * M_fam i).trace +
      ∑ j ∈ s i, x.2.2 j * a i j := fun i x => scaGradCLM_txCov_finset (hH i) (s i) (a i) x
  refine (concaveOn_sum_logb_clm w L_fam c hw hc ?_).congr
    fun x _ => Finset.sum_congr rfl fun i _ => by rw [heq]
  intro i x hx; rw [heq]
  exact add_nonneg (hM i x hx) (Finset.sum_nonneg fun j _ => mul_nonneg (hx.2.2 j) (ha i j))

private lemma nonneg_re_trace_txCov_pullOuterProd (x : SCAVars N K J L)
    (hx : x ∈ scaCone N K J L) (A : Matrix (Fin M) (Fin N) ℂ) (u : EuclideanSpace ℂ (Fin M)) :
    0 ≤ RCLike.re (txCovarianceMat x.1 x.2.1 * pullOuterProd A u).trace := by
  rw [re_trace_mul_pullOuterProd]
  exact quadForm_nonneg_of_posSemidef
    ((posSemidef_txCovarianceMat hx.1 hx.2.1).mul_mul_conjTranspose_same A) u

private lemma isHermitian_finset_sum {ι m : Type*} (s : Finset ι) (A : ι → Matrix m m ℂ)
    (hA : ∀ i ∈ s, (A i).IsHermitian) : (∑ i ∈ s, A i).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i hi => (hA i hi).eq

private lemma txCov_trace_sum_add (s : Finset (Fin L)) (G : Fin L → Matrix (Fin M) (Fin N) ℂ)
    (H_SI : Matrix (Fin M) (Fin N) ℂ) (v : EuclideanSpace ℂ (Fin M)) (x : SCAVars N K J L) :
    RCLike.re (txCovarianceMat x.1 x.2.1 *
        ((∑ i ∈ s, pullOuterProd (G i) v) + pullOuterProd H_SI v)).trace =
      (∑ i ∈ s, RCLike.re (txCovarianceMat x.1 x.2.1 * pullOuterProd (G i) v).trace) +
        RCLike.re (txCovarianceMat x.1 x.2.1 * pullOuterProd H_SI v).trace := by
  rw [mul_add, Matrix.mul_sum, Matrix.trace_add, Matrix.trace_sum, map_add, map_sum]

/-- Concavity of `alpha1` on `scaCone`. -/
theorem concaveOn_alpha1 {wS : Fin L → ℝ} (hwS : ∀ l, 0 ≤ wS l)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (G : Fin L → Matrix (Fin M) (Fin N) ℂ)
    (H_SI : Matrix (Fin M) (Fin N) ℂ) {sigmaBS_sq : ℝ} (hBS : 0 < sigmaBS_sq)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) :
    ConcaveOn ℝ (scaCone N K J L) (alpha1 wS f G H_SI sigmaBS_sq u) := by
  refine (concaveOn_txCov_logb wS hwS
    (fun l => (∑ i, pullOuterProd (G i) (u l)) + pullOuterProd H_SI (u l))
    (fun l => (isHermitian_finset_sum _ _ fun i _ => isHermitian_pullOuterProd _ _).add
      (isHermitian_pullOuterProd _ _))
    (fun l x hx => by
      rw [txCov_trace_sum_add]
      exact add_nonneg (Finset.sum_nonneg fun i _ =>
        nonneg_re_trace_txCov_pullOuterProd x hx (G i) (u l))
        (nonneg_re_trace_txCov_pullOuterProd x hx H_SI (u l)))
    (fun _ => Finset.univ) (fun l j => ‖inner ℂ (u l) (f j)‖ ^ 2) (fun _ _ => sq_nonneg _)
    (fun _ => sigmaBS_sq) (fun _ => hBS)).congr fun x _ =>
      Finset.sum_congr rfl fun l _ => by rw [txCov_trace_sum_add]

/-- Concavity of $\alpha_2$ on `scaCone`. -/
theorem concaveOn_alpha2 {wU : Fin J → ℝ} (hwU : ∀ j, 0 ≤ wU j)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (G : Fin L → Matrix (Fin M) (Fin N) ℂ)
    (H_SI : Matrix (Fin M) (Fin N) ℂ) {sigmaBS_sq : ℝ} (hBS : 0 < sigmaBS_sq)
    (b : Fin J → EuclideanSpace ℂ (Fin M)) :
    ConcaveOn ℝ (scaCone N K J L) (alpha2 wU f G H_SI sigmaBS_sq b) := by
  refine (concaveOn_txCov_logb wU hwU
    (fun j => (∑ l, pullOuterProd (G l) (b j)) + pullOuterProd H_SI (b j))
    (fun j => (isHermitian_finset_sum _ _ fun l _ => isHermitian_pullOuterProd _ _).add
      (isHermitian_pullOuterProd _ _))
    (fun j x hx => by
      rw [txCov_trace_sum_add]
      exact add_nonneg (Finset.sum_nonneg fun l _ =>
        nonneg_re_trace_txCov_pullOuterProd x hx (G l) (b j))
        (nonneg_re_trace_txCov_pullOuterProd x hx H_SI (b j)))
    (fun _ => Finset.univ) (fun j i => ‖inner ℂ (b j) (f i)‖ ^ 2) (fun _ _ => sq_nonneg _)
    (fun _ => sigmaBS_sq) (fun _ => hBS)).congr fun x _ =>
      Finset.sum_congr rfl fun j _ => by rw [txCov_trace_sum_add]

/-- Concavity of $\alpha_3$ on `scaCone`. -/
theorem concaveOn_alpha3 {wD : Fin K → ℝ} (hwD : ∀ k, 0 ≤ wD k)
    (h : Fin K → EuclideanSpace ℂ (Fin N)) {sigmaD_sq : Fin K → ℝ}
    (hD : ∀ k, 0 < sigmaD_sq k) :
    ConcaveOn ℝ (scaCone N K J L) (alpha3 wD h sigmaD_sq) := by
  refine (concaveOn_txCov_logb wD hwD (fun k => outerProd (h k) (h k))
    (fun k => (posSemidef_outerProd_self (h k)).isHermitian)
    (fun k x hx => by
      rw [re_trace_mul_outerProd]
      exact quadForm_nonneg_of_posSemidef (posSemidef_txCovarianceMat hx.1 hx.2.1) (h k))
    (fun _ => ∅) (fun _ _ => 0) (fun _ _ => le_rfl) sigmaD_sq hD).congr fun x _ =>
      Finset.sum_congr rfl fun k _ => by simp

/-- Concavity of $\beta_1$ on `scaCone`. -/
theorem concaveOn_beta1 {wS : Fin L → ℝ} (hwS : ∀ l, 0 ≤ wS l)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (G : Fin L → Matrix (Fin M) (Fin N) ℂ)
    (H_SI : Matrix (Fin M) (Fin N) ℂ) {sigmaBS_sq : ℝ} (hBS : 0 < sigmaBS_sq)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) :
    ConcaveOn ℝ (scaCone N K J L) (beta1 wS f G H_SI sigmaBS_sq u) := by
  refine (concaveOn_txCov_logb wS hwS
    (fun l => (∑ i ∈ Finset.univ.erase l, pullOuterProd (G i) (u l)) + pullOuterProd H_SI (u l))
    (fun l => (isHermitian_finset_sum _ _ fun i _ => isHermitian_pullOuterProd _ _).add
      (isHermitian_pullOuterProd _ _))
    (fun l x hx => by
      rw [txCov_trace_sum_add]
      exact add_nonneg (Finset.sum_nonneg fun i _ =>
        nonneg_re_trace_txCov_pullOuterProd x hx (G i) (u l))
        (nonneg_re_trace_txCov_pullOuterProd x hx H_SI (u l)))
    (fun _ => Finset.univ) (fun l j => ‖inner ℂ (u l) (f j)‖ ^ 2) (fun _ _ => sq_nonneg _)
    (fun _ => sigmaBS_sq) (fun _ => hBS)).congr fun x _ =>
      Finset.sum_congr rfl fun l _ => by rw [txCov_trace_sum_add]

/-- Concavity of $\beta_2$ on `scaCone`. -/
theorem concaveOn_beta2 {wU : Fin J → ℝ} (hwU : ∀ j, 0 ≤ wU j)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (G : Fin L → Matrix (Fin M) (Fin N) ℂ)
    (H_SI : Matrix (Fin M) (Fin N) ℂ) {sigmaBS_sq : ℝ} (hBS : 0 < sigmaBS_sq)
    (b : Fin J → EuclideanSpace ℂ (Fin M)) :
    ConcaveOn ℝ (scaCone N K J L) (beta2 wU f G H_SI sigmaBS_sq b) := by
  refine (concaveOn_txCov_logb wU hwU
    (fun j => (∑ l, pullOuterProd (G l) (b j)) + pullOuterProd H_SI (b j))
    (fun j => (isHermitian_finset_sum _ _ fun l _ => isHermitian_pullOuterProd _ _).add
      (isHermitian_pullOuterProd _ _))
    (fun j x hx => by
      rw [txCov_trace_sum_add]
      exact add_nonneg (Finset.sum_nonneg fun l _ =>
        nonneg_re_trace_txCov_pullOuterProd x hx (G l) (b j))
        (nonneg_re_trace_txCov_pullOuterProd x hx H_SI (b j)))
    (fun j => Finset.univ.erase j) (fun j i => ‖inner ℂ (b j) (f i)‖ ^ 2)
    (fun _ _ => sq_nonneg _) (fun _ => sigmaBS_sq) (fun _ => hBS)).congr fun x _ =>
      Finset.sum_congr rfl fun j _ => by rw [txCov_trace_sum_add]

/-- Concavity of `beta3` on `scaCone`. -/
theorem concaveOn_beta3 {wD : Fin K → ℝ} (hwD : ∀ k, 0 ≤ wD k)
    (h : Fin K → EuclideanSpace ℂ (Fin N)) {sigmaD_sq : Fin K → ℝ}
    (hD : ∀ k, 0 < sigmaD_sq k) :
    ConcaveOn ℝ (scaCone N K J L) (beta3 wD h sigmaD_sq) := by
  let L_fam : Fin K → SCAVars N K J L →L[ℝ] ℝ := fun k =>
    scaGradCLM (fun _ => outerProd (h k) (h k))
      (fun i => if i = k then 0 else outerProd (h k) (h k)) (fun _ => 0)
  have heq : ∀ k x, L_fam k x =
      RCLike.re (((∑ l, x.1 l) + ∑ i ∈ Finset.univ.erase k, x.2.1 i) *
        outerProd (h k) (h k)).trace := fun k x => by
    have htr : ∀ X : Matrix (Fin N) (Fin N) ℂ,
        ((outerProd (h k) (h k))ᴴ * X).trace = (X * outerProd (h k) (h k)).trace := fun X => by
      rw [conjTranspose_outerProd, Matrix.trace_mul_comm]
    have hW : (∑ i, RCLike.re
        ((if i = k then (0 : Matrix (Fin N) (Fin N) ℂ) else outerProd (h k) (h k))ᴴ *
          x.2.1 i).trace) =
        ∑ i ∈ Finset.univ.erase k, RCLike.re (x.2.1 i * outerProd (h k) (h k)).trace := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      simp only [↓reduceIte, conjTranspose_zero, zero_mul, Matrix.trace_zero, map_zero, zero_add]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.ne_of_mem_erase hi, ↓reduceIte]
      rw [htr]
    simp only [L_fam, scaGradCLM_apply, htr, hW, zero_mul, Finset.sum_const_zero, add_zero,
      add_mul, Finset.sum_mul, Matrix.trace_add, Matrix.trace_sum, map_add, map_sum]
  refine (concaveOn_sum_logb_clm wD L_fam sigmaD_sq hwD hD ?_).congr
    fun x _ => Finset.sum_congr rfl fun k _ => by rw [heq]
  intro k x hx; rw [heq, re_trace_mul_outerProd, quadForm_add_left, quadForm_sum_left,
    quadForm_sum_left]
  exact add_nonneg (Finset.sum_nonneg fun l _ => quadForm_nonneg_of_posSemidef (hx.1 l) (h k))
    (Finset.sum_nonneg fun i _ => quadForm_nonneg_of_posSemidef (hx.2.1 i) (h k))

/-- Concavity of `coherentAlpha1` on `scaCone`. -/
theorem concaveOn_coherentAlpha1 {wS : Fin L → ℝ} (hwS : ∀ l, 0 ≤ wS l)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (G : Fin L → Matrix (Fin M) (Fin N) ℂ)
    (H_SI : Matrix (Fin M) (Fin N) ℂ) {sigmaBS_sq : ℝ} (hBS : 0 < sigmaBS_sq)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) :
    ConcaveOn ℝ (scaCone N K J L) (coherentAlpha1 wS f G H_SI sigmaBS_sq u) :=
  concaveOn_txCov_logb wS hwS
    (fun l => pullOuterProd (G l) (u l) + pullOuterProd (sensingInterfChannel G H_SI l) (u l))
    (fun _ => (isHermitian_pullOuterProd _ _).add (isHermitian_pullOuterProd _ _))
    (fun l x hx => by
      rw [mul_add, Matrix.trace_add, map_add]
      exact add_nonneg (nonneg_re_trace_txCov_pullOuterProd x hx (G l) (u l))
        (nonneg_re_trace_txCov_pullOuterProd x hx (sensingInterfChannel G H_SI l) (u l)))
    (fun _ => Finset.univ) (fun l j => ‖inner ℂ (u l) (f j)‖ ^ 2) (fun _ _ => sq_nonneg _)
    (fun _ => sigmaBS_sq) (fun _ => hBS)

/-- Concavity of `coherentAlpha2` on `scaCone`. -/
theorem concaveOn_coherentAlpha2 {wU : Fin J → ℝ} (hwU : ∀ j, 0 ≤ wU j)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (G : Fin L → Matrix (Fin M) (Fin N) ℂ)
    (H_SI : Matrix (Fin M) (Fin N) ℂ) {sigmaBS_sq : ℝ} (hBS : 0 < sigmaBS_sq)
    (b : Fin J → EuclideanSpace ℂ (Fin M)) :
    ConcaveOn ℝ (scaCone N K J L) (coherentAlpha2 wU f G H_SI sigmaBS_sq b) :=
  concaveOn_txCov_logb wU hwU
    (fun j => pullOuterProd (totalEchoChannel G H_SI) (b j))
    (fun _ => isHermitian_pullOuterProd _ _)
    (fun j x hx => nonneg_re_trace_txCov_pullOuterProd x hx (totalEchoChannel G H_SI) (b j))
    (fun _ => Finset.univ) (fun j i => ‖inner ℂ (b j) (f i)‖ ^ 2) (fun _ _ => sq_nonneg _)
    (fun _ => sigmaBS_sq) (fun _ => hBS)

/-- Concavity of `coherentBeta1` on `scaCone`. -/
theorem concaveOn_coherentBeta1 {wS : Fin L → ℝ} (hwS : ∀ l, 0 ≤ wS l)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (G : Fin L → Matrix (Fin M) (Fin N) ℂ)
    (H_SI : Matrix (Fin M) (Fin N) ℂ) {sigmaBS_sq : ℝ} (hBS : 0 < sigmaBS_sq)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) :
    ConcaveOn ℝ (scaCone N K J L) (coherentBeta1 wS f G H_SI sigmaBS_sq u) :=
  concaveOn_txCov_logb wS hwS
    (fun l => pullOuterProd (sensingInterfChannel G H_SI l) (u l))
    (fun _ => isHermitian_pullOuterProd _ _)
    (fun l x hx => nonneg_re_trace_txCov_pullOuterProd x hx (sensingInterfChannel G H_SI l) (u l))
    (fun _ => Finset.univ) (fun l j => ‖inner ℂ (u l) (f j)‖ ^ 2) (fun _ _ => sq_nonneg _)
    (fun _ => sigmaBS_sq) (fun _ => hBS)

/-- Concavity of `coherentBeta2` on `scaCone`. -/
theorem concaveOn_coherentBeta2 {wU : Fin J → ℝ} (hwU : ∀ j, 0 ≤ wU j)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (G : Fin L → Matrix (Fin M) (Fin N) ℂ)
    (H_SI : Matrix (Fin M) (Fin N) ℂ) {sigmaBS_sq : ℝ} (hBS : 0 < sigmaBS_sq)
    (b : Fin J → EuclideanSpace ℂ (Fin M)) :
    ConcaveOn ℝ (scaCone N K J L) (coherentBeta2 wU f G H_SI sigmaBS_sq b) :=
  concaveOn_txCov_logb wU hwU
    (fun j => pullOuterProd (totalEchoChannel G H_SI) (b j))
    (fun _ => isHermitian_pullOuterProd _ _)
    (fun j x hx => nonneg_re_trace_txCov_pullOuterProd x hx (totalEchoChannel G H_SI) (b j))
    (fun j => Finset.univ.erase j) (fun j i => ‖inner ℂ (b j) (f i)‖ ^ 2)
    (fun _ _ => sq_nonneg _) (fun _ => sigmaBS_sq) (fun _ => hBS)

end DCModel

end

end Papers.arxiv_2412_19470
