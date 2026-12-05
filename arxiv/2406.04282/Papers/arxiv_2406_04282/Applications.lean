module
/-
Source paper attribution (adapted work):
- Authors: Benedikt Böck, Michael Baur, Nurettin Turan, Dominik Semmler, Wolfgang Utschick
- Title: "A Statistical Characterization of Wireless Channels Conditioned on Side Information"
- Source: arXiv:2406.04282 (v1), https://arxiv.org/abs/2406.04282v1
- Copyright: Copyright © 2024 Benedikt Böck, Michael Baur, Nurettin Turan, Dominik Semmler,
  Wolfgang Utschick (retained under CC BY 4.0)
- License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided "AS IS" without warranty of any kind; see Section 5 of the
  CC BY 4.0 Legal Code.
- Adaptation notice: This Lean 4 file is an AI-generated formalization adapted from the source
  paper; changes were made by translating the informal mathematical text into formal Lean 4 code.
- Non-endorsement: Neither the authors nor any attribution parties endorse this formalization or
  its use.
-/

public import PaperLib.Statistics.Bayesian.MeanSquareError
public import Papers.arxiv_2406_04282.BayesianNetworks
public import Papers.arxiv_2406_04282.PhaseCounterexample
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Section IV: Applications — Channel Modeling, Channel Clustering, Channel Estimation & Non-Vacuity

This module formalizes Section IV (`\section{Applications}`, `letter_arxiv.tex:230-283`) of
`arXiv:2406.04282v1` together with concrete non-vacuity and noisy-pilot witnesses:

1. **Section IV.A — Channel Modeling** (,
   `letter_arxiv.tex:244-246`):
   - Using the canonical Frobenius norm `‖M‖` and inner product `⟪A, B⟫_ℂ` from
     `TauCeti.Analysis.Matrix.Frobenius` (`Matrix.Norms.Frobenius`,
     `Matrix.frobeniusInnerProductSpace`), diagonal-averaging Toeplitz projection
     `toeplitzProjection` ($\bm{C}^{(\mathrm{P})}_{\bm{\theta}}(\bm{z})$), idempotence
     `toeplitzProjection_idem`, fixed-point characterization
     `toeplitzProjection_eq_self_iff : toeplitzProjection C = C ↔ C.IsToeplitz`, and complex
     Frobenius orthogonal-projection optimality (`frobenius_inner_sub_toeplitzProjection_eq_zero`,
     `frobenius_norm_sub_toeplitzProjection_le`, `frobenius_norm_sub_toeplitzProjection_eq_iff`,
     corresponding to Grigoriadis et al. cited at `letter_arxiv.tex:246`).
   - Sample mean MSE `sampleMeanMSE` ($\frac{1}{N_{\mathrm{S}}} \sum_{n=1}^{N_{\mathrm{S}}}
     \|\bm{\mu}_{\bm{\theta}}(\bm{z}_n) - \bm{0}\|_2^2$) and sample Toeplitz projection nMSE
     `sampleToeplitzNMSE` ($\frac{1}{N_{\mathrm{S}}} \sum_{n=1}^{N_{\mathrm{S}}}
     \|\bm{C}_{\bm{\theta}}(\bm{z}_n) -
     \bm{C}^{(\mathrm{P})}_{\bm{\theta}}(\bm{z}_n)\|_{\mathrm{F}}^2
     / \|\bm{C}_{\bm{\theta}}(\bm{z}_n)\|_{\mathrm{F}}^2$), together with guarded
     `vae_validation_zero_mse_and_nmse` (requiring `[Nonempty ι]`, non-zero event probability, and
     non-zero Frobenius slice norm) and joint witness `vae_validation_nonvacuity`.
2. **Section IV.B — Channel Clustering (`letter_arxiv.tex:248-261`)**:
   - `cluster_mean_zero_and_cov_toeplitz`: for any family of measurable side-information cluster
     subsets $A_k \subseteq \mathcal{Z}$ with $P(\bm{z}^{-1}(A_k)) \neq 0$ in a sensing/clustering
     setup, the conditioned measure is a probability measure and every cluster $A_k$ has vanishing
     conditional mean $\mathbb{E}[\bm{H} \mid \bm{z} \in A_k] = \bm{0}$, four-domain Toeplitz
     covariance $\mathbb{E}[\bm{H}\bm{H}^{\mathrm{H}} \mid \bm{z} \in A_k] \in
     \bar{\mathcal{C}}_{\mathcal{T}}$, and 1D Toeplitz covariance slices across frequency, time, RX,
     and TX.
3. **Section IV.C — Channel Estimation (`letter_arxiv.tex:280-283`)**:
   - Scalar and vector-valued (`PiLp 2`) sensing-only MMSE optimality of the zero estimator
     (`mmse_sensing_zero_estimator_optimal`, `mmse_sensing_zero_estimator_optimal_vec`), joint
     pilot + sensing MMSE improvement (`mmse_joint_pilot_sensing_le`,
     `mmse_joint_pilot_sensing_le_vec`), noiseless direct-inference conditional mean
     (`direct_inference_noiseless_pilot_condMean_eq`), and the concrete noisy-pilot witness
     `direct_inference_noisy_pilot_strict_mmse_reduction` ($H = \mathrm{e}^{-j\beta}$,
     $z_{\mathrm{pilot}} = \cos\beta + \eta$, $\eta \in \{-1, +1\}$ uniform, proving
     $0 < \mathrm{MMSE}(H \mid z_{\mathrm{pilot}}) < \mathrm{MMSE}(H \mid \emptyset) = 1$ and
     $\mathbb{E}[H \mid z_{\mathrm{pilot}}] \neq^{\text{a.e.}} 0$).
4. **Joint Intended-Domain Non-Vacuity Witness (`intended_domain_nonvacuity_beta_main`)**:
   - Concrete 2-path ($L = 2$) four-domain ($M_{\mathrm{SC}} = M_{\mathrm{SN}} = M_{\mathrm{R}} =
     M_{\mathrm{T}} = 2$, $\Delta f = \Delta T = 1$) channel model on
     $\Omega = (\mathrm{Fin}\ 2 \to \mathbb{R})$ with $P = \texttt{uniformPhaseVecMeasure 2}$
     jointly inhabiting all hypotheses of Theorem 1 with a strictly non-zero four-domain Toeplitz
     covariance matrix.
-/

@[expose] public section

namespace Papers.arxiv_2406_04282

open MeasureTheory ProbabilityTheory Complex Matrix
open scoped Matrix ComplexConjugate ENNReal InnerProductSpace Matrix.Norms.Frobenius
  ProbabilityTheory

/-! ### 1. Section IV.A: Toeplitz Projection & Channel Modeling Validation Metrics -/

section ChannelModeling

/-- The finite set of index pairs $(i, j) \in \mathrm{Fin}\ F \times \mathrm{Fin}\ F$ lying on the
$k$-th diagonal ($i - j = k$). -/
def lagPairs (F : ℕ) (k : ℤ) : Finset (Fin F × Fin F) :=
  Finset.univ.filter fun p : Fin F × Fin F ↦ (p.1 : ℤ) - (p.2 : ℤ) = k

/-- Membership characterization for `lagPairs`. -/
@[simp, grind =]
theorem mem_lagPairs_iff {F : ℕ} {k : ℤ} {p : Fin F × Fin F} :
    p ∈ lagPairs F k ↔ (p.1 : ℤ) - (p.2 : ℤ) = k := by
  simp [lagPairs]

/-- Every index pair $(i, j) \in \mathrm{Fin}\ F \times \mathrm{Fin}\ F$ belongs to
`lagPairs F ((i : ℤ) - (j : ℤ))`. -/
theorem mem_lagPairs_sub {F : ℕ} (i j : Fin F) :
    (i, j) ∈ lagPairs F ((i : ℤ) - (j : ℤ)) := by
  simp

/-- For any $i, j \in \mathrm{Fin}\ F$, the diagonal index set `lagPairs F ((i : ℤ) - (j : ℤ))` has
non-zero cardinality. -/
theorem card_lagPairs_sub_ne_zero {F : ℕ} (i j : Fin F) :
    (lagPairs F ((i : ℤ) - (j : ℤ))).card ≠ 0 :=
  Finset.card_ne_zero.mpr ⟨(i, j), mem_lagPairs_sub i j⟩

/-- The arithmetic mean of the entries of
$C : \mathrm{Matrix}\ (\mathrm{Fin}\ F)\ (\mathrm{Fin}\ F)\ \mathbb{C}$ along the $k$-th diagonal
(`letter_arxiv.tex:246`). -/
noncomputable def lagAverage {F : ℕ} (C : Matrix (Fin F) (Fin F) ℂ) (k : ℤ) : ℂ :=
  ((lagPairs F k).card : ℂ)⁻¹ * ∑ p ∈ lagPairs F k, C p.1 p.2

/-- The orthogonal diagonal-averaging Toeplitz projection $\bm{C}^{(\mathrm{P})}$ of an $F \times F$
matrix $\bm{C}$, obtained by replacing every sub- and super-diagonal of $\bm{C}$ with its arithmetic
mean (`letter_arxiv.tex:246`). -/
noncomputable def toeplitzProjection {F : ℕ}
    (C : Matrix (Fin F) (Fin F) ℂ) : Matrix (Fin F) (Fin F) ℂ :=
  Matrix.toeplitz F (lagAverage C)

/-- Definitional expansion of `toeplitzProjection`. -/
theorem toeplitzProjection_def {F : ℕ} (C : Matrix (Fin F) (Fin F) ℂ) :
    toeplitzProjection C = Matrix.toeplitz F (lagAverage C) := rfl

/-- Entrywise evaluation of `toeplitzProjection`. -/
@[simp]
theorem toeplitzProjection_apply {F : ℕ} (C : Matrix (Fin F) (Fin F) ℂ) (i j : Fin F) :
    toeplitzProjection C i j = lagAverage C ((i : ℤ) - (j : ℤ)) :=
  Matrix.toeplitz_apply F (lagAverage C) i j

/-- The Toeplitz projection `toeplitzProjection C` of any matrix $C$ satisfies `Matrix.IsToeplitz`.
-/
theorem isToeplitz_toeplitzProjection {F : ℕ} (C : Matrix (Fin F) (Fin F) ℂ) :
    (toeplitzProjection C).IsToeplitz :=
  Matrix.isToeplitz_toeplitz F (lagAverage C)

/-- Any canonical Toeplitz matrix `Matrix.toeplitz F φ` is invariant under `toeplitzProjection`. -/
@[simp]
theorem toeplitzProjection_toeplitz (F : ℕ) (φ : ℤ → ℂ) :
    toeplitzProjection (Matrix.toeplitz F φ) = Matrix.toeplitz F φ := by
  ext i j
  simp only [toeplitzProjection_apply, Matrix.toeplitz_apply, lagAverage]
  have hcongr : (∑ p ∈ lagPairs F ((i : ℤ) - (j : ℤ)), φ ((p.1 : ℤ) - (p.2 : ℤ))) =
      ∑ _p ∈ lagPairs F ((i : ℤ) - (j : ℤ)), φ ((i : ℤ) - (j : ℤ)) :=
    Finset.sum_congr rfl fun p hp ↦ by rw [mem_lagPairs_iff.mp hp]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀, one_mul]
  exact Nat.cast_ne_zero.mpr (card_lagPairs_sub_ne_zero i j)

/-- If $C$ satisfies `Matrix.IsToeplitz`, then its Toeplitz projection equals $C$. -/
theorem toeplitzProjection_eq_self_of_isToeplitz {F : ℕ}
    {C : Matrix (Fin F) (Fin F) ℂ} (hC : C.IsToeplitz) :
    toeplitzProjection C = C := by
  rcases (Matrix.isToeplitz_iff_exists_toeplitz C).mp hC with ⟨φ, rfl⟩
  exact toeplitzProjection_toeplitz F φ

/-- A matrix $C$ equals its Toeplitz projection $\bm{C}^{(\mathrm{P})}$ if and only if $C$ is
Toeplitz (`letter_arxiv.tex:246`). -/
theorem toeplitzProjection_eq_self_iff {F : ℕ} (C : Matrix (Fin F) (Fin F) ℂ) :
    toeplitzProjection C = C ↔ C.IsToeplitz :=
  ⟨fun h ↦ h ▸ isToeplitz_toeplitzProjection C,
    toeplitzProjection_eq_self_of_isToeplitz⟩

/-- The Toeplitz projection `toeplitzProjection` is idempotent. -/
@[simp]
theorem toeplitzProjection_idem {F : ℕ} (C : Matrix (Fin F) (Fin F) ℂ) :
    toeplitzProjection (toeplitzProjection C) = toeplitzProjection C :=
  toeplitzProjection_eq_self_of_isToeplitz (isToeplitz_toeplitzProjection C)

/-- **Orthogonality of Complex Toeplitz Projection (`letter_arxiv.tex:246`)**:
for any $F \times F$ complex matrix $C$ and any Toeplitz matrix $T$, the residual
$C - \bm{C}^{(\mathrm{P})}$ is orthogonal to $T$ in the complex Frobenius inner product. -/
theorem frobenius_inner_sub_toeplitzProjection_eq_zero {F : ℕ}
    (C T : Matrix (Fin F) (Fin F) ℂ) (hT : T.IsToeplitz) :
    ⟪C - toeplitzProjection C, T⟫_ℂ = 0 := by
  rw [Matrix.frobenius_inner_eq_sum_conj_mul, ← Finset.sum_product']
  simp only [Finset.univ_product_univ]
  let key : Fin F × Fin F → ℤ := fun p ↦ (p.1 : ℤ) - (p.2 : ℤ)
  have hsum :
      (∑ p : Fin F × Fin F,
          (starRingEnd ℂ) ((C - toeplitzProjection C) p.1 p.2) * T p.1 p.2) =
        ∑ k ∈ Finset.univ.image key,
          ∑ p ∈ Finset.univ.filter (fun q : Fin F × Fin F ↦ key q = k),
            (starRingEnd ℂ) ((C - toeplitzProjection C) p.1 p.2) * T p.1 p.2 :=
    (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image key)
      (fun p _ ↦ Finset.mem_image_of_mem key (Finset.mem_univ p))
      (fun p : Fin F × Fin F ↦
        (starRingEnd ℂ) ((C - toeplitzProjection C) p.1 p.2) * T p.1 p.2)).symm
  rw [hsum]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  obtain ⟨p₀, _, hp₀⟩ := Finset.mem_image.mp hk
  have hcard : ((lagPairs F k).card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨p₀, mem_lagPairs_iff.mpr hp₀⟩)
  have hterm :
      ∀ p ∈ lagPairs F k,
        (starRingEnd ℂ) ((C - toeplitzProjection C) p.1 p.2) * T p.1 p.2 =
          (starRingEnd ℂ) (C p.1 p.2 - lagAverage C k) * T p₀.1 p₀.2 := by
    intro p hp
    have hpk := mem_lagPairs_iff.mp hp
    have hproj : (C - toeplitzProjection C) p.1 p.2 = C p.1 p.2 - lagAverage C k := by
      simp [toeplitzProjection_apply, hpk]
    have hTp : T p.1 p.2 = T p₀.1 p₀.2 := hT p.1 p.2 p₀.1 p₀.2 (hpk.trans hp₀.symm)
    rw [hproj, hTp]
  change ∑ p ∈ lagPairs F k,
      (starRingEnd ℂ) ((C - toeplitzProjection C) p.1 p.2) * T p.1 p.2 = 0
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have hdiff : ∑ p ∈ lagPairs F k, (C p.1 p.2 - lagAverage C k) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, lagAverage, ← mul_assoc,
      mul_inv_cancel₀ hcard, one_mul, sub_self]
  have hconj : ∑ p ∈ lagPairs F k, (starRingEnd ℂ) (C p.1 p.2 - lagAverage C k) = 0 := by
    rw [← map_sum, hdiff, map_zero]
  rw [hconj, zero_mul]

/-- **Frobenius Optimality of `toeplitzProjection` (`letter_arxiv.tex:246`)**:
among all $F \times F$ complex Toeplitz matrices $T$, `toeplitzProjection C` minimizes the
Frobenius distance $\|C - T\|_{\mathrm{F}}$. -/
theorem frobenius_norm_sub_toeplitzProjection_le {F : ℕ}
    (C T : Matrix (Fin F) (Fin F) ℂ) (hT : T.IsToeplitz) :
    ‖C - toeplitzProjection C‖ ≤ ‖C - T‖ := by
  have horth : ⟪C - toeplitzProjection C, toeplitzProjection C - T⟫_ℂ = 0 :=
    frobenius_inner_sub_toeplitzProjection_eq_zero C (toeplitzProjection C - T)
      ((isToeplitz_toeplitzProjection C).sub hT)
  have hsplit : C - T = (C - toeplitzProjection C) + (toeplitzProjection C - T) := by abel
  have hpyth : ‖C - T‖ ^ 2 = ‖C - toeplitzProjection C‖ ^ 2 + ‖toeplitzProjection C - T‖ ^ 2 := by
    rw [hsplit, norm_add_sq (𝕜 := ℂ), horth, RCLike.zero_re, mul_zero, add_zero]
  have hsq : ‖C - toeplitzProjection C‖ ^ 2 ≤ ‖C - T‖ ^ 2 := by
    linarith [sq_nonneg ‖toeplitzProjection C - T‖]
  nlinarith [norm_nonneg (C - toeplitzProjection C), norm_nonneg (C - T)]

/-- **Uniqueness of the Frobenius Toeplitz Projection (`letter_arxiv.tex:246`)**:
a complex Toeplitz matrix $T$ satisfies
$\|C - T\|_{\mathrm{F}} = \|C - \bm{C}^{(\mathrm{P})}\|_{\mathrm{F}}$ if and only if
$T = \bm{C}^{(\mathrm{P})}$. -/
theorem frobenius_norm_sub_toeplitzProjection_eq_iff {F : ℕ}
    (C T : Matrix (Fin F) (Fin F) ℂ) (hT : T.IsToeplitz) :
    ‖C - T‖ = ‖C - toeplitzProjection C‖ ↔ T = toeplitzProjection C := by
  constructor
  · intro h
    have horth : ⟪C - toeplitzProjection C, toeplitzProjection C - T⟫_ℂ = 0 :=
      frobenius_inner_sub_toeplitzProjection_eq_zero C (toeplitzProjection C - T)
        ((isToeplitz_toeplitzProjection C).sub hT)
    have hsplit : C - T = (C - toeplitzProjection C) + (toeplitzProjection C - T) := by abel
    have hpyth :
        ‖C - T‖ ^ 2 = ‖C - toeplitzProjection C‖ ^ 2 + ‖toeplitzProjection C - T‖ ^ 2 := by
      rw [hsplit, norm_add_sq (𝕜 := ℂ), horth, RCLike.zero_re, mul_zero, add_zero]
    have hsq : ‖C - T‖ ^ 2 = ‖C - toeplitzProjection C‖ ^ 2 := by rw [h]
    have hnorm0 : ‖toeplitzProjection C - T‖ ^ 2 = 0 := by linarith
    have hzero : toeplitzProjection C - T = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
    exact (sub_eq_zero.mp hzero).symm
  · rintro rfl
    rfl

/-- Sample mean squared error
$\mathrm{MSE} = \frac{1}{N_{\mathrm{S}}} \sum_{s} \|\bm{\mu}_{\bm{\theta}}(\bm{z}_s) - \bm{0}\|_2^2$
evaluating how closely a collection of conditional mean vectors $\bm{\mu}_{\bm{\theta}}(\bm{z}_s)$
matches the theoretical zero conditional mean of Theorem 1 (`letter_arxiv.tex:246`). -/
noncomputable def sampleMeanMSE {ι α : Type*} [Fintype ι] [Fintype α]
    (μ_z : ι → α → ℂ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ s : ι, ∑ j : α, ‖μ_z s j‖ ^ 2

/-- Sample normalized mean squared error
$\mathrm{nMSE} = \frac{1}{N_{\mathrm{S}}} \sum_{s}
\|\bm{C}_{\bm{\theta}}(\bm{z}_s) - \bm{C}^{(\mathrm{P})}_{\bm{\theta}}(\bm{z}_s)\|_{\mathrm{F}}^2 /
\|\bm{C}_{\bm{\theta}}(\bm{z}_s)\|_{\mathrm{F}}^2$
evaluating how closely a collection of conditional covariance matrices
$\bm{C}_{\bm{\theta}}(\bm{z}_s)$ matches its Toeplitz projection
$\bm{C}^{(\mathrm{P})}_{\bm{\theta}}(\bm{z}_s)$ (`letter_arxiv.tex:246`). -/
noncomputable def sampleToeplitzNMSE {ι : Type*} [Fintype ι] {F : ℕ}
    (C_z : ι → Matrix (Fin F) (Fin F) ℂ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ *
    ∑ s : ι, ‖toeplitzProjection (C_z s) - C_z s‖ ^ 2 / ‖C_z s‖ ^ 2

/-- **Section IV.A — Generative Model Validation by Theorem 1** (,
`letter_arxiv.tex:244-246`):
for any non-empty finite sample of measurable side-information regions $A_s \subseteq \mathcal{Z}$
with non-zero probabilities $P(\bm{z}^{-1}(A_s)) \neq 0$ and non-zero spatial RX conditional
covariance slices $\bm{C}_{\bm{\theta}}(\bm{z}_s) \neq 0$, when the generative model moments match
the true event-conditioned channel moments under `HasJointCondUniformPhases`, Theorem 1 guarantees
that both validation errors vanish:
$$\mathrm{MSE} = 0 \quad \text{and} \quad \mathrm{nMSE} = 0.$$ -/
theorem vae_validation_zero_mse_and_nmse
    {Ω 𝓩 ι : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓩] [Fintype ι] [Nonempty ι]
    (M_SC M_SN M_R M_T L : ℕ) (Δf ΔT : ℝ)
    {Ξ : Ω → ChannelParams L} {β : Ω → Fin L → ℝ} {z : Ω → 𝓩} {P : Measure Ω}
    [IsProbabilityMeasure P] (hβ : Measurable β) (hΞ : Measurable Ξ) (hz : Measurable z)
    (hp_sqrt : ∀ ℓ : Fin L, Integrable (fun ω ↦ Real.sqrt (Ξ ω ℓ).p) P)
    (hp_prod :
      ∀ ℓ ℓ' : Fin L, Integrable (fun ω ↦ Real.sqrt (Ξ ω ℓ).p * Real.sqrt (Ξ ω ℓ').p) P)
    (hcond : HasJointCondUniformPhases β Ξ z P)
    (A : ι → Set 𝓩) (hA : ∀ s : ι, MeasurableSet (A s))
    (hpos : ∀ s : ι, P (z ⁻¹' A s) ≠ 0)
    (i_f : Fin M_SC) (i_t : Fin M_SN) (i_T : Fin M_T)
    (hne : ∀ s : ι,
      rxSlice (eventChannelCov M_SC M_SN M_R M_T L Δf ΔT Ξ β z P (A s)) i_f i_t i_T ≠ 0) :
    (0 < (Fintype.card ι : ℝ)) ∧
      (∀ s : ι, IsProbabilityMeasure (P[|z ⁻¹' A s])) ∧
      (∀ s : ι,
        0 < ‖rxSlice (eventChannelCov M_SC M_SN M_R M_T L Δf ΔT Ξ β z P (A s))
          i_f i_t i_T‖ ^ 2) ∧
      sampleMeanMSE (fun s : ι ↦ eventChannelMean M_SC M_SN M_R M_T L Δf ΔT Ξ β z P (A s)) = 0 ∧
      sampleToeplitzNMSE (fun s : ι ↦
        rxSlice (eventChannelCov M_SC M_SN M_R M_T L Δf ΔT Ξ β z P (A s)) i_f i_t i_T) = 0 := by
  have hmain := beta_main M_SC M_SN M_R M_T L Δf ΔT hβ hΞ hz hp_sqrt hp_prod hcond
  refine ⟨Nat.cast_pos.mpr Fintype.card_pos,
    fun s ↦ cond_isProbabilityMeasure_of_finite (hpos s) (measure_ne_top _ _),
    fun s ↦ sq_pos_iff.mpr (norm_ne_zero_iff.mpr (hne s)), ?_, ?_⟩
  · simp only [sampleMeanMSE]
    have hzero (s : ι) :
        eventChannelMean M_SC M_SN M_R M_T L Δf ΔT Ξ β z P (A s) = 0 :=
      (hmain.2.2 (hA s)).1
    simp [hzero]
  · simp only [sampleToeplitzNMSE]
    have htoep (s : ι) :
        toeplitzProjection
          (rxSlice (eventChannelCov M_SC M_SN M_R M_T L Δf ΔT Ξ β z P (A s)) i_f i_t i_T) =
          rxSlice (eventChannelCov M_SC M_SN M_R M_T L Δf ΔT Ξ β z P (A s)) i_f i_t i_T := by
      apply toeplitzProjection_eq_self_of_isToeplitz
      exact (isToeplitzCovMatrix_rxSlice
        (hmain.2.2 (hA s)).2 i_f i_t i_T).1
    simp [htoep]

end ChannelModeling

/-! ### 2. Section IV.B: Channel Clustering -/

section ChannelClustering

/-- **Section IV.B — Channel Clustering Characterization** (`letter_arxiv.tex:248-261`):
for any family of measurable side-information cluster subsets $A_k \subseteq \mathcal{Z}$
($k \in K$) with non-zero cluster probability $P(\bm{z}^{-1}(A_k)) \neq 0$ in a sensing/clustering
setup where $\bm{\beta}$ satisfies prior phase uniformity (`HasUniformPhases β P`), prior
path/phase independence (`HasIndependentPhases β Ξ P`), and independence from $(\bm{\Xi}, \bm{z})$
(`IndepFun β (fun ω ↦ (Ξ ω, z ω)) P`), the conditioned measure $P[\cdot \mid \bm{z} \in A_k]$ is
a probability measure and every cluster $k \in K$ has zero cluster mean (`eventChannelMean = 0`),
four-domain Toeplitz cluster covariance (`eventChannelCov ∈ fourDomainToeplitzCovSet`), and 1D
Toeplitz covariance slices across frequency, time, RX, and TX. -/
theorem cluster_mean_zero_and_cov_toeplitz
    {Ω 𝓩 K : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓩]
    (M_SC M_SN M_R M_T L : ℕ) (Δf ΔT : ℝ)
    {Ξ : Ω → ChannelParams L} {β : Ω → Fin L → ℝ} {z : Ω → 𝓩} {P : Measure Ω}
    [IsProbabilityMeasure P] (hβ : Measurable β) (hΞ : Measurable Ξ) (hz : Measurable z)
    (hp_sqrt : ∀ ℓ : Fin L, Integrable (fun ω ↦ Real.sqrt (Ξ ω ℓ).p) P)
    (hp_prod :
      ∀ ℓ ℓ' : Fin L, Integrable (fun ω ↦ Real.sqrt (Ξ ω ℓ).p * Real.sqrt (Ξ ω ℓ').p) P)
    (hunif : HasUniformPhases β P) (hind : HasIndependentPhases β Ξ P)
    (hind_z : IndepFun β (fun ω ↦ (Ξ ω, z ω)) P)
    (clusterSet : K → Set 𝓩) (hcluster : ∀ k : K, MeasurableSet (clusterSet k)) (k : K)
    (hpos : P (z ⁻¹' clusterSet k) ≠ 0) :
    IsProbabilityMeasure (P[|z ⁻¹' clusterSet k]) ∧
      eventChannelMean M_SC M_SN M_R M_T L Δf ΔT Ξ β z P (clusterSet k) = 0 ∧
      eventChannelCov M_SC M_SN M_R M_T L Δf ΔT Ξ β z P (clusterSet k) ∈
        fourDomainToeplitzCovSet M_SC M_SN M_R M_T ∧
      (∀ (i_t : Fin M_SN) (i_R : Fin M_R) (i_T : Fin M_T),
        freqSlice (eventChannelCov M_SC M_SN M_R M_T L Δf ΔT Ξ β z P (clusterSet k))
          i_t i_R i_T ∈ toeplitzCovSet M_SC) ∧
      (∀ (i_f : Fin M_SC) (i_R : Fin M_R) (i_T : Fin M_T),
        timeSlice (eventChannelCov M_SC M_SN M_R M_T L Δf ΔT Ξ β z P (clusterSet k))
          i_f i_R i_T ∈ toeplitzCovSet M_SN) ∧
      (∀ (i_f : Fin M_SC) (i_t : Fin M_SN) (i_T : Fin M_T),
        rxSlice (eventChannelCov M_SC M_SN M_R M_T L Δf ΔT Ξ β z P (clusterSet k))
          i_f i_t i_T ∈ toeplitzCovSet M_R) ∧
      (∀ (i_f : Fin M_SC) (i_t : Fin M_SN) (i_R : Fin M_R),
        txSlice (eventChannelCov M_SC M_SN M_R M_T L Δf ΔT Ξ β z P (clusterSet k))
          i_f i_t i_R ∈ toeplitzCovSet M_T) := by
  have hprob : IsProbabilityMeasure (P[|z ⁻¹' clusterSet k]) :=
    cond_isProbabilityMeasure_of_finite hpos (measure_ne_top _ _)
  have hsens := sensing_modeling_preserves_zero_mean_and_toeplitz
    M_SC M_SN M_R M_T L Δf ΔT hβ hΞ hz hp_sqrt hp_prod hunif hind hind_z
  obtain ⟨hmean, hcov⟩ := hsens.2.2.2 (hcluster k)
  exact ⟨hprob, hmean, hcov,
    fun i_t i_R i_T ↦ isToeplitzCovMatrix_freqSlice hcov i_t i_R i_T,
    fun i_f i_R i_T ↦ isToeplitzCovMatrix_timeSlice hcov i_f i_R i_T,
    fun i_f i_t i_T ↦ isToeplitzCovMatrix_rxSlice hcov i_f i_t i_T,
    fun i_f i_t i_R ↦ isToeplitzCovMatrix_txSlice hcov i_f i_t i_R⟩

end ChannelClustering

/-! ### 3. Section IV.C: Channel Estimation & MMSE Optimality -/

section ChannelEstimation

/-- **Section IV.C — Sensing-Only MMSE Optimality of the Zero Estimator**
(`letter_arxiv.tex:282`):
under marginal conditional phase uniformity `HasMarginalCondUniformPhases β Ξ z_sens P`, the
conditional mean $\mathbb{E}[\bm{H}_i \mid \bm{z}_{\mathrm{sens}}]$ vanishes almost everywhere, so
for every square-integrable channel entry $\bm{H}_i$ and every
$\sigma(\bm{z}_{\mathrm{sens}})$-almost everywhere strongly measurable $L^2$ estimator
$\hat{H}_i : \Omega \to \mathbb{C}$, the zero estimator achieves the minimum mean-square error:
$$\int_\Omega \|\bm{H}_i(\omega)\|^2\,\mathrm{d}P(\omega) \le
\int_\Omega \|\bm{H}_i(\omega) - \hat{H}_i(\omega)\|^2\,\mathrm{d}P(\omega).$$ -/
theorem mmse_sensing_zero_estimator_optimal
    {Ω 𝓩 : Type*} [MeasurableSpace Ω] [m𝓩 : MeasurableSpace 𝓩]
    (M_SC M_SN M_R M_T L : ℕ) (Δf ΔT : ℝ)
    {Ξ : Ω → ChannelParams L} {β : Ω → Fin L → ℝ} {z_sens : Ω → 𝓩} {P : Measure Ω}
    [IsProbabilityMeasure P] (hβ : Measurable β) (hΞ : Measurable Ξ) (hz : Measurable z_sens)
    (hp_int : ∀ ℓ : Fin L, Integrable (fun ω ↦ Real.sqrt (Ξ ω ℓ).p) P)
    (hcond : HasMarginalCondUniformPhases β Ξ z_sens P)
    (i : ChannelIndex M_SC M_SN M_R M_T)
    (hH_L2 : MemLp (fun ω ↦ channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω) (β ω) i) 2 P)
    {H_hat : Ω → ℂ} (hHat_meas : AEStronglyMeasurable[m𝓩.comap z_sens] H_hat P)
    (hHat_L2 : MemLp H_hat 2 P) :
    (∫ ω, ‖channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω) (β ω) i‖ ^ 2 ∂P) ≤
      ∫ ω, ‖channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω) (β ω) i - H_hat ω‖ ^ 2 ∂P := by
  have hle := ProbabilityTheory.integral_norm_sub_condExp_sq_le hz.comap_le hH_L2 hHat_meas hHat_L2
  have hzero := condChannelMean_ae_eq_zero M_SC M_SN M_R M_T L Δf ΔT hβ hΞ hz hp_int hcond i
  have hcongr :
      (∫ ω, ‖channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω) (β ω) i -
          P[fun ω' ↦ channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω') (β ω') i |
            m𝓩.comap z_sens] ω‖ ^ 2 ∂P) =
        ∫ ω, ‖channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω) (β ω) i‖ ^ 2 ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hzero] with ω hω
    change ‖channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω) (β ω) i -
        condChannelMean M_SC M_SN M_R M_T L Δf ΔT Ξ β z_sens P ω i‖ ^ 2 = _
    rw [hω, Pi.zero_apply, sub_zero]
  linarith

/-- **Section IV.C — Joint Pilot + Sensing MMSE Improvement** (`letter_arxiv.tex:282`):
for any square-integrable channel coordinate $X = \bm{H}_i : \Omega \to \mathbb{C}$, conditioning
jointly on pilot observations $\bm{z}_{\mathrm{pilot}}$ and sensing side information
$\bm{z}_{\mathrm{sens}}$ yields a conditional MMSE bounded above by both the pilot-only MMSE and
the sensing-only MMSE. -/
theorem mmse_joint_pilot_sensing_le
    {Ω 𝓩_pilot 𝓩_sens : Type*} [MeasurableSpace Ω]
    [mP : MeasurableSpace 𝓩_pilot] [mS : MeasurableSpace 𝓩_sens]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {z_pilot : Ω → 𝓩_pilot} {z_sens : Ω → 𝓩_sens}
    (hP : Measurable z_pilot) (hS : Measurable z_sens)
    {X : Ω → ℂ} (hX : MemLp X 2 P) :
    (∫ ω, ‖X ω - P[X | (inferInstance : MeasurableSpace (𝓩_pilot × 𝓩_sens)).comap
        (fun ω' ↦ (z_pilot ω', z_sens ω'))] ω‖ ^ 2 ∂P) ≤
      (∫ ω, ‖X ω - P[X | mP.comap z_pilot] ω‖ ^ 2 ∂P) ∧
    (∫ ω, ‖X ω - P[X | (inferInstance : MeasurableSpace (𝓩_pilot × 𝓩_sens)).comap
        (fun ω' ↦ (z_pilot ω', z_sens ω'))] ω‖ ^ 2 ∂P) ≤
      (∫ ω, ‖X ω - P[X | mS.comap z_sens] ω‖ ^ 2 ∂P) := by
  have hm_joint : (inferInstance : MeasurableSpace (𝓩_pilot × 𝓩_sens)).comap
      (fun ω' ↦ (z_pilot ω', z_sens ω')) ≤ (inferInstance : MeasurableSpace Ω) :=
    (hP.prodMk hS).comap_le
  have hm_pilot : mP.comap z_pilot ≤
      (inferInstance : MeasurableSpace (𝓩_pilot × 𝓩_sens)).comap
        (fun ω' ↦ (z_pilot ω', z_sens ω')) := by
    change mP.comap (Prod.fst ∘ fun ω' ↦ (z_pilot ω', z_sens ω')) ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_fst.comap_le
  have hm_sens : mS.comap z_sens ≤
      (inferInstance : MeasurableSpace (𝓩_pilot × 𝓩_sens)).comap
        (fun ω' ↦ (z_pilot ω', z_sens ω')) := by
    change mS.comap (Prod.snd ∘ fun ω' ↦ (z_pilot ω', z_sens ω')) ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_snd.comap_le
  exact ⟨ProbabilityTheory.integral_norm_sub_condExp_sq_le hm_joint hX
      (stronglyMeasurable_condExp.mono hm_pilot).aestronglyMeasurable
      (hX.condExp one_le_two),
    ProbabilityTheory.integral_norm_sub_condExp_sq_le hm_joint hX
      (stronglyMeasurable_condExp.mono hm_sens).aestronglyMeasurable
      (hX.condExp one_le_two)⟩

/-- **Section III.B & IV.C — Direct-Inference Noiseless Pilot Observation Yields Non-Zero
Conditional Mean** (`letter_arxiv.tex:228, 282`):
in contrast to the sensing setup ($\bm{z} \to \bm{\Xi}$, $\bm{z} \to \bm{H}$), when the side
information is a direct observation of the channel coordinate
$z_{\mathrm{pilot}}(\omega) = \bm{H}_i(\omega)$ ($\bm{H} \to \bm{z}$ in Figure 1 c)), the
conditional expectation $\mathbb{E}[\bm{H}_i \mid \sigma(z_{\mathrm{pilot}})]$ equals $\bm{H}_i$
everywhere. -/
theorem direct_inference_noiseless_pilot_condMean_eq
    {Ω : Type*} [MeasurableSpace Ω] (M_SC M_SN M_R M_T L : ℕ) (Δf ΔT : ℝ)
    (Ξ : Ω → ChannelParams L) (β : Ω → Fin L → ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (i : ChannelIndex M_SC M_SN M_R M_T)
    (hH_meas : Measurable fun ω ↦ channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω) (β ω) i)
    (hH_int : Integrable (fun ω ↦ channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω) (β ω) i) P) :
    (fun ω ↦ condChannelMean M_SC M_SN M_R M_T L Δf ΔT Ξ β
      (fun ω' ↦ channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω') (β ω') i) P ω i) =
      fun ω ↦ channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω) (β ω) i := by
  have hsm : StronglyMeasurable[
      (inferInstance : MeasurableSpace ℂ).comap
        (fun ω' ↦ channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω') (β ω') i)]
      (fun ω ↦ channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω) (β ω) i) :=
    stronglyMeasurable_id.comp_measurable fun s hs ↦ ⟨s, hs, rfl⟩
  exact condExp_of_stronglyMeasurable hH_meas.comap_le hsm hH_int

/-- Vector-valued sensing-only conditional expectation vanishes almost everywhere on
`PiLp 2 (fun _ : ChannelIndex M_SC M_SN M_R M_T ↦ ℂ)` under `HasMarginalCondUniformPhases`. -/
theorem condExp_channelVec_lp_ae_eq_zero
    {Ω 𝓩 : Type*} [MeasurableSpace Ω] [m𝓩 : MeasurableSpace 𝓩]
    (M_SC M_SN M_R M_T L : ℕ) (Δf ΔT : ℝ)
    {Ξ : Ω → ChannelParams L} {β : Ω → Fin L → ℝ} {z_sens : Ω → 𝓩} {P : Measure Ω}
    [IsProbabilityMeasure P] (hβ : Measurable β) (hΞ : Measurable Ξ) (hz : Measurable z_sens)
    (hp_int : ∀ ℓ : Fin L, Integrable (fun ω ↦ Real.sqrt (Ξ ω ℓ).p) P)
    (hcond : HasMarginalCondUniformPhases β Ξ z_sens P)
    (hH_int :
      Integrable (fun ω ↦ WithLp.toLp 2 (channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω) (β ω))) P) :
    P[fun ω ↦ WithLp.toLp 2 (channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω) (β ω)) |
      m𝓩.comap z_sens] =ᵐ[P] 0 := by
  have hall : ∀ i ∈ (Finset.univ : Finset (ChannelIndex M_SC M_SN M_R M_T)),
      (fun ω ↦ (P[fun ω' ↦ WithLp.toLp 2
          (channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω') (β ω')) |
        m𝓩.comap z_sens] ω).ofLp i) =ᵐ[P] 0 := by
    intro i _
    let proj : PiLp 2 (fun _ : ChannelIndex M_SC M_SN M_R M_T ↦ ℂ) →L[ℝ] ℂ :=
      PiLp.proj (𝕜 := ℝ) 2 (fun _ : ChannelIndex M_SC M_SN M_R M_T ↦ ℂ) i
    have hcomm := proj.comp_condExp_comm (m := m𝓩.comap z_sens) hH_int
    have hzero := condChannelMean_ae_eq_zero M_SC M_SN M_R M_T L Δf ΔT hβ hΞ hz hp_int hcond i
    refine (hcomm.trans ?_).trans hzero
    rfl
  filter_upwards [(ae_ball_iff (Finset.countable_toSet Finset.univ)).mpr hall] with ω hω
  ext i
  exact hω i (Finset.mem_univ i)

/-- **Section IV.C — Vector-Valued Sensing-Only MMSE Optimality of the Zero Estimator**
(`letter_arxiv.tex:282`):
on the full four-domain Hilbert space `PiLp 2 (fun _ : ChannelIndex M_SC M_SN M_R M_T ↦ ℂ)`,
under `HasMarginalCondUniformPhases β Ξ z_sens P`, the zero vector estimator achieves the global
minimum mean-square error $\mathbb{E}[\|\bm{H}\|_{\mathrm{F}}^2] \le
\mathbb{E}[\|\bm{H} - \hat{\bm{H}}\|_{\mathrm{F}}^2]$ among all $\sigma(\bm{z}_{\mathrm{sens}})$-
measurable $L^2$ estimators $\hat{\bm{H}}$. -/
theorem mmse_sensing_zero_estimator_optimal_vec
    {Ω 𝓩 : Type*} [MeasurableSpace Ω] [m𝓩 : MeasurableSpace 𝓩]
    (M_SC M_SN M_R M_T L : ℕ) (Δf ΔT : ℝ)
    {Ξ : Ω → ChannelParams L} {β : Ω → Fin L → ℝ} {z_sens : Ω → 𝓩} {P : Measure Ω}
    [IsProbabilityMeasure P] (hβ : Measurable β) (hΞ : Measurable Ξ) (hz : Measurable z_sens)
    (hp_int : ∀ ℓ : Fin L, Integrable (fun ω ↦ Real.sqrt (Ξ ω ℓ).p) P)
    (hcond : HasMarginalCondUniformPhases β Ξ z_sens P)
    (hH_L2 : MemLp
      (fun ω ↦ WithLp.toLp 2 (channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω) (β ω))) 2 P)
    {H_hat : Ω → PiLp 2 (fun _ : ChannelIndex M_SC M_SN M_R M_T ↦ ℂ)}
    (hHat_meas : AEStronglyMeasurable[m𝓩.comap z_sens] H_hat P)
    (hHat_L2 : MemLp H_hat 2 P) :
    (∫ ω, ‖WithLp.toLp 2 (channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω) (β ω))‖ ^ 2 ∂P) ≤
      ∫ ω, ‖WithLp.toLp 2 (channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω) (β ω)) - H_hat ω‖ ^ 2
        ∂P := by
  let : InnerProductSpace ℝ (PiLp 2 (fun _ : ChannelIndex M_SC M_SN M_R M_T ↦ ℂ)) :=
    InnerProductSpace.complexToReal
  have hle := ProbabilityTheory.integral_norm_sub_condExp_sq_le hz.comap_le hH_L2 hHat_meas hHat_L2
  have hzero := condExp_channelVec_lp_ae_eq_zero M_SC M_SN M_R M_T L Δf ΔT hβ hΞ hz hp_int hcond
    (hH_L2.integrable one_le_two)
  have hcongr :
      (∫ ω, ‖WithLp.toLp 2 (channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω) (β ω)) -
          P[fun ω' ↦ WithLp.toLp 2 (channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω') (β ω')) |
            m𝓩.comap z_sens] ω‖ ^ 2 ∂P) =
        ∫ ω, ‖WithLp.toLp 2 (channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω) (β ω))‖ ^ 2 ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hzero] with ω hω
    rw [hω, Pi.zero_apply, sub_zero]
  linarith

/-- **Section IV.C — Vector-Valued Joint Pilot + Sensing MMSE Improvement**
(`letter_arxiv.tex:282`):
for any square-integrable channel vector $X : \Omega \to \mathrm{PiLp}\ 2\ (\iota \to \mathbb{C})$,
conditioning jointly on $(\bm{z}_{\mathrm{pilot}}, \bm{z}_{\mathrm{sens}})$ yields conditional
MMSE bounded above by both the pilot-only MMSE and the sensing-only MMSE. -/
theorem mmse_joint_pilot_sensing_le_vec
    {Ω 𝓩_pilot 𝓩_sens ι : Type*} [MeasurableSpace Ω]
    [mP : MeasurableSpace 𝓩_pilot] [mS : MeasurableSpace 𝓩_sens] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {z_pilot : Ω → 𝓩_pilot} {z_sens : Ω → 𝓩_sens}
    (hP : Measurable z_pilot) (hS : Measurable z_sens)
    {X : Ω → PiLp 2 (fun _ : ι ↦ ℂ)} (hX : MemLp X 2 P) :
    (∫ ω, ‖X ω - P[X | (inferInstance : MeasurableSpace (𝓩_pilot × 𝓩_sens)).comap
        (fun ω' ↦ (z_pilot ω', z_sens ω'))] ω‖ ^ 2 ∂P) ≤
      (∫ ω, ‖X ω - P[X | mP.comap z_pilot] ω‖ ^ 2 ∂P) ∧
    (∫ ω, ‖X ω - P[X | (inferInstance : MeasurableSpace (𝓩_pilot × 𝓩_sens)).comap
        (fun ω' ↦ (z_pilot ω', z_sens ω'))] ω‖ ^ 2 ∂P) ≤
      (∫ ω, ‖X ω - P[X | mS.comap z_sens] ω‖ ^ 2 ∂P) := by
  let : InnerProductSpace ℝ (PiLp 2 (fun _ : ι ↦ ℂ)) := InnerProductSpace.complexToReal
  have hm_joint : (inferInstance : MeasurableSpace (𝓩_pilot × 𝓩_sens)).comap
      (fun ω' ↦ (z_pilot ω', z_sens ω')) ≤ (inferInstance : MeasurableSpace Ω) :=
    (hP.prodMk hS).comap_le
  have hm_pilot : mP.comap z_pilot ≤
      (inferInstance : MeasurableSpace (𝓩_pilot × 𝓩_sens)).comap
        (fun ω' ↦ (z_pilot ω', z_sens ω')) := by
    change mP.comap (Prod.fst ∘ fun ω' ↦ (z_pilot ω', z_sens ω')) ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_fst.comap_le
  have hm_sens : mS.comap z_sens ≤
      (inferInstance : MeasurableSpace (𝓩_pilot × 𝓩_sens)).comap
        (fun ω' ↦ (z_pilot ω', z_sens ω')) := by
    change mS.comap (Prod.snd ∘ fun ω' ↦ (z_pilot ω', z_sens ω')) ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_snd.comap_le
  exact ⟨ProbabilityTheory.integral_norm_sub_condExp_sq_le hm_joint hX
      (stronglyMeasurable_condExp.mono hm_pilot).aestronglyMeasurable
      (hX.condExp one_le_two),
    ProbabilityTheory.integral_norm_sub_condExp_sq_le hm_joint hX
      (stronglyMeasurable_condExp.mono hm_sens).aestronglyMeasurable
      (hX.condExp one_le_two)⟩

/-- Uniform symmetric Bernoulli measure on `Bool` representing $\eta \in \{-1, +1\}$ with
$P(\eta = +1) = P(\eta = -1) = 1/2$. -/
noncomputable def noisyPilotBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

instance instIsProbabilityMeasureNoisyPilotBool :
    IsProbabilityMeasure noisyPilotBoolMeasure :=
  ⟨by simp [noisyPilotBoolMeasure, ENNReal.inv_two_add_inv_two]⟩

/-- Joint product measure $\mu_{\mathcal{U}([0, 2\pi])} \times \mu_{\mathrm{Bool}}$ on
$\Omega = \mathbb{R} \times \mathrm{Bool}$ for the noisy-pilot direct-inference model. -/
noncomputable def noisyPilotMeasure : Measure (ℝ × Bool) :=
  uniformTwoPiMeasure.prod noisyPilotBoolMeasure

instance instIsProbabilityMeasureNoisyPilot :
    IsProbabilityMeasure noisyPilotMeasure := by
  dsimp [noisyPilotMeasure]
  infer_instance

/-- Deterministic unit-power 1-path channel parameters ($L = 1, p_0 = 1, \tau_0 = \nu_0 =
\theta_{\mathrm{R}, 0} = \theta_{\mathrm{T}, 0} = 0$) for the noisy-pilot model. -/
noncomputable def noisyPilotXi : ℝ × Bool → ChannelParams 1 :=
  fun _ _ ↦ { p := 1, τ := 0, ν := 0, θ_R := 0, θ_T := 0 }

/-- Phase vector $\beta_0(\omega) = \omega_1$ for the noisy-pilot model. -/
def noisyPilotBeta : ℝ × Bool → Fin 1 → ℝ :=
  fun ω _ ↦ ω.1

/-- Noisy pilot observation $z_{\mathrm{pilot}}(\beta, \eta) = \cos\beta + \eta$ where
$\eta \in \{-1, +1\}$ is uniform. -/
noncomputable def noisyPilotObs : ℝ × Bool → ℝ :=
  fun ω ↦ Real.cos ω.1 + if ω.2 then (1 : ℝ) else (-1 : ℝ)

/-- Single index $(0, 0, 0, 0)$ in `ChannelIndex 1 1 1 1`. -/
def pilotIdx0 : ChannelIndex 1 1 1 1 := (0, 0, 0, 0)

private lemma channelVec_noisyPilot (ω : ℝ × Bool) :
    channelVec 1 1 1 1 1 1 1 (noisyPilotXi ω) (noisyPilotBeta ω) pilotIdx0 =
      Complex.exp (-Complex.I * (ω.1 : ℂ)) := by
  simp [channelVec_apply, noisyPilotXi, noisyPilotBeta, pilotIdx0, pathSteeringVec_def,
    fourDomainVec_apply, freqSteeringVec_apply, timeSteeringVec_apply, rxSteeringVec_apply,
    txSteeringVec_apply]

private lemma measurePreserving_twoPiSub_uniformTwoPiMeasure :
    MeasurePreserving (fun θ : ℝ ↦ 2 * Real.pi - θ) uniformTwoPiMeasure uniformTwoPiMeasure := by
  have hmeas : Measurable fun θ : ℝ ↦ 2 * Real.pi - θ := measurable_const.sub measurable_id
  have hmp_vol : MeasurePreserving (fun θ : ℝ ↦ 2 * Real.pi - θ) volume volume :=
    MeasureTheory.Measure.measurePreserving_sub_left volume (2 * Real.pi)
  have hpre : (fun θ : ℝ ↦ 2 * Real.pi - θ) ⁻¹' Set.Icc (0 : ℝ) (2 * Real.pi) =
      Set.Icc (0 : ℝ) (2 * Real.pi) := by
    ext θ; simp only [Set.mem_preimage, Set.mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;>
      exact ⟨by linarith, by linarith⟩
  refine ⟨hmeas, ?_⟩
  rw [uniformTwoPiMeasure_def, ProbabilityTheory.cond]
  ext s hs
  rw [Measure.map_apply hmeas hs, smul_apply, smul_apply,
    Measure.restrict_apply (hmeas hs), Measure.restrict_apply hs]
  congr 1
  nth_rw 1 [← hpre]
  rw [← Set.preimage_inter]
  exact hmp_vol.measure_preimage (hs.inter measurableSet_Icc).nullMeasurableSet

private lemma integral_cos_two_mul_uniformTwoPiMeasure :
    ∫ θ, Real.cos (2 * θ) ∂uniformTwoPiMeasure = 0 := by
  rw [integral_uniformTwoPiMeasure, smul_eq_mul,
    intervalIntegral.integral_comp_mul_left (fun x ↦ Real.cos x) (by norm_num : (2 : ℝ) ≠ 0),
    integral_cos]
  have h4pi : Real.sin (2 * (2 * Real.pi)) = 0 := by
    rw [show (2 : ℝ) * (2 * Real.pi) = ((4 : ℕ) : ℝ) * Real.pi by norm_cast; ring,
      Real.sin_nat_mul_pi]
  simp [h4pi]

private lemma integral_cos_sq_uniformTwoPiMeasure :
    ∫ θ, Real.cos θ ^ 2 ∂uniformTwoPiMeasure = 1 / 2 := by
  have hcs : (fun θ : ℝ ↦ Real.cos θ ^ 2) = fun θ ↦ 1 / 2 + (1 / 2) * Real.cos (2 * θ) := by
    ext θ
    have h2 := Real.cos_two_mul θ
    linarith
  have hc : Continuous (fun θ : ℝ ↦ (1 / 2 : ℝ) * Real.cos (2 * θ)) :=
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hint : Integrable (fun θ : ℝ ↦ (1 / 2 : ℝ) * Real.cos (2 * θ)) uniformTwoPiMeasure :=
    Integrable.of_bound hc.aestronglyMeasurable (1 / 2) (ae_of_all _ fun θ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
  rw [hcs, integral_add (integrable_const _) hint, integral_const, integral_const_mul,
    integral_cos_two_mul_uniformTwoPiMeasure]
  simp [Measure.real]

private lemma integral_sin_sq_uniformTwoPiMeasure :
    ∫ θ, Real.sin θ ^ 2 ∂uniformTwoPiMeasure = 1 / 2 := by
  have hsn : (fun θ : ℝ ↦ Real.sin θ ^ 2) = fun θ ↦ 1 - Real.cos θ ^ 2 := by
    ext θ
    linarith [Real.sin_sq_add_cos_sq θ]
  have hint : Integrable (fun θ : ℝ ↦ Real.cos θ ^ 2) uniformTwoPiMeasure :=
    Integrable.of_bound
      (Real.continuous_cos.pow 2).aestronglyMeasurable 1 (ae_of_all _ fun θ ↦ by
        rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _))
  rw [hsn, integral_sub (integrable_const _) hint, integral_const,
    integral_cos_sq_uniformTwoPiMeasure]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  norm_num

/-- **Section III.B & IV.C — Non-Trivial Noisy-Pilot Direct-Inference Witness**:
for the 1-path channel $H = \mathrm{e}^{-j\beta}$ with prior $\beta \sim \mathcal{U}([0, 2\pi])$
(satisfying `HasUniformPhases` and `HasIndependentPhases`) and noisy pilot observation
$z_{\mathrm{pilot}} = \cos\beta + \eta$ ($\eta \in \{-1, +1\}$ uniform), conditioning on
$z_{\mathrm{pilot}}$ strictly reduces the conditional MMSE while leaving non-zero residual error
($0 < \mathrm{MMSE}(H \mid z_{\mathrm{pilot}}) < \mathrm{MMSE}(H \mid \emptyset) = 1$), and the
conditional mean $\mathbb{E}[H \mid z_{\mathrm{pilot}}]$ does not vanish almost everywhere. -/
theorem direct_inference_noisy_pilot_strict_mmse_reduction :
    HasUniformPhases noisyPilotBeta noisyPilotMeasure ∧
    HasIndependentPhases noisyPilotBeta noisyPilotXi noisyPilotMeasure ∧
    (∫ ω, ‖channelVec 1 1 1 1 1 1 1 (noisyPilotXi ω) (noisyPilotBeta ω) pilotIdx0 -
        noisyPilotMeasure[fun ω' ↦
          channelVec 1 1 1 1 1 1 1 (noisyPilotXi ω') (noisyPilotBeta ω') pilotIdx0 | ⊥]
          ω‖ ^ 2 ∂noisyPilotMeasure) = 1 ∧
    0 < (∫ ω, ‖channelVec 1 1 1 1 1 1 1 (noisyPilotXi ω) (noisyPilotBeta ω) pilotIdx0 -
        noisyPilotMeasure[fun ω' ↦
          channelVec 1 1 1 1 1 1 1 (noisyPilotXi ω') (noisyPilotBeta ω') pilotIdx0 |
            (inferInstance : MeasurableSpace ℝ).comap noisyPilotObs] ω‖ ^ 2
          ∂noisyPilotMeasure) ∧
    (∫ ω, ‖channelVec 1 1 1 1 1 1 1 (noisyPilotXi ω) (noisyPilotBeta ω) pilotIdx0 -
        noisyPilotMeasure[fun ω' ↦
          channelVec 1 1 1 1 1 1 1 (noisyPilotXi ω') (noisyPilotBeta ω') pilotIdx0 |
            (inferInstance : MeasurableSpace ℝ).comap noisyPilotObs] ω‖ ^ 2
          ∂noisyPilotMeasure) <
      (∫ ω, ‖channelVec 1 1 1 1 1 1 1 (noisyPilotXi ω) (noisyPilotBeta ω) pilotIdx0 -
          noisyPilotMeasure[fun ω' ↦
            channelVec 1 1 1 1 1 1 1 (noisyPilotXi ω') (noisyPilotBeta ω') pilotIdx0 | ⊥]
            ω‖ ^ 2 ∂noisyPilotMeasure) ∧
    ¬ ((fun ω ↦ condChannelMean 1 1 1 1 1 1 1 noisyPilotXi noisyPilotBeta noisyPilotObs
        noisyPilotMeasure ω pilotIdx0) =ᵐ[noisyPilotMeasure] 0) := by
  let H_coord : ℝ × Bool → ℂ := fun ω ↦
    channelVec 1 1 1 1 1 1 1 (noisyPilotXi ω) (noisyPilotBeta ω) pilotIdx0
  have hunif : HasUniformPhases noisyPilotBeta noisyPilotMeasure := by
    intro ℓ
    rw [Fin.eq_zero ℓ]
    refine { aemeasurable := measurable_fst.aemeasurable, map_eq := ?_ }
    change Measure.map Prod.fst (uniformTwoPiMeasure.prod noisyPilotBoolMeasure) =
      uniformTwoPiMeasure
    exact measurePreserving_fst.map_eq
  have hind : HasIndependentPhases noisyPilotBeta noisyPilotXi noisyPilotMeasure := by
    refine ⟨indepFun_const_right _ _, ?_⟩
    rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s f _
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    · obtain ⟨i, hi⟩ := hne
      have hs : s = {i} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hi, fun j _ ↦ Subsingleton.elim j i⟩
      subst hs
      simp
  have hH_eq : H_coord = fun ω : ℝ × Bool ↦ Complex.exp (-Complex.I * (ω.1 : ℂ)) :=
    funext channelVec_noisyPilot
  have hH_meas : Measurable H_coord := by
    rw [hH_eq]
    exact Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_fst))
  have hH_norm (ω : ℝ × Bool) : ‖H_coord ω‖ = 1 := by
    dsimp only [H_coord]
    rw [channelVec_noisyPilot,
      show -Complex.I * (ω.1 : ℂ) = ((-ω.1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hH_L2 : MemLp H_coord 2 noisyPilotMeasure :=
    MemLp.of_bound hH_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ (hH_norm ω).le)
  have hH_int_zero : ∫ ω, H_coord ω ∂noisyPilotMeasure = 0 := by
    have hmul :
        H_coord = fun ω : ℝ × Bool ↦
          Complex.exp (-Complex.I * (ω.1 : ℂ)) * (fun _ : Bool ↦ (1 : ℂ)) ω.2 := by
      ext ω
      dsimp only [H_coord]
      rw [channelVec_noisyPilot, mul_one]
    rw [hmul, noisyPilotMeasure,
      integral_prod_mul (fun θ : ℝ ↦ Complex.exp (-Complex.I * (θ : ℂ)))
        (fun _ : Bool ↦ (1 : ℂ)),
      integral_exp_neg_I_mul_uniformTwoPiMeasure, zero_mul]
  have h_empty :
      (∫ ω, ‖H_coord ω - noisyPilotMeasure[H_coord | ⊥] ω‖ ^ 2 ∂noisyPilotMeasure) = 1 := by
    simp [MeasureTheory.condExp_bot, hH_int_zero, hH_norm]
  have hz_meas : Measurable noisyPilotObs :=
    (Real.continuous_cos.measurable.comp measurable_fst).add
      ((measurable_from_top
        (f := fun b : Bool ↦ if b then (1 : ℝ) else (-1 : ℝ))).comp measurable_snd)
  let η : Bool → ℝ := fun b ↦ if b then 1 else -1
  let H_hat : ℝ × Bool → ℂ := fun ω ↦ (((1 / 3 : ℝ) * noisyPilotObs ω : ℝ) : ℂ)
  have hHat_meas :
      AEStronglyMeasurable[(inferInstance : MeasurableSpace ℝ).comap noisyPilotObs] H_hat
        noisyPilotMeasure :=
    ((Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id)).stronglyMeasurable.comp_measurable
      (Measurable.of_comap_le le_rfl :
        Measurable[(inferInstance : MeasurableSpace ℝ).comap noisyPilotObs]
          noisyPilotObs)).aestronglyMeasurable
  have hHat_L2 : MemLp H_hat 2 noisyPilotMeasure := by
    have hsm : StronglyMeasurable H_hat :=
      ((Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)).stronglyMeasurable.comp_measurable hz_meas)
    refine MemLp.of_bound hsm.aestronglyMeasurable (2 / 3) (ae_of_all _ fun ω ↦ ?_)
    have hη_le : |η ω.2| ≤ 1 := by cases ω.2 <;> norm_num [η]
    have hobs_le : |noisyPilotObs ω| ≤ 2 := by
      calc |noisyPilotObs ω| = |Real.cos ω.1 + η ω.2| := rfl
        _ ≤ |Real.cos ω.1| + |η ω.2| := abs_add_le _ _
        _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) hη_le
        _ = 2 := by norm_num
    rw [show H_hat ω = (((1 / 3 : ℝ) * noisyPilotObs ω : ℝ) : ℂ) from rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    linarith
  have h_upper :
      (∫ ω, ‖H_coord ω - noisyPilotMeasure[H_coord |
        (inferInstance : MeasurableSpace ℝ).comap noisyPilotObs] ω‖ ^ 2
          ∂noisyPilotMeasure) ≤ 5 / 6 := by
    have hle :=
      ProbabilityTheory.integral_norm_sub_condExp_sq_le hz_meas.comap_le hH_L2 hHat_meas hHat_L2
    have hpt (ω : ℝ × Bool) :
        ‖H_coord ω - H_hat ω‖ ^ 2 =
          (10 / 9 - 5 / 9 * Real.cos ω.1 ^ 2) + (-4 / 9 * Real.cos ω.1) * η ω.2 := by
      have hH_cs : H_coord ω = (Real.cos ω.1 : ℂ) - Complex.I * (Real.sin ω.1 : ℂ) := by
        dsimp only [H_coord]
        rw [channelVec_noisyPilot,
          show -Complex.I * (ω.1 : ℂ) = ((-ω.1 : ℝ) : ℂ) * Complex.I by push_cast; ring]
        apply Complex.ext
        · rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg]
          simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
        · rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg]
          simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
      have hre : (H_coord ω - H_hat ω).re = 2 / 3 * Real.cos ω.1 - 1 / 3 * η ω.2 := by
        cases hb : ω.2 <;>
          simp [hb, hH_cs, H_hat, noisyPilotObs, η, -Complex.ofReal_cos,
            -Complex.ofReal_sin] <;> ring
      have him : (H_coord ω - H_hat ω).im = -Real.sin ω.1 := by
        simp [hH_cs, H_hat, -Complex.ofReal_cos, -Complex.ofReal_sin]
      have hη_sq : η ω.2 ^ 2 = 1 := by cases ω.2 <;> norm_num [η]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, ← sq, ← sq, neg_sq,
        Real.sin_sq]
      linear_combination (1 / 9 : ℝ) * hη_sq
    let f₁ : ℝ → ℝ := fun θ ↦ 10 / 9 - 5 / 9 * Real.cos θ ^ 2
    let f₂ : ℝ → ℝ := fun θ ↦ -4 / 9 * Real.cos θ
    have hf₁_int : Integrable (fun ω : ℝ × Bool ↦ f₁ ω.1) noisyPilotMeasure :=
      Integrable.of_bound
        ((continuous_const.sub (continuous_const.mul (Real.continuous_cos.pow 2))).comp
          continuous_fst).aestronglyMeasurable 2
        (ae_of_all _ fun ω ↦ by
          have h1 : Real.cos ω.1 ^ 2 ≤ 1 := by
            rw [← sq_abs]
            exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
          have h0 : 0 ≤ Real.cos ω.1 ^ 2 := sq_nonneg _
          rw [Real.norm_eq_abs]
          dsimp [f₁]
          rw [abs_le]
          constructor <;> linarith)
    have hf₂_int : Integrable (fun ω : ℝ × Bool ↦ f₂ ω.1 * η ω.2) noisyPilotMeasure := by
      have hm : Measurable (fun ω : ℝ × Bool ↦ f₂ ω.1 * η ω.2) :=
        ((continuous_const.mul Real.continuous_cos).measurable.comp measurable_fst).mul
          ((measurable_from_top (f := η)).comp measurable_snd)
      refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
      have hη_le : |η ω.2| ≤ 1 := by cases ω.2 <;> norm_num [η]
      have hf₂_le : |f₂ ω.1| ≤ 4 / 9 := by
        dsimp [f₂]
        rw [abs_mul, abs_of_nonpos (by norm_num)]
        linarith [Real.abs_cos_le_one ω.1]
      rw [Real.norm_eq_abs, abs_mul]
      calc |f₂ ω.1| * |η ω.2|
          ≤ (4 / 9) * 1 := mul_le_mul hf₂_le hη_le (abs_nonneg _) (by positivity)
        _ ≤ 1 := by norm_num
    have hint1 : ∫ ω : ℝ × Bool, f₁ ω.1 ∂noisyPilotMeasure = 5 / 6 := by
      have hf₁_sm : StronglyMeasurable f₁ :=
        (continuous_const.sub (continuous_const.mul (Real.continuous_cos.pow 2))).stronglyMeasurable
      have hcomp :
          ∫ ω : ℝ × Bool, f₁ ω.1 ∂noisyPilotMeasure = ∫ θ, f₁ θ ∂uniformTwoPiMeasure := by
        calc ∫ ω : ℝ × Bool, f₁ ω.1 ∂noisyPilotMeasure
            = ∫ ω : ℝ × Bool, f₁ ω.1 ∂(uniformTwoPiMeasure.prod noisyPilotBoolMeasure) := rfl
          _ = ∫ θ, f₁ θ ∂((uniformTwoPiMeasure.prod noisyPilotBoolMeasure).map Prod.fst) :=
            (integral_map measurable_fst.aemeasurable hf₁_sm.aestronglyMeasurable).symm
          _ = ∫ θ, f₁ θ ∂uniformTwoPiMeasure := by rw [measurePreserving_fst.map_eq]
      have hint_cs : Integrable (fun θ : ℝ ↦ (5 / 9 : ℝ) * Real.cos θ ^ 2) uniformTwoPiMeasure :=
        Integrable.of_bound
          (continuous_const.mul (Real.continuous_cos.pow 2)).aestronglyMeasurable 1
          (ae_of_all _ fun θ ↦ by
            have h1 : Real.cos θ ^ 2 ≤ 1 := by
              rw [← sq_abs]
              exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
              abs_of_nonneg (sq_nonneg _)]
            linarith)
      rw [hcomp]
      dsimp [f₁]
      rw [integral_sub (integrable_const _) hint_cs, integral_const, integral_const_mul,
        integral_cos_sq_uniformTwoPiMeasure]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      norm_num
    have hint2 : ∫ ω : ℝ × Bool, f₂ ω.1 * η ω.2 ∂noisyPilotMeasure = 0 := by
      have hη_zero : ∫ b, η b ∂noisyPilotBoolMeasure = 0 := by
        rw [integral_fintype (Integrable.of_finite : Integrable η noisyPilotBoolMeasure),
          Fintype.sum_bool]
        have ht : noisyPilotBoolMeasure.real {true} = 1 / 2 := by
          simp [Measure.real_def, noisyPilotBoolMeasure]
        have hf : noisyPilotBoolMeasure.real {false} = 1 / 2 := by
          simp [Measure.real_def, noisyPilotBoolMeasure]
        rw [ht, hf]
        norm_num [η]
      rw [noisyPilotMeasure, integral_prod_mul, hη_zero, mul_zero]
    have hhat_eq : ∫ ω, ‖H_coord ω - H_hat ω‖ ^ 2 ∂noisyPilotMeasure = 5 / 6 := by
      rw [show (fun ω ↦ ‖H_coord ω - H_hat ω‖ ^ 2) =
          fun ω ↦ f₁ ω.1 + f₂ ω.1 * η ω.2 from funext hpt,
        integral_add hf₁_int hf₂_int, hint1, hint2, add_zero]
    linarith
  let T : ℝ × Bool → ℝ × Bool := fun ω ↦ (2 * Real.pi - ω.1, ω.2)
  have hmp_T : MeasurePreserving T noisyPilotMeasure noisyPilotMeasure :=
    measurePreserving_twoPiSub_uniformTwoPiMeasure.prod (MeasurePreserving.id noisyPilotBoolMeasure)
  have him_pt (ω : ℝ × Bool) : (H_coord ω).im = -Real.sin ω.1 := by
    dsimp only [H_coord]
    rw [channelVec_noisyPilot,
      show -Complex.I * (ω.1 : ℂ) = ((-ω.1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  have him_ce :
      noisyPilotMeasure[fun ω ↦ (H_coord ω).im |
        (inferInstance : MeasurableSpace ℝ).comap noisyPilotObs] =ᵐ[noisyPilotMeasure] 0 := by
    have hint_im : Integrable (fun ω ↦ (H_coord ω).im) noisyPilotMeasure :=
      (Complex.imCLM.integrable_comp (hH_L2.integrable one_le_two))
    refine (ae_eq_condExp_of_forall_setIntegral_eq hz_meas.comap_le hint_im
      (fun _ _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_)
      stronglyMeasurable_zero.aestronglyMeasurable).symm
    obtain ⟨u, hu, rfl⟩ := hs
    have hpre_T : T ⁻¹' (noisyPilotObs ⁻¹' u) = noisyPilotObs ⁻¹' u := by
      ext ω
      simp [T, noisyPilotObs, Real.cos_two_pi_sub]
    have hneg_T (ω : ℝ × Bool) : (H_coord (T ω)).im = -(H_coord ω).im := by
      rw [him_pt, him_pt]
      simp [T, Real.sin_two_pi_sub]
    have hsm_ind :
        StronglyMeasurable
          ((noisyPilotObs ⁻¹' u).indicator (fun ω : ℝ × Bool ↦ (H_coord ω).im)) := by
      rw [show (fun ω : ℝ × Bool ↦ (H_coord ω).im) = fun ω ↦ -Real.sin ω.1 from funext him_pt]
      exact (Real.continuous_sin.neg.comp continuous_fst).stronglyMeasurable.indicator (hz_meas hu)
    have hI : ∫ ω in noisyPilotObs ⁻¹' u, (H_coord ω).im ∂noisyPilotMeasure =
        - ∫ ω in noisyPilotObs ⁻¹' u, (H_coord ω).im ∂noisyPilotMeasure := by
      have hm_set : MeasurableSet (noisyPilotObs ⁻¹' u) := hz_meas hu
      calc ∫ ω in noisyPilotObs ⁻¹' u, (H_coord ω).im ∂noisyPilotMeasure
          = ∫ ω, (noisyPilotObs ⁻¹' u).indicator (fun ω ↦ (H_coord ω).im) ω ∂noisyPilotMeasure :=
            (integral_indicator hm_set).symm
        _ = ∫ ω, (noisyPilotObs ⁻¹' u).indicator (fun ω ↦ (H_coord ω).im) ω
            ∂(noisyPilotMeasure.map T) := by rw [hmp_T.map_eq]
        _ = ∫ ω, (noisyPilotObs ⁻¹' u).indicator (fun ω ↦ (H_coord ω).im) (T ω)
            ∂noisyPilotMeasure :=
          integral_map hmp_T.measurable.aemeasurable hsm_ind.aestronglyMeasurable
        _ = ∫ ω, (noisyPilotObs ⁻¹' u).indicator (fun ω ↦ -(H_coord ω).im) ω
            ∂noisyPilotMeasure := by
          congr 1; ext ω
          by_cases hω : ω ∈ noisyPilotObs ⁻¹' u
          · have hTω : T ω ∈ noisyPilotObs ⁻¹' u := by rwa [← Set.mem_preimage, hpre_T]
            simp [hω, hTω, hneg_T]
          · have hTω : T ω ∉ noisyPilotObs ⁻¹' u := by
              intro hc; exact hω (by rwa [← hpre_T])
            simp [hω, hTω]
        _ = ∫ ω in noisyPilotObs ⁻¹' u, -(H_coord ω).im ∂noisyPilotMeasure :=
          integral_indicator hm_set
        _ = - ∫ ω in noisyPilotObs ⁻¹' u, (H_coord ω).im ∂noisyPilotMeasure := integral_neg _
    simp only [integral_zero]
    linarith
  have h_lower :
      1 / 2 ≤ ∫ ω, ‖H_coord ω - noisyPilotMeasure[H_coord |
        (inferInstance : MeasurableSpace ℝ).comap noisyPilotObs] ω‖ ^ 2 ∂noisyPilotMeasure := by
    have hce_im :
        (fun ω ↦ (noisyPilotMeasure[H_coord |
          (inferInstance : MeasurableSpace ℝ).comap noisyPilotObs] ω).im) =ᵐ[noisyPilotMeasure]
          0 := by
      have hcomm := Complex.imCLM.comp_condExp_comm
        (m := (inferInstance : MeasurableSpace ℝ).comap noisyPilotObs)
        (hH_L2.integrable one_le_two)
      exact hcomm |>.trans him_ce
    have hsin_eq :
        ∫ ω : ℝ × Bool, Real.sin ω.1 ^ 2 ∂noisyPilotMeasure = 1 / 2 := by
      have hsin_sm : StronglyMeasurable (fun θ : ℝ ↦ Real.sin θ ^ 2) :=
        (Real.continuous_sin.pow 2).stronglyMeasurable
      have hcomp : ∫ ω : ℝ × Bool, Real.sin ω.1 ^ 2 ∂noisyPilotMeasure =
          ∫ θ, Real.sin θ ^ 2 ∂uniformTwoPiMeasure := by
        calc ∫ ω : ℝ × Bool, Real.sin ω.1 ^ 2 ∂noisyPilotMeasure
            = ∫ ω : ℝ × Bool, Real.sin ω.1 ^ 2
              ∂(uniformTwoPiMeasure.prod noisyPilotBoolMeasure) := rfl
          _ = ∫ θ, Real.sin θ ^ 2
              ∂((uniformTwoPiMeasure.prod noisyPilotBoolMeasure).map Prod.fst) :=
            (integral_map measurable_fst.aemeasurable hsin_sm.aestronglyMeasurable).symm
          _ = ∫ θ, Real.sin θ ^ 2 ∂uniformTwoPiMeasure := by rw [measurePreserving_fst.map_eq]
      rw [hcomp, integral_sin_sq_uniformTwoPiMeasure]
    have hsin_int : Integrable (fun ω : ℝ × Bool ↦ Real.sin ω.1 ^ 2) noisyPilotMeasure :=
      Integrable.of_bound
        ((Real.continuous_sin.pow 2).comp continuous_fst).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _))
    have hdiff_int :
        Integrable (fun ω ↦ ‖H_coord ω - noisyPilotMeasure[H_coord |
          (inferInstance : MeasurableSpace ℝ).comap noisyPilotObs] ω‖ ^ 2)
          noisyPilotMeasure :=
      (hH_L2.sub (hH_L2.condExp one_le_two)).norm.integrable_sq
    have hmono : (fun ω : ℝ × Bool ↦ Real.sin ω.1 ^ 2) ≤ᵐ[noisyPilotMeasure]
        fun ω ↦ ‖H_coord ω - noisyPilotMeasure[H_coord |
          (inferInstance : MeasurableSpace ℝ).comap noisyPilotObs] ω‖ ^ 2 := by
      filter_upwards [hce_im] with ω hω
      have him0 : (H_coord ω - noisyPilotMeasure[H_coord |
          (inferInstance : MeasurableSpace ℝ).comap noisyPilotObs] ω).im = -Real.sin ω.1 := by
        simp [him_pt ω, hω]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him0]
      have hsq : Real.sin ω.1 ^ 2 ≤ (-Real.sin ω.1) * (-Real.sin ω.1) := by ring_nf; rfl
      linarith [mul_self_nonneg (H_coord ω - noisyPilotMeasure[H_coord |
        (inferInstance : MeasurableSpace ℝ).comap noisyPilotObs] ω).re]
    linarith [integral_mono_ae hsin_int hdiff_int hmono]
  have hnot_zero :
      ¬ ((fun ω ↦ condChannelMean 1 1 1 1 1 1 1 noisyPilotXi noisyPilotBeta noisyPilotObs
          noisyPilotMeasure ω pilotIdx0) =ᵐ[noisyPilotMeasure] 0) := by
    intro h0
    have hsq := ProbabilityTheory.integral_norm_sub_condExp_sq hz_meas.comap_le hH_L2
    have hnorm1 : ∫ ω, ‖H_coord ω‖ ^ 2 ∂noisyPilotMeasure = 1 := by
      simp [hH_norm]
    have hce0 :
        ∫ ω, ‖noisyPilotMeasure[H_coord |
          (inferInstance : MeasurableSpace ℝ).comap noisyPilotObs] ω‖ ^ 2 ∂noisyPilotMeasure =
          0 := by
      have hcongr :
          (fun ω ↦ ‖noisyPilotMeasure[H_coord |
            (inferInstance : MeasurableSpace ℝ).comap noisyPilotObs] ω‖ ^ 2) =ᵐ[
              noisyPilotMeasure] 0 := by
        filter_upwards [h0] with ω hω
        change ‖condChannelMean 1 1 1 1 1 1 1 noisyPilotXi noisyPilotBeta noisyPilotObs
          noisyPilotMeasure ω pilotIdx0‖ ^ 2 = 0
        rw [hω]
        simp
      rw [integral_congr_ae hcongr]
      simp
    change ∫ ω, ‖H_coord ω - noisyPilotMeasure[H_coord |
        (inferInstance : MeasurableSpace ℝ).comap noisyPilotObs] ω‖ ^ 2 ∂noisyPilotMeasure =
        ∫ ω, ‖H_coord ω‖ ^ 2 ∂noisyPilotMeasure -
        ∫ ω, ‖noisyPilotMeasure[H_coord |
          (inferInstance : MeasurableSpace ℝ).comap noisyPilotObs] ω‖ ^ 2 ∂noisyPilotMeasure
      at hsq
    rw [hnorm1, hce0, sub_zero] at hsq
    linarith
  exact ⟨hunif, hind, h_empty, by linarith, by linarith, hnot_zero⟩

end ChannelEstimation

/-! ### 4. Joint Intended-Domain Non-Vacuity Witness for Theorem 1 -/

section NonVacuity

/-- Under `uniformPhaseVecMeasure L`, the identity phase map $\bm{\beta}(\omega) = \omega$ satisfies
`HasUniformPhases`. -/
theorem hasUniformPhases_id_uniformPhaseVecMeasure (L : ℕ) :
    HasUniformPhases (fun ω : Fin L → ℝ ↦ ω) (uniformPhaseVecMeasure L) := by
  intro ℓ
  exact { aemeasurable := (measurable_pi_apply ℓ).aemeasurable
          map_eq := (measurePreserving_eval_uniformPhaseVecMeasure L ℓ).map_eq }

/-- Under `uniformPhaseVecMeasure L`, the identity phase map $\bm{\beta}(\omega) = \omega$ and any
deterministic channel parameter tuple $\bm{\Xi}_0 : \mathrm{ChannelParams}\ L$ satisfy
`HasIndependentPhases`. -/
theorem hasIndependentPhases_id_uniformPhaseVecMeasure (L : ℕ) (Ξ₀ : ChannelParams L) :
    HasIndependentPhases (fun ω : Fin L → ℝ ↦ ω) (fun _ ↦ Ξ₀) (uniformPhaseVecMeasure L) :=
  ⟨indepFun_const_right _ _, iIndepFun_pi fun _ ↦ measurable_id.aemeasurable⟩

/-- Origin four-domain index $(0, 0, 0, 0)$ in `ChannelIndex 2 2 2 2`. -/
def nonvacuityIdx0 : ChannelIndex 2 2 2 2 := (0, 0, 0, 0)

/-- **Joint Intended-Domain Non-Vacuity Theorem for Theorem 1 (`beta_main`)**:
on the 2-path ($L = 2$) four-domain ($M_{\mathrm{SC}} = M_{\mathrm{SN}} = M_{\mathrm{R}} =
M_{\mathrm{T}} = 2$, $\Delta f = \Delta T = 1$) wireless channel space
$\Omega = (\mathrm{Fin}\ 2 \to \mathbb{R})$ equipped with `uniformPhaseVecMeasure 2` and the
distinct 2-path parameters `errataParams`, all hypotheses of Theorem 1 (`HasUniformPhases`,
`HasIndependentPhases`, `HasJointCondUniformPhases`) are jointly satisfied, the conditional channel
mean vanishes, the conditioned covariance matrix belongs to `fourDomainToeplitzCovSet 2 2 2 2`, and
its diagonal entry at `nonvacuityIdx0` equals $2 \neq 0$. -/
theorem intended_domain_nonvacuity_beta_main :
    let P := uniformPhaseVecMeasure 2
    let β : (Fin 2 → ℝ) → Fin 2 → ℝ := id
    let Ξ : (Fin 2 → ℝ) → ChannelParams 2 := fun _ ↦ errataParams
    let z : (Fin 2 → ℝ) → Unit := fun _ ↦ ()
    HasUniformPhases β P ∧
    HasIndependentPhases β Ξ P ∧
    HasJointCondUniformPhases β Ξ z P ∧
    eventChannelMean 2 2 2 2 2 1 1 Ξ β z P Set.univ = 0 ∧
    eventChannelCov 2 2 2 2 2 1 1 Ξ β z P Set.univ ∈ fourDomainToeplitzCovSet 2 2 2 2 ∧
    eventChannelCov 2 2 2 2 2 1 1 Ξ β z P Set.univ nonvacuityIdx0 nonvacuityIdx0 = 2 := by
  dsimp only
  have hunif := hasUniformPhases_id_uniformPhaseVecMeasure 2
  have hind := hasIndependentPhases_id_uniformPhaseVecMeasure 2 errataParams
  have hcond := hasJointCondUniformPhases_of_indepFun
    (Ξ := fun _ : Fin 2 → ℝ ↦ errataParams) (z := fun _ : Fin 2 → ℝ ↦ ())
    hunif hind aemeasurable_const aemeasurable_const (indepFun_const_right _ _)
  have hmain := beta_main_eventCov 2 2 2 2 2 1 1 measurable_id measurable_const measurable_const
    (fun _ ↦ integrable_const _) (fun _ _ ↦ integrable_const _) hcond MeasurableSet.univ
  refine ⟨hunif, hind, hcond, hmain.1, hmain.2, ?_⟩
  have hcond_univ :
      (uniformPhaseVecMeasure 2)[|(fun _ : Fin 2 → ℝ ↦ ()) ⁻¹' (Set.univ : Set Unit)] =
        uniformPhaseVecMeasure 2 := by
    simp [ProbabilityTheory.cond]
  have hae := condChannelCov_ae_eq_condExp_diagonalChannelCov 2 2 2 2 2 1 1
    (P := uniformPhaseVecMeasure 2) (Ξ := fun _ ↦ errataParams) (β := id) (z := fun _ ↦ ())
    measurable_id measurable_const measurable_const (fun _ _ ↦ integrable_const _) hcond
    nonvacuityIdx0 nonvacuityIdx0
  have hdiag_val : diagonalChannelCov 2 2 2 2 2 1 1 errataParams
      nonvacuityIdx0 nonvacuityIdx0 = 2 := by
    have hp0 : (errataParams 0).p = 1 := rfl
    have hp1 : (errataParams 1).p = 1 := rfl
    have hst (ℓ : Fin 2) :
        pathSteeringVec 2 2 2 2 1 1 (errataParams ℓ) nonvacuityIdx0 = 1 := by
      simp [pathSteeringVec_def, nonvacuityIdx0, fourDomainVec_apply, freqSteeringVec_apply,
        timeSteeringVec_apply, rxSteeringVec_apply, txSteeringVec_apply]
    simp [diagonalChannelCov_def, Fin.sum_univ_two, hp0, hp1, pathCovMatrix_def,
      pathCrossMatrix_def, hst]
    norm_num
  change ∫ ω, vecOuter (channelVec 2 2 2 2 2 1 1 errataParams ω)
      (channelVec 2 2 2 2 2 1 1 errataParams ω) nonvacuityIdx0 nonvacuityIdx0
      ∂((uniformPhaseVecMeasure 2)[|(fun _ : Fin 2 → ℝ ↦ ()) ⁻¹' (Set.univ : Set Unit)]) = 2
  rw [hcond_univ, ← integral_condExp
    (m := (inferInstance : MeasurableSpace Unit).comap fun _ : Fin 2 → ℝ ↦ ())
    measurable_const.comap_le]
  have hae' :
      (uniformPhaseVecMeasure 2)[fun ω : Fin 2 → ℝ ↦
        vecOuter (channelVec 2 2 2 2 2 1 1 errataParams ω)
          (channelVec 2 2 2 2 2 1 1 errataParams ω) nonvacuityIdx0 nonvacuityIdx0 |
        (inferInstance : MeasurableSpace Unit).comap fun _ : Fin 2 → ℝ ↦ ()] =ᵐ[
          uniformPhaseVecMeasure 2]
      fun _ ↦ (2 : ℂ) := by
    refine hae.trans ?_
    simp only [hdiag_val]
    rw [condExp_const measurable_const.comap_le (2 : ℂ)]
  rw [integral_congr_ae hae', integral_const]
  simp [Measure.real]

/-- **Joint Intended-Domain Non-Vacuity Theorem for `vae_validation_zero_mse_and_nmse`**:
the 2-path four-domain channel space of `intended_domain_nonvacuity_beta_main` with non-empty
sample index `ι := Fin 1`, event `A _ := Set.univ`, and slice `(0, 0, 0)` jointly satisfies all
hypotheses of `vae_validation_zero_mse_and_nmse` (non-empty sample size, non-zero event
probability, and non-zero RX slice Frobenius norm `2 ≠ 0`) and yields vanishing `sampleMeanMSE` and
`sampleToeplitzNMSE`. -/
theorem vae_validation_nonvacuity :
    let P := uniformPhaseVecMeasure 2
    let β : (Fin 2 → ℝ) → Fin 2 → ℝ := id
    let Ξ : (Fin 2 → ℝ) → ChannelParams 2 := fun _ ↦ errataParams
    let z : (Fin 2 → ℝ) → Unit := fun _ ↦ ()
    let A : Fin 1 → Set Unit := fun _ ↦ Set.univ
    (∀ s : Fin 1, MeasurableSet (A s)) ∧
      (∀ s : Fin 1, P (z ⁻¹' A s) ≠ 0) ∧
      (∀ s : Fin 1,
        rxSlice (eventChannelCov 2 2 2 2 2 1 1 Ξ β z P (A s)) 0 0 0 ≠ 0) ∧
      (0 < (Fintype.card (Fin 1) : ℝ)) ∧
      (∀ s : Fin 1, IsProbabilityMeasure (P[|z ⁻¹' A s])) ∧
      (∀ s : Fin 1,
        0 < ‖rxSlice (eventChannelCov 2 2 2 2 2 1 1 Ξ β z P (A s)) 0 0 0‖ ^ 2) ∧
      sampleMeanMSE (fun s : Fin 1 ↦ eventChannelMean 2 2 2 2 2 1 1 Ξ β z P (A s)) = 0 ∧
      sampleToeplitzNMSE (fun s : Fin 1 ↦
        rxSlice (eventChannelCov 2 2 2 2 2 1 1 Ξ β z P (A s)) 0 0 0) = 0 := by
  dsimp only
  let A : Fin 1 → Set Unit := fun _ ↦ Set.univ
  have hwit := intended_domain_nonvacuity_beta_main
  have hcond := hwit.2.2.1
  have hval := hwit.2.2.2.2.2
  have hA : ∀ s : Fin 1, MeasurableSet (A s) := fun _ ↦ MeasurableSet.univ
  have hpos : ∀ s : Fin 1,
      uniformPhaseVecMeasure 2 ((fun _ : Fin 2 → ℝ ↦ ()) ⁻¹' A s) ≠ 0 := fun _ ↦ by
    simp [A]
  have hne : ∀ s : Fin 1,
      rxSlice (eventChannelCov 2 2 2 2 2 1 1 (fun _ ↦ errataParams) id
        (fun _ ↦ ()) (uniformPhaseVecMeasure 2) (A s)) 0 0 0 ≠ 0 := by
    intro _ hzero
    have hent := congrFun (congrFun hzero 0) 0
    change eventChannelCov 2 2 2 2 2 1 1 (fun _ ↦ errataParams) id
      (fun _ ↦ ()) (uniformPhaseVecMeasure 2) Set.univ nonvacuityIdx0 nonvacuityIdx0 = 0 at hent
    rw [hval] at hent
    norm_num at hent
  have hvae := vae_validation_zero_mse_and_nmse 2 2 2 2 2 1 1
    measurable_id measurable_const measurable_const
    (fun _ ↦ integrable_const _) (fun _ _ ↦ integrable_const _)
    hcond A hA hpos 0 0 0 hne
  exact ⟨hA, hpos, hne, hvae⟩

end NonVacuity

end Papers.arxiv_2406_04282
