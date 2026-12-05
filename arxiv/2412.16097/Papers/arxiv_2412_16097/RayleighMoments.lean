module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Bruno Clerckx,
   "Dual-Polarized Beyond Diagonal RIS", arXiv:2412.16097 (v1),
   https://arxiv.org/abs/2412.16097. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16097.Polarization
public import PaperLib.Probability.Gaussian.ProperComplexIndependence
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# i.i.d. Rayleigh Fading Channel Measures and Moment Identities

This module defines the independent and identically distributed (i.i.d.) circularly symmetric
complex Gaussian Rayleigh fading measures $\tilde{\mathbf{h}} \sim \mathcal{CN}(\mathbf{0},
\mathbf{I}_N)$ and $(\tilde{\mathbf{h}}_R, \tilde{\mathbf{h}}_T) \sim
\mathcal{CN}(\mathbf{0}, \mathbf{I}_N)^{\otimes 2}$ using
`TauCeti.Probability.properComplexGaussianMeasure`, and delegates coordinate moments, pairwise
independence, and subset-sum expectations used in Section III of Nerini and Clerckx,
*Dual-Polarized Beyond Diagonal RIS* (`arXiv:2412.16097v1`), to
`PaperLib.Probability.Gaussian.ProperComplexIndependence`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2412_16097.rayleighChannelMeasure` and
  `Papers.arxiv_2412_16097.rayleighJointMeasure`: single-channel law
  $\mathcal{CN}(\mathbf{0}, \mathbf{I}_N)$ and independent Tx/Rx joint product law.
- `Papers.arxiv_2412_16097.integral_norm_eval_rayleighChannelMeasure` and
  `Papers.arxiv_2412_16097.integral_norm_sq_eval_rayleighChannelMeasure`: coordinate modulus
  moments $\mathbb{E}[|[\tilde{\mathbf{h}}]_n|] = \sqrt{\pi}/2$ and
  $\mathbb{E}[|[\tilde{\mathbf{h}}]_n|^2] = 1$.
- `Papers.arxiv_2412_16097.indepFun_eval_rayleighChannelMeasure`,
  `Papers.arxiv_2412_16097.indepFun_norm_eval_rayleighChannelMeasure`, and
  `Papers.arxiv_2412_16097.integral_norm_mul_norm_rayleighChannelMeasure`: coordinate
  independence and cross-moment $\mathbb{E}[|[\tilde{\mathbf{h}}]_n| |[\tilde{\mathbf{h}}]_m|] =
  \pi / 4$ for $n \ne m$.
- `Papers.arxiv_2412_16097.integral_sum_norm_sq_rayleighChannelMeasure`,
  `Papers.arxiv_2412_16097.integral_sum_norm_sq_elementsOfPolarization_rayleighChannelMeasure`,
  `Papers.arxiv_2412_16097.integral_sum_sq_norm_prod_rayleighJointMeasure`, and
  `Papers.arxiv_2412_16097.integral_sum_mul_sum_disjoint_rayleighJointMeasure`: subset-sum
  expectations and integrability for single- and fully-connected Rayleigh scaling derivations.

## Source correspondence

- Section II (`main.tex:124`): i.i.d. Rayleigh fading model
  $\tilde{\mathbf{h}}_R, \tilde{\mathbf{h}}_T \sim \mathcal{CN}(\mathbf{0}, \mathbf{I})$.
- Section III-A (`main.tex:211–227`) and Section III-C (`main.tex:252–262`): first/second modulus
  moments $\sqrt{\pi}/2$ and $1$, sub-array norm expectations $N/2$, and expanded square
  expectations.
-/

public section

namespace Papers.arxiv_2412_16097

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ComplexOrder Matrix

/-! ## Section 1: Probability Measures for i.i.d. Rayleigh Fading Channels -/

/-- The proper complex Gaussian probability measure $\mathcal{CN}(\mathbf{0}, \mathbf{I}_N)$ on
$\mathbb{C}^N$ modeling an $N$-element i.i.d. Rayleigh fading channel vector. -/
noncomputable def rayleighChannelMeasure (N : ℕ) : Measure (Fin N → ℂ) :=
  properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)

/-- Unfolding lemma for `rayleighChannelMeasure`. -/
theorem rayleighChannelMeasure_def (N : ℕ) :
    rayleighChannelMeasure N =
      properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ) := by
  rfl

/-- The Rayleigh channel measure is a probability measure. -/
instance instIsProbabilityMeasureRayleighChannelMeasure (N : ℕ) :
    IsProbabilityMeasure (rayleighChannelMeasure N) := by
  rw [rayleighChannelMeasure_def]
  infer_instance

/-- The joint probability measure on $\mathbb{C}^N \times \mathbb{C}^N$ for independent i.i.d.
Rayleigh fading channels $(\tilde{\mathbf{h}}_R, \tilde{\mathbf{h}}_T)$. -/
noncomputable def rayleighJointMeasure (N : ℕ) : Measure ((Fin N → ℂ) × (Fin N → ℂ)) :=
  (rayleighChannelMeasure N).prod (rayleighChannelMeasure N)

/-- Unfolding lemma for `rayleighJointMeasure`. -/
theorem rayleighJointMeasure_def (N : ℕ) :
    rayleighJointMeasure N =
      (rayleighChannelMeasure N).prod (rayleighChannelMeasure N) := by
  rfl

/-- The joint Rayleigh channel measure is a probability measure. -/
instance instIsProbabilityMeasureRayleighJointMeasure (N : ℕ) :
    IsProbabilityMeasure (rayleighJointMeasure N) := by
  rw [rayleighJointMeasure_def]
  infer_instance

/-! ## Section 2: Coordinate Moments and Independence under Rayleigh Fading -/

/-- Squared coordinate modulus $h \mapsto \|h_n\|^2$ is integrable under
`rayleighChannelMeasure`. -/
theorem integrable_norm_sq_eval_rayleighChannelMeasure {N : ℕ} (n : Fin N) :
    Integrable (fun h : Fin N → ℂ ↦ ‖h n‖ ^ 2) (rayleighChannelMeasure N) := by
  rw [rayleighChannelMeasure_def]
  exact integrable_norm_sq_eval_properComplexGaussianMeasure_one n

/-- Under i.i.d. Rayleigh fading $\tilde{\mathbf{h}} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_N)$,
each coordinate modulus has expectation $\mathbb{E}[|[\tilde{\mathbf{h}}]_n|] = \sqrt{\pi} / 2$. -/
theorem integral_norm_eval_rayleighChannelMeasure {N : ℕ} (n : Fin N) :
    ∫ h, ‖h n‖ ∂rayleighChannelMeasure N = Real.sqrt Real.pi / 2 := by
  rw [rayleighChannelMeasure_def]
  exact integral_norm_eval_properComplexGaussianMeasure_one n

/-- Under i.i.d. Rayleigh fading $\tilde{\mathbf{h}} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_N)$,
each coordinate squared modulus has expectation
$\mathbb{E}[|[\tilde{\mathbf{h}}]_n|^2] = 1$. -/
theorem integral_norm_sq_eval_rayleighChannelMeasure {N : ℕ} (n : Fin N) :
    ∫ h, ‖h n‖ ^ 2 ∂rayleighChannelMeasure N = 1 := by
  rw [rayleighChannelMeasure_def]
  simpa using integral_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin N → ℂ)
    (C := (1 : Matrix (Fin N) (Fin N) ℂ)) Matrix.PosSemidef.one n

/-- Distinct coordinates of an i.i.d. Rayleigh fading channel vector are independent. -/
theorem indepFun_eval_rayleighChannelMeasure {N : ℕ} {n m : Fin N} (hnm : n ≠ m) :
    IndepFun (fun h : Fin N → ℂ ↦ h n) (fun h : Fin N → ℂ ↦ h m) (rayleighChannelMeasure N) := by
  rw [rayleighChannelMeasure_def]
  exact indepFun_eval_properComplexGaussianMeasure_one hnm

/-- Distinct coordinate moduli of an i.i.d. Rayleigh fading channel vector are independent. -/
theorem indepFun_norm_eval_rayleighChannelMeasure {N : ℕ} {n m : Fin N} (hnm : n ≠ m) :
    IndepFun (fun h : Fin N → ℂ ↦ ‖h n‖) (fun h : Fin N → ℂ ↦ ‖h m‖)
      (rayleighChannelMeasure N) := by
  rw [rayleighChannelMeasure_def]
  exact indepFun_norm_eval_properComplexGaussianMeasure_one hnm

/-- For distinct RIS elements $n \ne m$, the cross-moment of their channel magnitudes under
Rayleigh fading is $\mathbb{E}[|[\tilde{\mathbf{h}}]_n| |[\tilde{\mathbf{h}}]_m|] = \pi / 4$. -/
theorem integral_norm_mul_norm_rayleighChannelMeasure {N : ℕ} {n m : Fin N} (hnm : n ≠ m) :
    ∫ h, ‖h n‖ * ‖h m‖ ∂rayleighChannelMeasure N = Real.pi / 4 := by
  rw [rayleighChannelMeasure_def]
  exact integral_norm_mul_norm_properComplexGaussianMeasure_one hnm

/-- The expected sum of squared coordinate norms over any subset $S$ of RIS elements under
Rayleigh fading equals the cardinality $|S|$. -/
theorem integral_sum_norm_sq_rayleighChannelMeasure {N : ℕ} (S : Finset (Fin N)) :
    ∫ h, (∑ n ∈ S, ‖h n‖ ^ 2) ∂rayleighChannelMeasure N = (S.card : ℝ) := by
  rw [rayleighChannelMeasure_def]
  exact integral_sum_norm_sq_properComplexGaussianMeasure_one S

/-- The expected squared Euclidean norm of the sub-vector of RIS elements with polarization `pol`
under Rayleigh fading equals $N / 2$ when $N$ is even. -/
theorem integral_sum_norm_sq_elementsOfPolarization_rayleighChannelMeasure {N : ℕ}
    (hN : Even N) (pol : Polarization) :
    ∫ h, (∑ n ∈ elementsOfPolarization N pol, ‖h n‖ ^ 2) ∂rayleighChannelMeasure N =
      (N : ℝ) / 2 := by
  rw [integral_sum_norm_sq_rayleighChannelMeasure, card_elementsOfPolarization N hN,
    cast_div_two_of_even hN]

/-- Product of sums of element-wise channel product magnitudes is integrable under
`rayleighJointMeasure`. -/
theorem integrable_sum_mul_sum_rayleighJointMeasure {N : ℕ} (S T : Finset (Fin N)) :
    Integrable (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦
      (∑ n ∈ S, ‖p.1 n * p.2 n‖) * (∑ m ∈ T, ‖p.1 m * p.2 m‖))
      (rayleighJointMeasure N) := by
  rw [rayleighJointMeasure_def, rayleighChannelMeasure_def]
  exact integrable_sum_mul_sum_properComplexGaussianMeasure_one_prod S T

/-- Squared sum of element-wise channel product magnitudes is integrable under
`rayleighJointMeasure`. -/
theorem integrable_sum_sq_norm_prod_rayleighJointMeasure {N : ℕ} (S : Finset (Fin N)) :
    Integrable (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦
      (∑ n ∈ S, ‖p.1 n * p.2 n‖) ^ 2) (rayleighJointMeasure N) := by
  rw [rayleighJointMeasure_def, rayleighChannelMeasure_def]
  exact integrable_sum_sq_norm_prod_properComplexGaussianMeasure_one_prod S

/-- Expected squared sum of element-wise channel product magnitudes over a subset $S$ of RIS
elements under independent Rayleigh fading channels:
$\mathbb{E}[(\sum_{n \in S} |[\tilde{\mathbf{h}}_R]_n [\tilde{\mathbf{h}}_T]_n|)^2]
= |S| + |S|(|S| - 1)\frac{\pi^2}{16}$. -/
theorem integral_sum_sq_norm_prod_rayleighJointMeasure {N : ℕ} (S : Finset (Fin N)) :
    ∫ p, (∑ n ∈ S, ‖p.1 n * p.2 n‖) ^ 2 ∂rayleighJointMeasure N =
      (S.card : ℝ) + (S.card : ℝ) * ((S.card : ℝ) - 1) * (Real.pi ^ 2 / 16) := by
  rw [rayleighJointMeasure_def, rayleighChannelMeasure_def]
  exact integral_sum_sq_norm_prod_properComplexGaussianMeasure_one_prod S

/-- Expected product of sums of element-wise channel product magnitudes over disjoint RIS element
subsets $S$ and $T$ under independent Rayleigh fading channels:
$\mathbb{E}[(\sum_{n \in S} |[\tilde{\mathbf{h}}_R]_n [\tilde{\mathbf{h}}_T]_n|)
(\sum_{m \in T} |[\tilde{\mathbf{h}}_R]_m [\tilde{\mathbf{h}}_T]_m|)]
= |S| |T| \frac{\pi^2}{16}$. -/
theorem integral_sum_mul_sum_disjoint_rayleighJointMeasure {N : ℕ} {S T : Finset (Fin N)}
    (hST : Disjoint S T) :
    ∫ p, (∑ n ∈ S, ‖p.1 n * p.2 n‖) * (∑ m ∈ T, ‖p.1 m * p.2 m‖) ∂rayleighJointMeasure N =
      (S.card : ℝ) * (T.card : ℝ) * (Real.pi ^ 2 / 16) := by
  rw [rayleighJointMeasure_def, rayleighChannelMeasure_def]
  exact integral_sum_mul_sum_disjoint_properComplexGaussianMeasure_one_prod hST

end Papers.arxiv_2412_16097
