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

public import Papers.arxiv_2412_08222.Defs
public import Papers.arxiv_2412_08222.Architecture
public import Papers.arxiv_2412_08222.GaussianEntropy
public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Structured Information Bottleneck: Main Theorem, Algorithm 1, Non-Vacuity, and Erratum Witness

Main theoretical results for `arXiv:2412.08222v2` (*Structured IB: Improving Information Bottleneck
with Structured Feature Learning*):

1. **Discrete Target Mutual Information Bound**: For any random variable `Z` and finite discrete
   target `Y`, $I(Z, Y) \le H(Y)$ (`mutualInfoRV_le_ofReal_shannonEntropyRVReal` and
   `toReal_mutualInfoRV_le_shannonEntropyRVReal`).
2. **Theorem 1 (`theorem1`, `theorem1_with_gaussian_entropy`)**: Under the optimal one-hot linear
   readout condition $I(h(d(Z + Z')), Y) = H(Y)$, the augmented representation $Z' + Z$ carries at
   least as much mutual information about $Y$ as $Z$ alone: $I(Z' + Z, Y) \ge I(Z, Y)$. When
   $Z \sim \mathcal{N}(\mu, \Sigma)$ and $Z' \sim \mathcal{N}(\mu', \Sigma')$ are independent
   non-degenerate Gaussians with $\det(\Sigma') \ge (2\pi e)^{-D}$ and full-rank $W$, $d(z) = Wz$
   is bijective and $h(Z + Z', Z) \ge h(Z)$.
3. **Sequential SIB Augmentation (`sibPartialFeature_mutualInfoRV_succ_le`,
   `sibAggregate_mutualInfoRV_ge`)**: Inductive information gain along partial SIB feature sums
   $w_0 Z + \sum_{j=1}^m w_j Z_j$ and for the full aggregated representation $\hat{Z}$.
4. **Algorithm 1 Three-Stage Training Objectives (`sibStage1BatchObjective`,
   `sibStage2EncoderBatchObjective`, `sibStage2DiscriminatorBatchObjective`,
   `sibStage3WeightBatchObjective`)**: Batch objectives from Algorithm 1 and optimality of
   Stage-3 weight tuning relative to Stage-1 IB.
5. **Non-Vacuity Witness & Appendix A Counterexample (`exists_sib_nonvacuous_witness`,
   `exists_appendixA_counterexample`)**: Concrete 2D Gaussian witness with $H(Y) = \log 2 > 0$
   satisfying all hypotheses of Theorem 1, and a 1D Gaussian witness satisfying all hypotheses of
   Theorem 1 where $I(Z, Y) = 0 \ne I(Z, Y')$, refuting Appendix A's intermediate claim
   (preceding `eq. (15)`) that $I(Z, Y) = I(Z, Y')$.

## Main declarations

- `mutualInfoRV_le_ofReal_shannonEntropyRVReal`, `toReal_mutualInfoRV_le_shannonEntropyRVReal`:
  Shannon entropy upper bound $I(Z, Y) \le H(Y)$ for discrete targets.
- `theorem1_ennreal`, `theorem1`, `theorem1_with_gaussian_entropy`: Theorem 1 of Section 3.3.
- `sibPartialFeature_mutualInfoRV_succ_le`, `sibAggregate_mutualInfoRV_ge`: sequential SIB
  augmentation corollary.
- `sibStage1BatchObjective`, `sibStage2EncoderBatchObjective`,
  `sibStage2DiscriminatorBatchObjective`, `sibStage3WeightBatchObjective`,
  `sibStage3WeightPopulation_at_unit_main`: Algorithm 1 training stages.
- `exists_sib_nonvacuous_witness`, `exists_appendixA_counterexample`: non-vacuity and Appendix A
  counterexample.

## Source correspondence

In `Formatting-Instructions-LaTeX-2025.tex` (`arXiv:2412.08222v2`):
- Section 3.3 (`\label{section:justification}`, Theorem 1 `\label{Theorem}`, `eqs. (12)--(14)`):
  `theorem1_ennreal`, `theorem1`, `theorem1_with_gaussian_entropy`,
  `sibPartialFeature_mutualInfoRV_succ_le`, `sibAggregate_mutualInfoRV_ge`.
- Algorithm 1 (`\label{alg:algorithm}`): `sibStage1BatchObjective`,
  `sibStage2EncoderBatchObjective`, `sibStage2DiscriminatorBatchObjective`,
  `sibStage3WeightBatchObjective`, `sibStage3WeightPopulation_at_unit_main`.
- Appendix A (`\label{appendix}`, `eqs. (15)--(28)` and preceding text):
  `exists_appendixA_counterexample` (refuting the intermediate claim $I(Z, Y) = I(Z, Y')$
  preceding `eq. (15)`, also documented in `README.md#formalization-notes`; valid Gaussian
  differential entropy calculus formalized in `GaussianEntropy.lean`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal RealInnerProductSpace
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2412_08222

section DiscreteShannonBound

/-- For any random variable `Z` and finite discrete target `Y`, the mutual information
$I(Z, Y)$ is bounded above by the Shannon entropy $H(Y)$ in `ℝ≥0∞`. -/
theorem mutualInfoRV_le_ofReal_shannonEntropyRVReal {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [Fintype β] [MeasurableSingletonClass β] [Nonempty β]
    {Z : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) (hY : AEMeasurable Y P) :
    mutualInfoRV Z Y P ≤ ENNReal.ofReal (shannonEntropyRVReal Y P) := by
  rw [mutualInfoRV_comm hZ hY]
  have h1 := mutualInfoRV_le_condMutualInfoRV_of_indepFun hY hZ
    (aemeasurable_const (b := ())) (indepFun_const_right Y ())
  have h2 := condMutualInfoRV_le_ofReal_shannonEntropyRVReal hY hZ
    (aemeasurable_const (b := ()))
  exact h1.trans h2

/-- Real-valued discrete-target Shannon entropy bound:
$I(Z, Y)_{\mathbb{R}} \le H(Y)$ whenever $Y$ takes values in a finite space. -/
theorem toReal_mutualInfoRV_le_shannonEntropyRVReal {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [Fintype β] [MeasurableSingletonClass β] [Nonempty β]
    {Z : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) (hY : AEMeasurable Y P) :
    (mutualInfoRV Z Y P).toReal ≤ shannonEntropyRVReal Y P := by
  have : IsProbabilityMeasure (P.map Y) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hY MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  exact ENNReal.toReal_le_of_le_ofReal (shannonEntropyReal_nonneg (P.map Y))
    (mutualInfoRV_le_ofReal_shannonEntropyRVReal hZ hY)

end DiscreteShannonBound

section Theorem1

/-- **Theorem 1** of `arXiv:2412.08222v2` (`\label{Theorem}`, `eq. (12)`) in `ℝ≥0∞`:
for Euclidean features $Z, Z' : \Omega \to \mathbb{R}^D$, linear decoder $d(z) = Wz$, one-hot
readout $h = \mathrm{oneHotArgmax}$, and discrete target $Y : \Omega \to \mathrm{Fin}\,D$, if
$I(h(d(Z + Z')), Y) = H(Y)$, then $I(Z' + Z, Y) \ge I(Z, Y)$. -/
theorem theorem1_ennreal {Ω : Type*} [MeasurableSpace Ω] {D : ℕ} [NeZero D]
    {Z Z' : Ω → EuclideanSpace ℝ (Fin D)} {Y : Ω → Fin D} {P : Measure Ω}
    [IsProbabilityMeasure P] (hZ : AEMeasurable Z P) (hZ' : AEMeasurable Z' P)
    (hY : AEMeasurable Y P) (W : Matrix (Fin D) (Fin D) ℝ)
    (hopt : mutualInfoRV (fun ω ↦ oneHotArgmax (linearDecoder W (Z ω + Z' ω))) Y P =
      ENNReal.ofReal (shannonEntropyRVReal Y P)) :
    mutualInfoRV Z Y P ≤ mutualInfoRV (fun ω ↦ Z' ω + Z ω) Y P := by
  have hupper : mutualInfoRV Z Y P ≤ ENNReal.ofReal (shannonEntropyRVReal Y P) :=
    mutualInfoRV_le_ofReal_shannonEntropyRVReal hZ hY
  have hg : Measurable fun z : EuclideanSpace ℝ (Fin D) ↦ oneHotArgmax (linearDecoder W z) :=
    measurable_oneHotArgmax.comp (measurable_linearDecoder W)
  have hdpi : mutualInfoRV (fun ω ↦ oneHotArgmax (linearDecoder W (Z ω + Z' ω))) Y P ≤
      mutualInfoRV (fun ω ↦ Z ω + Z' ω) Y P :=
    mutualInfoRV_comp_le (hZ.add hZ') hY hg measurable_id
  have hcomm : (fun ω ↦ Z ω + Z' ω) = (fun ω ↦ Z' ω + Z ω) := by
    ext ω : 1
    exact add_comm (Z ω) (Z' ω)
  rw [hopt, hcomm] at hdpi
  exact hupper.trans hdpi

/-- **Theorem 1** of `arXiv:2412.08222v2` (`\label{Theorem}`, `eq. (12)`) in `ℝ`:
under $I(h(d(Z + Z')), Y) = H(Y)$, the real-valued mutual information satisfies
$I(Z' + Z, Y)_{\mathbb{R}} \ge I(Z, Y)_{\mathbb{R}}$. -/
theorem theorem1 {Ω : Type*} [MeasurableSpace Ω] {D : ℕ} [NeZero D]
    {Z Z' : Ω → EuclideanSpace ℝ (Fin D)} {Y : Ω → Fin D} {P : Measure Ω}
    [IsProbabilityMeasure P] (hZ : AEMeasurable Z P) (hZ' : AEMeasurable Z' P)
    (hY : AEMeasurable Y P) (W : Matrix (Fin D) (Fin D) ℝ)
    (hopt : mutualInfoRV (fun ω ↦ oneHotArgmax (linearDecoder W (Z ω + Z' ω))) Y P =
      ENNReal.ofReal (shannonEntropyRVReal Y P)) :
    (mutualInfoRV Z Y P).toReal ≤ (mutualInfoRV (fun ω ↦ Z' ω + Z ω) Y P).toReal := by
  have hfin : mutualInfoRV (fun ω ↦ Z' ω + Z ω) Y P ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (mutualInfoRV_le_ofReal_shannonEntropyRVReal (hZ'.add hZ) hY)
  exact ENNReal.toReal_mono hfin (theorem1_ennreal hZ hZ' hY W hopt)

/-- Full Gaussian & information-theoretic package of **Theorem 1** (`\label{Theorem}`,
`eqs. (12)--(14)` and `eq. (27)`): when $Z \sim \mathcal{N}(\mu, \Sigma)$ and
$Z' \sim \mathcal{N}(\mu', \Sigma')$ are independent non-degenerate Gaussians on $\mathbb{R}^D$,
$W \in \mathbb{R}^{D \times D}$ is invertible, $I(h(W(Z + Z')), Y) = H(Y)$, and
$\det(\Sigma') \ge (2\pi e)^{-D}$, we simultaneously have:
1. $I(Z' + Z, Y)_{\mathbb{R}} \ge I(Z, Y)_{\mathbb{R}}$;
2. $d(z) = Wz$ is bijective on $\mathbb{R}^D$; and
3. the joint differential entropy satisfies $h(Z + Z', Z) \ge h(Z)$. -/
theorem theorem1_with_gaussian_entropy {Ω : Type*} [MeasurableSpace Ω] {D : ℕ} [NeZero D]
    {Z Z' : Ω → EuclideanSpace ℝ (Fin D)} {Y : Ω → Fin D} {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : AEMeasurable Y P)
    {μ μ' : EuclideanSpace ℝ (Fin D)} {S S' : Matrix (Fin D) (Fin D) ℝ}
    (hS : S.PosDef) (hS' : S'.PosDef)
    (hZ : HasLaw Z (multivariateGaussian μ S) P)
    (hZ' : HasLaw Z' (multivariateGaussian μ' S') P)
    (hind : Z ⟂ᵢ[P] Z')
    {W : Matrix (Fin D) (Fin D) ℝ} (hW : IsUnit W.det)
    (hopt : mutualInfoRV (fun ω ↦ oneHotArgmax (linearDecoder W (Z ω + Z' ω))) Y P =
      ENNReal.ofReal (shannonEntropyRVReal Y P))
    (hdet : (2 * Real.pi * Real.exp 1) ^ (-(D : ℝ)) ≤ S'.det) :
    (mutualInfoRV Z Y P).toReal ≤ (mutualInfoRV (fun ω ↦ Z' ω + Z ω) Y P).toReal ∧
      Function.Bijective (linearDecoder W) ∧
      (relDiffEntropy (volume : Measure (EuclideanSpace ℝ (Fin D))) (P.map Z)).toReal ≤
        (relDiffEntropy (volume : Measure (EuclideanSpace ℝ (Fin D ⊕ Fin D)))
          (P.map fun ω ↦ EuclideanSpace.sumEquivProd.symm (Z ω + Z' ω, Z ω))).toReal := by
  refine ⟨theorem1 hZ.aemeasurable hZ'.aemeasurable hY W hopt, bijective_linearDecoder hW, ?_⟩
  have hjoint := hasLaw_jointSum_of_indepFun_multivariateGaussian hS hS' hZ hZ' hind
  rw [hZ.map_eq, hjoint.map_eq]
  exact (gaussianJointDiffEntropy_ge_iff μ μ' hS hS').2 hdet

/-- **Sequential SIB Augmentation Step** (Section 3.3): viewing
$\hat{Z}_m = w_0 Z + \sum_{j=1}^m w_j Z_j$ as the current feature and $w_{m+1} Z_{m+1}$ as the
auxiliary increment, if $\hat{Z}_{m+1}$ achieves optimal readout $I(h(W\hat{Z}_{m+1}), Y) = H(Y)$,
then $I(\hat{Z}_m, Y) \le I(\hat{Z}_{m+1}, Y)$. -/
theorem sibPartialFeature_mutualInfoRV_succ_le {Ω : Type*} [MeasurableSpace Ω] {D K : ℕ}
    [NeZero D] (w₀ : ℝ) (w : Fin K → ℝ)
    {Z : Ω → EuclideanSpace ℝ (Fin D)} {Zaux : Fin K → Ω → EuclideanSpace ℝ (Fin D)}
    {Y : Ω → Fin D} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) (hZaux : ∀ i, AEMeasurable (Zaux i) P) (hY : AEMeasurable Y P)
    (W : Matrix (Fin D) (Fin D) ℝ) (m : ℕ) (hm : m + 1 ≤ K)
    (hopt : mutualInfoRV
      (fun ω ↦ oneHotArgmax (linearDecoder W (sibPartialFeature w₀ w Z Zaux (m + 1) hm ω))) Y P =
      ENNReal.ofReal (shannonEntropyRVReal Y P)) :
    mutualInfoRV (sibPartialFeature w₀ w Z Zaux m (Nat.le_of_lt hm)) Y P ≤
      mutualInfoRV (sibPartialFeature w₀ w Z Zaux (m + 1) hm) Y P := by
  have hmeas_m : AEMeasurable (sibPartialFeature w₀ w Z Zaux m (Nat.le_of_lt hm)) P := by
    have hdef : sibPartialFeature w₀ w Z Zaux m (Nat.le_of_lt hm) = fun ω ↦
        w₀ • Z ω + ∑ i : Fin m,
          w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt hm)⟩ •
            Zaux ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt hm)⟩ ω := rfl
    rw [hdef]
    fun_prop
  have hmeas_inc : AEMeasurable (fun ω ↦ w ⟨m, hm⟩ • Zaux ⟨m, hm⟩ ω) P :=
    (hZaux ⟨m, hm⟩).const_smul (w ⟨m, hm⟩)
  have hsplit : sibPartialFeature w₀ w Z Zaux (m + 1) hm =
      fun ω ↦ w ⟨m, hm⟩ • Zaux ⟨m, hm⟩ ω +
        sibPartialFeature w₀ w Z Zaux m (Nat.le_of_lt hm) ω := by
    ext ω : 1
    rw [sibPartialFeature_succ, add_comm]
  have hopt' : mutualInfoRV
      (fun ω ↦ oneHotArgmax (linearDecoder W
        (sibPartialFeature w₀ w Z Zaux m (Nat.le_of_lt hm) ω +
          w ⟨m, hm⟩ • Zaux ⟨m, hm⟩ ω))) Y P =
      ENNReal.ofReal (shannonEntropyRVReal Y P) := by
    convert hopt using 5
    exact (sibPartialFeature_succ w₀ w Z Zaux m hm _).symm
  rw [hsplit]
  exact theorem1_ennreal hmeas_m hmeas_inc hY W hopt'

/-- **Full SIB Aggregation Information Gain** (Section 3.3): if the aggregated SIB feature
$\hat{Z} = w_0 Z + \sum_{i=1}^K w_i Z_i$ achieves optimal one-hot linear readout
$I(h(W\hat{Z}), Y) = H(Y)$, then $I(w_0 Z, Y) \le I(\hat{Z}, Y)$. -/
theorem sibAggregate_mutualInfoRV_ge {Ω : Type*} [MeasurableSpace Ω] {D K : ℕ} [NeZero D]
    (w₀ : ℝ) (w : Fin K → ℝ)
    {Z : Ω → EuclideanSpace ℝ (Fin D)} {Zaux : Fin K → Ω → EuclideanSpace ℝ (Fin D)}
    {Y : Ω → Fin D} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) (hZaux : ∀ i, AEMeasurable (Zaux i) P) (hY : AEMeasurable Y P)
    (W : Matrix (Fin D) (Fin D) ℝ)
    (hopt : mutualInfoRV
      (fun ω ↦ oneHotArgmax (linearDecoder W (sibAggregate w₀ w Z Zaux ω))) Y P =
      ENNReal.ofReal (shannonEntropyRVReal Y P)) :
    mutualInfoRV (fun ω ↦ w₀ • Z ω) Y P ≤ mutualInfoRV (sibAggregate w₀ w Z Zaux) Y P := by
  have h0 : (fun ω ↦ w₀ • Z ω) = sibPartialFeature w₀ w Z Zaux 0 (Nat.zero_le K) := by
    ext ω : 1
    simp
  have hK : sibAggregate w₀ w Z Zaux = sibPartialFeature w₀ w Z Zaux K le_rfl := by
    ext ω : 1
    simp
  rw [h0, hK]
  have hmeas0 : AEMeasurable (sibPartialFeature w₀ w Z Zaux 0 (Nat.zero_le K)) P := by
    have hdef : sibPartialFeature w₀ w Z Zaux 0 (Nat.zero_le K) = fun ω ↦ w₀ • Z ω := by
      ext ω : 1
      simp
    rw [hdef]
    fun_prop
  have hmeas_sum : AEMeasurable (fun ω ↦ ∑ i : Fin K, w i • Zaux i ω) P := by
    fun_prop
  have hdecomp : sibPartialFeature w₀ w Z Zaux K le_rfl =
      fun ω ↦ (∑ i : Fin K, w i • Zaux i ω) +
        sibPartialFeature w₀ w Z Zaux 0 (Nat.zero_le K) ω := by
    ext ω : 1
    simp [sibPartialFeature_def, add_comm]
  have hopt' : mutualInfoRV
      (fun ω ↦ oneHotArgmax (linearDecoder W
        (sibPartialFeature w₀ w Z Zaux 0 (Nat.zero_le K) ω +
          ∑ i : Fin K, w i • Zaux i ω))) Y P =
      ENNReal.ofReal (shannonEntropyRVReal Y P) := by
    convert hopt using 3
    simp [sibPartialFeature_def]
  rw [hdecomp]
  exact theorem1_ennreal hmeas0 hmeas_sum hY W hopt'

end Theorem1

section Algorithm1

/-- **Algorithm 1, Stage 1 Batch Objective** (`\label{alg:algorithm}`, line 661):
$\frac{1}{|\mathcal{B}|} \sum_{j \in \mathcal{B}} \bigl(-I_{\mathrm{est}}(E(x_j), y_j) +
\beta I_{\mathrm{est}}(x_j, E(x_j))\bigr)$. -/
def sibStage1BatchObjective {ι α γ : Type*} (B : Finset ι)
    (miZY : γ → α → ℝ) (miXZ : α → γ → ℝ) (E_main : α → γ)
    (x : ι → α) (y : ι → α) (β : ℝ) : ℝ :=
  (B.card : ℝ)⁻¹ * ∑ j ∈ B, (-miZY (E_main (x j)) (y j) + β * miXZ (x j) (E_main (x j)))

/-- **Algorithm 1, Stage 2 Encoder Batch Objective** (`\label{alg:algorithm}`, line 669):
$\frac{1}{|\mathcal{B}|} \sum_{j \in \mathcal{B}} \bigl(-I_{\mathrm{est}}(z_{ij}, y_j) +
\beta I_{\mathrm{est}}(x_j, z_{ij}) - \log d(z_{ij}, z_j + \sum_{l < i} z_{lj})\bigr)$. -/
def sibStage2EncoderBatchObjective {ι α E : Type*} [AddCommMonoid E]
    {K : ℕ} (B : Finset ι) (miZY : E → α → ℝ) (miXZ : α → E → ℝ)
    (disc : E × E → ℝ) (E_main : α → E) (E_aux : Fin K → α → E)
    (i : Fin K) (x : ι → α) (y : ι → α) (β : ℝ) : ℝ :=
  (B.card : ℝ)⁻¹ * ∑ j ∈ B,
    (-miZY (E_aux i (x j)) (y j) + β * miXZ (x j) (E_aux i (x j)) -
      Real.log (disc (E_aux i (x j),
        E_main (x j) + ∑ l : Fin i.1, E_aux ⟨l.1, lt_trans l.2 i.2⟩ (x j))))

/-- **Algorithm 1, Stage 2 Discriminator Batch Objective** (`\label{alg:algorithm}`, line 671):
$\frac{1}{|\mathcal{B}|} \sum_{j \in \mathcal{B}} \bigl(
-\log(1 - d(z_{ij}, z_j + \sum_{l < i} z_{lj})) -
\log d(z_{i\pi(j)}, z_{\pi(j)} + \sum_{l < i} z_{l\pi(j)})\bigr)$
for a batch permutation $\pi : \mathrm{Perm}(\iota)$. -/
def sibStage2DiscriminatorBatchObjective {ι α E : Type*} [AddCommMonoid E]
    {K : ℕ} (B : Finset ι) (disc : E × E → ℝ)
    (E_main : α → E) (E_aux : Fin K → α → E)
    (i : Fin K) (x : ι → α) (perm : Equiv.Perm ι) : ℝ :=
  (B.card : ℝ)⁻¹ * ∑ j ∈ B,
    (-Real.log (1 - disc (E_aux i (x j),
        E_main (x j) + ∑ l : Fin i.1, E_aux ⟨l.1, lt_trans l.2 i.2⟩ (x j))) -
      Real.log (disc (E_aux i (x (perm j)),
        E_main (x (perm j)) + ∑ l : Fin i.1, E_aux ⟨l.1, lt_trans l.2 i.2⟩ (x (perm j)))))

/-- **Algorithm 1, Stage 3 Weights Batch Objective** (`\label{alg:algorithm}`, line 678):
$\frac{1}{|\mathcal{B}|} \sum_{j \in \mathcal{B}} \bigl(-I_{\mathrm{est}}(\hat{z}_j, y_j) +
\beta I_{\mathrm{est}}(x_j, \hat{z}_j)\bigr)$. -/
def sibStage3WeightBatchObjective {ι α E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : ℕ} (B : Finset ι) (miZY : E → α → ℝ) (miXZ : α → E → ℝ)
    (E_main : α → E) (E_aux : Fin K → α → E)
    (w₀ : ℝ) (w : Fin K → ℝ) (x : ι → α) (y : ι → α) (β : ℝ) : ℝ :=
  (B.card : ℝ)⁻¹ * ∑ j ∈ B,
    (-miZY (w₀ • E_main (x j) + ∑ i : Fin K, w i • E_aux i (x j)) (y j) +
      β * miXZ (x j) (w₀ • E_main (x j) + ∑ i : Fin K, w i • E_aux i (x j)))

/-- At the initialization $(w_0, w) = (1, 0)$, the Stage-3 population IB Lagrangian equals the
Stage-1 IB Lagrangian of the primary encoder `E_main`. -/
theorem sibStage3WeightPopulation_at_unit_main {Ω α β E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] {K : ℕ} (E_main : α → E) (E_aux : Fin K → α → E)
    (X : Ω → α) (Y : Ω → β) (P : Measure Ω) (β_param : ℝ) :
    ibLagrangian X Y (sibEncoderFeature E_main E_aux 1 0 X) P β_param =
      ibLagrangian X Y (E_main ∘ X) P β_param := by
  have heq : sibEncoderFeature E_main E_aux 1 0 X = E_main ∘ X := by
    ext ω
    simp
  rw [heq]

end Algorithm1

section NonVacuityAndCounterexample

private lemma mutualInfoRV_self_eq_ofReal_shannonEntropyRVReal {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α]
    {Y : Ω → α} {P : Measure Ω} [IsProbabilityMeasure P] (hY : AEMeasurable Y P) :
    mutualInfoRV Y Y P = ENNReal.ofReal (shannonEntropyRVReal Y P) := by
  have hreal : (mutualInfoRV Y Y P).toReal = shannonEntropyRVReal Y P := by
    rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hY hY]
    have hzero : condEntropyRVReal (id ∘ Y) Y P = 0 :=
      condEntropyRVReal_comp_self measurable_id hY
    change shannonEntropyRVReal Y P - condEntropyRVReal (id ∘ Y) Y P = shannonEntropyRVReal Y P
    rw [hzero, sub_zero]
  rw [← hreal, ENNReal.ofReal_toReal (mutualInfoRV_ne_top_of_fintype Y Y P)]

private def swapFin2Equiv : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun u := WithLp.toLp 2 (fun i : Fin 2 ↦ u (Equiv.swap 0 1 i))
  map_add' u v := by
    ext i
    rfl
  map_smul' c u := by
    ext i
    rfl
  invFun u := WithLp.toLp 2 (fun i : Fin 2 ↦ u (Equiv.swap 0 1 i))
  left_inv u := by
    ext i
    simp
  right_inv u := by
    ext i
    simp
  norm_map' u := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [add_comm]

private lemma map_swapFin2Equiv_multivariateGaussian :
    (multivariateGaussian 0 ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (1 : Matrix (Fin 2) (Fin 2) ℝ))).map swapFin2Equiv =
      multivariateGaussian 0 ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  have hpsd : ((1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    Matrix.PosDef.one.posSemidef.add Matrix.PosDef.one.posSemidef
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply, integral_map swapFin2Equiv.continuous.measurable.aemeasurable (by fun_prop)]
  have hadj : ∀ x : EuclideanSpace ℝ (Fin 2),
      ⟪swapFin2Equiv x, t⟫ = ⟪x, swapFin2Equiv t⟫ := by
    intro x
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, swapFin2Equiv, LinearIsometryEquiv.coe_mk,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  simp_rw [hadj]
  rw [← charFun_apply, charFun_multivariateGaussian hpsd, charFun_multivariateGaussian hpsd]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  congr 1
  simp only [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct, Pi.add_apply, Fin.sum_univ_two,
    swapFin2Equiv, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, WithLp.ofLp_toLp, Equiv.swap_apply_left, Equiv.swap_apply_right]
  push_cast
  ring

/-- **Non-Vacuity Witness** ($D = 2$): there exists an explicit probability space $(\Omega, P)$
with independent non-degenerate Gaussian features $Z, Z' \sim \mathcal{N}(0, I_2)$, invertible
decoder $W = I_2$, and discrete target $Y : \Omega \to \mathrm{Fin}\,2$ with non-trivial entropy
$H(Y) = \log 2 > 0$ satisfying every hypothesis of Theorem 1 (`eqs. (13)--(14)`) and its
conclusion $I(Z' + Z, Y) \ge I(Z, Y)$. -/
theorem exists_sib_nonvacuous_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z Z' : Ω → EuclideanSpace ℝ (Fin 2)) (Y : Ω → Fin 2)
      (W : Matrix (Fin 2) (Fin 2) ℝ),
      (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
      HasLaw Z (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) P ∧
      HasLaw Z' (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) P ∧
      Z ⟂ᵢ[P] Z' ∧
      IsUnit W.det ∧
      mutualInfoRV (fun ω ↦ oneHotArgmax (linearDecoder W (Z ω + Z' ω))) Y P =
        ENNReal.ofReal (shannonEntropyRVReal Y P) ∧
      (2 * Real.pi * Real.exp 1) ^ (-(2 : ℝ)) ≤ (1 : Matrix (Fin 2) (Fin 2) ℝ).det ∧
      shannonEntropyRVReal Y P = Real.log 2 ∧
      0 < shannonEntropyRVReal Y P ∧
      (mutualInfoRV Z Y P).toReal ≤ (mutualInfoRV (fun ω ↦ Z' ω + Z ω) Y P).toReal := by
  let μ₀ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let Ω := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)
  let P : Measure Ω := μ₀.prod μ₀
  let Z : Ω → EuclideanSpace ℝ (Fin 2) := Prod.fst
  let Z' : Ω → EuclideanSpace ℝ (Fin 2) := Prod.snd
  let W : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Y : Ω → Fin 2 := fun ω ↦ oneHotArgmax (linearDecoder W (Z ω + Z' ω))
  have hS : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hZ : HasLaw Z μ₀ P := ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
  have hZ' : HasLaw Z' μ₀ P := ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩
  have hind : Z ⟂ᵢ[P] Z' :=
    show (fun ω : Ω ↦ ω.1) ⟂ᵢ[μ₀.prod μ₀] (fun ω : Ω ↦ ω.2) from
      indepFun_prod measurable_id measurable_id
  have hW : IsUnit W.det := by simp [W]
  have hlin : ∀ z : EuclideanSpace ℝ (Fin 2), linearDecoder W z = z := by
    intro z
    apply WithLp.ofLp_injective 2
    simp [W, linearDecoder_def]
  have hY_eq : Y = fun ω ↦ oneHotArgmax (Z ω + Z' ω) := by
    ext ω
    simp [Y, hlin]
  have hY_meas : Measurable Y :=
    measurable_oneHotArgmax.comp
      ((measurable_linearDecoder W).comp (measurable_fst.add measurable_snd))
  have hopt : mutualInfoRV (fun ω ↦ oneHotArgmax (linearDecoder W (Z ω + Z' ω))) Y P =
      ENNReal.ofReal (shannonEntropyRVReal Y P) :=
    mutualInfoRV_self_eq_ofReal_shannonEntropyRVReal hY_meas.aemeasurable
  have hdet : (2 * Real.pi * Real.exp 1) ^ (-(2 : ℝ)) ≤ (1 : Matrix (Fin 2) (Fin 2) ℝ).det := by
    simp only [Matrix.det_one]
    have hbase : 1 ≤ 2 * Real.pi * Real.exp 1 := by
      have hpi : 2 ≤ Real.pi := Real.two_le_pi
      have hexp : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      nlinarith
    exact Real.rpow_le_one_of_one_le_of_nonpos hbase (by norm_num)
  have hsum_law : P.map (fun ω ↦ Z ω + Z' ω) =
      multivariateGaussian 0 ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    have hl := hasLaw_add_of_indepFun_multivariateGaussian hS.posSemidef hS.posSemidef hZ hZ' hind
    simpa using hl.map_eq
  have hdiag_zero : (multivariateGaussian 0 ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (1 : Matrix (Fin 2) (Fin 2) ℝ))) {u : EuclideanSpace ℝ (Fin 2) | u 0 = u 1} = 0 := by
    have hS2 : ((1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
      hS.add hS
    have hac : multivariateGaussian 0 ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≪ (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
      rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS2 0]
      exact withDensity_absolutelyContinuous _ _
    refine hac ?_
    let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
      (EuclideanSpace.proj 0).toLinearMap - (EuclideanSpace.proj 1).toLinearMap
    have hker_ne : LinearMap.ker f ≠ ⊤ := by
      intro htop
      have hmem : WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ) ∈ LinearMap.ker f := by
        rw [htop]
        trivial
      rw [LinearMap.mem_ker] at hmem
      simp [f] at hmem
    have hvol := Measure.addHaar_submodule (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (LinearMap.ker f) hker_ne
    have hset : {u : EuclideanSpace ℝ (Fin 2) | u 0 = u 1} = (LinearMap.ker f : Set _) := by
      ext u
      simp [f, sub_eq_zero]
    rwa [hset]
  have hsum_meas : Measurable fun ω : Ω ↦ Z ω + Z' ω := measurable_fst.add measurable_snd
  have hcoord_meas : ∀ i : Fin 2, Measurable fun u : EuclideanSpace ℝ (Fin 2) ↦ u i :=
    fun i ↦ by fun_prop
  have hprob_eq : (P.map Y).real {0} = (P.map Y).real {1} := by
    have h0 : P.map Y {0} = (P.map (fun ω ↦ Z ω + Z' ω))
        {u : EuclideanSpace ℝ (Fin 2) | u 1 ≤ u 0} := by
      rw [Measure.map_apply hY_meas (measurableSet_singleton 0),
        Measure.map_apply hsum_meas (measurableSet_le (hcoord_meas 1) (hcoord_meas 0))]
      congr 1
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hY_eq, oneHotArgmax_eq_iff,
        Set.mem_ofPred_eq]
      constructor
      · intro h
        exact h.1 1
      · intro hle
        refine ⟨fun i ↦ ?_, fun j hj ↦ (Fin.not_lt_zero j hj).elim⟩
        fin_cases i
        · exact le_rfl
        · exact hle
    have h1 : P.map Y {1} = (P.map (fun ω ↦ Z ω + Z' ω))
        {u : EuclideanSpace ℝ (Fin 2) | u 0 < u 1} := by
      rw [Measure.map_apply hY_meas (measurableSet_singleton 1),
        Measure.map_apply hsum_meas (measurableSet_lt (hcoord_meas 0) (hcoord_meas 1))]
      congr 1
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hY_eq, oneHotArgmax_eq_iff,
        Set.mem_ofPred_eq]
      constructor
      · intro h
        exact h.2 0 (by decide)
      · intro hlt
        refine ⟨fun i ↦ ?_, fun j hj ↦ ?_⟩
        · fin_cases i
          · exact hlt.le
          · exact le_rfl
        · fin_cases j
          · exact hlt
          · exact (lt_irrefl _ hj).elim
    have hswap_meas : (multivariateGaussian 0 ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (1 : Matrix (Fin 2) (Fin 2) ℝ))) {u : EuclideanSpace ℝ (Fin 2) | u 1 ≤ u 0} =
        (multivariateGaussian 0 ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (1 : Matrix (Fin 2) (Fin 2) ℝ))) {u : EuclideanSpace ℝ (Fin 2) | u 0 ≤ u 1} := by
      conv_lhs => rw [← map_swapFin2Equiv_multivariateGaussian]
      rw [Measure.map_apply swapFin2Equiv.continuous.measurable
        (measurableSet_le (hcoord_meas 1) (hcoord_meas 0))]
      congr 1
    have hle_eq_lt : (multivariateGaussian 0 ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (1 : Matrix (Fin 2) (Fin 2) ℝ))) {u : EuclideanSpace ℝ (Fin 2) | u 0 ≤ u 1} =
        (multivariateGaussian 0 ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (1 : Matrix (Fin 2) (Fin 2) ℝ))) {u : EuclideanSpace ℝ (Fin 2) | u 0 < u 1} := by
      have hunion : {u : EuclideanSpace ℝ (Fin 2) | u 0 ≤ u 1} =
          {u : EuclideanSpace ℝ (Fin 2) | u 0 < u 1} ∪
            {u : EuclideanSpace ℝ (Fin 2) | u 0 = u 1} := by
        ext u
        simp only [Set.mem_ofPred_eq, Set.mem_union, le_iff_lt_or_eq]
      have hdisj : Disjoint {u : EuclideanSpace ℝ (Fin 2) | u 0 < u 1}
          {u : EuclideanSpace ℝ (Fin 2) | u 0 = u 1} :=
        Set.disjoint_left.2 fun u hlt heq ↦ (ne_of_lt hlt) heq
      rw [hunion, measure_union hdisj
        (measurableSet_eq_fun (hcoord_meas 0) (hcoord_meas 1)), hdiag_zero, add_zero]
    simp only [Measure.real, h0, h1, hsum_law, hswap_meas, hle_eq_lt]
  have hsum_one : (P.map Y).real {0} + (P.map Y).real {1} = 1 := by
    have : IsProbabilityMeasure (P.map Y) :=
      ⟨by rw [Measure.map_apply hY_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have huniv : (Set.univ : Set (Fin 2)) = {0} ∪ {1} := by
      ext x
      fin_cases x <;> simp
    have htot := probReal_univ (μ := P.map Y)
    rw [huniv, measureReal_union (by simp) (measurableSet_singleton 1)] at htot
    exact htot
  have hp0 : (P.map Y).real {0} = 2⁻¹ := by linarith
  have hp1 : (P.map Y).real {1} = 2⁻¹ := by linarith
  have hent : shannonEntropyRVReal Y P = Real.log 2 := by
    rw [shannonEntropyRVReal_def, shannonEntropyReal_def, Fin.sum_univ_two]
    simp only [hp0, hp1, Real.negMulLog, Real.log_inv]
    ring
  refine ⟨Ω, inferInstance, P, inferInstance, Z, Z', Y, W, hS, hZ, hZ', hind, hW, hopt, hdet,
    hent, hent ▸ Real.log_pos (by norm_num),
    theorem1 hZ.aemeasurable hZ'.aemeasurable hY_meas.aemeasurable W hopt⟩

/-- **Formal Counterexample to Appendix A (`\label{appendix}`, intermediate claim preceding `eq.
(15)`)**:
on $D = 1$ with independent $Z, Z' \sim \mathcal{N}(0, I_1)$, full-rank $W = I_1$, and
$Y = \mathrm{oneHotArgmax}(W(Z + Z')) \in \mathrm{Fin}\,1$, all hypotheses of Theorem 1 hold, yet
$I(Z, Y) = 0$ whereas $I(Z, Y') \ne 0$ for $Y' = W(Z + Z')$. -/
theorem exists_appendixA_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z Z' : Ω → EuclideanSpace ℝ (Fin 1)) (Y : Ω → Fin 1)
      (W : Matrix (Fin 1) (Fin 1) ℝ),
      (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧
      HasLaw Z (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) P ∧
      HasLaw Z' (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) P ∧
      Z ⟂ᵢ[P] Z' ∧
      IsUnit W.det ∧
      mutualInfoRV (fun ω ↦ oneHotArgmax (linearDecoder W (Z ω + Z' ω))) Y P =
        ENNReal.ofReal (shannonEntropyRVReal Y P) ∧
      (2 * Real.pi * Real.exp 1) ^ (-(1 : ℝ)) ≤ (1 : Matrix (Fin 1) (Fin 1) ℝ).det ∧
      mutualInfoRV Z Y P = 0 ∧
      mutualInfoRV Z (fun ω ↦ linearDecoder W (Z ω + Z' ω)) P ≠ 0 := by
  let μ₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let Ω := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
  let P : Measure Ω := μ₀.prod μ₀
  let Z : Ω → EuclideanSpace ℝ (Fin 1) := Prod.fst
  let Z' : Ω → EuclideanSpace ℝ (Fin 1) := Prod.snd
  let W : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Y : Ω → Fin 1 := fun ω ↦ oneHotArgmax (linearDecoder W (Z ω + Z' ω))
  have hS : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hZ : HasLaw Z μ₀ P := ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
  have hZ' : HasLaw Z' μ₀ P := ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩
  have hind : Z ⟂ᵢ[P] Z' :=
    show (fun ω : Ω ↦ ω.1) ⟂ᵢ[μ₀.prod μ₀] (fun ω : Ω ↦ ω.2) from
      indepFun_prod measurable_id measurable_id
  have hW : IsUnit W.det := by simp [W]
  have hlin : ∀ z : EuclideanSpace ℝ (Fin 1), linearDecoder W z = z := by
    intro z
    apply WithLp.ofLp_injective 2
    simp [W, linearDecoder_def]
  have hY_const : Y = fun _ ↦ 0 := by
    ext ω : 1
    exact Subsingleton.elim (Y ω) 0
  have hY_meas : Measurable Y := by
    rw [hY_const]
    exact measurable_const
  have hopt : mutualInfoRV (fun ω ↦ oneHotArgmax (linearDecoder W (Z ω + Z' ω))) Y P =
      ENNReal.ofReal (shannonEntropyRVReal Y P) :=
    mutualInfoRV_self_eq_ofReal_shannonEntropyRVReal hY_meas.aemeasurable
  have hdet : (2 * Real.pi * Real.exp 1) ^ (-(1 : ℝ)) ≤ (1 : Matrix (Fin 1) (Fin 1) ℝ).det := by
    simp only [Matrix.det_one]
    have hbase : 1 ≤ 2 * Real.pi * Real.exp 1 := by
      have hpi : 2 ≤ Real.pi := Real.two_le_pi
      have hexp : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      nlinarith
    exact Real.rpow_le_one_of_one_le_of_nonpos hbase (by norm_num)
  have hmi_ZY : mutualInfoRV Z Y P = 0 := by
    rw [hY_const]
    exact (mutualInfoRV_eq_zero_iff_indepFun hZ.aemeasurable aemeasurable_const).2
      (indepFun_const_right Z (0 : Fin 1))
  have hmi_ZY' : mutualInfoRV Z (fun ω ↦ linearDecoder W (Z ω + Z' ω)) P ≠ 0 := by
    simp_rw [hlin]
    intro hzero
    have hind_sum : Z ⟂ᵢ[P] (fun ω ↦ Z ω + Z' ω) :=
      (mutualInfoRV_eq_zero_iff_indepFun hZ.aemeasurable (hZ.aemeasurable.add hZ'.aemeasurable)).1
        hzero
    have hproj_meas : Measurable fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0 := by fun_prop
    have hind_coord : (fun ω ↦ Z ω 0) ⟂ᵢ[P] (fun ω ↦ (Z ω + Z' ω) 0) :=
      hind_sum.comp hproj_meas hproj_meas
    have hid₀ := IsGaussian.memLp_two_id (μ := μ₀)
    have hcoord₀ : MemLp (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) 2 μ₀ :=
      hid₀.norm.mono' (by fun_prop)
        (Filter.Eventually.of_forall fun u ↦ PiLp.norm_apply_le u 0)
    have hZ0_mem : MemLp (fun ω ↦ Z ω 0) 2 P :=
      hcoord₀.comp_measurePreserving MeasureTheory.measurePreserving_fst
    have hZ'0_mem : MemLp (fun ω ↦ Z' ω 0) 2 P :=
      hcoord₀.comp_measurePreserving MeasureTheory.measurePreserving_snd
    have hcov_zero : cov[fun ω ↦ Z ω 0, fun ω ↦ (Z ω + Z' ω) 0; P] = 0 :=
      hind_coord.covariance_eq_zero hZ0_mem (hZ0_mem.add hZ'0_mem)
    have hcov_split : cov[fun ω ↦ Z ω 0, fun ω ↦ (Z ω + Z' ω) 0; P] =
        cov[fun ω ↦ Z ω 0, fun ω ↦ Z ω 0; P] + cov[fun ω ↦ Z ω 0, fun ω ↦ Z' ω 0; P] :=
      covariance_add_right hZ0_mem hZ0_mem hZ'0_mem
    have hcov_ZZ' : cov[fun ω ↦ Z ω 0, fun ω ↦ Z' ω 0; P] = 0 :=
      (hind.comp hproj_meas hproj_meas).covariance_eq_zero hZ0_mem hZ'0_mem
    have hcov_ZZ : cov[fun ω ↦ Z ω 0, fun ω ↦ Z ω 0; P] = 1 := by
      rw [hZ.covariance_fun_comp hproj_meas.aemeasurable hproj_meas.aemeasurable,
        covariance_eval_multivariateGaussian hS.posSemidef (μ := 0) 0 0]
      simp
    linarith
  exact ⟨Ω, inferInstance, P, inferInstance, Z, Z', Y, W, hS, hZ, hZ', hind, hW, hopt, hdet,
    hmi_ZY, hmi_ZY'⟩

end NonVacuityAndCounterexample

end Papers.arxiv_2412_08222
