module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Obermüller, Jannis Clausius, Marvin
   Geiselhart, Stephan ten Brink, "Bounds for Joint Detection and Decoding on the Binary-Input
   AWGN Channel", arXiv:2409.01119 (v1), https://arxiv.org/abs/2409.01119v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2409_01119.Defs

/-!
# Gaussian Correlation Laws, Optimal JDD / Neyman–Pearson Tests, and Blocklength Converse Bounds

This module formalizes the Gaussian correlation laws of Section II.B (Equation (6)), the
Neyman–Pearson likelihood-ratio optimality theorem of Section II.A (Equation (1)), the
Weinberger–Merhav optimal JDD rule of Section II.B (Equation (4)), the blocklength converse bound
of Section III.A (Theorem 1, Equations (8)–(9)), and the SNR converse corollary of Section IV.A
from Simon Obermüller, Jannis Clausius, Marvin Geiselhart (Rübenacke), and Stephan ten Brink,
*Bounds for Joint Detection and Decoding on the Binary-Input AWGN Channel* (`arXiv:2409.01119v1`):

1. **Gaussian distribution of BPSK correlation over the BI-AWGN channel**:
   finite sums of independent real Gaussian random variables, mutual independence and Gaussian
   marginals of coordinate projections under `awgnLaw`, and the exact Gaussian distribution
   $\mathbf{x}^\mathrm{T}\mathbf{y} \sim \mathcal{N}(\mathbf{x}^\mathrm{T}\boldsymbol{\mu}, n v)$
   for any BPSK vector $\mathbf{x} \in \{-1, +1\}^n$, specializing to $\mathcal{N}(0, n\sigma^2)$
   under an idle slot ($m = \O$) and $\mathcal{N}(n, n\sigma^2)$ under an active matched codeword
   ($\hat{m} = m \in \mathcal{M}$) (Equation (6)), together with exact
   $Q$-function tail formulas for both linear correlation and the single-codeword likelihood ratio
   `codewordLR`.
2. **Neyman–Pearson optimality and Weinberger–Merhav optimal JDD**:
   measure-with-density integral representation of `awgnLaw`, Neyman–Pearson optimality for both
   single-codeword genie-aided detection (Equation (9)) and uniform codebook-averaged detection
   (Equation (1)) including direct `JDDDecisionRule` form, and Lagrangian /
   Pareto optimality of the Weinberger–Merhav optimal JDD rule (Equation (4)).
3. **Converse bounds on the required blocklength and SNR (Theorem 1)**:
   the unconditional unsquared linear converse
   $Q^{-1}(\epsilon_{\mathrm{FA}}) - Q^{-1}(1 - \epsilon_{\mathrm{MD}}) \le \sqrt{n / \sigma^2}$,
   the squared blocklength converse
   $n \ge \sigma^2 (Q^{-1}(\epsilon_{\mathrm{FA}}) - Q^{-1}(1 - \epsilon_{\mathrm{MD}}))^2$
   (Equation (8)) in the non-degenerate regime
   $\epsilon_{\mathrm{FA}} + \epsilon_{\mathrm{MD}} \le 1$, an explicit counterexample on a genuine
   length-$1$ BPSK codebook demonstrating that squaring fails when
   $\epsilon_{\mathrm{FA}} + \epsilon_{\mathrm{MD}} > 1$, and the rearranged minimum-SNR converse
   $E_{\mathrm{S}} / N_0 \ge (Q^{-1}(\epsilon_{\mathrm{FA}}) - Q^{-1}(1 - \epsilon_{\mathrm{MD}}))^2
   / (2n)$.

## Main declarations

- `Papers.arxiv_2409_01119.hasLaw_sum_gaussianReal_of_iIndepFun`
- `Papers.arxiv_2409_01119.hasLaw_dotProduct_awgnLaw`,
  `Papers.arxiv_2409_01119.hasLaw_dotProduct_awgnLaw_idleInput`,
  `Papers.arxiv_2409_01119.hasLaw_dotProduct_awgnLaw_self`
- `Papers.arxiv_2409_01119.neymanPearson_codewordLR_ge`,
  `Papers.arxiv_2409_01119.neymanPearson_codewordLR_gt`,
  `Papers.arxiv_2409_01119.neymanPearson_codebookLR_ge`,
  `Papers.arxiv_2409_01119.neymanPearson_codebookLR_jddDecisionRule`
- `Papers.arxiv_2409_01119.optimalJDDDecisionRule`,
  `Papers.arxiv_2409_01119.optimalJDD_lagrangian_le`,
  `Papers.arxiv_2409_01119.optimalJDD_pareto`
- `Papers.arxiv_2409_01119.converse_sqrt_blocklength`,
  `Papers.arxiv_2409_01119.thm_converse_blocklength`,
  `Papers.arxiv_2409_01119.not_converse_blocklength_of_one_lt_add`,
  `Papers.arxiv_2409_01119.converse_snrLinear`

## Source correspondence

- Section II.A, Neyman–Pearson likelihood-ratio test (`main.tex`,
  lines 161–173, Equation (1) `\label{eq:np_l_test}`):
  `neymanPearson_codewordLR_ge`, `neymanPearson_codewordLR_gt`, `neymanPearson_codebookLR_ge`,
  `neymanPearson_codebookLR_jddDecisionRule`.
- Section II.B, Weinberger–Merhav optimal JDD rule (`main.tex`, lines 191–199, Equation (4)
  `\label{eq:optimal_det_dec}`):
  `optimalJDDDecisionRule`, `optimalJDD_lagrangian_le`, `optimalJDD_pareto`.
- Section II.B, Gaussian correlation distribution (`main.tex`, lines 220–233, Equation (6)
  `\label{eq:dad_lrt_normal}`):
  `hasLaw_sum_gaussianReal_of_iIndepFun`, `hasLaw_dotProduct_awgnLaw`,
  `hasLaw_dotProduct_awgnLaw_idleInput`, `hasLaw_dotProduct_awgnLaw_self`,
  `measureReal_dotProduct_gt_idleInput`, `measureReal_dotProduct_ge_idleInput`,
  `measureReal_dotProduct_le_self`, `measureReal_dotProduct_lt_self`.
- Section III.A, Theorem 1 (`main.tex`, lines 295–338,
  Equation (8) `\label{eq:general_converse_blocklength}`, Equation (9)
  `\label{eq:conv_bound_llr_test}`):
  `measureReal_codewordLR_gt_idleInput`, `measureReal_codewordLR_le_self`,
  `converse_sqrt_blocklength_of_corr_test`, `converse_blocklength_of_corr_test`,
  `converse_sqrt_blocklength`, `thm_converse_blocklength`,
  `not_converse_blocklength_of_one_lt_add`.
- Section IV.A, SNR converse threshold (`main.tex`, lines 550–553):
  `converse_snrLinear_of_corr_test`, `converse_snrLinear`.

## Formalization Notes

In Section III.A, Theorem 1 (`\label{thm:converse_blocklength}`, Equation (8)
`\label{eq:general_converse_blocklength}`), the proof derives the linear inequality
$\sqrt{n / \sigma^2} \ge Q^{-1}(\epsilon_{\mathrm{FA}}) - Q^{-1}(1 - \epsilon_{\mathrm{MD}})$
and squares both sides to obtain
$n \ge \sigma^2 (Q^{-1}(\epsilon_{\mathrm{FA}}) - Q^{-1}(1 - \epsilon_{\mathrm{MD}}))^2$.
Squaring preserves the inequality whenever the right-hand side is nonnegative, i.e., in the
non-degenerate regime $\epsilon_{\mathrm{FA}} + \epsilon_{\mathrm{MD}} \le 1$
(`thm_converse_blocklength`). When $\epsilon_{\mathrm{FA}} + \epsilon_{\mathrm{MD}} > 1$, the
right-hand side is negative and squaring can reverse the inequality; this is demonstrated by
`not_converse_blocklength_of_one_lt_add` on a genuine length-$1$ BPSK codebook. See
`README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal Topology Matrix

namespace Papers.arxiv_2409_01119

/-! ### 1. Gaussian distribution of BPSK correlation under `awgnLaw` -/

/-- Auxiliary finite-sum stability of independent real Gaussian random variables when every indexed
random variable has a Gaussian law. -/
private theorem hasLaw_sum_gaussianReal_of_iIndepFun_all {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {m : ι → ℝ} {v : ι → ℝ≥0}
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (gaussianReal (m i) (v i)) P)
    (s : Finset ι) :
    HasLaw (fun ω ↦ ∑ i ∈ s, X i ω) (gaussianReal (∑ i ∈ s, m i) (∑ i ∈ s, v i)) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, gaussianReal_zero_var]
    exact ⟨aemeasurable_const, Measure.map_const P (0 : ℝ) |>.trans (by simp)⟩
  | insert a t ha ih =>
    have hmeas : ∀ i, AEMeasurable (X i) P := fun i ↦ (hX i).aemeasurable
    have hind : IndepFun (X a) (∑ i ∈ t, X i) P :=
      (hindep.indepFun_finsetSum_of_notMem₀ hmeas ha).symm
    have hsum_fn : (fun ω ↦ ∑ i ∈ insert a t, X i ω) = X a + ∑ i ∈ t, X i := by
      ext ω
      simp [Finset.sum_insert ha]
    have ih' : HasLaw (∑ i ∈ t, X i) (gaussianReal (∑ i ∈ t, m i) (∑ i ∈ t, v i)) P := by
      convert ih using 1
      ext ω
      simp
    rw [hsum_fn, Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨(hX a).aemeasurable.add ih'.aemeasurable,
      gaussianReal_add_gaussianReal_of_indepFun hind (hX a) ih'⟩

/-- The finite sum $\sum_{i \in s} X_i$ of mutually independent real Gaussian random variables
$X_i \sim \mathcal{N}(m_i, v_i)$ has Gaussian distribution
$\mathcal{N}(\sum_{i \in s} m_i, \sum_{i \in s} v_i)$. -/
theorem hasLaw_sum_gaussianReal_of_iIndepFun {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {m : ι → ℝ} {v : ι → ℝ≥0}
    (hindep : iIndepFun X P) (s : Finset ι)
    (hX : ∀ i ∈ s, HasLaw (X i) (gaussianReal (m i) (v i)) P) :
    HasLaw (fun ω ↦ ∑ i ∈ s, X i ω) (gaussianReal (∑ i ∈ s, m i) (∑ i ∈ s, v i)) P := by
  have hindep_sub : iIndepFun (fun i : s ↦ X i.1) P :=
    hindep.precomp Subtype.val_injective
  have hX_sub : ∀ i : s, HasLaw (X i.1) (gaussianReal (m i.1) (v i.1)) P :=
    fun i ↦ hX i.1 i.2
  have hlaw := hasLaw_sum_gaussianReal_of_iIndepFun_all hindep_sub hX_sub Finset.univ
  convert hlaw using 1
  · ext ω
    exact (s.sum_attach fun i ↦ X i ω).symm
  · congr 1
    · exact (s.sum_attach m).symm
    · exact (s.sum_attach v).symm

/-- Pushforward measure form of `hasLaw_sum_gaussianReal_of_iIndepFun`. -/
theorem map_sum_gaussianReal_of_iIndepFun {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {m : ι → ℝ} {v : ι → ℝ≥0}
    (hindep : iIndepFun X P) (s : Finset ι)
    (hX : ∀ i ∈ s, HasLaw (X i) (gaussianReal (m i) (v i)) P) :
    P.map (fun ω ↦ ∑ i ∈ s, X i ω) = gaussianReal (∑ i ∈ s, m i) (∑ i ∈ s, v i) :=
  (hasLaw_sum_gaussianReal_of_iIndepFun hindep s hX).map_eq

/-- Under the $n$-dimensional AWGN output law `awgnLaw μ v`, the coordinate projections
$y \mapsto y_i$ are mutually independent. -/
theorem iIndepFun_eval_awgnLaw {n : ℕ} (μ : Fin n → ℝ) (v : ℝ≥0) :
    iIndepFun (fun (i : Fin n) (y : Fin n → ℝ) ↦ y i) (awgnLaw μ v) := by
  rw [awgnLaw_eq_pi]
  simpa using
    iIndepFun_pi (μ := fun i : Fin n ↦ gaussianReal (μ i) v)
      (X := fun _ (t : ℝ) ↦ t) (fun _ ↦ aemeasurable_id)

/-- Under `awgnLaw μ v`, the $i$-th coordinate projection $y \mapsto y_i$ has Gaussian distribution
$\mathcal{N}(\mu_i, v)$. -/
theorem hasLaw_eval_awgnLaw {n : ℕ} (μ : Fin n → ℝ) (v : ℝ≥0) (i : Fin n) :
    HasLaw (fun y : Fin n → ℝ ↦ y i) (gaussianReal (μ i) v) (awgnLaw μ v) :=
  ⟨(measurable_pi_apply i).aemeasurable, by
    rw [awgnLaw_eq_pi]
    exact (measurePreserving_eval (fun j : Fin n ↦ gaussianReal (μ j) v) i).map_eq⟩

/-- Under `awgnLaw μ v`, the weighted coordinate projections $y \mapsto x_i y_i$ are mutually
independent for any vector $\mathbf{x} \in \mathbb{R}^n$. -/
theorem iIndepFun_mul_eval_awgnLaw {n : ℕ} (x μ : Fin n → ℝ) (v : ℝ≥0) :
    iIndepFun (fun (i : Fin n) (y : Fin n → ℝ) ↦ x i * y i) (awgnLaw μ v) :=
  (iIndepFun_eval_awgnLaw μ v).comp (fun i t ↦ x i * t) (fun i ↦ measurable_const_mul (x i))

/-- For a BPSK vector $\mathbf{x} \in \{-1, +1\}^n$, each weighted coordinate $y \mapsto x_i y_i$
under `awgnLaw μ v` has Gaussian distribution $\mathcal{N}(x_i \mu_i, v)$. -/
theorem hasLaw_mul_eval_awgnLaw {n : ℕ} {x : Fin n → ℝ} (hx : IsBPSKVector x)
    (μ : Fin n → ℝ) (v : ℝ≥0) (i : Fin n) :
    HasLaw (fun y : Fin n → ℝ ↦ x i * y i) (gaussianReal (x i * μ i) v) (awgnLaw μ v) := by
  have hlaw := gaussianReal_const_mul (hasLaw_eval_awgnLaw μ v i) (x i)
  have hvar : NNReal.mk (x i ^ 2) (sq_nonneg (x i)) * v = v := by
    ext
    simp [hx.sq_eq_one i]
  rwa [hvar] at hlaw

/-- **Gaussian distribution of BPSK correlation under the BI-AWGN channel**:
for any BPSK vector $\mathbf{x} \in \{-1, +1\}^n$ and any mean vector
$\boldsymbol{\mu} \in \mathbb{R}^n$, the inner product $\mathbf{x}^\mathrm{T}\mathbf{y}$ under
`awgnLaw μ v` has Gaussian distribution $\mathcal{N}(\mathbf{x}^\mathrm{T}\boldsymbol{\mu}, n v)$.
-/
theorem hasLaw_dotProduct_awgnLaw {n : ℕ} {x : Fin n → ℝ} (hx : IsBPSKVector x)
    (μ : Fin n → ℝ) (v : ℝ≥0) :
    HasLaw (fun y : Fin n → ℝ ↦ x ⬝ᵥ y)
      (gaussianReal (x ⬝ᵥ μ) ((n : ℝ≥0) * v)) (awgnLaw μ v) := by
  have hlaw := hasLaw_sum_gaussianReal_of_iIndepFun (iIndepFun_mul_eval_awgnLaw x μ v)
    Finset.univ (fun i _ ↦ hasLaw_mul_eval_awgnLaw hx μ v i)
  simpa [dotProduct] using hlaw

/-- Pushforward measure form of `hasLaw_dotProduct_awgnLaw`. -/
theorem map_dotProduct_awgnLaw {n : ℕ} {x : Fin n → ℝ} (hx : IsBPSKVector x)
    (μ : Fin n → ℝ) (v : ℝ≥0) :
    (awgnLaw μ v).map (fun y : Fin n → ℝ ↦ x ⬝ᵥ y) =
      gaussianReal (x ⬝ᵥ μ) ((n : ℝ≥0) * v) :=
  (hasLaw_dotProduct_awgnLaw hx μ v).map_eq

/-- **Idle-slot BPSK correlation law ($m = \O$, Equation (6))**:
under the idle channel input $\mathbf{x}_{\O} = \mathbf{0}$, the correlation
$\mathbf{x}^\mathrm{T}\mathbf{y}$ with any BPSK vector $\mathbf{x} \in \{-1, +1\}^n$ follows
$\mathcal{N}(0, n v)$. -/
theorem hasLaw_dotProduct_awgnLaw_idleInput {n : ℕ} {x : Fin n → ℝ} (hx : IsBPSKVector x)
    (v : ℝ≥0) :
    HasLaw (fun y : Fin n → ℝ ↦ x ⬝ᵥ y)
      (gaussianReal 0 ((n : ℝ≥0) * v)) (awgnLaw (idleInput n) v) := by
  simpa [idleInput_def] using hasLaw_dotProduct_awgnLaw hx (idleInput n) v

/-- Pushforward measure form of `hasLaw_dotProduct_awgnLaw_idleInput`. -/
theorem map_dotProduct_awgnLaw_idleInput {n : ℕ} {x : Fin n → ℝ} (hx : IsBPSKVector x)
    (v : ℝ≥0) :
    (awgnLaw (idleInput n) v).map (fun y : Fin n → ℝ ↦ x ⬝ᵥ y) =
      gaussianReal 0 ((n : ℝ≥0) * v) :=
  (hasLaw_dotProduct_awgnLaw_idleInput hx v).map_eq

/-- **Active matched-codeword BPSK correlation law ($\hat{m} = m \in \mathcal{M}$, Equation (6))**:
when the BPSK vector $\mathbf{x} \in \{-1, +1\}^n$ is transmitted over the AWGN channel with
variance $v$, the matched correlation $\mathbf{x}^\mathrm{T}\mathbf{y}$ follows
$\mathcal{N}(n, n v)$. -/
theorem hasLaw_dotProduct_awgnLaw_self {n : ℕ} {x : Fin n → ℝ} (hx : IsBPSKVector x)
    (v : ℝ≥0) :
    HasLaw (fun y : Fin n → ℝ ↦ x ⬝ᵥ y)
      (gaussianReal (n : ℝ) ((n : ℝ≥0) * v)) (awgnLaw x v) := by
  simpa [hx.dotProduct_self] using hasLaw_dotProduct_awgnLaw hx x v

/-- Pushforward measure form of `hasLaw_dotProduct_awgnLaw_self`. -/
theorem map_dotProduct_awgnLaw_self {n : ℕ} {x : Fin n → ℝ} (hx : IsBPSKVector x)
    (v : ℝ≥0) :
    (awgnLaw x v).map (fun y : Fin n → ℝ ↦ x ⬝ᵥ y) =
      gaussianReal (n : ℝ) ((n : ℝ≥0) * v) :=
  (hasLaw_dotProduct_awgnLaw_self hx v).map_eq

/-- Measurability of the linear correlation functional $y \mapsto \mathbf{x}^\mathrm{T}\mathbf{y}$
on $\mathbb{R}^n$. -/
@[fun_prop]
theorem measurable_dotProduct_left {n : ℕ} (x : Fin n → ℝ) :
    Measurable (fun y : Fin n → ℝ ↦ x ⬝ᵥ y) := by
  unfold dotProduct
  exact Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)

/-- Measurability of the single-codeword likelihood ratio `codewordLR x v`. -/
@[fun_prop]
theorem measurable_codewordLR {n : ℕ} (x : Fin n → ℝ) (v : ℝ≥0) :
    Measurable (codewordLR x v) := by
  have heq : codewordLR x v = fun y ↦ awgnPDFReal x v y / awgnPDFReal (idleInput n) v y := by
    ext y; exact codewordLR_def x v y
  rw [heq]
  exact (measurable_awgnPDFReal x v).div (measurable_awgnPDFReal (idleInput n) v)

/-- Measurability of the codebook likelihood ratio `codebookLR C v`. -/
@[fun_prop]
theorem measurable_codebookLR {n M : ℕ} (C : BPSKCodebook n M) (v : ℝ≥0) :
    Measurable (codebookLR C v) := by
  have heq : codebookLR C v = fun y ↦
      (∑ m' : Fin M, awgnPDFReal (C.codewords m') v y) / awgnPDFReal (idleInput n) v y := by
    ext y; exact codebookLR_def C v y
  rw [heq]
  exact (Finset.measurable_sum _ fun m' _ ↦ measurable_awgnPDFReal (C.codewords m') v).div
    (measurable_awgnPDFReal (idleInput n) v)

/-- Measurability of `maxCodewordPDF C hM v`. -/
@[fun_prop]
theorem measurable_maxCodewordPDF {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M) (v : ℝ≥0) :
    Measurable (maxCodewordPDF C hM v) := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  have heq : maxCodewordPDF C hM v =
      Finset.univ.sup' Finset.univ_nonempty (fun m' : Fin M ↦ awgnPDFReal (C.codewords m') v) := by
    ext y
    simp [maxCodewordPDF_def]
  rw [heq]
  exact Finset.measurable_sup' _ fun m' _ ↦ measurable_awgnPDFReal (C.codewords m') v

/-- Measurability of the Weinberger–Merhav optimal JDD statistic `optimalJDDStat C hM v γa`. -/
@[fun_prop]
theorem measurable_optimalJDDStat {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M) (v : ℝ≥0)
    (γa : ℝ) :
    Measurable (optimalJDDStat C hM v γa) := by
  have heq : optimalJDDStat C hM v γa = fun y ↦
      (γa * (∑ m' : Fin M, awgnPDFReal (C.codewords m') v y) + maxCodewordPDF C hM v y) /
        awgnPDFReal (idleInput n) v y := by
    ext y; exact optimalJDDStat_def C hM v γa y
  rw [heq]
  exact ((measurable_const.mul
    (Finset.measurable_sum _ fun m' _ ↦ measurable_awgnPDFReal (C.codewords m') v)).add
    (measurable_maxCodewordPDF C hM v)).div (measurable_awgnPDFReal (idleInput n) v)

/-- Under an idle slot ($\mathbf{x}_{\O} = \mathbf{0}$), the strict upper tail probability
$\mathrm{Pr}\{\mathbf{x}^\mathrm{T}\mathbf{y} > \gamma \mid \mathbf{x}_{\O}\}$ for any BPSK vector
$\mathbf{x} \in \{-1, +1\}^n$ ($n \ne 0$, $v \ne 0$) equals $Q(\gamma / \sqrt{n v})$. -/
theorem measureReal_dotProduct_gt_idleInput {n : ℕ} {x : Fin n → ℝ} (hx : IsBPSKVector x)
    (hn : n ≠ 0) {v : ℝ≥0} (hv : v ≠ 0) (γ : ℝ) :
    (awgnLaw (idleInput n) v).real {y | γ < x ⬝ᵥ y} = qFunc (γ / √((n : ℝ) * (v : ℝ))) := by
  have hnv : ((n : ℝ≥0) * v) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hn) hv
  have hpre : {y : Fin n → ℝ | γ < x ⬝ᵥ y} = (fun y : Fin n → ℝ ↦ x ⬝ᵥ y) ⁻¹' Ioi γ := rfl
  rw [hpre, ← map_measureReal_apply (measurable_dotProduct_left x) measurableSet_Ioi,
    map_dotProduct_awgnLaw_idleInput hx v, measureReal_Ioi_gaussianReal_eq_qFunc 0 hnv γ]
  simp

/-- Under an idle slot ($\mathbf{x}_{\O} = \mathbf{0}$), the closed upper tail probability
$\mathrm{Pr}\{\mathbf{x}^\mathrm{T}\mathbf{y} \ge \gamma \mid \mathbf{x}_{\O}\}$ for any BPSK vector
$\mathbf{x} \in \{-1, +1\}^n$ ($n \ne 0$, $v \ne 0$) equals $Q(\gamma / \sqrt{n v})$. -/
theorem measureReal_dotProduct_ge_idleInput {n : ℕ} {x : Fin n → ℝ} (hx : IsBPSKVector x)
    (hn : n ≠ 0) {v : ℝ≥0} (hv : v ≠ 0) (γ : ℝ) :
    (awgnLaw (idleInput n) v).real {y | γ ≤ x ⬝ᵥ y} = qFunc (γ / √((n : ℝ) * (v : ℝ))) := by
  have hnv : ((n : ℝ≥0) * v) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hn) hv
  have hpre : {y : Fin n → ℝ | γ ≤ x ⬝ᵥ y} = (fun y : Fin n → ℝ ↦ x ⬝ᵥ y) ⁻¹' Ici γ := rfl
  rw [hpre, ← map_measureReal_apply (measurable_dotProduct_left x) measurableSet_Ici,
    map_dotProduct_awgnLaw_idleInput hx v, measureReal_Ici_gaussianReal_eq_qFunc 0 hnv γ]
  simp

/-- Under an active BPSK codeword $\mathbf{x} \in \{-1, +1\}^n$ ($n \ne 0$, $v \ne 0$), the closed
lower tail probability $\mathrm{Pr}\{\mathbf{x}^\mathrm{T}\mathbf{y} \le \gamma \mid \mathbf{x}\}$
equals $1 - Q((\gamma - n) / \sqrt{n v})$. -/
theorem measureReal_dotProduct_le_self {n : ℕ} {x : Fin n → ℝ} (hx : IsBPSKVector x)
    (hn : n ≠ 0) {v : ℝ≥0} (hv : v ≠ 0) (γ : ℝ) :
    (awgnLaw x v).real {y | x ⬝ᵥ y ≤ γ} =
      1 - qFunc ((γ - (n : ℝ)) / √((n : ℝ) * (v : ℝ))) := by
  have hnv : ((n : ℝ≥0) * v) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hn) hv
  have hpre : {y : Fin n → ℝ | x ⬝ᵥ y ≤ γ} = (fun y : Fin n → ℝ ↦ x ⬝ᵥ y) ⁻¹' Iic γ := rfl
  rw [hpre, ← map_measureReal_apply (measurable_dotProduct_left x) measurableSet_Iic,
    map_dotProduct_awgnLaw_self hx v,
    measureReal_Iic_gaussianReal_eq_one_sub_qFunc (n : ℝ) hnv γ]
  simp

/-- Under an active BPSK codeword $\mathbf{x} \in \{-1, +1\}^n$ ($n \ne 0$, $v \ne 0$), the strict
lower tail probability $\mathrm{Pr}\{\mathbf{x}^\mathrm{T}\mathbf{y} < \gamma \mid \mathbf{x}\}$
equals $1 - Q((\gamma - n) / \sqrt{n v})$. -/
theorem measureReal_dotProduct_lt_self {n : ℕ} {x : Fin n → ℝ} (hx : IsBPSKVector x)
    (hn : n ≠ 0) {v : ℝ≥0} (hv : v ≠ 0) (γ : ℝ) :
    (awgnLaw x v).real {y | x ⬝ᵥ y < γ} =
      1 - qFunc ((γ - (n : ℝ)) / √((n : ℝ) * (v : ℝ))) := by
  have hnv : ((n : ℝ≥0) * v) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hn) hv
  have hpre : {y : Fin n → ℝ | x ⬝ᵥ y < γ} = (fun y : Fin n → ℝ ↦ x ⬝ᵥ y) ⁻¹' Iio γ := rfl
  rw [hpre, ← map_measureReal_apply (measurable_dotProduct_left x) measurableSet_Iio,
    map_dotProduct_awgnLaw_self hx v,
    measureReal_Iio_gaussianReal_eq_one_sub_qFunc (n : ℝ) hnv γ]
  simp

/-- Equivalence between the strict single-codeword likelihood-ratio threshold test
$\Lambda(\mathbf{y}; \mathbf{x}) > \exp((2\gamma - n) / (2v))$ and the linear correlation test
$\mathbf{x}^\mathrm{T}\mathbf{y} > \gamma$ for a BPSK vector $\mathbf{x}$ ($v \ne 0$). -/
theorem codewordLR_gt_exp_iff {n : ℕ} {x : Fin n → ℝ} (hx : IsBPSKVector x)
    {v : ℝ≥0} (hv : v ≠ 0) (γ : ℝ) (y : Fin n → ℝ) :
    Real.exp ((2 * γ - (n : ℝ)) / (2 * (v : ℝ))) < codewordLR x v y ↔ γ < x ⬝ᵥ y := by
  have hv_pos : (0 : ℝ) < 2 * (v : ℝ) := by
    have : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    positivity
  rw [codewordLR_eq_exp_dotProduct hx hv y, Real.exp_lt_exp, div_lt_div_iff_of_pos_right hv_pos]
  constructor <;> intro h <;> linarith

/-- Equivalence between the non-strict single-codeword likelihood-ratio threshold test
$\Lambda(\mathbf{y}; \mathbf{x}) \ge \exp((2\gamma - n) / (2v))$ and
$\mathbf{x}^\mathrm{T}\mathbf{y} \ge \gamma$ for a BPSK vector $\mathbf{x}$ ($v \ne 0$). -/
theorem codewordLR_ge_exp_iff {n : ℕ} {x : Fin n → ℝ} (hx : IsBPSKVector x)
    {v : ℝ≥0} (hv : v ≠ 0) (γ : ℝ) (y : Fin n → ℝ) :
    Real.exp ((2 * γ - (n : ℝ)) / (2 * (v : ℝ))) ≤ codewordLR x v y ↔ γ ≤ x ⬝ᵥ y := by
  have hv_pos : (0 : ℝ) < 2 * (v : ℝ) := by
    have : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    positivity
  rw [codewordLR_eq_exp_dotProduct hx hv y, Real.exp_le_exp, div_le_div_iff_of_pos_right hv_pos]
  constructor <;> intro h <;> linarith

/-- Equivalence between $\Lambda(\mathbf{y}; \mathbf{x}) \le \exp((2\gamma - n) / (2v))$ and
$\mathbf{x}^\mathrm{T}\mathbf{y} \le \gamma$ for a BPSK vector $\mathbf{x}$ ($v \ne 0$). -/
theorem codewordLR_le_exp_iff {n : ℕ} {x : Fin n → ℝ} (hx : IsBPSKVector x)
    {v : ℝ≥0} (hv : v ≠ 0) (γ : ℝ) (y : Fin n → ℝ) :
    codewordLR x v y ≤ Real.exp ((2 * γ - (n : ℝ)) / (2 * (v : ℝ))) ↔ x ⬝ᵥ y ≤ γ := by
  rw [← not_lt, codewordLR_gt_exp_iff hx hv γ y, not_lt]

/-- Equivalence between $\Lambda(\mathbf{y}; \mathbf{x}) < \exp((2\gamma - n) / (2v))$ and
$\mathbf{x}^\mathrm{T}\mathbf{y} < \gamma$ for a BPSK vector $\mathbf{x}$ ($v \ne 0$). -/
theorem codewordLR_lt_exp_iff {n : ℕ} {x : Fin n → ℝ} (hx : IsBPSKVector x)
    {v : ℝ≥0} (hv : v ≠ 0) (γ : ℝ) (y : Fin n → ℝ) :
    codewordLR x v y < Real.exp ((2 * γ - (n : ℝ)) / (2 * (v : ℝ))) ↔ x ⬝ᵥ y < γ := by
  rw [← not_le, codewordLR_ge_exp_iff hx hv γ y, not_le]

/-- Genie-aided likelihood-ratio false-alarm probability
$\mathrm{Pr}\{\Lambda(\mathbf{y}; \mathbf{x}) > \tilde{\gamma} \mid \mathbf{x}_{\O}\}
= Q(\gamma / \sqrt{n v})$ for $\tilde{\gamma} = \exp((2\gamma - n) / (2v))$. -/
theorem measureReal_codewordLR_gt_idleInput {n : ℕ} {x : Fin n → ℝ} (hx : IsBPSKVector x)
    (hn : n ≠ 0) {v : ℝ≥0} (hv : v ≠ 0) (γ : ℝ) :
    (awgnLaw (idleInput n) v).real
        {y | Real.exp ((2 * γ - (n : ℝ)) / (2 * (v : ℝ))) < codewordLR x v y} =
      qFunc (γ / √((n : ℝ) * (v : ℝ))) := by
  simp_rw [codewordLR_gt_exp_iff hx hv γ]
  exact measureReal_dotProduct_gt_idleInput hx hn hv γ

/-- Genie-aided likelihood-ratio false-alarm probability with non-strict threshold
$\mathrm{Pr}\{\Lambda(\mathbf{y}; \mathbf{x}) \ge \tilde{\gamma} \mid \mathbf{x}_{\O}\}
= Q(\gamma / \sqrt{n v})$ for $\tilde{\gamma} = \exp((2\gamma - n) / (2v))$. -/
theorem measureReal_codewordLR_ge_idleInput {n : ℕ} {x : Fin n → ℝ} (hx : IsBPSKVector x)
    (hn : n ≠ 0) {v : ℝ≥0} (hv : v ≠ 0) (γ : ℝ) :
    (awgnLaw (idleInput n) v).real
        {y | Real.exp ((2 * γ - (n : ℝ)) / (2 * (v : ℝ))) ≤ codewordLR x v y} =
      qFunc (γ / √((n : ℝ) * (v : ℝ))) := by
  simp_rw [codewordLR_ge_exp_iff hx hv γ]
  exact measureReal_dotProduct_ge_idleInput hx hn hv γ

/-- Genie-aided likelihood-ratio missed-detection probability
$\mathrm{Pr}\{\Lambda(\mathbf{y}; \mathbf{x}) \le \tilde{\gamma} \mid \mathbf{x}\}
= 1 - Q((\gamma - n) / \sqrt{n v})$ for $\tilde{\gamma} = \exp((2\gamma - n) / (2v))$. -/
theorem measureReal_codewordLR_le_self {n : ℕ} {x : Fin n → ℝ} (hx : IsBPSKVector x)
    (hn : n ≠ 0) {v : ℝ≥0} (hv : v ≠ 0) (γ : ℝ) :
    (awgnLaw x v).real
        {y | codewordLR x v y ≤ Real.exp ((2 * γ - (n : ℝ)) / (2 * (v : ℝ)))} =
      1 - qFunc ((γ - (n : ℝ)) / √((n : ℝ) * (v : ℝ))) := by
  simp_rw [codewordLR_le_exp_iff hx hv γ]
  exact measureReal_dotProduct_le_self hx hn hv γ

/-- Genie-aided likelihood-ratio missed-detection probability with strict threshold
$\mathrm{Pr}\{\Lambda(\mathbf{y}; \mathbf{x}) < \tilde{\gamma} \mid \mathbf{x}\}
= 1 - Q((\gamma - n) / \sqrt{n v})$ for $\tilde{\gamma} = \exp((2\gamma - n) / (2v))$. -/
theorem measureReal_codewordLR_lt_self {n : ℕ} {x : Fin n → ℝ} (hx : IsBPSKVector x)
    (hn : n ≠ 0) {v : ℝ≥0} (hv : v ≠ 0) (γ : ℝ) :
    (awgnLaw x v).real
        {y | codewordLR x v y < Real.exp ((2 * γ - (n : ℝ)) / (2 * (v : ℝ)))} =
      1 - qFunc ((γ - (n : ℝ)) / √((n : ℝ) * (v : ℝ))) := by
  simp_rw [codewordLR_lt_exp_iff hx hv γ]
  exact measureReal_dotProduct_lt_self hx hn hv γ

/-! ### 2. Neyman–Pearson optimality and Weinberger–Merhav optimal JDD -/

/-- When $v \ne 0$, `awgnPDFReal x v` is integrable with respect to the $n$-dimensional Lebesgue
product measure on $\mathbb{R}^n$. -/
theorem integrable_awgnPDFReal {n : ℕ} (x : Fin n → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (awgnPDFReal x v) (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) := by
  refine ⟨(measurable_awgnPDFReal x v).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (awgnPDFReal_nonneg x v))]
  have huniv : (awgnLaw x v) univ = 1 := measure_univ
  rw [awgnLaw_eq_withDensity x hv, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    at huniv
  rw [huniv]
  exact ENNReal.one_lt_top

/-- For $v \ne 0$ and any measurable set $S \subseteq \mathbb{R}^n$, `(awgnLaw x v).real S` equals
the Lebesgue integral of the indicator `S.indicator (awgnPDFReal x v)`. -/
theorem measureReal_awgnLaw_eq_integral_indicator {n : ℕ} (x : Fin n → ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (S : Set (Fin n → ℝ)) (hS : MeasurableSet S) :
    (awgnLaw x v).real S =
      ∫ y, S.indicator (awgnPDFReal x v) y
        ∂(Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) := by
  rw [measureReal_def, awgnLaw_eq_withDensity x hv, withDensity_apply _ hS,
    ← integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun y ↦ awgnPDFReal_nonneg x v y)
      (measurable_awgnPDFReal x v).aestronglyMeasurable.restrict,
    integral_indicator hS]

/-- Pointwise Neyman–Pearson inequality for non-strict threshold regions
$\{y \mid \gamma \le L y\}$: for any nonnegative reference density $f_0(y) \ge 0$, target density
$f_1(y) = L(y) f_0(y)$, and test region $D$,
$\mathbf{1}_D(y) f_1(y) - \mathbf{1}_{\{L \ge \gamma\}}(y) f_1(y)
\le \gamma (\mathbf{1}_D(y) f_0(y) - \mathbf{1}_{\{L \ge \gamma\}}(y) f_0(y))$. -/
theorem indicator_sub_le_of_ge {α : Type*} (L f₀ f₁ : α → ℝ) (γ : ℝ)
    (D : Set α) (y : α) (hf₀ : 0 ≤ f₀ y) (hf₁ : f₁ y = L y * f₀ y) :
    D.indicator f₁ y - {z | γ ≤ L z}.indicator f₁ y ≤
      γ * (D.indicator f₀ y - {z | γ ≤ L z}.indicator f₀ y) := by
  by_cases hNP : γ ≤ L y
  · by_cases hD : y ∈ D
    · simp [hNP, hD]
    · simp only [mem_ofPred_eq, hNP, indicator_of_mem, hD, not_false_eq_true, indicator_of_notMem,
        zero_sub, mul_neg, neg_le_neg_iff, hf₁]
      exact mul_le_mul_of_nonneg_right hNP hf₀
  · have hlt : L y ≤ γ := le_of_not_ge hNP
    by_cases hD : y ∈ D
    · simp only [mem_ofPred_eq, hNP, not_false_eq_true, indicator_of_notMem, sub_zero, hD,
        indicator_of_mem, hf₁]
      exact mul_le_mul_of_nonneg_right hlt hf₀
    · simp [hNP, hD]

/-- Pointwise Neyman–Pearson inequality for strict threshold regions $\{y \mid \gamma < L y\}$. -/
private theorem indicator_sub_le_of_gt {α : Type*} (L f₀ f₁ : α → ℝ) (γ : ℝ)
    (D : Set α) (y : α) (hf₀ : 0 ≤ f₀ y) (hf₁ : f₁ y = L y * f₀ y) :
    D.indicator f₁ y - {z | γ < L z}.indicator f₁ y ≤
      γ * (D.indicator f₀ y - {z | γ < L z}.indicator f₀ y) := by
  by_cases hNP : γ < L y
  · by_cases hD : y ∈ D
    · simp [hNP, hD]
    · simp only [mem_ofPred_eq, hNP, indicator_of_mem, hD, not_false_eq_true, indicator_of_notMem,
        zero_sub, mul_neg, neg_le_neg_iff, hf₁]
      exact mul_le_mul_of_nonneg_right hNP.le hf₀
  · have hle : L y ≤ γ := le_of_not_gt hNP
    by_cases hD : y ∈ D
    · simp only [mem_ofPred_eq, hNP, not_false_eq_true, indicator_of_notMem, sub_zero, hD,
        indicator_of_mem, hf₁]
      exact mul_le_mul_of_nonneg_right hle hf₀
    · simp [hNP, hD]

/-- Common Lebesgue-integral step for Neyman–Pearson likelihood-ratio bounds: integrates a
pointwise indicator comparison against the idle AWGN reference density
`awgnPDFReal (idleInput n) v`. -/
theorem integral_indicator_le_of_pointwise {n : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    {f₁ : (Fin n → ℝ) → ℝ}
    (hint₁ : Integrable f₁ (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)))
    {γ : ℝ} (hγ : 0 ≤ γ) {D D_NP : Set (Fin n → ℝ)}
    (hD : MeasurableSet D) (hD_NP : MeasurableSet D_NP)
    (hpt : ∀ y, D.indicator f₁ y - D_NP.indicator f₁ y ≤
      γ * (D.indicator (awgnPDFReal (idleInput n) v) y -
        D_NP.indicator (awgnPDFReal (idleInput n) v) y))
    (hFA : (awgnLaw (idleInput n) v).real D ≤ (awgnLaw (idleInput n) v).real D_NP) :
    ∫ y, D.indicator f₁ y ∂(Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) ≤
      ∫ y, D_NP.indicator f₁ y ∂(Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) := by
  let μ₀ := Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)
  have hint₀ := integrable_awgnPDFReal (idleInput n) hv
  have hint_sub₁ : Integrable (fun y ↦ D.indicator f₁ y - D_NP.indicator f₁ y) μ₀ :=
    (hint₁.indicator hD).sub (hint₁.indicator hD_NP)
  have hint_sub₀ : Integrable (fun y ↦ γ * (D.indicator (awgnPDFReal (idleInput n) v) y -
      D_NP.indicator (awgnPDFReal (idleInput n) v) y)) μ₀ :=
    ((hint₀.indicator hD).sub (hint₀.indicator hD_NP)).const_mul γ
  have hle := integral_mono hint_sub₁ hint_sub₀ hpt
  rw [integral_sub (hint₁.indicator hD) (hint₁.indicator hD_NP), integral_const_mul,
    integral_sub (hint₀.indicator hD) (hint₀.indicator hD_NP),
    ← measureReal_awgnLaw_eq_integral_indicator (idleInput n) hv D hD,
    ← measureReal_awgnLaw_eq_integral_indicator (idleInput n) hv D_NP hD_NP] at hle
  have hnonpos :
      γ * ((awgnLaw (idleInput n) v).real D - (awgnLaw (idleInput n) v).real D_NP) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hγ (sub_nonpos.mpr hFA)
  linarith

/-- **Neyman–Pearson Lemma for Single-Codeword Likelihood-Ratio Detection (non-strict threshold)**:
among all measurable detection regions $D \subseteq \mathbb{R}^n$ whose false-alarm probability
under $\mathbf{x}_{\O}$ does not exceed that of the likelihood-ratio test region
$D_{\mathrm{NP}} = \{\mathbf{y} \mid \gamma \le \Lambda(\mathbf{y}; \mathbf{x})\}$ ($\gamma \ge 0$),
the region $D_{\mathrm{NP}}$ achieves the minimum missed-detection probability under $\mathbf{x}$.
-/
theorem neymanPearson_codewordLR_ge {n : ℕ} (x : Fin n → ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {γ : ℝ} (hγ : 0 ≤ γ) {D : Set (Fin n → ℝ)} (hD : MeasurableSet D)
    (hFA : (awgnLaw (idleInput n) v).real D ≤
      (awgnLaw (idleInput n) v).real {y | γ ≤ codewordLR x v y}) :
    (awgnLaw x v).real {y | γ ≤ codewordLR x v y}ᶜ ≤ (awgnLaw x v).real Dᶜ := by
  let D_NP : Set (Fin n → ℝ) := {y | γ ≤ codewordLR x v y}
  have hD_NP : MeasurableSet D_NP := measurableSet_le measurable_const (measurable_codewordLR x v)
  rw [probReal_compl_eq_one_sub hD_NP, probReal_compl_eq_one_sub hD, sub_le_sub_iff_left,
    measureReal_awgnLaw_eq_integral_indicator x hv D hD,
    measureReal_awgnLaw_eq_integral_indicator x hv D_NP hD_NP]
  refine integral_indicator_le_of_pointwise hv (integrable_awgnPDFReal x hv) hγ hD hD_NP
    (fun y ↦ indicator_sub_le_of_ge (codewordLR x v) (awgnPDFReal (idleInput n) v)
      (awgnPDFReal x v) γ D y (awgnPDFReal_nonneg (idleInput n) v y) ?_) hFA
  rw [codewordLR_def, div_mul_cancel₀ _ (awgnPDFReal_pos (idleInput n) hv y).ne']

/-- **Neyman–Pearson Lemma for Single-Codeword Likelihood-Ratio Detection (strict threshold)**:
among all measurable detection regions $D \subseteq \mathbb{R}^n$ whose false-alarm probability
under $\mathbf{x}_{\O}$ does not exceed that of
$D_{\mathrm{NP}} = \{\mathbf{y} \mid \gamma < \Lambda(\mathbf{y}; \mathbf{x})\}$ ($\gamma \ge 0$),
the region $D_{\mathrm{NP}}$ achieves the minimum missed-detection probability under $\mathbf{x}$.
-/
theorem neymanPearson_codewordLR_gt {n : ℕ} (x : Fin n → ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {γ : ℝ} (hγ : 0 ≤ γ) {D : Set (Fin n → ℝ)} (hD : MeasurableSet D)
    (hFA : (awgnLaw (idleInput n) v).real D ≤
      (awgnLaw (idleInput n) v).real {y | γ < codewordLR x v y}) :
    (awgnLaw x v).real {y | γ < codewordLR x v y}ᶜ ≤ (awgnLaw x v).real Dᶜ := by
  let D_NP : Set (Fin n → ℝ) := {y | γ < codewordLR x v y}
  have hD_NP : MeasurableSet D_NP := measurableSet_lt measurable_const (measurable_codewordLR x v)
  rw [probReal_compl_eq_one_sub hD_NP, probReal_compl_eq_one_sub hD, sub_le_sub_iff_left,
    measureReal_awgnLaw_eq_integral_indicator x hv D hD,
    measureReal_awgnLaw_eq_integral_indicator x hv D_NP hD_NP]
  refine integral_indicator_le_of_pointwise hv (integrable_awgnPDFReal x hv) hγ hD hD_NP
    (fun y ↦ indicator_sub_le_of_gt (codewordLR x v) (awgnPDFReal (idleInput n) v)
      (awgnPDFReal x v) γ D y (awgnPDFReal_nonneg (idleInput n) v y) ?_) hFA
  rw [codewordLR_def, div_mul_cancel₀ _ (awgnPDFReal_pos (idleInput n) hv y).ne']

/-- **Neyman–Pearson Lemma for Codebook-Aided Likelihood-Ratio Detection** (Equation (1)):
the codebook likelihood-ratio test region
$D_{\mathrm{NP}} = \{\mathbf{y} \mid \gamma \le \Lambda_{\mathcal{C}}(\mathbf{y})\}$
($\gamma \ge 0$) minimizes the codebook-averaged missed-detection probability
$\frac{1}{M} \sum_{m=1}^M \mathrm{P}(\mathbf{y} \notin D \mid \mathbf{x}_m)$ among all measurable
detection regions $D$ with $\mathrm{P}(\mathbf{y} \in D \mid \mathbf{x}_{\O}) \le
\mathrm{P}(\mathbf{y} \in D_{\mathrm{NP}} \mid \mathbf{x}_{\O})$. -/
theorem neymanPearson_codebookLR_ge {n M : ℕ} (C : BPSKCodebook n M) {v : ℝ≥0} (hv : v ≠ 0)
    {γ : ℝ} (hγ : 0 ≤ γ) {D : Set (Fin n → ℝ)} (hD : MeasurableSet D)
    (hFA : (awgnLaw (idleInput n) v).real D ≤
      (awgnLaw (idleInput n) v).real {y | γ ≤ codebookLR C v y}) :
    (∑ m : Fin M, (awgnLaw (C.codewords m) v).real {y | γ ≤ codebookLR C v y}ᶜ) / (M : ℝ) ≤
      (∑ m : Fin M, (awgnLaw (C.codewords m) v).real Dᶜ) / (M : ℝ) := by
  let D_NP : Set (Fin n → ℝ) := {y | γ ≤ codebookLR C v y}
  have hD_NP : MeasurableSet D_NP := measurableSet_le measurable_const (measurable_codebookLR C v)
  change (∑ m : Fin M, (awgnLaw (C.codewords m) v).real D_NPᶜ) / (M : ℝ) ≤
    (∑ m : Fin M, (awgnLaw (C.codewords m) v).real Dᶜ) / (M : ℝ)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg M)
  simp_rw [probReal_compl_eq_one_sub hD_NP, probReal_compl_eq_one_sub hD, Finset.sum_sub_distrib,
    sub_le_sub_iff_left]
  let μ₀ := Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)
  have hint_s : ∀ s : Finset (Fin M),
      Integrable (fun y ↦ ∑ m ∈ s, awgnPDFReal (C.codewords m) v y) μ₀ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (integrable_awgnPDFReal (C.codewords a) hv).add ih
  have hsum_int : ∀ (S : Set (Fin n → ℝ)) (hS : MeasurableSet S) (s : Finset (Fin M)),
      ∫ y, S.indicator (fun y ↦ ∑ m ∈ s, awgnPDFReal (C.codewords m) v y) y ∂μ₀ =
        ∑ m ∈ s, (awgnLaw (C.codewords m) v).real S := by
    intro S hS s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      have hind_add :
          (fun y ↦ S.indicator (fun y ↦ ∑ m ∈ insert a t, awgnPDFReal (C.codewords m) v y) y) =
            fun y ↦ S.indicator (awgnPDFReal (C.codewords a) v) y +
              S.indicator (fun y ↦ ∑ m ∈ t, awgnPDFReal (C.codewords m) v y) y := by
        ext y
        by_cases hy : y ∈ S <;> simp [hy, Finset.sum_insert ha]
      rw [hind_add, integral_add ((integrable_awgnPDFReal (C.codewords a) hv).indicator hS)
        ((hint_s t).indicator hS), Finset.sum_insert ha,
        ← measureReal_awgnLaw_eq_integral_indicator (C.codewords a) hv S hS, ih]
  rw [← hsum_int D hD Finset.univ, ← hsum_int D_NP hD_NP Finset.univ]
  exact integral_indicator_le_of_pointwise hv (hint_s Finset.univ) hγ hD hD_NP
    (fun y ↦ indicator_sub_le_of_ge (codebookLR C v) (awgnPDFReal (idleInput n) v)
      (fun z ↦ ∑ m : Fin M, awgnPDFReal (C.codewords m) v z) γ D y
      (awgnPDFReal_nonneg (idleInput n) v y) (by
        rw [codebookLR_def, div_mul_cancel₀ _ (awgnPDFReal_pos (idleInput n) hv y).ne'])) hFA

/-- If every active fiber `{y | rule y = some m}` is measurable, then `{y | rule y ≠ none}` is
measurable. -/
private theorem measurableSet_ne_none_of_eq_some {n M : ℕ} (rule : JDDDecisionRule n M)
    (hmeas : ∀ m : Fin M, MeasurableSet {y | rule y = some m}) :
    MeasurableSet {y | rule y ≠ none} := by
  have hunion : (⋃ m ∈ (Finset.univ : Finset (Fin M)), {y | rule y = some m}) =
      {y | rule y ≠ none} := by
    ext y; simp [Option.ne_none_iff_exists']
  rw [← hunion]
  exact Finset.measurableSet_biUnion _ fun m _ ↦ hmeas m

/-- **Neyman–Pearson Optimality for JDD Decision Rules** (Equation (1)):
for any measurable decoder `dec` and threshold $\gamma \ge 0$, the codebook likelihood-ratio JDD
rule `jddRuleOfPair {y | γ ≤ codebookLR C v y} dec` minimizes `missedDetectionRate C v` among all
measurable JDD decision rules `rule` with `falseAlarmRate v rule` at most that of the
likelihood-ratio rule. -/
theorem neymanPearson_codebookLR_jddDecisionRule {n M : ℕ} (C : BPSKCodebook n M) {v : ℝ≥0}
    (hv : v ≠ 0) {γ : ℝ} (hγ : 0 ≤ γ) (dec : (Fin n → ℝ) → Fin M)
    (hdec : ∀ m : Fin M, MeasurableSet {y | dec y = m}) (rule : JDDDecisionRule n M)
    (hmeas : ∀ m : Fin M, MeasurableSet {y | rule y = some m})
    (hFA :
      let : DecidablePred (· ∈ {y : Fin n → ℝ | γ ≤ codebookLR C v y}) :=
        fun _ ↦ Classical.propDecidable _
      falseAlarmRate v rule ≤ falseAlarmRate v (jddRuleOfPair {y | γ ≤ codebookLR C v y} dec)) :
    let : DecidablePred (· ∈ {y : Fin n → ℝ | γ ≤ codebookLR C v y}) :=
      fun _ ↦ Classical.propDecidable _
    missedDetectionRate C v (jddRuleOfPair {y | γ ≤ codebookLR C v y} dec) ≤
      missedDetectionRate C v rule := by
  classical
  let D_NP : Set (Fin n → ℝ) := {y | γ ≤ codebookLR C v y}
  let D : Set (Fin n → ℝ) := {y | rule y ≠ none}
  have hD_NP : MeasurableSet D_NP := measurableSet_le measurable_const (measurable_codebookLR C v)
  have hD : MeasurableSet D := measurableSet_ne_none_of_eq_some rule hmeas
  have hFA' : (awgnLaw (idleInput n) v).real D ≤ (awgnLaw (idleInput n) v).real D_NP := by
    rw [← falseAlarmRate_eq_measureReal_ne_none v rule hmeas,
      ← falseAlarmRate_jddRuleOfPair v D_NP dec hD_NP hdec]
    exact hFA
  have hMD_rule :
      missedDetectionRate C v rule =
        (∑ m : Fin M, (awgnLaw (C.codewords m) v).real Dᶜ) / (M : ℝ) := by
    rw [missedDetectionRate_def]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    ext y
    simp [D]
  dsimp only
  rw [missedDetectionRate_jddRuleOfPair, hMD_rule]
  exact neymanPearson_codebookLR_ge C hv hγ hD hFA'

/-- The **Weinberger–Merhav optimal JDD decision rule** (Equation (4)), which outputs `some (dec
y)` when
`γb ≤ optimalJDDStat C hM v γa y` and `none` ($\O$) otherwise. -/
def optimalJDDDecisionRule {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M) (v : ℝ≥0)
    (γa γb : ℝ) (dec : (Fin n → ℝ) → Fin M) : JDDDecisionRule n M :=
  let : DecidablePred (· ∈ {y : Fin n → ℝ | γb ≤ optimalJDDStat C hM v γa y}) :=
    fun _ ↦ Classical.propDecidable _
  jddRuleOfPair {y : Fin n → ℝ | γb ≤ optimalJDDStat C hM v γa y} dec

/-- Definitional unfolding of `optimalJDDDecisionRule`. -/
lemma optimalJDDDecisionRule_def {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M) (v : ℝ≥0)
    (γa γb : ℝ) (dec : (Fin n → ℝ) → Fin M) :
    optimalJDDDecisionRule C hM v γa γb dec =
      let : DecidablePred (· ∈ {y : Fin n → ℝ | γb ≤ optimalJDDStat C hM v γa y}) :=
        fun _ ↦ Classical.propDecidable _
      jddRuleOfPair {y : Fin n → ℝ | γb ≤ optimalJDDStat C hM v γa y} dec := by
  rw [optimalJDDDecisionRule]

/-- Pointwise evaluation of `optimalJDDDecisionRule`. -/
theorem optimalJDDDecisionRule_apply {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M) (v : ℝ≥0)
    (γa γb : ℝ) (dec : (Fin n → ℝ) → Fin M) (y : Fin n → ℝ) :
    optimalJDDDecisionRule C hM v γa γb dec y =
      if γb ≤ optimalJDDStat C hM v γa y then some (dec y) else none := by
  classical
  rw [optimalJDDDecisionRule_def, jddRuleOfPair_apply]
  simp

/-- Every active fiber of `optimalJDDDecisionRule` is measurable when `dec` has measurable fibers.
-/
theorem measurableSet_optimalJDDDecisionRule_eq {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M)
    (v : ℝ≥0) (γa γb : ℝ) (dec : (Fin n → ℝ) → Fin M)
    (hdec : ∀ m : Fin M, MeasurableSet {y | dec y = m}) (m : Fin M) :
    MeasurableSet {y | optimalJDDDecisionRule C hM v γa γb dec y = some m} := by
  have hset : {y | optimalJDDDecisionRule C hM v γa γb dec y = some m} =
      {y | γb ≤ optimalJDDStat C hM v γa y} ∩ {y | dec y = m} := by
    ext y
    rw [mem_ofPred_eq, optimalJDDDecisionRule_apply]
    split_ifs with h <;> simp [h]
  rw [hset]
  exact (measurableSet_le measurable_const (measurable_optimalJDDStat C hM v γa)).inter (hdec m)

/-- **Weinberger–Merhav Optimal JDD Lagrangian Theorem** (Equation (4)): for any nonempty BPSK
codebook `C`, noise variance $v \ne 0$,
trade-off parameters $\gamma_a, \gamma_b \in \mathbb{R}$, and measurable maximum-correlation (ML)
decoder `dec`, the decision rule `optimalJDDDecisionRule C hM v γa γb dec` minimizes the weighted
error functional
$\gamma_b P_{\mathrm{FA}} + M (\gamma_a P_{\mathrm{MD}} + P_{\mathrm{IE}})$
over all measurable JDD decision rules. -/
theorem optimalJDD_lagrangian_le {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M)
    {v : ℝ≥0} (hv : v ≠ 0) (γa γb : ℝ) (dec : (Fin n → ℝ) → Fin M)
    (hML : IsMaxCorrDecoder C dec) (hdec : ∀ m : Fin M, MeasurableSet {y | dec y = m})
    (rule : JDDDecisionRule n M) (hmeas : ∀ m : Fin M, MeasurableSet {y | rule y = some m}) :
    let rStar := optimalJDDDecisionRule C hM v γa γb dec
    γb * falseAlarmRate v rStar +
        (M : ℝ) * (γa * missedDetectionRate C v rStar + inclusiveErrorRate C v rStar) ≤
      γb * falseAlarmRate v rule +
        (M : ℝ) * (γa * missedDetectionRate C v rule + inclusiveErrorRate C v rule) := by
  intro rStar
  let μ₀ := Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hint_fin : ∀ (f : Fin M → (Fin n → ℝ) → ℝ), (∀ m, Integrable (f m) μ₀) →
      ∀ s : Finset (Fin M), Integrable (fun y ↦ ∑ m ∈ s, f m y) μ₀ := by
    intro f hf s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a).add ih
  have hsum_int_fin : ∀ (f : Fin M → (Fin n → ℝ) → ℝ), (∀ m, Integrable (f m) μ₀) →
      ∀ s : Finset (Fin M), ∫ y, (∑ m ∈ s, f m y) ∂μ₀ = ∑ m ∈ s, ∫ y, f m y ∂μ₀ := by
    intro f hf s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hf a) (hint_fin f hf t), ih]
  let Φ : JDDDecisionRule n M → (Fin n → ℝ) → ℝ := fun r y ↦
    γa * ({z | r z ≠ none}.indicator (fun z ↦ ∑ m' : Fin M, awgnPDFReal (C.codewords m') v z) y) +
      (∑ m : Fin M, {z | r z = some m}.indicator (awgnPDFReal (C.codewords m) v) y) -
      γb * ({z | r z ≠ none}.indicator (awgnPDFReal (idleInput n) v) y)
  have hint_sum : Integrable (fun y ↦ ∑ m' : Fin M, awgnPDFReal (C.codewords m') v y) μ₀ :=
    hint_fin (fun m' y ↦ awgnPDFReal (C.codewords m') v y)
      (fun m' ↦ integrable_awgnPDFReal (C.codewords m') hv) Finset.univ
  have hPhi_int : ∀ (r : JDDDecisionRule n M),
      (∀ m : Fin M, MeasurableSet {y | r y = some m}) → Integrable (Φ r) μ₀ := by
    intro r hr
    have hD : MeasurableSet {y | r y ≠ none} := by
      have hunion : (⋃ m ∈ (Finset.univ : Finset (Fin M)), {y | r y = some m}) =
          {y | r y ≠ none} := by
        ext y; simp [Option.ne_none_iff_exists']
      rw [← hunion]
      exact Finset.measurableSet_biUnion _ fun m _ ↦ hr m
    have hint_dec : Integrable
        (fun y ↦ ∑ m : Fin M, {z | r z = some m}.indicator (awgnPDFReal (C.codewords m) v) y) μ₀ :=
      hint_fin (fun m y ↦ {z | r z = some m}.indicator (awgnPDFReal (C.codewords m) v) y)
        (fun m ↦ (integrable_awgnPDFReal (C.codewords m) hv).indicator (hr m)) Finset.univ
    exact ((hint_sum.indicator hD).const_mul γa |>.add hint_dec).sub
      (((integrable_awgnPDFReal (idleInput n) hv).indicator hD).const_mul γb)
  have hL_eq : ∀ (r : JDDDecisionRule n M),
      (∀ m : Fin M, MeasurableSet {y | r y = some m}) →
      γb * falseAlarmRate v r +
          (M : ℝ) * (γa * missedDetectionRate C v r + inclusiveErrorRate C v r) =
        (M : ℝ) * (γa + 1) - ∫ y, Φ r y ∂μ₀ := by
    intro r hr
    have hD : MeasurableSet {y | r y ≠ none} := by
      have hunion : (⋃ m ∈ (Finset.univ : Finset (Fin M)), {y | r y = some m}) =
          {y | r y ≠ none} := by
        ext y; simp [Option.ne_none_iff_exists']
      rw [← hunion]
      exact Finset.measurableSet_biUnion _ fun m _ ↦ hr m
    have hFA_int : falseAlarmRate v r =
        ∫ y, {z | r z ≠ none}.indicator (awgnPDFReal (idleInput n) v) y ∂μ₀ := by
      rw [falseAlarmRate_eq_measureReal_ne_none v r hr,
        measureReal_awgnLaw_eq_integral_indicator (idleInput n) hv _ hD]
    have hsum_int :
        ∫ y, {z | r z ≠ none}.indicator (fun z ↦ ∑ m' : Fin M, awgnPDFReal (C.codewords m') v z) y
          ∂μ₀ = ∑ m : Fin M, (awgnLaw (C.codewords m) v).real {y | r y ≠ none} := by
      have hfn : (fun y ↦ {z | r z ≠ none}.indicator
          (fun z ↦ ∑ m' : Fin M, awgnPDFReal (C.codewords m') v z) y) =
          fun y ↦ ∑ m' : Fin M, {z | r z ≠ none}.indicator (awgnPDFReal (C.codewords m') v) y := by
        ext y
        by_cases hy : r y ≠ none <;> simp [hy]
      rw [hfn, hsum_int_fin (fun m y ↦ {z | r z ≠ none}.indicator (awgnPDFReal (C.codewords m) v) y)
        (fun m ↦ (integrable_awgnPDFReal (C.codewords m) hv).indicator hD) Finset.univ]
      exact Finset.sum_congr rfl fun m _ ↦
        (measureReal_awgnLaw_eq_integral_indicator (C.codewords m) hv _ hD).symm
    have hMD_eq : (M : ℝ) * missedDetectionRate C v r =
        (M : ℝ) - ∫ y, {z | r z ≠ none}.indicator
          (fun z ↦ ∑ m' : Fin M, awgnPDFReal (C.codewords m') v z) y ∂μ₀ := by
      rw [missedDetectionRate_def, mul_div_cancel₀ _ hM_ne, hsum_int]
      have hcompl : ∀ m : Fin M,
          (awgnLaw (C.codewords m) v).real {y | r y = none} =
            1 - (awgnLaw (C.codewords m) v).real {y | r y ≠ none} := fun m ↦ by
        have hset : {y | r y = none} = {y | r y ≠ none}ᶜ := by ext y; simp
        rw [hset, probReal_compl_eq_one_sub hD]
      simp_rw [hcompl, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    have hIE_eq : (M : ℝ) * inclusiveErrorRate C v r =
        (M : ℝ) - ∫ y, (∑ m : Fin M, {z | r z = some m}.indicator
          (awgnPDFReal (C.codewords m) v) y) ∂μ₀ := by
      rw [inclusiveErrorRate_def, mul_div_cancel₀ _ hM_ne,
        hsum_int_fin (fun m y ↦ {z | r z = some m}.indicator (awgnPDFReal (C.codewords m) v) y)
          (fun m ↦ (integrable_awgnPDFReal (C.codewords m) hv).indicator (hr m)) Finset.univ]
      have hcompl : ∀ m : Fin M,
          (awgnLaw (C.codewords m) v).real {y | r y ≠ some m} =
            1 - ∫ y, {z | r z = some m}.indicator (awgnPDFReal (C.codewords m) v) y ∂μ₀ :=
        fun m ↦ by
        have hset : {y | r y ≠ some m} = {y | r y = some m}ᶜ := by ext y; simp
        rw [hset, probReal_compl_eq_one_sub (hr m),
          measureReal_awgnLaw_eq_integral_indicator (C.codewords m) hv _ (hr m)]
      simp_rw [hcompl, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    have hPhi_expand : ∫ y, Φ r y ∂μ₀ =
        γa * (∫ y, {z | r z ≠ none}.indicator
          (fun z ↦ ∑ m' : Fin M, awgnPDFReal (C.codewords m') v z) y ∂μ₀) +
        (∫ y, (∑ m : Fin M, {z | r z = some m}.indicator
          (awgnPDFReal (C.codewords m) v) y) ∂μ₀) -
        γb * (∫ y, {z | r z ≠ none}.indicator (awgnPDFReal (idleInput n) v) y ∂μ₀) := by
      let g1 : (Fin n → ℝ) → ℝ := fun z ↦
        γa * {w | r w ≠ none}.indicator (fun w ↦ ∑ m' : Fin M, awgnPDFReal (C.codewords m') v w) z
      let g2 : (Fin n → ℝ) → ℝ := fun z ↦
        ∑ m : Fin M, {w | r w = some m}.indicator (awgnPDFReal (C.codewords m) v) z
      let g3 : (Fin n → ℝ) → ℝ := fun z ↦
        γb * {w | r w ≠ none}.indicator (awgnPDFReal (idleInput n) v) z
      have hint1 : Integrable g1 μ₀ := (hint_sum.indicator hD).const_mul γa
      have hint2 : Integrable g2 μ₀ :=
        hint_fin (fun m y ↦ {z | r z = some m}.indicator (awgnPDFReal (C.codewords m) v) y)
          (fun m ↦ (integrable_awgnPDFReal (C.codewords m) hv).indicator (hr m)) Finset.univ
      have hint3 : Integrable g3 μ₀ :=
        ((integrable_awgnPDFReal (idleInput n) hv).indicator hD).const_mul γb
      have hint12 : Integrable (fun y ↦ g1 y + g2 y) μ₀ := hint1.add hint2
      change ∫ y, ((g1 y + g2 y) - g3 y) ∂μ₀ = _
      rw [integral_sub hint12 hint3, integral_add hint1 hint2]
      dsimp only [g1, g2, g3]
      rw [integral_const_mul, integral_const_mul]
    rw [hPhi_expand, ← hFA_int]
    have hmul_MD : (M : ℝ) * (γa * missedDetectionRate C v r) =
        γa * ((M : ℝ) * missedDetectionRate C v r) := by ring
    rw [mul_add, hmul_MD, hMD_eq, hIE_eq]
    ring
  have hrStar_meas : ∀ m : Fin M, MeasurableSet {y | rStar y = some m} :=
    measurableSet_optimalJDDDecisionRule_eq C hM v γa γb dec hdec
  rw [hL_eq rStar hrStar_meas, hL_eq rule hmeas, sub_le_sub_iff_left]
  refine integral_mono (hPhi_int rule hmeas) (hPhi_int rStar hrStar_meas) fun y ↦ ?_
  have hpdf_max : awgnPDFReal (C.codewords (dec y)) v y = maxCodewordPDF C hM v y := by
    have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
    have hML_pdf := (isMaxCorrDecoder_iff_forall_awgnPDFReal_le C hv dec).mp hML y
    rw [maxCodewordPDF_def]
    refine le_antisymm
      (Finset.le_sup' (f := fun m' : Fin M ↦ awgnPDFReal (C.codewords m') v y)
        (Finset.mem_univ (dec y)))
      (Finset.sup'_le _ _ fun m' _ ↦ hML_pdf m')
  have hpos₀ : 0 < awgnPDFReal (idleInput n) v y := awgnPDFReal_pos (idleInput n) hv y
  let score : ℝ :=
    γa * (∑ m' : Fin M, awgnPDFReal (C.codewords m') v y) + maxCodewordPDF C hM v y -
      γb * awgnPDFReal (idleInput n) v y
  have hscore_iff : 0 ≤ score ↔ γb ≤ optimalJDDStat C hM v γa y := by
    rw [optimalJDDStat_def, le_div_iff₀ hpos₀]
    dsimp only [score]
    constructor <;> intro h <;> linarith
  have hPhi_star : Φ rStar y = max 0 score := by
    by_cases hopt : γb ≤ optimalJDDStat C hM v γa y
    · have hge : 0 ≤ score := hscore_iff.mpr hopt
      have hr : rStar y = some (dec y) := by
        simp [rStar, optimalJDDDecisionRule_apply, hopt]
      have hsum_ind : (∑ m : Fin M, {z | rStar z = some m}.indicator
          (awgnPDFReal (C.codewords m) v) y) = awgnPDFReal (C.codewords (dec y)) v y := by
        rw [Finset.sum_eq_single (dec y)]
        · simp [hr]
        · intro m _ hm
          have hne : rStar y ≠ some m := by simp [hr, hm.symm]
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hmem : y ∈ {z | rStar z ≠ none} := by simp [hr]
      dsimp only [Φ]
      rw [indicator_of_mem hmem, indicator_of_mem hmem, hsum_ind, hpdf_max, max_eq_right hge]
    · have hlt : score < 0 := not_le.mp (fun h ↦ hopt (hscore_iff.mp h))
      have hr : rStar y = none := by
        simp [rStar, optimalJDDDecisionRule_apply, hopt]
      have hsum_ind : (∑ m : Fin M, {z | rStar z = some m}.indicator
          (awgnPDFReal (C.codewords m) v) y) = 0 := by
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        simp [hr]
      have hnmem : y ∉ {z | rStar z ≠ none} := by simp [hr]
      dsimp only [Φ]
      rw [indicator_of_notMem hnmem, indicator_of_notMem hnmem, hsum_ind, mul_zero, add_zero,
        mul_zero, sub_self, max_eq_left hlt.le]
  rw [hPhi_star]
  cases hr : rule y with
  | none =>
    have hsum_ind : (∑ m : Fin M, {z | rule z = some m}.indicator
        (awgnPDFReal (C.codewords m) v) y) = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      simp [hr]
    have hnmem : y ∉ {z | rule z ≠ none} := by simp [hr]
    dsimp only [Φ]
    rw [indicator_of_notMem hnmem, indicator_of_notMem hnmem, hsum_ind, mul_zero, add_zero,
      mul_zero, sub_self]
    exact le_max_left 0 score
  | some m₀ =>
    have hmem : y ∈ {z | rule z ≠ none} := by simp [hr]
    have hsum_ind : (∑ m : Fin M, {z | rule z = some m}.indicator
        (awgnPDFReal (C.codewords m) v) y) = awgnPDFReal (C.codewords m₀) v y := by
      rw [Finset.sum_eq_single m₀]
      · simp [hr]
      · intro m _ hm
        have hne_m : rule y ≠ some m := by simp [hr, hm.symm]
        simp [hne_m]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hle_max : awgnPDFReal (C.codewords m₀) v y ≤ maxCodewordPDF C hM v y := by
      have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
      rw [maxCodewordPDF_def]
      exact Finset.le_sup' (f := fun m' : Fin M ↦ awgnPDFReal (C.codewords m') v y)
        (Finset.mem_univ m₀)
    have hle_score : Φ rule y ≤ score := by
      dsimp only [Φ, score]
      rw [indicator_of_mem hmem, indicator_of_mem hmem, hsum_ind]
      linarith
    exact hle_score.trans (le_max_right 0 score)

/-- **Pareto Optimality of the Weinberger–Merhav JDD Rule** (Section II.B, lines 191–195):
for $\gamma_a \ge 0$ and $\gamma_b \ge 0$, no measurable JDD decision rule can achieve
simultaneously lower false-alarm, missed-detection, and strictly lower inclusive error rates than
`optimalJDDDecisionRule C hM v γa γb dec`. -/
theorem optimalJDD_pareto {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M)
    {v : ℝ≥0} (hv : v ≠ 0) {γa γb : ℝ} (hγa : 0 ≤ γa) (hγb : 0 ≤ γb)
    (dec : (Fin n → ℝ) → Fin M) (hML : IsMaxCorrDecoder C dec)
    (hdec : ∀ m : Fin M, MeasurableSet {y | dec y = m})
    (rule : JDDDecisionRule n M) (hmeas : ∀ m : Fin M, MeasurableSet {y | rule y = some m})
    (hFA : falseAlarmRate v rule ≤ falseAlarmRate v (optimalJDDDecisionRule C hM v γa γb dec))
    (hMD : missedDetectionRate C v rule ≤
      missedDetectionRate C v (optimalJDDDecisionRule C hM v γa γb dec)) :
    inclusiveErrorRate C v (optimalJDDDecisionRule C hM v γa γb dec) ≤
      inclusiveErrorRate C v rule := by
  have hlag := optimalJDD_lagrangian_le C hM hv γa γb dec hML hdec rule hmeas
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have h1 : γb * falseAlarmRate v rule ≤
      γb * falseAlarmRate v (optimalJDDDecisionRule C hM v γa γb dec) :=
    mul_le_mul_of_nonneg_left hFA hγb
  have h2 : γa * missedDetectionRate C v rule ≤
      γa * missedDetectionRate C v (optimalJDDDecisionRule C hM v γa γb dec) :=
    mul_le_mul_of_nonneg_left hMD hγa
  nlinarith

/-! ### 3. Section III.A — Converse Bounds on the Required Blocklength and SNR -/

/-- **Unsquared Linear Genie-Aided Converse Bound**:
if a correlation threshold $\gamma \in \mathbb{R}$ achieves false-alarm probability
$Q(\gamma / \sqrt{n v}) \le \epsilon_{\mathrm{FA}}$ and missed-detection probability
$1 - Q((\gamma - n) / \sqrt{n v}) \le \epsilon_{\mathrm{MD}}$ with $n \ne 0$, $v \ne 0$, and
$\epsilon_{\mathrm{FA}}, \epsilon_{\mathrm{MD}} \in (0, 1)$, then
$Q^{-1}(\epsilon_{\mathrm{FA}}) - Q^{-1}(1 - \epsilon_{\mathrm{MD}}) \le \sqrt{n / v}$.
This linear inequality holds for all $\epsilon_{\mathrm{FA}}, \epsilon_{\mathrm{MD}} \in (0, 1)$
without requiring $\epsilon_{\mathrm{FA}} + \epsilon_{\mathrm{MD}} \le 1$. -/
theorem converse_sqrt_blocklength_of_corr_test {n : ℕ} (hn : n ≠ 0) {v : ℝ≥0} (hv : v ≠ 0)
    {εFA εMD γ : ℝ} (hFA : εFA ∈ Ioo 0 1) (hMD : εMD ∈ Ioo 0 1)
    (hPFA : qFunc (γ / √((n : ℝ) * (v : ℝ))) ≤ εFA)
    (hPMD : 1 - qFunc ((γ - (n : ℝ)) / √((n : ℝ) * (v : ℝ))) ≤ εMD) :
    qFuncInv εFA - qFuncInv (1 - εMD) ≤ √((n : ℝ) / (v : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hMD' : 1 - εMD ∈ Ioo 0 1 := ⟨by linarith [hMD.2], by linarith [hMD.1]⟩
  have h1 : qFuncInv εFA ≤ γ / √((n : ℝ) * (v : ℝ)) :=
    (PaperLib.InformationTheory.qInv_le_iff_of_mem_Ioo hFA).mpr hPFA
  have h2 : (γ - (n : ℝ)) / √((n : ℝ) * (v : ℝ)) ≤ qFuncInv (1 - εMD) :=
    (PaperLib.InformationTheory.le_qInv_iff_of_mem_Ioo hMD').mpr (by linarith)
  have hsub : γ / √((n : ℝ) * (v : ℝ)) - (γ - (n : ℝ)) / √((n : ℝ) * (v : ℝ)) =
      √((n : ℝ) / (v : ℝ)) := by
    rw [← sub_div, show γ - (γ - (n : ℝ)) = (n : ℝ) by ring,
      Real.sqrt_mul hn_pos.le, Real.sqrt_div hn_pos.le, ← div_div, Real.div_sqrt]
  linarith

/-- **Genie-Aided Blocklength Converse Bound**:
if a genie-aided threshold $\gamma \in \mathbb{R}$ achieves false-alarm probability
$Q(\gamma / \sqrt{n v}) \le \epsilon_{\mathrm{FA}}$ and missed-detection probability
$1 - Q((\gamma - n) / \sqrt{n v}) \le \epsilon_{\mathrm{MD}}$ in the non-degenerate regime
$\epsilon_{\mathrm{FA}}, \epsilon_{\mathrm{MD}} \in (0, 1)$ with
$\epsilon_{\mathrm{FA}} + \epsilon_{\mathrm{MD}} \le 1$, then
$n \ge v \cdot (Q^{-1}(\epsilon_{\mathrm{FA}}) - Q^{-1}(1 - \epsilon_{\mathrm{MD}}))^2$. -/
theorem converse_blocklength_of_corr_test {n : ℕ} (hn : n ≠ 0) {v : ℝ≥0} (hv : v ≠ 0)
    {εFA εMD γ : ℝ} (hFA : εFA ∈ Ioo 0 1) (hMD : εMD ∈ Ioo 0 1) (hsum : εFA + εMD ≤ 1)
    (hPFA : qFunc (γ / √((n : ℝ) * (v : ℝ))) ≤ εFA)
    (hPMD : 1 - qFunc ((γ - (n : ℝ)) / √((n : ℝ) * (v : ℝ))) ≤ εMD) :
    (v : ℝ) * (qFuncInv εFA - qFuncInv (1 - εMD)) ^ 2 ≤ (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hlin := converse_sqrt_blocklength_of_corr_test hn hv hFA hMD hPFA hPMD
  have hnonneg : 0 ≤ qFuncInv εFA - qFuncInv (1 - εMD) :=
    (qFuncInv_sub_qFuncInv_one_sub_nonneg_iff hFA hMD).mpr hsum
  have hsq : (qFuncInv εFA - qFuncInv (1 - εMD)) ^ 2 ≤ (√((n : ℝ) / (v : ℝ))) ^ 2 :=
    pow_le_pow_left₀ hnonneg hlin 2
  rw [Real.sq_sqrt (div_nonneg hn_pos.le hv_pos.le), le_div_iff₀ hv_pos, mul_comm] at hsq
  exact hsq

/-- For any measurable JDD decision rule `rule : JDDDecisionRule n M` on a nonempty BPSK codebook
`C : BPSKCodebook n M` ($0 < M$, $n \ne 0$, $v \ne 0$) satisfying `falseAlarmRate v rule ≤ εFA`
($\epsilon_{\mathrm{FA}} \in (0, 1)$), the missed-detection rate is bounded below by the
Neyman–Pearson genie-aided missed-detection probability at threshold
$\gamma = \sqrt{n v}\,Q^{-1}(\epsilon_{\mathrm{FA}})$:
$1 - Q(Q^{-1}(\epsilon_{\mathrm{FA}}) - \sqrt{n / v}) \le \mathrm{missedDetectionRate}(C, v,
\mathrm{rule})$. -/
theorem missedDetectionRate_ge_genie_of_falseAlarmRate_le {n M : ℕ} (C : BPSKCodebook n M)
    (hM : 0 < M) (hn : n ≠ 0) {v : ℝ≥0} (hv : v ≠ 0) (rule : JDDDecisionRule n M)
    (hmeas : ∀ m : Fin M, MeasurableSet {y | rule y = some m})
    {εFA : ℝ} (hFA : εFA ∈ Ioo 0 1) (hPFA : falseAlarmRate v rule ≤ εFA) :
    1 - qFunc ((√((n : ℝ) * (v : ℝ)) * qFuncInv εFA - (n : ℝ)) / √((n : ℝ) * (v : ℝ))) ≤
      missedDetectionRate C v rule := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsqrt_ne : √((n : ℝ) * (v : ℝ)) ≠ 0 := Real.sqrt_ne_zero'.mpr (mul_pos hn_pos hv_pos)
  let γ : ℝ := √((n : ℝ) * (v : ℝ)) * qFuncInv εFA
  let γ_tilde : ℝ := Real.exp ((2 * γ - (n : ℝ)) / (2 * (v : ℝ)))
  let D : Set (Fin n → ℝ) := {y | rule y ≠ none}
  have hD : MeasurableSet D := measurableSet_ne_none_of_eq_some rule hmeas
  have hD_compl : {y | rule y = none} = Dᶜ := by
    ext y; simp [D]
  have hFA_D : (awgnLaw (idleInput n) v).real D ≤ εFA := by
    rwa [← falseAlarmRate_eq_measureReal_ne_none v rule hmeas]
  have h_each : ∀ m : Fin M,
      1 - qFunc ((γ - (n : ℝ)) / √((n : ℝ) * (v : ℝ))) ≤
        (awgnLaw (C.codewords m) v).real {y | rule y = none} := fun m ↦ by
    have hNP_FA : (awgnLaw (idleInput n) v).real
        {y | γ_tilde < codewordLR (C.codewords m) v y} = εFA := by
      rw [measureReal_codewordLR_gt_idleInput (C.isBPSK m) hn hv γ,
        mul_div_cancel_left₀ _ hsqrt_ne,
        show qFunc (qFuncInv εFA) = εFA from PaperLib.InformationTheory.qFunc_qInv hFA]
    have hNP := neymanPearson_codewordLR_gt (C.codewords m) hv (Real.exp_pos _).le hD
      (hFA_D.trans hNP_FA.symm.le)
    have hcompl_NP : {y | γ_tilde < codewordLR (C.codewords m) v y}ᶜ =
        {y | codewordLR (C.codewords m) v y ≤ γ_tilde} := by
      ext y; simp
    rw [hcompl_NP, measureReal_codewordLR_le_self (C.isBPSK m) hn hv γ, ← hD_compl] at hNP
    exact hNP
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [missedDetectionRate_def, le_div_iff₀ hM_pos]
  calc (1 - qFunc ((γ - (n : ℝ)) / √((n : ℝ) * (v : ℝ)))) * (M : ℝ)
      = ∑ _m : Fin M, (1 - qFunc ((γ - (n : ℝ)) / √((n : ℝ) * (v : ℝ)))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ m : Fin M, (awgnLaw (C.codewords m) v).real {y | rule y = none} :=
        Finset.sum_le_sum fun m _ ↦ h_each m

/-- **Unsquared Linear JDD Converse Bound**:
for any measurable JDD decision rule `rule : JDDDecisionRule n M` on a nonempty BPSK codebook
`C : BPSKCodebook n M` ($0 < M$, $n \ne 0$, $v \ne 0$) achieving `falseAlarmRate v rule ≤ εFA` and
`missedDetectionRate C v rule ≤ εMD` with $\epsilon_{\mathrm{FA}}, \epsilon_{\mathrm{MD}} \in
(0, 1)$, we have
$Q^{-1}(\epsilon_{\mathrm{FA}}) - Q^{-1}(1 - \epsilon_{\mathrm{MD}}) \le \sqrt{n / v}$. -/
theorem converse_sqrt_blocklength {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M)
    (hn : n ≠ 0) {v : ℝ≥0} (hv : v ≠ 0) (rule : JDDDecisionRule n M)
    (hmeas : ∀ m : Fin M, MeasurableSet {y | rule y = some m})
    {εFA εMD : ℝ} (hFA : εFA ∈ Ioo 0 1) (hMD : εMD ∈ Ioo 0 1)
    (hPFA : falseAlarmRate v rule ≤ εFA) (hPMD : missedDetectionRate C v rule ≤ εMD) :
    qFuncInv εFA - qFuncInv (1 - εMD) ≤ √((n : ℝ) / (v : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsqrt_ne : √((n : ℝ) * (v : ℝ)) ≠ 0 := Real.sqrt_ne_zero'.mpr (mul_pos hn_pos hv_pos)
  let γ : ℝ := √((n : ℝ) * (v : ℝ)) * qFuncInv εFA
  have hPFA_γ : qFunc (γ / √((n : ℝ) * (v : ℝ))) ≤ εFA := by
    rw [show γ / √((n : ℝ) * (v : ℝ)) = qFuncInv εFA from mul_div_cancel_left₀ _ hsqrt_ne,
      show qFunc (qFuncInv εFA) = εFA from PaperLib.InformationTheory.qFunc_qInv hFA]
  have hPMD_γ : 1 - qFunc ((γ - (n : ℝ)) / √((n : ℝ) * (v : ℝ))) ≤ εMD :=
    (missedDetectionRate_ge_genie_of_falseAlarmRate_le C hM hn hv rule hmeas hFA hPFA).trans hPMD
  exact converse_sqrt_blocklength_of_corr_test hn hv hFA hMD hPFA_γ hPMD_γ

/-- **General JDD Blocklength Converse Bound** (Theorem 1,
Equation (8) `\label{eq:general_converse_blocklength}`):
for any system with noise variance $v \ne 0$, nonempty BPSK codebook `C : BPSKCodebook n M`
($0 < M$), and measurable JDD decision rule `rule : JDDDecisionRule n M` achieving
$P_{\mathrm{FA}} \le \epsilon_{\mathrm{FA}}$ and $P_{\mathrm{MD}} \le \epsilon_{\mathrm{MD}}$ in
the non-degenerate regime $\epsilon_{\mathrm{FA}}, \epsilon_{\mathrm{MD}} \in (0, 1)$ with
$\epsilon_{\mathrm{FA}} + \epsilon_{\mathrm{MD}} \le 1$, the blocklength $n$ satisfies
$n \ge v \cdot (Q^{-1}(\epsilon_{\mathrm{FA}}) - Q^{-1}(1 - \epsilon_{\mathrm{MD}}))^2$. -/
theorem thm_converse_blocklength {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M)
    {v : ℝ≥0} (hv : v ≠ 0) (rule : JDDDecisionRule n M)
    (hmeas : ∀ m : Fin M, MeasurableSet {y | rule y = some m})
    {εFA εMD : ℝ} (hFA : εFA ∈ Ioo 0 1) (hMD : εMD ∈ Ioo 0 1) (hsum : εFA + εMD ≤ 1)
    (hPFA : falseAlarmRate v rule ≤ εFA) (hPMD : missedDetectionRate C v rule ≤ εMD) :
    (v : ℝ) * (qFuncInv εFA - qFuncInv (1 - εMD)) ^ 2 ≤ (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hcode : ∀ m : Fin M, C.codewords m = idleInput 0 := fun m ↦ by
      ext i; exact Fin.elim0 i
    let D : Set (Fin 0 → ℝ) := {y | rule y ≠ none}
    have hD : MeasurableSet D := measurableSet_ne_none_of_eq_some rule hmeas
    have hFA_eq : falseAlarmRate v rule = (awgnLaw (idleInput 0) v).real D :=
      falseAlarmRate_eq_measureReal_ne_none v rule hmeas
    have hMD_eq : missedDetectionRate C v rule = 1 - (awgnLaw (idleInput 0) v).real D := by
      have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      have hcompl : {y : Fin 0 → ℝ | rule y = none} = Dᶜ := by ext y; simp [D]
      rw [missedDetectionRate_def]
      simp_rw [hcode, hcompl, probReal_compl_eq_one_sub hD, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ hM_ne]
    have hsum_one : εFA + εMD = 1 := by linarith
    have h_eq : 1 - εMD = εFA := by linarith
    simp [h_eq]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    have hlin := converse_sqrt_blocklength C hM hn hv rule hmeas hFA hMD hPFA hPMD
    have hnonneg : 0 ≤ qFuncInv εFA - qFuncInv (1 - εMD) :=
      (qFuncInv_sub_qFuncInv_one_sub_nonneg_iff hFA hMD).mpr hsum
    have hsq : (qFuncInv εFA - qFuncInv (1 - εMD)) ^ 2 ≤ (√((n : ℝ) / (v : ℝ))) ^ 2 :=
      pow_le_pow_left₀ hnonneg hlin 2
    rw [Real.sq_sqrt (div_nonneg hn_pos.le hv_pos.le), le_div_iff₀ hv_pos, mul_comm] at hsq
    exact hsq

/-- **Counterexample to the Squared Blocklength Converse when
$\epsilon_{\mathrm{FA}} + \epsilon_{\mathrm{MD}} > 1$**:
at blocklength $n = 1$, codebook size $M = 1$, noise variance $v = 1$, and error requirements
$\epsilon_{\mathrm{FA}} = \epsilon_{\mathrm{MD}} = Q(-1) \in (1/2, 1)$ (so
$\epsilon_{\mathrm{FA}} + \epsilon_{\mathrm{MD}} > 1$), the all-ones BPSK codebook
`C : BPSKCodebook 1 1` and the DAD decision rule at threshold $\gamma = 1$ achieve
$P_{\mathrm{FA}} = Q(1) \le \epsilon_{\mathrm{FA}}$ and
$P_{\mathrm{MD}} = 1/2 \le \epsilon_{\mathrm{MD}}$, while
$v \cdot (Q^{-1}(\epsilon_{\mathrm{FA}}) - Q^{-1}(1 - \epsilon_{\mathrm{MD}}))^2 = 4 > 1 = n$. -/
theorem not_converse_blocklength_of_one_lt_add :
    ∃ (C : BPSKCodebook 1 1) (rule : JDDDecisionRule 1 1) (εFA εMD : ℝ),
      (∀ m : Fin 1, MeasurableSet {y | rule y = some m}) ∧
      εFA ∈ Ioo 0 1 ∧ εMD ∈ Ioo 0 1 ∧ 1 < εFA + εMD ∧
      falseAlarmRate (1 : ℝ≥0) rule ≤ εFA ∧
      missedDetectionRate C (1 : ℝ≥0) rule ≤ εMD ∧
      ((1 : ℕ) : ℝ) < ((1 : ℝ≥0) : ℝ) * (qFuncInv εFA - qFuncInv (1 - εMD)) ^ 2 := by
  let C : BPSKCodebook 1 1 := BPSKCodebook.ofBinary (fun _ _ ↦ true)
  let dec : (Fin 1 → ℝ) → Fin 1 := fun _ ↦ 0
  let rule : JDDDecisionRule 1 1 := dadDecisionRule C Nat.one_pos dec 1
  let ε : ℝ := qFunc (-1)
  let hmeas_rule : ∀ m : Fin 1, MeasurableSet {y | rule y = some m} := fun m ↦ by
    simp only [rule, dadDecisionRule_eq_some_iff]
    exact (measurableSet_le measurable_const (measurable_dadCorrStat C Nat.one_pos)).inter
      (measurableSet_eq_fun measurable_const measurable_const)
  refine ⟨C, rule, ε, ε, hmeas_rule, PaperLib.InformationTheory.qFunc_mem_Ioo (-1),
    PaperLib.InformationTheory.qFunc_mem_Ioo (-1), ?_, ?_, ?_, ?_⟩
  · have hhalf : (1 / 2 : ℝ) < ε := by
      rw [← PaperLib.InformationTheory.qFunc_zero]
      exact PaperLib.InformationTheory.strictAnti_qFunc (by norm_num : (-1 : ℝ) < 0)
    linarith
  · have hset : {y : Fin 1 → ℝ | rule y ≠ none} = {y : Fin 1 → ℝ | 1 ≤ C.codewords 0 ⬝ᵥ y} := by
      ext y
      simp [rule]
    rw [falseAlarmRate_eq_measureReal_ne_none (1 : ℝ≥0) rule hmeas_rule, hset,
      measureReal_dotProduct_ge_idleInput (C.isBPSK 0) one_ne_zero one_ne_zero 1]
    simp only [Nat.cast_one, NNReal.coe_one, mul_one, Real.sqrt_one, div_one, ε]
    rw [PaperLib.InformationTheory.qFunc_le_iff]
    norm_num
  · have hcorr_eq : ∀ y : Fin 1 → ℝ, dadCorrStat C Nat.one_pos y = C.codewords 0 ⬝ᵥ y := fun y ↦ by
      rw [dadCorrStat_def]
      simp
    rw [missedDetectionRate_def]
    have huniv : (Finset.univ : Finset (Fin 1)) = {0} := rfl
    simp only [huniv, Finset.sum_singleton, Nat.cast_one, div_one, rule,
      dadDecisionRule_eq_none_iff]
    simp_rw [hcorr_eq]
    rw [measureReal_dotProduct_lt_self (C.isBPSK 0) one_ne_zero one_ne_zero 1]
    simp only [Nat.cast_one, NNReal.coe_one, sub_self, mul_one, Real.sqrt_one, zero_div,
      PaperLib.InformationTheory.qFunc_zero, ε]
    have hhalf : (1 / 2 : ℝ) < qFunc (-1) := by
      rw [← PaperLib.InformationTheory.qFunc_zero]
      exact PaperLib.InformationTheory.strictAnti_qFunc (by norm_num : (-1 : ℝ) < 0)
    linarith
  · have h1 : qFuncInv ε = -1 := PaperLib.InformationTheory.qInv_qFunc (-1)
    have h2 : 1 - ε = qFunc 1 := by
      have hneg : ε = 1 - qFunc 1 := PaperLib.InformationTheory.qFunc_neg 1
      linarith
    have h3 : qFuncInv (qFunc 1) = 1 := PaperLib.InformationTheory.qInv_qFunc 1
    rw [h1, h2, h3]
    norm_num

/-- **Genie-Aided SNR Converse Corollary** (Section IV.A):
for blocklength $n \ne 0$, noise standard deviation $\sigma > 0$, and error requirements
$\epsilon_{\mathrm{FA}}, \epsilon_{\mathrm{MD}} \in (0, 1)$ with
$\epsilon_{\mathrm{FA}} + \epsilon_{\mathrm{MD}} \le 1$, if a genie-aided correlation threshold
$\gamma \in \mathbb{R}$ achieves $P_{\mathrm{FA}} \le \epsilon_{\mathrm{FA}}$ and
$P_{\mathrm{MD}} \le \epsilon_{\mathrm{MD}}$ at variance $v = \sigma^2$, then the linear SNR
$E_{\mathrm{S}} / N_0 = 1 / (2\sigma^2)$ satisfies
$\mathrm{snrLinear}(\sigma) \ge (Q^{-1}(\epsilon_{\mathrm{FA}}) - Q^{-1}(1 -
\epsilon_{\mathrm{MD}}))^2 / (2n)$. -/
theorem converse_snrLinear_of_corr_test {n : ℕ} (hn : n ≠ 0) {σ : ℝ} (hσ : 0 < σ)
    {εFA εMD γ : ℝ} (hFA : εFA ∈ Ioo 0 1) (hMD : εMD ∈ Ioo 0 1) (hsum : εFA + εMD ≤ 1)
    (hPFA : qFunc (γ / √((n : ℝ) * σ ^ 2)) ≤ εFA)
    (hPMD : 1 - qFunc ((γ - (n : ℝ)) / √((n : ℝ) * σ ^ 2)) ≤ εMD) :
    (qFuncInv εFA - qFuncInv (1 - εMD)) ^ 2 / (2 * (n : ℝ)) ≤ snrLinear σ := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h
    have : σ ^ 2 = 0 := congrArg NNReal.toReal h
    exact (pow_ne_zero 2 hσ.ne') this
  have hblk := converse_blocklength_of_corr_test hn hv hFA hMD hsum hPFA hPMD
  change σ ^ 2 * (qFuncInv εFA - qFuncInv (1 - εMD)) ^ 2 ≤ (n : ℝ) at hblk
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    positivity
  have hσ_pos : (0 : ℝ) < 2 * σ ^ 2 := by positivity
  rw [snrLinear_def, div_le_div_iff₀ hn_pos hσ_pos]
  linarith

/-- **General JDD SNR Converse Corollary** (Section IV.A):
for any nonempty BPSK codebook `C : BPSKCodebook n M` ($0 < M$, $n \ne 0$), noise standard
deviation $\sigma > 0$, and measurable JDD decision rule `rule : JDDDecisionRule n M` achieving
$P_{\mathrm{FA}} \le \epsilon_{\mathrm{FA}}$ and $P_{\mathrm{MD}} \le \epsilon_{\mathrm{MD}}$ at
variance $v = \sigma^2$ in the regime $\epsilon_{\mathrm{FA}}, \epsilon_{\mathrm{MD}} \in (0, 1)$
with $\epsilon_{\mathrm{FA}} + \epsilon_{\mathrm{MD}} \le 1$, the linear SNR satisfies
$\mathrm{snrLinear}(\sigma) \ge (Q^{-1}(\epsilon_{\mathrm{FA}}) - Q^{-1}(1 -
\epsilon_{\mathrm{MD}}))^2 / (2n)$. -/
theorem converse_snrLinear {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M) (hn : n ≠ 0)
    {σ : ℝ} (hσ : 0 < σ) (rule : JDDDecisionRule n M)
    (hmeas : ∀ m : Fin M, MeasurableSet {y | rule y = some m})
    {εFA εMD : ℝ} (hFA : εFA ∈ Ioo 0 1) (hMD : εMD ∈ Ioo 0 1) (hsum : εFA + εMD ≤ 1)
    (hPFA : falseAlarmRate ⟨σ ^ 2, sq_nonneg σ⟩ rule ≤ εFA)
    (hPMD : missedDetectionRate C ⟨σ ^ 2, sq_nonneg σ⟩ rule ≤ εMD) :
    (qFuncInv εFA - qFuncInv (1 - εMD)) ^ 2 / (2 * (n : ℝ)) ≤ snrLinear σ := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h
    have : σ ^ 2 = 0 := congrArg NNReal.toReal h
    exact (pow_ne_zero 2 hσ.ne') this
  have hblk := thm_converse_blocklength C hM hv rule hmeas hFA hMD hsum hPFA hPMD
  change σ ^ 2 * (qFuncInv εFA - qFuncInv (1 - εMD)) ^ 2 ≤ (n : ℝ) at hblk
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    positivity
  have hσ_pos : (0 : ℝ) < 2 * σ ^ 2 := by positivity
  rw [snrLinear_def, div_le_div_iff₀ hn_pos hσ_pos]
  linarith

end Papers.arxiv_2409_01119
