module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolò Dal Fabbro, Arman Adibi, H. Vincent
   Poor, Sanjeev R. Kulkarni, Aritra Mitra, George J. Pappas, "DASA: Delay-Adaptive Multi-Agent
   Stochastic Approximation", arXiv:2403.17247 (v1), https://arxiv.org/abs/2403.17247. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_17247.Defs
public import Papers.arxiv_2403_17247.MarkovProperties
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Update-Direction Second Moment and Iterate Drift Bounds for `DASA`

Formalizes the elementary inequalities (`\label{eq:basics}`) and Lemmas 2, 3, and 4
(`\label{lemma:boundvk}`, `\label{lemma:drift}`, and `\label{eq:boundsGrouped}`) of Dal Fabbro et
al. (`arXiv:2403.17247v1`).

## Main declarations

* `Papers.«arxiv-2403.17247».young_inner_le`, `Papers.«arxiv-2403.17247».sum_norm_sq_le`,
  `Papers.«arxiv-2403.17247».norm_add_two_sq_le`, `Papers.«arxiv-2403.17247».norm_add_three_sq_le`:
  elementary Hilbert-space Young and Cauchy–Schwarz norm-square inequalities (`\label{eq:basics}`).
* `Papers.«arxiv-2403.17247».iterError`, `Papers.«arxiv-2403.17247».driftError`,
  `Papers.«arxiv-2403.17247».dasaNoiseConstant`, `Papers.«arxiv-2403.17247».dasaDriftConstant`:
  tracking error $\delta_k = \|\boldsymbol{\theta}_k - \boldsymbol{\theta}^*\|$, multi-step drift
  $\delta_{k,h} = \|\boldsymbol{\theta}_k - \boldsymbol{\theta}_{k-h}\|$, and noise/drift
  constants $D$ and $B_{\tau_{\mathrm{mix}}}$.
* `Papers.«arxiv-2403.17247».integral_norm_sum_fixed_set_sq_le`: cross-agent variance reduction
  for independent mixing streams over a fixed quorum $S$ of size $M = \lceil N / 2 \rceil$.
* `Papers.«arxiv-2403.17247».bound_vk_sq`: Lemma 2 (`\label{lemma:boundvk}`), bounding
  $\mathbb{E}[\|\mathbf{v}_k\|^2] \le 12 L^2 \mathbb{E}[\delta_k^2] + D$.
* `Papers.«arxiv-2403.17247».iterated_past_iterate_bound`,
  `Papers.«arxiv-2403.17247».drift_sq_bound`: Lemma 3 (`\label{lemma:drift}`), bounding
  $\mathbb{E}[\delta_{k,\tau_{\mathrm{mix}}}^2] \le 96 \alpha^2 \tau_{\mathrm{mix}}^2 L^2
  \mathbb{E}[\delta_k^2] + B_{\tau_{\mathrm{mix}}}$.
* `Papers.«arxiv-2403.17247».bounds_grouped`: Lemma 4 (`\label{eq:boundsGrouped}`), bounding
  $\mathbb{E}[\delta_{k-\tilde{\tau},\tau_{\mathrm{mix}}}^2]$,
  $\mathbb{E}[\delta_{k,\tau_{\mathrm{mix}}+\tilde{\tau}}^2]$, and
  $\mathbb{E}[\delta_{k-\tau_{\mathrm{mix}}-\tilde{\tau}}^2]$ for any active delay
  $\tilde{\tau}(\omega) \le \tau_{\max}$.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal InnerProductSpace

namespace Papers.arxiv_2403_17247

/-! ### Elementary Hilbert-Space Inequalities (`\label{eq:basics}`) -/
/-- Equation (13a), `\label{eq:basics}`: weighted Young inequality for the real inner product,
$\langle u, v \rangle \le \frac{1}{2}(c \|u\|^2 + \|v\|^2 / c)$ for any $c > 0$. -/
lemma young_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) {c : ℝ} (hc : 0 < c) :
    ⟪u, v⟫_ℝ ≤ (1 / 2 : ℝ) * (c * ‖u‖ ^ 2 + ‖v‖ ^ 2 / c) := by
  have h1 : ⟪u, v⟫_ℝ ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
  have hsq : 0 ≤ (c * ‖u‖ - ‖v‖) ^ 2 := sq_nonneg _
  have h2 : ‖u‖ * ‖v‖ ≤ (1 / 2 : ℝ) * (c * ‖u‖ ^ 2 + ‖v‖ ^ 2 / c) := by
    have hexp : 2 * c * (‖u‖ * ‖v‖) ≤ c * (c * ‖u‖ ^ 2) + ‖v‖ ^ 2 := by nlinarith
    have hdiv : ‖u‖ * ‖v‖ ≤ (c * (c * ‖u‖ ^ 2) + ‖v‖ ^ 2) / (2 * c) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    calc
      ‖u‖ * ‖v‖ ≤ (c * (c * ‖u‖ ^ 2) + ‖v‖ ^ 2) / (2 * c) := hdiv
      _ = (1 / 2 : ℝ) * (c * ‖u‖ ^ 2 + ‖v‖ ^ 2 / c) := by field_simp
  exact le_trans h1 h2

/-- Equation (13b), `\label{eq:basics}`: finite-sum Cauchy–Schwarz norm-square bound
$\|\sum_{i \in S} f_i\|^2 \le |S| \sum_{i \in S} \|f_i\|^2$. -/
lemma sum_norm_sq_le {ι E : Type*} [NormedAddCommGroup E] (s : Finset ι) (f : ι → E) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  classical
  have hreal : ∀ t : Finset ι, (∑ i ∈ t, ‖f i‖) ^ 2 ≤ (t.card : ℝ) * ∑ i ∈ t, ‖f i‖ ^ 2 := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one,
        Finset.sum_insert ha]
      have hcross : 2 * ‖f a‖ * ∑ i ∈ t, ‖f i‖ ≤
          (t.card : ℝ) * ‖f a‖ ^ 2 + ∑ i ∈ t, ‖f i‖ ^ 2 := by
        calc
          2 * ‖f a‖ * ∑ i ∈ t, ‖f i‖ = ∑ i ∈ t, 2 * ‖f a‖ * ‖f i‖ := Finset.mul_sum _ _ _
          _ ≤ ∑ i ∈ t, (‖f a‖ ^ 2 + ‖f i‖ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (‖f a‖ - ‖f i‖)]
          _ = (t.card : ℝ) * ‖f a‖ ^ 2 + ∑ i ∈ t, ‖f i‖ ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      nlinarith
  have htri : ‖∑ i ∈ s, f i‖ ≤ ∑ i ∈ s, ‖f i‖ := norm_sum_le s f
  have hsq : ‖∑ i ∈ s, f i‖ ^ 2 ≤ (∑ i ∈ s, ‖f i‖) ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Finset.sum_nonneg
      fun _ _ ↦ norm_nonneg _)]; exact htri)
  exact le_trans hsq (hreal s)

/-- Two-term squared triangle inequality $\|u + v\|^2 \le 2(\|u\|^2 + \|v\|^2)$. -/
lemma norm_add_two_sq_le {E : Type*} [NormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  let f : Fin 2 → E := ![u, v]
  have hsum : ∑ i : Fin 2, f i = u + v := by simp [Fin.sum_univ_two, f]
  have hsq : ∑ i : Fin 2, ‖f i‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by simp [Fin.sum_univ_two, f]
  have h := sum_norm_sq_le (Finset.univ : Finset (Fin 2)) f
  rw [hsum, hsq, Finset.card_univ, Fintype.card_fin] at h
  norm_num at h
  exact h

/-- Three-term squared triangle inequality $\|u + v + w\|^2 \le 3(\|u\|^2 + \|v\|^2 + \|w\|^2)$. -/
lemma norm_add_three_sq_le {E : Type*} [NormedAddCommGroup E] (u v w : E) :
    ‖u + v + w‖ ^ 2 ≤ 3 * (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  let f : Fin 3 → E := ![u, v, w]
  have hsum : ∑ i : Fin 3, f i = u + v + w := by simp [Fin.sum_univ_three, f, add_assoc]
  have hsq : ∑ i : Fin 3, ‖f i‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
    simp [Fin.sum_univ_three, f, add_assoc]
  have h := sum_norm_sq_le (Finset.univ : Finset (Fin 3)) f
  rw [hsum, hsq, Finset.card_univ, Fintype.card_fin] at h
  norm_num at h
  exact h

/-! ### Error Notation and Variance/Drift Constants -/
/-- Tracking error $\delta_k = \|\boldsymbol{\theta}_k - \boldsymbol{\theta}^*\|$
(`\label{sec:analysis}`). -/
def iterError {E : Type*} [SeminormedAddCommGroup E] (θ : ℤ → E) (θStar : E) (k : ℤ) : ℝ :=
  ‖θ k - θStar‖

lemma iterError_def {E : Type*} [SeminormedAddCommGroup E] (θ : ℤ → E) (θStar : E) (k : ℤ) :
    iterError θ θStar k = ‖θ k - θStar‖ := by
  unfold iterError; rfl

lemma iterError_nonneg {E : Type*} [SeminormedAddCommGroup E] (θ : ℤ → E) (θStar : E) (k : ℤ) :
    0 ≤ iterError θ θStar k := norm_nonneg _

/-- Multi-step iterate drift $\delta_{k,h} = \|\boldsymbol{\theta}_k - \boldsymbol{\theta}_{k-h}\|$
(`\label{sec:proof}`, eq. 12). -/
def driftError {E : Type*} [SeminormedAddCommGroup E] (θ : ℤ → E) (k h : ℤ) : ℝ :=
  ‖θ k - θ (k - h)‖

lemma driftError_def {E : Type*} [SeminormedAddCommGroup E] (θ : ℤ → E) (k h : ℤ) :
    driftError θ k h = ‖θ k - θ (k - h)‖ := by
  unfold driftError; rfl

lemma driftError_nonneg {E : Type*} [SeminormedAddCommGroup E] (θ : ℤ → E) (k h : ℤ) :
    0 ≤ driftError θ k h := norm_nonneg _

/-- Noise floor constant $D = \frac{48 L^2 \sigma^2}{N} + 48 \alpha^4 \sigma^2 + 12 L^2 \epsilon^2$
from Lemma 2 (`\label{lemma:boundvk}`, eq. 16), including the $1/N$ multi-agent variance-reduction
factor. -/
noncomputable def dasaNoiseConstant (L σ α : ℝ) (N : ℕ) : ℝ :=
  48 * L ^ 2 * σ ^ 2 / (N : ℝ) + 48 * α ^ 4 * σ ^ 2 + 12 * L ^ 2 * dasaThreshold α N ^ 2

lemma dasaNoiseConstant_def (L σ α : ℝ) (N : ℕ) :
    dasaNoiseConstant L σ α N =
      48 * L ^ 2 * σ ^ 2 / (N : ℝ) + 48 * α ^ 4 * σ ^ 2 + 12 * L ^ 2 * dasaThreshold α N ^ 2 := by
  unfold dasaNoiseConstant; rfl

lemma dasaNoiseConstant_nonneg (L σ α : ℝ) (N : ℕ) : 0 ≤ dasaNoiseConstant L σ α N := by
  unfold dasaNoiseConstant
  positivity

/-- Pathwise noise floor constant $D_{\mathrm{gen}} = 48 L^2 \sigma^2 + 12 L^2 \epsilon^2$
holding uniformly over arbitrary random active quorums $\mathcal{I}_k(\omega)$ without a
fixed-quorum assumption. -/
noncomputable def dasaNoiseConstantGeneral (L σ α : ℝ) (N : ℕ) : ℝ :=
  48 * L ^ 2 * σ ^ 2 + 12 * L ^ 2 * dasaThreshold α N ^ 2

lemma dasaNoiseConstantGeneral_def (L σ α : ℝ) (N : ℕ) :
    dasaNoiseConstantGeneral L σ α N =
      48 * L ^ 2 * σ ^ 2 + 12 * L ^ 2 * dasaThreshold α N ^ 2 := by
  unfold dasaNoiseConstantGeneral; rfl

lemma dasaNoiseConstantGeneral_nonneg (L σ α : ℝ) (N : ℕ) :
    0 ≤ dasaNoiseConstantGeneral L σ α N := by
  unfold dasaNoiseConstantGeneral
  positivity

/-- Drift floor constant $B_{\tau_{\mathrm{mix}}} = 24 \alpha^2 \tau_{\mathrm{mix}}^2 D$ from
Lemma 3 (`\label{lemma:drift}`, eq. 19), incorporating the $1/N$ factor in $D$. -/
noncomputable def dasaDriftConstant (L σ α : ℝ) (N τMix : ℕ) : ℝ :=
  24 * α ^ 2 * (τMix : ℝ) ^ 2 * dasaNoiseConstant L σ α N

lemma dasaDriftConstant_def (L σ α : ℝ) (N τMix : ℕ) :
    dasaDriftConstant L σ α N τMix =
      24 * α ^ 2 * (τMix : ℝ) ^ 2 * dasaNoiseConstant L σ α N := by
  unfold dasaDriftConstant; rfl

lemma dasaDriftConstant_nonneg (L σ α : ℝ) (N τMix : ℕ) :
    0 ≤ dasaDriftConstant L σ α N τMix := by
  unfold dasaDriftConstant
  have hD := dasaNoiseConstant_nonneg L σ α N
  positivity

/-- Pathwise drift floor constant $B_{\tau_{\mathrm{mix}},\mathrm{gen}} =
24 \alpha^2 \tau_{\mathrm{mix}}^2 D_{\mathrm{gen}}$ for arbitrary random active quorums. -/
noncomputable def dasaDriftConstantGeneral (L σ α : ℝ) (N τMix : ℕ) : ℝ :=
  24 * α ^ 2 * (τMix : ℝ) ^ 2 * dasaNoiseConstantGeneral L σ α N

lemma dasaDriftConstantGeneral_def (L σ α : ℝ) (N τMix : ℕ) :
    dasaDriftConstantGeneral L σ α N τMix =
      24 * α ^ 2 * (τMix : ℝ) ^ 2 * dasaNoiseConstantGeneral L σ α N := by
  unfold dasaDriftConstantGeneral; rfl

lemma dasaDriftConstantGeneral_nonneg (L σ α : ℝ) (N τMix : ℕ) :
    0 ≤ dasaDriftConstantGeneral L σ α N τMix := by
  unfold dasaDriftConstantGeneral
  have hD := dasaNoiseConstantGeneral_nonneg L σ α N
  positivity

/-- Piecewise measurability and integrability for a `ℕ`-valued random index bounded by `τMax`. -/
lemma integrable_piecewise_nat {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {τTilde : Ω → ℕ} (hτ_meas : Measurable[m] τTilde)
    {τMax : ℕ} (hτ_le : ∀ ω, τTilde ω ≤ τMax)
    (F : ℕ → Ω → ℝ) (hF_int : ∀ d ≤ τMax, Integrable (F d) P) :
    Integrable (fun ω ↦ F (τTilde ω) ω) P := by
  have heq : (fun ω ↦ F (τTilde ω) ω) =
      fun ω ↦ ∑ d ∈ Finset.range (τMax + 1), {ω' | τTilde ω' = d}.indicator (F d) ω := by
    ext ω
    rw [Finset.sum_eq_single (τTilde ω)]
    · simp
    · intro d _ hd
      exact Set.indicator_of_notMem (by simp [Ne.symm hd]) _
    · intro hnotmem
      exfalso
      apply hnotmem
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hτ_le ω))
  rw [heq]
  have hsum_int : ∀ s : Finset ℕ,
      (∀ d ∈ s, Integrable ({ω' | τTilde ω' = d}.indicator (F d)) P) →
      Integrable (fun ω ↦ ∑ d ∈ s, {ω' | τTilde ω' = d}.indicator (F d) ω) P := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hs
      simp only [Finset.sum_insert ha]
      exact (hs a (Finset.mem_insert_self a s)).add
        (ih fun d hd ↦ hs d (Finset.mem_insert_of_mem hd))
  refine hsum_int (Finset.range (τMax + 1)) fun d hd ↦ ?_
  have hd_le : d ≤ τMax := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  have hset : MeasurableSet[mΩ] {ω | τTilde ω = d} :=
    hm (τTilde ⁻¹' {d}) (hτ_meas (MeasurableSet.singleton d))
  exact (hF_int d hd_le).indicator hset

/-! ### Fixed-Subset Cross-Agent Variance Reduction -/
/-- Cross-agent variance reduction over any deterministic subset $S \subseteq \{1, \dots, N\}$ for
pairwise independent random vectors $X_1, \dots, X_N$ bounded by $B$ with mean norms at most
$\eta$: $\mathbb{E}[\|\sum_{i \in S} X_i\|^2] \le |S| B^2 + |S|^2 \eta^2$. -/
theorem integral_norm_sum_fixed_set_sq_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] {N : ℕ} (S : Finset (Fin N))
    (X : Fin N → Ω → E) {B η : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η)
    (hmeas : ∀ i, AEStronglyMeasurable (X i) P)
    (hbdd : ∀ i ω, ‖X i ω‖ ≤ B)
    (hind : ∀ i j, i ≠ j → IndepFun (X i) (X j) P)
    (hmean : ∀ i, ‖∫ ω, X i ω ∂P‖ ≤ η) :
    ∫ ω, ‖∑ i ∈ S, X i ω‖ ^ 2 ∂P ≤ (S.card : ℝ) * B ^ 2 + (S.card : ℝ) ^ 2 * η ^ 2 := by
  have hint_X : ∀ i, Integrable (X i) P := fun i ↦
    ⟨hmeas i, .of_bounded (Eventually.of_forall (hbdd i))⟩
  have hint_sq : ∀ i, Integrable (fun ω ↦ ‖X i ω‖ ^ 2) P := fun i ↦
    ⟨(hmeas i).norm.pow 2, .of_bounded (C := B ^ 2) (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hB]; exact hbdd i ω))⟩
  have hint_inner : ∀ i j, Integrable (fun ω ↦ ⟪X i ω, X j ω⟫_ℝ) P := fun i j ↦
    ⟨(hmeas i).inner (hmeas j), .of_bounded (C := B ^ 2) (Eventually.of_forall fun ω ↦ by
      have h1 : |⟪X i ω, X j ω⟫_ℝ| ≤ ‖X i ω‖ * ‖X j ω‖ := abs_real_inner_le_norm _ _
      rw [Real.norm_eq_abs]
      calc
        |⟪X i ω, X j ω⟫_ℝ| ≤ ‖X i ω‖ * ‖X j ω‖ := h1
        _ ≤ B * ‖X j ω‖ := mul_le_mul_of_nonneg_right (hbdd i ω) (norm_nonneg _)
        _ ≤ B * B := mul_le_mul_of_nonneg_left (hbdd j ω) hB
        _ = B ^ 2 := by ring)⟩
  have hint_sum : ∀ (t : Finset (Fin N)) (f : Fin N → Ω → ℝ),
      (∀ i ∈ t, Integrable (f i) P) → Integrable (fun ω ↦ ∑ i ∈ t, f i ω) P := by
    intro t f hf
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  have hint_eq_sum : ∀ (t : Finset (Fin N)) (f : Fin N → Ω → ℝ),
      (∀ i ∈ t, Integrable (f i) P) → ∫ ω, ∑ i ∈ t, f i ω ∂P = ∑ i ∈ t, ∫ ω, f i ω ∂P := by
    intro t f hf
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a t))
        (hint_sum t f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
  have hexpand : ∀ ω, ‖∑ i ∈ S, X i ω‖ ^ 2 =
      ∑ i ∈ S, ‖X i ω‖ ^ 2 + ∑ i ∈ S, ∑ j ∈ S.erase i, ⟪X i ω, X j ω⟫_ℝ := by
    intro ω
    have hsum_left : ⟪∑ i ∈ S, X i ω, ∑ j ∈ S, X j ω⟫_ℝ =
        ∑ i ∈ S, ⟪X i ω, ∑ j ∈ S, X j ω⟫_ℝ :=
      sum_inner (𝕜 := ℝ) (s := S) (fun i ↦ X i ω) (∑ j ∈ S, X j ω)
    rw [← real_inner_self_eq_norm_sq, hsum_left, ← Finset.sum_add_distrib]
    refine Finset.sum_congr (M := ℝ) rfl fun i hi ↦ ?_
    have hinner_i : ⟪X i ω, ∑ j ∈ S, X j ω⟫_ℝ = ∑ j ∈ S, ⟪X i ω, X j ω⟫_ℝ := by
      rw [← real_inner_comm (X i ω) (∑ j ∈ S, X j ω),
        sum_inner (𝕜 := ℝ) (s := S) (fun j ↦ X j ω) (X i ω)]
      refine Finset.sum_congr (M := ℝ) rfl fun j _ ↦ real_inner_comm (X i ω) (X j ω)
    rw [hinner_i, ← Finset.add_sum_erase S (fun j : Fin N ↦ ⟪X i ω, X j ω⟫_ℝ) hi,
      real_inner_self_eq_norm_sq]
  simp_rw [hexpand]
  rw [integral_add
    (hint_sum S (fun i ω ↦ ‖X i ω‖ ^ 2) fun i _ ↦ hint_sq i)
    (hint_sum S (fun i ω ↦ ∑ j ∈ S.erase i, ⟪X i ω, X j ω⟫_ℝ)
      fun i _ ↦ hint_sum _ _ fun j _ ↦ hint_inner i j)]
  rw [hint_eq_sum S (fun i ω ↦ ‖X i ω‖ ^ 2) fun i _ ↦ hint_sq i]
  have hdiag : ∑ i ∈ S, ∫ ω, ‖X i ω‖ ^ 2 ∂P ≤ (S.card : ℝ) * B ^ 2 := by
    calc
      ∑ i ∈ S, ∫ ω, ‖X i ω‖ ^ 2 ∂P ≤ ∑ _i ∈ S, B ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hle := integral_mono (hint_sq i) (integrable_const (B ^ 2)) fun ω ↦
          sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hB]; exact hbdd i ω)
        simpa using hle
      _ = (S.card : ℝ) * B ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  have hoff : ∫ ω, ∑ i ∈ S, ∑ j ∈ S.erase i, ⟪X i ω, X j ω⟫_ℝ ∂P ≤
      (S.card : ℝ) ^ 2 * η ^ 2 := by
    rw [hint_eq_sum S (fun i ω ↦ ∑ j ∈ S.erase i, ⟪X i ω, X j ω⟫_ℝ)
      fun i _ ↦ hint_sum _ _ fun j _ ↦ hint_inner i j]
    calc
      ∑ i ∈ S, ∫ ω, ∑ j ∈ S.erase i, ⟪X i ω, X j ω⟫_ℝ ∂P
          = ∑ i ∈ S, ∑ j ∈ S.erase i, ∫ ω, ⟪X i ω, X j ω⟫_ℝ ∂P := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            exact hint_eq_sum _ _ fun j _ ↦ hint_inner i j
      _ ≤ ∑ i ∈ S, ∑ _j ∈ S.erase i, η ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
            have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
            have hbilin : ∫ ω, ⟪X i ω, X j ω⟫_ℝ ∂P = ⟪∫ x, X i x ∂P, ∫ x, X j x ∂P⟫_ℝ :=
              (hind i j hne).integral_bilin (hint_X i) (hint_X j) (innerSL ℝ)
            rw [hbilin]
            calc
              ⟪∫ ω, X i ω ∂P, ∫ ω, X j ω ∂P⟫_ℝ ≤ ‖∫ ω, X i ω ∂P‖ * ‖∫ ω, X j ω ∂P‖ :=
                real_inner_le_norm _ _
              _ ≤ η * ‖∫ ω, X j ω ∂P‖ :=
                mul_le_mul_of_nonneg_right (hmean i) (norm_nonneg _)
              _ ≤ η * η := mul_le_mul_of_nonneg_left (hmean j) hη
              _ = η ^ 2 := by ring
      _ ≤ (S.card : ℝ) ^ 2 * η ^ 2 := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            have hcard_erase : ∀ i ∈ S, ((S.erase i).card : ℝ) ≤ (S.card : ℝ) := fun i _ ↦
              Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset i S))
            calc
              ∑ i ∈ S, ((S.erase i).card : ℝ) * η ^ 2
                  ≤ ∑ _i ∈ S, (S.card : ℝ) * η ^ 2 :=
                    Finset.sum_le_sum fun i hi ↦
                      mul_le_mul_of_nonneg_right (hcard_erase i hi) (sq_nonneg η)
              _ = (S.card : ℝ) * ((S.card : ℝ) * η ^ 2) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
              _ = (S.card : ℝ) ^ 2 * η ^ 2 := by ring
  linarith

/-- Mean norm bound from `HasOperatorMixingTime`: if $\bar{\mathbf{g}}(\boldsymbol{\theta}^*) = 0$
and the chain has mixing time $\tau_{\mathrm{mix}}$, then
$\|\mathbb{E}[\mathbf{g}(\boldsymbol{\theta}^*, o_{i, t})]\| \le
\alpha^2(\|\boldsymbol{\theta}^*\| + \sigma)$ for all $t \in \mathbb{Z}$. -/
lemma norm_integral_operator_at_root_le {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {g : E → 𝒪 → E} {gbar : E → E} {θStar : E} (hroot : gbar θStar = 0)
    {N : ℕ} (o : Fin N → ℤ → Ω → 𝒪) (mObs : Fin N → ℤ → MeasurableSpace Ω)
    {α σ : ℝ} {τMix : ℕ} (hmix : HasOperatorMixingTime P g gbar o mObs α σ τMix)
    (i : Fin N) (t : ℤ) :
    ‖∫ ω, g θStar (o i t ω) ∂P‖ ≤ α ^ 2 * (‖θStar‖ + σ) := by
  by_cases ht : (τMix : ℤ) ≤ t
  · have h1 := hmix.mixing θStar i t (t - (τMix : ℤ)) (by omega) (by omega)
    have hce : ∫ ω, P[fun ω' ↦ g θStar (o i t ω') | mObs i (t - (τMix : ℤ))] ω ∂P =
        ∫ ω, g θStar (o i t ω) ∂P :=
      integral_condExp (hmix.meas_le i (t - (τMix : ℤ)))
    have hce_int : Integrable (P[fun ω' ↦ g θStar (o i t ω') | mObs i (t - (τMix : ℤ))]) P :=
      integrable_condExp
    rw [← hce]
    calc
      ‖∫ ω, P[fun ω' ↦ g θStar (o i t ω') | mObs i (t - (τMix : ℤ))] ω ∂P‖
          ≤ ∫ ω, ‖P[fun ω' ↦ g θStar (o i t ω') | mObs i (t - (τMix : ℤ))] ω‖ ∂P :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ _ω, α ^ 2 * (‖θStar‖ + σ) ∂P := by
            refine integral_mono_ae hce_int.norm (integrable_const _) ?_
            filter_upwards [h1] with ω hω
            simpa [hroot] using hω
      _ = α ^ 2 * (‖θStar‖ + σ) := by simp
  · push Not at ht
    have h1 := hmix.mixing_init θStar i t ht
    have hce : ∫ ω, P[fun ω' ↦ g θStar (o i t ω') | mObs i 0] ω ∂P =
        ∫ ω, g θStar (o i t ω) ∂P :=
      integral_condExp (hmix.meas_le i 0)
    have hce_int : Integrable (P[fun ω' ↦ g θStar (o i t ω') | mObs i 0]) P :=
      integrable_condExp
    rw [← hce]
    calc
      ‖∫ ω, P[fun ω' ↦ g θStar (o i t ω') | mObs i 0] ω ∂P‖
          ≤ ∫ ω, ‖P[fun ω' ↦ g θStar (o i t ω') | mObs i 0] ω‖ ∂P :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ _ω, α ^ 2 * (‖θStar‖ + σ) ∂P := by
            refine integral_mono_ae hce_int.norm (integrable_const _) ?_
            filter_upwards [h1] with ω hω
            simpa [hroot] using hω
      _ = α ^ 2 * (‖θStar‖ + σ) := by simp

/-! ### Lemma 2 (`\label{lemma:boundvk}`): Bound on $\mathbb{E}[\|\mathbf{v}_k\|^2]$ -/
/-- Pathwise three-way decomposition of $\|\mathbf{v}_k\|^2$ into $V_1, V_2, V_3$
(`\label{eq:vkBound}`, eq. 17). -/
lemma pathwise_vk_norm_sq_le {E 𝒪 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (hN : 1 ≤ N) {g : E → 𝒪 → E} {L σ α : ℝ}
    (hg : IsLipschitzNoisyOperator g L σ) (θ : ℤ → E) (o : Fin N → ℤ → 𝒪)
    (τ : Fin N → ℕ → ℕ) (θStar : E) (k : ℕ) :
    ‖dasaDirection hN g α θ o τ k‖ ^ 2 ≤
      12 * L ^ 2 * iterError θ θStar k ^ 2 +
        (12 / (N : ℝ) ^ 2) *
          ‖∑ i ∈ dasaActiveSet N (stalenessVec θ τ k),
            g θStar (o i ((k : ℤ) - (τ i k : ℤ)))‖ ^ 2 +
        12 * L ^ 2 * dasaThreshold α N ^ 2 := by
  set d := stalenessVec θ τ k
  by_cases hact : dasaIndicator hN (dasaThreshold α N) d = 1
  · rw [dasaDirection_of_indicator_eq_one hN g α θ o τ k hact]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast, mul_pow, inv_pow]
    set I := dasaActiveSet N d
    have hcard : I.card = dasaQuota N := card_dasaActiveSet hN d
    have hM_pos : (0 : ℝ) < dasaQuota N :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by have := dasaQuota_pos hN; omega))
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hM_ge : (N : ℝ) / 2 ≤ dasaQuota N := by
      have : (N : ℝ) ≤ 2 * (dasaQuota N : ℝ) := by exact_mod_cast two_mul_dasaQuota_ge N
      linarith
    have hinv_le : ((dasaQuota N : ℝ) ^ 2)⁻¹ ≤ 4 / (N : ℝ) ^ 2 := by
      have h1 : 1 ≤ (4 / (N : ℝ) ^ 2) * (dasaQuota N : ℝ) ^ 2 := by
        have hNsq : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
        have hnum : (N : ℝ) ^ 2 ≤ 4 * (dasaQuota N : ℝ) ^ 2 := by nlinarith
        have hdiv : (N : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ (4 * (dasaQuota N : ℝ) ^ 2) / (N : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hnum (le_of_lt hNsq)
        rw [div_self (ne_of_gt hNsq)] at hdiv
        calc
          1 ≤ (4 * (dasaQuota N : ℝ) ^ 2) / (N : ℝ) ^ 2 := hdiv
          _ = (4 / (N : ℝ) ^ 2) * (dasaQuota N : ℝ) ^ 2 := by ring
      have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ ((dasaQuota N : ℝ) ^ 2)⁻¹)
      have hMne : (dasaQuota N : ℝ) ^ 2 ≠ 0 := by positivity
      calc
        ((dasaQuota N : ℝ) ^ 2)⁻¹ = 1 * ((dasaQuota N : ℝ) ^ 2)⁻¹ := by ring
        _ ≤ (4 / (N : ℝ) ^ 2) * (dasaQuota N : ℝ) ^ 2 * ((dasaQuota N : ℝ) ^ 2)⁻¹ := hmul
        _ = 4 / (N : ℝ) ^ 2 := by field_simp
    have hsplit : ∑ i ∈ I, g (θ ((k : ℤ) - (τ i k : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ))) =
        (∑ i ∈ I, (g (θ k) (o i ((k : ℤ) - (τ i k : ℤ))) -
          g θStar (o i ((k : ℤ) - (τ i k : ℤ))))) +
        (∑ i ∈ I, g θStar (o i ((k : ℤ) - (τ i k : ℤ)))) +
        (∑ i ∈ I, (g (θ ((k : ℤ) - (τ i k : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ))) -
          g (θ k) (o i ((k : ℤ) - (τ i k : ℤ))))) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      abel
    have hV1 : ‖∑ i ∈ I, (g (θ k) (o i ((k : ℤ) - (τ i k : ℤ))) -
        g θStar (o i ((k : ℤ) - (τ i k : ℤ))))‖ ^ 2 ≤
        (dasaQuota N : ℝ) ^ 2 * L ^ 2 * iterError θ θStar k ^ 2 := by
      calc
        _ ≤ (I.card : ℝ) * ∑ i ∈ I, ‖g (θ k) (o i ((k : ℤ) - (τ i k : ℤ))) -
            g θStar (o i ((k : ℤ) - (τ i k : ℤ)))‖ ^ 2 := sum_norm_sq_le I _
        _ ≤ (I.card : ℝ) * ∑ _i ∈ I, (L * iterError θ θStar k) ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg _)
            have hlip := hg.lip (θ k) θStar (o i ((k : ℤ) - (τ i k : ℤ)))
            rw [iterError_def]
            exact sq_le_sq.mpr (by
              rw [abs_of_nonneg (norm_nonneg _),
                abs_of_nonneg (mul_nonneg (le_of_lt hg.L_pos) (norm_nonneg _))]
              exact hlip)
        _ = (dasaQuota N : ℝ) ^ 2 * L ^ 2 * iterError θ θStar k ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
            ring
    have hV3 : ‖∑ i ∈ I, (g (θ ((k : ℤ) - (τ i k : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ))) -
        g (θ k) (o i ((k : ℤ) - (τ i k : ℤ))))‖ ^ 2 ≤
        (dasaQuota N : ℝ) ^ 2 * L ^ 2 * dasaThreshold α N ^ 2 := by
      calc
        _ ≤ (I.card : ℝ) * ∑ i ∈ I,
            ‖g (θ ((k : ℤ) - (τ i k : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ))) -
              g (θ k) (o i ((k : ℤ) - (τ i k : ℤ)))‖ ^ 2 := sum_norm_sq_le I _
        _ ≤ (I.card : ℝ) * ∑ _i ∈ I, (L * dasaThreshold α N) ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) (Nat.cast_nonneg _)
            have hlip := hg.lip (θ ((k : ℤ) - (τ i k : ℤ))) (θ k) (o i ((k : ℤ) - (τ i k : ℤ)))
            have hst := staleness_le_threshold_of_mem_activeSet hN θ τ α k hact hi
            rw [stalenessVec_apply] at hst
            have hbound : ‖g (θ ((k : ℤ) - (τ i k : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ))) -
                g (θ k) (o i ((k : ℤ) - (τ i k : ℤ)))‖ ≤ L * dasaThreshold α N :=
              le_trans hlip (mul_le_mul_of_nonneg_left hst (le_of_lt hg.L_pos))
            exact sq_le_sq.mpr (by
              rw [abs_of_nonneg (norm_nonneg _),
                abs_of_nonneg (mul_nonneg (le_of_lt hg.L_pos) (le_trans (norm_nonneg _) hst))]
              exact hbound)
        _ = (dasaQuota N : ℝ) ^ 2 * L ^ 2 * dasaThreshold α N ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
            ring
    have htri := norm_add_three_sq_le
      (∑ i ∈ I, (g (θ k) (o i ((k : ℤ) - (τ i k : ℤ))) -
        g θStar (o i ((k : ℤ) - (τ i k : ℤ)))))
      (∑ i ∈ I, g θStar (o i ((k : ℤ) - (τ i k : ℤ))))
      (∑ i ∈ I, (g (θ ((k : ℤ) - (τ i k : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ))) -
        g (θ k) (o i ((k : ℤ) - (τ i k : ℤ)))))
    rw [hsplit]
    calc
      ((dasaQuota N : ℝ) ^ 2)⁻¹ *
          ‖_ + _ + _‖ ^ 2
          ≤ ((dasaQuota N : ℝ) ^ 2)⁻¹ * (3 *
              ((dasaQuota N : ℝ) ^ 2 * L ^ 2 * iterError θ θStar k ^ 2 +
              ‖∑ i ∈ I, g θStar (o i ((k : ℤ) - (τ i k : ℤ)))‖ ^ 2 +
              (dasaQuota N : ℝ) ^ 2 * L ^ 2 * dasaThreshold α N ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith
      _ = 3 * L ^ 2 * iterError θ θStar k ^ 2 +
            3 * ((dasaQuota N : ℝ) ^ 2)⁻¹ *
              ‖∑ i ∈ I, g θStar (o i ((k : ℤ) - (τ i k : ℤ)))‖ ^ 2 +
            3 * L ^ 2 * dasaThreshold α N ^ 2 := by
            field_simp
      _ ≤ 12 * L ^ 2 * iterError θ θStar k ^ 2 +
            (12 / (N : ℝ) ^ 2) *
              ‖∑ i ∈ I, g θStar (o i ((k : ℤ) - (τ i k : ℤ)))‖ ^ 2 +
            12 * L ^ 2 * dasaThreshold α N ^ 2 := by
            have hterm1 : 3 * L ^ 2 * iterError θ θStar k ^ 2 ≤
                12 * L ^ 2 * iterError θ θStar k ^ 2 := by
              nlinarith [sq_nonneg (L * iterError θ θStar k)]
            have h4 : 3 * ((dasaQuota N : ℝ) ^ 2)⁻¹ ≤ 12 / (N : ℝ) ^ 2 := by
              calc
                3 * ((dasaQuota N : ℝ) ^ 2)⁻¹ ≤ 3 * (4 / (N : ℝ) ^ 2) :=
                  mul_le_mul_of_nonneg_left hinv_le (by positivity)
                _ = 12 / (N : ℝ) ^ 2 := by ring
            have hterm2 : 3 * ((dasaQuota N : ℝ) ^ 2)⁻¹ *
                ‖∑ i ∈ I, g θStar (o i ((k : ℤ) - (τ i k : ℤ)))‖ ^ 2 ≤
                (12 / (N : ℝ) ^ 2) *
                  ‖∑ i ∈ I, g θStar (o i ((k : ℤ) - (τ i k : ℤ)))‖ ^ 2 :=
              mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
            have hterm3 : 3 * L ^ 2 * dasaThreshold α N ^ 2 ≤
                12 * L ^ 2 * dasaThreshold α N ^ 2 := by
              nlinarith [sq_nonneg (L * dasaThreshold α N)]
            linarith
  · rw [dasaIndicator_def] at hact
    have hnotle : ¬ d (dasaMedianIdx hN d) ≤ dasaThreshold α N := by
      intro hle
      simp [hle] at hact
    have hzero : dasaIndicator hN (dasaThreshold α N) d = 0 := by
      rw [dasaIndicator_def]
      exact ite_eq_right hnotle
    rw [dasaDirection_of_indicator_eq_zero hN g α θ o τ k hzero, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    have h1 : 0 ≤ 12 * L ^ 2 * iterError θ θStar k ^ 2 := by positivity
    have h2 : 0 ≤ (12 / (N : ℝ) ^ 2) *
        ‖∑ i ∈ dasaActiveSet N d, g θStar (o i ((k : ℤ) - (τ i k : ℤ)))‖ ^ 2 := by positivity
    have h3 : 0 ≤ 12 * L ^ 2 * dasaThreshold α N ^ 2 := by positivity
    linarith

/-- Pathwise second-moment bound on $\mathbf{v}_k$:
$\|\mathbf{v}_k\|^2 \le 12 L^2 \delta_k^2 + D_{\mathrm{gen}}$ for every sample path. -/
lemma pathwise_vk_norm_sq_le_D {E 𝒪 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (hN : 1 ≤ N) {g : E → 𝒪 → E} {L σ α : ℝ}
    (hg : IsLipschitzNoisyOperator g L σ) (θ : ℤ → E) (o : Fin N → ℤ → 𝒪)
    (τ : Fin N → ℕ → ℕ) (θStar : E) (hroot_norm : ‖θStar‖ ≤ σ) (k : ℕ) :
    ‖dasaDirection hN g α θ o τ k‖ ^ 2 ≤
      12 * L ^ 2 * iterError θ θStar k ^ 2 + dasaNoiseConstantGeneral L σ α N := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hbase := pathwise_vk_norm_sq_le (α := α) hN hg θ o τ θStar k
  set I := dasaActiveSet N (stalenessVec θ τ k)
  have hcard : I.card = dasaQuota N := card_dasaActiveSet hN _
  have hM_le : (dasaQuota N : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (dasaQuota_le hN)
  have hV2 : ‖∑ i ∈ I, g θStar (o i ((k : ℤ) - (τ i k : ℤ)))‖ ^ 2 ≤
      4 * (N : ℝ) ^ 2 * L ^ 2 * σ ^ 2 := by
    calc
      _ ≤ (I.card : ℝ) * ∑ i ∈ I, ‖g θStar (o i ((k : ℤ) - (τ i k : ℤ)))‖ ^ 2 :=
          sum_norm_sq_le I _
      _ ≤ (I.card : ℝ) * ∑ _i ∈ I, (2 * L * σ) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg _)
          have hb := hg.norm_le θStar (o i ((k : ℤ) - (τ i k : ℤ)))
          have hL_nonneg : 0 ≤ L := le_of_lt hg.L_pos
          have hσ_nonneg : 0 ≤ σ := le_trans zero_le_one hg.sigma_ge_one
          have hb' : ‖g θStar (o i ((k : ℤ) - (τ i k : ℤ)))‖ ≤ 2 * L * σ := by nlinarith
          exact sq_le_sq.mpr (by
            rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
            exact hb')
      _ = (dasaQuota N : ℝ) ^ 2 * (4 * L ^ 2 * σ ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
          ring
      _ ≤ 4 * (N : ℝ) ^ 2 * L ^ 2 * σ ^ 2 := by
          have hM2 : (dasaQuota N : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 :=
            sq_le_sq.mpr (by
              rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
              exact hM_le)
          calc
            (dasaQuota N : ℝ) ^ 2 * (4 * L ^ 2 * σ ^ 2) ≤
                (N : ℝ) ^ 2 * (4 * L ^ 2 * σ ^ 2) :=
              mul_le_mul_of_nonneg_right hM2 (by positivity)
            _ = 4 * (N : ℝ) ^ 2 * L ^ 2 * σ ^ 2 := by ring
  have hterm2 : (12 / (N : ℝ) ^ 2) *
      ‖∑ i ∈ I, g θStar (o i ((k : ℤ) - (τ i k : ℤ)))‖ ^ 2 ≤ 48 * L ^ 2 * σ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  rw [dasaNoiseConstantGeneral_def]
  linarith

/-- Lemma 2 (`\label{lemma:boundvk}`, repaired for deterministic active quorum $\mathcal{I}_k = S$
a.s.): second-moment bound $\mathbb{E}[\|\mathbf{v}_k\|^2] \le 12 L^2 \mathbb{E}[\delta_k^2] + D$
with the $1/N$ multi-agent variance-reduction factor in $D$ via
`integral_norm_sum_fixed_set_sq_le`. -/
theorem bound_vk_sq {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} (hN : 1 ≤ N) {g : E → 𝒪 → E} {gbar : E → E} {θStar : E} {L σ α : ℝ} {τMix : ℕ}
    (hg : IsLipschitzNoisyOperator g L σ)
    (hg_meas : Measurable (Function.uncurry g))
    (hroot : gbar θStar = 0)
    {o : Fin N → ℤ → Ω → 𝒪} {ℱ : Fin N → Filtration ℕ mΩ} {κ : Fin N → Kernel 𝒪 𝒪}
    [∀ i, IsMarkovKernel (κ i)]
    (hobs : IsDasaMarkovObservations P g gbar o ℱ κ α σ τMix)
    (hroot_norm : ‖θStar‖ ≤ σ) (hα₀ : 0 < α)
    (τ : Fin N → ℕ → ℕ) (θ₀ : Ω → E)
    (hθ0_meas : StronglyMeasurable[jointFiltration ℱ 0] θ₀)
    (hinit_norm : ∀ ω, ‖θ₀ ω‖ ≤ σ) (k : ℕ)
    (S : Finset (Fin N))
    (hS_eq : ∀ᵐ ω ∂P,
      dasaActiveSet N (stalenessVec
        (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) τ k) = S) :
    ∫ ω, ‖dasaDirection hN g α
      (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) (fun i j ↦ o i j ω) τ k‖ ^ 2 ∂P ≤
      12 * L ^ 2 * (∫ ω, iterError
        (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) θStar k ^ 2 ∂P) +
        dasaNoiseConstant L σ α N := by
  have ho_meas := ho_jointFiltration_measurable hobs
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hL_nonneg : 0 ≤ L := le_of_lt hg.L_pos
  have hσ_nonneg : 0 ≤ σ := le_trans zero_le_one hg.sigma_ge_one
  obtain ⟨ω₀, hω₀⟩ := hS_eq.exists
  have hS_card : S.card = dasaQuota N := by
    rw [← hω₀, card_dasaActiveSet hN]
  have hM_le : (S.card : ℝ) ≤ (N : ℝ) := by
    rw [hS_card]; exact Nat.cast_le.mpr (dasaQuota_le hN)
  let X : Fin N → Ω → E := fun i ω ↦ g θStar (o i ((k : ℤ) - (τ i k : ℤ)) ω)
  have hX_meas : ∀ i, AEStronglyMeasurable (X i) P := fun i ↦ by
    have ho_i : Measurable (o i ((k : ℤ) - (τ i k : ℤ))) :=
      Measurable.mono (ho_meas i ((k : ℤ) - (τ i k : ℤ)))
        ((jointFiltration ℱ).le _) le_rfl
    exact (hg_meas.comp (measurable_const.prodMk ho_i)).aestronglyMeasurable
  have hX_bdd : ∀ i ω, ‖X i ω‖ ≤ 2 * L * σ := fun i ω ↦ by
    have hb := hg.norm_le θStar (o i ((k : ℤ) - (τ i k : ℤ)) ω)
    nlinarith
  have hX_ind : ∀ i j, i ≠ j → IndepFun (X i) (X j) P := fun i j hij ↦ by
    have hind_ij : Indep (⨆ n : ℕ, ℱ i n) (⨆ n : ℕ, ℱ j n) P :=
      hobs.indep.indep hij
    have hm_i : Measurable[⨆ n : ℕ, ℱ i n] (X i) := by
      have ho_eq : X i = fun ω ↦ g θStar (o i (((k : ℤ) - (τ i k : ℤ)).toNat : ℤ) ω) := by
        ext ω; dsimp [X]; rw [hobs.nonpos_freeze]
      rw [ho_eq]
      have had : Measurable[⨆ n : ℕ, ℱ i n]
          (fun ω ↦ o i (((k : ℤ) - (τ i k : ℤ)).toNat : ℤ) ω) :=
        Measurable.mono ((hobs.markov i).adapted _) (le_iSup (fun n ↦ ℱ i n) _) le_rfl
      exact hg_meas.comp (measurable_const.prodMk had)
    have hm_j : Measurable[⨆ n : ℕ, ℱ j n] (X j) := by
      have ho_eq : X j = fun ω ↦ g θStar (o j (((k : ℤ) - (τ j k : ℤ)).toNat : ℤ) ω) := by
        ext ω; dsimp [X]; rw [hobs.nonpos_freeze]
      rw [ho_eq]
      have had : Measurable[⨆ n : ℕ, ℱ j n]
          (fun ω ↦ o j (((k : ℤ) - (τ j k : ℤ)).toNat : ℤ) ω) :=
        Measurable.mono ((hobs.markov j).adapted _) (le_iSup (fun n ↦ ℱ j n) _) le_rfl
      exact hg_meas.comp (measurable_const.prodMk had)
    exact (IndepFun_iff_Indep _ _ _).mpr
      (indep_of_indep_of_le hind_ij hm_i.comap_le hm_j.comap_le)
  have hX_mean : ∀ i, ‖∫ ω, X i ω ∂P‖ ≤ 2 * α ^ 2 * σ := fun i ↦ by
    have hm := norm_integral_operator_at_root_le P hroot o (fun i t ↦ ℱ i t.toNat)
      hobs.mixing i ((k : ℤ) - (τ i k : ℤ))
    nlinarith [sq_nonneg α]
  have hV2_int := integral_norm_sum_fixed_set_sq_le P S X (by positivity) (by positivity)
    hX_meas hX_bdd hX_ind hX_mean
  have hint_v := integrable_dasaDirection_sq (P := P) hN hg hg_meas hα₀ o ℱ ho_meas τ θ₀ θStar
    hθ0_meas hroot_norm hinit_norm k
  have hint_err : Integrable (fun ω ↦
      iterError (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) θStar k ^ 2) P := by
    simp_rw [iterError_def]
    exact integrable_dasaIterate_sub_sq (P := P) hN hg hg_meas (le_of_lt hα₀) o ℱ ho_meas
      τ θ₀ θStar hθ0_meas hroot_norm hinit_norm (k : ℤ)
  have hint_sum_S : Integrable (fun ω ↦ ‖∑ i ∈ S, X i ω‖ ^ 2) P := by
    have hm_S : AEStronglyMeasurable (fun ω ↦ ∑ i ∈ S, X i ω) P :=
      Finset.aestronglyMeasurable_fun_sum S fun i _ ↦ hX_meas i
    exact integrable_sq_of_norm_le hm_S (C := (S.card : ℝ) * (2 * L * σ)) (by positivity) fun ω ↦ by
      calc
        ‖∑ i ∈ S, X i ω‖ ≤ ∑ i ∈ S, ‖X i ω‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ S, (2 * L * σ) := Finset.sum_le_sum fun i _ ↦ hX_bdd i ω
        _ = (S.card : ℝ) * (2 * L * σ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hae_le : ∀ᵐ ω ∂P,
      ‖dasaDirection hN g α (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω))
        (fun i j ↦ o i j ω) τ k‖ ^ 2 ≤
      12 * L ^ 2 * iterError (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) θStar k ^ 2 +
        (12 / (N : ℝ) ^ 2) * ‖∑ i ∈ S, X i ω‖ ^ 2 +
        12 * L ^ 2 * dasaThreshold α N ^ 2 := by
    filter_upwards [hS_eq] with ω hSω
    have hb := pathwise_vk_norm_sq_le (α := α) hN hg
      (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) (fun i j ↦ o i j ω) τ θStar k
    rwa [hSω] at hb
  have hint_12 : Integrable (fun ω ↦
      12 * L ^ 2 * iterError (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) θStar k ^ 2 +
        (12 / (N : ℝ) ^ 2) * ‖∑ i ∈ S, X i ω‖ ^ 2) P :=
    (hint_err.const_mul (12 * L ^ 2)).add (hint_sum_S.const_mul (12 / (N : ℝ) ^ 2))
  have hint_rhs : Integrable (fun ω ↦
      12 * L ^ 2 * iterError (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) θStar k ^ 2 +
        (12 / (N : ℝ) ^ 2) * ‖∑ i ∈ S, X i ω‖ ^ 2 +
        12 * L ^ 2 * dasaThreshold α N ^ 2) P :=
    hint_12.add (integrable_const _)
  have hstep1 := integral_mono_ae hint_v hint_rhs hae_le
  rw [integral_add hint_12 (integrable_const _),
    integral_add (hint_err.const_mul (12 * L ^ 2)) (hint_sum_S.const_mul (12 / (N : ℝ) ^ 2)),
    integral_const_mul, integral_const_mul] at hstep1
  simp only [integral_const, probReal_univ, one_smul] at hstep1
  have hS_sq : (S.card : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 :=
    by nlinarith [hM_le, Nat.cast_nonneg (α := ℝ) S.card]
  have hV2_bound : (12 / (N : ℝ) ^ 2) * ∫ ω, ‖∑ i ∈ S, X i ω‖ ^ 2 ∂P ≤
      48 * L ^ 2 * σ ^ 2 / (N : ℝ) + 48 * α ^ 4 * σ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hV2_int (show 0 ≤ 12 / (N : ℝ) ^ 2 by positivity)
    have h1 : (12 / (N : ℝ) ^ 2) * ((S.card : ℝ) * (2 * L * σ) ^ 2) ≤
        48 * L ^ 2 * σ ^ 2 / (N : ℝ) := by
      have h1a : (12 / (N : ℝ) ^ 2) * ((S.card : ℝ) * (2 * L * σ) ^ 2) ≤
          (12 / (N : ℝ) ^ 2) * ((N : ℝ) * (2 * L * σ) ^ 2) := by gcongr
      calc
        _ ≤ (12 / (N : ℝ) ^ 2) * ((N : ℝ) * (2 * L * σ) ^ 2) := h1a
        _ = 48 * L ^ 2 * σ ^ 2 / (N : ℝ) := by field_simp; ring
    have h2 : (12 / (N : ℝ) ^ 2) * ((S.card : ℝ) ^ 2 * (2 * α ^ 2 * σ) ^ 2) ≤
        48 * α ^ 4 * σ ^ 2 := by
      have h2a : (12 / (N : ℝ) ^ 2) * ((S.card : ℝ) ^ 2 * (2 * α ^ 2 * σ) ^ 2) ≤
          (12 / (N : ℝ) ^ 2) * ((N : ℝ) ^ 2 * (2 * α ^ 2 * σ) ^ 2) := by gcongr
      calc
        _ ≤ (12 / (N : ℝ) ^ 2) * ((N : ℝ) ^ 2 * (2 * α ^ 2 * σ) ^ 2) := h2a
        _ = 48 * α ^ 4 * σ ^ 2 := by field_simp; ring
    linarith
  rw [dasaNoiseConstant_def]
  linarith

/-! ### Lemma 3 (`\label{lemma:drift}`) and Lemma 4 (`\label{eq:boundsGrouped}`) -/
/-- Pathwise single-step error growth (`\label{lemma:drift}`, eq. 20):
$\delta_{k+1}^2 \le (1 + \alpha)\delta_k^2 + 2\alpha\|\mathbf{v}_k\|^2$ for $0 < \alpha \le 1$. -/
lemma pathwise_one_step_growth {E 𝒪 : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1)
    (o : Fin N → ℤ → 𝒪) (τ : Fin N → ℕ → ℕ) (θ₀ θStar : E) (k : ℕ) :
    iterError (dasaIterate hN g α o τ θ₀) θStar (k + 1 : ℕ) ^ 2 ≤
      (1 + α) * iterError (dasaIterate hN g α o τ θ₀) θStar k ^ 2 +
        2 * α * ‖dasaDirection hN g α (dasaIterate hN g α o τ θ₀) o τ k‖ ^ 2 := by
  set θ := dasaIterate hN g α o τ θ₀
  set v := dasaDirection hN g α θ o τ k
  rw [iterError_def, iterError_def]
  dsimp only [θ]
  rw [dasaIterate_succ]
  have hdiff : dasaIterate hN g α o τ θ₀ k + α • v - θStar =
      (dasaIterate hN g α o τ θ₀ k - θStar) + α • v := by abel
  rw [hdiff, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right]
  have hyoung := young_inner_le (dasaIterate hN g α o τ θ₀ k - θStar) v (c := 1) zero_lt_one
  simp only [one_mul, div_one] at hyoung
  have h2a : 2 * (α * ⟪dasaIterate hN g α o τ θ₀ k - θStar, v⟫_ℝ) ≤
      α * ‖dasaIterate hN g α o τ θ₀ k - θStar‖ ^ 2 + α * ‖v‖ ^ 2 := by nlinarith
  have ha2 : α ^ 2 * ‖v‖ ^ 2 ≤ α * ‖v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg ‖v‖)
  linarith

/-- Iterated past-iterate bound (`\label{eq:boundPastIterate}`, eq. 22): for $\alpha \le
\frac{1}{4(1 + 24 L^2)\tau_{\mathrm{mix}}}$ and $k - \tau_{\mathrm{mix}} \le k' \le k$,
$\mathbb{E}[\delta_{k'}^2] \le 2\mathbb{E}[\delta_{k - \tau_{\mathrm{mix}}}^2] +
4\alpha\tau_{\mathrm{mix}} D$. -/
theorem iterated_past_iterate_bound {E_seq : ℕ → ℝ} {D α L : ℝ} {τMix : ℕ}
    (hE_nonneg : ∀ j, 0 ≤ E_seq j)
    (hD : 0 ≤ D) (hα₀ : 0 < α)
    (hstep : ∀ j, E_seq (j + 1) ≤ (1 + 25 * α * L ^ 2) * E_seq j + 2 * α * D)
    (hα_small : 25 * α * L ^ 2 * (τMix : ℝ) ≤ 1 / 4)
    {k₀ k' : ℕ} (hk1 : k₀ ≤ k') (hk2 : k' ≤ k₀ + τMix) :
    E_seq k' ≤ 2 * E_seq k₀ + 4 * α * (τMix : ℝ) * D := by
  set r := 1 + 25 * α * L ^ 2
  have hr_ge1 : 1 ≤ r := by
    have : 0 ≤ 25 * α * L ^ 2 := by positivity
    linarith
  have hr_pow_le : ∀ j ≤ τMix, r ^ j ≤ 2 := by
    intro j hj
    have hr_exp : r ≤ Real.exp (25 * α * L ^ 2) := by
      have := Real.add_one_le_exp (25 * α * L ^ 2)
      linarith
    calc
      r ^ j ≤ Real.exp (25 * α * L ^ 2) ^ j := pow_le_pow_left₀ (by linarith) hr_exp j
      _ = Real.exp ((j : ℝ) * (25 * α * L ^ 2)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (1 / 4) := by
          refine Real.exp_le_exp.mpr ?_
          have hj_real : (j : ℝ) ≤ (τMix : ℝ) := Nat.cast_le.mpr hj
          nlinarith [show 0 ≤ 25 * α * L ^ 2 by positivity]
      _ ≤ 2 := by
          have hneg : 3 / 4 ≤ Real.exp (-1 / 4 : ℝ) := by
            have := Real.add_one_le_exp (-1 / 4 : ℝ)
            linarith
          have hprod : Real.exp (1 / 4 : ℝ) * Real.exp (-1 / 4 : ℝ) = 1 := by
            rw [← Real.exp_add]
            norm_num
          nlinarith [Real.exp_pos (1 / 4 : ℝ)]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk1
  have hd_le : d ≤ τMix := by omega
  have hr_nonneg : 0 ≤ r := by linarith
  have hunroll : ∀ m ≤ τMix,
      E_seq (k₀ + m) ≤ r ^ m * E_seq k₀ + 2 * α * D * (∑ j ∈ Finset.range m, r ^ j) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hsum_id : r * (∑ j ∈ Finset.range m, r ^ j) + 1 =
          ∑ j ∈ Finset.range (m + 1), r ^ j := by
        rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
        simp only [pow_succ']
      calc
        E_seq (k₀ + (m + 1)) = E_seq (k₀ + m + 1) := by ring_nf
        _ ≤ r * E_seq (k₀ + m) + 2 * α * D := hstep (k₀ + m)
        _ ≤ r * (r ^ m * E_seq k₀ + 2 * α * D * ∑ j ∈ Finset.range m, r ^ j) + 2 * α * D := by
            gcongr
            exact ih (by omega)
        _ = r ^ (m + 1) * E_seq k₀ + 2 * α * D * (r * (∑ j ∈ Finset.range m, r ^ j) + 1) := by
            rw [pow_succ]
            ring
        _ = r ^ (m + 1) * E_seq k₀ + 2 * α * D * ∑ j ∈ Finset.range (m + 1), r ^ j := by
            rw [hsum_id]
  have hsum_le : ∑ j ∈ Finset.range d, r ^ j ≤ 2 * (τMix : ℝ) := by
    calc
      ∑ j ∈ Finset.range d, r ^ j ≤ ∑ _j ∈ Finset.range d, (2 : ℝ) :=
        Finset.sum_le_sum fun j hj ↦
          hr_pow_le j (le_trans (le_of_lt (Finset.mem_range.mp hj)) hd_le)
      _ = (d : ℝ) * 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ 2 * (τMix : ℝ) := by
        have : (d : ℝ) ≤ (τMix : ℝ) := Nat.cast_le.mpr hd_le
        linarith
  have hu := hunroll d hd_le
  have hr_d := hr_pow_le d hd_le
  have hE0 := hE_nonneg k₀
  have hm1 := mul_le_mul_of_nonneg_right hr_d hE0
  have hm2 := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ 2 * α * D by positivity)
  have hring : 2 * α * D * (2 * (τMix : ℝ)) = 4 * α * (τMix : ℝ) * D := by ring
  linarith

/-- Pathwise multi-step drift bound (`\label{lemma:drift}`): for every sample path and every
$k \in \mathbb{N}$, $\delta_{k,\tau_{\mathrm{mix}}}^2 \le 96 \alpha^2 \tau_{\mathrm{mix}}^2 L^2
\delta_k^2 + B_{\tau_{\mathrm{mix}},\mathrm{gen}}$. -/
lemma pathwise_drift_sq_bound {E 𝒪 : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (hN : 1 ≤ N) {g : E → 𝒪 → E} {L σ α : ℝ} {τMix : ℕ}
    (hg : IsLipschitzNoisyOperator g L σ)
    (hL_ge1 : 1 ≤ L) (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hα_small : 96 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 ≤ 1)
    (hα_past : 25 * α * L ^ 2 * (τMix : ℝ) ≤ 1 / 4)
    (o : Fin N → ℤ → 𝒪) (τ : Fin N → ℕ → ℕ) (θ₀ θStar : E)
    (hroot_norm : ‖θStar‖ ≤ σ) (k : ℕ) :
    driftError (dasaIterate hN g α o τ θ₀) k τMix ^ 2 ≤
      96 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
        iterError (dasaIterate hN g α o τ θ₀) θStar k ^ 2 +
        dasaDriftConstantGeneral L σ α N τMix := by
  let θ := dasaIterate hN g α o τ θ₀
  let k₀ : ℕ := k - τMix
  have hk_eq : θ ((k : ℤ) - (τMix : ℤ)) = θ (k₀ : ℤ) := by
    by_cases hle : τMix ≤ k
    · have hcast : (k : ℤ) - (τMix : ℤ) = (k₀ : ℤ) := by dsimp [k₀]; omega
      rw [hcast]
    · have hnonpos : (k : ℤ) - (τMix : ℤ) ≤ 0 := by omega
      have hk0 : k₀ = 0 := by dsimp [k₀]; omega
      dsimp [θ]
      rw [dasaIterate_of_nonpos _ _ _ _ _ _ hnonpos, hk0, Nat.cast_zero,
        dasaIterate_of_nonpos _ _ _ _ _ _ le_rfl]
  have hcard_le_nat : (Finset.Ico k₀ k).card ≤ τMix := by
    rw [Nat.card_Ico]; dsimp [k₀]; omega
  have hcard_le : ((Finset.Ico k₀ k).card : ℝ) ≤ (τMix : ℝ) := Nat.cast_le.mpr hcard_le_nat
  have hD_nonneg : 0 ≤ dasaNoiseConstantGeneral L σ α N := dasaNoiseConstantGeneral_nonneg L σ α N
  have hL_sq_ge1 : 1 ≤ L ^ 2 := one_le_pow₀ hL_ge1
  have hstep_sq : ∀ j : ℕ,
      iterError θ θStar (j + 1 : ℕ) ^ 2 ≤
        (1 + 25 * α * L ^ 2) * iterError θ θStar j ^ 2 +
          2 * α * dasaNoiseConstantGeneral L σ α N := by
    intro j
    have hg1 := pathwise_one_step_growth hN g hα₀ hα₁ o τ θ₀ θStar j
    have hv1 := pathwise_vk_norm_sq_le_D (α := α) hN hg θ o τ θStar hroot_norm j
    have hαL : α ≤ α * L ^ 2 := by
      calc
        α = α * 1 := by ring
        _ ≤ α * L ^ 2 := mul_le_mul_of_nonneg_left hL_sq_ge1 (le_of_lt hα₀)
    have herr_nn : 0 ≤ iterError θ θStar j ^ 2 := sq_nonneg _
    have hmul_e := mul_le_mul_of_nonneg_right hαL herr_nn
    dsimp only [θ]
    nlinarith
  have hpast_err : ∀ l ∈ Finset.Ico k₀ k,
      iterError θ θStar l ^ 2 ≤
        2 * iterError θ θStar (k₀ : ℤ) ^ 2 +
          4 * α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N := by
    intro l hl
    rw [Finset.mem_Ico] at hl
    exact iterated_past_iterate_bound (E_seq := fun j ↦ iterError θ θStar j ^ 2)
      (fun _ ↦ sq_nonneg _) hD_nonneg hα₀ hstep_sq hα_past hl.1 (by dsimp [k₀] at hl ⊢; omega)
  have h1 : driftError θ k τMix ^ 2 ≤
      (τMix : ℝ) * α ^ 2 * ∑ l ∈ Finset.Ico k₀ k,
        ‖dasaDirection hN g α θ o τ l‖ ^ 2 := by
    rw [driftError_def, hk_eq]
    have htele : θ k - θ (k₀ : ℤ) =
        ∑ l ∈ Finset.Ico k₀ k, (θ (l + 1 : ℕ) - θ l) := by
      have h1' := Finset.sum_Ico_sub (fun l ↦ θ l) (by dsimp [k₀]; omega : k₀ ≤ k)
      simpa [Nat.cast_add, Nat.cast_one] using h1'.symm
    rw [htele]
    have hcs := sum_norm_sq_le (Finset.Ico k₀ k) (fun l ↦ θ (l + 1 : ℕ) - θ l)
    have hstep_norm : ∀ l, ‖θ (l + 1 : ℕ) - θ l‖ ^ 2 =
        α ^ 2 * ‖dasaDirection hN g α θ o τ l‖ ^ 2 := by
      intro l
      dsimp only [θ]
      rw [dasaIterate_succ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp_rw [hstep_norm, ← Finset.mul_sum] at hcs
    have hsum_nn : 0 ≤ ∑ l ∈ Finset.Ico k₀ k, ‖dasaDirection hN g α θ o τ l‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hmul_c : ((Finset.Ico k₀ k).card : ℝ) *
        (α ^ 2 * ∑ l ∈ Finset.Ico k₀ k, ‖dasaDirection hN g α θ o τ l‖ ^ 2) ≤
        (τMix : ℝ) * α ^ 2 * ∑ l ∈ Finset.Ico k₀ k, ‖dasaDirection hN g α θ o τ l‖ ^ 2 := by
      calc
        _ ≤ (τMix : ℝ) * (α ^ 2 * ∑ l ∈ Finset.Ico k₀ k, ‖dasaDirection hN g α θ o τ l‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = (τMix : ℝ) * α ^ 2 * ∑ l ∈ Finset.Ico k₀ k,
              ‖dasaDirection hN g α θ o τ l‖ ^ 2 := by ring
    linarith
  have h2 : ∑ l ∈ Finset.Ico k₀ k, ‖dasaDirection hN g α θ o τ l‖ ^ 2 ≤
      (τMix : ℝ) * (24 * L ^ 2 * iterError θ θStar (k₀ : ℤ) ^ 2 +
        (48 * α * (τMix : ℝ) * L ^ 2 + 1) * dasaNoiseConstantGeneral L σ α N) := by
    have hterm_nn : 0 ≤ 24 * L ^ 2 * iterError θ θStar (k₀ : ℤ) ^ 2 +
        (48 * α * (τMix : ℝ) * L ^ 2 + 1) * dasaNoiseConstantGeneral L σ α N := by
      have : 0 ≤ iterError θ θStar (k₀ : ℤ) ^ 2 := sq_nonneg _
      positivity
    calc
      _ ≤ ∑ _l ∈ Finset.Ico k₀ k,
          (24 * L ^ 2 * iterError θ θStar (k₀ : ℤ) ^ 2 +
            (48 * α * (τMix : ℝ) * L ^ 2 + 1) * dasaNoiseConstantGeneral L σ α N) := by
          refine Finset.sum_le_sum fun l hl ↦ ?_
          have hv := pathwise_vk_norm_sq_le_D (α := α) hN hg θ o τ θStar hroot_norm l
          have hp := hpast_err l hl
          have hL2 : 0 ≤ 12 * L ^ 2 := by positivity
          have hmul := mul_le_mul_of_nonneg_left hp hL2
          linarith
      _ = ((Finset.Ico k₀ k).card : ℝ) *
            (24 * L ^ 2 * iterError θ θStar (k₀ : ℤ) ^ 2 +
              (48 * α * (τMix : ℝ) * L ^ 2 + 1) * dasaNoiseConstantGeneral L σ α N) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (τMix : ℝ) * (24 * L ^ 2 * iterError θ θStar (k₀ : ℤ) ^ 2 +
            (48 * α * (τMix : ℝ) * L ^ 2 + 1) * dasaNoiseConstantGeneral L σ α N) :=
          mul_le_mul_of_nonneg_right hcard_le hterm_nn
  have hsplit_past : iterError θ θStar (k₀ : ℤ) ^ 2 ≤
      2 * iterError θ θStar k ^ 2 + 2 * driftError θ k τMix ^ 2 := by
    rw [iterError_def, iterError_def, driftError_def, hk_eq]
    have heq : θ (k₀ : ℤ) - θStar =
        (θ k - θStar) + (θ (k₀ : ℤ) - θ k) := by abel
    rw [heq, norm_sub_rev (θ k) (θ (k₀ : ℤ))]
    have hadd2 := norm_add_two_sq_le (θ k - θStar) (θ (k₀ : ℤ) - θ k)
    linarith
  have h12 : driftError θ k τMix ^ 2 ≤ (τMix : ℝ) * α ^ 2 *
      ((τMix : ℝ) * (24 * L ^ 2 * iterError θ θStar (k₀ : ℤ) ^ 2 +
        (48 * α * (τMix : ℝ) * L ^ 2 + 1) * dasaNoiseConstantGeneral L σ α N)) :=
    le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
  have h12' : driftError θ k τMix ^ 2 ≤
      24 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 * iterError θ θStar (k₀ : ℤ) ^ 2 +
      α ^ 2 * (τMix : ℝ) ^ 2 * (48 * α * (τMix : ℝ) * L ^ 2 + 1) *
        dasaNoiseConstantGeneral L σ α N := by
    linarith
  have hmul_split := mul_le_mul_of_nonneg_left hsplit_past
    (show 0 ≤ 24 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 by positivity)
  have hring_split : 24 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
      (2 * iterError θ θStar k ^ 2 + 2 * driftError θ k τMix ^ 2) =
      48 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 * iterError θ θStar k ^ 2 +
        48 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 * driftError θ k τMix ^ 2 := by
    ring
  have hdrift_half : 48 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 * driftError θ k τMix ^ 2 ≤
      (1 / 2) * driftError θ k τMix ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hquad : α ^ 2 * (τMix : ℝ) ^ 2 * (48 * α * (τMix : ℝ) * L ^ 2 + 1) *
      dasaNoiseConstantGeneral L σ α N ≤
      12 * α ^ 2 * (τMix : ℝ) ^ 2 * dasaNoiseConstantGeneral L σ α N := by
    have h2' : 48 * α * (τMix : ℝ) * L ^ 2 + 1 ≤ 12 := by linarith
    have h3' := mul_le_mul_of_nonneg_left h2' (show 0 ≤ α ^ 2 * (τMix : ℝ) ^ 2 by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) hD_nonneg
  have hhalf_le : driftError θ k τMix ^ 2 ≤
      48 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 * iterError θ θStar k ^ 2 +
        (1 / 2) * driftError θ k τMix ^ 2 +
        12 * α ^ 2 * (τMix : ℝ) ^ 2 * dasaNoiseConstantGeneral L σ α N := by
    calc
      driftError θ k τMix ^ 2
          ≤ 24 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
              iterError θ θStar (k₀ : ℤ) ^ 2 +
            α ^ 2 * (τMix : ℝ) ^ 2 * (48 * α * (τMix : ℝ) * L ^ 2 + 1) *
              dasaNoiseConstantGeneral L σ α N := h12'
      _ ≤ 24 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
              (2 * iterError θ θStar k ^ 2 + 2 * driftError θ k τMix ^ 2) +
            12 * α ^ 2 * (τMix : ℝ) ^ 2 * dasaNoiseConstantGeneral L σ α N :=
            add_le_add hmul_split hquad
      _ ≤ 48 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 * iterError θ θStar k ^ 2 +
            (1 / 2) * driftError θ k τMix ^ 2 +
            12 * α ^ 2 * (τMix : ℝ) ^ 2 * dasaNoiseConstantGeneral L σ α N := by
            rw [hring_split]
            linarith
  rw [dasaDriftConstantGeneral_def]
  dsimp only [θ] at hhalf_le
  linarith

/-- Integer-indexed extension of `pathwise_drift_sq_bound` to all $t \in \mathbb{Z}$. -/
lemma pathwise_drift_int_sq_bound {E 𝒪 : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (hN : 1 ≤ N) {g : E → 𝒪 → E} {L σ α : ℝ} {τMix : ℕ}
    (hg : IsLipschitzNoisyOperator g L σ)
    (hL_ge1 : 1 ≤ L) (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hα_small : 96 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 ≤ 1)
    (hα_past : 25 * α * L ^ 2 * (τMix : ℝ) ≤ 1 / 4)
    (o : Fin N → ℤ → 𝒪) (τ : Fin N → ℕ → ℕ) (θ₀ θStar : E)
    (hroot_norm : ‖θStar‖ ≤ σ) (t : ℤ) :
    driftError (dasaIterate hN g α o τ θ₀) t τMix ^ 2 ≤
      96 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
        iterError (dasaIterate hN g α o τ θ₀) θStar t ^ 2 +
        dasaDriftConstantGeneral L σ α N τMix := by
  by_cases ht : t ≤ 0
  · rw [driftError_def, dasaIterate_of_nonpos _ _ _ _ _ _ ht,
      dasaIterate_of_nonpos _ _ _ _ _ _ (by omega), sub_self, norm_zero, zero_pow two_ne_zero]
    have h1 : 0 ≤ 96 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
        iterError (dasaIterate hN g α o τ θ₀) θStar t ^ 2 := by
      have : 0 ≤ iterError (dasaIterate hN g α o τ θ₀) θStar t ^ 2 := sq_nonneg _
      positivity
    have h2 : 0 ≤ dasaDriftConstantGeneral L σ α N τMix :=
      dasaDriftConstantGeneral_nonneg L σ α N τMix
    linarith
  · push Not at ht
    have ht_eq : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg (le_of_lt ht)
    have hb := pathwise_drift_sq_bound hN hg hL_ge1 hα₀ hα₁ hα_small hα_past o τ θ₀ θStar hroot_norm
      t.toNat
    rwa [ht_eq] at hb

/-- Lemma 3 (`\label{lemma:drift}`): multi-step drift bound
$\mathbb{E}[\delta_{k,\tau_{\mathrm{mix}}}^2] \le 96 \alpha^2 \tau_{\mathrm{mix}}^2 L^2
\mathbb{E}[\delta_k^2] + B_{\tau_{\mathrm{mix}},\mathrm{gen}}$ for every $k \in \mathbb{N}$. -/
theorem drift_sq_bound {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} (hN : 1 ≤ N) {g : E → 𝒪 → E} {gbar : E → E} {θStar : E} {L σ α : ℝ} {τMix : ℕ}
    (hg : IsLipschitzNoisyOperator g L σ)
    (hg_meas : Measurable (Function.uncurry g))
    {o : Fin N → ℤ → Ω → 𝒪} {ℱ : Fin N → Filtration ℕ mΩ} {κ : Fin N → Kernel 𝒪 𝒪}
    [∀ i, IsMarkovKernel (κ i)]
    (hobs : IsDasaMarkovObservations P g gbar o ℱ κ α σ τMix)
    (hroot_norm : ‖θStar‖ ≤ σ)
    (hL_ge1 : 1 ≤ L) (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hα_small : 96 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 ≤ 1)
    (hα_past : 25 * α * L ^ 2 * (τMix : ℝ) ≤ 1 / 4)
    (τ : Fin N → ℕ → ℕ) (θ₀ : Ω → E)
    (hθ0_meas : StronglyMeasurable[jointFiltration ℱ 0] θ₀)
    (hinit_norm : ∀ ω, ‖θ₀ ω‖ ≤ σ)
    (k : ℕ) :
    ∫ ω, driftError (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) k τMix ^ 2 ∂P ≤
      96 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
        (∫ ω, iterError (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) θStar k ^ 2 ∂P) +
        dasaDriftConstantGeneral L σ α N τMix := by
  have ho_meas := ho_jointFiltration_measurable hobs
  have hint_drift : Integrable (fun ω ↦
      driftError (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) k τMix ^ 2) P := by
    simp_rw [driftError_def]
    exact integrable_dasaIterate_diff_sq (P := P) hN hg hg_meas (le_of_lt hα₀) o ℱ ho_meas
      τ θ₀ θStar hθ0_meas hroot_norm hinit_norm (k : ℤ) ((k : ℤ) - (τMix : ℤ))
  have hint_err_k : Integrable (fun ω ↦
      iterError (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) θStar k ^ 2) P := by
    simp_rw [iterError_def]
    exact integrable_dasaIterate_sub_sq (P := P) hN hg hg_meas (le_of_lt hα₀) o ℱ ho_meas
      τ θ₀ θStar hθ0_meas hroot_norm hinit_norm (k : ℤ)
  calc
    ∫ ω, driftError (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) k τMix ^ 2 ∂P
        ≤ ∫ ω, (96 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
            iterError (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) θStar k ^ 2 +
            dasaDriftConstantGeneral L σ α N τMix) ∂P :=
          integral_mono hint_drift ((hint_err_k.const_mul _).add (integrable_const _)) fun ω ↦
            pathwise_drift_sq_bound hN hg hL_ge1 hα₀ hα₁ hα_small hα_past
              (fun i j ↦ o i j ω) τ (θ₀ ω) θStar hroot_norm k
    _ = 96 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
          (∫ ω, iterError (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) θStar k ^ 2 ∂P) +
          dasaDriftConstantGeneral L σ α N τMix := by
          rw [integral_add (hint_err_k.const_mul _) (integrable_const _), integral_const_mul]
          simp

/-- Weighted unconditional Lemma 2 (`\label{lemma:boundvk}`): for any $\mathcal{G}_k$-measurable
weight $w : \Omega \to [0, 1]$, $\mathbb{E}[w \|\mathbf{v}_k\|^2] \le
12 L^2 \mathbb{E}[w \delta_k^2] + D_{\mathrm{gen}} \mathbb{E}[w]$. -/
theorem bound_vk_sq_general_weighted {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} (hN : 1 ≤ N) {g : E → 𝒪 → E} {gbar : E → E} {θStar : E} {L σ α : ℝ} {τMix : ℕ}
    (hg : IsLipschitzNoisyOperator g L σ)
    (hg_meas : Measurable (Function.uncurry g))
    {o : Fin N → ℤ → Ω → 𝒪} {ℱ : Fin N → Filtration ℕ mΩ} {κ : Fin N → Kernel 𝒪 𝒪}
    [∀ i, IsMarkovKernel (κ i)]
    (hobs : IsDasaMarkovObservations P g gbar o ℱ κ α σ τMix)
    (hroot_norm : ‖θStar‖ ≤ σ) (hα₀ : 0 < α)
    (τ : Fin N → ℕ → ℕ) (θ₀ : Ω → E)
    (hθ0_meas : StronglyMeasurable[jointFiltration ℱ 0] θ₀)
    (hinit_norm : ∀ ω, ‖θ₀ ω‖ ≤ σ)
    (k : ℕ)
    (w : Ω → ℝ) (hw_meas : Measurable[jointFiltration ℱ k] w)
    (hw_nonneg : ∀ ω, 0 ≤ w ω) (hw_le : ∀ ω, w ω ≤ 1) :
    ∫ ω, w ω * ‖dasaDirection hN g α (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω))
      (fun i j ↦ o i j ω) τ k‖ ^ 2 ∂P ≤
      12 * L ^ 2 * (∫ ω, w ω * iterError (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω))
        θStar k ^ 2 ∂P) +
        dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P) := by
  let θ := fun ω ↦ dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)
  have ho_meas := ho_jointFiltration_measurable hobs
  have hm_k : jointFiltration ℱ k ≤ mΩ := (jointFiltration ℱ).le k
  have hw_aem : AEStronglyMeasurable w P := (hw_meas.mono hm_k le_rfl).aestronglyMeasurable
  have hw_bdd : ∀ᵐ ω ∂P, ‖w ω‖ ≤ 1 := Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (hw_nonneg ω)]; exact hw_le ω
  have hint_w : Integrable w P :=
    ((integrable_const (1 : ℝ)).bdd_mul hw_aem hw_bdd).congr
      (Filter.Eventually.of_forall fun ω ↦ mul_one (w ω))
  have hint_v := integrable_dasaDirection_sq (P := P) hN hg hg_meas hα₀ o ℱ ho_meas τ θ₀ θStar
    hθ0_meas hroot_norm hinit_norm k
  have hint_err : Integrable (fun ω ↦ iterError (θ ω) θStar k ^ 2) P := by
    simp_rw [iterError_def]
    exact integrable_dasaIterate_sub_sq (P := P) hN hg hg_meas (le_of_lt hα₀) o ℱ ho_meas
      τ θ₀ θStar hθ0_meas hroot_norm hinit_norm (k : ℤ)
  have hpt : ∀ ω, w ω * ‖dasaDirection hN g α (θ ω) (fun i j ↦ o i j ω) τ k‖ ^ 2 ≤
      12 * L ^ 2 * (w ω * iterError (θ ω) θStar k ^ 2) +
        dasaNoiseConstantGeneral L σ α N * w ω := by
    intro ω
    have hvk' := pathwise_vk_norm_sq_le_D (α := α) hN hg (θ ω) (fun i j ↦ o i j ω) τ θStar
      hroot_norm k
    have hmul := mul_le_mul_of_nonneg_left hvk' (hw_nonneg ω)
    linarith [show w ω * (12 * L ^ 2 * iterError (θ ω) θStar k ^ 2 +
      dasaNoiseConstantGeneral L σ α N) =
      12 * L ^ 2 * (w ω * iterError (θ ω) θStar k ^ 2) +
        dasaNoiseConstantGeneral L σ α N * w ω by ring]
  calc
    ∫ ω, w ω * ‖dasaDirection hN g α (θ ω) (fun i j ↦ o i j ω) τ k‖ ^ 2 ∂P
        ≤ ∫ ω, (12 * L ^ 2 * (w ω * iterError (θ ω) θStar k ^ 2) +
            dasaNoiseConstantGeneral L σ α N * w ω) ∂P :=
          integral_mono (hint_v.bdd_mul hw_aem hw_bdd)
            (((hint_err.bdd_mul hw_aem hw_bdd).const_mul _).add (hint_w.const_mul _)) hpt
    _ = 12 * L ^ 2 * (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
          dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P) := by
          rw [integral_add ((hint_err.bdd_mul hw_aem hw_bdd).const_mul _) (hint_w.const_mul _),
            integral_const_mul, integral_const_mul]

/-- Unconditional second-moment bound on $\mathbf{v}_k$ for arbitrary random active quorums
$\mathcal{I}_k(\omega)$: $\mathbb{E}[\|\mathbf{v}_k\|^2] \le 12 L^2 \mathbb{E}[\delta_k^2] +
D_{\mathrm{gen}}$. -/
theorem bound_vk_sq_general {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} (hN : 1 ≤ N) {g : E → 𝒪 → E} {gbar : E → E} {θStar : E} {L σ α : ℝ} {τMix : ℕ}
    (hg : IsLipschitzNoisyOperator g L σ) (hg_meas : Measurable (Function.uncurry g))
    {o : Fin N → ℤ → Ω → 𝒪} {ℱ : Fin N → Filtration ℕ mΩ} {κ : Fin N → Kernel 𝒪 𝒪}
    [∀ i, IsMarkovKernel (κ i)]
    (hobs : IsDasaMarkovObservations P g gbar o ℱ κ α σ τMix)
    (hroot_norm : ‖θStar‖ ≤ σ) (hα₀ : 0 < α) (τ : Fin N → ℕ → ℕ) (θ₀ : Ω → E)
    (hθ0_meas : StronglyMeasurable[jointFiltration ℱ 0] θ₀)
    (hinit_norm : ∀ ω, ‖θ₀ ω‖ ≤ σ) (k : ℕ) :
    ∫ ω, ‖dasaDirection hN g α
      (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) (fun i j ↦ o i j ω) τ k‖ ^ 2 ∂P ≤
      12 * L ^ 2 * (∫ ω, iterError
        (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) θStar k ^ 2 ∂P) +
        dasaNoiseConstantGeneral L σ α N := by
  have hw := bound_vk_sq_general_weighted P hN hg hg_meas hobs hroot_norm hα₀ τ θ₀ hθ0_meas
    hinit_norm k (fun _ ↦ 1) measurable_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
  simpa using hw

/-- Weighted Lemma 4 (`\label{eq:boundsGrouped}`): grouped drift bounds weighted by any
$\mathcal{G}_k$-measurable $w : \Omega \to [0, 1]$, holding for every $k \in \mathbb{N}$. -/
theorem bounds_grouped_weighted {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} (hN : 1 ≤ N) {g : E → 𝒪 → E} {gbar : E → E} {θStar : E} {L σ α : ℝ} {τMix : ℕ}
    (hg : IsLipschitzNoisyOperator g L σ) (hg_meas : Measurable (Function.uncurry g))
    {o : Fin N → ℤ → Ω → 𝒪} {ℱ : Fin N → Filtration ℕ mΩ} {κ : Fin N → Kernel 𝒪 𝒪}
    [∀ i, IsMarkovKernel (κ i)]
    (hobs : IsDasaMarkovObservations P g gbar o ℱ κ α σ τMix)
    (hroot_norm : ‖θStar‖ ≤ σ) (hL_ge1 : 1 ≤ L) (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hα_small : 768 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 ≤ 1)
    (hα_past : 25 * α * L ^ 2 * (τMix : ℝ) ≤ 1 / 4)
    (τ : Fin N → ℕ → ℕ) (θ₀ : Ω → E)
    (hθ0_meas : StronglyMeasurable[jointFiltration ℱ 0] θ₀)
    (hinit_norm : ∀ ω, ‖θ₀ ω‖ ≤ σ) (k τMax : ℕ) (τTilde : Ω → ℕ)
    (hτ_meas : Measurable[jointFiltration ℱ k] τTilde) (hτ_le : ∀ ω, τTilde ω ≤ τMax)
    (hact_staleness : ∀ ω,
      driftError (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) k (τTilde ω) ≤
        dasaThreshold α N)
    (w : Ω → ℝ) (hw_meas : Measurable[jointFiltration ℱ k] w)
    (hw_nonneg : ∀ ω, 0 ≤ w ω) (hw_le : ∀ ω, w ω ≤ 1) :
    (∫ ω, w ω * driftError (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω))
        ((k : ℤ) - (τTilde ω : ℤ)) τMix ^ 2 ∂P ≤
      192 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
        (∫ ω, w ω * iterError (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω))
          θStar k ^ 2 ∂P) +
        9 * dasaDriftConstantGeneral L σ α N τMix * (∫ ω, w ω ∂P)) ∧
    (∫ ω, w ω * driftError (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω))
        k ((τMix : ℤ) + (τTilde ω : ℤ)) ^ 2 ∂P ≤
      384 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
        (∫ ω, w ω * iterError (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω))
          θStar k ^ 2 ∂P) +
        (18 * dasaDriftConstantGeneral L σ α N τMix + 2 * dasaThreshold α N ^ 2) *
          (∫ ω, w ω ∂P)) ∧
    (∫ ω, w ω * iterError (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω))
        θStar ((k : ℤ) - (τMix : ℤ) - (τTilde ω : ℤ)) ^ 2 ∂P ≤
      3 * (∫ ω, w ω * iterError (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω))
        θStar k ^ 2 ∂P) +
        (36 * dasaDriftConstantGeneral L σ α N τMix + 4 * dasaThreshold α N ^ 2) *
          (∫ ω, w ω ∂P)) := by
  let θ := fun ω ↦ dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)
  have ho_meas := ho_jointFiltration_measurable hobs
  have hm_k : jointFiltration ℱ k ≤ mΩ := (jointFiltration ℱ).le k
  have hw_aem : AEStronglyMeasurable w P := (hw_meas.mono hm_k le_rfl).aestronglyMeasurable
  have hw_bdd : ∀ᵐ ω ∂P, ‖w ω‖ ≤ 1 := Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (hw_nonneg ω)]; exact hw_le ω
  have hint_w : Integrable w P :=
    ((integrable_const (1 : ℝ)).bdd_mul hw_aem hw_bdd).congr
      (Filter.Eventually.of_forall fun ω ↦ mul_one (w ω))
  have hw_int_nonneg : 0 ≤ ∫ ω, w ω ∂P := integral_nonneg hw_nonneg
  have hε_nonneg : 0 ≤ dasaThreshold α N := dasaThreshold_nonneg (le_of_lt hα₀) N
  have hD_nonneg : 0 ≤ dasaNoiseConstantGeneral L σ α N := dasaNoiseConstantGeneral_nonneg L σ α N
  have h96_small : 96 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 ≤ 1 := by
    have : 0 ≤ α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 := by positivity
    linarith
  have hD_ge : 12 * L ^ 2 * dasaThreshold α N ^ 2 ≤ dasaNoiseConstantGeneral L σ α N := by
    rw [dasaNoiseConstantGeneral_def]
    have h1 : 0 ≤ 48 * L ^ 2 * σ ^ 2 := by positivity
    linarith
  have hB_ge : 192 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 * dasaThreshold α N ^ 2 ≤
      8 * dasaDriftConstantGeneral L σ α N τMix := by
    have h8B : 8 * dasaDriftConstantGeneral L σ α N τMix =
        192 * α ^ 2 * (τMix : ℝ) ^ 2 * dasaNoiseConstantGeneral L σ α N := by
      rw [dasaDriftConstantGeneral_def]; ring
    have hmul := mul_le_mul_of_nonneg_left hD_ge
      (show 0 ≤ 16 * α ^ 2 * (τMix : ℝ) ^ 2 by positivity)
    have hring1 : 16 * α ^ 2 * (τMix : ℝ) ^ 2 * (12 * L ^ 2 * dasaThreshold α N ^ 2) =
        192 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 * dasaThreshold α N ^ 2 := by ring
    have hmul2 : 16 * α ^ 2 * (τMix : ℝ) ^ 2 * dasaNoiseConstantGeneral L σ α N ≤
        192 * α ^ 2 * (τMix : ℝ) ^ 2 * dasaNoiseConstantGeneral L σ α N :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg α, sq_nonneg (τMix : ℝ)]) hD_nonneg
    linarith
  have hint_curr : Integrable (fun ω ↦ iterError (θ ω) θStar k ^ 2) P := by
    simp_rw [iterError_def]
    exact integrable_dasaIterate_sub_sq (P := P) hN hg hg_meas (le_of_lt hα₀) o ℱ ho_meas
      τ θ₀ θStar hθ0_meas hroot_norm hinit_norm (k : ℤ)
  have hint_sub_err : Integrable
      (fun ω ↦ iterError (θ ω) θStar ((k : ℤ) - (τTilde ω : ℤ)) ^ 2) P := by
    refine integrable_piecewise_nat hm_k hτ_meas hτ_le
      (fun d ω ↦ iterError (θ ω) θStar ((k : ℤ) - (d : ℤ)) ^ 2) fun d _ ↦ ?_
    simp_rw [iterError_def]
    exact integrable_dasaIterate_sub_sq (P := P) hN hg hg_meas (le_of_lt hα₀) o ℱ ho_meas
      τ θ₀ θStar hθ0_meas hroot_norm hinit_norm ((k : ℤ) - (d : ℤ))
  have hint_sub_drift : Integrable
      (fun ω ↦ driftError (θ ω) ((k : ℤ) - (τTilde ω : ℤ)) τMix ^ 2) P := by
    refine integrable_piecewise_nat hm_k hτ_meas hτ_le
      (fun d ω ↦ driftError (θ ω) ((k : ℤ) - (d : ℤ)) τMix ^ 2) fun d _ ↦ ?_
    simp_rw [driftError_def]
    exact integrable_dasaIterate_diff_sq (P := P) hN hg hg_meas (le_of_lt hα₀) o ℱ ho_meas
      τ θ₀ θStar hθ0_meas hroot_norm hinit_norm
      ((k : ℤ) - (d : ℤ)) ((k : ℤ) - (d : ℤ) - (τMix : ℤ))
  have hint_tot_drift : Integrable
      (fun ω ↦ driftError (θ ω) k ((τMix : ℤ) + (τTilde ω : ℤ)) ^ 2) P := by
    refine integrable_piecewise_nat hm_k hτ_meas hτ_le
      (fun d ω ↦ driftError (θ ω) k ((τMix : ℤ) + (d : ℤ)) ^ 2) fun d _ ↦ ?_
    simp_rw [driftError_def]
    exact integrable_dasaIterate_diff_sq (P := P) hN hg hg_meas (le_of_lt hα₀) o ℱ ho_meas
      τ θ₀ θStar hθ0_meas hroot_norm hinit_norm
      (k : ℤ) ((k : ℤ) - ((τMix : ℤ) + (d : ℤ)))
  have hint_tot_err : Integrable
      (fun ω ↦ iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (τTilde ω : ℤ)) ^ 2) P := by
    refine integrable_piecewise_nat hm_k hτ_meas hτ_le
      (fun d ω ↦ iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (d : ℤ)) ^ 2) fun d _ ↦ ?_
    simp_rw [iterError_def]
    exact integrable_dasaIterate_sub_sq (P := P) hN hg hg_meas (le_of_lt hα₀) o ℱ ho_meas
      τ θ₀ θStar hθ0_meas hroot_norm hinit_norm ((k : ℤ) - (τMix : ℤ) - (d : ℤ))
  have hdrift_sub : ∫ ω, w ω * driftError (θ ω) ((k : ℤ) - (τTilde ω : ℤ)) τMix ^ 2 ∂P ≤
      96 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
        (∫ ω, w ω * iterError (θ ω) θStar ((k : ℤ) - (τTilde ω : ℤ)) ^ 2 ∂P) +
        dasaDriftConstantGeneral L σ α N τMix * (∫ ω, w ω ∂P) := by
    have hpt : ∀ ω, w ω * driftError (θ ω) ((k : ℤ) - (τTilde ω : ℤ)) τMix ^ 2 ≤
        96 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
          (w ω * iterError (θ ω) θStar ((k : ℤ) - (τTilde ω : ℤ)) ^ 2) +
          dasaDriftConstantGeneral L σ α N τMix * w ω := by
      intro ω
      have h0 := pathwise_drift_int_sq_bound hN hg hL_ge1 hα₀ hα₁ h96_small hα_past
        (fun i j ↦ o i j ω) τ (θ₀ ω) θStar hroot_norm ((k : ℤ) - (τTilde ω : ℤ))
      have hmul := mul_le_mul_of_nonneg_left h0 (hw_nonneg ω)
      linarith [show w ω * (96 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
        iterError (θ ω) θStar ((k : ℤ) - (τTilde ω : ℤ)) ^ 2 +
        dasaDriftConstantGeneral L σ α N τMix) =
        96 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
          (w ω * iterError (θ ω) θStar ((k : ℤ) - (τTilde ω : ℤ)) ^ 2) +
          dasaDriftConstantGeneral L σ α N τMix * w ω by ring]
    calc
      ∫ ω, w ω * driftError (θ ω) ((k : ℤ) - (τTilde ω : ℤ)) τMix ^ 2 ∂P
          ≤ ∫ ω, (96 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
              (w ω * iterError (θ ω) θStar ((k : ℤ) - (τTilde ω : ℤ)) ^ 2) +
              dasaDriftConstantGeneral L σ α N τMix * w ω) ∂P :=
            integral_mono (hint_sub_drift.bdd_mul hw_aem hw_bdd)
              (((hint_sub_err.bdd_mul hw_aem hw_bdd).const_mul _).add (hint_w.const_mul _)) hpt
      _ = 96 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
            (∫ ω, w ω * iterError (θ ω) θStar ((k : ℤ) - (τTilde ω : ℤ)) ^ 2 ∂P) +
            dasaDriftConstantGeneral L σ α N τMix * (∫ ω, w ω ∂P) := by
            rw [integral_add ((hint_sub_err.bdd_mul hw_aem hw_bdd).const_mul _)
              (hint_w.const_mul _), integral_const_mul, integral_const_mul]
  have hsub_err_le : ∫ ω, w ω * iterError (θ ω) θStar ((k : ℤ) - (τTilde ω : ℤ)) ^ 2 ∂P ≤
      2 * (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
        2 * dasaThreshold α N ^ 2 * (∫ ω, w ω ∂P) := by
    have hpt : ∀ ω, w ω * iterError (θ ω) θStar ((k : ℤ) - (τTilde ω : ℤ)) ^ 2 ≤
        2 * (w ω * iterError (θ ω) θStar k ^ 2) + 2 * dasaThreshold α N ^ 2 * w ω := by
      intro ω
      rw [iterError_def, iterError_def]
      have heq : θ ω ((k : ℤ) - (τTilde ω : ℤ)) - θStar =
          (θ ω k - θStar) + (θ ω ((k : ℤ) - (τTilde ω : ℤ)) - θ ω k) := by abel
      rw [heq]
      have h1 := norm_add_two_sq_le (θ ω k - θStar) (θ ω ((k : ℤ) - (τTilde ω : ℤ)) - θ ω k)
      have h2 := hact_staleness ω
      rw [driftError_def, norm_sub_rev] at h2
      have hsq : ‖θ ω ((k : ℤ) - (τTilde ω : ℤ)) - θ ω k‖ ^ 2 ≤ dasaThreshold α N ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hε_nonneg]; exact h2)
      have hmul := mul_le_mul_of_nonneg_left (show ‖(θ ω k - θStar) +
        (θ ω ((k : ℤ) - (τTilde ω : ℤ)) - θ ω k)‖ ^ 2 ≤
        2 * ‖θ ω k - θStar‖ ^ 2 + 2 * dasaThreshold α N ^ 2 by linarith) (hw_nonneg ω)
      linarith [show w ω * (2 * ‖θ ω k - θStar‖ ^ 2 + 2 * dasaThreshold α N ^ 2) =
        2 * (w ω * ‖θ ω k - θStar‖ ^ 2) + 2 * dasaThreshold α N ^ 2 * w ω by ring]
    calc
      ∫ ω, w ω * iterError (θ ω) θStar ((k : ℤ) - (τTilde ω : ℤ)) ^ 2 ∂P
          ≤ ∫ ω, (2 * (w ω * iterError (θ ω) θStar k ^ 2) + 2 * dasaThreshold α N ^ 2 * w ω) ∂P :=
            integral_mono (hint_sub_err.bdd_mul hw_aem hw_bdd)
              (((hint_curr.bdd_mul hw_aem hw_bdd).const_mul _).add (hint_w.const_mul _)) hpt
      _ = 2 * (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
            2 * dasaThreshold α N ^ 2 * (∫ ω, w ω ∂P) := by
            rw [integral_add ((hint_curr.bdd_mul hw_aem hw_bdd).const_mul _)
              (hint_w.const_mul _), integral_const_mul, integral_const_mul]
  have hpart1 : ∫ ω, w ω * driftError (θ ω) ((k : ℤ) - (τTilde ω : ℤ)) τMix ^ 2 ∂P ≤
      192 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
        (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
        9 * dasaDriftConstantGeneral L σ α N τMix * (∫ ω, w ω ∂P) := by
    have hmul := mul_le_mul_of_nonneg_left hsub_err_le
      (show 0 ≤ 96 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 by positivity)
    have hmul_w := mul_le_mul_of_nonneg_right hB_ge hw_int_nonneg
    linarith [show 96 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
      (2 * (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
        2 * dasaThreshold α N ^ 2 * (∫ ω, w ω ∂P)) =
      192 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
        (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
        (192 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 * dasaThreshold α N ^ 2) * (∫ ω, w ω ∂P) by ring,
      show (8 * dasaDriftConstantGeneral L σ α N τMix) * (∫ ω, w ω ∂P) +
        dasaDriftConstantGeneral L σ α N τMix * (∫ ω, w ω ∂P) =
        9 * dasaDriftConstantGeneral L σ α N τMix * (∫ ω, w ω ∂P) by ring]
  have hpart2 : ∫ ω, w ω * driftError (θ ω) k ((τMix : ℤ) + (τTilde ω : ℤ)) ^ 2 ∂P ≤
      384 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
        (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
        (18 * dasaDriftConstantGeneral L σ α N τMix + 2 * dasaThreshold α N ^ 2) *
          (∫ ω, w ω ∂P) := by
    have hpt : ∀ ω, w ω * driftError (θ ω) k ((τMix : ℤ) + (τTilde ω : ℤ)) ^ 2 ≤
        2 * dasaThreshold α N ^ 2 * w ω +
          2 * (w ω * driftError (θ ω) ((k : ℤ) - (τTilde ω : ℤ)) τMix ^ 2) := by
      intro ω
      rw [driftError_def, driftError_def]
      have hsub_assoc : (k : ℤ) - ((τMix : ℤ) + (τTilde ω : ℤ)) =
          (k : ℤ) - (τTilde ω : ℤ) - (τMix : ℤ) := by ring
      rw [hsub_assoc]
      have heq : θ ω k - θ ω ((k : ℤ) - (τTilde ω : ℤ) - (τMix : ℤ)) =
          (θ ω k - θ ω ((k : ℤ) - (τTilde ω : ℤ))) +
            (θ ω ((k : ℤ) - (τTilde ω : ℤ)) - θ ω ((k : ℤ) - (τTilde ω : ℤ) - (τMix : ℤ))) := by
        abel
      rw [heq]
      have h1 := norm_add_two_sq_le
        (θ ω k - θ ω ((k : ℤ) - (τTilde ω : ℤ)))
        (θ ω ((k : ℤ) - (τTilde ω : ℤ)) - θ ω ((k : ℤ) - (τTilde ω : ℤ) - (τMix : ℤ)))
      have h2 := hact_staleness ω
      rw [driftError_def] at h2
      have hsq : ‖θ ω k - θ ω ((k : ℤ) - (τTilde ω : ℤ))‖ ^ 2 ≤ dasaThreshold α N ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hε_nonneg]; exact h2)
      have hmul := mul_le_mul_of_nonneg_left (show ‖(θ ω k - θ ω ((k : ℤ) - (τTilde ω : ℤ))) +
        (θ ω ((k : ℤ) - (τTilde ω : ℤ)) - θ ω ((k : ℤ) - (τTilde ω : ℤ) - (τMix : ℤ)))‖ ^ 2 ≤
        2 * dasaThreshold α N ^ 2 +
          2 * ‖θ ω ((k : ℤ) - (τTilde ω : ℤ)) - θ ω ((k : ℤ) - (τTilde ω : ℤ) - (τMix : ℤ))‖ ^ 2 by
        linarith) (hw_nonneg ω)
      linarith [show w ω * (2 * dasaThreshold α N ^ 2 +
        2 * ‖θ ω ((k : ℤ) - (τTilde ω : ℤ)) - θ ω ((k : ℤ) - (τTilde ω : ℤ) - (τMix : ℤ))‖ ^ 2) =
        2 * dasaThreshold α N ^ 2 * w ω +
          2 * (w ω * ‖θ ω ((k : ℤ) - (τTilde ω : ℤ)) -
            θ ω ((k : ℤ) - (τTilde ω : ℤ) - (τMix : ℤ))‖ ^ 2) by ring]
    have hint2 : ∫ ω, w ω * driftError (θ ω) k ((τMix : ℤ) + (τTilde ω : ℤ)) ^ 2 ∂P ≤
        2 * dasaThreshold α N ^ 2 * (∫ ω, w ω ∂P) +
          2 * ∫ ω, w ω * driftError (θ ω) ((k : ℤ) - (τTilde ω : ℤ)) τMix ^ 2 ∂P := by
      calc
        _ ≤ ∫ ω, (2 * dasaThreshold α N ^ 2 * w ω +
              2 * (w ω * driftError (θ ω) ((k : ℤ) - (τTilde ω : ℤ)) τMix ^ 2)) ∂P :=
              integral_mono (hint_tot_drift.bdd_mul hw_aem hw_bdd)
                ((hint_w.const_mul _).add ((hint_sub_drift.bdd_mul hw_aem hw_bdd).const_mul _)) hpt
        _ = 2 * dasaThreshold α N ^ 2 * (∫ ω, w ω ∂P) +
              2 * ∫ ω, w ω * driftError (θ ω) ((k : ℤ) - (τTilde ω : ℤ)) τMix ^ 2 ∂P := by
              rw [integral_add (hint_w.const_mul _)
                ((hint_sub_drift.bdd_mul hw_aem hw_bdd).const_mul _),
                integral_const_mul, integral_const_mul]
    linarith [show 2 * dasaThreshold α N ^ 2 * (∫ ω, w ω ∂P) +
      2 * (192 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
        (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
        9 * dasaDriftConstantGeneral L σ α N τMix * (∫ ω, w ω ∂P)) =
      384 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
        (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
        (18 * dasaDriftConstantGeneral L σ α N τMix + 2 * dasaThreshold α N ^ 2) *
          (∫ ω, w ω ∂P) by ring]
  have hpart3 :
      ∫ ω, w ω * iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (τTilde ω : ℤ)) ^ 2 ∂P ≤
        3 * (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
          (36 * dasaDriftConstantGeneral L σ α N τMix + 4 * dasaThreshold α N ^ 2) *
            (∫ ω, w ω ∂P) := by
    have hpt : ∀ ω, w ω * iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (τTilde ω : ℤ)) ^ 2 ≤
        2 * (w ω * iterError (θ ω) θStar k ^ 2) +
          2 * (w ω * driftError (θ ω) k ((τMix : ℤ) + (τTilde ω : ℤ)) ^ 2) := by
      intro ω
      rw [iterError_def, iterError_def, driftError_def]
      have hsub_assoc : (k : ℤ) - ((τMix : ℤ) + (τTilde ω : ℤ)) =
          (k : ℤ) - (τMix : ℤ) - (τTilde ω : ℤ) := by ring
      rw [hsub_assoc]
      have heq : θ ω ((k : ℤ) - (τMix : ℤ) - (τTilde ω : ℤ)) - θStar =
          (θ ω k - θStar) + (θ ω ((k : ℤ) - (τMix : ℤ) - (τTilde ω : ℤ)) - θ ω k) := by abel
      rw [heq, norm_sub_rev (θ ω k) (θ ω ((k : ℤ) - (τMix : ℤ) - (τTilde ω : ℤ)))]
      have hadd2 := norm_add_two_sq_le
        (θ ω k - θStar) (θ ω ((k : ℤ) - (τMix : ℤ) - (τTilde ω : ℤ)) - θ ω k)
      have hmul := mul_le_mul_of_nonneg_left hadd2 (hw_nonneg ω)
      linarith [show w ω * (2 * (‖θ ω k - θStar‖ ^ 2 +
        ‖θ ω ((k : ℤ) - (τMix : ℤ) - (τTilde ω : ℤ)) - θ ω k‖ ^ 2)) =
        2 * (w ω * ‖θ ω k - θStar‖ ^ 2) +
          2 * (w ω * ‖θ ω ((k : ℤ) - (τMix : ℤ) - (τTilde ω : ℤ)) - θ ω k‖ ^ 2) by ring]
    have hint3 :
        ∫ ω, w ω * iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (τTilde ω : ℤ)) ^ 2 ∂P ≤
          2 * (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
            2 * ∫ ω, w ω * driftError (θ ω) k ((τMix : ℤ) + (τTilde ω : ℤ)) ^ 2 ∂P := by
      calc
        _ ≤ ∫ ω, (2 * (w ω * iterError (θ ω) θStar k ^ 2) +
              2 * (w ω * driftError (θ ω) k ((τMix : ℤ) + (τTilde ω : ℤ)) ^ 2)) ∂P :=
              integral_mono (hint_tot_err.bdd_mul hw_aem hw_bdd)
                (((hint_curr.bdd_mul hw_aem hw_bdd).const_mul _).add
                  ((hint_tot_drift.bdd_mul hw_aem hw_bdd).const_mul _)) hpt
        _ = 2 * (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
              2 * ∫ ω, w ω * driftError (θ ω) k ((τMix : ℤ) + (τTilde ω : ℤ)) ^ 2 ∂P := by
              rw [integral_add ((hint_curr.bdd_mul hw_aem hw_bdd).const_mul _)
                ((hint_tot_drift.bdd_mul hw_aem hw_bdd).const_mul _),
                integral_const_mul, integral_const_mul]
    have hcurr_nonneg : 0 ≤ ∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P :=
      integral_nonneg fun ω ↦ mul_nonneg (hw_nonneg ω) (sq_nonneg _)
    have hsmall_curr := mul_le_mul_of_nonneg_right hα_small hcurr_nonneg
    linarith [show 2 * (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
      2 * (384 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
        (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
        (18 * dasaDriftConstantGeneral L σ α N τMix + 2 * dasaThreshold α N ^ 2) *
          (∫ ω, w ω ∂P)) =
      2 * (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
        768 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
          (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
        (36 * dasaDriftConstantGeneral L σ α N τMix + 4 * dasaThreshold α N ^ 2) *
          (∫ ω, w ω ∂P) by ring]
  exact ⟨hpart1, hpart2, hpart3⟩

/-- Lemma 4 (`\label{eq:boundsGrouped}`): grouped drift bounds for any active random delay
$\tilde{\tau}(\omega)$ satisfying $\|\boldsymbol{\theta}_{k-\tilde{\tau}} -
\boldsymbol{\theta}_k\| \le \epsilon$, holding for every $k \in \mathbb{N}$. -/
theorem bounds_grouped {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} (hN : 1 ≤ N) {g : E → 𝒪 → E} {gbar : E → E} {θStar : E} {L σ α : ℝ} {τMix : ℕ}
    (hg : IsLipschitzNoisyOperator g L σ) (hg_meas : Measurable (Function.uncurry g))
    {o : Fin N → ℤ → Ω → 𝒪} {ℱ : Fin N → Filtration ℕ mΩ} {κ : Fin N → Kernel 𝒪 𝒪}
    [∀ i, IsMarkovKernel (κ i)]
    (hobs : IsDasaMarkovObservations P g gbar o ℱ κ α σ τMix)
    (hroot_norm : ‖θStar‖ ≤ σ) (hL_ge1 : 1 ≤ L) (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hα_small : 768 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 ≤ 1)
    (hα_past : 25 * α * L ^ 2 * (τMix : ℝ) ≤ 1 / 4)
    (τ : Fin N → ℕ → ℕ) (θ₀ : Ω → E)
    (hθ0_meas : StronglyMeasurable[jointFiltration ℱ 0] θ₀)
    (hinit_norm : ∀ ω, ‖θ₀ ω‖ ≤ σ) (k τMax : ℕ) (τTilde : Ω → ℕ)
    (hτ_meas : Measurable[jointFiltration ℱ k] τTilde) (hτ_le : ∀ ω, τTilde ω ≤ τMax)
    (hact_staleness : ∀ ω,
      driftError (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) k (τTilde ω) ≤
        dasaThreshold α N) :
    (∫ ω, driftError (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω))
        ((k : ℤ) - (τTilde ω : ℤ)) τMix ^ 2 ∂P ≤
      192 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
        (∫ ω, iterError (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) θStar k ^ 2 ∂P) +
        9 * dasaDriftConstantGeneral L σ α N τMix) ∧
    (∫ ω, driftError (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω))
        k ((τMix : ℤ) + (τTilde ω : ℤ)) ^ 2 ∂P ≤
      384 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
        (∫ ω, iterError (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) θStar k ^ 2 ∂P) +
        18 * dasaDriftConstantGeneral L σ α N τMix + 2 * dasaThreshold α N ^ 2) ∧
    (∫ ω, iterError (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω))
        θStar ((k : ℤ) - (τMix : ℤ) - (τTilde ω : ℤ)) ^ 2 ∂P ≤
      3 * (∫ ω, iterError (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) θStar k ^ 2 ∂P) +
        36 * dasaDriftConstantGeneral L σ α N τMix + 4 * dasaThreshold α N ^ 2) := by
  simpa [add_assoc] using bounds_grouped_weighted P hN hg hg_meas hobs hroot_norm hL_ge1 hα₀ hα₁
    hα_small hα_past τ θ₀ hθ0_meas hinit_norm k τMax τTilde hτ_meas hτ_le hact_staleness
    (fun _ ↦ 1) measurable_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
end Papers.arxiv_2403_17247
