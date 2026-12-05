module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qihao Zhou, Haishan Ye, Luo Luo,
   "Near-Optimal Distributed Minimax Optimization under the Second-Order Similarity",
   arXiv:2405.16126, https://arxiv.org/abs/2405.16126. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Martingale.InnerProductSupremum
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.ConditionalExpectation

/-!
# Martingale Supremum Inequality and Finite-Population Mini-Batch Variance Bounds

Probability tools supporting the convergence analysis of Stochastic Variance-Reduced Optimistic
Gradient Sliding (SVOGS):

1. **Martingale inner-product supremum inequality**: for a martingale-difference
   sequence $\{r^{k+1}\}$ adapted to a filtration $\mathcal{F} = \{\mathcal{F}_k\}_{k \ge 0}$ in a
   real Hilbert space $E$ with $\mathbb{E}[r^{k+1} \mid \mathcal{F}_k] = 0$ and any point $x^0$ and
   bounded/compact set $\mathcal{C} \subseteq E$, the auxiliary proximal sequence
   $w^0 = x^0$, $w^{k+1} = w^k + r^{k+1}$ (or with arbitrary scaling $\beta > 0$,
   $w^{k+1} = w^k + \beta^{-1} r^{k+1}$) yields the Alacaoglu–Malitsky (2022) bound
   $$\mathbb{E}\Bigl[\sup_{x \in \mathcal{C}} \sum_{k=0}^{K-1} \langle r^{k+1}, x \rangle\Bigr]
     \le \sup_{x \in \mathcal{C}} \frac{\beta}{2} \|x^0 - x\|^2
       + \frac{1}{2\beta} \sum_{k=0}^{K-1} \mathbb{E}[\|r^{k+1}\|^2]$$
   (with $\beta = 1$ recovering Lemma `\label{lem:mar}` verbatim).
2. **Independent uniform with-replacement mini-batch sampling**: for `b ≥ 1` i.i.d. uniform draws
   $j_1, \dots, j_b \in \mathrm{Fin}\ n$ ($n \ge 1$) and any family of vectors $v : \mathrm{Fin}\ n
   \to E$, the mini-batch average $\bar{v}_S = \frac{1}{b} \sum_{m=1}^b v(j_m)$ is unbiased with
   exact variance identity
   $$\mathbb{E}\Bigl[\Bigl\|\frac{1}{b}\sum_{m=1}^b v(j_m) - \bar{v}\Bigr\|^2\Bigr]
     = \frac{1}{b n} \sum_{i=1}^n \|v(i) - \bar{v}\|^2.$$
3. **Bernoulli snapshot variance identity**: for a Bernoulli($p$) update $w^+ = u$ with probability
   $p$ and $w^+ = w$ with probability $1 - p$, the centered update $r = p u + (1 - p) w - w^+$ has
   mean zero and second moment $p (1 - p) \|u - w\|^2$.

## Main declarations

- `Papers.arxiv_2405_16126.sum_inner_le_of_auxMirrorSeq`: deterministic mirror-descent /
  auxiliary-sequence identity $\sum_{k=0}^{K-1} \langle r_k, x \rangle \le \frac{\beta}{2}\|x^0 -
  x\|^2 + \frac{1}{2\beta} \sum_{k=0}^{K-1} \|r_k\|^2 + \sum_{k=0}^{K-1} \langle r_k, w_k \rangle$.
- `Papers.arxiv_2405_16126.integral_sSup_sum_inner_le_scaled`,
  `Papers.arxiv_2405_16126.integral_sSup_sum_inner_le`: Lemma `\label{lem:mar}` (scaled and
  unit-scale martingale inner-product supremum inequalities).
- `Papers.arxiv_2405_16126.uniformBatchExp`, `Papers.arxiv_2405_16126.batchAvg`,
  `Papers.arxiv_2405_16126.uniformBatchExp_batchAvg`,
  `Papers.arxiv_2405_16126.uniformBatchExp_norm_batchAvg_sub_sq`: unbiasedness and exact $1/b$
  variance identity for i.i.d. uniform with-replacement mini-batch sampling.
- `Papers.arxiv_2405_16126.bernoulli_centered_norm_sq`: exact variance identity
  $p \|p u + (1 - p) w - u\|^2 + (1 - p) \|p u + (1 - p) w - w\|^2 = p(1 - p)\|u - w\|^2$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2405.16126`):
- Appendix A (`\label{lem:mar}`, lines 726–732).
- Appendix C.1 (mini-batch variance computation in `\label{lem:lem1prooflem1}`, lines 835–844).
- Appendix C.2 (Bernoulli snapshot variance in `\label{lem:thm1prooflem2}`, lines 1192–1205).

## Formalization notes

None.
-/

public section

open Filter Set Topology Finset MeasureTheory
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2405_16126

/-! ### Martingale Inner-Product Supremum Inequality -/

section MartingaleSup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Auxiliary unconstrained mirror-descent sequence $w_0 = x_0$,
$w_{k+1} = w_k + \beta^{-1} r_k$ used to decouple the random maximizer $x \in \mathcal{C}$ from
the martingale sum $\sum_{k=0}^{K-1} \langle r_k, x \rangle$. -/
noncomputable abbrev auxMirrorSeq (x₀ : E) (β : ℝ) (r : ℕ → E) : ℕ → E :=
  PaperLib.MeasureTheory.auxMirrorSeq x₀ β r

/-- Definitional unfolding of `auxMirrorSeq` at `0`. -/
public theorem auxMirrorSeq_zero (x₀ : E) (β : ℝ) (r : ℕ → E) :
    auxMirrorSeq x₀ β r 0 = x₀ :=
  PaperLib.MeasureTheory.auxMirrorSeq_zero x₀ β r

/-- Definitional unfolding of `auxMirrorSeq` at `k + 1`. -/
public theorem auxMirrorSeq_succ (x₀ : E) (β : ℝ) (r : ℕ → E) (k : ℕ) :
    auxMirrorSeq x₀ β r (k + 1) = auxMirrorSeq x₀ β r k + β⁻¹ • r k :=
  PaperLib.MeasureTheory.auxMirrorSeq_succ x₀ β r k

/-- One-step algebraic identity for `auxMirrorSeq`:
$$\langle r_k, x - w_k \rangle = \frac{\beta}{2}\|w_k - x\|^2 - \frac{\beta}{2}\|w_{k+1} - x\|^2
  + \frac{1}{2\beta}\|r_k\|^2.$$ -/
public theorem inner_sub_auxMirrorSeq_eq (x₀ x : E) {β : ℝ} (hβ : β ≠ 0) (r : ℕ → E) (k : ℕ) :
    inner ℝ (r k) (x - auxMirrorSeq x₀ β r k) =
      (β / 2) * ‖auxMirrorSeq x₀ β r k - x‖ ^ 2 -
      (β / 2) * ‖auxMirrorSeq x₀ β r (k + 1) - x‖ ^ 2 +
      (2 * β)⁻¹ * ‖r k‖ ^ 2 :=
  PaperLib.MeasureTheory.inner_sub_auxMirrorSeq_eq x₀ x hβ r k

/-- Deterministic telescoping bound for any sequence `r : ℕ → E`, anchor `x₀ : E`, weight `β > 0`,
horizon `K : ℕ`, and target `x : E`:
$$\sum_{k=0}^{K-1} \langle r_k, x \rangle \le \frac{\beta}{2}\|x_0 - x\|^2 +
  \frac{1}{2\beta}\sum_{k=0}^{K-1}\|r_k\|^2 + \sum_{k=0}^{K-1}\langle r_k, w_k \rangle.$$ -/
public theorem sum_inner_le_of_auxMirrorSeq (x₀ x : E) {β : ℝ} (hβ : 0 < β) (r : ℕ → E) (K : ℕ) :
    ∑ k ∈ Finset.range K, inner ℝ (r k) x ≤
      (β / 2) * ‖x₀ - x‖ ^ 2 +
      (2 * β)⁻¹ * ∑ k ∈ Finset.range K, ‖r k‖ ^ 2 +
      ∑ k ∈ Finset.range K, inner ℝ (r k) (auxMirrorSeq x₀ β r k) :=
  PaperLib.MeasureTheory.sum_inner_le_of_auxMirrorSeq x₀ x hβ r K

/-- Measurability of `auxMirrorSeq` with respect to a filtration `ℱ`: if `r k` is strongly
`ℱ (k + 1)`-measurable for all `k`, then `auxMirrorSeq x₀ β (fun k ↦ r k ω) k` is strongly
`ℱ k`-measurable for all `k`. -/
public theorem stronglyMeasurable_auxMirrorSeq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} (x₀ : E) (β : ℝ) {r : ℕ → Ω → E}
    (hr : ∀ k, StronglyMeasurable[ℱ (k + 1)] (r k)) (k : ℕ) :
    StronglyMeasurable[ℱ k] (fun ω ↦ auxMirrorSeq x₀ β (fun j ↦ r j ω) k) :=
  PaperLib.MeasureTheory.stronglyMeasurable_auxMirrorSeq x₀ β hr k

/-- Square-integrability (`MemLp · 2`) of `auxMirrorSeq` when each increment `r k` is in `L²`. -/
public theorem memLp_auxMirrorSeq {Ω : Type*} {_mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] (x₀ : E) (β : ℝ) {r : ℕ → Ω → E}
    (hr : ∀ k, MemLp (r k) 2 μ) (k : ℕ) :
    MemLp (fun ω ↦ auxMirrorSeq x₀ β (fun j ↦ r j ω) k) 2 μ :=
  PaperLib.MeasureTheory.memLp_auxMirrorSeq x₀ β hr k

/-- **Scaled Martingale Inner-Product Supremum Inequality** (generalized `\label{lem:mar}`):
for a Hilbert-space martingale-difference sequence `r : ℕ → Ω → E` in $L^2(\mu)$ with respect to a
filtration `ℱ` on a probability space `(Ω, μ)`, any anchor `x₀ : E`, any nonempty bounded subset
`C ⊆ E` with squared radius bound `∀ x ∈ C, ‖x₀ - x‖ ^ 2 ≤ Rsq`, and any scale `β > 0`,
$$\mathbb{E}\Bigl[\sup_{x \in C} \sum_{k=0}^{K-1} \langle r_k, x \rangle\Bigr]
  \le \frac{\beta}{2} R^2 + \frac{1}{2\beta} \sum_{k=0}^{K-1} \mathbb{E}[\|r_k\|^2].$$ -/
public theorem integral_sSup_sum_inner_le_scaled [CompleteSpace E]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {r : ℕ → Ω → E}
    (hmd : IsMartingaleDifference r ℱ μ)
    (hr2 : ∀ k, MemLp (r k) 2 μ)
    (x₀ : E) {C : Set E} (hC_ne : C.Nonempty) {Rsq : ℝ}
    (hRsq : ∀ x ∈ C, ‖x₀ - x‖ ^ 2 ≤ Rsq)
    {β : ℝ} (hβ : 0 < β) (K : ℕ)
    (hint : Integrable
      (fun ω ↦ sSup ((fun x ↦ ∑ k ∈ Finset.range K, inner ℝ (r k ω) x) '' C)) μ) :
    ∫ ω, sSup ((fun x ↦ ∑ k ∈ Finset.range K, inner ℝ (r k ω) x) '' C) ∂μ ≤
      (β / 2) * Rsq + (2 * β)⁻¹ * ∑ k ∈ Finset.range K, ∫ ω, ‖r k ω‖ ^ 2 ∂μ :=
  PaperLib.MeasureTheory.integral_sSup_sum_inner_le_scaled hmd hr2 x₀ hC_ne hRsq hβ K hint

/-- **Lemma `\label{lem:mar}` (Alacaoglu–Malitsky 2022)**: unit-scale martingale inner-product
supremum inequality on any nonempty compact set `C`:
$$\mathbb{E}\Bigl[\sup_{x \in C} \sum_{k=0}^{K-1} \langle r_k, x \rangle\Bigr]
  \le \sup_{x \in C} \frac{1}{2}\|x_0 - x\|^2
    + \frac{1}{2}\sum_{k=0}^{K-1} \mathbb{E}[\|r_k\|^2].$$ -/
public theorem integral_sSup_sum_inner_le [CompleteSpace E]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {r : ℕ → Ω → E}
    (hmd : IsMartingaleDifference r ℱ μ)
    (hr2 : ∀ k, MemLp (r k) 2 μ)
    (x₀ : E) {C : Set E} (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (K : ℕ) :
    ∫ ω, sSup ((fun x ↦ ∑ k ∈ Finset.range K, inner ℝ (r k ω) x) '' C) ∂μ ≤
      sSup ((fun x ↦ (1 / 2 : ℝ) * ‖x₀ - x‖ ^ 2) '' C) +
      (1 / 2 : ℝ) * ∑ k ∈ Finset.range K, ∫ ω, ‖r k ω‖ ^ 2 ∂μ :=
  PaperLib.MeasureTheory.integral_sSup_sum_inner_le hmd hr2 x₀ hC_ne hC_comp K

end MartingaleSup

/-! ### Independent Uniform Mini-Batch Sampling with Replacement -/

section UniformMiniBatch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Expectation of a function $h : (\mathrm{Fin}\ b \to \mathrm{Fin}\ n) \to \alpha$ over
$b$ independent uniform draws from $\mathrm{Fin}\ n$:
$$\mathbb{E}_S[h(S)] = \frac{1}{n^b} \sum_{S : \mathrm{Fin}\ b \to \mathrm{Fin}\ n} h(S).$$ -/
@[expose] noncomputable def uniformBatchExp {n b : ℕ} {α : Type*} [AddCommMonoid α] [Module ℝ α]
    (h : (Fin b → Fin n) → α) : α :=
  (((n : ℝ) ^ b)⁻¹) • ∑ S : Fin b → Fin n, h S

/-- Definitional unfolding of `uniformBatchExp`. -/
theorem uniformBatchExp_def {n b : ℕ} {α : Type*} [AddCommMonoid α] [Module ℝ α]
    (h : (Fin b → Fin n) → α) :
    uniformBatchExp h = (((n : ℝ) ^ b)⁻¹) • ∑ S : Fin b → Fin n, h S := rfl

/-- The mini-batch average $\frac{1}{b} \sum_{m=1}^b v(S_m)$ for a batch `S : Fin b → Fin n`. -/
@[expose] noncomputable def batchAvg {n b : ℕ} (v : Fin n → E) (S : Fin b → Fin n) : E :=
  ((b : ℝ)⁻¹) • ∑ m : Fin b, v (S m)

/-- Definitional unfolding of `batchAvg`. -/
theorem batchAvg_def {n b : ℕ} (v : Fin n → E) (S : Fin b → Fin n) :
    batchAvg v S = ((b : ℝ)⁻¹) • ∑ m : Fin b, v (S m) := rfl

/-- Marginal expectation of a single coordinate $m \in \mathrm{Fin}\ b$ under independent uniform
sampling on $\mathrm{Fin}\ b \to \mathrm{Fin}\ n$:
$$\frac{1}{n^b} \sum_{S : \mathrm{Fin}\ b \to \mathrm{Fin}\ n} v(S_m)
  = \frac{1}{n} \sum_{i : \mathrm{Fin}\ n} v(i).$$ -/
theorem uniformBatchExp_eval {n b : ℕ} (hn : 0 < n) (v : Fin n → E) (m : Fin b) :
    uniformBatchExp (fun S : Fin b → Fin n ↦ v (S m)) = ((n : ℝ)⁻¹) • ∑ i : Fin n, v i := by
  have hb_pos : 0 < b := Nat.pos_of_ne_zero fun hb0 ↦ by subst hb0; exact Fin.elim0 m
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [uniformBatchExp_def]
  have hfiber : ∑ S : Fin b → Fin n, v (S m) =
      ∑ i : Fin n, ∑ _S ∈ Finset.univ.filter (fun S : Fin b → Fin n ↦ S m = i), v i := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : Fin b → Fin n ↦ S m)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun S hS ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rw [hS]
  have hcard : ∀ i : Fin n,
      (Finset.univ.filter (fun S : Fin b → Fin n ↦ S m = i)).card = n ^ (b - 1) := by
    intro i
    let e : {S : Fin b → Fin n // S m = i} ≃ ({k : Fin b // k ≠ m} → Fin n) :=
      { toFun := fun ⟨S, _⟩ ⟨k, _⟩ ↦ S k
        invFun := fun f ↦
          ⟨fun k ↦ if hk : k = m then i else f ⟨k, hk⟩, by simp⟩
        left_inv := fun ⟨S, hS⟩ ↦ by
          ext k
          by_cases hk : k = m
          · simp [hk, hS]
          · simp [hk]
        right_inv := fun f ↦ by
          ext ⟨k, hk⟩
          simp [hk] }
    have h1 : (Finset.univ.filter (fun S : Fin b → Fin n ↦ S m = i)).card =
        Fintype.card {S : Fin b → Fin n // S m = i} := by
      rw [Fintype.card_subtype]
    have hcard_ne : Fintype.card {k : Fin b // k ≠ m} = b - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      have huniq : Fintype.card {k : Fin b // k = m} = 1 := Fintype.card_unique
      rw [huniq]
    rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, hcard_ne]
  rw [hfiber]
  simp_rw [Finset.sum_const, hcard]
  have hsmul_sum : ∑ i : Fin n, (n ^ (b - 1)) • v i =
      ((n ^ (b - 1) : ℕ) : ℝ) • ∑ i : Fin n, v i := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_smul_eq_nsmul]
  rw [hsmul_sum, smul_smul]
  have hpow : (n : ℝ) ^ b = (n : ℝ) * (n : ℝ) ^ (b - 1) := by
    have : b = (b - 1) + 1 := (Nat.sub_add_cancel hb_pos).symm
    conv_lhs => rw [this, pow_succ, mul_comm]
  have hcoeff : ((n : ℝ) ^ b)⁻¹ * ((n ^ (b - 1) : ℕ) : ℝ) = (n : ℝ)⁻¹ := by
    rw [Nat.cast_pow, hpow]
    have hne : (n : ℝ) ^ (b - 1) ≠ 0 := pow_ne_zero _ hnR.ne'
    field_simp [hnR.ne', hne]
  rw [hcoeff]

/-- Unbiasedness of i.i.d. uniform mini-batch averaging:
$\mathbb{E}_S[\bar{v}_S] = \frac{1}{n} \sum_{i=1}^n v(i)$ for $n \ge 1, b \ge 1$. -/
theorem uniformBatchExp_batchAvg {n b : ℕ} (hn : 0 < n) (hb : 0 < b) (v : Fin n → E) :
    uniformBatchExp (b := b) (batchAvg (b := b) v) = ((n : ℝ)⁻¹) • ∑ i : Fin n, v i := by
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  rw [uniformBatchExp_def]
  simp_rw [batchAvg_def, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ m : Fin b,
      (((n : ℝ) ^ b)⁻¹) • ∑ S : Fin b → Fin n, v (S m) = ((n : ℝ)⁻¹) • ∑ i : Fin n, v i :=
    fun m ↦ uniformBatchExp_eval hn v m
  calc (((n : ℝ) ^ b)⁻¹) • ((b : ℝ)⁻¹) • ∑ m : Fin b, ∑ S : Fin b → Fin n, v (S m)
      = ((b : ℝ)⁻¹) • ∑ m : Fin b, (((n : ℝ) ^ b)⁻¹) • ∑ S : Fin b → Fin n, v (S m) := by
        rw [smul_comm, Finset.smul_sum]
    _ = ((b : ℝ)⁻¹) • ∑ _m : Fin b, (((n : ℝ)⁻¹) • ∑ i : Fin n, v i) := by
        congr 1
        exact Finset.sum_congr rfl fun m _ ↦ hinner m
    _ = ((b : ℝ)⁻¹) • ((b : ℝ) • (((n : ℝ)⁻¹) • ∑ i : Fin n, v i)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
    _ = ((n : ℝ)⁻¹) • ∑ i : Fin n, v i := by
        rw [smul_smul, inv_mul_cancel₀ hbR.ne', one_smul]

/-- Off-diagonal orthogonality of centered i.i.d. uniform draws: if $\sum_{i=1}^n u(i) = 0$ and
$m_1 \ne m_2$, then $\sum_{S : \mathrm{Fin}\ b \to \mathrm{Fin}\ n}
\langle u(S_{m_1}), u(S_{m_2}) \rangle = 0$. -/
theorem sum_inner_eval_ne_eq_zero {n b : ℕ} (u : Fin n → E) (hzero : ∑ i : Fin n, u i = 0)
    {m₁ m₂ : Fin b} (hne : m₁ ≠ m₂) :
    ∑ S : Fin b → Fin n, inner ℝ (u (S m₁)) (u (S m₂)) = 0 := by
  let e : (Fin b → Fin n) ≃ (Fin n × Fin n × ({k : Fin b // k ≠ m₁ ∧ k ≠ m₂} → Fin n)) :=
    { toFun := fun S ↦ (S m₁, S m₂, fun ⟨k, _⟩ ↦ S k)
      invFun := fun ⟨i₁, i₂, f⟩ k ↦
        if hk1 : k = m₁ then i₁
        else if hk2 : k = m₂ then i₂
        else f ⟨k, hk1, hk2⟩
      left_inv := fun S ↦ by
        ext k
        by_cases hk1 : k = m₁
        · simp [hk1]
        · by_cases hk2 : k = m₂
          · subst hk2; simp [hne.symm]
          · simp [hk1, hk2]
      right_inv := fun ⟨i₁, i₂, f⟩ ↦ by
        ext
        · simp
        · simp [hne.symm]
        · rename_i k
          simp [k.2.1, k.2.2] }
  have hsum_eq : ∑ S : Fin b → Fin n, inner ℝ (u (S m₁)) (u (S m₂)) =
      ∑ p : Fin n × Fin n × ({k : Fin b // k ≠ m₁ ∧ k ≠ m₂} → Fin n),
        inner ℝ (u p.1) (u p.2.1) :=
    Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  rw [hsum_eq]
  simp only [Fintype.sum_prod_type]
  calc ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ _f : ({k : Fin b // k ≠ m₁ ∧ k ≠ m₂} → Fin n),
        inner ℝ (u i₁) (u i₂)
      = ∑ i₁ : Fin n, ∑ i₂ : Fin n,
          ((Fintype.card ({k : Fin b // k ≠ m₁ ∧ k ≠ m₂} → Fin n) : ℝ) *
            inner ℝ (u i₁) (u i₂)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = (Fintype.card ({k : Fin b // k ≠ m₁ ∧ k ≠ m₂} → Fin n) : ℝ) *
          ∑ i₁ : Fin n, ∑ i₂ : Fin n, inner ℝ (u i₁) (u i₂) := by
        simp only [← Finset.mul_sum]
    _ = (Fintype.card ({k : Fin b // k ≠ m₁ ∧ k ≠ m₂} → Fin n) : ℝ) *
          inner ℝ (∑ i₁ : Fin n, u i₁) (∑ i₂ : Fin n, u i₂) := by
        rw [sum_inner]
        congr 1
        refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
        rw [inner_sum]
    _ = 0 := by rw [hzero, inner_zero_left, mul_zero]

/-- Exact $1/b$ variance identity for i.i.d. uniform with-replacement mini-batch sampling:
for $n \ge 1$, $b \ge 1$, and any $v : \mathrm{Fin}\ n \to E$ with mean $\bar{v} =
\frac{1}{n}\sum_{i=1}^n v(i)$,
$$\mathbb{E}_S\bigl[\|\bar{v}_S - \bar{v}\|^2\bigr] =
  \frac{1}{b n} \sum_{i=1}^n \|v(i) - \bar{v}\|^2.$$ -/
theorem uniformBatchExp_norm_batchAvg_sub_sq {n b : ℕ} (hn : 0 < n) (hb : 0 < b)
    (v : Fin n → E) :
    uniformBatchExp (fun S : Fin b → Fin n ↦
      ‖batchAvg v S - ((n : ℝ)⁻¹) • ∑ i : Fin n, v i‖ ^ 2) =
      ((b : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin n, ‖v i - ((n : ℝ)⁻¹) • ∑ j : Fin n, v j‖ ^ 2 := by
  set vbar : E := ((n : ℝ)⁻¹) • ∑ i : Fin n, v i
  set u : Fin n → E := fun i ↦ v i - vbar
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hu_sum : ∑ i : Fin n, u i = 0 := by
    simp only [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hnR.ne', one_smul, sub_self]
  have hdiff : ∀ S : Fin b → Fin n,
      batchAvg v S - vbar = ((b : ℝ)⁻¹) • ∑ m : Fin b, u (S m) := by
    intro S
    rw [batchAvg_def]
    simp only [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_sub]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hbR.ne', one_smul]
  simp_rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hbR.le), mul_pow]
  rw [uniformBatchExp_def, smul_eq_mul, ← Finset.mul_sum]
  have hexpand : ∀ S : Fin b → Fin n,
      ‖∑ m : Fin b, u (S m)‖ ^ 2 =
        ∑ m₁ : Fin b, ∑ m₂ : Fin b, inner ℝ (u (S m₁)) (u (S m₂)) := by
    intro S
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [inner_sum]
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hswap2 : ∑ m₁ : Fin b, ∑ S : Fin b → Fin n, ∑ m₂ : Fin b, inner ℝ (u (S m₁)) (u (S m₂)) =
      ∑ m₁ : Fin b, ∑ m₂ : Fin b, ∑ S : Fin b → Fin n, inner ℝ (u (S m₁)) (u (S m₂)) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hswap2]
  have hdiag : ∀ m₁ : Fin b,
      ∑ m₂ : Fin b, ∑ S : Fin b → Fin n, inner ℝ (u (S m₁)) (u (S m₂)) =
        ∑ S : Fin b → Fin n, ‖u (S m₁)‖ ^ 2 := by
    intro m₁
    rw [Finset.sum_eq_single m₁]
    · refine Finset.sum_congr rfl fun S _ ↦ real_inner_self_eq_norm_sq _
    · intro m₂ _ hne
      exact sum_inner_eval_ne_eq_zero u hu_sum hne.symm
    · intro h; exact absurd (Finset.mem_univ m₁) h
  simp_rw [hdiag]
  have heval_norm : ∀ m : Fin b,
      (((n : ℝ) ^ b)⁻¹) * ∑ S : Fin b → Fin n, ‖u (S m)‖ ^ 2 =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ‖u i‖ ^ 2 := by
    intro m
    have h := uniformBatchExp_eval (E := ℝ) hn (fun i ↦ ‖u i‖ ^ 2) m
    simpa only [uniformBatchExp_def, smul_eq_mul] using h
  calc (((n : ℝ) ^ b)⁻¹) * (((b : ℝ)⁻¹) ^ 2 * ∑ m : Fin b, ∑ S : Fin b → Fin n, ‖u (S m)‖ ^ 2)
      = ((b : ℝ)⁻¹) ^ 2 * ∑ m : Fin b,
          ((((n : ℝ) ^ b)⁻¹) * ∑ S : Fin b → Fin n, ‖u (S m)‖ ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
    _ = ((b : ℝ)⁻¹) ^ 2 * ∑ _m : Fin b, ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖u i‖ ^ 2) := by
        congr 1
        exact Finset.sum_congr rfl fun m _ ↦ heval_norm m
    _ = ((b : ℝ)⁻¹) ^ 2 * ((b : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖u i‖ ^ 2)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = ((b : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin n, ‖u i‖ ^ 2 := by
        field_simp [hbR.ne', hnR.ne']

/-- Variance-reduction bound for mini-batch differences under mean-squared similarity:
if $\frac{1}{n}\sum_{i=1}^n \|(F_i(z) - F_i(w)) - (F(z) - F(w))\|^2 \le \delta^2 \|z - w\|^2$,
then
$$\mathbb{E}_S\Bigl[\Bigl\|\frac{1}{b}\sum_{m=1}^b (F_{S_m}(z) - F_{S_m}(w))
  - (F(z) - F(w))\Bigr\|^2\Bigr] \le \frac{\delta^2}{b} \|z - w\|^2.$$ -/
theorem uniformBatchExp_norm_sub_le_of_meanSquared {n b : ℕ} (hn : 0 < n) (hb : 0 < b)
    (v : Fin n → E) {C : ℝ}
    (hvar : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i - ((n : ℝ)⁻¹) • ∑ j : Fin n, v j‖ ^ 2 ≤ C) :
    uniformBatchExp (fun S : Fin b → Fin n ↦
      ‖batchAvg v S - ((n : ℝ)⁻¹) • ∑ i : Fin n, v i‖ ^ 2) ≤ (b : ℝ)⁻¹ * C := by
  rw [uniformBatchExp_norm_batchAvg_sub_sq hn hb v, mul_inv, mul_assoc]
  exact mul_le_mul_of_nonneg_left hvar (inv_nonneg.mpr (Nat.cast_nonneg b))

/-! ### Bernoulli Snapshot Variance Identity -/

/-- Exact Bernoulli($p$) snapshot variance identity used in Lemma `\label{lem:thm1prooflem2}`:
for $p \in \mathbb{R}$ and vectors $u, w \in E$,
$$p \|(p u + (1 - p) w) - u\|^2 + (1 - p) \|(p u + (1 - p) w) - w\|^2 = p(1 - p)\|u - w\|^2.$$ -/
theorem bernoulli_centered_norm_sq (p : ℝ) (u w : E) :
    p * ‖(p • u + (1 - p) • w) - u‖ ^ 2 + (1 - p) * ‖(p • u + (1 - p) • w) - w‖ ^ 2 =
      p * (1 - p) * ‖u - w‖ ^ 2 := by
  have h1 : (p • u + (1 - p) • w) - u = (-(1 - p)) • (u - w) := by
    module
  have h2 : (p • u + (1 - p) • w) - w = p • (u - w) := by
    module
  rw [h1, h2, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
    abs_neg, sq_abs, sq_abs]
  ring

end UniformMiniBatch

end Papers.arxiv_2405_16126
