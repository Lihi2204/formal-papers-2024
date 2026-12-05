module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weilin Chen, Clifford Lam, "Factor Strength
   Estimation in Vector and Matrix Time Series Factor Models", arXiv:2405.07294 (v1),
   https://arxiv.org/abs/2405.07294. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2405_07294.Perturbation
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Causal Linear Processes and Fourth-Moment Covariance Identities

This module formalizes the i.i.d. innovation array (`IsIidStdInnovation`) and causal linear process
(`IsCausalLinearProcess`) structures of Assumptions (V2) and (M2), their product-index swap lemmas
(`prodComm`), the fourth-moment filter kernel matrix $\mathbf{B}_{f,T}$ and filter autocovariance
$\gamma_a(h)$, the exact finite-sum fourth-moment covariance identity for linear combinations of
independent standardized random variables, and first- and second-moment identities for causal
linear processes in Weilin Chen and Clifford Lam, *Factor Strength Estimation in Vector and Matrix
Time Series Factor Models* (`arXiv:2405.07294v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.07294».IsIidStdInnovation`,
  `Papers.«arxiv-2405.07294».IsCausalLinearProcess`,
  `Papers.«arxiv-2405.07294».IsIidStdInnovation.prodComm`,
  `Papers.«arxiv-2405.07294».IsCausalLinearProcess.prodComm`: literal i.i.d. standardized
  innovation arrays, $L^2(\mu)$-convergent causal linear processes, and product-index symmetry.
* `Papers.«arxiv-2405.07294».linearFilterSqMatrix`,
  `Papers.«arxiv-2405.07294».linearFilterAutocov`,
  `Papers.«arxiv-2405.07294».tendsto_linearFilterAutocov_zero`,
  `Papers.«arxiv-2405.07294».tendsto_avg_sq_linearFilterAutocov_zero`,
  `Papers.«arxiv-2405.07294».summable_sq_linearFilterAutocov_of_summable_abs`: filter kernel matrix
  $\mathbf{B}_{f,T}$, filter autocovariance $\gamma_a(h)$, and Cesàro decay of $\gamma_a(|t-s|)^2$.
* `Papers.«arxiv-2405.07294».integral_sq_mul_sq_sub_eq`,
  `Papers.«arxiv-2405.07294».IsCausalLinearProcess.integral_eq_zero`,
  `Papers.«arxiv-2405.07294».IsCausalLinearProcess.integral_sq_eq_one`: exact fourth-moment
  covariance identity and causal linear process first and second moments.

## Source correspondence

* Section 2, Assumption (V2) (`main.tex` lines 327, 359), Section 3, Assumption (M2) (`main.tex`
  line 494), and Section 5 Appendix (`main.tex` lines 1131--1166).

## Formalization notes

In `main.tex` lines 1138--1155 (`arXiv:2405.07294v1`), the expansion of
$\mathbb{E}[(\mathbf{f}_j^\top \mathbf{f}_j)^2]$ omits the cross-lag autocovariance term
$2 \sum_{t=1}^T \sum_{s=1}^T \gamma_a(|t - s|)^2$. Here `tendsto_avg_sq_linearFilterAutocov_zero`
and `summable_sq_linearFilterAutocov_of_summable_abs` supply the Cesàro and $\ell^1$-to-$\ell^2$
autocovariance estimates used in `LinearProcessMoments` (see
`Papers/arxiv-2405.07294/README.md#formalization-notes`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Finset Matrix
open scoped BigOperators Topology ENNReal

namespace Papers.arxiv_2405_07294

/-! ### Section 1: Innovation Arrays and Causal Linear Processes -/

/-- Zero-mean, unit-variance i.i.d. innovation array $\{z_{t,j}\}_{(t,j) \in \mathbb{Z} \times
\iota}$ with fourth moments uniformly bounded by $M_4$, as in Assumptions (V2) and (M2). -/
structure IsIidStdInnovation {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (M₄ : ℝ) (z : ℤ → ι → Ω → ℝ) : Prop where
  /-- Full mutual independence across all time-coordinate indices `(t, j) : ℤ × ι`. -/
  indep : ProbabilityTheory.iIndepFun (fun p : ℤ × ι ↦ z p.1 p.2) μ
  /-- Identical distribution across all `(t, j) : ℤ × ι`. -/
  ident : ∀ p q : ℤ × ι, ProbabilityTheory.IdentDistrib (z p.1 p.2) (z q.1 q.2) μ μ
  /-- Finite fourth moment (`MemLp (z t j) 4 μ`) at every `(t, j)`. -/
  memLp_four : ∀ (t : ℤ) (j : ι), MemLp (z t j) 4 μ
  /-- Zero mean: $\mathbb{E}[z_{t,j}] = 0$. -/
  mean_zero : ∀ (t : ℤ) (j : ι), ∫ ω, z t j ω ∂μ = 0
  /-- Unit second moment: $\mathbb{E}[z_{t,j}^2] = 1$. -/
  sq_mean_one : ∀ (t : ℤ) (j : ι), ∫ ω, (z t j ω) ^ 2 ∂μ = 1
  /-- Uniformly bounded fourth moment: $\mathbb{E}[z_{t,j}^4] \le M_4$. -/
  fourth_moment_le : ∀ (t : ℤ) (j : ι), ∫ ω, (z t j ω) ^ 4 ∂μ ≤ M₄

/-- Swapping product coordinate indices preserves the i.i.d. innovation array structure. -/
theorem IsIidStdInnovation.prodComm {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {M₄ : ℝ} {z : ℤ → ι₁ × ι₂ → Ω → ℝ}
    (hz : IsIidStdInnovation μ M₄ z) :
    IsIidStdInnovation μ M₄ (fun t (p : ι₂ × ι₁) ω ↦ z t (p.2, p.1) ω) :=
  { indep := hz.indep.precomp (g := fun p : ℤ × (ι₂ × ι₁) ↦ (p.1, (p.2.2, p.2.1)))
      fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by simp only [Prod.mk.injEq] at h; simp [h]
    ident := fun p q ↦ hz.ident (p.1, (p.2.2, p.2.1)) (q.1, (q.2.2, q.2.1))
    memLp_four := fun t p ↦ hz.memLp_four t (p.2, p.1)
    mean_zero := fun t p ↦ hz.mean_zero t (p.2, p.1)
    sq_mean_one := fun t p ↦ hz.sq_mean_one t (p.2, p.1)
    fourth_moment_le := fun t p ↦ hz.fourth_moment_le t (p.2, p.1) }

/-- Causal linear process $f_{t,j} = \sum_{q=0}^\infty a_q z_{t-q, j}$ in $L^2(\mu)$ with
$\sum_{q=0}^\infty a_q^2 = 1$, avoiding `tsum` junk-zero totalization when $\sum |a_q| = \infty$. -/
structure IsCausalLinearProcess {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a : ℕ → ℝ) (z f : ℤ → ι → Ω → ℝ) : Prop where
  /-- Square-summability of the causal filter coefficients. -/
  summable_sq : Summable (fun q : ℕ ↦ (a q) ^ 2)
  /-- Unit $\ell^2$ normalization $\sum_{q=0}^\infty a_q^2 = 1$. -/
  tsum_sq_eq_one : ∑' q : ℕ, (a q) ^ 2 = 1
  /-- Square-integrability (`MemLp (f t j) 2 μ`) of each factor coordinate. -/
  memLp_two : ∀ (t : ℤ) (j : ι), MemLp (f t j) 2 μ
  /-- Causal $L^2(\mu)$ convergence of finite partial sums to $f_{t,j}$. -/
  l2_tendsto : ∀ (t : ℤ) (j : ι), Filter.Tendsto
    (fun N : ℕ ↦ ∫ ω, (f t j ω - ∑ q ∈ Finset.range N, a q * z (t - (q : ℤ)) j ω) ^ 2 ∂μ)
    Filter.atTop (nhds 0)

/-- Swapping product coordinate indices preserves the causal linear process structure. -/
theorem IsCausalLinearProcess.prodComm {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {a : ℕ → ℝ} {z f : ℤ → ι₁ × ι₂ → Ω → ℝ}
    (hf : IsCausalLinearProcess μ a z f) :
    IsCausalLinearProcess μ a (fun t (p : ι₂ × ι₁) ω ↦ z t (p.2, p.1) ω)
      (fun t (p : ι₂ × ι₁) ω ↦ f t (p.2, p.1) ω) :=
  { summable_sq := hf.summable_sq
    tsum_sq_eq_one := hf.tsum_sq_eq_one
    memLp_two := fun t p ↦ hf.memLp_two t (p.2, p.1)
    l2_tendsto := fun t p ↦ hf.l2_tendsto t (p.2, p.1) }

/-! ### Section 2: Filter Kernel Matrix $\mathbf{B}_{f,T}$ and Autocovariance $\gamma_a(h)$ -/

/-- Fourth-moment filter kernel matrix $\mathbf{B}_{f,T} \in \mathbb{R}^{T \times T}$ with entries
$(\mathbf{B}_{f,T})_{ts} = \sum_{q=0}^\infty a_q^2 a_{q + |t - s|}^2$. -/
noncomputable def linearFilterSqMatrix (a : ℕ → ℝ) (T : ℕ) : Matrix (Fin T) (Fin T) ℝ :=
  Matrix.of fun (t s : Fin T) ↦ ∑' q : ℕ, (a q) ^ 2 * (a (q + Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2

/-- Definitional unfolding of `linearFilterSqMatrix`. -/
theorem linearFilterSqMatrix_def (a : ℕ → ℝ) (T : ℕ) :
    linearFilterSqMatrix a T = Matrix.of fun (t s : Fin T) ↦
      ∑' q : ℕ, (a q) ^ 2 * (a (q + Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2 := by
  rfl

@[simp, grind =]
theorem linearFilterSqMatrix_apply (a : ℕ → ℝ) (T : ℕ) (t s : Fin T) :
    linearFilterSqMatrix a T t s =
      ∑' q : ℕ, (a q) ^ 2 * (a (q + Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2 := by
  rfl

private theorem sum_fin_natAbs_sub_le {T : ℕ} {g : ℕ → ℝ} {B : ℝ}
    (hsum : ∀ S : Finset ℕ, ∑ h ∈ S, g h ≤ B) (t : Fin T) :
    ∑ s : Fin T, g (Int.natAbs ((t : ℤ) - (s : ℤ))) ≤ 2 * B := by
  let idx : Fin T → ℕ := fun s ↦ Int.natAbs ((t : ℤ) - (s : ℤ))
  let S₁ : Finset (Fin T) := Finset.univ.filter (fun s : Fin T ↦ t.val ≤ s.val)
  let S₂ : Finset (Fin T) := Finset.univ.filter (fun s : Fin T ↦ ¬ t.val ≤ s.val)
  have hsplit : ∑ s : Fin T, g (idx s) = ∑ s ∈ S₁, g (idx s) + ∑ s ∈ S₂, g (idx s) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin T ↦ t.val ≤ s.val)
      (fun s ↦ g (idx s))).symm
  have hinj₁ : Set.InjOn idx S₁ := by
    intro s₁ hs₁ s₂ hs₂ h_eq
    simp only [S₁, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hs₁ hs₂
    dsimp [idx] at h_eq; ext; omega
  have hinj₂ : Set.InjOn idx S₂ := by
    intro s₁ hs₁ s₂ hs₂ h_eq
    simp only [S₂, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hs₁ hs₂
    dsimp [idx] at h_eq; ext; omega
  have hle₁ : ∑ s ∈ S₁, g (idx s) ≤ B := by
    rw [← Finset.sum_image (f := g) hinj₁]; exact hsum (S₁.image idx)
  have hle₂ : ∑ s ∈ S₂, g (idx s) ≤ B := by
    rw [← Finset.sum_image (f := g) hinj₂]; exact hsum (S₂.image idx)
  change ∑ s : Fin T, g (idx s) ≤ 2 * B; linarith

private theorem sum_shifted_sq_le_two_mul_tsum {a : ℕ → ℝ} {T : ℕ}
    (hs : Summable (fun p : ℕ ↦ (a p) ^ 2)) (t : Fin T) (q : ℕ) :
    ∑ s : Fin T, (a (q + Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2 ≤ 2 * ∑' p : ℕ, (a p) ^ 2 := by
  refine sum_fin_natAbs_sub_le (g := fun h ↦ (a (q + h)) ^ 2) (fun S ↦ ?_) t
  have hinj : Set.InjOn (fun h : ℕ ↦ q + h) S := fun _ _ _ _ h ↦ Nat.add_left_cancel h
  rw [← Finset.sum_image (f := fun p ↦ (a p) ^ 2) hinj]
  exact hs.sum_le_tsum (S.image (fun h ↦ q + h)) (fun p _ ↦ sq_nonneg (a p))

/-- Total entry sum bound for $\mathbf{B}_{f,T}$:
$\sum_{t=1}^T \sum_{s=1}^T (\mathbf{B}_{f,T})_{ts} \le 2 T (\sum_{q=0}^\infty a_q^2)^2$. -/
theorem sum_linearFilterSqMatrix_le {a : ℕ → ℝ} (T : ℕ)
    (hs : Summable (fun q : ℕ ↦ (a q) ^ 2)) :
    ∑ t : Fin T, ∑ s : Fin T, linearFilterSqMatrix a T t s ≤
      2 * (T : ℝ) * (∑' q : ℕ, (a q) ^ 2) ^ 2 := by
  have h_summable_entry (t s : Fin T) :
      Summable (fun q : ℕ ↦ (a q) ^ 2 * (a (q + Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun q ↦ ?_)
      (hs.mul_right (∑' p : ℕ, (a p) ^ 2))
    exact mul_le_mul_of_nonneg_left (hs.le_tsum _ (fun p _ ↦ sq_nonneg (a p))) (sq_nonneg (a q))
  have h_row (t : Fin T) :
      ∑ s : Fin T, linearFilterSqMatrix a T t s ≤ 2 * (∑' q : ℕ, (a q) ^ 2) ^ 2 := by
    simp only [linearFilterSqMatrix_apply]
    rw [← Summable.tsum_finsetSum (fun s _ ↦ h_summable_entry t s)]
    have h_sum_summable : Summable (fun q : ℕ ↦ ∑ s : Fin T,
        (a q) ^ 2 * (a (q + Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2) :=
      summable_sum (fun s _ ↦ h_summable_entry t s)
    calc (∑' q : ℕ, ∑ s : Fin T, (a q) ^ 2 * (a (q + Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2)
        ≤ ∑' q : ℕ, (a q) ^ 2 * (2 * ∑' p : ℕ, (a p) ^ 2) := by
          refine h_sum_summable.tsum_le_tsum (fun q ↦ ?_) (hs.mul_right (2 * ∑' p : ℕ, (a p) ^ 2))
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_shifted_sq_le_two_mul_tsum hs t q) (sq_nonneg (a q))
      _ = 2 * (∑' q : ℕ, (a q) ^ 2) ^ 2 := by rw [tsum_mul_right]; ring
  calc ∑ t : Fin T, ∑ s : Fin T, linearFilterSqMatrix a T t s
      ≤ ∑ _t : Fin T, (2 * (∑' q : ℕ, (a q) ^ 2) ^ 2) := Finset.sum_le_sum (fun t _ ↦ h_row t)
    _ = 2 * (T : ℝ) * (∑' q : ℕ, (a q) ^ 2) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Under the normalization $\sum_{q=0}^\infty a_q^2 \le 1$,
$\sum_{t=1}^T \sum_{s=1}^T (\mathbf{B}_{f,T})_{ts} \le 2 T$. -/
theorem sum_linearFilterSqMatrix_le_two_mul {a : ℕ → ℝ} (T : ℕ)
    (hs : Summable (fun q : ℕ ↦ (a q) ^ 2)) (hnorm : ∑' q : ℕ, (a q) ^ 2 ≤ 1) :
    ∑ t : Fin T, ∑ s : Fin T, linearFilterSqMatrix a T t s ≤ 2 * (T : ℝ) := by
  have hsum_nonneg : 0 ≤ ∑' q : ℕ, (a q) ^ 2 := tsum_nonneg (fun q ↦ sq_nonneg (a q))
  have hsq_le : (∑' q : ℕ, (a q) ^ 2) ^ 2 ≤ 1 := by nlinarith
  calc ∑ t : Fin T, ∑ s : Fin T, linearFilterSqMatrix a T t s
      ≤ 2 * (T : ℝ) * (∑' q : ℕ, (a q) ^ 2) ^ 2 := sum_linearFilterSqMatrix_le T hs
    _ ≤ 2 * (T : ℝ) * 1 := mul_le_mul_of_nonneg_left hsq_le (by positivity)
    _ = 2 * (T : ℝ) := mul_one _

/-- Lag-$h$ filter autocovariance $\gamma_a(h) = \sum_{q=0}^\infty a_q a_{q+h}$. -/
noncomputable def linearFilterAutocov (a : ℕ → ℝ) (h : ℕ) : ℝ :=
  ∑' q : ℕ, a q * a (q + h)

/-- Definitional unfolding of `linearFilterAutocov`. -/
theorem linearFilterAutocov_def (a : ℕ → ℝ) (h : ℕ) :
    linearFilterAutocov a h = ∑' q : ℕ, a q * a (q + h) := by rfl

private theorem abs_mul_le_half_sq_add_sq (x y : ℝ) : |x * y| ≤ ((x ^ 2) + (y ^ 2)) / 2 := by
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x + y), sq_nonneg (x - y)]

private theorem summable_shift_sq {a : ℕ → ℝ} (hs : Summable (fun q : ℕ ↦ (a q) ^ 2)) (h : ℕ) :
    Summable (fun q : ℕ ↦ (a (q + h)) ^ 2) :=
  (summable_nat_add_iff h).mpr hs

private theorem tsum_shift_sq_le {a : ℕ → ℝ} (hs : Summable (fun q : ℕ ↦ (a q) ^ 2)) (h : ℕ) :
    (∑' q : ℕ, (a (q + h)) ^ 2) ≤ ∑' q : ℕ, (a q) ^ 2 := by
  rw [← hs.sum_add_tsum_nat_add h]
  linarith [Finset.sum_nonneg (fun q (_ : q ∈ Finset.range h) ↦ sq_nonneg (a q))]

/-- Shifted products $q \mapsto a_q a_{q+h}$ are summable whenever $\sum_q a_q^2 < \infty$. -/
theorem summable_mul_shift {a : ℕ → ℝ} (hs : Summable (fun q : ℕ ↦ (a q) ^ 2)) (h : ℕ) :
    Summable (fun q : ℕ ↦ a q * a (q + h)) := by
  refine Summable.of_norm_bounded ((hs.add (summable_shift_sq hs h)).div_const 2) (fun q ↦ ?_)
  rw [Real.norm_eq_abs]; exact abs_mul_le_half_sq_add_sq (a q) (a (q + h))

/-- Cauchy--Schwarz / AM-GM bound $|\gamma_a(h)| \le \sum_{q=0}^\infty a_q^2$. -/
theorem abs_linearFilterAutocov_le {a : ℕ → ℝ} (hs : Summable (fun q : ℕ ↦ (a q) ^ 2)) (h : ℕ) :
    |linearFilterAutocov a h| ≤ ∑' q : ℕ, (a q) ^ 2 := by
  have h_abs : Summable (fun q : ℕ ↦ |a q * a (q + h)|) := (summable_mul_shift hs h).abs
  have h_dom : Summable (fun q : ℕ ↦ ((a q) ^ 2 + (a (q + h)) ^ 2) / 2) :=
    (hs.add (summable_shift_sq hs h)).div_const 2
  rw [linearFilterAutocov_def, ← Real.norm_eq_abs]
  calc ‖∑' q : ℕ, a q * a (q + h)‖
      ≤ ∑' q : ℕ, ‖a q * a (q + h)‖ := norm_tsum_le_tsum_norm h_abs
    _ ≤ ∑' q : ℕ, ((a q) ^ 2 + (a (q + h)) ^ 2) / 2 :=
        h_abs.tsum_le_tsum (fun q ↦ by
          rw [Real.norm_eq_abs]; exact abs_mul_le_half_sq_add_sq _ _) h_dom
    _ = ((∑' q : ℕ, (a q) ^ 2) + (∑' q : ℕ, (a (q + h)) ^ 2)) / 2 := by
        rw [tsum_div_const, hs.tsum_add (summable_shift_sq hs h)]
    _ ≤ ∑' q : ℕ, (a q) ^ 2 := by linarith [tsum_shift_sq_le hs h]

/-- For any square-summable filter, the autocovariance $\gamma_a(h) \to 0$ as $h \to \infty$. -/
theorem tendsto_linearFilterAutocov_zero {a : ℕ → ℝ} (hs : Summable (fun q : ℕ ↦ (a q) ^ 2)) :
    Filter.Tendsto (linearFilterAutocov a) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hs.hasSum.tendsto_sum_nat) (ε / 2) (half_pos hε)
  have htail_lt : (∑' k : ℕ, (a (k + N)) ^ 2) < ε / 2 := by
    have h1 := hN N le_rfl
    rw [Real.dist_eq, ← hs.sum_add_tsum_nat_add N] at h1
    have hnn : 0 ≤ ∑' k : ℕ, (a (k + N)) ^ 2 := tsum_nonneg (fun k ↦ sq_nonneg _)
    rw [show (∑ i ∈ Finset.range N, (a i) ^ 2) -
        ((∑ i ∈ Finset.range N, (a i) ^ 2) + ∑' k : ℕ, (a (k + N)) ^ 2) =
        -(∑' k : ℕ, (a (k + N)) ^ 2) by ring, abs_neg, abs_of_nonneg hnn] at h1
    exact h1
  have ha_zero : Filter.Tendsto a Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hs.tendsto_atTop_zero) (δ ^ 2) (sq_pos_of_pos hδ)
    refine ⟨M, fun q hq ↦ ?_⟩
    have hsq_lt := hM q hq
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hsq_lt
    rw [Real.dist_eq, sub_zero]; nlinarith [sq_abs (a q), abs_nonneg (a q)]
  have h_head_tendsto : Filter.Tendsto
      (fun h : ℕ ↦ ∑ q ∈ Finset.range N, a q * a (q + h)) Filter.atTop (nhds 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.range N) (a := fun _ ↦ (0 : ℝ)) fun q _ ↦ by
        simp_rw [add_comm q]
        simpa only [mul_zero, Function.comp_apply] using
          (ha_zero.comp (tendsto_add_atTop_nat q)).const_mul (a q)
  obtain ⟨H, hH⟩ := (Metric.tendsto_atTop.mp h_head_tendsto) (ε / 2) (half_pos hε)
  refine ⟨H, fun h hh ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, linearFilterAutocov_def,
    ← (summable_mul_shift hs h).sum_add_tsum_nat_add N]
  have h_head := hH h hh; rw [Real.dist_eq, sub_zero] at h_head
  have h_tail_le : |∑' k : ℕ, a (k + N) * a (k + N + h)| ≤ ∑' k : ℕ, (a (k + N)) ^ 2 := by
    simpa only [linearFilterAutocov_def, Nat.add_right_comm] using
      abs_linearFilterAutocov_le (a := fun k ↦ a (k + N)) (summable_shift_sq hs N) h
  linarith [abs_add_le (∑ q ∈ Finset.range N, a q * a (q + h))
    (∑' k : ℕ, a (k + N) * a (k + N + h))]

/-- Cesàro-type double-sum decay: for any square-summable filter with $\sum_q a_q^2 = 1$ and
$T_n \to \infty$, $T_n^{-2} \sum_{t,s=1}^{T_n} \gamma_a(|t - s|)^2 \to 0$. -/
theorem tendsto_avg_sq_linearFilterAutocov_zero {a : ℕ → ℝ} {T : ℕ → ℕ}
    (hs : Summable (fun q : ℕ ↦ (a q) ^ 2)) (hnorm : ∑' q : ℕ, (a q) ^ 2 = 1)
    (hT : Filter.Tendsto (fun n ↦ (T n : ℝ)) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n ↦ (1 / (T n : ℝ) ^ 2) *
      ∑ t : Fin (T n), ∑ s : Fin (T n),
        (linearFilterAutocov a (Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2)
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hγ_sq_zero : Filter.Tendsto (fun h ↦ (linearFilterAutocov a h) ^ 2)
      Filter.atTop (nhds 0) := by simpa using (tendsto_linearFilterAutocov_zero hs).pow 2
  obtain ⟨H, hH⟩ := (Metric.tendsto_atTop.mp hγ_sq_zero) (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp <|
    (hT.eventually_ge_atTop 1).and
      (((tendsto_const_nhds (x := 2 * (H : ℝ))).div_atTop hT).eventually
        (gt_mem_nhds (half_pos hε)))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨hTn1, hTnH⟩ := hN₀ n hn
  have hTn_pos : (0 : ℝ) < (T n : ℝ) := by linarith
  have hγ_le_one (h : ℕ) : (linearFilterAutocov a h) ^ 2 ≤ 1 := by
    have habs : |linearFilterAutocov a h| ≤ 1 := hnorm ▸ abs_linearFilterAutocov_le hs h
    nlinarith [sq_abs (linearFilterAutocov a h), abs_nonneg (linearFilterAutocov a h)]
  let ind : ℕ → ℝ := fun h ↦ if h < H then 1 else 0
  have hpt (h : ℕ) : (linearFilterAutocov a h) ^ 2 ≤ ε / 2 + ind h := by
    dsimp [ind]; split_ifs with hh
    · linarith [hγ_le_one h]
    · push Not at hh
      have hdist := hH h hh
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hdist; linarith
  have hind_row (t : Fin (T n)) :
      ∑ s : Fin (T n), ind (Int.natAbs ((t : ℤ) - (s : ℤ))) ≤ 2 * (H : ℝ) := by
    refine sum_fin_natAbs_sub_le (g := ind) (fun S ↦ ?_) t
    have hcard : ((S.filter (· < H)).card : ℝ) ≤ (H : ℝ) := by
      exact_mod_cast (Finset.card_le_card fun h hh ↦
        Finset.mem_range.mpr (Finset.mem_filter.mp hh).2).trans_eq (Finset.card_range H)
    simpa [ind, Finset.sum_filter] using hcard
  have h_double : ∑ t : Fin (T n), ∑ s : Fin (T n),
        (linearFilterAutocov a (Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2 ≤
      (ε / 2) * (T n : ℝ) ^ 2 + 2 * (H : ℝ) * (T n : ℝ) := by
    calc ∑ t : Fin (T n), ∑ s : Fin (T n),
          (linearFilterAutocov a (Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2
        ≤ ∑ t : Fin (T n), ∑ s : Fin (T n), (ε / 2 + ind (Int.natAbs ((t : ℤ) - (s : ℤ)))) :=
          Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun s _ ↦ hpt _
      _ ≤ ∑ _t : Fin (T n), ((T n : ℝ) * (ε / 2) + 2 * (H : ℝ)) := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          rw [Finset.sum_add_distrib]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          linarith [hind_row t]
      _ = (ε / 2) * (T n : ℝ) ^ 2 + 2 * (H : ℝ) * (T n : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hnonneg : 0 ≤ (1 / (T n : ℝ) ^ 2) * ∑ t : Fin (T n), ∑ s : Fin (T n),
      (linearFilterAutocov a (Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2 :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have hdiv_le : (1 / (T n : ℝ) ^ 2) * ∑ t : Fin (T n), ∑ s : Fin (T n),
        (linearFilterAutocov a (Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2 ≤
      ε / 2 + (2 * (H : ℝ)) / (T n : ℝ) :=
    (mul_le_mul_of_nonneg_left h_double (by positivity)).trans_eq (by field_simp [hTn_pos.ne'])
  linarith

/-- Under square-summable autocovariances $\sum_{h=0}^\infty \gamma_a(h)^2 < \infty$, the Toeplitz
sum satisfies $\sum_{t,s=1}^T \gamma_a(|t - s|)^2 \le 2 T \sum_{h=0}^\infty \gamma_a(h)^2$. -/
theorem sum_sq_linearFilterAutocov_le {a : ℕ → ℝ} (T : ℕ)
    (hγ : Summable (fun h : ℕ ↦ (linearFilterAutocov a h) ^ 2)) :
    ∑ t : Fin T, ∑ s : Fin T, (linearFilterAutocov a (Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2 ≤
      2 * (T : ℝ) * ∑' h : ℕ, (linearFilterAutocov a h) ^ 2 := by
  calc ∑ t : Fin T, ∑ s : Fin T, (linearFilterAutocov a (Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2
      ≤ ∑ _t : Fin T, (2 * ∑' h : ℕ, (linearFilterAutocov a h) ^ 2) := by
        refine Finset.sum_le_sum fun t _ ↦
          sum_fin_natAbs_sub_le (g := fun h ↦ (linearFilterAutocov a h) ^ 2) (fun S ↦ ?_) t
        exact hγ.sum_le_tsum S (fun _ _ ↦ sq_nonneg _)
    _ = 2 * (T : ℝ) * ∑' h : ℕ, (linearFilterAutocov a h) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Short-memory ($\ell^1$-summable) filter coefficients imply square-summable autocovariances:
if $\sum_{q=0}^\infty |a_q| < \infty$, then $\sum_{h=0}^\infty \gamma_a(h)^2 < \infty$. -/
theorem summable_sq_linearFilterAutocov_of_summable_abs {a : ℕ → ℝ}
    (ha : Summable (fun q : ℕ ↦ |a q|)) :
    Summable (fun h : ℕ ↦ (linearFilterAutocov a h) ^ 2) := by
  let A : ℝ := ∑' q : ℕ, |a q|
  have hA_ge (q : ℕ) : |a q| ≤ A := ha.le_tsum q (fun _ _ ↦ abs_nonneg _)
  have hs : Summable (fun q : ℕ ↦ (a q) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun q ↦ sq_nonneg _) (fun q ↦ ?_) (ha.mul_left A)
    rw [← sq_abs]; nlinarith [hA_ge q, abs_nonneg (a q)]
  have h_abs_prod (h : ℕ) : Summable (fun q : ℕ ↦ |a q| * |a (q + h)|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun q ↦ ?_) (ha.mul_right A)
    exact mul_le_mul_of_nonneg_left (hA_ge (q + h)) (abs_nonneg (a q))
  have hγ_l1 : Summable (fun h : ℕ ↦ |linearFilterAutocov a h|) := by
    refine summable_of_sum_le (c := A ^ 2) (fun h ↦ abs_nonneg _) (fun S ↦ ?_)
    have h_le_each (h : ℕ) : |linearFilterAutocov a h| ≤ ∑' q : ℕ, |a q| * |a (q + h)| := by
      rw [linearFilterAutocov_def, ← Real.norm_eq_abs]
      refine (norm_tsum_le_tsum_norm ?_).trans_eq ?_
      · simpa only [Real.norm_eq_abs, abs_mul] using h_abs_prod h
      · congr 1; ext q; rw [Real.norm_eq_abs, abs_mul]
    calc ∑ h ∈ S, |linearFilterAutocov a h|
        ≤ ∑ h ∈ S, ∑' q : ℕ, |a q| * |a (q + h)| := Finset.sum_le_sum fun h _ ↦ h_le_each h
      _ = ∑' q : ℕ, ∑ h ∈ S, |a q| * |a (q + h)| :=
          (Summable.tsum_finsetSum fun h _ ↦ h_abs_prod h).symm
      _ ≤ ∑' q : ℕ, |a q| * A := by
          refine (summable_sum fun h _ ↦ h_abs_prod h).tsum_le_tsum (fun q ↦ ?_) (ha.mul_right A)
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hinj : Set.InjOn (fun h : ℕ ↦ q + h) S := fun _ _ _ _ h ↦ Nat.add_left_cancel h
          rw [← Finset.sum_image (f := fun p ↦ |a p|) hinj]
          exact ha.sum_le_tsum (S.image (fun h ↦ q + h)) (fun _ _ ↦ abs_nonneg _)
      _ = A ^ 2 := by rw [tsum_mul_right]; dsimp [A]; ring
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun h ↦ ?_)
    (hγ_l1.mul_left (∑' q : ℕ, (a q) ^ 2))
  rw [← sq_abs]; nlinarith [abs_linearFilterAutocov_le hs h, abs_nonneg (linearFilterAutocov a h)]

/-! ### Section 3: Exact Fourth-Moment Covariance Identity and First/Second Moments -/

/-- If $Y \in L^4(\mu)$, then $Y^2 \in L^2(\mu)$. -/
theorem memLp_sq_two_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → ℝ} (hY : MemLp Y 4 μ) : MemLp (fun ω ↦ (Y ω) ^ 2) 2 μ := by
  have hr := hY.norm_rpow_div 2
  have h42 : (4 : ℝ≥0∞) / 2 = 2 := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num]
    exact ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)
  rw [h42, ENNReal.toReal_ofNat] at hr
  exact hr.congr_norm (hY.aestronglyMeasurable.pow 2) (Filter.Eventually.of_forall fun ω ↦ by
    simp only [Real.rpow_two, norm_pow, norm_norm])

/-- Products of two functions in $L^2(\mu)$ are integrable. -/
theorem integrable_mul_of_memLp_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ f ω * g ω) μ := by
  refine Integrable.mono' ((hf.integrable_sq.add hg.integrable_sq).div_const 2)
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]; exact abs_mul_le_half_sq_add_sq (f ω) (g ω)

private theorem indepFun_single_pair_sum {Ω κ : Type*} [MeasurableSpace Ω] [DecidableEq κ]
    {μ : Measure Ω} {s : Finset κ} {a : κ} (ha : a ∉ s) {ξ : κ → Ω → ℝ} (c d : κ → ℝ)
    (hindep : ProbabilityTheory.iIndepFun ξ μ)
    (hmeas : ∀ i ∈ insert a s, AEMeasurable (ξ i) μ) :
    ProbabilityTheory.IndepFun (ξ a)
      (fun ω ↦ (∑ i ∈ s, c i * ξ i ω, ∑ i ∈ s, d i * ξ i ω)) μ := by
  let t : Finset κ := insert a s
  let ξ' : ↥t → Ω → ℝ := fun i ↦ ξ i.1
  have hindep' : ProbabilityTheory.iIndepFun ξ' μ := hindep.precomp Subtype.val_injective
  let a' : ↥t := ⟨a, Finset.mem_insert_self a s⟩
  let S₁ : Finset ↥t := {a'}
  let emb : ↥s ↪ ↥t := ⟨fun i ↦ ⟨i.1, Finset.mem_insert_of_mem i.2⟩,
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hemb (i : ↥s) : (emb i).1 = i.1 := rfl
  let S₂ : Finset ↥t := s.attach.map emb
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_singleton_left]
    intro hmem
    rcases Finset.mem_map.mp hmem with ⟨⟨i, hi⟩, _, h_eq⟩
    exact ha (Subtype.mk.inj h_eq ▸ hi)
  have h_fin := hindep'.indepFun_finset₀ S₁ S₂ hdisj (fun i ↦ hmeas i.1 i.2)
  let φ : (↥S₁ → ℝ) → ℝ := fun f ↦ f ⟨a', Finset.mem_singleton_self a'⟩
  let ψ : (↥S₂ → ℝ) → ℝ × ℝ := fun g ↦
    (∑ j : ↥S₂, c j.1.1 * g j, ∑ j : ↥S₂, d j.1.1 * g j)
  have hφ : Measurable φ := measurable_pi_apply _
  have hψ : Measurable ψ :=
    (Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul (measurable_pi_apply j)).prodMk
    (Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul (measurable_pi_apply j))
  have hcomp := h_fin.comp hφ hψ
  have hsum_eq (coeff : κ → ℝ) (ω : Ω) :
      ∑ j : ↥S₂, coeff j.1.1 * ξ' j.1 ω = ∑ i ∈ s, coeff i * ξ i ω := by
    rw [Finset.sum_coe_sort S₂ (fun x ↦ coeff x.1 * ξ' x ω), Finset.sum_map]
    simp_rw [ξ', hemb]
    exact Finset.sum_attach s (fun i ↦ coeff i * ξ i ω)
  have hL : ξ a = φ ∘ fun ω (i : ↥S₁) ↦ ξ' i.1 ω := rfl
  have hR : (fun ω ↦ (∑ i ∈ s, c i * ξ i ω, ∑ i ∈ s, d i * ξ i ω)) =
      ψ ∘ fun ω (i : ↥S₂) ↦ ξ' i.1 ω := by
    ext ω <;> simp only [Function.comp_apply, ψ, hsum_eq]
  rw [hL, hR]
  exact hcomp

/-- Covariance identity for finite linear combinations of mutually independent, zero-mean,
unit-variance random variables in $L^2(\mu)$. -/
theorem integral_sum_mul_sum_eq {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (s : Finset κ) {ξ : κ → Ω → ℝ} (c d : κ → ℝ)
    (hindep : ProbabilityTheory.iIndepFun ξ μ)
    (hL2 : ∀ i ∈ s, MemLp (ξ i) 2 μ)
    (hmean : ∀ i ∈ s, ∫ ω, ξ i ω ∂μ = 0)
    (hsq : ∀ i ∈ s, ∫ ω, (ξ i ω) ^ 2 ∂μ = 1) :
    ∫ ω, (∑ i ∈ s, c i * ξ i ω) * (∑ i ∈ s, d i * ξ i ω) ∂μ = ∑ i ∈ s, c i * d i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    let X : Ω → ℝ := ξ a
    let U : Ω → ℝ := fun ω ↦ ∑ i ∈ s, c i * ξ i ω
    let V : Ω → ℝ := fun ω ↦ ∑ i ∈ s, d i * ξ i ω
    have hX_L2 : MemLp X 2 μ := hL2 a (Finset.mem_insert_self a s)
    have hU_L2 : MemLp U 2 μ :=
      memLp_finsetSum s fun i hi ↦ (hL2 i (Finset.mem_insert_of_mem hi)).const_mul (c i)
    have hV_L2 : MemLp V 2 μ :=
      memLp_finsetSum s fun i hi ↦ (hL2 i (Finset.mem_insert_of_mem hi)).const_mul (d i)
    have hX_int : Integrable X μ := hX_L2.integrable one_le_two
    have hU_int : Integrable U μ := hU_L2.integrable one_le_two
    have hV_int : Integrable V μ := hV_L2.integrable one_le_two
    have h_ind := indepFun_single_pair_sum ha c d hindep
      fun i hi ↦ (hL2 i hi).aestronglyMeasurable.aemeasurable
    have h_lin_meas : Measurable (fun p : ℝ × ℝ ↦ c a * p.2 + d a * p.1) :=
      (measurable_const.mul measurable_snd).add (measurable_const.mul measurable_fst)
    have h_cross_ind := h_ind.comp measurable_id h_lin_meas
    have h_lin_int : Integrable (fun ω ↦ c a * V ω + d a * U ω) μ :=
      (hV_int.const_mul (c a)).fun_add (hU_int.const_mul (d a))
    have h_cross_int : Integrable (fun ω ↦ X ω * (c a * V ω + d a * U ω)) μ :=
      h_cross_ind.integrable_mul hX_int h_lin_int
    have h_cross_zero : ∫ ω, X ω * (c a * V ω + d a * U ω) ∂μ = 0 := by
      have hm := h_cross_ind.integral_fun_mul_eq_mul_integral hX_int.1 h_lin_int.1
      change ∫ ω, X ω * (c a * V ω + d a * U ω) ∂μ =
        (∫ ω, X ω ∂μ) * ∫ ω, (c a * V ω + d a * U ω) ∂μ at hm
      rw [hm, hmean a (Finset.mem_insert_self a s), zero_mul]
    have hX2_int : Integrable (fun ω ↦ c a * d a * (X ω) ^ 2) μ :=
      hX_L2.integrable_sq.const_mul (c a * d a)
    have hUV_int : Integrable (fun ω ↦ U ω * V ω) μ := integrable_mul_of_memLp_two hU_L2 hV_L2
    have hexp (ω : Ω) : (∑ i ∈ insert a s, c i * ξ i ω) * (∑ i ∈ insert a s, d i * ξ i ω) =
        (c a * d a * (X ω) ^ 2 + X ω * (c a * V ω + d a * U ω)) + U ω * V ω := by
      simp only [Finset.sum_insert ha, X, U, V]; ring
    simp_rw [hexp]
    rw [integral_add (hX2_int.fun_add h_cross_int) hUV_int, integral_add hX2_int h_cross_int,
      integral_const_mul, hsq a (Finset.mem_insert_self a s), h_cross_zero,
      ih (fun i hi ↦ hL2 i (Finset.mem_insert_of_mem hi))
         (fun i hi ↦ hmean i (Finset.mem_insert_of_mem hi))
         (fun i hi ↦ hsq i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha]
    ring

/-- Exact fourth-moment covariance identity for finite linear combinations of mutually independent,
zero-mean, unit-variance random variables in $L^4(\mu)$. -/
theorem integral_sq_mul_sq_sub_eq {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (s : Finset κ) {ξ : κ → Ω → ℝ} (c d : κ → ℝ)
    (hindep : ProbabilityTheory.iIndepFun ξ μ)
    (hL4 : ∀ i ∈ s, MemLp (ξ i) 4 μ)
    (hmean : ∀ i ∈ s, ∫ ω, ξ i ω ∂μ = 0)
    (hsq : ∀ i ∈ s, ∫ ω, (ξ i ω) ^ 2 ∂μ = 1) :
    (∫ ω, (∑ i ∈ s, c i * ξ i ω) ^ 2 * (∑ i ∈ s, d i * ξ i ω) ^ 2 ∂μ) -
      (∑ i ∈ s, (c i) ^ 2) * (∑ i ∈ s, (d i) ^ 2) =
    (∑ i ∈ s, ((∫ ω, (ξ i ω) ^ 4 ∂μ) - 3) * (c i) ^ 2 * (d i) ^ 2) +
      2 * (∑ i ∈ s, c i * d i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hL2_all : ∀ i ∈ insert a s, MemLp (ξ i) 2 μ := fun i hi ↦
      (hL4 i hi).mono_exponent (by norm_num)
    let X : Ω → ℝ := ξ a
    let U : Ω → ℝ := fun ω ↦ ∑ i ∈ s, c i * ξ i ω
    let V : Ω → ℝ := fun ω ↦ ∑ i ∈ s, d i * ξ i ω
    have hX_L4 : MemLp X 4 μ := hL4 a (Finset.mem_insert_self a s)
    have hU_L4 : MemLp U 4 μ :=
      memLp_finsetSum s fun i hi ↦ (hL4 i (Finset.mem_insert_of_mem hi)).const_mul (c i)
    have hV_L4 : MemLp V 4 μ :=
      memLp_finsetSum s fun i hi ↦ (hL4 i (Finset.mem_insert_of_mem hi)).const_mul (d i)
    have hX_L2 : MemLp X 2 μ := hX_L4.mono_exponent (by norm_num)
    have hU_L2 : MemLp U 2 μ := hU_L4.mono_exponent (by norm_num)
    have hV_L2 : MemLp V 2 μ := hV_L4.mono_exponent (by norm_num)
    have hX2_L2 : MemLp (fun ω ↦ (X ω) ^ 2) 2 μ := memLp_sq_two_of_memLp_four hX_L4
    have hU2_L2 : MemLp (fun ω ↦ (U ω) ^ 2) 2 μ := memLp_sq_two_of_memLp_four hU_L4
    have hV2_L2 : MemLp (fun ω ↦ (V ω) ^ 2) 2 μ := memLp_sq_two_of_memLp_four hV_L4
    have h_ind := indepFun_single_pair_sum ha c d hindep
      fun i hi ↦ (hL4 i hi).aestronglyMeasurable.aemeasurable
    have hU_mean : ∫ ω, U ω ∂μ = 0 := by
      dsimp [U]
      rw [integral_finsetSum s fun i hi ↦
        ((hL2_all i (Finset.mem_insert_of_mem hi)).integrable one_le_two).const_mul (c i)]
      exact Finset.sum_eq_zero fun i hi ↦ by
        rw [integral_const_mul, hmean i (Finset.mem_insert_of_mem hi), mul_zero]
    have hV_mean : ∫ ω, V ω ∂μ = 0 := by
      dsimp [V]
      rw [integral_finsetSum s fun i hi ↦
        ((hL2_all i (Finset.mem_insert_of_mem hi)).integrable one_le_two).const_mul (d i)]
      exact Finset.sum_eq_zero fun i hi ↦ by
        rw [integral_const_mul, hmean i (Finset.mem_insert_of_mem hi), mul_zero]
    have hL2_s : ∀ i ∈ s, MemLp (ξ i) 2 μ := fun i hi ↦ hL2_all i (Finset.mem_insert_of_mem hi)
    have hmean_s : ∀ i ∈ s, ∫ ω, ξ i ω ∂μ = 0 := fun i hi ↦ hmean i (Finset.mem_insert_of_mem hi)
    have hsq_s : ∀ i ∈ s, ∫ ω, (ξ i ω) ^ 2 ∂μ = 1 := fun i hi ↦ hsq i (Finset.mem_insert_of_mem hi)
    have hU2_eq : ∫ ω, (U ω) ^ 2 ∂μ = ∑ i ∈ s, (c i) ^ 2 := by
      simpa only [sq] using integral_sum_mul_sum_eq s c c hindep hL2_s hmean_s hsq_s
    have hV2_eq : ∫ ω, (V ω) ^ 2 ∂μ = ∑ i ∈ s, (d i) ^ 2 := by
      simpa only [sq] using integral_sum_mul_sum_eq s d d hindep hL2_s hmean_s hsq_s
    have hUV_eq : ∫ ω, U ω * V ω ∂μ = ∑ i ∈ s, c i * d i :=
      integral_sum_mul_sum_eq s c d hindep hL2_s hmean_s hsq_s
    let P₃ : ℝ × ℝ → ℝ := fun p ↦ 2 * c a * d a * (c a * p.2 + d a * p.1)
    let P₂ : ℝ × ℝ → ℝ := fun p ↦ (c a) ^ 2 * p.2 ^ 2 + (d a) ^ 2 * p.1 ^ 2 +
      4 * c a * d a * (p.1 * p.2)
    let P₁ : ℝ × ℝ → ℝ := fun p ↦ 2 * c a * (p.1 * p.2 ^ 2) + 2 * d a * (p.1 ^ 2 * p.2)
    have hP₃_meas : Measurable P₃ :=
      measurable_const.mul ((measurable_const.mul measurable_snd).add
        (measurable_const.mul measurable_fst))
    have hP₂_meas : Measurable P₂ :=
      ((measurable_const.mul (measurable_snd.pow_const 2)).add
        (measurable_const.mul (measurable_fst.pow_const 2))).add
        (measurable_const.mul (measurable_fst.mul measurable_snd))
    have hP₁_meas : Measurable P₁ :=
      (measurable_const.mul (measurable_fst.mul (measurable_snd.pow_const 2))).add
        (measurable_const.mul ((measurable_fst.pow_const 2).mul measurable_snd))
    have hX3_int : Integrable (fun ω ↦ (X ω) ^ 3) μ := by
      simpa [pow_succ, sq] using integrable_mul_of_memLp_two hX2_L2 hX_L2
    have hX4_int : Integrable (fun ω ↦ (X ω) ^ 4) μ := by
      simpa [show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 by intro x; ring] using hX2_L2.integrable_sq
    have hP₃_int : Integrable (fun ω ↦ P₃ (U ω, V ω)) μ :=
      (((hV_L2.integrable one_le_two).const_mul (c a)).fun_add
        ((hU_L2.integrable one_le_two).const_mul (d a))).const_mul (2 * c a * d a)
    have hP₂_int : Integrable (fun ω ↦ P₂ (U ω, V ω)) μ :=
      ((hV_L2.integrable_sq.const_mul ((c a) ^ 2)).fun_add
        (hU_L2.integrable_sq.const_mul ((d a) ^ 2))).fun_add
        ((integrable_mul_of_memLp_two hU_L2 hV_L2).const_mul (4 * c a * d a))
    have hP₁_int : Integrable (fun ω ↦ P₁ (U ω, V ω)) μ :=
      ((integrable_mul_of_memLp_two hU_L2 hV2_L2).const_mul (2 * c a)).fun_add
        ((integrable_mul_of_memLp_two hU2_L2 hV_L2).const_mul (2 * d a))
    have h_ind₃ := h_ind.comp (measurable_id.pow_const 3) hP₃_meas
    have h_ind₂ := h_ind.comp (measurable_id.pow_const 2) hP₂_meas
    have h_ind₁ := h_ind.comp measurable_id hP₁_meas
    have hT₄_int : Integrable (fun ω ↦ (c a) ^ 2 * (d a) ^ 2 * (X ω) ^ 4) μ :=
      hX4_int.const_mul ((c a) ^ 2 * (d a) ^ 2)
    have hT₃_int : Integrable (fun ω ↦ (X ω) ^ 3 * P₃ (U ω, V ω)) μ :=
      h_ind₃.integrable_mul hX3_int hP₃_int
    have hT₂_int : Integrable (fun ω ↦ (X ω) ^ 2 * P₂ (U ω, V ω)) μ :=
      h_ind₂.integrable_mul hX_L2.integrable_sq hP₂_int
    have hT₁_int : Integrable (fun ω ↦ X ω * P₁ (U ω, V ω)) μ :=
      h_ind₁.integrable_mul (hX_L2.integrable one_le_two) hP₁_int
    have hT₀_int : Integrable (fun ω ↦ (U ω) ^ 2 * (V ω) ^ 2) μ :=
      integrable_mul_of_memLp_two hU2_L2 hV2_L2
    have hT₃_eq : ∫ ω, (X ω) ^ 3 * P₃ (U ω, V ω) ∂μ = 0 := by
      have hm := h_ind₃.integral_fun_mul_eq_mul_integral hX3_int.1 hP₃_int.1
      change ∫ ω, (X ω) ^ 3 * P₃ (U ω, V ω) ∂μ =
        (∫ ω, (X ω) ^ 3 ∂μ) * ∫ ω, P₃ (U ω, V ω) ∂μ at hm
      have hP₃_zero : ∫ ω, P₃ (U ω, V ω) ∂μ = 0 := by
        dsimp [P₃]
        rw [integral_const_mul, integral_add ((hV_L2.integrable one_le_two).const_mul (c a))
          ((hU_L2.integrable one_le_two).const_mul (d a)), integral_const_mul, integral_const_mul,
          hU_mean, hV_mean]; ring
      rw [hm, hP₃_zero, mul_zero]
    have hT₁_eq : ∫ ω, X ω * P₁ (U ω, V ω) ∂μ = 0 := by
      have hm := h_ind₁.integral_fun_mul_eq_mul_integral (hX_L2.integrable one_le_two).1 hP₁_int.1
      change ∫ ω, X ω * P₁ (U ω, V ω) ∂μ = (∫ ω, X ω ∂μ) * ∫ ω, P₁ (U ω, V ω) ∂μ at hm
      rw [hm, hmean a (Finset.mem_insert_self a s), zero_mul]
    have hT₂_eq : ∫ ω, (X ω) ^ 2 * P₂ (U ω, V ω) ∂μ =
        (c a) ^ 2 * (∑ i ∈ s, (d i) ^ 2) + (d a) ^ 2 * (∑ i ∈ s, (c i) ^ 2) +
          4 * c a * d a * (∑ i ∈ s, c i * d i) := by
      have hm := h_ind₂.integral_fun_mul_eq_mul_integral hX_L2.integrable_sq.1 hP₂_int.1
      change ∫ ω, (X ω) ^ 2 * P₂ (U ω, V ω) ∂μ = (∫ ω, (X ω) ^ 2 ∂μ) * ∫ ω, P₂ (U ω, V ω) ∂μ at hm
      rw [hm, hsq a (Finset.mem_insert_self a s), one_mul]
      dsimp [P₂]
      rw [integral_add ((hV_L2.integrable_sq.const_mul ((c a) ^ 2)).fun_add
          (hU_L2.integrable_sq.const_mul ((d a) ^ 2)))
          ((integrable_mul_of_memLp_two hU_L2 hV_L2).const_mul (4 * c a * d a)),
        integral_add (hV_L2.integrable_sq.const_mul ((c a) ^ 2))
          (hU_L2.integrable_sq.const_mul ((d a) ^ 2)),
        integral_const_mul, integral_const_mul, integral_const_mul, hV2_eq, hU2_eq, hUV_eq]
    have hexp (ω : Ω) : (∑ i ∈ insert a s, c i * ξ i ω) ^ 2 *
          (∑ i ∈ insert a s, d i * ξ i ω) ^ 2 =
        ((((c a) ^ 2 * (d a) ^ 2 * (X ω) ^ 4 + (X ω) ^ 3 * P₃ (U ω, V ω)) +
          (X ω) ^ 2 * P₂ (U ω, V ω)) + X ω * P₁ (U ω, V ω)) + (U ω) ^ 2 * (V ω) ^ 2 := by
      simp only [Finset.sum_insert ha, X, U, V, P₃, P₂, P₁]; ring
    simp_rw [hexp]
    rw [integral_add (((hT₄_int.fun_add hT₃_int).fun_add hT₂_int).fun_add hT₁_int) hT₀_int,
      integral_add ((hT₄_int.fun_add hT₃_int).fun_add hT₂_int) hT₁_int,
      integral_add (hT₄_int.fun_add hT₃_int) hT₂_int, integral_add hT₄_int hT₃_int,
      integral_const_mul, hT₃_eq, hT₂_eq, hT₁_eq]
    have h_ih := ih (fun i hi ↦ hL4 i (Finset.mem_insert_of_mem hi)) hmean_s hsq_s
    simp only [Finset.sum_insert ha]; dsimp [X, U, V] at h_ih ⊢
    linarith [show (c a * d a + ∑ i ∈ s, c i * d i) ^ 2 = (c a) ^ 2 * (d a) ^ 2 +
        2 * c a * d a * (∑ i ∈ s, c i * d i) + (∑ i ∈ s, c i * d i) ^ 2 by ring,
      show ((c a) ^ 2 + ∑ i ∈ s, (c i) ^ 2) * ((d a) ^ 2 + ∑ i ∈ s, (d i) ^ 2) =
        (c a) ^ 2 * (d a) ^ 2 + (c a) ^ 2 * (∑ i ∈ s, (d i) ^ 2) +
        (d a) ^ 2 * (∑ i ∈ s, (c i) ^ 2) + (∑ i ∈ s, (c i) ^ 2) * (∑ i ∈ s, (d i) ^ 2) by ring]

/-- Nonnegative integrable sequences whose expectations converge to $0$ converge to $0$ in
measure. -/
theorem tendstoInMeasure_zero_of_nonneg_integral_tendsto_zero {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {Δ : ℕ → Ω → ℝ}
    (h_nonneg : ∀ N ω, 0 ≤ Δ N ω) (h_int : ∀ N, Integrable (Δ N) μ)
    (h_tendsto : Filter.Tendsto (fun N ↦ ∫ ω, Δ N ω ∂μ) Filter.atTop (nhds 0)) :
    TendstoInMeasure μ Δ Filter.atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hε_ne : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  have h_bound (N : ℕ) :
      μ {ω | ε ≤ ‖Δ N ω - 0‖} ≤ ENNReal.ofReal ((∫ ω, Δ N ω ∂μ) / ε) := by
    have hmarkov := mul_meas_ge_le_lintegral₀ (h_int N).aemeasurable.ennreal_ofReal
      (ENNReal.ofReal ε)
    rw [← ofReal_integral_eq_lintegral_ofReal (h_int N)
      (Filter.Eventually.of_forall (h_nonneg N))] at hmarkov
    have hset : {ω | ε ≤ ‖Δ N ω - 0‖} =
        {ω | ENNReal.ofReal ε ≤ ENNReal.ofReal (Δ N ω)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, abs_of_nonneg (h_nonneg N ω)]
      exact (ENNReal.ofReal_le_ofReal_iff (h_nonneg N ω)).symm
    rw [hset, ENNReal.ofReal_div_of_pos hε]
    exact (ENNReal.le_div_iff_mul_le (Or.inl hε_ne) (Or.inl ENNReal.ofReal_ne_top)).mpr
      (by simpa [mul_comm] using hmarkov)
  have h_rhs : Filter.Tendsto (fun N ↦ ENNReal.ofReal ((∫ ω, Δ N ω ∂μ) / ε))
      Filter.atTop (nhds 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp (by simpa using h_tendsto.div_const ε)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_rhs
    (fun _ ↦ bot_le) h_bound

/-- Every causal linear process under zero-mean i.i.d. innovations has zero mean:
$\mathbb{E}[f_{t,j}] = 0$. -/
theorem IsCausalLinearProcess.integral_eq_zero {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M₄ : ℝ} {a : ℕ → ℝ} {z f : ℤ → ι → Ω → ℝ}
    (hz : IsIidStdInnovation μ M₄ z) (hf : IsCausalLinearProcess μ a z f)
    (t : ℤ) (j : ι) : ∫ ω, f t j ω ∂μ = 0 := by
  let S (N : ℕ) (ω : Ω) : ℝ := ∑ q ∈ Finset.range N, a q * z (t - (q : ℤ)) j ω
  have hS_L2 (N : ℕ) : MemLp (S N) 2 μ :=
    memLp_finsetSum _ fun q _ ↦
      ((hz.memLp_four (t - (q : ℤ)) j).mono_exponent (by norm_num)).const_mul (a q)
  have hS_mean (N : ℕ) : ∫ ω, S N ω ∂μ = 0 := by
    dsimp [S]
    rw [integral_finsetSum (Finset.range N) fun q _ ↦
      (((hz.memLp_four (t - (q : ℤ)) j).mono_exponent (by norm_num)).integrable
        one_le_two).const_mul (a q)]
    exact Finset.sum_eq_zero fun q _ ↦ by rw [integral_const_mul, hz.mean_zero, mul_zero]
  have hsq_le (N : ℕ) : (∫ ω, f t j ω ∂μ) ^ 2 ≤ ∫ ω, (f t j ω - S N ω) ^ 2 ∂μ := by
    let g : Ω → ℝ := fun ω ↦ f t j ω - S N ω
    have hg_L2 : MemLp g 2 μ := (hf.memLp_two t j).sub (hS_L2 N)
    have hg_int : Integrable g μ := hg_L2.integrable one_le_two
    let m : ℝ := ∫ ω, g ω ∂μ
    have hm_eq : m = ∫ ω, f t j ω ∂μ := by
      dsimp [m, g]
      rw [integral_sub ((hf.memLp_two t j).integrable one_le_two) ((hS_L2 N).integrable one_le_two),
        hS_mean N, sub_zero]
    have hnonneg : 0 ≤ ∫ ω, (g ω - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∫ ω, (g ω - m) ^ 2 ∂μ = (∫ ω, (g ω) ^ 2 ∂μ) - m ^ 2 := by
      have h1 : (fun ω ↦ (g ω - m) ^ 2) = fun ω ↦ ((g ω) ^ 2 - 2 * m * g ω) + m ^ 2 := by
        ext ω; ring
      rw [h1, integral_add (hg_L2.integrable_sq.sub' (hg_int.const_mul (2 * m)))
          (integrable_const (m ^ 2)),
        integral_sub hg_L2.integrable_sq (hg_int.const_mul (2 * m)),
        integral_const_mul, integral_const]
      simp [m]; ring
    rw [← hm_eq]; linarith
  have hle0 : (∫ ω, f t j ω ∂μ) ^ 2 ≤ 0 :=
    ge_of_tendsto (hf.l2_tendsto t j) (Filter.Eventually.of_forall hsq_le)
  nlinarith [sq_nonneg (∫ ω, f t j ω ∂μ)]

/-- Every causal linear process with $\sum_{q=0}^\infty a_q^2 = 1$ under unit-variance i.i.d.
innovations has unit second moment: $\mathbb{E}[f_{t,j}^2] = 1$. -/
theorem IsCausalLinearProcess.integral_sq_eq_one {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M₄ : ℝ} {a : ℕ → ℝ} {z f : ℤ → ι → Ω → ℝ}
    (hz : IsIidStdInnovation μ M₄ z) (hf : IsCausalLinearProcess μ a z f)
    (t : ℤ) (j : ι) : ∫ ω, (f t j ω) ^ 2 ∂μ = 1 := by
  let S (N : ℕ) (ω : Ω) : ℝ := ∑ q ∈ Finset.range N, a q * z (t - (q : ℤ)) j ω
  have h_ind_shift : ProbabilityTheory.iIndepFun (fun q : ℕ ↦ z (t - (q : ℤ)) j) μ :=
    hz.indep.precomp (g := fun q : ℕ ↦ (t - (q : ℤ), j)) fun q₁ q₂ h ↦ by
      have h1 := Prod.mk.inj h; omega
  have hS_sq (N : ℕ) : ∫ ω, (S N ω) ^ 2 ∂μ = ∑ q ∈ Finset.range N, (a q) ^ 2 := by
    simpa only [S, sq] using integral_sum_mul_sum_eq (Finset.range N) a a h_ind_shift
      (fun q _ ↦ (hz.memLp_four _ j).mono_exponent (by norm_num))
      (fun q _ ↦ hz.mean_zero _ j) (fun q _ ↦ hz.sq_mean_one _ j)
  have hS_tendsto : Filter.Tendsto (fun N ↦ ∫ ω, (S N ω) ^ 2 ∂μ) Filter.atTop (nhds 1) := by
    simp_rw [hS_sq]; rw [← hf.tsum_sq_eq_one]; exact hf.summable_sq.hasSum.tendsto_sum_nat
  have hf_int : Integrable (fun ω ↦ (f t j ω) ^ 2) μ := (hf.memLp_two t j).integrable_sq
  have h_eta (η : ℝ) (hη : 0 < η) :
      |(∫ ω, (f t j ω) ^ 2 ∂μ) - 1| ≤ η * ∫ ω, (f t j ω) ^ 2 ∂μ := by
    have h_step (N : ℕ) : |(∫ ω, (f t j ω) ^ 2 ∂μ) - ∫ ω, (S N ω) ^ 2 ∂μ| ≤
        (1 + 1 / η) * (∫ ω, (f t j ω - S N ω) ^ 2 ∂μ) + η * ∫ ω, (f t j ω) ^ 2 ∂μ := by
      have hS_int : Integrable (fun ω ↦ (S N ω) ^ 2) μ :=
        (memLp_finsetSum _ fun q _ ↦
          ((hz.memLp_four _ j).mono_exponent (by norm_num)).const_mul (a q)).integrable_sq
      have hg_int : Integrable (fun ω ↦ (f t j ω - S N ω) ^ 2) μ :=
        ((hf.memLp_two t j).sub (memLp_finsetSum _ fun q _ ↦
          ((hz.memLp_four _ j).mono_exponent (by norm_num)).const_mul (a q))).integrable_sq
      rw [← integral_sub hf_int hS_int, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have h_pt (ω : Ω) : ‖(f t j ω) ^ 2 - (S N ω) ^ 2‖ ≤
          (1 + 1 / η) * (f t j ω - S N ω) ^ 2 + η * (f t j ω) ^ 2 := by
        rw [Real.norm_eq_abs, abs_le]
        let g := f t j ω - S N ω
        have h_id : (f t j ω) ^ 2 - (S N ω) ^ 2 = 2 * g * f t j ω - g ^ 2 := by dsimp [g]; ring
        have h_am₁ : 0 ≤ (g - η * f t j ω) ^ 2 / η := div_nonneg (sq_nonneg _) hη.le
        have h_am₂ : 0 ≤ (g + η * f t j ω) ^ 2 / η := div_nonneg (sq_nonneg _) hη.le
        have heq₁ : (g - η * f t j ω) ^ 2 / η = (1 / η) * g ^ 2 - 2 * g * f t j ω +
            η * (f t j ω) ^ 2 := by field_simp [hη.ne']; ring
        have heq₂ : (g + η * f t j ω) ^ 2 / η = (1 / η) * g ^ 2 + 2 * g * f t j ω +
            η * (f t j ω) ^ 2 := by field_simp [hη.ne']; ring
        rw [h_id]; constructor <;> linarith [sq_nonneg g]
      exact (integral_mono (hf_int.sub hS_int).norm
        ((hg_int.const_mul (1 + 1 / η)).fun_add (hf_int.const_mul η)) h_pt).trans_eq
        (by rw [integral_add (hg_int.const_mul _) (hf_int.const_mul _),
          integral_const_mul, integral_const_mul])
    have hlhs : Filter.Tendsto (fun N ↦ |(∫ ω, (f t j ω) ^ 2 ∂μ) - ∫ ω, (S N ω) ^ 2 ∂μ|)
        Filter.atTop (nhds |(∫ ω, (f t j ω) ^ 2 ∂μ) - 1|) :=
      (tendsto_const_nhds.sub hS_tendsto).abs
    have hrhs : Filter.Tendsto
        (fun N ↦ (1 + 1 / η) * (∫ ω, (f t j ω - S N ω) ^ 2 ∂μ) + η * ∫ ω, (f t j ω) ^ 2 ∂μ)
        Filter.atTop (nhds (η * ∫ ω, (f t j ω) ^ 2 ∂μ)) := by
      simpa using ((hf.l2_tendsto t j).const_mul (1 + 1 / η)).add tendsto_const_nhds
    exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall h_step)
  by_contra hne
  have hpos : 0 < |(∫ ω, (f t j ω) ^ 2 ∂μ) - 1| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hf_nn : 0 ≤ ∫ ω, (f t j ω) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  let η₀ := |(∫ ω, (f t j ω) ^ 2 ∂μ) - 1| / (2 * (∫ ω, (f t j ω) ^ 2 ∂μ + 1))
  have hden : 0 < 2 * (∫ ω, (f t j ω) ^ 2 ∂μ + 1) := by linarith
  have hlt : η₀ * ∫ ω, (f t j ω) ^ 2 ∂μ < |(∫ ω, (f t j ω) ^ 2 ∂μ) - 1| := by
    dsimp [η₀]; rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; nlinarith
  linarith [h_eta η₀ (div_pos hpos hden)]

end Papers.arxiv_2405_07294

end
