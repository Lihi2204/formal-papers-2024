module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joy Qiping Yang, Salman Salamatian, Ziteng
   Sun, Ananda Theertha Suresh, Ahmad Beirami, "Asymptotics of Language Model Alignment",
   arXiv:2404.01730 (v1), https://arxiv.org/abs/2404.01730. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01730.BestOfNTypeConvergence
public import Papers.arxiv_2404_01730.RewardLDP

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Best-of-$N$ Alignment: Asymptotic Reward and KL Equivalence and LDP Conjecture

Formalization of Lemma 8 (`main.tex:996-1017`), Theorem 2 (`main.tex:1021-1031`), and the open
best-of-$N$ Large Deviation Principle conjecture (`main.tex:1039`) of Yang, Salamatian, Sun,
Suresh, and Beirami (arXiv:2404.01730v1).

## Main declarations

- `Papers.arxiv_2404_01730.tendsto_bestOfNPMF_crossEntropy_of_tilt`,
  `Papers.arxiv_2404_01730.tendsto_bestOfNPMF_crossEntropy`,
  `Papers.arxiv_2404_01730.tendsto_bestOfNPMF_crossEntropy_of_ge`,
  `Papers.arxiv_2404_01730.tendsto_bestOfNPMF_crossEntropy_all_budgets`
- `Papers.arxiv_2404_01730.tendsto_bestOfNPMF_klDiv_of_tilt`,
  `Papers.arxiv_2404_01730.tendsto_bestOfNPMF_klDiv`
- `Papers.arxiv_2404_01730.alignedRewardRateFunction`,
  `Papers.arxiv_2404_01730.alignedRewardRateFunction_eq_alignedRewardRate`,
  `Papers.arxiv_2404_01730.BestOfNLDPConjecture`,
  `Papers.arxiv_2404_01730.bestOfNLDPConjecture_iff`

## Source correspondence

- `main.tex` (arXiv:2404.01730v1):
  - Lemma 8 (best-of-$N$ expected reward equivalence, L996–1017):
    `tendsto_bestOfNPMF_crossEntropy_of_tilt`, `tendsto_bestOfNPMF_crossEntropy`,
    `tendsto_bestOfNPMF_crossEntropy_of_ge`, `tendsto_bestOfNPMF_crossEntropy_all_budgets`.
  - Theorem 2 (asymptotic KL equivalence, L1021–1031):
    `tendsto_bestOfNPMF_klDiv_of_tilt`, `tendsto_bestOfNPMF_klDiv`.
  - Conjecture (best-of-$N$ LDP, L1039): `alignedRewardRateFunction`,
    `alignedRewardRateFunction_eq_alignedRewardRate`, `BestOfNLDPConjecture`.

## Formalization notes

- As in Lemma 4 (`main.tex:546`), Lemma 8 and Theorem 2 (`main.tex:998, 1024`) write
  $\delta \in [0, \log(1/\zeta)]$, whereas the tilt parameter $\alpha(\delta)$ solving
  $D_{\mathrm{KL}}(T(q, p, \alpha) \Vert p) = \delta$ exists on $[0, -\log p(k_{\max}))$.
  For Lemma 8, `tendsto_bestOfNPMF_crossEntropy` covers $0 \le \delta < -\log p(k_{\max})$,
  `tendsto_bestOfNPMF_crossEntropy_of_ge` covers $\delta \ge -\log p(k_{\max})$ (with
  $\phi_\delta = \delta_{k_{\max}}$), and `tendsto_bestOfNPMF_crossEntropy_all_budgets` unifies
  all $\delta \ge 0$ (including $[0, \log(1/\zeta)]$). For Theorem 2,
  `tendsto_bestOfNPMF_klDiv` covers the sharp domain $0 \le \delta < -\log p(k_{\max})$
  (for $\delta \ge -\log p(k_{\max})$, $\phi_\delta^{\otimes m} = \delta_{k_{\max}}^{\otimes m}$
  has singleton support while $\pi_{N(m)}^m$ has full support, so
  $D_{\mathrm{KL}}(\pi_{N(m)}^m \Vert \phi_\delta^{\otimes m}) = +\infty$, recorded in
  `FormalizationNotes.lean`).
-/

public section

open Filter Topology MeasureTheory InformationTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2404_01730

/-! ### 6. Lemma 8 & Theorem 2: Asymptotic reward and KL equivalence (`main.tex:996-1031`) -/

section AsymptoticEquivalence

private lemma abs_div_crossEntropy_pmfPi_sub_le {K m : ℕ} (hm : 1 ≤ m)
    {q : PMF (Fin K)} (hq : ∀ k : Fin K, q k ≠ 0) (μ : PMF (Fin m → Fin K))
    (ϕ : PMF (Fin K)) {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hbad : ∑ y ∈ Finset.univ.filter (fun y : Fin m → Fin K ↦
        ∃ k : Fin K, ε₁ < |(seqType hm y k).toReal - (ϕ k).toReal|), (μ y).toReal < ε₁) :
    |(1 / (m : ℝ)) * realCrossEntropy μ (pmfPi m q) - realCrossEntropy ϕ q| ≤
      ε₁ * ((∑ k : Fin K, (-Real.log (q k).toReal)) + 1) +
        (∑ k : Fin K, (-Real.log (q k).toReal)) * ε₁ := by
  classical
  let L : ℝ := ∑ k : Fin K, (-Real.log (q k).toReal)
  have hlog_nn : ∀ k : Fin K, 0 ≤ -Real.log (q k).toReal := fun k ↦ by
    linarith [Real.log_nonpos (ENNReal.toReal_pos (hq k) (q.apply_ne_top k)).le
      (ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one k))]
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun k _ ↦ hlog_nn k
  set P : (Fin m → Fin K) → Prop := fun y ↦
    ∃ k : Fin K, ε₁ < |(seqType hm y k).toReal - (ϕ k).toReal|
  set E_bad := Finset.univ.filter P
  set E_good := Finset.univ.filter fun y ↦ ¬ P y
  change ∑ y ∈ E_bad, (μ y).toReal < ε₁ at hbad
  have h_ce_all : ∀ ν : PMF (Fin K), |realCrossEntropy ν q - realCrossEntropy ϕ q| ≤ L := fun ν ↦ by
    rw [realCrossEntropy_def, realCrossEntropy_def, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    have hν1 : (ν k).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (ν.coe_le_one k)
    have hϕ1 : (ϕ k).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (ϕ.coe_le_one k)
    have h1 : |(ν k).toReal - (ϕ k).toReal| ≤ 1 :=
      abs_le.mpr ⟨by linarith [ENNReal.toReal_nonneg (a := ν k)],
        by linarith [ENNReal.toReal_nonneg (a := ϕ k)]⟩
    rw [← sub_mul, abs_mul, abs_of_nonneg (hlog_nn k)]; nlinarith [hlog_nn k]
  have h_ce_good : ∀ y ∈ E_good,
      |realCrossEntropy (seqType hm y) q - realCrossEntropy ϕ q| ≤ ε₁ * L := fun y hy ↦ by
    have hnot : ∀ k : Fin K, |(seqType hm y k).toReal - (ϕ k).toReal| ≤ ε₁ := fun k ↦ by
      by_contra hgt; push Not at hgt; exact (Finset.mem_filter.mp hy).2 ⟨k, hgt⟩
    rw [realCrossEntropy_def, realCrossEntropy_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [← sub_mul, abs_mul, abs_of_nonneg (hlog_nn k)]
    exact mul_le_mul_of_nonneg_right (hnot k) (hlog_nn k)
  have hce_diff : (1 / (m : ℝ)) * realCrossEntropy μ (pmfPi m q) - realCrossEntropy ϕ q =
      ∑ y : Fin m → Fin K,
        (μ y).toReal * (realCrossEntropy (seqType hm y) q - realCrossEntropy ϕ q) := by
    rw [realCrossEntropy_def]
    have h1 : (1 / (m : ℝ)) * ∑ y : Fin m → Fin K, (μ y).toReal * (-Real.log (pmfPi m q y).toReal) =
        ∑ y : Fin m → Fin K, (μ y).toReal * realCrossEntropy (seqType hm y) q := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← neg_log_pmfPi_div_eq_crossEntropy_seqType hm hq y, one_div, div_eq_inv_mul,
        mul_left_comm]
    have h2 : realCrossEntropy ϕ q = ∑ y : Fin m → Fin K, (μ y).toReal * realCrossEntropy ϕ q := by
      conv_lhs => rw [← one_mul (realCrossEntropy ϕ q), ← μ.sum_toReal_eq_one, Finset.sum_mul]
    conv_lhs => rw [h1, h2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ (mul_sub _ _ _).symm
  have hgood_le : ∑ y ∈ E_good, (μ y).toReal ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (fun y hy ↦ (Finset.mem_filter.mp hy).1)
      fun _ _ _ ↦ ENNReal.toReal_nonneg).trans μ.sum_toReal_eq_one.le
  rw [hce_diff]
  calc |∑ y : Fin m → Fin K,
          (μ y).toReal * (realCrossEntropy (seqType hm y) q - realCrossEntropy ϕ q)|
      ≤ ∑ y : Fin m → Fin K,
          (μ y).toReal * |realCrossEntropy (seqType hm y) q - realCrossEntropy ϕ q| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ by
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg])
    _ = ∑ y ∈ E_good, (μ y).toReal * |realCrossEntropy (seqType hm y) q - realCrossEntropy ϕ q| +
        ∑ y ∈ E_bad, (μ y).toReal * |realCrossEntropy (seqType hm y) q - realCrossEntropy ϕ q| :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ P _).symm.trans (add_comm _ _)
    _ ≤ (∑ y ∈ E_good, (μ y).toReal) * (ε₁ * L) + (∑ y ∈ E_bad, (μ y).toReal) * L :=
        add_le_add (by rw [Finset.sum_mul]; exact Finset.sum_le_sum fun y hy ↦
          mul_le_mul_of_nonneg_left (h_ce_good y hy) ENNReal.toReal_nonneg)
          (by rw [Finset.sum_mul]; exact Finset.sum_le_sum fun y _ ↦
            mul_le_mul_of_nonneg_left (h_ce_all _) ENNReal.toReal_nonneg)
    _ ≤ 1 * (ε₁ * L) + ε₁ * L := add_le_add (mul_le_mul_of_nonneg_right hgood_le (by positivity))
        (mul_le_mul_of_nonneg_right hbad.le hL_nn)
    _ ≤ ε₁ * (L + 1) + L * ε₁ := by nlinarith

private lemma tendsto_bestOfNPMF_crossEntropy_of_type_deviation {K : ℕ} {ζ : ℝ}
    {p q : PMF (Fin K)} (hq : InSimplexInterior ζ q) (ϕ : PMF (Fin K)) (δ : ℝ)
    (hdev : ∀ ε : ℝ, 0 < ε → Tendsto (fun m : ℕ ↦
      if hm : 1 ≤ m then
        ∑ y ∈ Finset.univ.filter (fun y : Fin m → Fin K ↦
          ∃ k : Fin K, ε < |(seqType hm y k).toReal - (ϕ k).toReal|),
          (bestOfNPMF (one_le_bestOfNSampleCount δ m) (pmfPi m p) (seqReward q m) y).toReal
      else 0) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ ↦
      (1 / (m : ℝ)) * realCrossEntropy
        (bestOfNPMF (one_le_bestOfNSampleCount δ m) (pmfPi m p) (seqReward q m))
        (pmfPi m q)) atTop
      (𝓝 (realCrossEntropy ϕ q)) := by
  let L : ℝ := ∑ k : Fin K, (-Real.log (q k).toReal)
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun k _ ↦ by
    linarith [Real.log_nonpos (hq.apply_toReal_pos k).le
      (ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one k))]
  have hL_pos : 0 < 2 * (L + 1) := by linarith
  rw [Metric.tendsto_atTop]; intro η hη
  let ε₁ := η / (2 * (L + 1))
  have hε₁_pos : 0 < ε₁ := div_pos hη hL_pos
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp (hdev ε₁ hε₁_pos) ε₁ hε₁_pos
  refine ⟨max 1 M₁, fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_left 1 M₁) hm
  have hbad : ∑ y ∈ Finset.univ.filter (fun y : Fin m → Fin K ↦
      ∃ k : Fin K, ε₁ < |(seqType hm1 y k).toReal - (ϕ k).toReal|),
      (bestOfNPMF (one_le_bestOfNSampleCount δ m) (pmfPi m p) (seqReward q m) y).toReal < ε₁ := by
    have hM := hM₁ m (le_trans (le_max_right 1 M₁) hm)
    simp only [hm1, ↓reduceDIte, Real.dist_eq, sub_zero,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)] at hM
    exact hM
  rw [Real.dist_eq]
  refine (abs_div_crossEntropy_pmfPi_sub_le hm1 hq.apply_ne_zero _ _ hε₁_pos hbad).trans_lt ?_
  have hεL : ε₁ * (L + 1) = η / 2 := by dsimp only [ε₁]; field_simp [hL_pos.ne']
  have hLε : L * ε₁ < η / 2 := by
    have : L < L + 1 := by linarith
    nlinarith
  linarith

/-- Tilt-parameterized form of Lemma 8 (`cor:same_reward`): for any tilt $\alpha \ge 0$ with
$\delta = D_{\mathrm{KL}}(T(q, p, \alpha) \Vert p)$ and
$N(m) = \max(1, \lfloor e^{m \delta} \rfloor)$, the normalized cross-entropy
$\frac{1}{m} H(\pi_{N(m)}^m \Vert q^{\otimes m})$ converges to $H(T(q, p, \alpha) \Vert q)$ as
$m \to \infty$. -/
theorem tendsto_bestOfNPMF_crossEntropy_of_tilt {K : ℕ} [NeZero K] {ζ : ℝ} {p q : PMF (Fin K)}
    (hp : InSimplexInterior ζ p) (hq : InSimplexInterior ζ q)
    {α : ℝ} (hα0 : 0 ≤ α) :
    let ϕ := mismatchedTilt hp.apply_ne_zero hq.apply_ne_zero α
    let δ := realKL ϕ p
    Tendsto (fun m : ℕ ↦
      (1 / (m : ℝ)) * realCrossEntropy
        (bestOfNPMF (one_le_bestOfNSampleCount δ m) (pmfPi m p) (seqReward q m))
        (pmfPi m q)) atTop
      (𝓝 (realCrossEntropy ϕ q)) :=
  tendsto_bestOfNPMF_crossEntropy_of_type_deviation hq _ _
    fun _ hε ↦ tendsto_bestOfNPMF_type_deviation_of_tilt hp hq hα0 hε

/-- Lemma 8 (`cor:same_reward`, `main.tex:996-1017`): under Assumptions 1–2, for
$0 \le \delta < -\log p(k_{\max})$ and $N(m) = \max(1, \lfloor e^{m \delta} \rfloor)$, there is a
unique tilt $\alpha(\delta) \ge 0$ with $D_{\mathrm{KL}}(\phi_\delta \Vert p) = \delta$
($\phi_\delta = T(q, p, \alpha(\delta))$) and the normalized cross-entropy
$\frac{1}{m} H(\pi_{N(m)}^m \Vert q^{\otimes m})$ converges to $H(\phi_\delta \Vert q)$ as
$m \to \infty$. -/
theorem tendsto_bestOfNPMF_crossEntropy {K : ℕ} [NeZero K] {ζ : ℝ} {p q : PMF (Fin K)}
    (hp : InSimplexInterior ζ p) (hq : InSimplexInterior ζ q)
    (kmax : Fin K) (hkmax : ∀ k : Fin K, k ≠ kmax → (q k).toReal < (q kmax).toReal)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδmax : δ < -Real.log (p kmax).toReal) :
    ∃! α : ℝ, 0 ≤ α ∧
      realKL (mismatchedTilt hp.apply_ne_zero hq.apply_ne_zero α) p = δ ∧
      Tendsto (fun m : ℕ ↦
        (1 / (m : ℝ)) * realCrossEntropy
          (bestOfNPMF (one_le_bestOfNSampleCount δ m) (pmfPi m p) (seqReward q m))
          (pmfPi m q)) atTop
        (𝓝 (realCrossEntropy (mismatchedTilt hp.apply_ne_zero hq.apply_ne_zero α) q)) := by
  obtain ⟨α, ⟨hα0, hα_eq⟩, hα_uniq⟩ :=
    existsUnique_tiltParameter hp.apply_ne_zero hq.apply_ne_zero kmax hkmax hδ0 hδmax
  refine ⟨α, ⟨hα0, hα_eq, ?_⟩, fun β ⟨hβ0, hβ_eq, _⟩ ↦ hα_uniq β ⟨hβ0, hβ_eq⟩⟩
  have hce := tendsto_bestOfNPMF_crossEntropy_of_tilt hp hq hα0
  dsimp only at hce
  rwa [hα_eq] at hce

/-- Saturated regime of Lemma 8 (`cor:same_reward`, `main.tex:996-1017`): when
$\delta \ge -\log p(k_{\max})$ (where the unique optimal KL-aligned model is $\delta_{k_{\max}}$),
$\frac{1}{m} H(\pi_{N(m)}^m \Vert q^{\otimes m})$ converges to
$H(\delta_{k_{\max}} \Vert q) = -\log q(k_{\max})$ as $m \to \infty$. -/
theorem tendsto_bestOfNPMF_crossEntropy_of_ge {K : ℕ} [NeZero K] {ζ : ℝ} {p q : PMF (Fin K)}
    (hp : InSimplexInterior ζ p) (hq : InSimplexInterior ζ q)
    (kmax : Fin K) (hkmax : ∀ k : Fin K, k ≠ kmax → (q k).toReal < (q kmax).toReal)
    {δ : ℝ} (hδ : -Real.log (p kmax).toReal ≤ δ) :
    Tendsto (fun m : ℕ ↦
      (1 / (m : ℝ)) * realCrossEntropy
        (bestOfNPMF (one_le_bestOfNSampleCount δ m) (pmfPi m p) (seqReward q m))
        (pmfPi m q)) atTop
      (𝓝 (realCrossEntropy (PMF.pure kmax) q)) :=
  tendsto_bestOfNPMF_crossEntropy_of_type_deviation hq (PMF.pure kmax) δ
    fun _ hε ↦ tendsto_bestOfNPMF_type_deviation_of_ge hp hq kmax hkmax hδ hε

/-- Complete two-regime Lemma 8 (`cor:same_reward`, `main.tex:996-1017`): under Assumptions 1–2,
for **every** $\delta \ge 0$ (in particular every $\delta \in [0, \log(1/\zeta)]$), there is a
unique single-letter distribution $\phi_\delta$ whose product $\phi_\delta^{\otimes m}$ is the
unique optimal KL-aligned model at budget $m \delta$ for all $m \ge 1$, and
$\lim_{m \to \infty} \frac{1}{m} H(\pi_{N(m)}^m \Vert q^{\otimes m}) =
\lim_{m \to \infty} \frac{1}{m} H(\phi_\delta^{\otimes m} \Vert q^{\otimes m}) =
H(\phi_\delta \Vert q)$. -/
theorem tendsto_bestOfNPMF_crossEntropy_all_budgets {K : ℕ} [NeZero K] {ζ : ℝ}
    {p q : PMF (Fin K)} (hp : InSimplexInterior ζ p) (hq : InSimplexInterior ζ q)
    (kmax : Fin K) (hkmax : ∀ k : Fin K, k ≠ kmax → (q k).toReal < (q kmax).toReal)
    {δ : ℝ} (hδ0 : 0 ≤ δ) :
    ∃! ϕδ : PMF (Fin K),
      (∀ m : ℕ, 1 ≤ m →
        IsOptimalKLAligned (pmfPi m p) (pmfPi m q) (pmfPi m ϕδ) ((m : ℝ) * δ) ∧
        ∀ ψ : PMF (Fin m → Fin K),
          IsOptimalKLAligned (pmfPi m p) (pmfPi m q) ψ ((m : ℝ) * δ) → ψ = pmfPi m ϕδ) ∧
      Tendsto (fun m : ℕ ↦
        (1 / (m : ℝ)) * realCrossEntropy
          (bestOfNPMF (one_le_bestOfNSampleCount δ m) (pmfPi m p) (seqReward q m))
          (pmfPi m q)) atTop
        (𝓝 (realCrossEntropy ϕδ q)) ∧
      Tendsto (fun m : ℕ ↦
        (1 / (m : ℝ)) * realCrossEntropy (pmfPi m ϕδ) (pmfPi m q)) atTop
        (𝓝 (realCrossEntropy ϕδ q)) := by
  obtain ⟨ϕδ, ⟨hopt, hdev⟩, huniq⟩ :=
    tendsto_bestOfNPMF_type_deviation_all_budgets hp hq kmax hkmax hδ0
  have hpi_lim : Tendsto (fun m : ℕ ↦
      (1 / (m : ℝ)) * realCrossEntropy (pmfPi m ϕδ) (pmfPi m q)) atTop
      (𝓝 (realCrossEntropy ϕδ q)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    rw [realCrossEntropy_pmfPi m ϕδ hq.apply_ne_zero]
    field_simp [hm_pos.ne']
  exact ⟨ϕδ, ⟨hopt, tendsto_bestOfNPMF_crossEntropy_of_type_deviation hq ϕδ δ hdev, hpi_lim⟩,
    fun ψ ⟨hψ_opt, _⟩ ↦ by
      have h1 : pmfPi 1 ψ = pmfPi 1 ϕδ := (hopt 1 le_rfl).2 (pmfPi 1 ψ) (hψ_opt 1 le_rfl).1
      ext k
      have hk := congrArg (fun μ : PMF (Fin 1 → Fin K) ↦ μ (fun _ ↦ k)) h1
      simpa [pmfPi_apply] using hk⟩

/-- Tilt-parameterized form of Theorem 2 (`thm:kl_divergence`): for any tilt $\alpha \ge 0$ with
$\delta = D_{\mathrm{KL}}(T(q, p, \alpha) \Vert p)$ and
$N(m) = \max(1, \lfloor e^{m \delta} \rfloor)$,
$\lim_{m \to \infty} \frac{1}{m} D_{\mathrm{KL}}(\pi_{N(m)}^m \Vert T(q, p, \alpha)^{\otimes m})
= 0$. -/
theorem tendsto_bestOfNPMF_klDiv_of_tilt {K : ℕ} [NeZero K] {ζ : ℝ} {p q : PMF (Fin K)}
    (hp : InSimplexInterior ζ p) (hq : InSimplexInterior ζ q)
    {α : ℝ} (hα0 : 0 ≤ α) :
    let ϕ := mismatchedTilt hp.apply_ne_zero hq.apply_ne_zero α
    let δ := realKL ϕ p
    Tendsto (fun m : ℕ ↦
      (1 / (m : ℝ)) * realKL
        (bestOfNPMF (one_le_bestOfNSampleCount δ m) (pmfPi m p) (seqReward q m))
        (pmfPi m ϕ)) atTop (𝓝 0) := by
  intro ϕ δ
  have hδ0 : 0 ≤ δ := realKL_nonneg fun k _ ↦ (p.mem_support_iff k).2 (hp.apply_ne_zero k)
  have hce_lim := tendsto_bestOfNPMF_crossEntropy_of_tilt hp hq hα0
  dsimp only at hce_lim
  have h_upper : ∀ᶠ m : ℕ in atTop,
      (1 / (m : ℝ)) * realKL
        (bestOfNPMF (one_le_bestOfNSampleCount δ m) (pmfPi m p) (seqReward q m))
        (pmfPi m ϕ) ≤
      α * max 0 ((1 / (m : ℝ)) * realCrossEntropy
        (bestOfNPMF (one_le_bestOfNSampleCount δ m) (pmfPi m p) (seqReward q m))
        (pmfPi m q) - realCrossEntropy ϕ q) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    let π_m := bestOfNPMF (one_le_bestOfNSampleCount δ m) (pmfPi m p) (seqReward q m)
    have h_tilt_prod := mismatchedTilt_pmfPi m hp.apply_ne_zero hq.apply_ne_zero α
    have h_kl_opt : realKL (mismatchedTilt (pmfPi_apply_ne_zero m hp.apply_ne_zero)
        (pmfPi_apply_ne_zero m hq.apply_ne_zero) α) (pmfPi m p) = (m : ℝ) * δ := by
      rw [h_tilt_prod, realKL_pmfPi m ϕ hp.apply_ne_zero]
    have h_kl_π : realKL π_m (pmfPi m p) ≤ (m : ℝ) * δ :=
      (realKL_bestOfNPMF_le_log (one_le_bestOfNSampleCount δ m)
        (pmfPi_apply_ne_zero m hp.apply_ne_zero) (seqReward q m)).trans
        ((Real.log_le_log (Nat.cast_pos.mpr (by have := one_le_bestOfNSampleCount δ m; omega))
          (bestOfNSampleCount_le_exp hδ0 m)).trans (Real.log_exp _).le)
    let ε_m := max 0 ((1 / (m : ℝ)) * realCrossEntropy π_m (pmfPi m q) - realCrossEntropy ϕ q)
    have hce_π : realCrossEntropy π_m (pmfPi m q) ≤
        realCrossEntropy (mismatchedTilt (pmfPi_apply_ne_zero m hp.apply_ne_zero)
          (pmfPi_apply_ne_zero m hq.apply_ne_zero) α) (pmfPi m q) + (m : ℝ) * ε_m := by
      rw [h_tilt_prod, realCrossEntropy_pmfPi m ϕ hq.apply_ne_zero]
      have := mul_le_mul_of_nonneg_left (le_max_right 0
        ((1 / (m : ℝ)) * realCrossEntropy π_m (pmfPi m q) - realCrossEntropy ϕ q)) hm_pos.le
      have hrew : (m : ℝ) * ((1 / (m : ℝ)) * realCrossEntropy π_m (pmfPi m q) -
          realCrossEntropy ϕ q) =
          realCrossEntropy π_m (pmfPi m q) - (m : ℝ) * realCrossEntropy ϕ q := by
        field_simp [hm_pos.ne']
      linarith
    have hkl_bound := klDiv_le_of_crossEntropy_le
      (pmfPi_apply_ne_zero m hp.apply_ne_zero) (pmfPi_apply_ne_zero m hq.apply_ne_zero)
      hα0 h_kl_opt h_kl_π hce_π
    rw [h_tilt_prod] at hkl_bound
    calc (1 / (m : ℝ)) * realKL π_m (pmfPi m ϕ)
        ≤ (1 / (m : ℝ)) * (α * ((m : ℝ) * ε_m)) :=
          mul_le_mul_of_nonneg_left hkl_bound (by positivity)
      _ = α * ε_m := by field_simp [hm_pos.ne']
  have hsub : Tendsto (fun m : ℕ ↦ (1 / (m : ℝ)) * realCrossEntropy
      (bestOfNPMF (one_le_bestOfNSampleCount δ m) (pmfPi m p) (seqReward q m))
      (pmfPi m q) - realCrossEntropy ϕ q) atTop (𝓝 0) := by
    simpa [ϕ] using hce_lim.sub (tendsto_const_nhds (x := realCrossEntropy ϕ q))
  exact squeeze_zero' (Eventually.of_forall fun m ↦ mul_nonneg (by positivity) (realKL_nonneg
    fun y _ ↦ ((pmfPi m ϕ).mem_support_iff y).2 (pmfPi_apply_ne_zero m
      (mismatchedTilt_apply_ne_zero hp.apply_ne_zero hq.apply_ne_zero α) y)))
    h_upper (by simpa using tendsto_const_nhds.mul ((tendsto_const_nhds (x := (0 : ℝ))).max hsub))

/-- Theorem 2 (`thm:kl_divergence`, `main.tex:1021-1031`): under Assumptions 1–2, for
$0 \le \delta < -\log p(k_{\max})$ and $N(m) = \max(1, \lfloor e^{m \delta} \rfloor)$, there is a
unique tilt $\alpha(\delta) \ge 0$ with $D_{\mathrm{KL}}(\phi_\delta \Vert p) = \delta$
($\phi_\delta = T(q, p, \alpha(\delta))$) and the normalized KL divergence between the
best-of-$N(m)$ distribution $\pi_{N(m)}^m$ and the optimal KL-aligned product distribution
$\phi_\delta^{\otimes m}$ vanishes asymptotically:
$$\lim_{m \to \infty} \frac{1}{m} D_{\mathrm{KL}}(\pi_{N(m)}^m \Vert \phi_\delta^{\otimes m})
  = 0.$$ -/
theorem tendsto_bestOfNPMF_klDiv {K : ℕ} [NeZero K] {ζ : ℝ} {p q : PMF (Fin K)}
    (hp : InSimplexInterior ζ p) (hq : InSimplexInterior ζ q)
    (kmax : Fin K) (hkmax : ∀ k : Fin K, k ≠ kmax → (q k).toReal < (q kmax).toReal)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδmax : δ < -Real.log (p kmax).toReal) :
    ∃! α : ℝ, 0 ≤ α ∧
      realKL (mismatchedTilt hp.apply_ne_zero hq.apply_ne_zero α) p = δ ∧
      Tendsto (fun m : ℕ ↦
        (1 / (m : ℝ)) * realKL
          (bestOfNPMF (one_le_bestOfNSampleCount δ m) (pmfPi m p) (seqReward q m))
          (pmfPi m (mismatchedTilt hp.apply_ne_zero hq.apply_ne_zero α))) atTop (𝓝 0) := by
  obtain ⟨α, ⟨hα0, hα_eq⟩, hα_uniq⟩ :=
    existsUnique_tiltParameter hp.apply_ne_zero hq.apply_ne_zero kmax hkmax hδ0 hδmax
  refine ⟨α, ⟨hα0, hα_eq, ?_⟩, fun β ⟨hβ0, hβ_eq, _⟩ ↦ hα_uniq β ⟨hβ0, hβ_eq⟩⟩
  have hkl := tendsto_bestOfNPMF_klDiv_of_tilt hp hq hα0
  dsimp only at hkl
  rwa [hα_eq] at hkl

end AsymptoticEquivalence

/-! ### 7. Open Conjecture: Large Deviation Principle for Best-of-$N$ (`main.tex:1039`) -/

section OpenLDPConjecture

/-- Contraction-principle rate function $J_\delta(t) = \inf_{\nu : H(\nu \Vert q) = t}
D_{\mathrm{KL}}(\nu \Vert \phi_\delta) \in [0, \infty]$ of the normalized log-likelihood
$-\frac{1}{m} \log q^{\otimes m}(Y^m)$ under the optimal aligned model $\phi_\delta^{\otimes m}$
(Theorem 1, `main.tex:603-615`). -/
noncomputable def alignedRewardRateFunction {K : ℕ} (ϕ q : PMF (Fin K)) (t : ℝ) : ℝ≥0∞ :=
  ⨅ (ν : PMF (Fin K)) (_ : realCrossEntropy ν q = t), ENNReal.ofReal (realKL ν ϕ)

/-- Definitional unfolding of `alignedRewardRateFunction`. -/
lemma alignedRewardRateFunction_def {K : ℕ} (ϕ q : PMF (Fin K)) (t : ℝ) :
    alignedRewardRateFunction ϕ q t =
      ⨅ (ν : PMF (Fin K)) (_ : realCrossEntropy ν q = t), ENNReal.ofReal (realKL ν ϕ) := by
  unfold alignedRewardRateFunction; rfl

/-- Variational equality `alignedRewardRateFunction (T(q, p, α)) q = alignedRewardRate hp hq α`
connecting the contraction rate function to Theorem 1's rate function `alignedRewardRate`. -/
theorem alignedRewardRateFunction_eq_alignedRewardRate {K : ℕ} [NeZero K] {ζ : ℝ}
    {p q : PMF (Fin K)} (hp : InSimplexInterior ζ p) (hq : InSimplexInterior ζ q) (α : ℝ) :
    alignedRewardRateFunction (mismatchedTilt hp.apply_ne_zero hq.apply_ne_zero α) q =
      alignedRewardRate hp hq α := by
  ext t
  set ϕδ := mismatchedTilt hp.apply_ne_zero hq.apply_ne_zero α
  have hϕδ : ∀ k : Fin K, ϕδ k ≠ 0 :=
    mismatchedTilt_apply_ne_zero hp.apply_ne_zero hq.apply_ne_zero α
  rw [alignedRewardRate_eq_mismatchedInfoRateOfFullSupport hp hq α,
    mismatchedInfoRateOfFullSupport_eq_contractedRate hϕδ hq,
    TauCeti.Probability.contractedRate_apply, alignedRewardRateFunction_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun ν (hν : crossEntropyOfProbMeasure q ν = t) ↦ ?_
    rw [sanovRate_pmf_eq_ofReal_realKL hϕδ ν]
    exact iInf_le_of_le (probMeasureToPMF ν)
      (iInf_le (fun _ : realCrossEntropy (probMeasureToPMF ν) q = t ↦
        ENNReal.ofReal (realKL (probMeasureToPMF ν) ϕδ))
        ((crossEntropy_probMeasureToPMF q ν).trans hν))
  · refine le_iInf₂ fun μ (hμ : realCrossEntropy μ q = t) ↦ ?_
    rw [← sanovRate_pmf_pmf hϕδ μ]
    exact biInf_le (fun ν : ProbabilityMeasure (Fin K) ↦
      TauCeti.Probability.sanovRate ϕδ.toMeasure.toProbabilityMeasure ν)
      ((crossEntropyOfProbMeasure_pmf μ q).trans hμ)

/-- Open Conjecture (`main.tex:1039`): under Assumptions 1–2, for
$0 \le \delta < -\log p(k_{\max})$ and $N(m) = \max(1, \lfloor e^{m \delta} \rfloor)$, the
normalized log-likelihood sequence $\{-\frac{1}{m} \log q^{\otimes m}(Y^m)\}$ under the
best-of-$N(m)$ distribution $\pi_{N(m)}^m$ satisfies a Large Deviation Principle with the same
rate function $J_\delta$ as the optimal KL-constrained aligned model $\phi_\delta^{\otimes m}$
in Theorem 1 (`thm:LDP-reward`). -/
def BestOfNLDPConjecture : Prop :=
  ∀ (K : ℕ) [NeZero K] (ζ : ℝ) (p q : PMF (Fin K))
    (hp : InSimplexInterior ζ p) (hq : InSimplexInterior ζ q)
    (kmax : Fin K) (_ : ∀ k : Fin K, k ≠ kmax → (q k).toReal < (q kmax).toReal)
    (δ : ℝ) (_ : 0 ≤ δ) (_ : δ < -Real.log (p kmax).toReal),
    ∃! α : ℝ, 0 ≤ α ∧
      realKL (mismatchedTilt hp.apply_ne_zero hq.apply_ne_zero α) p = δ ∧
      let μ_n : ℕ → Measure ℝ := fun n ↦
        (bestOfNPMF (one_le_bestOfNSampleCount δ (n + 1)) (pmfPi (n + 1) p)
          (seqReward q (n + 1))).toMeasure.map
            (fun y : Fin (n + 1) → Fin K ↦
              -Real.log (pmfPi (n + 1) q y).toReal / ((n + 1 : ℕ) : ℝ))
      TauCeti.Probability.HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) μ_n
        (alignedRewardRate hp hq α)

/-- Unfolding characterization of `BestOfNLDPConjecture`. -/
lemma bestOfNLDPConjecture_iff :
    BestOfNLDPConjecture ↔
      ∀ (K : ℕ) [NeZero K] (ζ : ℝ) (p q : PMF (Fin K))
        (hp : InSimplexInterior ζ p) (hq : InSimplexInterior ζ q)
        (kmax : Fin K) (_ : ∀ k : Fin K, k ≠ kmax → (q k).toReal < (q kmax).toReal)
        (δ : ℝ) (_ : 0 ≤ δ) (_ : δ < -Real.log (p kmax).toReal),
        ∃! α : ℝ, 0 ≤ α ∧
          realKL (mismatchedTilt hp.apply_ne_zero hq.apply_ne_zero α) p = δ ∧
          let μ_n : ℕ → Measure ℝ := fun n ↦
            (bestOfNPMF (one_le_bestOfNSampleCount δ (n + 1)) (pmfPi (n + 1) p)
              (seqReward q (n + 1))).toMeasure.map
                (fun y : Fin (n + 1) → Fin K ↦
                  -Real.log (pmfPi (n + 1) q y).toReal / ((n + 1 : ℕ) : ℝ))
          TauCeti.Probability.HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) μ_n
            (alignedRewardRate hp hq α) := by
  unfold BestOfNLDPConjecture; rfl

end OpenLDPConjecture

end Papers.arxiv_2404_01730
