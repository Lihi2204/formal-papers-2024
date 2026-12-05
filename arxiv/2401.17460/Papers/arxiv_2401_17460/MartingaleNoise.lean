module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elissa Mhanna, Mohamad Assaad, "Rendering
   Wireless Environments Useful for Gradient Estimators: A Zero-Order Stochastic Federated
   Learning Method", arXiv:2401.17460 (v3), https://arxiv.org/abs/2401.17460. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Papers.arxiv_2401_17460.Algorithm
import TauCeti.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Martingale Difference Noise Analysis and Doob Maximal Tail Bounds

This module formalizes Section III-A and Appendix C.1 of `arXiv:2401.17460v3`, showing that the
gradient estimation noise
$e_k = g_k - \mathbb{E}[g_k \mid \mathcal{F}_k]$ forms an $L^2$-bounded martingale difference
sequence and applying Doob's $L^2$ maximal inequality to prove that the weighted noise tail
suprema $\sup_{K' \ge K} \|\sum_{k=K}^{K'} \alpha_k e_k\|$ vanish in probability and almost surely.

## Main definitions

* `Papers.arxiv_2401_17460.tailNoiseIncrement`: shifted martingale-difference increments
  `if K ≤ m then α m • e m ω else 0` starting at index `K`.

## Main results

* `Papers.arxiv_2401_17460.stochasticError_isMartingaleDifference`: $e_k$ is a martingale
  difference sequence with respect to `(ℱ, P)`.
* `Papers.arxiv_2401_17460.stochasticError_integral_norm_sq_le`:
  $\mathbb{E}[\|e_k\|^2] \le \mathbb{E}[\|g_k\|^2] \le c_2$.
* `Papers.arxiv_2401_17460.doob_weightedError_tail_prob_le`: Doob's $L^2$ maximal tail bound
  $\mathbb{P}(\sup_{K' \ge K} \|\sum_{k=K}^{K'} \alpha_k e_k\| \ge \nu) \le
  \frac{c_2}{\nu^2} \sum_{k=K}^\infty \alpha_k^2$ (eq. `(12)` `\label{doobm}`).
* `Papers.arxiv_2401_17460.martingale_tail_prob_tendsto_zero`,
  `Papers.arxiv_2401_17460.weightedError_cauchy_and_bdd_ae`: convergence of tail probabilities to
  zero (Lemma 5 `\label{martingale}`) and almost-sure uniform boundedness of the weighted noise
  partial sums $\sum_{k=0}^K \alpha_k e_k$.

## Source correspondence

Formalizes Section III-A and Appendix C.1 (`\label{martingale_proof}`,
eqs. `(11)`–`(12)`) of `1PZOFL.tex` (`arXiv:2401.17460v3`).

## Formalization notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal InnerProductSpace

namespace Papers.arxiv_2401_17460

section MartingaleNoise

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Shifted weighted stochastic-error increment `if K ≤ m then α m • e m ω else 0` starting at
index `K`. -/
noncomputable def tailNoiseIncrement (α : ℕ → ℝ)
    (e : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (K m : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  if K ≤ m then α m • e m ω else 0

/-- Unfolding lemma for `tailNoiseIncrement`. -/
theorem tailNoiseIncrement_def (α : ℕ → ℝ)
    (e : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (K m : ℕ) (ω : Ω) :
    tailNoiseIncrement α e K m ω = if K ≤ m then α m • e m ω else 0 := rfl


/-- The stochastic estimation error $e_k = g_k - \mathbb{E}[g_k \mid \mathcal{F}_k]$ is a
martingale-difference sequence with respect to `(ℱ, P)`. -/
theorem stochasticError_isMartingaleDifference {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k))
    (hg_int : ∀ k, Integrable (g k) P) :
    IsMartingaleDifference (stochasticError P ℱ g) ℱ P := by
  rw [isMartingaleDifference_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro k
    have hce : StronglyMeasurable[ℱ (k + 1)] (P[g k | ℱ k]) :=
      stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ k))
    exact (hg_meas k).sub hce
  · intro k
    exact (hg_int k).sub integrable_condExp
  · intro k
    have hsub : P[stochasticError P ℱ g k | ℱ k] =ᵐ[P]
        P[g k | ℱ k] - P[P[g k | ℱ k] | ℱ k] :=
      condExp_sub (hg_int k) integrable_condExp (ℱ k)
    refine hsub.trans ?_
    filter_upwards [condExp_condExp_of_le (le_refl (ℱ k)) (ℱ.le k) (f := g k)] with ω hω
    simp [hω]

/-- Square-integrability of $e_k = g_k - \mathbb{E}[g_k \mid \mathcal{F}_k]$. -/
theorem stochasticError_memLp_two {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hg_L2 : ∀ k, MemLp (g k) 2 P) (k : ℕ) :
    MemLp (stochasticError P ℱ g k) 2 P :=
  (hg_L2 k).sub ((hg_L2 k).condExp (by norm_num))

/-- Orthogonality of $e_k$ and $\mathbb{E}[g_k \mid \mathcal{F}_k]$ yields
$\mathbb{E}[\|e_k\|^2] \le \mathbb{E}[\|g_k\|^2] \le c_2$. -/
theorem stochasticError_integral_norm_sq_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {c₂ : ℝ}
    (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k))
    (hg_L2 : ∀ k, MemLp (g k) 2 P)
    (hg_bound : ∀ k, ∫ ω, ‖g k ω‖ ^ 2 ∂P ≤ c₂) (k : ℕ) :
    ∫ ω, ‖stochasticError P ℱ g k ω‖ ^ 2 ∂P ≤ c₂ := by
  have he_md : IsMartingaleDifference (stochasticError P ℱ g) ℱ P :=
    stochasticError_isMartingaleDifference hg_meas fun j ↦ (hg_L2 j).integrable one_le_two
  have he_L2 : MemLp (stochasticError P ℱ g k) 2 P := stochasticError_memLp_two hg_L2 k
  have hce_L2 : MemLp (P[g k | ℱ k]) 2 P := (hg_L2 k).condExp (by norm_num)
  have horth : ∫ ω, ⟪(P[g k | ℱ k]) ω, stochasticError P ℱ g k ω⟫_ℝ ∂P = 0 :=
    he_md.integral_inner_left_eq_zero stronglyMeasurable_condExp hce_L2 he_L2
  have hpyth : ∀ ω, ‖g k ω‖ ^ 2 =
      ‖stochasticError P ℱ g k ω‖ ^ 2 + ‖(P[g k | ℱ k]) ω‖ ^ 2 +
        2 * ⟪(P[g k | ℱ k]) ω, stochasticError P ℱ g k ω⟫_ℝ := by
    intro ω
    have hdecomp : g k ω = (P[g k | ℱ k]) ω + stochasticError P ℱ g k ω := by
      simp [stochasticError_apply]
    rw [hdecomp, norm_add_sq_real]
    ring
  have hint1 : Integrable (fun ω ↦ ‖stochasticError P ℱ g k ω‖ ^ 2) P := he_L2.norm.integrable_sq
  have hint2 : Integrable (fun ω ↦ ‖(P[g k | ℱ k]) ω‖ ^ 2) P := hce_L2.norm.integrable_sq
  have hint3 : Integrable (fun ω ↦ 2 * ⟪(P[g k | ℱ k]) ω, stochasticError P ℱ g k ω⟫_ℝ) P :=
    (he_md.integrable_inner_left hce_L2 he_L2).const_mul 2
  have heq : ∫ ω, ‖g k ω‖ ^ 2 ∂P =
      ∫ ω, ‖stochasticError P ℱ g k ω‖ ^ 2 ∂P + ∫ ω, ‖(P[g k | ℱ k]) ω‖ ^ 2 ∂P := by
    simp_rw [hpyth]
    have h12 : Integrable (fun ω ↦
        ‖stochasticError P ℱ g k ω‖ ^ 2 + ‖(P[g k | ℱ k]) ω‖ ^ 2) P := hint1.add hint2
    rw [integral_add h12 hint3, integral_add hint1 hint2, integral_const_mul,
      horth, mul_zero, add_zero]
  have hnonneg : 0 ≤ ∫ ω, ‖(P[g k | ℱ k]) ω‖ ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  linarith [hg_bound k]

private lemma tailNoiseIncrement_isMartingaleDifference {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {α : ℕ → ℝ} {e : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (he : IsMartingaleDifference e ℱ P) (K : ℕ) :
    IsMartingaleDifference (tailNoiseIncrement α e K) ℱ P := by
  rw [isMartingaleDifference_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro m
    by_cases hKm : K ≤ m
    · have heq : tailNoiseIncrement α e K m = α m • e m := by
        ext ω; simp [tailNoiseIncrement_def, hKm]
      rw [heq]
      exact (he.stronglyMeasurable_succ m).const_smul (α m)
    · have heq : tailNoiseIncrement α e K m = 0 := by
        ext ω; simp [tailNoiseIncrement_def, hKm]
      rw [heq]
      exact stronglyMeasurable_zero
  · intro m
    by_cases hKm : K ≤ m
    · have heq : tailNoiseIncrement α e K m = α m • e m := by
        ext ω; simp [tailNoiseIncrement_def, hKm]
      rw [heq]
      exact (he.integrable m).smul (α m)
    · have heq : tailNoiseIncrement α e K m = 0 := by
        ext ω; simp [tailNoiseIncrement_def, hKm]
      rw [heq]
      exact integrable_zero _ _ _
  · intro m
    by_cases hKm : K ≤ m
    · have heq : tailNoiseIncrement α e K m = α m • e m := by
        ext ω; simp [tailNoiseIncrement_def, hKm]
      rw [heq]
      exact (condExp_smul (α m) (e m) (ℱ m)).trans
        ((he.condExp_ae_eq_zero m).mono fun ω hω ↦ by simp [hω])
    · have heq : tailNoiseIncrement α e K m = (0 : Ω → EuclideanSpace ℝ (Fin d)) := by
        ext ω; simp [tailNoiseIncrement_def, hKm]
      rw [heq, condExp_zero]

private lemma martingaleSum_tailNoiseIncrement_eq_sum_Icc (α : ℕ → ℝ)
    (e : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (K K' : ℕ) (ω : Ω) :
    martingaleSum (tailNoiseIncrement α e K) (K' + 1) ω =
      ∑ k ∈ Finset.Icc K K', α k • e k ω := by
  rw [martingaleSum_def]
  simp_rw [tailNoiseIncrement_def]
  rw [← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  omega

/-- Finite-horizon Doob $L^2$ maximal tail inequality for the weighted martingale-difference noise:
for any $K, M \in \mathbb{N}$ and $\nu > 0$,
$\mathbb{P}\big(\sup_{K \le K' \le M} \|\sum_{k=K}^{K'} \alpha_k e_k\| \ge \nu\big)
\le \frac{c_2}{\nu^2} \sum_{j=0}^\infty \alpha_{K+j}^2$. -/
theorem doob_weightedError_finiteHorizon_prob_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {α : ℕ → ℝ} {e : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {c₂ ν : ℝ}
    (hc₂ : 0 ≤ c₂) (hν : 0 < ν)
    (he : IsMartingaleDifference e ℱ P)
    (he_L2 : ∀ k, MemLp (e k) 2 P)
    (he_bound : ∀ k, ∫ ω, ‖e k ω‖ ^ 2 ∂P ≤ c₂)
    (hα_sq : Summable (fun k ↦ α k ^ 2)) (K M : ℕ) :
    P.real {ω | ∃ K' : ℕ, K ≤ K' ∧ K' ≤ M ∧ ν ≤ ‖∑ k ∈ Finset.Icc K K', α k • e k ω‖} ≤
      (c₂ / ν ^ 2) * ∑' j : ℕ, α (K + j) ^ 2 := by
  have hd_md : IsMartingaleDifference (tailNoiseIncrement α e K) ℱ P :=
    tailNoiseIncrement_isMartingaleDifference he K
  have hd_L2 : ∀ m, MemLp (tailNoiseIncrement α e K m) 2 P := by
    intro m
    by_cases hKm : K ≤ m
    · have heq : tailNoiseIncrement α e K m = α m • e m := by
        ext ω; simp [tailNoiseIncrement_def, hKm]
      rw [heq]
      exact (he_L2 m).const_smul (α m)
    · have heq : tailNoiseIncrement α e K m = (0 : Ω → EuclideanSpace ℝ (Fin d)) := by
        ext ω; simp [tailNoiseIncrement_def, hKm]
      rw [heq]
      exact MemLp.zero
  have hM_mart : Martingale (martingaleSum (tailNoiseIncrement α e K)) ℱ P :=
    hd_md.martingale_martingaleSum
  have hM_L2 : ∀ n, MemLp (martingaleSum (tailNoiseIncrement α e K) n) 2 P := by
    intro n
    induction n with
    | zero =>
      have heq : martingaleSum (tailNoiseIncrement α e K) 0 =
          (0 : Ω → EuclideanSpace ℝ (Fin d)) := by
        ext ω; simp [martingaleSum_zero]
      rw [heq]; exact MemLp.zero
    | succ n ih =>
      have heq : martingaleSum (tailNoiseIncrement α e K) (n + 1) =
          martingaleSum (tailNoiseIncrement α e K) n + tailNoiseIncrement α e K n := by
        ext ω; simp [martingaleSum_succ]
      rw [heq]; exact ih.add (hd_L2 n)
  have hM_sq_sub :
      Submartingale (fun n ω ↦ ‖martingaleSum (tailNoiseIncrement α e K) n ω‖ ^ (2 : ℝ)) ℱ P :=
    hM_mart.norm_rpow (by norm_num) fun n ↦ by
      have h := (hM_L2 n).norm.integrable_sq
      simpa only [Real.rpow_two] using h
  let ε : ℝ≥0 := ⟨ν ^ 2, sq_nonneg ν⟩
  let E_fin : Set Ω :=
    {ω | ∃ K' : ℕ, K ≤ K' ∧ K' ≤ M ∧ ν ≤ ‖∑ k ∈ Finset.Icc K K', α k • e k ω‖}
  let E_sup : Set Ω :=
    {ω | (ε : ℝ) ≤ (Finset.range ((M + 1) + 1)).sup' Finset.nonempty_range_add_one
      fun n ↦ ‖martingaleSum (tailNoiseIncrement α e K) n ω‖ ^ (2 : ℝ)}
  have hdoob_enn : (ε : ℝ≥0∞) * P E_sup ≤
      ENNReal.ofReal (∫ ω, ‖martingaleSum (tailNoiseIncrement α e K) (M + 1) ω‖ ^ 2 ∂P) := by
    have hmax := maximal_ineq hM_sq_sub (fun _ _ ↦ by positivity) (ε := ε) (M + 1)
    have hset_le :
        ∫ ω in E_sup, ‖martingaleSum (tailNoiseIncrement α e K) (M + 1) ω‖ ^ (2 : ℝ) ∂P ≤
          ∫ ω, ‖martingaleSum (tailNoiseIncrement α e K) (M + 1) ω‖ ^ 2 ∂P := by
      have heq : (fun ω ↦ ‖martingaleSum (tailNoiseIncrement α e K) (M + 1) ω‖ ^ (2 : ℝ)) =
          fun ω ↦ ‖martingaleSum (tailNoiseIncrement α e K) (M + 1) ω‖ ^ (2 : ℕ) := by
        ext ω; exact Real.rpow_two _
      have hle := setIntegral_le_integral (s := E_sup) (hM_sq_sub.integrable (M + 1))
        (ae_of_all P fun _ ↦ by positivity)
      simpa [heq] using hle
    exact hmax.trans (ENNReal.ofReal_le_ofReal hset_le)
  have hdoob : ν ^ 2 * P.real E_sup ≤
      ∫ ω, ‖martingaleSum (tailNoiseIncrement α e K) (M + 1) ω‖ ^ 2 ∂P := by
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdoob_enn
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at htoReal
    exact htoReal
  have horth_sum :
      ∫ ω, ‖martingaleSum (tailNoiseIncrement α e K) (M + 1) ω‖ ^ 2 ∂P ≤
        c₂ * ∑' j : ℕ, α (K + j) ^ 2 := by
    rw [hd_md.integral_norm_martingaleSum_sq_eq hd_L2 (M + 1)]
    have hterm : ∀ m : ℕ,
        ∫ ω, ‖tailNoiseIncrement α e K m ω‖ ^ 2 ∂P ≤
          if K ≤ m then c₂ * α m ^ 2 else 0 := by
      intro m
      by_cases hKm : K ≤ m
      · simp only [tailNoiseIncrement_def, hKm, ↓reduceIte, norm_smul, Real.norm_eq_abs,
          mul_pow, sq_abs, integral_const_mul]
        rw [mul_comm c₂]
        exact mul_le_mul_of_nonneg_left (he_bound m) (sq_nonneg _)
      · simp [tailNoiseIncrement_def, hKm]
    calc
      ∑ m ∈ Finset.range (M + 1), ∫ ω, ‖tailNoiseIncrement α e K m ω‖ ^ 2 ∂P
        ≤ ∑ m ∈ Finset.range (M + 1), (if K ≤ m then c₂ * α m ^ 2 else 0) :=
          Finset.sum_le_sum fun m _ ↦ hterm m
      _ ≤ ∑ j ∈ Finset.range (M + 1), c₂ * α (K + j) ^ 2 := by
          rw [← Finset.sum_filter,
            ← Finset.sum_image (f := fun m ↦ c₂ * α m ^ 2) (g := fun j ↦ K + j)
              (fun a _ b _ hab ↦ Nat.add_left_cancel hab)]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun m _ _ ↦
            mul_nonneg hc₂ (sq_nonneg _)
          intro m hm
          simp only [Finset.mem_filter, Finset.mem_range] at hm
          rcases Nat.exists_eq_add_of_le hm.2 with ⟨j, rfl⟩
          simp only [Finset.mem_image, Finset.mem_range]
          exact ⟨j, by omega, rfl⟩
      _ = c₂ * ∑ j ∈ Finset.range (M + 1), α (K + j) ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ c₂ * ∑' j : ℕ, α (K + j) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ hc₂
          have hsumm_shift : Summable (fun j : ℕ ↦ α (K + j) ^ 2) := by
            simpa [Nat.add_comm] using (summable_nat_add_iff K).mpr hα_sq
          exact hsumm_shift.sum_le_tsum (Finset.range (M + 1)) fun j _ ↦ sq_nonneg _
  have hsub : E_fin ⊆ E_sup := by
    intro ω ⟨K', _, hK'M, hν_le⟩
    simp only [E_sup, Set.mem_ofPred_eq]
    have hsq_le : (ε : ℝ) ≤ ‖martingaleSum (tailNoiseIncrement α e K) (K' + 1) ω‖ ^ (2 : ℝ) := by
      have heq : ‖martingaleSum (tailNoiseIncrement α e K) (K' + 1) ω‖ =
          ‖∑ k ∈ Finset.Icc K K', α k • e k ω‖ := by
        rw [martingaleSum_tailNoiseIncrement_eq_sum_Icc]
      rw [Real.rpow_two, heq]
      exact pow_le_pow_left₀ hν.le hν_le 2
    exact hsq_le.trans (Finset.le_sup'
      (fun n ↦ ‖martingaleSum (tailNoiseIncrement α e K) n ω‖ ^ (2 : ℝ))
      (Finset.mem_range.mpr (by omega)))
  have hreal_sup : P.real E_sup ≤
      (∫ ω, ‖martingaleSum (tailNoiseIncrement α e K) (M + 1) ω‖ ^ 2 ∂P) / ν ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hν)).mpr (by linarith)
  calc
    P.real E_fin ≤ P.real E_sup := measureReal_mono hsub
    _ ≤ (∫ ω, ‖martingaleSum (tailNoiseIncrement α e K) (M + 1) ω‖ ^ 2 ∂P) / ν ^ 2 := hreal_sup
    _ ≤ (c₂ * ∑' j : ℕ, α (K + j) ^ 2) / ν ^ 2 :=
        div_le_div_of_nonneg_right horth_sum (sq_nonneg ν)
    _ = (c₂ / ν ^ 2) * ∑' j : ℕ, α (K + j) ^ 2 := by ring

/-- **Doob $L^2$ Maximal Tail Bound (eq. `(12)` `\label{doobm}`)**: for any $K \in \mathbb{N}$ and
$\nu > 0$,
$\mathbb{P}\big(\exists K' \ge K,\ \|\sum_{k=K}^{K'} \alpha_k e_k\| \ge \nu\big)
\le \frac{c_2}{\nu^2} \sum_{j=0}^\infty \alpha_{K+j}^2$. -/
theorem doob_weightedError_tail_prob_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {α : ℕ → ℝ} {e : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {c₂ ν : ℝ}
    (hc₂ : 0 ≤ c₂) (hν : 0 < ν)
    (he : IsMartingaleDifference e ℱ P)
    (he_L2 : ∀ k, MemLp (e k) 2 P)
    (he_bound : ∀ k, ∫ ω, ‖e k ω‖ ^ 2 ∂P ≤ c₂)
    (hα_sq : Summable (fun k ↦ α k ^ 2)) (K : ℕ) :
    P.real {ω | ∃ K' : ℕ, K ≤ K' ∧ ν ≤ ‖∑ k ∈ Finset.Icc K K', α k • e k ω‖} ≤
      (c₂ / ν ^ 2) * ∑' j : ℕ, α (K + j) ^ 2 := by
  let E : ℕ → Set Ω :=
    fun M ↦ {ω | ∃ K' : ℕ, K ≤ K' ∧ K' ≤ M ∧ ν ≤ ‖∑ k ∈ Finset.Icc K K', α k • e k ω‖}
  have hmono : Monotone E := by
    intro M₁ M₂ hM ω ⟨K', hKK', hK'M, hle⟩
    exact ⟨K', hKK', hK'M.trans hM, hle⟩
  have hunion : (⋃ M : ℕ, E M) =
      {ω | ∃ K' : ℕ, K ≤ K' ∧ ν ≤ ‖∑ k ∈ Finset.Icc K K', α k • e k ω‖} := by
    ext ω
    simp only [mem_iUnion, Set.mem_ofPred_eq, E]
    exact ⟨fun ⟨M, K', hKK', _, hle⟩ ↦ ⟨K', hKK', hle⟩,
      fun ⟨K', hKK', hle⟩ ↦ ⟨K', K', hKK', le_rfl, hle⟩⟩
  rw [← hunion]
  have htend_meas : Tendsto (fun M ↦ P (E M)) atTop (nhds (P (⋃ M : ℕ, E M))) :=
    tendsto_measure_iUnion_atTop hmono
  have htend : Tendsto (fun M ↦ P.real (E M)) atTop (nhds (P.real (⋃ M : ℕ, E M))) :=
    (ENNReal.tendsto_toReal (measure_ne_top P _)).comp htend_meas
  exact le_of_tendsto' htend fun M ↦
    doob_weightedError_finiteHorizon_prob_le hc₂ hν he he_L2 he_bound hα_sq K M

/-- **Lemma 5**: For every $\nu > 0$, the probability that the weighted
stochastic gradient noise tail exceeds $\nu$ vanishes as $K \to \infty$:
$\lim_{K \to \infty} \mathbb{P}(\exists K' \ge K, \|\sum_{k=K}^{K'} \alpha_k e_k\| \ge \nu) = 0$. -/
theorem martingale_tail_prob_tendsto_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {α : ℕ → ℝ} {e : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {c₂ ν : ℝ}
    (hc₂ : 0 ≤ c₂) (hν : 0 < ν)
    (he : IsMartingaleDifference e ℱ P)
    (he_L2 : ∀ k, MemLp (e k) 2 P)
    (he_bound : ∀ k, ∫ ω, ‖e k ω‖ ^ 2 ∂P ≤ c₂)
    (hα_sq : Summable (fun k ↦ α k ^ 2)) :
    Tendsto
      (fun K : ℕ ↦
        P.real {ω | ∃ K' : ℕ, K ≤ K' ∧ ν ≤ ‖∑ k ∈ Finset.Icc K K', α k • e k ω‖})
      atTop (nhds 0) := by
  let fNN : ℕ → ℝ≥0 := fun k ↦ ⟨α k ^ 2, sq_nonneg _⟩
  have htail_nn : Tendsto (fun K : ℕ ↦ ∑' j : ℕ, fNN (j + K)) atTop (nhds 0) :=
    NNReal.tendsto_sum_nat_add fNN
  have htail : Tendsto (fun K : ℕ ↦ ∑' j : ℕ, α (K + j) ^ 2) atTop (nhds 0) := by
    have h := NNReal.tendsto_coe.mpr htail_nn
    refine h.congr fun K ↦ ?_
    have hshift : (∑' j : ℕ, fNN (j + K)) = ∑' j : ℕ, fNN (K + j) := by
      simp_rw [Nat.add_comm]
    rw [hshift, NNReal.coe_tsum]
    rfl
  have hupper : Tendsto (fun K : ℕ ↦ (c₂ / ν ^ 2) * ∑' j : ℕ, α (K + j) ^ 2)
      atTop (nhds 0) := by
    simpa using htail.const_mul (c₂ / ν ^ 2)
  exact squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun K ↦ doob_weightedError_tail_prob_le hc₂ hν he he_L2 he_bound hα_sq K) hupper

/-- Almost-sure Cauchy and uniform partial-sum boundedness of the weighted stochastic gradient
noise series $\sum_{k=0}^\infty \alpha_k e_k$: almost surely, the tail increments vanish
($\forall \nu > 0, \exists K, \forall K' \ge K, \|\sum_{k=K}^{K'} \alpha_k e_k\| < \nu$) and the
partial sums $\sum_{k=0}^K \alpha_k e_k$ are uniformly bounded in norm. -/
theorem weightedError_cauchy_and_bdd_ae {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {α : ℕ → ℝ} {e : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {c₂ : ℝ}
    (hc₂ : 0 ≤ c₂)
    (he : IsMartingaleDifference e ℱ P)
    (he_L2 : ∀ k, MemLp (e k) 2 P)
    (he_bound : ∀ k, ∫ ω, ‖e k ω‖ ^ 2 ∂P ≤ c₂)
    (hα_sq : Summable (fun k ↦ α k ^ 2)) :
    ∀ᵐ ω ∂P,
      (∀ ν : ℝ, 0 < ν → ∃ K : ℕ, ∀ K' : ℕ, K ≤ K' → ‖∑ k ∈ Finset.Icc K K', α k • e k ω‖ < ν) ∧
      (∃ B : ℝ, ∀ K : ℕ, ‖∑ k ∈ Finset.range (K + 1), α k • e k ω‖ ≤ B) := by
  have hrat : ∀ m : ℕ,
      P {ω | ∀ K : ℕ, ∃ K' : ℕ, K ≤ K' ∧ ((m : ℝ) + 1)⁻¹ ≤ ‖∑ k ∈ Finset.Icc K K', α k • e k ω‖} =
        0 := by
    intro m
    have hm_pos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
    let B : ℕ → Set Ω :=
      fun K ↦ {ω | ∃ K' : ℕ, K ≤ K' ∧ ((m : ℝ) + 1)⁻¹ ≤ ‖∑ k ∈ Finset.Icc K K', α k • e k ω‖}
    have hsub : ∀ K : ℕ,
        {ω | ∀ K₀ : ℕ, ∃ K' : ℕ, K₀ ≤ K' ∧
          ((m : ℝ) + 1)⁻¹ ≤ ‖∑ k ∈ Finset.Icc K₀ K', α k • e k ω‖} ⊆ B K :=
      fun K ω hω ↦ hω K
    have htend := martingale_tail_prob_tendsto_zero hc₂ hm_pos he he_L2 he_bound hα_sq
    have hzero_real :
        P.real {ω | ∀ K : ℕ, ∃ K' : ℕ, K ≤ K' ∧
          ((m : ℝ) + 1)⁻¹ ≤ ‖∑ k ∈ Finset.Icc K K', α k • e k ω‖} = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      exact ge_of_tendsto' htend fun K ↦ measureReal_mono (hsub K)
    rwa [measureReal_eq_zero_iff] at hzero_real
  have hae_rat : ∀ᵐ ω ∂P, ∀ m : ℕ, ∃ K : ℕ, ∀ K' : ℕ, K ≤ K' →
      ‖∑ k ∈ Finset.Icc K K', α k • e k ω‖ < ((m : ℝ) + 1)⁻¹ := by
    rw [ae_all_iff]
    intro m
    have hcompl :
        {ω | ¬ ∃ K : ℕ, ∀ K' : ℕ, K ≤ K' →
          ‖∑ k ∈ Finset.Icc K K', α k • e k ω‖ < ((m : ℝ) + 1)⁻¹} =
        {ω | ∀ K : ℕ, ∃ K' : ℕ, K ≤ K' ∧
          ((m : ℝ) + 1)⁻¹ ≤ ‖∑ k ∈ Finset.Icc K K', α k • e k ω‖} := by
      ext ω
      simp only [Set.mem_ofPred_eq, not_exists, not_forall, not_lt, exists_prop]
    rw [ae_iff, hcompl, hrat m]
  filter_upwards [hae_rat] with ω hω
  have hcauchy : ∀ ν : ℝ, 0 < ν →
      ∃ K : ℕ, ∀ K' : ℕ, K ≤ K' → ‖∑ k ∈ Finset.Icc K K', α k • e k ω‖ < ν := by
    intro ν hν
    obtain ⟨m, hm⟩ := exists_nat_gt ν⁻¹
    obtain ⟨K, hK⟩ := hω m
    have hinv : ((m : ℝ) + 1)⁻¹ < ν := by
      rw [inv_lt_comm₀ (by positivity) hν]
      linarith
    exact ⟨K, fun K' hKK' ↦ (hK K' hKK').trans hinv⟩
  refine ⟨hcauchy, ?_⟩
  obtain ⟨K₀, hK₀⟩ := hcauchy 1 zero_lt_one
  let prefixMax : ℝ :=
    (Finset.range (K₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K₀)⟩
      fun j ↦ ‖∑ k ∈ Finset.range (j + 1), α k • e k ω‖
  refine ⟨max prefixMax (‖∑ k ∈ Finset.range (K₀ + 1), α k • e k ω‖ + 2), fun K ↦ ?_⟩
  by_cases hK : K ≤ K₀
  · refine le_trans ?_ (le_sup_left : prefixMax ≤ _)
    exact Finset.le_sup' (fun j ↦ ‖∑ k ∈ Finset.range (j + 1), α k • e k ω‖)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hK))
  · push Not at hK
    have hsplit : ∑ k ∈ Finset.range (K + 1), α k • e k ω =
        (∑ k ∈ Finset.range (K₀ + 1), α k • e k ω) +
          ∑ k ∈ Finset.Icc (K₀ + 1) K, α k • e k ω := by
      have hdisj : Disjoint (Finset.range (K₀ + 1)) (Finset.Icc (K₀ + 1) K) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_range, Finset.mem_Icc] at hx1 hx2
        omega
      have hunion : Finset.range (K + 1) =
          Finset.range (K₀ + 1) ∪ Finset.Icc (K₀ + 1) K := by
        ext x
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
        omega
      rw [hunion, Finset.sum_union hdisj]
    have htail_bound : ‖∑ k ∈ Finset.Icc (K₀ + 1) K, α k • e k ω‖ ≤ 2 := by
      have h2 := hK₀ K hK.le
      have hins : Finset.Icc K₀ K = insert K₀ (Finset.Icc (K₀ + 1) K) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : K₀ ∉ Finset.Icc (K₀ + 1) K := by
        simp only [Finset.mem_Icc]; omega
      have hsum_ins : ∑ k ∈ Finset.Icc K₀ K, α k • e k ω =
          α K₀ • e K₀ ω + ∑ k ∈ Finset.Icc (K₀ + 1) K, α k • e k ω := by
        rw [hins, Finset.sum_insert hnotmem]
      have hdiff : ∑ k ∈ Finset.Icc (K₀ + 1) K, α k • e k ω =
          (∑ k ∈ Finset.Icc K₀ K, α k • e k ω) - α K₀ • e K₀ ω := by
        rw [hsum_ins]; abel
      have h0 : α K₀ • e K₀ ω = ∑ k ∈ Finset.Icc K₀ K₀, α k • e k ω := by simp
      rw [hdiff]
      calc
        ‖(∑ k ∈ Finset.Icc K₀ K, α k • e k ω) - α K₀ • e K₀ ω‖
          ≤ ‖∑ k ∈ Finset.Icc K₀ K, α k • e k ω‖ + ‖α K₀ • e K₀ ω‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add h2.le (by rw [h0]; exact (hK₀ K₀ le_rfl).le)
        _ = 2 := by norm_num
    refine le_trans ?_ (le_sup_right : _ ≤ max prefixMax _)
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add_right htail_bound _)

/-- **Doob $L^2$ Maximal Tail Bound with literal supremum (eq. `(12)` `\label{doobm}`)**:
for any $K \in \mathbb{N}$ and $\nu > 0$,
$\mathbb{P}\big(\sup_{K' \ge K} \|\sum_{k=K}^{K'} \alpha_k e_k\| \ge \nu\big) \le
\frac{c_2}{\nu^2} \sum_{j=0}^\infty \alpha_{K+j}^2$. -/
theorem doob_weightedError_iSup_prob_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {α : ℕ → ℝ} {e : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {c₂ ν : ℝ}
    (hc₂ : 0 ≤ c₂) (hν : 0 < ν)
    (he : IsMartingaleDifference e ℱ P)
    (he_L2 : ∀ k, MemLp (e k) 2 P)
    (he_bound : ∀ k, ∫ ω, ‖e k ω‖ ^ 2 ∂P ≤ c₂)
    (hα_sq : Summable (fun k ↦ α k ^ 2)) (K : ℕ) :
    P.real {ω | ENNReal.ofReal ν ≤
        ⨆ (K' : ℕ) (_ : K ≤ K'), ENNReal.ofReal ‖∑ k ∈ Finset.Icc K K', α k • e k ω‖} ≤
      (c₂ / ν ^ 2) * ∑' j : ℕ, α (K + j) ^ 2 := by
  let η : ℕ → ℝ := fun n ↦ ν * (((n : ℝ) + 1) / ((n : ℝ) + 2))
  have hη_pos : ∀ n : ℕ, 0 < η n := fun n ↦ by dsimp only [η]; positivity
  have hη_lt : ∀ n : ℕ, η n < ν := fun n ↦ by
    dsimp only [η]
    have hfrac : ((n : ℝ) + 1) / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    nlinarith
  have hη_tend : Tendsto η atTop (nhds ν) := by
    have hratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)) atTop (nhds 1) := by
      have h1 : ∀ n : ℕ, ((n : ℝ) + 1) / ((n : ℝ) + 2) = 1 - 1 / ((n : ℝ) + 2) := fun n ↦ by
        have hpos : (n : ℝ) + 2 ≠ 0 := by positivity
        field_simp [hpos]; ring
      simp_rw [h1]
      have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.sub hinv
    simpa using hratio.const_mul ν
  have hrhs_tend : Tendsto (fun n : ℕ ↦ (c₂ / (η n) ^ 2) * ∑' j : ℕ, α (K + j) ^ 2)
      atTop (nhds ((c₂ / ν ^ 2) * ∑' j : ℕ, α (K + j) ^ 2)) :=
    ((tendsto_const_nhds.div (hη_tend.pow 2) (sq_pos_of_pos hν).ne').mul_const _)
  refine ge_of_tendsto hrhs_tend (Eventually.of_forall fun n ↦ ?_)
  have hsub :
      {ω | ENNReal.ofReal ν ≤
        ⨆ (K' : ℕ) (_ : K ≤ K'), ENNReal.ofReal ‖∑ k ∈ Finset.Icc K K', α k • e k ω‖} ⊆
      {ω | ∃ K' : ℕ, K ≤ K' ∧ η n ≤ ‖∑ k ∈ Finset.Icc K K', α k • e k ω‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hlt : ENNReal.ofReal (η n) <
        ⨆ (K' : ℕ) (_ : K ≤ K'), ENNReal.ofReal ‖∑ k ∈ Finset.Icc K K', α k • e k ω‖ :=
      lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hν).mpr (hη_lt n)) hω
    rw [lt_iSup_iff] at hlt
    obtain ⟨K', hlt'⟩ := hlt
    rw [lt_iSup_iff] at hlt'
    obtain ⟨hKK', hlt''⟩ := hlt'
    exact ⟨K', hKK', (ENNReal.ofReal_lt_ofReal_iff'.mp hlt'').1.le⟩
  exact (measureReal_mono hsub).trans
    (doob_weightedError_tail_prob_le hc₂ (hη_pos n) he he_L2 he_bound hα_sq K)

/-- Almost-sure convergence of the tail suprema
$\sup_{K' \ge K} \|\sum_{k=K}^{K'} \alpha_k e_k\| \to 0$ as $K \to \infty$. -/
theorem martingale_iSup_tendsto_zero_ae {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {α : ℕ → ℝ} {e : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {c₂ : ℝ}
    (hc₂ : 0 ≤ c₂)
    (he : IsMartingaleDifference e ℱ P)
    (he_L2 : ∀ k, MemLp (e k) 2 P)
    (he_bound : ∀ k, ∫ ω, ‖e k ω‖ ^ 2 ∂P ≤ c₂)
    (hα_sq : Summable (fun k ↦ α k ^ 2)) :
    ∀ᵐ ω ∂P, Tendsto
      (fun K : ℕ ↦ ⨆ (K' : ℕ) (_ : K ≤ K'), ENNReal.ofReal ‖∑ k ∈ Finset.Icc K K', α k • e k ω‖)
      atTop (nhds 0) := by
  filter_upwards [weightedError_cauchy_and_bdd_ae hc₂ he he_L2 he_bound hα_sq] with ω ⟨hcauchy, _⟩
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hε_top
  · exact ⟨0, fun _ _ ↦ le_top⟩
  have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
  obtain ⟨K₀, hK₀⟩ := hcauchy (ε.toReal / 2) (half_pos hε_pos)
  refine ⟨K₀, fun M hMK₀ ↦ ?_⟩
  refine iSup₂_le fun K' hMK' ↦ ?_
  have hnorm_lt : ‖∑ k ∈ Finset.Icc M K', α k • e k ω‖ ≤ ε.toReal := by
    rcases eq_or_lt_of_le hMK₀ with rfl | hlt
    · linarith [hK₀ K' hMK']
    · have hunion : Finset.Icc K₀ K' = Finset.Icc K₀ (M - 1) ∪ Finset.Icc M K' := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc K₀ (M - 1)) (Finset.Icc M K') := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_Icc] at hk1 hk2; omega
      have hsplit : ∑ k ∈ Finset.Icc K₀ K', α k • e k ω =
          (∑ k ∈ Finset.Icc K₀ (M - 1), α k • e k ω) + ∑ k ∈ Finset.Icc M K', α k • e k ω := by
        rw [hunion, Finset.sum_union hdisj]
      have hdiff : ∑ k ∈ Finset.Icc M K', α k • e k ω =
          (∑ k ∈ Finset.Icc K₀ K', α k • e k ω) - ∑ k ∈ Finset.Icc K₀ (M - 1), α k • e k ω := by
        rw [hsplit, add_sub_cancel_left]
      rw [hdiff]
      have h1 := hK₀ K' (hMK₀.trans hMK')
      have h2 := hK₀ (M - 1) (by omega)
      linarith [norm_sub_le (∑ k ∈ Finset.Icc K₀ K', α k • e k ω)
        (∑ k ∈ Finset.Icc K₀ (M - 1), α k • e k ω)]
  calc
    ENNReal.ofReal ‖∑ k ∈ Finset.Icc M K', α k • e k ω‖
      ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal hnorm_lt
    _ = ε := ENNReal.ofReal_toReal hε_top

/-- **Lemma 5 (`\label{martingale}`, literal limit-inside-probability form)**:
For every $\nu > 0$,
$\mathbb{P}\big(\limsup_{K \to \infty} \sup_{K' \ge K}
\|\sum_{k=K}^{K'} \alpha_k e_k\| \ge \nu\big) = 0$. -/
theorem martingale_limsup_prob_eq_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {α : ℕ → ℝ} {e : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {c₂ ν : ℝ}
    (hc₂ : 0 ≤ c₂) (hν : 0 < ν)
    (he : IsMartingaleDifference e ℱ P)
    (he_L2 : ∀ k, MemLp (e k) 2 P)
    (he_bound : ∀ k, ∫ ω, ‖e k ω‖ ^ 2 ∂P ≤ c₂)
    (hα_sq : Summable (fun k ↦ α k ^ 2)) :
    P {ω | ENNReal.ofReal ν ≤ Filter.limsup
      (fun K : ℕ ↦ ⨆ (K' : ℕ) (_ : K ≤ K'), ENNReal.ofReal ‖∑ k ∈ Finset.Icc K K', α k • e k ω‖)
      atTop} = 0 := by
  have hae : ∀ᵐ ω ∂P, ¬ (ENNReal.ofReal ν ≤ Filter.limsup
      (fun K : ℕ ↦ ⨆ (K' : ℕ) (_ : K ≤ K'), ENNReal.ofReal ‖∑ k ∈ Finset.Icc K K', α k • e k ω‖)
      atTop) := by
    filter_upwards [martingale_iSup_tendsto_zero_ae hc₂ he he_L2 he_bound hα_sq] with ω hω
    rw [hω.limsup_eq, not_le]
    exact ENNReal.ofReal_pos.mpr hν
  simpa only [ae_iff, not_not] using hae

end MartingaleNoise

end Papers.arxiv_2401_17460
