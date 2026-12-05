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
public import Papers.arxiv_2403_17247.UpdateCount
public import Papers.arxiv_2403_17247.MarkovProperties
public import Papers.arxiv_2403_17247.MomentBounds
public import Papers.arxiv_2403_17247.BiasBoundSteps
public import Papers.arxiv_2403_17247.BiasBoundKbar

/-!
# Fixed-Quorum Multi-Step Drift and Mixing-Anchor Residual Bounds

Establishes the $1/N$-deflated multi-step iterate drift bounds (`bounds_grouped_fixed_quorum_det`)
and active-quorum mixing-anchor residual bound (`bound_Kbar2Act_fixed_quorum`) when the active
quorum $\mathcal{I}_m = S_m$ is almost surely deterministic at steps $m \le k$.

## Main declarations

* `Papers.«arxiv-2403.17247».fixed_quorum_root_noise_integral_le`: $1/N$-deflated second-moment
  bound on the fixed-quorum stationary-point sum $\sum_{i \in S} \mathbf{g}(\boldsymbol{\theta}^*,
  o_{i, t_i})$.
* `Papers.«arxiv-2403.17247».bounds_grouped_fixed_quorum_det`: weighted multi-step iterate drift
  bounds (`\label{eq:boundsGrouped}`) with `dasaDriftConstant L σ α N τMix`.
* `Papers.«arxiv-2403.17247».bound_Kbar2Act_fixed_quorum`: active-quorum mixing-anchor residual
  bound with `dasaNoiseConstant L σ α N`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped InnerProductSpace

namespace Papers.arxiv_2403_17247

/-- Fixed-quorum root-noise second-moment bound: for a deterministic quorum $S$ of size
$M = \lceil N / 2 \rceil$,
$\frac{12}{N^2}\mathbb{E}\!\left[\left\|\sum_{i \in S} \mathbf{g}(\boldsymbol{\theta}^*, o_{i, t_i})
\right\|^2\right] \le \frac{48 L^2 \sigma^2}{N} + 48 \alpha^4 \sigma^2$. -/
lemma fixed_quorum_root_noise_integral_le {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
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
    (hroot_norm : ‖θStar‖ ≤ σ)
    (S : Finset (Fin N)) (hS_card : S.card = dasaQuota N) (t : Fin N → ℤ) :
    (12 / (N : ℝ) ^ 2) * ∫ ω, ‖∑ i ∈ S, g θStar (o i (t i) ω)‖ ^ 2 ∂P ≤
      48 * L ^ 2 * σ ^ 2 / (N : ℝ) + 48 * α ^ 4 * σ ^ 2 := by
  have ho_meas := ho_jointFiltration_measurable hobs
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hL_nonneg : 0 ≤ L := le_of_lt hg.L_pos
  have hσ_nonneg : 0 ≤ σ := le_trans zero_le_one hg.sigma_ge_one
  have hM_le : (S.card : ℝ) ≤ (N : ℝ) := by
    rw [hS_card]; exact Nat.cast_le.mpr (dasaQuota_le hN)
  let X : Fin N → Ω → E := fun i ω ↦ g θStar (o i (t i) ω)
  have hX_meas : ∀ i, AEStronglyMeasurable (X i) P := fun i ↦ by
    have ho_i : Measurable (o i (t i)) :=
      Measurable.mono (ho_meas i (t i)) ((jointFiltration ℱ).le _) le_rfl
    exact (hg_meas.comp (measurable_const.prodMk ho_i)).aestronglyMeasurable
  have hX_bdd : ∀ i ω, ‖X i ω‖ ≤ 2 * L * σ := fun i ω ↦ by
    have hb := hg.norm_le θStar (o i (t i) ω)
    nlinarith
  have hX_ind : ∀ i j, i ≠ j → IndepFun (X i) (X j) P := fun i j hij ↦ by
    have hind_ij : Indep (⨆ n : ℕ, ℱ i n) (⨆ n : ℕ, ℱ j n) P := hobs.indep.indep hij
    have hm_i : Measurable[⨆ n : ℕ, ℱ i n] (X i) := by
      have ho_eq : X i = fun ω ↦ g θStar (o i ((t i).toNat : ℤ) ω) := by
        ext ω; dsimp [X]; rw [hobs.nonpos_freeze]
      rw [ho_eq]
      have had : Measurable[⨆ n : ℕ, ℱ i n] (fun ω ↦ o i ((t i).toNat : ℤ) ω) :=
        Measurable.mono ((hobs.markov i).adapted _) (le_iSup (fun n ↦ ℱ i n) _) le_rfl
      exact hg_meas.comp (measurable_const.prodMk had)
    have hm_j : Measurable[⨆ n : ℕ, ℱ j n] (X j) := by
      have ho_eq : X j = fun ω ↦ g θStar (o j ((t j).toNat : ℤ) ω) := by
        ext ω; dsimp [X]; rw [hobs.nonpos_freeze]
      rw [ho_eq]
      have had : Measurable[⨆ n : ℕ, ℱ j n] (fun ω ↦ o j ((t j).toNat : ℤ) ω) :=
        Measurable.mono ((hobs.markov j).adapted _) (le_iSup (fun n ↦ ℱ j n) _) le_rfl
      exact hg_meas.comp (measurable_const.prodMk had)
    exact (IndepFun_iff_Indep _ _ _).mpr
      (indep_of_indep_of_le hind_ij hm_i.comap_le hm_j.comap_le)
  have hX_mean : ∀ i, ‖∫ ω, X i ω ∂P‖ ≤ 2 * α ^ 2 * σ := fun i ↦ by
    have hm := norm_integral_operator_at_root_le P hroot o (fun i s ↦ ℱ i s.toNat)
      hobs.mixing i (t i)
    nlinarith [sq_nonneg α]
  have hV2_int := integral_norm_sum_fixed_set_sq_le P S X (by positivity) (by positivity)
    hX_meas hX_bdd hX_ind hX_mean
  have hS_sq : (S.card : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
    nlinarith [hM_le, Nat.cast_nonneg (α := ℝ) S.card]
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

private lemma pathwise_drift_int_sq_with_root_noise {E 𝒪 : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (hN : 1 ≤ N) {g : E → 𝒪 → E} {L σ α : ℝ} {τMix : ℕ}
    (hg : IsLipschitzNoisyOperator g L σ)
    (hL_ge1 : 1 ≤ L) (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hα_small : 96 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 ≤ 1)
    (hα_past : 25 * α * L ^ 2 * (τMix : ℝ) ≤ 1 / 4)
    (o : Fin N → ℤ → 𝒪) (τ : Fin N → ℕ → ℕ) (θ₀ θStar : E) (t : ℤ) :
    let θ := dasaIterate hN g α o τ θ₀
    let Ξ : ℕ → ℝ := fun j ↦
      (12 / (N : ℝ) ^ 2) *
        ‖∑ i ∈ dasaActiveSet N (stalenessVec θ τ j), g θStar (o i ((j : ℤ) - (τ i j : ℤ)))‖ ^ 2
    driftError θ t τMix ^ 2 ≤
      96 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 * iterError θ θStar t ^ 2 +
        24 * α ^ 2 * (τMix : ℝ) *
          (∑ j ∈ Finset.Ico (t.toNat - τMix) t.toNat, Ξ j) +
        24 * α ^ 2 * (τMix : ℝ) ^ 2 * (12 * L ^ 2 * dasaThreshold α N ^ 2) := by
  intro θ Ξ
  by_cases ht : t ≤ 0
  · rw [driftError_def]
    dsimp only [θ]
    rw [dasaIterate_of_nonpos _ _ _ _ _ _ ht,
      dasaIterate_of_nonpos _ _ _ _ _ _ (by omega), sub_self, norm_zero, zero_pow two_ne_zero]
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.Ico (t.toNat - τMix) t.toNat, Ξ j :=
      Finset.sum_nonneg fun _ _ ↦ by dsimp [Ξ]; positivity
    have herr_nn : 0 ≤ iterError θ θStar t ^ 2 := sq_nonneg _
    positivity
  · push Not at ht
    have ht_eq : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg (le_of_lt ht)
    rw [← ht_eq]
    set m : ℕ := t.toNat
    let k₀ : ℕ := m - τMix
    have hk_eq : θ ((m : ℤ) - (τMix : ℤ)) = θ (k₀ : ℤ) := by
      by_cases hle : τMix ≤ m
      · have hcast : (m : ℤ) - (τMix : ℤ) = (k₀ : ℤ) := by dsimp [k₀]; omega
        rw [hcast]
      · have hnonpos : (m : ℤ) - (τMix : ℤ) ≤ 0 := by omega
        have hk0 : k₀ = 0 := by dsimp [k₀]; omega
        dsimp [θ]
        rw [dasaIterate_of_nonpos _ _ _ _ _ _ hnonpos, hk0, Nat.cast_zero,
          dasaIterate_of_nonpos _ _ _ _ _ _ le_rfl]
    have hcard_le : ((Finset.Ico k₀ m).card : ℝ) ≤ (τMix : ℝ) :=
      Nat.cast_le.mpr (by rw [Nat.card_Ico]; dsimp [k₀]; omega)
    have hL_sq_ge1 : 1 ≤ L ^ 2 := one_le_pow₀ hL_ge1
    let C : ℕ → ℝ := fun j ↦ Ξ j + 12 * L ^ 2 * dasaThreshold α N ^ 2
    have hC_nn : ∀ j, 0 ≤ C j := fun j ↦ by dsimp [C, Ξ]; positivity
    have hstep_sq : ∀ j : ℕ,
        iterError θ θStar (j + 1 : ℕ) ^ 2 ≤
          (1 + 25 * α * L ^ 2) * iterError θ θStar j ^ 2 + 2 * α * C j := by
      intro j
      have hg1 := pathwise_one_step_growth hN g hα₀ hα₁ o τ θ₀ θStar j
      have hv1 := pathwise_vk_norm_sq_le (α := α) hN hg θ o τ θStar j
      have hαL : α ≤ α * L ^ 2 := by
        calc
          α = α * 1 := by ring
          _ ≤ α * L ^ 2 := mul_le_mul_of_nonneg_left hL_sq_ge1 (le_of_lt hα₀)
      have herr_nn : 0 ≤ iterError θ θStar j ^ 2 := sq_nonneg _
      have hmul_e := mul_le_mul_of_nonneg_right hαL herr_nn
      dsimp [C, Ξ, θ] at hg1 hv1 ⊢
      nlinarith
    set r : ℝ := 1 + 25 * α * L ^ 2
    have hr_ge1 : 1 ≤ r := by dsimp [r]; linarith [show 0 ≤ 25 * α * L ^ 2 by positivity]
    have hr_pow_le : ∀ j ≤ τMix, r ^ j ≤ 2 := by
      intro j hj
      have hr_exp : r ≤ Real.exp (25 * α * L ^ 2) := by
        have := Real.add_one_le_exp (25 * α * L ^ 2); dsimp [r]; linarith
      calc
        r ^ j ≤ Real.exp (25 * α * L ^ 2) ^ j := pow_le_pow_left₀ (by linarith) hr_exp j
        _ = Real.exp ((j : ℝ) * (25 * α * L ^ 2)) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (1 / 4) := by
            refine Real.exp_le_exp.mpr ?_
            have hj_real : (j : ℝ) ≤ (τMix : ℝ) := Nat.cast_le.mpr hj
            nlinarith [show 0 ≤ 25 * α * L ^ 2 by positivity]
        _ ≤ 2 := by
            have hneg : 3 / 4 ≤ Real.exp (-1 / 4 : ℝ) := by
              have := Real.add_one_le_exp (-1 / 4 : ℝ); linarith
            have hprod : Real.exp (1 / 4 : ℝ) * Real.exp (-1 / 4 : ℝ) = 1 := by
              rw [← Real.exp_add]; norm_num
            nlinarith [Real.exp_pos (1 / 4 : ℝ)]
    have hunroll : ∀ d ≤ τMix, k₀ + d ≤ m →
        iterError θ θStar (k₀ + d : ℕ) ^ 2 ≤
          2 * iterError θ θStar (k₀ : ℤ) ^ 2 +
            4 * α * ∑ j ∈ Finset.Ico k₀ m, C j := by
      intro d hd hd_m
      have hrec : ∀ d' ≤ τMix,
          iterError θ θStar (k₀ + d' : ℕ) ^ 2 ≤
            r ^ d' * iterError θ θStar (k₀ : ℤ) ^ 2 +
              2 * α * ∑ j ∈ Finset.range d', r ^ (d' - 1 - j) * C (k₀ + j) := by
        intro d' hd'
        induction d' with
        | zero => simp
        | succ d' ih =>
          have h1 := hstep_sq (k₀ + d')
          have ih' := ih (by omega)
          have hring : (k₀ + (d' + 1) : ℕ) = k₀ + d' + 1 := by omega
          rw [hring]
          have hsum_id : r * (∑ j ∈ Finset.range d', r ^ (d' - 1 - j) * C (k₀ + j)) + C (k₀ + d') =
              ∑ j ∈ Finset.range (d' + 1), r ^ (d' - j) * C (k₀ + j) := by
            rw [Finset.sum_range_succ, Finset.mul_sum]
            simp only [Nat.sub_self, pow_zero, one_mul]
            congr 1
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hj' : j < d' := Finset.mem_range.mp hj
            have hexp : d' - j = (d' - 1 - j) + 1 := by omega
            rw [hexp, pow_succ']; ring
          calc
            iterError θ θStar (k₀ + d' + 1 : ℕ) ^ 2
                ≤ r * iterError θ θStar (k₀ + d' : ℕ) ^ 2 + 2 * α * C (k₀ + d') := h1
            _ ≤ r * (r ^ d' * iterError θ θStar (k₀ : ℤ) ^ 2 +
                  2 * α * ∑ j ∈ Finset.range d', r ^ (d' - 1 - j) * C (k₀ + j)) +
                  2 * α * C (k₀ + d') := by gcongr
            _ = r ^ (d' + 1) * iterError θ θStar (k₀ : ℤ) ^ 2 +
                  2 * α * (r * (∑ j ∈ Finset.range d', r ^ (d' - 1 - j) * C (k₀ + j)) +
                    C (k₀ + d')) := by rw [pow_succ']; ring
            _ = r ^ (d' + 1) * iterError θ θStar (k₀ : ℤ) ^ 2 +
                  2 * α * ∑ j ∈ Finset.range (d' + 1), r ^ (d' - j) * C (k₀ + j) := by
                  rw [hsum_id]
      have hbase := hrec d hd
      have hr_d := mul_le_mul_of_nonneg_right (hr_pow_le d hd)
        (sq_nonneg (iterError θ θStar (k₀ : ℤ)))
      have hsum_le : ∑ j ∈ Finset.range d, r ^ (d - 1 - j) * C (k₀ + j) ≤
          2 * ∑ j ∈ Finset.Ico k₀ m, C j := by
        calc
          _ ≤ ∑ j ∈ Finset.range d, 2 * C (k₀ + j) :=
              Finset.sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_right (hr_pow_le (d - 1 - j) (by omega)) (hC_nn _)
          _ = 2 * ∑ j ∈ Finset.range d, C (k₀ + j) := by rw [← Finset.mul_sum]
          _ ≤ 2 * ∑ j ∈ Finset.Ico k₀ m, C j := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hmap : ∑ j ∈ Finset.range d, C (k₀ + j) =
                  ∑ l ∈ Finset.Ico k₀ (k₀ + d), C l := by
                refine Finset.sum_bij (fun j _ ↦ k₀ + j) ?_ ?_ ?_ ?_
                · intro j hj
                  rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
                · intro _ _ _ _ h; exact Nat.add_left_cancel h
                · intro l hl
                  rw [Finset.mem_Ico] at hl
                  exact ⟨l - k₀, Finset.mem_range.mpr (by omega), by omega⟩
                · intro _ _; rfl
              rw [hmap]
              exact Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.Ico_subset_Ico_right hd_m)
                fun l _ _ ↦ hC_nn l
      have hmul2 := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ 2 * α by positivity)
      linarith
    have hsum_C_eq : ∑ j ∈ Finset.Ico k₀ m, C j =
        (∑ j ∈ Finset.Ico k₀ m, Ξ j) +
          ((Finset.Ico k₀ m).card : ℝ) * (12 * L ^ 2 * dasaThreshold α N ^ 2) := by
      dsimp [C]
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hsum_C_le : ∑ j ∈ Finset.Ico k₀ m, C j ≤
        (∑ j ∈ Finset.Ico k₀ m, Ξ j) +
          (τMix : ℝ) * (12 * L ^ 2 * dasaThreshold α N ^ 2) := by
      rw [hsum_C_eq]
      gcongr
    have h1 : driftError θ (m : ℤ) τMix ^ 2 ≤
        (τMix : ℝ) * α ^ 2 * ∑ l ∈ Finset.Ico k₀ m,
          ‖dasaDirection hN g α θ o τ l‖ ^ 2 := by
      rw [driftError_def, hk_eq]
      have htele : θ (m : ℤ) - θ (k₀ : ℤ) =
          ∑ l ∈ Finset.Ico k₀ m, (θ (l + 1 : ℕ) - θ l) := by
        have h1' := Finset.sum_Ico_sub (fun l ↦ θ l) (by dsimp [k₀]; omega : k₀ ≤ m)
        simpa [Nat.cast_add, Nat.cast_one] using h1'.symm
      rw [htele]
      have hcs := sum_norm_sq_le (Finset.Ico k₀ m) (fun l ↦ θ (l + 1 : ℕ) - θ l)
      have hstep_norm : ∀ l, ‖θ (l + 1 : ℕ) - θ l‖ ^ 2 =
          α ^ 2 * ‖dasaDirection hN g α θ o τ l‖ ^ 2 := by
        intro l
        dsimp only [θ]
        rw [dasaIterate_succ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      simp_rw [hstep_norm, ← Finset.mul_sum] at hcs
      have hsum_nn : 0 ≤ ∑ l ∈ Finset.Ico k₀ m, ‖dasaDirection hN g α θ o τ l‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hmul_c : ((Finset.Ico k₀ m).card : ℝ) *
          (α ^ 2 * ∑ l ∈ Finset.Ico k₀ m, ‖dasaDirection hN g α θ o τ l‖ ^ 2) ≤
          (τMix : ℝ) * α ^ 2 * ∑ l ∈ Finset.Ico k₀ m, ‖dasaDirection hN g α θ o τ l‖ ^ 2 := by
        calc
          _ ≤ (τMix : ℝ) * (α ^ 2 * ∑ l ∈ Finset.Ico k₀ m, ‖dasaDirection hN g α θ o τ l‖ ^ 2) :=
                mul_le_mul_of_nonneg_right hcard_le (by positivity)
          _ = (τMix : ℝ) * α ^ 2 * ∑ l ∈ Finset.Ico k₀ m, ‖dasaDirection hN g α θ o τ l‖ ^ 2 := by
                ring
      linarith
    have h2 : ∑ l ∈ Finset.Ico k₀ m, ‖dasaDirection hN g α θ o τ l‖ ^ 2 ≤
        24 * (τMix : ℝ) * L ^ 2 * iterError θ θStar (k₀ : ℤ) ^ 2 +
          (48 * α * (τMix : ℝ) * L ^ 2 + 1) * ∑ j ∈ Finset.Ico k₀ m, C j := by
      calc
        _ ≤ ∑ l ∈ Finset.Ico k₀ m,
              (24 * L ^ 2 * iterError θ θStar (k₀ : ℤ) ^ 2 +
                48 * α * L ^ 2 * (∑ j ∈ Finset.Ico k₀ m, C j) + C l) := by
            refine Finset.sum_le_sum fun l hl ↦ ?_
            rw [Finset.mem_Ico] at hl
            have hv := pathwise_vk_norm_sq_le (α := α) hN hg θ o τ θStar l
            have hp := hunroll (l - k₀) (by dsimp [k₀] at hl ⊢; omega) (by omega)
            have hlk : (k₀ + (l - k₀) : ℕ) = l := by omega
            rw [hlk] at hp
            have hmul := mul_le_mul_of_nonneg_left hp (show 0 ≤ 12 * L ^ 2 by positivity)
            dsimp [C, Ξ] at hv ⊢
            linarith
        _ = ((Finset.Ico k₀ m).card : ℝ) *
              (24 * L ^ 2 * iterError θ θStar (k₀ : ℤ) ^ 2 +
                48 * α * L ^ 2 * (∑ j ∈ Finset.Ico k₀ m, C j)) +
              ∑ l ∈ Finset.Ico k₀ m, C l := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (τMix : ℝ) *
              (24 * L ^ 2 * iterError θ θStar (k₀ : ℤ) ^ 2 +
                48 * α * L ^ 2 * (∑ j ∈ Finset.Ico k₀ m, C j)) +
              ∑ l ∈ Finset.Ico k₀ m, C l := by
            gcongr
        _ = 24 * (τMix : ℝ) * L ^ 2 * iterError θ θStar (k₀ : ℤ) ^ 2 +
              (48 * α * (τMix : ℝ) * L ^ 2 + 1) * ∑ j ∈ Finset.Ico k₀ m, C j := by ring
    have hsplit_past : iterError θ θStar (k₀ : ℤ) ^ 2 ≤
        2 * iterError θ θStar (m : ℤ) ^ 2 + 2 * driftError θ (m : ℤ) τMix ^ 2 := by
      rw [iterError_def, iterError_def, driftError_def, hk_eq]
      have heq : θ (k₀ : ℤ) - θStar = (θ (m : ℤ) - θStar) + (θ (k₀ : ℤ) - θ (m : ℤ)) := by abel
      rw [heq, norm_sub_rev (θ (m : ℤ)) (θ (k₀ : ℤ))]
      have hadd2 := norm_add_two_sq_le (θ (m : ℤ) - θStar) (θ (k₀ : ℤ) - θ (m : ℤ))
      linarith
    have h12 : driftError θ (m : ℤ) τMix ^ 2 ≤
        24 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 * iterError θ θStar (k₀ : ℤ) ^ 2 +
        α ^ 2 * (τMix : ℝ) * (48 * α * (τMix : ℝ) * L ^ 2 + 1) *
          ∑ j ∈ Finset.Ico k₀ m, C j := by
      have hm := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (τMix : ℝ) * α ^ 2 by positivity)
      linarith [show (τMix : ℝ) * α ^ 2 *
        (24 * (τMix : ℝ) * L ^ 2 * iterError θ θStar (k₀ : ℤ) ^ 2 +
          (48 * α * (τMix : ℝ) * L ^ 2 + 1) * ∑ j ∈ Finset.Ico k₀ m, C j) =
        24 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 * iterError θ θStar (k₀ : ℤ) ^ 2 +
          α ^ 2 * (τMix : ℝ) * (48 * α * (τMix : ℝ) * L ^ 2 + 1) *
            ∑ j ∈ Finset.Ico k₀ m, C j by ring]
    have hmul_split := mul_le_mul_of_nonneg_left hsplit_past
      (show 0 ≤ 24 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 by positivity)
    have hdrift_half : 48 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 * driftError θ (m : ℤ) τMix ^ 2 ≤
        (1 / 2) * driftError θ (m : ℤ) τMix ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have hquad : α ^ 2 * (τMix : ℝ) * (48 * α * (τMix : ℝ) * L ^ 2 + 1) *
        ∑ j ∈ Finset.Ico k₀ m, C j ≤
        12 * α ^ 2 * (τMix : ℝ) * ∑ j ∈ Finset.Ico k₀ m, C j := by
      have h2' : 48 * α * (τMix : ℝ) * L ^ 2 + 1 ≤ 12 := by linarith
      have hsum_C_nn : 0 ≤ ∑ j ∈ Finset.Ico k₀ m, C j := Finset.sum_nonneg fun _ _ ↦ hC_nn _
      have h3' := mul_le_mul_of_nonneg_left h2' (show 0 ≤ α ^ 2 * (τMix : ℝ) by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith) hsum_C_nn
    have hmul_C := mul_le_mul_of_nonneg_left hsum_C_le
      (show 0 ≤ 12 * α ^ 2 * (τMix : ℝ) by positivity)
    have hhalf_le : driftError θ (m : ℤ) τMix ^ 2 ≤
        48 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 * iterError θ θStar (m : ℤ) ^ 2 +
          (1 / 2) * driftError θ (m : ℤ) τMix ^ 2 +
          12 * α ^ 2 * (τMix : ℝ) * (∑ j ∈ Finset.Ico k₀ m, Ξ j) +
          12 * α ^ 2 * (τMix : ℝ) ^ 2 * (12 * L ^ 2 * dasaThreshold α N ^ 2) := by
      linarith [show 24 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
        (2 * iterError θ θStar (m : ℤ) ^ 2 + 2 * driftError θ (m : ℤ) τMix ^ 2) =
        48 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 * iterError θ θStar (m : ℤ) ^ 2 +
          48 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 * driftError θ (m : ℤ) τMix ^ 2 by ring,
        show 12 * α ^ 2 * (τMix : ℝ) *
          ((∑ j ∈ Finset.Ico k₀ m, Ξ j) + (τMix : ℝ) * (12 * L ^ 2 * dasaThreshold α N ^ 2)) =
          12 * α ^ 2 * (τMix : ℝ) * (∑ j ∈ Finset.Ico k₀ m, Ξ j) +
            12 * α ^ 2 * (τMix : ℝ) ^ 2 * (12 * L ^ 2 * dasaThreshold α N ^ 2) by ring]
    dsimp [m, k₀, θ, Ξ] at hhalf_le ⊢
    linarith

/-- Weighted multi-step iterate drift bounds (`\label{eq:boundsGrouped}`) under a fixed active
quorum $\mathcal{I}_m = S_m$ almost surely for $m \le k$, incorporating the $1/N$-deflated
drift constant `dasaDriftConstant L σ α N τMix`. -/
theorem bounds_grouped_fixed_quorum_det {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (gbar : E → E) (θStar : E) {L σ α : ℝ} {τMix : ℕ}
    (hg : IsLipschitzNoisyOperator g L σ) (hg_meas : Measurable (Function.uncurry g))
    (hroot : gbar θStar = 0)
    {o : Fin N → ℤ → Ω → 𝒪} {ℱ : Fin N → Filtration ℕ mΩ} {κ : Fin N → Kernel 𝒪 𝒪}
    [∀ i, IsMarkovKernel (κ i)]
    (hobs : IsDasaMarkovObservations P g gbar o ℱ κ α σ τMix)
    (hroot_norm : ‖θStar‖ ≤ σ) (hL_ge1 : 1 ≤ L) (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hα_small : 768 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 ≤ 1)
    (hα_past : 25 * α * L ^ 2 * (τMix : ℝ) ≤ 1 / 4)
    (τ : Fin N → ℕ → ℕ) (θ₀ : Ω → E)
    (hθ0_meas : StronglyMeasurable[jointFiltration ℱ 0] θ₀)
    (hinit_norm : ∀ ω, ‖θ₀ ω‖ ≤ σ) (k d : ℕ)
    (w : Ω → ℝ) (hw_meas : Measurable[jointFiltration ℱ k] w)
    (hw_nonneg : ∀ ω, 0 ≤ w ω) (hw_le : ∀ ω, w ω ≤ 1)
    (hw_stale : ∀ᵐ ω ∂P, 0 < w ω →
      driftError (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) k d ≤ dasaThreshold α N)
    (hS_all : ∀ m ≤ k, ∃ S : Finset (Fin N), ∀ᵐ ω ∂P,
      dasaActiveSet N (stalenessVec
        (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) τ m) = S) :
    let θ := fun ω ↦ dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)
    (∫ ω, w ω * driftError (θ ω) ((k : ℤ) - (d : ℤ)) τMix ^ 2 ∂P ≤
      192 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
        (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
        9 * dasaDriftConstant L σ α N τMix) ∧
    (∫ ω, w ω * driftError (θ ω) k ((τMix : ℤ) + (d : ℤ)) ^ 2 ∂P ≤
      384 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
        (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
        18 * dasaDriftConstant L σ α N τMix + 2 * dasaThreshold α N ^ 2) ∧
    (∫ ω, w ω * iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (d : ℤ)) ^ 2 ∂P ≤
      3 * (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
        36 * dasaDriftConstant L σ α N τMix + 4 * dasaThreshold α N ^ 2) := by
  intro θ
  have ho_meas := ho_jointFiltration_measurable hobs
  have hm_k : jointFiltration ℱ k ≤ mΩ := (jointFiltration ℱ).le k
  have hw_aem : AEStronglyMeasurable w P := (hw_meas.mono hm_k le_rfl).aestronglyMeasurable
  have hw_bdd : ∀ᵐ ω ∂P, ‖w ω‖ ≤ 1 := Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (hw_nonneg ω)]; exact hw_le ω
  have hint_w : Integrable w P := Integrable.of_bound hw_aem 1 hw_bdd
  have hw_int_le1 : ∫ ω, w ω ∂P ≤ 1 := by
    calc
      ∫ ω, w ω ∂P ≤ ∫ _ω : Ω, (1 : ℝ) ∂P := integral_mono hint_w (integrable_const _) hw_le
      _ = 1 := by simp
  have hε_nonneg : 0 ≤ dasaThreshold α N := dasaThreshold_nonneg (le_of_lt hα₀) N
  have hD_nonneg : 0 ≤ dasaNoiseConstant L σ α N := dasaNoiseConstant_nonneg L σ α N
  have h96_small : 96 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 ≤ 1 := by
    have : 0 ≤ α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 := by positivity
    linarith
  have hD_ge : 12 * L ^ 2 * dasaThreshold α N ^ 2 ≤ dasaNoiseConstant L σ α N := by
    rw [dasaNoiseConstant_def]
    have h1 : 0 ≤ 48 * L ^ 2 * σ ^ 2 / (N : ℝ) + 48 * α ^ 4 * σ ^ 2 := by positivity
    linarith
  have hB_ge : 192 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 * dasaThreshold α N ^ 2 ≤
      8 * dasaDriftConstant L σ α N τMix := by
    have h8B : 8 * dasaDriftConstant L σ α N τMix =
        192 * α ^ 2 * (τMix : ℝ) ^ 2 * dasaNoiseConstant L σ α N := by
      rw [dasaDriftConstant_def]; ring
    have hmul := mul_le_mul_of_nonneg_left hD_ge
      (show 0 ≤ 16 * α ^ 2 * (τMix : ℝ) ^ 2 by positivity)
    have hring1 : 16 * α ^ 2 * (τMix : ℝ) ^ 2 * (12 * L ^ 2 * dasaThreshold α N ^ 2) =
        192 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 * dasaThreshold α N ^ 2 := by ring
    have hmul2 : 16 * α ^ 2 * (τMix : ℝ) ^ 2 * dasaNoiseConstant L σ α N ≤
        192 * α ^ 2 * (τMix : ℝ) ^ 2 * dasaNoiseConstant L σ α N :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg α, sq_nonneg (τMix : ℝ)]) hD_nonneg
    linarith
  set m : ℕ := ((k : ℤ) - (d : ℤ)).toNat
  have hm_le_k : m ≤ k := by dsimp [m]; omega
  let Ξ : ℕ → Ω → ℝ := fun j ω ↦
    (12 / (N : ℝ) ^ 2) *
      ‖∑ i ∈ dasaActiveSet N (stalenessVec (θ ω) τ j), g θStar (o i ((j : ℤ) - (τ i j : ℤ)) ω)‖ ^ 2
  have hΞ_int : ∀ j, Integrable (Ξ j) P := by
    intro j
    obtain ⟨_, hmem_j⟩ :=
      activeSet_jointFiltration_measurableSet hN hg_meas α ho_meas τ θ₀ hθ0_meas j
    have hm_sum : AEStronglyMeasurable
        (fun ω ↦ ∑ i ∈ dasaActiveSet N (stalenessVec (θ ω) τ j),
          g θStar (o i ((j : ℤ) - (τ i j : ℤ)) ω)) P := by
      have heq : (fun ω ↦ ∑ i ∈ dasaActiveSet N (stalenessVec (θ ω) τ j),
            g θStar (o i ((j : ℤ) - (τ i j : ℤ)) ω)) =
          fun ω ↦ ∑ i : Fin N,
            {ω' | i ∈ dasaActiveSet N (stalenessVec (θ ω') τ j)}.indicator
              (fun ω' ↦ g θStar (o i ((j : ℤ) - (τ i j : ℤ)) ω')) ω := by
        ext ω
        rw [← Finset.sum_indicator_subset _ (Finset.subset_univ _)]
        simp [Set.indicator_apply]
      rw [heq]
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
      have ho_i : Measurable (o i ((j : ℤ) - (τ i j : ℤ))) :=
        Measurable.mono (ho_meas i ((j : ℤ) - (τ i j : ℤ))) ((jointFiltration ℱ).le _) le_rfl
      exact ((hg_meas.comp (measurable_const.prodMk ho_i)).aestronglyMeasurable).indicator
        ((jointFiltration ℱ).le j _ (hmem_j i))
    have hb_sum : ∀ ω, ‖∑ i ∈ dasaActiveSet N (stalenessVec (θ ω) τ j),
        g θStar (o i ((j : ℤ) - (τ i j : ℤ)) ω)‖ ≤ (N : ℝ) * (2 * L * σ) := by
      intro ω
      have hM_le : (dasaQuota N : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (dasaQuota_le hN)
      have hL_nn : 0 ≤ L := le_of_lt hg.L_pos
      have hσ_nn : 0 ≤ σ := le_trans zero_le_one hg.sigma_ge_one
      calc
        _ ≤ ∑ i ∈ dasaActiveSet N (stalenessVec (θ ω) τ j),
              ‖g θStar (o i ((j : ℤ) - (τ i j : ℤ)) ω)‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ dasaActiveSet N (stalenessVec (θ ω) τ j), (2 * L * σ) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hb := hg.norm_le θStar (o i ((j : ℤ) - (τ i j : ℤ)) ω)
              nlinarith
        _ ≤ (N : ℝ) * (2 * L * σ) := by
              rw [Finset.sum_const, card_dasaActiveSet hN, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right hM_le (by positivity)
    have hL_nn : 0 ≤ L := le_of_lt hg.L_pos
    have hσ_nn : 0 ≤ σ := le_trans zero_le_one hg.sigma_ge_one
    exact (integrable_sq_of_norm_le hm_sum
      (C := (N : ℝ) * (2 * L * σ)) (by positivity) hb_sum).const_mul (12 / (N : ℝ) ^ 2)
  have hΞ_bound : ∀ j ≤ k, ∫ ω, Ξ j ω ∂P ≤ 48 * L ^ 2 * σ ^ 2 / (N : ℝ) + 48 * α ^ 4 * σ ^ 2 := by
    intro j hj
    obtain ⟨S, hS_j⟩ := hS_all j hj
    obtain ⟨ω₀, hω₀⟩ := hS_j.exists
    have hS_card : S.card = dasaQuota N := by rw [← hω₀, card_dasaActiveSet hN]
    have hae_eq : Ξ j =ᵐ[P] fun ω ↦ (12 / (N : ℝ) ^ 2) *
        ‖∑ i ∈ S, g θStar (o i ((j : ℤ) - (τ i j : ℤ)) ω)‖ ^ 2 := by
      filter_upwards [hS_j] with ω hω
      dsimp [Ξ, θ] at hω ⊢
      rw [hω]
    rw [integral_congr_ae hae_eq, integral_const_mul]
    exact fixed_quorum_root_noise_integral_le P hN hg hg_meas hroot hobs hroot_norm S hS_card
      (fun i ↦ (j : ℤ) - (τ i j : ℤ))
  have hint_curr : Integrable (fun ω ↦ iterError (θ ω) θStar k ^ 2) P := by
    simp_rw [iterError_def]
    exact integrable_dasaIterate_sub_sq (P := P) hN hg hg_meas (le_of_lt hα₀) o ℱ ho_meas
      τ θ₀ θStar hθ0_meas hroot_norm hinit_norm (k : ℤ)
  have hint_sub_err : Integrable (fun ω ↦ iterError (θ ω) θStar ((k : ℤ) - (d : ℤ)) ^ 2) P := by
    simp_rw [iterError_def]
    exact integrable_dasaIterate_sub_sq (P := P) hN hg hg_meas (le_of_lt hα₀) o ℱ ho_meas
      τ θ₀ θStar hθ0_meas hroot_norm hinit_norm ((k : ℤ) - (d : ℤ))
  have hint_sub_drift : Integrable (fun ω ↦ driftError (θ ω) ((k : ℤ) - (d : ℤ)) τMix ^ 2) P := by
    simp_rw [driftError_def]
    exact integrable_dasaIterate_diff_sq (P := P) hN hg hg_meas (le_of_lt hα₀) o ℱ ho_meas
      τ θ₀ θStar hθ0_meas hroot_norm hinit_norm ((k : ℤ) - (d : ℤ)) ((k : ℤ) - (d : ℤ) - (τMix : ℤ))
  have hint_tot_drift : Integrable (fun ω ↦ driftError (θ ω) k ((τMix : ℤ) + (d : ℤ)) ^ 2) P := by
    simp_rw [driftError_def]
    exact integrable_dasaIterate_diff_sq (P := P) hN hg hg_meas (le_of_lt hα₀) o ℱ ho_meas
      τ θ₀ θStar hθ0_meas hroot_norm hinit_norm (k : ℤ) ((k : ℤ) - ((τMix : ℤ) + (d : ℤ)))
  have hint_tot_err : Integrable
      (fun ω ↦ iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (d : ℤ)) ^ 2) P := by
    simp_rw [iterError_def]
    exact integrable_dasaIterate_sub_sq (P := P) hN hg hg_meas (le_of_lt hα₀) o ℱ ho_meas
      τ θ₀ θStar hθ0_meas hroot_norm hinit_norm ((k : ℤ) - (τMix : ℤ) - (d : ℤ))
  have hsum_Ξ_int : ∀ s : Finset ℕ, Integrable (fun ω ↦ ∑ j ∈ s, Ξ j ω) P := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp only [Finset.sum_insert ha]; exact (hΞ_int a).add ih
  have hsum_Ξ_eq : ∀ s : Finset ℕ, ∫ ω, ∑ j ∈ s, Ξ j ω ∂P = ∑ j ∈ s, ∫ ω, Ξ j ω ∂P := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add (hΞ_int a) (hsum_Ξ_int s), ih]
  have hR_int_le : ∫ ω, (24 * α ^ 2 * (τMix : ℝ) *
      (∑ j ∈ Finset.Ico (m - τMix) m, Ξ j ω) +
      24 * α ^ 2 * (τMix : ℝ) ^ 2 * (12 * L ^ 2 * dasaThreshold α N ^ 2)) ∂P ≤
      dasaDriftConstant L σ α N τMix := by
    rw [integral_add ((hsum_Ξ_int _).const_mul _) (integrable_const _),
      integral_const_mul, hsum_Ξ_eq]
    simp only [integral_const, probReal_univ, one_smul]
    have hcard_le : ((Finset.Ico (m - τMix) m).card : ℝ) ≤ (τMix : ℝ) :=
      Nat.cast_le.mpr (by rw [Nat.card_Ico]; omega)
    have hsum_le : ∑ j ∈ Finset.Ico (m - τMix) m, ∫ ω, Ξ j ω ∂P ≤
        (τMix : ℝ) * (48 * L ^ 2 * σ ^ 2 / (N : ℝ) + 48 * α ^ 4 * σ ^ 2) := by
      calc
        _ ≤ ∑ _j ∈ Finset.Ico (m - τMix) m,
              (48 * L ^ 2 * σ ^ 2 / (N : ℝ) + 48 * α ^ 4 * σ ^ 2) := by
            refine Finset.sum_le_sum fun j hj ↦ hΞ_bound j ?_
            rw [Finset.mem_Ico] at hj; omega
        _ = ((Finset.Ico (m - τMix) m).card : ℝ) *
              (48 * L ^ 2 * σ ^ 2 / (N : ℝ) + 48 * α ^ 4 * σ ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (τMix : ℝ) * (48 * L ^ 2 * σ ^ 2 / (N : ℝ) + 48 * α ^ 4 * σ ^ 2) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
    rw [dasaDriftConstant_def, dasaNoiseConstant_def]
    nlinarith [show 0 ≤ 24 * α ^ 2 * (τMix : ℝ) by positivity]
  have hdrift_sub : ∫ ω, w ω * driftError (θ ω) ((k : ℤ) - (d : ℤ)) τMix ^ 2 ∂P ≤
      96 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
        (∫ ω, w ω * iterError (θ ω) θStar ((k : ℤ) - (d : ℤ)) ^ 2 ∂P) +
        dasaDriftConstant L σ α N τMix := by
    have hpt : ∀ ω, w ω * driftError (θ ω) ((k : ℤ) - (d : ℤ)) τMix ^ 2 ≤
        96 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
          (w ω * iterError (θ ω) θStar ((k : ℤ) - (d : ℤ)) ^ 2) +
        (24 * α ^ 2 * (τMix : ℝ) * (∑ j ∈ Finset.Ico (m - τMix) m, Ξ j ω) +
          24 * α ^ 2 * (τMix : ℝ) ^ 2 * (12 * L ^ 2 * dasaThreshold α N ^ 2)) := by
      intro ω
      have h0 := pathwise_drift_int_sq_with_root_noise hN hg hL_ge1 hα₀ hα₁ h96_small hα_past
        (fun i j ↦ o i j ω) τ (θ₀ ω) θStar ((k : ℤ) - (d : ℤ))
      have hR_nn : 0 ≤ 24 * α ^ 2 * (τMix : ℝ) * (∑ j ∈ Finset.Ico (m - τMix) m, Ξ j ω) +
          24 * α ^ 2 * (τMix : ℝ) ^ 2 * (12 * L ^ 2 * dasaThreshold α N ^ 2) := by
        have : 0 ≤ ∑ j ∈ Finset.Ico (m - τMix) m, Ξ j ω :=
          Finset.sum_nonneg fun _ _ ↦ by dsimp [Ξ]; positivity
        positivity
      have hmul := mul_le_mul_of_nonneg_left h0 (hw_nonneg ω)
      have hwR : w ω * (24 * α ^ 2 * (τMix : ℝ) *
          (∑ j ∈ Finset.Ico (m - τMix) m, Ξ j ω) +
          24 * α ^ 2 * (τMix : ℝ) ^ 2 * (12 * L ^ 2 * dasaThreshold α N ^ 2)) ≤
          1 * (24 * α ^ 2 * (τMix : ℝ) * (∑ j ∈ Finset.Ico (m - τMix) m, Ξ j ω) +
            24 * α ^ 2 * (τMix : ℝ) ^ 2 * (12 * L ^ 2 * dasaThreshold α N ^ 2)) :=
        mul_le_mul_of_nonneg_right (hw_le ω) hR_nn
      dsimp [m, Ξ, θ] at hmul hwR ⊢
      linarith [show w ω * (96 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
        iterError (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) θStar ((k : ℤ) - (d : ℤ)) ^ 2) =
        96 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
          (w ω * iterError (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) θStar
            ((k : ℤ) - (d : ℤ)) ^ 2) by ring]
    have hsub_w_int : Integrable
        (fun ω ↦ w ω * iterError (θ ω) θStar ((k : ℤ) - (d : ℤ)) ^ 2) P :=
      (hint_sub_err.bdd_mul hw_aem hw_bdd).congr
        (Filter.Eventually.of_forall fun ω ↦ by dsimp)
    have h1_int : Integrable (fun ω ↦ 96 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
        (w ω * iterError (θ ω) θStar ((k : ℤ) - (d : ℤ)) ^ 2)) P :=
      hsub_w_int.const_mul _
    have h2_int : Integrable (fun ω ↦ 24 * α ^ 2 * (τMix : ℝ) *
        (∑ j ∈ Finset.Ico (m - τMix) m, Ξ j ω) +
        24 * α ^ 2 * (τMix : ℝ) ^ 2 * (12 * L ^ 2 * dasaThreshold α N ^ 2)) P :=
      ((hsum_Ξ_int _).const_mul _).add (integrable_const _)
    calc
      _ ≤ ∫ ω, (96 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
            (w ω * iterError (θ ω) θStar ((k : ℤ) - (d : ℤ)) ^ 2) +
            (24 * α ^ 2 * (τMix : ℝ) * (∑ j ∈ Finset.Ico (m - τMix) m, Ξ j ω) +
              24 * α ^ 2 * (τMix : ℝ) ^ 2 * (12 * L ^ 2 * dasaThreshold α N ^ 2))) ∂P :=
          integral_mono (hint_sub_drift.bdd_mul hw_aem hw_bdd) (h1_int.add h2_int) hpt
      _ = 96 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
            (∫ ω, w ω * iterError (θ ω) θStar ((k : ℤ) - (d : ℤ)) ^ 2 ∂P) +
            ∫ ω, (24 * α ^ 2 * (τMix : ℝ) * (∑ j ∈ Finset.Ico (m - τMix) m, Ξ j ω) +
              24 * α ^ 2 * (τMix : ℝ) ^ 2 * (12 * L ^ 2 * dasaThreshold α N ^ 2)) ∂P := by
          rw [integral_add h1_int h2_int, integral_const_mul]
      _ ≤ _ := by linarith
  have hsub_err_le : ∫ ω, w ω * iterError (θ ω) θStar ((k : ℤ) - (d : ℤ)) ^ 2 ∂P ≤
      2 * (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) + 2 * dasaThreshold α N ^ 2 := by
    have hae : (fun ω ↦ w ω * iterError (θ ω) θStar ((k : ℤ) - (d : ℤ)) ^ 2) ≤ᵐ[P]
        fun ω ↦ 2 * (w ω * iterError (θ ω) θStar k ^ 2) + 2 * dasaThreshold α N ^ 2 * w ω := by
      filter_upwards [hw_stale] with ω hst
      rcases eq_or_lt_of_le (hw_nonneg ω) with hw0 | hwpos
      · simp [← hw0]
      · rw [iterError_def, iterError_def]
        have heq : θ ω ((k : ℤ) - (d : ℤ)) - θStar =
            (θ ω k - θStar) + (θ ω ((k : ℤ) - (d : ℤ)) - θ ω k) := by abel
        rw [heq]
        have h1 := norm_add_two_sq_le (θ ω k - θStar) (θ ω ((k : ℤ) - (d : ℤ)) - θ ω k)
        have h2 := hst hwpos
        rw [driftError_def, norm_sub_rev] at h2
        have hsq : ‖θ ω ((k : ℤ) - (d : ℤ)) - θ ω k‖ ^ 2 ≤ dasaThreshold α N ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hε_nonneg]; exact h2)
        have hmul := mul_le_mul_of_nonneg_left (show ‖(θ ω k - θStar) +
          (θ ω ((k : ℤ) - (d : ℤ)) - θ ω k)‖ ^ 2 ≤
          2 * ‖θ ω k - θStar‖ ^ 2 + 2 * dasaThreshold α N ^ 2 by linarith) (hw_nonneg ω)
        linarith [show w ω * (2 * ‖θ ω k - θStar‖ ^ 2 + 2 * dasaThreshold α N ^ 2) =
          2 * (w ω * ‖θ ω k - θStar‖ ^ 2) + 2 * dasaThreshold α N ^ 2 * w ω by ring]
    calc
      _ ≤ ∫ ω, (2 * (w ω * iterError (θ ω) θStar k ^ 2) + 2 * dasaThreshold α N ^ 2 * w ω) ∂P :=
          integral_mono_ae (hint_sub_err.bdd_mul hw_aem hw_bdd)
            (((hint_curr.bdd_mul hw_aem hw_bdd).const_mul _).add (hint_w.const_mul _)) hae
      _ = 2 * (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
            2 * dasaThreshold α N ^ 2 * (∫ ω, w ω ∂P) := by
          rw [integral_add ((hint_curr.bdd_mul hw_aem hw_bdd).const_mul _) (hint_w.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ 2 * (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) + 2 * dasaThreshold α N ^ 2 := by
          nlinarith [sq_nonneg (dasaThreshold α N)]
  have hpart1 : ∫ ω, w ω * driftError (θ ω) ((k : ℤ) - (d : ℤ)) τMix ^ 2 ∂P ≤
      192 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
        (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
        9 * dasaDriftConstant L σ α N τMix := by
    have hmul := mul_le_mul_of_nonneg_left hsub_err_le
      (show 0 ≤ 96 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 by positivity)
    linarith [show 96 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
      (2 * (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) + 2 * dasaThreshold α N ^ 2) =
      192 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
        (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
        192 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 * dasaThreshold α N ^ 2 by ring]
  have hpart2 : ∫ ω, w ω * driftError (θ ω) k ((τMix : ℤ) + (d : ℤ)) ^ 2 ∂P ≤
      384 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
        (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
        18 * dasaDriftConstant L σ α N τMix + 2 * dasaThreshold α N ^ 2 := by
    have hae : (fun ω ↦ w ω * driftError (θ ω) k ((τMix : ℤ) + (d : ℤ)) ^ 2) ≤ᵐ[P]
        fun ω ↦ 2 * dasaThreshold α N ^ 2 * w ω +
          2 * (w ω * driftError (θ ω) ((k : ℤ) - (d : ℤ)) τMix ^ 2) := by
      filter_upwards [hw_stale] with ω hst
      rcases eq_or_lt_of_le (hw_nonneg ω) with hw0 | hwpos
      · simp [← hw0]
      · rw [driftError_def, driftError_def]
        have hsub_assoc : (k : ℤ) - ((τMix : ℤ) + (d : ℤ)) = (k : ℤ) - (d : ℤ) - (τMix : ℤ) := by
          ring
        rw [hsub_assoc]
        have heq : θ ω k - θ ω ((k : ℤ) - (d : ℤ) - (τMix : ℤ)) =
            (θ ω k - θ ω ((k : ℤ) - (d : ℤ))) +
              (θ ω ((k : ℤ) - (d : ℤ)) - θ ω ((k : ℤ) - (d : ℤ) - (τMix : ℤ))) := by abel
        rw [heq]
        have h1 := norm_add_two_sq_le (θ ω k - θ ω ((k : ℤ) - (d : ℤ)))
          (θ ω ((k : ℤ) - (d : ℤ)) - θ ω ((k : ℤ) - (d : ℤ) - (τMix : ℤ)))
        have h2 := hst hwpos
        rw [driftError_def] at h2
        have hsq : ‖θ ω k - θ ω ((k : ℤ) - (d : ℤ))‖ ^ 2 ≤ dasaThreshold α N ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hε_nonneg]; exact h2)
        have hmul := mul_le_mul_of_nonneg_left (show ‖(θ ω k - θ ω ((k : ℤ) - (d : ℤ))) +
          (θ ω ((k : ℤ) - (d : ℤ)) - θ ω ((k : ℤ) - (d : ℤ) - (τMix : ℤ)))‖ ^ 2 ≤
          2 * dasaThreshold α N ^ 2 +
            2 * ‖θ ω ((k : ℤ) - (d : ℤ)) - θ ω ((k : ℤ) - (d : ℤ) - (τMix : ℤ))‖ ^ 2 by
          linarith) (hw_nonneg ω)
        linarith [show w ω * (2 * dasaThreshold α N ^ 2 +
          2 * ‖θ ω ((k : ℤ) - (d : ℤ)) - θ ω ((k : ℤ) - (d : ℤ) - (τMix : ℤ))‖ ^ 2) =
          2 * dasaThreshold α N ^ 2 * w ω +
            2 * (w ω * ‖θ ω ((k : ℤ) - (d : ℤ)) -
              θ ω ((k : ℤ) - (d : ℤ) - (τMix : ℤ))‖ ^ 2) by ring]
    have hint2 : ∫ ω, w ω * driftError (θ ω) k ((τMix : ℤ) + (d : ℤ)) ^ 2 ∂P ≤
        2 * dasaThreshold α N ^ 2 * (∫ ω, w ω ∂P) +
          2 * ∫ ω, w ω * driftError (θ ω) ((k : ℤ) - (d : ℤ)) τMix ^ 2 ∂P := by
      calc
        _ ≤ ∫ ω, (2 * dasaThreshold α N ^ 2 * w ω +
              2 * (w ω * driftError (θ ω) ((k : ℤ) - (d : ℤ)) τMix ^ 2)) ∂P :=
            integral_mono_ae (hint_tot_drift.bdd_mul hw_aem hw_bdd)
              ((hint_w.const_mul _).add ((hint_sub_drift.bdd_mul hw_aem hw_bdd).const_mul _)) hae
        _ = 2 * dasaThreshold α N ^ 2 * (∫ ω, w ω ∂P) +
              2 * ∫ ω, w ω * driftError (θ ω) ((k : ℤ) - (d : ℤ)) τMix ^ 2 ∂P := by
            rw [integral_add (hint_w.const_mul _)
              ((hint_sub_drift.bdd_mul hw_aem hw_bdd).const_mul _),
              integral_const_mul, integral_const_mul]
    nlinarith [sq_nonneg (dasaThreshold α N)]
  have hpart3 : ∫ ω, w ω * iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (d : ℤ)) ^ 2 ∂P ≤
      3 * (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
        36 * dasaDriftConstant L σ α N τMix + 4 * dasaThreshold α N ^ 2 := by
    have hpt : ∀ ω, w ω * iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (d : ℤ)) ^ 2 ≤
        2 * (w ω * iterError (θ ω) θStar k ^ 2) +
          2 * (w ω * driftError (θ ω) k ((τMix : ℤ) + (d : ℤ)) ^ 2) := by
      intro ω
      rw [iterError_def, iterError_def, driftError_def]
      have hsub_assoc : (k : ℤ) - ((τMix : ℤ) + (d : ℤ)) = (k : ℤ) - (τMix : ℤ) - (d : ℤ) := by
        ring
      rw [hsub_assoc]
      have heq : θ ω ((k : ℤ) - (τMix : ℤ) - (d : ℤ)) - θStar =
          (θ ω k - θStar) + (θ ω ((k : ℤ) - (τMix : ℤ) - (d : ℤ)) - θ ω k) := by abel
      rw [heq, norm_sub_rev (θ ω k) (θ ω ((k : ℤ) - (τMix : ℤ) - (d : ℤ)))]
      have hadd2 := norm_add_two_sq_le
        (θ ω k - θStar) (θ ω ((k : ℤ) - (τMix : ℤ) - (d : ℤ)) - θ ω k)
      have hmul := mul_le_mul_of_nonneg_left hadd2 (hw_nonneg ω)
      linarith [show w ω * (2 * (‖θ ω k - θStar‖ ^ 2 +
        ‖θ ω ((k : ℤ) - (τMix : ℤ) - (d : ℤ)) - θ ω k‖ ^ 2)) =
        2 * (w ω * ‖θ ω k - θStar‖ ^ 2) +
          2 * (w ω * ‖θ ω ((k : ℤ) - (τMix : ℤ) - (d : ℤ)) - θ ω k‖ ^ 2) by ring]
    have hint3 : ∫ ω, w ω * iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (d : ℤ)) ^ 2 ∂P ≤
        2 * (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
          2 * ∫ ω, w ω * driftError (θ ω) k ((τMix : ℤ) + (d : ℤ)) ^ 2 ∂P := by
      calc
        _ ≤ ∫ ω, (2 * (w ω * iterError (θ ω) θStar k ^ 2) +
              2 * (w ω * driftError (θ ω) k ((τMix : ℤ) + (d : ℤ)) ^ 2)) ∂P :=
            integral_mono (hint_tot_err.bdd_mul hw_aem hw_bdd)
              (((hint_curr.bdd_mul hw_aem hw_bdd).const_mul _).add
                ((hint_tot_drift.bdd_mul hw_aem hw_bdd).const_mul _)) hpt
        _ = 2 * (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
              2 * ∫ ω, w ω * driftError (θ ω) k ((τMix : ℤ) + (d : ℤ)) ^ 2 ∂P := by
            rw [integral_add ((hint_curr.bdd_mul hw_aem hw_bdd).const_mul _)
              ((hint_tot_drift.bdd_mul hw_aem hw_bdd).const_mul _),
              integral_const_mul, integral_const_mul]
    have hcurr_nonneg : 0 ≤ ∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P :=
      integral_nonneg fun ω ↦ mul_nonneg (hw_nonneg ω) (sq_nonneg _)
    have hsmall_curr := mul_le_mul_of_nonneg_right hα_small hcurr_nonneg
    linarith
  exact ⟨hpart1, hpart2, hpart3⟩

private lemma bound_Kbar2Act_pt {E 𝒪 : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (gbar : E → E) (θStar : E)
    {L σ α : ℝ} {τMix : ℕ}
    (hg : IsLipschitzNoisyOperator g L σ)
    (hlip_gbar : ∀ θ₁ θ₂ : E, ‖gbar θ₁ - gbar θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hroot : gbar θStar = 0)
    (hα₀ : 0 < α) (hτ : 1 ≤ τMix)
    (o : Fin N → ℤ → 𝒪) (τ : Fin N → ℕ → ℕ) (θ₀ : E) (k : ℕ)
    (S : Finset (Fin N)) (hS_card : S.card = dasaQuota N)
    (wAct : ℝ) (hwAct_nonneg : 0 ≤ wAct) (hwAct_le : wAct ≤ 1)
    (hS_eq : dasaActiveSet N (stalenessVec (dasaIterate hN g α o τ θ₀) τ k) = S) :
    let θ := dasaIterate hN g α o τ θ₀
    let θ_anchor : E := θ (dasaMixAnchor θ τ τMix k)
    let dHat : ℕ := S.sup (fun i ↦ τ i k)
    let Kbar2Act : ℝ :=
      if dasaIndicator hN (dasaThreshold α N) (stalenessVec θ τ k) = 1 then
        -⟪θ k - θ_anchor, ((dasaQuota N : ℝ)⁻¹) •
          ∑ i ∈ dasaActiveSet N (stalenessVec θ τ k),
            dasaDeltaG g gbar θ o τ τMix k i⟫_ℝ else 0
    wAct * Kbar2Act ≤
      (1 / (2 * α * (τMix : ℝ))) * (wAct * driftError θ k ((τMix : ℤ) + (dHat : ℤ)) ^ 2) +
        (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) *
          ((N : ℝ) * L ^ 2 * ∑ i ∈ S,
            wAct * iterError θ θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2) +
        (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) *
          (2 * (N : ℝ) * L ^ 2 * (∑ i ∈ S,
            wAct * iterError θ θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2) +
            2 * ‖∑ i ∈ S, g θStar (o i ((k : ℤ) - (τ i k : ℤ)))‖ ^ 2) := by
  intro θ θ_anchor dHat Kbar2Act
  have hL : 0 < L := hg.L_pos
  have hτ_pos : (0 : ℝ) < τMix := Nat.cast_pos.mpr hτ
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hM_le : (dasaQuota N : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (dasaQuota_le hN)
  have hinv_le : ((dasaQuota N : ℝ) ^ 2)⁻¹ ≤ 4 / (N : ℝ) ^ 2 := by
    have h2M : (N : ℝ) ≤ 2 * (dasaQuota N : ℝ) := by exact_mod_cast two_mul_dasaQuota_ge N
    have h1 : 1 ≤ (4 / (N : ℝ) ^ 2) * (dasaQuota N : ℝ) ^ 2 := by
      have hNsq : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
      have hnum : (N : ℝ) ^ 2 ≤ 4 * (dasaQuota N : ℝ) ^ 2 := by nlinarith
      have hdiv : (N : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ (4 * (dasaQuota N : ℝ) ^ 2) / (N : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hnum (le_of_lt hNsq)
      rw [div_self (ne_of_gt hNsq)] at hdiv
      linarith [show (4 * (dasaQuota N : ℝ) ^ 2) / (N : ℝ) ^ 2 =
        (4 / (N : ℝ) ^ 2) * (dasaQuota N : ℝ) ^ 2 by ring]
    have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ ((dasaQuota N : ℝ) ^ 2)⁻¹)
    have hMne : (dasaQuota N : ℝ) ^ 2 ≠ 0 := by
      have := dasaQuota_pos hN; positivity
    calc
      ((dasaQuota N : ℝ) ^ 2)⁻¹ = 1 * ((dasaQuota N : ℝ) ^ 2)⁻¹ := by ring
      _ ≤ (4 / (N : ℝ) ^ 2) * (dasaQuota N : ℝ) ^ 2 * ((dasaQuota N : ℝ) ^ 2)⁻¹ := hmul
      _ = (4 / (N : ℝ) ^ 2) * ((dasaQuota N : ℝ) ^ 2 * ((dasaQuota N : ℝ) ^ 2)⁻¹) := by ring
      _ = 4 / (N : ℝ) ^ 2 := by rw [mul_inv_cancel₀ hMne, mul_one]
  by_cases hact : dasaIndicator hN (dasaThreshold α N) (stalenessVec θ τ k) = 1
  · dsimp [Kbar2Act]
    rw [ite_eq_left hact, hS_eq]
    set S1 := ∑ i ∈ S, gbar (θ ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))
    set S2 := ∑ i ∈ S, g (θ ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))
      (o i ((k : ℤ) - (τ i k : ℤ)))
    have hS1_le : ‖S1‖ ^ 2 ≤ (N : ℝ) * L ^ 2 *
        ∑ i ∈ S, iterError θ θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2 := by
      calc
        ‖S1‖ ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S,
            ‖gbar (θ ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))‖ ^ 2 := sum_norm_sq_le S _
        _ ≤ (N : ℝ) * ∑ i ∈ S,
              (L * iterError θ θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ))) ^ 2 := by
            refine mul_le_mul (by rw [hS_card]; exact hM_le)
              (Finset.sum_le_sum fun i _ ↦ ?_)
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
            rw [show (k : ℤ) - (τ i k : ℤ) - (τMix : ℤ) =
              (k : ℤ) - (τMix : ℤ) - (τ i k : ℤ) by ring, iterError_def]
            have hl := hlip_gbar (θ ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ))) θStar
            rw [hroot, sub_zero] at hl
            exact sq_le_sq.mpr (by
              rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]; exact hl)
        _ = (N : ℝ) * L ^ 2 * ∑ i ∈ S,
              iterError θ θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2 := by
            simp_rw [mul_pow, ← Finset.mul_sum]; ring
    have hS2_le : ‖S2‖ ^ 2 ≤
        2 * (N : ℝ) * L ^ 2 * (∑ i ∈ S,
          iterError θ θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2) +
          2 * ‖∑ i ∈ S, g θStar (o i ((k : ℤ) - (τ i k : ℤ)))‖ ^ 2 := by
      have hsp : S2 = (∑ i ∈ S, (g (θ ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))
          (o i ((k : ℤ) - (τ i k : ℤ))) - g θStar (o i ((k : ℤ) - (τ i k : ℤ))))) +
          (∑ i ∈ S, g θStar (o i ((k : ℤ) - (τ i k : ℤ)))) := by
        dsimp [S2]; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by abel
      rw [hsp]
      have h2 := norm_add_two_sq_le
        (∑ i ∈ S, (g (θ ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))
          (o i ((k : ℤ) - (τ i k : ℤ))) - g θStar (o i ((k : ℤ) - (τ i k : ℤ)))))
        (∑ i ∈ S, g θStar (o i ((k : ℤ) - (τ i k : ℤ))))
      have hlip_s : ‖∑ i ∈ S, (g (θ ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))
          (o i ((k : ℤ) - (τ i k : ℤ))) - g θStar (o i ((k : ℤ) - (τ i k : ℤ))))‖ ^ 2 ≤
          (N : ℝ) * L ^ 2 * ∑ i ∈ S,
            iterError θ θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2 := by
        calc
          _ ≤ (S.card : ℝ) * ∑ i ∈ S,
                ‖g (θ ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))
                  (o i ((k : ℤ) - (τ i k : ℤ))) -
                  g θStar (o i ((k : ℤ) - (τ i k : ℤ)))‖ ^ 2 := sum_norm_sq_le S _
          _ ≤ (N : ℝ) * ∑ i ∈ S,
                (L * iterError θ θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ))) ^ 2 := by
              refine mul_le_mul (by rw [hS_card]; exact hM_le)
                (Finset.sum_le_sum fun i _ ↦ ?_)
                (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
              rw [show (k : ℤ) - (τ i k : ℤ) - (τMix : ℤ) =
                (k : ℤ) - (τMix : ℤ) - (τ i k : ℤ) by ring, iterError_def]
              have hl := hg.lip (θ ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ))) θStar
                (o i ((k : ℤ) - (τ i k : ℤ)))
              exact sq_le_sq.mpr (by
                rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]; exact hl)
          _ = (N : ℝ) * L ^ 2 * ∑ i ∈ S,
                iterError θ θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2 := by
              simp_rw [mul_pow, ← Finset.mul_sum]; ring
      linarith
    have hhat_eq : dasaHatDelay θ τ k = dHat := by
      dsimp [dHat]; rw [dasaHatDelay_def, hS_eq]
    have hanc_eq : ‖θ k - θ_anchor‖ ^ 2 =
        driftError θ k ((τMix : ℤ) + (dHat : ℤ)) ^ 2 := by
      dsimp [θ_anchor]; rw [dasaMixAnchor_def, hhat_eq, driftError_def]
      rw [show (k : ℤ) - (dHat : ℤ) - (τMix : ℤ) = (k : ℤ) - ((τMix : ℤ) + (dHat : ℤ)) by ring]
    have hsum_dG : ∑ i ∈ S, dasaDeltaG g gbar θ o τ τMix k i = S1 + (-S2) := by
      dsimp [S1, S2]; rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [dasaDeltaG_def, sub_eq_add_neg]
    have hnorm_sum : ‖((dasaQuota N : ℝ)⁻¹) • ∑ i ∈ S,
        dasaDeltaG g gbar θ o τ τMix k i‖ ^ 2 ≤
        (8 / (N : ℝ) ^ 2) * (‖S1‖ ^ 2 + ‖S2‖ ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast, mul_pow, inv_pow, hsum_dG]
      have h2 := norm_add_two_sq_le S1 (-S2); rw [norm_neg] at h2
      calc
        _ ≤ (4 / (N : ℝ) ^ 2) * (2 * (‖S1‖ ^ 2 + ‖S2‖ ^ 2)) :=
            mul_le_mul hinv_le h2 (sq_nonneg _) (by positivity)
        _ = _ := by ring
    have hneg_in : -⟪θ k - θ_anchor, ((dasaQuota N : ℝ)⁻¹) •
        ∑ i ∈ S, dasaDeltaG g gbar θ o τ τMix k i⟫_ℝ ≤
        (1 / (2 * α * (τMix : ℝ))) * driftError θ k ((τMix : ℤ) + (dHat : ℤ)) ^ 2 +
          (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) * ‖S1‖ ^ 2 +
          (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) * ‖S2‖ ^ 2 := by
      have hy_neg := young_inner_le (-(θ k - θ_anchor))
        (((dasaQuota N : ℝ)⁻¹) • ∑ i ∈ S, dasaDeltaG g gbar θ o τ τMix k i)
        (c := 1 / (α * (τMix : ℝ))) (by positivity)
      rw [inner_neg_left, norm_neg, hanc_eq] at hy_neg
      have hdiv : ‖((dasaQuota N : ℝ)⁻¹) • ∑ i ∈ S,
          dasaDeltaG g gbar θ o τ τMix k i‖ ^ 2 / (1 / (α * (τMix : ℝ))) ≤
          ((8 / (N : ℝ) ^ 2) * (‖S1‖ ^ 2 + ‖S2‖ ^ 2)) / (1 / (α * (τMix : ℝ))) :=
        div_le_div_of_nonneg_right hnorm_sum (by positivity)
      have hring : (1 / 2 : ℝ) * ((1 / (α * (τMix : ℝ))) *
          driftError θ k ((τMix : ℤ) + (dHat : ℤ)) ^ 2 +
          ((8 / (N : ℝ) ^ 2) * (‖S1‖ ^ 2 + ‖S2‖ ^ 2)) / (1 / (α * (τMix : ℝ)))) =
          (1 / (2 * α * (τMix : ℝ))) * driftError θ k ((τMix : ℤ) + (dHat : ℤ)) ^ 2 +
            (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) * ‖S1‖ ^ 2 +
            (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) * ‖S2‖ ^ 2 := by field_simp; ring
      linarith
    have hmul_w := mul_le_mul_of_nonneg_left hneg_in hwAct_nonneg
    have hw_root : wAct * (2 * ‖∑ i ∈ S, g θStar (o i ((k : ℤ) - (τ i k : ℤ)))‖ ^ 2) ≤
        2 * ‖∑ i ∈ S, g θStar (o i ((k : ℤ) - (τ i k : ℤ)))‖ ^ 2 :=
      mul_le_of_le_one_left (by positivity) hwAct_le
    have hS1_w : wAct * ‖S1‖ ^ 2 ≤ (N : ℝ) * L ^ 2 * ∑ i ∈ S,
        wAct * iterError θ θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hS1_le hwAct_nonneg
      have heq : wAct * ((N : ℝ) * L ^ 2 * ∑ i ∈ S,
          iterError θ θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2) =
          (N : ℝ) * L ^ 2 * ∑ i ∈ S,
            wAct * iterError θ θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2 := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith
    have hS2_w : wAct * ‖S2‖ ^ 2 ≤
        2 * (N : ℝ) * L ^ 2 * (∑ i ∈ S,
          wAct * iterError θ θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2) +
          2 * ‖∑ i ∈ S, g θStar (o i ((k : ℤ) - (τ i k : ℤ)))‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hS2_le hwAct_nonneg
      have heq : wAct * (2 * (N : ℝ) * L ^ 2 * (∑ i ∈ S,
          iterError θ θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2)) =
          2 * (N : ℝ) * L ^ 2 * (∑ i ∈ S,
            wAct * iterError θ θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2) := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith [show wAct * (2 * (N : ℝ) * L ^ 2 * (∑ i ∈ S,
        iterError θ θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2) +
        2 * ‖∑ i ∈ S, g θStar (o i ((k : ℤ) - (τ i k : ℤ)))‖ ^ 2) =
        wAct * (2 * (N : ℝ) * L ^ 2 * (∑ i ∈ S,
          iterError θ θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2)) +
          wAct * (2 * ‖∑ i ∈ S, g θStar (o i ((k : ℤ) - (τ i k : ℤ)))‖ ^ 2) by ring]
    have h1_c := mul_le_mul_of_nonneg_left hS1_w
      (show 0 ≤ 4 * α * (τMix : ℝ) / (N : ℝ) ^ 2 by positivity)
    have h2_c := mul_le_mul_of_nonneg_left hS2_w
      (show 0 ≤ 4 * α * (τMix : ℝ) / (N : ℝ) ^ 2 by positivity)
    linarith [show wAct * ((1 / (2 * α * (τMix : ℝ))) *
      driftError θ k ((τMix : ℤ) + (dHat : ℤ)) ^ 2 +
      (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) * ‖S1‖ ^ 2 +
      (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) * ‖S2‖ ^ 2) =
      (1 / (2 * α * (τMix : ℝ))) * (wAct * driftError θ k ((τMix : ℤ) + (dHat : ℤ)) ^ 2) +
        (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) * (wAct * ‖S1‖ ^ 2) +
        (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) * (wAct * ‖S2‖ ^ 2) by ring]
  · dsimp [Kbar2Act]; rw [ite_eq_right hact, mul_zero]
    have hsum_nn : 0 ≤ ∑ i ∈ S,
        wAct * iterError θ θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg hwAct_nonneg (sq_nonneg _)
    positivity

/-- Active-quorum mixing-anchor residual bound ($\bar{K}_{2,\mathrm{act}}$) under a fixed
active quorum $\mathcal{I}_m = S_m$ almost surely for $m \le k$, propagating `dasaNoiseConstant`
with its $1/N$-deflated stationary-point variance term. -/
theorem bound_Kbar2Act_fixed_quorum {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (gbar : E → E)
    (θStar : E) {L σ α : ℝ} {τMix : ℕ}
    (hg : IsLipschitzNoisyOperator g L σ)
    (hg_meas : Measurable (Function.uncurry g))
    (hlip_gbar : ∀ θ₁ θ₂ : E, ‖gbar θ₁ - gbar θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hroot : gbar θStar = 0)
    (hroot_norm : ‖θStar‖ ≤ σ)
    (hL_ge1 : 1 ≤ L) (hσ_ge1 : 1 ≤ σ) (hα₀ : 0 < α) (hαN : α * (N : ℝ) ≤ 1) (hτ : 1 ≤ τMix)
    (hα_small : 768 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 ≤ 1)
    (hα_past : 25 * α * L ^ 2 * (τMix : ℝ) ≤ 1 / 4)
    {o : Fin N → ℤ → Ω → 𝒪} {ℱ : Fin N → Filtration ℕ mΩ} {κ : Fin N → Kernel 𝒪 𝒪}
    [∀ i, IsMarkovKernel (κ i)]
    (hobs : IsDasaMarkovObservations P g gbar o ℱ κ α σ τMix)
    (τ : Fin N → ℕ → ℕ) (θ₀ : Ω → E)
    (hθ0_meas : StronglyMeasurable[jointFiltration ℱ 0] θ₀)
    (hinit_norm : ∀ ω, ‖θ₀ ω‖ ≤ σ)
    (k : ℕ)
    (hS_all : ∀ m ≤ k, ∃ S : Finset (Fin N), ∀ᵐ ω ∂P,
      dasaActiveSet N (stalenessVec
        (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) τ m) = S)
    (wAct : Ω → ℝ) (hwAct_meas : Measurable[jointFiltration ℱ k] wAct)
    (hwAct_nonneg : ∀ ω, 0 ≤ wAct ω) (hwAct_le : ∀ ω, wAct ω ≤ 1)
    (hwAct_zero : ∀ ω, dasaIndicator hN (dasaThreshold α N)
      (stalenessVec (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) τ k) ≠ 1 →
      wAct ω = 0) :
    let θ := fun ω ↦ dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)
    let θ_anchor : Ω → E := fun ω ↦ θ ω (dasaMixAnchor (θ ω) τ τMix k)
    let Kbar2Act : Ω → ℝ := fun ω ↦
      if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 then
        -⟪θ ω k - θ_anchor ω, ((dasaQuota N : ℝ)⁻¹) •
          ∑ i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k),
            dasaDeltaG g gbar (θ ω) (fun l j ↦ o l j ω) τ τMix k i⟫_ℝ else 0
    Integrable (fun ω ↦ wAct ω * Kbar2Act ω) P ∧
    ∫ ω, wAct ω * Kbar2Act ω ∂P ≤
      256 * α * (τMix : ℝ) * L ^ 2 *
        (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
        350 * α * (τMix : ℝ) * dasaNoiseConstant L σ α N := by
  intro θ θ_anchor Kbar2Act
  obtain ⟨S, hS_k⟩ := hS_all k le_rfl
  obtain ⟨ω₀, hω₀⟩ := hS_k.exists
  have hS_card : S.card = dasaQuota N := by rw [← hω₀, card_dasaActiveSet hN]
  have hL : 0 < L := by linarith
  have hL_sq_ge1 : 1 ≤ L ^ 2 := one_le_pow₀ hL_ge1
  have hσ_sq_ge1 : 1 ≤ σ ^ 2 := one_le_pow₀ hσ_ge1
  have hτ_pos : (0 : ℝ) < τMix := Nat.cast_pos.mpr hτ
  have hτ_ge1 : (1 : ℝ) ≤ τMix := Nat.one_le_cast.mpr hτ
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hD_nonneg : 0 ≤ dasaNoiseConstant L σ α N := dasaNoiseConstant_nonneg L σ α N
  have hM_le : (dasaQuota N : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (dasaQuota_le hN)
  have hα₁ : α ≤ 1 := by
    have : α * 1 ≤ α * (N : ℝ) := mul_le_mul_of_nonneg_left (Nat.one_le_cast.mpr hN) (le_of_lt hα₀)
    linarith
  have ho_meas := ho_jointFiltration_measurable hobs
  have hm_k : jointFiltration ℱ k ≤ mΩ := (jointFiltration ℱ).le k
  have hwAct_aem : AEStronglyMeasurable wAct P :=
    (hwAct_meas.mono hm_k le_rfl).aestronglyMeasurable
  have hwAct_bdd : ∀ᵐ ω ∂P, ‖wAct ω‖ ≤ 1 := Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (hwAct_nonneg ω)]; exact hwAct_le ω
  have hwAct_stale_i : ∀ i ∈ S, ∀ᵐ ω ∂P, 0 < wAct ω →
      driftError (θ ω) k (τ i k) ≤ dasaThreshold α N := by
    intro i hi
    filter_upwards [hS_k] with ω hSω hwpos
    have hact : dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 := by
      by_contra hne
      have : wAct ω = 0 := hwAct_zero ω hne
      linarith
    have hst := staleness_le_threshold_of_mem_activeSet hN (θ ω) τ α k hact (by rwa [hSω])
    simpa [stalenessVec_apply, driftError_def, norm_sub_rev] using hst
  let dHat : ℕ := S.sup (fun i ↦ τ i k)
  have hwAct_stale_hat : ∀ᵐ ω ∂P, 0 < wAct ω →
      driftError (θ ω) k dHat ≤ dasaThreshold α N := by
    filter_upwards [hS_k] with ω hSω hwpos
    have hact : dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 := by
      by_contra hne
      have : wAct ω = 0 := hwAct_zero ω hne
      linarith
    have hneS : S.Nonempty := Finset.card_pos.mp (by rw [hS_card]; exact dasaQuota_pos hN)
    obtain ⟨i₀, hi₀, hsup⟩ := Finset.exists_mem_eq_sup S hneS (fun j ↦ τ j k)
    change driftError (θ ω) k dHat ≤ _
    dsimp [dHat]; rw [hsup]
    have hst := staleness_le_threshold_of_mem_activeSet hN (θ ω) τ α k hact (by rwa [hSω])
    simpa [stalenessVec_apply, driftError_def, norm_sub_rev] using hst
  have hgrp_i : ∀ i ∈ S,
      ∫ ω, wAct ω * iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2 ∂P ≤
        3 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
          36 * dasaDriftConstant L σ α N τMix + 4 * dasaThreshold α N ^ 2 := by
    intro i hi
    have h := bounds_grouped_fixed_quorum_det P hN g gbar θStar hg hg_meas hroot hobs
      hroot_norm hL_ge1 hα₀ hα₁ hα_small hα_past τ θ₀ hθ0_meas hinit_norm k (τ i k)
      wAct hwAct_meas hwAct_nonneg hwAct_le (hwAct_stale_i i hi) hS_all
    exact h.2.2
  have hgrp_hat := bounds_grouped_fixed_quorum_det P hN g gbar θStar hg hg_meas hroot hobs
    hroot_norm hL_ge1 hα₀ hα₁ hα_small hα_past τ θ₀ hθ0_meas hinit_norm k dHat
    wAct hwAct_meas hwAct_nonneg hwAct_le hwAct_stale_hat hS_all
  have hKbar2_base := bound_psi_k_Kbar2_weighted P hN g gbar θStar hg hg_meas hlip_gbar hroot
    hroot_norm hL_ge1 hσ_ge1 hα₀ hαN hτ hα_small hα_past hobs τ θ₀ hθ0_meas hinit_norm k
    wAct hwAct_meas hwAct_nonneg hwAct_le
  refine ⟨hKbar2_base.1.bdd_mul hwAct_aem hwAct_bdd, ?_⟩
  have hae_pt : (fun ω ↦ wAct ω * Kbar2Act ω) ≤ᵐ[P] fun ω ↦
      (1 / (2 * α * (τMix : ℝ))) * (wAct ω * driftError (θ ω) k ((τMix : ℤ) + (dHat : ℤ)) ^ 2) +
        (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) *
          ((N : ℝ) * L ^ 2 * ∑ i ∈ S,
            wAct ω * iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2) +
        (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) *
          (2 * (N : ℝ) * L ^ 2 * (∑ i ∈ S,
            wAct ω * iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2) +
            2 * ‖∑ i ∈ S, g θStar (o i ((k : ℤ) - (τ i k : ℤ)) ω)‖ ^ 2) := by
    filter_upwards [hS_k] with ω hSω
    exact bound_Kbar2Act_pt hN g gbar θStar hg hlip_gbar hroot hα₀ hτ
      (fun i j ↦ o i j ω) τ (θ₀ ω) k S hS_card (wAct ω) (hwAct_nonneg ω) (hwAct_le ω) hSω
  have hint_hat : Integrable
      (fun ω ↦ driftError (θ ω) k ((τMix : ℤ) + (dHat : ℤ)) ^ 2) P := by
    simp_rw [driftError_def]
    exact integrable_dasaIterate_diff_sq (P := P) hN hg hg_meas (le_of_lt hα₀) o ℱ ho_meas
      τ θ₀ θStar hθ0_meas hroot_norm hinit_norm (k : ℤ) ((k : ℤ) - ((τMix : ℤ) + (dHat : ℤ)))
  have hint_sub_i : ∀ i : Fin N, Integrable
      (fun ω ↦ iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2) P := by
    intro i; simp_rw [iterError_def]
    exact integrable_dasaIterate_sub_sq (P := P) hN hg hg_meas (le_of_lt hα₀) o ℱ ho_meas
      τ θ₀ θStar hθ0_meas hroot_norm hinit_norm ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ))
  have hsum_sub_int : Integrable (fun ω ↦ ∑ i ∈ S,
      wAct ω * iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2) P ∧
      ∫ ω, ∑ i ∈ S, wAct ω * iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2 ∂P =
        ∑ i ∈ S, ∫ ω, wAct ω *
          iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2 ∂P := by
    have h : ∀ s : Finset (Fin N),
        Integrable (fun ω ↦ ∑ i ∈ s,
          wAct ω * iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2) P ∧
        ∫ ω, ∑ i ∈ s, wAct ω * iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2 ∂P =
          ∑ i ∈ s, ∫ ω, wAct ω *
            iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2 ∂P := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        have ha_i := (hint_sub_i a).bdd_mul hwAct_aem hwAct_bdd
        exact ⟨ha_i.add ih.1, by rw [integral_add ha_i ih.1, ih.2]⟩
    exact h S
  have hint_root_S : Integrable
      (fun ω ↦ ‖∑ i ∈ S, g θStar (o i ((k : ℤ) - (τ i k : ℤ)) ω)‖ ^ 2) P := by
    have hm_S : AEStronglyMeasurable
        (fun ω ↦ ∑ i ∈ S, g θStar (o i ((k : ℤ) - (τ i k : ℤ)) ω)) P := by
      refine Finset.aestronglyMeasurable_fun_sum S fun i _ ↦ ?_
      have ho_i := Measurable.mono (ho_meas i ((k : ℤ) - (τ i k : ℤ)))
        ((jointFiltration ℱ).le _) le_rfl
      exact (hg_meas.comp (measurable_const.prodMk ho_i)).aestronglyMeasurable
    refine integrable_sq_of_norm_le hm_S (C := (N : ℝ) * (2 * L * σ)) (by positivity) fun ω ↦ ?_
    have hL_nn : 0 ≤ L := le_of_lt hg.L_pos
    have hσ_nn : 0 ≤ σ := le_trans zero_le_one hg.sigma_ge_one
    calc
      _ ≤ ∑ i ∈ S, ‖g θStar (o i ((k : ℤ) - (τ i k : ℤ)) ω)‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ S, (2 * L * σ) := Finset.sum_le_sum fun i _ ↦ by
          have hb := hg.norm_le θStar (o i ((k : ℤ) - (τ i k : ℤ)) ω); nlinarith
      _ ≤ (N : ℝ) * (2 * L * σ) := by
          rw [Finset.sum_const, hS_card, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hM_le (by positivity)
  have hroot_S_le : ∫ ω, ‖∑ i ∈ S, g θStar (o i ((k : ℤ) - (τ i k : ℤ)) ω)‖ ^ 2 ∂P ≤
      (N : ℝ) ^ 2 * (4 * L ^ 2 * σ ^ 2 / (N : ℝ) + 4 * α ^ 4 * σ ^ 2) := by
    have h := fixed_quorum_root_noise_integral_le P hN hg hg_meas hroot hobs hroot_norm S hS_card
      (fun i ↦ (k : ℤ) - (τ i k : ℤ))
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h
    have h12 : (48 * L ^ 2 * σ ^ 2 / (N : ℝ) + 48 * α ^ 4 * σ ^ 2) * (N : ℝ) ^ 2 =
        12 * ((N : ℝ) ^ 2 * (4 * L ^ 2 * σ ^ 2 / (N : ℝ) + 4 * α ^ 4 * σ ^ 2)) := by ring
    linarith only [h, h12]
  have hint_rhs : Integrable (fun ω ↦
      (1 / (2 * α * (τMix : ℝ))) * (wAct ω * driftError (θ ω) k ((τMix : ℤ) + (dHat : ℤ)) ^ 2) +
        (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) *
          ((N : ℝ) * L ^ 2 * ∑ i ∈ S,
            wAct ω * iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2) +
        (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) *
          (2 * (N : ℝ) * L ^ 2 * (∑ i ∈ S,
            wAct ω * iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2) +
            2 * ‖∑ i ∈ S, g θStar (o i ((k : ℤ) - (τ i k : ℤ)) ω)‖ ^ 2)) P :=
    (((hint_hat.bdd_mul hwAct_aem hwAct_bdd).const_mul _).add
      ((hsum_sub_int.1.const_mul _).const_mul _)).add
      (((hsum_sub_int.1.const_mul _).add (hint_root_S.const_mul _)).const_mul _)
  have hmono_int := integral_mono_ae (hKbar2_base.1.bdd_mul hwAct_aem hwAct_bdd) hint_rhs hae_pt
  have h12_int : Integrable (fun ω ↦
      (1 / (2 * α * (τMix : ℝ))) * (wAct ω * driftError (θ ω) k ((τMix : ℤ) + (dHat : ℤ)) ^ 2) +
        (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) *
          ((N : ℝ) * L ^ 2 * ∑ i ∈ S,
            wAct ω * iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2)) P :=
    ((hint_hat.bdd_mul hwAct_aem hwAct_bdd).const_mul _).add
      ((hsum_sub_int.1.const_mul _).const_mul _)
  have h3_int : Integrable (fun ω ↦
      (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) *
        (2 * (N : ℝ) * L ^ 2 * (∑ i ∈ S,
          wAct ω * iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2) +
          2 * ‖∑ i ∈ S, g θStar (o i ((k : ℤ) - (τ i k : ℤ)) ω)‖ ^ 2)) P :=
    ((hsum_sub_int.1.const_mul _).add (hint_root_S.const_mul _)).const_mul _
  rw [integral_add h12_int h3_int,
    integral_add ((hint_hat.bdd_mul hwAct_aem hwAct_bdd).const_mul _)
      ((hsum_sub_int.1.const_mul _).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_add (hsum_sub_int.1.const_mul _) (hint_root_S.const_mul _),
    integral_const_mul, integral_const_mul, hsum_sub_int.2] at hmono_int
  have hcurr_nn : 0 ≤ ∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P :=
    integral_nonneg fun ω ↦ mul_nonneg (hwAct_nonneg ω) (sq_nonneg _)
  have hsum_S_le : ∑ i ∈ S, ∫ ω, wAct ω *
      iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2 ∂P ≤
      (N : ℝ) * (3 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
        36 * dasaDriftConstant L σ α N τMix + 4 * dasaThreshold α N ^ 2) := by
    calc
      _ ≤ ∑ _i ∈ S, (3 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
            36 * dasaDriftConstant L σ α N τMix + 4 * dasaThreshold α N ^ 2) :=
          Finset.sum_le_sum fun i hi ↦ hgrp_i i hi
      _ = (S.card : ℝ) * (3 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
            36 * dasaDriftConstant L σ α N τMix + 4 * dasaThreshold α N ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (3 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
            36 * dasaDriftConstant L σ α N τMix + 4 * dasaThreshold α N ^ 2) := by
          have hnn : 0 ≤ 3 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
              36 * dasaDriftConstant L σ α N τMix + 4 * dasaThreshold α N ^ 2 := by
            have := dasaDriftConstant_nonneg L σ α N τMix; positivity
          exact mul_le_mul_of_nonneg_right (by rw [hS_card]; exact hM_le) hnn
  have heps_div_le : (1 / (α * (τMix : ℝ))) * dasaThreshold α N ^ 2 ≤
      3 * α * (τMix : ℝ) * dasaNoiseConstant L σ α N := by
    have heps := dasaThreshold_sq_le (le_of_lt hα₀) hN
    have h1 : (1 / (α * (τMix : ℝ))) * dasaThreshold α N ^ 2 ≤
        α ^ 2 + 2 * α / (N : ℝ) := by
      calc
        _ ≤ (1 / (α * (τMix : ℝ))) * (α ^ 3 + 2 * α ^ 2 / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left heps (by positivity)
        _ = (α ^ 2 + 2 * α / (N : ℝ)) / (τMix : ℝ) := by field_simp
        _ ≤ (α ^ 2 + 2 * α / (N : ℝ)) / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one hτ_ge1
        _ = α ^ 2 + 2 * α / (N : ℝ) := by ring
    have ha : α ^ 2 ≤ α * (L ^ 2 * σ ^ 2 / (N : ℝ)) := by
      have hα_le_N : α ≤ 1 / (N : ℝ) := (le_div_iff₀ hN_pos).mpr hαN
      have h1LS : (1 : ℝ) ≤ L ^ 2 * σ ^ 2 := one_le_mul_of_one_le_of_one_le hL_sq_ge1 hσ_sq_ge1
      calc
        α ^ 2 = α * α := sq α
        _ ≤ α * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_left hα_le_N (le_of_lt hα₀)
        _ ≤ α * (L ^ 2 * σ ^ 2 / (N : ℝ)) := by gcongr
    have hb : 2 * α / (N : ℝ) ≤ 2 * α * (L ^ 2 * σ ^ 2 / (N : ℝ)) := by
      have h1LS : (1 : ℝ) ≤ L ^ 2 * σ ^ 2 := one_le_mul_of_one_le_of_one_le hL_sq_ge1 hσ_sq_ge1
      have hnum : 2 * α ≤ 2 * α * (L ^ 2 * σ ^ 2) := by
        have := mul_le_mul_of_nonneg_left h1LS (show 0 ≤ 2 * α by positivity)
        linarith
      calc
        2 * α / (N : ℝ) ≤ (2 * α * (L ^ 2 * σ ^ 2)) / (N : ℝ) :=
            div_le_div_of_nonneg_right hnum (le_of_lt hN_pos)
        _ = 2 * α * (L ^ 2 * σ ^ 2 / (N : ℝ)) := by ring
    have hc : 3 * α * (L ^ 2 * σ ^ 2 / (N : ℝ)) ≤
        3 * α * (τMix : ℝ) * dasaNoiseConstant L σ α N := by
      have hD_ge0 : L ^ 2 * σ ^ 2 / (N : ℝ) ≤ dasaNoiseConstant L σ α N := by
        rw [dasaNoiseConstant_def]
        have hpos1 : 0 ≤ 48 * α ^ 4 * σ ^ 2 + 12 * L ^ 2 * dasaThreshold α N ^ 2 := by positivity
        have hpos2 : 0 ≤ L ^ 2 * σ ^ 2 / (N : ℝ) := by positivity
        have h48 : 48 * L ^ 2 * σ ^ 2 / (N : ℝ) = 48 * (L ^ 2 * σ ^ 2 / (N : ℝ)) := by ring
        linarith
      calc
        3 * α * (L ^ 2 * σ ^ 2 / (N : ℝ))
            = (3 * α * (L ^ 2 * σ ^ 2 / (N : ℝ))) * 1 := by ring
        _ ≤ (3 * α * (L ^ 2 * σ ^ 2 / (N : ℝ))) * (τMix : ℝ) :=
            mul_le_mul_of_nonneg_left hτ_ge1 (by positivity)
        _ ≤ 3 * α * (τMix : ℝ) * dasaNoiseConstant L σ α N := by
            nlinarith [show 0 ≤ α * (τMix : ℝ) by positivity]
    linarith
  have h36B_L2 : L ^ 2 * (36 * dasaDriftConstant L σ α N τMix + 4 * dasaThreshold α N ^ 2) ≤
      (3 / 2 : ℝ) * dasaNoiseConstant L σ α N := by
    have hB_le : 36 * L ^ 2 * dasaDriftConstant L σ α N τMix ≤
        (7 / 6 : ℝ) * dasaNoiseConstant L σ α N := by
      rw [dasaDriftConstant_def]
      have h1' : 36 * (24 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2) ≤ 7 / 6 := by linarith
      have hm := mul_le_mul_of_nonneg_right h1' hD_nonneg
      linarith [show 36 * L ^ 2 * (24 * α ^ 2 * (τMix : ℝ) ^ 2 * dasaNoiseConstant L σ α N) =
        36 * (24 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2) * dasaNoiseConstant L σ α N by ring]
    have h4L : 4 * L ^ 2 * dasaThreshold α N ^ 2 ≤ (1 / 3 : ℝ) * dasaNoiseConstant L σ α N := by
      rw [dasaNoiseConstant_def]
      have : 0 ≤ 48 * L ^ 2 * σ ^ 2 / (N : ℝ) + 48 * α ^ 4 * σ ^ 2 := by positivity
      linarith
    linarith [show L ^ 2 * (36 * dasaDriftConstant L σ α N τMix + 4 * dasaThreshold α N ^ 2) =
      36 * L ^ 2 * dasaDriftConstant L σ α N τMix + 4 * L ^ 2 * dasaThreshold α N ^ 2 by ring]
  have hroot_D : 2 * ((N : ℝ) ^ 2 * (4 * L ^ 2 * σ ^ 2 / (N : ℝ) + 4 * α ^ 4 * σ ^ 2)) ≤
      (1 / 6 : ℝ) * (N : ℝ) ^ 2 * dasaNoiseConstant L σ α N := by
    rw [dasaNoiseConstant_def]
    have : 0 ≤ (N : ℝ) ^ 2 * (L ^ 2 * dasaThreshold α N ^ 2) := by positivity
    have hring : 2 * ((N : ℝ) ^ 2 * (4 * L ^ 2 * σ ^ 2 / (N : ℝ) + 4 * α ^ 4 * σ ^ 2)) =
        (1 / 6 : ℝ) * (N : ℝ) ^ 2 * (48 * L ^ 2 * σ ^ 2 / (N : ℝ) + 48 * α ^ 4 * σ ^ 2) := by ring
    linarith
  have hanc_term : (1 / (2 * α * (τMix : ℝ))) *
      (∫ ω, wAct ω * driftError (θ ω) k ((τMix : ℤ) + (dHat : ℤ)) ^ 2 ∂P) ≤
      192 * α * (τMix : ℝ) * L ^ 2 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
        219 * α * (τMix : ℝ) * dasaNoiseConstant L σ α N := by
    have h1 := mul_le_mul_of_nonneg_left hgrp_hat.2.1
      (show 0 ≤ 1 / (2 * α * (τMix : ℝ)) by positivity)
    have hring : (1 / (2 * α * (τMix : ℝ))) *
        (384 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
          (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
          18 * dasaDriftConstant L σ α N τMix + 2 * dasaThreshold α N ^ 2) =
        192 * α * (τMix : ℝ) * L ^ 2 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
          216 * α * (τMix : ℝ) * dasaNoiseConstant L σ α N +
          (1 / (α * (τMix : ℝ))) * dasaThreshold α N ^ 2 := by
      rw [dasaDriftConstant_def]; field_simp; ring
    linarith
  have hS_term : (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) *
      ((N : ℝ) * L ^ 2 * ∑ i ∈ S, ∫ ω, wAct ω *
        iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2 ∂P) +
      (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) *
        (2 * (N : ℝ) * L ^ 2 * (∑ i ∈ S, ∫ ω, wAct ω *
          iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2 ∂P) +
          2 * ∫ ω, ‖∑ i ∈ S, g θStar (o i ((k : ℤ) - (τ i k : ℤ)) ω)‖ ^ 2 ∂P) ≤
      36 * α * (τMix : ℝ) * L ^ 2 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
        19 * α * (τMix : ℝ) * dasaNoiseConstant L σ α N := by
    have hm1 := mul_le_mul_of_nonneg_left hsum_S_le
      (show 0 ≤ 4 * α * (τMix : ℝ) / (N : ℝ) ^ 2 * ((N : ℝ) * L ^ 2) by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hsum_S_le
      (show 0 ≤ 4 * α * (τMix : ℝ) / (N : ℝ) ^ 2 * (2 * (N : ℝ) * L ^ 2) by positivity)
    have hm3 := mul_le_mul_of_nonneg_left hroot_S_le
      (show 0 ≤ 4 * α * (τMix : ℝ) / (N : ℝ) ^ 2 * 2 by positivity)
    have hring_s : (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) * ((N : ℝ) * L ^ 2 * ((N : ℝ) *
        (3 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
          36 * dasaDriftConstant L σ α N τMix + 4 * dasaThreshold α N ^ 2))) +
        (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) * (2 * (N : ℝ) * L ^ 2 * ((N : ℝ) *
          (3 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
            36 * dasaDriftConstant L σ α N τMix + 4 * dasaThreshold α N ^ 2)) +
          (1 / 6 : ℝ) * (N : ℝ) ^ 2 * dasaNoiseConstant L σ α N) =
        36 * α * (τMix : ℝ) * L ^ 2 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
          12 * α * (τMix : ℝ) * (L ^ 2 * (36 * dasaDriftConstant L σ α N τMix +
            4 * dasaThreshold α N ^ 2)) +
          (2 / 3 : ℝ) * α * (τMix : ℝ) * dasaNoiseConstant L σ α N := by
      field_simp; ring
    have hm4 := mul_le_mul_of_nonneg_left h36B_L2 (show 0 ≤ 12 * α * (τMix : ℝ) by positivity)
    have hm3' := mul_le_mul_of_nonneg_left hroot_D
      (show 0 ≤ 4 * α * (τMix : ℝ) / (N : ℝ) ^ 2 by positivity)
    have hd1 : (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) * ((N : ℝ) * L ^ 2 * ∑ i ∈ S, ∫ ω, wAct ω *
          iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2 ∂P) =
        (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) * ((N : ℝ) * L ^ 2) * ∑ i ∈ S, ∫ ω, wAct ω *
          iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2 ∂P := by ring
    have hd2 : (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) *
          (2 * (N : ℝ) * L ^ 2 * (∑ i ∈ S, ∫ ω, wAct ω *
            iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2 ∂P) +
            2 * ∫ ω, ‖∑ i ∈ S, g θStar (o i ((k : ℤ) - (τ i k : ℤ)) ω)‖ ^ 2 ∂P) =
        (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) * (2 * (N : ℝ) * L ^ 2) * (∑ i ∈ S, ∫ ω, wAct ω *
          iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2 ∂P) +
        (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) * 2 *
          ∫ ω, ‖∑ i ∈ S, g θStar (o i ((k : ℤ) - (τ i k : ℤ)) ω)‖ ^ 2 ∂P := by ring
    have hd3 : (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2 * 2) *
          ((N : ℝ) ^ 2 * (4 * L ^ 2 * σ ^ 2 / (N : ℝ) + 4 * α ^ 4 * σ ^ 2)) =
        (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) *
          (2 * ((N : ℝ) ^ 2 * (4 * L ^ 2 * σ ^ 2 / (N : ℝ) + 4 * α ^ 4 * σ ^ 2))) := by ring
    have hD_nn' : 0 ≤ α * (τMix : ℝ) * dasaNoiseConstant L σ α N := by positivity
    have hd4 : 12 * α * (τMix : ℝ) * (3 / 2 * dasaNoiseConstant L σ α N) +
        (2 / 3 : ℝ) * α * (τMix : ℝ) * dasaNoiseConstant L σ α N =
        (56 / 3 : ℝ) * (α * (τMix : ℝ) * dasaNoiseConstant L σ α N) := by ring
    have hd5 : 19 * α * (τMix : ℝ) * dasaNoiseConstant L σ α N =
        19 * (α * (τMix : ℝ) * dasaNoiseConstant L σ α N) := by ring
    linarith only [hm1, hm2, hm3, hm3', hm4, hring_s, hd1, hd2, hd3, hd4, hd5, hD_nn']
  have hcurr_nn : 0 ≤ ∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P :=
    integral_nonneg fun ω ↦ mul_nonneg (hwAct_nonneg ω) (sq_nonneg _)
  have hL2_curr_nn : 0 ≤ α * (τMix : ℝ) * L ^ 2 *
      (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) :=
    mul_nonneg (by positivity) hcurr_nn
  have hD_nn : 0 ≤ α * (τMix : ℝ) * dasaNoiseConstant L σ α N := by positivity
  have hKbar2_eq : ∫ ω, wAct ω * Kbar2Act ω ∂P =
      ∫ x, wAct x *
        if dasaIndicator hN (dasaThreshold α N)
            (stalenessVec
              ((fun ω ↦ dasaIterate hN g α (fun l j ↦ o l j ω) τ (θ₀ ω)) x) τ k) = 1 then
          -⟪(fun ω ↦ dasaIterate hN g α (fun l j ↦ o l j ω) τ (θ₀ ω)) x k -
              (fun ω ↦ (fun ω ↦ dasaIterate hN g α (fun l j ↦ o l j ω) τ (θ₀ ω)) ω
                (dasaMixAnchor
                  ((fun ω ↦ dasaIterate hN g α (fun l j ↦ o l j ω) τ (θ₀ ω)) ω)
                  τ τMix k)) x,
            ((dasaQuota N : ℝ)⁻¹) •
              ∑ i ∈ dasaActiveSet N
                (stalenessVec
                  ((fun ω ↦ dasaIterate hN g α (fun l j ↦ o l j ω) τ (θ₀ ω)) x) τ k),
                dasaDeltaG g gbar ((fun ω ↦ dasaIterate hN g α (fun l j ↦ o l j ω) τ (θ₀ ω)) x)
                  (fun l j ↦ o l j x) τ τMix k i⟫_ℝ
        else 0 ∂P := rfl
  rw [hKbar2_eq]
  linarith only [hmono_int, hanc_term, hS_term, hL2_curr_nn, hD_nn]

end Papers.arxiv_2403_17247
