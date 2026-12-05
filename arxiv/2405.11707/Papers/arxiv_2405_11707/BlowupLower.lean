module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang-kun Shao, Nan-jing Huang, Donal
   O'Regan, "Blowup time and blowup rate for a pseudo-parabolic equation with singular
   potential", arXiv:2405.11707, https://arxiv.org/abs/2405.11707. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2405_11707.BlowupConstants

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Blowup Time and Blowup Rate Lower Bounds (Theorem 3.2)

This module formalizes Theorem 3.2 (`\label{xiajie}`) of Shao, Huang, and O'Regan
(`arXiv:2405.11707`): if a weak solution $u$ on $[0, T)$ ($T > 0$) blows up in finite time
$T$ in the sense that
$$\lim_{t \to T^-} \left(\int_\Omega |x|^{-s} u^2\,dx + \|\nabla u\|_2^2\right) = \infty,$$
then:
1. $T \ge \frac{1}{C_*^p (p - 2)} \left(\int_\Omega \frac{u_0^2}{|x|^s}\,dx +
   \|\nabla u_0\|_2^2\right)^{\frac{2 - p}{2}}$ (`\label{xiajie}`),
2. $\int_\Omega \frac{u(t)^2}{|x|^s}\,dx + \|\nabla u(t)\|_2^2 \ge
   \frac{1}{C_*^{2p/(p-2)} (p - 2)^{2/(p-2)}} (T - t)^{-\frac{2}{p - 2}}$ for every
   $t \in [0, T)$ (`\label{lorate}`).

## Main declarations

* `Papers.«arxiv-2405.11707».blowup_lower_bounds`: Theorem 3.2 (`\label{xiajie}`).

## Source correspondence

* `main.tex`: Section 3, Theorem 3.2 (`\label{xiajie}`,
  `\label{lorate}`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_11707

open MeasureTheory Set TopologicalSpace Filter
open scoped Distributions ENNReal NNReal InnerProductSpace Topology

section LowerBounds

variable {n : ℕ} {Ω : Opens (Space n)}

private lemma continuous_gradNorm_lower : Continuous (gradNorm : H10 Ω → ℝ) := by
  refine (continuous_norm.comp
    (TauCeti.W1p.gradientL.continuous.comp continuous_subtype_val)).congr fun φ ↦ ?_
  simp [gradNorm, TauCeti.W1p.gradientL_apply]

private lemma halfEnergy_virial_upper (hn : 2 < n)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    {s p : ℝ} (hp_gt : 2 < p) (hp_lt : p < 2 * (n : ℝ) / ((n : ℝ) - 2))
    (φ : H10 Ω) :
    -nehariI p φ ≤ (2 ^ (p / 2) * sobolevConst Ω p ^ p) * (halfEnergyNorm s φ) ^ (p / 2) := by
  have hp0 : 0 < p := by linarith
  have hsob := lpNorm_le_sobolevConst_mul_gradNorm hn hΩ_bdd hp_gt hp_lt φ
  have hpow_sob : lpNorm p φ ^ p ≤ (sobolevConst Ω p * gradNorm φ) ^ p :=
    Real.rpow_le_rpow (lpNorm_nonneg p φ) hsob hp0.le
  have hgrad_le_2H : gradNorm φ ^ 2 ≤ 2 * halfEnergyNorm s φ := by
    dsimp [halfEnergyNorm]; linarith [weightedL2Integral_nonneg s φ]
  have hC_nonneg : 0 ≤ sobolevConst Ω p := Real.sInf_nonneg fun C hC ↦ hC.1
  rw [Real.mul_rpow hC_nonneg (gradNorm_nonneg _)] at hpow_sob
  have hgrad_p : gradNorm φ ^ p ≤ (2 * halfEnergyNorm s φ) ^ (p / 2) := by
    have heq : gradNorm φ ^ p = (gradNorm φ ^ 2) ^ (p / 2) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (gradNorm_nonneg _)]
      congr 1; ring
    rw [heq]
    exact Real.rpow_le_rpow (sq_nonneg _) hgrad_le_2H (by positivity)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (halfEnergyNorm_nonneg s φ)] at hgrad_p
  have h1 : lpNorm p φ ^ p ≤
      (2 ^ (p / 2) * sobolevConst Ω p ^ p) * (halfEnergyNorm s φ) ^ (p / 2) := by
    calc lpNorm p φ ^ p ≤ sobolevConst Ω p ^ p * gradNorm φ ^ p := hpow_sob
      _ ≤ sobolevConst Ω p ^ p * (2 ^ (p / 2) * (halfEnergyNorm s φ) ^ (p / 2)) :=
          mul_le_mul_of_nonneg_left hgrad_p (Real.rpow_nonneg hC_nonneg _)
      _ = (2 ^ (p / 2) * sobolevConst Ω p ^ p) * (halfEnergyNorm s φ) ^ (p / 2) := by ring
  dsimp [nehariI]
  linarith [sq_nonneg (gradNorm φ)]

private lemma halfEnergyNorm_pos_of_blowup
    (hn : 2 < n) (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    {s p T : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2)
    (hp_gt : 2 < p) (hp_lt : p < 2 * (n : ℝ) / ((n : ℝ) - 2))
    {u₀ : H10 Ω} {u u_t : ℝ → H10 Ω}
    (hu : IsWeakSolution s p T u₀ u u_t)
    (hblowup : Tendsto (fun t ↦ weightedL2Integral s (u t) + gradNorm (u t) ^ 2) (𝓝[<] T) atTop) :
    ∀ t ∈ Ico 0 T, 0 < halfEnergyNorm s (u t) := by
  let H : ℝ → ℝ := fun t ↦ halfEnergyNorm s (u t)
  let K : ℝ := 2 ^ (p / 2) * sobolevConst Ω p ^ p
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hC_nonneg : 0 ≤ sobolevConst Ω p := Real.sInf_nonneg fun C hC ↦ hC.1
  have hH_tendsto : Tendsto H (𝓝[<] T) atTop := by
    have h1 : H = fun t ↦ (1 / 2 : ℝ) * (weightedL2Integral s (u t) + gradNorm (u t) ^ 2) := by
      ext t; dsimp [H, halfEnergyNorm]
    rw [h1]
    exact hblowup.const_mul_atTop (by norm_num)
  have hH_cont : ∀ b ∈ Ioo 0 T, ContinuousOn H (Icc 0 b) := fun b hb ↦
    (continuous_halfEnergyNorm hn hΩ_bdd hs0 hs2).comp_continuousOn (hu.continuousOn_Icc hb)
  have hI_cont : Continuous (fun φ : H10 Ω ↦ - nehariI p φ) := by
    unfold nehariI
    exact ((continuous_gradNorm_lower.pow 2).sub
      ((continuous_lpNorm hn hΩ_bdd hp_gt hp_lt).rpow_const
        fun _ ↦ Or.inr (by linarith : 0 ≤ p))).neg
  have hH'_cont : ∀ b ∈ Ioo 0 T, ContinuousOn (fun τ ↦ - nehariI p (u τ)) (Icc 0 b) :=
    fun b hb ↦ hI_cont.comp_continuousOn (hu.continuousOn_Icc hb)
  intro t ht
  by_contra hle
  have ht_zero : H t = 0 := le_antisymm (not_lt.1 hle) (halfEnergyNorm_nonneg s (u t))
  obtain ⟨b, hb_mem, hb_gt⟩ : ∃ b ∈ Ioo t T, ∀ τ ∈ Ico b T, 1 < H τ := by
    have hev : ∀ᶠ τ in 𝓝[<] T, 1 < H τ := hH_tendsto.eventually_gt_atTop 1
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    let b : ℝ := max ((t + T) / 2) (T - δ / 2)
    have hb_lt : b < T := max_lt (by linarith [ht.2]) (by linarith)
    have hb_gt_t : t < b := lt_max_of_lt_left (by linarith [ht.2])
    refine ⟨b, ⟨hb_gt_t, hb_lt⟩, fun τ hτ ↦ hδ ?_ hτ.2⟩
    rw [Real.dist_eq, abs_lt]
    have hb_ge : T - δ / 2 ≤ b := le_max_right _ _
    constructor <;> linarith [hτ.1, hτ.2]
  have hHb_pos : 0 < H b := lt_trans zero_lt_one (hb_gt b ⟨le_rfl, hb_mem.2⟩)
  have hb_ioo : b ∈ Ioo 0 T := ⟨lt_of_le_of_lt ht.1 hb_mem.1, hb_mem.2⟩
  have hH_cont_tb : ContinuousOn H (Icc t b) := (hH_cont b hb_ioo).mono (Icc_subset_Icc_left ht.1)
  let Z : Set ℝ := Icc t b ∩ H ⁻¹' ({0} : Set ℝ)
  have hZ_ne : Z.Nonempty := ⟨t, ⟨le_rfl, hb_mem.1.le⟩, ht_zero⟩
  have hZ_closed : IsClosed Z :=
    hH_cont_tb.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hZ_compact : IsCompact Z :=
    IsCompact.of_isClosed_subset isCompact_Icc hZ_closed inter_subset_left
  obtain ⟨t₁, ht₁_mem, ht₁_max⟩ := hZ_compact.exists_isGreatest hZ_ne
  have ht₁_icc : t₁ ∈ Icc t b := ht₁_mem.1
  have ht₁_zero : H t₁ = 0 := ht₁_mem.2
  have ht₁_lt_b : t₁ < b := by
    refine lt_of_le_of_ne ht₁_icc.2 fun heq ↦ ?_
    rw [heq] at ht₁_zero
    linarith
  have hpos_on : ∀ τ ∈ Ioc t₁ b, 0 < H τ := by
    intro τ hτ
    refine lt_of_le_of_ne (halfEnergyNorm_nonneg s (u τ)) fun heq ↦ ?_
    have hτ_mem : τ ∈ Z := ⟨⟨le_trans ht₁_icc.1 hτ.1.le, hτ.2⟩, heq.symm⟩
    linarith [ht₁_max hτ_mem, hτ.1]
  let a : ℝ := (t₁ + b) / 2
  have ha_gt : t₁ < a := by dsimp [a]; linarith
  have ha_lt_b : a < b := by dsimp [a]; linarith
  have hHa_pos : 0 < H a := hpos_on a ⟨ha_gt, ha_lt_b.le⟩
  have h_ode : ∀ c ∈ Ioo t₁ a, (H c) ^ (1 - p / 2) ≤
      (H a) ^ (1 - p / 2) + (p / 2 - 1) * K * (a - c) := by
    intro c hc
    have hsub : Icc c a ⊆ Icc 0 b := fun τ hτ ↦
      ⟨le_trans ht.1 (le_trans ht₁_icc.1 (le_trans hc.1.le hτ.1)),
        le_trans hτ.2 ha_lt_b.le⟩
    exact ode_rpow_upper_bound hc.2.le (by linarith : 1 < p / 2)
      ((hH_cont b hb_ioo).mono hsub)
      (fun τ hτ ↦ hpos_on τ ⟨lt_of_lt_of_le hc.1 hτ.1, le_trans hτ.2 ha_lt_b.le⟩)
      (fun τ hτ ↦ hu.hasDerivAt_halfEnergyNorm hn hΩ_bdd hs0 hs2 hp_gt hp_lt
        ⟨lt_of_le_of_lt ht.1 (lt_of_le_of_lt ht₁_icc.1 (lt_trans hc.1 hτ.1)),
          lt_trans hτ.2 (lt_trans ha_lt_b hb_mem.2)⟩)
      ((hH'_cont b hb_ioo).mono hsub)
      (fun τ _ ↦ halfEnergy_virial_upper hn hΩ_bdd hp_gt hp_lt (u τ))
  let M : ℝ := (H a) ^ (1 - p / 2) + (p / 2 - 1) * K * (a - t₁)
  have hK_nonneg : 0 ≤ K := by dsimp [K]; positivity
  have hM_pos : 0 < M := by
    have h1 : 0 < (H a) ^ (1 - p / 2) := Real.rpow_pos_of_pos hHa_pos _
    have h2 : 0 ≤ (p / 2 - 1) * K * (a - t₁) :=
      mul_nonneg (mul_nonneg (by linarith) hK_nonneg) (by linarith)
    dsimp [M]; linarith
  have hpow_ge_inv : ∀ c ∈ Ioo t₁ a, M⁻¹ ≤ (H c) ^ (p / 2 - 1) := by
    intro c hc
    have hHc_pos : 0 < H c := hpos_on c ⟨hc.1, hc.2.le.trans ha_lt_b.le⟩
    have hinv : ((H c) ^ (p / 2 - 1))⁻¹ ≤ M := by
      have heq : ((H c) ^ (p / 2 - 1))⁻¹ = (H c) ^ (1 - p / 2) := by
        rw [← Real.rpow_neg hHc_pos.le]
        congr 1; ring
      rw [heq]
      have h1 : (p / 2 - 1) * K * (a - c) ≤ (p / 2 - 1) * K * (a - t₁) :=
        mul_le_mul_of_nonneg_left (by linarith [hc.1]) (mul_nonneg (by linarith) hK_nonneg)
      exact (h_ode c hc).trans (by dsimp [M]; linarith)
    have hpos_pow : 0 < (H c) ^ (p / 2 - 1) := Real.rpow_pos_of_pos hHc_pos _
    exact (inv_le_comm₀ hpos_pow hM_pos).1 hinv
  have hH_t₁_tendsto : Tendsto H (𝓝[>] t₁) (𝓝 0) := by
    rw [← ht₁_zero]
    have hmem : Icc t b ∈ 𝓝[>] t₁ :=
      mem_of_superset (Ioo_mem_nhdsGT ht₁_lt_b) fun τ hτ ↦
        ⟨ht₁_icc.1.trans hτ.1.le, hτ.2.le⟩
    exact (hH_cont_tb t₁ ht₁_icc).mono_left (nhdsWithin_le_iff.2 hmem)
  have hpow_tendsto : Tendsto (fun c ↦ (H c) ^ (p / 2 - 1)) (𝓝[>] t₁) (𝓝 0) := by
    have h0 : Tendsto (fun c ↦ (H c) ^ (p / 2 - 1)) (𝓝[>] t₁) (𝓝 ((0 : ℝ) ^ (p / 2 - 1))) :=
      ((continuous_id.rpow_const fun _ ↦ Or.inr (by linarith : 0 ≤ p / 2 - 1)).tendsto 0).comp
        hH_t₁_tendsto
    simpa [Real.zero_rpow (by linarith : p / 2 - 1 ≠ 0)] using h0
  have hev_ge : ∀ᶠ c in 𝓝[>] t₁, M⁻¹ ≤ (H c) ^ (p / 2 - 1) := by
    filter_upwards [Ioo_mem_nhdsGT ha_gt] with c hc
    exact hpow_ge_inv c hc
  have hM_le0 : M⁻¹ ≤ 0 := ge_of_tendsto hpow_tendsto hev_ge
  linarith [inv_pos.2 hM_pos]

/-- Lower bounds on the blowup time and blowup rate (`\label{xiajie}`, `\label{lorate}`): if $u$ is
a weak solution on $[0, T)$ ($T > 0$) blowing up in finite time $T$ in the sense that
$$\lim_{t \to T^-} \left(\int_\Omega \frac{u^2}{|x|^s}\,dx + \|\nabla u\|_2^2\right) = \infty,$$
then:
1. $T \ge \frac{1}{C_*^p (p - 2)} \left(\int_\Omega \frac{u_0^2}{|x|^s}\,dx +
   \|\nabla u_0\|_2^2\right)^{\frac{2 - p}{2}}$,
2. $\int_\Omega \frac{u(t)^2}{|x|^s}\,dx + \|\nabla u(t)\|_2^2 \ge
   \frac{1}{C_*^{2p/(p-2)} (p - 2)^{2/(p-2)}} (T - t)^{-\frac{2}{p - 2}}$ for every
   $t \in [0, T)$. -/
theorem blowup_lower_bounds
    (hn : 2 < n) (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    (hΩ_ne : (Ω : Set (Space n)).Nonempty)
    {s p T : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2)
    (hp_gt : 2 < p) (hp_lt : p < 2 * (n : ℝ) / ((n : ℝ) - 2))
    {u₀ : H10 Ω} {u u_t : ℝ → H10 Ω}
    (hu : IsWeakSolution s p T u₀ u u_t)
    (hblowup : Tendsto (fun t ↦ weightedL2Integral s (u t) + gradNorm (u t) ^ 2) (𝓝[<] T) atTop) :
    blowupTimeLowerBound s p u₀ ≤ T ∧
    ∀ t ∈ Ico 0 T,
      blowupRateLowerBound Ω p T t ≤ weightedL2Integral s (u t) + gradNorm (u t) ^ 2 := by
  let H : ℝ → ℝ := fun t ↦ halfEnergyNorm s (u t)
  let K : ℝ := 2 ^ (p / 2) * sobolevConst Ω p ^ p
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hC_pos : 0 < sobolevConst Ω p := sobolevConst_pos hn hΩ_ne hΩ_bdd hp_gt hp_lt
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hH_pos : ∀ t ∈ Ico 0 T, 0 < H t :=
    halfEnergyNorm_pos_of_blowup hn hΩ_bdd hs0 hs2 hp_gt hp_lt hu hblowup
  have hH_tendsto : Tendsto H (𝓝[<] T) atTop := by
    have h1 : H = fun t ↦ (1 / 2 : ℝ) * (weightedL2Integral s (u t) + gradNorm (u t) ^ 2) := by
      ext t; dsimp [H, halfEnergyNorm]
    rw [h1]
    exact hblowup.const_mul_atTop (by norm_num)
  have hH_cont : ∀ b ∈ Ioo 0 T, ContinuousOn H (Icc 0 b) := fun b hb ↦
    (continuous_halfEnergyNorm hn hΩ_bdd hs0 hs2).comp_continuousOn (hu.continuousOn_Icc hb)
  have hI_cont : Continuous (fun φ : H10 Ω ↦ - nehariI p φ) := by
    unfold nehariI
    exact ((continuous_gradNorm_lower.pow 2).sub
      ((continuous_lpNorm hn hΩ_bdd hp_gt hp_lt).rpow_const
        fun _ ↦ Or.inr (by linarith : 0 ≤ p))).neg
  have hH'_cont : ∀ b ∈ Ioo 0 T, ContinuousOn (fun τ ↦ - nehariI p (u τ)) (Icc 0 b) :=
    fun b hb ↦ hI_cont.comp_continuousOn (hu.continuousOn_Icc hb)
  have h_ode : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b < T →
      (H a) ^ (1 - p / 2) ≤ (H b) ^ (1 - p / 2) + (p / 2 - 1) * K * (b - a) := by
    intro a b ha hab hbT
    let b' : ℝ := (b + T) / 2
    have hb' : b' ∈ Ioo 0 T := ⟨by dsimp [b']; linarith, by dsimp [b']; linarith⟩
    have hsub : Icc a b ⊆ Icc 0 b' := fun τ hτ ↦
      ⟨le_trans ha hτ.1, le_trans hτ.2 (by dsimp [b']; linarith)⟩
    exact ode_rpow_upper_bound hab (by linarith : 1 < p / 2)
      ((hH_cont b' hb').mono hsub)
      (fun τ hτ ↦ hH_pos τ ⟨(hsub hτ).1, lt_of_le_of_lt (hsub hτ).2 hb'.2⟩)
      (fun τ hτ ↦ hu.hasDerivAt_halfEnergyNorm hn hΩ_bdd hs0 hs2 hp_gt hp_lt
        ⟨lt_of_le_of_lt ha hτ.1, lt_trans hτ.2 hbT⟩)
      ((hH'_cont b' hb').mono hsub)
      (fun τ _ ↦ halfEnergy_virial_upper hn hΩ_bdd hp_gt hp_lt (u τ))
  have h_tail : ∀ t ∈ Ico 0 T,
      (H t) ^ (1 - p / 2) ≤ (p / 2 - 1) * K * (T - t) := by
    intro t ht
    have hev : ∀ᶠ b in 𝓝[<] T,
        (H t) ^ (1 - p / 2) ≤ (H b) ^ (1 - p / 2) + (p / 2 - 1) * K * (b - t) := by
      filter_upwards [Ioo_mem_nhdsLT ht.2] with b hb
      exact h_ode t b ht.1 hb.1.le hb.2
    have hpow_lim : Tendsto (fun b ↦ (H b) ^ (1 - p / 2)) (𝓝[<] T) (𝓝 0) := by
      have h1 : (fun b ↦ (H b) ^ (1 - p / 2)) = fun b ↦ (H b) ^ (-(p / 2 - 1)) := by
        ext b; congr 1; ring
      rw [h1]
      exact (tendsto_rpow_neg_atTop (by linarith : 0 < p / 2 - 1)).comp hH_tendsto
    have hid_lim : Tendsto (fun b : ℝ ↦ b) (𝓝[<] T) (𝓝 T) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hrhs_lim : Tendsto (fun b ↦ (H b) ^ (1 - p / 2) + (p / 2 - 1) * K * (b - t))
        (𝓝[<] T) (𝓝 (0 + (p / 2 - 1) * K * (T - t))) :=
      hpow_lim.add ((tendsto_const_nhds).mul (hid_lim.sub tendsto_const_nhds))
    simpa using ge_of_tendsto hrhs_lim hev
  have h_scaled : ∀ t ∈ Ico 0 T,
      (2 * H t) ^ ((2 - p) / 2) ≤ sobolevConst Ω p ^ p * (p - 2) * (T - t) := by
    intro t ht
    have h2Ht : (2 * H t) ^ ((2 - p) / 2) = 2 ^ ((2 - p) / 2) * (H t) ^ (1 - p / 2) := by
      rw [Real.mul_rpow (by norm_num) (hH_pos t ht).le]
      congr 2
      ring
    have hmul := mul_le_mul_of_nonneg_left (h_tail t ht)
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((2 - p) / 2))
    have h2p_cancel : (2 : ℝ) ^ ((2 - p) / 2) * ((p / 2 - 1) * K) =
        sobolevConst Ω p ^ p * (p - 2) := by
      have h2pow : (2 : ℝ) ^ ((2 - p) / 2) * (2 : ℝ) ^ (p / 2) = 2 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        have hexp : (2 - p) / 2 + p / 2 = (1 : ℝ) := by ring
        rw [hexp, Real.rpow_one]
      dsimp [K]
      calc (2 : ℝ) ^ ((2 - p) / 2) * ((p / 2 - 1) * (2 ^ (p / 2) * sobolevConst Ω p ^ p))
          = ((2 : ℝ) ^ ((2 - p) / 2) * (2 : ℝ) ^ (p / 2)) * ((p / 2 - 1) * sobolevConst Ω p ^ p) :=
            by ring
        _ = 2 * ((p / 2 - 1) * sobolevConst Ω p ^ p) := by rw [h2pow]
        _ = sobolevConst Ω p ^ p * (p - 2) := by ring
    calc (2 * H t) ^ ((2 - p) / 2)
        = (2 : ℝ) ^ ((2 - p) / 2) * (H t) ^ (1 - p / 2) := h2Ht
      _ ≤ (2 : ℝ) ^ ((2 - p) / 2) * ((p / 2 - 1) * K * (T - t)) := hmul
      _ = (2 : ℝ) ^ ((2 - p) / 2) * ((p / 2 - 1) * K) * (T - t) := by ring
      _ = sobolevConst Ω p ^ p * (p - 2) * (T - t) := by rw [h2p_cancel]
  have hT_lower : blowupTimeLowerBound s p u₀ ≤ T := by
    have h0 := h_scaled 0 ⟨le_rfl, hu.1⟩
    have h2H0 : 2 * H 0 = weightedL2Integral s u₀ + gradNorm u₀ ^ 2 := by
      dsimp [H, halfEnergyNorm]; rw [hu.2.1]; ring
    rw [h2H0, sub_zero] at h0
    have hden_pos : 0 < sobolevConst Ω p ^ p * (p - 2) := by positivity
    dsimp [blowupTimeLowerBound]
    rw [one_div, inv_mul_le_iff₀ hden_pos]
    linarith
  have hrate_lower : ∀ t ∈ Ico 0 T,
      blowupRateLowerBound Ω p T t ≤ weightedL2Integral s (u t) + gradNorm (u t) ^ 2 := by
    intro t ht
    have ht_le := h_scaled t ht
    have h2Ht_pos : 0 < 2 * H t := mul_pos (by norm_num) (hH_pos t ht)
    have hpow_pos : 0 < (2 * H t) ^ ((2 - p) / 2) := Real.rpow_pos_of_pos h2Ht_pos _
    have hexp_nonpos : -(2 / (p - 2)) ≤ 0 := neg_nonpos.2 (by positivity)
    have hrpow := Real.rpow_le_rpow_of_nonpos hpow_pos ht_le hexp_nonpos
    have hlhs : ((2 * H t) ^ ((2 - p) / 2)) ^ (-(2 / (p - 2))) = 2 * H t := by
      rw [← Real.rpow_mul h2Ht_pos.le]
      have he : (2 - p) / 2 * -(2 / (p - 2)) = 1 := by
        field_simp [hp2.ne']; ring
      rw [he, Real.rpow_one]
    have hTt_nonneg : 0 ≤ T - t := by linarith [ht.2]
    have hCden_nonneg : 0 ≤ sobolevConst Ω p ^ p * (p - 2) := by positivity
    rw [hlhs, Real.mul_rpow hCden_nonneg hTt_nonneg,
      Real.mul_rpow (Real.rpow_nonneg hC_pos.le p) hp2.le,
      ← Real.rpow_mul hC_pos.le] at hrpow
    have hCexp : p * -(2 / (p - 2)) = -(2 * p / (p - 2)) := by ring
    rw [hCexp, Real.rpow_neg hC_pos.le, Real.rpow_neg hp2.le] at hrpow
    have h2H : weightedL2Integral s (u t) + gradNorm (u t) ^ 2 = 2 * H t := by
      dsimp [H, halfEnergyNorm]; ring
    dsimp [blowupRateLowerBound]
    rw [h2H]
    calc (1 / (sobolevConst Ω p ^ (2 * p / (p - 2)) * (p - 2) ^ (2 / (p - 2)))) *
          (T - t) ^ (-(2 / (p - 2)))
        = ((sobolevConst Ω p ^ (2 * p / (p - 2)))⁻¹ * ((p - 2) ^ (2 / (p - 2)))⁻¹) *
            (T - t) ^ (-(2 / (p - 2))) := by
          rw [one_div, mul_inv]
      _ ≤ 2 * H t := hrpow
  exact ⟨hT_lower, hrate_lower⟩

end LowerBounds

end Papers.arxiv_2405_11707
