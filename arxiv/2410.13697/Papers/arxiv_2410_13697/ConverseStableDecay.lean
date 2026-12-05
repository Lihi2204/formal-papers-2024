module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davor Dragičević, César M. Silva, Helder
   Vilarinho, "Admissibility and generalized nonuniform dichotomies for nonautonomous random
   dynamical systems", arXiv:2410.13697, https://arxiv.org/abs/2410.13697, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129441. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13697.ConverseSplitting

/-!
# Stable-Subspace Contraction Estimate from Admissibility

Formalizes the nonuniform contraction estimate along the stable subspace $V_{(\ell, \omega)}$ under
admissibility, a ratio-step growth window $(q, L_1, L_2)$, and bounded $\mu$-growth in Section 3
of `arXiv:2410.13697`, proved under standard Lean axioms on arbitrary measurable spaces
$(\Omega, \mathcal{F})$ (without `[MeasurableSingletonClass Ω]`) and Banach spaces $X$.

## Main declarations

- `Papers.arxiv_2410_13697.stable_decay_of_admissible`: existence of forward $\Theta$-invariant
  positive random variables $D_1, a : \mathbb{N} \to \tilde{\Omega} \to (0, +\infty)$ giving
  nonuniform $(\mu_{\ell + n} / \mu_\ell)^{-a(\ell, \omega)}$ contraction on
  `stableSubspace hs Φ N ℓ ω`.

## Source correspondence

- `main.tex`, lines 945--1124 (Lemma 3.8): `stable_decay_of_admissible`.

## Formalization Notes

In `main.tex` lines 973--978, the proof of Lemma 3.8 uses trajectories supported on a single fiber
$\omega = \omega_0$ and assumes $\Phi(n, \ell, \omega) v \neq 0$ without treating the case
$\Phi(n, \ell, \omega) v = 0$; the formalization handles $\Phi(n, \ell, \omega) v = 0$ directly
and localizes trajectories via measurable level sets on $\tilde{\Omega}$ without singleton
measurability.
-/

public section

namespace Papers.arxiv_2410_13697

open Filter MeasureTheory Set TopologicalSpace Dynamics

private lemma stronglyMeasurable_traj_of_omega {Ω X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] {s : Set Ω} {f : ℕ → ↥s → ℕ → X}
    (hf : ∀ (ℓ k : ℕ), StronglyMeasurable (fun ω : ↥s ↦ f ℓ ω k)) :
    StronglyMeasurable (fun q : (ℕ × ↥s) × ℕ ↦ f q.1.1 q.1.2 q.2) :=
  (stronglyMeasurable_uncurry_of_countable fun ij : ℕ × ℕ ↦ hf ij.1 ij.2).comp_measurable
    (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst))

private lemma cocycle_ne_zero_of_later {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X]
    [NormedSpace ℝ X] {θ : ℤ → Ω → Ω} {Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)} (hΦ : IsLinearNRDS θ Φ)
    {m n ℓ : ℕ} {ω : Ω} {v : X} (hle : m ≤ n) (hne : Φ n ℓ ω v ≠ 0) :
    Φ m ℓ ω v ≠ 0 := fun h0 ↦
  hne (by rw [(Nat.sub_add_cancel hle).symm, hΦ.add_apply (n - m) m ℓ ω v, h0, map_zero])

private lemma le_div_of_mul_mul_le {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c) (h : a * b * c ≤ d) :
    b ≤ d / (a * c) :=
  (le_div_iff₀' (mul_pos ha hc)).mpr (by linarith)

section StableDecayHelpers

variable {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {θ : ℤ → Ω → Ω} {μ_meas : Measure Ω} {s : Set Ω} {hs : IsZActionInvariant θ s}
  {Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)} {μ_rate : ℕ → ℝ} {η : ℝ} {q : ℕ → ℕ} {L₁ L₂ : ℝ}
  {N : RandomNorm ℝ Ω X} {P : ℕ → ↥s → (X →L[ℝ] X)}
  {C : ℕ → ↥s → ℝ} {hC : ∀ (ℓ : ℕ) (ω : ↥s), 0 < C ℓ ω} {lam_bg M : ℕ → ↥s → ℝ}

private lemma traj_norm_pos_of_later (hΦ : IsLinearNRDS θ Φ) {n ℓ j : ℕ} (ω : ↥s) {v : X}
    (hle : j ≤ ℓ + n) (hv_ne : Φ n ℓ ω.1 v ≠ 0) :
    0 < N j (zActionRestrict hs ((j - ℓ : ℕ) : ℤ) ω).1 (Φ (j - ℓ) ℓ ω.1 v) :=
  (N.pos_iff_ne_zero _ _ _).mpr (cocycle_ne_zero_of_later hΦ (m := j - ℓ) (by omega) hv_ne)

private lemma traj_norm_split (hθ : IsMeasurePreservingZAction θ μ_meas) (hΦ : IsLinearNRDS θ Φ)
    {ℓ g m : ℕ} (hℓg : ℓ ≤ g) (hgm : g ≤ m) (ω : ↥s) (v : X) :
    N (g + (m - g)) (zActionRestrict hs ((m - g : ℕ) : ℤ)
        (zActionRestrict hs ((g - ℓ : ℕ) : ℤ) ω)).1
      (Φ (m - g) g (zActionRestrict hs ((g - ℓ : ℕ) : ℤ) ω).1 (Φ (g - ℓ) ℓ ω.1 v)) =
      N m (zActionRestrict hs ((m - ℓ : ℕ) : ℤ) ω).1 (Φ (m - ℓ) ℓ ω.1 v) := by
  have hsh : zActionRestrict hs ((m - g : ℕ) : ℤ) (zActionRestrict hs ((g - ℓ : ℕ) : ℤ) ω) =
      zActionRestrict hs ((m - ℓ : ℕ) : ℤ) ω := by
    rw [← zActionRestrict_add hθ]; congr 1; omega
  have hcoc : Φ (m - g) g (zActionRestrict hs ((g - ℓ : ℕ) : ℤ) ω).1 (Φ (g - ℓ) ℓ ω.1 v) =
      Φ (m - ℓ) ℓ ω.1 v := by
    rw [show m - ℓ = (m - g) + (g - ℓ) by omega, hΦ.add_apply (m - g) (g - ℓ) ℓ ω.1 v,
      Nat.add_sub_of_le hℓg, ← coe_zActionRestrict hs ((g - ℓ : ℕ) : ℤ) ω]
  rw [Nat.add_sub_of_le hgm, hsh, hcoc]

private lemma mem_stableSubspace_of_le (hθ : IsMeasurePreservingZAction θ μ_meas)
    (hΦ : IsLinearNRDS θ Φ) {ℓ g : ℕ} (hℓg : ℓ ≤ g) {ω : ↥s} {v : X}
    (hv : v ∈ stableSubspace hs Φ N ℓ ω) :
    Φ (g - ℓ) ℓ ω.1 v ∈ stableSubspace hs Φ N g (zActionRestrict hs ((g - ℓ : ℕ) : ℤ) ω) := by
  simpa only [Nat.add_sub_of_le hℓg] using mapsTo_stableSubspace hθ hΦ hv (g - ℓ)

private lemma shift_eq_of_le {f : ℕ → ↥s → ℝ} (hf : IsSkewShiftRV hs f)
    (hθ : IsMeasurePreservingZAction θ μ_meas) {ℓ g : ℕ} (hℓg : ℓ ≤ g) (ω : ↥s) :
    f g (zActionRestrict hs ((g - ℓ : ℕ) : ℤ) ω) = f ℓ ω := by
  simpa only [Nat.add_sub_of_le hℓg] using hf.shift_add hθ (g - ℓ) ℓ ω

private lemma sum_growthRatio_inv_ge (hΦ : IsLinearNRDS θ Φ) (hμ : IsGrowthRateWith μ_rate η)
    (hw : HasGrowthWindow μ_rate q L₁ L₂) (hbg : HasBoundedGrowthOn hs Φ μ_rate N lam_bg M)
    {n ℓ : ℕ} (ω : ↥s) {v : X} (hv_ne : Φ n ℓ ω.1 v ≠ 0) (hv_pos : 0 < N ℓ ω.1 v)
    (hlarge : q (ℓ + 1) ≤ ℓ + n + 1) :
    (L₁ ^ lam_bg ℓ ω - 1) /
        (lam_bg ℓ ω * M ℓ ω * L₂ ^ lam_bg ℓ ω * L₁ ^ lam_bg ℓ ω * N ℓ ω.1 v) ≤
      ∑ j ∈ Finset.Icc (ℓ + 1) (ℓ + n),
        (growthRatio μ_rate j *
          N j (zActionRestrict hs ((j - ℓ : ℕ) : ℤ) ω).1 (Φ (j - ℓ) ℓ ω.1 v))⁻¹ := by
  rcases hasBoundedGrowthOn_iff.mp hbg with ⟨_, hlam_pos, _, hM_ge, hbg_est⟩
  rcases hasGrowthWindow_iff.mp hw with ⟨hL₁, hL₂, hw_step⟩
  set lam := lam_bg ℓ ω
  have hlam : 0 < lam := hlam_pos ℓ ω
  have hL₁_pos : 0 < L₁ := zero_lt_one.trans hL₁
  have hL₂_pos : 0 < L₂ := zero_lt_one.trans hL₂
  have hq1_ge : ℓ + 2 ≤ q (ℓ + 1) := (hw_step (ℓ + 1)).1
  have hMV_pos : 0 < M ℓ ω * N ℓ ω.1 v := mul_pos (zero_lt_one.trans_le (hM_ge ℓ ω)) hv_pos
  have hμℓ_pow_pos : 0 < μ_rate ℓ ^ lam := Real.rpow_pos_of_pos (hμ.pos ℓ) lam
  have hterm_lo : ∀ j ∈ Finset.Icc (ℓ + 1) (ℓ + n),
      (μ_rate ℓ ^ lam / (M ℓ ω * N ℓ ω.1 v)) * (μ_rate j ^ (-(1 + lam)) * growthDiff μ_rate j) ≤
      (growthRatio μ_rate j *
        N j (zActionRestrict hs ((j - ℓ : ℕ) : ℤ) ω).1 (Φ (j - ℓ) ℓ ω.1 v))⁻¹ := fun j hj ↦ by
    have hj_mem := Finset.mem_Icc.mp hj
    have hNj_le : N j (zActionRestrict hs ((j - ℓ : ℕ) : ℤ) ω).1 (Φ (j - ℓ) ℓ ω.1 v) ≤
        M ℓ ω * (μ_rate j / μ_rate ℓ) ^ lam * N ℓ ω.1 v := by
      simpa only [Nat.add_sub_of_le (by omega : ℓ ≤ j)] using hbg_est (j - ℓ) ℓ ω v
    refine (le_of_eq ?_).trans (inv_anti₀
      (mul_pos (hμ.growthRatio_pos j) (traj_norm_pos_of_later hΦ ω hj_mem.2 hv_ne))
      (mul_le_mul_of_nonneg_left hNj_le (hμ.growthRatio_pos j).le))
    rw [growthRatio_def, Real.div_rpow (hμ.pos j).le (hμ.pos ℓ).le lam,
      Real.rpow_neg (hμ.pos j).le (1 + lam), Real.rpow_add (hμ.pos j) 1 lam, Real.rpow_one]
    field_simp [(hμ.pos j).ne', (hμ.growthDiff_pos j).ne', hMV_pos.ne', hμℓ_pow_pos.ne']
  have hsum_rpow := (sum_rpow_mul_growthDiff_bounds hμ (by linarith : 0 < 1 + lam)
    (by linarith : 1 + lam ≠ 1) (by omega : ℓ + 1 ≤ ℓ + n)).1
  rw [show (1 : ℝ) - (1 + lam) = -lam by ring,
    show (μ_rate (ℓ + n + 1) ^ (-lam) - μ_rate (ℓ + 1) ^ (-lam)) / (-lam) =
      (μ_rate (ℓ + 1) ^ (-lam) - μ_rate (ℓ + n + 1) ^ (-lam)) / lam by ring] at hsum_rpow
  have htail_le := Real.rpow_le_rpow_of_nonpos (hμ.pos (q (ℓ + 1))) (hμ.le_of_le hlarge)
    (neg_nonpos.mpr hlam.le)
  have hL₁_lam_gt : 1 < L₁ ^ lam := Real.one_lt_rpow hL₁ hlam
  have hL₁_pow_pos : 0 < L₁ ^ lam := zero_lt_one.trans hL₁_lam_gt
  have hgap_lo : (L₂ ^ lam)⁻¹ * (μ_rate ℓ ^ lam)⁻¹ * ((L₁ ^ lam - 1) / L₁ ^ lam) ≤
      μ_rate (ℓ + 1) ^ (-lam) - μ_rate (q (ℓ + 1)) ^ (-lam) := by
    have hq_ratio : (μ_rate (q (ℓ + 1)) / μ_rate (ℓ + 1)) ^ (-lam) ≤ (L₁ ^ lam)⁻¹ := by
      rw [← Real.rpow_neg hL₁_pos.le]
      exact Real.rpow_le_rpow_of_nonpos hL₁_pos (hw_step (ℓ + 1)).2.1 (neg_nonpos.mpr hlam.le)
    have hle_L₂ : (L₂ ^ lam)⁻¹ * (μ_rate ℓ ^ lam)⁻¹ ≤ μ_rate (ℓ + 1) ^ (-lam) := by
      rw [← Real.rpow_neg hL₂_pos.le, ← Real.rpow_neg (hμ.pos ℓ).le,
        ← Real.mul_rpow hL₂_pos.le (hμ.pos ℓ).le]
      exact Real.rpow_le_rpow_of_nonpos (hμ.pos (ℓ + 1))
        ((hμ.le_of_le (hw_step ℓ).1).trans ((div_le_iff₀ (hμ.pos ℓ)).mp (hw_step ℓ).2.2))
        (neg_nonpos.mpr hlam.le)
    have hid : (L₁ ^ lam - 1) / L₁ ^ lam = 1 - (L₁ ^ lam)⁻¹ := by
      rw [sub_div, div_self hL₁_pow_pos.ne', one_div]
    rw [show μ_rate (ℓ + 1) ^ (-lam) - μ_rate (q (ℓ + 1)) ^ (-lam) =
      μ_rate (ℓ + 1) ^ (-lam) * (1 - (μ_rate (q (ℓ + 1)) / μ_rate (ℓ + 1)) ^ (-lam)) by
      rw [Real.div_rpow (hμ.pos _).le (hμ.pos _).le (-lam), mul_sub, mul_one,
        mul_div_cancel₀ _ (Real.rpow_pos_of_pos (hμ.pos _) (-lam)).ne']]
    exact mul_le_mul hle_L₂ (by linarith)
      (div_nonneg (sub_nonneg.mpr hL₁_lam_gt.le) hL₁_pow_pos.le)
      (Real.rpow_pos_of_pos (hμ.pos _) (-lam)).le
  rw [show (L₁ ^ lam - 1) / (lam * M ℓ ω * L₂ ^ lam * L₁ ^ lam * N ℓ ω.1 v) =
      (μ_rate ℓ ^ lam / (M ℓ ω * N ℓ ω.1 v)) *
        (((L₂ ^ lam)⁻¹ * (μ_rate ℓ ^ lam)⁻¹ * ((L₁ ^ lam - 1) / L₁ ^ lam)) / lam) by
    field_simp [(Real.rpow_pos_of_pos hL₂_pos lam).ne', hL₁_pow_pos.ne', hlam.ne', hMV_pos.ne',
      hμℓ_pow_pos.ne']]
  exact (mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right (hgap_lo.trans (by linarith)) hlam.le).trans hsum_rpow)
      (div_nonneg hμℓ_pow_pos.le hMV_pos.le)).trans <|
    (Finset.mul_sum _ _ _).trans_le (Finset.sum_le_sum hterm_lo)

section Complete

variable [CompleteSpace X] (hadm : IsAdmissible hs Φ μ_rate N P C hC)

private noncomputable def admissOpBound : ℝ := max ‖admissSolutionOp hadm‖ 1

private lemma admissOpBound_pos : 0 < admissOpBound hadm :=
  zero_lt_one.trans_le (le_max_right _ _)

private lemma levelSet_admiss_est (hθ : IsMeasurePreservingZAction θ μ_meas)
    (hμ : IsGrowthRateWith μ_rate η) (hC_rv : IsSkewShiftRV hs C) (ℓ₀ n : ℕ)
    {orb : ↥s → ℕ → X} (horb_sm : ∀ k : ℕ, StronglyMeasurable (fun ω : ↥s ↦ orb ω k))
    (horb_step : ∀ (ω : ↥s) {k : ℕ}, ℓ₀ ≤ k →
      orb ω (k + 1) = Φ 1 k (zActionRestrict hs (k : ℤ) ω).1 (orb ω k))
    {B₀ δ₀ : ℝ} (hB₀_pos : 0 < B₀) (hδ₀_pos : 0 < δ₀) {ω₁ : ↥s} (hC_ω₁ : C 0 ω₁ ≤ B₀)
    (hbdd_ω₁ : ∀ m : ℕ,
      N (ℓ₀ + m) (zActionRestrict hs ((ℓ₀ + m : ℕ) : ℤ) ω₁).1 (orb ω₁ (ℓ₀ + m)) ≤ B₀)
    (hlo_ω₁ : ∀ j ∈ Finset.Icc (ℓ₀ + 1) (ℓ₀ + n),
      δ₀ ≤ N j (zActionRestrict hs (j : ℤ) ω₁).1 (orb ω₁ j)) :
    C 0 ω₁ * (∑ j ∈ Finset.Icc (ℓ₀ + 1) (ℓ₀ + n),
        (growthRatio μ_rate j * N j (zActionRestrict hs (j : ℤ) ω₁).1 (orb ω₁ j))⁻¹) *
      N (ℓ₀ + n) (zActionRestrict hs ((ℓ₀ + n : ℕ) : ℤ) ω₁).1 (orb ω₁ (ℓ₀ + n)) ≤
      admissOpBound hadm := by
  classical
  let In : Finset ℕ := Finset.Icc (ℓ₀ + 1) (ℓ₀ + n)
  let orbNorm : ↥s → ℕ → ℝ := fun ω k ↦ N k (zActionRestrict hs (k : ℤ) ω).1 (orb ω k)
  have horbNorm_meas : ∀ k : ℕ, Measurable (fun ω : ↥s ↦ orbNorm ω k) := fun k ↦
    N.measurable_apply measurable_const
      (measurable_subtype_coe.comp (measurable_zActionRestrict hθ hs (k : ℤ))) (horb_sm k)
  let E₀ : Set ↥s := {ω | C 0 ω ≤ B₀ ∧ (∀ m : ℕ, orbNorm ω (ℓ₀ + m) ≤ B₀) ∧
    ∀ j ∈ In, δ₀ ≤ orbNorm ω j}
  have hE₀ : MeasurableSet E₀ := by
    rw [show E₀ = ({ω : ↥s | C 0 ω ≤ B₀} ∩ ⋂ m : ℕ, {ω | orbNorm ω (ℓ₀ + m) ≤ B₀}) ∩
      ⋂ j ∈ In, {ω | δ₀ ≤ orbNorm ω j} by ext ω; simp [E₀, and_assoc]]
    exact (((hC_rv.measurable_omega 0) measurableSet_Iic).inter
      (MeasurableSet.iInter fun m ↦ (horbNorm_meas (ℓ₀ + m)) measurableSet_Iic)).inter
      (MeasurableSet.biInter In.countable_toSet fun j _ ↦ (horbNorm_meas j) measurableSet_Ici)
  have hω₁ : ω₁ ∈ E₀ := ⟨hC_ω₁, hbdd_ω₁, hlo_ω₁⟩
  let yFun : ℕ → ↥s → ℕ → X := fun ℓ ω k ↦
    if (ℓ = 0 ∧ ω ∈ E₀) ∧ k ∈ In then (orbNorm ω k)⁻¹ • orb ω k else 0
  have hy_bdd : ∀ ℓ ω k, N (ℓ + k) (zActionRestrict hs (k : ℤ) ω).1 (yFun ℓ ω k) ≤ 1 :=
    fun ℓ ω k ↦ by
      dsimp only [yFun]
      by_cases h : (ℓ = 0 ∧ ω ∈ E₀) ∧ k ∈ In
      · rcases h with ⟨⟨rfl, hω⟩, hk⟩
        have hpos : 0 < orbNorm ω k := hδ₀_pos.trans_le (hω.2.2 k hk)
        rw [ite_eq_left ⟨⟨rfl, hω⟩, hk⟩, Nat.zero_add, N.map_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
      · rw [ite_eq_right h, N.norm_zero]; exact zero_le_one
  let y : AdmissZeroSpace hs N :=
    ⟨⟨yFun, stronglyMeasurable_traj_of_omega fun ℓ k ↦ StronglyMeasurable.ite
        (((MeasurableSet.const (ℓ = 0)).inter hE₀).inter (MeasurableSet.const (k ∈ In)))
        ((horbNorm_meas k).inv.stronglyMeasurable.smul (horb_sm k)) stronglyMeasurable_const,
      ⟨1, hy_bdd⟩⟩,
      fun _ _ ↦ ite_eq_right fun ⟨_, hk⟩ ↦ by have := (Finset.mem_Icc.mp hk).1; omega⟩
  let coeff : ↥s → ℕ → ℝ := fun ω k ↦
    ∑ j ∈ Finset.Icc (ℓ₀ + 1) (min k (ℓ₀ + n)), (growthRatio μ_rate j * orbNorm ω j)⁻¹
  have hc_zero : ∀ {ω : ↥s} {k : ℕ}, k ≤ ℓ₀ → coeff ω k = 0 := fun {_ k} hk ↦ by
    dsimp only [coeff]
    rw [min_eq_left (by omega), Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  let Smax : ℝ := ∑ j ∈ In, (growthRatio μ_rate j * δ₀)⁻¹
  have hSmax_nn : 0 ≤ Smax := Finset.sum_nonneg fun j _ ↦
    inv_nonneg.mpr (mul_pos (hμ.growthRatio_pos j) hδ₀_pos).le
  have hcoeff_bdd : ∀ {ω : ↥s}, ω ∈ E₀ → ∀ k : ℕ, 0 ≤ coeff ω k ∧ coeff ω k ≤ Smax :=
    fun {ω} hω k ↦ by
      have hsub : Finset.Icc (ℓ₀ + 1) (min k (ℓ₀ + n)) ⊆ In :=
        Finset.Icc_subset_Icc_right (min_le_right k (ℓ₀ + n))
      have hnn : ∀ j ∈ In, 0 ≤ (growthRatio μ_rate j * orbNorm ω j)⁻¹ := fun j hj ↦
        inv_nonneg.mpr (mul_pos (hμ.growthRatio_pos j) (hδ₀_pos.trans_le (hω.2.2 j hj))).le
      refine ⟨Finset.sum_nonneg fun j hj ↦ hnn j (hsub hj),
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ ↦ hnn j hj).trans <|
          Finset.sum_le_sum fun j hj ↦ inv_anti₀ (mul_pos (hμ.growthRatio_pos j) hδ₀_pos)
            (mul_le_mul_of_nonneg_left (hω.2.2 j hj) (hμ.growthRatio_pos j).le)⟩
  have hcoeff_meas : ∀ k : ℕ, Measurable (fun ω : ↥s ↦ coeff ω k) := fun _ ↦
    Finset.measurable_sum _ fun j _ ↦ (measurable_const.mul (horbNorm_meas j)).inv
  let x : AdmissWeightedSpace hs N P C hC :=
    ⟨fun ℓ ω k ↦ if ℓ = 0 ∧ ω ∈ E₀ then coeff ω k • orb ω k else 0,
      stronglyMeasurable_traj_of_omega fun ℓ k ↦ StronglyMeasurable.ite
        ((MeasurableSet.const (ℓ = 0)).inter hE₀)
        ((hcoeff_meas k).stronglyMeasurable.smul (horb_sm k)) stronglyMeasurable_const,
      fun ℓ ω ↦ by
        by_cases h : ℓ = 0 ∧ ω ∈ E₀
        · rw [ite_eq_left h, hc_zero (Nat.zero_le ℓ₀), zero_smul, map_zero]
        · rw [ite_eq_right h, map_zero],
      ⟨B₀ * (Smax * B₀), fun ℓ ω k ↦ by
        have hB_nn := mul_nonneg hB₀_pos.le (mul_nonneg hSmax_nn hB₀_pos.le)
        by_cases h : ℓ = 0 ∧ ω ∈ E₀
        · rcases h with ⟨rfl, hω⟩; rw [ite_eq_left ⟨rfl, hω⟩, Nat.zero_add]
          by_cases hk : k ≤ ℓ₀
          · rw [hc_zero hk, zero_smul, N.norm_zero, mul_zero]; exact hB_nn
          · obtain ⟨hc_nn, hc_le⟩ := hcoeff_bdd hω k
            have horb_le : orbNorm ω k ≤ B₀ :=
              (Nat.add_sub_of_le (by omega : ℓ₀ ≤ k)).symm ▸ hω.2.1 (k - ℓ₀)
            change C 0 ω * N k (zActionRestrict hs (k : ℤ) ω).1 (coeff ω k • orb ω k) ≤ _
            rw [N.map_smul, Real.norm_eq_abs, abs_of_nonneg hc_nn]
            exact mul_le_mul hω.1 (mul_le_mul hc_le horb_le (N.nonneg _ _ _) hSmax_nn)
              (mul_nonneg hc_nn (N.nonneg _ _ _)) hB₀_pos.le
        · rw [ite_eq_right h, N.norm_zero, mul_zero]; exact hB_nn⟩⟩
  have hsol : SolvesAdmissEq hs Φ μ_rate x y := solvesAdmissEq_iff.mpr fun ℓ ω k ↦ by
    change (if ℓ = 0 ∧ ω ∈ E₀ then coeff ω (k + 1) • orb ω (k + 1) else 0) =
      Φ 1 (ℓ + k) (zActionRestrict hs (k : ℤ) ω).1
        (if ℓ = 0 ∧ ω ∈ E₀ then coeff ω k • orb ω k else 0) +
        (growthRatio μ_rate (ℓ + k + 1))⁻¹ • yFun ℓ ω (k + 1)
    dsimp only [yFun]
    by_cases h : ℓ = 0 ∧ ω ∈ E₀
    · rcases h with ⟨rfl, hω⟩
      rw [ite_eq_left ⟨rfl, hω⟩, ite_eq_left ⟨rfl, hω⟩]; simp only [Nat.zero_add, hω, true_and]
      by_cases hk : k < ℓ₀
      · have hnotIn : k + 1 ∉ In := fun hm ↦ by have := (Finset.mem_Icc.mp hm).1; omega
        rw [hc_zero (by omega), hc_zero (by omega), ite_eq_right hnotIn, zero_smul,
          zero_smul, map_zero, smul_zero, add_zero]
      · have hℓk : ℓ₀ ≤ k := Nat.le_of_not_lt hk
        rw [map_smul, ← horb_step ω hℓk]
        by_cases hkn : k + 1 ≤ ℓ₀ + n
        · have hc_step : coeff ω (k + 1) = coeff ω k +
              (growthRatio μ_rate (k + 1) * orbNorm ω (k + 1))⁻¹ := by
            dsimp only [coeff]
            rw [min_eq_left hkn, min_eq_left (by omega : k ≤ ℓ₀ + n),
              Finset.sum_Icc_succ_top (Nat.succ_le_succ hℓk)]
          rw [ite_eq_left (Finset.mem_Icc.mpr ⟨by omega, hkn⟩), hc_step, add_smul, smul_smul,
            mul_inv_rev, mul_comm]
        · have hc_eq : coeff ω (k + 1) = coeff ω k := by
            dsimp only [coeff]
            rw [min_eq_right (by omega : ℓ₀ + n ≤ k + 1), min_eq_right (by omega : ℓ₀ + n ≤ k)]
          rw [ite_eq_right (fun hm ↦ hkn (Finset.mem_Icc.mp hm).2), smul_zero, add_zero, hc_eq]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (fun hh ↦ h hh.1), map_zero, smul_zero,
        add_zero]
  have hy_norm : ‖y‖ ≤ 1 := (AdmissZeroSpace.norm_le_iff zero_le_one).mpr hy_bdd
  have hx_norm : ‖x‖ ≤ admissOpBound hadm := (eq_admissSolutionOp_of_solves hadm hsol) ▸
    (((admissSolutionOp hadm).le_opNorm y).trans <|
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg y)).trans <|
        (mul_le_mul_of_nonneg_left hy_norm (admissOpBound_pos hadm).le).trans_eq (mul_one _))
  have hpt := (x.pointwise_norm_le 0 ω₁ (ℓ₀ + n)).trans hx_norm
  have hx_val : x 0 ω₁ (ℓ₀ + n) = coeff ω₁ (ℓ₀ + n) • orb ω₁ (ℓ₀ + n) :=
    ite_eq_left (c := 0 = 0 ∧ ω₁ ∈ E₀) ⟨rfl, hω₁⟩
  have hc_eq : coeff ω₁ (ℓ₀ + n) = ∑ j ∈ In, (growthRatio μ_rate j * orbNorm ω₁ j)⁻¹ := by
    dsimp only [coeff, In]; rw [min_self]
  rw [Nat.zero_add, hx_val, N.map_smul, Real.norm_eq_abs,
    abs_of_nonneg (hcoeff_bdd hω₁ (ℓ₀ + n)).1, hc_eq, ← mul_assoc] at hpt
  exact hpt

private lemma stable_sum_est (hθ : IsMeasurePreservingZAction θ μ_meas) (hΦ : IsLinearNRDS θ Φ)
    (hμ : IsGrowthRateWith μ_rate η) (hC_rv : IsSkewShiftRV hs C) (ℓ₀ : ℕ) (ω₀ : ↥s)
    {n : ℕ} (hn : 1 ≤ n) {v : X} (hv : v ∈ stableSubspace hs Φ N ℓ₀ ω₀)
    (hv_ne : Φ n ℓ₀ ω₀.1 v ≠ 0) :
    C ℓ₀ ω₀ * N (ℓ₀ + n) (zActionRestrict hs (n : ℤ) ω₀).1 (Φ n ℓ₀ ω₀.1 v) *
        ∑ j ∈ Finset.Icc (ℓ₀ + 1) (ℓ₀ + n),
          (growthRatio μ_rate j *
            N j (zActionRestrict hs ((j - ℓ₀ : ℕ) : ℤ) ω₀).1 (Φ (j - ℓ₀) ℓ₀ ω₀.1 v))⁻¹ ≤
      admissOpBound hadm := by
  let In : Finset ℕ := Finset.Icc (ℓ₀ + 1) (ℓ₀ + n)
  have hIn_ne : In.Nonempty := ⟨ℓ₀ + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  let g₀ : ℕ → ℝ := fun j ↦
    N j (zActionRestrict hs ((j - ℓ₀ : ℕ) : ℤ) ω₀).1 (Φ (j - ℓ₀) ℓ₀ ω₀.1 v)
  let δ₀ : ℝ := In.inf' hIn_ne g₀
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hIn_ne).mpr fun j hj ↦
    traj_norm_pos_of_later hΦ ω₀ (Finset.mem_Icc.mp hj).2 hv_ne
  let ω₁ : ↥s := zActionRestrict hs (-(ℓ₀ : ℤ)) ω₀
  have hω₁_shift : zActionRestrict hs (ℓ₀ : ℤ) ω₁ = ω₀ := zActionRestrict_self_neg hθ hs _ ω₀
  obtain ⟨Bv, hBv⟩ := mem_stableSubspace.mp hv
  let vs : ↥s → X := fun ω ↦
    splittingProjLinear hθ hΦ hμ.isGrowthRate hC_rv hadm ℓ₀ (zActionRestrict hs (ℓ₀ : ℤ) ω) v
  have hvs_sm : StronglyMeasurable vs :=
    (stronglyMeasurable_splittingProj_omega hθ hΦ hμ.isGrowthRate hC_rv hadm ℓ₀ v).comp_measurable
      (measurable_zActionRestrict hθ hs (ℓ₀ : ℤ))
  let orb : ↥s → ℕ → X := fun ω k ↦ Φ (k - ℓ₀) ℓ₀ (zActionRestrict hs (ℓ₀ : ℤ) ω).1 (vs ω)
  have horb_sm : ∀ k : ℕ, StronglyMeasurable (fun ω : ↥s ↦ orb ω k) := fun _ ↦
    hΦ.stronglyMeasurable_comp_apply measurable_const measurable_const
      (measurable_subtype_coe.comp (measurable_zActionRestrict hθ hs (ℓ₀ : ℤ))) hvs_sm
  have horb_step : ∀ (ω : ↥s) {k : ℕ}, ℓ₀ ≤ k →
      orb ω (k + 1) = Φ 1 k (zActionRestrict hs (k : ℤ) ω).1 (orb ω k) := fun ω {k} hk ↦ by
    have hθ_eq : θ ((k - ℓ₀ : ℕ) : ℤ) (zActionRestrict hs (ℓ₀ : ℤ) ω).1 =
        (zActionRestrict hs (k : ℤ) ω).1 := by
      rw [coe_zActionRestrict, coe_zActionRestrict, ← hθ.add_apply]; congr 1; omega
    dsimp only [orb]
    rw [show k + 1 - ℓ₀ = (k - ℓ₀) + 1 by omega, hΦ.succ_apply (k - ℓ₀) ℓ₀ _ (vs ω),
      Nat.add_sub_of_le hk, hθ_eq]
  have horbNorm_ω₁ : ∀ m : ℕ, N (ℓ₀ + m) (zActionRestrict hs ((ℓ₀ + m : ℕ) : ℤ) ω₁).1
      (orb ω₁ (ℓ₀ + m)) = N (ℓ₀ + m) (zActionRestrict hs (m : ℤ) ω₀).1 (Φ m ℓ₀ ω₀.1 v) :=
    fun m ↦ by
      have hsh : zActionRestrict hs ((ℓ₀ + m : ℕ) : ℤ) ω₁ = zActionRestrict hs (m : ℤ) ω₀ := by
        dsimp only [ω₁]; rw [← zActionRestrict_add hθ]; congr 1; omega
      dsimp only [orb, vs]
      rw [hsh, Nat.add_sub_cancel_left, hω₁_shift,
        splittingProjLinear_eq_self hθ hΦ hμ.isGrowthRate hC_rv hadm hv]
  have horbNorm_ω₁_ge : ∀ {j : ℕ}, ℓ₀ ≤ j →
      N j (zActionRestrict hs (j : ℤ) ω₁).1 (orb ω₁ j) = g₀ j := fun {j} hj ↦ by
    simpa only [Nat.add_sub_of_le hj] using horbNorm_ω₁ (j - ℓ₀)
  have hpt := levelSet_admiss_est hadm hθ hμ hC_rv ℓ₀ n horb_sm horb_step
    (B₀ := max (max Bv (C 0 ω₁)) 1) (zero_lt_one.trans_le (le_max_right _ _)) hδ₀_pos
    ((le_max_right Bv _).trans (le_max_left _ _))
    (fun m ↦ (horbNorm_ω₁ m).trans_le ((hBv m).trans ((le_max_left _ (C 0 ω₁)).trans
      (le_max_left _ _))))
    (fun j hj ↦ (Finset.inf'_le g₀ hj).trans_eq
      (horbNorm_ω₁_ge (by have := (Finset.mem_Icc.mp hj).1; omega)).symm)
  have hC_eq : C 0 ω₁ = C ℓ₀ ω₀ := by
    have h1 := hC_rv.shift_add hθ ℓ₀ 0 ω₁; rw [Nat.zero_add, hω₁_shift] at h1; exact h1.symm
  have hc_val : (∑ j ∈ In,
      (growthRatio μ_rate j * N j (zActionRestrict hs (j : ℤ) ω₁).1 (orb ω₁ j))⁻¹) =
      ∑ j ∈ In, (growthRatio μ_rate j * g₀ j)⁻¹ :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [horbNorm_ω₁_ge (by have := (Finset.mem_Icc.mp hj).1; omega)]
  rw [hC_eq, hc_val, horbNorm_ω₁ n] at hpt
  linarith [show C ℓ₀ ω₀ * N (ℓ₀ + n) (zActionRestrict hs (n : ℤ) ω₀).1 (Φ n ℓ₀ ω₀.1 v) *
      ∑ j ∈ In, (growthRatio μ_rate j * g₀ j)⁻¹ =
    C ℓ₀ ω₀ * (∑ j ∈ In, (growthRatio μ_rate j * g₀ j)⁻¹) *
      N (ℓ₀ + n) (zActionRestrict hs (n : ℤ) ω₀).1 (Φ n ℓ₀ ω₀.1 v) by ring]

private noncomputable def stableUniformBound (L₁ L₂ η : ℝ) (lam_bg M : ℕ → ↥s → ℝ)
    (ℓ : ℕ) (ω : ↥s) : ℝ :=
  max (lam_bg ℓ ω * M ℓ ω * L₂ ^ lam_bg ℓ ω * L₁ ^ lam_bg ℓ ω *
        (L₁ ^ lam_bg ℓ ω - 1)⁻¹ * admissOpBound hadm / C ℓ ω)
      (M ℓ ω * L₂ ^ lam_bg ℓ ω * η ^ lam_bg ℓ ω)

private lemma stableUniformBound_rv_and_one_le (hμ : IsGrowthRateWith μ_rate η)
    (hw : HasGrowthWindow μ_rate q L₁ L₂) (hC_rv : IsSkewShiftRV hs C)
    (hbg : HasBoundedGrowthOn hs Φ μ_rate N lam_bg M) :
    IsSkewShiftRV hs (stableUniformBound hadm L₁ L₂ η lam_bg M) ∧
      ∀ ℓ ω, 1 ≤ stableUniformBound hadm L₁ L₂ η lam_bg M ℓ ω := by
  rcases hasBoundedGrowthOn_iff.mp hbg with ⟨hlam_rv, hlam_pos, hM_rv, hM_ge, _⟩
  rcases hasGrowthWindow_iff.mp hw with ⟨_, hL₂, _⟩
  have hL₂_pow := (IsSkewShiftRV.const hs L₂).rpow hlam_rv
  have hL₁_pow := (IsSkewShiftRV.const hs L₁).rpow hlam_rv
  refine ⟨((((((hlam_rv.mul hM_rv).mul hL₂_pow).mul hL₁_pow).mul
    (hL₁_pow.sub (IsSkewShiftRV.const hs 1)).inv).mul
    (IsSkewShiftRV.const hs (admissOpBound hadm))).div hC_rv).sup
      ((hM_rv.mul hL₂_pow).mul ((IsSkewShiftRV.const hs η).rpow hlam_rv)), fun ℓ ω ↦
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (hM_ge ℓ ω) (Real.one_le_rpow hL₂.le (hlam_pos ℓ ω).le))
      (Real.one_le_rpow hμ.one_le_eta (hlam_pos ℓ ω).le)).trans (le_max_right _ _)⟩

private lemma stable_uniform_est (hθ : IsMeasurePreservingZAction θ μ_meas) (hΦ : IsLinearNRDS θ Φ)
    (hμ : IsGrowthRateWith μ_rate η) (hw : HasGrowthWindow μ_rate q L₁ L₂)
    (hC_rv : IsSkewShiftRV hs C) (hbg : HasBoundedGrowthOn hs Φ μ_rate N lam_bg M)
    (n ℓ : ℕ) (ω : ↥s) {v : X} (hv : v ∈ stableSubspace hs Φ N ℓ ω) :
    N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (Φ n ℓ ω.1 v) ≤
      stableUniformBound hadm L₁ L₂ η lam_bg M ℓ ω * N ℓ ω.1 v := by
  by_cases hv_ne : Φ n ℓ ω.1 v = 0
  · rw [hv_ne, N.norm_zero]
    exact mul_nonneg
      (zero_le_one.trans ((stableUniformBound_rv_and_one_le hadm hμ hw hC_rv hbg).2 ℓ ω))
      (N.nonneg ℓ ω.1 v)
  rcases hasBoundedGrowthOn_iff.mp hbg with ⟨_, hlam_pos, _, hM_ge, hbg_est⟩
  rcases hasGrowthWindow_iff.mp hw with ⟨hL₁, hL₂, hw_step⟩
  have hv_pos : 0 < N ℓ ω.1 v :=
    (N.pos_iff_ne_zero ℓ ω.1 v).mpr fun h0 ↦ hv_ne (by rw [h0, map_zero])
  have hlam : 0 < lam_bg ℓ ω := hlam_pos ℓ ω
  have hL₂_pos : 0 < L₂ := zero_lt_one.trans hL₂
  rcases lt_or_ge (ℓ + n + 1) (q (ℓ + 1)) with hsmall | hlarge
  · have hμ_le : μ_rate (ℓ + n) / μ_rate ℓ ≤ L₂ * η := by
      refine (div_le_div_of_nonneg_right
        (hμ.le_of_le (by omega : ℓ + n ≤ q (ℓ + 1))) (hμ.pos ℓ).le).trans ?_
      rw [← div_mul_div_cancel₀ (hμ.ne_zero (ℓ + 1))]
      exact mul_le_mul (hw_step (ℓ + 1)).2.2 (hμ.div_succ_le ℓ)
        (hμ.div_pos (ℓ + 1) ℓ).le hL₂_pos.le
    have hrpow_le : (μ_rate (ℓ + n) / μ_rate ℓ) ^ lam_bg ℓ ω ≤
        L₂ ^ lam_bg ℓ ω * η ^ lam_bg ℓ ω := by
      rw [← Real.mul_rpow hL₂_pos.le hμ.eta_pos.le]
      exact Real.rpow_le_rpow (hμ.div_pos (ℓ + n) ℓ).le hμ_le hlam.le
    refine (hbg_est n ℓ ω v).trans <| (mul_le_mul_of_nonneg_right ?_ hv_pos.le).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hv_pos.le)
    rw [mul_assoc (M ℓ ω)]
    exact mul_le_mul_of_nonneg_left hrpow_le (zero_le_one.trans (hM_ge ℓ ω))
  · have hq1_ge : ℓ + 2 ≤ q (ℓ + 1) := (hw_step (ℓ + 1)).1
    have hprod_le := (mul_le_mul_of_nonneg_left
      (sum_growthRatio_inv_ge hΦ hμ hw hbg ω hv_ne hv_pos hlarge)
      (mul_nonneg (hC ℓ ω).le (N.nonneg _ _ _))).trans
        (stable_sum_est hadm hθ hΦ hμ hC_rv ℓ ω (by omega) hv hv_ne)
    have hL₁_lam_gt : 1 < L₁ ^ lam_bg ℓ ω := Real.one_lt_rpow hL₁ hlam
    have hsub_pos : 0 < L₁ ^ lam_bg ℓ ω - 1 := sub_pos.mpr hL₁_lam_gt
    have hM_pos : 0 < M ℓ ω := zero_lt_one.trans_le (hM_ge ℓ ω)
    have hL₂_pow_pos : 0 < L₂ ^ lam_bg ℓ ω := Real.rpow_pos_of_pos hL₂_pos _
    have hL₁_pow_pos : 0 < L₁ ^ lam_bg ℓ ω := zero_lt_one.trans hL₁_lam_gt
    exact ((le_div_of_mul_mul_le (hC ℓ ω) (by positivity) hprod_le).trans_eq (by
      field_simp [(hC ℓ ω).ne', hsub_pos.ne', hlam.ne', hM_pos.ne', hL₂_pow_pos.ne',
        hL₁_pow_pos.ne', hv_pos.ne'])).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hv_pos.le)

private noncomputable def stableContractionThresh (L₁ L₂ η : ℝ) (lam_bg M : ℕ → ↥s → ℝ)
    (ℓ : ℕ) (ω : ↥s) : ℝ :=
  η * Real.exp (Real.exp 1 * admissOpBound hadm *
    stableUniformBound hadm L₁ L₂ η lam_bg M ℓ ω / C ℓ ω)

private lemma stableContractionThresh_rv_and_gt (hμ : IsGrowthRateWith μ_rate η)
    (hw : HasGrowthWindow μ_rate q L₁ L₂) (hC_rv : IsSkewShiftRV hs C)
    (hbg : HasBoundedGrowthOn hs Φ μ_rate N lam_bg M) :
    IsSkewShiftRV hs (stableContractionThresh hadm L₁ L₂ η lam_bg M) ∧
      ∀ ℓ ω, η < stableContractionThresh hadm L₁ L₂ η lam_bg M ℓ ω := by
  obtain ⟨hM₂_rv, hM₂_ge⟩ := stableUniformBound_rv_and_one_le hadm hμ hw hC_rv hbg
  refine ⟨(IsSkewShiftRV.const hs η).mul
    ((((IsSkewShiftRV.const hs (Real.exp 1 * admissOpBound hadm)).mul hM₂_rv).div hC_rv).exp),
    fun ℓ ω ↦ lt_mul_of_one_lt_right hμ.eta_pos <| Real.one_lt_exp_iff.mpr <| div_pos
      (mul_pos (mul_pos (Real.exp_pos 1) (admissOpBound_pos hadm))
        (zero_lt_one.trans_le (hM₂_ge ℓ ω))) (hC ℓ ω)⟩

private lemma stable_exp_inv_est (hθ : IsMeasurePreservingZAction θ μ_meas) (hΦ : IsLinearNRDS θ Φ)
    (hμ : IsGrowthRateWith μ_rate η) (hw : HasGrowthWindow μ_rate q L₁ L₂)
    (hC_rv : IsSkewShiftRV hs C) (hbg : HasBoundedGrowthOn hs Φ μ_rate N lam_bg M)
    (n ℓ : ℕ) (ω : ↥s) {v : X} (hv : v ∈ stableSubspace hs Φ N ℓ ω)
    (hN₀ : stableContractionThresh hadm L₁ L₂ η lam_bg M ℓ ω * μ_rate ℓ ≤ μ_rate (ℓ + n + 1)) :
    N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (Φ n ℓ ω.1 v) ≤
      (Real.exp 1)⁻¹ * N ℓ ω.1 v := by
  by_cases hv_ne : Φ n ℓ ω.1 v = 0
  · rw [hv_ne, N.norm_zero]
    exact mul_nonneg (inv_nonneg.mpr (Real.exp_pos 1).le) (N.nonneg ℓ ω.1 v)
  have hv_pos : 0 < N ℓ ω.1 v :=
    (N.pos_iff_ne_zero ℓ ω.1 v).mpr fun h0 ↦ hv_ne (by rw [h0, map_zero])
  have hn : 1 ≤ n := by
    by_contra hn0; obtain rfl : n = 0 := by omega
    linarith [hμ.mul_le ℓ, mul_lt_mul_of_pos_right
      ((stableContractionThresh_rv_and_gt hadm hμ hw hC_rv hbg).2 ℓ ω) (hμ.pos ℓ)]
  set M₂_val := stableUniformBound hadm L₁ L₂ η lam_bg M ℓ ω
  have hM₂_pos : 0 < M₂_val :=
    zero_lt_one.trans_le ((stableUniformBound_rv_and_one_le hadm hμ hw hC_rv hbg).2 ℓ ω)
  have hterm_lo : ∀ j ∈ Finset.Icc (ℓ + 1) (ℓ + n),
      (M₂_val * N ℓ ω.1 v)⁻¹ * (growthDiff μ_rate j / μ_rate j) ≤
      (growthRatio μ_rate j *
        N j (zActionRestrict hs ((j - ℓ : ℕ) : ℤ) ω).1 (Φ (j - ℓ) ℓ ω.1 v))⁻¹ := fun j hj ↦ by
    have hNj_le : N j (zActionRestrict hs ((j - ℓ : ℕ) : ℤ) ω).1 (Φ (j - ℓ) ℓ ω.1 v) ≤
        M₂_val * N ℓ ω.1 v := by
      simpa only [Nat.add_sub_of_le (by have := (Finset.mem_Icc.mp hj).1; omega : ℓ ≤ j)] using
        stable_uniform_est hadm hθ hΦ hμ hw hC_rv hbg (j - ℓ) ℓ ω hv
    have hinv := inv_anti₀
      (mul_pos (hμ.growthRatio_pos j) (traj_norm_pos_of_later hΦ ω (Finset.mem_Icc.mp hj).2 hv_ne))
      (mul_le_mul_of_nonneg_left hNj_le (hμ.growthRatio_pos j).le)
    rwa [mul_inv_rev, growthRatio_inv_eq_div] at hinv
  have hexp_le : Real.exp (Real.exp 1 * admissOpBound hadm * M₂_val / C ℓ ω) ≤
      μ_rate (ℓ + n + 1) / μ_rate (ℓ + 1) := by
    have h1 : Real.exp (Real.exp 1 * admissOpBound hadm * M₂_val / C ℓ ω) =
        (stableContractionThresh hadm L₁ L₂ η lam_bg M ℓ ω * μ_rate ℓ) / (η * μ_rate ℓ) := by
      dsimp only [stableContractionThresh, M₂_val]
      rw [mul_div_mul_right _ _ (hμ.ne_zero ℓ), mul_div_cancel_left₀ _ hμ.eta_pos.ne']
    exact (h1.trans_le (div_le_div_of_nonneg_right hN₀ (mul_pos hμ.eta_pos (hμ.pos ℓ)).le)).trans
      (div_le_div_of_nonneg_left (hμ.pos _).le (hμ.pos (ℓ + 1)) (hμ.mul_le ℓ))
  have hlog_ge : Real.exp 1 * admissOpBound hadm * M₂_val / C ℓ ω ≤
      Real.log (μ_rate (ℓ + n + 1) / μ_rate (ℓ + 1)) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp_le
  have hsum_lo := (mul_le_mul_of_nonneg_left
      (hlog_ge.trans (sum_growthDiff_div_bounds hμ (by omega : ℓ + 1 ≤ ℓ + n)).1)
      (inv_nonneg.mpr (mul_pos hM₂_pos hv_pos).le)).trans <|
    (Finset.mul_sum _ _ _).trans_le (Finset.sum_le_sum hterm_lo)
  have hT_pos : 0 < admissOpBound hadm := admissOpBound_pos hadm
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hC_pos : 0 < C ℓ ω := hC ℓ ω
  exact (le_div_of_mul_mul_le hC_pos (by positivity)
    ((mul_le_mul_of_nonneg_left hsum_lo (mul_nonneg hC_pos.le (N.nonneg _ _ _))).trans
      (stable_sum_est hadm hθ hΦ hμ hC_rv ℓ ω hn hv hv_ne))).trans_eq
    (by field_simp [hC_pos.ne', hM₂_pos.ne', hv_pos.ne', hexp_pos.ne', hT_pos.ne'])

private noncomputable def stableBlockSteps (L₁ L₂ η : ℝ) (lam_bg M : ℕ → ↥s → ℝ)
    (ℓ : ℕ) (ω : ↥s) : ℕ :=
  max 1 (Nat.ceil (Real.log (stableContractionThresh hadm L₁ L₂ η lam_bg M ℓ ω) / Real.log L₁))

private lemma stable_iter_block_est (hθ : IsMeasurePreservingZAction θ μ_meas)
    (hΦ : IsLinearNRDS θ Φ) (hμ : IsGrowthRateWith μ_rate η)
    (hw : HasGrowthWindow μ_rate q L₁ L₂) (hC_rv : IsSkewShiftRV hs C)
    (hbg : HasBoundedGrowthOn hs Φ μ_rate N lam_bg M) (r ℓ : ℕ) (ω : ↥s) {v : X}
    (hv : v ∈ stableSubspace hs Φ N ℓ ω) :
    let K := stableBlockSteps hadm L₁ L₂ η lam_bg M ℓ ω
    let gr := windowIter q ℓ (r * K)
    N gr (zActionRestrict hs ((gr - ℓ : ℕ) : ℤ) ω).1 (Φ (gr - ℓ) ℓ ω.1 v) ≤
      ((Real.exp 1)⁻¹) ^ r * N ℓ ω.1 v := by
  intro K
  obtain ⟨hN₀_rv, hN₀_gt⟩ := stableContractionThresh_rv_and_gt hadm hμ hw hC_rv hbg
  have hN₀_pow : stableContractionThresh hadm L₁ L₂ η lam_bg M ℓ ω ≤ L₁ ^ K := by
    rcases hasGrowthWindow_iff.mp hw with ⟨hL₁, _, _⟩
    have hlog_le : Real.log (stableContractionThresh hadm L₁ L₂ η lam_bg M ℓ ω) ≤
        Real.log (L₁ ^ K) := by
      rw [Real.log_pow]
      exact (div_le_iff₀ (Real.log_pos hL₁)).mp
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _)))
    simpa only [Real.exp_log (hμ.eta_pos.trans (hN₀_gt ℓ ω)),
      Real.exp_log (pow_pos (zero_lt_one.trans hL₁) K)] using Real.exp_le_exp.mpr hlog_le
  induction r with
  | zero => simp [windowIter_zero, zActionRestrict_zero hθ, hΦ.zero_apply]
  | succ j ih =>
    set gj := windowIter q ℓ (j * K)
    set gnext := windowIter q ℓ ((j + 1) * K)
    have hℓ_le_gj : ℓ ≤ gj :=
      (Nat.le_add_right ℓ (j * K)).trans (hw.le_windowIter_add ℓ (j * K))
    have hgj_le_gnext : gj ≤ gnext :=
      (hw.strictMono_windowIter ℓ).monotone (Nat.mul_le_mul_right K (Nat.le_succ j))
    have hN₀_step : stableContractionThresh hadm L₁ L₂ η lam_bg M gj
          (zActionRestrict hs ((gj - ℓ : ℕ) : ℤ) ω) * μ_rate gj ≤
        μ_rate (gj + (gnext - gj) + 1) := by
      have hpow_le : L₁ ^ K ≤ μ_rate gnext / μ_rate gj := by
        dsimp only [gnext, gj]; rw [Nat.succ_mul, windowIter_add]
        exact (hw.pow_bounds_windowIter hμ.isGrowthRate _ K).1
      rw [shift_eq_of_le hN₀_rv hθ hℓ_le_gj ω]
      exact ((le_div_iff₀ (hμ.pos gj)).mp (hN₀_pow.trans hpow_le)).trans
        (hμ.le_of_le (by omega))
    have hstep := stable_exp_inv_est hadm hθ hΦ hμ hw hC_rv hbg (gnext - gj) gj
      (zActionRestrict hs ((gj - ℓ : ℕ) : ℤ) ω) (mem_stableSubspace_of_le hθ hΦ hℓ_le_gj hv)
      hN₀_step
    rw [traj_norm_split hθ hΦ hℓ_le_gj hgj_le_gnext ω v] at hstep
    exact (hstep.trans (mul_le_mul_of_nonneg_left ih (inv_nonneg.mpr (Real.exp_pos 1).le))).trans_eq
      (by rw [pow_succ', mul_assoc])

end Complete

end StableDecayHelpers

/-- Nonuniform contraction estimate along the stable subspace `stableSubspace hs Φ N ℓ ω`: under
admissibility, a ratio-step growth window `(q, L₁, L₂)`, and upper bounded growth with respect to
`N`, there exist forward `Θ`-invariant positive random variables `D₁` and `a` such that every
trajectory starting in `V_{(ℓ, ω)}` decays at rate `(μ_rate (ℓ + n) / μ_rate ℓ) ^ (-a ℓ ω)`. -/
theorem stable_decay_of_admissible {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {θ : ℤ → Ω → Ω} {μ_meas : Measure Ω}
    (hθ : IsMeasurePreservingZAction θ μ_meas) {s : Set Ω} {hs : IsZActionInvariant θ s}
    {Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)} (hΦ : IsLinearNRDS θ Φ)
    {μ_rate : ℕ → ℝ} {η : ℝ} (hμ : IsGrowthRateWith μ_rate η)
    {q : ℕ → ℕ} {L₁ L₂ : ℝ} (hw : HasGrowthWindow μ_rate q L₁ L₂)
    {N : RandomNorm ℝ Ω X} {P : ℕ → ↥s → (X →L[ℝ] X)}
    {C : ℕ → ↥s → ℝ} {hC : ∀ (ℓ : ℕ) (ω : ↥s), 0 < C ℓ ω} (hC_rv : IsSkewShiftRV hs C)
    (hadm : IsAdmissible hs Φ μ_rate N P C hC)
    {lam_bg M : ℕ → ↥s → ℝ} (hbg : HasBoundedGrowthOn hs Φ μ_rate N lam_bg M) :
    ∃ D₁ a : ℕ → ↥s → ℝ,
      IsSkewShiftRV hs D₁ ∧ (∀ (ℓ : ℕ) (ω : ↥s), 0 < D₁ ℓ ω) ∧
      IsSkewShiftRV hs a ∧ (∀ (ℓ : ℕ) (ω : ↥s), 0 < a ℓ ω) ∧
      ∀ (n ℓ : ℕ) (ω : ↥s), ∀ v ∈ stableSubspace hs Φ N ℓ ω,
        N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (Φ n ℓ ω.1 v) ≤
          D₁ ℓ ω * (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-a ℓ ω) * N ℓ ω.1 v := by
  classical
  rcases hasGrowthWindow_iff.mp hw with ⟨_, hL₂, _⟩
  have hL₂_pos : 0 < L₂ := zero_lt_one.trans hL₂
  have hlogL₂_pos : 0 < Real.log L₂ := Real.log_pos hL₂
  obtain ⟨hM₂_rv, hM₂_ge⟩ := stableUniformBound_rv_and_one_le hadm hμ hw hC_rv hbg
  set M₂ : ℕ → ↥s → ℝ := stableUniformBound hadm L₁ L₂ η lam_bg M
  set K₀ : ℕ → ↥s → ℕ := stableBlockSteps hadm L₁ L₂ η lam_bg M
  let D₁ : ℕ → ↥s → ℝ := fun ℓ ω ↦ Real.exp 1 * M₂ ℓ ω
  let a : ℕ → ↥s → ℝ := fun ℓ ω ↦ ((K₀ ℓ ω : ℝ) * Real.log L₂)⁻¹
  have hK₀_rv : IsSkewShiftRV hs (fun ℓ ω ↦ ((K₀ ℓ ω : ℕ) : ℝ)) :=
    (((stableContractionThresh_rv_and_gt hadm hμ hw hC_rv hbg).1.log.div
      (IsSkewShiftRV.const hs (Real.log L₁)))).natCeil_max_one
  have hD₁_pos : ∀ (ℓ : ℕ) (ω : ↥s), 0 < D₁ ℓ ω := fun ℓ ω ↦
    mul_pos (Real.exp_pos 1) (zero_lt_one.trans_le (hM₂_ge ℓ ω))
  have ha_pos : ∀ (ℓ : ℕ) (ω : ↥s), 0 < a ℓ ω := fun ℓ ω ↦ inv_pos.mpr <|
    mul_pos (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))) hlogL₂_pos
  refine ⟨D₁, a, (IsSkewShiftRV.const hs (Real.exp 1)).mul hM₂_rv, hD₁_pos,
    (hK₀_rv.mul (IsSkewShiftRV.const hs (Real.log L₂))).inv, ha_pos, fun n ℓ ω v hv ↦ ?_⟩
  set K := K₀ ℓ ω
  have hK_ge : 1 ≤ K := le_max_left 1 _
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hK_ge)
  have hex_gt : ∃ m : ℕ, ℓ + n < windowIter q ℓ (m * K) := ⟨n + 1, by
    have h1 := Nat.mul_le_mul_left (n + 1) hK_ge
    have h2 := hw.le_windowIter_add ℓ ((n + 1) * K); omega⟩
  set m₀ := Nat.find hex_gt
  have hm₀_spec : ℓ + n < windowIter q ℓ (m₀ * K) := Nat.find_spec hex_gt
  have hm₀_ne : m₀ ≠ 0 := fun h0 ↦ by
    rw [h0, Nat.zero_mul, windowIter_zero] at hm₀_spec; omega
  set r := m₀ - 1
  have hr_le : windowIter q ℓ (r * K) ≤ ℓ + n :=
    Nat.le_of_not_lt (Nat.find_min hex_gt (by omega : r < m₀))
  have hr_gt : ℓ + n < windowIter q ℓ ((r + 1) * K) :=
    (Nat.sub_add_cancel (Nat.pos_of_ne_zero hm₀_ne)).symm ▸ hm₀_spec
  set gr := windowIter q ℓ (r * K)
  have hℓ_le_gr : ℓ ≤ gr := (Nat.le_add_right ℓ (r * K)).trans (hw.le_windowIter_add ℓ (r * K))
  have htail_est := stable_uniform_est hadm hθ hΦ hμ hw hC_rv hbg (ℓ + n - gr) gr
    (zActionRestrict hs ((gr - ℓ : ℕ) : ℤ) ω) (mem_stableSubspace_of_le hθ hΦ hℓ_le_gr hv)
  rw [traj_norm_split hθ hΦ hℓ_le_gr hr_le ω v, Nat.add_sub_cancel_left,
    show stableUniformBound hadm L₁ L₂ η lam_bg M gr (zActionRestrict hs ((gr - ℓ : ℕ) : ℤ) ω) =
      M₂ ℓ ω from shift_eq_of_le hM₂_rv hθ hℓ_le_gr ω] at htail_est
  have hcomb : N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (Φ n ℓ ω.1 v) ≤
      D₁ ℓ ω * ((Real.exp 1)⁻¹) ^ (r + 1) * N ℓ ω.1 v := by
    refine (htail_est.trans (mul_le_mul_of_nonneg_left
      (stable_iter_block_est hadm hθ hΦ hμ hw hC_rv hbg r ℓ ω hv)
      (zero_le_one.trans (hM₂_ge ℓ ω)))).trans_eq ?_
    dsimp only [D₁]; rw [pow_succ']; field_simp [(Real.exp_pos 1).ne']
  have hpow_decay : ((Real.exp 1)⁻¹) ^ (r + 1) ≤ (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-a ℓ ω) := by
    have hratio_le : μ_rate (ℓ + n) / μ_rate ℓ ≤ L₂ ^ ((r + 1) * K) :=
      (div_le_div_of_nonneg_right (hμ.le_of_le hr_gt.le) (hμ.pos ℓ).le).trans
        (hw.pow_bounds_windowIter hμ.isGrowthRate ℓ ((r + 1) * K)).2
    have hrpow_le := Real.rpow_le_rpow_of_nonpos (hμ.div_pos (ℓ + n) ℓ) hratio_le
      (neg_nonpos.mpr (ha_pos ℓ ω).le)
    have hlhs_eq : ((L₂ ^ ((r + 1) * K) : ℝ)) ^ (-a ℓ ω) = ((Real.exp 1)⁻¹) ^ (r + 1) := by
      have ha_eq : a ℓ ω = ((K : ℝ) * Real.log L₂)⁻¹ := rfl
      rw [← Real.rpow_natCast L₂ ((r + 1) * K), ← Real.rpow_mul hL₂_pos.le,
        Real.rpow_def_of_pos hL₂_pos, ← Real.exp_neg, ← Real.exp_nat_mul, ha_eq]
      congr 1; push_cast; field_simp [hK_pos.ne', hlogL₂_pos.ne']
    exact hlhs_eq ▸ hrpow_le
  exact hcomb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow_decay (hD₁_pos ℓ ω).le) (N.nonneg ℓ ω.1 v))

end Papers.arxiv_2410_13697
