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

public import Papers.arxiv_2410_13697.ConverseStableDecay
public import Papers.arxiv_2410_13697.ConverseUnstableDecay

/-!
# Projection Random-Norm Bound and Converse $\mu$-Dichotomy Theorem

Formalizes Lemma 3.10 (`main.tex` lines 1257--1304), continuous linear promotion of the
splitting projections
$P_{(\ell, \omega)}$, and the partial converse from admissibility and bounded $\mu$-growth to a
$\mu$-dichotomy (`\label{T52}`, Theorem 3.3, `main.tex` lines 740--755) in Section 3 of
`arXiv:2410.13697`, proved under standard Lean axioms on any measurable space $(\Omega,
\mathcal{F})$ and Banach space $X$.

## Main declarations

- `Papers.arxiv_2410_13697.splittingProj_randomNorm_bound`: Lemma 3.10 random-norm bound
  $\|P_{(\ell, \omega)} v\|_{(\ell, \omega)} \le \bar{C}(\ell, \omega) \|v\|_{(\ell, \omega)}$ via
  unit-sphere separation of $V_{(\ell, \omega)}$ and $Z_{(\ell, \omega)}$.
- `Papers.arxiv_2410_13697.splittingProjCLM`,
  `Papers.arxiv_2410_13697.splittingProjCLM_apply`,
  `Papers.arxiv_2410_13697.isIdempotentElem_splittingProjCLM`,
  `Papers.arxiv_2410_13697.ker_splittingProjCLM_eq_unstable`,
  `Papers.arxiv_2410_13697.cocycleBack_splittingProjCLM_eq_splittingBackLinear`: continuous
  linear projection family $P_{(\ell, \omega)} \in \mathcal{L}(X)$ and identification of its
  cocycle backward operator with `splittingBackLinear`.
- `Papers.arxiv_2410_13697.exists_hasMuDichotomyOn_splittingProjCLM`,
  `Papers.arxiv_2410_13697.exists_hasMuDichotomyOn_of_isAdmissible`,
  `Papers.arxiv_2410_13697.hasMuDichotomy_of_admissible`: concrete witness-level and top-level
  converse $\mu$-dichotomy theorem.

## Source correspondence

- `main.tex`, lines 1257--1304: `splittingProj_randomNorm_bound`.
- `main.tex`, lines 740--755:
  `exists_hasMuDichotomyOn_splittingProjCLM`, `exists_hasMuDichotomyOn_of_isAdmissible`,
  `hasMuDichotomy_of_admissible`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_13697

open Filter MeasureTheory Set TopologicalSpace Dynamics

section ConverseSection

variable {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [CompleteSpace X] {θ : ℤ → Ω → Ω} {μ_meas : Measure Ω}
  (hθ : IsMeasurePreservingZAction θ μ_meas) {s : Set Ω} {hs : IsZActionInvariant θ s}
  {Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)} (hΦ : IsLinearNRDS θ Φ)
  {μ_rate : ℕ → ℝ} {η : ℝ} (hμ : IsGrowthRateWith μ_rate η)
  {q : ℕ → ℕ} {L₁ L₂ : ℝ} (hw : HasGrowthWindow μ_rate q L₁ L₂)
  {N : RandomNorm ℝ Ω X} {P : ℕ → ↥s → (X →L[ℝ] X)}
  {C : ℕ → ↥s → ℝ} {hC : ∀ (ℓ : ℕ) (ω : ↥s), 0 < C ℓ ω} (hC_rv : IsSkewShiftRV hs C)
  (hadm : IsAdmissible hs Φ μ_rate N P C hC)
  {lam_bg M : ℕ → ↥s → ℝ} (hbg : HasBoundedGrowthOn hs Φ μ_rate N lam_bg M)

include hw hbg in
private lemma unified_stable_unstable_decay :
    ∃ D₀ a₀ : ℕ → ↥s → ℝ,
      IsSkewShiftRV hs D₀ ∧ (∀ (ℓ : ℕ) (ω : ↥s), 1 ≤ D₀ ℓ ω) ∧
      IsSkewShiftRV hs a₀ ∧ (∀ (ℓ : ℕ) (ω : ↥s), 0 < a₀ ℓ ω) ∧
      (∀ (n ℓ : ℕ) (ω : ↥s), ∀ u ∈ stableSubspace hs Φ N ℓ ω,
        N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (Φ n ℓ ω.1 u) ≤
          D₀ ℓ ω * (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-a₀ ℓ ω) * N ℓ ω.1 u) ∧
      ∀ (n ℓ : ℕ) (ω : ↥s),
        ∀ w ∈ unstableSubspace hadm (ℓ + n) (zActionRestrict hs (n : ℤ) ω),
          N ℓ ω.1 (splittingBackLinear hθ hΦ hμ.isGrowthRate hC_rv hadm n ℓ ω w) ≤
            D₀ ℓ ω * (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-a₀ ℓ ω) *
              N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 w := by
  obtain ⟨D₁, a, hD₁_rv, _, ha_rv, ha_pos, hst⟩ :=
    stable_decay_of_admissible hθ hΦ hμ hw hC_rv hadm hbg
  obtain ⟨D₂, b, hD₂_rv, _, hb_rv, hb_pos, hunst⟩ :=
    unstable_decay_of_admissible hθ hΦ hμ hw hC_rv hadm hbg
  let D₀ : ℕ → ↥s → ℝ := fun ℓ ω ↦ max 1 (max (D₁ ℓ ω) (D₂ ℓ ω))
  let a₀ : ℕ → ↥s → ℝ := fun ℓ ω ↦ min (a ℓ ω) (b ℓ ω)
  have hD₀_ge : ∀ (ℓ : ℕ) (ω : ↥s), 1 ≤ D₀ ℓ ω := fun _ _ ↦ le_max_left 1 _
  refine ⟨D₀, a₀, (IsSkewShiftRV.const hs 1).sup (hD₁_rv.sup hD₂_rv), hD₀_ge,
    ha_rv.inf hb_rv, fun ℓ ω ↦ lt_min (ha_pos ℓ ω) (hb_pos ℓ ω),
    fun n ℓ ω u hu ↦ ?_, fun n ℓ ω w hw_mem ↦ ?_⟩
  · have hD₁_le : D₁ ℓ ω ≤ D₀ ℓ ω := (le_max_left _ _).trans (le_max_right 1 _)
    have hrpow : (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-a ℓ ω) ≤
        (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-a₀ ℓ ω) :=
      Real.rpow_le_rpow_of_exponent_le (hμ.one_le_div_of_le (Nat.le_add_right ℓ n))
        (neg_le_neg (min_le_left _ _))
    exact (hst n ℓ ω u hu).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hD₁_le hrpow (Real.rpow_nonneg (hμ.div_pos _ _).le _)
        (zero_le_one.trans (hD₀_ge ℓ ω))) (N.nonneg _ _ _))
  · have hD₂_le : D₂ ℓ ω ≤ D₀ ℓ ω := (le_max_right _ _).trans (le_max_right 1 _)
    have hrpow : (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-b ℓ ω) ≤
        (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-a₀ ℓ ω) :=
      Real.rpow_le_rpow_of_exponent_le (hμ.one_le_div_of_le (Nat.le_add_right ℓ n))
        (neg_le_neg (min_le_right _ _))
    exact (hunst n ℓ ω w hw_mem).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hD₂_le hrpow (Real.rpow_nonneg (hμ.div_pos _ _).le _)
        (zero_le_one.trans (hD₀_ge ℓ ω))) (N.nonneg _ _ _))

private noncomputable def sepWindowSteps (L₁ : ℝ) (D₀ a₀ : ℕ → ↥s → ℝ) (ℓ : ℕ) (ω : ↥s) : ℕ :=
  max 1 (Nat.ceil (Real.log (2 * (D₀ ℓ ω * D₀ ℓ ω)) / (a₀ ℓ ω * Real.log L₁)))

private noncomputable def unitSphereSep (L₁ L₂ : ℝ) (lam_bg M D₀ a₀ : ℕ → ↥s → ℝ)
    (ℓ : ℕ) (ω : ↥s) : ℝ :=
  D₀ ℓ ω / (M ℓ ω * L₂ ^ (lam_bg ℓ ω * (sepWindowSteps L₁ D₀ a₀ ℓ ω : ℝ)))

omit [CompleteSpace X] in
include hw hbg in
private lemma isSkewShiftRV_and_pos_unitSphereSep {D₀ a₀ : ℕ → ↥s → ℝ}
    (hD₀_rv : IsSkewShiftRV hs D₀) (hD₀_ge : ∀ ℓ ω, 1 ≤ D₀ ℓ ω) (ha₀_rv : IsSkewShiftRV hs a₀) :
    IsSkewShiftRV hs (unitSphereSep L₁ L₂ lam_bg M D₀ a₀) ∧
      ∀ (ℓ : ℕ) (ω : ↥s), 0 < unitSphereSep L₁ L₂ lam_bg M D₀ a₀ ℓ ω := by
  rcases hasBoundedGrowthOn_iff.mp hbg with ⟨hlam_rv, _, hM_rv, hM_ge, _⟩
  have hL₂_pos : 0 < L₂ := zero_lt_one.trans (hasGrowthWindow_iff.mp hw).2.1
  have hm_rv : IsSkewShiftRV hs (fun ℓ ω ↦ ((sepWindowSteps L₁ D₀ a₀ ℓ ω : ℕ) : ℝ)) :=
    (((((IsSkewShiftRV.const hs 2).mul (hD₀_rv.mul hD₀_rv)).log).div
      (ha₀_rv.mul (IsSkewShiftRV.const hs (Real.log L₁))))).natCeil_max_one
  refine ⟨hD₀_rv.div (hM_rv.mul ((IsSkewShiftRV.const hs L₂).rpow (hlam_rv.mul hm_rv))),
    fun ℓ ω ↦ div_pos (zero_lt_one.trans_le (hD₀_ge ℓ ω))
      (mul_pos (zero_lt_one.trans_le (hM_ge ℓ ω)) (Real.rpow_pos_of_pos hL₂_pos _))⟩

omit [MeasurableSpace Ω] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] in
private lemma two_mul_le_inv_mul_rpow_sepWindowSteps {L₁' : ℝ} (hL₁ : 1 < L₁')
    {D₀ a₀ : ℕ → ↥s → ℝ} (hD₀_ge : ∀ ℓ ω, 1 ≤ D₀ ℓ ω) (ha₀_pos : ∀ ℓ ω, 0 < a₀ ℓ ω)
    (ℓ : ℕ) (ω : ↥s) :
    2 * D₀ ℓ ω ≤ (D₀ ℓ ω)⁻¹ * L₁' ^ (a₀ ℓ ω * (sepWindowSteps L₁' D₀ a₀ ℓ ω : ℝ)) := by
  set D := D₀ ℓ ω; set α := a₀ ℓ ω; set m := sepWindowSteps L₁' D₀ a₀ ℓ ω
  have hD_pos : 0 < D := zero_lt_one.trans_le (hD₀_ge ℓ ω)
  have hL₁_pos : 0 < L₁' := zero_lt_one.trans hL₁
  have h2D2_pos : 0 < 2 * (D * D) := by positivity
  let q_arg : ℝ := Real.log (2 * (D * D)) / (α * Real.log L₁')
  have hq_le_m : q_arg ≤ (m : ℝ) :=
    (Nat.le_ceil q_arg).trans (Nat.cast_le.mpr (le_max_right 1 (Nat.ceil q_arg)))
  have hlog_le : Real.log (2 * (D * D)) ≤ Real.log L₁' * (α * (m : ℝ)) := by
    have hceil := (div_le_iff₀ (mul_pos (ha₀_pos ℓ ω) (Real.log_pos hL₁))).mp hq_le_m
    linarith [show (m : ℝ) * (α * Real.log L₁') = Real.log L₁' * (α * (m : ℝ)) by ring]
  have hrpow_ge : 2 * (D * D) ≤ L₁' ^ (α * (m : ℝ)) := by
    rw [Real.rpow_def_of_pos hL₁_pos, ← Real.exp_log h2D2_pos]
    exact Real.exp_le_exp.mpr hlog_le
  calc 2 * D = D⁻¹ * (2 * (D * D)) := by field_simp [hD_pos.ne']
    _ ≤ D⁻¹ * L₁' ^ (α * (m : ℝ)) := mul_le_mul_of_nonneg_left hrpow_ge (inv_nonneg.mpr hD_pos.le)

include hw hbg in
private lemma unitSphereSep_le_norm_add {D₀ a₀ : ℕ → ↥s → ℝ}
    (hD₀_ge : ∀ ℓ ω, 1 ≤ D₀ ℓ ω) (ha₀_pos : ∀ ℓ ω, 0 < a₀ ℓ ω)
    (hst : ∀ (n ℓ : ℕ) (ω : ↥s), ∀ u ∈ stableSubspace hs Φ N ℓ ω,
      N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (Φ n ℓ ω.1 u) ≤
        D₀ ℓ ω * (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-a₀ ℓ ω) * N ℓ ω.1 u)
    (hunst : ∀ (n ℓ : ℕ) (ω : ↥s),
      ∀ w ∈ unstableSubspace hadm (ℓ + n) (zActionRestrict hs (n : ℤ) ω),
        N ℓ ω.1 (splittingBackLinear hθ hΦ hμ.isGrowthRate hC_rv hadm n ℓ ω w) ≤
          D₀ ℓ ω * (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-a₀ ℓ ω) *
            N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 w)
    (ℓ : ℕ) (ω : ↥s) {u z : X} (hu : u ∈ stableSubspace hs Φ N ℓ ω)
    (hz : z ∈ unstableSubspace hadm ℓ ω) (hu_norm : N ℓ ω.1 u = 1) (hz_norm : N ℓ ω.1 z = 1) :
    unitSphereSep L₁ L₂ lam_bg M D₀ a₀ ℓ ω ≤ N ℓ ω.1 (u + z) := by
  rcases hasGrowthWindow_iff.mp hw with ⟨hL₁, hL₂, _⟩
  rcases hasBoundedGrowthOn_iff.mp hbg with ⟨_, hlam_pos, _, hM_ge, hbg_est⟩
  set m := sepWindowSteps L₁ D₀ a₀ ℓ ω; set g := windowIter q ℓ m
  have hℓg : ℓ ≤ g := (Nat.le_add_right ℓ m).trans (hw.le_windowIter_add ℓ m)
  set n := g - ℓ; have hℓn : ℓ + n = g := Nat.add_sub_of_le hℓg
  set ω' := zActionRestrict hs (n : ℤ) ω; set R := μ_rate (ℓ + n) / μ_rate ℓ
  have hR_pos : 0 < R := hμ.div_pos (ℓ + n) ℓ
  have hR_bds : L₁ ^ m ≤ R ∧ R ≤ L₂ ^ m := by
    simpa only [R, hℓn] using hw.pow_bounds_windowIter hμ.isGrowthRate ℓ m
  have hD_pos : 0 < D₀ ℓ ω := zero_lt_one.trans_le (hD₀_ge ℓ ω)
  have hα_pos : 0 < a₀ ℓ ω := ha₀_pos ℓ ω
  have hu_up : N (ℓ + n) ω'.1 (Φ n ℓ ω.1 u) ≤ D₀ ℓ ω := by
    have hr_le_one : R ^ (-a₀ ℓ ω) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le (hμ.one_le_div_of_le (Nat.le_add_right ℓ n))
        (neg_nonpos.mpr hα_pos.le)).trans_eq (Real.rpow_zero R)
    calc N (ℓ + n) ω'.1 (Φ n ℓ ω.1 u)
        ≤ D₀ ℓ ω * R ^ (-a₀ ℓ ω) * N ℓ ω.1 u := hst n ℓ ω u hu
      _ = D₀ ℓ ω * R ^ (-a₀ ℓ ω) := by rw [hu_norm, mul_one]
      _ ≤ D₀ ℓ ω * 1 := mul_le_mul_of_nonneg_left hr_le_one hD_pos.le
      _ = D₀ ℓ ω := mul_one _
  have hz_lo : 2 * D₀ ℓ ω ≤ N (ℓ + n) ω'.1 (Φ n ℓ ω.1 z) := by
    have hΦz_mem : Φ n ℓ ω.1 z ∈ unstableSubspace hadm (ℓ + n) ω' :=
      (unstableSubspace_map_iter hθ hΦ hadm n ℓ ω) ▸ Submodule.mem_map_of_mem hz
    have hback := splittingBackLinear_of_mem_unstable hθ hΦ hμ.isGrowthRate hC_rv hadm n ℓ ω hz
    have h1 : 1 ≤ D₀ ℓ ω * R ^ (-a₀ ℓ ω) * N (ℓ + n) ω'.1 (Φ n ℓ ω.1 z) := by
      have hb := hunst n ℓ ω (Φ n ℓ ω.1 z) hΦz_mem
      rwa [hback, hz_norm] at hb
    have hinv_mul := mul_le_mul_of_nonneg_left h1
      (mul_nonneg (inv_nonneg.mpr hD_pos.le) (Real.rpow_nonneg hR_pos.le (a₀ ℓ ω)))
    rw [mul_one, show (D₀ ℓ ω)⁻¹ * R ^ a₀ ℓ ω *
        (D₀ ℓ ω * R ^ (-a₀ ℓ ω) * N (ℓ + n) ω'.1 (Φ n ℓ ω.1 z)) =
        ((D₀ ℓ ω)⁻¹ * D₀ ℓ ω) * (R ^ a₀ ℓ ω * R ^ (-a₀ ℓ ω)) * N (ℓ + n) ω'.1 (Φ n ℓ ω.1 z)
        by ring,
      inv_mul_cancel₀ hD_pos.ne', ← Real.rpow_add hR_pos, add_neg_cancel, Real.rpow_zero,
      one_mul, one_mul] at hinv_mul
    have hL₁_pos : 0 < L₁ := zero_lt_one.trans hL₁
    have hpow_lo : L₁ ^ (a₀ ℓ ω * (m : ℝ)) ≤ R ^ a₀ ℓ ω := by
      rw [mul_comm (a₀ ℓ ω), Real.rpow_mul hL₁_pos.le, Real.rpow_natCast]
      exact Real.rpow_le_rpow (pow_nonneg hL₁_pos.le m) hR_bds.1 hα_pos.le
    exact (two_mul_le_inv_mul_rpow_sepWindowSteps hL₁ hD₀_ge ha₀_pos ℓ ω).trans
      ((mul_le_mul_of_nonneg_left hpow_lo (inv_nonneg.mpr hD_pos.le)).trans hinv_mul)
  have hsum_lo : D₀ ℓ ω ≤ N (ℓ + n) ω'.1 (Φ n ℓ ω.1 (u + z)) := by
    have htri : N (ℓ + n) ω'.1 (Φ n ℓ ω.1 z) ≤
        N (ℓ + n) ω'.1 (Φ n ℓ ω.1 (u + z)) + N (ℓ + n) ω'.1 (Φ n ℓ ω.1 u) := by
      rw [show Φ n ℓ ω.1 z = Φ n ℓ ω.1 (u + z) - Φ n ℓ ω.1 u by rw [map_add, add_sub_cancel_left]]
      exact N.sub_le _ _ _ _
    linarith
  have hL₂_pos : 0 < L₂ := zero_lt_one.trans hL₂
  have hR_lam_up : R ^ lam_bg ℓ ω ≤ L₂ ^ (lam_bg ℓ ω * (m : ℝ)) := by
    rw [mul_comm (lam_bg ℓ ω), Real.rpow_mul hL₂_pos.le, Real.rpow_natCast]
    exact Real.rpow_le_rpow hR_pos.le hR_bds.2 (hlam_pos ℓ ω).le
  have hM_pos : 0 < M ℓ ω := zero_lt_one.trans_le (hM_ge ℓ ω)
  have hden_pos : 0 < M ℓ ω * L₂ ^ (lam_bg ℓ ω * (m : ℝ)) :=
    mul_pos hM_pos (Real.rpow_pos_of_pos hL₂_pos _)
  refine (div_le_iff₀' hden_pos).mpr (hsum_lo.trans ((hbg_est n ℓ ω (u + z)).trans ?_))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR_lam_up hM_pos.le) (N.nonneg _ _ _)

include hw hbg in
private lemma unified_decay_and_proj_bound :
    ∃ D₀ a₀ barC : ℕ → ↥s → ℝ,
      IsSkewShiftRV hs D₀ ∧ (∀ (ℓ : ℕ) (ω : ↥s), 1 ≤ D₀ ℓ ω) ∧
      IsSkewShiftRV hs a₀ ∧ (∀ (ℓ : ℕ) (ω : ↥s), 0 < a₀ ℓ ω) ∧
      IsSkewShiftRV hs barC ∧ (∀ (ℓ : ℕ) (ω : ↥s), 1 ≤ barC ℓ ω) ∧
      (∀ (n ℓ : ℕ) (ω : ↥s), ∀ u ∈ stableSubspace hs Φ N ℓ ω,
        N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (Φ n ℓ ω.1 u) ≤
          D₀ ℓ ω * (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-a₀ ℓ ω) * N ℓ ω.1 u) ∧
      (∀ (n ℓ : ℕ) (ω : ↥s),
        ∀ w ∈ unstableSubspace hadm (ℓ + n) (zActionRestrict hs (n : ℤ) ω),
          N ℓ ω.1 (splittingBackLinear hθ hΦ hμ.isGrowthRate hC_rv hadm n ℓ ω w) ≤
            D₀ ℓ ω * (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-a₀ ℓ ω) *
              N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 w) ∧
      ∀ (ℓ : ℕ) (ω : ↥s) (v : X),
        N ℓ ω.1 (splittingProjLinear hθ hΦ hμ.isGrowthRate hC_rv hadm ℓ ω v) ≤
          barC ℓ ω * N ℓ ω.1 v := by
  obtain ⟨D₀, a₀, hD₀_rv, hD₀_ge, ha₀_rv, ha₀_pos, hst, hunst⟩ :=
    unified_stable_unstable_decay hθ hΦ hμ hw hC_rv hadm hbg
  obtain ⟨hc_rv, hc_pos⟩ := isSkewShiftRV_and_pos_unitSphereSep hw hbg hD₀_rv hD₀_ge ha₀_rv
  let barC : ℕ → ↥s → ℝ := fun ℓ ω ↦ max 1 (2 / unitSphereSep L₁ L₂ lam_bg M D₀ a₀ ℓ ω)
  refine ⟨D₀, a₀, barC, hD₀_rv, hD₀_ge, ha₀_rv, ha₀_pos,
    (IsSkewShiftRV.const hs 1).sup ((IsSkewShiftRV.const hs 2).div hc_rv),
    fun _ _ ↦ le_max_left 1 _, hst, hunst, fun ℓ ω v ↦
      Dynamics.norm_proj_le_two_div_sep N ℓ ω.1
        (splittingProjLinear_mem_stable hθ hΦ hμ.isGrowthRate hC_rv hadm ℓ ω)
        (sub_splittingProjLinear_mem_unstable hθ hΦ hμ.isGrowthRate hC_rv hadm ℓ ω)
        (hc_pos ℓ ω)
        (fun u hu z hz hu1 hz1 ↦
          unitSphereSep_le_norm_add hθ hΦ hμ hw hC_rv hadm hbg hD₀_ge ha₀_pos hst hunst
            ℓ ω hu hz hu1 hz1) v⟩

include hw hbg in
/-- Under admissibility, a ratio-step growth window `(q, L₁, L₂)`, and bounded `μ_rate`-growth
with respect to `N`, there exists a forward `Θ`-invariant random variable `barC ≥ 1` bounding the
splitting projections `P_{(ℓ, ω)}` in the random norm `N`. -/
theorem splittingProj_randomNorm_bound :
    ∃ barC : ℕ → ↥s → ℝ,
      IsSkewShiftRV hs barC ∧ (∀ (ℓ : ℕ) (ω : ↥s), 1 ≤ barC ℓ ω) ∧
      ∀ (ℓ : ℕ) (ω : ↥s) (v : X),
        N ℓ ω.1 (splittingProjLinear hθ hΦ hμ.isGrowthRate hC_rv hadm ℓ ω v) ≤
          barC ℓ ω * N ℓ ω.1 v := by
  obtain ⟨_, _, barC, _, _, _, _, hbarC_rv, hbarC_ge, _, _, hbarC_est⟩ :=
    unified_decay_and_proj_bound hθ hΦ hμ hw hC_rv hadm hbg
  exact ⟨barC, hbarC_rv, hbarC_ge, hbarC_est⟩

/-! ### Continuous linear promotion of splitting projections and backward operator identity -/

include hw hbg in
private lemma exists_norm_splittingProjLinear_le (ℓ : ℕ) (ω : ↥s) :
    ∃ B : ℝ, ∀ v : X,
      ‖splittingProjLinear hθ hΦ hμ.isGrowthRate hC_rv hadm ℓ ω v‖ ≤ B * ‖v‖ := by
  obtain ⟨barC, _, hbarC_ge, hbarC_est⟩ :=
    splittingProj_randomNorm_bound hθ hΦ hμ hw hC_rv hadm hbg
  obtain ⟨c_N, hc_N, C_N, _, hN_bds⟩ := N.equiv_bounds ℓ ω.1
  refine ⟨barC ℓ ω * C_N / c_N, fun v ↦ ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀' hc_N]
  calc c_N * ‖splittingProjLinear hθ hΦ hμ.isGrowthRate hC_rv hadm ℓ ω v‖
      ≤ N ℓ ω.1 (splittingProjLinear hθ hΦ hμ.isGrowthRate hC_rv hadm ℓ ω v) := (hN_bds _).1
    _ ≤ barC ℓ ω * N ℓ ω.1 v := hbarC_est ℓ ω v
    _ ≤ barC ℓ ω * (C_N * ‖v‖) :=
        mul_le_mul_of_nonneg_left (hN_bds v).2 (zero_le_one.trans (hbarC_ge ℓ ω))
    _ = barC ℓ ω * C_N * ‖v‖ := (mul_assoc _ _ _).symm

include hθ hΦ hμ hw hC_rv hadm hbg in
/-- Continuous linear projection `P_{(ℓ, ω)} : X →L[ℝ] X` onto `stableSubspace hs Φ N ℓ ω` along
`unstableSubspace hadm ℓ ω`, promoted from `splittingProjLinear` via equivalence of `N ℓ ω.1`
with the ambient norm on `X`. -/
noncomputable def splittingProjCLM (ℓ : ℕ) (ω : ↥s) : X →L[ℝ] X :=
  (splittingProjLinear hθ hΦ hμ.isGrowthRate hC_rv hadm ℓ ω).mkContinuousOfExistsBound
    (exists_norm_splittingProjLinear_le hθ hΦ hμ hw hC_rv hadm hbg ℓ ω)

@[simp, grind =]
theorem splittingProjCLM_apply (ℓ : ℕ) (ω : ↥s) (v : X) :
    splittingProjCLM hθ hΦ hμ hw hC_rv hadm hbg ℓ ω v =
      splittingProjLinear hθ hΦ hμ.isGrowthRate hC_rv hadm ℓ ω v := by rfl

/-- Underlying linear map coercion of `splittingProjCLM ℓ ω` equals
`splittingProjLinear ... ℓ ω`. -/
@[simp]
theorem toLinearMap_splittingProjCLM (ℓ : ℕ) (ω : ↥s) :
    (splittingProjCLM hθ hΦ hμ hw hC_rv hadm hbg ℓ ω : X →ₗ[ℝ] X) =
      splittingProjLinear hθ hΦ hμ.isGrowthRate hC_rv hadm ℓ ω := by
  ext v; rfl

/-- Each `splittingProjCLM` is an idempotent continuous linear projection. -/
theorem isIdempotentElem_splittingProjCLM (ℓ : ℕ) (ω : ↥s) :
    IsIdempotentElem (splittingProjCLM hθ hΦ hμ hw hC_rv hadm hbg ℓ ω) := by
  ext v; exact splittingProjLinear_idem hθ hΦ hμ.isGrowthRate hC_rv hadm ℓ ω v

/-- Range of `splittingProjCLM` equals `stableSubspace hs Φ N ℓ ω`. -/
theorem range_splittingProjCLM_eq_stable (ℓ : ℕ) (ω : ↥s) :
    LinearMap.range (splittingProjCLM hθ hΦ hμ hw hC_rv hadm hbg ℓ ω : X →ₗ[ℝ] X) =
      stableSubspace hs Φ N ℓ ω := by
  rw [toLinearMap_splittingProjCLM, range_splittingProjLinear]

/-- Kernel of `splittingProjCLM` equals `unstableSubspace hadm ℓ ω`. -/
theorem ker_splittingProjCLM_eq_unstable (ℓ : ℕ) (ω : ↥s) :
    LinearMap.ker (splittingProjCLM hθ hΦ hμ hw hC_rv hadm hbg ℓ ω : X →ₗ[ℝ] X) =
      unstableSubspace hadm ℓ ω := by
  rw [toLinearMap_splittingProjCLM, ker_splittingProjLinear]

/-- Cocycle commutation `P_{Θ^n(ℓ, ω)} ∘ Φ(n, ℓ, ω) = Φ(n, ℓ, ω) ∘ P_{(ℓ, ω)}`. -/
theorem comm_splittingProjCLM (n ℓ : ℕ) (ω : ↥s) :
    (splittingProjCLM hθ hΦ hμ hw hC_rv hadm hbg
        (ℓ + n) (zActionRestrict hs (n : ℤ) ω)).comp (Φ n ℓ ω.1) =
      (Φ n ℓ ω.1).comp (splittingProjCLM hθ hΦ hμ hw hC_rv hadm hbg ℓ ω) := by
  ext v; exact splittingProjLinear_comm_cocycle hθ hΦ hμ.isGrowthRate hC_rv hadm n ℓ ω v

/-- Bijectivity of `Φ(n, ℓ, ω)` from `ker P_{(ℓ, ω)}` onto `ker P_{Θ^n(ℓ, ω)}`. -/
theorem isUnstableBijective_splittingProjCLM (n ℓ : ℕ) (ω : ↥s) :
    IsUnstableBijective (Φ n ℓ ω.1) (splittingProjCLM hθ hΦ hμ hw hC_rv hadm hbg ℓ ω)
      (splittingProjCLM hθ hΦ hμ hw hC_rv hadm hbg (ℓ + n) (zActionRestrict hs (n : ℤ) ω)) := by
  refine isUnstableBijective_iff.mpr ⟨fun u hu ↦ ?_, fun u hu hTu ↦ ?_, fun w hw_ker ↦ ?_⟩
  · rw [splittingProjCLM_apply] at hu ⊢
    rw [splittingProjLinear_comm_cocycle, hu, map_zero]
  · exact unstable_inj_iter hθ hΦ hC_rv hadm n ℓ ω
      ((splittingProjLinear_eq_zero_iff hθ hΦ hμ.isGrowthRate hC_rv hadm ℓ ω u).mp hu) hTu
  · obtain ⟨u, hu, hTu⟩ := unstable_surj_iter hθ hΦ hadm n ℓ ω
      ((splittingProjLinear_eq_zero_iff hθ hΦ hμ.isGrowthRate hC_rv hadm
        (ℓ + n) (zActionRestrict hs (n : ℤ) ω) w).mp hw_ker)
    exact ⟨u, (splittingProjLinear_eq_zero_iff hθ hΦ hμ.isGrowthRate hC_rv hadm ℓ ω u).mpr hu, hTu⟩

/-- Pointwise evaluation of `cocycleBack` for `splittingProjCLM` coincides with
`splittingBackLinear`. -/
@[simp]
theorem cocycleBack_splittingProjCLM_eq_splittingBackLinear (n ℓ : ℕ) (ω : ↥s) (v : X) :
    cocycleBack Φ hs (splittingProjCLM hθ hΦ hμ hw hC_rv hadm hbg) n ℓ ω v =
      splittingBackLinear hθ hΦ hμ.isGrowthRate hC_rv hadm n ℓ ω v := by
  symm
  rw [cocycleBack_def, eq_unstableBackOp_iff
    (isIdempotentElem_splittingProjCLM hθ hΦ hμ hw hC_rv hadm hbg
      (ℓ + n) (zActionRestrict hs (n : ℤ) ω))
    (isUnstableBijective_splittingProjCLM hθ hΦ hμ hw hC_rv hadm hbg n ℓ ω)]
  exact ⟨(splittingProjLinear_eq_zero_iff hθ hΦ hμ.isGrowthRate hC_rv hadm ℓ ω _).mpr
      (splittingBackLinear_mem_unstable hθ hΦ hμ.isGrowthRate hC_rv hadm n ℓ ω v),
    apply_splittingBackLinear hθ hΦ hμ.isGrowthRate hC_rv hadm n ℓ ω v⟩

/-! ### Converse from admissibility to `μ`-dichotomy -/

private lemma splittingBackLinear_sub_proj (n ℓ : ℕ) (ω : ↥s) (v : X) :
    let ω' := zActionRestrict hs (n : ℤ) ω
    splittingBackLinear hθ hΦ hμ.isGrowthRate hC_rv hadm n ℓ ω v =
      splittingBackLinear hθ hΦ hμ.isGrowthRate hC_rv hadm n ℓ ω
        (v - splittingProjLinear hθ hΦ hμ.isGrowthRate hC_rv hadm (ℓ + n) ω' v) := by
  intro ω'
  set w := v - splittingProjLinear hθ hΦ hμ.isGrowthRate hC_rv hadm (ℓ + n) ω' v
  have hw_mem : w ∈ unstableSubspace hadm (ℓ + n) ω' :=
    sub_splittingProjLinear_mem_unstable hθ hΦ hμ.isGrowthRate hC_rv hadm (ℓ + n) ω' v
  exact (eq_splittingBackLinear_iff hθ hΦ hμ.isGrowthRate hC_rv hadm n ℓ ω).mpr
    ⟨splittingBackLinear_mem_unstable hθ hΦ hμ.isGrowthRate hC_rv hadm n ℓ ω v, by
      rw [apply_splittingBackLinear,
        (splittingProjLinear_eq_zero_iff hθ hΦ hμ.isGrowthRate hC_rv hadm (ℓ + n) ω' w).mpr
          hw_mem, sub_zero]⟩

/-- Concrete witness-level converse on `s`: under admissibility on `s`, a ratio-step growth window
`(q, L₁, L₂)`, and bounded `μ_rate`-growth with respect to `N`, the promoted projection family
`splittingProjCLM` satisfies `HasMuDichotomyOn` on `s`. -/
theorem exists_hasMuDichotomyOn_splittingProjCLM :
    ∃ lam D : ℕ → ↥s → ℝ,
      HasMuDichotomyOn hs Φ μ_rate N (splittingProjCLM hθ hΦ hμ hw hC_rv hadm hbg) lam D := by
  obtain ⟨D₀, a₀, barC, hD₀_rv, hD₀_ge, ha₀_rv, ha₀_pos, hbarC_rv, hbarC_ge, hst, hunst,
    hbarC_est⟩ := unified_decay_and_proj_bound hθ hΦ hμ hw hC_rv hadm hbg
  let D : ℕ → ↥s → ℝ := fun ℓ ω ↦ D₀ ℓ ω * (1 + barC ℓ ω)
  refine ⟨a₀, D, {
    isProj := isIdempotentElem_splittingProjCLM hθ hΦ hμ hw hC_rv hadm hbg
    stronglyMeasurable_proj := fun ℓ v ↦
      stronglyMeasurable_splittingProj_omega hθ hΦ hμ.isGrowthRate hC_rv hadm ℓ v
    comm_proj := comm_splittingProjCLM hθ hΦ hμ hw hC_rv hadm hbg
    unstable_bij := isUnstableBijective_splittingProjCLM hθ hΦ hμ hw hC_rv hadm hbg
    stronglyMeasurable_back := fun n v ↦ by
      simpa only [cocycleBack_splittingProjCLM_eq_splittingBackLinear] using
        stronglyMeasurable_splittingBack hθ hΦ hμ.isGrowthRate hC_rv hadm n v
    rv_lam := ha₀_rv
    lam_pos := ha₀_pos
    rv_D := hD₀_rv.mul ((IsSkewShiftRV.const hs 1).add hbarC_rv)
    one_le_D := fun ℓ ω ↦ one_le_mul_of_one_le_of_one_le (hD₀_ge ℓ ω) (by linarith [hbarC_ge ℓ ω])
    stable_est := fun n ℓ ω v ↦ by
      have hfac_nn : 0 ≤ D₀ ℓ ω * (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-a₀ ℓ ω) :=
        mul_nonneg (zero_le_one.trans (hD₀_ge ℓ ω)) (Real.rpow_nonneg (hμ.div_pos _ _).le _)
      have hPv_le : N ℓ ω.1 (splittingProjLinear hθ hΦ hμ.isGrowthRate hC_rv hadm ℓ ω v) ≤
          (1 + barC ℓ ω) * N ℓ ω.1 v :=
        (hbarC_est ℓ ω v).trans (by nlinarith [N.nonneg ℓ ω.1 v])
      exact ((hst n ℓ ω _
        (splittingProjLinear_mem_stable hθ hΦ hμ.isGrowthRate hC_rv hadm ℓ ω v)).trans
        (mul_le_mul_of_nonneg_left hPv_le hfac_nn)).trans_eq (by dsimp [D]; ring)
    unstable_est := fun n ℓ ω v ↦ by
      set ω' := zActionRestrict hs (n : ℤ) ω
      set w := v - splittingProjLinear hθ hΦ hμ.isGrowthRate hC_rv hadm (ℓ + n) ω' v
      have hfac_nn : 0 ≤ D₀ ℓ ω * (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-a₀ ℓ ω) :=
        mul_nonneg (zero_le_one.trans (hD₀_ge ℓ ω)) (Real.rpow_nonneg (hμ.div_pos _ _).le _)
      have hw_le : N (ℓ + n) ω'.1 w ≤ (1 + barC ℓ ω) * N (ℓ + n) ω'.1 v := by
        have hsub := N.sub_le (ℓ + n) ω'.1 v
          (splittingProjLinear hθ hΦ hμ.isGrowthRate hC_rv hadm (ℓ + n) ω' v)
        have hproj := hbarC_est (ℓ + n) ω' v
        rw [hbarC_rv.shift_add hθ n ℓ ω] at hproj
        linarith
      rw [cocycleBack_splittingProjCLM_eq_splittingBackLinear,
        splittingBackLinear_sub_proj hθ hΦ hμ hC_rv hadm n ℓ ω v]
      exact ((hunst n ℓ ω w
        (sub_splittingProjLinear_mem_unstable hθ hΦ hμ.isGrowthRate hC_rv hadm (ℓ + n) ω' v)).trans
        (mul_le_mul_of_nonneg_left hw_le hfac_nn)).trans_eq (by dsimp [D]; ring)
  }⟩

include hθ hΦ hμ hw hC_rv hadm hbg in
/-- Witness-level converse dichotomy on `s`: admissibility of `(𝒴_C^Π(s), 𝒴^0(s))` together with
a ratio-step growth window `(q, L₁, L₂)` and bounded `μ_rate`-growth on `s` implies the existence
of a projection family `P'` and forward `Θ`-invariant random variables `lam, D` satisfying
`HasMuDichotomyOn hs Φ μ_rate N P' lam D`. -/
theorem exists_hasMuDichotomyOn_of_isAdmissible :
    ∃ (P' : ℕ → ↥s → (X →L[ℝ] X)) (lam D : ℕ → ↥s → ℝ),
      HasMuDichotomyOn hs Φ μ_rate N P' lam D := by
  obtain ⟨lam, D, hd⟩ := exists_hasMuDichotomyOn_splittingProjCLM hθ hΦ hμ hw hC_rv hadm hbg
  exact ⟨splittingProjCLM hθ hΦ hμ hw hC_rv hadm hbg, lam, D, hd⟩

end ConverseSection

/-- If `μ_rate` is a growth rate admitting a ratio-step growth window `(q, L₁, L₂)`,
`(𝒴_C^Π(s), 𝒴^0(s))` is admissible for `(Φ, μ_rate)` on a full-measure `θ`-invariant set `s ⊆ Ω`,
and `Φ` has bounded `μ_rate`-growth with respect to a random norm `N` on `s`, then `Φ` admits a
`μ_rate`-dichotomy with respect to `N`. -/
theorem hasMuDichotomy_of_admissible {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {θ : ℤ → Ω → Ω} {μ_meas : Measure Ω}
    (hMDS : IsMetricDynamicalSystem θ μ_meas) {Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)}
    (hΦ : IsLinearNRDS θ Φ) {μ_rate : ℕ → ℝ} (hμ : IsGrowthRate μ_rate)
    {q : ℕ → ℕ} {L₁ L₂ : ℝ} (hw : HasGrowthWindow μ_rate q L₁ L₂)
    {N : RandomNorm ℝ Ω X} {s : Set Ω} {hs : IsZActionInvariant θ s} (hfull : μ_meas sᶜ = 0)
    {P : ℕ → ↥s → (X →L[ℝ] X)} {C : ℕ → ↥s → ℝ} {hC : ∀ (ℓ : ℕ) (ω : ↥s), 0 < C ℓ ω}
    (hC_rv : IsSkewShiftRV hs C) (hadm : IsAdmissible hs Φ μ_rate N P C hC)
    {lam_bg M : ℕ → ↥s → ℝ} (hbg : HasBoundedGrowthOn hs Φ μ_rate N lam_bg M) :
    HasMuDichotomy θ μ_meas Φ μ_rate N := by
  obtain ⟨η, hμ_eta⟩ := isGrowthRate_iff.mp hμ
  exact hasMuDichotomy_iff.mpr ⟨s, hs, hfull,
    exists_hasMuDichotomyOn_of_isAdmissible hMDS.zAction hΦ hμ_eta hw hC_rv hadm hbg⟩

end Papers.arxiv_2410_13697
