module

public import Papers.arxiv_2408_01913.LocCore

/-!
# Power-Law Localization (`theorem_apl`) and Parameterized Annulus Decay

Formalizes Section 5 (`Theorem 1.2` / `\ref{apl}`) of Yunfeng Shi and Li Wen, *Green's function
estimates for quasi-periodic operators on `ℤ^d` with power-law long-range hopping*
(`arXiv:2408.01913v2`, *Advances in Mathematics* 2025, CC0 1.0), together with the parameterized
annulus-decay theorem shared with Section 6 (`DynamicalLoc.lean`).

## Main declarations

- **Parameterized annulus decay**: `exists_annulus_scale_of_gt`,
  `exists_eps_doublePhase_gap`, `annulus_enlarged_good_of_resonant`,
  `annulus_decay_of_hierarchy`.
- **Arithmetic power-law localization (`\ref{apl}`)**:
  `generalizedEigenpair_powerLaw_decay_of_finite_resonance`, `theorem_apl`,
  `amo_theorem_apl_witness`.

## Source correspondence

Corresponds to `ShiWen-manuscript.tex` (`arXiv:2408.01913v2`), Section 1.1.1 (`Theorem \ref{apl}`,
lines 273–280) and Section 5 (`\eqref{4.1}`–`\eqref{4.4}`, lines 2674–2812).

## Formalization notes

1. As documented in `ScaleBlocks.lean` (`errata_apl_complement_counterexample`) and
   `ModelWitness.lean`, line 276 defines `Θ_{τ₁}` with `"holds for finitely many n ∈ ℤ^d"` and
   line 279 writes `θ ∈ 𝕋 \ Θ_{τ₁}`, whereas line 2684 (`\eqref{4.1}`) requires
   `‖2θ + n · ω‖_𝕋 > 1 / ‖n‖^{τ₁}` for all `‖n‖ ≥ N_{s̃}` (finitely many double-phase
   resonances).
2. As documented in `Parameters.lean` (`loc_decay_bound`), the intermediate decay bound on lines
   2719 and 2724 replaces `δ_s^{α₁ / 36}` by `δ_s^{α₁ / (45 τ)}` (while `dyn_loc_decay_bound`
   and `loc_annulus_decay_bound` hold unconditionally).
-/

public section

noncomputable section

namespace Papers.arxiv_2408_01913

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### 1. Parameterized Annulus-Decay Theorem -/

section AnnulusDecay

variable {d : ℕ}

/-- Given `4 * N_{s₀}^{29} < ‖n‖`, there exists an annulus scale `s ≥ s₀` such that
`4 * N_s^{29} < ‖n‖ ≤ 4 * N_{s+1}^{29}`. -/
theorem exists_annulus_scale_of_gt {τ γ ε₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hε₀ : 0 < ε₀)
    (hδ0 : deltaSeq γ ε₀ 0 < γ)
    (hN_grow : ∀ t : ℕ, 50 * (scaleN τ γ ε₀ t : ℝ) ^ 5 < (scaleN τ γ ε₀ (t + 1) : ℝ) / 10)
    (s₀ : ℕ) {n : Fin d → ℤ} (hn : 4 * (scaleN τ γ ε₀ s₀ : ℝ) ^ 29 < ‖n‖) :
    ∃ s ≥ s₀,
      4 * (scaleN τ γ ε₀ s : ℝ) ^ 29 < ‖n‖ ∧
      ‖n‖ ≤ 4 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29 := by
  classical
  have hmono := scaleN_strictMono_of_five_lt hτ hγ hε₀ hδ0 hN_grow
  have hid : ∀ t : ℕ, t ≤ scaleN τ γ ε₀ t := fun t ↦ hmono.id_le t
  let N₁ : ℕ := Nat.ceil ‖n‖ + 1
  have hex : ∃ t : ℕ, ‖n‖ ≤ 4 * (scaleN τ γ ε₀ t : ℝ) ^ 29 := by
    refine ⟨N₁, ?_⟩
    have h1 : (1 : ℝ) ≤ (scaleN τ γ ε₀ N₁ : ℝ) :=
      Nat.one_le_cast.mpr (scaleN_pos hτ hγ hε₀ hδ0 N₁)
    have hleN : (N₁ : ℝ) ≤ (scaleN τ γ ε₀ N₁ : ℝ) := by exact_mod_cast hid N₁
    have hpow := le_self_pow₀ h1 (by omega : 29 ≠ 0)
    have hc : ‖n‖ ≤ (N₁ : ℝ) := (Nat.le_ceil ‖n‖).trans (by exact_mod_cast Nat.le_succ _)
    linarith
  let t_min : ℕ := Nat.find hex
  have ht_spec : ‖n‖ ≤ 4 * (scaleN τ γ ε₀ t_min : ℝ) ^ 29 := Nat.find_spec hex
  have hs₀_lt : s₀ < t_min := by
    by_contra hle; push Not at hle
    exact (lt_of_lt_of_le hn ht_spec).not_ge <|
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (hmono.monotone hle)) 29) (by norm_num)
  refine ⟨t_min - 1, Nat.le_pred_of_lt hs₀_lt, ?_, ?_⟩
  · by_contra hle; push Not at hle
    exact Nat.find_min hex (Nat.pred_lt (Nat.pos_of_ne_zero (by omega)).ne') hle
  · rwa [show t_min - 1 + 1 = t_min by omega]

/-- Smallness threshold `ε_dp > 0` ensuring `2 * δ_s * (11 * N_{s+1}^{29})^{τ₁} ≤ δ_s^{1/30}`
across all scales `s : ℕ` whenever `0 < τ₁ < τ`. -/
theorem exists_eps_doublePhase_gap {τ τ₁ γ : ℝ} (hτ₁0 : 0 < τ₁) (hτ₁ : τ₁ < τ) (hγ : 0 < γ) :
    ∃ ε_dp > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε_dp →
      deltaSeq γ ε₀ 0 < γ ∧ ∀ s : ℕ,
        2 * deltaSeq γ ε₀ s * (11 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29) ^ τ₁ ≤
          (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 30) := by
  have hτ : 0 < τ := hτ₁0.trans hτ₁
  let c_gap : ℝ := 29 * (τ - τ₁) / (30 * τ)
  have hc_pos : 0 < c_gap := by dsimp only [c_gap]; positivity
  let K : ℝ := 2 * (11 : ℝ) ^ τ₁ * γ ^ ((29 : ℝ) / 30)
  have hK_pos : 0 < K := by positivity
  obtain ⟨ε_dp, hε_dp, hbd⟩ := exists_eps_bound_of_ratio_bound hγ (K ^ (1 / c_gap) + 1)
  refine ⟨ε_dp, hε_dp, fun ε₀ hε₀ hle ↦ ?_⟩
  obtain ⟨hX0, h0⟩ := hbd ε₀ hε₀ hle
  refine ⟨h0, fun s ↦ ?_⟩
  set X : ℝ := γ / deltaSeq γ ε₀ s
  have hds_pos : 0 < deltaSeq γ ε₀ s := deltaSeq_pos hγ hε₀ s
  have hX_pos : 0 < X := div_pos hγ hds_pos
  have h10 : 1 < γ / deltaSeq γ ε₀ 0 := (one_lt_div (deltaSeq_pos hγ hε₀ 0)).mpr h0
  have hX_ge : K ^ (1 / c_gap) < X :=
    (by linarith : K ^ (1 / c_gap) < K ^ (1 / c_gap) + 1).trans
      (hX0.trans_le (ratio_zero_le_ratio_deltaSeq hγ hε₀ h10.le s))
  have hK_lt_Xc : K < X ^ c_gap := by
    calc K = (K ^ (1 / c_gap)) ^ c_gap := by
          rw [← Real.rpow_mul hK_pos.le, one_div_mul_cancel hc_pos.ne', Real.rpow_one]
      _ < X ^ c_gap := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hK_pos _).le hX_ge hc_pos
  have hKX_le : K * X ^ (-c_gap) ≤ 1 := by
    rw [Real.rpow_neg hX_pos.le, ← div_eq_mul_inv]
    exact (div_le_one (Real.rpow_pos_of_pos hX_pos c_gap)).mpr hK_lt_Xc.le
  have hN1_pow : ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29) ^ τ₁ ≤ X ^ (29 * τ₁ / (30 * τ)) := by
    calc ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29) ^ τ₁
        ≤ (((X ^ ((1 : ℝ) / (30 * τ))) : ℝ) ^ 29) ^ τ₁ :=
          Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg _) 29)
            (pow_le_pow_left₀ (Nat.cast_nonneg _) (scaleN_le_rpow hγ hε₀ s) 29) hτ₁0.le
      _ = X ^ (29 * τ₁ / (30 * τ)) := by
          rw [← Real.rpow_natCast _ 29, ← Real.rpow_mul hX_pos.le, ← Real.rpow_mul hX_pos.le]
          congr 1; push_cast; ring
  have hds_split : deltaSeq γ ε₀ s =
      (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 30) * (γ ^ ((29 : ℝ) / 30) * X ^ (-(29 : ℝ) / 30)) := by
    have h29 : (deltaSeq γ ε₀ s) ^ ((29 : ℝ) / 30) =
        γ ^ ((29 : ℝ) / 30) * X ^ (-(29 : ℝ) / 30) := by
      have hds_eq : deltaSeq γ ε₀ s = γ * X ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one]; dsimp only [X]; field_simp [hγ.ne', hds_pos.ne']
      rw [hds_eq, Real.mul_rpow hγ.le (Real.rpow_pos_of_pos hX_pos _).le,
        ← Real.rpow_mul hX_pos.le]
      congr 2; ring
    rw [← h29, ← Real.rpow_add hds_pos, show (1 : ℝ) / 30 + (29 : ℝ) / 30 = 1 by norm_num,
      Real.rpow_one]
  have h11 : (11 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29) ^ τ₁ =
      (11 : ℝ) ^ τ₁ * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29) ^ τ₁ :=
    Real.mul_rpow (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 29)
  have hX_exp : X ^ (-(29 : ℝ) / 30) * X ^ (29 * τ₁ / (30 * τ)) = X ^ (-c_gap) := by
    rw [← Real.rpow_add hX_pos]; congr 1; dsimp only [c_gap]; field_simp [hτ.ne']; ring
  calc 2 * deltaSeq γ ε₀ s * (11 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29) ^ τ₁
      = (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 30) *
          (2 * (11 : ℝ) ^ τ₁ * γ ^ ((29 : ℝ) / 30) *
            (X ^ (-(29 : ℝ) / 30) * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29) ^ τ₁)) := by
        conv_lhs => rw [hds_split, h11]
        ring
    _ ≤ (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 30) * (K * X ^ (-c_gap)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hds_pos.le _)
        calc 2 * (11 : ℝ) ^ τ₁ * γ ^ ((29 : ℝ) / 30) *
              (X ^ (-(29 : ℝ) / 30) * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29) ^ τ₁)
            ≤ 2 * (11 : ℝ) ^ τ₁ * γ ^ ((29 : ℝ) / 30) *
                (X ^ (-(29 : ℝ) / 30) * X ^ (29 * τ₁ / (30 * τ))) := by gcongr
          _ = K * X ^ (-c_gap) := by rw [hX_exp]
    _ ≤ (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 30) * 1 :=
        mul_le_mul_of_nonneg_left hKX_le (Real.rpow_nonneg hds_pos.le _)
    _ = (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 30) := mul_one _

/-- Annulus goodness at scale `s ≥ 1`: enlarging `U_s^* = Λ_{10 N_{s+1}^{29}} \ Λ_{3 N_s^{29}}`
via `exists_nested_enlargement` yields an `s`-good set `Utilde_star` whenever `QSet H ω γ ε₀ θ s`
meets the ball of radius `2 * N_s^{29}`, `(deltaSeq γ ε₀ s)^{1/30} ≤ A`, `2 * δ_s *
(11 * N_{s+1}^{29})^{τ₁} ≤ δ_s^{1/30}`, and the double-phase lower bound holds on
`[N_s, 11 * N_{s+1}^{29}]`. -/
theorem annulus_enlarged_good_of_resonant {ω : Fin d → ℝ} {τ τ₁ γ ε₀ A : ℝ}
    (hτ : 1 < τ) (hτ₁0 : 0 ≤ τ₁) (hγ : 0 < γ) (hε₀ : 0 < ε₀) (hδ0 : deltaSeq γ ε₀ 0 < γ)
    (hN_grow : ∀ t : ℕ, 50 * (scaleN τ γ ε₀ t : ℝ) ^ 5 < (scaleN τ γ ε₀ (t + 1) : ℝ) / 10)
    (hω : IsDiophantine τ γ ω)
    {H : ScaleHierarchy d} {s : ℕ} (hs : 1 ≤ s)
    (hA : ∀ t ∈ Finset.Icc 1 s, ScalePropA H ω τ γ ε₀ t)
    (hC : ∀ t ∈ Finset.Icc 1 s, ScalePropC H ω γ ε₀ t) {θ : ℝ}
    (hδA : (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 30) ≤ A)
    (hdp_gap : 2 * deltaSeq γ ε₀ s * (11 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29) ^ τ₁ ≤
      (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 30))
    (hk₀ : ∃ k₀ ∈ QSet H ω γ ε₀ θ s, ‖k₀‖ ≤ 2 * (scaleN τ γ ε₀ s : ℝ) ^ 29)
    (hdp : ∀ m : Fin d → ℤ, (scaleN τ γ ε₀ s : ℝ) ≤ ‖m‖ →
      ‖m‖ ≤ 11 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29 →
      A / ‖m‖ ^ τ₁ < torusRealNorm (2 * θ + dotOmega m ω)) :
    let U_star : Finset (Fin d → ℤ) :=
      latticeBoxFinset (10 * scaleN τ γ ε₀ (s + 1) ^ 29) \
        latticeBoxFinset (3 * scaleN τ γ ε₀ s ^ 29)
    ∃ Utilde_star : Finset (Fin d → ℤ),
      U_star ⊆ Utilde_star ∧
      (∀ x ∈ Utilde_star, ∃ y ∈ U_star, ‖x - y‖ ≤ 50 * (scaleN τ γ ε₀ s : ℝ) ^ 5) ∧
      IsGoodAtScale H ω γ ε₀ s θ Utilde_star := by
  intro U_star
  have hτ_pos : 0 < τ := zero_lt_one.trans hτ
  obtain ⟨Utilde_star, hsub, hnear, hclosed⟩ :=
    exists_nested_enlargement hτ_pos hγ hε₀ hδ0 hN_grow s hA θ U_star
  refine ⟨Utilde_star, hsub, hnear, isGoodAtScale_of_disjoint_qSet
    (fun t ht ↦ ⟨hA t ht, hC t ht⟩) hclosed fun l hl hsub_l ↦ ?_⟩
  have hs_mem : s ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨hs, le_rfl⟩
  have hAs := hA s hs_mem
  obtain ⟨z, hz⟩ := omegaTildeBlock_nonempty_of_propAC
    (Or.inr ⟨hAs, hC s hs_mem⟩) (hl.elim And.left And.left)
  have hz_in : z ∈ Utilde_star := hsub_l hz
  obtain ⟨y, hy_in, hzy⟩ := hnear z hz_in
  have hy_mem := Finset.mem_sdiff.mp hy_in
  have hy_ub : ‖y‖ ≤ 10 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29 := by
    have h := norm_le_of_mem_latticeBoxFinset hy_mem.1
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
    exact h
  have hy_lb : 3 * (scaleN τ γ ε₀ s : ℝ) ^ 29 < ‖y‖ := by
    by_contra hle; push Not at hle
    exact hy_mem.2 <| mem_latticeBoxFinset_of_norm_le <| by
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; exact hle
  have hNs_gt : (500 : ℝ) < (scaleN τ γ ε₀ s : ℝ) :=
    scaleN_gt_five_hundred hτ_pos hγ hε₀ hδ0 hN_grow hs
  have hNs1_gt : (500 : ℝ) < (scaleN τ γ ε₀ (s + 1) : ℝ) :=
    scaleN_gt_five_hundred hτ_pos hγ hε₀ hδ0 hN_grow (Nat.le_add_left 1 s)
  have hNs_1 : (1 : ℝ) ≤ (scaleN τ γ ε₀ s : ℝ) := by linarith
  have hNs1_1 : (1 : ℝ) ≤ (scaleN τ γ ε₀ (s + 1) : ℝ) := by linarith
  have h50_s : 50 * (scaleN τ γ ε₀ s : ℝ) ^ 5 < (scaleN τ γ ε₀ (s + 1) : ℝ) / 10 := hN_grow s
  have h50_prev : 50 * (scaleN τ γ ε₀ (s - 1) : ℝ) ^ 5 < (scaleN τ γ ε₀ s : ℝ) / 10 := by
    have hg := hN_grow (s - 1); rwa [show s - 1 + 1 = s by omega] at hg
  have hzk : ‖intToReal z - l‖ ≤
      (scaleN τ γ ε₀ s : ℝ) ^ 5 + 50 * (scaleN τ γ ε₀ (s - 1) : ℝ) ^ 5 :=
    norm_le_of_mem_btilde_tpl hτ_pos hγ hε₀ hδ0 hAs (mem_omegaTildeBlock.mp hz)
  have hNs_le5 : (scaleN τ γ ε₀ s : ℝ) ≤ (scaleN τ γ ε₀ s : ℝ) ^ 5 :=
    le_self_pow₀ hNs_1 (by omega : 5 ≠ 0)
  have hNs_6_le29 : (scaleN τ γ ε₀ s : ℝ) ^ 6 ≤ (scaleN τ γ ε₀ s : ℝ) ^ 29 :=
    pow_le_pow_right₀ hNs_1 (by omega : 6 ≤ 29)
  have hNs1_le29 : (scaleN τ γ ε₀ (s + 1) : ℝ) ≤ (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29 :=
    le_self_pow₀ hNs1_1 (by omega : 29 ≠ 0)
  have hNs_lt_s1 : (scaleN τ γ ε₀ s : ℝ) < (scaleN τ γ ε₀ (s + 1) : ℝ) / 500 := by
    linarith [show 50 * (scaleN τ γ ε₀ s : ℝ) ≤ 50 * (scaleN τ γ ε₀ s : ℝ) ^ 5 by linarith]
  have hNs_29_le : (scaleN τ γ ε₀ s : ℝ) ^ 29 ≤ (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29 / 4 := by
    have h2 : 2 * (scaleN τ γ ε₀ s : ℝ) ≤ (scaleN τ γ ε₀ (s + 1) : ℝ) := by linarith
    have h29 : (2 * (scaleN τ γ ε₀ s : ℝ)) ^ 29 ≤ (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29 :=
      pow_le_pow_left₀ (by positivity) h2 29
    have h4_le : 4 * (scaleN τ γ ε₀ s : ℝ) ^ 29 ≤ 2 ^ 29 * (scaleN τ γ ε₀ s : ℝ) ^ 29 :=
      mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (zero_le_one.trans hNs_1) 29)
    rw [mul_pow] at h29
    linarith
  have htri_z_ub : ‖z‖ ≤ ‖z - y‖ + ‖y‖ := by simpa using norm_add_le (z - y) y
  have htri_z_lb : ‖y‖ ≤ ‖z‖ + ‖z - y‖ := by
    calc ‖y‖ = ‖z - (z - y)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖z‖ + ‖z - y‖ := norm_sub_le z (z - y)
  have htri_l_ub : ‖l‖ ≤ ‖intToReal z‖ + ‖intToReal z - l‖ := by
    calc ‖l‖ = ‖intToReal z - (intToReal z - l)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖intToReal z‖ + ‖intToReal z - l‖ := norm_sub_le _ _
  have htri_l_lb : ‖intToReal z‖ ≤ ‖l‖ + ‖intToReal z - l‖ := by
    calc ‖intToReal z‖ = ‖l + (intToReal z - l)‖ := by rw [add_sub_cancel]
      _ ≤ ‖l‖ + ‖intToReal z - l‖ := norm_add_le _ _
  rw [norm_intToReal] at htri_l_ub htri_l_lb
  have h500_pow5 : 500 * (scaleN τ γ ε₀ s : ℝ) ^ 5 ≤ (scaleN τ γ ε₀ s : ℝ) ^ 29 := by
    calc 500 * (scaleN τ γ ε₀ s : ℝ) ^ 5
        ≤ (scaleN τ γ ε₀ s : ℝ) * (scaleN τ γ ε₀ s : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_right hNs_gt.le (by positivity)
      _ = (scaleN τ γ ε₀ s : ℝ) ^ 6 := by ring
      _ ≤ (scaleN τ γ ε₀ s : ℝ) ^ 29 := hNs_6_le29
  have hl_ub : ‖l‖ ≤ (21 / 2 : ℝ) * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29 := by
    linarith [show (0 : ℝ) ≤ (scaleN τ γ ε₀ s : ℝ) ^ 5 by positivity]
  have hl_lb : (11 / 4 : ℝ) * (scaleN τ γ ε₀ s : ℝ) ^ 29 < ‖l‖ := by
    linarith [show (0 : ℝ) ≤ (scaleN τ γ ε₀ s : ℝ) ^ 5 by positivity]
  obtain ⟨k₀, hk₀, hk₀_norm⟩ := hk₀
  have hsum_ub : ‖l‖ + ‖k₀‖ ≤ 11 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29 := by linarith
  have hsub_lb : (scaleN τ γ ε₀ s : ℝ) ≤ ‖l‖ - ‖k₀‖ := by
    have h4 : 4 * (scaleN τ γ ε₀ s : ℝ) ≤ (scaleN τ γ ε₀ s : ℝ) ^ 29 := by
      have h28 : (4 : ℝ) ≤ (scaleN τ γ ε₀ s : ℝ) ^ 28 :=
        (by norm_num : (4 : ℝ) ≤ 500 ^ 28).trans (pow_le_pow_left₀ (by norm_num) hNs_gt.le 28)
      calc 4 * (scaleN τ γ ε₀ s : ℝ)
          ≤ (scaleN τ γ ε₀ s : ℝ) ^ 28 * (scaleN τ γ ε₀ s : ℝ) :=
            mul_le_mul_of_nonneg_right h28 (by positivity)
        _ = (scaleN τ γ ε₀ s : ℝ) ^ 29 := by ring
    linarith
  have hsame_branch : ∀ {w : ℂ}, k₀ ∈ H.P_set θ s →
      torusComplexNorm (((θ + realDotOmega k₀ ω : ℝ) : ℂ) + w) < deltaSeq γ ε₀ s →
      torusComplexNorm (((θ + realDotOmega l ω : ℝ) : ℂ) + w) < deltaSeq γ ε₀ s → False := by
    intro w hk₀P hk₀_res hl_res
    have hl_ne : l ≠ k₀ := fun h ↦ by subst h; linarith
    obtain ⟨m, hm⟩ := exists_intToReal_eq_sub_of_mem_shiftedLattice
      (hAs.P_sub θ (hl.elim And.left And.left)) (hAs.P_sub θ hk₀P)
    have hm0 : m ≠ 0 := fun h ↦ hl_ne (sub_eq_zero.mp (hm.symm.trans (by ext i; simp [h])))
    have hm_pos : 0 < ‖m‖ := norm_pos_iff.mpr hm0
    have hdio := (isDiophantine_def τ γ ω).mp hω |>.2 m hm0
    have hlt : torusRealNorm (dotOmega m ω) < 2 * deltaSeq γ ε₀ s := by
      rw [← torusComplexNorm_ofReal, show (dotOmega m ω : ℂ) =
          (((θ + realDotOmega l ω : ℝ) : ℂ) + w) - (((θ + realDotOmega k₀ ω : ℝ) : ℂ) + w) by
        rw [← realDotOmega_intCast, ← intToReal_def, hm, realDotOmega_sub]; push_cast; ring]
      linarith [torusComplexNorm_sub_le
        (((θ + realDotOmega l ω : ℝ) : ℂ) + w) (((θ + realDotOmega k₀ ω : ℝ) : ℂ) + w)]
    have hdiv : γ / (2 * deltaSeq γ ε₀ s) < ‖m‖ ^ τ :=
      (div_lt_iff₀' (by positivity [deltaSeq_pos hγ hε₀ s])).mpr <| by
        have h1 : γ ≤ torusRealNorm (dotOmega m ω) * ‖m‖ ^ τ := by
          rwa [div_le_iff₀ (Real.rpow_pos_of_pos hm_pos τ)] at hdio
        linarith [mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos hm_pos τ)]
    have hm_gt : (γ / (2 * deltaSeq γ ε₀ s)) ^ (1 / τ) < ‖m‖ := by
      calc (γ / (2 * deltaSeq γ ε₀ s)) ^ (1 / τ) < (‖m‖ ^ τ) ^ (1 / τ) :=
            Real.rpow_lt_rpow (by positivity [deltaSeq_pos hγ hε₀ s]) hdiv (by positivity)
        _ = ‖m‖ := by rw [← Real.rpow_mul hm_pos.le, mul_one_div_cancel hτ_pos.ne', Real.rpow_one]
    have hN1_pow30 : (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 30 ≤ (γ / deltaSeq γ ε₀ s) ^ (1 / τ) := by
      have hds := deltaSeq_pos hγ hε₀ s
      calc (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 30
          ≤ ((γ / deltaSeq γ ε₀ s) ^ ((1 : ℝ) / (30 * τ))) ^ (30 : ℕ) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (scaleN_le_rpow hγ hε₀ s) 30
        _ = (γ / deltaSeq γ ε₀ s) ^ (1 / τ) := by
            rw [← Real.rpow_natCast _ 30, ← Real.rpow_mul (div_pos hγ hds).le]
            congr 1; push_cast; field_simp [hτ_pos.ne']
    have h2_inv : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / τ)) := by
      have h12 : (2 : ℝ) ^ (-1 : ℝ) ≤ (2 : ℝ) ^ (-(1 / τ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (neg_le_neg ((div_le_one hτ_pos).mpr hτ.le))
      simpa [Real.rpow_neg_one] using h12
    have hsep_big : 11 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29 <
        (γ / (2 * deltaSeq γ ε₀ s)) ^ (1 / τ) := by
      have hds := deltaSeq_pos hγ hε₀ s
      have hsplit : (γ / (2 * deltaSeq γ ε₀ s)) ^ (1 / τ) =
          (2 : ℝ) ^ (-(1 / τ)) * (γ / deltaSeq γ ε₀ s) ^ (1 / τ) := by
        rw [show γ / (2 * deltaSeq γ ε₀ s) = (2 : ℝ)⁻¹ * (γ / deltaSeq γ ε₀ s) by ring,
          Real.mul_rpow (by norm_num) (div_pos hγ hds).le, ← Real.rpow_neg_one,
          ← Real.rpow_mul (by norm_num)]
        congr 2; ring
      have h1 : (1 / 2 : ℝ) * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 30 ≤
          (γ / (2 * deltaSeq γ ε₀ s)) ^ (1 / τ) := by
        rw [hsplit]
        exact mul_le_mul h2_inv hN1_pow30 (by positivity) (by positivity)
      have h2 : 11 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29 <
          (1 / 2 : ℝ) * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 30 := by
        have hlt11 : (11 : ℝ) < (1 / 2 : ℝ) * (scaleN τ γ ε₀ (s + 1) : ℝ) := by linarith
        calc 11 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29
            < ((1 / 2 : ℝ) * (scaleN τ γ ε₀ (s + 1) : ℝ)) * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29 :=
              mul_lt_mul_of_pos_right hlt11 (pow_pos (zero_lt_one.trans_le hNs1_1) 29)
          _ = (1 / 2 : ℝ) * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 30 := by ring
      exact h2.trans_le h1
    have hm_le : ‖m‖ ≤ 11 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29 := by
      rw [← norm_intToReal, hm]
      exact (norm_sub_le l k₀).trans hsum_ub
    linarith
  have hopp_branch : ∀ {w : ℂ}, k₀ ∈ H.P_set θ s →
      torusComplexNorm (((θ + realDotOmega k₀ ω : ℝ) : ℂ) + w) +
        torusComplexNorm (((θ + realDotOmega l ω : ℝ) : ℂ) - w) <
        2 * deltaSeq γ ε₀ s → False := by
    intro w hk₀P hres_sum
    obtain ⟨m, hm⟩ := exists_intToReal_eq_add_of_mem_shiftedLattice
      (hAs.P_sub θ (hl.elim And.left And.left)) (hAs.P_sub θ hk₀P)
    have hm_lb : (scaleN τ γ ε₀ s : ℝ) ≤ ‖m‖ := by
      rw [← norm_intToReal, hm]
      have htri : ‖l‖ ≤ ‖l + k₀‖ + ‖k₀‖ := by simpa using norm_sub_le (l + k₀) k₀
      linarith
    have hm_ub : ‖m‖ ≤ 11 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29 := by
      rw [← norm_intToReal, hm]
      exact (norm_add_le l k₀).trans hsum_ub
    have hdp_m := hdp m hm_lb hm_ub
    have htorus_lt : torusRealNorm (2 * θ + dotOmega m ω) < 2 * deltaSeq γ ε₀ s := by
      rw [← torusComplexNorm_ofReal, show ((2 * θ + dotOmega m ω : ℝ) : ℂ) =
          (((θ + realDotOmega l ω : ℝ) : ℂ) - w) +
            (((θ + realDotOmega k₀ ω : ℝ) : ℂ) + w) by
        rw [← realDotOmega_intCast, ← intToReal_def, hm, realDotOmega_add]; push_cast; ring]
      exact (torusComplexNorm_add_le _ _).trans_lt (by linarith)
    have hm_pos : 0 < ‖m‖ := (zero_lt_one.trans_le hNs_1).trans_le hm_lb
    have hm_τ_le : ‖m‖ ^ τ₁ ≤ (11 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29) ^ τ₁ :=
      Real.rpow_le_rpow hm_pos.le hm_ub hτ₁0
    have hA_lt : A < 2 * deltaSeq γ ε₀ s * ‖m‖ ^ τ₁ := by
      rw [div_lt_iff₀ (Real.rpow_pos_of_pos hm_pos _)] at hdp_m
      exact hdp_m.trans (mul_lt_mul_of_pos_right htorus_lt (Real.rpow_pos_of_pos hm_pos _))
    have hA_lt2 : A < 2 * deltaSeq γ ε₀ s * (11 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29) ^ τ₁ :=
      hA_lt.trans_le (mul_le_mul_of_nonneg_left hm_τ_le (by positivity [deltaSeq_pos hγ hε₀ s]))
    exact not_lt_of_ge (hdp_gap.trans hδA) hA_lt2
  rcases hk₀ with ⟨hk₀P, hk₀_res⟩ | ⟨hk₀P, hk₀_res⟩ <;>
    rcases hl with ⟨_, hl_res⟩ | ⟨_, hl_res⟩
  · exact hsame_branch hk₀P hk₀_res hl_res
  · exact hopp_branch hk₀P (add_lt_add hk₀_res hl_res |>.trans_eq (by ring))
  · exact hopp_branch (w := -H.θ_seq s) hk₀P
      (by simpa [← sub_eq_add_neg, sub_neg_eq_add] using
        (add_lt_add hk₀_res hl_res).trans_eq (by ring))
  · exact hsame_branch (w := -H.θ_seq s) hk₀P
      (by simpa [← sub_eq_add_neg] using hk₀_res) (by simpa [← sub_eq_add_neg] using hl_res)

/-- Parameterized annulus-decay theorem (shared with dynamical localization):
if `1 ≤ s`, `(deltaSeq γ ε₀ s) ^ (1 / 30) ≤ A`, `QSet H ω γ ε₀ θ s` meets the ball of radius
`2 * N_s^{29}`, and `A / ‖m‖ ^ τ₁ < ‖2 θ + m · ω‖_𝕋` holds on `[N_s, 11 * N_{s+1}^{29}]`, then
every polynomially bounded solution `ψ` (`‖ψ m‖ ≤ C_ψ * (1 + ‖m‖)^d`) of `shiftedOp ψ = 0`
satisfies `‖ψ n‖ < C_ψ * (1 + ‖n‖) ^ (-(α₁ / 60))` on `4 * N_s^{29} < ‖n‖ ≤ 8 * N_{s+1}^{29}`. -/
theorem annulus_decay_of_hierarchy {R κ₁ κ₂ τ τ₁ γ α₀ α₁ W_norm : ℝ}
    {v : ℂ → ℂ} (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (hd : 1 ≤ d)
    (hdα₀ : (d : ℝ) < α₀) (hα₀ : α₀ < τ) (hα₁ : 2200 * τ < α₁)
    (hτ₁0 : 0 < τ₁) (hτ₁ : τ₁ < τ) (hγ : 0 < γ) (hW0 : 0 ≤ W_norm) :
    ∃ ε_bound > 0, ∀ {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ} {ε E : ℂ} {ε₀ : ℝ},
      IsDiophantine τ γ ω →
      (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞)) < ⊤ →
      sobolevNorm (α₁ + α₀) (hoppingOp φ) ≤ ENNReal.ofReal W_norm →
      0 < ε₀ → ε₀ ≤ ε_bound → ‖ε‖ ≤ ε₀ →
      ∀ {H : ScaleHierarchy d},
        (∀ s ≥ 1, SatisfiesPAtScale H R v ω φ ε E τ γ ε₀ α₁ s) →
      ∀ {θ A C_ψ : ℝ} {ψ : (Fin d → ℤ) → ℂ},
        0 < A → 0 < C_ψ →
        (∀ m : Fin d → ℤ, ‖ψ m‖ ≤ C_ψ * (1 + ‖m‖) ^ d) →
        (∀ m : Fin d → ℤ,
          Summable (fun k ↦ opEntry (shiftedOp v ω φ ε (θ : ℂ) E) m k * ψ k) ∧
          (∑' k, opEntry (shiftedOp v ω φ ε (θ : ℂ) E) m k * ψ k) = 0) →
        ∀ {s : ℕ}, 1 ≤ s →
          (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 30) ≤ A →
          (∃ k₀ ∈ QSet H ω γ ε₀ θ s, ‖k₀‖ ≤ 2 * (scaleN τ γ ε₀ s : ℝ) ^ 29) →
          (∀ m : Fin d → ℤ,
            (scaleN τ γ ε₀ s : ℝ) ≤ ‖m‖ →
            ‖m‖ ≤ 11 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29 →
            A / ‖m‖ ^ τ₁ < torusRealNorm (2 * θ + dotOmega m ω)) →
          ∀ n : Fin d → ℤ,
            4 * (scaleN τ γ ε₀ s : ℝ) ^ 29 < ‖n‖ →
            ‖n‖ ≤ 8 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29 →
            ‖ψ n‖ < C_ψ * (1 + ‖n‖) ^ (-(α₁ / 60)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hd)
  have hτ_pos : 0 < τ := hd_pos.trans (hdα₀.trans hα₀)
  have hτ_gt1 : 1 < τ := lt_of_le_of_lt (by exact_mod_cast hd) (hdα₀.trans hα₀)
  have hdτ : (d : ℝ) < τ := hdα₀.trans hα₀
  have hα₀_pos : 0 < α₀ := hd_pos.trans hdα₀
  have hα₁_pos : 0 < α₁ := lt_trans (by positivity) hα₁
  have hd_lt_α₁ : (d : ℝ) < α₁ := lt_trans hdτ (by linarith)
  let C_ann : ℝ :=
    9 ^ (α₁ / 60) * (7 ^ d * 2 ^ (α₁ - (d : ℝ)) + 6 ^ α₁ * 12 ^ d) * (W_norm + 1)
  have hC_ann : 0 < C_ann := by positivity
  obtain ⟨ε_geom, hε_g, hGeom⟩ := exists_eps_geom_bounds hτ_pos hγ
  obtain ⟨ε_dp, hε_dp, hDp⟩ := exists_eps_doublePhase_gap hτ₁0 hτ₁ hγ
  obtain ⟨ε_ann, hε_ann, hAnn⟩ := loc_annulus_decay_bound (d := d) (C := C_ann) hdτ hα₁ hγ hC_ann
  refine ⟨min (min ε_geom ε_dp) (min ε_ann 1), by positivity, ?_⟩
  intro ω φ ε E ε₀ hω hφ hW hε₀ hle hε H hP θ A C_ψ ψ hA_pos hCψ hpoly heq s hs
    hδA hk₀ hdp n hn_lb hn_ub
  have hle_g : ε₀ ≤ ε_geom := (hle.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hle_dp : ε₀ ≤ ε_dp := (hle.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hle_ann : ε₀ ≤ ε_ann := (hle.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hε_le_one : ε₀ ≤ 1 := (hle.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hγ1 : γ ≤ 1 := (gamma_le_half_of_isDiophantine hd hω).trans (by norm_num)
  obtain ⟨hδ0_min, hN_grow, _⟩ := hGeom ε₀ hε₀ hle_g
  have hδ0 : deltaSeq γ ε₀ 0 < γ := hδ0_min.trans_le (min_le_left _ _)
  obtain ⟨_, hdp_gap⟩ := hDp ε₀ hε₀ hle_dp
  obtain ⟨Utilde_star, hU_sub, hU_near, hgood⟩ := annulus_enlarged_good_of_resonant
    hτ_gt1 hτ₁0.le hγ hε₀ hδ0 hN_grow hω hs (fun t ht ↦ (hP t (Finset.mem_Icc.mp ht).1).propA)
    (fun t ht ↦ (hP t (Finset.mem_Icc.mp ht).1).propC) hδA (hdp_gap s) hk₀ hdp
  obtain ⟨hinv, _, hg0_lt, hgα_lt⟩ := (hP s hs).propE.good_set θ Utilde_star hgood
  obtain ⟨hsum_hop, htsum_hop⟩ := hopping_tsum_le_of_sobolevNorm hW0 hφ hW
  have hNs_gt : (500 : ℝ) < (scaleN τ γ ε₀ s : ℝ) :=
    scaleN_gt_five_hundred hτ_pos hγ hε₀ hδ0 hN_grow hs
  have hNs1_gt : (500 : ℝ) < (scaleN τ γ ε₀ (s + 1) : ℝ) :=
    scaleN_gt_five_hundred hτ_pos hγ hε₀ hδ0 hN_grow (Nat.le_add_left 1 s)
  have hNs_1 : (1 : ℝ) ≤ (scaleN τ γ ε₀ s : ℝ) := by linarith
  have hNs1_1 : (1 : ℝ) ≤ (scaleN τ γ ε₀ (s + 1) : ℝ) := by linarith
  let R_s : ℝ := (scaleN τ γ ε₀ s : ℝ) ^ 29
  let R_s1 : ℝ := (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29
  have hRs_1 : 1 ≤ R_s := one_le_pow₀ hNs_1
  have hRs1_1 : 1 ≤ R_s1 := one_le_pow₀ hNs1_1
  have hRs_pos : 0 < R_s := zero_lt_one.trans_le hRs_1
  have hRs1_pos : 0 < R_s1 := zero_lt_one.trans_le hRs1_1
  have hRs_le_s1 : R_s ≤ R_s1 := by
    have hmono := scaleN_strictMono_of_five_lt hτ_pos hγ hε₀ hδ0 hN_grow
    exact pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (hmono.monotone (Nat.le_succ s))) 29
  have h50_le_s1 : 50 * (scaleN τ γ ε₀ s : ℝ) ^ 5 ≤ R_s1 := by
    have h1 := hN_grow s
    have h2 := le_self_pow₀ hNs1_1 (by omega : 29 ≠ 0)
    linarith
  have hn_mem : n ∈ Utilde_star := by
    refine hU_sub (Finset.mem_sdiff.mpr ⟨mem_latticeBoxFinset_of_norm_le ?_, fun hmem ↦ ?_⟩)
    · simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact hn_ub.trans (by linarith [hRs1_pos])
    · have h := norm_le_of_mem_latticeBoxFinset hmem
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
      linarith
  have hds_pos : 0 < deltaSeq γ ε₀ s := deltaSeq_pos hγ hε₀ s
  have hds_lt1 : deltaSeq γ ε₀ s < 1 := deltaSeq_lt_one hγ hγ1 hε₀ hδ0 s
  have hG0_le : sobolevNorm 0 (greenOp (Utilde_star : Set (Fin d → ℤ))
      (shiftedOp v ω φ ε (θ : ℂ) E)) ≤
      ENNReal.ofReal
        (((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ * (deltaSeq γ ε₀ s) ^ (-(14 : ℝ) / 3)) := by
    have h1 : (deltaSeq γ ε₀ s) ^ (-(32 : ℝ) / 15) ≤ (deltaSeq γ ε₀ s) ^ (-(14 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_ge hds_pos hds_lt1.le (by norm_num)
    have h2 : (1 : ℝ) ≤ ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ :=
      Real.one_le_rpow (one_le_pow₀ hNs_1) hα₁_pos.le
    exact hg0_lt.le.trans <| ENNReal.ofReal_le_ofReal <|
      h1.trans (le_mul_of_one_le_left (Real.rpow_nonneg hds_pos.le _) h2)
  have hzeta_ub : (zetaSeq H s) ^ α₁ ≤ 3 ^ α₁ * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ := by
    have hgu := block_geom_uniform hd hτ_pos hγ hε₀ hδ0 hN_grow hs (hP s hs).propA
    have hle : zetaSeq H s ≤ 3 * (scaleN τ γ ε₀ s : ℝ) ^ 5 := by
      have h201_z : zetaSeq H s ≤ 201 * (scaleN τ γ ε₀ s : ℝ) ^ 3 := hgu.2.2.2.1
      have hsq : (201 : ℝ) ≤ (scaleN τ γ ε₀ s : ℝ) ^ 2 := by
        calc (201 : ℝ) ≤ 500 ^ 2 := by norm_num
          _ ≤ (scaleN τ γ ε₀ s : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hNs_gt.le 2
      have h201_le : 201 * (scaleN τ γ ε₀ s : ℝ) ^ 3 ≤ (scaleN τ γ ε₀ s : ℝ) ^ 5 := by
        calc 201 * (scaleN τ γ ε₀ s : ℝ) ^ 3
            ≤ (scaleN τ γ ε₀ s : ℝ) ^ 2 * (scaleN τ γ ε₀ s : ℝ) ^ 3 :=
              mul_le_mul_of_nonneg_right hsq (by positivity)
          _ = (scaleN τ γ ε₀ s : ℝ) ^ 5 := by ring
      linarith [show (0 : ℝ) ≤ (scaleN τ γ ε₀ s : ℝ) ^ 5 by positivity]
    exact (Real.rpow_le_rpow (zetaSeq_nonneg H s) hle hα₁_pos.le).trans_eq
      (Real.mul_rpow (by norm_num) (by positivity))
  have hGα_le : sobolevNorm α₁ (greenOp (Utilde_star : Set (Fin d → ℤ))
      (shiftedOp v ω φ ε (θ : ℂ) E)) ≤
      ENNReal.ofReal (3 ^ α₁ * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ *
        (deltaSeq γ ε₀ s) ^ (-(14 : ℝ) / 3)) :=
    (hgα_lt α₁ ⟨hα₁_pos, le_rfl⟩).le.trans <| ENNReal.ofReal_le_ofReal <|
      mul_le_mul_of_nonneg_right hzeta_ub (Real.rpow_nonneg hds_pos.le _)
  have hU_elem_ub {n' : Fin d → ℤ} (hn' : n' ∈ Utilde_star) : ‖n'‖ ≤ 11 * R_s1 := by
    obtain ⟨y, hy_in, hny⟩ := hU_near n' hn'
    have hy_ub : ‖y‖ ≤ 10 * R_s1 := by
      have h := norm_le_of_mem_latticeBoxFinset (Finset.mem_sdiff.mp hy_in).1
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
      exact h
    have htri : ‖n'‖ ≤ ‖n' - y‖ + ‖y‖ := by simpa using norm_add_le (n' - y) y
    linarith
  have hpoi := poisson_two_zone_bound hφ (bddAbove_potential_ofReal hv ω θ)
    (hε.trans hε_le_one) hW0 hd_lt_α₁.le (by linarith) hα₁_pos hsum_hop htsum_hop hn_mem hinv
    hCψ.le hpoly heq (by positivity) (by positivity) hG0_le hGα_le
    (fun n' ↦ ‖n - n'‖ ≤ (1 / 2) * R_s)
    (r_I := (1 / 2) * R_s) (c_I := 7) (r_II := (1 / 2) * R_s) (R_II := 12 * R_s1)
    (by positivity) (by norm_num) (by positivity) (by positivity)
    (fun n' _ hn'_le n'' hn'' ↦ by
      have hn'_ub : ‖n'‖ ≤ (17 / 2 : ℝ) * R_s1 := by
        have htri : ‖n'‖ ≤ ‖n‖ + ‖n - n'‖ := by
          calc ‖n'‖ = ‖n - (n - n')‖ := by rw [sub_sub_cancel]
            _ ≤ ‖n‖ + ‖n - n'‖ := norm_sub_le _ _
        linarith
      have hn'_lb : (7 / 2 : ℝ) * R_s < ‖n'‖ := by
        have htri : ‖n‖ ≤ ‖n'‖ + ‖n - n'‖ := by simpa using norm_add_le n' (n - n')
        linarith
      have hn''_not : n'' ∉ latticeBoxFinset (10 * scaleN τ γ ε₀ (s + 1) ^ 29) ∨
          n'' ∈ latticeBoxFinset (3 * scaleN τ γ ε₀ s ^ 29) := by
        by_contra hboth; push Not at hboth
        exact hn'' (hU_sub (Finset.mem_sdiff.mpr hboth))
      rcases hn''_not with h_out | h_in
      · have hn''_gt : 10 * R_s1 < ‖n''‖ := by
          by_contra hle; push Not at hle
          refine h_out (mem_latticeBoxFinset_of_norm_le ?_)
          simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          exact hle
        have htri : ‖n''‖ ≤ ‖n'‖ + ‖n' - n''‖ := by
          calc ‖n''‖ = ‖n' - (n' - n'')‖ := by rw [sub_sub_cancel]
            _ ≤ ‖n'‖ + ‖n' - n''‖ := norm_sub_le _ _
        have hdist_gt : (1 / 2) * R_s < ‖n' - n''‖ := by linarith
        have h17 : 20 * ‖n'‖ < 17 * ‖n''‖ := by linarith
        have hmul : 3 * ‖n''‖ ≤ 20 * ‖n' - n''‖ := by linarith
        exact ⟨hdist_gt, by linarith⟩
      · have hn''_le : ‖n''‖ ≤ 3 * R_s := by
          have h := norm_le_of_mem_latticeBoxFinset h_in
          simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
          exact h
        have htri : ‖n'‖ ≤ ‖n' - n''‖ + ‖n''‖ := by simpa using norm_add_le (n' - n'') n''
        have hdist_gt : (1 / 2) * R_s < ‖n' - n''‖ := by linarith
        exact ⟨hdist_gt, by linarith⟩)
    (fun n' _ hn'_gt ↦ lt_of_not_ge hn'_gt)
    (fun n' hn' _ ↦ by linarith [hU_elem_ub hn'])
  have hr1 : ((1 / 2) * R_s) ^ (-(α₁ - (d : ℝ))) =
      2 ^ (α₁ - (d : ℝ)) * R_s ^ (-α₁ + (d : ℝ)) := by
    rw [Real.mul_rpow (by norm_num) hRs_pos.le, one_div, Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num), neg_neg, show -(α₁ - (d : ℝ)) = -α₁ + (d : ℝ) by ring]
  have hr2 : ((1 / 2) * R_s) ^ (-α₁) = 2 ^ α₁ * R_s ^ (-α₁) := by
    rw [Real.mul_rpow (by norm_num) hRs_pos.le, one_div, Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num), neg_neg]
  have hmul12 : (12 * R_s1) ^ (d : ℝ) = 12 ^ d * R_s1 ^ (d : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hRs1_pos.le, Real.rpow_natCast, Real.rpow_natCast]
  have h6_eq : (3 : ℝ) ^ α₁ * (2 : ℝ) ^ α₁ = 6 ^ α₁ := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have hRs_le_d : R_s ^ (-α₁) ≤ R_s ^ (-α₁ + (d : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hRs_1 (by linarith)
  have hRs1_d_ge1 : (1 : ℝ) ≤ R_s1 ^ (d : ℝ) := Real.one_le_rpow hRs1_1 (Nat.cast_nonneg d)
  have hpoi_clean : ‖ψ n‖ ≤ C_ψ * (7 ^ d * 2 ^ (α₁ - (d : ℝ)) + 6 ^ α₁ * 12 ^ d) * W_norm *
      (R_s ^ (-α₁ + (d : ℝ)) * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ *
        (deltaSeq γ ε₀ s) ^ (-(14 : ℝ) / 3) * R_s1 ^ (d : ℝ)) := by
    refine hpoi.trans ?_
    rw [hr1, hr2, hmul12]
    calc C_ψ * 1 * W_norm *
          (((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ * (deltaSeq γ ε₀ s) ^ (-(14 : ℝ) / 3) * 7 ^ d *
              (2 ^ (α₁ - (d : ℝ)) * R_s ^ (-α₁ + (d : ℝ))) +
            3 ^ α₁ * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ * (deltaSeq γ ε₀ s) ^ (-(14 : ℝ) / 3) *
              (2 ^ α₁ * R_s ^ (-α₁)) * (12 ^ d * R_s1 ^ (d : ℝ)))
        = C_ψ * W_norm *
            ((7 ^ d * 2 ^ (α₁ - (d : ℝ))) * (R_s ^ (-α₁ + (d : ℝ)) *
              ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ * (deltaSeq γ ε₀ s) ^ (-(14 : ℝ) / 3)) * 1 +
              ((3 ^ α₁ * 2 ^ α₁) * 12 ^ d) * (R_s ^ (-α₁) *
                ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ * (deltaSeq γ ε₀ s) ^ (-(14 : ℝ) / 3) *
                R_s1 ^ (d : ℝ))) := by ring
      _ ≤ C_ψ * W_norm *
            ((7 ^ d * 2 ^ (α₁ - (d : ℝ))) * (R_s ^ (-α₁ + (d : ℝ)) *
              ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ * (deltaSeq γ ε₀ s) ^ (-(14 : ℝ) / 3)) *
              R_s1 ^ (d : ℝ) +
              (6 ^ α₁ * 12 ^ d) * (R_s ^ (-α₁ + (d : ℝ)) *
                ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ * (deltaSeq γ ε₀ s) ^ (-(14 : ℝ) / 3) *
                R_s1 ^ (d : ℝ))) := by
          rw [h6_eq]; gcongr
      _ = _ := by ring
  have hAnn_s := hAnn ε₀ hε₀ hle_ann (s - 1)
  rw [show s - 1 + 1 = s by omega, show s - 1 + 2 = s + 1 by omega] at hAnn_s
  have hRs1_split : R_s1 ^ ((d : ℝ) + α₁ / 60) = R_s1 ^ (d : ℝ) * R_s1 ^ (α₁ / 60) :=
    Real.rpow_add hRs1_pos _ _
  have hAnn_lt : C_ann * R_s ^ (-α₁ + (d : ℝ)) * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ *
      (deltaSeq γ ε₀ s) ^ (-(14 : ℝ) / 3) * R_s1 ^ (d : ℝ) < R_s1 ^ (-(α₁ / 60)) := by
    have hmul := mul_lt_mul_of_pos_right hAnn_s (Real.rpow_pos_of_pos hRs1_pos (-(α₁ / 60)))
    rw [one_mul] at hmul
    have hcancel : R_s1 ^ ((d : ℝ) + α₁ / 60) * R_s1 ^ (-(α₁ / 60)) = R_s1 ^ (d : ℝ) := by
      rw [hRs1_split, mul_assoc, ← Real.rpow_add hRs1_pos, add_neg_cancel, Real.rpow_zero,
        mul_one]
    calc C_ann * R_s ^ (-α₁ + (d : ℝ)) * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ *
          (deltaSeq γ ε₀ s) ^ (-(14 : ℝ) / 3) * R_s1 ^ (d : ℝ)
        = C_ann * R_s ^ (-α₁ + (d : ℝ)) * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ *
            (deltaSeq γ ε₀ s) ^ (-(14 : ℝ) / 3) * R_s1 ^ ((d : ℝ) + α₁ / 60) *
            R_s1 ^ (-(α₁ / 60)) := by rw [mul_assoc _ _ (R_s1 ^ (-(α₁ / 60))), hcancel]
      _ < R_s1 ^ (-(α₁ / 60)) := hmul
  have h9_le : 9 ^ (-(α₁ / 60)) * R_s1 ^ (-(α₁ / 60)) ≤ (1 + ‖n‖) ^ (-(α₁ / 60)) := by
    have hn1_ub : 1 + ‖n‖ ≤ 9 * R_s1 := by linarith
    have hn1_pos : 0 < 1 + ‖n‖ := by linarith [norm_nonneg n]
    have hpow := Real.rpow_le_rpow hn1_pos.le hn1_ub (by positivity : 0 ≤ α₁ / 60)
    rw [Real.mul_rpow (by norm_num) hRs1_pos.le] at hpow
    have hinv := (inv_anti₀ (Real.rpow_pos_of_pos hn1_pos _) hpow)
    rw [← Real.rpow_neg hn1_pos.le, mul_inv, ← Real.rpow_neg (by norm_num),
      ← Real.rpow_neg hRs1_pos.le] at hinv
    exact hinv
  have h9_pos : (0 : ℝ) < 9 ^ (-(α₁ / 60)) := Real.rpow_pos_of_pos (by norm_num) _
  have h9_inv : (9 : ℝ) ^ (-(α₁ / 60)) * (9 : ℝ) ^ (α₁ / 60) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 9), neg_add_cancel, Real.rpow_zero]
  have hle_Ann : (7 ^ d * 2 ^ (α₁ - (d : ℝ)) + 6 ^ α₁ * 12 ^ d) * W_norm ≤
      9 ^ (-(α₁ / 60)) * C_ann := by
    dsimp only [C_ann]
    rw [← mul_assoc, ← mul_assoc, h9_inv, one_mul]
    have hW_le : W_norm ≤ W_norm + 1 := by linarith
    gcongr
  calc ‖ψ n‖ ≤ C_ψ * (7 ^ d * 2 ^ (α₁ - (d : ℝ)) + 6 ^ α₁ * 12 ^ d) * W_norm *
          (R_s ^ (-α₁ + (d : ℝ)) * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ *
            (deltaSeq γ ε₀ s) ^ (-(14 : ℝ) / 3) * R_s1 ^ (d : ℝ)) := hpoi_clean
    _ ≤ C_ψ * (9 ^ (-(α₁ / 60)) * C_ann) *
          (R_s ^ (-α₁ + (d : ℝ)) * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ *
            (deltaSeq γ ε₀ s) ^ (-(14 : ℝ) / 3) * R_s1 ^ (d : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [mul_assoc C_ψ]; exact mul_le_mul_of_nonneg_left hle_Ann hCψ.le
    _ = (C_ψ * 9 ^ (-(α₁ / 60))) *
          (C_ann * R_s ^ (-α₁ + (d : ℝ)) * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ *
            (deltaSeq γ ε₀ s) ^ (-(14 : ℝ) / 3) * R_s1 ^ (d : ℝ)) := by ring
    _ < (C_ψ * 9 ^ (-(α₁ / 60))) * R_s1 ^ (-(α₁ / 60)) :=
        mul_lt_mul_of_pos_left hAnn_lt (mul_pos hCψ h9_pos)
    _ = C_ψ * (9 ^ (-(α₁ / 60)) * R_s1 ^ (-(α₁ / 60))) := by ring
    _ ≤ C_ψ * (1 + ‖n‖) ^ (-(α₁ / 60)) := mul_le_mul_of_nonneg_left h9_le hCψ.le

end AnnulusDecay

/-! ### 2. Arithmetic Power-Law Localization (`theorem_apl`) & Concrete Witness -/

section PowerLawLoc

variable {d : ℕ}

/-- Every generalized eigenpair `(E, ψ)` of `qpHamiltonian v ω φ ε (θ : ℂ)` at a phase `θ` with
finitely many double-phase resonances `‖2θ + n · ω‖_𝕋 ≤ 1 / ‖n‖^{τ₁}` decays as
`‖ψ n‖ ≤ C * (1 + ‖n‖) ^ (-(α₁ / 60))`, satisfies `‖ψ n‖ < (1 + ‖n‖) ^ (-(α₁ / 60))` for all
sufficiently large `‖n‖`, and belongs to `ℓ²(ℤ^d)`. -/
theorem generalizedEigenpair_powerLaw_decay_of_finite_resonance
    {R κ₁ κ₂ τ τ₁ γ α₀ α₁ W_norm : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (hd : 1 ≤ d)
    (hdα₀ : (d : ℝ) < α₀) (hα₀ : α₀ < τ) (hα₁ : 2200 * τ < α₁)
    (hdτ₁ : (d : ℝ) < τ₁) (hτ₁ : τ₁ < τ) (hγ : 0 < γ) (hW0 : 0 ≤ W_norm) :
    ∃ ε_bound > 0, ∀ {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ} {ε : ℂ} (θ : ℝ) {E : ℝ}
      {ψ : (Fin d → ℤ) → ℂ},
      IsDiophantine τ γ ω →
      (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞)) < ⊤ →
      sobolevNorm (α₁ + α₀) (hoppingOp φ) ≤ ENNReal.ofReal W_norm →
      ‖ε‖ ≤ ε_bound →
      {n : Fin d → ℤ | torusRealNorm (2 * θ + dotOmega n ω) ≤ 1 / ‖n‖ ^ τ₁}.Finite →
      IsGeneralizedEigenpair (qpHamiltonian v ω φ ε (θ : ℂ)) E ψ →
      Memℓp ψ 2 ∧
      (∃ R_cut : ℝ, 0 < R_cut ∧ ∀ n : Fin d → ℤ,
        R_cut < ‖n‖ → ‖ψ n‖ < (1 + ‖n‖) ^ (-(α₁ / 60))) ∧
      ∃ C > 0, ∀ n : Fin d → ℤ, ‖ψ n‖ ≤ C * (1 + ‖n‖) ^ (-(α₁ / 60)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hd)
  have hτ_pos : 0 < τ := hd_pos.trans (hdα₀.trans hα₀)
  have hτ₁0 : 0 < τ₁ := hd_pos.trans hdτ₁
  have hα₁_pos : 0 < α₁ := lt_trans (by positivity) hα₁
  obtain ⟨ε_strip, hε_strip, hStrip⟩ := generalizedEigenpair_mem_image_complexStrip hv hdα₀ hW0
  obtain ⟨ε_ind, hε_ind, hInd⟩ := theorem_ind (d := d) hv hd hdα₀ hα₀ hα₁ hγ hW0
  obtain ⟨ε_geom, hε_geom, hGeom⟩ := exists_eps_geom_bounds hτ_pos hγ
  obtain ⟨ε_res, hε_res, hRes⟩ :=
    exists_resonant_near_origin_of_lower_bound (d := d) hv hd hdα₀ hα₀ hα₁ hγ hW0
  obtain ⟨ε_ann, hε_ann, hAnn⟩ :=
    annulus_decay_of_hierarchy (d := d) hv hd hdα₀ hα₀ hα₁ hτ₁0 hτ₁ hγ hW0
  let ε_bound : ℝ := min (min ε_strip ε_ind) (min ε_geom (min ε_res (min ε_ann 1)))
  have hε_bound_pos : 0 < ε_bound := by dsimp only [ε_bound]; positivity
  refine ⟨ε_bound, hε_bound_pos, ?_⟩
  intro ω φ ε θ E ψ hω hφ hW hε hfin hge
  obtain ⟨hge_ne, hge_poly, _⟩ := (isGeneralizedEigenpair_def _ _ _).mp hge
  have hle_strip : ε_bound ≤ ε_strip := (min_le_left _ _).trans (min_le_left _ _)
  have hle_ind : ε_bound ≤ ε_ind := (min_le_left _ _).trans (min_le_right _ _)
  have hle_geom : ε_bound ≤ ε_geom := (min_le_right _ _).trans (min_le_left _ _)
  have hle_res : ε_bound ≤ ε_res :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle_ann : ε_bound ≤ ε_ann :=
    (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hγ1 : γ ≤ 1 := (gamma_le_half_of_isDiophantine hd hω).trans (by norm_num)
  obtain ⟨hδ0_min, hN_grow, _⟩ := hGeom ε_bound hε_bound_pos hle_geom
  have hδ0 : deltaSeq γ ε_bound 0 < γ := hδ0_min.trans_le (min_le_left _ _)
  have hW_α₀ : sobolevNorm α₀ (hoppingOp φ) ≤ ENNReal.ofReal W_norm :=
    (sobolevNorm_mono (by linarith) _).trans hW
  obtain ⟨θ₀, hθ₀, hE⟩ := hStrip θ hφ hW_α₀ (hε.trans hle_strip) hge
  obtain ⟨H, _, hP⟩ := hInd hω hφ hW hε_bound_pos hle_ind hε hθ₀ hE.symm
  have hψ_ne : ∃ m₀ : Fin d → ℤ, ψ m₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hge_ne (funext hall)
  obtain ⟨m₀, hm₀_ne⟩ := hψ_ne
  have hm₀_pos : 0 < ‖ψ m₀‖ := norm_pos_iff.mpr hm₀_ne
  have hmono := scaleN_strictMono_of_five_lt hτ_pos hγ hε_bound_pos hδ0 hN_grow
  have htend_N : Tendsto (fun s : ℕ ↦ (scaleN τ γ ε_bound s : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hmono.tendsto_atTop
  have hev_small : ∀ᶠ s : ℕ in atTop, (scaleN τ γ ε_bound s : ℝ) ^ (-15 * α₁) ≤ ‖ψ m₀‖ := by
    have h1 := ((tendsto_rpow_neg_atTop (by positivity : 0 < 15 * α₁)).comp htend_N).eventually
      (eventually_le_nhds hm₀_pos)
    exact h1.mono fun s hs ↦ by simpa [neg_mul] using hs
  have hev_m₀ : ∀ᶠ s : ℕ in atTop, 4 * ‖m₀‖ ≤ (scaleN τ γ ε_bound s : ℝ) ^ 29 := by
    filter_upwards [htend_N.eventually_ge_atTop (max 1 (4 * ‖m₀‖))] with s hs
    have h1 : (1 : ℝ) ≤ (scaleN τ γ ε_bound s : ℝ) := (le_max_left _ _).trans hs
    have h4 : 4 * ‖m₀‖ ≤ (scaleN τ γ ε_bound s : ℝ) := (le_max_right _ _).trans hs
    exact h4.trans (le_self_pow₀ h1 (by omega : 29 ≠ 0))
  let R_fin : ℝ := ((hfin.toFinset.sup fun n ↦ ‖n‖₊ : NNReal) : ℝ) + 1
  have hev_fin : ∀ᶠ s : ℕ in atTop, R_fin < (scaleN τ γ ε_bound s : ℝ) :=
    htend_N.eventually_gt_atTop R_fin
  obtain ⟨s₀, hs₀_1, hs₀_small, hs₀_m₀, hs₀_fin⟩ :=
    ((eventually_ge_atTop 1).and (hev_small.and (hev_m₀.and hev_fin))).exists
  have heq_T := shiftedOp_eq_zero_of_isGeneralizedEigenpair hge
  have hres_ge (s : ℕ) (hs : s₀ ≤ s) :
      ∃ k₀ ∈ QSet H ω γ ε_bound θ s, ‖k₀‖ ≤ 2 * (scaleN τ γ ε_bound s : ℝ) ^ 29 := by
    have hNs_le : (scaleN τ γ ε_bound s₀ : ℝ) ≤ (scaleN τ γ ε_bound s : ℝ) :=
      Nat.cast_le.mpr (hmono.monotone hs)
    have hNs₀_pos : 0 < (scaleN τ γ ε_bound s₀ : ℝ) :=
      Nat.cast_pos.mpr (scaleN_pos hτ_pos hγ hε_bound_pos hδ0 s₀)
    have hn₀_s : 4 * ‖m₀‖ ≤ (scaleN τ γ ε_bound s : ℝ) ^ 29 :=
      hs₀_m₀.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hNs_le 29)
    have hlow_s : 1 * (scaleN τ γ ε_bound s : ℝ) ^ (-15 * α₁) ≤ ‖ψ m₀‖ := by
      rw [one_mul]
      exact (Real.rpow_le_rpow_of_nonpos hNs₀_pos hNs_le (by linarith)).trans hs₀_small
    exact hRes hω hφ hW hε_bound_pos hle_res hε hP zero_lt_one
      (fun n ↦ by simpa using hge_poly n) (by simpa [hE] using heq_T) (hs₀_1.trans hs) hn₀_s hlow_s
  have hdp_ge (s : ℕ) (hs : s₀ ≤ s) (m : Fin d → ℤ)
      (hm : (scaleN τ γ ε_bound s : ℝ) ≤ ‖m‖) :
      1 / ‖m‖ ^ τ₁ < torusRealNorm (2 * θ + dotOmega m ω) := by
    have hR_lt : R_fin < ‖m‖ := by
      have : (scaleN τ γ ε_bound s₀ : ℝ) ≤ (scaleN τ γ ε_bound s : ℝ) :=
        Nat.cast_le.mpr (hmono.monotone hs)
      linarith
    by_contra hle; push Not at hle
    have hmem : m ∈ hfin.toFinset := hfin.mem_toFinset.mpr hle
    have hsup : ‖m‖ ≤ ((hfin.toFinset.sup fun k ↦ ‖k‖₊ : NNReal) : ℝ) := by
      exact_mod_cast Finset.le_sup (f := fun k : Fin d → ℤ ↦ ‖k‖₊) hmem
    dsimp only [R_fin] at hR_lt; linarith
  have htail_lt (n : Fin d → ℤ) (hn : 4 * (scaleN τ γ ε_bound s₀ : ℝ) ^ 29 < ‖n‖) :
      ‖ψ n‖ < (1 + ‖n‖) ^ (-(α₁ / 60)) := by
    obtain ⟨s, hs, hns_lb, hns_ub⟩ :=
      exists_annulus_scale_of_gt hτ_pos hγ hε_bound_pos hδ0 hN_grow s₀ hn
    have hδ_le1 : (deltaSeq γ ε_bound s) ^ ((1 : ℝ) / 30) ≤ 1 :=
      Real.rpow_le_one (deltaSeq_pos hγ hε_bound_pos s).le
        (deltaSeq_lt_one hγ hγ1 hε_bound_pos hδ0 s).le (by norm_num)
    have hns_ub8 : ‖n‖ ≤ 8 * (scaleN τ γ ε_bound (s + 1) : ℝ) ^ 29 :=
      hns_ub.trans (by
        linarith [show (0 : ℝ) ≤ (scaleN τ γ ε_bound (s + 1) : ℝ) ^ 29 by positivity])
    have hann_n := hAnn hω hφ hW hε_bound_pos hle_ann hε hP zero_lt_one zero_lt_one
      (fun m ↦ by simpa using hge_poly m) (by simpa [hE] using heq_T) (hs₀_1.trans hs) hδ_le1
      (hres_ge s hs) (fun m hm _ ↦ hdp_ge s hs m hm) n hns_lb hns_ub8
    simpa only [one_mul] using hann_n
  let R_cut : ℝ := 4 * (scaleN τ γ ε_bound s₀ : ℝ) ^ 29
  have hR_cut_pos : 0 < R_cut := by
    have hpos : 0 < (scaleN τ γ ε_bound s₀ : ℝ) :=
      Nat.cast_pos.mpr (scaleN_pos hτ_pos hγ hε_bound_pos hδ0 s₀)
    positivity
  let C : ℝ := (1 + R_cut) ^ ((d : ℝ) + α₁ / 60)
  have hC_ge1 : 1 ≤ C := Real.one_le_rpow (by linarith) (by positivity)
  have hC_pos : 0 < C := zero_lt_one.trans_le hC_ge1
  have hglobal (n : Fin d → ℤ) : ‖ψ n‖ ≤ C * (1 + ‖n‖) ^ (-(α₁ / 60)) := by
    by_cases hn : R_cut < ‖n‖
    · exact (htail_lt n hn).le.trans (le_mul_of_one_le_left
        (Real.rpow_nonneg (by linarith [norm_nonneg n]) _) hC_ge1)
    · push Not at hn
      have h1pos : 0 < 1 + ‖n‖ := by linarith [norm_nonneg n]
      have hpow_le : (1 + ‖n‖) ^ ((d : ℝ) + α₁ / 60) ≤ C :=
        Real.rpow_le_rpow h1pos.le (by linarith) (by positivity)
      calc ‖ψ n‖ ≤ (1 + ‖n‖) ^ d := hge_poly n
        _ = (1 + ‖n‖) ^ ((d : ℝ) + α₁ / 60) * (1 + ‖n‖) ^ (-(α₁ / 60)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add h1pos]; congr 1; ring
        _ ≤ C * (1 + ‖n‖) ^ (-(α₁ / 60)) :=
            mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg h1pos.le _)
  have hmem_l2 : Memℓp ψ 2 := by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_ofNat]
    have hlt_top : rowsConst d (2 * (α₁ / 60)) < ⊤ :=
      rowsConst_lt_top d (by linarith [hd_pos.trans (hdα₀.trans hα₀)])
    have hne_top : (∑' n : Fin d → ℤ, ENNReal.ofReal ((1 + ‖n‖) ^ (-(2 * (α₁ / 60))))) ≠ ⊤ := by
      simpa only [rowsConst_def] using hlt_top.ne
    have hsum_rows : Summable fun n : Fin d → ℤ ↦ (1 + ‖n‖) ^ (-(2 * (α₁ / 60))) :=
      (ENNReal.summable_toReal hne_top).congr fun n ↦
        ENNReal.toReal_ofReal (Real.rpow_nonneg (by linarith [norm_nonneg n]) _)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (hsum_rows.mul_left (C ^ 2))
    have h1pos : 0 < 1 + ‖n‖ := by linarith [norm_nonneg n]
    calc ‖ψ n‖ ^ (2 : ℝ) = ‖ψ n‖ ^ (2 : ℕ) := Real.rpow_natCast _ 2
      _ ≤ (C * (1 + ‖n‖) ^ (-(α₁ / 60))) ^ (2 : ℕ) :=
          pow_le_pow_left₀ (norm_nonneg _) (hglobal n) 2
      _ = C ^ 2 * ((1 + ‖n‖) ^ (-(α₁ / 60))) ^ (2 : ℕ) := mul_pow _ _ 2
      _ = C ^ 2 * ((1 + ‖n‖) ^ (-(α₁ / 60))) ^ (2 : ℝ) := by
          rw [← Real.rpow_natCast]; norm_num
      _ = C ^ 2 * (1 + ‖n‖) ^ (-(2 * (α₁ / 60))) := by
          rw [← Real.rpow_mul h1pos.le]; congr 2; ring
  exact ⟨hmem_l2, ⟨R_cut, hR_cut_pos, htail_lt⟩, ⟨C, hC_pos, hglobal⟩⟩

/-- Arithmetic power-law localization: under `1 ≤ d < α₀ < τ`, `2200 * τ < α₁`, `d < τ₁ < τ`,
`0 < γ`, cosine-type potential `v`, and hopping bound `W_norm ≥ 0`, there exists `ε_bound > 0`
such that for all `ω ∈ DC_{τ, γ}`, `sobolevNorm (α₁ + α₀) (hoppingOp φ) ≤ ENNReal.ofReal W_norm`,
`‖ε‖ ≤ ε_bound`, and every phase `θ : ℝ` with finitely many double-phase resonances
`‖2θ + n · ω‖_𝕋 ≤ 1 / ‖n‖^{τ₁}` for which `H = qpHamiltonian v ω φ ε (θ : ℂ)` is self-adjoint:
1. `H` has pure-point spectrum `(H.realSpectralPVM hSA).purePointSubspace = ⊤`;
2. every `ℓ²` eigenvector `H ψ = (E : ℂ) • ψ` (`E : ℝ`) obeys `‖ψ n‖ ≤ C * (1 + ‖n‖)^{-α₁/60}`;
3. every generalized eigenpair `(E, ψ)` lies in `ℓ²(ℤ^d)` and satisfies the same power-law decay.
-/
theorem theorem_apl {R κ₁ κ₂ τ τ₁ γ α₀ α₁ W_norm : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (hd : 1 ≤ d)
    (hdα₀ : (d : ℝ) < α₀) (hα₀ : α₀ < τ) (hα₁ : 2200 * τ < α₁)
    (hdτ₁ : (d : ℝ) < τ₁) (hτ₁ : τ₁ < τ) (hγ : 0 < γ) (hW0 : 0 ≤ W_norm) :
    ∃ ε_bound > 0, ∀ {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ} {ε : ℂ} (θ : ℝ),
      IsDiophantine τ γ ω →
      (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞)) < ⊤ →
      sobolevNorm (α₁ + α₀) (hoppingOp φ) ≤ ENNReal.ofReal W_norm →
      ‖ε‖ ≤ ε_bound →
      {n : Fin d → ℤ | torusRealNorm (2 * θ + dotOmega n ω) ≤ 1 / ‖n‖ ^ τ₁}.Finite →
      (hSA : IsSelfAdjoint (qpHamiltonian v ω φ ε (θ : ℂ))) →
      let H := qpHamiltonian v ω φ ε (θ : ℂ)
      (H.realSpectralPVM hSA).purePointSubspace = ⊤ ∧
      (∀ (E : ℝ) (ψ : L2Lattice d), H ψ = (E : ℂ) • ψ →
        ∃ C > 0, ∀ n : Fin d → ℤ, ‖ψ n‖ ≤ C * (1 + ‖n‖) ^ (-(α₁ / 60))) ∧
      (∀ (E : ℝ) (ψ : (Fin d → ℤ) → ℂ),
        IsGeneralizedEigenpair H E ψ →
        Memℓp ψ 2 ∧ ∃ C > 0, ∀ n : Fin d → ℤ, ‖ψ n‖ ≤ C * (1 + ‖n‖) ^ (-(α₁ / 60))) := by
  obtain ⟨ε_bound, hε_bound, hDecay⟩ :=
    generalizedEigenpair_powerLaw_decay_of_finite_resonance (d := d)
      hv hd hdα₀ hα₀ hα₁ hdτ₁ hτ₁ hγ hW0
  refine ⟨ε_bound, hε_bound, ?_⟩
  intro ω φ ε θ hω hφ hW hε hfin hSA H
  have hgen_all : ∀ (E : ℝ) (ψ : (Fin d → ℤ) → ℂ), IsGeneralizedEigenpair H E ψ →
      Memℓp ψ 2 ∧ ∃ C > 0, ∀ n : Fin d → ℤ, ‖ψ n‖ ≤ C * (1 + ‖n‖) ^ (-(α₁ / 60)) :=
    fun E ψ hge ↦
      let ⟨hmem, _, hC⟩ := hDecay θ hω hφ hW hε hfin hge
      ⟨hmem, hC⟩
  have hsob_d : sobolevNorm (d : ℝ) H < ⊤ := by
    have hvbdd := bddAbove_potential_ofReal hv ω θ
    have hW_d : sobolevNorm (d : ℝ) (hoppingOp φ) ≤ ENNReal.ofReal W_norm :=
      (sobolevNorm_mono (by linarith [hdα₀, hα₀, hα₁]) _).trans hW
    have hhop_lt : sobolevNorm (d : ℝ) (ε • hoppingOp φ) < ⊤ := by
      rw [sobolevNorm_smul]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top (hW_d.trans_lt ENNReal.ofReal_lt_top)
    have hdiag_lt :
        sobolevNorm (d : ℝ) (diagOp fun n ↦ v ((θ : ℂ) + (dotOmega n ω : ℂ))) < ⊤ := by
      rw [sobolevNorm_diagOp (d : ℝ) hvbdd]
      rcases (isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv with ⟨hR, _, _, hper, hana, _⟩
      have hsup : (⨆ n : Fin d → ℤ, (‖v ((θ : ℂ) + (dotOmega n ω : ℂ))‖₊ : ℝ≥0∞)) ≤
          ENNReal.ofReal (stripSupNorm R v) := iSup_le fun n ↦ by
        rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
        exact ENNReal.ofReal_le_ofReal <| norm_le_stripSupNorm hper hana.continuousOn
          (by simpa [Complex.ofReal_add] using ofReal_mem_complexStrip hR.le (θ + dotOmega n ω))
      exact hsup.trans_lt ENNReal.ofReal_lt_top
    rw [show H = ε • hoppingOp φ + diagOp fun n ↦ v ((θ : ℂ) + (dotOmega n ω : ℂ)) from
      qpHamiltonian_def v ω φ ε (θ : ℂ)]
    exact (sobolevNorm_add_le (d : ℝ) _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hhop_lt, hdiag_lt⟩)
  have hpp : (H.realSpectralPVM hSA).purePointSubspace = ⊤ :=
    shnol_purePoint_of_generalizedEigenpair hd H hSA hsob_d fun E ψ hge ↦ (hgen_all E ψ hge).1
  refine ⟨hpp, fun E ψ heig ↦ ?_, hgen_all⟩
  by_cases hψ0 : ψ = 0
  · subst hψ0
    refine ⟨1, one_pos, fun n ↦ ?_⟩
    simp only [lp.coeFn_zero, Pi.zero_apply, norm_zero, one_mul]
    exact Real.rpow_nonneg (by linarith [norm_nonneg n]) _
  · obtain ⟨_, C, hC_pos, hC⟩ := hgen_all E _ (isGeneralizedEigenpair_of_eigenvector H hψ0 heig)
    refine ⟨(‖ψ‖ + 1) * C, by positivity, fun n ↦ ?_⟩
    have hbound := hC n
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < ‖ψ‖ + 1),
      inv_mul_le_iff₀ (by positivity : 0 < ‖ψ‖ + 1)] at hbound
    linarith

/-- Concrete `d = 1` intended-domain witness for arithmetic power-law localization on
`(amoPotential, amoOmega, amoHopping 5005)` (`α₀ = 3 / 2`, `τ = 2`, `γ = 1 / 4`, `α₁ = 5000`,
`τ₁ = 7 / 4`): for all real couplings `|ε| ≤ ε_bound`, pure-point spectrum and
`(1 + ‖n‖)^{-5000/60}` eigenfunction decay hold for almost every `θ ∈ [0, 1]` and for an
explicit witness `θ ∈ [0, 1]`. -/
theorem amo_theorem_apl_witness :
    ∃ ε_bound > 0, ∀ ε : ℝ, |ε| ≤ ε_bound →
      (∀ᵐ θ : ℝ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        let H := qpHamiltonian amoPotential amoOmega (amoHopping 5005) (ε : ℂ) (θ : ℂ)
        (H.realSpectralPVM (isSelfAdjoint_amoHamiltonian_5005 ε θ)).purePointSubspace = ⊤ ∧
        ∀ (E : ℝ) (ψ : L2Lattice 1), H ψ = (E : ℂ) • ψ →
          ∃ C > 0, ∀ n : Fin 1 → ℤ, ‖ψ n‖ ≤ C * (1 + ‖n‖) ^ (-(5000 / 60 : ℝ))) ∧
      ∃ θ ∈ Set.Icc (0 : ℝ) 1,
        let H := qpHamiltonian amoPotential amoOmega (amoHopping 5005) (ε : ℂ) (θ : ℂ)
        (H.realSpectralPVM (isSelfAdjoint_amoHamiltonian_5005 ε θ)).purePointSubspace = ⊤ ∧
        ∀ (E : ℝ) (ψ : L2Lattice 1), H ψ = (E : ℂ) • ψ →
          ∃ C > 0, ∀ n : Fin 1 → ℤ, ‖ψ n‖ ≤ C * (1 + ‖n‖) ^ (-(5000 / 60 : ℝ)) := by
  let W_norm : ℝ := (sobolevNorm (5000 + 3 / 2) (hoppingOp (amoHopping 5005))).toReal
  have hW_eq : sobolevNorm (5000 + 3 / 2) (hoppingOp (amoHopping 5005)) = ENNReal.ofReal W_norm :=
    (ENNReal.ofReal_toReal sobolevNorm_hoppingOp_amoHopping_5005_lt_top.ne).symm
  obtain ⟨ε_bound, hε_bound, hApl⟩ := theorem_apl (d := 1)
    isCosineTypePotentialOn_amoPotential le_rfl (by norm_num : ((1 : ℕ) : ℝ) < 3 / 2)
    (by norm_num : (3 / 2 : ℝ) < 2) (by norm_num : 2200 * 2 < (5000 : ℝ))
    (by norm_num : ((1 : ℕ) : ℝ) < 7 / 4) (by norm_num : (7 / 4 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1 / 4) ENNReal.toReal_nonneg
  refine ⟨ε_bound, hε_bound, fun ε hε ↦ ?_⟩
  have hεC : ‖(ε : ℂ)‖ ≤ ε_bound := by simpa [Complex.norm_real, Real.norm_eq_abs] using hε
  have hfor : ∀ θ : ℝ,
      {n : Fin 1 → ℤ |
        torusRealNorm (2 * θ + dotOmega n amoOmega) ≤ 1 / ‖n‖ ^ (7 / 4 : ℝ)}.Finite →
      let H := qpHamiltonian amoPotential amoOmega (amoHopping 5005) (ε : ℂ) (θ : ℂ)
      (H.realSpectralPVM (isSelfAdjoint_amoHamiltonian_5005 ε θ)).purePointSubspace = ⊤ ∧
      ∀ (E : ℝ) (ψ : L2Lattice 1), H ψ = (E : ℂ) • ψ →
        ∃ C > 0, ∀ n : Fin 1 → ℤ, ‖ψ n‖ ≤ C * (1 + ‖n‖) ^ (-(5000 / 60 : ℝ)) := by
    intro θ hfin
    obtain ⟨hpp, hdec, _⟩ := hApl θ isDiophantine_amoOmega (amoHopping_l1_lt_top (by norm_num))
      hW_eq.le hεC hfin (isSelfAdjoint_amoHamiltonian_5005 ε θ)
    exact ⟨hpp, hdec⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_finite_doublePhase_resonance (by norm_num : (1 : ℝ) < 7 / 4) amoOmega] with
      θ hfin
    exact hfor θ hfin
  · obtain ⟨_, _, θ, hθ_Icc, _, hfin⟩ := exists_joint_localization_phase_amoOmega
    exact ⟨θ, hθ_Icc, hfor θ hfin⟩

end PowerLawLoc

end Papers.arxiv_2408_01913
