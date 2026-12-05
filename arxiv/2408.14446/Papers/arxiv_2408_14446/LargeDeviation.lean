module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vadim Gorin, Richard Kenyon, "Six-vertex
   model with rare corners and random restricted permutations", arXiv:2408.14446,
   https://arxiv.org/abs/2408.14446. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14446.Correspondence
public import Papers.arxiv_2408_14446.LargeDeviationZero

/-!
# Large Deviation Principle for General `r ∈ ℝ` and Variational Limit-Shape Concentration

This module formalizes in Lean with standard axioms Theorem 3.7 (`Theorem_LDP`) for general
`r ∈ ℝ`, Remark 3.8, Corollary 3.9 (`Corollary_limit_shape`), and Remark 3.10 of Gorin–Kenyon
(`arXiv:2408.14446`):

1. **Theorem 3.7 (`Theorem_LDP`, repaired)**: Varadhan tilt lifting from `r = 0`
   (`LargeDeviationZero`) to arbitrary `r ∈ ℝ` via uniform continuity of `heightQuadTerm` on compact
   subsets, proving both the closed-set upper bound `theorem_ldp_upper` and the relatively-open-set
   lower bound `theorem_ldp_lower` (and combined `theorem_ldp`) with rate functional
   `permutonEnergy r h - ((r / 2 : ℝ) : EReal)`.
2. **Corollary 3.9 (`Corollary_limit_shape`, verbatim)**: concentration of `permHeightFun σ` around
   a unique energy maximizer under both `mallowsProb` (`corollary_limit_shape_mallows`, without
   convexity of `I`, matching Remark 3.10) and `degenerateSixVertexProb`
   (`corollary_limit_shape_sixVertex`, when `IsConvexArray I`).

## Main declarations

* `Papers.arxiv_2408_14446.theorem_ldp_upper`, `Papers.arxiv_2408_14446.theorem_ldp_lower`,
  `Papers.arxiv_2408_14446.theorem_ldp`: Theorem 3.7 (`Theorem_LDP`).
* `Papers.arxiv_2408_14446.corollary_limit_shape_mallows`,
  `Papers.arxiv_2408_14446.corollary_limit_shape_sixVertex`: Corollary 3.9
  (`Corollary_limit_shape`).

## Source correspondence

Corresponds to `6v_perm4.tex` (`arXiv:2408.14446v1`):
* `\label{Theorem_LDP}`,
  `\label{eq_Probability_lower_bound}`: `theorem_ldp_upper`, `theorem_ldp_lower`, `theorem_ldp`.
* `\label{Corollary_limit_shape}`: `corollary_limit_shape_mallows`,
  `corollary_limit_shape_sixVertex`.

## Formalization Notes

In `Theorem_LDP` (`6v_perm4.tex:443-451`), the rate functional carries the global `-r / 2` shift
from `heightQuadTerm (permHeightFun σ) = 1 / 2 - inv(σ) / N² - 1 / (4 N)`,
`eq_Probability_lower_bound` includes the Mallows weight `q^{inv(σ)}` inside the sum, and
`ENNReal.log` handles empty sums as `⊥`. In `Corollary_limit_shape` (`6v_perm4.tex:457-465`), the
`-r / 2` shift cancels identically between numerator and partition function, so Corollary 3.9 holds
verbatim.
-/

@[expose] public section

noncomputable section

open Filter Function InformationTheory Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2408_14446

/-! ### 1. Varadhan Lifting to General `r ∈ ℝ`: Theorem 3.7 (`Theorem_LDP`) -/

private lemma energy_zero_add_quad_shift (r : ℝ) (h : HeightFun) :
    permutonEnergy 0 h + ((r * (heightQuadTerm h - 1 / 2) : ℝ) : EReal) =
      permutonEnergy r h - ((r / 2 : ℝ) : EReal) := by
  rw [permutonEnergy_def, permutonEnergy_def, zero_mul, EReal.coe_zero, add_zero]
  by_cases htop : klDiv h.toPermuton.toMeasure Permuton.indep.toMeasure = ⊤
  · simp [htop, sub_eq_add_neg]
  · have hreal : (klDiv h.toPermuton.toMeasure Permuton.indep.toMeasure : EReal) =
        (((klDiv h.toPermuton.toMeasure Permuton.indep.toMeasure).toReal : ℝ) : EReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal htop]
      rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
    rw [hreal, ← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub]
    congr 1; ring

/-- **Theorem 3.7 Upper Bound (`Theorem_LDP`, `eq_Probability_upper_bound`,
`6v_perm4.tex:443-446`)**: for any closed `A ⊆ restrictedHeightSet x y I` and any `r ∈ ℝ`,
`limsup_{n → ∞} ldpLogAvg r (M * (n + 1)) A ≤ ⨆ h ∈ A, (permutonEnergy r h - r / 2)`. -/
theorem theorem_ldp_upper {k l : ℕ} (x : RationalUnitGrid k) (y : RationalUnitGrid l)
    (I : Matrix (Fin k) (Fin l) Bool) (M : ℕ) (hM : 0 < M)
    (hx_div : ∀ u, ∃ m : ℕ, (M : ℚ) * x.pts u = m)
    (hy_div : ∀ v, ∃ m : ℕ, (M : ℚ) * y.pts v = m)
    (r : ℝ) {A : Set HeightFun}
    (hA_sub : A ⊆ restrictedHeightSet x.toUnitGrid y.toUnitGrid I) (hA_closed : IsClosed A) :
    limsup (fun n : ℕ ↦ @ldpLogAvg r (M * (n + 1))
      ⟨(Nat.mul_pos hM (Nat.succ_pos n)).ne'⟩ A) atTop ≤
      ⨆ h ∈ A, (permutonEnergy r h - ((r / 2 : ℝ) : EReal)) := by
  classical
  by_cases hA_emp : A = ∅
  · subst hA_emp
    have hbot : ∀ n : ℕ, @ldpLogAvg r (M * (n + 1))
        ⟨(Nat.mul_pos hM (Nat.succ_pos n)).ne'⟩ ∅ = ⊥ := fun n ↦ by
      let N := M * (n + 1)
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.mul_pos hM (Nat.succ_pos n))
      have : NeZero N := ⟨(Nat.mul_pos hM (Nat.succ_pos n)).ne'⟩
      rw [ldpLogAvg_eq_of_decidable]
      have hemp : Finset.univ.filter
          (fun σ : Equiv.Perm (Fin N) ↦ permHeightFun σ ∈ (∅ : Set HeightFun)) = ∅ := by
        ext; simp
      rw [hemp, Finset.sum_empty, mul_zero, ENNReal.ofReal_zero, ENNReal.log_zero,
        EReal.coe_mul_bot_of_pos (one_div_pos.mpr hN_pos)]
    simp [hbot]
  have hA_ne : A.Nonempty := Set.nonempty_iff_ne_empty.mpr hA_emp
  have hA_comp : IsCompact A :=
    IsCompact.of_isClosed_subset (isCompact_restrictedHeightSet x.toUnitGrid y.toUnitGrid I)
      hA_closed hA_sub
  let Φ : HeightFun → ℝ := fun h ↦ r * (heightQuadTerm h - 1 / 2)
  have hΦ_cont : Continuous Φ :=
    continuous_const.mul (continuous_heightQuadTerm.sub continuous_const)
  have hsup_lt_top : (⨆ h ∈ A, (permutonEnergy r h - ((r / 2 : ℝ) : EReal))) < ⊤ := by
    refine lt_of_le_of_lt (iSup₂_le fun h _ ↦ ?_) (EReal.coe_lt_top (|r| - r / 2))
    rw [sub_eq_add_neg, ← EReal.coe_neg, sub_eq_add_neg (|r|) (r / 2), EReal.coe_add]
    exact add_le_add (permutonEnergy_le_abs r h) le_rfl
  have h_forall_beta : ∀ β : ℝ,
      (⨆ h ∈ A, (permutonEnergy r h - ((r / 2 : ℝ) : EReal))) < (β : EReal) →
      limsup (fun n : ℕ ↦ @ldpLogAvg r (M * (n + 1))
        ⟨(Nat.mul_pos hM (Nat.succ_pos n)).ne'⟩ A) atTop ≤ (β : EReal) := by
    intro β hβ_gt
    obtain ⟨β₀, hsup_lt_β₀, hβ₀_lt_β⟩ : ∃ β₀ : ℝ,
        (⨆ h ∈ A, (permutonEnergy r h - ((r / 2 : ℝ) : EReal))) < (β₀ : EReal) ∧ β₀ < β := by
      by_cases hb : (⨆ h ∈ A, (permutonEnergy r h - ((r / 2 : ℝ) : EReal))) = ⊥
      · exact ⟨β - 1, by rw [hb]; exact EReal.bot_lt_coe _, by linarith⟩
      · lift (⨆ h ∈ A, (permutonEnergy r h - ((r / 2 : ℝ) : EReal))) to ℝ using
          ⟨hsup_lt_top.ne, hb⟩ with S
        rw [EReal.coe_lt_coe_iff] at hβ_gt
        exact ⟨(S + β) / 2, EReal.coe_lt_coe_iff.mpr (by linarith), by linarith⟩
    let ε := (β - β₀) / 4
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hball : ∀ h_i ∈ A, ∃ δ_i : ℝ, 0 < δ_i ∧
        ∀ h ∈ Metric.closedBall h_i δ_i, |Φ h - Φ h_i| ≤ ε := fun h_i _ ↦ by
      obtain ⟨δ', hδ'_pos, hδ'_spec⟩ := Metric.continuousAt_iff.mp hΦ_cont.continuousAt ε hε
      refine ⟨δ' / 2, half_pos hδ'_pos, fun h hh ↦ ?_⟩
      exact (Real.dist_eq _ _ ▸ hδ'_spec (lt_of_le_of_lt hh (by linarith))).le
    choose δ_fun hδ_pos hδ_osc using hball
    let U_open : A → Set HeightFun := fun pt ↦ Metric.ball pt.1 (δ_fun pt.1 pt.2)
    obtain ⟨G, hG_cover⟩ := hA_comp.elim_finite_subcover U_open
      (fun _ ↦ Metric.isOpen_ball)
      (fun h hh ↦ Set.mem_iUnion.mpr ⟨⟨h, hh⟩, Metric.mem_ball_self (hδ_pos h hh)⟩)
    have hG_ne : G.Nonempty := by
      obtain ⟨h₀, hh₀⟩ := hA_ne
      obtain ⟨pt, hpt⟩ := Set.mem_iUnion₂.mp (hG_cover hh₀)
      exact ⟨pt, hpt.1⟩
    let Ci : A → Set HeightFun := fun pt ↦ A ∩ Metric.closedBall pt.1 (δ_fun pt.1 pt.2)
    have hCi_closed : ∀ pt : A, IsClosed (Ci pt) :=
      fun _ ↦ hA_closed.inter Metric.isClosed_closedBall
    have hCi_sub : ∀ pt : A, Ci pt ⊆ restrictedHeightSet x.toUnitGrid y.toUnitGrid I :=
      fun _ ↦ Set.inter_subset_left.trans hA_sub
    have hCi_ev : ∀ pt ∈ G, ∀ᶠ n : ℕ in atTop,
        @ldpLogAvg 0 (M * (n + 1)) ⟨(Nat.mul_pos hM (Nat.succ_pos n)).ne'⟩ (Ci pt) ≤
          ((β - Φ pt.1 - 2 * ε : ℝ) : EReal) := by
      intro pt _
      have hsup_Ci :
          (⨆ h ∈ Ci pt, permutonEnergy 0 h) < ((β - Φ pt.1 - 5 * ε / 2 : ℝ) : EReal) := by
        refine lt_of_le_of_lt (iSup₂_le fun h hh ↦ ?_)
          (EReal.coe_lt_coe_iff.mpr (show β₀ - Φ pt.1 + ε < β - Φ pt.1 - 5 * ε / 2 by
            dsimp [ε]; linarith))
        have hosc : Φ pt.1 - ε ≤ Φ h := by linarith [(abs_le.mp (hδ_osc pt.1 pt.2 h hh.2)).1]
        have h1 : permutonEnergy 0 h + ((Φ h : ℝ) : EReal) ≤ (β₀ : EReal) := by
          rw [energy_zero_add_quad_shift]
          exact (le_iSup₂ (f := fun h _ ↦ permutonEnergy r h - ((r / 2 : ℝ) : EReal)) h hh.1).trans
            hsup_lt_β₀.le
        by_cases hb0 : permutonEnergy 0 h = ⊥
        · rw [hb0]; exact bot_le
        · lift permutonEnergy 0 h to ℝ using ⟨permutonEnergy_ne_top 0 h, hb0⟩ with e₀
          rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h1
          exact EReal.coe_le_coe_iff.mpr (by linarith)
      have hls := (theorem_ldp_upper_zero x y I M hM hx_div hy_div (hCi_sub pt)
        (hCi_closed pt)).trans_lt hsup_Ci
      exact eventually_lt_of_limsup_lt (hls.trans (EReal.coe_lt_coe_iff.mpr (by linarith)))
        (by isBoundedDefault) |>.mono fun _ h ↦ h.le
    have hall_G : ∀ᶠ n : ℕ in atTop, ∀ pt ∈ G,
        @ldpLogAvg 0 (M * (n + 1)) ⟨(Nat.mul_pos hM (Nat.succ_pos n)).ne'⟩ (Ci pt) ≤
          ((β - Φ pt.1 - 2 * ε : ℝ) : EReal) :=
      (Filter.eventually_all_finset G).mpr hCi_ev
    have hconst_tend : Tendsto (fun n : ℕ ↦
        Real.log ((G.card : ℝ) * Real.exp (r / 4)) / ((M * (n + 1) : ℕ) : ℝ)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
      exact_mod_cast (Nat.le_succ n).trans (Nat.le_mul_of_pos_left _ hM)
    have hev_final : ∀ᶠ n : ℕ in atTop,
        @ldpLogAvg r (M * (n + 1)) ⟨(Nat.mul_pos hM (Nat.succ_pos n)).ne'⟩ A ≤
          (β : EReal) := by
      filter_upwards [hall_G, hconst_tend (Iio_mem_nhds hε)] with n hnG hn_c
      let N := M * (n + 1)
      have hN_pos_nat : 0 < N := Nat.mul_pos hM (Nat.succ_pos n)
      have : NeZero N := ⟨hN_pos_nat.ne'⟩
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos_nat
      let SA := Finset.univ.filter fun σ : Equiv.Perm (Fin N) ↦ permHeightFun σ ∈ A
      by_cases hSA : SA.Nonempty
      · have hCi_sum : ∀ pt ∈ G,
            (1 / (N.factorial : ℝ)) * (∑ σ ∈ SA.filter (fun σ ↦ permHeightFun σ ∈ Ci pt),
              mallowsWeight (mallowsParam r N) σ) ≤
              Real.exp (r / 4) * Real.exp ((N : ℝ) * (β - ε)) := by
          intro pt hptG
          let SCx := Finset.univ.filter fun σ : Equiv.Perm (Fin N) ↦ permHeightFun σ ∈ Ci pt
          have hfilt_eq : (SA.filter fun σ ↦ permHeightFun σ ∈ Ci pt) = SCx := by
            ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, SA, SCx, Ci]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩
          rw [hfilt_eq]
          by_cases hSCx : SCx.Nonempty
          · have h0_le := hnG pt hptG
            rw [ldpLogAvg_eq_coe_of_nonempty 0 N (Ci pt) hSCx, EReal.coe_le_coe_iff] at h0_le
            have hw1 : ∀ σ ∈ SCx, mallowsWeight (mallowsParam 0 N) σ = 1 := fun σ _ ↦ by
              simp [mallowsWeight_def]
            rw [Finset.sum_congr rfl hw1, Finset.sum_const, nsmul_eq_mul, mul_one] at h0_le
            have hcard_pos : 0 < (1 / (N.factorial : ℝ)) * (SCx.card : ℝ) :=
              mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos N)))
                (Nat.cast_pos.mpr (Finset.card_pos.mpr hSCx))
            have hmul_N := mul_le_mul_of_nonneg_left h0_le hN_pos.le
            rw [← mul_assoc, mul_one_div_cancel hN_pos.ne', one_mul] at hmul_N
            have hexp_card : (1 / (N.factorial : ℝ)) * (SCx.card : ℝ) ≤
                Real.exp ((N : ℝ) * (β - Φ pt.1 - 2 * ε)) := by
              rw [← Real.exp_log hcard_pos]; exact Real.exp_le_exp.mpr hmul_N
            have hw_ub : ∀ σ ∈ SCx, mallowsWeight (mallowsParam r N) σ ≤
                Real.exp (r / 4) * Real.exp ((N : ℝ) * (Φ pt.1 + ε)) := fun σ hσ ↦ by
              rw [mallowsWeight_mallowsParam r σ]
              have hh_Ci : permHeightFun σ ∈ Ci pt := (Finset.mem_filter.mp hσ).2
              have hosc : Φ (permHeightFun σ) ≤ Φ pt.1 + ε := by
                linarith [(abs_le.mp (hδ_osc pt.1 pt.2 _ hh_Ci.2)).2]
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
              calc (N : ℝ) * r * (heightQuadTerm (permHeightFun σ) - 1 / 2)
                  = (N : ℝ) * Φ (permHeightFun σ) := by dsimp [Φ]; ring
                _ ≤ (N : ℝ) * (Φ pt.1 + ε) := mul_le_mul_of_nonneg_left hosc hN_pos.le
            calc (1 / (N.factorial : ℝ)) * ∑ σ ∈ SCx, mallowsWeight (mallowsParam r N) σ
                ≤ (1 / (N.factorial : ℝ)) * ∑ _ ∈ SCx,
                    (Real.exp (r / 4) * Real.exp ((N : ℝ) * (Φ pt.1 + ε))) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum hw_ub) (by positivity)
              _ = ((1 / (N.factorial : ℝ)) * (SCx.card : ℝ)) *
                    (Real.exp (r / 4) * Real.exp ((N : ℝ) * (Φ pt.1 + ε))) := by
                  rw [Finset.sum_const, nsmul_eq_mul]; ring
              _ ≤ Real.exp ((N : ℝ) * (β - Φ pt.1 - 2 * ε)) *
                    (Real.exp (r / 4) * Real.exp ((N : ℝ) * (Φ pt.1 + ε))) :=
                  mul_le_mul_of_nonneg_right hexp_card (by positivity)
              _ = Real.exp (r / 4) * Real.exp ((N : ℝ) * (β - ε)) := by
                  rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
          · simp only [Finset.not_nonempty_iff_eq_empty] at hSCx
            rw [hSCx, Finset.sum_empty, mul_zero]; positivity
        have hSA_le : (∑ σ ∈ SA, mallowsWeight (mallowsParam r N) σ) ≤
            ∑ pt ∈ G, ∑ σ ∈ SA.filter (fun σ ↦ permHeightFun σ ∈ Ci pt),
              mallowsWeight (mallowsParam r N) σ := by
          have hpt : ∀ σ ∈ SA, mallowsWeight (mallowsParam r N) σ ≤
              ∑ pt ∈ G,
                if permHeightFun σ ∈ Ci pt then mallowsWeight (mallowsParam r N) σ else 0 :=
            fun σ hσ ↦ by
              have hmemA : permHeightFun σ ∈ A := (Finset.mem_filter.mp hσ).2
              obtain ⟨pt, hptG, hpt_ball⟩ := Set.mem_iUnion₂.mp (hG_cover hmemA)
              have hmemCi : permHeightFun σ ∈ Ci pt :=
                ⟨hmemA, Metric.ball_subset_closedBall hpt_ball⟩
              refine (Finset.single_le_sum (f := fun y ↦ if permHeightFun σ ∈ Ci y then
                mallowsWeight (mallowsParam r N) σ else 0)
                (fun y _ ↦ by split_ifs; exacts [(mallowsWeight_pos (mallowsParam_pos r N) σ).le,
                  le_rfl]) hptG).trans' ?_
              simp [hmemCi]
          calc _ ≤ ∑ σ ∈ SA, ∑ pt ∈ G,
                if permHeightFun σ ∈ Ci pt then mallowsWeight (mallowsParam r N) σ else 0 :=
              Finset.sum_le_sum hpt
            _ = ∑ pt ∈ G, ∑ σ ∈ SA,
                if permHeightFun σ ∈ Ci pt then mallowsWeight (mallowsParam r N) σ else 0 :=
              Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun pt _ ↦ (Finset.sum_filter _ _).symm
        have htot : (1 / (N.factorial : ℝ)) * ∑ σ ∈ SA, mallowsWeight (mallowsParam r N) σ ≤
            ((G.card : ℝ) * Real.exp (r / 4)) * Real.exp ((N : ℝ) * (β - ε)) := by
          calc _ ≤ (1 / (N.factorial : ℝ)) * ∑ pt ∈ G,
                ∑ σ ∈ SA.filter (fun σ ↦ permHeightFun σ ∈ Ci pt),
                  mallowsWeight (mallowsParam r N) σ :=
              mul_le_mul_of_nonneg_left hSA_le (by positivity)
            _ = ∑ pt ∈ G, (1 / (N.factorial : ℝ)) *
                ∑ σ ∈ SA.filter (fun σ ↦ permHeightFun σ ∈ Ci pt),
                  mallowsWeight (mallowsParam r N) σ := Finset.mul_sum _ _ _
            _ ≤ ∑ _ ∈ G, Real.exp (r / 4) * Real.exp ((N : ℝ) * (β - ε)) :=
              Finset.sum_le_sum fun pt hpt ↦ hCi_sum pt hpt
            _ = ((G.card : ℝ) * Real.exp (r / 4)) * Real.exp ((N : ℝ) * (β - ε)) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        rw [ldpLogAvg_eq_coe_of_nonempty r N A hSA, EReal.coe_le_coe_iff]
        have hpos_G : 0 < (G.card : ℝ) * Real.exp (r / 4) :=
          mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hG_ne)) (Real.exp_pos _)
        have hpos_SA : 0 < (1 / (N.factorial : ℝ)) * ∑ σ ∈ SA, mallowsWeight (mallowsParam r N) σ :=
          mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos N)))
            (Finset.sum_pos (fun σ _ ↦ mallowsWeight_pos (mallowsParam_pos r N) σ) hSA)
        have hlog_le := Real.log_le_log hpos_SA htot
        rw [Real.log_mul hpos_G.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_le
        have hdiv := mul_le_mul_of_nonneg_left hlog_le (one_div_nonneg.mpr hN_pos.le)
        have heq : (1 / (N : ℝ)) * (Real.log ((G.card : ℝ) * Real.exp (r / 4)) +
            (N : ℝ) * (β - ε)) =
            Real.log ((G.card : ℝ) * Real.exp (r / 4)) / (N : ℝ) + (β - ε) := by
          field_simp [hN_pos.ne']
        have hc_lt : Real.log ((G.card : ℝ) * Real.exp (r / 4)) / (N : ℝ) < ε := by
          simpa [N] using Set.mem_Iio.mp hn_c
        linarith
      · simp only [Finset.not_nonempty_iff_eq_empty] at hSA
        rw [ldpLogAvg_eq_of_decidable]
        change ((1 / (N : ℝ) : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ((1 / (N.factorial : ℝ)) *
          ∑ σ ∈ SA, mallowsWeight (mallowsParam r N) σ)) ≤ _
        rw [hSA, Finset.sum_empty, mul_zero, ENNReal.ofReal_zero, ENNReal.log_zero,
          EReal.coe_mul_bot_of_pos (one_div_pos.mpr hN_pos)]
        exact bot_le
    exact limsup_le_of_le (by isBoundedDefault) hev_final
  by_cases hbot : (⨆ h ∈ A, (permutonEnergy r h - ((r / 2 : ℝ) : EReal))) = ⊥
  · rw [hbot]
    cases hls : limsup (fun n : ℕ ↦ @ldpLogAvg r (M * (n + 1))
        ⟨(Nat.mul_pos hM (Nat.succ_pos n)).ne'⟩ A) atTop with
    | bot => exact le_rfl
    | top =>
      exact absurd (hls ▸ h_forall_beta 0 (hbot ▸ EReal.bot_lt_coe 0))
        (not_le_of_gt (EReal.coe_lt_top 0))
    | coe b =>
      exact absurd (hls ▸ h_forall_beta (b - 1) (hbot ▸ EReal.bot_lt_coe _))
        (not_le_of_gt (EReal.coe_lt_coe_iff.mpr (by linarith)))
  · lift (⨆ h ∈ A, (permutonEnergy r h - ((r / 2 : ℝ) : EReal))) to ℝ using
      ⟨hsup_lt_top.ne, hbot⟩ with S
    refine ereal_le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [← EReal.coe_add]
    exact h_forall_beta (S + ε) (EReal.coe_lt_coe_iff.mpr (by linarith))

/-- **Theorem 3.7 Lower Bound (`Theorem_LDP`, `eq_Probability_lower_bound`,
`6v_perm4.tex:447-450`)**: for any relatively open `A ⊆ restrictedHeightSet x y I` and any `r ∈ ℝ`,
`⨆ h ∈ A, (permutonEnergy r h - r / 2) ≤ liminf_{n → ∞} ldpLogAvg r (M * (n + 1)) A`. -/
theorem theorem_ldp_lower {k l : ℕ} (x : RationalUnitGrid k) (y : RationalUnitGrid l)
    (I : Matrix (Fin k) (Fin l) Bool) (M : ℕ) (hM : 0 < M)
    (hx_div : ∀ u, ∃ m : ℕ, (M : ℚ) * x.pts u = m)
    (hy_div : ∀ v, ∃ m : ℕ, (M : ℚ) * y.pts v = m)
    (r : ℝ) {A : Set HeightFun}
    (hA_open : ∃ U : Set HeightFun, IsOpen U ∧
      A = U ∩ restrictedHeightSet x.toUnitGrid y.toUnitGrid I) :
    (⨆ h ∈ A, (permutonEnergy r h - ((r / 2 : ℝ) : EReal))) ≤
      liminf (fun n : ℕ ↦ @ldpLogAvg r (M * (n + 1))
        ⟨(Nat.mul_pos hM (Nat.succ_pos n)).ne'⟩ A) atTop := by
  rcases hA_open with ⟨U, hU_open, rfl⟩
  refine iSup₂_le fun h₀ ⟨hh₀_U, hh₀_K⟩ ↦ ?_
  rw [← energy_zero_add_quad_shift r h₀]
  by_cases hbot : permutonEnergy 0 h₀ = ⊥
  · rw [hbot, EReal.bot_add]; exact bot_le
  lift permutonEnergy 0 h₀ to ℝ using ⟨permutonEnergy_ne_top 0 h₀, hbot⟩ with E₀ hE₀
  rw [← EReal.coe_add]
  let Φ : HeightFun → ℝ := fun h ↦ r * (heightQuadTerm h - 1 / 2)
  have hΦ_cont : Continuous Φ :=
    continuous_const.mul (continuous_heightQuadTerm.sub continuous_const)
  suffices hall_eps : ∀ ε : ℝ, 0 < ε →
      ((E₀ + Φ h₀ - ε : ℝ) : EReal) ≤ liminf (fun n : ℕ ↦ @ldpLogAvg r (M * (n + 1))
        ⟨(Nat.mul_pos hM (Nat.succ_pos n)).ne'⟩
        (U ∩ restrictedHeightSet x.toUnitGrid y.toUnitGrid I)) atTop by
    have hsup_eq : ((E₀ + Φ h₀ : ℝ) : EReal) =
        ⨆ n : ℕ, ((E₀ + Φ h₀ - 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
      refine le_antisymm ?_ (iSup_le fun n ↦ EReal.coe_le_coe_iff.mpr (by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith))
      refine ereal_le_of_forall_pos_le_add fun δ hδ ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
      have h1 : 1 / ((n : ℝ) + 1) < δ := by
        rw [div_lt_iff₀ (by positivity)]
        have h2 : 1 < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn
        linarith
      calc ((E₀ + Φ h₀ : ℝ) : EReal)
          = (((E₀ + Φ h₀ - 1 / ((n : ℝ) + 1)) + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
            congr 1; ring
        _ = ((E₀ + Φ h₀ - 1 / ((n : ℝ) + 1) : ℝ) : EReal) +
              ((1 / ((n : ℝ) + 1) : ℝ) : EReal) :=
            EReal.coe_add _ _
        _ ≤ (⨆ k : ℕ, ((E₀ + Φ h₀ - 1 / ((k : ℝ) + 1) : ℝ) : EReal)) + (δ : EReal) :=
            add_le_add (le_iSup (fun k : ℕ ↦ ((E₀ + Φ h₀ - 1 / ((k : ℝ) + 1) : ℝ) : EReal)) n)
              (EReal.coe_le_coe_iff.mpr h1.le)
    rw [hsup_eq]
    exact iSup_le fun n ↦ hall_eps _ (by positivity)
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_osc⟩ :=
    Metric.continuousAt_iff.mp hΦ_cont.continuousAt (ε / 3) (by linarith)
  let U' := U ∩ Metric.ball h₀ δ
  have hU'_open : IsOpen U' := hU_open.inter Metric.isOpen_ball
  let A' := U' ∩ restrictedHeightSet x.toUnitGrid y.toUnitGrid I
  have hh₀_A' : h₀ ∈ A' := ⟨⟨hh₀_U, Metric.mem_ball_self hδ_pos⟩, hh₀_K⟩
  have h0_lb := theorem_ldp_lower_zero x y I M hM hx_div hy_div ⟨U', hU'_open, rfl⟩
  have hE₀_lt : ((E₀ - ε / 3 : ℝ) : EReal) < liminf (fun n : ℕ ↦ @ldpLogAvg 0 (M * (n + 1))
      ⟨(Nat.mul_pos hM (Nat.succ_pos n)).ne'⟩ A') atTop := by
    refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith) :
        ((E₀ - ε / 3 : ℝ) : EReal) < (E₀ : EReal)) ?_
    rw [hE₀]
    exact (le_iSup₂ (f := fun h _ ↦ permutonEnergy 0 h) h₀ hh₀_A').trans h0_lb
  have hev0 := eventually_lt_of_lt_liminf hE₀_lt (by isBoundedDefault)
  have hr4_tend : Tendsto (fun n : ℕ ↦ |r / 4| / ((M * (n + 1) : ℕ) : ℝ)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
    exact_mod_cast (Nat.le_succ n).trans (Nat.le_mul_of_pos_left _ hM)
  have hev_r : ∀ᶠ n : ℕ in atTop,
      ((E₀ + Φ h₀ - ε : ℝ) : EReal) ≤ @ldpLogAvg r (M * (n + 1))
        ⟨(Nat.mul_pos hM (Nat.succ_pos n)).ne'⟩
        (U ∩ restrictedHeightSet x.toUnitGrid y.toUnitGrid I) := by
    filter_upwards [hev0, hr4_tend (Iio_mem_nhds (show 0 < ε / 3 by linarith))] with n hn0 hnr4
    let N := M * (n + 1)
    have hN_pos_nat : 0 < N := Nat.mul_pos hM (Nat.succ_pos n)
    have : NeZero N := ⟨hN_pos_nat.ne'⟩
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos_nat
    let _ : DecidablePred (· ∈ A') := Classical.decPred (· ∈ A')
    let _ : DecidablePred (· ∈ U ∩ restrictedHeightSet x.toUnitGrid y.toUnitGrid I) :=
      Classical.decPred _
    let SA' := Finset.univ.filter fun σ : Equiv.Perm (Fin N) ↦ permHeightFun σ ∈ A'
    have hSA'_ne : SA'.Nonempty := by
      by_contra hemp
      simp only [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [ldpLogAvg_eq_of_decidable] at hn0
      change _ < ((1 / (N : ℝ) : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal ((1 / (N.factorial : ℝ)) *
        ∑ σ ∈ SA', mallowsWeight (mallowsParam 0 N) σ)) at hn0
      rw [hemp, Finset.sum_empty, mul_zero, ENNReal.ofReal_zero, ENNReal.log_zero,
        EReal.coe_mul_bot_of_pos (one_div_pos.mpr hN_pos)] at hn0
      exact not_lt_bot hn0
    have hA'_sub : A' ⊆ U ∩ restrictedHeightSet x.toUnitGrid y.toUnitGrid I :=
      fun _ h ↦ ⟨h.1.1, h.2⟩
    have hSA_ne : (Finset.univ.filter fun σ : Equiv.Perm (Fin N) ↦
        permHeightFun σ ∈ U ∩ restrictedHeightSet x.toUnitGrid y.toUnitGrid I).Nonempty :=
      hSA'_ne.mono fun σ hσ ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA'_sub (Finset.mem_filter.mp hσ).2⟩
    rw [ldpLogAvg_eq_coe_of_nonempty 0 N A' hSA'_ne, EReal.coe_lt_coe_iff] at hn0
    rw [ldpLogAvg_eq_coe_of_nonempty r N _ hSA_ne, EReal.coe_le_coe_iff]
    have hw_lb : ∀ σ ∈ SA',
        Real.exp (r / 4 + (N : ℝ) * (Φ h₀ - ε / 3)) ≤ mallowsWeight (mallowsParam r N) σ :=
      fun σ hσ ↦ by
        rw [mallowsWeight_mallowsParam r σ, Real.exp_add]
        have hh_ball : permHeightFun σ ∈ Metric.ball h₀ δ := (Finset.mem_filter.mp hσ).2.1.2
        have hosc : Φ h₀ - ε / 3 ≤ Φ (permHeightFun σ) := by
          have hd := hδ_osc hh_ball
          rw [Real.dist_eq] at hd
          linarith [(abs_lt.mp hd).1]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
        calc (N : ℝ) * (Φ h₀ - ε / 3) ≤ (N : ℝ) * Φ (permHeightFun σ) :=
            mul_le_mul_of_nonneg_left hosc hN_pos.le
          _ = (N : ℝ) * r * (heightQuadTerm (permHeightFun σ) - 1 / 2) := by dsimp [Φ]; ring
    have hw1 : ∀ σ ∈ SA', mallowsWeight (mallowsParam 0 N) σ = 1 := fun σ _ ↦ by
      simp [mallowsWeight_def]
    rw [Finset.sum_congr rfl hw1, Finset.sum_const, nsmul_eq_mul, mul_one] at hn0
    have hsum_lb : ((1 / (N.factorial : ℝ)) * (SA'.card : ℝ)) *
        Real.exp (r / 4 + (N : ℝ) * (Φ h₀ - ε / 3)) ≤
        (1 / (N.factorial : ℝ)) * ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin N) ↦
          permHeightFun σ ∈ U ∩ restrictedHeightSet x.toUnitGrid y.toUnitGrid I),
          mallowsWeight (mallowsParam r N) σ := by
      have hsub : SA' ⊆ Finset.univ.filter (fun σ : Equiv.Perm (Fin N) ↦
          permHeightFun σ ∈ U ∩ restrictedHeightSet x.toUnitGrid y.toUnitGrid I) :=
        fun _ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA'_sub (Finset.mem_filter.mp hσ).2⟩
      calc ((1 / (N.factorial : ℝ)) * (SA'.card : ℝ)) *
            Real.exp (r / 4 + (N : ℝ) * (Φ h₀ - ε / 3))
          = (1 / (N.factorial : ℝ)) * ∑ _ ∈ SA', Real.exp (r / 4 + (N : ℝ) * (Φ h₀ - ε / 3)) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        _ ≤ (1 / (N.factorial : ℝ)) * ∑ σ ∈ SA', mallowsWeight (mallowsParam r N) σ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hw_lb) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub
              fun σ _ _ ↦ (mallowsWeight_pos (mallowsParam_pos r N) σ).le) (by positivity)
    have hcard_pos : 0 < (1 / (N.factorial : ℝ)) * (SA'.card : ℝ) :=
      mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos N)))
        (Nat.cast_pos.mpr (Finset.card_pos.mpr hSA'_ne))
    have hlog_le := Real.log_le_log (mul_pos hcard_pos (Real.exp_pos _)) hsum_lb
    rw [Real.log_mul hcard_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_le
    have hdiv := mul_le_mul_of_nonneg_left hlog_le (one_div_nonneg.mpr hN_pos.le)
    have hr4_lt : |r / 4| / (N : ℝ) < ε / 3 := by simpa [N] using Set.mem_Iio.mp hnr4
    have hr4_lb : -(ε / 3) < (r / 4) / (N : ℝ) := by
      have : -(|r / 4| / (N : ℝ)) ≤ (r / 4) / (N : ℝ) := by
        rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_abs_le _) hN_pos.le
      linarith
    have heq : (1 / (N : ℝ)) * (Real.log ((1 / (N.factorial : ℝ)) * (SA'.card : ℝ)) +
        (r / 4 + (N : ℝ) * (Φ h₀ - ε / 3))) =
        (1 / (N : ℝ)) * Real.log ((1 / (N.factorial : ℝ)) * (SA'.card : ℝ)) +
          (r / 4) / (N : ℝ) + (Φ h₀ - ε / 3) := by
      field_simp [hN_pos.ne']; ring
    linarith
  exact le_liminf_of_le (by isBoundedDefault) hev_r

/-- **Theorem 3.7 (`Theorem_LDP`, `6v_perm4.tex:443-451`)**: combined large deviation upper bound on
closed subsets and lower bound on relatively open subsets of `restrictedHeightSet x y I`. -/
theorem theorem_ldp {k l : ℕ} (x : RationalUnitGrid k) (y : RationalUnitGrid l)
    (I : Matrix (Fin k) (Fin l) Bool) (M : ℕ) (hM : 0 < M)
    (hx_div : ∀ u, ∃ m : ℕ, (M : ℚ) * x.pts u = m)
    (hy_div : ∀ v, ∃ m : ℕ, (M : ℚ) * y.pts v = m) (r : ℝ) :
    (∀ A ⊆ restrictedHeightSet x.toUnitGrid y.toUnitGrid I, IsClosed A →
      limsup (fun n : ℕ ↦ @ldpLogAvg r (M * (n + 1))
        ⟨(Nat.mul_pos hM (Nat.succ_pos n)).ne'⟩ A) atTop ≤
        ⨆ h ∈ A, (permutonEnergy r h - ((r / 2 : ℝ) : EReal))) ∧
    (∀ A : Set HeightFun,
      (∃ U : Set HeightFun, IsOpen U ∧
        A = U ∩ restrictedHeightSet x.toUnitGrid y.toUnitGrid I) →
      (⨆ h ∈ A, (permutonEnergy r h - ((r / 2 : ℝ) : EReal))) ≤
        liminf (fun n : ℕ ↦ @ldpLogAvg r (M * (n + 1))
          ⟨(Nat.mul_pos hM (Nat.succ_pos n)).ne'⟩ A) atTop) :=
  ⟨fun _ hsub hcl ↦ theorem_ldp_upper x y I M hM hx_div hy_div r hsub hcl,
   fun _ hop ↦ theorem_ldp_lower x y I M hM hx_div hy_div r hop⟩

/-! ### 2. Corollary 3.9 (`Corollary_limit_shape`) for Restricted Mallows and Six-Vertex Measures -/

/-- **Corollary 3.9 (`Corollary_limit_shape`, `6v_perm4.tex:457-465`, Mallows formulation)**:
in the asymptotic regime `N = M * (n + 1)` on any non-degenerate `(x, y, I)` (convexity of `I` not
required, per Remark 3.10), if `h_max ∈ restrictedHeightSet x y I` is the unique maximizer of
`permutonEnergy r` on `restrictedHeightSet x y I`, then for every `ε > 0`,
`mallowsProb X_n Y_n I (mallowsParam r N) {σ | dist (permHeightFun σ) h_max < ε} → 1` as `n → ∞`. -/
theorem corollary_limit_shape_mallows {k l : ℕ} (x : RationalUnitGrid k) (y : RationalUnitGrid l)
    (I : Matrix (Fin k) (Fin l) Bool)
    (hnd : IsNonDegenerate x.toUnitGrid.toRealGrid y.toUnitGrid.toRealGrid I)
    (M : ℕ) (hM : 0 < M)
    (hx_div : ∀ u, ∃ m : ℕ, (M : ℚ) * x.pts u = m)
    (hy_div : ∀ v, ∃ m : ℕ, (M : ℚ) * y.pts v = m)
    (r : ℝ) (h_max : HeightFun)
    (hh_max_mem : h_max ∈ restrictedHeightSet x.toUnitGrid y.toUnitGrid I)
    (hh_max_uniq : ∀ h ∈ restrictedHeightSet x.toUnitGrid y.toUnitGrid I,
      h ≠ h_max → permutonEnergy r h < permutonEnergy r h_max)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      let hMn : 0 < M * (n + 1) := Nat.mul_pos hM (Nat.succ_pos n)
      let _ : NeZero (M * (n + 1)) := ⟨hMn.ne'⟩
      mallowsProb (x.toDiscreteGrid M (n + 1) hMn hx_div)
        (y.toDiscreteGrid M (n + 1) hMn hy_div) I (mallowsParam r (M * (n + 1)))
        {σ | dist (permHeightFun σ) h_max < ε}) atTop (𝓝 1) := by
  classical
  let K := restrictedHeightSet x.toUnitGrid y.toUnitGrid I
  have hgt_bot : ⊥ < permutonEnergy r h_max := by
    obtain ⟨h₁, hh₁_mem, hh₁_gt⟩ :=
      exists_gt_bot_permutonEnergy_of_isNonDegenerate x.toUnitGrid y.toUnitGrid I hnd r
    by_cases heq : h₁ = h_max
    · rwa [← heq]
    · exact hh₁_gt.trans (hh_max_uniq h₁ hh₁_mem heq)
  have hne_bot : permutonEnergy r h_max ≠ ⊥ := hgt_bot.ne'
  lift permutonEnergy r h_max to ℝ using ⟨permutonEnergy_ne_top r h_max, hne_bot⟩ with E_max hE_max
  let A_bad := K ∩ {h : HeightFun | ε ≤ dist h h_max}
  have hA_bad_closed : IsClosed A_bad :=
    (isClosed_restrictedHeightSet x.toUnitGrid y.toUnitGrid I).inter
      (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hsup_bad_lt : (⨆ h ∈ A_bad, (permutonEnergy r h - ((r / 2 : ℝ) : EReal))) <
      ((E_max - r / 2 : ℝ) : EReal) := by
    by_cases hbad_emp : A_bad = ∅
    · rw [hbad_emp]; simp only [Set.mem_empty_iff_false, iSup_false, iSup_bot]
      exact EReal.bot_lt_coe _
    · have hcomp_bad : IsCompact A_bad :=
        IsCompact.of_isClosed_subset (isCompact_restrictedHeightSet x.toUnitGrid y.toUnitGrid I)
          hA_bad_closed Set.inter_subset_left
      by_contra hge
      push Not at hge
      have hseq : ∀ j : ℕ, ∃ h ∈ A_bad,
          ((E_max - 1 / ((j : ℝ) + 1) : ℝ) : EReal) ≤ permutonEnergy r h := fun j ↦ by
        have hlt : ((E_max - r / 2 - 1 / ((j : ℝ) + 1) : ℝ) : EReal) <
            ⨆ h ∈ A_bad, (permutonEnergy r h - ((r / 2 : ℝ) : EReal)) :=
          lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by
            have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
            linarith)) hge
        obtain ⟨h, hh_lt⟩ := lt_iSup_iff.mp hlt
        obtain ⟨hh_mem, hh_gt⟩ := lt_iSup_iff.mp hh_lt
        refine ⟨h, hh_mem, ?_⟩
        by_cases hb : permutonEnergy r h = ⊥
        · rw [hb, EReal.bot_sub] at hh_gt; exact absurd hh_gt not_lt_bot
        · lift permutonEnergy r h to ℝ using ⟨permutonEnergy_ne_top r h, hb⟩ with eh
          rw [← EReal.coe_sub, EReal.coe_lt_coe_iff] at hh_gt
          exact EReal.coe_le_coe_iff.mpr (by linarith)
      choose hseq_f hf_mem hf_ge using hseq
      obtain ⟨h_lim, hlim_mem, φ, hφ_mono, hφ_tend⟩ := hcomp_bad.isSeqCompact hf_mem
      have hne_max : h_lim ≠ h_max := fun heq ↦ by
        have hd : ε ≤ dist h_lim h_max := hlim_mem.2
        rw [heq, dist_self] at hd; linarith
      have hlt_max : permutonEnergy r h_lim < (E_max : EReal) :=
        hh_max_uniq h_lim hlim_mem.1 hne_max
      obtain ⟨β', hlt_β', hβ'_lt⟩ : ∃ β' : ℝ,
          permutonEnergy r h_lim < (β' : EReal) ∧ β' < E_max := by
        by_cases hb : permutonEnergy r h_lim = ⊥
        · exact ⟨E_max - 1, hb ▸ EReal.bot_lt_coe _, by linarith⟩
        · lift permutonEnergy r h_lim to ℝ using ⟨permutonEnergy_ne_top r h_lim, hb⟩ with elim
          rw [EReal.coe_lt_coe_iff] at hlt_max
          exact ⟨(elim + E_max) / 2, EReal.coe_lt_coe_iff.mpr (by linarith), by linarith⟩
      have hev1 : ∀ᶠ j : ℕ in atTop, permutonEnergy r (hseq_f (φ j)) < (β' : EReal) :=
        hφ_tend.eventually (upperSemicontinuous_permutonEnergy r h_lim (β' : EReal) hlt_β')
      obtain ⟨J, hJ⟩ := exists_nat_gt (1 / (E_max - β'))
      have hev2 : ∀ᶠ j : ℕ in atTop, β' < E_max - 1 / ((φ j : ℝ) + 1) := by
        filter_upwards [eventually_ge_atTop J] with j hj
        have hφj : J ≤ φ j := hj.trans (hφ_mono.id_le j)
        have h1 : 1 / ((φ j : ℝ) + 1) < E_max - β' := by
          rw [div_lt_iff₀ (by positivity)]
          have h2 : 1 < (J : ℝ) * (E_max - β') := (div_lt_iff₀ (by linarith)).mp hJ
          have h3 : (J : ℝ) ≤ (φ j : ℝ) := by exact_mod_cast hφj
          nlinarith
        linarith
      obtain ⟨j, hj1, hj2⟩ := (hev1.and hev2).exists
      exact not_lt_of_ge (hf_ge (φ j)) (hj1.trans (EReal.coe_lt_coe_iff.mpr hj2))
  obtain ⟨β₀, hsup_lt_β₀, hβ₀_lt⟩ : ∃ β₀ : ℝ,
      (⨆ h ∈ A_bad, (permutonEnergy r h - ((r / 2 : ℝ) : EReal))) < (β₀ : EReal) ∧
      β₀ < E_max - r / 2 := by
    by_cases hb : (⨆ h ∈ A_bad, (permutonEnergy r h - ((r / 2 : ℝ) : EReal))) = ⊥
    · exact ⟨E_max - r / 2 - 1, hb ▸ EReal.bot_lt_coe _, by linarith⟩
    · have htop : (⨆ h ∈ A_bad, (permutonEnergy r h - ((r / 2 : ℝ) : EReal))) ≠ ⊤ :=
        (hsup_bad_lt.trans (EReal.coe_lt_top _)).ne
      lift (⨆ h ∈ A_bad, (permutonEnergy r h - ((r / 2 : ℝ) : EReal))) to ℝ using ⟨htop, hb⟩ with S
      rw [EReal.coe_lt_coe_iff] at hsup_bad_lt
      exact ⟨(S + (E_max - r / 2)) / 2, EReal.coe_lt_coe_iff.mpr (by linarith), by linarith⟩
  let δ := (E_max - r / 2 - β₀) / 3
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hls_bad := (theorem_ldp_upper x y I M hM hx_div hy_div r Set.inter_subset_left
    hA_bad_closed).trans_lt (hsup_lt_β₀.trans (EReal.coe_lt_coe_iff.mpr
      (show β₀ < E_max - r / 2 - 2 * δ by dsimp [δ]; linarith)))
  have hev_bad := eventually_lt_of_limsup_lt hls_bad (by isBoundedDefault)
  have hli_all : ((E_max - r / 2 - δ : ℝ) : EReal) < liminf (fun n : ℕ ↦
      @ldpLogAvg r (M * (n + 1)) ⟨(Nat.mul_pos hM (Nat.succ_pos n)).ne'⟩ K) atTop := by
    refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith) :
        ((E_max - r / 2 - δ : ℝ) : EReal) < ((E_max - r / 2 : ℝ) : EReal)) ?_
    have heq_emax : ((E_max - r / 2 : ℝ) : EReal) =
        permutonEnergy r h_max - ((r / 2 : ℝ) : EReal) := by
      rw [EReal.coe_sub, hE_max]
    rw [heq_emax]
    exact (le_iSup₂ (f := fun h _ ↦ permutonEnergy r h - ((r / 2 : ℝ) : EReal))
      h_max hh_max_mem).trans
      (theorem_ldp_lower x y I M hM hx_div hy_div r
        ⟨Set.univ, isOpen_univ, (Set.univ_inter K).symm⟩)
  have hev_all := eventually_lt_of_lt_liminf hli_all (by isBoundedDefault)
  have hbad_prob_tend : Tendsto (fun n : ℕ ↦
      let hMn : 0 < M * (n + 1) := Nat.mul_pos hM (Nat.succ_pos n)
      let _ : NeZero (M * (n + 1)) := ⟨hMn.ne'⟩
      mallowsProb (x.toDiscreteGrid M (n + 1) hMn hx_div)
        (y.toDiscreteGrid M (n + 1) hMn hy_div) I (mallowsParam r (M * (n + 1)))
        {σ | ε ≤ dist (permHeightFun σ) h_max}) atTop (𝓝 0) := by
    have hexp_zero : Tendsto (fun n : ℕ ↦ Real.exp (-(((M * (n + 1) : ℕ) : ℝ) * δ)))
        atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)
      refine Tendsto.atTop_mul_const hδ_pos ?_
      refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
      exact_mod_cast (Nat.le_succ n).trans (Nat.le_mul_of_pos_left _ hM)
    refine squeeze_zero_norm' ?_ hexp_zero
    filter_upwards [hev_bad, hev_all] with n hbad_n hall_n
    let n' := n + 1
    let N := M * n'
    have hMn : 0 < N := Nat.mul_pos hM (Nat.succ_pos n)
    have : NeZero N := ⟨hMn.ne'⟩
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hMn
    let Xn := x.toDiscreteGrid M n' hMn hx_div
    let Yn := y.toDiscreteGrid M n' hMn hy_div
    let qn := mallowsParam r N
    have hfilt_K : Finset.univ.filter (fun σ : Equiv.Perm (Fin N) ↦ permHeightFun σ ∈ K) =
        restrictedPermFinset Xn Yn I := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_restrictedPermFinset]
      exact permHeightFun_mem_restrictedHeightSet_iff x y I M n' hMn hx_div hy_div σ
    have hne_K : (restrictedPermFinset Xn Yn I).Nonempty := by
      by_contra hemp
      simp only [Finset.not_nonempty_iff_eq_empty] at hemp
      let _ : DecidablePred (· ∈ K) := Classical.decPred (· ∈ K)
      rw [ldpLogAvg_eq_of_decidable] at hall_n
      change _ < ((1 / (N : ℝ) : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal ((1 / (N.factorial : ℝ)) *
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin N) ↦ permHeightFun σ ∈ K),
          mallowsWeight qn σ)) at hall_n
      rw [hfilt_K, hemp, Finset.sum_empty, mul_zero, ENNReal.ofReal_zero, ENNReal.log_zero,
        EReal.coe_mul_bot_of_pos (one_div_pos.mpr hN_pos)] at hall_n
      exact not_lt_bot hall_n
    have hZ_lb : Real.exp ((N : ℝ) * (E_max - r / 2 - δ)) ≤
        (1 / (N.factorial : ℝ)) * mallowsPartitionFun Xn Yn I qn := by
      let _ : DecidablePred (· ∈ K) := Classical.decPred (· ∈ K)
      have hne_fK :
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) ↦ permHeightFun σ ∈ K)).Nonempty :=
        hfilt_K ▸ hne_K
      rw [ldpLogAvg_eq_coe_of_nonempty r N K hne_fK, hfilt_K, ← mallowsPartitionFun_def,
        EReal.coe_lt_coe_iff] at hall_n
      have hmul := mul_lt_mul_of_pos_left hall_n hN_pos
      rw [← mul_assoc, mul_one_div_cancel hN_pos.ne', one_mul] at hmul
      have hZ_pos : 0 < (1 / (N.factorial : ℝ)) * mallowsPartitionFun Xn Yn I qn :=
        mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos N)))
          (mallowsPartitionFun_pos hne_K (mallowsParam_pos r N))
      rw [← Real.exp_log hZ_pos]
      exact (Real.exp_lt_exp.mpr hmul).le
    let _ : DecidablePred (· ∈ {σ : Equiv.Perm (Fin N) | ε ≤ dist (permHeightFun σ) h_max}) :=
      Classical.decPred _
    let _ : DecidablePred (· ∈ A_bad) := Classical.decPred (· ∈ A_bad)
    have hfilt_bad : (restrictedPermFinset Xn Yn I).filter
        (fun σ : Equiv.Perm (Fin N) ↦ ε ≤ dist (permHeightFun σ) h_max) =
        Finset.univ.filter (fun σ : Equiv.Perm (Fin N) ↦ permHeightFun σ ∈ A_bad) := by
      ext σ
      rw [Finset.mem_filter, ← hfilt_K, Finset.mem_filter, Finset.mem_filter]
      dsimp only [A_bad, Set.mem_inter_iff]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩
    have hnum_ub : (1 / (N.factorial : ℝ)) *
        (∑ σ ∈ (restrictedPermFinset Xn Yn I).filter
          (fun σ ↦ ε ≤ dist (permHeightFun σ) h_max), mallowsWeight qn σ) ≤
        Real.exp ((N : ℝ) * (E_max - r / 2 - 2 * δ)) := by
      rw [hfilt_bad]
      by_cases hne_b : (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) ↦
          permHeightFun σ ∈ A_bad)).Nonempty
      · rw [ldpLogAvg_eq_coe_of_nonempty r N A_bad hne_b, EReal.coe_lt_coe_iff] at hbad_n
        have hmul := mul_lt_mul_of_pos_left hbad_n hN_pos
        rw [← mul_assoc, mul_one_div_cancel hN_pos.ne', one_mul] at hmul
        have hpos_b : 0 < (1 / (N.factorial : ℝ)) *
            ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin N) ↦ permHeightFun σ ∈ A_bad),
              mallowsWeight qn σ :=
          mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos N)))
            (Finset.sum_pos (fun σ _ ↦ mallowsWeight_pos (mallowsParam_pos r N) σ) hne_b)
        rw [← Real.exp_log hpos_b]
        exact (Real.exp_lt_exp.mpr hmul).le
      · simp only [Finset.not_nonempty_iff_eq_empty] at hne_b
        rw [hne_b, Finset.sum_empty, mul_zero]; exact (Real.exp_pos _).le
    have hprob_nn : 0 ≤ mallowsProb Xn Yn I qn {σ | ε ≤ dist (permHeightFun σ) h_max} := by
      rw [mallowsProb_eq_sum_filter]
      exact div_nonneg (Finset.sum_nonneg fun σ _ ↦ (mallowsWeight_pos (mallowsParam_pos r N) σ).le)
        (mallowsPartitionFun_pos hne_K (mallowsParam_pos r N)).le
    rw [Real.norm_eq_abs, abs_of_nonneg hprob_nn, mallowsProb_eq_sum_filter]
    have hfac_ne : (1 / (N.factorial : ℝ)) ≠ 0 :=
      (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos N))).ne'
    calc (∑ σ ∈ (restrictedPermFinset Xn Yn I).filter
            (· ∈ {σ | ε ≤ dist (permHeightFun σ) h_max}),
            mallowsWeight qn σ) / mallowsPartitionFun Xn Yn I qn
        = ((1 / (N.factorial : ℝ)) *
            ∑ σ ∈ (restrictedPermFinset Xn Yn I).filter
              (fun σ ↦ ε ≤ dist (permHeightFun σ) h_max), mallowsWeight qn σ) /
          ((1 / (N.factorial : ℝ)) * mallowsPartitionFun Xn Yn I qn) := by
          rw [mul_div_mul_left _ _ hfac_ne]; rfl
      _ ≤ Real.exp ((N : ℝ) * (E_max - r / 2 - 2 * δ)) /
            Real.exp ((N : ℝ) * (E_max - r / 2 - δ)) :=
          div_le_div₀ (Real.exp_pos _).le hnum_ub (Real.exp_pos _) hZ_lb
      _ = Real.exp (-((N : ℝ) * δ)) := by rw [← Real.exp_sub]; congr 1; ring
  have hcongr : ∀ᶠ n : ℕ in atTop,
      1 - (let hMn : 0 < M * (n + 1) := Nat.mul_pos hM (Nat.succ_pos n)
           let _ : NeZero (M * (n + 1)) := ⟨hMn.ne'⟩
           mallowsProb (x.toDiscreteGrid M (n + 1) hMn hx_div)
             (y.toDiscreteGrid M (n + 1) hMn hy_div) I (mallowsParam r (M * (n + 1)))
             {σ | ε ≤ dist (permHeightFun σ) h_max}) =
      (let hMn : 0 < M * (n + 1) := Nat.mul_pos hM (Nat.succ_pos n)
       let _ : NeZero (M * (n + 1)) := ⟨hMn.ne'⟩
       mallowsProb (x.toDiscreteGrid M (n + 1) hMn hx_div)
         (y.toDiscreteGrid M (n + 1) hMn hy_div) I (mallowsParam r (M * (n + 1)))
         {σ | dist (permHeightFun σ) h_max < ε}) := by
    filter_upwards [hev_all] with n hall_n
    let n' := n + 1
    let N := M * n'
    have hMn : 0 < N := Nat.mul_pos hM (Nat.succ_pos n)
    have : NeZero N := ⟨hMn.ne'⟩
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hMn
    let Xn := x.toDiscreteGrid M n' hMn hx_div
    let Yn := y.toDiscreteGrid M n' hMn hy_div
    have hfilt_K : Finset.univ.filter (fun σ : Equiv.Perm (Fin N) ↦ permHeightFun σ ∈ K) =
        restrictedPermFinset Xn Yn I := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_restrictedPermFinset]
      exact permHeightFun_mem_restrictedHeightSet_iff x y I M n' hMn hx_div hy_div σ
    have hne_K : (restrictedPermFinset Xn Yn I).Nonempty := by
      by_contra hemp
      simp only [Finset.not_nonempty_iff_eq_empty] at hemp
      let _ : DecidablePred (· ∈ K) := Classical.decPred (· ∈ K)
      rw [ldpLogAvg_eq_of_decidable] at hall_n
      change _ < ((1 / (N : ℝ) : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal ((1 / (N.factorial : ℝ)) *
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin N) ↦ permHeightFun σ ∈ K),
          mallowsWeight (mallowsParam r N) σ)) at hall_n
      rw [hfilt_K, hemp, Finset.sum_empty, mul_zero, ENNReal.ofReal_zero, ENNReal.log_zero,
        EReal.coe_mul_bot_of_pos (one_div_pos.mpr hN_pos)] at hall_n
      exact not_lt_bot hall_n
    have hcompl : ({σ : Equiv.Perm (Fin N) | ε ≤ dist (permHeightFun σ) h_max})ᶜ =
        {σ : Equiv.Perm (Fin N) | dist (permHeightFun σ) h_max < ε} := by
      ext σ; simp [not_le]
    dsimp only
    rw [← mallowsProb_compl hne_K (mallowsParam_pos r N), hcompl]
  simpa using (tendsto_const_nhds.sub hbad_prob_tend).congr' hcongr

/-- **Corollary 3.9 (`Corollary_limit_shape`, `6v_perm4.tex:457-461`, degenerate six-vertex
formulation)**: when `IsConvexArray I` holds and `a_n, b_n > 0` satisfy
`b_n^2 / a_n^2 = exp(-r / (M * (n + 1)))`, if `h_max` is the unique maximizer of `permutonEnergy r`
on `restrictedHeightSet x y I`, then the degenerate six-vertex probability of
`dist (permHeightFun (e cfg).1) h_max < ε` converges to `1` as `n → ∞`. -/
theorem corollary_limit_shape_sixVertex {k l : ℕ} (x : RationalUnitGrid k) (y : RationalUnitGrid l)
    (I : Matrix (Fin k) (Fin l) Bool) (hI : IsConvexArray I)
    (hnd : IsNonDegenerate x.toUnitGrid.toRealGrid y.toUnitGrid.toRealGrid I)
    (M : ℕ) (hM : 0 < M)
    (hx_div : ∀ u, ∃ m : ℕ, (M : ℚ) * x.pts u = m)
    (hy_div : ∀ v, ∃ m : ℕ, (M : ℚ) * y.pts v = m)
    (r : ℝ) (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (hqr : ∀ n, (b n) ^ 2 / (a n) ^ 2 = mallowsParam r (M * (n + 1)))
    (h_max : HeightFun)
    (hh_max_mem : h_max ∈ restrictedHeightSet x.toUnitGrid y.toUnitGrid I)
    (hh_max_uniq : ∀ h ∈ restrictedHeightSet x.toUnitGrid y.toUnitGrid I,
      h ≠ h_max → permutonEnergy r h < permutonEnergy r h_max)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      let hMn : 0 < M * (n + 1) := Nat.mul_pos hM (Nat.succ_pos n)
      let _ : NeZero (M * (n + 1)) := ⟨hMn.ne'⟩
      let Xn := x.toDiscreteGrid M (n + 1) hMn hx_div
      let Yn := y.toDiscreteGrid M (n + 1) hMn hy_div
      degenerateSixVertexProb Xn Yn I (a n) (b n)
        {cfg | dist (permHeightFun (degenerateSixVertexEquivRestrictedPerm Xn Yn I hI cfg).1)
          h_max < ε}) atTop (𝓝 1) := by
  have hmallows := corollary_limit_shape_mallows x y I hnd M hM hx_div hy_div r h_max
    hh_max_mem hh_max_uniq hε
  have hev_pos := hmallows.eventually (Ioi_mem_nhds zero_lt_one)
  refine hmallows.congr' ?_
  filter_upwards [hev_pos] with n hn_pos
  let hMn : 0 < M * (n + 1) := Nat.mul_pos hM (Nat.succ_pos n)
  let _ : NeZero (M * (n + 1)) := ⟨hMn.ne'⟩
  let Xn := x.toDiscreteGrid M (n + 1) hMn hx_div
  let Yn := y.toDiscreteGrid M (n + 1) hMn hy_div
  have hne : (restrictedPermFinset Xn Yn I).Nonempty := by
    by_contra hemp
    simp only [Finset.not_nonempty_iff_eq_empty] at hemp
    change 0 < mallowsProb Xn Yn I (mallowsParam r (M * (n + 1))) _ at hn_pos
    rw [mallowsProb_def, hemp, Finset.sum_empty, zero_div] at hn_pos
    exact lt_irrefl 0 hn_pos
  have hcorr := (theorem_correspondence Xn Yn I hI hne (ha n) (hb n)
    {σ | dist (permHeightFun σ) h_max < ε}).2
  rw [hqr n] at hcorr
  exact hcorr.symm

end Papers.arxiv_2408_14446
end
