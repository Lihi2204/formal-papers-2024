module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaolei Cui, Yuebao Wang, "A Breiman's
   theorem for conditional dependent random vector and its applications to risk theory",
   arXiv:2404.17404, https://arxiv.org/abs/2404.17404. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17404.RiskModelConv

import Mathlib.Probability.Independence.InfinitePi

/-!
# Finite-Time Ruin Asymptotics in Discrete-Time Risk Theory (Theorems 3.1 and 3.A)

This module formalizes Theorems 3.1 and 3.A of Zhaolei Cui and Yuebao Wang (`arXiv:2404.17404`),
establishing the asymptotic behavior of the finite-time ruin probability `ψ_n(x)` (Equation 3.2)
for every fixed integer horizon `n ≥ 1`, together with an explicit counterexample refuting the
unamended moment hypothesis of Theorem 3.1 for all horizons `n ≥ 2`.

## Main declarations

- `posPart_mul_tail_eq`, `backwardDiscountedSum_tail_asymp_of_prod_asymp`,
  `finiteTimeRuin_of_prod_asymp`: general backward-recursion and finite-time ruin asymptotics from
  single-period product tail equivalence `P(X_0 Y_0 > x) ~ B (1 - F(x))`.
- `backwardDiscountedSum_tail_asymp`: induction on `n ≥ 1` for the tail of the backward recursive
  sum `T_n` under conditional dependence.
- `thm3_1_finiteTimeRuin_cd_one`: Theorem 3.1 for horizon `n = 1` under raw Theorem 2.1 hypotheses.
- `thm3_1_finiteTimeRuin_cd`: repaired Theorem 3.1 for every fixed horizon `n ≥ 1`.
- `thm3_A_finiteTimeRuin_sarmanov`: Theorem 3.A (Yang–Wang 2013, Theorem 4.1) for i.i.d.
  bivariate Sarmanov risks under exact Theorem 1.C hypotheses (without continuity or positive lower
  bound assumptions on `φ₂` / `s`).
- `thm3_1_unamended_counterexample`: i.i.d. proper bivariate Sarmanov counterexample satisfying all
  hypotheses of Theorem 2.1 Case (i) yet having `ψ_n(x) / (1 - F(x)) → +∞` for every `n ≥ 2`.

## Source correspondence

- `main.tex` (`arXiv:2404.17404`), lines 805–815 (Theorem 3.A)
  and lines 832–967 (Theorem 3.1).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal Asymptotics Interval

namespace Papers.arxiv_2404_17404

/-! ### 1. Backward Recursive Tail Asymptotics and Theorems 3.1 & 3.A -/

section FiniteTimeRuin

/-- When `0 < Y` a.s. and `0 ≤ x`, replacing `X` by `max X 0` leaves the upper tail of `X * Y`
unchanged. -/
lemma posPart_mul_tail_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) {x : ℝ} (hx : 0 ≤ x) :
    1 - cdf (P.map (fun ω ↦ max (X ω) 0 * Y ω)) x =
      1 - cdf (P.map (fun ω ↦ X ω * Y ω)) x := by
  have hXpY : Measurable (fun ω ↦ max (X ω) 0 * Y ω) := (hX.max measurable_const).mul hY
  have hXY : Measurable (fun ω ↦ X ω * Y ω) := hX.mul hY
  have _ : IsProbabilityMeasure (P.map (fun ω ↦ max (X ω) 0 * Y ω)) :=
    (Measure.isProbabilityMeasure_map_iff hXpY.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map (fun ω ↦ X ω * Y ω)) :=
    (Measure.isProbabilityMeasure_map_iff hXY.aemeasurable).mpr inferInstance
  rw [← Measure.measureReal_Ioi_eq_one_sub_cdf, ← Measure.measureReal_Ioi_eq_one_sub_cdf,
    map_measureReal_apply hXpY measurableSet_Ioi, map_measureReal_apply hXY measurableSet_Ioi]
  refine measureReal_congr (hYpos.mono fun ω hy ↦ ?_)
  simp only [Set.mem_preimage, Set.mem_Ioi]
  refine ⟨fun h ↦ ?_,
    fun h ↦ lt_of_lt_of_le h (mul_le_mul_of_nonneg_right (le_max_left _ _) hy.le)⟩
  rcases le_or_gt (X ω) 0 with hX0 | hX0
  · rw [max_eq_right hX0, zero_mul] at h; linarith
  · rwa [max_eq_left hX0.le] at h

/-- General backward-recursion tail asymptotic for `T_n` (`n ≥ 1`) from single-period product tail
equivalence `1 - cdf (P.map (X_0 * Y_0)) ~ B * (1 - cdf (P.map X_0))` (`B > 0`), without assuming
`IsCondDepWith`. -/
theorem backwardDiscountedSum_tail_asymp_of_prod_asymp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ} {α B : ℝ}
    (hX : ∀ k, Measurable (X k)) (hY : ∀ k, Measurable (Y k))
    (h_ind : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    (h_ident : ∀ k, P.map (fun ω ↦ (X k ω, Y k ω)) = P.map (fun ω ↦ (X 0 ω, Y 0 ω)))
    (hYpos : ∀ᵐ ω ∂P, 0 < Y 0 ω) (hα : 0 ≤ α) (hB : 0 < B)
    (hF : Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P.map (X 0)) x) (-α))
    (hLighter : HasLighterTail (cdf (P.map (Y 0))) (cdf (P.map (X 0))))
    (hXY_asymp : (fun x ↦ 1 - cdf (P.map (fun ω ↦ X 0 ω * Y 0 ω)) x) ~[atTop]
      (fun x ↦ B * (1 - cdf (P.map (X 0)) x)))
    (hcond : (∃ ε > 0, Integrable (fun ω ↦ (Y 0 ω) ^ (α + ε)) P) ∨
      (Integrable (fun ω ↦ (Y 0 ω) ^ α) P ∧
        ∃ (g L : ℝ → ℝ), Asymptotics.IsSlowlyVarying L ∧ (∀ x > 0, 0 < L x) ∧
          ((fun x ↦ 1 - cdf (P.map (X 0)) x) ~[atTop] (fun x ↦ x ^ (-α) * L x)) ∧
          CutoffFor g (cdf (P.map (Y 0))) (cdf (P.map (X 0))) ∧
          ∃ C : ℝ, ∀ᶠ x in atTop, ∀ y ∈ Set.Icc 1 (x * g x), L (x / y) / L x ≤ C)) :
    ∀ n : ℕ, 1 ≤ n →
      (fun x ↦ 1 - cdf (P.map (backwardDiscountedSum X Y n)) x) ~[atTop]
        (fun x ↦ B * geomFactorSum (∫ ω, (Y 0 ω) ^ α ∂P) n * (1 - cdf (P.map (X 0)) x)) := by
  have _ : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map (Y 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hY 0).aemeasurable).mpr inferInstance
  have hY_alpha : Integrable (fun ω ↦ (Y 0 ω) ^ α) P :=
    hcond.elim (fun ⟨ε, hε, hi⟩ ↦
      rpow_integrable_of_le_aemeasurable (hY 0).aemeasurable hYpos hα (by linarith) hi) And.left
  have hEY_pos : 0 < ∫ ω, (Y 0 ω) ^ α ∂P := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (hYpos.mono fun ω hy0 ↦ Real.rpow_nonneg hy0.le α) hY_alpha]
    have huniv : Function.support (fun ω ↦ (Y 0 ω) ^ α) =ᵐ[P] Set.univ := by
      filter_upwards [hYpos] with ω hy0
      simp [(Real.rpow_pos_of_pos hy0 α).ne']
    rw [measure_congr huniv, measure_univ (μ := P)]
    exact zero_lt_one
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
      have hT1 : backwardDiscountedSum X Y 1 = fun ω ↦ X 0 ω * Y 0 ω := by
        ext ω; simp [backwardDiscountedSum_succ, backwardDiscountedSum_zero]
      rw [hT1]
      refine hXY_asymp.trans (EventuallyEq.isEquivalent (Eventually.of_forall fun x ↦ ?_))
      simp [geomFactorSum_eq_sum]
  | succ m hm ih =>
      obtain ⟨hmapX, hmapY, hYpos_m, _, hrpow_m, _, heq_rpow⟩ :=
        ident_pair_transfer (s := fun _ ↦ 1) (α := α) (hX 0) (hY 0) (hX m) (hY m) (h_ident m)
      have hmapXY : P.map (fun ω ↦ X m ω * Y m ω) = P.map (fun ω ↦ X 0 ω * Y 0 ω) := by
        let φ : ℝ × ℝ → ℝ := fun p ↦ p.1 * p.2
        have hφ : Measurable φ := measurable_fst.mul measurable_snd
        have hm_eq : (fun ω ↦ X m ω * Y m ω) = φ ∘ (fun ω ↦ (X m ω, Y m ω)) := rfl
        have h0_eq : (fun ω ↦ X 0 ω * Y 0 ω) = φ ∘ (fun ω ↦ (X 0 ω, Y 0 ω)) := rfl
        rw [hm_eq, h0_eq, ← Measure.map_map hφ ((hX m).prodMk (hY m)),
          ← Measure.map_map hφ ((hX 0).prodMk (hY 0)), h_ident m]
      have hgeom_pos : 0 < geomFactorSum (∫ ω, (Y 0 ω) ^ α ∂P) m := by
        rw [geomFactorSum_eq_sum]
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        rw [Finset.sum_range_succ']
        have hsum_nn : 0 ≤ ∑ i ∈ Finset.range k, (∫ ω, (Y 0 ω) ^ α ∂P) ^ (i + 1) :=
          Finset.sum_nonneg fun i _ ↦ pow_nonneg hEY_pos.le _
        linarith [show (0 : ℝ) < (∫ ω, (Y 0 ω) ^ α ∂P) ^ 0 by simp]
      let A : ℝ := B * geomFactorSum (∫ ω, (Y 0 ω) ^ α ∂P) m
      have hA_pos : 0 < A := mul_pos hB hgeom_pos
      have hF_m : Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P.map (X m)) x) (-α) := by
        rw [hmapX]; exact hF
      have hLighter_m : HasLighterTail (cdf (P.map (Y m))) (cdf (P.map (X m))) := by
        rw [hmapX, hmapY]; exact hLighter
      have hXY_asymp_m : (fun x ↦ 1 - cdf (P.map (fun ω ↦ X m ω * Y m ω)) x) ~[atTop]
          (fun x ↦ B * (1 - cdf (P.map (X m)) x)) := by
        rw [hmapXY, hmapX]; exact hXY_asymp
      have hW_asymp_m : (fun x ↦ 1 - cdf (P.map (backwardDiscountedSum X Y m)) x) ~[atTop]
          (fun x ↦ A * (1 - cdf (P.map (X m)) x)) := by
        rw [hmapX]; exact ih
      have hcond_m : (∃ ε > 0, Integrable (fun ω ↦ (Y m ω) ^ (α + ε)) P) ∨
          (Integrable (fun ω ↦ (Y m ω) ^ α) P ∧
            ∃ (g L : ℝ → ℝ), Asymptotics.IsSlowlyVarying L ∧ (∀ x > 0, 0 < L x) ∧
              ((fun x ↦ 1 - cdf (P.map (X m)) x) ~[atTop] (fun x ↦ x ^ (-α) * L x)) ∧
              CutoffFor g (cdf (P.map (Y m))) (cdf (P.map (X m))) ∧
              ∃ C : ℝ, ∀ᶠ x in atTop, ∀ y ∈ Set.Icc 1 (x * g x), L (x / y) / L x ≤ C) :=
        hcond.elim
          (fun ⟨ε, hε, hi⟩ ↦ Or.inl ⟨ε, hε, hrpow_m (α + ε) hi⟩)
          (fun ⟨hYa, g, L, hL_sv, hL_pos, hFL, hcut, C, h107⟩ ↦
            Or.inr ⟨hrpow_m α hYa, g, L, hL_sv, hL_pos, by rw [hmapX]; exact hFL,
              by rw [hmapX, hmapY]; exact hcut, C, h107⟩)
      have hstep := conv_prod_tail_step_of_prod_asymp
        (measurable_backwardDiscountedSum hX hY m) (hX m) (hY m)
        (indepFun_backwardDiscountedSum hX hY h_ind m)
        (hYpos_m hYpos) hα hA_pos hB hF_m hLighter_m
        hXY_asymp_m hW_asymp_m hcond_m
      have hTm1 : backwardDiscountedSum X Y (m + 1) =
          fun ω ↦ (backwardDiscountedSum X Y m ω + X m ω) * Y m ω :=
        funext fun ω ↦ backwardDiscountedSum_succ X Y m ω
      rw [hTm1]
      refine hstep.trans (EventuallyEq.isEquivalent (Eventually.of_forall fun x ↦ ?_))
      dsimp only
      rw [hmapX, heq_rpow]
      congr 1
      dsimp [A]
      rw [geomFactorSum_eq_sum, geomFactorSum_eq_sum, Finset.sum_range_succ',
        mul_assoc, Finset.sum_mul, mul_add, Finset.mul_sum, pow_zero, mul_one, add_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ]

/-- General finite-time ruin probability asymptotic from single-period product tail equivalence
`1 - cdf (P.map (X_0 * Y_0)) ~ B * (1 - cdf (P.map X_0))` (`B > 0`), without assuming
`IsCondDepWith`. -/
theorem finiteTimeRuin_of_prod_asymp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ} {α B : ℝ}
    (hX : ∀ k, Measurable (X k)) (hY : ∀ k, Measurable (Y k))
    (h_ind : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    (h_ident : ∀ k, P.map (fun ω ↦ (X k ω, Y k ω)) = P.map (fun ω ↦ (X 0 ω, Y 0 ω)))
    (hYpos : ∀ᵐ ω ∂P, 0 < Y 0 ω) (hα : 0 ≤ α) (hB : 0 < B)
    (hF : Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P.map (X 0)) x) (-α))
    (hLighter : HasLighterTail (cdf (P.map (Y 0))) (cdf (P.map (X 0))))
    (hXY_asymp : (fun x ↦ 1 - cdf (P.map (fun ω ↦ X 0 ω * Y 0 ω)) x) ~[atTop]
      (fun x ↦ B * (1 - cdf (P.map (X 0)) x)))
    (hcond : (∃ ε > 0, Integrable (fun ω ↦ (Y 0 ω) ^ (α + ε)) P) ∨
      (Integrable (fun ω ↦ (Y 0 ω) ^ α) P ∧
        ∃ (g L : ℝ → ℝ), Asymptotics.IsSlowlyVarying L ∧ (∀ x > 0, 0 < L x) ∧
          ((fun x ↦ 1 - cdf (P.map (X 0)) x) ~[atTop] (fun x ↦ x ^ (-α) * L x)) ∧
          CutoffFor g (cdf (P.map (Y 0))) (cdf (P.map (X 0))) ∧
          ∃ C : ℝ, ∀ᶠ x in atTop, ∀ y ∈ Set.Icc 1 (x * g x), L (x / y) / L x ≤ C)) :
    ∀ n : ℕ, 1 ≤ n →
      (fun x ↦ finiteTimeRuinProb P X Y n x) ~[atTop]
        (fun x ↦ B * geomFactorSum (∫ ω, (Y 0 ω) ^ α ∂P) n * (1 - cdf (P.map (X 0)) x)) := by
  have _ : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map (Y 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hY 0).aemeasurable).mpr inferInstance
  have hinfF := hasInfiniteRightEndpoint_of_isRegularlyVarying_one_sub hF
  have hYpos_all : ∀ᵐ ω ∂P, ∀ k, 0 < Y k ω := by
    rw [ae_all_iff]
    intro k
    exact (ident_pair_transfer (s := fun _ ↦ 1) (α := α) (hX 0) (hY 0) (hX k) (hY k)
      (h_ident k)).2.2.1 hYpos
  let Xp : ℕ → Ω → ℝ := fun k ω ↦ max (X k ω) 0
  have hXp : ∀ k, Measurable (Xp k) := fun k ↦ (hX k).max measurable_const
  have h_ind_p : iIndepFun (fun k ω ↦ (Xp k ω, Y k ω)) P :=
    h_ind.comp (fun _ p ↦ (max p.1 0, p.2))
      (fun _ ↦ (measurable_fst.max measurable_const).prodMk measurable_snd)
  have h_ident_p : ∀ k, P.map (fun ω ↦ (Xp k ω, Y k ω)) = P.map (fun ω ↦ (Xp 0 ω, Y 0 ω)) := by
    intro k
    let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (max p.1 0, p.2)
    have hφ : Measurable φ := (measurable_fst.max measurable_const).prodMk measurable_snd
    have hk : (fun ω ↦ (Xp k ω, Y k ω)) = φ ∘ (fun ω ↦ (X k ω, Y k ω)) := rfl
    have h0 : (fun ω ↦ (Xp 0 ω, Y 0 ω)) = φ ∘ (fun ω ↦ (X 0 ω, Y 0 ω)) := rfl
    rw [hk, h0, ← Measure.map_map hφ ((hX k).prodMk (hY k)),
      ← Measure.map_map hφ ((hX 0).prodMk (hY 0)), h_ident k]
  have hFp : Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P.map (Xp 0)) x) (-α) :=
    hF.of_isEquivalent (EventuallyEq.isEquivalent ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦
      posPart_tail_eq (hX 0) hx))
  have hLighter_p : HasLighterTail (cdf (P.map (Y 0))) (cdf (P.map (Xp 0))) :=
    hasLighterTail_iff.mpr
      ⟨(eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ by
        rw [posPart_tail_eq (hX 0) hx]; exact hinfF.one_sub_pos x,
      (hasLighterTail_iff.mp hLighter).2.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ by
        dsimp only; rw [posPart_tail_eq (hX 0) hx])⟩
  have hXpY_asymp : (fun x ↦ 1 - cdf (P.map (fun ω ↦ Xp 0 ω * Y 0 ω)) x) ~[atTop]
      (fun x ↦ B * (1 - cdf (P.map (Xp 0)) x)) :=
    (EventuallyEq.isEquivalent ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦
      posPart_mul_tail_eq (hX 0) (hY 0) hYpos hx)).trans
      (hXY_asymp.trans (EventuallyEq.isEquivalent ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ by
        dsimp only; rw [posPart_tail_eq (hX 0) hx])))
  have hcond_p : (∃ ε > 0, Integrable (fun ω ↦ (Y 0 ω) ^ (α + ε)) P) ∨
      (Integrable (fun ω ↦ (Y 0 ω) ^ α) P ∧
        ∃ (g L : ℝ → ℝ), Asymptotics.IsSlowlyVarying L ∧ (∀ x > 0, 0 < L x) ∧
          ((fun x ↦ 1 - cdf (P.map (Xp 0)) x) ~[atTop] (fun x ↦ x ^ (-α) * L x)) ∧
          CutoffFor g (cdf (P.map (Y 0))) (cdf (P.map (Xp 0))) ∧
          ∃ C : ℝ, ∀ᶠ x in atTop, ∀ y ∈ Set.Icc 1 (x * g x), L (x / y) / L x ≤ C) :=
    hcond.elim Or.inl fun ⟨hYa, g, L, hL_sv, hL_pos, hFL, hcut, C, h107⟩ ↦ by
      refine Or.inr ⟨hYa, g, L, hL_sv, hL_pos, ?_, ?_, C, h107⟩
      · exact (EventuallyEq.isEquivalent ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦
          posPart_tail_eq (hX 0) hx)).trans hFL
      · refine ⟨hcut.1, hcut.2.1, hcut.2.2.1, hcut.2.2.2.1, hcut.2.2.2.2.1, ?_⟩
        exact hcut.2.2.2.2.2.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ by
          dsimp only; rw [posPart_tail_eq (hX 0) hx])
  intro n hn
  have hTn := backwardDiscountedSum_tail_asymp_of_prod_asymp hX hY h_ind h_ident hYpos hα hB
    hF hLighter hXY_asymp hcond n hn
  have hTnp := backwardDiscountedSum_tail_asymp_of_prod_asymp hXp hY h_ind_p h_ident_p hYpos hα
    hB hFp hLighter_p hXpY_asymp hcond_p n hn
  have hTnp_X : (fun x ↦ 1 - cdf (P.map (backwardDiscountedSum Xp Y n)) x) ~[atTop]
      (fun x ↦ B * geomFactorSum (∫ ω, (Y 0 ω) ^ α ∂P) n * (1 - cdf (P.map (X 0)) x)) :=
    hTnp.trans (EventuallyEq.isEquivalent ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ by
      dsimp only; rw [posPart_tail_eq (hX 0) hx]))
  have _ : IsProbabilityMeasure (P.map (discountedLossSum X Y n)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_discountedLossSum hX hY n).aemeasurable).mpr
      inferInstance
  have _ : IsProbabilityMeasure (P.map (discountedLossSum Xp Y n)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_discountedLossSum hXp hY n).aemeasurable).mpr
      inferInstance
  have hSn_eq : ∀ x : ℝ, P.real {ω | x < discountedLossSum X Y n ω} =
      1 - cdf (P.map (backwardDiscountedSum X Y n)) x := fun x ↦ by
    rw [← Measure.measureReal_Ioi_eq_one_sub_cdf,
      ← discountedLossSum_distrib_eq_backwardDiscountedSum hX hY h_ind h_ident n,
      map_measureReal_apply (measurable_discountedLossSum hX hY n) measurableSet_Ioi]; rfl
  have hSnp_eq : ∀ x : ℝ, P.real {ω | x < discountedLossSum Xp Y n ω} =
      1 - cdf (P.map (backwardDiscountedSum Xp Y n)) x := fun x ↦ by
    rw [← Measure.measureReal_Ioi_eq_one_sub_cdf,
      ← discountedLossSum_distrib_eq_backwardDiscountedSum hXp hY h_ind_p h_ident_p n,
      map_measureReal_apply (measurable_discountedLossSum hXp hY n) measurableSet_Ioi]; rfl
  let c_n : ℝ := B * geomFactorSum (∫ ω, (Y 0 ω) ^ α ∂P) n
  have hc_pos : 0 < c_n := by
    have hEY_nn : 0 ≤ ∫ ω, (Y 0 ω) ^ α ∂P :=
      integral_nonneg_of_ae (hYpos.mono fun ω hy0 ↦ Real.rpow_nonneg hy0.le α)
    have hg_pos : 0 < geomFactorSum (∫ ω, (Y 0 ω) ^ α ∂P) n := by
      rw [geomFactorSum_eq_sum]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [Finset.sum_range_succ']
      linarith [Finset.sum_nonneg (s := Finset.range k)
        (fun i _ ↦ pow_nonneg hEY_nn (i + 1)), show (0 : ℝ) < (∫ ω, (Y 0 ω) ^ α ∂P) ^ 0 by simp]
    exact mul_pos hB hg_pos
  refine (Asymptotics.isEquivalent_iff_tendsto_one
    ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦
      (mul_pos hc_pos (hinfF.one_sub_pos x)).ne')).mpr ?_
  have h1 := (Asymptotics.isEquivalent_iff_tendsto_one
    ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦
      (mul_pos hc_pos (hinfF.one_sub_pos x)).ne')).mp hTn
  have h2 := (Asymptotics.isEquivalent_iff_tendsto_one
    ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦
      (mul_pos hc_pos (hinfF.one_sub_pos x)).ne')).mp hTnp_X
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2
    (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
  · dsimp only [Pi.div_apply]
    rw [← hSn_eq x]
    exact div_le_div_of_nonneg_right (finiteTimeRuinProb_sandwiched hX hY hYpos_all hn x).1
      (mul_pos hc_pos (hinfF.one_sub_pos x)).le
  · dsimp only [Pi.div_apply]
    rw [← hSnp_eq x]
    exact div_le_div_of_nonneg_right (finiteTimeRuinProb_sandwiched hX hY hYpos_all hn x).2
      (mul_pos hc_pos (hinfF.one_sub_pos x)).le

/-- Asymptotic tail of the backward recursive discounted loss sum `T_n` (`n ≥ 1`) under i.i.d.
conditionally dependent `(X_k, Y_k)`. -/
theorem backwardDiscountedSum_tail_asymp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ} {s : ℝ → ℝ} {α : ℝ}
    (hX : ∀ k, Measurable (X k)) (hY : ∀ k, Measurable (Y k))
    (h_ind : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    (h_ident : ∀ k, P.map (fun ω ↦ (X k ω, Y k ω)) = P.map (fun ω ↦ (X 0 ω, Y 0 ω)))
    (hYpos : ∀ᵐ ω ∂P, 0 < Y 0 ω) (hα : 0 ≤ α)
    (hCD : IsCondDepWith P (X 0) (Y 0) s)
    (hF : Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P.map (X 0)) x) (-α))
    (hLighter : HasLighterTail (cdf (P.map (Y 0))) (cdf (P.map (X 0))))
    (hcond : (∃ ε > 0, Integrable (fun ω ↦ (Y 0 ω) ^ (α + ε)) P) ∨
      (Integrable (fun ω ↦ (Y 0 ω) ^ α) P ∧
        ∃ (g L : ℝ → ℝ), Asymptotics.IsSlowlyVarying L ∧ (∀ x > 0, 0 < L x) ∧
          ((fun x ↦ 1 - cdf (P.map (X 0)) x) ~[atTop] (fun x ↦ x ^ (-α) * L x)) ∧
          CutoffFor g (cdf (P.map (Y 0))) (cdf (P.map (X 0))) ∧
          ∃ C : ℝ, ∀ᶠ x in atTop, ∀ y ∈ Set.Icc 1 (x * g x), L (x / y) / L x ≤ C)) :
    ∀ n : ℕ, 1 ≤ n →
      (fun x ↦ 1 - cdf (P.map (backwardDiscountedSum X Y n)) x) ~[atTop]
        (fun x ↦ (∫ ω, (Y 0 ω) ^ α * s (Y 0 ω) ∂P) *
          geomFactorSum (∫ ω, (Y 0 ω) ^ α ∂P) n * (1 - cdf (P.map (X 0)) x)) := by
  obtain ⟨Cs, _, hCs⟩ := rem2_1_moment_bound_of_isCondDepWith (hY 0) hYpos hCD
  have hcond_0 : (∃ ε > 0, Integrable (fun ω ↦ (Y 0 ω) ^ (α + ε) * s (Y 0 ω)) P) ∨
      (Integrable (fun ω ↦ (Y 0 ω) ^ α * s (Y 0 ω)) P ∧
        ∃ (g L : ℝ → ℝ), Asymptotics.IsSlowlyVarying L ∧ (∀ x > 0, 0 < L x) ∧
          ((fun x ↦ 1 - cdf (P.map (X 0)) x) ~[atTop] (fun x ↦ x ^ (-α) * L x)) ∧
          CutoffFor g (cdf (P.map (Y 0))) (cdf (P.map (X 0))) ∧
          ∃ C : ℝ, ∀ᶠ x in atTop, ∀ y ∈ Set.Icc 1 (x * g x), L (x / y) / L x ≤ C) :=
    hcond.elim
      (fun ⟨ε, hε, hi⟩ ↦ Or.inl ⟨ε, hε, (hCs (α + ε) hi).1⟩)
      (fun ⟨hY_alpha, rest⟩ ↦ Or.inr ⟨(hCs α hY_alpha).1, rest⟩)
  obtain ⟨hEs_pos, _, hbase_0⟩ := thm2_1_breiman_cd (hX 0) (hY 0) hYpos hα hCD hF hLighter hcond_0
  exact backwardDiscountedSum_tail_asymp_of_prod_asymp hX hY h_ind h_ident hYpos hα hEs_pos
    hF hLighter hbase_0 hcond

/-- **Theorem 3.1 (horizon `n = 1` case)**: under the exact hypotheses of Theorem 2.1,
`ψ_1(x) ~ E[Y^α s(Y)] (1 - F(x))` without requiring `E[Y^α] < ∞`. -/
theorem thm3_1_finiteTimeRuin_cd_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ} {s : ℝ → ℝ} {α : ℝ}
    (hX : ∀ k, Measurable (X k)) (hY : ∀ k, Measurable (Y k))
    (hYpos : ∀ᵐ ω ∂P, 0 < Y 0 ω) (hα : 0 ≤ α)
    (hCD : IsCondDepWith P (X 0) (Y 0) s)
    (hF : Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P.map (X 0)) x) (-α))
    (hLighter : HasLighterTail (cdf (P.map (Y 0))) (cdf (P.map (X 0))))
    (hcond : (∃ ε > 0, Integrable (fun ω ↦ (Y 0 ω) ^ (α + ε) * s (Y 0 ω)) P) ∨
      (Integrable (fun ω ↦ (Y 0 ω) ^ α * s (Y 0 ω)) P ∧
        ∃ (g L : ℝ → ℝ), Asymptotics.IsSlowlyVarying L ∧ (∀ x > 0, 0 < L x) ∧
          ((fun x ↦ 1 - cdf (P.map (X 0)) x) ~[atTop] (fun x ↦ x ^ (-α) * L x)) ∧
          CutoffFor g (cdf (P.map (Y 0))) (cdf (P.map (X 0))) ∧
          ∃ C : ℝ, ∀ᶠ x in atTop, ∀ y ∈ Set.Icc 1 (x * g x), L (x / y) / L x ≤ C)) :
    (fun x ↦ finiteTimeRuinProb P X Y 1 x) ~[atTop]
      (fun x ↦ (∫ ω, (Y 0 ω) ^ α * s (Y 0 ω) ∂P) *
        geomFactorSum (∫ ω, (Y 0 ω) ^ α ∂P) 1 * (1 - cdf (P.map (X 0)) x)) := by
  have _ : IsProbabilityMeasure (P.map (fun ω ↦ X 0 ω * Y 0 ω)) :=
    (Measure.isProbabilityMeasure_map_iff ((hX 0).mul (hY 0)).aemeasurable).mpr inferInstance
  obtain ⟨_, _, h21⟩ := thm2_1_breiman_cd (hX 0) (hY 0) hYpos hα hCD hF hLighter hcond
  have hlhs : (fun x ↦ finiteTimeRuinProb P X Y 1 x) =
      (fun x ↦ 1 - cdf (P.map (fun ω ↦ X 0 ω * Y 0 ω)) x) := by
    ext x
    rw [finiteTimeRuinProb_def]
    have hIcc1 : Finset.Icc 1 1 = {1} := rfl
    have hS1 : discountedLossSum X Y 1 = fun ω ↦ X 0 ω * Y 0 ω := by
      ext ω; simp [discountedLossSum_succ, discountedLossSum_zero]
    simp only [hIcc1, Finset.mem_singleton, exists_eq_left, hS1]
    rw [← Measure.measureReal_Ioi_eq_one_sub_cdf]
    exact (map_measureReal_apply ((hX 0).mul (hY 0)) measurableSet_Ioi).symm
  rw [hlhs]
  refine h21.trans (EventuallyEq.isEquivalent (Eventually.of_forall fun x ↦ ?_))
  simp [geomFactorSum_eq_sum]

/-- **Repaired Theorem 3.1**: in the discrete-time risk model with i.i.d. conditionally dependent
`(X_k, Y_k)` (`k ≥ 0`), under unweighted moment integrability `E[Y^{α + ε}] < ∞` (Case i) or
`E[Y^α] < ∞` with (1.7) (Case ii), for every fixed integer horizon `n ≥ 1`,
`ψ_n(x) ~ E[Y^α s(Y)] ((1 - (E Y^α)^n) / (1 - E Y^α)) (1 - F(x))`. -/
theorem thm3_1_finiteTimeRuin_cd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ} {s : ℝ → ℝ} {α : ℝ}
    (hX : ∀ k, Measurable (X k)) (hY : ∀ k, Measurable (Y k))
    (h_ind : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    (h_ident : ∀ k, P.map (fun ω ↦ (X k ω, Y k ω)) = P.map (fun ω ↦ (X 0 ω, Y 0 ω)))
    (hYpos : ∀ᵐ ω ∂P, 0 < Y 0 ω) (hα : 0 ≤ α)
    (hCD : IsCondDepWith P (X 0) (Y 0) s)
    (hF : Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P.map (X 0)) x) (-α))
    (hLighter : HasLighterTail (cdf (P.map (Y 0))) (cdf (P.map (X 0))))
    (hcond : (∃ ε > 0, Integrable (fun ω ↦ (Y 0 ω) ^ (α + ε)) P) ∨
      (Integrable (fun ω ↦ (Y 0 ω) ^ α) P ∧
        ∃ (g L : ℝ → ℝ), Asymptotics.IsSlowlyVarying L ∧ (∀ x > 0, 0 < L x) ∧
          ((fun x ↦ 1 - cdf (P.map (X 0)) x) ~[atTop] (fun x ↦ x ^ (-α) * L x)) ∧
          CutoffFor g (cdf (P.map (Y 0))) (cdf (P.map (X 0))) ∧
          ∃ C : ℝ, ∀ᶠ x in atTop, ∀ y ∈ Set.Icc 1 (x * g x), L (x / y) / L x ≤ C)) :
    ∀ n : ℕ, 1 ≤ n →
      (fun x ↦ finiteTimeRuinProb P X Y n x) ~[atTop]
        (fun x ↦ (∫ ω, (Y 0 ω) ^ α * s (Y 0 ω) ∂P) *
          geomFactorSum (∫ ω, (Y 0 ω) ^ α ∂P) n * (1 - cdf (P.map (X 0)) x)) := by
  obtain ⟨Cs, _, hCs⟩ := rem2_1_moment_bound_of_isCondDepWith (hY 0) hYpos hCD
  have hcond_0 : (∃ ε > 0, Integrable (fun ω ↦ (Y 0 ω) ^ (α + ε) * s (Y 0 ω)) P) ∨
      (Integrable (fun ω ↦ (Y 0 ω) ^ α * s (Y 0 ω)) P ∧
        ∃ (g L : ℝ → ℝ), Asymptotics.IsSlowlyVarying L ∧ (∀ x > 0, 0 < L x) ∧
          ((fun x ↦ 1 - cdf (P.map (X 0)) x) ~[atTop] (fun x ↦ x ^ (-α) * L x)) ∧
          CutoffFor g (cdf (P.map (Y 0))) (cdf (P.map (X 0))) ∧
          ∃ C : ℝ, ∀ᶠ x in atTop, ∀ y ∈ Set.Icc 1 (x * g x), L (x / y) / L x ≤ C) :=
    hcond.elim
      (fun ⟨ε, hε, hi⟩ ↦ Or.inl ⟨ε, hε, (hCs (α + ε) hi).1⟩)
      (fun ⟨hY_alpha, rest⟩ ↦ Or.inr ⟨(hCs α hY_alpha).1, rest⟩)
  obtain ⟨hEs_pos, _, hbase_0⟩ := thm2_1_breiman_cd (hX 0) (hY 0) hYpos hα hCD hF hLighter hcond_0
  exact finiteTimeRuin_of_prod_asymp hX hY h_ind h_ident hYpos hα hEs_pos hF hLighter
    hbase_0 hcond

/-- **Theorem 3.A (Yang–Wang 2013, Theorem 4.1)**: finite-time ruin probability asymptotics in the
discrete-time risk model for i.i.d. bivariate Sarmanov vectors `(X_k, Y_k)` under the exact
hypotheses of Theorem 1.C (`main.tex`, lines 805–815; no continuity or uniform positive lower bound
on `φ₂` / `s` is required). -/
theorem thm3_A_finiteTimeRuin_sarmanov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ} {θ α d₁ : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    (hX : ∀ k, Measurable (X k)) (hY : ∀ k, Measurable (Y k))
    (h_ind : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    (h_ident : ∀ k, P.map (fun ω ↦ (X k ω, Y k ω)) = P.map (fun ω ↦ (X 0 ω, Y 0 ω)))
    (hS : IsBivariateSarmanov P (X 0) (Y 0) θ φ₁ φ₂)
    (hYpos : ∀ᵐ ω ∂P, 0 < Y 0 ω) (hα : 0 ≤ α)
    (hF : Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P.map (X 0)) x) (-α))
    (hφ₁ : Tendsto φ₁ atTop (𝓝 d₁))
    (hcond : (∃ ε > 0, Integrable (fun ω ↦ (Y 0 ω) ^ (α + ε)) P) ∨
      (Integrable (fun ω ↦ (Y 0 ω) ^ α) P ∧
        HasLighterTail (cdf (P.map (Y 0))) (cdf (P.map (X 0))) ∧
        ∃ (g L : ℝ → ℝ), Asymptotics.IsSlowlyVarying L ∧ (∀ x > 0, 0 < L x) ∧
          ((fun x ↦ 1 - cdf (P.map (X 0)) x) ~[atTop] (fun x ↦ x ^ (-α) * L x)) ∧
          CutoffFor g (cdf (P.map (Y 0))) (cdf (P.map (X 0))) ∧
          ∃ C : ℝ, ∀ᶠ x in atTop, ∀ y ∈ Set.Icc 1 (x * g x), L (x / y) / L x ≤ C)) :
    ∀ n : ℕ, 1 ≤ n →
      (fun x ↦ finiteTimeRuinProb P X Y n x) ~[atTop]
        (fun x ↦ (∫ ω, (Y 0 ω) ^ α * (1 + θ * d₁ * φ₂ (Y 0 ω)) ∂P) *
          geomFactorSum (∫ ω, (Y 0 ω) ^ α ∂P) n * (1 - cdf (P.map (X 0)) x)) := by
  obtain ⟨hB_pos, hXY_asymp⟩ := thm1_C_sarmanov hS hYpos hα hF hφ₁ hcond
  have hint_comm : ∫ ω, (1 + θ * d₁ * φ₂ (Y 0 ω)) * (Y 0 ω) ^ α ∂P =
      ∫ ω, (Y 0 ω) ^ α * (1 + θ * d₁ * φ₂ (Y 0 ω)) ∂P :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm _ _)
  rw [hint_comm] at hB_pos hXY_asymp
  have hLighter : HasLighterTail (cdf (P.map (Y 0))) (cdf (P.map (X 0))) :=
    hcond.elim
      (fun ⟨ε, hε, hY_eps⟩ ↦
        hasLighterTail_of_rpow_integrable (hX 0).aemeasurable (hY 0).aemeasurable hYpos hα hε hF
          hY_eps)
      (fun ⟨_, hLgt, _⟩ ↦ hLgt)
  have hcond' : (∃ ε > 0, Integrable (fun ω ↦ (Y 0 ω) ^ (α + ε)) P) ∨
      (Integrable (fun ω ↦ (Y 0 ω) ^ α) P ∧
        ∃ (g L : ℝ → ℝ), Asymptotics.IsSlowlyVarying L ∧ (∀ x > 0, 0 < L x) ∧
          ((fun x ↦ 1 - cdf (P.map (X 0)) x) ~[atTop] (fun x ↦ x ^ (-α) * L x)) ∧
          CutoffFor g (cdf (P.map (Y 0))) (cdf (P.map (X 0))) ∧
          ∃ C : ℝ, ∀ᶠ x in atTop, ∀ y ∈ Set.Icc 1 (x * g x), L (x / y) / L x ≤ C) :=
    hcond.elim Or.inl fun ⟨hYa, _, rest⟩ ↦ Or.inr ⟨hYa, rest⟩
  exact finiteTimeRuin_of_prod_asymp hX hY h_ind h_ident hYpos hα hB_pos hF hLighter
    hXY_asymp hcond'

/-- **Counterexample to unamended Theorem 3.1 (`main.tex`, lines 832–845)**: there exist i.i.d.
random vectors `(X_k, Y_k)` (`k ≥ 0`) satisfying every hypothesis of Theorem 2.1 Case (i) with
`α = 1` (`IsCondDepWith P (X 0) (Y 0) s`, `1 - F ∈ R_{-1}`, `HasLighterTail G F`, and
`E[Y_0^{1 + 1/2} s(Y_0)] < ∞`) such that `¬ Integrable (Y 0) P` and for every horizon `n ≥ 2`,
`finiteTimeRuinProb P X Y n x / (1 - cdf (P.map (X 0)) x) → +∞` as `x → +∞` (so `ψ_n(x)` is not
asymptotic to `C * (1 - F(x))` for any constant `C : ℝ`). -/
theorem thm3_1_unamended_counterexample :
    ∃ (P : Measure (ℕ → ℝ × ℝ)) (X Y : ℕ → (ℕ → ℝ × ℝ) → ℝ) (s : ℝ → ℝ),
      IsProbabilityMeasure P ∧
      (∀ k, Measurable (X k)) ∧
      (∀ k, Measurable (Y k)) ∧
      iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P ∧
      (∀ k, P.map (fun ω ↦ (X k ω, Y k ω)) = P.map (fun ω ↦ (X 0 ω, Y 0 ω))) ∧
      (∀ᵐ ω ∂P, 0 < Y 0 ω) ∧
      IsCondDepWith P (X 0) (Y 0) s ∧
      Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P.map (X 0)) x) (-1) ∧
      HasLighterTail (cdf (P.map (Y 0))) (cdf (P.map (X 0))) ∧
      Integrable (fun ω ↦ (Y 0 ω) ^ (1 + (1 / 2 : ℝ)) * s (Y 0 ω)) P ∧
      ¬ Integrable (Y 0) P ∧
      (∀ n : ℕ, 2 ≤ n →
        Tendsto (fun x ↦ finiteTimeRuinProb P X Y n x / (1 - cdf (P.map (X 0)) x))
          atTop atTop) ∧
      (∀ n : ℕ, 2 ≤ n → ∀ C : ℝ,
        ¬ ((fun x ↦ finiteTimeRuinProb P X Y n x) ~[atTop]
          (fun x ↦ C * (1 - cdf (P.map (X 0)) x)))) := by
  obtain ⟨P₀, _, _, _, s, hP₀_prob, _, hfst_pareto, hP₀_ge1, _, _, _,
    hCD₀, _, hF_rv₀, hLighter₀, hint_32_₀, hnot_int₀, htrunc₀, hc₁_pos, hXY_asymp₀⟩ :=
    ex2_1_bivariate_sarmanov_witness_breiman_cd
  let P : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi (fun _ : ℕ ↦ P₀)
  let X : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun k ω ↦ (ω k).1
  let Y : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun k ω ↦ (ω k).2
  have hX_meas : ∀ k, Measurable (X k) := fun k ↦ measurable_fst.comp (measurable_pi_apply k)
  have hY_meas : ∀ k, Measurable (Y k) := fun k ↦ measurable_snd.comp (measurable_pi_apply k)
  have h_ind : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P :=
    ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ P₀) (X := fun _ p ↦ p)
      (fun _ ↦ measurable_id)
  have heval : ∀ k : ℕ, P.map (fun ω ↦ (X k ω, Y k ω)) = P₀ :=
    fun k ↦ Measure.infinitePi_map_eval (fun _ : ℕ ↦ P₀) k
  have h_ident : ∀ k, P.map (fun ω ↦ (X k ω, Y k ω)) = P.map (fun ω ↦ (X 0 ω, Y 0 ω)) :=
    fun k ↦ (heval k).trans (heval 0).symm
  have hmapX0 : P.map (X 0) = P₀.map Prod.fst := by
    change P.map (Prod.fst ∘ (fun ω ↦ (X 0 ω, Y 0 ω))) = P₀.map Prod.fst
    rw [← Measure.map_map measurable_fst ((hX_meas 0).prodMk (hY_meas 0)), heval 0]
  have hmapY0 : P.map (Y 0) = P₀.map Prod.snd := by
    change P.map (Prod.snd ∘ (fun ω ↦ (X 0 ω, Y 0 ω))) = P₀.map Prod.snd
    rw [← Measure.map_map measurable_snd ((hX_meas 0).prodMk (hY_meas 0)), heval 0]
  have hge1_k : ∀ k : ℕ, ∀ᵐ ω ∂P, (1 : ℝ) ≤ X k ω ∧ (1 : ℝ) ≤ Y k ω := fun k ↦ by
    have hset : MeasurableSet {p : ℝ × ℝ | (1 : ℝ) ≤ p.1 ∧ (1 : ℝ) ≤ p.2} :=
      (measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_const measurable_snd)
    exact (ae_map_iff ((hX_meas k).prodMk (hY_meas k)).aemeasurable hset).mp ((heval k) ▸ hP₀_ge1)
  have hYpos : ∀ᵐ ω ∂P, 0 < Y 0 ω :=
    (hge1_k 0).mono fun _ h ↦ zero_lt_one.trans_le h.2
  have hCD : IsCondDepWith P (X 0) (Y 0) s := by
    obtain ⟨hs_m, hs_pos, hinf0, hlim0, hunif0⟩ :=
      (isCondDepWith_iff P₀ Prod.fst Prod.snd s).mp hCD₀
    have hratio_eq : ∀ x y t : ℝ,
        condTailRatio P (X 0) (Y 0) x y t = condTailRatio P₀ Prod.fst Prod.snd x y t := by
      intro x y t
      rw [condTailRatio_def, condTailRatio_def]
      have hmeas_num : MeasurableSet {p : ℝ × ℝ | x < p.1 ∧ p.2 ∈ Set.Ico y (y + t)} :=
        (measurableSet_lt measurable_const measurable_fst).inter
          (measurableSet_Ico.preimage measurable_snd)
      have hn1 : {ω | x < X 0 ω ∧ Y 0 ω ∈ Set.Ico y (y + t)} =
          (fun ω ↦ (X 0 ω, Y 0 ω)) ⁻¹' {p : ℝ × ℝ | x < p.1 ∧ p.2 ∈ Set.Ico y (y + t)} := rfl
      have hd1 : {ω | Y 0 ω ∈ Set.Ico y (y + t)} = (Y 0) ⁻¹' Set.Ico y (y + t) := rfl
      have hd0 : {p : ℝ × ℝ | p.2 ∈ Set.Ico y (y + t)} = Prod.snd ⁻¹' Set.Ico y (y + t) := rfl
      rw [hn1, hd1, hd0, ← map_measureReal_apply ((hX_meas 0).prodMk (hY_meas 0)) hmeas_num,
        ← map_measureReal_apply (hY_meas 0) measurableSet_Ico,
        ← map_measureReal_apply measurable_snd measurableSet_Ico, heval 0, hmapY0]
    have hlim_eq : ∀ x y : ℝ,
        condTailLim P (X 0) (Y 0) x y = condTailLim P₀ Prod.fst Prod.snd x y := fun x y ↦ by
      rw [condTailLim_def, condTailLim_def]
      exact congr_arg (limUnder (𝓝[>] (0 : ℝ))) (funext fun t ↦ hratio_eq x y t)
    refine (isCondDepWith_iff P (X 0) (Y 0) s).mpr ⟨hs_m, hs_pos, hmapX0 ▸ hinf0,
      fun x y hy ↦ ?_, fun ε hε ↦ (hunif0 ε hε).mono fun x hx y hy ↦ ?_⟩
    · rw [hmapY0] at hy
      obtain ⟨L, hL⟩ := (hasCondTailLim_iff P₀ Prod.fst Prod.snd x y).mp (hlim0 x y hy)
      exact (hasCondTailLim_iff P (X 0) (Y 0) x y).mpr
        ⟨L, hL.congr fun t ↦ (hratio_eq x y t).symm⟩
    · rw [hmapY0] at hy
      rw [hlim_eq x y, hmapX0]
      exact hx y hy
  have hF_rv : Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P.map (X 0)) x) (-1) := by
    rw [hmapX0]; exact hF_rv₀
  have hLighter : HasLighterTail (cdf (P.map (Y 0))) (cdf (P.map (X 0))) := by
    rw [hmapX0, hmapY0]; exact hLighter₀
  have hs_meas : Measurable s := ((isCondDepWith_iff P₀ Prod.fst Prod.snd s).mp hCD₀).1
  have hint_32 : Integrable (fun ω ↦ (Y 0 ω) ^ (1 + (1 / 2 : ℝ)) * s (Y 0 ω)) P := by
    have hm : Measurable (fun p : ℝ × ℝ ↦ p.2 ^ (1 + (1 / 2 : ℝ)) * s p.2) :=
      (measurable_snd.pow_const _).mul (hs_meas.comp measurable_snd)
    exact (integrable_map_measure hm.aestronglyMeasurable
      ((hX_meas 0).prodMk (hY_meas 0)).aemeasurable).mp ((heval 0).symm ▸ hint_32_₀)
  have hnot_int : ¬ Integrable (Y 0) P := fun hi ↦ by
    have hi_map : Integrable (id : ℝ → ℝ) (P.map (Y 0)) :=
      (integrable_map_measure measurable_id.aestronglyMeasurable (hY_meas 0).aemeasurable).mpr hi
    rw [hmapY0] at hi_map
    exact hnot_int₀ ((integrable_map_measure measurable_id.aestronglyMeasurable
      measurable_snd.aemeasurable).mp hi_map)
  -- Divergence of `ψ_2(x) / (1 - F(x))`:
  have hsurv_X0 : ∀ {x : ℝ}, 1 ≤ x → 1 - cdf (P.map (X 0)) x = x⁻¹ := fun {x} hx ↦ by
    rw [hmapX0, hfst_pareto,
      TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one zero_lt_one x,
      ite_eq_right (not_lt.mpr hx), Real.rpow_one, one_div, sub_sub_cancel]
  let μW : Measure ℝ := P₀.map (fun p : ℝ × ℝ ↦ p.1 * p.2)
  let νY : Measure ℝ := P₀.map Prod.snd
  have _ : IsProbabilityMeasure μW :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_fst.mul measurable_snd).aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure νY :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  let c₁ : ℝ := ∫ p, p.2 ^ (1 : ℝ) * s p.2 ∂P₀
  have hW_lb : ∃ U₀ ≥ (1 : ℝ), ∀ {u : ℝ}, U₀ ≤ u → (c₁ / 2) * u⁻¹ ≤ μW.real (Set.Ioi u) := by
    have hinf0 : HasInfiniteRightEndpoint (cdf (P₀.map Prod.fst)) :=
      hasInfiniteRightEndpoint_of_isRegularlyVarying_one_sub hF_rv₀
    have hq := (Asymptotics.isEquivalent_iff_tendsto_one
      ((eventually_gt_atTop (0 : ℝ)).mono fun u _ ↦
        (mul_pos hc₁_pos (hinf0.one_sub_pos u)).ne')).mp hXY_asymp₀
    obtain ⟨U₁, hU₁⟩ := eventually_atTop.mp
      (hq.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
    refine ⟨max U₁ 1, le_max_right _ _, fun {u} hu ↦ ?_⟩
    have hu1 : 1 ≤ u := (le_max_right _ _).trans hu
    have hgt := hU₁ u ((le_max_left _ _).trans hu)
    dsimp only [Pi.div_apply] at hgt
    have hden_pos : 0 < c₁ * (1 - cdf (P₀.map Prod.fst) u) :=
      mul_pos hc₁_pos (hinf0.one_sub_pos u)
    have hmul := (lt_div_iff₀ hden_pos).mp hgt
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf]
    have hsurv_u : 1 - cdf (P₀.map Prod.fst) u = u⁻¹ := by
      rw [← hmapX0]; exact hsurv_X0 hu1
    rw [hsurv_u] at hmul
    linarith
  obtain ⟨U₀, hU₀_ge1, hU₀_lb⟩ := hW_lb
  have hmap_WY0 : P.map (fun ω ↦ (X 1 ω * Y 1 ω, Y 0 ω)) = μW.prod νY := by
    have h10 : P.map (fun ω : ℕ → ℝ × ℝ ↦ (ω 1, ω 0)) = P₀.prod P₀ :=
      Measure.infinitePi_map_eval_prod (by decide : (1 : ℕ) ≠ 0)
    let φ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ := Prod.map (fun p ↦ p.1 * p.2) Prod.snd
    have hφ : Measurable φ := (measurable_fst.mul measurable_snd).prodMap measurable_snd
    have hcomp : (fun ω ↦ (X 1 ω * Y 1 ω, Y 0 ω)) = φ ∘ (fun ω ↦ (ω 1, ω 0)) := rfl
    rw [hcomp, ← Measure.map_map hφ ((measurable_pi_apply 1).prodMk (measurable_pi_apply 0)),
      h10]
    exact (Measure.map_prod_map P₀ P₀ (f := fun p ↦ p.1 * p.2) (g := Prod.snd)
      (measurable_fst.mul measurable_snd) measurable_snd).symm
  have htend_2 : Tendsto
      (fun x ↦ finiteTimeRuinProb P X Y 2 x / (1 - cdf (P.map (X 0)) x)) atTop atTop := by
    refine Filter.tendsto_atTop.mpr fun K ↦ ?_
    let N : ℕ := ⌈4 * max K 0 / c₁⌉₊
    obtain ⟨M, hM_ge1, hM_int⟩ := htrunc₀ N
    filter_upwards [eventually_ge_atTop (max 1 (U₀ * M))] with x hx
    have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
    have hx_pos : 0 < x := zero_lt_one.trans_le hx1
    have hxUM : U₀ * M ≤ x := (le_max_right _ _).trans hx
    let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 ∈ Set.Icc 1 M ∧ x < q.1 * q.2}
    have hS_meas : MeasurableSet S :=
      (measurableSet_Icc.preimage measurable_snd).inter
        (measurableSet_lt measurable_const (measurable_fst.mul measurable_snd))
    have hS_le_ruin : (μW.prod νY).real S ≤ finiteTimeRuinProb P X Y 2 x := by
      rw [← hmap_WY0,
        map_measureReal_apply (f := fun ω ↦ (X 1 ω * Y 1 ω, Y 0 ω))
          (((hX_meas 1).mul (hY_meas 1)).prodMk (hY_meas 0)) hS_meas,
        finiteTimeRuinProb_def]
      refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
      filter_upwards [hge1_k 0] with ω hω0 ⟨_, hxy⟩
      refine ⟨2, Finset.mem_Icc.mpr ⟨by decide, le_rfl⟩, ?_⟩
      rw [discountedLossSum_succ, discountedLossSum_succ, discountedLossSum_zero, zero_add]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      have h0_nn : 0 ≤ X 0 ω * Y 0 ω := mul_nonneg (by linarith [hω0.1]) (by linarith [hω0.2])
      linarith [show X 1 ω * (Y 0 ω * Y 1 ω) = (X 1 ω * Y 1 ω) * Y 0 ω by ring]
    let g_lo : ℝ → ℝ := (Set.Icc 1 M).indicator (fun y ↦ (c₁ / (2 * x)) * y)
    have hg_meas : Measurable g_lo :=
      (measurable_const.mul measurable_id).indicator measurableSet_Icc
    have hg_int : Integrable g_lo νY :=
      Integrable.of_bound hg_meas.aestronglyMeasurable ((c₁ / (2 * x)) * M)
        (Eventually.of_forall fun y ↦ by
          dsimp only [g_lo]
          by_cases hy : y ∈ Set.Icc 1 M
          · rw [Set.indicator_of_mem hy, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (by positivity) (by linarith [hy.1]))]
            exact mul_le_mul_of_nonneg_left hy.2 (by positivity)
          · rw [Set.indicator_of_notMem hy, norm_zero]; positivity)
    have hlin_le : ∫⁻ y, ENNReal.ofReal (g_lo y) ∂νY ≤ (μW.prod νY) S := by
      rw [Measure.prod_apply_symm hS_meas]
      refine lintegral_mono fun y ↦ ?_
      by_cases hy : y ∈ Set.Icc 1 M
      · have hy_pos : 0 < y := zero_lt_one.trans_le hy.1
        have hpre : (fun w ↦ (w, y)) ⁻¹' S = Set.Ioi (x / y) := by
          ext w; simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, Set.mem_Ioi]
          exact ⟨fun h ↦ (div_lt_iff₀ hy_pos).mpr h.2, fun h ↦ ⟨hy, (div_lt_iff₀ hy_pos).mp h⟩⟩
        have hxy_ge : U₀ ≤ x / y := (le_div_iff₀ hy_pos).mpr
          ((mul_le_mul_of_nonneg_left hy.2 (zero_le_one.trans hU₀_ge1)).trans hxUM)
        have hreal := hU₀_lb hxy_ge
        have heq_rhs : (c₁ / 2) * (x / y)⁻¹ = g_lo y := by
          dsimp only [g_lo]; rw [Set.indicator_of_mem hy, inv_div]; ring
        rw [heq_rhs] at hreal
        rw [hpre, ← ENNReal.ofReal_toReal (measure_ne_top μW _), ← measureReal_def]
        exact ENNReal.ofReal_le_ofReal hreal
      · dsimp only [g_lo]; rw [Set.indicator_of_notMem hy, ENNReal.ofReal_zero]; exact zero_le
    have hS_ge : (c₁ / (2 * x)) * (∫ y in Set.Icc 1 M, y ∂νY) ≤ (μW.prod νY).real S := by
      have hg_nn : ∀ᵐ y ∂νY, 0 ≤ g_lo y :=
        Eventually.of_forall fun y ↦ Set.indicator_nonneg
          (fun u hu ↦ mul_nonneg (by positivity) (by linarith [hu.1])) y
      have htoReal := ENNReal.toReal_mono (measure_ne_top _ S) hlin_le
      rw [← integral_eq_lintegral_of_nonneg_ae hg_nn hg_int.aestronglyMeasurable] at htoReal
      have hint_eq : ∫ y, g_lo y ∂νY = (c₁ / (2 * x)) * ∫ y in Set.Icc 1 M, y ∂νY := by
        dsimp only [g_lo]
        rw [integral_indicator measurableSet_Icc, integral_const_mul]
      rw [hint_eq] at htoReal
      exact htoReal
    have hruin_ge : ((c₁ / 4) * (N : ℝ)) * x⁻¹ ≤ finiteTimeRuinProb P X Y 2 x := by
      have h1 : (c₁ / (2 * x)) * ((N : ℝ) / 2) ≤ (c₁ / (2 * x)) * ∫ y in Set.Icc 1 M, y ∂νY :=
        mul_le_mul_of_nonneg_left hM_int (by positivity)
      have h2 : (c₁ / (2 * x)) * ((N : ℝ) / 2) = ((c₁ / 4) * (N : ℝ)) * x⁻¹ := by ring
      linarith
    rw [hsurv_X0 hx1]
    have hquot : (c₁ / 4) * (N : ℝ) ≤ finiteTimeRuinProb P X Y 2 x / x⁻¹ :=
      (le_div_iff₀ (inv_pos.mpr hx_pos)).mpr hruin_ge
    have hceil : 4 * max K 0 / c₁ ≤ (N : ℝ) := Nat.le_ceil _
    have hK_le : K ≤ (c₁ / 4) * (N : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hceil (by positivity : 0 ≤ c₁ / 4)
      have hc₁_ne : c₁ ≠ 0 := hc₁_pos.ne'
      have heq : (c₁ / 4) * (4 * max K 0 / c₁) = max K 0 := by field_simp [hc₁_ne]
      rw [heq] at hm
      exact (le_max_left K 0).trans hm
    exact hK_le.trans hquot
  have htend_n : ∀ n : ℕ, 2 ≤ n →
      Tendsto (fun x ↦ finiteTimeRuinProb P X Y n x / (1 - cdf (P.map (X 0)) x))
        atTop atTop := fun n hn ↦ by
    refine tendsto_atTop_mono (fun x ↦ ?_) htend_2
    have hinf0 : HasInfiniteRightEndpoint (cdf (P.map (X 0))) :=
      hasInfiniteRightEndpoint_of_isRegularlyVarying_one_sub hF_rv
    refine div_le_div_of_nonneg_right ?_ (hinf0.one_sub_pos x).le
    rw [finiteTimeRuinProb_def, finiteTimeRuinProb_def]
    exact measureReal_mono (fun ω ⟨k, hk, hxk⟩ ↦
      ⟨k, Finset.Icc_subset_Icc_right hn hk, hxk⟩) (measure_ne_top P _)
  refine ⟨P, X, Y, s, inferInstance, hX_meas, hY_meas, h_ind, h_ident, hYpos, hCD, hF_rv,
    hLighter, hint_32, hnot_int, htend_n, fun n hn C h_eq ↦ ?_⟩
  have hlo := Asymptotics.IsLittleO.def h_eq (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨x, hx1, hx_lo, hx_big⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (hlo.and ((htend_n n hn).eventually_gt_atTop ((3 / 2) * |C| + 1)))).exists
  have hsurv_pos : 0 < 1 - cdf (P.map (X 0)) x := by
    rw [hsurv_X0 hx1]; exact inv_pos.mpr (zero_lt_one.trans_le hx1)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hsurv_pos] at hx_lo
  have hle1 : finiteTimeRuinProb P X Y n x - C * (1 - cdf (P.map (X 0)) x) ≤
      (1 / 2) * (|C| * (1 - cdf (P.map (X 0)) x)) := (le_abs_self _).trans hx_lo
  have hle2 : C * (1 - cdf (P.map (X 0)) x) ≤ |C| * (1 - cdf (P.map (X 0)) x) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) hsurv_pos.le
  have hle3 : finiteTimeRuinProb P X Y n x ≤
      ((3 / 2) * |C|) * (1 - cdf (P.map (X 0)) x) := by linarith
  have hdiv_le : finiteTimeRuinProb P X Y n x / (1 - cdf (P.map (X 0)) x) ≤ (3 / 2) * |C| :=
    (div_le_iff₀ hsurv_pos).mpr hle3
  linarith

end FiniteTimeRuin

end Papers.arxiv_2404_17404

end

end
