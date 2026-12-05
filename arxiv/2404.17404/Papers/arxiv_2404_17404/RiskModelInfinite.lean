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

public import Papers.arxiv_2404_17404.RiskModelFinite

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Infinite-Time Ruin Asymptotics in Discrete-Time Risk Theory (Theorem 3.2)

This module formalizes repaired Theorem 3.2 of Zhaolei Cui and Yuebao Wang (`arXiv:2404.17404`),
establishing the asymptotic behavior of the infinite-time ruin probability `ψ(x)` (Equation 3.3)
under Case (i) (`E[Y^{α + ε}] < ∞`) and `E[Y^α] < 1`, together with explicit counterexamples
refuting unamended Theorem 3.2 both when only the `s`-weighted moment `E[Y^{α + ε} s(Y)] < ∞` is
assumed and when `E[Y^α] ≥ 1`.

## Main declarations

- `infiniteTimeRuin_of_prod_asymp`: general infinite-time ruin asymptotic from single-period
  product tail equivalence `P(X_0 Y_0 > x) ~ B (1 - F(x))` (`B > 0`), `E[Y_0^{α + ε}] < ∞`, and
  `E[Y_0^α] < 1`.
- `thm3_2_infiniteTimeRuin_cd`: repaired Theorem 3.2
  (`ψ(x) ~ (E[Y^α s(Y)] / (1 - E Y^α)) (1 - F(x))`).
- `thm3_2_unamended_moment_counterexample`: i.i.d. conditionally dependent counterexample
  satisfying all Theorem 2.1 Case (i) hypotheses yet having `ψ(x) / (1 - F(x)) → +∞`.
- `thm3_2_unamended_rho_ge_one_counterexample`: i.i.d. counterexample with `E[Y^{α + ε}] < ∞` and
  `E[Y^α] = 2 ≥ 1` where `ψ(x) = 1` for every `x : ℝ`.

## Source correspondence

- `main.tex` (`arXiv:2404.17404`), lines 816–823 (Theorem 3.B)
  and lines 968–978 (Theorem 3.2).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal Asymptotics Interval

namespace Papers.arxiv_2404_17404

/-! ### 1. Moment Continuity and Product Moment Identities -/

section InfiniteTimeHelpers

private lemma rpow_le_one_add_rpow {y β γ : ℝ} (hy : 0 < y) (hβ0 : 0 ≤ β) (hβγ : β ≤ γ) :
    y ^ β ≤ 1 + y ^ γ := by
  rcases le_or_gt y 1 with hy1 | hy1
  · linarith [Real.rpow_le_one hy.le hy1 hβ0, Real.rpow_nonneg hy.le γ]
  · linarith [Real.rpow_le_rpow_of_exponent_le hy1.le hβγ]

lemma rpow_integrable_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {β γ : ℝ} (hY : Measurable Y)
    (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) (hβ0 : 0 ≤ β) (hβγ : β ≤ γ)
    (hYγ : Integrable (fun ω ↦ (Y ω) ^ γ) P) :
    Integrable (fun ω ↦ (Y ω) ^ β) P := by
  refine ((integrable_const (1 : ℝ)).add hYγ).mono'
    (hY.pow_const β).aestronglyMeasurable ?_
  filter_upwards [hYpos] with ω hy0
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hy0.le β)]
  exact rpow_le_one_add_rpow hy0 hβ0 hβγ

private lemma rpow_integral_continuousWithinAt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {α ε : ℝ} (hY : Measurable Y)
    (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) (hα : 0 < α)
    (hY_eps : Integrable (fun ω ↦ (Y ω) ^ (α + ε)) P) :
    ContinuousWithinAt (fun β : ℝ ↦ ∫ ω, (Y ω) ^ β ∂P) (Set.Icc (α / 2) (α + ε)) α := by
  refine continuousWithinAt_of_dominated
    (bound := fun ω ↦ 1 + (Y ω) ^ (α + ε))
    (Eventually.of_forall fun β ↦ (hY.pow_const β).aestronglyMeasurable)
    (eventually_nhdsWithin_of_forall fun β hβ ↦ ?_)
    ((integrable_const (1 : ℝ)).add hY_eps)
    (?_)
  · filter_upwards [hYpos] with ω hy0
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hy0.le β)]
    exact rpow_le_one_add_rpow hy0 (by linarith [hβ.1]) hβ.2
  · filter_upwards [hYpos] with ω hy0
    exact (Real.continuousAt_const_rpow hy0.ne').continuousWithinAt

private lemma prod_rpow_integral_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ} {β : ℝ}
    (hX : ∀ k, Measurable (X k)) (hY : ∀ k, Measurable (Y k))
    (h_ind : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    (h_ident : ∀ k, P.map (fun ω ↦ (X k ω, Y k ω)) = P.map (fun ω ↦ (X 0 ω, Y 0 ω)))
    (hYpos : ∀ᵐ ω ∂P, 0 < Y 0 ω) (hY_beta : Integrable (fun ω ↦ (Y 0 ω) ^ β) P) :
    ∀ i : ℕ,
      Integrable (fun ω ↦ (∏ j ∈ Finset.range i, Y j ω) ^ β) P ∧
        ∫ ω, (∏ j ∈ Finset.range i, Y j ω) ^ β ∂P = (∫ ω, (Y 0 ω) ^ β ∂P) ^ i := by
  have hY_ind : iIndepFun (fun k ω ↦ (Y k ω) ^ β) P :=
    h_ind.comp (fun _ p ↦ p.2 ^ β) (fun _ ↦ measurable_snd.pow_const β)
  have hY_meas_β : ∀ k, Measurable (fun ω ↦ (Y k ω) ^ β) := fun k ↦ (hY k).pow_const β
  have hY_ident_k : ∀ k, (∀ᵐ ω ∂P, 0 < Y k ω) ∧ Integrable (fun ω ↦ (Y k ω) ^ β) P ∧
      ∫ ω, (Y k ω) ^ β ∂P = ∫ ω, (Y 0 ω) ^ β ∂P := by
    intro k
    have hmapY : P.map (Y k) = P.map (Y 0) := by
      have hk : Y k = Prod.snd ∘ (fun ω ↦ (X k ω, Y k ω)) := rfl
      have h0 : Y 0 = Prod.snd ∘ (fun ω ↦ (X 0 ω, Y 0 ω)) := rfl
      rw [hk, h0, ← Measure.map_map measurable_snd ((hX k).prodMk (hY k)),
        ← Measure.map_map measurable_snd ((hX 0).prodMk (hY 0)), h_ident k]
    refine ⟨(ae_map_iff (hY k).aemeasurable measurableSet_Ioi).mp
        (hmapY ▸ (ae_map_iff (hY 0).aemeasurable measurableSet_Ioi).mpr hYpos),
      ?_, ?_⟩
    · have hm : Integrable (fun y : ℝ ↦ y ^ β) (P.map (Y 0)) :=
        (integrable_map_measure (measurable_id.pow_const β).aestronglyMeasurable
          (hY 0).aemeasurable).mpr hY_beta
      rw [← hmapY] at hm
      exact (integrable_map_measure (measurable_id.pow_const β).aestronglyMeasurable
        (hY k).aemeasurable).mp hm
    · have hm : Measurable (fun y : ℝ ↦ y ^ β) := measurable_id.pow_const β
      rw [← integral_map (hY k).aemeasurable hm.aestronglyMeasurable,
        ← integral_map (hY 0).aemeasurable hm.aestronglyMeasurable, hmapY]
  intro i
  induction i with
  | zero =>
      simp
  | succ m ih =>
      obtain ⟨hYpos_m, hYm_int, hYm_eq⟩ := hY_ident_k m
      have hae_prod : ∀ᵐ ω ∂P, 0 < ∏ j ∈ Finset.range m, Y j ω := by
        have hall : ∀ᵐ ω ∂P, ∀ j, 0 < Y j ω := ae_all_iff.mpr fun j ↦ (hY_ident_k j).1
        filter_upwards [hall] with ω hy
        exact Finset.prod_pos fun j _ ↦ hy j
      have hsplit : (fun ω ↦ (∏ j ∈ Finset.range (m + 1), Y j ω) ^ β) =ᵐ[P]
          (fun ω ↦ (∏ j ∈ Finset.range m, Y j ω) ^ β * (Y m ω) ^ β) := by
        filter_upwards [hae_prod, hYpos_m] with ω hp hym
        rw [Finset.prod_range_succ, Real.mul_rpow hp.le hym.le]
      have hind_m : IndepFun (fun ω ↦ (∏ j ∈ Finset.range m, Y j ω) ^ β)
          (fun ω ↦ (Y m ω) ^ β) P := by
        have h1 : (∏ j ∈ Finset.range m, fun ω ↦ (Y j ω) ^ β) ⟂ᵢ[P]
            (fun ω ↦ (Y m ω) ^ β) :=
          hY_ind.indepFun_finsetProd_of_notMem hY_meas_β
            (Finset.notMem_range_self (n := m))
        have hae_eq : (∏ j ∈ Finset.range m, fun ω ↦ (Y j ω) ^ β) =ᵐ[P]
            (fun ω ↦ (∏ j ∈ Finset.range m, Y j ω) ^ β) := by
          have hall : ∀ᵐ ω ∂P, ∀ j, 0 < Y j ω := ae_all_iff.mpr fun j ↦ (hY_ident_k j).1
          filter_upwards [hall] with ω hy
          rw [Finset.prod_apply]
          have hprod_rpow : ∀ (s : Finset ℕ), (∀ j ∈ s, 0 < Y j ω) →
              (∏ j ∈ s, Y j ω) ^ β = ∏ j ∈ s, (Y j ω) ^ β := by
            intro s
            induction s using Finset.induction_on with
            | empty => intro _; simp
            | @insert a s' ha ihs =>
                intro hpos_s
                rw [Finset.prod_insert ha, Finset.prod_insert ha,
                  Real.mul_rpow (hpos_s a (Finset.mem_insert_self _ _)).le
                    (Finset.prod_nonneg fun j hj ↦
                      (hpos_s j (Finset.mem_insert_of_mem hj)).le),
                  ihs fun j hj ↦ hpos_s j (Finset.mem_insert_of_mem hj)]
          exact (hprod_rpow _ fun j _ ↦ hy j).symm
        exact h1.congr hae_eq EventuallyEq.rfl
      have hint_prod : Integrable (fun ω ↦ (∏ j ∈ Finset.range m, Y j ω) ^ β *
          (Y m ω) ^ β) P :=
        hind_m.integrable_mul ih.1 hYm_int
      refine ⟨hint_prod.congr hsplit.symm, ?_⟩
      rw [integral_congr_ae hsplit]
      change ∫ ω, ((fun ω ↦ (∏ j ∈ Finset.range m, Y j ω) ^ β) * (fun ω ↦ (Y m ω) ^ β)) ω ∂P = _
      rw [hind_m.integral_mul_eq_mul_integral
        ih.1.aestronglyMeasurable hYm_int.aestronglyMeasurable, ih.2, hYm_eq, pow_succ]

private lemma tail_term_potter_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ} {α η q r δ c : ℝ}
    (hX : ∀ k, Measurable (X k)) (hY : ∀ k, Measurable (Y k))
    (h_ind : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    (h_ident : ∀ k, P.map (fun ω ↦ (X k ω, Y k ω)) = P.map (fun ω ↦ (X 0 ω, Y 0 ω)))
    (hYpos : ∀ᵐ ω ∂P, 0 < Y 0 ω) (hα : 0 < α) (hη0 : 0 < η)
    (hq0 : 0 < q) (hr0 : 0 < r) (hδ0 : 0 < δ) (hc0 : 0 < c)
    (h_mom_plus : ∫ ω, (Y 0 ω) ^ (α + η) ∂P ≤ q)
    (h_mom_minus : ∫ ω, (Y 0 ω) ^ (α - η) ∂P ≤ q)
    (hY_plus : Integrable (fun ω ↦ (Y 0 ω) ^ (α + η)) P)
    (hY_minus : Integrable (fun ω ↦ (Y 0 ω) ^ (α - η)) P)
    (hZ0_rv : Asymptotics.IsRegularlyVarying
      (fun u ↦ 1 - cdf (P.map (fun ω ↦ max (X 0 ω) 0 * Y 0 ω)) u) (-α)) :
    let γ : ℝ := max (q / r ^ (α + η)) (q / r ^ (α - η))
    ∃ (C_δ X₀ : ℝ), 0 < C_δ ∧ 0 < X₀ ∧
      ∀ (i : ℕ) (x : ℝ), X₀ ≤ x →
        P.real {ω | δ * c * r ^ i * x <
          max (X i ω) 0 * ∏ j ∈ Finset.range (i + 1), Y j ω} ≤
          C_δ * (1 - cdf (P.map (fun ω ↦ max (X 0 ω) 0 * Y 0 ω)) x) * γ ^ i := by
  let Z : ℕ → Ω → ℝ := fun i ω ↦ max (X i ω) 0 * Y i ω
  let P_prod : ℕ → Ω → ℝ := fun i ω ↦ ∏ j ∈ Finset.range i, Y j ω
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦ ((hX i).max measurable_const).mul (hY i)
  have hP_meas : ∀ i, Measurable (P_prod i) := fun i ↦
    Finset.measurable_prod _ fun j _ ↦ hY j
  have _ : IsProbabilityMeasure (P.map (Z 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hZ_meas 0).aemeasurable).mpr inferInstance
  have hZ_ident : ∀ i, P.map (Z i) = P.map (Z 0) := by
    intro i
    let φ : ℝ × ℝ → ℝ := fun p ↦ max p.1 0 * p.2
    have hφ : Measurable φ := (measurable_fst.max measurable_const).mul measurable_snd
    have hi : Z i = φ ∘ (fun ω ↦ (X i ω, Y i ω)) := rfl
    have h0 : Z 0 = φ ∘ (fun ω ↦ (X 0 ω, Y 0 ω)) := rfl
    rw [hi, h0, ← Measure.map_map hφ ((hX i).prodMk (hY i)),
      ← Measure.map_map hφ ((hX 0).prodMk (hY 0)), h_ident i]
  obtain ⟨A₀, hA₀, T₀, hT₀_pos, hpot⟩ := hZ0_rv.hasPotterBound
    (measurable_const.sub (cdf (P.map (Z 0))).mono.measurable) η hη0
  have hZ0_pos : ∀ x ≥ T₀, 0 < 1 - cdf (P.map (Z 0)) x := fun x _ ↦
    (hasInfiniteRightEndpoint_of_isRegularlyVarying_one_sub hZ0_rv).one_sub_pos x
  have h_rpow_o : Tendsto (fun x : ℝ ↦ x ^ (-(α + η)) / (1 - cdf (P.map (Z 0)) x)) atTop (𝓝 0) := by
    obtain ⟨A₁, hA₁, T₁, hT₁_pos, hpot₁⟩ := hZ0_rv.hasPotterBound
      (measurable_const.sub (cdf (P.map (Z 0))).mono.measurable) (η / 2) (half_pos hη0)
    have hT₁_tail_pos : 0 < 1 - cdf (P.map (Z 0)) T₁ := hpot₁.1 T₁ le_rfl
    let K : ℝ := A₁ * T₁ ^ (-(α + η / 2)) / (1 - cdf (P.map (Z 0)) T₁)
    have hK_nn : 0 ≤ K := by positivity
    have h_upper : Tendsto (fun x : ℝ ↦ K * x ^ (-(η / 2))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (half_pos hη0)).const_mul K
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
      ((eventually_ge_atTop T₁).mono fun x hx1 ↦ div_nonneg
        (Real.rpow_nonneg (hT₁_pos.trans_le hx1).le _) (hpot₁.1 x hx1).le)
      ((eventually_ge_atTop T₁).mono fun x hx1 ↦ ?_)
    have hx1_pos : 0 < x := hT₁_pos.trans_le hx1
    have htx_pos : 0 < 1 - cdf (P.map (Z 0)) x := hpot₁.1 x hx1
    have hpot_x := hpot₁.2 x hx1 T₁ le_rfl
    have h_ratio_le_one : T₁ / x ≤ 1 := (div_le_one hx1_pos).mpr hx1
    have h_max_eq : max ((T₁ / x) ^ (η / 2)) ((T₁ / x) ^ (-(η / 2))) = (T₁ / x) ^ (-(η / 2)) :=
      max_eq_right ((Real.rpow_le_one (by positivity) h_ratio_le_one (by positivity)).trans
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by positivity) h_ratio_le_one (by linarith)))
    rw [h_max_eq] at hpot_x
    have h_rpow_id : A₁ * (T₁ / x) ^ (-α) * (T₁ / x) ^ (-(η / 2)) =
        A₁ * T₁ ^ (-(α + η / 2)) * x ^ (α + η / 2) := by
      rw [Real.div_rpow hT₁_pos.le hx1_pos.le, Real.div_rpow hT₁_pos.le hx1_pos.le,
        div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg hx1_pos.le, ← Real.rpow_neg hx1_pos.le,
        neg_neg, neg_neg]
      have hT_comb : T₁ ^ (-α) * T₁ ^ (-(η / 2)) = T₁ ^ (-(α + η / 2)) := by
        rw [← Real.rpow_add hT₁_pos]; ring_nf
      have hx_comb : x ^ α * x ^ (η / 2) = x ^ (α + η / 2) := by
        rw [← Real.rpow_add hx1_pos]
      calc A₁ * (T₁ ^ (-α) * x ^ α) * (T₁ ^ (-(η / 2)) * x ^ (η / 2))
          = A₁ * (T₁ ^ (-α) * T₁ ^ (-(η / 2))) * (x ^ α * x ^ (η / 2)) := by ring
        _ = A₁ * T₁ ^ (-(α + η / 2)) * x ^ (α + η / 2) := by rw [hT_comb, hx_comb]
    rw [h_rpow_id] at hpot_x
    have h_inv_tail : (1 - cdf (P.map (Z 0)) x)⁻¹ ≤
        (A₁ * T₁ ^ (-(α + η / 2)) / (1 - cdf (P.map (Z 0)) T₁)) * x ^ (α + η / 2) := by
      calc (1 - cdf (P.map (Z 0)) x)⁻¹
          = (1 - cdf (P.map (Z 0)) T₁) / (1 - cdf (P.map (Z 0)) T₁) *
              (1 - cdf (P.map (Z 0)) x)⁻¹ := by rw [div_self hT₁_tail_pos.ne', one_mul]
        _ = (1 - cdf (P.map (Z 0)) T₁) / (1 - cdf (P.map (Z 0)) x) /
              (1 - cdf (P.map (Z 0)) T₁) := by ring
        _ ≤ A₁ * T₁ ^ (-(α + η / 2)) * x ^ (α + η / 2) / (1 - cdf (P.map (Z 0)) T₁) :=
            div_le_div_of_nonneg_right hpot_x hT₁_tail_pos.le
        _ = (A₁ * T₁ ^ (-(α + η / 2)) / (1 - cdf (P.map (Z 0)) T₁)) * x ^ (α + η / 2) := by ring
    calc x ^ (-(α + η)) / (1 - cdf (P.map (Z 0)) x)
        = x ^ (-(α + η)) * (1 - cdf (P.map (Z 0)) x)⁻¹ := div_eq_mul_inv _ _
      _ ≤ x ^ (-(α + η)) * (K * x ^ (α + η / 2)) :=
          mul_le_mul_of_nonneg_left h_inv_tail (Real.rpow_nonneg hx1_pos.le _)
      _ = K * (x ^ (-(α + η)) * x ^ (α + η / 2)) := by ring
      _ = K * x ^ (-(η / 2)) := by
          rw [← Real.rpow_add hx1_pos]; congr 2; ring
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (h_rpow_o.eventually (Iio_mem_nhds zero_lt_one))
  let X₀ : ℝ := max T₀ (max X₁ 1)
  have hX₀_pos : 0 < X₀ := zero_lt_one.trans_le ((le_max_right _ _).trans (le_max_right _ _))
  let γ : ℝ := max (q / r ^ (α + η)) (q / r ^ (α - η))
  have hγ_pos : 0 < γ := lt_max_of_lt_left (div_pos hq0 (Real.rpow_pos_of_pos hr0 _))
  let C_δ : ℝ := A₀ * ((δ * c) ^ (-α + η) + (δ * c) ^ (-α - η)) + (T₀ / (δ * c)) ^ (α + η)
  have hC_pos : 0 < C_δ := by
    have h1 : 0 < A₀ * ((δ * c) ^ (-α + η) + (δ * c) ^ (-α - η)) :=
      mul_pos hA₀ (add_pos (Real.rpow_pos_of_pos (mul_pos hδ0 hc0) _)
        (Real.rpow_pos_of_pos (mul_pos hδ0 hc0) _))
    have h2 : 0 ≤ (T₀ / (δ * c)) ^ (α + η) := by positivity
    linarith
  refine ⟨C_δ, X₀, hC_pos, hX₀_pos, fun i x hx ↦ ?_⟩
  have hx_geT : T₀ ≤ x := (le_max_left _ _).trans hx
  have hx_geX₁ : X₁ ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hx_pos : 0 < x := hT₀_pos.trans_le hx_geT
  have hZ0x_pos : 0 < 1 - cdf (P.map (Z 0)) x := hZ0_pos x hx_geT
  let θ_i : ℝ := δ * c * r ^ i * x
  have hθ_pos : 0 < θ_i := mul_pos (mul_pos (mul_pos hδ0 hc0) (pow_pos hr0 i)) hx_pos
  have hind_ZP : IndepFun (Z i) (P_prod i) P := by
    have hdisj : Disjoint (Finset.range i) {i} :=
      Finset.disjoint_singleton_right.mpr Finset.notMem_range_self
    have hfin := h_ind.indepFun_finset (Finset.range i) {i} hdisj
      (fun k ↦ (hX k).prodMk (hY k))
    have hcomp := hfin.symm.comp
      (φ := fun z : ↥({i} : Finset ℕ) → ℝ × ℝ ↦
        max (z ⟨i, Finset.mem_singleton_self i⟩).1 0 * (z ⟨i, Finset.mem_singleton_self i⟩).2)
      (ψ := fun z : ↥(Finset.range i) → ℝ × ℝ ↦ ∏ j : ↥(Finset.range i), (z j).2)
      (((measurable_fst.max measurable_const).mul measurable_snd).comp
        (measurable_pi_apply (⟨i, Finset.mem_singleton_self i⟩ : ↥({i} : Finset ℕ))))
      (Finset.measurable_prod _ fun (j : ↥(Finset.range i)) _ ↦
        measurable_snd.comp (measurable_pi_apply j))
    convert hcomp using 1
    · rfl
    · ext ω
      exact (Finset.prod_attach (Finset.range i) (fun j ↦ Y j ω)).symm
  have _ : IsProbabilityMeasure (P.map (P_prod i)) :=
    (Measure.isProbabilityMeasure_map_iff (hP_meas i).aemeasurable).mpr inferInstance
  have h_prod_meas : P.map (fun ω ↦ (Z i ω, P_prod i ω)) =
      (P.map (Z 0)).prod (P.map (P_prod i)) := by
    rw [← hZ_ident i]
    exact (indepFun_iff_map_prod_eq_prod_map_map (hZ_meas i).aemeasurable
      (hP_meas i).aemeasurable).mp hind_ZP
  have hae_P_pos : ∀ᵐ p ∂(P.map (P_prod i)), 0 < p := by
    refine (ae_map_iff (hP_meas i).aemeasurable measurableSet_Ioi).mpr ?_
    have hall : ∀ᵐ ω ∂P, ∀ k, 0 < Y k ω := ae_all_iff.mpr fun k ↦
      (ident_pair_transfer (s := fun _ ↦ 1) (α := α) (hX 0) (hY 0) (hX k) (hY k)
        (h_ident k)).2.2.1 hYpos
    filter_upwards [hall] with ω hy
    exact Finset.prod_pos fun j _ ↦ hy j
  have hset_eq : {ω | δ * c * r ^ i * x <
      max (X i ω) 0 * ∏ j ∈ Finset.range (i + 1), Y j ω} =
      {ω | θ_i < Z i ω * P_prod i ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, θ_i, Z, P_prod, Finset.prod_range_succ]
    ring_nf
  rw [hset_eq]
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.2 ∧ θ_i < q.1 * q.2}
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_const (measurable_fst.mul measurable_snd))
  have hset_ae : {ω | θ_i < Z i ω * P_prod i ω} =ᵐ[P] (fun ω ↦ (Z i ω, P_prod i ω)) ⁻¹' S := by
    have hae_Pi : ∀ᵐ ω ∂P, 0 < P_prod i ω :=
      (ae_map_iff (hP_meas i).aemeasurable measurableSet_Ioi).mp hae_P_pos
    filter_upwards [hae_Pi] with ω hp
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S]
    exact ⟨fun h ↦ ⟨hp, h⟩, fun h ↦ h.2⟩
  rw [measureReal_congr hset_ae, ← map_measureReal_apply ((hZ_meas i).prodMk (hP_meas i)) hS_meas,
    h_prod_meas, measureReal_def, Measure.prod_apply_symm hS_meas]
  have h_sec : ∀ p : ℝ, (P.map (Z 0)) ((fun z ↦ (z, p)) ⁻¹' S) =
      ENNReal.ofReal (if 0 < p then 1 - cdf (P.map (Z 0)) (θ_i / p) else 0) := by
    intro p; split_ifs with hp
    · have hpre : (fun z ↦ (z, p)) ⁻¹' S = Set.Ioi (θ_i / p) := by
        ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, Set.mem_Ioi]
        exact ⟨fun h ↦ (div_lt_iff₀ hp).mpr h.2, fun h ↦ ⟨hp, (div_lt_iff₀ hp).mp h⟩⟩
      rw [hpre, ← Measure.measureReal_Ioi_eq_one_sub_cdf, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    · have hpre : (fun z ↦ (z, p)) ⁻¹' S = ∅ := by
        ext z; simp [S, hp]
      rw [hpre, measure_empty, ENNReal.ofReal_zero]
  simp_rw [h_sec]
  -- Bound the integrand on `(0, θ_i / T₀]` by Potter's bound and on `(θ_i / T₀, ∞)` by `1`:
  obtain ⟨hP_plus_int, hP_plus_eq⟩ := prod_rpow_integral_eq hX hY h_ind h_ident hYpos hY_plus i
  obtain ⟨hP_minus_int, hP_minus_eq⟩ := prod_rpow_integral_eq hX hY h_ind h_ident hYpos hY_minus i
  have hP_plus_map : Integrable (fun p : ℝ ↦ p ^ (α + η)) (P.map (P_prod i)) :=
    (integrable_map_measure (measurable_id.pow_const (α + η)).aestronglyMeasurable
      (hP_meas i).aemeasurable).mpr hP_plus_int
  have hP_minus_map : Integrable (fun p : ℝ ↦ p ^ (α - η)) (P.map (P_prod i)) :=
    (integrable_map_measure (measurable_id.pow_const (α - η)).aestronglyMeasurable
      (hP_meas i).aemeasurable).mpr hP_minus_int
  let dom_fn : ℝ → ℝ := fun p ↦
    A₀ * (1 - cdf (P.map (Z 0)) x) *
      ((δ * c * r ^ i) ^ (-α + η) * p ^ (α - η) +
        (δ * c * r ^ i) ^ (-α - η) * p ^ (α + η)) +
    (Set.Ioi (θ_i / T₀)).indicator 1 p
  have hdom_int : Integrable dom_fn (P.map (P_prod i)) := by
    refine (((hP_minus_map.const_mul _).add (hP_plus_map.const_mul _)).const_mul _).add ?_
    exact (integrableOn_const (measure_ne_top _ _)).integrable_indicator measurableSet_Ioi
  have hdom_ae : ∀ᵐ p ∂(P.map (P_prod i)),
      (if 0 < p then 1 - cdf (P.map (Z 0)) (θ_i / p) else 0) ≤ dom_fn p := by
    filter_upwards [hae_P_pos] with p hp
    rw [ite_eq_left hp]
    dsimp only [dom_fn]
    have hpot_nn : 0 ≤ A₀ * (1 - cdf (P.map (Z 0)) x) *
        ((δ * c * r ^ i) ^ (-α + η) * p ^ (α - η) +
          (δ * c * r ^ i) ^ (-α - η) * p ^ (α + η)) := by
      refine mul_nonneg (mul_nonneg hA₀.le hZ0x_pos.le) (add_nonneg ?_ ?_)
      · exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hp.le _)
      · exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hp.le _)
    by_cases hp_cut : p ≤ θ_i / T₀
    · have hθp_ge : T₀ ≤ θ_i / p := by
        rw [le_div_iff₀ hp]
        have := (le_div_iff₀ hT₀_pos).mp hp_cut
        linarith
      have hpot_p := hpot.2 x hx_geT (θ_i / p) hθp_ge
      have hdiv_x : (θ_i / p) / x = (δ * c * r ^ i) / p := by
        dsimp [θ_i]; field_simp [hx_pos.ne', hp.ne']
      rw [hdiv_x] at hpot_p
      have hcdf_le : 1 - cdf (P.map (Z 0)) (θ_i / p) ≤
          A₀ * (1 - cdf (P.map (Z 0)) x) *
            ((δ * c * r ^ i) ^ (-α + η) * p ^ (α - η) +
              (δ * c * r ^ i) ^ (-α - η) * p ^ (α + η)) := by
        have hmul := (div_le_iff₀ hZ0x_pos).mp hpot_p
        have hmax_le : max (((δ * c * r ^ i) / p) ^ (-α + η))
            (((δ * c * r ^ i) / p) ^ (-α - η)) ≤
            (δ * c * r ^ i) ^ (-α + η) * p ^ (α - η) +
              (δ * c * r ^ i) ^ (-α - η) * p ^ (α + η) := by
          have h1 : ((δ * c * r ^ i) / p) ^ (-α + η) =
              (δ * c * r ^ i) ^ (-α + η) * p ^ (α - η) := by
            rw [Real.div_rpow (by positivity) hp.le, div_eq_mul_inv,
              ← Real.rpow_neg hp.le, neg_add', sub_eq_add_neg]
            ring_nf
          have h2 : ((δ * c * r ^ i) / p) ^ (-α - η) =
              (δ * c * r ^ i) ^ (-α - η) * p ^ (α + η) := by
            rw [Real.div_rpow (by positivity) hp.le, div_eq_mul_inv,
              ← Real.rpow_neg hp.le]
            ring_nf
          rw [h1, h2]
          exact max_le (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg (by positivity) _)
              (Real.rpow_nonneg hp.le _)))
            (le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg (by positivity) _)
              (Real.rpow_nonneg hp.le _)))
        have h_pow_split :
            ((δ * c * r ^ i) / p) ^ (-α) *
              max (((δ * c * r ^ i) / p) ^ η) (((δ * c * r ^ i) / p) ^ (-η)) =
            max (((δ * c * r ^ i) / p) ^ (-α + η))
              (((δ * c * r ^ i) / p) ^ (-α - η)) := by
          have hb : 0 < (δ * c * r ^ i) / p := by positivity
          rw [mul_max_of_nonneg _ _ (Real.rpow_nonneg hb.le _),
            ← Real.rpow_add hb, ← Real.rpow_add hb, sub_eq_add_neg]
        calc 1 - cdf (P.map (Z 0)) (θ_i / p)
            ≤ A₀ * ((δ * c * r ^ i) / p) ^ (-α) *
                max (((δ * c * r ^ i) / p) ^ η) (((δ * c * r ^ i) / p) ^ (-η)) *
                (1 - cdf (P.map (Z 0)) x) := hmul
          _ = A₀ * (1 - cdf (P.map (Z 0)) x) *
                (((δ * c * r ^ i) / p) ^ (-α) *
                  max (((δ * c * r ^ i) / p) ^ η) (((δ * c * r ^ i) / p) ^ (-η))) := by ring
          _ = A₀ * (1 - cdf (P.map (Z 0)) x) *
                max (((δ * c * r ^ i) / p) ^ (-α + η))
                  (((δ * c * r ^ i) / p) ^ (-α - η)) := by rw [h_pow_split]
          _ ≤ A₀ * (1 - cdf (P.map (Z 0)) x) *
                ((δ * c * r ^ i) ^ (-α + η) * p ^ (α - η) +
                  (δ * c * r ^ i) ^ (-α - η) * p ^ (α + η)) :=
              mul_le_mul_of_nonneg_left hmax_le (mul_nonneg hA₀.le hZ0x_pos.le)
      have hind_nn : 0 ≤ (Set.Ioi (θ_i / T₀)).indicator (1 : ℝ → ℝ) p :=
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) p
      linarith [hcdf_le, hind_nn]
    · push Not at hp_cut
      rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hp_cut), Pi.one_apply]
      linarith [sub_le_self (1 : ℝ) (cdf_nonneg (P.map (Z 0)) (θ_i / p))]
  have h_enn_le : (∫⁻ p, ENNReal.ofReal (if 0 < p then 1 - cdf (P.map (Z 0)) (θ_i / p) else 0)
      ∂(P.map (P_prod i))).toReal ≤ ∫ p, dom_fn p ∂(P.map (P_prod i)) := by
    have hnn : ∀ᵐ p ∂(P.map (P_prod i)),
        0 ≤ (if 0 < p then 1 - cdf (P.map (Z 0)) (θ_i / p) else 0) :=
      Eventually.of_forall fun p ↦ by
        split_ifs with hp
        · exact sub_nonneg.mpr (cdf_le_one _ _)
        · exact le_rfl
    have hmeas_f : Measurable (fun p : ℝ ↦
        if 0 < p then 1 - cdf (P.map (Z 0)) (θ_i / p) else 0) :=
      Measurable.ite measurableSet_Ioi
        (measurable_const.sub ((cdf (P.map (Z 0))).mono.measurable.comp
          (measurable_const.div measurable_id)))
        measurable_const
    have hint_f : Integrable (fun p : ℝ ↦
        if 0 < p then 1 - cdf (P.map (Z 0)) (θ_i / p) else 0) (P.map (P_prod i)) :=
      hdom_int.mono' hmeas_f.aestronglyMeasurable
        (hdom_ae.and hnn |>.mono fun p ⟨h1, h2⟩ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg h2]; exact h1)
    rw [← integral_eq_lintegral_of_nonneg_ae hnn hint_f.aestronglyMeasurable]
    exact integral_mono_ae hint_f hdom_int hdom_ae
  -- Evaluate `∫ dom_fn` and bound each term by `γ ^ i`:
  have hdom_eval : ∫ p, dom_fn p ∂(P.map (P_prod i)) =
      A₀ * (1 - cdf (P.map (Z 0)) x) *
        ((δ * c * r ^ i) ^ (-α + η) * (∫ ω, (Y 0 ω) ^ (α - η) ∂P) ^ i +
          (δ * c * r ^ i) ^ (-α - η) * (∫ ω, (Y 0 ω) ^ (α + η) ∂P) ^ i) +
      (P.map (P_prod i)).real (Set.Ioi (θ_i / T₀)) := by
    have h_int_a : ∫ p, A₀ * (1 - cdf (P.map (Z 0)) x) *
        ((δ * c * r ^ i) ^ (-α + η) * p ^ (α - η) +
          (δ * c * r ^ i) ^ (-α - η) * p ^ (α + η)) ∂(P.map (P_prod i)) =
        A₀ * (1 - cdf (P.map (Z 0)) x) *
          ((δ * c * r ^ i) ^ (-α + η) * (∫ ω, (Y 0 ω) ^ (α - η) ∂P) ^ i +
            (δ * c * r ^ i) ^ (-α - η) * (∫ ω, (Y 0 ω) ^ (α + η) ∂P) ^ i) := by
      have hm1 : Measurable (fun p : ℝ ↦ p ^ (α - η)) := measurable_id.pow_const (α - η)
      have hm2 : Measurable (fun p : ℝ ↦ p ^ (α + η)) := measurable_id.pow_const (α + η)
      rw [integral_const_mul,
        integral_add (hP_minus_map.const_mul _) (hP_plus_map.const_mul _),
        integral_const_mul, integral_const_mul,
        integral_map (hP_meas i).aemeasurable hm1.aestronglyMeasurable,
        integral_map (hP_meas i).aemeasurable hm2.aestronglyMeasurable]
      dsimp only [P_prod]
      rw [hP_minus_eq, hP_plus_eq]
    have h_int_b : ∫ p, (Set.Ioi (θ_i / T₀)).indicator (1 : ℝ → ℝ) p ∂(P.map (P_prod i)) =
        (P.map (P_prod i)).real (Set.Ioi (θ_i / T₀)) := by
      rw [integral_indicator measurableSet_Ioi]
      exact (setIntegral_const (1 : ℝ)).trans (by simp)
    exact (integral_add
      (f := fun p ↦ A₀ * (1 - cdf (P.map (Z 0)) x) *
        ((δ * c * r ^ i) ^ (-α + η) * p ^ (α - η) +
          (δ * c * r ^ i) ^ (-α - η) * p ^ (α + η)))
      (g := (Set.Ioi (θ_i / T₀)).indicator (1 : ℝ → ℝ))
      (((hP_minus_map.const_mul _).add (hP_plus_map.const_mul _)).const_mul _)
      ((integrableOn_const (measure_ne_top _ _)).integrable_indicator measurableSet_Ioi)).trans
      (by rw [h_int_a, h_int_b])
  -- Markov bound on `(P.map (P_prod i)).real (Set.Ioi (θ_i / T₀))`:
  have hmarkov : (P.map (P_prod i)).real (Set.Ioi (θ_i / T₀)) ≤
      (T₀ / (δ * c)) ^ (α + η) * (1 - cdf (P.map (Z 0)) x) * γ ^ i := by
    have h_cut_pos : 0 < θ_i / T₀ := div_pos hθ_pos hT₀_pos
    have h_pow_pos : 0 < (θ_i / T₀) ^ (α + η) := Real.rpow_pos_of_pos h_cut_pos _
    have hmul_le : (θ_i / T₀) ^ (α + η) * (P.map (P_prod i)).real (Set.Ioi (θ_i / T₀)) ≤
        ∫ p, p ^ (α + η) ∂(P.map (P_prod i)) := by
      have hconst : ∫ _ in Set.Ioi (θ_i / T₀), (θ_i / T₀) ^ (α + η) ∂(P.map (P_prod i)) =
          (θ_i / T₀) ^ (α + η) * (P.map (P_prod i)).real (Set.Ioi (θ_i / T₀)) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [← hconst]
      refine (setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
        hP_plus_map.integrableOn measurableSet_Ioi fun p (hp : θ_i / T₀ < p) ↦
          Real.rpow_le_rpow h_cut_pos.le hp.le (by positivity)).trans
        (setIntegral_le_integral hP_plus_map (hae_P_pos.mono fun p hp ↦
          Real.rpow_nonneg hp.le _))
    have h_map_int : ∫ p, p ^ (α + η) ∂(P.map (P_prod i)) =
        (∫ ω, (Y 0 ω) ^ (α + η) ∂P) ^ i := by
      have hm2 : Measurable (fun p : ℝ ↦ p ^ (α + η)) := measurable_id.pow_const (α + η)
      rw [integral_map (hP_meas i).aemeasurable hm2.aestronglyMeasurable]
      dsimp only [P_prod]
      exact hP_plus_eq
    rw [h_map_int] at hmul_le
    have hprob_le : (P.map (P_prod i)).real (Set.Ioi (θ_i / T₀)) ≤
        (T₀ / (δ * c)) ^ (α + η) * x ^ (-(α + η)) * (q / r ^ (α + η)) ^ i := by
      have hdiv := (le_div_iff₀' h_pow_pos).mpr hmul_le
      have h_eq_rhs : ((∫ ω, (Y 0 ω) ^ (α + η) ∂P) ^ i) / ((θ_i / T₀) ^ (α + η)) ≤
          (T₀ / (δ * c)) ^ (α + η) * x ^ (-(α + η)) * (q / r ^ (α + η)) ^ i := by
        have h_pow_q : (∫ ω, (Y 0 ω) ^ (α + η) ∂P) ^ i ≤ q ^ i :=
          pow_le_pow_left₀ (integral_nonneg_of_ae (hYpos.mono fun ω hy0 ↦
            Real.rpow_nonneg hy0.le _)) h_mom_plus i
        have h_split_den : (θ_i / T₀) ^ (α + η) =
            ((δ * c) / T₀) ^ (α + η) * x ^ (α + η) * (r ^ (α + η)) ^ i := by
          dsimp [θ_i]
          have h1 : δ * c * r ^ i * x / T₀ = ((δ * c) / T₀) * x * r ^ i := by ring
          rw [h1, Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast r i, ← Real.rpow_mul hr0.le,
            mul_comm (i : ℝ), Real.rpow_mul hr0.le, Real.rpow_natCast]
        rw [h_split_den]
        have h_inv_1 : ((δ * c) / T₀) ^ (α + η) = ((T₀ / (δ * c)) ^ (α + η))⁻¹ := by
          rw [← Real.inv_rpow (by positivity), inv_div]
        have h_inv_2 : (x ^ (α + η))⁻¹ = x ^ (-(α + η)) := (Real.rpow_neg hx_pos.le _).symm
        calc ((∫ ω, (Y 0 ω) ^ (α + η) ∂P) ^ i) /
              (((δ * c) / T₀) ^ (α + η) * x ^ (α + η) * (r ^ (α + η)) ^ i)
            ≤ q ^ i / (((δ * c) / T₀) ^ (α + η) * x ^ (α + η) * (r ^ (α + η)) ^ i) :=
              div_le_div_of_nonneg_right h_pow_q (by positivity)
          _ = (T₀ / (δ * c)) ^ (α + η) * x ^ (-(α + η)) * (q / r ^ (α + η)) ^ i := by
              rw [h_inv_1, div_pow, div_eq_mul_inv, mul_inv, mul_inv, inv_inv, h_inv_2]
              ring
      exact hdiv.trans h_eq_rhs
    have hx_rpow_le : x ^ (-(α + η)) ≤ 1 - cdf (P.map (Z 0)) x :=
      ((div_lt_one hZ0x_pos).mp (hX₁ x hx_geX₁)).le
    calc (P.map (P_prod i)).real (Set.Ioi (θ_i / T₀))
        ≤ (T₀ / (δ * c)) ^ (α + η) * x ^ (-(α + η)) * (q / r ^ (α + η)) ^ i := hprob_le
      _ ≤ (T₀ / (δ * c)) ^ (α + η) * (1 - cdf (P.map (Z 0)) x) * γ ^ i := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hx_rpow_le (by positivity))
            (pow_le_pow_left₀ (by positivity) (le_max_left _ _) i)
            (by positivity) (by positivity)
  -- Bound Potter part by `A₀ * (1 - cdf (P.map (Z 0)) x) * ((δ*c)^(-α+η) + (δ*c)^(-α-η)) * γ^i`:
  have hpot_part : (δ * c * r ^ i) ^ (-α + η) * (∫ ω, (Y 0 ω) ^ (α - η) ∂P) ^ i +
      (δ * c * r ^ i) ^ (-α - η) * (∫ ω, (Y 0 ω) ^ (α + η) ∂P) ^ i ≤
      ((δ * c) ^ (-α + η) + (δ * c) ^ (-α - η)) * γ ^ i := by
    have h1 : (δ * c * r ^ i) ^ (-α + η) * (∫ ω, (Y 0 ω) ^ (α - η) ∂P) ^ i ≤
        (δ * c) ^ (-α + η) * γ ^ i := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast r i,
        ← Real.rpow_mul hr0.le, mul_comm (i : ℝ), Real.rpow_mul hr0.le, Real.rpow_natCast,
        mul_assoc, ← mul_pow]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (mul_nonneg (Real.rpow_nonneg hr0.le _) (integral_nonneg_of_ae (hYpos.mono fun ω hy0 ↦
          Real.rpow_nonneg hy0.le _))) ?_ i)
        (Real.rpow_nonneg (by positivity) _)
      calc r ^ (-α + η) * ∫ ω, (Y 0 ω) ^ (α - η) ∂P
          ≤ r ^ (-α + η) * q := mul_le_mul_of_nonneg_left h_mom_minus (by positivity)
        _ = q / r ^ (α - η) := by
            have : -α + η = -(α - η) := by ring
            rw [this, Real.rpow_neg hr0.le, div_eq_mul_inv, mul_comm]
        _ ≤ γ := le_max_right _ _
    have h2 : (δ * c * r ^ i) ^ (-α - η) * (∫ ω, (Y 0 ω) ^ (α + η) ∂P) ^ i ≤
        (δ * c) ^ (-α - η) * γ ^ i := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast r i,
        ← Real.rpow_mul hr0.le, mul_comm (i : ℝ), Real.rpow_mul hr0.le, Real.rpow_natCast,
        mul_assoc, ← mul_pow]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (mul_nonneg (Real.rpow_nonneg hr0.le _) (integral_nonneg_of_ae (hYpos.mono fun ω hy0 ↦
          Real.rpow_nonneg hy0.le _))) ?_ i)
        (Real.rpow_nonneg (by positivity) _)
      calc r ^ (-α - η) * ∫ ω, (Y 0 ω) ^ (α + η) ∂P
          ≤ r ^ (-α - η) * q := mul_le_mul_of_nonneg_left h_mom_plus (by positivity)
        _ = q / r ^ (α + η) := by
            have : -α - η = -(α + η) := by ring
            rw [this, Real.rpow_neg hr0.le, div_eq_mul_inv, mul_comm]
        _ ≤ γ := le_max_left _ _
    linarith [add_mul ((δ * c) ^ (-α + η)) ((δ * c) ^ (-α - η)) (γ ^ i)]
  rw [hdom_eval] at h_enn_le
  calc (∫⁻ p, ENNReal.ofReal (if 0 < p then 1 - cdf (P.map (Z 0)) (θ_i / p) else 0)
        ∂(P.map (P_prod i))).toReal
      ≤ A₀ * (1 - cdf (P.map (Z 0)) x) *
          ((δ * c * r ^ i) ^ (-α + η) * (∫ ω, (Y 0 ω) ^ (α - η) ∂P) ^ i +
            (δ * c * r ^ i) ^ (-α - η) * (∫ ω, (Y 0 ω) ^ (α + η) ∂P) ^ i) +
        (P.map (P_prod i)).real (Set.Ioi (θ_i / T₀)) := h_enn_le
    _ ≤ A₀ * (1 - cdf (P.map (Z 0)) x) * (((δ * c) ^ (-α + η) + (δ * c) ^ (-α - η)) * γ ^ i) +
        (T₀ / (δ * c)) ^ (α + η) * (1 - cdf (P.map (Z 0)) x) * γ ^ i :=
        add_le_add (mul_le_mul_of_nonneg_left hpot_part (by positivity)) hmarkov
    _ = C_δ * (1 - cdf (P.map (Z 0)) x) * γ ^ i := by
        dsimp [C_δ]; ring

end InfiniteTimeHelpers

/-! ### 2. Infinite-Time Ruin Theorems (Theorems 3.2 and 3.B) -/

section InfiniteTimeRuin

/-- General infinite-time ruin probability asymptotic from single-period product tail equivalence
`1 - cdf (P.map (X_0 * Y_0)) ~ B * (1 - cdf (P.map X_0))` (`B > 0`), `E[Y_0^{α + ε}] < ∞`, and
`E[Y_0^α] < 1`, without assuming `IsCondDepWith`. -/
theorem infiniteTimeRuin_of_prod_asymp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ} {α B : ℝ}
    (hX : ∀ k, Measurable (X k)) (hY : ∀ k, Measurable (Y k))
    (h_ind : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    (h_ident : ∀ k, P.map (fun ω ↦ (X k ω, Y k ω)) = P.map (fun ω ↦ (X 0 ω, Y 0 ω)))
    (hYpos : ∀ᵐ ω ∂P, 0 < Y 0 ω) (hα : 0 ≤ α) (hB : 0 < B)
    (hF : Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P.map (X 0)) x) (-α))
    (hXY_asymp : (fun x ↦ 1 - cdf (P.map (fun ω ↦ X 0 ω * Y 0 ω)) x) ~[atTop]
      (fun x ↦ B * (1 - cdf (P.map (X 0)) x)))
    (h_eps : ∃ ε > 0, Integrable (fun ω ↦ (Y 0 ω) ^ (α + ε)) P)
    (h_rho_lt : ∫ ω, (Y 0 ω) ^ α ∂P < 1) :
    (fun x ↦ infiniteTimeRuinProb P X Y x) ~[atTop]
      (fun x ↦ (B / (1 - ∫ ω, (Y 0 ω) ^ α ∂P)) * (1 - cdf (P.map (X 0)) x)) := by
  have _ : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map (Y 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hY 0).aemeasurable).mpr inferInstance
  have hinfF := hasInfiniteRightEndpoint_of_isRegularlyVarying_one_sub hF
  obtain ⟨ε, hε, hY_eps⟩ := h_eps
  let ρ₀ : ℝ := ∫ ω, (Y 0 ω) ^ α ∂P
  have hρ₀_nn : 0 ≤ ρ₀ :=
    integral_nonneg_of_ae (hYpos.mono fun ω hy0 ↦ Real.rpow_nonneg hy0.le α)
  have hρ₀_lt : ρ₀ < 1 := h_rho_lt
  have h1mρ_pos : 0 < 1 - ρ₀ := sub_pos.mpr hρ₀_lt
  have hα_pos : 0 < α := by
    by_contra hle; push Not at hle
    have hα0 : α = 0 := le_antisymm hle hα
    have hρ1 : ρ₀ = 1 := by
      dsimp [ρ₀]; rw [hα0]
      simp [integral_const, Measure.real, measure_univ]
    linarith
  let c_inf : ℝ := B / (1 - ρ₀)
  have hc_inf_pos : 0 < c_inf := div_pos hB h1mρ_pos
  have hLighter : HasLighterTail (cdf (P.map (Y 0))) (cdf (P.map (X 0))) :=
    hasLighterTail_of_rpow_integrable (hX 0).aemeasurable (hY 0).aemeasurable hYpos hα hε hF
      hY_eps
  have hfin_thm := finiteTimeRuin_of_prod_asymp hX hY h_ind h_ident hYpos hα hB hF hLighter
    hXY_asymp (Or.inl ⟨ε, hε, hY_eps⟩)
  -- Choose `η ∈ (0, min (α / 2) ε)` with `E[Y^{α + η}] < 1` and `E[Y^{α - η}] < 1`:
  have hcont_β := rpow_integral_continuousWithinAt (hY 0) hYpos hα_pos hY_eps
  obtain ⟨η, hη_pos, hη_half, hη_eps, hρ_plus, hρ_minus⟩ :
      ∃ η : ℝ, 0 < η ∧ η < α / 2 ∧ η < ε ∧
        ∫ ω, (Y 0 ω) ^ (α + η) ∂P < 1 ∧ ∫ ω, (Y 0 ω) ^ (α - η) ∂P < 1 := by
    have hlim_plus : Tendsto (fun t : ℝ ↦ ∫ ω, (Y 0 ω) ^ (α + t) ∂P) (𝓝[>] 0) (𝓝 ρ₀) := by
      refine hcont_β.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
      · have h0 : Tendsto (fun t : ℝ ↦ α + t) (𝓝 0) (𝓝 (α + 0)) :=
          continuousAt_const.add continuousAt_id
        rw [add_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (lt_min (half_pos hα_pos) hε)] with t ht
        exact ⟨by linarith [ht.1, hα_pos], by linarith [(lt_min_iff.mp ht.2).2]⟩
    have hlim_minus : Tendsto (fun t : ℝ ↦ ∫ ω, (Y 0 ω) ^ (α - t) ∂P) (𝓝[>] 0) (𝓝 ρ₀) := by
      refine hcont_β.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
      · have h0 : Tendsto (fun t : ℝ ↦ α - t) (𝓝 0) (𝓝 (α - 0)) :=
          continuousAt_const.sub continuousAt_id
        rw [sub_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (lt_min (half_pos hα_pos) hε)] with t ht
        exact ⟨by linarith [(lt_min_iff.mp ht.2).1], by linarith [ht.1, hε]⟩
    have hev_all : ∀ᶠ t : ℝ in 𝓝[>] 0,
        t ∈ Set.Ioo (0 : ℝ) (min (α / 2) ε) ∧
          ∫ ω, (Y 0 ω) ^ (α + t) ∂P < 1 ∧ ∫ ω, (Y 0 ω) ^ (α - t) ∂P < 1 :=
      (Filter.eventually_mem_set.mpr (Ioo_mem_nhdsGT (lt_min (half_pos hα_pos) hε))).and
        ((hlim_plus.eventually (Iio_mem_nhds hρ₀_lt)).and
          (hlim_minus.eventually (Iio_mem_nhds hρ₀_lt)))
    obtain ⟨η, hη_mem, hp, hm⟩ := hev_all.exists
    exact ⟨η, hη_mem.1, (lt_min_iff.mp hη_mem.2).1, (lt_min_iff.mp hη_mem.2).2, hp, hm⟩
  have hY_plus : Integrable (fun ω ↦ (Y 0 ω) ^ (α + η)) P :=
    rpow_integrable_of_le (hY 0) hYpos (by linarith) (by linarith) hY_eps
  have hY_minus : Integrable (fun ω ↦ (Y 0 ω) ^ (α - η)) P :=
    rpow_integrable_of_le (hY 0) hYpos (by linarith) (by linarith) hY_eps
  let q : ℝ := max (∫ ω, (Y 0 ω) ^ (α + η) ∂P) (∫ ω, (Y 0 ω) ^ (α - η) ∂P)
  have hq_pos : 0 < q := by
    refine lt_max_of_lt_left ?_
    rw [integral_pos_iff_support_of_nonneg_ae
      (hYpos.mono fun ω hy0 ↦ Real.rpow_nonneg hy0.le _) hY_plus]
    have huniv : Function.support (fun ω ↦ (Y 0 ω) ^ (α + η)) =ᵐ[P] Set.univ := by
      filter_upwards [hYpos] with ω hy0
      simp [(Real.rpow_pos_of_pos hy0 _).ne']
    rw [measure_congr huniv, measure_univ (μ := P)]; exact zero_lt_one
  have hq_lt1 : q < 1 := max_lt hρ_plus hρ_minus
  let r : ℝ := q ^ (1 / (2 * α))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hq_pos _
  have hr_lt1 : r < 1 := Real.rpow_lt_one hq_pos.le hq_lt1 (by positivity)
  let c : ℝ := 1 - r
  have hc_pos : 0 < c := sub_pos.mpr hr_lt1
  let γ : ℝ := max (q / r ^ (α + η)) (q / r ^ (α - η))
  have hγ_pos : 0 < γ := lt_max_of_lt_left (div_pos hq_pos (Real.rpow_pos_of_pos hr_pos _))
  have hγ_lt1 : γ < 1 := by
    refine max_lt ((div_lt_one (Real.rpow_pos_of_pos hr_pos _)).mpr ?_)
      ((div_lt_one (Real.rpow_pos_of_pos hr_pos _)).mpr ?_)
    · dsimp [r]
      rw [← Real.rpow_mul hq_pos.le, one_div_mul_eq_div]
      simpa using Real.rpow_lt_rpow_of_exponent_gt hq_pos hq_lt1
        (show (α + η) / (2 * α) < 1 by rw [div_lt_one (by positivity)]; linarith)
    · dsimp [r]
      rw [← Real.rpow_mul hq_pos.le, one_div_mul_eq_div]
      simpa using Real.rpow_lt_rpow_of_exponent_gt hq_pos hq_lt1
        (show (α - η) / (2 * α) < 1 by rw [div_lt_one (by positivity)]; linarith)
  -- Regular variation of `Z 0 = max (X 0) 0 * Y 0`:
  let Z0 : Ω → ℝ := fun ω ↦ max (X 0 ω) 0 * Y 0 ω
  have hZ0_meas : Measurable Z0 := ((hX 0).max measurable_const).mul (hY 0)
  have _ : IsProbabilityMeasure (P.map Z0) :=
    (Measure.isProbabilityMeasure_map_iff hZ0_meas.aemeasurable).mpr inferInstance
  have hZ0_X_asymp : (fun x ↦ 1 - cdf (P.map Z0) x) ~[atTop]
      (fun x ↦ B * (1 - cdf (P.map (X 0)) x)) :=
    (EventuallyEq.isEquivalent ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦
      posPart_mul_tail_eq (hX 0) (hY 0) hYpos hx)).trans hXY_asymp
  have hFB_rv : Asymptotics.IsRegularlyVarying
      (fun x ↦ B * (1 - cdf (P.map (X 0)) x)) (-α) := by
    refine ⟨(eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ mul_pos hB (hinfF.one_sub_pos x),
      fun d hd ↦ ?_⟩
    simpa only [mul_div_mul_left _ _ hB.ne'] using hF.tendsto_div hd
  have hZ0_rv : Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P.map Z0) x) (-α) :=
    hFB_rv.of_isEquivalent hZ0_X_asymp
  -- Sandwich liminf and limsup of `ψ(x) / (c_inf * (1 - F_X(x)))`:
  refine (Asymptotics.isEquivalent_iff_tendsto_one
    ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦
      (mul_pos hc_inf_pos (hinfF.one_sub_pos x)).ne')).mpr ?_
  refine tendsto_order.mpr ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · -- Lower bound: `ψ_N(x) ≤ ψ(x)` for large `N`:
    have hρ_pow0 : Tendsto (fun N : ℕ ↦ ρ₀ ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀_nn hρ₀_lt
    obtain ⟨N, hN1, hN_u⟩ : ∃ N : ℕ, 1 ≤ N ∧ u < 1 - ρ₀ ^ N := by
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_ge_atTop (1 : ℕ)).and
        (hρ_pow0.eventually (Iio_mem_nhds (sub_pos.mpr hu))))
      exact ⟨N, (hN N le_rfl).1, by linarith [(hN N le_rfl).2]⟩
    have hN_lim := (Asymptotics.isEquivalent_iff_tendsto_one
      ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦
        (mul_pos (mul_pos hB (by
          rw [geomFactorSum_def, ite_eq_right hρ₀_lt.ne]
          exact div_pos (sub_pos.mpr (pow_lt_one₀ hρ₀_nn hρ₀_lt (by omega : N ≠ 0))) h1mρ_pos))
          (hinfF.one_sub_pos x)).ne')).mp
      (hfin_thm N hN1)
    have h_ratio_eq : geomFactorSum ρ₀ N = (1 - ρ₀ ^ N) / (1 - ρ₀) := by
      rw [geomFactorSum_def, ite_eq_right hρ₀_lt.ne]
    have hscaled : Tendsto (fun x ↦ finiteTimeRuinProb P X Y N x /
        (c_inf * (1 - cdf (P.map (X 0)) x))) atTop (𝓝 (1 - ρ₀ ^ N)) := by
      have hmul := hN_lim.mul_const (1 - ρ₀ ^ N)
      rw [one_mul] at hmul
      refine hmul.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ ?_)
      dsimp only [Pi.div_apply, c_inf, ρ₀]
      rw [h_ratio_eq]
      field_simp [hB.ne', h1mρ_pos.ne',
        (sub_pos.mpr (pow_lt_one₀ hρ₀_nn hρ₀_lt (by omega : N ≠ 0))).ne',
        (hinfF.one_sub_pos x).ne']
      ring
    filter_upwards [eventually_gt_atTop (0 : ℝ), hscaled.eventually (Ioi_mem_nhds hN_u)] with x _ hx
    have hmono : finiteTimeRuinProb P X Y N x ≤ infiniteTimeRuinProb P X Y x := by
      rw [finiteTimeRuinProb_def, infiniteTimeRuinProb_def]
      exact measureReal_mono (by rintro ω ⟨k, hk, hxk⟩; exact ⟨k, (Finset.mem_Icc.mp hk).1, hxk⟩)
        (measure_ne_top P _)
    exact hx.trans_le
      (div_le_div_of_nonneg_right hmono (mul_pos hc_inf_pos (hinfF.one_sub_pos x)).le)
  · -- Upper bound: truncate at horizon `N` and sum geometric tail `i ≥ N`:
    obtain ⟨δ, hδ0, hδ_half, hδ_lt⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
        (1 - δ) ^ (-α) < u := by
      have hlim1 : Tendsto (fun δ : ℝ ↦ (1 - δ) ^ (-α)) (𝓝[>] 0) (𝓝 1) := by
        have h1 : Tendsto (fun δ : ℝ ↦ (1 - δ) ^ (-α)) (𝓝 0) (𝓝 ((1 - (0 : ℝ)) ^ (-α))) :=
          (continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num))
        rw [sub_zero, Real.one_rpow] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      obtain ⟨δ, hδ_lt, hδ_mem⟩ := ((hlim1.eventually (Iio_mem_nhds hu)).and
        (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
      exact ⟨δ, hδ_mem.1, hδ_mem.2, hδ_lt⟩
    obtain ⟨C_δ, X₀, hC_pos, hX₀_pos, htail_bnd⟩ := tail_term_potter_bound hX hY h_ind h_ident
      hYpos hα_pos hη_pos hq_pos hr_pos hδ0 hc_pos
      (le_max_left _ _) (le_max_right _ _) hY_plus hY_minus hZ0_rv
    have hγ_sum : Summable (fun i : ℕ ↦ γ ^ i) := summable_geometric_of_lt_one hγ_pos.le hγ_lt1
    have hγ_tail0 : Tendsto (fun N : ℕ ↦ C_δ * (2 * B) * (γ ^ N / (1 - γ))) atTop (𝓝 0) := by
      have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hγ_pos.le hγ_lt1).div_const (1 - γ)
      rw [zero_div] at h0
      simpa using h0.const_mul (C_δ * (2 * B))
    obtain ⟨N, hN1, hN_rem⟩ : ∃ N : ℕ, 1 ≤ N ∧
        C_δ * (2 * B) * (γ ^ N / (1 - γ)) < (c_inf * u - c_inf * (1 - δ) ^ (-α)) / 2 := by
      have hgap : 0 < (c_inf * u - c_inf * (1 - δ) ^ (-α)) / 2 :=
        half_pos (sub_pos.mpr (mul_lt_mul_of_pos_left hδ_lt hc_inf_pos))
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_ge_atTop (1 : ℕ)).and
        (hγ_tail0.eventually (Iio_mem_nhds hgap)))
      exact ⟨N, (hN N le_rfl).1, (hN N le_rfl).2⟩
    have hN_lim := (Asymptotics.isEquivalent_iff_tendsto_one
      ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦
        (mul_pos (mul_pos hB (by
          rw [geomFactorSum_def, ite_eq_right hρ₀_lt.ne]
          exact div_pos (sub_pos.mpr (pow_lt_one₀ hρ₀_nn hρ₀_lt (by omega : N ≠ 0))) h1mρ_pos))
          (hinfF.one_sub_pos x)).ne')).mp
      (hfin_thm N hN1)
    have h_ratio_eq : geomFactorSum ρ₀ N = (1 - ρ₀ ^ N) / (1 - ρ₀) := by
      rw [geomFactorSum_def, ite_eq_right hρ₀_lt.ne]
    have hN_scaled : Tendsto (fun x ↦ finiteTimeRuinProb P X Y N ((1 - δ) * x) /
        (c_inf * (1 - cdf (P.map (X 0)) x))) atTop
        (𝓝 ((1 - ρ₀ ^ N) * (1 - δ) ^ (-α))) := by
      have hq := (hN_lim.comp (tendsto_id.const_mul_atTop (by linarith : 0 < 1 - δ))).mul
        (hF.tendsto_div (by linarith : 0 < 1 - δ))
      have hq2 := hq.const_mul (1 - ρ₀ ^ N)
      rw [one_mul] at hq2
      refine hq2.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ ?_)
      dsimp only [Function.comp_apply, id_eq, Pi.mul_apply, Pi.div_apply, c_inf, ρ₀]
      rw [h_ratio_eq]
      field_simp [hB.ne', h1mρ_pos.ne',
        (sub_pos.mpr (pow_lt_one₀ hρ₀_nn hρ₀_lt (by omega : N ≠ 0))).ne',
        (hinfF.one_sub_pos ((1 - δ) * x)).ne', (hinfF.one_sub_pos x).ne']
      ring
    have hZ0_ratio := (Asymptotics.isEquivalent_iff_tendsto_one
      ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦
        (mul_pos hB (hinfF.one_sub_pos x)).ne')).mp hZ0_X_asymp
    have hYpos_all : ∀ᵐ ω ∂P, ∀ k, 0 < Y k ω := ae_all_iff.mpr fun k ↦
      (ident_pair_transfer (s := fun _ ↦ 1) (α := α) (hX 0) (hY 0) (hX k) (hY k)
        (h_ident k)).2.2.1 hYpos
    have h_lim_lt : (1 - ρ₀ ^ N) * (1 - δ) ^ (-α) < (u + (1 - δ) ^ (-α)) / 2 := by
      have h1 : (1 - ρ₀ ^ N) * (1 - δ) ^ (-α) ≤ (1 - δ) ^ (-α) :=
        mul_le_of_le_one_left (Real.rpow_nonneg (by linarith) _) (by linarith [pow_nonneg hρ₀_nn N])
      linarith [show (1 - δ) ^ (-α) < u from hδ_lt]
    filter_upwards [eventually_ge_atTop X₀,
      hN_scaled.eventually (Iio_mem_nhds h_lim_lt),
      hZ0_ratio.eventually (Iio_mem_nhds one_lt_two)] with x hxX₀ hxN hxZ0
    have hx_pos : 0 < x := hX₀_pos.trans_le hxX₀
    have hZ0_le2 : 1 - cdf (P.map Z0) x ≤ (2 * B) * (1 - cdf (P.map (X 0)) x) := by
      dsimp only [Pi.div_apply] at hxZ0
      have hmul := (div_lt_iff₀ (mul_pos hB (hinfF.one_sub_pos x))).mp hxZ0
      linarith
    let E_tail : ℕ → Set Ω := fun m ↦
      {ω | δ * c * r ^ (N + m) * x <
        max (X (N + m) ω) 0 * ∏ j ∈ Finset.range (N + m + 1), Y j ω}
    have hae_cover : ∀ᵐ ω ∂P, (∃ k ≥ 1, x < discountedLossSum X Y k ω) →
        (∃ k ∈ Finset.Icc 1 N, (1 - δ) * x < discountedLossSum X Y k ω) ∨
          (∃ m : ℕ, ω ∈ E_tail m) := by
      filter_upwards [hYpos_all] with ω hy ⟨k, hk1, hxk⟩
      by_cases hkn : k ≤ N
      · exact Or.inl ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkn⟩,
          lt_of_le_of_lt (mul_le_of_le_one_left hx_pos.le (by linarith)) hxk⟩
      · push Not at hkn
        by_contra hnot; push Not at hnot
        have hSN_le : discountedLossSum X Y N ω ≤ (1 - δ) * x :=
          not_lt.mp (not_lt.mpr (hnot.1 N (Finset.mem_Icc.mpr ⟨hN1, le_rfl⟩)))
        have hsum_tail : ∑ i ∈ Finset.Ico N k,
            X i ω * ∏ j ∈ Finset.range (i + 1), Y j ω ≤ δ * x := by
          have hterm_le : ∀ i ∈ Finset.Ico N k,
              X i ω * ∏ j ∈ Finset.range (i + 1), Y j ω ≤ δ * c * r ^ i * x := by
            intro i hi
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Ico.mp hi).1
            have hm_le : max (X (N + m) ω) 0 * ∏ j ∈ Finset.range (N + m + 1), Y j ω ≤
                δ * c * r ^ (N + m) * x := not_lt.mp (hnot.2 m)
            exact (mul_le_mul_of_nonneg_right (le_max_left _ _)
              (Finset.prod_nonneg fun j _ ↦ (hy j).le)).trans hm_le
          have hgeom_sum : ∑ i ∈ Finset.Ico N k, δ * c * r ^ i * x ≤ δ * x := by
            have h1 : ∑ i ∈ Finset.Ico N k, δ * c * r ^ i * x =
                (δ * x) * (c * ∑ i ∈ Finset.Ico N k, r ^ i) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
            rw [h1]
            refine mul_le_of_le_one_right (by positivity) ?_
            have h_shift : ∑ i ∈ Finset.Ico N k, r ^ i =
                r ^ N * ∑ m ∈ Finset.range (k - N), r ^ m := by
              rw [show Finset.Ico N k = Finset.Ico (0 + N) ((k - N) + N) by
                rw [zero_add, Nat.sub_add_cancel hkn.le],
                ← Finset.sum_Ico_add (fun i ↦ r ^ i) 0 (k - N) N,
                Finset.range_eq_Ico, Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [add_comm, pow_add]; ring
            rw [h_shift]
            have h_geom : c * ∑ m ∈ Finset.range (k - N), r ^ m = 1 - r ^ (k - N) := by
              rw [geom_sum_eq hr_lt1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
              dsimp [c]; field_simp [hc_pos.ne']
            calc c * (r ^ N * ∑ m ∈ Finset.range (k - N), r ^ m)
                = r ^ N * (c * ∑ m ∈ Finset.range (k - N), r ^ m) := by ring
              _ = r ^ N * (1 - r ^ (k - N)) := by rw [h_geom]
              _ ≤ 1 * 1 := mul_le_mul (pow_le_one₀ hr_pos.le hr_lt1.le)
                  (sub_le_self _ (pow_nonneg hr_pos.le (k - N)))
                  (sub_nonneg.mpr (pow_le_one₀ hr_pos.le hr_lt1.le)) zero_le_one
              _ = 1 := mul_one 1
          exact (Finset.sum_le_sum hterm_le).trans hgeom_sum
        have hSk_eq : discountedLossSum X Y k ω = discountedLossSum X Y N ω +
            ∑ i ∈ Finset.Ico N k, X i ω * ∏ j ∈ Finset.range (i + 1), Y j ω := by
          rw [discountedLossSum_def, discountedLossSum_def]
          rw [← Finset.sum_range_add_sum_Ico _ hkn.le]
        linarith
    have h_rem_nn : 0 ≤ C_δ * (2 * B) * (γ ^ N / (1 - γ)) * (1 - cdf (P.map (X 0)) x) :=
      mul_nonneg
        (mul_nonneg (mul_nonneg hC_pos.le (by positivity))
          (div_nonneg (pow_nonneg hγ_pos.le _) (sub_nonneg.mpr hγ_lt1.le)))
        (hinfF.one_sub_pos x).le
    have h_enn_tail : P (⋃ m : ℕ, E_tail m) ≤
        ENNReal.ofReal (C_δ * (2 * B) * (γ ^ N / (1 - γ)) * (1 - cdf (P.map (X 0)) x)) := by
      have hterm_enn : ∀ m : ℕ, P (E_tail m) ≤
          ENNReal.ofReal ((C_δ * (2 * B) * (1 - cdf (P.map (X 0)) x)) * γ ^ (N + m)) := by
        intro m
        have hrb : P.real (E_tail m) ≤
            (C_δ * (2 * B) * (1 - cdf (P.map (X 0)) x)) * γ ^ (N + m) :=
          (htail_bnd (N + m) x hxX₀).trans ?_
        · rw [← ENNReal.ofReal_toReal (measure_ne_top P (E_tail m)), ← measureReal_def]
          exact ENNReal.ofReal_le_ofReal hrb
        · calc C_δ * (1 - cdf (P.map Z0) x) * γ ^ (N + m)
              ≤ C_δ * ((2 * B) * (1 - cdf (P.map (X 0)) x)) * γ ^ (N + m) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ0_le2 hC_pos.le)
                  (pow_nonneg hγ_pos.le _)
            _ = (C_δ * (2 * B) * (1 - cdf (P.map (X 0)) x)) * γ ^ (N + m) := by ring
      have hsum_able : Summable (fun m : ℕ ↦
          (C_δ * (2 * B) * (1 - cdf (P.map (X 0)) x)) * γ ^ (N + m)) := by
        have h1 : (fun m : ℕ ↦
            (C_δ * (2 * B) * (1 - cdf (P.map (X 0)) x)) * γ ^ (N + m)) =
            (fun m : ℕ ↦ (C_δ * (2 * B) * (1 - cdf (P.map (X 0)) x) * γ ^ N) * γ ^ m) := by
          ext m; rw [pow_add]; ring
        rw [h1]
        exact hγ_sum.mul_left _
      have htsum_eq : ∑' m : ℕ,
          (C_δ * (2 * B) * (1 - cdf (P.map (X 0)) x)) * γ ^ (N + m) =
          C_δ * (2 * B) * (γ ^ N / (1 - γ)) * (1 - cdf (P.map (X 0)) x) := by
        have h1 : (fun m : ℕ ↦
            (C_δ * (2 * B) * (1 - cdf (P.map (X 0)) x)) * γ ^ (N + m)) =
            (fun m : ℕ ↦ (C_δ * (2 * B) * (1 - cdf (P.map (X 0)) x) * γ ^ N) * γ ^ m) := by
          ext m; rw [pow_add]; ring
        rw [h1, tsum_mul_left, tsum_geometric_of_lt_one hγ_pos.le hγ_lt1]
        ring
      calc P (⋃ m : ℕ, E_tail m)
          ≤ ∑' m : ℕ, P (E_tail m) := measure_iUnion_le _
        _ ≤ ∑' m : ℕ, ENNReal.ofReal
              ((C_δ * (2 * B) * (1 - cdf (P.map (X 0)) x)) * γ ^ (N + m)) :=
            tsum_le_tsum hterm_enn
        _ = ENNReal.ofReal (∑' m : ℕ,
              (C_δ * (2 * B) * (1 - cdf (P.map (X 0)) x)) * γ ^ (N + m)) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg
              (mul_nonneg (mul_nonneg hC_pos.le (by positivity)) (hinfF.one_sub_pos x).le)
              (pow_nonneg hγ_pos.le _)) hsum_able).symm
        _ = ENNReal.ofReal (C_δ * (2 * B) * (γ ^ N / (1 - γ)) *
              (1 - cdf (P.map (X 0)) x)) := by rw [htsum_eq]
    have hψ_le : infiniteTimeRuinProb P X Y x ≤ finiteTimeRuinProb P X Y N ((1 - δ) * x) +
        C_δ * (2 * B) * (γ ^ N / (1 - γ)) * (1 - cdf (P.map (X 0)) x) := by
      have h_sub_enn : P {ω | ∃ k ≥ 1, x < discountedLossSum X Y k ω} ≤
          P ({ω | ∃ k ∈ Finset.Icc 1 N, (1 - δ) * x < discountedLossSum X Y k ω} ∪
            ⋃ m : ℕ, E_tail m) := by
        refine measure_mono_ae ?_
        filter_upwards [hae_cover] with ω hω h1
        rcases hω h1 with h2 | ⟨m, hm⟩
        · exact Or.inl h2
        · exact Or.inr (Set.mem_iUnion.mpr ⟨m, hm⟩)
      have h_real_le : infiniteTimeRuinProb P X Y x ≤
          finiteTimeRuinProb P X Y N ((1 - δ) * x) + (P (⋃ m : ℕ, E_tail m)).toReal := by
        rw [infiniteTimeRuinProb_def, finiteTimeRuinProb_def]
        dsimp only [Measure.real]
        calc (P {ω | ∃ k ≥ 1, x < discountedLossSum X Y k ω}).toReal
            ≤ (P ({ω | ∃ k ∈ Finset.Icc 1 N, (1 - δ) * x < discountedLossSum X Y k ω} ∪
                ⋃ m : ℕ, E_tail m)).toReal :=
              ENNReal.toReal_mono (measure_ne_top P _) h_sub_enn
          _ ≤ (P {ω | ∃ k ∈ Finset.Icc 1 N, (1 - δ) * x < discountedLossSum X Y k ω} +
                P (⋃ m : ℕ, E_tail m)).toReal :=
              ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top P _, measure_ne_top P _⟩)
                (measure_union_le _ _)
          _ = (P {ω | ∃ k ∈ Finset.Icc 1 N, (1 - δ) * x < discountedLossSum X Y k ω}).toReal +
                (P (⋃ m : ℕ, E_tail m)).toReal :=
              ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)
      have h_tail_toReal : (P (⋃ m : ℕ, E_tail m)).toReal ≤
          C_δ * (2 * B) * (γ ^ N / (1 - γ)) * (1 - cdf (P.map (X 0)) x) := by
        calc (P (⋃ m : ℕ, E_tail m)).toReal
            ≤ (ENNReal.ofReal (C_δ * (2 * B) *
                (γ ^ N / (1 - γ)) * (1 - cdf (P.map (X 0)) x))).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top h_enn_tail
          _ = C_δ * (2 * B) * (γ ^ N / (1 - γ)) * (1 - cdf (P.map (X 0)) x) :=
              ENNReal.toReal_ofReal h_rem_nn
      linarith
    dsimp only [Pi.div_apply]
    rw [div_lt_iff₀ (mul_pos hc_inf_pos (hinfF.one_sub_pos x))]
    have hxN_mul := (div_lt_iff₀ (mul_pos hc_inf_pos (hinfF.one_sub_pos x))).mp hxN
    have hrem_mul : C_δ * (2 * B) * (γ ^ N / (1 - γ)) * (1 - cdf (P.map (X 0)) x) ≤
        ((c_inf * u - c_inf * (1 - δ) ^ (-α)) / 2) * (1 - cdf (P.map (X 0)) x) :=
      mul_le_mul_of_nonneg_right hN_rem.le (hinfF.one_sub_pos x).le
    nlinarith

/-- **Repaired Theorem 3.2**: in the discrete-time risk model with i.i.d. conditionally dependent
`(X_k, Y_k)` (`k ≥ 0`), under unweighted moment integrability `E[Y^{α + ε}] < ∞` and `E[Y^α] < 1`,
the infinite-time ruin probability satisfies `ψ(x) ~ (E[Y^α s(Y)] / (1 - E Y^α)) (1 - F(x))`. -/
theorem thm3_2_infiniteTimeRuin_cd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ} {s : ℝ → ℝ} {α : ℝ}
    (hX : ∀ k, Measurable (X k)) (hY : ∀ k, Measurable (Y k))
    (h_ind : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    (h_ident : ∀ k, P.map (fun ω ↦ (X k ω, Y k ω)) = P.map (fun ω ↦ (X 0 ω, Y 0 ω)))
    (hYpos : ∀ᵐ ω ∂P, 0 < Y 0 ω) (hα : 0 ≤ α)
    (hCD : IsCondDepWith P (X 0) (Y 0) s)
    (hF : Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P.map (X 0)) x) (-α))
    (hLighter : HasLighterTail (cdf (P.map (Y 0))) (cdf (P.map (X 0))))
    (h_eps : ∃ ε > 0, Integrable (fun ω ↦ (Y 0 ω) ^ (α + ε)) P)
    (h_rho_lt : ∫ ω, (Y 0 ω) ^ α ∂P < 1) :
    (fun x ↦ infiniteTimeRuinProb P X Y x) ~[atTop]
      (fun x ↦ ((∫ ω, (Y 0 ω) ^ α * s (Y 0 ω) ∂P) / (1 - ∫ ω, (Y 0 ω) ^ α ∂P)) *
        (1 - cdf (P.map (X 0)) x)) := by
  obtain ⟨ε, hε, hY_eps⟩ := h_eps
  obtain ⟨Cs, _, hCs⟩ := rem2_1_moment_bound_of_isCondDepWith (hY 0) hYpos hCD
  obtain ⟨hEs_pos, _, hXY_asymp⟩ := thm2_1_breiman_cd (hX 0) (hY 0) hYpos hα hCD hF hLighter
    (Or.inl ⟨ε, hε, (hCs (α + ε) hY_eps).1⟩)
  exact infiniteTimeRuin_of_prod_asymp hX hY h_ind h_ident hYpos hα hEs_pos hF hXY_asymp
    ⟨ε, hε, hY_eps⟩ h_rho_lt

/-- **Counterexample 1 to unamended Theorem 3.2 (`main.tex`, lines 968–978, `s`-weighted moment
insufficiency)**: there exist i.i.d. random vectors `(X_k, Y_k)` (`k ≥ 0`) satisfying every
hypothesis of Theorem 2.1 Case (i) with `α = 1` (`IsCondDepWith P (X 0) (Y 0) s`, `1 - F ∈ R_{-1}`,
`HasLighterTail G F`, and `E[Y_0^{1 + 1/2} s(Y_0)] < ∞`) such that
`infiniteTimeRuinProb P X Y x / (1 - cdf (P.map (X 0)) x) → +∞` as `x → +∞` (refuting Equation
3.7 for every constant `C : ℝ`). -/
theorem thm3_2_unamended_moment_counterexample :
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
      Tendsto (fun x ↦ infiniteTimeRuinProb P X Y x / (1 - cdf (P.map (X 0)) x))
        atTop atTop ∧
      (∀ C : ℝ, ¬ ((fun x ↦ infiniteTimeRuinProb P X Y x) ~[atTop]
        (fun x ↦ C * (1 - cdf (P.map (X 0)) x)))) := by
  obtain ⟨P, X, Y, s, hP, hX, hY, hind, hident, hYpos, hCD, hF, hLgt, hint, hnot_int,
    htend_n, _⟩ := thm3_1_unamended_counterexample
  have _ : IsProbabilityMeasure P := hP
  have _ : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).mpr inferInstance
  have hinfF := hasInfiniteRightEndpoint_of_isRegularlyVarying_one_sub hF
  have htend_inf : Tendsto (fun x ↦ infiniteTimeRuinProb P X Y x / (1 - cdf (P.map (X 0)) x))
      atTop atTop := by
    refine tendsto_atTop_mono (fun x ↦ ?_) (htend_n 2 le_rfl)
    refine div_le_div_of_nonneg_right ?_ (hinfF.one_sub_pos x).le
    rw [finiteTimeRuinProb_def, infiniteTimeRuinProb_def]
    exact measureReal_mono (fun ω ⟨k, hk, hxk⟩ ↦ ⟨k, (Finset.mem_Icc.mp hk).1, hxk⟩)
      (measure_ne_top P _)
  refine ⟨P, X, Y, s, hP, hX, hY, hind, hident, hYpos, hCD, hF, hLgt, hint, hnot_int,
    htend_inf, fun C h_eq ↦ ?_⟩
  have hlo := Asymptotics.IsLittleO.def h_eq (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨x, hx_lo, hx_big⟩ :=
    (hlo.and (htend_inf.eventually_gt_atTop ((3 / 2) * |C| + 1))).exists
  have hsurv_pos : 0 < 1 - cdf (P.map (X 0)) x := hinfF.one_sub_pos x
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hsurv_pos] at hx_lo
  have hle1 : infiniteTimeRuinProb P X Y x - C * (1 - cdf (P.map (X 0)) x) ≤
      (1 / 2) * (|C| * (1 - cdf (P.map (X 0)) x)) := (le_abs_self _).trans hx_lo
  have hle2 : C * (1 - cdf (P.map (X 0)) x) ≤ |C| * (1 - cdf (P.map (X 0)) x) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) hsurv_pos.le
  have hdiv_le : infiniteTimeRuinProb P X Y x / (1 - cdf (P.map (X 0)) x) ≤ (3 / 2) * |C| :=
    (div_le_iff₀ hsurv_pos).mpr (by linarith)
  linarith

/-- **Counterexample 2 to unamended Theorem 3.2 (`main.tex`, lines 968–978, necessity of
`E[Y^α] < 1`)**: for i.i.d. `X_k ~ paretoMeasure 1 1` independent of `Y_k = 2` (`α = 1`,
`s ≡ 1`), `(X_k, Y_k)` satisfies `IsCondDepWith P (X 0) (Y 0) (fun _ ↦ 1)`, `IsBivariateSarmanov`
(with `θ = 0`), `1 - F ∈ R_{-1}`, `HasLighterTail G F`, and `E[Y_0^{1 + 1}] < ∞`, yet
`E[Y_0^1] = 2 ≥ 1` and `infiniteTimeRuinProb P X Y x = 1` for every `x : ℝ` (so Equation 3.7 fails
for every constant `C : ℝ`). -/
theorem thm3_2_unamended_rho_ge_one_counterexample :
    ∃ (P : Measure (ℕ → ℝ × ℝ)) (X Y : ℕ → (ℕ → ℝ × ℝ) → ℝ),
      IsProbabilityMeasure P ∧
      (∀ k, Measurable (X k)) ∧
      (∀ k, Measurable (Y k)) ∧
      iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P ∧
      (∀ k, P.map (fun ω ↦ (X k ω, Y k ω)) = P.map (fun ω ↦ (X 0 ω, Y 0 ω))) ∧
      (∀ᵐ ω ∂P, 0 < Y 0 ω) ∧
      IsBivariateSarmanov P (X 0) (Y 0) 0 (fun _ ↦ 0) (fun _ ↦ 0) ∧
      IsCondDepWith P (X 0) (Y 0) (fun _ ↦ 1) ∧
      Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P.map (X 0)) x) (-1) ∧
      HasLighterTail (cdf (P.map (Y 0))) (cdf (P.map (X 0))) ∧
      Integrable (fun ω ↦ (Y 0 ω) ^ ((1 : ℝ) + 1)) P ∧
      ∫ ω, (Y 0 ω) ^ (1 : ℝ) ∂P = 2 ∧
      (∀ x : ℝ, infiniteTimeRuinProb P X Y x = 1) ∧
      (∀ x ≥ (1 : ℝ), ∀ n : ℕ, ⌈x⌉₊ + 1 ≤ n → finiteTimeRuinProb P X Y n x = 1) ∧
      (∀ C : ℝ, ¬ ((fun x ↦ infiniteTimeRuinProb P X Y x) ~[atTop]
        (fun x ↦ C * (1 - cdf (P.map (X 0)) x)))) := by
  let μ : Measure ℝ := paretoMeasure (1 : ℝ) 1
  let ν : Measure ℝ := Measure.dirac (2 : ℝ)
  have hμ_prob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_one
  have hν_prob : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  let P₀ : Measure (ℝ × ℝ) := sarmanovMeasure μ ν 0 (fun _ ↦ 0) (fun _ ↦ 0)
  have hν_pos : ∀ᵐ y ∂ν, (0 : ℝ) < y := by
    rw [ae_dirac_iff measurableSet_Ioi]; norm_num
  have hsupp0 : ∀ x ∈ realSupport μ, ∀ y ∈ ProbabilityTheory.posSupport ν,
      0 ≤ 1 + (0 : ℝ) * (0 : ℝ) * (0 : ℝ) := fun _ _ _ _ ↦ by norm_num
  have hP₀_prob : IsProbabilityMeasure P₀ :=
    sarmanovMeasure_isProbabilityMeasure μ ν 0 (integrable_zero _ _ _) (integrable_zero _ _ _)
      (integral_zero ℝ ℝ) hν_pos hsupp0
  have hS₀ : IsBivariateSarmanov P₀ Prod.fst Prod.snd 0 (fun _ ↦ 0) (fun _ ↦ 0) :=
    isBivariateSarmanov_sarmanovMeasure μ ν 0 measurable_const measurable_const
      (integrable_zero _ _ _) (integrable_zero _ _ _) (integral_zero ℝ ℝ) (integral_zero ℝ ℝ)
      hν_pos hsupp0
  have hfst : P₀.map Prod.fst = μ :=
    sarmanovMeasure_fst μ ν 0 (integrable_zero _ _ _) (integrable_zero _ _ _) (integral_zero ℝ ℝ)
      hν_pos hsupp0
  have hsnd : P₀.map Prod.snd = ν :=
    sarmanovMeasure_snd μ ν 0 (integrable_zero _ _ _) (integrable_zero _ _ _) (integral_zero ℝ ℝ)
      hν_pos hsupp0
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
  have hmapX0 : P.map (X 0) = μ := by
    change P.map (Prod.fst ∘ (fun ω ↦ (X 0 ω, Y 0 ω))) = μ
    rw [← Measure.map_map measurable_fst ((hX_meas 0).prodMk (hY_meas 0)), heval 0, hfst]
  have hmapY0 : P.map (Y 0) = ν := by
    change P.map (Prod.snd ∘ (fun ω ↦ (X 0 ω, Y 0 ω))) = ν
    rw [← Measure.map_map measurable_snd ((hX_meas 0).prodMk (hY_meas 0)), heval 0, hsnd]
  have hae_k : ∀ k : ℕ, ∀ᵐ ω ∂P, (1 : ℝ) ≤ X k ω ∧ Y k ω = 2 := fun k ↦ by
    have hP₀_ae : ∀ᵐ p ∂P₀, (1 : ℝ) ≤ p.1 ∧ p.2 = 2 :=
      ((ae_map_iff measurable_fst.aemeasurable measurableSet_Ici).mp
        (hfst ▸ TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 1)).and
        ((ae_map_iff measurable_snd.aemeasurable (measurableSet_singleton 2)).mp
          (hsnd ▸ ((ae_dirac_iff (measurableSet_singleton 2)).mpr rfl)))
    have hm : MeasurableSet {p : ℝ × ℝ | (1 : ℝ) ≤ p.1 ∧ p.2 = 2} :=
      (measurableSet_le measurable_const measurable_fst).inter
        ((measurableSet_singleton 2).preimage measurable_snd)
    exact (ae_map_iff ((hX_meas k).prodMk (hY_meas k)).aemeasurable hm).mp ((heval k) ▸ hP₀_ae)
  have hae_all : ∀ᵐ ω ∂P, ∀ k : ℕ, (1 : ℝ) ≤ X k ω ∧ Y k ω = 2 := ae_all_iff.mpr hae_k
  have hYpos : ∀ᵐ ω ∂P, 0 < Y 0 ω :=
    (hae_k 0).mono fun _ h ↦ by linarith [h.2]
  have hS : IsBivariateSarmanov P (X 0) (Y 0) 0 (fun _ ↦ 0) (fun _ ↦ 0) := by
    rw [isBivariateSarmanov_iff]
    refine ⟨(hX_meas 0).aemeasurable, (hY_meas 0).aemeasurable, measurable_const,
      measurable_const, integrable_zero _ _ _, integrable_zero _ _ _, integral_zero ℝ ℝ,
      integral_zero ℝ ℝ, fun _ _ _ _ ↦ by norm_num, fun x y ↦ ?_⟩
    have hset : {ω | X 0 ω ≤ x ∧ Y 0 ω ≤ y} =
        (fun ω ↦ (X 0 ω, Y 0 ω)) ⁻¹' {p : ℝ × ℝ | p.1 ≤ x ∧ p.2 ≤ y} := rfl
    have hm : MeasurableSet {p : ℝ × ℝ | p.1 ≤ x ∧ p.2 ≤ y} :=
      (measurableSet_Iic.preimage measurable_fst).inter
        (measurableSet_Iic.preimage measurable_snd)
    rw [hset, ← map_measureReal_apply ((hX_meas 0).prodMk (hY_meas 0)) hm, heval 0,
      hmapX0, hmapY0]
    have h0 := hS₀.jointCdf_eq x y
    rw [hfst, hsnd] at h0
    exact h0
  have hinfF : HasInfiniteRightEndpoint (cdf (P.map (X 0))) := by
    rw [hmapX0]; exact hasInfiniteRightEndpoint_cdf_paretoMeasure zero_lt_one zero_lt_one
  have hCD : IsCondDepWith P (X 0) (Y 0) (fun _ ↦ 1) := by
    have hCD' := prop2_1_sarmanov_isCondDepWith hS hYpos hinfF tendsto_const_nhds
      continuousOn_const ⟨1, zero_lt_one, fun _ _ ↦ by norm_num⟩
    refine hCD'.congr_rightPosSupport measurable_const (fun _ _ ↦ zero_lt_one) fun y hy ↦ ?_
    rw [extendSupport_of_mem hy]; norm_num
  have hsurv_μ : ∀ {x : ℝ}, 1 ≤ x → 1 - cdf μ x = x⁻¹ := fun {x} hx ↦ by
    dsimp only [μ]
    rw [TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one zero_lt_one x,
      ite_eq_right (not_lt.mpr hx), Real.rpow_one, one_div, sub_sub_cancel]
  have hF_rv : Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P.map (X 0)) x) (-1) := by
    rw [hmapX0]
    have hinf_μ : HasInfiniteRightEndpoint (cdf μ) :=
      hasInfiniteRightEndpoint_cdf_paretoMeasure zero_lt_one zero_lt_one
    refine Asymptotics.isRegularlyVarying_iff.mpr
      ⟨Eventually.of_forall hinf_μ.one_sub_pos, fun c hc ↦ tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop (max 1 (1 / c))] with x hx
    have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
    have hcx1 : 1 ≤ c * x := mul_comm x c ▸ (div_le_iff₀ hc).mp ((le_max_right _ _).trans hx)
    have hx_pos : 0 < x := zero_lt_one.trans_le hx1
    rw [hsurv_μ hcx1, hsurv_μ hx1, mul_inv, Real.rpow_neg_one]
    field_simp [hc.ne', hx_pos.ne']
  have hLighter : HasLighterTail (cdf (P.map (Y 0))) (cdf (P.map (X 0))) := by
    refine hasLighterTail_iff.mpr ⟨Eventually.of_forall hinfF.one_sub_pos,
      tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx2
    have hG0 : 1 - cdf (P.map (Y 0)) x = 0 := by
      have _ : IsProbabilityMeasure (P.map (Y 0)) :=
        (Measure.isProbabilityMeasure_map_iff (hY_meas 0).aemeasurable).mpr inferInstance
      rw [← Measure.measureReal_Ioi_eq_one_sub_cdf, hmapY0]
      dsimp only [ν]
      rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ioi,
        Set.indicator_of_notMem (by simp [hx2]), ENNReal.toReal_zero]
    rw [hG0, zero_div]
  have hint_2 : Integrable (fun ω ↦ (Y 0 ω) ^ ((1 : ℝ) + 1)) P :=
    (integrable_const (4 : ℝ)).congr ((hae_k 0).mono fun ω hω ↦ by
      dsimp only; rw [hω.2]; norm_num)
  have hmean_2 : ∫ ω, (Y 0 ω) ^ (1 : ℝ) ∂P = 2 := by
    have hae2 : (fun ω ↦ (Y 0 ω) ^ (1 : ℝ)) =ᵐ[P] fun _ ↦ (2 : ℝ) :=
      (hae_k 0).mono fun ω hω ↦ by dsimp only; rw [hω.2, Real.rpow_one]
    rw [integral_congr_ae hae2, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hfin_eq1 : ∀ x ≥ (1 : ℝ), ∀ n : ℕ, ⌈x⌉₊ + 1 ≤ n → finiteTimeRuinProb P X Y n x = 1 := by
    intro x hx1 n hn
    have hn1 : 1 ≤ n := by omega
    have hae_univ : ({ω | ∃ k ∈ Finset.Icc 1 n, x < discountedLossSum X Y k ω} : Set _) =ᵐ[P]
        Set.univ := by
      filter_upwards [hae_all] with ω hω
      simp only [Set.mem_univ, iff_true]
      refine ⟨n, Finset.mem_Icc.mpr ⟨hn1, le_rfl⟩, ?_⟩
      have hterm_ge2 : ∀ i ∈ Finset.range n,
          (2 : ℝ) ≤ X i ω * ∏ j ∈ Finset.range (i + 1), Y j ω := fun i _ ↦ by
        have hprod : ∏ j ∈ Finset.range (i + 1), Y j ω = (2 : ℝ) ^ (i + 1) := by
          rw [Finset.prod_congr rfl fun j _ ↦ (hω j).2, Finset.prod_const, Finset.card_range]
        have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (i + 1) := by
          simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_pos i)
        rw [hprod]
        nlinarith [(hω i).1]
      have hsum_ge : (2 : ℝ) * (n : ℝ) ≤ discountedLossSum X Y n ω := by
        rw [discountedLossSum_def]
        calc (2 : ℝ) * (n : ℝ) = ∑ _ ∈ Finset.range n, (2 : ℝ) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ i ∈ Finset.range n, X i ω * ∏ j ∈ Finset.range (i + 1), Y j ω :=
              Finset.sum_le_sum hterm_ge2
      have hceil : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
      have hn_cast : (⌈x⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    rw [finiteTimeRuinProb_def, measureReal_congr hae_univ, probReal_univ]
  have hinf_eq1 : ∀ x : ℝ, infiniteTimeRuinProb P X Y x = 1 := fun x ↦ by
    let x' := max x 1
    let n := ⌈x'⌉₊ + 1
    have hge : 1 ≤ finiteTimeRuinProb P X Y n x' := (hfin_eq1 x' (le_max_right _ _) n le_rfl).ge
    have hle1 : finiteTimeRuinProb P X Y n x' ≤ infiniteTimeRuinProb P X Y x := by
      rw [finiteTimeRuinProb_def, infiniteTimeRuinProb_def]
      exact measureReal_mono (fun ω ⟨k, hk, hxk⟩ ↦
        ⟨k, (Finset.mem_Icc.mp hk).1, (le_max_left x 1).trans_lt hxk⟩) (measure_ne_top P _)
    exact le_antisymm (by rw [infiniteTimeRuinProb_def]; exact measureReal_le_one) (hge.trans hle1)
  refine ⟨P, X, Y, inferInstance, hX_meas, hY_meas, h_ind, h_ident, hYpos, hS, hCD, hF_rv,
    hLighter, hint_2, hmean_2, hinf_eq1, hfin_eq1, fun C h_eq ↦ ?_⟩
  have hlo := Asymptotics.IsLittleO.def h_eq (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨x, hx1, hx_lo⟩ := ((eventually_ge_atTop (max 1 ((3 / 2) * |C| + 1))).and hlo).exists
  have hx_ge1 : 1 ≤ x := (le_max_left _ _).trans hx1
  have hx_big : (3 / 2) * |C| + 1 ≤ x := (le_max_right _ _).trans hx1
  have hsurv_x : 1 - cdf (P.map (X 0)) x = x⁻¹ := by rw [hmapX0]; exact hsurv_μ hx_ge1
  have hx_pos : 0 < x := zero_lt_one.trans_le hx_ge1
  dsimp only [Pi.sub_apply] at hx_lo
  rw [hinf_eq1 x, hsurv_x, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_pos (inv_pos.mpr hx_pos)] at hx_lo
  have hle1 : 1 - C * x⁻¹ ≤ (1 / 2) * (|C| * x⁻¹) := (le_abs_self _).trans hx_lo
  have hle2 : C * x⁻¹ ≤ |C| * x⁻¹ := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have hle3 : 1 ≤ ((3 / 2) * |C|) * x⁻¹ := by linarith
  have hmul := mul_le_mul_of_nonneg_right hle3 hx_pos.le
  rw [one_mul, mul_assoc, inv_mul_cancel₀ hx_pos.ne', mul_one] at hmul
  linarith

end InfiniteTimeRuin

end Papers.arxiv_2404_17404

end

end
