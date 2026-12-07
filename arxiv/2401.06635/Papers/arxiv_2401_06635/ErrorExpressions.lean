module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arieh Iserles, Karolina Kropielnicka, "An
   elementary approach to splittings of unbounded operators", arXiv:2401.06635v1,
   https://arxiv.org/abs/2401.06635v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06635.DuhamelCalculus

/-!
# Nested Integral Error Representations for Operator Splittings

Explicit nested Duhamel integral representations for the Lie--Trotter, palindromic
Lie--Trotter, and Strang splitting errors of strongly continuous semigroups on a real Banach
space, separating leading-order commutator terms from higher-order remainder integrals.

## Main declarations

* `Papers.arxiv_2401_06635.lieTrotterError_eq_double_integral`: double-integral Duhamel
  representation of `E_LT(A, B; t) u₀` in terms of `[A, B]`.
* `Papers.arxiv_2401_06635.lieTrotterError_eq_first_second_order`: decomposition of
  `E_LT(A, B; t) u₀` into its leading `O(t^2)` commutator integral and `O(t^3)` remainder.
* `Papers.arxiv_2401_06635.palindromicLieTrotterError_eq_double_integral`: midpoint-averaged
  integral representation of `E_PLT(A, B; t) u₀`.
* `Papers.arxiv_2401_06635.commutedSemigroup_diff_eq_integral`,
  `Papers.arxiv_2401_06635.palindromicLieTrotterError_eq_expanded_integral`: Duhamel expansion of
  `R_{[A, B]}(τ) u₀ = e^{τ A} [A, B] e^{τ B} u₀ - e^{τ B} [A, B] e^{τ A} u₀` and the resulting
  three-term integral representation of `E_PLT(A, B; t) u₀`.
* `Papers.arxiv_2401_06635.strangError_eq_double_integral`: double-integral representation of
  `E_S(A, B; t) u₀` in terms of `[A, [A, B]]` and `[B, [A, B]]`.

## Source correspondence

* `Paper1.tex` (`arXiv:2401.06635v1`, Section 2: Theorem 2.1, Eq. `(2.1)`; Theorem 2.2,
  Eqs. `(2.5)`--`(2.6)`, lines 257--280; Theorem 2.3, Eq. `(2.7)`).

## Formalization Notes

None in this module. All results are verified under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped Topology

namespace Papers.arxiv_2401_06635

section Helpers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma continuous_realOperator_comp (S : StronglyContinuousSemigroup X)
    {α : Type*} [TopologicalSpace α] {t : α → ℝ} {x : α → X}
    (ht : Continuous t) (hx : Continuous x) :
    Continuous (fun a ↦ S.realOperator (t a) (x a)) :=
  continuousOn_univ.mp
    (S.continuousOn_realOperator_apply ht.continuousOn hx.continuousOn)

private lemma tendsto_semigroup_sub_apply (S : StronglyContinuousSemigroup X)
    {z : ℝ → X} {z₀ : X} {τ η : ℝ} (hz : Tendsto z (𝓝[>] η) (𝓝 z₀)) :
    Tendsto (fun u ↦ S.realOperator (τ - u) (z u)) (𝓝[>] η)
      (𝓝 (S.realOperator (τ - η) z₀)) := by
  have hsub : Tendsto (fun u ↦ τ - u) (𝓝[>] η) (𝓝 (τ - η)) :=
    tendsto_const_nhds.sub (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds)
  have hcont : Continuous (fun p : ℝ × X ↦ S.realOperator p.1 p.2) :=
    continuous_realOperator_comp S continuous_fst continuous_snd
  have hpair : Tendsto (fun u ↦ (τ - u, z u)) (𝓝[>] η) (𝓝 (τ - η, z₀)) := by
    rw [nhds_prod_eq]
    exact hsub.prodMk hz
  exact (hcont.continuousAt.tendsto).comp hpair

omit [CompleteSpace X] in
private lemma tendsto_semigroup_diff_quot_right (S : StronglyContinuousSemigroup X)
    {x : X} (hx : x ∈ S.domain) {η : ℝ} (hη : 0 ≤ η) :
    Tendsto (fun u ↦ (u - η)⁻¹ • (S.realOperator u x - S.realOperator η x))
      (𝓝[>] η) (𝓝 (S.generator ⟨S.realOperator η x,
        by rw [S.generator_domain]; exact S.realOperator_mem_domain hx⟩)) := by
  have hsdiff : Ioi η \ {η} = Ioi η := Set.sdiff_singleton_eq_self (lt_irrefl η)
  have h := (S.realOperator_hasDerivWithinAt hη (S.realOperator_mem_domain hx)).mono
    Ioi_subset_Ici_self
  rw [hasDerivWithinAt_iff_tendsto_slope, hsdiff] at h
  exact h.congr fun u ↦ slope_def_module _ η u

private lemma tendsto_semigroup_reverse_diff_quot_right (S : StronglyContinuousSemigroup X)
    {y : X} (hy : y ∈ S.domain) {η τ : ℝ} (hητ : η < τ) :
    Tendsto (fun u ↦ (u - η)⁻¹ • (S.realOperator (τ - u) y - S.realOperator (τ - η) y))
      (𝓝[>] η) (𝓝 (-S.realOperator (τ - η) (S.generator ⟨y,
        by rw [S.generator_domain]; exact hy⟩))) := by
  have h1 := (S.generator_tendsto_comp_sub_const ⟨y, hy⟩ η).neg
  have h2 := tendsto_semigroup_sub_apply S (τ := τ) h1
  rw [map_neg] at h2
  refine h2.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hητ] with u hu
  have hsub : τ - η = (τ - u) + (u - η) := by ring
  have h1' : 0 ≤ τ - u := sub_nonneg.mpr hu.2.le
  have h2' : 0 ≤ u - η := sub_nonneg.mpr hu.1.le
  rw [map_neg, map_smul, ← smul_neg, hsub, S.realOperator_add_apply (τ - u) (u - η) h1' h2' y,
    map_sub, neg_sub]

private lemma tendsto_semigroup_apply_curve_right (S : StronglyContinuousSemigroup X)
    {w : ℝ → X} {w'_τ : X} {τ : ℝ} (hτ : 0 ≤ τ) (hw_dom : w τ ∈ S.domain)
    (hw_deriv : Tendsto (fun r ↦ (r - τ)⁻¹ • (w r - w τ)) (𝓝[>] τ) (𝓝 w'_τ)) :
    Tendsto (fun r ↦ (r - τ)⁻¹ • (S.realOperator r (w r) - S.realOperator τ (w τ)))
      (𝓝[>] τ)
      (𝓝 (S.generator ⟨S.realOperator τ (w τ),
            by rw [S.generator_domain]; exact S.realOperator_mem_domain hw_dom⟩ +
          S.realOperator τ w'_τ)) := by
  obtain ⟨M, _, hM⟩ := S.exists_norm_realOperator_le_on_unitInterval
  let A_τ : X := S.generator ⟨S.realOperator τ (w τ),
    by rw [S.generator_domain]; exact S.realOperator_mem_domain hw_dom⟩
  have htA : Tendsto (fun r ↦ S.realOperator τ
      ((r - τ)⁻¹ • (S.realOperator (r - τ) (w τ) - w τ))) (𝓝[>] τ) (𝓝 A_τ) := by
    have h := (S.realOperator τ).continuous.continuousAt.tendsto.comp
      (S.generator_tendsto_comp_sub_const ⟨w τ, hw_dom⟩ τ)
    rwa [← S.realOperator_generator_map ⟨w τ, hw_dom⟩] at h
  have htB : Tendsto (fun r ↦ S.realOperator τ ((r - τ)⁻¹ • (w r - w τ)))
      (𝓝[>] τ) (𝓝 (S.realOperator τ w'_τ)) :=
    (S.realOperator τ).continuous.continuousAt.tendsto.comp hw_deriv
  have ht_err : Tendsto (fun r ↦ S.realOperator τ
      ((S.realOperator (r - τ) - ContinuousLinearMap.id ℝ X) ((r - τ)⁻¹ • (w r - w τ))))
      (𝓝[>] τ) (𝓝 0) := by
    have h_op_w' : Tendsto (fun r ↦
        (S.realOperator (r - τ) - ContinuousLinearMap.id ℝ X) w'_τ) (𝓝[>] τ) (𝓝 0) := by
      have hsub : Tendsto (fun r ↦ r - τ) (𝓝[>] τ) (𝓝 (τ - τ)) :=
        (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds
      have hc : Tendsto (fun r ↦ S.realOperator (r - τ) w'_τ) (𝓝[>] τ)
          (𝓝 (S.realOperator (τ - τ) w'_τ)) :=
        ((S.continuous_realOperator_apply w'_τ).continuousAt.tendsto).comp hsub
      rw [sub_self, S.realOperator_zero_apply] at hc
      simpa only [sub_apply, ContinuousLinearMap.id_apply, sub_self] using hc.sub_const w'_τ
    have h_op_rem : Tendsto (fun r ↦
        (S.realOperator (r - τ) - ContinuousLinearMap.id ℝ X)
          ((r - τ)⁻¹ • (w r - w τ) - w'_τ)) (𝓝[>] τ) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hrem_norm : Tendsto (fun r ↦ ‖(r - τ)⁻¹ • (w r - w τ) - w'_τ‖) (𝓝[>] τ) (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp
          (by simpa only [sub_self] using hw_deriv.sub_const w'_τ)
      have hmul0 :
          Tendsto (fun r ↦ (M + 1) * ‖(r - τ)⁻¹ • (w r - w τ) - w'_τ‖) (𝓝[>] τ) (𝓝 0) := by
        simpa only [mul_zero] using hrem_norm.const_mul (M + 1)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmul0
      filter_upwards [Ioo_mem_nhdsGT (lt_add_one τ)] with r hr
      calc ‖(S.realOperator (r - τ) - ContinuousLinearMap.id ℝ X)
              ((r - τ)⁻¹ • (w r - w τ) - w'_τ)‖
          ≤ ‖S.realOperator (r - τ) - ContinuousLinearMap.id ℝ X‖ *
              ‖(r - τ)⁻¹ • (w r - w τ) - w'_τ‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖S.realOperator (r - τ)‖ + ‖ContinuousLinearMap.id ℝ X‖) *
              ‖(r - τ)⁻¹ • (w r - w τ) - w'_τ‖ :=
            mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
        _ ≤ (M + 1) * ‖(r - τ)⁻¹ • (w r - w τ) - w'_τ‖ := by
            gcongr
            · exact hM (r - τ) (sub_nonneg.mpr hr.1.le) (by linarith [hr.2])
            · exact ContinuousLinearMap.norm_id_le
    have h_inner : Tendsto (fun r ↦
        (S.realOperator (r - τ) - ContinuousLinearMap.id ℝ X) ((r - τ)⁻¹ • (w r - w τ)))
        (𝓝[>] τ) (𝓝 0) := by
      have hsum := h_op_rem.add h_op_w'
      rw [add_zero] at hsum
      refine hsum.congr fun r ↦ ?_
      rw [← map_add, sub_add_cancel]
    simpa only [Function.comp_def, map_zero] using
      (S.realOperator τ).continuous.continuousAt.tendsto.comp h_inner
  have hsum := (htA.add htB).add ht_err
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : τ < r)
  have hsub : r = τ + (r - τ) := by ring
  have hinner_eq : (r - τ)⁻¹ • (S.realOperator (r - τ) (w τ) - w τ) +
      (r - τ)⁻¹ • (w r - w τ) +
      (S.realOperator (r - τ) - ContinuousLinearMap.id ℝ X) ((r - τ)⁻¹ • (w r - w τ)) =
      (r - τ)⁻¹ • (S.realOperator (r - τ) (w r) - w τ) := by
    rw [sub_apply, ContinuousLinearMap.id_apply, map_smul, map_sub]
    module
  rw [← map_add, ← map_add, hinner_eq, map_smul, map_sub,
    ← S.realOperator_add_apply τ (r - τ) hτ (sub_nonneg.mpr hr.le), ← hsub]

end Helpers

/-! ### 1. Lie--Trotter Error Expressions -/

section LieTrotter

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **Theorem 2.1, Eq. `(2.1)`**: double-integral Duhamel representation of the Lie--Trotter
splitting error
`E_LT(A, B; t) u₀ = ∫_0^t e^{(t - τ)(A + B)} ∫_0^τ e^{(τ - ξ) A} [A, B] e^{ξ A} e^{τ B} u₀ dξ dτ`
for `0 ≤ t`. -/
theorem lieTrotterError_eq_double_integral (S_A S_B S_C : StronglyContinuousSemigroup X)
    {Q_AB : X →ₗ.[ℝ] X} {D : Submodule ℝ X}
    (hsum : IsGeneratorSumOn S_A.generator S_B.generator S_C.generator D)
    (hQ : IsCommutatorOn S_A.generator S_B.generator Q_AB D)
    {u₀ : X} {t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ τ ∈ Set.Icc 0 t, S_B.realOperator τ u₀ ∈ D ∧
      ∀ ξ ∈ Set.Icc 0 τ, S_A.realOperator ξ (S_B.realOperator τ u₀) ∈ D)
    (hBA_cont : ∃ g : ℝ → ℝ → X,
      (∀ τ ∈ Set.Icc 0 t, ContinuousOn (g τ) (Set.Icc 0 τ)) ∧
      ∀ τ ∈ Set.Icc 0 t, ∀ ξ ∈ Set.Icc 0 τ,
        ∃ (hξ : S_A.realOperator ξ (S_B.realOperator τ u₀) ∈ S_A.domain)
          (hAξ : S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ u₀),
            S_A.generator_domain.symm ▸ hξ⟩ ∈ S_B.domain),
          S_B.generator ⟨S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ u₀),
            S_A.generator_domain.symm ▸ hξ⟩,
            S_B.generator_domain.symm ▸ hAξ⟩ = g τ ξ)
    (hQ_cont : ContinuousAlongOn Q_AB
      (fun p : ℝ × ℝ ↦ S_A.realOperator p.2 (S_B.realOperator p.1 u₀))
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 t ∧ p.2 ∈ Set.Icc 0 p.1}) :
    lieTrotterError S_A S_B S_C t u₀ =
      ∫ τ in (0 : ℝ)..t, S_C.realOperator (t - τ)
        (∫ ξ in (0 : ℝ)..τ, S_A.realOperator (τ - ξ)
          (pmapApply Q_AB (S_A.realOperator ξ (S_B.realOperator τ u₀)))) :=
  lieTrotterError_eq_integral_commutator S_A S_B S_C hsum hQ ht hu hBA_cont hQ_cont

/-- Decomposition of the Lie--Trotter splitting error `E_LT(A, B; t) u₀` into a leading
first-order commutator integral and a nested double-commutator remainder for `0 ≤ t`. -/
theorem lieTrotterError_eq_first_second_order (S_A S_B S_C : StronglyContinuousSemigroup X)
    {Q_AB Q_AAB : X →ₗ.[ℝ] X} {D : Submodule ℝ X}
    (hsum : IsGeneratorSumOn S_A.generator S_B.generator S_C.generator D)
    (hQ : IsCommutatorOn S_A.generator S_B.generator Q_AB D)
    (hQ_closed : Q_AB.IsClosed)
    (hQA : IsCommutatorOn S_A.generator Q_AB Q_AAB D)
    {u₀ : X} {t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ τ ∈ Set.Icc 0 t, S_B.realOperator τ u₀ ∈ D ∧
      ∀ ξ ∈ Set.Icc 0 τ, S_A.realOperator ξ (S_B.realOperator τ u₀) ∈ D)
    (hBA_cont : ∃ g : ℝ → ℝ → X,
      (∀ τ ∈ Set.Icc 0 t, ContinuousOn (g τ) (Set.Icc 0 τ)) ∧
      ∀ τ ∈ Set.Icc 0 t, ∀ ξ ∈ Set.Icc 0 τ,
        ∃ (hξ : S_A.realOperator ξ (S_B.realOperator τ u₀) ∈ S_A.domain)
          (hAξ : S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ u₀),
            S_A.generator_domain.symm ▸ hξ⟩ ∈ S_B.domain),
          S_B.generator ⟨S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ u₀),
            S_A.generator_domain.symm ▸ hξ⟩,
            S_B.generator_domain.symm ▸ hAξ⟩ = g τ ξ)
    (hQ_cont : ContinuousAlongOn Q_AB
      (fun p : ℝ × ℝ ↦ S_A.realOperator p.2 (S_B.realOperator p.1 u₀))
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 t ∧ p.2 ∈ Set.Icc 0 p.1})
    (hQA_cont : ∀ τ ∈ Set.Icc 0 t, ∃ g : ℝ → X, ContinuousOn g (Set.Icc 0 τ) ∧
      ∀ ξ ∈ Set.Icc 0 τ, ∃ (hξ : S_A.realOperator ξ (S_B.realOperator τ u₀) ∈ S_A.domain)
        (hAξ : S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ u₀),
          S_A.generator_domain.symm ▸ hξ⟩ ∈ Q_AB.domain),
        Q_AB ⟨S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ u₀),
          S_A.generator_domain.symm ▸ hξ⟩, hAξ⟩ = g ξ)
    (hQAAB_cont : ContinuousAlongOn Q_AAB
      (fun p : ℝ × ℝ ↦ S_A.realOperator p.2 (S_B.realOperator p.1 u₀))
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 t ∧ p.2 ∈ Set.Icc 0 p.1}) :
    lieTrotterError S_A S_B S_C t u₀ =
      (∫ τ in (0 : ℝ)..t, τ • S_C.realOperator (t - τ)
        (S_A.realOperator τ (pmapApply Q_AB (S_B.realOperator τ u₀)))) -
      ∫ τ in (0 : ℝ)..t, S_C.realOperator (t - τ)
        (∫ η in (0 : ℝ)..τ, (τ - η) • S_A.realOperator (τ - η)
          (pmapApply Q_AAB (S_A.realOperator η (S_B.realOperator τ u₀)))) := by
  rw [lieTrotterError_eq_double_integral S_A S_B S_C hsum hQ ht hu hBA_cont hQ_cont]
  let f₁ : ℝ → X := fun τ ↦
    τ • S_C.realOperator (t - τ) (S_A.realOperator τ (pmapApply Q_AB (S_B.realOperator τ u₀)))
  let f₂ : ℝ → X := fun τ ↦ S_C.realOperator (t - τ)
    (∫ η in (0 : ℝ)..τ, (τ - η) • S_A.realOperator (τ - η)
      (pmapApply Q_AAB (S_A.realOperator η (S_B.realOperator τ u₀))))
  have hQ_τ0 : ContinuousAlongOn Q_AB (fun τ ↦ S_B.realOperator τ u₀) (Icc 0 t) :=
    (hQ_cont.comp (continuous_id.prodMk (continuous_const (y := (0 : ℝ)))).continuousOn
      (fun τ hτ ↦ ⟨hτ, ⟨le_rfl, hτ.1⟩⟩)).congr (fun τ _ ↦ by simp)
  have hf₁_int : IntervalIntegrable f₁ volume 0 t :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le ht]
      exact continuousOn_id.smul (S_C.continuousOn_realOperator_apply
        ((continuous_const (y := t)).sub continuous_id).continuousOn
        (S_A.continuousOn_realOperator_apply continuousOn_id
          hQ_τ0.continuousOn_pmapApply)))
  have hf₂_int : IntervalIntegrable f₂ volume 0 t := by
    have hF : ContinuousOn (Function.uncurry fun τ η ↦ (τ - η) • S_A.realOperator (τ - η)
        (pmapApply Q_AAB (S_A.realOperator η (S_B.realOperator τ u₀))))
        {p : ℝ × ℝ | p.1 ∈ Icc 0 t ∧ p.2 ∈ Icc 0 p.1} :=
      (continuous_fst.sub continuous_snd).continuousOn.smul
        (S_A.continuousOn_realOperator_apply (continuous_fst.sub continuous_snd).continuousOn
          hQAAB_cont.continuousOn_pmapApply)
    exact ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le ht]
      exact S_C.continuousOn_realOperator_apply
        ((continuous_const (y := t)).sub continuous_id).continuousOn
        (continuousOn_parametric_intervalIntegral ht hF))
  have hcongr : ∀ τ ∈ uIcc 0 t,
      S_C.realOperator (t - τ) (∫ ξ in (0 : ℝ)..τ, S_A.realOperator (τ - ξ)
        (pmapApply Q_AB (S_A.realOperator ξ (S_B.realOperator τ u₀)))) = f₁ τ - f₂ τ := by
    intro τ hτ
    rw [uIcc_of_le ht] at hτ
    have hQAAB_τ : ContinuousAlongOn Q_AAB
        (fun η ↦ S_A.realOperator η (S_B.realOperator τ u₀)) (Icc 0 τ) :=
      hQAAB_cont.comp ((continuous_const (y := τ)).prodMk continuous_id).continuousOn
        fun η hη ↦ ⟨hτ, hη⟩
    have hinner_eq : (∫ ξ in (0 : ℝ)..τ, S_A.realOperator (τ - ξ)
        (pmapApply Q_AB (S_A.realOperator ξ (S_B.realOperator τ u₀)))) =
        τ • S_A.realOperator τ (pmapApply Q_AB (S_B.realOperator τ u₀)) -
          ∫ η in (0 : ℝ)..τ, (τ - η) • S_A.realOperator (τ - η)
            (pmapApply Q_AAB (S_A.realOperator η (S_B.realOperator τ u₀))) := by
      have hξ_congr : ∀ ξ ∈ uIcc 0 τ,
          S_A.realOperator (τ - ξ) (pmapApply Q_AB (S_A.realOperator ξ (S_B.realOperator τ u₀))) =
          S_A.realOperator τ (pmapApply Q_AB (S_B.realOperator τ u₀)) -
            ∫ η in (0 : ℝ)..ξ, S_A.realOperator (τ - η)
              (pmapApply Q_AAB (S_A.realOperator η (S_B.realOperator τ u₀))) := by
        intro ξ hξ
        rw [uIcc_of_le hτ.1] at hξ
        exact semigroup_conj_left_eq_sub_integral S_A hQ_closed hQA (hu τ hτ).2
          (hQA_cont τ hτ) hQAAB_τ hξ.1 hξ.2
      rw [intervalIntegral.integral_congr hξ_congr]
      have hG_cont : ContinuousOn (fun η ↦ S_A.realOperator (τ - η)
          (pmapApply Q_AAB (S_A.realOperator η (S_B.realOperator τ u₀)))) (Icc 0 τ) :=
        S_A.continuousOn_realOperator_apply
          ((continuous_const (y := τ)).sub continuous_id).continuousOn
          hQAAB_τ.continuousOn_pmapApply
      have hint_G : IntervalIntegrable
          (fun ξ ↦ ∫ η in (0 : ℝ)..ξ, S_A.realOperator (τ - η)
            (pmapApply Q_AAB (S_A.realOperator η (S_B.realOperator τ u₀)))) volume 0 τ :=
        ContinuousOn.intervalIntegrable (by
          rw [uIcc_of_le hτ.1]
          exact continuousOn_parametric_intervalIntegral hτ.1
            (F := fun _ η ↦ S_A.realOperator (τ - η)
              (pmapApply Q_AAB (S_A.realOperator η (S_B.realOperator τ u₀))))
            (hG_cont.comp continuousOn_snd fun _ hp ↦ ⟨hp.2.1, hp.2.2.trans hp.1.2⟩))
      rw [intervalIntegral.integral_sub intervalIntegrable_const hint_G,
        intervalIntegral.integral_const, sub_zero,
        intervalIntegral_triangle_swap hτ.1 hG_cont]
    rw [hinner_eq, map_sub, map_smul]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub hf₁_int hf₂_int]

end LieTrotter

/-! ### 2. Palindromic Lie--Trotter Error Expressions -/

section PalindromicLieTrotter

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **Theorem 2.2, Eq. `(2.5)`**: midpoint-averaged double-integral representation of the
palindromic Lie--Trotter splitting error `E_PLT(A, B; t) u₀` for `0 ≤ t`. -/
theorem palindromicLieTrotterError_eq_double_integral
    (S_A S_B S_C : StronglyContinuousSemigroup X)
    {Q_AB Q_AAB Q_BAB : X →ₗ.[ℝ] X} {D : Submodule ℝ X}
    (hsum : IsGeneratorSumOn S_A.generator S_B.generator S_C.generator D)
    (hQ : IsCommutatorOn S_A.generator S_B.generator Q_AB D)
    (hQ_closed : Q_AB.IsClosed)
    (hQA : IsCommutatorOn S_A.generator Q_AB Q_AAB D)
    (hQB : IsCommutatorOn S_B.generator Q_AB Q_BAB D)
    {u₀ : X} {t : ℝ} (ht : 0 ≤ t)
    (hu_AB : ∀ τ ∈ Set.Icc 0 t, S_B.realOperator τ u₀ ∈ D ∧
      ∀ ξ ∈ Set.Icc 0 τ, S_A.realOperator ξ (S_B.realOperator τ u₀) ∈ D)
    (hu_BA : ∀ τ ∈ Set.Icc 0 t, S_A.realOperator τ u₀ ∈ D ∧
      ∀ ξ ∈ Set.Icc 0 τ, S_B.realOperator ξ (S_A.realOperator τ u₀) ∈ D)
    (hBA_cont : ∃ g₁ : ℝ → ℝ → X,
      (∀ τ ∈ Set.Icc 0 t, ContinuousOn (g₁ τ) (Set.Icc 0 τ)) ∧
      ∀ τ ∈ Set.Icc 0 t, ∀ ξ ∈ Set.Icc 0 τ,
        ∃ (hξ : S_A.realOperator ξ (S_B.realOperator τ u₀) ∈ S_A.domain)
          (hAξ : S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ u₀),
            S_A.generator_domain.symm ▸ hξ⟩ ∈ S_B.domain),
          S_B.generator ⟨S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ u₀),
            S_A.generator_domain.symm ▸ hξ⟩,
            S_B.generator_domain.symm ▸ hAξ⟩ = g₁ τ ξ)
    (hAB_cont : ∃ g₂ : ℝ → ℝ → X,
      (∀ τ ∈ Set.Icc 0 t, ContinuousOn (g₂ τ) (Set.Icc 0 τ)) ∧
      ∀ τ ∈ Set.Icc 0 t, ∀ ξ ∈ Set.Icc 0 τ,
        ∃ (hξ : S_B.realOperator ξ (S_A.realOperator τ u₀) ∈ S_B.domain)
          (hBξ : S_B.generator ⟨S_B.realOperator ξ (S_A.realOperator τ u₀),
            S_B.generator_domain.symm ▸ hξ⟩ ∈ S_A.domain),
          S_A.generator ⟨S_B.generator ⟨S_B.realOperator ξ (S_A.realOperator τ u₀),
            S_B.generator_domain.symm ▸ hξ⟩,
            S_A.generator_domain.symm ▸ hBξ⟩ = g₂ τ ξ)
    (hQ_AB_cont : ContinuousAlongOn Q_AB
      (fun p : ℝ × ℝ ↦ S_A.realOperator p.2 (S_B.realOperator p.1 u₀))
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 t ∧ p.2 ∈ Set.Icc 0 p.1})
    (hQ_BA_cont : ContinuousAlongOn Q_AB
      (fun p : ℝ × ℝ ↦ S_B.realOperator p.2 (S_A.realOperator p.1 u₀))
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 t ∧ p.2 ∈ Set.Icc 0 p.1})
    (hQA_cont : ∀ τ ∈ Set.Icc 0 t, ∃ g : ℝ → X, ContinuousOn g (Set.Icc 0 τ) ∧
      ∀ ξ ∈ Set.Icc 0 τ, ∃ (hξ : S_A.realOperator ξ (S_B.realOperator τ u₀) ∈ S_A.domain)
        (hAξ : S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ u₀),
          S_A.generator_domain.symm ▸ hξ⟩ ∈ Q_AB.domain),
        Q_AB ⟨S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ u₀),
          S_A.generator_domain.symm ▸ hξ⟩, hAξ⟩ = g ξ)
    (hQB_cont : ∀ τ ∈ Set.Icc 0 t, ∃ g : ℝ → X, ContinuousOn g (Set.Icc 0 τ) ∧
      ∀ ξ ∈ Set.Icc 0 τ, ∃ (hξ : S_B.realOperator ξ (S_A.realOperator τ u₀) ∈ S_B.domain)
        (hBξ : S_B.generator ⟨S_B.realOperator ξ (S_A.realOperator τ u₀),
          S_B.generator_domain.symm ▸ hξ⟩ ∈ Q_AB.domain),
        Q_AB ⟨S_B.generator ⟨S_B.realOperator ξ (S_A.realOperator τ u₀),
          S_B.generator_domain.symm ▸ hξ⟩, hBξ⟩ = g ξ)
    (hQAAB_cont : ContinuousAlongOn Q_AAB
      (fun p : ℝ × ℝ ↦ S_A.realOperator p.2 (S_B.realOperator p.1 u₀))
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 t ∧ p.2 ∈ Set.Icc 0 p.1})
    (hQBAB_cont : ContinuousAlongOn Q_BAB
      (fun p : ℝ × ℝ ↦ S_B.realOperator p.2 (S_A.realOperator p.1 u₀))
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 t ∧ p.2 ∈ Set.Icc 0 p.1}) :
    palindromicLieTrotterError S_A S_B S_C t u₀ =
      (1 / 2 : ℝ) • (∫ τ in (0 : ℝ)..t, τ • S_C.realOperator (t - τ)
        (S_A.realOperator τ (pmapApply Q_AB (S_B.realOperator τ u₀)) -
          S_B.realOperator τ (pmapApply Q_AB (S_A.realOperator τ u₀)))) -
      (1 / 2 : ℝ) • ∫ τ in (0 : ℝ)..t, S_C.realOperator (t - τ)
        (∫ ξ in (0 : ℝ)..τ, (τ - ξ) •
          (S_A.realOperator (τ - ξ)
              (pmapApply Q_AAB (S_A.realOperator ξ (S_B.realOperator τ u₀))) -
            S_B.realOperator (τ - ξ)
              (pmapApply Q_BAB (S_B.realOperator ξ (S_A.realOperator τ u₀))))) := by
  have hsum_BA : IsGeneratorSumOn S_B.generator S_A.generator S_C.generator D := by
    rw [isGeneratorSumOn_iff]
    intro x hx
    obtain ⟨hxA, hxB, hxC, hC⟩ := isGeneratorSumOn_iff.mp hsum x hx
    exact ⟨hxB, hxA, hxC, hC.trans (add_comm _ _)⟩
  have hQB_neg_cont : ∀ τ ∈ Set.Icc 0 t, ∃ g : ℝ → X, ContinuousOn g (Set.Icc 0 τ) ∧
      ∀ ξ ∈ Set.Icc 0 τ, ∃ (hξ : S_B.realOperator ξ (S_A.realOperator τ u₀) ∈ S_B.domain)
        (hBξ : S_B.generator ⟨S_B.realOperator ξ (S_A.realOperator τ u₀),
          S_B.generator_domain.symm ▸ hξ⟩ ∈ (-Q_AB).domain),
        (-Q_AB) ⟨S_B.generator ⟨S_B.realOperator ξ (S_A.realOperator τ u₀),
          S_B.generator_domain.symm ▸ hξ⟩, hBξ⟩ = g ξ := by
    intro τ hτ
    obtain ⟨g, hg_cont, hg_eq⟩ := hQB_cont τ hτ
    refine ⟨-g, hg_cont.neg, fun ξ hξ ↦ ?_⟩
    obtain ⟨hξ', hBξ', hgs⟩ := hg_eq ξ hξ
    exact ⟨hξ', hBξ', by change -Q_AB ⟨_, hBξ'⟩ = -g ξ; rw [hgs]⟩
  have hLT_AB := lieTrotterError_eq_first_second_order S_A S_B S_C hsum hQ hQ_closed hQA ht
    hu_AB hBA_cont hQ_AB_cont hQA_cont hQAAB_cont
  have hLT_BA := lieTrotterError_eq_first_second_order S_B S_A S_C hsum_BA hQ.symm
    (isClosed_neg hQ_closed) hQB.neg_right ht hu_BA hAB_cont hQ_BA_cont.neg
    hQB_neg_cont hQBAB_cont.neg
  have hLT_BA_neg : lieTrotterError S_B S_A S_C t u₀ =
      -(∫ τ in (0 : ℝ)..t, τ • S_C.realOperator (t - τ)
        (S_B.realOperator τ (pmapApply Q_AB (S_A.realOperator τ u₀)))) +
      ∫ τ in (0 : ℝ)..t, S_C.realOperator (t - τ)
        (∫ ξ in (0 : ℝ)..τ, (τ - ξ) • S_B.realOperator (τ - ξ)
          (pmapApply Q_BAB (S_B.realOperator ξ (S_A.realOperator τ u₀)))) := by
    rw [hLT_BA]
    simp only [pmapApply_neg, map_neg, smul_neg, intervalIntegral.integral_neg, sub_neg_eq_add]
  have hmid := DFunLike.congr_fun (palindromicLieTrotterError_eq_midpoint S_A S_B S_C t) u₀
  simp only [smul_apply, add_apply] at hmid
  rw [hmid, hLT_AB, hLT_BA_neg]
  have hQ_AB_τ0 : ContinuousAlongOn Q_AB (fun τ ↦ S_B.realOperator τ u₀) (Icc 0 t) :=
    (hQ_AB_cont.comp (continuous_id.prodMk (continuous_const (y := (0 : ℝ)))).continuousOn
      (fun τ hτ ↦ ⟨hτ, ⟨le_rfl, hτ.1⟩⟩)).congr (fun τ _ ↦ by simp)
  have hQ_BA_τ0 : ContinuousAlongOn Q_AB (fun τ ↦ S_A.realOperator τ u₀) (Icc 0 t) :=
    (hQ_BA_cont.comp (continuous_id.prodMk (continuous_const (y := (0 : ℝ)))).continuousOn
      (fun τ hτ ↦ ⟨hτ, ⟨le_rfl, hτ.1⟩⟩)).congr (fun τ _ ↦ by simp)
  let a₁ : ℝ → X := fun τ ↦
    τ • S_C.realOperator (t - τ) (S_A.realOperator τ (pmapApply Q_AB (S_B.realOperator τ u₀)))
  let a₂ : ℝ → X := fun τ ↦
    τ • S_C.realOperator (t - τ) (S_B.realOperator τ (pmapApply Q_AB (S_A.realOperator τ u₀)))
  let b₁ : ℝ → X := fun τ ↦ S_C.realOperator (t - τ)
    (∫ ξ in (0 : ℝ)..τ, (τ - ξ) • S_A.realOperator (τ - ξ)
      (pmapApply Q_AAB (S_A.realOperator ξ (S_B.realOperator τ u₀))))
  let b₂ : ℝ → X := fun τ ↦ S_C.realOperator (t - τ)
    (∫ ξ in (0 : ℝ)..τ, (τ - ξ) • S_B.realOperator (τ - ξ)
      (pmapApply Q_BAB (S_B.realOperator ξ (S_A.realOperator τ u₀))))
  have ha₁_int : IntervalIntegrable a₁ volume 0 t :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le ht]
      exact continuousOn_id.smul (S_C.continuousOn_realOperator_apply
        ((continuous_const (y := t)).sub continuous_id).continuousOn
        (S_A.continuousOn_realOperator_apply continuousOn_id
          hQ_AB_τ0.continuousOn_pmapApply)))
  have ha₂_int : IntervalIntegrable a₂ volume 0 t :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le ht]
      exact continuousOn_id.smul (S_C.continuousOn_realOperator_apply
        ((continuous_const (y := t)).sub continuous_id).continuousOn
        (S_B.continuousOn_realOperator_apply continuousOn_id
          hQ_BA_τ0.continuousOn_pmapApply)))
  have hb₁_int : IntervalIntegrable b₁ volume 0 t := by
    have hF : ContinuousOn (Function.uncurry fun τ ξ ↦ (τ - ξ) • S_A.realOperator (τ - ξ)
        (pmapApply Q_AAB (S_A.realOperator ξ (S_B.realOperator τ u₀))))
        {p : ℝ × ℝ | p.1 ∈ Icc 0 t ∧ p.2 ∈ Icc 0 p.1} :=
      (continuous_fst.sub continuous_snd).continuousOn.smul
        (S_A.continuousOn_realOperator_apply (continuous_fst.sub continuous_snd).continuousOn
          hQAAB_cont.continuousOn_pmapApply)
    exact ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le ht]
      exact S_C.continuousOn_realOperator_apply
        ((continuous_const (y := t)).sub continuous_id).continuousOn
        (continuousOn_parametric_intervalIntegral ht hF))
  have hb₂_int : IntervalIntegrable b₂ volume 0 t := by
    have hF : ContinuousOn (Function.uncurry fun τ ξ ↦ (τ - ξ) • S_B.realOperator (τ - ξ)
        (pmapApply Q_BAB (S_B.realOperator ξ (S_A.realOperator τ u₀))))
        {p : ℝ × ℝ | p.1 ∈ Icc 0 t ∧ p.2 ∈ Icc 0 p.1} :=
      (continuous_fst.sub continuous_snd).continuousOn.smul
        (S_B.continuousOn_realOperator_apply (continuous_fst.sub continuous_snd).continuousOn
          hQBAB_cont.continuousOn_pmapApply)
    exact ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le ht]
      exact S_C.continuousOn_realOperator_apply
        ((continuous_const (y := t)).sub continuous_id).continuousOn
        (continuousOn_parametric_intervalIntegral ht hF))
  have hsum_a : (∫ τ in (0 : ℝ)..t, a₁ τ) - (∫ τ in (0 : ℝ)..t, a₂ τ) =
      ∫ τ in (0 : ℝ)..t, τ • S_C.realOperator (t - τ)
        (S_A.realOperator τ (pmapApply Q_AB (S_B.realOperator τ u₀)) -
          S_B.realOperator τ (pmapApply Q_AB (S_A.realOperator τ u₀))) := by
    rw [← intervalIntegral.integral_sub ha₁_int ha₂_int]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    simp only [a₁, a₂, map_sub, smul_sub]
  have hsum_b : (∫ τ in (0 : ℝ)..t, b₁ τ) - (∫ τ in (0 : ℝ)..t, b₂ τ) =
      ∫ τ in (0 : ℝ)..t, S_C.realOperator (t - τ)
        (∫ ξ in (0 : ℝ)..τ, (τ - ξ) •
          (S_A.realOperator (τ - ξ)
              (pmapApply Q_AAB (S_A.realOperator ξ (S_B.realOperator τ u₀))) -
            S_B.realOperator (τ - ξ)
              (pmapApply Q_BAB (S_B.realOperator ξ (S_A.realOperator τ u₀))))) := by
    rw [← intervalIntegral.integral_sub hb₁_int hb₂_int]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le ht] at hτ
    dsimp only [b₁, b₂]
    rw [← map_sub]
    congr 1
    have hQAAB_τ : ContinuousAlongOn Q_AAB
        (fun ξ ↦ S_A.realOperator ξ (S_B.realOperator τ u₀)) (Icc 0 τ) :=
      hQAAB_cont.comp ((continuous_const (y := τ)).prodMk continuous_id).continuousOn
        (fun ξ hξ ↦ ⟨hτ, hξ⟩)
    have hQBAB_τ : ContinuousAlongOn Q_BAB
        (fun ξ ↦ S_B.realOperator ξ (S_A.realOperator τ u₀)) (Icc 0 τ) :=
      hQBAB_cont.comp ((continuous_const (y := τ)).prodMk continuous_id).continuousOn
        (fun ξ hξ ↦ ⟨hτ, hξ⟩)
    have hi₁ : IntervalIntegrable (fun ξ ↦ (τ - ξ) • S_A.realOperator (τ - ξ)
        (pmapApply Q_AAB (S_A.realOperator ξ (S_B.realOperator τ u₀)))) volume 0 τ :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hτ.1]
        exact ((continuous_const (y := τ)).sub continuous_id).continuousOn.smul
          (S_A.continuousOn_realOperator_apply
            ((continuous_const (y := τ)).sub continuous_id).continuousOn
            hQAAB_τ.continuousOn_pmapApply))
    have hi₂ : IntervalIntegrable (fun ξ ↦ (τ - ξ) • S_B.realOperator (τ - ξ)
        (pmapApply Q_BAB (S_B.realOperator ξ (S_A.realOperator τ u₀)))) volume 0 τ :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hτ.1]
        exact ((continuous_const (y := τ)).sub continuous_id).continuousOn.smul
          (S_B.continuousOn_realOperator_apply
            ((continuous_const (y := τ)).sub continuous_id).continuousOn
            hQBAB_τ.continuousOn_pmapApply))
    rw [← intervalIntegral.integral_sub hi₁ hi₂]
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    simp only [smul_sub]
  calc (1 / 2 : ℝ) • (((∫ τ in (0 : ℝ)..t, a₁ τ) - (∫ τ in (0 : ℝ)..t, b₁ τ)) +
          (-(∫ τ in (0 : ℝ)..t, a₂ τ) + (∫ τ in (0 : ℝ)..t, b₂ τ)))
      = (1 / 2 : ℝ) • (((∫ τ in (0 : ℝ)..t, a₁ τ) - (∫ τ in (0 : ℝ)..t, a₂ τ)) -
          ((∫ τ in (0 : ℝ)..t, b₁ τ) - (∫ τ in (0 : ℝ)..t, b₂ τ))) := by
        congr 1; abel
    _ = (1 / 2 : ℝ) • ((∫ τ in (0 : ℝ)..t, a₁ τ) - (∫ τ in (0 : ℝ)..t, a₂ τ)) -
          (1 / 2 : ℝ) • ((∫ τ in (0 : ℝ)..t, b₁ τ) - (∫ τ in (0 : ℝ)..t, b₂ τ)) :=
        smul_sub _ _ _
    _ = _ := by rw [hsum_a, hsum_b]

/-- Duhamel expansion of the commuted-semigroup difference
`R_{[A, B]}(τ) u₀ = e^{τ A} [A, B] e^{τ B} u₀ - e^{τ B} [A, B] e^{τ A} u₀` for `0 ≤ τ`. -/
theorem commutedSemigroup_diff_eq_integral (S_A S_B S_C : StronglyContinuousSemigroup X)
    {Q_AB Q_AAB Q_BAB : X →ₗ.[ℝ] X} {D : Submodule ℝ X}
    (hsum : IsGeneratorSumOn S_A.generator S_B.generator S_C.generator D)
    (hQ : IsCommutatorOn S_A.generator S_B.generator Q_AB D)
    (hQ_closed : Q_AB.IsClosed)
    (hQA : IsCommutatorOn S_A.generator Q_AB Q_AAB D)
    (hQB : IsCommutatorOn S_B.generator Q_AB Q_BAB D)
    {u₀ : X} {τ : ℝ} (hτ : 0 ≤ τ)
    (hu_traj : ∀ s ∈ Set.Icc 0 τ, S_B.realOperator s u₀ ∈ D ∧ S_A.realOperator s u₀ ∈ D)
    (hQ_traj : ∀ s ∈ Set.Icc 0 τ,
      (∀ η ∈ Set.Icc 0 s, S_A.realOperator η (pmapApply Q_AB (S_B.realOperator s u₀)) ∈ D) ∧
      (∀ η ∈ Set.Icc 0 s, S_B.realOperator η (pmapApply Q_AB (S_A.realOperator s u₀)) ∈ D))
    (hBA_Q_cont : ∃ g₁ : ℝ → ℝ → X,
      (∀ s ∈ Set.Icc 0 τ, ContinuousOn (g₁ s) (Set.Icc 0 s)) ∧
      ∀ s ∈ Set.Icc 0 τ, ∀ η ∈ Set.Icc 0 s,
        ∃ (hη : S_A.realOperator η (pmapApply Q_AB (S_B.realOperator s u₀)) ∈ S_A.domain)
          (hAη : S_A.generator ⟨S_A.realOperator η (pmapApply Q_AB (S_B.realOperator s u₀)),
            S_A.generator_domain.symm ▸ hη⟩ ∈ S_B.domain),
          S_B.generator ⟨S_A.generator ⟨S_A.realOperator η
              (pmapApply Q_AB (S_B.realOperator s u₀)),
            S_A.generator_domain.symm ▸ hη⟩,
            S_B.generator_domain.symm ▸ hAη⟩ = g₁ s η)
    (hAB_Q_cont : ∃ g₂ : ℝ → ℝ → X,
      (∀ s ∈ Set.Icc 0 τ, ContinuousOn (g₂ s) (Set.Icc 0 s)) ∧
      ∀ s ∈ Set.Icc 0 τ, ∀ η ∈ Set.Icc 0 s,
        ∃ (hη : S_B.realOperator η (pmapApply Q_AB (S_A.realOperator s u₀)) ∈ S_B.domain)
          (hBη : S_B.generator ⟨S_B.realOperator η (pmapApply Q_AB (S_A.realOperator s u₀)),
            S_B.generator_domain.symm ▸ hη⟩ ∈ S_A.domain),
          S_A.generator ⟨S_B.generator ⟨S_B.realOperator η
              (pmapApply Q_AB (S_A.realOperator s u₀)),
            S_B.generator_domain.symm ▸ hη⟩,
            S_A.generator_domain.symm ▸ hBη⟩ = g₂ s η)
    (hQB_u_cont : ∃ g₃ : ℝ → X, ContinuousOn g₃ (Set.Icc 0 τ) ∧
      ∀ s ∈ Set.Icc 0 τ, ∃ (hs : S_B.realOperator s u₀ ∈ S_B.domain)
        (hBs : S_B.generator ⟨S_B.realOperator s u₀, S_B.generator_domain.symm ▸ hs⟩ ∈
          Q_AB.domain),
        Q_AB ⟨S_B.generator ⟨S_B.realOperator s u₀, S_B.generator_domain.symm ▸ hs⟩,
          hBs⟩ = g₃ s)
    (hQA_u_cont : ∃ g₄ : ℝ → X, ContinuousOn g₄ (Set.Icc 0 τ) ∧
      ∀ s ∈ Set.Icc 0 τ, ∃ (hs : S_A.realOperator s u₀ ∈ S_A.domain)
        (hAs : S_A.generator ⟨S_A.realOperator s u₀, S_A.generator_domain.symm ▸ hs⟩ ∈
          Q_AB.domain),
        Q_AB ⟨S_A.generator ⟨S_A.realOperator s u₀, S_A.generator_domain.symm ▸ hs⟩,
          hAs⟩ = g₄ s)
    (hQAAB_u_cont : ContinuousAlongOn Q_AAB (fun s ↦ S_A.realOperator s u₀) (Set.Icc 0 τ))
    (hQBAB_u_cont : ContinuousAlongOn Q_BAB (fun s ↦ S_B.realOperator s u₀) (Set.Icc 0 τ))
    (hQ_AB_Q_cont : ContinuousAlongOn Q_AB
      (fun p : ℝ × ℝ ↦ S_A.realOperator p.2 (pmapApply Q_AB (S_B.realOperator p.1 u₀)))
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 τ ∧ p.2 ∈ Set.Icc 0 p.1})
    (hQ_BA_Q_cont : ContinuousAlongOn Q_AB
      (fun p : ℝ × ℝ ↦ S_B.realOperator p.2 (pmapApply Q_AB (S_A.realOperator p.1 u₀)))
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 τ ∧ p.2 ∈ Set.Icc 0 p.1}) :
    S_A.realOperator τ (pmapApply Q_AB (S_B.realOperator τ u₀)) -
      S_B.realOperator τ (pmapApply Q_AB (S_A.realOperator τ u₀)) =
      (∫ ξ in (0 : ℝ)..τ, S_C.realOperator (τ - ξ)
        (S_B.realOperator ξ (pmapApply Q_AAB (S_A.realOperator ξ u₀)) -
          S_A.realOperator ξ (pmapApply Q_BAB (S_B.realOperator ξ u₀)))) +
      ∫ ξ in (0 : ℝ)..τ, S_C.realOperator (τ - ξ)
        (∫ η in (0 : ℝ)..ξ,
          (S_A.realOperator (ξ - η)
              (pmapApply Q_AB (S_A.realOperator η (pmapApply Q_AB (S_B.realOperator ξ u₀)))) +
            S_B.realOperator (ξ - η)
              (pmapApply Q_AB
                (S_B.realOperator η (pmapApply Q_AB (S_A.realOperator ξ u₀)))))) := by
  have hsdiff : ∀ s : ℝ, Ioi s \ {s} = Ioi s := fun s ↦ Set.sdiff_singleton_eq_self (lt_irrefl s)
  obtain ⟨g₁, hg₁_cont, hg₁_eq⟩ := hBA_Q_cont
  obtain ⟨g₂, hg₂_cont, hg₂_eq⟩ := hAB_Q_cont
  obtain ⟨g₃, hg₃_cont, hg₃_eq⟩ := hQB_u_cont
  obtain ⟨g₄, hg₄_cont, hg₄_eq⟩ := hQA_u_cont
  have hu₀_mem : u₀ ∈ D := by
    simpa only [S_B.realOperator_zero_apply] using (hu_traj 0 ⟨le_rfl, hτ⟩).1
  obtain ⟨hu₀_A, hu₀_B, _, _⟩ := isGeneratorSumOn_iff.mp hsum u₀ hu₀_mem
  rw [S_A.generator_domain] at hu₀_A
  rw [S_B.generator_domain] at hu₀_B
  have hdom_QB : ∀ x ∈ D, ∃ (hxB : x ∈ S_B.domain) (_hxQ : x ∈ Q_AB.domain),
      S_B.generator ⟨x, S_B.generator_domain.symm ▸ hxB⟩ ∈ Q_AB.domain := by
    intro x hx
    obtain ⟨hxB, hxQ, _, hBQ, _, _⟩ := isCommutatorOn_iff.mp hQB x hx
    rw [S_B.generator_domain] at hxB
    exact ⟨hxB, hxQ, hBQ⟩
  have hdom_QA : ∀ x ∈ D, ∃ (hxA : x ∈ S_A.domain) (_hxQ : x ∈ Q_AB.domain),
      S_A.generator ⟨x, S_A.generator_domain.symm ▸ hxA⟩ ∈ Q_AB.domain := by
    intro x hx
    obtain ⟨hxA, hxQ, _, hAQ, _, _⟩ := isCommutatorOn_iff.mp hQA x hx
    rw [S_A.generator_domain] at hxA
    exact ⟨hxA, hxQ, hAQ⟩
  have hqB_cont : ContinuousOn (fun s ↦ pmapApply Q_AB (S_B.realOperator s u₀)) (Icc 0 τ) :=
    pmap_orbit_continuousOn S_B Q_AB hQ_closed hτ (fun s hs ↦ (hu_traj s hs).1)
      hdom_QB hg₃_cont hg₃_eq
  have hqA_cont : ContinuousOn (fun s ↦ pmapApply Q_AB (S_A.realOperator s u₀)) (Icc 0 τ) :=
    pmap_orbit_continuousOn S_A Q_AB hQ_closed hτ (fun s hs ↦ (hu_traj s hs).2)
      hdom_QA hg₄_cont hg₄_eq
  let z₁ : ℝ → X := fun s ↦ S_A.realOperator s (pmapApply Q_AB (S_B.realOperator s u₀))
  let z₂ : ℝ → X := fun s ↦ S_B.realOperator s (pmapApply Q_AB (S_A.realOperator s u₀))
  let z : ℝ → X := fun s ↦ z₁ s - z₂ s
  let Φ : ℝ → X := fun s ↦ S_C.realOperator (τ - s) (z s)
  let ψ₁ : ℝ → X := fun s ↦ S_C.realOperator (τ - s)
    (S_B.realOperator s (pmapApply Q_AAB (S_A.realOperator s u₀)) -
      S_A.realOperator s (pmapApply Q_BAB (S_B.realOperator s u₀)))
  let ψ₂ : ℝ → X := fun s ↦ S_C.realOperator (τ - s)
    (∫ η in (0 : ℝ)..s,
      (S_A.realOperator (s - η)
          (pmapApply Q_AB (S_A.realOperator η (pmapApply Q_AB (S_B.realOperator s u₀)))) +
        S_B.realOperator (s - η)
          (pmapApply Q_AB (S_B.realOperator η (pmapApply Q_AB (S_A.realOperator s u₀))))))
  have hz_cont : ContinuousOn z (Icc 0 τ) :=
    (S_A.continuousOn_realOperator_apply continuousOn_id hqB_cont).sub
      (S_B.continuousOn_realOperator_apply continuousOn_id hqA_cont)
  have hΦ_cont : ContinuousOn Φ (Icc 0 τ) :=
    S_C.continuousOn_realOperator_apply
      ((continuous_const (y := τ)).sub continuous_id).continuousOn hz_cont
  have hψ₁_int : IntervalIntegrable ψ₁ volume 0 τ :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hτ]
      exact S_C.continuousOn_realOperator_apply
        ((continuous_const (y := τ)).sub continuous_id).continuousOn
        ((S_B.continuousOn_realOperator_apply continuousOn_id
            hQAAB_u_cont.continuousOn_pmapApply).sub
          (S_A.continuousOn_realOperator_apply continuousOn_id
            hQBAB_u_cont.continuousOn_pmapApply)))
  have hψ₂_int : IntervalIntegrable ψ₂ volume 0 τ := by
    have hF : ContinuousOn (Function.uncurry fun s η ↦
        S_A.realOperator (s - η)
          (pmapApply Q_AB (S_A.realOperator η (pmapApply Q_AB (S_B.realOperator s u₀)))) +
        S_B.realOperator (s - η)
          (pmapApply Q_AB (S_B.realOperator η (pmapApply Q_AB (S_A.realOperator s u₀)))))
        {p : ℝ × ℝ | p.1 ∈ Icc 0 τ ∧ p.2 ∈ Icc 0 p.1} :=
      (S_A.continuousOn_realOperator_apply (continuous_fst.sub continuous_snd).continuousOn
          hQ_AB_Q_cont.continuousOn_pmapApply).add
        (S_B.continuousOn_realOperator_apply (continuous_fst.sub continuous_snd).continuousOn
          hQ_BA_Q_cont.continuousOn_pmapApply)
    exact ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hτ]
      exact S_C.continuousOn_realOperator_apply
        ((continuous_const (y := τ)).sub continuous_id).continuousOn
        (continuousOn_parametric_intervalIntegral hτ hF))
  have hderiv : ∀ s ∈ Ioo 0 τ, HasDerivWithinAt Φ (ψ₁ s + ψ₂ s) (Ioi s) s := by
    intro s hs
    have hs_mem : s ∈ Icc 0 τ := ⟨hs.1.le, hs.2.le⟩
    obtain ⟨hw₁_D, hw₂_D⟩ := hu_traj s hs_mem
    obtain ⟨hQ₁_traj, hQ₂_traj⟩ := hQ_traj s hs_mem
    obtain ⟨hw₁_A, hw₁_Q_dom, hQw₁_A, hAQ₁, hQAAB₁, hcomm_QA₁⟩ :=
      isCommutatorOn_iff.mp hQA _ hw₁_D
    obtain ⟨hw₁_B, hw₁_Q_dom', hQw₁_B, hBQ₁, hQBAB₁, hcomm_QB₁⟩ :=
      isCommutatorOn_iff.mp hQB _ hw₁_D
    obtain ⟨hw₂_A, hw₂_Q_dom, hQw₂_A, hAQ₂, hQAAB₂, hcomm_QA₂⟩ :=
      isCommutatorOn_iff.mp hQA _ hw₂_D
    obtain ⟨hw₂_B, hw₂_Q_dom', hQw₂_B, hBQ₂, hQBAB₂, hcomm_QB₂⟩ :=
      isCommutatorOn_iff.mp hQB _ hw₂_D
    rw [S_A.generator_domain] at hw₁_A hQw₁_A hw₂_A hQw₂_A
    rw [S_B.generator_domain] at hw₁_B hQw₁_B hw₂_B hQw₂_B
    have hz₁_D : z₁ s ∈ D := hQ₁_traj s ⟨hs.1.le, le_rfl⟩
    have hz₂_D : z₂ s ∈ D := hQ₂_traj s ⟨hs.1.le, le_rfl⟩
    obtain ⟨hz₁_A, hz₁_B, hz₁_C, hC_z₁⟩ := isGeneratorSumOn_iff.mp hsum _ hz₁_D
    obtain ⟨hz₂_A, hz₂_B, hz₂_C, hC_z₂⟩ := isGeneratorSumOn_iff.mp hsum _ hz₂_D
    rw [S_A.generator_domain] at hz₁_A hz₂_A
    rw [S_B.generator_domain] at hz₁_B hz₂_B
    rw [S_C.generator_domain] at hz₁_C hz₂_C
    have hz_C : z s ∈ S_C.domain := S_C.domain.sub_mem hz₁_C hz₂_C
    have hq₁_s_A : pmapApply Q_AB (S_B.realOperator s u₀) ∈ S_A.domain := by
      rw [pmapApply_of_mem hw₁_Q_dom]
      exact hQw₁_A
    have hq₁_s_B : pmapApply Q_AB (S_B.realOperator s u₀) ∈ S_B.domain := by
      rw [pmapApply_of_mem hw₁_Q_dom]
      exact hQw₁_B
    have hq₂_s_A : pmapApply Q_AB (S_A.realOperator s u₀) ∈ S_A.domain := by
      rw [pmapApply_of_mem hw₂_Q_dom]
      exact hQw₂_A
    have hq₂_s_B : pmapApply Q_AB (S_A.realOperator s u₀) ∈ S_B.domain := by
      rw [pmapApply_of_mem hw₂_Q_dom]
      exact hQw₂_B
    have hw₁_deriv := pmap_orbit_tendsto_diff_quot_right S_B Q_AB hQ_closed
      (fun r hr ↦ (hu_traj r hr).1) hdom_QB hg₃_cont hg₃_eq hs.1.le hs.2
    have hw₂_deriv := pmap_orbit_tendsto_diff_quot_right S_A Q_AB hQ_closed
      (fun r hr ↦ (hu_traj r hr).2) hdom_QA hg₄_cont hg₄_eq hs.1.le hs.2
    have hz₁_deriv := tendsto_semigroup_apply_curve_right S_A
      (w := fun r ↦ pmapApply Q_AB (S_B.realOperator r u₀)) hs.1.le hq₁_s_A hw₁_deriv
    have hz₂_deriv := tendsto_semigroup_apply_curve_right S_B
      (w := fun r ↦ pmapApply Q_AB (S_A.realOperator r u₀)) hs.1.le hq₂_s_B hw₂_deriv
    have ht1 := tendsto_semigroup_sub_apply S_C (τ := τ) (hz₁_deriv.sub hz₂_deriv)
    have ht2 := tendsto_semigroup_reverse_diff_quot_right S_C hz_C hs.2
    have hQ₁_s_cont : ContinuousAlongOn Q_AB
        (fun η ↦ S_A.realOperator η (pmapApply Q_AB (S_B.realOperator s u₀))) (Icc 0 s) :=
      hQ_AB_Q_cont.comp ((continuous_const (y := s)).prodMk continuous_id).continuousOn
        fun η hη ↦ ⟨hs_mem, hη⟩
    have hQ₂_s_cont : ContinuousAlongOn Q_AB
        (fun η ↦ S_B.realOperator η (pmapApply Q_AB (S_A.realOperator s u₀))) (Icc 0 s) :=
      hQ_BA_Q_cont.comp ((continuous_const (y := s)).prodMk continuous_id).continuousOn
        fun η hη ↦ ⟨hs_mem, hη⟩
    have hcomm1 := semigroup_commutator_eq_integral S_A S_B hQ hs.1.le hQ₁_traj
      ⟨g₁ s, hg₁_cont s hs_mem, hg₁_eq s hs_mem⟩ hQ₁_s_cont
      (hvB := S_B.generator_domain.symm ▸ hq₁_s_B)
      (hAvB := S_B.generator_domain.symm ▸ hz₁_B)
    have hcomm2 := commutator_semigroup_eq_integral S_A S_B hQ hs.1.le hQ₂_traj
      ⟨g₂ s, hg₂_cont s hs_mem, hg₂_eq s hs_mem⟩ hQ₂_s_cont
      (hvA := S_A.generator_domain.symm ▸ hq₂_s_A)
      (hBvA := S_A.generator_domain.symm ▸ hz₂_A)
    have hcomm2_flip : (∫ η in (0 : ℝ)..s, S_B.realOperator η
        (pmapApply Q_AB (S_B.realOperator (s - η)
          (pmapApply Q_AB (S_A.realOperator s u₀))))) =
        ∫ η in (0 : ℝ)..s, S_B.realOperator (s - η)
          (pmapApply Q_AB (S_B.realOperator η (pmapApply Q_AB (S_A.realOperator s u₀)))) := by
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun η ↦ S_B.realOperator (s - η)
          (pmapApply Q_AB (S_B.realOperator η (pmapApply Q_AB (S_A.realOperator s u₀)))))
        s (a := 0) (b := s)
      simpa only [sub_self, sub_zero, sub_sub_cancel] using hsub
    have hCz_eq : S_C.generator ⟨z s, S_C.generator_domain.symm ▸ hz_C⟩ =
        (S_A.generator ⟨z₁ s, S_A.generator_domain.symm ▸ hz₁_A⟩ +
          S_B.generator ⟨z₁ s, S_B.generator_domain.symm ▸ hz₁_B⟩) -
        (S_A.generator ⟨z₂ s, S_A.generator_domain.symm ▸ hz₂_A⟩ +
          S_B.generator ⟨z₂ s, S_B.generator_domain.symm ▸ hz₂_B⟩) := by
      have hmk : (⟨z s, S_C.generator_domain.symm ▸ hz_C⟩ : S_C.generator.domain) =
          ⟨z₁ s, S_C.generator_domain.symm ▸ hz₁_C⟩ -
            ⟨z₂ s, S_C.generator_domain.symm ▸ hz₂_C⟩ := Subtype.ext rfl
      rw [hmk, S_C.generator.map_sub, hC_z₁, hC_z₂]
    obtain ⟨_, _, hg₃_s⟩ := hg₃_eq s hs_mem
    obtain ⟨_, _, hg₄_s⟩ := hg₄_eq s hs_mem
    have hg₃_eq' : g₃ s = Q_AB ⟨S_B.generator ⟨S_B.realOperator s u₀,
        S_B.generator_domain.symm ▸ hw₁_B⟩, hBQ₁⟩ := hg₃_s.symm
    have hg₄_eq' : g₄ s = Q_AB ⟨S_A.generator ⟨S_A.realOperator s u₀,
        S_A.generator_domain.symm ▸ hw₂_A⟩, hAQ₂⟩ := hg₄_s.symm
    have hQB_apply : g₃ s =
        S_B.generator ⟨pmapApply Q_AB (S_B.realOperator s u₀),
          S_B.generator_domain.symm ▸ hq₁_s_B⟩ -
        pmapApply Q_BAB (S_B.realOperator s u₀) := by
      have hgen_q : S_B.generator ⟨pmapApply Q_AB (S_B.realOperator s u₀),
          S_B.generator_domain.symm ▸ hq₁_s_B⟩ =
          S_B.generator ⟨Q_AB ⟨S_B.realOperator s u₀, hw₁_Q_dom'⟩,
            S_B.generator_domain.symm ▸ hQw₁_B⟩ :=
        congrArg S_B.generator (Subtype.ext (pmapApply_of_mem hw₁_Q_dom'))
      rw [hg₃_eq', hgen_q, pmapApply_of_mem hQBAB₁, ← hcomm_QB₁]
      abel
    have hQA_apply : g₄ s =
        S_A.generator ⟨pmapApply Q_AB (S_A.realOperator s u₀),
          S_A.generator_domain.symm ▸ hq₂_s_A⟩ -
        pmapApply Q_AAB (S_A.realOperator s u₀) := by
      have hgen_q : S_A.generator ⟨pmapApply Q_AB (S_A.realOperator s u₀),
          S_A.generator_domain.symm ▸ hq₂_s_A⟩ =
          S_A.generator ⟨Q_AB ⟨S_A.realOperator s u₀, hw₂_Q_dom⟩,
            S_A.generator_domain.symm ▸ hQw₂_A⟩ :=
        congrArg S_A.generator (Subtype.ext (pmapApply_of_mem hw₂_Q_dom))
      rw [hg₄_eq', hgen_q, pmapApply_of_mem hQAAB₂, ← hcomm_QA₂]
      abel
    have hlim : S_C.realOperator (τ - s)
        ((S_A.generator ⟨z₁ s, S_A.generator_domain.symm ▸ hz₁_A⟩ +
            S_A.realOperator s (g₃ s)) -
          (S_B.generator ⟨z₂ s, S_B.generator_domain.symm ▸ hz₂_B⟩ +
            S_B.realOperator s (g₄ s))) +
        -S_C.realOperator (τ - s)
          (S_C.generator ⟨z s, S_C.generator_domain.symm ▸ hz_C⟩) = ψ₁ s + ψ₂ s := by
      simp only [ψ₁, ψ₂, ← map_neg, ← map_add]
      congr 1
      rw [hCz_eq, hQB_apply, hQA_apply, map_sub, map_sub]
      have hrearr : ((S_A.generator ⟨z₁ s, S_A.generator_domain.symm ▸ hz₁_A⟩ +
            (S_A.realOperator s (S_B.generator ⟨pmapApply Q_AB (S_B.realOperator s u₀),
              S_B.generator_domain.symm ▸ hq₁_s_B⟩) -
              S_A.realOperator s (pmapApply Q_BAB (S_B.realOperator s u₀)))) -
          (S_B.generator ⟨z₂ s, S_B.generator_domain.symm ▸ hz₂_B⟩ +
            (S_B.realOperator s (S_A.generator ⟨pmapApply Q_AB (S_A.realOperator s u₀),
              S_A.generator_domain.symm ▸ hq₂_s_A⟩) -
              S_B.realOperator s (pmapApply Q_AAB (S_A.realOperator s u₀))))) +
          -((S_A.generator ⟨z₁ s, S_A.generator_domain.symm ▸ hz₁_A⟩ +
              S_B.generator ⟨z₁ s, S_B.generator_domain.symm ▸ hz₁_B⟩) -
            (S_A.generator ⟨z₂ s, S_A.generator_domain.symm ▸ hz₂_A⟩ +
              S_B.generator ⟨z₂ s, S_B.generator_domain.symm ▸ hz₂_B⟩)) =
          (S_B.realOperator s (pmapApply Q_AAB (S_A.realOperator s u₀)) -
            S_A.realOperator s (pmapApply Q_BAB (S_B.realOperator s u₀))) +
          ((S_A.realOperator s (S_B.generator ⟨pmapApply Q_AB (S_B.realOperator s u₀),
              S_B.generator_domain.symm ▸ hq₁_s_B⟩) -
            S_B.generator ⟨z₁ s, S_B.generator_domain.symm ▸ hz₁_B⟩) +
           (S_A.generator ⟨z₂ s, S_A.generator_domain.symm ▸ hz₂_A⟩ -
            S_B.realOperator s (S_A.generator ⟨pmapApply Q_AB (S_A.realOperator s u₀),
              S_A.generator_domain.symm ▸ hq₂_s_A⟩))) := by abel
      rw [hrearr, hcomm1, hcomm2, hcomm2_flip]
      have hiA : IntervalIntegrable (fun η ↦ S_A.realOperator (s - η)
          (pmapApply Q_AB (S_A.realOperator η (pmapApply Q_AB (S_B.realOperator s u₀)))))
          volume 0 s :=
        ContinuousOn.intervalIntegrable (by
          rw [uIcc_of_le hs.1.le]
          exact S_A.continuousOn_realOperator_apply
            ((continuous_const (y := s)).sub continuous_id).continuousOn
            hQ₁_s_cont.continuousOn_pmapApply)
      have hiB : IntervalIntegrable (fun η ↦ S_B.realOperator (s - η)
          (pmapApply Q_AB (S_B.realOperator η (pmapApply Q_AB (S_A.realOperator s u₀)))))
          volume 0 s :=
        ContinuousOn.intervalIntegrable (by
          rw [uIcc_of_le hs.1.le]
          exact S_B.continuousOn_realOperator_apply
            ((continuous_const (y := s)).sub continuous_id).continuousOn
            hQ₂_s_cont.continuousOn_pmapApply)
      rw [← intervalIntegral.integral_add hiA hiB]
    rw [hasDerivWithinAt_iff_tendsto_slope, hsdiff s]
    refine (hlim ▸ (ht1.add ht2)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r _
    simp only [slope_def_module, Φ, z, z₁, z₂, map_smul, map_sub]
    module
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hτ hΦ_cont hderiv
    (hψ₁_int.add hψ₂_int)
  have hΦ0 : Φ 0 = 0 := by simp [Φ, z, z₁, z₂]
  have hΦτ : Φ τ = S_A.realOperator τ (pmapApply Q_AB (S_B.realOperator τ u₀)) -
      S_B.realOperator τ (pmapApply Q_AB (S_A.realOperator τ u₀)) := by simp [Φ, z, z₁, z₂]
  rw [hΦτ, hΦ0, sub_zero, intervalIntegral.integral_add hψ₁_int hψ₂_int] at hftc
  exact hftc.symm

/-- **Theorem 2.2, Eq. `(2.6)`**: expanded three-term integral representation of the palindromic
Lie--Trotter splitting error `E_PLT(A, B; t) u₀` separating the two `O(t^3)` double-commutator
integrals from the `O(t^4)` nested-commutator integral for `0 ≤ t`. -/
theorem palindromicLieTrotterError_eq_expanded_integral
    (S_A S_B S_C : StronglyContinuousSemigroup X)
    {Q_AB Q_AAB Q_BAB : X →ₗ.[ℝ] X} {D : Submodule ℝ X}
    (hsum : IsGeneratorSumOn S_A.generator S_B.generator S_C.generator D)
    (hQ : IsCommutatorOn S_A.generator S_B.generator Q_AB D)
    (hQ_closed : Q_AB.IsClosed)
    (hQA : IsCommutatorOn S_A.generator Q_AB Q_AAB D)
    (hQB : IsCommutatorOn S_B.generator Q_AB Q_BAB D)
    {u₀ : X} {t : ℝ} (ht : 0 ≤ t)
    (hu_AB : ∀ τ ∈ Set.Icc 0 t, S_B.realOperator τ u₀ ∈ D ∧
      ∀ ξ ∈ Set.Icc 0 τ, S_A.realOperator ξ (S_B.realOperator τ u₀) ∈ D)
    (hu_BA : ∀ τ ∈ Set.Icc 0 t, S_A.realOperator τ u₀ ∈ D ∧
      ∀ ξ ∈ Set.Icc 0 τ, S_B.realOperator ξ (S_A.realOperator τ u₀) ∈ D)
    (hQ_traj : ∀ s ∈ Set.Icc 0 t,
      (∀ η ∈ Set.Icc 0 s, S_A.realOperator η (pmapApply Q_AB (S_B.realOperator s u₀)) ∈ D) ∧
      (∀ η ∈ Set.Icc 0 s, S_B.realOperator η (pmapApply Q_AB (S_A.realOperator s u₀)) ∈ D))
    (hBA_cont : ∃ g₁ : ℝ → ℝ → X,
      (∀ τ ∈ Set.Icc 0 t, ContinuousOn (g₁ τ) (Set.Icc 0 τ)) ∧
      ∀ τ ∈ Set.Icc 0 t, ∀ ξ ∈ Set.Icc 0 τ,
        ∃ (hξ : S_A.realOperator ξ (S_B.realOperator τ u₀) ∈ S_A.domain)
          (hAξ : S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ u₀),
            S_A.generator_domain.symm ▸ hξ⟩ ∈ S_B.domain),
          S_B.generator ⟨S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ u₀),
            S_A.generator_domain.symm ▸ hξ⟩,
            S_B.generator_domain.symm ▸ hAξ⟩ = g₁ τ ξ)
    (hAB_cont : ∃ g₂ : ℝ → ℝ → X,
      (∀ τ ∈ Set.Icc 0 t, ContinuousOn (g₂ τ) (Set.Icc 0 τ)) ∧
      ∀ τ ∈ Set.Icc 0 t, ∀ ξ ∈ Set.Icc 0 τ,
        ∃ (hξ : S_B.realOperator ξ (S_A.realOperator τ u₀) ∈ S_B.domain)
          (hBξ : S_B.generator ⟨S_B.realOperator ξ (S_A.realOperator τ u₀),
            S_B.generator_domain.symm ▸ hξ⟩ ∈ S_A.domain),
          S_A.generator ⟨S_B.generator ⟨S_B.realOperator ξ (S_A.realOperator τ u₀),
            S_B.generator_domain.symm ▸ hξ⟩,
            S_A.generator_domain.symm ▸ hBξ⟩ = g₂ τ ξ)
    (hBA_Q_cont : ∃ g₃ : ℝ → ℝ → X,
      (∀ s ∈ Set.Icc 0 t, ContinuousOn (g₃ s) (Set.Icc 0 s)) ∧
      ∀ s ∈ Set.Icc 0 t, ∀ η ∈ Set.Icc 0 s,
        ∃ (hη : S_A.realOperator η (pmapApply Q_AB (S_B.realOperator s u₀)) ∈ S_A.domain)
          (hAη : S_A.generator ⟨S_A.realOperator η (pmapApply Q_AB (S_B.realOperator s u₀)),
            S_A.generator_domain.symm ▸ hη⟩ ∈ S_B.domain),
          S_B.generator ⟨S_A.generator ⟨S_A.realOperator η
              (pmapApply Q_AB (S_B.realOperator s u₀)),
            S_A.generator_domain.symm ▸ hη⟩,
            S_B.generator_domain.symm ▸ hAη⟩ = g₃ s η)
    (hAB_Q_cont : ∃ g₄ : ℝ → ℝ → X,
      (∀ s ∈ Set.Icc 0 t, ContinuousOn (g₄ s) (Set.Icc 0 s)) ∧
      ∀ s ∈ Set.Icc 0 t, ∀ η ∈ Set.Icc 0 s,
        ∃ (hη : S_B.realOperator η (pmapApply Q_AB (S_A.realOperator s u₀)) ∈ S_B.domain)
          (hBη : S_B.generator ⟨S_B.realOperator η (pmapApply Q_AB (S_A.realOperator s u₀)),
            S_B.generator_domain.symm ▸ hη⟩ ∈ S_A.domain),
          S_A.generator ⟨S_B.generator ⟨S_B.realOperator η
              (pmapApply Q_AB (S_A.realOperator s u₀)),
            S_B.generator_domain.symm ▸ hη⟩,
            S_A.generator_domain.symm ▸ hBη⟩ = g₄ s η)
    (hQ_AB_cont : ContinuousAlongOn Q_AB
      (fun p : ℝ × ℝ ↦ S_A.realOperator p.2 (S_B.realOperator p.1 u₀))
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 t ∧ p.2 ∈ Set.Icc 0 p.1})
    (hQ_BA_cont : ContinuousAlongOn Q_AB
      (fun p : ℝ × ℝ ↦ S_B.realOperator p.2 (S_A.realOperator p.1 u₀))
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 t ∧ p.2 ∈ Set.Icc 0 p.1})
    (hQA_cont : ∀ τ ∈ Set.Icc 0 t, ∃ g : ℝ → X, ContinuousOn g (Set.Icc 0 τ) ∧
      ∀ ξ ∈ Set.Icc 0 τ, ∃ (hξ : S_A.realOperator ξ (S_B.realOperator τ u₀) ∈ S_A.domain)
        (hAξ : S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ u₀),
          S_A.generator_domain.symm ▸ hξ⟩ ∈ Q_AB.domain),
        Q_AB ⟨S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ u₀),
          S_A.generator_domain.symm ▸ hξ⟩, hAξ⟩ = g ξ)
    (hQB_cont : ∀ τ ∈ Set.Icc 0 t, ∃ g : ℝ → X, ContinuousOn g (Set.Icc 0 τ) ∧
      ∀ ξ ∈ Set.Icc 0 τ, ∃ (hξ : S_B.realOperator ξ (S_A.realOperator τ u₀) ∈ S_B.domain)
        (hBξ : S_B.generator ⟨S_B.realOperator ξ (S_A.realOperator τ u₀),
          S_B.generator_domain.symm ▸ hξ⟩ ∈ Q_AB.domain),
        Q_AB ⟨S_B.generator ⟨S_B.realOperator ξ (S_A.realOperator τ u₀),
          S_B.generator_domain.symm ▸ hξ⟩, hBξ⟩ = g ξ)
    (hQB_u_cont : ∃ g : ℝ → X, ContinuousOn g (Set.Icc 0 t) ∧
      ∀ s ∈ Set.Icc 0 t, ∃ (hs : S_B.realOperator s u₀ ∈ S_B.domain)
        (hBs : S_B.generator ⟨S_B.realOperator s u₀, S_B.generator_domain.symm ▸ hs⟩ ∈
          Q_AB.domain),
        Q_AB ⟨S_B.generator ⟨S_B.realOperator s u₀, S_B.generator_domain.symm ▸ hs⟩,
          hBs⟩ = g s)
    (hQA_u_cont : ∃ g : ℝ → X, ContinuousOn g (Set.Icc 0 t) ∧
      ∀ s ∈ Set.Icc 0 t, ∃ (hs : S_A.realOperator s u₀ ∈ S_A.domain)
        (hAs : S_A.generator ⟨S_A.realOperator s u₀, S_A.generator_domain.symm ▸ hs⟩ ∈
          Q_AB.domain),
        Q_AB ⟨S_A.generator ⟨S_A.realOperator s u₀, S_A.generator_domain.symm ▸ hs⟩,
          hAs⟩ = g s)
    (hQAAB_cont : ContinuousAlongOn Q_AAB
      (fun p : ℝ × ℝ ↦ S_A.realOperator p.2 (S_B.realOperator p.1 u₀))
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 t ∧ p.2 ∈ Set.Icc 0 p.1})
    (hQBAB_cont : ContinuousAlongOn Q_BAB
      (fun p : ℝ × ℝ ↦ S_B.realOperator p.2 (S_A.realOperator p.1 u₀))
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 t ∧ p.2 ∈ Set.Icc 0 p.1})
    (hQAAB_u_cont : ContinuousAlongOn Q_AAB (fun s ↦ S_A.realOperator s u₀) (Set.Icc 0 t))
    (hQBAB_u_cont : ContinuousAlongOn Q_BAB (fun s ↦ S_B.realOperator s u₀) (Set.Icc 0 t))
    (hQ_AB_Q_cont : ContinuousAlongOn Q_AB
      (fun p : ℝ × ℝ ↦ S_A.realOperator p.2 (pmapApply Q_AB (S_B.realOperator p.1 u₀)))
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 t ∧ p.2 ∈ Set.Icc 0 p.1})
    (hQ_BA_Q_cont : ContinuousAlongOn Q_AB
      (fun p : ℝ × ℝ ↦ S_B.realOperator p.2 (pmapApply Q_AB (S_A.realOperator p.1 u₀)))
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 t ∧ p.2 ∈ Set.Icc 0 p.1}) :
    palindromicLieTrotterError S_A S_B S_C t u₀ =
      (1 / 4 : ℝ) • (∫ ξ in (0 : ℝ)..t, (t ^ 2 - ξ ^ 2) • S_C.realOperator (t - ξ)
        (S_B.realOperator ξ (pmapApply Q_AAB (S_A.realOperator ξ u₀)) -
          S_A.realOperator ξ (pmapApply Q_BAB (S_B.realOperator ξ u₀)))) -
      (1 / 2 : ℝ) • (∫ τ in (0 : ℝ)..t, S_C.realOperator (t - τ)
        (∫ ξ in (0 : ℝ)..τ, (τ - ξ) •
          (S_A.realOperator (τ - ξ)
              (pmapApply Q_AAB (S_A.realOperator ξ (S_B.realOperator τ u₀))) -
            S_B.realOperator (τ - ξ)
              (pmapApply Q_BAB (S_B.realOperator ξ (S_A.realOperator τ u₀)))))) +
      (1 / 4 : ℝ) • (∫ ξ in (0 : ℝ)..t, (t ^ 2 - ξ ^ 2) • S_C.realOperator (t - ξ)
        (∫ η in (0 : ℝ)..ξ,
          (S_A.realOperator (ξ - η)
              (pmapApply Q_AB (S_A.realOperator η (pmapApply Q_AB (S_B.realOperator ξ u₀)))) +
            S_B.realOperator (ξ - η)
              (pmapApply Q_AB
                (S_B.realOperator η (pmapApply Q_AB (S_A.realOperator ξ u₀))))))) := by
  rw [palindromicLieTrotterError_eq_double_integral S_A S_B S_C hsum hQ hQ_closed hQA hQB ht
    hu_AB hu_BA hBA_cont hAB_cont hQ_AB_cont hQ_BA_cont hQA_cont hQB_cont hQAAB_cont hQBAB_cont]
  obtain ⟨g₃, hg₃_cont, hg₃_eq⟩ := hBA_Q_cont
  obtain ⟨g₄, hg₄_cont, hg₄_eq⟩ := hAB_Q_cont
  obtain ⟨gB_u, hgB_u_cont, hgB_u_eq⟩ := hQB_u_cont
  obtain ⟨gA_u, hgA_u_cont, hgA_u_eq⟩ := hQA_u_cont
  let G₁ : ℝ → X := fun ξ ↦ S_C.realOperator (t - ξ)
    (S_B.realOperator ξ (pmapApply Q_AAB (S_A.realOperator ξ u₀)) -
      S_A.realOperator ξ (pmapApply Q_BAB (S_B.realOperator ξ u₀)))
  let G₂ : ℝ → X := fun ξ ↦ S_C.realOperator (t - ξ)
    (∫ η in (0 : ℝ)..ξ,
      (S_A.realOperator (ξ - η)
          (pmapApply Q_AB (S_A.realOperator η (pmapApply Q_AB (S_B.realOperator ξ u₀)))) +
        S_B.realOperator (ξ - η)
          (pmapApply Q_AB (S_B.realOperator η (pmapApply Q_AB (S_A.realOperator ξ u₀))))))
  have hG₁_cont : ContinuousOn G₁ (Icc 0 t) :=
    S_C.continuousOn_realOperator_apply
      ((continuous_const (y := t)).sub continuous_id).continuousOn
      ((S_B.continuousOn_realOperator_apply continuousOn_id
          hQAAB_u_cont.continuousOn_pmapApply).sub
        (S_A.continuousOn_realOperator_apply continuousOn_id
          hQBAB_u_cont.continuousOn_pmapApply))
  have hG₂_cont : ContinuousOn G₂ (Icc 0 t) := by
    have hF : ContinuousOn (Function.uncurry fun ξ η ↦
        S_A.realOperator (ξ - η)
          (pmapApply Q_AB (S_A.realOperator η (pmapApply Q_AB (S_B.realOperator ξ u₀)))) +
        S_B.realOperator (ξ - η)
          (pmapApply Q_AB (S_B.realOperator η (pmapApply Q_AB (S_A.realOperator ξ u₀)))))
        {p : ℝ × ℝ | p.1 ∈ Icc 0 t ∧ p.2 ∈ Icc 0 p.1} :=
      (S_A.continuousOn_realOperator_apply (continuous_fst.sub continuous_snd).continuousOn
          hQ_AB_Q_cont.continuousOn_pmapApply).add
        (S_B.continuousOn_realOperator_apply (continuous_fst.sub continuous_snd).continuousOn
          hQ_BA_Q_cont.continuousOn_pmapApply)
    exact S_C.continuousOn_realOperator_apply
      ((continuous_const (y := t)).sub continuous_id).continuousOn
      (continuousOn_parametric_intervalIntegral ht hF)
  have hfirst_congr : ∀ τ ∈ uIcc 0 t,
      τ • S_C.realOperator (t - τ)
        (S_A.realOperator τ (pmapApply Q_AB (S_B.realOperator τ u₀)) -
          S_B.realOperator τ (pmapApply Q_AB (S_A.realOperator τ u₀))) =
      τ • (∫ ξ in (0 : ℝ)..τ, G₁ ξ) + τ • (∫ ξ in (0 : ℝ)..τ, G₂ ξ) := by
    intro τ hτ
    rw [uIcc_of_le ht] at hτ
    have hsub_icc : ∀ s ∈ Icc 0 τ, s ∈ Icc 0 t := fun s hs ↦ ⟨hs.1, hs.2.trans hτ.2⟩
    have htri_sub : {p : ℝ × ℝ | p.1 ∈ Icc 0 τ ∧ p.2 ∈ Icc 0 p.1} ⊆
        {p : ℝ × ℝ | p.1 ∈ Icc 0 t ∧ p.2 ∈ Icc 0 p.1} := fun _ hp ↦ ⟨hsub_icc _ hp.1, hp.2⟩
    have hR := commutedSemigroup_diff_eq_integral S_A S_B S_C hsum hQ hQ_closed hQA hQB hτ.1
      (fun s hs ↦ ⟨(hu_AB s (hsub_icc s hs)).1, (hu_BA s (hsub_icc s hs)).1⟩)
      (fun s hs ↦ hQ_traj s (hsub_icc s hs))
      ⟨g₃, fun s hs ↦ hg₃_cont s (hsub_icc s hs), fun s hs ↦ hg₃_eq s (hsub_icc s hs)⟩
      ⟨g₄, fun s hs ↦ hg₄_cont s (hsub_icc s hs), fun s hs ↦ hg₄_eq s (hsub_icc s hs)⟩
      ⟨gB_u, hgB_u_cont.mono hsub_icc, fun s hs ↦ hgB_u_eq s (hsub_icc s hs)⟩
      ⟨gA_u, hgA_u_cont.mono hsub_icc, fun s hs ↦ hgA_u_eq s (hsub_icc s hs)⟩
      (hQAAB_u_cont.mono hsub_icc) (hQBAB_u_cont.mono hsub_icc)
      (hQ_AB_Q_cont.mono htri_sub) (hQ_BA_Q_cont.mono htri_sub)
    rw [hR, map_add, smul_add]
    congr 1
    · congr 1
      have hi₁ : IntervalIntegrable (fun ξ ↦ S_C.realOperator (τ - ξ)
          (S_B.realOperator ξ (pmapApply Q_AAB (S_A.realOperator ξ u₀)) -
            S_A.realOperator ξ (pmapApply Q_BAB (S_B.realOperator ξ u₀)))) volume 0 τ :=
        ContinuousOn.intervalIntegrable (by
          rw [uIcc_of_le hτ.1]
          exact S_C.continuousOn_realOperator_apply
            ((continuous_const (y := τ)).sub continuous_id).continuousOn
            ((S_B.continuousOn_realOperator_apply continuousOn_id
                (hQAAB_u_cont.mono hsub_icc).continuousOn_pmapApply).sub
              (S_A.continuousOn_realOperator_apply continuousOn_id
                (hQBAB_u_cont.mono hsub_icc).continuousOn_pmapApply)))
      rw [← ContinuousLinearMap.intervalIntegral_comp_comm (S_C.realOperator (t - τ)) hi₁]
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [uIcc_of_le hτ.1] at hξ
      have hsum_t : (t - τ) + (τ - ξ) = t - ξ := by ring
      rw [← S_C.realOperator_add_apply (t - τ) (τ - ξ) (sub_nonneg.mpr hτ.2)
        (sub_nonneg.mpr hξ.2), hsum_t]
    · congr 1
      have hi₂ : IntervalIntegrable (fun ξ ↦ S_C.realOperator (τ - ξ)
          (∫ η in (0 : ℝ)..ξ,
            (S_A.realOperator (ξ - η)
                (pmapApply Q_AB (S_A.realOperator η (pmapApply Q_AB (S_B.realOperator ξ u₀)))) +
              S_B.realOperator (ξ - η)
                (pmapApply Q_AB
                  (S_B.realOperator η (pmapApply Q_AB (S_A.realOperator ξ u₀))))))) volume 0 τ := by
        have hF : ContinuousOn (Function.uncurry fun ξ η ↦
            S_A.realOperator (ξ - η)
              (pmapApply Q_AB (S_A.realOperator η (pmapApply Q_AB (S_B.realOperator ξ u₀)))) +
            S_B.realOperator (ξ - η)
              (pmapApply Q_AB (S_B.realOperator η (pmapApply Q_AB (S_A.realOperator ξ u₀)))))
            {p : ℝ × ℝ | p.1 ∈ Icc 0 τ ∧ p.2 ∈ Icc 0 p.1} :=
          (S_A.continuousOn_realOperator_apply (continuous_fst.sub continuous_snd).continuousOn
              (hQ_AB_Q_cont.mono htri_sub).continuousOn_pmapApply).add
            (S_B.continuousOn_realOperator_apply (continuous_fst.sub continuous_snd).continuousOn
              (hQ_BA_Q_cont.mono htri_sub).continuousOn_pmapApply)
        exact ContinuousOn.intervalIntegrable (by
          rw [uIcc_of_le hτ.1]
          exact S_C.continuousOn_realOperator_apply
            ((continuous_const (y := τ)).sub continuous_id).continuousOn
            (continuousOn_parametric_intervalIntegral hτ.1 hF))
      rw [← ContinuousLinearMap.intervalIntegral_comp_comm (S_C.realOperator (t - τ)) hi₂]
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [uIcc_of_le hτ.1] at hξ
      have hsum_t : (t - τ) + (τ - ξ) = t - ξ := by ring
      rw [← S_C.realOperator_add_apply (t - τ) (τ - ξ) (sub_nonneg.mpr hτ.2)
        (sub_nonneg.mpr hξ.2), hsum_t]
  have hI₁_int : IntervalIntegrable (fun τ ↦ τ • ∫ ξ in (0 : ℝ)..τ, G₁ ξ) volume 0 t :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le ht]
      exact continuousOn_id.smul
        (continuousOn_parametric_intervalIntegral ht (F := fun _ ξ ↦ G₁ ξ)
          (hG₁_cont.comp continuousOn_snd fun _ hp ↦ ⟨hp.2.1, hp.2.2.trans hp.1.2⟩)))
  have hI₂_int : IntervalIntegrable (fun τ ↦ τ • ∫ ξ in (0 : ℝ)..τ, G₂ ξ) volume 0 t :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le ht]
      exact continuousOn_id.smul
        (continuousOn_parametric_intervalIntegral ht (F := fun _ ξ ↦ G₂ ξ)
          (hG₂_cont.comp continuousOn_snd fun _ hp ↦ ⟨hp.2.1, hp.2.2.trans hp.1.2⟩)))
  rw [intervalIntegral.integral_congr hfirst_congr, intervalIntegral.integral_add hI₁_int hI₂_int,
    intervalIntegral_tau_triangle_swap ht hG₁_cont, intervalIntegral_tau_triangle_swap ht hG₂_cont,
    smul_add, smul_smul, smul_smul]
  norm_num only
  abel

end PalindromicLieTrotter

/-! ### 3. Strang Error Expression -/

section Strang

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **Theorem 2.3, Eq. `(2.7)`**: double-integral Duhamel representation of the Strang splitting
error `E_S(A, B; t) u₀` in terms of the nested commutators `[A, [A, B]]` and `[B, [A, B]]` for
`0 ≤ t`. -/
theorem strangError_eq_double_integral (S_A S_B S_C : StronglyContinuousSemigroup X)
    {Q_AB Q_AAB Q_BAB : X →ₗ.[ℝ] X} {D : Submodule ℝ X}
    (hsum : IsGeneratorSumOn S_A.generator S_B.generator S_C.generator D)
    (hQ : IsCommutatorOn S_A.generator S_B.generator Q_AB D)
    (hQ_closed : Q_AB.IsClosed)
    (hQA : IsCommutatorOn S_A.generator Q_AB Q_AAB D)
    (hQB : IsCommutatorOn S_B.generator Q_AB Q_BAB D)
    {u₀ : X} {t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ τ ∈ Set.Icc 0 t,
      S_A.realOperator (τ / 2) u₀ ∈ D ∧
      (∀ ξ ∈ Set.Icc 0 τ, S_B.realOperator ξ (S_A.realOperator (τ / 2) u₀) ∈ D) ∧
      ∀ ξ ∈ Set.Icc 0 τ,
        S_A.realOperator (ξ / 2) (S_B.realOperator τ (S_A.realOperator (τ / 2) u₀)) ∈ D)
    (hBA_cont : ∃ g₁ : ℝ → ℝ → X,
      (∀ τ ∈ Set.Icc 0 t, ContinuousOn (g₁ τ) (Set.Icc 0 (τ / 2))) ∧
      ∀ τ ∈ Set.Icc 0 t, ∀ ξ ∈ Set.Icc 0 (τ / 2),
        ∃ (hξ : S_A.realOperator ξ (S_B.realOperator τ (S_A.realOperator (τ / 2) u₀)) ∈
            S_A.domain)
          (hAξ : S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ
            (S_A.realOperator (τ / 2) u₀)), S_A.generator_domain.symm ▸ hξ⟩ ∈
            S_B.domain),
          S_B.generator ⟨S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ
            (S_A.realOperator (τ / 2) u₀)), S_A.generator_domain.symm ▸ hξ⟩,
            S_B.generator_domain.symm ▸ hAξ⟩ = g₁ τ ξ)
    (hAB_cont : ∃ g₂ : ℝ → ℝ → X,
      (∀ τ ∈ Set.Icc 0 t, ContinuousOn (g₂ τ) (Set.Icc 0 τ)) ∧
      ∀ τ ∈ Set.Icc 0 t, ∀ ξ ∈ Set.Icc 0 τ,
        ∃ (hξ : S_B.realOperator ξ (S_A.realOperator (τ / 2) u₀) ∈ S_B.domain)
          (hBξ : S_B.generator ⟨S_B.realOperator ξ (S_A.realOperator (τ / 2) u₀),
            S_B.generator_domain.symm ▸ hξ⟩ ∈ S_A.domain),
          S_A.generator ⟨S_B.generator ⟨S_B.realOperator ξ (S_A.realOperator (τ / 2) u₀),
            S_B.generator_domain.symm ▸ hξ⟩,
            S_A.generator_domain.symm ▸ hBξ⟩ = g₂ τ ξ)
    (hQ_cont₁ : ContinuousAlongOn Q_AB
      (fun p : ℝ × ℝ ↦ S_A.realOperator (p.2 / 2)
        (S_B.realOperator p.1 (S_A.realOperator (p.1 / 2) u₀)))
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 t ∧ p.2 ∈ Set.Icc 0 p.1})
    (hQ_cont₂ : ContinuousAlongOn Q_AB
      (fun p : ℝ × ℝ ↦ S_B.realOperator (p.1 - p.2) (S_A.realOperator (p.1 / 2) u₀))
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 t ∧ p.2 ∈ Set.Icc 0 p.1})
    (hQA_cont : ∀ τ ∈ Set.Icc 0 t, ∃ g : ℝ → X, ContinuousOn g (Set.Icc 0 (τ / 2)) ∧
      ∀ s ∈ Set.Icc 0 (τ / 2),
        ∃ (hs : S_A.realOperator s
            (S_B.realOperator τ (S_A.realOperator (τ / 2) u₀)) ∈ S_A.domain)
          (hAs : S_A.generator ⟨S_A.realOperator s
              (S_B.realOperator τ (S_A.realOperator (τ / 2) u₀)),
            S_A.generator_domain.symm ▸ hs⟩ ∈ Q_AB.domain),
          Q_AB ⟨S_A.generator ⟨S_A.realOperator s
              (S_B.realOperator τ (S_A.realOperator (τ / 2) u₀)),
            S_A.generator_domain.symm ▸ hs⟩, hAs⟩ = g s)
    (hQB_cont : ∀ τ ∈ Set.Icc 0 t, ∃ g : ℝ → X, ContinuousOn g (Set.Icc 0 τ) ∧
      ∀ s ∈ Set.Icc 0 τ,
        ∃ (hs : S_B.realOperator s (S_A.realOperator (τ / 2) u₀) ∈ S_B.domain)
          (hBs : S_B.generator ⟨S_B.realOperator s (S_A.realOperator (τ / 2) u₀),
            S_B.generator_domain.symm ▸ hs⟩ ∈ Q_AB.domain),
          Q_AB ⟨S_B.generator ⟨S_B.realOperator s (S_A.realOperator (τ / 2) u₀),
            S_B.generator_domain.symm ▸ hs⟩, hBs⟩ = g s)
    (hQAAB_cont : ContinuousAlongOn Q_AAB
      (fun p : ℝ × ℝ ↦ S_A.realOperator (p.2 / 2)
        (S_B.realOperator p.1 (S_A.realOperator (p.1 / 2) u₀)))
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 t ∧ p.2 ∈ Set.Icc 0 p.1})
    (hQBAB_cont : ContinuousAlongOn Q_BAB
      (fun p : ℝ × ℝ ↦ S_B.realOperator (p.1 - p.2) (S_A.realOperator (p.1 / 2) u₀))
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 t ∧ p.2 ∈ Set.Icc 0 p.1}) :
    strangError S_A S_B S_C t u₀ =
      -(1 / 4 : ℝ) • ∫ τ in (0 : ℝ)..t, S_C.realOperator (t - τ)
        (∫ η in (0 : ℝ)..τ, (τ - η) •
          (S_A.realOperator ((τ - η) / 2)
              (pmapApply Q_AAB (S_A.realOperator (η / 2)
                (S_B.realOperator τ (S_A.realOperator (τ / 2) u₀)))) +
            (2 : ℝ) • S_A.realOperator (τ / 2)
              (S_B.realOperator η
                (pmapApply Q_BAB (S_B.realOperator (τ - η) (S_A.realOperator (τ / 2) u₀)))))) := by
  rw [strangError_eq_integral_half_commutators S_A S_B S_C hsum hQ ht hu hBA_cont hAB_cont
    hQ_cont₁ hQ_cont₂]
  let w : ℝ → X := fun τ ↦ S_A.realOperator (τ / 2) u₀
  let v : ℝ → X := fun τ ↦ S_B.realOperator τ (w τ)
  let I₁ : ℝ → X := fun τ ↦ S_C.realOperator (t - τ)
    ((1 / 2 : ℝ) • ∫ ξ in (0 : ℝ)..τ, S_A.realOperator ((τ - ξ) / 2)
      (pmapApply Q_AB (S_A.realOperator (ξ / 2) (v τ))))
  let I₂ : ℝ → X := fun τ ↦ S_C.realOperator (t - τ)
    (S_A.realOperator (τ / 2) (∫ ξ in (0 : ℝ)..τ, S_B.realOperator ξ
      (pmapApply Q_AB (S_B.realOperator (τ - ξ) (w τ)))))
  have hI₁_int : IntervalIntegrable I₁ volume 0 t := by
    have hF : ContinuousOn (Function.uncurry fun τ ξ ↦ S_A.realOperator ((τ - ξ) / 2)
        (pmapApply Q_AB (S_A.realOperator (ξ / 2) (v τ))))
        {p : ℝ × ℝ | p.1 ∈ Icc 0 t ∧ p.2 ∈ Icc 0 p.1} :=
      S_A.continuousOn_realOperator_apply
        ((continuous_fst.sub continuous_snd).div_const 2).continuousOn
        hQ_cont₁.continuousOn_pmapApply
    exact ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le ht]
      exact S_C.continuousOn_realOperator_apply
        ((continuous_const (y := t)).sub continuous_id).continuousOn
        ((continuousOn_parametric_intervalIntegral ht hF).const_smul (1 / 2 : ℝ)))
  have hI₂_int : IntervalIntegrable I₂ volume 0 t := by
    have hF : ContinuousOn (Function.uncurry fun τ ξ ↦ S_B.realOperator ξ
        (pmapApply Q_AB (S_B.realOperator (τ - ξ) (w τ))))
        {p : ℝ × ℝ | p.1 ∈ Icc 0 t ∧ p.2 ∈ Icc 0 p.1} :=
      S_B.continuousOn_realOperator_apply continuous_snd.continuousOn
        hQ_cont₂.continuousOn_pmapApply
    exact ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le ht]
      exact S_C.continuousOn_realOperator_apply
        ((continuous_const (y := t)).sub continuous_id).continuousOn
        (S_A.continuousOn_realOperator_apply (continuous_id.div_const 2).continuousOn
          (continuousOn_parametric_intervalIntegral ht hF)))
  have hI₂_smul : IntervalIntegrable (fun τ ↦ (1 / 2 : ℝ) • I₂ τ) volume 0 t :=
    hI₂_int.smul (1 / 2 : ℝ)
  have hsub_outer : (∫ τ in (0 : ℝ)..t, I₁ τ) - (1 / 2 : ℝ) • (∫ τ in (0 : ℝ)..t, I₂ τ) =
      ∫ τ in (0 : ℝ)..t, (I₁ τ - (1 / 2 : ℝ) • I₂ τ) := by
    rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_sub hI₁_int hI₂_smul]
  rw [hsub_outer, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le ht] at hτ
  obtain ⟨_, hv_traj, hy_traj⟩ := hu τ hτ
  have hv_half_traj : ∀ s ∈ Icc 0 (τ / 2), S_A.realOperator s (v τ) ∈ D := fun s hs ↦ by
    have h2s : 2 * s ∈ Icc 0 τ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simpa [mul_div_cancel_left₀ s two_ne_zero] using hy_traj (2 * s) h2s
  have hQAAB_v_cont : ContinuousAlongOn Q_AAB (fun s ↦ S_A.realOperator s (v τ))
      (Icc 0 (τ / 2)) :=
    (hQAAB_cont.comp (t := Icc 0 (τ / 2))
      (Continuous.continuousOn ((continuous_const (y := τ)).prodMk
        ((continuous_const (y := (2 : ℝ))).mul continuous_id)))
      (fun s hs ↦ by dsimp at *; exact ⟨hτ, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩)).congr
      (fun s _ ↦ by dsimp [v, w]; rw [mul_div_cancel_left₀ s two_ne_zero])
  have hQBAB_w_cont : ContinuousAlongOn Q_BAB (fun s ↦ S_B.realOperator s (w τ)) (Icc 0 τ) :=
    (hQBAB_cont.comp (t := Icc 0 τ)
      (Continuous.continuousOn ((continuous_const (y := τ)).prodMk
        ((continuous_const (y := τ)).sub continuous_id)))
      (fun s hs ↦ by dsimp at *; exact ⟨hτ, ⟨sub_nonneg.mpr hs.2, sub_le_self τ hs.1⟩⟩)).congr
      (fun s _ ↦ by dsimp [w]; rw [sub_sub_cancel])
  have hQAAB_τ_cont : ContinuousAlongOn Q_AAB
      (fun η ↦ S_A.realOperator (η / 2) (v τ)) (Icc 0 τ) :=
    hQAAB_cont.comp ((continuous_const (y := τ)).prodMk continuous_id).continuousOn
      fun η hη ↦ ⟨hτ, hη⟩
  have hQBAB_τ_cont : ContinuousAlongOn Q_BAB
      (fun η ↦ S_B.realOperator (τ - η) (w τ)) (Icc 0 τ) :=
    hQBAB_cont.comp ((continuous_const (y := τ)).prodMk continuous_id).continuousOn
      fun η hη ↦ ⟨hτ, hη⟩
  have hG₁_cont : ContinuousOn (fun η ↦ S_A.realOperator ((τ - η) / 2)
      (pmapApply Q_AAB (S_A.realOperator (η / 2) (v τ)))) (Icc 0 τ) :=
    S_A.continuousOn_realOperator_apply
      (((continuous_const (y := τ)).sub continuous_id).div_const 2).continuousOn
      hQAAB_τ_cont.continuousOn_pmapApply
  have hG₂_cont : ContinuousOn (fun η ↦ S_B.realOperator η
      (pmapApply Q_BAB (S_B.realOperator (τ - η) (w τ)))) (Icc 0 τ) :=
    S_B.continuousOn_realOperator_apply continuousOn_id hQBAB_τ_cont.continuousOn_pmapApply
  have hterm1 : (1 / 2 : ℝ) • ∫ ξ in (0 : ℝ)..τ, S_A.realOperator ((τ - ξ) / 2)
      (pmapApply Q_AB (S_A.realOperator (ξ / 2) (v τ))) =
      ((1 / 2 : ℝ) * τ) • S_A.realOperator (τ / 2) (pmapApply Q_AB (v τ)) -
      (1 / 4 : ℝ) • ∫ η in (0 : ℝ)..τ, (τ - η) • S_A.realOperator ((τ - η) / 2)
        (pmapApply Q_AAB (S_A.realOperator (η / 2) (v τ))) := by
    have hξ_congr : ∀ ξ ∈ uIcc 0 τ,
        S_A.realOperator ((τ - ξ) / 2) (pmapApply Q_AB (S_A.realOperator (ξ / 2) (v τ))) =
        S_A.realOperator (τ / 2) (pmapApply Q_AB (v τ)) -
          (1 / 2 : ℝ) • ∫ η in (0 : ℝ)..ξ, S_A.realOperator ((τ - η) / 2)
            (pmapApply Q_AAB (S_A.realOperator (η / 2) (v τ))) := by
      intro ξ hξ
      rw [uIcc_of_le hτ.1] at hξ
      have hconj := semigroup_conj_left_eq_sub_integral S_A hQ_closed hQA hv_half_traj
        (hQA_cont τ hτ) hQAAB_v_cont
        (div_nonneg hξ.1 zero_le_two) (div_le_div_of_nonneg_right hξ.2 zero_le_two)
      have hhalf_sub : τ / 2 - ξ / 2 = (τ - ξ) / 2 := by ring
      rw [hhalf_sub] at hconj
      rw [hconj]
      congr 1
      have hscale := intervalIntegral.integral_comp_div
        (fun s ↦ S_A.realOperator (τ / 2 - s) (pmapApply Q_AAB (S_A.realOperator s (v τ))))
        (two_ne_zero (α := ℝ)) (a := 0) (b := ξ)
      rw [zero_div] at hscale
      have heq_fn : (fun η ↦ S_A.realOperator (τ / 2 - η / 2)
          (pmapApply Q_AAB (S_A.realOperator (η / 2) (v τ)))) =
          (fun η ↦ S_A.realOperator ((τ - η) / 2)
          (pmapApply Q_AAB (S_A.realOperator (η / 2) (v τ)))) := by ext η; ring_nf
      rw [heq_fn] at hscale
      have hsmul := congrArg ((1 / 2 : ℝ) • ·) hscale
      rw [smul_smul] at hsmul
      norm_num only at hsmul
      rw [one_smul] at hsmul
      exact hsmul.symm
    have hint_G₁ : IntervalIntegrable
        (fun ξ ↦ (1 / 2 : ℝ) • ∫ η in (0 : ℝ)..ξ, S_A.realOperator ((τ - η) / 2)
          (pmapApply Q_AAB (S_A.realOperator (η / 2) (v τ)))) volume 0 τ :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hτ.1]
        exact (continuousOn_parametric_intervalIntegral hτ.1
          (F := fun _ η ↦ S_A.realOperator ((τ - η) / 2)
            (pmapApply Q_AAB (S_A.realOperator (η / 2) (v τ))))
          (hG₁_cont.comp continuousOn_snd
            fun _ hp ↦ ⟨hp.2.1, hp.2.2.trans hp.1.2⟩)).const_smul (1 / 2 : ℝ))
    rw [intervalIntegral.integral_congr hξ_congr,
      intervalIntegral.integral_sub intervalIntegrable_const hint_G₁,
      intervalIntegral.integral_const, sub_zero, intervalIntegral.integral_smul,
      intervalIntegral_triangle_swap hτ.1 hG₁_cont, smul_sub, smul_smul, smul_smul]
    norm_num only
  have hterm2 : (1 / 2 : ℝ) • S_A.realOperator (τ / 2) (∫ ξ in (0 : ℝ)..τ, S_B.realOperator ξ
      (pmapApply Q_AB (S_B.realOperator (τ - ξ) (w τ)))) =
      ((1 / 2 : ℝ) * τ) • S_A.realOperator (τ / 2) (pmapApply Q_AB (v τ)) +
      (1 / 2 : ℝ) • ∫ η in (0 : ℝ)..τ, (τ - η) • S_A.realOperator (τ / 2)
        (S_B.realOperator η (pmapApply Q_BAB (S_B.realOperator (τ - η) (w τ)))) := by
    have hξ_congr : ∀ ξ ∈ uIcc 0 τ,
        S_B.realOperator ξ (pmapApply Q_AB (S_B.realOperator (τ - ξ) (w τ))) =
        pmapApply Q_AB (v τ) + ∫ η in (0 : ℝ)..ξ, S_B.realOperator η
          (pmapApply Q_BAB (S_B.realOperator (τ - η) (w τ))) := by
      intro ξ hξ
      rw [uIcc_of_le hτ.1] at hξ
      exact semigroup_conj_right_eq_add_integral S_B hQ_closed hQB hv_traj
        (hQB_cont τ hτ) hQBAB_w_cont hξ.1 hξ.2
    have hint_G₂ : IntervalIntegrable
        (fun ξ ↦ ∫ η in (0 : ℝ)..ξ, S_B.realOperator η
          (pmapApply Q_BAB (S_B.realOperator (τ - η) (w τ)))) volume 0 τ :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hτ.1]
        exact continuousOn_parametric_intervalIntegral hτ.1
          (F := fun _ η ↦ S_B.realOperator η
            (pmapApply Q_BAB (S_B.realOperator (τ - η) (w τ))))
          (hG₂_cont.comp continuousOn_snd fun _ hp ↦ ⟨hp.2.1, hp.2.2.trans hp.1.2⟩))
    have hint_swap : IntervalIntegrable
        (fun η ↦ (τ - η) • S_B.realOperator η
          (pmapApply Q_BAB (S_B.realOperator (τ - η) (w τ)))) volume 0 τ :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hτ.1]
        exact ((continuous_const (y := τ)).sub continuous_id).continuousOn.smul hG₂_cont)
    rw [intervalIntegral.integral_congr hξ_congr,
      intervalIntegral.integral_add intervalIntegrable_const hint_G₂,
      intervalIntegral.integral_const, sub_zero,
      intervalIntegral_triangle_swap hτ.1 hG₂_cont, map_add, map_smul,
      ← ContinuousLinearMap.intervalIntegral_comp_comm (S_A.realOperator (τ / 2)) hint_swap,
      smul_add, smul_smul]
    congr 2
    refine intervalIntegral.integral_congr fun η _ ↦ ?_
    rw [map_smul]
  have h2 : (1 / 2 : ℝ) • I₂ τ = S_C.realOperator (t - τ)
      ((1 / 2 : ℝ) • S_A.realOperator (τ / 2) (∫ ξ in (0 : ℝ)..τ, S_B.realOperator ξ
        (pmapApply Q_AB (S_B.realOperator (τ - ξ) (w τ))))) :=
    (map_smul (S_C.realOperator (t - τ)) (1 / 2 : ℝ) _).symm
  rw [h2]
  dsimp only [I₁]
  rw [hterm1, hterm2, map_sub, map_add, map_smul, map_smul, map_smul, ← map_smul]
  have hcancel : (S_C.realOperator (t - τ)
        (((1 / 2 : ℝ) * τ) • S_A.realOperator (τ / 2) (pmapApply Q_AB (v τ))) -
      (1 / 4 : ℝ) • S_C.realOperator (t - τ)
        (∫ η in (0 : ℝ)..τ, (τ - η) • S_A.realOperator ((τ - η) / 2)
          (pmapApply Q_AAB (S_A.realOperator (η / 2) (v τ))))) -
      (S_C.realOperator (t - τ)
        (((1 / 2 : ℝ) * τ) • S_A.realOperator (τ / 2) (pmapApply Q_AB (v τ))) +
      (1 / 2 : ℝ) • S_C.realOperator (t - τ)
        (∫ η in (0 : ℝ)..τ, (τ - η) • S_A.realOperator (τ / 2)
          (S_B.realOperator η (pmapApply Q_BAB (S_B.realOperator (τ - η) (w τ)))))) =
      -(1 / 4 : ℝ) • S_C.realOperator (t - τ)
        ((∫ η in (0 : ℝ)..τ, (τ - η) • S_A.realOperator ((τ - η) / 2)
          (pmapApply Q_AAB (S_A.realOperator (η / 2) (v τ)))) +
         (2 : ℝ) • (∫ η in (0 : ℝ)..τ, (τ - η) • S_A.realOperator (τ / 2)
          (S_B.realOperator η (pmapApply Q_BAB (S_B.realOperator (τ - η) (w τ)))))) := by
    simp only [map_add, map_smul, smul_add, smul_smul]
    norm_num only
    module
  rw [hcancel]
  congr 2
  have ha_int : IntervalIntegrable (fun η ↦ (τ - η) • S_A.realOperator ((τ - η) / 2)
      (pmapApply Q_AAB (S_A.realOperator (η / 2) (v τ)))) volume 0 τ :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hτ.1]
      exact ((continuous_const (y := τ)).sub continuous_id).continuousOn.smul hG₁_cont)
  have hb_int : IntervalIntegrable (fun η ↦ (2 : ℝ) • ((τ - η) • S_A.realOperator (τ / 2)
      (S_B.realOperator η (pmapApply Q_BAB (S_B.realOperator (τ - η) (w τ)))))) volume 0 τ :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hτ.1]
      exact (((continuous_const (y := τ)).sub continuous_id).continuousOn.smul
        (S_A.continuousOn_realOperator_apply (continuous_const (y := τ / 2)).continuousOn
          hG₂_cont)).const_smul (2 : ℝ))
  rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_add ha_int hb_int]
  refine intervalIntegral.integral_congr fun η _ ↦ ?_
  dsimp only [v, w]
  rw [smul_add, smul_comm]

end Strang

end Papers.arxiv_2401_06635

end
