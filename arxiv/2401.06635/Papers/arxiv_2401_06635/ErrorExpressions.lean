module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arieh Iserles, Karolina Kropielnicka, "An
   elementary approach to splittings of unbounded operators", arXiv:2401.06635,
   https://arxiv.org/abs/2401.06635. Original paper copyright (c) 2024 the author(s), licensed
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

* `Paper1.tex` (`arXiv:2401.06635`, Section 2: Theorem 2.1
  `\label{th:LieTrotter}`; Theorem 2.2 `\label{th:PLT}`, lines 257--280; Theorem 2.3
  `\label{eq:2.6}`).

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

omit [CompleteSpace X] in
private lemma continuous_parametric_intervalIntegral {F : ℝ → ℝ → X}
    (hF : Continuous (Function.uncurry F)) :
    Continuous (fun τ ↦ ∫ ξ in (0 : ℝ)..τ, F τ ξ) := by
  rw [continuous_iff_continuousAt]
  intro τ₀
  set R : ℝ := |τ₀| + 1
  have hR_pos : 0 < R := by positivity
  have hR_neg : -R ≤ R := by linarith
  have hτ₀_mem : τ₀ ∈ Ioo (-R) R := ⟨by linarith [neg_abs_le τ₀], by linarith [le_abs_self τ₀]⟩
  obtain ⟨B, hB⟩ :=
    (isCompact_Icc (a := -R) (b := R) |>.prod isCompact_Icc).exists_bound_of_continuousOn
      hF.continuousOn
  have hdom : ContinuousAt (fun p : ℝ × ℝ ↦ ∫ ξ in (0 : ℝ)..p.2, F p.1 ξ) (τ₀, τ₀) :=
    intervalIntegral.continuousAt_parametric_primitive_of_dominated (μ := volume)
      (F := F) (fun _ ↦ B) (-R) R (a₀ := 0) (b₀ := τ₀) (x₀ := τ₀)
      (fun τ ↦ (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Eventually.mono (Icc_mem_nhds (by linarith [neg_abs_le τ₀]) (by linarith [le_abs_self τ₀]))
        fun τ hτ ↦ ae_restrict_of_forall_mem measurableSet_uIoc fun ξ hξ ↦
          hB (τ, ξ) ⟨hτ, (uIoc_of_le hR_neg ▸ hξ).1.le, (uIoc_of_le hR_neg ▸ hξ).2⟩)
      intervalIntegrable_const
      (ae_restrict_of_forall_mem measurableSet_uIoc fun ξ _ ↦
        (hF.comp (continuous_id.prodMk continuous_const)).continuousAt)
      ⟨by linarith, hR_pos⟩ hτ₀_mem Real.volume_singleton
  exact ContinuousAt.comp (g := fun p : ℝ × ℝ ↦ ∫ ξ in (0 : ℝ)..p.2, F p.1 ξ)
    (f := fun τ : ℝ ↦ (τ, τ)) hdom (continuous_id.prodMk continuous_id).continuousAt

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

/-- Double-integral Duhamel representation of the Lie--Trotter splitting error
`E_LT(A, B; t) u₀ = ∫_0^t e^{(t - τ)(A + B)} ∫_0^τ e^{(τ - ξ) A} [A, B] e^{ξ A} e^{τ B} u₀ dξ dτ`
for `0 ≤ t`. -/
theorem lieTrotterError_eq_double_integral (S_A S_B S_C : StronglyContinuousSemigroup X)
    {Q_AB : X →L[ℝ] X} {D : Submodule ℝ X}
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
            by rw [S_A.generator_domain]; exact hξ⟩ ∈ S_B.domain),
          S_B.generator ⟨S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ u₀),
            by rw [S_A.generator_domain]; exact hξ⟩,
            by rw [S_B.generator_domain]; exact hAξ⟩ = g τ ξ) :
    lieTrotterError S_A S_B S_C t u₀ =
      ∫ τ in (0 : ℝ)..t, S_C.realOperator (t - τ)
        (∫ ξ in (0 : ℝ)..τ, S_A.realOperator (τ - ξ)
          (Q_AB (S_A.realOperator ξ (S_B.realOperator τ u₀)))) :=
  lieTrotterError_eq_integral_commutator S_A S_B S_C hsum hQ ht hu hBA_cont

/-- Decomposition of the Lie--Trotter splitting error `E_LT(A, B; t) u₀` into a leading
first-order commutator integral and a nested double-commutator remainder for `0 ≤ t`. -/
theorem lieTrotterError_eq_first_second_order (S_A S_B S_C : StronglyContinuousSemigroup X)
    {Q_AB Q_AAB : X →L[ℝ] X} {D : Submodule ℝ X}
    (hsum : IsGeneratorSumOn S_A.generator S_B.generator S_C.generator D)
    (hQ : IsCommutatorOn S_A.generator S_B.generator Q_AB D)
    (hQA : ∀ x ∈ D, ∃ (hx : x ∈ S_A.domain) (hQx : Q_AB x ∈ S_A.domain),
      S_A.generator ⟨Q_AB x, by rw [S_A.generator_domain]; exact hQx⟩ -
        Q_AB (S_A.generator ⟨x, by rw [S_A.generator_domain]; exact hx⟩) = Q_AAB x)
    {u₀ : X} {t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ τ ∈ Set.Icc 0 t, S_B.realOperator τ u₀ ∈ D ∧
      ∀ ξ ∈ Set.Icc 0 τ, S_A.realOperator ξ (S_B.realOperator τ u₀) ∈ D)
    (hBA_cont : ∃ g : ℝ → ℝ → X,
      (∀ τ ∈ Set.Icc 0 t, ContinuousOn (g τ) (Set.Icc 0 τ)) ∧
      ∀ τ ∈ Set.Icc 0 t, ∀ ξ ∈ Set.Icc 0 τ,
        ∃ (hξ : S_A.realOperator ξ (S_B.realOperator τ u₀) ∈ S_A.domain)
          (hAξ : S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ u₀),
            by rw [S_A.generator_domain]; exact hξ⟩ ∈ S_B.domain),
          S_B.generator ⟨S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ u₀),
            by rw [S_A.generator_domain]; exact hξ⟩,
            by rw [S_B.generator_domain]; exact hAξ⟩ = g τ ξ) :
    lieTrotterError S_A S_B S_C t u₀ =
      (∫ τ in (0 : ℝ)..t, τ • S_C.realOperator (t - τ)
        (S_A.realOperator τ (Q_AB (S_B.realOperator τ u₀)))) -
      ∫ τ in (0 : ℝ)..t, S_C.realOperator (t - τ)
        (∫ η in (0 : ℝ)..τ, (τ - η) • S_A.realOperator (τ - η)
          (Q_AAB (S_A.realOperator η (S_B.realOperator τ u₀)))) := by
  rw [lieTrotterError_eq_double_integral S_A S_B S_C hsum hQ ht hu hBA_cont]
  let f₁ : ℝ → X := fun τ ↦
    τ • S_C.realOperator (t - τ) (S_A.realOperator τ (Q_AB (S_B.realOperator τ u₀)))
  let f₂ : ℝ → X := fun τ ↦ S_C.realOperator (t - τ)
    (∫ η in (0 : ℝ)..τ, (τ - η) • S_A.realOperator (τ - η)
      (Q_AAB (S_A.realOperator η (S_B.realOperator τ u₀))))
  have hf₁_int : IntervalIntegrable f₁ volume 0 t :=
    (continuous_id.smul (continuous_realOperator_comp S_C (continuous_const.sub continuous_id)
      (continuous_realOperator_comp S_A continuous_id
        (Q_AB.continuous.comp (S_B.continuous_realOperator_apply u₀))))).intervalIntegrable
      (μ := volume) 0 t
  have hf₂_int : IntervalIntegrable f₂ volume 0 t := by
    have hF : Continuous (Function.uncurry fun τ η ↦ (τ - η) • S_A.realOperator (τ - η)
        (Q_AAB (S_A.realOperator η (S_B.realOperator τ u₀)))) :=
      (continuous_fst.sub continuous_snd).smul
        (continuous_realOperator_comp S_A (continuous_fst.sub continuous_snd)
          (Q_AAB.continuous.comp (continuous_realOperator_comp S_A continuous_snd
            ((S_B.continuous_realOperator_apply u₀).comp continuous_fst))))
    exact (continuous_realOperator_comp S_C (continuous_const.sub continuous_id)
      (continuous_parametric_intervalIntegral hF)).intervalIntegrable (μ := volume) 0 t
  have hcongr : ∀ τ ∈ uIcc 0 t,
      S_C.realOperator (t - τ) (∫ ξ in (0 : ℝ)..τ, S_A.realOperator (τ - ξ)
        (Q_AB (S_A.realOperator ξ (S_B.realOperator τ u₀)))) = f₁ τ - f₂ τ := by
    intro τ hτ
    rw [uIcc_of_le ht] at hτ
    have hinner_eq : (∫ ξ in (0 : ℝ)..τ, S_A.realOperator (τ - ξ)
        (Q_AB (S_A.realOperator ξ (S_B.realOperator τ u₀)))) =
        τ • S_A.realOperator τ (Q_AB (S_B.realOperator τ u₀)) -
          ∫ η in (0 : ℝ)..τ, (τ - η) • S_A.realOperator (τ - η)
            (Q_AAB (S_A.realOperator η (S_B.realOperator τ u₀))) := by
      have hξ_congr : ∀ ξ ∈ uIcc 0 τ,
          S_A.realOperator (τ - ξ) (Q_AB (S_A.realOperator ξ (S_B.realOperator τ u₀))) =
          S_A.realOperator τ (Q_AB (S_B.realOperator τ u₀)) -
            ∫ η in (0 : ℝ)..ξ, S_A.realOperator (τ - η)
              (Q_AAB (S_A.realOperator η (S_B.realOperator τ u₀))) := by
        intro ξ hξ
        rw [uIcc_of_le hτ.1] at hξ
        exact semigroup_conj_left_eq_sub_integral S_A hQA (hu τ hτ).2 hξ.1 hξ.2
      rw [intervalIntegral.integral_congr hξ_congr]
      have hG_cont : Continuous (fun η ↦ S_A.realOperator (τ - η)
          (Q_AAB (S_A.realOperator η (S_B.realOperator τ u₀)))) :=
        continuous_realOperator_comp S_A (continuous_const.sub continuous_id)
          (Q_AAB.continuous.comp (S_A.continuous_realOperator_apply _))
      have hint_G : IntervalIntegrable
          (fun ξ ↦ ∫ η in (0 : ℝ)..ξ, S_A.realOperator (τ - η)
            (Q_AAB (S_A.realOperator η (S_B.realOperator τ u₀)))) volume 0 τ :=
        (continuous_parametric_intervalIntegral
          (F := fun _ η ↦ S_A.realOperator (τ - η)
            (Q_AAB (S_A.realOperator η (S_B.realOperator τ u₀))))
          (hG_cont.comp continuous_snd)).intervalIntegrable (μ := volume) 0 τ
      rw [intervalIntegral.integral_sub intervalIntegrable_const hint_G,
        intervalIntegral.integral_const, sub_zero,
        intervalIntegral_triangle_swap hG_cont hτ.1]
    rw [hinner_eq, map_sub, map_smul]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub hf₁_int hf₂_int]

end LieTrotter

/-! ### 2. Palindromic Lie--Trotter Error Expressions -/

section PalindromicLieTrotter

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Midpoint-averaged double-integral representation of the palindromic Lie--Trotter splitting
error `E_PLT(A, B; t) u₀` for `0 ≤ t`. -/
theorem palindromicLieTrotterError_eq_double_integral
    (S_A S_B S_C : StronglyContinuousSemigroup X)
    {Q_AB Q_AAB Q_BAB : X →L[ℝ] X} {D : Submodule ℝ X}
    (hsum : IsGeneratorSumOn S_A.generator S_B.generator S_C.generator D)
    (hQ : IsCommutatorOn S_A.generator S_B.generator Q_AB D)
    (hQA : ∀ x ∈ D, ∃ (hx : x ∈ S_A.domain) (hQx : Q_AB x ∈ S_A.domain),
      S_A.generator ⟨Q_AB x, by rw [S_A.generator_domain]; exact hQx⟩ -
        Q_AB (S_A.generator ⟨x, by rw [S_A.generator_domain]; exact hx⟩) = Q_AAB x)
    (hQB : ∀ x ∈ D, ∃ (hx : x ∈ S_B.domain) (hQx : Q_AB x ∈ S_B.domain),
      S_B.generator ⟨Q_AB x, by rw [S_B.generator_domain]; exact hQx⟩ -
        Q_AB (S_B.generator ⟨x, by rw [S_B.generator_domain]; exact hx⟩) = Q_BAB x)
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
            by rw [S_A.generator_domain]; exact hξ⟩ ∈ S_B.domain),
          S_B.generator ⟨S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ u₀),
            by rw [S_A.generator_domain]; exact hξ⟩,
            by rw [S_B.generator_domain]; exact hAξ⟩ = g₁ τ ξ)
    (hAB_cont : ∃ g₂ : ℝ → ℝ → X,
      (∀ τ ∈ Set.Icc 0 t, ContinuousOn (g₂ τ) (Set.Icc 0 τ)) ∧
      ∀ τ ∈ Set.Icc 0 t, ∀ ξ ∈ Set.Icc 0 τ,
        ∃ (hξ : S_B.realOperator ξ (S_A.realOperator τ u₀) ∈ S_B.domain)
          (hBξ : S_B.generator ⟨S_B.realOperator ξ (S_A.realOperator τ u₀),
            by rw [S_B.generator_domain]; exact hξ⟩ ∈ S_A.domain),
          S_A.generator ⟨S_B.generator ⟨S_B.realOperator ξ (S_A.realOperator τ u₀),
            by rw [S_B.generator_domain]; exact hξ⟩,
            by rw [S_A.generator_domain]; exact hBξ⟩ = g₂ τ ξ) :
    palindromicLieTrotterError S_A S_B S_C t u₀ =
      (1 / 2 : ℝ) • (∫ τ in (0 : ℝ)..t, τ • S_C.realOperator (t - τ)
        (S_A.realOperator τ (Q_AB (S_B.realOperator τ u₀)) -
          S_B.realOperator τ (Q_AB (S_A.realOperator τ u₀)))) -
      (1 / 2 : ℝ) • ∫ τ in (0 : ℝ)..t, S_C.realOperator (t - τ)
        (∫ ξ in (0 : ℝ)..τ, (τ - ξ) •
          (S_A.realOperator (τ - ξ) (Q_AAB (S_A.realOperator ξ (S_B.realOperator τ u₀))) -
            S_B.realOperator (τ - ξ) (Q_BAB (S_B.realOperator ξ (S_A.realOperator τ u₀))))) := by
  have hsum_BA : IsGeneratorSumOn S_B.generator S_A.generator S_C.generator D := by
    rw [isGeneratorSumOn_iff]
    intro x hx
    obtain ⟨hxA, hxB, hxC, hC⟩ := isGeneratorSumOn_iff.mp hsum x hx
    exact ⟨hxB, hxA, hxC, hC.trans (add_comm _ _)⟩
  have hQB_neg : ∀ x ∈ D, ∃ (hx : x ∈ S_B.domain) (hQx : (-Q_AB) x ∈ S_B.domain),
      S_B.generator ⟨(-Q_AB) x, by rw [S_B.generator_domain]; exact hQx⟩ -
        (-Q_AB) (S_B.generator ⟨x, by rw [S_B.generator_domain]; exact hx⟩) = (-Q_BAB) x := by
    intro x hx
    obtain ⟨hxB, hQxB, hcomm⟩ := hQB x hx
    have hQx_neg : (-Q_AB) x ∈ S_B.domain := by
      rw [neg_apply]
      exact S_B.domain.neg_mem hQxB
    refine ⟨hxB, hQx_neg, ?_⟩
    have hmk : (⟨(-Q_AB) x, by rw [S_B.generator_domain]; exact hQx_neg⟩ : S_B.generator.domain) =
        -⟨Q_AB x, by rw [S_B.generator_domain]; exact hQxB⟩ := Subtype.ext rfl
    rw [hmk, S_B.generator.map_neg, neg_apply, neg_apply, ← hcomm]
    abel
  have hLT_AB := lieTrotterError_eq_first_second_order S_A S_B S_C hsum hQ hQA ht hu_AB hBA_cont
  have hLT_BA := lieTrotterError_eq_first_second_order S_B S_A S_C hsum_BA hQ.symm hQB_neg
    ht hu_BA hAB_cont
  have hLT_BA_neg : lieTrotterError S_B S_A S_C t u₀ =
      -(∫ τ in (0 : ℝ)..t, τ • S_C.realOperator (t - τ)
        (S_B.realOperator τ (Q_AB (S_A.realOperator τ u₀)))) +
      ∫ τ in (0 : ℝ)..t, S_C.realOperator (t - τ)
        (∫ ξ in (0 : ℝ)..τ, (τ - ξ) • S_B.realOperator (τ - ξ)
          (Q_BAB (S_B.realOperator ξ (S_A.realOperator τ u₀)))) := by
    rw [hLT_BA]
    simp only [neg_apply, map_neg, smul_neg, intervalIntegral.integral_neg, sub_neg_eq_add]
  have hmid := DFunLike.congr_fun (palindromicLieTrotterError_eq_midpoint S_A S_B S_C t) u₀
  simp only [smul_apply, add_apply] at hmid
  rw [hmid, hLT_AB, hLT_BA_neg]
  let a₁ : ℝ → X := fun τ ↦
    τ • S_C.realOperator (t - τ) (S_A.realOperator τ (Q_AB (S_B.realOperator τ u₀)))
  let a₂ : ℝ → X := fun τ ↦
    τ • S_C.realOperator (t - τ) (S_B.realOperator τ (Q_AB (S_A.realOperator τ u₀)))
  let b₁ : ℝ → X := fun τ ↦ S_C.realOperator (t - τ)
    (∫ ξ in (0 : ℝ)..τ, (τ - ξ) • S_A.realOperator (τ - ξ)
      (Q_AAB (S_A.realOperator ξ (S_B.realOperator τ u₀))))
  let b₂ : ℝ → X := fun τ ↦ S_C.realOperator (t - τ)
    (∫ ξ in (0 : ℝ)..τ, (τ - ξ) • S_B.realOperator (τ - ξ)
      (Q_BAB (S_B.realOperator ξ (S_A.realOperator τ u₀))))
  have ha₁_int : IntervalIntegrable a₁ volume 0 t :=
    (continuous_id.smul (continuous_realOperator_comp S_C (continuous_const.sub continuous_id)
      (continuous_realOperator_comp S_A continuous_id
        (Q_AB.continuous.comp (S_B.continuous_realOperator_apply u₀))))).intervalIntegrable
      (μ := volume) 0 t
  have ha₂_int : IntervalIntegrable a₂ volume 0 t :=
    (continuous_id.smul (continuous_realOperator_comp S_C (continuous_const.sub continuous_id)
      (continuous_realOperator_comp S_B continuous_id
        (Q_AB.continuous.comp (S_A.continuous_realOperator_apply u₀))))).intervalIntegrable
      (μ := volume) 0 t
  have hb₁_int : IntervalIntegrable b₁ volume 0 t := by
    have hF : Continuous (Function.uncurry fun τ ξ ↦ (τ - ξ) • S_A.realOperator (τ - ξ)
        (Q_AAB (S_A.realOperator ξ (S_B.realOperator τ u₀)))) :=
      (continuous_fst.sub continuous_snd).smul
        (continuous_realOperator_comp S_A (continuous_fst.sub continuous_snd)
          (Q_AAB.continuous.comp (continuous_realOperator_comp S_A continuous_snd
            ((S_B.continuous_realOperator_apply u₀).comp continuous_fst))))
    exact (continuous_realOperator_comp S_C (continuous_const.sub continuous_id)
      (continuous_parametric_intervalIntegral hF)).intervalIntegrable (μ := volume) 0 t
  have hb₂_int : IntervalIntegrable b₂ volume 0 t := by
    have hF : Continuous (Function.uncurry fun τ ξ ↦ (τ - ξ) • S_B.realOperator (τ - ξ)
        (Q_BAB (S_B.realOperator ξ (S_A.realOperator τ u₀)))) :=
      (continuous_fst.sub continuous_snd).smul
        (continuous_realOperator_comp S_B (continuous_fst.sub continuous_snd)
          (Q_BAB.continuous.comp (continuous_realOperator_comp S_B continuous_snd
            ((S_A.continuous_realOperator_apply u₀).comp continuous_fst))))
    exact (continuous_realOperator_comp S_C (continuous_const.sub continuous_id)
      (continuous_parametric_intervalIntegral hF)).intervalIntegrable (μ := volume) 0 t
  have hsum_a : (∫ τ in (0 : ℝ)..t, a₁ τ) - (∫ τ in (0 : ℝ)..t, a₂ τ) =
      ∫ τ in (0 : ℝ)..t, τ • S_C.realOperator (t - τ)
        (S_A.realOperator τ (Q_AB (S_B.realOperator τ u₀)) -
          S_B.realOperator τ (Q_AB (S_A.realOperator τ u₀))) := by
    rw [← intervalIntegral.integral_sub ha₁_int ha₂_int]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    simp only [a₁, a₂, map_sub, smul_sub]
  have hsum_b : (∫ τ in (0 : ℝ)..t, b₁ τ) - (∫ τ in (0 : ℝ)..t, b₂ τ) =
      ∫ τ in (0 : ℝ)..t, S_C.realOperator (t - τ)
        (∫ ξ in (0 : ℝ)..τ, (τ - ξ) •
          (S_A.realOperator (τ - ξ) (Q_AAB (S_A.realOperator ξ (S_B.realOperator τ u₀))) -
            S_B.realOperator (τ - ξ) (Q_BAB (S_B.realOperator ξ (S_A.realOperator τ u₀))))) := by
    rw [← intervalIntegral.integral_sub hb₁_int hb₂_int]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    dsimp only [b₁, b₂]
    rw [← map_sub]
    congr 1
    have hi₁ : IntervalIntegrable (fun ξ ↦ (τ - ξ) • S_A.realOperator (τ - ξ)
        (Q_AAB (S_A.realOperator ξ (S_B.realOperator τ u₀)))) volume 0 τ :=
      ((continuous_const.sub continuous_id).smul
        (continuous_realOperator_comp S_A (continuous_const.sub continuous_id)
          (Q_AAB.continuous.comp (S_A.continuous_realOperator_apply _)))).intervalIntegrable
        (μ := volume) 0 τ
    have hi₂ : IntervalIntegrable (fun ξ ↦ (τ - ξ) • S_B.realOperator (τ - ξ)
        (Q_BAB (S_B.realOperator ξ (S_A.realOperator τ u₀)))) volume 0 τ :=
      ((continuous_const.sub continuous_id).smul
        (continuous_realOperator_comp S_B (continuous_const.sub continuous_id)
          (Q_BAB.continuous.comp (S_B.continuous_realOperator_apply _)))).intervalIntegrable
        (μ := volume) 0 τ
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
    {Q_AB Q_AAB Q_BAB : X →L[ℝ] X} {D : Submodule ℝ X}
    (hsum : IsGeneratorSumOn S_A.generator S_B.generator S_C.generator D)
    (hQ : IsCommutatorOn S_A.generator S_B.generator Q_AB D)
    (hQA : ∀ x ∈ D, ∃ (hx : x ∈ S_A.domain) (hQx : Q_AB x ∈ S_A.domain),
      S_A.generator ⟨Q_AB x, by rw [S_A.generator_domain]; exact hQx⟩ -
        Q_AB (S_A.generator ⟨x, by rw [S_A.generator_domain]; exact hx⟩) = Q_AAB x)
    (hQB : ∀ x ∈ D, ∃ (hx : x ∈ S_B.domain) (hQx : Q_AB x ∈ S_B.domain),
      S_B.generator ⟨Q_AB x, by rw [S_B.generator_domain]; exact hQx⟩ -
        Q_AB (S_B.generator ⟨x, by rw [S_B.generator_domain]; exact hx⟩) = Q_BAB x)
    {u₀ : X} {τ : ℝ} (hτ : 0 ≤ τ)
    (hu_traj : ∀ s ∈ Set.Icc 0 τ, S_B.realOperator s u₀ ∈ D ∧ S_A.realOperator s u₀ ∈ D)
    (hQ_traj : ∀ s ∈ Set.Icc 0 τ,
      (∀ η ∈ Set.Icc 0 s, S_A.realOperator η (Q_AB (S_B.realOperator s u₀)) ∈ D) ∧
      (∀ η ∈ Set.Icc 0 s, S_B.realOperator η (Q_AB (S_A.realOperator s u₀)) ∈ D))
    (hBA_Q_cont : ∃ g₁ : ℝ → ℝ → X,
      (∀ s ∈ Set.Icc 0 τ, ContinuousOn (g₁ s) (Set.Icc 0 s)) ∧
      ∀ s ∈ Set.Icc 0 τ, ∀ η ∈ Set.Icc 0 s,
        ∃ (hη : S_A.realOperator η (Q_AB (S_B.realOperator s u₀)) ∈ S_A.domain)
          (hAη : S_A.generator ⟨S_A.realOperator η (Q_AB (S_B.realOperator s u₀)),
            by rw [S_A.generator_domain]; exact hη⟩ ∈ S_B.domain),
          S_B.generator ⟨S_A.generator ⟨S_A.realOperator η (Q_AB (S_B.realOperator s u₀)),
            by rw [S_A.generator_domain]; exact hη⟩,
            by rw [S_B.generator_domain]; exact hAη⟩ = g₁ s η)
    (hAB_Q_cont : ∃ g₂ : ℝ → ℝ → X,
      (∀ s ∈ Set.Icc 0 τ, ContinuousOn (g₂ s) (Set.Icc 0 s)) ∧
      ∀ s ∈ Set.Icc 0 τ, ∀ η ∈ Set.Icc 0 s,
        ∃ (hη : S_B.realOperator η (Q_AB (S_A.realOperator s u₀)) ∈ S_B.domain)
          (hBη : S_B.generator ⟨S_B.realOperator η (Q_AB (S_A.realOperator s u₀)),
            by rw [S_B.generator_domain]; exact hη⟩ ∈ S_A.domain),
          S_A.generator ⟨S_B.generator ⟨S_B.realOperator η (Q_AB (S_A.realOperator s u₀)),
            by rw [S_B.generator_domain]; exact hη⟩,
            by rw [S_A.generator_domain]; exact hBη⟩ = g₂ s η) :
    S_A.realOperator τ (Q_AB (S_B.realOperator τ u₀)) -
      S_B.realOperator τ (Q_AB (S_A.realOperator τ u₀)) =
      (∫ ξ in (0 : ℝ)..τ, S_C.realOperator (τ - ξ)
        (S_B.realOperator ξ (Q_AAB (S_A.realOperator ξ u₀)) -
          S_A.realOperator ξ (Q_BAB (S_B.realOperator ξ u₀)))) +
      ∫ ξ in (0 : ℝ)..τ, S_C.realOperator (τ - ξ)
        (∫ η in (0 : ℝ)..ξ,
          (S_A.realOperator (ξ - η) (Q_AB (S_A.realOperator η (Q_AB (S_B.realOperator ξ u₀)))) +
            S_B.realOperator (ξ - η)
              (Q_AB (S_B.realOperator η (Q_AB (S_A.realOperator ξ u₀)))))) := by
  have hsdiff : ∀ s : ℝ, Ioi s \ {s} = Ioi s := fun s ↦ Set.sdiff_singleton_eq_self (lt_irrefl s)
  obtain ⟨g₁, hg₁_cont, hg₁_eq⟩ := hBA_Q_cont
  obtain ⟨g₂, hg₂_cont, hg₂_eq⟩ := hAB_Q_cont
  have hu₀_mem : u₀ ∈ D := by
    simpa only [S_B.realOperator_zero_apply] using (hu_traj 0 ⟨le_rfl, hτ⟩).1
  obtain ⟨hu₀_A, hu₀_B, _, _⟩ := isGeneratorSumOn_iff.mp hsum u₀ hu₀_mem
  rw [S_A.generator_domain] at hu₀_A
  rw [S_B.generator_domain] at hu₀_B
  let z₁ : ℝ → X := fun s ↦ S_A.realOperator s (Q_AB (S_B.realOperator s u₀))
  let z₂ : ℝ → X := fun s ↦ S_B.realOperator s (Q_AB (S_A.realOperator s u₀))
  let z : ℝ → X := fun s ↦ z₁ s - z₂ s
  let Φ : ℝ → X := fun s ↦ S_C.realOperator (τ - s) (z s)
  let ψ₁ : ℝ → X := fun s ↦ S_C.realOperator (τ - s)
    (S_B.realOperator s (Q_AAB (S_A.realOperator s u₀)) -
      S_A.realOperator s (Q_BAB (S_B.realOperator s u₀)))
  let ψ₂ : ℝ → X := fun s ↦ S_C.realOperator (τ - s)
    (∫ η in (0 : ℝ)..s,
      (S_A.realOperator (s - η) (Q_AB (S_A.realOperator η (Q_AB (S_B.realOperator s u₀)))) +
        S_B.realOperator (s - η) (Q_AB (S_B.realOperator η (Q_AB (S_A.realOperator s u₀))))))
  have hz_cont : Continuous z :=
    (continuous_realOperator_comp S_A continuous_id
      (Q_AB.continuous.comp (S_B.continuous_realOperator_apply u₀))).sub
      (continuous_realOperator_comp S_B continuous_id
        (Q_AB.continuous.comp (S_A.continuous_realOperator_apply u₀)))
  have hΦ_cont : ContinuousOn Φ (Icc 0 τ) :=
    (continuous_realOperator_comp S_C (continuous_const.sub continuous_id) hz_cont).continuousOn
  have hψ₁_int : IntervalIntegrable ψ₁ volume 0 τ :=
    (continuous_realOperator_comp S_C (continuous_const.sub continuous_id)
      ((continuous_realOperator_comp S_B continuous_id
        (Q_AAB.continuous.comp (S_A.continuous_realOperator_apply u₀))).sub
        (continuous_realOperator_comp S_A continuous_id
          (Q_BAB.continuous.comp (S_B.continuous_realOperator_apply u₀))))).intervalIntegrable
      (μ := volume) 0 τ
  have hψ₂_int : IntervalIntegrable ψ₂ volume 0 τ := by
    have hF : Continuous (Function.uncurry fun s η ↦
        S_A.realOperator (s - η) (Q_AB (S_A.realOperator η (Q_AB (S_B.realOperator s u₀)))) +
        S_B.realOperator (s - η) (Q_AB (S_B.realOperator η (Q_AB (S_A.realOperator s u₀))))) :=
      (continuous_realOperator_comp S_A (continuous_fst.sub continuous_snd)
        (Q_AB.continuous.comp (continuous_realOperator_comp S_A continuous_snd
          (Q_AB.continuous.comp ((S_B.continuous_realOperator_apply u₀).comp continuous_fst))))).add
        (continuous_realOperator_comp S_B (continuous_fst.sub continuous_snd)
          (Q_AB.continuous.comp (continuous_realOperator_comp S_B continuous_snd
            (Q_AB.continuous.comp ((S_A.continuous_realOperator_apply u₀).comp continuous_fst)))))
    exact (continuous_realOperator_comp S_C (continuous_const.sub continuous_id)
      (continuous_parametric_intervalIntegral hF)).intervalIntegrable (μ := volume) 0 τ
  have hderiv : ∀ s ∈ Ioo 0 τ, HasDerivWithinAt Φ (ψ₁ s + ψ₂ s) (Ioi s) s := by
    intro s hs
    have hs_mem : s ∈ Icc 0 τ := ⟨hs.1.le, hs.2.le⟩
    obtain ⟨hw₁_D, hw₂_D⟩ := hu_traj s hs_mem
    obtain ⟨hQ₁_traj, hQ₂_traj⟩ := hQ_traj s hs_mem
    obtain ⟨hw₁_A, hQw₁_A, hcomm_QA₁⟩ := hQA _ hw₁_D
    obtain ⟨hw₁_B, hQw₁_B, hcomm_QB₁⟩ := hQB _ hw₁_D
    obtain ⟨hw₂_A, hQw₂_A, hcomm_QA₂⟩ := hQA _ hw₂_D
    obtain ⟨hw₂_B, hQw₂_B, hcomm_QB₂⟩ := hQB _ hw₂_D
    have hz₁_D : z₁ s ∈ D := hQ₁_traj s ⟨hs.1.le, le_rfl⟩
    have hz₂_D : z₂ s ∈ D := hQ₂_traj s ⟨hs.1.le, le_rfl⟩
    obtain ⟨hz₁_A, hz₁_B, hz₁_C, hC_z₁⟩ := isGeneratorSumOn_iff.mp hsum _ hz₁_D
    obtain ⟨hz₂_A, hz₂_B, hz₂_C, hC_z₂⟩ := isGeneratorSumOn_iff.mp hsum _ hz₂_D
    rw [S_A.generator_domain] at hz₁_A hz₂_A
    rw [S_B.generator_domain] at hz₁_B hz₂_B
    rw [S_C.generator_domain] at hz₁_C hz₂_C
    have hz_C : z s ∈ S_C.domain := S_C.domain.sub_mem hz₁_C hz₂_C
    have hz₁_deriv := tendsto_semigroup_apply_curve_right S_A
      (w := fun r ↦ Q_AB (S_B.realOperator r u₀)) hs.1.le hQw₁_A
      ((Q_AB.continuous.continuousAt.tendsto.comp
        (tendsto_semigroup_diff_quot_right S_B hu₀_B hs.1.le)).congr fun r ↦ by
        simp [Function.comp_apply, map_smul, map_sub])
    have hz₂_deriv := tendsto_semigroup_apply_curve_right S_B
      (w := fun r ↦ Q_AB (S_A.realOperator r u₀)) hs.1.le hQw₂_B
      ((Q_AB.continuous.continuousAt.tendsto.comp
        (tendsto_semigroup_diff_quot_right S_A hu₀_A hs.1.le)).congr fun r ↦ by
        simp [Function.comp_apply, map_smul, map_sub])
    have ht1 := tendsto_semigroup_sub_apply S_C (τ := τ) (hz₁_deriv.sub hz₂_deriv)
    have ht2 := tendsto_semigroup_reverse_diff_quot_right S_C hz_C hs.2
    have hcomm1 := semigroup_commutator_eq_integral S_A S_B hQ hs.1.le hQ₁_traj
      ⟨g₁ s, hg₁_cont s hs_mem, hg₁_eq s hs_mem⟩
      (hvB := by rw [S_B.generator_domain]; exact hQw₁_B)
      (hAvB := by rw [S_B.generator_domain]; exact hz₁_B)
    have hcomm2 := commutator_semigroup_eq_integral S_A S_B hQ hs.1.le hQ₂_traj
      ⟨g₂ s, hg₂_cont s hs_mem, hg₂_eq s hs_mem⟩
      (hvA := by rw [S_A.generator_domain]; exact hQw₂_A)
      (hBvA := by rw [S_A.generator_domain]; exact hz₂_A)
    have hcomm2_flip : (∫ η in (0 : ℝ)..s, S_B.realOperator η
        (Q_AB (S_B.realOperator (s - η) (Q_AB (S_A.realOperator s u₀))))) =
        ∫ η in (0 : ℝ)..s, S_B.realOperator (s - η)
          (Q_AB (S_B.realOperator η (Q_AB (S_A.realOperator s u₀)))) := by
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun η ↦ S_B.realOperator (s - η)
          (Q_AB (S_B.realOperator η (Q_AB (S_A.realOperator s u₀))))) s (a := 0) (b := s)
      simpa only [sub_self, sub_zero, sub_sub_cancel] using hsub
    have hCz_eq : S_C.generator ⟨z s, by rw [S_C.generator_domain]; exact hz_C⟩ =
        (S_A.generator ⟨z₁ s, by rw [S_A.generator_domain]; exact hz₁_A⟩ +
          S_B.generator ⟨z₁ s, by rw [S_B.generator_domain]; exact hz₁_B⟩) -
        (S_A.generator ⟨z₂ s, by rw [S_A.generator_domain]; exact hz₂_A⟩ +
          S_B.generator ⟨z₂ s, by rw [S_B.generator_domain]; exact hz₂_B⟩) := by
      have hmk : (⟨z s, by rw [S_C.generator_domain]; exact hz_C⟩ : S_C.generator.domain) =
          ⟨z₁ s, by rw [S_C.generator_domain]; exact hz₁_C⟩ -
            ⟨z₂ s, by rw [S_C.generator_domain]; exact hz₂_C⟩ := Subtype.ext rfl
      rw [hmk, S_C.generator.map_sub, hC_z₁, hC_z₂]
    have hQB_apply : Q_AB (S_B.generator ⟨S_B.realOperator s u₀,
        by rw [S_B.generator_domain]; exact hw₁_B⟩) =
        S_B.generator ⟨Q_AB (S_B.realOperator s u₀),
          by rw [S_B.generator_domain]; exact hQw₁_B⟩ -
        Q_BAB (S_B.realOperator s u₀) := by rw [← hcomm_QB₁]; abel
    have hQA_apply : Q_AB (S_A.generator ⟨S_A.realOperator s u₀,
        by rw [S_A.generator_domain]; exact hw₂_A⟩) =
        S_A.generator ⟨Q_AB (S_A.realOperator s u₀),
          by rw [S_A.generator_domain]; exact hQw₂_A⟩ -
        Q_AAB (S_A.realOperator s u₀) := by rw [← hcomm_QA₂]; abel
    have hlim : S_C.realOperator (τ - s)
        ((S_A.generator ⟨z₁ s, by rw [S_A.generator_domain]; exact hz₁_A⟩ +
            S_A.realOperator s (Q_AB (S_B.generator ⟨S_B.realOperator s u₀,
              by rw [S_B.generator_domain]; exact hw₁_B⟩))) -
          (S_B.generator ⟨z₂ s, by rw [S_B.generator_domain]; exact hz₂_B⟩ +
            S_B.realOperator s (Q_AB (S_A.generator ⟨S_A.realOperator s u₀,
              by rw [S_A.generator_domain]; exact hw₂_A⟩)))) +
        -S_C.realOperator (τ - s)
          (S_C.generator ⟨z s, by rw [S_C.generator_domain]; exact hz_C⟩) = ψ₁ s + ψ₂ s := by
      simp only [ψ₁, ψ₂, ← map_neg, ← map_add]
      congr 1
      rw [hCz_eq, hQB_apply, hQA_apply, map_sub, map_sub]
      have hrearr : ((S_A.generator ⟨z₁ s, by rw [S_A.generator_domain]; exact hz₁_A⟩ +
            (S_A.realOperator s (S_B.generator ⟨Q_AB (S_B.realOperator s u₀),
              by rw [S_B.generator_domain]; exact hQw₁_B⟩) -
              S_A.realOperator s (Q_BAB (S_B.realOperator s u₀)))) -
          (S_B.generator ⟨z₂ s, by rw [S_B.generator_domain]; exact hz₂_B⟩ +
            (S_B.realOperator s (S_A.generator ⟨Q_AB (S_A.realOperator s u₀),
              by rw [S_A.generator_domain]; exact hQw₂_A⟩) -
              S_B.realOperator s (Q_AAB (S_A.realOperator s u₀))))) +
          -((S_A.generator ⟨z₁ s, by rw [S_A.generator_domain]; exact hz₁_A⟩ +
              S_B.generator ⟨z₁ s, by rw [S_B.generator_domain]; exact hz₁_B⟩) -
            (S_A.generator ⟨z₂ s, by rw [S_A.generator_domain]; exact hz₂_A⟩ +
              S_B.generator ⟨z₂ s, by rw [S_B.generator_domain]; exact hz₂_B⟩)) =
          (S_B.realOperator s (Q_AAB (S_A.realOperator s u₀)) -
            S_A.realOperator s (Q_BAB (S_B.realOperator s u₀))) +
          ((S_A.realOperator s (S_B.generator ⟨Q_AB (S_B.realOperator s u₀),
              by rw [S_B.generator_domain]; exact hQw₁_B⟩) -
            S_B.generator ⟨z₁ s, by rw [S_B.generator_domain]; exact hz₁_B⟩) +
           (S_A.generator ⟨z₂ s, by rw [S_A.generator_domain]; exact hz₂_A⟩ -
            S_B.realOperator s (S_A.generator ⟨Q_AB (S_A.realOperator s u₀),
              by rw [S_A.generator_domain]; exact hQw₂_A⟩))) := by abel
      rw [hrearr, hcomm1, hcomm2, hcomm2_flip]
      have hiA : IntervalIntegrable (fun η ↦ S_A.realOperator (s - η)
          (Q_AB (S_A.realOperator η (Q_AB (S_B.realOperator s u₀))))) volume 0 s :=
        (continuous_realOperator_comp S_A (continuous_const.sub continuous_id)
          (Q_AB.continuous.comp (S_A.continuous_realOperator_apply _))).intervalIntegrable
          (μ := volume) 0 s
      have hiB : IntervalIntegrable (fun η ↦ S_B.realOperator (s - η)
          (Q_AB (S_B.realOperator η (Q_AB (S_A.realOperator s u₀))))) volume 0 s :=
        (continuous_realOperator_comp S_B (continuous_const.sub continuous_id)
          (Q_AB.continuous.comp (S_B.continuous_realOperator_apply _))).intervalIntegrable
          (μ := volume) 0 s
      rw [← intervalIntegral.integral_add hiA hiB]
    rw [hasDerivWithinAt_iff_tendsto_slope, hsdiff s]
    refine (hlim ▸ (ht1.add ht2)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r _
    simp only [slope_def_module, Φ, z, z₁, z₂, map_smul, map_sub]
    module
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hτ hΦ_cont hderiv
    (hψ₁_int.add hψ₂_int)
  have hΦ0 : Φ 0 = 0 := by simp [Φ, z, z₁, z₂]
  have hΦτ : Φ τ = S_A.realOperator τ (Q_AB (S_B.realOperator τ u₀)) -
      S_B.realOperator τ (Q_AB (S_A.realOperator τ u₀)) := by simp [Φ, z, z₁, z₂]
  rw [hΦτ, hΦ0, sub_zero, intervalIntegral.integral_add hψ₁_int hψ₂_int] at hftc
  exact hftc.symm

/-- Expanded three-term integral representation of the palindromic Lie--Trotter splitting error
`E_PLT(A, B; t) u₀` separating the two `O(t^3)` double-commutator integrals from the `O(t^4)`
nested-commutator integral for `0 ≤ t`. -/
theorem palindromicLieTrotterError_eq_expanded_integral
    (S_A S_B S_C : StronglyContinuousSemigroup X)
    {Q_AB Q_AAB Q_BAB : X →L[ℝ] X} {D : Submodule ℝ X}
    (hsum : IsGeneratorSumOn S_A.generator S_B.generator S_C.generator D)
    (hQ : IsCommutatorOn S_A.generator S_B.generator Q_AB D)
    (hQA : ∀ x ∈ D, ∃ (hx : x ∈ S_A.domain) (hQx : Q_AB x ∈ S_A.domain),
      S_A.generator ⟨Q_AB x, by rw [S_A.generator_domain]; exact hQx⟩ -
        Q_AB (S_A.generator ⟨x, by rw [S_A.generator_domain]; exact hx⟩) = Q_AAB x)
    (hQB : ∀ x ∈ D, ∃ (hx : x ∈ S_B.domain) (hQx : Q_AB x ∈ S_B.domain),
      S_B.generator ⟨Q_AB x, by rw [S_B.generator_domain]; exact hQx⟩ -
        Q_AB (S_B.generator ⟨x, by rw [S_B.generator_domain]; exact hx⟩) = Q_BAB x)
    {u₀ : X} {t : ℝ} (ht : 0 ≤ t)
    (hu_AB : ∀ τ ∈ Set.Icc 0 t, S_B.realOperator τ u₀ ∈ D ∧
      ∀ ξ ∈ Set.Icc 0 τ, S_A.realOperator ξ (S_B.realOperator τ u₀) ∈ D)
    (hu_BA : ∀ τ ∈ Set.Icc 0 t, S_A.realOperator τ u₀ ∈ D ∧
      ∀ ξ ∈ Set.Icc 0 τ, S_B.realOperator ξ (S_A.realOperator τ u₀) ∈ D)
    (hQ_traj : ∀ s ∈ Set.Icc 0 t,
      (∀ η ∈ Set.Icc 0 s, S_A.realOperator η (Q_AB (S_B.realOperator s u₀)) ∈ D) ∧
      (∀ η ∈ Set.Icc 0 s, S_B.realOperator η (Q_AB (S_A.realOperator s u₀)) ∈ D))
    (hBA_cont : ∃ g₁ : ℝ → ℝ → X,
      (∀ τ ∈ Set.Icc 0 t, ContinuousOn (g₁ τ) (Set.Icc 0 τ)) ∧
      ∀ τ ∈ Set.Icc 0 t, ∀ ξ ∈ Set.Icc 0 τ,
        ∃ (hξ : S_A.realOperator ξ (S_B.realOperator τ u₀) ∈ S_A.domain)
          (hAξ : S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ u₀),
            by rw [S_A.generator_domain]; exact hξ⟩ ∈ S_B.domain),
          S_B.generator ⟨S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ u₀),
            by rw [S_A.generator_domain]; exact hξ⟩,
            by rw [S_B.generator_domain]; exact hAξ⟩ = g₁ τ ξ)
    (hAB_cont : ∃ g₂ : ℝ → ℝ → X,
      (∀ τ ∈ Set.Icc 0 t, ContinuousOn (g₂ τ) (Set.Icc 0 τ)) ∧
      ∀ τ ∈ Set.Icc 0 t, ∀ ξ ∈ Set.Icc 0 τ,
        ∃ (hξ : S_B.realOperator ξ (S_A.realOperator τ u₀) ∈ S_B.domain)
          (hBξ : S_B.generator ⟨S_B.realOperator ξ (S_A.realOperator τ u₀),
            by rw [S_B.generator_domain]; exact hξ⟩ ∈ S_A.domain),
          S_A.generator ⟨S_B.generator ⟨S_B.realOperator ξ (S_A.realOperator τ u₀),
            by rw [S_B.generator_domain]; exact hξ⟩,
            by rw [S_A.generator_domain]; exact hBξ⟩ = g₂ τ ξ)
    (hBA_Q_cont : ∃ g₃ : ℝ → ℝ → X,
      (∀ s ∈ Set.Icc 0 t, ContinuousOn (g₃ s) (Set.Icc 0 s)) ∧
      ∀ s ∈ Set.Icc 0 t, ∀ η ∈ Set.Icc 0 s,
        ∃ (hη : S_A.realOperator η (Q_AB (S_B.realOperator s u₀)) ∈ S_A.domain)
          (hAη : S_A.generator ⟨S_A.realOperator η (Q_AB (S_B.realOperator s u₀)),
            by rw [S_A.generator_domain]; exact hη⟩ ∈ S_B.domain),
          S_B.generator ⟨S_A.generator ⟨S_A.realOperator η (Q_AB (S_B.realOperator s u₀)),
            by rw [S_A.generator_domain]; exact hη⟩,
            by rw [S_B.generator_domain]; exact hAη⟩ = g₃ s η)
    (hAB_Q_cont : ∃ g₄ : ℝ → ℝ → X,
      (∀ s ∈ Set.Icc 0 t, ContinuousOn (g₄ s) (Set.Icc 0 s)) ∧
      ∀ s ∈ Set.Icc 0 t, ∀ η ∈ Set.Icc 0 s,
        ∃ (hη : S_B.realOperator η (Q_AB (S_A.realOperator s u₀)) ∈ S_B.domain)
          (hBη : S_B.generator ⟨S_B.realOperator η (Q_AB (S_A.realOperator s u₀)),
            by rw [S_B.generator_domain]; exact hη⟩ ∈ S_A.domain),
          S_A.generator ⟨S_B.generator ⟨S_B.realOperator η (Q_AB (S_A.realOperator s u₀)),
            by rw [S_B.generator_domain]; exact hη⟩,
            by rw [S_A.generator_domain]; exact hBη⟩ = g₄ s η) :
    palindromicLieTrotterError S_A S_B S_C t u₀ =
      (1 / 4 : ℝ) • (∫ ξ in (0 : ℝ)..t, (t ^ 2 - ξ ^ 2) • S_C.realOperator (t - ξ)
        (S_B.realOperator ξ (Q_AAB (S_A.realOperator ξ u₀)) -
          S_A.realOperator ξ (Q_BAB (S_B.realOperator ξ u₀)))) -
      (1 / 2 : ℝ) • (∫ τ in (0 : ℝ)..t, S_C.realOperator (t - τ)
        (∫ ξ in (0 : ℝ)..τ, (τ - ξ) •
          (S_A.realOperator (τ - ξ) (Q_AAB (S_A.realOperator ξ (S_B.realOperator τ u₀))) -
            S_B.realOperator (τ - ξ) (Q_BAB (S_B.realOperator ξ (S_A.realOperator τ u₀)))))) +
      (1 / 4 : ℝ) • (∫ ξ in (0 : ℝ)..t, (t ^ 2 - ξ ^ 2) • S_C.realOperator (t - ξ)
        (∫ η in (0 : ℝ)..ξ,
          (S_A.realOperator (ξ - η) (Q_AB (S_A.realOperator η (Q_AB (S_B.realOperator ξ u₀)))) +
            S_B.realOperator (ξ - η)
              (Q_AB (S_B.realOperator η (Q_AB (S_A.realOperator ξ u₀))))))) := by
  rw [palindromicLieTrotterError_eq_double_integral S_A S_B S_C hsum hQ hQA hQB ht
    hu_AB hu_BA hBA_cont hAB_cont]
  obtain ⟨g₃, hg₃_cont, hg₃_eq⟩ := hBA_Q_cont
  obtain ⟨g₄, hg₄_cont, hg₄_eq⟩ := hAB_Q_cont
  let G₁ : ℝ → X := fun ξ ↦ S_C.realOperator (t - ξ)
    (S_B.realOperator ξ (Q_AAB (S_A.realOperator ξ u₀)) -
      S_A.realOperator ξ (Q_BAB (S_B.realOperator ξ u₀)))
  let G₂ : ℝ → X := fun ξ ↦ S_C.realOperator (t - ξ)
    (∫ η in (0 : ℝ)..ξ,
      (S_A.realOperator (ξ - η) (Q_AB (S_A.realOperator η (Q_AB (S_B.realOperator ξ u₀)))) +
        S_B.realOperator (ξ - η) (Q_AB (S_B.realOperator η (Q_AB (S_A.realOperator ξ u₀))))))
  have hG₁_cont : Continuous G₁ :=
    continuous_realOperator_comp S_C (continuous_const.sub continuous_id)
      ((continuous_realOperator_comp S_B continuous_id
        (Q_AAB.continuous.comp (S_A.continuous_realOperator_apply u₀))).sub
        (continuous_realOperator_comp S_A continuous_id
          (Q_BAB.continuous.comp (S_B.continuous_realOperator_apply u₀))))
  have hG₂_cont : Continuous G₂ := by
    have hF : Continuous (Function.uncurry fun ξ η ↦
        S_A.realOperator (ξ - η) (Q_AB (S_A.realOperator η (Q_AB (S_B.realOperator ξ u₀)))) +
        S_B.realOperator (ξ - η) (Q_AB (S_B.realOperator η (Q_AB (S_A.realOperator ξ u₀))))) :=
      (continuous_realOperator_comp S_A (continuous_fst.sub continuous_snd)
        (Q_AB.continuous.comp (continuous_realOperator_comp S_A continuous_snd
          (Q_AB.continuous.comp ((S_B.continuous_realOperator_apply u₀).comp continuous_fst))))).add
        (continuous_realOperator_comp S_B (continuous_fst.sub continuous_snd)
          (Q_AB.continuous.comp (continuous_realOperator_comp S_B continuous_snd
            (Q_AB.continuous.comp ((S_A.continuous_realOperator_apply u₀).comp continuous_fst)))))
    exact continuous_realOperator_comp S_C (continuous_const.sub continuous_id)
      (continuous_parametric_intervalIntegral hF)
  have hfirst_congr : ∀ τ ∈ uIcc 0 t,
      τ • S_C.realOperator (t - τ)
        (S_A.realOperator τ (Q_AB (S_B.realOperator τ u₀)) -
          S_B.realOperator τ (Q_AB (S_A.realOperator τ u₀))) =
      τ • (∫ ξ in (0 : ℝ)..τ, G₁ ξ) + τ • (∫ ξ in (0 : ℝ)..τ, G₂ ξ) := by
    intro τ hτ
    rw [uIcc_of_le ht] at hτ
    have hsub_icc : ∀ s ∈ Icc 0 τ, s ∈ Icc 0 t := fun s hs ↦ ⟨hs.1, hs.2.trans hτ.2⟩
    have hR := commutedSemigroup_diff_eq_integral S_A S_B S_C hsum hQ hQA hQB hτ.1
      (fun s hs ↦ ⟨(hu_AB s (hsub_icc s hs)).1, (hu_BA s (hsub_icc s hs)).1⟩)
      (fun s hs ↦ hQ_traj s (hsub_icc s hs))
      ⟨g₃, fun s hs ↦ hg₃_cont s (hsub_icc s hs), fun s hs ↦ hg₃_eq s (hsub_icc s hs)⟩
      ⟨g₄, fun s hs ↦ hg₄_cont s (hsub_icc s hs), fun s hs ↦ hg₄_eq s (hsub_icc s hs)⟩
    rw [hR, map_add, smul_add]
    congr 1
    · congr 1
      have hi₁ : IntervalIntegrable (fun ξ ↦ S_C.realOperator (τ - ξ)
          (S_B.realOperator ξ (Q_AAB (S_A.realOperator ξ u₀)) -
            S_A.realOperator ξ (Q_BAB (S_B.realOperator ξ u₀)))) volume 0 τ :=
        (continuous_realOperator_comp S_C (continuous_const.sub continuous_id)
          ((continuous_realOperator_comp S_B continuous_id
            (Q_AAB.continuous.comp (S_A.continuous_realOperator_apply u₀))).sub
            (continuous_realOperator_comp S_A continuous_id
              (Q_BAB.continuous.comp (S_B.continuous_realOperator_apply u₀))))).intervalIntegrable
          (μ := volume) 0 τ
      rw [← ContinuousLinearMap.intervalIntegral_comp_comm (S_C.realOperator (t - τ)) hi₁]
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [uIcc_of_le hτ.1] at hξ
      have hsum_t : (t - τ) + (τ - ξ) = t - ξ := by ring
      rw [← S_C.realOperator_add_apply (t - τ) (τ - ξ) (sub_nonneg.mpr hτ.2)
        (sub_nonneg.mpr hξ.2), hsum_t]
    · congr 1
      have hi₂ : IntervalIntegrable (fun ξ ↦ S_C.realOperator (τ - ξ)
          (∫ η in (0 : ℝ)..ξ,
            (S_A.realOperator (ξ - η) (Q_AB (S_A.realOperator η (Q_AB (S_B.realOperator ξ u₀)))) +
              S_B.realOperator (ξ - η)
                (Q_AB (S_B.realOperator η (Q_AB (S_A.realOperator ξ u₀))))))) volume 0 τ := by
        have hF : Continuous (Function.uncurry fun ξ η ↦
            S_A.realOperator (ξ - η) (Q_AB (S_A.realOperator η (Q_AB (S_B.realOperator ξ u₀)))) +
            S_B.realOperator (ξ - η) (Q_AB (S_B.realOperator η (Q_AB (S_A.realOperator ξ u₀))))) :=
          (continuous_realOperator_comp S_A (continuous_fst.sub continuous_snd)
            (Q_AB.continuous.comp (continuous_realOperator_comp S_A continuous_snd
              (Q_AB.continuous.comp
                ((S_B.continuous_realOperator_apply u₀).comp continuous_fst))))).add
            (continuous_realOperator_comp S_B (continuous_fst.sub continuous_snd)
              (Q_AB.continuous.comp (continuous_realOperator_comp S_B continuous_snd
                (Q_AB.continuous.comp
                  ((S_A.continuous_realOperator_apply u₀).comp continuous_fst)))))
        exact (continuous_realOperator_comp S_C (continuous_const.sub continuous_id)
          (continuous_parametric_intervalIntegral hF)).intervalIntegrable (μ := volume) 0 τ
      rw [← ContinuousLinearMap.intervalIntegral_comp_comm (S_C.realOperator (t - τ)) hi₂]
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [uIcc_of_le hτ.1] at hξ
      have hsum_t : (t - τ) + (τ - ξ) = t - ξ := by ring
      rw [← S_C.realOperator_add_apply (t - τ) (τ - ξ) (sub_nonneg.mpr hτ.2)
        (sub_nonneg.mpr hξ.2), hsum_t]
  have hI₁_int : IntervalIntegrable (fun τ ↦ τ • ∫ ξ in (0 : ℝ)..τ, G₁ ξ) volume 0 t :=
    (continuous_id.smul
      (continuous_parametric_intervalIntegral (F := fun _ ξ ↦ G₁ ξ)
        (hG₁_cont.comp continuous_snd))).intervalIntegrable (μ := volume) 0 t
  have hI₂_int : IntervalIntegrable (fun τ ↦ τ • ∫ ξ in (0 : ℝ)..τ, G₂ ξ) volume 0 t :=
    (continuous_id.smul
      (continuous_parametric_intervalIntegral (F := fun _ ξ ↦ G₂ ξ)
        (hG₂_cont.comp continuous_snd))).intervalIntegrable (μ := volume) 0 t
  rw [intervalIntegral.integral_congr hfirst_congr, intervalIntegral.integral_add hI₁_int hI₂_int,
    intervalIntegral_tau_triangle_swap hG₁_cont ht, intervalIntegral_tau_triangle_swap hG₂_cont ht,
    smul_add, smul_smul, smul_smul]
  norm_num only
  abel

end PalindromicLieTrotter

/-! ### 3. Strang Error Expression -/

section Strang

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Double-integral Duhamel representation of the Strang splitting error `E_S(A, B; t) u₀` in
terms of the nested commutators `[A, [A, B]]` and `[B, [A, B]]` for `0 ≤ t`. -/
theorem strangError_eq_double_integral (S_A S_B S_C : StronglyContinuousSemigroup X)
    {Q_AB Q_AAB Q_BAB : X →L[ℝ] X} {D : Submodule ℝ X}
    (hsum : IsGeneratorSumOn S_A.generator S_B.generator S_C.generator D)
    (hQ : IsCommutatorOn S_A.generator S_B.generator Q_AB D)
    (hQA : ∀ x ∈ D, ∃ (hx : x ∈ S_A.domain) (hQx : Q_AB x ∈ S_A.domain),
      S_A.generator ⟨Q_AB x, by rw [S_A.generator_domain]; exact hQx⟩ -
        Q_AB (S_A.generator ⟨x, by rw [S_A.generator_domain]; exact hx⟩) = Q_AAB x)
    (hQB : ∀ x ∈ D, ∃ (hx : x ∈ S_B.domain) (hQx : Q_AB x ∈ S_B.domain),
      S_B.generator ⟨Q_AB x, by rw [S_B.generator_domain]; exact hQx⟩ -
        Q_AB (S_B.generator ⟨x, by rw [S_B.generator_domain]; exact hx⟩) = Q_BAB x)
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
            (S_A.realOperator (τ / 2) u₀)), by rw [S_A.generator_domain]; exact hξ⟩ ∈
            S_B.domain),
          S_B.generator ⟨S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ
            (S_A.realOperator (τ / 2) u₀)), by rw [S_A.generator_domain]; exact hξ⟩,
            by rw [S_B.generator_domain]; exact hAξ⟩ = g₁ τ ξ)
    (hAB_cont : ∃ g₂ : ℝ → ℝ → X,
      (∀ τ ∈ Set.Icc 0 t, ContinuousOn (g₂ τ) (Set.Icc 0 τ)) ∧
      ∀ τ ∈ Set.Icc 0 t, ∀ ξ ∈ Set.Icc 0 τ,
        ∃ (hξ : S_B.realOperator ξ (S_A.realOperator (τ / 2) u₀) ∈ S_B.domain)
          (hBξ : S_B.generator ⟨S_B.realOperator ξ (S_A.realOperator (τ / 2) u₀),
            by rw [S_B.generator_domain]; exact hξ⟩ ∈ S_A.domain),
          S_A.generator ⟨S_B.generator ⟨S_B.realOperator ξ (S_A.realOperator (τ / 2) u₀),
            by rw [S_B.generator_domain]; exact hξ⟩,
            by rw [S_A.generator_domain]; exact hBξ⟩ = g₂ τ ξ) :
    strangError S_A S_B S_C t u₀ =
      -(1 / 4 : ℝ) • ∫ τ in (0 : ℝ)..t, S_C.realOperator (t - τ)
        (∫ η in (0 : ℝ)..τ, (τ - η) •
          (S_A.realOperator ((τ - η) / 2)
              (Q_AAB (S_A.realOperator (η / 2)
                (S_B.realOperator τ (S_A.realOperator (τ / 2) u₀)))) +
            (2 : ℝ) • S_A.realOperator (τ / 2)
              (S_B.realOperator η
                (Q_BAB (S_B.realOperator (τ - η) (S_A.realOperator (τ / 2) u₀)))))) := by
  rw [strangError_eq_integral_half_commutators S_A S_B S_C hsum hQ ht hu hBA_cont hAB_cont]
  let w : ℝ → X := fun τ ↦ S_A.realOperator (τ / 2) u₀
  let v : ℝ → X := fun τ ↦ S_B.realOperator τ (w τ)
  let I₁ : ℝ → X := fun τ ↦ S_C.realOperator (t - τ)
    ((1 / 2 : ℝ) • ∫ ξ in (0 : ℝ)..τ, S_A.realOperator ((τ - ξ) / 2)
      (Q_AB (S_A.realOperator (ξ / 2) (v τ))))
  let I₂ : ℝ → X := fun τ ↦ S_C.realOperator (t - τ)
    (S_A.realOperator (τ / 2) (∫ ξ in (0 : ℝ)..τ, S_B.realOperator ξ
      (Q_AB (S_B.realOperator (τ - ξ) (w τ)))))
  have hw_cont : Continuous w :=
    (S_A.continuous_realOperator_apply u₀).comp (continuous_id.div_const 2)
  have hv_cont : Continuous v := continuous_realOperator_comp S_B continuous_id hw_cont
  have hI₁_int : IntervalIntegrable I₁ volume 0 t := by
    have hF : Continuous (Function.uncurry fun τ ξ ↦ S_A.realOperator ((τ - ξ) / 2)
        (Q_AB (S_A.realOperator (ξ / 2) (v τ)))) :=
      continuous_realOperator_comp S_A ((continuous_fst.sub continuous_snd).div_const 2)
        (Q_AB.continuous.comp (continuous_realOperator_comp S_A
          (continuous_snd.div_const 2) (hv_cont.comp continuous_fst)))
    exact (continuous_realOperator_comp S_C (continuous_const.sub continuous_id)
      ((continuous_parametric_intervalIntegral hF).const_smul (1 / 2 : ℝ))).intervalIntegrable
      (μ := volume) 0 t
  have hI₂_int : IntervalIntegrable I₂ volume 0 t := by
    have hF : Continuous (Function.uncurry fun τ ξ ↦ S_B.realOperator ξ
        (Q_AB (S_B.realOperator (τ - ξ) (w τ)))) :=
      continuous_realOperator_comp S_B continuous_snd
        (Q_AB.continuous.comp (continuous_realOperator_comp S_B
          (continuous_fst.sub continuous_snd) (hw_cont.comp continuous_fst)))
    exact (continuous_realOperator_comp S_C (continuous_const.sub continuous_id)
      (continuous_realOperator_comp S_A (continuous_id.div_const 2)
        (continuous_parametric_intervalIntegral hF))).intervalIntegrable (μ := volume) 0 t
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
  have hterm1 : (1 / 2 : ℝ) • ∫ ξ in (0 : ℝ)..τ, S_A.realOperator ((τ - ξ) / 2)
      (Q_AB (S_A.realOperator (ξ / 2) (v τ))) =
      ((1 / 2 : ℝ) * τ) • S_A.realOperator (τ / 2) (Q_AB (v τ)) -
      (1 / 4 : ℝ) • ∫ η in (0 : ℝ)..τ, (τ - η) • S_A.realOperator ((τ - η) / 2)
        (Q_AAB (S_A.realOperator (η / 2) (v τ))) := by
    have hξ_congr : ∀ ξ ∈ uIcc 0 τ,
        S_A.realOperator ((τ - ξ) / 2) (Q_AB (S_A.realOperator (ξ / 2) (v τ))) =
        S_A.realOperator (τ / 2) (Q_AB (v τ)) -
          (1 / 2 : ℝ) • ∫ η in (0 : ℝ)..ξ, S_A.realOperator ((τ - η) / 2)
            (Q_AAB (S_A.realOperator (η / 2) (v τ))) := by
      intro ξ hξ
      rw [uIcc_of_le hτ.1] at hξ
      have hconj := semigroup_conj_left_eq_sub_integral S_A hQA hv_half_traj
        (div_nonneg hξ.1 zero_le_two) (div_le_div_of_nonneg_right hξ.2 zero_le_two)
      have hhalf_sub : τ / 2 - ξ / 2 = (τ - ξ) / 2 := by ring
      rw [hhalf_sub] at hconj
      rw [hconj]
      congr 1
      have hscale := intervalIntegral.integral_comp_div
        (fun s ↦ S_A.realOperator (τ / 2 - s) (Q_AAB (S_A.realOperator s (v τ))))
        (two_ne_zero (α := ℝ)) (a := 0) (b := ξ)
      rw [zero_div] at hscale
      have heq_fn : (fun η ↦ S_A.realOperator (τ / 2 - η / 2)
          (Q_AAB (S_A.realOperator (η / 2) (v τ)))) =
          (fun η ↦ S_A.realOperator ((τ - η) / 2)
          (Q_AAB (S_A.realOperator (η / 2) (v τ)))) := by ext η; ring_nf
      rw [heq_fn] at hscale
      have hsmul := congrArg ((1 / 2 : ℝ) • ·) hscale
      rw [smul_smul] at hsmul
      norm_num only at hsmul
      rw [one_smul] at hsmul
      exact hsmul.symm
    have hG₁_cont : Continuous (fun η ↦ S_A.realOperator ((τ - η) / 2)
        (Q_AAB (S_A.realOperator (η / 2) (v τ)))) :=
      continuous_realOperator_comp S_A ((continuous_const.sub continuous_id).div_const 2)
        (Q_AAB.continuous.comp (continuous_realOperator_comp S_A
          (continuous_id.div_const 2) continuous_const))
    have hint_G₁ : IntervalIntegrable
        (fun ξ ↦ (1 / 2 : ℝ) • ∫ η in (0 : ℝ)..ξ, S_A.realOperator ((τ - η) / 2)
          (Q_AAB (S_A.realOperator (η / 2) (v τ)))) volume 0 τ :=
      ((continuous_parametric_intervalIntegral
        (F := fun _ η ↦ S_A.realOperator ((τ - η) / 2)
          (Q_AAB (S_A.realOperator (η / 2) (v τ))))
        (hG₁_cont.comp continuous_snd)).const_smul
        (1 / 2 : ℝ)).intervalIntegrable (μ := volume) 0 τ
    rw [intervalIntegral.integral_congr hξ_congr,
      intervalIntegral.integral_sub intervalIntegrable_const hint_G₁,
      intervalIntegral.integral_const, sub_zero, intervalIntegral.integral_smul,
      intervalIntegral_triangle_swap hG₁_cont hτ.1, smul_sub, smul_smul, smul_smul]
    norm_num only
  have hterm2 : (1 / 2 : ℝ) • S_A.realOperator (τ / 2) (∫ ξ in (0 : ℝ)..τ, S_B.realOperator ξ
      (Q_AB (S_B.realOperator (τ - ξ) (w τ)))) =
      ((1 / 2 : ℝ) * τ) • S_A.realOperator (τ / 2) (Q_AB (v τ)) +
      (1 / 2 : ℝ) • ∫ η in (0 : ℝ)..τ, (τ - η) • S_A.realOperator (τ / 2)
        (S_B.realOperator η (Q_BAB (S_B.realOperator (τ - η) (w τ)))) := by
    have hξ_congr : ∀ ξ ∈ uIcc 0 τ,
        S_B.realOperator ξ (Q_AB (S_B.realOperator (τ - ξ) (w τ))) =
        Q_AB (v τ) + ∫ η in (0 : ℝ)..ξ, S_B.realOperator η
          (Q_BAB (S_B.realOperator (τ - η) (w τ))) := by
      intro ξ hξ
      rw [uIcc_of_le hτ.1] at hξ
      exact semigroup_conj_right_eq_add_integral S_B hQB hv_traj hξ.1 hξ.2
    have hG₂_cont : Continuous (fun η ↦ S_B.realOperator η
        (Q_BAB (S_B.realOperator (τ - η) (w τ)))) :=
      continuous_realOperator_comp S_B continuous_id
        (Q_BAB.continuous.comp (continuous_realOperator_comp S_B
          (continuous_const.sub continuous_id) continuous_const))
    have hint_G₂ : IntervalIntegrable
        (fun ξ ↦ ∫ η in (0 : ℝ)..ξ, S_B.realOperator η
          (Q_BAB (S_B.realOperator (τ - η) (w τ)))) volume 0 τ :=
      (continuous_parametric_intervalIntegral
        (F := fun _ η ↦ S_B.realOperator η
          (Q_BAB (S_B.realOperator (τ - η) (w τ))))
        (hG₂_cont.comp continuous_snd)).intervalIntegrable (μ := volume) 0 τ
    have hint_swap : IntervalIntegrable
        (fun η ↦ (τ - η) • S_B.realOperator η
          (Q_BAB (S_B.realOperator (τ - η) (w τ)))) volume 0 τ :=
      ((continuous_const.sub continuous_id).smul hG₂_cont).intervalIntegrable (μ := volume) 0 τ
    rw [intervalIntegral.integral_congr hξ_congr,
      intervalIntegral.integral_add intervalIntegrable_const hint_G₂,
      intervalIntegral.integral_const, sub_zero,
      intervalIntegral_triangle_swap hG₂_cont hτ.1, map_add, map_smul,
      ← ContinuousLinearMap.intervalIntegral_comp_comm (S_A.realOperator (τ / 2)) hint_swap,
      smul_add, smul_smul]
    congr 2
    refine intervalIntegral.integral_congr fun η _ ↦ ?_
    rw [map_smul]
  have h2 : (1 / 2 : ℝ) • I₂ τ = S_C.realOperator (t - τ)
      ((1 / 2 : ℝ) • S_A.realOperator (τ / 2) (∫ ξ in (0 : ℝ)..τ, S_B.realOperator ξ
        (Q_AB (S_B.realOperator (τ - ξ) (w τ))))) :=
    (map_smul (S_C.realOperator (t - τ)) (1 / 2 : ℝ) _).symm
  rw [h2]
  dsimp only [I₁]
  rw [hterm1, hterm2, map_sub, map_add, map_smul, map_smul, map_smul, ← map_smul]
  have hcancel : (S_C.realOperator (t - τ)
        (((1 / 2 : ℝ) * τ) • S_A.realOperator (τ / 2) (Q_AB (v τ))) -
      (1 / 4 : ℝ) • S_C.realOperator (t - τ)
        (∫ η in (0 : ℝ)..τ, (τ - η) • S_A.realOperator ((τ - η) / 2)
          (Q_AAB (S_A.realOperator (η / 2) (v τ))))) -
      (S_C.realOperator (t - τ)
        (((1 / 2 : ℝ) * τ) • S_A.realOperator (τ / 2) (Q_AB (v τ))) +
      (1 / 2 : ℝ) • S_C.realOperator (t - τ)
        (∫ η in (0 : ℝ)..τ, (τ - η) • S_A.realOperator (τ / 2)
          (S_B.realOperator η (Q_BAB (S_B.realOperator (τ - η) (w τ)))))) =
      -(1 / 4 : ℝ) • S_C.realOperator (t - τ)
        ((∫ η in (0 : ℝ)..τ, (τ - η) • S_A.realOperator ((τ - η) / 2)
          (Q_AAB (S_A.realOperator (η / 2) (v τ)))) +
         (2 : ℝ) • (∫ η in (0 : ℝ)..τ, (τ - η) • S_A.realOperator (τ / 2)
          (S_B.realOperator η (Q_BAB (S_B.realOperator (τ - η) (w τ)))))) := by
    simp only [map_add, map_smul, smul_add, smul_smul]
    norm_num only
    module
  rw [hcancel]
  congr 2
  have ha_int : IntervalIntegrable (fun η ↦ (τ - η) • S_A.realOperator ((τ - η) / 2)
      (Q_AAB (S_A.realOperator (η / 2) (v τ)))) volume 0 τ :=
    ((continuous_const.sub continuous_id).smul
      (continuous_realOperator_comp S_A ((continuous_const.sub continuous_id).div_const 2)
        (Q_AAB.continuous.comp (continuous_realOperator_comp S_A
          (continuous_id.div_const 2) continuous_const)))).intervalIntegrable (μ := volume) 0 τ
  have hb_int : IntervalIntegrable (fun η ↦ (2 : ℝ) • ((τ - η) • S_A.realOperator (τ / 2)
      (S_B.realOperator η (Q_BAB (S_B.realOperator (τ - η) (w τ)))))) volume 0 τ :=
    (((continuous_const.sub continuous_id).smul
      (continuous_realOperator_comp S_A continuous_const
        (continuous_realOperator_comp S_B continuous_id
          (Q_BAB.continuous.comp (continuous_realOperator_comp S_B
            (continuous_const.sub continuous_id) continuous_const))))).const_smul
      (2 : ℝ)).intervalIntegrable (μ := volume) 0 τ
  rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_add ha_int hb_int]
  refine intervalIntegral.integral_congr fun η _ ↦ ?_
  dsimp only [v, w]
  rw [smul_add, smul_comm]

end Strang

end Papers.arxiv_2401_06635

end
