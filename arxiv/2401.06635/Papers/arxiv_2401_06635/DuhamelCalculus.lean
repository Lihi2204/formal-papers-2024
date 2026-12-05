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

public import PaperLib.Analysis.Semigroups.Duhamel
public import Papers.arxiv_2401_06635.Defs

/-!
# Semigroup Duhamel, Commutator, and Triangle-Swap Calculus

Positive-time conjugated-orbit identities, commutator variation-of-constants formulas, Duhamel
integral representations for the Lie--Trotter and Strang splitting errors, and Fubini
triangle-swap identities for strongly continuous semigroups on a real Banach space.

## Main declarations

* `Papers.arxiv_2401_06635.semigroup_conj_left_eq_sub_integral`,
  `Papers.arxiv_2401_06635.semigroup_conj_right_eq_add_integral`: positive-time conjugated-orbit
  integral expansions avoiding negative-time exponentials.
* `Papers.arxiv_2401_06635.semigroup_commutator_eq_integral`,
  `Papers.arxiv_2401_06635.commutator_semigroup_eq_integral`: Duhamel integral representations
  for `[e^{τ A}, B]` and `[A, e^{τ B}]`.
* `Papers.arxiv_2401_06635.lieTrotterError_eq_integral_commutator`,
  `Papers.arxiv_2401_06635.strangError_eq_integral_half_commutators`: double-integral
  representations of the Lie--Trotter and Strang splitting errors in terms of `[A, B]`.
* `Papers.arxiv_2401_06635.intervalIntegral_triangle_swap`,
  `Papers.arxiv_2401_06635.intervalIntegral_tau_triangle_swap`: Fubini triangle-swap formulas.

## Source correspondence

* `Paper1.tex` (`arXiv:2401.06635`, Section 2, Theorem 2.1
  `\label{eq:2.1}`, Section 2.2, and Section 2.3).

## Formalization Notes

None in this module. All results are verified under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped Topology

namespace Papers.arxiv_2401_06635

section CalculusHelpers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [NormedSpace ℝ X] [CompleteSpace X] in
private lemma integrableOn_Ioc_of_continuousOn {φ : ℝ → X} (t : ℝ)
    (hφ : ContinuousOn φ (Icc 0 t)) : IntegrableOn φ (Ioc 0 t) volume :=
  (hφ.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

private lemma closed_setIntegral_Ioc_mem_domain {A : X →ₗ.[ℝ] X} (hA : A.IsClosed)
    {φ ψ : ℝ → X} {t : ℝ} (hφ : ContinuousOn φ (Icc 0 t)) (hψ : ContinuousOn ψ (Icc 0 t))
    (hmem : ∀ s : ℝ, 0 ≤ s → s ≤ t → ∃ hs : φ s ∈ A.domain, A ⟨φ s, hs⟩ = ψ s) :
    ∃ hdom : (∫ s in Ioc 0 t, φ s) ∈ A.domain,
      A ⟨∫ s in Ioc 0 t, φ s, hdom⟩ = ∫ s in Ioc 0 t, ψ s := by
  classical
  let φ₀ : ℝ → X := fun s ↦ if 0 ≤ s ∧ s ≤ t then φ s else 0
  let ψ₀ : ℝ → X := fun s ↦ if 0 ≤ s ∧ s ≤ t then ψ s else 0
  have hφ_eq : EqOn φ φ₀ (Ioc 0 t) := fun s hs ↦ by simp [φ₀, hs.1.le, hs.2]
  have hψ_eq : EqOn ψ ψ₀ (Ioc 0 t) := fun s hs ↦ by simp [ψ₀, hs.1.le, hs.2]
  have hgraph : ∀ s, (φ₀ s, ψ₀ s) ∈ A.graph := fun s ↦ by
    by_cases hs : 0 ≤ s ∧ s ≤ t
    · obtain ⟨hdom_s, heq_s⟩ := hmem s hs.1 hs.2
      simp only [φ₀, ψ₀, ite_eq_left_iff.mpr fun h ↦ absurd hs h, ← heq_s]
      exact A.mem_graph ⟨φ s, hdom_s⟩
    · simp only [φ₀, ψ₀, ite_eq_right_iff.mpr fun h ↦ absurd h hs]
      exact A.graph.zero_mem
  have : CompleteSpace A.graph := hA.isComplete.completeSpace_coe
  let g : ℝ → A.graph := fun s ↦ ⟨(φ₀ s, ψ₀ s), hgraph s⟩
  have hiso : Isometry (Subtype.val : A.graph → X × X) := isometry_subtype_coe
  have hφ₀_int : IntegrableOn φ₀ (Ioc 0 t) volume :=
    (integrableOn_Ioc_of_continuousOn t hφ).congr_fun hφ_eq measurableSet_Ioc
  have hψ₀_int : IntegrableOn ψ₀ (Ioc 0 t) volume :=
    (integrableOn_Ioc_of_continuousOn t hψ).congr_fun hψ_eq measurableSet_Ioc
  have hg : IntegrableOn g (Ioc 0 t) volume := by
    rw [IntegrableOn,
      ← hiso.lipschitzWith.integrable_comp_iff_of_antilipschitz hiso.antilipschitzWith rfl]
    exact hφ₀_int.prodMk hψ₀_int
  have hp : (∫ s in Ioc 0 t, (φ₀ s, ψ₀ s)) ∈ A.graph := by
    have heq : ∫ s in Ioc 0 t, (φ₀ s, ψ₀ s) = A.graph.subtypeL (∫ s in Ioc 0 t, g s) :=
      A.graph.subtypeL.integral_comp_comm hg
    exact heq ▸ (∫ s in Ioc 0 t, g s).property
  rw [integral_pair hφ₀_int hψ₀_int] at hp
  obtain ⟨z, hz1, hz2⟩ := (LinearPMap.mem_graph_iff A).mp hp
  dsimp only at hz1 hz2
  have hint_φ : ∫ s in Ioc 0 t, φ₀ s = ∫ s in Ioc 0 t, φ s :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ (hφ_eq hs).symm
  have hint_ψ : ∫ s in Ioc 0 t, ψ₀ s = ∫ s in Ioc 0 t, ψ s :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ (hψ_eq hs).symm
  have hdom : (∫ s in Ioc 0 t, φ s) ∈ A.domain := hint_φ ▸ (hz1 ▸ z.property)
  refine ⟨hdom, ?_⟩
  calc A ⟨∫ s in Ioc 0 t, φ s, hdom⟩
      = A z := congrArg A (Subtype.ext (hint_φ.symm.trans hz1.symm))
    _ = ∫ s in Ioc 0 t, ψ₀ s := hz2
    _ = ∫ s in Ioc 0 t, ψ s := hint_ψ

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

omit [CompleteSpace X] in
private lemma tendsto_semigroup_diff_quot_orbit_right (S : StronglyContinuousSemigroup X)
    {w : X} {η : ℝ} (hη : 0 ≤ η) (hη_dom : S.realOperator η w ∈ S.domain) :
    Tendsto (fun u ↦ (u - η)⁻¹ • (S.realOperator u w - S.realOperator η w))
      (𝓝[>] η) (𝓝 (S.generator ⟨S.realOperator η w,
        by rw [S.generator_domain]; exact hη_dom⟩)) := by
  have hsdiff : Ioi (0 : ℝ) \ {0} = Ioi 0 := Set.sdiff_singleton_eq_self (lt_irrefl 0)
  have h0_dom : S.realOperator 0 (S.realOperator η w) ∈ S.domain := by
    rwa [S.realOperator_zero_apply]
  have h0 := (S.realOperator_hasDerivWithinAt (le_rfl : (0 : ℝ) ≤ 0) h0_dom).mono
    Ioi_subset_Ici_self
  rw [hasDerivWithinAt_iff_tendsto_slope, hsdiff] at h0
  have hgen_eq : S.generator ⟨S.realOperator 0 (S.realOperator η w),
      by rw [S.generator_domain]; exact h0_dom⟩ =
      S.generator ⟨S.realOperator η w, by rw [S.generator_domain]; exact hη_dom⟩ :=
    congrArg S.generator (Subtype.ext (S.realOperator_zero_apply _))
  rw [hgen_eq] at h0
  have hshift : Tendsto (fun u : ℝ ↦ u - η) (𝓝[>] η) (𝓝[>] 0) := by
    have hsub0 : Tendsto (fun u : ℝ ↦ u - η) (𝓝[>] η) (𝓝 (η - η)) :=
      ((continuous_id.sub continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa only [sub_self] using hsub0, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u (hu : η < u)
    exact sub_pos.mpr hu
  refine (h0.comp hshift).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : η < u)
  dsimp only [Function.comp_apply]
  rw [slope_def_module, sub_zero, S.realOperator_zero_apply,
    ← S.realOperator_add_apply (u - η) η (sub_nonneg.mpr hu.le) hη w, sub_add_cancel]

omit [CompleteSpace X] in
private lemma tendsto_semigroup_half_diff_quot_right (S : StronglyContinuousSemigroup X)
    {x : X} (hx : x ∈ S.domain) {η : ℝ} (hη : 0 ≤ η) :
    Tendsto (fun u ↦ (u - η)⁻¹ • (S.realOperator (u / 2) x - S.realOperator (η / 2) x))
      (𝓝[>] η) (𝓝 ((1 / 2 : ℝ) • S.generator ⟨S.realOperator (η / 2) x,
        by rw [S.generator_domain]; exact S.realOperator_mem_domain hx⟩)) := by
  have hhalf_tendsto : Tendsto (fun u : ℝ ↦ u / 2) (𝓝[>] η) (𝓝[>] (η / 2)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨((continuous_id.div_const 2).continuousAt.tendsto).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u (hu : η < u)
    exact div_lt_div_of_pos_right hu zero_lt_two
  have h1 :=
    ((tendsto_semigroup_diff_quot_right S hx (by positivity)).comp hhalf_tendsto).const_smul
      (1 / 2 : ℝ)
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : η < u)
  have hne : u - η ≠ 0 := sub_ne_zero.mpr hu.ne'
  dsimp only [Function.comp_apply]
  rw [smul_smul]
  congr 1
  have heq : (1 / 2 : ℝ) * (u / 2 - η / 2)⁻¹ = (u - η)⁻¹ := by field_simp
  exact heq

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

private lemma tendsto_semigroup_half_apply_curve_right (S : StronglyContinuousSemigroup X)
    {w : ℝ → X} {w'_τ : X} {τ : ℝ} (hτ : 0 ≤ τ) (hw_dom : w τ ∈ S.domain)
    (hw_deriv : Tendsto (fun r ↦ (r - τ)⁻¹ • (w r - w τ)) (𝓝[>] τ) (𝓝 w'_τ)) :
    Tendsto (fun r ↦ (r - τ)⁻¹ • (S.realOperator (r / 2) (w r) - S.realOperator (τ / 2) (w τ)))
      (𝓝[>] τ)
      (𝓝 ((1 / 2 : ℝ) • S.generator ⟨S.realOperator (τ / 2) (w τ),
            by rw [S.generator_domain]; exact S.realOperator_mem_domain hw_dom⟩ +
          S.realOperator (τ / 2) w'_τ)) := by
  have h2τ : 2 * (τ / 2) = τ := mul_div_cancel₀ τ two_ne_zero
  have hhalf_tendsto : Tendsto (fun r : ℝ ↦ r / 2) (𝓝[>] τ) (𝓝[>] (τ / 2)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨((continuous_id.div_const 2).continuousAt.tendsto).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r (hr : τ < r)
    exact div_lt_div_of_pos_right hr zero_lt_two
  have hw_half : Tendsto (fun s ↦ (s - τ / 2)⁻¹ • (w (2 * s) - w τ))
      (𝓝[>] (τ / 2)) (𝓝 ((2 : ℝ) • w'_τ)) := by
    have h2_tendsto : Tendsto (fun s : ℝ ↦ 2 * s) (𝓝[>] (τ / 2)) (𝓝[>] τ) := by
      rw [tendsto_nhdsWithin_iff]
      have hc : Tendsto (fun s : ℝ ↦ 2 * s) (𝓝[>] (τ / 2)) (𝓝 (2 * (τ / 2))) :=
        (tendsto_const_nhds.mul (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds))
      rw [h2τ] at hc
      refine ⟨hc, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s (hs : τ / 2 < s)
      calc τ = 2 * (τ / 2) := h2τ.symm
        _ < 2 * s := mul_lt_mul_of_pos_left hs zero_lt_two
    have hcomp := (hw_deriv.comp h2_tendsto).const_smul (2 : ℝ)
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : τ / 2 < s)
    have hne : s - τ / 2 ≠ 0 := by linarith
    dsimp only [Function.comp_apply]
    rw [smul_smul]
    congr 1
    have heq : (2 : ℝ) * (2 * s - τ)⁻¹ = (s - τ / 2)⁻¹ := by field_simp
    exact heq
  have hcurve := (tendsto_semigroup_apply_curve_right S (w := fun s ↦ w (2 * s))
    (by positivity) (by rwa [h2τ]) (by simpa only [h2τ] using hw_half)).comp hhalf_tendsto
  have hres := hcurve.const_smul (1 / 2 : ℝ)
  have hlim_eq : (1 / 2 : ℝ) • (S.generator ⟨S.realOperator (τ / 2) (w (2 * (τ / 2))),
        by rw [S.generator_domain]; exact S.realOperator_mem_domain (by rwa [h2τ])⟩ +
      S.realOperator (τ / 2) ((2 : ℝ) • w'_τ)) =
      (1 / 2 : ℝ) • S.generator ⟨S.realOperator (τ / 2) (w τ),
        by rw [S.generator_domain]; exact S.realOperator_mem_domain hw_dom⟩ +
      S.realOperator (τ / 2) w'_τ := by
    have hgen : S.generator ⟨S.realOperator (τ / 2) (w (2 * (τ / 2))),
        by rw [S.generator_domain]; exact S.realOperator_mem_domain (by rwa [h2τ])⟩ =
        S.generator ⟨S.realOperator (τ / 2) (w τ),
          by rw [S.generator_domain]; exact S.realOperator_mem_domain hw_dom⟩ :=
      congrArg S.generator (Subtype.ext (by dsimp only; rw [h2τ]))
    rw [hgen, smul_add, map_smul, smul_smul]
    norm_num
  refine (hlim_eq ▸ hres).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : τ < r)
  have hne : r - τ ≠ 0 := sub_ne_zero.mpr hr.ne'
  dsimp only [Function.comp_apply]
  have hr2 : 2 * (r / 2) = r := mul_div_cancel₀ r two_ne_zero
  simp only [hr2, h2τ]
  rw [smul_smul]
  congr 1
  have heq : (1 / 2 : ℝ) * (r / 2 - τ / 2)⁻¹ = (r - τ)⁻¹ := by field_simp
  exact heq

private lemma intervalIntegral_triangle_weight_swap (w : ℝ → ℝ) (hw : Continuous w)
    {f : ℝ → X} (hf : Continuous f) {T : ℝ} (hT : 0 ≤ T) :
    (∫ τ in (0 : ℝ)..T, w τ • ∫ ξ in (0 : ℝ)..τ, f ξ) =
      ∫ ξ in (0 : ℝ)..T, (∫ τ in ξ..T, w τ) • f ξ := by
  let K : ℝ → ℝ → X := fun τ ξ ↦ if ξ < τ then w τ • f ξ else 0
  have hjoint : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 • f p.2) (Icc 0 T ×ˢ Icc 0 T) :=
    (hw.comp continuous_fst).continuousOn.smul (hf.comp continuous_snd).continuousOn
  have hbase_int : IntegrableOn (fun p : ℝ × ℝ ↦ w p.1 • f p.2)
      (Ioc 0 T ×ˢ Ioc 0 T) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hjoint.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hK_eq : Function.uncurry K =
      {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ w p.1 • f p.2) := by
    ext ⟨τ, ξ⟩; simp [K, Set.indicator_apply]
  have hK_int : Integrable (Function.uncurry K)
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 T))) := by
    rw [Measure.prod_restrict, ← IntegrableOn, hK_eq, IntegrableOn,
      integrable_indicator_iff (isOpen_lt continuous_snd continuous_fst).measurableSet]
    exact hbase_int.integrable.mono_measure Measure.restrict_le_self
  have houter : (∫ τ in (0 : ℝ)..T, w τ • ∫ ξ in (0 : ℝ)..τ, f ξ) =
      ∫ τ in Ioc 0 T, ∫ ξ in Ioc 0 T, K τ ξ := by
    rw [intervalIntegral.integral_of_le hT]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
    rw [intervalIntegral.integral_of_le hτ.1.le, ← integral_smul, integral_Ioc_eq_integral_Ioo]
    have hsub : Ioo 0 τ = Iio τ ∩ Ioc 0 T := Set.ext fun ξ ↦
      ⟨fun h ↦ ⟨h.2, h.1, h.2.le.trans hτ.2⟩, fun h ↦ ⟨h.2.1, h.1⟩⟩
    have hind : (fun ξ ↦ K τ ξ) = (Iio τ).indicator (fun ξ ↦ w τ • f ξ) :=
      funext fun ξ ↦ by simp [K, Set.indicator_apply]
    rw [hind, integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, hsub]
  have hinner : ∀ ξ ∈ Ioc 0 T, (∫ τ in Ioc 0 T, K τ ξ) = (∫ τ in ξ..T, w τ) • f ξ := fun ξ hξ ↦ by
    have hinter : Ioi ξ ∩ Ioc 0 T = Ioc ξ T := Set.ext fun τ ↦
      ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hξ.1.trans h.1, h.2⟩⟩
    have hind : (fun τ ↦ K τ ξ) = (Ioi ξ).indicator (fun τ ↦ w τ • f ξ) :=
      funext fun τ ↦ by simp [K, Set.indicator_apply]
    rw [hind, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      hinter, ← intervalIntegral.integral_of_le hξ.2, intervalIntegral.integral_smul_const]
  rw [houter, integral_integral_swap hK_int, intervalIntegral.integral_of_le hT]
  exact setIntegral_congr_fun measurableSet_Ioc hinner

end CalculusHelpers

/-! ### 1. Conjugated Orbit Integral Identities -/

section ConjugatedOrbits

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Positive-time left-conjugated orbit expansion: if `[A, Q] = Q₁` on `D` and `S_A(s) w ∈ D` for
all `s ∈ [0, τ]`, then for `0 ≤ ξ ≤ τ`,
`e^{(τ - ξ) A} Q e^{ξ A} w = e^{τ A} Q w - ∫_0^ξ e^{(τ - η) A} Q₁ e^{η A} w dη`. -/
theorem semigroup_conj_left_eq_sub_integral (S_A : StronglyContinuousSemigroup X)
    {Q Q₁ : X →L[ℝ] X} {D : Submodule ℝ X}
    (hQ : ∀ x ∈ D, ∃ (hx : x ∈ S_A.domain) (hQx : Q x ∈ S_A.domain),
      S_A.generator ⟨Q x, by rw [S_A.generator_domain]; exact hQx⟩ -
        Q (S_A.generator ⟨x, by rw [S_A.generator_domain]; exact hx⟩) = Q₁ x)
    {w : X} {τ ξ : ℝ} (hw : ∀ s ∈ Set.Icc 0 τ, S_A.realOperator s w ∈ D)
    (hξ : 0 ≤ ξ) (hξτ : ξ ≤ τ) :
    S_A.realOperator (τ - ξ) (Q (S_A.realOperator ξ w)) =
      S_A.realOperator τ (Q w) -
        ∫ η in (0 : ℝ)..ξ, S_A.realOperator (τ - η) (Q₁ (S_A.realOperator η w)) := by
  have hsdiff : ∀ η : ℝ, Ioi η \ {η} = Ioi η := fun η ↦ Set.sdiff_singleton_eq_self (lt_irrefl η)
  let φ : ℝ → X := fun η ↦ S_A.realOperator (τ - η) (Q (S_A.realOperator η w))
  let ψ : ℝ → X := fun η ↦ -S_A.realOperator (τ - η) (Q₁ (S_A.realOperator η w))
  have hφ_cont : ContinuousOn φ (Icc 0 ξ) :=
    (S_A.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
      (Q.continuous.comp (S_A.continuous_realOperator_apply w)).continuousOn).mono (subset_univ _)
  have hψ_int : IntervalIntegrable ψ volume 0 ξ :=
    (((S_A.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
      (Q₁.continuous.comp (S_A.continuous_realOperator_apply w)).continuousOn).neg).mono
      (subset_univ _)).intervalIntegrable
  have hderiv : ∀ η ∈ Ioo 0 ξ, HasDerivWithinAt φ (ψ η) (Ioi η) η := by
    intro η hη
    have hητ : η < τ := lt_of_lt_of_le hη.2 hξτ
    obtain ⟨hη_dom, hQη_dom, hcomm⟩ := hQ _ (hw η ⟨hη.1.le, hητ.le⟩)
    rw [hasDerivWithinAt_iff_tendsto_slope, hsdiff η]
    have ht1 : Tendsto (fun u ↦ S_A.realOperator (τ - u)
        (Q ((u - η)⁻¹ • (S_A.realOperator u w - S_A.realOperator η w))))
        (𝓝[>] η) (𝓝 (S_A.realOperator (τ - η)
          (Q (S_A.generator ⟨S_A.realOperator η w,
            by rw [S_A.generator_domain]; exact hη_dom⟩)))) :=
      tendsto_semigroup_sub_apply S_A
        (Q.continuous.continuousAt.tendsto.comp
          (tendsto_semigroup_diff_quot_orbit_right S_A hη.1.le hη_dom))
    have ht2 : Tendsto (fun u ↦ (u - η)⁻¹ •
        (S_A.realOperator (τ - u) (Q (S_A.realOperator η w)) -
          S_A.realOperator (τ - η) (Q (S_A.realOperator η w))))
        (𝓝[>] η) (𝓝 (-S_A.realOperator (τ - η)
          (S_A.generator ⟨Q (S_A.realOperator η w),
            by rw [S_A.generator_domain]; exact hQη_dom⟩))) :=
      tendsto_semigroup_reverse_diff_quot_right S_A hQη_dom hητ
    have hlim : S_A.realOperator (τ - η)
        (Q (S_A.generator ⟨S_A.realOperator η w, by rw [S_A.generator_domain]; exact hη_dom⟩)) +
        -S_A.realOperator (τ - η)
          (S_A.generator ⟨Q (S_A.realOperator η w),
            by rw [S_A.generator_domain]; exact hQη_dom⟩) = ψ η := by
      dsimp only [ψ]
      rw [← hcomm, map_sub, neg_sub, ← sub_eq_add_neg]
    refine (hlim ▸ (ht1.add ht2)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u _
    simp only [slope_def_module, φ, map_smul, map_sub]
    module
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hξ hφ_cont hderiv hψ_int
  have hφ0 : φ 0 = S_A.realOperator τ (Q w) := by simp [φ]
  have hint_neg : (∫ η in (0 : ℝ)..ξ, ψ η) =
      -∫ η in (0 : ℝ)..ξ, S_A.realOperator (τ - η) (Q₁ (S_A.realOperator η w)) :=
    intervalIntegral.integral_neg
      (f := fun η ↦ S_A.realOperator (τ - η) (Q₁ (S_A.realOperator η w)))
  rw [hint_neg, hφ0] at hftc
  have h1 := congrArg (· + S_A.realOperator τ (Q w)) hftc
  dsimp only [φ] at h1
  rw [sub_add_cancel, add_comm] at h1
  simpa only [sub_eq_add_neg] using h1.symm

/-- Positive-time right-conjugated orbit expansion: if `[B, Q] = Q₂` on `D` and `S_B(s) w ∈ D`
for all `s ∈ [0, τ]`, then for `0 ≤ ξ ≤ τ`,
`e^{ξ B} Q e^{(τ - ξ) B} w = Q e^{τ B} w + ∫_0^ξ e^{η B} Q₂ e^{(τ - η) B} w dη`. -/
theorem semigroup_conj_right_eq_add_integral (S_B : StronglyContinuousSemigroup X)
    {Q Q₂ : X →L[ℝ] X} {D : Submodule ℝ X}
    (hQ : ∀ x ∈ D, ∃ (hx : x ∈ S_B.domain) (hQx : Q x ∈ S_B.domain),
      S_B.generator ⟨Q x, by rw [S_B.generator_domain]; exact hQx⟩ -
        Q (S_B.generator ⟨x, by rw [S_B.generator_domain]; exact hx⟩) = Q₂ x)
    {w : X} {τ ξ : ℝ} (hw : ∀ s ∈ Set.Icc 0 τ, S_B.realOperator s w ∈ D)
    (hξ : 0 ≤ ξ) (hξτ : ξ ≤ τ) :
    S_B.realOperator ξ (Q (S_B.realOperator (τ - ξ) w)) =
      Q (S_B.realOperator τ w) +
        ∫ η in (0 : ℝ)..ξ, S_B.realOperator η (Q₂ (S_B.realOperator (τ - η) w)) := by
  have hsdiff : ∀ η : ℝ, Ioi η \ {η} = Ioi η := fun η ↦ Set.sdiff_singleton_eq_self (lt_irrefl η)
  have hτ : 0 ≤ τ := hξ.trans hξτ
  have hw0_D : w ∈ D := by
    simpa only [S_B.realOperator_zero_apply] using hw 0 ⟨le_rfl, hτ⟩
  obtain ⟨hw_dom, _, _⟩ := hQ w hw0_D
  let φ : ℝ → X := fun η ↦ S_B.realOperator η (Q (S_B.realOperator (τ - η) w))
  let ψ : ℝ → X := fun η ↦ S_B.realOperator η (Q₂ (S_B.realOperator (τ - η) w))
  have hφ_cont : ContinuousOn φ (Icc 0 ξ) :=
    (S_B.continuousOn_realOperator_apply continuous_id.continuousOn
      (Q.continuous.comp ((S_B.continuous_realOperator_apply w).comp
        (continuous_const.sub continuous_id))).continuousOn).mono (subset_univ _)
  have hψ_int : IntervalIntegrable ψ volume 0 ξ :=
    ((S_B.continuousOn_realOperator_apply continuous_id.continuousOn
      (Q₂.continuous.comp ((S_B.continuous_realOperator_apply w).comp
        (continuous_const.sub continuous_id))).continuousOn).mono
      (subset_univ _)).intervalIntegrable
  let Bw : X := S_B.generator ⟨w, by rw [S_B.generator_domain]; exact hw_dom⟩
  have hprim : ∀ r : ℝ, 0 ≤ r →
      S_B.realOperator r w = w + ∫ s in (0 : ℝ)..r, S_B.realOperator s Bw := by
    intro r hr
    have hint : IntervalIntegrable (fun s ↦ S_B.realOperator s Bw) volume 0 r :=
      ((S_B.continuous_realOperator_apply Bw).continuousOn).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hr
      ((S_B.realOperator_continuousOn_Ici w).mono Icc_subset_Ici_self)
      (fun s hs ↦ (S_B.realOperator_hasDerivWithinAt_map_generator ⟨w, hw_dom⟩ hs.1.le).mono
        Ioi_subset_Ici_self) hint
    rw [hftc, S_B.realOperator_zero_apply]
    abel
  have hderiv : ∀ η ∈ Ioo 0 ξ, HasDerivWithinAt φ (ψ η) (Ioi η) η := by
    intro η hη
    have hητ : η < τ := lt_of_lt_of_le hη.2 hξτ
    have hτη_nonneg : 0 ≤ τ - η := sub_nonneg.mpr hητ.le
    obtain ⟨hτη_dom, hQτη_dom, hcomm⟩ := hQ _ (hw (τ - η) ⟨hτη_nonneg, sub_le_self τ hη.1.le⟩)
    rw [hasDerivWithinAt_iff_tendsto_slope, hsdiff η]
    have ht1 : Tendsto (fun u ↦ (u - η)⁻¹ •
        (S_B.realOperator u (Q (S_B.realOperator (τ - η) w)) -
          S_B.realOperator η (Q (S_B.realOperator (τ - η) w))))
        (𝓝[>] η) (𝓝 (S_B.realOperator η
          (S_B.generator ⟨Q (S_B.realOperator (τ - η) w),
            by rw [S_B.generator_domain]; exact hQτη_dom⟩))) := by
      have h := tendsto_semigroup_diff_quot_right S_B hQτη_dom hη.1.le
      rwa [S_B.realOperator_generator_map ⟨Q (S_B.realOperator (τ - η) w), hQτη_dom⟩] at h
    have hrev_orbit : Tendsto (fun u ↦ (u - η)⁻¹ •
        (S_B.realOperator (τ - u) w - S_B.realOperator (τ - η) w))
        (𝓝[>] η) (𝓝 (-S_B.realOperator (τ - η) Bw)) := by
      have hint_deriv : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, S_B.realOperator s Bw)
          (S_B.realOperator (τ - η) Bw) (τ - η) :=
        intervalIntegral.integral_hasDerivAt_right
          (((S_B.continuous_realOperator_apply Bw).continuousOn).intervalIntegrable)
          ((S_B.continuous_realOperator_apply Bw).stronglyMeasurableAtFilter _ _)
          ((S_B.continuous_realOperator_apply Bw).continuousAt)
      have hcomp : HasDerivAt (fun u ↦ w + ∫ s in (0 : ℝ)..(τ - u), S_B.realOperator s Bw)
          (-S_B.realOperator (τ - η) Bw) η := by
        have hd := hint_deriv.scomp η ((hasDerivAt_const η τ).sub (hasDerivAt_id η))
        simpa [neg_one_smul] using hd.const_add w
      have hgt := hcomp.hasDerivWithinAt (s := Ioi η)
      rw [hasDerivWithinAt_iff_tendsto_slope, hsdiff η] at hgt
      refine hgt.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hητ] with u hu
      simp only [slope_def_module, hprim (τ - u) (sub_nonneg.mpr hu.2.le), hprim (τ - η) hτη_nonneg]
    have ht2 : Tendsto (fun u ↦ S_B.realOperator u
        (Q ((u - η)⁻¹ • (S_B.realOperator (τ - u) w - S_B.realOperator (τ - η) w))))
        (𝓝[>] η) (𝓝 (S_B.realOperator η (Q (-S_B.realOperator (τ - η) Bw)))) := by
      have hcont : Continuous (fun p : ℝ × X ↦ S_B.realOperator p.1 p.2) :=
        continuous_realOperator_comp S_B continuous_fst continuous_snd
      have hpair : Tendsto (fun u ↦ (u,
          Q ((u - η)⁻¹ • (S_B.realOperator (τ - u) w - S_B.realOperator (τ - η) w))))
          (𝓝[>] η) (𝓝 (η, Q (-S_B.realOperator (τ - η) Bw))) := by
        rw [nhds_prod_eq]
        exact (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk
          (Q.continuous.continuousAt.tendsto.comp hrev_orbit)
      exact (hcont.continuousAt.tendsto).comp hpair
    have hlim : S_B.realOperator η
        (S_B.generator ⟨Q (S_B.realOperator (τ - η) w),
          by rw [S_B.generator_domain]; exact hQτη_dom⟩) +
        S_B.realOperator η (Q (-S_B.realOperator (τ - η) Bw)) = ψ η := by
      have hBcomm : S_B.realOperator (τ - η) Bw =
          S_B.generator ⟨S_B.realOperator (τ - η) w,
            by rw [S_B.generator_domain]; exact hτη_dom⟩ :=
        (S_B.realOperator_generator_map ⟨w, hw_dom⟩).symm
      dsimp only [ψ]
      rw [← map_add, map_neg, hBcomm]
      congr 1
      rw [← sub_eq_add_neg]
      exact hcomm
    refine (hlim ▸ (ht1.add ht2)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u _
    simp only [slope_def_module, φ, map_smul, map_sub]
    module
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hξ hφ_cont hderiv hψ_int
  have hφ0 : φ 0 = Q (S_B.realOperator τ w) := by simp [φ]
  rw [hφ0] at hftc
  have h1 := congrArg (Q (S_B.realOperator τ w) + ·) hftc
  dsimp only [φ] at h1
  simpa only [add_sub_cancel] using h1.symm

end ConjugatedOrbits

/-! ### 2. Duhamel Commutator Identities -/

section DuhamelCommutators

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma generator_orbit_piecewise_primitive [CompleteSpace X]
    (S_A S_B : StronglyContinuousSemigroup X) {D : Submodule ℝ X}
    {v : X} {τ : ℝ} (hv : ∀ s ∈ Set.Icc 0 τ, S_A.realOperator s v ∈ D)
    (hdom : ∀ x ∈ D, ∃ (hxA : x ∈ S_A.domain) (_hxB : x ∈ S_B.domain),
      S_A.generator ⟨x, by rw [S_A.generator_domain]; exact hxA⟩ ∈ S_B.domain)
    {g : ℝ → X} (hg_cont : ContinuousOn g (Set.Icc 0 τ))
    (hg_eq : ∀ s ∈ Set.Icc 0 τ, ∃ (hs : S_A.realOperator s v ∈ S_A.domain)
      (hAs : S_A.generator ⟨S_A.realOperator s v, by rw [S_A.generator_domain]; exact hs⟩ ∈
        S_B.domain),
      S_B.generator ⟨S_A.generator ⟨S_A.realOperator s v, by rw [S_A.generator_domain]; exact hs⟩,
        by rw [S_B.generator_domain]; exact hAs⟩ = g s)
    {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hu : u ≤ τ) :
    S_B.generator ⟨S_A.realOperator u v,
        by rw [S_B.generator_domain]; exact (hdom _ (hv u ⟨hs.trans hsu, hu⟩)).2.choose⟩ -
      S_B.generator ⟨S_A.realOperator s v,
        by rw [S_B.generator_domain]; exact (hdom _ (hv s ⟨hs, hsu.trans hu⟩)).2.choose⟩ =
      ∫ r in s..u, g r := by
  have hsA : S_A.realOperator s v ∈ S_A.domain := (hdom _ (hv s ⟨hs, hsu.trans hu⟩)).1
  have hsB : S_A.realOperator s v ∈ S_B.domain :=
    (hdom _ (hv s ⟨hs, hsu.trans hu⟩)).2.choose
  have huB : S_A.realOperator u v ∈ S_B.domain := (hdom _ (hv u ⟨hs.trans hsu, hu⟩)).2.choose
  let Asv : X := S_A.generator ⟨S_A.realOperator s v, by rw [S_A.generator_domain]; exact hsA⟩
  have horbit_diff : S_A.realOperator u v - S_A.realOperator s v =
      ∫ r in Ioc 0 (u - s), S_A.realOperator r Asv := by
    have hus : 0 ≤ u - s := sub_nonneg.mpr hsu
    have hint : IntervalIntegrable (fun r ↦ S_A.realOperator r Asv) volume 0 (u - s) :=
      ((S_A.continuous_realOperator_apply Asv).continuousOn).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hus
      ((S_A.realOperator_continuousOn_Ici (S_A.realOperator s v)).mono Icc_subset_Ici_self)
      (fun r hr ↦ (S_A.realOperator_hasDerivWithinAt_map_generator
        ⟨S_A.realOperator s v, hsA⟩ hr.1.le).mono Ioi_subset_Ici_self) hint
    rw [← intervalIntegral.integral_of_le hus, hftc, S_A.realOperator_zero_apply,
      ← S_A.realOperator_add_apply (u - s) s hus hs v, sub_add_cancel]
  have hclosed := closed_setIntegral_Ioc_mem_domain S_B.isClosed_generator
    (t := u - s) ((S_A.continuous_realOperator_apply Asv).continuousOn)
    (hg_cont.comp (continuous_id.add (continuous_const (y := s))).continuousOn
      fun r hr ↦ by dsimp; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    (fun r hr0 hrus ↦ by
      have hrs : r + s ∈ Icc 0 τ := ⟨by linarith, by linarith⟩
      obtain ⟨hrs_dom, hArs_dom, hArs_eq⟩ := hg_eq (r + s) hrs
      have hcomm : S_A.realOperator r Asv =
          S_A.generator ⟨S_A.realOperator (r + s) v,
            by rw [S_A.generator_domain]; exact hrs_dom⟩ := by
        have h1 := (S_A.realOperator_generator_map ⟨S_A.realOperator s v, hsA⟩ (s := r)).symm
        exact h1.trans (congrArg S_A.generator (Subtype.ext
          (by dsimp only; rw [← S_A.realOperator_add_apply r s hr0 hs v])))
      exact ⟨by rw [S_B.generator_domain, hcomm]; exact hArs_dom,
        (congrArg S_B.generator (Subtype.ext hcomm)).trans hArs_eq⟩)
  obtain ⟨_, hmap⟩ := hclosed
  have hsub_dom : S_A.realOperator u v - S_A.realOperator s v ∈ S_B.generator.domain := by
    rw [S_B.generator_domain]
    exact S_B.domain.sub_mem huB hsB
  have hmk : (⟨S_A.realOperator u v - S_A.realOperator s v, hsub_dom⟩ : S_B.generator.domain) =
      ⟨S_A.realOperator u v, by rw [S_B.generator_domain]; exact huB⟩ -
        ⟨S_A.realOperator s v, by rw [S_B.generator_domain]; exact hsB⟩ := Subtype.ext rfl
  have hshift : (∫ r in Ioc 0 (u - s), g (r + s)) = ∫ r in s..u, g r := by
    rw [← intervalIntegral.integral_of_le (sub_nonneg.mpr hsu)]
    have hc := intervalIntegral.integral_comp_add_right g s (a := 0) (b := u - s)
    rw [zero_add, sub_add_cancel] at hc
    exact hc
  calc S_B.generator ⟨S_A.realOperator u v, by rw [S_B.generator_domain]; exact huB⟩ -
        S_B.generator ⟨S_A.realOperator s v, by rw [S_B.generator_domain]; exact hsB⟩
      = S_B.generator ⟨S_A.realOperator u v - S_A.realOperator s v, hsub_dom⟩ := by
          rw [hmk, S_B.generator.map_sub]
    _ = S_B.generator ⟨∫ r in Ioc 0 (u - s), S_A.realOperator r Asv, _⟩ :=
          congrArg S_B.generator (Subtype.ext horbit_diff)
    _ = ∫ r in Ioc 0 (u - s), g (r + s) := hmap
    _ = ∫ r in s..u, g r := hshift

/-- Duhamel commutator identity `[e^{τ A}, B] v = ∫_0^τ e^{(τ - ξ) A} [A, B] e^{ξ A} v dξ` for
`0 ≤ τ` whenever `e^{s A} v ∈ D` for `s ∈ [0, τ]` and `s ↦ B (A e^{s A} v)` is continuous on
`[0, τ]`. -/
theorem semigroup_commutator_eq_integral [CompleteSpace X]
    (S_A S_B : StronglyContinuousSemigroup X)
    {Q_AB : X →L[ℝ] X} {D : Submodule ℝ X}
    (hQ : IsCommutatorOn S_A.generator S_B.generator Q_AB D)
    {v : X} {τ : ℝ} (hτ : 0 ≤ τ) (hv : ∀ s ∈ Set.Icc 0 τ, S_A.realOperator s v ∈ D)
    (hBA_cont : ∃ g : ℝ → X, ContinuousOn g (Set.Icc 0 τ) ∧
      ∀ s ∈ Set.Icc 0 τ, ∃ (hs : S_A.realOperator s v ∈ S_A.domain)
        (hAs : S_A.generator ⟨S_A.realOperator s v, by rw [S_A.generator_domain]; exact hs⟩ ∈
          S_B.domain),
        S_B.generator ⟨S_A.generator ⟨S_A.realOperator s v, by rw [S_A.generator_domain]; exact hs⟩,
          by rw [S_B.generator_domain]; exact hAs⟩ = g s)
    {hvB : v ∈ S_B.generator.domain} {hAvB : S_A.realOperator τ v ∈ S_B.generator.domain} :
    S_A.realOperator τ (S_B.generator ⟨v, hvB⟩) -
      S_B.generator ⟨S_A.realOperator τ v, hAvB⟩ =
      ∫ ξ in (0 : ℝ)..τ, S_A.realOperator (τ - ξ) (Q_AB (S_A.realOperator ξ v)) := by
  classical
  have hsdiff : ∀ η : ℝ, Ioi η \ {η} = Ioi η := fun η ↦ Set.sdiff_singleton_eq_self (lt_irrefl η)
  obtain ⟨g, hg_cont, hg_eq⟩ := hBA_cont
  have hv0_D : v ∈ D := by
    simpa only [S_A.realOperator_zero_apply] using hv 0 ⟨le_rfl, hτ⟩
  have hdom : ∀ x ∈ D, ∃ (hxA : x ∈ S_A.domain) (_hxB : x ∈ S_B.domain),
      S_A.generator ⟨x, by rw [S_A.generator_domain]; exact hxA⟩ ∈ S_B.domain := by
    intro x hx
    obtain ⟨hxA, hxB, _, hAB, _⟩ := isCommutatorOn_iff.mp hQ x hx
    rw [S_A.generator_domain] at hxA
    rw [S_B.generator_domain] at hxB hAB
    exact ⟨hxA, hxB, hAB⟩
  have hBvA : S_B.generator ⟨v, hvB⟩ ∈ S_A.domain := by
    obtain ⟨_, _, hBA, _, _⟩ := isCommutatorOn_iff.mp hQ v hv0_D
    rw [S_A.generator_domain] at hBA
    simpa only [S_A.realOperator_zero_apply] using hBA
  let b : ℝ → X := fun s ↦ if hs : s ∈ Icc 0 τ then
    S_B.generator ⟨S_A.realOperator s v,
      by rw [S_B.generator_domain]; exact (hdom _ (hv s hs)).2.choose⟩ else 0
  have hb0_eq : b 0 = S_B.generator ⟨v, hvB⟩ := by
    have h0 : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl, hτ⟩
    have hb0 : b 0 = S_B.generator ⟨S_A.realOperator 0 v,
        by rw [S_B.generator_domain]; exact (hdom _ (hv 0 h0)).2.choose⟩ := by
      dsimp only [b]
      split_ifs
      rfl
    exact hb0.trans (congrArg S_B.generator (Subtype.ext (S_A.realOperator_zero_apply v)))
  have hbτ_eq : b τ = S_B.generator ⟨S_A.realOperator τ v, hAvB⟩ := by
    have hτ_mem : τ ∈ Icc 0 τ := ⟨hτ, le_rfl⟩
    dsimp only [b]
    split_ifs
    rfl
  have hb_prim : ∀ s ∈ Icc 0 τ, b s = b 0 + ∫ r in (0 : ℝ)..s, g r := by
    intro s hs
    have h0 : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl, hτ⟩
    have hb0 : b 0 = S_B.generator ⟨S_A.realOperator 0 v,
        by rw [S_B.generator_domain]; exact (hdom _ (hv 0 h0)).2.choose⟩ := by
      dsimp only [b]
      split_ifs
      rfl
    have hbs : b s = S_B.generator ⟨S_A.realOperator s v,
        by rw [S_B.generator_domain]; exact (hdom _ (hv s hs)).2.choose⟩ := by
      dsimp only [b]
      split_ifs
      rfl
    have hdiff := generator_orbit_piecewise_primitive S_A S_B hv hdom hg_cont hg_eq
      le_rfl hs.1 hs.2
    rw [hbs, hb0]
    exact eq_add_of_sub_eq' hdiff
  have hb_cont : ContinuousOn b (Icc 0 τ) := by
    have hprim_cont := intervalIntegral.continuousOn_primitive (μ := volume)
      (hg_cont.integrableOn_compact isCompact_Icc)
    exact (continuousOn_const (c := b 0) |>.add hprim_cont).congr fun s hs ↦ by
      dsimp only [Pi.add_apply]
      rw [hb_prim s hs, intervalIntegral.integral_of_le hs.1]
  let z : ℝ → X := fun s ↦ S_A.realOperator s (S_B.generator ⟨v, hvB⟩) - b s
  let Φ : ℝ → X := fun ξ ↦ S_A.realOperator (τ - ξ) (z ξ)
  let ψ : ℝ → X := fun ξ ↦ S_A.realOperator (τ - ξ) (Q_AB (S_A.realOperator ξ v))
  have hz_cont : ContinuousOn z (Icc 0 τ) :=
    ((S_A.continuous_realOperator_apply _).continuousOn).sub hb_cont
  have hΦ_cont : ContinuousOn Φ (Icc 0 τ) :=
    S_A.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn hz_cont
  have hψ_int : IntervalIntegrable ψ volume 0 τ :=
    ((continuous_realOperator_comp S_A (continuous_const.sub continuous_id)
      (Q_AB.continuous.comp (S_A.continuous_realOperator_apply v))).intervalIntegrable
      (μ := volume) 0 τ)
  have hderiv : ∀ ξ ∈ Ioo 0 τ, HasDerivWithinAt Φ (ψ ξ) (Ioi ξ) ξ := by
    intro ξ hξ
    have hξ_mem : ξ ∈ Icc 0 τ := ⟨hξ.1.le, hξ.2.le⟩
    obtain ⟨hξA, hξB, hBA_ξ, hAB_ξ, hcomm_ξ⟩ := isCommutatorOn_iff.mp hQ _ (hv ξ hξ_mem)
    rw [S_A.generator_domain] at hξA hBA_ξ
    rw [S_B.generator_domain] at hξB hAB_ξ
    have hbξ_eq : b ξ = S_B.generator ⟨S_A.realOperator ξ v,
        by rw [S_B.generator_domain]; exact hξB⟩ := by
      dsimp only [b]
      split_ifs
      rfl
    have hzξ_dom : z ξ ∈ S_A.domain :=
      S_A.domain.sub_mem (S_A.realOperator_mem_domain hBvA) (hbξ_eq ▸ hBA_ξ)
    have hb_deriv : HasDerivWithinAt b (g ξ) (Ioi ξ) ξ := by
      let g_ext : ℝ → X := fun r ↦ g (max 0 (min r τ))
      have hg_ext_mem : ∀ r : ℝ, max 0 (min r τ) ∈ Icc 0 τ := fun r ↦
        ⟨le_max_left 0 _, max_le hτ (min_le_right r τ)⟩
      have hg_ext : Continuous g_ext :=
        hg_cont.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
          hg_ext_mem
      have hg_ext_eq : ∀ r ∈ Icc 0 τ, g_ext r = g r := fun r hr ↦ by
        dsimp only [g_ext]
        rw [min_eq_left hr.2, max_eq_right hr.1]
      have hint_d := (intervalIntegral.integral_hasDerivAt_right
        (hg_ext.intervalIntegrable (μ := volume) 0 ξ)
        (hg_ext.stronglyMeasurableAtFilter _ _)
        hg_ext.continuousAt).hasDerivWithinAt (s := Ioi ξ)
      rw [hg_ext_eq ξ hξ_mem] at hint_d
      refine (hint_d.const_add (b 0)).congr_of_eventuallyEq ?_ (by
        rw [hb_prim ξ hξ_mem]
        congr 1
        refine intervalIntegral.integral_congr fun s hs ↦ (hg_ext_eq s ?_).symm
        rw [uIcc_of_le hξ.1.le] at hs
        exact ⟨hs.1, hs.2.trans hξ.2.le⟩)
      filter_upwards [Ioo_mem_nhdsGT hξ.2] with r hr
      have hr_mem : r ∈ Icc 0 τ := ⟨hξ.1.le.trans hr.1.le, hr.2.le⟩
      rw [hb_prim r hr_mem]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ (hg_ext_eq s ?_).symm
      rw [uIcc_of_le hr_mem.1] at hs
      exact ⟨hs.1, hs.2.trans hr_mem.2⟩
    have hz_deriv : Tendsto (fun u ↦ (u - ξ)⁻¹ • (z u - z ξ)) (𝓝[>] ξ)
        (𝓝 (S_A.generator ⟨S_A.realOperator ξ (S_B.generator ⟨v, hvB⟩),
          by rw [S_A.generator_domain]; exact S_A.realOperator_mem_domain hBvA⟩ - g ξ)) := by
      have hd1 := tendsto_semigroup_diff_quot_right S_A hBvA hξ.1.le
      have hd2 := hb_deriv
      rw [hasDerivWithinAt_iff_tendsto_slope, hsdiff ξ] at hd2
      refine (hd1.sub hd2).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u _
      simp only [z, slope_def_module, smul_sub]
      abel
    have ht1 := tendsto_semigroup_sub_apply S_A (τ := τ) hz_deriv
    have ht2 := tendsto_semigroup_reverse_diff_quot_right S_A hzξ_dom hξ.2
    obtain ⟨_, _, hg_ξ⟩ := hg_eq ξ hξ_mem
    have hlim : S_A.realOperator (τ - ξ)
        (S_A.generator ⟨S_A.realOperator ξ (S_B.generator ⟨v, hvB⟩),
          by rw [S_A.generator_domain]; exact S_A.realOperator_mem_domain hBvA⟩ - g ξ) +
        -S_A.realOperator (τ - ξ)
          (S_A.generator ⟨z ξ, by rw [S_A.generator_domain]; exact hzξ_dom⟩) = ψ ξ := by
      simp only [ψ, ← map_neg, ← map_add]
      congr 1
      have hz_split : S_A.generator ⟨z ξ, by rw [S_A.generator_domain]; exact hzξ_dom⟩ =
          S_A.generator ⟨S_A.realOperator ξ (S_B.generator ⟨v, hvB⟩),
            by rw [S_A.generator_domain]; exact S_A.realOperator_mem_domain hBvA⟩ -
          S_A.generator ⟨S_B.generator ⟨S_A.realOperator ξ v,
            by rw [S_B.generator_domain]; exact hξB⟩,
            by rw [S_A.generator_domain]; exact hBA_ξ⟩ := by
        have hmk : (⟨z ξ, by rw [S_A.generator_domain]; exact hzξ_dom⟩ : S_A.generator.domain) =
            ⟨S_A.realOperator ξ (S_B.generator ⟨v, hvB⟩),
              by rw [S_A.generator_domain]; exact S_A.realOperator_mem_domain hBvA⟩ -
            ⟨S_B.generator ⟨S_A.realOperator ξ v,
              by rw [S_B.generator_domain]; exact hξB⟩,
              by rw [S_A.generator_domain]; exact hBA_ξ⟩ :=
          Subtype.ext (by simp [z, hbξ_eq])
        rw [hmk, S_A.generator.map_sub]
      rw [hz_split, ← hg_ξ, ← hcomm_ξ]
      abel
    rw [hasDerivWithinAt_iff_tendsto_slope, hsdiff ξ]
    refine (hlim ▸ (ht1.add ht2)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u _
    simp only [slope_def_module, Φ, map_smul, map_sub]
    module
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hτ hΦ_cont hderiv hψ_int
  have hΦ0 : Φ 0 = 0 := by simp [Φ, z, hb0_eq]
  have hΦτ : Φ τ = S_A.realOperator τ (S_B.generator ⟨v, hvB⟩) -
      S_B.generator ⟨S_A.realOperator τ v, hAvB⟩ := by
    simp [Φ, z, hbτ_eq]
  rw [hΦτ, hΦ0, sub_zero] at hftc
  exact hftc.symm

/-- Symmetric Duhamel commutator identity
`[A, e^{τ B}] v = ∫_0^τ e^{ξ B} [A, B] e^{(τ - ξ) B} v dξ` for `0 ≤ τ`. -/
theorem commutator_semigroup_eq_integral [CompleteSpace X]
    (S_A S_B : StronglyContinuousSemigroup X)
    {Q_AB : X →L[ℝ] X} {D : Submodule ℝ X}
    (hQ : IsCommutatorOn S_A.generator S_B.generator Q_AB D)
    {v : X} {τ : ℝ} (hτ : 0 ≤ τ) (hv : ∀ s ∈ Set.Icc 0 τ, S_B.realOperator s v ∈ D)
    (hAB_cont : ∃ g : ℝ → X, ContinuousOn g (Set.Icc 0 τ) ∧
      ∀ s ∈ Set.Icc 0 τ, ∃ (hs : S_B.realOperator s v ∈ S_B.domain)
        (hBs : S_B.generator ⟨S_B.realOperator s v, by rw [S_B.generator_domain]; exact hs⟩ ∈
          S_A.domain),
        S_A.generator ⟨S_B.generator ⟨S_B.realOperator s v, by rw [S_B.generator_domain]; exact hs⟩,
          by rw [S_A.generator_domain]; exact hBs⟩ = g s)
    {hvA : v ∈ S_A.generator.domain} {hBvA : S_B.realOperator τ v ∈ S_A.generator.domain} :
    S_A.generator ⟨S_B.realOperator τ v, hBvA⟩ -
      S_B.realOperator τ (S_A.generator ⟨v, hvA⟩) =
      ∫ ξ in (0 : ℝ)..τ, S_B.realOperator ξ (Q_AB (S_B.realOperator (τ - ξ) v)) := by
  have hsymm := semigroup_commutator_eq_integral S_B S_A hQ.symm hτ hv hAB_cont
    (hvB := hvA) (hAvB := hBvA)
  have hneg : S_A.generator ⟨S_B.realOperator τ v, hBvA⟩ -
      S_B.realOperator τ (S_A.generator ⟨v, hvA⟩) =
      ∫ ξ in (0 : ℝ)..τ, S_B.realOperator (τ - ξ) (Q_AB (S_B.realOperator ξ v)) := by
    have h1 := congrArg Neg.neg hsymm
    simp only [neg_sub, neg_apply, map_neg, intervalIntegral.integral_neg, neg_neg] at h1
    exact h1
  rw [hneg]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun ξ ↦ S_B.realOperator (τ - ξ) (Q_AB (S_B.realOperator ξ v))) τ (a := 0) (b := τ)
  simpa only [sub_self, sub_zero, sub_sub_cancel] using hsub.symm

end DuhamelCommutators

/-! ### 3. Duhamel Representations of Splitting Errors -/

section SplittingErrors

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Double-integral Duhamel representation of the Lie--Trotter splitting error
`E_LT(A, B; t) u₀ = ∫_0^t e^{(t - τ)(A + B)} ∫_0^τ e^{(τ - ξ) A} [A, B] e^{ξ A} e^{τ B} u₀ dξ dτ`
for `0 ≤ t`. -/
theorem lieTrotterError_eq_integral_commutator (S_A S_B S_C : StronglyContinuousSemigroup X)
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
          (Q_AB (S_A.realOperator ξ (S_B.realOperator τ u₀)))) := by
  have hsdiff : ∀ η : ℝ, Ioi η \ {η} = Ioi η := fun η ↦ Set.sdiff_singleton_eq_self (lt_irrefl η)
  obtain ⟨g, hg_cont, hg_eq⟩ := hBA_cont
  have hu₀_mem : u₀ ∈ D := by
    simpa only [S_B.realOperator_zero_apply] using (hu 0 ⟨le_rfl, ht⟩).1
  obtain ⟨hu₀_A, hu₀_B, _, _⟩ := isGeneratorSumOn_iff.mp hsum u₀ hu₀_mem
  rw [S_A.generator_domain] at hu₀_A
  rw [S_B.generator_domain] at hu₀_B
  let Ψ : ℝ → X := fun τ ↦ S_C.realOperator (t - τ) (S_A.realOperator τ (S_B.realOperator τ u₀))
  let φ : ℝ → X := fun τ ↦ S_C.realOperator (t - τ)
    (∫ ξ in (0 : ℝ)..τ, S_A.realOperator (τ - ξ)
      (Q_AB (S_A.realOperator ξ (S_B.realOperator τ u₀))))
  have hΨ_cont : ContinuousOn Ψ (Icc 0 t) :=
    (continuous_realOperator_comp S_C (continuous_const.sub continuous_id)
      (continuous_realOperator_comp S_A continuous_id
        (S_B.continuous_realOperator_apply u₀))).continuousOn
  have hφ_int : IntervalIntegrable φ volume 0 t := by
    have hF_cont : Continuous (Function.uncurry fun τ ξ ↦ S_A.realOperator (τ - ξ)
        (Q_AB (S_A.realOperator ξ (S_B.realOperator τ u₀)))) :=
      continuous_realOperator_comp S_A (continuous_fst.sub continuous_snd)
        (Q_AB.continuous.comp (continuous_realOperator_comp S_A continuous_snd
          ((S_B.continuous_realOperator_apply u₀).comp continuous_fst)))
    have hinner := continuous_parametric_intervalIntegral hF_cont
    exact (continuous_realOperator_comp S_C (continuous_const.sub continuous_id)
      hinner).intervalIntegrable (μ := volume) 0 t
  have hderiv : ∀ τ ∈ Ioo 0 t, HasDerivWithinAt Ψ (φ τ) (Ioi τ) τ := by
    intro τ hτ
    have hτ_mem : τ ∈ Icc 0 t := ⟨hτ.1.le, hτ.2.le⟩
    obtain ⟨hBτ_D, hABτ_D⟩ := hu τ hτ_mem
    obtain ⟨hτ_A, hτ_B, hτ_C, hC_eq⟩ := isGeneratorSumOn_iff.mp hsum _ (hABτ_D τ ⟨hτ.1.le, le_rfl⟩)
    rw [S_A.generator_domain] at hτ_A
    rw [S_B.generator_domain] at hτ_B
    rw [S_C.generator_domain] at hτ_C
    obtain ⟨hBτ_domA, hBτ_domB, _, _, _⟩ := isCommutatorOn_iff.mp hQ _ hBτ_D
    rw [S_A.generator_domain] at hBτ_domA
    rw [S_B.generator_domain] at hBτ_domB
    have hprod_deriv : Tendsto (fun r ↦ (r - τ)⁻¹ •
        (S_A.realOperator r (S_B.realOperator r u₀) -
          S_A.realOperator τ (S_B.realOperator τ u₀)))
        (𝓝[>] τ)
        (𝓝 (S_A.generator ⟨S_A.realOperator τ (S_B.realOperator τ u₀),
              by rw [S_A.generator_domain]; exact hτ_A⟩ +
            S_A.realOperator τ (S_B.generator ⟨S_B.realOperator τ u₀,
              by rw [S_B.generator_domain]; exact hBτ_domB⟩))) :=
      tendsto_semigroup_apply_curve_right S_A hτ.1.le hBτ_domA
        (tendsto_semigroup_diff_quot_right S_B hu₀_B hτ.1.le)
    have ht1 := tendsto_semigroup_sub_apply S_C (τ := t) hprod_deriv
    have ht2 := tendsto_semigroup_reverse_diff_quot_right S_C hτ_C hτ.2
    have hcomm := semigroup_commutator_eq_integral S_A S_B hQ hτ.1.le hABτ_D
      ⟨g τ, hg_cont τ hτ_mem, hg_eq τ hτ_mem⟩
      (hvB := by rw [S_B.generator_domain]; exact hBτ_domB)
      (hAvB := by rw [S_B.generator_domain]; exact hτ_B)
    have hlim : S_C.realOperator (t - τ)
        (S_A.generator ⟨S_A.realOperator τ (S_B.realOperator τ u₀),
            by rw [S_A.generator_domain]; exact hτ_A⟩ +
          S_A.realOperator τ (S_B.generator ⟨S_B.realOperator τ u₀,
            by rw [S_B.generator_domain]; exact hBτ_domB⟩)) +
        -S_C.realOperator (t - τ)
          (S_C.generator ⟨S_A.realOperator τ (S_B.realOperator τ u₀),
            by rw [S_C.generator_domain]; exact hτ_C⟩) = φ τ := by
      simp only [φ, ← map_neg, ← map_add]
      congr 1
      rw [hC_eq, ← hcomm]
      abel
    rw [hasDerivWithinAt_iff_tendsto_slope, hsdiff τ]
    refine (hlim ▸ (ht1.add ht2)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r _
    simp only [slope_def_module, Ψ, map_smul, map_sub]
    rw [smul_sub, smul_sub, sub_add_sub_cancel, ← smul_sub]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hΨ_cont hderiv hφ_int
  have hΨ0 : Ψ 0 = S_C.realOperator t u₀ := by simp [Ψ]
  have hΨt : Ψ t = S_A.realOperator t (S_B.realOperator t u₀) := by simp [Ψ]
  rw [hΨt, hΨ0, ← lieTrotterError_apply] at hftc
  exact hftc.symm

/-- Double-integral Duhamel representation of the Strang splitting error `E_S(A, B; t) u₀` in
terms of the commutator `[A, B]` along the half-step evolution for `0 ≤ t`. -/
theorem strangError_eq_integral_half_commutators (S_A S_B S_C : StronglyContinuousSemigroup X)
    {Q_AB : X →L[ℝ] X} {D : Submodule ℝ X}
    (hsum : IsGeneratorSumOn S_A.generator S_B.generator S_C.generator D)
    (hQ : IsCommutatorOn S_A.generator S_B.generator Q_AB D)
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
      (∫ τ in (0 : ℝ)..t, S_C.realOperator (t - τ)
        ((1 / 2 : ℝ) • ∫ ξ in (0 : ℝ)..τ, S_A.realOperator ((τ - ξ) / 2)
          (Q_AB (S_A.realOperator (ξ / 2)
            (S_B.realOperator τ (S_A.realOperator (τ / 2) u₀)))))) -
      (1 / 2 : ℝ) • ∫ τ in (0 : ℝ)..t, S_C.realOperator (t - τ)
        (S_A.realOperator (τ / 2) (∫ ξ in (0 : ℝ)..τ, S_B.realOperator ξ
          (Q_AB (S_B.realOperator (τ - ξ) (S_A.realOperator (τ / 2) u₀))))) := by
  have hsdiff : ∀ η : ℝ, Ioi η \ {η} = Ioi η := fun η ↦ Set.sdiff_singleton_eq_self (lt_irrefl η)
  obtain ⟨g₁, hg₁_cont, hg₁_eq⟩ := hBA_cont
  obtain ⟨g₂, hg₂_cont, hg₂_eq⟩ := hAB_cont
  have hu₀_mem : u₀ ∈ D := by
    simpa only [zero_div, S_A.realOperator_zero_apply] using (hu 0 ⟨le_rfl, ht⟩).1
  obtain ⟨hu₀_A, _, _, _⟩ := isGeneratorSumOn_iff.mp hsum u₀ hu₀_mem
  rw [S_A.generator_domain] at hu₀_A
  let w : ℝ → X := fun τ ↦ S_A.realOperator (τ / 2) u₀
  let v : ℝ → X := fun τ ↦ S_B.realOperator τ (w τ)
  let y : ℝ → X := fun τ ↦ S_A.realOperator (τ / 2) (v τ)
  let Ψ : ℝ → X := fun τ ↦ S_C.realOperator (t - τ) (y τ)
  let φ₁ : ℝ → X := fun τ ↦ S_C.realOperator (t - τ)
    ((1 / 2 : ℝ) • ∫ ξ in (0 : ℝ)..τ, S_A.realOperator ((τ - ξ) / 2)
      (Q_AB (S_A.realOperator (ξ / 2) (v τ))))
  let φ₂ : ℝ → X := fun τ ↦ S_C.realOperator (t - τ)
    (S_A.realOperator (τ / 2) (∫ ξ in (0 : ℝ)..τ, S_B.realOperator ξ
      (Q_AB (S_B.realOperator (τ - ξ) (w τ)))))
  have hw_cont : Continuous w :=
    (S_A.continuous_realOperator_apply u₀).comp (continuous_id.div_const 2)
  have hv_cont : Continuous v := continuous_realOperator_comp S_B continuous_id hw_cont
  have hy_cont : Continuous y :=
    continuous_realOperator_comp S_A (continuous_id.div_const 2) hv_cont
  have hΨ_cont : ContinuousOn Ψ (Icc 0 t) :=
    (continuous_realOperator_comp S_C (continuous_const.sub continuous_id) hy_cont).continuousOn
  have hφ₁_int : IntervalIntegrable φ₁ volume 0 t := by
    have hF₁ : Continuous (Function.uncurry fun τ ξ ↦ S_A.realOperator ((τ - ξ) / 2)
        (Q_AB (S_A.realOperator (ξ / 2) (v τ)))) :=
      continuous_realOperator_comp S_A ((continuous_fst.sub continuous_snd).div_const 2)
        (Q_AB.continuous.comp (continuous_realOperator_comp S_A
          (continuous_snd.div_const 2) (hv_cont.comp continuous_fst)))
    have hi₁ := continuous_parametric_intervalIntegral hF₁
    exact (continuous_realOperator_comp S_C (continuous_const.sub continuous_id)
      (hi₁.const_smul (1 / 2 : ℝ))).intervalIntegrable (μ := volume) 0 t
  have hφ₂_int : IntervalIntegrable φ₂ volume 0 t := by
    have hF₂ : Continuous (Function.uncurry fun τ ξ ↦ S_B.realOperator ξ
        (Q_AB (S_B.realOperator (τ - ξ) (w τ)))) :=
      continuous_realOperator_comp S_B continuous_snd
        (Q_AB.continuous.comp (continuous_realOperator_comp S_B
          (continuous_fst.sub continuous_snd) (hw_cont.comp continuous_fst)))
    have hi₂ := continuous_parametric_intervalIntegral hF₂
    have hA_hi₂ : Continuous (fun τ ↦ S_A.realOperator (τ / 2)
        (∫ ξ in (0 : ℝ)..τ, S_B.realOperator ξ (Q_AB (S_B.realOperator (τ - ξ) (w τ))))) :=
      continuous_realOperator_comp S_A (continuous_id.div_const 2) hi₂
    exact (continuous_realOperator_comp S_C (continuous_const.sub continuous_id)
      hA_hi₂).intervalIntegrable (μ := volume) 0 t
  have hderiv : ∀ τ ∈ Ioo 0 t, HasDerivWithinAt Ψ (φ₁ τ - (1 / 2 : ℝ) • φ₂ τ) (Ioi τ) τ := by
    intro τ hτ
    have hτ_mem : τ ∈ Icc 0 t := ⟨hτ.1.le, hτ.2.le⟩
    obtain ⟨hwτ_D, hv_traj, hy_traj⟩ := hu τ hτ_mem
    obtain ⟨hwτ_A, hwτ_B, _, _⟩ := isGeneratorSumOn_iff.mp hsum _ hwτ_D
    rw [S_A.generator_domain] at hwτ_A
    rw [S_B.generator_domain] at hwτ_B
    have hvτ_D : v τ ∈ D := hv_traj τ ⟨hτ.1.le, le_rfl⟩
    obtain ⟨hvτ_A, hvτ_B, _, _⟩ := isGeneratorSumOn_iff.mp hsum _ hvτ_D
    rw [S_A.generator_domain] at hvτ_A
    rw [S_B.generator_domain] at hvτ_B
    have hyτ_D : y τ ∈ D := hy_traj τ ⟨hτ.1.le, le_rfl⟩
    obtain ⟨hyτ_A, hyτ_B, hyτ_C, hC_eq⟩ := isGeneratorSumOn_iff.mp hsum _ hyτ_D
    rw [S_A.generator_domain] at hyτ_A
    rw [S_B.generator_domain] at hyτ_B
    rw [S_C.generator_domain] at hyτ_C
    have hw_deriv : Tendsto (fun r ↦ (r - τ)⁻¹ • (w r - w τ)) (𝓝[>] τ)
        (𝓝 ((1 / 2 : ℝ) • S_A.generator ⟨w τ, by rw [S_A.generator_domain]; exact hwτ_A⟩)) :=
      tendsto_semigroup_half_diff_quot_right S_A hu₀_A hτ.1.le
    have hv_deriv := tendsto_semigroup_apply_curve_right S_B hτ.1.le hwτ_B hw_deriv
    have hy_deriv := tendsto_semigroup_half_apply_curve_right S_A hτ.1.le hvτ_A hv_deriv
    have ht1 := tendsto_semigroup_sub_apply S_C (τ := t) hy_deriv
    have ht2 := tendsto_semigroup_reverse_diff_quot_right S_C hyτ_C hτ.2
    have hcomm1 : S_A.realOperator (τ / 2)
        (S_B.generator ⟨v τ, by rw [S_B.generator_domain]; exact hvτ_B⟩) -
        S_B.generator ⟨y τ, by rw [S_B.generator_domain]; exact hyτ_B⟩ =
        (1 / 2 : ℝ) • ∫ ξ in (0 : ℝ)..τ, S_A.realOperator ((τ - ξ) / 2)
          (Q_AB (S_A.realOperator (ξ / 2) (v τ))) := by
      have h1 := semigroup_commutator_eq_integral S_A S_B hQ (τ := τ / 2)
        (div_nonneg hτ.1.le zero_le_two)
        (fun s hs ↦ by
          have h2s : 2 * s ∈ Icc 0 τ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
          simpa [mul_div_cancel_left₀ s two_ne_zero] using hy_traj (2 * s) h2s)
        ⟨g₁ τ, hg₁_cont τ hτ_mem, hg₁_eq τ hτ_mem⟩
        (hvB := by rw [S_B.generator_domain]; exact hvτ_B)
        (hAvB := by rw [S_B.generator_domain]; exact hyτ_B)
      rw [h1]
      have hscale := intervalIntegral.integral_comp_div
        (fun s ↦ S_A.realOperator (τ / 2 - s) (Q_AB (S_A.realOperator s (v τ))))
        (two_ne_zero (α := ℝ)) (a := 0) (b := τ)
      rw [zero_div] at hscale
      have heq_fn : (fun ξ ↦ S_A.realOperator (τ / 2 - ξ / 2)
          (Q_AB (S_A.realOperator (ξ / 2) (v τ)))) =
          (fun ξ ↦ S_A.realOperator ((τ - ξ) / 2)
          (Q_AB (S_A.realOperator (ξ / 2) (v τ)))) := by
        ext ξ; ring_nf
      rw [heq_fn] at hscale
      dsimp only [v, w] at hscale
      rw [hscale, smul_smul]
      norm_num
    have hcomm2 : S_A.generator ⟨v τ, by rw [S_A.generator_domain]; exact hvτ_A⟩ -
        S_B.realOperator τ (S_A.generator ⟨w τ, by rw [S_A.generator_domain]; exact hwτ_A⟩) =
        ∫ ξ in (0 : ℝ)..τ, S_B.realOperator ξ (Q_AB (S_B.realOperator (τ - ξ) (w τ))) :=
      commutator_semigroup_eq_integral S_A S_B hQ hτ.1.le hv_traj
        ⟨g₂ τ, hg₂_cont τ hτ_mem, hg₂_eq τ hτ_mem⟩
        (hvA := by rw [S_A.generator_domain]; exact hwτ_A)
        (hBvA := by rw [S_A.generator_domain]; exact hvτ_A)
    have hAy_comm : S_A.generator ⟨y τ, by rw [S_A.generator_domain]; exact hyτ_A⟩ =
        S_A.realOperator (τ / 2)
          (S_A.generator ⟨v τ, by rw [S_A.generator_domain]; exact hvτ_A⟩) :=
      S_A.realOperator_generator_map ⟨v τ, hvτ_A⟩ (s := τ / 2)
    have hlim : S_C.realOperator (t - τ)
        ((1 / 2 : ℝ) • S_A.generator ⟨y τ, by rw [S_A.generator_domain]; exact hyτ_A⟩ +
          S_A.realOperator (τ / 2)
            (S_B.generator ⟨v τ, by rw [S_B.generator_domain]; exact hvτ_B⟩ +
              S_B.realOperator τ
                ((1 / 2 : ℝ) • S_A.generator ⟨w τ, by rw [S_A.generator_domain]; exact hwτ_A⟩))) +
        -S_C.realOperator (t - τ)
          (S_C.generator ⟨y τ, by rw [S_C.generator_domain]; exact hyτ_C⟩) =
        φ₁ τ - (1 / 2 : ℝ) • φ₂ τ := by
      simp only [φ₁, φ₂, ← map_neg, ← map_add, ← map_smul, ← sub_eq_add_neg]
      rw [hC_eq, hAy_comm, ← hcomm1, ← hcomm2]
      simp only [map_add, map_smul, map_sub]
      module
    rw [hasDerivWithinAt_iff_tendsto_slope, hsdiff τ]
    refine (hlim ▸ (ht1.add ht2)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r _
    simp only [slope_def_module, Ψ, map_smul, map_sub]
    rw [smul_sub, smul_sub, sub_add_sub_cancel, ← smul_sub]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hΨ_cont hderiv
    (hφ₁_int.sub (hφ₂_int.smul (1 / 2 : ℝ)))
  have hΨ0 : Ψ 0 = S_C.realOperator t u₀ := by simp [Ψ, y, v, w]
  have hΨt : Ψ t = S_A.realOperator (t / 2) (S_B.realOperator t (S_A.realOperator (t / 2) u₀)) := by
    simp [Ψ, y, v, w]
  have hsub_int : (∫ τ in (0 : ℝ)..t, (φ₁ τ - (1 / 2 : ℝ) • φ₂ τ)) =
      (∫ τ in (0 : ℝ)..t, φ₁ τ) - (1 / 2 : ℝ) • ∫ τ in (0 : ℝ)..t, φ₂ τ := by
    have h2 : IntervalIntegrable (fun τ ↦ (1 / 2 : ℝ) • φ₂ τ) volume 0 t :=
      hφ₂_int.smul (1 / 2 : ℝ)
    rw [intervalIntegral.integral_sub hφ₁_int h2, intervalIntegral.integral_smul]
  rw [hΨt, hΨ0, ← strangError_apply, hsub_int] at hftc
  dsimp only [φ₁, φ₂, v, w] at hftc
  exact hftc.symm

end SplittingErrors

/-! ### 4. Fubini Triangle-Swap Lemmas -/

section FubiniTriangle

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Fubini triangle-swap identity `∫_0^τ ∫_0^ξ f(η) dη dξ = ∫_0^τ (τ - η) f(η) dη` for
continuous `f : ℝ → X` and `0 ≤ τ`. -/
theorem intervalIntegral_triangle_swap {f : ℝ → X} (hf : Continuous f) {τ : ℝ} (hτ : 0 ≤ τ) :
    (∫ ξ in (0 : ℝ)..τ, ∫ η in (0 : ℝ)..ξ, f η) = ∫ η in (0 : ℝ)..τ, (τ - η) • f η := by
  have hswap := intervalIntegral_triangle_weight_swap (fun _ ↦ (1 : ℝ)) continuous_const hf hτ
  simp only [one_smul, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hswap
  exact hswap

/-- Weighted Fubini triangle-swap identity
`∫_0^t τ ∫_0^τ g(ξ) dξ dτ = (1 / 2) ∫_0^t (t ^ 2 - ξ ^ 2) g(ξ) dξ` for continuous `g : ℝ → X`
and `0 ≤ t`. -/
theorem intervalIntegral_tau_triangle_swap {g : ℝ → X} (hg : Continuous g) {t : ℝ} (ht : 0 ≤ t) :
    (∫ τ in (0 : ℝ)..t, τ • ∫ ξ in (0 : ℝ)..τ, g ξ) =
      (1 / 2 : ℝ) • ∫ ξ in (0 : ℝ)..t, (t ^ 2 - ξ ^ 2) • g ξ := by
  have hswap := intervalIntegral_triangle_weight_swap (fun τ ↦ τ) continuous_id hg ht
  have hweight : ∀ ξ : ℝ, (∫ τ in ξ..t, τ) = (1 / 2 : ℝ) * (t ^ 2 - ξ ^ 2) := fun ξ ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) (f' := fun x : ℝ ↦ x)
      (fun x _ ↦ by
        have hd := ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ))
        simpa [mul_comm] using hd)
      (continuousOn_id (s := uIcc ξ t)).intervalIntegrable
    linarith [hftc]
  rw [hswap, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
  rw [hweight ξ, mul_smul]

end FubiniTriangle

end Papers.arxiv_2401_06635

end
