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

* `Paper1.tex` (`arXiv:2401.06635v1`, Section 2, Theorem 2.1, Eq. `(2.1)`,
  Section 2.2, and Section 2.3).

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

omit [CompleteSpace X] in
/-- Parametric continuity on `[0, t]` of `τ ↦ ∫ ξ in 0..τ, F τ ξ` when `F` is jointly
continuous on the triangle `{(τ, ξ) | 0 ≤ τ ≤ t ∧ 0 ≤ ξ ≤ τ}`. -/
theorem continuousOn_parametric_intervalIntegral {F : ℝ → ℝ → X} {t : ℝ} (ht : 0 ≤ t)
    (hF : ContinuousOn (Function.uncurry F)
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 t ∧ p.2 ∈ Set.Icc 0 p.1}) :
    ContinuousOn (fun τ ↦ ∫ ξ in (0 : ℝ)..τ, F τ ξ) (Set.Icc 0 t) := by
  let proj : ℝ × ℝ → ℝ × ℝ :=
    fun p ↦ (max 0 (min p.1 t), max 0 (min p.2 (max 0 (min p.1 t))))
  let F_ext : ℝ → ℝ → X := fun τ ξ ↦ F (proj (τ, ξ)).1 (proj (τ, ξ)).2
  have hproj_cont : Continuous proj :=
    (continuous_const.max (continuous_fst.min continuous_const)).prodMk
      (continuous_const.max (continuous_snd.min
        (continuous_const.max (continuous_fst.min continuous_const))))
  have hproj_mem : ∀ p : ℝ × ℝ,
      proj p ∈ {q : ℝ × ℝ | q.1 ∈ Set.Icc 0 t ∧ q.2 ∈ Set.Icc 0 q.1} := fun p ↦ by
    refine ⟨⟨le_max_left 0 _, max_le ht (min_le_right _ _)⟩,
      ⟨le_max_left 0 _, max_le (le_max_left 0 _) (min_le_right _ _)⟩⟩
  have hF_ext_cont : Continuous (Function.uncurry F_ext) :=
    hF.comp_continuous hproj_cont hproj_mem
  have hcont := continuous_parametric_intervalIntegral hF_ext_cont
  refine hcont.continuousOn.congr fun τ hτ ↦ ?_
  refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
  rw [uIcc_of_le hτ.1] at hξ
  dsimp only [F_ext, proj]
  have hτ' : max 0 (min τ t) = τ := by rw [min_eq_left hτ.2, max_eq_right hτ.1]
  rw [hτ', min_eq_left hξ.2, max_eq_right hξ.1]

omit [CompleteSpace X] in
/-- A bounded continuous linear operator lifted to `⊤` has closed graph. -/
theorem isClosed_toPMap_top (Q : X →L[ℝ] X) : (Q.toLinearMap.toPMap ⊤).IsClosed := by
  rw [LinearPMap.IsClosed]
  have hgraph : ((Q.toLinearMap.toPMap ⊤).graph : Set (X × X)) = {p : X × X | Q p.1 = p.2} := by
    ext ⟨x, y⟩
    simp [LinearPMap.mem_graph_iff]
  rw [hgraph]
  exact isClosed_eq (Q.continuous.comp continuous_fst) continuous_snd

omit [CompleteSpace X] in
/-- Negating a closed partial linear map yields a closed partial linear map. -/
theorem isClosed_neg {Q : X →ₗ.[ℝ] X} (hQ : Q.IsClosed) : (-Q).IsClosed := by
  rw [LinearPMap.IsClosed] at hQ ⊢
  have hgraph : ((-Q).graph : Set (X × X)) =
      (fun p : X × X ↦ (p.1, -p.2)) ⁻¹' (Q.graph : Set (X × X)) := by
    ext ⟨x, y⟩
    change (x, y) ∈ (-Q).graph ↔ (x, -y) ∈ Q.graph
    rw [LinearPMap.mem_graph_iff, LinearPMap.mem_graph_iff]
    constructor
    · rintro ⟨z, hz1, hz2⟩
      refine ⟨z, hz1, ?_⟩
      change -Q z = y at hz2
      rw [← hz2, neg_neg]
    · rintro ⟨z, hz1, hz2⟩
      refine ⟨z, hz1, ?_⟩
      change -(Q z) = y
      dsimp at hz2 ⊢
      rw [hz2, neg_neg]
  rw [hgraph]
  exact hQ.preimage (continuous_fst.prodMk continuous_snd.neg)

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
    {f : ℝ → X} {T : ℝ} (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T)) :
    (∫ τ in (0 : ℝ)..T, w τ • ∫ ξ in (0 : ℝ)..τ, f ξ) =
      ∫ ξ in (0 : ℝ)..T, (∫ τ in ξ..T, w τ) • f ξ := by
  let K : ℝ → ℝ → X := fun τ ξ ↦ if ξ < τ then w τ • f ξ else 0
  have hjoint : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 • f p.2) (Icc 0 T ×ˢ Icc 0 T) :=
    (hw.comp continuous_fst).continuousOn.smul
      (hf.comp continuousOn_snd fun _ hp ↦ hp.2)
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

/-! ### 1. Closed-Operator Orbit Primitives and Conjugated Orbit Identities -/

section OrbitPrimitives

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Piecewise primitive of a closed operator `Q : X →ₗ.[ℝ] X` along a semigroup orbit:
if `S.realOperator s v ∈ D` for `s ∈ [0, τ]` and `s ↦ Q (S.generator (S.realOperator s v))`
agrees with a continuous curve `g` on `[0, τ]`, then
`pmapApply Q (S.realOperator u v) - pmapApply Q (S.realOperator s v) = ∫ r in s..u, g r`
for `0 ≤ s ≤ u ≤ τ`. -/
theorem pmap_orbit_sub_eq_integral
    (S : StronglyContinuousSemigroup X) (Q : X →ₗ.[ℝ] X) (hQ_closed : Q.IsClosed)
    {D : Submodule ℝ X} {v : X} {τ : ℝ} (hv : ∀ s ∈ Set.Icc 0 τ, S.realOperator s v ∈ D)
    (hdom : ∀ x ∈ D, ∃ (hxS : x ∈ S.domain) (_hxQ : x ∈ Q.domain),
      S.generator ⟨x, by rw [S.generator_domain]; exact hxS⟩ ∈ Q.domain)
    {g : ℝ → X} (hg_cont : ContinuousOn g (Set.Icc 0 τ))
    (hg_eq : ∀ s ∈ Set.Icc 0 τ, ∃ (hs : S.realOperator s v ∈ S.domain)
      (hAs : S.generator ⟨S.realOperator s v, by rw [S.generator_domain]; exact hs⟩ ∈ Q.domain),
      Q ⟨S.generator ⟨S.realOperator s v, by rw [S.generator_domain]; exact hs⟩, hAs⟩ = g s)
    {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hu : u ≤ τ) :
    pmapApply Q (S.realOperator u v) - pmapApply Q (S.realOperator s v) = ∫ r in s..u, g r := by
  have hsA : S.realOperator s v ∈ S.domain := (hdom _ (hv s ⟨hs, hsu.trans hu⟩)).1
  have hsQ : S.realOperator s v ∈ Q.domain := (hdom _ (hv s ⟨hs, hsu.trans hu⟩)).2.choose
  have huQ : S.realOperator u v ∈ Q.domain := (hdom _ (hv u ⟨hs.trans hsu, hu⟩)).2.choose
  let Asv : X := S.generator ⟨S.realOperator s v, by rw [S.generator_domain]; exact hsA⟩
  have horbit_diff : S.realOperator u v - S.realOperator s v =
      ∫ r in Ioc 0 (u - s), S.realOperator r Asv := by
    have hus : 0 ≤ u - s := sub_nonneg.mpr hsu
    have hint : IntervalIntegrable (fun r ↦ S.realOperator r Asv) volume 0 (u - s) :=
      ((S.continuous_realOperator_apply Asv).continuousOn).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hus
      ((S.realOperator_continuousOn_Ici (S.realOperator s v)).mono Icc_subset_Ici_self)
      (fun r hr ↦ (S.realOperator_hasDerivWithinAt_map_generator
        ⟨S.realOperator s v, hsA⟩ hr.1.le).mono Ioi_subset_Ici_self) hint
    rw [← intervalIntegral.integral_of_le hus, hftc, S.realOperator_zero_apply,
      ← S.realOperator_add_apply (u - s) s hus hs v, sub_add_cancel]
  have hclosed := closed_setIntegral_Ioc_mem_domain hQ_closed
    (t := u - s) ((S.continuous_realOperator_apply Asv).continuousOn)
    (hg_cont.comp (continuous_id.add (continuous_const (y := s))).continuousOn
      fun r hr ↦ by dsimp; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    (fun r hr0 hrus ↦ by
      have hrs : r + s ∈ Icc 0 τ := ⟨by linarith, by linarith⟩
      obtain ⟨hrs_dom, hArs_dom, hArs_eq⟩ := hg_eq (r + s) hrs
      have hcomm : S.realOperator r Asv =
          S.generator ⟨S.realOperator (r + s) v,
            by rw [S.generator_domain]; exact hrs_dom⟩ := by
        have h1 := (S.realOperator_generator_map ⟨S.realOperator s v, hsA⟩ (s := r)).symm
        exact h1.trans (congrArg S.generator (Subtype.ext
          (by dsimp only; rw [← S.realOperator_add_apply r s hr0 hs v])))
      exact ⟨hcomm ▸ hArs_dom, (congrArg Q (Subtype.ext hcomm)).trans hArs_eq⟩)
  obtain ⟨_, hmap⟩ := hclosed
  have hsub_dom : S.realOperator u v - S.realOperator s v ∈ Q.domain := Q.domain.sub_mem huQ hsQ
  have hmk : (⟨S.realOperator u v - S.realOperator s v, hsub_dom⟩ : Q.domain) =
      ⟨S.realOperator u v, huQ⟩ - ⟨S.realOperator s v, hsQ⟩ := Subtype.ext rfl
  have hshift : (∫ r in Ioc 0 (u - s), g (r + s)) = ∫ r in s..u, g r := by
    rw [← intervalIntegral.integral_of_le (sub_nonneg.mpr hsu)]
    have hc := intervalIntegral.integral_comp_add_right g s (a := 0) (b := u - s)
    rw [zero_add, sub_add_cancel] at hc
    exact hc
  rw [pmapApply_of_mem huQ, pmapApply_of_mem hsQ]
  calc Q ⟨S.realOperator u v, huQ⟩ - Q ⟨S.realOperator s v, hsQ⟩
      = Q ⟨S.realOperator u v - S.realOperator s v, hsub_dom⟩ := by rw [hmk, Q.map_sub]
    _ = Q ⟨∫ r in Ioc 0 (u - s), S.realOperator r Asv, _⟩ :=
          congrArg Q (Subtype.ext horbit_diff)
    _ = ∫ r in Ioc 0 (u - s), g (r + s) := hmap
    _ = ∫ r in s..u, g r := hshift

/-- Continuity of `s ↦ pmapApply Q (S.realOperator s v)` on `[0, τ]` deduced from
`pmap_orbit_sub_eq_integral`. -/
theorem pmap_orbit_continuousOn
    (S : StronglyContinuousSemigroup X) (Q : X →ₗ.[ℝ] X) (hQ_closed : Q.IsClosed)
    {D : Submodule ℝ X} {v : X} {τ : ℝ} (_hτ : 0 ≤ τ)
    (hv : ∀ s ∈ Set.Icc 0 τ, S.realOperator s v ∈ D)
    (hdom : ∀ x ∈ D, ∃ (hxS : x ∈ S.domain) (_hxQ : x ∈ Q.domain),
      S.generator ⟨x, by rw [S.generator_domain]; exact hxS⟩ ∈ Q.domain)
    {g : ℝ → X} (hg_cont : ContinuousOn g (Set.Icc 0 τ))
    (hg_eq : ∀ s ∈ Set.Icc 0 τ, ∃ (hs : S.realOperator s v ∈ S.domain)
      (hAs : S.generator ⟨S.realOperator s v, by rw [S.generator_domain]; exact hs⟩ ∈ Q.domain),
      Q ⟨S.generator ⟨S.realOperator s v, by rw [S.generator_domain]; exact hs⟩, hAs⟩ = g s) :
    ContinuousOn (fun s ↦ pmapApply Q (S.realOperator s v)) (Set.Icc 0 τ) := by
  have hprim : ∀ s ∈ Icc 0 τ,
      pmapApply Q (S.realOperator s v) = pmapApply Q v + ∫ r in (0 : ℝ)..s, g r := by
    intro s hs
    have hdiff := pmap_orbit_sub_eq_integral S Q hQ_closed hv hdom hg_cont hg_eq le_rfl hs.1 hs.2
    rw [S.realOperator_zero_apply] at hdiff
    exact eq_add_of_sub_eq' hdiff
  have hprim_cont := intervalIntegral.continuousOn_primitive (μ := volume)
    (hg_cont.integrableOn_compact isCompact_Icc)
  exact (continuousOn_const (c := pmapApply Q v) |>.add hprim_cont).congr fun s hs ↦ by
    dsimp only [Pi.add_apply]
    rw [hprim s hs, intervalIntegral.integral_of_le hs.1]

/-- Right difference-quotient limit of `s ↦ pmapApply Q (S.realOperator s v)` at `η ∈ [0, τ)`. -/
theorem pmap_orbit_tendsto_diff_quot_right
    (S : StronglyContinuousSemigroup X) (Q : X →ₗ.[ℝ] X) (hQ_closed : Q.IsClosed)
    {D : Submodule ℝ X} {v : X} {τ : ℝ}
    (hv : ∀ s ∈ Set.Icc 0 τ, S.realOperator s v ∈ D)
    (hdom : ∀ x ∈ D, ∃ (hxS : x ∈ S.domain) (_hxQ : x ∈ Q.domain),
      S.generator ⟨x, by rw [S.generator_domain]; exact hxS⟩ ∈ Q.domain)
    {g : ℝ → X} (hg_cont : ContinuousOn g (Set.Icc 0 τ))
    (hg_eq : ∀ s ∈ Set.Icc 0 τ, ∃ (hs : S.realOperator s v ∈ S.domain)
      (hAs : S.generator ⟨S.realOperator s v, by rw [S.generator_domain]; exact hs⟩ ∈ Q.domain),
      Q ⟨S.generator ⟨S.realOperator s v, by rw [S.generator_domain]; exact hs⟩, hAs⟩ = g s)
    {η : ℝ} (hη0 : 0 ≤ η) (hητ : η < τ) :
    Tendsto (fun u ↦ (u - η)⁻¹ •
        (pmapApply Q (S.realOperator u v) - pmapApply Q (S.realOperator η v)))
      (𝓝[>] η) (𝓝 (g η)) := by
  have hsdiff : ∀ x : ℝ, Ioi x \ {x} = Ioi x := fun x ↦ Set.sdiff_singleton_eq_self (lt_irrefl x)
  have hτ : 0 ≤ τ := hη0.trans hητ.le
  have hη_mem : η ∈ Icc 0 τ := ⟨hη0, hητ.le⟩
  let g_ext : ℝ → X := fun r ↦ g (max 0 (min r τ))
  have hg_ext_mem : ∀ r : ℝ, max 0 (min r τ) ∈ Icc 0 τ := fun r ↦
    ⟨le_max_left 0 _, max_le hτ (min_le_right r τ)⟩
  have hg_ext : Continuous g_ext :=
    hg_cont.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hg_ext_mem
  have hg_ext_eq : ∀ r ∈ Icc 0 τ, g_ext r = g r := fun r hr ↦ by
    dsimp only [g_ext]
    rw [min_eq_left hr.2, max_eq_right hr.1]
  have hint_d := (intervalIntegral.integral_hasDerivAt_right
    (hg_ext.intervalIntegrable (μ := volume) 0 η)
    (hg_ext.stronglyMeasurableAtFilter _ _)
    hg_ext.continuousAt).hasDerivWithinAt (s := Ioi η)
  rw [hg_ext_eq η hη_mem] at hint_d
  have hd : HasDerivWithinAt (fun r ↦ pmapApply Q (S.realOperator r v)) (g η) (Ioi η) η := by
    refine (hint_d.const_add (pmapApply Q v)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hητ] with r hr
      have hr_mem : r ∈ Icc 0 τ := ⟨hη0.trans hr.1.le, hr.2.le⟩
      have hdiff := pmap_orbit_sub_eq_integral S Q hQ_closed hv hdom hg_cont hg_eq
        le_rfl hr_mem.1 hr_mem.2
      rw [S.realOperator_zero_apply] at hdiff
      rw [eq_add_of_sub_eq' hdiff]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ (hg_ext_eq s ?_).symm
      rw [uIcc_of_le hr_mem.1] at hs
      exact ⟨hs.1, hs.2.trans hr_mem.2⟩
    · have hdiff := pmap_orbit_sub_eq_integral S Q hQ_closed hv hdom hg_cont hg_eq
        le_rfl hη0 hητ.le
      rw [S.realOperator_zero_apply] at hdiff
      rw [eq_add_of_sub_eq' hdiff]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ (hg_ext_eq s ?_).symm
      rw [uIcc_of_le hη0] at hs
      exact ⟨hs.1, hs.2.trans hητ.le⟩
  rw [hasDerivWithinAt_iff_tendsto_slope, hsdiff η] at hd
  exact hd.congr fun u ↦ slope_def_module _ η u

/-- Right difference-quotient limit of `u ↦ pmapApply Q (S.realOperator (τ - u) v)` at
`η ∈ [0, τ)`. -/
theorem pmap_orbit_reverse_tendsto_diff_quot_right
    (S : StronglyContinuousSemigroup X) (Q : X →ₗ.[ℝ] X) (hQ_closed : Q.IsClosed)
    {D : Submodule ℝ X} {v : X} {τ : ℝ}
    (hv : ∀ s ∈ Set.Icc 0 τ, S.realOperator s v ∈ D)
    (hdom : ∀ x ∈ D, ∃ (hxS : x ∈ S.domain) (_hxQ : x ∈ Q.domain),
      S.generator ⟨x, by rw [S.generator_domain]; exact hxS⟩ ∈ Q.domain)
    {g : ℝ → X} (hg_cont : ContinuousOn g (Set.Icc 0 τ))
    (hg_eq : ∀ s ∈ Set.Icc 0 τ, ∃ (hs : S.realOperator s v ∈ S.domain)
      (hAs : S.generator ⟨S.realOperator s v, by rw [S.generator_domain]; exact hs⟩ ∈ Q.domain),
      Q ⟨S.generator ⟨S.realOperator s v, by rw [S.generator_domain]; exact hs⟩, hAs⟩ = g s)
    {η : ℝ} (hη0 : 0 ≤ η) (hητ : η < τ) :
    Tendsto (fun u ↦ (u - η)⁻¹ •
        (pmapApply Q (S.realOperator (τ - u) v) - pmapApply Q (S.realOperator (τ - η) v)))
      (𝓝[>] η) (𝓝 (-g (τ - η))) := by
  have hsdiff : ∀ x : ℝ, Ioi x \ {x} = Ioi x := fun x ↦ Set.sdiff_singleton_eq_self (lt_irrefl x)
  have hτ : 0 ≤ τ := hη0.trans hητ.le
  have hτη_mem : τ - η ∈ Icc 0 τ := ⟨sub_nonneg.mpr hητ.le, sub_le_self τ hη0⟩
  let g_ext : ℝ → X := fun r ↦ g (max 0 (min r τ))
  have hg_ext_mem : ∀ r : ℝ, max 0 (min r τ) ∈ Icc 0 τ := fun r ↦
    ⟨le_max_left 0 _, max_le hτ (min_le_right r τ)⟩
  have hg_ext : Continuous g_ext :=
    hg_cont.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hg_ext_mem
  have hg_ext_eq : ∀ r ∈ Icc 0 τ, g_ext r = g r := fun r hr ↦ by
    dsimp only [g_ext]
    rw [min_eq_left hr.2, max_eq_right hr.1]
  have hint_deriv : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, g_ext s) (g_ext (τ - η)) (τ - η) :=
    intervalIntegral.integral_hasDerivAt_right
      (hg_ext.intervalIntegrable (μ := volume) 0 (τ - η))
      (hg_ext.stronglyMeasurableAtFilter _ _)
      hg_ext.continuousAt
  have hcomp : HasDerivAt (fun u ↦ pmapApply Q v + ∫ s in (0 : ℝ)..(τ - u), g_ext s)
      (-g (τ - η)) η := by
    have hd := hint_deriv.scomp η ((hasDerivAt_const η τ).sub (hasDerivAt_id η))
    rw [hg_ext_eq (τ - η) hτη_mem] at hd
    simpa [neg_one_smul] using hd.const_add (pmapApply Q v)
  have hd : HasDerivWithinAt (fun u ↦ pmapApply Q (S.realOperator (τ - u) v))
      (-g (τ - η)) (Ioi η) η := by
    refine (hcomp.hasDerivWithinAt (s := Ioi η)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hητ] with u hu
      have hτu_mem : τ - u ∈ Icc 0 τ := ⟨sub_nonneg.mpr hu.2.le, sub_le_self τ (hη0.trans hu.1.le)⟩
      have hdiff := pmap_orbit_sub_eq_integral S Q hQ_closed hv hdom hg_cont hg_eq
        le_rfl hτu_mem.1 hτu_mem.2
      rw [S.realOperator_zero_apply] at hdiff
      rw [eq_add_of_sub_eq' hdiff]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ (hg_ext_eq s ?_).symm
      rw [uIcc_of_le hτu_mem.1] at hs
      exact ⟨hs.1, hs.2.trans hτu_mem.2⟩
    · have hdiff := pmap_orbit_sub_eq_integral S Q hQ_closed hv hdom hg_cont hg_eq
        le_rfl hτη_mem.1 hτη_mem.2
      rw [S.realOperator_zero_apply] at hdiff
      rw [eq_add_of_sub_eq' hdiff]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ (hg_ext_eq s ?_).symm
      rw [uIcc_of_le hτη_mem.1] at hs
      exact ⟨hs.1, hs.2.trans hτη_mem.2⟩
  rw [hasDerivWithinAt_iff_tendsto_slope, hsdiff η] at hd
  exact hd.congr fun u ↦ slope_def_module _ η u

end OrbitPrimitives

section ConjugatedOrbits

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Positive-time left-conjugated orbit expansion: if `[A, Q] = Q₁` on `D` and `S_A(s) w ∈ D` for
all `s ∈ [0, τ]`, then for `0 ≤ ξ ≤ τ`,
`e^{(τ - ξ) A} Q e^{ξ A} w = e^{τ A} Q w - ∫_0^ξ e^{(τ - η) A} Q₁ e^{η A} w dη`. -/
theorem semigroup_conj_left_eq_sub_integral (S_A : StronglyContinuousSemigroup X)
    {Q Q₁ : X →ₗ.[ℝ] X} {D : Submodule ℝ X}
    (hQ_closed : Q.IsClosed)
    (hQ : IsCommutatorOn S_A.generator Q Q₁ D)
    {w : X} {τ ξ : ℝ} (hw : ∀ s ∈ Set.Icc 0 τ, S_A.realOperator s w ∈ D)
    (hQA_cont : ∃ g : ℝ → X, ContinuousOn g (Set.Icc 0 τ) ∧
      ∀ s ∈ Set.Icc 0 τ, ∃ (hs : S_A.realOperator s w ∈ S_A.domain)
        (hAs : S_A.generator ⟨S_A.realOperator s w, by rw [S_A.generator_domain]; exact hs⟩ ∈
          Q.domain),
        Q ⟨S_A.generator ⟨S_A.realOperator s w, by rw [S_A.generator_domain]; exact hs⟩, hAs⟩ =
          g s)
    (hQ₁_cont : ContinuousAlongOn Q₁ (fun s ↦ S_A.realOperator s w) (Set.Icc 0 τ))
    (hξ : 0 ≤ ξ) (hξτ : ξ ≤ τ) :
    S_A.realOperator (τ - ξ) (pmapApply Q (S_A.realOperator ξ w)) =
      S_A.realOperator τ (pmapApply Q w) -
        ∫ η in (0 : ℝ)..ξ, S_A.realOperator (τ - η) (pmapApply Q₁ (S_A.realOperator η w)) := by
  have hsdiff : ∀ η : ℝ, Ioi η \ {η} = Ioi η := fun η ↦ Set.sdiff_singleton_eq_self (lt_irrefl η)
  have hτ : 0 ≤ τ := hξ.trans hξτ
  obtain ⟨g, hg_cont, hg_eq⟩ := hQA_cont
  have hdom : ∀ x ∈ D, ∃ (hxA : x ∈ S_A.domain) (_hxQ : x ∈ Q.domain),
      S_A.generator ⟨x, by rw [S_A.generator_domain]; exact hxA⟩ ∈ Q.domain := by
    intro x hx
    obtain ⟨hxA, hxQ, _, hAQ, _, _⟩ := isCommutatorOn_iff.mp hQ x hx
    rw [S_A.generator_domain] at hxA
    exact ⟨hxA, hxQ, hAQ⟩
  have hq_cont : ContinuousOn (fun s ↦ pmapApply Q (S_A.realOperator s w)) (Icc 0 τ) :=
    pmap_orbit_continuousOn S_A Q hQ_closed hτ hw hdom hg_cont hg_eq
  have hq₁_cont : ContinuousOn (fun s ↦ pmapApply Q₁ (S_A.realOperator s w)) (Icc 0 τ) :=
    hQ₁_cont.continuousOn_pmapApply
  let φ : ℝ → X := fun η ↦ S_A.realOperator (τ - η) (pmapApply Q (S_A.realOperator η w))
  let ψ : ℝ → X := fun η ↦ -S_A.realOperator (τ - η) (pmapApply Q₁ (S_A.realOperator η w))
  have hφ_cont : ContinuousOn φ (Icc 0 ξ) :=
    S_A.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
      (hq_cont.mono (Icc_subset_Icc_right hξτ))
  have hψ_int : IntervalIntegrable ψ volume 0 ξ :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hξ]
      exact (S_A.continuousOn_realOperator_apply
        ((continuous_const (y := τ)).sub continuous_id).continuousOn
        (hq₁_cont.mono (Icc_subset_Icc_right hξτ))).neg)
  have hderiv : ∀ η ∈ Ioo 0 ξ, HasDerivWithinAt φ (ψ η) (Ioi η) η := by
    intro η hη
    have hητ : η < τ := lt_of_lt_of_le hη.2 hξτ
    have hη_mem : η ∈ Icc 0 τ := ⟨hη.1.le, hητ.le⟩
    obtain ⟨hη_dom, hQη_xdom, hQη_dom, hAQ_dom, hQ₁η_dom, hcomm⟩ :=
      isCommutatorOn_iff.mp hQ _ (hw η hη_mem)
    rw [S_A.generator_domain] at hη_dom hQη_dom
    obtain ⟨hs_dom, hAs_dom, hg_η⟩ := hg_eq η hη_mem
    rw [hasDerivWithinAt_iff_tendsto_slope, hsdiff η]
    have hq_deriv :=
      pmap_orbit_tendsto_diff_quot_right S_A Q hQ_closed hw hdom hg_cont hg_eq hη.1.le hητ
    have ht1 : Tendsto (fun u ↦ S_A.realOperator (τ - u)
        ((u - η)⁻¹ • (pmapApply Q (S_A.realOperator u w) -
          pmapApply Q (S_A.realOperator η w))))
        (𝓝[>] η) (𝓝 (S_A.realOperator (τ - η) (g η))) :=
      tendsto_semigroup_sub_apply S_A hq_deriv
    have hqη_mem : pmapApply Q (S_A.realOperator η w) ∈ S_A.domain := by
      rw [pmapApply_of_mem hQη_xdom]
      exact hQη_dom
    have ht2 : Tendsto (fun u ↦ (u - η)⁻¹ •
        (S_A.realOperator (τ - u) (pmapApply Q (S_A.realOperator η w)) -
          S_A.realOperator (τ - η) (pmapApply Q (S_A.realOperator η w))))
        (𝓝[>] η) (𝓝 (-S_A.realOperator (τ - η)
          (S_A.generator ⟨pmapApply Q (S_A.realOperator η w),
            by rw [S_A.generator_domain]; exact hqη_mem⟩))) :=
      tendsto_semigroup_reverse_diff_quot_right S_A hqη_mem hητ
    have hlim : S_A.realOperator (τ - η) (g η) +
        -S_A.realOperator (τ - η)
          (S_A.generator ⟨pmapApply Q (S_A.realOperator η w),
            by rw [S_A.generator_domain]; exact hqη_mem⟩) = ψ η := by
      dsimp only [ψ]
      have hgen_q : S_A.generator ⟨pmapApply Q (S_A.realOperator η w),
          by rw [S_A.generator_domain]; exact hqη_mem⟩ =
          S_A.generator ⟨Q ⟨S_A.realOperator η w, hQη_xdom⟩,
            by rw [S_A.generator_domain]; exact hQη_dom⟩ :=
        congrArg S_A.generator (Subtype.ext (pmapApply_of_mem hQη_xdom))
      have hg_eq' : g η = Q ⟨S_A.generator ⟨S_A.realOperator η w,
          by rw [S_A.generator_domain]; exact hη_dom⟩, hAQ_dom⟩ := by
        rw [← hg_η]
      have hsub : g η + -S_A.generator ⟨pmapApply Q (S_A.realOperator η w),
          by rw [S_A.generator_domain]; exact hqη_mem⟩ =
          -pmapApply Q₁ (S_A.realOperator η w) := by
        rw [hgen_q, hg_eq', ← sub_eq_add_neg, ← neg_sub (S_A.generator _), hcomm,
          ← pmapApply_of_mem hQ₁η_dom]
      rw [← map_neg, ← map_add, hsub, map_neg]
    refine (hlim ▸ (ht1.add ht2)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u _
    simp only [slope_def_module, φ, map_smul, map_sub]
    module
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hξ hφ_cont hderiv hψ_int
  have hφ0 : φ 0 = S_A.realOperator τ (pmapApply Q w) := by simp [φ]
  have hint_neg : (∫ η in (0 : ℝ)..ξ, ψ η) =
      -∫ η in (0 : ℝ)..ξ, S_A.realOperator (τ - η) (pmapApply Q₁ (S_A.realOperator η w)) :=
    intervalIntegral.integral_neg
      (f := fun η ↦ S_A.realOperator (τ - η) (pmapApply Q₁ (S_A.realOperator η w)))
  rw [hint_neg, hφ0] at hftc
  have h1 := congrArg (· + S_A.realOperator τ (pmapApply Q w)) hftc
  dsimp only [φ] at h1
  rw [sub_add_cancel, add_comm] at h1
  simpa only [sub_eq_add_neg] using h1.symm

/-- Positive-time right-conjugated orbit expansion: if `[B, Q] = Q₂` on `D` and `S_B(s) w ∈ D`
for all `s ∈ [0, τ]`, then for `0 ≤ ξ ≤ τ`,
`e^{ξ B} Q e^{(τ - ξ) B} w = Q e^{τ B} w + ∫_0^ξ e^{η B} Q₂ e^{(τ - η) B} w dη`. -/
theorem semigroup_conj_right_eq_add_integral (S_B : StronglyContinuousSemigroup X)
    {Q Q₂ : X →ₗ.[ℝ] X} {D : Submodule ℝ X}
    (hQ_closed : Q.IsClosed)
    (hQ : IsCommutatorOn S_B.generator Q Q₂ D)
    {w : X} {τ ξ : ℝ} (hw : ∀ s ∈ Set.Icc 0 τ, S_B.realOperator s w ∈ D)
    (hQB_cont : ∃ g : ℝ → X, ContinuousOn g (Set.Icc 0 τ) ∧
      ∀ s ∈ Set.Icc 0 τ, ∃ (hs : S_B.realOperator s w ∈ S_B.domain)
        (hBs : S_B.generator ⟨S_B.realOperator s w, by rw [S_B.generator_domain]; exact hs⟩ ∈
          Q.domain),
        Q ⟨S_B.generator ⟨S_B.realOperator s w, by rw [S_B.generator_domain]; exact hs⟩, hBs⟩ =
          g s)
    (hQ₂_cont : ContinuousAlongOn Q₂ (fun s ↦ S_B.realOperator s w) (Set.Icc 0 τ))
    (hξ : 0 ≤ ξ) (hξτ : ξ ≤ τ) :
    S_B.realOperator ξ (pmapApply Q (S_B.realOperator (τ - ξ) w)) =
      pmapApply Q (S_B.realOperator τ w) +
        ∫ η in (0 : ℝ)..ξ, S_B.realOperator η (pmapApply Q₂ (S_B.realOperator (τ - η) w)) := by
  have hsdiff : ∀ η : ℝ, Ioi η \ {η} = Ioi η := fun η ↦ Set.sdiff_singleton_eq_self (lt_irrefl η)
  have hτ : 0 ≤ τ := hξ.trans hξτ
  obtain ⟨g, hg_cont, hg_eq⟩ := hQB_cont
  have hdom : ∀ x ∈ D, ∃ (hxB : x ∈ S_B.domain) (_hxQ : x ∈ Q.domain),
      S_B.generator ⟨x, by rw [S_B.generator_domain]; exact hxB⟩ ∈ Q.domain := by
    intro x hx
    obtain ⟨hxB, hxQ, _, hBQ, _, _⟩ := isCommutatorOn_iff.mp hQ x hx
    rw [S_B.generator_domain] at hxB
    exact ⟨hxB, hxQ, hBQ⟩
  have hq_cont : ContinuousOn (fun s ↦ pmapApply Q (S_B.realOperator s w)) (Icc 0 τ) :=
    pmap_orbit_continuousOn S_B Q hQ_closed hτ hw hdom hg_cont hg_eq
  have hq₂_cont : ContinuousOn (fun s ↦ pmapApply Q₂ (S_B.realOperator s w)) (Icc 0 τ) :=
    hQ₂_cont.continuousOn_pmapApply
  let φ : ℝ → X := fun η ↦ S_B.realOperator η (pmapApply Q (S_B.realOperator (τ - η) w))
  let ψ : ℝ → X := fun η ↦ S_B.realOperator η (pmapApply Q₂ (S_B.realOperator (τ - η) w))
  have hmaps : MapsTo (fun η : ℝ ↦ τ - η) (Icc 0 ξ) (Icc 0 τ) := fun η hη ↦
    ⟨sub_nonneg.mpr (hη.2.trans hξτ), sub_le_self τ hη.1⟩
  have hφ_cont : ContinuousOn φ (Icc 0 ξ) :=
    S_B.continuousOn_realOperator_apply continuous_id.continuousOn
      (hq_cont.comp (continuous_const.sub continuous_id).continuousOn hmaps)
  have hψ_int : IntervalIntegrable ψ volume 0 ξ :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hξ]
      exact S_B.continuousOn_realOperator_apply continuous_id.continuousOn
        (hq₂_cont.comp ((continuous_const (y := τ)).sub continuous_id).continuousOn hmaps))
  have hderiv : ∀ η ∈ Ioo 0 ξ, HasDerivWithinAt φ (ψ η) (Ioi η) η := by
    intro η hη
    have hητ : η < τ := lt_of_lt_of_le hη.2 hξτ
    have hτη_nonneg : 0 ≤ τ - η := sub_nonneg.mpr hητ.le
    have hτη_mem : τ - η ∈ Icc 0 τ := ⟨hτη_nonneg, sub_le_self τ hη.1.le⟩
    obtain ⟨hτη_dom, hQτη_xdom, hQτη_dom, hBQ_dom, hQ₂τη_dom, hcomm⟩ :=
      isCommutatorOn_iff.mp hQ _ (hw (τ - η) hτη_mem)
    rw [S_B.generator_domain] at hτη_dom hQτη_dom
    obtain ⟨hs_dom, hBs_dom, hg_τη⟩ := hg_eq (τ - η) hτη_mem
    rw [hasDerivWithinAt_iff_tendsto_slope, hsdiff η]
    have hqτη_mem : pmapApply Q (S_B.realOperator (τ - η) w) ∈ S_B.domain := by
      rw [pmapApply_of_mem hQτη_xdom]
      exact hQτη_dom
    have ht1 : Tendsto (fun u ↦ (u - η)⁻¹ •
        (S_B.realOperator u (pmapApply Q (S_B.realOperator (τ - η) w)) -
          S_B.realOperator η (pmapApply Q (S_B.realOperator (τ - η) w))))
        (𝓝[>] η) (𝓝 (S_B.realOperator η
          (S_B.generator ⟨pmapApply Q (S_B.realOperator (τ - η) w),
            by rw [S_B.generator_domain]; exact hqτη_mem⟩))) := by
      have h := tendsto_semigroup_diff_quot_right S_B hqτη_mem hη.1.le
      rwa [S_B.realOperator_generator_map ⟨pmapApply Q (S_B.realOperator (τ - η) w),
        hqτη_mem⟩] at h
    have hrev_q :=
      pmap_orbit_reverse_tendsto_diff_quot_right S_B Q hQ_closed hw hdom hg_cont hg_eq
        hη.1.le hητ
    have ht2 : Tendsto (fun u ↦ S_B.realOperator u
        ((u - η)⁻¹ • (pmapApply Q (S_B.realOperator (τ - u) w) -
          pmapApply Q (S_B.realOperator (τ - η) w))))
        (𝓝[>] η) (𝓝 (S_B.realOperator η (-g (τ - η)))) := by
      have hcont : Continuous (fun p : ℝ × X ↦ S_B.realOperator p.1 p.2) :=
        continuous_realOperator_comp S_B continuous_fst continuous_snd
      have hpair : Tendsto (fun u ↦ (u, (u - η)⁻¹ •
          (pmapApply Q (S_B.realOperator (τ - u) w) -
            pmapApply Q (S_B.realOperator (τ - η) w))))
          (𝓝[>] η) (𝓝 (η, -g (τ - η))) := by
        rw [nhds_prod_eq]
        exact (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk hrev_q
      exact (hcont.continuousAt.tendsto).comp hpair
    have hlim : S_B.realOperator η
        (S_B.generator ⟨pmapApply Q (S_B.realOperator (τ - η) w),
          by rw [S_B.generator_domain]; exact hqτη_mem⟩) +
        S_B.realOperator η (-g (τ - η)) = ψ η := by
      dsimp only [ψ]
      have hgen_q : S_B.generator ⟨pmapApply Q (S_B.realOperator (τ - η) w),
          by rw [S_B.generator_domain]; exact hqτη_mem⟩ =
          S_B.generator ⟨Q ⟨S_B.realOperator (τ - η) w, hQτη_xdom⟩,
            by rw [S_B.generator_domain]; exact hQτη_dom⟩ :=
        congrArg S_B.generator (Subtype.ext (pmapApply_of_mem hQτη_xdom))
      have hg_eq' : g (τ - η) = Q ⟨S_B.generator ⟨S_B.realOperator (τ - η) w,
          by rw [S_B.generator_domain]; exact hτη_dom⟩, hBQ_dom⟩ := by
        rw [← hg_τη]
      rw [hgen_q, hg_eq', ← map_add, ← sub_eq_add_neg, hcomm, ← pmapApply_of_mem hQ₂τη_dom]
    refine (hlim ▸ (ht1.add ht2)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u _
    simp only [slope_def_module, φ, map_smul, map_sub]
    module
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hξ hφ_cont hderiv hψ_int
  have hφ0 : φ 0 = pmapApply Q (S_B.realOperator τ w) := by simp [φ]
  rw [hφ0] at hftc
  have h1 := congrArg (pmapApply Q (S_B.realOperator τ w) + ·) hftc
  dsimp only [φ] at h1
  simpa only [add_sub_cancel] using h1.symm

end ConjugatedOrbits

/-! ### 2. Duhamel Commutator Identities -/

section DuhamelCommutators

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Duhamel commutator identity `[e^{τ A}, B] v = ∫_0^τ e^{(τ - ξ) A} [A, B] e^{ξ A} v dξ` for
`0 ≤ τ` whenever `e^{s A} v ∈ D` for `s ∈ [0, τ]` and `s ↦ B (A e^{s A} v)` is continuous on
`[0, τ]`. -/
theorem semigroup_commutator_eq_integral [CompleteSpace X]
    (S_A S_B : StronglyContinuousSemigroup X)
    {Q_AB : X →ₗ.[ℝ] X} {D : Submodule ℝ X}
    (hQ : IsCommutatorOn S_A.generator S_B.generator Q_AB D)
    {v : X} {τ : ℝ} (hτ : 0 ≤ τ) (hv : ∀ s ∈ Set.Icc 0 τ, S_A.realOperator s v ∈ D)
    (hBA_cont : ∃ g : ℝ → X, ContinuousOn g (Set.Icc 0 τ) ∧
      ∀ s ∈ Set.Icc 0 τ, ∃ (hs : S_A.realOperator s v ∈ S_A.domain)
        (hAs : S_A.generator ⟨S_A.realOperator s v, by rw [S_A.generator_domain]; exact hs⟩ ∈
          S_B.domain),
        S_B.generator ⟨S_A.generator ⟨S_A.realOperator s v, by rw [S_A.generator_domain]; exact hs⟩,
          by rw [S_B.generator_domain]; exact hAs⟩ = g s)
    (hQ_cont : ContinuousAlongOn Q_AB (fun s ↦ S_A.realOperator s v) (Set.Icc 0 τ))
    {hvB : v ∈ S_B.generator.domain} {hAvB : S_A.realOperator τ v ∈ S_B.generator.domain} :
    S_A.realOperator τ (S_B.generator ⟨v, hvB⟩) -
      S_B.generator ⟨S_A.realOperator τ v, hAvB⟩ =
      ∫ ξ in (0 : ℝ)..τ, S_A.realOperator (τ - ξ) (pmapApply Q_AB (S_A.realOperator ξ v)) := by
  classical
  have hsdiff : ∀ η : ℝ, Ioi η \ {η} = Ioi η := fun η ↦ Set.sdiff_singleton_eq_self (lt_irrefl η)
  obtain ⟨g, hg_cont, hg_eq⟩ := hBA_cont
  have hv0_D : v ∈ D := by
    simpa only [S_A.realOperator_zero_apply] using hv 0 ⟨le_rfl, hτ⟩
  have hdom : ∀ x ∈ D, ∃ (hxA : x ∈ S_A.domain) (_hxB : x ∈ S_B.generator.domain),
      S_A.generator ⟨x, by rw [S_A.generator_domain]; exact hxA⟩ ∈ S_B.generator.domain := by
    intro x hx
    obtain ⟨hxA, hxB, _, hAB, _, _⟩ := isCommutatorOn_iff.mp hQ x hx
    rw [S_A.generator_domain] at hxA
    exact ⟨hxA, hxB, hAB⟩
  have hg_eq' : ∀ s ∈ Set.Icc 0 τ, ∃ (hs : S_A.realOperator s v ∈ S_A.domain)
      (hAs : S_A.generator ⟨S_A.realOperator s v, by rw [S_A.generator_domain]; exact hs⟩ ∈
        S_B.generator.domain),
      S_B.generator ⟨S_A.generator ⟨S_A.realOperator s v, by rw [S_A.generator_domain]; exact hs⟩,
        hAs⟩ = g s := by
    intro s hs
    obtain ⟨hs', hAs', hgs⟩ := hg_eq s hs
    exact ⟨hs', by rw [S_B.generator_domain]; exact hAs', hgs⟩
  have hBvA : S_B.generator ⟨v, hvB⟩ ∈ S_A.domain := by
    obtain ⟨_, _, hBA, _, _, _⟩ := isCommutatorOn_iff.mp hQ v hv0_D
    rw [S_A.generator_domain] at hBA
    simpa only [S_A.realOperator_zero_apply] using hBA
  let b : ℝ → X := fun s ↦ pmapApply S_B.generator (S_A.realOperator s v)
  have hb0_eq : b 0 = S_B.generator ⟨v, hvB⟩ := by
    dsimp only [b]
    rw [S_A.realOperator_zero_apply, pmapApply_of_mem hvB]
  have hbτ_eq : b τ = S_B.generator ⟨S_A.realOperator τ v, hAvB⟩ := by
    dsimp only [b]
    exact pmapApply_of_mem hAvB
  have hb_cont : ContinuousOn b (Icc 0 τ) :=
    pmap_orbit_continuousOn S_A S_B.generator S_B.isClosed_generator hτ hv hdom hg_cont hg_eq'
  have hq_cont : ContinuousOn (fun ξ ↦ pmapApply Q_AB (S_A.realOperator ξ v)) (Icc 0 τ) :=
    hQ_cont.continuousOn_pmapApply
  let z : ℝ → X := fun s ↦ S_A.realOperator s (S_B.generator ⟨v, hvB⟩) - b s
  let Φ : ℝ → X := fun ξ ↦ S_A.realOperator (τ - ξ) (z ξ)
  let ψ : ℝ → X := fun ξ ↦ S_A.realOperator (τ - ξ) (pmapApply Q_AB (S_A.realOperator ξ v))
  have hz_cont : ContinuousOn z (Icc 0 τ) :=
    ((S_A.continuous_realOperator_apply _).continuousOn).sub hb_cont
  have hΦ_cont : ContinuousOn Φ (Icc 0 τ) :=
    S_A.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn hz_cont
  have hψ_int : IntervalIntegrable ψ volume 0 τ :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hτ]
      exact S_A.continuousOn_realOperator_apply
        ((continuous_const (y := τ)).sub continuous_id).continuousOn hq_cont)
  have hderiv : ∀ ξ ∈ Ioo 0 τ, HasDerivWithinAt Φ (ψ ξ) (Ioi ξ) ξ := by
    intro ξ hξ
    have hξ_mem : ξ ∈ Icc 0 τ := ⟨hξ.1.le, hξ.2.le⟩
    obtain ⟨hξA, hξB, hBA_ξ, hAB_ξ, hQ_ξ, hcomm_ξ⟩ := isCommutatorOn_iff.mp hQ _ (hv ξ hξ_mem)
    rw [S_A.generator_domain] at hξA hBA_ξ
    have hbξ_eq : b ξ = S_B.generator ⟨S_A.realOperator ξ v, hξB⟩ := pmapApply_of_mem hξB
    have hzξ_dom : z ξ ∈ S_A.domain :=
      S_A.domain.sub_mem (S_A.realOperator_mem_domain hBvA) (hbξ_eq ▸ hBA_ξ)
    have hb_deriv := pmap_orbit_tendsto_diff_quot_right S_A S_B.generator S_B.isClosed_generator
      hv hdom hg_cont hg_eq' hξ.1.le hξ.2
    have hz_deriv : Tendsto (fun u ↦ (u - ξ)⁻¹ • (z u - z ξ)) (𝓝[>] ξ)
        (𝓝 (S_A.generator ⟨S_A.realOperator ξ (S_B.generator ⟨v, hvB⟩),
          by rw [S_A.generator_domain]; exact S_A.realOperator_mem_domain hBvA⟩ - g ξ)) := by
      have hd1 := tendsto_semigroup_diff_quot_right S_A hBvA hξ.1.le
      refine (hd1.sub hb_deriv).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u _
      simp only [z, smul_sub]
      abel
    have ht1 := tendsto_semigroup_sub_apply S_A (τ := τ) hz_deriv
    have ht2 := tendsto_semigroup_reverse_diff_quot_right S_A hzξ_dom hξ.2
    obtain ⟨_, _, hg_ξ⟩ := hg_eq' ξ hξ_mem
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
          S_A.generator ⟨S_B.generator ⟨S_A.realOperator ξ v, hξB⟩,
            by rw [S_A.generator_domain]; exact hBA_ξ⟩ := by
        have hmk : (⟨z ξ, by rw [S_A.generator_domain]; exact hzξ_dom⟩ : S_A.generator.domain) =
            ⟨S_A.realOperator ξ (S_B.generator ⟨v, hvB⟩),
              by rw [S_A.generator_domain]; exact S_A.realOperator_mem_domain hBvA⟩ -
            ⟨S_B.generator ⟨S_A.realOperator ξ v, hξB⟩,
              by rw [S_A.generator_domain]; exact hBA_ξ⟩ :=
          Subtype.ext (by simp [z, hbξ_eq])
        rw [hmk, S_A.generator.map_sub]
      rw [hz_split, ← hg_ξ, pmapApply_of_mem hQ_ξ, ← hcomm_ξ]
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
    {Q_AB : X →ₗ.[ℝ] X} {D : Submodule ℝ X}
    (hQ : IsCommutatorOn S_A.generator S_B.generator Q_AB D)
    {v : X} {τ : ℝ} (hτ : 0 ≤ τ) (hv : ∀ s ∈ Set.Icc 0 τ, S_B.realOperator s v ∈ D)
    (hAB_cont : ∃ g : ℝ → X, ContinuousOn g (Set.Icc 0 τ) ∧
      ∀ s ∈ Set.Icc 0 τ, ∃ (hs : S_B.realOperator s v ∈ S_B.domain)
        (hBs : S_B.generator ⟨S_B.realOperator s v, by rw [S_B.generator_domain]; exact hs⟩ ∈
          S_A.domain),
        S_A.generator ⟨S_B.generator ⟨S_B.realOperator s v, by rw [S_B.generator_domain]; exact hs⟩,
          by rw [S_A.generator_domain]; exact hBs⟩ = g s)
    (hQ_cont : ContinuousAlongOn Q_AB (fun s ↦ S_B.realOperator s v) (Set.Icc 0 τ))
    {hvA : v ∈ S_A.generator.domain} {hBvA : S_B.realOperator τ v ∈ S_A.generator.domain} :
    S_A.generator ⟨S_B.realOperator τ v, hBvA⟩ -
      S_B.realOperator τ (S_A.generator ⟨v, hvA⟩) =
      ∫ ξ in (0 : ℝ)..τ, S_B.realOperator ξ (pmapApply Q_AB (S_B.realOperator (τ - ξ) v)) := by
  have hsymm := semigroup_commutator_eq_integral S_B S_A hQ.symm hτ hv hAB_cont hQ_cont.neg
    (hvB := hvA) (hAvB := hBvA)
  have hneg : S_A.generator ⟨S_B.realOperator τ v, hBvA⟩ -
      S_B.realOperator τ (S_A.generator ⟨v, hvA⟩) =
      ∫ ξ in (0 : ℝ)..τ, S_B.realOperator (τ - ξ) (pmapApply Q_AB (S_B.realOperator ξ v)) := by
    have h1 := congrArg Neg.neg hsymm
    simp only [neg_sub, pmapApply_neg, map_neg, intervalIntegral.integral_neg, neg_neg] at h1
    exact h1
  rw [hneg]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun ξ ↦ S_B.realOperator (τ - ξ) (pmapApply Q_AB (S_B.realOperator ξ v))) τ (a := 0) (b := τ)
  simpa only [sub_self, sub_zero, sub_sub_cancel] using hsub.symm

end DuhamelCommutators

/-! ### 3. Duhamel Representations of Splitting Errors -/

section SplittingErrors

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Double-integral Duhamel representation of the Lie--Trotter splitting error
`E_LT(A, B; t) u₀ = ∫_0^t e^{(t - τ)(A + B)} ∫_0^τ e^{(τ - ξ) A} [A, B] e^{ξ A} e^{τ B} u₀ dξ dτ`
for `0 ≤ t`. -/
theorem lieTrotterError_eq_integral_commutator (S_A S_B S_C : StronglyContinuousSemigroup X)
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
            by rw [S_A.generator_domain]; exact hξ⟩ ∈ S_B.domain),
          S_B.generator ⟨S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ u₀),
            by rw [S_A.generator_domain]; exact hξ⟩,
            by rw [S_B.generator_domain]; exact hAξ⟩ = g τ ξ)
    (hQ_cont : ContinuousAlongOn Q_AB
      (fun p : ℝ × ℝ ↦ S_A.realOperator p.2 (S_B.realOperator p.1 u₀))
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 t ∧ p.2 ∈ Set.Icc 0 p.1}) :
    lieTrotterError S_A S_B S_C t u₀ =
      ∫ τ in (0 : ℝ)..t, S_C.realOperator (t - τ)
        (∫ ξ in (0 : ℝ)..τ, S_A.realOperator (τ - ξ)
          (pmapApply Q_AB (S_A.realOperator ξ (S_B.realOperator τ u₀)))) := by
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
      (pmapApply Q_AB (S_A.realOperator ξ (S_B.realOperator τ u₀))))
  have hΨ_cont : ContinuousOn Ψ (Icc 0 t) :=
    (continuous_realOperator_comp S_C (continuous_const.sub continuous_id)
      (continuous_realOperator_comp S_A continuous_id
        (S_B.continuous_realOperator_apply u₀))).continuousOn
  have hφ_int : IntervalIntegrable φ volume 0 t := by
    have hF_cont : ContinuousOn (Function.uncurry fun τ ξ ↦ S_A.realOperator (τ - ξ)
        (pmapApply Q_AB (S_A.realOperator ξ (S_B.realOperator τ u₀))))
        {p : ℝ × ℝ | p.1 ∈ Icc 0 t ∧ p.2 ∈ Icc 0 p.1} :=
      S_A.continuousOn_realOperator_apply (continuous_fst.sub continuous_snd).continuousOn
        hQ_cont.continuousOn_pmapApply
    have hinner := continuousOn_parametric_intervalIntegral ht hF_cont
    exact ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le ht]
      exact S_C.continuousOn_realOperator_apply
        ((continuous_const (y := t)).sub continuous_id).continuousOn hinner)
  have hderiv : ∀ τ ∈ Ioo 0 t, HasDerivWithinAt Ψ (φ τ) (Ioi τ) τ := by
    intro τ hτ
    have hτ_mem : τ ∈ Icc 0 t := ⟨hτ.1.le, hτ.2.le⟩
    obtain ⟨hBτ_D, hABτ_D⟩ := hu τ hτ_mem
    obtain ⟨hτ_A, hτ_B, hτ_C, hC_eq⟩ := isGeneratorSumOn_iff.mp hsum _ (hABτ_D τ ⟨hτ.1.le, le_rfl⟩)
    rw [S_A.generator_domain] at hτ_A
    rw [S_B.generator_domain] at hτ_B
    rw [S_C.generator_domain] at hτ_C
    obtain ⟨hBτ_domA, hBτ_domB, _, _, _, _⟩ := isCommutatorOn_iff.mp hQ _ hBτ_D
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
    have hQτ_cont : ContinuousAlongOn Q_AB (fun ξ ↦ S_A.realOperator ξ (S_B.realOperator τ u₀))
        (Icc 0 τ) :=
      hQ_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun ξ hξ ↦ ⟨hτ_mem, hξ⟩
    have hcomm := semigroup_commutator_eq_integral S_A S_B hQ hτ.1.le hABτ_D
      ⟨g τ, hg_cont τ hτ_mem, hg_eq τ hτ_mem⟩ hQτ_cont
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
    {Q_AB : X →ₗ.[ℝ] X} {D : Submodule ℝ X}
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
            by rw [S_A.generator_domain]; exact hBξ⟩ = g₂ τ ξ)
    (hQ_cont₁ : ContinuousAlongOn Q_AB
      (fun p : ℝ × ℝ ↦ S_A.realOperator (p.2 / 2)
        (S_B.realOperator p.1 (S_A.realOperator (p.1 / 2) u₀)))
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 t ∧ p.2 ∈ Set.Icc 0 p.1})
    (hQ_cont₂ : ContinuousAlongOn Q_AB
      (fun p : ℝ × ℝ ↦ S_B.realOperator (p.1 - p.2) (S_A.realOperator (p.1 / 2) u₀))
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 t ∧ p.2 ∈ Set.Icc 0 p.1}) :
    strangError S_A S_B S_C t u₀ =
      (∫ τ in (0 : ℝ)..t, S_C.realOperator (t - τ)
        ((1 / 2 : ℝ) • ∫ ξ in (0 : ℝ)..τ, S_A.realOperator ((τ - ξ) / 2)
          (pmapApply Q_AB (S_A.realOperator (ξ / 2)
            (S_B.realOperator τ (S_A.realOperator (τ / 2) u₀)))))) -
      (1 / 2 : ℝ) • ∫ τ in (0 : ℝ)..t, S_C.realOperator (t - τ)
        (S_A.realOperator (τ / 2) (∫ ξ in (0 : ℝ)..τ, S_B.realOperator ξ
          (pmapApply Q_AB (S_B.realOperator (τ - ξ) (S_A.realOperator (τ / 2) u₀))))) := by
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
      (pmapApply Q_AB (S_A.realOperator (ξ / 2) (v τ))))
  let φ₂ : ℝ → X := fun τ ↦ S_C.realOperator (t - τ)
    (S_A.realOperator (τ / 2) (∫ ξ in (0 : ℝ)..τ, S_B.realOperator ξ
      (pmapApply Q_AB (S_B.realOperator (τ - ξ) (w τ)))))
  have hw_cont : Continuous w :=
    (S_A.continuous_realOperator_apply u₀).comp (continuous_id.div_const 2)
  have hv_cont : Continuous v := continuous_realOperator_comp S_B continuous_id hw_cont
  have hy_cont : Continuous y :=
    continuous_realOperator_comp S_A (continuous_id.div_const 2) hv_cont
  have hΨ_cont : ContinuousOn Ψ (Icc 0 t) :=
    (continuous_realOperator_comp S_C (continuous_const.sub continuous_id) hy_cont).continuousOn
  have hφ₁_int : IntervalIntegrable φ₁ volume 0 t := by
    have hF₁ : ContinuousOn (Function.uncurry fun τ ξ ↦ S_A.realOperator ((τ - ξ) / 2)
        (pmapApply Q_AB (S_A.realOperator (ξ / 2) (v τ))))
        {p : ℝ × ℝ | p.1 ∈ Icc 0 t ∧ p.2 ∈ Icc 0 p.1} :=
      S_A.continuousOn_realOperator_apply
        ((continuous_fst.sub continuous_snd).div_const 2).continuousOn
        hQ_cont₁.continuousOn_pmapApply
    have hi₁ := continuousOn_parametric_intervalIntegral ht hF₁
    exact ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le ht]
      exact S_C.continuousOn_realOperator_apply
        ((continuous_const (y := t)).sub continuous_id).continuousOn
        (hi₁.const_smul (1 / 2 : ℝ)))
  have hφ₂_int : IntervalIntegrable φ₂ volume 0 t := by
    have hF₂ : ContinuousOn (Function.uncurry fun τ ξ ↦ S_B.realOperator ξ
        (pmapApply Q_AB (S_B.realOperator (τ - ξ) (w τ))))
        {p : ℝ × ℝ | p.1 ∈ Icc 0 t ∧ p.2 ∈ Icc 0 p.1} :=
      S_B.continuousOn_realOperator_apply continuous_snd.continuousOn
        hQ_cont₂.continuousOn_pmapApply
    have hi₂ := continuousOn_parametric_intervalIntegral ht hF₂
    have hA_hi₂ : ContinuousOn (fun τ ↦ S_A.realOperator (τ / 2)
        (∫ ξ in (0 : ℝ)..τ, S_B.realOperator ξ
          (pmapApply Q_AB (S_B.realOperator (τ - ξ) (w τ))))) (Icc 0 t) :=
      S_A.continuousOn_realOperator_apply (continuous_id.div_const 2).continuousOn hi₂
    exact ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le ht]
      exact S_C.continuousOn_realOperator_apply
        ((continuous_const (y := t)).sub continuous_id).continuousOn hA_hi₂)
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
    have hQ₁_τ : ContinuousAlongOn Q_AB (fun s ↦ S_A.realOperator s (v τ)) (Icc 0 (τ / 2)) :=
      (hQ_cont₁.comp (t := Icc 0 (τ / 2))
        (Continuous.continuousOn ((continuous_const (y := τ)).prodMk
          ((continuous_const (y := (2 : ℝ))).mul continuous_id)))
        (fun s hs ↦ by dsimp at *; exact ⟨hτ_mem, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩)).congr
        (fun s _ ↦ by dsimp [v, w]; rw [mul_div_cancel_left₀ s two_ne_zero])
    have hcomm1 : S_A.realOperator (τ / 2)
        (S_B.generator ⟨v τ, by rw [S_B.generator_domain]; exact hvτ_B⟩) -
        S_B.generator ⟨y τ, by rw [S_B.generator_domain]; exact hyτ_B⟩ =
        (1 / 2 : ℝ) • ∫ ξ in (0 : ℝ)..τ, S_A.realOperator ((τ - ξ) / 2)
          (pmapApply Q_AB (S_A.realOperator (ξ / 2) (v τ))) := by
      have h1 := semigroup_commutator_eq_integral S_A S_B hQ (τ := τ / 2)
        (div_nonneg hτ.1.le zero_le_two)
        (fun s hs ↦ by
          have h2s : 2 * s ∈ Icc 0 τ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
          simpa [mul_div_cancel_left₀ s two_ne_zero] using hy_traj (2 * s) h2s)
        ⟨g₁ τ, hg₁_cont τ hτ_mem, hg₁_eq τ hτ_mem⟩ hQ₁_τ
        (hvB := by rw [S_B.generator_domain]; exact hvτ_B)
        (hAvB := by rw [S_B.generator_domain]; exact hyτ_B)
      rw [h1]
      have hscale := intervalIntegral.integral_comp_div
        (fun s ↦ S_A.realOperator (τ / 2 - s) (pmapApply Q_AB (S_A.realOperator s (v τ))))
        (two_ne_zero (α := ℝ)) (a := 0) (b := τ)
      rw [zero_div] at hscale
      have heq_fn : (fun ξ ↦ S_A.realOperator (τ / 2 - ξ / 2)
          (pmapApply Q_AB (S_A.realOperator (ξ / 2) (v τ)))) =
          (fun ξ ↦ S_A.realOperator ((τ - ξ) / 2)
          (pmapApply Q_AB (S_A.realOperator (ξ / 2) (v τ)))) := by
        ext ξ; ring_nf
      rw [heq_fn] at hscale
      dsimp only [v, w] at hscale
      rw [hscale, smul_smul]
      norm_num
    have hQ₂_τ : ContinuousAlongOn Q_AB (fun s ↦ S_B.realOperator s (w τ)) (Icc 0 τ) :=
      (hQ_cont₂.comp (t := Icc 0 τ)
        (Continuous.continuousOn (continuous_const.prodMk (continuous_const.sub continuous_id)))
        (fun s hs ↦ by dsimp at *; exact ⟨hτ_mem, ⟨sub_nonneg.mpr hs.2, sub_le_self τ hs.1⟩⟩)).congr
        (fun s _ ↦ by dsimp [w]; rw [sub_sub_cancel])
    have hcomm2 : S_A.generator ⟨v τ, by rw [S_A.generator_domain]; exact hvτ_A⟩ -
        S_B.realOperator τ (S_A.generator ⟨w τ, by rw [S_A.generator_domain]; exact hwτ_A⟩) =
        ∫ ξ in (0 : ℝ)..τ, S_B.realOperator ξ
          (pmapApply Q_AB (S_B.realOperator (τ - ξ) (w τ))) :=
      commutator_semigroup_eq_integral S_A S_B hQ hτ.1.le hv_traj
        ⟨g₂ τ, hg₂_cont τ hτ_mem, hg₂_eq τ hτ_mem⟩ hQ₂_τ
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
`f : ℝ → X` continuous on `[0, τ]` and `0 ≤ τ`. -/
theorem intervalIntegral_triangle_swap {f : ℝ → X} {τ : ℝ} (hτ : 0 ≤ τ)
    (hf : ContinuousOn f (Icc 0 τ)) :
    (∫ ξ in (0 : ℝ)..τ, ∫ η in (0 : ℝ)..ξ, f η) = ∫ η in (0 : ℝ)..τ, (τ - η) • f η := by
  have hswap := intervalIntegral_triangle_weight_swap (fun _ ↦ (1 : ℝ)) continuous_const hτ hf
  simp only [one_smul, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hswap
  exact hswap

/-- Weighted Fubini triangle-swap identity
`∫_0^t τ ∫_0^τ g(ξ) dξ dτ = (1 / 2) ∫_0^t (t ^ 2 - ξ ^ 2) g(ξ) dξ` for `g : ℝ → X` continuous
on `[0, t]` and `0 ≤ t`. -/
theorem intervalIntegral_tau_triangle_swap {g : ℝ → X} {t : ℝ} (ht : 0 ≤ t)
    (hg : ContinuousOn g (Icc 0 t)) :
    (∫ τ in (0 : ℝ)..t, τ • ∫ ξ in (0 : ℝ)..τ, g ξ) =
      (1 / 2 : ℝ) • ∫ ξ in (0 : ℝ)..t, (t ^ 2 - ξ ^ 2) • g ξ := by
  have hswap := intervalIntegral_triangle_weight_swap (fun τ ↦ τ) continuous_id ht hg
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
