module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Beck, W. W. L. Chen, Y. Yang,
   "Irreversible and dissipative systems", arXiv:2404.00078, https://arxiv.org/abs/2404.00078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
public import Papers.arxiv_2404_00078.OrigamiErgodicity

import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Orbit Density, Uniform Hitting Time, and Equidistribution on Origamis

This module establishes everywhere orbit density, time-quantitative Gutkin–Veech uniform hitting
thresholds, and everywhere Cesàro equidistribution for irrational slope-`α` geodesic edge maps on a
finite connected origami `O : Dynamics.Origami Sq`:

- **Everywhere orbit density**: `origamiEdgeMapCircle_dense_orbit`,
  `origamiEdgeMapCircleLeft_dense_orbit`, `origamiEdgeInvCircle_dense_orbit`, and
  `origamiEdgeInvCircleLeft_dense_orbit` prove everywhere orbit density for right- and
  left-continuous forward and inverse edge maps, yielding interval hitting
  (`origamiEdgeMap_exists_iterate_mem`, `origamiEdgeInv_exists_iterate_mem`).
- **Time-quantitative Gutkin–Veech (`N₀`)**: `origamiEdgeMap_uniform_hitting_time` and
  `origamiEdgeInv_uniform_hitting_time` establish uniform hitting thresholds across `Sq × [0, 1)`.
- **Everywhere Cesàro equidistribution**: `tendsto_empiricalMeasure_origamiEdgeMapCircle`,
  `tendsto_birkhoffAverage_origamiEdgeMapCircle`,
  `tendsto_cesaro_null_frontier_origamiEdgeMapCircle`, `tendsto_cesaro_interval_origamiEdgeMap`,
  and `tendsto_cesaro_Ioo_origamiEdgeMap`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_00078

open Set MeasureTheory Filter
open scoped ENNReal Topology BoundedContinuousFunction

private lemma coe_fract (x : ℝ) : (↑(Int.fract x) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) :=
  by
  rw [Int.fract, sub_eq_add_neg, AddCircle.coe_add, ← Int.cast_neg, ← zsmul_one (-⌊x⌋),
    AddCircle.coe_zsmul, AddCircle.coe_period 1, smul_zero, add_zero]

private lemma measurableSet_finset_eq {Sq : Type*} [Fintype Sq] {P : Sq → ℝ → Prop}
    [∀ c y, Decidable (P c y)] (hPm : ∀ c : Sq, MeasurableSet { y | P c y }) (S : Finset Sq) :
    MeasurableSet { y | Finset.univ.filter (fun c ↦ P c y) = S } := by
  rw [show { y | Finset.univ.filter (fun c ↦ P c y) = S } =
      (⋂ c ∈ S, { y | P c y }) ∩ (⋂ (c : Sq) (_ : c ∉ S), { y | ¬ P c y }) from by
    ext y; simp only [Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨fun c hc ↦ (h c).mpr hc, fun c hc hp ↦ hc ((h c).mp hp)⟩,
      fun ⟨h1, h2⟩ c ↦ ⟨fun hp ↦ by_contra fun hc ↦ h2 c hc hp, h1 c⟩⟩]
  exact (MeasurableSet.biInter (Finset.countable_toSet _) fun c _ ↦ hPm c).inter
    (MeasurableSet.iInter fun c ↦ MeasurableSet.iInter fun _ ↦ (hPm c).compl)

section EverywhereOrbitDensity

variable {Sq : Type*}

private lemma skewCircle_dense_orbit [Finite Sq] [TopologicalSpace Sq]
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβ : Irrational β)
    (g₀ g₁ : Equiv.Perm Sq) (htrans : MulAction.IsPretransitive (Subgroup.closure {g₀, g₁}) Sq)
    {T : Sq × AddCircle (1 : ℝ) → Sq × AddCircle (1 : ℝ)}
    (h_snd : ∀ p, (T p).2 = (↑β : AddCircle (1 : ℝ)) + p.2)
    (h_ae : ∀ᵐ (y : ℝ) ∂(volume.restrict (Ico (0 : ℝ) 1)), ∀ c : Sq,
      ContinuousAt T (c, (↑y : AddCircle (1 : ℝ))) ∧ T (c, (↑y : AddCircle (1 : ℝ))) =
        (twoIntervalPerm 1 β g₀ g₁ y c, (↑(twoIntervalStep 1 β y) : AddCircle (1 : ℝ))))
    (p₀ : Sq × AddCircle (1 : ℝ)) :
    Dense (Set.range fun n : ℕ ↦ T^[n] p₀) := by
  classical
  let : Fintype Sq := Fintype.ofFinite Sq
  let : MeasurableSpace Sq := borel Sq; have : BorelSpace Sq := ⟨rfl⟩
  let K := closure (Set.range fun n : ℕ ↦ T^[n] p₀)
  have hsnd_eq n : (T^[n] p₀).2 = ((↑β : AddCircle (1 : ℝ)) + ·)^[n] p₀.2 :=
    Nat.rec rfl (fun _ ih ↦ by simp only [Function.iterate_succ_apply', h_snd, ih]) n
  have hsnd_K : Prod.snd '' K = univ := eq_univ_of_univ_subset ((((Dynamics.isMinimalSubset_univ_iff
    (continuous_const_add _)).mp (AddCircle.isStrictlyErgodic_add_left_iff.mpr
      (addOrderOf_coe_unitCircle_eq_zero hβ)).isMinimalSubset_univ).2 p₀.2).closure_eq ▸
    closure_minimal (by rintro _ ⟨n, rfl⟩; exact ⟨T^[n] p₀, subset_closure ⟨n, rfl⟩, hsnd_eq n⟩)
      (isClosed_closure.isCompact.image continuous_snd).isClosed)
  let E (y : ℝ) : Finset Sq := Finset.univ.filter fun c ↦ (c, (↑y : AddCircle (1 : ℝ))) ∈ K
  have hK_meas (c : Sq) : MeasurableSet { y : ℝ | (c, (↑y : AddCircle (1 : ℝ))) ∈ K } :=
    (isClosed_closure.preimage (continuous_const.prodMk (AddCircle.continuous_mk' 1))).measurableSet
  have hE_ge1 y : 1 ≤ (E y).card := by
    obtain ⟨⟨c, _⟩, hcz, hzeq⟩ := hsnd_K ▸ mem_univ (↑y : AddCircle (1 : ℝ))
    exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzeq ▸ hcz⟩⟩
  have hE_sub : ∀ᵐ y ∂(volume.restrict (Ico 0 1)),
      (E y).image (twoIntervalPerm 1 β g₀ g₁ y) ⊆ E (twoIntervalStep 1 β y) := by
    filter_upwards [h_ae] with y hy c' hc'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
    have hT : T (c, (↑y : AddCircle (1 : ℝ))) ∈ K := mem_closure_iff.mpr fun U hUo hTU ↦ by
      obtain ⟨V, hVU, hVo, hqV⟩ := mem_nhds_iff.mp ((hy c).1.preimage_mem_nhds (hUo.mem_nhds hTU))
      obtain ⟨_, hpV, ⟨n, rfl⟩⟩ := mem_closure_iff.mp (Finset.mem_filter.mp hc).2 V hVo hqV
      exact ⟨T^[n + 1] p₀, by simpa [Function.iterate_succ_apply'] using hVU hpV, ⟨n + 1, rfl⟩⟩
    rw [(hy c).2] at hT; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩
  have hcard_eq : ∀ᵐ y ∂(volume.restrict (Ico (0 : ℝ) 1)),
      (E (twoIntervalStep 1 β y)).card = (E y).card := by
    let μ := volume.restrict (Ico (0 : ℝ) 1); let φ (y : ℝ) : ℝ := (E y).card
    have hφ_m : Measurable φ := by
      rw [show φ = fun y ↦ ∑ c : Sq, ({ y : ℝ | (c, (↑y : AddCircle (1 : ℝ))) ∈ K }).indicator
          (fun _ ↦ (1 : ℝ)) y from funext fun y ↦ by simp [φ, E, Set.indicator_apply]]
      exact Finset.measurable_sum _ fun c _ ↦ measurable_const.indicator (hK_meas c)
    have hφ_int : Integrable φ μ := Integrable.of_bound hφ_m.aestronglyMeasurable
      (Fintype.card Sq) (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact Nat.cast_le.mpr (Finset.card_le_univ _))
    have hmp := measurePreserving_twoIntervalStep hβ0 hβ1
    have hφ_comp : Integrable (fun y ↦ φ (twoIntervalStep 1 β y)) μ :=
      hmp.integrable_comp_of_integrable hφ_int
    have hint : ∫ y, (φ (twoIntervalStep 1 β y) - φ y) ∂μ = 0 := by
      rw [integral_sub hφ_comp hφ_int,
        ← integral_map hmp.measurable.aemeasurable hφ_m.aestronglyMeasurable, hmp.map_eq, sub_self]
    refine ((integral_eq_zero_iff_of_nonneg_ae (hE_sub.mono fun y hy ↦ sub_nonneg.mpr
      (Nat.cast_le.mpr (by
        simpa [Finset.card_image_of_injective _ (twoIntervalPerm 1 β g₀ g₁ y).injective] using
          Finset.card_le_card hy)))
      (hφ_comp.sub hφ_int)).mp hint).mono fun _ hy ↦ Nat.cast_injective (sub_eq_zero.mp hy)
  have hE_eq : ∀ᵐ y ∂(volume.restrict (Ico 0 1)),
      E (twoIntervalStep 1 β y) = (E y).image (twoIntervalPerm 1 β g₀ g₁ y) :=
    (hE_sub.and hcard_eq).mono fun y ⟨hy_sub, hy_card⟩ ↦ (Finset.eq_of_subset_of_card_le hy_sub
      (by rw [hy_card, Finset.card_image_of_injective _
        (twoIntervalPerm 1 β g₀ g₁ y).injective])).symm
  have hE_full : ∀ᵐ y ∂(volume.restrict (Ico 0 1)), E y = Finset.univ :=
    (twoIntervalSkew_ae_empty_or_univ hβ0 hβ1 hβ g₀ g₁ htrans (measurableSet_finset_eq hK_meas)
      hE_eq).resolve_left fun hem ↦ by
      have : NeBot (ae (volume.restrict (Ico (0 : ℝ) 1))) := ae_neBot.mpr fun h0 ↦ by
        have h_univ := congr_arg (fun m : Measure ℝ ↦ m univ) h0
        simp [Real.volume_Ico] at h_univ
      exact (hem.and (Eventually.of_forall fun y ↦
        (Finset.card_pos.mp (hE_ge1 y)).ne_empty)).exists.elim fun _ ⟨h1, h2⟩ ↦ h2 h1
  refine dense_iff_closure_eq.mpr (eq_univ_of_forall fun ⟨c, z⟩ ↦
      mem_closure_iff.mpr fun U hUo hczU ↦ ?_)
  obtain ⟨_, V₂, _, hV₂o, hcV₁, hzV₂, hsubU⟩ := isOpen_prod_iff.mp hUo c z hczU
  let S₂ : Set ℝ := (fun y : ℝ ↦ (y : AddCircle (1 : ℝ))) ⁻¹' V₂
  have hS₂m : MeasurableSet S₂ := (hV₂o.preimage (AddCircle.continuous_mk' 1)).measurableSet
  have hS₂_pos : 0 < (volume.restrict (Ico (0 : ℝ) 1)) S₂ := by
    rw [← measurePreserving_equivIco_coe.measure_preimage hS₂m.nullMeasurableSet,
      show (fun z : AddCircle (1 : ℝ) ↦ (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)) ⁻¹' S₂ = V₂
        from by ext; simp [S₂]]
    exact hV₂o.measure_pos AddCircle.haarAddCircle ⟨z, hzV₂⟩
  obtain ⟨y, hyE, hyV₂⟩ : ∃ y, E y = Finset.univ ∧ y ∈ S₂ := by
    by_contra! hno
    exact hS₂_pos.ne' (measure_mono_null
      (show S₂ ⊆ { y | E y ≠ Finset.univ } from fun y hyS₂ hyE ↦ hno y hyE hyS₂)
      (ae_iff.mp hE_full))
  obtain ⟨_, hqU, ⟨n, rfl⟩⟩ := mem_closure_iff.mp
    ((Finset.mem_filter.mp (hyE ▸ Finset.mem_univ c : c ∈ E y)).2) U hUo (hsubU ⟨hcV₁, hyV₂⟩)
  exact ⟨T^[n] p₀, hqU, ⟨n, rfl⟩⟩

private lemma coe_eq_coe_of_mem_Ico {y₁ y₂ : ℝ} (h₁ : y₁ ∈ Ico 0 1) (h₂ : y₂ ∈ Ico 0 1)
    (h : (↑y₁ : AddCircle (1 : ℝ)) = ↑y₂) : y₁ = y₂ :=
  (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) (by simpa using h₁) (by simpa using h₂)).mp h

private lemma coe_eq_coe_of_mem_Ioc {y₁ y₂ : ℝ} (h₁ : y₁ ∈ Ioc 0 1) (h₂ : y₂ ∈ Ioc 0 1)
    (h : (↑y₁ : AddCircle (1 : ℝ)) = ↑y₂) : y₁ = y₂ :=
  (AddCircle.coe_eq_coe_iff_of_mem_Ioc (a := 0) (by simpa using h₁) (by simpa using h₂)).mp h

private lemma coe_one_sub_fract (α : ℝ) :
    (↑(1 - Int.fract α) : AddCircle (1 : ℝ)) = -(↑α : AddCircle (1 : ℝ)) := by
  rw [show (1 - Int.fract α : ℝ) = -α + ((1 + ⌊α⌋ : ℤ) : ℝ) by rw [Int.fract]; push_cast; ring,
    AddCircle.coe_add, ← zsmul_one (1 + ⌊α⌋), AddCircle.coe_zsmul, AddCircle.coe_period 1,
    smul_zero, add_zero, AddCircle.coe_neg]

private lemma add_irrational_ne_int {α y : ℝ} (hα : Irrational α) (hy : y ∈ Ioo 0 1)
    (hyb : y ≠ 1 - Int.fract α) (k : ℤ) : y + α ≠ k := fun hk ↦ hyb <|
  coe_eq_coe_of_mem_Ico (Ioo_subset_Ico_self hy)
    ⟨sub_nonneg.mpr (Int.fract_lt_one α).le, sub_lt_self _ (fract_pos_of_irrational hα)⟩
    ((eq_neg_of_add_eq_zero_left (by rw [← AddCircle.coe_add, hk, ← zsmul_one k,
      AddCircle.coe_zsmul, AddCircle.coe_period 1, smul_zero])).trans (coe_one_sub_fract α).symm)

private lemma sub_irrational_ne_int {y α : ℝ} (hy : y ∈ Ioo 0 1)
    (hyb : y ≠ Int.fract α) (k : ℤ) : y - α ≠ k := fun hk ↦ hyb <|
  coe_eq_coe_of_mem_Ico (Ioo_subset_Ico_self hy) ⟨Int.fract_nonneg α, Int.fract_lt_one α⟩
    ((sub_eq_zero.mp (by rw [← AddCircle.coe_sub, hk, ← zsmul_one k,
      AddCircle.coe_zsmul, AddCircle.coe_period 1, smul_zero])).trans (coe_fract α).symm)

private lemma eventuallyEq_floor_ceil_of_not_int {x : ℝ} (hx : ∀ k : ℤ, x ≠ k) :
    (∀ᶠ y in 𝓝 x, ⌊y⌋ = ⌊x⌋) ∧ (∀ᶠ y in 𝓝 x, ⌈y⌉ - 1 = ⌊x⌋) :=
  have hmem : Ioo (⌊x⌋ : ℝ) (⌊x⌋ + 1 : ℝ) ∈ 𝓝 x :=
    isOpen_Ioo.mem_nhds ⟨lt_of_le_of_ne (Int.floor_le x) (hx _).symm, Int.lt_floor_add_one x⟩
  ⟨mem_of_superset hmem fun y hy ↦ Int.floor_eq_on_Ico ⌊x⌋ y ⟨hy.1.le, hy.2⟩,
   mem_of_superset hmem fun y hy ↦ by
     have hc : ⌈y⌉ = ⌊x⌋ + 1 :=
       Int.ceil_eq_iff.mpr ⟨by push_cast; linarith [hy.1], by push_cast; linarith [hy.2]⟩
     change ⌈y⌉ - 1 = ⌊x⌋; omega⟩

private lemma continuousAt_circle_skew [TopologicalSpace Sq] [DiscreteTopology Sq]
    {e : AddCircle (1 : ℝ) → ℝ} {φ : ℝ → Sq} {s : ℝ} {δ : AddCircle (1 : ℝ)}
    {T : Sq × AddCircle (1 : ℝ) → Sq × AddCircle (1 : ℝ)} {c : Sq} {y : ℝ}
    (hT : ∀ z', T (c, z') = (φ (e z' + s), z' + δ)) (he_cont : ContinuousAt e (↑y))
    (he_eq : e (↑y) = y) (hφ_ev : ∀ᶠ x in 𝓝 (y + s), φ x = φ (y + s)) :
    ContinuousAt T (c, (↑y : AddCircle (1 : ℝ))) := by
  rw [← he_eq] at hφ_ev
  obtain ⟨V, hV, hVo, hyV⟩ := eventually_nhds_iff.mp
    (((he_cont.add_const s).tendsto.eventually hφ_ev).mono fun z' hz' ↦
      show T (c, z') = (φ (e (↑y) + s), z' + δ) from by rw [hT, hz'])
  exact ((continuousAt_const (y := φ (e (↑y) + s))).prodMk
    (continuousAt_snd.add (continuousAt_const (y := δ)))).congr (eventually_nhds_iff.mpr
      ⟨{c} ×ˢ V, fun ⟨c', z'⟩ ⟨hc', hz'⟩ ↦ by
        obtain rfl := mem_singleton_iff.mp hc'; exact (hV z' hz').symm,
      (isOpen_discrete {c}).prod hVo, rfl, hyV⟩)

private lemma continuousAt_circle_Ico [TopologicalSpace Sq] [DiscreteTopology Sq]
    {stepSq : ℤ → Sq → Sq} {s : ℝ} {δ : AddCircle (1 : ℝ)}
    {T : Sq × AddCircle (1 : ℝ) → Sq × AddCircle (1 : ℝ)} {c : Sq} {y : ℝ}
    (hy : y ∈ Ioo 0 1) (hne : ∀ k : ℤ, y + s ≠ k)
    (hT : ∀ z', T (c, z') = (stepSq ⌊(AddCircle.equivIco (1 : ℝ) 0 z' : ℝ) + s⌋ c, z' + δ)) :
    ContinuousAt T (c, (↑y : AddCircle (1 : ℝ))) :=
  continuousAt_circle_skew hT (continuousAt_subtype_val.comp (AddCircle.continuousAt_equivIco 1 0
    fun h0 ↦ hy.1.ne' ((AddCircle.coe_eq_zero_iff_of_mem_Ico (Ioo_subset_Ico_self hy)).mp h0)))
    (AddCircle.equivIco_coe_of_mem (by simpa using Ioo_subset_Ico_self hy))
    ((eventuallyEq_floor_ceil_of_not_int hne).1.mono fun _ hx ↦ congrArg (stepSq · c) hx)

private lemma continuousAt_circle_Ioc [TopologicalSpace Sq] [DiscreteTopology Sq]
    {stepSq : ℤ → Sq → Sq} {s : ℝ} {δ : AddCircle (1 : ℝ)}
    {T : Sq × AddCircle (1 : ℝ) → Sq × AddCircle (1 : ℝ)} {c : Sq} {y : ℝ}
    (hy : y ∈ Ioo 0 1) (hne : ∀ k : ℤ, y + s ≠ k)
    (hT : ∀ z',
      T (c, z') = (stepSq (⌈(AddCircle.equivIoc (1 : ℝ) 0 z' : ℝ) + s⌉ - 1) c, z' + δ)) :
    ContinuousAt T (c, (↑y : AddCircle (1 : ℝ))) :=
  have hev := (eventuallyEq_floor_ceil_of_not_int hne).2
  continuousAt_circle_skew hT (continuousAt_subtype_val.comp (AddCircle.continuousAt_equivIoc 1 0
    fun h0 ↦ hy.1.ne' ((AddCircle.coe_eq_zero_iff_of_mem_Ico (Ioo_subset_Ico_self hy)).mp h0)))
    (AddCircle.equivIoc_coe_of_mem (by simpa using Ioo_subset_Ioc_self hy))
    (hev.mono fun _ hx ↦ congrArg (stepSq · c) (hx.trans hev.self_of_nhds.symm))

private lemma volume_Ico_good_ae (b : ℝ) :
    ∀ᵐ y ∂(volume.restrict (Ico (0 : ℝ) 1)), y ∈ Ioo (0 : ℝ) 1 ∧ y ≠ b := by
  rw [ae_restrict_iff' measurableSet_Ico, ae_iff]
  refine measure_mono_null (fun y hy ↦ ?_)
    (measure_union_null (@Real.volume_singleton 0) (@Real.volume_singleton b))
  by_contra hnot; simp only [mem_union, mem_singleton_iff, not_or] at hnot
  exact hy fun hyI ↦ ⟨⟨lt_of_le_of_ne hyI.1 (Ne.symm hnot.1), hyI.2⟩, hnot.2⟩

/-- **Everywhere orbit density** for `origamiEdgeMapCircle O α` on `Sq × AddCircle 1`. -/
theorem origamiEdgeMapCircle_dense_orbit [Finite Sq] [TopologicalSpace Sq] [DiscreteTopology Sq]
    (O : Dynamics.Origami Sq) (hconn : O.IsConnected) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) (p₀ : Sq × AddCircle (1 : ℝ)) :
    Dense (Set.range fun n : ℕ ↦ (origamiEdgeMapCircle O α)^[n] p₀) := by
  refine skewCircle_dense_orbit (fract_pos_of_irrational hα) (Int.fract_lt_one α)
    (hα.sub_intCast ⌊α⌋) (O.σa * O.σb ^ ⌊α⌋.toNat) (O.σa * O.σb ^ (⌊α⌋.toNat + 1))
    (isPretransitive_twoInterval_generators O hconn ⌊α⌋.toNat)
    (fun _ ↦ by rw [origamiEdgeMapCircle_def]; dsimp only; rw [coe_fract]) ?_ p₀
  filter_upwards [volume_Ico_good_ae (1 - Int.fract α)] with y ⟨hyIoo, hyb⟩ c
  refine ⟨continuousAt_circle_Ico (stepSq := fun k c ↦ O.σa ((O.σb ^ k.toNat) c)) (s := α)
      (δ := (↑α : AddCircle (1 : ℝ))) hyIoo (add_irrational_ne_int hα hyIoo hyb)
      (fun z' ↦ Prod.ext rfl (add_comm _ z')), ?_⟩
  have hsem := semiconj_toCircle_origamiEdgeMap_of_mem_Ico O α (p := (c, y))
    (Ioo_subset_Ico_self hyIoo)
  simp only [toCircle_def] at hsem
  rw [← hsem, origamiEdgeMap_eq_twoInterval O hα0.le (Ioo_subset_Ico_self hyIoo)]

/-- **Everywhere orbit density** for left-continuous `origamiEdgeMapCircleLeft O α`. -/
theorem origamiEdgeMapCircleLeft_dense_orbit [Finite Sq] [TopologicalSpace Sq] [DiscreteTopology Sq]
    (O : Dynamics.Origami Sq) (hconn : O.IsConnected) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) (p₀ : Sq × AddCircle (1 : ℝ)) :
    Dense (Set.range fun n : ℕ ↦ (origamiEdgeMapCircleLeft O α)^[n] p₀) := by
  refine skewCircle_dense_orbit (fract_pos_of_irrational hα) (Int.fract_lt_one α)
    (hα.sub_intCast ⌊α⌋) (O.σa * O.σb ^ ⌊α⌋.toNat) (O.σa * O.σb ^ (⌊α⌋.toNat + 1))
    (isPretransitive_twoInterval_generators O hconn ⌊α⌋.toNat)
    (fun _ ↦ by rw [origamiEdgeMapCircleLeft_def]; dsimp only; rw [coe_fract]) ?_ p₀
  filter_upwards [volume_Ico_good_ae (1 - Int.fract α)] with y ⟨hyIoo, hyb⟩ c
  refine ⟨continuousAt_circle_Ioc (stepSq := fun k c ↦ O.σa ((O.σb ^ k.toNat) c)) (s := α)
      (δ := (↑α : AddCircle (1 : ℝ))) hyIoo (add_irrational_ne_int hα hyIoo hyb)
      (fun z' ↦ Prod.ext rfl (add_comm _ z')), ?_⟩
  have hyIco := Ioo_subset_Ico_self hyIoo
  have hsem := semiconj_toCircle_origamiEdgeMap_of_mem_Ico O α (p := (c, y)) hyIco
  simp only [toCircle_def, origamiEdgeMapCircle_def] at hsem
  rw [AddCircle.equivIco_coe_of_mem (p := (1 : ℝ)) (a := 0) (by simpa using hyIco),
    origamiEdgeMap_eq_twoInterval O hα0.le hyIco] at hsem
  rw [origamiEdgeMapCircleLeft_def]; dsimp only
  rw [AddCircle.equivIoc_coe_of_mem (p := (1 : ℝ)) (a := 0)
      (by simpa using Ioo_subset_Ioc_self hyIoo),
    (eventuallyEq_floor_ceil_of_not_int (add_irrational_ne_int hα hyIoo hyb)).2.self_of_nhds]
  exact hsem.symm

private lemma origamiEdgeInv_twoInterval_circle (O : Dynamics.Origami Sq) {α : ℝ}
    (hα : Irrational α) (hα0 : 0 ≤ α) {y : ℝ} (hyIoo : y ∈ Ioo 0 1) (c : Sq) :
    ((O.σb ^ (-⌊y - α⌋).toNat)⁻¹ (O.σa⁻¹ c), (y : AddCircle (1 : ℝ)) - ↑α) =
      (twoIntervalPerm 1 (1 - Int.fract α) (O.σa * O.σb ^ (⌊α⌋.toNat + 1))⁻¹
          (O.σa * O.σb ^ ⌊α⌋.toNat)⁻¹ y c,
        (↑(twoIntervalStep 1 (1 - Int.fract α) y) : AddCircle (1 : ℝ))) := by
  have hinv := origamiEdgeInv_eq_twoInterval O hα0 (fract_pos_of_irrational hα)
    (Ioo_subset_Ico_self hyIoo) (c := c)
  rw [origamiEdgeInv_def] at hinv; dsimp only at hinv
  have h2 := congrArg (fun q : Sq × ℝ ↦ (q.2 : AddCircle (1 : ℝ))) hinv
  dsimp only at h2; rw [coe_fract, AddCircle.coe_sub] at h2
  exact Prod.ext (congrArg (Prod.fst : Sq × ℝ → Sq) hinv) h2

/-- **Everywhere orbit density** for inverse `origamiEdgeInvCircle O α`. -/
theorem origamiEdgeInvCircle_dense_orbit [Finite Sq] [TopologicalSpace Sq] [DiscreteTopology Sq]
    (O : Dynamics.Origami Sq) (hconn : O.IsConnected) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) (p₀ : Sq × AddCircle (1 : ℝ)) :
    Dense (Set.range fun n : ℕ ↦ (origamiEdgeInvCircle O α)^[n] p₀) := by
  refine skewCircle_dense_orbit (sub_pos.mpr (Int.fract_lt_one α))
    (sub_lt_self _ (fract_pos_of_irrational hα))
    (by simpa using (hα.sub_intCast ⌊α⌋).intCast_sub 1)
    (O.σa * O.σb ^ (⌊α⌋.toNat + 1))⁻¹ (O.σa * O.σb ^ ⌊α⌋.toNat)⁻¹
    (isPretransitive_inv_generators O hconn ⌊α⌋.toNat)
    (fun ⟨_, _⟩ ↦ by
      rw [origamiEdgeInvCircle_def]; dsimp only; rw [coe_one_sub_fract, sub_eq_add_neg, add_comm])
    ?_ p₀
  filter_upwards [volume_Ico_good_ae (Int.fract α)] with y ⟨hyIoo, hyb⟩ c
  refine ⟨continuousAt_circle_Ico (stepSq := fun k c ↦ (O.σb ^ (-k).toNat)⁻¹ (O.σa⁻¹ c))
      (s := -α) (δ := -(↑α : AddCircle (1 : ℝ))) hyIoo
      (by simpa [sub_eq_add_neg] using sub_irrational_ne_int hyIoo hyb)
      (fun z' ↦ by simp only [origamiEdgeInvCircle_def, sub_eq_add_neg]), ?_⟩
  rw [origamiEdgeInvCircle_def]; dsimp only
  rw [AddCircle.equivIco_coe_of_mem (p := (1 : ℝ)) (a := 0)
    (by simpa using Ioo_subset_Ico_self hyIoo)]
  exact origamiEdgeInv_twoInterval_circle O hα hα0.le hyIoo c

/-- **Everywhere orbit density** for left-continuous inverse `origamiEdgeInvCircleLeft O α`. -/
theorem origamiEdgeInvCircleLeft_dense_orbit [Finite Sq] [TopologicalSpace Sq]
    [DiscreteTopology Sq] (O : Dynamics.Origami Sq) (hconn : O.IsConnected)
    {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) (p₀ : Sq × AddCircle (1 : ℝ)) :
    Dense (Set.range fun n : ℕ ↦ (origamiEdgeInvCircleLeft O α)^[n] p₀) := by
  refine skewCircle_dense_orbit (sub_pos.mpr (Int.fract_lt_one α))
    (sub_lt_self _ (fract_pos_of_irrational hα))
    (by simpa using (hα.sub_intCast ⌊α⌋).intCast_sub 1)
    (O.σa * O.σb ^ (⌊α⌋.toNat + 1))⁻¹ (O.σa * O.σb ^ ⌊α⌋.toNat)⁻¹
    (isPretransitive_inv_generators O hconn ⌊α⌋.toNat)
    (fun ⟨_, _⟩ ↦ by
      rw [origamiEdgeInvCircleLeft_def]; dsimp only
      rw [coe_one_sub_fract, sub_eq_add_neg, add_comm]) ?_ p₀
  filter_upwards [volume_Ico_good_ae (Int.fract α)] with y ⟨hyIoo, hyb⟩ c
  refine ⟨continuousAt_circle_Ioc (stepSq := fun k c ↦ (O.σb ^ (-k).toNat)⁻¹ (O.σa⁻¹ c))
      (s := -α) (δ := -(↑α : AddCircle (1 : ℝ))) hyIoo
      (by simpa [sub_eq_add_neg] using sub_irrational_ne_int hyIoo hyb)
      (fun z' ↦ by simp only [origamiEdgeInvCircleLeft_def, sub_eq_add_neg]), ?_⟩
  rw [origamiEdgeInvCircleLeft_def]; dsimp only
  rw [AddCircle.equivIoc_coe_of_mem (p := (1 : ℝ)) (a := 0)
      (by simpa using Ioo_subset_Ioc_self hyIoo),
    (eventuallyEq_floor_ceil_of_not_int (sub_irrational_ne_int hyIoo hyb)).2.self_of_nhds]
  exact origamiEdgeInv_twoInterval_circle O hα hα0.le hyIoo c

private lemma iterate_snd_mem {X : Type*} {P : ℝ → Prop} {T : X × ℝ → X × ℝ}
    (hsnd : ∀ p, P (T p).2) {p₀ : X × ℝ} (hp₀ : P p₀.2) (n : ℕ) : P (T^[n] p₀).2 :=
  Nat.casesOn n hp₀ fun k ↦ by rw [Function.iterate_succ_apply']; exact hsnd _

private lemma toCircle_iterate_eq_of_mem {Sq : Type*} {P : ℝ → Prop}
    {T : Sq × ℝ → Sq × ℝ} {T_circ : Sq × AddCircle (1 : ℝ) → Sq × AddCircle (1 : ℝ)}
    (hsnd : ∀ p, P (T p).2) (hsemi : ∀ {p : Sq × ℝ}, P p.2 → toCircle (T p) = T_circ (toCircle p))
    {p₀ : Sq × ℝ} (hp₀ : P p₀.2) : ∀ n, toCircle (T^[n] p₀) = T_circ^[n] (toCircle p₀)
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      hsemi (iterate_snd_mem hsnd hp₀ n), toCircle_iterate_eq_of_mem hsnd hsemi hp₀ n]

private lemma circle_dense_hit_Ioo {Sq : Type*} {P : ℝ → Prop}
    {T_circ : Sq × AddCircle (1 : ℝ) → Sq × AddCircle (1 : ℝ)} {T : Sq × ℝ → Sq × ℝ}
    (hdense : ∀ [TopologicalSpace Sq] [DiscreteTopology Sq] (p₀ : Sq × AddCircle (1 : ℝ)),
      Dense (Set.range fun n : ℕ ↦ T_circ^[n] p₀))
    {c₀ c₁ : Sq} {y₀ u v : ℝ} (hy₀ : P y₀) (huv : u < v) (hIoo : Ioo u v ⊆ { y | P y })
    (hsnd : ∀ p, P (T p).2) (hsemi : ∀ {p : Sq × ℝ}, P p.2 → toCircle (T p) = T_circ (toCircle p))
    (hinj : ∀ {y₁ y₂ : ℝ}, P y₁ → P y₂ → (↑y₁ : AddCircle (1 : ℝ)) = ↑y₂ → y₁ = y₂) :
    ∃ n : ℕ, 1 ≤ n ∧ T^[n] (c₀, y₀) ∈ ({c₁} : Set Sq) ×ˢ Ioo u v := by
  let : TopologicalSpace Sq := ⊥; have : DiscreteTopology Sq := ⟨rfl⟩
  let U : Set (Sq × AddCircle (1 : ℝ)) := ({c₁} : Set Sq) ×ˢ ((↑) '' Ioo u v)
  obtain ⟨_, ⟨hmc, y', hy', hy_eq⟩, m, hm⟩ :=
    (hdense (T_circ (toCircle (c₀, y₀)))).inter_open_nonempty U
      ((isOpen_discrete _).prod (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo))
      ⟨(c₁, ↑((u + v) / 2)), rfl, (u + v) / 2, ⟨by linarith, by linarith⟩, rfl⟩
  dsimp only at hm hmc hy_eq
  rw [← hm, ← Function.iterate_succ_apply T_circ m (toCircle (c₀, y₀)),
    ← toCircle_iterate_eq_of_mem hsnd hsemi (p₀ := (c₀, y₀)) hy₀ (m + 1)] at hmc hy_eq
  refine ⟨m + 1, Nat.succ_le_succ (Nat.zero_le m), hmc, ?_⟩
  rwa [hinj (iterate_snd_mem hsnd (p₀ := (c₀, y₀)) hy₀ (m + 1)) (hIoo hy') hy_eq.symm]

/-- **Everywhere interval hitting** for right-continuous `origamiEdgeMap O α`. -/
theorem origamiEdgeMap_exists_iterate_mem [Finite Sq] (O : Dynamics.Origami Sq)
    (hconn : O.IsConnected) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α)
    (c₀ c₁ : Sq) {y₀ u v : ℝ} (hy₀ : y₀ ∈ Ico 0 1) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    ∃ n : ℕ, 1 ≤ n ∧ (origamiEdgeMap O α)^[n] (c₀, y₀) ∈ ({c₁} : Set Sq) ×ˢ Ioo u v :=
  circle_dense_hit_Ioo (fun p₀ ↦ origamiEdgeMapCircle_dense_orbit O hconn hα0 hα p₀) hy₀ huv
    (fun _ h ↦ ⟨hu.trans h.1.le, h.2.trans_le hv⟩) (origamiEdgeMap_snd_mem_Ico O α)
    (fun hp ↦ semiconj_toCircle_origamiEdgeMap_of_mem_Ico O α hp) coe_eq_coe_of_mem_Ico

/-- **Everywhere interval hitting** for left-continuous `origamiEdgeMapLeft O α`. -/
theorem origamiEdgeMapLeft_exists_iterate_mem [Finite Sq] (O : Dynamics.Origami Sq)
    (hconn : O.IsConnected) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α)
    (c₀ c₁ : Sq) {y₀ u v : ℝ} (hy₀ : y₀ ∈ Ioc 0 1) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    ∃ n : ℕ, 1 ≤ n ∧ (origamiEdgeMapLeft O α)^[n] (c₀, y₀) ∈ ({c₁} : Set Sq) ×ˢ Ioo u v :=
  circle_dense_hit_Ioo (fun p₀ ↦ origamiEdgeMapCircleLeft_dense_orbit O hconn hα0 hα p₀) hy₀ huv
    (fun _ h ↦ ⟨hu.trans_lt h.1, h.2.le.trans hv⟩) (fun p ↦ fractIoc_mem_Ioc (p.2 + α))
    (fun hp ↦ semiconj_toCircle_origamiEdgeMapLeft_of_mem_Ioc O α hp) coe_eq_coe_of_mem_Ioc

/-- **Everywhere interval hitting** for right-continuous inverse `origamiEdgeInv O α`. -/
theorem origamiEdgeInv_exists_iterate_mem [Finite Sq] (O : Dynamics.Origami Sq)
    (hconn : O.IsConnected) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α)
    (c₀ c₁ : Sq) {y₀ u v : ℝ} (hy₀ : y₀ ∈ Ico 0 1) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    ∃ n : ℕ, 1 ≤ n ∧ (origamiEdgeInv O α)^[n] (c₀, y₀) ∈ ({c₁} : Set Sq) ×ˢ Ioo u v :=
  circle_dense_hit_Ioo (fun p₀ ↦ origamiEdgeInvCircle_dense_orbit O hconn hα0 hα p₀) hy₀ huv
    (fun _ h ↦ ⟨hu.trans h.1.le, h.2.trans_le hv⟩) (origamiEdgeInv_snd_mem_Ico O α)
    (fun hp ↦ semiconj_toCircle_origamiEdgeInv_of_mem_Ico O α hp) coe_eq_coe_of_mem_Ico

/-- **Everywhere interval hitting** for left-continuous inverse `origamiEdgeInvLeft O α`. -/
theorem origamiEdgeInvLeft_exists_iterate_mem [Finite Sq] (O : Dynamics.Origami Sq)
    (hconn : O.IsConnected) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α)
    (c₀ c₁ : Sq) {y₀ u v : ℝ} (hy₀ : y₀ ∈ Ioc 0 1) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    ∃ n : ℕ, 1 ≤ n ∧ (origamiEdgeInvLeft O α)^[n] (c₀, y₀) ∈ ({c₁} : Set Sq) ×ˢ Ioo u v :=
  circle_dense_hit_Ioo (fun p₀ ↦ origamiEdgeInvCircleLeft_dense_orbit O hconn hα0 hα p₀) hy₀ huv
    (fun _ h ↦ ⟨hu.trans_lt h.1, h.2.le.trans hv⟩) (fun p ↦ fractIoc_mem_Ioc (p.2 - α))
    (fun hp ↦ semiconj_toCircle_origamiEdgeInvLeft_of_mem_Ioc O α hp) coe_eq_coe_of_mem_Ioc

end EverywhereOrbitDensity

section UniformHittingTime

variable {Sq : Type*}

private lemma iterate_right_local {T : Sq × ℝ → Sq × ℝ} (stepSq : ℤ → Sq → Sq) (s : ℝ)
    (hT : ∀ c y, T (c, y) = (stepSq ⌊y + s⌋ c, Int.fract (y + s))) (c₀ : Sq) (y₀ : ℝ) :
    ∀ n, ∃ δ > 0, ∀ y ∈ Ico y₀ (y₀ + δ),
      T^[n] (c₀, y) = ((T^[n] (c₀, y₀)).1, (T^[n] (c₀, y₀)).2 + (y - y₀))
  | 0 => ⟨1, one_pos, fun _ _ ↦ by simp⟩
  | n + 1 => by
    obtain ⟨δ₁, hδ₁, hih⟩ := iterate_right_local stepSq s hT c₀ y₀ n
    let q := T^[n] (c₀, y₀); let δ₂ : ℝ := (⌊q.2 + s⌋ + 1 : ℝ) - (q.2 + s)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ (sub_pos.mpr (Int.lt_floor_add_one _)), fun y ⟨hy0, hy1⟩ ↦ ?_⟩
    have hfl : ⌊q.2 + (y - y₀) + s⌋ = ⌊q.2 + s⌋ := Int.floor_eq_iff.mpr
      ⟨(Int.floor_le _).trans (by linarith), by dsimp only [δ₂] at *; linarith [min_le_right δ₁ δ₂]⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      hih y ⟨hy0, by linarith [min_le_left δ₁ δ₂]⟩, hT, hT, hfl]
    exact Prod.ext rfl (by dsimp only; rw [Int.fract, Int.fract, hfl]; ring)

private lemma iterate_left_local {T T_left : Sq × ℝ → Sq × ℝ} (stepSq : ℤ → Sq → Sq) (s : ℝ)
    (hT : ∀ c y, T (c, y) = (stepSq ⌊y + s⌋ c, Int.fract (y + s)))
    (hTL : ∀ c y, T_left (c, y) = (stepSq (⌈y + s⌉ - 1) c, fractIoc (y + s)))
    (c₀ : Sq) (y₀ : ℝ) : ∀ n, ∃ δ > 0, ∀ y ∈ Ioo (y₀ - δ) y₀,
      T^[n] (c₀, y) = ((T_left^[n] (c₀, y₀)).1, (T_left^[n] (c₀, y₀)).2 - (y₀ - y))
  | 0 => ⟨1, one_pos, fun _ _ ↦ by simp⟩
  | n + 1 => by
    obtain ⟨δ₁, hδ₁, hih⟩ := iterate_left_local stepSq s hT hTL c₀ y₀ n
    let q := T_left^[n] (c₀, y₀); let δ₂ : ℝ := q.2 + s - ((⌈q.2 + s⌉ - 1 : ℤ) : ℝ)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ (sub_pos.mpr (by exact_mod_cast Int.lt_ceil.mp (by omega))),
      fun y ⟨_, hy1⟩ ↦ ?_⟩
    have hfl : ⌊q.2 - (y₀ - y) + s⌋ = ⌈q.2 + s⌉ - 1 := Int.floor_eq_iff.mpr
      ⟨by dsimp only [δ₂] at *; linarith [min_le_right δ₁ δ₂],
       by push_cast; linarith [Int.le_ceil (q.2 + s)]⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      hih y ⟨by linarith [min_le_left δ₁ δ₂], hy1⟩, hT, hTL, hfl]
    exact Prod.ext rfl (by dsimp only [Int.fract]; rw [fractIoc_def, hfl]; push_cast; ring)

private lemma uniform_hitting_of_two_sided_local [Finite Sq]
    {T T_left : Sq × ℝ → Sq × ℝ} {c₁ : Sq} {u v : ℝ}
    (h_hit_R : ∀ c₀ : Sq, ∀ y₀ ∈ Ico (0 : ℝ) 1,
      ∃ n : ℕ, 1 ≤ n ∧ T^[n] (c₀, y₀) ∈ ({c₁} : Set Sq) ×ˢ Ioo u v)
    (h_hit_L : ∀ c₀ : Sq, ∀ y₀ ∈ Ioc (0 : ℝ) 1,
      ∃ n : ℕ, 1 ≤ n ∧ T_left^[n] (c₀, y₀) ∈ ({c₁} : Set Sq) ×ˢ Ioo u v)
    (h_loc_R : ∀ c₀ y₀ n, ∃ δ > 0, ∀ y ∈ Ico y₀ (y₀ + δ),
      T^[n] (c₀, y) = ((T^[n] (c₀, y₀)).1, (T^[n] (c₀, y₀)).2 + (y - y₀)))
    (h_loc_L : ∀ c₀ y₀ n, ∃ δ > 0, ∀ y ∈ Ioo (y₀ - δ) y₀,
      T^[n] (c₀, y) = ((T_left^[n] (c₀, y₀)).1, (T_left^[n] (c₀, y₀)).2 - (y₀ - y))) :
    ∃ N₀ : ℕ, ∀ c₀ : Sq, ∀ y₀ ∈ Ico (0 : ℝ) 1,
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ N₀ ∧ T^[n] (c₀, y₀) ∈ ({c₁} : Set Sq) ×ˢ Ioo u v := by
  classical
  let : TopologicalSpace Sq := ⊥; have : DiscreteTopology Sq := ⟨rfl⟩
  have hnbhd (p : Sq × AddCircle (1 : ℝ)) : ∃ V : Set (AddCircle (1 : ℝ)), IsOpen V ∧ p.2 ∈ V ∧
      ∃ N : ℕ, ∀ y ∈ Ico (0 : ℝ) 1, (↑y : AddCircle (1 : ℝ)) ∈ V →
        ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧ T^[n] (p.1, y) ∈ ({c₁} : Set Sq) ×ˢ Ioo u v := by
    rcases p with ⟨c₀, z₀⟩; let y₀ : ℝ := (AddCircle.equivIco (1 : ℝ) 0 z₀ : ℝ)
    have hy₀I : y₀ ∈ Ico 0 1 := by simpa using (AddCircle.equivIco (1 : ℝ) 0 z₀).2
    have hcoe0 : (↑y₀ : AddCircle (1 : ℝ)) = z₀ := AddCircle.coe_equivIco (y := z₀)
    have hy₀_pos : z₀ ≠ 0 → 0 < y₀ :=
      fun hz ↦ lt_of_le_of_ne hy₀I.1 fun h ↦ hz (hcoe0.symm.trans (by simp [← h]))
    have hy₀_zero : z₀ = 0 → y₀ = 0 :=
      fun hz ↦ coe_eq_coe_of_mem_Ico hy₀I ⟨le_rfl, one_pos⟩ (by rw [hcoe0, hz, AddCircle.coe_zero])
    let yL : ℝ := if z₀ = 0 then 1 else y₀
    have hyLI : yL ∈ Ioc 0 1 :=
      if hz : z₀ = 0 then by simp [yL, hz] else by simp [yL, hz, hy₀_pos hz, hy₀I.2.le]
    obtain ⟨nR, hnR, hcR, hyRm⟩ := h_hit_R c₀ y₀ hy₀I; obtain ⟨δ₁, hδ₁, hlocR⟩ := h_loc_R c₀ y₀ nR
    obtain ⟨nL, hnL, hcL, hyLm⟩ := h_hit_L c₀ yL hyLI; obtain ⟨δ₂, hδ₂, hlocL⟩ := h_loc_L c₀ yL nL
    let δR := min δ₁ (v - (T^[nR] (c₀, y₀)).2); let δL := min δ₂ ((T_left^[nL] (c₀, yL)).2 - u)
    let a : ℝ := if z₀ = 0 then 1 / 2 else min y₀ (1 - y₀)
    have ha : 0 < a := if hz : z₀ = 0 then by simp [a, hz] else by simp [a, hz, hy₀_pos hz, hy₀I.2]
    let δ := min a (min δR δL)
    have hδ : 0 < δ :=
      lt_min ha (lt_min (lt_min hδ₁ (sub_pos.mpr hyRm.2)) (lt_min hδ₂ (sub_pos.mpr hyLm.1)))
    refine ⟨(↑) '' Ioo (y₀ - δ) (y₀ + δ), QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo,
      ⟨y₀, ⟨by linarith, by linarith⟩, hcoe0⟩, max nR nL, fun y hy ⟨w, hw, hweq⟩ ↦ ?_⟩
    have hδa : δ ≤ a := min_le_left _ _
    have hδR : δ ≤ δR := (min_le_right _ _).trans (min_le_left _ _)
    have hδL : δ ≤ δL := (min_le_right _ _).trans (min_le_right _ _)
    have hδ₁' : δ ≤ δ₁ := hδR.trans (min_le_left _ _)
    have hδ₂' : δ ≤ δ₂ := hδL.trans (min_le_left _ _)
    by_cases hwy0 : y₀ ≤ w
    · have ha1 : a ≤ 1 - y₀ := by
        by_cases hz : z₀ = 0
        · simp [a, hz, hy₀_zero hz]; norm_num
        · simp [a, hz]
      have hyw := coe_eq_coe_of_mem_Ico hy
        ⟨hy₀I.1.trans hwy0, by linarith [hw.2, hδa, ha1]⟩ hweq.symm
      refine ⟨nR, hnR, le_max_left _ _, ?_⟩
      rw [hlocR y ⟨hyw ▸ hwy0, by linarith [hyw, hw.2, hδ₁']⟩]
      exact ⟨hcR, hyRm.1.trans_le (by linarith [hyw ▸ hwy0]),
        by linarith [hyw, hw.2, hδR, min_le_right δ₁ (v - (T^[nR] (c₀, y₀)).2)]⟩
    · have hlt : w < y₀ := lt_of_not_ge hwy0
      have hy_int : y ∈ Ioo (yL - δ₂) yL ∧ yL - y < δL := by
        by_cases hz : z₀ = 0
        · have h0 := hy₀_zero hz; simp only [a, hz, yL, ↓reduceIte] at hδa ⊢
          have h1c : (↑(w + 1) : AddCircle (1 : ℝ)) = ↑y := by
            rw [AddCircle.coe_add, AddCircle.coe_period 1, add_zero, hweq]
          have hyw := coe_eq_coe_of_mem_Ico hy ⟨by linarith [hw.1, h0], by linarith⟩ h1c.symm
          exact ⟨⟨by linarith [hyw, h0, hw.1, hδ₂'], hy.2⟩, by linarith [hyw, h0, hw.1, hδL]⟩
        · simp only [a, hz, yL, ↓reduceIte] at hδa ⊢
          have hyw := coe_eq_coe_of_mem_Ico hy
            ⟨by linarith [hw.1, min_le_left y₀ (1 - y₀)], hlt.trans hy₀I.2⟩ hweq.symm
          exact ⟨⟨by linarith [hyw, hw.1, hδ₂'], hyw ▸ hlt⟩, by linarith [hyw, hw.1, hδL]⟩
      refine ⟨nL, hnL, le_max_right _ _, ?_⟩; rw [hlocL y hy_int.1]
      exact ⟨hcL, by linarith [hy_int.2, min_le_right δ₂ ((T_left^[nL] (c₀, yL)).2 - u)],
        (by linarith [hy_int.1.2] : _ < _).trans hyLm.2⟩
  choose V hVo hmem N hgood using hnbhd
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun p ↦ ({p.1} : Set Sq) ×ˢ V p)
    (fun p ↦ (isOpen_discrete _).prod (hVo p)) (fun p _ ↦ mem_iUnion.mpr ⟨p, rfl, hmem _⟩)
  refine ⟨F.sup N, fun c₀ y₀ hy₀ ↦ ?_⟩
  obtain ⟨p, hpF, hc, hz⟩ := mem_iUnion₂.mp (hF (mem_univ (c₀, (↑y₀ : AddCircle (1 : ℝ)))))
  have hcp : c₀ = p.1 := mem_singleton_iff.mp hc
  obtain ⟨n, hn1, hnN, hhit⟩ := hgood p y₀ hy₀ (by simpa [hcp] using hz)
  exact ⟨n, hn1, hnN.trans (Finset.le_sup hpF), hcp ▸ hhit⟩

private lemma Ioo_subset_endpoints {u v : ℝ} (huv : u < v) (hsub : Ioo u v ⊆ Ioo 0 1) :
    0 ≤ u ∧ v ≤ 1 :=
  have hm := hsub ⟨by linarith, (by linarith : (u + v) / 2 < v)⟩
  ⟨not_lt.mp fun hu ↦ (hsub ⟨hu, by linarith [hm.1]⟩).1.false,
   not_lt.mp fun hv ↦ (hsub ⟨by linarith [hm.2], hv⟩).2.false⟩

/-- **Time-quantitative Gutkin–Veech** (uniform hitting time `N₀`) for `origamiEdgeMap O α`. -/
theorem origamiEdgeMap_uniform_hitting_time [Finite Sq] (O : Dynamics.Origami Sq)
    (hconn : O.IsConnected) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α)
    (c₁ : Sq) {u v : ℝ} (huv : u < v) (hsub : Ioo u v ⊆ Ioo 0 1) :
    ∃ N₀ : ℕ, ∀ c₀ : Sq, ∀ y₀ ∈ Ico (0 : ℝ) 1,
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ N₀ ∧ (origamiEdgeMap O α)^[n] (c₀, y₀) ∈ ({c₁} : Set Sq) ×ˢ Ioo u v :=
  have ⟨hu0, hv1⟩ := Ioo_subset_endpoints huv hsub
  uniform_hitting_of_two_sided_local
    (fun c₀ _ hy₀ ↦ origamiEdgeMap_exists_iterate_mem O hconn hα0 hα c₀ c₁ hy₀ hu0 huv hv1)
    (fun c₀ _ hy₀ ↦ origamiEdgeMapLeft_exists_iterate_mem O hconn hα0 hα c₀ c₁ hy₀ hu0 huv hv1)
    (iterate_right_local (fun k c ↦ O.σa ((O.σb ^ k.toNat) c)) α (fun _ _ ↦ rfl))
    (iterate_left_local (fun k c ↦ O.σa ((O.σb ^ k.toNat) c)) α (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))

/-- **Time-quantitative Gutkin–Veech** (uniform hitting time `N₀`) for `origamiEdgeInv O α`. -/
theorem origamiEdgeInv_uniform_hitting_time [Finite Sq] (O : Dynamics.Origami Sq)
    (hconn : O.IsConnected) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α)
    (c₁ : Sq) {u v : ℝ} (huv : u < v) (hsub : Ioo u v ⊆ Ioo 0 1) :
    ∃ N₀ : ℕ, ∀ c₀ : Sq, ∀ y₀ ∈ Ico (0 : ℝ) 1,
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ N₀ ∧ (origamiEdgeInv O α)^[n] (c₀, y₀) ∈ ({c₁} : Set Sq) ×ˢ Ioo u v :=
  have ⟨hu0, hv1⟩ := Ioo_subset_endpoints huv hsub
  uniform_hitting_of_two_sided_local
    (fun c₀ _ hy₀ ↦ origamiEdgeInv_exists_iterate_mem O hconn hα0 hα c₀ c₁ hy₀ hu0 huv hv1)
    (fun c₀ _ hy₀ ↦ origamiEdgeInvLeft_exists_iterate_mem O hconn hα0 hα c₀ c₁ hy₀ hu0 huv hv1)
    (iterate_right_local (fun k c ↦ (O.σb ^ (-k).toNat)⁻¹ (O.σa⁻¹ c)) (-α)
      (fun _ _ ↦ by simp only [origamiEdgeInv_def, sub_eq_add_neg]))
    (iterate_left_local (fun k c ↦ (O.σb ^ (-k).toNat)⁻¹ (O.σa⁻¹ c)) (-α)
      (fun _ _ ↦ by simp only [origamiEdgeInv_def, sub_eq_add_neg])
      (fun _ _ ↦ by simp only [origamiEdgeInvLeft_def, sub_eq_add_neg]))

end UniformHittingTime

section CesaroEquidistribution

variable {Sq : Type*}

private lemma empiricalMeasure_circle_snd_eq_haar [TopologicalSpace Sq] [DiscreteTopology Sq]
    [MeasurableSpace Sq] [BorelSpace Sq] (O : Dynamics.Origami Sq) {α : ℝ} (hα : Irrational α)
    (p₀ : Sq × AddCircle (1 : ℝ)) {U : Ultrafilter ℕ} (hU_top : ↑U ≤ (atTop : Filter ℕ))
    {ν : ProbabilityMeasure (Sq × AddCircle (1 : ℝ))}
    (hU : Tendsto (fun n ↦ (empiricalMeasure (origamiEdgeMapCircle O α) p₀ n).toProbabilityMeasure)
      U (𝓝 ν)) :
    (ν : Measure (Sq × AddCircle (1 : ℝ))).map Prod.snd = AddCircle.haarAddCircle := by
  let T := origamiEdgeMapCircle O α; let R := ((↑α : AddCircle (1 : ℝ)) + ·)
  have hit k : R^[k] p₀.2 = (T^[k] p₀).2 := Nat.rec rfl
    (fun _ ih ↦ by simp only [Function.iterate_succ_apply', T, origamiEdgeMapCircle_def, R, ih]) k
  have hu_lim : Tendsto (fun n ↦ (empiricalMeasure R p₀.2 n).toProbabilityMeasure)
      atTop (𝓝 ⟨AddCircle.haarAddCircle, inferInstance⟩) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun g ↦
      ((tendsto_add_atTop_iff_nat 1).mpr ((AddCircle.tendstoUniformly_birkhoffAverage_add_left
        (addOrderOf_coe_unitCircle_eq_zero hα) g.toContinuousMap).tendsto_at p₀.2)).congr fun n ↦
        by change birkhoffAverage ℝ R g.toContinuousMap (n + 1) p₀.2 =
              ∫ z, g z ∂(empiricalMeasure R p₀.2 n)
           rw [integral_empiricalMeasure_eq_birkhoffaverage]
           exact (birkhoffAverage_apply_congr_ring (R := NNReal) (S := ℝ) _ _ _ _).symm
  have hu_snd : Tendsto (fun n ↦ (empiricalMeasure R p₀.2 n).toProbabilityMeasure)
      U (𝓝 (ν.map Prod.snd)) :=
    ((ProbabilityMeasure.continuous_map continuous_snd).continuousAt.tendsto.comp hU).congr
      fun n ↦ ProbabilityMeasure.toMeasure_injective <| by
        dsimp only [Function.comp_apply]; rw [ProbabilityMeasure.toMeasure_map,
          Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure]
        refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ ?_
        rw [integral_map continuous_snd.measurable.aemeasurable g.continuous.aestronglyMeasurable]
        change (∫ p, g p.2 ∂(empiricalMeasure T p₀ n)) = ∫ z, g z ∂(empiricalMeasure R p₀.2 n)
        simp only [integral_empiricalMeasure_eq_birkhoffaverage, birkhoffAverage, birkhoffSum, hit]
  exact congrArg ProbabilityMeasure.toMeasure
    (tendsto_nhds_unique (hu_lim.mono_left hU_top) hu_snd).symm

private lemma continuous_cutoff_comp [TopologicalSpace Sq]
    {T : Sq × AddCircle (1 : ℝ) → Sq × AddCircle (1 : ℝ)} {f : C(Sq × AddCircle (1 : ℝ), ℝ)}
    {z₁ : AddCircle (1 : ℝ)} {r M : ℝ} (hM : 0 < M) (hfb : ∀ p, |f p| ≤ M)
    (hTc : ∀ c z, z ≠ 0 → z ≠ z₁ → ContinuousAt T (c, z)) :
    Continuous (fun p : Sq × AddCircle (1 : ℝ) ↦
      min 1 (min (dist p.2 0) (dist p.2 z₁) / r) * f (T p)) := by
  let χ : AddCircle (1 : ℝ) → ℝ := fun z ↦ min 1 (min (dist z 0) (dist z z₁) / r)
  have hχ : Continuous χ := continuous_const.min (((continuous_id.dist continuous_const).min
    (continuous_id.dist continuous_const)).div_const r)
  refine continuous_iff_continuousAt.mpr fun ⟨c, z⟩ ↦ ?_
  by_cases hz : z = 0 ∨ z = z₁
  · have hχ0 : χ z = 0 := by rcases hz with rfl | rfl <;> simp [χ]
    rw [ContinuousAt, show χ z * f (T (c, z)) = 0 from by simp [hχ0], Metric.tendsto_nhds]
    refine fun δ hδ ↦ ((Metric.tendsto_nhds.mp (hχ0 ▸ (hχ.continuousAt.comp continuousAt_snd) :
        Tendsto (fun p : Sq × AddCircle (1 : ℝ) ↦ χ p.2) (𝓝 (c, z)) (𝓝 0)))
        (δ / M) (div_pos hδ hM)).mono fun p hp ↦ ?_
    rw [Real.dist_eq, sub_zero] at hp ⊢
    exact ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hfb _) (abs_nonneg _))).trans_lt
      ((mul_lt_mul_of_pos_right hp hM).trans_eq (div_mul_cancel₀ δ hM.ne'))
  · exact (hχ.continuousAt.comp continuousAt_snd).mul
      (f.continuous.continuousAt.comp (hTc c z (not_or.mp hz).1 (not_or.mp hz).2))

private lemma abs_integral_sub_cutoff_le [TopologicalSpace Sq] [MeasurableSpace Sq] [BorelSpace Sq]
    (T : Sq × AddCircle (1 : ℝ) → Sq × AddCircle (1 : ℝ)) (f : C(Sq × AddCircle (1 : ℝ), ℝ))
    (gb : (Sq × AddCircle (1 : ℝ)) →ᵇ ℝ) {z₁ : AddCircle (1 : ℝ)} {r M : ℝ} (hr0 : 0 < r)
    (hfb : ∀ p, |f p| ≤ M) (hfTm : Measurable fun p ↦ f (T p))
    (hgb : ∀ p, gb p = min 1 (min (dist p.2 0) (dist p.2 z₁) / r) * f (T p))
    (μ : Measure (Sq × AddCircle (1 : ℝ))) [IsProbabilityMeasure μ] :
    |∫ p, f (T p) ∂μ - ∫ p, gb p ∂μ| ≤
      M * (μ (Prod.snd ⁻¹' { z | min (dist z 0) (dist z z₁) ≤ r })).toReal := by
  let F : Set (Sq × AddCircle (1 : ℝ)) := Prod.snd ⁻¹' { z | min (dist z 0) (dist z z₁) ≤ r }
  have hFm : MeasurableSet F := ((isClosed_Iic.preimage ((continuous_id.dist continuous_const).min
    (continuous_id.dist continuous_const))).preimage continuous_snd).measurableSet
  have hfi : Integrable (fun p ↦ f (T p)) μ :=
    Integrable.of_bound hfTm.aestronglyMeasurable M (Eventually.of_forall fun p ↦ hfb (T p))
  have hgi := gb.integrable (μ := μ)
  have hbd p : |f (T p) - gb p| ≤ M * F.indicator (fun _ ↦ (1 : ℝ)) p := by
    rw [hgb p]; let χ := min 1 (min (dist p.2 0) (dist p.2 z₁) / r)
    by_cases hp : p ∈ F
    · have h01 : 0 ≤ χ ∧ χ ≤ 1 :=
        ⟨le_min zero_le_one (div_nonneg (le_min dist_nonneg dist_nonneg) hr0.le), min_le_left _ _⟩
      rw [Set.indicator_of_mem hp, mul_one, show f (T p) - χ * f (T p) = (1 - χ) * f (T p) by ring,
        abs_mul, abs_of_nonneg (sub_nonneg.mpr h01.2)]
      exact (mul_le_mul (by linarith [h01.1]) (hfb _) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul M)
    · rw [Set.indicator_of_notMem hp, mul_zero,
        min_eq_left ((one_le_div hr0).mpr (lt_of_not_ge hp).le), one_mul, sub_self, abs_zero]
  rw [← integral_sub hfi hgi]
  exact abs_integral_le_integral_abs.trans ((integral_mono (hfi.sub hgi).abs
    (((integrable_const (1 : ℝ)).indicator hFm).const_mul M) hbd).trans_eq (by
      rw [integral_const_mul, integral_indicator hFm, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real_def]))

private lemma empiricalMeasure_circle_limit_inv [Finite Sq]
    [TopologicalSpace Sq] [DiscreteTopology Sq] [MeasurableSpace Sq] [BorelSpace Sq]
    (O : Dynamics.Origami Sq) {α : ℝ} (hα : Irrational α) (p₀ : Sq × AddCircle (1 : ℝ))
    {U : Ultrafilter ℕ} (hU_top : ↑U ≤ (atTop : Filter ℕ))
    {ν : ProbabilityMeasure (Sq × AddCircle (1 : ℝ))}
    (hU : Tendsto (fun n ↦ (empiricalMeasure (origamiEdgeMapCircle O α) p₀ n).toProbabilityMeasure)
      U (𝓝 ν))
    (h_snd_eq : (ν : Measure (Sq × AddCircle (1 : ℝ))).map Prod.snd = AddCircle.haarAddCircle)
    (f : C(Sq × AddCircle (1 : ℝ), ℝ)) :
    ∫ p, f (origamiEdgeMapCircle O α p) ∂(ν : Measure _) = ∫ p, f p ∂(ν : Measure _) := by
  let T := origamiEdgeMapCircle O α; let u := fun n ↦ (empiricalMeasure T p₀ n).toProbabilityMeasure
  let z₁ : AddCircle (1 : ℝ) := ↑(1 - Int.fract α)
  let d : AddCircle (1 : ℝ) → ℝ := fun z ↦ min (dist z 0) (dist z z₁)
  let F : ℝ → Set (Sq × AddCircle (1 : ℝ)) := fun r ↦ Prod.snd ⁻¹' { z | d z ≤ r }
  have hf_cont c z (hz0 : z ≠ 0) (hz1 : z ≠ z₁) : ContinuousAt T (c, z) := by
    let y : ℝ := (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)
    have hcoe : (↑y : AddCircle (1 : ℝ)) = z := AddCircle.coe_equivIco (y := z)
    have hyI : y ∈ Ico 0 1 := by simpa using (AddCircle.equivIco (1 : ℝ) 0 z).2
    have hyIoo : y ∈ Ioo 0 1 :=
      ⟨lt_of_le_of_ne hyI.1 fun h ↦ hz0 (hcoe.symm.trans (by simp [← h])), hyI.2⟩
    simpa only [hcoe] using continuousAt_circle_Ico (T := T)
      (stepSq := fun k c ↦ O.σa ((O.σb ^ k.toNat) c)) (s := α) (δ := (↑α : AddCircle (1 : ℝ)))
      hyIoo (add_irrational_ne_int hα hyIoo fun h ↦ hz1 (hcoe.symm.trans (congrArg _ h)))
      (fun z' ↦ Prod.ext rfl (add_comm _ z')) (c := c)
  let fb := BoundedContinuousFunction.mkOfCompact f; let M : ℝ := ‖fb‖ + 1
  have hM : 0 < M := by positivity
  have hfb_le p : |f p| ≤ M := (Real.norm_eq_abs _).symm.trans_le
    ((fb.norm_coe_le_norm p).trans (by dsimp only [M]; linarith))
  refine eq_of_abs_sub_nonpos (le_of_forall_pos_le_add fun ε hε ↦ (zero_add ε).symm.le.trans' ?_)
  let r : ℝ := min (1 / 4) (ε / (18 * M)); have hr0 : 0 < r := lt_min (by norm_num) (by positivity)
  have hr1 : 2 * r ≤ 1 := by linarith [min_le_left (1 / 4 : ℝ) (ε / (18 * M))]
  have hν_Fr : (ν : Measure (Sq × AddCircle (1 : ℝ))) (F r) ≤ ENNReal.ofReal (4 * r) := by
    have hball (z : AddCircle (1 : ℝ)) :
        AddCircle.haarAddCircle (Metric.closedBall z r) = ENNReal.ofReal (2 * r) := by
      have hv := AddCircle.volume_closedBall (1 : ℝ) r (x := z)
      rwa [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul,
        min_eq_right hr1] at hv
    rw [show F r = Prod.snd ⁻¹' (Metric.closedBall 0 r ∪ Metric.closedBall z₁ r) from by
      ext ⟨_, z⟩; simp [F, d, min_le_iff, Metric.mem_closedBall], ← Measure.map_apply measurable_snd
      (Metric.isClosed_closedBall.union Metric.isClosed_closedBall).measurableSet, h_snd_eq]
    refine (measure_union_le _ _).trans ?_
    rw [hball 0, hball z₁, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  let gb := BoundedContinuousFunction.mkOfCompact
    ⟨fun p ↦ min 1 (d p.2 / r) * f (T p), continuous_cutoff_comp hM hfb_le hf_cont⟩
  have hev_Fr : ∀ᶠ n in U, (u n : Measure _) (F r) < ENNReal.ofReal (5 * r) :=
    eventually_lt_of_limsup_lt ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hU
      ((isClosed_Iic.preimage ((continuous_id.dist continuous_const).min
        (continuous_id.dist continuous_const))).preimage continuous_snd)).trans_lt
      (hν_Fr.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))))
  have hev_fn (h : (Sq × AddCircle (1 : ℝ)) →ᵇ ℝ) :
      ∀ᶠ n in U, |∫ p, h p ∂(u n : Measure _) - ∫ p, h p ∂(ν : Measure _)| < ε / 6 :=
    (Metric.tendsto_nhds.mp ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hU) h))
      (ε / 6) (by positivity)
  have hev_s :
      ∀ᶠ n in U, |∫ p, f (T p) ∂(u n : Measure _) - ∫ p, f p ∂(u n : Measure _)| < ε / 6 :=
    ((Metric.tendsto_nhds.mp ((tendsto_integral_comp_sub_integral_empiricalMeasure_of_isBoundedUnder
      T p₀ fb (fb.isBounded_range.subset (Set.range_comp_subset_range _ _))).mono_left hU_top))
      (ε / 6) (by positivity)).mono fun n hn ↦ by
      change |∫ p, fb (T p) ∂(empiricalMeasure T p₀ n) -
        ∫ p, fb p ∂(empiricalMeasure T p₀ n)| < ε / 6
      rwa [← sub_zero (_ - _), ← Real.dist_eq]
  obtain ⟨n, hn_Fr, hn_g, hn_f, hn_s⟩ :=
    (hev_Fr.and ((hev_fn gb).and ((hev_fn fb).and hev_s))).exists
  have h_cut (μ : Measure _) [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 ≤ c)
      (hμF : μ (F r) ≤ ENNReal.ofReal (c * r)) :
      |∫ p, f (T p) ∂μ - ∫ p, gb p ∂μ| ≤ M * (c * r) :=
    (abs_integral_sub_cutoff_le T f gb hr0 hfb_le
      (f.continuous.measurable.comp (measurable_origamiEdgeMapCircle O α)) (fun _ ↦ rfl) _).trans
      (mul_le_mul_of_nonneg_left ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hμF).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg hc hr0.le))) hM.le)
  have hb_ν := h_cut _ (by norm_num) hν_Fr; have hb_un := h_cut _ (by norm_num) hn_Fr.le
  have hMr : M * r ≤ ε / 18 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le).trans_eq (by field_simp [hM.ne'])
  change |∫ p, f p ∂(u n : Measure _) - ∫ p, f p ∂(ν : Measure _)| < ε / 6 at hn_f
  rw [abs_sub_comm] at hb_un hn_g
  have htri (a b c d e x : ℝ) : |a - x| ≤ |a - b| + |b - c| + |c - d| + |d - e| + |e - x| := by
    linarith [abs_sub_le a b x, abs_sub_le b c x, abs_sub_le c d x, abs_sub_le d e x]
  exact (htri _ (∫ p, gb p ∂(ν : Measure _)) (∫ p, gb p ∂(u n : Measure _))
    (∫ p, f (T p) ∂(u n : Measure _)) (∫ p, f p ∂(u n : Measure _)) _).trans (by linarith)

/-- **Weak-* convergence of empirical measures** for `origamiEdgeMapCircle O α`: for every
starting point `p₀ : Sq × AddCircle 1`, the empirical measures converge weakly to
`origamiEdgeCircleMeasure Sq`. -/
theorem tendsto_empiricalMeasure_origamiEdgeMapCircle [Fintype Sq]
    [TopologicalSpace Sq] [DiscreteTopology Sq] [MeasurableSpace Sq] [BorelSpace Sq]
    (O : Dynamics.Origami Sq) (hconn : O.IsConnected) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) (p₀ : Sq × AddCircle (1 : ℝ)) :
    Tendsto (fun n ↦ (empiricalMeasure (origamiEdgeMapCircle O α) p₀ n).toProbabilityMeasure)
      atTop (𝓝 ⟨origamiEdgeCircleMeasure Sq,
        have : Nonempty Sq := hconn.nonempty
        instIsProbabilityMeasureOrigamiEdgeCircleMeasure⟩) := by
  classical
  have : Nonempty Sq := hconn.nonempty; let T := origamiEdgeMapCircle O α
  rw [tendsto_iff_ultrafilter]; intro U hU_top
  obtain ⟨ν, _, hUν⟩ := (isCompact_univ :
      IsCompact (univ : Set (ProbabilityMeasure (Sq × AddCircle (1 : ℝ))))).ultrafilter_le_nhds'
    (U.map fun n ↦ (empiricalMeasure T p₀ n).toProbabilityMeasure) Filter.univ_mem
  have hν_mp : MeasurePreserving T (ν : Measure _) (ν : Measure _) :=
    ⟨measurable_origamiEdgeMapCircle O α, ext_of_forall_integral_eq_of_IsFiniteMeasure fun fb ↦ by
      rw [integral_map (measurable_origamiEdgeMapCircle O α).aemeasurable
        fb.continuous.aestronglyMeasurable]
      exact empiricalMeasure_circle_limit_inv O hα p₀ hU_top hUν
        (empiricalMeasure_circle_snd_eq_haar O hα p₀ hU_top hUν) fb.toContinuousMap⟩
  have hν_eq : ν =
      ⟨origamiEdgeCircleMeasure Sq, instIsProbabilityMeasureOrigamiEdgeCircleMeasure⟩ :=
    Subtype.ext ((isUniquelyErgodic_origamiEdgeMapCircle O hconn hα0 hα).eq_uniqueErgodicMeasure
      hν_mp inferInstance |>.trans (uniqueErgodicMeasure_origamiEdgeMapCircle O hconn hα0 hα))
  rwa [hν_eq] at hUν

/-- **Everywhere Cesàro equidistribution** on continuous observables
`f : C(Sq × AddCircle 1, ℝ)`. -/
theorem tendsto_birkhoffAverage_origamiEdgeMapCircle [Fintype Sq]
    [TopologicalSpace Sq] [DiscreteTopology Sq] [MeasurableSpace Sq] [BorelSpace Sq]
    (O : Dynamics.Origami Sq) (hconn : O.IsConnected) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) (f : C(Sq × AddCircle (1 : ℝ), ℝ)) (p₀ : Sq × AddCircle (1 : ℝ)) :
    Tendsto (fun n ↦ birkhoffAverage ℝ (origamiEdgeMapCircle O α) f n p₀) atTop
      (𝓝 (∫ p, f p ∂(origamiEdgeCircleMeasure Sq))) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  refine ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_empiricalMeasure_origamiEdgeMapCircle O hconn hα0 hα p₀))
    (BoundedContinuousFunction.mkOfCompact f)).congr fun n ↦ ?_
  change ∫ p, f p ∂(empiricalMeasure (origamiEdgeMapCircle O α) p₀ n) =
    birkhoffAverage ℝ (origamiEdgeMapCircle O α) f (n + 1) p₀
  rw [integral_empiricalMeasure_eq_birkhoffaverage]
  exact birkhoffAverage_apply_congr_ring (R := NNReal) (S := ℝ) _ _ _ _

/-- **Everywhere Cesàro equidistribution** on Borel sets `E ⊆ Sq × AddCircle 1` whose boundary has
zero `origamiEdgeCircleMeasure Sq` measure. -/
theorem tendsto_cesaro_null_frontier_origamiEdgeMapCircle [Fintype Sq]
    [TopologicalSpace Sq] [DiscreteTopology Sq] [MeasurableSpace Sq] [BorelSpace Sq]
    (O : Dynamics.Origami Sq) (hconn : O.IsConnected) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) {E : Set (Sq × AddCircle (1 : ℝ))}
    (hE_bdry : origamiEdgeCircleMeasure Sq (frontier E) = 0) (p₀ : Sq × AddCircle (1 : ℝ)) :
    Tendsto (fun n ↦ birkhoffAverage ℝ (origamiEdgeMapCircle O α) (E.indicator 1) n p₀)
      atTop (𝓝 ((origamiEdgeCircleMeasure Sq).real E)) := by
  classical
  have : Nonempty Sq := hconn.nonempty
  let T := origamiEdgeMapCircle O α; let μ₀ := origamiEdgeCircleMeasure Sq
  have hle_cl : μ₀ (closure E) ≤ μ₀ (interior E) :=
    (measure_mono (show closure E ⊆ interior E ∪ frontier E from fun x hx ↦
      if hi : x ∈ interior E then Or.inl hi else Or.inr ⟨hx, hi⟩)).trans
      ((measure_union_le _ _).trans_eq (by rw [hE_bdry, add_zero]))
  have h_eq {A : Set _} (h1 : interior E ⊆ A) (h2 : A ⊆ closure E) : μ₀.real A = μ₀.real E := by
    rw [Measure.real_def, Measure.real_def, le_antisymm ((measure_mono h2).trans (hle_cl.trans
      (measure_mono interior_subset))) ((measure_mono subset_closure).trans (hle_cl.trans
      (measure_mono h1)))]
  have h_lim {A : Set (Sq × AddCircle (1 : ℝ))} (hAm : MeasurableSet A)
      (hAb : μ₀ (frontier A) = 0) :
      Tendsto (fun n ↦ birkhoffAverage ℝ T (A.indicator 1) (n + 1) p₀) atTop (𝓝 (μ₀.real A)) :=
    ((ENNReal.tendsto_toReal (measure_ne_top μ₀ A)).comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
        (tendsto_empiricalMeasure_origamiEdgeMapCircle O hconn hα0 hα p₀) hAb)).congr fun n ↦ by
      change (empiricalMeasure T p₀ n).real A = birkhoffAverage ℝ T (A.indicator 1) (n + 1) p₀
      rw [← setIntegral_one_eq_measureReal, ← integral_indicator hAm,
        integral_empiricalMeasure_eq_birkhoffaverage]
      exact birkhoffAverage_apply_congr_ring (R := NNReal) (S := ℝ) _ _ _ _
  rw [← tendsto_add_atTop_iff_nat 1]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    ((h_eq Subset.rfl (interior_subset.trans subset_closure)) ▸
      h_lim isOpen_interior.measurableSet (measure_mono_null frontier_interior_subset hE_bdry))
    ((h_eq (interior_subset.trans subset_closure) Subset.rfl) ▸
      h_lim isClosed_closure.measurableSet (measure_mono_null frontier_closure_subset hE_bdry))
    (fun n ↦ ?_) (fun n ↦ ?_) <;>
  · simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
      Set.indicator_le_indicator_of_subset (by first | exact interior_subset | exact subset_closure)
        (fun _ ↦ zero_le_one) _) (by positivity)

private lemma tendsto_cesaro_subIco_origamiEdgeMap [Fintype Sq]
    (O : Dynamics.Origami Sq) (hconn : O.IsConnected) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) (c₀ c₁ : Sq) {y₀ u v : ℝ} (hy₀ : y₀ ∈ Ico 0 1)
    (huv : u ≤ v) {S : Set ℝ} (hSm : MeasurableSet S) (hS_Ico : S ⊆ Ico 0 1)
    (hS_Ioo : Ioo u v ⊆ S) (hS_Icc : S ⊆ Icc u v) (hS_vol : volume S = ENNReal.ofReal (v - u)) :
    Tendsto (fun n ↦
        birkhoffAverage ℝ (origamiEdgeMap O α) (({c₁} ×ˢ S).indicator 1) n (c₀, y₀))
      atTop (𝓝 ((v - u) / (Fintype.card Sq : ℝ))) := by
  classical
  let : TopologicalSpace Sq := ⊥; have : DiscreteTopology Sq := ⟨rfl⟩
  let : MeasurableSpace Sq := borel Sq; have : BorelSpace Sq := ⟨rfl⟩
  have : Nonempty Sq := hconn.nonempty
  let T_circ : Set (AddCircle (1 : ℝ)) := (↑) '' S
  let E : Set (Sq × AddCircle (1 : ℝ)) := ({c₁} : Set Sq) ×ˢ T_circ
  have hE_bdry : origamiEdgeCircleMeasure Sq (frontier E) = 0 := by
    refine measure_mono_null (fun ⟨_, z⟩ ⟨hz_cl, hz_int⟩ ↦ ?_) (by
      rw [origamiEdgeCircleMeasure_def, smul_apply, smul_eq_mul, Measure.prod_prod,
        show ({(↑u : AddCircle (1 : ℝ)), ↑v} : Set _) = {↑u} ∪ {↑v} from rfl,
        measure_union_null (haarAddCircle_singleton _) (haarAddCircle_singleton _), mul_zero,
        mul_zero] : origamiEdgeCircleMeasure Sq
          (({c₁} : Set Sq) ×ˢ ({(↑u : AddCircle (1 : ℝ)), ↑v} : Set _)) = 0)
    rw [closure_prod_eq, (isClosed_discrete {c₁}).closure_eq] at hz_cl
    obtain ⟨x, hxIcc, rfl⟩ := (closure_minimal (image_mono hS_Icc)
      (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed) hz_cl.2
    refine ⟨hz_cl.1, ?_⟩
    rcases eq_or_lt_of_le hxIcc.1 with rfl | hux; · exact Or.inl rfl
    rcases eq_or_lt_of_le hxIcc.2 with rfl | hxv; · exact Or.inr rfl
    exact False.elim (hz_int (interior_maximal (prod_mono_right (image_mono hS_Ioo))
      ((isOpen_discrete _).prod (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo))
      ⟨hz_cl.1, x, ⟨hux, hxv⟩, rfl⟩))
  have hpre_T :
      (fun z : AddCircle (1 : ℝ) ↦ (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)) ⁻¹' S = T_circ := by
    ext z; simp only [mem_preimage, T_circ, mem_image]
    exact ⟨fun hz ↦ ⟨_, hz, AddCircle.coe_equivIco (y := z)⟩, fun ⟨x, hxS, hxz⟩ ↦
      (AddCircle.equivIco_coe_of_mem (p := (1 : ℝ)) (a := 0) (by simpa using hS_Ico hxS) ▸
        hxz ▸ rfl : (AddCircle.equivIco (1 : ℝ) 0 z : ℝ) = x) ▸ hxS⟩
  have hE_meas : (origamiEdgeCircleMeasure Sq).real E = (v - u) / (Fintype.card Sq : ℝ) := by
    have hT_vol : AddCircle.haarAddCircle T_circ = ENNReal.ofReal (v - u) := by
      rw [← hpre_T, measurePreserving_equivIco_coe.measure_preimage hSm.nullMeasurableSet,
        Measure.restrict_apply hSm, inter_eq_left.mpr hS_Ico, hS_vol]
    rw [Measure.real_def, origamiEdgeCircleMeasure_def, smul_apply, smul_eq_mul,
      Measure.prod_prod, Measure.count_singleton, one_mul, hT_vol, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (sub_nonneg.mpr huv),
      inv_mul_eq_div]
  refine (hE_meas ▸ tendsto_cesaro_null_frontier_origamiEdgeMapCircle O hconn hα0 hα hE_bdry
    (c₀, (↑y₀ : AddCircle (1 : ℝ)))).congr fun n ↦ ?_
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hit := toCircle_iterate_eq_of_mem (P := (· ∈ Ico 0 1)) (p₀ := (c₀, y₀))
    (origamiEdgeMap_snd_mem_Ico O α)
    (fun {p} hp ↦ semiconj_toCircle_origamiEdgeMap_of_mem_Ico O α hp) hy₀ k
  have hsnd := iterate_snd_mem (origamiEdgeMap_snd_mem_Ico O α) (p₀ := (c₀, y₀)) hy₀ k
  have hiff : (origamiEdgeMap O α)^[k] (c₀, y₀) ∈ ({c₁} : Set Sq) ×ˢ S ↔
      (origamiEdgeMapCircle O α)^[k] (c₀, (↑y₀ : AddCircle (1 : ℝ))) ∈ E := by
    simp only [toCircle_def] at hit; rw [← hit]; dsimp only [E, T_circ]
    exact and_congr_right fun _ ↦ ⟨fun hyS ↦ ⟨_, hyS, rfl⟩, fun ⟨_, hxS, hxe⟩ ↦ by
      rwa [coe_eq_coe_of_mem_Ico hsnd (hS_Ico hxS) hxe.symm]⟩
  simp only [Set.indicator_apply, Pi.one_apply, hiff]

/-- **Everywhere Cesàro equidistribution on half-open vertical intervals** `{c₁} ×ˢ Ico u v` under
`origamiEdgeMap O α` for `0 ≤ u ≤ v ≤ 1`. -/
theorem tendsto_cesaro_interval_origamiEdgeMap [Fintype Sq]
    (O : Dynamics.Origami Sq) (hconn : O.IsConnected) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) (c₀ c₁ : Sq) {y₀ u v : ℝ} (hy₀ : y₀ ∈ Ico 0 1)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    Tendsto (fun n ↦
        birkhoffAverage ℝ (origamiEdgeMap O α) (({c₁} ×ˢ Ico u v).indicator 1) n (c₀, y₀))
      atTop (𝓝 ((v - u) / (Fintype.card Sq : ℝ))) :=
  tendsto_cesaro_subIco_origamiEdgeMap O hconn hα0 hα c₀ c₁ hy₀ huv measurableSet_Ico
    (fun _ hx ↦ ⟨hu.trans hx.1, hx.2.trans_le hv⟩) Ioo_subset_Ico_self Ico_subset_Icc_self
    Real.volume_Ico

/-- **Everywhere Cesàro equidistribution on open vertical intervals** `{c₁} ×ˢ Ioo u v` under
`origamiEdgeMap O α` for `0 ≤ u ≤ v ≤ 1`. -/
theorem tendsto_cesaro_Ioo_origamiEdgeMap [Fintype Sq]
    (O : Dynamics.Origami Sq) (hconn : O.IsConnected) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) (c₀ c₁ : Sq) {y₀ u v : ℝ} (hy₀ : y₀ ∈ Ico 0 1)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    Tendsto (fun n ↦
        birkhoffAverage ℝ (origamiEdgeMap O α) (({c₁} ×ˢ Ioo u v).indicator 1) n (c₀, y₀))
      atTop (𝓝 ((v - u) / (Fintype.card Sq : ℝ))) :=
  tendsto_cesaro_subIco_origamiEdgeMap O hconn hα0 hα c₀ c₁ hy₀ huv measurableSet_Ioo
    (fun _ hx ↦ ⟨hu.trans hx.1.le, hx.2.trans_le hv⟩) Subset.rfl Ioo_subset_Icc_self
    Real.volume_Ioo

end CesaroEquidistribution

end Papers.arxiv_2404_00078
