module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kiwerski, Paweł Kolwicz, "Direct
   sums and abstract Kadets--Klee properties", arXiv:2411.09430,
   https://arxiv.org/abs/2411.09430, DOI: https://doi.org/10.1016/j.bulsci.2025.103587. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.KyFanMetric
public import PaperLib.MeasureTheory.Measure.Semifinite
public import Papers.arxiv_2411_09430.BanachFunctionSpaces

import PaperLib.MeasureTheory.Measure.Atomless
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.MeasureTheory.Measure.Atom

/-!
# Topology of Local Convergence in Measure and Property `H(measure)`

Section 5.b (`main.tex` lines 2182--2317) of `arXiv:2411.09430`: the topology of local
convergence in measure `localMeasureTopOn` / `localMeasureTop` (`𝔗(μ)`), verification as a
linear Hausdorff topology coarser than the norm topology (over any semifinite measure space),
agreement of counting-measure local convergence with `pointwiseTop`, Lemma 5.b.2
(`⊕`-compatibility), failure of the abstract Schur property in infinite dimensions, Theorem 5.b.3
(`H(measure)` for `(⨁ X_γ)_E`), and a non-vacuity witness on `(⨁_n L²([0,1]))_{ℓ²}`.

Source correspondence: `main.tex` §5.b (lines 2182--2317).
Errata: None (at line 2248 `ω ∈ Ω_γ` omits `∩ F`, which is harmless since line 2262 uses
`F ∩ Ω_γ`).
-/

public noncomputable section
namespace Papers.arxiv_2411_09430
open Filter MeasureTheory Metric TopologicalSpace Topology
open Set hiding ext
open scoped ENNReal NNReal

/-! ### 1. Local Convergence in Measure Topology `𝔗(μ)` -/

private def localKyFanMap {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (eval : V → Ω → ℝ)
    [IsKotheFunctionSpaceOn μ V eval] (s : { s : Set Ω // MeasurableSet s ∧ μ s < ∞ })
    (v : V) : KyFanInMeasure Ω ℝ (μ.restrict s.1) :=
  KyFanInMeasure.mk (eval v) (IsKotheFunctionSpaceOn.aestronglyMeasurable (μ := μ) v).restrict

/-- Topology of local convergence in measure on `(V, eval)` over `(Ω, μ)` (`𝔗(μ)`). -/
@[instance_reducible] def localMeasureTopOn {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (eval : V → Ω → ℝ)
    [IsKotheFunctionSpaceOn μ V eval] : TopologicalSpace V :=
  ⨅ s : { s : Set Ω // MeasurableSet s ∧ μ s < ∞ },
    let _ : IsFiniteMeasure (μ.restrict s.1) := isFiniteMeasure_restrict.mpr s.2.2.ne
    induced (localKyFanMap μ eval s) inferInstance

/-- Topology of local convergence in measure `𝔗(μ)` on a concrete Köthe/Banach space `X`. -/
abbrev localMeasureTop (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [CoeFun X (fun _ ↦ Ω → ℝ)]
    [IsKotheFunctionSpace Ω μ X] : TopologicalSpace X :=
  localMeasureTopOn μ (fun x : X ↦ ⇑x)

/-- Filter convergence in `localMeasureTopOn μ eval` equals `TendstoInMeasure` on every
measurable finite-measure set. -/
theorem tendsto_localMeasureTopOn_iff_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {eval : V → Ω → ℝ} [IsKotheFunctionSpaceOn μ V eval] {ι : Type*} {l : Filter ι}
    {u : ι → V} {v : V} :
    Tendsto u l (@nhds V (localMeasureTopOn μ eval) v) ↔
      ∀ s : Set Ω, MeasurableSet s → μ s < ∞ →
        TendstoInMeasure (μ.restrict s) (fun i ↦ eval (u i)) l (eval v) := by
  rw [localMeasureTopOn, nhds_iInf, tendsto_iInf]
  refine ⟨fun h s hs hfin ↦ ?_, fun h ⟨s, hs, hfin⟩ ↦ ?_⟩
  · let _ : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hfin.ne
    have h' := h ⟨s, hs, hfin⟩
    rw [nhds_induced, tendsto_comap_iff, KyFanInMeasure.tendsto_kyFanInMeasure_iff_tendstoInMeasure,
      tendstoInMeasure_iff_tendsto_kyFanEDist] at h'
    exact tendstoInMeasure_iff_tendsto_kyFanEDist.mpr <|
      h'.congr fun _ ↦ kyFanEDist_congr_ae (KyFanInMeasure.coeFn_mk _ _)
        (KyFanInMeasure.coeFn_mk _ _)
  · let _ : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hfin.ne
    rw [nhds_induced, tendsto_comap_iff, KyFanInMeasure.tendsto_kyFanInMeasure_iff_tendstoInMeasure,
      tendstoInMeasure_iff_tendsto_kyFanEDist]
    exact (tendstoInMeasure_iff_tendsto_kyFanEDist.mp (h s hs hfin)).congr fun _ ↦
      (kyFanEDist_congr_ae (KyFanInMeasure.coeFn_mk _ _) (KyFanInMeasure.coeFn_mk _ _)).symm

/-- `kyFanEDist` characterization of convergence in `localMeasureTopOn μ eval`. -/
theorem tendsto_localMeasureTopOn_iff_kyFanEDist {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {eval : V → Ω → ℝ} [IsKotheFunctionSpaceOn μ V eval] {ι : Type*} {l : Filter ι}
    {u : ι → V} {v : V} :
    Tendsto u l (@nhds V (localMeasureTopOn μ eval) v) ↔
      ∀ s : Set Ω, MeasurableSet s → μ s < ∞ →
        Tendsto (fun i ↦ kyFanEDist (μ.restrict s) (eval (u i)) (eval v)) l (𝓝 0) := by
  simp_rw [tendsto_localMeasureTopOn_iff_tendstoInMeasure,
    tendstoInMeasure_iff_tendsto_kyFanEDist]

private lemma kyFanEDist_add_le {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (f₁ f₂ g₁ g₂ : Ω → ℝ) :
    kyFanEDist ν (f₁ + f₂) (g₁ + g₂) ≤ kyFanEDist ν f₁ g₁ + kyFanEDist ν f₂ g₂ := by
  rw [kyFanEDist_le_iff]; set d₁ := kyFanEDist ν f₁ g₁; set d₂ := kyFanEDist ν f₂ g₂
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add (measure_edist_gt_le_kyFanEDist ν f₁ g₁)
      (measure_edist_gt_le_kyFanEDist ν f₂ g₂)))
  intro ω (hω : d₁ + d₂ < edist (f₁ ω + f₂ ω) (g₁ ω + g₂ ω))
  by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
  have hle : edist (f₁ ω + f₂ ω) (g₁ ω + g₂ ω) ≤ edist (f₁ ω) (g₁ ω) + edist (f₂ ω) (g₂ ω) := by
    simp only [edist_dist, Real.dist_eq, add_sub_add_comm,
      ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)
  exact hω.not_ge (hle.trans (add_le_add hnot.1 hnot.2))
private lemma kyFanEDist_const_smul_le {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    {c C : ℝ} (hc : |c| ≤ C) (hC : 1 ≤ C) (f g : Ω → ℝ) :
    kyFanEDist ν (c • f) (c • g) ≤ ENNReal.ofReal C * kyFanEDist ν f g := by
  rw [kyFanEDist_le_iff]; set d := kyFanEDist ν f g
  refine (measure_mono ?_).trans ((measure_edist_gt_le_kyFanEDist ν f g).trans
    (le_mul_of_one_le_left bot_le (ENNReal.one_le_ofReal.mpr hC)))
  intro ω (hω : ENNReal.ofReal C * d < edist (c * f ω) (c * g ω))
  by_contra hnot; rw [Set.mem_ofPred_eq, not_lt, edist_dist, Real.dist_eq] at hnot
  rw [edist_dist, Real.dist_eq, ← mul_sub, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)] at hω
  exact hω.not_ge (mul_le_mul' (ENNReal.ofReal_le_ofReal hc) hnot)
private lemma exists_nat_measure_gt_abs_le {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] {f : Ω → ℝ} (hf : Measurable f) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ M : ℕ, 0 < M ∧ ν {ω | (M : ℝ) < |f ω|} ≤ η := by
  have htend := tendsto_measure_iInter_atTop (fun M : ℕ ↦ (measurableSet_lt measurable_const
      (continuous_abs.measurable.comp hf)).nullMeasurableSet)
    (fun _ _ hmn _ (hω : _ < _) ↦ (Nat.cast_le.mpr hmn).trans_lt hω) ⟨0, measure_ne_top ν _⟩
  rw [Set.eq_empty_of_forall_notMem fun ω hω ↦ let ⟨M, hM⟩ := exists_nat_gt |f ω|
    hM.not_gt (Set.mem_iInter.mp hω M), measure_empty] at htend
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (Iic_mem_nhds hη))
  exact ⟨N + 1, Nat.succ_pos N, hN (N + 1) (Nat.le_succ N)⟩

section LocalTopPrivate
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (eval : V → Ω → ℝ)
  [IsKotheFunctionSpaceOn μ V eval]
private lemma continuous_localKyFanMap (s : { s : Set Ω // MeasurableSet s ∧ μ s < ∞ }) :
    let _ : IsFiniteMeasure (μ.restrict s.1) := isFiniteMeasure_restrict.mpr s.2.2.ne
    @Continuous V (KyFanInMeasure Ω ℝ (μ.restrict s.1)) (localMeasureTopOn μ eval) inferInstance
      (localKyFanMap μ eval s) :=
  @continuous_iInf_dom _ _ _ _ _ _ s continuous_induced_dom
private lemma isTopologicalAddGroup_localMeasureTopOn :
    @IsTopologicalAddGroup V (localMeasureTopOn μ eval) _ := by
  let τ : TopologicalSpace V := localMeasureTopOn μ eval
  refine @IsTopologicalAddGroup.mk V τ _ ⟨?_⟩ ⟨?_⟩
  · refine continuous_iInf_rng.mpr fun s ↦ continuous_induced_rng.mpr ?_
    let ν := μ.restrict s.1; let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr s.2.2.ne
    rw [continuous_iff_continuousAt]; rintro ⟨u₀, v₀⟩
    rw [ContinuousAt, @nhds_prod_eq V V τ τ u₀ v₀]; refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hπ (w : V) := @Continuous.continuousAt V _ τ _ _ w (continuous_localKyFanMap eval s)
    filter_upwards [Metric.tendsto_nhds.mp ((hπ u₀).tendsto.comp (@Filter.tendsto_fst _ _
        (@nhds V τ u₀) (@nhds V τ v₀))) (ε / 2) (half_pos hε),
      Metric.tendsto_nhds.mp ((hπ v₀).tendsto.comp (@Filter.tendsto_snd _ _
        (@nhds V τ u₀) (@nhds V τ v₀))) (ε / 2) (half_pos hε)] with p hp1 hp2
    have hadd : kyFanEDist ν (eval (p.1 + p.2)) (eval (u₀ + v₀)) ≤
        kyFanEDist ν (eval p.1) (eval u₀) + kyFanEDist ν (eval p.2) (eval v₀) :=
      (kyFanEDist_congr_ae (ae_restrict_of_ae (IsKotheFunctionSpaceOn.ae_add p.1 p.2))
        (ae_restrict_of_ae (IsKotheFunctionSpaceOn.ae_add u₀ v₀))).trans_le
        (kyFanEDist_add_le ν _ _ _ _)
    have he1 := kyFanEDist_ne_top ν (eval p.1) (eval u₀)
    have he2 := kyFanEDist_ne_top ν (eval p.2) (eval v₀)
    simp only [Function.comp_apply, localKyFanMap, KyFanInMeasure.dist_mk_mk] at hp1 hp2 ⊢
    exact ((ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨he1, he2⟩) hadd).trans_eq
      (ENNReal.toReal_add he1 he2)).trans_lt ((add_lt_add hp1 hp2).trans_eq (add_halves ε))
  · refine continuous_iInf_rng.mpr fun s ↦ continuous_induced_rng.mpr ?_
    let _ : IsFiniteMeasure (μ.restrict s.1) := isFiniteMeasure_restrict.mpr s.2.2.ne
    rw [continuous_iff_continuousAt]; intro v₀; refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [Metric.tendsto_nhds.mp (@Continuous.continuousAt V _ τ _ _ v₀
      (continuous_localKyFanMap eval s)) ε hε] with v hv
    have hneg (w : V) : eval (-w) =ᵐ[μ.restrict s.1] -eval w := ae_restrict_of_ae
      (neg_one_smul ℝ w ▸ neg_one_smul ℝ (eval w) ▸ IsKotheFunctionSpaceOn.ae_smul (-1 : ℝ) w)
    simp only [Function.comp_apply, localKyFanMap, KyFanInMeasure.dist_mk_mk] at hv ⊢
    rw [kyFanEDist_congr_ae (hneg v) (hneg v₀)]
    simpa only [kyFanEDist_def, Pi.neg_apply, edist_neg_neg] using hv
private lemma continuousSMul_localMeasureTopOn :
    @ContinuousSMul ℝ V _ _ (localMeasureTopOn μ eval) := by
  let τ : TopologicalSpace V := localMeasureTopOn μ eval
  refine @ContinuousSMul.mk ℝ V _ _ τ
    (continuous_iInf_rng.mpr fun s ↦ continuous_induced_rng.mpr ?_)
  let ν := μ.restrict s.1; let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr s.2.2.ne
  rw [continuous_iff_continuousAt]; rintro ⟨c₀, v₀⟩
  rw [ContinuousAt, @nhds_prod_eq ℝ V _ τ c₀ v₀]; refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  set C : ℝ := |c₀| + 1; have hCpos : 0 < C := by positivity
  have hm₀ := IsKotheFunctionSpaceOn.aestronglyMeasurable (μ := μ) (eval := eval) v₀
  let f₀ := hm₀.mk (eval v₀); have hf₀_ae : eval v₀ =ᵐ[ν] f₀ := ae_restrict_of_ae hm₀.ae_eq_mk
  obtain ⟨M, _, hMmeas⟩ := exists_nat_measure_gt_abs_le ν hm₀.stronglyMeasurable_mk.measurable
    (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε / 4))
  filter_upwards [(@Filter.tendsto_fst ℝ V (𝓝 c₀) (@nhds V τ v₀)) (Metric.ball_mem_nhds c₀
      (lt_min zero_lt_one (by positivity : 0 < ε / (4 * (M : ℝ))))),
    Metric.tendsto_nhds.mp ((@Continuous.continuousAt V _ τ _ _ v₀
      (continuous_localKyFanMap eval s)).tendsto.comp (@Filter.tendsto_snd ℝ V (𝓝 c₀)
      (@nhds V τ v₀))) _ (by positivity : 0 < ε / (2 * C))] with ⟨c, v⟩ hcn hvn
  have hc : |c - c₀| < min 1 (ε / (4 * (M : ℝ))) := Real.dist_eq c c₀ ▸ hcn
  have hk1 := kyFanEDist_const_smul_le ν ((abs_add_le (c - c₀) c₀).trans'
    (by rw [sub_add_cancel]) |>.trans (by linarith [hc.trans_le (min_le_left _ _)]))
    (le_add_of_nonneg_left (abs_nonneg c₀)) (eval v) (eval v₀)
  have hk2 : kyFanEDist ν (c • eval v₀) (c₀ • eval v₀) ≤ ENNReal.ofReal (ε / 4) := by
    have hae (a : ℝ) : a • eval v₀ =ᵐ[ν] fun ω ↦ a * f₀ ω :=
      hf₀_ae.mono fun ω h ↦ by simp only [Pi.smul_apply, smul_eq_mul, h]
    rw [kyFanEDist_congr_ae (hae c) (hae c₀), kyFanEDist_le_iff]
    refine (measure_mono ?_).trans hMmeas
    intro ω (hω : _ < edist (c * f₀ ω) (c₀ * f₀ ω)); by_contra hn
    rw [Set.mem_ofPred_eq, not_lt] at hn; refine hω.not_ge ?_
    rw [edist_dist, Real.dist_eq, ← sub_mul, abs_mul]
    exact ENNReal.ofReal_le_ofReal <| (mul_le_mul (hc.trans_le (min_le_right _ _)).le hn
      (abs_nonneg _) (by positivity)).trans_eq (by field_simp)
  have hktot : kyFanEDist ν (eval (c • v)) (eval (c₀ • v₀)) ≤
      ENNReal.ofReal C * kyFanEDist ν (eval v) (eval v₀) + ENNReal.ofReal (ε / 4) :=
    (kyFanEDist_congr_ae (ae_restrict_of_ae (IsKotheFunctionSpaceOn.ae_smul c v))
      (ae_restrict_of_ae (IsKotheFunctionSpaceOn.ae_smul c₀ v₀))).trans_le
      ((kyFanEDist_triangle ν _ _ _).trans (add_le_add hk1 hk2))
  have he1 := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C))
    (kyFanEDist_ne_top ν (eval v) (eval v₀))
  simp only [Function.comp_apply, localKyFanMap, KyFanInMeasure.dist_mk_mk] at hvn ⊢
  have hdl := (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨he1, ENNReal.ofReal_ne_top⟩)
    hktot).trans_eq (by rw [ENNReal.toReal_add he1 ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hCpos.le, ENNReal.toReal_ofReal (by positivity)])
  linarith [(mul_lt_mul_of_pos_left hvn hCpos).trans_eq (show C * (ε / (2 * C)) = ε / 2 by
    field_simp)]
private lemma t2Space_localMeasureTopOn [IsSemifinite μ] :
    @T2Space V (localMeasureTopOn μ eval) := by
  let τ : TopologicalSpace V := localMeasureTopOn μ eval
  refine (@t2Space_iff_nhds V τ).mpr fun u v huv ↦ ?_
  have hu_m := IsKotheFunctionSpaceOn.aestronglyMeasurable (μ := μ) (eval := eval) u
  have hv_m := IsKotheFunctionSpaceOn.aestronglyMeasurable (μ := μ) (eval := eval) v
  let fu := hu_m.mk (eval u); let fv := hv_m.mk (eval v); let A : Set Ω := {ω | fu ω ≠ fv ω}
  have hA_m : MeasurableSet A :=
    (measurableSet_eq_fun hu_m.stronglyMeasurable_mk.measurable
      hv_m.stronglyMeasurable_mk.measurable).compl
  have hA_pos : 0 < μ A := pos_iff_ne_zero.mpr fun h0 ↦ huv (IsKotheFunctionSpaceOn.ae_ext u v
    (hu_m.ae_eq_mk.trans ((show fu =ᵐ[μ] fv from ae_iff.mpr h0).trans hv_m.ae_eq_mk.symm)))
  obtain ⟨B, hB_m, hBA, hB_pos, hB_fin⟩ : ∃ B, MeasurableSet B ∧ B ⊆ A ∧ 0 < μ B ∧ μ B < ∞ :=
    (lt_or_eq_of_le (le_top : μ A ≤ ∞)).elim (fun hlt ↦ ⟨A, hA_m, Subset.rfl, hA_pos, hlt⟩)
      fun htop ↦ IsSemifinite.exists_lt_measure_lt_top hA_m htop ENNReal.zero_lt_top
  let s : { s : Set Ω // MeasurableSet s ∧ μ s < ∞ } := ⟨B, hB_m, hB_fin⟩
  let _ : IsFiniteMeasure (μ.restrict s.1) := isFiniteMeasure_restrict.mpr s.2.2.ne
  have hne : localKyFanMap μ eval s u ≠ localKyFanMap μ eval s v := fun heq ↦ by
    have hfu_fv : fu =ᵐ[μ.restrict B] fv := by
      filter_upwards [ae_restrict_of_ae hu_m.ae_eq_mk, KyFanInMeasure.mk_eq_mk.mp heq,
        ae_restrict_of_ae hv_m.ae_eq_mk] with ω h1 h2 h3; exact h1.symm.trans (h2.trans h3)
    have hnull : (μ.restrict B) A = 0 := ae_iff.mp (hfu_fv.mono fun _ h ↦ by simp [h])
    rw [Measure.restrict_apply hA_m, Set.inter_eq_right.mpr hBA] at hnull; exact hB_pos.ne' hnull
  obtain ⟨U₁, U₂, hU₁, hU₂, huU, hvV, hdisj⟩ := t2_separation hne
  exact ⟨_, (@Continuous.isOpen_preimage V _ τ _ _ (continuous_localKyFanMap eval s) U₁
    hU₁).mem_nhds huU, _, (@Continuous.isOpen_preimage V _ τ _ _
    (continuous_localKyFanMap eval s) U₂ hU₂).mem_nhds hvV, hdisj.preimage _⟩
private lemma le_localMeasureTopOn :
    (UniformSpace.toTopologicalSpace : TopologicalSpace V) ≤ localMeasureTopOn μ eval := by
  rw [← @continuous_id_iff_le V UniformSpace.toTopologicalSpace (localMeasureTopOn μ eval)]
  refine (@continuous_iff_seqContinuous V V UniformSpace.toTopologicalSpace
    (localMeasureTopOn μ eval) _ id).mpr fun u x hu ↦ ?_
  rw [tendsto_localMeasureTopOn_iff_kyFanEDist]; intro s _ hfin
  let _ : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hfin.ne
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hN_ex (k : ℕ) : ∃ N, ∀ n ≥ N, ‖x - u (ns n)‖ ≤ (1 / 4 : ℝ) ^ k := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hu.comp hns) ((1 / 4 : ℝ) ^ k) (by positivity)
    exact ⟨N, fun n hn ↦ by rw [← dist_eq_norm, dist_comm]; exact (hN n hn).le⟩
  choose N hN using hN_ex
  let φ : ℕ → ℕ := Nat.rec (N 0) fun k prev ↦ max (prev + 1) (N (k + 1))
  have hφ_bd (k) : ‖x - u (ns (φ k))‖ ≤ (1 / 4 : ℝ) ^ k := by
    cases k with | zero => exact hN 0 _ le_rfl | succ k => exact hN (k + 1) _ (le_max_right _ _)
  let w : ℕ → V := fun k ↦ (2 : ℝ) ^ k • kotheFunAbsOn (μ := μ) eval (x - u (ns (φ k)))
  have hw_sum : Summable w := Summable.of_norm_bounded (summable_geometric_of_lt_one
      (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)) fun k ↦ by
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg zero_le_two k), norm_kotheFunAbsOn]
    exact (mul_le_mul_of_nonneg_left (hφ_bd k) (pow_nonneg zero_le_two k)).trans_eq
      (by rw [← mul_pow]; norm_num)
  have hw_nn (k) : ∀ᵐ ω ∂μ, 0 ≤ eval (w k) ω := by
    filter_upwards [IsKotheFunctionSpaceOn.ae_smul (μ := μ) (eval := eval) ((2 : ℝ) ^ k) _,
      kotheFunAbsOn_ae (μ := μ) eval (x - u (ns (φ k)))] with ω h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2]; positivity
  have hdom (k) : ∀ᵐ ω ∂μ, |eval x ω - eval (u (ns (φ k))) ω| ≤
      (1 / 2 : ℝ) ^ k * eval (∑' j, w j) ω := by
    filter_upwards [kotheFun_ae_le_tsum_of_ae_nonneg (μ := μ) eval hw_sum hw_nn k,
      IsKotheFunctionSpaceOn.ae_smul (μ := μ) (eval := eval) ((2 : ℝ) ^ k) _,
      kotheFunAbsOn_ae (μ := μ) eval (x - u (ns (φ k))),
      kotheFun_ae_sub (μ := μ) eval x (u (ns (φ k)))] with ω h1 h2 h3 h4
    rw [h2, Pi.smul_apply, smul_eq_mul, h3, h4, Pi.sub_apply] at h1
    exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (1 / 2 : ℝ) ^ k)).trans_eq'
      (by rw [← mul_assoc, ← mul_pow]; norm_num)
  have hae_lim : ∀ᵐ ω ∂(μ.restrict s),
      Tendsto (fun k ↦ eval (u (ns (φ k))) ω) atTop (𝓝 (eval x ω)) := by
    filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr hdom)] with ω hω
    refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (g := fun k ↦ (1 / 2 : ℝ) ^ k * eval (∑' j, w j) ω) (fun _ ↦ norm_nonneg _)
        (fun k ↦ by rw [Real.norm_eq_abs, abs_sub_comm]; exact hω k) ?_
    exact zero_mul (eval (∑' j, w j) ω) ▸ (tendsto_pow_atTop_nhds_zero_of_lt_one
      (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_const (eval (∑' j, w j) ω)
  exact ⟨φ, tendstoInMeasure_iff_tendsto_kyFanEDist.mp <| tendstoInMeasure_of_tendsto_ae
    (fun k ↦ (IsKotheFunctionSpaceOn.aestronglyMeasurable (μ := μ) _).restrict) hae_lim⟩

end LocalTopPrivate

/-- For any semifinite measure `μ` and Köthe function space `(V, eval)`, `localMeasureTopOn μ eval`
is a linear Hausdorff topology coarser than the norm topology. -/
theorem isLinearCoarserTopology_localMeasureTopOn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsSemifinite μ] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (eval : V → Ω → ℝ) [IsKotheFunctionSpaceOn μ V eval] :
    IsLinearCoarserTopology V (localMeasureTopOn μ eval) :=
  isLinearCoarserTopology_iff.mpr ⟨isTopologicalAddGroup_localMeasureTopOn eval,
    continuousSMul_localMeasureTopOn eval, t2Space_localMeasureTopOn eval,
    le_localMeasureTopOn eval⟩

/-- On any Banach/Köthe function space `X` over a semifinite measure space `(Ω, μ)`,
`localMeasureTop Ω μ X` is a linear Hausdorff topology coarser than the norm topology. -/
theorem isLinearCoarserTopology_localMeasureTop (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsSemifinite μ] (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [CoeFun X (fun _ ↦ Ω → ℝ)] [IsKotheFunctionSpace Ω μ X] :
    IsLinearCoarserTopology X (localMeasureTop Ω μ X) :=
  isLinearCoarserTopology_localMeasureTopOn (μ := μ) (fun x : X ↦ ⇑x)

/-! ### 2. Counting Measure and Pointwise Convergence -/

/-- Any Banach sequence space `E` over `Γ` forms a Köthe function space under discrete counting
measure `@Measure.count Γ ⊤`. -/
theorem isKotheFunctionSpaceOnCount (Γ E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [CoeFun E (fun _ ↦ Γ → ℝ)] [IsBanachSequenceSpace Γ E] :
    @IsKotheFunctionSpaceOn Γ ⊤ (@Measure.count Γ ⊤) E _ _ _ (fun x : E ↦ ⇑x) :=
  let _ : MeasurableSpace Γ := ⊤
  have hsing (γ : Γ) : Measure.count ({γ} : Set Γ) ≠ 0 :=
    (@Measure.count_singleton' Γ ⊤ γ trivial).symm ▸ one_ne_zero
  { aestronglyMeasurable := fun f ↦ (Measurable.stronglyMeasurable (α := Γ) (β := ℝ) (f := ⇑f)
      fun _ _ ↦ trivial).aestronglyMeasurable
    ae_ext := fun f g h ↦ IsBanachSequenceSpace.ext (Γ := Γ) f g fun γ ↦ by_contra fun hne ↦
      hsing γ (measure_mono_null (Set.singleton_subset_iff.mpr hne) (ae_iff.mp h))
    ae_add := fun f g ↦ Eventually.of_forall fun γ ↦ coe_add f g γ
    ae_smul := fun c f ↦ Eventually.of_forall fun γ ↦ coe_smul c f γ
    solid := fun f g _ hle ↦
      let ⟨z, hz, hzn⟩ := IsBanachSequenceSpace.solid f g fun γ ↦ by_contra fun hn ↦
        hsing γ (measure_mono_null (Set.singleton_subset_iff.mpr hn) (ae_iff.mp hle))
      ⟨z, Eventually.of_forall hz, hzn⟩ }

/-- On a Banach sequence space `E` over `Γ`, filter convergence in local convergence in counting
measure coincides with coordinatewise convergence (`main.tex` lines 488 and 2310). -/
theorem tendsto_localMeasureTopOn_count_iff_forall {Γ E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [CoeFun E (fun _ ↦ Γ → ℝ)] [IsBanachSequenceSpace Γ E]
    {l : Filter ι} {u : ι → E} {x : E} :
    @Tendsto ι E u l (@nhds E (@localMeasureTopOn Γ ⊤ (@Measure.count Γ ⊤) E _ _ _
      (fun y : E ↦ ⇑y) (isKotheFunctionSpaceOnCount Γ E)) x) ↔
        ∀ γ : Γ, Tendsto (fun i ↦ u i γ) l (𝓝 (x γ)) := by
  let _ : MeasurableSpace Γ := ⊤
  let _ : IsKotheFunctionSpaceOn (@Measure.count Γ ⊤) E (fun y : E ↦ ⇑y) :=
    isKotheFunctionSpaceOnCount Γ E
  rw [tendsto_localMeasureTopOn_iff_tendstoInMeasure]
  refine ⟨fun h γ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_, fun h s hs hfin ↦ ?_⟩
  · have hsing : (Measure.count : Measure Γ) {γ} = 1 := @Measure.count_singleton' Γ ⊤ γ trivial
    refine ((tendstoInMeasure_iff_dist.mp (h {γ} trivial (hsing.symm ▸ ENNReal.one_lt_top))
      ε hε).eventually (Iio_mem_nhds zero_lt_one)).mono fun i hi ↦ by_contra fun hn ↦ hi.not_ge ?_
    rw [Measure.restrict_apply (by trivial)]
    exact hsing.symm.trans_le (measure_mono (Set.singleton_subset_iff.mpr ⟨not_lt.mp hn, rfl⟩))
  · have hs_fin : s.Finite := (Measure.count_apply_lt_top' hs).mp hfin
    refine tendstoInMeasure_iff_dist.mpr fun ε hε ↦ tendsto_nhds_of_eventually_eq ?_
    filter_upwards [(Filter.eventually_all_finset hs_fin.toFinset).mpr fun γ _ ↦
      Metric.tendsto_nhds.mp (h γ) ε hε] with i hi
    rw [Measure.restrict_apply (by trivial)]
    exact measure_mono_null (fun γ ⟨hge, hγs⟩ ↦
      (hi γ (hs_fin.mem_toFinset.mpr hγs)).not_ge hge) measure_empty

/-- Sequential convergence in counting-measure local convergence agrees with `pointwiseTop`. -/
theorem tendsto_localMeasureTopOn_count_iff_pointwiseTop {Γ E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [CoeFun E (fun _ ↦ Γ → ℝ)] [IsBanachSequenceSpace Γ E]
    {u : ℕ → E} {x : E} :
    @Tendsto ℕ E u atTop (@nhds E (@localMeasureTopOn Γ ⊤ (@Measure.count Γ ⊤) E _ _ _
      (fun y : E ↦ ⇑y) (isKotheFunctionSpaceOnCount Γ E)) x) ↔
        Tendsto u atTop (@nhds E (pointwiseTop Γ E) x) :=
  tendsto_localMeasureTopOn_count_iff_forall.trans tendsto_pointwiseTop_iff.symm

/-! ### 3. Direct-Sum Compatibility of Local Convergence in Measure (Lemma 5.b.2) -/

section DirectSumMeasureCompat

private lemma measurable_sigma {Γ : Type*} {Ω : Γ → Type*} [∀ γ, MeasurableSpace (Ω γ)]
    {β : Type*} [MeasurableSpace β] {f : (Σ γ, Ω γ) → β}
    (hf : ∀ γ, Measurable fun ω ↦ f ⟨γ, ω⟩) : Measurable f := fun _ hs ↦
  MeasurableSpace.measurableSet_iInf.mpr fun γ ↦ hf γ hs
private lemma kyFanEDist_restrict_image_sigmaMk {Γ : Type*} {Ω : Γ → Type*} [Countable Γ]
    [∀ γ, MeasurableSpace (Ω γ)] (μ : ∀ γ, Measure (Ω γ)) (γ₀ : Γ) {s : Set (Ω γ₀)}
    (hs : MeasurableSet s) {f g : (Σ γ, Ω γ) → ℝ}
    (hf : AEStronglyMeasurable f (disjointUnionMeasure μ))
    (hg : AEStronglyMeasurable g (disjointUnionMeasure μ)) :
    kyFanEDist ((disjointUnionMeasure μ).restrict (Sigma.mk γ₀ '' s)) f g =
      kyFanEDist ((μ γ₀).restrict s) (fun ω ↦ f ⟨γ₀, ω⟩) (fun ω ↦ g ⟨γ₀, ω⟩) := by
  let m := disjointUnionMeasure μ; let S := Sigma.mk γ₀ '' s
  let f' := hf.mk f; let g' := hg.mk g
  rw [kyFanEDist_congr_ae (ae_restrict_of_ae hf.ae_eq_mk) (ae_restrict_of_ae hg.ae_eq_mk),
    kyFanEDist_congr_ae (ae_restrict_of_ae ((ae_disjointUnion_iff μ).mp hf.ae_eq_mk γ₀))
      (ae_restrict_of_ae ((ae_disjointUnion_iff μ).mp hg.ae_eq_mk γ₀))]
  have hmeas_eq (ε : ℝ≥0∞) : (m.restrict S) {q | ε < edist (f' q) (g' q)} =
      ((μ γ₀).restrict s) {ω | ε < edist (f' ⟨γ₀, ω⟩) (g' ⟨γ₀, ω⟩)} := by
    have hE_m : MeasurableSet {q | ε < edist (f' q) (g' q)} := measurableSet_lt measurable_const
      (hf.stronglyMeasurable_mk.measurable.edist hg.stronglyMeasurable_mk.measurable)
    have hE'_m : MeasurableSet {ω | ε < edist (f' ⟨γ₀, ω⟩) (g' ⟨γ₀, ω⟩)} :=
      hE_m.preimage (measurableEmbedding_sigmaMk γ₀).measurable
    rw [Measure.restrict_apply hE_m, disjointUnionMeasure_apply μ (hE_m.inter
        ((measurableEmbedding_sigmaMk γ₀).measurableSet_image.mpr hs)),
      Measure.restrict_apply hE'_m, tsum_eq_single γ₀]
    · congr 1; ext ω; simp
    · intro γ hne; exact measure_mono_null (fun _ ⟨_, _, _, h⟩ ↦ hne (congrArg Sigma.fst h).symm)
        measure_empty
  change kyFanEDist (m.restrict S) f' g' =
    kyFanEDist ((μ γ₀).restrict s) (fun ω ↦ f' ⟨γ₀, ω⟩) (fun ω ↦ g' ⟨γ₀, ω⟩)
  rw [kyFanEDist_def, kyFanEDist_def]; simp_rw [hmeas_eq]
private lemma kyFanEDist_restrict_coordEmbed {Γ E : Type*} {Ω : Γ → Type*} {X : Γ → Type*}
    [Countable Γ] [∀ γ, MeasurableSpace (Ω γ)] (μ : ∀ γ, Measure (Ω γ))
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [CoeFun E (fun _ ↦ Γ → ℝ)]
    [IsBanachSequenceSpace Γ E] [∀ γ, NormedAddCommGroup (X γ)] [∀ γ, NormedSpace ℝ (X γ)]
    [∀ γ, CompleteSpace (X γ)] [∀ γ, CoeFun (X γ) (fun _ ↦ Ω γ → ℝ)]
    [∀ γ, IsKotheFunctionSpace (Ω γ) (μ γ) (X γ)] (γ₀ : Γ) {S : Set (Σ γ, Ω γ)}
    (hS : MeasurableSet S) (v w : X γ₀) :
    kyFanEDist ((disjointUnionMeasure μ).restrict S)
      (directSumEval (coordEmbed (E := E) (X := X) γ₀ v))
      (directSumEval (coordEmbed (E := E) (X := X) γ₀ w)) =
      kyFanEDist ((μ γ₀).restrict (Sigma.mk γ₀ ⁻¹' S)) (⇑v) (⇑w) := by
  classical
  let m := disjointUnionMeasure μ
  let hv := IsKotheFunctionSpace.aestronglyMeasurable (Ω := Ω γ₀) (μ := μ γ₀) v
  let hw := IsKotheFunctionSpace.aestronglyMeasurable (Ω := Ω γ₀) (μ := μ γ₀) w
  let fv := hv.mk (⇑v); let fw := hw.mk (⇑w)
  let F (f₀ : Ω γ₀ → ℝ) (q : Σ γ, Ω γ) : ℝ := if h : q.1 = γ₀ then f₀ (h ▸ q.2) else 0
  have hF_ae (z : X γ₀) : directSumEval (coordEmbed (E := E) (X := X) γ₀ z) =ᵐ[m]
      F ((IsKotheFunctionSpace.aestronglyMeasurable (Ω := Ω γ₀) (μ := μ γ₀) z).mk (⇑z)) :=
    (ae_disjointUnion_iff μ).mpr fun γ ↦ by
      by_cases h : γ = γ₀
      · subst h
        exact ((IsKotheFunctionSpace.aestronglyMeasurable (Ω := Ω γ)
          (μ := μ γ) z).ae_eq_mk).mono fun _ hω ↦ by
            simp [F, directSumEval_apply, coordEmbed_apply_self, hω]
      · exact (kotheFun_ae_zero (μ := μ γ) (fun x : X γ ↦ ⇑x)).mono fun _ hω ↦ by
          simp only [F, directSumEval_apply, coordEmbed_apply_ne _ h, hω, dite_eq_right h]; rfl
  rw [kyFanEDist_congr_ae (ae_restrict_of_ae (hF_ae v)) (ae_restrict_of_ae (hF_ae w)),
    kyFanEDist_congr_ae (ae_restrict_of_ae hv.ae_eq_mk) (ae_restrict_of_ae hw.ae_eq_mk)]
  have hmk_m {f₀ : Ω γ₀ → ℝ} (hf₀ : Measurable f₀) : Measurable (F f₀) := measurable_sigma fun γ ↦
    by by_cases h : γ = γ₀; · subst h; simpa [F] using hf₀
       · simp only [F, h, dite_false]; exact measurable_const
  have hmeas_eq (ε : ℝ≥0∞) : (m.restrict S) {q | ε < edist (F fv q) (F fw q)} =
      ((μ γ₀).restrict (Sigma.mk γ₀ ⁻¹' S)) {ω | ε < edist (fv ω) (fw ω)} := by
    have hE_m : MeasurableSet {q | ε < edist (F fv q) (F fw q)} := measurableSet_lt measurable_const
      ((hmk_m hv.stronglyMeasurable_mk.measurable).edist
        (hmk_m hw.stronglyMeasurable_mk.measurable))
    have hE'_m : MeasurableSet {ω | ε < edist (fv ω) (fw ω)} := measurableSet_lt measurable_const
      (hv.stronglyMeasurable_mk.measurable.edist hw.stronglyMeasurable_mk.measurable)
    rw [Measure.restrict_apply hE_m, disjointUnionMeasure_apply μ (hE_m.inter hS),
      Measure.restrict_apply hE'_m, tsum_eq_single γ₀]
    · simp [F, Set.preimage_inter]
    · intro γ hne; exact measure_mono_null (fun _ ⟨hgt, _⟩ ↦ by simp [F, hne] at hgt)
        measure_empty
  change kyFanEDist (m.restrict S) (F fv) (F fw) =
    kyFanEDist ((μ γ₀).restrict (Sigma.mk γ₀ ⁻¹' S)) fv fw
  rw [kyFanEDist_def, kyFanEDist_def]; simp_rw [hmeas_eq]

/-- **Lemma 5.b.2** (`main.tex` lines 2222--2267): the topology of local convergence in measure on
`(⨁ X_γ)_E` over `(Σ γ, Ω γ, disjointUnionMeasure μ)` is `⊕`-compatible with `pointwiseTop Γ E`
and `localMeasureTop (Ω γ) (μ γ) (X γ)`. -/
theorem isDirectSumCompatible_localMeasureTop {Γ E : Type*} {Ω : Γ → Type*} {X : Γ → Type*}
    [Countable Γ] [∀ γ, MeasurableSpace (Ω γ)] (μ : ∀ γ, Measure (Ω γ)) [∀ γ, SigmaFinite (μ γ)]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [CoeFun E (fun _ ↦ Γ → ℝ)]
    [IsBanachSequenceSpace Γ E] [∀ γ, NormedAddCommGroup (X γ)] [∀ γ, NormedSpace ℝ (X γ)]
    [∀ γ, CompleteSpace (X γ)] [∀ γ, CoeFun (X γ) (fun _ ↦ Ω γ → ℝ)]
    [∀ γ, IsKotheFunctionSpace (Ω γ) (μ γ) (X γ)] :
    IsDirectSumCompatible (pointwiseTop Γ E) (fun γ ↦ localMeasureTop (Ω γ) (μ γ) (X γ))
      (localMeasureTopOn (disjointUnionMeasure μ) (directSumEval (E := E) (X := X))) := by
  classical
  let m := disjointUnionMeasure μ
  refine isDirectSumCompatible_iff.mpr
    ⟨isLinearCoarserTopology_localMeasureTopOn (μ := m) (directSumEval (E := E) (X := X)),
     fun γ₀ ↦ isSeqContinuousWRT_iff.mpr fun xs x hxs ↦ ?_,
     fun γ₀ ↦ isSeqContinuousWRT_iff.mpr fun vs v hvs ↦ ?_,
     fun u hu ↦ isSeqContinuousWRT_iff.mpr fun a a₀ ha ↦ ?_⟩
  · rw [tendsto_localMeasureTopOn_iff_kyFanEDist] at hxs ⊢; intro s hs hfin
    refine (hxs _ ((measurableEmbedding_sigmaMk γ₀).measurableSet_image.mpr hs)
      ((disjointUnionMeasure_image_sigmaMk μ γ₀ hs).symm ▸ hfin)).congr fun i ↦ ?_
    simpa only [directSumEval_apply, coordProj_apply] using kyFanEDist_restrict_image_sigmaMk μ γ₀
      hs (IsKotheFunctionSpaceOn.aestronglyMeasurable (μ := m) (eval := directSumEval) (xs i))
      (IsKotheFunctionSpaceOn.aestronglyMeasurable (μ := m) (eval := directSumEval) x)
  · rw [tendsto_localMeasureTopOn_iff_kyFanEDist] at hvs ⊢; intro S hS hfin
    have hs_fin : μ γ₀ (Sigma.mk γ₀ ⁻¹' S) < ∞ := ((le_tsum (f := fun γ ↦
      μ γ (Sigma.mk γ ⁻¹' S)) γ₀).trans_eq (disjointUnionMeasure_apply μ hS).symm).trans_lt hfin
    exact (hvs _ ((measurableEmbedding_sigmaMk γ₀).measurable hS) hs_fin).congr fun i ↦
      (kyFanEDist_restrict_coordEmbed μ γ₀ hS (vs i) v).symm
  · rw [tendsto_localMeasureTopOn_iff_kyFanEDist]; intro F hF hF_fin
    rw [ENNReal.tendsto_atTop_zero]; intro ε hε
    obtain ⟨r, hr_pos, hr_le⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε :=
      if htop : ε = ∞ then ⟨1, zero_lt_one, htop ▸ le_top⟩
      else ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, (ENNReal.ofReal_toReal htop).le⟩
    have hmF_eq : ∑' γ, μ γ (Sigma.mk γ ⁻¹' F) = m F := (disjointUnionMeasure_apply μ hF).symm
    obtain ⟨Γ₀, hΓ₀⟩ := eventually_atTop.mp ((ENNReal.tendsto_tsum_compl_atTop_zero
      (hmF_eq.symm ▸ hF_fin.ne)).eventually (Iic_mem_nhds (ENNReal.half_pos hε.ne')))
    let u_mk (γ) : Ω γ → ℝ :=
      (IsKotheFunctionSpace.aestronglyMeasurable (Ω := Ω γ) (μ := μ γ) (u γ)).mk (u γ)
    have hM_ex (γ : Γ) : ∃ M : ℕ, 0 < M ∧ μ γ ({ω | (M : ℝ) < |u_mk γ ω|} ∩
        Sigma.mk γ ⁻¹' F) ≤ (ε / 2) / (Γ₀.card + 1 : ℕ) := by
      have hFγ_fin : μ γ (Sigma.mk γ ⁻¹' F) < ∞ := ((le_tsum (f := fun γ' ↦
        μ γ' (Sigma.mk γ' ⁻¹' F)) γ).trans_eq hmF_eq).trans_lt hF_fin
      let _ : IsFiniteMeasure ((μ γ).restrict (Sigma.mk γ ⁻¹' F)) :=
        isFiniteMeasure_restrict.mpr hFγ_fin.ne
      have hu_m : Measurable (u_mk γ) := (IsKotheFunctionSpace.aestronglyMeasurable
        (Ω := Ω γ) (μ := μ γ) (u γ)).stronglyMeasurable_mk.measurable
      obtain ⟨M, hMp, hMm⟩ := exists_nat_measure_gt_abs_le ((μ γ).restrict (Sigma.mk γ ⁻¹' F))
        hu_m (ENNReal.div_pos (ENNReal.half_pos hε.ne').ne' (ENNReal.natCast_ne_top _))
      have hset_m : MeasurableSet {ω | (M : ℝ) < |u_mk γ ω|} :=
        measurableSet_lt measurable_const (continuous_abs.measurable.comp hu_m)
      rw [Measure.restrict_apply hset_m] at hMm; exact ⟨M, hMp, hMm⟩
    choose Mγ _ hMγ_le using hM_ex; let M : ℕ := Γ₀.sup Mγ + 1
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((Filter.eventually_all_finset Γ₀).mpr fun γ _ ↦
      (Metric.tendsto_nhds.mp (tendsto_pointwiseTop_iff.mp ha γ) (r / (M : ℝ))
        (by positivity)).mono fun _ h ↦ Real.dist_eq _ _ ▸ h)
    refine ⟨N, fun n hn ↦ ?_⟩; let G (c : E) : (Σ γ, Ω γ) → ℝ := fun q ↦ c q.1 * u_mk q.1 q.2
    have hG_ae (c : E) : directSumEval (seqEmbed (E := E) u hu c) =ᵐ[m] G c :=
      (ae_disjointUnion_iff μ).mpr fun γ ↦ by
        filter_upwards [IsKotheFunctionSpace.coe_smul (c γ) (u γ),
          (IsKotheFunctionSpace.aestronglyMeasurable (Ω := Ω γ) (μ := μ γ) (u γ)).ae_eq_mk]
          with ω h1 h2; simpa [G, directSumEval_apply, seqEmbed_apply, h2] using h1
    have hG_m (c : E) : Measurable (G c) := measurable_sigma fun γ ↦ (measurable_const.mul
      (IsKotheFunctionSpace.aestronglyMeasurable (Ω := Ω γ) (μ := μ γ)
        (u γ)).stronglyMeasurable_mk.measurable : Measurable fun ω ↦ c γ * u_mk γ ω)
    rw [kyFanEDist_congr_ae (ae_restrict_of_ae (hG_ae (a n))) (ae_restrict_of_ae (hG_ae a₀)),
      kyFanEDist_le_iff]
    have hbad_m : MeasurableSet {q | ENNReal.ofReal r < edist (G (a n) q) (G a₀ q)} :=
      measurableSet_lt measurable_const ((hG_m (a n)).edist (hG_m a₀))
    refine ((measure_mono fun _ h ↦ hr_le.trans_lt h).trans_eq
      (Measure.restrict_apply hbad_m)).trans ?_
    rw [disjointUnionMeasure_apply μ (hbad_m.inter hF), ← sum_add_tsum_compl Γ₀]
    refine (add_le_add ?_ ((tsum_le_tsum fun γ ↦ measure_mono
      (Set.preimage_mono Set.inter_subset_right)).trans (hΓ₀ Γ₀ Subset.rfl))).trans_eq
      (ENNReal.add_halves ε)
    refine (Finset.sum_le_sum fun γ hγ ↦ (measure_mono ?_).trans (hMγ_le γ)).trans ?_
    · rintro ω ⟨(hgt : ENNReal.ofReal r < edist (G (a n) ⟨γ, ω⟩) (G a₀ ⟨γ, ω⟩)), hωF⟩
      refine ⟨by_contra fun hnot ↦ hgt.not_ge ?_, hωF⟩
      rw [Set.mem_ofPred_eq, not_lt] at hnot
      simp only [G, edist_dist, Real.dist_eq, ← sub_mul, abs_mul]
      exact ENNReal.ofReal_le_ofReal <| (mul_le_mul (hN n hn γ hγ).le
        (hnot.trans (Nat.cast_le.mpr ((Finset.le_sup hγ).trans (Nat.le_succ _))))
        (abs_nonneg _) (by positivity)).trans_eq
          (div_mul_cancel₀ r (Nat.cast_pos.mpr (Nat.succ_pos _)).ne')
    · rw [Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (mod_cast Nat.le_succ Γ₀.card) bot_le).trans
        ENNReal.mul_div_le

end DirectSumMeasureCompat

/-! ### 4. Failure of the Abstract Schur Property in Infinite Dimensions -/

/-- Every infinite-dimensional Banach function space `X` over a `σ`-finite measure space `(Ω, μ)`
fails the abstract Schur property wrt `localMeasureTop Ω μ X` (`main.tex` line 2286). -/
theorem not_hasAbstractSchur_localMeasureTop {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SigmaFinite μ] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [CoeFun X (fun _ ↦ Ω → ℝ)] [IsBanachFunctionSpace Ω μ X] (hinf : ¬ FiniteDimensional ℝ X) :
    ¬ HasAbstractSchur X (localMeasureTop Ω μ X) := by
  classical
  intro hSchur
  have hfrom_sets (B : ℕ → Set Ω) (hBm : ∀ n, MeasurableSet (B n)) (hBpos : ∀ n, 0 < μ (B n))
      (hBfin : ∀ n, μ (B n) < ∞) (hBtend : ∀ s : Set Ω, MeasurableSet s → μ s < ∞ →
        Tendsto (fun n ↦ μ (s ∩ B n)) atTop (𝓝 0)) : False := by
    choose e he using fun n ↦
      IsBanachFunctionSpace.mem_indicator_of_measure_lt_top (X := X) (B n) (hBm n) (hBfin n)
    have he_ne (n) : e n ≠ 0 := fun h0 ↦ (hBpos n).ne' <| measure_mono_null
      (fun _ hω ↦ by simp [hω]) (ae_iff.mp ((he n).symm.trans (h0 ▸
        kotheFun_ae_zero (μ := μ) (fun x : X ↦ ⇑x))))
    let w : ℕ → X := fun n ↦ ‖e n‖⁻¹ • e n
    have hw0 : Tendsto w atTop (@nhds X (localMeasureTop Ω μ X) 0) := by
      rw [tendsto_localMeasureTopOn_iff_kyFanEDist]; intro s hs hfin
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hBtend s hs hfin)
        (fun _ ↦ bot_le) fun n ↦ ?_
      have hw_ae : ⇑(w n) =ᵐ[μ] (B n).indicator fun _ ↦ ‖e n‖⁻¹ := by
        filter_upwards [IsKotheFunctionSpace.coe_smul ‖e n‖⁻¹ (e n), he n] with ω h1 h2
        rw [show ⇑(w n) ω = _ from h1, Pi.smul_apply, smul_eq_mul, h2]
        by_cases h : ω ∈ B n <;> simp [h]
      rw [kyFanEDist_congr_ae (ae_restrict_of_ae hw_ae)
        (ae_restrict_of_ae (kotheFun_ae_zero (μ := μ) (fun x : X ↦ ⇑x))), kyFanEDist_le_iff]
      refine (measure_mono ?_).trans_eq (by rw [Measure.restrict_apply (hBm n), Set.inter_comm])
      intro ω (hω : _ < edist ((B n).indicator (fun _ ↦ ‖e n‖⁻¹) ω) 0); by_contra hn
      rw [Set.indicator_of_notMem hn, edist_self] at hω; exact not_lt_zero hω
    have h0 := (let _ : TopologicalSpace X := UniformSpace.toTopologicalSpace
      (hasAbstractSchur_iff.mp hSchur hw0).norm)
    have hw1 (n) : ‖w n‖ = 1 := by simp [w, norm_smul, norm_ne_zero_iff.mpr (he_ne n)]
    simp only [hw1, norm_zero] at h0; exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)
  by_cases hatl : μ.atomlessPart ≠ 0
  · have h0 : μ.atomlessPart Set.univ ≠ 0 := by rwa [Ne, Measure.measure_univ_eq_zero]
    rw [Measure.atomlessPart_apply MeasurableSet.univ, Set.univ_inter,
      show μ.purelyAtomicSupportᶜ = ⋃ k, spanningSets μ k ∩ μ.purelyAtomicSupportᶜ from by
        rw [← Set.iUnion_inter, iUnion_spanningSets, Set.univ_inter]] at h0
    obtain ⟨k, hk_pos⟩ := exists_measure_pos_of_not_measure_iUnion_null h0
    let A₀ := spanningSets μ k ∩ μ.purelyAtomicSupportᶜ
    have hA₀_m : MeasurableSet A₀ :=
      (measurableSet_spanningSets μ k).inter (Measure.measurableSet_purelyAtomicSupport μ).compl
    have hA₀_fin : μ A₀ < ∞ :=
      (measure_mono Set.inter_subset_left).trans_lt (measure_spanningSets_lt_top μ k)
    choose B hBm hBA hB_eq using fun n : ℕ ↦ IsAtomless.exists_subset_measure_eq hA₀_m
      (mul_le_of_le_one_left (bot_le : 0 ≤ μ.atomlessPart A₀)
        (pow_le_one' (by norm_num : (2 : ℝ≥0∞)⁻¹ ≤ 1) n))
    have hB_meas (n) : μ (B n) = (2 : ℝ≥0∞)⁻¹ ^ n * μ A₀ := by
      have hA_eq : μ.atomlessPart A₀ = μ A₀ := by
        rw [Measure.atomlessPart_apply hA₀_m, Set.inter_eq_left.mpr Set.inter_subset_right]
      rw [← hA_eq, ← hB_eq n, Measure.atomlessPart_apply (hBm n),
        Set.inter_eq_left.mpr ((hBA n).trans Set.inter_subset_right)]
    refine hfrom_sets B hBm (fun n ↦ hB_meas n ▸ ENNReal.mul_pos
        (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)) hk_pos.ne')
      (fun n ↦ hB_meas n ▸ ENNReal.mul_lt_top (ENNReal.pow_lt_top (by simp)) hA₀_fin)
      fun s _ _ ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (zero_mul (μ A₀) ▸ ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
          (r := (2 : ℝ≥0∞)⁻¹) (by norm_num)) (.inr hA₀_fin.ne))
        (fun _ ↦ bot_le) fun n ↦ (measure_mono Set.inter_subset_right).trans_eq (hB_meas n)
  · rw [not_not] at hatl
    have hμ_pa : μ = μ.purelyAtomicPart := by
      conv_lhs => rw [← Measure.purelyAtomicPart_add_atomlessPart μ, hatl, add_zero]
    obtain ⟨A, hA_disj, hA_spec, hA_union⟩ := μ.exists_seq_atoms_purelyAtomicSupport
    by_cases hinf_at : ({n : ℕ | A n ≠ ∅}).Infinite
    · choose step hmem hge using fun N ↦ hinf_at.exists_gt N
      let φ : ℕ → ℕ := Nat.rec (step 0) fun _ prev ↦ step (prev + 1)
      have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
        Nat.lt_trans (Nat.lt_succ_self _) (hge (φ k + 1))
      have hAφ (k) : μ.IsAtom (A (φ k)) ∧ μ (A (φ k)) < ∞ := (hA_spec (φ k)).resolve_left <| by
        cases k with | zero => exact hmem 0 | succ k => exact hmem (φ k + 1)
      refine hfrom_sets (fun k ↦ A (φ k)) (fun k ↦ (hAφ k).1.measurableSet)
        (fun k ↦ (hAφ k).1.pos) (fun k ↦ (hAφ k).2)
        fun s hs hfin ↦ ENNReal.tendsto_atTop_zero_of_tsum_ne_top (ne_top_of_le_ne_top hfin.ne ?_)
      have hs_disj : Pairwise (Function.onFun Disjoint fun k ↦ s ∩ A (φ k)) := fun i j hij ↦
        (hA_disj (hφ_mono.injective.ne hij)).mono Set.inter_subset_right Set.inter_subset_right
      exact (measure_iUnion hs_disj fun k ↦ hs.inter (hAφ k).1.measurableSet) ▸
        measure_mono (Set.iUnion_subset fun _ ↦ Set.inter_subset_left)
    · rw [Set.not_infinite] at hinf_at; let F : Finset ℕ := hinf_at.toFinset
      have hA_at (n : F) : μ.IsAtom (A n.1) ∧ μ (A n.1) < ∞ :=
        (hA_spec n.1).resolve_left (hinf_at.mem_toFinset.mp n.2)
      let T : X →ₗ[ℝ] (F → ℝ) :=
        { toFun := fun f n ↦ ∫ ω in A n.1, f ω ∂μ
          map_add' := fun f g ↦ funext fun n ↦
            let ⟨_, _, hC⟩ := IsBanachFunctionSpace.exists_integral_indicator_mul_le (X := X)
              (A n.1) (hA_at n).1.measurableSet (hA_at n).2
            (integral_congr_ae (ae_restrict_of_ae (IsKotheFunctionSpace.coe_add f g))).trans
              (integral_add (hC f).1 (hC g).1)
          map_smul' := fun c f ↦ funext fun n ↦
            (integral_congr_ae (ae_restrict_of_ae (IsKotheFunctionSpace.coe_smul c f))).trans
              (integral_const_mul c _) }
      refine hinf (FiniteDimensional.of_injective T (LinearMap.ker_eq_bot.mp <|
        (Submodule.eq_bot_iff _).mpr fun f hf ↦ IsKotheFunctionSpace.ae_ext (Ω := Ω) (μ := μ)
          f 0 ?_))
      have h_ae_atom (n : ℕ) : (f : Ω → ℝ) =ᵐ[μ.restrict (A n)] 0 := by
        by_cases hn : n ∈ F
        · obtain ⟨c, hc⟩ := AEMeasurable.exists_ae_eq_const_restrict_of_atom
            (IsKotheFunctionSpace.aestronglyMeasurable (Ω := Ω) (μ := μ) f).aemeasurable.restrict
            (hA_at ⟨n, hn⟩).2.ne (hA_at ⟨n, hn⟩).1
          have hint : ∫ ω in A n, f ω ∂μ = 0 := congrFun hf ⟨n, hn⟩
          rw [integral_congr_ae hc, integral_const, smul_eq_mul, Measure.real_def,
            Measure.restrict_apply_univ] at hint
          exact hc.mono fun _ hω ↦ hω.trans ((mul_eq_zero.mp hint).resolve_left (ENNReal.toReal_pos
            (hA_at ⟨n, hn⟩).1.pos.ne' (hA_at ⟨n, hn⟩).2.ne).ne')
        · rw [(by_contra fun h ↦ hn (hinf_at.mem_toFinset.mpr h) : A n = ∅), Measure.restrict_empty]
          rfl
      let hm := IsKotheFunctionSpace.aestronglyMeasurable (Ω := Ω) (μ := μ) f; let g := hm.mk (⇑f)
      have hg0_m : MeasurableSet {ω | g ω ≠ 0} :=
        (measurableSet_eq_fun hm.stronglyMeasurable_mk.measurable measurable_const).compl
      have hnull_tot : μ {ω | g ω ≠ 0} = 0 := by
        rw [hμ_pa, Measure.purelyAtomicPart_apply hg0_m, hA_union, Set.inter_iUnion]
        refine measure_iUnion_null fun n ↦ ?_
        rw [← Measure.restrict_apply hg0_m]
        exact ae_iff.mp (EventuallyEq.trans (EventuallyEq.symm (ae_restrict_of_ae hm.ae_eq_mk))
          (h_ae_atom n))
      filter_upwards [hm.ae_eq_mk, ae_iff.mpr (by simpa [not_not] using hnull_tot),
        kotheFun_ae_zero (μ := μ) (fun x : X ↦ ⇑x)] with ω h1 h2 h3
      exact h1.trans (h2.trans h3.symm)

/-! ### 5. Main Theorem: Property `H(measure)` for Direct Sums (Theorem 5.b.3) and Witness -/

/-- **Theorem 5.b.3** (`THEOREM : H(measure)`, `main.tex` lines 2271--2316): under monotone
completeness of `E` and infinite-dimensionality of the Banach function spaces `X_γ`, the direct
sum `(⨁_{γ ∈ Γ} X_γ)_E` has `H(measure)` iff every `X_γ` has `H(measure)`, `E` has
`H(pointwise)`, and `E` is strictly monotone (`SM`). -/
theorem hasAbstractKadecKlee_directSumSeq_localMeasureTop_iff
    {Γ E : Type*} {Ω : Γ → Type*} {X : Γ → Type*}
    [Countable Γ] [∀ γ, MeasurableSpace (Ω γ)] {μ : ∀ γ, Measure (Ω γ)}
    [∀ γ, SigmaFinite (μ γ)]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [CoeFun E (fun _ ↦ Γ → ℝ)]
    [IsBanachSequenceSpace Γ E]
    [∀ γ, NormedAddCommGroup (X γ)] [∀ γ, NormedSpace ℝ (X γ)] [∀ γ, CompleteSpace (X γ)]
    [∀ γ, CoeFun (X γ) (fun _ ↦ Ω γ → ℝ)] [∀ γ, IsBanachFunctionSpace (Ω γ) (μ γ) (X γ)]
    (hinf : ∀ γ, ¬ FiniteDimensional ℝ (X γ)) (hMC : IsSeqMonotoneComplete Γ E) :
    HasAbstractKadecKlee (DirectSumSeq Γ E X)
      (localMeasureTopOn (disjointUnionMeasure μ) (directSumEval (E := E) (X := X))) ↔
      (∀ γ, HasAbstractKadecKlee (X γ) (localMeasureTop (Ω γ) (μ γ) (X γ))) ∧
        HasAbstractKadecKlee E (pointwiseTop Γ E) ∧ IsStrictlyMonotone Γ E := by
  have _ (γ) : Nontrivial (X γ) := not_subsingleton_iff_nontrivial.mp fun _ ↦
    hinf γ (Module.Finite.of_surjective (0 : (Fin 0 → ℝ) →ₗ[ℝ] X γ)
      fun _ ↦ ⟨0, Subsingleton.elim _ _⟩)
  have hCompat := isDirectSumCompatible_localMeasureTop (E := E) (X := X) μ
  have hτX (γ) := isLinearCoarserTopology_localMeasureTop (Ω γ) (μ γ) (X γ)
  refine ⟨fun hKK ↦ ?_, fun ⟨hKKX, hKKE, hSM⟩ ↦ ?_⟩
  · obtain ⟨⟨hKKX, hKKE⟩, hsplit⟩ := hereditary_of_hasAbstractKadecKlee hτX hCompat hKK
    exact ⟨hKKX, hKKE, isStrictlyMonotone_iff_forall.mpr fun γ ↦
      (hasSchurStrictMonotoneSplit_iff.mp hsplit γ).resolve_left
        (not_hasAbstractSchur_localMeasureTop (hinf γ))⟩
  · have hτE := isLinearCoarserTopology_pointwiseTop Γ E
    have hUB : IsUnitBallPointwiseSeqClosed Γ E := isUnitBallPointwiseSeqClosed_iff.mpr
      ⟨hasWeakFatou_iff_isSeqLowerSemicontinuous_pointwiseTop.mpr
        (isSeqLowerSemicontinuous_norm_of_hasAbstractKadecKlee hτE hKKE), hMC⟩
    have hA3 := (isSeqContinuousOnSphereWRT_normProfile_iff hτX hUB hCompat
      (agreesWithPointwiseOnNonnegSphere_of_hasAbstractKadecKlee_pointwiseTop hτE
        (fun _ _ h ↦ h) hKKE)
      (fun γ ↦ isSeqLowerSemicontinuous_norm_of_hasAbstractKadecKlee (hτX γ) (hKKX γ))).mpr
        (hasSchurStrictMonotoneSplit_iff.mpr fun γ ↦
          .inr (isStrictlyMonotone_iff_forall.mp hSM γ))
    exact hasAbstractKadecKlee_directSumSeq hτE hτX (isPreLebesgueTopology_pointwiseTop Γ E)
      hCompat hA3 hKKX hKKE

private lemma lp2_sum_sq_le (x : lp (fun _ : ℕ ↦ ℝ) 2) (s : Finset ℕ) :
    ∑ k ∈ s, ‖x k‖ ^ (2 : ℝ) ≤ ‖x‖ ^ (2 : ℝ) := by
  have h := (((lp.memℓp x).summable (by norm_num)).sum_le_tsum s fun _ _ ↦ by positivity).trans_eq
    (lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x).symm
  simpa [ENNReal.toReal_ofNat] using h
private lemma lp2_hasAbstractKadecKlee_pointwiseTop :
    HasAbstractKadecKlee (lp (fun _ : ℕ ↦ ℝ) 2) (pointwiseTop ℕ (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  refine hasAbstractKadecKlee_of_isLocallyUniformlyConvex
    (isLinearCoarserTopology_pointwiseTop ℕ _)
    (hasWeakFatou_iff_isSeqLowerSemicontinuous_pointwiseTop.mp
      (hasWeakFatou_iff_forall_norm_le.mpr fun u x C hpt hle ↦
        lp.norm_le_of_forall_sum_le (by norm_num) ((norm_nonneg (u 0)).trans (hle 0)) fun s ↦ by
          simp_rw [ENNReal.toReal_ofNat, Real.rpow_two]
          refine le_of_tendsto (tendsto_sum_finset s fun k _ ↦ (hpt k).norm.pow 2)
            (Eventually.of_forall fun n ↦ ?_)
          have h1 := lp2_sum_sq_le (u n) s; simp_rw [Real.rpow_two] at h1
          exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) (hle n) 2)))
private lemma lp2_isSeqMonotoneComplete : IsSeqMonotoneComplete ℕ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  rw [isSeqMonotoneComplete_iff]; intro u _ hu_mono hu_norm
  have hconv (k) : Tendsto (fun n ↦ u n k) atTop (𝓝 (⨆ n, u n k)) :=
    tendsto_atTop_ciSup (fun m n hmn ↦ seqLe_iff.mp (hu_mono m n hmn) k) ⟨1, by
      rintro _ ⟨n, rfl⟩; exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸
        lp.norm_apply_le_norm (p := 2) (by norm_num) (u n) k).trans (hu_norm n))⟩
  refine ⟨⟨fun k ↦ ⨆ n, u n k, memℓp_gen' (C := 1) fun s ↦ le_of_tendsto
    (tendsto_sum_finset s fun k _ ↦ ((hconv k).norm).rpow_const (by right; norm_num))
    (Eventually.of_forall fun n ↦ by
      simpa using (lp2_sum_sq_le (u n) s).trans
        (Real.rpow_le_rpow (norm_nonneg _) (hu_norm n) (by norm_num)))⟩, hconv⟩
private lemma not_finiteDimensional_lp2_Icc :
    ¬ FiniteDimensional ℝ (Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) := by
  let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have _ : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Icc]⟩
  let I : ℕ → Set ℝ := fun k ↦ Ioo ((2 : ℝ)⁻¹ ^ (k + 1)) ((2 : ℝ)⁻¹ ^ k)
  have hI_sub (k) : I k ⊆ Icc (0 : ℝ) 1 := fun _ ⟨h1, h2⟩ ↦
    ⟨(by positivity : (0 : ℝ) ≤ _).trans h1.le,
     h2.le.trans (pow_le_one₀ (by positivity) (by norm_num))⟩
  refine L2.not_finiteDimensional_of_pairwise_disjoint (fun _ ↦ measurableSet_Ioo)
    (fun k ↦ ne_of_gt <| by
      rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr (hI_sub k),
        Real.volume_Ioo, ENNReal.ofReal_pos]
      exact sub_pos.mpr (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num)
        (Nat.lt_succ_self k)))
    (fun k ↦ (measure_lt_top ν (I k)).ne) fun j k hne ↦ ?_
  wlog hjk : j < k generalizing j k
  · exact (this k j hne.symm (lt_of_le_of_ne (not_lt.mp hjk) hne.symm)).symm
  exact Set.disjoint_left.mpr fun _ ⟨hωj, _⟩ ⟨_, hωk⟩ ↦ (pow_le_pow_of_le_one (by norm_num)
    (by norm_num) hjk : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ (j + 1)).not_gt (hωj.trans hωk)

/-- Non-vacuity witness for **Theorem 5.b.3**: the `ℓ²`-direct sum of copies of `L²([0,1])`
satisfies all hypotheses of Theorem 5.b.3 and has `H(measure)`. -/
theorem witness_directSum_lp2_Icc_hasAbstractKadecKlee_localMeasureTop :
    HasAbstractKadecKlee
      (DirectSumSeq ℕ (lp (fun _ : ℕ ↦ ℝ) 2)
        (fun _ ↦ Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))))
      (localMeasureTopOn
        (disjointUnionMeasure (fun _ : ℕ ↦ volume.restrict (Icc (0 : ℝ) 1)))
        (directSumEval (E := lp (fun _ : ℕ ↦ ℝ) 2)
          (X := fun _ ↦ Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))))) := by
  let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have _ : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Icc]⟩
  refine (hasAbstractKadecKlee_directSumSeq_localMeasureTop_iff
    (μ := fun _ : ℕ ↦ ν) (fun _ ↦ not_finiteDimensional_lp2_Icc)
    lp2_isSeqMonotoneComplete).mpr ⟨fun _ ↦ ?_,
      lp2_hasAbstractKadecKlee_pointwiseTop, isStrictlyMonotone_lp ℕ (by norm_num)⟩
  have _ : UniformConvexSpace (Lp ℝ 2 ν) := Lp.uniformConvexSpace (by norm_num) (by norm_num)
  refine hasAbstractKadecKlee_of_isLocallyUniformlyConvex
    (isLinearCoarserTopology_localMeasureTop ℝ ν (Lp ℝ 2 ν)) ?_
  rw [isSeqLowerSemicontinuous_iff_eventually_lt]; intro u x hu c hc
  rcases lt_or_ge c 0 with hc_neg | hc_nn
  · exact Eventually.of_forall fun n ↦ hc_neg.trans_le (norm_nonneg (u n))
  · by_contra hnot; rw [Filter.not_eventually] at hnot
    obtain ⟨φ, hφ_mono, hφ_le⟩ := Filter.extraction_of_frequently_atTop hnot
    have htm := tendsto_localMeasureTopOn_iff_tendstoInMeasure.mp
      (hu.comp hφ_mono.tendsto_atTop) Set.univ MeasurableSet.univ (measure_lt_top ν Set.univ)
    rw [Measure.restrict_univ] at htm
    have hbd : ∀ᶠ k in atTop, eLpNorm (u (φ k) : ℝ → ℝ) 2 ν ≤ ENNReal.ofReal c :=
      Eventually.of_forall fun k ↦ by
        rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (u (φ k))), ← Lp.norm_def]
        exact ENNReal.ofReal_le_ofReal (not_lt.mp (hφ_le k))
    have hle := eLpNorm_le_of_tendstoInMeasure hbd htm (fun k ↦ Lp.aestronglyMeasurable (u (φ k)))
    exact hc.not_ge ((Lp.norm_def x).trans_le
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hc_nn)))

end Papers.arxiv_2411_09430
