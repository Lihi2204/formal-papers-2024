module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Luxembourg, Dor Tsur, Haim Permuter,
   "TREET: TRansfer Entropy Estimation via Transformers", arXiv:2402.06919 (v1),
   https://arxiv.org/abs/2402.06919. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See Papers/arxiv_2402_06919/README.md. -/

public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import Papers.arxiv_2402_06919.Optimization
public import Papers.arxiv_2402_06919.VariationalDuality
import PaperLib.Dynamics.Ergodic.SkewShiftMixing
import TauCeti.Probability.Independence.InfinitePi

/-! # Gaussian Channel Benchmarks, AWGN Capacity, Moving-Average Noise, and Threshold Switching

Formalizes Section V Gaussian benchmark processes and channel capacity identities of Omer
Luxembourg, Dor Tsur, and Haim Permuter (*TREET*, `arXiv:2402.06919v1`) under standard Lean axioms.

## Main declarations
* **Section V-B.1 (AWGN Capacity)**: `awgnChannelKernel`, `awgnCapacityFormula`,
  `channelMutualInfo_awgnChannelKernel_le`, `channelMutualInfo_gaussianReal_awgnChannelKernel`,
  `sSup_awgnChannel_eq_awgnCapacityFormula`, `awgn_iid_transferEntropyOrderReal_eq_capacity`.
* **Section V-B.2 & V-C (`GMA(k)` Channel)**: `gmaNoise`, `gmaOutput`, `gmaNoise_sub_eq_mul_lag`,
  `IsJointlyStationaryZ.gmaOutput`, `map_gmaNoise_infinitePi_eq_gaussianReal`.
* **Section V-A (Threshold-Switching Benchmark)**: `thresholdSwitchStep`, `thresholdSwitchMeasure`,
  `map_swap_gaussianReal_prod`, `map_orthogonalReflection_gaussianReal_prod`, `thresholdSwitchX`,
  `thresholdSwitchY`, `thresholdSwitchZ`, `thresholdSwitch_eq`, `map_thresholdSwitchXZ_eq_prod`,
  `iIndepFun_thresholdSwitchXZ`, `iIndepFun_thresholdSwitchX`, `iIndepFun_thresholdSwitchZ`,
  `iIndepFun_thresholdSwitch_X_Z`, `isJointMarkovOrder_thresholdSwitch_one`,
  `thresholdSwitch_transferEntropyOrderReal_eq_one`.

## Source correspondence
* `arXiv:2402.06919v1`: Sections V-A, V-B, and V-C.

## Formalization Notes
None. -/

@[expose] public section
namespace Papers.arxiv_2402_06919
open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal Topology
section Helpers
variable {Ω γ δ α β E : Type*} [MeasurableSpace Ω] [MeasurableSpace γ] [MeasurableSpace δ]
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace E]
private lemma nonempty_of_prob_local (μ : Measure E) [IsProbabilityMeasure μ] : Nonempty E := by
  by_contra! h; simpa [univ_eq_empty_iff.mpr h] using (measure_univ (μ := μ))
private lemma kernelCMI_condKernel_congr_local [StandardBorelSpace α] [StandardBorelSpace β]
    [Nonempty (α × β)] {ρ₁ ρ₂ : Measure (γ × (α × β))} [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
    (h : ρ₁ = ρ₂) : kernelCondMutualInfo ρ₁.fst ρ₁.condKernel =
      kernelCondMutualInfo ρ₂.fst ρ₂.condKernel := h ▸ rfl
private lemma map_prod_eq_compProd (μ : Measure α) [IsFiniteMeasure μ] (ν : Measure δ)
    [IsFiniteMeasure ν] {G : α × δ → β} (hG : Measurable G) (κ : Kernel α β) [IsFiniteKernel κ]
    (hκ : ∀ a : α, κ a = ν.map (fun d ↦ G (a, d))) :
    (μ.prod ν).map (fun p : α × δ ↦ (p.1, G p)) = μ ⊗ₘ κ := by
  have hm : Measurable (fun p : α × δ ↦ (p.1, G p)) := measurable_fst.prodMk hG
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [Measure.map_apply hm (hs.prod ht), Measure.compProd_apply_prod hs ht,
    Measure.prod_apply (hm (hs.prod ht)), ← lintegral_indicator hs]
  refine lintegral_congr fun a ↦ ?_; by_cases ha : a ∈ s
  · rw [Set.indicator_of_mem ha, hκ a,
      Measure.map_apply (by fun_prop : Measurable fun d ↦ G (a, d)) ht]; congr 1; ext d; simp [ha]
  · rw [Set.indicator_of_notMem ha, show Prod.mk a ⁻¹' _ = ∅ by ext d; simp [ha], measure_empty]
private lemma condMutualInfoRV_symm [StandardBorelSpace α] [StandardBorelSpace β]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    condMutualInfoRV X Y Z P = condMutualInfoRV Y X Z P := by
  obtain ⟨ω₀⟩ := nonempty_of_prob_local P; have : Nonempty α := ⟨X ω₀⟩; have : Nonempty β := ⟨Y ω₀⟩
  let hXa : AEMeasurable X P := hX.aemeasurable
  let hYa : AEMeasurable Y P := hY.aemeasurable; let hZa : AEMeasurable Z P := hZ.aemeasurable
  have _ := isProbabilityMeasure_jointLawZXY hXa hYa hZa
  have _ := isProbabilityMeasure_jointLawZXY hYa hXa hZa
  let μ₁ := reassocZXY (jointLawZXY X Y Z P); let κ₁ := μ₁.condKernel
  have _ : IsMarkovKernel (κ₁.map Prod.swap) := Kernel.IsMarkovKernel.map κ₁ measurable_swap
  have hμ₂ : reassocZXY (jointLawZXY Y X Z P) = μ₁.fst ⊗ₘ κ₁.map Prod.swap := by
    rw [Measure.compProd_map measurable_swap, μ₁.disintegrate κ₁,
      show μ₁ = reassocZXY (jointLawZXY X Y Z P) from rfl, reassocZXY_jointLawZXY hXa hYa hZa,
      reassocZXY_jointLawZXY hYa hXa hZa,
      Measure.map_map (measurable_id.prodMap measurable_swap) (hZ.prodMk (hX.prodMk hY))]; rfl
  rw [condMutualInfoRV_def, condMutualInfoMeasure_eq_kernelCondMutualInfo, kernelCondMutualInfo_def,
    condMutualInfoRV_def, condMutualInfoMeasure_eq_kernelCondMutualInfo,
    kernelCMI_condKernel_congr_local hμ₂, kernelCondMutualInfo_def, Measure.fst_compProd]
  refine (lintegral_congr fun z ↦ ?_).trans (lintegral_congr_ae
    ((condKernel_compProd μ₁.fst (κ₁.map Prod.swap)).mono fun _ hz ↦ congrArg mutualInfo hz)).symm
  rw [Kernel.map_apply _ measurable_swap, mutualInfo_swap]
private lemma condMutualInfoRV_eq_zero_of_indepFun_cond_comp [StandardBorelSpace α]
    [StandardBorelSpace β] {U : Ω → α} {Z : Ω → γ} {W : Ω → δ} {F : γ × δ → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : Measurable U) (hZ : Measurable Z) (hW : Measurable W)
    (hF : Measurable F) (hind : (fun ω ↦ (Z ω, U ω)) ⟂ᵢ[P] W) :
    condMutualInfoRV U (fun ω ↦ F (Z ω, W ω)) Z P = 0 := by
  obtain ⟨ω₀⟩ := nonempty_of_prob_local P; have : Nonempty α := ⟨U ω₀⟩
  let μZU := P.map fun ω ↦ (Z ω, U ω); let μW := P.map W
  have _ : IsProbabilityMeasure μZU := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 ‹_›
  have _ : IsProbabilityMeasure μW := (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).2 ‹_›
  let κY0 : Kernel γ β := (Kernel.id ×ₖ Kernel.const γ μW).map F
  have _ : IsMarkovKernel κY0 := Kernel.IsMarkovKernel.map _ hF
  let κY : Kernel (γ × α) β := κY0.comap Prod.fst measurable_fst
  have hG : Measurable (fun p : (γ × α) × δ ↦ F (p.1.1, p.2)) := by fun_prop
  have hlaw : jointLawZXY U (fun ω ↦ F (Z ω, W ω)) Z P = (μZU.fst ⊗ₘ μZU.condKernel) ⊗ₘ κY := by
    rw [μZU.disintegrate μZU.condKernel, ← map_prod_eq_compProd μZU μW hG κY fun p ↦ ?_,
      ← (indepFun_iff_map_prod_eq_prod_map_map (hZ.prodMk hU).aemeasurable hW.aemeasurable).1 hind,
      Measure.map_map (measurable_fst.prodMk hG) ((hZ.prodMk hU).prodMk hW), jointLawZXY_def]; · rfl
    ext t ht; rw [show κY p t = κY0 p.1 t from rfl, Kernel.map_apply' _ hF _ ht,
      Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.prod_apply (hF ht),
      lintegral_dirac' p.1 (measurable_measure_prodMk_left (hF ht)),
      Measure.map_apply (by fun_prop : Measurable fun d : δ ↦ F (p.1, d)) ht]; rfl
  rw [condMutualInfoRV_def, hlaw, condMutualInfoMeasure_compProd_eq_lintegral_mutualInfo]
  have hzero (z : γ) : mutualInfo ((μZU.condKernel ⊗ₖ κY) z) = 0 := by
    have hp : (μZU.condKernel ⊗ₖ κY) z = (μZU.condKernel z).prod (κY0 z) := (Measure.prod_eq
      fun s t hs ht ↦ by rw [Kernel.compProd_apply_prod hs ht]; simp [κY, mul_comm]).symm
    rw [hp]; exact mutualInfo_prod (μZU.condKernel z) (κY0 z)
  simp [hzero]
private lemma isJointMarkovOrder_of_indepFun_step [StandardBorelSpace α] [StandardBorelSpace β]
    {X : ℤ → Ω → α} {Y : ℤ → Ω → β} {P : Measure Ω} [IsProbabilityMeasure P] {l : ℕ}
    (hstat : IsJointlyStationaryZ X Y P) {W : Ω → δ} (hW : Measurable W)
    {F₁ : (Fin l → β) × δ → Fin (l + 1) → α} (hF₁ : Measurable F₁)
    {F₂ : (Fin l → β) × δ → β} (hF₂ : Measurable F₂)
    (hblk : processBlock X (l : ℤ) l = fun ω ↦ F₁ (processPastWindow Y (l : ℤ) l ω, W ω))
    (hYl : Y (l : ℤ) = fun ω ↦ F₂ (processPastWindow Y (l : ℤ) l ω, W ω))
    (hind : ∀ k : ℕ, (fun ω ↦ (processPastWindow Y (l : ℤ) l ω,
      (processPastWindow X 0 k ω, processPastWindow Y 0 k ω))) ⟂ᵢ[P] W) :
    IsJointMarkovOrder X Y P l := by
  have hX := hstat.measurable_left; have hY := hstat.measurable_right
  have hZ₀ := measurable_processPastWindow hY (l : ℤ) l
  refine (isJointMarkovOrder_def X Y P l).2 ⟨hstat, fun m _ ↦ ?_, fun m _ ↦ ?_⟩
  · rw [hYl]; exact condMutualInfoRV_eq_zero_of_indepFun_cond_comp
      (measurable_processPastWindow hY 0 (m - l)) hZ₀ hW hF₂
      ((hind (m - l)).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
        measurable_id)
  · let U := fun ω ↦ (processPastWindow X 0 (m - l) ω, processPastWindow Y 0 (m - l) ω)
    let A := fun ω ↦ F₁ (processPastWindow Y (l : ℤ) l ω, W ω)
    let B := fun ω ↦ F₂ (processPastWindow Y (l : ℤ) l ω, W ω)
    have hU := (measurable_processPastWindow hX 0 (m - l)).prodMk
      (measurable_processPastWindow hY 0 (m - l))
    have hA : Measurable A := hF₁.comp (hZ₀.prodMk hW)
    have hB : Measurable B := hF₂.comp (hZ₀.prodMk hW)
    have h0 := (condMutualInfoRV_symm (hA.prodMk hB) hU hZ₀).trans
      (condMutualInfoRV_eq_zero_of_indepFun_cond_comp hU hZ₀ hW (hF₁.prodMk hF₂) (hind (m - l)))
    rw [condMutualInfoRV_prod_left hA hB hU hZ₀] at h0; rw [hblk, hYl]
    exact (condMutualInfoRV_congr_equiv hU hB (hZ₀.prodMk hA) (.refl _) (.refl _) .prodComm).trans
      ((condMutualInfoRV_symm hU hB (hZ₀.prodMk hA)).trans
        (nonpos_iff_eq_zero.1 (h0 ▸ le_add_self)))
private lemma indepFun_le_gt_infinitePi (ν : Measure E) [IsProbabilityMeasure ν] (a : ℤ)
    {φS : (({s : ℤ | s ≤ a} : Set ℤ) → E) → α} {φT : (({s : ℤ | a < s} : Set ℤ) → E) → β}
    (hφS : Measurable φS) (hφT : Measurable φT) :
    (fun ω : ℤ → E ↦ φS (({s : ℤ | s ≤ a} : Set ℤ).domRestrict ω)) ⟂ᵢ[Measure.infinitePi
      fun _ : ℤ ↦ ν] (fun ω : ℤ → E ↦ φT (({s : ℤ | a < s} : Set ℤ).domRestrict ω)) :=
  (TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℤ ↦ ν)
    (Set.disjoint_left.2 fun _ (hs : _ ≤ a) (ht : a < _) ↦ not_lt.2 hs ht)).comp hφS hφT
private lemma isJointlyStationaryZ_infinitePi_of_comm (ν : Measure E) [IsProbabilityMeasure ν]
    {X : ℤ → (ℤ → E) → α} {Y : ℤ → (ℤ → E) → β} (hX : ∀ t : ℤ, Measurable (X t))
    (hY : ∀ t : ℤ, Measurable (Y t)) (hcomm : ∀ (s t : ℤ) (ω : ℤ → E),
      (X (t + s) ω, Y (t + s) ω) = (X t (coordShift (· + s) ω), Y t (coordShift (· + s) ω))) :
    IsJointlyStationaryZ X Y (Measure.infinitePi fun _ : ℤ ↦ ν) := by
  rw [isJointlyStationaryZ_def]; refine ⟨hX, hY, fun s ↦ ?_⟩
  let Φ : (ℤ → E) → (ℤ → α × β) := fun ω t ↦ (X t ω, Y t ω)
  rw [show (fun (ω : ℤ → E) (t : ℤ) ↦ (X (t + s) ω, Y (t + s) ω)) = Φ ∘ coordShift (· + s) from
      funext fun ω ↦ funext fun t ↦ hcomm s t ω,
    ← Measure.map_map (measurable_pi_iff.2 fun t ↦ (hX t).prodMk (hY t))
      (measurable_coordShift (· + s)),
    (MeasureTheory.measurePreserving_coordShift_infinitePi ν (add_left_injective s)).map_eq]
end Helpers
/-! ### Section V-B.1: AWGN Channel Capacity and Stationary Process TE / DI Rate -/
section AWGNChannel
/-- Additive white Gaussian noise (AWGN) Markov channel kernel `x ↦ gaussianReal x σSq`. -/
noncomputable def awgnChannelKernel (σSq : ℝ≥0) : Kernel ℝ ℝ :=
  ⟨fun x ↦ gaussianReal x σSq, measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)⟩
theorem awgnChannelKernel_def (σSq : ℝ≥0) : awgnChannelKernel σSq = ⟨fun x ↦ gaussianReal x σSq,
    measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)⟩ := rfl
@[simp, grind =] theorem awgnChannelKernel_apply (σSq : ℝ≥0) (x : ℝ) :
    awgnChannelKernel σSq x = gaussianReal x σSq := rfl
instance instIsMarkovKernelAwgnChannelKernel (σSq : ℝ≥0) : IsMarkovKernel (awgnChannelKernel σSq) :=
  ⟨fun x ↦ by rw [awgnChannelKernel_apply]; infer_instance⟩
/-- Joint input-output law `μ ⊗ₘ awgnChannelKernel σSq` via `(x, z) ↦ (x, x + z)`. -/
theorem compProd_awgnChannelKernel (μ : Measure ℝ) [IsFiniteMeasure μ] (σSq : ℝ≥0) :
    μ ⊗ₘ awgnChannelKernel σSq =
      (μ.prod (gaussianReal 0 σSq)).map (fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2)) :=
  (map_prod_eq_compProd μ (gaussianReal 0 σSq) (by fun_prop) (awgnChannelKernel σSq) fun x ↦ by
    simpa [awgnChannelKernel_apply, zero_add] using
      (gaussianReal_map_const_add (μ := 0) (v := σSq) x).symm).symm
/-- Output marginal of `awgnChannelKernel σSq` on `gaussianReal m P`. -/
theorem comp_awgnChannelKernel_gaussianReal (m : ℝ) (P σSq : ℝ≥0) :
    (awgnChannelKernel σSq) ∘ₘ gaussianReal m P = gaussianReal m (P + σSq) := by
  have hc : (awgnChannelKernel σSq) ∘ₘ gaussianReal m P =
      gaussianReal m P ∗ gaussianReal 0 σSq := by
    rw [← Measure.snd_compProd, compProd_awgnChannelKernel, Measure.snd,
      Measure.map_map measurable_snd (by fun_prop), Measure.conv]; rfl
  rw [hc, gaussianReal_conv_gaussianReal, add_zero]
/-- Closed-form Shannon capacity `(1/2) log(1 + P / σ²)` (in nats) of a scalar AWGN channel. -/
noncomputable def awgnCapacityFormula (P σSq : ℝ) : ℝ := 2⁻¹ * Real.log (1 + P / σSq)
theorem awgnCapacityFormula_def (P σSq : ℝ) :
    awgnCapacityFormula P σSq = 2⁻¹ * Real.log (1 + P / σSq) := rfl
@[simp, grind =] theorem awgnCapacityFormula_zero_left (σSq : ℝ) :
    awgnCapacityFormula 0 σSq = 0 := by simp [awgnCapacityFormula]
theorem awgnCapacityFormula_nonneg {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 ≤ σSq) :
    0 ≤ awgnCapacityFormula P σSq :=
  mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [div_nonneg hP hσ]))
private lemma lintegral_klDiv_awgnChannelKernel_gaussianReal {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hLp : MemLp id 2 μ) {σSq v₂ : ℝ≥0} (hσ : σSq ≠ 0) (hv₂ : v₂ ≠ 0) :
    ∫⁻ x, klDiv (awgnChannelKernel σSq x) (gaussianReal 0 v₂) ∂μ = ENNReal.ofReal
        (2⁻¹ * (Real.log ((v₂ : ℝ) / σSq) + ((σSq : ℝ) + ∫ x, x ^ 2 ∂μ) / v₂ - 1)) := by
  let c₀ : ℝ := 2⁻¹ * (Real.log ((v₂ : ℝ) / σSq) + (σSq : ℝ) / v₂ - 1)
  let c₁ : ℝ := (2 * (v₂ : ℝ))⁻¹; let g : ℝ → ℝ := fun x ↦ c₀ + c₁ * x ^ 2
  have hg (x : ℝ) : g x = 2⁻¹ * (Real.log ((v₂ : ℝ) / σSq) + ((σSq : ℝ) + x ^ 2) / v₂ - 1) := by
    dsimp [g, c₀, c₁]; ring
  have hg_nn : 0 ≤ᵐ[μ] g := Filter.Eventually.of_forall fun x ↦ by
    simpa [← hg x, sub_zero] using ENNReal.toReal_nonneg (a := klDiv (gaussianReal x σSq)
      (gaussianReal 0 v₂)) |>.trans_eq (toReal_klDiv_gaussianReal x 0 hσ hv₂)
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) μ := hLp.integrable_sq
  have hg_int : Integrable g μ := (integrable_const c₀).add (hsq.const_mul c₁)
  simp_rw [show ∀ x, klDiv (awgnChannelKernel σSq x) (gaussianReal 0 v₂) = ENNReal.ofReal (g x) from
    fun x ↦ by rw [awgnChannelKernel_apply, klDiv_gaussianReal x 0 hσ hv₂, sub_zero, ← hg]]
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn]; congr 1
  change ∫ x, (c₀ + c₁ * x ^ 2) ∂μ = _
  rw [integral_add (integrable_const c₀) (hsq.const_mul c₁), integral_const, integral_const_mul,
    probReal_univ, one_smul]; dsimp [c₀, c₁]; ring
private lemma integral_sq_gaussianReal_zero (P : ℝ≥0) : ∫ x, x ^ 2 ∂gaussianReal 0 P = P := by
  simpa [sub_zero, variance_id_gaussianReal, integral_id_gaussianReal] using
    integral_sub_sq_eq_variance_add_sq (P := gaussianReal 0 P) (memLp_id_gaussianReal 2) 0
/-- **AWGN capacity converse** under average power constraint `∫ x, x ^ 2 ∂μ ≤ P`. -/
theorem channelMutualInfo_awgnChannelKernel_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hLp : MemLp id 2 μ) {P : ℝ} (hP : 0 ≤ P) (hpow : ∫ x, x ^ 2 ∂μ ≤ P) {σSq : ℝ≥0}
    (hσ : σSq ≠ 0) :
    (channelMutualInfo μ (awgnChannelKernel σSq)).toReal ≤ awgnCapacityFormula P σSq := by
  let v₂ : ℝ≥0 := Real.toNNReal P + σSq
  have hσ_pos : (0 : ℝ) < σSq := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ)
  have hv₂_coe : (v₂ : ℝ) = P + σSq := by simp [v₂, Real.coe_toNNReal P hP]
  have hv₂_pos : 0 < P + (σSq : ℝ) := by linarith
  have hv₂ : v₂ ≠ 0 := NNReal.coe_ne_zero.mp (hv₂_coe ▸ hv₂_pos.ne')
  have hle_enn := (channelMutualInfo_le_lintegral_klDiv μ (awgnChannelKernel σSq)
    (gaussianReal 0 v₂)).trans_eq (lintegral_klDiv_awgnChannelKernel_gaussianReal hLp hσ hv₂)
  have hbound : 2⁻¹ * (Real.log ((v₂ : ℝ) / σSq) + ((σSq : ℝ) + ∫ x, x ^ 2 ∂μ) / v₂ - 1) ≤
      awgnCapacityFormula P σSq := by
    have : ((σSq : ℝ) + ∫ x, x ^ 2 ∂μ) / v₂ ≤ 1 := by rw [hv₂_coe, div_le_one hv₂_pos]; linarith
    rw [awgnCapacityFormula, ← show (v₂ : ℝ) / σSq = 1 + P / σSq by
      rw [hv₂_coe]; field_simp [hσ_pos.ne']; ring]; linarith
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle_enn.trans (ENNReal.ofReal_le_ofReal
    hbound))).trans_eq (ENNReal.toReal_ofReal (awgnCapacityFormula_nonneg hP hσ_pos.le))
/-- **Gaussian input achievability** across `awgnChannelKernel σSq`. -/
theorem channelMutualInfo_gaussianReal_awgnChannelKernel (P : ℝ≥0) {σSq : ℝ≥0} (hσ : σSq ≠ 0) :
    (channelMutualInfo (gaussianReal 0 P) (awgnChannelKernel σSq)).toReal =
      awgnCapacityFormula P σSq := by
  have hσ_pos : (0 : ℝ) < σSq := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hσ)
  have hv₂_pos : 0 < (P : ℝ) + σSq := by linarith [NNReal.coe_nonneg P]
  have hv₂ : P + σSq ≠ 0 := NNReal.coe_ne_zero.mp (by push_cast; exact hv₂_pos.ne')
  rw [channelMutualInfo_eq_lintegral_klDiv, comp_awgnChannelKernel_gaussianReal,
    lintegral_klDiv_awgnChannelKernel_gaussianReal (memLp_id_gaussianReal 2) hσ hv₂,
    integral_sq_gaussianReal_zero, ← ENNReal.toReal_ofReal (awgnCapacityFormula_nonneg
      P.coe_nonneg σSq.coe_nonneg)]; congr 2; rw [awgnCapacityFormula]; push_cast
  rw [show ((P : ℝ) + σSq) / σSq = 1 + (P : ℝ) / σSq by field_simp [hσ_pos.ne']; ring,
    show ((σSq : ℝ) + P) / (P + σSq) = 1 by field_simp [hv₂_pos.ne']; ring, add_sub_cancel_right]
/-- **Supremum AWGN capacity identity** over all probability laws `μ` with `∫ x, x ^ 2 ∂μ ≤ P`. -/
theorem sSup_awgnChannel_eq_awgnCapacityFormula {P : ℝ} (hP : 0 ≤ P) {σSq : ℝ≥0} (hσ : σSq ≠ 0) :
    sSup {r : ℝ | ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧
      ∫ x, x ^ 2 ∂μ ≤ P ∧ r = (channelMutualInfo μ (awgnChannelKernel σSq)).toReal} =
      awgnCapacityFormula P σSq := by
  let S : Set ℝ := {r : ℝ | ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧
    ∫ x, x ^ 2 ∂μ ≤ P ∧ r = (channelMutualInfo μ (awgnChannelKernel σSq)).toReal}
  have hub : ∀ r ∈ S, r ≤ awgnCapacityFormula P σSq := by
    rintro r ⟨μ, _, hLp, hpow, rfl⟩; exact channelMutualInfo_awgnChannelKernel_le hLp hP hpow hσ
  have hmem : awgnCapacityFormula P σSq ∈ S := ⟨gaussianReal 0 (Real.toNNReal P), inferInstance,
    memLp_id_gaussianReal 2, (integral_sq_gaussianReal_zero _).trans_le (Real.coe_toNNReal P hP).le,
    by rw [channelMutualInfo_gaussianReal_awgnChannelKernel _ hσ, Real.coe_toNNReal P hP]⟩
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨awgnCapacityFormula P σSq, hub⟩ hmem)
/-- **Memoryless AWGN stationary process transfer entropy and directed information rate**. -/
theorem awgn_iid_transferEntropyOrderReal_eq_capacity (P : ℝ≥0) {σSq : ℝ≥0} (hσ : σSq ≠ 0) :
    let Q := Measure.infinitePi fun _ : ℤ ↦ (gaussianReal 0 P).prod (gaussianReal 0 σSq)
    let X : ℤ → (ℤ → ℝ × ℝ) → ℝ := fun t ω ↦ (ω t).1
    let Z : ℤ → (ℤ → ℝ × ℝ) → ℝ := fun t ω ↦ (ω t).2
    let Y : ℤ → (ℤ → ℝ × ℝ) → ℝ := fun t ω ↦ X t ω + Z t ω
    IsJointMarkovOrder X Y Q 0 ∧
      (∀ l : ℕ, transferEntropyOrderReal X Y Q l = awgnCapacityFormula P σSq) ∧
      TendstoDirectedInfoRate X Y Q (awgnCapacityFormula P σSq) ∧
      directedInfoRate X Y Q = awgnCapacityFormula P σSq := by
  intro Q X Z Y; have hX : ∀ t : ℤ, Measurable (X t) := fun _ ↦ by fun_prop
  have hY : ∀ t : ℤ, Measurable (Y t) := fun _ ↦ by fun_prop
  have hstat : IsJointlyStationaryZ X Y Q :=
    isJointlyStationaryZ_infinitePi_of_comm _ hX hY fun _ _ _ ↦ by simp [X, Y, Z, coordShift_apply]
  have hind_past_zero (m : ℕ) : (fun ω : ℤ → ℝ × ℝ ↦ (processPastWindow Y 0 0 ω,
      (processPastWindow X 0 m ω, processPastWindow Y 0 m ω))) ⟂ᵢ[Q] (fun ω ↦ ω 0) := by
    have hi (i : Fin m) : 0 - (m : ℤ) + i.1 ∈ ({s : ℤ | s ≤ -1} : Set ℤ) := mem_ofPred.2 (by omega)
    let φ₁ : (({s : ℤ | s ≤ -1} : Set ℤ) → ℝ × ℝ) → (Fin 0 → ℝ) × ((Fin m → ℝ) × (Fin m → ℝ)) :=
      fun r ↦ (Fin.elim0, (fun i ↦ (r ⟨_, hi i⟩).1, fun i ↦ (r ⟨_, hi i⟩).1 + (r ⟨_, hi i⟩).2))
    have hφ₁ : Measurable φ₁ := (measurable_pi_iff.2 fun i ↦ Fin.elim0 i).prodMk
      ((measurable_pi_iff.2 fun _ ↦ by fun_prop).prodMk (measurable_pi_iff.2 fun _ ↦ by fun_prop))
    have heq₁ : (fun ω ↦ φ₁ (({s : ℤ | s ≤ -1} : Set ℤ).domRestrict ω)) = fun ω : ℤ → ℝ × ℝ ↦
        (processPastWindow Y 0 0 ω, (processPastWindow X 0 m ω, processPastWindow Y 0 m ω)) :=
      funext fun _ ↦ Prod.ext (funext fun i ↦ Fin.elim0 i) (Prod.ext rfl rfl)
    simpa only [heq₁, Set.domRestrict_apply] using indepFun_le_gt_infinitePi
      ((gaussianReal 0 P).prod (gaussianReal 0 σSq)) (-1) hφ₁
      (measurable_pi_apply ⟨0, mem_ofPred.2 (by decide)⟩)
  have hmarkov : IsJointMarkovOrder X Y Q 0 :=
    isJointMarkovOrder_of_indepFun_step hstat (measurable_pi_apply 0)
      (F₁ := fun p : (Fin 0 → ℝ) × (ℝ × ℝ) ↦ fun _ ↦ p.2.1) (F₂ := fun p ↦ p.2.1 + p.2.2)
      (measurable_pi_iff.2 fun _ ↦ by fun_prop) (by fun_prop)
      (by funext ω i; rw [Fin.eq_zero i]; simp [X]) rfl hind_past_zero
  have hmi0 : mutualInfoRV (X 0) (Y 0) Q =
      channelMutualInfo (gaussianReal 0 P) (awgnChannelKernel σSq) := by
    rw [mutualInfoRV_def, channelMutualInfo_def, compProd_awgnChannelKernel,
      show (gaussianReal 0 P).prod (gaussianReal 0 σSq) = Q.map (fun ω : ℤ → ℝ × ℝ ↦ ω 0) from
        (Measure.infinitePi_map_eval (μ := fun _ : ℤ ↦ _) 0).symm,
      Measure.map_map (by fun_prop : Measurable fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2))
        (measurable_pi_apply 0)]; rfl
  have hTE (l : ℕ) : transferEntropyOrderReal X Y Q l = awgnCapacityFormula P σSq := by
    rw [hmarkov.transferEntropyOrderReal_eq_of_le (Nat.zero_le l),
      transferEntropyOrderReal_eq_stationaryTransferEntropyReal,
      stationaryTransferEntropyReal_zero_zero_eq_mutualInfoRV (hX 0) (hY 0), hmi0,
      channelMutualInfo_gaussianReal_awgnChannelKernel P hσ]
  exact ⟨hmarkov, hTE, by rw [← hTE 0]; exact hmarkov.tendstoDirectedInfoRate,
    hmarkov.directedInfoRate_eq.trans (hTE 0)⟩
end AWGNChannel
/-! ### Section V-B.2 & Section V-C: Gaussian Moving-Average `GMA(k)` Noise Channel -/
section GMAChannel
variable {Ω : Type*}
/-- Moving-average noise process `Z_t = N_t + α * N_{t - k}` of lag `k : ℕ`. -/
def gmaNoise (α : ℝ) (N : ℤ → Ω → ℝ) (k : ℕ) (t : ℤ) (ω : Ω) : ℝ := N t ω + α * N (t - (k : ℤ)) ω
theorem gmaNoise_def (α : ℝ) (N : ℤ → Ω → ℝ) (k : ℕ) (t : ℤ) (ω : Ω) :
    gmaNoise α N k t ω = N t ω + α * N (t - (k : ℤ)) ω := rfl
@[simp, grind =] theorem gmaNoise_zero_coeff (N : ℤ → Ω → ℝ) (k : ℕ) (t : ℤ) (ω : Ω) :
    gmaNoise 0 N k t ω = N t ω := by simp [gmaNoise]
/-- Channel output `Y_t = X_t + gmaNoise α N k t` of a `GMA(k)` channel. -/
def gmaOutput (α : ℝ) (X N : ℤ → Ω → ℝ) (k : ℕ) (t : ℤ) (ω : Ω) : ℝ := X t ω + gmaNoise α N k t ω
theorem gmaOutput_def (α : ℝ) (X N : ℤ → Ω → ℝ) (k : ℕ) (t : ℤ) (ω : Ω) :
    gmaOutput α X N k t ω = X t ω + gmaNoise α N k t ω := rfl
@[simp, grind =] theorem gmaOutput_zero_coeff (X N : ℤ → Ω → ℝ) (k : ℕ) (t : ℤ) (ω : Ω) :
    gmaOutput 0 X N k t ω = X t ω + N t ω := by simp [gmaOutput]
/-- Exact lag-`k` sensitivity of `gmaNoise` when `N t ω₁ = N t ω₂`. -/
theorem gmaNoise_sub_eq_mul_lag (α : ℝ) (N : ℤ → Ω → ℝ) (k : ℕ) (t : ℤ) {ω₁ ω₂ : Ω}
    (hcurr : N t ω₁ = N t ω₂) : gmaNoise α N k t ω₁ - gmaNoise α N k t ω₂ =
      α * (N (t - (k : ℤ)) ω₁ - N (t - (k : ℤ)) ω₂) := by simp only [gmaNoise, hcurr]; ring
@[fun_prop] theorem measurable_gmaNoise [MeasurableSpace Ω] (α : ℝ) {N : ℤ → Ω → ℝ}
    (hN : ∀ s : ℤ, Measurable (N s)) (k : ℕ) (t : ℤ) : Measurable (gmaNoise α N k t) :=
  (hN t).add ((hN (t - (k : ℤ))).const_mul α)
@[fun_prop] theorem measurable_gmaOutput [MeasurableSpace Ω] (α : ℝ) {X N : ℤ → Ω → ℝ}
    (hX : ∀ s : ℤ, Measurable (X s)) (hN : ∀ s : ℤ, Measurable (N s)) (k : ℕ) (t : ℤ) :
    Measurable (gmaOutput α X N k t) := (hX t).add (measurable_gmaNoise α hN k t)
/-- Joint `ℤ`-stationarity of `(X, N)` implies that of `(X, gmaOutput α X N k)`. -/
theorem IsJointlyStationaryZ.gmaOutput [MeasurableSpace Ω] {X N : ℤ → Ω → ℝ} {P : Measure Ω}
    (h : IsJointlyStationaryZ X N P) (α : ℝ) (k : ℕ) :
    IsJointlyStationaryZ X (Papers.arxiv_2402_06919.gmaOutput α X N k) P := by
  rw [isJointlyStationaryZ_def]; refine ⟨h.measurable_left,
    measurable_gmaOutput α h.measurable_left h.measurable_right k, fun s ↦ ?_⟩
  let Ψ : (ℤ → ℝ × ℝ) → (ℤ → ℝ × ℝ) := fun traj t ↦
    ((traj t).1, (traj t).1 + ((traj t).2 + α * (traj (t - (k : ℤ))).2))
  have hΨ : Measurable Ψ := measurable_pi_iff.2 fun _ ↦ by fun_prop
  have hm (r : ℤ) : Measurable fun ω (t : ℤ) ↦ (X (t + r) ω, N (t + r) ω) :=
    measurable_pi_iff.2 fun t ↦ (h.measurable_left (t + r)).prodMk (h.measurable_right (t + r))
  have hcs (r : ℤ) : (Ψ ∘ fun ω (t : ℤ) ↦ (X (t + r) ω, N (t + r) ω)) = fun ω (t : ℤ) ↦
      (X (t + r) ω, Papers.arxiv_2402_06919.gmaOutput α X N k (t + r) ω) := by
    ext ω t <;>
      simp [Ψ, gmaOutput_def, gmaNoise_def, show t + r - (k : ℤ) = t - (k : ℤ) + r by ring]
  rw [← hcs s, ← Measure.map_map hΨ (hm s), h.map_shift s]
  simpa only [add_zero] using (Measure.map_map hΨ (hm 0)).trans (congrArg (P.map ·) (hcs 0))
/-- Joint `ℤ`-stationarity of `(X, gmaOutput α X N k)` under `Measure.infinitePi`. -/
theorem isJointlyStationaryZ_gmaOutput_infinitePi (μX μN : Measure ℝ) [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μN] (α : ℝ) (k : ℕ) :
    IsJointlyStationaryZ (fun (t : ℤ) (ω : ℤ → ℝ × ℝ) ↦ (ω t).1)
      (gmaOutput α (fun t ω ↦ (ω t).1) (fun t ω ↦ (ω t).2) k)
      (Measure.infinitePi fun _ : ℤ ↦ μX.prod μN) :=
  (isJointlyStationaryZ_infinitePi_of_comm (μX.prod μN) (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop)
    fun _ _ _ ↦ by simp [coordShift_apply]).gmaOutput α k
/-- **Gaussian marginal of `GMA(k)` noise** for delay `1 ≤ k`. -/
theorem map_gmaNoise_infinitePi_eq_gaussianReal (μX : Measure ℝ) [IsProbabilityMeasure μX]
    (σSq : ℝ≥0) (α : ℝ) {k : ℕ} (hk : 1 ≤ k) (t : ℤ) :
    (Measure.infinitePi fun _ : ℤ ↦ μX.prod (gaussianReal 0 σSq)).map
      (gmaNoise α (fun s (ω : ℤ → ℝ × ℝ) ↦ (ω s).2) k t) =
      gaussianReal 0 ((1 + NNReal.mk (α ^ 2) (sq_nonneg α)) * σSq) := by
  let Q := Measure.infinitePi fun _ : ℤ ↦ μX.prod (gaussianReal 0 σSq)
  let N : ℤ → (ℤ → ℝ × ℝ) → ℝ := fun s ω ↦ (ω s).2
  have hind_N : N t ⟂ᵢ[Q] (fun ω ↦ α * N (t - (k : ℤ)) ω) :=
    ((TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℤ ↦ μX.prod (gaussianReal 0 σSq))).indepFun (by omega : t ≠ t - (k : ℤ))).comp
      measurable_snd ((measurable_const_mul α).comp measurable_snd)
  have hN (s : ℤ) : HasLaw (N s) (gaussianReal 0 σSq) Q := ⟨by fun_prop, by
    have hs := congrArg Measure.snd
      (Measure.infinitePi_map_eval (μ := fun _ : ℤ ↦ μX.prod (gaussianReal 0 σSq)) s)
    rwa [Measure.snd_prod, Measure.snd, Measure.map_map measurable_snd (measurable_pi_apply s)]
      at hs⟩
  have hαN : HasLaw (fun ω ↦ α * N (t - (k : ℤ)) ω)
      (gaussianReal 0 (NNReal.mk (α ^ 2) (sq_nonneg α) * σSq)) Q := ⟨by fun_prop, by
    rw [show Q.map (fun ω ↦ α * N (t - (k : ℤ)) ω) = (Q.map (N (t - (k : ℤ)))).map (α * ·) by
        rw [Measure.map_map (measurable_const_mul α) (by fun_prop)]; rfl,
      (hN (t - (k : ℤ))).map_eq, gaussianReal_map_const_mul, mul_zero]⟩
  have hsum := gaussianReal_add_gaussianReal_of_indepFun hind_N (hN t) hαN
  rw [← show gmaNoise α N k t = N t + fun ω ↦ α * N (t - (k : ℤ)) ω from rfl] at hsum
  simpa only [add_zero, add_mul, one_mul] using hsum
end GMAChannel
/-! ### Section V-A: Threshold-Switching Gaussian Markov Benchmark -/
section ThresholdSwitchingBenchmark
/-- Single-step transition map of the threshold-switching Gaussian Markov benchmark. -/
noncomputable def thresholdSwitchStep (lam ρ yPrev xPrev zCurr : ℝ) : ℝ :=
  if yPrev < lam then zCurr else ρ * xPrev + Real.sqrt (1 - ρ ^ 2) * zCurr
theorem thresholdSwitchStep_def (lam ρ yPrev xPrev zCurr : ℝ) :
    thresholdSwitchStep lam ρ yPrev xPrev zCurr =
      if yPrev < lam then zCurr else ρ * xPrev + Real.sqrt (1 - ρ ^ 2) * zCurr := rfl
@[simp, grind =] theorem thresholdSwitchStep_zero_corr (lam yPrev xPrev zCurr : ℝ) :
    thresholdSwitchStep lam 0 yPrev xPrev zCurr = zCurr := by simp [thresholdSwitchStep]
@[fun_prop] theorem measurable_thresholdSwitchStep (lam ρ : ℝ) :
    Measurable fun p : ℝ × ℝ × ℝ ↦ thresholdSwitchStep lam ρ p.1 p.2.1 p.2.2 :=
  Measurable.ite (measurableSet_lt measurable_fst measurable_const) (by fun_prop) (by fun_prop)
/-- Swapping coordinates preserves `(gaussianReal 0 1).prod (gaussianReal 0 1)`. -/
theorem map_swap_gaussianReal_prod : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map Prod.swap =
    (gaussianReal 0 1).prod (gaussianReal 0 1) := Measure.prod_swap
/-- **2D standard Gaussian invariance under orthogonal reflections** (`a ^ 2 + b ^ 2 = 1`). -/
theorem map_orthogonalReflection_gaussianReal_prod {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ ↦ (a * p.1 + b * p.2, b * p.1 - a * p.2)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  let ofEuc : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun x ↦ (x 0, x 1)
  have hofEuc : Measurable ofEuc :=
    ((PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1)).measurable
  let rot : ℝ × ℝ → ℝ × ℝ := fun p ↦ (a * p.1 + b * p.2, b * p.1 - a * p.2)
  have hstd : (gaussianReal 0 1).prod (gaussianReal 0 1) = (multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ)).map ofEuc := by
    rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0,
      Measure.map_map hofEuc (WithLp.measurable_toLp 2 _)]
    refine Measure.prod_eq fun s t hs ht ↦ ?_
    rw [Measure.map_apply (hofEuc.comp (WithLp.measurable_toLp 2 _)) (hs.prod ht),
      show (ofEuc ∘ WithLp.toLp 2) ⁻¹' (s ×ˢ t) = Set.univ.pi fun i : Fin 2 ↦
        if i = 0 then s else t by ext f; simp [ofEuc, Fin.forall_fin_two],
      Measure.pi_pi, Fin.prod_univ_two]; simp
  let L : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then b else -a)
  have hLLT : L * (1 : Matrix (Fin 2) (Fin 2) ℝ) * L.transpose = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [L, Matrix.mul_apply, Fin.sum_univ_two] <;>
      linarith
  have haff := TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one L 0
  simp only [map_zero, add_zero, hLLT] at haff
  have hLx (x : EuclideanSpace ℝ (Fin 2)) : L.toEuclideanLin x =
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then a * x 0 + b * x 1 else b * x 0 - a * x 1) := by
    ext i; fin_cases i <;> simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hL : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ L.toEuclideanLin x) :=
    L.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  rw [hstd, Measure.map_map (by fun_prop : Measurable rot) hofEuc,
    show rot ∘ ofEuc = ofEuc ∘ (fun x ↦ L.toEuclideanLin x) by ext x <;> simp [rot, ofEuc, hLx],
    ← Measure.map_map hofEuc hL, haff]
/-- Canonical bi-infinite standard Gaussian product measure on `ℤ → ℝ × ℝ`. -/
noncomputable def thresholdSwitchMeasure : Measure (ℤ → ℝ × ℝ) :=
  Measure.infinitePi fun _ : ℤ ↦ (gaussianReal 0 1).prod (gaussianReal 0 1)
theorem thresholdSwitchMeasure_def : thresholdSwitchMeasure =
    Measure.infinitePi fun _ : ℤ ↦ (gaussianReal 0 1).prod (gaussianReal 0 1) := rfl
instance instIsProbabilityMeasureThresholdSwitchMeasure :
    IsProbabilityMeasure thresholdSwitchMeasure := by
  rw [thresholdSwitchMeasure_def]; infer_instance
/-- Target process `Y_t(ω) = (ω_t)_1` of the threshold-switching benchmark. -/
def thresholdSwitchY (t : ℤ) (ω : ℤ → ℝ × ℝ) : ℝ := (ω t).1
theorem thresholdSwitchY_def (t : ℤ) (ω : ℤ → ℝ × ℝ) : thresholdSwitchY t ω = (ω t).1 := rfl
/-- Source process `X_t(ω)` in the orthogonal-reflection stationary realization. -/
noncomputable def thresholdSwitchX (lam ρ : ℝ) (t : ℤ) (ω : ℤ → ℝ × ℝ) : ℝ :=
  if (ω t).1 < lam then (ω (t + 1)).2 else ρ * (ω (t + 1)).1 + Real.sqrt (1 - ρ ^ 2) * (ω (t + 1)).2
theorem thresholdSwitchX_def (lam ρ : ℝ) (t : ℤ) (ω : ℤ → ℝ × ℝ) :
    thresholdSwitchX lam ρ t ω = if (ω t).1 < lam then (ω (t + 1)).2
      else ρ * (ω (t + 1)).1 + Real.sqrt (1 - ρ ^ 2) * (ω (t + 1)).2 := rfl
/-- Innovation process `Z_t(ω)` in the orthogonal-reflection stationary realization. -/
noncomputable def thresholdSwitchZ (lam ρ : ℝ) (t : ℤ) (ω : ℤ → ℝ × ℝ) : ℝ :=
  if (ω (t - 1)).1 < lam then (ω t).1 else Real.sqrt (1 - ρ ^ 2) * (ω t).1 - ρ * (ω t).2
theorem thresholdSwitchZ_def (lam ρ : ℝ) (t : ℤ) (ω : ℤ → ℝ × ℝ) :
    thresholdSwitchZ lam ρ t ω = if (ω (t - 1)).1 < lam then (ω t).1
      else Real.sqrt (1 - ρ ^ 2) * (ω t).1 - ρ * (ω t).2 := rfl
private noncomputable def switchXPair (lam ρ : ℝ) (p : ℝ × (ℝ × ℝ)) : ℝ :=
  if p.1 < lam then p.2.2 else ρ * p.2.1 + Real.sqrt (1 - ρ ^ 2) * p.2.2
private lemma measurable_switchXPair (lam ρ : ℝ) : Measurable (switchXPair lam ρ) :=
  Measurable.ite (measurableSet_lt measurable_fst measurable_const) (by fun_prop) (by fun_prop)
@[fun_prop] theorem measurable_thresholdSwitchY (t : ℤ) : Measurable (thresholdSwitchY t) :=
  measurable_fst.comp (measurable_pi_apply t)
@[fun_prop] theorem measurable_thresholdSwitchX (lam ρ : ℝ) (t : ℤ) :
    Measurable (thresholdSwitchX lam ρ t) := (measurable_switchXPair lam ρ).comp
  ((measurable_fst.comp (measurable_pi_apply t)).prodMk (measurable_pi_apply (t + 1)))
@[fun_prop] theorem measurable_thresholdSwitchZ (lam ρ : ℝ) (t : ℤ) :
    Measurable (thresholdSwitchZ lam ρ t) :=
  Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop) (by fun_prop)
/-- **Exact pointwise threshold-switching recursion** for `ρ ∈ Set.Icc 0 1`. -/
theorem thresholdSwitch_eq (lam : ℝ) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (t : ℤ)
    (ω : ℤ → ℝ × ℝ) : thresholdSwitchY t ω = thresholdSwitchStep lam ρ (thresholdSwitchY (t - 1) ω)
      (thresholdSwitchX lam ρ (t - 1) ω) (thresholdSwitchZ lam ρ t ω) := by
  let sρ := Real.sqrt (1 - ρ ^ 2)
  have hsq : sρ ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by nlinarith [hρ.1, hρ.2])
  rw [thresholdSwitchY_def, thresholdSwitchY_def, thresholdSwitchStep_def, thresholdSwitchX_def,
    thresholdSwitchZ_def, sub_add_cancel]; split_ifs; · rfl
  calc (ω t).1 = (ρ ^ 2 + sρ ^ 2) * (ω t).1 := by rw [hsq]; ring
    _ = ρ * (ρ * (ω t).1 + sρ * (ω t).2) + sρ * (sρ * (ω t).1 - ρ * (ω t).2) := by ring
private abbrev pastAt (t : ℤ) : Set ℤ := {s : ℤ | s ≤ t - 1}
private lemma measurable_domRestrict_pastAt (t : ℤ) :
    Measurable ((pastAt t).domRestrict : (ℤ → ℝ × ℝ) → pastAt t → ℝ × ℝ) :=
  measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1
private lemma map_past_thresholdSwitchXZ_eq_prod (lam : ℝ) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (t : ℤ) : thresholdSwitchMeasure.map (fun ω ↦ ((pastAt t).domRestrict ω,
      (thresholdSwitchX lam ρ (t - 1) ω, thresholdSwitchZ lam ρ t ω))) =
      (thresholdSwitchMeasure.map (pastAt t).domRestrict).prod
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let ν₂ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1); let sρ := sqrt (1 - ρ ^ 2)
  have hortho : ρ ^ 2 + sρ ^ 2 = 1 := by dsimp [sρ]; rw [sq_sqrt (by nlinarith [hρ.1, hρ.2])]; ring
  let rot : ℝ × ℝ → ℝ × ℝ := fun p ↦ (ρ * p.1 + sρ * p.2, sρ * p.1 - ρ * p.2)
  have hdom := measurable_domRestrict_pastAt t
  have hind : (pastAt t).domRestrict ⟂ᵢ[thresholdSwitchMeasure] (fun ω : ℤ → ℝ × ℝ ↦ ω t) := by
    rw [thresholdSwitchMeasure_def]; simpa only [id_eq, Set.domRestrict_apply] using
      indepFun_le_gt_infinitePi ν₂ (t - 1) measurable_id (measurable_pi_apply ⟨t, by simp⟩)
  have hbase_prod : thresholdSwitchMeasure.map (fun ω ↦ ((pastAt t).domRestrict ω, ω t)) =
      (thresholdSwitchMeasure.map (pastAt t).domRestrict).prod ν₂ := by
    rw [← show thresholdSwitchMeasure.map (fun ω : ℤ → ℝ × ℝ ↦ ω t) = ν₂ by
      rw [thresholdSwitchMeasure_def]; exact Measure.infinitePi_map_eval (μ := fun _ : ℤ ↦ ν₂) t]
    exact (indepFun_iff_map_prod_eq_prod_map_map hdom.aemeasurable
      (measurable_pi_apply t).aemeasurable).1 hind
  let idx : pastAt t := ⟨t - 1, by simp⟩
  let G : (pastAt t → ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ := fun vw ↦
    if (vw.1 idx).1 < lam then Prod.swap vw.2 else rot vw.2
  have hG : Measurable G := Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
    (measurable_swap.comp measurable_snd) ((by fun_prop : Measurable rot).comp measurable_snd)
  have hcomp : ((fun vw ↦ (vw.1, G vw)) ∘ fun ω : ℤ → ℝ × ℝ ↦ ((pastAt t).domRestrict ω, ω t)) =
      fun ω ↦ ((pastAt t).domRestrict ω, (thresholdSwitchX lam ρ (t - 1) ω,
        thresholdSwitchZ lam ρ t ω)) := by
    funext ω; refine Prod.ext rfl ?_
    simp only [G, Function.comp_apply, Set.domRestrict_apply, idx, thresholdSwitchX_def,
      sub_add_cancel, thresholdSwitchZ_def]
    by_cases hlt : (ω (t - 1)).1 < lam <;> simp [hlt, rot, sρ, Prod.swap]
  have _ : IsProbabilityMeasure (thresholdSwitchMeasure.map (pastAt t).domRestrict) :=
    (Measure.isProbabilityMeasure_map_iff hdom.aemeasurable).2 inferInstance
  rw [← hcomp, ← Measure.map_map (measurable_fst.prodMk hG)
    (hdom.prodMk (measurable_pi_apply t)), hbase_prod,
    map_prod_eq_compProd _ ν₂ hG (Kernel.const _ ν₂) fun v ↦ ?_, Measure.compProd_const]
  rw [Kernel.const_apply]; dsimp only [G]; split_ifs; · exact map_swap_gaussianReal_prod.symm
  exact (map_orthogonalReflection_gaussianReal_prod hortho).symm
/-- **Joint innovation law** of `(X (t - 1), Z t)` under `thresholdSwitchMeasure`. -/
theorem map_thresholdSwitchXZ_eq_prod (lam : ℝ) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (t : ℤ) :
    thresholdSwitchMeasure.map
        (fun ω ↦ (thresholdSwitchX lam ρ (t - 1) ω, thresholdSwitchZ lam ρ t ω)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  have hdom := measurable_domRestrict_pastAt t
  have _ : IsProbabilityMeasure (thresholdSwitchMeasure.map (pastAt t).domRestrict) :=
    (Measure.isProbabilityMeasure_map_iff hdom.aemeasurable).2 inferInstance
  have hsnd := congrArg Measure.snd (map_past_thresholdSwitchXZ_eq_prod lam hρ t)
  rwa [Measure.snd_prod, Measure.snd, Measure.map_map measurable_snd
    (hdom.prodMk (by fun_prop))] at hsnd
/-- **Independence of `(X (t - 1), Z t)` from `(Y s)_{s ≤ t - 1}`**. -/
theorem indepFun_pastY_thresholdSwitchXZ (lam : ℝ) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (t : ℤ) :
    (fun ω (s : {r : ℤ // r ≤ t - 1}) ↦ thresholdSwitchY s.1 ω) ⟂ᵢ[thresholdSwitchMeasure]
      (fun ω ↦ (thresholdSwitchX lam ρ (t - 1) ω, thresholdSwitchZ lam ρ t ω)) := by
  have hind_dom : (pastAt t).domRestrict ⟂ᵢ[thresholdSwitchMeasure]
      (fun ω ↦ (thresholdSwitchX lam ρ (t - 1) ω, thresholdSwitchZ lam ρ t ω)) := by
    refine (indepFun_iff_map_prod_eq_prod_map_map (measurable_domRestrict_pastAt t).aemeasurable
      (by fun_prop)).2 ?_
    rw [map_thresholdSwitchXZ_eq_prod lam hρ t]; exact map_past_thresholdSwitchXZ_eq_prod lam hρ t
  simpa only [Function.comp_def, Set.domRestrict_apply, id_eq, ← thresholdSwitchY_def] using
    hind_dom.comp (φ := fun (v : pastAt t → ℝ × ℝ) (s : {r : ℤ // r ≤ t - 1}) ↦ (v s).1)
      (measurable_pi_iff.2 fun s ↦ measurable_fst.comp (measurable_pi_apply s)) measurable_id
/-- Marginal standard normal law `gaussianReal 0 1` of `thresholdSwitchX lam ρ t`. -/
theorem map_thresholdSwitchX_eq_gaussianReal (lam : ℝ) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (t : ℤ) : thresholdSwitchMeasure.map (thresholdSwitchX lam ρ t) = gaussianReal 0 1 := by
  have h := congrArg Measure.fst (map_thresholdSwitchXZ_eq_prod lam hρ (t + 1))
  rwa [add_sub_cancel_right, Measure.fst_prod, Measure.fst,
    Measure.map_map measurable_fst (by fun_prop)] at h
/-- Marginal standard normal law `gaussianReal 0 1` of `thresholdSwitchZ lam ρ t`. -/
theorem map_thresholdSwitchZ_eq_gaussianReal (lam : ℝ) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (t : ℤ) : thresholdSwitchMeasure.map (thresholdSwitchZ lam ρ t) = gaussianReal 0 1 := by
  have h := congrArg Measure.snd (map_thresholdSwitchXZ_eq_prod lam hρ t)
  rwa [Measure.snd_prod, Measure.snd, Measure.map_map measurable_snd (by fun_prop)] at h
/-- Marginal standard normal law `gaussianReal 0 1` of `thresholdSwitchY t`. -/
theorem map_thresholdSwitchY_eq_gaussianReal (t : ℤ) :
    thresholdSwitchMeasure.map (thresholdSwitchY t) = gaussianReal 0 1 := by
  have h := congrArg Measure.fst (Measure.infinitePi_map_eval
    (μ := fun _ : ℤ ↦ (gaussianReal 0 1).prod (gaussianReal 0 1)) t)
  rwa [Measure.fst_prod, Measure.fst, Measure.map_map measurable_fst (measurable_pi_apply t)] at h
/-- **Mutual independence of the bi-infinite innovation pairs**
`t ↦ (thresholdSwitchX lam ρ (t - 1), thresholdSwitchZ lam ρ t)` under `thresholdSwitchMeasure`,
establishing that `{(X_{t - 1}, Z_t)}_{t ∈ ℤ}` is genuinely i.i.d. `N(0, 1) × N(0, 1)`. -/
theorem iIndepFun_thresholdSwitchXZ (lam : ℝ) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    iIndepFun (fun (t : ℤ) ω ↦ (thresholdSwitchX lam ρ (t - 1) ω, thresholdSwitchZ lam ρ t ω))
      thresholdSwitchMeasure := by
  classical
  let f : ℤ → (ℤ → ℝ × ℝ) → ℝ × ℝ :=
    fun t ω ↦ (thresholdSwitchX lam ρ (t - 1) ω, thresholdSwitchZ lam ρ t ω)
  have hf_meas : ∀ t : ℤ, Measurable (f t) := fun t ↦
    (measurable_thresholdSwitchX lam ρ (t - 1)).prodMk (measurable_thresholdSwitchZ lam ρ t)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    intro sets hsets
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp
    · let m : ℤ := S.max' hSne
      have hmS : m ∈ S := Finset.max'_mem S hSne
      let S' : Finset ℤ := S.erase m
      have hS'_card : S'.card < k := by rw [← hcard]; exact Finset.card_erase_lt_of_mem hmS
      have hS_eq : insert m S' = S := Finset.insert_erase hmS
      have hm_not : m ∉ S' := Finset.notMem_erase m S
      have hle_past : ∀ t ∈ S', t ≤ m - 1 ∧ t - 1 ≤ m - 1 := fun t ht ↦ by
        have hlt : t < m := lt_of_le_of_ne (Finset.le_max' S t (Finset.mem_of_mem_erase ht))
          (Finset.ne_of_mem_erase ht)
        omega
      let gPast : ℤ → (pastAt m → ℝ × ℝ) → ℝ × ℝ := fun t v ↦
        if ht : t ∈ S' then
          (switchXPair lam ρ ((v ⟨t - 1, (hle_past t ht).2⟩).1, v ⟨t, (hle_past t ht).1⟩),
            if (v ⟨t - 1, (hle_past t ht).2⟩).1 < lam then (v ⟨t, (hle_past t ht).1⟩).1
            else Real.sqrt (1 - ρ ^ 2) * (v ⟨t, (hle_past t ht).1⟩).1 -
              ρ * (v ⟨t, (hle_past t ht).1⟩).2)
        else (0, 0)
      let B : Set (pastAt m → ℝ × ℝ) := ⋂ t ∈ S', gPast t ⁻¹' sets t
      have hB_meas : MeasurableSet B := by
        refine MeasurableSet.biInter (Finset.countable_toSet S') fun t ht ↦ ?_
        have hgt : Measurable (gPast t) := by
          simp only [gPast, ht, ↓reduceDIte]
          have h1 : Measurable fun v : pastAt m → ℝ × ℝ ↦
              switchXPair lam ρ ((v ⟨t - 1, (hle_past t ht).2⟩).1, v ⟨t, (hle_past t ht).1⟩) :=
            (measurable_switchXPair lam ρ).comp (by fun_prop)
          have h2 : Measurable fun v : pastAt m → ℝ × ℝ ↦
              if (v ⟨t - 1, (hle_past t ht).2⟩).1 < lam then (v ⟨t, (hle_past t ht).1⟩).1
              else Real.sqrt (1 - ρ ^ 2) * (v ⟨t, (hle_past t ht).1⟩).1 -
                ρ * (v ⟨t, (hle_past t ht).1⟩).2 :=
            Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
              (by fun_prop) (by fun_prop)
          exact h1.prodMk h2
        exact hgt (hsets t (Finset.mem_of_mem_erase ht))
      have hpreB : (pastAt m).domRestrict ⁻¹' B = ⋂ t ∈ S', f t ⁻¹' sets t := by
        ext ω; simp only [Set.mem_preimage, B, Set.mem_iInter, f]
        refine forall₂_congr fun t ht ↦ ?_
        simp only [gPast, ht, ↓reduceDIte, Set.domRestrict_apply,
          thresholdSwitchX_def, sub_add_cancel, switchXPair, thresholdSwitchZ_def]
        exact Iff.rfl
      have hind_m : (pastAt m).domRestrict ⟂ᵢ[thresholdSwitchMeasure] f m := by
        refine (indepFun_iff_map_prod_eq_prod_map_map (measurable_domRestrict_pastAt m).aemeasurable
          (hf_meas m).aemeasurable).2 ?_
        rw [map_thresholdSwitchXZ_eq_prod lam hρ m]
        exact map_past_thresholdSwitchXZ_eq_prod lam hρ m
      have hsplit : thresholdSwitchMeasure (f m ⁻¹' sets m ∩ ⋂ t ∈ S', f t ⁻¹' sets t) =
          thresholdSwitchMeasure (f m ⁻¹' sets m) *
            thresholdSwitchMeasure (⋂ t ∈ S', f t ⁻¹' sets t) := by
        rw [← hpreB, Set.inter_comm,
          indepFun_iff_measure_inter_preimage_eq_mul.1 hind_m B (sets m) hB_meas (hsets m hmS),
          mul_comm]
      rw [← hS_eq, Finset.set_biInter_insert, Finset.prod_insert hm_not, hsplit,
        ih S'.card hS'_card S' rfl (fun t ht ↦ hsets t (Finset.mem_of_mem_erase ht))]
/-- Mutual independence of `(thresholdSwitchX lam ρ t)_{t ∈ ℤ}` under `thresholdSwitchMeasure`. -/
theorem iIndepFun_thresholdSwitchX (lam : ℝ) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    iIndepFun (thresholdSwitchX lam ρ) thresholdSwitchMeasure := by
  have h1 := (iIndepFun_thresholdSwitchXZ lam hρ).comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
  have h2 := h1.precomp (Equiv.addRight (1 : ℤ)).injective
  simpa [Function.comp_def] using h2
/-- Mutual independence of `(thresholdSwitchZ lam ρ t)_{t ∈ ℤ}` under `thresholdSwitchMeasure`. -/
theorem iIndepFun_thresholdSwitchZ (lam : ℝ) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    iIndepFun (thresholdSwitchZ lam ρ) thresholdSwitchMeasure :=
  (iIndepFun_thresholdSwitchXZ lam hρ).comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)
/-- Full joint independence of the two processes `(X_t)_{t ∈ ℤ}` and `(Z_t)_{t ∈ ℤ}` under
`thresholdSwitchMeasure`: all `X_t` and `Z_s` (`t, s ∈ ℤ`) are mutually independent `N(0, 1)`. -/
theorem iIndepFun_thresholdSwitch_X_Z (lam : ℝ) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    iIndepFun (Sum.elim (thresholdSwitchX lam ρ) (thresholdSwitchZ lam ρ))
      thresholdSwitchMeasure := by
  classical
  let f : ℤ → (ℤ → ℝ × ℝ) → ℝ × ℝ :=
    fun t ω ↦ (thresholdSwitchX lam ρ (t - 1) ω, thresholdSwitchZ lam ρ t ω)
  have hXZ := iIndepFun_thresholdSwitchXZ lam hρ
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let T : Finset ℤ := S.image (Sum.elim (· + 1) id)
  let A : ℤ → Set ℝ := fun t ↦
    if Sum.inl (t - 1) ∈ S then sets (Sum.inl (t - 1)) else Set.univ
  let B : ℤ → Set ℝ := fun t ↦ if Sum.inr t ∈ S then sets (Sum.inr t) else Set.univ
  have hA : ∀ t ∈ T, MeasurableSet (A t) := fun t _ ↦ by
    dsimp only [A]; split_ifs with h <;> [exact hsets _ h; exact MeasurableSet.univ]
  have hB : ∀ t ∈ T, MeasurableSet (B t) := fun t _ ↦ by
    dsimp only [B]; split_ifs with h <;> [exact hsets _ h; exact MeasurableSet.univ]
  have hEq : (⋂ i ∈ S, Sum.elim (thresholdSwitchX lam ρ) (thresholdSwitchZ lam ρ) i ⁻¹' sets i) =
      ⋂ t ∈ T, f t ⁻¹' (A t ×ˢ B t) := by
    ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, f, A, B, T, Finset.mem_image]
    constructor
    · intro h t ⟨i, hiS, hit⟩; constructor
      · split_ifs with h1 <;> [exact h _ h1; trivial]
      · split_ifs with h2 <;> [exact h _ h2; trivial]
    · intro h i hiS; rcases i with t | t
      · have := (h (t + 1) ⟨Sum.inl t, hiS, rfl⟩).1
        simpa [hiS] using this
      · have := (h t ⟨Sum.inr t, hiS, rfl⟩).2
        simpa [hiS] using this
  have hfact : ∀ t ∈ T, thresholdSwitchMeasure (f t ⁻¹' (A t ×ˢ B t)) =
      thresholdSwitchMeasure (thresholdSwitchX lam ρ (t - 1) ⁻¹' A t) *
        thresholdSwitchMeasure (thresholdSwitchZ lam ρ t ⁻¹' B t) := fun t ht ↦ by
    have hmap := map_thresholdSwitchXZ_eq_prod lam hρ t
    have hind : thresholdSwitchX lam ρ (t - 1) ⟂ᵢ[thresholdSwitchMeasure]
        thresholdSwitchZ lam ρ t := by
      refine (indepFun_iff_map_prod_eq_prod_map_map
        (measurable_thresholdSwitchX lam ρ (t - 1)).aemeasurable
        (measurable_thresholdSwitchZ lam ρ t).aemeasurable).2 ?_
      rw [map_thresholdSwitchX_eq_gaussianReal lam hρ (t - 1),
        map_thresholdSwitchZ_eq_gaussianReal lam hρ t]
      exact hmap
    exact indepFun_iff_measure_inter_preimage_eq_mul.1 hind (A t) (B t) (hA t ht) (hB t ht)
  rw [hEq,
    iIndepFun_iff_measure_inter_preimage_eq_mul.1 hXZ T (fun t ht ↦ (hA t ht).prod (hB t ht)),
    Finset.prod_congr rfl hfact, Finset.prod_mul_distrib]
  let SL : Finset (ℤ ⊕ ℤ) := S.filter fun i ↦ i.isLeft = true
  let SR : Finset (ℤ ⊕ ℤ) := S.filter fun i ↦ i.isRight = true
  have hsplitS : S = SL ∪ SR := by
    ext i; rcases i with t | t <;> simp [SL, SR]
  have hdisjS : Disjoint SL SR :=
    Finset.disjoint_filter.2 fun i _ hL hR ↦ by rcases i with t | t <;> simp at hL hR
  conv_rhs => rw [hsplitS, Finset.prod_union hdisjS]
  congr 1
  · let TL := SL.image (Sum.elim (· + 1) id)
    have hTL : TL ⊆ T := Finset.image_subset_image (Finset.filter_subset _ S)
    rw [← Finset.prod_subset hTL fun t _ htL ↦ by
      have hnot : Sum.inl (t - 1) ∉ S := fun hmem ↦ htL <| Finset.mem_image.2
        ⟨Sum.inl (t - 1), Finset.mem_filter.2 ⟨hmem, rfl⟩, by simp⟩
      simp [A, hnot]]
    symm
    refine Finset.prod_bij (fun i _ ↦ Sum.elim (· + 1) id i)
      (fun i hi ↦ Finset.mem_image_of_mem _ hi)
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by
        rcases i₁ with t₁ | t₁ <;> rcases i₂ with t₂ | t₂
        · simp only [Sum.elim_inl] at heq; exact congrArg Sum.inl (by omega)
        · exact absurd (Finset.mem_filter.1 hi₂).2 Bool.false_ne_true
        · exact absurd (Finset.mem_filter.1 hi₁).2 Bool.false_ne_true
        · exact absurd (Finset.mem_filter.1 hi₁).2 Bool.false_ne_true)
      (fun t ht ↦ by
        rcases Finset.mem_image.1 ht with ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩)
      (fun i hi ↦ by
        rcases i with t | t
        · have htS : Sum.inl t ∈ S := (Finset.mem_filter.1 hi).1
          simp only [Sum.elim_inl, add_sub_cancel_right, A, htS, ↓reduceIte]
        · exact absurd (Finset.mem_filter.1 hi).2 Bool.false_ne_true)
  · let TR := SR.image (Sum.elim (· + 1) id)
    have hTR : TR ⊆ T := Finset.image_subset_image (Finset.filter_subset _ S)
    rw [← Finset.prod_subset hTR fun t _ htR ↦ by
      have hnot : Sum.inr t ∉ S := fun hmem ↦ htR <| Finset.mem_image.2
        ⟨Sum.inr t, Finset.mem_filter.2 ⟨hmem, rfl⟩, rfl⟩
      simp [B, hnot]]
    symm
    refine Finset.prod_bij (fun i _ ↦ Sum.elim (· + 1) id i)
      (fun i hi ↦ Finset.mem_image_of_mem _ hi)
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by
        rcases i₁ with t₁ | t₁ <;> rcases i₂ with t₂ | t₂
        · exact absurd (Finset.mem_filter.1 hi₁).2 Bool.false_ne_true
        · exact absurd (Finset.mem_filter.1 hi₁).2 Bool.false_ne_true
        · exact absurd (Finset.mem_filter.1 hi₂).2 Bool.false_ne_true
        · simp only [Sum.elim_inr, id_eq] at heq; exact congrArg Sum.inr heq)
      (fun t ht ↦ by
        rcases Finset.mem_image.1 ht with ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩)
      (fun i hi ↦ by
        rcases i with t | t
        · exact absurd (Finset.mem_filter.1 hi).2 Bool.false_ne_true
        · have htS : Sum.inr t ∈ S := (Finset.mem_filter.1 hi).1
          simp only [Sum.elim_inr, id_eq, B, htS, ↓reduceIte])
/-- Joint `ℤ`-shift stationarity of `(thresholdSwitchX lam ρ, thresholdSwitchY)`. -/
theorem isJointlyStationaryZ_thresholdSwitch (lam ρ : ℝ) :
    IsJointlyStationaryZ (thresholdSwitchX lam ρ) thresholdSwitchY thresholdSwitchMeasure := by
  rw [thresholdSwitchMeasure_def]; exact isJointlyStationaryZ_infinitePi_of_comm _
    (measurable_thresholdSwitchX lam ρ) measurable_thresholdSwitchY fun s t _ ↦ Prod.ext
      (by simp only [thresholdSwitchX, coordShift_apply, show t + s + 1 = t + 1 + s by ring])
      (by simp only [thresholdSwitchY, coordShift_apply])
/-- **Joint Markov order `1` of the threshold-switching Gaussian process**. -/
theorem isJointMarkovOrder_thresholdSwitch_one (lam ρ : ℝ) :
    IsJointMarkovOrder (thresholdSwitchX lam ρ) thresholdSwitchY thresholdSwitchMeasure 1 := by
  let X := thresholdSwitchX lam ρ; let Y := thresholdSwitchY
  have hind12 (k : ℕ) : (fun ω : ℤ → ℝ × ℝ ↦ (processPastWindow Y (1 : ℤ) 1 ω,
      (processPastWindow X 0 k ω, processPastWindow Y 0 k ω))) ⟂ᵢ[thresholdSwitchMeasure]
      (fun ω : ℤ → ℝ × ℝ ↦ (ω 1, ω 2)) := by
    have hi (i : Fin k) : 0 - (k : ℤ) + i.1 ∈ {s : ℤ | s ≤ 0} := mem_ofPred.2 (by omega)
    have hi1 (i : Fin k) : 0 - (k : ℤ) + i.1 + 1 ∈ {s : ℤ | s ≤ 0} := mem_ofPred.2 (by omega)
    let φS : (({s : ℤ | s ≤ 0} : Set ℤ) → ℝ × ℝ) → (Fin 1 → ℝ) × ((Fin k → ℝ) × (Fin k → ℝ)) :=
      fun v ↦ (fun _ ↦ (v ⟨0, mem_ofPred.2 (by decide)⟩).1,
        (fun i ↦ switchXPair lam ρ ((v ⟨_, hi i⟩).1, v ⟨_, hi1 i⟩), fun i ↦ (v ⟨_, hi i⟩).1))
    have hφS : Measurable φS := (measurable_pi_iff.2 fun _ ↦ by fun_prop).prodMk
      ((measurable_pi_iff.2 fun _ ↦ (measurable_switchXPair lam ρ).comp (by fun_prop)).prodMk
        (measurable_pi_iff.2 fun _ ↦ by fun_prop))
    have heqS : (fun ω ↦ φS (({s : ℤ | s ≤ 0} : Set ℤ).domRestrict ω)) = fun ω : ℤ → ℝ × ℝ ↦
        (processPastWindow Y (1 : ℤ) 1 ω, (processPastWindow X 0 k ω, processPastWindow Y 0 k ω)) :=
      funext fun _ ↦ Prod.ext (funext fun i ↦ by rw [Fin.eq_zero i]; simp [φS, Y, thresholdSwitchY])
        (Prod.ext (funext fun _ ↦ by
            simp only [φS, Set.domRestrict_apply, processPastWindow_apply, X, thresholdSwitchX,
              switchXPair]; exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl))
          (funext fun _ ↦ by simp [φS, Y, thresholdSwitchY]))
    rw [thresholdSwitchMeasure_def, ← heqS]; simpa only [Set.domRestrict_apply] using
      indepFun_le_gt_infinitePi ((gaussianReal 0 1).prod (gaussianReal 0 1)) 0 hφS
        ((measurable_pi_apply ⟨1, mem_ofPred.2 (by decide)⟩).prodMk
          (measurable_pi_apply ⟨2, mem_ofPred.2 (by decide)⟩))
  let F₁ : (Fin 1 → ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) → (Fin 2 → ℝ) := fun p i ↦
    if i = 0 then switchXPair lam ρ (p.1 0, p.2.1) else switchXPair lam ρ (p.2.1.1, p.2.2)
  have hF₁ : Measurable F₁ := measurable_pi_iff.2 fun i ↦ by
    dsimp only [F₁]; split_ifs <;> exact (measurable_switchXPair lam ρ).comp (by fun_prop)
  exact isJointMarkovOrder_of_indepFun_step (isJointlyStationaryZ_thresholdSwitch lam ρ)
    (by fun_prop) hF₁ (F₂ := fun p : (Fin 1 → ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) ↦ p.2.1.1) (by fun_prop)
    (by funext ω i; fin_cases i <;> simp [F₁, switchXPair, thresholdSwitchX, thresholdSwitchY])
    rfl hind12
/-- **Constancy of order-`l` transfer entropy (`l ≥ 1`)** in the threshold-switching benchmark. -/
theorem thresholdSwitch_transferEntropyOrderReal_eq_one (lam ρ : ℝ) {l : ℕ} (hl : 1 ≤ l) :
    transferEntropyOrderReal (thresholdSwitchX lam ρ) thresholdSwitchY thresholdSwitchMeasure l =
      transferEntropyOrderReal (thresholdSwitchX lam ρ) thresholdSwitchY thresholdSwitchMeasure 1 :=
  (isJointMarkovOrder_thresholdSwitch_one lam ρ).transferEntropyOrderReal_eq_of_le hl
/-- **Directed information rate equals order-`1` TE** in the threshold-switching benchmark. -/
theorem thresholdSwitch_directedInfoRate_eq_one (lam ρ : ℝ) :
    directedInfoRate (thresholdSwitchX lam ρ) thresholdSwitchY thresholdSwitchMeasure =
      transferEntropyOrderReal (thresholdSwitchX lam ρ) thresholdSwitchY thresholdSwitchMeasure 1 :=
  (isJointMarkovOrder_thresholdSwitch_one lam ρ).directedInfoRate_eq
end ThresholdSwitchingBenchmark
end Papers.arxiv_2402_06919
