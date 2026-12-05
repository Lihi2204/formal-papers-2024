module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austin Brown, Jeffrey S. Rosenthal, "Upper
   and lower bounds on the subgeometric convergence of adaptive Markov chain Monte Carlo",
   arXiv:2411.17084, https://arxiv.org/abs/2411.17084. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17084.Preliminaries
public import Papers.arxiv_2411_17084.SubgeometricRate

/-!
# Quantitative Adaptive Conditions and Finite-Freezing Coupling

This module formalizes the quantitative diminishing adaptation condition, simultaneous
subgeometric drift condition, simultaneous local contraction condition, their verification
criteria (separable lower semicontinuity, Lipschitz plus almost-sure ratio convergence, and
Doeblin minorization), the linear-in-time Lyapunov moment bound, and the finite-freezing
coupling bound under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_17084.IsQuantDiminishingAdaptive`,
  `Papers.arxiv_2411_17084.measurableSet_forall_probTVDist_le_of_lowerSemicontinuous`,
  `Papers.arxiv_2411_17084.isQuantDiminishingAdaptive_of_measurableSet`,
  `Papers.arxiv_2411_17084.isQuantDiminishingAdaptive_of_lipschitz_ae_tendsto`: quantitative
  diminishing adaptation and verification criteria.
* `Papers.arxiv_2411_17084.HasSimulSubgeomDrift`,
  `Papers.arxiv_2411_17084.integral_V_stateCoord_le`: simultaneous subgeometric drift and
  linear-in-time Lyapunov moment bound.
* `Papers.arxiv_2411_17084.IsSimulLocallyContracting`,
  `Papers.arxiv_2411_17084.isSimulLocallyContracting_of_minorization`: simultaneous local
  contraction and Doeblin minorization criterion.
* `Papers.arxiv_2411_17084.probTVDist_adaptiveMarginal_frozenAdaptationPlan_sub_le`:
  finite-freezing coupling error bound `≤ 2 * ε`.

## Source correspondence

* `subgeometric_adaptive_mcmc.tex`, Section 4 (`\label{eq:da}`–
  `\label{eq:local_contractive}` and proof of Theorem 8, lines 503–548, 575–583, 636–705,
  803–807):
  - Definition 5: `IsQuantDiminishingAdaptive`.
  - Line 520: `measurableSet_forall_probTVDist_le_of_lowerSemicontinuous`.
  - Definition 6: `HasSimulSubgeomDrift`.
  - Definition 7: `IsSimulLocallyContracting`.
  - Line 547: `isSimulLocallyContracting_of_minorization`.
  - Lines 575–583: `isQuantDiminishingAdaptive_of_lipschitz_ae_tendsto`.
  - Lines 636–705: `probTVDist_adaptiveMarginal_frozenAdaptationPlan_sub_le`.
  - Lines 803–807: `integral_V_stateCoord_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Preorder
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2411_17084

/-! ### 1. Quantitative Diminishing Adaptation, Simultaneous Drift, and Local Contraction -/

section Conditions

/-- **Quantitative diminishing adaptation**: the rate function `G : ℕ → ℝ` is positive and strictly
decreasing to `0`, and for every `ε ∈ (0, 1)` there exist `s_ε : ℕ` and a measurable event `B_ε`
of probability at least `1 - ε` under `adaptiveLaw P Q γ₀ x₀` on which
`probTVDist (P (Γ_{t + 1}, x)) (P (Γ_t, x)) ≤ G t` for all `x : X` and `t ≥ s_ε`. -/
def IsQuantDiminishingAdaptive {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P] (Q : AdaptationPlan Y X)
    (γ₀ : Y) (x₀ : X) (G : ℕ → ℝ) : Prop :=
  (∀ t, 0 < G t) ∧ StrictAnti G ∧ Tendsto G atTop (𝓝 0) ∧
    ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ (s_ε : ℕ) (B_ε : Set (ℕ → Y × X)),
      MeasurableSet B_ε ∧ 1 - ε ≤ (adaptiveLaw P Q γ₀ x₀).real B_ε ∧
        ∀ ω ∈ B_ε, ∀ (x : X) (t : ℕ), s_ε ≤ t →
          probTVDist (P (paramCoord (t + 1) ω, x)) (P (paramCoord t ω, x)) ≤ G t

/-- Unfolding identity for `IsQuantDiminishingAdaptive`. -/
theorem isQuantDiminishingAdaptive_def {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P] (Q : AdaptationPlan Y X)
    (γ₀ : Y) (x₀ : X) (G : ℕ → ℝ) :
    IsQuantDiminishingAdaptive P Q γ₀ x₀ G =
      ((∀ t, 0 < G t) ∧ StrictAnti G ∧ Tendsto G atTop (𝓝 0) ∧
        ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ (s_ε : ℕ) (B_ε : Set (ℕ → Y × X)),
          MeasurableSet B_ε ∧ 1 - ε ≤ (adaptiveLaw P Q γ₀ x₀).real B_ε ∧
            ∀ ω ∈ B_ε, ∀ (x : X) (t : ℕ), s_ε ≤ t →
              probTVDist (P (paramCoord (t + 1) ω, x)) (P (paramCoord t ω, x)) ≤ G t) :=
  rfl

/-- Characterization of `IsQuantDiminishingAdaptive`. -/
@[simp, grind =]
theorem isQuantDiminishingAdaptive_iff {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P] (Q : AdaptationPlan Y X)
    (γ₀ : Y) (x₀ : X) (G : ℕ → ℝ) :
    IsQuantDiminishingAdaptive P Q γ₀ x₀ G ↔
      (∀ t, 0 < G t) ∧ StrictAnti G ∧ Tendsto G atTop (𝓝 0) ∧
        ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ (s_ε : ℕ) (B_ε : Set (ℕ → Y × X)),
          MeasurableSet B_ε ∧ 1 - ε ≤ (adaptiveLaw P Q γ₀ x₀).real B_ε ∧
            ∀ ω ∈ B_ε, ∀ (x : X) (t : ℕ), s_ε ≤ t →
              probTVDist (P (paramCoord (t + 1) ω, x)) (P (paramCoord t ω, x)) ≤ G t :=
  Iff.rfl

/-- Verifies `IsQuantDiminishingAdaptive` from measurability and probability lower bounds of the
exact intersection event `{ω | ∀ x t, s_ε ≤ t → ...}`. -/
theorem isQuantDiminishingAdaptive_of_measurableSet {Y X : Type*} [MeasurableSpace Y]
    [MeasurableSpace X] (P : Kernel (Y × X) X) [IsMarkovKernel P] (Q : AdaptationPlan Y X)
    (γ₀ : Y) (x₀ : X) {G : ℕ → ℝ} (hG_pos : ∀ t, 0 < G t) (hG_anti : StrictAnti G)
    (hG_zero : Tendsto G atTop (𝓝 0))
    (hB : ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ s_ε : ℕ,
      let B : Set (ℕ → Y × X) := {ω | ∀ (x : X) (t : ℕ), s_ε ≤ t →
        probTVDist (P (paramCoord (t + 1) ω, x)) (P (paramCoord t ω, x)) ≤ G t}
      MeasurableSet B ∧ 1 - ε ≤ (adaptiveLaw P Q γ₀ x₀).real B) :
    IsQuantDiminishingAdaptive P Q γ₀ x₀ G := by
  refine ⟨hG_pos, hG_anti, hG_zero, fun ε hε ↦ ?_⟩
  obtain ⟨s_ε, hs⟩ := hB ε hε
  exact ⟨s_ε, _, hs.1, hs.2, fun _ hω x t ht ↦ hω x t ht⟩

/-- On a Polish Borel state space `X`, if `x ↦ probTVDist (P (γ₁, x)) (P (γ₂, x))` is lower
semicontinuous for all `γ₁, γ₂ : Y`, then `{ω | ∀ x t, s ≤ t → probTVDist ... ≤ G t}` is Borel
measurable via reduction to a countable dense subset of `X`. -/
theorem measurableSet_forall_probTVDist_le_of_lowerSemicontinuous {Y X : Type*}
    [MeasurableSpace Y] [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P] (G : ℕ → ℝ) (s : ℕ)
    (hlsc : ∀ γ₁ γ₂ : Y, LowerSemicontinuous (fun x : X ↦ probTVDist (P (γ₁, x)) (P (γ₂, x)))) :
    MeasurableSet {ω : ℕ → Y × X | ∀ (x : X) (t : ℕ), s ≤ t →
      probTVDist (P (paramCoord (t + 1) ω, x)) (P (paramCoord t ω, x)) ≤ G t} := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense X
  have hsub : {ω : ℕ → Y × X | ∀ (x : X) (t : ℕ), s ≤ t →
      probTVDist (P (paramCoord (t + 1) ω, x)) (P (paramCoord t ω, x)) ≤ G t} =
      ⋂ t ∈ Ici s, ⋂ d ∈ D, {ω : ℕ → Y × X |
        probTVDist (P (paramCoord (t + 1) ω, d)) (P (paramCoord t ω, d)) ≤ G t} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_Ici]
    refine ⟨fun h t ht d _ ↦ h d t ht, fun h x t ht ↦ ?_⟩
    have hclosed : IsClosed {z : X |
        probTVDist (P (paramCoord (t + 1) ω, z)) (P (paramCoord t ω, z)) ≤ G t} :=
      (lowerSemicontinuous_iff_isClosed_preimage.mp
        (hlsc (paramCoord (t + 1) ω) (paramCoord t ω))) (G t)
    have hD_sub : D ⊆ {z : X |
        probTVDist (P (paramCoord (t + 1) ω, z)) (P (paramCoord t ω, z)) ≤ G t} :=
      fun d hd ↦ h t ht d hd
    have huniv : univ ⊆ {z : X |
        probTVDist (P (paramCoord (t + 1) ω, z)) (P (paramCoord t ω, z)) ≤ G t} :=
      hD_dense.closure_eq ▸ closure_minimal hD_sub hclosed
    exact huniv (mem_univ x)
  rw [hsub]
  refine MeasurableSet.biInter (to_countable (Ici s)) fun t _ ↦
    MeasurableSet.biInter hD_count fun d _ ↦ ?_
  have hmeas_slice : Measurable (fun ω : ℕ → Y × X ↦
      probTVDist (P (paramCoord (t + 1) ω, d)) (P (paramCoord t ω, d))) := by
    let κ₁ : Kernel (ℕ → Y × X) X := P.comap (fun ω ↦ (paramCoord (t + 1) ω, d))
      ((measurable_paramCoord (t + 1)).prodMk measurable_const)
    let κ₂ : Kernel (ℕ → Y × X) X := P.comap (fun ω ↦ (paramCoord t ω, d))
      ((measurable_paramCoord t).prodMk measurable_const)
    exact measurable_probTVDist_kernel κ₁ κ₂
  exact hmeas_slice measurableSet_Iic

/-- **Lipschitz + a.s. ratio convergence criterion** for quantitative diminishing adaptation:
if `γ ↦ P (γ, x)` is uniformly `β`-Lipschitz in `probTVDist` and
`dist (Γ_{t + 1}) (Γ_t) / G t → 0` `adaptiveLaw`-a.s., then `IsQuantDiminishingAdaptive` holds
with rate `fun t ↦ c * G t` for every `c > 0`. -/
theorem isQuantDiminishingAdaptive_of_lipschitz_ae_tendsto {Y X : Type*}
    [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace (Y × Y)] [MeasurableSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P] (Q : AdaptationPlan Y X) (γ₀ : Y) (x₀ : X)
    {G : ℕ → ℝ} (hG_pos : ∀ t, 0 < G t) (hG_anti : StrictAnti G)
    (hG_zero : Tendsto G atTop (𝓝 0))
    (hlip : ∃ β : ℝ, 0 ≤ β ∧ ∀ (γ' γ : Y) (x : X),
      probTVDist (P (γ', x)) (P (γ, x)) ≤ β * dist γ' γ)
    (hdist : ∀ᵐ ω ∂adaptiveLaw P Q γ₀ x₀,
      Tendsto (fun t ↦ dist (paramCoord (t + 1) ω) (paramCoord t ω) / G t) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) :
    IsQuantDiminishingAdaptive P Q γ₀ x₀ (fun t ↦ c * G t) := by
  refine ⟨fun t ↦ mul_pos hc (hG_pos t), fun a b hab ↦ mul_lt_mul_of_pos_left (hG_anti hab) hc,
    by simpa using hG_zero.const_mul c, fun ε hε ↦ ?_⟩
  obtain ⟨β, hβ_nonneg, hβ_lip⟩ := hlip
  rcases eq_or_lt_of_le hβ_nonneg with rfl | hβ_pos
  · refine ⟨0, univ, MeasurableSet.univ, ?_, fun _ _ x t _ ↦ ?_⟩
    · rw [probReal_univ]; linarith [hε.1]
    · exact (hβ_lip _ _ x).trans (by simp [(mul_pos hc (hG_pos t)).le])
  · let μ : Measure (ℕ → Y × X) := adaptiveLaw P Q γ₀ x₀
    let E (t : ℕ) : Set (ℕ → Y × X) :=
      {ω | β * dist (paramCoord (t + 1) ω) (paramCoord t ω) ≤ c * G t}
    have hE_meas : ∀ t, MeasurableSet (E t) := fun t ↦ by
      have hm : Measurable (fun ω : ℕ → Y × X ↦
          β * dist (paramCoord (t + 1) ω) (paramCoord t ω)) :=
        measurable_const.mul (continuous_dist.measurable.comp
          ((measurable_paramCoord (t + 1)).prodMk (measurable_paramCoord t)))
      exact hm measurableSet_Iic
    let A (N : ℕ) : Set (ℕ → Y × X) := ⋂ t ∈ Ici N, E t
    have hA_meas : ∀ N, MeasurableSet (A N) := fun N ↦
      MeasurableSet.biInter (to_countable (Ici N)) fun t _ ↦ hE_meas t
    have hA_mono : Monotone A := fun N M hNM ↦ iInter_mono fun t ↦ iInter_mono' fun ht ↦
      ⟨le_trans hNM ht, Subset.rfl⟩
    have hsub_ae : ∀ᵐ ω ∂μ, ω ∈ ⋃ N, A N := by
      filter_upwards [hdist] with ω hω
      have hcb_pos : 0 < c / β := div_pos hc hβ_pos
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hω).2 (c / β) hcb_pos)
      refine mem_iUnion.2 ⟨N, mem_iInter₂.2 fun t ht ↦ ?_⟩
      have hle : dist (paramCoord (t + 1) ω) (paramCoord t ω) / G t ≤ c / β :=
        (hN t ht).le
      have hmul := mul_le_mul_of_nonneg_right hle (hG_pos t).le
      rw [div_mul_cancel₀ _ (hG_pos t).ne'] at hmul
      exact (mul_le_mul_of_nonneg_left hmul hβ_pos.le).trans_eq (by field_simp [hβ_pos.ne'])
    have hUnion_one : μ (⋃ N, A N) = 1 := by
      have hcompl_zero : μ (⋃ N, A N)ᶜ = 0 := ae_iff.mp hsub_ae
      have hU_meas : MeasurableSet (⋃ N, A N) := MeasurableSet.iUnion hA_meas
      have hsum := measure_add_measure_compl (μ := μ) hU_meas
      rw [hcompl_zero, add_zero, measure_univ] at hsum
      exact hsum
    have htend : Tendsto (fun N ↦ μ (A N)) atTop (𝓝 1) := by
      exact hUnion_one ▸ tendsto_measure_iUnion_atTop (μ := μ) hA_mono
    have hlt_one : ENNReal.ofReal (1 - ε) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.2 (by linarith [hε.1])
    obtain ⟨s_ε, hs_ε⟩ := eventually_atTop.mp ((tendsto_order.mp htend).1 _ hlt_one)
    refine ⟨s_ε, A s_ε, hA_meas s_ε, ?_, fun ω hω x t ht ↦ ?_⟩
    · have hle_real := ENNReal.toReal_mono (measure_ne_top μ (A s_ε)) (hs_ε s_ε le_rfl).le
      rwa [ENNReal.toReal_ofReal (by linarith [hε.2]), ← measureReal_def] at hle_real
    · have hEt : ω ∈ E t := (mem_iInter₂.1 hω) t ht
      exact (hβ_lip _ _ x).trans hEt

/-- Unscaled (`c = 1`) specialization of `isQuantDiminishingAdaptive_of_lipschitz_ae_tendsto`. -/
theorem isQuantDiminishingAdaptive_of_lipschitz_ae_tendsto_one {Y X : Type*}
    [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace (Y × Y)] [MeasurableSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P] (Q : AdaptationPlan Y X) (γ₀ : Y) (x₀ : X)
    {G : ℕ → ℝ} (hG_pos : ∀ t, 0 < G t) (hG_anti : StrictAnti G)
    (hG_zero : Tendsto G atTop (𝓝 0))
    (hlip : ∃ β : ℝ, 0 ≤ β ∧ ∀ (γ' γ : Y) (x : X),
      probTVDist (P (γ', x)) (P (γ, x)) ≤ β * dist γ' γ)
    (hdist : ∀ᵐ ω ∂adaptiveLaw P Q γ₀ x₀,
      Tendsto (fun t ↦ dist (paramCoord (t + 1) ω) (paramCoord t ω) / G t) atTop (𝓝 0)) :
    IsQuantDiminishingAdaptive P Q γ₀ x₀ G := by
  simpa only [one_mul] using isQuantDiminishingAdaptive_of_lipschitz_ae_tendsto P Q γ₀ x₀
    hG_pos hG_anti hG_zero hlip hdist zero_lt_one

/-- **Simultaneous subgeometric drift condition**: `V : X → [1, ∞)` is measurable and
`φ : [0, ∞) → [0, ∞)` is concave, strictly increasing to `+∞`, sublinear (`φ v / v → 0`), and
`∫ y, V y ∂P (γ, x) - V x ≤ -φ (V x) + K` uniformly in `(γ, x) : Y × X`. -/
def HasSimulSubgeomDrift {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) (V : X → ℝ) (φ : ℝ → ℝ) (K : ℝ) : Prop :=
  Measurable V ∧ (∀ x, 1 ≤ V x) ∧ ConcaveOn ℝ (Ici 0) φ ∧ StrictMonoOn φ (Ici 0) ∧
    0 ≤ φ 0 ∧ Tendsto φ atTop atTop ∧ Tendsto (fun v ↦ φ v / v) atTop (𝓝 0) ∧ 0 ≤ K ∧
    ∀ (γ : Y) (x : X), Integrable V (P (γ, x)) ∧ ∫ y, V y ∂P (γ, x) - V x ≤ -φ (V x) + K

/-- Unfolding identity for `HasSimulSubgeomDrift`. -/
theorem hasSimulSubgeomDrift_def {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) (V : X → ℝ) (φ : ℝ → ℝ) (K : ℝ) :
    HasSimulSubgeomDrift P V φ K =
      (Measurable V ∧ (∀ x, 1 ≤ V x) ∧ ConcaveOn ℝ (Ici 0) φ ∧ StrictMonoOn φ (Ici 0) ∧
        0 ≤ φ 0 ∧ Tendsto φ atTop atTop ∧ Tendsto (fun v ↦ φ v / v) atTop (𝓝 0) ∧ 0 ≤ K ∧
        ∀ (γ : Y) (x : X),
          Integrable V (P (γ, x)) ∧ ∫ y, V y ∂P (γ, x) - V x ≤ -φ (V x) + K) :=
  rfl

/-- Characterization of `HasSimulSubgeomDrift`. -/
@[simp, grind =]
theorem hasSimulSubgeomDrift_iff {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) (V : X → ℝ) (φ : ℝ → ℝ) (K : ℝ) :
    HasSimulSubgeomDrift P V φ K ↔
      Measurable V ∧ (∀ x, 1 ≤ V x) ∧ ConcaveOn ℝ (Ici 0) φ ∧ StrictMonoOn φ (Ici 0) ∧
        0 ≤ φ 0 ∧ Tendsto φ atTop atTop ∧ Tendsto (fun v ↦ φ v / v) atTop (𝓝 0) ∧ 0 ≤ K ∧
        ∀ (γ : Y) (x : X),
          Integrable V (P (γ, x)) ∧ ∫ y, V y ∂P (γ, x) - V x ≤ -φ (V x) + K :=
  Iff.rfl

section DriftHelpers

variable {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
  {P : Kernel (Y × X) X} {V : X → ℝ} {φ : ℝ → ℝ} {K : ℝ}

/-- `V` is measurable under `HasSimulSubgeomDrift`. -/
lemma HasSimulSubgeomDrift.measurable_V (h : HasSimulSubgeomDrift P V φ K) :
    Measurable V := h.1

/-- `1 ≤ V x` for all `x` under `HasSimulSubgeomDrift`. -/
lemma HasSimulSubgeomDrift.one_le_V (h : HasSimulSubgeomDrift P V φ K) (x : X) :
    1 ≤ V x := h.2.1 x

/-- `φ` is concave on `[0, ∞)` under `HasSimulSubgeomDrift`. -/
lemma HasSimulSubgeomDrift.concaveOn_Ici (h : HasSimulSubgeomDrift P V φ K) :
    ConcaveOn ℝ (Ici 0) φ := h.2.2.1

/-- `φ` is concave on `(0, ∞)` under `HasSimulSubgeomDrift`. -/
lemma HasSimulSubgeomDrift.concaveOn_Ioi (h : HasSimulSubgeomDrift P V φ K) :
    ConcaveOn ℝ (Ioi 0) φ := h.concaveOn_Ici.subset Ioi_subset_Ici_self (convex_Ioi 0)

/-- `φ` is strictly monotone on `[0, ∞)` under `HasSimulSubgeomDrift`. -/
lemma HasSimulSubgeomDrift.strictMonoOn (h : HasSimulSubgeomDrift P V φ K) :
    StrictMonoOn φ (Ici 0) := h.2.2.2.1

/-- `0 ≤ φ 0` under `HasSimulSubgeomDrift`. -/
lemma HasSimulSubgeomDrift.phi_zero_nonneg (h : HasSimulSubgeomDrift P V φ K) :
    0 ≤ φ 0 := h.2.2.2.2.1

/-- `0 ≤ φ v` for `0 ≤ v` under `HasSimulSubgeomDrift`. -/
lemma HasSimulSubgeomDrift.phi_nonneg (h : HasSimulSubgeomDrift P V φ K)
    {v : ℝ} (hv : 0 ≤ v) : 0 ≤ φ v :=
  h.phi_zero_nonneg.trans (h.strictMonoOn.monotoneOn le_rfl hv hv)

/-- `0 < φ v` for `0 < v` under `HasSimulSubgeomDrift`. -/
lemma HasSimulSubgeomDrift.phi_pos_of_pos (h : HasSimulSubgeomDrift P V φ K)
    (v : ℝ) (hv : 0 < v) : 0 < φ v :=
  lt_of_le_of_lt h.phi_zero_nonneg (h.strictMonoOn (le_rfl : (0 : ℝ) ∈ Ici 0) hv.le hv)

/-- `φ` tends to `+∞` at `+∞` under `HasSimulSubgeomDrift`. -/
lemma HasSimulSubgeomDrift.tendsto_phi_atTop (h : HasSimulSubgeomDrift P V φ K) :
    Tendsto φ atTop atTop := h.2.2.2.2.2.1

/-- `φ v / v → 0` at `+∞` under `HasSimulSubgeomDrift`. -/
lemma HasSimulSubgeomDrift.tendsto_phi_div_self (h : HasSimulSubgeomDrift P V φ K) :
    Tendsto (fun v ↦ φ v / v) atTop (𝓝 0) := h.2.2.2.2.2.2.1

/-- `0 ≤ K` under `HasSimulSubgeomDrift`. -/
lemma HasSimulSubgeomDrift.K_nonneg (h : HasSimulSubgeomDrift P V φ K) :
    0 ≤ K := h.2.2.2.2.2.2.2.1

/-- Pointwise integrability and drift inequality under `HasSimulSubgeomDrift`. -/
lemma HasSimulSubgeomDrift.drift (h : HasSimulSubgeomDrift P V φ K) (γ : Y) (x : X) :
    Integrable V (P (γ, x)) ∧ ∫ y, V y ∂P (γ, x) - V x ≤ -φ (V x) + K :=
  h.2.2.2.2.2.2.2.2 γ x

end DriftHelpers

/-- **Linear-in-time Lyapunov moment bound**: under `HasSimulSubgeomDrift P V φ K`,
`V (stateCoord T ω)` is `adaptiveLaw P Q γ₀ x₀`-integrable for every `T : ℕ` with
`∫ ω, V (stateCoord T ω) ∂adaptiveLaw P Q γ₀ x₀ ≤ V x₀ + K * T`. -/
theorem integral_V_stateCoord_le {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P] (Q : AdaptationPlan Y X) (γ₀ : Y) (x₀ : X)
    {V : X → ℝ} {φ : ℝ → ℝ} {K : ℝ} (hdrift : HasSimulSubgeomDrift P V φ K) (T : ℕ) :
    Integrable (fun ω ↦ V (stateCoord T ω)) (adaptiveLaw P Q γ₀ x₀) ∧
      ∫ ω, V (stateCoord T ω) ∂adaptiveLaw P Q γ₀ x₀ ≤ V x₀ + K * T := by
  let μ := adaptiveLaw P Q γ₀ x₀
  induction T with
  | zero =>
    have hmap : μ.map (stateCoord 0) = Measure.dirac x₀ := adaptiveMarginal_zero P Q γ₀ x₀
    have hint_dirac : Integrable V (Measure.dirac x₀) :=
      integrable_dirac' hdrift.measurable_V.stronglyMeasurable (by simp)
    have hint : Integrable (fun ω ↦ V (stateCoord 0 ω)) μ := by
      rw [← hmap] at hint_dirac
      exact (integrable_map_measure hdrift.measurable_V.aestronglyMeasurable
        (measurable_stateCoord 0).aemeasurable).mp hint_dirac
    refine ⟨hint, ?_⟩
    have heq : ∫ ω, V (stateCoord 0 ω) ∂μ = ∫ x, V x ∂(μ.map (stateCoord 0)) :=
      (integral_map (measurable_stateCoord 0).aemeasurable
        hdrift.measurable_V.aestronglyMeasurable).symm
    rw [heq, hmap, integral_dirac' _ _ hdrift.measurable_V.stronglyMeasurable]
    simp
  | succ t ih =>
    have hg_int : Integrable (fun ω ↦ V (stateCoord t ω) + K) μ :=
      ih.1.add (integrable_const K)
    have hstep : ∀ (γ : Y) (x : X), Integrable V (P (γ, x)) ∧ ∫ y, V y ∂P (γ, x) ≤ V x + K :=
      fun γ x ↦ by
        refine ⟨(hdrift.drift γ x).1, ?_⟩
        have hφ_nonneg : 0 ≤ φ (V x) := hdrift.phi_nonneg (le_trans zero_le_one (hdrift.one_le_V x))
        linarith [(hdrift.drift γ x).2]
    obtain ⟨ht1, hle1⟩ := integrable_and_integral_stateCoord_succ_le P Q γ₀ x₀ t
      hdrift.measurable_V (fun x ↦ le_trans zero_le_one (hdrift.one_le_V x)) hg_int hstep
    refine ⟨ht1, hle1.trans ?_⟩
    rw [integral_add ih.1 (integrable_const K), integral_const, smul_eq_mul, probReal_univ,
      one_mul]
    push_cast
    linarith [ih.2]

/-- **Simultaneous local contraction condition**: `probTVDist (P (γ, x)) (P (γ, y)) ≤ 1 - α` for
all `(x, y) ∈ S` and `γ ∈ Y`, for some `α ∈ (0, 1)`. -/
def IsSimulLocallyContracting {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) (S : Set (X × X)) (α : ℝ) : Prop :=
  α ∈ Ioo 0 1 ∧ ∀ p ∈ S, ∀ γ : Y, probTVDist (P (γ, p.1)) (P (γ, p.2)) ≤ 1 - α

/-- Unfolding identity for `IsSimulLocallyContracting`. -/
theorem isSimulLocallyContracting_def {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) (S : Set (X × X)) (α : ℝ) :
    IsSimulLocallyContracting P S α =
      (α ∈ Ioo 0 1 ∧ ∀ p ∈ S, ∀ γ : Y, probTVDist (P (γ, p.1)) (P (γ, p.2)) ≤ 1 - α) :=
  rfl

/-- Characterization of `IsSimulLocallyContracting`. -/
@[simp, grind =]
theorem isSimulLocallyContracting_iff {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) (S : Set (X × X)) (α : ℝ) :
    IsSimulLocallyContracting P S α ↔
      α ∈ Ioo 0 1 ∧ ∀ p ∈ S, ∀ γ : Y, probTVDist (P (γ, p.1)) (P (γ, p.2)) ≤ 1 - α :=
  Iff.rfl

/-- **Local Doeblin minorization criterion** for `IsSimulLocallyContracting`: if `α ∈ (0, 1)` and
each `P (γ, ·)` is minorized on `C_set` by `α * ν_γ` for a probability measure `ν_γ`, then `P` is
simultaneously locally contracting on `C_set ×ˢ C_set` with constant `α`. -/
theorem isSimulLocallyContracting_of_minorization {Y X : Type*} [MeasurableSpace Y]
    [MeasurableSpace X] [MeasurableEq X] (P : Kernel (Y × X) X) [IsMarkovKernel P]
    {C_set : Set X} {α : ℝ} (hα : α ∈ Ioo 0 1)
    (hmin : ∀ γ : Y, ∃ ν : Measure X, IsProbabilityMeasure ν ∧
      ∀ x ∈ C_set, ∀ A : Set X, MeasurableSet A → α * ν.real A ≤ (P (γ, x)).real A) :
    IsSimulLocallyContracting P (C_set ×ˢ C_set) α := by
  refine ⟨hα, fun p hp γ ↦ ?_⟩
  obtain ⟨ν, _, hν⟩ := hmin γ
  rw [probTVDist_eq_tvDist_div_two]
  refine (ProbabilityTheory.tvDist_div_two_le_iff (by simp) (by linarith [hα.2])).mpr fun A hA ↦ ?_
  have h1 : (P (γ, p.1)).real A + (P (γ, p.1)).real Aᶜ = 1 := by
    rw [measureReal_add_measureReal_compl (μ := P (γ, p.1)) hA, probReal_univ]
  have h2 : (P (γ, p.2)).real A + (P (γ, p.2)).real Aᶜ = 1 := by
    rw [measureReal_add_measureReal_compl (μ := P (γ, p.2)) hA, probReal_univ]
  have hν_sum : ν.real A + ν.real Aᶜ = 1 := by
    rw [measureReal_add_measureReal_compl (μ := ν) hA, probReal_univ]
  have h1A := hν p.1 hp.1 A hA
  have h1Ac := hν p.1 hp.1 Aᶜ hA.compl
  have h2A := hν p.2 hp.2 A hA
  have h2Ac := hν p.2 hp.2 Aᶜ hA.compl
  exact abs_sub_le_iff.mpr ⟨by nlinarith, by nlinarith⟩

/-- Measure-order (`ENNReal.ofReal α • ν ≤ P (γ, x)`) variant of
`isSimulLocallyContracting_of_minorization`. -/
theorem isSimulLocallyContracting_of_minorization_ennreal {Y X : Type*} [MeasurableSpace Y]
    [MeasurableSpace X] [MeasurableEq X] (P : Kernel (Y × X) X) [IsMarkovKernel P]
    {C_set : Set X} {α : ℝ} (hα : α ∈ Ioo 0 1)
    (hmin : ∀ γ : Y, ∃ ν : Measure X, IsProbabilityMeasure ν ∧
      ∀ x ∈ C_set, ENNReal.ofReal α • ν ≤ P (γ, x)) :
    IsSimulLocallyContracting P (C_set ×ˢ C_set) α := by
  refine isSimulLocallyContracting_of_minorization P hα fun γ ↦ ?_
  obtain ⟨ν, hν_prob, hν_le⟩ := hmin γ
  refine ⟨ν, hν_prob, fun x hx A hA ↦ ?_⟩
  have hle : ENNReal.ofReal α * ν A ≤ P (γ, x) A := by
    simpa only [_root_.smul_apply, smul_eq_mul] using Measure.measure_mono_left (hν_le x hx) A
  have htr := ENNReal.toReal_mono (measure_ne_top (P (γ, x)) A) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hα.1.le, ← measureReal_def,
    ← measureReal_def] at htr

end Conditions

/-! ### 2. Finite-Freezing Coupling Bound -/

section FiniteFreezingCoupling

private def projLeftHist {Y X : Type*} (n : ℕ) (h : Π _ : Finset.Iic n, (Y × X) × X) :
    Π _ : Finset.Iic n, Y × X :=
  fun i ↦ (h i).1

@[fun_prop]
private lemma measurable_projLeftHist {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (n : ℕ) : Measurable (projLeftHist (Y := Y) (X := X) n) :=
  measurable_pi_iff.2 fun i ↦ (measurable_pi_apply i).fst

/-- Extend a trajectory prefix on `Finset.Iic b` by one coordinate. -/
def extendPrefix {Z : Type*} (b : ℕ) (p : (Π _ : Finset.Iic b, Z) × Z) :
    Π _ : Finset.Iic (b + 1), Z :=
  fun i ↦ if hi : i.1 ≤ b then p.1 ⟨i.1, Finset.mem_Iic.2 hi⟩ else p.2

/-- Measurability of `extendPrefix`. -/
@[fun_prop]
lemma measurable_extendPrefix {Z : Type*} [MeasurableSpace Z] (b : ℕ) :
    Measurable (extendPrefix (Z := Z) b) :=
  measurable_pi_iff.2 fun i ↦ by
    by_cases hi : i.1 ≤ b
    · simp only [extendPrefix, dite_eq_left hi]
      exact (measurable_pi_apply (⟨i.1, Finset.mem_Iic.2 hi⟩ : Finset.Iic b)).comp measurable_fst
    · simp only [extendPrefix, dite_eq_right hi]
      exact measurable_snd

/-- Extending `frestrictLe b ω` by `ω (b + 1)` recovers `frestrictLe (b + 1) ω`. -/
lemma extendPrefix_frestrictLe {Z : Type*} (b : ℕ) (ω : ℕ → Z) :
    extendPrefix b (frestrictLe b ω, ω (b + 1)) = frestrictLe (b + 1) ω := by
  ext i
  by_cases hi : i.1 ≤ b
  · simp [extendPrefix, hi]
  · have hi_eq : i.1 = b + 1 := by
      have hi_le : i.1 ≤ b + 1 := Finset.mem_Iic.1 i.2
      omega
    simp [extendPrefix, hi_eq]

/-- Value of `extendPrefix` at index `≤ b`. -/
lemma extendPrefix_of_le {Z : Type*} {b : ℕ} {p : (Π _ : Finset.Iic b, Z) × Z}
    {i : Finset.Iic (b + 1)} (hi : i.1 ≤ b) :
    extendPrefix b p i = p.1 ⟨i.1, Finset.mem_Iic.2 hi⟩ :=
  dite_eq_left hi

/-- Value of `extendPrefix` at index `> b`. -/
lemma extendPrefix_of_not_le {Z : Type*} {b : ℕ} {p : (Π _ : Finset.Iic b, Z) × Z}
    {i : Finset.Iic (b + 1)} (hi : ¬ i.1 ≤ b) :
    extendPrefix b p i = p.2 :=
  dite_eq_right hi

/-- Pushforward of `trajMeasure μ₀ κ` at time `0` equals `μ₀`. -/
lemma map_eval_zero_trajMeasure {Z : Type*} [MeasurableSpace Z]
    (μ₀ : Measure Z)
    (κ : (n : ℕ) → Kernel (Π _ : Finset.Iic n, Z) Z) [∀ n, IsMarkovKernel (κ n)] :
    (ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ Z) μ₀ κ).map
      (fun ω ↦ ω 0) = μ₀ := by
  let eval0 : (Π _ : Finset.Iic 0, Z) → Z := fun h ↦ h ⟨0, Finset.mem_Iic.2 le_rfl⟩
  have heval0 : Measurable eval0 := measurable_pi_apply _
  have hcomp : (fun ω : ℕ → Z ↦ ω 0) = eval0 ∘ frestrictLe 0 := rfl
  rw [hcomp, ← Measure.map_map heval0 (measurable_frestrictLe 0),
    ProbabilityTheory.Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe 0),
    ProbabilityTheory.Kernel.traj_map_frestrictLe, ProbabilityTheory.Kernel.partialTraj_self,
    Measure.id_comp, Measure.map_map heval0 (MeasurableEquiv.measurable _)]
  have hid : eval0 ∘ (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ Z)).symm = id := rfl
  rw [hid, Measure.map_id]

/-- One-step disintegration identity for `trajMeasure` along `(frestrictLe b ω, ω (b + 1))`. -/
lemma lintegral_frestrictLe_succ_trajMeasure {Z : Type*} [MeasurableSpace Z]
    (μ₀ : Measure Z) [IsProbabilityMeasure μ₀]
    (κ : (n : ℕ) → Kernel (Π _ : Finset.Iic n, Z) Z) [∀ n, IsMarkovKernel (κ n)]
    (b : ℕ) {F : (Π _ : Finset.Iic b, Z) × Z → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (frestrictLe b ω, ω (b + 1))
        ∂ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ Z) μ₀ κ =
      ∫⁻ ω, (∫⁻ z, F (frestrictLe b ω, z) ∂κ b (frestrictLe b ω))
        ∂ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ Z) μ₀ κ := by
  have hproj : Measurable (fun ω : ℕ → Z ↦ (frestrictLe b ω, ω (b + 1))) :=
    (measurable_frestrictLe b).prodMk (measurable_pi_apply (b + 1))
  have hcp := ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ : ℕ ↦ Z) (μ₀ := μ₀) (κ := κ) (a := b)
  calc ∫⁻ ω, F (frestrictLe b ω, ω (b + 1))
          ∂ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ Z) μ₀ κ
      = ∫⁻ p, F p ∂((ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ Z) μ₀ κ).map
          (fun ω ↦ (frestrictLe b ω, ω (b + 1)))) := (lintegral_map hF hproj).symm
    _ = ∫⁻ p, F p ∂((ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ Z) μ₀ κ).map
          (frestrictLe b) ⊗ₘ κ b) := by rw [← hcp]
    _ = ∫⁻ h, (∫⁻ z, F (h, z) ∂κ b h)
          ∂((ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ Z) μ₀ κ).map
            (frestrictLe b)) := Measure.lintegral_compProd hF
    _ = ∫⁻ ω, (∫⁻ z, F (frestrictLe b ω, z) ∂κ b (frestrictLe b ω))
          ∂ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ Z) μ₀ κ :=
        lintegral_map (by fun_prop) (measurable_frestrictLe b)

private noncomputable def coupledStepKernel {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) (Q : AdaptationPlan Y X) (T : ℕ)
    (K : Kernel ((Y × Y) × (X × X)) (X × X)) (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, (Y × X) × X) ((Y × X) × X) :=
  if hn : n < T then
    ((adaptiveStepKernel P Q n).comap (projLeftHist n) (measurable_projLeftHist n)).map
      (fun p : Y × X ↦ (p, p.2))
  else
    let hn' : T ≤ n := Nat.le_of_not_lt hn
    let Qn := (Q.kernel n).comap (projLeftHist n) (measurable_projLeftHist n)
    let fK : (Π _ : Finset.Iic n, (Y × X) × X) × Y → (Y × Y) × (X × X) :=
      fun p ↦ ((p.2, (p.1 ⟨T, Finset.mem_Iic.2 hn'⟩).1.1),
        ((p.1 ⟨n, Finset.mem_Iic.2 le_rfl⟩).1.2, (p.1 ⟨n, Finset.mem_Iic.2 le_rfl⟩).2))
    have hfK : Measurable fK := by fun_prop
    (Qn ⊗ₖ K.comap fK hfK).map (fun q : Y × (X × X) ↦ ((q.1, q.2.1), q.2.2))

private instance instIsMarkovKernelCoupledStepKernel {Y X : Type*} [MeasurableSpace Y]
    [MeasurableSpace X] (P : Kernel (Y × X) X) [IsMarkovKernel P] (Q : AdaptationPlan Y X)
    (T : ℕ) (K : Kernel ((Y × Y) × (X × X)) (X × X)) [IsMarkovKernel K] (n : ℕ) :
    IsMarkovKernel (coupledStepKernel P Q T K n) := by
  by_cases hn : n < T
  · rw [coupledStepKernel, dite_eq_left hn]; exact Kernel.IsMarkovKernel.map _ (by fun_prop)
  · rw [coupledStepKernel, dite_eq_right hn]; exact Kernel.IsMarkovKernel.map _ (by fun_prop)

private lemma lintegral_coupledStepKernel_of_lt {Y X : Type*} [MeasurableSpace Y]
    [MeasurableSpace X] (P : Kernel (Y × X) X) (Q : AdaptationPlan Y X) (T : ℕ)
    (K : Kernel ((Y × Y) × (X × X)) (X × X)) {n : ℕ} (hn : n < T)
    (h : Π _ : Finset.Iic n, (Y × X) × X) {F : (Y × X) × X → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂coupledStepKernel P Q T K n h =
      ∫⁻ p, F (p, p.2) ∂adaptiveStepKernel P Q n (projLeftHist n h) := by
  rw [coupledStepKernel, dite_eq_left hn,
    Kernel.lintegral_map _ (by fun_prop : Measurable fun p : Y × X ↦ (p, p.2)) h hF,
    Kernel.comap_apply]

private lemma lintegral_coupledStepKernel_of_le {Y X : Type*} [MeasurableSpace Y]
    [MeasurableSpace X] (P : Kernel (Y × X) X) (Q : AdaptationPlan Y X) (T : ℕ)
    (K : Kernel ((Y × Y) × (X × X)) (X × X)) [IsMarkovKernel K] {n : ℕ} (hn : T ≤ n)
    (h : Π _ : Finset.Iic n, (Y × X) × X) {F : (Y × X) × X → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂coupledStepKernel P Q T K n h =
      ∫⁻ γ', (∫⁻ q, F ((γ', q.1), q.2)
        ∂K ((γ', (h ⟨T, Finset.mem_Iic.2 hn⟩).1.1),
          ((h ⟨n, Finset.mem_Iic.2 le_rfl⟩).1.2, (h ⟨n, Finset.mem_Iic.2 le_rfl⟩).2)))
        ∂Q.kernel n (projLeftHist n h) := by
  have hnot : ¬ n < T := not_lt.mpr hn
  have hmap : Measurable (fun q : Y × (X × X) ↦ ((q.1, q.2.1), q.2.2)) := by fun_prop
  rw [coupledStepKernel, dite_eq_right hnot, Kernel.lintegral_map _ hmap h hF]
  exact (Kernel.lintegral_compProd _ _ _ (hF.comp hmap)).trans (by simp [Kernel.comap_apply])

private noncomputable def coupledTrajLaw {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P] (Q : AdaptationPlan Y X) (T : ℕ)
    (K : Kernel ((Y × Y) × (X × X)) (X × X)) [IsMarkovKernel K] (γ₀ : Y) (x₀ : X) :
    Measure (ℕ → (Y × X) × X) :=
  ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ (Y × X) × X)
    (Measure.dirac ((γ₀, x₀), x₀)) (coupledStepKernel P Q T K)

private instance isProbabilityMeasure_coupledTrajLaw {Y X : Type*} [MeasurableSpace Y]
    [MeasurableSpace X] (P : Kernel (Y × X) X) [IsMarkovKernel P] (Q : AdaptationPlan Y X)
    (T : ℕ) (K : Kernel ((Y × Y) × (X × X)) (X × X)) [IsMarkovKernel K] (γ₀ : Y) (x₀ : X) :
    IsProbabilityMeasure (coupledTrajLaw P Q T K γ₀ x₀) := by
  rw [coupledTrajLaw]; infer_instance

private lemma map_frestrictLe_coupledTrajLaw_projLeft {Y X : Type*} [MeasurableSpace Y]
    [MeasurableSpace X] (P : Kernel (Y × X) X) [IsMarkovKernel P] (Q : AdaptationPlan Y X)
    (T : ℕ) (K : Kernel ((Y × Y) × (X × X)) (X × X)) [IsMarkovKernel K]
    (hK_coup : ∀ γ γ' x x', TauCeti.IsCoupling (K ((γ, γ'), (x, x'))) (P (γ, x)) (P (γ', x')))
    (γ₀ : Y) (x₀ : X) (b : ℕ) :
    (coupledTrajLaw P Q T K γ₀ x₀).map (fun ω ↦ frestrictLe b (fun n ↦ (ω n).1)) =
      (adaptiveLaw P Q γ₀ x₀).map (frestrictLe b) := by
  induction b with
  | zero =>
    let eq0 := (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ Y × X)).symm
    have hm1 : Measurable (fun p : (Y × X) × X ↦ eq0 p.1) := eq0.measurable.comp measurable_fst
    have hc : (fun ω : ℕ → (Y × X) × X ↦ frestrictLe 0 (fun n ↦ (ω n).1)) =
        (fun p : (Y × X) × X ↦ eq0 p.1) ∘ (fun ω ↦ ω 0) := by
      ext ω i
      · cases i with | mk v hv => cases Nat.le_zero.1 (Finset.mem_Iic.1 hv); rfl
      · cases i with | mk v hv => cases Nat.le_zero.1 (Finset.mem_Iic.1 hv); rfl
    have ha : (frestrictLe 0 : (ℕ → Y × X) → Π _ : Finset.Iic 0, Y × X) =
        eq0 ∘ (fun ω ↦ ω 0) := by
      ext ω i
      · cases i with | mk v hv => cases Nat.le_zero.1 (Finset.mem_Iic.1 hv); rfl
      · cases i with | mk v hv => cases Nat.le_zero.1 (Finset.mem_Iic.1 hv); rfl
    rw [hc, ha, ← Measure.map_map hm1 (measurable_pi_apply 0),
      ← Measure.map_map eq0.measurable (measurable_pi_apply 0), coupledTrajLaw,
      map_eval_zero_trajMeasure, map_eval_zero_adaptiveLaw, Measure.map_dirac' hm1,
      Measure.map_dirac' eq0.measurable]
  | succ b ih =>
    ext A hA
    have hmeas_c : Measurable (fun ω : ℕ → (Y × X) × X ↦ frestrictLe (b + 1) (fun n ↦ (ω n).1)) :=
      (measurable_frestrictLe (b + 1)).comp
        (measurable_pi_iff.2 fun n ↦ (measurable_pi_apply n).fst)
    rw [Measure.map_apply hmeas_c hA, Measure.map_apply (measurable_frestrictLe (b + 1)) hA,
      ← lintegral_indicator_one (hmeas_c hA),
      ← lintegral_indicator_one ((measurable_frestrictLe (b + 1)) hA)]
    have hInd : Measurable (A.indicator (1 : (Π _ : Finset.Iic (b + 1), Y × X) → ℝ≥0∞)) :=
      measurable_const.indicator hA
    let Fc : (Π _ : Finset.Iic b, (Y × X) × X) × ((Y × X) × X) → ℝ≥0∞ :=
      fun p ↦ A.indicator 1 (extendPrefix b (projLeftHist b p.1, p.2.1))
    let Fa : (Π _ : Finset.Iic b, Y × X) × (Y × X) → ℝ≥0∞ :=
      fun p ↦ A.indicator 1 (extendPrefix b (p.1, p.2))
    have hlhs : (∫⁻ ω, ((fun ω ↦ frestrictLe (b + 1) (fun n ↦ (ω n).1)) ⁻¹' A).indicator
          (1 : (ℕ → (Y × X) × X) → ℝ≥0∞) ω ∂coupledTrajLaw P Q T K γ₀ x₀) =
        ∫⁻ ω, Fc (frestrictLe b ω, ω (b + 1)) ∂coupledTrajLaw P Q T K γ₀ x₀ :=
      lintegral_congr fun ω ↦ by
        change ((fun ω ↦ frestrictLe (b + 1) (fun n ↦ (ω n).1)) ⁻¹' A).indicator 1 ω =
          A.indicator 1 (extendPrefix b (frestrictLe b (fun n ↦ (ω n).1), (ω (b + 1)).1))
        rw [extendPrefix_frestrictLe b (fun n ↦ (ω n).1)]; rfl
    have hrhs : (∫⁻ ω, (frestrictLe (b + 1) ⁻¹' A).indicator (1 : (ℕ → Y × X) → ℝ≥0∞) ω
          ∂adaptiveLaw P Q γ₀ x₀) =
        ∫⁻ ω, Fa (frestrictLe b ω, ω (b + 1)) ∂adaptiveLaw P Q γ₀ x₀ :=
      lintegral_congr fun ω ↦ by
        change (frestrictLe (b + 1) ⁻¹' A).indicator 1 ω =
          A.indicator 1 (extendPrefix b (frestrictLe b ω, ω (b + 1)))
        rw [extendPrefix_frestrictLe b ω]; rfl
    rw [hlhs, hrhs, coupledTrajLaw, lintegral_frestrictLe_succ_trajMeasure _ _ b (by fun_prop),
      lintegral_frestrictLe_succ_adaptiveLaw P Q γ₀ x₀ b (by fun_prop)]
    have hstep_eq : ∀ h : Π _ : Finset.Iic b, (Y × X) × X,
        ∫⁻ z, Fc (h, z) ∂coupledStepKernel P Q T K b h =
          ∫⁻ z, Fa (projLeftHist b h, z) ∂adaptiveStepKernel P Q b (projLeftHist b h) := fun h ↦ by
      by_cases hb : b < T
      · rw [lintegral_coupledStepKernel_of_lt P Q T K hb h (F := fun z ↦ Fc (h, z)) (by fun_prop)]
      · have hb' : T ≤ b := Nat.le_of_not_lt hb
        rw [lintegral_coupledStepKernel_of_le P Q T K hb' h (F := fun z ↦ Fc (h, z)) (by fun_prop),
          lintegral_adaptiveStepKernel P Q b (projLeftHist b h)
            (F := fun z ↦ Fa (projLeftHist b h, z)) (by fun_prop)]
        refine lintegral_congr fun γ' ↦ ?_
        have hcoup := hK_coup γ' (h ⟨T, Finset.mem_Iic.2 hb'⟩).1.1
          (h ⟨b, Finset.mem_Iic.2 le_rfl⟩).1.2 (h ⟨b, Finset.mem_Iic.2 le_rfl⟩).2
        have hInd_s : Measurable (fun x : X ↦
            A.indicator (1 : (Π _ : Finset.Iic (b + 1), Y × X) → ℝ≥0∞)
              (extendPrefix b (projLeftHist b h, (γ', x)))) := by fun_prop
        simpa [Fc, Fa, projLeftHist, lastState_def] using
          hcoup.lintegral_comp_fst hInd_s.aemeasurable
    simp_rw [hstep_eq]
    let g : (Π _ : Finset.Iic b, Y × X) → ℝ≥0∞ :=
      fun h ↦ ∫⁻ z, Fa (h, z) ∂adaptiveStepKernel P Q b h
    have hg : Measurable g := by fun_prop
    have hm : Measurable (fun ω : ℕ → (Y × X) × X ↦ frestrictLe b (fun n ↦ (ω n).1)) :=
      (measurable_projLeftHist b).comp (measurable_frestrictLe b)
    rw [show (∫⁻ ω, g (projLeftHist b (frestrictLe b ω))
          ∂ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ (Y × X) × X)
            (Measure.dirac ((γ₀, x₀), x₀)) (coupledStepKernel P Q T K)) =
        ∫⁻ h, g h ∂((coupledTrajLaw P Q T K γ₀ x₀).map (fun ω ↦ frestrictLe b (fun n ↦ (ω n).1)))
        from (lintegral_map hg hm).symm,
      show (∫⁻ ω, g (frestrictLe b ω) ∂adaptiveLaw P Q γ₀ x₀) =
        ∫⁻ h, g h ∂((adaptiveLaw P Q γ₀ x₀).map (frestrictLe b)) from
        (lintegral_map hg (measurable_frestrictLe b)).symm, ih]

private lemma coupledTrajLaw_pre_freezing_diag {Y X : Type*} [MeasurableSpace Y]
    [MeasurableSpace X] [MeasurableEq X] (P : Kernel (Y × X) X) [IsMarkovKernel P]
    (Q : AdaptationPlan Y X) (T : ℕ) (K : Kernel ((Y × Y) × (X × X)) (X × X))
    [IsMarkovKernel K] (γ₀ : Y) (x₀ : X) {k : ℕ} (hk : k ≤ T) :
    coupledTrajLaw P Q T K γ₀ x₀ {ω | (ω k).1.2 ≠ (ω k).2} = 0 := by
  induction k with
  | zero =>
    have hp : MeasurableSet {p : (Y × X) × X | p.1.2 ≠ p.2} :=
      (measurable_fst.snd.prodMk measurable_snd) measurableSet_diagonal.compl
    rw [show {ω : ℕ → (Y × X) × X | (ω 0).1.2 ≠ (ω 0).2} =
        (fun ω ↦ ω 0) ⁻¹' {p | p.1.2 ≠ p.2} from rfl,
      ← Measure.map_apply (measurable_pi_apply 0) hp, coupledTrajLaw,
      map_eval_zero_trajMeasure, Measure.dirac_apply' _ hp]
    simp
  | succ k _ =>
    have hm : MeasurableSet {ω : ℕ → (Y × X) × X | (ω (k + 1)).1.2 ≠ (ω (k + 1)).2} :=
      ((measurable_pi_apply (k + 1)).fst.snd.prodMk (measurable_pi_apply (k + 1)).snd)
        measurableSet_diagonal.compl
    let F : (Π _ : Finset.Iic k, (Y × X) × X) × ((Y × X) × X) → ℝ≥0∞ :=
      fun p ↦ {q : (Y × X) × X | q.1.2 ≠ q.2}.indicator 1 p.2
    have hF : Measurable F := (measurable_const.indicator
      ((measurable_fst.snd.prodMk measurable_snd) measurableSet_diagonal.compl)).comp measurable_snd
    rw [← lintegral_indicator_one hm, show (∫⁻ ω, {ω : ℕ → (Y × X) × X |
        (ω (k + 1)).1.2 ≠ (ω (k + 1)).2}.indicator (1 : (ℕ → (Y × X) × X) → ℝ≥0∞) ω
          ∂coupledTrajLaw P Q T K γ₀ x₀) =
        ∫⁻ ω, F (frestrictLe k ω, ω (k + 1)) ∂coupledTrajLaw P Q T K γ₀ x₀ from
        lintegral_congr fun ω ↦ by by_cases h : (ω (k + 1)).1.2 ≠ (ω (k + 1)).2 <;> simp [F, h],
      coupledTrajLaw, lintegral_frestrictLe_succ_trajMeasure _ _ k hF]
    have hz : ∀ ω : ℕ → (Y × X) × X,
        ∫⁻ z, F (frestrictLe k ω, z) ∂coupledStepKernel P Q T K k (frestrictLe k ω) = 0 :=
      fun ω ↦ by
        rw [lintegral_coupledStepKernel_of_lt P Q T K (Nat.lt_of_succ_le hk) _
          (F := fun z ↦ F (frestrictLe k ω, z)) (by fun_prop)]; simp [F]
    simp [hz]

private lemma lintegral_coupledTrajLaw_snd_add {Y X : Type*} [MeasurableSpace Y]
    [MeasurableSpace X] [MeasurableEq X] (P : Kernel (Y × X) X) [IsMarkovKernel P]
    (Q : AdaptationPlan Y X) (T : ℕ) (K : Kernel ((Y × Y) × (X × X)) (X × X)) [IsMarkovKernel K]
    (hK_coup : ∀ γ γ' x x', TauCeti.IsCoupling (K ((γ, γ'), (x, x'))) (P (γ, x)) (P (γ', x')))
    (γ₀ : Y) (x₀ : X) (s : ℕ) {G : Y × X → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G ((ω T).1.1, (ω (T + s)).2) ∂coupledTrajLaw P Q T K γ₀ x₀ =
      ∫⁻ ω, G (paramCoord T ω, stateCoord (T + s) ω)
        ∂adaptiveLaw P (frozenAdaptationPlan Q T) γ₀ x₀ := by
  have hpow : ∀ s : ℕ, ∀ {G : Y × X → ℝ≥0∞}, Measurable G →
      ∫⁻ ω, G ((ω T).1.1, (ω (T + s)).2) ∂coupledTrajLaw P Q T K γ₀ x₀ =
        ∫⁻ ω, (∫⁻ y, G ((ω T).1.1, y) ∂(kernelAt P (ω T).1.1 ^ s) (ω T).2)
          ∂coupledTrajLaw P Q T K γ₀ x₀ := by
    intro s; induction s with
    | zero =>
      intro G hG; simp only [Nat.add_zero, pow_zero, Kernel.one_def, Kernel.id_apply]
      exact lintegral_congr fun ω ↦ (lintegral_dirac' _ (hG.comp measurable_prodMk_left)).symm
    | succ s ih =>
      intro G hG
      let F : (Π _ : Finset.Iic (T + s), (Y × X) × X) × ((Y × X) × X) → ℝ≥0∞ :=
        fun p ↦ G ((p.1 ⟨T, Finset.mem_Iic.2 (Nat.le_add_right T s)⟩).1.1, p.2.2)
      rw [show (∫⁻ ω, G ((ω T).1.1, (ω (T + (s + 1))).2) ∂coupledTrajLaw P Q T K γ₀ x₀) =
          ∫⁻ ω, F (frestrictLe (T + s) ω, ω (T + s + 1)) ∂coupledTrajLaw P Q T K γ₀ x₀ from rfl,
        coupledTrajLaw, lintegral_frestrictLe_succ_trajMeasure _ _ (T + s) (by fun_prop)]
      have hstep : ∀ ω : ℕ → (Y × X) × X,
          ∫⁻ z, F (frestrictLe (T + s) ω, z)
            ∂coupledStepKernel P Q T K (T + s) (frestrictLe (T + s) ω) =
          ∫⁻ y, G ((ω T).1.1, y) ∂P ((ω T).1.1, (ω (T + s)).2) := fun ω ↦ by
        rw [lintegral_coupledStepKernel_of_le P Q T K (Nat.le_add_right T s) _
          (F := fun z ↦ F (frestrictLe (T + s) ω, z)) (by fun_prop)]
        have hinner : ∀ γ' : Y, (∫⁻ q, F (frestrictLe (T + s) ω, ((γ', q.1), q.2))
            ∂K ((γ', (frestrictLe (T + s) ω ⟨T, Finset.mem_Iic.2 (Nat.le_add_right T s)⟩).1.1),
              ((frestrictLe (T + s) ω ⟨T + s, Finset.mem_Iic.2 le_rfl⟩).1.2,
                (frestrictLe (T + s) ω ⟨T + s, Finset.mem_Iic.2 le_rfl⟩).2))) =
            ∫⁻ y, G ((ω T).1.1, y) ∂P ((ω T).1.1, (ω (T + s)).2) := fun γ' ↦ by
          have hcoup := hK_coup γ' (ω T).1.1 (ω (T + s)).1.2 (ω (T + s)).2
          simpa [F, frestrictLe_apply] using
            hcoup.lintegral_comp_snd (hG.comp measurable_prodMk_left).aemeasurable
        simp_rw [hinner, lintegral_const, measure_univ, mul_one]
      simp_rw [hstep]
      let G' : Y × X → ℝ≥0∞ := fun p ↦ ∫⁻ y, G (p.1, y) ∂P p
      have hG'_m : Measurable (Function.uncurry fun (p : Y × X) (y : X) ↦ G (p.1, y)) := by fun_prop
      change ∫⁻ ω, G' ((ω T).1.1, (ω (T + s)).2) ∂coupledTrajLaw P Q T K γ₀ x₀ = _
      rw [ih hG'_m.lintegral_kernel_prod_right]
      refine lintegral_congr fun ω ↦ ?_
      have hpow_succ : (kernelAt P (ω T).1.1 ^ (s + 1) : Kernel X X) =
          kernelAt P (ω T).1.1 ∘ₖ (kernelAt P (ω T).1.1 ^ s) := by
        simpa only [Nat.add_comm s 1, pow_one] using Kernel.pow_add (kernelAt P (ω T).1.1) 1 s
      rw [hpow_succ, Kernel.lintegral_comp (κ := kernelAt P (ω T).1.1 ^ s)
        (η := kernelAt P (ω T).1.1) (ω T).2 (g := fun y ↦ G ((ω T).1.1, y))
        (hG.comp measurable_prodMk_left)]
      rfl
  rw [hpow s hG]
  have hae : (fun ω : ℕ → (Y × X) × X ↦
        ∫⁻ y, G ((ω T).1.1, y) ∂(kernelAt P (ω T).1.1 ^ s) (ω T).2) =ᵐ[coupledTrajLaw P Q T K γ₀ x₀]
      fun ω ↦ ∫⁻ y, G ((ω T).1.1, y) ∂(kernelAt P (ω T).1.1 ^ s) (ω T).1.2 := by
    have hae_eq : ∀ᵐ ω ∂coupledTrajLaw P Q T K γ₀ x₀, (ω T).2 = (ω T).1.2 := by
      rw [ae_iff]; convert coupledTrajLaw_pre_freezing_diag P Q T K γ₀ x₀ (le_refl T) using 2
      ext ω; simp [ne_comm]
    filter_upwards [hae_eq] with ω hω; rw [hω]
  rw [lintegral_congr_ae hae]
  let Φ : (Π _ : Finset.Iic T, Y × X) → ℝ≥0∞ :=
    fun h ↦ ∫⁻ y, G ((h ⟨T, Finset.mem_Iic.2 le_rfl⟩).1, y)
      ∂iterSliceKernel P s (h ⟨T, Finset.mem_Iic.2 le_rfl⟩)
  have hΦ : Measurable Φ :=
    (by fun_prop : Measurable (Function.uncurry fun (p : Y × X) (y : X) ↦
      G (p.1, y))).lintegral_kernel_prod_right.comp (measurable_pi_apply _)
  have hm : Measurable (fun ω : ℕ → (Y × X) × X ↦ frestrictLe T (fun n ↦ (ω n).1)) :=
    (measurable_frestrictLe T).comp (measurable_pi_iff.2 fun n ↦ (measurable_pi_apply n).fst)
  rw [show (∫⁻ ω, ∫⁻ y, G ((ω T).1.1, y) ∂(kernelAt P (ω T).1.1 ^ s) (ω T).1.2
        ∂coupledTrajLaw P Q T K γ₀ x₀) =
      ∫⁻ h, Φ h ∂((coupledTrajLaw P Q T K γ₀ x₀).map
        (fun ω ↦ frestrictLe T (fun n ↦ (ω n).1))) from by
      rw [lintegral_map hΦ hm]; refine lintegral_congr fun ω ↦ ?_
      simp only [Φ, frestrictLe_apply]
      rw [show (ω T).1 = ((ω T).1.1, (ω T).1.2) from rfl, iterSliceKernel_apply],
    map_frestrictLe_coupledTrajLaw_projLeft P Q T K hK_coup γ₀ x₀ T,
    ← show (∫⁻ ω, ∫⁻ y, G (paramCoord T ω, y) ∂(kernelAt P (paramCoord T ω) ^ s)
        (stateCoord T ω) ∂adaptiveLaw P Q γ₀ x₀) =
      ∫⁻ h, Φ h ∂((adaptiveLaw P Q γ₀ x₀).map (frestrictLe T)) from by
      rw [lintegral_map hΦ (measurable_frestrictLe T)]; refine lintegral_congr fun ω ↦ ?_
      simp only [Φ, frestrictLe_apply, paramCoord_apply, stateCoord_apply]
      rw [show ω T = ((ω T).1, (ω T).2) from rfl, iterSliceKernel_apply]]
  exact (lintegral_frozenAdaptationPlan_add P Q γ₀ x₀ T s hG).symm

private lemma map_snd_coupledTrajLaw_add {Y X : Type*} [MeasurableSpace Y]
    [MeasurableSpace X] [MeasurableEq X] (P : Kernel (Y × X) X) [IsMarkovKernel P]
    (Q : AdaptationPlan Y X) (T : ℕ) (K : Kernel ((Y × Y) × (X × X)) (X × X)) [IsMarkovKernel K]
    (hK_coup : ∀ γ γ' x x', TauCeti.IsCoupling (K ((γ, γ'), (x, x'))) (P (γ, x)) (P (γ', x')))
    (γ₀ : Y) (x₀ : X) (s : ℕ) :
    (coupledTrajLaw P Q T K γ₀ x₀).map (fun ω ↦ (ω (T + s)).2) =
      adaptiveMarginal P (frozenAdaptationPlan Q T) γ₀ x₀ (T + s) := by
  ext A hA
  rw [Measure.map_apply ((measurable_pi_apply (T + s)).snd) hA,
    adaptiveMarginal_def, Measure.map_apply (measurable_stateCoord (T + s)) hA,
    ← lintegral_indicator_one (((measurable_pi_apply (T + s)).snd) hA),
    ← lintegral_indicator_one ((measurable_stateCoord (T + s)) hA)]
  exact lintegral_coupledTrajLaw_snd_add P Q T K hK_coup γ₀ x₀ s
    ((measurable_const.indicator hA).comp measurable_snd)

private lemma probTVDist_param_add_le_of_good {Y X : Type*} [MeasurableSpace Y]
    [MeasurableSpace X] [MeasurableEq X] (P : Kernel (Y × X) X) [IsMarkovKernel P]
    {G : ℕ → ℝ} (hG_anti : StrictAnti G) {s_ε : ℕ} {ω : ℕ → Y × X}
    (hω : ∀ (x : X) (k : ℕ), s_ε ≤ k →
      probTVDist (P (paramCoord (k + 1) ω, x)) (P (paramCoord k ω, x)) ≤ G k)
    {T : ℕ} (hT : s_ε ≤ T) (s : ℕ) (x : X) :
    probTVDist (P (paramCoord (T + s) ω, x)) (P (paramCoord T ω, x)) ≤ s * G T := by
  induction s with
  | zero => simp
  | succ s ih =>
    have htri := probTVDist_triangle
      (P (paramCoord (T + (s + 1)) ω, x)) (P (paramCoord (T + s) ω, x)) (P (paramCoord T ω, x))
    have hstep := hω x (T + s) (hT.trans (Nat.le_add_right T s))
    rw [Nat.add_assoc T s 1] at hstep
    have hanti : G (T + s) ≤ G T := hG_anti.antitone (Nat.le_add_right T s)
    push_cast; linarith

private lemma coupledTrajLaw_disagree_step {Y X : Type*} [MeasurableSpace Y]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P] (Q : AdaptationPlan Y X) (T : ℕ)
    (K : Kernel ((Y × Y) × (X × X)) (X × X)) [IsMarkovKernel K]
    (hK_ne : ∀ γ γ' x x', K ((γ, γ'), (x, x')) {p : X × X | p.1 ≠ p.2} =
      ENNReal.ofReal (probTVDist (P (γ, x)) (P (γ', x'))))
    (γ₀ : Y) (x₀ : X) (η : ℝ) (s : ℕ) :
    coupledTrajLaw P Q T K γ₀ x₀ {ω | (ω (T + s)).1.2 = (ω (T + s)).2 ∧
        probTVDist (P ((ω (T + s + 1)).1.1, (ω (T + s)).1.2))
          (P ((ω T).1.1, (ω (T + s)).1.2)) ≤ η ∧
        (ω (T + s + 1)).1.2 ≠ (ω (T + s + 1)).2} ≤ ENNReal.ofReal η := by
  have hdiag : MeasurableSet {p : X × X | p.1 ≠ p.2} := by
    have hd : {p : X × X | p.1 ≠ p.2} = (diagonal X)ᶜ := by ext ⟨x, y⟩; simp
    rw [hd]; exact measurableSet_diagonal.compl
  have hbad_meas : MeasurableSet {p : (Π _ : Finset.Iic (T + s), (Y × X) × X) × ((Y × X) × X) |
      (p.1 ⟨T + s, Finset.mem_Iic.2 le_rfl⟩).1.2 = (p.1 ⟨T + s, Finset.mem_Iic.2 le_rfl⟩).2 ∧
        probTVDist (P (p.2.1.1, (p.1 ⟨T + s, Finset.mem_Iic.2 le_rfl⟩).1.2))
          (P ((p.1 ⟨T, Finset.mem_Iic.2 (Nat.le_add_right T s)⟩).1.1,
            (p.1 ⟨T + s, Finset.mem_Iic.2 le_rfl⟩).1.2)) ≤ η ∧ p.2.1.2 ≠ p.2.2} :=
    ((by fun_prop : Measurable fun p : (Π _ : Finset.Iic (T + s), (Y × X) × X) × ((Y × X) × X) ↦
        ((p.1 ⟨T + s, Finset.mem_Iic.2 le_rfl⟩).1.2,
          (p.1 ⟨T + s, Finset.mem_Iic.2 le_rfl⟩).2)) measurableSet_diagonal).inter
      (((measurable_probTVDist_kernel (P.comap _ (by fun_prop))
          (P.comap _ (by fun_prop))) measurableSet_Iic).inter
        ((by fun_prop : Measurable fun p : (Π _ : Finset.Iic (T + s), (Y × X) × X) × ((Y × X) × X) ↦
          (p.2.1.2, p.2.2)) hdiag))
  let F : (Π _ : Finset.Iic (T + s), (Y × X) × X) × ((Y × X) × X) → ℝ≥0∞ :=
    {p | (p.1 ⟨T + s, Finset.mem_Iic.2 le_rfl⟩).1.2 = (p.1 ⟨T + s, Finset.mem_Iic.2 le_rfl⟩).2 ∧
      probTVDist (P (p.2.1.1, (p.1 ⟨T + s, Finset.mem_Iic.2 le_rfl⟩).1.2))
        (P ((p.1 ⟨T, Finset.mem_Iic.2 (Nat.le_add_right T s)⟩).1.1,
          (p.1 ⟨T + s, Finset.mem_Iic.2 le_rfl⟩).1.2)) ≤ η ∧ p.2.1.2 ≠ p.2.2}.indicator 1
  have hm_pre : MeasurableSet {ω : ℕ → (Y × X) × X | (ω (T + s)).1.2 = (ω (T + s)).2 ∧
      probTVDist (P ((ω (T + s + 1)).1.1, (ω (T + s)).1.2))
        (P ((ω T).1.1, (ω (T + s)).1.2)) ≤ η ∧ (ω (T + s + 1)).1.2 ≠ (ω (T + s + 1)).2} :=
    hbad_meas.preimage (by fun_prop : Measurable fun ω : ℕ → (Y × X) × X ↦
      (frestrictLe (T + s) ω, ω (T + s + 1)))
  have hEq : (∫⁻ ω, {ω : ℕ → (Y × X) × X | (ω (T + s)).1.2 = (ω (T + s)).2 ∧
        probTVDist (P ((ω (T + s + 1)).1.1, (ω (T + s)).1.2))
          (P ((ω T).1.1, (ω (T + s)).1.2)) ≤ η ∧
        (ω (T + s + 1)).1.2 ≠ (ω (T + s + 1)).2}.indicator
        (1 : (ℕ → (Y × X) × X) → ℝ≥0∞) ω ∂coupledTrajLaw P Q T K γ₀ x₀) =
      ∫⁻ ω, F (frestrictLe (T + s) ω, ω (T + s + 1)) ∂coupledTrajLaw P Q T K γ₀ x₀ := rfl
  have hF : Measurable F := measurable_const.indicator hbad_meas
  rw [← lintegral_indicator_one hm_pre, hEq, coupledTrajLaw,
    lintegral_frestrictLe_succ_trajMeasure _ _ (T + s) hF]
  refine (lintegral_mono fun ω ↦ ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
  rw [lintegral_coupledStepKernel_of_le P Q T K (Nat.le_add_right T s) _
    (F := fun z ↦ F (frestrictLe (T + s) ω, z)) (by fun_prop)]
  refine (lintegral_mono fun γ' ↦ ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
  by_cases hcond : (ω (T + s)).1.2 = (ω (T + s)).2 ∧
      probTVDist (P (γ', (ω (T + s)).1.2)) (P ((ω T).1.1, (ω (T + s)).1.2)) ≤ η
  · refine (?_ : _ ≤ K ((γ', (ω T).1.1), ((ω (T + s)).1.2, (ω (T + s)).2))
        {q : X × X | q.1 ≠ q.2}).trans ?_
    · rw [← lintegral_indicator_one hdiag]
      refine lintegral_mono fun q ↦ ?_
      by_cases hq : q.1 ≠ q.2
      · rw [indicator_of_mem hq]; exact indicator_apply_le fun _ ↦ le_rfl
      · simp [F, hq]
    · rw [hK_ne, ← hcond.1]; exact ENNReal.ofReal_le_ofReal hcond.2
  · simp [show ∀ q : X × X, F (frestrictLe (T + s) ω, ((γ', q.1), q.2)) = 0 from fun q ↦ by
      dsimp only [F]
      exact indicator_of_notMem (by
        simp only [mem_ofPred_eq, frestrictLe_apply]; exact fun h ↦ hcond ⟨h.1, h.2.1⟩) 1]

/-- **Finite-freezing coupling bound**: under quantitative diminishing adaptation with witness
`(s_ε, B_ε)` for `ε ∈ (0, 1)`, setting `T = s_ε + invDecayStep G (t ^ 2 / ε)` gives
`probTVDist (adaptiveMarginal P Q γ₀ x₀ (T + t))
(adaptiveMarginal P (frozenAdaptationPlan Q T) γ₀ x₀ (T + t)) ≤ 2 * ε` for every `t : ℕ`. -/
theorem probTVDist_adaptiveMarginal_frozenAdaptationPlan_sub_le {Y X : Type*}
    [MeasurableSpace Y] [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P] (Q : AdaptationPlan Y X) (γ₀ : Y) (x₀ : X)
    {G : ℕ → ℝ} (hG_pos : ∀ t, 0 < G t) (hG_anti : StrictAnti G)
    (hG_zero : Tendsto G atTop (𝓝 0)) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    {s_ε : ℕ} {B_ε : Set (ℕ → Y × X)} (hB_prob : 1 - ε ≤ (adaptiveLaw P Q γ₀ x₀).real B_ε)
    (hB_da : ∀ ω ∈ B_ε, ∀ (x : X) (t : ℕ), s_ε ≤ t →
      probTVDist (P (paramCoord (t + 1) ω, x)) (P (paramCoord t ω, x)) ≤ G t)
    (t : ℕ) :
    let T := s_ε + invDecayStep G ((t : ℝ) ^ 2 / ε)
    probTVDist (adaptiveMarginal P Q γ₀ x₀ (T + t))
      (adaptiveMarginal P (frozenAdaptationPlan Q T) γ₀ x₀ (T + t)) ≤ 2 * ε := by
  dsimp only
  let T := s_ε + invDecayStep G ((t : ℝ) ^ 2 / ε)
  rcases eq_or_ne t 0 with rfl | ht_pos_nat
  · have hmar : adaptiveMarginal P (frozenAdaptationPlan Q T) γ₀ x₀ (T + 0) =
        adaptiveMarginal P Q γ₀ x₀ (T + 0) := by
      simp only [Nat.add_zero, adaptiveMarginal_def]
      have hevalT : (stateCoord T : (ℕ → Y × X) → X) = Prod.snd ∘ fun ω ↦ ω T := rfl
      rw [hevalT, ← Measure.map_map measurable_snd (measurable_pi_apply T),
        ← Measure.map_map measurable_snd (measurable_pi_apply T),
        map_eval_adaptiveLaw_frozenAdaptationPlan]
    rw [hmar, probTVDist_self]; linarith [hε.1]
  · have ht_real_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht_pos_nat)
    have hGT_le : G T ≤ ε / (t : ℝ) ^ 2 := by
      simpa [T, one_div_div] using le_one_div_of_invDecayStep_le hG_pos hG_zero hG_anti
        (Nat.le_add_left (invDecayStep G ((t : ℝ) ^ 2 / ε)) s_ε)
        (div_pos (pow_pos ht_real_pos 2) hε.1)
    have htGT_le : (t : ℝ) * G T ≤ ε / t :=
      (mul_le_mul_of_nonneg_left hGT_le ht_real_pos.le).trans_eq (by field_simp [ht_real_pos.ne'])
    obtain ⟨K, _, hK_prop⟩ := exists_optimalTVCouplingKernel P
    have hK_coup : ∀ γ γ' x x', TauCeti.IsCoupling (K ((γ, γ'), (x, x'))) (P (γ, x)) (P (γ', x')) :=
      fun γ γ' x x' ↦ (hK_prop γ γ' x x').1
    have hK_ne : ∀ γ γ' x x', K ((γ, γ'), (x, x')) {p : X × X | p.1 ≠ p.2} =
        ENNReal.ofReal (probTVDist (P (γ, x)) (P (γ', x'))) := fun γ γ' x x' ↦ by
      have htv := (hK_prop γ γ' x x').2.1
      rw [show probTVDist (P (γ, x)) (P (γ', x')) =
        (K ((γ, γ'), (x, x'))).real {p : X × X | p.1 ≠ p.2} by
          rw [probTVDist_eq_tvDist_div_two]; linarith, ofReal_measureReal]
    let μc := coupledTrajLaw P Q T K γ₀ x₀
    have hcoup_Tt : TauCeti.IsCoupling (μc.map fun ω ↦ ((ω (T + t)).1.2, (ω (T + t)).2))
        (adaptiveMarginal P Q γ₀ x₀ (T + t))
        (adaptiveMarginal P (frozenAdaptationPlan Q T) γ₀ x₀ (T + t)) := by
      refine ⟨?_, ?_⟩
      · rw [Measure.fst_map_prodMk (by fun_prop) (by fun_prop),
          show (fun ω : ℕ → (Y × X) × X ↦ (ω (T + t)).1.2) =
            (lastState (T + t)) ∘ (fun ω ↦ frestrictLe (T + t) (fun n ↦ (ω n).1)) from rfl,
          ← Measure.map_map (measurable_lastState (T + t)) (by fun_prop),
          map_frestrictLe_coupledTrajLaw_projLeft P Q T K hK_coup γ₀ x₀ (T + t),
          Measure.map_map (measurable_lastState (T + t)) (measurable_frestrictLe (T + t))]; rfl
      · rw [Measure.snd_map_prodMk (by fun_prop) (by fun_prop)]
        exact map_snd_coupledTrajLaw_add P Q T K hK_coup γ₀ x₀ t
    refine (probTVDist_le_of_isCoupling hcoup_Tt).trans ?_
    have hdiag_meas : MeasurableSet {p : X × X | p.1 ≠ p.2} := by
      have hd : {p : X × X | p.1 ≠ p.2} = (diagonal X)ᶜ := by ext ⟨x, y⟩; simp
      rw [hd]; exact measurableSet_diagonal.compl
    rw [show (μc.map fun ω ↦ ((ω (T + t)).1.2, (ω (T + t)).2)).real {p : X × X | p.1 ≠ p.2} =
        μc.real {ω | (ω (T + t)).1.2 ≠ (ω (T + t)).2} from
      map_measureReal_apply (by fun_prop) hdiag_meas]
    let stepGood (k : ℕ) : Set (ℕ → Y × X) :=
      {ω | probTVDist (P (paramCoord (T + k) ω, stateCoord (T + k - 1) ω))
        (P (paramCoord T ω, stateCoord (T + k - 1) ω)) ≤ ε / t}
    let D_left (s : ℕ) : Set (ℕ → Y × X) := ⋂ k ∈ Icc 1 s, stepGood k
    let D (s : ℕ) : Set (ℕ → (Y × X) × X) := (fun ω n ↦ (ω n).1) ⁻¹' D_left s
    have hD_meas : MeasurableSet (D t) :=
      (MeasurableSet.biInter (to_countable (Icc 1 t)) fun _ _ ↦
        (measurable_probTVDist_kernel (P.comap _ (by fun_prop))
          (P.comap _ (by fun_prop))) measurableSet_Iic).preimage (by fun_prop)
    have hB_sub : B_ε ⊆ D_left t := fun ω hω ↦ by
      simp only [D_left, mem_iInter, mem_Icc, stepGood, mem_ofPred_eq]
      exact fun k hk ↦ (probTVDist_param_add_le_of_good P hG_anti (hB_da ω hω)
        (Nat.le_add_right s_ε _) k (stateCoord (T + k - 1) ω)).trans
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk.2) (hG_pos T).le).trans htGT_le)
    let D_fin : Set (Π _ : Finset.Iic (T + t), Y × X) :=
      ⋂ k ∈ Icc 1 t, {h | probTVDist
        (P ((h ⟨min (T + k) (T + t), Finset.mem_Iic.2 (min_le_right _ _)⟩).1,
            (h ⟨min (T + k - 1) (T + t), Finset.mem_Iic.2 (min_le_right _ _)⟩).2))
        (P ((h ⟨T, Finset.mem_Iic.2 (Nat.le_add_right T t)⟩).1,
            (h ⟨min (T + k - 1) (T + t), Finset.mem_Iic.2 (min_le_right _ _)⟩).2)) ≤ ε / t}
    have hD_fin_meas : MeasurableSet D_fin :=
      MeasurableSet.biInter (to_countable (Icc 1 t)) fun _ _ ↦
        (measurable_probTVDist_kernel (P.comap _ (by fun_prop))
          (P.comap _ (by fun_prop))) measurableSet_Iic
    have hDt_pre : D_left t = frestrictLe (T + t) ⁻¹' D_fin := by
      ext ω; simp only [D_left, D_fin, stepGood, mem_preimage, mem_iInter, mem_Icc,
        mem_ofPred_eq, frestrictLe_apply]
      refine forall₂_congr fun k hk ↦ ?_
      have hk1 : min (T + k) (T + t) = T + k := min_eq_left (Nat.add_le_add_left hk.2 T)
      have hk2 : min (T + k - 1) (T + t) = T + k - 1 := min_eq_left (by omega)
      simp [hk1, hk2, paramCoord_apply, stateCoord_apply]
    have hD_compl : μc.real (D t)ᶜ ≤ ε := by
      have hD_prob : 1 - ε ≤ μc.real (D t) := by
        rw [show D t = (fun ω : ℕ → (Y × X) × X ↦ frestrictLe (T + t) (fun n ↦ (ω n).1)) ⁻¹' D_fin
            from by ext ω; simp [D, hDt_pre],
          ← map_measureReal_apply (by fun_prop) hD_fin_meas,
          map_frestrictLe_coupledTrajLaw_projLeft P Q T K hK_coup γ₀ x₀ (T + t),
          map_measureReal_apply (measurable_frestrictLe (T + t)) hD_fin_meas, ← hDt_pre]
        exact hB_prob.trans (measureReal_mono hB_sub)
      have hsum := measureReal_add_measureReal_compl (μ := μc) hD_meas
      rw [probReal_univ] at hsum; linarith
    have hstep_disagree : ∀ s : ℕ,
        μc.real (D s ∩ {ω | (ω (T + s)).1.2 ≠ (ω (T + s)).2}) ≤ (s : ℝ) * (ε / t) := by
      intro s; induction s with
      | zero =>
        have hzero : μc (D 0 ∩ {ω | (ω T).1.2 ≠ (ω T).2}) = 0 :=
          measure_mono_null inter_subset_right
            (coupledTrajLaw_pre_freezing_diag P Q T K γ₀ x₀ (le_refl T))
        simp [measureReal_def, hzero]
      | succ s ih =>
        have hinc : D (s + 1) ∩ {ω | (ω (T + (s + 1))).1.2 ≠ (ω (T + (s + 1))).2} ⊆
            (D s ∩ {ω | (ω (T + s)).1.2 ≠ (ω (T + s)).2}) ∪
              {ω | (ω (T + s)).1.2 = (ω (T + s)).2 ∧
                probTVDist (P ((ω (T + s + 1)).1.1, (ω (T + s)).1.2))
                  (P ((ω T).1.1, (ω (T + s)).1.2)) ≤ ε / t ∧
                (ω (T + s + 1)).1.2 ≠ (ω (T + s + 1)).2} := by
          intro ω ⟨hωD, hωne⟩
          by_cases hprev : (ω (T + s)).1.2 = (ω (T + s)).2
          · refine Or.inr ⟨hprev, ?_, hωne⟩
            simp only [D, D_left, mem_preimage, mem_iInter, mem_Icc, stepGood,
              mem_ofPred_eq] at hωD
            simpa [paramCoord_apply, stateCoord_apply, add_assoc] using
              hωD (s + 1) ⟨Nat.le_add_left 1 s, le_rfl⟩
          · refine Or.inl ⟨?_, hprev⟩
            simp only [D, D_left, mem_preimage, mem_iInter, mem_Icc] at hωD ⊢
            exact fun k hk ↦ hωD k ⟨hk.1, Nat.le_succ_of_le hk.2⟩
        have hunion_le := (measureReal_mono (μ := μc) hinc).trans (measureReal_union_le _ _)
        have hbad_le := ENNReal.toReal_mono ENNReal.ofReal_ne_top
          (coupledTrajLaw_disagree_step P Q T K hK_ne γ₀ x₀ (ε / t) s)
        rw [ENNReal.toReal_ofReal (div_nonneg hε.1.le ht_real_pos.le), ← measureReal_def] at hbad_le
        push_cast; linarith
    have hsplit : {ω : ℕ → (Y × X) × X | (ω (T + t)).1.2 ≠ (ω (T + t)).2} ⊆
        (D t)ᶜ ∪ (D t ∩ {ω | (ω (T + t)).1.2 ≠ (ω (T + t)).2}) := by
      intro ω hω; by_cases hωD : ω ∈ D t <;> [exact Or.inr ⟨hωD, hω⟩; exact Or.inl hωD]
    have htot := (measureReal_mono (μ := μc) hsplit).trans (measureReal_union_le _ _)
    have htt : (t : ℝ) * (ε / t) = ε := by field_simp [ht_real_pos.ne']
    linarith [hstep_disagree t]

end FiniteFreezingCoupling

end Papers.arxiv_2411_17084
