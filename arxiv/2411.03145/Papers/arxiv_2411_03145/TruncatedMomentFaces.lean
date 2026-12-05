module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. di Dio, "Absolutely Continuous
   Representing Measures of Moment Sequences with an Emphasis on the Regularity of the
   Densities", arXiv:2411.03145v1, https://arxiv.org/abs/2411.03145. Original paper copyright
   (c) 2024 Philipp J. di Dio, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2411_03145.TruncatedMoments

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Density
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Ambrozie's Truncated Polynomial Moment Characterization and Proper Boundary Faces

Formalizes Ambrozie's truncated polynomial moment corollary (`\label{cor:ambrosie}`, ll. 378–391)
and the Section 2.6 boundary face reduction (`\label{sec:truncated}`, ll. 459–463) of Philipp J.
di Dio, *"Absolutely Continuous Representing Measures of Moment Sequences with an Emphasis on the
Regularity of the Densities"* (`arXiv:2411.03145v1`), proved under standard Lean axioms.

## Main declarations

* Ambrozie's characterization: `polyRestrictedSubspace`, `continuous_coe_polyRestrictedSubspace`,
  `ambrozie_zero_density_counterexample`, `ambrozie_interior_iff_exists_l1_density`.
* Boundary supporting faces: `restrictSubspace`, `restrictSubspaceLinearMap`,
  `mem_truncatedMomentCone_inter_frontier_iff`, `exists_proper_measurable_face_of_mem_frontier`,
  `exists_l1_density_on_proper_face_of_mem_frontier`,
  `exists_smooth_density_on_proper_face_of_mem_frontier`,
  `exists_compactSmooth_density_on_proper_face_of_mem_frontier`, `affinePolyUnitSubspace`,
  `exists_boundary_face_nondegenerate_witness`.

## Source correspondence (`main.tex`)

`\label{cor:ambrosie}` (ll. 378–391) and Sec. 2.6 (ll. 459–463).

## Formalization notes

* `\label{cor:ambrosie}`: `(ii)` omits `0 < ∫ ρ`, refuted by `ρ = 0` on `closedBall 0 1 ⊆ ℝ¹`
  with `I = {0}` (`ambrozie_zero_density_counterexample`).
-/

public section

namespace Papers.arxiv_2411_03145

open MeasureTheory Filter Function Metric Set Topology
open scoped ENNReal NNReal ContDiff

private noncomputable def natIooSeq (m : ℕ) : Set.Ioo (0 : ℝ) 1 :=
  ⟨1 / (m + 2 : ℝ), ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩⟩
private lemma tendsto_natIooSeq : Tendsto (fun m : ℕ ↦ (natIooSeq m : ℝ)) atTop (𝓝 0) :=
  ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
    fun m ↦ by dsimp [natIooSeq]; push_cast; ring
private lemma integrable_withDensity_ofReal_iff' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ρ : α → ℝ} (hρ_aem : AEMeasurable ρ μ) (hρ₀ : ∀ x, 0 ≤ ρ x) {g : α → ℝ} :
    Integrable g (μ.withDensity fun x ↦ ENNReal.ofReal (ρ x)) ↔
      Integrable (fun x ↦ g x * ρ x) μ :=
  (TauCeti.Probability.integrable_withDensity_ofReal_iff hρ_aem (.of_forall hρ₀)).trans
    (integrable_congr (.of_forall fun _ ↦ by simp [smul_eq_mul, mul_comm]))
private lemma integral_withDensity_ofReal' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ρ : α → ℝ} (hρ_aem : AEMeasurable ρ μ) (hρ₀ : ∀ x, 0 ≤ ρ x) (g : α → ℝ) :
    (∫ x, g x ∂μ.withDensity fun x ↦ ENNReal.ofReal (ρ x)) = ∫ x, g x * ρ x ∂μ := by
  rw [TauCeti.Probability.integral_withDensity_ofReal hρ_aem (.of_forall hρ₀)]
  exact integral_congr_ae (.of_forall fun _ ↦ by simp [smul_eq_mul, mul_comm])

/-! ### 4. Ambrozie's Truncated Polynomial Moment Characterization -/
section AmbrozieCorollary
/-- The finite-dimensional subspace `span {x ↦ ∏ j, x_j^{α_j} | α ∈ I}` on `X ⊆ ℝⁿ`. -/
noncomputable def polyRestrictedSubspace {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (I : Finset (Fin n → ℕ)) : Submodule ℝ (X → ℝ) :=
  Submodule.span ℝ ((fun (α : Fin n → ℕ) (x : X) ↦ ∏ j : Fin n, x.1 j ^ α j) '' (I : Set _))
theorem polyRestrictedSubspace_def {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (I : Finset (Fin n → ℕ)) : polyRestrictedSubspace X I = Submodule.span ℝ
      ((fun (α : Fin n → ℕ) (x : X) ↦ ∏ j : Fin n, x.1 j ^ α j) '' (I : Set _)) := by rfl
@[simp, grind =] theorem mem_polyRestrictedSubspace_iff {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {I : Finset (Fin n → ℕ)} {f : X → ℝ} :
    f ∈ polyRestrictedSubspace X I ↔ f ∈ Submodule.span ℝ
      ((fun (α : Fin n → ℕ) (x : X) ↦ ∏ j : Fin n, x.1 j ^ α j) '' (I : Set _)) := by
  rw [polyRestrictedSubspace_def]
instance instFiniteDimensionalPolyRestrictedSubspace {n : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n))) (I : Finset (Fin n → ℕ)) :
    FiniteDimensional ℝ (polyRestrictedSubspace X I) := by
  rw [polyRestrictedSubspace_def]
  exact FiniteDimensional.span_of_finite ℝ (I.finite_toSet.image _)
private lemma exists_mvPolynomial_of_mem_polyRestrictedSubspace {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {I : Finset (Fin n → ℕ)}
    (f : polyRestrictedSubspace X I) :
    ∃ P : MvPolynomial (Fin n) ℝ, ∀ x : X,
      (f : X → ℝ) x = MvPolynomial.eval (fun j ↦ x.1 j) P := by
  rcases f with ⟨g, hg⟩; change ∃ P, ∀ x : X, g x = _; rw [mem_polyRestrictedSubspace_iff] at hg
  induction hg using Submodule.span_induction with
  | mem _ hh => rcases hh with ⟨α, _, rfl⟩
                exact ⟨∏ j : Fin n, MvPolynomial.X j ^ α j, fun _ ↦ by simp [map_prod]⟩
  | zero => exact ⟨0, fun _ ↦ by simp⟩
  | add _ _ _ _ hf₁ hf₂ =>
    rcases hf₁ with ⟨P₁, hP₁⟩; rcases hf₂ with ⟨P₂, hP₂⟩
    exact ⟨P₁ + P₂, fun x ↦ by simp [hP₁ x, hP₂ x]⟩
  | smul c _ _ hf₁ =>
    rcases hf₁ with ⟨P₁, hP₁⟩; exact ⟨MvPolynomial.C c * P₁, fun x ↦ by simp [hP₁ x]⟩
/-- Every function in `polyRestrictedSubspace X I` is continuous on `X`. -/
theorem continuous_coe_polyRestrictedSubspace {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {I : Finset (Fin n → ℕ)} (f : polyRestrictedSubspace X I) : Continuous (f : X → ℝ) := by
  obtain ⟨P, hP⟩ := exists_mvPolynomial_of_mem_polyRestrictedSubspace f; rw [funext hP]
  exact (MvPolynomial.continuous_eval (p := P)).comp (continuous_pi fun j ↦
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).comp continuous_subtype_val)
private lemma volume_mvPolynomial_zero_set_pi :
    ∀ {n : ℕ} {P : MvPolynomial (Fin n) ℝ}, P ≠ 0 →
      (volume : Measure (Fin n → ℝ)) {x : Fin n → ℝ | MvPolynomial.eval x P = 0} = 0
  | 0, P, hP => by
    let e := MvPolynomial.isEmptyAlgEquiv ℝ (Fin 0)
    have hc : e P ≠ 0 := fun h0 ↦ hP (e.injective (h0.trans (map_zero e).symm))
    rw [show {x : Fin 0 → ℝ | MvPolynomial.eval x P = 0} = ∅ by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rw [show P = MvPolynomial.C (e P) by
        rw [← MvPolynomial.isEmptyAlgEquiv_symm_apply ℝ (e P), e.symm_apply_apply],
        MvPolynomial.eval_C]; exact hc, measure_empty]
  | n + 1, P, hP => by
    let Q := MvPolynomial.finSuccEquiv ℝ n P
    have hQ : Q ≠ 0 :=
      fun h0 ↦ hP ((MvPolynomial.finSuccEquiv ℝ n).injective (h0.trans (map_zero _).symm))
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
    have hmp : MeasurePreserving e (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
    let S : Set (Fin (n + 1) → ℝ) := {x | MvPolynomial.eval x P = 0}
    have hS : MeasurableSet S :=
      isClosed_singleton.measurableSet.preimage (MvPolynomial.continuous_eval (p := P)).measurable
    rw [← hmp.measure_preimage hS.nullMeasurableSet,
      Measure.prod_apply_symm (hS.preimage e.measurable)]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [compl_mem_ae_iff.mpr (volume_mvPolynomial_zero_set_pi
      (Polynomial.leadingCoeff_ne_zero.mpr hQ))] with y hy
    let q : Polynomial ℝ := Polynomial.map (MvPolynomial.eval y) Q
    have hq_ne : q ≠ 0 := fun hq0 ↦ hy (by
      simpa [q, Polynomial.coeff_map] using
        congrArg (fun r : Polynomial ℝ ↦ r.coeff Q.natDegree) hq0)
    refine measure_mono_null (fun t (ht : MvPolynomial.eval (e (t, y)) P = 0) ↦ ?_)
      (q.roots.toFinset.finite_toSet.measure_zero volume)
    rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons t y,
      MvPolynomial.eval_eq_eval_mv_eval'] at ht
    simpa [Polynomial.mem_roots hq_ne] using ht
private lemma volume_mvPolynomial_zero_set_euclidean {n : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (hP : P ≠ 0) : (volume : Measure (EuclideanSpace ℝ (Fin n)))
      {x : EuclideanSpace ℝ (Fin n) | MvPolynomial.eval (fun j ↦ x j) P = 0} = 0 := by
  let S : Set (Fin n → ℝ) := {y | MvPolynomial.eval y P = 0}
  have hS : MeasurableSet S :=
    isClosed_singleton.measurableSet.preimage (MvPolynomial.continuous_eval (p := P)).measurable
  rw [show {x : EuclideanSpace ℝ (Fin n) | MvPolynomial.eval (fun j ↦ x j) P = 0} =
      (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' S from rfl,
    (PiLp.volume_preserving_ofLp (ι := Fin n)).measure_preimage hS.nullMeasurableSet]
  exact volume_mvPolynomial_zero_set_pi hP
private lemma pos_apply_const_one_of_mem_interior {α : Type*} [MeasurableSpace α] (x₀ : α)
    {V : Submodule ℝ (α → ℝ)} {oneV : V} (hone : ∀ x, (oneV : α → ℝ) x = 1) {L : Module.Dual ℝ V}
    (hL : L ∈ interior (truncatedMomentCone V)) : 0 < L oneV := by
  have htend : Tendsto (fun t : ℝ ↦ L - t • truncatedEvalDual V x₀) (𝓝[>] 0) (𝓝 L) := by
    have hc : Continuous (fun t : ℝ ↦ L - t • truncatedEvalDual V x₀) :=
      continuous_const.sub (continuous_id.smul continuous_const)
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht_mem, ht_pos⟩ :=
    ((htend.eventually (IsOpen.mem_nhds isOpen_interior hL)).and self_mem_nhdsWithin).exists
  obtain ⟨ν, _, hν_eq⟩ := mem_truncatedMomentCone_iff.mp (interior_subset ht_mem)
  have hge : 0 ≤ (L - t • truncatedEvalDual V x₀) oneV :=
    (hν_eq oneV).symm ▸ integral_nonneg fun x ↦ by rw [hone x]; exact zero_le_one
  have hval : (L - t • truncatedEvalDual V x₀) oneV = L oneV - t := by simp [hone x₀]
  linarith [show (0 : ℝ) < t from ht_pos]
/-- **Zero-density counterexample for Corollary 2.6**: on `X = closedBall 0 1 ⊆ ℝ¹` with
`I = {0}`, `ρ = 0` satisfies all hypotheses of `(ii)` as printed, yet `0 ∉ interior`. -/
theorem ambrozie_zero_density_counterexample :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let I : Finset (Fin 1 → ℕ) := {0}
    let V := polyRestrictedSubspace X I
    let μX : Measure X := Measure.comap Subtype.val volume
    let ρ : X → ℝ := fun _ ↦ 0
    X.Nonempty ∧ IsClosed X ∧ (∀ x ∈ X, ∀ ε > 0, 0 < volume (X ∩ Metric.ball x ε)) ∧
      (0 : Fin 1 → ℕ) ∈ I ∧ (∀ x, 0 ≤ ρ x) ∧ Integrable ρ μX ∧
      (∀ f : V, Integrable (f : X → ℝ) (μX.withDensity fun x ↦ ENNReal.ofReal (ρ x))) ∧
      (∀ f : V, (0 : Module.Dual ℝ V) f = ∫ x, (f : X → ℝ) x * ρ x ∂μX) ∧
      (0 : Module.Dual ℝ V) ∉ interior (truncatedMomentCone V) := by
  intro X I V μX ρ
  refine ⟨⟨0, mem_closedBall_self zero_le_one⟩, isClosed_closedBall, ?_,
    Finset.mem_singleton_self 0, fun _ ↦ le_rfl, integrable_zero _ _ _,
    fun _ ↦ by simp [ρ, integrable_zero_measure], fun _ ↦ by simp [ρ], fun h0 ↦ ?_⟩
  · intro x hx ε hε; rw [mem_closedBall_zero_iff] at hx
    let t := min (1 / 2) (ε / 4); let z : EuclideanSpace ℝ (Fin 1) := (1 - t) • x
    let r := min (t / 2) (ε / 4)
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have hr_pos : 0 < r := lt_min (div_pos ht_pos zero_lt_two) (by positivity)
    refine (measure_ball_pos volume z hr_pos).trans_le (measure_mono fun y hy ↦ ?_)
    rw [mem_ball, dist_eq_norm] at hy
    have hzn : ‖z‖ ≤ 1 - t := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [min_le_left (1 / 2) (ε / 4)])]
      exact mul_le_of_le_one_right (by linarith [min_le_left (1 / 2) (ε / 4)]) hx
    have hzx : ‖z - x‖ ≤ ε / 4 := by
      rw [show z - x = (-t) • x by simp [z, sub_smul], norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos ht_pos]
      exact (mul_le_of_le_one_right ht_pos.le hx).trans (min_le_right _ _)
    have htri := dist_triangle y z x; rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at htri
    exact ⟨mem_closedBall_zero_iff.mpr (by
      linarith [norm_le_norm_add_norm_sub' y z, min_le_left (t / 2) (ε / 4)]),
      mem_ball.mpr (by rw [dist_eq_norm]; linarith [min_le_right (t / 2) (ε / 4)])⟩
  · let oneV : V := ⟨fun _ ↦ 1, mem_polyRestrictedSubspace_iff.mpr
      (Submodule.subset_span ⟨0, Finset.mem_singleton_self 0, by ext x; simp⟩)⟩
    exact (lt_irrefl (0 : ℝ)) (pos_apply_const_one_of_mem_interior
      ⟨0, mem_closedBall_self zero_le_one⟩ (oneV := oneV) (fun _ ↦ rfl) h0)
/-- **Repaired Ambrozie truncated moment theorem**: on nonempty closed `X ⊆ ℝⁿ` with
`volume (X ∩ ball x ε) > 0` and `0 ∈ I`, `L ∈ interior` iff `L` is represented by `0 ≤ ρ ∈ L¹`
with `0 < ∫ ρ`. -/
theorem ambrozie_interior_iff_exists_l1_density {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX_ne : X.Nonempty) (hX_closed : IsClosed X)
    (hX_pos : ∀ x ∈ X, ∀ ε > 0, 0 < volume (X ∩ Metric.ball x ε))
    {I : Finset (Fin n → ℕ)} (h0I : 0 ∈ I) (L : Module.Dual ℝ (polyRestrictedSubspace X I)) :
    let V := polyRestrictedSubspace X I
    let μX : Measure X := Measure.comap Subtype.val volume
    L ∈ interior (truncatedMomentCone V) ↔
      ∃ ρ : X → ℝ, (∀ x, 0 ≤ ρ x) ∧ Integrable ρ μX ∧ (0 < ∫ x, ρ x ∂μX) ∧
        (∀ f : V, Integrable (f : X → ℝ) (μX.withDensity fun x ↦ ENNReal.ofReal (ρ x))) ∧
        ∀ f : V, L f = ∫ x, (f : X → ℝ) x * ρ x ∂μX := by
  intro V μX; have hemb := MeasurableEmbedding.subtype_coe hX_closed.measurableSet
  let oneV : V := ⟨fun _ ↦ 1, mem_polyRestrictedSubspace_iff.mpr
    (Submodule.subset_span ⟨0, h0I, by ext x; simp⟩)⟩
  rcases hX_ne with ⟨x₀, hx₀⟩
  have hone_ne : oneV ≠ 0 :=
    fun h0 ↦ by simpa [oneV] using congr_fun (congrArg Subtype.val h0) ⟨x₀, hx₀⟩
  have hdim_pos : 0 < Module.finrank ℝ V := Module.finrank_pos_iff.mpr ⟨⟨oneV, 0, hone_ne⟩⟩
  constructor
  · intro hL_int
    let s : Set.Ioo (0 : ℝ) 1 → X → Set X := fun ε x ↦ Subtype.val ⁻¹' Metric.ball x.1 ε.1
    have hs_meas : ∀ ε x, MeasurableSet (s ε x) :=
      fun _ _ ↦ measurableSet_ball.preimage measurable_subtype_coe
    have hs_eq : ∀ ε x, μX (s ε x) = volume (X ∩ Metric.ball x.1 ε.1) := fun ε x ↦ by
      rw [hemb.comap_apply, Set.image_preimage_eq_inter_range, Subtype.range_val, Set.inter_comm]
    have hs_lt : ∀ ε x, μX (s ε x) < ⊤ := fun ε x ↦ by
      rw [hs_eq]; exact (measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top
    have hs_pos : ∀ ε x, 0 < μX.real (s ε x) := fun ε x ↦ ENNReal.toReal_pos
      (by rw [hs_eq]; exact (hX_pos x.1 x.2 ε.1 ε.2.1).ne') (hs_lt ε x).ne
    let ballDens : Set.Ioo (0 : ℝ) 1 → X → X → ℝ :=
      fun ε x ↦ (s ε x).indicator fun _ ↦ (μX.real (s ε x))⁻¹
    let δ : Set.Ioo (0 : ℝ) 1 → X → Measure X :=
      fun ε x ↦ μX.withDensity fun y ↦ ENNReal.ofReal (ballDens ε x y)
    have hdens₀ : ∀ ε x y, 0 ≤ ballDens ε x y := fun ε x _ ↦
      Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr (hs_pos ε x).le) _
    have hdens_m : ∀ ε x, Measurable (ballDens ε x) :=
      fun ε x ↦ measurable_const.indicator (hs_meas ε x)
    have hdens_int : ∀ ε x, Integrable (ballDens ε x) μX := fun ε x ↦
      (integrableOn_const (hs := (hs_lt ε x).ne)).integrable_indicator (hs_meas ε x)
    have hdens_mass : ∀ ε x, ∫ y, ballDens ε x y ∂μX = 1 := fun ε x ↦ by
      rw [integral_indicator (hs_meas ε x), setIntegral_const, smul_eq_mul,
        mul_inv_cancel₀ (hs_pos ε x).ne']
    have hdirac_δ : IsDiracApproxFamily (V : Set (X → ℝ)) δ := by
      rw [isDiracApproxFamily_iff]; intro x; refine ⟨natIooSeq, fun g hg ↦ ?_⟩
      have hf_cont : Continuous g := continuous_coe_polyRestrictedSubspace ⟨g, hg⟩
      have hK : IsCompact (Subtype.val ⁻¹' Metric.closedBall x.1 1 : Set X) := by
        rw [Topology.IsInducing.subtypeVal.isCompact_iff, Set.image_preimage_eq_inter_range,
          Subtype.range_val, Set.inter_comm]
        exact (isCompact_closedBall x.1 1).inter_left hX_closed
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf_cont.continuousOn
      have hprod_int : ∀ m, Integrable (fun y ↦ g y * ballDens (natIooSeq m) x y) μX := fun m ↦ by
        refine ((hdens_int (natIooSeq m) x).const_mul (max C 0)).mono'
          (hf_cont.measurable.mul (hdens_m _ _)).aestronglyMeasurable (.of_forall fun y ↦ ?_)
        rw [norm_mul, Real.norm_of_nonneg (hdens₀ _ _ _)]
        by_cases hy : y ∈ s (natIooSeq m) x
        · exact mul_le_mul_of_nonneg_right ((hC y (mem_closedBall.mpr
            ((mem_ball.mp hy).le.trans (natIooSeq m).2.2.le))).trans (le_max_left C 0))
            (hdens₀ _ _ _)
        · simp [ballDens, hy]
      refine ⟨fun m ↦ (integrable_withDensity_ofReal_iff' (hdens_m _ _).aemeasurable
        (hdens₀ _ _)).mpr (hprod_int m), Metric.tendsto_atTop.mpr fun η hη ↦ ?_⟩
      obtain ⟨r, hr_pos, hr_cont⟩ :=
        Metric.continuousAt_iff.mp hf_cont.continuousAt (η / 2) (half_pos hη)
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / r); refine ⟨N, fun m hm ↦ ?_⟩
      have hε_lt : (natIooSeq m).1 < r := by
        have h1 : 1 / r < (m + 2 : ℝ) := hN.trans_le (by exact_mod_cast (by omega : N ≤ m + 2))
        exact (div_lt_iff₀ (by positivity : (0 : ℝ) < m + 2)).mpr
          (by have := (div_lt_iff₀ hr_pos).mp h1; linarith)
      rw [Real.dist_eq, integral_withDensity_ofReal' (hdens_m _ _).aemeasurable (hdens₀ _ _),
        ← mul_one (g x), ← hdens_mass (natIooSeq m) x, ← integral_const_mul,
        ← integral_sub (hprod_int m) ((hdens_int (natIooSeq m) x).const_mul (g x))]
      have hbd : ∀ y : X, ‖g y * ballDens (natIooSeq m) x y - g x * ballDens (natIooSeq m) x y‖ ≤
          (η / 2) * ballDens (natIooSeq m) x y := fun y ↦ by
        rw [← sub_mul, norm_mul, Real.norm_of_nonneg (hdens₀ _ _ _)]
        by_cases hy : y ∈ s (natIooSeq m) x
        · exact mul_le_mul_of_nonneg_right (by simpa [Real.dist_eq] using
            (hr_cont ((mem_ball.mp hy).trans hε_lt)).le) (hdens₀ _ _ _)
        · simp [ballDens, hy]
      have hle := norm_integral_le_integral_norm
        (f := fun y ↦ g y * ballDens (natIooSeq m) x y - g x * ballDens (natIooSeq m) x y)
        (μ := μX)
      rw [Real.norm_eq_abs] at hle
      exact (hle.trans (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
        ((hdens_int (natIooSeq m) x).const_mul (η / 2)) (.of_forall hbd))).trans_lt
        (by rw [integral_const_mul, hdens_mass, mul_one]; exact half_lt_self hη)
    obtain ⟨k, _, x, c, σ, hc, hint, _, hsum_meas⟩ :=
      exists_diracApprox_sum_of_mem_interior hdim_pos rfl hdirac_δ hL_int
    let ρ : X → ℝ := fun y ↦ ∑ i : Fin k, c i * ballDens (σ i) (x i) y
    have hρ₀ : ∀ y, 0 ≤ ρ y :=
      fun y ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i).le (hdens₀ _ _ _)
    have hρ_m : Measurable ρ :=
      Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (hdens_m _ _)
    have hmeas_eq : (∑ i : Fin k, ENNReal.ofReal (c i) • δ (σ i) (x i)) =
        μX.withDensity (fun y ↦ ENNReal.ofReal (ρ y)) :=
      sum_smul_withDensity_ofReal (fun i ↦ (hc i).le) (fun i ↦ hdens₀ (σ i) (x i))
        fun i ↦ (hdens_m (σ i) (x i)).aemeasurable
    have hrep : ∀ f : V, L f = ∫ y, (f : X → ℝ) y * ρ y ∂μX := fun f ↦ by
      rw [hsum_meas f, hmeas_eq, integral_withDensity_ofReal' hρ_m.aemeasurable hρ₀]
    refine ⟨ρ, hρ₀, integrable_finsetSum _ fun i _ ↦ (hdens_int (σ i) (x i)).const_mul (c i),
      ?_, fun f ↦ hmeas_eq ▸ integrable_sum_ofReal_smul_measure c fun i ↦ hint i f, hrep⟩
    have hone := hrep oneV; simp only [oneV, one_mul] at hone
    linarith [pos_apply_const_one_of_mem_interior ⟨x₀, hx₀⟩ (oneV := oneV) (fun _ ↦ rfl) hL_int]
  · rintro ⟨ρ, hρ₀, hρ_int, hρ_pos, hf_int, hrep⟩; by_contra hnot
    obtain ⟨p, hp_ne, hp_nonneg, hp_le⟩ := exists_nonneg_nonzero_le_zero_of_notMem_interior
      hdim_pos (fun f ↦ (continuous_coe_polyRestrictedSubspace f).measurable) hnot
    obtain ⟨P, hP⟩ := exists_mvPolynomial_of_mem_polyRestrictedSubspace p
    have hP_ne : P ≠ 0 := fun hP0 ↦ hp_ne (Subtype.ext (funext fun x ↦ by simp [hP x, hP0]))
    have hZ_μX : μX {x : X | (p : X → ℝ) x = 0} = 0 := by
      rw [hemb.comap_apply]
      refine measure_mono_null ?_ (volume_mvPolynomial_zero_set_euclidean hP_ne)
      rintro _ ⟨x, hx, rfl⟩; exact (hP x).symm.trans hx
    have hpρ_int : Integrable (fun x : X ↦ (p : X → ℝ) x * ρ x) μX :=
      (integrable_withDensity_ofReal_iff' hρ_int.1.aemeasurable hρ₀).mp (hf_int p)
    have hae_zero : (fun x : X ↦ (p : X → ℝ) x * ρ x) =ᵐ[μX] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x ↦ mul_nonneg (hp_nonneg x) (hρ₀ x)) hpρ_int).mp
        (le_antisymm (hrep p ▸ hp_le) (integral_nonneg fun x ↦ mul_nonneg (hp_nonneg x) (hρ₀ x)))
    have hρ_ae : ρ =ᵐ[μX] 0 := by
      filter_upwards [hae_zero, compl_mem_ae_iff.mpr hZ_μX] with x hx0 hpx_ne
      exact (mul_eq_zero.mp hx0).resolve_left hpx_ne
    linarith [integral_congr_ae hρ_ae ▸ integral_zero X ℝ]
end AmbrozieCorollary

/-! ### 6. Boundary Moment Functionals and Proper Supporting Faces -/
section BoundaryMomentFunctionals
/-- Restriction subspace `V|_Y = {f ∘ Subtype.val | f ∈ V}` on `Y : Set X`. -/
def restrictSubspace {X : Type*} (V : Submodule ℝ (X → ℝ)) (Y : Set X) : Submodule ℝ (Y → ℝ) :=
  V.map (LinearMap.funLeft ℝ ℝ (Subtype.val : Y → X))
theorem restrictSubspace_def {X : Type*} (V : Submodule ℝ (X → ℝ)) (Y : Set X) :
    restrictSubspace V Y = V.map (LinearMap.funLeft ℝ ℝ (Subtype.val : Y → X)) := by rfl
@[simp, grind =] theorem mem_restrictSubspace_iff {X : Type*} {V : Submodule ℝ (X → ℝ)}
    {Y : Set X} {g : Y → ℝ} :
    g ∈ restrictSubspace V Y ↔ ∃ f ∈ V, (fun y : Y ↦ f y.1) = g := by
  rw [restrictSubspace_def, Submodule.mem_map]; rfl
/-- Canonical restriction linear map `V →ₗ[ℝ] restrictSubspace V Y`. -/
def restrictSubspaceLinearMap {X : Type*} (V : Submodule ℝ (X → ℝ)) (Y : Set X) :
    V →ₗ[ℝ] restrictSubspace V Y where
  toFun f := ⟨fun y : Y ↦ (f : X → ℝ) y.1, mem_restrictSubspace_iff.mpr ⟨f.1, f.2, rfl⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem restrictSubspaceLinearMap_def {X : Type*} (V : Submodule ℝ (X → ℝ)) (Y : Set X) (f : V) :
    (restrictSubspaceLinearMap V Y f : Y → ℝ) = fun y : Y ↦ (f : X → ℝ) y.1 := by rfl
@[simp, grind =] theorem restrictSubspaceLinearMap_apply_coe {X : Type*}
    (V : Submodule ℝ (X → ℝ)) (Y : Set X) (f : V) (y : Y) :
    (restrictSubspaceLinearMap V Y f : Y → ℝ) y = (f : X → ℝ) y.1 := by rfl
instance instFiniteDimensionalRestrictSubspace {X : Type*} (V : Submodule ℝ (X → ℝ))
    [FiniteDimensional ℝ V] (Y : Set X) : FiniteDimensional ℝ (restrictSubspace V Y) := by
  rw [restrictSubspace_def]; infer_instance
/-- Boundary characterization for `truncatedMomentCone V`. -/
theorem mem_truncatedMomentCone_inter_frontier_iff {X : Type*} [MeasurableSpace X]
    {V : Submodule ℝ (X → ℝ)} {L : Module.Dual ℝ V} :
    L ∈ truncatedMomentCone V ∧ L ∈ frontier (truncatedMomentCone V) ↔
      L ∈ truncatedMomentCone V ∧ L ∉ interior (truncatedMomentCone V) :=
  ⟨fun ⟨hL, hf⟩ ↦ ⟨hL, hf.2⟩, fun ⟨hL, hni⟩ ↦ ⟨hL, subset_closure hL, hni⟩⟩
private lemma exists_step_down_face {X : Type*} [MeasurableSpace X]
    (V : Submodule ℝ (X → ℝ)) [FiniteDimensional ℝ V] (hV : ∀ f : V, Measurable (f : X → ℝ))
    {Y : Set X} (hY_meas : MeasurableSet Y) {m : ℕ} (hm_pos : 0 < m)
    (hm_eq : Module.finrank ℝ (restrictSubspace V Y) = m)
    {L_Y : Module.Dual ℝ (restrictSubspace V Y)}
    (hL_cone : L_Y ∈ truncatedMomentCone (restrictSubspace V Y))
    (hL_not : L_Y ∉ interior (truncatedMomentCone (restrictSubspace V Y))) :
    ∃ (Y' : Set X) (L' : Module.Dual ℝ (restrictSubspace V Y')),
      MeasurableSet Y' ∧ Y' ⊂ Y ∧ Module.finrank ℝ (restrictSubspace V Y') < m ∧
        L' ∈ truncatedMomentCone (restrictSubspace V Y') ∧ ∀ f : V,
          L_Y (restrictSubspaceLinearMap V Y f) = L' (restrictSubspaceLinearMap V Y' f) := by
  have hVY : ∀ Z : Set X, ∀ g : restrictSubspace V Z, Measurable (g : Z → ℝ) :=
    fun Z ⟨_, f, hf, rfl⟩ ↦ (hV ⟨f, hf⟩).comp measurable_subtype_coe
  obtain ⟨q, hq_ne, hq_nonneg, hq_le⟩ :=
    exists_nonneg_nonzero_le_zero_of_notMem_interior (hm_eq ▸ hm_pos) (hVY Y) hL_not
  obtain ⟨μY, _, hμY_eq⟩ := mem_truncatedMomentCone_iff.mp hL_cone
  have hq_zero : L_Y q = 0 := le_antisymm hq_le ((hμY_eq q).symm ▸ integral_nonneg hq_nonneg)
  obtain ⟨p₀, hp₀V, hp₀_eq⟩ := mem_restrictSubspace_iff.mp q.2
  let Y' : Set X := Y ∩ {z : X | p₀ z = 0}
  have hY'_meas := hY_meas.inter
    ((isClosed_singleton (x := (0 : ℝ))).measurableSet.preimage (hV ⟨p₀, hp₀V⟩))
  have hY'_ssub : Y' ⊂ Y := ⟨Set.inter_subset_left, fun hsub ↦
    hq_ne (Subtype.ext (funext fun y ↦ (congr_fun hp₀_eq y).symm.trans (hsub y.2).2))⟩
  let res : restrictSubspace V Y →ₗ[ℝ] (Y' → ℝ) :=
    { toFun := fun g z ↦ (g : Y → ℝ) ⟨z.1, z.2.1⟩, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  have hdim'_lt : Module.finrank ℝ (restrictSubspace V Y') < m := by
    have hrange : LinearMap.range res = restrictSubspace V Y' := by
      ext h; rw [LinearMap.mem_range, mem_restrictSubspace_iff]
      exact ⟨by rintro ⟨⟨_, f, hf, rfl⟩, rfl⟩; exact ⟨f, hf, rfl⟩,
        by rintro ⟨f, hf, rfl⟩; exact ⟨⟨_, mem_restrictSubspace_iff.mpr ⟨f, hf, rfl⟩⟩, rfl⟩⟩
    have hq_ker : q ∈ LinearMap.ker res := by
      rw [LinearMap.mem_ker]; ext z; exact (congr_fun hp₀_eq ⟨z.1, z.2.1⟩).symm.trans z.2.2
    have hker : 0 < Module.finrank ℝ (LinearMap.ker res) :=
      Module.finrank_pos_iff.mpr ⟨⟨⟨q, hq_ker⟩, 0, fun h0 ↦ hq_ne (congrArg Subtype.val h0)⟩⟩
    have h := LinearMap.finrank_range_add_finrank_ker res; rw [hrange, hm_eq] at h; omega
  obtain ⟨k, _, y, c, hc, _, hsum⟩ := richter_truncated_moment hm_pos hm_eq hL_cone
  have hy_Y' : ∀ i : Fin k, (y i : X) ∈ Y' := fun i ↦ ⟨(y i).2, by
    have hi0 : (q : Y → ℝ) (y i) = 0 := (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      fun j _ ↦ mul_nonneg (hc j).le (hq_nonneg (y j))).mp ((hsum q).symm.trans hq_zero) i
      (Finset.mem_univ i))).resolve_left (hc i).ne'
    simpa [← hp₀_eq] using hi0⟩
  let L' : Module.Dual ℝ (restrictSubspace V Y') :=
    ∑ i : Fin k, c i • truncatedEvalDual (restrictSubspace V Y') ⟨(y i).1, hy_Y' i⟩
  exact ⟨Y', L', hY'_meas, hY'_ssub, hdim'_lt, sum_smul_mem_truncatedMomentCone Finset.univ
    (fun i _ ↦ (hc i).le) fun i _ ↦ truncatedEvalDual_mem_truncatedMomentCone (hVY Y') _,
    fun f ↦ by rw [hsum]; simp [L', LinearMap.sum_apply]⟩
/-- **Boundary truncated moment theorem**: every `L` on `frontier (truncatedMomentCone V)`
restricts to an interior moment functional on a proper measurable subset `Y ⊂ univ` with
`finrank (restrictSubspace V Y) < n`. -/
theorem exists_proper_measurable_face_of_mem_frontier {X : Type*} [MeasurableSpace X] {n : ℕ}
    (hn : 0 < n) {V : Submodule ℝ (X → ℝ)} (hdim : Module.finrank ℝ V = n)
    (hV : ∀ f : V, Measurable (f : X → ℝ)) {L : Module.Dual ℝ V}
    (hL_cone : L ∈ truncatedMomentCone V) (hL_front : L ∈ frontier (truncatedMomentCone V)) :
    ∃ (Y : Set X) (L_Y : Module.Dual ℝ (restrictSubspace V Y)),
      MeasurableSet Y ∧ Y ⊂ Set.univ ∧ Module.finrank ℝ (restrictSubspace V Y) < n ∧
        L_Y ∈ interior (truncatedMomentCone (restrictSubspace V Y)) ∧
        ∀ f : V, L f = L_Y (restrictSubspaceLinearMap V Y f) := by
  classical
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by omega)
  let eU : V ≃ₗ[ℝ] restrictSubspace V Set.univ :=
    { toFun := restrictSubspaceLinearMap V Set.univ,
      invFun := fun g ↦ ⟨fun x ↦ (g : Set.univ → ℝ) ⟨x, trivial⟩, by
        obtain ⟨f, hf, hfg⟩ := mem_restrictSubspace_iff.mp g.2
        simpa [show (fun x ↦ (g : Set.univ → ℝ) ⟨x, trivial⟩) = f by ext x; rw [← hfg]] using hf⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let Φ := eU.dualMap.symm.toContinuousLinearEquivOfIsModuleTopology
  have hΦ_apply : ∀ M g, Φ M g = M (eU.symm g) := fun M g ↦ by
    dsimp [Φ]; rw [LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology]; rfl
  let LU := Φ L
  have hLU_eq : ∀ f : V, L f = LU (restrictSubspaceLinearMap V Set.univ f) :=
    fun f ↦ by rw [hΦ_apply]; exact congrArg L (eU.left_inv f).symm
  have hΦ_cone :
      Φ '' truncatedMomentCone V = truncatedMomentCone (restrictSubspace V Set.univ) := by
    have hemb : MeasurableEmbedding (Subtype.val : Set.univ → X) :=
      MeasurableEmbedding.subtype_coe MeasurableSet.univ
    have hmc : ∀ μ : Measure X, (μ.comap Subtype.val).map Subtype.val = μ :=
      fun μ ↦ by rw [hemb.map_comap, Subtype.range_val, Measure.restrict_univ]
    ext M'; constructor
    · rintro ⟨M, hM, rfl⟩; obtain ⟨μ, hμ_int, hμ_eq⟩ := mem_truncatedMomentCone_iff.mp hM
      refine mem_truncatedMomentCone_iff.mpr ⟨μ.comap Subtype.val,
        fun g ↦ (show Integrable ((eU.symm g : X → ℝ) ∘ Subtype.val) (μ.comap Subtype.val) from
          hemb.integrable_map_iff.mp (by rw [hmc]; exact hμ_int (eU.symm g))), fun g ↦ by
          rw [hΦ_apply, hμ_eq (eU.symm g), ← hmc μ, hemb.integral_map, hmc μ]; rfl⟩
    · intro hM'; obtain ⟨ν, hν_int, hν_eq⟩ := mem_truncatedMomentCone_iff.mp hM'
      refine ⟨Φ.symm M', mem_truncatedMomentCone_iff.mpr ⟨ν.map Subtype.val,
        fun f ↦ hemb.integrable_map_iff.mpr (hν_int (eU f)), fun f ↦ by
          have hL' : Φ.symm M' f = M' (eU f) := by
            have := hΦ_apply (Φ.symm M') (eU f)
            rw [Φ.apply_symm_apply, eU.symm_apply_apply] at this; exact this.symm
          rw [hL', hν_eq (eU f), hemb.integral_map]; rfl⟩, Φ.apply_symm_apply M'⟩
  have hLU_not : LU ∉ interior (truncatedMomentCone (restrictSubspace V Set.univ)) := fun h ↦ by
    rw [← hΦ_cone] at h; have h' : LU ∈ interior (Φ.toHomeomorph '' truncatedMomentCone V) := h
    rw [← Φ.toHomeomorph.image_interior] at h'
    rcases h' with ⟨M, hM, hML⟩; exact hL_front.2 (Φ.injective hML ▸ hM)
  obtain ⟨Y₁, L₁, hY₁_meas, hY₁_ssub, hdim₁_lt, hL₁_cone, hL₁_eq⟩ := exists_step_down_face V hV
    MeasurableSet.univ hn (hdim ▸ eU.finrank_eq.symm) (hΦ_cone ▸ ⟨L, hL_cone, rfl⟩) hLU_not
  let P : ℕ → Prop := fun m ↦ ∃ (Y : Set X) (L_Y : Module.Dual ℝ (restrictSubspace V Y)),
    MeasurableSet Y ∧ Y ⊂ Set.univ ∧ Module.finrank ℝ (restrictSubspace V Y) = m ∧
      L_Y ∈ truncatedMomentCone (restrictSubspace V Y) ∧
      ∀ f : V, L f = L_Y (restrictSubspaceLinearMap V Y f)
  have hP₁ : P (Module.finrank ℝ (restrictSubspace V Y₁)) :=
    ⟨Y₁, L₁, hY₁_meas, hY₁_ssub, rfl, hL₁_cone, fun f ↦ (hLU_eq f).trans (hL₁_eq f)⟩
  have hEx : ∃ m, P m := ⟨_, hP₁⟩
  obtain ⟨Y, L_Y, hY_meas, hY_ssub, hY_dim, hL_Y_cone, hL_Y_ext⟩ := Nat.find_spec hEx
  refine ⟨Y, L_Y, hY_meas, hY_ssub,
    hY_dim.trans_lt ((Nat.find_min' hEx hP₁).trans_lt hdim₁_lt), ?_, hL_Y_ext⟩
  by_contra hnot
  have hm₀_pos : 0 < Nat.find hEx := by
    by_contra hm0
    have : Subsingleton (restrictSubspace V Y) :=
      Module.finrank_zero_iff.mp (hY_dim.trans (Nat.eq_zero_of_not_pos hm0))
    have huniv : truncatedMomentCone (restrictSubspace V Y) = Set.univ := by
      ext M; simp only [Set.mem_univ, iff_true]
      rw [show M = 0 from LinearMap.ext fun g ↦ by rw [Subsingleton.elim g 0, map_zero]; rfl]
      exact zero_mem_truncatedMomentCone _
    rw [huniv, interior_univ] at hnot; exact hnot trivial
  obtain ⟨Y', L', hY'_meas, hY'_ssub, hdim'_lt, hL'_cone, hL'_eq⟩ :=
    exists_step_down_face V hV hY_meas hm₀_pos hY_dim hL_Y_cone hnot
  exact Nat.find_min hEx hdim'_lt ⟨Y', L', hY'_meas, hY'_ssub.1.trans_ssubset hY_ssub, rfl,
    hL'_cone, fun f ↦ (hL_Y_ext f).trans (hL'_eq f)⟩
/-- **`L¹` boundary representing density** on a proper measurable face `Y ⊂ univ`. -/
theorem exists_l1_density_on_proper_face_of_mem_frontier {X : Type*} [MeasurableSpace X] {n : ℕ}
    (hn : 0 < n) {V : Submodule ℝ (X → ℝ)} (hdim : Module.finrank ℝ V = n)
    (hV : ∀ f : V, Measurable (f : X → ℝ)) {L : Module.Dual ℝ V}
    (hL_cone : L ∈ truncatedMomentCone V) (hL_front : L ∈ frontier (truncatedMomentCone V)) :
    ∃ Y : Set X, MeasurableSet Y ∧ Y ⊂ Set.univ ∧ Module.finrank ℝ (restrictSubspace V Y) < n ∧
      ∀ {Λ : Type*} {μ : Measure Y} {δ : Λ → Y → Measure Y},
        IsDiracApproxFamily (restrictSubspace V Y : Set (Y → ℝ)) δ → HasL1DensityFamily μ δ →
          ∃ ρ : Y → ℝ, (∀ y, 0 ≤ ρ y) ∧ Integrable ρ μ ∧
            (∀ f : V, Integrable (fun y : Y ↦ (f : X → ℝ) y.1)
              (μ.withDensity fun y ↦ ENNReal.ofReal (ρ y))) ∧
            ∀ f : V, L f =
              ∫ y : Y, (f : X → ℝ) y.1 ∂μ.withDensity fun y ↦ ENNReal.ofReal (ρ y) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨Y, L_Y, hY_meas, hY_ssub, hdim_lt, hL_Y_int, hL_Y_ext⟩ :=
    exists_proper_measurable_face_of_mem_frontier hn hdim hV hL_cone hL_front
  refine ⟨Y, hY_meas, hY_ssub, hdim_lt, fun {Λ μ δ} hδ hl1 ↦ ?_⟩
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ (restrictSubspace V Y)) with hm0 | hm_pos
  · have : Subsingleton (restrictSubspace V Y) := Module.finrank_zero_iff.mp hm0
    refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, integrable_zero _ _ _,
      fun _ ↦ by simp [integrable_zero_measure], fun f ↦ ?_⟩
    rw [hL_Y_ext f, Subsingleton.elim (restrictSubspaceLinearMap V Y f) 0, map_zero]; simp
  · obtain ⟨ρ, hρ₀, hρ_int, hf_int, hrep⟩ :=
      exists_l1_density_of_mem_interior hm_pos rfl hδ hl1 hL_Y_int
    exact ⟨ρ, hρ₀, hρ_int, fun f ↦ hf_int (restrictSubspaceLinearMap V Y f),
      fun f ↦ (hL_Y_ext f).trans (hrep (restrictSubspaceLinearMap V Y f))⟩
private lemma exists_ambient_density_on_proper_face_of_mem_frontier {E : Type*}
    [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} (hn : 0 < n)
    {V : Submodule ℝ (E → ℝ)} (hdim : Module.finrank ℝ V = n)
    (hV : ∀ f : V, Measurable (f : E → ℝ)) {L : Module.Dual ℝ V}
    (hL_cone : L ∈ truncatedMomentCone V) (hL_front : L ∈ frontier (truncatedMomentCone V))
    (comp : Bool) :
    ∃ Y : Set E, MeasurableSet Y ∧ Y ⊂ Set.univ ∧ Module.finrank ℝ (restrictSubspace V Y) < n ∧
      ∀ {Λ : Type*} {μ : Measure Y} {δ : Λ → Y → Measure Y},
        IsDiracApproxFamily (restrictSubspace V Y : Set (Y → ℝ)) δ →
        (∀ (σ : Λ) (x : Y), ∃ φ : E → ℝ, (∀ z, 0 ≤ φ z) ∧ ContDiff ℝ ∞ φ ∧
          (comp = true → HasCompactSupport φ) ∧ Integrable (fun y : Y ↦ φ y.1) μ ∧
          δ σ x = μ.withDensity fun y ↦ ENNReal.ofReal (φ y.1)) →
        ∃ ρ : E → ℝ, (∀ z, 0 ≤ ρ z) ∧ ContDiff ℝ ∞ ρ ∧ (comp = true → HasCompactSupport ρ) ∧
          Integrable (fun y : Y ↦ ρ y.1) μ ∧
          (∀ f : V, Integrable (fun y : Y ↦ (f : E → ℝ) y.1)
            (μ.withDensity fun y ↦ ENNReal.ofReal (ρ y.1))) ∧
          ∀ f : V, L f =
            ∫ y : Y, (f : E → ℝ) y.1 ∂μ.withDensity fun y ↦ ENNReal.ofReal (ρ y.1) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨Y, L_Y, hY_meas, hY_ssub, hdim_lt, hL_Y_int, hL_Y_ext⟩ :=
    exists_proper_measurable_face_of_mem_frontier hn hdim hV hL_cone hL_front
  refine ⟨Y, hY_meas, hY_ssub, hdim_lt, fun {Λ μ δ} hδ hs ↦ ?_⟩
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ (restrictSubspace V Y)) with hm0 | hm_pos
  · have : Subsingleton (restrictSubspace V Y) := Module.finrank_zero_iff.mp hm0
    refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, contDiff_const, fun _ ↦ HasCompactSupport.zero,
      integrable_zero _ _ _, fun _ ↦ by simp [integrable_zero_measure], fun f ↦ ?_⟩
    rw [hL_Y_ext f, Subsingleton.elim (restrictSubspaceLinearMap V Y f) 0, map_zero]; simp
  · obtain ⟨ρ, hρ₀, hρ_s, hρ_c, hρ_int, hf_int, hrep⟩ :=
      exists_ambient_smooth_density_of_mem_interior hm_pos rfl (μ := μ) Subtype.val hδ comp hs
        hL_Y_int
    exact ⟨ρ, hρ₀, hρ_s, hρ_c, hρ_int, fun f ↦ hf_int (restrictSubspaceLinearMap V Y f),
      fun f ↦ (hL_Y_ext f).trans (hrep (restrictSubspaceLinearMap V Y f))⟩
/-- **`C^∞` boundary representing density** on a proper measurable face `Y ⊂ univ`. -/
theorem exists_smooth_density_on_proper_face_of_mem_frontier {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} (hn : 0 < n) {V : Submodule ℝ (E → ℝ)}
    (hdim : Module.finrank ℝ V = n) (hV : ∀ f : V, Measurable (f : E → ℝ))
    {L : Module.Dual ℝ V} (hL_cone : L ∈ truncatedMomentCone V)
    (hL_front : L ∈ frontier (truncatedMomentCone V)) :
    ∃ Y : Set E, MeasurableSet Y ∧ Y ⊂ Set.univ ∧ Module.finrank ℝ (restrictSubspace V Y) < n ∧
      ∀ {Λ : Type*} {μ : Measure Y} {δ : Λ → Y → Measure Y},
        IsDiracApproxFamily (restrictSubspace V Y : Set (Y → ℝ)) δ →
        (∀ (σ : Λ) (x : Y), ∃ φ : E → ℝ, (∀ z, 0 ≤ φ z) ∧ ContDiff ℝ ∞ φ ∧
          Integrable (fun y : Y ↦ φ y.1) μ ∧
          δ σ x = μ.withDensity fun y ↦ ENNReal.ofReal (φ y.1)) →
        ∃ ρ : E → ℝ, (∀ z, 0 ≤ ρ z) ∧ ContDiff ℝ ∞ ρ ∧ Integrable (fun y : Y ↦ ρ y.1) μ ∧
          (∀ f : V, Integrable (fun y : Y ↦ (f : E → ℝ) y.1)
            (μ.withDensity fun y ↦ ENNReal.ofReal (ρ y.1))) ∧
          ∀ f : V, L f =
            ∫ y : Y, (f : E → ℝ) y.1 ∂μ.withDensity fun y ↦ ENNReal.ofReal (ρ y.1) :=
  let ⟨Y, hY₁, hY₂, hY₃, h⟩ := exists_ambient_density_on_proper_face_of_mem_frontier hn hdim hV
    hL_cone hL_front false
  ⟨Y, hY₁, hY₂, hY₃, fun hδ hs ↦
    let ⟨ρ, h₀, hs', _, hi, hfi, hr⟩ := h hδ
      (fun σ x ↦ let ⟨φ, h0, h1, h2, h3⟩ := hs σ x; ⟨φ, h0, h1, Bool.noConfusion, h2, h3⟩)
    ⟨ρ, h₀, hs', hi, hfi, hr⟩⟩
/-- **`C_c^∞` boundary representing density** on a proper measurable face `Y ⊂ univ`. -/
theorem exists_compactSmooth_density_on_proper_face_of_mem_frontier {E : Type*}
    [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} (hn : 0 < n)
    {V : Submodule ℝ (E → ℝ)} (hdim : Module.finrank ℝ V = n)
    (hV : ∀ f : V, Measurable (f : E → ℝ)) {L : Module.Dual ℝ V}
    (hL_cone : L ∈ truncatedMomentCone V) (hL_front : L ∈ frontier (truncatedMomentCone V)) :
    ∃ Y : Set E, MeasurableSet Y ∧ Y ⊂ Set.univ ∧ Module.finrank ℝ (restrictSubspace V Y) < n ∧
      ∀ {Λ : Type*} {μ : Measure Y} {δ : Λ → Y → Measure Y},
        IsDiracApproxFamily (restrictSubspace V Y : Set (Y → ℝ)) δ →
        (∀ (σ : Λ) (x : Y), ∃ φ : E → ℝ, (∀ z, 0 ≤ φ z) ∧ ContDiff ℝ ∞ φ ∧
          HasCompactSupport φ ∧ Integrable (fun y : Y ↦ φ y.1) μ ∧
          δ σ x = μ.withDensity fun y ↦ ENNReal.ofReal (φ y.1)) →
        ∃ ρ : E → ℝ, (∀ z, 0 ≤ ρ z) ∧ ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
          Integrable (fun y : Y ↦ ρ y.1) μ ∧
          (∀ f : V, Integrable (fun y : Y ↦ (f : E → ℝ) y.1)
            (μ.withDensity fun y ↦ ENNReal.ofReal (ρ y.1))) ∧
          ∀ f : V, L f =
            ∫ y : Y, (f : E → ℝ) y.1 ∂μ.withDensity fun y ↦ ENNReal.ofReal (ρ y.1) :=
  let ⟨Y, hY₁, hY₂, hY₃, h⟩ := exists_ambient_density_on_proper_face_of_mem_frontier hn hdim hV
    hL_cone hL_front true
  ⟨Y, hY₁, hY₂, hY₃, fun hδ hs ↦
    let ⟨ρ, h₀, hs', hc, hi, hfi, hr⟩ := h hδ
      (fun σ x ↦ let ⟨φ, h0, h1, h2, h3, h4⟩ := hs σ x; ⟨φ, h0, h1, fun _ ↦ h2, h3, h4⟩)
    ⟨ρ, h₀, hs', hc rfl, hi, hfi, hr⟩⟩

/-- Two-dimensional subspace `span {1, x ↦ (x : ℝ)}` on `unitInterval` used to witness proper
boundary supporting faces (`L = ev_1 ≠ 0` lies on `truncatedMomentCone ∩ frontier`). -/
noncomputable def affinePolyUnitSubspace : Submodule ℝ (unitInterval → ℝ) :=
  Submodule.span ℝ {1, fun x : unitInterval ↦ (x : ℝ)}

private instance instFiniteDimensionalAffinePolyUnitSubspace :
    FiniteDimensional ℝ affinePolyUnitSubspace := by
  rw [affinePolyUnitSubspace]; exact FiniteDimensional.span_of_finite ℝ (Set.toFinite _)

/-- Unconditional non-degenerate (`dim V = 2`, `L ≠ 0`) joint-hypothesis witness inhabiting
`hn`, `hdim`, `hV`, `hL_cone`, and `hL_front` for `exists_proper_measurable_face_of_mem_frontier`
and `exists_{l1,smooth,compactSmooth}_density_on_proper_face_of_mem_frontier`. -/
theorem exists_boundary_face_nondegenerate_witness :
    let V := affinePolyUnitSubspace
    let L : Module.Dual ℝ V := truncatedEvalDual V 1
    Module.finrank ℝ V = 2 ∧ L ≠ 0 ∧ (∀ f : V, Measurable (f : unitInterval → ℝ)) ∧
      L ∈ truncatedMomentCone V ∧ L ∈ frontier (truncatedMomentCone V) ∧
      ∃ (Y : Set unitInterval) (L_Y : Module.Dual ℝ (restrictSubspace V Y)),
        MeasurableSet Y ∧ Y ⊂ Set.univ ∧ Module.finrank ℝ (restrictSubspace V Y) < 2 ∧
          L_Y ∈ interior (truncatedMomentCone (restrictSubspace V Y)) ∧
          ∀ f : V, L f = L_Y (restrictSubspaceLinearMap V Y f) := by
  intro V L
  let g0 : V := ⟨1, Submodule.subset_span (Or.inl rfl)⟩
  let g1 : V := ⟨fun x : unitInterval ↦ (x : ℝ), Submodule.subset_span (Or.inr rfl)⟩
  have hli : LinearIndependent ℝ ![g0, g1] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h0 := congr_fun (congrArg Subtype.val hc) 0
    have h1 := congr_fun (congrArg Subtype.val hc) 1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ZeroMemClass.coe_zero, Pi.zero_apply, g0, g1, Pi.one_apply, Set.Icc.coe_zero,
      Set.Icc.coe_one] at h0 h1
    intro i; fin_cases i <;> dsimp <;> linarith
  have hspan : Submodule.span ℝ (Set.range ![g0, g1]) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨f, hf⟩ _
    have hmem : ∀ u, u ∈ Submodule.span ℝ {(1 : unitInterval → ℝ), fun x : unitInterval ↦ (x : ℝ)} →
        ∀ hu : u ∈ affinePolyUnitSubspace,
          (⟨u, hu⟩ : V) ∈ Submodule.span ℝ (Set.range ![g0, g1]) := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem v hv =>
        intro _; rcases hv with rfl | rfl
        · exact Submodule.subset_span ⟨0, rfl⟩
        · exact Submodule.subset_span ⟨1, rfl⟩
      | zero => intro _; exact Submodule.zero_mem _
      | add _ _ hx hy ihx ihy =>
        intro _; exact Submodule.add_mem _ (ihx hx) (ihy hy)
      | smul a _ hx ihx =>
        intro _; exact Submodule.smul_mem _ a (ihx hx)
    exact hmem f hf hf
  have hdim : Module.finrank ℝ V = 2 := by
    simpa [Fintype.card_fin] using (Module.finrank_eq_card_basis (Module.Basis.mk hli hspan.ge))
  have hL_ne : L ≠ 0 := fun h0 ↦ by
    have hv := congrArg (fun M : Module.Dual ℝ V ↦ M g0) h0
    simp [L, g0] at hv
  have hV_cont : ∀ f : V, Continuous (f : unitInterval → ℝ) := fun ⟨f, hf⟩ ↦ by
    change Continuous f
    induction hf using Submodule.span_induction with
    | mem _ hh =>
      rcases hh with rfl | rfl
      · exact continuous_const
      · exact continuous_subtype_val
    | zero => exact continuous_zero
    | add _ _ _ _ ih₁ ih₂ => exact ih₁.add ih₂
    | smul _ _ _ ih => exact continuous_const.smul ih
  have hV_meas : ∀ f : V, Measurable (f : unitInterval → ℝ) := fun f ↦ (hV_cont f).measurable
  have hL_cone : L ∈ truncatedMomentCone V := truncatedEvalDual_mem_truncatedMomentCone hV_meas 1
  have hL_not_int : L ∉ interior (truncatedMomentCone V) := fun hint ↦ by
    let p : V := g0 - g1
    have hp_nonneg : ∀ x : unitInterval, 0 ≤ (p : unitInterval → ℝ) x := fun x ↦ by
      change (1 : ℝ) - (x : ℝ) ≥ 0
      linarith [x.2.2]
    have hp_val : L p = 0 := by simp [L, p, g0, g1]
    have htend : Tendsto (fun t : ℝ ↦ L - t • truncatedEvalDual V 0) (𝓝[>] 0) (𝓝 L) := by
      have hc : Continuous (fun t : ℝ ↦ L - t • truncatedEvalDual V 0) :=
        continuous_const.sub (continuous_id.smul continuous_const)
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht_mem, ht_pos⟩ :=
      ((htend.eventually (IsOpen.mem_nhds isOpen_interior hint)).and self_mem_nhdsWithin).exists
    obtain ⟨ν, _, hν_eq⟩ := mem_truncatedMomentCone_iff.mp (interior_subset ht_mem)
    have hge : 0 ≤ (L - t • truncatedEvalDual V 0) p :=
      (hν_eq p).symm ▸ integral_nonneg hp_nonneg
    have hlt : (L - t • truncatedEvalDual V 0) p = -t := by
      simp [hp_val, p, g0, g1]
    linarith [show (0 : ℝ) < t from ht_pos]
  have hL_front : L ∈ frontier (truncatedMomentCone V) :=
    (mem_truncatedMomentCone_inter_frontier_iff.mpr ⟨hL_cone, hL_not_int⟩).2
  exact ⟨hdim, hL_ne, hV_meas, hL_cone, hL_front,
    exists_proper_measurable_face_of_mem_frontier zero_lt_two hdim hV_meas hL_cone hL_front⟩
end BoundaryMomentFunctionals
end Papers.arxiv_2411_03145
