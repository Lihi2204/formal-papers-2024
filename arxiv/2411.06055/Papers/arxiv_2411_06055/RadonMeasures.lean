module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinran Liu, Yikun Bai, Rocío Díaz Martín,
   Kaiwen Shi, Ashkan Shahbazi, Bennett A. Landman, Catie Chang, Soheil Kolouri, "Linear
   Spherical Sliced Optimal Transport: A Fast Metric for Comparing Spherical Data",
   arXiv:2411.06055 (v1), https://arxiv.org/abs/2411.06055. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Papers.arxiv_2411_06055.Defs
public import Papers.arxiv_2411_06055.RadonGeneral
import PaperLib.Geometry.Convex.Tomography.HemisphericalTransform
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Geometry.Euclidean.Volume.OrthogonalGroup
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Measure-Valued Spherical Radon Transform, Disintegration, and Coarea Adjoint

This module formalizes Appendix C and Equations (11) and (56) of Xinran Liu, Yikun Bai,
Rocío Díaz Martín, Kaiwen Shi, Ashkan Shahbazi, Bennett A. Landman, Catie Chang, and Soheil
Kolouri, *"Linear Spherical Sliced Optimal Transport: A Fast Metric for Comparing Spherical Data"*
(`arXiv:2411.06055v1`), proved under standard Lean axioms:

1. **Polar Set Nullity and Continuity of Slice Projections**: Right-invariance of
   `TauCeti.orthogonalGroupMeasure`, pushforward law of the first Stiefel column, nullity of the
   polar set `{U | s ∈ slicePerp U}` under `stiefelUniformMeasure` (`σ({U | s ∈ U^⊥}) = 0`) and
   of `{s | s ∈ slicePerp U}` under `volume.toSphere`, and continuity of `sliceCoordProj` away
   from `slicePerp`.
2. **Back-Projection, Measure Radon Transform, Duality, and Disintegration**: `radonBackproj`,
   continuity of `radonBackproj`, `radonMeasure`, duality characterization, `sliceKernel`,
   disintegration `(radonMeasure d hd μ).condKernel U = slicePushforward U μ` a.e., and
   Equations (56) and (59) expressing `lssot2` and `ssw` via `condKernel`.
3. **Sharp Coarea-Weighted Adjoint, Slice Density, Unweighted Disproofs, and Injectivity**:
   Two-plane coarea identity on `sliceCoordProj`, joint integrability of `radonTransformWeighted f`
   for `toSphere`-integrable `f`, the sharp slice density formula for `slicePushforward` and
   `radonMeasure`, the sharp adjoint identity (`ℛ_w`, `ℛ^*`), explicit `d = 3` counterexamples
   for the unweighted `radonTransformUnweighted`, and injectivity of a.e. `slicePushforward` on
   continuous nonnegative densities.
-/

public section

namespace Papers.arxiv_2411_06055

open MeasureTheory ProbabilityTheory Metric Set
open scoped InnerProductSpace Topology ENNReal

local notation "EFin " d:arg => EuclideanSpace ℝ (Fin d)
local notation "SFin " d:arg => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
local notation "σFin " d:arg => (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin d))))

scoped instance instNonemptySphereFinTwo : Nonempty (SFin 2) := ⟨defaultCirclePoint⟩

/-! ## 1. Polar Set Nullity and Continuity of Slice Projections -/

/-- Right-multiplication invariance of `TauCeti.orthogonalGroupMeasure`. -/
theorem isMulRightInvariant_orthogonalGroupMeasure (d : ℕ) :
    (TauCeti.orthogonalGroupMeasure d).IsMulRightInvariant := ⟨fun h ↦ by
  set μ := TauCeti.orthogonalGroupMeasure d
  set ν := μ.map (· * h)
  have _ : ν.IsMulLeftInvariant := ⟨fun g ↦ by
    dsimp only [ν]
    rw [Measure.map_map (by fun_prop) (by fun_prop),
      show (g * ·) ∘ (· * h) = (· * h) ∘ (g * ·) by ext x; simp [mul_assoc],
      ← Measure.map_map (by fun_prop) (by fun_prop), map_mul_left_eq_self]⟩
  have hsmul := Measure.isMulInvariant_eq_smul_of_compactSpace ν μ
  have hEq : μ Set.univ = (Measure.haarScalarFactor ν μ : ℝ≥0∞) * μ Set.univ := by
    have h1 := congrArg (fun m : Measure _ ↦ m Set.univ) hsmul
    rwa [Measure.map_apply (by fun_prop : Measurable (· * h)) .univ, Set.preimage_univ,
      smul_apply, ENNReal.smul_def, smul_eq_mul] at h1
  have hfac : Measure.haarScalarFactor ν μ = 1 := ENNReal.coe_eq_one.mp <|
    (ENNReal.mul_left_inj (Measure.measure_univ_ne_zero.mpr (NeZero.ne μ))
      (measure_ne_top μ Set.univ)).mp (by rw [one_mul]; exact hEq.symm)
  rw [hsmul, hfac, one_smul]⟩

private lemma orthogonalGroupMeasure_univ_ne_zero (d : ℕ) :
    TauCeti.orthogonalGroupMeasure d Set.univ ≠ 0 := fun h ↦ by
  have hpos := TauCeti.orthogonalGroupVolume_pos d
  rw [TauCeti.orthogonalGroupVolume_def, Measure.real_def, h, ENNReal.toReal_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Pushing `stiefelUniformMeasure` forward along the first Stiefel column yields
`uniformSphereMeasure (EuclideanSpace ℝ (Fin d))`. -/
theorem map_stiefelProj_zero_stiefelUniformMeasure {d : ℕ} (hd : 2 ≤ d) :
    (stiefelUniformMeasure d hd).map (TauCeti.stiefelProj (EFin d) 2 0) =
      TauCeti.Probability.uniformSphereMeasure (EFin d) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  let L_swap : EFin (n + 1) ≃ₗᵢ[ℝ] EFin (n + 1) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin (n + 1)) (Fin.last n))
  obtain ⟨g_swap, hg_swap⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective L_swap
  have hcomp : (fun g : Matrix.orthogonalGroup (Fin (n + 1)) ℝ ↦
      TauCeti.stiefelProj (EFin (n + 1)) 2 0 (orthogonalToStiefelTwo hd (g * g_swap))) =
      TauCeti.orthogonalGroupLastColumn n := funext fun g ↦ Subtype.ext <| by
    simp only [TauCeti.coe_stiefelProj, coe_orthogonalToStiefelTwo_apply,
      TauCeti.coe_orthogonalGroupLastColumn, Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply]
    congr 1
    rw [hg_swap]
    ext i
    simp only [L_swap, LinearIsometryEquiv.piLpCongrLeft_apply, EuclideanSpace.single,
      Fin.castLE_zero]
    rw [Equiv.piCongrLeft'_apply, Equiv.symm_swap]
    simp only [PiLp.single_apply, ← Equiv.eq_symm_apply, Equiv.symm_swap,
      Equiv.swap_apply_left]
  have _ := isMulRightInvariant_orthogonalGroupMeasure (n + 1)
  have hmap : (TauCeti.orthogonalGroupMeasure (n + 1)).map
      (TauCeti.stiefelProj (EFin (n + 1)) 2 0 ∘ orthogonalToStiefelTwo hd) =
      TauCeti.orthogonalGroupMeasure n Set.univ • σFin (n + 1) := by
    rw [← map_mul_right_eq_self (TauCeti.orthogonalGroupMeasure (n + 1)) g_swap,
      Measure.map_map ((TauCeti.continuous_stiefelProj (0 : Fin 2)).measurable.comp
        (continuous_orthogonalToStiefelTwo hd).measurable) (by fun_prop),
      show (TauCeti.stiefelProj (EFin (n + 1)) 2 0 ∘ orthogonalToStiefelTwo hd) ∘ (· * g_swap) =
        TauCeti.orthogonalGroupLastColumn n from hcomp,
      TauCeti.map_orthogonalGroupLastColumn_orthogonalGroupMeasure n]
  rw [stiefelUniformMeasure_def,
    Measure.map_map (TauCeti.continuous_stiefelProj (0 : Fin 2)).measurable
      (continuous_orthogonalToStiefelTwo hd).measurable,
    Measure.map_smul _ ((TauCeti.continuous_stiefelProj (0 : Fin 2)).measurable.comp
      (continuous_orthogonalToStiefelTwo hd).measurable).aemeasurable,
    hmap, smul_smul, TauCeti.orthogonalGroupMeasure_univ_succ n,
    TauCeti.Probability.uniformSphereMeasure_def]
  have hS_ne0 : (σFin (n + 1)) Set.univ ≠ 0 :=
    Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _)
  have hO_ne0 : TauCeti.orthogonalGroupMeasure n Set.univ ≠ 0 :=
    orthogonalGroupMeasure_univ_ne_zero n
  have hinv : ((σFin (n + 1)) Set.univ * TauCeti.orthogonalGroupMeasure n Set.univ)⁻¹ *
      TauCeti.orthogonalGroupMeasure n Set.univ = ((σFin (n + 1)) Set.univ)⁻¹ := by
    rw [ENNReal.mul_inv (Or.inl hS_ne0) (Or.inr hO_ne0), mul_assoc,
      ENNReal.inv_mul_cancel hO_ne0 (measure_ne_top _ _), mul_one]
  rw [hinv]

/-- For `2 ≤ d` and any nonzero `v : ℝᵈ`, the great subsphere `{u ∈ 𝕊^{d-1} | ⟪v, u⟫ = 0}` has
zero `uniformSphereMeasure`. -/
theorem uniformSphereMeasure_inner_eq_zero {d : ℕ} (hd : 2 ≤ d) {v : EFin d} (hv : v ≠ 0) :
    TauCeti.Probability.uniformSphereMeasure (EFin d) {u : SFin d | ⟪v, (u : EFin d)⟫_ℝ = 0} =
      0 := by
  have hdim : 2 ≤ Module.finrank ℝ (EFin d) := by rwa [finrank_euclideanSpace_fin]
  have hset : {u : SFin d | ⟪v, (u : EFin d)⟫_ℝ = 0} =
      (fun u : SFin d ↦ ⟪v, (u : EFin d)⟫_ℝ) ⁻¹' {(0 : ℝ)} := rfl
  have hlin : (fun x : ℝ ↦ ‖v‖ * (-1 + 2 * x)) ⁻¹' {(0 : ℝ)} = {(1 / 2 : ℝ)} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, mul_eq_zero, norm_eq_zero, hv, false_or]
    constructor <;> intro h <;> linarith
  rw [hset, ← Measure.map_apply (continuous_const.inner continuous_subtype_val).measurable
      (measurableSet_singleton 0),
    TauCeti.Probability.map_inner_uniformSphereMeasure hdim v,
    Measure.map_apply (by fun_prop : Measurable fun x : ℝ ↦ ‖v‖ * (-1 + 2 * x))
      (measurableSet_singleton 0),
    hlin, TauCeti.Probability.betaMeasure_eq_withDensity_ofReal,
    withDensity_apply _ (measurableSet_singleton (1 / 2 : ℝ))]
  simp

/-- For `2 ≤ d` and any nonzero `v : ℝᵈ`, the great subsphere `{u ∈ 𝕊^{d-1} | ⟪v, u⟫ = 0}` has
zero spherical surface measure `volume.toSphere`. -/
theorem toSphere_inner_eq_zero {d : ℕ} (hd : 2 ≤ d) {v : EFin d} (hv : v ≠ 0) :
    (σFin d) {u : SFin d | ⟪v, (u : EFin d)⟫_ℝ = 0} = 0 := by
  have hunif := uniformSphereMeasure_inner_eq_zero hd hv
  rw [TauCeti.Probability.uniformSphereMeasure_def, smul_apply, smul_eq_mul, mul_eq_zero] at hunif
  exact hunif.resolve_left (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))

/-- Polar set nullity (`σ({U ∈ V₂(ℝᵈ) | s ∈ U^⊥}) = 0`) for every `s ∈ 𝕊^{d-1}` (`2 ≤ d`). -/
theorem stiefelUniformMeasure_slicePerp_eq_zero {d : ℕ} (hd : 2 ≤ d) (s : SFin d) :
    stiefelUniformMeasure d hd
      {U : TauCeti.stiefel (EFin d) 2 | (s : EFin d) ∈ slicePerp U} = 0 := by
  have hs_ne : (s : EFin d) ≠ 0 := fun h0 ↦ by
    have h1 := norm_eq_of_mem_sphere s
    simp [h0] at h1
  have hsub : {U : TauCeti.stiefel (EFin d) 2 | (s : EFin d) ∈ slicePerp U} ⊆
      TauCeti.stiefelProj (EFin d) 2 0 ⁻¹' {u : SFin d | ⟪(s : EFin d), (u : EFin d)⟫_ℝ = 0} :=
    fun U hU ↦ by
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, TauCeti.coe_stiefelProj]
      have htr := congrArg (fun z : EFin 2 ↦ z 0) (mem_slicePerp_iff.mp hU)
      simpa [sliceTransposeApply_apply_zero, real_inner_comm] using htr
  refine measure_mono_null hsub ?_
  rw [← Measure.map_apply (TauCeti.continuous_stiefelProj (0 : Fin 2)).measurable
      (isClosed_eq (continuous_const.inner continuous_subtype_val) continuous_const).measurableSet,
    map_stiefelProj_zero_stiefelUniformMeasure hd]
  exact uniformSphereMeasure_inner_eq_zero hd hs_ne

/-- For any `U ∈ V₂(ℝᵈ)` (`2 ≤ d`), the orthogonal subsphere `{s ∈ 𝕊^{d-1} | s ∈ U^⊥}` has zero
`volume.toSphere` measure. -/
private theorem toSphere_slicePerp_eq_zero_aux {d : ℕ} (hd : 2 ≤ d)
    (U : TauCeti.stiefel (EFin d) 2) :
    (σFin d) {s : SFin d | (s : EFin d) ∈ slicePerp U} = 0 := by
  have h0_ne : U.1 0 ≠ 0 := fun h0 ↦ by
    have hnorm := (TauCeti.mem_stiefel_two_iff.mp U.2).1
    simp [h0] at hnorm
  have hsub : {s : SFin d | (s : EFin d) ∈ slicePerp U} ⊆
      {s : SFin d | ⟪U.1 0, (s : EFin d)⟫_ℝ = 0} := fun s hs ↦ by
    have htr := congrArg (fun z : EFin 2 ↦ z 0) (mem_slicePerp_iff.mp hs)
    simpa [sliceTransposeApply_apply_zero] using htr
  exact measure_mono_null hsub (toSphere_inner_eq_zero hd h0_ne)

/-- Joint continuity of `(U, s) ↦ sliceCoordProj U s` at every `(U₀, s₀)` with `s₀ ∉ U₀^⊥`. -/
theorem continuousAt_sliceCoordProj {d : ℕ} {U₀ : TauCeti.stiefel (EFin d) 2} {s₀ : SFin d}
    (hs₀ : (s₀ : EFin d) ∉ slicePerp U₀) :
    ContinuousAt (Function.uncurry (sliceCoordProj (d := d))) (U₀, s₀) := by
  let f : TauCeti.stiefel (EFin d) 2 × SFin d → EFin 2 :=
    fun p ↦ sliceTransposeApply p.1 (p.2 : EFin d)
  have hf_cont : Continuous f := by
    have heq : f = fun p ↦ WithLp.toLp 2
        ![⟪p.1.1 0, (p.2 : EFin d)⟫_ℝ, ⟪p.1.1 1, (p.2 : EFin d)⟫_ℝ] :=
      funext fun p ↦ sliceTransposeApply_def p.1 (p.2 : EFin d)
    rw [heq]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact Continuous.inner
        (((continuous_apply (0 : Fin 2)).comp continuous_subtype_val).comp continuous_fst)
        (continuous_subtype_val.comp continuous_snd)
    · exact Continuous.inner
        (((continuous_apply (1 : Fin 2)).comp continuous_subtype_val).comp continuous_fst)
        (continuous_subtype_val.comp continuous_snd)
  have hf0 : f (U₀, s₀) ≠ 0 := mt mem_slicePerp_iff.mpr hs₀
  have h_ev : ∀ᶠ p in 𝓝 (U₀, s₀), f p ≠ 0 :=
    hf_cont.continuousAt.eventually_ne hf0
  have h_congr : ∀ᶠ p in 𝓝 (U₀, s₀),
      ((Function.uncurry (sliceCoordProj (d := d)) p : SFin 2) : EFin 2) = ‖f p‖⁻¹ • f p := by
    filter_upwards [h_ev] with p hp
    exact coe_sliceCoordProj_of_ne_zero hp
  have hg_cont : ContinuousAt (fun p ↦ ‖f p‖⁻¹ • f p) (U₀, s₀) :=
    (hf_cont.continuousAt.norm.inv₀ (norm_ne_zero_iff.mpr hf0)).smul hf_cont.continuousAt
  exact Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
    (hg_cont.congr (h_congr.mono fun _ h ↦ h.symm))

/-! ## 2. Back-Projection, Measure Radon Transform, Duality, and Disintegration -/

/-- Spherical Radon back-projection operator `(ℛ^* ψ)(s) = ∫ U, ψ(U, P^U s) dσ(U)`. -/
noncomputable def radonBackproj (d : ℕ) (hd : 2 ≤ d)
    (ψ : TauCeti.stiefel (EFin d) 2 × SFin 2 → ℝ) (s : SFin d) : ℝ :=
  ∫ U, ψ (U, sliceCoordProj U s) ∂stiefelUniformMeasure d hd

/-- Definitional expansion of `radonBackproj`. -/
theorem radonBackproj_def (d : ℕ) (hd : 2 ≤ d)
    (ψ : TauCeti.stiefel (EFin d) 2 × SFin 2 → ℝ) :
    radonBackproj d hd ψ = fun s ↦ ∫ U, ψ (U, sliceCoordProj U s) ∂stiefelUniformMeasure d hd := by
  rfl

/-- Pointwise evaluation of `radonBackproj`. -/
@[simp, grind =]
theorem radonBackproj_apply (d : ℕ) (hd : 2 ≤ d)
    (ψ : TauCeti.stiefel (EFin d) 2 × SFin 2 → ℝ) (s : SFin d) :
    radonBackproj d hd ψ s = ∫ U, ψ (U, sliceCoordProj U s) ∂stiefelUniformMeasure d hd := by rfl

/-- Continuity of `radonBackproj d hd ψ` on `𝕊^{d-1}` for continuous `ψ` (`eq:R*(g)_2`), proved
via polar set nullity and dominated convergence. -/
theorem continuous_radonBackproj {d : ℕ} (hd : 2 ≤ d)
    (ψ : C(TauCeti.stiefel (EFin d) 2 × SFin 2, ℝ)) :
    Continuous (radonBackproj d hd ψ) := by
  rw [continuous_iff_continuousAt]
  intro s₀
  obtain ⟨M, hM⟩ := (isCompact_univ : IsCompact (Set.univ :
    Set (TauCeti.stiefel (EFin d) 2 × SFin 2))).exists_bound_of_continuousOn
      ψ.continuous.continuousOn
  have hnull : ∀ᵐ U ∂stiefelUniformMeasure d hd, (s₀ : EFin d) ∉ slicePerp U :=
    compl_mem_ae_iff.mpr (stiefelUniformMeasure_slicePerp_eq_zero hd s₀)
  refine MeasureTheory.continuousAt_of_dominated
    (μ := stiefelUniformMeasure d hd) (F := fun s U ↦ ψ (U, sliceCoordProj U s))
    (bound := fun _ ↦ M) ?_ ?_ (integrable_const M) ?_
  · refine Filter.Eventually.of_forall fun s ↦ ?_
    exact (ψ.continuous.measurable.comp (measurable_id.prodMk
      (measurable_uncurry_sliceCoordProj.comp (measurable_id.prodMk measurable_const)))
      ).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun s ↦ Filter.Eventually.of_forall fun U ↦ by
      simpa using hM (U, sliceCoordProj U s) (Set.mem_univ _)
  · filter_upwards [hnull] with U hU
    exact ψ.continuous.continuousAt.comp
      (continuousAt_const.prodMk ((continuousAt_sliceCoordProj hU).comp
        (continuousAt_const.prodMk continuousAt_id)))

/-- Measure-valued Spherical Radon Transform `ℛ μ` on `V₂(ℝᵈ) × 𝕊¹`, realized as the joint
pushforward of `σ ⊗ μ` under `(U, s) ↦ (U, P^U s)`. -/
noncomputable def radonMeasure (d : ℕ) (hd : 2 ≤ d) (μ : Measure (SFin d)) :
    Measure (TauCeti.stiefel (EFin d) 2 × SFin 2) :=
  ((stiefelUniformMeasure d hd).prod μ).map (fun p ↦ (p.1, sliceCoordProj p.1 p.2))

/-- Definitional expansion of `radonMeasure`. -/
theorem radonMeasure_def (d : ℕ) (hd : 2 ≤ d) (μ : Measure (SFin d)) :
    radonMeasure d hd μ =
      ((stiefelUniformMeasure d hd).prod μ).map (fun p ↦ (p.1, sliceCoordProj p.1 p.2)) := by
  rfl

/-- `radonMeasure d hd μ` is finite whenever `μ` is finite. -/
instance instIsFiniteMeasureRadonMeasure (d : ℕ) (hd : 2 ≤ d) (μ : Measure (SFin d))
    [IsFiniteMeasure μ] : IsFiniteMeasure (radonMeasure d hd μ) := by
  rw [radonMeasure_def]
  exact Measure.isFiniteMeasure_map _ _

/-- `radonMeasure d hd μ` is a probability measure whenever `μ` is a probability measure. -/
instance instIsProbabilityMeasureRadonMeasure (d : ℕ) (hd : 2 ≤ d) (μ : Measure (SFin d))
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (radonMeasure d hd μ) := by
  rw [radonMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.prodMk measurable_uncurry_sliceCoordProj).aemeasurable).mpr inferInstance

/-- Duality identity `∫ ψ d(ℛ μ) = ∫ ℛ^* ψ dμ` for bounded Borel measurable functions `ψ`. -/
theorem integral_radonMeasure_eq_integral_radonBackproj_of_measurable {d : ℕ} (hd : 2 ≤ d)
    (μ : Measure (SFin d)) [IsFiniteMeasure μ]
    {ψ : TauCeti.stiefel (EFin d) 2 × SFin 2 → ℝ} (hψ_m : Measurable ψ)
    {M : ℝ} (hM : ∀ p, ‖ψ p‖ ≤ M) :
    ∫ p, ψ p ∂radonMeasure d hd μ = ∫ s, radonBackproj d hd ψ s ∂μ := by
  have hmap_m : Measurable (fun p : TauCeti.stiefel (EFin d) 2 × SFin d ↦
      (p.1, sliceCoordProj p.1 p.2)) :=
    measurable_fst.prodMk measurable_uncurry_sliceCoordProj
  have hint : Integrable (fun q : TauCeti.stiefel (EFin d) 2 × SFin d ↦
      ψ (q.1, sliceCoordProj q.1 q.2)) ((stiefelUniformMeasure d hd).prod μ) :=
    Integrable.of_bound ((hψ_m.comp hmap_m).aestronglyMeasurable) M
      (Filter.Eventually.of_forall fun q ↦ hM _)
  rw [radonMeasure_def, integral_map hmap_m.aemeasurable hψ_m.aestronglyMeasurable,
    integral_prod_symm _ hint]
  rfl

/-- Duality identity `∫ ψ d(ℛ μ) = ∫ ℛ^* ψ dμ` for continuous test functions `ψ` (`L1256`). -/
theorem integral_radonMeasure_eq_integral_radonBackproj {d : ℕ} (hd : 2 ≤ d)
    (μ : Measure (SFin d)) [IsFiniteMeasure μ]
    (ψ : C(TauCeti.stiefel (EFin d) 2 × SFin 2, ℝ)) :
    ∫ p, ψ p ∂radonMeasure d hd μ = ∫ s, radonBackproj d hd ψ s ∂μ := by
  obtain ⟨M, hM⟩ := (isCompact_univ : IsCompact (Set.univ :
    Set (TauCeti.stiefel (EFin d) 2 × SFin 2))).exists_bound_of_continuousOn
      ψ.continuous.continuousOn
  exact integral_radonMeasure_eq_integral_radonBackproj_of_measurable hd μ ψ.continuous.measurable
    (fun p ↦ hM p (Set.mem_univ p))

/-- Duality uniqueness characterization of `radonMeasure d hd μ` on finite measures (`L1256`). -/
theorem radonMeasure_eq_of_forall_integral_eq {d : ℕ} (hd : 2 ≤ d)
    (μ : Measure (SFin d)) [IsFiniteMeasure μ]
    {ρ : Measure (TauCeti.stiefel (EFin d) 2 × SFin 2)} [IsFiniteMeasure ρ]
    (h : ∀ ψ : C(TauCeti.stiefel (EFin d) 2 × SFin 2, ℝ),
      ∫ p, ψ p ∂ρ = ∫ s, radonBackproj d hd ψ s ∂μ) :
    ρ = radonMeasure d hd μ := by
  refine MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun ψ ↦ ?_
  have h1 := h ψ.toContinuousMap
  rw [← integral_radonMeasure_eq_integral_radonBackproj hd μ ψ.toContinuousMap] at h1
  simpa only [BoundedContinuousFunction.coe_toContinuousMap] using h1

/-- Markov/finite transition kernel `U ↦ slicePushforward U μ` from `V₂(ℝᵈ)` to `𝕊¹`. -/
noncomputable def sliceKernel (d : ℕ) (μ : Measure (SFin d)) [IsFiniteMeasure μ] :
    ProbabilityTheory.Kernel (TauCeti.stiefel (EFin d) 2) (SFin 2) where
  toFun U := slicePushforward U μ
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have heq : (fun U : TauCeti.stiefel (EFin d) 2 ↦ slicePushforward U μ s) =
        fun U ↦ ∫⁻ x : SFin d, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (sliceCoordProj U x) ∂μ :=
      funext fun U ↦ by
        rw [slicePushforward_def, Measure.map_apply (measurable_sliceCoordProj U) hs,
          ← lintegral_indicator_one (hs.preimage (measurable_sliceCoordProj U))]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : sliceCoordProj U x ∈ s <;> simp [hx]
    rw [heq]
    exact ((measurable_const.indicator hs).comp measurable_uncurry_sliceCoordProj
      ).lintegral_prod_right'

/-- Definitional expansion of `sliceKernel`. -/
theorem sliceKernel_def (d : ℕ) (μ : Measure (SFin d)) [IsFiniteMeasure μ] :
    (sliceKernel d μ : TauCeti.stiefel (EFin d) 2 → Measure (SFin 2)) =
      fun U ↦ slicePushforward U μ := by rfl

/-- Pointwise evaluation of `sliceKernel`. -/
@[simp, grind =]
theorem sliceKernel_apply (d : ℕ) (μ : Measure (SFin d)) [IsFiniteMeasure μ]
    (U : TauCeti.stiefel (EFin d) 2) :
    sliceKernel d μ U = slicePushforward U μ := by rfl

/-- `sliceKernel d μ` is a finite kernel whenever `μ` is finite. -/
instance instIsFiniteKernelSliceKernel (d : ℕ) (μ : Measure (SFin d)) [IsFiniteMeasure μ] :
    IsFiniteKernel (sliceKernel d μ) :=
  ⟨⟨μ Set.univ, measure_ne_top μ Set.univ |>.lt_top, fun U ↦ by
    rw [sliceKernel_apply, slicePushforward_def,
      Measure.map_apply (measurable_sliceCoordProj U) MeasurableSet.univ, Set.preimage_univ]⟩⟩

/-- `sliceKernel d μ` is a Markov kernel whenever `μ` is a probability measure. -/
instance instIsMarkovKernelSliceKernel (d : ℕ) (μ : Measure (SFin d)) [IsProbabilityMeasure μ] :
    IsMarkovKernel (sliceKernel d μ) :=
  ⟨fun U ↦ by rw [sliceKernel_apply]; infer_instance⟩

/-- Composition-product factorization `σ ⊗ₘ sliceKernel d μ = ℛ μ`. -/
theorem compProd_sliceKernel_eq_radonMeasure {d : ℕ} (hd : 2 ≤ d)
    (μ : Measure (SFin d)) [IsFiniteMeasure μ] :
    (stiefelUniformMeasure d hd) ⊗ₘ sliceKernel d μ = radonMeasure d hd μ := by
  ext A hA
  have hmap_m : Measurable (fun p : TauCeti.stiefel (EFin d) 2 × SFin d ↦
      (p.1, sliceCoordProj p.1 p.2)) :=
    measurable_fst.prodMk measurable_uncurry_sliceCoordProj
  rw [Measure.compProd_apply hA, radonMeasure_def, Measure.map_apply hmap_m hA,
    Measure.prod_apply (hA.preimage hmap_m)]
  refine lintegral_congr fun U ↦ ?_
  rw [sliceKernel_apply, slicePushforward_def,
    Measure.map_apply (measurable_sliceCoordProj U) (hA.preimage measurable_prodMk_left)]
  rfl

/-- Almost-everywhere uniqueness of any finite disintegrating kernel of `radonMeasure d hd μ`
against `stiefelUniformMeasure d hd`. -/
theorem ae_eq_sliceKernel_of_compProd_eq {d : ℕ} (hd : 2 ≤ d)
    (μ : Measure (SFin d)) [IsFiniteMeasure μ]
    (κ : Kernel (TauCeti.stiefel (EFin d) 2) (SFin 2)) [IsFiniteKernel κ]
    (h : (stiefelUniformMeasure d hd) ⊗ₘ κ = radonMeasure d hd μ) :
    κ =ᵐ[stiefelUniformMeasure d hd] sliceKernel d μ := by
  rw [← compProd_sliceKernel_eq_radonMeasure hd μ] at h
  exact Kernel.ae_eq_of_compProd_eq h

/-- First marginal of `radonMeasure d hd μ` equals `stiefelUniformMeasure d hd` when `μ` is a
probability measure. -/
theorem fst_radonMeasure_eq_stiefelUniformMeasure {d : ℕ} (hd : 2 ≤ d)
    (μ : Measure (SFin d)) [IsProbabilityMeasure μ] :
    (radonMeasure d hd μ).fst = stiefelUniformMeasure d hd := by
  have hmap_m : Measurable (fun p : TauCeti.stiefel (EFin d) 2 × SFin d ↦
      (p.1, sliceCoordProj p.1 p.2)) :=
    measurable_fst.prodMk measurable_uncurry_sliceCoordProj
  rw [radonMeasure_def, Measure.fst, Measure.map_map measurable_fst hmap_m]
  exact Measure.fst_prod

/-- Disintegration theorem `(ℛ μ)^U = P^U_# μ` for `σ`-almost every `U ∈ V₂(ℝᵈ)`
(`eq:nu_theta`, `L1275–1283`). -/
theorem condKernel_radonMeasure_ae_eq_slicePushforward {d : ℕ} (hd : 2 ≤ d)
    (μ : Measure (SFin d)) [IsProbabilityMeasure μ] :
    ∀ᵐ U ∂stiefelUniformMeasure d hd,
      (radonMeasure d hd μ).condKernel U = slicePushforward U μ := by
  have hdis := (radonMeasure d hd μ).disintegrate (radonMeasure d hd μ).condKernel
  rw [fst_radonMeasure_eq_stiefelUniformMeasure hd μ] at hdis
  filter_upwards [ae_eq_sliceKernel_of_compProd_eq hd μ _ hdis] with U hU
  simpa [sliceKernel_apply] using hU

/-- Equality of measure Radon transforms `ℛ ν₁ = ℛ ν₂` on finite measures implies equality of
slice pushforwards `P^U_# ν₁ = P^U_# ν₂` for `σ`-a.e. `U`. -/
theorem ae_slicePushforward_eq_of_radonMeasure_eq {d : ℕ} (hd : 2 ≤ d)
    {ν₁ ν₂ : Measure (SFin d)} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (h : radonMeasure d hd ν₁ = radonMeasure d hd ν₂) :
    ∀ᵐ U ∂stiefelUniformMeasure d hd, slicePushforward U ν₁ = slicePushforward U ν₂ := by
  have hc : (stiefelUniformMeasure d hd) ⊗ₘ sliceKernel d ν₁ =
      (stiefelUniformMeasure d hd) ⊗ₘ sliceKernel d ν₂ := by
    rw [compProd_sliceKernel_eq_radonMeasure hd ν₁, compProd_sliceKernel_eq_radonMeasure hd ν₂, h]
  filter_upwards [Kernel.ae_eq_of_compProd_eq hc] with U hU
  simpa [sliceKernel_apply] using hU

/-- Equation (56) (`eq: LSSOT in terms of Radon`): `LSSOT₂(ν₁, ν₂)²` expressed via the
conditional disintegration `(ℛ νᵢ)^U` of `radonMeasure`. -/
theorem lssot2_sq_eq_integral_condKernel {d : ℕ} (hd : 2 ≤ d)
    (ν₁ ν₂ : Measure (SFin d)) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    lssot2 hd ν₁ ν₂ ^ 2 =
      ∫ U, lcot2 ((radonMeasure d hd ν₁).condKernel U)
        ((radonMeasure d hd ν₂).condKernel U) ^ 2 ∂stiefelUniformMeasure d hd := by
  have hnn : 0 ≤ ∫ U, lcot2 (slicePushforward U ν₁) (slicePushforward U ν₂) ^ 2
      ∂stiefelUniformMeasure d hd := integral_nonneg fun _ ↦ sq_nonneg _
  rw [lssot2_def, Real.sq_sqrt hnn]
  refine integral_congr_ae ?_
  filter_upwards [condKernel_radonMeasure_ae_eq_slicePushforward hd ν₁,
    condKernel_radonMeasure_ae_eq_slicePushforward hd ν₂] with U h₁ h₂
  rw [h₁, h₂]

/-- Equation (59) counterpart for `SSW_p` (`L1389–1391`): `SSW_p(ν₁, ν₂)^p` expressed via the
conditional disintegration `(ℛ νᵢ)^U` of `radonMeasure` (`p ≠ 0`). -/
theorem ssw_rpow_eq_integral_condKernel {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : p ≠ 0)
    (ν₁ ν₂ : Measure (SFin d)) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    ssw hd p ν₁ ν₂ ^ p =
      ∫ U, cotDist p ((radonMeasure d hd ν₁).condKernel U)
        ((radonMeasure d hd ν₂).condKernel U) ^ p ∂stiefelUniformMeasure d hd := by
  have hnn : 0 ≤ ∫ U, cotDist p (slicePushforward U ν₁) (slicePushforward U ν₂) ^ p
      ∂stiefelUniformMeasure d hd :=
    integral_nonneg fun U ↦ by
      rw [cotDist_def]
      exact Real.rpow_nonneg ENNReal.toReal_nonneg p
  rw [ssw_def, ← Real.rpow_mul hnn, one_div_mul_cancel hp, Real.rpow_one]
  refine integral_congr_ae ?_
  filter_upwards [condKernel_radonMeasure_ae_eq_slicePushforward hd ν₁,
    condKernel_radonMeasure_ae_eq_slicePushforward hd ν₂] with U h₁ h₂
  rw [h₁, h₂]

/-! ## 3. Sharp Coarea-Weighted Adjoint, Slice Density, Unweighted Disproofs, and Injectivity -/

/-- Outside `slicePerp U`, `Convex.planeProj (U.1 0) (U.1 1)` agrees pointwise with
`sliceCoordProj U`. -/
theorem planeProj_eq_sliceCoordProj_of_notMem_slicePerp {d : ℕ}
    {U : TauCeti.stiefel (EFin d) 2} {s : SFin d} (hs : (s : EFin d) ∉ slicePerp U) :
    Convex.planeProj (U.1 0) (U.1 1) s.1 = sliceCoordProj U s := by
  have hU := TauCeti.mem_stiefel_two_iff.mp U.2
  let z := sliceCoordProj U s
  let ξ := Convex.planePerpVec (U.1 0) (U.1 1) hU.1 hU.2.1 hU.2.2 z
  let v := Convex.planeCircleVec (U.1 0) (U.1 1) hU.1 hU.2.1 hU.2.2 z
  have htr_ne : sliceTransposeApply U s.1 ≠ 0 := mt mem_slicePerp_iff.mpr hs
  have hz_coe : (z : EFin 2) = ‖sliceTransposeApply U s.1‖⁻¹ • sliceTransposeApply U s.1 :=
    coe_sliceCoordProj_of_ne_zero htr_ne
  have hs_orth : s.1 ∈ (ℝ ∙ (ξ : EFin d))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
    dsimp only [ξ]
    rw [Convex.coe_planePerpVec, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      hz_coe, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
      sliceTransposeApply_apply_zero, sliceTransposeApply_apply_one,
      real_inner_comm (U.1 0) s.1, real_inner_comm (U.1 1) s.1]
    ring
  let u : Metric.sphere (0 : (ℝ ∙ (ξ : EFin d))ᗮ) 1 :=
    ⟨⟨s.1, hs_orth⟩, by simp [norm_eq_of_mem_sphere s]⟩
  have hu_incl : (Convex.orthoSphereIncl ξ u : EFin d) = s.1 := by
    rw [Convex.coe_orthoSphereIncl]
  have hpos : 0 < ⟪(Convex.orthoSphereIncl ξ u : EFin d), (v : EFin d)⟫_ℝ := by
    rw [hu_incl]
    dsimp only [v]
    rw [Convex.coe_planeCircleVec, real_inner_comm, ← sliceApply_def, inner_sliceApply_left,
      hz_coe, real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr htr_ne), one_mul]
    exact norm_pos_iff.mpr htr_ne
  have heq := Convex.planeProj_orthoSphereIncl_eq (U.1 0) (U.1 1) hU.1 hU.2.1 hU.2.2 z hpos
  rwa [hu_incl] at heq

/-- `Convex.planeProj (U.1 0) (U.1 1)` agrees `volume.toSphere`-a.e. with `sliceCoordProj U` on
`𝕊^{d-1}` (`2 ≤ d`). -/
theorem planeProj_ae_eq_sliceCoordProj {d : ℕ} (hd : 2 ≤ d)
    (U : TauCeti.stiefel (EFin d) 2) :
    (fun s : SFin d ↦ Convex.planeProj (U.1 0) (U.1 1) s.1) =ᵐ[σFin d] sliceCoordProj U := by
  filter_upwards [compl_mem_ae_iff.mpr (toSphere_slicePerp_eq_zero_aux hd U)] with s hs
  exact planeProj_eq_sliceCoordProj_of_notMem_slicePerp hs

/-- Factored spherical two-plane coarea formula for `sliceCoordProj U` and
`radonTransformWeighted`. -/
theorem integral_sliceCoordProj_mul_eq {d : ℕ} (hd : 2 ≤ d) (U : TauCeti.stiefel (EFin d) 2)
    {g : SFin 2 → ℝ} (hg_meas : Measurable g) {B : ℝ} (hg_bdd : ∀ z, ‖g z‖ ≤ B)
    {f : SFin d → ℝ} (hf : Integrable f (σFin d)) :
    ∫ s : SFin d, g (sliceCoordProj U s) * f s ∂σFin d =
      ∫ z : SFin 2, g z * radonTransformWeighted f U z ∂σFin 2 := by
  have hU := TauCeti.mem_stiefel_two_iff.mp U.2
  have hae : (fun s : SFin d ↦ g (sliceCoordProj U s) * f s) =ᵐ[σFin d]
      (fun s : SFin d ↦ g (Convex.planeProj (U.1 0) (U.1 1) s.1) * f s) := by
    filter_upwards [planeProj_ae_eq_sliceCoordProj hd U] with s hs
    rw [hs]
  rw [integral_congr_ae hae, Convex.integral_toSphere_planeProj_mul_eq hd (U.1 0) (U.1 1)
    hU.1 hU.2.1 hU.2.2 hg_meas hg_bdd hf]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [radonTransformWeighted_def]

/-- Nonnegativity of `radonTransformWeighted f` whenever `f` is nonnegative. -/
theorem radonTransformWeighted_nonneg {d : ℕ} {f : SFin d → ℝ} (hf : ∀ s, 0 ≤ f s)
    (U : TauCeti.stiefel (EFin d) 2) (z : SFin 2) :
    0 ≤ radonTransformWeighted f U z := by
  rw [radonTransformWeighted_def]
  exact Convex.weightedHemisphericalTransform_nonneg hf _ _

private lemma stiefel_data {d : ℕ} (U : TauCeti.stiefel (EFin d) 2) :
    ‖U.1 0‖ = 1 ∧ ‖U.1 1‖ = 1 ∧ ⟪U.1 0, U.1 1⟫_ℝ = 0 :=
  TauCeti.mem_stiefel_two_iff.mp U.2

private noncomputable def framePerp {d : ℕ} (U : TauCeti.stiefel (EFin d) 2) (z : SFin 2) :
    SFin d :=
  let hU := stiefel_data U
  Convex.planePerpVec (U.1 0) (U.1 1) hU.1 hU.2.1 hU.2.2 z

private noncomputable def frameCircle {d : ℕ} (U : TauCeti.stiefel (EFin d) 2) (z : SFin 2) :
    SFin d :=
  let hU := stiefel_data U
  Convex.planeCircleVec (U.1 0) (U.1 1) hU.1 hU.2.1 hU.2.2 z

private lemma reflection_singleton_real {d : ℕ} (u y : EFin d) :
    (Submodule.span ℝ {u}).reflection y = ((2 : ℝ) * (⟪u, y⟫_ℝ / ‖u‖ ^ 2)) • u - y := by
  rw [Submodule.reflection_singleton_apply, ← Nat.cast_smul_eq_nsmul ℝ 2, smul_smul]; norm_num

private noncomputable def doubleReflection {d : ℕ} (a b : EFin d) : EFin d ≃ₗᵢ[ℝ] EFin d :=
  (Submodule.span ℝ {a}).reflection.trans (Submodule.span ℝ {a + b}).reflection

private lemma doubleReflection_apply_left {d : ℕ} {a b : EFin d} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : a + b ≠ 0) : doubleReflection a b a = b := by
  rw [doubleReflection, LinearIsometryEquiv.trans_apply,
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self a),
    reflection_singleton_real]
  have hnorm_sq : ‖a + b‖ ^ 2 = 2 * (1 + ⟪a, b⟫_ℝ) := by rw [norm_add_sq_real, ha, hb]; ring
  have hinner : ⟪a + b, a⟫_ℝ = 1 + ⟪a, b⟫_ℝ := by
    rw [inner_add_left, real_inner_self_eq_norm_sq, ha, real_inner_comm]; ring
  have hnz : 1 + ⟪a, b⟫_ℝ ≠ 0 := by
    have hpos : ‖a + b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hab)
    rw [hnorm_sq] at hpos; exact right_ne_zero_of_mul hpos
  have h1 : (2 : ℝ) * (⟪a + b, a⟫_ℝ / ‖a + b‖ ^ 2) = 1 := by
    rw [hinner, hnorm_sq]; field_simp
  rw [h1, one_smul, add_sub_cancel_left]

private lemma doubleReflection_self {d : ℕ} {a x : EFin d} : doubleReflection a a x = x := by
  set y := (Submodule.span ℝ {a}).reflection x
  have haa : (Submodule.span ℝ {a + a}).reflection y = (Submodule.span ℝ {a}).reflection y := by
    rw [reflection_singleton_real (a + a), reflection_singleton_real a,
      show a + a = (2 : ℝ) • a from (two_smul ℝ a).symm, real_inner_smul_left, norm_smul,
      Real.norm_of_nonneg (by norm_num), mul_pow, smul_smul]
    by_cases ha0 : ‖a‖ = 0
    · simp [norm_eq_zero.mp ha0]
    · congr 2; field_simp
  rw [doubleReflection, LinearIsometryEquiv.trans_apply, haa, Submodule.reflection_reflection]

private lemma add_ne_zero_of_norm_sub_lt_one {d : ℕ} {a b : EFin d} (ha : ‖a‖ = 1)
    (h : ‖b - a‖ < 1) : a + b ≠ 0 := fun h0 ↦ by
  have hb : b = -a := eq_neg_of_add_eq_zero_right h0
  have hnorm : ‖b - a‖ = 2 := by
    rw [hb, show -a - a = (-2 : ℝ) • a by rw [neg_smul, two_smul]; abel, norm_smul, ha, mul_one,
      Real.norm_of_nonpos (by norm_num)]; norm_num
  linarith

private lemma continuous_framePerp_val {d : ℕ} :
    Continuous
      (fun p : TauCeti.stiefel (EFin d) 2 × SFin 2 ↦ (framePerp p.1 p.2 : EFin d)) := by
  refine Continuous.congr ?_
    (fun p ↦ (Convex.coe_planePerpVec (p.1.1 0) (p.1.1 1) _ _ _ p.2).symm)
  exact
    (((PiLp.continuous_apply 2 _ 1).comp (continuous_subtype_val.comp continuous_snd)).neg.smul
      ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst))).add
    (((PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_snd)).smul
      ((continuous_apply 1).comp (continuous_subtype_val.comp continuous_fst)))

private lemma continuous_frameCircle_val {d : ℕ} :
    Continuous
      (fun p : TauCeti.stiefel (EFin d) 2 × SFin 2 ↦ (frameCircle p.1 p.2 : EFin d)) := by
  refine Continuous.congr ?_
    (fun p ↦ (Convex.coe_planeCircleVec (p.1.1 0) (p.1.1 1) _ _ _ p.2).symm)
  exact (((PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_snd)).smul
    ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst))).add
    (((PiLp.continuous_apply 2 _ 1).comp (continuous_subtype_val.comp continuous_snd)).smul
      ((continuous_apply 1).comp (continuous_subtype_val.comp continuous_fst)))

private lemma continuousAt_reflection_singleton {X : Type*} [TopologicalSpace X] {d : ℕ}
    {f g : X → EFin d} {x₀ : X} (hf : ContinuousAt f x₀) (hg : ContinuousAt g x₀)
    (hf0 : f x₀ ≠ 0) : ContinuousAt (fun x ↦ (Submodule.span ℝ {f x}).reflection (g x)) x₀ := by
  simp_rw [reflection_singleton_real]
  exact ((continuousAt_const.mul ((hf.inner hg).div (hf.norm.pow 2)
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hf0)))).smul hf).sub hg

private lemma continuousAt_doubleReflection {X : Type*} [TopologicalSpace X] {d : ℕ}
    {f g h : X → EFin d} {x₀ : X} (hf : ContinuousAt f x₀) (hg : ContinuousAt g x₀)
    (hh : ContinuousAt h x₀) (hf0 : f x₀ ≠ 0) (hfg0 : f x₀ + g x₀ ≠ 0) :
    ContinuousAt (fun x ↦ doubleReflection (f x) (g x) (h x)) x₀ := by
  simp_rw [doubleReflection, LinearIsometryEquiv.trans_apply]
  exact continuousAt_reflection_singleton (hf.add hg)
    (continuousAt_reflection_singleton hf hh hf0) hfg0

private lemma measurable_reflection_singleton {X : Type*} [MeasurableSpace X] {d : ℕ}
    {f g : X → EFin d} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ (Submodule.span ℝ {f x}).reflection (g x)) := by
  simp_rw [reflection_singleton_real]
  have hinner : Measurable (fun x ↦ ⟪f x, g x⟫_ℝ) :=
    continuous_inner.measurable.comp (hf.prodMk hg)
  exact ((measurable_const.mul (hinner.div (hf.norm.pow_const 2))).smul hf).sub hg

private lemma measurable_doubleReflection {X : Type*} [MeasurableSpace X] {d : ℕ}
    {f g h : X → EFin d} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable (fun x ↦ doubleReflection (f x) (g x) (h x)) := by
  simp_rw [doubleReflection, LinearIsometryEquiv.trans_apply]
  exact measurable_reflection_singleton (hf.add hg) (measurable_reflection_singleton hf hh)

private lemma exists_open_local_radonTransformWeighted {d : ℕ}
    (p₀ : TauCeti.stiefel (EFin d) 2 × SFin 2) :
    ∃ (W : Set (TauCeti.stiefel (EFin d) 2 × SFin 2))
      (L : TauCeti.stiefel (EFin d) 2 × SFin 2 → EFin d ≃ₗᵢ[ℝ] EFin d),
      IsOpen W ∧ p₀ ∈ W ∧
      (Measurable (fun q : (TauCeti.stiefel (EFin d) 2 × SFin 2) × EFin d ↦ L q.1 q.2)) ∧
      (∀ (f : SFin d → ℝ) (p : TauCeti.stiefel (EFin d) 2 × SFin 2), p ∈ W →
        radonTransformWeighted f p.1 p.2 =
          ∫ u in Convex.hemisphericalSet (framePerp p₀.1 p₀.2) (frameCircle p₀.1 p₀.2),
            ⟪(Convex.orthoSphereIncl (framePerp p₀.1 p₀.2) u : EFin d),
              (frameCircle p₀.1 p₀.2).1⟫_ℝ *
              f ((L p).unitSphereEquiv (Convex.orthoSphereIncl (framePerp p₀.1 p₀.2) u))
            ∂(volume : Measure (ℝ ∙ (framePerp p₀.1 p₀.2).1)ᗮ).toSphere) := by
  set ξ₀ := framePerp p₀.1 p₀.2; set v₀ := frameCircle p₀.1 p₀.2
  let L₁ : TauCeti.stiefel (EFin d) 2 × SFin 2 → EFin d ≃ₗᵢ[ℝ] EFin d :=
    fun p ↦ doubleReflection ξ₀.1 (framePerp p.1 p.2).1
  let w : TauCeti.stiefel (EFin d) 2 × SFin 2 → EFin d := fun p ↦ L₁ p v₀.1
  let L₂ : TauCeti.stiefel (EFin d) 2 × SFin 2 → EFin d ≃ₗᵢ[ℝ] EFin d :=
    fun p ↦ doubleReflection (w p) (frameCircle p.1 p.2).1
  let L : TauCeti.stiefel (EFin d) 2 × SFin 2 → EFin d ≃ₗᵢ[ℝ] EFin d :=
    fun p ↦ (L₁ p).trans (L₂ p)
  have hξ₀_ne : ξ₀.1 ≠ 0 := fun h0 ↦ by have h1 := norm_eq_of_mem_sphere ξ₀; simp [h0] at h1
  have hv₀_ne : v₀.1 ≠ 0 := fun h0 ↦ by have h1 := norm_eq_of_mem_sphere v₀; simp [h0] at h1
  have h2ξ₀_ne : ξ₀.1 + ξ₀.1 ≠ 0 := by rw [← two_smul ℝ]; exact smul_ne_zero (by norm_num) hξ₀_ne
  have h2v₀_ne : v₀.1 + v₀.1 ≠ 0 := by rw [← two_smul ℝ]; exact smul_ne_zero (by norm_num) hv₀_ne
  have hw_p₀ : w p₀ = v₀.1 := doubleReflection_self
  have hL₁_cont : ContinuousAt w p₀ :=
    continuousAt_doubleReflection continuousAt_const continuous_framePerp_val.continuousAt
      continuousAt_const hξ₀_ne h2ξ₀_ne
  have h_near_ξ : ∀ᶠ p in 𝓝 p₀, ‖(framePerp p.1 p.2 : EFin d) - ξ₀.1‖ < 1 :=
    (continuous_framePerp_val.sub continuous_const).norm.continuousAt.tendsto.eventually
      (isOpen_Iio.mem_nhds (by dsimp only [ξ₀]; simp))
  have h_near_v : ∀ᶠ p in 𝓝 p₀, ‖(frameCircle p.1 p.2 : EFin d) - w p‖ < 1 :=
    (continuous_frameCircle_val.continuousAt.sub hL₁_cont).norm.tendsto.eventually
      (isOpen_Iio.mem_nhds (by change ‖v₀.1 - w p₀‖ ∈ Iio 1; rw [hw_p₀]; simp))
  obtain ⟨W, hW_sub, hW_open, hW_mem⟩ := _root_.eventually_nhds_iff.mp (h_near_ξ.and h_near_v)
  have hL_meas :
      Measurable (fun q : (TauCeti.stiefel (EFin d) 2 × SFin 2) × EFin d ↦ L q.1 q.2) := by
    dsimp only [L]; simp_rw [LinearIsometryEquiv.trans_apply]
    exact measurable_doubleReflection
      (measurable_doubleReflection measurable_const
        (continuous_framePerp_val.measurable.comp measurable_fst) measurable_const)
      (continuous_frameCircle_val.measurable.comp measurable_fst)
      (measurable_doubleReflection measurable_const
        (continuous_framePerp_val.measurable.comp measurable_fst) measurable_snd)
  refine ⟨W, L, hW_open, hW_mem, hL_meas, fun f p hpW ↦ ?_⟩
  obtain ⟨hpξ, hpv⟩ := hW_sub p hpW
  have hw_norm : ‖w p‖ = 1 := by
    dsimp only [w]; rw [(L₁ p).norm_map]; exact norm_eq_of_mem_sphere v₀
  have hL₁_ξ : L₁ p ξ₀.1 = (framePerp p.1 p.2 : EFin d) :=
    doubleReflection_apply_left (norm_eq_of_mem_sphere ξ₀) (norm_eq_of_mem_sphere _)
      (add_ne_zero_of_norm_sub_lt_one (norm_eq_of_mem_sphere ξ₀) hpξ)
  have hL₂_w : L₂ p (w p) = (frameCircle p.1 p.2 : EFin d) :=
    doubleReflection_apply_left hw_norm (norm_eq_of_mem_sphere _)
      (add_ne_zero_of_norm_sub_lt_one hw_norm hpv)
  have h_orth_w : ⟪w p, (framePerp p.1 p.2 : EFin d)⟫_ℝ = 0 := by
    have hU := stiefel_data p₀.1
    dsimp only [w]; rw [← hL₁_ξ, (L₁ p).inner_map_map, real_inner_comm]
    exact Convex.inner_planePerpVec_planeCircleVec (p₀.1.1 0) (p₀.1.1 1) hU.1 hU.2.1 hU.2.2 p₀.2
  have h_orth_v : ⟪(frameCircle p.1 p.2 : EFin d), (framePerp p.1 p.2 : EFin d)⟫_ℝ = 0 := by
    have hpU := stiefel_data p.1; rw [real_inner_comm]
    exact Convex.inner_planePerpVec_planeCircleVec (p.1.1 0) (p.1.1 1) hpU.1 hpU.2.1 hpU.2.2 p.2
  have h_orth_sum : ⟪w p + (frameCircle p.1 p.2 : EFin d),
      -(framePerp p.1 p.2 : EFin d)⟫_ℝ = 0 := by
    rw [inner_neg_right, inner_add_left, h_orth_w, h_orth_v, add_zero, neg_zero]
  have hL₂_ξ : L₂ p (framePerp p.1 p.2 : EFin d) = (framePerp p.1 p.2 : EFin d) := by
    dsimp only [L₂, doubleReflection]
    rw [LinearIsometryEquiv.trans_apply,
      Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
        (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr h_orth_w),
      Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
        (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr h_orth_sum), neg_neg]
  have hLξ : (L p).unitSphereEquiv ξ₀ = framePerp p.1 p.2 := Subtype.ext <| by
    rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply]; change L₂ p (L₁ p ξ₀.1) = _
    rw [hL₁_ξ, hL₂_ξ]
  have hLv : (L p).unitSphereEquiv v₀ = frameCircle p.1 p.2 := Subtype.ext <| by
    rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply]; exact hL₂_w
  rw [radonTransformWeighted_def]
  dsimp only
  dsimp only [framePerp, frameCircle] at hLξ hLv
  rw [← hLξ, ← hLv,
    ← Convex.weightedHemisphericalTransform_comp_linearIsometryEquiv (L p) f ξ₀ v₀,
    Convex.weightedHemisphericalTransform_def]

private lemma measurable_radonTransformWeighted_of_measurable {d : ℕ} {f : SFin d → ℝ}
    (hf_m : Measurable f) :
    Measurable (Function.uncurry (radonTransformWeighted f)) := by
  choose W L hW_open hW_mem hL_meas hW_eq using
    fun p₀ : TauCeti.stiefel (EFin d) 2 × SFin 2 ↦
      exists_open_local_radonTransformWeighted p₀
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W hW_open fun p _ ↦
    Set.mem_iUnion.mpr ⟨p, hW_mem p⟩
  let g : (TauCeti.stiefel (EFin d) 2 × SFin 2) → (TauCeti.stiefel (EFin d) 2 × SFin 2) → ℝ :=
    fun p₀ p ↦
      ∫ u in Convex.hemisphericalSet (framePerp p₀.1 p₀.2) (frameCircle p₀.1 p₀.2),
        ⟪(Convex.orthoSphereIncl (framePerp p₀.1 p₀.2) u : EFin d),
          (frameCircle p₀.1 p₀.2).1⟫_ℝ *
          f ((L p₀ p).unitSphereEquiv (Convex.orthoSphereIncl (framePerp p₀.1 p₀.2) u))
        ∂(volume : Measure (ℝ ∙ (framePerp p₀.1 p₀.2).1)ᗮ).toSphere
  have hg_m : ∀ p₀, Measurable (g p₀) := fun p₀ ↦ by
    set ξ₀ := framePerp p₀.1 p₀.2; set v₀ := frameCircle p₀.1 p₀.2
    have hL_joint : Measurable (fun q : Metric.sphere (0 : (ℝ ∙ ξ₀.1)ᗮ) 1 ×
        (TauCeti.stiefel (EFin d) 2 × SFin 2) ↦
        (L p₀ q.2).unitSphereEquiv (Convex.orthoSphereIncl ξ₀ q.1)) := by
      refine Measurable.subtype_mk ?_
      change Measurable (fun q : Metric.sphere (0 : (ℝ ∙ ξ₀.1)ᗮ) 1 ×
          (TauCeti.stiefel (EFin d) 2 × SFin 2) ↦
          ((L p₀ q.2).unitSphereEquiv (Convex.orthoSphereIncl ξ₀ q.1) : EFin d))
      simp_rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply]
      exact (hL_meas p₀).comp (measurable_snd.prodMk
        (measurable_subtype_coe.comp ((Convex.continuous_orthoSphereIncl ξ₀).measurable.comp
          measurable_fst)))
    have hint_m : StronglyMeasurable (fun q : Metric.sphere (0 : (ℝ ∙ ξ₀.1)ᗮ) 1 ×
        (TauCeti.stiefel (EFin d) 2 × SFin 2) ↦
        ⟪(Convex.orthoSphereIncl ξ₀ q.1 : EFin d), v₀.1⟫_ℝ *
          f ((L p₀ q.2).unitSphereEquiv (Convex.orthoSphereIncl ξ₀ q.1))) :=
      ((((continuous_subtype_val.comp (Convex.continuous_orthoSphereIncl ξ₀)).inner
        continuous_const).measurable.comp measurable_fst).mul
        (hf_m.comp hL_joint)).stronglyMeasurable
    exact (StronglyMeasurable.integral_prod_left (μ :=
      ((volume : Measure (ℝ ∙ ξ₀.1)ᗮ).toSphere).restrict (Convex.hemisphericalSet ξ₀ v₀))
      hint_m).measurable
  intro s hs
  have hpre : Function.uncurry (radonTransformWeighted f) ⁻¹' s =
      ⋃ p₀ ∈ t, W p₀ ∩ g p₀ ⁻¹' s := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    refine ⟨fun hp ↦ ?_, fun ⟨p₀, _, hpW, hgp⟩ ↦ ?_⟩
    · have hp_cov : p ∈ ⋃ p₀ ∈ t, W p₀ := ht (Set.mem_univ p)
      simp only [Set.mem_iUnion] at hp_cov
      obtain ⟨p₀, hp₀, hpW⟩ := hp_cov
      refine ⟨p₀, hp₀, hpW, ?_⟩
      dsimp only [g]
      rw [← hW_eq p₀ f p hpW]
      exact hp
    · change radonTransformWeighted f p.1 p.2 ∈ s
      rw [hW_eq p₀ f p hpW]
      exact hgp
  rw [hpre]
  exact Finset.measurableSet_biUnion t fun p₀ _ ↦
    (hW_open p₀).measurableSet.inter (hs.preimage (hg_m p₀))

private lemma integrableOn_Sopen_of_measurable_bdd {d : ℕ} {f : SFin d → ℝ}
    (hf_m : Measurable f) {M : ℝ} (hM : ∀ s, |f s| ≤ M) (ξ v : SFin d) :
    IntegrableOn (fun u : Metric.sphere (0 : (ℝ ∙ ξ.1)ᗮ) 1 ↦
        ⟪(Convex.orthoSphereIncl ξ u : EFin d), v.1⟫_ℝ * f (Convex.orthoSphereIncl ξ u))
      {u | 0 < ⟪(Convex.orthoSphereIncl ξ u : EFin d), v.1⟫_ℝ}
      (volume : Measure (ℝ ∙ ξ.1)ᗮ).toSphere := by
  have h_w : Continuous (fun u : Metric.sphere (0 : (ℝ ∙ ξ.1)ᗮ) 1 ↦
      ⟪(Convex.orthoSphereIncl ξ u : EFin d), v.1⟫_ℝ) :=
    (continuous_subtype_val.comp (Convex.continuous_orthoSphereIncl ξ)).inner continuous_const
  refine Integrable.of_bound
    ((h_w.measurable.mul (hf_m.comp
      (Convex.continuous_orthoSphereIncl ξ).measurable)).aestronglyMeasurable)
    |M| (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hin : |⟪(Convex.orthoSphereIncl ξ u : EFin d), v.1⟫_ℝ| ≤ 1 := by
    have h := abs_real_inner_le_norm (Convex.orthoSphereIncl ξ u : EFin d) v.1
    rwa [norm_eq_of_mem_sphere (Convex.orthoSphereIncl ξ u), norm_eq_of_mem_sphere v,
      mul_one] at h
  calc |⟪(Convex.orthoSphereIncl ξ u : EFin d), v.1⟫_ℝ| * |f (Convex.orthoSphereIncl ξ u)|
    _ ≤ 1 * M := mul_le_mul hin (hM _) (abs_nonneg _) zero_le_one
    _ = M := one_mul M
    _ ≤ |M| := le_abs_self M

private def openHalfSphere {d : ℕ} (ξ v : SFin d) : Set (Metric.sphere (0 : (ℝ ∙ ξ.1)ᗮ) 1) :=
  {u | 0 < ⟪(Convex.orthoSphereIncl ξ u : EFin d), v.1⟫_ℝ}

private lemma measurableSet_openHalfSphere {d : ℕ} (ξ v : SFin d) :
    MeasurableSet (openHalfSphere ξ v) :=
  (isOpen_lt continuous_const ((continuous_subtype_val.comp
    (Convex.continuous_orthoSphereIncl ξ)).inner continuous_const)).measurableSet

private lemma measurable_halfWeight {d : ℕ} (ξ v : SFin d) :
    Measurable (fun u : Metric.sphere (0 : (ℝ ∙ ξ.1)ᗮ) 1 ↦
      ⟪(Convex.orthoSphereIncl ξ u : EFin d), v.1⟫_ℝ) :=
  ((continuous_subtype_val.comp (Convex.continuous_orthoSphereIncl ξ)).inner
    continuous_const).measurable

private lemma abs_radonTransformWeighted_le_bdd {d : ℕ} {f : SFin d → ℝ} (hf_m : Measurable f)
    {M : ℝ} (hM : ∀ s, |f s| ≤ M) (U : TauCeti.stiefel (EFin d) 2) (z : SFin 2) :
    |radonTransformWeighted f U z| ≤ M * radonTransformWeighted (fun _ ↦ 1) U z := by
  set ξ := framePerp U z; set v := frameCircle U z
  have h1_cont : Continuous (fun u : Metric.sphere (0 : (ℝ ∙ ξ.1)ᗮ) 1 ↦
      M * ⟪(Convex.orthoSphereIncl ξ u : EFin d), v.1⟫_ℝ) :=
    continuous_const.mul ((continuous_subtype_val.comp
      (Convex.continuous_orthoSphereIncl ξ)).inner continuous_const)
  have h1_int : IntegrableOn (fun u : Metric.sphere (0 : (ℝ ∙ ξ.1)ᗮ) 1 ↦
      M * ⟪(Convex.orthoSphereIncl ξ u : EFin d), v.1⟫_ℝ) (openHalfSphere ξ v)
      (volume : Measure (ℝ ∙ ξ.1)ᗮ).toSphere :=
    (h1_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
  have hf_int : IntegrableOn (fun u : Metric.sphere (0 : (ℝ ∙ ξ.1)ᗮ) 1 ↦
      ‖⟪(Convex.orthoSphereIncl ξ u : EFin d), v.1⟫_ℝ * f (Convex.orthoSphereIncl ξ u)‖)
      (openHalfSphere ξ v) (volume : Measure (ℝ ∙ ξ.1)ᗮ).toSphere :=
    (integrableOn_Sopen_of_measurable_bdd hf_m hM ξ v).norm
  rw [radonTransformWeighted_def, radonTransformWeighted_def]
  dsimp only
  change |Convex.weightedHemisphericalTransform f ξ v| ≤
    M * Convex.weightedHemisphericalTransform (fun _ ↦ 1) ξ v
  rw [Convex.weightedHemisphericalTransform_eq_setIntegral_pos,
    Convex.weightedHemisphericalTransform_eq_setIntegral_pos, ← integral_const_mul,
    ← Real.norm_eq_abs]
  simp only [mul_one]
  refine (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_on hf_int h1_int (measurableSet_openHalfSphere ξ v) ?_)
  intro u hu
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hu, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM _) hu.le

private lemma integrable_radonTransformWeighted_of_measurable_bdd {d : ℕ} (hd : 2 ≤ d)
    {f : SFin d → ℝ} (hf_m : Measurable f) {M : ℝ} (hM : ∀ s, |f s| ≤ M) :
    (∀ U, Integrable (radonTransformWeighted f U) (σFin 2)) ∧
      Integrable (Function.uncurry (radonTransformWeighted f))
        ((stiefelUniformMeasure d hd).prod (σFin 2)) := by
  obtain ⟨C, hC⟩ := (isCompact_univ : IsCompact (Set.univ :
    Set (TauCeti.stiefel (EFin d) 2 × SFin 2))).exists_bound_of_continuousOn
      (continuous_radonTransformWeighted (d := d) (f := fun _ ↦ (1 : ℝ))
        continuous_const).continuousOn
  have hm_joint := measurable_radonTransformWeighted_of_measurable hf_m
  have hbound : ∀ p : TauCeti.stiefel (EFin d) 2 × SFin 2,
      ‖radonTransformWeighted f p.1 p.2‖ ≤ M * C := fun p ↦ by
    rw [Real.norm_eq_abs]
    refine (abs_radonTransformWeighted_le_bdd hf_m hM p.1 p.2).trans ?_
    have hM0 : 0 ≤ M :=
      (abs_nonneg _).trans (hM ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩)
    have h1 : radonTransformWeighted (fun _ : SFin d ↦ (1 : ℝ)) p.1 p.2 ≤ C := by
      have hc := hC p (Set.mem_univ p)
      rw [Real.norm_eq_abs] at hc
      exact (le_abs_self _).trans hc
    exact mul_le_mul_of_nonneg_left h1 hM0
  refine ⟨fun U ↦ Integrable.of_bound
      ((hm_joint.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (M * C) (Filter.Eventually.of_forall fun z ↦ hbound (U, z)),
    Integrable.of_bound hm_joint.aestronglyMeasurable (M * C)
      (Filter.Eventually.of_forall hbound)⟩

private lemma iSup_ofReal_mul_min_nat {a b : ℝ} (ha : 0 ≤ a) :
    (⨆ n : ℕ, ENNReal.ofReal (a * min b (n : ℝ))) = ENNReal.ofReal (a * b) := by
  refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)) ?_
  obtain ⟨N, hN⟩ := exists_nat_ge b
  exact le_iSup_of_le N (by rw [min_eq_left hN])

private def integrableOnHalf {d : ℕ} (h : SFin d → ℝ) (ξ v : SFin d) : Prop :=
  IntegrableOn (fun u : Metric.sphere (0 : (ℝ ∙ ξ.1)ᗮ) 1 ↦
      ⟪(Convex.orthoSphereIncl ξ u : EFin d), v.1⟫_ℝ * h (Convex.orthoSphereIncl ξ u))
    (openHalfSphere ξ v) (volume : Measure (ℝ ∙ ξ.1)ᗮ).toSphere

private lemma radonTransformWeighted_mono_of_bdd {d : ℕ} {f g : SFin d → ℝ}
    (hf_m : Measurable f) (hg_m : Measurable g) {Mf Mg : ℝ}
    (hf_bdd : ∀ s, |f s| ≤ Mf) (hg_bdd : ∀ s, |g s| ≤ Mg) (hfg : ∀ s, f s ≤ g s)
    (U : TauCeti.stiefel (EFin d) 2) (z : SFin 2) :
    radonTransformWeighted f U z ≤ radonTransformWeighted g U z := by
  set ξ := framePerp U z; set v := frameCircle U z
  rw [radonTransformWeighted_def, radonTransformWeighted_def]; dsimp only
  change Convex.weightedHemisphericalTransform f ξ v ≤
    Convex.weightedHemisphericalTransform g ξ v
  rw [Convex.weightedHemisphericalTransform_eq_setIntegral_pos,
    Convex.weightedHemisphericalTransform_eq_setIntegral_pos]
  exact setIntegral_mono_on (integrableOn_Sopen_of_measurable_bdd hf_m hf_bdd ξ v)
    (integrableOn_Sopen_of_measurable_bdd hg_m hg_bdd ξ v) (measurableSet_openHalfSphere ξ v)
    fun u hu ↦ mul_le_mul_of_nonneg_left (hfg _) (le_of_lt hu)

private lemma radonTransformWeighted_nonneg_measurable_integrable {d : ℕ} (hd : 2 ≤ d)
    {h : SFin d → ℝ} (hh_m : Measurable h) (hh_nn : ∀ s, 0 ≤ h s)
    (hh_int : Integrable h (σFin d)) :
    (∀ U, Integrable (radonTransformWeighted h U) (σFin 2)) ∧
      Integrable (Function.uncurry (radonTransformWeighted h))
        ((stiefelUniformMeasure d hd).prod (σFin 2)) ∧
      (∀ U, ∀ᵐ z ∂σFin 2, integrableOnHalf h (framePerp U z) (frameCircle U z)) ∧
      (∀ᵐ p ∂((stiefelUniformMeasure d hd).prod (σFin 2)),
        integrableOnHalf h (framePerp p.1 p.2) (frameCircle p.1 p.2)) := by
  let hₙ : ℕ → SFin d → ℝ := fun n s ↦ min (h s) (n : ℝ)
  have hhₙ_m : ∀ n, Measurable (hₙ n) := fun n ↦ hh_m.min measurable_const
  have hhₙ_nn : ∀ n s, 0 ≤ hₙ n s := fun n s ↦ le_min (hh_nn s) (Nat.cast_nonneg n)
  have hhₙ_bdd : ∀ n s, |hₙ n s| ≤ (n : ℝ) := fun n s ↦ by
    rw [abs_of_nonneg (hhₙ_nn n s)]; exact min_le_right _ _
  have hhₙ_int : ∀ n, Integrable (hₙ n) (σFin d) := fun n ↦
    Integrable.of_bound (hhₙ_m n).aestronglyMeasurable n
      (Filter.Eventually.of_forall fun s ↦ by simpa [Real.norm_eq_abs] using hhₙ_bdd n s)
  have hRn_m : ∀ n, Measurable (Function.uncurry (radonTransformWeighted (hₙ n))) := fun n ↦
    measurable_radonTransformWeighted_of_measurable (hhₙ_m n)
  have hRn_int : ∀ n, (∀ U, Integrable (radonTransformWeighted (hₙ n) U) (σFin 2)) ∧
      Integrable (Function.uncurry (radonTransformWeighted (hₙ n)))
        ((stiefelUniformMeasure d hd).prod (σFin 2)) := fun n ↦
    integrable_radonTransformWeighted_of_measurable_bdd hd (hhₙ_m n) (hhₙ_bdd n)
  have hRn_mono : Monotone (fun n (p : TauCeti.stiefel (EFin d) 2 × SFin 2) ↦
      ENNReal.ofReal (radonTransformWeighted (hₙ n) p.1 p.2)) :=
    fun m n hmn p ↦ ENNReal.ofReal_le_ofReal <|
      radonTransformWeighted_mono_of_bdd (hhₙ_m m) (hhₙ_m n) (hhₙ_bdd m) (hhₙ_bdd n)
        (fun s ↦ min_le_min_left _ (Nat.cast_le.mpr hmn)) p.1 p.2
  let L : TauCeti.stiefel (EFin d) 2 × SFin 2 → ℝ≥0∞ :=
    fun p ↦ ⨆ n : ℕ, ENNReal.ofReal (radonTransformWeighted (hₙ n) p.1 p.2)
  have hL_m : Measurable L := Measurable.iSup fun n ↦ ENNReal.measurable_ofReal.comp (hRn_m n)
  have hL_eq : ∀ p : TauCeti.stiefel (EFin d) 2 × SFin 2, L p =
      ∫⁻ u in {u : Metric.sphere (0 : (ℝ ∙ (framePerp p.1 p.2).1)ᗮ) 1 |
          0 < ⟪(Convex.orthoSphereIncl (framePerp p.1 p.2) u : EFin d),
            (frameCircle p.1 p.2).1⟫_ℝ},
        ENNReal.ofReal (⟪(Convex.orthoSphereIncl (framePerp p.1 p.2) u : EFin d),
          (frameCircle p.1 p.2).1⟫_ℝ * h (Convex.orthoSphereIncl (framePerp p.1 p.2) u))
        ∂(volume : Measure (ℝ ∙ (framePerp p.1 p.2).1)ᗮ).toSphere := fun p ↦ by
    set ξ := framePerp p.1 p.2; set v := frameCircle p.1 p.2
    have hn_eq : ∀ n, ENNReal.ofReal (radonTransformWeighted (hₙ n) p.1 p.2) =
        ∫⁻ u in openHalfSphere ξ v,
          ENNReal.ofReal (⟪(Convex.orthoSphereIncl ξ u : EFin d), v.1⟫_ℝ *
            hₙ n (Convex.orthoSphereIncl ξ u)) ∂(volume : Measure (ℝ ∙ ξ.1)ᗮ).toSphere :=
      fun n ↦ by
        rw [radonTransformWeighted_def]; dsimp only
        change ENNReal.ofReal (Convex.weightedHemisphericalTransform (hₙ n) ξ v) = _
        rw [Convex.weightedHemisphericalTransform_eq_setIntegral_pos]
        refine ofReal_integral_eq_lintegral_ofReal
          (integrableOn_Sopen_of_measurable_bdd (hhₙ_m n) (hhₙ_bdd n) ξ v) ?_
        filter_upwards [ae_restrict_mem (measurableSet_openHalfSphere ξ v)] with u hu
        exact mul_nonneg hu.le (hhₙ_nn n _)
    have h_mono_u : Monotone (fun n (u : Metric.sphere (0 : (ℝ ∙ ξ.1)ᗮ) 1) ↦
        ENNReal.ofReal (⟪(Convex.orthoSphereIncl ξ u : EFin d), v.1⟫_ℝ *
          hₙ n (Convex.orthoSphereIncl ξ u))) := fun m n hmn u ↦ by
      dsimp only
      by_cases hu : 0 ≤ ⟪(Convex.orthoSphereIncl ξ u : EFin d), v.1⟫_ℝ
      · exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (min_le_min_left _ (Nat.cast_le.mpr hmn)) hu)
      · have hle : ⟪(Convex.orthoSphereIncl ξ u : EFin d), v.1⟫_ℝ ≤ 0 := (not_le.mp hu).le
        rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hle (hhₙ_nn m _))]
        exact zero_le
    have h_m_u : ∀ n, Measurable (fun u : Metric.sphere (0 : (ℝ ∙ ξ.1)ᗮ) 1 ↦
        ENNReal.ofReal (⟪(Convex.orthoSphereIncl ξ u : EFin d), v.1⟫_ℝ *
          hₙ n (Convex.orthoSphereIncl ξ u))) := fun n ↦
      ENNReal.measurable_ofReal.comp ((measurable_halfWeight ξ v).mul
        ((hhₙ_m n).comp (Convex.continuous_orthoSphereIncl ξ).measurable))
    dsimp only [L]
    simp_rw [hn_eq]
    rw [← lintegral_iSup h_m_u h_mono_u]
    refine setLIntegral_congr_fun (measurableSet_openHalfSphere ξ v)
      fun u hu ↦ iSup_ofReal_mul_min_nat (le_of_lt hu)
  have hL_pt : ∀ p, L p < ⊤ →
      integrableOnHalf h (framePerp p.1 p.2) (frameCircle p.1 p.2) ∧
      Filter.Tendsto (fun n ↦ radonTransformWeighted (hₙ n) p.1 p.2) Filter.atTop
        (𝓝 (radonTransformWeighted h p.1 p.2)) ∧
      ‖radonTransformWeighted h p.1 p.2‖ₑ = L p := fun p hp_lt ↦ by
    set ξ := framePerp p.1 p.2; set v := frameCircle p.1 p.2
    let w : Metric.sphere (0 : (ℝ ∙ ξ.1)ᗮ) 1 → ℝ := fun u ↦
      ⟪(Convex.orthoSphereIncl ξ u : EFin d), v.1⟫_ℝ * h (Convex.orthoSphereIncl ξ u)
    have hw_m : Measurable w :=
      (measurable_halfWeight ξ v).mul (hh_m.comp (Convex.continuous_orthoSphereIncl ξ).measurable)
    have hw_nn :
        0 ≤ᵐ[((volume : Measure (ℝ ∙ ξ.1)ᗮ).toSphere).restrict (openHalfSphere ξ v)] w := by
      filter_upwards [ae_restrict_mem (measurableSet_openHalfSphere ξ v)] with u hu
      exact mul_nonneg hu.le (hh_nn _)
    have hw_enorm :
        ∫⁻ u in openHalfSphere ξ v, ‖w u‖ₑ ∂(volume : Measure (ℝ ∙ ξ.1)ᗮ).toSphere < ⊤ := by
      have heq :
          ∫⁻ u in openHalfSphere ξ v, ‖w u‖ₑ ∂(volume : Measure (ℝ ∙ ξ.1)ᗮ).toSphere = L p := by
        rw [hL_eq p]
        refine lintegral_congr_ae ?_
        filter_upwards [hw_nn] with u hu; exact Real.eNorm_eq_ofReal hu
      rwa [heq]
    have hw_int :
        IntegrableOn w (openHalfSphere ξ v) (volume : Measure (ℝ ∙ ξ.1)ᗮ).toSphere :=
      ⟨hw_m.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr hw_enorm⟩
    have hofReal : ENNReal.ofReal (radonTransformWeighted h p.1 p.2) = L p := by
      rw [hL_eq p, radonTransformWeighted_def]; dsimp only
      change ENNReal.ofReal (Convex.weightedHemisphericalTransform h ξ v) = _
      rw [Convex.weightedHemisphericalTransform_eq_setIntegral_pos]
      exact ofReal_integral_eq_lintegral_ofReal hw_int hw_nn
    have hR_nn : 0 ≤ radonTransformWeighted h p.1 p.2 := radonTransformWeighted_nonneg hh_nn p.1 p.2
    have h_enorm : ‖radonTransformWeighted h p.1 p.2‖ₑ = L p := by
      rw [Real.eNorm_eq_ofReal hR_nn, hofReal]
    have h_tend_enn :
        Filter.Tendsto (fun n ↦ ENNReal.ofReal (radonTransformWeighted (hₙ n) p.1 p.2))
          Filter.atTop (𝓝 (L p)) :=
      tendsto_atTop_iSup fun m n hmn ↦ hRn_mono hmn p
    have h_tend : Filter.Tendsto (fun n ↦ radonTransformWeighted (hₙ n) p.1 p.2) Filter.atTop
        (𝓝 (radonTransformWeighted h p.1 p.2)) := by
      have ht := (ENNReal.tendsto_toReal hp_lt.ne).comp h_tend_enn
      rw [show (L p).toReal = radonTransformWeighted h p.1 p.2 by
        rw [← hofReal, ENNReal.toReal_ofReal hR_nn]] at ht
      exact ht.congr fun n ↦
        ENNReal.toReal_ofReal (radonTransformWeighted_nonneg (hhₙ_nn n) p.1 p.2)
    exact ⟨hw_int, h_tend, h_enorm⟩
  have hU_lint_le : ∀ U n,
      ∫⁻ z, ENNReal.ofReal (radonTransformWeighted (hₙ n) U z) ∂σFin 2 ≤
        ENNReal.ofReal (∫ s, h s ∂σFin d) := fun U n ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal ((hRn_int n).1 U)
      (Filter.Eventually.of_forall fun z ↦ radonTransformWeighted_nonneg (hhₙ_nn n) U z)]
    have hco : ∫ z : SFin 2, radonTransformWeighted (hₙ n) U z ∂σFin 2 =
        ∫ s : SFin d, hₙ n s ∂σFin d := by
      have hc := (integral_sliceCoordProj_mul_eq hd U (g := fun _ ↦ (1 : ℝ)) measurable_const
        (B := 1) (fun _ ↦ by simp) (hhₙ_int n)).symm
      simpa only [one_mul] using hc
    rw [hco]
    exact ENNReal.ofReal_le_ofReal (integral_mono (hhₙ_int n) hh_int fun s ↦ min_le_left _ _)
  have hU_lt : ∀ U, ∫⁻ z, L (U, z) ∂σFin 2 < ⊤ := fun U ↦ by
    have h_mono_U : Monotone (fun n z ↦ ENNReal.ofReal (radonTransformWeighted (hₙ n) U z)) :=
      fun m n hmn z ↦ hRn_mono hmn (U, z)
    have h_m_U : ∀ n, Measurable (fun z ↦ ENNReal.ofReal (radonTransformWeighted (hₙ n) U z)) :=
      fun n ↦
        ENNReal.measurable_ofReal.comp ((hRn_m n).comp (measurable_const.prodMk measurable_id))
    change ∫⁻ z, ⨆ n, ENNReal.ofReal (radonTransformWeighted (hₙ n) U z) ∂σFin 2 < ⊤
    rw [lintegral_iSup h_m_U h_mono_U]
    exact (iSup_le (hU_lint_le U)).trans_lt ENNReal.ofReal_lt_top
  have hprod_lt : ∫⁻ p, L p ∂((stiefelUniformMeasure d hd).prod (σFin 2)) < ⊤ := by
    have h_m_p : ∀ n, Measurable (fun p : TauCeti.stiefel (EFin d) 2 × SFin 2 ↦
        ENNReal.ofReal (radonTransformWeighted (hₙ n) p.1 p.2)) :=
      fun n ↦ ENNReal.measurable_ofReal.comp (hRn_m n)
    change ∫⁻ p, ⨆ n, ENNReal.ofReal (radonTransformWeighted (hₙ n) p.1 p.2)
      ∂((stiefelUniformMeasure d hd).prod (σFin 2)) < ⊤
    rw [lintegral_iSup h_m_p hRn_mono]
    refine lt_of_le_of_lt (iSup_le fun n ↦ ?_) (ENNReal.ofReal_lt_top (r := ∫ s, h s ∂σFin d))
    rw [lintegral_prod _ (h_m_p n).aemeasurable]
    calc ∫⁻ U, ∫⁻ z, ENNReal.ofReal (radonTransformWeighted (hₙ n) U z) ∂σFin 2
        ∂stiefelUniformMeasure d hd
      _ ≤ ∫⁻ _ : TauCeti.stiefel (EFin d) 2, ENNReal.ofReal (∫ s, h s ∂σFin d)
          ∂stiefelUniformMeasure d hd := lintegral_mono fun U ↦ hU_lint_le U n
      _ = ENNReal.ofReal (∫ s, h s ∂σFin d) := by simp
  have hU_ae : ∀ U, ∀ᵐ z ∂σFin 2, L (U, z) < ⊤ := fun U ↦
    ae_lt_top (hL_m.comp (measurable_const.prodMk measurable_id)) (hU_lt U).ne
  have hprod_ae : ∀ᵐ p ∂((stiefelUniformMeasure d hd).prod (σFin 2)), L p < ⊤ :=
    ae_lt_top hL_m hprod_lt.ne
  refine ⟨fun U ↦ ?_, ?_, fun U ↦ ?_, ?_⟩
  · have hae_t : ∀ᵐ z ∂σFin 2, Filter.Tendsto (fun n ↦ radonTransformWeighted (hₙ n) U z)
        Filter.atTop (𝓝 (radonTransformWeighted h U z)) := by
      filter_upwards [hU_ae U] with z hz; exact (hL_pt (U, z) hz).2.1
    have hae_enorm : ∀ᵐ z ∂σFin 2, ‖radonTransformWeighted h U z‖ₑ = L (U, z) := by
      filter_upwards [hU_ae U] with z hz; exact (hL_pt (U, z) hz).2.2
    refine ⟨aestronglyMeasurable_of_tendsto_ae Filter.atTop
        (fun n ↦ ((hRn_int n).1 U).aestronglyMeasurable) hae_t,
      hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    rw [lintegral_congr_ae hae_enorm]; exact hU_lt U
  · have hae_t : ∀ᵐ p ∂((stiefelUniformMeasure d hd).prod (σFin 2)),
        Filter.Tendsto (fun n ↦ radonTransformWeighted (hₙ n) p.1 p.2) Filter.atTop
          (𝓝 (Function.uncurry (radonTransformWeighted h) p)) := by
      filter_upwards [hprod_ae] with p hp; exact (hL_pt p hp).2.1
    have hae_enorm : ∀ᵐ p ∂((stiefelUniformMeasure d hd).prod (σFin 2)),
        ‖Function.uncurry (radonTransformWeighted h) p‖ₑ = L p := by
      filter_upwards [hprod_ae] with p hp; exact (hL_pt p hp).2.2
    refine ⟨aestronglyMeasurable_of_tendsto_ae Filter.atTop
        (fun n ↦ (hRn_int n).2.aestronglyMeasurable) hae_t,
      hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    rw [lintegral_congr_ae hae_enorm]; exact hprod_lt
  · filter_upwards [hU_ae U] with z hz; exact (hL_pt (U, z) hz).1
  · filter_upwards [hprod_ae] with p hp; exact (hL_pt p hp).1

/-- Both slicewise (`σFin 2`) and joint (`σ ⊗ σFin 2`) integrability of `radonTransformWeighted f`
for any `volume.toSphere`-integrable `f : 𝕊^{d-1} → ℝ` (`2 ≤ d`). -/
theorem integrable_radonTransformWeighted {d : ℕ} (hd : 2 ≤ d) {f : SFin d → ℝ}
    (hf : Integrable f (σFin d)) :
    (∀ U, Integrable (radonTransformWeighted f U) (σFin 2)) ∧
      Integrable (Function.uncurry (radonTransformWeighted f))
        ((stiefelUniformMeasure d hd).prod (σFin 2)) := by
  let f' : SFin d → ℝ := hf.aestronglyMeasurable.mk f
  have hf'_ae : f =ᵐ[σFin d] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hf'_m : Measurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf'_int : Integrable f' (σFin d) := hf.congr hf'_ae
  let f_pos : SFin d → ℝ := fun s ↦ max (f' s) 0
  let f_neg : SFin d → ℝ := fun s ↦ max (-f' s) 0
  have hf_pos_m : Measurable f_pos := hf'_m.max measurable_const
  have hf_neg_m : Measurable f_neg := hf'_m.neg.max measurable_const
  have hf_pos_nn : ∀ s, 0 ≤ f_pos s := fun s ↦ le_max_right _ _
  have hf_neg_nn : ∀ s, 0 ≤ f_neg s := fun s ↦ le_max_right _ _
  have hf_pos_int : Integrable f_pos (σFin d) := hf'_int.pos_part
  have hf_neg_int : Integrable f_neg (σFin d) := hf'_int.neg_part
  obtain ⟨hp_sl, hp_pr, hp_ae_sl, hp_ae_pr⟩ :=
    radonTransformWeighted_nonneg_measurable_integrable hd hf_pos_m hf_pos_nn hf_pos_int
  obtain ⟨hm_sl, hm_pr, hm_ae_sl, hm_ae_pr⟩ :=
    radonTransformWeighted_nonneg_measurable_integrable hd hf_neg_m hf_neg_nn hf_neg_int
  set N : Set (SFin d) := toMeasurable (σFin d) {s | f s ≠ f' s}
  have hN_m : MeasurableSet N := measurableSet_toMeasurable (σFin d) _
  have hN_zero : (σFin d) N = 0 := by rw [measure_toMeasurable]; exact hf'_ae
  let χ : SFin d → ℝ := N.indicator (fun _ ↦ 1)
  have hχ_m : Measurable χ := measurable_const.indicator hN_m
  have hχ_nn : ∀ s, 0 ≤ χ s := fun s ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) s
  have hχ_bdd : ∀ s, |χ s| ≤ 1 := fun s ↦ by
    dsimp only [χ]; by_cases hs : s ∈ N <;> simp [hs]
  have hχ_int : Integrable χ (σFin d) :=
    Integrable.of_bound hχ_m.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun s ↦ hχ_bdd s)
  have hχ_int_eq0 : ∫ s, χ s ∂σFin d = 0 := by
    dsimp only [χ]; rw [integral_indicator hN_m, setIntegral_const, Measure.real_def, hN_zero]; simp
  obtain ⟨hRχ_sl, hRχ_pr⟩ := integrable_radonTransformWeighted_of_measurable_bdd hd hχ_m hχ_bdd
  have hRχ_sl_ae0 : ∀ U, radonTransformWeighted χ U =ᵐ[σFin 2] 0 := fun U ↦ by
    refine (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun z ↦ radonTransformWeighted_nonneg hχ_nn U z)
      (hRχ_sl U)).mp ?_
    have hc := (integral_sliceCoordProj_mul_eq hd U (g := fun _ ↦ (1 : ℝ)) measurable_const
      (B := 1) (fun _ ↦ by simp) hχ_int).symm
    simpa only [one_mul, hχ_int_eq0] using hc
  have hRχ_pr_ae0 : Function.uncurry (radonTransformWeighted χ) =ᵐ[
      (stiefelUniformMeasure d hd).prod (σFin 2)] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall
        fun p : TauCeti.stiefel (EFin d) 2 × SFin 2 ↦ radonTransformWeighted_nonneg hχ_nn p.1 p.2)
      hRχ_pr).mp ?_
    change ∫ p, Function.uncurry (radonTransformWeighted χ) p ∂_ = 0
    rw [integral_prod _ hRχ_pr]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    have hc := (integral_sliceCoordProj_mul_eq hd U (g := fun _ ↦ (1 : ℝ)) measurable_const
      (B := 1) (fun _ ↦ by simp) hχ_int).symm
    simpa only [Function.uncurry_apply_pair, Pi.zero_apply, one_mul, hχ_int_eq0] using hc
  have h_eq_at : ∀ p : TauCeti.stiefel (EFin d) 2 × SFin 2,
      radonTransformWeighted χ p.1 p.2 = 0 →
      integrableOnHalf f_pos (framePerp p.1 p.2) (frameCircle p.1 p.2) →
      integrableOnHalf f_neg (framePerp p.1 p.2) (frameCircle p.1 p.2) →
      radonTransformWeighted f p.1 p.2 =
        radonTransformWeighted f_pos p.1 p.2 - radonTransformWeighted f_neg p.1 p.2 :=
    fun p hχ0 hpI hmI ↦ by
      set ξ := framePerp p.1 p.2; set v := frameCircle p.1 p.2
      have hχ_ae0 : (fun u : Metric.sphere (0 : (ℝ ∙ ξ.1)ᗮ) 1 ↦
          ⟪(Convex.orthoSphereIncl ξ u : EFin d), v.1⟫_ℝ * χ (Convex.orthoSphereIncl ξ u)) =ᵐ[
          ((volume : Measure (ℝ ∙ ξ.1)ᗮ).toSphere).restrict (openHalfSphere ξ v)] 0 := by
        refine (setIntegral_eq_zero_iff_of_nonneg_ae ?_
          (integrableOn_Sopen_of_measurable_bdd hχ_m hχ_bdd ξ v)).mp ?_
        · filter_upwards [ae_restrict_mem (measurableSet_openHalfSphere ξ v)] with u hu
          exact mul_nonneg hu.le (hχ_nn _)
        · rw [radonTransformWeighted_def] at hχ0; dsimp only at hχ0
          change Convex.weightedHemisphericalTransform χ ξ v = 0 at hχ0
          rwa [Convex.weightedHemisphericalTransform_eq_setIntegral_pos] at hχ0
      have h_ff'_ae : (fun u : Metric.sphere (0 : (ℝ ∙ ξ.1)ᗮ) 1 ↦
          ⟪(Convex.orthoSphereIncl ξ u : EFin d), v.1⟫_ℝ * f (Convex.orthoSphereIncl ξ u)) =ᵐ[
          ((volume : Measure (ℝ ∙ ξ.1)ᗮ).toSphere).restrict (openHalfSphere ξ v)]
          fun u ↦ ⟪(Convex.orthoSphereIncl ξ u : EFin d), v.1⟫_ℝ *
            (f_pos (Convex.orthoSphereIncl ξ u) - f_neg (Convex.orthoSphereIncl ξ u)) := by
        filter_upwards [hχ_ae0, ae_restrict_mem (measurableSet_openHalfSphere ξ v)] with
          u hu0 hupos
        have hχu : χ (Convex.orthoSphereIncl ξ u) = 0 :=
          (mul_eq_zero.mp hu0).resolve_left hupos.ne'
        have hnotN : Convex.orthoSphereIncl ξ u ∉ N := fun hm ↦ by simp [χ, hm] at hχu
        have hfeq : f (Convex.orthoSphereIncl ξ u) = f' (Convex.orthoSphereIncl ξ u) :=
          not_ne_iff.mp fun hne ↦ hnotN (subset_toMeasurable (σFin d) _ hne)
        have hpm : f' (Convex.orthoSphereIncl ξ u) =
            f_pos (Convex.orthoSphereIncl ξ u) - f_neg (Convex.orthoSphereIncl ξ u) := by
          rcases le_total 0 (f' (Convex.orthoSphereIncl ξ u)) with hx | hx <;>
            simp [f_pos, f_neg, hx]
        rw [hfeq, hpm]
      rw [radonTransformWeighted_def, radonTransformWeighted_def, radonTransformWeighted_def]
      dsimp only
      change Convex.weightedHemisphericalTransform f ξ v =
        Convex.weightedHemisphericalTransform f_pos ξ v -
        Convex.weightedHemisphericalTransform f_neg ξ v
      dsimp only [integrableOnHalf, openHalfSphere] at hpI hmI h_ff'_ae
      rw [Convex.weightedHemisphericalTransform_eq_setIntegral_pos,
        Convex.weightedHemisphericalTransform_eq_setIntegral_pos,
        Convex.weightedHemisphericalTransform_eq_setIntegral_pos,
        ← integral_sub hpI hmI]
      refine integral_congr_ae ?_
      filter_upwards [h_ff'_ae] with u hu
      rw [hu, mul_sub]
  refine ⟨fun U ↦ ?_, ?_⟩
  · refine ((hp_sl U).sub (hm_sl U)).congr ?_
    filter_upwards [hRχ_sl_ae0 U, hp_ae_sl U, hm_ae_sl U] with z hzχ hzp hzm
    exact (h_eq_at (U, z) hzχ hzp hzm).symm
  · refine (hp_pr.sub hm_pr).congr ?_
    filter_upwards [hRχ_pr_ae0, hp_ae_pr, hm_ae_pr] with p hpχ hpp hpm
    exact (h_eq_at p hpχ hpp hpm).symm

/-- Sharp slice density theorem (`L1284–1287`): for `0 ≤ f` integrable wrt `volume.toSphere`,
`slicePushforward U (σFin d |>.withDensity (ofReal ∘ f))` has `volume.toSphere`-density
`radonTransformWeighted f U`. -/
theorem slicePushforward_withDensity_eq {d : ℕ} (hd : 2 ≤ d)
    (U : TauCeti.stiefel (EFin d) 2) {f : SFin d → ℝ} (hf_nn : ∀ s, 0 ≤ f s)
    (hf_int : Integrable f (σFin d)) :
    slicePushforward U ((σFin d).withDensity (fun s ↦ ENNReal.ofReal (f s))) =
      (σFin 2).withDensity (fun z ↦ ENNReal.ofReal (radonTransformWeighted f U z)) := by
  ext A hA
  have hRf_int : Integrable (radonTransformWeighted f U) (σFin 2) :=
    (integrable_radonTransformWeighted hd hf_int).1 U
  let g : SFin 2 → ℝ := A.indicator (fun _ ↦ 1)
  have hg_m : Measurable g := measurable_const.indicator hA
  have hg_bdd : ∀ z, ‖g z‖ ≤ 1 := fun z ↦ by
    dsimp only [g]; by_cases hz : z ∈ A <;> simp [hz]
  have hgf_int : Integrable (fun s : SFin d ↦ g (sliceCoordProj U s) * f s) (σFin d) :=
    hf_int.bdd_mul ((hg_m.comp (measurable_sliceCoordProj U)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun _ ↦ hg_bdd _)
  have hgRf_int : Integrable (fun z : SFin 2 ↦ g z * radonTransformWeighted f U z) (σFin 2) :=
    hRf_int.bdd_mul hg_m.aestronglyMeasurable (Filter.Eventually.of_forall hg_bdd)
  have hlhs : slicePushforward U ((σFin d).withDensity (fun s ↦ ENNReal.ofReal (f s))) A =
      ENNReal.ofReal (∫ s, g (sliceCoordProj U s) * f s ∂σFin d) := by
    rw [slicePushforward_def, Measure.map_apply (measurable_sliceCoordProj U) hA,
      withDensity_apply _ (hA.preimage (measurable_sliceCoordProj U)),
      ← lintegral_indicator (hA.preimage (measurable_sliceCoordProj U)),
      ofReal_integral_eq_lintegral_ofReal hgf_int]
    · refine lintegral_congr fun s ↦ ?_
      dsimp only [g]
      by_cases hs : sliceCoordProj U s ∈ A
      · simp [hs]
      · simp [hs]
    · exact Filter.Eventually.of_forall fun s ↦ by
        dsimp only [g]; by_cases hs : sliceCoordProj U s ∈ A <;> simp [hs, hf_nn s]
  have hrhs : (σFin 2).withDensity (fun z ↦ ENNReal.ofReal (radonTransformWeighted f U z)) A =
      ENNReal.ofReal (∫ z, g z * radonTransformWeighted f U z ∂σFin 2) := by
    rw [withDensity_apply _ hA, ← lintegral_indicator hA,
      ofReal_integral_eq_lintegral_ofReal hgRf_int]
    · refine lintegral_congr fun z ↦ ?_
      dsimp only [g]
      by_cases hz : z ∈ A <;> simp [hz]
    · exact Filter.Eventually.of_forall fun z ↦ by
        dsimp only [g]; by_cases hz : z ∈ A <;> simp [hz, radonTransformWeighted_nonneg hf_nn U z]
  rw [hlhs, hrhs, integral_sliceCoordProj_mul_eq hd U hg_m hg_bdd hf_int]

private lemma isFiniteMeasure_withDensity_of_integrable {d : ℕ} {f : SFin d → ℝ}
    (hf_nn : ∀ s, 0 ≤ f s) (hf_int : Integrable f (σFin d)) :
    IsFiniteMeasure ((σFin d).withDensity (fun s ↦ ENNReal.ofReal (f s))) := ⟨by
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf_int (Filter.Eventually.of_forall hf_nn)]
  exact ENNReal.ofReal_lt_top⟩

/-- Sharp measure Radon transform density theorem (`L1284–1287`): for `0 ≤ f` integrable wrt
`volume.toSphere`, `radonMeasure d hd (μ_f)` has density `radonTransformWeighted f` wrt
`stiefelUniformMeasure d hd × volume.toSphere`. -/
theorem radonMeasure_withDensity_eq {d : ℕ} (hd : 2 ≤ d) {f : SFin d → ℝ}
    (hf_nn : ∀ s, 0 ≤ f s) (hf_int : Integrable f (σFin d)) :
    radonMeasure d hd ((σFin d).withDensity (fun s ↦ ENNReal.ofReal (f s))) =
      ((stiefelUniformMeasure d hd).prod (σFin 2)).withDensity
        (fun p ↦ ENNReal.ofReal (radonTransformWeighted f p.1 p.2)) := by
  let μf : Measure (SFin d) := (σFin d).withDensity (fun s ↦ ENNReal.ofReal (f s))
  have _ : IsFiniteMeasure μf := isFiniteMeasure_withDensity_of_integrable hf_nn hf_int
  have hRf_aem : AEMeasurable (fun p : TauCeti.stiefel (EFin d) 2 × SFin 2 ↦
      ENNReal.ofReal (radonTransformWeighted f p.1 p.2))
      ((stiefelUniformMeasure d hd).prod (σFin 2)) :=
    (integrable_radonTransformWeighted hd hf_int).2.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [← compProd_sliceKernel_eq_radonMeasure hd μf]
  ext A hA
  rw [Measure.compProd_apply hA, withDensity_apply _ hA, ← lintegral_indicator hA,
    lintegral_prod _ (hRf_aem.indicator hA)]
  refine lintegral_congr fun U ↦ ?_
  rw [sliceKernel_apply, slicePushforward_withDensity_eq hd U hf_nn hf_int,
    withDensity_apply _ (hA.preimage measurable_prodMk_left),
    ← lintegral_indicator (hA.preimage measurable_prodMk_left)]
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : (U, z) ∈ A <;> simp [hz]

/-- Sharp coarea-weighted adjoint identity (`eq:R*(g)`, `L1251`) for bounded Borel measurable
test functions `ψ` and `volume.toSphere`-integrable `f`. -/
theorem integral_radonTransformWeighted_mul_eq_integral_radonBackproj_of_measurable {d : ℕ}
    (hd : 2 ≤ d) {ψ : TauCeti.stiefel (EFin d) 2 × SFin 2 → ℝ} (hψ_m : Measurable ψ)
    {M : ℝ} (hψ_bdd : ∀ p, ‖ψ p‖ ≤ M) {f : SFin d → ℝ} (hf : Integrable f (σFin d)) :
    ∫ p, radonTransformWeighted f p.1 p.2 * ψ p ∂((stiefelUniformMeasure d hd).prod (σFin 2)) =
      ∫ s, f s * radonBackproj d hd ψ s ∂σFin d := by
  have hRf_int := (integrable_radonTransformWeighted hd hf).2
  have hlhs_int : Integrable (fun p : TauCeti.stiefel (EFin d) 2 × SFin 2 ↦
      radonTransformWeighted f p.1 p.2 * ψ p) ((stiefelUniformMeasure d hd).prod (σFin 2)) :=
    hRf_int.mul_bdd hψ_m.aestronglyMeasurable (Filter.Eventually.of_forall hψ_bdd)
  have hrhs_int : Integrable (fun q : TauCeti.stiefel (EFin d) 2 × SFin d ↦
      ψ (q.1, sliceCoordProj q.1 q.2) * f q.2) ((stiefelUniformMeasure d hd).prod (σFin d)) := by
    have hm : Measurable (fun q : TauCeti.stiefel (EFin d) 2 × SFin d ↦
        ψ (q.1, sliceCoordProj q.1 q.2)) :=
      hψ_m.comp (measurable_fst.prodMk measurable_uncurry_sliceCoordProj)
    exact (hf.comp_snd (stiefelUniformMeasure d hd)).bdd_mul hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ hψ_bdd _)
  rw [integral_prod _ hlhs_int]
  have h_inner : ∀ U : TauCeti.stiefel (EFin d) 2,
      (∫ z, radonTransformWeighted f U z * ψ (U, z) ∂σFin 2) =
        ∫ s, ψ (U, sliceCoordProj U s) * f s ∂σFin d := fun U ↦ by
    have hc := (integral_sliceCoordProj_mul_eq hd U (g := fun z ↦ ψ (U, z))
      (hψ_m.comp (measurable_const.prodMk measurable_id)) (fun z ↦ hψ_bdd (U, z)) hf).symm
    simpa only [mul_comm] using hc
  simp_rw [h_inner]
  rw [← integral_prod _ hrhs_int, integral_prod_symm _ hrhs_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [radonBackproj_apply, mul_comm, ← integral_mul_const]

/-- Sharp coarea-weighted adjoint identity (`eq:R*(g)`, `L1251`) for continuous test functions
`ψ` and `volume.toSphere`-integrable `f`. -/
theorem integral_radonTransformWeighted_mul_eq_integral_radonBackproj {d : ℕ} (hd : 2 ≤ d)
    (ψ : C(TauCeti.stiefel (EFin d) 2 × SFin 2, ℝ)) {f : SFin d → ℝ}
    (hf : Integrable f (σFin d)) :
    ∫ p, radonTransformWeighted f p.1 p.2 * ψ p ∂((stiefelUniformMeasure d hd).prod (σFin 2)) =
      ∫ s, f s * radonBackproj d hd ψ s ∂σFin d := by
  obtain ⟨M, hM⟩ := (isCompact_univ : IsCompact (Set.univ :
    Set (TauCeti.stiefel (EFin d) 2 × SFin 2))).exists_bound_of_continuousOn
      ψ.continuous.continuousOn
  exact integral_radonTransformWeighted_mul_eq_integral_radonBackproj_of_measurable hd
    ψ.continuous.measurable (fun p ↦ hM p (Set.mem_univ p)) hf

private lemma toSphere_fin_two_univ : (σFin 2) Set.univ = ENNReal.ofReal (2 * Real.pi) := by
  rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin]
  norm_num [Real.Gamma_one]

private lemma toSphere_fin_three_univ : (σFin 3) Set.univ = ENNReal.ofReal (4 * Real.pi) := by
  have hval : (2 : ℝ) * Real.pi ^ ((3 : ℝ) / 2) / Real.Gamma ((3 : ℝ) / 2) = 4 * Real.pi := by
    have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq, show (1 : ℝ) / 2 + 1 = 1 + 1 / 2 by ring,
      Real.rpow_add Real.pi_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
    field_simp; ring
  rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin]
  norm_num [hval]

/-- On `𝕊²`, the constant density `(4π)⁻¹` wrt `volume.toSphere` defines a probability measure. -/
theorem isProbabilityMeasure_withDensity_const_sphere_three :
    IsProbabilityMeasure ((σFin 3).withDensity (fun _ : SFin 3 ↦ ENNReal.ofReal (4 * Real.pi)⁻¹)) :=
  ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_const, toSphere_fin_three_univ,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (4 * Real.pi)⁻¹),
      inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]⟩

/-- For `d = 3`, the unweighted Radon transform of the constant density `(4π)⁻¹` is identically
`1 / 4`. -/
theorem radonTransformUnweighted_const_fin_three (U : TauCeti.stiefel (EFin 3) 2) (z : SFin 2) :
    radonTransformUnweighted (fun _ : SFin 3 ↦ (4 * Real.pi)⁻¹) U z = 1 / 4 := by
  have hU := stiefel_data U
  rw [radonTransformUnweighted_def]; dsimp only
  rw [show (fun _ : SFin 3 ↦ (4 * Real.pi)⁻¹) =
      fun u ↦ (4 * Real.pi)⁻¹ * (fun _ : SFin 3 ↦ (1 : ℝ)) u by ext; ring,
    Convex.hemisphericalTransform_const_mul,
    Convex.hemisphericalTransform_const_one_fin_three
      (Convex.inner_planePerpVec_planeCircleVec (U.1 0) (U.1 1) hU.1 hU.2.1 hU.2.2 z)]
  field_simp

/-- Disproof of the unweighted adjoint identity (`eq:R*(g)`) on `𝕊²`: for the uniform probability
density `f(s) = (4π)⁻¹` and `ψ ≡ 1`, the unweighted integral equals `π / 2 ≠ 1` (wrt `σFin 2`)
and `1 / 4 ≠ 1` (wrt `uniformSphereMeasure (EFin 2)`). -/
theorem radonTransformUnweighted_adjoint_counterexample :
    (∫ p, radonTransformUnweighted (fun _ : SFin 3 ↦ (4 * Real.pi)⁻¹) p.1 p.2 * (1 : ℝ)
        ∂((stiefelUniformMeasure 3 (by omega)).prod (σFin 2)) ≠
      ∫ s, (4 * Real.pi)⁻¹ * radonBackproj 3 (by omega) (fun _ ↦ 1) s ∂σFin 3) ∧
    (∫ p, radonTransformUnweighted (fun _ : SFin 3 ↦ (4 * Real.pi)⁻¹) p.1 p.2 * (1 : ℝ)
        ∂((stiefelUniformMeasure 3 (by omega)).prod
          (TauCeti.Probability.uniformSphereMeasure (EFin 2))) ≠
      ∫ s, (4 * Real.pi)⁻¹ * radonBackproj 3 (by omega) (fun _ ↦ 1) s ∂σFin 3) := by
  have hback : ∀ s : SFin 3, radonBackproj 3 (by omega) (fun _ ↦ (1 : ℝ)) s = 1 := fun s ↦ by
    rw [radonBackproj_apply, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hrhs : ∫ s : SFin 3, (4 * Real.pi)⁻¹ * radonBackproj 3 (by omega) (fun _ ↦ 1) s
      ∂σFin 3 = 1 := by
    simp_rw [hback, mul_one, integral_const, smul_eq_mul, Measure.real_def, toSphere_fin_three_univ,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * Real.pi)]
    exact mul_inv_cancel₀ (by positivity)
  have hlhs1 : ∫ p, radonTransformUnweighted (fun _ : SFin 3 ↦ (4 * Real.pi)⁻¹) p.1 p.2 * (1 : ℝ)
      ∂((stiefelUniformMeasure 3 (by omega)).prod (σFin 2)) = Real.pi / 2 := by
    simp_rw [radonTransformUnweighted_const_fin_three, mul_one, integral_const, smul_eq_mul,
      Measure.real_def]
    rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ, one_mul, toSphere_fin_two_univ,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi)]
    ring
  have hlhs2 : ∫ p, radonTransformUnweighted (fun _ : SFin 3 ↦ (4 * Real.pi)⁻¹) p.1 p.2 * (1 : ℝ)
      ∂((stiefelUniformMeasure 3 (by omega)).prod
        (TauCeti.Probability.uniformSphereMeasure (EFin 2))) = 1 / 4 := by
    simp_rw [radonTransformUnweighted_const_fin_three, mul_one, integral_const, smul_eq_mul,
      probReal_univ, one_mul]
  rw [hlhs1, hlhs2, hrhs]
  exact ⟨by linarith [Real.pi_gt_three], by norm_num⟩

/-- Disproof of the unweighted slice density remark (`L1284–1287`) on `𝕊²`: for the uniform
probability density `f(s) = (4π)⁻¹`, `radonTransformUnweighted f U` integrates to `π / 2 ≠ 1` wrt
`σFin 2` and `1 / 4 ≠ 1` wrt `uniformSphereMeasure (EFin 2)`, so it cannot be the density of the
probability measure `slicePushforward U μ_f`. -/
theorem radonTransformUnweighted_not_density_of_slicePushforward (U : TauCeti.stiefel (EFin 3) 2) :
    slicePushforward U ((σFin 3).withDensity (fun _ ↦ ENNReal.ofReal (4 * Real.pi)⁻¹)) ≠
      (σFin 2).withDensity
        (fun z ↦ ENNReal.ofReal (radonTransformUnweighted (fun _ : SFin 3 ↦ (4 * Real.pi)⁻¹) U z)) ∧
    slicePushforward U ((σFin 3).withDensity (fun _ ↦ ENNReal.ofReal (4 * Real.pi)⁻¹)) ≠
      (TauCeti.Probability.uniformSphereMeasure (EFin 2)).withDensity
        (fun z ↦ ENNReal.ofReal
          (radonTransformUnweighted (fun _ : SFin 3 ↦ (4 * Real.pi)⁻¹) U z)) := by
  have _ := isProbabilityMeasure_withDensity_const_sphere_three
  have h1 : slicePushforward U ((σFin 3).withDensity (fun _ ↦ ENNReal.ofReal (4 * Real.pi)⁻¹))
      Set.univ = 1 := measure_univ
  have hr1 : ((σFin 2).withDensity
      (fun z ↦ ENNReal.ofReal (radonTransformUnweighted (fun _ : SFin 3 ↦ (4 * Real.pi)⁻¹) U z)))
      Set.univ = ENNReal.ofReal (Real.pi / 2) := by
    simp_rw [withDensity_apply _ MeasurableSet.univ, radonTransformUnweighted_const_fin_three,
      setLIntegral_const, toSphere_fin_two_univ]
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    congr 1; ring
  have hr2 : ((TauCeti.Probability.uniformSphereMeasure (EFin 2)).withDensity
      (fun z ↦ ENNReal.ofReal (radonTransformUnweighted (fun _ : SFin 3 ↦ (4 * Real.pi)⁻¹) U z)))
      Set.univ = ENNReal.ofReal (1 / 4) := by
    simp_rw [withDensity_apply _ MeasurableSet.univ, radonTransformUnweighted_const_fin_three,
      setLIntegral_const, measure_univ, mul_one]
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have h := congrArg (fun m : Measure (SFin 2) ↦ m Set.univ) heq
    rw [h1, hr1, ← ENNReal.ofReal_one,
      ENNReal.ofReal_eq_ofReal_iff zero_le_one (by positivity)] at h
    linarith [Real.pi_gt_three]
  · have h := congrArg (fun m : Measure (SFin 2) ↦ m Set.univ) heq
    rw [h1, hr2, ← ENNReal.ofReal_one, ENNReal.ofReal_eq_ofReal_iff zero_le_one (by norm_num)] at h
    norm_num at h

/-- Slice pushforward injectivity on continuous nonnegative densities: if
`P^U_# μ_{f₁} = P^U_# μ_{f₂}` for `σ`-almost every `U ∈ V₂(ℝᵈ)` (`2 ≤ d`), then `f₁ = f₂`. -/
theorem eq_of_ae_slicePushforward_withDensity_eq {d : ℕ} (hd : 2 ≤ d)
    {f₁ f₂ : SFin d → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hf₁_nn : ∀ s, 0 ≤ f₁ s) (hf₂_nn : ∀ s, 0 ≤ f₂ s)
    (h : ∀ᵐ U ∂stiefelUniformMeasure d hd,
      slicePushforward U ((σFin d).withDensity (fun s ↦ ENNReal.ofReal (f₁ s))) =
        slicePushforward U ((σFin d).withDensity (fun s ↦ ENNReal.ofReal (f₂ s)))) :
    f₁ = f₂ := by
  have hf₁_int : Integrable f₁ (σFin d) :=
    hf₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf₂_int : Integrable f₂ (σFin d) :=
    hf₂.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hae_U : ∀ᵐ U ∂stiefelUniformMeasure d hd,
      radonTransformWeighted f₁ U = radonTransformWeighted f₂ U := by
    filter_upwards [h] with U hU
    rw [slicePushforward_withDensity_eq hd U hf₁_nn hf₁_int,
      slicePushforward_withDensity_eq hd U hf₂_nn hf₂_int] at hU
    exact MeasureTheory.continuous_eq_of_withDensity_ofReal_eq
      ((continuous_radonTransformWeighted hf₁).comp (continuous_const.prodMk continuous_id))
      ((continuous_radonTransformWeighted hf₂).comp (continuous_const.prodMk continuous_id))
      (radonTransformWeighted_nonneg hf₁_nn U) (radonTransformWeighted_nonneg hf₂_nn U) hU
  have hR_all : ∀ U z, radonTransformWeighted f₁ U z = radonTransformWeighted f₂ U z := fun U z ↦ by
    have hae_z : (fun W ↦ radonTransformWeighted f₁ W z) =ᵐ[stiefelUniformMeasure d hd]
        fun W ↦ radonTransformWeighted f₂ W z := by
      filter_upwards [hae_U] with W hW
      exact congrFun hW z
    have hcont₁ : Continuous (fun W ↦ radonTransformWeighted f₁ W z) :=
      (continuous_radonTransformWeighted hf₁).comp (continuous_id.prodMk continuous_const)
    have hcont₂ : Continuous (fun W ↦ radonTransformWeighted f₂ W z) :=
      (continuous_radonTransformWeighted hf₂).comp (continuous_id.prodMk continuous_const)
    exact congrFun ((hcont₁.ae_eq_iff_eq (stiefelUniformMeasure d hd) hcont₂).mp hae_z) U
  exact eq_of_radonTransformWeighted_eq hd hf₁ hf₂ hR_all

/-- Measure Radon transform injectivity on continuous nonnegative densities (`2 ≤ d`): if
`radonMeasure d hd μ_{f₁} = radonMeasure d hd μ_{f₂}`, then `f₁ = f₂`. -/
theorem eq_of_radonMeasure_withDensity_eq {d : ℕ} (hd : 2 ≤ d)
    {f₁ f₂ : SFin d → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hf₁_nn : ∀ s, 0 ≤ f₁ s) (hf₂_nn : ∀ s, 0 ≤ f₂ s)
    (h : radonMeasure d hd ((σFin d).withDensity (fun s ↦ ENNReal.ofReal (f₁ s))) =
      radonMeasure d hd ((σFin d).withDensity (fun s ↦ ENNReal.ofReal (f₂ s)))) :
    f₁ = f₂ := by
  have _ := isFiniteMeasure_withDensity_of_integrable hf₁_nn
    (hf₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have _ := isFiniteMeasure_withDensity_of_integrable hf₂_nn
    (hf₂.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  exact eq_of_ae_slicePushforward_withDensity_eq hd hf₁ hf₂ hf₁_nn hf₂_nn
    (ae_slicePushforward_eq_of_radonMeasure_eq hd h)

end Papers.arxiv_2411_06055
