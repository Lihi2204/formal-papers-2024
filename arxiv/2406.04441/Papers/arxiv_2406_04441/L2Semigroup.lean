module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Garofalo, Alessandra Lunardi,
   "Schrödinger semigroups and the Hörmander hypoellipticity condition", arXiv:2406.04441v1,
   https://arxiv.org/abs/2406.04441. Copyright © 2024 Nicola Garofalo, Alessandra Lunardi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2406_04441.CauchyProblem
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.GrowthBound
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Extension of the Schrödinger Semigroup to $L^2(\mathbb{R}^m)$

This module formalizes the first half of Theorem 3.1 (`\label{T:sgL2}`) in Section 3
(`\label{S:sg}`) of Nicola Garofalo and Alessandra Lunardi, *"Schrödinger semigroups and the
Hörmander hypoellipticity condition"*, `arXiv:2406.04441v1` (2024), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* **Exact $L^2$ norm identity (`\eqref{finale}`)**: `norm_toLp_two_schrodingerSemigroupSchwartz`
  establishes `‖𝒯(t) φ‖_{L²} = e^{-(tr B / 2) t} ‖φ‖_{L²}` for `φ ∈ 𝓢(ℝ^m, ℂ)`.
* **Unique strongly continuous extension (`\eqref{iso}`, `\eqref{sc1}`, `\eqref{sc3}`)**:
  `schrodingerSemigroupL2` extends `𝒯(t)` continuously to `L²(ℝ^m, ℂ)` with uniqueness
  `schrodingerSemigroupL2_unique`, norm identity `norm_schrodingerSemigroupL2`, semigroup laws
  `schrodingerSemigroupL2_zero` and `schrodingerSemigroupL2_add`, and strong continuity at `0⁺`
  (`tendsto_schrodingerSemigroupL2_toLp_schwartz_nhdsGE_zero`,
  `tendsto_schrodingerSemigroupL2_nhdsGE_zero`).
* **Canonical `TauCeti` C₀-semigroup wrapper and growth bound**: `schrodingerC0SemigroupL2` and
  `hasGrowthBound_schrodingerC0SemigroupL2` (`HasGrowthBound (-B.trace / 2) 1`). The infinitesimal
  generator `𝓛₂` and Schwartz core theorem are proved in `SchwartzCore`.
-/

public section

namespace Papers.arxiv_2406_04441

open MeasureTheory Filter Topology
open scoped FourierTransform InnerProductSpace Matrix Matrix.Norms.Operator NNReal SchwartzMap

private abbrev ESp (m : ℕ) := EuclideanSpace ℝ (Fin m)
private abbrev SchwartzC (m : ℕ) := 𝓢(EuclideanSpace ℝ (Fin m), ℂ)
private noncomputable abbrev L2Space (m : ℕ) :=
  Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))

private noncomputable def toL2Schwartz (m : ℕ) : SchwartzC m →L[ℂ] L2Space m :=
  SchwartzMap.toLpCLM ℂ ℂ 2 volume

private theorem toL2Schwartz_apply {m : ℕ} (φ : SchwartzC m) :
    toL2Schwartz m φ = φ.toLp 2 volume :=
  rfl

private theorem injective_toL2Schwartz (m : ℕ) : Function.Injective (toL2Schwartz m) :=
  SchwartzMap.injective_toLp (2 : ENNReal) (volume : Measure (ESp m))

private theorem denseRange_toL2Schwartz (m : ℕ) : DenseRange (toL2Schwartz m) :=
  SchwartzMap.denseRange_toLpCLM (by simp : (2 : ENNReal) ≠ ⊤)

section L2NormIdentity

private theorem integral_comp_expDriftCLE_real {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ)
    (g : ESp m → ℝ) :
    ∫ x : ESp m, g (expDriftCLE B t x) = Real.exp (-t * B.trace) * ∫ y : ESp m, g y := by
  have hdet_val :
      LinearMap.det ((expDriftCLE B t).toContinuousLinearMap : ESp m →ₗ[ℝ] ESp m) =
        Real.exp (t * B.trace) := by
    let e : ESp m ≃ₗ[ℝ] (Fin m → ℝ) := WithLp.linearEquiv 2 ℝ (Fin m → ℝ)
    have hconj :
        (e : ESp m →ₗ[ℝ] (Fin m → ℝ)).comp
          (((expDriftCLE B t).toContinuousLinearMap : ESp m →ₗ[ℝ] ESp m).comp
            (e.symm : (Fin m → ℝ) →ₗ[ℝ] ESp m)) =
          Matrix.toLin' (NormedSpace.exp (t • B)) := by ext v i; rfl
    rw [← LinearMap.det_conj _ e, hconj, LinearMap.det_toLin', Matrix.det_exp,
      Matrix.trace_smul, smul_eq_mul, ← Real.exp_eq_exp_ℝ]
  have hdet : LinearMap.det ((expDriftCLE B t).toContinuousLinearMap : ESp m →ₗ[ℝ] ESp m) ≠ 0 := by
    rw [hdet_val]; exact (Real.exp_pos _).ne'
  have hmap := (expDriftCLE B t).toHomeomorph.measurableEmbedding.integral_map g (μ := volume)
  simp only [ContinuousLinearEquiv.coe_toHomeomorph] at hmap
  rw [← hmap]
  change (∫ y : ESp m, g y ∂Measure.map
    ((expDriftCLE B t).toContinuousLinearMap : ESp m →ₗ[ℝ] ESp m) volume) = _
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (ESp m)) hdet,
    integral_smul_measure, hdet_val, abs_of_pos (inv_pos.mpr (Real.exp_pos _)),
    ENNReal.toReal_ofReal (by positivity), ← Real.exp_neg, neg_mul, smul_eq_mul]

private theorem norm_cexp_neg_four_pi_sq_I_mul_real (r : ℝ) :
    ‖Complex.exp (-4 * Real.pi ^ 2 * Complex.I * (r : ℂ))‖ = 1 := by
  have heq : -4 * (Real.pi : ℂ) ^ 2 * Complex.I * (r : ℂ) =
      (((-4 * Real.pi ^ 2 * r : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [heq]; exact Complex.norm_exp_ofReal_mul_I _

private theorem norm_toLp_two_schrodingerSemigroupSchwartz_of_real {m : ℕ}
    (Q B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) (φ : SchwartzC m) :
    ‖SchwartzMap.toLpCLM ℂ ℂ 2 volume (schrodingerSemigroupSchwartz Q B t φ)‖ =
      Real.exp (-B.trace / 2 * t) * ‖SchwartzMap.toLpCLM ℂ ℂ 2 volume φ‖ := by
  rw [SchwartzMap.toLpCLM_apply, SchwartzMap.toLpCLM_apply,
    SchwartzMap.norm_toLp' (by simp) (by simp),
    SchwartzMap.norm_toLp' (by simp) (by simp)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← SchwartzMap.integral_norm_sq_fourier (schrodingerSemigroupSchwartz Q B t φ)]
  have hpoint : ∀ ξ : ESp m,
      ‖(𝓕 (schrodingerSemigroupSchwartz Q B t φ)) ξ‖ ^ 2 =
        Real.exp (-2 * t * B.trace) * ‖(𝓕 φ) (expDriftCLE Bᵀ (-t) ξ)‖ ^ 2 := by
    intro ξ
    rw [fourier_schrodingerSemigroupSchwartz, norm_mul, norm_mul,
      norm_cexp_neg_four_pi_sq_I_mul_real, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), ← SchwartzMap.fourier_coe]
    change (Real.exp (-t * B.trace) * ‖(𝓕 φ) (expDriftCLE Bᵀ (-t) ξ)‖) ^ 2 = _
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  simp_rw [hpoint, integral_const_mul]
  have hcov := integral_comp_expDriftCLE_real Bᵀ (-t) (fun y : ESp m ↦ ‖(𝓕 φ) y‖ ^ 2)
  rw [hcov, ← SchwartzMap.integral_norm_sq_fourier φ]
  have hexp :
      Real.exp (-2 * t * B.trace) * Real.exp (- -t * Bᵀ.trace) = Real.exp (-t * B.trace) := by
    rw [Matrix.trace_transpose, ← Real.exp_add]; congr 1; ring
  calc (Real.exp (-2 * t * B.trace) *
        (Real.exp (- -t * Bᵀ.trace) * ∫ y : ESp m, ‖(𝓕 φ) y‖ ^ 2)) ^ (2 : ℝ)⁻¹
      = (Real.exp (-t * B.trace) * ∫ y : ESp m, ‖(𝓕 φ) y‖ ^ 2) ^ (2 : ℝ)⁻¹ := by
          rw [← mul_assoc, hexp]
    _ = Real.exp (-B.trace / 2 * t) * (∫ y : ESp m, ‖(𝓕 φ) y‖ ^ 2) ^ (2 : ℝ)⁻¹ := by
          rw [Real.mul_rpow (Real.exp_pos _).le (integral_nonneg fun _ ↦ sq_nonneg _),
            ← Real.exp_mul]; congr 2; ring

/-- Exact `L²` norm identity `\eqref{finale}` on Schwartz space:
`‖𝒯(t) φ‖_{L²} = e^{-(tr B / 2) t} ‖φ‖_{L²}` for all `t : ℝ`. -/
theorem norm_toLp_two_schrodingerSemigroupSchwartz {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
    (t : ℝ) (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    ‖SchwartzMap.toLpCLM ℂ ℂ 2 volume (schrodingerSemigroupSchwartz Q B t φ)‖ =
      Real.exp (-B.trace / 2 * t) * ‖SchwartzMap.toLpCLM ℂ ℂ 2 volume φ‖ :=
  norm_toLp_two_schrodingerSemigroupSchwartz_of_real Q B t φ

end L2NormIdentity

section L2ExtensionAndSemigroup

private noncomputable def schwartzRangeL2 (m : ℕ) : Submodule ℂ (L2Space m) :=
  LinearMap.range (toL2Schwartz m : SchwartzC m →ₗ[ℂ] L2Space m)

private theorem mem_schwartzRangeL2_iff {m : ℕ} {u : L2Space m} :
    u ∈ schwartzRangeL2 m ↔ ∃ φ, toL2Schwartz m φ = u :=
  Iff.rfl

private theorem denseRange_schwartzRangeL2_subtypeL (m : ℕ) :
    DenseRange (schwartzRangeL2 m).subtypeL := by
  have hrange : Set.range (schwartzRangeL2 m).subtypeL = Set.range (toL2Schwartz m) := by
    ext u
    exact ⟨fun ⟨⟨_, φ, hφ⟩, hu⟩ ↦ ⟨φ, hφ.trans hu⟩, fun ⟨φ, hφ⟩ ↦ ⟨⟨_, φ, rfl⟩, hφ⟩⟩
  rw [DenseRange, hrange]
  exact denseRange_toL2Schwartz m

private noncomputable def preimageSchwartz {m : ℕ} (u : schwartzRangeL2 m) : SchwartzC m :=
  Classical.choose (mem_schwartzRangeL2_iff.mp u.2)

private theorem toL2Schwartz_preimageSchwartz {m : ℕ} (u : schwartzRangeL2 m) :
    toL2Schwartz m (preimageSchwartz u) = u :=
  Classical.choose_spec (mem_schwartzRangeL2_iff.mp u.2)

private noncomputable def schrodingerPreSemigroupFun {m : ℕ}
    (Q B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) (u : schwartzRangeL2 m) : L2Space m :=
  toL2Schwartz m (schrodingerSemigroupSchwartz Q B t (preimageSchwartz u))

private noncomputable def schrodingerPreSemigroupCLM {m : ℕ}
    (Q B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) : schwartzRangeL2 m →L[ℂ] L2Space m :=
  LinearMap.mkContinuous
    { toFun := schrodingerPreSemigroupFun Q B t
      map_add' := fun u₁ u₂ ↦ by
        have h : preimageSchwartz (u₁ + u₂) = preimageSchwartz u₁ + preimageSchwartz u₂ :=
          injective_toL2Schwartz m ((toL2Schwartz_preimageSchwartz (u₁ + u₂)).trans
            ((congrArg₂ (· + ·) (toL2Schwartz_preimageSchwartz u₁).symm
              (toL2Schwartz_preimageSchwartz u₂).symm).trans
              (map_add (toL2Schwartz m) _ _).symm))
        dsimp only [schrodingerPreSemigroupFun]; rw [h, map_add, map_add]
      map_smul' := fun c u ↦ by
        have h : preimageSchwartz (c • u) = c • preimageSchwartz u :=
          injective_toL2Schwartz m ((toL2Schwartz_preimageSchwartz (c • u)).trans
            ((congrArg (c • ·) (toL2Schwartz_preimageSchwartz u).symm).trans
              (map_smul (toL2Schwartz m) _ _).symm))
        dsimp only [schrodingerPreSemigroupFun]; rw [h, RingHom.id_apply, map_smul, map_smul] }
    (Real.exp (-B.trace / 2 * t))
    (fun u ↦ by
      change ‖toL2Schwartz m (schrodingerSemigroupSchwartz Q B t (preimageSchwartz u))‖ ≤
        Real.exp (-B.trace / 2 * t) * ‖u‖
      calc ‖toL2Schwartz m (schrodingerSemigroupSchwartz Q B t (preimageSchwartz u))‖
          ≤ Real.exp (-B.trace / 2 * t) * ‖toL2Schwartz m (preimageSchwartz u)‖ :=
            (norm_toLp_two_schrodingerSemigroupSchwartz_of_real Q B t _).le
        _ = Real.exp (-B.trace / 2 * t) * ‖u‖ := by
            rw [toL2Schwartz_preimageSchwartz u]; rfl)

/-- Unique continuous `ℂ`-linear extension of `𝒯(t)` from `𝓢(ℝ^m, ℂ)` to `L²(ℝ^m, ℂ)`
(Theorem 3.1, `\label{T:sgL2}`). -/
noncomputable def schrodingerSemigroupL2 {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) :=
  (schrodingerPreSemigroupCLM Q B t).extend (schwartzRangeL2 m).subtypeL

/-- On Schwartz functions, `schrodingerSemigroupL2 Q B t` agrees with
`schrodingerSemigroupSchwartz Q B t`. -/
theorem schrodingerSemigroupL2_toLp_schwartz {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    schrodingerSemigroupL2 Q B t (SchwartzMap.toLpCLM ℂ ℂ 2 volume φ) =
      SchwartzMap.toLpCLM ℂ ℂ 2 volume (schrodingerSemigroupSchwartz Q B t φ) := by
  change schrodingerSemigroupL2 Q B t ((schwartzRangeL2 m).subtypeL ⟨toL2Schwartz m φ, ⟨φ, rfl⟩⟩) =
    toL2Schwartz m (schrodingerSemigroupSchwartz Q B t φ)
  rw [schrodingerSemigroupL2,
    ContinuousLinearMap.extend_eq _ (denseRange_schwartzRangeL2_subtypeL m)
      (Isometry.isUniformInducing fun _ _ ↦ rfl)]
  dsimp only [schrodingerPreSemigroupCLM, LinearMap.mkContinuous_apply, schrodingerPreSemigroupFun]
  exact congrArg (fun ψ ↦ toL2Schwartz m (schrodingerSemigroupSchwartz Q B t ψ))
    (injective_toL2Schwartz m
      (Classical.choose_spec (⟨φ, rfl⟩ : ∃ ψ, toL2Schwartz m ψ = toL2Schwartz m φ)))

/-- Simp-normal form of `schrodingerSemigroupL2_toLp_schwartz`:
`schrodingerSemigroupL2 Q B t (φ.toLp 2 volume) =`
`(schrodingerSemigroupSchwartz Q B t φ).toLp 2 volume`. -/
@[simp]
theorem schrodingerSemigroupL2_toLp {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    schrodingerSemigroupL2 Q B t (φ.toLp 2 volume) =
      (schrodingerSemigroupSchwartz Q B t φ).toLp 2 volume := by
  simpa only [SchwartzMap.toLpCLM_apply] using schrodingerSemigroupL2_toLp_schwartz Q B t φ

/-- Uniqueness of the continuous linear extension `schrodingerSemigroupL2 Q B t` from `𝓢(ℝ^m, ℂ)`
to `L²(ℝ^m, ℂ)`. -/
theorem schrodingerSemigroupL2_unique {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ)
    (T : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m))))
    (hT : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ),
      T (SchwartzMap.toLpCLM ℂ ℂ 2 volume φ) =
        SchwartzMap.toLpCLM ℂ ℂ 2 volume (schrodingerSemigroupSchwartz Q B t φ)) :
    T = schrodingerSemigroupL2 Q B t := by
  ext1 f
  refine (denseRange_toL2Schwartz m).induction_on f
    (isClosed_eq T.continuous (schrodingerSemigroupL2 Q B t).continuous) fun φ ↦ ?_
  exact (hT φ).trans (schrodingerSemigroupL2_toLp_schwartz Q B t φ).symm

/-- Exact `L²` norm identity `\eqref{iso}`:
`‖𝒯(t) f‖_{L²} = e^{-(tr B / 2) t} ‖f‖_{L²}` for all `f ∈ L²(ℝ^m, ℂ)`. -/
theorem norm_schrodingerSemigroupL2 {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    ‖schrodingerSemigroupL2 Q B t f‖ = Real.exp (-B.trace / 2 * t) * ‖f‖ := by
  refine (denseRange_toL2Schwartz m).induction_on f
    (isClosed_eq ((schrodingerSemigroupL2 Q B t).continuous.norm)
      (continuous_const.mul continuous_norm)) fun φ ↦ ?_
  change ‖schrodingerSemigroupL2 Q B t (SchwartzMap.toLpCLM ℂ ℂ 2 volume φ)‖ =
    Real.exp (-B.trace / 2 * t) * ‖SchwartzMap.toLpCLM ℂ ℂ 2 volume φ‖
  rw [schrodingerSemigroupL2_toLp_schwartz]
  exact norm_toLp_two_schrodingerSemigroupSchwartz_of_real Q B t φ

/-- Operator-norm bound `‖𝒯(t)‖ ≤ e^{-(tr B / 2) t}` on `L²(ℝ^m, ℂ)`. -/
theorem opNorm_schrodingerSemigroupL2_le {m : ℕ}
    (Q B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    ‖schrodingerSemigroupL2 Q B t‖ ≤ Real.exp (-B.trace / 2 * t) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun f ↦
    (norm_schrodingerSemigroupL2 Q B t f).le

/-- Identity property at `t = 0`: `𝒯(0) = 1` on `L²(ℝ^m, ℂ)`. -/
@[simp]
theorem schrodingerSemigroupL2_zero {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) :
    schrodingerSemigroupL2 Q B 0 = 1 := by
  symm
  refine schrodingerSemigroupL2_unique Q B 0 1 fun φ ↦ ?_
  simp only [one_apply_eq_self, schrodingerSemigroupSchwartz_zero]

/-- Semigroup law on `L²(ℝ^m, ℂ)`: `𝒯(s + t) = 𝒯(s) ∘ 𝒯(t)`. -/
theorem schrodingerSemigroupL2_add {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) (s t : ℝ) :
    schrodingerSemigroupL2 Q B (s + t) =
      schrodingerSemigroupL2 Q B s ∘L schrodingerSemigroupL2 Q B t := by
  symm
  refine schrodingerSemigroupL2_unique Q B (s + t)
    (schrodingerSemigroupL2 Q B s ∘L schrodingerSemigroupL2 Q B t) fun φ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, schrodingerSemigroupL2_toLp_schwartz,
    schrodingerSemigroupSchwartz_add]

/-- Right continuity `\eqref{sc1}` at `t = 0⁺` on Schwartz functions in `L²(ℝ^m, ℂ)`. -/
theorem tendsto_schrodingerSemigroupL2_toLp_schwartz_nhdsGE_zero {m : ℕ}
    (Q B : Matrix (Fin m) (Fin m) ℝ) (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    Tendsto (fun t : ℝ ↦
      schrodingerSemigroupL2 Q B t (SchwartzMap.toLpCLM ℂ ℂ 2 volume φ))
      (𝓝[≥] 0) (𝓝 (SchwartzMap.toLpCLM ℂ ℂ 2 volume φ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hgt :
      Tendsto (fun t : ℝ ↦
        ‖schrodingerSemigroupL2 Q B t (SchwartzMap.toLpCLM ℂ ℂ 2 volume φ) -
          SchwartzMap.toLpCLM ℂ ℂ 2 volume φ‖) (𝓝[>] 0) (𝓝 0) := by
    have heq :
        (fun t : ℝ ↦
          ‖schrodingerSemigroupL2 Q B t (SchwartzMap.toLpCLM ℂ ℂ 2 volume φ) -
            SchwartzMap.toLpCLM ℂ ℂ 2 volume φ‖) =
          fun t : ℝ ↦
            (∫ x : ESp m, ‖schrodingerSemigroupSchwartz Q B t φ x - φ x‖ ^ 2) ^ (2 : ℝ)⁻¹ := by
      ext t
      rw [schrodingerSemigroupL2_toLp_schwartz, ← map_sub, SchwartzMap.toLpCLM_apply,
        SchwartzMap.norm_toLp' (by simp) (by simp)]
      simp [ENNReal.toReal_ofNat]
    rw [heq]
    exact ((tendsto_integral_norm_sq_schrodingerSemigroupSchwartz_sub_nhdsGT_zero Q B φ).rpow_const
      (Or.inr (by positivity))).trans_eq (by simp)
  have hnhds : 𝓝[≥] (0 : ℝ) = 𝓝[>] (0 : ℝ) ⊔ pure (0 : ℝ) := by
    rw [← Set.insert_Ioi, nhdsWithin_insert, sup_comm]
  rw [hnhds, tendsto_sup]
  exact ⟨hgt, (tendsto_pure_nhds _ 0).trans_eq (by simp)⟩

private theorem opNorm_schrodingerSemigroupL2_le_on_Icc {m : ℕ}
    (Q B : Matrix (Fin m) (Fin m) ℝ) {a b : ℝ} :
    ∃ M : ℝ, 0 < M ∧ ∀ s ∈ Set.Icc a b, ‖schrodingerSemigroupL2 Q B s‖ ≤ M := by
  refine ⟨max 1 (Real.exp (max (-B.trace / 2 * a) (-B.trace / 2 * b))), by positivity,
    fun s hs ↦ ?_⟩
  refine (opNorm_schrodingerSemigroupL2_le Q B s).trans
    ((Real.exp_le_exp.mpr ?_).trans (le_max_right _ _))
  by_cases hb : 0 ≤ -B.trace / 2
  · exact (mul_le_mul_of_nonneg_left hs.2 hb).trans (le_max_right _ _)
  · push Not at hb
    exact (mul_le_mul_of_nonpos_left hs.1 hb.le).trans (le_max_left _ _)

/-- Strong continuity `\eqref{sc3}` at `t = 0⁺` on all of `L²(ℝ^m, ℂ)`. -/
theorem tendsto_schrodingerSemigroupL2_nhdsGE_zero {m : ℕ}
    (Q B : Matrix (Fin m) (Fin m) ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    Tendsto (fun t : ℝ ↦ schrodingerSemigroupL2 Q B t f) (𝓝[≥] 0) (𝓝 f) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM_pos, hM_b⟩ := opNorm_schrodingerSemigroupL2_le_on_Icc Q B (a := 0) (b := 1)
  obtain ⟨φ, hφ⟩ := (denseRange_toL2Schwartz m).exists_dist_lt f
    (show 0 < ε / (2 * (M + 1)) by positivity)
  rw [dist_eq_norm, norm_sub_rev] at hφ
  have hφ_lim := Metric.tendsto_nhds.mp
    (tendsto_schrodingerSemigroupL2_toLp_schwartz_nhdsGE_zero Q B φ) (ε / 2) (half_pos hε)
  filter_upwards [hφ_lim, Icc_mem_nhdsGE zero_lt_one] with t ht_lim ht_Icc
  rw [dist_eq_norm] at ht_lim ⊢
  have hsplit : schrodingerSemigroupL2 Q B t f - f =
      schrodingerSemigroupL2 Q B t (f - toL2Schwartz m φ) +
        (schrodingerSemigroupL2 Q B t (toL2Schwartz m φ) - toL2Schwartz m φ) +
        (toL2Schwartz m φ - f) := by rw [map_sub]; abel
  have h1 : ‖schrodingerSemigroupL2 Q B t (f - toL2Schwartz m φ)‖ ≤ M * ‖toL2Schwartz m φ - f‖ := by
    rw [norm_sub_rev (toL2Schwartz m φ) f]
    exact ((schrodingerSemigroupL2 Q B t).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hM_b t ht_Icc) (norm_nonneg _))
  have h2 : (M + 1) * ‖toL2Schwartz m φ - f‖ < ε / 2 := by
    have hlt := mul_lt_mul_of_pos_left hφ (by positivity : 0 < M + 1)
    have heq : (M + 1) * (ε / (2 * (M + 1))) = ε / 2 := by field_simp
    linarith
  calc ‖schrodingerSemigroupL2 Q B t f - f‖
      ≤ ‖schrodingerSemigroupL2 Q B t (f - toL2Schwartz m φ) +
          (schrodingerSemigroupL2 Q B t (toL2Schwartz m φ) - toL2Schwartz m φ)‖ +
          ‖toL2Schwartz m φ - f‖ := by rw [hsplit]; exact norm_add_le _ _
    _ ≤ M * ‖toL2Schwartz m φ - f‖ +
          ‖schrodingerSemigroupL2 Q B t (toL2Schwartz m φ) - toL2Schwartz m φ‖ +
          ‖toL2Schwartz m φ - f‖ := by gcongr; exact (norm_add_le _ _).trans (by gcongr)
    _ = (M + 1) * ‖toL2Schwartz m φ - f‖ +
          ‖schrodingerSemigroupL2 Q B t (toL2Schwartz m φ) - toL2Schwartz m φ‖ := by ring
    _ < ε / 2 + ε / 2 := add_lt_add h2 ht_lim
    _ = ε := add_halves ε

/-- Strong continuity of `t ↦ schrodingerSemigroupL2 Q B t f` on `ℝ` for every `f ∈ L²(ℝ^m, ℂ)`. -/
theorem continuous_schrodingerSemigroupL2 {m : ℕ}
    (Q B : Matrix (Fin m) (Fin m) ℝ) (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    Continuous (fun t : ℝ ↦ schrodingerSemigroupL2 Q B t f) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have hright : Tendsto (fun s : ℝ ↦ schrodingerSemigroupL2 Q B (t₀ + s) f) (𝓝[≥] 0)
      (𝓝 (schrodingerSemigroupL2 Q B t₀ f)) := by
    have heq : (fun s : ℝ ↦ schrodingerSemigroupL2 Q B (t₀ + s) f) =
        fun s : ℝ ↦ schrodingerSemigroupL2 Q B t₀ (schrodingerSemigroupL2 Q B s f) := by
      ext s; rw [schrodingerSemigroupL2_add, ContinuousLinearMap.comp_apply]
    rw [heq]
    exact ((schrodingerSemigroupL2 Q B t₀).continuous.tendsto f).comp
      (tendsto_schrodingerSemigroupL2_nhdsGE_zero Q B f)
  have hleft : Tendsto (fun s : ℝ ↦ schrodingerSemigroupL2 Q B (t₀ - s) f) (𝓝[≥] 0)
      (𝓝 (schrodingerSemigroupL2 Q B t₀ f)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨C, hC_pos, hC_b⟩ := opNorm_schrodingerSemigroupL2_le_on_Icc Q B (a := t₀ - 1) (b := t₀)
    have h0 := Metric.tendsto_nhds.mp (tendsto_schrodingerSemigroupL2_nhdsGE_zero Q B f)
      (ε / C) (div_pos hε hC_pos)
    filter_upwards [h0, Icc_mem_nhdsGE zero_lt_one] with s hs hs_Icc
    rw [dist_eq_norm] at hs ⊢
    have hdecomp : schrodingerSemigroupL2 Q B (t₀ - s) f - schrodingerSemigroupL2 Q B t₀ f =
        -schrodingerSemigroupL2 Q B (t₀ - s) (schrodingerSemigroupL2 Q B s f - f) := by
      rw [map_sub, ← ContinuousLinearMap.comp_apply, ← schrodingerSemigroupL2_add]
      ring_nf; abel
    rw [hdecomp, norm_neg]
    calc ‖schrodingerSemigroupL2 Q B (t₀ - s) (schrodingerSemigroupL2 Q B s f - f)‖
        ≤ ‖schrodingerSemigroupL2 Q B (t₀ - s)‖ * ‖schrodingerSemigroupL2 Q B s f - f‖ :=
          (schrodingerSemigroupL2 Q B (t₀ - s)).le_opNorm _
      _ ≤ C * ‖schrodingerSemigroupL2 Q B s f - f‖ :=
          mul_le_mul_of_nonneg_right
            (hC_b (t₀ - s) ⟨by linarith [hs_Icc.2], by linarith [hs_Icc.1]⟩) (norm_nonneg _)
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hs hC_pos
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hr'⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hright ε hε))
  obtain ⟨δ₂, hδ₂, hl'⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hleft ε hε))
  filter_upwards [Metric.ball_mem_nhds t₀ (lt_min hδ₁ hδ₂)] with t ht
  rw [Metric.mem_ball, Real.dist_eq] at ht
  by_cases hle : t₀ ≤ t
  · simpa [add_sub_cancel] using hr'
      (by rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith [lt_min_iff.mp (abs_lt.mp ht).2]) (sub_nonneg.mpr hle)
  · push Not at hle
    simpa [sub_sub_cancel] using hl'
      (by rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr hle.le)]
          linarith [(lt_min_iff.mp (neg_lt.mp (abs_lt.mp ht).1)).2]) (sub_nonneg.mpr hle.le)

/-- Canonical `TauCeti.Semigroups.StronglyContinuousSemigroup` realization of `{𝒯(t)}_{t ≥ 0}` on
`L²(ℝ^m, ℂ)` (Theorem 3.1, `\label{T:sgL2}`). -/
noncomputable def schrodingerC0SemigroupL2 {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) :
    TauCeti.Semigroups.StronglyContinuousSemigroup
      (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) where
  toFun t := (schrodingerSemigroupL2 Q B (t : ℝ)).restrictScalars ℝ
  map_zero' := ContinuousLinearMap.ext fun f ↦ by
    change schrodingerSemigroupL2 Q B ((0 : ℝ≥0) : ℝ) f = f
    rw [NNReal.coe_zero, schrodingerSemigroupL2_zero]
    rfl
  map_add' s t := ContinuousLinearMap.ext fun f ↦ by
    change schrodingerSemigroupL2 Q B ((s + t : ℝ≥0) : ℝ) f =
      schrodingerSemigroupL2 Q B (s : ℝ) (schrodingerSemigroupL2 Q B (t : ℝ) f)
    rw [NNReal.coe_add, schrodingerSemigroupL2_add, ContinuousLinearMap.comp_apply]
  continuousAt_zero' f := by
    have hcoe : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) (𝓝 (0 : ℝ≥0)) (𝓝[≥] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨NNReal.continuous_coe.tendsto 0, .of_forall fun t ↦ NNReal.coe_nonneg t⟩
    rw [ContinuousAt]
    change Tendsto (fun t : ℝ≥0 ↦ schrodingerSemigroupL2 Q B (t : ℝ) f) (𝓝 (0 : ℝ≥0))
      (𝓝 (schrodingerSemigroupL2 Q B ((0 : ℝ≥0) : ℝ) f))
    rw [NNReal.coe_zero, schrodingerSemigroupL2_zero, one_apply_eq_self]
    exact (tendsto_schrodingerSemigroupL2_nhdsGE_zero Q B f).comp hcoe

/-- Pointwise evaluation of `schrodingerC0SemigroupL2` on `t : ℝ≥0`. -/
@[simp]
theorem schrodingerC0SemigroupL2_apply {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ≥0)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    schrodingerC0SemigroupL2 Q B t f = schrodingerSemigroupL2 Q B (t : ℝ) f := by
  simp only [schrodingerC0SemigroupL2]
  rfl

/-- On `t ≥ 0`, `(schrodingerC0SemigroupL2 Q B).realOperator t` agrees with
`schrodingerSemigroupL2 Q B t`. -/
@[simp]
theorem schrodingerC0SemigroupL2_realOperator_apply {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    {t : ℝ} (ht : 0 ≤ t) (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    (schrodingerC0SemigroupL2 Q B).realOperator t f = schrodingerSemigroupL2 Q B t f := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
    schrodingerC0SemigroupL2_apply, Real.coe_toNNReal t ht]

/-- Exponential growth bound `HasGrowthBound (-B.trace / 2) 1` (`‖𝒯(t)‖ ≤ e^{-(tr B / 2) t}`)
for `schrodingerC0SemigroupL2 Q B`. -/
theorem hasGrowthBound_schrodingerC0SemigroupL2 {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) :
    (schrodingerC0SemigroupL2 Q B).HasGrowthBound (-B.trace / 2) 1 := by
  refine TauCeti.Semigroups.StronglyContinuousSemigroup.hasGrowthBound_of_bound le_rfl
    fun t ht ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  rw [one_mul, schrodingerC0SemigroupL2_realOperator_apply Q B ht f, norm_schrodingerSemigroupL2]

end L2ExtensionAndSemigroup

end Papers.arxiv_2406_04441
