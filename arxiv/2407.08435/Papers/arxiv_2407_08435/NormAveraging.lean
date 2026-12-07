module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P.K. Ratnakumar, Joachim Toft, Jasson
   Vindas, "Non-isometric translation and modulation invariant Hilbert spaces",
   arXiv:2407.08435, https://arxiv.org/abs/2407.08435v3, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129530. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08435.PhaseSpaceContinuity

import Mathlib.Data.Finsupp.Encodable
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Cube-Averaged Equivalent Hilbert Norm (`arXiv:2407.08435`, Lemma 1.3)

This module formalizes Lemma 1.3 from P. K. Ratnakumar,
J. Toft, and J. Vindas, *Non-isometric translation and modulation invariant Hilbert spaces*
(`arXiv:2407.08435v3`, Section 1), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

Given a separable complex Hilbert space `H` continuously and injectively embedded via
`ι : H →L[ℂ] 𝓢'(ℝᵈ, ℂ)` together with uniformly bounded linear operators `T x ξ : H →ₗ[ℂ] H`
compatible with the tempered time-frequency shifts `tfShiftTempered x ξ`, we construct an
equivalent complex Hilbert space `AveragedHilbert` whose norm is strictly invariant under all
translations and modulations.

## Main declarations

* `cubeAvgInner`, `cubeAvgNorm`, `cubeAvgNorm_equivalences`: cube-averaged sesquilinear forms and
  Hilbert norms `‖f‖_{[R]}` on `Q_R = [-R, R]^{2d}` (`\eqref{Eq:NormEquiv1}`).
* `avgNorm`, `avgInner`, `avgNorm_equivalences`: Cantor diagonal limit norm and inner product
  recovered via polarization (`\eqref{Eq:NormEquiv3}`).
* `avgNorm_tfShift`: exact translation-modulation invariance (`\eqref{Eq:TranslModNormInv}`)
  via the cube boundary estimate `|E_R(f)| ≤ C₀² |x_j| ‖f‖² / R → 0`.
* `AveragedHilbert`, `equivAveragedHilbert`, `convEquivHilbNorm`: the equivalent complete
  complex Hilbert space and Lemma 1.3.

## Source correspondence

* Lemma 1.3, Equations `\eqref{Eq:NormEquiv1}`,
  `\eqref{Eq:NormEquiv3}`, `\eqref{Eq:TranslModNormInv}`, `\eqref{Eq:NormReform}`:
  `cubeAvgInner`, `cubeAvgNorm`, `avgNorm`, `avgInner`, `AveragedHilbert`, `convEquivHilbNorm`.

## Formalization Notes

* In `arXiv:2407.08435v3`, Section 1 (proof of Lemma 1.3, display after `\eqref{Eq:NormReform}`),
  squaring the operator bound `‖e^{i⟨·,η⟩} f(·-y)‖_H ≤ C₀ ‖f‖_H` inside the boundary integral
  over `Δ_R` prints `C₀` instead of `C₀²` in `|E_R(f)| ≤ C₀ |x_j| ‖f‖_H² / R`. Here we prove
  the sharp bound `|E_R(f)| ≤ C₀² |x_j| ‖f‖_H² / R`, which still tends to `0` as `R → ∞`.
-/

@[expose] public noncomputable section

open Complex Filter MeasureTheory SchwartzMap Set TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2407_08435

section CubeAveraging

variable {d : ℕ}

/-- The phase-space cube `Q_R = [-R, R]^d × [-R, R]^d` in `(Fin d → ℝ) × (Fin d → ℝ)`. -/
def cubeSet (d : ℕ) (R : ℝ) : Set ((Fin d → ℝ) × (Fin d → ℝ)) :=
  Set.Icc (fun _ : Fin d ↦ -R) (fun _ ↦ R) ×ˢ Set.Icc (fun _ : Fin d ↦ -R) (fun _ ↦ R)

/-- Lebesgue volume `(2R)^{2d}` of `Q_R = [-R, R]^{2d}`. -/
def cubeVolume (d : ℕ) (R : ℝ) : ℝ :=
  (2 * R) ^ (2 * d)

theorem measurableSet_cubeSet (d : ℕ) (R : ℝ) : MeasurableSet (cubeSet d R) :=
  measurableSet_Icc.prod measurableSet_Icc

theorem volume_cubeSet_toReal {R : ℝ} (hR : 0 ≤ R) :
    (volume (cubeSet d R)).toReal = cubeVolume d R := by
  have h1 : (volume (Set.Icc (fun _ : Fin d ↦ -R) (fun _ ↦ R))).toReal = (2 * R) ^ d := by
    rw [Real.volume_Icc_pi_toReal (fun _ ↦ by linarith)]; simp [sub_neg_eq_add, two_mul]
  rw [cubeSet, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul, h1, cubeVolume,
    ← pow_add, ← two_mul]

theorem cubeVolume_pos {R : ℝ} (hR : 0 < R) : 0 < cubeVolume d R := by
  unfold cubeVolume; positivity

/-- Cube-averaged sesquilinear form `(f, g)_{[R]}` on `Q_R`. -/
def cubeAvgInner (d : ℕ) (R : ℝ) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → H →ₗ[ℂ] H) (f g : H) : ℂ :=
  ((cubeVolume d R)⁻¹ : ℂ) *
    ∫ p in cubeSet d R, ⟪T (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2) f,
      T (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2) g⟫_ℂ

/-- Cube-averaged Hilbert norm `‖f‖_{[R]}` on `Q_R`. -/
def cubeAvgNorm (d : ℕ) (R : ℝ) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → H →ₗ[ℂ] H) (f : H) : ℝ :=
  Real.sqrt ((cubeVolume d R)⁻¹ *
    ∫ p in cubeSet d R, ‖T (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2) f‖ ^ 2)

section CubeBasicProperties

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → H →ₗ[ℂ] H)

theorem cubeAvgNorm_nonneg (R : ℝ) (f : H) : 0 ≤ cubeAvgNorm d R T f :=
  Real.sqrt_nonneg _

theorem cubeAvgNorm_sq {R : ℝ} (hR : 0 < R) (f : H) :
    cubeAvgNorm d R T f ^ 2 = (cubeVolume d R)⁻¹ *
      ∫ p in cubeSet d R, ‖T (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2) f‖ ^ 2 :=
  Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr (cubeVolume_pos hR).le)
    (setIntegral_nonneg (measurableSet_cubeSet d R) fun _ _ ↦ sq_nonneg _))

theorem cubeAvgInner_self {R : ℝ} (hR : 0 < R) (f : H) :
    cubeAvgInner d R T f f = ((cubeAvgNorm d R T f) ^ 2 : ℂ) := by
  rw [← Complex.ofReal_pow, cubeAvgNorm_sq T hR, cubeAvgInner]
  simp only [Complex.ofReal_mul, Complex.ofReal_inv]
  congr 1
  have h1 : (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
      ⟪T (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2) f,
        T (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2) f⟫_ℂ) =
      fun p ↦ ((‖T (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2) f‖ ^ 2 : ℝ) : ℂ) := by
    ext p; simp [inner_self_eq_norm_sq_to_K]
  rw [h1]; exact integral_ofReal

variable {T}

theorem cubeAvgInner_conj_symm (R : ℝ) (f g : H) :
    starRingEnd ℂ (cubeAvgInner d R T g f) = cubeAvgInner d R T f g := by
  simp only [cubeAvgInner, map_mul, map_inv₀, Complex.conj_ofReal]
  congr 1; rw [← integral_conj]
  exact setIntegral_congr_fun (measurableSet_cubeSet d R) fun p _ ↦ inner_conj_symm _ _

theorem cubeAvgInner_smul_left (R : ℝ) (c : ℂ) (f g : H) :
    cubeAvgInner d R T (c • f) g = starRingEnd ℂ c * cubeAvgInner d R T f g := by
  simp only [cubeAvgInner, LinearMap.map_smul, inner_smul_left, integral_const_mul]; ring

end CubeBasicProperties

section CubeProperties

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
  {ι : H →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)} (hinj : Function.Injective ι)
  {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
  {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → H →ₗ[ℂ] H}
  (hcompat : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ι (T x ξ f) = tfShiftTempered x ξ (ι f))
  (hbound : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ‖T x ξ f‖ ≤ C₀ * ‖f‖)

include hinj hC₀ hcompat hbound in
private lemma integrableOn_cube_inner (R : ℝ) (f g : H) :
    IntegrableOn (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
      ⟪T (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2) f,
        T (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2) g⟫_ℂ) (cubeSet d R) volume := by
  have hf := aestronglyMeasurable_tfShiftHilbert hinj hC₀ hcompat hbound f
  have hg := aestronglyMeasurable_tfShiftHilbert hinj hC₀ hcompat hbound g
  refine IntegrableOn.of_bound ((isCompact_Icc.prod isCompact_Icc).measure_lt_top)
    (hf.inner hg).restrict ((C₀ * ‖f‖) * (C₀ * ‖g‖)) (Eventually.of_forall fun p ↦ ?_)
  calc ‖⟪T (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2) f,
        T (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2) g⟫_ℂ‖
      ≤ ‖T (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2) f‖ *
          ‖T (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2) g‖ := norm_inner_le_norm _ _
    _ ≤ (C₀ * ‖f‖) * (C₀ * ‖g‖) := by gcongr; exacts [hbound _ _ f, hbound _ _ g]

include hinj hC₀ hcompat hbound in
private lemma integrableOn_cube_norm_sq (R : ℝ) (f : H) :
    IntegrableOn (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
      ‖T (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2) f‖ ^ 2) (cubeSet d R) volume := by
  have hf := aestronglyMeasurable_tfShiftHilbert hinj hC₀ hcompat hbound f
  refine IntegrableOn.of_bound ((isCompact_Icc.prod isCompact_Icc).measure_lt_top)
    (hf.norm.pow 2).restrict ((C₀ * ‖f‖) ^ 2) (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; gcongr; exact hbound _ _ f

include hinj hC₀ hcompat hbound in
theorem cubeAvgInner_add_left (R : ℝ) (f₁ f₂ g : H) :
    cubeAvgInner d R T (f₁ + f₂) g = cubeAvgInner d R T f₁ g + cubeAvgInner d R T f₂ g := by
  simp only [cubeAvgInner, LinearMap.map_add, inner_add_left]
  rw [integral_add (integrableOn_cube_inner hinj hC₀ hcompat hbound R f₁ g)
    (integrableOn_cube_inner hinj hC₀ hcompat hbound R f₂ g), mul_add]

include hinj hC₀ hcompat hbound in
/-- Uniform norm equivalence `\eqref{Eq:NormEquiv1}`:
`C₀⁻¹ * ‖f‖ ≤ cubeAvgNorm d R T f ≤ C₀ * ‖f‖` for `R > 0`. -/
theorem cubeAvgNorm_equivalences {R : ℝ} (hR : 0 < R) (f : H) :
    C₀⁻¹ * ‖f‖ ≤ cubeAvgNorm d R T f ∧ cubeAvgNorm d R T f ≤ C₀ * ‖f‖ := by
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀
  have hvol_pos : 0 < cubeVolume d R := cubeVolume_pos hR
  have hint := integrableOn_cube_norm_sq hinj hC₀ hcompat hbound R f
  have hfin : volume (cubeSet d R) ≠ ⊤ := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  have hsq : (C₀⁻¹ * ‖f‖) ^ 2 ≤ cubeAvgNorm d R T f ^ 2 ∧
      cubeAvgNorm d R T f ^ 2 ≤ (C₀ * ‖f‖) ^ 2 := by
    rw [cubeAvgNorm_sq T hR]
    refine ⟨?_, ?_⟩
    · have hmono : ∫ _ in cubeSet d R, (C₀⁻¹ * ‖f‖) ^ 2 ≤
          ∫ p in cubeSet d R, ‖T (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2) f‖ ^ 2 :=
        setIntegral_mono_on (integrableOn_const (hs := hfin)) hint (measurableSet_cubeSet d R)
          fun p _ ↦ by gcongr; exact norm_tfShiftHilbert_lower hinj hC₀ hcompat hbound _ _ f
      rw [setIntegral_const, Measure.real, volume_cubeSet_toReal hR.le, smul_eq_mul] at hmono
      calc (C₀⁻¹ * ‖f‖) ^ 2 = (cubeVolume d R)⁻¹ * (cubeVolume d R * (C₀⁻¹ * ‖f‖) ^ 2) := by
            field_simp [hvol_pos.ne']
        _ ≤ _ := by gcongr
    · have hmono : ∫ p in cubeSet d R, ‖T (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2) f‖ ^ 2 ≤
          ∫ _ in cubeSet d R, (C₀ * ‖f‖) ^ 2 :=
        setIntegral_mono_on hint (integrableOn_const (hs := hfin)) (measurableSet_cubeSet d R)
          fun p _ ↦ by gcongr; exact hbound _ _ f
      rw [setIntegral_const, Measure.real, volume_cubeSet_toReal hR.le, smul_eq_mul] at hmono
      calc (cubeVolume d R)⁻¹ *
            ∫ p in cubeSet d R, ‖T (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2) f‖ ^ 2
          ≤ (cubeVolume d R)⁻¹ * (cubeVolume d R * (C₀ * ‖f‖) ^ 2) := by gcongr
        _ = (C₀ * ‖f‖) ^ 2 := by field_simp [hvol_pos.ne']
  refine ⟨?_, ?_⟩
  · have h := Real.sqrt_le_sqrt hsq.1
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (cubeAvgNorm_nonneg T R f)] at h
  · have h := Real.sqrt_le_sqrt hsq.2
    rwa [Real.sqrt_sq (cubeAvgNorm_nonneg T R f), Real.sqrt_sq (by positivity)] at h

include hinj hC₀ hcompat hbound in
private lemma cubeAvgNorm_sq_add_real_smul {R : ℝ} (hR : 0 < R) (f g : H) (t : ℝ) :
    cubeAvgNorm d R T (f + (t : ℂ) • g) ^ 2 =
      cubeAvgNorm d R T f ^ 2 + 2 * t * (cubeAvgInner d R T f g).re +
        t ^ 2 * cubeAvgNorm d R T g ^ 2 := by
  have hadd_r : ∀ x y z : H,
      cubeAvgInner d R T x (y + z) = cubeAvgInner d R T x y + cubeAvgInner d R T x z :=
    fun x y z ↦ by
      rw [← cubeAvgInner_conj_symm, cubeAvgInner_add_left hinj hC₀ hcompat hbound, map_add,
        cubeAvgInner_conj_symm, cubeAvgInner_conj_symm]
  have hsmul_r : ∀ (c : ℂ) (x y : H),
      cubeAvgInner d R T x (c • y) = c * cubeAvgInner d R T x y :=
    fun c x y ↦ by
      rw [← cubeAvgInner_conj_symm, cubeAvgInner_smul_left, map_mul, starRingEnd_self_apply,
        cubeAvgInner_conj_symm]
  have hc : ((cubeAvgNorm d R T (f + (t : ℂ) • g) ^ 2 : ℝ) : ℂ) =
      (((cubeAvgNorm d R T f ^ 2 + 2 * t * (cubeAvgInner d R T f g).re +
        t ^ 2 * cubeAvgNorm d R T g ^ 2 : ℝ) : ℂ)) := by
    simp only [Complex.ofReal_pow, ← cubeAvgInner_self T hR]
    rw [cubeAvgInner_add_left hinj hC₀ hcompat hbound, hadd_r, hadd_r,
      cubeAvgInner_smul_left, hsmul_r, hsmul_r, cubeAvgInner_smul_left,
      ← cubeAvgInner_conj_symm R g f, Complex.conj_ofReal]
    have hre : cubeAvgInner d R T f g + starRingEnd ℂ (cubeAvgInner d R T f g) =
        ((2 * (cubeAvgInner d R T f g).re : ℝ) : ℂ) := by rw [Complex.add_conj]
    calc cubeAvgInner d R T f f + (t : ℂ) * cubeAvgInner d R T f g +
          ((t : ℂ) * starRingEnd ℂ (cubeAvgInner d R T f g) +
            (t : ℂ) * ((t : ℂ) * cubeAvgInner d R T g g))
        = cubeAvgInner d R T f f +
            (t : ℂ) * (cubeAvgInner d R T f g + starRingEnd ℂ (cubeAvgInner d R T f g)) +
            (t : ℂ) ^ 2 * cubeAvgInner d R T g g := by ring
      _ = cubeAvgInner d R T f f +
            (t : ℂ) * ((2 * (cubeAvgInner d R T f g).re : ℝ) : ℂ) +
            (t : ℂ) ^ 2 * cubeAvgInner d R T g g := by rw [hre]
      _ = _ := by rw [cubeAvgInner_self T hR f, cubeAvgInner_self T hR g]; push_cast; ring
  exact Complex.ofReal_injective hc

include hinj hC₀ hcompat hbound in
theorem cubeAvgNorm_add_le {R : ℝ} (hR : 0 < R) (f g : H) :
    cubeAvgNorm d R T (f + g) ≤ cubeAvgNorm d R T f + cubeAvgNorm d R T g := by
  have hcs : (cubeAvgInner d R T f g).re ≤ cubeAvgNorm d R T f * cubeAvgNorm d R T g := by
    by_cases hg0 : cubeAvgNorm d R T g = 0
    · have hg_vec : g = 0 := by
        have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀
        have hlow := (cubeAvgNorm_equivalences hinj hC₀ hcompat hbound hR g).1
        rw [hg0] at hlow
        exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hlow (inv_pos.mpr hC₀_pos))
      subst hg_vec; have h0 : cubeAvgInner d R T f 0 = 0 := by simp [cubeAvgInner]
      simp [h0, hg0]
    · have hg_pos : 0 < cubeAvgNorm d R T g :=
        lt_of_le_of_ne (cubeAvgNorm_nonneg T R g) (Ne.symm hg0)
      let t : ℝ := -(cubeAvgInner d R T f g).re / (cubeAvgNorm d R T g ^ 2)
      have hnonneg : 0 ≤ cubeAvgNorm d R T (f + (t : ℂ) • g) ^ 2 := sq_nonneg _
      rw [cubeAvgNorm_sq_add_real_smul hinj hC₀ hcompat hbound hR f g t] at hnonneg
      have hquad : 0 ≤ cubeAvgNorm d R T f ^ 2 -
          (cubeAvgInner d R T f g).re ^ 2 / cubeAvgNorm d R T g ^ 2 := by
        have ht_eq : 2 * t * (cubeAvgInner d R T f g).re + t ^ 2 * cubeAvgNorm d R T g ^ 2 =
            -((cubeAvgInner d R T f g).re ^ 2 / cubeAvgNorm d R T g ^ 2) := by
          simp only [t]; field_simp [hg_pos.ne']; ring
        linarith
      have hsq_le : (cubeAvgInner d R T f g).re ^ 2 ≤
          (cubeAvgNorm d R T f * cubeAvgNorm d R T g) ^ 2 := by
        rw [sub_nonneg, div_le_iff₀ (sq_pos_of_pos hg_pos)] at hquad
        linarith [show cubeAvgNorm d R T f ^ 2 * cubeAvgNorm d R T g ^ 2 =
          (cubeAvgNorm d R T f * cubeAvgNorm d R T g) ^ 2 by ring]
      nlinarith [cubeAvgNorm_nonneg T R f, hg_pos,
        mul_nonneg (cubeAvgNorm_nonneg T R f) hg_pos.le]
  have hsq : cubeAvgNorm d R T (f + g) ^ 2 ≤ (cubeAvgNorm d R T f + cubeAvgNorm d R T g) ^ 2 := by
    have h1 := cubeAvgNorm_sq_add_real_smul hinj hC₀ hcompat hbound hR f g 1
    simp only [Complex.ofReal_one, one_smul, mul_one, one_pow] at h1; nlinarith
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (cubeAvgNorm_nonneg T R _),
    Real.sqrt_sq (add_nonneg (cubeAvgNorm_nonneg T R f) (cubeAvgNorm_nonneg T R g))] at h

include hinj hC₀ hcompat hbound in
theorem abs_cubeAvgNorm_sub_le {R : ℝ} (hR : 0 < R) (f g : H) :
    |cubeAvgNorm d R T f - cubeAvgNorm d R T g| ≤ C₀ * ‖f - g‖ := by
  have hneg : ∀ u : H, cubeAvgNorm d R T (-u) = cubeAvgNorm d R T u := fun u ↦ by simp [cubeAvgNorm]
  have h1 : cubeAvgNorm d R T f ≤ cubeAvgNorm d R T g + cubeAvgNorm d R T (f - g) := by
    simpa [sub_add_cancel] using cubeAvgNorm_add_le hinj hC₀ hcompat hbound hR g (f - g)
  have h2 : cubeAvgNorm d R T g ≤ cubeAvgNorm d R T f + cubeAvgNorm d R T (f - g) := by
    have h := cubeAvgNorm_add_le hinj hC₀ hcompat hbound hR f (g - f)
    have hgf : cubeAvgNorm d R T (g - f) = cubeAvgNorm d R T (f - g) := by
      simpa [neg_sub] using hneg (f - g)
    rw [add_sub_cancel, hgf] at h; exact h
  rw [abs_le]
  refine ⟨?_, ?_⟩ <;> linarith [(cubeAvgNorm_equivalences hinj hC₀ hcompat hbound hR (f - g)).2]

private lemma polarization_identity {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : V → V → ℂ) (N : V → ℝ)
    (hself : ∀ x, B x x = (N x ^ 2 : ℂ))
    (hadd_l : ∀ x y z, B (x + y) z = B x z + B y z)
    (hsmul_l : ∀ c x y, B (c • x) y = starRingEnd ℂ c * B x y)
    (hconj : ∀ x y, starRingEnd ℂ (B y x) = B x y)
    (f g : V) :
    B f g = (1 / 4 : ℂ) *
      ((N (f + g) ^ 2 : ℂ) - (N (f - g) ^ 2 : ℂ) -
        Complex.I * (N (f + Complex.I • g) ^ 2 : ℂ) +
        Complex.I * (N (f - Complex.I • g) ^ 2 : ℂ)) := by
  have hadd_r : ∀ x y z, B x (y + z) = B x y + B x z := fun x y z ↦ by
    rw [← hconj, hadd_l, map_add, hconj, hconj]
  have hsmul_r : ∀ c x y, B x (c • y) = c * B x y := fun c x y ↦ by
    rw [← hconj, hsmul_l, map_mul, starRingEnd_self_apply, hconj]
  have hneg_l : ∀ x y, B (-x) y = -B x y := fun x y ↦ by rw [← neg_one_smul ℂ x, hsmul_l]; simp
  have hneg_r : ∀ x y, B x (-y) = -B x y := fun x y ↦ by rw [← neg_one_smul ℂ y, hsmul_r]; simp
  have hsub_l : ∀ x y z, B (x - y) z = B x z - B y z := fun x y z ↦ by
    rw [sub_eq_add_neg, hadd_l, hneg_l, sub_eq_add_neg]
  have hsub_r : ∀ x y z, B x (y - z) = B x y - B x z := fun x y z ↦ by
    rw [sub_eq_add_neg, hadd_r, hneg_r, sub_eq_add_neg]
  rw [← hself (f + g), ← hself (f - g), ← hself (f + Complex.I • g), ← hself (f - Complex.I • g)]
  simp only [hadd_l, hadd_r, hsub_l, hsub_r, hsmul_l, hsmul_r, Complex.conj_I]
  ring_nf; simp only [Complex.I_sq]; ring

include hinj hC₀ hcompat hbound in
/-- Polarization identity for the cube-averaged inner product `cubeAvgInner`. -/
theorem cubeAvgInner_polarization {R : ℝ} (hR : 0 < R) (f g : H) :
    cubeAvgInner d R T f g = (1 / 4 : ℂ) *
      ((cubeAvgNorm d R T (f + g) ^ 2 : ℂ) - (cubeAvgNorm d R T (f - g) ^ 2 : ℂ) -
        Complex.I * (cubeAvgNorm d R T (f + Complex.I • g) ^ 2 : ℂ) +
        Complex.I * (cubeAvgNorm d R T (f - Complex.I • g) ^ 2 : ℂ)) :=
  polarization_identity (cubeAvgInner d R T) (cubeAvgNorm d R T)
    (cubeAvgInner_self T hR) (cubeAvgInner_add_left hinj hC₀ hcompat hbound R)
    (cubeAvgInner_smul_left R) (cubeAvgInner_conj_symm R) f g

end CubeProperties

end CubeAveraging

section DiagonalSubsequence

variable {d : ℕ}

private def gaussRat (a b : ℚ) : ℂ := (a : ℂ) + (b : ℂ) * Complex.I

private def gaussRatSpanSet {H : Type*} [AddCommGroup H] [Module ℂ H] (s₀ : ℕ → H) : Set H :=
  Set.range (fun c : Finsupp ℕ (ℚ × ℚ) ↦ c.sum fun m q ↦ gaussRat q.1 q.2 • s₀ m)

private lemma exists_diagonal_subseq {a : ℕ → ℕ → ℝ} {B : ℕ → ℝ}
    (hbdd : ∀ j m, a j m ∈ Set.Icc 0 (B j)) :
    ∃ nk : ℕ → ℕ, StrictMono nk ∧ ∀ j, ∃ L, Tendsto (fun k ↦ a j (nk k)) atTop (𝓝 L) := by
  have hstep : ∀ (j : ℕ) (φ : ℕ → ℕ), StrictMono φ →
      ∃ (ψ : ℕ → ℕ) (L : ℝ), StrictMono ψ ∧ Tendsto (fun n ↦ a j (φ (ψ n))) atTop (𝓝 L) := by
    intro j φ _
    obtain ⟨L, _, ψ, hψ_mono, hψ_lim⟩ := isCompact_Icc.tendsto_subseq (fun n ↦ hbdd j (φ n))
    exact ⟨ψ, L, hψ_mono, hψ_lim⟩
  choose ψ L hψ_mono hψ_lim using hstep
  let sChain : ℕ → {φ : ℕ → ℕ // StrictMono φ} :=
    Nat.rec ⟨ψ 0 id strictMono_id, hψ_mono 0 id strictMono_id⟩
      fun j prev ↦ ⟨prev.1 ∘ ψ (j + 1) prev.1 prev.2,
        prev.2.comp (hψ_mono (j + 1) prev.1 prev.2)⟩
  have hchain_lim : ∀ j, ∃ l, Tendsto (fun n ↦ a j ((sChain j).1 n)) atTop (𝓝 l) := fun j ↦ by
    cases j with
    | zero => exact ⟨L 0 id strictMono_id, hψ_lim 0 id strictMono_id⟩
    | succ j => exact ⟨L (j + 1) (sChain j).1 (sChain j).2,
        hψ_lim (j + 1) (sChain j).1 (sChain j).2⟩
  have hchain_factor : ∀ (j k : ℕ), j ≤ k →
      ∃ θ : ℕ → ℕ, StrictMono θ ∧ (sChain k).1 = (sChain j).1 ∘ θ := by
    intro j k hjk
    induction hjk with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step m _ ih =>
      rcases ih with ⟨θ, hθ_mono, hθ_eq⟩
      refine ⟨θ ∘ ψ (m + 1) (sChain m).1 (sChain m).2,
        hθ_mono.comp (hψ_mono (m + 1) (sChain m).1 (sChain m).2), ?_⟩
      ext n; simp [sChain, hθ_eq]
  let nk : ℕ → ℕ := fun k ↦ (sChain k).1 k
  have hnk_mono : StrictMono nk := by
    intro k₁ k₂ hk
    obtain ⟨θ, hθ_mono, hθ_eq⟩ := hchain_factor k₁ k₂ hk.le
    change (sChain k₁).1 k₁ < (sChain k₂).1 k₂
    rw [hθ_eq, Function.comp_apply]
    exact (sChain k₁).2 (lt_of_lt_of_le hk (hθ_mono.id_le k₂))
  refine ⟨nk, hnk_mono, fun j ↦ ?_⟩
  obtain ⟨l, hl⟩ := hchain_lim j
  refine ⟨l, ?_⟩
  have htail : ∀ᶠ k in atTop, a j (nk k) = a j ((sChain j).1 (if h : j ≤ k then
      (Classical.choose (hchain_factor j k h)) k else k)) := by
    filter_upwards [eventually_ge_atTop j] with k hk
    simp only [hk, ↓reduceDIte]
    have heq := (Classical.choose_spec (hchain_factor j k hk)).2
    dsimp only [nk]; exact congrArg (fun f ↦ a j (f k)) heq
  rw [tendsto_congr' htail]
  refine hl.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨max j b, fun k hk ↦ ?_⟩)
  have hj : j ≤ k := le_trans (le_max_left _ _) hk
  simp only [hj, ↓reduceDIte]
  exact le_trans (le_trans (le_max_right _ _) hk)
    ((Classical.choose_spec (hchain_factor j k hj)).1.id_le k)

/-- Existence of a strictly increasing subsequence `n_k → ∞` along which `cubeAvgNorm`
converges for every `f ∈ H`. -/
theorem exists_cubeAvgNorm_subseq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {ι : H →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)} (hinj : Function.Injective ι)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → H →ₗ[ℂ] H}
    (hcompat : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ι (T x ξ f) = tfShiftTempered x ξ (ι f))
    (hbound : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ‖T x ξ f‖ ≤ C₀ * ‖f‖) :
    ∃ nk : ℕ → ℕ, StrictMono nk ∧ ∀ f : H,
      ∃ L : ℝ, Tendsto (fun k ↦ cubeAvgNorm d (nk k + 1 : ℝ) T f) atTop (𝓝 L) := by
  have : Nonempty H := ⟨0⟩
  obtain ⟨s₀, hs₀⟩ := TopologicalSpace.exists_dense_seq H
  let Ω := gaussRatSpanSet s₀
  have hΩ_dense : Dense Ω := hs₀.mono <| by
    rintro _ ⟨m, rfl⟩; exact ⟨Finsupp.single m (1, 0), by simp [gaussRat]⟩
  have hΩ_ne : Nonempty Ω := ⟨⟨0, ⟨0, by simp⟩⟩⟩
  have : Countable Ω := (Set.countable_range _).to_subtype
  obtain ⟨enumΩ, henumΩ⟩ := exists_surjective_nat Ω
  obtain ⟨nk, hnk_mono, hnk_lim⟩ := exists_diagonal_subseq
    (a := fun j m ↦ cubeAvgNorm d (m + 1 : ℝ) T (enumΩ j).1)
    (B := fun j ↦ C₀ * ‖(enumΩ j).1‖) fun j m ↦
    ⟨cubeAvgNorm_nonneg T (m + 1 : ℝ) _,
      (cubeAvgNorm_equivalences hinj hC₀ hcompat hbound (by positivity) _).2⟩
  refine ⟨nk, hnk_mono, fun f ↦
    cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)⟩
  obtain ⟨w, hwΩ, hw_dist⟩ := Metric.mem_closure_iff.mp
    ((dense_iff_closure_eq.mp hΩ_dense).symm ▸ Set.mem_univ f) (ε / (3 * C₀)) (by positivity)
  obtain ⟨j, hj⟩ := henumΩ ⟨w, hwΩ⟩
  obtain ⟨L_j, hL_j⟩ := hnk_lim j
  have hL_w : Tendsto (fun k ↦ cubeAvgNorm d (nk k + 1 : ℝ) T w) atTop (𝓝 L_j) := by
    simpa [hj] using hL_j
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hL_w.cauchySeq (ε / 3) (by positivity)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀
  have hdiff : ∀ k : ℕ,
      dist (cubeAvgNorm d (nk k + 1 : ℝ) T f) (cubeAvgNorm d (nk k + 1 : ℝ) T w) < ε / 3 :=
    fun k ↦ by
      rw [Real.dist_eq]
      calc |cubeAvgNorm d (nk k + 1 : ℝ) T f - cubeAvgNorm d (nk k + 1 : ℝ) T w|
          ≤ C₀ * ‖f - w‖ := abs_cubeAvgNorm_sub_le hinj hC₀ hcompat hbound (by positivity) f w
        _ < C₀ * (ε / (3 * C₀)) := by gcongr; rwa [← dist_eq_norm]
        _ = ε / 3 := by field_simp [hC₀_pos.ne']
  have hdiff_n : dist (cubeAvgNorm d (nk n + 1 : ℝ) T w) (cubeAvgNorm d (nk n + 1 : ℝ) T f) <
      ε / 3 := by rw [dist_comm]; exact hdiff n
  calc dist (cubeAvgNorm d (nk m + 1 : ℝ) T f) (cubeAvgNorm d (nk n + 1 : ℝ) T f)
      ≤ dist (cubeAvgNorm d (nk m + 1 : ℝ) T f) (cubeAvgNorm d (nk m + 1 : ℝ) T w) +
          dist (cubeAvgNorm d (nk m + 1 : ℝ) T w) (cubeAvgNorm d (nk n + 1 : ℝ) T w) +
          dist (cubeAvgNorm d (nk n + 1 : ℝ) T w) (cubeAvgNorm d (nk n + 1 : ℝ) T f) :=
        dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add (hdiff m) (hN m hm n hn)) hdiff_n
    _ = ε := by ring

/-- Chosen Cantor diagonal subsequence `n_k → ∞` for Lemma 1.3. -/
def diagonalSubseq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (ι : H →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (hinj : Function.Injective ι)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → H →ₗ[ℂ] H)
    (hcompat : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ι (T x ξ f) = tfShiftTempered x ξ (ι f))
    (hbound : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ‖T x ξ f‖ ≤ C₀ * ‖f‖) : ℕ → ℕ :=
  Classical.choose (exists_cubeAvgNorm_subseq hinj hC₀ hcompat hbound)

/-- Limiting translation- and modulation-invariant Hilbert norm `⫴f⫴` of Lemma 1.3. -/
def avgNorm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (ι : H →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (hinj : Function.Injective ι)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → H →ₗ[ℂ] H)
    (hcompat : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ι (T x ξ f) = tfShiftTempered x ξ (ι f))
    (hbound : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ‖T x ξ f‖ ≤ C₀ * ‖f‖)
    (f : H) : ℝ :=
  limUnder atTop
    (fun k ↦ cubeAvgNorm d (diagonalSubseq ι hinj C₀ hC₀ T hcompat hbound k + 1 : ℝ) T f)

/-- Limiting complex inner product `(f, g)` recovered via the polarization identity. -/
def avgInner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (ι : H →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (hinj : Function.Injective ι)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → H →ₗ[ℂ] H)
    (hcompat : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ι (T x ξ f) = tfShiftTempered x ξ (ι f))
    (hbound : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ‖T x ξ f‖ ≤ C₀ * ‖f‖)
    (f g : H) : ℂ :=
  (1 / 4 : ℂ) *
    ((avgNorm ι hinj C₀ hC₀ T hcompat hbound (f + g) ^ 2 : ℂ) -
      (avgNorm ι hinj C₀ hC₀ T hcompat hbound (f - g) ^ 2 : ℂ) -
      Complex.I * (avgNorm ι hinj C₀ hC₀ T hcompat hbound (f + Complex.I • g) ^ 2 : ℂ) +
      Complex.I * (avgNorm ι hinj C₀ hC₀ T hcompat hbound (f - Complex.I • g) ^ 2 : ℂ))

section AvgProperties

variable {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
  (ι : H →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (hinj : Function.Injective ι)
  (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
  (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → H →ₗ[ℂ] H)
  (hcompat : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ι (T x ξ f) = tfShiftTempered x ξ (ι f))
  (hbound : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ‖T x ξ f‖ ≤ C₀ * ‖f‖)

local notation "n_k" => diagonalSubseq ι hinj C₀ hC₀ T hcompat hbound
local notation "N_avg" => avgNorm ι hinj C₀ hC₀ T hcompat hbound
local notation "I_avg" => avgInner ι hinj C₀ hC₀ T hcompat hbound

theorem tendsto_cubeAvgNorm_diagonal (f : H) :
    Tendsto (fun k ↦ cubeAvgNorm d (n_k k + 1 : ℝ) T f) atTop (𝓝 (N_avg f)) := by
  dsimp only [avgNorm, diagonalSubseq]
  have hspec := Classical.choose_spec
    ((Classical.choose_spec (exists_cubeAvgNorm_subseq hinj hC₀ hcompat hbound)).2 f)
  exact hspec.limUnder_eq.symm ▸ hspec

theorem tendsto_cubeAvgInner_diagonal (f g : H) :
    Tendsto (fun k ↦ cubeAvgInner d (n_k k + 1 : ℝ) T f g) atTop (𝓝 (I_avg f g)) := by
  have hpol : ∀ k : ℕ, cubeAvgInner d (n_k k + 1 : ℝ) T f g =
      (1 / 4 : ℂ) * ((cubeAvgNorm d (n_k k + 1 : ℝ) T (f + g) ^ 2 : ℂ) -
        (cubeAvgNorm d (n_k k + 1 : ℝ) T (f - g) ^ 2 : ℂ) -
        Complex.I * (cubeAvgNorm d (n_k k + 1 : ℝ) T (f + Complex.I • g) ^ 2 : ℂ) +
        Complex.I * (cubeAvgNorm d (n_k k + 1 : ℝ) T (f - Complex.I • g) ^ 2 : ℂ)) :=
    fun k ↦ cubeAvgInner_polarization hinj hC₀ hcompat hbound (by positivity) f g
  simp_rw [hpol]
  have hterm : ∀ u : H, Tendsto (fun k : ℕ ↦ ((cubeAvgNorm d (n_k k + 1 : ℝ) T u ^ 2 : ℝ) : ℂ))
      atTop (𝓝 ((N_avg u ^ 2 : ℝ) : ℂ)) := fun u ↦ by
    simpa [Complex.ofReal_pow] using ((Complex.continuous_ofReal.tendsto _).comp
      (tendsto_cubeAvgNorm_diagonal ι hinj C₀ hC₀ T hcompat hbound u)).pow 2
  simpa [avgInner, Complex.ofReal_pow] using tendsto_const_nhds.mul
    (((hterm (f + g)).sub (hterm (f - g))).sub (tendsto_const_nhds.mul (hterm (f + Complex.I • g)))
      |>.add (tendsto_const_nhds.mul (hterm (f - Complex.I • g))))

/-- Norm equivalence `\eqref{Eq:NormEquiv3}` on all of `H`:
`C₀⁻¹ * ‖f‖ ≤ avgNorm ... f ≤ C₀ * ‖f‖`. -/
theorem avgNorm_equivalences (f : H) : C₀⁻¹ * ‖f‖ ≤ N_avg f ∧ N_avg f ≤ C₀ * ‖f‖ := by
  have hlim := tendsto_cubeAvgNorm_diagonal ι hinj C₀ hC₀ T hcompat hbound f
  exact ⟨ge_of_tendsto' hlim fun _ ↦
      (cubeAvgNorm_equivalences hinj hC₀ hcompat hbound (by positivity) f).1,
    le_of_tendsto' hlim fun _ ↦
      (cubeAvgNorm_equivalences hinj hC₀ hcompat hbound (by positivity) f).2⟩

theorem avgNorm_nonneg (f : H) : 0 ≤ N_avg f :=
  ge_of_tendsto' (tendsto_cubeAvgNorm_diagonal ι hinj C₀ hC₀ T hcompat hbound f)
    fun _ ↦ cubeAvgNorm_nonneg T _ _

theorem avgInner_self (f : H) : I_avg f f = ((N_avg f) ^ 2 : ℂ) := by
  refine tendsto_nhds_unique (tendsto_cubeAvgInner_diagonal ι hinj C₀ hC₀ T hcompat hbound f f) ?_
  have hsq : (fun k : ℕ ↦ cubeAvgInner d (n_k k + 1 : ℝ) T f f) =
      fun k ↦ ((cubeAvgNorm d (n_k k + 1 : ℝ) T f) ^ 2 : ℂ) :=
    funext fun k ↦ cubeAvgInner_self T (by positivity) f
  rw [hsq]
  exact ((Complex.continuous_ofReal.tendsto _).comp
    (tendsto_cubeAvgNorm_diagonal ι hinj C₀ hC₀ T hcompat hbound f)).pow 2

theorem avgInner_conj_symm (f g : H) : starRingEnd ℂ (I_avg g f) = I_avg f g := by
  have heq : (fun k : ℕ ↦ starRingEnd ℂ (cubeAvgInner d (n_k k + 1 : ℝ) T g f)) =
      fun k ↦ cubeAvgInner d (n_k k + 1 : ℝ) T f g := funext fun k ↦ cubeAvgInner_conj_symm _ _ _
  refine tendsto_nhds_unique ((Complex.continuous_conj.tendsto _).comp
    (tendsto_cubeAvgInner_diagonal ι hinj C₀ hC₀ T hcompat hbound g f)) ?_
  rw [Function.comp_def, heq]
  exact tendsto_cubeAvgInner_diagonal ι hinj C₀ hC₀ T hcompat hbound f g

theorem avgInner_add_left (f₁ f₂ g : H) : I_avg (f₁ + f₂) g = I_avg f₁ g + I_avg f₂ g := by
  have heq : (fun k : ℕ ↦ cubeAvgInner d (n_k k + 1 : ℝ) T (f₁ + f₂) g) =
      fun k ↦ cubeAvgInner d (n_k k + 1 : ℝ) T f₁ g + cubeAvgInner d (n_k k + 1 : ℝ) T f₂ g :=
    funext fun k ↦ cubeAvgInner_add_left hinj hC₀ hcompat hbound _ f₁ f₂ g
  refine tendsto_nhds_unique
    (tendsto_cubeAvgInner_diagonal ι hinj C₀ hC₀ T hcompat hbound (f₁ + f₂) g) ?_
  rw [heq]
  exact (tendsto_cubeAvgInner_diagonal ι hinj C₀ hC₀ T hcompat hbound f₁ g).add
    (tendsto_cubeAvgInner_diagonal ι hinj C₀ hC₀ T hcompat hbound f₂ g)

theorem avgInner_smul_left (c : ℂ) (f g : H) : I_avg (c • f) g = starRingEnd ℂ c * I_avg f g := by
  have heq : (fun k : ℕ ↦ cubeAvgInner d (n_k k + 1 : ℝ) T (c • f) g) =
      fun k ↦ starRingEnd ℂ c * cubeAvgInner d (n_k k + 1 : ℝ) T f g :=
    funext fun k ↦ cubeAvgInner_smul_left _ c f g
  refine tendsto_nhds_unique
    (tendsto_cubeAvgInner_diagonal ι hinj C₀ hC₀ T hcompat hbound (c • f) g) ?_
  rw [heq]
  exact tendsto_const_nhds.mul (tendsto_cubeAvgInner_diagonal ι hinj C₀ hC₀ T hcompat hbound f g)

end AvgProperties

end DiagonalSubsequence

section Invariance

variable {d : ℕ}

private lemma volume_box_update {R a b : ℝ} (hR : 0 < R) (hab : a ≤ b) (j : Fin d) :
    volume (Set.Icc (Function.update (fun _ : Fin d ↦ -R) j a)
      (Function.update (fun _ : Fin d ↦ R) j b)) =
      ENNReal.ofReal ((b - a) * (2 * R) ^ (d - 1)) := by
  rw [Real.volume_Icc_pi]
  have hprod : (∏ i : Fin d, ENNReal.ofReal
      (Function.update (fun _ : Fin d ↦ R) j b i -
        Function.update (fun _ : Fin d ↦ -R) j a i)) =
      ENNReal.ofReal (b - a) * ∏ i ∈ Finset.univ.erase j, ENNReal.ofReal (2 * R) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    · simp [Function.update_self]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hi), sub_neg_eq_add, two_mul]
  rw [hprod, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_fin, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hab)]

private lemma volume_symmDiff_box_single_nonneg {R s : ℝ} (hs0 : 0 ≤ s) (hsR : s < R) (j : Fin d) :
    volume (symmDiff
      (Set.Icc (fun i : Fin d ↦ -R + (Pi.single j s : Fin d → ℝ) i)
        (fun i ↦ R + (Pi.single j s : Fin d → ℝ) i))
      (Set.Icc (fun _ : Fin d ↦ -R) (fun _ ↦ R))) ≤
      ENNReal.ofReal (2 * s * (2 * R) ^ (d - 1)) := by
  have hR_pos : 0 < R := lt_of_le_of_lt hs0 hsR
  let I₀ : Set (Fin d → ℝ) := Set.Icc (fun _ : Fin d ↦ -R) (fun _ ↦ R)
  let I₁ : Set (Fin d → ℝ) :=
    Set.Icc (fun i : Fin d ↦ -R + (Pi.single j s : Fin d → ℝ) i)
      (fun i ↦ R + (Pi.single j s : Fin d → ℝ) i)
  let B₁ : Set (Fin d → ℝ) :=
    Set.Icc (Function.update (fun _ : Fin d ↦ -R) j (-R))
      (Function.update (fun _ : Fin d ↦ R) j (-R + s))
  let B₂ : Set (Fin d → ℝ) :=
    Set.Icc (Function.update (fun _ : Fin d ↦ -R) j R)
      (Function.update (fun _ : Fin d ↦ R) j (R + s))
  have hsub : symmDiff I₁ I₀ ⊆ B₁ ∪ B₂ := by
    intro u hu
    rcases hu with ⟨hu1, hu0⟩ | ⟨hu0, hu1⟩
    · simp only [I₁, Set.mem_Icc, Pi.le_def] at hu1
      simp only [I₀, Set.mem_Icc, Pi.le_def, not_and_or, not_forall, not_le] at hu0
      have hcoord : ∀ i ≠ j, -R ≤ u i ∧ u i ≤ R := fun i hij ↦ by
        have h1 := hu1.1 i; have h2 := hu1.2 i
        simp only [Pi.single_eq_of_ne hij, add_zero] at h1 h2; exact ⟨h1, h2⟩
      have hj_gt : R < u j := by
        rcases hu0 with ⟨i, hi⟩ | ⟨i, hi⟩
        · by_cases hij : i = j
          · subst hij; have := hu1.1 i; simp only [Pi.single_eq_same] at this; linarith
          · exact absurd (hcoord i hij).1 (not_le.mpr hi)
        · by_cases hij : i = j
          · subst hij; exact hi
          · exact absurd (hcoord i hij).2 (not_le.mpr hi)
      right; simp only [B₂, Set.mem_Icc, Pi.le_def]
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · by_cases hij : i = j
        · subst hij; simp [Function.update_self, hj_gt.le]
        · simp [Function.update_of_ne hij, (hcoord i hij).1]
      · by_cases hij : i = j
        · subst hij; have := hu1.2 i; simp only [Pi.single_eq_same] at this
          simp [Function.update_self, this]
        · simp [Function.update_of_ne hij, (hcoord i hij).2]
    · simp only [I₀, Set.mem_Icc, Pi.le_def] at hu0
      simp only [I₁, Set.mem_Icc, Pi.le_def, not_and_or, not_forall, not_le] at hu1
      have hj_lt : u j < -R + s := by
        rcases hu1 with ⟨i, hi⟩ | ⟨i, hi⟩
        · by_cases hij : i = j
          · subst hij; simp only [Pi.single_eq_same] at hi; exact hi
          · simp only [Pi.single_eq_of_ne hij, add_zero] at hi
            exact absurd (hu0.1 i) (not_le.mpr hi)
        · by_cases hij : i = j
          · subst hij; simp only [Pi.single_eq_same] at hi; linarith [hu0.2 i]
          · simp only [Pi.single_eq_of_ne hij, add_zero] at hi
            exact absurd (hu0.2 i) (not_le.mpr hi)
      left; simp only [B₁, Set.mem_Icc, Pi.le_def]
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · by_cases hij : i = j
        · subst hij; simp [Function.update_self, hu0.1 i]
        · simp [Function.update_of_ne hij, hu0.1 i]
      · by_cases hij : i = j
        · subst hij; simp [Function.update_self, hj_lt.le]
        · simp [Function.update_of_ne hij, hu0.2 i]
  have hB1 : volume B₁ = ENNReal.ofReal (s * (2 * R) ^ (d - 1)) := by
    convert volume_box_update hR_pos (by linarith : -R ≤ -R + s) j using 2; ring
  have hB2 : volume B₂ = ENNReal.ofReal (s * (2 * R) ^ (d - 1)) := by
    convert volume_box_update hR_pos (by linarith : R ≤ R + s) j using 2; ring
  calc volume (symmDiff I₁ I₀) ≤ volume (B₁ ∪ B₂) := measure_mono hsub
    _ ≤ volume B₁ + volume B₂ := measure_union_le B₁ B₂
    _ = ENNReal.ofReal (2 * s * (2 * R) ^ (d - 1)) := by
        rw [hB1, hB2, ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

private lemma volume_symmDiff_box_single_le {R r : ℝ} (hR : |r| < R) (j : Fin d) :
    volume (symmDiff
      (Set.Icc (fun i : Fin d ↦ -R + (Pi.single j r : Fin d → ℝ) i)
        (fun i ↦ R + (Pi.single j r : Fin d → ℝ) i))
      (Set.Icc (fun _ : Fin d ↦ -R) (fun _ ↦ R))) ≤
      ENNReal.ofReal (2 * |r| * (2 * R) ^ (d - 1)) := by
  rcases le_or_gt 0 r with hr | hr
  · simpa [abs_of_nonneg hr] using volume_symmDiff_box_single_nonneg hr (abs_of_nonneg hr ▸ hR) j
  · have hneg : 0 ≤ -r := by linarith
    have habs : |r| = -r := abs_of_neg hr
    let δ : Fin d → ℝ := Pi.single j r
    let I₀ : Set (Fin d → ℝ) := Set.Icc (fun _ : Fin d ↦ -R) (fun _ ↦ R)
    let I₁ : Set (Fin d → ℝ) := Set.Icc (fun i : Fin d ↦ -R + δ i) (fun i ↦ R + δ i)
    let I₂ : Set (Fin d → ℝ) :=
      Set.Icc (fun i : Fin d ↦ -R + (Pi.single j (-r) : Fin d → ℝ) i)
        (fun i ↦ R + (Pi.single j (-r) : Fin d → ℝ) i)
    have hshift_box : ∀ (a : Fin d → ℝ),
        (fun u : Fin d → ℝ ↦ u + δ) ''
          Set.Icc (fun i ↦ -R + a i) (fun i ↦ R + a i) =
          Set.Icc (fun i ↦ -R + (a i + δ i)) (fun i ↦ R + (a i + δ i)) := fun a ↦ by
      ext u; simp only [Set.mem_image, Set.mem_Icc, Pi.le_def]
      refine ⟨?_, ?_⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨fun i ↦ by dsimp; linarith [hv.1 i], fun i ↦ by dsimp; linarith [hv.2 i]⟩
      · intro hu
        refine ⟨fun i ↦ u i - δ i, ⟨fun i ↦ by linarith [hu.1 i], fun i ↦ by linarith [hu.2 i]⟩,
          funext fun i ↦ sub_add_cancel _ _⟩
    have hI₀ : (fun u : Fin d → ℝ ↦ u + δ) '' I₀ = I₁ := by
      simpa [I₀, I₁] using hshift_box 0
    have hI₂ : (fun u : Fin d → ℝ ↦ u + δ) '' I₂ = I₀ := by
      have := hshift_box (Pi.single j (-r))
      simpa [I₀, I₂, δ, Pi.single_neg] using this
    have himg : (fun u : Fin d → ℝ ↦ u + δ) '' symmDiff I₀ I₂ = symmDiff I₁ I₀ := by
      rw [← hI₀, ← hI₂, ← Set.image_symmDiff (add_left_injective δ)]
    have hpre : (fun u : Fin d → ℝ ↦ u + δ) '' symmDiff I₀ I₂ =
        (fun u : Fin d → ℝ ↦ u - δ) ⁻¹' symmDiff I₀ I₂ := by
      ext u; simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨by rintro ⟨v, hv, rfl⟩; simpa using hv, fun hu ↦ ⟨u - δ, hu, sub_add_cancel u δ⟩⟩
    have hvol : volume (symmDiff I₁ I₀) = volume (symmDiff I₀ I₂) := by
      rw [← himg, hpre, (measurePreserving_sub_right volume δ).measure_preimage
        (measurableSet_Icc.symmDiff measurableSet_Icc).nullMeasurableSet]
    rw [hvol, symmDiff_comm, habs]
    exact volume_symmDiff_box_single_nonneg hneg (habs ▸ hR) j

private lemma symmDiff_prod_left {α : Type*} (A B C : Set α) :
    symmDiff (A ×ˢ C) (B ×ˢ C) = (symmDiff A B) ×ˢ C := by
  ext ⟨x, y⟩; simp only [symmDiff, Set.mem_union, Set.mem_sdiff, Set.mem_prod]; tauto

private lemma symmDiff_prod_right {α : Type*} (A B C : Set α) :
    symmDiff (C ×ˢ A) (C ×ˢ B) = C ×ˢ (symmDiff A B) := by
  ext ⟨x, y⟩; simp only [symmDiff, Set.mem_union, Set.mem_sdiff, Set.mem_prod]; tauto

private lemma cubeAvgNorm_sq_shift_sub_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {ι : H →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)} (hinj : Function.Injective ι)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → H →ₗ[ℂ] H}
    (hcompat : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ι (T x ξ f) = tfShiftTempered x ξ (ι f))
    (hbound : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ‖T x ξ f‖ ≤ C₀ * ‖f‖)
    (hd : 1 ≤ d) {R r : ℝ} (hR : |r| < R) (j : Fin d)
    (δ : (Fin d → ℝ) × (Fin d → ℝ))
    (hδ : δ = (Pi.single j r, 0) ∨ δ = (0, Pi.single j r))
    (f g : H)
    (hshift : ∀ p : (Fin d → ℝ) × (Fin d → ℝ),
      ‖T (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2) g‖ =
        ‖T (WithLp.toLp 2 (p.1 + δ.1)) (WithLp.toLp 2 (p.2 + δ.2)) f‖) :
    |cubeAvgNorm d R T g ^ 2 - cubeAvgNorm d R T f ^ 2| ≤
      C₀ ^ 2 * |r| * ‖f‖ ^ 2 / R := by
  have hR_pos : 0 < R := lt_of_le_of_lt (abs_nonneg r) hR
  have hvol_pos : 0 < cubeVolume d R := cubeVolume_pos hR_pos
  let Φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ :=
    fun p ↦ ‖T (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2) f‖ ^ 2
  let Q₀ : Set ((Fin d → ℝ) × (Fin d → ℝ)) := cubeSet d R
  let Q₁ : Set ((Fin d → ℝ) × (Fin d → ℝ)) := (fun p ↦ p + δ) '' Q₀
  have hmp : MeasurePreserving (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ p + δ) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (measurePreserving_add_right volume δ.1).prod (measurePreserving_add_right volume δ.2)
  have hemb : MeasurableEmbedding (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ p + δ) :=
    (Homeomorph.addRight δ).measurableEmbedding
  have hint_g : ∫ p in Q₀, ‖T (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2) g‖ ^ 2 = ∫ p in Q₁, Φ p := by
    have heq : (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
        ‖T (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2) g‖ ^ 2) = fun p ↦ Φ (p + δ) := by
      ext p; simp only [Φ, hshift p, Prod.fst_add, Prod.snd_add]
    rw [heq, ← hmp.setIntegral_image_emb hemb Φ Q₀]
  have hQ₁_meas : MeasurableSet Q₁ := hemb.measurableSet_image.mpr (measurableSet_cubeSet d R)
  have hQ₀_meas : MeasurableSet Q₀ := measurableSet_cubeSet d R
  have hint_Φ_Q₀ : IntegrableOn Φ Q₀ volume := integrableOn_cube_norm_sq hinj hC₀ hcompat hbound R f
  have hint_Φ_Q₁ : IntegrableOn Φ Q₁ volume := by
    refine IntegrableOn.of_bound
      ((isCompact_Icc.prod isCompact_Icc).image (Homeomorph.addRight δ).continuous).measure_lt_top
      ((aestronglyMeasurable_tfShiftHilbert hinj hC₀ hcompat hbound f).norm.pow 2).restrict
      ((C₀ * ‖f‖) ^ 2) (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Φ]; rw [Real.norm_of_nonneg (sq_nonneg _)]; gcongr; exact hbound _ _ f
  have hsplit1 : ∫ p in Q₁, Φ p = (∫ p in Q₁ ∩ Q₀, Φ p) + (∫ p in Q₁ \ Q₀, Φ p) :=
    (integral_inter_add_sdiff hQ₀_meas hint_Φ_Q₁).symm
  have hsplit0 : ∫ p in Q₀, Φ p = (∫ p in Q₀ ∩ Q₁, Φ p) + (∫ p in Q₀ \ Q₁, Φ p) :=
    (integral_inter_add_sdiff hQ₁_meas hint_Φ_Q₀).symm
  have hsymm_vol : volume (symmDiff Q₁ Q₀) ≤ ENNReal.ofReal (2 * |r| * (2 * R) ^ (2 * d - 1)) := by
    let I₀ : Set (Fin d → ℝ) := Set.Icc (fun _ : Fin d ↦ -R) (fun _ ↦ R)
    let I₁ : Set (Fin d → ℝ) :=
      Set.Icc (fun i : Fin d ↦ -R + (Pi.single j r : Fin d → ℝ) i)
        (fun i ↦ R + (Pi.single j r : Fin d → ℝ) i)
    have hI₀_vol : volume I₀ = ENNReal.ofReal ((2 * R) ^ d) := by
      rw [Real.volume_Icc_pi]
      simp only [sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * R)]
    have hpow_eq : (2 * |r| * (2 * R) ^ (d - 1)) * (2 * R) ^ d =
        2 * |r| * (2 * R) ^ (2 * d - 1) := by
      calc (2 * |r| * (2 * R) ^ (d - 1)) * (2 * R) ^ d
          = 2 * |r| * ((2 * R) ^ (d - 1) * (2 * R) ^ d) := by ring
        _ = 2 * |r| * (2 * R) ^ (d - 1 + d) := by rw [← pow_add]
        _ = 2 * |r| * (2 * R) ^ (2 * d - 1) := by congr 2; omega
    have himg_prod : ∀ (a b : Fin d → ℝ),
        (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ p + (a, b)) '' (I₀ ×ˢ I₀) =
          (Set.Icc (fun i ↦ -R + a i) (fun i ↦ R + a i)) ×ˢ
            (Set.Icc (fun i ↦ -R + b i) (fun i ↦ R + b i)) := fun a b ↦ by
      ext ⟨u, v⟩
      simp only [I₀, Set.mem_image, Set.mem_prod, Set.mem_Icc, Pi.le_def]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨u', v'⟩, ⟨hu', hv'⟩, hprod⟩
        rw [Prod.mk_add_mk, Prod.mk.injEq] at hprod; rcases hprod with ⟨rfl, rfl⟩
        exact ⟨⟨fun i ↦ by dsimp; linarith [hu'.1 i], fun i ↦ by dsimp; linarith [hu'.2 i]⟩,
          ⟨fun i ↦ by dsimp; linarith [hv'.1 i], fun i ↦ by dsimp; linarith [hv'.2 i]⟩⟩
      · rintro ⟨hu, hv⟩
        refine ⟨⟨fun i ↦ u i - a i, fun i ↦ v i - b i⟩,
          ⟨⟨fun i ↦ by linarith [hu.1 i], fun i ↦ by linarith [hu.2 i]⟩,
           ⟨fun i ↦ by linarith [hv.1 i], fun i ↦ by linarith [hv.2 i]⟩⟩, ?_⟩
        ext i <;> simp
    rcases hδ with rfl | rfl
    · have hQ₁_eq : Q₁ = I₁ ×ˢ I₀ := by simpa [Q₁, Q₀, cubeSet, I₀, I₁] using himg_prod _ 0
      rw [hQ₁_eq, show Q₀ = I₀ ×ˢ I₀ from rfl, symmDiff_prod_left, Measure.volume_eq_prod,
        Measure.prod_prod, hI₀_vol]
      calc volume (symmDiff I₁ I₀) * ENNReal.ofReal ((2 * R) ^ d)
          ≤ ENNReal.ofReal (2 * |r| * (2 * R) ^ (d - 1)) * ENNReal.ofReal ((2 * R) ^ d) := by
            gcongr; exact volume_symmDiff_box_single_le hR j
        _ = ENNReal.ofReal (2 * |r| * (2 * R) ^ (2 * d - 1)) := by
            rw [← ENNReal.ofReal_mul (by positivity), hpow_eq]
    · have hQ₁_eq : Q₁ = I₀ ×ˢ I₁ := by simpa [Q₁, Q₀, cubeSet, I₀, I₁] using himg_prod 0 _
      rw [hQ₁_eq, show Q₀ = I₀ ×ˢ I₀ from rfl, symmDiff_prod_right, Measure.volume_eq_prod,
        Measure.prod_prod, hI₀_vol]
      calc ENNReal.ofReal ((2 * R) ^ d) * volume (symmDiff I₁ I₀)
          ≤ ENNReal.ofReal ((2 * R) ^ d) * ENNReal.ofReal (2 * |r| * (2 * R) ^ (d - 1)) := by
            gcongr; exact volume_symmDiff_box_single_le hR j
        _ = ENNReal.ofReal (2 * |r| * (2 * R) ^ (2 * d - 1)) := by
            rw [mul_comm, ← ENNReal.ofReal_mul (by positivity), hpow_eq]
  have hint_symm_bound : ∫ p in symmDiff Q₁ Q₀, Φ p ≤
      (C₀ * ‖f‖) ^ 2 * (2 * |r| * (2 * R) ^ (2 * d - 1)) := by
    have hmono : ∫ p in symmDiff Q₁ Q₀, Φ p ≤ ∫ _ in symmDiff Q₁ Q₀, (C₀ * ‖f‖) ^ 2 :=
      setIntegral_mono_on
        ((hint_Φ_Q₁.mono_set Set.sdiff_subset).union (hint_Φ_Q₀.mono_set Set.sdiff_subset))
        (integrableOn_const (hs := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsymm_vol))
        (hQ₁_meas.symmDiff hQ₀_meas) fun p _ ↦ by dsimp only [Φ]; gcongr; exact hbound _ _ f
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hmono
    have hreal_le := ENNReal.toReal_le_of_le_ofReal (by positivity) hsymm_vol
    calc ∫ p in symmDiff Q₁ Q₀, Φ p ≤ (C₀ * ‖f‖) ^ 2 * (volume (symmDiff Q₁ Q₀)).toReal := hmono
      _ ≤ (C₀ * ‖f‖) ^ 2 * (2 * |r| * (2 * R) ^ (2 * d - 1)) := by gcongr
  have hdiff_abs : |(∫ p in Q₁, Φ p) - (∫ p in Q₀, Φ p)| ≤
      (C₀ * ‖f‖) ^ 2 * (2 * |r| * (2 * R) ^ (2 * d - 1)) := by
    have hA : 0 ≤ ∫ p in Q₁ \ Q₀, Φ p :=
      setIntegral_nonneg (hQ₁_meas.diff hQ₀_meas) fun _ _ ↦ sq_nonneg _
    have hB : 0 ≤ ∫ p in Q₀ \ Q₁, Φ p :=
      setIntegral_nonneg (hQ₀_meas.diff hQ₁_meas) fun _ _ ↦ sq_nonneg _
    have hsymm_int : (∫ p in Q₁ \ Q₀, Φ p) + (∫ p in Q₀ \ Q₁, Φ p) =
        ∫ p in symmDiff Q₁ Q₀, Φ p := by
      rw [symmDiff, setIntegral_union disjoint_sdiff_sdiff (hQ₀_meas.diff hQ₁_meas)
        (hint_Φ_Q₁.mono_set Set.sdiff_subset) (hint_Φ_Q₀.mono_set Set.sdiff_subset)]
    have hsub : (∫ p in Q₁, Φ p) - (∫ p in Q₀, Φ p) =
        (∫ p in Q₁ \ Q₀, Φ p) - (∫ p in Q₀ \ Q₁, Φ p) := by
      rw [hsplit1, hsplit0, Set.inter_comm Q₀ Q₁]; ring
    rw [hsub, abs_le]; refine ⟨by linarith, by linarith⟩
  rw [cubeAvgNorm_sq T hR_pos, cubeAvgNorm_sq T hR_pos, hint_g, ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.mpr hvol_pos)]
  have hpow_split : cubeVolume d R = (2 * R) ^ (2 * d - 1) * (2 * R) := by
    have hexp : 2 * d = (2 * d - 1) + 1 := by omega
    conv_lhs => rw [cubeVolume, hexp, pow_succ]
  calc (cubeVolume d R)⁻¹ * |(∫ p in Q₁, Φ p) - (∫ p in Q₀, Φ p)|
      ≤ (cubeVolume d R)⁻¹ * ((C₀ * ‖f‖) ^ 2 * (2 * |r| * (2 * R) ^ (2 * d - 1))) := by gcongr
    _ = C₀ ^ 2 * |r| * ‖f‖ ^ 2 / R := by
        rw [hpow_split]; have : (2 * R) ≠ 0 := by positivity
        have : (2 * R) ^ (2 * d - 1) ≠ 0 := by positivity
        field_simp

section InvarianceProofs

variable {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
  (ι : H →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (hinj : Function.Injective ι)
  (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
  (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → H →ₗ[ℂ] H)
  (hcompat : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ι (T x ξ f) = tfShiftTempered x ξ (ι f))
  (hbound : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ‖T x ξ f‖ ≤ C₀ * ‖f‖)

local notation "n_k" => diagonalSubseq ι hinj C₀ hC₀ T hcompat hbound
local notation "N_avg" => avgNorm ι hinj C₀ hC₀ T hcompat hbound

private lemma avgNorm_tfShift_single_axis (j : Fin d) (r : ℝ)
    (δ : (Fin d → ℝ) × (Fin d → ℝ)) (hδ : δ = (Pi.single j r, 0) ∨ δ = (0, Pi.single j r))
    (f g : H)
    (hshift : ∀ p : (Fin d → ℝ) × (Fin d → ℝ),
      ‖T (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2) g‖ =
        ‖T (WithLp.toLp 2 (p.1 + δ.1)) (WithLp.toLp 2 (p.2 + δ.2)) f‖) :
    N_avg g = N_avg f := by
  have hd : 1 ≤ d := Nat.succ_le_of_lt j.pos
  have hdiff_lim : Tendsto (fun k : ℕ ↦
      |cubeAvgNorm d (n_k k + 1 : ℝ) T g ^ 2 - cubeAvgNorm d (n_k k + 1 : ℝ) T f ^ 2|)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun k : ℕ ↦ C₀ ^ 2 * |r| * ‖f‖ ^ 2 / (n_k k + 1 : ℝ)) ?_ ?_
    · filter_upwards [eventually_gt_atTop (Nat.ceil |r|)] with k hk
      have hR : |r| < (n_k k + 1 : ℝ) := by
        have h1 : (Nat.ceil |r| : ℝ) < (n_k k : ℝ) :=
          Nat.cast_lt.mpr (lt_of_lt_of_le hk ((Classical.choose_spec
            (exists_cubeAvgNorm_subseq hinj hC₀ hcompat hbound)).1.id_le k))
        linarith [Nat.le_ceil |r|]
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact cubeAvgNorm_sq_shift_sub_le hinj hC₀ hcompat hbound hd hR j δ hδ f g hshift
    · have hnat : Tendsto (fun k : ℕ ↦ (n_k k + 1 : ℝ)) atTop atTop :=
        tendsto_atTop_add_const_right atTop 1
          (tendsto_natCast_atTop_atTop.comp (Classical.choose_spec
            (exists_cubeAvgNorm_subseq hinj hC₀ hcompat hbound)).1.tendsto_atTop)
      simpa using tendsto_const_nhds.div_atTop hnat
  have hsub_lim : Tendsto (fun k : ℕ ↦
      cubeAvgNorm d (n_k k + 1 : ℝ) T g ^ 2 - cubeAvgNorm d (n_k k + 1 : ℝ) T f ^ 2)
      atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hdiff_lim)
  have hsq_eq : N_avg g ^ 2 = N_avg f ^ 2 :=
    sub_eq_zero.mp (tendsto_nhds_unique
      (((tendsto_cubeAvgNorm_diagonal ι hinj C₀ hC₀ T hcompat hbound g).pow 2).sub
        ((tendsto_cubeAvgNorm_diagonal ι hinj C₀ hC₀ T hcompat hbound f).pow 2)) hsub_lim)
  nlinarith [avgNorm_nonneg ι hinj C₀ hC₀ T hcompat hbound g,
    avgNorm_nonneg ι hinj C₀ hC₀ T hcompat hbound f]

private lemma avgNorm_tfShift_sum_axis (U : EuclideanSpace ℝ (Fin d) → H →ₗ[ℂ] H)
    (hU0 : ∀ g : H, U 0 g = g)
    (hUadd : ∀ (a b : EuclideanSpace ℝ (Fin d)) (g : H), U (a + b) g = U a (U b g))
    (hUsingle : ∀ (j : Fin d) (r : ℝ) (g : H),
      N_avg (U (WithLp.toLp 2 (Pi.single j r)) g) = N_avg g)
    (v : EuclideanSpace ℝ (Fin d)) (g : H) : N_avg (U v g) = N_avg g := by
  have hind : ∀ (s : Finset (Fin d)) (g : H),
      N_avg (U (WithLp.toLp 2 (∑ j ∈ s, (Pi.single j (v j) : Fin d → ℝ))) g) = N_avg g := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro g
      have h0 : WithLp.toLp 2 (∑ j ∈ (∅ : Finset (Fin d)), (Pi.single j (v j) : Fin d → ℝ)) = 0 :=
        by ext i; simp
      rw [h0, hU0]
    | @insert j s hj ih =>
      intro g
      have hsum : WithLp.toLp 2 (∑ i ∈ insert j s, (Pi.single i (v i) : Fin d → ℝ)) =
          WithLp.toLp 2 (Pi.single j (v j)) +
            WithLp.toLp 2 (∑ i ∈ s, (Pi.single i (v i) : Fin d → ℝ)) := by
        ext i; simp [Finset.sum_insert hj, Pi.single_apply]
      rw [hsum, hUadd, hUsingle, ih]
  have hv : v = WithLp.toLp 2 (∑ j : Fin d, (Pi.single j (v j) : Fin d → ℝ)) := by ext i; simp
  rw [hv]; exact hind Finset.univ g

/-- Translation and modulation invariance `\eqref{Eq:TranslModNormInv}` of `avgNorm`:
`avgNorm ... (T x ξ f) = avgNorm ... f` for all `x, ξ ∈ ℝᵈ` and `f ∈ H`. -/
theorem avgNorm_tfShift (x ξ : EuclideanSpace ℝ (Fin d)) (f : H) :
    N_avg (T x ξ f) = N_avg f := by
  have hsplit : T x ξ f = T 0 ξ (T x 0 f) := by rw [tfShiftHilbert_comp hinj hcompat]; simp
  rw [hsplit]
  rw [avgNorm_tfShift_sum_axis ι hinj C₀ hC₀ T hcompat hbound (fun η ↦ T 0 η)
    (tfShiftHilbert_zero hinj hcompat)
    (fun a b g ↦ by rw [tfShiftHilbert_comp hinj hcompat]; simp)
    (fun j r g ↦ avgNorm_tfShift_single_axis ι hinj C₀ hC₀ T hcompat hbound j r
      (0, Pi.single j r) (Or.inr rfl) g _ fun p ↦ by
      simp only [add_zero]; exact norm_tfShiftHilbert_zero_comp_left hinj hcompat _ _ _ g)]
  exact avgNorm_tfShift_sum_axis ι hinj C₀ hC₀ T hcompat hbound (fun y ↦ T y 0)
    (tfShiftHilbert_zero hinj hcompat)
    (fun a b g ↦ by rw [tfShiftHilbert_comp hinj hcompat]; simp)
    (fun j r g ↦ avgNorm_tfShift_single_axis ι hinj C₀ hC₀ T hcompat hbound j r
      (Pi.single j r, 0) (Or.inl rfl) g _ fun p ↦ by
      simp only [add_zero]; exact norm_tfShiftHilbert_comp_zero_left hinj hcompat _ _ _ g) x f

end InvarianceProofs

end Invariance

section MainTheorem

variable {d : ℕ}

/-- Type synonym for `H` carrying the cube-averaged translation- and modulation-invariant
complex Hilbert space structure of Lemma 1.3. -/
structure AveragedHilbert {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (ι : H →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (hinj : Function.Injective ι)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → H →ₗ[ℂ] H)
    (hcompat : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ι (T x ξ f) = tfShiftTempered x ξ (ι f))
    (hbound : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ‖T x ξ f‖ ≤ C₀ * ‖f‖) where
  /-- Wrap a vector of `H` in `AveragedHilbert`. -/
  of ::
  /-- Unwrap an element of `AveragedHilbert` back to `H`. -/
  val : H

namespace AveragedHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
  {ι : H →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)} {hinj : Function.Injective ι}
  {C₀ : ℝ} {hC₀ : 1 ≤ C₀}
  {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → H →ₗ[ℂ] H}
  {hcompat : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ι (T x ξ f) = tfShiftTempered x ξ (ι f)}
  {hbound : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ‖T x ξ f‖ ≤ C₀ * ‖f‖}

local notation "AH" => AveragedHilbert ι hinj C₀ hC₀ T hcompat hbound

@[ext]
theorem ext {u v : AH} (h : u.val = v.val) : u = v := by cases u; cases v; cases h; rfl

instance : AddCommGroup AH where
  add u v := ⟨u.val + v.val⟩
  zero := ⟨0⟩
  neg u := ⟨-u.val⟩
  sub u v := ⟨u.val - v.val⟩
  nsmul n u := ⟨n • u.val⟩
  zsmul z u := ⟨z • u.val⟩
  add_assoc u v w := ext (add_assoc u.val v.val w.val)
  zero_add u := ext (zero_add u.val)
  add_zero u := ext (add_zero u.val)
  nsmul_zero u := ext (zero_nsmul u.val)
  nsmul_succ n u := ext (succ_nsmul u.val n)
  zsmul_zero' u := ext (zero_zsmul u.val)
  zsmul_succ' n u := ext (SubNegMonoid.zsmul_succ' n u.val)
  zsmul_neg' n u := ext (SubNegMonoid.zsmul_neg' n u.val)
  neg_add_cancel u := ext (neg_add_cancel u.val)
  add_comm u v := ext (add_comm u.val v.val)
  sub_eq_add_neg u v := ext (sub_eq_add_neg u.val v.val)

instance : Module ℂ AH where
  smul c u := ⟨c • u.val⟩
  one_smul u := ext (one_smul ℂ u.val)
  mul_smul c₁ c₂ u := ext (mul_smul c₁ c₂ u.val)
  smul_zero c := ext (smul_zero c)
  smul_add c u v := ext (smul_add c u.val v.val)
  add_smul c₁ c₂ u := ext (add_smul c₁ c₂ u.val)
  zero_smul u := ext (zero_smul ℂ u.val)

instance : Norm AH where
  norm u := avgNorm ι hinj C₀ hC₀ T hcompat hbound u.val

instance : Inner ℂ AH where
  inner u v := avgInner ι hinj C₀ hC₀ T hcompat hbound u.val v.val

lemma norm_smul_eq (c : ℂ) (u : AH) : ‖c • u‖ = ‖c‖ * ‖u‖ := by
  have hsq : ‖c • u‖ ^ 2 = (‖c‖ * ‖u‖) ^ 2 := by
    have hc : ((‖c • u‖ ^ 2 : ℝ) : ℂ) = (((‖c‖ * ‖u‖) ^ 2 : ℝ) : ℂ) := by
      rw [show (‖c • u‖ : ℝ) = avgNorm ι hinj C₀ hC₀ T hcompat hbound (c • u.val) from rfl,
        Complex.ofReal_pow, ← avgInner_self, avgInner_smul_left, ← avgInner_conj_symm,
        avgInner_smul_left, map_mul, starRingEnd_self_apply, avgInner_conj_symm, avgInner_self]
      have hmul : starRingEnd ℂ c * c = (‖c‖ : ℂ) ^ 2 := RCLike.conj_mul c
      calc starRingEnd ℂ c * (c * ((avgNorm ι hinj C₀ hC₀ T hcompat hbound u.val) ^ 2 : ℂ))
          = (starRingEnd ℂ c * c) * ((avgNorm ι hinj C₀ hC₀ T hcompat hbound u.val) ^ 2 : ℂ) := by
            ring
        _ = (‖c‖ : ℂ) ^ 2 * ((avgNorm ι hinj C₀ hC₀ T hcompat hbound u.val) ^ 2 : ℂ) := by
            rw [hmul]
        _ = (((‖c‖ * avgNorm ι hinj C₀ hC₀ T hcompat hbound u.val) ^ 2 : ℝ) : ℂ) := by
            push_cast; ring
    exact Complex.ofReal_injective hc
  have h1 : 0 ≤ ‖c • u‖ := avgNorm_nonneg ι hinj C₀ hC₀ T hcompat hbound (c • u.val)
  have h2 : 0 ≤ ‖u‖ := avgNorm_nonneg ι hinj C₀ hC₀ T hcompat hbound u.val
  have h3 : 0 ≤ ‖c‖ * ‖u‖ := mul_nonneg (norm_nonneg c) h2
  nlinarith

lemma norm_add_le_aux (u v : AH) : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := by
  refine le_of_tendsto_of_tendsto
    (tendsto_cubeAvgNorm_diagonal ι hinj C₀ hC₀ T hcompat hbound (u.val + v.val))
    ((tendsto_cubeAvgNorm_diagonal ι hinj C₀ hC₀ T hcompat hbound u.val).add
      (tendsto_cubeAvgNorm_diagonal ι hinj C₀ hC₀ T hcompat hbound v.val)) ?_
  filter_upwards with k
  exact cubeAvgNorm_add_le hinj hC₀ hcompat hbound (by positivity) u.val v.val

instance : NormedAddCommGroup AH :=
  NormedAddCommGroup.ofCore
    { norm_eq_zero_iff := fun u ↦ by
        have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀
        refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
        · have hle := (avgNorm_equivalences ι hinj C₀ hC₀ T hcompat hbound u.val).1
          change C₀⁻¹ * ‖u.val‖ ≤ ‖u‖ at hle; rw [h0] at hle
          exact ext (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hle (inv_pos.mpr hC₀_pos)))
        · subst h0
          have hle := (avgNorm_equivalences ι hinj C₀ hC₀ T hcompat hbound (0 : H)).2
          change ‖(0 : AH)‖ ≤ C₀ * ‖(0 : H)‖ at hle; simp only [norm_zero, mul_zero] at hle
          have hnonneg : 0 ≤ ‖(0 : AH)‖ := avgNorm_nonneg ι hinj C₀ hC₀ T hcompat hbound (0 : H)
          linarith
      norm_nonneg := fun u ↦ avgNorm_nonneg ι hinj C₀ hC₀ T hcompat hbound u.val
      norm_smul := norm_smul_eq
      norm_triangle := norm_add_le_aux }

instance : InnerProductSpace ℂ AH where
  norm_sq_eq_re_inner u := by
    have h := avgInner_self ι hinj C₀ hC₀ T hcompat hbound u.val
    change ⟪u, u⟫_ℂ = ((‖u‖) ^ 2 : ℂ) at h
    rw [h, ← Complex.ofReal_pow]; exact (RCLike.ofReal_re (K := ℂ) (‖u‖ ^ 2)).symm
  conj_inner_symm u v := avgInner_conj_symm ι hinj C₀ hC₀ T hcompat hbound u.val v.val
  add_left u v w := avgInner_add_left ι hinj C₀ hC₀ T hcompat hbound u.val v.val w.val
  smul_left u v c := avgInner_smul_left ι hinj C₀ hC₀ T hcompat hbound c u.val v.val
  norm_smul_le c u := (norm_smul_eq c u).le

instance : CompleteSpace AH := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀
  have hu_val : CauchySeq (fun n ↦ (u n).val) := by
    rw [Metric.cauchySeq_iff] at hu ⊢; intro ε hε
    obtain ⟨N, hN⟩ := hu (ε / C₀) (div_pos hε hC₀_pos)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdist : dist (u m) (u n) < ε / C₀ := hN m hm n hn
    rw [dist_eq_norm] at hdist ⊢
    have hlow := (avgNorm_equivalences ι hinj C₀ hC₀ T hcompat hbound ((u m).val - (u n).val)).1
    change C₀⁻¹ * ‖(u m).val - (u n).val‖ ≤ ‖u m - u n‖ at hlow
    have hmul : C₀⁻¹ * ‖(u m).val - (u n).val‖ < ε / C₀ := lt_of_le_of_lt hlow hdist
    rwa [inv_mul_lt_iff₀ hC₀_pos, mul_div_cancel₀ _ hC₀_pos.ne'] at hmul
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hu_val
  refine ⟨⟨f⟩, ?_⟩
  rw [Metric.tendsto_atTop] at hf ⊢; intro ε hε
  obtain ⟨N, hN⟩ := hf (ε / C₀) (div_pos hε hC₀_pos)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hhi := (avgNorm_equivalences ι hinj C₀ hC₀ T hcompat hbound ((u n).val - f)).2
  change ‖u n - ⟨f⟩‖ ≤ C₀ * ‖(u n).val - f‖ at hhi
  have hfn : ‖(u n).val - f‖ < ε / C₀ := by simpa [dist_eq_norm] using hN n hn
  calc ‖u n - ⟨f⟩‖ ≤ C₀ * ‖(u n).val - f‖ := hhi
    _ < C₀ * (ε / C₀) := mul_lt_mul_of_pos_left hfn hC₀_pos
    _ = ε := mul_div_cancel₀ _ hC₀_pos.ne'

end AveragedHilbert

/-- Canonical `ℂ`-linear equivalence between `H` and `AveragedHilbert`. -/
def equivAveragedHilbert {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (ι : H →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (hinj : Function.Injective ι)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → H →ₗ[ℂ] H)
    (hcompat : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ι (T x ξ f) = tfShiftTempered x ξ (ι f))
    (hbound : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ‖T x ξ f‖ ≤ C₀ * ‖f‖) :
    H ≃ₗ[ℂ] AveragedHilbert ι hinj C₀ hC₀ T hcompat hbound where
  toFun f := ⟨f⟩
  invFun u := u.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Lemma 1.3**: Given a separable complex Hilbert space `H`
continuously and injectively embedded into `𝓢'(ℝᵈ, ℂ)` via `ι`, and a uniformly bounded family
`T x ξ : H →ₗ[ℂ] H` (`‖T x ξ f‖ ≤ C₀ ‖f‖`, `C₀ ≥ 1`) compatible with the tempered time-frequency
shifts `tfShiftTempered x ξ`, there exists a complete complex Hilbert space `AveragedHilbert`
linearly equivalent to `H` via `e = equivAveragedHilbert ...` such that:
1. `C₀⁻¹ * ‖f‖ ≤ ‖e f‖ ≤ C₀ * ‖f‖` for all `f ∈ H`, and
2. `‖e (T x ξ f)‖ = ‖e f‖` for all `x, ξ ∈ ℝᵈ` and `f ∈ H`. -/
theorem convEquivHilbNorm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (ι : H →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (hinj : Function.Injective ι)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → H →ₗ[ℂ] H)
    (hcompat : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ι (T x ξ f) = tfShiftTempered x ξ (ι f))
    (hbound : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ‖T x ξ f‖ ≤ C₀ * ‖f‖) :
    let e := equivAveragedHilbert ι hinj C₀ hC₀ T hcompat hbound
    (∀ f : H, C₀⁻¹ * ‖f‖ ≤ ‖e f‖ ∧ ‖e f‖ ≤ C₀ * ‖f‖) ∧
      (∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ‖e (T x ξ f)‖ = ‖e f‖) := by
  intro e
  exact ⟨fun f ↦ avgNorm_equivalences ι hinj C₀ hC₀ T hcompat hbound f,
    fun x ξ f ↦ avgNorm_tfShift ι hinj C₀ hC₀ T hcompat hbound x ξ f⟩

end MainTheorem

end Papers.arxiv_2407_08435
