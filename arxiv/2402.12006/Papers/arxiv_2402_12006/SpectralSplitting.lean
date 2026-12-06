module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liejun Shen, Marco Squassina, Xiaoyu Zeng,
   "Infinitely many solutions for a class of fractional Schrodinger equations coupled with
   neutral scalar field", arXiv:2402.12006, https://arxiv.org/abs/2402.12006. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12006.Assumptions
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion

/-!
# Spectral Decomposition of `(-Δ)^s + V` and Equivalent Energy Norm

This module formalizes Section 2 of Shen, Squassina, and Zeng
(`arXiv:2402.12006`): for `3/4 < s < 1` and `V ∈ C⁰(ℝ³) ∩ L^∞(ℝ³)` with `0` in a spectral gap
of `L = (-Δ)^s + V`, the quadratic form
`B_{s,V}(u, v) = ∫ [(-Δ)^{s/2} u (-Δ)^{s/2} v + V(x) u v] dx`
is represented by a bounded self-adjoint invertible operator `formOperator s V` on `H^s(ℝ³)`.
Using the continuous functional calculus of `formOperator s V` across the spectral gap at `0`,
we construct the orthogonal spectral projections `negProj` (`P`) and `posProj` (`Q`) onto the
negative and positive spectral subspaces `Y` and `Z`, the equivalent spectral inner product
`specInner` and norm `specNorm` (`‖u‖_X = ‖|L|^{1/2} u‖_{L²}`), the quadratic form identity
`B_{s,V}(u, u) = ‖Qu‖_X² - ‖Pu‖_X²`, and the Sobolev embeddings `(Sobolev1)` and `(Sobolev2)`.

## Main declarations

* `Papers.arxiv_2402_12006.formBilin`: quadratic form `B_{s,V}(u, v)` on `Hs s`.
* `Papers.arxiv_2402_12006.formOperator`: bounded self-adjoint Riesz operator on `Hs s`
  representing `formBilin s V`.
* `Papers.arxiv_2402_12006.HasSpectralGapPotential`: standing assumption `(H₁)` asserting
  `V ∈ C⁰(ℝ³) ∩ L^∞(ℝ³)` and `0 ∉ spectrum ℝ (formOperator s V)`.
* `Papers.arxiv_2402_12006.negProj`, `Papers.arxiv_2402_12006.posProj`: complementary
  orthogonal spectral projections `P` and `Q` onto `Y` and `Z`.
* `Papers.arxiv_2402_12006.specInner`, `Papers.arxiv_2402_12006.specNorm`: spectral inner
  product `(u, v)_X` and equivalent Hilbert norm `‖u‖_X` on `Hs s`.
* `Papers.arxiv_2402_12006.formBilin_self_eq_specNorm_sq_sub`: Eq. (7),
  `B_{s,V}(u, u) = ‖Qu‖_X² - ‖Pu‖_X²`.
* `Papers.arxiv_2402_12006.exists_eLpNorm_le_mul_specNorm`: Sobolev embedding Eq. (8)
  for `p ∈ [2, 2^*_s]`.
* `Papers.arxiv_2402_12006.eLpNorm_two_le_besselNorm`: Bessel embedding Eq. (9)
  `‖u‖_{L²(ℝ³)} ≤ ‖u‖_{L^{t,2}(ℝ³)}`.

## Source correspondence

* `LMX24.tex` (`\section{Preliminary Results}`, lines 474–531):
  * Assumption `(H₁)` (lines 366–367): `HasSpectralGapPotential`.
  * Projections `P`, `Q` and subspaces `Y`, `Z` (lines 486–494): `negProj`, `posProj`.
  * Spectral inner product and norm (lines 500–504): `specInner`, `specNorm`.
  * Quadratic form identity Eq. (7) (lines 506–508):
    `formBilin_self_eq_specNorm_sq_sub`.
  * Norm equivalence and Sobolev embeddings Eqs. (8)–(9)
    (lines 518–527): `exists_specNorm_equiv`, `exists_eLpNorm_le_mul_specNorm`,
    `eLpNorm_two_le_besselNorm`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BesselPotentialSpace ENNReal InnerProductSpace Real

namespace Papers.arxiv_2402_12006

/-! ### Quadratic Form and Bounded Self-Adjoint Operator on `H^s(ℝ³)` -/

section FormOperator

/-- The symmetric quadratic form `B_{s,V}(u, v) = ∫ [(-Δ)^{s/2} u (-Δ)^{s/2} v + V u v] dx`
on `Hs s`. -/
@[expose, nolint defsWithUnderscore]
def formBilin (s : ℝ) (V : R3 → ℝ) (u v : Hs s) : ℝ :=
  u.fracDirichletForm v + ∫ x : R3, V x * (u.toLp x * v.toLp x)

/-- Definitional formula for `formBilin`. -/
theorem formBilin_def (s : ℝ) (V : R3 → ℝ) (u v : Hs s) :
    formBilin s V u v = u.fracDirichletForm v + ∫ x : R3, V x * (u.toLp x * v.toLp x) := rfl

private lemma ae_abs_le_eLpNorm_top {V : R3 → ℝ} (hV : MemLp V ⊤ volume) :
    ∀ᵐ x ∂volume, |V x| ≤ (eLpNorm V ⊤ volume).toReal := by
  have hlt : eLpNorm V ⊤ volume < ⊤ := hV.eLpNorm_lt_top
  rw [eLpNorm_exponent_top] at hlt ⊢
  · filter_upwards [ae_le_eLpNormEssSup (f := V) (μ := volume)] with x hx
    simpa [Real.norm_eq_abs] using ENNReal.toReal_mono hlt.ne hx
  · exact hV.aestronglyMeasurable
  · exact hV.aestronglyMeasurable

private theorem integrable_pot_mul {s : ℝ} {V : R3 → ℝ} (hV : MemLp V ⊤ volume)
    (u v : Hs s) : Integrable (fun x : R3 ↦ V x * (u.toLp x * v.toLp x)) volume := by
  have huv : Integrable (fun x : R3 ↦ u.toLp x * v.toLp x) volume :=
    (Lp.memLp u.toLp).integrable_mul (Lp.memLp v.toLp)
  exact huv.bdd_mul hV.aestronglyMeasurable (ae_abs_le_eLpNorm_top hV)

private theorem abs_integral_pot_mul_le {s : ℝ} {V : R3 → ℝ} (hV : MemLp V ⊤ volume)
    (u v : Hs s) :
    |∫ x : R3, V x * (u.toLp x * v.toLp x)| ≤
      (eLpNorm V ⊤ volume).toReal * ‖u‖ * ‖v‖ := by
  set M := (eLpNorm V ⊤ volume).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have h1 : |∫ x : R3, V x * (u.toLp x * v.toLp x)| ≤
      ∫ x : R3, M * (|u.toLp x| * |v.toLp x|) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_ae (integrable_pot_mul hV u v).norm
        (((Lp.memLp u.toLp).abs.integrable_mul (Lp.memLp v.toLp).abs).const_mul M) ?_)
    filter_upwards [ae_abs_le_eLpNorm_top hV] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right hx (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have h2 : ∫ x : R3, |u.toLp x| * |v.toLp x| ≤ ‖u.toLp‖ * ‖v.toLp‖ := by
    let uAbs : Lp ℝ 2 volume := (Lp.memLp u.toLp).norm.toLp _
    let vAbs : Lp ℝ 2 volume := (Lp.memLp v.toLp).norm.toLp _
    have heq_abs : ⟪uAbs, vAbs⟫_ℝ = ∫ x : R3, |u.toLp x| * |v.toLp x| := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(Lp.memLp u.toLp).norm.coeFn_toLp,
        (Lp.memLp v.toLp).norm.coeFn_toLp] with x hux hvx
      dsimp only [uAbs, vAbs]
      rw [hux, hvx]
      simp [Real.norm_eq_abs, mul_comm]
    have hu_norm : ‖uAbs‖ = ‖u.toLp‖ := by
      dsimp only [uAbs]
      rw [Lp.norm_toLp, eLpNorm_norm, ← Lp.norm_def]
      exact Lp.aestronglyMeasurable _
    have hv_norm : ‖vAbs‖ = ‖v.toLp‖ := by
      dsimp only [vAbs]
      rw [Lp.norm_toLp, eLpNorm_norm, ← Lp.norm_def]
      exact Lp.aestronglyMeasurable _
    rw [← heq_abs, ← hu_norm, ← hv_norm]
    exact real_inner_le_norm uAbs vAbs
  calc |∫ x : R3, V x * (u.toLp x * v.toLp x)|
      ≤ M * ∫ x : R3, |u.toLp x| * |v.toLp x| := by rwa [integral_const_mul] at h1
    _ ≤ M * (‖u.toLp‖ * ‖v.toLp‖) := mul_le_mul_of_nonneg_left h2 hM_nn
    _ ≤ M * (‖u‖ * ‖v‖) := mul_le_mul_of_nonneg_left
        (mul_le_mul (PaperLib.RealFracSobolev.norm_toLp_le u)
          (PaperLib.RealFracSobolev.norm_toLp_le v) (norm_nonneg _) (norm_nonneg _)) hM_nn
    _ = M * ‖u‖ * ‖v‖ := by ring

private def formBilinMap {s : ℝ} {V : R3 → ℝ} (hV : MemLp V ⊤ volume) :
    Hs s →L[ℝ] Hs s →L[ℝ] ℝ := by
  refine LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ formBilin s V u v
          map_add' := fun v₁ v₂ ↦ by
            simp only [formBilin_def, PaperLib.RealFracSobolev.fracDirichletForm_add_right]
            have hadd : ∀ᵐ x ∂volume, V x * (u.toLp x * (v₁ + v₂).toLp x) =
                V x * (u.toLp x * v₁.toLp x) + V x * (u.toLp x * v₂.toLp x) := by
              filter_upwards [Lp.coeFn_add v₁.toLp v₂.toLp] with x hx
              simp only [PaperLib.RealFracSobolev.toLp_add, hx, Pi.add_apply]; ring
            rw [integral_congr_ae hadd,
              integral_add (integrable_pot_mul hV u v₁) (integrable_pot_mul hV u v₂)]
            ring
          map_smul' := fun c v ↦ by
            simp only [formBilin_def, PaperLib.RealFracSobolev.fracDirichletForm_smul_right,
              RingHom.id_apply, smul_eq_mul]
            have hsmul : ∀ᵐ x ∂volume, V x * (u.toLp x * (c • v).toLp x) =
                c * (V x * (u.toLp x * v.toLp x)) := by
              filter_upwards [Lp.coeFn_smul c v.toLp] with x hx
              simp only [PaperLib.RealFracSobolev.toLp_smul, hx, Pi.smul_apply, smul_eq_mul]; ring
            rw [integral_congr_ae hsmul, integral_const_mul]; ring }
      map_add' := fun u₁ u₂ ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, formBilin_def,
          PaperLib.RealFracSobolev.fracDirichletForm_add_left]
        have hadd : ∀ᵐ x ∂volume, V x * ((u₁ + u₂).toLp x * v.toLp x) =
            V x * (u₁.toLp x * v.toLp x) + V x * (u₂.toLp x * v.toLp x) := by
          filter_upwards [Lp.coeFn_add u₁.toLp u₂.toLp] with x hx
          simp only [PaperLib.RealFracSobolev.toLp_add, hx, Pi.add_apply]; ring
        rw [integral_congr_ae hadd,
          integral_add (integrable_pot_mul hV u₁ v) (integrable_pot_mul hV u₂ v)]
        ring
      map_smul' := fun c u ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          smul_eq_mul, formBilin_def, PaperLib.RealFracSobolev.fracDirichletForm_smul_left]
        have hsmul : ∀ᵐ x ∂volume, V x * ((c • u).toLp x * v.toLp x) =
            c * (V x * (u.toLp x * v.toLp x)) := by
          filter_upwards [Lp.coeFn_smul c u.toLp] with x hx
          simp only [PaperLib.RealFracSobolev.toLp_smul, hx, Pi.smul_apply, smul_eq_mul]; ring
        rw [integral_congr_ae hsmul, integral_const_mul]; ring }
    (1 + (eLpNorm V ⊤ volume).toReal) fun u v ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, formBilin_def]
      have hd : |u.fracDirichletForm v| ≤ ‖u‖ * ‖v‖ := by
        rw [PaperLib.RealFracSobolev.fracDirichletForm_def]
        calc |RCLike.re ⟪u.weightedFourier, v.weightedFourier⟫_ℂ|
            ≤ ‖u.weightedFourier‖ * ‖v.weightedFourier‖ :=
              (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
          _ ≤ ‖u‖ * ‖v‖ := mul_le_mul (PaperLib.RealFracSobolev.norm_weightedFourier_le u)
              (PaperLib.RealFracSobolev.norm_weightedFourier_le v) (norm_nonneg _) (norm_nonneg _)
      calc |u.fracDirichletForm v + ∫ x : R3, V x * (u.toLp x * v.toLp x)|
          ≤ |u.fracDirichletForm v| + |∫ x : R3, V x * (u.toLp x * v.toLp x)| := abs_add_le _ _
        _ ≤ ‖u‖ * ‖v‖ + (eLpNorm V ⊤ volume).toReal * ‖u‖ * ‖v‖ :=
            add_le_add hd (abs_integral_pot_mul_le hV u v)
        _ = (1 + (eLpNorm V ⊤ volume).toReal) * ‖u‖ * ‖v‖ := by ring

/-- The bounded self-adjoint Riesz operator `formOperator s V : Hs s →L[ℝ] Hs s` representing
`formBilin s V` when `V ∈ L^∞(ℝ³)` (defaulting to `0` otherwise). -/
@[nolint defsWithUnderscore]
def formOperator (s : ℝ) (V : R3 → ℝ) : Hs s →L[ℝ] Hs s := by
  classical
  exact if hV : MemLp V ⊤ volume then
    ((InnerProductSpace.toDual ℝ (Hs s)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
      (formBilinMap hV)
  else 0

theorem inner_formOperator {s : ℝ} {V : R3 → ℝ} (hV : MemLp V ⊤ volume) (u v : Hs s) :
    ⟪formOperator s V u, v⟫_ℝ = formBilin s V u v := by
  classical
  simp only [formOperator, hV, ↓reduceDIte, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    InnerProductSpace.toDual_symm_apply]
  rfl

theorem isSelfAdjoint_formOperator (s : ℝ) (V : R3 → ℝ) :
    IsSelfAdjoint (formOperator s V) := by
  classical
  by_cases hV : MemLp V ⊤ volume
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    change ⟪formOperator s V u, v⟫_ℝ = ⟪u, formOperator s V v⟫_ℝ
    conv_rhs => rw [real_inner_comm]
    rw [inner_formOperator hV u v, inner_formOperator hV v u, formBilin_def, formBilin_def,
      PaperLib.RealFracSobolev.fracDirichletForm_symm]
    congr 1
    refine integral_congr_ae (.of_forall fun x ↦ by ring)
  · simp [formOperator, hV]

/-- Assumption `(H₁)`: `V ∈ C⁰(ℝ³) ∩ L^∞(ℝ³)` and `0` lies in a spectral gap of `(-Δ)^s + V`,
formulated equivalently as `0 ∉ spectrum ℝ (formOperator s V)`. -/
@[expose, nolint defsWithUnderscore]
def HasSpectralGapPotential (s : ℝ) (V : R3 → ℝ) : Prop :=
  HasPotentialBounds V ∧ (0 : ℝ) ∉ spectrum ℝ (formOperator s V)

/-- Definitional unfolding of `HasSpectralGapPotential`. -/
theorem hasSpectralGapPotential_def (s : ℝ) (V : R3 → ℝ) :
    HasSpectralGapPotential s V ↔
      HasPotentialBounds V ∧ (0 : ℝ) ∉ spectrum ℝ (formOperator s V) := Iff.rfl

end FormOperator

/-! ### Continuous Functional Calculus & Spectral Splitting `X = Y ⊕ Z` -/

section SpectralCalculus

private lemma continuousOn_negIndFn {S : Set ℝ} (h0 : (0 : ℝ) ∉ S) :
    ContinuousOn (Set.indicator (Iio (0 : ℝ)) (fun _ ↦ (1 : ℝ))) S := by
  have heq : EqOn (Set.indicator (Iio (0 : ℝ)) (fun _ ↦ (1 : ℝ)))
      (fun t : ℝ ↦ if t < 0 then 1 else 0) S := by
    intro t _; simp [Set.indicator]
  have hcont : ContinuousOn (fun t : ℝ ↦ if t < 0 then (1 : ℝ) else 0) S := by
    intro t ht
    have hne : t ≠ 0 := fun h ↦ h0 (h ▸ ht)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hnhds : S ∩ Iio (0 : ℝ) ∈ 𝓝[S] t :=
        inter_mem_nhdsWithin S (Iio_mem_nhds hlt)
      refine ContinuousWithinAt.congr_of_eventuallyEq
        (continuousWithinAt_const (x := t) (s := S) (b := (1 : ℝ))) ?_ (by simp [hlt])
      rw [eventuallyEq_iff_exists_mem]
      exact ⟨S ∩ Iio (0 : ℝ), hnhds, fun y hy ↦ by simp [Set.mem_Iio.mp hy.2]⟩
    · have hnhds : S ∩ Ioi (0 : ℝ) ∈ 𝓝[S] t :=
        inter_mem_nhdsWithin S (Ioi_mem_nhds hgt)
      refine ContinuousWithinAt.congr_of_eventuallyEq
        (continuousWithinAt_const (x := t) (s := S) (b := (0 : ℝ))) ?_
        (by simp [not_lt.mpr hgt.le])
      rw [eventuallyEq_iff_exists_mem]
      exact ⟨S ∩ Ioi (0 : ℝ), hnhds, fun y hy ↦ by
        simp [not_lt.mpr (Set.mem_Ioi.mp hy.2).le]⟩
  exact hcont.congr heq

private lemma continuousOn_posIndFn {S : Set ℝ} (h0 : (0 : ℝ) ∉ S) :
    ContinuousOn (Set.indicator (Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ))) S := by
  have heq : EqOn (Set.indicator (Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ)))
      (fun t : ℝ ↦ 1 - Set.indicator (Iio (0 : ℝ)) (fun _ ↦ (1 : ℝ)) t) S := by
    intro t ht
    have hne : t ≠ 0 := fun h ↦ h0 (h ▸ ht)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp [Set.indicator, hlt, not_lt.mpr hlt.le]
    · simp [Set.indicator, hgt, not_lt.mpr hgt.le]
  exact (continuousOn_const.sub (continuousOn_negIndFn h0)).congr heq

/-- Negative spectral projection `P : Hs s →L[ℝ] Hs s` onto `Y = ℰ(0^-) X`. -/
@[expose, nolint defsWithUnderscore]
def negProj (s : ℝ) (V : R3 → ℝ) : Hs s →L[ℝ] Hs s :=
  cfc (Set.indicator (Iio (0 : ℝ)) (fun _ ↦ (1 : ℝ))) (formOperator s V)

/-- Positive spectral projection `Q : Hs s →L[ℝ] Hs s` onto `Z = [id - ℰ(0)] X`. -/
@[expose, nolint defsWithUnderscore]
def posProj (s : ℝ) (V : R3 → ℝ) : Hs s →L[ℝ] Hs s :=
  cfc (Set.indicator (Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ))) (formOperator s V)

/-- Modulus operator `|L| : Hs s →L[ℝ] Hs s` via the continuous functional calculus. -/
@[expose, nolint defsWithUnderscore]
def absFormOperator (s : ℝ) (V : R3 → ℝ) : Hs s →L[ℝ] Hs s :=
  cfc (fun t : ℝ ↦ |t|) (formOperator s V)

/-- Square-root operator `|L|^{1/2} : Hs s →L[ℝ] Hs s` via the continuous functional calculus. -/
@[expose, nolint defsWithUnderscore]
def sqrtAbsFormOperator (s : ℝ) (V : R3 → ℝ) : Hs s →L[ℝ] Hs s :=
  cfc (fun t : ℝ ↦ Real.sqrt |t|) (formOperator s V)

/-- The spectral inner product `(u, v)_X = (|L|^{1/2} u, |L|^{1/2} v)` on `Hs s`. -/
@[expose, nolint defsWithUnderscore]
def specInner (s : ℝ) (V : R3 → ℝ) (u v : Hs s) : ℝ :=
  ⟪sqrtAbsFormOperator s V u, sqrtAbsFormOperator s V v⟫_ℝ

/-- The spectral norm `‖u‖_X = ‖|L|^{1/2} u‖` on `Hs s`. -/
@[expose, nolint defsWithUnderscore]
def specNorm (s : ℝ) (V : R3 → ℝ) (u : Hs s) : ℝ :=
  ‖sqrtAbsFormOperator s V u‖

theorem specNorm_def (s : ℝ) (V : R3 → ℝ) (u : Hs s) :
    specNorm s V u = ‖sqrtAbsFormOperator s V u‖ := rfl

@[simp]
theorem specInner_self (s : ℝ) (V : R3 → ℝ) (u : Hs s) :
    specInner s V u u = specNorm s V u ^ 2 := by
  rw [specInner, specNorm, real_inner_self_eq_norm_sq]

@[simp]
theorem specNorm_nonneg (s : ℝ) (V : R3 → ℝ) (u : Hs s) :
    0 ≤ specNorm s V u := norm_nonneg _

@[simp]
theorem specNorm_zero (s : ℝ) (V : R3 → ℝ) :
    specNorm s V 0 = 0 := by simp [specNorm]

@[simp]
theorem specNorm_neg (s : ℝ) (V : R3 → ℝ) (u : Hs s) :
    specNorm s V (-u) = specNorm s V u := by simp [specNorm]

@[simp]
theorem specNorm_smul (s : ℝ) (V : R3 → ℝ) (c : ℝ) (u : Hs s) :
    specNorm s V (c • u) = |c| * specNorm s V u := by
  simp [specNorm, norm_smul, Real.norm_eq_abs]

theorem specNorm_add_le (s : ℝ) (V : R3 → ℝ) (u v : Hs s) :
    specNorm s V (u + v) ≤ specNorm s V u + specNorm s V v := by
  simpa only [specNorm, map_add] using
    norm_add_le (sqrtAbsFormOperator s V u) (sqrtAbsFormOperator s V v)

theorem specNorm_sub_le (s : ℝ) (V : R3 → ℝ) (u v : Hs s) :
    specNorm s V (u - v) ≤ specNorm s V u + specNorm s V v := by
  simpa only [specNorm, map_sub] using
    norm_sub_le (sqrtAbsFormOperator s V u) (sqrtAbsFormOperator s V v)

theorem specInner_comm (s : ℝ) (V : R3 → ℝ) (u v : Hs s) :
    specInner s V u v = specInner s V v u :=
  real_inner_comm _ _

theorem specInner_add_left (s : ℝ) (V : R3 → ℝ) (u₁ u₂ v : Hs s) :
    specInner s V (u₁ + u₂) v = specInner s V u₁ v + specInner s V u₂ v := by
  simp [specInner, inner_add_left]

theorem specInner_add_right (s : ℝ) (V : R3 → ℝ) (u v₁ v₂ : Hs s) :
    specInner s V u (v₁ + v₂) = specInner s V u v₁ + specInner s V u v₂ := by
  simp [specInner, inner_add_right]

theorem specInner_smul_left (s : ℝ) (V : R3 → ℝ) (c : ℝ) (u v : Hs s) :
    specInner s V (c • u) v = c * specInner s V u v := by
  simp [specInner, inner_smul_left]

theorem specInner_smul_right (s : ℝ) (V : R3 → ℝ) (c : ℝ) (u v : Hs s) :
    specInner s V u (c • v) = c * specInner s V u v := by
  simp [specInner, inner_smul_right]

theorem abs_specInner_le (s : ℝ) (V : R3 → ℝ) (u v : Hs s) :
    |specInner s V u v| ≤ specNorm s V u * specNorm s V v :=
  abs_real_inner_le_norm _ _

theorem negProj_add_posProj {s : ℝ} {V : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (u : Hs s) : negProj s V u + posProj s V u = u := by
  have ha := isSelfAdjoint_formOperator s V
  have h1 := continuousOn_negIndFn hV.2
  have h2 := continuousOn_posIndFn hV.2
  have hsum : negProj s V + posProj s V = 1 := by
    rw [negProj, posProj, ← cfc_add (hf := h1) (hg := h2)]
    have heq : EqOn (fun t ↦ Set.indicator (Iio (0 : ℝ)) (fun _ ↦ (1 : ℝ)) t +
        Set.indicator (Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ)) t) (1 : ℝ → ℝ)
        (spectrum ℝ (formOperator s V)) := by
      intro t ht
      have hne : t ≠ 0 := fun h ↦ hV.2 (h ▸ ht)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [Set.indicator, hlt, not_lt.mpr hlt.le]
      · simp [Set.indicator, hgt, not_lt.mpr hgt.le]
    rw [cfc_congr heq, cfc_one ℝ (formOperator s V) ha]
  simpa using DFunLike.congr_fun hsum u

theorem negProj_negProj {s : ℝ} {V : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (u : Hs s) : negProj s V (negProj s V u) = negProj s V u := by
  have h1 := continuousOn_negIndFn hV.2
  have hidem : negProj s V * negProj s V = negProj s V := by
    rw [negProj, ← cfc_mul (hf := h1) (hg := h1)]
    refine cfc_congr fun t _ ↦ ?_
    by_cases ht : t < 0 <;> simp [Set.indicator, ht]
  simpa using DFunLike.congr_fun hidem u

theorem posProj_posProj {s : ℝ} {V : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (u : Hs s) : posProj s V (posProj s V u) = posProj s V u := by
  have h2 := continuousOn_posIndFn hV.2
  have hidem : posProj s V * posProj s V = posProj s V := by
    rw [posProj, ← cfc_mul (hf := h2) (hg := h2)]
    refine cfc_congr fun t _ ↦ ?_
    by_cases ht : 0 < t <;> simp [Set.indicator, ht]
  simpa using DFunLike.congr_fun hidem u

theorem negProj_posProj {s : ℝ} {V : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (u : Hs s) : negProj s V (posProj s V u) = 0 := by
  have h1 := continuousOn_negIndFn hV.2
  have h2 := continuousOn_posIndFn hV.2
  have horth : negProj s V * posProj s V = 0 := by
    rw [negProj, posProj, ← cfc_mul (hf := h1) (hg := h2)]
    have hzero : EqOn (fun t ↦ Set.indicator (Iio (0 : ℝ)) (fun _ ↦ (1 : ℝ)) t *
        Set.indicator (Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ)) t) (0 : ℝ → ℝ)
        (spectrum ℝ (formOperator s V)) := by
      intro t _
      by_cases ht : t < 0
      · simp [Set.indicator, ht, not_lt.mpr ht.le]
      · simp [Set.indicator, ht]
    rw [cfc_congr hzero, cfc_zero ℝ (formOperator s V)]
  simpa using DFunLike.congr_fun horth u

theorem posProj_negProj {s : ℝ} {V : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (u : Hs s) : posProj s V (negProj s V u) = 0 := by
  have h1 := continuousOn_negIndFn hV.2
  have h2 := continuousOn_posIndFn hV.2
  have horth : posProj s V * negProj s V = 0 := by
    rw [posProj, negProj, ← cfc_mul (hf := h2) (hg := h1)]
    have hzero : EqOn (fun t ↦ Set.indicator (Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ)) t *
        Set.indicator (Iio (0 : ℝ)) (fun _ ↦ (1 : ℝ)) t) (0 : ℝ → ℝ)
        (spectrum ℝ (formOperator s V)) := by
      intro t _
      by_cases ht : 0 < t
      · simp [Set.indicator, ht, not_lt.mpr ht.le]
      · simp [Set.indicator, ht]
    rw [cfc_congr hzero, cfc_zero ℝ (formOperator s V)]
  simpa using DFunLike.congr_fun horth u

theorem specInner_negProj_posProj {s : ℝ} {V : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (u v : Hs s) : specInner s V (negProj s V u) (posProj s V v) = 0 := by
  have hneg_sa : IsSelfAdjoint (negProj s V) :=
    cfc_predicate _ (formOperator s V)
  have hcomm1 : Commute (sqrtAbsFormOperator s V) (negProj s V) :=
    cfc_commute_cfc _ _ (formOperator s V)
  have hcomm2 : Commute (sqrtAbsFormOperator s V) (posProj s V) :=
    cfc_commute_cfc _ _ (formOperator s V)
  have hc1 : sqrtAbsFormOperator s V (negProj s V u) =
      negProj s V (sqrtAbsFormOperator s V u) :=
    DFunLike.congr_fun hcomm1 u
  have hc2 : sqrtAbsFormOperator s V (posProj s V v) =
      posProj s V (sqrtAbsFormOperator s V v) :=
    DFunLike.congr_fun hcomm2 v
  rw [specInner, hc1, hc2]
  have hadj : ⟪negProj s V (sqrtAbsFormOperator s V u),
      posProj s V (sqrtAbsFormOperator s V v)⟫_ℝ =
      ⟪sqrtAbsFormOperator s V u, negProj s V (posProj s V (sqrtAbsFormOperator s V v))⟫_ℝ := by
    simpa using (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hneg_sa)
      (sqrtAbsFormOperator s V u) (posProj s V (sqrtAbsFormOperator s V v))
  rw [hadj, negProj_posProj hV, inner_zero_right]

theorem specNorm_sq_eq_specNorm_negProj_add_posProj {s : ℝ} {V : R3 → ℝ}
    (hV : HasSpectralGapPotential s V) (u : Hs s) :
    specNorm s V u ^ 2 =
      specNorm s V (negProj s V u) ^ 2 + specNorm s V (posProj s V u) ^ 2 := by
  rw [← specInner_self]
  conv_lhs => rw [← negProj_add_posProj hV u]
  rw [specInner_add_left, specInner_add_right, specInner_add_right, specInner_negProj_posProj hV,
    specInner_comm s V (posProj s V u) (negProj s V u), specInner_negProj_posProj hV,
    specInner_self, specInner_self]
  ring

private theorem inner_sqrtAbs_eq_inner_abs (s : ℝ) (V : R3 → ℝ) (u v : Hs s) :
    ⟪sqrtAbsFormOperator s V u, sqrtAbsFormOperator s V v⟫_ℝ =
      ⟪absFormOperator s V u, v⟫_ℝ := by
  have hsqrt_sa : IsSelfAdjoint (sqrtAbsFormOperator s V) :=
    cfc_predicate (fun t : ℝ ↦ Real.sqrt |t|) (formOperator s V)
  have hsq : sqrtAbsFormOperator s V * sqrtAbsFormOperator s V = absFormOperator s V := by
    rw [sqrtAbsFormOperator, absFormOperator,
      ← cfc_mul (hf := by fun_prop) (hg := by fun_prop)]
    refine cfc_congr fun t _ ↦ ?_
    exact Real.mul_self_sqrt (abs_nonneg t)
  have hadj : ⟪sqrtAbsFormOperator s V u, sqrtAbsFormOperator s V v⟫_ℝ =
      ⟪sqrtAbsFormOperator s V (sqrtAbsFormOperator s V u), v⟫_ℝ := by
    simpa using ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsqrt_sa)
      (sqrtAbsFormOperator s V u) v).symm
  rw [hadj, ← mul_apply_eq_comp, hsq]

private theorem absFormOperator_eq_sub {s : ℝ} {V : R3 → ℝ} (hV : HasSpectralGapPotential s V) :
    absFormOperator s V =
      formOperator s V * posProj s V - formOperator s V * negProj s V := by
  have ha := isSelfAdjoint_formOperator s V
  have h1 := continuousOn_negIndFn hV.2
  have h2 := continuousOn_posIndFn hV.2
  have hpos : formOperator s V * posProj s V =
      cfc (fun t : ℝ ↦ t * Set.indicator (Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ)) t)
        (formOperator s V) := by
    conv_lhs => rw [← cfc_id ℝ (formOperator s V) ha]
    rw [posProj, ← cfc_mul (hf := continuousOn_id) (hg := h2)]
    exact cfc_congr fun _ _ ↦ rfl
  have hneg : formOperator s V * negProj s V =
      cfc (fun t : ℝ ↦ t * Set.indicator (Iio (0 : ℝ)) (fun _ ↦ (1 : ℝ)) t)
        (formOperator s V) := by
    conv_lhs => rw [← cfc_id ℝ (formOperator s V) ha]
    rw [negProj, ← cfc_mul (hf := continuousOn_id) (hg := h1)]
    exact cfc_congr fun _ _ ↦ rfl
  rw [absFormOperator, hpos, hneg]
  have hsub :
      cfc (fun t : ℝ ↦ t * Set.indicator (Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ)) t)
        (formOperator s V) -
      cfc (fun t : ℝ ↦ t * Set.indicator (Iio (0 : ℝ)) (fun _ ↦ (1 : ℝ)) t)
        (formOperator s V) =
      cfc (fun t : ℝ ↦
        t * Set.indicator (Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ)) t -
        t * Set.indicator (Iio (0 : ℝ)) (fun _ ↦ (1 : ℝ)) t) (formOperator s V) := by
    rw [← cfc_sub
      (f := fun t : ℝ ↦ t * Set.indicator (Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ)) t)
      (g := fun t : ℝ ↦ t * Set.indicator (Iio (0 : ℝ)) (fun _ ↦ (1 : ℝ)) t)
      (hf := continuousOn_id.mul h2) (hg := continuousOn_id.mul h1)]
  rw [hsub]
  refine cfc_congr fun t ht ↦ ?_
  have hne : t ≠ 0 := fun h ↦ hV.2 (h ▸ ht)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp [Set.indicator, hlt, not_lt.mpr hlt.le, abs_of_neg hlt]
  · simp [Set.indicator, hgt, not_lt.mpr hgt.le, abs_of_pos hgt]

/-- Eq. (7): for every `u ∈ H^s(ℝ³)`,
`∫ [|(-Δ)^{s/2} u|² + V(x)|u|²] dx = ‖Qu‖_X² - ‖Pu‖_X²`. -/
theorem formBilin_self_eq_specNorm_sq_sub {s : ℝ} {V : R3 → ℝ}
    (hV : HasSpectralGapPotential s V) (u : Hs s) :
    formBilin s V u u =
      specNorm s V (posProj s V u) ^ 2 - specNorm s V (negProj s V u) ^ 2 := by
  have ha := isSelfAdjoint_formOperator s V
  have hasym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp ha
  have hneg_sa : IsSelfAdjoint (negProj s V) :=
    cfc_predicate _ (formOperator s V)
  have hQ : specNorm s V (posProj s V u) ^ 2 =
      ⟪formOperator s V (posProj s V u), posProj s V u⟫_ℝ := by
    rw [← specInner_self, specInner, inner_sqrtAbs_eq_inner_abs, absFormOperator_eq_sub hV]
    simp [posProj_posProj hV, negProj_posProj hV]
  have hP : specNorm s V (negProj s V u) ^ 2 =
      -⟪formOperator s V (negProj s V u), negProj s V u⟫_ℝ := by
    rw [← specInner_self, specInner, inner_sqrtAbs_eq_inner_abs, absFormOperator_eq_sub hV]
    simp [posProj_negProj hV, negProj_negProj hV]
  have horth : ⟪formOperator s V (negProj s V u), posProj s V u⟫_ℝ = 0 := by
    have hcomm : Commute (formOperator s V) (negProj s V) := by
      have hc := cfc_commute_cfc id
        (Set.indicator (Iio (0 : ℝ)) (fun _ ↦ (1 : ℝ))) (formOperator s V)
      rwa [cfc_id ℝ (formOperator s V) ha] at hc
    have h1 : formOperator s V (negProj s V u) = negProj s V (formOperator s V u) := by
      simpa [mul_apply_eq_comp] using DFunLike.congr_fun hcomm u
    have hadj : ⟪negProj s V (formOperator s V u), posProj s V u⟫_ℝ =
        ⟪formOperator s V u, negProj s V (posProj s V u)⟫_ℝ := by
      simpa using (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hneg_sa)
        (formOperator s V u) (posProj s V u)
    rw [h1, hadj, negProj_posProj hV, inner_zero_right]
  have horth' : ⟪formOperator s V (posProj s V u), negProj s V u⟫_ℝ = 0 := by
    have hs : ⟪formOperator s V (posProj s V u), negProj s V u⟫_ℝ =
        ⟪posProj s V u, formOperator s V (negProj s V u)⟫_ℝ := by
      simpa using hasym (posProj s V u) (negProj s V u)
    rw [hs, real_inner_comm, horth]
  rw [hQ, hP, sub_neg_eq_add, ← inner_formOperator hV.1.2]
  conv_lhs => rw [← negProj_add_posProj hV u]
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, horth, horth']
  ring

/-- Two-sided equivalence between the spectral norm `‖u‖_X` and the standard `H^s(ℝ³)` norm. -/
theorem exists_specNorm_equiv {s : ℝ} {V : R3 → ℝ} (hV : HasSpectralGapPotential s V) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ u : Hs s,
      c₁ * ‖u‖ ≤ specNorm s V u ∧ specNorm s V u ≤ c₂ * ‖u‖ := by
  let invSqrt : Hs s →L[ℝ] Hs s :=
    cfc (fun t : ℝ ↦ (Real.sqrt |t|)⁻¹) (formOperator s V)
  have hcont_inv :
      ContinuousOn (fun t : ℝ ↦ (Real.sqrt |t|)⁻¹) (spectrum ℝ (formOperator s V)) := by
    refine ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ ?_
    have hne : t ≠ 0 := fun h ↦ hV.2 (h ▸ ht)
    exact (Real.sqrt_pos.mpr (abs_pos.mpr hne)).ne'
  have hleft : invSqrt * sqrtAbsFormOperator s V = 1 := by
    have ha := isSelfAdjoint_formOperator s V
    rw [show invSqrt = cfc (fun t : ℝ ↦ (Real.sqrt |t|)⁻¹) (formOperator s V) from rfl,
      sqrtAbsFormOperator, ← cfc_mul (hf := hcont_inv) (hg := by fun_prop)]
    have heq : EqOn (fun t : ℝ ↦ (Real.sqrt |t|)⁻¹ * Real.sqrt |t|) (1 : ℝ → ℝ)
        (spectrum ℝ (formOperator s V)) := by
      intro t ht
      have hne : t ≠ 0 := fun h ↦ hV.2 (h ▸ ht)
      exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (abs_pos.mpr hne)).ne'
    rw [cfc_congr heq, cfc_one ℝ (formOperator s V) ha]
  refine ⟨(‖invSqrt‖ + 1)⁻¹, ‖sqrtAbsFormOperator s V‖ + 1,
    by positivity, by positivity, fun u ↦ ?_⟩
  refine ⟨?_, ?_⟩
  · have hu : u = invSqrt (sqrtAbsFormOperator s V u) := by
      simpa using (DFunLike.congr_fun hleft u).symm
    have hle : ‖u‖ ≤ (‖invSqrt‖ + 1) * specNorm s V u := by
      calc ‖u‖ = ‖invSqrt (sqrtAbsFormOperator s V u)‖ := congrArg norm hu
        _ ≤ ‖invSqrt‖ * specNorm s V u := invSqrt.le_opNorm _
        _ ≤ (‖invSqrt‖ + 1) * specNorm s V u :=
            mul_le_mul_of_nonneg_right (by linarith) (specNorm_nonneg s V u)
    rw [inv_mul_le_iff₀ (by positivity)]
    exact hle
  · calc specNorm s V u ≤ ‖sqrtAbsFormOperator s V‖ * ‖u‖ :=
          (sqrtAbsFormOperator s V).le_opNorm u
      _ ≤ (‖sqrtAbsFormOperator s V‖ + 1) * ‖u‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg u)

/-- Sobolev embedding Eq. (8): for `3/4 < s < 1` and `p ∈ [2, 2^*_s]`, there exists
`S_p > 0` such that `‖u‖_{L^p(ℝ³)} ≤ S_p ‖u‖_X`. -/
theorem exists_eLpNorm_le_mul_specNorm {s : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {V : R3 → ℝ} (hV : HasSpectralGapPotential s V) {p : ℝ} (hp₂ : 2 ≤ p)
    (hps : p ≤ critExp s) :
    ∃ S_p : ℝ, 0 < S_p ∧ ∀ u : Hs s,
      (eLpNorm u.toLp (ENNReal.ofReal p) volume).toReal ≤ S_p * specNorm s V u := by
  have hs_pos : 0 < s := by linarith
  have hN : 2 * s < Module.finrank ℝ R3 := by
    rw [finrank_euclideanSpace_fin]; norm_num; linarith
  obtain ⟨C, hC_pos, hC⟩ :=
    PaperLib.RealFracSobolev.exists_eLpNorm_le_mul_norm (E := R3) hs_pos hN hp₂ hps
  obtain ⟨c₁, _, hc₁_pos, _, hc_equiv⟩ := exists_specNorm_equiv hV
  refine ⟨C / c₁, div_pos hC_pos hc₁_pos, fun u ↦ ?_⟩
  have h1 : (eLpNorm u.toLp (ENNReal.ofReal p) volume).toReal ≤ C * ‖u‖ := by
    have h1' := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (hC u)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_pos.le,
      ENNReal.toReal_ofReal (norm_nonneg u)] at h1'
  have h2 : ‖u‖ ≤ specNorm s V u / c₁ := (le_div_iff₀' hc₁_pos).mpr (hc_equiv u).1
  calc (eLpNorm u.toLp (ENNReal.ofReal p) volume).toReal
      ≤ C * ‖u‖ := h1
    _ ≤ C * (specNorm s V u / c₁) := mul_le_mul_of_nonneg_left h2 hC_pos.le
    _ = (C / c₁) * specNorm s V u := by ring

/-- Bessel space embedding Eq. (9): for `0 ≤ t`,
`‖u‖_{L²(ℝ³)} ≤ ‖u‖_{L^{t,2}(ℝ³)}`. -/
theorem eLpNorm_two_le_besselNorm {t : ℝ} (ht : 0 ≤ t) (u : Lt2 t) :
    (eLpNorm u.toLp 2 volume).toReal ≤ besselNorm u := by
  have hinc := BesselPotentialSpace.norm_inclusion_apply_le ht (besselRescale u).toBessel
  have h0_toLp : (BesselPotentialSpace.inclusion ht (besselRescale u).toBessel).toLp =
      Complex.ofRealCLM.compLp (besselRescale u).toLp := by
    have hd := (BesselPotentialSpace.inclusion ht (besselRescale u).toBessel).bessel_toDistr_eq_toLp
    rw [TemperedDistribution.besselPotential_zero, ContinuousLinearMap.id_apply,
      BesselPotentialSpace.toDistr_inclusion,
      PaperLib.RealFracSobolev.toDistr_toBessel] at hd
    exact LinearMap.ker_eq_bot.mp
      (Lp.ker_toTemperedDistributionCLM_eq_bot (E := R3) (F := ℂ) (μ := volume) (p := 2)) hd.symm
  have hnorm0 : ‖BesselPotentialSpace.inclusion ht (besselRescale u).toBessel‖ =
      (eLpNorm u.toLp 2 volume).toReal := by
    rw [← BesselPotentialSpace.norm_toLp_eq, h0_toLp, ← Lp.norm_def]
    have hnorm_eq : ‖Complex.ofRealCLM.compLp (besselRescale u).toLp‖ = ‖u.toLp‖ := by
      rw [← norm_besselRescaleLp u.toLp, ← besselRescale_toLp u, Lp.norm_def, Lp.norm_def]
      congr 1
      refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLp (besselRescale u).toLp] with x hx
      rw [hx, Complex.ofRealCLM_apply, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq, Lp.norm_def]
  rwa [hnorm0, ← besselNorm_def] at hinc

end SpectralCalculus

end Papers.arxiv_2402_12006
