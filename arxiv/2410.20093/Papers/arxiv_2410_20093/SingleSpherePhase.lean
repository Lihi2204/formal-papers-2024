module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Existence of a
   solution to the scattering problem for the ultrahyperbolic equation", arXiv:2410.20093 (v1),
   https://arxiv.org/abs/2410.20093. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20093.Defs

import PaperLib.MeasureTheory.Integral.SphereSlice
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Papers.arxiv_2410_20093.OscillatoryGaussian
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Single-Sphere Stationary Phase on Unit Spheres

Exact evaluation on `S^0` (`d = 1`) and northern/southern cap stationary-phase expansion on
`S^{d-1}` (`d ≥ 2`) with sharp `O(λ ^ (-(d + 1) / 2))` remainder, supporting Section 3 of Maxim N.
Demchenko, *Existence of a solution to the scattering problem for the ultrahyperbolic equation*,
`arXiv:2410.20093v1`.

## Main declarations

* `Papers.«arxiv-2410.20093».singleSphere_stationaryPhase`: sharp stationary-phase expansion on
  `S^{d-1}` (`d ≥ 1`, `λ ≥ 1`).

## Source correspondence

Section 3 (`\label{sec-asymp}`, `\label{rSS}`, `\label{crit-pts}`, `\label{int-local}`) of
`main.tex` (`arXiv:2410.20093v1`): single-sphere oscillatory
integral asymptotics at the antipodal critical points `±θ`.

## Formalization notes

None.
-/

public section

open Asymptotics Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Nat Real RealInnerProductSpace

local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)
local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "𝕊[" d "]" => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

namespace Papers.arxiv_2410_20093

private lemma toSphere_real_univ_pos (m : ℕ) :
    0 < (volume : Measure 𝔼[m + 1]).toSphere.real univ := by
  induction m with
  | zero => rw [MeasureTheory.toSphere_real_univ_fin_one]; norm_num
  | succ m ih =>
    rw [MeasureTheory.toSphere_real_univ_fin_succ]
    exact mul_pos (MeasureTheory.integral_cos_pow_neg_pi_div_two_pos m) ih

private lemma iteratedDeriv_succ_const (m : ℕ) (c : ℂ) (u : ℝ) :
    iteratedDeriv (m + 1) (fun _ : ℝ ↦ c) u = 0 := by
  induction m generalizing u with
  | zero => simp [deriv_const']
  | succ m ih => rw [iteratedDeriv_succ]; simp [funext ih, deriv_const']

private noncomputable def sphereIsoMap {d : ℕ} (R : 𝔼[d] ≃ₗᵢ[ℝ] 𝔼[d]) : 𝕊[d] ≃ₜ 𝕊[d] where
  toFun := Subtype.map R fun _ hx ↦ by simpa using hx
  invFun := Subtype.map R.symm fun _ hx ↦ by simpa using hx
  left_inv ζ := Subtype.ext (R.symm_apply_apply ζ)
  right_inv ζ := Subtype.ext (R.apply_symm_apply ζ)
  continuous_toFun := R.continuous.subtype_map _
  continuous_invFun := R.symm.continuous.subtype_map _

private lemma measurePreserving_sphereIsoMap {d : ℕ} (R : 𝔼[d] ≃ₗᵢ[ℝ] 𝔼[d]) :
    MeasurePreserving (sphereIsoMap R) (volume : Measure 𝔼[d]).toSphere
      (volume : Measure 𝔼[d]).toSphere :=
  ⟨(sphereIsoMap R).measurable,
    (R.map_toSphere volume).trans (congrArg Measure.toSphere R.measurePreserving.map_eq)⟩

private lemma integral_toSphere_comp_iso {d : ℕ} (R : 𝔼[d] ≃ₗᵢ[ℝ] 𝔼[d]) (f : 𝕊[d] → ℂ) :
    (∫ ζ : 𝕊[d], f (sphereIsoMap R ζ) ∂(volume : Measure 𝔼[d]).toSphere) =
      ∫ ζ : 𝕊[d], f ζ ∂(volume : Measure 𝔼[d]).toSphere :=
  (measurePreserving_sphereIsoMap R).integral_comp (sphereIsoMap R).measurableEmbedding f

private lemma integral_toSphere_fin_one (θ : 𝕊[1]) (f : 𝕊[1] → ℂ) :
    (∫ ζ : 𝕊[1], f ζ ∂(volume : Measure 𝔼[1]).toSphere) = f θ + f (-θ) := by
  have hθ_norm : ‖(θ : 𝔼[1])‖ = 1 := norm_eq_of_mem_sphere θ
  have hne : θ ≠ -θ := fun h ↦ by
    have hval : (θ : 𝔼[1]) = -(θ : 𝔼[1]) := congrArg Subtype.val h
    have h2 : ‖(2 : ℝ) • (θ : 𝔼[1])‖ = 0 := by
      rw [two_smul, ← sub_neg_eq_add, ← hval, sub_self, norm_zero]
    rw [norm_smul, hθ_norm, Real.norm_ofNat] at h2; norm_num at h2
  have huniv : (univ : Set 𝕊[1]) = {θ} ∪ {-θ} := by
    ext ζ; simp only [mem_univ, mem_union, mem_singleton_iff, true_iff]
    have hsq : (ζ : 𝔼[1]) 0 ^ 2 = (θ : 𝔼[1]) 0 ^ 2 := by
      have h1 := congrArg (· ^ 2) (norm_eq_of_mem_sphere ζ)
      have h2 := congrArg (· ^ 2) hθ_norm
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at h1 h2
      exact h1.trans h2.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h0 | h0
    · left; refine Subtype.ext ?_; ext i; fin_cases i; exact h0
    · right; refine Subtype.ext ?_; ext i; fin_cases i; exact h0
  let μ : Measure 𝕊[1] := (volume : Measure 𝔼[1]).toSphere
  have hneg_mp := measurePreserving_sphereIsoMap (LinearIsometryEquiv.neg ℝ (E := 𝔼[1]))
  have hneg_pre : (sphereIsoMap (LinearIsometryEquiv.neg ℝ (E := 𝔼[1]))) ⁻¹' {-θ} = {θ} := by
    ext ζ; simp only [mem_preimage, mem_singleton_iff, sphereIsoMap, Subtype.ext_iff]
    change -(ζ : 𝔼[1]) = -(θ : 𝔼[1]) ↔ (ζ : 𝔼[1]) = (θ : 𝔼[1])
    exact neg_inj
  have hmeas_neg : μ.real {-θ} = μ.real {θ} := by
    have hmeq : μ {-θ} = μ {θ} := by
      conv_lhs => rw [show μ = (volume : Measure 𝔼[1]).toSphere from rfl, ← hneg_mp.map_eq]
      rw [Measure.map_apply (sphereIsoMap _).measurable (measurableSet_singleton _), hneg_pre]
    simp [Measure.real, hmeq]
  have hsum2 : μ.real {θ} + μ.real {-θ} = 2 := by
    rw [← measureReal_union (disjoint_singleton.mpr hne) (measurableSet_singleton _), ← huniv]
    exact MeasureTheory.toSphere_real_univ_fin_one
  have hmθ : μ.real {θ} = 1 := by linarith
  have hm_neg : μ.real {-θ} = 1 := by linarith
  have hsing : ∀ a : 𝕊[1], ∫ x in ({a} : Set 𝕊[1]), f x ∂μ = μ.real {a} • f a := fun a ↦ by
    rw [setIntegral_congr_fun (measurableSet_singleton a) fun x hx ↦
      congrArg f (mem_singleton_iff.mp hx), setIntegral_const]
  rw [← setIntegral_univ, huniv,
    setIntegral_union (disjoint_singleton.mpr hne) (measurableSet_singleton _)
      integrableOn_singleton integrableOn_singleton,
    hsing θ, hsing (-θ), hmθ, hm_neg, one_smul, one_smul]

private noncomputable def northCutoff (t : ℝ) : ℝ :=
  Real.smoothTransition (t + 1 / 2) /
    (Real.smoothTransition (t + 1 / 2) + Real.smoothTransition (-t + 1 / 2))

private lemma northCutoff_denom_pos (t : ℝ) :
    0 < Real.smoothTransition (t + 1 / 2) + Real.smoothTransition (-t + 1 / 2) := by
  by_cases ht : 0 ≤ t
  · exact add_pos_of_pos_of_nonneg (Real.smoothTransition.pos_of_pos (by linarith))
      (Real.smoothTransition.nonneg _)
  · exact add_pos_of_nonneg_of_pos (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.pos_of_pos (by linarith))

private lemma northCutoff_smooth : ContDiff ℝ ∞ northCutoff := by
  have h1 : ContDiff ℝ ∞ (fun t : ℝ ↦ Real.smoothTransition (t + 1 / 2)) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
  have h2 : ContDiff ℝ ∞ (fun t : ℝ ↦ Real.smoothTransition (-t + 1 / 2)) :=
    Real.smoothTransition.contDiff.comp (contDiff_neg.add contDiff_const)
  exact h1.div (h1.add h2) fun t ↦ (northCutoff_denom_pos t).ne'

private lemma northCutoff_add_neg (t : ℝ) : northCutoff t + northCutoff (-t) = 1 := by
  dsimp only [northCutoff]; rw [neg_neg]
  rw [show Real.smoothTransition (-t + 1 / 2) + Real.smoothTransition (t + 1 / 2) =
      Real.smoothTransition (t + 1 / 2) + Real.smoothTransition (-t + 1 / 2) from add_comm _ _,
    ← add_div, div_self (northCutoff_denom_pos t).ne']

private lemma northCutoff_eq_zero_of_le {t : ℝ} (ht : t ≤ -(1 / 2)) : northCutoff t = 0 := by
  rw [northCutoff, Real.smoothTransition.zero_of_nonpos (by linarith), zero_div]

private lemma northCutoff_one : northCutoff 1 = 1 := by
  rw [northCutoff, Real.smoothTransition.one_of_one_le (by norm_num),
    Real.smoothTransition.zero_of_nonpos (by norm_num : -(1 : ℝ) + 1 / 2 ≤ 0), add_zero, div_one]

private noncomputable def uClamp (u : ℝ) : ℝ := u * Real.smoothTransition (27 - 16 * u ^ 2)

private lemma uClamp_smooth : ContDiff ℝ ∞ uClamp :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2))))

private lemma uClamp_neg (u : ℝ) : uClamp (-u) = -uClamp u := by simp [uClamp]

private lemma uClamp_eq_self {u : ℝ} (hu : |u| ≤ 5 / 4) : uClamp u = u := by
  have hsq : u ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by
    rw [← sq_abs u]; exact pow_le_pow_left₀ (by norm_num) hu 2
  rw [uClamp, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

private lemma two_sub_uClamp_sq_pos (u : ℝ) : 0 < 2 - (uClamp u) ^ 2 := by
  by_cases h : 16 * u ^ 2 < 27
  · have hle : |Real.smoothTransition (27 - 16 * u ^ 2)| ≤ 1 := by
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
    have hsq : (uClamp u) ^ 2 ≤ u ^ 2 := by
      rw [uClamp, mul_pow, ← sq_abs (Real.smoothTransition _)]
      exact mul_le_of_le_one_right (sq_nonneg u) (pow_le_one₀ (abs_nonneg _) hle)
    linarith
  · rw [uClamp, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]; norm_num

private noncomputable def capCurve (u : ℝ) : ℝ × ℝ :=
  (uClamp u * Real.sqrt (2 - (uClamp u) ^ 2), 1 - (uClamp u) ^ 2)

private lemma capCurve_smooth : ContDiff ℝ ∞ capCurve := by
  have hsub : ContDiff ℝ ∞ (fun u : ℝ ↦ 2 - (uClamp u) ^ 2) :=
    contDiff_const.sub (uClamp_smooth.pow 2)
  have hsqrt : ContDiff ℝ ∞ (fun u : ℝ ↦ Real.sqrt (2 - (uClamp u) ^ 2)) :=
    contDiff_iff_contDiffAt.mpr fun u ↦
      (Real.contDiffAt_sqrt (two_sub_uClamp_sq_pos u).ne').comp u hsub.contDiffAt
  exact (uClamp_smooth.mul hsqrt).prodMk (contDiff_const.sub (uClamp_smooth.pow 2))

private lemma capCurve_sq_sum (u : ℝ) : (capCurve u).1 ^ 2 + (capCurve u).2 ^ 2 = 1 := by
  dsimp only [capCurve]; rw [mul_pow, Real.sq_sqrt (two_sub_uClamp_sq_pos u).le]; ring

private lemma exists_linearIsometryEquiv_last_eq (m : ℕ) (θ : 𝕊[m + 2]) :
    ∃ R : 𝔼[m + 2] ≃ₗᵢ[ℝ] 𝔼[m + 2],
      R (EuclideanSpace.single (Fin.last (m + 1)) 1) = (θ : 𝔼[m + 2]) := by
  let s : Set (Fin (m + 2)) := {Fin.last (m + 1)}
  have hv : Orthonormal ℝ (s.domRestrict fun _ : Fin (m + 2) ↦ (θ : 𝔼[m + 2])) :=
    orthonormal_iff_ite.mpr fun ⟨i, hi⟩ ⟨j, hj⟩ ↦ by
      have hi' := mem_singleton_iff.mp hi; have hj' := mem_singleton_iff.mp hj
      subst hi' hj'
      simp [norm_eq_of_mem_sphere θ]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℝ 𝔼[m + 2] = Fintype.card (Fin (m + 2)))
  refine ⟨(EuclideanSpace.basisFun (Fin (m + 2)) ℝ).equiv b (Equiv.refl _), ?_⟩
  rw [← EuclideanSpace.basisFun_apply, OrthonormalBasis.equiv_apply]
  simp only [Equiv.refl_apply, OrthonormalBasis.repr_apply_apply]
  rw [Finset.sum_eq_single (Fin.last (m + 1))
    (fun k _ hk ↦ by
      rw [real_inner_comm, EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_apply,
        PiLp.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hk, zero_smul])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_apply, PiLp.single_apply]
  simp [hb (Fin.last (m + 1)) (mem_singleton _)]

private lemma continuous_of_sphereHomogExt {d : ℕ} {g : 𝕊[d] → ℂ}
    (hg : ContDiffOn ℝ ∞ (sphereHomogExt g) ({0}ᶜ)) : Continuous g := by
  refine (hg.continuousOn.comp_continuous continuous_subtype_val fun ζ ↦ ?_).congr
    fun ζ ↦ sphereHomogExt_coe g ζ
  simp only [mem_compl_iff, mem_singleton_iff]
  intro h0; have := norm_eq_of_mem_sphere ζ; simp [h0] at this

private lemma iteratedDeriv_symmetrize {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (k : ℕ) (u : ℝ) :
    iteratedDeriv k (fun x : ℝ ↦ (2 : ℂ)⁻¹ * (f x + f (-x))) u =
      (2 : ℂ)⁻¹ * (iteratedDeriv k f u + (-1 : ℂ) ^ k * iteratedDeriv k f (-u)) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, funext ih]
    have hdf : Differentiable ℝ (iteratedDeriv k f) := by
      rw [iteratedDeriv_eq_iterate]; exact (hf.iterate_deriv k).differentiable (by simp)
    have hd1 : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f u) u := by
      rw [iteratedDeriv_succ]; exact (hdf u).hasDerivAt
    have hd2 : HasDerivAt (fun x : ℝ ↦ (-1 : ℂ) ^ k * iteratedDeriv k f (-x))
        ((-1 : ℂ) ^ (k + 1) * iteratedDeriv (k + 1) f (-u)) u := by
      have h_at : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f (-u)) (-u) := by
        rw [iteratedDeriv_succ]; exact (hdf (-u)).hasDerivAt
      have h_neg : HasDerivAt (iteratedDeriv k f ∘ Neg.neg) (-iteratedDeriv (k + 1) f (-u)) u :=
        (h_at.scomp u (hasDerivAt_neg u)).congr_deriv (by simp)
      exact (h_neg.const_mul ((-1 : ℂ) ^ k)).congr_deriv (by rw [pow_succ]; ring)
    exact ((hd1.add hd2).const_mul (2 : ℂ)⁻¹).deriv

private noncomputable def northCapWeight (m : ℕ) (u : ℝ) : ℂ :=
  Complex.ofRealCLM (2 * northCutoff (1 - u ^ 2) * (2 - (uClamp u) ^ 2) ^ (((m : ℝ) - 1) / 2))

private lemma northCapWeight_smooth (m : ℕ) : ContDiff ℝ ∞ (northCapWeight m) := by
  have hrpow : ContDiff ℝ ∞ (fun u : ℝ ↦ (2 - (uClamp u) ^ 2) ^ (((m : ℝ) - 1) / 2)) :=
    contDiff_iff_contDiffAt.mpr fun u ↦
      (contDiff_const.sub (uClamp_smooth.pow 2)).contDiffAt.rpow_const_of_ne
        (two_sub_uClamp_sq_pos u).ne'
  exact Complex.ofRealCLM.contDiff.comp
    ((contDiff_const.mul (northCutoff_smooth.comp
      (contDiff_const.sub (contDiff_id.pow 2)))).mul hrpow)

private noncomputable def northCapCLM {m : ℕ} (R : 𝔼[m + 2] ≃ₗᵢ[ℝ] 𝔼[m + 2])
    (η : 𝕊[m + 1]) : ℝ × ℝ →L[ℝ] 𝔼[m + 2] :=
  (((euclideanSpaceSuccEquiv (m + 1)).symm.trans R).toContinuousLinearEquiv
    ).toContinuousLinearMap.comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ 𝔼[m + 1] ℝ).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) (η : 𝔼[m + 1])).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)))

private lemma northCapCLM_apply {m : ℕ} (R : 𝔼[m + 2] ≃ₗᵢ[ℝ] 𝔼[m + 2]) (η : 𝕊[m + 1])
    (p : ℝ × ℝ) :
    northCapCLM R η p = R ((euclideanSpaceSuccEquiv (m + 1)).symm
      (WithLp.toLp 2 (p.1 • (η : 𝔼[m + 1]), p.2))) := rfl

private noncomputable def northCapH {m : ℕ} (R : 𝔼[m + 2] ≃ₗᵢ[ℝ] 𝔼[m + 2])
    (g : 𝕊[m + 2] → ℂ) (η : 𝕊[m + 1]) (u : ℝ) : ℂ :=
  northCapWeight m u * sphereHomogExt g (northCapCLM R η (capCurve u))

private noncomputable def northCapHSym {m : ℕ} (R : 𝔼[m + 2] ≃ₗᵢ[ℝ] 𝔼[m + 2])
    (g : 𝕊[m + 2] → ℂ) (η : 𝕊[m + 1]) (u : ℝ) : ℂ :=
  (2 : ℂ)⁻¹ * (northCapH R g η u + northCapH R g η (-u))

private lemma northCapAmp_props (m K_ord : ℕ) :
    ∃ C_H : ℝ, 0 ≤ C_H ∧
      ∀ {θ : 𝕊[m + 2]} {R : 𝔼[m + 2] ≃ₗᵢ[ℝ] 𝔼[m + 2]}
        (_hR : R (EuclideanSpace.single (Fin.last (m + 1)) 1) = (θ : 𝔼[m + 2]))
        {g : 𝕊[m + 2] → ℂ} (_hg : ContDiffOn ℝ ∞ (sphereHomogExt g) ({0}ᶜ))
        {B : ℝ}
        (_hB : ∀ j ≤ K_ord, ∀ x : 𝔼[m + 2], ‖x‖ = 1 →
          ‖iteratedFDeriv ℝ j (sphereHomogExt g) x‖ ≤ B),
        Continuous (fun p : 𝕊[m + 1] × ℝ ↦ northCapH R g p.1 p.2) ∧
          (∀ η : 𝕊[m + 1], ContDiff ℝ ∞ (northCapHSym R g η) ∧
            (∀ u : ℝ, northCapHSym R g η (-u) = northCapHSym R g η u) ∧
            (∀ u : ℝ, 5 / 4 ≤ |u| → northCapHSym R g η u = 0) ∧
            northCapHSym R g η 0 = (((2 : ℝ) ^ (((m : ℝ) + 1) / 2) : ℝ) : ℂ) * g θ ∧
            (∀ j ≤ K_ord, ∀ u : ℝ, ‖iteratedDeriv j (northCapHSym R g η) u‖ ≤ C_H * B)) := by
  have hw_smooth := northCapWeight_smooth m
  have hex_W : ∀ i : ℕ, ∃ W : ℝ, 0 ≤ W ∧
      ∀ u ∈ Icc (-2 : ℝ) 2, ‖iteratedFDeriv ℝ i (northCapWeight m) u‖ ≤ W := fun i ↦ by
    have hc := (hw_smooth.of_le
      (WithTop.coe_le_coe.mpr le_top : (i : WithTop ℕ∞) ≤ ∞)).continuous_iteratedFDeriv le_rfl
    obtain ⟨W, hW⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
    exact ⟨max W 0, le_max_right _ _, fun u hu ↦ (hW u hu).trans (le_max_left _ _)⟩
  choose W_seq hW_nn hW_bd using hex_W
  let W_max : ℝ := ∑ i ∈ Finset.range (K_ord + 1), W_seq i
  have hW_max_nn : 0 ≤ W_max := Finset.sum_nonneg fun i _ ↦ hW_nn i
  have hW_le : ∀ i ≤ K_ord, ∀ u ∈ Icc (-2 : ℝ) 2,
      ‖iteratedFDeriv ℝ i (northCapWeight m) u‖ ≤ W_max :=
    fun i hi u hu ↦ (hW_bd i u hu).trans (Finset.single_le_sum (fun k _ ↦ hW_nn k)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
  have hex_D : ∀ i : ℕ, ∃ D : ℝ, 0 ≤ D ∧
      ∀ u ∈ Icc (-2 : ℝ) 2, ‖iteratedFDeriv ℝ i capCurve u‖ ≤ D := fun i ↦ by
    have hc := (capCurve_smooth.of_le
      (WithTop.coe_le_coe.mpr le_top : (i : WithTop ℕ∞) ≤ ∞)).continuous_iteratedFDeriv le_rfl
    obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
    exact ⟨max D 0, le_max_right _ _, fun u hu ↦ (hD u hu).trans (le_max_left _ _)⟩
  choose D_seq hD_nn hD_bd using hex_D
  let D_base : ℝ := 1 + ∑ i ∈ Finset.range (K_ord + 1), D_seq i
  have hD_one : 1 ≤ D_base := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hD_nn i)
  have hD_le : ∀ i, 1 ≤ i → i ≤ K_ord → ∀ u ∈ Icc (-2 : ℝ) 2,
      ‖iteratedFDeriv ℝ i capCurve u‖ ≤ D_base ^ i := fun i hi1 hi u hu ↦
    ((hD_bd i u hu).trans ((Finset.single_le_sum (fun k _ ↦ hD_nn k)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans
      (le_add_of_nonneg_left zero_le_one))).trans (le_self_pow₀ hD_one (by omega))
  let C_comp : ℝ := (K_ord ! : ℝ) * (Real.sqrt 2 * D_base) ^ K_ord
  let C_H : ℝ := (2 : ℝ) ^ K_ord * W_max * C_comp
  refine ⟨C_H, by positivity, fun {θ R} hR {g} hg {B} hB ↦ ?_⟩
  have hB0 : 0 ≤ B :=
    (norm_nonneg _).trans (hB 0 (Nat.zero_le _) (θ : 𝔼[m + 2]) (norm_eq_of_mem_sphere θ))
  let L : WithLp 2 (𝔼[m + 1] × ℝ) ≃ₗᵢ[ℝ] 𝔼[m + 2] :=
    (euclideanSpaceSuccEquiv (m + 1)).symm.trans R
  have hL_pole : L (WithLp.toLp 2 (0, 1)) = (θ : 𝔼[m + 2]) := by
    have hsingle : (euclideanSpaceSuccEquiv (m + 1)).symm (WithLp.toLp 2 (0, 1)) =
        EuclideanSpace.single (Fin.last (m + 1)) 1 := by
      ext k; refine Fin.lastCases (by simp) (fun i ↦ by simp [Fin.castSucc_ne_last i]) k
    change R ((euclideanSpaceSuccEquiv (m + 1)).symm (WithLp.toLp 2 (0, 1))) = _
    rw [hsingle, hR]
  have hT_apply : ∀ (η : 𝕊[m + 1]) (p : ℝ × ℝ),
      northCapCLM R η p = L (WithLp.toLp 2 (p.1 • (η : 𝔼[m + 1]), p.2)) := fun _ _ ↦ rfl
  have hT_norm : ∀ η : 𝕊[m + 1], ‖northCapCLM R η‖ ≤ Real.sqrt 2 := fun η ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p ↦ ?_
    rw [hT_apply, L.norm_map, ← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
      Real.sq_sqrt zero_le_two]
    have hnsq := WithLp.prod_norm_sq_eq_of_L2 (x := WithLp.toLp 2 (p.1 • (η : 𝔼[m + 1]), p.2))
    rw [WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, norm_eq_of_mem_sphere η, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at hnsq
    have hp1 : p.1 ^ 2 ≤ ‖p‖ ^ 2 := by
      rw [← sq_abs, ← Real.norm_eq_abs]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_fst_le p)
    have hp2 : p.2 ^ 2 ≤ ‖p‖ ^ 2 := by
      rw [← sq_abs, ← Real.norm_eq_abs]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_snd_le p)
    linarith
  have hT_unit : ∀ (η : 𝕊[m + 1]) (u : ℝ), ‖northCapCLM R η (capCurve u)‖ = 1 := fun η u ↦ by
    rw [hT_apply, L.norm_map, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow]
    have hnsq := WithLp.prod_norm_sq_eq_of_L2
      (x := WithLp.toLp 2 ((capCurve u).1 • (η : 𝔼[m + 1]), (capCurve u).2))
    rw [WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, norm_eq_of_mem_sphere η, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at hnsq
    exact hnsq.trans (capCurve_sq_sum u)
  have hH_raw_supp : ∀ (η : 𝕊[m + 1]) (u : ℝ), 5 / 4 ≤ |u| → northCapH R g η u = 0 :=
    fun η u hu ↦ by
      have hsq : (5 / 4 : ℝ) ^ 2 ≤ u ^ 2 := by
        rw [← sq_abs u]; exact pow_le_pow_left₀ (by norm_num) hu 2
      dsimp only [northCapH, northCapWeight]
      rw [northCutoff_eq_zero_of_le (by linarith : 1 - u ^ 2 ≤ -(1 / 2))]; simp
  have hH_raw_smooth_bd : ∀ η : 𝕊[m + 1], ContDiff ℝ ∞ (northCapH R g η) ∧
      ∀ j ≤ K_ord, ∀ u : ℝ, ‖iteratedDeriv j (northCapH R g η) u‖ ≤ C_H * B := fun η ↦ by
    let f_curve : ℝ → 𝔼[m + 2] := northCapCLM R η ∘ capCurve
    have hf_smooth : ContDiff ℝ ∞ f_curve := (northCapCLM R η).contDiff.comp capCurve_smooth
    have hf_range : range f_curve ⊆ ({0} : Set 𝔼[m + 2])ᶜ := by
      rintro _ ⟨u, rfl⟩; simp only [mem_compl_iff, mem_singleton_iff]
      intro h0; have := hT_unit η u
      rw [show northCapCLM R η (capCurve u) = f_curve u from rfl, h0, norm_zero] at this
      exact zero_ne_one this
    have hcomp_smooth : ContDiff ℝ ∞ (sphereHomogExt g ∘ f_curve) :=
      hg.comp_contDiff hf_smooth fun u ↦ hf_range (mem_range_self u)
    refine ⟨hw_smooth.mul hcomp_smooth, fun j hj u ↦ ?_⟩
    by_cases hu : |u| ≤ 2
    · rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      have hj_wt : (j : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
      have hcomp_bd : ∀ k ≤ j, ‖iteratedFDeriv ℝ k (sphereHomogExt g ∘ f_curve) u‖ ≤
          C_comp * B := fun k hk ↦ by
        have hk_le : k ≤ K_ord := hk.trans hj
        have hsq2_one : 1 ≤ Real.sqrt 2 := Real.sqrt_one ▸ Real.sqrt_le_sqrt one_le_two
        have h1 := norm_iteratedFDeriv_comp_le' hf_range isOpen_compl_singleton.uniqueDiffOn hg
          hf_smooth (WithTop.coe_le_coe.mpr le_top : (k : WithTop ℕ∞) ≤ ∞) u
          (C := B) (D := Real.sqrt 2 * D_base)
          (fun i hi ↦ by
            rw [iteratedFDerivWithin_of_isOpen i isOpen_compl_singleton
              (hf_range (mem_range_self u))]
            exact hB i (hi.trans hk_le) (f_curve u) (hT_unit η u))
          (fun i hi1 hi ↦ by
            refine ((northCapCLM R η).norm_iteratedFDeriv_comp_left
              (capCurve_smooth.contDiffAt.of_le
                (WithTop.coe_le_coe.mpr le_top : (i : WithTop ℕ∞) ≤ ∞)) le_rfl).trans ?_
            calc ‖northCapCLM R η‖ * ‖iteratedFDeriv ℝ i capCurve u‖
                ≤ Real.sqrt 2 * D_base ^ i :=
                  mul_le_mul (hT_norm η) (hD_le i hi1 (hi.trans hk_le) u (abs_le.mp hu))
                    (norm_nonneg _) (by positivity)
              _ ≤ Real.sqrt 2 ^ i * D_base ^ i :=
                  mul_le_mul_of_nonneg_right (le_self_pow₀ hsq2_one (by omega)) (by positivity)
              _ = (Real.sqrt 2 * D_base) ^ i := (mul_pow _ _ _).symm)
        calc ‖iteratedFDeriv ℝ k (sphereHomogExt g ∘ f_curve) u‖
            ≤ (k ! : ℝ) * B * (Real.sqrt 2 * D_base) ^ k := h1
          _ = ((k ! : ℝ) * (Real.sqrt 2 * D_base) ^ k) * B := by ring
          _ ≤ C_comp * B := mul_le_mul_of_nonneg_right
              (mul_le_mul (by exact_mod_cast Nat.factorial_le hk_le)
                (pow_le_pow_right₀ (by nlinarith) hk_le) (by positivity) (by positivity)) hB0
      refine (norm_iteratedFDeriv_mul_le (N := ∞) hw_smooth hcomp_smooth u (n := j) hj_wt).trans ?_
      refine (Finset.sum_le_sum (g := fun i ↦ (j.choose i : ℝ) * W_max * (C_comp * B))
        fun i hi ↦ ?_).trans ?_
      · have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hW_le i (hi_le.trans hj) u (abs_le.mp hu))
          (Nat.cast_nonneg _)) (hcomp_bd (j - i) (Nat.sub_le j i))
          (norm_nonneg _) (by positivity)
      · rw [show (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * W_max * (C_comp * B)) =
            (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * (W_max * (C_comp * B)) by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring,
          show (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 : ℝ) ^ j by
            exact_mod_cast Nat.sum_range_choose j]
        exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hj)
          (by positivity)).trans_eq (by dsimp only [C_H]; ring)
    · push Not at hu
      have hev : northCapH R g η =ᶠ[𝓝 u] (fun _ : ℝ ↦ (0 : ℂ)) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
          (mem_ofPred_eq.mpr (by linarith : (5 / 4 : ℝ) < |u|))] with x hx
        exact hH_raw_supp η x (le_of_lt hx)
      have hzero_iter : iteratedDeriv j (fun _ : ℝ ↦ (0 : ℂ)) u = 0 := by
        cases j with | zero => simp | succ k => exact iteratedDeriv_succ_const k 0 u
      rw [(hev.iteratedDeriv j).eq_of_nhds, hzero_iter, norm_zero]; positivity
  have hraw_joint : Continuous (fun p : 𝕊[m + 1] × ℝ ↦ northCapH R g p.1 p.2) := by
    dsimp only [northCapH]
    have hwc := hw_smooth.continuous
    have hcc := capCurve_smooth.continuous
    refine (hwc.comp continuous_snd).mul (hg.continuousOn.comp_continuous ?_ fun p ↦ ?_)
    · rw [funext fun p : 𝕊[m + 1] × ℝ ↦ hT_apply p.1 (capCurve p.2)]
      exact L.continuous.comp ((WithLp.prod_continuous_toLp 2 _ _).comp
        ((((continuous_fst.comp hcc).comp continuous_snd).smul
          (continuous_subtype_val.comp continuous_fst)).prodMk
          ((continuous_snd.comp hcc).comp continuous_snd)))
    · simp only [mem_compl_iff, mem_singleton_iff]
      intro h0; have := hT_unit p.1 p.2; simp [h0] at this
  refine ⟨hraw_joint, fun η ↦ ?_⟩
  obtain ⟨hsm, hbd⟩ := hH_raw_smooth_bd η
  refine ⟨contDiff_const.mul (hsm.add (hsm.comp contDiff_neg)),
    fun u ↦ by dsimp only [northCapHSym]; rw [neg_neg, add_comm],
    fun u hu ↦ by
      dsimp only [northCapHSym]
      rw [hH_raw_supp η u hu, hH_raw_supp η (-u) (by rwa [abs_neg]), add_zero, mul_zero],
    ?_, fun j hj u ↦ ?_⟩
  · dsimp only [northCapHSym, northCapH, northCapWeight]
    have hu0 : uClamp 0 = 0 := by simp [uClamp]
    have hT0 : northCapCLM R η (capCurve 0) = (θ : 𝔼[m + 2]) := by
      rw [show capCurve 0 = (0, 1) by simp [capCurve, hu0], hT_apply, zero_smul, hL_pole]
    have hw0 : 2 * northCutoff (1 - (0 : ℝ) ^ 2) *
        (2 - (uClamp 0) ^ 2) ^ (((m : ℝ) - 1) / 2) = (2 : ℝ) ^ (((m : ℝ) + 1) / 2) := by
      rw [hu0, sq, mul_zero, sub_zero, sub_zero, northCutoff_one, mul_one,
        ← Real.rpow_one_add' zero_le_two (by linarith [Nat.cast_nonneg (α := ℝ) m])]
      congr 1; ring
    rw [neg_zero, hT0, sphereHomogExt_coe g θ, Complex.ofRealCLM_apply, hw0]; ring
  · change ‖iteratedDeriv j (fun x : ℝ ↦
        (2 : ℂ)⁻¹ * (northCapH R g η x + northCapH R g η (-x))) u‖ ≤ _
    rw [iteratedDeriv_symmetrize hsm j u, norm_mul, norm_inv, Complex.norm_ofNat]
    have hneg_norm : ‖(-1 : ℂ) ^ j * iteratedDeriv j (northCapH R g η) (-u)‖ ≤ C_H * B := by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact hbd j hj (-u)
    calc (2 : ℝ)⁻¹ * ‖iteratedDeriv j (northCapH R g η) u +
            (-1 : ℂ) ^ j * iteratedDeriv j (northCapH R g η) (-u)‖
        ≤ (2 : ℝ)⁻¹ * (‖iteratedDeriv j (northCapH R g η) u‖ +
            ‖(-1 : ℂ) ^ j * iteratedDeriv j (northCapH R g η) (-u)‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ ≤ (2 : ℝ)⁻¹ * (C_H * B + C_H * B) :=
          mul_le_mul_of_nonneg_left (add_le_add (hbd j hj u) hneg_norm) (by norm_num)
      _ = C_H * B := by ring

private lemma continuous_toSphere_integral {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [LocallyCompactSpace X]
    {f : X → sphere (0 : E) 1 → F} (hf : Continuous (fun p : X × sphere (0 : E) 1 ↦ f p.1 p.2)) :
    Continuous (fun x ↦ ∫ η : sphere (0 : E) 1, f x η ∂(volume : Measure E).toSphere) := by
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous hf (isCompact_univ : IsCompact (univ : Set _))

private lemma northCap_integrand_pointwise (m : ℕ) (R : 𝔼[m + 2] ≃ₗᵢ[ℝ] 𝔼[m + 2])
    (g : 𝕊[m + 2] → ℂ) (lam : ℝ) (latSub : ℝ → ℝ) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 5 / 4)
    (hsin_u : Real.sin (latSub u) = 1 - u ^ 2)
    (hcos_u : Real.cos (latSub u) = u * Real.sqrt (2 - u ^ 2))
    (hslice_eval : ∀ (η : 𝕊[m + 1]) (lat : ℝ),
      Complex.exp (Complex.I * (lam : ℂ) *
          (⟪R (EuclideanSpace.single (Fin.last (m + 1)) 1),
            (sphereIsoMap R (sphereSlice η lat) : 𝔼[m + 2])⟫_ℝ : ℂ)) *
        (northCutoff ⟪R (EuclideanSpace.single (Fin.last (m + 1)) 1),
            (sphereIsoMap R (sphereSlice η lat) : 𝔼[m + 2])⟫_ℝ : ℂ) *
        g (sphereIsoMap R (sphereSlice η lat)) =
        Complex.exp (Complex.I * (lam : ℂ) * (Real.sin lat : ℂ)) *
          (northCutoff (Real.sin lat) : ℂ) *
          sphereHomogExt g (northCapCLM R η (Real.cos lat, Real.sin lat))) :
    -((-2 / Real.sqrt (2 - u ^ 2)) • (Real.cos (latSub u) ^ m •
        ∫ η : 𝕊[m + 1],
          Complex.exp (Complex.I * (lam : ℂ) *
              (⟪R (EuclideanSpace.single (Fin.last (m + 1)) 1),
                (sphereIsoMap R (sphereSlice η (latSub u)) : 𝔼[m + 2])⟫_ℝ : ℂ)) *
            (northCutoff ⟪R (EuclideanSpace.single (Fin.last (m + 1)) 1),
                (sphereIsoMap R (sphereSlice η (latSub u)) : 𝔼[m + 2])⟫_ℝ : ℂ) *
            g (sphereIsoMap R (sphereSlice η (latSub u)))
          ∂(volume : Measure 𝔼[m + 1]).toSphere)) =
      Complex.exp (Complex.I * (lam : ℂ)) *
        (Complex.exp (-Complex.I * (lam : ℂ) * (u : ℂ) ^ 2) * ((u ^ m : ℝ) : ℂ) *
          ∫ η : 𝕊[m + 1], northCapH R g η u ∂(volume : Measure 𝔼[m + 1]).toSphere) := by
  have hu_clamp : uClamp u = u := uClamp_eq_self (by rw [abs_of_nonneg hu0.le]; exact hu1)
  have h2u_pos : 0 < 2 - u ^ 2 := by nlinarith
  have hcon : ∀ η : 𝕊[m + 1],
      Complex.exp (Complex.I * (lam : ℂ) *
          (⟪R (EuclideanSpace.single (Fin.last (m + 1)) 1),
            (sphereIsoMap R (sphereSlice η (latSub u)) : 𝔼[m + 2])⟫_ℝ : ℂ)) *
        (northCutoff ⟪R (EuclideanSpace.single (Fin.last (m + 1)) 1),
            (sphereIsoMap R (sphereSlice η (latSub u)) : 𝔼[m + 2])⟫_ℝ : ℂ) *
        g (sphereIsoMap R (sphereSlice η (latSub u))) =
      (Complex.exp (Complex.I * (lam : ℂ) * ((1 - u ^ 2 : ℝ) : ℂ)) *
        ((northCutoff (1 - u ^ 2) : ℝ) : ℂ)) *
        sphereHomogExt g (northCapCLM R η (capCurve u)) := fun η ↦ by
    rw [hslice_eval η (latSub u), hsin_u, hcos_u,
      show capCurve u = (u * Real.sqrt (2 - u ^ 2), 1 - u ^ 2) by simp [capCurve, hu_clamp]]
  simp_rw [hcon, integral_const_mul]
  have hraw_int : (∫ η : 𝕊[m + 1], northCapH R g η u ∂(volume : Measure 𝔼[m + 1]).toSphere) =
      northCapWeight m u * ∫ η : 𝕊[m + 1], sphereHomogExt g (northCapCLM R η (capCurve u))
        ∂(volume : Measure 𝔼[m + 1]).toSphere := integral_const_mul _ _
  rw [hraw_int, hcos_u, Complex.real_smul, Complex.real_smul]
  dsimp only [northCapWeight, Complex.ofRealCLM_apply]
  have hjac : (2 / Real.sqrt (2 - u ^ 2)) * (u * Real.sqrt (2 - u ^ 2)) ^ m *
      northCutoff (1 - u ^ 2) =
      u ^ m * (2 * northCutoff (1 - u ^ 2) * (2 - (uClamp u) ^ 2) ^ (((m : ℝ) - 1) / 2)) := by
    rw [hu_clamp, mul_pow]
    have hpow_m : Real.sqrt (2 - u ^ 2) ^ m = (2 - u ^ 2) ^ ((m : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h2u_pos.le]; congr 1; ring
    have hdiv_rpow : (2 - u ^ 2) ^ ((m : ℝ) / 2) / (2 - u ^ 2) ^ (1 / 2 : ℝ) =
        (2 - u ^ 2) ^ (((m : ℝ) - 1) / 2) := by
      rw [← Real.rpow_sub h2u_pos]; congr 1; ring
    rw [hpow_m, Real.sqrt_eq_rpow]
    calc (2 / (2 - u ^ 2) ^ (1 / 2 : ℝ)) * (u ^ m * (2 - u ^ 2) ^ ((m : ℝ) / 2)) *
          northCutoff (1 - u ^ 2)
        = u ^ m * 2 * northCutoff (1 - u ^ 2) *
            ((2 - u ^ 2) ^ ((m : ℝ) / 2) / (2 - u ^ 2) ^ (1 / 2 : ℝ)) := by ring
      _ = _ := by rw [hdiv_rpow]; ring
  have hjacC : (((-2 / Real.sqrt (2 - u ^ 2) : ℝ) : ℂ) *
        ((((u * Real.sqrt (2 - u ^ 2)) ^ m : ℝ) : ℂ) *
          ((northCutoff (1 - u ^ 2) : ℝ) : ℂ))) =
      -(((u ^ m : ℝ) : ℂ) * ((2 * northCutoff (1 - u ^ 2) *
        (2 - (uClamp u) ^ 2) ^ (((m : ℝ) - 1) / 2) : ℝ) : ℂ)) := by
    have hr : (-2 / Real.sqrt (2 - u ^ 2)) * ((u * Real.sqrt (2 - u ^ 2)) ^ m *
          northCutoff (1 - u ^ 2)) =
        -(u ^ m * (2 * northCutoff (1 - u ^ 2) *
          (2 - (uClamp u) ^ 2) ^ (((m : ℝ) - 1) / 2))) := by
      calc (-2 / Real.sqrt (2 - u ^ 2)) * ((u * Real.sqrt (2 - u ^ 2)) ^ m *
              northCutoff (1 - u ^ 2))
          = -(2 / Real.sqrt (2 - u ^ 2) * (u * Real.sqrt (2 - u ^ 2)) ^ m *
              northCutoff (1 - u ^ 2)) := by ring
        _ = _ := by rw [hjac]
    exact_mod_cast hr
  have hexp_split : Complex.exp (Complex.I * (lam : ℂ)) *
      Complex.exp (-Complex.I * (lam : ℂ) * (u : ℂ) ^ 2) =
      Complex.exp (Complex.I * (lam : ℂ) * ((1 - u ^ 2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  set I_u := ∫ η : 𝕊[m + 1], sphereHomogExt g (northCapCLM R η (capCurve u))
    ∂(volume : Measure 𝔼[m + 1]).toSphere
  set J_u := ((u ^ m : ℝ) : ℂ) * ((2 * northCutoff (1 - u ^ 2) *
    (2 - (uClamp u) ^ 2) ^ (((m : ℝ) - 1) / 2) : ℝ) : ℂ)
  set E_u : ℂ := Complex.exp (Complex.I * (lam : ℂ) * ((1 - u ^ 2 : ℝ) : ℂ))
  set A_u : ℂ := ((-2 / Real.sqrt (2 - u ^ 2) : ℝ) : ℂ)
  set B_u : ℂ := (((u * Real.sqrt (2 - u ^ 2)) ^ m : ℝ) : ℂ)
  set C_u : ℂ := ((northCutoff (1 - u ^ 2) : ℝ) : ℂ)
  have hL : -(A_u * (B_u * (E_u * C_u * I_u))) = E_u * (J_u * I_u) := by
    calc -(A_u * (B_u * (E_u * C_u * I_u)))
        = -((A_u * (B_u * C_u)) * (E_u * I_u)) := by ring
      _ = -(-J_u * (E_u * I_u)) := by rw [hjacC]
      _ = E_u * (J_u * I_u) := by ring
  have hR : Complex.exp (Complex.I * (lam : ℂ)) *
      (Complex.exp (-Complex.I * (lam : ℂ) * (u : ℂ) ^ 2) * ((u ^ m : ℝ) : ℂ) *
        (((2 * northCutoff (1 - u ^ 2) *
          (2 - (uClamp u) ^ 2) ^ (((m : ℝ) - 1) / 2) : ℝ) : ℂ) * I_u)) =
      E_u * (J_u * I_u) := by
    calc _ = (Complex.exp (Complex.I * (lam : ℂ)) *
            Complex.exp (-Complex.I * (lam : ℂ) * (u : ℂ) ^ 2)) * (J_u * I_u) := by
          dsimp only [J_u]; ring
      _ = E_u * (J_u * I_u) := by rw [hexp_split]
  calc -(A_u * (B_u * (E_u * C_u * I_u)))
      = E_u * (J_u * I_u) := hL
    _ = Complex.exp (Complex.I * (lam : ℂ)) *
          (Complex.exp (-Complex.I * (lam : ℂ) * (u : ℂ) ^ 2) * ((u ^ m : ℝ) : ℂ) *
            (((2 * northCutoff (1 - u ^ 2) *
              (2 - (uClamp u) ^ 2) ^ (((m : ℝ) - 1) / 2) : ℝ) : ℂ) * I_u)) := hR.symm

private noncomputable def northCapLatSub (u : ℝ) : ℝ :=
  Real.pi / 2 - 2 * Real.arcsin (u / Real.sqrt 2)

private lemma northCapLatSub_trig {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 5 / 4) :
    Real.sin (northCapLatSub u) = 1 - u ^ 2 ∧
      Real.cos (northCapLatSub u) = u * Real.sqrt (2 - u ^ 2) := by
  have h54_lt : (5 / 4 : ℝ) / Real.sqrt 2 < 1 := by
    rw [div_lt_one (by positivity), ← sq_lt_sq₀ (by norm_num) (by positivity),
      Real.sq_sqrt zero_le_two]
    norm_num
  have hv1 : u / Real.sqrt 2 ≤ 1 :=
    ((div_le_div_iff_of_pos_right (by positivity)).mpr hu1).trans h54_lt.le
  set α := Real.arcsin (u / Real.sqrt 2)
  have hsinα : Real.sin α = u / Real.sqrt 2 :=
    Real.sin_arcsin (by linarith [div_nonneg hu0 (Real.sqrt_nonneg 2)]) hv1
  refine ⟨?_, ?_⟩
  · rw [show northCapLatSub u = Real.pi / 2 - 2 * α from rfl, Real.sin_pi_div_two_sub,
      Real.cos_two_mul, Real.cos_sq', hsinα, div_pow, Real.sq_sqrt zero_le_two]; ring
  · rw [show northCapLatSub u = Real.pi / 2 - 2 * α from rfl, Real.cos_pi_div_two_sub,
      Real.sin_two_mul, hsinα, Real.cos_arcsin, div_pow, Real.sq_sqrt zero_le_two,
      show 1 - u ^ 2 / 2 = (2 - u ^ 2) / 2 by ring, Real.sqrt_div (by nlinarith)]
    field_simp [(Real.sqrt_pos.mpr two_pos).ne']
    rw [Real.sq_sqrt zero_le_two]; ring

private lemma northCapLatSub_deriv {u : ℝ} (hu0 : 0 < u) (hu1 : u < 5 / 4) :
    HasDerivAt northCapLatSub (-2 / Real.sqrt (2 - u ^ 2)) u := by
  have h54_lt : (5 / 4 : ℝ) / Real.sqrt 2 < 1 := by
    rw [div_lt_one (by positivity), ← sq_lt_sq₀ (by norm_num) (by positivity),
      Real.sq_sqrt zero_le_two]
    norm_num
  have hv_lt : u / Real.sqrt 2 < 1 :=
    (div_lt_div_of_pos_right hu1 (by positivity)).trans h54_lt
  have hv_gt : -1 < u / Real.sqrt 2 := by linarith [div_pos hu0 (Real.sqrt_pos.mpr two_pos)]
  have harc := (Real.hasDerivAt_arcsin hv_gt.ne' hv_lt.ne).scomp u
    ((hasDerivAt_id u).div_const (Real.sqrt 2))
  refine ((hasDerivAt_const u (Real.pi / 2)).sub (harc.const_mul 2)).congr_deriv ?_
  simp only [smul_eq_mul, one_div, zero_sub]
  have hden : Real.sqrt (1 - (u / Real.sqrt 2) ^ 2) * Real.sqrt 2 = Real.sqrt (2 - u ^ 2) := by
    rw [← Real.sqrt_mul' _ zero_le_two, div_pow, Real.sq_sqrt zero_le_two]; congr 1; ring
  have hden_pos : 0 < Real.sqrt (2 - u ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hden1 : Real.sqrt (1 - (u / Real.sqrt 2) ^ 2) ≠ 0 := fun h ↦ by
    rw [h, zero_mul] at hden; exact hden_pos.ne hden
  rw [← hden]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have h2 : (-2 : ℝ) / (Real.sqrt (1 - (u / Real.sqrt 2) ^ 2) * Real.sqrt 2) =
      -(2 * ((Real.sqrt 2)⁻¹ * (Real.sqrt (1 - (u / Real.sqrt 2) ^ 2))⁻¹)) := by
    field_simp [hden1, hs2]
  exact h2.symm

private lemma northCapH_sym_integral (m : ℕ) (R : 𝔼[m + 2] ≃ₗᵢ[ℝ] 𝔼[m + 2])
    (g : 𝕊[m + 2] → ℂ)
    (hraw_joint : Continuous (fun p : 𝕊[m + 1] × ℝ ↦ northCapH R g p.1 p.2)) (u : ℝ) :
    (∫ η : 𝕊[m + 1], northCapH R g η u ∂(volume : Measure 𝔼[m + 1]).toSphere) =
      ∫ η : 𝕊[m + 1], northCapHSym R g η u ∂(volume : Measure 𝔼[m + 1]).toSphere := by
  have hneg_η : ∀ η : 𝕊[m + 1], northCapH R g η (-u) =
      northCapH R g (sphereIsoMap (LinearIsometryEquiv.neg ℝ) η) u := fun η ↦ by
    have hw_even : northCapWeight m (-u) = northCapWeight m u := by
      simp [northCapWeight, uClamp_neg]
    have hcap_neg : northCapCLM R η (capCurve (-u)) =
        northCapCLM R (sphereIsoMap (LinearIsometryEquiv.neg ℝ) η) (capCurve u) := by
      rw [northCapCLM_apply, northCapCLM_apply]
      have h1 : (sphereIsoMap (LinearIsometryEquiv.neg ℝ) η : 𝔼[m + 1]) = -(η : 𝔼[m + 1]) := rfl
      have h2 : (capCurve (-u)).1 = -(capCurve u).1 := by
        dsimp only [capCurve]; rw [uClamp_neg, neg_sq, neg_mul]
      have h3 : (capCurve (-u)).2 = (capCurve u).2 := by
        dsimp only [capCurve]; rw [uClamp_neg, neg_sq]
      rw [h1, h2, h3, neg_smul, smul_neg]
    dsimp only [northCapH]
    rw [hw_even, hcap_neg]
  have hint_raw : Integrable (fun η : 𝕊[m + 1] ↦ northCapH R g η u)
      (volume : Measure 𝔼[m + 1]).toSphere :=
    (hraw_joint.comp (continuous_id.prodMk continuous_const)).integrable_toSphere
  have hint_neg : Integrable (fun η : 𝕊[m + 1] ↦ northCapH R g η (-u))
      (volume : Measure 𝔼[m + 1]).toSphere :=
    (hraw_joint.comp (continuous_id.prodMk continuous_const)).integrable_toSphere
  have hsym_eq : (∫ η : 𝕊[m + 1], northCapHSym R g η u ∂(volume : Measure 𝔼[m + 1]).toSphere) =
      (2 : ℂ)⁻¹ * ((∫ η : 𝕊[m + 1], northCapH R g η u ∂(volume : Measure 𝔼[m + 1]).toSphere) +
        (∫ η : 𝕊[m + 1], northCapH R g η (-u) ∂(volume : Measure 𝔼[m + 1]).toSphere)) := by
    dsimp only [northCapHSym]; rw [integral_const_mul, integral_add hint_raw hint_neg]
  have hint_eq : (∫ η : 𝕊[m + 1], northCapH R g (sphereIsoMap (LinearIsometryEquiv.neg ℝ) η) u
        ∂(volume : Measure 𝔼[m + 1]).toSphere) =
      ∫ η : 𝕊[m + 1], northCapH R g η u ∂(volume : Measure 𝔼[m + 1]).toSphere :=
    integral_toSphere_comp_iso (LinearIsometryEquiv.neg ℝ) (fun η ↦ northCapH R g η u)
  rw [hsym_eq]
  simp_rw [hneg_η]
  rw [hint_eq]; ring

private lemma northCap_sphere_lat_change (m : ℕ) {θ : 𝕊[m + 2]}
    {R : 𝔼[m + 2] ≃ₗᵢ[ℝ] 𝔼[m + 2]}
    (hR : R (EuclideanSpace.single (Fin.last (m + 1)) 1) = (θ : 𝔼[m + 2]))
    {g : 𝕊[m + 2] → ℂ} (lam : ℝ)
    (hslice_eval : ∀ (η : 𝕊[m + 1]) (lat : ℝ),
      Complex.exp (Complex.I * (lam : ℂ) *
          (⟪(θ : 𝔼[m + 2]), (sphereIsoMap R (sphereSlice η lat) : 𝔼[m + 2])⟫_ℝ : ℂ)) *
        (northCutoff ⟪(θ : 𝔼[m + 2]), (sphereIsoMap R (sphereSlice η lat) : 𝔼[m + 2])⟫_ℝ : ℂ) *
        g (sphereIsoMap R (sphereSlice η lat)) =
      Complex.exp (Complex.I * (lam : ℂ) * (Real.sin lat : ℂ)) *
        (northCutoff (Real.sin lat) : ℂ) *
        sphereHomogExt g (northCapCLM R η (Real.cos lat, Real.sin lat))) :
    (∫ lat in (northCapLatSub (5 / 4))..(Real.pi / 2), Real.cos lat ^ m •
        ∫ η : 𝕊[m + 1],
          Complex.exp (Complex.I * (lam : ℂ) *
              (⟪(θ : 𝔼[m + 2]), (sphereIsoMap R (sphereSlice η lat) : 𝔼[m + 2])⟫_ℝ : ℂ)) *
            (northCutoff ⟪(θ : 𝔼[m + 2]), (sphereIsoMap R (sphereSlice η lat) : 𝔼[m + 2])⟫_ℝ : ℂ) *
            g (sphereIsoMap R (sphereSlice η lat))
          ∂(volume : Measure 𝔼[m + 1]).toSphere) =
      Complex.exp (Complex.I * (lam : ℂ)) *
        ∫ u in Ioc (0 : ℝ) (5 / 4),
          Complex.exp (-Complex.I * (lam : ℂ) * (u : ℂ) ^ 2) * ((u ^ m : ℝ) : ℂ) *
            ∫ η : 𝕊[m + 1], northCapH R g η u ∂(volume : Measure 𝔼[m + 1]).toSphere := by
  let S_lat : ℝ → ℂ := fun lat ↦ Real.cos lat ^ m •
    ∫ η : 𝕊[m + 1],
      Complex.exp (Complex.I * (lam : ℂ) *
          (⟪(θ : 𝔼[m + 2]), (sphereIsoMap R (sphereSlice η lat) : 𝔼[m + 2])⟫_ℝ : ℂ)) *
        (northCutoff ⟪(θ : 𝔼[m + 2]), (sphereIsoMap R (sphereSlice η lat) : 𝔼[m + 2])⟫_ℝ : ℂ) *
        g (sphereIsoMap R (sphereSlice η lat))
      ∂(volume : Measure 𝔼[m + 1]).toSphere
  have hlat_cont : ContinuousOn northCapLatSub (uIcc (5 / 4 : ℝ) 0) :=
    (continuous_const.sub (continuous_const.mul
      (Real.continuous_arcsin.comp (continuous_id.div_const (Real.sqrt 2))))).continuousOn
  have hcov := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos
    (a := 5 / 4) (b := 0) (f := northCapLatSub)
    (f' := fun u ↦ -2 / Real.sqrt (2 - u ^ 2)) (g := S_lat)
    hlat_cont
    (fun u hu ↦ by
      rw [min_eq_right (by norm_num : (0 : ℝ) ≤ 5 / 4),
        max_eq_left (by norm_num : (0 : ℝ) ≤ 5 / 4)] at hu
      exact northCapLatSub_deriv hu.1 hu.2)
    (fun u _ ↦ div_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have h0 : northCapLatSub 0 = Real.pi / 2 := by simp [northCapLatSub]
  rw [← h0, ← hcov, intervalIntegral.integral_symm,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 5 / 4), ← integral_neg,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
  obtain ⟨hsin_u, hcos_u⟩ := northCapLatSub_trig hu.1.le hu.2
  have hslice_R : ∀ (η : 𝕊[m + 1]) (lat : ℝ),
      Complex.exp (Complex.I * (lam : ℂ) *
          (⟪R (EuclideanSpace.single (Fin.last (m + 1)) 1),
            (sphereIsoMap R (sphereSlice η lat) : 𝔼[m + 2])⟫_ℝ : ℂ)) *
        (northCutoff ⟪R (EuclideanSpace.single (Fin.last (m + 1)) 1),
            (sphereIsoMap R (sphereSlice η lat) : 𝔼[m + 2])⟫_ℝ : ℂ) *
        g (sphereIsoMap R (sphereSlice η lat)) =
      Complex.exp (Complex.I * (lam : ℂ) * (Real.sin lat : ℂ)) *
        (northCutoff (Real.sin lat) : ℂ) *
        sphereHomogExt g (northCapCLM R η (Real.cos lat, Real.sin lat)) := fun η lat ↦ by
    rw [hR]; exact hslice_eval η lat
  have hres := northCap_integrand_pointwise m R g lam northCapLatSub hu.1 hu.2 hsin_u hcos_u
    hslice_R
  dsimp only [Function.comp_apply, S_lat]
  rw [← hR]
  exact hres

private lemma northCap_slice_eval (m : ℕ) {θ : 𝕊[m + 2]} {R : 𝔼[m + 2] ≃ₗᵢ[ℝ] 𝔼[m + 2]}
    (hR : R (EuclideanSpace.single (Fin.last (m + 1)) 1) = (θ : 𝔼[m + 2]))
    (g : 𝕊[m + 2] → ℂ) (lam : ℝ) (η : 𝕊[m + 1]) (lat : ℝ) :
    Complex.exp (Complex.I * (lam : ℂ) *
        (⟪(θ : 𝔼[m + 2]), (sphereIsoMap R (sphereSlice η lat) : 𝔼[m + 2])⟫_ℝ : ℂ)) *
      (northCutoff ⟪(θ : 𝔼[m + 2]),
        (sphereIsoMap R (sphereSlice η lat) : 𝔼[m + 2])⟫_ℝ : ℂ) *
      g (sphereIsoMap R (sphereSlice η lat)) =
    Complex.exp (Complex.I * (lam : ℂ) * (Real.sin lat : ℂ)) *
      (northCutoff (Real.sin lat) : ℂ) *
      sphereHomogExt g (northCapCLM R η (Real.cos lat, Real.sin lat)) := by
  have hslice_pt : (sphereIsoMap R (sphereSlice η lat) : 𝔼[m + 2]) =
      northCapCLM R η (Real.cos lat, Real.sin lat) := by
    rw [northCapCLM_apply]
    change R (sphereSlice η lat : 𝔼[m + 2]) =
      R ((euclideanSpaceSuccEquiv (m + 1)).symm
        (WithLp.toLp 2 (Real.cos lat • (η : 𝔼[m + 1]), Real.sin lat)))
    rfl
  have hinner : ⟪(θ : 𝔼[m + 2]), (sphereIsoMap R (sphereSlice η lat) : 𝔼[m + 2])⟫_ℝ =
      Real.sin lat := by
    change ⟪(θ : 𝔼[m + 2]), R (sphereSlice η lat)⟫_ℝ = Real.sin lat
    rw [← hR, R.inner_map_map, EuclideanSpace.inner_single_left]
    simp [sphereSlice_last]
  rw [hinner, ← sphereHomogExt_coe g (sphereIsoMap R (sphereSlice η lat)), hslice_pt]

private lemma northCap_vanish_low (m : ℕ) {θ : 𝕊[m + 2]} {R : 𝔼[m + 2] ≃ₗᵢ[ℝ] 𝔼[m + 2]}
    (hR : R (EuclideanSpace.single (Fin.last (m + 1)) 1) = (θ : 𝔼[m + 2]))
    (g : 𝕊[m + 2] → ℂ) (lam : ℝ) :
    (∫ lat in (-Real.pi / 2)..(northCapLatSub (5 / 4)),
      Real.cos lat ^ m •
        ∫ η : 𝕊[m + 1],
          Complex.exp (Complex.I * (lam : ℂ) *
              (⟪(θ : 𝔼[m + 2]), (sphereIsoMap R (sphereSlice η lat) : 𝔼[m + 2])⟫_ℝ : ℂ)) *
            (northCutoff ⟪(θ : 𝔼[m + 2]),
              (sphereIsoMap R (sphereSlice η lat) : 𝔼[m + 2])⟫_ℝ : ℂ) *
            g (sphereIsoMap R (sphereSlice η lat))
          ∂(volume : Measure 𝔼[m + 1]).toSphere) = 0 := by
  have h54_lt : (5 / 4 : ℝ) / Real.sqrt 2 < 1 := by
    rw [div_lt_one (by positivity), ← sq_lt_sq₀ (by norm_num) (by positivity),
      Real.sq_sqrt zero_le_two]
    norm_num
  have hlat₀_gt : -Real.pi / 2 < northCapLatSub (5 / 4) := by
    have := Real.arcsin_lt_pi_div_two.mpr h54_lt
    dsimp only [northCapLatSub]; linarith
  have hlat₀_le : northCapLatSub (5 / 4) ≤ Real.pi / 2 := by
    have := Real.arcsin_nonneg.mpr (by positivity : (0 : ℝ) ≤ (5 / 4) / Real.sqrt 2)
    dsimp only [northCapLatSub]; linarith
  rw [intervalIntegral.integral_of_le hlat₀_gt.le]
  refine setIntegral_eq_zero_of_forall_eq_zero fun lat hlat ↦ ?_
  have hsin_le : Real.sin lat ≤ -(1 / 2) := by
    have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hlat.1]) hlat₀_le hlat.2
    linarith [(northCapLatSub_trig (by norm_num) le_rfl).1]
  have hzero_η : ∀ η : 𝕊[m + 1],
      Complex.exp (Complex.I * (lam : ℂ) *
          (⟪(θ : 𝔼[m + 2]), (sphereIsoMap R (sphereSlice η lat) : 𝔼[m + 2])⟫_ℝ : ℂ)) *
        (northCutoff ⟪(θ : 𝔼[m + 2]),
          (sphereIsoMap R (sphereSlice η lat) : 𝔼[m + 2])⟫_ℝ : ℂ) *
        g (sphereIsoMap R (sphereSlice η lat)) = 0 := fun η ↦ by
    rw [northCap_slice_eval m hR g lam η lat, northCutoff_eq_zero_of_le hsin_le]; simp
  simp only [hzero_η, integral_zero, smul_zero]

private lemma northCap_S_lat_cont (m : ℕ) (R : 𝔼[m + 2] ≃ₗᵢ[ℝ] 𝔼[m + 2])
    {G : 𝕊[m + 2] → ℂ} (hG : Continuous G) :
    Continuous (fun lat : ℝ ↦ Real.cos lat ^ m •
      ∫ η : 𝕊[m + 1], G (sphereIsoMap R (sphereSlice η lat))
        ∂(volume : Measure 𝔼[m + 1]).toSphere) := by
  let G_rot : 𝕊[m + 2] → ℂ := fun ω ↦ G (sphereIsoMap R ω)
  have hG_rot_cont : Continuous G_rot := hG.comp (sphereIsoMap R).continuous
  let sliceSwap : ℝ × 𝕊[m + 1] → 𝕊[m + 2] := fun p ↦ sphereSlice p.2 p.1
  have hsliceSwap_cont : Continuous sliceSwap := by
    have hcomp := (MeasureTheory.continuous_sphereSlice (d := m + 1)).comp
      (continuous_swap : Continuous (Prod.swap : ℝ × 𝕊[m + 1] → 𝕊[m + 1] × ℝ))
    have heq : ((fun p : 𝕊[m + 1] × ℝ ↦ sphereSlice p.1 p.2) ∘ Prod.swap) = sliceSwap :=
      funext fun p ↦ congr_arg₂ (sphereSlice (d := m + 1)) rfl rfl
    exact heq ▸ hcomp
  have hf : Continuous (fun p : ℝ × 𝕊[m + 1] ↦ G (sphereIsoMap R (sphereSlice p.2 p.1))) :=
    hG_rot_cont.comp hsliceSwap_cont
  exact (Real.continuous_cos.pow m).smul
    (continuous_toSphere_integral (E := 𝔼[m + 1]) (F := ℂ) (X := ℝ) hf)

private lemma northCap_sphere_integral (m : ℕ) {θ : 𝕊[m + 2]} {R : 𝔼[m + 2] ≃ₗᵢ[ℝ] 𝔼[m + 2]}
    (hR : R (EuclideanSpace.single (Fin.last (m + 1)) 1) = (θ : 𝔼[m + 2]))
    {g : 𝕊[m + 2] → ℂ} (hg : ContDiffOn ℝ ∞ (sphereHomogExt g) ({0}ᶜ))
    (hraw_joint : Continuous (fun p : 𝕊[m + 1] × ℝ ↦ northCapH R g p.1 p.2))
    (lam : ℝ) :
    (∫ ζ : 𝕊[m + 2],
        Complex.exp (Complex.I * (lam : ℂ) * (⟪(θ : 𝔼[m + 2]), (ζ : 𝔼[m + 2])⟫_ℝ : ℂ)) *
          (northCutoff ⟪(θ : 𝔼[m + 2]), (ζ : 𝔼[m + 2])⟫_ℝ : ℂ) * g ζ
        ∂(volume : Measure 𝔼[m + 2]).toSphere) =
      Complex.exp (Complex.I * (lam : ℂ)) *
        ∫ u in Ioc (0 : ℝ) (5 / 4),
          Complex.exp (-Complex.I * (lam : ℂ) * (u : ℂ) ^ 2) * ((u ^ m : ℝ) : ℂ) *
            ∫ η : 𝕊[m + 1], northCapHSym R g η u ∂(volume : Measure 𝔼[m + 1]).toSphere := by
  have hg_cont : Continuous g := continuous_of_sphereHomogExt hg
  let G_sph : 𝕊[m + 2] → ℂ := fun ζ ↦
    Complex.exp (Complex.I * (lam : ℂ) * (⟪(θ : 𝔼[m + 2]), (ζ : 𝔼[m + 2])⟫_ℝ : ℂ)) *
      (northCutoff ⟪(θ : 𝔼[m + 2]), (ζ : 𝔼[m + 2])⟫_ℝ : ℂ) * g ζ
  have hG_cont : Continuous G_sph := by
    have hinner_c : Continuous (fun ζ : 𝕊[m + 2] ↦ ⟪(θ : 𝔼[m + 2]), (ζ : 𝔼[m + 2])⟫_ℝ) :=
      continuous_const.inner continuous_subtype_val
    exact ((Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp hinner_c))).mul
      (Complex.continuous_ofReal.comp (northCutoff_smooth.continuous.comp hinner_c))).mul hg_cont
  let G_rot : 𝕊[m + 2] → ℂ := fun ω ↦ G_sph (sphereIsoMap R ω)
  have hG_rot_cont : Continuous G_rot := hG_cont.comp (sphereIsoMap R).continuous
  have hS_lat_cont := northCap_S_lat_cont m R hG_cont
  rw [← integral_toSphere_comp_iso R G_sph,
    MeasureTheory.integral_toSphere_fin_succ_of_continuous m hG_rot_cont,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hS_lat_cont.intervalIntegrable (-Real.pi / 2) (northCapLatSub (5 / 4)))
      (hS_lat_cont.intervalIntegrable (northCapLatSub (5 / 4)) (Real.pi / 2)),
    northCap_vanish_low m hR g lam, zero_add,
    northCap_sphere_lat_change m hR lam (northCap_slice_eval m hR g lam)]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
  rw [northCapH_sym_integral m R g hraw_joint u]

private lemma singleSphere_northCap_lead_int (m : ℕ) (θ : 𝕊[m + 2]) (g : 𝕊[m + 2] → ℂ)
    {lam : ℝ} (hlam : 1 ≤ lam) :
    let L_const : ℂ := ((((volume : Measure 𝔼[m + 1]).toSphere.real univ)⁻¹ *
        (Real.pi / lam) ^ (((m : ℝ) + 1) / 2) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((Real.pi * ((m : ℝ) + 1) / 4 : ℝ) : ℂ)) *
      ((((2 : ℝ) ^ (((m : ℝ) + 1) / 2) : ℝ) : ℂ) * g θ)
    Complex.exp (Complex.I * (lam : ℂ)) *
        (∫ _ : 𝕊[m + 1], L_const ∂(volume : Measure 𝔼[m + 1]).toSphere) =
      (((2 * Real.pi / lam) ^ (((m : ℝ) + 1) / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((lam - Real.pi * ((m : ℝ) + 1) / 4 : ℝ) : ℂ)) * g θ := by
  intro L_const
  have hsurf_pos := toSphere_real_univ_pos m
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
  rw [integral_const, Complex.real_smul]; dsimp only [L_const]
  have hexp_comb : Complex.exp (Complex.I * (lam : ℂ)) *
      Complex.exp (-Complex.I * ((Real.pi * ((m : ℝ) + 1) / 4 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((lam - Real.pi * ((m : ℝ) + 1) / 4 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hreal_part : ((volume : Measure 𝔼[m + 1]).toSphere.real univ) *
      (((volume : Measure 𝔼[m + 1]).toSphere.real univ)⁻¹ *
        (Real.pi / lam) ^ (((m : ℝ) + 1) / 2)) * (2 : ℝ) ^ (((m : ℝ) + 1) / 2) =
      (2 * Real.pi / lam) ^ (((m : ℝ) + 1) / 2) := by
    rw [← mul_assoc, mul_inv_cancel₀ hsurf_pos.ne', one_mul,
      ← Real.mul_rpow (by positivity) zero_le_two]
    congr 1; ring
  have hrealC : (((volume : Measure 𝔼[m + 1]).toSphere.real univ : ℝ) : ℂ) *
      (((((volume : Measure 𝔼[m + 1]).toSphere.real univ)⁻¹ *
        (Real.pi / lam) ^ (((m : ℝ) + 1) / 2) : ℝ) : ℂ) *
        (((2 : ℝ) ^ (((m : ℝ) + 1) / 2) : ℝ) : ℂ)) =
      (((2 * Real.pi / lam) ^ (((m : ℝ) + 1) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_assoc, hreal_part]
  set S_m : ℂ := (((volume : Measure 𝔼[m + 1]).toSphere.real univ : ℝ) : ℂ)
  set C_m : ℂ := ((((volume : Measure 𝔼[m + 1]).toSphere.real univ)⁻¹ *
    (Real.pi / lam) ^ (((m : ℝ) + 1) / 2) : ℝ) : ℂ)
  set D_m : ℂ := (((2 : ℝ) ^ (((m : ℝ) + 1) / 2) : ℝ) : ℂ)
  set E_pos : ℂ := Complex.exp (Complex.I * (lam : ℂ))
  set E_neg : ℂ := Complex.exp (-Complex.I * ((Real.pi * ((m : ℝ) + 1) / 4 : ℝ) : ℂ))
  calc E_pos * (S_m * (C_m * E_neg * (D_m * g θ)))
      = (E_pos * E_neg) * (S_m * (C_m * D_m)) * g θ := by ring
    _ = Complex.exp (Complex.I * ((lam - Real.pi * ((m : ℝ) + 1) / 4 : ℝ) : ℂ)) *
          (((2 * Real.pi / lam) ^ (((m : ℝ) + 1) / 2) : ℝ) : ℂ) * g θ := by
        rw [hexp_comb, hrealC]
    _ = _ := by ring

private lemma northCapHSym_continuous {m : ℕ} (R : 𝔼[m + 2] ≃ₗᵢ[ℝ] 𝔼[m + 2])
    (g : 𝕊[m + 2] → ℂ)
    (hraw_joint : Continuous (fun p : 𝕊[m + 1] × ℝ ↦ northCapH R g p.1 p.2)) :
    Continuous (fun p : 𝕊[m + 1] × ℝ ↦ northCapHSym R g p.1 p.2) := by
  let F : 𝕊[m + 1] × ℝ → ℂ := fun p ↦ northCapH R g p.1 p.2
  let negSnd : 𝕊[m + 1] × ℝ → 𝕊[m + 1] × ℝ := fun p ↦ (p.1, -p.2)
  have h1 : Continuous (F ∘ negSnd) :=
    hraw_joint.comp (continuous_fst.prodMk (continuous_neg.comp continuous_snd))
  exact continuous_const.mul (hraw_joint.add h1)

private lemma northCapKProd_continuous {m : ℕ} (R : 𝔼[m + 2] ≃ₗᵢ[ℝ] 𝔼[m + 2])
    (g : 𝕊[m + 2] → ℂ) (lam : ℝ)
    (hsym_joint : Continuous (fun p : 𝕊[m + 1] × ℝ ↦ northCapHSym R g p.1 p.2)) :
    Continuous (fun p : 𝕊[m + 1] × ℝ ↦
      Complex.exp (-Complex.I * (lam : ℂ) * (p.2 : ℂ) ^ 2) * ((p.2 ^ m : ℝ) : ℂ) *
        northCapHSym R g p.1 p.2) := by
  have h1 : Continuous (fun p : 𝕊[m + 1] × ℝ ↦
      Complex.exp (-Complex.I * (lam : ℂ) * (p.2 : ℂ) ^ 2)) :=
    Complex.continuous_exp.comp
      (continuous_const.mul ((Complex.continuous_ofReal.comp continuous_snd).pow 2))
  have h2 : Continuous (fun p : 𝕊[m + 1] × ℝ ↦ ((p.2 ^ m : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_snd.pow m)
  exact (h1.mul h2).mul hsym_joint

private lemma northCapKProd_integral_Ioi_eq {m : ℕ} (R : 𝔼[m + 2] ≃ₗᵢ[ℝ] 𝔼[m + 2])
    (g : 𝕊[m + 2] → ℂ) (lam : ℝ)
    (hK_cont : Continuous (fun p : 𝕊[m + 1] × ℝ ↦
      Complex.exp (-Complex.I * (lam : ℂ) * (p.2 : ℂ) ^ 2) * ((p.2 ^ m : ℝ) : ℂ) *
        northCapHSym R g p.1 p.2))
    (hsupp : ∀ η : 𝕊[m + 1], ∀ u : ℝ, 5 / 4 ≤ |u| → northCapHSym R g η u = 0)
    (η : 𝕊[m + 1]) :
    (∫ u in Ioi (0 : ℝ),
        Complex.exp (-Complex.I * (lam : ℂ) * (u : ℂ) ^ 2) * ((u ^ m : ℝ) : ℂ) *
          northCapHSym R g η u) =
      ∫ u in Ioc (0 : ℝ) (5 / 4),
        Complex.exp (-Complex.I * (lam : ℂ) * (u : ℂ) ^ 2) * ((u ^ m : ℝ) : ℂ) *
          northCapHSym R g η u := by
  let K_u : ℝ → ℂ := fun u ↦
    Complex.exp (-Complex.I * (lam : ℂ) * (u : ℂ) ^ 2) * ((u ^ m : ℝ) : ℂ) *
      northCapHSym R g η u
  have hK_u : Continuous K_u := hK_cont.comp (continuous_const.prodMk continuous_id)
  have hsupp_ioi : ∀ u ∈ Ioi (5 / 4 : ℝ), K_u u = 0 := fun u (hu : 5 / 4 < u) ↦ by
    dsimp only [K_u]
    rw [hsupp η u (by rw [abs_of_pos (by linarith)]; exact hu.le), mul_zero]
  have h_u := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hK_u.integrableOn_Ioc : IntegrableOn K_u (Ioc 0 (5 / 4)) volume)
    (integrableOn_zero.congr_fun (fun u hu ↦ (hsupp_ioi u hu).symm) measurableSet_Ioi)
  rw [show Ioi (0 : ℝ) = Ioc (0 : ℝ) (5 / 4) ∪ Ioi (5 / 4 : ℝ) from
      (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm, h_u,
    setIntegral_eq_zero_of_forall_eq_zero hsupp_ioi, add_zero]

private lemma singleSphere_northCap_fubini (m : ℕ) {R : 𝔼[m + 2] ≃ₗᵢ[ℝ] 𝔼[m + 2]}
    {g : 𝕊[m + 2] → ℂ}
    (hraw_joint : Continuous (fun p : 𝕊[m + 1] × ℝ ↦ northCapH R g p.1 p.2))
    (hsupp : ∀ η : 𝕊[m + 1], ∀ u : ℝ, 5 / 4 ≤ |u| → northCapHSym R g η u = 0)
    (lam : ℝ) :
    (∫ u in Ioc (0 : ℝ) (5 / 4),
        Complex.exp (-Complex.I * (lam : ℂ) * (u : ℂ) ^ 2) * ((u ^ m : ℝ) : ℂ) *
          ∫ η : 𝕊[m + 1], northCapHSym R g η u ∂(volume : Measure 𝔼[m + 1]).toSphere) =
      ∫ η : 𝕊[m + 1], (∫ u in Ioi (0 : ℝ),
        Complex.exp (-Complex.I * (lam : ℂ) * (u : ℂ) ^ 2) * ((u ^ m : ℝ) : ℂ) *
          northCapHSym R g η u) ∂(volume : Measure 𝔼[m + 1]).toSphere := by
  let K_prod : 𝕊[m + 1] × ℝ → ℂ := fun p ↦
    Complex.exp (-Complex.I * (lam : ℂ) * (p.2 : ℂ) ^ 2) * ((p.2 ^ m : ℝ) : ℂ) *
      northCapHSym R g p.1 p.2
  have hsym_joint := northCapHSym_continuous R g hraw_joint
  have hK_cont : Continuous K_prod := northCapKProd_continuous R g lam hsym_joint
  have hK_int : Integrable K_prod
      ((volume : Measure 𝔼[m + 1]).toSphere.prod (volume.restrict (Ioc (0 : ℝ) (5 / 4)))) := by
    obtain ⟨M_K, hM_K⟩ := ((isCompact_univ : IsCompact (univ : Set 𝕊[m + 1])).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 5 / 4))).exists_bound_of_continuousOn
      hK_cont.continuousOn
    have : Fact (volume (Ioc (0 : ℝ) (5 / 4)) < ⊤) := ⟨by simp⟩
    refine (integrable_const M_K).mono' hK_cont.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
      with p hp
    exact hM_K p ⟨mem_univ p.1, Ioc_subset_Icc_self hp⟩
  have hswap_inner :
      (∫ u in Ioc (0 : ℝ) (5 / 4),
          Complex.exp (-Complex.I * (lam : ℂ) * (u : ℂ) ^ 2) * ((u ^ m : ℝ) : ℂ) *
            ∫ η : 𝕊[m + 1], northCapHSym R g η u ∂(volume : Measure 𝔼[m + 1]).toSphere) =
        ∫ u in Ioc (0 : ℝ) (5 / 4),
          ∫ η : 𝕊[m + 1], K_prod (η, u) ∂(volume : Measure 𝔼[m + 1]).toSphere := by
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
    exact (integral_const_mul _ _).symm
  rw [hswap_inner, ← integral_prod_symm K_prod hK_int, integral_prod K_prod hK_int]
  exact integral_congr_ae (.of_forall fun η ↦
    (northCapKProd_integral_Ioi_eq R g lam hK_cont hsupp η).symm)

private lemma singleSphere_northCap (m : ℕ) :
    ∃ (K_ord : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ (θ : 𝕊[m + 2]) {g : 𝕊[m + 2] → ℂ},
        ContDiffOn ℝ ∞ (sphereHomogExt g) ({0}ᶜ) →
        ∀ {B : ℝ},
        (∀ j ≤ K_ord, ∀ x : 𝔼[m + 2], ‖x‖ = 1 →
          ‖iteratedFDeriv ℝ j (sphereHomogExt g) x‖ ≤ B) →
        ∀ {lam : ℝ}, 1 ≤ lam →
        ‖(∫ ζ : 𝕊[m + 2],
            Complex.exp (Complex.I * (lam : ℂ) * (⟪(θ : 𝔼[m + 2]), (ζ : 𝔼[m + 2])⟫_ℝ : ℂ)) *
              (northCutoff ⟪(θ : 𝔼[m + 2]), (ζ : 𝔼[m + 2])⟫_ℝ : ℂ) * g ζ
            ∂(volume : Measure 𝔼[m + 2]).toSphere) -
          (((2 * Real.pi / lam) ^ (((m : ℝ) + 1) / 2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((lam - Real.pi * ((m : ℝ) + 1) / 4 : ℝ) : ℂ)) * g θ‖ ≤
          C * B * lam ^ (-(((m : ℝ) + 3) / 2)) := by
  obtain ⟨K_ord, C_1d, hC_1d_nn, h_1d⟩ := stationaryPhase_halfLine_even m
  obtain ⟨C_H, hC_H_nn, h_amp⟩ := northCapAmp_props m K_ord
  let C_out : ℝ := (volume : Measure 𝔼[m + 1]).toSphere.real univ * C_1d * C_H
  refine ⟨K_ord, C_out, by have := toSphere_real_univ_pos m; positivity,
    fun θ {g} hg {B} hB {lam} hlam ↦ ?_⟩
  obtain ⟨R, hR⟩ := exists_linearIsometryEquiv_last_eq m θ
  obtain ⟨hraw_joint, hH_sym_props⟩ := h_amp hR hg hB
  let K_prod : 𝕊[m + 1] × ℝ → ℂ := fun p ↦
    Complex.exp (-Complex.I * (lam : ℂ) * (p.2 : ℂ) ^ 2) * ((p.2 ^ m : ℝ) : ℂ) *
      northCapHSym R g p.1 p.2
  have hsym_joint := northCapHSym_continuous R g hraw_joint
  have hK_cont : Continuous K_prod := northCapKProd_continuous R g lam hsym_joint
  have hsupp : ∀ η : 𝕊[m + 1], ∀ u : ℝ, 5 / 4 ≤ |u| → northCapHSym R g η u = 0 :=
    fun η ↦ (hH_sym_props η).2.2.1
  rw [northCap_sphere_integral m hR hg hraw_joint lam,
    singleSphere_northCap_fubini m hraw_joint hsupp lam]
  let L_const : ℂ := ((((volume : Measure 𝔼[m + 1]).toSphere.real univ)⁻¹ *
      (Real.pi / lam) ^ (((m : ℝ) + 1) / 2) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * ((Real.pi * ((m : ℝ) + 1) / 4 : ℝ) : ℂ)) *
    ((((2 : ℝ) ^ (((m : ℝ) + 1) / 2) : ℝ) : ℂ) * g θ)
  have hlead_int := singleSphere_northCap_lead_int m θ g hlam
  have hint_inner : Integrable (fun η : 𝕊[m + 1] ↦ ∫ u in Ioi (0 : ℝ), K_prod (η, u))
      (volume : Measure 𝔼[m + 1]).toSphere := by
    have heq : (fun η : 𝕊[m + 1] ↦ ∫ u in Ioi (0 : ℝ), K_prod (η, u)) =
        fun η : 𝕊[m + 1] ↦ ∫ u in Ioc (0 : ℝ) (5 / 4), K_prod (η, u) :=
      funext (northCapKProd_integral_Ioi_eq R g lam hK_cont hsupp)
    rw [heq]
    have hcont_Icc : Continuous (fun η : 𝕊[m + 1] ↦ ∫ u in Icc (0 : ℝ) (5 / 4), K_prod (η, u)) :=
      continuous_parametric_integral_of_continuous hK_cont isCompact_Icc
    have heq_Icc : (fun η : 𝕊[m + 1] ↦ ∫ u in Ioc (0 : ℝ) (5 / 4), K_prod (η, u)) =
        fun η : 𝕊[m + 1] ↦ ∫ u in Icc (0 : ℝ) (5 / 4), K_prod (η, u) :=
      funext fun η ↦ (integral_Icc_eq_integral_Ioc (f := fun u ↦ K_prod (η, u))).symm
    rw [heq_Icc]
    exact hcont_Icc.integrable_toSphere
  rw [← hlead_int, ← mul_sub, ← integral_sub hint_inner (integrable_const L_const), norm_mul,
    show Complex.I * (lam : ℂ) = (lam : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I,
    one_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt_bd : ∀ η : 𝕊[m + 1],
      ‖(∫ u in Ioi (0 : ℝ), K_prod (η, u)) - L_const‖ ≤
        C_1d * (C_H * B) * lam ^ (-(((m : ℝ) + 3) / 2)) := fun η ↦ by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hH_sym_props η
    have hres := h_1d h1 h2 h3 h5 hlam
    dsimp only [K_prod, L_const]
    rwa [h4] at hres
  refine (integral_mono (hint_inner.sub (integrable_const L_const)).norm
    (integrable_const _) hpt_bd).trans_eq ?_
  rw [integral_const, smul_eq_mul]; dsimp only [C_out]; ring

/-! ### Section 3: Single-Sphere Stationary Phase -/

/-- Stationary-phase asymptotic expansion on the unit sphere `S^{d-1}` (`d ≥ 1`) at the two
antipodal critical points `±θ`, achieving sharp `O(λ ^ (-(d + 1) / 2))` remainder for all
`λ ≥ 1`. -/
theorem singleSphere_stationaryPhase (d : ℕ) (hd : 1 ≤ d) :
    ∃ (K_ord : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ (θ : 𝕊[d]) {g : 𝕊[d] → ℂ},
        ContDiffOn ℝ ∞ (sphereHomogExt g) ({0}ᶜ) →
        ∀ {B : ℝ},
        (∀ α : Fin d → ℕ, (∑ i, α i) ≤ K_ord →
          ∀ ζ : 𝕊[d], ‖spherePartialDeriv α g ζ‖ ≤ B) →
        ∀ {lam : ℝ}, 1 ≤ lam →
        ‖(∫ ζ : 𝕊[d],
            Complex.exp (Complex.I * (lam : ℂ) * (⟪(θ : 𝔼[d]), (ζ : 𝔼[d])⟫_ℝ : ℂ)) * g ζ
            ∂(volume : Measure 𝔼[d]).toSphere) -
          (((2 * Real.pi / lam) ^ (((d : ℝ) - 1) / 2) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((lam - Real.pi * ((d : ℝ) - 1) / 4 : ℝ) : ℂ)) * g θ +
              Complex.exp (-Complex.I * ((lam - Real.pi * ((d : ℝ) - 1) / 4 : ℝ) : ℂ)) *
                g (-θ))‖ ≤
          C * B * lam ^ (-(((d : ℝ) + 1) / 2)) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
  cases d' with
  | zero =>
    refine ⟨0, 0, le_rfl, fun θ {g} _ {B} _ {lam} _ ↦ ?_⟩
    rw [integral_toSphere_fin_one θ]
    have h1 : ⟪(θ : 𝔼[1]), (θ : 𝔼[1])⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere θ, one_pow]
    have h2 : ⟪(θ : 𝔼[1]), ((-θ : 𝕊[1]) : 𝔼[1])⟫_ℝ = -1 := by
      change ⟪(θ : 𝔼[1]), -(θ : 𝔼[1])⟫_ℝ = -1; rw [inner_neg_right, h1]
    rw [h1, h2, show ((0 + 1 : ℕ) : ℝ) - 1 = 0 by norm_num]
    simp only [zero_div, mul_zero, Real.rpow_zero, Complex.ofReal_one, Complex.ofReal_neg,
      mul_one, mul_neg_one, sub_zero, zero_mul, norm_le_zero_iff]
    rw [neg_mul]; ring
  | succ m =>
    change ∃ (K_ord : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (θ : 𝕊[m + 2]) {g : 𝕊[m + 2] → ℂ}, _
    obtain ⟨K_ord, C_cap, hC_cap_nn, h_cap⟩ := singleSphere_northCap m
    let C_hom : ℝ := ∑ j ∈ Finset.range (K_ord + 1), sphereHomogBoundConst (m + 2) j 1
    have hC_hom_nn : 0 ≤ C_hom :=
      Finset.sum_nonneg fun j _ ↦ sphereHomogBoundConst_nonneg (m + 2) j zero_le_one
    refine ⟨K_ord, 2 * C_cap * C_hom, by positivity,
      fun θ {g} hg {B} hB {lam} hlam ↦ ?_⟩
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (by simpa using hB 0 (by simp) θ)
    have hfderiv_g : ∀ j ≤ K_ord, ∀ x : 𝔼[m + 2], ‖x‖ = 1 →
        ‖iteratedFDeriv ℝ j (sphereHomogExt g) x‖ ≤ C_hom * B := fun j hj x hx ↦
      (norm_iteratedFDeriv_sphereHomogExt_le hg hB one_pos hx.symm.le hj).trans
        (mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun i _ ↦ sphereHomogBoundConst_nonneg (m + 2) i zero_le_one)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))) hB0)
    have hnorth := h_cap θ hg hfderiv_g hlam
    let g_conj : 𝕊[m + 2] → ℂ := fun ζ ↦ star (g ζ)
    have hext_conj : sphereHomogExt g_conj = Complex.conjLIE ∘ sphereHomogExt g := by
      funext x; rw [sphereHomogExt_def, Function.comp_apply, sphereHomogExt_def]
      by_cases hx : x = 0 <;> simp [hx, g_conj, Complex.conjLIE_apply]
    have hg_conj : ContDiffOn ℝ ∞ (sphereHomogExt g_conj) ({0}ᶜ) := by
      rw [hext_conj]; exact Complex.conjLIE.contDiff.comp_contDiffOn hg
    have hfderiv_conj : ∀ j ≤ K_ord, ∀ x : 𝔼[m + 2], ‖x‖ = 1 →
        ‖iteratedFDeriv ℝ j (sphereHomogExt g_conj) x‖ ≤ C_hom * B := fun j hj x hx ↦ by
      rw [hext_conj, Complex.conjLIE.norm_iteratedFDeriv_comp_left]; exact hfderiv_g j hj x hx
    have hsouth_raw := h_cap (-θ) hg_conj hfderiv_conj hlam
    have hsouth :
        ‖(∫ ζ : 𝕊[m + 2],
            Complex.exp (Complex.I * (lam : ℂ) * (⟪(θ : 𝔼[m + 2]), (ζ : 𝔼[m + 2])⟫_ℝ : ℂ)) *
              (northCutoff (-⟪(θ : 𝔼[m + 2]), (ζ : 𝔼[m + 2])⟫_ℝ) : ℂ) * g ζ
            ∂(volume : Measure 𝔼[m + 2]).toSphere) -
          (((2 * Real.pi / lam) ^ (((m : ℝ) + 1) / 2) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((lam - Real.pi * ((m : ℝ) + 1) / 4 : ℝ) : ℂ)) *
              g (-θ)‖ ≤
          C_cap * (C_hom * B) * lam ^ (-(((m : ℝ) + 3) / 2)) := by
      rw [← Complex.conjLIE.norm_map]
      refine (le_of_eq ?_).trans hsouth_raw
      rw [map_sub]; simp only [Complex.conjLIE_apply]
      congr 1; refine congr_arg₂ (· - ·) ?_ ?_
      · rw [← integral_conj]
        refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
        dsimp only
        have hinner_neg : ⟪((-θ : 𝕊[m + 2]) : 𝔼[m + 2]), (ζ : 𝔼[m + 2])⟫_ℝ =
            -⟪(θ : 𝔼[m + 2]), (ζ : 𝔼[m + 2])⟫_ℝ := inner_neg_left _ _
        rw [hinner_neg, map_mul, map_mul, ← Complex.exp_conj]
        simp [g_conj, Complex.conj_I]
      · rw [map_mul, map_mul, ← Complex.exp_conj]
        simp only [Complex.conj_ofReal, map_neg, map_mul, Complex.conj_I, neg_neg, g_conj,
          RCLike.star_def]
    have hg_cont : Continuous g := continuous_of_sphereHomogExt hg
    have hnc_c := northCutoff_smooth.continuous
    have hint_n : Integrable
        (fun ζ : 𝕊[m + 2] ↦
          Complex.exp (Complex.I * (lam : ℂ) * (⟪(θ : 𝔼[m + 2]), (ζ : 𝔼[m + 2])⟫_ℝ : ℂ)) *
            (northCutoff ⟪(θ : 𝔼[m + 2]), (ζ : 𝔼[m + 2])⟫_ℝ : ℂ) * g ζ)
        (volume : Measure 𝔼[m + 2]).toSphere := (by fun_prop : Continuous _).integrable_toSphere
    have hint_s : Integrable
        (fun ζ : 𝕊[m + 2] ↦
          Complex.exp (Complex.I * (lam : ℂ) * (⟪(θ : 𝔼[m + 2]), (ζ : 𝔼[m + 2])⟫_ℝ : ℂ)) *
            (northCutoff (-⟪(θ : 𝔼[m + 2]), (ζ : 𝔼[m + 2])⟫_ℝ) : ℂ) * g ζ)
        (volume : Measure 𝔼[m + 2]).toSphere := (by fun_prop : Continuous _).integrable_toSphere
    have hpart_sum :
        (∫ ζ : 𝕊[m + 2],
            Complex.exp (Complex.I * (lam : ℂ) * (⟪(θ : 𝔼[m + 2]), (ζ : 𝔼[m + 2])⟫_ℝ : ℂ)) * g ζ
            ∂(volume : Measure 𝔼[m + 2]).toSphere) =
          (∫ ζ : 𝕊[m + 2],
              Complex.exp (Complex.I * (lam : ℂ) * (⟪(θ : 𝔼[m + 2]), (ζ : 𝔼[m + 2])⟫_ℝ : ℂ)) *
                (northCutoff ⟪(θ : 𝔼[m + 2]), (ζ : 𝔼[m + 2])⟫_ℝ : ℂ) * g ζ
              ∂(volume : Measure 𝔼[m + 2]).toSphere) +
            (∫ ζ : 𝕊[m + 2],
              Complex.exp (Complex.I * (lam : ℂ) * (⟪(θ : 𝔼[m + 2]), (ζ : 𝔼[m + 2])⟫_ℝ : ℂ)) *
                (northCutoff (-⟪(θ : 𝔼[m + 2]), (ζ : 𝔼[m + 2])⟫_ℝ) : ℂ) * g ζ
              ∂(volume : Measure 𝔼[m + 2]).toSphere) := by
      rw [← integral_add hint_n hint_s]
      refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
      have h1 : ((northCutoff ⟪(θ : 𝔼[m + 2]), (ζ : 𝔼[m + 2])⟫_ℝ : ℝ) : ℂ) +
          ((northCutoff (-⟪(θ : 𝔼[m + 2]), (ζ : 𝔼[m + 2])⟫_ℝ) : ℝ) : ℂ) = 1 := by
        exact_mod_cast northCutoff_add_neg ⟪(θ : 𝔼[m + 2]), (ζ : 𝔼[m + 2])⟫_ℝ
      linear_combination (norm := ring)
        -(Complex.exp (Complex.I * (lam : ℂ) * (⟪(θ : 𝔼[m + 2]), (ζ : 𝔼[m + 2])⟫_ℝ : ℂ)) *
          g ζ * h1)
    rw [hpart_sum, show ((m + 2 : ℕ) : ℝ) - 1 = (m : ℝ) + 1 by push_cast; ring,
      show ((m + 2 : ℕ) : ℝ) + 1 = (m : ℝ) + 3 by push_cast; ring]
    let In := ∫ ζ : 𝕊[m + 2],
      Complex.exp (Complex.I * (lam : ℂ) * (⟪(θ : 𝔼[m + 2]), (ζ : 𝔼[m + 2])⟫_ℝ : ℂ)) *
        (northCutoff ⟪(θ : 𝔼[m + 2]), (ζ : 𝔼[m + 2])⟫_ℝ : ℂ) * g ζ
      ∂(volume : Measure 𝔼[m + 2]).toSphere
    let Is := ∫ ζ : 𝕊[m + 2],
      Complex.exp (Complex.I * (lam : ℂ) * (⟪(θ : 𝔼[m + 2]), (ζ : 𝔼[m + 2])⟫_ℝ : ℂ)) *
        (northCutoff (-⟪(θ : 𝔼[m + 2]), (ζ : 𝔼[m + 2])⟫_ℝ) : ℂ) * g ζ
      ∂(volume : Measure 𝔼[m + 2]).toSphere
    let Ln := (((2 * Real.pi / lam) ^ (((m : ℝ) + 1) / 2) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((lam - Real.pi * ((m : ℝ) + 1) / 4 : ℝ) : ℂ)) * g θ
    let Ls := (((2 * Real.pi / lam) ^ (((m : ℝ) + 1) / 2) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((lam - Real.pi * ((m : ℝ) + 1) / 4 : ℝ) : ℂ)) * g (-θ)
    change ‖(In + Is) - (((2 * Real.pi / lam) ^ (((m : ℝ) + 1) / 2) : ℝ) : ℂ) * (_ + _)‖ ≤ _
    rw [show (In + Is) - (((2 * Real.pi / lam) ^ (((m : ℝ) + 1) / 2) : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((lam - Real.pi * ((m : ℝ) + 1) / 4 : ℝ) : ℂ)) * g θ +
            Complex.exp (-Complex.I * ((lam - Real.pi * ((m : ℝ) + 1) / 4 : ℝ) : ℂ)) * g (-θ)) =
        (In - Ln) + (Is - Ls) by dsimp only [Ln, Ls]; ring]
    exact (norm_add_le _ _).trans ((add_le_add hnorth hsouth).trans_eq (by ring))

end Papers.arxiv_2410_20093
