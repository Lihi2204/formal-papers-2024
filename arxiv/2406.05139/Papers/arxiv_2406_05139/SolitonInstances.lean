module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Kazan, Mustafa Altın, "A Geometric
   Application of Soliton Surfaces associated with the Betchov-Da Rios Equation using an
   Extended Darboux Frame Field in $E^{4}$", arXiv:2406.05139 (v1),
   https://arxiv.org/abs/2406.05139. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05139.CylinderHelix
public import Papers.arxiv_2406_05139.Defs
public import Papers.arxiv_2406_05139.EllipsoidCurve
public import Papers.arxiv_2406_05139.RotatingCurve

/-!
# Concrete Betchov–Da Rios Soliton Surface Instances in $\mathbb{R}^4$

This module instantiates under standard Lean axioms four smooth families and examples of
Betchov–Da Rios soliton surfaces in $\mathbb{R}^4$ as genuine `BetchovDaRiosED2Surface` objects
and evaluates their extended Darboux frame fields `(T, E, D, N)`, curvature invariants
`(kn, kg2, tg1)`, and $v$-derivative connection coefficients `(a12, a13, a14, a23, a24, a34)` for
Ahmet Kazan and Mustafa Altın, arXiv:2406.05139v1:

1. **Cylindrical-helix soliton (`exampleBDRSurface`)**: global soliton on `Set.univ` along the
   elliptic cylinder $(x_0 + x_1)^2 + 2 x_2^2 - 1 = 0$, also shown equal to its canonical
   `BetchovDaRiosED2Surface.ofImmersedHypersurface` construction, with constant curvatures
   $(-1/\sqrt{2}, 0, 1/\sqrt{2})$ and vanishing $v$-connection coefficients.
2. **Outward 3-ellipsoid soliton (`ellipsoidBDRSurface`)**: global family ($0 < w_1 < w_2$) on
   `Set.univ` with $v$-dependent curvatures $\kappa_n < 0$, $\kappa_g^2 < 0$, $\tau_g^1 > 0$.
3. **Inward 3-ellipsoid soliton (`ellipsoidInwardBDRSurface`)**: global inward-normal counterpart
   ($N^- = -N$) on `Set.univ` with $\kappa_n > 0$, $\kappa_g^2 > 0$, $\tau_g^1 < 0$.
4. **Smooth rotating-curve soliton (`rotatingBDRSurface`)**: soliton on `rotatingDomain` with
   $\kappa_g^2 \equiv 0$ and basepoint values $\kappa_n = -1$, $\tau_g^1 = 1$, $a_{23} = 0$,
   $a_{34} = 1$ at `rotatingOrigin`.

## Main declarations

* `Papers.arxiv_2406_05139.exampleBDRSurface`, `exampleBDRSurface_eq_ofImmersedHypersurface`.
* `Papers.arxiv_2406_05139.ellipsoidBDRSurface`, `ellipsoidInwardBDRSurface`.
* `Papers.arxiv_2406_05139.rotatingBDRSurface`, `rotatingBDRSurface_a23_rotatingOrigin`,
  `rotatingBDRSurface_a34_rotatingOrigin`.

## Source correspondence & errata

* Section 2 & Section 6 (`arXiv:2406.05139v1`, lines 195–600 and 1557–1661); see
  `README.md#formalization-notes` for boundary and sign-branch witnesses in Sections 4–5.
-/

public section

open Matrix WithLp
open scoped ContDiff Matrix Real RealInnerProductSpace

noncomputable section
namespace Papers.arxiv_2406_05139

/-! ### Private Slice-Derivative and `u`-Independent Curvature Helpers -/

section PrivateHelpers
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma partialU_eq_slice_deriv (f : EuclideanSpace ℝ (Fin 2) → F)
    (p : EuclideanSpace ℝ (Fin 2)) :
    partialU f p = deriv (fun s ↦ f (toLp 2 ![s, p 1])) (p 0) := by rw [partialU_def]; congr 1
private lemma partialUU_eq_slice_deriv2 (f : EuclideanSpace ℝ (Fin 2) → F)
    (p : EuclideanSpace ℝ (Fin 2)) :
    partialUU f p = deriv (fun u ↦ deriv (fun s ↦ f (toLp 2 ![s, p 1])) u) (p 0) := by
  rw [partialUU_def, partialU_def, show (fun u ↦ partialU f (pt2 u (p 1))) =
      fun u ↦ deriv (fun s ↦ f (toLp 2 ![s, p 1])) u from
    funext fun u ↦ by simp only [partialU_eq_slice_deriv, pt2_zero, pt2_one]]
private lemma partialUUU_eq_slice_deriv3 (f : EuclideanSpace ℝ (Fin 2) → F)
    (p : EuclideanSpace ℝ (Fin 2)) : partialUUU f p =
      deriv (fun u ↦ deriv (fun w ↦ deriv (fun s ↦ f (toLp 2 ![s, p 1])) w) u) (p 0) := by
  rw [partialUUU_def, partialU_def, show (fun u ↦ partialUU f (pt2 u (p 1))) =
      fun u ↦ deriv (fun w ↦ deriv (fun s ↦ f (toLp 2 ![s, p 1])) w) u from
    funext fun u ↦ by simp only [partialUU_eq_slice_deriv2, pt2_zero, pt2_one]]
private lemma partialV_eq_slice_deriv (f : EuclideanSpace ℝ (Fin 2) → F)
    (p : EuclideanSpace ℝ (Fin 2)) :
    partialV f p = deriv (fun t ↦ f (toLp 2 ![p 0, t])) (p 1) := by rw [partialV_def]; congr 1

private lemma partialU_eq_zero_of_v_only {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ∀ u₁ u₂ v, f (pt2 u₁ v) = f (pt2 u₂ v)) : partialU f = fun _ ↦ 0 :=
  funext fun p ↦ by
    rw [partialU_def, show (fun u ↦ f (pt2 u (p 1))) = fun _ ↦ f (pt2 0 (p 1)) from
      funext fun u ↦ hf u 0 (p 1), deriv_const]

private lemma coeffs_of_u_independent (S : BetchovDaRiosED2Surface)
    (hkn : ∀ u₁ u₂ v, S.kn (pt2 u₁ v) = S.kn (pt2 u₂ v))
    (hkg2 : ∀ u₁ u₂ v, S.kg2 (pt2 u₁ v) = S.kg2 (pt2 u₂ v))
    (htg1 : ∀ u₁ u₂ v, S.tg1 (pt2 u₁ v) = S.tg1 (pt2 u₂ v))
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ S.domain) :
    S.a13 p = 0 ∧ S.a24 p = 0 ∧ S.a23 p = 0 ∧ S.a34 p = S.kn p * S.tg1 p * S.kg2 p ^ 2 := by
  have hkn1 := partialU_eq_zero_of_v_only hkn
  have hkn2 : partialUU S.kn = fun _ ↦ 0 := funext fun _ ↦ by
    rw [partialUU_def, hkn1, partialU_const]
  have hkn3 : partialUUU S.kn = fun _ ↦ 0 := funext fun _ ↦ by
    rw [partialUUU_def, hkn2, partialU_const]
  have hkg1 := partialU_eq_zero_of_v_only hkg2; have htg1' := partialU_eq_zero_of_v_only htg1
  have htg2 : partialUU S.tg1 = fun _ ↦ 0 := funext fun _ ↦ by
    rw [partialUU_def, htg1', partialU_const]
  have htg3 : partialUUU S.tg1 = fun _ ↦ 0 := funext fun _ ↦ by
    rw [partialUUU_def, htg2, partialU_const]
  refine ⟨by rw [S.a13_def, hkn1, htg1']; ring,
    by rw [S.a24_def, hkn1, hkg1, htg1']; ring, ?_, ?_⟩
  · have hnum : S.a23Num p = 0 := by
      rw [S.a23Num_def, hkn1, hkn2, hkn3, hkg1, htg1', htg2, htg3]; ring
    rw [S.a23_def, hnum, neg_zero, zero_div]
  · rw [S.a34_def, hkn1, hkn2, htg1', htg2]; have hkn0 := S.kn_ne_zero hp; field_simp [hkn0]; ring

private lemma gramSchmidtED2E_neg_left (N T v : EuclideanSpace ℝ (Fin 4)) :
    gramSchmidtED2E (-N) T v = gramSchmidtED2E N T v := by
  have hraw : gramSchmidtED2Raw (-N) T v = gramSchmidtED2Raw N T v := by
    rw [gramSchmidtED2Raw_def, gramSchmidtED2Raw_def, inner_neg_right, smul_neg, neg_smul,
      neg_neg]
  rw [gramSchmidtED2E_def, gramSchmidtED2E_def, hraw]
end PrivateHelpers

/-! ### 1. Cylindrical-Helix Betchov–Da Rios Soliton Surface (`exampleBDRSurface`) -/

/-- Global cylindrical-helix Betchov–Da Rios soliton surface in $\mathbb{R}^4$ on `Set.univ`,
equipped with its extended Darboux frame `(exampleT, exampleE, exampleD, exampleN)` along the
regular elliptic cylinder $(x_0 + x_1)^2 + 2 x_2^2 - 1 = 0$. -/
def exampleBDRSurface : BetchovDaRiosED2Surface :=
  { domain := Set.univ, isOpen_domain := isOpen_univ
    Ω := exampleSoliton, E := exampleE, N := exampleN
    contDiffOn_omega := contDiff_exampleSoliton.contDiffOn
    contDiffOn_N := contDiff_exampleN.contDiffOn
    unit_T := fun p _ ↦ by rw [partialU_exampleSoliton]; exact norm_exampleT p
    unit_N := fun p _ ↦ norm_exampleN p
    orth_TN := fun p _ ↦ by rw [partialU_exampleSoliton]; exact inner_exampleT_exampleN p
    linDep_accel := fun p _ ↦ not_linearIndependent_example_accel p
    linIndep_jerk := fun p _ ↦ linearIndependent_example_jerk p
    e_eq_gramSchmidt := fun p _ ↦ exampleE_eq_gramSchmidt p
    bdr_eq := exampleSoliton_isBetchovDaRios }

section ExampleSurface
@[simp, grind =] theorem exampleBDRSurface_domain : exampleBDRSurface.domain = Set.univ := by rfl
@[simp, grind =] theorem exampleBDRSurface_omega : exampleBDRSurface.Ω = exampleSoliton := by rfl
@[simp, grind =] theorem exampleBDRSurface_E : exampleBDRSurface.E = exampleE := by rfl
@[simp, grind =] theorem exampleBDRSurface_N : exampleBDRSurface.N = exampleN := by rfl
theorem mem_exampleBDRSurface_domain (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ exampleBDRSurface.domain := by rw [exampleBDRSurface_domain]; exact Set.mem_univ p

/-- Agreement of `exampleBDRSurface` with `BetchovDaRiosED2Surface.ofImmersedHypersurface` built
from the global elliptic-cylinder immersion `isOrientedHypersurfaceNormalOn_exampleCylinder` and
parameter lift `exampleCylinderLift`. -/
theorem exampleBDRSurface_eq_ofImmersedHypersurface :
    exampleBDRSurface = BetchovDaRiosED2Surface.ofImmersedHypersurface
      isOrientedHypersurfaceNormalOn_exampleCylinder Set.univ isOpen_univ exampleCylinderLift
      exampleSoliton exampleN contDiff_exampleCylinderLift.contDiffOn (fun _ _ ↦ Set.mem_univ _)
      (fun p _ ↦ (exampleCylinderImmersion_comp_lift p).symm)
      (fun p _ ↦ exampleN_eq_hypersurfaceNormal p)
      (fun p _ ↦ by rw [partialU_exampleSoliton]; exact norm_exampleT p)
      (fun p _ ↦ not_linearIndependent_example_accel p)
      (fun p _ ↦ linearIndependent_example_jerk p) exampleSoliton_isBetchovDaRios := by
  refine BetchovDaRiosED2Surface.ext ?_ ?_ ?_ ?_
  · rw [exampleBDRSurface_domain, BetchovDaRiosED2Surface.ofImmersedHypersurface_domain]
  · rw [exampleBDRSurface_omega, BetchovDaRiosED2Surface.ofImmersedHypersurface_omega]
  · funext p; rw [exampleBDRSurface_E, BetchovDaRiosED2Surface.ofImmersedHypersurface_E]
    exact exampleE_eq_gramSchmidt p
  · rw [exampleBDRSurface_N, BetchovDaRiosED2Surface.ofImmersedHypersurface_N]

@[simp, grind =] theorem exampleBDRSurface_T : exampleBDRSurface.T = exampleT :=
  funext fun p ↦ (exampleBDRSurface.T_def p).trans (partialU_exampleSoliton p)
@[simp, grind =] theorem exampleBDRSurface_D : exampleBDRSurface.D = exampleD :=
  funext fun _ ↦ by
    rw [BetchovDaRiosED2Surface.D_def, exampleBDRSurface_N, exampleBDRSurface_T,
      exampleBDRSurface_E, exampleD_eq_tripleCross4]
@[simp, grind =] theorem exampleBDRSurface_kn (p : EuclideanSpace ℝ (Fin 2)) :
    exampleBDRSurface.kn p = -1 / √2 := by
  rw [BetchovDaRiosED2Surface.kn_def, exampleBDRSurface_T, exampleBDRSurface_N,
    partialU_exampleT, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_exampleN,
    one_pow, mul_one]
@[simp, grind =] theorem exampleBDRSurface_kg2 (p : EuclideanSpace ℝ (Fin 2)) :
    exampleBDRSurface.kg2 p = 0 := by
  rw [BetchovDaRiosED2Surface.kg2_def, exampleBDRSurface_E, exampleBDRSurface_D,
    partialU_exampleE, real_inner_smul_left, real_inner_comm, inner_exampleD_exampleN, mul_zero]
@[simp, grind =] theorem exampleBDRSurface_tg1 (p : EuclideanSpace ℝ (Fin 2)) :
    exampleBDRSurface.tg1 p = 1 / √2 := by
  rw [BetchovDaRiosED2Surface.tg1_def, exampleBDRSurface_E, exampleBDRSurface_N,
    partialU_exampleE, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_exampleN,
    one_pow, mul_one]
theorem exampleBDRSurface_kn_eq : exampleBDRSurface.kn = exampleKappaN :=
  funext fun p ↦ (exampleBDRSurface_kn p).trans (exampleKappaN_apply p).symm
theorem exampleBDRSurface_kg2_eq : exampleBDRSurface.kg2 = exampleKappaG2 :=
  funext fun p ↦ (exampleBDRSurface_kg2 p).trans (exampleKappaG2_apply p).symm
theorem exampleBDRSurface_tg1_eq : exampleBDRSurface.tg1 = exampleTauG1 :=
  funext fun p ↦ (exampleBDRSurface_tg1 p).trans (exampleTauG1_apply p).symm

private lemma exampleBDRSurface_u_indep_coeffs (p : EuclideanSpace ℝ (Fin 2)) :
    exampleBDRSurface.a13 p = 0 ∧ exampleBDRSurface.a24 p = 0 ∧ exampleBDRSurface.a23 p = 0 ∧
      exampleBDRSurface.a34 p =
        exampleBDRSurface.kn p * exampleBDRSurface.tg1 p * exampleBDRSurface.kg2 p ^ 2 :=
  coeffs_of_u_independent exampleBDRSurface (fun _ _ _ ↦ by simp only [exampleBDRSurface_kn])
    (fun _ _ _ ↦ by simp only [exampleBDRSurface_kg2])
    (fun _ _ _ ↦ by simp only [exampleBDRSurface_tg1]) (mem_exampleBDRSurface_domain p)

@[simp, grind =] theorem exampleBDRSurface_a12 (p : EuclideanSpace ℝ (Fin 2)) :
    exampleBDRSurface.a12 p = 0 := by
  rw [BetchovDaRiosED2Surface.a12_def, exampleBDRSurface_kg2, mul_zero]
@[simp, grind =] theorem exampleBDRSurface_a13 (p : EuclideanSpace ℝ (Fin 2)) :
    exampleBDRSurface.a13 p = 0 := (exampleBDRSurface_u_indep_coeffs p).1
theorem exampleBDRSurface_a14 (p : EuclideanSpace ℝ (Fin 2)) :
    exampleBDRSurface.a14 p = 0 := exampleBDRSurface.a14_apply p
@[simp, grind =] theorem exampleBDRSurface_a23 (p : EuclideanSpace ℝ (Fin 2)) :
    exampleBDRSurface.a23 p = 0 := (exampleBDRSurface_u_indep_coeffs p).2.2.1
@[simp, grind =] theorem exampleBDRSurface_a24 (p : EuclideanSpace ℝ (Fin 2)) :
    exampleBDRSurface.a24 p = 0 := (exampleBDRSurface_u_indep_coeffs p).2.1
@[simp, grind =] theorem exampleBDRSurface_a34 (p : EuclideanSpace ℝ (Fin 2)) :
    exampleBDRSurface.a34 p = 0 := by
  rw [(exampleBDRSurface_u_indep_coeffs p).2.2.2, exampleBDRSurface_kg2]; ring
end ExampleSurface

/-! ### 2. Outward-Oriented 3-Ellipsoid Soliton Family (`ellipsoidBDRSurface`) -/

section EllipsoidHelpers
private lemma ellipsoid_linDep_accel {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw : w₁ < w₂)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ¬ LinearIndependent ℝ ![ellipsoidN w₁ w₂ p, partialU (ellipsoidSoliton w₁ w₂) p,
      partialUU (ellipsoidSoliton w₁ w₂) p] := by
  rw [← tripleCross4_eq_zero_iff_not_linearIndependent, partialUU_eq_slice_deriv2,
    deriv2_ellipsoidSoliton_u hw₁ hw, tripleCross4_smul_right, tripleCross4_self_outer, smul_zero]

private lemma ellipsoid_tripleCross_jerk {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw : w₁ < w₂)
    (p : EuclideanSpace ℝ (Fin 2)) :
    tripleCross4 (ellipsoidN w₁ w₂ p) (partialU (ellipsoidSoliton w₁ w₂) p)
      (partialUUU (ellipsoidSoliton w₁ w₂) p) =
      (-(ellipsoidKappaN w₁ w₂ p * ellipsoidTauG1 w₁ w₂ p)) • ellipsoidD w₁ w₂ p := by
  rw [partialU_eq_slice_deriv, deriv_ellipsoidSoliton_u hw₁ hw, partialUUU_eq_slice_deriv3,
    deriv3_ellipsoidSoliton_u hw₁ hw, tripleCross4_sub_right, tripleCross4_smul_right,
    tripleCross4_smul_right, tripleCross4_self_right, smul_zero, zero_sub, ← neg_smul,
    tripleCross4_def, ellipsoidD_eq_tripleCross]

private lemma ellipsoid_linIndep_jerk {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw : w₁ < w₂)
    (p : EuclideanSpace ℝ (Fin 2)) :
    LinearIndependent ℝ ![ellipsoidN w₁ w₂ p, partialU (ellipsoidSoliton w₁ w₂) p,
      partialUUU (ellipsoidSoliton w₁ w₂) p] := by
  rw [← tripleCross4_ne_zero_iff_linearIndependent, ellipsoid_tripleCross_jerk hw₁ hw]
  obtain ⟨hkn, _, htg⟩ := ellipsoidCurvatures_ne_zero hw₁ hw p
  refine smul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hkn htg)) fun hD0 ↦ ?_
  have hn := norm_ellipsoidD hw₁ hw p; rw [hD0, norm_zero] at hn; norm_num at hn
end EllipsoidHelpers

/-- Outward-oriented smooth two-frequency 3-ellipsoid Betchov–Da Rios soliton surface in
$\mathbb{R}^4$ ($0 < w_1 < w_2$) on `Set.univ`. -/
def ellipsoidBDRSurface (w₁ w₂ : ℝ) (hw₁ : 0 < w₁) (hw : w₁ < w₂) : BetchovDaRiosED2Surface :=
  { domain := Set.univ, isOpen_domain := isOpen_univ
    Ω := ellipsoidSoliton w₁ w₂, E := ellipsoidE w₁ w₂, N := ellipsoidN w₁ w₂
    contDiffOn_omega := (contDiff_ellipsoidSoliton w₁ w₂).contDiffOn
    contDiffOn_N := (contDiff_ellipsoidFrame hw₁ hw).2.2.2.contDiffOn
    unit_T := fun p _ ↦ by
      rw [partialU_eq_slice_deriv]; exact norm_deriv_ellipsoidSoliton_u hw₁ hw p
    unit_N := fun p _ ↦ norm_ellipsoidN hw₁ hw p
    orth_TN := fun p _ ↦ by
      rw [partialU_eq_slice_deriv, deriv_ellipsoidSoliton_u hw₁ hw]
      exact inner_ellipsoidT_ellipsoidN w₁ w₂ p
    linDep_accel := fun p _ ↦ ellipsoid_linDep_accel hw₁ hw p
    linIndep_jerk := fun p _ ↦ ellipsoid_linIndep_jerk hw₁ hw p
    e_eq_gramSchmidt := fun p _ ↦ by
      rw [gramSchmidtED2E_def, gramSchmidtED2Raw_def, partialU_eq_slice_deriv,
        deriv_ellipsoidSoliton_u hw₁ hw, partialUUU_eq_slice_deriv3]
      exact (ellipsoidE_eq_gramSchmidt hw₁ hw p).symm
    bdr_eq := fun p _ ↦ by
      rw [partialV_eq_slice_deriv, tripleCross4_def, partialU_eq_slice_deriv,
        partialUU_eq_slice_deriv2, partialUUU_eq_slice_deriv3]
      exact ellipsoidSoliton_betchovDaRios hw₁ hw p }

section EllipsoidOutward
variable (w₁ w₂ : ℝ) (hw₁ : 0 < w₁) (hw : w₁ < w₂) (p : EuclideanSpace ℝ (Fin 2))
@[simp, grind =] theorem ellipsoidBDRSurface_domain :
    (ellipsoidBDRSurface w₁ w₂ hw₁ hw).domain = Set.univ := by rfl
@[simp, grind =] theorem ellipsoidBDRSurface_omega :
    (ellipsoidBDRSurface w₁ w₂ hw₁ hw).Ω = ellipsoidSoliton w₁ w₂ := by rfl
@[simp, grind =] theorem ellipsoidBDRSurface_E :
    (ellipsoidBDRSurface w₁ w₂ hw₁ hw).E = ellipsoidE w₁ w₂ := by rfl
@[simp, grind =] theorem ellipsoidBDRSurface_N :
    (ellipsoidBDRSurface w₁ w₂ hw₁ hw).N = ellipsoidN w₁ w₂ := by rfl
theorem mem_ellipsoidBDRSurface_domain : p ∈ (ellipsoidBDRSurface w₁ w₂ hw₁ hw).domain := by
  rw [ellipsoidBDRSurface_domain]; exact Set.mem_univ p
@[simp, grind =] theorem ellipsoidBDRSurface_T :
    (ellipsoidBDRSurface w₁ w₂ hw₁ hw).T = ellipsoidT w₁ w₂ := funext fun _ ↦ by
  rw [BetchovDaRiosED2Surface.T_def, ellipsoidBDRSurface_omega, partialU_eq_slice_deriv,
    deriv_ellipsoidSoliton_u hw₁ hw]
@[simp, grind =] theorem ellipsoidBDRSurface_D :
    (ellipsoidBDRSurface w₁ w₂ hw₁ hw).D = ellipsoidD w₁ w₂ := funext fun _ ↦ by
  rw [BetchovDaRiosED2Surface.D_def, ellipsoidBDRSurface_N, ellipsoidBDRSurface_T,
    ellipsoidBDRSurface_E, tripleCross4_def, ellipsoidD_eq_tripleCross]
@[simp, grind =] theorem ellipsoidBDRSurface_kn :
    (ellipsoidBDRSurface w₁ w₂ hw₁ hw).kn = ellipsoidKappaN w₁ w₂ := funext fun _ ↦ by
  rw [BetchovDaRiosED2Surface.kn_def, ellipsoidBDRSurface_T, ellipsoidBDRSurface_N,
    partialU_eq_slice_deriv, deriv_ellipsoidT_u hw₁ hw, real_inner_smul_left,
    real_inner_self_eq_norm_sq, norm_ellipsoidN hw₁ hw, one_pow, mul_one]
@[simp, grind =] theorem ellipsoidBDRSurface_kg2 :
    (ellipsoidBDRSurface w₁ w₂ hw₁ hw).kg2 = ellipsoidKappaG2 w₁ w₂ := funext fun q ↦ by
  rw [BetchovDaRiosED2Surface.kg2_def, ellipsoidBDRSurface_E, ellipsoidBDRSurface_D,
    partialU_eq_slice_deriv, deriv_ellipsoidE_u hw₁ hw, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, norm_ellipsoidD hw₁ hw,
    real_inner_comm (ellipsoidD w₁ w₂ q) (ellipsoidN w₁ w₂ q), inner_ellipsoidD_ellipsoidN]
  ring
@[simp, grind =] theorem ellipsoidBDRSurface_tg1 :
    (ellipsoidBDRSurface w₁ w₂ hw₁ hw).tg1 = ellipsoidTauG1 w₁ w₂ := funext fun _ ↦ by
  rw [BetchovDaRiosED2Surface.tg1_def, ellipsoidBDRSurface_E, ellipsoidBDRSurface_N,
    partialU_eq_slice_deriv, deriv_ellipsoidE_u hw₁ hw, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, inner_ellipsoidD_ellipsoidN, real_inner_self_eq_norm_sq,
    norm_ellipsoidN hw₁ hw]; ring
theorem ellipsoidBDRSurface_kn_apply :
    (ellipsoidBDRSurface w₁ w₂ hw₁ hw).kn p = ellipsoidKappaN w₁ w₂ p := by
  rw [ellipsoidBDRSurface_kn]
theorem ellipsoidBDRSurface_kg2_apply :
    (ellipsoidBDRSurface w₁ w₂ hw₁ hw).kg2 p = ellipsoidKappaG2 w₁ w₂ p := by
  rw [ellipsoidBDRSurface_kg2]
theorem ellipsoidBDRSurface_tg1_apply :
    (ellipsoidBDRSurface w₁ w₂ hw₁ hw).tg1 p = ellipsoidTauG1 w₁ w₂ p := by
  rw [ellipsoidBDRSurface_tg1]
/-- Strict negativity of the normal curvature of `ellipsoidBDRSurface` on $\mathbb{R}^2$. -/
theorem ellipsoidBDRSurface_kn_neg : (ellipsoidBDRSurface w₁ w₂ hw₁ hw).kn p < 0 := by
  rw [ellipsoidBDRSurface_kn]; exact ellipsoidKappaN_neg hw₁ hw p
/-- Strict negativity of `kg2` on `ellipsoidBDRSurface` everywhere on $\mathbb{R}^2$. -/
theorem ellipsoidBDRSurface_kg2_neg : (ellipsoidBDRSurface w₁ w₂ hw₁ hw).kg2 p < 0 := by
  rw [ellipsoidBDRSurface_kg2]; exact ellipsoidKappaG2_neg hw₁ hw p
/-- Strict positivity of `tg1` on `ellipsoidBDRSurface` everywhere on $\mathbb{R}^2$. -/
theorem ellipsoidBDRSurface_tg1_pos : 0 < (ellipsoidBDRSurface w₁ w₂ hw₁ hw).tg1 p := by
  rw [ellipsoidBDRSurface_tg1]; exact ellipsoidTauG1_pos hw₁ hw p

private lemma ellipsoidBDRSurface_u_indep_coeffs :
    (ellipsoidBDRSurface w₁ w₂ hw₁ hw).a13 p = 0 ∧ (ellipsoidBDRSurface w₁ w₂ hw₁ hw).a24 p = 0 ∧
      (ellipsoidBDRSurface w₁ w₂ hw₁ hw).a23 p = 0 ∧ (ellipsoidBDRSurface w₁ w₂ hw₁ hw).a34 p =
        (ellipsoidBDRSurface w₁ w₂ hw₁ hw).kn p * (ellipsoidBDRSurface w₁ w₂ hw₁ hw).tg1 p *
          (ellipsoidBDRSurface w₁ w₂ hw₁ hw).kg2 p ^ 2 :=
  coeffs_of_u_independent (ellipsoidBDRSurface w₁ w₂ hw₁ hw)
    (fun _ _ _ ↦ by simp only [ellipsoidBDRSurface_kn, ellipsoidKappaN_apply, pt2_one])
    (fun _ _ _ ↦ by simp only [ellipsoidBDRSurface_kg2, ellipsoidKappaG2_apply, pt2_one])
    (fun _ _ _ ↦ by simp only [ellipsoidBDRSurface_tg1, ellipsoidTauG1_apply, pt2_one])
    (mem_ellipsoidBDRSurface_domain w₁ w₂ hw₁ hw p)

@[simp, grind =] theorem ellipsoidBDRSurface_a12 : (ellipsoidBDRSurface w₁ w₂ hw₁ hw).a12 p =
    -(ellipsoidKappaN w₁ w₂ p) ^ 2 * ellipsoidTauG1 w₁ w₂ p * ellipsoidKappaG2 w₁ w₂ p := by
  rw [BetchovDaRiosED2Surface.a12_def, ellipsoidBDRSurface_kn, ellipsoidBDRSurface_tg1,
    ellipsoidBDRSurface_kg2]
@[simp, grind =] theorem ellipsoidBDRSurface_a13 :
    (ellipsoidBDRSurface w₁ w₂ hw₁ hw).a13 p = 0 :=
  (ellipsoidBDRSurface_u_indep_coeffs w₁ w₂ hw₁ hw p).1
theorem ellipsoidBDRSurface_a14 : (ellipsoidBDRSurface w₁ w₂ hw₁ hw).a14 p = 0 :=
  (ellipsoidBDRSurface w₁ w₂ hw₁ hw).a14_apply p
@[simp, grind =] theorem ellipsoidBDRSurface_a23 :
    (ellipsoidBDRSurface w₁ w₂ hw₁ hw).a23 p = 0 :=
  (ellipsoidBDRSurface_u_indep_coeffs w₁ w₂ hw₁ hw p).2.2.1
@[simp, grind =] theorem ellipsoidBDRSurface_a24 :
    (ellipsoidBDRSurface w₁ w₂ hw₁ hw).a24 p = 0 :=
  (ellipsoidBDRSurface_u_indep_coeffs w₁ w₂ hw₁ hw p).2.1
@[simp, grind =] theorem ellipsoidBDRSurface_a34 : (ellipsoidBDRSurface w₁ w₂ hw₁ hw).a34 p =
    ellipsoidKappaN w₁ w₂ p * ellipsoidTauG1 w₁ w₂ p * (ellipsoidKappaG2 w₁ w₂ p) ^ 2 := by
  rw [(ellipsoidBDRSurface_u_indep_coeffs w₁ w₂ hw₁ hw p).2.2.2, ellipsoidBDRSurface_kn,
    ellipsoidBDRSurface_tg1, ellipsoidBDRSurface_kg2]
end EllipsoidOutward

/-! ### 3. Inward-Oriented 3-Ellipsoid Soliton Family (`ellipsoidInwardBDRSurface`) -/

/-- Inward-oriented smooth two-frequency 3-ellipsoid Betchov–Da Rios soliton surface in
$\mathbb{R}^4$ ($0 < w_1 < w_2$) on `Set.univ`, equipped with inward hypersurface normal
`ellipsoidNNeg w₁ w₂ = -ellipsoidN w₁ w₂`. -/
def ellipsoidInwardBDRSurface (w₁ w₂ : ℝ) (hw₁ : 0 < w₁) (hw : w₁ < w₂) :
    BetchovDaRiosED2Surface :=
  { domain := Set.univ, isOpen_domain := isOpen_univ
    Ω := ellipsoidSoliton w₁ w₂, E := ellipsoidE w₁ w₂, N := ellipsoidNNeg w₁ w₂
    contDiffOn_omega := (contDiff_ellipsoidSoliton w₁ w₂).contDiffOn
    contDiffOn_N := (contDiff_ellipsoidNNeg hw₁ hw).contDiffOn
    unit_T := (ellipsoidBDRSurface w₁ w₂ hw₁ hw).unit_T
    unit_N := fun p _ ↦ norm_ellipsoidNNeg hw₁ hw p
    orth_TN := fun p _ ↦ by
      rw [partialU_eq_slice_deriv, deriv_ellipsoidSoliton_u hw₁ hw, ellipsoidNNeg_def,
        inner_neg_right, inner_ellipsoidT_ellipsoidN, neg_zero]
    linDep_accel := fun p _ ↦ by
      rw [← tripleCross4_eq_zero_iff_not_linearIndependent, ellipsoidNNeg_def,
        tripleCross4_neg_left, neg_eq_zero, tripleCross4_eq_zero_iff_not_linearIndependent]
      exact ellipsoid_linDep_accel hw₁ hw p
    linIndep_jerk := fun p _ ↦ by
      rw [← tripleCross4_ne_zero_iff_linearIndependent, ellipsoidNNeg_def, tripleCross4_neg_left,
        neg_ne_zero, tripleCross4_ne_zero_iff_linearIndependent]
      exact ellipsoid_linIndep_jerk hw₁ hw p
    e_eq_gramSchmidt := fun p hp ↦ by
      rw [ellipsoidNNeg_def, gramSchmidtED2E_neg_left]
      exact (ellipsoidBDRSurface w₁ w₂ hw₁ hw).e_eq_gramSchmidt p hp
    bdr_eq := (ellipsoidBDRSurface w₁ w₂ hw₁ hw).bdr_eq }

section EllipsoidInward
variable (w₁ w₂ : ℝ) (hw₁ : 0 < w₁) (hw : w₁ < w₂) (p : EuclideanSpace ℝ (Fin 2))
@[simp, grind =] theorem ellipsoidInwardBDRSurface_domain :
    (ellipsoidInwardBDRSurface w₁ w₂ hw₁ hw).domain = Set.univ := by rfl
@[simp, grind =] theorem ellipsoidInwardBDRSurface_omega :
    (ellipsoidInwardBDRSurface w₁ w₂ hw₁ hw).Ω = ellipsoidSoliton w₁ w₂ := by rfl
@[simp, grind =] theorem ellipsoidInwardBDRSurface_E :
    (ellipsoidInwardBDRSurface w₁ w₂ hw₁ hw).E = ellipsoidE w₁ w₂ := by rfl
@[simp, grind =] theorem ellipsoidInwardBDRSurface_N :
    (ellipsoidInwardBDRSurface w₁ w₂ hw₁ hw).N = ellipsoidNNeg w₁ w₂ := by rfl
theorem mem_ellipsoidInwardBDRSurface_domain :
    p ∈ (ellipsoidInwardBDRSurface w₁ w₂ hw₁ hw).domain := by
  rw [ellipsoidInwardBDRSurface_domain]; exact Set.mem_univ p
@[simp, grind =] theorem ellipsoidInwardBDRSurface_T :
    (ellipsoidInwardBDRSurface w₁ w₂ hw₁ hw).T = ellipsoidT w₁ w₂ := funext fun _ ↦ by
  rw [BetchovDaRiosED2Surface.T_def, ellipsoidInwardBDRSurface_omega, partialU_eq_slice_deriv,
    deriv_ellipsoidSoliton_u hw₁ hw]
@[simp, grind =] theorem ellipsoidInwardBDRSurface_D :
    (ellipsoidInwardBDRSurface w₁ w₂ hw₁ hw).D = -ellipsoidD w₁ w₂ := funext fun _ ↦ by
  rw [BetchovDaRiosED2Surface.D_def, ellipsoidInwardBDRSurface_N, ellipsoidInwardBDRSurface_T,
    ellipsoidInwardBDRSurface_E, ellipsoidNNeg_def, tripleCross4_neg_left, tripleCross4_def,
    ellipsoidD_eq_tripleCross, Pi.neg_apply]
@[simp, grind =] theorem ellipsoidInwardBDRSurface_kn :
    (ellipsoidInwardBDRSurface w₁ w₂ hw₁ hw).kn = -ellipsoidKappaN w₁ w₂ := funext fun _ ↦ by
  rw [BetchovDaRiosED2Surface.kn_def, ellipsoidInwardBDRSurface_T, ellipsoidInwardBDRSurface_N,
    ellipsoidNNeg_def, inner_neg_right, ← ellipsoidBDRSurface_T w₁ w₂ hw₁ hw,
    ← ellipsoidBDRSurface_N w₁ w₂ hw₁ hw, ← BetchovDaRiosED2Surface.kn_def,
    ellipsoidBDRSurface_kn, Pi.neg_apply]
@[simp, grind =] theorem ellipsoidInwardBDRSurface_kg2 :
    (ellipsoidInwardBDRSurface w₁ w₂ hw₁ hw).kg2 = -ellipsoidKappaG2 w₁ w₂ := funext fun _ ↦ by
  rw [BetchovDaRiosED2Surface.kg2_def, ellipsoidInwardBDRSurface_E, ellipsoidInwardBDRSurface_D,
    Pi.neg_apply, inner_neg_right, ← ellipsoidBDRSurface_E w₁ w₂ hw₁ hw,
    ← ellipsoidBDRSurface_D w₁ w₂ hw₁ hw, ← BetchovDaRiosED2Surface.kg2_def,
    ellipsoidBDRSurface_kg2, Pi.neg_apply]
@[simp, grind =] theorem ellipsoidInwardBDRSurface_tg1 :
    (ellipsoidInwardBDRSurface w₁ w₂ hw₁ hw).tg1 = -ellipsoidTauG1 w₁ w₂ := funext fun _ ↦ by
  rw [BetchovDaRiosED2Surface.tg1_def, ellipsoidInwardBDRSurface_E, ellipsoidInwardBDRSurface_N,
    ellipsoidNNeg_def, inner_neg_right, ← ellipsoidBDRSurface_E w₁ w₂ hw₁ hw,
    ← ellipsoidBDRSurface_N w₁ w₂ hw₁ hw, ← BetchovDaRiosED2Surface.tg1_def,
    ellipsoidBDRSurface_tg1, Pi.neg_apply]
theorem ellipsoidInwardBDRSurface_D_apply :
    (ellipsoidInwardBDRSurface w₁ w₂ hw₁ hw).D p = -ellipsoidD w₁ w₂ p := by
  rw [ellipsoidInwardBDRSurface_D, Pi.neg_apply]
theorem ellipsoidInwardBDRSurface_kn_apply :
    (ellipsoidInwardBDRSurface w₁ w₂ hw₁ hw).kn p = -ellipsoidKappaN w₁ w₂ p := by
  rw [ellipsoidInwardBDRSurface_kn, Pi.neg_apply]
theorem ellipsoidInwardBDRSurface_kg2_apply :
    (ellipsoidInwardBDRSurface w₁ w₂ hw₁ hw).kg2 p = -ellipsoidKappaG2 w₁ w₂ p := by
  rw [ellipsoidInwardBDRSurface_kg2, Pi.neg_apply]
theorem ellipsoidInwardBDRSurface_tg1_apply :
    (ellipsoidInwardBDRSurface w₁ w₂ hw₁ hw).tg1 p = -ellipsoidTauG1 w₁ w₂ p := by
  rw [ellipsoidInwardBDRSurface_tg1, Pi.neg_apply]
/-- Strict positivity of the normal curvature of `ellipsoidInwardBDRSurface` on $\mathbb{R}^2$. -/
theorem ellipsoidInwardBDRSurface_kn_pos : 0 < (ellipsoidInwardBDRSurface w₁ w₂ hw₁ hw).kn p := by
  rw [ellipsoidInwardBDRSurface_kn_apply, neg_pos]; exact ellipsoidKappaN_neg hw₁ hw p
/-- Strict positivity of `kg2` on `ellipsoidInwardBDRSurface` everywhere on $\mathbb{R}^2$. -/
theorem ellipsoidInwardBDRSurface_kg2_pos :
    0 < (ellipsoidInwardBDRSurface w₁ w₂ hw₁ hw).kg2 p := by
  rw [ellipsoidInwardBDRSurface_kg2_apply, neg_pos]; exact ellipsoidKappaG2_neg hw₁ hw p
/-- Strict negativity of `tg1` on `ellipsoidInwardBDRSurface` everywhere on $\mathbb{R}^2$. -/
theorem ellipsoidInwardBDRSurface_tg1_neg :
    (ellipsoidInwardBDRSurface w₁ w₂ hw₁ hw).tg1 p < 0 := by
  rw [ellipsoidInwardBDRSurface_tg1_apply, neg_lt_zero]; exact ellipsoidTauG1_pos hw₁ hw p

private lemma ellipsoidInwardBDRSurface_u_indep_coeffs :
    (ellipsoidInwardBDRSurface w₁ w₂ hw₁ hw).a13 p = 0 ∧
      (ellipsoidInwardBDRSurface w₁ w₂ hw₁ hw).a24 p = 0 ∧
      (ellipsoidInwardBDRSurface w₁ w₂ hw₁ hw).a23 p = 0 ∧
      (ellipsoidInwardBDRSurface w₁ w₂ hw₁ hw).a34 p =
        (ellipsoidInwardBDRSurface w₁ w₂ hw₁ hw).kn p *
          (ellipsoidInwardBDRSurface w₁ w₂ hw₁ hw).tg1 p *
          (ellipsoidInwardBDRSurface w₁ w₂ hw₁ hw).kg2 p ^ 2 :=
  coeffs_of_u_independent (ellipsoidInwardBDRSurface w₁ w₂ hw₁ hw)
    (fun _ _ _ ↦ by
      simp only [ellipsoidInwardBDRSurface_kn_apply, ellipsoidKappaN_apply, pt2_one])
    (fun _ _ _ ↦ by
      simp only [ellipsoidInwardBDRSurface_kg2_apply, ellipsoidKappaG2_apply, pt2_one])
    (fun _ _ _ ↦ by
      simp only [ellipsoidInwardBDRSurface_tg1_apply, ellipsoidTauG1_apply, pt2_one])
    (mem_ellipsoidInwardBDRSurface_domain w₁ w₂ hw₁ hw p)

@[simp, grind =] theorem ellipsoidInwardBDRSurface_a12 :
    (ellipsoidInwardBDRSurface w₁ w₂ hw₁ hw).a12 p =
      -(ellipsoidKappaN w₁ w₂ p) ^ 2 * ellipsoidTauG1 w₁ w₂ p * ellipsoidKappaG2 w₁ w₂ p := by
  rw [BetchovDaRiosED2Surface.a12_def, ellipsoidInwardBDRSurface_kn_apply,
    ellipsoidInwardBDRSurface_tg1_apply, ellipsoidInwardBDRSurface_kg2_apply]; ring
@[simp, grind =] theorem ellipsoidInwardBDRSurface_a13 :
    (ellipsoidInwardBDRSurface w₁ w₂ hw₁ hw).a13 p = 0 :=
  (ellipsoidInwardBDRSurface_u_indep_coeffs w₁ w₂ hw₁ hw p).1
theorem ellipsoidInwardBDRSurface_a14 : (ellipsoidInwardBDRSurface w₁ w₂ hw₁ hw).a14 p = 0 :=
  (ellipsoidInwardBDRSurface w₁ w₂ hw₁ hw).a14_apply p
@[simp, grind =] theorem ellipsoidInwardBDRSurface_a23 :
    (ellipsoidInwardBDRSurface w₁ w₂ hw₁ hw).a23 p = 0 :=
  (ellipsoidInwardBDRSurface_u_indep_coeffs w₁ w₂ hw₁ hw p).2.2.1
@[simp, grind =] theorem ellipsoidInwardBDRSurface_a24 :
    (ellipsoidInwardBDRSurface w₁ w₂ hw₁ hw).a24 p = 0 :=
  (ellipsoidInwardBDRSurface_u_indep_coeffs w₁ w₂ hw₁ hw p).2.1
/-- Evaluation of `a34` on `ellipsoidInwardBDRSurface` as `.kn * .tg1 * (.kg2)^2`. -/
theorem ellipsoidInwardBDRSurface_a34 : (ellipsoidInwardBDRSurface w₁ w₂ hw₁ hw).a34 p =
    (ellipsoidInwardBDRSurface w₁ w₂ hw₁ hw).kn p *
      (ellipsoidInwardBDRSurface w₁ w₂ hw₁ hw).tg1 p *
      (ellipsoidInwardBDRSurface w₁ w₂ hw₁ hw).kg2 p ^ 2 :=
  (ellipsoidInwardBDRSurface_u_indep_coeffs w₁ w₂ hw₁ hw p).2.2.2
@[simp, grind =] theorem ellipsoidInwardBDRSurface_a34_eq :
    (ellipsoidInwardBDRSurface w₁ w₂ hw₁ hw).a34 p =
      ellipsoidKappaN w₁ w₂ p * ellipsoidTauG1 w₁ w₂ p * (ellipsoidKappaG2 w₁ w₂ p) ^ 2 := by
  rw [ellipsoidInwardBDRSurface_a34, ellipsoidInwardBDRSurface_kn_apply,
    ellipsoidInwardBDRSurface_tg1_apply, ellipsoidInwardBDRSurface_kg2_apply]; ring
end EllipsoidInward

/-! ### 4. Smooth Rotating-Curve Soliton Surface (`rotatingBDRSurface`) -/

/-- Smooth rotating-curve Betchov–Da Rios soliton surface in $\mathbb{R}^4$ on the open strip
`rotatingDomain`, equipped with its extended Darboux frame
`(rotatingT, rotatingE, rotatingD, rotatingN)` along `rotatingHypersurface`. -/
def rotatingBDRSurface : BetchovDaRiosED2Surface :=
  { domain := rotatingDomain, isOpen_domain := isOpen_rotatingDomain
    Ω := rotatingSoliton, E := rotatingE, N := rotatingN
    contDiffOn_omega := contDiffOn_rotatingSoliton, contDiffOn_N := contDiffOn_rotatingN
    unit_T := fun p hp ↦ by
      rw [partialU_eq_slice_deriv, deriv_rotatingSoliton_u hp]; exact norm_rotatingT hp
    unit_N := fun p hp ↦ norm_rotatingN hp
    orth_TN := fun p hp ↦ by
      rw [partialU_eq_slice_deriv, deriv_rotatingSoliton_u hp]; exact inner_rotatingT_rotatingN p
    linDep_accel := fun p hp ↦ by
      rw [← tripleCross4_eq_zero_iff_not_linearIndependent, partialUU_eq_slice_deriv2,
        deriv2_rotatingSoliton_u hp, tripleCross4_smul_right, tripleCross4_self_outer, smul_zero]
    linIndep_jerk := fun p hp ↦ by
      have hT : ‖partialU rotatingSoliton p‖ = 1 := by
        rw [partialU_eq_slice_deriv, deriv_rotatingSoliton_u hp]; exact norm_rotatingT hp
      have hTN : ⟪partialU rotatingSoliton p, rotatingN p⟫ = 0 := by
        rw [partialU_eq_slice_deriv, deriv_rotatingSoliton_u hp]
        exact inner_rotatingT_rotatingN p
      rw [linearIndependent_three_iff_gramSchmidtED2Raw_ne_zero (norm_rotatingN hp) hT hTN,
        gramSchmidtED2Raw_def, partialU_eq_slice_deriv, deriv_rotatingSoliton_u hp,
        partialUUU_eq_slice_deriv3]
      exact rotatingSoliton_jerk_proj_ne_zero hp
    e_eq_gramSchmidt := fun p hp ↦ by
      rw [gramSchmidtED2E_def, gramSchmidtED2Raw_def, partialU_eq_slice_deriv,
        deriv_rotatingSoliton_u hp, partialUUU_eq_slice_deriv3]
      exact (rotatingE_eq_gramSchmidt hp).symm
    bdr_eq := fun p hp ↦ by
      rw [partialV_eq_slice_deriv, tripleCross4_def, partialU_eq_slice_deriv,
        partialUU_eq_slice_deriv2, partialUUU_eq_slice_deriv3]
      exact rotatingSoliton_betchovDaRios hp }

section RotatingSurface
@[simp, grind =] theorem rotatingBDRSurface_domain :
    rotatingBDRSurface.domain = rotatingDomain := by rfl
@[simp, grind =] theorem rotatingBDRSurface_omega :
    rotatingBDRSurface.Ω = rotatingSoliton := by rfl
@[simp, grind =] theorem rotatingBDRSurface_E : rotatingBDRSurface.E = rotatingE := by rfl
@[simp, grind =] theorem rotatingBDRSurface_N : rotatingBDRSurface.N = rotatingN := by rfl
/-- Membership of `rotatingOrigin` in `rotatingBDRSurface.domain`. -/
theorem rotatingOrigin_mem_rotatingBDRSurface_domain :
    rotatingOrigin ∈ rotatingBDRSurface.domain := by
  rw [rotatingBDRSurface_domain]; exact rotatingOrigin_mem_rotatingDomain

section OnDomain
variable {p : EuclideanSpace ℝ (Fin 2)}
@[simp, grind =] theorem rotatingBDRSurface_T (hp : p ∈ rotatingDomain) :
    rotatingBDRSurface.T p = rotatingT p := by
  rw [BetchovDaRiosED2Surface.T_def, rotatingBDRSurface_omega, partialU_eq_slice_deriv,
    deriv_rotatingSoliton_u hp]
@[simp, grind =] theorem rotatingBDRSurface_D (hp : p ∈ rotatingDomain) :
    rotatingBDRSurface.D p = rotatingD p := by
  rw [BetchovDaRiosED2Surface.D_def, rotatingBDRSurface_N, rotatingBDRSurface_T hp,
    rotatingBDRSurface_E, tripleCross4_def, ← rotatingD_eq_tripleCross hp]
@[simp, grind =] theorem rotatingBDRSurface_kn (hp : p ∈ rotatingDomain) :
    rotatingBDRSurface.kn p = rotatingKappaN p := by
  rw [BetchovDaRiosED2Surface.kn_def,
    partialU_congr_on isOpen_rotatingDomain hp (fun _ hq ↦ rotatingBDRSurface_T hq),
    rotatingBDRSurface_N, partialU_eq_slice_deriv, deriv_rotatingT_u hp,
    real_inner_smul_left, real_inner_self_eq_norm_sq, norm_rotatingN hp, one_pow, mul_one]
@[simp, grind =] theorem rotatingBDRSurface_kg2 (hp : p ∈ rotatingDomain) :
    rotatingBDRSurface.kg2 p = 0 := by
  rw [BetchovDaRiosED2Surface.kg2_def, rotatingBDRSurface_E, rotatingBDRSurface_D hp,
    partialU_eq_slice_deriv, inner_deriv_rotatingE_u_rotatingD hp]
@[simp, grind =] theorem rotatingBDRSurface_tg1 (hp : p ∈ rotatingDomain) :
    rotatingBDRSurface.tg1 p = rotatingTauG1 p := by
  rw [BetchovDaRiosED2Surface.tg1_def, rotatingBDRSurface_E, rotatingBDRSurface_N,
    partialU_eq_slice_deriv, inner_deriv_rotatingE_u_rotatingN hp]
/-- Strict negativity of `rotatingBDRSurface.kn` on `rotatingDomain`. -/
theorem rotatingBDRSurface_kn_neg (hp : p ∈ rotatingDomain) : rotatingBDRSurface.kn p < 0 := by
  rw [rotatingBDRSurface_kn hp]; exact rotatingKappaN_neg hp
/-- Strict positivity of `rotatingBDRSurface.tg1` on `rotatingDomain`. -/
theorem rotatingBDRSurface_tg1_pos (hp : p ∈ rotatingDomain) : 0 < rotatingBDRSurface.tg1 p := by
  rw [rotatingBDRSurface_tg1 hp]; exact rotatingTauG1_pos hp
@[simp, grind =] theorem rotatingBDRSurface_a12 (hp : p ∈ rotatingDomain) :
    rotatingBDRSurface.a12 p = 0 := by
  rw [BetchovDaRiosED2Surface.a12_def, rotatingBDRSurface_kg2 hp, mul_zero]
theorem rotatingBDRSurface_a14 (q : EuclideanSpace ℝ (Fin 2)) :
    rotatingBDRSurface.a14 q = 0 := rotatingBDRSurface.a14_apply q
@[simp, grind =] theorem rotatingBDRSurface_a24 (hp : p ∈ rotatingDomain) :
    rotatingBDRSurface.a24 p = 0 := by
  have hkg_u : partialU rotatingBDRSurface.kg2 p = 0 := by
    rw [partialU_congr_on isOpen_rotatingDomain hp (fun _ hq ↦ rotatingBDRSurface_kg2 hq),
      partialU_const]
  rw [BetchovDaRiosED2Surface.a24_def, rotatingBDRSurface_kg2 hp, hkg_u]; ring

private lemma partialV_rotatingD_eq_frame (hp : p ∈ rotatingDomain) :
    partialV rotatingD p = (-rotatingBDRSurface.a13 p) • rotatingT p -
      rotatingBDRSurface.a23 p • rotatingE p + rotatingBDRSurface.a34 p • rotatingN p := by
  have hp' : p ∈ rotatingBDRSurface.domain := by rwa [rotatingBDRSurface_domain]
  have h := (rotatingBDRSurface.ed2_deriv_v hp').2.2.1
  rwa [partialV_congr_on isOpen_rotatingDomain hp (fun _ hq ↦ rotatingBDRSurface_D hq),
    rotatingBDRSurface_T hp, rotatingBDRSurface_E, rotatingBDRSurface_N] at h

private lemma inner_partialV_rotatingD_eq (hp : p ∈ rotatingDomain) :
    ⟪partialV rotatingD p, rotatingT p⟫ = -rotatingBDRSurface.a13 p ∧
      ⟪partialV rotatingD p, rotatingE p⟫ = -rotatingBDRSurface.a23 p ∧
      ⟪partialV rotatingD p, rotatingN p⟫ = rotatingBDRSurface.a34 p := by
  have hDv := partialV_rotatingD_eq_frame hp
  have hTT : ⟪rotatingT p, rotatingT p⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_rotatingT hp, one_pow]
  have hEE : ⟪rotatingE p, rotatingE p⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_rotatingE hp, one_pow]
  have hNN : ⟪rotatingN p, rotatingN p⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_rotatingN hp, one_pow]
  have hET : ⟪rotatingE p, rotatingT p⟫ = 0 := by
    rw [real_inner_comm]; exact inner_rotatingT_rotatingE p
  have hNT : ⟪rotatingN p, rotatingT p⟫ = 0 := by
    rw [real_inner_comm]; exact inner_rotatingT_rotatingN p
  have hNE : ⟪rotatingN p, rotatingE p⟫ = 0 := by
    rw [real_inner_comm]; exact inner_rotatingE_rotatingN hp
  refine ⟨?_, ?_, ?_⟩
  · rw [hDv, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, hTT, hET, hNT]; ring
  · rw [hDv, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, inner_rotatingT_rotatingE, hEE, hNE]; ring
  · rw [hDv, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, inner_rotatingT_rotatingN, inner_rotatingE_rotatingN hp, hNN]; ring

/-- Evaluation `rotatingBDRSurface.a13 p = rotS (p 0)` on `rotatingDomain`. -/
@[simp, grind =] theorem rotatingBDRSurface_a13 (hp : p ∈ rotatingDomain) :
    rotatingBDRSurface.a13 p = rotS (p 0) := by
  have h := (inner_partialV_rotatingD_eq hp).1
  rw [partialV_eq_slice_deriv, deriv_rotatingD_v_eq_neg_rot4, rotatingT_def, inner_neg_left,
    inner_rot4, dotProduct, Fin.sum_univ_three, vecT3_def, e13_def, er3_def] at h
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h; linarith
/-- Evaluation `rotatingBDRSurface.a23 p = -(rotS (p 0) * rotQ (rotS (p 0)))` on
`rotatingDomain`. -/
@[simp, grind =] theorem rotatingBDRSurface_a23 (hp : p ∈ rotatingDomain) :
    rotatingBDRSurface.a23 p = -(rotS (p 0) * rotQ (rotS (p 0))) := by
  have h := (inner_partialV_rotatingD_eq hp).2.1
  rw [partialV_eq_slice_deriv, deriv_rotatingD_v_eq_neg_rot4, rotatingE_def, inner_neg_left,
    inner_rot4, dotProduct, Fin.sum_univ_three, vecB3_def, e13_def, er3_def, eθ3_def] at h
  simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at h; linarith
/-- Evaluation `rotatingBDRSurface.a34 p = rotQ (rotS (p 0)) ^ 2` on `rotatingDomain`. -/
@[simp, grind =] theorem rotatingBDRSurface_a34 (hp : p ∈ rotatingDomain) :
    rotatingBDRSurface.a34 p = rotQ (rotS (p 0)) ^ 2 := by
  have h := (inner_partialV_rotatingD_eq hp).2.2
  rw [partialV_eq_slice_deriv, deriv_rotatingD_v_eq_neg_rot4, rotatingN_def, inner_neg_left,
    inner_rot4, dotProduct, Fin.sum_univ_three, vecN3_def, e13_def, er3_def, eθ3_def] at h
  simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h; linarith
end OnDomain

/-! #### Exact Basepoint Evaluations on `rotatingBDRSurface` at `rotatingOrigin` -/

@[simp, grind =] theorem rotatingBDRSurface_T_rotatingOrigin :
    rotatingBDRSurface.T rotatingOrigin = toLp 2 ![0, 1, 0, 0] := by
  rw [rotatingBDRSurface_T rotatingOrigin_mem_rotatingDomain, rotatingT_rotatingOrigin]
@[simp, grind =] theorem rotatingBDRSurface_D_rotatingOrigin :
    rotatingBDRSurface.D rotatingOrigin = toLp 2 ![0, 0, 0, 1] := by
  rw [rotatingBDRSurface_D rotatingOrigin_mem_rotatingDomain, rotatingD_rotatingOrigin]
@[simp, grind =] theorem rotatingBDRSurface_kn_rotatingOrigin :
    rotatingBDRSurface.kn rotatingOrigin = -1 := by
  rw [rotatingBDRSurface_kn rotatingOrigin_mem_rotatingDomain, rotatingKappaN_rotatingOrigin]
@[simp, grind =] theorem rotatingBDRSurface_kg2_rotatingOrigin :
    rotatingBDRSurface.kg2 rotatingOrigin = 0 :=
  rotatingBDRSurface_kg2 rotatingOrigin_mem_rotatingDomain
@[simp, grind =] theorem rotatingBDRSurface_tg1_rotatingOrigin :
    rotatingBDRSurface.tg1 rotatingOrigin = 1 := by
  rw [rotatingBDRSurface_tg1 rotatingOrigin_mem_rotatingDomain, rotatingTauG1_rotatingOrigin]
@[simp, grind =] theorem rotatingBDRSurface_a12_rotatingOrigin :
    rotatingBDRSurface.a12 rotatingOrigin = 0 :=
  rotatingBDRSurface_a12 rotatingOrigin_mem_rotatingDomain
@[simp, grind =] theorem rotatingBDRSurface_a13_rotatingOrigin :
    rotatingBDRSurface.a13 rotatingOrigin = 0 := by
  rw [rotatingBDRSurface_a13 rotatingOrigin_mem_rotatingDomain, rotatingOrigin_zero, rotS_zero]
theorem rotatingBDRSurface_a14_rotatingOrigin :
    rotatingBDRSurface.a14 rotatingOrigin = 0 := rotatingBDRSurface.a14_apply rotatingOrigin
@[simp, grind =] theorem rotatingBDRSurface_a24_rotatingOrigin :
    rotatingBDRSurface.a24 rotatingOrigin = 0 :=
  rotatingBDRSurface_a24 rotatingOrigin_mem_rotatingDomain
/-- Vanishing `rotatingBDRSurface.a23 rotatingOrigin = 0` derived directly from `ed2_deriv_v`
paired against `rotatingE rotatingOrigin`. -/
@[simp, grind =] theorem rotatingBDRSurface_a23_rotatingOrigin :
    rotatingBDRSurface.a23 rotatingOrigin = 0 := by
  have h := (inner_partialV_rotatingD_eq rotatingOrigin_mem_rotatingDomain).2.1
  rw [partialV_eq_slice_deriv, inner_deriv_rotatingD_v_rotatingE_rotatingOrigin] at h; linarith
/-- Exact evaluation `rotatingBDRSurface.a34 rotatingOrigin = 1` derived directly from
`ed2_deriv_v` paired against `rotatingN rotatingOrigin`. -/
@[simp, grind =] theorem rotatingBDRSurface_a34_rotatingOrigin :
    rotatingBDRSurface.a34 rotatingOrigin = 1 := by
  have h := (inner_partialV_rotatingD_eq rotatingOrigin_mem_rotatingDomain).2.2
  rw [partialV_eq_slice_deriv, inner_deriv_rotatingD_v_rotatingN_rotatingOrigin] at h
  exact h.symm
end RotatingSurface

end Papers.arxiv_2406_05139
end
