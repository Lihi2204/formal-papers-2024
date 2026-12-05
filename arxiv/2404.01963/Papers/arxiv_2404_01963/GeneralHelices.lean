module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Montaldo, Andrea Ratto,
   "Triharmonic curves in the 3-dimensional Sol space", arXiv:2404.01963,
   https://arxiv.org/abs/2404.01963. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01963.CanonicalHelices
public import TauCeti.Geometry.Manifold.IntegralCurve.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Killing.Basic

/-!
# Barros General Helices and Killing Vector Fields in Sol

This module formalizes Section 5 (`\label{Sec-helices}`) of Montaldo and Ratto,
`arXiv:2404.01963` (v1), comparing proper triharmonic Frenet helices in $\mathrm{Sol}$ with
general helices in the sense of Barros (`\label{Def-Barros}`).

## Main declarations

* **General helices (`\label{Def-Barros}`)**: `IsBarrosGeneralHelixOn` and
  `IsBarrosGeneralHelix`.
* **Killing basis of `Sol` (`\label{Killing-fields}`) and Erratum #3 witness**:
  `killingV1`, `killingV2`, `killingV3`, `isKillingField_killingV1`, `isKillingField_killingV2`,
  `isKillingField_killingV3`, `linearIndependent_killingV1_V2_V3`, and the Erratum #3 witness
  `killingV3Erratum` / `not_isKillingField_killingV3Erratum`.
* **Proposition `\ref{Prop-general-helices}` (i) & (ii)**:
  `not_isProperTriharmonicCurveWithin_of_const_killingV1`,
  `not_isProperTriharmonicCurveWithin_of_const_killingV2`,
  `norm_killingV3_canonicalHelixPlus`, `inner_killingV3_canonicalHelixPlus`,
  `isMIntegralCurve_canonicalHelixPlus`, `norm_killingV3_canonicalHelixMinus`,
  `inner_killingV3_canonicalHelixMinus`, and `isMIntegralCurve_canonicalHelixMinus`.

## Formalization notes

* In Section 5 (`main.tex`, line 514, Eq. `\label{Killing-fields}`), the third basis Killing field
  is printed as $\mathcal{V}_3 = -x e^z E_1 + y e^z E_2 + E_3$ ($+z$ instead of $-z$ on $E_2$),
  whereas line 535 in the proof of Proposition `\ref{Prop-general-helices}`(ii) uses the true
  Killing field $\mathcal{V}_3 = -x e^z E_1 + y e^{-z} E_2 + E_3 = -x\partial_x + y\partial_y +
  \partial_z$. Both `killingV3` (the true Killing field) and `killingV3Erratum` (with
  `not_isKillingField_killingV3Erratum`) are formalized here.
-/

public section

open Bundle CovariantDerivative Filter Manifold Polynomial Real Set TauCeti TauCeti.Manifold
  TauCeti.Sol VectorField
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2404_01963

/-! ### 1. Barros general helices (`\label{Def-Barros}`) -/

/-- A smooth unit-speed curve $\gamma$ on an open parameter set $U \subseteq \mathbb{R}$ in `Sol`
is a **general helix** in the sense of Barros (`\label{Def-Barros}`) with axis $\mathcal{V}$ if
$\mathcal{V}$ is a Killing vector field with constant length along $\gamma$ making a non-zero
constant angle with the unit tangent $T = \gamma'$ (i.e., $|\langle \mathcal{V}, T \rangle| <
\|\mathcal{V}\|$ constant along $\gamma$). -/
structure IsBarrosGeneralHelixOn (γ : ℝ → Sol) (U : Set ℝ)
    (V : ∀ p : Sol, TangentSpace solModelWithCorners p) : Prop where
  /-- The parameter domain $U \subseteq \mathbb{R}$ is open. -/
  isOpen : IsOpen U
  /-- $\gamma$ is smooth on $U$. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ) solModelWithCorners ∞ γ U
  /-- $\gamma$ is parametrized by arc length on $U$. -/
  unitSpeed : ∀ s ∈ U, ‖curveVelocityWithin solModelWithCorners γ U s‖ = 1
  /-- The axis $\mathcal{V}$ is a Killing vector field on `Sol`. -/
  isKilling : IsKillingField solModelWithCorners V
  /-- $\|\mathcal{V}(\gamma(s))\|$ is constant along $\gamma$. -/
  norm_const : ∃ cV : ℝ, ∀ s ∈ U, ‖V (γ s)‖ = cV
  /-- $\langle \mathcal{V}(\gamma(s)), T(s) \rangle$ is constant along $\gamma$. -/
  inner_const : ∃ cA : ℝ, ∀ s ∈ U,
    ⟪V (γ s), curveVelocityWithin solModelWithCorners γ U s⟫ = cA
  /-- The angle between $\mathcal{V}$ and $T$ is non-zero ($\mathcal{V}$ and $T$ are not
  collinear). -/
  non_collinear : ∀ s ∈ U,
    |⟪V (γ s), curveVelocityWithin solModelWithCorners γ U s⟫| < ‖V (γ s)‖

/-- Global Barros general helix on all of $\mathbb{R}$. -/
def IsBarrosGeneralHelix (γ : ℝ → Sol)
    (V : ∀ p : Sol, TangentSpace solModelWithCorners p) : Prop :=
  IsBarrosGeneralHelixOn γ Set.univ V

/-! ### 2. Basis Killing fields `\label{Killing-fields}` and Erratum #3 witness -/

/-- First basis Killing field $\mathcal{V}_1 = e^z E_1 = \partial_x$ on `Sol`
(`\label{Killing-fields}`). -/
def killingV1 (p : Sol) : TangentSpace solModelWithCorners p :=
  exp p.z • e1 p

/-- Second basis Killing field $\mathcal{V}_2 = e^{-z} E_2 = \partial_y$ on `Sol`
(`\label{Killing-fields}`). -/
def killingV2 (p : Sol) : TangentSpace solModelWithCorners p :=
  exp (-p.z) • e2 p

/-- Third basis Killing field $\mathcal{V}_3 = -x e^z E_1 + y e^{-z} E_2 + E_3 =
-x\partial_x + y\partial_y + \partial_z$ on `Sol`. -/
def killingV3 (p : Sol) : TangentSpace solModelWithCorners p :=
  (-p.x * exp p.z) • e1 p + (p.y * exp (-p.z)) • e2 p + e3 p

/-- The misprinted vector field $\mathcal{V}_3^{\mathrm{err}} = -x e^z E_1 + y e^z E_2 + E_3$
from line 514 (`\label{Killing-fields}`) of `arXiv:2404.01963` (v1), which has $+z$ instead of
$-z$ on $E_2$ and is not Killing. -/
def killingV3Erratum (p : Sol) : TangentSpace solModelWithCorners p :=
  (-p.x * exp p.z) • e1 p + (p.y * exp p.z) • e2 p + e3 p

private lemma killingV1_eq_constantField : killingV1 = constantField ((1 : ℝ), 0, 0) := by
  funext p
  apply (tangentSpaceCastModel solModelWithCorners p).injective
  rw [killingV1, map_smul, tangentSpaceCastModel_e1, constantField_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  ext <;> simp [← exp_add]

private lemma killingV2_eq_constantField : killingV2 = constantField (0, (1 : ℝ), 0) := by
  funext p
  apply (tangentSpaceCastModel solModelWithCorners p).injective
  rw [killingV2, map_smul, tangentSpaceCastModel_e2, constantField_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  ext <;> simp [← exp_add]

private lemma killingV3_eq_linComb :
    killingV3 =
      (fun q : Sol ↦ -q.x) • constantField ((1 : ℝ), 0, 0) +
        (fun q : Sol ↦ q.y) • constantField (0, (1 : ℝ), 0) +
        constantField (0, 0, (1 : ℝ)) := by
  funext p
  apply (tangentSpaceCastModel solModelWithCorners p).injective
  simp only [killingV3, Pi.add_apply, map_add, map_smul,
    tangentSpaceCastModel_e1, tangentSpaceCastModel_e2, tangentSpaceCastModel_e3,
    constantField_apply, ContinuousLinearEquiv.apply_symm_apply]
  ext
  · simp only [Prod.smul_mk, Prod.fst_add, smul_eq_mul, mul_zero, add_zero]
    rw [mul_assoc, ← exp_add]; simp
  · simp only [Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul, mul_zero, add_zero,
      zero_add]
    rw [mul_assoc, ← exp_add]; simp
  · simp

private lemma killingV3Erratum_eq_linComb :
    killingV3Erratum =
      (fun q : Sol ↦ -q.x) • constantField ((1 : ℝ), 0, 0) +
        (fun q : Sol ↦ q.y * exp (2 * q.z)) • constantField (0, (1 : ℝ), 0) +
        constantField (0, 0, (1 : ℝ)) := by
  funext p
  apply (tangentSpaceCastModel solModelWithCorners p).injective
  simp only [killingV3Erratum, Pi.add_apply, map_add, map_smul,
    tangentSpaceCastModel_e1, tangentSpaceCastModel_e2, tangentSpaceCastModel_e3,
    constantField_apply, ContinuousLinearEquiv.apply_symm_apply]
  ext
  · simp only [Prod.smul_mk, Prod.fst_add, smul_eq_mul, mul_zero, add_zero]
    rw [mul_assoc, ← exp_add]; simp
  · simp only [Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul, mul_zero, add_zero,
      zero_add]
    rw [mul_assoc, ← exp_add, ← two_mul]; simp
  · simp

private lemma isMetricCompatible_solLeviCivita :
    CovariantDerivative.IsMetricCompatible
      (V := fun y : Sol ↦ TangentSpace solModelWithCorners y) solLeviCivita :=
  (isLeviCivitaConnection_leviCivitaConnection (I := solModelWithCorners) (M := Sol)).1

private lemma torsion_solLeviCivita : solLeviCivita.torsion = 0 :=
  (isLeviCivitaConnection_leviCivitaConnection (I := solModelWithCorners) (M := Sol)).2

/-- $\mathcal{V}_1 = e^z E_1$ is a Killing vector field on `Sol` (`\label{Killing-fields}`). -/
theorem isKillingField_killingV1 : IsKillingField solModelWithCorners killingV1 := by
  rw [killingV1_eq_constantField,
    (isMetricCompatible_solLeviCivita.isKillingField_iff_inner_self torsion_solLeviCivita)]
  refine ⟨contMDiff_constantField _, fun p v ↦ ?_⟩
  obtain ⟨u, rfl⟩ := (tangentSpaceCastModel solModelWithCorners p).symm.surjective v
  rw [inner_def, leviCivitaConnection_const_apply, ContinuousLinearEquiv.apply_symm_apply]
  ring

/-- $\mathcal{V}_2 = e^{-z} E_2$ is a Killing vector field on `Sol` (`\label{Killing-fields}`). -/
theorem isKillingField_killingV2 : IsKillingField solModelWithCorners killingV2 := by
  rw [killingV2_eq_constantField,
    (isMetricCompatible_solLeviCivita.isKillingField_iff_inner_self torsion_solLeviCivita)]
  refine ⟨contMDiff_constantField _, fun p v ↦ ?_⟩
  obtain ⟨u, rfl⟩ := (tangentSpaceCastModel solModelWithCorners p).symm.surjective v
  rw [inner_def, leviCivitaConnection_const_apply, ContinuousLinearEquiv.apply_symm_apply]
  ring

private lemma hasFDerivAt_coordX (p : Sol) :
    HasFDerivAt (fun q : SolModel ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (toProd p) :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt

private lemma hasFDerivAt_coordY (p : Sol) :
    HasFDerivAt (fun q : SolModel ↦ q.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (toProd p) :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt

private lemma hasFDerivAt_coordZ (p : Sol) :
    HasFDerivAt (fun q : SolModel ↦ q.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (toProd p) :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt

private lemma contMDiff_comp_toProd {g : SolModel → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContMDiff solModelWithCorners 𝓘(ℝ) ∞ (fun q : Sol ↦ g (toProd q)) := by
  simpa only [Function.comp_def, coe_toProdDiffeomorph] using
    hg.contMDiff.comp (toProdDiffeomorph.contMDiff (n := ∞))

private lemma mvfderiv_comp_toProd {g : SolModel → ℝ} {g' : SolModel →L[ℝ] ℝ}
    (p : Sol) (u : SolModel) (hg : HasFDerivAt g g' (toProd p)) :
    mvfderiv solModelWithCorners (fun q : Sol ↦ g (toProd q)) p
      ((tangentSpaceCastModel solModelWithCorners p).symm u) = g' u := by
  have htoProd : MDifferentiableAt solModelWithCorners solModelWithCorners toProd p := by
    simpa only [coe_toProdDiffeomorph] using (toProdDiffeomorph.mdifferentiable (by simp)) p
  change (mfderiv solModelWithCorners 𝓘(ℝ) (g ∘ toProd) p)
    ((tangentSpaceCastModel solModelWithCorners p).symm u) = g' u
  rw [mfderiv_comp_apply p hg.differentiableAt.mdifferentiableAt htoProd,
    mfderiv_toProd_apply, ContinuousLinearEquiv.apply_symm_apply]
  change mvfderiv solModelWithCorners g (toProd p) u = g' u
  rw [mvfderiv_eq_fderiv, hg.fderiv]
  rfl

/-- $\mathcal{V}_3 = -x e^z E_1 + y e^{-z} E_2 + E_3$ is a Killing vector field on `Sol`. -/
theorem isKillingField_killingV3 : IsKillingField solModelWithCorners killingV3 := by
  rw [(isMetricCompatible_solLeviCivita.isKillingField_iff_inner_self torsion_solLeviCivita)]
  have hx_cd : ContMDiff solModelWithCorners 𝓘(ℝ) ∞ (fun q : Sol ↦ -q.x) := by
    simpa only [fst_toProd] using contMDiff_comp_toProd contDiff_fst.neg
  have hy_cd : ContMDiff solModelWithCorners 𝓘(ℝ) ∞ (fun q : Sol ↦ q.y) := by
    simpa only [Function.comp_apply, fst_snd_toProd] using
      contMDiff_comp_toProd (contDiff_fst.comp contDiff_snd)
  have hs1_cd : ContMDiff solModelWithCorners solModelWithCorners.tangent ∞
      (T% ((fun q : Sol ↦ -q.x) • constantField ((1 : ℝ), 0, 0))) :=
    hx_cd.smul_section (contMDiff_constantField _)
  have hs2_cd : ContMDiff solModelWithCorners solModelWithCorners.tangent ∞
      (T% ((fun q : Sol ↦ q.y) • constantField (0, (1 : ℝ), 0))) :=
    hy_cd.smul_section (contMDiff_constantField _)
  have hcd : ContMDiff solModelWithCorners solModelWithCorners.tangent ∞ (T% killingV3) := by
    rw [killingV3_eq_linComb]
    exact (hs1_cd.add_section hs2_cd).add_section (contMDiff_constantField _)
  refine ⟨hcd, fun p v ↦ ?_⟩
  obtain ⟨u, rfl⟩ := (tangentSpaceCastModel solModelWithCorners p).symm.surjective v
  set v₀ := (tangentSpaceCastModel solModelWithCorners p).symm u
  have hx_md : MDifferentiableAt solModelWithCorners 𝓘(ℝ) (fun q : Sol ↦ -q.x) p :=
    (hx_cd p).mdifferentiableAt (by simp)
  have hy_md : MDifferentiableAt solModelWithCorners 𝓘(ℝ) (fun q : Sol ↦ q.y) p :=
    (hy_cd p).mdifferentiableAt (by simp)
  have hdx : mvfderiv solModelWithCorners (fun q : Sol ↦ -q.x) p v₀ = -u.1 := by
    simpa [v₀, fst_toProd] using mvfderiv_comp_toProd p u (hasFDerivAt_coordX p).neg
  have hdy : mvfderiv solModelWithCorners (fun q : Sol ↦ q.y) p v₀ = u.2.1 := by
    simpa [v₀, fst_snd_toProd] using mvfderiv_comp_toProd p u (hasFDerivAt_coordY p)
  have hs1 : MDifferentiableAt solModelWithCorners solModelWithCorners.tangent
      (T% ((fun q : Sol ↦ -q.x) • constantField ((1 : ℝ), 0, 0))) p :=
    (hs1_cd p).mdifferentiableAt (by simp)
  have hs2 : MDifferentiableAt solModelWithCorners solModelWithCorners.tangent
      (T% ((fun q : Sol ↦ q.y) • constantField (0, (1 : ℝ), 0))) p :=
    (hs2_cd p).mdifferentiableAt (by simp)
  have hs12 : MDifferentiableAt solModelWithCorners solModelWithCorners.tangent
      (T% ((fun q : Sol ↦ -q.x) • constantField ((1 : ℝ), 0, 0) +
        (fun q : Sol ↦ q.y) • constantField (0, (1 : ℝ), 0))) p :=
    ((hs1_cd.add_section hs2_cd) p).mdifferentiableAt (by simp)
  have hs3 : MDifferentiableAt solModelWithCorners solModelWithCorners.tangent
      (T% (constantField (0, 0, (1 : ℝ)))) p :=
    mdifferentiableAt_constantField _ p
  have hcov : tangentSpaceCastModel solModelWithCorners p (solLeviCivita killingV3 p v₀) =
      (-p.x * u.2.2, -p.y * u.2.2,
        p.x * exp (2 * p.z) * u.1 + p.y * exp (-2 * p.z) * u.2.1) := by
    rw [killingV3_eq_linComb,
      solLeviCivita.isCovariantDerivativeOnUniv.add hs12 hs3,
      solLeviCivita.isCovariantDerivativeOnUniv.add hs1 hs2]
    simp only [add_apply,
      solLeviCivita.covariantDerivative_smul_section_apply hx_md
        (mdifferentiableAt_constantField _ p),
      solLeviCivita.covariantDerivative_smul_section_apply hy_md
        (mdifferentiableAt_constantField _ p),
      map_add, map_smul, hdx, hdy, v₀, leviCivitaConnection_const_apply,
      constantField_apply, ContinuousLinearEquiv.apply_symm_apply]
    ext
    · simp
    · simp
    · simp; ring
  rw [inner_def, hcov, ContinuousLinearEquiv.apply_symm_apply]
  ring

/-- Counterexample witness for Erratum #3 (`main.tex`, line 514): the misprinted vector field
`killingV3Erratum` ($-x e^z E_1 + y e^z E_2 + E_3$) is **not** a Killing field on `Sol`, failing
the diagonal Killing equation at $(0, 1, 0)$ along $E_2 + E_3$. -/
theorem not_isKillingField_killingV3Erratum :
    ¬ IsKillingField solModelWithCorners killingV3Erratum := by
  rw [(isMetricCompatible_solLeviCivita.isKillingField_iff_inner_self torsion_solLeviCivita)]
  rintro ⟨_, hdiag⟩
  let p : Sol := mk 0 1 0
  let u : SolModel := (0, 1, 1)
  let v₀ : TangentSpace solModelWithCorners p :=
    (tangentSpaceCastModel solModelWithCorners p).symm u
  have h0 := hdiag p v₀
  have hfn_cd : ContDiff ℝ ∞ (fun q : SolModel ↦ q.2.1 * exp (2 * q.2.2)) :=
    (contDiff_fst.comp contDiff_snd).mul
      ((contDiff_const.mul (contDiff_snd.comp contDiff_snd)).exp)
  have hfn_md_cd : ContMDiff solModelWithCorners 𝓘(ℝ) ∞
      (fun q : Sol ↦ q.y * exp (2 * q.z)) := by
    simpa only [fst_snd_toProd, snd_snd_toProd] using contMDiff_comp_toProd hfn_cd
  have hx_md_cd : ContMDiff solModelWithCorners 𝓘(ℝ) ∞ (fun q : Sol ↦ -q.x) := by
    simpa only [fst_toProd] using contMDiff_comp_toProd contDiff_fst.neg
  have hfn_md : MDifferentiableAt solModelWithCorners 𝓘(ℝ)
      (fun q : Sol ↦ q.y * exp (2 * q.z)) p :=
    (hfn_md_cd p).mdifferentiableAt (by simp)
  have hx_md : MDifferentiableAt solModelWithCorners 𝓘(ℝ) (fun q : Sol ↦ -q.x) p :=
    (hx_md_cd p).mdifferentiableAt (by simp)
  have hdx : mvfderiv solModelWithCorners (fun q : Sol ↦ -q.x) p v₀ = 0 := by
    simpa [v₀, u, fst_toProd] using mvfderiv_comp_toProd p u (hasFDerivAt_coordX p).neg
  have hdfn : mvfderiv solModelWithCorners (fun q : Sol ↦ q.y * exp (2 * q.z)) p v₀ = 3 := by
    have h := mvfderiv_comp_toProd p u
      ((hasFDerivAt_coordY p).mul ((hasFDerivAt_coordZ p).const_mul (2 : ℝ)).exp)
    simp only [fst_snd_toProd, snd_snd_toProd] at h
    simpa [v₀, p, u, y_mk, z_mk] using (by norm_num [p, u, y_mk, z_mk] at h; exact h)
  have hs1_cd : ContMDiff solModelWithCorners solModelWithCorners.tangent ∞
      (T% ((fun q : Sol ↦ -q.x) • constantField ((1 : ℝ), 0, 0))) :=
    hx_md_cd.smul_section (contMDiff_constantField _)
  have hs2_cd : ContMDiff solModelWithCorners solModelWithCorners.tangent ∞
      (T% ((fun q : Sol ↦ q.y * exp (2 * q.z)) • constantField (0, (1 : ℝ), 0))) :=
    hfn_md_cd.smul_section (contMDiff_constantField _)
  have hs1 : MDifferentiableAt solModelWithCorners solModelWithCorners.tangent
      (T% ((fun q : Sol ↦ -q.x) • constantField ((1 : ℝ), 0, 0))) p :=
    (hs1_cd p).mdifferentiableAt (by simp)
  have hs2 : MDifferentiableAt solModelWithCorners solModelWithCorners.tangent
      (T% ((fun q : Sol ↦ q.y * exp (2 * q.z)) • constantField (0, (1 : ℝ), 0))) p :=
    (hs2_cd p).mdifferentiableAt (by simp)
  have hs12 : MDifferentiableAt solModelWithCorners solModelWithCorners.tangent
      (T% ((fun q : Sol ↦ -q.x) • constantField ((1 : ℝ), 0, 0) +
        (fun q : Sol ↦ q.y * exp (2 * q.z)) • constantField (0, (1 : ℝ), 0))) p :=
    ((hs1_cd.add_section hs2_cd) p).mdifferentiableAt (by simp)
  have hs3 : MDifferentiableAt solModelWithCorners solModelWithCorners.tangent
      (T% (constantField (0, 0, (1 : ℝ)))) p :=
    mdifferentiableAt_constantField _ p
  have hcov : tangentSpaceCastModel solModelWithCorners p
      (solLeviCivita killingV3Erratum p v₀) = (0, 1, 1) := by
    rw [killingV3Erratum_eq_linComb,
      solLeviCivita.isCovariantDerivativeOnUniv.add hs12 hs3,
      solLeviCivita.isCovariantDerivativeOnUniv.add hs1 hs2]
    simp only [add_apply,
      solLeviCivita.covariantDerivative_smul_section_apply hx_md
        (mdifferentiableAt_constantField _ p),
      solLeviCivita.covariantDerivative_smul_section_apply hfn_md
        (mdifferentiableAt_constantField _ p),
      map_add, map_smul, hdx, hdfn, v₀, leviCivitaConnection_const_apply,
      constantField_apply, ContinuousLinearEquiv.apply_symm_apply]
    ext
    · simp [p, u, x_mk, y_mk, z_mk]
    · simp [p, u, x_mk, y_mk, z_mk]; norm_num
    · simp [p, u, x_mk, y_mk, z_mk]
  rw [inner_def, hcov, ContinuousLinearEquiv.apply_symm_apply] at h0
  simp [p, u, z_mk] at h0

/-- At every point $p \in \mathrm{Sol}$, the three Killing fields $\{\mathcal{V}_1(p),
\mathcal{V}_2(p), \mathcal{V}_3(p)\}$ are linearly independent. -/
theorem linearIndependent_killingV1_V2_V3 (p : Sol) :
    LinearIndependent ℝ ![killingV1 p, killingV2 p, killingV3 p] := by
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  rw [Fin.sum_univ_three] at hsum
  have hc := congr_arg (tangentSpaceCastModel solModelWithCorners p) hsum
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, killingV1_eq_constantField, killingV2_eq_constantField,
    killingV3_eq_linComb, Pi.add_apply, map_add, map_smul, map_zero,
    constantField_apply, ContinuousLinearEquiv.apply_symm_apply] at hc
  have h0 : c 0 + c 2 * (-p.x) = 0 := by simpa using congr_arg Prod.fst hc
  have h1 : c 1 + c 2 * p.y = 0 := by simpa using congr_arg (fun q : SolModel ↦ q.2.1) hc
  have h2 : c 2 = 0 := by simpa using congr_arg (fun q : SolModel ↦ q.2.2) hc
  intro i
  fin_cases i
  · change c 0 = 0
    linear_combination h0 + p.x * h2
  · change c 1 = 0
    linear_combination h1 - p.y * h2
  · exact h2

/-! ### 3. Proposition `\ref{Prop-general-helices}` (i):
obstruction for $\mathcal{V}_1, \mathcal{V}_2$ -/

private lemma eq_const_of_deriv_zero_open_preconnected {f : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hconn : IsPreconnected U) (hf : ContDiffOn ℝ ∞ f U)
    (hd : ∀ s ∈ U, deriv f s = 0) {s₀ : ℝ} (hs₀ : s₀ ∈ U) :
    ∀ s ∈ U, f s = f s₀ := by
  have hball_const : ∀ s ∈ U, ∃ ε > 0, Metric.ball s ε ⊆ U ∧
      ∀ x ∈ Metric.ball s ε, f x = f s := fun s hs ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU s hs
    refine ⟨ε, hε, hball, fun x hx ↦ ?_⟩
    rw [Real.ball_eq_Ioo] at hx
    rcases lt_trichotomy x s with hxs | rfl | hsx
    · have hab_sub : Set.Icc x s ⊆ Metric.ball s ε := by
        rw [Real.ball_eq_Ioo]
        exact fun y hy ↦ ⟨lt_of_lt_of_le hx.1 hy.1, lt_of_le_of_lt hy.2 (by linarith)⟩
      obtain ⟨c, hcIoo, hc_eq⟩ := exists_deriv_eq_slope f hxs
        (hf.continuousOn.mono (hab_sub.trans hball))
        ((hf.differentiableOn (by simp)).mono
          ((Set.Ioo_subset_Icc_self.trans hab_sub).trans hball))
      have hc0 : deriv f c = 0 := hd c (hball (hab_sub (Set.Ioo_subset_Icc_self hcIoo)))
      rw [hc0, eq_comm, div_eq_zero_iff] at hc_eq
      exact (sub_eq_zero.1 (hc_eq.resolve_right (sub_ne_zero.2 hxs.ne'))).symm
    · rfl
    · have hab_sub : Set.Icc s x ⊆ Metric.ball s ε := by
        rw [Real.ball_eq_Ioo]
        exact fun y hy ↦ ⟨lt_of_lt_of_le (by linarith) hy.1, lt_of_le_of_lt hy.2 hx.2⟩
      obtain ⟨c, hcIoo, hc_eq⟩ := exists_deriv_eq_slope f hsx
        (hf.continuousOn.mono (hab_sub.trans hball))
        ((hf.differentiableOn (by simp)).mono
          ((Set.Ioo_subset_Icc_self.trans hab_sub).trans hball))
      have hc0 : deriv f c = 0 := hd c (hball (hab_sub (Set.Ioo_subset_Icc_self hcIoo)))
      rw [hc0, eq_comm, div_eq_zero_iff] at hc_eq
      exact sub_eq_zero.1 (hc_eq.resolve_right (sub_ne_zero.2 hsx.ne'))
  let u : Set ℝ := {s ∈ U | f s = f s₀}
  let v : Set ℝ := {s ∈ U | f s ≠ f s₀}
  have hu : IsOpen u := Metric.isOpen_iff.2 fun s ⟨hsU, hfs⟩ ↦ by
    obtain ⟨ε, hε, hball, hconst⟩ := hball_const s hsU
    exact ⟨ε, hε, fun x hx ↦ ⟨hball hx, (hconst x hx).trans hfs⟩⟩
  have hv : IsOpen v := Metric.isOpen_iff.2 fun s ⟨hsU, hfs⟩ ↦ by
    obtain ⟨ε, hε, hball, hconst⟩ := hball_const s hsU
    exact ⟨ε, hε, fun x hx ↦ ⟨hball hx, fun hfx ↦ hfs ((hconst x hx).symm.trans hfx)⟩⟩
  intro s hs
  by_contra hne
  obtain ⟨x, _, hxu, hxv⟩ := hconn u v hu hv
    (fun r hr ↦ by by_cases hfr : f r = f s₀ <;> [exact Or.inl ⟨hr, hfr⟩; exact Or.inr ⟨hr, hfr⟩])
    ⟨s₀, hs₀, hs₀, rfl⟩ ⟨s, hs, hs, hne⟩
  exact hxv.2 hxu.2

private lemma deriv_eq_zero_of_const_on_open {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) {c : ℝ}
    (hf : ∀ s ∈ U, f s = c) {s : ℝ} (hs : s ∈ U) : deriv f s = 0 := by
  have hev : f =ᶠ[𝓝 s] fun _ ↦ c := Filter.eventually_of_mem (hU.mem_nhds hs) hf
  rw [hev.deriv_eq, deriv_const']

private lemma const_of_sq_eq_const_on_open_preconnected {f : ℝ → ℝ} {U : Set ℝ}
    (hconn : IsPreconnected U) (hf : ContDiffOn ℝ ∞ f U) {c : ℝ}
    (hsq : ∀ s ∈ U, f s ^ 2 = c) {s₀ : ℝ} (hs₀ : s₀ ∈ U) :
    ∀ s ∈ U, f s = f s₀ := by
  let P : Polynomial ℝ := Polynomial.X ^ 2 - Polynomial.C c
  have hP : P ≠ 0 := fun h0 ↦ by
    have h2 := congr_arg (fun q : Polynomial ℝ ↦ q.coeff 2) h0
    simp [P] at h2
  have hfin : (f '' U).Finite :=
    (P.roots.toFinset.finite_toSet).subset fun y ⟨s, hs, hsy⟩ ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot, ← hsy]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero]
      exact hsq s hs
  let u : Set ℝ := ({f s₀} : Set ℝ)ᶜ
  let v : Set ℝ := (f '' U \ {f s₀})ᶜ
  have hu : IsOpen u := isClosed_singleton.isOpen_compl
  have hv : IsOpen v := hfin.sdiff.isClosed.isOpen_compl
  intro s hs
  by_contra hne
  obtain ⟨y, hyImg, hyu, hyv⟩ := (hconn.image f hf.continuousOn) u v hu hv
    (fun y hy ↦ by
      by_cases hys : y = f s₀
      · exact Or.inr fun hmem ↦ hmem.2 hys
      · exact Or.inl hys)
    ⟨f s, ⟨s, hs, rfl⟩, hne⟩ ⟨f s₀, ⟨s₀, hs₀, rfl⟩, fun hmem ↦ hmem.2 rfl⟩
  exact hyv ⟨hyImg, hyu⟩

private lemma mdifferentiableAt_of_contMDiffOn_open {γ : ℝ → Sol} {U : Set ℝ} (hU : IsOpen U)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) solModelWithCorners ∞ γ U) {s : ℝ} (hs : s ∈ U) :
    MDifferentiableAt 𝓘(ℝ, ℝ) solModelWithCorners γ s :=
  ((hγ.mdifferentiableOn (by simp)) s hs).mdifferentiableAt (hU.mem_nhds hs)

private lemma contDiffOn_coords_of_contMDiffOn {γ : ℝ → Sol} {U : Set ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) solModelWithCorners ∞ γ U) :
    ContDiffOn ℝ ∞ (fun s ↦ (γ s).x) U ∧
      ContDiffOn ℝ ∞ (fun s ↦ (γ s).y) U ∧
      ContDiffOn ℝ ∞ (fun s ↦ (γ s).z) U := by
  have hprod : ContMDiffOn 𝓘(ℝ, ℝ) solModelWithCorners ∞ (toProd ∘ γ) U := by
    simpa only [coe_toProdDiffeomorph] using
      (toProdDiffeomorph.contMDiff (n := ∞)).comp_contMDiffOn hγ
  have hcd : ContDiffOn ℝ ∞ (fun s ↦ ((γ s).x, (γ s).y, (γ s).z)) U := by
    have h1 := contMDiffOn_iff_contDiffOn.mp hprod
    refine h1.congr fun s _ ↦ ?_
    ext <;> simp
  exact ⟨hcd.fst, hcd.snd.fst, hcd.snd.snd⟩

private lemma solCovAccel_eq_frame_of_isOpen {γ : ℝ → Sol} {U : Set ℝ} (hU : IsOpen U)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) solModelWithCorners ∞ γ U) {s : ℝ} (hs : s ∈ U) :
    let x' := deriv (fun r ↦ (γ r).x) s
    let y' := deriv (fun r ↦ (γ r).y) s
    let z' := deriv (fun r ↦ (γ r).z) s
    let x'' := deriv (deriv (fun r ↦ (γ r).x)) s
    let y'' := deriv (deriv (fun r ↦ (γ r).y)) s
    let z'' := deriv (deriv (fun r ↦ (γ r).z)) s
    solCovAccel γ U s =
      (exp (γ s).z * (x'' + 2 * x' * z')) • e1 (γ s) +
        (exp (-(γ s).z) * (y'' - 2 * y' * z')) • e2 (γ s) +
        (z'' - exp (2 * (γ s).z) * x' ^ 2 + exp (-2 * (γ s).z) * y' ^ 2) • e3 (γ s) := by
  dsimp only
  obtain ⟨hx, hy, hz⟩ := contDiffOn_coords_of_contMDiffOn hγ
  have hx1 : ContDiffOn ℝ ∞ (deriv (fun r ↦ (γ r).x)) U :=
    (hx.derivWithin hU.uniqueDiffOn (m := ∞) (by simp)).congr
      fun r hr ↦ (derivWithin_of_mem_nhds (hU.mem_nhds hr)).symm
  have hy1 : ContDiffOn ℝ ∞ (deriv (fun r ↦ (γ r).y)) U :=
    (hy.derivWithin hU.uniqueDiffOn (m := ∞) (by simp)).congr
      fun r hr ↦ (derivWithin_of_mem_nhds (hU.mem_nhds hr)).symm
  have hz1 : ContDiffOn ℝ ∞ (deriv (fun r ↦ (γ r).z)) U :=
    (hz.derivWithin hU.uniqueDiffOn (m := ∞) (by simp)).congr
      fun r hr ↦ (derivWithin_of_mem_nhds (hU.mem_nhds hr)).symm
  have hT1_eq : EqOn (fun r ↦ frameCoord1 (γ r) (solUnitTangent γ U r))
      (fun r ↦ deriv (fun q ↦ (γ q).x) r * exp (γ r).z) U := fun r hr ↦
    frameCoord1_solUnitTangent hU hγ hr
  have hT2_eq : EqOn (fun r ↦ frameCoord2 (γ r) (solUnitTangent γ U r))
      (fun r ↦ deriv (fun q ↦ (γ q).y) r * exp (-(γ r).z)) U := fun r hr ↦
    frameCoord2_solUnitTangent hU hγ hr
  have hT3_eq : EqOn (fun r ↦ frameCoord3 (γ r) (solUnitTangent γ U r))
      (fun r ↦ deriv (fun q ↦ (γ q).z) r) U := fun r hr ↦
    frameCoord3_solUnitTangent hU hγ hr
  have hd1 : HasDerivAt (fun r ↦ deriv (fun q ↦ (γ q).x) r * exp (γ r).z)
      (deriv (deriv (fun r ↦ (γ r).x)) s * exp (γ s).z +
        deriv (fun r ↦ (γ r).x) s * (exp (γ s).z * deriv (fun r ↦ (γ r).z) s)) s :=
    ((hx1.differentiableOn (by simp) s hs).differentiableAt (hU.mem_nhds hs)).hasDerivAt.mul
      ((hz.differentiableOn (by simp) s hs).differentiableAt (hU.mem_nhds hs)).hasDerivAt.exp
  have hd2 : HasDerivAt (fun r ↦ deriv (fun q ↦ (γ q).y) r * exp (-(γ r).z))
      (deriv (deriv (fun r ↦ (γ r).y)) s * exp (-(γ s).z) +
        deriv (fun r ↦ (γ r).y) s * (exp (-(γ s).z) * (-deriv (fun r ↦ (γ r).z) s))) s :=
    ((hy1.differentiableOn (by simp) s hs).differentiableAt (hU.mem_nhds hs)).hasDerivAt.mul
      ((hz.differentiableOn (by simp) s hs).differentiableAt (hU.mem_nhds hs)).hasDerivAt.neg.exp
  have hd3 : HasDerivAt (fun r ↦ deriv (fun q ↦ (γ q).z) r)
      (deriv (deriv (fun r ↦ (γ r).z)) s) s :=
    ((hz1.differentiableOn (by simp) s hs).differentiableAt (hU.mem_nhds hs)).hasDerivAt
  have hev := hU.mem_nhds hs
  have hf1 : HasDerivAt (fun r ↦ frameCoord1 (γ r) (solUnitTangent γ U r)) _ s :=
    hd1.congr_of_eventuallyEq (Filter.eventually_of_mem hev hT1_eq)
  have hf2 : HasDerivAt (fun r ↦ frameCoord2 (γ r) (solUnitTangent γ U r)) _ s :=
    hd2.congr_of_eventuallyEq (Filter.eventually_of_mem hev hT2_eq)
  have hf3 : HasDerivAt (fun r ↦ frameCoord3 (γ r) (solUnitTangent γ U r)) _ s :=
    hd3.congr_of_eventuallyEq (Filter.eventually_of_mem hev hT3_eq)
  have hT1s : frameCoord1 (γ s) (solUnitTangent γ U s) =
      deriv (fun q ↦ (γ q).x) s * exp (γ s).z := hT1_eq hs
  have hT2s : frameCoord2 (γ s) (solUnitTangent γ U s) =
      deriv (fun q ↦ (γ q).y) s * exp (-(γ s).z) := hT2_eq hs
  have hT3s : frameCoord3 (γ s) (solUnitTangent γ U s) =
      deriv (fun q ↦ (γ q).z) s := hT3_eq hs
  rw [solCovAccel_def,
    alongCurveWithin_sol_eq_of_isOpen hU hs
      (mdifferentiableAt_of_contMDiffOn_open hU hγ hs).mdifferentiableWithinAt
      hf1.differentiableAt.differentiableWithinAt
      hf2.differentiableAt.differentiableWithinAt
      hf3.differentiableAt.differentiableWithinAt]
  dsimp only
  rw [derivWithin_of_mem_nhds hev, derivWithin_of_mem_nhds hev, derivWithin_of_mem_nhds hev,
    hf1.deriv, hf2.deriv, hf3.deriv, ← solUnitTangent_def, hT1s, hT2s, hT3s]
  have he1 : exp (γ s).z * exp (γ s).z = exp (2 * (γ s).z) := by rw [← exp_add]; ring_nf
  have he2 : exp (-(γ s).z) * exp (-(γ s).z) = exp (-2 * (γ s).z) := by rw [← exp_add]; ring_nf
  apply ext_frameCoord <;> simp
  · ring
  · ring
  · simp only [neg_mul] at he2
    linear_combination -deriv (fun r ↦ (γ r).x) s ^ 2 * he1 +
      deriv (fun r ↦ (γ r).y) s ^ 2 * he2

private lemma frameCoord_linComb (p : Sol) (c₁ c₂ c₃ : ℝ) :
    frameCoord1 p (c₁ • e1 p + c₂ • e2 p + c₃ • e3 p) = c₁ ∧
      frameCoord2 p (c₁ • e1 p + c₂ • e2 p + c₃ • e3 p) = c₂ ∧
      frameCoord3 p (c₁ • e1 p + c₂ • e2 p + c₃ • e3 p) = c₃ := by
  simp only [frameCoord1_add, frameCoord2_add, frameCoord3_add,
    frameCoord1_smul, frameCoord2_smul, frameCoord3_smul,
    frameCoord1_e1, frameCoord1_e2, frameCoord1_e3,
    frameCoord2_e1, frameCoord2_e2, frameCoord2_e3,
    frameCoord3_e1, frameCoord3_e2, frameCoord3_e3,
    mul_one, mul_zero, add_zero, zero_add, and_self]

private lemma norm_sq_frame_linComb (p : Sol) (c₁ c₂ c₃ : ℝ) :
    ‖c₁ • e1 p + c₂ • e2 p + c₃ • e3 p‖ ^ 2 = c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := frameCoord_linComb p c₁ c₂ c₃
  rw [norm_sq_eq_frameCoord_sq, h1, h2, h3]

private lemma frameCoord_linComb' (p : Sol) (c₁ c₂ : ℝ) :
    frameCoord1 p (c₁ • e1 p + c₂ • e2 p + e3 p) = c₁ ∧
      frameCoord2 p (c₁ • e1 p + c₂ • e2 p + e3 p) = c₂ ∧
      frameCoord3 p (c₁ • e1 p + c₂ • e2 p + e3 p) = 1 := by
  simpa only [one_smul] using frameCoord_linComb p c₁ c₂ 1

private lemma solGeodesicCurvature_sq_eq_of_isOpen {γ : ℝ → Sol} {U : Set ℝ} (hU : IsOpen U)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) solModelWithCorners ∞ γ U) {s : ℝ} (hs : s ∈ U) :
    let x' := deriv (fun r ↦ (γ r).x) s
    let y' := deriv (fun r ↦ (γ r).y) s
    let z' := deriv (fun r ↦ (γ r).z) s
    let x'' := deriv (deriv (fun r ↦ (γ r).x)) s
    let y'' := deriv (deriv (fun r ↦ (γ r).y)) s
    let z'' := deriv (deriv (fun r ↦ (γ r).z)) s
    solGeodesicCurvature γ U s ^ 2 =
      exp (2 * (γ s).z) * (x'' + 2 * x' * z') ^ 2 +
        exp (-2 * (γ s).z) * (y'' - 2 * y' * z') ^ 2 +
        (z'' - exp (2 * (γ s).z) * x' ^ 2 + exp (-2 * (γ s).z) * y' ^ 2) ^ 2 := by
  dsimp only
  rw [solGeodesicCurvature_def, ← real_inner_self_eq_norm_sq,
    solCovAccel_eq_frame_of_isOpen hU hγ hs, inner_eq_frameCoord]
  obtain ⟨hc1, hc2, hc3⟩ := frameCoord_linComb (γ s) _ _ _
  rw [hc1, hc2, hc3]
  have he1 : exp (γ s).z * exp (γ s).z = exp (2 * (γ s).z) := by rw [← exp_add]; ring_nf
  have he2 : exp (-(γ s).z) * exp (-(γ s).z) = exp (-2 * (γ s).z) := by rw [← exp_add]; ring_nf
  rw [← he1, ← he2]
  ring

/-- **Proposition `\ref{Prop-general-helices}` (i) for $\mathcal{V}_1$**: On any nonempty
connected open interval $U \subseteq \mathbb{R}$, there is no smooth unit-speed proper triharmonic
curve $\gamma$ in `Sol` along which both $\|\mathcal{V}_1(\gamma(s))\|$ and
$\langle \mathcal{V}_1(\gamma(s)), T(s) \rangle$ are constant. -/
theorem not_isProperTriharmonicCurveWithin_of_const_killingV1 {γ : ℝ → Sol} {U : Set ℝ}
    (hopen : IsOpen U) (hconn : IsPreconnected U) (hU : U.Nonempty)
    (hcd : ContMDiffOn 𝓘(ℝ, ℝ) solModelWithCorners ∞ γ U)
    (hunit : ∀ s ∈ U, ‖curveVelocityWithin solModelWithCorners γ U s‖ = 1)
    (hnorm : ∃ cV : ℝ, ∀ s ∈ U, ‖killingV1 (γ s)‖ = cV)
    (hinner : ∃ cA : ℝ, ∀ s ∈ U,
      ⟪killingV1 (γ s), curveVelocityWithin solModelWithCorners γ U s⟫ = cA) :
    ¬ IsProperTriharmonicCurveWithin solModelWithCorners solLeviCivita γ U := by
  intro htri
  obtain ⟨s₀, hs₀⟩ := hU
  obtain ⟨cV, hcV⟩ := hnorm
  obtain ⟨cA, hcA⟩ := hinner
  have hexp_z : ∀ s ∈ U, exp (γ s).z = exp (γ s₀).z := fun s hs ↦ by
    have he1 : ∀ p : Sol, ‖e1 p‖ = 1 := fun p ↦ (orthonormal_solFrame p).1 0
    have h1 : ‖killingV1 (γ s)‖ = exp (γ s).z := by
      rw [killingV1, norm_smul, Real.norm_of_nonneg (exp_pos _).le, he1, mul_one]
    have h2 : ‖killingV1 (γ s₀)‖ = exp (γ s₀).z := by
      rw [killingV1, norm_smul, Real.norm_of_nonneg (exp_pos _).le, he1, mul_one]
    linarith [hcV s hs, hcV s₀ hs₀]
  have hz_const : ∀ s ∈ U, (γ s).z = (γ s₀).z := fun s hs ↦
    exp_injective (hexp_z s hs)
  have hz'_zero : ∀ s ∈ U, deriv (fun r ↦ (γ r).z) s = 0 := fun s hs ↦
    deriv_eq_zero_of_const_on_open hopen hz_const hs
  have hz''_zero : ∀ s ∈ U, deriv (deriv (fun r ↦ (γ r).z)) s = 0 := fun s hs ↦
    deriv_eq_zero_of_const_on_open hopen hz'_zero hs
  have hT_eq : ∀ s ∈ U, curveVelocityWithin solModelWithCorners γ U s =
      solUnitTangent γ U s := fun s hs ↦ (solUnitTangent_def γ U s).symm
  have hx'_const : ∀ s ∈ U, deriv (fun r ↦ (γ r).x) s = deriv (fun r ↦ (γ r).x) s₀ := by
    have hinner_val : ∀ s ∈ U,
        ⟪killingV1 (γ s), curveVelocityWithin solModelWithCorners γ U s⟫ =
          exp (2 * (γ s₀).z) * deriv (fun r ↦ (γ r).x) s := fun s hs ↦ by
      rw [hT_eq s hs, killingV1, inner_smul_left, RCLike.conj_to_real,
        real_inner_comm, ← frameCoord1_def, frameCoord1_solUnitTangent hopen hcd hs, hz_const s hs]
      have he : exp (γ s₀).z * (deriv (fun r ↦ (γ r).x) s * exp (γ s₀).z) =
          (exp (γ s₀).z * exp (γ s₀).z) * deriv (fun r ↦ (γ r).x) s := by ring
      rw [he, ← exp_add, two_mul]
    intro s hs
    have h1 := hcA s hs
    have h2 := hcA s₀ hs₀
    rw [hinner_val s hs] at h1
    rw [hinner_val s₀ hs₀] at h2
    exact mul_left_cancel₀ (exp_ne_zero _) (h1.trans h2.symm)
  have hx''_zero : ∀ s ∈ U, deriv (deriv (fun r ↦ (γ r).x)) s = 0 := fun s hs ↦
    deriv_eq_zero_of_const_on_open hopen hx'_const hs
  obtain ⟨_, hy_cd, _⟩ := contDiffOn_coords_of_contMDiffOn hcd
  have hy1_cd : ContDiffOn ℝ ∞ (deriv (fun r ↦ (γ r).y)) U :=
    (hy_cd.derivWithin hopen.uniqueDiffOn (m := ∞) (by simp)).congr
      fun r hr ↦ (derivWithin_of_mem_nhds (hopen.mem_nhds hr)).symm
  have hy'_sq : ∀ s ∈ U, deriv (fun r ↦ (γ r).y) s ^ 2 =
      exp (2 * (γ s₀).z) *
        (1 - (exp (γ s₀).z * deriv (fun r ↦ (γ r).x) s₀) ^ 2) := fun s hs ↦ by
    have hu : ‖solUnitTangent γ U s‖ ^ 2 = 1 := by
      rw [← hT_eq s hs, hunit s hs, one_pow]
    rw [norm_sq_eq_frameCoord_sq,
      frameCoord1_solUnitTangent hopen hcd hs, frameCoord2_solUnitTangent hopen hcd hs,
      frameCoord3_solUnitTangent hopen hcd hs, hz_const s hs, hx'_const s hs, hz'_zero s hs] at hu
    have he1 : exp (-(γ s₀).z) ^ 2 * exp (2 * (γ s₀).z) = 1 := by
      rw [sq, ← exp_add, ← exp_add]; ring_nf; exact exp_zero
    calc deriv (fun r ↦ (γ r).y) s ^ 2
        = (deriv (fun r ↦ (γ r).y) s * exp (-(γ s₀).z)) ^ 2 * exp (2 * (γ s₀).z) := by
            rw [mul_pow]; linear_combination -deriv (fun r ↦ (γ r).y) s ^ 2 * he1
      _ = exp (2 * (γ s₀).z) *
            (1 - (exp (γ s₀).z * deriv (fun r ↦ (γ r).x) s₀) ^ 2) := by
            linear_combination exp (2 * (γ s₀).z) * hu
  have hy'_const : ∀ s ∈ U, deriv (fun r ↦ (γ r).y) s = deriv (fun r ↦ (γ r).y) s₀ :=
    const_of_sq_eq_const_on_open_preconnected hconn hy1_cd hy'_sq hs₀
  have hy''_zero : ∀ s ∈ U, deriv (deriv (fun r ↦ (γ r).y)) s = 0 := fun s hs ↦
    deriv_eq_zero_of_const_on_open hopen hy'_const hs
  set α₁ := exp (γ s₀).z * deriv (fun r ↦ (γ r).x) s₀
  set α₂ := exp (-(γ s₀).z) * deriv (fun r ↦ (γ r).y) s₀
  by_cases hflat : α₂ ^ 2 - α₁ ^ 2 = 0
  · rw [isProperTriharmonicCurveWithin_iff] at htri
    obtain ⟨_, hnot_harm⟩ := htri
    apply hnot_harm
    rw [isHarmonicCurveWithin_iff]
    intro s hs
    have hfun : curveVelocityWithin solModelWithCorners γ U = solUnitTangent γ U :=
      funext fun r ↦ (solUnitTangent_def γ U r).symm
    rw [curveTensionWithin_def, accelerationWithin_def, hfun, ← solCovAccel_def,
      solCovAccel_eq_frame_of_isOpen hopen hcd hs, hx''_zero s hs, hy''_zero s hs,
      hz''_zero s hs, hz'_zero s hs, hz_const s hs, hx'_const s hs, hy'_const s hs]
    have hcoeff : 0 - exp (2 * (γ s₀).z) * deriv (fun r ↦ (γ r).x) s₀ ^ 2 +
        exp (-2 * (γ s₀).z) * deriv (fun r ↦ (γ r).y) s₀ ^ 2 = α₂ ^ 2 - α₁ ^ 2 := by
      dsimp only [α₁, α₂]
      rw [mul_pow, mul_pow, sq (exp _), sq (exp _), ← exp_add, ← exp_add]
      ring_nf
    rw [hcoeff, hflat]
    simp
  · set a := |α₂ ^ 2 - α₁ ^ 2|
    have ha_pos : 0 < a := abs_pos.2 hflat
    have hκ_eq : ∀ s ∈ U, solGeodesicCurvature γ U s = a := fun s hs ↦ by
      have hsq : solGeodesicCurvature γ U s ^ 2 = a ^ 2 := by
        rw [solGeodesicCurvature_sq_eq_of_isOpen hopen hcd hs, hx''_zero s hs, hy''_zero s hs,
          hz''_zero s hs, hz'_zero s hs, hz_const s hs, hx'_const s hs, hy'_const s hs]
        have hcoeff : 0 - exp (2 * (γ s₀).z) * deriv (fun r ↦ (γ r).x) s₀ ^ 2 +
            exp (-2 * (γ s₀).z) * deriv (fun r ↦ (γ r).y) s₀ ^ 2 = α₂ ^ 2 - α₁ ^ 2 := by
          dsimp only [α₁, α₂]
          rw [mul_pow, mul_pow, sq (exp _), sq (exp _), ← exp_add, ← exp_add]
          ring_nf
        rw [hcoeff, sq_abs]
        ring
      nlinarith [solGeodesicCurvature_nonneg γ U s]
    have hfrenet : IsSolFrenetCurveOn γ U :=
      ⟨hopen, hcd, fun s hs ↦ by rw [← hT_eq s hs]; exact hunit s hs,
        fun s hs ↦ by rw [hκ_eq s hs]; exact ha_pos⟩
    have hN3_nonzero : frameCoord3 (γ s₀) (solPrincipalNormal γ U s₀) ≠ 0 := by
      rw [hfrenet.frameCoord3_solPrincipalNormal_eq hs₀, hκ_eq s₀ hs₀, hz''_zero s₀ hs₀]
      have hcoeff : 0 - exp (2 * (γ s₀).z) * deriv (fun r ↦ (γ r).x) s₀ ^ 2 +
          exp (-2 * (γ s₀).z) * deriv (fun r ↦ (γ r).y) s₀ ^ 2 = α₂ ^ 2 - α₁ ^ 2 := by
        dsimp only [α₁, α₂]
        rw [mul_pow, mul_pow, sq (exp _), sq (exp _), ← exp_add, ← exp_add]
        ring_nf
      rw [hcoeff]
      exact mul_ne_zero (inv_ne_zero ha_pos.ne') hflat
    have hN3_zero : frameCoord3 (γ s₀) (solPrincipalNormal γ U s₀) = 0 := by
      have hhel : IsSolFrenetHelixOn γ U a (solTorsion γ U s₀) :=
        ⟨hfrenet, ha_pos, hκ_eq, fun s hs ↦ by
          rw [hfrenet.solTorsion_eq_div hs, hfrenet.solTorsion_eq_div hs₀,
            solTorsionNum_def, solTorsionNum_def, solTorsionDenom_def, solTorsionDenom_def]
          simp only [iteratedDeriv_succ, iteratedDeriv_zero,
            hx'_const s hs, hy'_const s hs, hz'_zero s hs, hz'_zero s₀ hs₀,
            hx''_zero s hs, hy''_zero s hs, hz''_zero s hs,
            hx''_zero s₀ hs₀, hy''_zero s₀ hs₀, hz''_zero s₀ hs₀,
            deriv_eq_zero_of_const_on_open hopen hx''_zero hs,
            deriv_eq_zero_of_const_on_open hopen hy''_zero hs,
            deriv_eq_zero_of_const_on_open hopen hz''_zero hs,
            deriv_eq_zero_of_const_on_open hopen hx''_zero hs₀,
            deriv_eq_zero_of_const_on_open hopen hy''_zero hs₀,
            deriv_eq_zero_of_const_on_open hopen hz''_zero hs₀,
            hz_const s hs]⟩
      exact hhel.frameCoord3_solPrincipalNormal_eq_zero htri hs₀
    exact hN3_nonzero hN3_zero

/-- **Proposition `\ref{Prop-general-helices}` (i) for $\mathcal{V}_2$**: On any nonempty
connected open interval $U \subseteq \mathbb{R}$, there is no smooth unit-speed proper triharmonic
curve $\gamma$ in `Sol` along which both $\|\mathcal{V}_2(\gamma(s))\|$ and
$\langle \mathcal{V}_2(\gamma(s)), T(s) \rangle$ are constant. -/
theorem not_isProperTriharmonicCurveWithin_of_const_killingV2 {γ : ℝ → Sol} {U : Set ℝ}
    (hopen : IsOpen U) (hconn : IsPreconnected U) (hU : U.Nonempty)
    (hcd : ContMDiffOn 𝓘(ℝ, ℝ) solModelWithCorners ∞ γ U)
    (hunit : ∀ s ∈ U, ‖curveVelocityWithin solModelWithCorners γ U s‖ = 1)
    (hnorm : ∃ cV : ℝ, ∀ s ∈ U, ‖killingV2 (γ s)‖ = cV)
    (hinner : ∃ cA : ℝ, ∀ s ∈ U,
      ⟪killingV2 (γ s), curveVelocityWithin solModelWithCorners γ U s⟫ = cA) :
    ¬ IsProperTriharmonicCurveWithin solModelWithCorners solLeviCivita γ U := by
  intro htri
  obtain ⟨s₀, hs₀⟩ := hU
  obtain ⟨cV, hcV⟩ := hnorm
  obtain ⟨cA, hcA⟩ := hinner
  have hexp_nz : ∀ s ∈ U, exp (-(γ s).z) = exp (-(γ s₀).z) := fun s hs ↦ by
    have he2 : ∀ p : Sol, ‖e2 p‖ = 1 := fun p ↦ (orthonormal_solFrame p).1 1
    have h1 : ‖killingV2 (γ s)‖ = exp (-(γ s).z) := by
      rw [killingV2, norm_smul, Real.norm_of_nonneg (exp_pos _).le, he2, mul_one]
    have h2 : ‖killingV2 (γ s₀)‖ = exp (-(γ s₀).z) := by
      rw [killingV2, norm_smul, Real.norm_of_nonneg (exp_pos _).le, he2, mul_one]
    linarith [hcV s hs, hcV s₀ hs₀]
  have hz_const : ∀ s ∈ U, (γ s).z = (γ s₀).z := fun s hs ↦
    neg_injective (exp_injective (hexp_nz s hs))
  have hz'_zero : ∀ s ∈ U, deriv (fun r ↦ (γ r).z) s = 0 := fun s hs ↦
    deriv_eq_zero_of_const_on_open hopen hz_const hs
  have hz''_zero : ∀ s ∈ U, deriv (deriv (fun r ↦ (γ r).z)) s = 0 := fun s hs ↦
    deriv_eq_zero_of_const_on_open hopen hz'_zero hs
  have hT_eq : ∀ s ∈ U, curveVelocityWithin solModelWithCorners γ U s =
      solUnitTangent γ U s := fun s hs ↦ (solUnitTangent_def γ U s).symm
  have hy'_const : ∀ s ∈ U, deriv (fun r ↦ (γ r).y) s = deriv (fun r ↦ (γ r).y) s₀ := by
    have hinner_val : ∀ s ∈ U,
        ⟪killingV2 (γ s), curveVelocityWithin solModelWithCorners γ U s⟫ =
          exp (-2 * (γ s₀).z) * deriv (fun r ↦ (γ r).y) s := fun s hs ↦ by
      rw [hT_eq s hs, killingV2, inner_smul_left, RCLike.conj_to_real,
        real_inner_comm, ← frameCoord2_def, frameCoord2_solUnitTangent hopen hcd hs, hz_const s hs]
      have he : exp (-(γ s₀).z) * (deriv (fun r ↦ (γ r).y) s * exp (-(γ s₀).z)) =
          (exp (-(γ s₀).z) * exp (-(γ s₀).z)) * deriv (fun r ↦ (γ r).y) s := by ring
      rw [he, ← exp_add]
      congr 2
      ring
    intro s hs
    have h1 := hcA s hs
    have h2 := hcA s₀ hs₀
    rw [hinner_val s hs] at h1
    rw [hinner_val s₀ hs₀] at h2
    exact mul_left_cancel₀ (exp_ne_zero _) (h1.trans h2.symm)
  have hy''_zero : ∀ s ∈ U, deriv (deriv (fun r ↦ (γ r).y)) s = 0 := fun s hs ↦
    deriv_eq_zero_of_const_on_open hopen hy'_const hs
  obtain ⟨hx_cd, _, _⟩ := contDiffOn_coords_of_contMDiffOn hcd
  have hx1_cd : ContDiffOn ℝ ∞ (deriv (fun r ↦ (γ r).x)) U :=
    (hx_cd.derivWithin hopen.uniqueDiffOn (m := ∞) (by simp)).congr
      fun r hr ↦ (derivWithin_of_mem_nhds (hopen.mem_nhds hr)).symm
  have hx'_sq : ∀ s ∈ U, deriv (fun r ↦ (γ r).x) s ^ 2 =
      exp (-2 * (γ s₀).z) *
        (1 - (exp (-(γ s₀).z) * deriv (fun r ↦ (γ r).y) s₀) ^ 2) := fun s hs ↦ by
    have hu : ‖solUnitTangent γ U s‖ ^ 2 = 1 := by
      rw [← hT_eq s hs, hunit s hs, one_pow]
    rw [norm_sq_eq_frameCoord_sq,
      frameCoord1_solUnitTangent hopen hcd hs, frameCoord2_solUnitTangent hopen hcd hs,
      frameCoord3_solUnitTangent hopen hcd hs, hz_const s hs, hy'_const s hs, hz'_zero s hs] at hu
    have he1 : exp (γ s₀).z ^ 2 * exp (-2 * (γ s₀).z) = 1 := by
      rw [sq, ← exp_add, ← exp_add]; ring_nf; exact exp_zero
    calc deriv (fun r ↦ (γ r).x) s ^ 2
        = (deriv (fun r ↦ (γ r).x) s * exp (γ s₀).z) ^ 2 * exp (-2 * (γ s₀).z) := by
            rw [mul_pow]; linear_combination -deriv (fun r ↦ (γ r).x) s ^ 2 * he1
      _ = exp (-2 * (γ s₀).z) *
            (1 - (exp (-(γ s₀).z) * deriv (fun r ↦ (γ r).y) s₀) ^ 2) := by
            linear_combination exp (-2 * (γ s₀).z) * hu
  have hx'_const : ∀ s ∈ U, deriv (fun r ↦ (γ r).x) s = deriv (fun r ↦ (γ r).x) s₀ :=
    const_of_sq_eq_const_on_open_preconnected hconn hx1_cd hx'_sq hs₀
  have hx''_zero : ∀ s ∈ U, deriv (deriv (fun r ↦ (γ r).x)) s = 0 := fun s hs ↦
    deriv_eq_zero_of_const_on_open hopen hx'_const hs
  set α₁ := exp (γ s₀).z * deriv (fun r ↦ (γ r).x) s₀
  set α₂ := exp (-(γ s₀).z) * deriv (fun r ↦ (γ r).y) s₀
  by_cases hflat : α₂ ^ 2 - α₁ ^ 2 = 0
  · rw [isProperTriharmonicCurveWithin_iff] at htri
    obtain ⟨_, hnot_harm⟩ := htri
    apply hnot_harm
    rw [isHarmonicCurveWithin_iff]
    intro s hs
    have hfun : curveVelocityWithin solModelWithCorners γ U = solUnitTangent γ U :=
      funext fun r ↦ (solUnitTangent_def γ U r).symm
    rw [curveTensionWithin_def, accelerationWithin_def, hfun, ← solCovAccel_def,
      solCovAccel_eq_frame_of_isOpen hopen hcd hs, hx''_zero s hs, hy''_zero s hs,
      hz''_zero s hs, hz'_zero s hs, hz_const s hs, hx'_const s hs, hy'_const s hs]
    have hcoeff : 0 - exp (2 * (γ s₀).z) * deriv (fun r ↦ (γ r).x) s₀ ^ 2 +
        exp (-2 * (γ s₀).z) * deriv (fun r ↦ (γ r).y) s₀ ^ 2 = α₂ ^ 2 - α₁ ^ 2 := by
      dsimp only [α₁, α₂]
      rw [mul_pow, mul_pow, sq (exp _), sq (exp _), ← exp_add, ← exp_add]
      ring_nf
    rw [hcoeff, hflat]
    simp
  · set a := |α₂ ^ 2 - α₁ ^ 2|
    have ha_pos : 0 < a := abs_pos.2 hflat
    have hκ_eq : ∀ s ∈ U, solGeodesicCurvature γ U s = a := fun s hs ↦ by
      have hsq : solGeodesicCurvature γ U s ^ 2 = a ^ 2 := by
        rw [solGeodesicCurvature_sq_eq_of_isOpen hopen hcd hs, hx''_zero s hs, hy''_zero s hs,
          hz''_zero s hs, hz'_zero s hs, hz_const s hs, hx'_const s hs, hy'_const s hs]
        have hcoeff : 0 - exp (2 * (γ s₀).z) * deriv (fun r ↦ (γ r).x) s₀ ^ 2 +
            exp (-2 * (γ s₀).z) * deriv (fun r ↦ (γ r).y) s₀ ^ 2 = α₂ ^ 2 - α₁ ^ 2 := by
          dsimp only [α₁, α₂]
          rw [mul_pow, mul_pow, sq (exp _), sq (exp _), ← exp_add, ← exp_add]
          ring_nf
        rw [hcoeff, sq_abs]
        ring
      nlinarith [solGeodesicCurvature_nonneg γ U s]
    have hfrenet : IsSolFrenetCurveOn γ U :=
      ⟨hopen, hcd, fun s hs ↦ by rw [← hT_eq s hs]; exact hunit s hs,
        fun s hs ↦ by rw [hκ_eq s hs]; exact ha_pos⟩
    have hN3_nonzero : frameCoord3 (γ s₀) (solPrincipalNormal γ U s₀) ≠ 0 := by
      rw [hfrenet.frameCoord3_solPrincipalNormal_eq hs₀, hκ_eq s₀ hs₀, hz''_zero s₀ hs₀]
      have hcoeff : 0 - exp (2 * (γ s₀).z) * deriv (fun r ↦ (γ r).x) s₀ ^ 2 +
          exp (-2 * (γ s₀).z) * deriv (fun r ↦ (γ r).y) s₀ ^ 2 = α₂ ^ 2 - α₁ ^ 2 := by
        dsimp only [α₁, α₂]
        rw [mul_pow, mul_pow, sq (exp _), sq (exp _), ← exp_add, ← exp_add]
        ring_nf
      rw [hcoeff]
      exact mul_ne_zero (inv_ne_zero ha_pos.ne') hflat
    have hN3_zero : frameCoord3 (γ s₀) (solPrincipalNormal γ U s₀) = 0 := by
      have hhel : IsSolFrenetHelixOn γ U a (solTorsion γ U s₀) :=
        ⟨hfrenet, ha_pos, hκ_eq, fun s hs ↦ by
          rw [hfrenet.solTorsion_eq_div hs, hfrenet.solTorsion_eq_div hs₀,
            solTorsionNum_def, solTorsionNum_def, solTorsionDenom_def, solTorsionDenom_def]
          simp only [iteratedDeriv_succ, iteratedDeriv_zero,
            hx'_const s hs, hy'_const s hs, hz'_zero s hs, hz'_zero s₀ hs₀,
            hx''_zero s hs, hy''_zero s hs, hz''_zero s hs,
            hx''_zero s₀ hs₀, hy''_zero s₀ hs₀, hz''_zero s₀ hs₀,
            deriv_eq_zero_of_const_on_open hopen hx''_zero hs,
            deriv_eq_zero_of_const_on_open hopen hy''_zero hs,
            deriv_eq_zero_of_const_on_open hopen hz''_zero hs,
            deriv_eq_zero_of_const_on_open hopen hx''_zero hs₀,
            deriv_eq_zero_of_const_on_open hopen hy''_zero hs₀,
            deriv_eq_zero_of_const_on_open hopen hz''_zero hs₀,
            hz_const s hs]⟩
      exact hhel.frameCoord3_solPrincipalNormal_eq_zero htri hs₀
    exact hN3_nonzero hN3_zero

/-! ### 4. Proposition `\ref{Prop-general-helices}` (ii):
integral curves of $\mathcal{V}_3/\sqrt{2}$ -/

private lemma killingV3_canonicalHelixPlus (s : ℝ) :
    killingV3 (canonicalHelixPlus s) =
      (1 / √2 : ℝ) • e1 (canonicalHelixPlus s) +
        (1 / √2 : ℝ) • e2 (canonicalHelixPlus s) +
        e3 (canonicalHelixPlus s) := by
  have he1 : exp (-s / √2) * exp (s / √2) = 1 := by
    rw [← exp_add]; ring_nf; exact exp_zero
  have he2 : exp (s / √2) * exp (-(s / √2)) = 1 := by
    rw [← exp_add]; ring_nf; exact exp_zero
  simp only [killingV3, x_canonicalHelixPlus, y_canonicalHelixPlus, z_canonicalHelixPlus]
  congr 1
  · congr 1
    · congr 1
      calc -(-1 / √2 * exp (-s / √2)) * exp (s / √2)
          = 1 / √2 * (exp (-s / √2) * exp (s / √2)) := by ring
        _ = 1 / √2 := by rw [he1, mul_one]
    · congr 1
      calc 1 / √2 * exp (s / √2) * exp (-(s / √2))
          = 1 / √2 * (exp (s / √2) * exp (-(s / √2))) := by ring
        _ = 1 / √2 := by rw [he2, mul_one]

private lemma killingV3_canonicalHelixMinus (s : ℝ) :
    killingV3 (canonicalHelixMinus s) =
      (-(1 / √2 : ℝ)) • e1 (canonicalHelixMinus s) +
        (1 / √2 : ℝ) • e2 (canonicalHelixMinus s) +
        e3 (canonicalHelixMinus s) := by
  have he1 : exp (-s / √2) * exp (s / √2) = 1 := by
    rw [← exp_add]; ring_nf; exact exp_zero
  have he2 : exp (s / √2) * exp (-(s / √2)) = 1 := by
    rw [← exp_add]; ring_nf; exact exp_zero
  simp only [killingV3, x_canonicalHelixMinus, y_canonicalHelixMinus, z_canonicalHelixMinus]
  congr 1
  · congr 1
    · congr 1
      calc -(1 / √2 * exp (-s / √2)) * exp (s / √2)
          = -(1 / √2) * (exp (-s / √2) * exp (s / √2)) := by ring
        _ = -(1 / √2) := by rw [he1, mul_one]
    · congr 1
      calc 1 / √2 * exp (s / √2) * exp (-(s / √2))
          = 1 / √2 * (exp (s / √2) * exp (-(s / √2))) := by ring
        _ = 1 / √2 := by rw [he2, mul_one]

/-- **Proposition `\ref{Prop-general-helices}` (ii), norm of $\mathcal{V}_3$**: Along
`canonicalHelixPlus`, $\|\mathcal{V}_3(\gamma_+(s))\| = \sqrt{2}$ identically. -/
theorem norm_killingV3_canonicalHelixPlus (s : ℝ) :
    ‖killingV3 (canonicalHelixPlus s)‖ = √2 := by
  have hsq : ‖killingV3 (canonicalHelixPlus s)‖ ^ 2 = √2 ^ 2 := by
    rw [killingV3_canonicalHelixPlus, norm_sq_eq_frameCoord_sq]
    obtain ⟨h1, h2, h3⟩ := frameCoord_linComb' (canonicalHelixPlus s) (1 / √2) (1 / √2)
    rw [h1, h2, h3, div_pow, one_pow, sq_sqrt (by norm_num)]
    ring
  nlinarith [norm_nonneg (killingV3 (canonicalHelixPlus s)), sqrt_nonneg 2]

private lemma deriv_coords_canonicalHelixPlus (s : ℝ) :
    deriv (fun r ↦ (canonicalHelixPlus r).x) s = 1 / 2 * exp (-s / √2) ∧
      deriv (fun r ↦ (canonicalHelixPlus r).y) s = 1 / 2 * exp (s / √2) ∧
      deriv (fun r ↦ (canonicalHelixPlus r).z) s = 1 / √2 := by
  have hsq : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have hd : HasDerivAt (fun r ↦ -1 / √2 * exp (-r / √2))
        (-1 / √2 * (exp (-s / √2) * (-(1 / √2)))) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ -r / √2) (-(1 / √2)) s := by
        convert ((hasDerivAt_id s).div_const √2).neg using 1
        ext r; simp; ring
      simpa only [mul_assoc] using hlin.exp.const_mul (-1 / √2)
    have hcalc : -1 / √2 * (exp (-s / √2) * (-(1 / √2))) = 1 / 2 * exp (-s / √2) := by
      calc -1 / √2 * (exp (-s / √2) * (-(1 / √2)))
          = 1 / (√2 ^ 2) * exp (-s / √2) := by ring
        _ = 1 / 2 * exp (-s / √2) := by rw [hsq]
    simpa only [x_canonicalHelixPlus, hcalc] using hd.deriv
  · have hd : HasDerivAt (fun r ↦ 1 / √2 * exp (r / √2))
        (1 / √2 * (exp (s / √2) * (1 / √2))) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ r / √2) (1 / √2) s := by
        convert (hasDerivAt_id s).div_const √2 using 1
        ext r; simp
      simpa only [mul_assoc] using hlin.exp.const_mul (1 / √2)
    have hcalc : 1 / √2 * (exp (s / √2) * (1 / √2)) = 1 / 2 * exp (s / √2) := by
      calc 1 / √2 * (exp (s / √2) * (1 / √2))
          = 1 / (√2 ^ 2) * exp (s / √2) := by ring
        _ = 1 / 2 * exp (s / √2) := by rw [hsq]
    simpa only [y_canonicalHelixPlus, hcalc] using hd.deriv
  · have hd : HasDerivAt (fun r ↦ r / √2) (1 / √2) s := by
      convert (hasDerivAt_id s).div_const √2 using 1
      ext r; simp
    simpa only [z_canonicalHelixPlus] using hd.deriv

private lemma deriv_coords_canonicalHelixMinus (s : ℝ) :
    deriv (fun r ↦ (canonicalHelixMinus r).x) s = -(1 / 2 * exp (-s / √2)) ∧
      deriv (fun r ↦ (canonicalHelixMinus r).y) s = 1 / 2 * exp (s / √2) ∧
      deriv (fun r ↦ (canonicalHelixMinus r).z) s = 1 / √2 := by
  have hsq : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  obtain ⟨_, hdy, hdz⟩ := deriv_coords_canonicalHelixPlus s
  refine ⟨?_, ?_, ?_⟩
  · have hd : HasDerivAt (fun r ↦ 1 / √2 * exp (-r / √2))
        (1 / √2 * (exp (-s / √2) * (-(1 / √2)))) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ -r / √2) (-(1 / √2)) s := by
        convert ((hasDerivAt_id s).div_const √2).neg using 1
        ext r; simp; ring
      simpa only [mul_assoc] using hlin.exp.const_mul (1 / √2)
    have hcalc : 1 / √2 * (exp (-s / √2) * (-(1 / √2))) = -(1 / 2 * exp (-s / √2)) := by
      calc 1 / √2 * (exp (-s / √2) * (-(1 / √2)))
          = -(1 / (√2 ^ 2) * exp (-s / √2)) := by ring
        _ = -(1 / 2 * exp (-s / √2)) := by rw [hsq]
    simpa only [x_canonicalHelixMinus, hcalc] using hd.deriv
  · simpa only [y_canonicalHelixMinus, y_canonicalHelixPlus] using hdy
  · simpa only [z_canonicalHelixMinus, z_canonicalHelixPlus] using hdz

private lemma isMIntegralCurve_of_curveVelocity_eq {γ : ℝ → Sol}
    (hcd : ContMDiffOn 𝓘(ℝ, ℝ) solModelWithCorners ∞ γ Set.univ)
    {V : ∀ p : Sol, TangentSpace solModelWithCorners p}
    (hvel : ∀ s : ℝ, curveVelocity solModelWithCorners γ s = V (γ s)) :
    IsMIntegralCurve γ V := by
  intro s
  have hmds : MDifferentiableAt 𝓘(ℝ, ℝ) solModelWithCorners γ s :=
    mdifferentiableAt_of_contMDiffOn_open isOpen_univ hcd (mem_univ s)
  have hclm : mfderiv 𝓘(ℝ, ℝ) solModelWithCorners γ s =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (curveVelocity solModelWithCorners γ s) := by
    rw [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton]
    refine ContinuousLinearMap.ext_ring ?_
    rw [← TauCeti.Manifold.curveVelocityWithin_univ, TauCeti.Manifold.curveVelocityWithin_apply,
      mfderivWithin_univ]
    exact (one_smul ℝ ((mfderiv 𝓘(ℝ, ℝ) solModelWithCorners γ s) 1)).symm
  rw [← hvel s, ← hclm]
  exact hmds.hasMFDerivAt

/-- **Proposition `\ref{Prop-general-helices}` (ii), inner product with $T$**: Along
`canonicalHelixPlus`, $\langle \mathcal{V}_3(\gamma_+(s)), T(s) \rangle = \sqrt{2}$ (hence
the angle $\beta$ between $\mathcal{V}_3$ and $T$ vanishes identically). -/
theorem inner_killingV3_canonicalHelixPlus (s : ℝ) :
    ⟪killingV3 (canonicalHelixPlus s),
      curveVelocity solModelWithCorners canonicalHelixPlus s⟫ = √2 := by
  have hne : √2 ≠ 0 := sqrt_ne_zero'.2 (by norm_num)
  have hsq : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) solModelWithCorners canonicalHelixPlus s :=
    mdifferentiableAt_of_contMDiffOn_open isOpen_univ
      isSolFrenetHelix_canonicalHelixPlus.frenet.contMDiffOn (mem_univ s)
  obtain ⟨hdx, hdy, hdz⟩ := deriv_coords_canonicalHelixPlus s
  have he1 : exp (-s / √2) * exp (s / √2) = 1 := by
    rw [← exp_add]; ring_nf; exact exp_zero
  have he2 : exp (s / √2) * exp (-(s / √2)) = 1 := by
    rw [← exp_add]; ring_nf; exact exp_zero
  rw [killingV3_canonicalHelixPlus, curveVelocity_sol_eq hcd, inner_eq_frameCoord, hdz]
  obtain ⟨hv1, hv2, hv3⟩ := frameCoord_linComb' (canonicalHelixPlus s) (1 / √2) (1 / √2)
  obtain ⟨ht1, ht2, ht3⟩ := frameCoord_linComb (canonicalHelixPlus s) _ _ _
  rw [hv1, hv2, hv3, ht1, ht2, ht3, hdx, hdy, z_canonicalHelixPlus]
  calc 1 / √2 * (1 / 2 * exp (-s / √2) * exp (s / √2)) +
        1 / √2 * (1 / 2 * exp (s / √2) * exp (-(s / √2))) +
        1 * (1 / √2)
      = 1 / √2 * (1 / 2 * (exp (-s / √2) * exp (s / √2))) +
          1 / √2 * (1 / 2 * (exp (s / √2) * exp (-(s / √2)))) + 1 / √2 := by ring
    _ = 2 / √2 := by rw [he1, he2]; ring
    _ = √2 := by field_simp [hne]; exact hsq.symm

/-- **Proposition `\ref{Prop-general-helices}` (ii), integral curve property**:
`canonicalHelixPlus` is a global integral curve of $\mathcal{V}_3 / \sqrt{2}$. -/
theorem isMIntegralCurve_canonicalHelixPlus :
    IsMIntegralCurve canonicalHelixPlus ((1 / √2 : ℝ) • killingV3) :=
  isMIntegralCurve_of_curveVelocity_eq
    isSolFrenetHelix_canonicalHelixPlus.frenet.contMDiffOn fun s ↦ by
      have hsq : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
      have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) solModelWithCorners canonicalHelixPlus s :=
        mdifferentiableAt_of_contMDiffOn_open isOpen_univ
          isSolFrenetHelix_canonicalHelixPlus.frenet.contMDiffOn (mem_univ s)
      obtain ⟨hdx, hdy, hdz⟩ := deriv_coords_canonicalHelixPlus s
      have he1 : exp (-s / √2) * exp (s / √2) = 1 := by
        rw [← exp_add]; ring_nf; exact exp_zero
      have he2 : exp (s / √2) * exp (-(s / √2)) = 1 := by
        rw [← exp_add]; ring_nf; exact exp_zero
      rw [curveVelocity_sol_eq hcd, Pi.smul_apply, killingV3_canonicalHelixPlus]
      apply ext_frameCoord
      · simp only [frameCoord1_add, frameCoord1_smul, frameCoord1_e1, frameCoord1_e2,
          frameCoord1_e3, hdx, z_canonicalHelixPlus, mul_one, mul_zero, add_zero]
        calc 1 / 2 * exp (-s / √2) * exp (s / √2)
            = 1 / 2 * (exp (-s / √2) * exp (s / √2)) := by ring
          _ = 1 / (√2 ^ 2) := by rw [he1, mul_one, hsq]
          _ = 1 / √2 * (1 / √2) := by ring
      · simp only [frameCoord2_add, frameCoord2_smul, frameCoord2_e1, frameCoord2_e2,
          frameCoord2_e3, hdy, z_canonicalHelixPlus, mul_one, mul_zero, add_zero, zero_add]
        calc 1 / 2 * exp (s / √2) * exp (-(s / √2))
            = 1 / 2 * (exp (s / √2) * exp (-(s / √2))) := by ring
          _ = 1 / (√2 ^ 2) := by rw [he2, mul_one, hsq]
          _ = 1 / √2 * (1 / √2) := by ring
      · simp only [frameCoord3_add, frameCoord3_smul, frameCoord3_e1, frameCoord3_e2,
          frameCoord3_e3, hdz, mul_one, mul_zero, add_zero, zero_add]

/-- **Proposition `\ref{Prop-general-helices}` (ii)** for `canonicalHelixMinus`:
$\|\mathcal{V}_3(\gamma_-(s))\| = \sqrt{2}$ identically. -/
theorem norm_killingV3_canonicalHelixMinus (s : ℝ) :
    ‖killingV3 (canonicalHelixMinus s)‖ = √2 := by
  have hsq : ‖killingV3 (canonicalHelixMinus s)‖ ^ 2 = √2 ^ 2 := by
    rw [killingV3_canonicalHelixMinus, norm_sq_eq_frameCoord_sq]
    obtain ⟨h1, h2, h3⟩ := frameCoord_linComb' (canonicalHelixMinus s) (-(1 / √2)) (1 / √2)
    rw [h1, h2, h3, neg_sq, div_pow, one_pow, sq_sqrt (by norm_num)]
    ring
  nlinarith [norm_nonneg (killingV3 (canonicalHelixMinus s)), sqrt_nonneg 2]

/-- **Proposition `\ref{Prop-general-helices}` (ii)** for `canonicalHelixMinus`:
$\langle \mathcal{V}_3(\gamma_-(s)), T(s) \rangle = \sqrt{2}$ identically. -/
theorem inner_killingV3_canonicalHelixMinus (s : ℝ) :
    ⟪killingV3 (canonicalHelixMinus s),
      curveVelocity solModelWithCorners canonicalHelixMinus s⟫ = √2 := by
  have hne : √2 ≠ 0 := sqrt_ne_zero'.2 (by norm_num)
  have hsq : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) solModelWithCorners canonicalHelixMinus s :=
    mdifferentiableAt_of_contMDiffOn_open isOpen_univ
      isSolFrenetHelix_canonicalHelixMinus.frenet.contMDiffOn (mem_univ s)
  obtain ⟨hdx, hdy, hdz⟩ := deriv_coords_canonicalHelixMinus s
  have he1 : exp (-s / √2) * exp (s / √2) = 1 := by
    rw [← exp_add]; ring_nf; exact exp_zero
  have he2 : exp (s / √2) * exp (-(s / √2)) = 1 := by
    rw [← exp_add]; ring_nf; exact exp_zero
  rw [killingV3_canonicalHelixMinus, curveVelocity_sol_eq hcd, inner_eq_frameCoord, hdz]
  obtain ⟨hv1, hv2, hv3⟩ := frameCoord_linComb' (canonicalHelixMinus s) (-(1 / √2)) (1 / √2)
  obtain ⟨ht1, ht2, ht3⟩ := frameCoord_linComb (canonicalHelixMinus s) _ _ _
  rw [hv1, hv2, hv3, ht1, ht2, ht3, hdx, hdy, z_canonicalHelixMinus]
  calc -(1 / √2) * (-(1 / 2 * exp (-s / √2)) * exp (s / √2)) +
        1 / √2 * (1 / 2 * exp (s / √2) * exp (-(s / √2))) +
        1 * (1 / √2)
      = 1 / √2 * (1 / 2 * (exp (-s / √2) * exp (s / √2))) +
          1 / √2 * (1 / 2 * (exp (s / √2) * exp (-(s / √2)))) + 1 / √2 := by ring
    _ = 2 / √2 := by rw [he1, he2]; ring
    _ = √2 := by field_simp [hne]; exact hsq.symm

/-- **Proposition `\ref{Prop-general-helices}` (ii)** for `canonicalHelixMinus`:
`canonicalHelixMinus` is a global integral curve of $\mathcal{V}_3 / \sqrt{2}$. -/
theorem isMIntegralCurve_canonicalHelixMinus :
    IsMIntegralCurve canonicalHelixMinus ((1 / √2 : ℝ) • killingV3) :=
  isMIntegralCurve_of_curveVelocity_eq
    isSolFrenetHelix_canonicalHelixMinus.frenet.contMDiffOn fun s ↦ by
      have hsq : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
      have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) solModelWithCorners canonicalHelixMinus s :=
        mdifferentiableAt_of_contMDiffOn_open isOpen_univ
          isSolFrenetHelix_canonicalHelixMinus.frenet.contMDiffOn (mem_univ s)
      obtain ⟨hdx, hdy, hdz⟩ := deriv_coords_canonicalHelixMinus s
      have he1 : exp (-s / √2) * exp (s / √2) = 1 := by
        rw [← exp_add]; ring_nf; exact exp_zero
      have he2 : exp (s / √2) * exp (-(s / √2)) = 1 := by
        rw [← exp_add]; ring_nf; exact exp_zero
      rw [curveVelocity_sol_eq hcd, Pi.smul_apply, killingV3_canonicalHelixMinus]
      apply ext_frameCoord
      · simp only [frameCoord1_add, frameCoord1_smul, frameCoord1_e1, frameCoord1_e2,
          frameCoord1_e3, hdx, z_canonicalHelixMinus, mul_one, mul_zero, add_zero]
        calc -(1 / 2 * exp (-s / √2)) * exp (s / √2)
            = -(1 / 2 * (exp (-s / √2) * exp (s / √2))) := by ring
          _ = -(1 / (√2 ^ 2)) := by rw [he1, mul_one, hsq]
          _ = 1 / √2 * (-(1 / √2)) := by ring
      · simp only [frameCoord2_add, frameCoord2_smul, frameCoord2_e1, frameCoord2_e2,
          frameCoord2_e3, hdy, z_canonicalHelixMinus, mul_one, mul_zero, add_zero, zero_add]
        calc 1 / 2 * exp (s / √2) * exp (-(s / √2))
            = 1 / 2 * (exp (s / √2) * exp (-(s / √2))) := by ring
          _ = 1 / (√2 ^ 2) := by rw [he2, mul_one, hsq]
          _ = 1 / √2 * (1 / √2) := by ring
      · simp only [frameCoord3_add, frameCoord3_smul, frameCoord3_e1, frameCoord3_e2,
          frameCoord3_e3, hdz, mul_one, mul_zero, add_zero, zero_add]

end Papers.arxiv_2404_01963
