module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Bahuaud, Sharmila Gunasekaran, Hari K
   Kunduri, Eric Woolgar, "Extreme 5-dimensional black holes with SU(2)-symmetric horizons",
   arXiv:2409.00910 (v1), https://arxiv.org/abs/2409.00910. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00910.CompactLeftInvariant
public import Papers.arxiv_2409_00910.SU2NormalForm

import Papers.arxiv_2409_00910.HomothetyTransfer

/-!
# Ricci Eigenvalues, Berger Spheres, and Section 2.1 Lemmas on $\mathrm{SU}(2)$

This module formalizes the Ricci eigenvalues `\label{eq2.2}`, Berger sphere metrics, the explicit
$\mathrm{SU}(2) \times \mathrm{U}(1)$ isometry group on axisymmetric Berger spheres, Lemma 2.2,
Lemma 2.3, and the non-Berger criterion for metrics with pairwise distinct Ricci eigenvalues.

## Main declarations

* `Papers.arxiv_2409_00910.ricciEigenvalue₁`, `ricciEigenvalue₂`, `ricciEigenvalue₃` (with
  `ricciEigenvalue₁_def`, `ricciEigenvalue₂_def`, `ricciEigenvalue₃_def`): Ricci eigenvalues
  `\label{eq2.2}` and dominance $\rho_3 \ge \max\{\rho_1, \rho_2\}$.
* `Papers.arxiv_2409_00910.su2ParamMilnorBasis`,
  `Papers.arxiv_2409_00910.su2ParamMilnorBasis_isMilnor`,
  `Papers.arxiv_2409_00910.su2ParamMilnorBasis_metricRicci`: orthonormal Milnor frame
  $\{E_1, E_2, E_3\}$ and Ricci curvatures for `su2ParamMetric`.
* `Papers.arxiv_2409_00910.su2ParamMetric_one_one_ricci`,
  `Papers.arxiv_2409_00910.su2ParamMetric_one_one_rightInvariant`: unit round 3-sphere
  properties ($\mathrm{Ric} = 2\gamma$ and bi-invariance).
* `Papers.arxiv_2409_00910.IsBergerSphereParams`,
  `Papers.arxiv_2409_00910.IsBergerSphereMetric`: Berger sphere predicates.
* `Papers.arxiv_2409_00910.bergerSU2U1Isom`,
  `Papers.arxiv_2409_00910.bergerSU2U1Isom_faithful_factors`: $\mathrm{SU}(2) \times
  \mathrm{U}(1)$ isometry action on axisymmetric Berger spheres.
* `Papers.arxiv_2409_00910.lemma2_2`, `Papers.arxiv_2409_00910.lemma2_3`,
  `Papers.arxiv_2409_00910.not_isBergerSphereMetric_of_pairwise_distinct_ricci`: repeated-Ricci
  classification, Killing rigidity of $E_3$, and non-Berger obstruction.

## Source correspondence

In `main.tex` (`arXiv:2409.00910v1`):
* `\label{eq2.2}`: `ricciEigenvalue₁`, `ricciEigenvalue₂`, `ricciEigenvalue₃`,
  `ricciEigenvalue₁_def`, `ricciEigenvalue₂_def`, `ricciEigenvalue₃_def`,
  `ricciEigenvalue₃_ge_max`, `su2ParamMilnorBasis_metricRicci`, `su2ParamMetric_one_one_ricci`.
* `\label{definition2.1}`: `IsBergerSphereParams`, `IsBergerSphereMetric`, `bergerSU2U1Isom`,
  `su2ParamMetric_one_one_rightInvariant`.
* `\label{lemma2.2}` (`\label{eq2.3}`–`\label{eq2.5}`): `lemma2_2`.
* `\label{lemma2.3}`: `lemma2_3`.

## Formalization Notes

None.
-/

public section

open Bundle CovariantDerivative Manifold Matrix VectorField
open scoped ContDiff InnerProductSpace Manifold Matrix.Norms.Operator RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2409_00910

section RicciEigenvaluesAndMilnor

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
  ContMDiffMul.boundarylessManifold LieGroup.minSmoothness_of_isRCLikeNormedField
  su2ChartedSpace su2LieGroup

/-- First Ricci eigenvalue $\rho_1 = \frac{2(\varepsilon^4 - (1 - \beta^2)^2)}{\varepsilon^2
\beta^2}$ in `\label{eq2.2}`. -/
@[expose]
def ricciEigenvalue₁ (ε β : ℝ) : ℝ :=
  2 * (ε ^ 4 - (1 - β ^ 2) ^ 2) / (ε ^ 2 * β ^ 2)

theorem ricciEigenvalue₁_def (ε β : ℝ) :
    ricciEigenvalue₁ ε β = 2 * (ε ^ 4 - (1 - β ^ 2) ^ 2) / (ε ^ 2 * β ^ 2) :=
  rfl

/-- Second Ricci eigenvalue $\rho_2 = \frac{2(\beta^4 - (1 - \varepsilon^2)^2)}{\varepsilon^2
\beta^2}$ in `\label{eq2.2}`. -/
@[expose]
def ricciEigenvalue₂ (ε β : ℝ) : ℝ :=
  2 * (β ^ 4 - (1 - ε ^ 2) ^ 2) / (ε ^ 2 * β ^ 2)

theorem ricciEigenvalue₂_def (ε β : ℝ) :
    ricciEigenvalue₂ ε β = 2 * (β ^ 4 - (1 - ε ^ 2) ^ 2) / (ε ^ 2 * β ^ 2) :=
  rfl

/-- Third Ricci eigenvalue $\rho_3 = \frac{2(1 - (\varepsilon^2 - \beta^2)^2)}{\varepsilon^2
\beta^2}$ in `\label{eq2.2}`. -/
@[expose]
def ricciEigenvalue₃ (ε β : ℝ) : ℝ :=
  2 * (1 - (ε ^ 2 - β ^ 2) ^ 2) / (ε ^ 2 * β ^ 2)

theorem ricciEigenvalue₃_def (ε β : ℝ) :
    ricciEigenvalue₃ ε β = 2 * (1 - (ε ^ 2 - β ^ 2) ^ 2) / (ε ^ 2 * β ^ 2) :=
  rfl

/-- Largest Ricci eigenvalue dominance (`\label{eq2.2}`, line 162): for
$\varepsilon, \beta \in (0, 1]$, $\rho_3 \ge \max\{\rho_1, \rho_2\}$. -/
theorem ricciEigenvalue₃_ge_max {ε β : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    max (ricciEigenvalue₁ ε β) (ricciEigenvalue₂ ε β) ≤ ricciEigenvalue₃ ε β := by
  have hden : 0 < ε ^ 2 * β ^ 2 := mul_pos (sq_pos_of_pos hε0) (sq_pos_of_pos hβ0)
  have hεsq1 : ε ^ 2 ≤ 1 := by nlinarith
  have hβsq1 : β ^ 2 ≤ 1 := by nlinarith
  refine max_le ?_ ?_
  · rw [ricciEigenvalue₁, ricciEigenvalue₃, div_le_div_iff₀ hden hden]
    have hdiff :
        2 * (1 - (ε ^ 2 - β ^ 2) ^ 2) - 2 * (ε ^ 4 - (1 - β ^ 2) ^ 2) =
          4 * (1 - ε ^ 2) * (1 + ε ^ 2 - β ^ 2) := by ring
    have hnonneg : 0 ≤ 4 * (1 - ε ^ 2) * (1 + ε ^ 2 - β ^ 2) := by
      have ha : 0 ≤ 1 - ε ^ 2 := sub_nonneg.mpr hεsq1
      have hb : 0 ≤ 1 + ε ^ 2 - β ^ 2 := by linarith [sq_nonneg ε]
      positivity
    nlinarith
  · rw [ricciEigenvalue₂, ricciEigenvalue₃, div_le_div_iff₀ hden hden]
    have hdiff :
        2 * (1 - (ε ^ 2 - β ^ 2) ^ 2) - 2 * (β ^ 4 - (1 - ε ^ 2) ^ 2) =
          4 * (1 - β ^ 2) * (1 + β ^ 2 - ε ^ 2) := by ring
    have hnonneg : 0 ≤ 4 * (1 - β ^ 2) * (1 + β ^ 2 - ε ^ 2) := by
      have ha : 0 ≤ 1 - β ^ 2 := sub_nonneg.mpr hβsq1
      have hb : 0 ≤ 1 + β ^ 2 - ε ^ 2 := by linarith [sq_nonneg β]
      positivity
    nlinarith

private noncomputable def su2ParamRawBasis {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β) :
    Module.Basis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) :=
  su2PauliBasis.unitsSMul
    ![Units.mk0 (1 / ε) (one_div_ne_zero hε.ne'),
      Units.mk0 (1 / β) (one_div_ne_zero hβ.ne'),
      (1 : ℝˣ)]

private theorem su2ParamRawBasis_orthonormal {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β) :
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric hε.ne' hβ.ne').toRiemannianMetric⟩
    Orthonormal ℝ (su2ParamRawBasis hε hβ) := by
  let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
    ⟨(su2ParamMetric hε.ne' hβ.ne').toRiemannianMetric⟩
  rw [orthonormal_iff_ite]
  intro i j
  have hinner (u v : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) :
      ⟪u, v⟫ = su2ParamBilin ε β u v :=
    (DFunLike.congr_fun (DFunLike.congr_fun (su2ParamMetric_inner_one hε.ne' hβ.ne') u) v).symm ▸
      Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle (su2ParamMetric hε.ne' hβ.ne') 1 u v
  rw [hinner]
  fin_cases i <;> fin_cases j <;>
    simp [su2ParamRawBasis, Module.Basis.unitsSMul_apply] <;>
    field_simp [hε.ne', hβ.ne']

/-- Orthonormal Milnor frame $\{E_1, E_2, E_3\} = \{\varepsilon^{-1}\sigma_1, \beta^{-1}\sigma_2,
\sigma_3\}$ for `su2ParamMetric ε β`. -/
noncomputable def su2ParamMilnorBasis {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β) :
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric hε.ne' hβ.ne').toRiemannianMetric⟩
    OrthonormalBasis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) :=
  let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
    ⟨(su2ParamMetric hε.ne' hβ.ne').toRiemannianMetric⟩
  (su2ParamRawBasis hε hβ).toOrthonormalBasis (su2ParamRawBasis_orthonormal hε hβ)

theorem su2ParamMilnorBasis_apply {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β) :
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric hε.ne' hβ.ne').toRiemannianMetric⟩
    su2ParamMilnorBasis hε hβ 0 = (1 / ε) • su2PauliBasis 0 ∧
      su2ParamMilnorBasis hε hβ 1 = (1 / β) • su2PauliBasis 1 ∧
      su2ParamMilnorBasis hε hβ 2 = su2PauliBasis 2 := by
  let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
    ⟨(su2ParamMetric hε.ne' hβ.ne').toRiemannianMetric⟩
  have hcoe : (su2ParamMilnorBasis hε hβ : Fin 3 → _) = su2ParamRawBasis hε hβ :=
    Module.Basis.coe_toOrthonormalBasis (su2ParamRawBasis hε hβ)
      (su2ParamRawBasis_orthonormal hε hβ)
  refine ⟨?_, ?_, ?_⟩
  · exact (congrFun hcoe 0).trans (by simp [su2ParamRawBasis, Module.Basis.unitsSMul_apply,
      Units.smul_def])
  · exact (congrFun hcoe 1).trans (by simp [su2ParamRawBasis, Module.Basis.unitsSMul_apply,
      Units.smul_def])
  · exact (congrFun hcoe 2).trans (by simp [su2ParamRawBasis, Module.Basis.unitsSMul_apply])

theorem su2ParamMilnorBasis_isMilnor {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β) :
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric hε.ne' hβ.ne').toRiemannianMetric⟩
    let _ := LieAlgebra.normedLieRingTangentSpaceOne
      (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
    let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne
      (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
    ⁅su2ParamMilnorBasis hε hβ 1, su2ParamMilnorBasis hε hβ 2⁆ =
        (2 * ε / β) • su2ParamMilnorBasis hε hβ 0 ∧
      ⁅su2ParamMilnorBasis hε hβ 2, su2ParamMilnorBasis hε hβ 0⁆ =
        (2 * β / ε) • su2ParamMilnorBasis hε hβ 1 ∧
      ⁅su2ParamMilnorBasis hε hβ 0, su2ParamMilnorBasis hε hβ 1⁆ =
        (2 / (ε * β)) • su2ParamMilnorBasis hε hβ 2 := by
  let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
    ⟨(su2ParamMetric hε.ne' hβ.ne').toRiemannianMetric⟩
  let _ := LieAlgebra.normedLieRingTangentSpaceOne
    (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
  let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne
    (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
  have hm_apply := su2ParamMilnorBasis_apply hε hβ
  have he0 := hm_apply.1
  have he1 := hm_apply.2.1
  have he2 := hm_apply.2.2
  refine ⟨?_, ?_, ?_⟩
  · calc
      ⁅su2ParamMilnorBasis hε hβ 1, su2ParamMilnorBasis hε hβ 2⁆
        = ⁅(1 / β) • su2PauliBasis 1, su2PauliBasis 2⁆ := congrArg₂ (⁅·, ·⁆) he1 he2
      _ = (1 / β) • ⁅su2PauliBasis 1, su2PauliBasis 2⁆ := smul_lie _ _ _
      _ = (1 / β) • ((2 : ℝ) • su2PauliBasis 0) := congrArg _ su2PauliBasis_lie_one_two
      _ = (2 * ε / β) • ((1 / ε) • su2PauliBasis 0) := by
            rw [smul_smul, smul_smul]; congr 1; field_simp [hε.ne', hβ.ne']
      _ = (2 * ε / β) • su2ParamMilnorBasis hε hβ 0 := congrArg _ he0.symm
  · calc
      ⁅su2ParamMilnorBasis hε hβ 2, su2ParamMilnorBasis hε hβ 0⁆
        = ⁅su2PauliBasis 2, (1 / ε) • su2PauliBasis 0⁆ := congrArg₂ (⁅·, ·⁆) he2 he0
      _ = (1 / ε) • ⁅su2PauliBasis 2, su2PauliBasis 0⁆ := lie_smul _ _ _
      _ = (1 / ε) • ((2 : ℝ) • su2PauliBasis 1) := congrArg _ su2PauliBasis_lie_two_zero
      _ = (2 * β / ε) • ((1 / β) • su2PauliBasis 1) := by
            rw [smul_smul, smul_smul]; congr 1; field_simp [hε.ne', hβ.ne']
      _ = (2 * β / ε) • su2ParamMilnorBasis hε hβ 1 := congrArg _ he1.symm
  · calc
      ⁅su2ParamMilnorBasis hε hβ 0, su2ParamMilnorBasis hε hβ 1⁆
        = ⁅(1 / ε) • su2PauliBasis 0, (1 / β) • su2PauliBasis 1⁆ :=
            congrArg₂ (⁅·, ·⁆) he0 he1
      _ = (1 / ε) • ((1 / β) • ⁅su2PauliBasis 0, su2PauliBasis 1⁆) := by
            rw [smul_lie, lie_smul]
      _ = (1 / ε) • ((1 / β) • ((2 : ℝ) • su2PauliBasis 2)) :=
            congrArg (fun z ↦ (1 / ε) • ((1 / β) • z)) su2PauliBasis_lie_zero_one
      _ = (2 / (ε * β)) • su2PauliBasis 2 := by
            rw [smul_smul, smul_smul]; congr 1; field_simp [hε.ne', hβ.ne']
      _ = (2 / (ε * β)) • su2ParamMilnorBasis hε hβ 2 := congrArg _ he2.symm

private theorem metricRicci_milnor_su2_formulas
    {L : Type*} [PaperLib.NormedLieRing L] [LieAlgebra.InnerProductLieAlgebra ℝ L]
    [FiniteDimensional ℝ L] (E : OrthonormalBasis (Fin 3) ℝ L)
    {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β)
    (hm : LieAlgebra.IsMilnorBasis E (2 * ε / β) (2 * β / ε) (2 / (ε * β))) :
    LieAlgebra.metricRicci (E 0) (E 0) = ricciEigenvalue₁ ε β ∧
      LieAlgebra.metricRicci (E 1) (E 1) = ricciEigenvalue₂ ε β ∧
      LieAlgebra.metricRicci (E 2) (E 2) = ricciEigenvalue₃ ε β := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hm.metricRicci_zero_zero, LieAlgebra.milnorMu_one, LieAlgebra.milnorMu_two,
      ricciEigenvalue₁]
    field_simp [hε.ne', hβ.ne']; ring
  · rw [hm.metricRicci_one_one, LieAlgebra.milnorMu_two, LieAlgebra.milnorMu_zero,
      ricciEigenvalue₂]
    field_simp [hε.ne', hβ.ne']; ring
  · rw [hm.metricRicci_two_two, LieAlgebra.milnorMu_zero, LieAlgebra.milnorMu_one,
      ricciEigenvalue₃]
    field_simp [hε.ne', hβ.ne']; ring

/-- Verification of `\label{eq2.2}`: the diagonal Ricci curvatures of `su2ParamMetric ε β` in the
orthonormal Milnor frame are `ricciEigenvalue₁`, `ricciEigenvalue₂`, and `ricciEigenvalue₃`. -/
theorem su2ParamMilnorBasis_metricRicci {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β) :
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric hε.ne' hβ.ne').toRiemannianMetric⟩
    let _ := LieAlgebra.normedLieRingTangentSpaceOne
      (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
    let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne
      (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
    have := LieAlgebra.finiteDimensionalTangentSpaceOne
      (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
    LieAlgebra.metricRicci (su2ParamMilnorBasis hε hβ 0) (su2ParamMilnorBasis hε hβ 0) =
        ricciEigenvalue₁ ε β ∧
      LieAlgebra.metricRicci (su2ParamMilnorBasis hε hβ 1) (su2ParamMilnorBasis hε hβ 1) =
        ricciEigenvalue₂ ε β ∧
      LieAlgebra.metricRicci (su2ParamMilnorBasis hε hβ 2) (su2ParamMilnorBasis hε hβ 2) =
        ricciEigenvalue₃ ε β := by
  intro _ _ _ _
  exact metricRicci_milnor_su2_formulas (su2ParamMilnorBasis hε hβ) hε hβ
    (su2ParamMilnorBasis_isMilnor hε hβ)

private theorem su2ParamBilin_pauli (ε β : ℝ) (x y : Fin 3 → ℝ) :
    su2ParamBilin ε β (su2PauliTangentEquiv x) (su2PauliTangentEquiv y) =
      ε ^ 2 * (x 0 * y 0) + β ^ 2 * (x 1 * y 1) + x 2 * y 2 := by
  rw [su2ParamBilin_apply, su2PauliTangentEquiv.symm_apply_apply x,
    su2PauliTangentEquiv.symm_apply_apply y]

/-- Round unit 3-sphere bi-invariance: for $\varepsilon = \beta = 1$,
`su2ParamMetric one_ne_zero one_ne_zero` is right-invariant as well as left-invariant. -/
theorem su2ParamMetric_one_one_rightInvariant (g x : TauCeti.SU2)
    (v w : TangentSpace 𝓘(ℝ, su2ModelSpace) x) :
    (su2ParamMetric one_ne_zero one_ne_zero).inner (x * g)
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (· * g) x v)
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (· * g) x w) =
      (su2ParamMetric one_ne_zero one_ne_zero).inner x v w := by
  refine su2ParamMetric_inner_mfderiv_mul_right one_ne_zero one_ne_zero (fun h a c ↦ ?_) g x v w
  let u := su2PauliTangentEquiv.symm a
  let z := su2PauliTangentEquiv.symm c
  have ha_eq : a = su2PauliTangentEquiv u := (su2PauliTangentEquiv.apply_symm_apply a).symm
  have hc_eq : c = su2PauliTangentEquiv z := (su2PauliTangentEquiv.apply_symm_apply c).symm
  have had1 :
      TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace)) h a =
        su2PauliTangentEquiv ((TauCeti.SU2.toSO3 h : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u) :=
    (congrArg _ ha_eq).trans (su2PauliTangentEquiv_adjoint h u)
  have had2 :
      TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace)) h c =
        su2PauliTangentEquiv ((TauCeti.SU2.toSO3 h : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ z) :=
    (congrArg _ hc_eq).trans (su2PauliTangentEquiv_adjoint h z)
  rw [had1, had2, su2ParamBilin_pauli, su2ParamBilin_apply]
  let Q : Matrix (Fin 3) (Fin 3) ℝ := TauCeti.SU2.toSO3 h
  have hQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp (TauCeti.SU2.toSO3 h).2.1
  have hdot : (Q *ᵥ u) ⬝ᵥ (Q *ᵥ z) = u ⬝ᵥ z := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ,
      Matrix.one_mulVec]
  simpa [Q, u, z, dotProduct, Fin.sum_univ_three] using hdot

private theorem metricRicci_eq_two_mul_inner_of_isMilnor
    {L : Type*} [PaperLib.NormedLieRing L] [LieAlgebra.InnerProductLieAlgebra ℝ L]
    [FiniteDimensional ℝ L] (E : OrthonormalBasis (Fin 3) ℝ L)
    {c₁ c₂ c₃ : ℝ} (hm : LieAlgebra.IsMilnorBasis E c₁ c₂ c₃)
    (h0 : LieAlgebra.metricRicci (E 0) (E 0) = 2)
    (h1 : LieAlgebra.metricRicci (E 1) (E 1) = 2)
    (h2 : LieAlgebra.metricRicci (E 2) (E 2) = 2) (a b : L) :
    LieAlgebra.metricRicci a b = 2 * ⟪a, b⟫ := by
  have hij (i j : Fin 3) : LieAlgebra.metricRicci (E i) (E j) = 2 * ⟪E i, E j⟫ := by
    by_cases h : i = j
    · subst h
      rw [E.inner_eq_one, mul_one]
      fin_cases i <;> assumption
    · rw [hm.metricRicci_eq_zero_of_ne h, E.inner_eq_zero h, mul_zero]
  have hrow (a' : L) (j : Fin 3) : LieAlgebra.metricRicci a' (E j) = 2 * ⟪a', E j⟫ := by
    have ha' : a' = ∑ i : Fin 3, ⟪E i, a'⟫ • E i := (E.sum_repr' a').symm
    conv_lhs => rw [ha']
    conv_rhs => rw [ha']
    simp only [Fin.sum_univ_three, LieAlgebra.metricRicci_add_left,
      LieAlgebra.metricRicci_smul_left, inner_add_left, real_inner_smul_left, hij]
    ring
  have hb' : b = ∑ j : Fin 3, ⟪E j, b⟫ • E j := (E.sum_repr' b).symm
  conv_lhs => rw [hb']
  conv_rhs => rw [hb']
  simp only [Fin.sum_univ_three, LieAlgebra.metricRicci_add_right,
    LieAlgebra.metricRicci_smul_right, inner_add_right, real_inner_smul_right, hrow]
  ring

private theorem su2ParamMetric_one_one_ricci_aux (h1 : (0 : ℝ) < 1) (x : TauCeti.SU2)
    (u v : TangentSpace 𝓘(ℝ, su2ModelSpace) x) :
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric h1.ne' h1.ne').toRiemannianMetric⟩
    have _ := Bundle.instIsContMDiffRiemannianBundle (su2ParamMetric h1.ne' h1.ne')
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, su2ModelSpace) TauCeti.SU2).ricciTensor x u v =
      2 * (su2ParamMetric h1.ne' h1.ne').inner x u v := by
  intro _ _
  let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
  let _ :=
    LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
  have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
  have hcov := CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (M := TauCeti.SU2)
    𝓘(ℝ, su2ModelSpace)
  have hL := su2ParamMetric_inner_mulInvariant_bundle h1.ne' h1.ne'
  let a : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) :=
    mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (x⁻¹ * ·) x u
  let b : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) :=
    mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (x⁻¹ * ·) x v
  have ha_eq : mulInvariantVectorField a x = u := TauCeti.mulInvariantVectorField_mfderiv_inv_mul u
  have hb_eq : mulInvariantVectorField b x = v := TauCeti.mulInvariantVectorField_mfderiv_inv_mul v
  have hm := su2ParamMilnorBasis_isMilnor h1 h1
  have hric := su2ParamMilnorBasis_metricRicci h1 h1
  have hr0 : LieAlgebra.metricRicci (su2ParamMilnorBasis h1 h1 0)
      (su2ParamMilnorBasis h1 h1 0) = 2 := by
    rw [hric.1, ricciEigenvalue₁_def]; norm_num
  have hr1 : LieAlgebra.metricRicci (su2ParamMilnorBasis h1 h1 1)
      (su2ParamMilnorBasis h1 h1 1) = 2 := by
    rw [hric.2.1, ricciEigenvalue₂_def]; norm_num
  have hr2 : LieAlgebra.metricRicci (su2ParamMilnorBasis h1 h1 2)
      (su2ParamMilnorBasis h1 h1 2) = 2 := by
    rw [hric.2.2, ricciEigenvalue₃_def]; norm_num
  have hab : LieAlgebra.metricRicci a b = 2 * ⟪a, b⟫ :=
    metricRicci_eq_two_mul_inner_of_isMilnor (su2ParamMilnorBasis h1 h1) hm hr0 hr1 hr2 a b
  have hric_eq := hcov.ricciTensor_mulInvariantVectorField_eq_metricRicci hL a b x
  have hi_ab : ⟪a, b⟫ = su2ParamBilin 1 1 a b :=
    (DFunLike.congr_fun
      (DFunLike.congr_fun (su2ParamMetric_inner_one h1.ne' h1.ne') a) b).symm ▸
      Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle
        (su2ParamMetric h1.ne' h1.ne') 1 a b
  have hin_eq := su2ParamMetric_inner_mulInvariant h1.ne' h1.ne' x a b
  have hmain :
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, su2ModelSpace) TauCeti.SU2).ricciTensor x
          (mulInvariantVectorField a x) (mulInvariantVectorField b x) =
        2 * (su2ParamMetric h1.ne' h1.ne').inner x
          (mulInvariantVectorField a x) (mulInvariantVectorField b x) :=
    hric_eq.trans (hab.trans (congrArg (2 * ·) (hi_ab.trans hin_eq.symm)))
  exact ((congrArg₂
    (fun p q ↦
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, su2ModelSpace) TauCeti.SU2).ricciTensor x
        p q)
    ha_eq hb_eq).symm).trans
    (hmain.trans (congrArg (2 * ·)
      (congrArg₂ (fun p q ↦ (su2ParamMetric h1.ne' h1.ne').inner x p q) ha_eq hb_eq)))

/-- Round unit 3-sphere Einstein property (`\label{eq2.2}`, line 162): when
$\varepsilon = \beta = 1$, $\mathrm{Ric} = 2\gamma$. -/
theorem su2ParamMetric_one_one_ricci (x : TauCeti.SU2)
    (u v : TangentSpace 𝓘(ℝ, su2ModelSpace) x) :
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric one_ne_zero one_ne_zero).toRiemannianMetric⟩
    have _ := Bundle.instIsContMDiffRiemannianBundle (su2ParamMetric one_ne_zero one_ne_zero)
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, su2ModelSpace) TauCeti.SU2).ricciTensor x u v =
      2 * (su2ParamMetric one_ne_zero one_ne_zero).inner x u v :=
  su2ParamMetric_one_one_ricci_aux zero_lt_one x u v

end RicciEigenvaluesAndMilnor

section BergerSpheresAndLemmas

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
  ContMDiffMul.boundarylessManifold LieGroup.minSmoothness_of_isRCLikeNormedField
  su2ChartedSpace su2LieGroup

/-- **Definition 2.1**: parameter condition for a Berger sphere metric on
$\mathrm{SU}(2)$: at least two of the three metric coefficients $\{\varepsilon^2, \beta^2, 1\}$ in
`\label{eq2.1}` are equal ($\beta = 1$, $\varepsilon = 1$, or $\varepsilon = \beta$). -/
def IsBergerSphereParams (ε β : ℝ) : Prop :=
  β = 1 ∨ ε = 1 ∨ ε = β

@[simp]
theorem isBergerSphereParams_iff (ε β : ℝ) :
    IsBergerSphereParams ε β ↔ β = 1 ∨ ε = 1 ∨ ε = β :=
  Iff.rfl

/-- **Definition 2.1, geometric predicate**: a Riemannian metric on
`TauCeti.SU2` is a *Berger sphere metric* if it is homothetically isometric to `su2ParamMetric ε β`
for some $\varepsilon, \beta \in (0, 1]$ satisfying `IsBergerSphereParams ε β`. -/
def IsBergerSphereMetric
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, su2ModelSpace) ∞ su2ModelSpace
      (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x)) : Prop :=
  ∃ (ε β c : ℝ) (hε : 0 < ε) (_ : ε ≤ 1) (hβ : 0 < β) (_ : β ≤ 1),
    0 < c ∧ IsBergerSphereParams ε β ∧
      ∃ Φ : Diffeomorph 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) TauCeti.SU2 TauCeti.SU2 ∞,
        ∀ (x : TauCeti.SU2) (u v : TangentSpace 𝓘(ℝ, su2ModelSpace) x),
          g.inner x u v =
            c * (su2ParamMetric hε.ne' hβ.ne').inner (Φ x)
              (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x u)
              (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x v)

theorem isBergerSphereMetric_def
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, su2ModelSpace) ∞ su2ModelSpace
      (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x)) :
    IsBergerSphereMetric g ↔
      ∃ (ε β c : ℝ) (hε : 0 < ε) (_ : ε ≤ 1) (hβ : 0 < β) (_ : β ≤ 1),
        0 < c ∧ IsBergerSphereParams ε β ∧
          ∃ Φ : Diffeomorph 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) TauCeti.SU2 TauCeti.SU2 ∞,
            ∀ (x : TauCeti.SU2) (u v : TangentSpace 𝓘(ℝ, su2ModelSpace) x),
              g.inner x u v =
                c * (su2ParamMetric hε.ne' hβ.ne').inner (Φ x)
                  (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x u)
                  (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x v) :=
  Iff.rfl

private theorem su2_tangent_bin_eq
    (f : ∀ x : TauCeti.SU2, TangentSpace 𝓘(ℝ, su2ModelSpace) x →
      TangentSpace 𝓘(ℝ, su2ModelSpace) x → ℝ)
    {x₁ x₂ : TauCeti.SU2} (hx : x₁ = x₂)
    {a₁ : TangentSpace 𝓘(ℝ, su2ModelSpace) x₁} {a₂ : TangentSpace 𝓘(ℝ, su2ModelSpace) x₂}
    (ha : HEq a₁ a₂)
    {b₁ : TangentSpace 𝓘(ℝ, su2ModelSpace) x₁} {b₂ : TangentSpace 𝓘(ℝ, su2ModelSpace) x₂}
    (hb : HEq b₁ b₂) :
    f x₁ a₁ b₁ = f x₂ a₂ b₂ := by
  subst hx
  rw [eq_of_heq ha, eq_of_heq hb]

theorem IsBergerSphereMetric.of_params {ε β : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hberger : IsBergerSphereParams ε β) :
    IsBergerSphereMetric (su2ParamMetric hε0.ne' hβ0.ne') :=
  ⟨ε, β, 1, hε0, hε1, hβ0, hβ1, zero_lt_one, hberger,
    Diffeomorph.refl 𝓘(ℝ, su2ModelSpace) TauCeti.SU2 ∞, fun x u v ↦ by
      rw [one_mul]
      have hid : mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace)
          (Diffeomorph.refl 𝓘(ℝ, su2ModelSpace) TauCeti.SU2 ∞) x =
          ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, su2ModelSpace) x) :=
        mfderiv_id
      have hpt : (Diffeomorph.refl 𝓘(ℝ, su2ModelSpace) TauCeti.SU2 ∞) x = x := rfl
      exact su2_tangent_bin_eq (fun z a b ↦ (su2ParamMetric hε0.ne' hβ0.ne').inner z a b)
        hpt.symm (heq_of_eq (DFunLike.congr_fun hid u).symm)
        (heq_of_eq (DFunLike.congr_fun hid v).symm)⟩

theorem IsBergerSphereMetric.of_inner_eq_const_mul_pullback
    {g₀ g₁ : ContMDiffRiemannianMetric 𝓘(ℝ, su2ModelSpace) ∞ su2ModelSpace
      (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x)}
    {c : ℝ} (hc : 0 < c)
    (Φ : Diffeomorph 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) TauCeti.SU2 TauCeti.SU2 ∞)
    (hg : ∀ (x : TauCeti.SU2) (u v : TangentSpace 𝓘(ℝ, su2ModelSpace) x),
      g₁.inner x u v =
        c * g₀.inner (Φ x)
          (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x u)
          (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x v))
    (hg₀ : IsBergerSphereMetric g₀) :
    IsBergerSphereMetric g₁ := by
  refine Exists.elim hg₀ fun ε h1 ↦ Exists.elim h1 fun β h2 ↦
    Exists.elim h2 fun c' h3 ↦ Exists.elim h3 fun hε0 h4 ↦
    Exists.elim h4 fun hε1 h5 ↦ Exists.elim h5 fun hβ0 h6 ↦
    Exists.elim h6 fun hβ1 h7 ↦ ?_
  have hc' : 0 < c' := h7.1
  have hparams : IsBergerSphereParams ε β := h7.2.1
  refine Exists.elim h7.2.2 fun Ψ hΨ ↦
    ⟨ε, β, c * c', hε0, hε1, hβ0, hβ1, mul_pos hc hc', hparams, Φ.trans Ψ, fun x u v ↦ ?_⟩
  have hcomp :
      mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (Φ.trans Ψ) x =
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Ψ (Φ x)).comp
          (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x) :=
    mfderiv_comp x (Ψ.contMDiffAt.mdifferentiableAt (by simp))
      (Φ.contMDiffAt.mdifferentiableAt (by simp))
  have hm := hΨ (Φ x)
    (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x u)
    (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x v)
  have hu : mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (Φ.trans Ψ) x u =
      mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Ψ (Φ x)
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x u) :=
    DFunLike.congr_fun hcomp u
  have hv : mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (Φ.trans Ψ) x v =
      mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Ψ (Φ x)
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x v) :=
    DFunLike.congr_fun hcomp v
  have hpt : (Φ.trans Ψ) x = Ψ (Φ x) := rfl
  have hinner :
      (su2ParamMetric hε0.ne' hβ0.ne').inner (Ψ (Φ x))
          (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Ψ (Φ x)
            (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x u))
          (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Ψ (Φ x)
            (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x v)) =
        (su2ParamMetric hε0.ne' hβ0.ne').inner ((Φ.trans Ψ) x)
          (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (Φ.trans Ψ) x u)
          (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (Φ.trans Ψ) x v) :=
    su2_tangent_bin_eq
      (fun z a b ↦ (su2ParamMetric hε0.ne' hβ0.ne').inner z a b)
      hpt.symm (heq_of_eq hu.symm) (heq_of_eq hv.symm)
  exact (hg x u v).trans
    ((congrArg (c * ·) (hm.trans (congrArg (c' * ·) hinner))).trans (mul_assoc _ _ _).symm)

theorem IsBergerSphereMetric.iff_of_inner_eq_const_mul_pullback
    {g₀ g₁ : ContMDiffRiemannianMetric 𝓘(ℝ, su2ModelSpace) ∞ su2ModelSpace
      (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x)}
    {c : ℝ} (hc : 0 < c)
    (Φ : Diffeomorph 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) TauCeti.SU2 TauCeti.SU2 ∞)
    (hg : ∀ (x : TauCeti.SU2) (u v : TangentSpace 𝓘(ℝ, su2ModelSpace) x),
      g₁.inner x u v =
        c * g₀.inner (Φ x)
          (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x u)
          (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x v)) :
    IsBergerSphereMetric g₁ ↔ IsBergerSphereMetric g₀ := by
  refine ⟨fun hg₁ ↦ ?_, IsBergerSphereMetric.of_inner_eq_const_mul_pullback hc Φ hg⟩
  refine IsBergerSphereMetric.of_inner_eq_const_mul_pullback (inv_pos.mpr hc) Φ.symm
    (fun y a b ↦ ?_) hg₁
  have hu :
      mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ (Φ.symm y)
          (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ.symm y a) = a :=
    Φ.symm.mfderiv_symm_apply_mfderiv_apply (by simp) y a
  have hv :
      mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ (Φ.symm y)
          (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ.symm y b) = b :=
    Φ.symm.mfderiv_symm_apply_mfderiv_apply (by simp) y b
  have h1 := hg (Φ.symm y)
    (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ.symm y a)
    (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ.symm y b)
  have hbin :
      g₀.inner (Φ (Φ.symm y))
          (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ (Φ.symm y)
            (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ.symm y a))
          (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ (Φ.symm y)
            (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ.symm y b)) =
        g₀.inner y a b :=
    su2_tangent_bin_eq (fun z a' b' ↦ g₀.inner z a' b')
      (Φ.apply_symm_apply y) (heq_of_eq hu) (heq_of_eq hv)
  have h2 : g₁.inner (Φ.symm y)
      (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ.symm y a)
      (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ.symm y b) = c * g₀.inner y a b :=
    h1.trans (congrArg (c * ·) hbin)
  calc
    g₀.inner y a b = c⁻¹ * (c * g₀.inner y a b) := (inv_mul_cancel_left₀ hc.ne' _).symm
    _ = c⁻¹ * g₁.inner (Φ.symm y)
          (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ.symm y a)
          (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ.symm y b) :=
        congrArg (c⁻¹ * ·) h2.symm

/-- Explicit action of $\mathrm{SU}(2) \times \mathrm{U}(1)$ on `TauCeti.SU2` by left multiplication
and right torus multiplication: $(g, z) \cdot h = g (h \mathrm{torusHom}(z)^{-1})$. -/
@[expose]
def bergerActionFun (p : TauCeti.SU2 × Circle) (h : TauCeti.SU2) : TauCeti.SU2 :=
  p.1 * (h * (TauCeti.SU2.torusHom p.2)⁻¹)

@[simp]
theorem bergerActionFun_apply (p : TauCeti.SU2 × Circle) (h : TauCeti.SU2) :
    bergerActionFun p h = p.1 * (h * (TauCeti.SU2.torusHom p.2)⁻¹) :=
  rfl

private theorem su2_torus_bilin_invar (ε : ℝ) (z : Circle) (x y : Fin 3 → ℝ) :
    let Q : Matrix (Fin 3) (Fin 3) ℝ := TauCeti.SU2.toSO3 (TauCeti.SU2.torusHom z)
    ε ^ 2 * ((Q *ᵥ x) 0 * (Q *ᵥ y) 0) + ε ^ 2 * ((Q *ᵥ x) 1 * (Q *ᵥ y) 1) +
        (Q *ᵥ x) 2 * (Q *ᵥ y) 2 =
      ε ^ 2 * (x 0 * y 0) + ε ^ 2 * (x 1 * y 1) + x 2 * y 2 := by
  intro Q
  have hQ : Q = TauCeti.SU2.toSO3 (TauCeti.SU2.torusHom z) := rfl
  rw [hQ, TauCeti.SU2.coe_toSO3_torusHom]
  have hunit : ((z : ℂ) ^ 2).re ^ 2 + ((z : ℂ) ^ 2).im ^ 2 = 1 := by
    have h := Circle.normSq_coe (z ^ 2)
    simp only [Complex.normSq_apply, ← sq] at h
    exact h
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  linear_combination ε ^ 2 * (x 0 * y 0 + x 1 * y 1) * hunit

/-- Right multiplication by a single group element $g \in \mathrm{SU}(2)$ preserves
`su2ParamMetric hε hβ` whenever `su2ParamBilin ε β` is $\mathrm{Ad}_{g^{-1}}$-invariant. -/
theorem su2ParamMetric_inner_mfderiv_mul_right_of_ad_inv {ε β : ℝ} (hε : ε ≠ 0) (hβ : β ≠ 0)
    (g : TauCeti.SU2)
    (had : ∀ a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2),
      su2ParamBilin ε β
          (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace)) g⁻¹ a)
          (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace)) g⁻¹ c) =
        su2ParamBilin ε β a c)
    (x : TauCeti.SU2) (v w : TangentSpace 𝓘(ℝ, su2ModelSpace) x) :
    (su2ParamMetric hε hβ).inner (x * g)
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (· * g) x v)
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (· * g) x w) =
      (su2ParamMetric hε hβ).inner x v w := by
  let a : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) :=
    mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (x⁻¹ * ·) x v
  let c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) :=
    mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (x⁻¹ * ·) x w
  have ha : mulInvariantVectorField a x = v :=
    TauCeti.mulInvariantVectorField_mfderiv_inv_mul v
  have hc : mulInvariantVectorField c x = w :=
    TauCeti.mulInvariantVectorField_mfderiv_inv_mul w
  have hm1 : mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (· * g) x v =
      mulInvariantVectorField
        (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace)) g⁻¹ a) (x * g) :=
    (congrArg (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (· * g) x) ha.symm).trans
      (TauCeti.Lie.mfderiv_mul_right_mulInvariantVectorField g x a)
  have hm2 : mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (· * g) x w =
      mulInvariantVectorField
        (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace)) g⁻¹ c) (x * g) :=
    (congrArg (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (· * g) x) hc.symm).trans
      (TauCeti.Lie.mfderiv_mul_right_mulInvariantVectorField g x c)
  have h1 :
      (su2ParamMetric hε hβ).inner (x * g)
          (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (· * g) x v)
          (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (· * g) x w) =
        (su2ParamMetric hε hβ).inner (x * g)
          (mulInvariantVectorField
            (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace)) g⁻¹ a) (x * g))
          (mulInvariantVectorField
            (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace)) g⁻¹ c) (x * g)) :=
    congrArg₂ (fun y z ↦ (su2ParamMetric hε hβ).inner (x * g) y z) hm1 hm2
  have h2 := su2ParamMetric_inner_mulInvariant hε hβ (x * g)
    (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace)) g⁻¹ a)
    (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace)) g⁻¹ c)
  have h3 := had a c
  have h4 := (su2ParamMetric_inner_mulInvariant hε hβ x a c).symm
  have h5 := congrArg₂ (fun y z ↦ (su2ParamMetric hε hβ).inner x y z) ha hc
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

private theorem bergerSU2U1Isom_inner_mfderiv {ε : ℝ} (hε : 0 < ε) (p : TauCeti.SU2 × Circle)
    (x : TauCeti.SU2) (v w : TangentSpace 𝓘(ℝ, su2ModelSpace) x) :
    (su2ParamMetric hε.ne' hε.ne').inner (bergerActionFun p x)
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (bergerActionFun p) x v)
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (bergerActionFun p) x w) =
      (su2ParamMetric hε.ne' hε.ne').inner x v w := by
  have htorus_ad (z : Circle) (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) :
      su2ParamBilin ε ε
          (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace))
            (TauCeti.SU2.torusHom z) a)
          (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace))
            (TauCeti.SU2.torusHom z) c) =
        su2ParamBilin ε ε a c := by
    let u := su2PauliTangentEquiv.symm a
    let y := su2PauliTangentEquiv.symm c
    have ha_eq : a = su2PauliTangentEquiv u := (su2PauliTangentEquiv.apply_symm_apply a).symm
    have hc_eq : c = su2PauliTangentEquiv y := (su2PauliTangentEquiv.apply_symm_apply c).symm
    have had1 :
        TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace))
          (TauCeti.SU2.torusHom z) a =
          su2PauliTangentEquiv ((TauCeti.SU2.toSO3 (TauCeti.SU2.torusHom z) :
            Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u) :=
      (congrArg _ ha_eq).trans (su2PauliTangentEquiv_adjoint (TauCeti.SU2.torusHom z) u)
    have had2 :
        TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace))
          (TauCeti.SU2.torusHom z) c =
          su2PauliTangentEquiv ((TauCeti.SU2.toSO3 (TauCeti.SU2.torusHom z) :
            Matrix (Fin 3) (Fin 3) ℝ) *ᵥ y) :=
      (congrArg _ hc_eq).trans (su2PauliTangentEquiv_adjoint (TauCeti.SU2.torusHom z) y)
    rw [had1, had2, su2ParamBilin_pauli, su2ParamBilin_apply]
    exact su2_torus_bilin_invar ε z u y
  let rhs := (TauCeti.SU2.torusHom p.2)⁻¹
  let f₁ : TauCeti.SU2 → TauCeti.SU2 := fun y ↦ p.1 * y
  let f₂ : TauCeti.SU2 → TauCeti.SU2 := fun y ↦ y * rhs
  have hmd1 : MDifferentiableAt 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) f₁ (x * rhs) :=
    (contMDiffAt_mul_left (n := (∞ : ℕ∞ω))).mdifferentiableAt (by simp)
  have hmd2 : MDifferentiableAt 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) f₂ x :=
    (contMDiffAt_mul_right (n := (∞ : ℕ∞ω))).mdifferentiableAt (by simp)
  have hmf : mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (f₁ ∘ f₂) x =
      (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) f₁ (x * rhs)).comp
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) f₂ x) :=
    mfderiv_comp x hmd1 hmd2
  have hTv : mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (f₁ ∘ f₂) x v =
      mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) f₁ (x * rhs)
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) f₂ x v) :=
    (DFunLike.congr_fun hmf v).trans
      (ContinuousLinearMap.comp_apply
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) f₁ (x * rhs))
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) f₂ x) v)
  have hTw : mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (f₁ ∘ f₂) x w =
      mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) f₁ (x * rhs)
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) f₂ x w) :=
    (DFunLike.congr_fun hmf w).trans
      (ContinuousLinearMap.comp_apply
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) f₁ (x * rhs))
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) f₂ x) w)
  have hcongr :
      (su2ParamMetric hε.ne' hε.ne').inner (f₁ (f₂ x))
          (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (f₁ ∘ f₂) x v)
          (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (f₁ ∘ f₂) x w) =
        (su2ParamMetric hε.ne' hε.ne').inner (p.1 * (x * rhs))
          (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) f₁ (x * rhs)
            (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) f₂ x v))
          (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) f₁ (x * rhs)
            (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) f₂ x w)) :=
    congrArg₂ (fun y z ↦ (su2ParamMetric hε.ne' hε.ne').inner (p.1 * (x * rhs)) y z) hTv hTw
  have hl := su2ParamMetric_inner_mfderiv_mul_left hε.ne' hε.ne'
    p.1 (x * rhs)
    (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) f₂ x v)
    (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) f₂ x w)
  have hr := su2ParamMetric_inner_mfderiv_mul_right_of_ad_inv hε.ne' hε.ne' rhs
    (fun a c ↦ by
      have hinv_eq : rhs⁻¹ = TauCeti.SU2.torusHom p.2 := by simp [rhs]
      rw [hinv_eq]
      exact htorus_ad p.2 a c)
    x v w
  exact hcongr.trans (hl.trans hr)

private def bergerIsomElem {ε : ℝ} (hε : 0 < ε) (p : TauCeti.SU2 × Circle) :
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric hε.ne' hε.ne').toRiemannianMetric⟩
    TauCeti.Isom 𝓘(ℝ, su2ModelSpace) TauCeti.SU2 :=
  let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
    ⟨(su2ParamMetric hε.ne' hε.ne').toRiemannianMetric⟩
  have hi (z : TauCeti.SU2) (a b : TangentSpace 𝓘(ℝ, su2ModelSpace) z) :
      inner ℝ a b = (su2ParamMetric hε.ne' hε.ne').inner z a b :=
    Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle (su2ParamMetric hε.ne' hε.ne') z a b
  { toFun := bergerActionFun p
    invFun := bergerActionFun p⁻¹
    left_inv := fun h ↦ by
      simp only [bergerActionFun_apply, Prod.fst_inv, Prod.snd_inv, map_inv, inv_inv]
      group
    right_inv := fun h ↦ by
      simp only [bergerActionFun_apply, Prod.fst_inv, Prod.snd_inv, map_inv, inv_inv]
      group
    contMDiff_toFun := contMDiff_const.mul (contMDiff_id.mul contMDiff_const)
    contMDiff_invFun := contMDiff_const.mul (contMDiff_id.mul contMDiff_const)
    inner_mfderiv' := fun x v w ↦
      (hi _ _ _).trans ((bergerSU2U1Isom_inner_mfderiv hε p x v w).trans (hi x v w).symm) }

private theorem bergerIsomElem_apply {ε : ℝ} (hε : 0 < ε) (p : TauCeti.SU2 × Circle)
    (h : TauCeti.SU2) :
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric hε.ne' hε.ne').toRiemannianMetric⟩
    bergerIsomElem hε p h = bergerActionFun p h := by
  intro _
  rfl

/-- For any axisymmetric parameter pair $\varepsilon = \beta > 0$, every $(g, z) \in \mathrm{SU}(2)
\times \mathrm{U}(1)$ acts by a smooth Riemannian isometry of `su2ParamMetric ε ε`. -/
def bergerSU2U1Isom {ε : ℝ} (hε : 0 < ε) :
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric hε.ne' hε.ne').toRiemannianMetric⟩
    TauCeti.SU2 × Circle →* TauCeti.Isom 𝓘(ℝ, su2ModelSpace) TauCeti.SU2 :=
  let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
    ⟨(su2ParamMetric hε.ne' hε.ne').toRiemannianMetric⟩
  { toFun := bergerIsomElem hε
    map_one' := TauCeti.RiemannianIsometry.ext fun h ↦
      (bergerIsomElem_apply hε 1 h).trans
        ((by simp [bergerActionFun_apply] :
            bergerActionFun (1 : TauCeti.SU2 × Circle) h = h).trans
          (TauCeti.RiemannianIsometry.one_apply (I := 𝓘(ℝ, su2ModelSpace)) h).symm)
    map_mul' := fun p₁ p₂ ↦ TauCeti.RiemannianIsometry.ext fun h ↦
      have h1 := bergerIsomElem_apply hε (p₁ * p₂) h
      have h2 : bergerActionFun (p₁ * p₂) h = bergerActionFun p₁ (bergerActionFun p₂ h) := by
        simp only [bergerActionFun_apply, Prod.fst_mul, Prod.snd_mul, map_mul, _root_.mul_inv_rev,
          mul_assoc]
      have h3 : bergerActionFun p₁ (bergerActionFun p₂ h) =
          bergerIsomElem hε p₁ (bergerIsomElem hε p₂ h) :=
        (congrArg (fun x ↦ bergerActionFun p₁ x) (bergerIsomElem_apply hε p₂ h).symm).trans
          (bergerIsomElem_apply hε p₁ (bergerIsomElem hε p₂ h)).symm
      have h4 : bergerIsomElem hε p₁ (bergerIsomElem hε p₂ h) =
          (bergerIsomElem hε p₁ * bergerIsomElem hε p₂) h :=
        (TauCeti.RiemannianIsometry.mul_apply (I := 𝓘(ℝ, su2ModelSpace))
          (bergerIsomElem hε p₁) (bergerIsomElem hε p₂) h).symm
      h1.trans (h2.trans (h3.trans h4)) }

@[simp]
theorem bergerSU2U1Isom_apply {ε : ℝ} (hε : 0 < ε) (p : TauCeti.SU2 × Circle) (h : TauCeti.SU2) :
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric hε.ne' hε.ne').toRiemannianMetric⟩
    bergerSU2U1Isom hε p h = bergerActionFun p h := by
  intro _
  rfl

/-- Both $\mathrm{SU}(2)$ (acting on the left) and $\mathrm{U}(1) = \mathrm{Circle}$ (acting on
the right) embed injectively and commutatively into the Berger sphere isometry group. -/
theorem bergerSU2U1Isom_faithful_factors {ε : ℝ} (hε : 0 < ε) :
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric hε.ne' hε.ne').toRiemannianMetric⟩
    Function.Injective (fun g : TauCeti.SU2 ↦ bergerSU2U1Isom hε (g, 1)) ∧
      Function.Injective (fun z : Circle ↦ bergerSU2U1Isom hε (1, z)) ∧
      ∀ (g : TauCeti.SU2) (z : Circle),
        Commute (bergerSU2U1Isom hε (g, 1)) (bergerSU2U1Isom hε (1, z)) := by
  dsimp only
  let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
    ⟨(su2ParamMetric hε.ne' hε.ne').toRiemannianMetric⟩
  refine ⟨?_, ?_, ?_⟩
  · intro g₁ g₂ h
    have h1 : (bergerSU2U1Isom hε (g₁, 1)) (1 : TauCeti.SU2) =
        (bergerSU2U1Isom hε (g₂, 1)) (1 : TauCeti.SU2) :=
      DFunLike.congr_fun h (1 : TauCeti.SU2)
    simpa using h1
  · intro z₁ z₂ h
    have h1 : (bergerSU2U1Isom hε (1, z₁)) (1 : TauCeti.SU2) =
        (bergerSU2U1Isom hε (1, z₂)) (1 : TauCeti.SU2) :=
      DFunLike.congr_fun h (1 : TauCeti.SU2)
    simp only [bergerSU2U1Isom_apply, bergerActionFun_apply, one_mul] at h1
    exact TauCeti.SU2.torusHom_injective (_root_.inv_inj.mp h1)
  · intro g z
    exact ((map_mul (bergerSU2U1Isom hε) (g, 1) (1, z)).symm.trans
      (congrArg (bergerSU2U1Isom hε)
        (Prod.ext ((mul_one g).trans (one_mul g).symm) ((one_mul z).trans (mul_one z).symm)))).trans
      (map_mul (bergerSU2U1Isom hε) (1, z) (g, 1))

/-- **Lemma 2.2 (`\label{lemma2.2}`, `\label{eq2.3}`–`\label{eq2.5}`)**: for the normalized
left-invariant metric `\label{eq2.1}` on $\mathrm{SU}(2)$ with $\varepsilon, \beta \in (0, 1]$,
if two Ricci eigenvalues coincide, then either the metric is a Berger sphere
(`IsBergerSphereParams ε β`) or $\beta^2 = 1 - \varepsilon^2$ and
$(\rho_1, \rho_2, \rho_3) = (0, 0, 8)$. -/
theorem lemma2_2 {ε β : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (heq : ricciEigenvalue₂ ε β = ricciEigenvalue₃ ε β ∨
      ricciEigenvalue₁ ε β = ricciEigenvalue₃ ε β ∨
      ricciEigenvalue₁ ε β = ricciEigenvalue₂ ε β) :
    IsBergerSphereParams ε β ∨
      (β ^ 2 = 1 - ε ^ 2 ∧
        ricciEigenvalue₁ ε β = 0 ∧ ricciEigenvalue₂ ε β = 0 ∧ ricciEigenvalue₃ ε β = 8) := by
  have hden : ε ^ 2 * β ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hε0.ne') (pow_ne_zero 2 hβ0.ne')
  have hεsq_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hβsq_pos : 0 < β ^ 2 := sq_pos_of_pos hβ0
  have hεsq_le : ε ^ 2 ≤ 1 := by nlinarith
  have hβsq_le : β ^ 2 ≤ 1 := by nlinarith
  rcases heq with h23 | h13 | h12
  · left
    rw [ricciEigenvalue₂, ricciEigenvalue₃, div_eq_div_iff hden hden] at h23
    have hmul : 4 * (1 - β ^ 2) * (1 + β ^ 2 - ε ^ 2) * (ε ^ 2 * β ^ 2) = 0 := by
      linear_combination -h23
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hden) with h4 | h2
    · left
      have h1 : 1 - β ^ 2 = 0 := by linarith
      have hsq : β ^ 2 = 1 ^ 2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hb | hb
      · exact hb
      · linarith
    · exfalso; linarith
  · left
    rw [ricciEigenvalue₁, ricciEigenvalue₃, div_eq_div_iff hden hden] at h13
    have hmul : 4 * (1 - ε ^ 2) * (1 + ε ^ 2 - β ^ 2) * (ε ^ 2 * β ^ 2) = 0 := by
      linear_combination -h13
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hden) with h4 | h2
    · right; left
      have h1 : 1 - ε ^ 2 = 0 := by linarith
      have hsq : ε ^ 2 = 1 ^ 2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he | he
      · exact he
      · linarith
    · exfalso; linarith
  · rw [ricciEigenvalue₁, ricciEigenvalue₂, div_eq_div_iff hden hden] at h12
    have hmul : 4 * (ε ^ 2 - β ^ 2) * (1 - ε ^ 2 - β ^ 2) * (ε ^ 2 * β ^ 2) = 0 := by
      linear_combination -h12
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hden) with h4 | h2
    · left; right; right
      have hsq : ε ^ 2 = β ^ 2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heb | heb
      · exact heb
      · linarith
    · right
      have hsum : β ^ 2 = 1 - ε ^ 2 := by linarith
      have h1mε : 1 - ε ^ 2 ≠ 0 := by linarith
      refine ⟨hsum, ?_, ?_, ?_⟩
      · rw [ricciEigenvalue₁, hsum]; field_simp [hε0.ne', h1mε]; ring
      · rw [ricciEigenvalue₂, hsum]; field_simp [hε0.ne', h1mε]
        linear_combination 2 * (β ^ 2 + 1 - ε ^ 2) * hsum
      · rw [ricciEigenvalue₃, hsum]; field_simp [hε0.ne', h1mε]; ring

/-- **Lemma 2.3**: for the normalized left-invariant metric
`\label{eq2.1}` on $\mathrm{SU}(2)$ with $\beta^2 = 1 - \varepsilon^2$, if the left-invariant
vector field $E_3 = \sigma_3$ is Killing, then $\varepsilon^2 = \beta^2 = \frac{1}{2}$ and the
metric is a Berger sphere. -/
theorem lemma2_3 {ε β : ℝ} (hε0 : 0 < ε) (hβ0 : 0 < β) (hsum : β ^ 2 = 1 - ε ^ 2)
    (hkilling :
      let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
        ⟨(su2ParamMetric hε0.ne' hβ0.ne').toRiemannianMetric⟩
      TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace)
        (mulInvariantVectorField (su2PauliBasis 2))) :
    ε ^ 2 = 1 / 2 ∧ β ^ 2 = 1 / 2 ∧ IsBergerSphereParams ε β := by
  let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
    ⟨(su2ParamMetric hε0.ne' hβ0.ne').toRiemannianMetric⟩
  let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
  let _ :=
    LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
  have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
  have hL := su2ParamMetric_inner_mulInvariant_bundle hε0.ne' hβ0.ne'
  have hlie0 : algLieDerivMetric (su2PauliBasis 2) (su2PauliBasis 0) (su2PauliBasis 1) = 0 := by
    rw [← lieDerivMetric_mulInvariantVectorField_eq_algLieDerivMetric hL
      (su2PauliBasis 2) (su2PauliBasis 0) (su2PauliBasis 1) 1]
    have h0 := (TauCeti.Manifold.isKillingField_iff_lieDerivMetric_eq_zero.mp hkilling).2 1
    rw [h0]
    rfl
  rw [algLieDerivMetric_eq_neg_inner_lie, su2PauliBasis_lie_two_zero, ← _root_.lie_skew,
    su2PauliBasis_lie_one_two] at hlie0
  have hinner (u v : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) :
      ⟪u, v⟫ = su2ParamBilin ε β u v :=
    (DFunLike.congr_fun
      (DFunLike.congr_fun (su2ParamMetric_inner_one hε0.ne' hβ0.ne') u) v).symm ▸
      Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle
        (su2ParamMetric hε0.ne' hβ0.ne') 1 u v
  simp only [hinner, map_smul, map_neg, smul_apply, smul_eq_mul, su2ParamBilin_apply,
    su2PauliBasis_apply, LinearEquiv.symm_apply_apply] at hlie0
  have hsq : ε ^ 2 = β ^ 2 := by
    simp only [Pi.single_apply, Fin.reduceEq, ↓reduceIte, one_ne_zero] at hlie0
    linarith
  have hεhalf : ε ^ 2 = 1 / 2 := by linarith
  have hβhalf : β ^ 2 = 1 / 2 := by linarith
  refine ⟨hεhalf, hβhalf, Or.inr (Or.inr ?_)⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heb | heb
  · exact heb
  · linarith

end BergerSpheresAndLemmas

end Papers.arxiv_2409_00910
