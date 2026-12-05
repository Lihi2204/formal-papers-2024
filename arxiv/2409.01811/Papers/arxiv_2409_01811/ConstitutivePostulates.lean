module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Valerio d'Agostino, Sebastian
   Holthausen, Davide Bernardini, Adam Sky, Ionel-Dumitrel Ghiba, Robert J. Martin, Patrizio
   Neff, "A constitutive condition for idealized isotropic Cauchy elasticity involving the
   logarithmic strain", arXiv:2409.01811, https://arxiv.org/abs/2409.01811. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Isotropic.Monotonicity
public import PaperLib.Analysis.Matrix.Isotropic.SpectralDeriv
public import PaperLib.Analysis.Matrix.Isotropic.SpectralDomain
public import Papers.arxiv_2409_01811.PrincipalStress

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.Matrix.Exponential.Log

/-!
# True-Stress–True-Strain Monotonicity, Baker–Ericksen Inequalities, and CSP

Constitutive monotonicity postulates (`TSTS-M`, `TSTS-M⁺`, `TSTS-M⁺⁺`), Baker–Ericksen
inequalities (`BE⁺`), the Corotational Stability Postulate (`CSP`) for Cauchy and Kirchhoff
stresses, Remark `\ref{remA5}`, Remark `\ref{remarkmon}`, and Proposition `\ref{prop3.7}`.

## Main declarations (in `Papers.arxiv_2409_01811`)

- **Logarithmic strain wrapper & `TSTS-M` hierarchy**:
  `cfcLogSymm`, `IsTSTSM`, `IsTSTSMPlus`, `IsTSTSMPlusPlus`, `isTSTSM_iff_forall_symm`,
  `isTSTSMPlus_iff_forall_symm`, `isTSTSMPlus_iff_logB`, `isTSTSMPlusPlus_iff`,
  `isTSTSMPlusPlus_iff_logB`, `IsTSTSMPlusPlus.isTSTSMPlus`, `IsTSTSMPlus.isTSTSM`.
- **Spectral strong monotonicity (`\ref{remA5}`) and Baker–Ericksen (`\ref{prop3.7}`)**:
  `isTSTSMPlusPlus_spectralLiftSymm_iff`, `isStronglyVectorMonotoneOn_univ_iff_posDef_symPart`,
  `SatisfiesBakerEricksen`, `IsTSTSMPlus.satisfiesBakerEricksen`,
  `IsTSTSMPlusPlus.satisfiesBakerEricksen`.
- **Corotational stability postulates (`\eqref{eqCPSdef}`, `\eqref{eq2}`)**:
  `SatisfiesCSP`, `SatisfiesKirchhoffCSP`.

## Source correspondence

- `Leblond.tex`, Introduction (lines 550–623), Subsection 2.3.2
  (lines 2230–2305, Proposition `\ref{prop3.7}`), and Appendix `\label{ips2}` &
  `\label{appendixtstsm}` (lines 3678–3770, Remark `\ref{remA5}` & Remark `\ref{remarkmon}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_01811

open Matrix NormedSpace
open scoped ContDiff Matrix InnerProductSpace Matrix.Norms.Frobenius

/-- Symmetric Frobenius wrapper for `cfc Real.log V` on `V ∈ Sym(3)`. -/
noncomputable def cfcLogSymm (V : Matrix.SymmFrobenius (Fin 3)) : Matrix.SymmFrobenius (Fin 3) :=
  Matrix.SymmFrobenius.ofIsSymm (cfc Real.log V.toMatrix)
    (Matrix.isHermitian_iff_isSymm.mp
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log V.toMatrix)))

theorem toMatrix_cfcLogSymm (V : Matrix.SymmFrobenius (Fin 3)) :
    (cfcLogSymm V).toMatrix = cfc Real.log V.toMatrix := by rfl

private lemma exists_posDef_cfcLogSymm_eq (H : Matrix.SymmFrobenius (Fin 3)) :
    ∃ V : Matrix.SymmFrobenius (Fin 3), V.toMatrix.PosDef ∧ cfcLogSymm V = H := by
  have hH : H.toMatrix.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr H.isSymm_toMatrix
  have hV_pd : (exp H.toMatrix).PosDef := hH.posDef_exp
  let V := Matrix.SymmFrobenius.ofIsSymm (exp H.toMatrix)
    (Matrix.isHermitian_iff_isSymm.mp hV_pd.isHermitian)
  refine ⟨V, hV_pd, Matrix.SymmFrobenius.toMatrix_injective ?_⟩
  rw [toMatrix_cfcLogSymm]
  exact hH.cfc_log_exp

private lemma cfcLogSymm_ne_of_posDef_ne {V₁ V₂ : Matrix.SymmFrobenius (Fin 3)}
    (hV₁ : V₁.toMatrix.PosDef) (hV₂ : V₂.toMatrix.PosDef) (hne : V₁ ≠ V₂) :
    cfcLogSymm V₁ ≠ cfcLogSymm V₂ := by
  intro heq
  apply hne
  apply Matrix.SymmFrobenius.toMatrix_injective
  have hmat := congrArg Matrix.SymmFrobenius.toMatrix heq
  rw [toMatrix_cfcLogSymm, toMatrix_cfcLogSymm] at hmat
  have hexp := congrArg exp hmat
  rwa [hV₁.exp_cfc_log, hV₂.exp_cfc_log] at hexp

/-- **True-Stress–True-Strain monotonicity (`TSTS-M`)** (`Leblond.tex` Appendix
`\label{appendixtstsm}`, L3722):
`⟪\widehat\sigma(log V₁) - \widehat\sigma(log V₂), log V₁ - log V₂⟫_ℝ ≥ 0` for all `V₁ ≠ V₂` in
`Sym⁺⁺(3)`. -/
def IsTSTSM (sigmaHat : Matrix.SymmFrobenius (Fin 3) → Matrix.SymmFrobenius (Fin 3)) : Prop :=
  ∀ ⦃V₁ V₂ : Matrix.SymmFrobenius (Fin 3)⦄,
    V₁.toMatrix.PosDef → V₂.toMatrix.PosDef → V₁ ≠ V₂ →
    0 ≤ ⟪sigmaHat (cfcLogSymm V₁) - sigmaHat (cfcLogSymm V₂),
      cfcLogSymm V₁ - cfcLogSymm V₂⟫_ℝ

theorem isTSTSM_def (sigmaHat : Matrix.SymmFrobenius (Fin 3) → Matrix.SymmFrobenius (Fin 3)) :
    IsTSTSM sigmaHat = ∀ ⦃V₁ V₂ : Matrix.SymmFrobenius (Fin 3)⦄,
      V₁.toMatrix.PosDef → V₂.toMatrix.PosDef → V₁ ≠ V₂ →
      0 ≤ ⟪sigmaHat (cfcLogSymm V₁) - sigmaHat (cfcLogSymm V₂),
        cfcLogSymm V₁ - cfcLogSymm V₂⟫_ℝ := by rfl

theorem isTSTSM_iff_forall_symm
    {sigmaHat : Matrix.SymmFrobenius (Fin 3) → Matrix.SymmFrobenius (Fin 3)} :
    IsTSTSM sigmaHat ↔
      ∀ H₁ H₂ : Matrix.SymmFrobenius (Fin 3),
        0 ≤ ⟪sigmaHat H₁ - sigmaHat H₂, H₁ - H₂⟫_ℝ := by
  rw [isTSTSM_def]
  refine ⟨fun h H₁ H₂ ↦ ?_, fun h V₁ V₂ _ _ _ ↦ h (cfcLogSymm V₁) (cfcLogSymm V₂)⟩
  by_cases hne : H₁ = H₂
  · subst hne; simp
  · obtain ⟨V₁, hV₁, rfl⟩ := exists_posDef_cfcLogSymm_eq H₁
    obtain ⟨V₂, hV₂, rfl⟩ := exists_posDef_cfcLogSymm_eq H₂
    exact h hV₁ hV₂ (fun hv ↦ hne (hv ▸ rfl))

/-- **Strict True-Stress–True-Strain monotonicity (`TSTS-M⁺`)** (`Leblond.tex` L2266, L3723):
`⟪\widehat\sigma(log V₁) - \widehat\sigma(log V₂), log V₁ - log V₂⟫_ℝ > 0` for all `V₁ ≠ V₂` in
`Sym⁺⁺(3)`. -/
def IsTSTSMPlus (sigmaHat : Matrix.SymmFrobenius (Fin 3) → Matrix.SymmFrobenius (Fin 3)) : Prop :=
  ∀ ⦃V₁ V₂ : Matrix.SymmFrobenius (Fin 3)⦄,
    V₁.toMatrix.PosDef → V₂.toMatrix.PosDef → V₁ ≠ V₂ →
    0 < ⟪sigmaHat (cfcLogSymm V₁) - sigmaHat (cfcLogSymm V₂),
      cfcLogSymm V₁ - cfcLogSymm V₂⟫_ℝ

theorem isTSTSMPlus_def
    (sigmaHat : Matrix.SymmFrobenius (Fin 3) → Matrix.SymmFrobenius (Fin 3)) :
    IsTSTSMPlus sigmaHat = ∀ ⦃V₁ V₂ : Matrix.SymmFrobenius (Fin 3)⦄,
      V₁.toMatrix.PosDef → V₂.toMatrix.PosDef → V₁ ≠ V₂ →
      0 < ⟪sigmaHat (cfcLogSymm V₁) - sigmaHat (cfcLogSymm V₂),
        cfcLogSymm V₁ - cfcLogSymm V₂⟫_ℝ := by rfl

theorem isTSTSMPlus_iff_forall_symm
    {sigmaHat : Matrix.SymmFrobenius (Fin 3) → Matrix.SymmFrobenius (Fin 3)} :
    IsTSTSMPlus sigmaHat ↔
      ∀ ⦃H₁ H₂ : Matrix.SymmFrobenius (Fin 3)⦄, H₁ ≠ H₂ →
        0 < ⟪sigmaHat H₁ - sigmaHat H₂, H₁ - H₂⟫_ℝ := by
  rw [isTSTSMPlus_def]
  refine ⟨fun h H₁ H₂ hne ↦ ?_, fun h V₁ V₂ hV₁ hV₂ hne ↦
    h (cfcLogSymm_ne_of_posDef_ne hV₁ hV₂ hne)⟩
  obtain ⟨V₁, hV₁, rfl⟩ := exists_posDef_cfcLogSymm_eq H₁
  obtain ⟨V₂, hV₂, rfl⟩ := exists_posDef_cfcLogSymm_eq H₂
  exact h hV₁ hV₂ (fun hv ↦ hne (hv ▸ rfl))

/-- Equivalence of `TSTS-M⁺` in `log V` and in `log B = 2 log V` (`Leblond.tex` L568, `\eqref{eq5}`,
L2304, L3727). -/
theorem isTSTSMPlus_iff_logB
    {sigmaHat : Matrix.SymmFrobenius (Fin 3) → Matrix.SymmFrobenius (Fin 3)} :
    IsTSTSMPlus sigmaHat ↔
      ∀ ⦃B₁ B₂ : Matrix.SymmFrobenius (Fin 3)⦄,
        B₁.toMatrix.PosDef → B₂.toMatrix.PosDef → B₁ ≠ B₂ →
        0 < ⟪sigmaHat ((1 / 2 : ℝ) • cfcLogSymm B₁) - sigmaHat ((1 / 2 : ℝ) • cfcLogSymm B₂),
          cfcLogSymm B₁ - cfcLogSymm B₂⟫_ℝ := by
  rw [isTSTSMPlus_iff_forall_symm]
  refine ⟨fun h B₁ B₂ hB₁ hB₂ hne ↦ ?_, fun h H₁ H₂ hne ↦ ?_⟩
  · have hLB_ne : cfcLogSymm B₁ ≠ cfcLogSymm B₂ := cfcLogSymm_ne_of_posDef_ne hB₁ hB₂ hne
    have hhalf_ne : (1 / 2 : ℝ) • cfcLogSymm B₁ ≠ (1 / 2 : ℝ) • cfcLogSymm B₂ := fun heq ↦
      hLB_ne (by simpa using congrArg ((2 : ℝ) • ·) heq)
    have hpos := h hhalf_ne
    have hsub : cfcLogSymm B₁ - cfcLogSymm B₂ =
        (2 : ℝ) • ((1 / 2 : ℝ) • cfcLogSymm B₁ - (1 / 2 : ℝ) • cfcLogSymm B₂) := by module
    rw [hsub, inner_smul_right]; linarith
  · obtain ⟨B₁, hB₁, hLB₁⟩ := exists_posDef_cfcLogSymm_eq ((2 : ℝ) • H₁)
    obtain ⟨B₂, hB₂, hLB₂⟩ := exists_posDef_cfcLogSymm_eq ((2 : ℝ) • H₂)
    have hB_ne : B₁ ≠ B₂ := fun heq ↦ hne (by
      have h2 : (2 : ℝ) • H₁ = (2 : ℝ) • H₂ := by rw [← hLB₁, ← hLB₂, heq]
      simpa using congrArg ((1 / 2 : ℝ) • ·) h2)
    have hpos := h hB₁ hB₂ hB_ne
    rw [hLB₁, hLB₂] at hpos
    have hhalf₁ : (1 / 2 : ℝ) • (2 : ℝ) • H₁ = H₁ := by module
    have hhalf₂ : (1 / 2 : ℝ) • (2 : ℝ) • H₂ = H₂ := by module
    have hsub : (2 : ℝ) • H₁ - (2 : ℝ) • H₂ = (2 : ℝ) • (H₁ - H₂) := by module
    rw [hhalf₁, hhalf₂, hsub, inner_smul_right] at hpos; linarith

/-- **Strong True-Stress–True-Strain monotonicity (`TSTS-M⁺⁺`)** (`Leblond.tex` L563, L3724):
`sigmaHat` is differentiable everywhere on `Sym(3)` (`= {log V : V ∈ Sym⁺⁺(3)}`) and
`sym (D_{log V} sigmaHat(log V)) ∈ Sym⁺⁺_4(6)`. -/
def IsTSTSMPlusPlus
    (sigmaHat : Matrix.SymmFrobenius (Fin 3) → Matrix.SymmFrobenius (Fin 3)) : Prop :=
  Matrix.IsStronglyMatrixMonotoneOn sigmaHat Set.univ

theorem isTSTSMPlusPlus_def
    (sigmaHat : Matrix.SymmFrobenius (Fin 3) → Matrix.SymmFrobenius (Fin 3)) :
    IsTSTSMPlusPlus sigmaHat = Matrix.IsStronglyMatrixMonotoneOn sigmaHat Set.univ := by rfl

theorem isTSTSMPlusPlus_iff
    {sigmaHat : Matrix.SymmFrobenius (Fin 3) → Matrix.SymmFrobenius (Fin 3)} :
    IsTSTSMPlusPlus sigmaHat ↔
      (∀ H : Matrix.SymmFrobenius (Fin 3), DifferentiableAt ℝ sigmaHat H) ∧
      ∀ H X : Matrix.SymmFrobenius (Fin 3), X ≠ 0 →
        0 < ⟪ContinuousLinearMap.symPart (fderiv ℝ sigmaHat H) X, X⟫_ℝ := by
  rw [isTSTSMPlusPlus_def, Matrix.isStronglyMatrixMonotoneOn_iff]
  have hmem : ∀ H : Matrix.SymmFrobenius (Fin 3), H ∈ Matrix.spectralDomain (Fin 3) Set.univ :=
    fun _ ↦ Set.subset_univ _
  constructor
  · rintro ⟨hd, hp⟩
    refine ⟨fun H ↦ hd H (hmem H), fun H X hX ↦ ?_⟩
    rw [ContinuousLinearMap.inner_symPart_self (fderiv ℝ sigmaHat H) X]
    exact hp H (hmem H) X hX
  · rintro ⟨hd, hp⟩
    refine ⟨fun H _ ↦ hd H, fun H _ X hX ↦ ?_⟩
    rw [← ContinuousLinearMap.inner_symPart_self (fderiv ℝ sigmaHat H) X]
    exact hp H X hX

/-- Equivalence of `TSTS-M⁺⁺` with respect to `log V` and with respect to `log B = 2 log V`
(`Leblond.tex` L640, L3727, L3735). -/
theorem isTSTSMPlusPlus_iff_logB
    {sigmaHat : Matrix.SymmFrobenius (Fin 3) → Matrix.SymmFrobenius (Fin 3)} :
    IsTSTSMPlusPlus sigmaHat ↔
      IsTSTSMPlusPlus (fun LB ↦ sigmaHat ((1 / 2 : ℝ) • LB)) := by
  rw [isTSTSMPlusPlus_iff, isTSTSMPlusPlus_iff]
  let halfCLM : Matrix.SymmFrobenius (Fin 3) →L[ℝ] Matrix.SymmFrobenius (Fin 3) :=
    (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Matrix.SymmFrobenius (Fin 3))
  let twoCLM : Matrix.SymmFrobenius (Fin 3) →L[ℝ] Matrix.SymmFrobenius (Fin 3) :=
    (2 : ℝ) • ContinuousLinearMap.id ℝ (Matrix.SymmFrobenius (Fin 3))
  constructor
  · rintro ⟨hdiff, hpos⟩
    refine ⟨fun LB ↦ (hdiff ((1 / 2 : ℝ) • LB)).comp LB halfCLM.differentiableAt, fun LB X hX ↦ ?_⟩
    have hfderiv : fderiv ℝ (fun Y ↦ sigmaHat ((1 / 2 : ℝ) • Y)) LB =
        (fderiv ℝ sigmaHat ((1 / 2 : ℝ) • LB)).comp halfCLM :=
      ((hdiff ((1 / 2 : ℝ) • LB)).hasFDerivAt.comp LB halfCLM.hasFDerivAt).fderiv
    rw [ContinuousLinearMap.inner_symPart_self, hfderiv, ContinuousLinearMap.comp_apply]
    change 0 < ⟪fderiv ℝ sigmaHat ((1 / 2 : ℝ) • LB) ((1 / 2 : ℝ) • X), X⟫_ℝ
    have hX2 : (1 / 2 : ℝ) • X ≠ 0 := smul_ne_zero (by norm_num) hX
    have hp := hpos ((1 / 2 : ℝ) • LB) ((1 / 2 : ℝ) • X) hX2
    rw [ContinuousLinearMap.inner_symPart_self] at hp
    have h2X : X = (2 : ℝ) • ((1 / 2 : ℝ) • X) := by module
    nth_rw 2 [h2X]
    rw [inner_smul_right]; linarith
  · rintro ⟨hdiff, hpos⟩
    have hsigma : sigmaHat = fun H ↦ (fun LB ↦ sigmaHat ((1 / 2 : ℝ) • LB)) ((2 : ℝ) • H) := by
      ext1 H; congr 1; module
    refine ⟨fun H ↦ ?_, fun H X hX ↦ ?_⟩
    · rw [hsigma]; exact (hdiff ((2 : ℝ) • H)).comp H twoCLM.differentiableAt
    · have hfderiv : fderiv ℝ sigmaHat H =
          (fderiv ℝ (fun LB ↦ sigmaHat ((1 / 2 : ℝ) • LB)) ((2 : ℝ) • H)).comp twoCLM := by
        nth_rw 1 [hsigma]
        exact ((hdiff ((2 : ℝ) • H)).hasFDerivAt.comp H twoCLM.hasFDerivAt).fderiv
      rw [ContinuousLinearMap.inner_symPart_self, hfderiv, ContinuousLinearMap.comp_apply]
      change 0 < ⟪fderiv ℝ (fun LB ↦ sigmaHat ((1 / 2 : ℝ) • LB)) ((2 : ℝ) • H) ((2 : ℝ) • X),
        X⟫_ℝ
      have h2X : (2 : ℝ) • X ≠ 0 := smul_ne_zero (by norm_num) hX
      have hp := hpos ((2 : ℝ) • H) ((2 : ℝ) • X) h2X
      rw [ContinuousLinearMap.inner_symPart_self] at hp
      have hX_eq : X = (1 / 2 : ℝ) • ((2 : ℝ) • X) := by module
      nth_rw 2 [hX_eq]
      rw [inner_smul_right]; linarith

/-- **Remark `\ref{remA5}`** (`Leblond.tex` L639–641, L3708–3714): for an `S₃`-equivariant `C¹`
principal logarithmic stress map `sigmaHatVec : (Fin 3 → ℝ) → (Fin 3 → ℝ)`, `TSTS-M⁺⁺` of its
spectral lift holds if and only if `sigmaHatVec` is strongly vector-monotone on `ℝ³`. -/
theorem isTSTSMPlusPlus_spectralLiftSymm_iff
    {sigmaHatVec : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (heq : Matrix.IsPermEquivariantOn sigmaHatVec Set.univ)
    (hc1 : ContDiffOn ℝ 1 sigmaHatVec Set.univ) :
    IsTSTSMPlusPlus (Matrix.spectralLiftSymm sigmaHatVec) ↔
      Matrix.IsStronglyVectorMonotoneOn sigmaHatVec Set.univ := by
  rw [isTSTSMPlusPlus_def]
  have hc1' : ContDiffOn ℝ 1 sigmaHatVec {x : Fin 3 → ℝ | ∀ i, x i ∈ (Set.univ : Set ℝ)} := by
    simpa using hc1
  exact Matrix.isStronglyMatrixMonotoneOn_spectralLiftSymm_iff isOpen_univ convex_univ heq hc1'

/-- Matrix `PosDef` form of `IsStronglyVectorMonotoneOn sigmaHatVec Set.univ`:
`sym (D sigmaHatVec(z)) ∈ Sym⁺⁺(3)` for all `z ∈ ℝ³` (`\eqref{eqleblond03}`, Remark `\ref{remA5}`).
-/
theorem isStronglyVectorMonotoneOn_univ_iff_posDef_symPart
    {sigmaHatVec : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hdiff : ∀ z : Fin 3 → ℝ, DifferentiableAt ℝ sigmaHatVec z) :
    Matrix.IsStronglyVectorMonotoneOn sigmaHatVec Set.univ ↔
      ∀ z : Fin 3 → ℝ,
        (Matrix.infinitesimalStrain
          (Matrix.of fun i j ↦ fderiv ℝ sigmaHatVec z (Pi.single j 1) i)).PosDef := by
  rw [Matrix.isStronglyVectorMonotoneOn_iff]
  simp only [Set.mem_univ, forall_const]
  have hskew_eq : ∀ (Jmat : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ),
      v ⬝ᵥ (Matrix.infinitesimalStrain Jmat *ᵥ v) = v ⬝ᵥ (Jmat *ᵥ v) := fun Jmat v ↦ by
    simp only [dotProduct, mulVec, Matrix.infinitesimalStrain_apply, Fin.sum_univ_three]; ring
  refine ⟨fun ⟨_, hpos⟩ z ↦ ?_, fun hpd ↦ ⟨hdiff, fun z v hv ↦ ?_⟩⟩
  · let Jmat : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ fderiv ℝ sigmaHatVec z (Pi.single j 1) i
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_infinitesimalStrain Jmat),
      fun v hv ↦ ?_⟩
    simp only [star_trivial]
    rw [hskew_eq Jmat v]
    have hv_sum : v = ∑ j : Fin 3, v j • Pi.single j 1 := by
      ext k; simp [Pi.single_apply]
    have hf_eq : ∀ i, fderiv ℝ sigmaHatVec z v i = (Jmat *ᵥ v) i := fun i ↦ by
      nth_rw 1 [hv_sum]
      simp [Jmat, map_sum, map_smul, mulVec, dotProduct, mul_comm]
    simpa only [dotProduct, mul_comm (v _), hf_eq] using hpos z v hv
  · let Jmat : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ fderiv ℝ sigmaHatVec z (Pi.single j 1) i
    have hsym := Matrix.posDef_iff_dotProduct_mulVec.mp (hpd z) |>.2 hv
    simp only [star_trivial] at hsym
    rw [hskew_eq Jmat v] at hsym
    have hv_sum : v = ∑ j : Fin 3, v j • Pi.single j 1 := by
      ext k; simp [Pi.single_apply]
    have hf_eq : ∀ i, fderiv ℝ sigmaHatVec z v i = (Jmat *ᵥ v) i := fun i ↦ by
      nth_rw 1 [hv_sum]
      simp [Jmat, map_sum, map_smul, mulVec, dotProduct, mul_comm]
    simpa only [dotProduct, mul_comm (v _), ← hf_eq] using hsym

/-- **Remark `\ref{remarkmon}` (`TSTS-M⁺⁺ ⟹ TSTS-M⁺`)** (`Leblond.tex` L3732–3763): strong
monotonicity of `\widehat\sigma` implies strict monotonicity `TSTS-M⁺`. -/
theorem IsTSTSMPlusPlus.isTSTSMPlus
    {sigmaHat : Matrix.SymmFrobenius (Fin 3) → Matrix.SymmFrobenius (Fin 3)}
    (h : IsTSTSMPlusPlus sigmaHat) : IsTSTSMPlus sigmaHat := by
  rw [isTSTSMPlusPlus_def] at h
  rw [isTSTSMPlus_iff_forall_symm]
  intro H₁ H₂ hne
  exact h.pos_inner_sub convex_univ (Set.subset_univ _) (Set.subset_univ _) hne

/-- `TSTS-M⁺ ⟹ TSTS-M` (`Leblond.tex` L3762). -/
theorem IsTSTSMPlus.isTSTSM
    {sigmaHat : Matrix.SymmFrobenius (Fin 3) → Matrix.SymmFrobenius (Fin 3)}
    (h : IsTSTSMPlus sigmaHat) : IsTSTSM sigmaHat := by
  rw [isTSTSMPlus_def] at h
  rw [isTSTSM_def]
  exact fun _ _ hV₁ hV₂ hne ↦ (h hV₁ hV₂ hne).le

/-- **Baker–Ericksen inequalities (`BE⁺`)** (`Leblond.tex` L2232, L2258):
`(σ_i(λ) - σ_j(λ)) * (λ_i - λ_j) > 0` for all positive principal stretches `λ_k > 0` with
`λ_i ≠ λ_j`. -/
def SatisfiesBakerEricksen (sigmaPrincipal : (Fin 3 → ℝ) → (Fin 3 → ℝ)) : Prop :=
  ∀ ⦃lam : Fin 3 → ℝ⦄, (∀ k, 0 < lam k) → ∀ ⦃i j : Fin 3⦄, lam i ≠ lam j →
    0 < (sigmaPrincipal lam i - sigmaPrincipal lam j) * (lam i - lam j)

theorem satisfiesBakerEricksen_def (sigmaPrincipal : (Fin 3 → ℝ) → (Fin 3 → ℝ)) :
    SatisfiesBakerEricksen sigmaPrincipal =
      ∀ ⦃lam : Fin 3 → ℝ⦄, (∀ k, 0 < lam k) → ∀ ⦃i j : Fin 3⦄, lam i ≠ lam j →
        0 < (sigmaPrincipal lam i - sigmaPrincipal lam j) * (lam i - lam j) := by rfl

/-- **Proposition `\ref{prop3.7}` (`TSTS-M⁺ ⟹ BE⁺`)** (`Leblond.tex` L2255–2301): strict
Hilbert-monotonicity `TSTS-M⁺` of an isotropic logarithmic stress response implies the
Baker–Ericksen inequalities `BE⁺`. -/
theorem IsTSTSMPlus.satisfiesBakerEricksen
    {sigmaHatVec : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (heq : Matrix.IsPermEquivariantOn sigmaHatVec Set.univ)
    (hmono : IsTSTSMPlus (Matrix.spectralLiftSymm sigmaHatVec)) :
    SatisfiesBakerEricksen (fun lam ↦ sigmaHatVec (fun k ↦ Real.log (lam k))) := by
  have hmat : Matrix.IsStrictlyMatrixMonotoneOn (Matrix.spectralLift sigmaHatVec) Set.univ := by
    intro A B hA hB _ _ hne
    let As := Matrix.SymmFrobenius.ofIsSymm A hA
    let Bs := Matrix.SymmFrobenius.ofIsSymm B hB
    have hAB_ne : As ≠ Bs := fun h ↦ hne (congrArg Matrix.SymmFrobenius.toMatrix h)
    have hpos := isTSTSMPlus_iff_forall_symm.mp hmono hAB_ne
    have hsymm : (Matrix.spectralLift sigmaHatVec A - Matrix.spectralLift sigmaHatVec B).IsSymm :=
      (Matrix.isSymm_spectralLift sigmaHatVec A).sub (Matrix.isSymm_spectralLift sigmaHatVec B)
    rw [Matrix.SymmFrobenius.inner_eq_trace_mul, map_sub, map_sub,
      Matrix.toMatrix_spectralLiftSymm, Matrix.toMatrix_spectralLiftSymm,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.SymmFrobenius.toMatrix_ofIsSymm] at hpos
    rwa [hsymm.eq]
  have hvec : Matrix.IsStrictlyVectorMonotoneOn sigmaHatVec Set.univ :=
    (Matrix.isStrictlyMatrixMonotoneOn_spectralLift_iff heq).mp hmat
  rw [satisfiesBakerEricksen_def]
  intro lam hlam i j hij
  let z : Fin 3 → ℝ := fun k ↦ Real.log (lam k)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hz_lt : z i < z j := Real.log_lt_log (hlam i) hlt
    have hpair := hvec.pair_order_of_permEquivariant heq (fun _ ↦ Set.mem_univ _) hz_lt.ne
    have hsig_lt : sigmaHatVec z i < sigmaHatVec z j := by nlinarith
    exact mul_pos_of_neg_of_neg (sub_neg.mpr hsig_lt) (sub_neg.mpr hlt)
  · have hz_gt : z j < z i := Real.log_lt_log (hlam j) hgt
    have hpair := hvec.pair_order_of_permEquivariant heq (fun _ ↦ Set.mem_univ _) hz_gt.ne'
    have hsig_gt : sigmaHatVec z j < sigmaHatVec z i := by nlinarith
    exact mul_pos (sub_pos.mpr hsig_gt) (sub_pos.mpr hgt)

/-- Strong monotonicity `TSTS-M⁺⁺` implies Baker–Ericksen `BE⁺` (`\eqref{eqproof001}`, L3547–3559).
-/
theorem IsTSTSMPlusPlus.satisfiesBakerEricksen
    {sigmaHatVec : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (heq : Matrix.IsPermEquivariantOn sigmaHatVec Set.univ)
    (hstrong : IsTSTSMPlusPlus (Matrix.spectralLiftSymm sigmaHatVec)) :
    SatisfiesBakerEricksen (fun lam ↦ sigmaHatVec (fun k ↦ Real.log (lam k))) :=
  hstrong.isTSTSMPlus.satisfiesBakerEricksen heq

/-- **Corotational Stability Postulate (`CSP`)** (`Leblond.tex` `\eqref{eqCPSdef}`, `\eqref{eq4.1}`,
L620): for every differentiable motion `F : ℝ → Matrix (Fin 3) (Fin 3) ℝ` at time `t` with
`0 < (F t).det` and nonzero spatial stretching `D = sym(F'(t) F(t)⁻¹) ≠ 0`, the Zaremba–Jaumann
rate of the Cauchy stress `σ(s) = cauchyFromPK2 (F s) (S₂ (greenStVenant (F s)))` satisfies
`⟪D^{ZJ}/Dt[σ], D⟫_ℝ > 0`. -/
def SatisfiesCSP (S₂ : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ (F : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ),
    DifferentiableAt ℝ F t → 0 < (F t).det →
    strainRate (velocityGrad (F t) (deriv F t)) ≠ 0 →
    let σ : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
      fun s ↦ cauchyFromPK2 (F s) (S₂ (Matrix.greenStVenant (F s)))
    let L := velocityGrad (F t) (deriv F t)
    0 < ⟪zarembaJaumannRate (σ t) (deriv σ t) (vorticity L), strainRate L⟫_ℝ

theorem satisfiesCSP_def (S₂ : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :
    SatisfiesCSP S₂ = ∀ (F : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ),
      DifferentiableAt ℝ F t → 0 < (F t).det →
      strainRate (velocityGrad (F t) (deriv F t)) ≠ 0 →
      let σ : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
        fun s ↦ cauchyFromPK2 (F s) (S₂ (Matrix.greenStVenant (F s)))
      let L := velocityGrad (F t) (deriv F t)
      0 < ⟪zarembaJaumannRate (σ t) (deriv σ t) (vorticity L), strainRate L⟫_ℝ := by rfl

/-- **Hill's Kirchhoff Corotational Stability Condition** (`Leblond.tex` `\eqref{eq2}`, L3791):
for every differentiable motion `F : ℝ → Matrix (Fin 3) (Fin 3) ℝ` at time `t` with `0 < (F t).det`
and `D = sym(F'(t) F(t)⁻¹) ≠ 0`, the Zaremba–Jaumann rate of the Kirchhoff stress
`τ(s) = kirchhoffFromPK2 (F s) (S₂ (greenStVenant (F s)))` satisfies `⟪D^{ZJ}/Dt[τ], D⟫_ℝ > 0`. -/
def SatisfiesKirchhoffCSP (S₂ : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ (F : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ),
    DifferentiableAt ℝ F t → 0 < (F t).det →
    strainRate (velocityGrad (F t) (deriv F t)) ≠ 0 →
    let τ : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
      fun s ↦ kirchhoffFromPK2 (F s) (S₂ (Matrix.greenStVenant (F s)))
    let L := velocityGrad (F t) (deriv F t)
    0 < ⟪zarembaJaumannRate (τ t) (deriv τ t) (vorticity L), strainRate L⟫_ℝ

theorem satisfiesKirchhoffCSP_def (S₂ : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :
    SatisfiesKirchhoffCSP S₂ = ∀ (F : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ),
      DifferentiableAt ℝ F t → 0 < (F t).det →
      strainRate (velocityGrad (F t) (deriv F t)) ≠ 0 →
      let τ : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
        fun s ↦ kirchhoffFromPK2 (F s) (S₂ (Matrix.greenStVenant (F s)))
      let L := velocityGrad (F t) (deriv F t)
      0 < ⟪zarembaJaumannRate (τ t) (deriv τ t) (vorticity L), strainRate L⟫_ℝ := by rfl

end Papers.arxiv_2409_01811
