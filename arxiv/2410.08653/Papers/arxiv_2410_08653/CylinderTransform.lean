module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adan Moran-MacDonald, Manfredi Maggiore,
   Xingbo Wang, "From gymnastics to virtual nonholonomic constraints: energy injection,
   dissipation, and regulation for the acrobot", arXiv:2410.08653 (v1),
   https://arxiv.org/abs/2410.08653, DOI: https://doi.org/10.1109/TCST.2023.3294065. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Data.EReal.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Papers.arxiv_2410_08653.Defs
public import Papers.arxiv_2410_08653.ConstrainedDynamics

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Cylindrical Coordinate Transformations and Transformed Constrained Flow

Formalizes cylindrical coordinate open intervals and domains (`openRadialInterval`,
`cylinderSet`), transformed acrobot constrained dynamics (`TransformsConstrainedDynamics`,
`transformsConstrainedDynamics_of_symm_lift`, `transformsConstrainedDynamics_periodic`), local
Euclidean chart lifts (`exists_local_euclidean_lift`), smoothness (`contDiffOn_transformedField`),
and trajectory correspondence (`acrobotSol_eq_of_transformed_sol`) for Section 7.1 of
Moran-MacDonald, Maggiore, and Wang (`arXiv:2410.08653v1`). All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2410_08653

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Manifold NNReal Topology

local instance instCTTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Open Radial Intervals, Cylinders, and Transformed Constrained Dynamics -/

/-- Open real interval $]\underline{r}, \overline{r}[ \subseteq \mathbb{R}$ with extended-real
endpoints $\underline{r}, \overline{r} \in [-\infty, +\infty]$. -/
def openRadialInterval (rLow rHigh : EReal) : Set ℝ :=
  {r : ℝ | rLow < (r : EReal) ∧ (r : EReal) < rHigh}

theorem openRadialInterval_def (rLow rHigh : EReal) :
    openRadialInterval rLow rHigh = {r : ℝ | rLow < (r : EReal) ∧ (r : EReal) < rHigh} := by
  rfl

@[simp]
theorem mem_openRadialInterval_iff {rLow rHigh : EReal} {r : ℝ} :
    r ∈ openRadialInterval rLow rHigh ↔ rLow < (r : EReal) ∧ (r : EReal) < rHigh := by
  rfl

@[simp]
theorem openRadialInterval_coe_coe (a b : ℝ) :
    openRadialInterval (a : EReal) (b : EReal) = Ioo a b := by
  ext r; simp [openRadialInterval_def]

@[simp]
theorem openRadialInterval_coe_top (a : ℝ) :
    openRadialInterval (a : EReal) ⊤ = Ioi a := by
  ext r; simp [openRadialInterval_def, EReal.coe_lt_top]

theorem isOpen_openRadialInterval (rLow rHigh : EReal) :
    IsOpen (openRadialInterval rLow rHigh) := by
  have hL : IsOpen {r : ℝ | rLow < (r : EReal)} := by
    induction rLow using EReal.rec with
    | bot => convert isOpen_univ using 1; ext r; simp [EReal.bot_lt_coe]
    | coe a => convert isOpen_Ioi (a := a) using 1; ext r; simp
    | top => convert isOpen_empty using 1; ext r; simp
  have hR : IsOpen {r : ℝ | (r : EReal) < rHigh} := by
    induction rHigh using EReal.rec with
    | bot => convert isOpen_empty using 1; ext r; simp
    | coe b => convert isOpen_Iio (a := b) using 1; ext r; simp
    | top => convert isOpen_univ using 1; ext r; simp [EReal.coe_lt_top]
  exact hL.inter hR

theorem ordConnected_openRadialInterval (rLow rHigh : EReal) :
    (openRadialInterval rLow rHigh).OrdConnected :=
  ⟨fun _ ha _ hb _ hc ↦
    ⟨lt_of_lt_of_le ha.1 (EReal.coe_le_coe_iff.mpr hc.1),
      lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hc.2) hb.2⟩⟩

/-- Open cylinder $\mathcal{V} = ]\underline{r}, \overline{r}[ \times \mathbb{S}^1$ in
$\mathbb{R} \times \mathbb{S}^1$. -/
def cylinderSet (rLow rHigh : EReal) :
    TopologicalSpace.Opens (ℝ × AddCircle (2 * Real.pi)) where
  carrier := openRadialInterval rLow rHigh ×ˢ univ
  is_open' := (isOpen_openRadialInterval rLow rHigh).prod isOpen_univ

theorem cylinderSet_def (rLow rHigh : EReal) :
    (cylinderSet rLow rHigh : Set (ℝ × AddCircle (2 * Real.pi))) =
      openRadialInterval rLow rHigh ×ˢ univ := by
  rfl

@[simp]
theorem mem_cylinderSet_iff {rLow rHigh : EReal} {v : ℝ × AddCircle (2 * Real.pi)} :
    v ∈ cylinderSet rLow rHigh ↔ v.1 ∈ openRadialInterval rLow rHigh := by
  change v ∈ openRadialInterval rLow rHigh ×ˢ univ ↔ _; simp

@[simp]
theorem coe_cylinderSet_coe_coe (a b : ℝ) :
    (cylinderSet (a : EReal) (b : EReal) : Set (ℝ × AddCircle (2 * Real.pi))) =
      Ioo a b ×ˢ univ := by
  simp [cylinderSet_def]

@[simp]
theorem coe_cylinderSet_coe_top (a : ℝ) :
    (cylinderSet (a : EReal) ⊤ : Set (ℝ × AddCircle (2 * Real.pi))) =
      Ioi a ×ˢ univ := by
  simp [cylinderSet_def]

/-- Covering projection $\mathbb{R} \times \mathbb{R} \to \mathbb{R} \times \mathbb{S}^1$ onto
cylindrical coordinates $(r, \theta)$. -/
noncomputable def liftToCylinder (y : ℝ × ℝ) : ℝ × AddCircle (2 * Real.pi) :=
  (y.1, (y.2 : AddCircle (2 * Real.pi)))

theorem liftToCylinder_def :
    liftToCylinder = fun y : ℝ × ℝ ↦ (y.1, (y.2 : AddCircle (2 * Real.pi))) := by
  rfl

@[simp]
theorem liftToCylinder_apply (y : ℝ × ℝ) :
    liftToCylinder y = (y.1, (y.2 : AddCircle (2 * Real.pi))) := by
  rfl

@[continuity, fun_prop]
theorem continuous_liftToCylinder : Continuous liftToCylinder :=
  continuous_fst.prodMk (Real.Angle.continuous_coe.comp continuous_snd)

/-- Reduced constrained vector field on `TorsoPhase = AddCircle (2 * Real.pi) × ℝ` induced by
`acrobotConstrainedFieldLift`. -/
noncomputable def acrobotConstrainedField (P : Acrobot) (qBar I : ℝ) (x : TorsoPhase) : ℝ × ℝ :=
  acrobotConstrainedFieldLift P qBar I (angleToReal x.1, x.2)

theorem acrobotConstrainedField_def :
    acrobotConstrainedField = fun P qBar I x ↦
      acrobotConstrainedFieldLift P qBar I (angleToReal x.1, x.2) := by
  rfl

@[simp]
theorem acrobotConstrainedField_apply (P : Acrobot) (qBar I : ℝ) (x : TorsoPhase) :
    acrobotConstrainedField P qBar I x =
      acrobotConstrainedFieldLift P qBar I (angleToReal x.1, x.2) := by
  rfl

theorem acrobotConstrainedField_liftToTorsoPhase (P : Acrobot) (qBar I : ℝ) (x : ℝ × ℝ) :
    acrobotConstrainedField P qBar I (liftToTorsoPhase x) =
      acrobotConstrainedFieldLift P qBar I x := by
  simp only [acrobotConstrainedField_apply, liftToTorsoPhase_apply]
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (coe_angleToReal (x.1 : _))
  have heq : (angleToReal (x.1 : AddCircle (2 * Real.pi)), x.2) =
      (x.1 + k * (2 * Real.pi), x.2) := by ext <;> [linarith; rfl]
  rw [heq, acrobotConstrainedFieldLift_periodic_int]

/-- A diffeomorphism $T : \mathcal{U} \to \mathcal{V} = ]\underline{r}, \overline{r}[ \times
\mathbb{S}^1$ transforms the acrobot constrained dynamics (`eqn:acrobot-constrained-dynamics`)
into $\dot{r} = f_r(r, \theta, I)$, $\dot{\theta} = f_\theta(r, \theta, I)$
(`eq:r_theta_system`). -/
def TransformsConstrainedDynamics (P : Acrobot) (qBar : ℝ)
    (U : TopologicalSpace.Opens TorsoPhase) (rLow rHigh : EReal) {n : ℕ∞ω}
    (T : U ≃ₘ^n⟮𝓘(ℝ).prod 𝓘(ℝ), 𝓘(ℝ).prod 𝓘(ℝ)⟯ cylinderSet rLow rHigh)
    (f_r f_θ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (u : U) (θ I : ℝ), (θ : AddCircle (2 * Real.pi)) = (T u).1.2 →
    (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) T u
      (acrobotConstrainedField P qBar I u.1) : ℝ × ℝ) =
      (f_r (T u).1.1 θ I, f_θ (T u).1.1 θ I)

theorem transformsConstrainedDynamics_def (P : Acrobot) (qBar : ℝ)
    (U : TopologicalSpace.Opens TorsoPhase) (rLow rHigh : EReal) {n : ℕ∞ω}
    (T : U ≃ₘ^n⟮𝓘(ℝ).prod 𝓘(ℝ), 𝓘(ℝ).prod 𝓘(ℝ)⟯ cylinderSet rLow rHigh)
    (f_r f_θ : ℝ → ℝ → ℝ → ℝ) :
    TransformsConstrainedDynamics P qBar U rLow rHigh T f_r f_θ =
      ∀ (u : U) (θ I : ℝ), (θ : AddCircle (2 * Real.pi)) = (T u).1.2 →
        (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) T u
          (acrobotConstrainedField P qBar I u.1) : ℝ × ℝ) =
          (f_r (T u).1.1 θ I, f_θ (T u).1.1 θ I) := by
  rfl

@[simp]
theorem transformsConstrainedDynamics_iff {P : Acrobot} {qBar : ℝ}
    {U : TopologicalSpace.Opens TorsoPhase} {rLow rHigh : EReal} {n : ℕ∞ω}
    {T : U ≃ₘ^n⟮𝓘(ℝ).prod 𝓘(ℝ), 𝓘(ℝ).prod 𝓘(ℝ)⟯ cylinderSet rLow rHigh}
    {f_r f_θ : ℝ → ℝ → ℝ → ℝ} :
    TransformsConstrainedDynamics P qBar U rLow rHigh T f_r f_θ ↔
      ∀ (u : U) (θ I : ℝ), (θ : AddCircle (2 * Real.pi)) = (T u).1.2 →
        (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) T u
          (acrobotConstrainedField P qBar I u.1) : ℝ × ℝ) =
          (f_r (T u).1.1 θ I, f_θ (T u).1.1 θ I) := by
  rfl

theorem contMDiff_liftToTorsoPhase {m : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) m liftToTorsoPhase := by
  rw [liftToTorsoPhase_def]
  exact ((AddCircle.contMDiff_coe (2 * Real.pi) m).comp
    (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contMDiff).prodMk
    (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contMDiff

theorem contMDiff_liftToCylinder {m : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) m liftToCylinder := by
  rw [liftToCylinder_def]
  exact (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contMDiff.prodMk
    ((AddCircle.contMDiff_coe (2 * Real.pi) m).comp
      (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contMDiff)

theorem hasMFDerivAt_liftToTorsoPhase (x : ℝ × ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) liftToTorsoPhase x
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) := by
  rw [liftToTorsoPhase_def]
  have h1 := ((AddCircle.hasMFDerivAt_coe (2 * Real.pi) x.1).comp x
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasMFDerivAt).congr_mfderiv (ContinuousLinearMap.id_comp _)
  exact (h1.prodMk (ContinuousLinearMap.snd ℝ ℝ ℝ).hasMFDerivAt).congr_mfderiv (by ext v <;> rfl)

theorem hasMFDerivAt_liftToCylinder (y : ℝ × ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) liftToCylinder y
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) := by
  rw [liftToCylinder_def]
  have h2 := ((AddCircle.hasMFDerivAt_coe (2 * Real.pi) y.2).comp y
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasMFDerivAt).congr_mfderiv (ContinuousLinearMap.id_comp _)
  exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasMFDerivAt.prodMk h2).congr_mfderiv (by ext v <;> rfl)

private theorem hasMFDerivAt_subtypeVal_opens
    {M : Type*} [TopologicalSpace M] [ChartedSpace (ModelProd ℝ ℝ) M]
    {V : TopologicalSpace.Opens M} (x : V) :
    HasMFDerivAt (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) (Subtype.val : V → M) x
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ).prod 𝓘(ℝ)) x).toContinuousLinearMap := by
  rw [← TauCeti.Manifold.mfderiv_subtype_val]
  exact (contMDiff_subtype_val.mdifferentiableAt one_ne_zero).hasMFDerivAt

/-- Verify `TransformsConstrainedDynamics` from a Euclidean lift $\Psi : \mathbb{R} \times
\mathbb{R} \to \mathbb{R} \times \mathbb{R}$ of $T^{-1}$ without chart calculations. -/
theorem transformsConstrainedDynamics_of_symm_lift (P : Acrobot) (qBar : ℝ)
    (U : TopologicalSpace.Opens TorsoPhase) (rLow rHigh : EReal) {n : ℕ∞ω} (hn : 1 ≤ n)
    (T : U ≃ₘ^n⟮𝓘(ℝ).prod 𝓘(ℝ), 𝓘(ℝ).prod 𝓘(ℝ)⟯ cylinderSet rLow rHigh)
    (f_r f_θ : ℝ → ℝ → ℝ → ℝ) (Ψ : ℝ × ℝ → ℝ × ℝ)
    (hΨ_lift : ∀ r (hr : r ∈ openRadialInterval rLow rHigh) (θ : ℝ),
      liftToTorsoPhase (Ψ (r, θ)) =
        (T.symm ⟨(r, (θ : AddCircle (2 * Real.pi))), mem_cylinderSet_iff.mpr hr⟩).1)
    (hΨ_diff : ∀ r ∈ openRadialInterval rLow rHigh, ∀ θ : ℝ, DifferentiableAt ℝ Ψ (r, θ))
    (hΨ_field : ∀ r ∈ openRadialInterval rLow rHigh, ∀ θ I : ℝ,
      fderiv ℝ Ψ (r, θ) (f_r r θ I, f_θ r θ I) =
        acrobotConstrainedFieldLift P qBar I (Ψ (r, θ))) :
    TransformsConstrainedDynamics P qBar U rLow rHigh T f_r f_θ := by
  classical
  intro u θ I hθ
  set r := (T u).1.1
  have hr : r ∈ openRadialInterval rLow rHigh := mem_cylinderSet_iff.mp (T u).2
  have hv_eq : (⟨(r, (θ : AddCircle (2 * Real.pi))), mem_cylinderSet_iff.mpr hr⟩ :
      cylinderSet rLow rHigh) = T u := Subtype.ext (Prod.ext rfl hθ)
  let cylMap : ℝ × ℝ → cylinderSet rLow rHigh := fun y ↦
    if hy : y.1 ∈ openRadialInterval rLow rHigh then
      ⟨(y.1, (y.2 : AddCircle (2 * Real.pi))), mem_cylinderSet_iff.mpr hy⟩
    else T u
  have hcyl_nhds : Subtype.val ∘ cylMap =ᶠ[𝓝 (r, θ)] liftToCylinder := by
    filter_upwards [((isOpen_openRadialInterval rLow rHigh).prod isOpen_univ).mem_nhds
      ⟨hr, mem_univ θ⟩] with y hy
    change (cylMap y).1 = liftToCylinder y; dsimp only [cylMap]; rw [dite_eq_left hy.1]; rfl
  have hcyl_contMDiff : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) ∞ cylMap (r, θ) := by
    change ChartedSpace.LiftPropWithinAt (ContDiffWithinAtProp 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) ∞)
      cylMap univ (r, θ)
    rw [← ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff]
    exact contMDiff_liftToCylinder.contMDiffAt.congr_of_eventuallyEq hcyl_nhds
  have hcyl_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) cylMap (r, θ) :=
    hcyl_contMDiff.mdifferentiableAt (by simp)
  have hcyl_at : cylMap (r, θ) = T u := by dsimp only [cylMap]; rw [dite_eq_left hr]; exact hv_eq
  have hcyl_val_mf := (hasMFDerivAt_liftToCylinder (r, θ)).congr_of_eventuallyEq hcyl_nhds
  have hcyl_val_mf2 :=
    (hasMFDerivAt_subtypeVal_opens (cylMap (r, θ))).comp (r, θ) hcyl_mdiff.hasMFDerivAt
  have hcyl_mfderiv_apply : ∀ w : ℝ × ℝ,
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) cylMap (r, θ) w : ℝ × ℝ) = w := fun w ↦ by
    have huniq := DFunLike.congr_fun (hcyl_val_mf2.mfderiv.symm.trans hcyl_val_mf.mfderiv) w
    change TauCeti.Manifold.tangentSpaceOpenEquiv (cylMap (r, θ))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) cylMap (r, θ) w) = w at huniq
    rwa [TauCeti.Manifold.tangentSpaceOpenEquiv_apply] at huniq
  have hlhs_nhds : (Subtype.val ∘ T.symm ∘ cylMap) =ᶠ[𝓝 (r, θ)] (liftToTorsoPhase ∘ Ψ) := by
    filter_upwards [((isOpen_openRadialInterval rLow rHigh).prod isOpen_univ).mem_nhds
      ⟨hr, mem_univ θ⟩] with y hy
    change (T.symm (cylMap y)).1 = liftToTorsoPhase (Ψ y)
    dsimp only [cylMap]; rw [dite_eq_left hy.1, ← hΨ_lift y.1 hy.1 y.2]
  have hTsymm_mdiff : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) T.symm (T u) :=
    (T.symm.contMDiff.of_le hn).mdifferentiableAt one_ne_zero
  have hT_mdiff : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) T u :=
    (T.contMDiff.of_le hn).mdifferentiableAt one_ne_zero
  have hlhs_mf : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) (Subtype.val ∘ T.symm ∘ cylMap)
      (r, θ) (fderiv ℝ Ψ (r, θ)) :=
    (((hasMFDerivAt_liftToTorsoPhase (Ψ (r, θ))).comp (r, θ)
      (hΨ_diff r hr θ).hasFDerivAt.hasMFDerivAt).congr_mfderiv
      (ContinuousLinearMap.id_comp _)).congr_of_eventuallyEq hlhs_nhds
  have hrhs_mf :=
    ((hasMFDerivAt_subtypeVal_opens (T.symm (cylMap (r, θ)))).comp (cylMap (r, θ))
      ((hcyl_at ▸ hTsymm_mdiff).hasMFDerivAt)).comp (r, θ) hcyl_mdiff.hasMFDerivAt
  let w : ℝ × ℝ := (f_r r θ I, f_θ r θ I)
  have hw_eq := DFunLike.congr_fun (hrhs_mf.mfderiv.symm.trans hlhs_mf.mfderiv) w
  change TauCeti.Manifold.tangentSpaceOpenEquiv (T.symm (cylMap (r, θ)))
    (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) T.symm (cylMap (r, θ))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) cylMap (r, θ) w)) = fderiv ℝ Ψ (r, θ) w at hw_eq
  rw [TauCeti.Manifold.tangentSpaceOpenEquiv_apply] at hw_eq
  have hw_symm : (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) T.symm (T u) w : ℝ × ℝ) =
      acrobotConstrainedField P qBar I u.1 := by
    have hsubst : ∀ (v' : cylinderSet rLow rHigh) (z : ℝ × ℝ), v' = T u → z = w →
        (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) T.symm v' z : ℝ × ℝ) =
          (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) T.symm (T u) w : ℝ × ℝ) := by
      rintro _ _ rfl rfl; rfl
    rw [(hsubst (cylMap (r, θ)) _ hcyl_at (hcyl_mfderiv_apply w)).symm, hw_eq,
      hΨ_field r hr θ I, ← acrobotConstrainedField_liftToTorsoPhase, hΨ_lift r hr θ,
      hv_eq, T.symm_apply_apply]
  have hinv := mfderiv_comp (T u) (by rw [T.symm_apply_apply]; exact hT_mdiff) hTsymm_mdiff
  have hid : T ∘ T.symm = id := funext T.apply_symm_apply
  rw [hid, mfderiv_id, T.symm_apply_apply] at hinv
  have happ := (DFunLike.congr_fun hinv w).symm
  change (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) T u
    (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) T.symm (T u) w) : ℝ × ℝ) = w at happ
  exact hw_symm ▸ happ

/-- Under `TransformsConstrainedDynamics`, $f_r$ and $f_\theta$ are $2\pi$-periodic in $\theta$ on
`openRadialInterval rLow rHigh`. -/
theorem transformsConstrainedDynamics_periodic {P : Acrobot} {qBar : ℝ}
    {U : TopologicalSpace.Opens TorsoPhase} {rLow rHigh : EReal} {n : ℕ∞ω}
    {T : U ≃ₘ^n⟮𝓘(ℝ).prod 𝓘(ℝ), 𝓘(ℝ).prod 𝓘(ℝ)⟯ cylinderSet rLow rHigh}
    {f_r f_θ : ℝ → ℝ → ℝ → ℝ}
    (hT_dyn : TransformsConstrainedDynamics P qBar U rLow rHigh T f_r f_θ)
    {r : ℝ} (hr : r ∈ openRadialInterval rLow rHigh) (θ I : ℝ) :
    f_r r (θ + 2 * Real.pi) I = f_r r θ I ∧ f_θ r (θ + 2 * Real.pi) I = f_θ r θ I := by
  let v : cylinderSet rLow rHigh :=
    ⟨(r, (θ : AddCircle (2 * Real.pi))), mem_cylinderSet_iff.mpr hr⟩
  let u : U := T.symm v
  have hTu : T u = v := T.apply_symm_apply v
  have hθ1 : (θ : AddCircle (2 * Real.pi)) = (T u).1.2 := by rw [hTu]
  have hθ2 : ((θ + 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) = (T u).1.2 := by
    rw [AddCircle.coe_add, AddCircle.coe_period, add_zero, hθ1]
  have hr_eq : (T u).1.1 = r := by rw [hTu]
  have heq := (hT_dyn u (θ + 2 * Real.pi) I hθ2).symm.trans (hT_dyn u θ I hθ1)
  rw [hr_eq] at heq
  exact Prod.mk.inj heq

/-- Helper lemma: if $f_r(r', \theta, 0) = 0$ for all $r' \in ]\underline{r}, \overline{r}[$, then
$\partial_r (f_r(r', \theta, 0) / f_\theta(r', \theta, 0)) = 0$ on $]\underline{r}, \overline{r}[$
(`eq:lemma:assumptions:2`). -/
theorem deriv_div_zero_of_eq_zero {rLow rHigh : EReal} {f_r f_θ : ℝ → ℝ → ℝ → ℝ}
    (hf_r_zero : ∀ r ∈ openRadialInterval rLow rHigh, ∀ θ : ℝ, f_r r θ 0 = 0)
    {r : ℝ} (hr : r ∈ openRadialInterval rLow rHigh) (θ : ℝ) :
    deriv (fun r' ↦ f_r r' θ 0 / f_θ r' θ 0) r = 0 := by
  have hev : (fun r' ↦ f_r r' θ 0 / f_θ r' θ 0) =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) := by
    filter_upwards [(isOpen_openRadialInterval rLow rHigh).mem_nhds hr] with r' hr'
    simp [hf_r_zero r' hr' θ]
  rw [hev.deriv_eq, deriv_const]

/-! ### 2. Local Euclidean Chart Lifts, Joint Regularity, and Trajectory Equivalence -/

private theorem eq_zero_of_coe_addCircle_eq_zero_of_abs_lt {a : ℝ}
    (hcoe : (a : AddCircle (2 * Real.pi)) = 0) (habs : |a| < 2 * Real.pi) : a = 0 := by
  have h0 : (a : Real.Angle) = ((0 : ℝ) : Real.Angle) := by rw [Real.Angle.coe_zero]; exact hcoe
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp h0
  rw [sub_zero] at hk
  rw [hk, abs_mul, abs_of_pos Real.two_pi_pos] at habs
  have hlt := abs_lt.mp ((mul_lt_iff_lt_one_right Real.two_pi_pos).mp habs)
  have h1 : (-1 : ℤ) < k := by exact_mod_cast hlt.1
  have h2 : k < (1 : ℤ) := by exact_mod_cast hlt.2
  have hk0 : k = 0 := by omega
  simp [hk, hk0]

private theorem isOpen_extChartAt_addCircle_source (x₀ : AddCircle (2 * Real.pi)) :
    IsOpen (extChartAt 𝓘(ℝ) x₀).source := by
  rw [extChartAt_source]; exact (chartAt ℝ x₀).open_source

theorem hasMFDerivAt_extChartAt_addCircle (x₀ x : AddCircle (2 * Real.pi))
    (hx : x ∈ (extChartAt 𝓘(ℝ) x₀).source) :
    HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (extChartAt 𝓘(ℝ) x₀) x (ContinuousLinearMap.id ℝ ℝ) := by
  have hx_chart : x ∈ (chartAt ℝ x₀).source := by simpa [extChartAt_source] using hx
  have hmd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (extChartAt 𝓘(ℝ) x₀) x :=
    (contMDiffAt_extChartAt' (n := ∞) hx_chart).mdifferentiableAt (by simp)
  have hmf : mfderiv 𝓘(ℝ) 𝓘(ℝ) (chartAt ℝ x₀) x = ContinuousLinearMap.id ℝ ℝ :=
    AddCircle.mfderiv_of_coe_apply
      (fun y hy ↦ AddCircle.coe_apply_of_mem_atlas (chart_mem_atlas ℝ x₀) hy) hx_chart
  have h_eq : (extChartAt 𝓘(ℝ) x₀ : AddCircle (2 * Real.pi) → ℝ) = chartAt ℝ x₀ := by
    funext y; simp only [extChartAt_coe, Function.comp_apply]; rfl
  exact (h_eq ▸ hmf) ▸ hmd.hasMFDerivAt

theorem contDiff_acrobotConstrainedFieldLift_joint (P : Acrobot) (qBar : ℝ) :
    ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ ↦ acrobotConstrainedFieldLift P qBar p.2 p.1) := by
  have hq : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1) := contDiff_fst.comp contDiff_fst
  have hp : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ ↦ p.1.2) := contDiff_snd.comp contDiff_fst
  have hI : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ ↦ p.2) := contDiff_snd
  have hqa : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ ↦ acrobotConstraintF qBar p.2 p.1.2) := by
    simp only [acrobotConstraintF_apply]; exact contDiff_const.mul (hI.mul hp).arctan
  have hca := hqa.cos
  have hsua := ((contDiff_const (c := (2 : ℝ))).mul hq.sin).add ((hq.add hqa).sin)
  have hIp := (contDiff_const (c := (1 : ℝ))).add ((hI.pow 2).mul (hp.pow 2))
  have hnum1 := (hIp.mul hp).add
    ((((contDiff_const (c := P.m ^ 2 * P.g * P.l ^ 3 * qBar)).mul hI).mul hsua).mul
      ((contDiff_const (c := (1 : ℝ))).add hca))
  have hden1 := ((contDiff_const (c := P.m * P.l ^ 2)).mul hIp).mul
    ((contDiff_const (c := (3 : ℝ))).add ((contDiff_const (c := (2 : ℝ))).mul hca))
  have hden1_ne : ∀ p : (ℝ × ℝ) × ℝ,
      P.m * P.l ^ 2 * (1 + p.2 ^ 2 * p.1.2 ^ 2) *
        (3 + 2 * Real.cos (acrobotConstraintF qBar p.2 p.1.2)) ≠ 0 := fun p ↦ by
    have hm := P.hm; have hl := P.hl
    have hcos : 1 ≤ 3 + 2 * Real.cos (acrobotConstraintF qBar p.2 p.1.2) := by
      linarith [Real.neg_one_le_cos (acrobotConstraintF qBar p.2 p.1.2)]
    positivity
  simp only [acrobotConstrainedFieldLift_apply]
  exact (hnum1.div hden1 hden1_ne).prodMk ((contDiff_const (c := -P.m * P.g * P.l)).mul hsua)

theorem exists_local_euclidean_lift
    {U : TopologicalSpace.Opens TorsoPhase} {rLow rHigh : EReal} {n : ℕ∞ω} (hn : 1 ≤ n)
    (T : U ≃ₘ^n⟮𝓘(ℝ).prod 𝓘(ℝ), 𝓘(ℝ).prod 𝓘(ℝ)⟯ cylinderSet rLow rHigh)
    {r₀ : ℝ} (hr₀ : r₀ ∈ openRadialInterval rLow rHigh) (θ₀ : ℝ) :
    ∃ (W W' : Set (ℝ × ℝ)) (Ψ_loc Φ_loc : ℝ × ℝ → ℝ × ℝ)
      (hW_sub : W ⊆ openRadialInterval rLow rHigh ×ˢ univ),
      IsOpen W ∧ (r₀, θ₀) ∈ W ∧ IsOpen W' ∧ MapsTo Ψ_loc W W' ∧ MapsTo Φ_loc W' W ∧
      ContDiffOn ℝ n Ψ_loc W ∧ ContDiffOn ℝ n Φ_loc W' ∧
      (∀ y ∈ W, Φ_loc (Ψ_loc y) = y) ∧ (∀ x ∈ W', Ψ_loc (Φ_loc x) = x) ∧
      (∀ (y : ℝ × ℝ) (hy : y ∈ W),
        liftToTorsoPhase (Ψ_loc y) =
          (T.symm ⟨(y.1, (y.2 : AddCircle (2 * Real.pi))),
            mem_cylinderSet_iff.mpr (hW_sub hy).1⟩).1) ∧
      (∀ (y : ℝ × ℝ) (hy : y ∈ W) (w : ℝ × ℝ),
        fderiv ℝ Φ_loc (Ψ_loc y) w =
          (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) T
            (T.symm ⟨(y.1, (y.2 : AddCircle (2 * Real.pi))),
              mem_cylinderSet_iff.mpr (hW_sub hy).1⟩) w : ℝ × ℝ)) := by
  classical
  let v₀ : cylinderSet rLow rHigh :=
    ⟨(r₀, (θ₀ : AddCircle (2 * Real.pi))), mem_cylinderSet_iff.mpr hr₀⟩
  let u₀ : U := T.symm v₀
  have hTu₀ : T u₀ = v₀ := T.apply_symm_apply v₀
  let c₁ := extChartAt 𝓘(ℝ) u₀.1.1
  let c₂ := extChartAt 𝓘(ℝ) (θ₀ : AddCircle (2 * Real.pi))
  let shift : ℝ := θ₀ - c₂ (θ₀ : AddCircle (2 * Real.pi))
  let cylMap : ℝ × ℝ → cylinderSet rLow rHigh := fun y ↦
    if hy : y.1 ∈ openRadialInterval rLow rHigh then
      ⟨(y.1, (y.2 : AddCircle (2 * Real.pi))), mem_cylinderSet_iff.mpr hy⟩
    else v₀
  let symmTorso : ℝ × ℝ → TorsoPhase := fun y ↦ (T.symm (cylMap y)).1
  let Ψ_loc : ℝ × ℝ → ℝ × ℝ := fun y ↦
    (c₁ (symmTorso y).1 - (c₁ u₀.1.1 - angleToReal u₀.1.1), (symmTorso y).2)
  let uMap : ℝ × ℝ → U := fun x ↦
    if hx : liftToTorsoPhase x ∈ U then ⟨liftToTorsoPhase x, hx⟩ else u₀
  let fwdCyl : ℝ × ℝ → ℝ × AddCircle (2 * Real.pi) := fun x ↦ (T (uMap x)).1
  let Φ_loc : ℝ × ℝ → ℝ × ℝ := fun x ↦ ((fwdCyl x).1, c₂ (fwdCyl x).2 + shift)
  let O₁ : Set (ℝ × ℝ) := openRadialInterval rLow rHigh ×ˢ univ
  have hO₁_open : IsOpen O₁ := (isOpen_openRadialInterval rLow rHigh).prod isOpen_univ
  have hcyl_cmd : ∀ y ∈ O₁, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) n cylMap y := fun y hy ↦ by
    change ChartedSpace.LiftPropWithinAt (ContDiffWithinAtProp 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) n)
      cylMap univ y
    rw [← ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff]
    refine contMDiff_liftToCylinder.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hO₁_open.mem_nhds hy] with z hz
    change (cylMap z).1 = liftToCylinder z; dsimp only [cylMap]; rw [dite_eq_left hz.1]; rfl
  have hsymm_cmd : ∀ y ∈ O₁, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) n symmTorso y :=
    fun y hy ↦ contMDiff_subtype_val.contMDiffAt.comp y
      (T.symm.contMDiff.contMDiffAt.comp y (hcyl_cmd y hy))
  let W₀ : Set (ℝ × ℝ) := O₁ ∩ symmTorso ⁻¹' (c₁.source ×ˢ univ)
  have hW₀_open : IsOpen W₀ :=
    ContinuousOn.isOpen_inter_preimage
      (fun y hy ↦ (hsymm_cmd y hy).continuousAt.continuousWithinAt) hO₁_open
      ((isOpen_extChartAt_addCircle_source u₀.1.1).prod isOpen_univ)
  have hsymm_at₀ : symmTorso (r₀, θ₀) = u₀.1 := by
    dsimp only [symmTorso, cylMap]; rw [dite_eq_left hr₀]
  have hy₀_W₀ : (r₀, θ₀) ∈ W₀ :=
    ⟨⟨hr₀, mem_univ θ₀⟩,
      by rw [mem_preimage, hsymm_at₀]; exact ⟨mem_extChartAt_source u₀.1.1, trivial⟩⟩
  have hΨ_cd_at : ∀ y ∈ W₀, ContDiffAt ℝ n Ψ_loc y := fun y hy ↦ by
    have hcmd := hsymm_cmd y hy.1
    have hy_ch : (symmTorso y).1 ∈ (chartAt ℝ u₀.1.1).source := by
      simpa [c₁, extChartAt_source] using hy.2.1
    exact ((contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_extChartAt' (n := n) hy_ch).comp y hcmd.fst)).sub contDiffAt_const).prodMk
      (contMDiffAt_iff_contDiffAt.mp hcmd.snd)
  have hΨ_lift_on : ∀ y ∈ W₀, liftToTorsoPhase (Ψ_loc y) = symmTorso y := fun y hy ↦ by
    rw [liftToTorsoPhase_apply]; ext
    · dsimp only [Ψ_loc]
      rw [AddCircle.coe_sub, AddCircle.coe_sub, AddCircle.coe_extChartAt_apply u₀.1.1 hy.2.1,
        AddCircle.coe_extChartAt_self u₀.1.1, coe_angleToReal, sub_self, sub_zero]
    · rfl
  let x0 : ℝ × ℝ := Ψ_loc (r₀, θ₀)
  have hx0_lift : liftToTorsoPhase x0 = u₀.1 := by rw [hΨ_lift_on (r₀, θ₀) hy₀_W₀, hsymm_at₀]
  let U_pre : Set (ℝ × ℝ) := liftToTorsoPhase ⁻¹' (U : Set TorsoPhase)
  have hU_pre_open : IsOpen U_pre := U.isOpen.preimage continuous_liftToTorsoPhase
  have huMap_cmd : ∀ x ∈ U_pre, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) n uMap x :=
    fun x hx ↦ by
      change ChartedSpace.LiftPropWithinAt (ContDiffWithinAtProp 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) n)
        uMap univ x
      rw [← ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff]
      refine contMDiff_liftToTorsoPhase.contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hU_pre_open.mem_nhds hx] with z hz
      have hzU : liftToTorsoPhase z ∈ U := hz
      change (uMap z).1 = liftToTorsoPhase z; dsimp only [uMap]; rw [dite_eq_left hzU]
  have hfwd_cmd : ∀ x ∈ U_pre, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) n fwdCyl x :=
    fun x hx ↦ contMDiff_subtype_val.contMDiffAt.comp x
      (T.contMDiff.contMDiffAt.comp x (huMap_cmd x hx))
  let W'₀ : Set (ℝ × ℝ) := U_pre ∩ fwdCyl ⁻¹' (univ ×ˢ c₂.source)
  have hW'₀_open : IsOpen W'₀ :=
    ContinuousOn.isOpen_inter_preimage
      (fun x hx ↦ (hfwd_cmd x hx).continuousAt.continuousWithinAt) hU_pre_open
      (isOpen_univ.prod (isOpen_extChartAt_addCircle_source (θ₀ : AddCircle (2 * Real.pi))))
  have hfwd_at₀ : fwdCyl x0 = v₀.1 := by
    dsimp only [fwdCyl, uMap]
    have hxU : liftToTorsoPhase x0 ∈ U := by rw [hx0_lift]; exact u₀.2
    rw [dite_eq_left hxU, show (⟨liftToTorsoPhase x0, hxU⟩ : U) = u₀ from Subtype.ext hx0_lift,
      hTu₀]
  have hx0_W'₀ : x0 ∈ W'₀ :=
    ⟨by rw [mem_preimage, hx0_lift]; exact u₀.2,
     by rw [mem_preimage, hfwd_at₀]; exact ⟨trivial, mem_extChartAt_source _⟩⟩
  have hΦ_cd_at : ∀ x ∈ W'₀, ContDiffAt ℝ n Φ_loc x := fun x hx ↦ by
    have hcmd := hfwd_cmd x hx.1
    have hx_ch : (fwdCyl x).2 ∈ (chartAt ℝ (θ₀ : AddCircle (2 * Real.pi))).source := by
      simpa [c₂, extChartAt_source] using hx.2.2
    exact (contMDiffAt_iff_contDiffAt.mp hcmd.fst).prodMk
      ((contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_extChartAt' (n := n) hx_ch).comp x hcmd.snd)).add contDiffAt_const)
  have hΦ_at₀ : Φ_loc x0 = (r₀, θ₀) := by
    dsimp only [Φ_loc, shift]; rw [hfwd_at₀]; ext <;> [rfl; ring]
  have hΦ_lift_on : ∀ x ∈ W'₀, liftToCylinder (Φ_loc x) = fwdCyl x := fun x hx ↦ by
    rw [liftToCylinder_apply]; ext
    · rfl
    · dsimp only [Φ_loc, shift]
      rw [AddCircle.coe_add, AddCircle.coe_sub, AddCircle.coe_extChartAt_apply _ hx.2.2,
        AddCircle.coe_extChartAt_self (θ₀ : AddCircle (2 * Real.pi)), sub_self, add_zero]
  have hΨ_cont_W₀ : ContinuousOn Ψ_loc W₀ :=
    fun y hy ↦ (hΨ_cd_at y hy).continuousAt.continuousWithinAt
  have hΦ_cont_W'₀ : ContinuousOn Φ_loc W'₀ :=
    fun x hx ↦ (hΦ_cd_at x hx).continuousAt.continuousWithinAt
  let W_mid : Set (ℝ × ℝ) := W₀ ∩ Ψ_loc ⁻¹' W'₀
  have hW_mid_open : IsOpen W_mid := hΨ_cont_W₀.isOpen_inter_preimage hW₀_open hW'₀_open
  let W₁ : Set (ℝ × ℝ) :=
    W_mid ∩ (fun y : ℝ × ℝ ↦ |(Φ_loc (Ψ_loc y)).2 - y.2|) ⁻¹' Iio (2 * Real.pi)
  have hW₁_open : IsOpen W₁ :=
    (((continuous_snd.comp_continuousOn
      (hΦ_cont_W'₀.comp (hΨ_cont_W₀.mono inter_subset_left) fun _ hy ↦ hy.2)).sub
      continuousOn_snd).abs).isOpen_inter_preimage hW_mid_open isOpen_Iio
  have hy₀_W₁ : (r₀, θ₀) ∈ W₁ := by
    refine ⟨⟨hy₀_W₀, hx0_W'₀⟩, ?_⟩
    change |(Φ_loc x0).2 - θ₀| < 2 * Real.pi
    rw [hΦ_at₀, sub_self, abs_zero]; exact Real.two_pi_pos
  have hΦΨ_id : ∀ y ∈ W₁, Φ_loc (Ψ_loc y) = y := fun y hy ↦ by
    have hyU : liftToTorsoPhase (Ψ_loc y) ∈ U := hy.1.2.1
    have hfwd_Ψ : fwdCyl (Ψ_loc y) = (y.1, (y.2 : AddCircle (2 * Real.pi))) := by
      dsimp only [fwdCyl, uMap]
      rw [dite_eq_left hyU, show (⟨liftToTorsoPhase (Ψ_loc y), hyU⟩ : U) = T.symm (cylMap y) from
        Subtype.ext (hΨ_lift_on y hy.1.1), T.apply_symm_apply]
      dsimp only [cylMap]; rw [dite_eq_left hy.1.1.1.1]
    have hcyl_eq := (hΦ_lift_on (Ψ_loc y) hy.1.2).trans hfwd_Ψ
    rw [liftToCylinder_apply] at hcyl_eq
    have hθ_coe : (((Φ_loc (Ψ_loc y)).2 - y.2 : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
      rw [AddCircle.coe_sub]; exact sub_eq_zero.mpr (Prod.mk.inj hcyl_eq).2
    exact Prod.ext (Prod.mk.inj hcyl_eq).1
      (sub_eq_zero.mp (eq_zero_of_coe_addCircle_eq_zero_of_abs_lt hθ_coe hy.2))
  let W'_mid : Set (ℝ × ℝ) := W'₀ ∩ Φ_loc ⁻¹' W₁
  have hW'_mid_open : IsOpen W'_mid := hΦ_cont_W'₀.isOpen_inter_preimage hW'₀_open hW₁_open
  let W' : Set (ℝ × ℝ) :=
    W'_mid ∩ (fun x : ℝ × ℝ ↦ |(Ψ_loc (Φ_loc x)).1 - x.1|) ⁻¹' Iio (2 * Real.pi)
  have hW'_open : IsOpen W' :=
    (((continuous_fst.comp_continuousOn
      ((hΨ_cont_W₀.mono fun _ (hy : _ ∈ W₁) ↦ hy.1.1).comp
        (hΦ_cont_W'₀.mono inter_subset_left) fun _ hx ↦ hx.2)).sub
      continuousOn_fst).abs).isOpen_inter_preimage hW'_mid_open isOpen_Iio
  have hx0_W' : x0 ∈ W' :=
    ⟨⟨hx0_W'₀, by rw [mem_preimage, hΦ_at₀]; exact hy₀_W₁⟩,
      by rw [mem_preimage, hΦ_at₀, sub_self, abs_zero]; exact Real.two_pi_pos⟩
  have hΨΦ_id : ∀ x ∈ W', Ψ_loc (Φ_loc x) = x := fun x hx ↦ by
    have hcyl_Φ : cylMap (Φ_loc x) = T (uMap x) := by
      apply Subtype.ext; dsimp only [cylMap]; rw [dite_eq_left hx.1.2.1.1.1.1]
      exact hΦ_lift_on x hx.1.1
    have hxU : liftToTorsoPhase x ∈ U := hx.1.1.1
    have hsymm_Φ : symmTorso (Φ_loc x) = liftToTorsoPhase x := by
      dsimp only [symmTorso]; rw [hcyl_Φ, T.symm_apply_apply]
      dsimp only [uMap]; rw [dite_eq_left hxU]
    have htorso_eq := (hΨ_lift_on (Φ_loc x) hx.1.2.1.1).trans hsymm_Φ
    rw [liftToTorsoPhase_apply, liftToTorsoPhase_apply] at htorso_eq
    have hq_coe : (((Ψ_loc (Φ_loc x)).1 - x.1 : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
      rw [AddCircle.coe_sub]; exact sub_eq_zero.mpr (Prod.mk.inj htorso_eq).1
    exact Prod.ext (sub_eq_zero.mp (eq_zero_of_coe_addCircle_eq_zero_of_abs_lt hq_coe hx.2))
      (Prod.mk.inj htorso_eq).2
  let W : Set (ℝ × ℝ) := W₁ ∩ Ψ_loc ⁻¹' W'
  have hW_open : IsOpen W :=
    (hΨ_cont_W₀.mono fun _ (hy : _ ∈ W₁) ↦ hy.1.1).isOpen_inter_preimage hW₁_open hW'_open
  have hW_sub : W ⊆ O₁ := fun _ hy ↦ hy.1.1.1.1
  refine ⟨W, W', Ψ_loc, Φ_loc, hW_sub, hW_open, ⟨hy₀_W₁, hx0_W'⟩, hW'_open, fun _ hy ↦ hy.2,
    fun x hx ↦ ⟨hx.1.2, by rw [mem_preimage, hΨΦ_id x hx]; exact hx⟩,
    fun y hy ↦ (hΨ_cd_at y hy.1.1.1).contDiffWithinAt,
    fun x hx ↦ (hΦ_cd_at x hx.1.1).contDiffWithinAt,
    fun y hy ↦ hΦΨ_id y hy.1, hΨΦ_id, fun y hy ↦ ?_, fun y hy w ↦ ?_⟩
  · rw [hΨ_lift_on y hy.1.1.1]; dsimp only [symmTorso, cylMap]; rw [dite_eq_left (hW_sub hy).1]
  · set x := Ψ_loc y
    have hx_W' : x ∈ W' := hy.2
    have hxU : liftToTorsoPhase x ∈ U := hx_W'.1.1.1
    let u : U := T.symm ⟨(y.1, (y.2 : AddCircle (2 * Real.pi))),
      mem_cylinderSet_iff.mpr (hW_sub hy).1⟩
    have hu_val : u.1 = liftToTorsoPhase x := by
      rw [hΨ_lift_on y hy.1.1.1]; dsimp only [symmTorso, cylMap]; rw [dite_eq_left (hW_sub hy).1]
    have huMap_at : uMap x = u := by
      apply Subtype.ext; dsimp only [uMap]; rw [dite_eq_left hxU, hu_val]
    have huMap_nhds : Subtype.val ∘ uMap =ᶠ[𝓝 x] liftToTorsoPhase := by
      filter_upwards [hU_pre_open.mem_nhds hxU] with z hz
      have hzU : liftToTorsoPhase z ∈ U := hz
      change (uMap z).1 = liftToTorsoPhase z; dsimp only [uMap]; rw [dite_eq_left hzU]
    have huMap_md : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) uMap x :=
      ((huMap_cmd x hxU).of_le hn).mdifferentiableAt one_ne_zero
    have huMap_val_mf1 := (hasMFDerivAt_liftToTorsoPhase x).congr_of_eventuallyEq huMap_nhds
    have huMap_val_mf2 := (hasMFDerivAt_subtypeVal_opens (uMap x)).comp x huMap_md.hasMFDerivAt
    have huMap_mf_apply : (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) uMap x w : ℝ × ℝ) = w := by
      have huniq := DFunLike.congr_fun (huMap_val_mf2.mfderiv.symm.trans huMap_val_mf1.mfderiv) w
      change TauCeti.Manifold.tangentSpaceOpenEquiv (uMap x)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) uMap x w) = w at huniq
      rwa [TauCeti.Manifold.tangentSpaceOpenEquiv_apply] at huniq
    have hT_md : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) T (uMap x) :=
      (T.contMDiff.of_le hn).mdifferentiableAt one_ne_zero
    have hfwd_mf := ((hasMFDerivAt_subtypeVal_opens (T (uMap x))).comp (uMap x)
      hT_md.hasMFDerivAt).comp x huMap_md.hasMFDerivAt
    let chartMap₂ : ℝ × AddCircle (2 * Real.pi) → ℝ × ℝ := fun p ↦ (p.1, c₂ p.2 + shift)
    have hchart₂_mf : HasMFDerivAt (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) chartMap₂ (fwdCyl x)
        (ContinuousLinearMap.id ℝ (ℝ × ℝ)) := by
      have hp2_base := ((hasMFDerivAt_extChartAt_addCircle (θ₀ : AddCircle (2 * Real.pi))
        (fwdCyl x).2 hx_W'.1.1.2.2).comp (fwdCyl x)
        (hasMFDerivAt_snd (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) (x := fwdCyl x))).congr_mfderiv
        (ContinuousLinearMap.id_comp _)
      have hp2 := (((hasFDerivAt_id (c₂ (fwdCyl x).2)).add_const shift).hasMFDerivAt.comp
        (fwdCyl x) hp2_base).congr_mfderiv (ContinuousLinearMap.id_comp _)
      exact ((hasMFDerivAt_fst (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) (x := fwdCyl x)).prodMk hp2).congr_mfderiv
        (by ext z <;> rfl)
    have hΦ_diff : DifferentiableAt ℝ Φ_loc x :=
      ((hΦ_cd_at x hx_W'.1.1).of_le hn).differentiableAt one_ne_zero
    have hΦ_mf2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) Φ_loc x (fderiv ℝ Φ_loc x) :=
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp x
        hΦ_diff.hasFDerivAt).hasMFDerivAt.prodMk
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp x
          hΦ_diff.hasFDerivAt).hasMFDerivAt).congr_mfderiv (by ext z <;> rfl)
    have heq := DFunLike.congr_fun
      (hΦ_mf2.mfderiv.symm.trans (hchart₂_mf.comp x hfwd_mf).mfderiv) w
    change fderiv ℝ Φ_loc x w =
      TauCeti.Manifold.tangentSpaceOpenEquiv (T (uMap x))
        (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) T (uMap x)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) uMap x w)) at heq
    rw [TauCeti.Manifold.tangentSpaceOpenEquiv_apply] at heq
    have hu_subst : ∀ (u' : U) (v' : ℝ × ℝ), u' = u → v' = w →
        (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) T u' v' : ℝ × ℝ) =
          (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) T u w : ℝ × ℝ) := by
      rintro _ _ rfl rfl; rfl
    exact heq.trans (hu_subst (uMap x) _ huMap_at huMap_mf_apply)

theorem contDiffOn_transformedField {P : Acrobot} {qBar : ℝ}
    {U : TopologicalSpace.Opens TorsoPhase} {rLow rHigh : EReal} {n : ℕ∞ω} (hn : 3 ≤ n)
    {T : U ≃ₘ^n⟮𝓘(ℝ).prod 𝓘(ℝ), 𝓘(ℝ).prod 𝓘(ℝ)⟯ cylinderSet rLow rHigh}
    {f_r f_θ : ℝ → ℝ → ℝ → ℝ}
    (hT_dyn : TransformsConstrainedDynamics P qBar U rLow rHigh T f_r f_θ) :
    ContDiffOn ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ (f_r z.1 z.2.1 z.2.2, f_θ z.1 z.2.1 z.2.2))
      (openRadialInterval rLow rHigh ×ˢ univ ×ˢ univ) := by
  intro z₀ hz₀
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  obtain ⟨W, W', Ψ_loc, Φ_loc, hW_sub, hW_open, hy₀_W, hW'_open, hΨ_maps, _, hΨ_cd, hΦ_cd,
      _, _, hΨ_lift, hΦ_fderiv⟩ := exists_local_euclidean_lift hn1 T hz₀.1 z₀.2.1
  let Z : Set (ℝ × ℝ × ℝ) := {z : ℝ × ℝ × ℝ | (z.1, z.2.1) ∈ W}
  have hZ_open : IsOpen Z :=
    hW_open.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hΨZ_cd : ContDiffOn ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ Ψ_loc (z.1, z.2.1)) Z :=
    (hΨ_cd.of_le (le_trans (by norm_num) hn)).comp
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn fun _ hz ↦ hz
  have hRHS_cd := ((hΦ_cd.fderiv_of_isOpen hW'_open (le_trans (by norm_num) hn)).comp hΨZ_cd
    fun _ hz ↦ hΨ_maps hz).clm_apply (((contDiff_acrobotConstrainedFieldLift_joint P qBar).of_le
      (by simp)).comp_contDiffOn (hΨZ_cd.prodMk (contDiff_snd.comp contDiff_snd).contDiffOn))
  have hev : (fun z : ℝ × ℝ × ℝ ↦ (f_r z.1 z.2.1 z.2.2, f_θ z.1 z.2.1 z.2.2)) =ᶠ[𝓝 z₀]
      fun z ↦ fderiv ℝ Φ_loc (Ψ_loc (z.1, z.2.1))
        (acrobotConstrainedFieldLift P qBar z.2.2 (Ψ_loc (z.1, z.2.1))) := by
    filter_upwards [hZ_open.mem_nhds hy₀_W] with z hz
    let v : cylinderSet rLow rHigh :=
      ⟨(z.1, (z.2.1 : AddCircle (2 * Real.pi))), mem_cylinderSet_iff.mpr (hW_sub hz).1⟩
    have hTu : T (T.symm v) = v := T.apply_symm_apply v
    have hsys := hT_dyn (T.symm v) z.2.1 z.2.2 (by rw [hTu])
    rw [show (T (T.symm v)).1.1 = z.1 by rw [hTu]] at hsys
    rw [hΦ_fderiv (z.1, z.2.1) hz _, ← acrobotConstrainedField_liftToTorsoPhase,
      hΨ_lift (z.1, z.2.1) hz]
    exact hsys.symm
  exact ((hRHS_cd.contDiffAt (hZ_open.mem_nhds hy₀_W)).congr_of_eventuallyEq hev).contDiffWithinAt

theorem acrobotSol_eq_of_transformed_sol {P : Acrobot} {qBar I : ℝ}
    {U : TopologicalSpace.Opens TorsoPhase} {rLow rHigh : EReal} {n : ℕ∞ω} (hn : 1 ≤ n)
    {T : U ≃ₘ^n⟮𝓘(ℝ).prod 𝓘(ℝ), 𝓘(ℝ).prod 𝓘(ℝ)⟯ cylinderSet rLow rHigh}
    {f_r f_θ : ℝ → ℝ → ℝ → ℝ}
    (hT_dyn : TransformsConstrainedDynamics P qBar U rLow rHigh T f_r f_θ)
    {J : Set ℝ} (hJ_open : IsOpen J) {tBar : ℝ} (htBar : 0 ≤ tBar) (hIcc_sub : Icc 0 tBar ⊆ J)
    {r θ : ℝ → ℝ} (hr_in : ∀ t ∈ J, r t ∈ openRadialInterval rLow rHigh)
    (hr_deriv : ∀ t ∈ J, HasDerivAt r (f_r (r t) (θ t) I) t)
    (hθ_deriv : ∀ t ∈ J, HasDerivAt θ (f_θ (r t) (θ t) I) t)
    {x₀ : TorsoPhase}
    (hx₀ : (T.symm ⟨(r 0, (θ 0 : AddCircle (2 * Real.pi))),
      mem_cylinderSet_iff.mpr (hr_in 0 (hIcc_sub ⟨le_rfl, htBar⟩))⟩).1 = x₀) :
    ∀ t (ht : t ∈ Icc 0 tBar),
      acrobotSol P qBar I x₀ t =
        (T.symm ⟨(r t, (θ t : AddCircle (2 * Real.pi))),
          mem_cylinderSet_iff.mpr (hr_in t (hIcc_sub ht))⟩).1 := by
  classical
  let cylCurve : ℝ → cylinderSet rLow rHigh := fun t ↦
    if ht : r t ∈ openRadialInterval rLow rHigh then
      ⟨(r t, (θ t : AddCircle (2 * Real.pi))), mem_cylinderSet_iff.mpr ht⟩
    else ⟨(r 0, (θ 0 : AddCircle (2 * Real.pi))),
      mem_cylinderSet_iff.mpr (hr_in 0 (hIcc_sub ⟨le_rfl, htBar⟩))⟩
  let yCurve : ℝ → TorsoPhase := fun t ↦ (T.symm (cylCurve t)).1
  have hy_eq : ∀ t (ht : t ∈ J),
      yCurve t = (T.symm ⟨(r t, (θ t : AddCircle (2 * Real.pi))),
        mem_cylinderSet_iff.mpr (hr_in t ht)⟩).1 := fun t ht ↦ by
    dsimp only [yCurve, cylCurve]; rw [dite_eq_left (hr_in t ht)]
  have hy_cont : ContinuousOn yCurve (Icc 0 tBar) := by
    have hcyl_cont : ContinuousOn cylCurve (Icc 0 tBar) := by
      rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
      have hrc : ContinuousOn r (Icc 0 tBar) :=
        fun t ht ↦ (hr_deriv t (hIcc_sub ht)).continuousAt.continuousWithinAt
      have hθc : ContinuousOn (fun t ↦ (θ t : AddCircle (2 * Real.pi))) (Icc 0 tBar) :=
        Real.Angle.continuous_coe.comp_continuousOn
          fun t ht ↦ (hθ_deriv t (hIcc_sub ht)).continuousAt.continuousWithinAt
      refine (hrc.prodMk hθc).congr fun t ht ↦ ?_
      change (cylCurve t).1 = _; dsimp only [cylCurve]; rw [dite_eq_left (hr_in t (hIcc_sub ht))]
    exact continuous_subtype_val.comp_continuousOn (T.symm.continuous.comp_continuousOn hcyl_cont)
  let S : Set (Icc (0 : ℝ) tBar) := {t | acrobotSol P qBar I x₀ t.1 = yCurve t.1}
  have h0_mem : (⟨0, ⟨le_rfl, htBar⟩⟩ : Icc (0 : ℝ) tBar) ∈ S := by
    change acrobotSol P qBar I x₀ 0 = yCurve 0
    rw [acrobotSol_zero, hy_eq 0 (hIcc_sub ⟨le_rfl, htBar⟩), hx₀]
  have hS_closed : IsClosed S :=
    isClosed_eq ((continuous_acrobotSol P qBar I x₀).comp continuous_subtype_val)
      (continuousOn_iff_continuous_domRestrict.mp hy_cont)
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]; intro t₀ ht₀
    have ht₀J : t₀.1 ∈ J := hIcc_sub t₀.2
    obtain ⟨W, W', Ψ_loc, Φ_loc, hW_sub, hW_open, hy₀_W, hW'_open, hΨ_maps, _, hΨ_cd, hΦ_cd,
        hΦΨ_id, hΨΦ_id, hΨ_lift, hΦ_fderiv⟩ :=
      exists_local_euclidean_lift hn T (hr_in t₀.1 ht₀J) (θ t₀.1)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hJ_open.mem_nhds ht₀J)
      (((hr_deriv t₀.1 ht₀J).continuousAt.prodMk
        (hθ_deriv t₀.1 ht₀J).continuousAt).preimage_mem_nhds (hW_open.mem_nhds hy₀_W)))
    refine ⟨ε, hε, fun t₁ ht₁ ↦ ?_⟩
    have hI_sub : Ioo (t₀.1 - ε) (t₀.1 + ε) ⊆ J ∩ (fun s ↦ (r s, θ s)) ⁻¹' W := by
      simpa [Real.ball_eq_Ioo] using hball
    let δ : ℝ → ℝ × ℝ := fun s ↦ Ψ_loc (r (t₀.1 + s), θ (t₀.1 + s))
    let γ : ℝ → ℝ × ℝ := acrobotSolLift P qBar I (Ψ_loc (r t₀.1, θ t₀.1))
    have hδ_deriv : ∀ s ∈ Ioo (-ε) ε,
        HasDerivAt δ (acrobotConstrainedFieldLift P qBar I (δ s)) s := fun s hs ↦ by
      have hts_mem : t₀.1 + s ∈ Ioo (t₀.1 - ε) (t₀.1 + ε) :=
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
      obtain ⟨hts_J, hts_W⟩ := hI_sub hts_mem
      set y := (r (t₀.1 + s), θ (t₀.1 + s))
      set w := (f_r y.1 y.2 I, f_θ y.1 y.2 I)
      have hΨ_d : DifferentiableAt ℝ Ψ_loc y :=
        ((hΨ_cd.contDiffAt (hW_open.mem_nhds hts_W)).of_le hn).differentiableAt one_ne_zero
      have hΦ_d : DifferentiableAt ℝ Φ_loc (Ψ_loc y) :=
        ((hΦ_cd.contDiffAt (hW'_open.mem_nhds (hΨ_maps hts_W))).of_le hn).differentiableAt
          one_ne_zero
      have hcomp_id : Ψ_loc ∘ Φ_loc =ᶠ[𝓝 (Ψ_loc y)] id := by
        filter_upwards [hW'_open.mem_nhds (hΨ_maps hts_W)] with x hx; exact hΨΦ_id x hx
      have hΨΦ_fd : (fderiv ℝ Ψ_loc y).comp (fderiv ℝ Φ_loc (Ψ_loc y)) =
          ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
        have hc := fderiv_comp (Ψ_loc y) ((hΦΨ_id y hts_W).symm ▸ hΨ_d) hΦ_d
        rw [hcomp_id.fderiv_eq, fderiv_id, hΦΨ_id y hts_W] at hc; exact hc.symm
      let v : cylinderSet rLow rHigh :=
        ⟨(y.1, (y.2 : AddCircle (2 * Real.pi))), mem_cylinderSet_iff.mpr (hW_sub hts_W).1⟩
      have hTu : T (T.symm v) = v := T.apply_symm_apply v
      have hsys := hT_dyn (T.symm v) y.2 I (by rw [hTu])
      rw [show (T (T.symm v)).1.1 = y.1 by rw [hTu]] at hsys
      have hΦ_vec : fderiv ℝ Φ_loc (Ψ_loc y)
          (acrobotConstrainedFieldLift P qBar I (Ψ_loc y)) = w := by
        rw [hΦ_fderiv y hts_W, ← acrobotConstrainedField_liftToTorsoPhase, hΨ_lift y hts_W]
        exact hsys
      have hΨ_vec : fderiv ℝ Ψ_loc y w = acrobotConstrainedFieldLift P qBar I (Ψ_loc y) := by
        have happ := DFunLike.congr_fun hΨΦ_fd (acrobotConstrainedFieldLift P qBar I (Ψ_loc y))
        change fderiv ℝ Ψ_loc y (fderiv ℝ Φ_loc (Ψ_loc y)
          (acrobotConstrainedFieldLift P qBar I (Ψ_loc y))) = _ at happ
        rwa [hΦ_vec] at happ
      have htr : HasDerivAt (fun τ ↦ t₀.1 + τ) 1 s := by
        simpa using (hasDerivAt_id s).const_add t₀.1
      have hy_path : HasDerivAt (fun τ ↦ (r (t₀.1 + τ), θ (t₀.1 + τ))) w s := by
        simpa [Function.comp_def, one_smul, w, y] using HasDerivAt.prodMk
          ((hr_deriv (t₀.1 + s) hts_J).scomp s htr) ((hθ_deriv (t₀.1 + s) hts_J).scomp s htr)
      exact hΨ_vec ▸ (hΨ_d.hasFDerivAt.comp_hasDerivAt s hy_path)
    obtain ⟨_, _, _, _, _, _, _, huniq_open, _, _⟩ :=
      ODE.exists_maximalSolutionOn_open isOpen_univ
        ((contDiff_acrobotConstrainedFieldLift P qBar I).of_le (by simp)).contDiffOn
        (mem_univ (Ψ_loc (r t₀.1, θ t₀.1)))
    have hδ_eq := (huniq_open (Ioo (-ε) ε) δ isOpen_Ioo ordConnected_Ioo
      ⟨by linarith [hε], hε⟩ (by simp [δ]) fun s hs ↦ ⟨mem_univ _, hδ_deriv s hs⟩).2
    have hγ_eq := (huniq_open (Ioo (-ε) ε) γ isOpen_Ioo ordConnected_Ioo
      ⟨by linarith [hε], hε⟩ (acrobotSolLift_zero P qBar I _)
      fun s _ ↦ ⟨mem_univ _, acrobotSolLift_hasDerivAt P qBar I _ s⟩).2
    have hs₁ : t₁.1 - t₀.1 ∈ Ioo (-ε) ε := by
      have hd : |t₁.1 - t₀.1| < ε := by simpa [Subtype.dist_eq, Real.dist_eq] using ht₁
      exact ⟨(abs_lt.mp hd).1, (abs_lt.mp hd).2⟩
    have hδγ_at := (hδ_eq hs₁).trans (hγ_eq hs₁).symm
    have ht₁_mem : t₁.1 ∈ Ioo (t₀.1 - ε) (t₀.1 + ε) :=
      ⟨sub_lt_iff_lt_add.mpr (by linarith [hs₁.1]), by linarith [hs₁.2]⟩
    obtain ⟨ht₁_J, ht₁_W⟩ := hI_sub ht₁_mem
    have ht₀_sol : acrobotSol P qBar I x₀ t₀.1 = liftToTorsoPhase (Ψ_loc (r t₀.1, θ t₀.1)) := by
      have h1 : acrobotSol P qBar I x₀ t₀.1 = yCurve t₀.1 := ht₀
      rw [h1, hy_eq t₀.1 ht₀J, ← hΨ_lift (r t₀.1, θ t₀.1) hy₀_W]
    change acrobotSol P qBar I x₀ t₁.1 = yCurve t₁.1
    have hsplit : t₁.1 = (t₁.1 - t₀.1) + t₀.1 := by ring
    rw [hsplit, acrobotSol_add, ht₀_sol, acrobotSol_liftToTorsoPhase]
    change liftToTorsoPhase (γ (t₁.1 - t₀.1)) = yCurve ((t₁.1 - t₀.1) + t₀.1)
    rw [← hδγ_at, ← hsplit]; dsimp only [δ]
    rw [add_sub_cancel, hΨ_lift (r t₁.1, θ t₁.1) ht₁_W, ← hy_eq t₁.1 ht₁_J]
  have hconn : PreconnectedSpace (Icc (0 : ℝ) tBar) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  have hS_univ : S = univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨_, h0_mem⟩
  intro t ht
  exact (show (⟨t, ht⟩ : Icc (0 : ℝ) tBar) ∈ S by rw [hS_univ]; exact mem_univ _).trans
    (hy_eq t (hIcc_sub ht))


end Papers.arxiv_2410_08653
