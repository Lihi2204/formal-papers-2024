module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Fortunati, Massimiliano
   d'Aquino, Claudio Serpico, "Analytical solutions for ultra-fast precessional switching in
   inertial magnetization dynamics", arXiv:2410.16933, https://arxiv.org/abs/2410.16933.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.Triangle

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Optimization.Control.Passivity.LocalLaSalle
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Inertial Landau–Lifshitz–Gilbert Dynamics: 6D Formulation, Energy, Equilibria, and Switching

This module formalizes Section 2 (, equations  through
) and the piecewise switching-off excitation  and
anisotropy differences  of Fortunati–d'Aquino–Serpico,
*Analytical solutions for ultra-fast precessional switching in inertial magnetization dynamics*
(`main.tex`).

## Main declarations

- **Carriers & effective field**: `Dynamics.InertialLLG.diagMulVec`, `Dynamics.InertialLLG.diagCLM`,
  `Dynamics.InertialLLG.IsEasyAxis`, `Dynamics.InertialLLG.dDiff`,
  `Dynamics.InertialLLG.effectiveField`.
- **iLLG & 6D ODE**: `Dynamics.InertialLLG.IsILLGSolOn`,
  `Dynamics.InertialLLG.IsILLGSol`, `Dynamics.InertialLLG.IsILLGLiteralSolOn`,
  `Dynamics.InertialLLG.illgSixDRHS`, `Dynamics.InertialLLG.tangentSphere`,
  `Dynamics.InertialLLG.IsILLGSixDSol`,
  `Dynamics.InertialLLG.hasDerivWithinAt_Ici_zero_of_isILLGSixDSol_const`,
  `Dynamics.InertialLLG.illgSixDSol_const_eqOn_Ici`.
- **Conservation & equivalence**: `Dynamics.InertialLLG.hasDerivWithinAt_norm_sq_of_isILLGSolOn`,
  `Dynamics.InertialLLG.norm_eq_of_isILLGSol`,
  `Dynamics.InertialLLG.tangentSphere_invariant_of_isILLGSixDSol`,
  `Dynamics.InertialLLG.isILLGSixDSol_of_isILLGSol`,
  `Dynamics.InertialLLG.isILLGSol_of_isILLGSixDSol`,
  `Dynamics.InertialLLG.isILLGSol_iff_isILLGSixDSol`,
  `Dynamics.InertialLLG.isILLGRightSol_iff_isILLGSixDSol`.
- **Free energy & dissipation**:
  `Dynamics.InertialLLG.potentialEnergy`, `Dynamics.InertialLLG.freeEnergy`,
  `Dynamics.InertialLLG.zeroField_potentialEnergy_eq`,
  `Dynamics.InertialLLG.potentialEnergy_ge_of_mem_sphere`,
  `Dynamics.InertialLLG.potentialEnergy_ge_neg_norm_of_isEasyAxis`,
  `Dynamics.InertialLLG.hasDerivWithinAt_freeEnergy_of_tangentSphere`,
  `Dynamics.InertialLLG.antitoneOn_freeEnergy_of_isILLGSixDSol`.
- **Existence, equilibria & switching**: `Dynamics.InertialLLG.existsUnique_globalForward_illgSixD`,
  `Dynamics.InertialLLG.eqPoint`, `Dynamics.InertialLLG.eqPlus`, `Dynamics.InertialLLG.eqMinus`,
  `Dynamics.InertialLLG.isEquilibrium_zeroField_tangentSphere_iff`,
  `Dynamics.InertialLLG.switchOffField`, `Dynamics.InertialLLG.IsSwitchingProcess`,
  `Dynamics.InertialLLG.existsUnique_switchOff_solution`,
  `Dynamics.InertialLLG.switchOff_solution_eq_const_before`,
  `Dynamics.InertialLLG.switchOff_solution_eq_zeroField_after`,
  `Dynamics.InertialLLG.isSwitchingProcess_of_switchOff_tendsto`.
- **Witnesses**: `Dynamics.InertialLLG.erratum_illg_sign_disagreement_witness`,
  `Dynamics.InertialLLG.switchOff_active_witness`.

## Source correspondence

- `main.tex`, Section 2 (, lines 290–343) and
  Section 6 (, line 757; , line 797):
   (`IsILLGSolOn`, `IsILLGSol`; literal line 294: `IsILLGLiteralSolOn`),
   (`diagMulVec`, `diagCLM`, `effectiveField`),
  (`IsEasyAxis`),  (`dDiff`),  (`illgSixDRHS`,
  `tangentSphere`, `IsILLGSixDSol`), / (`potentialEnergy`,
  `freeEnergy`, `hasDerivWithinAt_freeEnergy_of_tangentSphere`,
  `antitoneOn_freeEnergy_of_isILLGSixDSol`),  (`eqPoint`, `eqPlus`,
  `eqMinus`, `isEquilibrium_zeroField_tangentSphere_iff`),  /
   (`IsSwitchingProcess`),
  (`switchOffField`, `existsUnique_switchOff_solution`, `switchOff_solution_eq_const_before`,
  `switchOff_solution_eq_zeroField_after`, `isSwitchingProcess_of_switchOff_tendsto`).

## Formalization Notes

-  (`main.tex` line 294): prints $\dot{\mathbf{m}} = \mathbf{m} \times
  (\mathbf{h}_{\mathrm{eff}} - \alpha \dot{\mathbf{m}} - \eta \ddot{\mathbf{m}})$ without the
  gyromagnetic minus sign, whereas  (line 313) and downstream rescalings
  (–) correspond to $\dot{\mathbf{m}} =
  -\mathbf{m} \times (\cdots)$. We use the consistent negative sign in `IsILLGSolOn`, retain
  `IsILLGLiteralSolOn` for literal line 294, and prove their disagreement in
  `erratum_illg_sign_disagreement_witness`.
-  (`main.tex` line 757): prints $D_{j,i} := D_j - D_j$; repaired to
  `dDiff D j i := D j - D i` matching .
-  (`main.tex` lines 797–803): branch domains $[0, t^*)$ and $t \ge t^*$;
  formalized on $\mathbb{R}$ as `switchOffField ha tStar t := if t < tStar then ha else 0`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace Matrix

namespace Dynamics.InertialLLG

/-! ### 1. Diagonal Anisotropy, Easy Axis, and Effective Field -/

section CarriersAndField

/-- Action of the diagonal demagnetizing/anisotropy tensor $\mathrm{diag}(D_0, D_1, D_2)$. -/
noncomputable def diagMulVec (D : Fin 3 → ℝ) (m : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (Matrix.diagonal D *ᵥ WithLp.ofLp m)

lemma diagMulVec_def (D : Fin 3 → ℝ) (m : EuclideanSpace ℝ (Fin 3)) :
    diagMulVec D m = WithLp.toLp 2 (Matrix.diagonal D *ᵥ WithLp.ofLp m) := rfl

@[simp, grind =]
theorem diagMulVec_apply (D : Fin 3 → ℝ) (m : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    diagMulVec D m j = D j * m j := by simp [diagMulVec_def, Matrix.mulVec_diagonal]

@[simp, grind =]
theorem diagMulVec_zero (D : Fin 3 → ℝ) : diagMulVec D 0 = 0 := by ext j; simp

theorem diagMulVec_add (D : Fin 3 → ℝ) (m₁ m₂ : EuclideanSpace ℝ (Fin 3)) :
    diagMulVec D (m₁ + m₂) = diagMulVec D m₁ + diagMulVec D m₂ := by ext j; simp [mul_add]

theorem diagMulVec_smul (D : Fin 3 → ℝ) (c : ℝ) (m : EuclideanSpace ℝ (Fin 3)) :
    diagMulVec D (c • m) = c • diagMulVec D m := by ext j; simp; ring

theorem contDiff_diagMulVec (D : Fin 3 → ℝ) : ContDiff ℝ ⊤ (diagMulVec D) := by
  rw [contDiff_euclidean]
  intro j
  simpa [diagMulVec_apply] using contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff

theorem continuous_diagMulVec (D : Fin 3 → ℝ) : Continuous (diagMulVec D) :=
  (contDiff_diagMulVec D).continuous

/-- Diagonal demagnetizing/anisotropy tensor `diagMulVec D` as a continuous linear map. -/
noncomputable def diagCLM (D : Fin 3 → ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun := diagMulVec D
  map_add' := diagMulVec_add D
  map_smul' := diagMulVec_smul D
  cont := continuous_diagMulVec D

lemma diagCLM_def (D : Fin 3 → ℝ) :
    (diagCLM D : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) = diagMulVec D := rfl

@[simp, grind =]
theorem diagCLM_apply (D : Fin 3 → ℝ) (m : EuclideanSpace ℝ (Fin 3)) :
    diagCLM D m = diagMulVec D m := rfl

/-- Easy-axis anisotropy ordering `D 0 < D 1 ∧ D 1 < D 2`. -/
def IsEasyAxis (D : Fin 3 → ℝ) : Prop := D 0 < D 1 ∧ D 1 < D 2

@[simp, grind =]
theorem isEasyAxis_iff (D : Fin 3 → ℝ) : IsEasyAxis D ↔ D 0 < D 1 ∧ D 1 < D 2 := Iff.rfl

/-- `IsEasyAxis D` holds if and only if `D : Fin 3 → ℝ` is strictly increasing. -/
theorem isEasyAxis_iff_strictMono {D : Fin 3 → ℝ} : IsEasyAxis D ↔ StrictMono D := by
  constructor
  · intro h i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | exact h.1 | exact h.1.trans h.2 | exact h.2
  · intro h; exact ⟨h (by decide), h (by decide)⟩

theorem IsEasyAxis.strictMono {D : Fin 3 → ℝ} (hD : IsEasyAxis D) : StrictMono D :=
  isEasyAxis_iff_strictMono.mp hD

/-- Anisotropy difference $D_{j,i} := D_j - D_i$ (, repairing $D_j - D_j$). -/
def dDiff (D : Fin 3 → ℝ) (j i : Fin 3) : ℝ := D j - D i

lemma dDiff_def (D : Fin 3 → ℝ) (j i : Fin 3) : dDiff D j i = D j - D i := rfl

@[simp, grind =]
theorem dDiff_self (D : Fin 3 → ℝ) (i : Fin 3) : dDiff D i i = 0 := sub_self (D i)

/-- Under `IsEasyAxis D`, `0 < dDiff D j i` whenever `i < j`. -/
theorem dDiff_pos_of_lt {D : Fin 3 → ℝ} (hD : IsEasyAxis D) {i j : Fin 3} (hij : i < j) :
    0 < dDiff D j i := sub_pos.mpr (hD.strictMono hij)

/-- Effective magnetic field `h_eff(m) = h_a - D m`. -/
noncomputable def effectiveField (ha : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ)
    (m : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ha - diagMulVec D m

lemma effectiveField_def (ha : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ)
    (m : EuclideanSpace ℝ (Fin 3)) :
    effectiveField ha D m = ha - diagMulVec D m := rfl

@[simp, grind =]
theorem effectiveField_apply (ha : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ)
    (m : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    effectiveField ha D m j = ha j - D j * m j := by simp [effectiveField_def]

@[simp, grind =]
theorem effectiveField_zero (ha : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ) :
    effectiveField ha D 0 = ha := by simp [effectiveField_def]

theorem zero_effectiveField (D : Fin 3 → ℝ) (m : EuclideanSpace ℝ (Fin 3)) :
    effectiveField 0 D m = -diagMulVec D m := by simp [effectiveField_def]

theorem contDiff_effectiveField (ha : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ) :
    ContDiff ℝ ⊤ (effectiveField ha D) := contDiff_const.sub (contDiff_diagMulVec D)

theorem continuous_effectiveField (ha : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ) :
    Continuous (effectiveField ha D) := (contDiff_effectiveField ha D).continuous

end CarriersAndField

/-! ### 2. Inertial LLG Equations and 6D First-Order ODE System -/

section ILLGEquations

private lemma isBoundedBilinearMap_cross :
    IsBoundedBilinearMap ℝ
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ p.1.cross p.2) where
  add_left := EuclideanSpace.cross_add_left
  smul_left := EuclideanSpace.cross_smul_left
  add_right := EuclideanSpace.cross_add_right
  smul_right := EuclideanSpace.cross_smul_right
  bound := ⟨1, zero_lt_one, fun u v ↦ by
    rw [one_mul]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [EuclideanSpace.norm_sq_cross, mul_pow]
    linarith [sq_nonneg ⟪u, v⟫_ℝ]⟩

private lemma contDiff_cross_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f g : E → EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun x ↦ (f x).cross (g x)) :=
  isBoundedBilinearMap_cross.contDiff.comp (hf.prodMk hg)

/-- Inertial Landau–Lifshitz–Gilbert (iLLG) ODE on a set `s ⊆ ℝ` ( with the
repaired gyromagnetic minus sign matching  and ). -/
def IsILLGSolOn (ha : ℝ → EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ) (α η : ℝ)
    (m v a : ℝ → EuclideanSpace ℝ (Fin 3)) (s : Set ℝ) : Prop :=
  ∀ t ∈ s,
    HasDerivWithinAt m (v t) s t ∧
    HasDerivWithinAt v (a t) s t ∧
    v t = -((m t).cross (effectiveField (ha t) D (m t) - α • v t - η • a t))

/-- Definitional characterization of `Dynamics.InertialLLG.IsILLGSolOn`. -/
theorem isILLGSolOn_iff (ha : ℝ → EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ) (α η : ℝ)
    (m v a : ℝ → EuclideanSpace ℝ (Fin 3)) (s : Set ℝ) :
    IsILLGSolOn ha D α η m v a s ↔
      ∀ t ∈ s,
        HasDerivWithinAt m (v t) s t ∧
        HasDerivWithinAt v (a t) s t ∧
        v t = -((m t).cross (effectiveField (ha t) D (m t) - α • v t - η • a t)) :=
  Iff.rfl

/-- Restriction of `IsILLGSolOn` to a subset. -/
theorem IsILLGSolOn.mono {ha : ℝ → EuclideanSpace ℝ (Fin 3)} {D : Fin 3 → ℝ} {α η : ℝ}
    {m v a : ℝ → EuclideanSpace ℝ (Fin 3)} {s₁ s₂ : Set ℝ}
    (hsol : IsILLGSolOn ha D α η m v a s₂) (hsub : s₁ ⊆ s₂) :
    IsILLGSolOn ha D α η m v a s₁ := fun t ht ↦
  let ⟨hm, hv, heq⟩ := hsol t (hsub ht)
  ⟨hm.mono hsub, hv.mono hsub, heq⟩

/-- Forward-time iLLG solution on `[0, ∞)`. -/
def IsILLGSol (ha : ℝ → EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ) (α η : ℝ)
    (m v a : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsILLGSolOn ha D α η m v a (Ici 0)

/-- Definitional characterization of `Dynamics.InertialLLG.IsILLGSol`. -/
theorem isILLGSol_def (ha : ℝ → EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ) (α η : ℝ)
    (m v a : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsILLGSol ha D α η m v a = IsILLGSolOn ha D α η m v a (Ici 0) := rfl

/-- Literal sign printed in  (`main.tex` line 294, lacking the leading minus sign),
preserved to witness its discrepancy with . -/
def IsILLGLiteralSolOn (ha : ℝ → EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ) (α η : ℝ)
    (m v a : ℝ → EuclideanSpace ℝ (Fin 3)) (s : Set ℝ) : Prop :=
  ∀ t ∈ s,
    HasDerivWithinAt m (v t) s t ∧
    HasDerivWithinAt v (a t) s t ∧
    v t = (m t).cross (effectiveField (ha t) D (m t) - α • v t - η • a t)

/-- Definitional characterization of `Dynamics.InertialLLG.IsILLGLiteralSolOn`. -/
theorem isILLGLiteralSolOn_iff (ha : ℝ → EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ) (α η : ℝ)
    (m v a : ℝ → EuclideanSpace ℝ (Fin 3)) (s : Set ℝ) :
    IsILLGLiteralSolOn ha D α η m v a s ↔
      ∀ t ∈ s,
        HasDerivWithinAt m (v t) s t ∧
        HasDerivWithinAt v (a t) s t ∧
        v t = (m t).cross (effectiveField (ha t) D (m t) - α • v t - η • a t) :=
  Iff.rfl

/-- Right-hand side of the 6D first-order iLLG ODE system on
`EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def illgSixDRHS (ha : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ) (α η : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (z.2, -(‖z.2‖ ^ 2) • z.1 -
    η⁻¹ • (z.1.cross z.2 + z.1.cross (z.1.cross (effectiveField ha D z.1)) + α • z.2))

/-- Definitional equation for `Dynamics.InertialLLG.illgSixDRHS`. -/
lemma illgSixDRHS_def (ha : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ) (α η : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    illgSixDRHS ha D α η z =
      (z.2, -(‖z.2‖ ^ 2) • z.1 -
        η⁻¹ • (z.1.cross z.2 + z.1.cross (z.1.cross (effectiveField ha D z.1)) + α • z.2)) :=
  rfl

/-- First component of `Dynamics.InertialLLG.illgSixDRHS` is `z.2`. -/
@[simp, grind =]
theorem illgSixDRHS_fst (ha : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ) (α η : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (illgSixDRHS ha D α η z).1 = z.2 := rfl

/-- Second component of `Dynamics.InertialLLG.illgSixDRHS`. -/
@[simp, grind =]
theorem illgSixDRHS_snd (ha : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ) (α η : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (illgSixDRHS ha D α η z).2 =
      -(‖z.2‖ ^ 2) • z.1 -
        η⁻¹ • (z.1.cross z.2 + z.1.cross (z.1.cross (effectiveField ha D z.1)) + α • z.2) :=
  rfl

/-- Smoothness (`ContDiff ℝ ⊤`) of `Dynamics.InertialLLG.illgSixDRHS ha D α η`. -/
theorem contDiff_illgSixDRHS (ha : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ) (α η : ℝ) :
    ContDiff ℝ ⊤ (illgSixDRHS ha D α η) := by
  let Z := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  have h1 : ContDiff ℝ ⊤ (fun z : Z ↦ -(‖z.2‖ ^ 2) • z.1) :=
    (contDiff_snd.norm_sq ℝ).neg.smul contDiff_fst
  have hcross1 : ContDiff ℝ ⊤ (fun z : Z ↦ z.1.cross z.2) :=
    contDiff_cross_comp contDiff_fst contDiff_snd
  have heff : ContDiff ℝ ⊤ (fun z : Z ↦ effectiveField ha D z.1) :=
    (contDiff_effectiveField ha D).comp contDiff_fst
  have hcross2 : ContDiff ℝ ⊤ (fun z : Z ↦ z.1.cross (z.1.cross (effectiveField ha D z.1))) :=
    contDiff_cross_comp contDiff_fst (contDiff_cross_comp contDiff_fst heff)
  have hαv : ContDiff ℝ ⊤ (fun z : Z ↦ α • z.2) :=
    (contDiff_const (c := α)).smul contDiff_snd
  have hsum : ContDiff ℝ ⊤ (fun z : Z ↦
      z.1.cross z.2 + z.1.cross (z.1.cross (effectiveField ha D z.1)) + α • z.2) :=
    (hcross1.add hcross2).add hαv
  have h2 : ContDiff ℝ ⊤ (fun z : Z ↦
      η⁻¹ • (z.1.cross z.2 + z.1.cross (z.1.cross (effectiveField ha D z.1)) + α • z.2)) :=
    (contDiff_const (c := η⁻¹)).smul hsum
  exact contDiff_snd.prodMk (h1.sub h2)

/-- Continuity of `Dynamics.InertialLLG.illgSixDRHS ha D α η`. -/
theorem continuous_illgSixDRHS (ha : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ) (α η : ℝ) :
    Continuous (illgSixDRHS ha D α η) :=
  (contDiff_illgSixDRHS ha D α η).continuous

/-- Tangent bundle $T\mathbb{S}^2$ embedded in $\mathbb{R}^3 \times \mathbb{R}^3$:
`{z | ‖z.1‖ = 1 ∧ ⟪z.1, z.2⟫_ℝ = 0}`. -/
def tangentSphere : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  {z | ‖z.1‖ = 1 ∧ ⟪z.1, z.2⟫_ℝ = 0}

/-- Definitional equation for `Dynamics.InertialLLG.tangentSphere`. -/
lemma tangentSphere_def :
    tangentSphere =
      {z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) | ‖z.1‖ = 1 ∧ ⟪z.1, z.2⟫_ℝ = 0} :=
  rfl

/-- Membership characterization for `Dynamics.InertialLLG.tangentSphere`. -/
@[simp, grind =]
theorem mem_tangentSphere_iff {z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} :
    z ∈ tangentSphere ↔ ‖z.1‖ = 1 ∧ ⟪z.1, z.2⟫_ℝ = 0 := Iff.rfl

/-- `Dynamics.InertialLLG.tangentSphere` is a closed subset of
`EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)`. -/
theorem isClosed_tangentSphere : IsClosed tangentSphere := by
  have h1 : IsClosed {z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) | ‖z.1‖ = 1} :=
    isClosed_eq (continuous_norm.comp continuous_fst) continuous_const
  have h2 :
      IsClosed {z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) | ⟪z.1, z.2⟫_ℝ = 0} :=
    isClosed_eq (continuous_fst.inner continuous_snd) continuous_const
  exact h1.inter h2

/-- Forward-time solution on `[0, ∞)` to the 6D first-order iLLG system,
with continuity on `[0, ∞)` and right-hand derivatives on `[t, ∞)` to support piecewise-continuous
switching fields `ha : ℝ → EuclideanSpace ℝ (Fin 3)`. -/
def IsILLGSixDSol (ha : ℝ → EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ) (α η : ℝ)
    (z : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : Prop :=
  ContinuousOn z (Ici 0) ∧
    ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt z (illgSixDRHS (ha t) D α η (z t)) (Ici t) t

/-- Definitional characterization of `Dynamics.InertialLLG.IsILLGSixDSol`. -/
theorem isILLGSixDSol_iff (ha : ℝ → EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ) (α η : ℝ)
    (z : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    IsILLGSixDSol ha D α η z ↔
      ContinuousOn z (Ici 0) ∧
        ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt z (illgSixDRHS (ha t) D α η (z t)) (Ici t) t :=
  Iff.rfl

/-- A continuous-on-`[0, ∞)` solution of an autonomous 6D iLLG system has full `Ici 0` derivatives
(two-sided for `t > 0` and right-hand at `t = 0`). -/
theorem hasDerivWithinAt_Ici_zero_of_isILLGSixDSol_const {h₀ : EuclideanSpace ℝ (Fin 3)}
    {D : Fin 3 → ℝ} {α η : ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hz : IsILLGSixDSol (fun _ ↦ h₀) D α η z) :
    ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt z (illgSixDRHS h₀ D α η (z t)) (Ici 0) t := by
  let F := fun r ↦ illgSixDRHS h₀ D α η (z r)
  have hF_cont : ContinuousOn F (Ici 0) := (continuous_illgSixDRHS h₀ D α η).comp_continuousOn hz.1
  intro t ht
  rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
  · exact hz.2 0 le_rfl
  · let T : ℝ := t + 1
    have hT : (0 : ℝ) ≤ T := by linarith
    have hF_Icc : ContinuousOn F (Icc 0 T) := hF_cont.mono fun _ hr ↦ hr.1
    have hint : IntegrableOn F (Icc 0 T) := hF_Icc.integrableOn_Icc
    have hPrim : ContinuousOn (fun s ↦ ∫ r in (0 : ℝ)..s, F r) (Icc 0 T) := by
      have h0 := intervalIntegral.continuousOn_primitive_interval (μ := volume)
        (by rwa [uIcc_of_le hT] : IntegrableOn F (uIcc 0 T))
      rwa [uIcc_of_le hT] at h0
    have hPrim_deriv : ∀ x ∈ Ico 0 T,
        HasDerivWithinAt (fun s ↦ ∫ r in (0 : ℝ)..s, F r) (F x) (Ici x) x := fun x hx ↦ by
      have hmem : Icc 0 T ∈ 𝓝[>] x := Icc_mem_nhdsGT_of_mem hx
      have hxsub : uIcc 0 x ⊆ Icc 0 T := by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2.le
      refine intervalIntegral.integral_hasDerivWithinAt_right
        (hint.mono_set hxsub).intervalIntegrable ?_
        ((hF_Icc x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin hmem)
      exact (hF_Icc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x).filter_mono
        (nhdsWithin_le_of_mem hmem)
    let g := fun s ↦ z s - z 0 - ∫ r in (0 : ℝ)..s, F r
    have hg_cont : ContinuousOn g (Icc 0 T) :=
      ((hz.1.mono Icc_subset_Ici_self).sub continuousOn_const).sub hPrim
    have hg_deriv : ∀ x ∈ Ico 0 T, HasDerivWithinAt g 0 (Ici x) x := fun x hx ↦ by
      have hd := ((hz.2 x (mem_Ici.mpr hx.1)).sub_const (z 0)).sub (hPrim_deriv x hx)
      exact (hd.congr (fun _ _ ↦ rfl) rfl).congr_deriv (sub_self (F x))
    have hg_zero : ∀ s ∈ Icc 0 T, g s = 0 :=
      eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := 0) hg_cont hg_deriv
        (by simp [g, intervalIntegral.integral_same]) (fun _ _ ↦ by simp)
    have hIcc_nhds : Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht_pos (lt_add_one t)
    have hz_eq_nhds : z =ᶠ[𝓝 t] fun s ↦ z 0 + ∫ r in (0 : ℝ)..s, F r := by
      filter_upwards [hIcc_nhds] with s hs
      exact eq_add_of_sub_eq' (sub_eq_zero.mp (hg_zero s hs))
    have hF_t_int : IntervalIntegrable F volume 0 t :=
      (hint.mono_set (by
        rw [uIcc_of_le ht_pos.le]
        exact Icc_subset_Icc_right (by linarith))).intervalIntegrable
    have hF_t_meas : StronglyMeasurableAtFilter F (𝓝 t) := by
      rw [← nhdsWithin_eq_nhds.mpr hIcc_nhds]
      exact hF_Icc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
    have hF_t_cont : ContinuousAt F t :=
      (hF_Icc t ⟨ht_pos.le, by linarith⟩).continuousAt hIcc_nhds
    have hInt_deriv : HasDerivAt (fun s ↦ z 0 + ∫ r in (0 : ℝ)..s, F r) (F t) t := by
      simpa using
        (intervalIntegral.integral_hasDerivAt_right hF_t_int hF_t_meas hF_t_cont).const_add (z 0)
    exact (hInt_deriv.congr_of_eventuallyEq hz_eq_nhds).hasDerivWithinAt

/-- Forward uniqueness on `[0, ∞)` for constant-field 6D iLLG solutions
via `ODE.eqOn_Ici_of_contDiffOn_open`. -/
theorem illgSixDSol_const_eqOn_Ici {h₀ : EuclideanSpace ℝ (Fin 3)} {D : Fin 3 → ℝ} {α η : ℝ}
    {z₁ z₂ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hz₁ : IsILLGSixDSol (fun _ ↦ h₀) D α η z₁)
    (hz₂ : IsILLGSixDSol (fun _ ↦ h₀) D α η z₂) (h0 : z₁ 0 = z₂ 0) :
    EqOn z₁ z₂ (Ici 0) :=
  ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ
    ((contDiff_illgSixDRHS h₀ D α η).contDiffOn.of_le le_top)
    (fun t ht ↦ ⟨mem_univ _, hasDerivWithinAt_Ici_zero_of_isILLGSixDSol_const hz₁ t ht⟩)
    (fun t ht ↦ ⟨mem_univ _, hasDerivWithinAt_Ici_zero_of_isILLGSixDSol_const hz₂ t ht⟩) h0

end ILLGEquations

/-! ### 3. Norm Conservation, $T\mathbb{S}^2$ Invariance, and Equivalence -/

section ConservationAndEquivalence

/-- Along any iLLG solution on `s`, the squared norm `‖m t‖ ^ 2` has zero derivative within `s`. -/
theorem hasDerivWithinAt_norm_sq_of_isILLGSolOn {ha : ℝ → EuclideanSpace ℝ (Fin 3)}
    {D : Fin 3 → ℝ} {α η : ℝ} {m v a : ℝ → EuclideanSpace ℝ (Fin 3)} {s : Set ℝ}
    (hsol : IsILLGSolOn ha D α η m v a s) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun r ↦ ‖m r‖ ^ 2) 0 s t := by
  obtain ⟨hm, -, hv⟩ := hsol t ht
  have hinner : ⟪m t, v t⟫_ℝ = 0 := by
    rw [hv, inner_neg_right, EuclideanSpace.inner_self_cross, neg_zero]
  simpa [hinner] using hm.norm_sq

/-- Norm conservation `‖m t‖ = ‖m 0‖` for `t ≥ 0` along any `IsILLGSol`. -/
theorem norm_eq_of_isILLGSol {ha : ℝ → EuclideanSpace ℝ (Fin 3)} {D : Fin 3 → ℝ} {α η : ℝ}
    {m v a : ℝ → EuclideanSpace ℝ (Fin 3)} (hsol : IsILLGSol ha D α η m v a)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) : ‖m t‖ = ‖m 0‖ := by
  have ht0 : 0 ≤ t := mem_Ici.mp ht
  have hcont : ContinuousOn (fun r ↦ ‖m r‖ ^ 2 - ‖m 0‖ ^ 2) (Icc 0 t) := by
    have hm_cont : ContinuousOn m (Icc 0 t) := fun r hr ↦
      (hsol r (mem_Ici.mpr hr.1)).1.continuousWithinAt.mono Icc_subset_Ici_self
    exact (hm_cont.norm.pow 2).sub continuousOn_const
  have hderiv : ∀ r ∈ Ico 0 t,
      HasDerivWithinAt (fun u ↦ ‖m u‖ ^ 2 - ‖m 0‖ ^ 2) 0 (Ici r) r := fun r hr ↦
    ((hasDerivWithinAt_norm_sq_of_isILLGSolOn hsol (mem_Ici.mpr hr.1)).mono
      (Ici_subset_Ici.mpr hr.1)).sub_const _
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := 0) hcont hderiv
    (sub_self _) (fun _ _ ↦ by simp) t ⟨ht0, le_rfl⟩
  have hsq : ‖m t‖ ^ 2 = ‖m 0‖ ^ 2 := sub_eq_zero.mp hzero
  nlinarith [norm_nonneg (m t), norm_nonneg (m 0)]

/-- Local tangent-sphere invariance on `[0, T]` for any continuous curve with right-derivative
satisfying the 6D iLLG vector field on `[0, T)` (with no continuity assumption on `ha`). -/
private lemma tangentSphere_invariant_on_Icc {ha : ℝ → EuclideanSpace ℝ (Fin 3)}
    {D : Fin 3 → ℝ} {α η : ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} {T : ℝ}
    (hz_cont : ContinuousOn z (Icc 0 T))
    (hz_deriv : ∀ r ∈ Ico 0 T,
      HasDerivWithinAt z (illgSixDRHS (ha r) D α η (z r)) (Ici r) r)
    (hz0 : z 0 ∈ tangentSphere) :
    ∀ t ∈ Icc 0 T, z t ∈ tangentSphere := by
  let m : ℝ → EuclideanSpace ℝ (Fin 3) := fun r ↦ (z r).1
  let v : ℝ → EuclideanSpace ℝ (Fin 3) := fun r ↦ (z r).2
  let φ : ℝ → ℝ × ℝ := fun r ↦ (‖m r‖ ^ 2 - 1, ⟪m r, v r⟫_ℝ)
  have hm_cont : ContinuousOn m (Icc 0 T) := continuous_fst.comp_continuousOn hz_cont
  have hv_cont : ContinuousOn v (Icc 0 T) := continuous_snd.comp_continuousOn hz_cont
  have hφ_cont : ContinuousOn φ (Icc 0 T) :=
    ((hm_cont.norm.pow 2).sub continuousOn_const).prodMk (hm_cont.inner hv_cont)
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn (hv_cont.norm.pow 2)).bddAbove
  let K : ℝ := max 2 (M + |α * η⁻¹|)
  let φ' : ℝ → ℝ × ℝ := fun r ↦
    (2 * ⟪m r, v r⟫_ℝ, -(‖v r‖ ^ 2) * (‖m r‖ ^ 2 - 1) - (α * η⁻¹) * ⟪m r, v r⟫_ℝ)
  have hφ_deriv : ∀ r ∈ Ico 0 T, HasDerivWithinAt φ (φ' r) (Ici r) r := fun r hr ↦ by
    have hzr := hz_deriv r hr
    have hm_d : HasDerivWithinAt m (v r) (Ici r) r :=
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.comp_hasDerivWithinAt r hzr
    have hv_d : HasDerivWithinAt v ((illgSixDRHS (ha r) D α η (z r)).2) (Ici r) r :=
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.comp_hasDerivWithinAt r hzr
    have hinner_eq : ⟪m r, (illgSixDRHS (ha r) D α η (z r)).2⟫_ℝ + ⟪v r, v r⟫_ℝ =
        -(‖v r‖ ^ 2) * (‖m r‖ ^ 2 - 1) - (α * η⁻¹) * ⟪m r, v r⟫_ℝ := by
      rw [illgSixDRHS_snd, inner_sub_right, inner_smul_right, inner_smul_right, inner_add_right,
        inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        EuclideanSpace.inner_self_cross, EuclideanSpace.inner_self_cross]
      ring
    exact (hm_d.norm_sq.sub_const 1).prodMk ((hm_d.inner ℝ hv_d).congr_deriv hinner_eq)
  have hφ_bound : ∀ r ∈ Ico 0 T, ‖φ' r‖ ≤ K * ‖φ r‖ := fun r hr ↦ by
    have hvr : ‖v r‖ ^ 2 ≤ M := hM ⟨r, Ico_subset_Icc_self hr, rfl⟩
    have hM0 : 0 ≤ M := (sq_nonneg ‖v r‖).trans hvr
    have hphi1 : |‖m r‖ ^ 2 - 1| ≤ ‖φ r‖ := by
      simp [φ, Real.norm_eq_abs]
    have hphi2 : |⟪m r, v r⟫_ℝ| ≤ ‖φ r‖ := by
      simp [φ, Real.norm_eq_abs]
    have hnorm1 : |(φ' r).1| ≤ K * ‖φ r‖ := by
      calc |(φ' r).1| = 2 * |⟪m r, v r⟫_ℝ| := by
            dsimp [φ']; rw [abs_mul, abs_of_nonneg (by positivity)]
        _ ≤ K * ‖φ r‖ := mul_le_mul (le_max_left _ _) hphi2 (abs_nonneg _) (by positivity)
    have hnorm2 : |(φ' r).2| ≤ K * ‖φ r‖ := by
      calc |(φ' r).2|
          = |-(‖v r‖ ^ 2 * (‖m r‖ ^ 2 - 1) + (α * η⁻¹) * ⟪m r, v r⟫_ℝ)| := by
              dsimp [φ']; congr 1; ring
        _ ≤ ‖v r‖ ^ 2 * |‖m r‖ ^ 2 - 1| + |α * η⁻¹| * |⟪m r, v r⟫_ℝ| := by
              rw [abs_neg]
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
        _ ≤ M * ‖φ r‖ + |α * η⁻¹| * ‖φ r‖ := by gcongr
        _ = (M + |α * η⁻¹|) * ‖φ r‖ := by ring
        _ ≤ K * ‖φ r‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    simpa [Prod.norm_def, Real.norm_eq_abs] using max_le hnorm1 hnorm2
  have hφ0 : φ 0 = 0 := by
    have h0 := mem_tangentSphere_iff.mp hz0
    ext <;> simp [φ, m, v, h0.1, h0.2]
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hφ_cont hφ_deriv hφ0 hφ_bound
  intro t ht
  have hφt := hzero t ht
  exact mem_tangentSphere_iff.mpr
    ⟨by nlinarith [norm_nonneg (m t), show ‖m t‖ ^ 2 - 1 = 0 from congrArg Prod.fst hφt],
     congrArg Prod.snd hφt⟩

/-- **Tangent-sphere invariance** (`T\mathbb{S}^2` invariance): for any applied field
`ha : ℝ → EuclideanSpace ℝ (Fin 3)` (with no continuity assumption), if `z 0 ∈ tangentSphere`
and `IsILLGSixDSol ha D α η z`, then `z t ∈ tangentSphere` for all `t ≥ 0`. -/
theorem tangentSphere_invariant_of_isILLGSixDSol {ha : ℝ → EuclideanSpace ℝ (Fin 3)}
    {D : Fin 3 → ℝ} {α η : ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hz0 : z 0 ∈ tangentSphere) (hz : IsILLGSixDSol ha D α η z) :
    ∀ t ∈ Ici (0 : ℝ), z t ∈ tangentSphere := fun t ht ↦
  tangentSphere_invariant_on_Icc (hz.1.mono Icc_subset_Ici_self)
    (fun r hr ↦ hz.2 r (mem_Ici.mpr hr.1)) hz0 t ⟨mem_Ici.mp ht, le_rfl⟩

private lemma inner_accel_eq_neg_norm_sq {m v a : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (ht : t ∈ Ici (0 : ℝ)) (hm_d : HasDerivWithinAt m (v t) (Ici t) t)
    (hv_d : HasDerivWithinAt v (a t) (Ici t) t)
    (horth : ∀ s ∈ Ici (0 : ℝ), ⟪m s, v s⟫_ℝ = 0) :
    ⟪m t, a t⟫_ℝ = -(‖v t‖ ^ 2) := by
  have h0 : HasDerivWithinAt (fun r ↦ ⟪m r, v r⟫_ℝ) 0 (Ici t) t := by
    refine (hasDerivWithinAt_const t (Ici t) (0 : ℝ)).congr_of_eventuallyEq ?_ (horth t ht)
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact horth r (mem_Ici.mpr ((mem_Ici.mp ht).trans (mem_Ici.mp hr)))
  have heq : 0 = ⟪m t, a t⟫_ℝ + ⟪v t, v t⟫_ℝ :=
    (h0.derivWithin (uniqueDiffWithinAt_Ici t)).symm.trans
      ((hm_d.inner ℝ hv_d).derivWithin (uniqueDiffWithinAt_Ici t))
  rw [real_inner_self_eq_norm_sq] at heq
  linarith

private lemma illg_cross_eq_iff_illgSixDRHS_snd {ha : EuclideanSpace ℝ (Fin 3)} {D : Fin 3 → ℝ}
    {α η : ℝ} (hη : η ≠ 0) {m v a : EuclideanSpace ℝ (Fin 3)}
    (hm : ‖m‖ = 1) (hmv : ⟪m, v⟫_ℝ = 0) (hma : ⟪m, a⟫_ℝ = -(‖v‖ ^ 2)) :
    v = -(m.cross (effectiveField ha D m - α • v - η • a)) ↔
      a = (illgSixDRHS ha D α η (m, v)).2 := by
  have hmm : ⟪m, m⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hm, one_pow]
  have hmc_v : m.cross (m.cross v) = -v := by
    rw [EuclideanSpace.cross_cross_right, hmv, hmm, zero_smul, one_smul, zero_sub]
  have hmc_a : m.cross (m.cross a) = -(‖v‖ ^ 2) • m - a := by
    rw [EuclideanSpace.cross_cross_right, hma, hmm, one_smul]
  have hneg_cross : ∀ w : EuclideanSpace ℝ (Fin 3), m.cross (-w) = -(m.cross w) := fun w ↦ by
    simpa only [neg_one_smul] using EuclideanSpace.cross_smul_right (-1 : ℝ) m w
  constructor
  · intro hv
    have hcross : m.cross v =
        -(m.cross (m.cross (effectiveField ha D m)) -
          α • m.cross (m.cross v) - η • m.cross (m.cross a)) := by
      have hc := congrArg (m.cross ·) hv
      rw [hneg_cross] at hc
      simpa only [sub_eq_add_neg, EuclideanSpace.cross_add_right, EuclideanSpace.cross_smul_right,
        hneg_cross, neg_neg] using hc
    rw [hmc_v, hmc_a] at hcross
    have hηa : η • a = -(η * ‖v‖ ^ 2) • m -
        (m.cross v + m.cross (m.cross (effectiveField ha D m)) + α • v) := by
      have h1 : m.cross v + m.cross (m.cross (effectiveField ha D m)) + α • v + η • a +
          (η * ‖v‖ ^ 2) • m = 0 := by
        rw [hcross]; module
      calc η • a = η • a - (m.cross v + m.cross (m.cross (effectiveField ha D m)) + α • v +
            η • a + (η * ‖v‖ ^ 2) • m) := by rw [h1, sub_zero]
        _ = -(η * ‖v‖ ^ 2) • m -
              (m.cross v + m.cross (m.cross (effectiveField ha D m)) + α • v) := by module
    have hdiv := congrArg (η⁻¹ • ·) hηa
    have hlhs : η⁻¹ • (η • a) = a := by rw [smul_smul, inv_mul_cancel₀ hη, one_smul]
    rw [hlhs] at hdiv
    rw [hdiv, illgSixDRHS_snd, smul_sub, smul_smul]
    simp only [mul_neg, inv_mul_cancel_left₀ hη, neg_smul]
  · intro ha_eq
    rw [illgSixDRHS_snd] at ha_eq
    have hηa : η • a = -(η * ‖v‖ ^ 2) • m -
        (m.cross v + m.cross (m.cross (effectiveField ha D m)) + α • v) := by
      have hmul := congrArg (η • ·) ha_eq
      rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hη, one_smul] at hmul
      rw [hmul]
      module
    have heff : effectiveField ha D m - α • v - η • a =
        effectiveField ha D m + (η * ‖v‖ ^ 2) • m + m.cross v +
          m.cross (m.cross (effectiveField ha D m)) := by
      rw [hηa]; module
    have hm_eff : m.cross (m.cross (m.cross (effectiveField ha D m))) =
        -(m.cross (effectiveField ha D m)) := by
      rw [EuclideanSpace.cross_cross_right, EuclideanSpace.inner_self_cross, hmm, zero_smul,
        one_smul, zero_sub]
    rw [heff]
    simp only [EuclideanSpace.cross_add_right, EuclideanSpace.cross_smul_right,
      EuclideanSpace.cross_self, smul_zero, add_zero, hmc_v, hm_eff]
    module

/-- Forward right-derivative iLLG solutions yield 6D solutions in `tangentSphere`. -/
theorem isILLGRightSol_to_isILLGSixDSol {ha : ℝ → EuclideanSpace ℝ (Fin 3)} {D : Fin 3 → ℝ}
    {α η : ℝ} {m v a : ℝ → EuclideanSpace ℝ (Fin 3)} (hη : η ≠ 0) (hm0 : ‖m 0‖ = 1)
    (hm_cont : ContinuousOn m (Ici 0)) (hv_cont : ContinuousOn v (Ici 0))
    (hsol : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt m (v t) (Ici t) t ∧
      HasDerivWithinAt v (a t) (Ici t) t ∧
      v t = -((m t).cross (effectiveField (ha t) D (m t) - α • v t - η • a t))) :
    IsILLGSixDSol ha D α η (fun t ↦ (m t, v t)) ∧
      (m 0, v 0) ∈ tangentSphere ∧
      ∀ t ∈ Ici (0 : ℝ), a t = (illgSixDRHS (ha t) D α η (m t, v t)).2 := by
  have hm_norm : ∀ t ∈ Ici (0 : ℝ), ‖m t‖ = 1 := fun t ht ↦ by
    have hderiv : ∀ r ∈ Ico 0 t, HasDerivWithinAt (fun u ↦ ‖m u‖ ^ 2 - 1) 0 (Ici r) r := by
      intro r hr
      obtain ⟨hmr, -, hvr⟩ := hsol r (mem_Ici.mpr hr.1)
      have hinner : ⟪m r, v r⟫_ℝ = 0 := by
        rw [hvr, inner_neg_right, EuclideanSpace.inner_self_cross, neg_zero]
      simpa [hinner] using hmr.norm_sq.sub_const 1
    have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := 0)
      (((hm_cont.mono Icc_subset_Ici_self).norm.pow 2).sub continuousOn_const) hderiv
      (by simp [hm0]) (fun _ _ ↦ by simp) t ⟨mem_Ici.mp ht, le_rfl⟩
    have hsq : ‖m t‖ ^ 2 = 1 := sub_eq_zero.mp hzero
    nlinarith [norm_nonneg (m t)]
  have hmv_orth : ∀ t ∈ Ici (0 : ℝ), ⟪m t, v t⟫_ℝ = 0 := fun t ht ↦ by
    rw [(hsol t ht).2.2, inner_neg_right, EuclideanSpace.inner_self_cross, neg_zero]
  have ha_eq : ∀ t ∈ Ici (0 : ℝ), a t = (illgSixDRHS (ha t) D α η (m t, v t)).2 := fun t ht ↦
    (illg_cross_eq_iff_illgSixDRHS_snd hη (hm_norm t ht) (hmv_orth t ht)
      (inner_accel_eq_neg_norm_sq ht (hsol t ht).1 (hsol t ht).2.1 hmv_orth)).mp
      (hsol t ht).2.2
  refine ⟨⟨hm_cont.prodMk hv_cont, fun t ht ↦ ?_⟩,
    mem_tangentSphere_iff.mpr ⟨hm0, hmv_orth 0 le_rfl⟩, ha_eq⟩
  have hrhs : (v t, a t) = illgSixDRHS (ha t) D α η (m t, v t) := Prod.ext rfl (ha_eq t ht)
  rw [← hrhs]
  exact (hsol t ht).1.prodMk (hsol t ht).2.1

/-- Every `IsILLGSol` with `‖m 0‖ = 1` and `η ≠ 0` gives an `IsILLGSixDSol` starting in
`tangentSphere` whose acceleration matches `(illgSixDRHS ...).2`. -/
theorem isILLGSixDSol_of_isILLGSol {ha : ℝ → EuclideanSpace ℝ (Fin 3)} {D : Fin 3 → ℝ}
    {α η : ℝ} {m v a : ℝ → EuclideanSpace ℝ (Fin 3)} (hη : η ≠ 0) (hm0 : ‖m 0‖ = 1)
    (hsol : IsILLGSol ha D α η m v a) :
    IsILLGSixDSol ha D α η (fun t ↦ (m t, v t)) ∧
      (m 0, v 0) ∈ tangentSphere ∧
      ∀ t ∈ Ici (0 : ℝ), a t = (illgSixDRHS (ha t) D α η (m t, v t)).2 :=
  isILLGRightSol_to_isILLGSixDSol hη hm0
    (fun t ht ↦ (hsol t ht).1.continuousWithinAt)
    (fun t ht ↦ (hsol t ht).2.1.continuousWithinAt)
    (fun t ht ↦ ⟨(hsol t ht).1.mono (Ici_subset_Ici.mpr ht),
      (hsol t ht).2.1.mono (Ici_subset_Ici.mpr ht), (hsol t ht).2.2⟩)

/-- Every 6D solution starting in `tangentSphere` with `η ≠ 0` satisfies the right-derivative
iLLG equation at every `t ≥ 0`. -/
theorem isILLGRightSol_of_isILLGSixDSol {ha : ℝ → EuclideanSpace ℝ (Fin 3)} {D : Fin 3 → ℝ}
    {α η : ℝ} (hη : η ≠ 0)
    {z : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} (hz0 : z 0 ∈ tangentSphere)
    (hz : IsILLGSixDSol ha D α η z) :
    ContinuousOn (fun t ↦ (z t).1) (Ici 0) ∧
      ContinuousOn (fun t ↦ (z t).2) (Ici 0) ∧
      ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun s ↦ (z s).1) (z t).2 (Ici t) t ∧
        HasDerivWithinAt (fun s ↦ (z s).2) (illgSixDRHS (ha t) D α η (z t)).2 (Ici t) t ∧
        (z t).2 = -((z t).1.cross
          (effectiveField (ha t) D (z t).1 - α • (z t).2 -
            η • (illgSixDRHS (ha t) D α η (z t)).2)) := by
  have hinv := tangentSphere_invariant_of_isILLGSixDSol hz0 hz
  refine ⟨continuous_fst.comp_continuousOn hz.1, continuous_snd.comp_continuousOn hz.1,
    fun t ht ↦ ?_⟩
  have hzd := hz.2 t ht
  have hmd : HasDerivWithinAt (fun s ↦ (z s).1) (z t).2 (Ici t) t :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.comp_hasDerivWithinAt t hzd
  have hvd : HasDerivWithinAt (fun s ↦ (z s).2) (illgSixDRHS (ha t) D α η (z t)).2 (Ici t) t :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.comp_hasDerivWithinAt t hzd
  have hma := inner_accel_eq_neg_norm_sq (a := fun s ↦ (illgSixDRHS (ha s) D α η (z s)).2)
    ht hmd hvd (fun s hs ↦ (hinv s hs).2)
  exact ⟨hmd, hvd, (illg_cross_eq_iff_illgSixDRHS_snd hη (hinv t ht).1 (hinv t ht).2 hma).mpr rfl⟩

/-- For constant applied field `h₀`, every `IsILLGSixDSol` starting in `tangentSphere` with
`η ≠ 0` gives an `IsILLGSol (fun _ ↦ h₀) D α η` ( ↔ ). -/
theorem isILLGSol_of_isILLGSixDSol {h₀ : EuclideanSpace ℝ (Fin 3)} {D : Fin 3 → ℝ} {α η : ℝ}
    (hη : η ≠ 0) {z : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hz0 : z 0 ∈ tangentSphere) (hz : IsILLGSixDSol (fun _ ↦ h₀) D α η z) :
    IsILLGSol (fun _ ↦ h₀) D α η (fun t ↦ (z t).1) (fun t ↦ (z t).2)
      (fun t ↦ (illgSixDRHS h₀ D α η (z t)).2) := by
  have hright := isILLGRightSol_of_isILLGSixDSol hη hz0 hz
  intro t ht
  have hzd := hasDerivWithinAt_Ici_zero_of_isILLGSixDSol_const hz t ht
  have hmd : HasDerivWithinAt (fun s ↦ (z s).1) (z t).2 (Ici 0) t :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.comp_hasDerivWithinAt t hzd
  have hvd : HasDerivWithinAt (fun s ↦ (z s).2) (illgSixDRHS h₀ D α η (z t)).2 (Ici 0) t :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.comp_hasDerivWithinAt t hzd
  exact ⟨hmd, hvd, (hright.2.2 t ht).2.2⟩

/-- Bidirectional equivalence between right-derivative iLLG solutions and 6D iLLG solutions on
`tangentSphere` for arbitrary time-varying `ha : ℝ → EuclideanSpace ℝ (Fin 3)`. -/
theorem isILLGRightSol_iff_isILLGSixDSol {ha : ℝ → EuclideanSpace ℝ (Fin 3)} {D : Fin 3 → ℝ}
    {α η : ℝ} (hη : η ≠ 0) {m v a : ℝ → EuclideanSpace ℝ (Fin 3)} (hm0 : ‖m 0‖ = 1)
    (ha_eq : ∀ t ∈ Ici (0 : ℝ), a t = (illgSixDRHS (ha t) D α η (m t, v t)).2) :
    (ContinuousOn m (Ici 0) ∧ ContinuousOn v (Ici 0) ∧
      ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt m (v t) (Ici t) t ∧
        HasDerivWithinAt v (a t) (Ici t) t ∧
        v t = -((m t).cross (effectiveField (ha t) D (m t) - α • v t - η • a t))) ↔
      IsILLGSixDSol ha D α η (fun t ↦ (m t, v t)) ∧ (m 0, v 0) ∈ tangentSphere := by
  constructor
  · rintro ⟨hmc, hvc, hsol⟩
    have hres := isILLGRightSol_to_isILLGSixDSol hη hm0 hmc hvc hsol
    exact ⟨hres.1, hres.2.1⟩
  · rintro ⟨hz, hz0⟩
    have hres := isILLGRightSol_of_isILLGSixDSol (z := fun t ↦ (m t, v t)) hη hz0 hz
    refine ⟨hres.1, hres.2.1, fun t ht ↦ ?_⟩
    rw [ha_eq t ht]
    exact hres.2.2 t ht

/-- Bidirectional equivalence between `IsILLGSol` and `IsILLGSixDSol` starting in `tangentSphere`
for constant applied field `h₀` ( ↔ ). -/
theorem isILLGSol_iff_isILLGSixDSol {h₀ : EuclideanSpace ℝ (Fin 3)} {D : Fin 3 → ℝ}
    {α η : ℝ} (hη : η ≠ 0) {m v a : ℝ → EuclideanSpace ℝ (Fin 3)} (hm0 : ‖m 0‖ = 1)
    (ha_eq : ∀ t ∈ Ici (0 : ℝ), a t = (illgSixDRHS h₀ D α η (m t, v t)).2) :
    IsILLGSol (fun _ ↦ h₀) D α η m v a ↔
      IsILLGSixDSol (fun _ ↦ h₀) D α η (fun t ↦ (m t, v t)) ∧ (m 0, v 0) ∈ tangentSphere := by
  constructor
  · intro hsol
    have hres := isILLGSixDSol_of_isILLGSol hη hm0 hsol
    exact ⟨hres.1, hres.2.1⟩
  · rintro ⟨hz, hz0⟩
    have hsol := isILLGSol_of_isILLGSixDSol (z := fun t ↦ (m t, v t)) hη hz0 hz
    intro t ht
    rw [ha_eq t ht]
    exact hsol t ht

end ConservationAndEquivalence

/-! ### 4. Energy Functional and Dissipation Balance -/

section EnergyAndDissipation

/-- Anisotropy-plus-Zeeman potential energy
`h(m) = (1 / 2) * (∑ j, D j * m j ^ 2 - D 0) - ⟪ha, m⟫_ℝ`. -/
noncomputable def potentialEnergy (ha : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ)
    (m : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * (∑ j : Fin 3, D j * m j ^ 2 - D 0) - ⟪ha, m⟫_ℝ

/-- Definitional equation for `Dynamics.InertialLLG.potentialEnergy`. -/
lemma potentialEnergy_def (ha : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ)
    (m : EuclideanSpace ℝ (Fin 3)) :
    potentialEnergy ha D m = (1 / 2 : ℝ) * (∑ j : Fin 3, D j * m j ^ 2 - D 0) - ⟪ha, m⟫_ℝ :=
  rfl

/-- Total inertial free energy `W(m, v) = (η / 2) * ‖v‖ ^ 2 + h(m)`. -/
noncomputable def freeEnergy (ha : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ) (η : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (η / 2) * ‖z.2‖ ^ 2 + potentialEnergy ha D z.1

/-- Definitional equation for `Dynamics.InertialLLG.freeEnergy`. -/
lemma freeEnergy_def (ha : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ) (η : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    freeEnergy ha D η z = (η / 2) * ‖z.2‖ ^ 2 + potentialEnergy ha D z.1 := rfl

/-- Zero-velocity specialization of `Dynamics.InertialLLG.freeEnergy`. -/
@[simp, grind =]
theorem freeEnergy_mk_zero (ha : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ) (η : ℝ)
    (m : EuclideanSpace ℝ (Fin 3)) :
    freeEnergy ha D η (m, 0) = potentialEnergy ha D m := by
  simp [freeEnergy_def]

/-- Continuity of `Dynamics.InertialLLG.potentialEnergy ha D`. -/
theorem continuous_potentialEnergy (ha : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ) :
    Continuous (potentialEnergy ha D) := by
  unfold potentialEnergy
  simp_rw [Fin.sum_univ_three]
  refine (continuous_const.mul (((continuous_const.mul
    (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).pow 2)).add
    (continuous_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous).pow 2))).add
    (continuous_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous).pow 2)) |>.sub
    continuous_const)).sub (continuous_const.inner continuous_id)

/-- Continuity of `Dynamics.InertialLLG.freeEnergy ha D η`. -/
theorem continuous_freeEnergy (ha : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ) (η : ℝ) :
    Continuous (freeEnergy ha D η) := by
  unfold freeEnergy
  exact (continuous_const.mul ((continuous_norm.comp continuous_snd).pow 2)).add
    ((continuous_potentialEnergy ha D).comp continuous_fst)

/-- Zero-field potential energy on the unit sphere `‖m‖ = 1` reduces to
`(1 / 2) * ((D 1 - D 0) * m 1 ^ 2 + (D 2 - D 0) * m 2 ^ 2)`. -/
theorem zeroField_potentialEnergy_eq {D : Fin 3 → ℝ} {m : EuclideanSpace ℝ (Fin 3)}
    (hm : ‖m‖ = 1) :
    potentialEnergy 0 D m = (1 / 2 : ℝ) * ((D 1 - D 0) * m 1 ^ 2 + (D 2 - D 0) * m 2 ^ 2) := by
  have hnorm_sq : m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq m
    rw [hm, one_pow, Fin.sum_univ_three] at h
    linarith
  rw [potentialEnergy_def, inner_zero_left, sub_zero, Fin.sum_univ_three]
  have hm0 : m 0 ^ 2 = 1 - m 1 ^ 2 - m 2 ^ 2 := by linarith
  rw [hm0]
  ring

private lemma sum_mul_basisFun_sq (D : Fin 3 → ℝ) (j : Fin 3) :
    ∑ k : Fin 3, D k * ((EuclideanSpace.basisFun (Fin 3) ℝ j) k) ^ 2 = D j := by
  rw [EuclideanSpace.basisFun_apply]
  fin_cases j <;> simp [EuclideanSpace.single, PiLp.single_apply]

/-- Potential energy evaluated at `EuclideanSpace.single j 1`. -/
@[simp, grind =]
theorem potentialEnergy_single (ha : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ) (j : Fin 3) :
    potentialEnergy ha D (EuclideanSpace.single j 1) = (D j - D 0) / 2 - ha j := by
  have heq : (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) =
      EuclideanSpace.basisFun (Fin 3) ℝ j := by rw [EuclideanSpace.basisFun_apply]
  rw [heq, potentialEnergy_def, EuclideanSpace.inner_basisFun_real, sum_mul_basisFun_sq]
  ring

/-- Potential energy evaluated at `-EuclideanSpace.single j 1`. -/
@[simp, grind =]
theorem potentialEnergy_neg_single (ha : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ) (j : Fin 3) :
    potentialEnergy ha D (-EuclideanSpace.single j (1 : ℝ)) = (D j - D 0) / 2 + ha j := by
  have heq : -(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) =
      -(EuclideanSpace.basisFun (Fin 3) ℝ j) := by rw [EuclideanSpace.basisFun_apply]
  rw [heq, potentialEnergy_def, inner_neg_right, EuclideanSpace.inner_basisFun_real,
    sub_neg_eq_add]
  have hsq : ∀ k : Fin 3, ((-(EuclideanSpace.basisFun (Fin 3) ℝ j)) k) ^ 2 =
      ((EuclideanSpace.basisFun (Fin 3) ℝ j) k) ^ 2 := fun k ↦ by
    simp [PiLp.neg_apply]
  simp_rw [hsq, sum_mul_basisFun_sq]
  ring

/-- Potential energy evaluated at basis vector `+e_j`. -/
theorem potentialEnergy_basisFun (ha : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ) (j : Fin 3) :
    potentialEnergy ha D (EuclideanSpace.basisFun (Fin 3) ℝ j) = (D j - D 0) / 2 - ha j := by
  simp only [EuclideanSpace.basisFun_apply, potentialEnergy_single]

/-- Potential energy evaluated at basis vector `-e_j`. -/
theorem potentialEnergy_neg_basisFun (ha : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ) (j : Fin 3) :
    potentialEnergy ha D (-(EuclideanSpace.basisFun (Fin 3) ℝ j)) = (D j - D 0) / 2 + ha j := by
  simp only [EuclideanSpace.basisFun_apply, potentialEnergy_neg_single]

/-- General lower bound for `potentialEnergy ha D` on the unit sphere `Metric.sphere 0 1`. -/
theorem potentialEnergy_ge_of_mem_sphere (ha : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ)
    {m : EuclideanSpace ℝ (Fin 3)} (hm : m ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (1 / 2 : ℝ) * (min (D 0) (min (D 1) (D 2)) - D 0) - ‖ha‖ ≤ potentialEnergy ha D m := by
  rw [mem_sphere_zero_iff_norm] at hm
  let dMin := min (D 0) (min (D 1) (D 2))
  have hd : ∀ j : Fin 3, dMin ≤ D j := fun j ↦ by
    fin_cases j
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hsum_sq : ∑ j : Fin 3, m j ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hm, one_pow]
  have hsum_ge : dMin ≤ ∑ j : Fin 3, D j * m j ^ 2 := by
    calc dMin = ∑ j : Fin 3, dMin * m j ^ 2 := by rw [← Finset.mul_sum, hsum_sq, mul_one]
      _ ≤ ∑ j : Fin 3, D j * m j ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hd j) (sq_nonneg _)
  have hinner : ⟪ha, m⟫_ℝ ≤ ‖ha‖ :=
    (le_abs_self _).trans ((abs_real_inner_le_norm ha m).trans (by rw [hm, mul_one]))
  rw [potentialEnergy_def]
  linarith

/-- Under `IsEasyAxis D`, `potentialEnergy ha D m ≥ -‖ha‖` on `Metric.sphere 0 1`. -/
theorem potentialEnergy_ge_neg_norm_of_isEasyAxis {ha : EuclideanSpace ℝ (Fin 3)} {D : Fin 3 → ℝ}
    (hD : IsEasyAxis D) {m : EuclideanSpace ℝ (Fin 3)}
    (hm : m ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    -‖ha‖ ≤ potentialEnergy ha D m := by
  have hdmin : min (D 0) (min (D 1) (D 2)) = D 0 :=
    min_eq_left (le_min hD.1.le (hD.1.trans hD.2).le)
  have h := potentialEnergy_ge_of_mem_sphere ha D hm
  rw [hdmin, sub_self, mul_zero, zero_sub] at h
  exact h

/-- Energy-balance right-derivative formula : along any right-differentiable
solution of `illgSixDRHS ha D α η` passing through `z t ∈ tangentSphere` with `η ≠ 0`,
`d/dt W(z(s)) = -α * ‖v(t)‖ ^ 2`. -/
theorem hasDerivWithinAt_freeEnergy_of_tangentSphere {ha : EuclideanSpace ℝ (Fin 3)}
    {D : Fin 3 → ℝ} {α η : ℝ} (hη : η ≠ 0)
    {z : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hzt : z t ∈ tangentSphere)
    (hzd : HasDerivWithinAt z (illgSixDRHS ha D α η (z t)) (Ici t) t) :
    HasDerivWithinAt (fun s ↦ freeEnergy ha D η (z s)) (-α * ‖(z t).2‖ ^ 2) (Ici t) t := by
  let m : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ (z s).1
  let v : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ (z s).2
  have hmd : HasDerivWithinAt m (v t) (Ici t) t :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.comp_hasDerivWithinAt t hzd
  have hvd : HasDerivWithinAt v ((illgSixDRHS ha D α η (z t)).2) (Ici t) t :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.comp_hasDerivWithinAt t hzd
  have hsum : HasDerivWithinAt (fun s ↦ ∑ j : Fin 3, D j * (m s j) ^ 2)
      (∑ j : Fin 3, D j * (2 * (m t j) ^ 1 * v t j)) (Ici t) t := by
    have hterm : ∀ j : Fin 3,
        HasDerivWithinAt (fun s ↦ D j * (m s j) ^ 2) (D j * (2 * (m t j) ^ 1 * v t j))
          (Ici t) t := fun j ↦ by
      have hmj : HasDerivWithinAt (fun s ↦ m s j) (v t j) (Ici t) t :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivWithinAt t hmd
      exact (hmj.pow 2).const_mul (D j)
    exact HasDerivWithinAt.fun_sum fun j _ ↦ hterm j
  have hpot : HasDerivWithinAt (fun s ↦ potentialEnergy ha D (m s))
      ((1 / 2 : ℝ) * (∑ j : Fin 3, D j * (2 * (m t j) ^ 1 * v t j)) - ⟪ha, v t⟫_ℝ) (Ici t) t := by
    unfold potentialEnergy
    exact ((hsum.sub_const (D 0)).const_mul (1 / 2)).sub
      ((innerSL ℝ ha).hasFDerivAt.comp_hasDerivWithinAt t hmd)
  have hmt_norm : ‖m t‖ = 1 := (mem_tangentSphere_iff.mp hzt).1
  have hvt_m : ⟪v t, m t⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact (mem_tangentSphere_iff.mp hzt).2
  have hmm : ⟪m t, m t⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hmt_norm, one_pow]
  have htriple : ⟪v t, (m t).cross ((m t).cross (effectiveField ha D (m t)))⟫_ℝ =
      -⟪v t, effectiveField ha D (m t)⟫_ℝ := by
    rw [EuclideanSpace.cross_cross_right, hmm, one_smul, inner_sub_right, inner_smul_right,
      hvt_m, mul_zero, zero_sub]
  have hkin_val : (η / 2) * (2 * ⟪v t, (illgSixDRHS ha D α η (z t)).2⟫_ℝ) =
      ⟪v t, effectiveField ha D (m t)⟫_ℝ - α * ‖v t‖ ^ 2 := by
    rw [illgSixDRHS_snd, inner_sub_right, inner_smul_right, inner_smul_right, inner_add_right,
      inner_add_right, inner_smul_right, hvt_m, EuclideanSpace.inner_cross_self,
      htriple, real_inner_self_eq_norm_sq]
    have hη_mul : η / 2 * (2 * (-(‖v t‖ ^ 2) * 0 -
        η⁻¹ * (0 + -⟪v t, effectiveField ha D (m t)⟫_ℝ + α * ‖v t‖ ^ 2))) =
        (η * η⁻¹) * (⟪v t, effectiveField ha D (m t)⟫_ℝ - α * ‖v t‖ ^ 2) := by ring
    rw [hη_mul, mul_inv_cancel₀ hη, one_mul]
  have hpot_val : (1 / 2 : ℝ) * (∑ j : Fin 3, D j * (2 * (m t j) ^ 1 * v t j)) - ⟪ha, v t⟫_ℝ =
      -⟪v t, effectiveField ha D (m t)⟫_ℝ := by
    have hdiag_inner : ∑ j : Fin 3, D j * (m t j) * v t j = ⟪v t, diagMulVec D (m t)⟫_ℝ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [diagMulVec_apply, mul_assoc]
    have hsum_eq : (1 / 2 : ℝ) * (∑ j : Fin 3, D j * (2 * (m t j) ^ 1 * v t j)) =
        ∑ j : Fin 3, D j * (m t j) * v t j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_eq, hdiag_inner, real_inner_comm (v t) ha, effectiveField_def, inner_sub_right]
    ring
  have htot := (hvd.norm_sq.const_mul (η / 2)).add hpot
  rw [hkin_val, hpot_val] at htot
  exact htot.congr_deriv (by ring)

/-- For `0 ≤ α`, `freeEnergy ha D η` is antitone on `[0, ∞)` along any constant-field solution
starting in `tangentSphere` with `η ≠ 0`. -/
theorem antitoneOn_freeEnergy_of_isILLGSixDSol {ha : EuclideanSpace ℝ (Fin 3)} {D : Fin 3 → ℝ}
    {α η : ℝ} (hα : 0 ≤ α) (hη : η ≠ 0)
    {z : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hz0 : z 0 ∈ tangentSphere) (hz : IsILLGSixDSol (fun _ ↦ ha) D α η z) :
    AntitoneOn (fun t ↦ freeEnergy ha D η (z t)) (Ici 0) := by
  have hinv := tangentSphere_invariant_of_isILLGSixDSol hz0 hz
  exact PaperLib.Dynamics.antitoneOn_Ici_of_hasDerivWithinAt_nonpos
    ((continuous_freeEnergy ha D η).comp_continuousOn hz.1)
    (fun t ht ↦ hasDerivWithinAt_freeEnergy_of_tangentSphere hη (hinv t ht) (hz.2 t ht))
    (fun _ _ ↦ mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) (sq_nonneg _))

end EnergyAndDissipation

/-! ### 5. Global Forward Existence/Uniqueness, Zero-Field Equilibria, and Switching -/

section GlobalExistenceEquilibriaSwitching

/-- **Global forward existence and uniqueness** on `[0, ∞)` for constant-field 6D iLLG dynamics:
for any `ha`, `D`, `0 ≤ α`, `0 < η`, and `z₀ ∈ tangentSphere`, there
exists a unique forward `IsILLGSixDSol` starting at `z₀`; it is globally `C¹`, stays in
`tangentSphere`, and never increases `freeEnergy ha D η`. -/
theorem existsUnique_globalForward_illgSixD (ha : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ)
    {α η : ℝ} (hα : 0 ≤ α) (hη : 0 < η)
    {z₀ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} (hz₀ : z₀ ∈ tangentSphere) :
    ∃ z : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      z 0 = z₀ ∧
      (∀ t ∈ Ici (0 : ℝ),
        z t ∈ tangentSphere ∧
        freeEnergy ha D η (z t) ≤ freeEnergy ha D η z₀ ∧
        HasDerivAt z (illgSixDRHS ha D α η (z t)) t) ∧
      ∀ δ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        IsILLGSixDSol (fun _ ↦ ha) D α η δ → δ 0 = z₀ → EqOn δ z (Ici 0) := by
  let Z := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  let K : Set Z := tangentSphere ∩ {z : Z | freeEnergy ha D η z ≤ freeEnergy ha D η z₀}
  have hK_closed : IsClosed K :=
    isClosed_tangentSphere.inter (isClosed_le (continuous_freeEnergy ha D η) continuous_const)
  let C0 : ℝ := (1 / 2 : ℝ) * (min (D 0) (min (D 1) (D 2)) - D 0) - ‖ha‖
  let R : ℝ := max 1 (Real.sqrt (max ((2 / η) * (freeEnergy ha D η z₀ - C0)) 0))
  have hK_sub_ball : K ⊆ closedBall (0 : Z) R := fun z hz ↦ by
    rw [mem_closedBall_zero_iff]
    have hm1 : ‖z.1‖ = 1 := (mem_tangentSphere_iff.mp hz.1).1
    have hpot : C0 ≤ potentialEnergy ha D z.1 :=
      potentialEnergy_ge_of_mem_sphere ha D (mem_sphere_zero_iff_norm.mpr hm1)
    have hkin : (η / 2) * ‖z.2‖ ^ 2 ≤ freeEnergy ha D η z₀ - C0 := by
      have hz_fe : (η / 2) * ‖z.2‖ ^ 2 + potentialEnergy ha D z.1 ≤ freeEnergy ha D η z₀ := hz.2
      linarith
    have hv_sq : ‖z.2‖ ^ 2 ≤ (2 / η) * (freeEnergy ha D η z₀ - C0) := by
      have hmul := mul_le_mul_of_nonneg_left hkin (by positivity : 0 ≤ 2 / η)
      have heq : (2 / η) * ((η / 2) * ‖z.2‖ ^ 2) = ‖z.2‖ ^ 2 := by field_simp [hη.ne']
      linarith
    have hv_le : ‖z.2‖ ≤ Real.sqrt (max ((2 / η) * (freeEnergy ha D η z₀ - C0)) 0) :=
      Real.le_sqrt_of_sq_le (hv_sq.trans (le_max_left _ _))
    rw [Prod.norm_def]
    exact max_le (hm1.le.trans (le_max_left _ _)) (hv_le.trans (le_max_right _ _))
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : Z) R).of_isClosed_subset hK_closed hK_sub_ball
  have htrap : ∀ (T : ℝ) (γ : ℝ → Z), 0 < T → γ 0 = z₀ →
      (∀ t ∈ Ico 0 T, γ t ∈ (univ : Set Z) ∧ HasDerivWithinAt γ (illgSixDRHS ha D α η (γ t))
        (Ici 0) t) →
      ∀ t ∈ Ico 0 T, γ t ∈ K := fun T γ _ hγ0 hγd t ht ↦ by
    have hsub : Icc 0 t ⊆ Ico 0 T := fun _ hr ↦ ⟨hr.1, hr.2.trans_lt ht.2⟩
    have hγ_cont : ContinuousOn γ (Ico 0 T) := fun r hr ↦
      (hγd r hr).2.continuousWithinAt.mono (fun _ h ↦ h.1)
    have hγ_right : ∀ r ∈ Ico 0 t, HasDerivWithinAt γ (illgSixDRHS ha D α η (γ r)) (Ici r) r :=
      fun r hr ↦ (hγd r (hsub (Ico_subset_Icc_self hr))).2.mono (Ici_subset_Ici.mpr hr.1)
    have hinv_t : ∀ s ∈ Icc 0 t, γ s ∈ tangentSphere :=
      tangentSphere_invariant_on_Icc (hγ_cont.mono hsub) hγ_right (hγ0 ▸ hz₀)
    have hanti := PaperLib.Dynamics.antitoneOn_Icc_of_hasDerivWithinAt_nonpos
      ((continuous_freeEnergy ha D η).comp_continuousOn (hγ_cont.mono hsub))
      (fun s hs ↦ hasDerivWithinAt_freeEnergy_of_tangentSphere hη.ne'
        (hinv_t s (Ico_subset_Icc_self hs)) (hγ_right s hs))
      (fun _ _ ↦ mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) (sq_nonneg _))
    exact ⟨hinv_t t ⟨ht.1, le_rfl⟩, hγ0 ▸ hanti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1⟩
  obtain ⟨z, hz0_eq, hz_prop, hz_uniq⟩ := ODE.existsUnique_globalForward_of_compactTrapping
    isOpen_univ ((contDiff_illgSixDRHS ha D α η).contDiffOn.of_le le_top) (mem_univ z₀)
    hK_compact (subset_univ K) htrap
  refine ⟨z, hz0_eq, fun t ht ↦ ?_, fun δ hδ hδ0 ↦ hz_uniq δ hδ0 fun t ht ↦
    ⟨mem_univ _, hasDerivWithinAt_Ici_zero_of_isILLGSixDSol_const hδ t ht⟩⟩
  obtain ⟨-, hz_K, hz_d⟩ := hz_prop t ht
  exact ⟨hz_K.1, hz_K.2, hz_d⟩

/-- Signed coordinate equilibrium `(s • e_j, 0)`. -/
noncomputable def eqPoint (j : Fin 3) (s : ℝ) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (s • EuclideanSpace.basisFun (Fin 3) ℝ j, 0)

lemma eqPoint_def (j : Fin 3) (s : ℝ) :
    eqPoint j s = (s • EuclideanSpace.basisFun (Fin 3) ℝ j, 0) := rfl

@[simp, grind =]
theorem eqPoint_fst (j : Fin 3) (s : ℝ) :
    (eqPoint j s).1 = s • EuclideanSpace.basisFun (Fin 3) ℝ j := rfl

@[simp, grind =]
theorem eqPoint_snd (j : Fin 3) (s : ℝ) : (eqPoint j s).2 = 0 := rfl

/-- Positive axis equilibrium `z^{(j),+} = (+e_j, 0)`. -/
noncomputable def eqPlus (j : Fin 3) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) := eqPoint j 1

lemma eqPlus_def (j : Fin 3) : eqPlus j = eqPoint j 1 := rfl

@[simp, grind =]
theorem eqPlus_fst (j : Fin 3) : (eqPlus j).1 = EuclideanSpace.basisFun (Fin 3) ℝ j := by
  simp [eqPlus_def]

@[simp, grind =]
theorem eqPlus_snd (j : Fin 3) : (eqPlus j).2 = 0 := rfl

/-- Negative axis equilibrium `z^{(j),-} = (-e_j, 0)`. -/
noncomputable def eqMinus (j : Fin 3) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) := eqPoint j (-1)

lemma eqMinus_def (j : Fin 3) : eqMinus j = eqPoint j (-1) := rfl

@[simp, grind =]
theorem eqMinus_fst (j : Fin 3) : (eqMinus j).1 = -(EuclideanSpace.basisFun (Fin 3) ℝ j) := by
  simp [eqMinus_def]

@[simp, grind =]
theorem eqMinus_snd (j : Fin 3) : (eqMinus j).2 = 0 := rfl

/-- Every positive axis equilibrium `eqPlus j` lies in `tangentSphere`. -/
theorem eqPlus_mem_tangentSphere (j : Fin 3) : eqPlus j ∈ tangentSphere := by
  rw [mem_tangentSphere_iff, eqPlus_fst, eqPlus_snd, inner_zero_right,
    (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one j]
  exact ⟨rfl, rfl⟩

/-- Every negative axis equilibrium `eqMinus j` lies in `tangentSphere`. -/
theorem eqMinus_mem_tangentSphere (j : Fin 3) : eqMinus j ∈ tangentSphere := by
  rw [mem_tangentSphere_iff, eqMinus_fst, eqMinus_snd, norm_neg, inner_zero_right,
    (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one j]
  exact ⟨rfl, rfl⟩

/-- Zero-field vector field `illgSixDRHS 0 D α η` vanishes at `eqPoint j s` for every `s : ℝ`. -/
theorem illgSixDRHS_zero_eqPoint_eq_zero (D : Fin 3 → ℝ) (α η : ℝ) (j : Fin 3) (s : ℝ) :
    illgSixDRHS 0 D α η (eqPoint j s) = 0 := by
  have hdiag : diagMulVec D (s • EuclideanSpace.basisFun (Fin 3) ℝ j) =
      (D j * s) • EuclideanSpace.basisFun (Fin 3) ℝ j := by
    ext k
    rw [diagMulVec_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
      EuclideanSpace.basisFun_apply, EuclideanSpace.single]
    fin_cases j <;> fin_cases k <;> simp
  have he : (s • EuclideanSpace.basisFun (Fin 3) ℝ j).cross
      (EuclideanSpace.basisFun (Fin 3) ℝ j) = 0 := by
    rw [EuclideanSpace.cross_smul_left, EuclideanSpace.cross_self, smul_zero]
  have hzero_right : ∀ u : EuclideanSpace ℝ (Fin 3), u.cross 0 = 0 := fun u ↦ by
    simpa only [zero_smul] using EuclideanSpace.cross_smul_right (0 : ℝ) u 0
  have hcross : (s • EuclideanSpace.basisFun (Fin 3) ℝ j).cross
      ((s • EuclideanSpace.basisFun (Fin 3) ℝ j).cross
        (effectiveField 0 D (s • EuclideanSpace.basisFun (Fin 3) ℝ j))) = 0 := by
    rw [zero_effectiveField, hdiag, ← neg_smul, EuclideanSpace.cross_smul_right, he, smul_zero,
      hzero_right]
  rw [illgSixDRHS_def, eqPoint_fst, eqPoint_snd, norm_zero, sq, mul_zero, neg_zero, zero_smul,
    zero_sub, hzero_right, hcross, smul_zero, add_zero, zero_add, smul_zero, neg_zero]
  rfl

/-- Zero-field equilibrium `illgSixDRHS 0 D α η (eqPlus j) = 0`. -/
@[simp]
theorem illgSixDRHS_zero_eqPlus (D : Fin 3 → ℝ) (α η : ℝ) (j : Fin 3) :
    illgSixDRHS 0 D α η (eqPlus j) = 0 :=
  illgSixDRHS_zero_eqPoint_eq_zero D α η j 1

/-- Zero-field equilibrium `illgSixDRHS 0 D α η (eqMinus j) = 0`. -/
@[simp]
theorem illgSixDRHS_zero_eqMinus (D : Fin 3 → ℝ) (α η : ℝ) (j : Fin 3) :
    illgSixDRHS 0 D α η (eqMinus j) = 0 :=
  illgSixDRHS_zero_eqPoint_eq_zero D α η j (-1)

/-- **Complete classification of zero-field equilibria on $T\mathbb{S}^2$**: under `IsEasyAxis
D` and `η ≠ 0`, a state `z ∈ tangentSphere` is an
equilibrium of `illgSixDRHS 0 D α η` if and only if `z.2 = 0` and `z.1 = ±e_j` for some
`j : Fin 3`. -/
theorem isEquilibrium_zeroField_tangentSphere_iff {D : Fin 3 → ℝ} (hD : IsEasyAxis D)
    {α η : ℝ} (hη : η ≠ 0) {z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ tangentSphere) :
    illgSixDRHS 0 D α η z = 0 ↔
      z.2 = 0 ∧ ∃ j : Fin 3,
        z.1 = EuclideanSpace.basisFun (Fin 3) ℝ j ∨
        z.1 = -(EuclideanSpace.basisFun (Fin 3) ℝ j) := by
  have hzero_right : ∀ u : EuclideanSpace ℝ (Fin 3), u.cross 0 = 0 := fun u ↦ by
    simpa only [zero_smul] using EuclideanSpace.cross_smul_right (0 : ℝ) u 0
  have hneg_right : ∀ u v : EuclideanSpace ℝ (Fin 3), u.cross (-v) = -(u.cross v) := fun u v ↦ by
    simpa only [neg_one_smul] using EuclideanSpace.cross_smul_right (-1 : ℝ) u v
  constructor
  · intro h0
    have hv0 : z.2 = 0 := by simpa [illgSixDRHS_def] using congrArg Prod.fst h0
    have ha0 : (illgSixDRHS 0 D α η z).2 = 0 := congrArg Prod.snd h0
    rw [illgSixDRHS_snd, hv0, norm_zero, sq, mul_zero, neg_zero, zero_smul, zero_sub,
      hzero_right, smul_zero, add_zero, zero_add, zero_effectiveField,
      hneg_right, hneg_right, smul_neg, neg_neg, smul_eq_zero] at ha0
    have hcross0 : z.1.cross (z.1.cross (diagMulVec D z.1)) = 0 :=
      ha0.resolve_left (inv_ne_zero hη)
    have hm1 : ‖z.1‖ = 1 := (mem_tangentSphere_iff.mp hz).1
    have hmm : ⟪z.1, z.1⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hm1, one_pow]
    rw [EuclideanSpace.cross_cross_right, hmm, one_smul, sub_eq_zero] at hcross0
    let lam : ℝ := ⟪z.1, diagMulVec D z.1⟫_ℝ
    have heig : ∀ k : Fin 3, (D k - lam) * z.1 k = 0 := fun k ↦ by
      have hk := congrFun (congrArg WithLp.ofLp hcross0) k
      simp only [PiLp.smul_apply, smul_eq_mul, diagMulVec_apply] at hk
      linarith
    have hex : ∃ j : Fin 3, z.1 j ≠ 0 := by
      by_contra hnone
      push Not at hnone
      have hsq : ‖z.1‖ ^ 2 = 0 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.sum_eq_zero fun k _ ↦ by simp [hnone k]
      rw [hm1, one_pow] at hsq
      exact one_ne_zero hsq
    obtain ⟨j, hj⟩ := hex
    have hlam : lam = D j := by
      rcases mul_eq_zero.mp (heig j) with hdiff | hz_zero
      · linarith
      · exact (hj hz_zero).elim
    have hother : ∀ k : Fin 3, k ≠ j → z.1 k = 0 := fun k hkj ↦
      (mul_eq_zero.mp (heig k)).resolve_left
        (hlam ▸ sub_ne_zero.mpr (hD.strictMono.injective.ne hkj))
    have hsq_j : z.1 j ^ 2 = 1 := by
      have hsum : ∑ k : Fin 3, z.1 k ^ 2 = 1 := by
        rw [← EuclideanSpace.real_norm_sq_eq, hm1, one_pow]
      rw [← hsum, Fin.sum_univ_three]
      fin_cases j <;> simp [hother]
    refine ⟨hv0, j, ?_⟩
    rcases sq_eq_one_iff.mp hsq_j with hpos | hneg
    · left; ext k
      rw [EuclideanSpace.basisFun_apply, EuclideanSpace.single]
      by_cases hkj : k = j
      · subst hkj; simp [hpos]
      · simp [hother k hkj, hkj]
    · right; ext k
      rw [PiLp.neg_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
      by_cases hkj : k = j
      · subst hkj; simp [hneg]
      · simp [hother k hkj, hkj]
  · rintro ⟨hv0, j, hpos | hneg⟩
    · have hzeq : z = eqPlus j := Prod.ext (hpos.trans (eqPlus_fst j).symm) hv0
      rw [hzeq]; exact illgSixDRHS_zero_eqPlus D α η j
    · have hzeq : z = eqMinus j := Prod.ext (hneg.trans (eqMinus_fst j).symm) hv0
      rw [hzeq]; exact illgSixDRHS_zero_eqMinus D α η j

/-- Piecewise constant switching-off external field: equal to `ha` for
`t < tStar` and `0` for `t ≥ tStar`. -/
noncomputable def switchOffField (ha : EuclideanSpace ℝ (Fin 3)) (tStar t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  if t < tStar then ha else 0

/-- Definitional equation for `Dynamics.InertialLLG.switchOffField`. -/
lemma switchOffField_def (ha : EuclideanSpace ℝ (Fin 3)) (tStar t : ℝ) :
    switchOffField ha tStar t = if t < tStar then ha else 0 := rfl

/-- Before `tStar`, `Dynamics.InertialLLG.switchOffField` equals `ha`. -/
@[simp, grind =]
theorem switchOffField_of_lt (ha : EuclideanSpace ℝ (Fin 3)) {tStar t : ℝ} (ht : t < tStar) :
    switchOffField ha tStar t = ha := by
  simp [switchOffField_def, ht]

/-- At and after `tStar`, `Dynamics.InertialLLG.switchOffField` equals `0`. -/
@[simp, grind =]
theorem switchOffField_of_le (ha : EuclideanSpace ℝ (Fin 3)) {tStar t : ℝ} (ht : tStar ≤ t) :
    switchOffField ha tStar t = 0 := by
  simp [switchOffField_def, not_lt.mpr ht]

/-- Precessional switching process:
a forward 6D iLLG solution starting at `eqPlus 0` and converging to `eqMinus 0` as `t → +∞`. -/
def IsSwitchingProcess (ha : ℝ → EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ) (α η : ℝ)
    (z : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsILLGSixDSol ha D α η z ∧ z 0 = eqPlus 0 ∧ Tendsto z atTop (𝓝 (eqMinus 0))

/-- Definitional characterization of `Dynamics.InertialLLG.IsSwitchingProcess`. -/
theorem isSwitchingProcess_iff (ha : ℝ → EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ) (α η : ℝ)
    (z : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    IsSwitchingProcess ha D α η z ↔
      IsILLGSixDSol ha D α η z ∧ z 0 = eqPlus 0 ∧ Tendsto z atTop (𝓝 (eqMinus 0)) :=
  Iff.rfl

/-- Before switch-off (`t ∈ [0, tStar]`), any `IsILLGSixDSol` under `switchOffField ha tStar`
agrees with any constant-`ha` solution sharing the initial state `z 0`. -/
theorem switchOff_solution_eq_const_before {ha : EuclideanSpace ℝ (Fin 3)} {D : Fin 3 → ℝ}
    {α η tStar : ℝ} {z zBefore : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hz : IsILLGSixDSol (switchOffField ha tStar) D α η z)
    (hzBefore : IsILLGSixDSol (fun _ ↦ ha) D α η zBefore) (h0 : z 0 = zBefore 0) :
    ∀ t ∈ Icc 0 tStar, z t = zBefore t := by
  have hcomp : IsCompact ((z '' Icc 0 tStar) ∪ (zBefore '' Icc 0 tStar)) :=
    (isCompact_Icc.image_of_continuousOn (hz.1.mono Icc_subset_Ici_self)).union
      (isCompact_Icc.image_of_continuousOn (hzBefore.1.mono Icc_subset_Ici_self))
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall 0
  obtain ⟨K, hLip⟩ :=
    ((contDiff_illgSixDRHS ha D α η).contDiffOn.of_le le_top :
      ContDiffOn ℝ 1 (illgSixDRHS ha D α η) (closedBall 0 R)).exists_lipschitzOnWith
      one_ne_zero (convex_closedBall 0 R) (isCompact_closedBall 0 R)
  have hdist := dist_le_of_trajectories_ODE_of_mem (a := 0) (b := tStar) (δ := 0)
    (v := fun _ ↦ illgSixDRHS ha D α η)
    (s := fun _ ↦ closedBall 0 R)
    (fun _ _ ↦ hLip) (hz.1.mono fun _ hr ↦ hr.1)
    (fun r hr ↦ by have hsw := hz.2 r (mem_Ici.mpr hr.1); rwa [switchOffField_of_lt ha hr.2] at hsw)
    (fun r hr ↦ hR (Or.inl ⟨r, Ico_subset_Icc_self hr, rfl⟩))
    (hzBefore.1.mono fun _ hr ↦ hr.1) (fun r hr ↦ hzBefore.2 r (mem_Ici.mpr hr.1))
    (fun r hr ↦ hR (Or.inr ⟨r, Ico_subset_Icc_self hr, rfl⟩)) (by simp [h0])
  intro t ht
  have hle := hdist t ht
  rw [zero_mul] at hle
  exact dist_le_zero.mp hle

/-- At and after switch-off (`tStar ≤ t`), any `IsILLGSixDSol` under `switchOffField ha tStar`
agrees with the time-shifted zero-field solution starting at `z tStar`. -/
theorem switchOff_solution_eq_zeroField_after {ha : EuclideanSpace ℝ (Fin 3)} {D : Fin 3 → ℝ}
    {α η tStar : ℝ} (htStar : 0 ≤ tStar)
    {z zAfter : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hz : IsILLGSixDSol (switchOffField ha tStar) D α η z)
    (hzAfter : IsILLGSixDSol (fun _ ↦ 0) D α η zAfter) (h0 : zAfter 0 = z tStar) :
    ∀ t : ℝ, tStar ≤ t → z t = zAfter (t - tStar) := by
  let zShift : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) := fun s ↦ z (tStar + s)
  have hzShift : IsILLGSixDSol (fun _ ↦ 0) D α η zShift := by
    refine ⟨hz.1.comp (continuous_const.add continuous_id).continuousOn
      fun s hs ↦ mem_Ici.mpr (add_nonneg htStar (mem_Ici.mp hs)), fun s hs ↦ ?_⟩
    have hzd := hz.2 (tStar + s) (mem_Ici.mpr (add_nonneg htStar (mem_Ici.mp hs)))
    rw [switchOffField_of_le ha (le_add_of_nonneg_right (mem_Ici.mp hs))] at hzd
    have hadd : HasDerivAt (fun u : ℝ ↦ tStar + u) 1 s := by
      simpa using (hasDerivAt_id s).const_add tStar
    have hcomp := (hzd.scomp (s := Ici s) s hadd.hasDerivWithinAt
      (fun u hu ↦ mem_Ici.mpr (add_le_add_right (mem_Ici.mp hu) tStar))).congr_deriv
      (one_smul ℝ _)
    exact hcomp
  have heq := illgSixDSol_const_eqOn_Ici hzShift hzAfter (by simp [zShift, h0])
  intro t ht
  simpa [zShift, add_sub_cancel] using heq (mem_Ici.mpr (sub_nonneg.mpr ht))

/-- **Existence and uniqueness of the switched-field 6D iLLG solution**:
gluing the constant-`ha` global flow on `[0, tStar]` and the zero-field global flow on
`[tStar, ∞)` produces a unique forward `IsILLGSixDSol (switchOffField ha tStar) D α η z` starting
at `z₀ ∈ tangentSphere`, remaining in `tangentSphere` for all `t ≥ 0`. -/
theorem existsUnique_switchOff_solution (ha : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ)
    {α η tStar : ℝ} (hα : 0 ≤ α) (hη : 0 < η) (htStar : 0 ≤ tStar)
    {z₀ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} (hz₀ : z₀ ∈ tangentSphere) :
    ∃ z : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      IsILLGSixDSol (switchOffField ha tStar) D α η z ∧
      z 0 = z₀ ∧
      (∀ t ∈ Ici (0 : ℝ), z t ∈ tangentSphere) ∧
      ∀ δ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        IsILLGSixDSol (switchOffField ha tStar) D α η δ → δ 0 = z₀ → EqOn δ z (Ici 0) := by
  obtain ⟨zBefore, hzB0, hzB_prop, -⟩ := existsUnique_globalForward_illgSixD ha D hα hη hz₀
  obtain ⟨zAfter, hzA0, hzA_prop, -⟩ :=
    existsUnique_globalForward_illgSixD 0 D hα hη (hzB_prop tStar (mem_Ici.mpr htStar)).1
  let z : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
    fun t ↦ if t < tStar then zBefore t else zAfter (t - tStar)
  have hzB_sol : IsILLGSixDSol (fun _ ↦ ha) D α η zBefore :=
    ⟨fun r hr ↦ (hzB_prop r hr).2.2.continuousAt.continuousWithinAt,
     fun r hr ↦ (hzB_prop r hr).2.2.hasDerivWithinAt⟩
  have hzA_sol : IsILLGSixDSol (fun _ ↦ 0) D α η zAfter :=
    ⟨fun r hr ↦ (hzA_prop r hr).2.2.continuousAt.continuousWithinAt,
     fun r hr ↦ (hzA_prop r hr).2.2.hasDerivWithinAt⟩
  have hz_lt : ∀ s, s < tStar → z s = zBefore s := fun s hs ↦ by
    change (if s < tStar then zBefore s else zAfter (s - tStar)) = zBefore s
    rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
  have hz_ge : ∀ s, tStar ≤ s → z s = zAfter (s - tStar) := fun s hs ↦ by
    change (if s < tStar then zBefore s else zAfter (s - tStar)) = zAfter (s - tStar)
    rw [ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr hs))]
  have hz_sol : IsILLGSixDSol (switchOffField ha tStar) D α η z := by
    have hz_Icc : ContinuousOn z (Icc 0 tStar) := by
      refine (hzB_sol.1.mono Icc_subset_Ici_self).congr fun t ht ↦ ?_
      rcases lt_or_eq_of_le ht.2 with hlt | rfl
      · exact hz_lt t hlt
      · simp [z, hzA0]
    have hz_Ici : ContinuousOn z (Ici tStar) :=
      (hzA_sol.1.comp (continuous_id.sub continuous_const).continuousOn
        fun t ht ↦ mem_Ici.mpr (sub_nonneg.mpr (mem_Ici.mp ht))).congr
        fun t ht ↦ hz_ge t (mem_Ici.mp ht)
    have hunion : Icc 0 tStar ∪ Ici tStar = Ici (0 : ℝ) := by
      ext t; simp only [mem_union, mem_Icc, mem_Ici]
      exact ⟨by rintro (⟨h1, _⟩ | h1); exacts [h1, htStar.trans h1],
        fun h1 ↦ (le_or_gt t tStar).imp (fun h2 ↦ ⟨h1, h2⟩) le_of_lt⟩
    refine ⟨hunion ▸ hz_Icc.union_of_isClosed hz_Ici isClosed_Icc isClosed_Ici, fun t ht ↦ ?_⟩
    rcases lt_or_ge t tStar with hlt | hge
    · rw [switchOffField_of_lt ha hlt]
      have hz_eq_B : z =ᶠ[𝓝 t] zBefore := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        exact hz_lt s (mem_Iio.mp hs)
      rw [hz_lt t hlt]
      exact ((hzB_prop t ht).2.2.congr_of_eventuallyEq hz_eq_B).hasDerivWithinAt
    · rw [switchOffField_of_le ha hge]
      have hd := (hzA_prop (t - tStar) (mem_Ici.mpr (sub_nonneg.mpr hge))).2.2
      have hsub : HasDerivAt (fun s : ℝ ↦ s - tStar) 1 t := by
        simpa using (hasDerivAt_id t).sub_const tStar
      have hA_d : HasDerivAt (fun s : ℝ ↦ zAfter (s - tStar))
          (illgSixDRHS 0 D α η (zAfter (t - tStar))) t := by
        have hcomp := hd.scomp t hsub
        exact hcomp.congr_deriv (one_smul ℝ _)
      have hz_eq_A : ∀ s ∈ Ici t, z s = zAfter (s - tStar) := fun s hs ↦
        hz_ge s (hge.trans (mem_Ici.mp hs))
      have hA_eq : z t = zAfter (t - tStar) := hz_ge t hge
      rw [hA_eq]
      exact hA_d.hasDerivWithinAt.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall hz_eq_A) hA_eq
  have hz_0 : z 0 = z₀ := by
    rcases lt_or_ge (0 : ℝ) tStar with h0 | h0
    · rw [hz_lt 0 h0, hzB0]
    · have hts0 : tStar = 0 := le_antisymm h0 htStar
      rw [hz_ge 0 h0, hts0, sub_self, hzA0, hts0, hzB0]
  refine ⟨z, hz_sol, hz_0, tangentSphere_invariant_of_isILLGSixDSol (hz_0 ▸ hz₀) hz_sol,
    fun δ hδ hδ0 t ht ↦ ?_⟩
  rcases le_or_gt t tStar with hle | hgt
  · exact (switchOff_solution_eq_const_before hδ hzB_sol (hδ0.trans hzB0.symm)
      t ⟨mem_Ici.mp ht, hle⟩).trans
      (switchOff_solution_eq_const_before hz_sol hzB_sol (hz_0.trans hzB0.symm)
        t ⟨mem_Ici.mp ht, hle⟩).symm
  · have hts_eq : δ tStar = z tStar :=
      (switchOff_solution_eq_const_before hδ hzB_sol (hδ0.trans hzB0.symm)
        tStar ⟨htStar, le_rfl⟩).trans
        (switchOff_solution_eq_const_before hz_sol hzB_sol (hz_0.trans hzB0.symm)
          tStar ⟨htStar, le_rfl⟩).symm
    have hz_ts : z tStar = zAfter 0 := by rw [hz_ge tStar le_rfl, sub_self]
    exact (switchOff_solution_eq_zeroField_after htStar hδ hzA_sol
      (hz_ts.symm.trans hts_eq.symm) t hgt.le).trans
      (switchOff_solution_eq_zeroField_after htStar hz_sol hzA_sol hz_ts.symm t hgt.le).symm

/-- Switch-off asymptotic convergence criterion: if a switch-off solution starts at `eqPlus 0`
and the post-switch
zero-field solution starting at `z tStar` converges to `eqMinus 0`, then `z` is a switching
process. -/
theorem isSwitchingProcess_of_switchOff_tendsto {ha : EuclideanSpace ℝ (Fin 3)} {D : Fin 3 → ℝ}
    {α η tStar : ℝ} (htStar : 0 ≤ tStar)
    {z zAfter : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hz : IsILLGSixDSol (switchOffField ha tStar) D α η z) (hz0 : z 0 = eqPlus 0)
    (hzAfter : IsILLGSixDSol (fun _ ↦ 0) D α η zAfter) (hzAfter0 : zAfter 0 = z tStar)
    (hlim : Tendsto zAfter atTop (𝓝 (eqMinus 0))) :
    IsSwitchingProcess (switchOffField ha tStar) D α η z := by
  refine ⟨hz, hz0, ?_⟩
  have hev : (fun t ↦ zAfter (t - tStar)) =ᶠ[atTop] z :=
    eventually_atTop.mpr ⟨tStar, fun t ht ↦
      (switchOff_solution_eq_zeroField_after htStar hz hzAfter hzAfter0 t ht).symm⟩
  exact (hlim.comp (tendsto_atTop_add_const_right atTop (-tStar) tendsto_id)).congr' hev

end GlobalExistenceEquilibriaSwitching

/-! ### 6. Non-Vacuity and Source-Erratum Witnesses -/

section Witnesses

/-- **Erratum witness for  vs **: at `m₀ = e₀`, `v₀ = e₂`,
`ha = e₁`, `D = 0`, `α = 0`, `η = 1`, the global forward 6D iLLG solution `z` starting at
`(m₀, v₀) ∈ tangentSphere` satisfies the repaired negative-gyromagnetic iLLG equation at `t = 0`,
whereas the literal positive sign printed in `main.tex` line 294 fails (`-v₀ ≠ v₀`). -/
theorem erratum_illg_sign_disagreement_witness :
    let m₀ := EuclideanSpace.basisFun (Fin 3) ℝ 0
    let v₀ := EuclideanSpace.basisFun (Fin 3) ℝ 2
    let h₀ := EuclideanSpace.basisFun (Fin 3) ℝ 1
    let z₀ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) := (m₀, v₀)
    ∃ z : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      z₀ ∈ tangentSphere ∧
      IsILLGSixDSol (fun _ ↦ h₀) 0 0 1 z ∧
      z 0 = z₀ ∧
      let a₀ := (illgSixDRHS h₀ 0 0 1 (z 0)).2
      (z 0).2 = -((z 0).1.cross (effectiveField h₀ 0 (z 0).1 - (0 : ℝ) • (z 0).2 - (1 : ℝ) • a₀)) ∧
      (z 0).2 ≠ (z 0).1.cross (effectiveField h₀ 0 (z 0).1 - (0 : ℝ) • (z 0).2 - (1 : ℝ) • a₀) := by
  let m₀ := EuclideanSpace.basisFun (Fin 3) ℝ 0
  let v₀ := EuclideanSpace.basisFun (Fin 3) ℝ 2
  let h₀ := EuclideanSpace.basisFun (Fin 3) ℝ 1
  let z₀ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) := (m₀, v₀)
  have hz0 : z₀ ∈ tangentSphere := mem_tangentSphere_iff.mpr
    ⟨(EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 0,
     (EuclideanSpace.basisFun (Fin 3) ℝ).inner_eq_zero (by decide)⟩
  obtain ⟨z, hz_zero, hz_prop, -⟩ := existsUnique_globalForward_illgSixD h₀ 0 le_rfl one_pos hz0
  have hz_sol : IsILLGSixDSol (fun _ ↦ h₀) 0 0 1 z :=
    ⟨fun t ht ↦ (hz_prop t ht).2.2.continuousAt.continuousWithinAt,
     fun t ht ↦ (hz_prop t ht).2.2.hasDerivWithinAt⟩
  have hrep := isILLGSol_of_isILLGSixDSol one_ne_zero (hz_zero ▸ hz0) hz_sol
  have hne : v₀ ≠ -v₀ := fun h ↦ by
    have h2 := congrFun (congrArg WithLp.ofLp h) 2
    simp [v₀, EuclideanSpace.basisFun_apply, EuclideanSpace.single] at h2
    linarith
  have hv0 := (hrep 0 le_rfl).2.2
  dsimp only at hv0
  refine ⟨z, hz0, hz_sol, hz_zero, hv0, ?_⟩
  intro heq
  apply hne
  have hv0' : v₀ = -((z 0).1.cross (effectiveField h₀ 0 (z 0).1 - (0 : ℝ) • (z 0).2 -
      (1 : ℝ) • (illgSixDRHS h₀ 0 0 1 (z 0)).2)) := by
    simpa [hz_zero, z₀, h₀] using hv0
  have heq' : v₀ = (z 0).1.cross (effectiveField h₀ 0 (z 0).1 - (0 : ℝ) • (z 0).2 -
      (1 : ℝ) • (illgSixDRHS h₀ 0 0 1 (z 0)).2) := by
    simpa [hz_zero, z₀, h₀] using heq
  exact hv0'.trans (congrArg Neg.neg heq'.symm)

/-- **Joint non-vacuity witness**: with strict easy axis `D = ![1, 2, 3]`, positive damping and
inertia `α = 1 / 10`, `η = 1 / 4`, nonzero transverse pulse `ha = e₁`, and positive switch-off time
`tStar = 1`, `existsUnique_switchOff_solution` yields a unique global switched trajectory starting
at `eqPlus 0` and remaining in `tangentSphere`. -/
theorem switchOff_active_witness :
    let D : Fin 3 → ℝ := ![1, 2, 3]
    let ha := EuclideanSpace.basisFun (Fin 3) ℝ 1
    IsEasyAxis D ∧
      ∃ z : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        IsILLGSixDSol (switchOffField ha 1) D (1 / 10) (1 / 4) z ∧
        z 0 = eqPlus 0 ∧
        ∀ t ∈ Ici (0 : ℝ), z t ∈ tangentSphere := by
  let D : Fin 3 → ℝ := ![1, 2, 3]
  let ha := EuclideanSpace.basisFun (Fin 3) ℝ 1
  have hD : IsEasyAxis D := by rw [isEasyAxis_iff]; norm_num [D]
  obtain ⟨z, hz_sol, hz0, hz_ts, -⟩ := existsUnique_switchOff_solution ha D (α := 1 / 10)
    (η := 1 / 4) (tStar := 1) (by norm_num) (by norm_num) zero_le_one (eqPlus_mem_tangentSphere 0)
  exact ⟨hD, z, hz_sol, hz0, hz_ts⟩

end Witnesses

end Dynamics.InertialLLG
