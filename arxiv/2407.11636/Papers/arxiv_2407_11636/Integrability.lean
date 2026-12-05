module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Bielli, Christian Ferko, Liam
   Smith, Gabriele Tartaglino-Mazzucchelli, "T-Duality and $T \overline{T}$-like Deformations of
   Sigma Models", arXiv:2407.11636 (v2), https://arxiv.org/abs/2407.11636. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_11636.AFSMAndGauging

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Classical Integrability and T-Dual Lax Representation

Formalization of the Lax integrability results of Section V of Bielli, Ferko, Smith, and
Tartaglino-Mazzucchelli (`arXiv:2407.11636v2`, `arxiv_v2.tex`),
verified under standard Lean axioms:

1. **On-shell current brackets**: `[v_-, j_+] = -[v_+, j_-]`, `[𝔍_+, j_-] = [j_+, 𝔍_-]`, and
   `[𝔍_+, 𝔍_-] = [j_+, j_-]` under the auxiliary field equations of motion.
2. **Initial AFSM Lax connection Eq. (24)**: `afsmLaxPlus`, `afsmLaxMinus`, and curvature
   equivalence with Maurer--Cartan flatness of `j` and conservation `∂_+ 𝔍_- + ∂_- 𝔍_+ = 0`.
3. **T-dual $X$-EOM Eq. (25)**: `tdualCurrentPlus`, `tdualCurrentMinus`, and variational
   equivalence between `δ_X S̃ = 0` and flatness `∂_+ j̃_- - ∂_- j̃_+ + [j̃_+, j̃_-] = 0`.
4. **Conservation of $\tilde{\mathfrak{J}}$ Eqs. (26)--(28)**: differentiated gauge EOMs, Jacobi
   identity reduction, and `∂_+ 𝔍̃_- + ∂_- 𝔍̃_+ = 0`.
5. **T-dual auxiliary EOM Eq. (29), T-dual Lax Eq. (30), and `SO(3)` witness**.

Source: `arxiv_v2.tex:972-1038` (`\label{secV}`, Eqs. (24)--(30): `\label{Lax-i}`).
-/

public section
noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff GroupLieAlgebra Manifold Matrix Matrix.Norms.Operator Topology

namespace Papers.arxiv_2407_11636

private def lieToModelTD {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (G : Type*)
    [TopologicalSpace G] [ChartedSpace H G] [Group G] : GroupLieAlgebra I G ≃L[ℝ] E where
  toFun v := v; invFun v := v; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  continuous_toFun := continuous_id; continuous_invFun := continuous_id

/-! ### 1. On-Shell AFSM Current-Bracket Identities -/

section OnShellBrackets

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

local notation "gAlg" => GroupLieAlgebra I G
local notation "TrB" => GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- Auxiliary-field equations of motion `j_± = -v_± - 2 E'(ν) tr(v_± v_±) v_∓`. -/
def AuxFieldEOM (trBilin : TrB) (Ederiv : ℝ) (jp jm vp vm : gAlg) : Prop :=
  jp = -vp - (2 * Ederiv * trBilin vp vp) • vm ∧
    jm = -vm - (2 * Ederiv * trBilin vm vm) • vp

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- Characterization of `AuxFieldEOM`. -/
@[simp, grind =] theorem auxFieldEOM_iff (trBilin : TrB) (Ederiv : ℝ) (jp jm vp vm : gAlg) :
    AuxFieldEOM trBilin Ederiv jp jm vp vm ↔
      jp = -vp - (2 * Ederiv * trBilin vp vp) • vm ∧
        jm = -vm - (2 * Ederiv * trBilin vm vm) • vp := by
  rw [AuxFieldEOM]

/-- On-shell skew relation `[v_-, j_+] = -[v_+, j_-]`. -/
theorem bracket_aux_current_skew {trBilin : TrB} {Ederiv : ℝ} {jp jm vp vm : gAlg}
    (heom : AuxFieldEOM trBilin Ederiv jp jm vp vm) :
    ⁅vm, jp⁆ = -⁅vp, jm⁆ := by
  let _ : LieGroup I (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  rcases (auxFieldEOM_iff trBilin Ederiv jp jm vp vm).mp heom with ⟨hjp, hjm⟩
  have h1 : ⁅vm, jp⁆ = ⁅vp, vm⁆ := by
    rw [hjp, lie_sub, lie_neg, lie_smul, lie_self, smul_zero, sub_zero, ← lie_skew vm vp, neg_neg]
  have h2 : ⁅vp, jm⁆ = -⁅vp, vm⁆ := by
    rw [hjm, lie_sub, lie_neg, lie_smul, lie_self, smul_zero, sub_zero]
  rw [h1, h2, neg_neg]

/-- On-shell mixed current bracket symmetry `[𝔍_+, j_-] = [j_+, 𝔍_-]`. -/
theorem bracket_afsmCurrent_current_symm {trBilin : TrB} {Ederiv : ℝ} {jp jm vp vm : gAlg}
    (heom : AuxFieldEOM trBilin Ederiv jp jm vp vm) :
    ⁅afsmCurrentPlus jp vp, jm⁆ = ⁅jp, afsmCurrentMinus jm vm⁆ := by
  let _ : LieGroup I (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  have hsk := bracket_aux_current_skew heom
  have hjpvm : ⁅jp, vm⁆ = ⁅vp, jm⁆ := by rw [← lie_skew jp vm, hsk, neg_neg]
  rw [afsmCurrentPlus_def, afsmCurrentMinus_def, neg_lie, add_lie, smul_lie,
    lie_neg, lie_add, lie_smul, hjpvm]

/-- On-shell deformed current bracket `[𝔍_+, 𝔍_-] = [j_+, j_-]`. -/
theorem bracket_afsmCurrent_eq_bracket_current {trBilin : TrB} {Ederiv : ℝ} {jp jm vp vm : gAlg}
    (heom : AuxFieldEOM trBilin Ederiv jp jm vp vm) :
    ⁅afsmCurrentPlus jp vp, afsmCurrentMinus jm vm⁆ = ⁅jp, jm⁆ := by
  let _ : LieGroup I (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  rcases (auxFieldEOM_iff trBilin Ederiv jp jm vp vm).mp heom with ⟨hjp, hjm⟩
  have h1 : ⁅jp, vm⁆ = -⁅vp, vm⁆ := by
    rw [hjp, sub_lie, neg_lie, smul_lie, lie_self, smul_zero, sub_zero]
  have h2 : ⁅vp, jm⁆ = -⁅vp, vm⁆ := by
    rw [hjm, lie_sub, lie_neg, lie_smul, lie_self, smul_zero, sub_zero]
  rw [afsmCurrentPlus_def, afsmCurrentMinus_def, neg_lie, lie_neg, neg_neg, add_lie, lie_add,
    lie_add, smul_lie, lie_smul, lie_smul, smul_lie, smul_smul, h1, h2]
  norm_num only; module

end OnShellBrackets

/-! ### 2. Initial AFSM Lax Connection Eq. (24) and Flatness -/

section InitialLax

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

local notation "gAlg" => GroupLieAlgebra I G
local notation "TrB" => GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- Lightcone `+` component `𝔏_+(z) = (1 - z^2)⁻¹ (j_+ + z 𝔍_+)` of the AFSM Lax connection. -/
def afsmLaxPlus (z : ℝ) (jp vp : gAlg) : gAlg :=
  (1 - z ^ 2)⁻¹ • (jp + z • afsmCurrentPlus jp vp)
omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- Lightcone `-` component `𝔏_-(z) = (1 - z^2)⁻¹ (j_- - z 𝔍_-)` of the AFSM Lax connection. -/
def afsmLaxMinus (z : ℝ) (jm vm : gAlg) : gAlg :=
  (1 - z ^ 2)⁻¹ • (jm - z • afsmCurrentMinus jm vm)
omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- Definitional formula for `afsmLaxPlus`. -/
theorem afsmLaxPlus_def (z : ℝ) (jp vp : gAlg) :
    afsmLaxPlus z jp vp = (1 - z ^ 2)⁻¹ • (jp + z • afsmCurrentPlus jp vp) := by
  rw [afsmLaxPlus]
omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- Definitional formula for `afsmLaxMinus`. -/
theorem afsmLaxMinus_def (z : ℝ) (jm vm : gAlg) :
    afsmLaxMinus z jm vm = (1 - z ^ 2)⁻¹ • (jm - z • afsmCurrentMinus jm vm) := by
  rw [afsmLaxMinus]

/-- Lightcone curvature `∂_+ A_- - ∂_- A_+ + [A_+, A_-]` of a Lie-algebra connection. -/
def lightconeCurvature (Ap Am dPlusAm dMinusAp : gAlg) : gAlg :=
  dPlusAm - dMinusAp + ⁅Ap, Am⁆
omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- Definitional formula for `lightconeCurvature`. -/
theorem lightconeCurvature_def (Ap Am dPlusAm dMinusAp : gAlg) :
    lightconeCurvature Ap Am dPlusAm dMinusAp = dPlusAm - dMinusAp + ⁅Ap, Am⁆ := by
  rw [lightconeCurvature]

/-- On-shell Lax curvature identity:
`F_{+-}(𝔏(z)) = (1 - z^2)⁻¹ (F_{+-}(j) - z (∂_+ 𝔍_- + ∂_- 𝔍_+))`. -/
theorem afsmLaxCurvature_eq {trBilin : TrB} {Ederiv : ℝ} {jp jm vp vm dPlusJm dMinusJp
    dPlusCurM dMinusCurP : gAlg} (heom : AuxFieldEOM trBilin Ederiv jp jm vp vm)
    {z : ℝ} (hz : z ^ 2 ≠ 1) :
    lightconeCurvature (afsmLaxPlus z jp vp) (afsmLaxMinus z jm vm)
      ((1 - z ^ 2)⁻¹ • (dPlusJm - z • dPlusCurM))
      ((1 - z ^ 2)⁻¹ • (dMinusJp + z • dMinusCurP)) =
      (1 - z ^ 2)⁻¹ • (lightconeCurvature jp jm dPlusJm dMinusJp -
        z • (dPlusCurM + dMinusCurP)) := by
  let _ : LieGroup I (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  have h1z : 1 - z ^ 2 ≠ 0 := sub_ne_zero.mpr hz.symm
  let c : ℝ := (1 - z ^ 2)⁻¹
  have hc : c * c * (1 - z ^ 2) = c := by
    rw [mul_assoc, inv_mul_cancel₀ h1z, mul_one]
  have hbr : ⁅afsmLaxPlus z jp vp, afsmLaxMinus z jm vm⁆ = c • ⁅jp, jm⁆ := by
    rw [afsmLaxPlus_def, afsmLaxMinus_def, smul_lie, lie_smul, smul_smul, add_lie, lie_sub,
      lie_sub, smul_lie, lie_smul, smul_lie, lie_smul, smul_smul,
      bracket_afsmCurrent_current_symm heom, bracket_afsmCurrent_eq_bracket_current heom]
    have hlin : ⁅jp, jm⁆ - z • ⁅jp, afsmCurrentMinus jm vm⁆ +
        (z • ⁅jp, afsmCurrentMinus jm vm⁆ - (z * z) • ⁅jp, jm⁆) =
        (1 - z ^ 2) • ⁅jp, jm⁆ := by
      rw [sq]; module
    rw [hlin, smul_smul, hc]
  rw [lightconeCurvature_def, lightconeCurvature_def, hbr]
  change c • (dPlusJm - z • dPlusCurM) - c • (dMinusJp + z • dMinusCurP) + c • ⁅jp, jm⁆ =
    c • (dPlusJm - dMinusJp + ⁅jp, jm⁆ - z • (dPlusCurM + dMinusCurP))
  module

/-- Zero curvature of `j` and conservation `∂_+ 𝔍_- + ∂_- 𝔍_+ = 0` imply flatness of `𝔏(z)`. -/
theorem afsmLaxCurvature_eq_zero_of_flat_and_conserved {trBilin : TrB} {Ederiv : ℝ}
    {jp jm vp vm dPlusJm dMinusJp dPlusCurM dMinusCurP : gAlg}
    (heom : AuxFieldEOM trBilin Ederiv jp jm vp vm) {z : ℝ} (hz : z ^ 2 ≠ 1)
    (hflat : lightconeCurvature jp jm dPlusJm dMinusJp = 0)
    (hcons : dPlusCurM + dMinusCurP = 0) :
    lightconeCurvature (afsmLaxPlus z jp vp) (afsmLaxMinus z jm vm)
      ((1 - z ^ 2)⁻¹ • (dPlusJm - z • dPlusCurM))
      ((1 - z ^ 2)⁻¹ • (dMinusJp + z • dMinusCurP)) = 0 := by
  rw [afsmLaxCurvature_eq heom hz, hflat, hcons, smul_zero, sub_zero, smul_zero]

/-- Conversely, flatness of `𝔏(z)` for all `z` with `z^2 ≠ 1` implies flatness of `j` and
conservation `∂_+ 𝔍_- + ∂_- 𝔍_+ = 0`. -/
theorem flat_and_conserved_of_forall_afsmLaxCurvature_eq_zero {trBilin : TrB} {Ederiv : ℝ}
    {jp jm vp vm dPlusJm dMinusJp dPlusCurM dMinusCurP : gAlg}
    (heom : AuxFieldEOM trBilin Ederiv jp jm vp vm)
    (hlax : ∀ z : ℝ, z ^ 2 ≠ 1 →
      lightconeCurvature (afsmLaxPlus z jp vp) (afsmLaxMinus z jm vm)
        ((1 - z ^ 2)⁻¹ • (dPlusJm - z • dPlusCurM))
        ((1 - z ^ 2)⁻¹ • (dMinusJp + z • dMinusCurP)) = 0) :
    lightconeCurvature jp jm dPlusJm dMinusJp = 0 ∧ dPlusCurM + dMinusCurP = 0 := by
  have h0 := hlax 0 (by norm_num)
  rw [afsmLaxCurvature_eq heom (by norm_num)] at h0
  norm_num at h0
  have hhalf := hlax (1 / 2) (by norm_num)
  rw [afsmLaxCurvature_eq heom (by norm_num), h0, zero_sub, smul_neg, neg_eq_zero,
    smul_eq_zero] at hhalf
  have hcons : dPlusCurM + dMinusCurP = 0 := by
    rcases hhalf with hnum | hvec
    · norm_num at hnum
    · exact (smul_eq_zero_iff_right (by norm_num)).mp hvec
  exact ⟨h0, hcons⟩

/-- Spacetime field equivalence: for differentiable `(j_±, v_±)` satisfying the auxiliary EOM at
`x`, flatness of `𝔏(z)` for all `z^2 ≠ 1` is equivalent to flatness of `j` and conservation of
`𝔍`. -/
theorem afsmLax_field_flat_iff {trBilin : TrB} {Ederiv : ℝ}
    {jp jm vp vm : ℝ × ℝ → gAlg} {x : ℝ × ℝ}
    (hjp : DifferentiableAt ℝ jp x) (hjm : DifferentiableAt ℝ jm x)
    (hvp : DifferentiableAt ℝ vp x) (hvm : DifferentiableAt ℝ vm x)
    (heom : AuxFieldEOM trBilin Ederiv (jp x) (jm x) (vp x) (vm x)) :
    (∀ z : ℝ, z ^ 2 ≠ 1 →
      lightconeCurvature (afsmLaxPlus z (jp x) (vp x)) (afsmLaxMinus z (jm x) (vm x))
        (lcDerivPlus (fun y ↦ afsmLaxMinus z (jm y) (vm y)) x)
        (lcDerivMinus (fun y ↦ afsmLaxPlus z (jp y) (vp y)) x) = 0) ↔
      lightconeCurvature (jp x) (jm x) (lcDerivPlus jm x) (lcDerivMinus jp x) = 0 ∧
        lcDerivPlus (fun y ↦ afsmCurrentMinus (jm y) (vm y)) x +
          lcDerivMinus (fun y ↦ afsmCurrentPlus (jp y) (vp y)) x = 0 := by
  have hJp_d : DifferentiableAt ℝ (fun y ↦ afsmCurrentPlus (jp y) (vp y)) x := by
    rw [show (fun y ↦ afsmCurrentPlus (jp y) (vp y)) = fun y ↦ -(jp y + (2 : ℝ) • vp y) from
      funext fun y ↦ afsmCurrentPlus_def _ _]
    exact (hjp.add (hvp.const_smul (2 : ℝ))).neg
  have hJm_d : DifferentiableAt ℝ (fun y ↦ afsmCurrentMinus (jm y) (vm y)) x := by
    rw [show (fun y ↦ afsmCurrentMinus (jm y) (vm y)) = fun y ↦ -(jm y + (2 : ℝ) • vm y) from
      funext fun y ↦ afsmCurrentMinus_def _ _]
    exact (hjm.add (hvm.const_smul (2 : ℝ))).neg
  have hdM (z : ℝ) : lcDerivPlus (fun y ↦ afsmLaxMinus z (jm y) (vm y)) x =
      (1 - z ^ 2)⁻¹ • (lcDerivPlus jm x -
        z • lcDerivPlus (fun y ↦ afsmCurrentMinus (jm y) (vm y)) x) := by
    have h1 := lcDerivPlus_smul (1 - z ^ 2)⁻¹
      (by exact hjm.sub (hJm_d.const_smul z) :
        DifferentiableAt ℝ (fun y ↦ jm y - z • afsmCurrentMinus (jm y) (vm y)) x)
    have h2 := lcDerivPlus_sub hjm
      (by exact hJm_d.const_smul z :
        DifferentiableAt ℝ (fun y ↦ z • afsmCurrentMinus (jm y) (vm y)) x)
    have h3 := lcDerivPlus_smul z hJm_d
    rw [show (fun y ↦ afsmLaxMinus z (jm y) (vm y)) =
      fun y ↦ (1 - z ^ 2)⁻¹ • (jm y - z • afsmCurrentMinus (jm y) (vm y)) from
        funext fun y ↦ afsmLaxMinus_def z _ _, h1, h2, h3]
  have hdP (z : ℝ) : lcDerivMinus (fun y ↦ afsmLaxPlus z (jp y) (vp y)) x =
      (1 - z ^ 2)⁻¹ • (lcDerivMinus jp x +
        z • lcDerivMinus (fun y ↦ afsmCurrentPlus (jp y) (vp y)) x) := by
    have h1 := lcDerivMinus_smul (1 - z ^ 2)⁻¹
      (by exact hjp.add (hJp_d.const_smul z) :
        DifferentiableAt ℝ (fun y ↦ jp y + z • afsmCurrentPlus (jp y) (vp y)) x)
    have h2 := lcDerivMinus_add hjp
      (by exact hJp_d.const_smul z :
        DifferentiableAt ℝ (fun y ↦ z • afsmCurrentPlus (jp y) (vp y)) x)
    have h3 := lcDerivMinus_smul z hJp_d
    rw [show (fun y ↦ afsmLaxPlus z (jp y) (vp y)) =
      fun y ↦ (1 - z ^ 2)⁻¹ • (jp y + z • afsmCurrentPlus (jp y) (vp y)) from
        funext fun y ↦ afsmLaxPlus_def z _ _, h1, h2, h3]
  simp_rw [hdM, hdP]
  exact ⟨flat_and_conserved_of_forall_afsmLaxCurvature_eq_zero heom,
    fun ⟨hf, hc⟩ z hz ↦ afsmLaxCurvature_eq_zero_of_flat_and_conserved heom hz hf hc⟩

end InitialLax

/-! ### 3. T-Dual Currents and Variational $X$-EOM Eq. (25) -/

section TDualEOMX

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

local notation "gAlg" => GroupLieAlgebra I G
local notation "TrB" => GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- T-dual lightcone `+` current `j̃_+ = (1 + ad_X)⁻¹ (∂_+ X - 2 v_+)`. -/
def tdualCurrentPlus (opPlusInv : gAlg →L[ℝ] gAlg) (dXp vp : gAlg) : gAlg :=
  opPlusInv (dXp - (2 : ℝ) • vp)
omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- T-dual lightcone `-` current `j̃_- = -(1 - ad_X)⁻¹ (∂_- X + 2 v_-)`. -/
def tdualCurrentMinus (opMinusInv : gAlg →L[ℝ] gAlg) (dXm vm : gAlg) : gAlg :=
  -(opMinusInv (dXm + (2 : ℝ) • vm))
omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- Definitional formula for `tdualCurrentPlus`. -/
theorem tdualCurrentPlus_def (opPlusInv : gAlg →L[ℝ] gAlg) (dXp vp : gAlg) :
    tdualCurrentPlus opPlusInv dXp vp = opPlusInv (dXp - (2 : ℝ) • vp) := by
  rw [tdualCurrentPlus]
omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- Definitional formula for `tdualCurrentMinus`. -/
theorem tdualCurrentMinus_def (opMinusInv : gAlg →L[ℝ] gAlg) (dXm vm : gAlg) :
    tdualCurrentMinus opMinusInv dXm vm = -(opMinusInv (dXm + (2 : ℝ) • vm)) := by
  rw [tdualCurrentMinus]

/-- Expression of `tdualAFSMLagrangian` in terms of `tdualCurrentPlus` and `tdualCurrentMinus`:
`L̃ = -(1/2) tr((1 + ad_X) j̃_+ · j̃_-) + tr(v_+ v_-) + E(ν)`. -/
theorem tdualAFSMLagrangian_eq_tdualCurrent (trBilin : TrB) (Efn : ℝ → ℝ)
    (opPlusInv opMinusInv : gAlg →L[ℝ] gAlg) (X dXp dXm vp vm : gAlg)
    (hp : opPlus X (tdualCurrentPlus opPlusInv dXp vp) = dXp - (2 : ℝ) • vp) :
    tdualAFSMLagrangian trBilin Efn opMinusInv dXp dXm vp vm =
      -(1 / 2 : ℝ) * trBilin (opPlus X (tdualCurrentPlus opPlusInv dXp vp))
        (tdualCurrentMinus opMinusInv dXm vm) +
      trBilin vp vm + Efn (afsmNu trBilin vp vm) := by
  rw [tdualAFSMLagrangian_def, hp, tdualCurrentMinus_def, map_neg]
  ring

private lemma contDiffAt_ringInverse_opPlus {X : gAlg} (hp : IsUnit (opPlus X)) :
    ContDiffAt ℝ ∞ (fun Y : gAlg ↦ Ring.inverse (opPlus Y)) X := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let toE := lieToModelTD I G
  let opE : E → (gAlg →L[ℝ] gAlg) := fun v ↦
    ContinuousLinearMap.id ℝ gAlg + GroupLieAlgebra.lieContinuousBilin I G (toE.symm v)
  have hopE : ContDiff ℝ ∞ opE :=
    contDiff_const.add ((GroupLieAlgebra.lieContinuousBilin I G).contDiff.comp toE.symm.contDiff)
  have hinv : ContDiffAt ℝ ∞ Ring.inverse (opE (toE X)) := by
    rw [show opE (toE X) = opPlus X by dsimp only [opE]; rw [opPlus_def, adOp_def]; rfl]
    simpa only [IsUnit.unit_spec] using contDiffAt_ringInverse ℝ hp.unit
  have heq : (fun Y : gAlg ↦ Ring.inverse (opPlus Y)) = (Ring.inverse ∘ opE) ∘ toE :=
    funext fun Y ↦ by
      dsimp only [Function.comp_apply, opE]
      rw [opPlus_def, adOp_def]; rfl
  rw [heq]
  exact (hinv.comp (toE X) hopE.contDiffAt).comp X toE.contDiff.contDiffAt

private lemma contDiffAt_ringInverse_opMinus {X : gAlg} (hm : IsUnit (opMinus X)) :
    ContDiffAt ℝ ∞ (fun Y : gAlg ↦ Ring.inverse (opMinus Y)) X := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let toE := lieToModelTD I G
  let opE : E → (gAlg →L[ℝ] gAlg) := fun v ↦
    ContinuousLinearMap.id ℝ gAlg - GroupLieAlgebra.lieContinuousBilin I G (toE.symm v)
  have hopE : ContDiff ℝ ∞ opE :=
    contDiff_const.sub ((GroupLieAlgebra.lieContinuousBilin I G).contDiff.comp toE.symm.contDiff)
  have hinv : ContDiffAt ℝ ∞ Ring.inverse (opE (toE X)) := by
    rw [show opE (toE X) = opMinus X by dsimp only [opE]; rw [opMinus_def, adOp_def]; rfl]
    simpa only [IsUnit.unit_spec] using contDiffAt_ringInverse ℝ hm.unit
  have heq : (fun Y : gAlg ↦ Ring.inverse (opMinus Y)) = (Ring.inverse ∘ opE) ∘ toE :=
    funext fun Y ↦ by
      dsimp only [Function.comp_apply, opE]
      rw [opMinus_def, adOp_def]; rfl
  rw [heq]
  exact (hinv.comp (toE X) hopE.contDiffAt).comp X toE.contDiff.contDiffAt

private lemma ringInverse_opPlus_apply {X v : gAlg} (hp : IsUnit (opPlus X)) :
    opPlus X (Ring.inverse (opPlus X) v) = v :=
  DFunLike.congr_fun (Ring.mul_inverse_cancel (opPlus X) hp) v

private lemma ringInverse_opMinus_apply {X v : gAlg} (hm : IsUnit (opMinus X)) :
    opMinus X (Ring.inverse (opMinus X) v) = v :=
  DFunLike.congr_fun (Ring.mul_inverse_cancel (opMinus X) hm) v

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
private lemma hasDerivAt_const_add_smul {v w : gAlg} :
    HasDerivAt (fun t : ℝ ↦ v + t • w) w 0 := by
  let toE := lieToModelTD I G
  have hE : HasDerivAt (fun t : ℝ ↦ toE v + t • toE w) (toE w) 0 := by
    simpa only [zero_smul, add_zero, one_smul, id_eq] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (toE w)).const_add (toE v)
  exact (toE.symm.hasFDerivAt.comp_hasDerivAt 0 hE).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by simp [toE]) |>.congr_deriv (by simp [toE])

/-- Pointwise first variation of `tdualAFSMLagrangian` with respect to `X_t = X + t η` at `t = 0`.
-/
theorem hasDerivAt_tdualAFSMLagrangian_X {trBilin : TrB} [IsInvariantTrace I G trBilin]
    (Efn : ℝ → ℝ) {X vp vm η : ℝ × ℝ → gAlg} {x : ℝ × ℝ}
    (hX : DifferentiableAt ℝ X x) (hη : DifferentiableAt ℝ η x)
    (hp : IsUnit (opPlus (X x))) (hm : IsUnit (opMinus (X x)))
    (hjtp_d : DifferentiableAt ℝ (fun y ↦
      tdualCurrentPlus (Ring.inverse (opPlus (X y))) (lcDerivPlus X y) (vp y)) x)
    (hjtm_d : DifferentiableAt ℝ (fun y ↦
      tdualCurrentMinus (Ring.inverse (opMinus (X y))) (lcDerivMinus X y) (vm y)) x) :
    let jtp := fun y ↦ tdualCurrentPlus (Ring.inverse (opPlus (X y))) (lcDerivPlus X y) (vp y)
    let jtm := fun y ↦ tdualCurrentMinus (Ring.inverse (opMinus (X y))) (lcDerivMinus X y) (vm y)
    HasDerivAt
      (fun t : ℝ ↦ tdualAFSMLagrangian trBilin Efn (Ring.inverse (opMinus (X x + t • η x)))
        (lcDerivPlus (fun y ↦ X y + t • η y) x)
        (lcDerivMinus (fun y ↦ X y + t • η y) x) (vp x) (vm x))
      (-(1 / 2 : ℝ) * (lcDerivPlus (fun y ↦ trBilin (η y) (jtm y)) x -
          lcDerivMinus (fun y ↦ trBilin (η y) (jtp y)) x) +
        (1 / 2 : ℝ) * trBilin (η x)
          (lightconeCurvature (jtp x) (jtm x) (lcDerivPlus jtm x) (lcDerivMinus jtp x))) 0 := by
  let _ : LieGroup I (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  dsimp only
  let BLie := GroupLieAlgebra.lieContinuousBilin I G
  let jtp := fun y ↦ tdualCurrentPlus (Ring.inverse (opPlus (X y))) (lcDerivPlus X y) (vp y)
  let jtm := fun y ↦ tdualCurrentMinus (Ring.inverse (opMinus (X y))) (lcDerivMinus X y) (vm y)
  let Ap0 : gAlg := lcDerivPlus X x - (2 : ℝ) • vp x
  let Am0 : gAlg := lcDerivMinus X x + (2 : ℝ) • vm x
  let R0 : gAlg →L[ℝ] gAlg := Ring.inverse (opMinus (X x))
  have hdP (t : ℝ) : lcDerivPlus (fun y ↦ X y + t • η y) x =
      lcDerivPlus X x + t • lcDerivPlus η x := by
    have h1 := lcDerivPlus_add hX (g := fun y ↦ t • η y) (hη.const_smul t)
    have h2 := lcDerivPlus_smul t hη
    rw [h1]; rw [h2]
  have hdM (t : ℝ) : lcDerivMinus (fun y ↦ X y + t • η y) x =
      lcDerivMinus X x + t • lcDerivMinus η x := by
    have h1 := lcDerivMinus_add hX (g := fun y ↦ t • η y) (hη.const_smul t)
    have h2 := lcDerivMinus_smul t hη
    rw [h1]; rw [h2]
  have hAp_d : HasDerivAt (fun t : ℝ ↦ lcDerivPlus (fun y ↦ X y + t • η y) x - (2 : ℝ) • vp x)
      (lcDerivPlus η x) 0 :=
    (hasDerivAt_const_add_smul (v := Ap0) (w := lcDerivPlus η x)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by
        change lcDerivPlus (fun y ↦ X y + t • η y) x - (2 : ℝ) • vp x = Ap0 + t • lcDerivPlus η x
        rw [hdP]; simp only [Ap0]; abel)
  have hAm_d : HasDerivAt (fun t : ℝ ↦ lcDerivMinus (fun y ↦ X y + t • η y) x + (2 : ℝ) • vm x)
      (lcDerivMinus η x) 0 :=
    (hasDerivAt_const_add_smul (v := Am0) (w := lcDerivMinus η x)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by
        change lcDerivMinus (fun y ↦ X y + t • η y) x + (2 : ℝ) • vm x =
          Am0 + t • lcDerivMinus η x
        rw [hdM]; simp only [Am0]; abel)
  have hR_diff : DifferentiableAt ℝ (fun t : ℝ ↦ Ring.inverse (opMinus (X x + t • η x))) 0 := by
    have hline : DifferentiableAt ℝ (fun t : ℝ ↦ X x + t • η x) 0 :=
      (hasDerivAt_const_add_smul (v := X x) (w := η x)).differentiableAt
    have hcd := (contDiffAt_ringInverse_opMinus (X := X x + (0 : ℝ) • η x)
      (by simpa only [zero_smul, add_zero] using hm)).differentiableAt (by simp)
    exact hcd.comp 0 hline
  let B : ℝ → gAlg := fun t ↦
    Ring.inverse (opMinus (X x + t • η x))
      (lcDerivMinus (fun y ↦ X y + t • η y) x + (2 : ℝ) • vm x)
  have hB_diff : DifferentiableAt ℝ B 0 := hR_diff.clm_apply hAm_d.differentiableAt
  have hB0 : B 0 = R0 Am0 := by simp [B, R0, Am0, hdM]
  have hhop_cont : Continuous (fun t : ℝ ↦ opMinus (X x + t • η x)) := by
    rw [show (fun t : ℝ ↦ opMinus (X x + t • η x)) =
      fun t ↦ ContinuousLinearMap.id ℝ gAlg - BLie (X x + t • η x) from
        funext fun t ↦ by rw [opMinus_def, adOp_def]]
    exact continuous_const.sub (BLie.continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const)))
  have hunit_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit (opMinus (X x + t • η x)) := by
    have hopen : IsOpen {T : gAlg →L[ℝ] gAlg | IsUnit T} := Units.isOpen
    have hmem : (0 : ℝ) ∈ {t : ℝ | IsUnit (opMinus (X x + t • η x))} := by
      simpa only [Set.mem_ofPred_eq, zero_smul, add_zero] using hm
    exact (hopen.preimage hhop_cont).mem_nhds hmem
  have himpl : (fun t : ℝ ↦ B t - BLie (X x + t • η x) (B t)) =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦ lcDerivMinus (fun y ↦ X y + t • η y) x + (2 : ℝ) • vm x :=
    hunit_nhds.mono fun t ht ↦ by
      change B t - BLie (X x + t • η x) (B t) =
        lcDerivMinus (fun y ↦ X y + t • η y) x + (2 : ℝ) • vm x
      have h1 := ringInverse_opMinus_apply
        (v := lcDerivMinus (fun y ↦ X y + t • η y) x + (2 : ℝ) • vm x) ht
      simpa only [B, opMinus_apply, BLie, GroupLieAlgebra.lieContinuousBilin_apply] using h1
  have hbr_d : HasDerivAt (fun t : ℝ ↦ BLie (X x + t • η x) (B t))
      (BLie (η x) (B 0) + BLie (X x) (deriv B 0)) 0 := by
    have h := (BLie.isBoundedBilinearMap.hasFDerivAt (X x, B 0)).comp_hasDerivAt_of_eq 0
      (HasDerivAt.prodMk (hasDerivAt_const_add_smul (v := X x) (w := η x)) hB_diff.hasDerivAt)
      (Prod.ext (by simp) rfl)
    refine h.congr_deriv ?_
    simp only [IsBoundedBilinearMap.deriv_apply]
    exact add_comm _ _
  have hLHS_d : HasDerivAt (fun t : ℝ ↦ B t - BLie (X x + t • η x) (B t))
      (deriv B 0 - (BLie (η x) (B 0) + BLie (X x) (deriv B 0))) 0 :=
    hB_diff.hasDerivAt.sub hbr_d
  have himpl_eq : opMinus (X x) (deriv B 0) = lcDerivMinus η x + ⁅η x, B 0⁆ := by
    have hu := (hLHS_d.congr_of_eventuallyEq himpl.symm).unique hAm_d
    rw [opMinus_apply]; simp only [BLie, GroupLieAlgebra.lieContinuousBilin_apply] at hu
    have hsol := eq_add_of_sub_eq hu
    calc deriv B 0 - ⁅X x, deriv B 0⁆
        = lcDerivMinus η x + (⁅η x, B 0⁆ + ⁅X x, deriv B 0⁆) - ⁅X x, deriv B 0⁆ := by
          rw [← hsol]
      _ = lcDerivMinus η x + ⁅η x, B 0⁆ := by abel
  have hpt : (lcDerivPlus (fun y ↦ X y + (0 : ℝ) • η y) x - (2 : ℝ) • vp x, B 0) = (Ap0, B 0) :=
    Prod.ext (by rw [hdP]; simp [Ap0]) rfl
  have hpair : HasDerivAt (fun t : ℝ ↦
      (lcDerivPlus (fun y ↦ X y + t • η y) x - (2 : ℝ) • vp x, B t))
      (lcDerivPlus η x, deriv B 0) 0 := HasDerivAt.prodMk hAp_d hB_diff.hasDerivAt
  have htr_d := (trBilin.isBoundedBilinearMap.hasFDerivAt (Ap0, B 0)).comp_hasDerivAt_of_eq 0
    hpair hpt.symm
  have hfull := ((htr_d.const_mul (1 / 2 : ℝ)).add
    (hasDerivAt_const (0 : ℝ) (trBilin (vp x) (vm x) + Efn (afsmNu trBilin (vp x) (vm x)))))
  refine (hfull.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
    simp only [tdualAFSMLagrangian_def, Function.comp_apply, Pi.add_apply, B]; ring)).congr_deriv ?_
  have hjtm0 : B 0 = -jtm x := by
    simp only [hB0, jtm, tdualCurrentMinus_def, R0, Am0, neg_neg]
  have hjtp0 : opPlus (X x) (jtp x) = Ap0 := ringInverse_opPlus_apply hp
  have hterm1 : trBilin (lcDerivPlus η x) (B 0) =
      -lcDerivPlus (fun y ↦ trBilin (η y) (jtm y)) x + trBilin (η x) (lcDerivPlus jtm x) := by
    rw [hjtm0, map_neg, lcDerivPlus_bilin trBilin hη hjtm_d]; ring
  have hterm2 : trBilin Ap0 (deriv B 0) =
      lcDerivMinus (fun y ↦ trBilin (η y) (jtp y)) x - trBilin (η x) (lcDerivMinus jtp x) +
        trBilin (η x) ⁅jtp x, jtm x⁆ := by
    rw [← hjtp0, trBilin_opPlus_left, himpl_eq, map_add, hjtm0, lie_neg, map_neg,
      trBilin_symm (jtp x) (lcDerivMinus η x), lcDerivMinus_bilin trBilin hη hjtp_d]
    have hjac : trBilin (jtp x) ⁅η x, jtm x⁆ = -trBilin (η x) ⁅jtp x, jtm x⁆ := by
      rw [← trBilin_lie_assoc, ← lie_skew (jtp x) (η x), map_neg, neg_apply, trBilin_lie_assoc]
    rw [hjac]; ring
  simp only [IsBoundedBilinearMap.deriv_apply, add_zero]
  change (1 / 2 : ℝ) * (trBilin Ap0 (deriv B 0) + trBilin (lcDerivPlus η x) (B 0)) =
    -(1 / 2 : ℝ) * (lcDerivPlus (fun y ↦ trBilin (η y) (jtm y)) x -
        lcDerivMinus (fun y ↦ trBilin (η y) (jtp y)) x) +
      (1 / 2 : ℝ) * trBilin (η x)
        (lightconeCurvature (jtp x) (jtm x) (lcDerivPlus jtm x) (lcDerivMinus jtp x))
  rw [hterm1, hterm2, lightconeCurvature_def, map_add, map_sub]; ring

private lemma exists_bump_test_on_rect_tdual {trBilin : TrB} [IsInvariantTrace I G trBilin]
    {EOM : ℝ × ℝ → gAlg} (hEOM_cont : Continuous EOM) {a b c d : ℝ} {x₀ : ℝ × ℝ}
    (hx₀ : x₀ ∈ Ioo a b ×ˢ Ioo c d) (hne : EOM x₀ ≠ 0) :
    ∃ (η : ℝ × ℝ → gAlg), ContDiff ℝ ∞ η ∧
      (∀ s ∈ Icc c d, η (a, s) = 0 ∧ η (b, s) = 0) ∧
      (∀ t ∈ Icc a b, η (t, c) = 0 ∧ η (t, d) = 0) ∧
      (∫ x in Icc a b ×ˢ Icc c d, trBilin (η x) (EOM x)) ≠ 0 := by
  obtain ⟨W₀, hW₀⟩ : ∃ W₀ : gAlg, trBilin W₀ (EOM x₀) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne (trBilin_eq_zero_of_forall_left (I := I) (G := G) (trBilin := trBilin) hall)
  let W : gAlg := if 0 < trBilin W₀ (EOM x₀) then W₀ else -W₀
  have hWpos : 0 < trBilin W (EOM x₀) := by
    dsimp only [W]; split_ifs with h
    · exact h
    · rw [map_neg, neg_apply]; exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) hW₀)
  have hcontW : Continuous (fun y ↦ trBilin W (EOM y)) := (trBilin W).continuous.comp hEOM_cont
  obtain ⟨r, hr_pos, hr⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hcontW) x₀ hWpos
  let δ := min (min (x₀.1 - a) (b - x₀.1)) (min (min (x₀.2 - c) (d - x₀.2)) r)
  have hδ : 0 < δ := lt_min (lt_min (sub_pos.mpr hx₀.1.1) (sub_pos.mpr hx₀.1.2))
    (lt_min (lt_min (sub_pos.mpr hx₀.2.1) (sub_pos.mpr hx₀.2.2)) hr_pos)
  let b₁ : ContDiffBump x₀.1 := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let b₂ : ContDiffBump x₀.2 := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let η : ℝ × ℝ → gAlg := fun y ↦ (b₁ y.1 * b₂ y.2) • W
  have hδr : δ ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  have hδx : δ ≤ x₀.1 - a ∧ δ ≤ b - x₀.1 := le_min_iff.mp (min_le_left _ _)
  have hδy : δ ≤ x₀.2 - c ∧ δ ≤ d - x₀.2 :=
    le_min_iff.mp ((min_le_right _ _).trans (min_le_left _ _))
  have hb (z u : ℝ) (bu : ContDiffBump u) (hR : bu.rOut = δ) (hle : δ ≤ |z - u|) : bu z = 0 :=
    bu.zero_of_le_dist (by rw [Real.dist_eq, hR]; exact hle)
  have hb1a := hb a x₀.1 b₁ rfl (by rw [abs_of_neg (sub_neg.mpr hx₀.1.1), neg_sub]; exact hδx.1)
  have hb1b := hb b x₀.1 b₁ rfl (by rw [abs_of_pos (sub_pos.mpr hx₀.1.2)]; exact hδx.2)
  have hb2c := hb c x₀.2 b₂ rfl (by rw [abs_of_neg (sub_neg.mpr hx₀.2.1), neg_sub]; exact hδy.1)
  have hb2d := hb d x₀.2 b₂ rfl (by rw [abs_of_pos (sub_pos.mpr hx₀.2.2)]; exact hδy.2)
  refine ⟨η, ((b₁.contDiff.comp contDiff_fst).mul (b₂.contDiff.comp contDiff_snd)).smul
      contDiff_const, fun s _ ↦ by simp [η, hb1a, hb1b], fun t _ ↦ by simp [η, hb2c, hb2d], ?_⟩
  let φ : ℝ × ℝ → ℝ := fun y ↦ (b₁ y.1 * b₂ y.2) * trBilin W (EOM y)
  have hφ_nn : ∀ y : ℝ × ℝ, 0 ≤ φ y := fun y ↦ by
    by_cases hy : dist y x₀ < δ
    · exact mul_nonneg (mul_nonneg b₁.nonneg b₂.nonneg) (le_of_lt (hr (lt_of_lt_of_le hy hδr)))
    · rcases le_max_iff.mp (le_of_not_gt hy) with h1 | h2 <;>
        [simp [φ, b₁.zero_of_le_dist h1]; simp [φ, b₂.zero_of_le_dist h2]]
  have hpos : 0 < ∫ x in Icc a b ×ˢ Icc c d, φ x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hφ_nn)
      ((((b₁.continuous.comp continuous_fst).mul (b₂.continuous.comp continuous_snd)).mul
        hcontW).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))]
    refine (Metric.measure_ball_pos volume x₀ (half_pos hδ)).trans_le (measure_mono fun y hy ↦ ?_)
    have h1 : dist y.1 x₀.1 < δ / 2 := lt_of_le_of_lt (le_max_left _ _) hy
    have h2 : dist y.2 x₀.2 < δ / 2 := lt_of_le_of_lt (le_max_right _ _) hy
    have h1d : |y.1 - x₀.1| < δ := by simpa only [Real.dist_eq] using h1.trans (half_lt_self hδ)
    have h2d : |y.2 - x₀.2| < δ := by simpa only [Real.dist_eq] using h2.trans (half_lt_self hδ)
    refine ⟨?_, ⟨⟨by linarith [abs_lt.mp h1d, hδx.1], by linarith [abs_lt.mp h1d, hδx.2]⟩,
      ⟨by linarith [abs_lt.mp h2d, hδy.1], by linarith [abs_lt.mp h2d, hδy.2]⟩⟩⟩
    simp only [Function.mem_support, φ, b₁.one_of_mem_closedBall h1.le,
      b₂.one_of_mem_closedBall h2.le, mul_one, one_mul]
    exact ne_of_gt (hr ((hy.trans (half_lt_self hδ)).trans_le hδr))
  rw [show (fun x ↦ trBilin (η x) (EOM x)) = φ from funext fun y ↦ by
    simp only [η, map_smul, smul_apply, smul_eq_mul, φ]]
  exact ne_of_gt hpos

/-- Variational characterization of the T-dual $X$-EOM Eq. (25) on `[a, b] × [c, d]`:
`δ_X S̃ = 0` for all boundary-vanishing smooth `η` iff
`∂_+ j̃_- - ∂_- j̃_+ + [j̃_+, j̃_-] = 0`. -/
theorem tdualAction_variation_X_eq_zero_iff {trBilin : TrB} [IsInvariantTrace I G trBilin]
    (Efn : ℝ → ℝ) (X vp vm : ℝ × ℝ → gAlg) (hX : ContDiff ℝ ∞ X)
    (hvp : ContDiff ℝ ∞ vp) (hvm : ContDiff ℝ ∞ vm)
    (hp : ∀ y : ℝ × ℝ, IsUnit (opPlus (X y))) (hm : ∀ y : ℝ × ℝ, IsUnit (opMinus (X y)))
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    (∀ (η : ℝ × ℝ → gAlg) (_ : ContDiff ℝ ∞ η),
      (∀ s ∈ Icc c d, η (a, s) = 0 ∧ η (b, s) = 0) →
      (∀ t ∈ Icc a b, η (t, c) = 0 ∧ η (t, d) = 0) →
      (∫ x in Icc a b ×ˢ Icc c d,
        deriv (fun t : ℝ ↦ tdualAFSMLagrangian trBilin Efn
          (Ring.inverse (opMinus (X x + t • η x)))
          (lcDerivPlus (fun y ↦ X y + t • η y) x)
          (lcDerivMinus (fun y ↦ X y + t • η y) x) (vp x) (vm x)) 0) = 0) ↔
      ∀ x ∈ Icc a b ×ˢ Icc c d,
        let jtp := fun y ↦ tdualCurrentPlus (Ring.inverse (opPlus (X y))) (lcDerivPlus X y) (vp y)
        let jtm := fun y ↦
          tdualCurrentMinus (Ring.inverse (opMinus (X y))) (lcDerivMinus X y) (vm y)
        lightconeCurvature (jtp x) (jtm x) (lcDerivPlus jtm x) (lcDerivMinus jtp x) = 0 := by
  let _ : LieGroup I (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  let B := GroupLieAlgebra.lieContinuousBilin I G
  let jtp := fun y ↦ tdualCurrentPlus (Ring.inverse (opPlus (X y))) (lcDerivPlus X y) (vp y)
  let jtm := fun y ↦ tdualCurrentMinus (Ring.inverse (opMinus (X y))) (lcDerivMinus X y) (vm y)
  let EOM : ℝ × ℝ → gAlg := fun y ↦
    lightconeCurvature (jtp y) (jtm y) (lcDerivPlus jtm y) (lcDerivMinus jtp y)
  have hinvP_cd : ContDiff ℝ ∞ (fun y : ℝ × ℝ ↦ Ring.inverse (opPlus (X y))) :=
    contDiff_iff_contDiffAt.mpr fun y ↦ (contDiffAt_ringInverse_opPlus (hp y)).comp y hX.contDiffAt
  have hinvM_cd : ContDiff ℝ ∞ (fun y : ℝ × ℝ ↦ Ring.inverse (opMinus (X y))) :=
    contDiff_iff_contDiffAt.mpr fun y ↦
      (contDiffAt_ringInverse_opMinus (hm y)).comp y hX.contDiffAt
  have hdXp_cd : ContDiff ℝ ∞ (lcDerivPlus X) := by
    rw [show lcDerivPlus X = fun y ↦ fderiv ℝ X y lcPlusVec from funext fun y ↦ lcDerivPlus_def X y]
    exact (hX.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hdXm_cd : ContDiff ℝ ∞ (lcDerivMinus X) := by
    rw [show lcDerivMinus X = fun y ↦ fderiv ℝ X y lcMinusVec from
      funext fun y ↦ lcDerivMinus_def X y]
    exact (hX.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hjtp_cd : ContDiff ℝ ∞ jtp := by
    rw [show jtp = fun y ↦ Ring.inverse (opPlus (X y)) (lcDerivPlus X y - (2 : ℝ) • vp y) from
      funext fun y ↦ tdualCurrentPlus_def _ _ _]
    exact hinvP_cd.clm_apply (hdXp_cd.sub (contDiff_const.smul hvp))
  have hjtm_cd : ContDiff ℝ ∞ jtm := by
    rw [show jtm = fun y ↦ -(Ring.inverse (opMinus (X y)) (lcDerivMinus X y + (2 : ℝ) • vm y)) from
      funext fun y ↦ tdualCurrentMinus_def _ _ _]
    exact (hinvM_cd.clm_apply (hdXm_cd.add (contDiff_const.smul hvm))).neg
  have hEOM_cont : Continuous EOM := by
    rw [show EOM = fun y ↦ fderiv ℝ jtm y lcPlusVec - fderiv ℝ jtp y lcMinusVec + B (jtp y) (jtm y)
      from funext fun y ↦ by
        simp only [EOM, lightconeCurvature_def, lcDerivPlus_def, lcDerivMinus_def, B,
          GroupLieAlgebra.lieContinuousBilin_apply]]
    exact (((hjtm_cd.continuous_fderiv (by simp)).clm_apply continuous_const).sub
      ((hjtp_cd.continuous_fderiv (by simp)).clm_apply continuous_const)).add
      ((B.continuous.comp hjtp_cd.continuous).clm_apply hjtm_cd.continuous)
  let Ldot (η : ℝ × ℝ → gAlg) (x : ℝ × ℝ) : ℝ :=
    deriv (fun t : ℝ ↦ tdualAFSMLagrangian trBilin Efn
      (Ring.inverse (opMinus (X x + t • η x)))
      (lcDerivPlus (fun y ↦ X y + t • η y) x)
      (lcDerivMinus (fun y ↦ X y + t • η y) x) (vp x) (vm x)) 0
  have hvar_eq (η : ℝ × ℝ → gAlg) (hη : ContDiff ℝ ∞ η)
      (hba : ∀ s ∈ Icc c d, η (a, s) = 0 ∧ η (b, s) = 0)
      (hdc : ∀ t ∈ Icc a b, η (t, c) = 0 ∧ η (t, d) = 0) :
      (∫ x in Icc a b ×ˢ Icc c d, Ldot η x) =
        (1 / 2 : ℝ) * ∫ x in Icc a b ×ˢ Icc c d, trBilin (η x) (EOM x) := by
    have hf1_cd : ContDiff ℝ ∞ fun y ↦ trBilin (η y) (jtm y) :=
      (trBilin.contDiff.comp (hη.of_le (by simp))).clm_apply hjtm_cd
    have hf2_cd : ContDiff ℝ ∞ fun y ↦ trBilin (η y) (jtp y) :=
      (trBilin.contDiff.comp (hη.of_le (by simp))).clm_apply hjtp_cd
    have hint_d {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (u : ℝ × ℝ) :
        IntegrableOn (fun y ↦ fderiv ℝ f y u) (Icc a b ×ˢ Icc c d) volume :=
      ((hf.continuous_fderiv (by simp)).clm_apply
        continuous_const).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hint1 : IntegrableOn (lcDerivPlus (fun y ↦ trBilin (η y) (jtm y)))
        (Icc a b ×ˢ Icc c d) volume := by
      rw [show lcDerivPlus (fun y ↦ trBilin (η y) (jtm y)) =
        fun y ↦ fderiv ℝ (fun z ↦ trBilin (η z) (jtm z)) y lcPlusVec from
          funext fun y ↦ lcDerivPlus_def _ y]
      exact hint_d hf1_cd lcPlusVec
    have hint2 : IntegrableOn (lcDerivMinus (fun y ↦ trBilin (η y) (jtp y)))
        (Icc a b ×ˢ Icc c d) volume := by
      rw [show lcDerivMinus (fun y ↦ trBilin (η y) (jtp y)) =
        fun y ↦ fderiv ℝ (fun z ↦ trBilin (η z) (jtp z)) y lcMinusVec from
          funext fun y ↦ lcDerivMinus_def _ y]
      exact hint_d hf2_cd lcMinusVec
    have hint_bulk : IntegrableOn (fun x ↦ trBilin (η x) (EOM x)) (Icc a b ×ˢ Icc c d) volume :=
      ((trBilin.continuous.comp hη.continuous).clm_apply
        hEOM_cont).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hI0 : (∫ x in Icc a b ×ˢ Icc c d, lcDerivPlus (fun y ↦ trBilin (η y) (jtm y)) x -
        lcDerivMinus (fun y ↦ trBilin (η y) (jtp y)) x) = 0 := by
      rw [integral_sub hint1 hint2,
        integral_lcDerivPlus_eq_zero (hf1_cd.of_le (by simp)) hab.le hcd.le
          (fun s hs ↦ by simp [hba s hs]) (fun t ht ↦ by simp [hdc t ht]),
        integral_lcDerivMinus_eq_zero (hf2_cd.of_le (by simp)) hab.le hcd.le
          (fun s hs ↦ by simp [hba s hs]) (fun t ht ↦ by simp [hdc t ht]), sub_zero]
    have hL_eq : (∫ x in Icc a b ×ˢ Icc c d, Ldot η x) =
        ∫ x in Icc a b ×ˢ Icc c d, -(1 / 2 : ℝ) * (lcDerivPlus (fun y ↦ trBilin (η y) (jtm y)) x -
          lcDerivMinus (fun y ↦ trBilin (η y) (jtp y)) x) + (1 / 2 : ℝ) * trBilin (η x) (EOM x) :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦
        (hasDerivAt_tdualAFSMLagrangian_X Efn (hX.differentiable (by simp) x)
          (hη.differentiable (by simp) x) (hp x) (hm x)
          (hjtp_cd.differentiable (by simp) x) (hjtm_cd.differentiable (by simp) x)).deriv)
    have hadd2 : (∫ x in Icc a b ×ˢ Icc c d,
          -(1 / 2 : ℝ) * (lcDerivPlus (fun y ↦ trBilin (η y) (jtm y)) x -
            lcDerivMinus (fun y ↦ trBilin (η y) (jtp y)) x) +
          (1 / 2 : ℝ) * trBilin (η x) (EOM x)) =
        (∫ x in Icc a b ×ˢ Icc c d, -(1 / 2 : ℝ) *
          (lcDerivPlus (fun y ↦ trBilin (η y) (jtm y)) x -
            lcDerivMinus (fun y ↦ trBilin (η y) (jtp y)) x)) +
        (∫ x in Icc a b ×ˢ Icc c d, (1 / 2 : ℝ) * trBilin (η x) (EOM x)) :=
      integral_add ((hint1.sub hint2).const_mul _) (hint_bulk.const_mul _)
    rw [hL_eq, hadd2, integral_const_mul, integral_const_mul, hI0, mul_zero, zero_add]
  refine ⟨fun hvar ↦ ?_, fun heom η hη hba hdc ↦ ?_⟩
  · have hIoo : ∀ x₀ ∈ Ioo a b ×ˢ Ioo c d, EOM x₀ = 0 := fun x₀ hx₀ ↦ by
      by_contra hne
      obtain ⟨η, hη, hba, hdc, hne_int⟩ :=
        exists_bump_test_on_rect_tdual (trBilin := trBilin) hEOM_cont hx₀ hne
      have h0 := hvar η hη hba hdc; rw [hvar_eq η hη hba hdc] at h0; exact hne_int (by linarith)
    intro x hx
    have hcl : Icc a b ×ˢ Icc c d ⊆ closure (Ioo a b ×ˢ Ioo c d) := by
      rw [closure_prod_eq, closure_Ioo hab.ne, closure_Ioo hcd.ne]
    exact (isClosed_eq hEOM_cont continuous_const).closure_subset_iff.mpr hIoo (hcl hx)
  · rw [show (fun x ↦ _) = Ldot η from rfl, hvar_eq η hη hba hdc,
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        have h0 : EOM x = 0 := heom x hx
        rw [h0, map_zero], mul_zero]

end TDualEOMX

/-! ### 4. Differentiated Gauge EOMs Eqs. (26)--(27) and Current Conservation Eq. (28) -/

section TDualConservation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

local notation "gAlg" => GroupLieAlgebra I G
local notation "TrB" => GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ

/-- Differentiated `-` gauge EOM Eq. (26), upper sign:
`∂_+ j̃_- = [(1 + ad_X) j̃_+, j̃_-] + 2 [v_+, j̃_-] + [X, ∂_+ j̃_-] - ∂_+ ∂_- X - 2 ∂_+ v_-`. -/
theorem lcDerivPlus_tdualCurrentMinus_eq {X jtp jtm vp vm : ℝ × ℝ → gAlg} {x : ℝ × ℝ}
    (hX : ContDiffAt ℝ 2 X x) (hjtm : DifferentiableAt ℝ jtm x) (hvm : DifferentiableAt ℝ vm x)
    (hjtp_eq : opPlus (X x) (jtp x) = lcDerivPlus X x - (2 : ℝ) • vp x)
    (hjtm_eq : ∀ᶠ y in 𝓝 x, opMinus (X y) (jtm y) = -(lcDerivMinus X y + (2 : ℝ) • vm y)) :
    lcDerivPlus jtm x = ⁅opPlus (X x) (jtp x), jtm x⁆ + (2 : ℝ) • ⁅vp x, jtm x⁆ +
      ⁅X x, lcDerivPlus jtm x⁆ - lcDerivPlus (lcDerivMinus X) x - (2 : ℝ) • lcDerivPlus vm x := by
  let _ : LieGroup I (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  let B := GroupLieAlgebra.lieContinuousBilin I G
  have hXd : DifferentiableAt ℝ X x := (hX.differentiableAt (by norm_num))
  have hdXm_d : DifferentiableAt ℝ (lcDerivMinus X) x := by
    rw [show lcDerivMinus X = fun y ↦ fderiv ℝ X y lcMinusVec from
      funext fun y ↦ lcDerivMinus_def X y]
    exact ((hX.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const lcMinusVec)
  have hL_eq : (fun y ↦ opMinus (X y) (jtm y)) =ᶠ[𝓝 x]
      fun y ↦ -(lcDerivMinus X y + (2 : ℝ) • vm y) := hjtm_eq
  have hdl : lcDerivPlus (fun y ↦ opMinus (X y) (jtm y)) x =
      lcDerivPlus (fun y ↦ -(lcDerivMinus X y + (2 : ℝ) • vm y)) x := by
    rw [lcDerivPlus_def, lcDerivPlus_def, Filter.EventuallyEq.fderiv_eq hL_eq]
  have hbr_d : lcDerivPlus (fun y ↦ B (X y) (jtm y)) x =
      ⁅lcDerivPlus X x, jtm x⁆ + ⁅X x, lcDerivPlus jtm x⁆ := by
    simpa only [B, GroupLieAlgebra.lieContinuousBilin_apply] using lcDerivPlus_bilin B hXd hjtm
  have h1 : lcDerivPlus (fun y ↦ opMinus (X y) (jtm y)) x =
      lcDerivPlus jtm x - (⁅lcDerivPlus X x, jtm x⁆ + ⁅X x, lcDerivPlus jtm x⁆) := by
    have hB_diff : DifferentiableAt ℝ (fun y ↦ B (X y) (jtm y)) x :=
      DifferentiableAt.comp (g := fun p : gAlg × gAlg ↦ B p.1 p.2) (f := fun y ↦ (X y, jtm y)) x
        (B.isBoundedBilinearMap.hasFDerivAt (X x, jtm x)).differentiableAt (hXd.prodMk hjtm)
    rw [show (fun y ↦ opMinus (X y) (jtm y)) = fun y ↦ jtm y - B (X y) (jtm y) from
      funext fun y ↦ by
        simp only [opMinus_apply, B, GroupLieAlgebra.lieContinuousBilin_apply],
      lcDerivPlus_sub hjtm hB_diff, hbr_d]
  have h2 : lcDerivPlus (fun y ↦ -(lcDerivMinus X y + (2 : ℝ) • vm y)) x =
      -(lcDerivPlus (lcDerivMinus X) x + (2 : ℝ) • lcDerivPlus vm x) := by
    have hs1 := lcDerivPlus_smul (-1 : ℝ)
      (f := fun y ↦ lcDerivMinus X y + (2 : ℝ) • vm y) (hdXm_d.add (hvm.const_smul (2 : ℝ)))
    have ha1 := lcDerivPlus_add hdXm_d (g := fun y ↦ (2 : ℝ) • vm y) (hvm.const_smul (2 : ℝ))
    have hs2 := lcDerivPlus_smul (2 : ℝ) hvm
    rw [show (fun y ↦ -(lcDerivMinus X y + (2 : ℝ) • vm y)) =
        fun y ↦ (-1 : ℝ) • (lcDerivMinus X y + (2 : ℝ) • vm y) from funext fun y ↦ by module,
      hs1, ha1, hs2]
    module
  have hdXp : lcDerivPlus X x = opPlus (X x) (jtp x) + (2 : ℝ) • vp x := by
    rw [hjtp_eq]; module
  rw [h1, h2, hdXp, add_lie, smul_lie] at hdl
  have hsol := eq_add_of_sub_eq hdl
  conv_lhs => rw [hsol]
  simp only [sub_eq_add_neg, neg_add]; abel

/-- Differentiated `+` gauge EOM Eq. (26), lower sign:
`∂_- j̃_+ = [(1 - ad_X) j̃_-, j̃_+] + 2 [v_-, j̃_+] - [X, ∂_- j̃_+] + ∂_+ ∂_- X - 2 ∂_- v_+`. -/
theorem lcDerivMinus_tdualCurrentPlus_eq {X jtp jtm vp vm : ℝ × ℝ → gAlg} {x : ℝ × ℝ}
    (hX : ContDiffAt ℝ 2 X x) (hjtp : DifferentiableAt ℝ jtp x) (hvp : DifferentiableAt ℝ vp x)
    (hjtm_eq : opMinus (X x) (jtm x) = -(lcDerivMinus X x + (2 : ℝ) • vm x))
    (hjtp_eq : ∀ᶠ y in 𝓝 x, opPlus (X y) (jtp y) = lcDerivPlus X y - (2 : ℝ) • vp y) :
    lcDerivMinus jtp x = ⁅opMinus (X x) (jtm x), jtp x⁆ + (2 : ℝ) • ⁅vm x, jtp x⁆ -
      ⁅X x, lcDerivMinus jtp x⁆ + lcDerivPlus (lcDerivMinus X) x - (2 : ℝ) • lcDerivMinus vp x := by
  let _ : LieGroup I (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  let B := GroupLieAlgebra.lieContinuousBilin I G
  have hXd : DifferentiableAt ℝ X x := (hX.differentiableAt (by norm_num))
  have hdXp_d : DifferentiableAt ℝ (lcDerivPlus X) x := by
    rw [show lcDerivPlus X = fun y ↦ fderiv ℝ X y lcPlusVec from
      funext fun y ↦ lcDerivPlus_def X y]
    exact ((hX.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const lcPlusVec)
  have hL_eq : (fun y ↦ opPlus (X y) (jtp y)) =ᶠ[𝓝 x]
      fun y ↦ lcDerivPlus X y - (2 : ℝ) • vp y := hjtp_eq
  have hdl : lcDerivMinus (fun y ↦ opPlus (X y) (jtp y)) x =
      lcDerivMinus (fun y ↦ lcDerivPlus X y - (2 : ℝ) • vp y) x := by
    rw [lcDerivMinus_def, lcDerivMinus_def, Filter.EventuallyEq.fderiv_eq hL_eq]
  have hbr_d : lcDerivMinus (fun y ↦ B (X y) (jtp y)) x =
      ⁅lcDerivMinus X x, jtp x⁆ + ⁅X x, lcDerivMinus jtp x⁆ := by
    simpa only [B, GroupLieAlgebra.lieContinuousBilin_apply] using lcDerivMinus_bilin B hXd hjtp
  have h1 : lcDerivMinus (fun y ↦ opPlus (X y) (jtp y)) x =
      lcDerivMinus jtp x + (⁅lcDerivMinus X x, jtp x⁆ + ⁅X x, lcDerivMinus jtp x⁆) := by
    have hB_diff : DifferentiableAt ℝ (fun y ↦ B (X y) (jtp y)) x :=
      DifferentiableAt.comp (g := fun p : gAlg × gAlg ↦ B p.1 p.2) (f := fun y ↦ (X y, jtp y)) x
        (B.isBoundedBilinearMap.hasFDerivAt (X x, jtp x)).differentiableAt (hXd.prodMk hjtp)
    rw [show (fun y ↦ opPlus (X y) (jtp y)) = fun y ↦ jtp y + B (X y) (jtp y) from
      funext fun y ↦ by
        simp only [opPlus_apply, B, GroupLieAlgebra.lieContinuousBilin_apply],
      lcDerivMinus_add hjtp hB_diff, hbr_d]
  have h2 : lcDerivMinus (fun y ↦ lcDerivPlus X y - (2 : ℝ) • vp y) x =
      lcDerivPlus (lcDerivMinus X) x - (2 : ℝ) • lcDerivMinus vp x := by
    have hsub := lcDerivMinus_sub hdXp_d (g := fun y ↦ (2 : ℝ) • vp y) (hvp.const_smul (2 : ℝ))
    have hsm := lcDerivMinus_smul (2 : ℝ) hvp
    rw [hsub, hsm, lcDerivPlus_lcDerivMinus_comm hX]
  have hdXm : lcDerivMinus X x = -opMinus (X x) (jtm x) - (2 : ℝ) • vm x := by
    rw [hjtm_eq]; module
  rw [h1, h2, hdXm, sub_lie, neg_lie, smul_lie] at hdl
  have hsol := eq_sub_of_add_eq hdl
  conv_lhs => rw [hsol]
  simp only [sub_eq_add_neg, neg_add]; abel

/-- Sum of differentiated gauge EOMs Eq. (27):
`∂_+ j̃_- + ∂_- j̃_+ =
  -2 (∂_+ v_- + ∂_- v_+ + [j̃_+, v_-] + [j̃_-, v_+]) + [j̃_+, [X, j̃_-]] - [j̃_-, [X, j̃_+]] +
    [X, ∂_+ j̃_- - ∂_- j̃_+]`. -/
theorem lcDerivPlus_tdualCurrentMinus_add_lcDerivMinus_tdualCurrentPlus
    {X jtp jtm vp vm : ℝ × ℝ → gAlg} {x : ℝ × ℝ}
    (hX : ContDiffAt ℝ 2 X x) (hjtp : DifferentiableAt ℝ jtp x) (hjtm : DifferentiableAt ℝ jtm x)
    (hvp : DifferentiableAt ℝ vp x) (hvm : DifferentiableAt ℝ vm x)
    (hjtp_eq : ∀ᶠ y in 𝓝 x, opPlus (X y) (jtp y) = lcDerivPlus X y - (2 : ℝ) • vp y)
    (hjtm_eq : ∀ᶠ y in 𝓝 x, opMinus (X y) (jtm y) = -(lcDerivMinus X y + (2 : ℝ) • vm y)) :
    lcDerivPlus jtm x + lcDerivMinus jtp x =
      -(2 : ℝ) • (lcDerivPlus vm x + lcDerivMinus vp x + ⁅jtp x, vm x⁆ + ⁅jtm x, vp x⁆) +
        ⁅jtp x, ⁅X x, jtm x⁆⁆ - ⁅jtm x, ⁅X x, jtp x⁆⁆ +
        ⁅X x, lcDerivPlus jtm x - lcDerivMinus jtp x⁆ := by
  let _ : LieGroup I (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  have hp := lcDerivPlus_tdualCurrentMinus_eq hX hjtm hvm (mem_of_mem_nhds hjtp_eq) hjtm_eq
  have hm := lcDerivMinus_tdualCurrentPlus_eq hX hjtp hvp (mem_of_mem_nhds hjtm_eq) hjtp_eq
  conv_lhs => rw [hp, hm]
  rw [opPlus_apply, opMinus_apply]
  rw [add_lie, sub_lie, lie_sub]
  simp only [sub_eq_add_neg]
  have h1 : ⁅jtm x, jtp x⁆ = -⁅jtp x, jtm x⁆ := by rw [← lie_skew]
  have h2 : ⁅⁅X x, jtp x⁆, jtm x⁆ = -⁅jtm x, ⁅X x, jtp x⁆⁆ := by rw [← lie_skew]
  have h3 : -⁅⁅X x, jtm x⁆, jtp x⁆ = ⁅jtp x, ⁅X x, jtm x⁆⁆ := by rw [← lie_skew, neg_neg]
  have h4 : ⁅vp x, jtm x⁆ = -⁅jtm x, vp x⁆ := by rw [← lie_skew]
  have h5 : ⁅vm x, jtp x⁆ = -⁅jtp x, vm x⁆ := by rw [← lie_skew]
  rw [h1, h2, h3, h4, h5]
  module

/-- Conservation Eq. (28) of the T-dual deformed current `𝔍̃_± = -(j̃_± + 2 v_±)`:
`∂_+ 𝔍̃_- + ∂_- 𝔍̃_+ = 0` on-shell of the gauge, $X$, and auxiliary EOMs. -/
theorem tdualCurrent_conserved_of_flatness {trBilin : TrB} {Ederiv : ℝ}
    {X jtp jtm vp vm : ℝ × ℝ → gAlg} {x : ℝ × ℝ}
    (hX : ContDiffAt ℝ 2 X x) (hjtp : DifferentiableAt ℝ jtp x) (hjtm : DifferentiableAt ℝ jtm x)
    (hvp : DifferentiableAt ℝ vp x) (hvm : DifferentiableAt ℝ vm x)
    (hjtp_eq : ∀ᶠ y in 𝓝 x, opPlus (X y) (jtp y) = lcDerivPlus X y - (2 : ℝ) • vp y)
    (hjtm_eq : ∀ᶠ y in 𝓝 x, opMinus (X y) (jtm y) = -(lcDerivMinus X y + (2 : ℝ) • vm y))
    (hflat : lightconeCurvature (jtp x) (jtm x) (lcDerivPlus jtm x) (lcDerivMinus jtp x) = 0)
    (haux : AuxFieldEOM trBilin Ederiv (jtp x) (jtm x) (vp x) (vm x)) :
    lcDerivPlus (fun y ↦ afsmCurrentMinus (jtm y) (vm y)) x +
      lcDerivMinus (fun y ↦ afsmCurrentPlus (jtp y) (vp y)) x = 0 := by
  let _ : LieGroup I (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  have hsum := lcDerivPlus_tdualCurrentMinus_add_lcDerivMinus_tdualCurrentPlus
    hX hjtp hjtm hvp hvm hjtp_eq hjtm_eq
  have hjac : ⁅jtp x, ⁅X x, jtm x⁆⁆ - ⁅jtm x, ⁅X x, jtp x⁆⁆ = ⁅X x, ⁅jtp x, jtm x⁆⁆ := by
    have h0 := lie_jacobi (jtp x) (X x) (jtm x)
    rw [← lie_skew (jtm x) (jtp x), lie_neg, ← lie_skew (jtp x) (X x), lie_neg] at h0
    apply sub_eq_zero.mp
    calc
      ⁅jtp x, ⁅X x, jtm x⁆⁆ - ⁅jtm x, ⁅X x, jtp x⁆⁆ - ⁅X x, ⁅jtp x, jtm x⁆⁆
          = ⁅jtp x, ⁅X x, jtm x⁆⁆ + -⁅X x, ⁅jtp x, jtm x⁆⁆ + -⁅jtm x, ⁅X x, jtp x⁆⁆ := by abel
      _ = 0 := h0
  have hcurv : ⁅X x, lcDerivPlus jtm x - lcDerivMinus jtp x + ⁅jtp x, jtm x⁆⁆ = 0 := by
    rw [← lightconeCurvature_def, hflat, lie_zero]
  have hsk : ⁅jtp x, vm x⁆ + ⁅jtm x, vp x⁆ = 0 := by
    have h1 := bracket_aux_current_skew haux
    rw [← lie_skew (jtp x) (vm x), h1, neg_neg, ← lie_skew (jtm x) (vp x)]; abel
  have hd1 := lcDerivPlus_smul (-1 : ℝ)
    (f := fun y ↦ jtm y + (2 : ℝ) • vm y) (hjtm.add (hvm.const_smul (2 : ℝ)))
  have hd2 := lcDerivMinus_smul (-1 : ℝ)
    (f := fun y ↦ jtp y + (2 : ℝ) • vp y) (hjtp.add (hvp.const_smul (2 : ℝ)))
  have hd3 := lcDerivPlus_add hjtm (g := fun y ↦ (2 : ℝ) • vm y) (hvm.const_smul (2 : ℝ))
  have hd4 := lcDerivPlus_smul (2 : ℝ) hvm
  have hd5 := lcDerivMinus_add hjtp (g := fun y ↦ (2 : ℝ) • vp y) (hvp.const_smul (2 : ℝ))
  have hd6 := lcDerivMinus_smul (2 : ℝ) hvp
  rw [show (fun y ↦ afsmCurrentMinus (jtm y) (vm y)) =
      fun y ↦ (-1 : ℝ) • (jtm y + (2 : ℝ) • vm y) from funext fun y ↦ by
        rw [afsmCurrentMinus_def]; module,
    show (fun y ↦ afsmCurrentPlus (jtp y) (vp y)) =
      fun y ↦ (-1 : ℝ) • (jtp y + (2 : ℝ) • vp y) from funext fun y ↦ by
        rw [afsmCurrentPlus_def]; module,
    hd1, hd2]
  rw [hd3, hd5]; rw [hd4, hd6]
  have hcurv' : ⁅X x, ⁅jtp x, jtm x⁆⁆ + ⁅X x, lcDerivPlus jtm x - lcDerivMinus jtp x⁆ = 0 := by
    rw [← lie_add]
    have heq : ⁅jtp x, jtm x⁆ + (lcDerivPlus jtm x - lcDerivMinus jtp x) =
        lcDerivPlus jtm x - lcDerivMinus jtp x + ⁅jtp x, jtm x⁆ := by abel
    rw [heq, hcurv]
  have hsum' : lcDerivPlus jtm x + lcDerivMinus jtp x =
      -(2 : ℝ) • (lcDerivPlus vm x + lcDerivMinus vp x) := by
    have hsum1 : lcDerivPlus jtm x + lcDerivMinus jtp x =
        -(2 : ℝ) • ((lcDerivPlus vm x + lcDerivMinus vp x) + (⁅jtp x, vm x⁆ + ⁅jtm x, vp x⁆)) +
          ((⁅jtp x, ⁅X x, jtm x⁆⁆ - ⁅jtm x, ⁅X x, jtp x⁆⁆) +
            ⁅X x, lcDerivPlus jtm x - lcDerivMinus jtp x⁆) := by
      rw [hsum]; abel_nf
    rw [hjac, hcurv', hsk, add_zero, add_zero] at hsum1
    exact hsum1
  simp only [neg_smul, one_smul, neg_add_rev]
  have hrewrite :
      -((2 : ℝ) • lcDerivPlus vm x) + -lcDerivPlus jtm x +
          (-((2 : ℝ) • lcDerivMinus vp x) + -lcDerivMinus jtp x) =
        -(lcDerivPlus jtm x + lcDerivMinus jtp x) -
          (2 : ℝ) • (lcDerivPlus vm x + lcDerivMinus vp x) := by
    module
  rw [hrewrite, hsum']
  module

end TDualConservation

/-! ### 5. T-Dual Auxiliary EOM Eq. (29), T-Dual Lax Eq. (30), and `SO(3)` Witness -/

section TDualAuxAndLax

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

local notation "gAlg" => GroupLieAlgebra I G
local notation "TrB" => GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ

/-- Exact Fréchet derivative of `tdualAFSMLagrangian` with respect to `(v_+, v_-)`. -/
theorem hasFDerivAt_tdualAFSMLagrangian_aux {trBilin : TrB} [IsInvariantTrace I G trBilin]
    {Efn : ℝ → ℝ} {dE : ℝ} {X : gAlg} (hp : IsUnit (opPlus X)) (hm : IsUnit (opMinus X))
    (dXp dXm vp vm : gAlg) (hE : HasDerivAt Efn dE (afsmNu trBilin vp vm)) :
    let jtp := tdualCurrentPlus (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) dXp vp
    let jtm := tdualCurrentMinus (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) dXm vm
    HasFDerivAt (fun p : gAlg × gAlg ↦
        tdualAFSMLagrangian trBilin Efn (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) dXp dXm p.1 p.2)
      ((trBilin.flip (vm + jtm + (2 * dE * trBilin vm vm) • vp)).comp
          (ContinuousLinearMap.fst ℝ gAlg gAlg) +
        (trBilin.flip (vp + jtp + (2 * dE * trBilin vp vp) • vm)).comp
          (ContinuousLinearMap.snd ℝ gAlg gAlg)) (vp, vm) := by
  dsimp only
  let fst := ContinuousLinearMap.fst ℝ gAlg gAlg; let snd := ContinuousLinearMap.snd ℝ gAlg gAlg
  let opPInv : gAlg →L[ℝ] gAlg := ↑hp.unit⁻¹
  let opMInv : gAlg →L[ℝ] gAlg := ↑hm.unit⁻¹
  let f1 : gAlg × gAlg → gAlg := fun p ↦ dXp - (2 : ℝ) • p.1
  let f2 : gAlg × gAlg → gAlg := fun p ↦ opMInv (dXm + (2 : ℝ) • p.2)
  have hf1 : HasFDerivAt f1 (-(2 : ℝ) • fst) (vp, vm) :=
    ((hasFDerivAt_const (𝕜 := ℝ) dXp (vp, vm)).sub
      (fst.hasFDerivAt.const_smul (2 : ℝ))).congr_fderiv (by ext a <;> simp [fst])
  have hf2 : HasFDerivAt f2 (opMInv.comp ((2 : ℝ) • snd)) (vp, vm) :=
    opMInv.hasFDerivAt.comp (vp, vm)
      (((hasFDerivAt_const (𝕜 := ℝ) dXm (vp, vm)).add
        (snd.hasFDerivAt.const_smul (2 : ℝ))).congr_fderiv (by ext a <;> simp [snd]))
  have h1 := ((trBilin.isBoundedBilinearMap.hasFDerivAt (f1 (vp, vm), f2 (vp, vm))).comp (vp, vm)
    (hf1.prodMk hf2)).const_mul (1 / 2 : ℝ)
  have h5 := hE.comp_hasFDerivAt (vp, vm) ((((trBilin.isBoundedBilinearMap.hasFDerivAt
    (vp, vp)).comp (vp, vm) (fst.hasFDerivAt.prodMk fst.hasFDerivAt)).mul
    ((trBilin.isBoundedBilinearMap.hasFDerivAt (vm, vm)).comp (vp, vm)
      (snd.hasFDerivAt.prodMk snd.hasFDerivAt))).congr_of_eventuallyEq
    (Eventually.of_forall fun p ↦ afsmNu_def trBilin p.1 p.2))
  refine ((h1.add (trBilin.isBoundedBilinearMap.hasFDerivAt (vp, vm))).add h5).congr_of_eventuallyEq
    (Eventually.of_forall fun p ↦ by simp only [tdualAFSMLagrangian_def]; rfl) |>.congr_fderiv
    (ContinuousLinearMap.ext fun ⟨δ₁, δ₂⟩ ↦ ?_)
  have hopP : opPlus X (opPInv (dXp - (2 : ℝ) • vp)) = dXp - (2 : ℝ) • vp :=
    DFunLike.congr_fun hp.unit.mul_inv _
  have hopM : opMinus X (opMInv δ₂) = δ₂ := DFunLike.congr_fun hm.unit.mul_inv _
  have hadj : trBilin (dXp - (2 : ℝ) • vp) (opMInv δ₂) =
      trBilin (opPInv (dXp - (2 : ℝ) • vp)) δ₂ := by
    conv_lhs => rw [← hopP]
    rw [trBilin_opPlus_left, hopM]
  simp only [add_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.prod_apply, neg_apply,
    IsBoundedBilinearMap.deriv_apply, smul_apply, smul_eq_mul, map_add, map_neg, map_smul,
    tdualCurrentPlus_def, tdualCurrentMinus_def, fst, snd, f1, f2]
  change (1 / 2 : ℝ) * (2 * trBilin (dXp - (2 : ℝ) • vp) (opMInv δ₂) +
      (-2 * trBilin δ₁ (opMInv dXm) + 2 * (-2 * trBilin δ₁ (opMInv vm)))) +
    (trBilin vp δ₂ + trBilin δ₁ vm) +
    dE * (trBilin vp vp * (trBilin vm δ₂ + trBilin δ₂ vm) +
      trBilin vm vm * (trBilin vp δ₁ + trBilin δ₁ vp)) =
    trBilin δ₁ vm + -(trBilin δ₁ (opMInv dXm) + 2 * trBilin δ₁ (opMInv vm)) +
      2 * dE * trBilin vm vm * trBilin δ₁ vp +
    (trBilin δ₂ vp + trBilin δ₂ (opPInv (dXp - (2 : ℝ) • vp)) +
      2 * dE * trBilin vp vp * trBilin δ₂ vm)
  rw [hadj, trBilin_symm (opPInv (dXp - (2 : ℝ) • vp)) δ₂,
    trBilin_symm vp δ₂, trBilin_symm vm δ₂, trBilin_symm vp δ₁]; ring

private lemma pair_flip_add_eq_zero_iff_td {trBilin : TrB} [IsInvariantTrace I G trBilin]
    (a b : gAlg) :
    (trBilin.flip a).comp (ContinuousLinearMap.fst ℝ gAlg gAlg) +
      (trBilin.flip b).comp (ContinuousLinearMap.snd ℝ gAlg gAlg) = 0 ↔
      a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ⟨trBilin_eq_zero_of_forall_left (I := I) (G := G) (trBilin := trBilin) fun δ ↦
    ?_, trBilin_eq_zero_of_forall_left (I := I) (G := G) (trBilin := trBilin) fun δ ↦ ?_⟩,
    fun ⟨ha, hb⟩ ↦ ContinuousLinearMap.ext fun _ ↦ by simp [ha, hb]⟩
  · simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', map_zero, add_zero, ContinuousLinearMap.flip_apply,
      zero_apply] using congrArg (· (δ, 0)) h
  · simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', map_zero, zero_add, ContinuousLinearMap.flip_apply,
      zero_apply] using congrArg (· (0, δ)) h

/-- T-dual auxiliary field EOM Eq. (29): stationary with respect to `(v_+, v_-)` iff
`j̃_± + v_± + 2 E'(ν) tr(v_± v_±) v_∓ = 0`. -/
theorem fderiv_tdualAFSMLagrangian_aux_eq_zero_iff {trBilin : TrB} [IsInvariantTrace I G trBilin]
    {Efn : ℝ → ℝ} {dE : ℝ} {X : gAlg} (hp : IsUnit (opPlus X)) (hm : IsUnit (opMinus X))
    (dXp dXm vp vm : gAlg) (hE : HasDerivAt Efn dE (afsmNu trBilin vp vm)) :
    fderiv ℝ (fun p : gAlg × gAlg ↦
        tdualAFSMLagrangian trBilin Efn (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) dXp dXm p.1 p.2)
        (vp, vm) = 0 ↔
      AuxFieldEOM trBilin dE
        (tdualCurrentPlus (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) dXp vp)
        (tdualCurrentMinus (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) dXm vm) vp vm := by
  rw [(hasFDerivAt_tdualAFSMLagrangian_aux hp hm dXp dXm vp vm hE).fderiv,
    pair_flip_add_eq_zero_iff_td, auxFieldEOM_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨eq_of_sub_eq_zero (by rw [← h2]; abel),
      eq_of_sub_eq_zero (by rw [← h1]; abel)⟩,
    fun ⟨hp', hm'⟩ ↦ ⟨by rw [hm']; abel, by rw [hp']; abel⟩⟩

/-- Flatness of the T-dual Lax connection Eq. (30) `\label{Tdual_Lax}` on-shell of the T-dual
$X$-EOM Eq. (25) and auxiliary EOM Eq. (29). -/
theorem tdualLaxCurvature_eq_zero_of_eom {trBilin : TrB} [IsInvariantTrace I G trBilin]
    {Efn : ℝ → ℝ} {dE : ℝ} {X vp vm : ℝ × ℝ → gAlg} {x : ℝ × ℝ}
    (hX : ContDiffAt ℝ 2 X x) (hvp : DifferentiableAt ℝ vp x) (hvm : DifferentiableAt ℝ vm x)
    (hp : ∀ᶠ y in 𝓝 x, IsUnit (opPlus (X y))) (hm : ∀ᶠ y in 𝓝 x, IsUnit (opMinus (X y)))
    (hjtp_d : DifferentiableAt ℝ (fun y ↦
      tdualCurrentPlus (Ring.inverse (opPlus (X y))) (lcDerivPlus X y) (vp y)) x)
    (hjtm_d : DifferentiableAt ℝ (fun y ↦
      tdualCurrentMinus (Ring.inverse (opMinus (X y))) (lcDerivMinus X y) (vm y)) x)
    (hE : HasDerivAt Efn dE (afsmNu trBilin (vp x) (vm x)))
    (heom_X :
      let jtp := fun y ↦ tdualCurrentPlus (Ring.inverse (opPlus (X y))) (lcDerivPlus X y) (vp y)
      let jtm := fun y ↦ tdualCurrentMinus (Ring.inverse (opMinus (X y))) (lcDerivMinus X y) (vm y)
      lightconeCurvature (jtp x) (jtm x) (lcDerivPlus jtm x) (lcDerivMinus jtp x) = 0)
    (heom_aux : fderiv ℝ (fun p : gAlg × gAlg ↦
        tdualAFSMLagrangian trBilin Efn (↑hm.self_of_nhds.unit⁻¹ : gAlg →L[ℝ] gAlg)
          (lcDerivPlus X x) (lcDerivMinus X x) p.1 p.2) (vp x, vm x) = 0)
    {z : ℝ} (hz : z ^ 2 ≠ 1) :
    let jtp := fun y ↦ tdualCurrentPlus (Ring.inverse (opPlus (X y))) (lcDerivPlus X y) (vp y)
    let jtm := fun y ↦ tdualCurrentMinus (Ring.inverse (opMinus (X y))) (lcDerivMinus X y) (vm y)
    lightconeCurvature (afsmLaxPlus z (jtp x) (vp x)) (afsmLaxMinus z (jtm x) (vm x))
      (lcDerivPlus (fun y ↦ afsmLaxMinus z (jtm y) (vm y)) x)
      (lcDerivMinus (fun y ↦ afsmLaxPlus z (jtp y) (vp y)) x) = 0 := by
  dsimp only
  let jtp := fun y ↦ tdualCurrentPlus (Ring.inverse (opPlus (X y))) (lcDerivPlus X y) (vp y)
  let jtm := fun y ↦ tdualCurrentMinus (Ring.inverse (opMinus (X y))) (lcDerivMinus X y) (vm y)
  have haux_eom : AuxFieldEOM trBilin dE (jtp x) (jtm x) (vp x) (vm x) := by
    have h0 := (fderiv_tdualAFSMLagrangian_aux_eq_zero_iff
      hp.self_of_nhds hm.self_of_nhds (lcDerivPlus X x) (lcDerivMinus X x) (vp x) (vm x) hE).mp
      heom_aux
    have hinvP : Ring.inverse (opPlus (X x)) = ↑hp.self_of_nhds.unit⁻¹ := by
      conv_lhs => rw [← hp.self_of_nhds.unit_spec]
      exact Ring.inverse_unit hp.self_of_nhds.unit
    have hinvM : Ring.inverse (opMinus (X x)) = ↑hm.self_of_nhds.unit⁻¹ := by
      conv_lhs => rw [← hm.self_of_nhds.unit_spec]
      exact Ring.inverse_unit hm.self_of_nhds.unit
    dsimp only [jtp, jtm]
    rwa [hinvP, hinvM]
  have hjtp_nhds : ∀ᶠ y in 𝓝 x, opPlus (X y) (jtp y) = lcDerivPlus X y - (2 : ℝ) • vp y :=
    hp.mono fun y hy ↦ by
      dsimp only [jtp]; rw [tdualCurrentPlus_def]; exact ringInverse_opPlus_apply hy
  have hjtm_nhds : ∀ᶠ y in 𝓝 x, opMinus (X y) (jtm y) = -(lcDerivMinus X y + (2 : ℝ) • vm y) :=
    hm.mono fun y hy ↦ by
      dsimp only [jtm]; rw [tdualCurrentMinus_def, map_neg, ringInverse_opMinus_apply hy]
  have hcons := tdualCurrent_conserved_of_flatness hX hjtp_d hjtm_d hvp hvm
    hjtp_nhds hjtm_nhds heom_X haux_eom
  exact (afsmLax_field_flat_iff hjtp_d hjtm_d hvp hvm haux_eom).mpr ⟨heom_X, hcons⟩ z hz

/-- Non-degenerate T-dual AFSM Lax integrability witness on `SO(3)`:
produces non-commuting `[X, Y] ≠ 0`, `z ≠ 0`, `z^2 ≠ 1`, non-zero auxiliary fields `v_± ≠ 0`,
non-zero T-dual currents `j̃_± ≠ 0`, invertible `1 ± ad_X`, satisfaction of both the T-dual
$X$-EOM Eq. (25) and T-dual auxiliary EOM Eq. (29), conservation of `𝔍̃`, and vanishing T-dual
Lax curvature Eq. (30). -/
theorem exists_nondegenerate_tdual_lax_witness :
    let SO3 := Matrix.specialOrthogonalGroup (Fin 3) ℝ
    let so3 := GroupLieAlgebra (𝓡 3) SO3
    ∃ (trBilin : so3 →L[ℝ] so3 →L[ℝ] ℝ) (_ : IsInvariantTrace (𝓡 3) SO3 trBilin)
      (Efn : ℝ → ℝ) (X Y : so3) (z : ℝ) (vp vm : ℝ × ℝ → so3)
      (_hp : IsUnit (opPlus X)) (hm : IsUnit (opMinus X)),
      ⁅X, Y⁆ ≠ 0 ∧ z ≠ 0 ∧ z ^ 2 ≠ 1 ∧ vp (0, 0) ≠ 0 ∧ vm (0, 0) ≠ 0 ∧
      let Xf : ℝ × ℝ → so3 := fun _ ↦ X
      let jtp := fun y ↦ tdualCurrentPlus (Ring.inverse (opPlus (Xf y))) (lcDerivPlus Xf y) (vp y)
      let jtm := fun y ↦
        tdualCurrentMinus (Ring.inverse (opMinus (Xf y))) (lcDerivMinus Xf y) (vm y)
      jtp (0, 0) ≠ 0 ∧ jtm (0, 0) ≠ 0 ∧
      lightconeCurvature (jtp (0, 0)) (jtm (0, 0))
        (lcDerivPlus jtm (0, 0)) (lcDerivMinus jtp (0, 0)) = 0 ∧
      fderiv ℝ (fun p : so3 × so3 ↦
        tdualAFSMLagrangian trBilin Efn (↑hm.unit⁻¹ : so3 →L[ℝ] so3)
          (lcDerivPlus Xf (0, 0)) (lcDerivMinus Xf (0, 0)) p.1 p.2) (vp (0, 0), vm (0, 0)) = 0 ∧
      lightconeCurvature (afsmLaxPlus z (jtp (0, 0)) (vp (0, 0)))
        (afsmLaxMinus z (jtm (0, 0)) (vm (0, 0)))
        (lcDerivPlus (fun y ↦ afsmLaxMinus z (jtm y) (vm y)) (0, 0))
        (lcDerivMinus (fun y ↦ afsmLaxPlus z (jtp y) (vp y)) (0, 0)) = 0 := by
  dsimp only
  obtain ⟨trBilin, htr, hpos⟩ := exists_isInvariantTrace_posDef_soThree
  obtain ⟨X, Y, hXY⟩ := soThree_groupLieAlgebra_bracket_ne_zero
  let _ : IsInvariantTrace (𝓡 3) (Matrix.specialOrthogonalGroup (Fin 3) ℝ) trBilin := htr
  have hXne : X ≠ 0 := fun h ↦ hXY (by rw [h, zero_lie])
  have htrX_pos : 0 < trBilin X X := hpos X hXne
  have hp := isUnit_opPlus_of_posDef hpos X
  have hm := isUnit_opMinus_of_posDef hpos X
  let dE : ℝ := (2 * trBilin X X)⁻¹
  let Efn : ℝ → ℝ := fun ν ↦ dE * ν
  let z : ℝ := 1 / 2
  let vp : ℝ × ℝ → GroupLieAlgebra (𝓡 3) (Matrix.specialOrthogonalGroup (Fin 3) ℝ) := fun _ ↦ X
  let vm : ℝ × ℝ → GroupLieAlgebra (𝓡 3) (Matrix.specialOrthogonalGroup (Fin 3) ℝ) := fun _ ↦ X
  let Xf : ℝ × ℝ → GroupLieAlgebra (𝓡 3) (Matrix.specialOrthogonalGroup (Fin 3) ℝ) := fun _ ↦ X
  have hopP_self : opPlus X X = X := by rw [opPlus_apply, lie_self, add_zero]
  have hopM_self : opMinus X X = X := by rw [opMinus_apply, lie_self, sub_zero]
  have hinvP_self : Ring.inverse (opPlus X) X = X := by
    have h1 := DFunLike.congr_fun (Ring.inverse_mul_cancel (opPlus X) hp) X
    change Ring.inverse (opPlus X) (opPlus X X) = X at h1
    rwa [hopP_self] at h1
  have hinvM_self : Ring.inverse (opMinus X) X = X := by
    have h1 := DFunLike.congr_fun (Ring.inverse_mul_cancel (opMinus X) hm) X
    change Ring.inverse (opMinus X) (opMinus X X) = X at h1
    rwa [hopM_self] at h1
  have hjtp_const : ∀ y, tdualCurrentPlus (Ring.inverse (opPlus (Xf y))) (lcDerivPlus Xf y) (vp y) =
      -(2 : ℝ) • X := fun y ↦ by
    simp only [Xf, vp, tdualCurrentPlus_def, lcDerivPlus_const, zero_sub, map_neg, map_smul,
      hinvP_self, neg_smul]
  have hjtm_const : ∀ y,
      tdualCurrentMinus (Ring.inverse (opMinus (Xf y))) (lcDerivMinus Xf y) (vm y) =
      -(2 : ℝ) • X := fun y ↦ by
    simp only [Xf, vm, tdualCurrentMinus_def, lcDerivMinus_const, zero_add, map_smul, hinvM_self,
      neg_smul]
  have hjtp_ne : -(2 : ℝ) • X ≠ 0 := smul_ne_zero (by norm_num) hXne
  have hflat : lightconeCurvature (-(2 : ℝ) • X) (-(2 : ℝ) • X)
      (lcDerivPlus (fun _ ↦ -(2 : ℝ) • X) (0, 0))
      (lcDerivMinus (fun _ ↦ -(2 : ℝ) • X) (0, 0)) = 0 := by
    rw [lightconeCurvature_def, lcDerivPlus_const, lcDerivMinus_const, sub_zero, zero_add,
      smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
  have hE : HasDerivAt Efn dE (afsmNu trBilin X X) := by
    simpa only [Efn, id_eq, mul_one] using (hasDerivAt_id (afsmNu trBilin X X)).const_mul dE
  have haux_rel : AuxFieldEOM trBilin dE (-(2 : ℝ) • X) (-(2 : ℝ) • X) X X := by
    rw [auxFieldEOM_iff]
    have hcoeff : 2 * dE * trBilin X X = 1 := by
      have h2tr : 2 * trBilin X X ≠ 0 := mul_ne_zero (by norm_num) htrX_pos.ne'
      calc 2 * dE * trBilin X X = (2 * trBilin X X) * (2 * trBilin X X)⁻¹ := by
            dsimp only [dE]; ring
        _ = 1 := mul_inv_cancel₀ h2tr
    rw [hcoeff, one_smul]
    exact ⟨by module, by module⟩
  have heom_aux : fderiv ℝ (fun p : GroupLieAlgebra (𝓡 3)
        (Matrix.specialOrthogonalGroup (Fin 3) ℝ) ×
        GroupLieAlgebra (𝓡 3) (Matrix.specialOrthogonalGroup (Fin 3) ℝ) ↦
      tdualAFSMLagrangian trBilin Efn (↑hm.unit⁻¹)
        (lcDerivPlus Xf (0, 0)) (lcDerivMinus Xf (0, 0)) p.1 p.2) (vp (0, 0), vm (0, 0)) = 0 := by
    rw [fderiv_tdualAFSMLagrangian_aux_eq_zero_iff hp hm _ _ _ _ hE]
    have hinvP : (↑hp.unit⁻¹ : GroupLieAlgebra (𝓡 3) (Matrix.specialOrthogonalGroup (Fin 3) ℝ) →L[ℝ]
        GroupLieAlgebra (𝓡 3) (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) =
        Ring.inverse (opPlus X) := by
      conv_rhs => rw [← hp.unit_spec]
      exact (Ring.inverse_unit hp.unit).symm
    have hinvM : (↑hm.unit⁻¹ : GroupLieAlgebra (𝓡 3) (Matrix.specialOrthogonalGroup (Fin 3) ℝ) →L[ℝ]
        GroupLieAlgebra (𝓡 3) (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) =
        Ring.inverse (opMinus X) := by
      conv_rhs => rw [← hm.unit_spec]
      exact (Ring.inverse_unit hm.unit).symm
    dsimp only [Xf, vp, vm]
    rw [tdualCurrentPlus_def, tdualCurrentMinus_def, lcDerivPlus_const, lcDerivMinus_const,
      zero_sub, zero_add, map_neg, map_smul, map_smul, hinvP, hinvM, hinvP_self, hinvM_self,
      ← neg_smul]
    exact haux_rel
  have hflat' : lightconeCurvature (-(2 : ℝ) • X) (-(2 : ℝ) • X)
      (lcDerivPlus (fun y ↦ tdualCurrentMinus (Ring.inverse (opMinus (Xf y)))
        (lcDerivMinus Xf y) (vm y)) (0, 0))
      (lcDerivMinus (fun y ↦ tdualCurrentPlus (Ring.inverse (opPlus (Xf y)))
        (lcDerivPlus Xf y) (vp y)) (0, 0)) = 0 := by
    rw [funext hjtp_const, funext hjtm_const]
    exact hflat
  have hflat'' :
      let jtp := fun y ↦ tdualCurrentPlus (Ring.inverse (opPlus (Xf y))) (lcDerivPlus Xf y) (vp y)
      let jtm := fun y ↦
        tdualCurrentMinus (Ring.inverse (opMinus (Xf y))) (lcDerivMinus Xf y) (vm y)
      lightconeCurvature (jtp (0, 0)) (jtm (0, 0))
        (lcDerivPlus jtm (0, 0)) (lcDerivMinus jtp (0, 0)) = 0 := by
    dsimp only
    rw [hjtp_const (0, 0), hjtm_const (0, 0)]
    exact hflat'
  refine ⟨trBilin, htr, Efn, X, Y, z, vp, vm, hp, hm, hXY, by norm_num [z], by norm_num [z],
    hXne, hXne, ?_⟩
  rw [hjtp_const (0, 0), hjtm_const (0, 0)]
  refine ⟨hjtp_ne, hjtp_ne, hflat', heom_aux, ?_⟩
  have hlax := tdualLaxCurvature_eq_zero_of_eom (trBilin := trBilin) (Efn := Efn) (dE := dE)
    (X := Xf) (vp := vp) (vm := vm) (x := (0, 0)) contDiffAt_const (differentiableAt_const _)
    (differentiableAt_const _) (Eventually.of_forall fun _ ↦ hp) (Eventually.of_forall fun _ ↦ hm)
    ((funext hjtp_const) ▸ differentiableAt_const _)
    ((funext hjtm_const) ▸ differentiableAt_const _) hE hflat'' heom_aux (z := z) (by norm_num [z])
  dsimp only [Xf] at hlax hjtp_const hjtm_const
  have h1_fn : (fun y ↦ afsmLaxMinus z (tdualCurrentMinus (Ring.inverse (opMinus X))
      (lcDerivMinus (fun _ ↦ X) y) (vm y)) (vm y)) =
      fun y ↦ afsmLaxMinus z (-(2 : ℝ) • X) (vm y) :=
    funext fun y ↦ congrArg (fun u ↦ afsmLaxMinus z u (vm y)) (hjtm_const y)
  have h2_fn : (fun y ↦ afsmLaxPlus z (tdualCurrentPlus (Ring.inverse (opPlus X))
      (lcDerivPlus (fun _ ↦ X) y) (vp y)) (vp y)) =
      fun y ↦ afsmLaxPlus z (-(2 : ℝ) • X) (vp y) :=
    funext fun y ↦ congrArg (fun u ↦ afsmLaxPlus z u (vp y)) (hjtp_const y)
  have h1 := congrArg (fun f ↦ lcDerivPlus f (0, 0)) h1_fn
  have h2 := congrArg (fun f ↦ lcDerivMinus f (0, 0)) h2_fn
  rw [hjtp_const (0, 0), hjtm_const (0, 0), h1, h2] at hlax
  exact (congrArg₂
    (lightconeCurvature (afsmLaxPlus z (-(2 : ℝ) • X) (vp (0, 0)))
      (afsmLaxMinus z (-(2 : ℝ) • X) (vm (0, 0)))) h1 h2).trans hlax

end TDualAuxAndLax

end Papers.arxiv_2407_11636
