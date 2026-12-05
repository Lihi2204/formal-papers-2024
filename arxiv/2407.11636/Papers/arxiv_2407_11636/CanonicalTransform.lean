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

public import Papers.arxiv_2407_11636.Integrability

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Canonical Transformation and Hamiltonian Equivalence of T-Dual AFSM

Formalization of the Legendre Hamiltonians, first variation of the Type-1 generating functional
Eq. (31), and exact Hamiltonian and spatial Lax equivalence of Section V of Bielli, Ferko, Smith,
and Tartaglino-Mazzucchelli (`arXiv:2407.11636v2`,
`arxiv_v2.tex:1039-1047`), verified under standard Lean axioms.
-/

public section
noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff GroupLieAlgebra Manifold Matrix Matrix.Norms.Operator Topology

namespace Papers.arxiv_2407_11636

private def lieToModelCT {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (G : Type*)
    [TopologicalSpace G] [ChartedSpace H G] [Group G] : GroupLieAlgebra I G ≃L[ℝ] E where
  toFun v := v; invFun v := v; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  continuous_toFun := continuous_id; continuous_invFun := continuous_id

private lemma withLieInstsCT {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] {P : Prop}
    (h : [CompleteSpace E] → [LieGroup I (minSmoothness ℝ 3) G] →
      [BoundarylessManifold I G] → [T2Space G] → P) : P := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let _ : LieGroup I (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  let _ : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := minSmoothness ℝ 3) (by simp)
  let _ : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  exact h

private lemma pair_flip_add_eq_zero_iff_ct
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {trBilin : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ}
    [IsInvariantTrace I G trBilin] (a b : GroupLieAlgebra I G) :
    (trBilin.flip a).comp
        (ContinuousLinearMap.fst ℝ (GroupLieAlgebra I G) (GroupLieAlgebra I G)) +
      (trBilin.flip b).comp
        (ContinuousLinearMap.snd ℝ (GroupLieAlgebra I G) (GroupLieAlgebra I G)) = 0 ↔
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

/-! ### 1. AFSM and T-Dual AFSM Hamiltonians (`H = G_L`, `X = Λ`) -/

section Hamiltonians

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

local notation "gAlg" => GroupLieAlgebra I G
local notation "TrB" => GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- Canonical momentum conjugate to the target group field `g` in the AFSM:
$\Pi_\phi = j_\tau + v_+ + v_-$. -/
def afsmMomentum (jTau vp vm : gAlg) : gAlg := jTau + vp + vm
omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- Definitional formula for `afsmMomentum`. -/
theorem afsmMomentum_def (jTau vp vm : gAlg) :
    afsmMomentum jTau vp vm = jTau + vp + vm := by rw [afsmMomentum]
omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- Pointwise evaluation of `afsmMomentum`. -/
@[simp, grind =] theorem afsmMomentum_apply (jTau vp vm : gAlg) :
    afsmMomentum jTau vp vm = jTau + vp + vm := by rw [afsmMomentum_def]

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- AFSM Hamiltonian density $\mathcal{H}_{\mathrm{PCM}}^E(\Pi_\phi, j_\sigma, v_+, v_-)$. -/
def afsmHamiltonian (trBilin : TrB) (Efn : ℝ → ℝ) (piPhi jSigma vp vm : gAlg) : ℝ :=
  (1 / 2 : ℝ) * trBilin (piPhi - vp - vm) (piPhi - vp - vm) +
    (1 / 2 : ℝ) * trBilin jSigma jSigma - trBilin vp vm +
    trBilin jSigma (vp - vm) - Efn (afsmNu trBilin vp vm)
omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- Definitional formula for `afsmHamiltonian`. -/
theorem afsmHamiltonian_def (trBilin : TrB) (Efn : ℝ → ℝ) (piPhi jSigma vp vm : gAlg) :
    afsmHamiltonian trBilin Efn piPhi jSigma vp vm =
      (1 / 2 : ℝ) * trBilin (piPhi - vp - vm) (piPhi - vp - vm) +
        (1 / 2 : ℝ) * trBilin jSigma jSigma - trBilin vp vm +
        trBilin jSigma (vp - vm) - Efn (afsmNu trBilin vp vm) := by rw [afsmHamiltonian]
omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- Pointwise evaluation of `afsmHamiltonian`. -/
@[simp, grind =] theorem afsmHamiltonian_apply (trBilin : TrB) (Efn : ℝ → ℝ)
    (piPhi jSigma vp vm : gAlg) :
    afsmHamiltonian trBilin Efn piPhi jSigma vp vm =
      (1 / 2 : ℝ) * trBilin (piPhi - vp - vm) (piPhi - vp - vm) +
        (1 / 2 : ℝ) * trBilin jSigma jSigma - trBilin vp vm +
        trBilin jSigma (vp - vm) - Efn (afsmNu trBilin vp vm) := by
  rw [afsmHamiltonian_def]

/-- Legendre transform identity `tr(Π_φ, j_τ) - L_PCM^E = H_PCM^E` with `j_± = j_τ ± j_σ`. -/
theorem afsm_legendre_eq {trBilin : TrB} [IsInvariantTrace I G trBilin]
    (Efn : ℝ → ℝ) (jTau jSigma vp vm : gAlg) :
    let piPhi := afsmMomentum jTau vp vm
    trBilin piPhi jTau - afsmLagrangian trBilin Efn vp vm (jTau + jSigma) (jTau - jSigma) =
      afsmHamiltonian trBilin Efn piPhi jSigma vp vm := by
  dsimp only; rw [afsmMomentum_def, afsmLagrangian_def, afsmHamiltonian_def]
  have hp : jTau + vp + vm - vp - vm = jTau := by abel
  rw [hp]
  simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul]
  rw [trBilin_symm jSigma jTau, trBilin_symm vp jTau, trBilin_symm vm jTau,
    trBilin_symm jSigma vm, trBilin_symm jSigma vp]; ring

/-- Stationarity of `afsmHamiltonian` with respect to `(v_+, v_-)` is equivalent to the auxiliary
field EOM Eq. (9b) in worldsheet coordinates `j_± = j_τ ± j_σ` with `j_τ = Π_φ - v_+ - v_-`. -/
theorem fderiv_afsmHamiltonian_aux_eq_zero_iff {trBilin : TrB} [IsInvariantTrace I G trBilin]
    {Efn : ℝ → ℝ} {dE : ℝ} (piPhi jSigma vp vm : gAlg)
    (hE : HasDerivAt Efn dE (afsmNu trBilin vp vm)) :
    fderiv ℝ (fun p : gAlg × gAlg ↦ afsmHamiltonian trBilin Efn piPhi jSigma p.1 p.2) (vp, vm) = 0 ↔
      AuxFieldEOM trBilin dE ((piPhi - vp - vm) + jSigma) ((piPhi - vp - vm) - jSigma) vp vm := by
  let fst := ContinuousLinearMap.fst ℝ gAlg gAlg; let snd := ContinuousLinearMap.snd ℝ gAlg gAlg
  let u : gAlg × gAlg → gAlg := fun p ↦ piPhi - p.1 - p.2
  have hu : HasFDerivAt u (-(fst + snd)) (vp, vm) :=
    (((hasFDerivAt_const (𝕜 := ℝ) piPhi (vp, vm)).sub fst.hasFDerivAt).sub
      snd.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun p ↦ by
        simp [fst, snd]; abel)
  have h1 := ((trBilin.isBoundedBilinearMap.hasFDerivAt (u (vp, vm), u (vp, vm))).comp (vp, vm)
    (HasFDerivAt.prodMk hu hu)).const_mul (1 / 2 : ℝ)
  have h5 := hE.comp_hasFDerivAt (vp, vm) ((((trBilin.isBoundedBilinearMap.hasFDerivAt
    (vp, vp)).comp (vp, vm) (fst.hasFDerivAt.prodMk fst.hasFDerivAt)).mul
    ((trBilin.isBoundedBilinearMap.hasFDerivAt (vm, vm)).comp (vp, vm)
      (snd.hasFDerivAt.prodMk snd.hasFDerivAt))).congr_of_eventuallyEq
    (Eventually.of_forall fun p ↦ afsmNu_def trBilin p.1 p.2))
  have htot := (((h1.add_const ((1 / 2 : ℝ) * trBilin jSigma jSigma)).sub
    (trBilin.isBoundedBilinearMap.hasFDerivAt (vp, vm))).add
    ((trBilin jSigma).hasFDerivAt.comp (vp, vm) (fst.hasFDerivAt.sub snd.hasFDerivAt))).sub h5
  let jTau := piPhi - vp - vm
  have htot' : HasFDerivAt (fun p : gAlg × gAlg ↦ afsmHamiltonian trBilin Efn piPhi jSigma p.1 p.2)
      ((trBilin.flip (-(jTau - jSigma + vm + (2 * dE * trBilin vm vm) • vp))).comp fst +
      (trBilin.flip (-(jTau + jSigma + vp + (2 * dE * trBilin vp vp) • vm))).comp snd)
      (vp, vm) := by
    refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ by
      change (1 / 2 : ℝ) * trBilin (u p) (u p) + (1 / 2 : ℝ) * trBilin jSigma jSigma -
          trBilin p.1 p.2 + trBilin jSigma (p.1 - p.2) - Efn (afsmNu trBilin p.1 p.2) =
        afsmHamiltonian trBilin Efn piPhi jSigma p.1 p.2
      rw [afsmHamiltonian_def])).congr_fderiv (ContinuousLinearMap.ext fun ⟨δ₁, δ₂⟩ ↦ ?_)
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      Function.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.prod_apply, neg_apply,
      IsBoundedBilinearMap.deriv_apply, smul_eq_mul, map_neg, map_add, map_sub, map_smul,
      fst, snd, u, jTau]
    rw [trBilin_symm piPhi δ₁, trBilin_symm piPhi δ₂, trBilin_symm vp δ₁,
      trBilin_symm vm δ₁, trBilin_symm vp δ₂, trBilin_symm jSigma δ₁,
      trBilin_symm jSigma δ₂, trBilin_symm vm δ₂]; ring
  rw [htot'.fderiv, pair_flip_add_eq_zero_iff_ct, auxFieldEOM_iff]
  dsimp only [jTau]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' := neg_eq_zero.mp h1
    have h2' := neg_eq_zero.mp h2
    refine ⟨?_, ?_⟩
    · calc piPhi - vp - vm + jSigma
          = (piPhi - vp - vm + jSigma + vp + (2 * dE * trBilin vp vp) • vm) -
              vp - (2 * dE * trBilin vp vp) • vm := by abel
        _ = 0 - vp - (2 * dE * trBilin vp vp) • vm := by rw [h2']
        _ = -vp - (2 * dE * trBilin vp vp) • vm := by abel
    · calc piPhi - vp - vm - jSigma
          = (piPhi - vp - vm - jSigma + vm + (2 * dE * trBilin vm vm) • vp) -
              vm - (2 * dE * trBilin vm vm) • vp := by abel
        _ = 0 - vm - (2 * dE * trBilin vm vm) • vp := by rw [h1']
        _ = -vm - (2 * dE * trBilin vm vm) • vp := by abel
  · rintro ⟨hp, hm⟩
    refine ⟨neg_eq_zero.mpr ?_, neg_eq_zero.mpr ?_⟩
    · calc piPhi - vp - vm - jSigma + vm + (2 * dE * trBilin vm vm) • vp
          = (-vm - (2 * dE * trBilin vm vm) • vp) + vm +
              (2 * dE * trBilin vm vm) • vp := by rw [hm]
        _ = 0 := by abel
    · calc piPhi - vp - vm + jSigma + vp + (2 * dE * trBilin vp vp) • vm
          = (-vp - (2 * dE * trBilin vp vp) • vm) + vp +
              (2 * dE * trBilin vp vp) • vm := by rw [hp]
        _ = 0 := by abel

/-- At `E = 0`, eliminating `v_±` recovers `v_+ = -(j_τ + j_σ)`, `v_- = -(j_τ - j_σ)`, and
the undeformed PCM Hamiltonian $-\frac{1}{2}\mathrm{tr}(j_\tau^2 + j_\sigma^2)$ corresponding
to `pcmLagrangian = -(1 / 2) * tr(j_+ j_-)` under
$\partial_\pm = \partial_\tau \pm \partial_\sigma$. -/
theorem afsmHamiltonian_zero_eq_pcm {trBilin : TrB} [IsInvariantTrace I G trBilin]
    (piPhi jSigma vp vm : gAlg)
    (heom : fderiv ℝ (fun p : gAlg × gAlg ↦
      afsmHamiltonian trBilin (fun _ ↦ 0) piPhi jSigma p.1 p.2) (vp, vm) = 0) :
    let jTau := piPhi - vp - vm
    vp = -(jTau + jSigma) ∧ vm = -(jTau - jSigma) ∧
      afsmHamiltonian trBilin (fun _ ↦ 0) piPhi jSigma vp vm =
        -(1 / 2 : ℝ) * (trBilin jTau jTau + trBilin jSigma jSigma) := by
  intro jTau
  have hiff := (fderiv_afsmHamiltonian_aux_eq_zero_iff (Efn := fun _ ↦ 0) (dE := 0)
    piPhi jSigma vp vm (hasDerivAt_const _ 0)).mp heom
  simp only [auxFieldEOM_iff, mul_zero, zero_mul, zero_smul, sub_zero] at hiff
  have hvp : vp = -jTau - jSigma := by
    have h1 := congrArg Neg.neg hiff.1.symm
    rw [neg_neg] at h1
    rw [h1]; dsimp only [jTau]; module
  have hvm : vm = -jTau + jSigma := by
    have h2 := congrArg Neg.neg hiff.2.symm
    rw [neg_neg] at h2
    rw [h2]; dsimp only [jTau]; module
  refine ⟨by rw [hvp]; module, by rw [hvm]; module, ?_⟩
  rw [afsmHamiltonian_def]
  have hp0 : piPhi - vp - vm = jTau := rfl
  have hvpm : vp - vm = -(2 : ℝ) • jSigma := by rw [hvp, hvm]; module
  rw [hp0, hvpm, hvp, hvm]
  simp only [map_sub, map_add, map_neg, map_smul, sub_apply, neg_apply, smul_eq_mul]
  rw [trBilin_symm jTau jSigma]; ring

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- Canonical momentum conjugate to the T-dual field `Λ` (for `H = G_L`, `X = Λ`):
$\Pi_\Lambda = \tilde{j}_\sigma = \frac{1}{2}(\tilde{j}_+ - \tilde{j}_-)$. -/
def tdualMomentum (opPlusInv opMinusInv : gAlg →L[ℝ] gAlg) (dLambdaTau dLambdaSigma vp vm : gAlg) :
    gAlg :=
  (1 / 2 : ℝ) • (tdualCurrentPlus opPlusInv (dLambdaTau + dLambdaSigma) vp -
    tdualCurrentMinus opMinusInv (dLambdaTau - dLambdaSigma) vm)
omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- Definitional formula for `tdualMomentum`. -/
theorem tdualMomentum_def (opPlusInv opMinusInv : gAlg →L[ℝ] gAlg)
    (dLambdaTau dLambdaSigma vp vm : gAlg) :
    tdualMomentum opPlusInv opMinusInv dLambdaTau dLambdaSigma vp vm =
      (1 / 2 : ℝ) • (tdualCurrentPlus opPlusInv (dLambdaTau + dLambdaSigma) vp -
        tdualCurrentMinus opMinusInv (dLambdaTau - dLambdaSigma) vm) := by rw [tdualMomentum]
omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- Pointwise evaluation of `tdualMomentum`. -/
@[simp, grind =] theorem tdualMomentum_apply (opPlusInv opMinusInv : gAlg →L[ℝ] gAlg)
    (dLambdaTau dLambdaSigma vp vm : gAlg) :
    tdualMomentum opPlusInv opMinusInv dLambdaTau dLambdaSigma vp vm =
      (1 / 2 : ℝ) • (tdualCurrentPlus opPlusInv (dLambdaTau + dLambdaSigma) vp -
        tdualCurrentMinus opMinusInv (dLambdaTau - dLambdaSigma) vm) := by
  rw [tdualMomentum_def]

/-- Algebraic identity expressing
$\tilde{j}_\tau = \partial_\sigma \Lambda - [\Lambda, \Pi_\Lambda] - (v_+ + v_-)$
and $\tilde{j}_\pm = \tilde{j}_\tau \pm \Pi_\Lambda$. -/
theorem tdualCurrent_eq_of_momentum {Lambda dLambdaTau dLambdaSigma vp vm : gAlg}
    (hp : IsUnit (opPlus Lambda)) (hm : IsUnit (opMinus Lambda)) :
    let piLambda := tdualMomentum (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg)
      dLambdaTau dLambdaSigma vp vm
    let jtildeTau := dLambdaSigma - ⁅Lambda, piLambda⁆ - (vp + vm)
    tdualCurrentPlus (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (dLambdaTau + dLambdaSigma) vp =
      jtildeTau + piLambda ∧
    tdualCurrentMinus (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) (dLambdaTau - dLambdaSigma) vm =
      jtildeTau - piLambda := by
  let _ : LieGroup I (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  dsimp only
  let opPInv : gAlg →L[ℝ] gAlg := ↑hp.unit⁻¹; let opMInv : gAlg →L[ℝ] gAlg := ↑hm.unit⁻¹
  let jtp := tdualCurrentPlus opPInv (dLambdaTau + dLambdaSigma) vp
  let jtm := tdualCurrentMinus opMInv (dLambdaTau - dLambdaSigma) vm
  have hopP (v : gAlg) : opPlus Lambda (opPInv v) = v := DFunLike.congr_fun hp.unit.mul_inv v
  have hopM (v : gAlg) : opMinus Lambda (opMInv v) = v := DFunLike.congr_fun hm.unit.mul_inv v
  have h1 : opPlus Lambda jtp = dLambdaTau + dLambdaSigma - (2 : ℝ) • vp := by
    dsimp only [jtp]; rw [tdualCurrentPlus_def]; exact hopP _
  have h2 : opMinus Lambda jtm = -(dLambdaTau - dLambdaSigma + (2 : ℝ) • vm) := by
    dsimp only [jtm]; rw [tdualCurrentMinus_def, map_neg, hopM _]
  rw [opPlus_apply] at h1; rw [opMinus_apply] at h2
  have hsub : (1 / 2 : ℝ) • (jtp + jtm) =
      dLambdaSigma - ⁅Lambda, (1 / 2 : ℝ) • (jtp - jtm)⁆ - (vp + vm) := by
    have hadd : (jtp + ⁅Lambda, jtp⁆) + (jtm - ⁅Lambda, jtm⁆) =
        (2 : ℝ) • dLambdaSigma - (2 : ℝ) • (vp + vm) := by rw [h1, h2]; module
    have hmul := congrArg ((1 / 2 : ℝ) • ·) hadd
    have hL : (1 / 2 : ℝ) • ((jtp + ⁅Lambda, jtp⁆) + (jtm - ⁅Lambda, jtm⁆)) =
        (1 / 2 : ℝ) • (jtp + jtm) + ⁅Lambda, (1 / 2 : ℝ) • (jtp - jtm)⁆ := by
      rw [lie_smul, lie_sub]; module
    have hR : (1 / 2 : ℝ) • ((2 : ℝ) • dLambdaSigma - (2 : ℝ) • (vp + vm)) =
        dLambdaSigma - (vp + vm) := by module
    rw [hL, hR] at hmul
    calc (1 / 2 : ℝ) • (jtp + jtm) =
          ((1 / 2 : ℝ) • (jtp + jtm) + ⁅Lambda, (1 / 2 : ℝ) • (jtp - jtm)⁆) -
            ⁅Lambda, (1 / 2 : ℝ) • (jtp - jtm)⁆ := by abel
      _ = dLambdaSigma - ⁅Lambda, (1 / 2 : ℝ) • (jtp - jtm)⁆ - (vp + vm) := by
            rw [hmul]; abel
  refine ⟨?_, ?_⟩
  · calc jtp = (1 / 2 : ℝ) • (jtp + jtm) + (1 / 2 : ℝ) • (jtp - jtm) := by module
      _ = (dLambdaSigma - ⁅Lambda, (1 / 2 : ℝ) • (jtp - jtm)⁆ - (vp + vm)) +
            (1 / 2 : ℝ) • (jtp - jtm) := by rw [hsub]
  · calc jtm = (1 / 2 : ℝ) • (jtp + jtm) - (1 / 2 : ℝ) • (jtp - jtm) := by module
      _ = (dLambdaSigma - ⁅Lambda, (1 / 2 : ℝ) • (jtp - jtm)⁆ - (vp + vm)) -
            (1 / 2 : ℝ) • (jtp - jtm) := by rw [hsub]

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- T-dual AFSM Hamiltonian $\tilde{\mathcal{H}}(\Lambda, \Pi_\Lambda, \partial_\sigma \Lambda, v_+,
v_-)$. -/
def tdualAFSMHamiltonian (trBilin : TrB) (Efn : ℝ → ℝ)
    (Lambda piLambda dLambdaSigma vp vm : gAlg) : ℝ :=
  let jtildeTau := dLambdaSigma - ⁅Lambda, piLambda⁆ - (vp + vm)
  (1 / 2 : ℝ) * trBilin jtildeTau jtildeTau +
    (1 / 2 : ℝ) * trBilin piLambda piLambda - trBilin vp vm +
    trBilin piLambda (vp - vm) - Efn (afsmNu trBilin vp vm)
omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- Definitional formula for `tdualAFSMHamiltonian`. -/
theorem tdualAFSMHamiltonian_def (trBilin : TrB) (Efn : ℝ → ℝ)
    (Lambda piLambda dLambdaSigma vp vm : gAlg) :
    tdualAFSMHamiltonian trBilin Efn Lambda piLambda dLambdaSigma vp vm =
      let jtildeTau := dLambdaSigma - ⁅Lambda, piLambda⁆ - (vp + vm)
      (1 / 2 : ℝ) * trBilin jtildeTau jtildeTau +
        (1 / 2 : ℝ) * trBilin piLambda piLambda - trBilin vp vm +
        trBilin piLambda (vp - vm) - Efn (afsmNu trBilin vp vm) := by
  rw [tdualAFSMHamiltonian]
omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- Pointwise evaluation of `tdualAFSMHamiltonian`. -/
@[simp, grind =] theorem tdualAFSMHamiltonian_apply (trBilin : TrB) (Efn : ℝ → ℝ)
    (Lambda piLambda dLambdaSigma vp vm : gAlg) :
    tdualAFSMHamiltonian trBilin Efn Lambda piLambda dLambdaSigma vp vm =
      let jtildeTau := dLambdaSigma - ⁅Lambda, piLambda⁆ - (vp + vm)
      (1 / 2 : ℝ) * trBilin jtildeTau jtildeTau +
        (1 / 2 : ℝ) * trBilin piLambda piLambda - trBilin vp vm +
        trBilin piLambda (vp - vm) - Efn (afsmNu trBilin vp vm) := by
  rw [tdualAFSMHamiltonian_def]

/-- Fréchet derivative of `tdualAFSMLagrangian` with respect to $\partial_\tau \Lambda$ equals
`trBilin · Π_Λ`. -/
theorem hasFDerivAt_tdualAFSMLagrangian_dLambdaTau {trBilin : TrB} [IsInvariantTrace I G trBilin]
    (Efn : ℝ → ℝ) {Lambda : gAlg} (hp : IsUnit (opPlus Lambda)) (hm : IsUnit (opMinus Lambda))
    (dLambdaTau dLambdaSigma vp vm : gAlg) :
    HasFDerivAt (fun τDot : gAlg ↦
        tdualAFSMLagrangian trBilin Efn (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg)
          (τDot + dLambdaSigma) (τDot - dLambdaSigma) vp vm)
      (trBilin.flip (tdualMomentum (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg)
        (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) dLambdaTau dLambdaSigma vp vm)) dLambdaTau := by
  let opPInv : gAlg →L[ℝ] gAlg := ↑hp.unit⁻¹; let opMInv : gAlg →L[ℝ] gAlg := ↑hm.unit⁻¹
  let f1 : gAlg → gAlg := fun τDot ↦ τDot + dLambdaSigma - (2 : ℝ) • vp
  let f2 : gAlg → gAlg := fun τDot ↦ opMInv (τDot - dLambdaSigma + (2 : ℝ) • vm)
  have hf1 : HasFDerivAt f1 (ContinuousLinearMap.id ℝ gAlg) dLambdaTau :=
    ((hasFDerivAt_id dLambdaTau).add_const dLambdaSigma).sub_const ((2 : ℝ) • vp)
  have hf2 : HasFDerivAt f2 opMInv dLambdaTau :=
    opMInv.hasFDerivAt.comp dLambdaTau
      (((hasFDerivAt_id dLambdaTau).sub_const dLambdaSigma).add_const ((2 : ℝ) • vm))
  have h1 := ((trBilin.isBoundedBilinearMap.hasFDerivAt (f1 dLambdaTau, f2 dLambdaTau)).comp
    dLambdaTau (hf1.prodMk hf2)).const_mul (1 / 2 : ℝ)
  have htot := (h1.add_const (trBilin vp vm)).add_const (Efn (afsmNu trBilin vp vm))
  refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun τDot ↦ by
    dsimp only [Pi.add_apply, Function.comp_apply, f1, f2]
    rw [tdualAFSMLagrangian_def])).congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
  have hopP (v : gAlg) : opPlus Lambda (opPInv v) = v := DFunLike.congr_fun hp.unit.mul_inv v
  have hopM (v : gAlg) : opMinus Lambda (opMInv v) = v := DFunLike.congr_fun hm.unit.mul_inv v
  have hadj : trBilin (dLambdaTau + dLambdaSigma - (2 : ℝ) • vp) (opMInv δ) =
      trBilin (opPInv (dLambdaTau + dLambdaSigma - (2 : ℝ) • vp)) δ := by
    conv_lhs => rw [← hopP (dLambdaTau + dLambdaSigma - (2 : ℝ) • vp)]
    rw [trBilin_opPlus_left, hopM δ]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply,
    IsBoundedBilinearMap.deriv_apply, smul_eq_mul, f1, f2,
    tdualMomentum_def, tdualCurrentPlus_def, tdualCurrentMinus_def]
  rw [hadj, trBilin_symm (opPInv (dLambdaTau + dLambdaSigma - (2 : ℝ) • vp)) δ]
  simp only [map_sub, map_add, map_neg, map_smul, smul_eq_mul]; ring

/-- Legendre identity for the T-dual AFSM:
`tr(Π_Λ, ∂_τ Λ) - L̃ = H̃` for `H = G_L` (`X = Λ`). -/
theorem tdual_legendre_eq {trBilin : TrB} [IsInvariantTrace I G trBilin]
    (Efn : ℝ → ℝ) {Lambda : gAlg} (hp : IsUnit (opPlus Lambda)) (hm : IsUnit (opMinus Lambda))
    (dLambdaTau dLambdaSigma vp vm : gAlg) :
    let piLambda := tdualMomentum (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg)
      dLambdaTau dLambdaSigma vp vm
    trBilin piLambda dLambdaTau -
      tdualAFSMLagrangian trBilin Efn (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg)
        (dLambdaTau + dLambdaSigma) (dLambdaTau - dLambdaSigma) vp vm =
      tdualAFSMHamiltonian trBilin Efn Lambda piLambda dLambdaSigma vp vm := by
  let _ : LieGroup I (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  dsimp only
  let opPInv : gAlg →L[ℝ] gAlg := ↑hp.unit⁻¹; let opMInv : gAlg →L[ℝ] gAlg := ↑hm.unit⁻¹
  let piLambda := tdualMomentum opPInv opMInv dLambdaTau dLambdaSigma vp vm
  let jtildeTau := dLambdaSigma - ⁅Lambda, piLambda⁆ - (vp + vm)
  obtain ⟨hjp, hjm⟩ := tdualCurrent_eq_of_momentum (Lambda := Lambda) (dLambdaTau := dLambdaTau)
    (dLambdaSigma := dLambdaSigma) (vp := vp) (vm := vm) hp hm
  have h1 : opPlus Lambda (tdualCurrentPlus opPInv (dLambdaTau + dLambdaSigma) vp) =
      dLambdaTau + dLambdaSigma - (2 : ℝ) • vp := by
    rw [tdualCurrentPlus_def]; exact DFunLike.congr_fun hp.unit.mul_inv _
  rw [tdualAFSMLagrangian_eq_tdualCurrent trBilin Efn opPInv opMInv Lambda
    (dLambdaTau + dLambdaSigma) (dLambdaTau - dLambdaSigma) vp vm h1]
  change trBilin piLambda dLambdaTau -
      (-(1 / 2 : ℝ) *
        trBilin (opPlus Lambda (tdualCurrentPlus opPInv (dLambdaTau + dLambdaSigma) vp))
          (tdualCurrentMinus opMInv (dLambdaTau - dLambdaSigma) vm) +
      trBilin vp vm + Efn (afsmNu trBilin vp vm)) =
    tdualAFSMHamiltonian trBilin Efn Lambda piLambda dLambdaSigma vp vm
  have hjp' : tdualCurrentPlus opPInv (dLambdaTau + dLambdaSigma) vp = jtildeTau + piLambda := hjp
  have hjm' : tdualCurrentMinus opMInv (dLambdaTau - dLambdaSigma) vm = jtildeTau - piLambda := hjm
  rw [hjp', hjm', opPlus_apply, tdualAFSMHamiltonian_def]
  have hdt : dLambdaTau = piLambda + ⁅Lambda, jtildeTau⁆ + (vp - vm) := by
    have hop : opPlus Lambda (jtildeTau + piLambda) =
        dLambdaTau + dLambdaSigma - (2 : ℝ) • vp := by have h1' := h1; rwa [hjp'] at h1'
    rw [opPlus_apply] at hop
    have hsub : dLambdaTau =
        (jtildeTau + piLambda + ⁅Lambda, jtildeTau + piLambda⁆) - dLambdaSigma + (2 : ℝ) • vp := by
      calc dLambdaTau =
        (dLambdaTau + dLambdaSigma - (2 : ℝ) • vp) - dLambdaSigma + (2 : ℝ) • vp := by abel
        _ = (jtildeTau + piLambda + ⁅Lambda, jtildeTau + piLambda⁆) -
              dLambdaSigma + (2 : ℝ) • vp := by rw [← hop]
    have hrearr : (jtildeTau + piLambda + ⁅Lambda, jtildeTau + piLambda⁆) -
        dLambdaSigma + (2 : ℝ) • vp =
        piLambda + ⁅Lambda, jtildeTau⁆ + (vp - vm) := by
      rw [lie_add]; dsimp only [jtildeTau]; module
    exact hsub.trans hrearr
  have htr_self1 : trBilin ⁅Lambda, jtildeTau⁆ jtildeTau = 0 := by
    rw [trBilin_symm, trBilin_lie_self_right]
  have htr_self2 : trBilin ⁅Lambda, piLambda⁆ piLambda = 0 := by
    rw [trBilin_symm, trBilin_lie_self_right]
  have htr_skew : trBilin ⁅Lambda, piLambda⁆ jtildeTau = -trBilin ⁅Lambda, jtildeTau⁆ piLambda := by
    rw [trBilin_lie_assoc, ← lie_skew piLambda jtildeTau]
    have hneg : trBilin Lambda (-⁅jtildeTau, piLambda⁆) = -trBilin Lambda ⁅jtildeTau, piLambda⁆ :=
      map_neg _ _
    rw [hneg, ← trBilin_lie_assoc]
  have hA : trBilin piLambda dLambdaTau =
      trBilin piLambda piLambda - trBilin ⁅Lambda, piLambda⁆ jtildeTau +
        trBilin piLambda (vp - vm) := by
    have h0 : trBilin piLambda (piLambda + ⁅Lambda, jtildeTau⁆ + (vp - vm)) =
        trBilin piLambda piLambda + trBilin piLambda ⁅Lambda, jtildeTau⁆ +
          trBilin piLambda (vp - vm) := by
      simp only [map_add]
    rw [hdt, h0, trBilin_symm piLambda ⁅Lambda, jtildeTau⁆]
    linarith [htr_skew]
  have hB : trBilin (jtildeTau + piLambda + ⁅Lambda, jtildeTau + piLambda⁆) (jtildeTau - piLambda) =
      trBilin jtildeTau jtildeTau - trBilin piLambda piLambda +
        2 * trBilin ⁅Lambda, piLambda⁆ jtildeTau := by
    have h1' : trBilin (jtildeTau + piLambda + ⁅Lambda, jtildeTau + piLambda⁆)
        (jtildeTau - piLambda) =
        trBilin jtildeTau jtildeTau - trBilin jtildeTau piLambda +
        (trBilin piLambda jtildeTau - trBilin piLambda piLambda) +
        (trBilin ⁅Lambda, jtildeTau⁆ jtildeTau - trBilin ⁅Lambda, jtildeTau⁆ piLambda +
          (trBilin ⁅Lambda, piLambda⁆ jtildeTau - trBilin ⁅Lambda, piLambda⁆ piLambda)) := by
      rw [lie_add]
      simp only [map_add, map_sub, add_apply]
      ring
    rw [h1', trBilin_symm piLambda jtildeTau, htr_self1, htr_self2, htr_skew]
    ring
  change trBilin piLambda dLambdaTau -
      (-(1 / 2 : ℝ) *
        trBilin (jtildeTau + piLambda + ⁅Lambda, jtildeTau + piLambda⁆) (jtildeTau - piLambda) +
        trBilin vp vm + Efn (afsmNu trBilin vp vm)) =
    (1 / 2 : ℝ) * trBilin jtildeTau jtildeTau + (1 / 2 : ℝ) * trBilin piLambda piLambda -
      trBilin vp vm + trBilin piLambda (vp - vm) - Efn (afsmNu trBilin vp vm)
  rw [hA, hB]; ring

end Hamiltonians

/-! ### 2. Type-1 Generating Functional Eq. (31) and Exact Hamiltonian Equivalence -/

section GeneratingFunctionalAndEquivalence

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

local notation "gAlg" => GroupLieAlgebra I G
local notation "TrB" => GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ

omit [FiniteDimensional ℝ E] in
/-- Spatial Maurer--Cartan component $j_\sigma(\sigma) = (g^* \theta_G)(\sigma)(1)$ along a spatial
slice `g : ℝ → G`. -/
def spatialMaurerCartan (g : ℝ → G) (hg : ContMDiff 𝓘(ℝ, ℝ) I ∞ g) (σ : ℝ) : gAlg :=
  (GroupLieAlgebra.pullbackMaurerCartan g hg).1 σ ![1]
/-- Definitional formula for `spatialMaurerCartan`. -/
theorem spatialMaurerCartan_def (g : ℝ → G) (hg : ContMDiff 𝓘(ℝ, ℝ) I ∞ g) (σ : ℝ) :
    spatialMaurerCartan g hg σ = (GroupLieAlgebra.pullbackMaurerCartan g hg).1 σ ![1] := by
  rw [spatialMaurerCartan]
/-- Pointwise evaluation of `spatialMaurerCartan`. -/
@[simp, grind =] theorem spatialMaurerCartan_apply (g : ℝ → G) (hg : ContMDiff 𝓘(ℝ, ℝ) I ∞ g)
    (σ : ℝ) :
    spatialMaurerCartan g hg σ = mfderiv I I ((g σ)⁻¹ * ·) (g σ) (mfderiv 𝓘(ℝ, ℝ) I g σ 1) := by
  rw [spatialMaurerCartan_def, GroupLieAlgebra.pullbackMaurerCartan_apply]

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- Type-1 generating functional density $-\mathrm{tr}(\Lambda j_\sigma)$ (Eq. (31)). -/
def typeOneGeneratingDensity (trBilin : TrB) (Lambda jSigma : gAlg) : ℝ :=
  -trBilin Lambda jSigma
omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- Definitional formula for `typeOneGeneratingDensity`. -/
theorem typeOneGeneratingDensity_def (trBilin : TrB) (Lambda jSigma : gAlg) :
    typeOneGeneratingDensity trBilin Lambda jSigma = -trBilin Lambda jSigma := by
  rw [typeOneGeneratingDensity]
omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- Pointwise evaluation of `typeOneGeneratingDensity`. -/
@[simp, grind =] theorem typeOneGeneratingDensity_apply (trBilin : TrB) (Lambda jSigma : gAlg) :
    typeOneGeneratingDensity trBilin Lambda jSigma = -trBilin Lambda jSigma := by
  rw [typeOneGeneratingDensity_def]

omit [FiniteDimensional ℝ E] in
/-- Type-1 generating functional
$\mathcal{F}[\Lambda, g] = -\int_a^b \mathrm{tr}(\Lambda(\sigma) j_\sigma(\sigma))\,d\sigma$
(Eq. (31)). -/
def typeOneGeneratingFunctional (trBilin : TrB) (a b : ℝ) (Lambda : ℝ → gAlg)
    (g : ℝ → G) (hg : ContMDiff 𝓘(ℝ, ℝ) I ∞ g) : ℝ :=
  ∫ σ in a..b, typeOneGeneratingDensity trBilin (Lambda σ) (spatialMaurerCartan g hg σ)
/-- Definitional formula for `typeOneGeneratingFunctional`. -/
theorem typeOneGeneratingFunctional_def (trBilin : TrB) (a b : ℝ) (Lambda : ℝ → gAlg)
    (g : ℝ → G) (hg : ContMDiff 𝓘(ℝ, ℝ) I ∞ g) :
    typeOneGeneratingFunctional trBilin a b Lambda g hg =
      ∫ σ in a..b, typeOneGeneratingDensity trBilin (Lambda σ) (spatialMaurerCartan g hg σ) := by
  rw [typeOneGeneratingFunctional]
/-- Pointwise evaluation of `typeOneGeneratingFunctional`. -/
@[simp, grind =] theorem typeOneGeneratingFunctional_apply (trBilin : TrB) (a b : ℝ)
    (Lambda : ℝ → gAlg) (g : ℝ → G) (hg : ContMDiff 𝓘(ℝ, ℝ) I ∞ g) :
    typeOneGeneratingFunctional trBilin a b Lambda g hg =
      ∫ σ in a..b, typeOneGeneratingDensity trBilin (Lambda σ) (spatialMaurerCartan g hg σ) := by
  rw [typeOneGeneratingFunctional_def]

/-- Right-translated spatial group variation $g_t(\sigma) = g(\sigma) \exp(t \epsilon(\sigma))$. -/
def spatialVariedGroupMap (g : ℝ → G) (eps : ℝ → gAlg) (t σ : ℝ) : G :=
  let _ := FiniteDimensional.completeSpace ℝ E
  let _ : LieGroup I (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  let _ : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := minSmoothness ℝ 3) (by simp)
  let _ : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  g σ * mulInvariantExp (I := I) (G := G) (t • eps σ)

private lemma contMDiff_spatialVariedGroupMap_prod (g : ℝ → G) (hg : ContMDiff 𝓘(ℝ, ℝ) I ∞ g)
    (eps : ℝ → gAlg) (heps : ContDiff ℝ ∞ eps) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (fun p : ℝ × ℝ ↦ spatialVariedGroupMap g eps p.1 p.2) := by
  refine withLieInstsCT (I := I) (G := G) ?_; intro _ _ _ _
  exact (hg.comp (contDiff_snd : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ p.2)).contMDiff).mul
    ((contMDiff_mulInvariantExp (I := I) (G := G)).comp
      (contDiff_fst.smul (heps.comp contDiff_snd)).contMDiff)

theorem contMDiff_spatialVariedGroupMap_slice (g : ℝ → G) (hg : ContMDiff 𝓘(ℝ, ℝ) I ∞ g)
    (eps : ℝ → gAlg) (heps : ContDiff ℝ ∞ eps) (t : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ (spatialVariedGroupMap g eps t) := by
  refine withLieInstsCT (I := I) (G := G) ?_; intro _ _ _ _
  exact hg.mul ((contMDiff_mulInvariantExp (I := I) (G := G)).comp
    (contDiff_const.smul heps).contMDiff)

private lemma spatialMaurerCartan_varied_eq (g : ℝ → G) (hg : ContMDiff 𝓘(ℝ, ℝ) I ∞ g)
    (eps : ℝ → gAlg) (heps : ContDiff ℝ ∞ eps) (t σ : ℝ) :
    spatialMaurerCartan (spatialVariedGroupMap g eps t)
        (contMDiff_spatialVariedGroupMap_slice g hg eps heps t) σ =
      lcPlusComp (GroupLieAlgebra.pullbackMaurerCartan
        (fun p : ℝ × ℝ ↦ spatialVariedGroupMap g eps p.1 p.2)
        (contMDiff_spatialVariedGroupMap_prod g hg eps heps)) (t, σ) -
      (1 / 2 : ℝ) • ((lcPlusComp (GroupLieAlgebra.pullbackMaurerCartan
          (fun p : ℝ × ℝ ↦ spatialVariedGroupMap g eps p.1 p.2)
          (contMDiff_spatialVariedGroupMap_prod g hg eps heps)) (t, σ) +
        lcMinusComp (GroupLieAlgebra.pullbackMaurerCartan
          (fun p : ℝ × ℝ ↦ spatialVariedGroupMap g eps p.1 p.2)
          (contMDiff_spatialVariedGroupMap_prod g hg eps heps)) (t, σ))) := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let φ : ℝ × ℝ → G := fun p ↦ spatialVariedGroupMap g eps p.1 p.2
  have hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ φ := contMDiff_spatialVariedGroupMap_prod g hg eps heps
  let ι : ℝ → ℝ × ℝ := fun s ↦ (t, s)
  have hι : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ ι :=
    (contDiff_const.prodMk contDiff_id).contMDiff
  have hpt := congrArg (fun f : TauCeti.SmoothForm 𝓘(ℝ, ℝ) ℝ gAlg 1 ↦ f.1 σ ![1])
    (GroupLieAlgebra.mpullback_pullbackMaurerCartan ι hι φ hφ)
  rw [TauCeti.SmoothForm.mpullback_apply] at hpt
  have hmf : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ι σ (1 : ℝ) = ((0 : ℝ), (1 : ℝ)) := by
    have hd : HasDerivAt ι ((0 : ℝ), (1 : ℝ)) σ :=
      (hasDerivAt_const σ t).prodMk (hasDerivAt_id σ)
    rw [mfderiv_eq_fderiv]
    exact hd.deriv
  have hvec : (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ι σ (![1] i)) =
      ![((0 : ℝ), (1 : ℝ))] := by ext i; fin_cases i; exact hmf
  rw [hvec] at hpt
  have h01 : ((0 : ℝ), (1 : ℝ)) = lcPlusVec - (1 / 2 : ℝ) • (lcPlusVec + lcMinusVec) :=
    Prod.ext (by simp [lcPlusVec_def, lcMinusVec_def]; norm_num)
      (by simp [lcPlusVec_def, lcMinusVec_def])
  let halt : (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] gAlg :=
    (GroupLieAlgebra.pullbackMaurerCartan φ hφ).1 (t, σ)
  have hup (x : ℝ × ℝ) : Function.update ![x] 0 x = ![x] := funext fun i ↦ by fin_cases i; rfl
  have hlin : halt ![(0, 1)] =
      halt ![lcPlusVec] - (1 / 2 : ℝ) • (halt ![lcPlusVec] + halt ![lcMinusVec]) := by
    have hsub : halt ![lcPlusVec - (1 / 2 : ℝ) • (lcPlusVec + lcMinusVec)] =
        halt ![lcPlusVec] - halt ![(1 / 2 : ℝ) • (lcPlusVec + lcMinusVec)] := by
      have h1 : Function.update ![lcPlusVec] 0
          (lcPlusVec - (1 / 2 : ℝ) • (lcPlusVec + lcMinusVec)) =
          ![lcPlusVec - (1 / 2 : ℝ) • (lcPlusVec + lcMinusVec)] :=
        funext fun i ↦ by fin_cases i; rfl
      have h2 : Function.update ![lcPlusVec] 0 ((1 / 2 : ℝ) • (lcPlusVec + lcMinusVec)) =
          ![(1 / 2 : ℝ) • (lcPlusVec + lcMinusVec)] := funext fun i ↦ by fin_cases i; rfl
      rw [← h1, halt.map_update_sub, hup lcPlusVec, h2]
    have hsm : halt ![(1 / 2 : ℝ) • (lcPlusVec + lcMinusVec)] =
        (1 / 2 : ℝ) • halt ![lcPlusVec + lcMinusVec] := by
      have h1 : Function.update ![lcPlusVec + lcMinusVec] 0
          ((1 / 2 : ℝ) • (lcPlusVec + lcMinusVec)) =
          ![(1 / 2 : ℝ) • (lcPlusVec + lcMinusVec)] := funext fun i ↦ by fin_cases i; rfl
      rw [← h1, halt.map_update_smul, hup (lcPlusVec + lcMinusVec)]
    have hadd : halt ![lcPlusVec + lcMinusVec] = halt ![lcPlusVec] + halt ![lcMinusVec] := by
      have h1 : Function.update ![lcPlusVec] 0 (lcPlusVec + lcMinusVec) =
          ![lcPlusVec + lcMinusVec] := funext fun i ↦ by fin_cases i; rfl
      have h2 : Function.update ![lcPlusVec] 0 lcMinusVec =
          ![lcMinusVec] := funext fun i ↦ by fin_cases i; rfl
      rw [← h1, halt.map_update_add, hup lcPlusVec, h2]
    rw [h01, hsub, hsm, hadd]
  change halt ![(0, 1)] = _ at hpt; rw [hlin] at hpt
  rw [spatialMaurerCartan_def, lcPlusComp_def, lcMinusComp_def]
  exact hpt.symm

private lemma contDiff_spatialMaurerCartan_varied (g : ℝ → G) (hg : ContMDiff 𝓘(ℝ, ℝ) I ∞ g)
    (eps : ℝ → gAlg) (heps : ContDiff ℝ ∞ eps) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
      spatialMaurerCartan (spatialVariedGroupMap g eps p.1)
        (contMDiff_spatialVariedGroupMap_slice g hg eps heps p.1) p.2) := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let φ : ℝ × ℝ → G := fun p ↦ spatialVariedGroupMap g eps p.1 p.2
  have hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ φ := contMDiff_spatialVariedGroupMap_prod g hg eps heps
  let jp := lcPlusComp (GroupLieAlgebra.pullbackMaurerCartan φ hφ)
  let jm := lcMinusComp (GroupLieAlgebra.pullbackMaurerCartan φ hφ)
  have hcd : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ jp p - (1 / 2 : ℝ) • (jp p + jm p)) :=
    (contDiff_lcPlusComp _).sub
      (((contDiff_lcPlusComp _).add (contDiff_lcMinusComp _)).const_smul (1 / 2 : ℝ))
  have heq : (fun p : ℝ × ℝ ↦
      spatialMaurerCartan (spatialVariedGroupMap g eps p.1)
        (contMDiff_spatialVariedGroupMap_slice g hg eps heps p.1) p.2) =
      fun p : ℝ × ℝ ↦ jp p - (1 / 2 : ℝ) • (jp p + jm p) :=
    funext fun p ↦ spatialMaurerCartan_varied_eq g hg eps heps p.1 p.2
  rw [heq]
  exact hcd

private lemma hasDerivAt_spatialMaurerCartan_varied (g : ℝ → G) (hg : ContMDiff 𝓘(ℝ, ℝ) I ∞ g)
    (eps : ℝ → gAlg) (heps : ContDiff ℝ ∞ eps) (σ : ℝ) :
    HasDerivAt (fun t : ℝ ↦
      spatialMaurerCartan (spatialVariedGroupMap g eps t)
        (contMDiff_spatialVariedGroupMap_slice g hg eps heps t) σ)
      (deriv eps σ + ⁅spatialMaurerCartan g hg σ, eps σ⁆) 0 := by
  refine withLieInstsCT (I := I) (G := G) ?_; intro _ _ _ _
  let toE := lieToModelCT I G
  let h_map : ℝ → ℝ → G := fun t s ↦ mulInvariantExp (I := I) (G := G) (t • eps s)
  have hh : ∀ t, ContMDiff 𝓘(ℝ, ℝ) I ∞ (h_map t) := fun t ↦
    (contMDiff_mulInvariantExp (I := I) (G := G)).comp (contDiff_const.smul heps).contMDiff
  have hmul : (fun t : ℝ ↦
      spatialMaurerCartan (spatialVariedGroupMap g eps t)
        (contMDiff_spatialVariedGroupMap_slice g hg eps heps t) σ) =
      fun t : ℝ ↦ TauCeti.Lie.adjointContinuousLinearMap (I := I) (h_map t σ)⁻¹
        (spatialMaurerCartan g hg σ) + spatialMaurerCartan (h_map t) (hh t) σ := funext fun t ↦ by
    rw [spatialMaurerCartan_def, spatialMaurerCartan_def, spatialMaurerCartan_def]
    have hcongr : GroupLieAlgebra.pullbackMaurerCartan (spatialVariedGroupMap g eps t)
        (contMDiff_spatialVariedGroupMap_slice g hg eps heps t) =
        GroupLieAlgebra.pullbackMaurerCartan (fun s ↦ g s * h_map t s) (hg.mul (hh t)) := by congr 1
    rw [hcongr, GroupLieAlgebra.pullbackMaurerCartan_mul g (h_map t) hg (hh t)]
    simp [GroupLieAlgebra.adjointMapForm_apply]
  rw [hmul]
  let j_s := spatialMaurerCartan g hg σ; let br := ⁅j_s, eps σ⁆
  have hterm1_E : HasDerivAt
      (fun t : ℝ ↦ toE (TauCeti.Lie.adjointContinuousLinearMap (I := I) (h_map t σ)⁻¹ j_s))
      (toE br) 0 := by
    refine ((TauCeti.Lie.hasDerivAt_tangentAd_mulInvariantExp_smul_apply_zero (I := I) (G := G)
      (-eps σ) j_s).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv
      (congrArg toE (by rw [neg_lie, ← lie_skew, neg_neg]))
    change toE (TauCeti.Lie.adjointContinuousLinearMap (I := I) (h_map t σ)⁻¹ j_s) =
      toE (TauCeti.Lie.tangentAd (I := I) (mulInvariantExp (I := I) (G := G) (t • (-eps σ))) j_s)
    congr 1; rw [show (h_map t σ)⁻¹ = mulInvariantExp (I := I) (G := G) (t • (-eps σ)) by
      simp [h_map, smul_neg, mulInvariantExp_neg], ← TauCeti.Lie.tangentAd_apply]
  let F : ℝ × ℝ → G := fun p ↦ (h_map p.1 σ)⁻¹ * h_map p.1 p.2
  have hF_coord (t : ℝ) : toE (spatialMaurerCartan (h_map t) (hh t) σ) =
      fderiv ℝ (fun s ↦ extChartAt I (1 : G) (F (t, s))) σ (1 : ℝ) := by
    have hm1 : MDifferentiableAt I I (fun x ↦ (h_map t σ)⁻¹ * x) (h_map t σ) :=
      mdifferentiableAt_mul_left
    have hm2 : MDifferentiableAt 𝓘(ℝ, ℝ) I (h_map t) σ :=
      (hh t).mdifferentiable (by simp) σ
    have hcomp := mfderiv_comp_apply_of_eq σ
      (mdifferentiableAt_extChartAt (mem_chart_source H (1 : G)))
      (hm1.comp σ hm2) (inv_mul_cancel (h_map t σ)) (1 : ℝ)
    have hid : mfderiv I 𝓘(ℝ, E) (extChartAt I (1 : G)) 1 = ContinuousLinearMap.id ℝ E :=
      mfderiv_extChartAt_self
    have hL : toE (spatialMaurerCartan (h_map t) (hh t) σ) =
        toE ((mfderiv 𝓘(ℝ, ℝ) I ((fun x ↦ (h_map t σ)⁻¹ * x) ∘ h_map t) σ) 1) := by
      rw [spatialMaurerCartan_apply, ← mfderiv_comp_apply σ hm1 hm2 1]
    have hR : fderiv ℝ (fun s ↦ extChartAt I (1 : G) (F (t, s))) σ (1 : ℝ) =
        toE ((mfderiv 𝓘(ℝ, ℝ) I ((fun x ↦ (h_map t σ)⁻¹ * x) ∘ h_map t) σ) 1) := by
      have h0 : fderiv ℝ (fun s ↦ extChartAt I (1 : G) (F (t, s))) σ (1 : ℝ) =
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
            (↑(extChartAt I (1 : G)) ∘ (fun x ↦ (h_map t σ)⁻¹ * x) ∘ h_map t) σ) 1 := by
        rw [mfderiv_eq_fderiv]; rfl
      exact h0.trans (hcomp.trans (by rw [hid]; rfl))
    exact hL.trans hR.symm
  let G_map : ℝ × ℝ → E := fun p ↦ extChartAt I (1 : G) (F p)
  have hF_mdiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ F :=
    ((contMDiff_inv I ∞).comp ((contMDiff_mulInvariantExp (I := I) (G := G)).comp
      ((contDiff_fst.smul (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ × ℝ ↦
        toE (eps σ))).contMDiff))).mul ((contMDiff_mulInvariantExp (I := I) (G := G)).comp
      ((contDiff_fst.smul ((toE.contDiff.comp heps).comp contDiff_snd)).contMDiff))
  have hG_cd : ContDiffAt ℝ (minSmoothness ℝ 2) G_map (0, σ) :=
    ((show ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I (1 : G)) (F (0, σ)) by
      rw [show F (0, σ) = 1 from inv_mul_cancel (h_map 0 σ)]; exact contMDiffAt_extChartAt).comp
      (0, σ) hF_mdiff.contMDiffAt).contDiffAt.of_le (by simp)
  have hvel : ∀ᶠ z in 𝓝 σ, HasDerivAt (fun t ↦ G_map (t, z)) (toE (-eps σ) + toE (eps z)) 0 :=
    Eventually.of_forall fun z ↦ by
      have hraw := (hasFDerivAt_extChartAt_mulInvariantExp_smul_mul_mulInvariantExp_smul_zero
        (I := I) (G := G) (-eps σ) (eps z)).hasDerivAt
      rw [show (fun t : ℝ ↦ extChartAt I (1 : G) (mulInvariantExp (I := I) (G := G) (t • (-eps σ)) *
          mulInvariantExp (I := I) (G := G) (t • eps z))) = fun t ↦ G_map (t, z) from
        funext fun t ↦ by simp only [G_map, F, h_map, smul_neg, mulInvariantExp_neg]] at hraw
      exact hraw.congr_deriv
        (by simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]; rfl)
  have hterm2_E : HasDerivAt (fun t : ℝ ↦ toE (spatialMaurerCartan (h_map t) (hh t) σ))
      (toE (deriv eps σ)) 0 := by
    have hadd : fderiv ℝ (fun z ↦ toE (-eps σ) + toE (eps z)) σ (1 : ℝ) = toE (deriv eps σ) := by
      rw [fderiv_const_add, fderiv_apply_one_eq_deriv]
      exact ((toE.hasFDerivAt.comp_hasDerivAt σ
        (heps.differentiable (by simp) σ).hasDerivAt).deriv)
    simpa only [map_zero, add_zero, show (fun t : ℝ ↦ fderiv ℝ (fun z ↦ G_map (t, z)) σ (1 : ℝ)) =
      fun t ↦ toE (spatialMaurerCartan (h_map t) (hh t) σ) from
      funext fun t ↦ (hF_coord t).symm, hadd] using
      (ContDiffAt.hasDerivAt_fderiv_slice_of_eventually_hasDerivAt hG_cd hvel).clm_apply
        (hasDerivAt_const 0 (1 : ℝ))
  have hsum_E := (hterm1_E.add hterm2_E).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (map_add toE _ _).symm) |>.congr_deriv
    (by rw [← map_add, add_comm] : toE br + toE (deriv eps σ) = toE (deriv eps σ + br))
  exact (toE.symm.hasFDerivAt.comp_hasDerivAt 0 hsum_E).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ toE.symm_apply_apply _) |>.congr_deriv (toE.symm_apply_apply _)

private lemma spatialMaurerCartan_congr {g₁ g₂ : ℝ → G} (hg₁ : ContMDiff 𝓘(ℝ, ℝ) I ∞ g₁)
    (hg₂ : ContMDiff 𝓘(ℝ, ℝ) I ∞ g₂) (h : g₁ = g₂) (σ : ℝ) :
    spatialMaurerCartan g₁ hg₁ σ = spatialMaurerCartan g₂ hg₂ σ := by
  subst h; rfl

/-- First-variation identity for the Type-1 generating functional Eq. (31) on `[a, b]` under
right group variation $g_t(\sigma) = g(\sigma) \exp(t \epsilon(\sigma))$ with
$\epsilon(a) = \epsilon(b) = 0$ and
$\Lambda_t(\sigma) = \Lambda(\sigma) + t\,\delta\Lambda(\sigma)$. -/
theorem hasDerivAt_typeOneGeneratingFunctional {trBilin : TrB} [IsInvariantTrace I G trBilin]
    (a b : ℝ) (Lambda deltaLambda : ℝ → gAlg) (hLambda : ContDiff ℝ ∞ Lambda)
    (hdeltaLambda : ContDiff ℝ ∞ deltaLambda) (g : ℝ → G) (hg : ContMDiff 𝓘(ℝ, ℝ) I ∞ g)
    (eps : ℝ → gAlg) (heps : ContDiff ℝ ∞ eps) (hepsa : eps a = 0) (hepsb : eps b = 0) :
    let gt := fun t ↦ spatialVariedGroupMap g eps t
    let hgt := fun t ↦ contMDiff_spatialVariedGroupMap_slice g hg eps heps t
    let jSigma := spatialMaurerCartan g hg
    HasDerivAt (fun t : ℝ ↦ typeOneGeneratingFunctional trBilin a b
        (fun σ ↦ Lambda σ + t • deltaLambda σ) (gt t) (hgt t))
      (∫ σ in a..b, trBilin (deriv Lambda σ - ⁅Lambda σ, jSigma σ⁆) (eps σ) -
        trBilin (jSigma σ) (deltaLambda σ)) 0 := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let _ : LieGroup I (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  dsimp only
  let gt := fun t ↦ spatialVariedGroupMap g eps t
  let hgt := fun t ↦ contMDiff_spatialVariedGroupMap_slice g hg eps heps t
  let jSigma := spatialMaurerCartan g hg
  let K : ℝ → ℝ → ℝ := fun t σ ↦
    typeOneGeneratingDensity trBilin (Lambda σ + t • deltaLambda σ)
      (spatialMaurerCartan (gt t) (hgt t) σ)
  have hK_cd : ContDiff ℝ 1 (Function.uncurry K) := by
    have hj_cd := contDiff_spatialMaurerCartan_varied g hg eps heps
    have hL_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Lambda p.2 + p.1 • deltaLambda p.2) :=
      (hLambda.comp contDiff_snd).add (contDiff_fst.smul (hdeltaLambda.comp contDiff_snd))
    exact (((trBilin.contDiff.comp hL_cd).clm_apply hj_cd).neg).of_le (by simp)
  have hparam := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (x₀ := (0 : ℝ)) (u := Set.univ) Filter.univ_mem (a := a) (b := b) hK_cd.contDiffOn).hasDerivAt
  have hpt (σ : ℝ) :
      HasDerivAt (fun t : ℝ ↦ K t σ)
        (-trBilin (deltaLambda σ) (jSigma σ) -
          trBilin (Lambda σ) (deriv eps σ + ⁅jSigma σ, eps σ⁆)) 0 := by
    have hL : HasDerivAt (fun t : ℝ ↦ Lambda σ + t • deltaLambda σ) (deltaLambda σ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (deltaLambda σ)).const_add (Lambda σ)
    have hgt0 : gt 0 = g := withLieInstsCT (I := I) (G := G) (by
      intro _ _ _ _; funext s; simp [gt, spatialVariedGroupMap])
    have hj0 : spatialMaurerCartan (gt 0) (hgt 0) σ = jSigma σ :=
      spatialMaurerCartan_congr (hgt 0) hg hgt0 σ
    have hpair : HasDerivAt
        (fun t : ℝ ↦ (Lambda σ + t • deltaLambda σ, spatialMaurerCartan (gt t) (hgt t) σ))
        (deltaLambda σ, deriv eps σ + ⁅jSigma σ, eps σ⁆) 0 :=
      HasDerivAt.prodMk hL (hasDerivAt_spatialMaurerCartan_varied g hg eps heps σ)
    have htr := (trBilin.isBoundedBilinearMap.hasFDerivAt (Lambda σ,
      jSigma σ)).comp_hasDerivAt_of_eq
      0 hpair (Prod.ext (by simp) hj0.symm)
    refine htr.neg.congr_deriv ?_; simp only [IsBoundedBilinearMap.deriv_apply]; ring
  have hderiv_eq : (∫ σ in a..b, fderiv ℝ (fun t ↦ K t σ) 0 1) =
      ∫ σ in a..b, -trBilin (deltaLambda σ) (jSigma σ) -
        trBilin (Lambda σ) (deriv eps σ + ⁅jSigma σ, eps σ⁆) :=
    intervalIntegral.integral_congr fun σ _ ↦ by rw [fderiv_apply_one_eq_deriv, (hpt σ).deriv]
  have hintK : IntervalIntegrable (fun σ ↦ fderiv ℝ (fun t ↦ K t σ) 0) volume a b := by
    have hcontK : Continuous (fun σ ↦ fderiv ℝ (fun t ↦ K t σ) 0) := by
      have h1 : (fun σ ↦ fderiv ℝ (fun t ↦ K t σ) 0) = fun σ ↦
          (fderiv ℝ (Function.uncurry K) (0, σ)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) := by
        ext σ; rw [fderiv_apply_one_eq_deriv]
        have hcomp : HasDerivAt (fun t ↦ Function.uncurry K (t, σ))
            ((fderiv ℝ (Function.uncurry K) (0, σ)) (1, 0)) 0 := by
          have h1' := (hK_cd.differentiable one_ne_zero (0, σ)).hasFDerivAt.comp 0
            ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) σ)).hasFDerivAt
          exact h1'.hasDerivAt.congr_deriv (by simp)
        exact hcomp.deriv
      rw [h1]
      exact ((hK_cd.continuous_fderiv one_ne_zero).comp
        (continuous_const.prodMk continuous_id)).clm_comp continuous_const
    exact hcontK.continuousOn.intervalIntegrable
  have hparam' : HasDerivAt (fun t ↦ typeOneGeneratingFunctional trBilin a b
      (fun σ ↦ Lambda σ + t • deltaLambda σ) (gt t) (hgt t))
      (∫ σ in a..b, -trBilin (deltaLambda σ) (jSigma σ) -
        trBilin (Lambda σ) (deriv eps σ + ⁅jSigma σ, eps σ⁆)) 0 := by
    have hfn : (fun x ↦ ∫ t in a..b, K x t) =
        fun t ↦ typeOneGeneratingFunctional trBilin a b
          (fun σ ↦ Lambda σ + t • deltaLambda σ) (gt t) (hgt t) :=
      funext fun t ↦ (typeOneGeneratingFunctional_def trBilin a b _ (gt t) (hgt t)).symm
    have hval : (∫ t in a..b, fderiv ℝ (fun x ↦ K x t) 0) 1 =
        ∫ σ in a..b, -trBilin (deltaLambda σ) (jSigma σ) -
          trBilin (Lambda σ) (deriv eps σ + ⁅jSigma σ, eps σ⁆) := by
      rw [ContinuousLinearMap.intervalIntegral_apply hintK 1]; exact hderiv_eq
    exact (hfn ▸ hparam).congr_deriv hval
  refine hparam'.congr_deriv ?_
  let f : ℝ → ℝ := fun σ ↦ trBilin (Lambda σ) (eps σ)
  have hf_deriv : ∀ σ ∈ Set.uIcc a b,
      HasDerivAt f (trBilin (deriv Lambda σ) (eps σ) + trBilin (Lambda σ) (deriv eps σ)) σ :=
    fun σ _ ↦ by
      have hpair : HasDerivAt (fun x : ℝ ↦ (Lambda x, eps x)) (deriv Lambda σ, deriv eps σ) σ :=
        HasDerivAt.prodMk (hLambda.differentiable (by simp) σ).hasDerivAt
          (heps.differentiable (by simp) σ).hasDerivAt
      have h := (trBilin.isBoundedBilinearMap.hasFDerivAt (Lambda σ, eps σ)).comp_hasDerivAt σ
        hpair
      refine h.congr_deriv ?_; simp only [IsBoundedBilinearMap.deriv_apply]; ring
  have hdL : Continuous (deriv Lambda) := by
    rw [show deriv Lambda = fun σ ↦ fderiv ℝ Lambda σ 1 from funext fun σ ↦
      (fderiv_apply_one_eq_deriv (f := Lambda) (x := σ)).symm]
    exact (hLambda.continuous_fderiv (by simp)).clm_apply continuous_const
  have hde : Continuous (deriv eps) := by
    rw [show deriv eps = fun σ ↦ fderiv ℝ eps σ 1 from funext fun σ ↦
      (fderiv_apply_one_eq_deriv (f := eps) (x := σ)).symm]
    exact (heps.continuous_fderiv (by simp)).clm_apply continuous_const
  have hint1 : IntervalIntegrable (fun σ ↦ trBilin (deriv Lambda σ) (eps σ) +
      trBilin (Lambda σ) (deriv eps σ)) volume a b :=
    (((trBilin.continuous.comp hdL).clm_apply heps.continuous).add
      ((trBilin.continuous.comp hLambda.continuous).clm_apply hde)).continuousOn.intervalIntegrable
  have hibp : (∫ σ in a..b, trBilin (deriv Lambda σ) (eps σ) + trBilin (Lambda σ) (deriv eps σ)) =
      0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hf_deriv hint1]; simp [f, hepsa, hepsb]
  have hint2 : IntervalIntegrable (fun σ ↦
      trBilin (deriv Lambda σ - ⁅Lambda σ, jSigma σ⁆) (eps σ) -
        trBilin (jSigma σ) (deltaLambda σ)) volume a b := by
    have hjc : Continuous jSigma := by
      let toE := lieToModelCT I G
      have hcd1 : ContDiff ℝ ∞ (fun σ : ℝ ↦
          toE ((GroupLieAlgebra.pullbackMaurerCartan g hg).1 σ ![1])) := by
        rw [contDiff_iff_contDiffAt]; intro σ₀
        let A := GroupLieAlgebra.pullbackMaurerCartan g hg
        have hc := A.isSmoothForm.contDiffWithinAt_inChartAt_self σ₀
        rw [show range (𝓘(ℝ, ℝ) : ℝ → ℝ) = univ by simp, contDiffWithinAt_univ] at hc
        have heq : TauCeti.RoughForm.inChartAt (I := 𝓘(ℝ, ℝ)) A.1 σ₀ = A.1 := by
          ext y
          rw [TauCeti.RoughForm.inChartAt_apply, extChartAt_model_space_eq_id,
            PartialEquiv.refl_symm, PartialEquiv.refl_coe, modelWithCornersSelf_coe, range_id,
            mfderivWithin_univ, mfderiv_id]; rfl
        rw [heq, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq] at hc
        exact (ContinuousAlternatingMap.apply ℝ ℝ E ![1]).contDiff.contDiffAt.comp σ₀ hc
      have hj_eq : jSigma = fun σ ↦
          toE.symm (toE ((GroupLieAlgebra.pullbackMaurerCartan g hg).1 σ ![1])) :=
        funext fun σ ↦ by dsimp only [jSigma]; rw [spatialMaurerCartan_def, toE.symm_apply_apply]
      rw [hj_eq]
      exact toE.symm.continuous.comp hcd1.continuous
    let B := GroupLieAlgebra.lieContinuousBilin I G
    have hbr : Continuous (fun σ ↦ ⁅Lambda σ, jSigma σ⁆) := by
      rw [show (fun σ ↦ ⁅Lambda σ, jSigma σ⁆) = fun σ ↦ B (Lambda σ) (jSigma σ) from
        funext fun σ ↦ (GroupLieAlgebra.lieContinuousBilin_apply _ _).symm]
      exact (B.continuous.comp hLambda.continuous).clm_apply hjc
    exact ((trBilin.continuous.comp (hdL.sub hbr)).clm_apply heps.continuous).sub
      ((trBilin.continuous.comp hjc).clm_apply hdeltaLambda.continuous)
      |>.continuousOn.intervalIntegrable
  have hpt_eq (σ : ℝ) : -trBilin (deltaLambda σ) (jSigma σ) -
      trBilin (Lambda σ) (deriv eps σ + ⁅jSigma σ, eps σ⁆) =
      (trBilin (deriv Lambda σ - ⁅Lambda σ, jSigma σ⁆) (eps σ) -
        trBilin (jSigma σ) (deltaLambda σ)) -
      (trBilin (deriv Lambda σ) (eps σ) + trBilin (Lambda σ) (deriv eps σ)) := by
    have hjac : trBilin (Lambda σ) ⁅jSigma σ, eps σ⁆ = trBilin ⁅Lambda σ, jSigma σ⁆ (eps σ) := by
      rw [← trBilin_lie_assoc]
    simp only [map_add, map_sub, sub_apply]
    rw [hjac, trBilin_symm (deltaLambda σ) (jSigma σ)]; ring
  rw [intervalIntegral.integral_congr fun σ _ ↦ hpt_eq σ, intervalIntegral.integral_sub hint2 hint1,
    hibp, sub_zero]

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- **Exact Hamiltonian Equivalence for all `E`**:
when $\Pi_\Lambda = j_\sigma$ and $\Pi_\phi = \partial_\sigma \Lambda - [\Lambda, j_\sigma]$,
we have $\tilde{j}_\sigma = j_\sigma$, $\tilde{j}_\tau = j_\tau$, and
$\tilde{\mathcal{H}}(\Lambda, \Pi_\Lambda, \partial_\sigma \Lambda, v_+, v_-) =
\mathcal{H}_{\mathrm{PCM}}^E(\Pi_\phi, j_\sigma, v_+, v_-)$. -/
theorem tdualAFSMHamiltonian_eq_afsmHamiltonian (trBilin : TrB) (Efn : ℝ → ℝ)
    (Lambda dLambdaSigma jSigma vp vm : gAlg) :
    let piLambda := jSigma
    let piPhi := dLambdaSigma - ⁅Lambda, jSigma⁆
    (dLambdaSigma - ⁅Lambda, piLambda⁆ - (vp + vm) = piPhi - vp - vm) ∧
    tdualAFSMHamiltonian trBilin Efn Lambda piLambda dLambdaSigma vp vm =
      afsmHamiltonian trBilin Efn piPhi jSigma vp vm := by
  dsimp only; refine ⟨by abel, ?_⟩
  rw [tdualAFSMHamiltonian_def, afsmHamiltonian_def]
  have h : dLambdaSigma - ⁅Lambda, jSigma⁆ - (vp + vm) =
      dLambdaSigma - ⁅Lambda, jSigma⁆ - vp - vm := by abel
  rw [h]

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- Spatial component `𝔏_σ(z) = (1 / 2) • (𝔏_+(z) - 𝔏_-(z))` of the AFSM / T-dual Lax
connection in worldsheet lightcone coordinates `∂_± = ∂_τ ± ∂_σ`. -/
def afsmSpatialLax (z : ℝ) (jp jm vp vm : gAlg) : gAlg :=
  (1 / 2 : ℝ) • (afsmLaxPlus z jp vp - afsmLaxMinus z jm vm)
omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- Definitional formula for `afsmSpatialLax`. -/
theorem afsmSpatialLax_def (z : ℝ) (jp jm vp vm : gAlg) :
    afsmSpatialLax z jp jm vp vm =
      (1 / 2 : ℝ) • (afsmLaxPlus z jp vp - afsmLaxMinus z jm vm) := by
  rw [afsmSpatialLax]
omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- Pointwise evaluation of `afsmSpatialLax`. -/
@[simp, grind =] theorem afsmSpatialLax_apply (z : ℝ) (jp jm vp vm : gAlg) :
    afsmSpatialLax z jp jm vp vm =
      (1 / 2 : ℝ) • (afsmLaxPlus z jp vp - afsmLaxMinus z jm vm) := by
  rw [afsmSpatialLax_def]

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- In worldsheet components `j_± = j_τ ± j_σ`, the spatial Lax component equals
`(1 - z^2)⁻¹ • (j_σ - z • Π_φ)` where `Π_φ = afsmMomentum j_τ v_+ v_- = j_τ + v_+ + v_-`. -/
theorem afsmSpatialLax_eq (z : ℝ) (jTau jSigma vp vm : gAlg) :
    afsmSpatialLax z (jTau + jSigma) (jTau - jSigma) vp vm =
      (1 - z ^ 2)⁻¹ • (jSigma - z • afsmMomentum jTau vp vm) := by
  rw [afsmSpatialLax_def, afsmLaxPlus_def, afsmLaxMinus_def,
    afsmCurrentPlus_def, afsmCurrentMinus_def, afsmMomentum_def]
  module

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- **Exact Spatial Lax Invariance for all `E`**:
under $\Pi_\Lambda = j_\sigma$ and $\Pi_\phi = \partial_\sigma \Lambda - [\Lambda, j_\sigma]$,
the T-dual spatial Lax component $\tilde{\mathfrak{L}}_\sigma(z)$ built from
`afsmLaxPlus`/`afsmLaxMinus` equals the initial AFSM spatial Lax component
$\mathfrak{L}_\sigma(z)$ for all `z, E` and equals `(1 - z^2)⁻¹ • (j_σ - z • Π_φ)`. -/
theorem tdualSpatialLax_eq_afsmSpatialLax (Lambda dLambdaSigma jSigma vp vm : gAlg) (z : ℝ) :
    let piLambda := jSigma
    let piPhi := dLambdaSigma - ⁅Lambda, jSigma⁆
    let jtildeTau := dLambdaSigma - ⁅Lambda, piLambda⁆ - (vp + vm)
    let jTau := piPhi - vp - vm
    afsmSpatialLax z (jtildeTau + piLambda) (jtildeTau - piLambda) vp vm =
      afsmSpatialLax z (jTau + jSigma) (jTau - jSigma) vp vm ∧
    afsmSpatialLax z (jtildeTau + piLambda) (jtildeTau - piLambda) vp vm =
      (1 - z ^ 2)⁻¹ • (jSigma - z • piPhi) := by
  dsimp only
  rw [afsmSpatialLax_eq, afsmSpatialLax_eq, afsmMomentum_def, afsmMomentum_def]
  have h1 : dLambdaSigma - ⁅Lambda, jSigma⁆ - (vp + vm) + vp + vm =
      dLambdaSigma - ⁅Lambda, jSigma⁆ := by abel
  have h2 : dLambdaSigma - ⁅Lambda, jSigma⁆ - vp - vm + vp + vm =
      dLambdaSigma - ⁅Lambda, jSigma⁆ := by abel
  rw [h1, h2]
  exact ⟨rfl, rfl⟩

end GeneratingFunctionalAndEquivalence

end Papers.arxiv_2407_11636
