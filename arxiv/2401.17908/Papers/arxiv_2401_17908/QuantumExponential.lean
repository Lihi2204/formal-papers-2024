module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Naudts, "Duality of quantum
   geometries", arXiv:2401.17908 (v1), https://arxiv.org/abs/2401.17908. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic
public import PaperLib.Analysis.VonNeumannAlgebra.CyclicSeparating
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Quantum Exponential Family, Kubo Transform, and Explicit GNS Transport

Formalization of the quantum exponential family, Kubo transform, explicit GNS representation on
`ℂ^N ⊗ ℂ^N`, density-matrix parallel transport, and commutative flat m-connection from Jan Naudts,
*Duality of quantum geometries* (`arXiv:2401.17908v1`), under standard Lean axioms. Mathlib's
inner product `⟪u, v⟫_ℂ` is conjugate-linear in the first slot and linear in the second, so
`Tr(ρ B) = ⟪Ω, (B ⊗ I) Ω⟫_ℂ` matches physics `(B ⊗ I Ω, Ω)`.

## Main declarations

- Exponential family and Kubo transform: `hasDerivAt_exp_comp`, `hasDerivAt_exp_add_smul`,
  `expGenerator`, `isHermitian_expGenerator`, `logPartition`, `expDensity`,
  `expDensity_eq_inv_trace_smul`, `isHermitian_expDensity`, `posDef_expDensity`,
  `isDensityMatrix_expDensity`, `matRpow`, `kuboTransform`, `kuboTransform_one`,
  `kuboTransform_conjTranspose`, `trace_kuboTransform_mul`, `trace_kuboTransform`,
  `perturbedZeta`, `perturbedDensity`, `hasDerivAt_perturbedZeta`, `hasDerivAt_perturbedDensity`.
- Explicit GNS representation and density-matrix transport: `GnsHilbert`, `leftRepStarAlgHom`,
  `leftRep`, `rightRepStarAlgHom`, `rightRep`, `leftMatrixVonNeumann`, `spectralCLM`,
  `spectralDensity`, `gnsWaveVec`, `norm_gnsWaveVec`, `gns_expectation_eq_trace`,
  `isCyclic_gnsWaveVec`, `isSeparating_gnsWaveVec`, `basisChangeCLM`, `densMatTransport`,
  `densMatMetricOp`, `dualDensMatTransport`, `dualDensMatTransport_eq_one_of_commuting`,
  `selfDualDensMatTransport`, `selfDualDensMatTransport_tmul`, `selfDualDensMatTransport_selfDual`.

## Source correspondence

Corresponds to `alpha_arxiv_v3.tex` (`arXiv:2401.17908v1`):
- Quantum exponential family and Kubo transform: `sect:exam`.
- Explicit GNS representation and density-matrix transport: `sect:densmat` and `sect:discus`
  (commutative case).

## Formalization Notes

In `sect:densmat`, the choice `T_θ = ρ_θ^(-1/4) ⊗ I` does not fix `Ω_θ`, `densMatTransport` does
not satisfy the adjoint half of (A4), `dualDensMatTransport` does not transport `Ω_s` to `Ω_t`,
and the three stated expressions for `Π_0` are pairwise distinct (`selfDualDensMatTransport` here
formalizes the genuinely self-dual `α = 0` operator `T_t⁻¹ Π★ T_s = T_t Π T_s⁻¹` for
`T_θ = ρ_θ^(-1/4) ⊗ I`). Compiling counterexamples are proved in `Counterexamples.lean` and
documented in `README.md#formalization-notes`.
-/

@[expose] public section
noncomputable section
open scoped ComplexOrder InnerProductSpace Matrix
namespace Papers.arxiv_2401_17908

section Duhamel
/-- **Duhamel's formula** for `t ↦ exp (f t)` in a complete real normed algebra. -/
theorem hasDerivAt_exp_comp {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    {f : ℝ → A} {H V : A} {t₀ : ℝ} (hf : HasDerivAt f V t₀) (hf0 : f t₀ = H) :
    HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (f t))
      (∫ u in (0 : ℝ)..1, NormedSpace.exp (u • H) * V * NormedSpace.exp ((1 - u) • H)) t₀ := by
  have hcomp := (TauCeti.hasFDerivAt_exp (𝕂 := ℝ) H).comp_hasDerivAt_of_eq t₀ hf hf0.symm
  rw [TauCeti.expFDeriv_apply_eq_integral (𝕂 := ℝ) H V] at hcomp
  have hflip := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ ↦ NormedSpace.exp (u • H) * V * NormedSpace.exp ((1 - u) • H)) (1 : ℝ)
    (a := (0 : ℝ)) (b := 1)
  simp only [sub_self, sub_zero, sub_sub_cancel] at hflip
  simpa only [Function.comp_def, hflip] using hcomp
/-- **Duhamel's formula** at `t = 0` for `t ↦ exp (H + t • X)` in a complete real normed algebra. -/
theorem hasDerivAt_exp_add_smul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (H X : A) : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (H + t • X))
      (∫ u in (0 : ℝ)..1, NormedSpace.exp (u • H) * X * NormedSpace.exp ((1 - u) • H)) 0 :=
  hasDerivAt_exp_comp
    (by simpa only [one_smul] using! ((hasDerivAt_id (0 : ℝ)).smul_const X).const_add H) (by simp)
end Duhamel

section QuantumExponential
open scoped Matrix.Norms.L2Operator
private local instance instMatNormedAlgebraReal {N : ℕ} :
    NormedAlgebra ℝ (Matrix (Fin N) (Fin N) ℂ) := Matrix.l2OpNormedAlgebraReal
variable {N n : ℕ}
local notation "Mat" N:max => Matrix (Fin N) (Fin N) ℂ
local notation "Param" n:max => EuclideanSpace ℝ (Fin n)
/-- Generator `∑ k, θ k • E k` of the quantum exponential family. -/
def expGenerator (E : Fin n → Mat N) (θ : Param n) : Mat N := ∑ k, (θ k : ℂ) • E k
/-- The exponential generator `expGenerator E θ` is Hermitian when each `E k` is Hermitian. -/
theorem isHermitian_expGenerator {E : Fin n → Mat N} (hE : ∀ k, (E k).IsHermitian) (θ : Param n) :
    (expGenerator E θ).IsHermitian := by
  rw [expGenerator, Matrix.IsHermitian, Matrix.conjTranspose_sum]; exact Finset.sum_congr rfl
    fun k _ ↦ by rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hE k).eq]
/-- Log-partition normalization function `α(θ) = log Re Tr exp (expGenerator E θ)`. -/
def logPartition (E : Fin n → Mat N) (θ : Param n) : ℝ :=
  Real.log (NormedSpace.exp (expGenerator E θ)).trace.re
/-- Exponential-family density matrix `ρ_θ = exp (expGenerator E θ - logPartition E θ • 1)`. -/
def expDensity (E : Fin n → Mat N) (θ : Param n) : Mat N :=
  NormedSpace.exp (expGenerator E θ - (logPartition E θ : ℂ) • 1)
private lemma exp_sub_real_smul_one (H : Mat N) (c : ℝ) :
    NormedSpace.exp (H - (c : ℂ) • (1 : Mat N)) = (Real.exp c)⁻¹ • NormedSpace.exp H := by
  have hcomm := ((Commute.one_right H).smul_right (c : ℂ)).neg_right
  have hsmul : -((c : ℂ) • (1 : Mat N)) = (-c) • (1 : Mat N) := by rw [Complex.coe_smul, neg_smul]
  rw [sub_eq_add_neg, Matrix.exp_add_of_commute _ _ hcomm, hsmul, NormedSpace.exp_real_smul_one,
    Real.exp_neg, Algebra.mul_smul_comm, mul_one]
private lemma re_trace_exp_pos' [Nonempty (Fin N)] {H : Mat N} (hH : H.IsHermitian) :
    0 < (NormedSpace.exp H).trace.re := hH.re_trace_exp_pos
private lemma trace_exp_eq_ofReal_re' {H : Mat N} (hH : H.IsHermitian) :
    (NormedSpace.exp H).trace = (((NormedSpace.exp H).trace.re : ℝ) : ℂ) := by
  simpa only [RCLike.re_to_complex, RCLike.ofReal_eq_complex_ofReal] using hH.trace_exp_eq_ofReal_re
/-- Normalized trace form of `expDensity E θ`. -/
theorem expDensity_eq_inv_trace_smul [Nonempty (Fin N)] {E : Fin n → Mat N}
    (hE : ∀ k, (E k).IsHermitian) (θ : Param n) : expDensity E θ =
      ((NormedSpace.exp (expGenerator E θ)).trace.re)⁻¹ • NormedSpace.exp (expGenerator E θ) := by
  rw [expDensity, exp_sub_real_smul_one, logPartition,
    Real.exp_log (re_trace_exp_pos' (isHermitian_expGenerator hE θ))]
/-- Every exponential-family density matrix is positive definite. -/
theorem posDef_expDensity {E : Fin n → Mat N} (hE : ∀ k, (E k).IsHermitian) (θ : Param n) :
    (expDensity E θ).PosDef := Matrix.IsHermitian.posDef_exp <| by
  rw [Complex.coe_smul]; exact (isHermitian_expGenerator hE θ).sub
    (Matrix.isHermitian_one.smul (IsSelfAdjoint.all (logPartition E θ)))
/-- Every exponential-family density matrix is Hermitian. -/
theorem isHermitian_expDensity {E : Fin n → Mat N} (hE : ∀ k, (E k).IsHermitian) (θ : Param n) :
    (expDensity E θ).IsHermitian := (posDef_expDensity hE θ).isHermitian
/-- For `N > 0`, `expDensity E θ` is a density matrix (positive semidefinite with trace `1`). -/
theorem isDensityMatrix_expDensity [Nonempty (Fin N)] {E : Fin n → Mat N}
    (hE : ∀ k, (E k).IsHermitian) (θ : Param n) : (expDensity E θ).IsDensityMatrix := by
  have hG := isHermitian_expGenerator hE θ
  refine Matrix.isDensityMatrix_iff.mpr ⟨(posDef_expDensity hE θ).posSemidef, ?_⟩
  rw [expDensity_eq_inv_trace_smul hE θ, ← Complex.coe_smul, Matrix.trace_smul,
    trace_exp_eq_ofReal_re' hG, smul_eq_mul, Complex.ofReal_re, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (re_trace_exp_pos' hG).ne', Complex.ofReal_one]
/-- Real matrix power `ρ ^ u` defined via the continuous functional calculus. -/
def matRpow (ρ : Mat N) (u : ℝ) : Mat N := cfc (fun x : ℝ ↦ x ^ u) ρ
theorem matRpow_eq_exp_smul_cfc_log {ρ : Mat N} (hρ : ρ.PosDef) (u : ℝ) :
    matRpow ρ u = NormedSpace.exp (u • cfc Real.log ρ) := by
  open scoped MatrixOrder in
  rw [matRpow, ← CFC.rpow_eq_cfc_real (Matrix.isStrictlyPositive_iff_posDef.mpr hρ).nonneg,
    hρ.rpow_eq_exp_smul_cfc_log u]
@[simp] theorem matRpow_exp_eq {H : Mat N} (hH : H.IsHermitian) (u : ℝ) :
    matRpow (NormedSpace.exp H) u = NormedSpace.exp (u • H) := by
  rw [matRpow_eq_exp_smul_cfc_log hH.posDef_exp u, hH.cfc_log_exp]
@[simp] theorem matRpow_zero {ρ : Mat N} (hρ : ρ.PosDef) : matRpow ρ 0 = 1 := by
  rw [matRpow_eq_exp_smul_cfc_log hρ 0, zero_smul, NormedSpace.exp_zero]
@[simp] theorem matRpow_one {ρ : Mat N} (hρ : ρ.PosDef) : matRpow ρ 1 = ρ := by
  rw [matRpow_eq_exp_smul_cfc_log hρ 1, one_smul, hρ.exp_cfc_log]
theorem matRpow_add {ρ : Mat N} (hρ : ρ.PosDef) (u v : ℝ) :
    matRpow ρ (u + v) = matRpow ρ u * matRpow ρ v := by
  rw [matRpow_eq_exp_smul_cfc_log hρ, matRpow_eq_exp_smul_cfc_log hρ,
    matRpow_eq_exp_smul_cfc_log hρ, NormedSpace.exp_add_smul]
theorem posDef_matRpow {ρ : Mat N} (hρ : ρ.PosDef) (u : ℝ) : (matRpow ρ u).PosDef := by
  rw [matRpow_eq_exp_smul_cfc_log hρ u]
  exact ((Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log ρ)).smul
    (IsSelfAdjoint.all u)).posDef_exp
theorem isHermitian_matRpow {ρ : Mat N} (hρ : ρ.PosDef) (u : ℝ) : (matRpow ρ u).IsHermitian :=
  (posDef_matRpow hρ u).isHermitian
theorem continuous_matRpow {ρ : Mat N} (hρ : ρ.PosDef) : Continuous (matRpow ρ) := by
  rw [funext (matRpow_eq_exp_smul_cfc_log hρ)]
  exact (NormedSpace.contDiff_exp ℝ (k := 0)).continuous.comp (continuous_id.smul continuous_const)
/-- The **Kubo transform** `[X]^K_ρ = ∫ u in 0..1, ρ^u * X * ρ^(1 - u)`. -/
def kuboTransform (ρ X : Mat N) : Mat N := ∫ u in (0 : ℝ)..1, matRpow ρ u * X * matRpow ρ (1 - u)
private lemma intervalIntegrable_kubo {ρ : Mat N} (hρ : ρ.PosDef) (X : Mat N) :
    IntervalIntegrable (fun u : ℝ ↦ matRpow ρ u * X * matRpow ρ (1 - u)) MeasureTheory.volume 0 1 :=
  (((continuous_matRpow hρ).mul continuous_const).mul
    ((continuous_matRpow hρ).comp (continuous_const.sub continuous_id))).intervalIntegrable 0 1
theorem kuboTransform_add {ρ : Mat N} (hρ : ρ.PosDef) (X Y : Mat N) :
    kuboTransform ρ (X + Y) = kuboTransform ρ X + kuboTransform ρ Y := by
  simp_rw [kuboTransform, mul_add, add_mul]
  exact intervalIntegral.integral_add (intervalIntegrable_kubo hρ X) (intervalIntegrable_kubo hρ Y)
theorem kuboTransform_sub {ρ : Mat N} (hρ : ρ.PosDef) (X Y : Mat N) :
    kuboTransform ρ (X - Y) = kuboTransform ρ X - kuboTransform ρ Y := by
  simp_rw [kuboTransform, mul_sub, sub_mul]
  exact intervalIntegral.integral_sub (intervalIntegrable_kubo hρ X) (intervalIntegrable_kubo hρ Y)
theorem kuboTransform_smul {ρ : Mat N} (c : ℂ) (X : Mat N) :
    kuboTransform ρ (c • X) = c • kuboTransform ρ X := by
  simp_rw [kuboTransform, Matrix.mul_smul, Matrix.smul_mul, intervalIntegral.integral_smul]
@[simp] theorem kuboTransform_one {ρ : Mat N} (hρ : ρ.PosDef) : kuboTransform ρ 1 = ρ := by
  have hconst (u : ℝ) : matRpow ρ u * 1 * matRpow ρ (1 - u) = ρ := by
    rw [mul_one, ← matRpow_add hρ, add_sub_cancel, matRpow_one hρ]
  simp_rw [kuboTransform, hconst]; simp
/-- The Kubo transform preserves adjoints: `[Xᴴ]^K_ρ = ([X]^K_ρ)ᴴ`. -/
theorem kuboTransform_conjTranspose {ρ : Mat N} (hρ : ρ.PosDef) (X : Mat N) :
    kuboTransform ρ Xᴴ = (kuboTransform ρ X)ᴴ := by
  let starCLM : Mat N →L[ℝ] Mat N :=
    { toFun := Matrix.conjTranspose, map_add' := Matrix.conjTranspose_add, cont := continuous_star
      map_smul' := fun r A ↦ by
        rw [RingHom.id_apply, ← Complex.coe_smul, Matrix.conjTranspose_smul, Complex.star_def,
          Complex.conj_ofReal, Complex.coe_smul] }
  have hcomm : (kuboTransform ρ X)ᴴ = ∫ u in (0 : ℝ)..1, (matRpow ρ u * X * matRpow ρ (1 - u))ᴴ :=
    (starCLM.intervalIntegral_comp_comm (intervalIntegrable_kubo hρ X)).symm
  have hflip := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ ↦ matRpow ρ u * Xᴴ * matRpow ρ (1 - u)) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
  simp only [sub_self, sub_zero, sub_sub_cancel] at hflip; rw [hcomm, kuboTransform, ← hflip]
  exact intervalIntegral.integral_congr fun u _ ↦ by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (isHermitian_matRpow hρ _).eq,
      (isHermitian_matRpow hρ _).eq, Matrix.mul_assoc]
/-- Symmetry of the Kubo transform under trace: `Tr([X]^K_ρ Y) = Tr(X [Y]^K_ρ)`. -/
theorem trace_kuboTransform_mul {ρ : Mat N} (hρ : ρ.PosDef) (X Y : Mat N) :
    (kuboTransform ρ X * Y).trace = (X * kuboTransform ρ Y).trace := by
  have htr : Continuous (Matrix.trace : Mat N → ℂ) := by unfold Matrix.trace; fun_prop
  let L₁ : Mat N →L[ℝ] ℂ :=
    { toFun := fun M ↦ (M * Y).trace, map_add' := fun A B ↦ by rw [add_mul, Matrix.trace_add]
      map_smul' := fun r A ↦ by rw [Algebra.smul_mul_assoc, Matrix.trace_smul, RingHom.id_apply]
      cont := htr.comp (continuous_id.mul continuous_const) }
  let L₂ : Mat N →L[ℝ] ℂ :=
    { toFun := fun M ↦ (X * M).trace, map_add' := fun A B ↦ by rw [mul_add, Matrix.trace_add]
      map_smul' := fun r A ↦ by rw [Algebra.mul_smul_comm, Matrix.trace_smul, RingHom.id_apply]
      cont := htr.comp (continuous_const.mul continuous_id) }
  change L₁ (kuboTransform ρ X) = L₂ (kuboTransform ρ Y)
  rw [kuboTransform, kuboTransform, ← L₁.intervalIntegral_comp_comm (intervalIntegrable_kubo hρ X),
    ← L₂.intervalIntegral_comp_comm (intervalIntegrable_kubo hρ Y)]
  have hflip := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ ↦ L₂ (matRpow ρ u * Y * matRpow ρ (1 - u))) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
  simp only [sub_self, sub_zero, sub_sub_cancel] at hflip; rw [← hflip]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  dsimp only [L₁, L₂, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm (matRpow ρ u), Matrix.mul_assoc]
/-- Trace of the Kubo transform: `Tr([X]^K_ρ) = Tr(ρ X)`. -/
theorem trace_kuboTransform {ρ : Mat N} (hρ : ρ.PosDef) (X : Mat N) :
    (kuboTransform ρ X).trace = (ρ * X).trace := by
  simpa only [mul_one, kuboTransform_one hρ, Matrix.trace_mul_comm X ρ] using
    trace_kuboTransform_mul hρ X 1
/-- Perturbed log-partition shift `ζ_X(t) = log Re Tr exp (expGenerator E θ + t • X) - α(θ)`. -/
def perturbedZeta (E : Fin n → Mat N) (θ : Param n) (X : Mat N) (t : ℝ) : ℝ :=
  Real.log (NormedSpace.exp (expGenerator E θ + t • X)).trace.re - logPartition E θ
@[simp] theorem perturbedZeta_zero (E : Fin n → Mat N) (θ : Param n) (X : Mat N) :
    perturbedZeta E θ X 0 = 0 := by simp [perturbedZeta, logPartition]
/-- Perturbed exponential-family density path `ρ_θ^X(t)` generated by `X`. -/
def perturbedDensity (E : Fin n → Mat N) (θ : Param n) (X : Mat N) (t : ℝ) : Mat N :=
  NormedSpace.exp
    (expGenerator E θ + (t : ℂ) • X - (logPartition E θ : ℂ) • 1 - (perturbedZeta E θ X t : ℂ) • 1)
@[simp] theorem perturbedDensity_zero (E : Fin n → Mat N) (θ : Param n) (X : Mat N) :
    perturbedDensity E θ X 0 = expDensity E θ := by simp [perturbedDensity, expDensity]
theorem isDensityMatrix_perturbedDensity [Nonempty (Fin N)] {E : Fin n → Mat N}
    (hE : ∀ k, (E k).IsHermitian) (θ : Param n) {X : Mat N} (hX : X.IsHermitian) (t : ℝ) :
    (perturbedDensity E θ X t).IsDensityMatrix := by
  set G := expGenerator E θ + (t : ℂ) • X
  have hG : G.IsHermitian := (isHermitian_expGenerator hE θ).add
    (by rw [Complex.coe_smul]; exact hX.smul (IsSelfAdjoint.all t))
  have harg_eq : expGenerator E θ + (t : ℂ) • X - (logPartition E θ : ℂ) • 1 -
      (perturbedZeta E θ X t : ℂ) • 1 =
        G - ((Real.log (NormedSpace.exp G).trace.re : ℝ) : ℂ) • 1 := by
    rw [perturbedZeta, show expGenerator E θ + t • X = G by rw [← Complex.coe_smul],
      Complex.ofReal_sub, sub_smul, sub_sub_sub_cancel_right]
  have harg_herm : (G - ((Real.log (NormedSpace.exp G).trace.re : ℝ) : ℂ) • 1).IsHermitian := by
    rw [Complex.coe_smul]; exact hG.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _))
  rw [perturbedDensity, harg_eq]
  refine Matrix.isDensityMatrix_iff.mpr ⟨harg_herm.posDef_exp.posSemidef, ?_⟩
  rw [exp_sub_real_smul_one, Real.exp_log (re_trace_exp_pos' hG), ← Complex.coe_smul,
    Matrix.trace_smul, trace_exp_eq_ofReal_re' hG, smul_eq_mul, Complex.ofReal_re,
    ← Complex.ofReal_mul, inv_mul_cancel₀ (re_trace_exp_pos' hG).ne', Complex.ofReal_one]
theorem trace_mul_eq_ofReal_re_of_isHermitian {A B : Mat N} (hA : A.IsHermitian)
    (hB : B.IsHermitian) : (((A * B).trace.re : ℝ) : ℂ) = (A * B).trace :=
  Complex.conj_eq_iff_re.mp <| by
    rw [← Complex.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq,
      Matrix.trace_mul_comm]
theorem trace_expDensity_mul_eq_ofReal_re {E : Fin n → Mat N} (hE : ∀ k, (E k).IsHermitian)
    (θ : Param n) {X : Mat N} (hX : X.IsHermitian) :
    (((expDensity E θ * X).trace.re : ℝ) : ℂ) = (expDensity E θ * X).trace :=
  trace_mul_eq_ofReal_re_of_isHermitian (isHermitian_expDensity hE θ) hX
/-- **Derivative of the perturbed log-partition shift**: `ζ'_X(0) = (Tr (ρ_θ * X)).re`. -/
theorem hasDerivAt_perturbedZeta [Nonempty (Fin N)] {E : Fin n → Mat N}
    (hE : ∀ k, (E k).IsHermitian) (θ : Param n) (X : Mat N) :
    HasDerivAt (perturbedZeta E θ X) (expDensity E θ * X).trace.re 0 := by
  set G := expGenerator E θ; have hG := isHermitian_expGenerator hE θ
  let reTr : Mat N →L[ℝ] ℝ :=
    { toFun := fun M ↦ M.trace.re, map_add' := fun A B ↦ by simp [Matrix.trace_add]
      map_smul' := fun r A ↦ by simp [Matrix.trace_smul, Complex.real_smul]
      cont := Complex.continuous_re.comp (by unfold Matrix.trace; fun_prop) }
  have hre : HasDerivAt (fun t : ℝ ↦ (NormedSpace.exp (G + t • X)).trace.re)
      (NormedSpace.exp G * X).trace.re 0 := by
    have hcomp := reTr.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_add_smul G X)
    have hk : (∫ u in (0 : ℝ)..1, NormedSpace.exp (u • G) * X * NormedSpace.exp ((1 - u) • G)) =
        kuboTransform (NormedSpace.exp G) X := intervalIntegral.integral_congr fun u _ ↦ by
      rw [matRpow_exp_eq hG, matRpow_exp_eq hG]
    have hval : reTr (∫ u in (0 : ℝ)..1, NormedSpace.exp (u • G) * X *
        NormedSpace.exp ((1 - u) • G)) = (NormedSpace.exp G * X).trace.re := by
      rw [hk]; exact congrArg Complex.re (trace_kuboTransform hG.posDef_exp X)
    exact hval ▸ hcomp
  have hpos : (NormedSpace.exp (G + (0 : ℝ) • X)).trace.re ≠ 0 := by
    simpa only [zero_smul, add_zero] using (re_trace_exp_pos' hG).ne'
  have hlog : HasDerivAt (perturbedZeta E θ X)
      ((NormedSpace.exp G * X).trace.re / (NormedSpace.exp G).trace.re) 0 := by
    simpa only [perturbedZeta, zero_smul, add_zero] using!
      (hre.log hpos).sub_const (logPartition E θ)
  have hratio : (NormedSpace.exp G * X).trace.re / (NormedSpace.exp G).trace.re =
      (expDensity E θ * X).trace.re := by
    rw [expDensity_eq_inv_trace_smul hE θ, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul,
      Complex.re_ofReal_mul, div_eq_inv_mul]
  exact hratio ▸ hlog
/-- **Tangent vector of the perturbed quantum exponential path** at `t = 0`. -/
theorem hasDerivAt_perturbedDensity [Nonempty (Fin N)] {E : Fin n → Mat N}
    (hE : ∀ k, (E k).IsHermitian) (θ : Param n) {X : Mat N} (hX : X.IsHermitian) :
    HasDerivAt (perturbedDensity E θ X)
      (kuboTransform (expDensity E θ) X - (expDensity E θ * X).trace • expDensity E θ) 0 := by
  set H := expGenerator E θ - (logPartition E θ : ℂ) • 1
  have hH : H.IsHermitian := by
    rw [show H = expGenerator E θ - logPartition E θ • 1 by simp [H, Complex.coe_smul]]
    exact (isHermitian_expGenerator hE θ).sub
      (Matrix.isHermitian_one.smul (IsSelfAdjoint.all (logPartition E θ)))
  let f : ℝ → Mat N := fun t ↦
    expGenerator E θ + (t : ℂ) • X - (logPartition E θ : ℂ) • 1 - (perturbedZeta E θ X t : ℂ) • 1
  have hf_eq : f = fun t ↦ H + t • X - perturbedZeta E θ X t • (1 : Mat N) := by
    funext t; simp only [f, H, Complex.coe_smul]; abel
  have hderiv_f : HasDerivAt f (X - (expDensity E θ * X).trace • 1) 0 := by
    rw [hf_eq]
    have h1 : HasDerivAt (fun t : ℝ ↦ H + t • X) X 0 := by
      simpa only [one_smul] using! ((hasDerivAt_id (0 : ℝ)).smul_const X).const_add H
    have h2 := (hasDerivAt_perturbedZeta hE θ X).smul_const (1 : Mat N)
    have hsc : (expDensity E θ * X).trace.re • (1 : Mat N) =
        (expDensity E θ * X).trace • (1 : Mat N) := by
      rw [← Complex.coe_smul, trace_expDensity_mul_eq_ofReal_re hE θ hX]
    simpa only [hsc] using! h1.sub h2
  have hcomp := hasDerivAt_exp_comp hderiv_f (by simp [f, H] : f 0 = H)
  have h1 : (∫ u in (0 : ℝ)..1, NormedSpace.exp (u • H) *
      (X - (expDensity E θ * X).trace • 1) * NormedSpace.exp ((1 - u) • H)) =
        kuboTransform (expDensity E θ) (X - (expDensity E θ * X).trace • 1) := by
    rw [kuboTransform, expDensity]
    exact intervalIntegral.integral_congr fun u _ ↦ by rw [matRpow_exp_eq hH, matRpow_exp_eq hH]
  have hint_eq := h1.trans <| by
    rw [kuboTransform_sub (posDef_expDensity hE θ), kuboTransform_smul,
      kuboTransform_one (posDef_expDensity hE θ)]
  exact hint_eq ▸ hcomp
end QuantumExponential

section ExplicitGNS
/-- The explicit GNS Hilbert space `ℂ^N ⊗ ℂ^N` as a completed Hilbert tensor product. -/
abbrev GnsHilbert (N : ℕ) :=
  HilbertTensor ℂ (EuclideanSpace ℂ (Fin N)) (EuclideanSpace ℂ (Fin N))
variable {N : ℕ}
local notation "Euc" N:max => EuclideanSpace ℂ (Fin N)
local notation "ONB" N:max => OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))
local notation "Mat" N:max => Matrix (Fin N) (Fin N) ℂ
/-- Left `⋆`-representation `B ↦ B ⊗ I` of `M_N(ℂ)` on `GnsHilbert N`. -/
def leftRepStarAlgHom (N : ℕ) : Mat N →⋆ₐ[ℂ] (GnsHilbert N →L[ℂ] GnsHilbert N) :=
  (HilbertTensor.includeLeftStarAlgHom ℂ (Euc N) (Euc N)).comp
    (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)).toStarAlgHom
/-- Left representation `B ↦ B ⊗ I` as a bounded linear operator on `GnsHilbert N`. -/
def leftRep (N : ℕ) (B : Mat N) : GnsHilbert N →L[ℂ] GnsHilbert N := leftRepStarAlgHom N B
/-- `leftRep N B` equals `HilbertTensor.mapL (toEuclideanCLM B) id`. -/
theorem leftRep_eq_mapL (N : ℕ) (B : Mat N) : leftRep N B =
    HilbertTensor.mapL (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) B)
      (ContinuousLinearMap.id ℂ (Euc N)) := by simp [leftRep, leftRepStarAlgHom]
/-- Right `⋆`-representation `C ↦ I ⊗ C` of `M_N(ℂ)` on `GnsHilbert N`. -/
def rightRepStarAlgHom (N : ℕ) : Mat N →⋆ₐ[ℂ] (GnsHilbert N →L[ℂ] GnsHilbert N) :=
  (HilbertTensor.includeRightStarAlgHom ℂ (Euc N) (Euc N)).comp
    (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)).toStarAlgHom
/-- Right representation `C ↦ I ⊗ C` as a bounded linear operator on `GnsHilbert N`. -/
def rightRep (N : ℕ) (C : Mat N) : GnsHilbert N →L[ℂ] GnsHilbert N := rightRepStarAlgHom N C
private lemma rightRep_eq_mapL (N : ℕ) (C : Mat N) : rightRep N C =
    HilbertTensor.mapL (ContinuousLinearMap.id ℂ (Euc N))
      (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) C) := by simp [rightRep, rightRepStarAlgHom]
@[simp] theorem leftRep_tmul (B : Mat N) (x y : Euc N) :
    leftRep N B (HilbertTensor.tmul ℂ x y) =
      HilbertTensor.tmul ℂ (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) B x) y := by
  simp [leftRep_eq_mapL]
@[simp] theorem rightRep_tmul (C : Mat N) (x y : Euc N) :
    rightRep N C (HilbertTensor.tmul ℂ x y) =
      HilbertTensor.tmul ℂ x (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) C y) := by
  simp [rightRep_eq_mapL]
@[simp] theorem leftRep_one : leftRep N 1 = 1 := map_one (leftRepStarAlgHom N)
@[simp] theorem leftRep_mul (A B : Mat N) : leftRep N (A * B) = leftRep N A * leftRep N B :=
  map_mul (leftRepStarAlgHom N) A B
@[simp] theorem adjoint_leftRep (B : Mat N) : (leftRep N B).adjoint = leftRep N Bᴴ := by
  rw [← ContinuousLinearMap.star_eq_adjoint, leftRep, leftRep, ← map_star,
    Matrix.star_eq_conjTranspose]
theorem leftRep_commute_rightRep (B C : Mat N) :
    leftRep N B * rightRep N C = rightRep N C * leftRep N B :=
  HilbertTensor.hom_ext fun x y ↦ by simp
theorem leftRep_injective : Function.Injective (leftRep N) := by
  intro A B hAB; by_cases hN : Nonempty (Fin N)
  · obtain ⟨i₀⟩ := hN; let y := EuclideanSpace.basisFun (Fin N) ℂ i₀
    have hy : ⟪y, y⟫_ℂ = 1 := by simp [y]
    have hclm : (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) : Mat N → Euc N →L[ℂ] Euc N) A =
        Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) B :=
      ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun z ↦ by
        simpa only [leftRep_tmul, HilbertTensor.inner_tmul, hy, mul_one] using congrArg
          (fun T : GnsHilbert N →L[ℂ] GnsHilbert N ↦
            inner ℂ (HilbertTensor.tmul ℂ z y) (T (HilbertTensor.tmul ℂ x y))) hAB
    exact (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)).injective hclm
  · have : IsEmpty (Fin N) := not_nonempty_iff.mp hN; exact Subsingleton.elim A B
theorem gns_ext_inner_basis (ψ : ONB N) {u v : GnsHilbert N} (h : ∀ i j,
    ⟪HilbertTensor.tmul ℂ (ψ i) (ψ j), u⟫_ℂ = ⟪HilbertTensor.tmul ℂ (ψ i) (ψ j), v⟫_ℂ) : u = v := by
  refine HilbertTensor.ext_inner_tmul_left fun x y ↦ ?_
  have htmul : HilbertTensor.tmul ℂ x y =
      ∑ i, ∑ j, (ψ.repr x i * ψ.repr y j) • HilbertTensor.tmul ℂ (ψ i) (ψ j) := by
    conv_lhs => rw [← ψ.sum_repr x, ← ψ.sum_repr y, ← HilbertTensor.tmulLeft_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [HilbertTensor.tmulLeft_apply, ← HilbertTensor.tmulRight_apply, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [HilbertTensor.tmulRight_apply, HilbertTensor.smul_tmul', HilbertTensor.tmul_smul,
          smul_smul]
  rw [htmul, sum_inner, sum_inner]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [sum_inner, sum_inner]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_smul_left, inner_smul_left, h i j]
theorem gns_expand_basis (ψ : ONB N) (v : GnsHilbert N) :
    v = ∑ i, ∑ j, ⟪HilbertTensor.tmul ℂ (ψ i) (ψ j), v⟫_ℂ • HilbertTensor.tmul ℂ (ψ i) (ψ j) :=
  gns_ext_inner_basis ψ fun a b ↦ by
    rw [inner_sum]; simp_rw [inner_sum, inner_smul_right, HilbertTensor.inner_tmul,
      orthonormal_iff_ite.mp ψ.orthonormal]; simp
theorem gns_hom_ext_basis (ψ : ONB N) {S T : GnsHilbert N →L[ℂ] GnsHilbert N}
    (h : ∀ i j, S (HilbertTensor.tmul ℂ (ψ i) (ψ j)) = T (HilbertTensor.tmul ℂ (ψ i) (ψ j))) :
    S = T := by
  ext v; have hv := gns_expand_basis ψ v; conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  simp [h]
theorem centralizer_range_leftRep (N : ℕ) :
    (Set.range (leftRep N)).centralizer = Set.range (rightRep N) := by
  ext X; constructor
  · intro hX; by_cases hN : Nonempty (Fin N)
    · obtain ⟨i₀⟩ := hN; let e := EuclideanSpace.basisFun (Fin N) ℂ
      let clm := Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)
      let C : Mat N := Matrix.of fun l j ↦
        ⟪HilbertTensor.tmul ℂ (e i₀) (e l), X (HilbertTensor.tmul ℂ (e i₀) (e j))⟫_ℂ
      refine ⟨C, (gns_hom_ext_basis e fun b j ↦ gns_ext_inner_basis e fun a k ↦ ?_).symm⟩
      let Ebi : Mat N := Matrix.single b i₀ 1
      have hcomm : leftRep N Ebi * X = X * leftRep N Ebi := hX (leftRep N Ebi) ⟨Ebi, rfl⟩
      have hEb_act : clm Ebi (e i₀) = e b := by ext r; simp [clm, Ebi, e, Matrix.single, eq_comm]
      have hEb_adj : clm Ebiᴴ (e a) = if a = b then e i₀ else 0 := by
        ext r; split_ifs with hab
        · subst hab; simp only [clm, Matrix.toEuclideanCLM_apply_apply, Ebi, e,
            EuclideanSpace.basisFun_apply, PiLp.single_apply, Matrix.conjTranspose_apply,
            Matrix.single]
          rw [Finset.sum_eq_single a]; rotate_left; · intro s _ hs; simp [hs]
          · simp
          simp [eq_comm]
        · simp only [clm, PiLp.zero_apply, Matrix.toEuclideanCLM_apply_apply, Ebi, e,
            EuclideanSpace.basisFun_apply, PiLp.single_apply, Matrix.conjTranspose_apply,
            Matrix.single]
          exact Finset.sum_eq_zero fun s _ ↦ by
            by_cases hsa : s = a; · subst hsa; simp [Ne.symm hab]
            · simp [hsa]
      have hstep : X (HilbertTensor.tmul ℂ (e b) (e j)) =
          leftRep N Ebi (X (HilbertTensor.tmul ℂ (e i₀) (e j))) := by
        rw [← hEb_act, ← leftRep_tmul, ← mul_apply_eq_comp, ← hcomm, mul_apply_eq_comp]
      have hCkj : ⟪e k, clm C (e j)⟫_ℂ = C k j := by
        rw [PiLp.inner_apply]; simp only [clm, e, EuclideanSpace.basisFun_apply, PiLp.single_apply,
          Matrix.toEuclideanCLM_apply_apply, RCLike.inner_apply]
        rw [Finset.sum_eq_single k]; rotate_left; · intro s _ hs; simp [hs]
        · simp
        simp only [↓reduceIte, map_one, mul_one]; rw [Finset.sum_eq_single j]; · simp
        · intro s _ hs; simp [hs]
        · simp
      rw [hstep, ← ContinuousLinearMap.adjoint_inner_left, adjoint_leftRep, leftRep_tmul, hEb_adj,
        rightRep_tmul, HilbertTensor.inner_tmul, orthonormal_iff_ite.mp e.orthonormal, hCkj]
      split_ifs <;> simp [C]
    · have : IsEmpty (Fin N) := not_nonempty_iff.mp hN
      exact ⟨0, gns_hom_ext_basis (EuclideanSpace.basisFun (Fin N) ℂ) fun i _ ↦ isEmptyElim i⟩
  · rintro ⟨C, rfl⟩ _ ⟨B, rfl⟩; exact leftRep_commute_rightRep B C
theorem centralizer_range_rightRep (N : ℕ) :
    (Set.range (rightRep N)).centralizer = Set.range (leftRep N) := by
  let S : GnsHilbert N →L[ℂ] GnsHilbert N := HilbertTensor.commIsometry ℂ (Euc N) (Euc N)
  have hS2 : S * S = 1 := HilbertTensor.hom_ext fun x y ↦ by simp [S]
  have hS_right (B : Mat N) : S * rightRep N B * S = leftRep N B :=
    HilbertTensor.hom_ext fun x y ↦ by simp [S]
  ext X; constructor
  · intro hX
    have hSX : S * X * S ∈ (Set.range (leftRep N)).centralizer := by
      rintro _ ⟨B, rfl⟩; have hcomm := hX (rightRep N B) ⟨B, rfl⟩
      calc leftRep N B * (S * X * S)
          = S * rightRep N B * (S * S) * X * S := by rw [← hS_right]; simp only [mul_assoc]
        _ = S * (X * rightRep N B) * S := by rw [hS2, mul_one, ← hcomm]; simp only [mul_assoc]
        _ = S * X * (S * S) * rightRep N B * S := by rw [hS2, mul_one]; simp only [mul_assoc]
        _ = (S * X * S) * leftRep N B := by rw [← hS_right]; simp only [mul_assoc]
    rw [centralizer_range_leftRep] at hSX; obtain ⟨B, hB⟩ := hSX; refine ⟨B, ?_⟩
    calc leftRep N B = (S * S) * X * (S * S) := by rw [← hS_right, hB]; simp only [mul_assoc]
      _ = X := by rw [hS2, one_mul, mul_one]
  · rintro ⟨B, rfl⟩ _ ⟨C, rfl⟩; exact (leftRep_commute_rightRep B C).symm
/-- The concrete von Neumann algebra `M_N(ℂ) ⊗ I` acting on `GnsHilbert N`. -/
def leftMatrixVonNeumann (N : ℕ) : VonNeumannAlgebra (GnsHilbert N) where
  toStarSubalgebra := (leftRepStarAlgHom N).range
  centralizer_centralizer' := by
    change (Set.range (leftRep N)).centralizer.centralizer = Set.range (leftRep N)
    rw [centralizer_range_leftRep, centralizer_range_rightRep]
theorem mem_leftMatrixVonNeumann_iff {X : GnsHilbert N →L[ℂ] GnsHilbert N} :
    X ∈ leftMatrixVonNeumann N ↔ ∃ B, X = leftRep N B := by
  change X ∈ Set.range (leftRep N) ↔ ∃ B, X = leftRep N B; simp [eq_comm]
theorem mem_commutant_leftMatrixVonNeumann_iff {X : GnsHilbert N →L[ℂ] GnsHilbert N} :
    X ∈ (leftMatrixVonNeumann N).commutant ↔ ∃ C, X = rightRep N C := by
  rw [← SetLike.mem_coe, VonNeumannAlgebra.coe_commutant]
  change X ∈ (Set.range (leftRep N)).centralizer ↔ ∃ C, X = rightRep N C
  rw [centralizer_range_leftRep]; simp [eq_comm]
/-- Diagonal operator `∑ i, c i |ψ i⟩⟨ψ i|` in an orthonormal basis `ψ`. -/
def spectralCLM (ψ : ONB N) (c : Fin N → ℂ) : Euc N →L[ℂ] Euc N :=
  ∑ i, c i • ContinuousLinearMap.smulRight (innerSL ℂ (ψ i)) (ψ i)
@[simp] theorem spectralCLM_apply_basis (ψ : ONB N) (c : Fin N → ℂ) (j : Fin N) :
    spectralCLM ψ c (ψ j) = c j • ψ j := by simp [spectralCLM, orthonormal_iff_ite.mp ψ.orthonormal]
@[simp] theorem adjoint_spectralCLM (ψ : ONB N) (c : Fin N → ℂ) :
    (spectralCLM ψ c).adjoint = spectralCLM ψ (fun i ↦ star (c i)) := by
  refine ContinuousLinearMap.coe_injective (ψ.toBasis.ext fun j ↦ ext_inner_left ℂ fun v ↦ ?_)
  simp only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe]
  rw [ContinuousLinearMap.adjoint_inner_right, spectralCLM_apply_basis, inner_smul_right]
  conv_lhs => rw [← ψ.sum_repr' v]
  rw [map_sum, sum_inner]; simp_rw [map_smul, spectralCLM_apply_basis, inner_smul_left,
    orthonormal_iff_ite.mp ψ.orthonormal]; simp [mul_comm]
/-- Matrix representation of the spectral operator `∑ i, p i |ψ i⟩⟨ψ i|`. -/
def spectralDensity (ψ : ONB N) (p : Fin N → ℝ) : Mat N :=
  (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)).symm (spectralCLM ψ (fun i ↦ (p i : ℂ)))
@[simp] theorem toEuclideanCLM_spectralDensity (ψ : ONB N) (p : Fin N → ℝ) :
    Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (spectralDensity ψ p) =
      spectralCLM ψ (fun i ↦ (p i : ℂ)) :=
  (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)).apply_symm_apply _
theorem isHermitian_spectralDensity (ψ : ONB N) (p : Fin N → ℝ) :
    (spectralDensity ψ p).IsHermitian := by
  apply EquivLike.injective (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ))
  rw [← Matrix.adjoint_toEuclideanCLM, toEuclideanCLM_spectralDensity, adjoint_spectralCLM]
  congr 1; ext i; simp
private lemma spectralDensity_eq_unitary_conj_diagonal (ψ : ONB N) (p : Fin N → ℝ) :
    let U : Euc N →L[ℂ] Euc N := (EuclideanSpace.basisFun (Fin N) ℂ).equiv ψ (Equiv.refl (Fin N))
    let u : Mat N := (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)).symm U
    u * uᴴ = 1 ∧ uᴴ * u = 1 ∧
      spectralDensity ψ p = u * Matrix.diagonal (fun i ↦ (p i : ℂ)) * uᴴ := by
  let clm := Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)
  let e := EuclideanSpace.basisFun (Fin N) ℂ; let Uiso := e.equiv ψ (Equiv.refl (Fin N))
  let U : Euc N →L[ℂ] Euc N := Uiso; let u : Mat N := clm.symm U
  have hu := clm.apply_symm_apply U
  have hu_adj : clm uᴴ = U.adjoint := by rw [← Matrix.adjoint_toEuclideanCLM, hu]
  have hU_adj : U.adjoint = (Uiso.symm : Euc N →L[ℂ] Euc N) :=
    LinearIsometryEquiv.adjoint_eq_symm Uiso
  let φ := clm.toAlgEquiv; have hφ_inj : Function.Injective φ := clm.injective
  have hφ_eq (M : Mat N) : φ M = clm M := rfl
  change u * uᴴ = 1 ∧ uᴴ * u = 1 ∧
    spectralDensity ψ p = u * Matrix.diagonal (fun i ↦ (p i : ℂ)) * uᴴ
  refine ⟨hφ_inj ?_, hφ_inj ?_, hφ_inj ?_⟩
  · rw [map_mul, map_one, hφ_eq, hφ_eq, hu, hu_adj, hU_adj]; ext v; simp [U]
  · rw [map_mul, map_one, hφ_eq, hφ_eq, hu_adj, hu, hU_adj]; ext v; simp [U]
  · rw [map_mul, map_mul, hφ_eq, hφ_eq, hφ_eq, hφ_eq, toEuclideanCLM_spectralDensity, hu, hu_adj]
    refine ContinuousLinearMap.coe_injective (ψ.toBasis.ext fun j ↦ ?_)
    have hUsymm : U.adjoint (ψ j) = e j := by rw [hU_adj]; simp [Uiso]
    have hdiag : clm (Matrix.diagonal (fun i ↦ (p i : ℂ))) (e j) = (p j : ℂ) • e j := by
      ext r; simp [clm, e, Pi.single_apply, eq_comm]
    simp only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe]
    rw [spectralCLM_apply_basis, mul_apply_eq_comp, mul_apply_eq_comp, hUsymm, hdiag, map_smul]
    simp [U, Uiso]
theorem exp_spectralDensity (ψ : ONB N) (c : Fin N → ℝ) :
    NormedSpace.exp (spectralDensity ψ c) = spectralDensity ψ (fun i ↦ Real.exp (c i)) := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨hu1, hu2, hconj⟩ := spectralDensity_eq_unitary_conj_diagonal ψ c
  obtain ⟨_, _, hconj_exp⟩ := spectralDensity_eq_unitary_conj_diagonal ψ (fun i ↦ Real.exp (c i))
  let U : Euc N →L[ℂ] Euc N := (EuclideanSpace.basisFun (Fin N) ℂ).equiv ψ (Equiv.refl (Fin N))
  let u := (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)).symm U
  let uUnit : (Mat N)ˣ := ⟨u, uᴴ, hu1, hu2⟩
  have h1 : spectralDensity ψ c = (uUnit : Mat N) * Matrix.diagonal (fun i ↦ (c i : ℂ)) *
      (↑uUnit⁻¹ : Mat N) := hconj
  have hdiag : NormedSpace.exp (Matrix.diagonal (fun i : Fin N ↦ (c i : ℂ))) =
      Matrix.diagonal (fun i : Fin N ↦ (Real.exp (c i) : ℂ)) := by
    rw [Matrix.exp_diagonal]; congr 1; funext i
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  rw [h1, Matrix.exp_units_conj uUnit, hdiag]; exact hconj_exp.symm
theorem posDef_spectralDensity (ψ : ONB N) {p : Fin N → ℝ} (hp : ∀ i, 0 < p i) :
    (spectralDensity ψ p).PosDef := by
  have hexp : NormedSpace.exp (spectralDensity ψ (fun i ↦ Real.log (p i))) = spectralDensity ψ p :=
    by rw [exp_spectralDensity]; congr 1; funext i; exact Real.exp_log (hp i)
  rw [← hexp]; exact (isHermitian_spectralDensity ψ _).posDef_exp
theorem matRpow_spectralDensity (ψ : ONB N) {p : Fin N → ℝ} (hp : ∀ i, 0 < p i) (r : ℝ) :
    matRpow (spectralDensity ψ p) r = spectralDensity ψ (fun i ↦ (p i) ^ r) := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Mat N) := Matrix.l2OpNormedAlgebraReal
  let clm := Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)
  have hexp : NormedSpace.exp (spectralDensity ψ (fun i ↦ Real.log (p i))) = spectralDensity ψ p :=
    by rw [exp_spectralDensity]; congr 1; funext i; exact Real.exp_log (hp i)
  have hsmul : r • spectralDensity ψ (fun i ↦ Real.log (p i)) =
      spectralDensity ψ (fun i ↦ r * Real.log (p i)) := by
    let φ := clm.toAlgEquiv; apply clm.injective
    change φ (r • _) = φ _; rw [← Complex.coe_smul, map_smul]; change (r : ℂ) • clm _ = clm _
    rw [toEuclideanCLM_spectralDensity, toEuclideanCLM_spectralDensity]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    conv_lhs => rw [← ψ.sum_repr' v]
    conv_rhs => rw [← ψ.sum_repr' v]
    simp only [map_sum, map_smul, smul_apply, spectralCLM_apply_basis, Complex.ofReal_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, smul_smul, smul_smul]; ring_nf
  rw [← hexp, matRpow_exp_eq (isHermitian_spectralDensity ψ _), hsmul, exp_spectralDensity]
  congr 1; funext i; rw [Real.rpow_def_of_pos (hp i), mul_comm]
theorem trace_spectralDensity_mul (ψ : ONB N) (p : Fin N → ℝ) (B : Mat N) :
    (spectralDensity ψ p * B).trace =
      ∑ i, (p i : ℂ) * ⟪ψ i, Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) B (ψ i)⟫_ℂ := by
  let clm := Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ); let φ := clm.toAlgEquiv
  have htr : (spectralDensity ψ p * B).trace =
      LinearMap.trace ℂ (Euc N) (clm (spectralDensity ψ p * B)).toLinearMap := by
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      Matrix.trace_toLin_eq]
  rw [htr, LinearMap.trace_eq_sum_inner _ ψ]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ⟪ψ i, φ (spectralDensity ψ p * B) (ψ i)⟫_ℂ = _
  rw [map_mul]; change ⟪ψ i, (clm (spectralDensity ψ p) * clm B) (ψ i)⟫_ℂ = _
  rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
    toEuclideanCLM_spectralDensity, adjoint_spectralCLM, spectralCLM_apply_basis, inner_smul_left]
  simp [clm]
/-- Explicit GNS purifying wave vector `Ω = ∑ i, √(p i) • (ψ i ⊗ ψ i)` in `GnsHilbert N`. -/
def gnsWaveVec (ψ : ONB N) (p : Fin N → ℝ) : GnsHilbert N :=
  ∑ i, (Real.sqrt (p i) : ℂ) • HilbertTensor.tmul ℂ (ψ i) (ψ i)
/-- Unfolding lemma for `gnsWaveVec`. -/
theorem gnsWaveVec_def (ψ : ONB N) (p : Fin N → ℝ) :
    gnsWaveVec ψ p = ∑ i, (Real.sqrt (p i) : ℂ) • HilbertTensor.tmul ℂ (ψ i) (ψ i) := rfl
/-- For nonnegative weights summing to `1`, `gnsWaveVec ψ p` is normalized. -/
theorem norm_gnsWaveVec (ψ : ONB N) {p : Fin N → ℝ} (hp_nonneg : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i, p i = 1) : ‖gnsWaveVec ψ p‖ = 1 := by
  have hinner : ⟪gnsWaveVec ψ p, gnsWaveVec ψ p⟫_ℂ = 1 := by
    rw [gnsWaveVec, sum_inner]; simp_rw [inner_sum, inner_smul_left, inner_smul_right,
      HilbertTensor.inner_tmul, orthonormal_iff_ite.mp ψ.orthonormal]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp_nonneg _),
      ← Complex.ofReal_sum, hp_sum, Complex.ofReal_one]
  have hsq : ‖gnsWaveVec ψ p‖ ^ 2 = 1 := by
    simpa only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, Complex.ofReal_pow,
      Complex.one_re, ← Complex.ofReal_pow, Complex.ofReal_re] using congrArg Complex.re hinner
  nlinarith [norm_nonneg (gnsWaveVec ψ p)]
/-- **Explicit GNS expectation identity**: `⟪Ω, (B ⊗ I) Ω⟫_ℂ = Tr (ρ * B)`. -/
theorem gns_expectation_eq_trace (ψ : ONB N) {p : Fin N → ℝ} (hp_nonneg : ∀ i, 0 ≤ p i)
    (B : Mat N) : ⟪gnsWaveVec ψ p, leftRep N B (gnsWaveVec ψ p)⟫_ℂ =
      (spectralDensity ψ p * B).trace := by
  rw [trace_spectralDensity_mul, gnsWaveVec, map_sum, sum_inner]; refine Finset.sum_congr rfl
    fun i _ ↦ ?_
  rw [inner_sum]; simp_rw [map_smul, leftRep_tmul, inner_smul_left, inner_smul_right,
    HilbertTensor.inner_tmul, orthonormal_iff_ite.mp ψ.orthonormal]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp_nonneg i)]
/-- For strictly positive weights, the orbit `(M_N(ℂ) ⊗ I) Ω` covers all of `GnsHilbert N`. -/
theorem gns_orbit_surjective (ψ : ONB N) {p : Fin N → ℝ} (hp_pos : ∀ i, 0 < p i)
    (v : GnsHilbert N) : ∃ B : Mat N, leftRep N B (gnsWaveVec ψ p) = v := by
  let clm := Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)
  let L : Euc N →L[ℂ] Euc N := ∑ i, ∑ j,
    (⟪HilbertTensor.tmul ℂ (ψ i) (ψ j), v⟫_ℂ / (Real.sqrt (p j) : ℂ)) •
      ContinuousLinearMap.smulRight (innerSL ℂ (ψ j)) (ψ i)
  refine ⟨clm.symm L, ?_⟩; have hB := clm.apply_symm_apply L
  have hL_basis (k : Fin N) :
      L (ψ k) = ∑ i, (⟪HilbertTensor.tmul ℂ (ψ i) (ψ k), v⟫_ℂ / (Real.sqrt (p k) : ℂ)) • ψ i := by
    simp only [L, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      orthonormal_iff_ite.mp ψ.orthonormal]; exact Finset.sum_congr rfl fun i _ ↦ by simp
  rw [gnsWaveVec, map_sum]; conv_rhs => rw [gns_expand_basis ψ v, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, leftRep_tmul, hB, hL_basis, ← HilbertTensor.tmulLeft_apply, map_sum,
    Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsq_ne : (Real.sqrt (p k) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (hp_pos k)).ne'
  rw [HilbertTensor.tmulLeft_apply, HilbertTensor.smul_tmul', smul_smul, mul_div_cancel₀ _ hsq_ne]
/-- For strictly positive weights, `gnsWaveVec ψ p` is cyclic for `leftMatrixVonNeumann N`. -/
theorem isCyclic_gnsWaveVec (ψ : ONB N) {p : Fin N → ℝ} (hp_pos : ∀ i, 0 < p i) :
    (leftMatrixVonNeumann N).IsCyclicVector (gnsWaveVec ψ p) := by
  rw [VonNeumannAlgebra.isCyclicVector_iff, eq_top_iff]; intro v _
  obtain ⟨B, rfl⟩ := gns_orbit_surjective ψ hp_pos v
  exact (leftMatrixVonNeumann N).apply_mem_cyclicSubspace
    (mem_leftMatrixVonNeumann_iff.mpr ⟨B, rfl⟩) (gnsWaveVec ψ p)
/-- For strictly positive weights, `gnsWaveVec ψ p` is separating for `leftMatrixVonNeumann N`. -/
theorem isSeparating_gnsWaveVec (ψ : ONB N) {p : Fin N → ℝ} (hp_pos : ∀ i, 0 < p i) :
    (leftMatrixVonNeumann N).IsSeparatingVector (gnsWaveVec ψ p) := by
  let clm := Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)
  rw [VonNeumannAlgebra.isSeparatingVector_iff]; intro X hX hX0
  obtain ⟨B, rfl⟩ := mem_leftMatrixVonNeumann_iff.mp hX
  have hB0 : clm B = 0 := by
    refine ContinuousLinearMap.coe_injective (ψ.toBasis.ext fun j ↦ ext_inner_left ℂ fun v ↦ ?_)
    simp only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe, zero_apply,
      inner_zero_right]; conv_lhs => rw [← ψ.sum_repr' v]
    rw [sum_inner]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hinner := congrArg (fun w : GnsHilbert N ↦ ⟪HilbertTensor.tmul ℂ (ψ i) (ψ j), w⟫_ℂ) hX0
    simp only [inner_zero_right, gnsWaveVec, map_sum, map_smul, leftRep_tmul, inner_sum,
      inner_smul_right, HilbertTensor.inner_tmul, orthonormal_iff_ite.mp ψ.orthonormal,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hinner
    have hsq_ne : (Real.sqrt (p j) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (hp_pos j)).ne'
    rw [inner_smul_left, (mul_eq_zero.mp hinner).resolve_left hsq_ne, mul_zero]
  have hB_eq : B = 0 := clm.injective (hB0.trans (map_zero clm).symm)
  rw [hB_eq, leftRep, map_zero]
/-- Unitary change-of-basis operator sending `ψs i` to `ψt i`. -/
def basisChangeCLM (ψs ψt : ONB N) : Euc N →L[ℂ] Euc N := ψs.equiv ψt (Equiv.refl (Fin N))
@[simp] theorem basisChangeCLM_apply_basis (ψs ψt : ONB N) (i : Fin N) :
    basisChangeCLM ψs ψt (ψs i) = ψt i := by simp [basisChangeCLM]
@[simp] theorem basisChangeCLM_self (ψ : ONB N) : basisChangeCLM ψ ψ = 1 := by
  ext v; simp [basisChangeCLM]
@[simp] theorem adjoint_basisChangeCLM (ψs ψt : ONB N) :
    (basisChangeCLM ψs ψt).adjoint = basisChangeCLM ψt ψs := by
  rw [basisChangeCLM, LinearIsometryEquiv.adjoint_eq_symm]; ext v; simp [basisChangeCLM]
@[simp] theorem basisChangeCLM_mul_symm (ψs ψt : ONB N) :
    basisChangeCLM ψs ψt * basisChangeCLM ψt ψs = 1 :=
  ContinuousLinearMap.coe_injective (ψt.toBasis.ext fun i ↦ by simp)
/-- Explicit parallel transport operator `Π(γ)^t_s` on `GnsHilbert N`. -/
def densMatTransport (ψs ψt : ONB N) (ps pt : Fin N → ℝ) : GnsHilbert N →L[ℂ] GnsHilbert N :=
  HilbertTensor.mapL (spectralCLM ψt (fun i ↦ ((Real.sqrt (pt i) / Real.sqrt (ps i) : ℝ) : ℂ)) *
    basisChangeCLM ψs ψt) (basisChangeCLM ψs ψt)
@[simp] theorem densMatTransport_tmul (ψs ψt : ONB N) (ps pt : Fin N → ℝ) (i j : Fin N) :
    densMatTransport ψs ψt ps pt (HilbertTensor.tmul ℂ (ψs i) (ψs j)) =
      ((Real.sqrt (pt i) / Real.sqrt (ps i) : ℝ) : ℂ) • HilbertTensor.tmul ℂ (ψt i) (ψt j) := by
  simp [densMatTransport]
/-- At equal endpoints, `densMatTransport` is the identity operator. -/
theorem densMatTransport_self (ψs : ONB N) {ps : Fin N → ℝ} (hps : ∀ i, 0 < ps i) :
    densMatTransport ψs ψs ps ps = 1 :=
  gns_hom_ext_basis ψs fun i _ ↦ by simp [div_self (Real.sqrt_pos.mpr (hps i)).ne']
/-- Forward and reverse `densMatTransport` are mutual inverses. -/
theorem densMatTransport_mul_symm (ψs ψt : ONB N) {ps pt : Fin N → ℝ} (hps : ∀ i, 0 < ps i)
    (hpt : ∀ i, 0 < pt i) : densMatTransport ψs ψt ps pt * densMatTransport ψt ψs pt ps = 1 := by
  refine gns_hom_ext_basis ψt fun i j ↦ ?_
  have hs := (Real.sqrt_pos.mpr (hps i)).ne'; have ht := (Real.sqrt_pos.mpr (hpt i)).ne'
  simp only [mul_apply_eq_comp, densMatTransport_tmul, map_smul, smul_smul, one_apply_eq_self,
    ← Complex.ofReal_mul]
  rw [show Real.sqrt (ps i) / Real.sqrt (pt i) * (Real.sqrt (pt i) / Real.sqrt (ps i)) = 1 by
    field_simp [hs, ht], Complex.ofReal_one, one_smul]
/-- `densMatTransport` carries `gnsWaveVec ψs ps` to `gnsWaveVec ψt pt`. -/
theorem densMatTransport_gnsWaveVec (ψs ψt : ONB N) {ps pt : Fin N → ℝ} (hps : ∀ i, 0 < ps i) :
    densMatTransport ψs ψt ps pt (gnsWaveVec ψs ps) = gnsWaveVec ψt pt := by
  rw [gnsWaveVec, gnsWaveVec, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, densMatTransport_tmul, smul_smul, ← Complex.ofReal_mul]
  congr 1; exact_mod_cast mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hps i)).ne'
/-- Conjugation by `densMatTransport` preserves `leftMatrixVonNeumann N`. -/
theorem densMatTransport_conj_mem (ψs ψt : ONB N) {ps pt : Fin N → ℝ}
    {X : GnsHilbert N →L[ℂ] GnsHilbert N} (hX : X ∈ leftMatrixVonNeumann N) :
    densMatTransport ψs ψt ps pt * X * densMatTransport ψt ψs pt ps ∈ leftMatrixVonNeumann N := by
  let clm := Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)
  obtain ⟨B, rfl⟩ := mem_leftMatrixVonNeumann_iff.mp hX
  let A₁ := spectralCLM ψt (fun i ↦ ((Real.sqrt (pt i) / Real.sqrt (ps i) : ℝ) : ℂ)) *
    basisChangeCLM ψs ψt
  let A₂ := spectralCLM ψs (fun i ↦ ((Real.sqrt (ps i) / Real.sqrt (pt i) : ℝ) : ℂ)) *
    basisChangeCLM ψt ψs
  rw [mem_leftMatrixVonNeumann_iff]; refine ⟨clm.symm (A₁ * clm B * A₂), ?_⟩
  have h1 : densMatTransport ψs ψt ps pt * leftRep N B * densMatTransport ψt ψs pt ps =
      HilbertTensor.mapL (A₁ * clm B * A₂)
        (basisChangeCLM ψs ψt * 1 * basisChangeCLM ψt ψs) := by
    rw [densMatTransport, densMatTransport, leftRep_eq_mapL]
    change HilbertTensor.mapL A₁ (basisChangeCLM ψs ψt) * HilbertTensor.mapL (clm B) 1 *
      HilbertTensor.mapL A₂ (basisChangeCLM ψt ψs) = _
    rw [← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul]
  rw [h1, mul_one, basisChangeCLM_mul_symm, leftRep_eq_mapL, clm.apply_symm_apply]; rfl
/-- Density-matrix metric operator `T_θ = ρ_θ^(-1/4) ⊗ I` on `GnsHilbert N`. -/
def densMatMetricOp (ψ : ONB N) (p : Fin N → ℝ) : GnsHilbert N →L[ℂ] GnsHilbert N :=
  leftRep N (matRpow (spectralDensity ψ p) (-(1 / 4 : ℝ)))
@[simp] theorem densMatMetricOp_tmul (ψ : ONB N) {p : Fin N → ℝ} (hp : ∀ i, 0 < p i) (i j : Fin N) :
    densMatMetricOp ψ p (HilbertTensor.tmul ℂ (ψ i) (ψ j)) =
      (((p i) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • HilbertTensor.tmul ℂ (ψ i) (ψ j) := by
  rw [densMatMetricOp, matRpow_spectralDensity ψ hp, leftRep_tmul, toEuclideanCLM_spectralDensity,
    spectralCLM_apply_basis, HilbertTensor.smul_tmul']
/-- Square of `densMatMetricOp ψ p` equals `ρ^(-1/2) ⊗ I`. -/
theorem densMatMetricOp_sq (ψ : ONB N) {p : Fin N → ℝ} (hp : ∀ i, 0 < p i) :
    densMatMetricOp ψ p * densMatMetricOp ψ p =
      leftRep N (matRpow (spectralDensity ψ p) (-(1 / 2 : ℝ))) := by
  rw [densMatMetricOp, ← leftRep_mul, ← matRpow_add (posDef_spectralDensity ψ hp)]; norm_num
/-- Dual parallel transport operator `Π★(γ)^t_s = T_t^(-2) * (Π(γ)^s_t)† * T_s^2`. -/
def dualDensMatTransport (ψs ψt : ONB N) (ps pt : Fin N → ℝ) : GnsHilbert N →L[ℂ] GnsHilbert N :=
  leftRep N (matRpow (spectralDensity ψt pt) (1 / 2 : ℝ)) *
    (densMatTransport ψt ψs pt ps).adjoint *
    leftRep N (matRpow (spectralDensity ψs ps) (-(1 / 2 : ℝ)))
/-- Action of `dualDensMatTransport` on pure basis tensors: `ψs i ⊗ ψs j ↦ ψt i ⊗ ψt j`. -/
theorem dualDensMatTransport_tmul (ψs ψt : ONB N) {ps pt : Fin N → ℝ} (hps : ∀ i, 0 < ps i)
    (hpt : ∀ i, 0 < pt i) (i j : Fin N) :
    dualDensMatTransport ψs ψt ps pt (HilbertTensor.tmul ℂ (ψs i) (ψs j)) =
      HilbertTensor.tmul ℂ (ψt i) (ψt j) := by
  have hadj : (densMatTransport ψt ψs pt ps).adjoint (HilbertTensor.tmul ℂ (ψs i) (ψs j)) =
      ((Real.sqrt (ps i) / Real.sqrt (pt i) : ℝ) : ℂ) • HilbertTensor.tmul ℂ (ψt i) (ψt j) := by
    rw [densMatTransport, HilbertTensor.adjoint_mapL, HilbertTensor.mapL_tmul,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp, adjoint_basisChangeCLM,
      adjoint_spectralCLM]; simp
  have hs_pow : (ps i) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (ps i))⁻¹ := by
    rw [Real.rpow_neg (hps i).le, Real.sqrt_eq_rpow]
  have ht_pow : (pt i) ^ (1 / 2 : ℝ) = Real.sqrt (pt i) := (Real.sqrt_eq_rpow (pt i)).symm
  have hs_ne := (Real.sqrt_pos.mpr (hps i)).ne'; have ht_ne := (Real.sqrt_pos.mpr (hpt i)).ne'
  simp only [dualDensMatTransport, mul_apply_eq_comp, matRpow_spectralDensity ψs hps,
    matRpow_spectralDensity ψt hpt, leftRep_tmul, toEuclideanCLM_spectralDensity,
    spectralCLM_apply_basis, HilbertTensor.smul_tmul', map_smul, hadj, smul_smul, hs_pow, ht_pow,
    ← Complex.ofReal_mul]
  rw [show (Real.sqrt (ps i))⁻¹ * (Real.sqrt (ps i) / Real.sqrt (pt i) * Real.sqrt (pt i)) = 1 by
    field_simp [hs_ne, ht_ne], Complex.ofReal_one, one_smul]
/-- `dualDensMatTransport` equals the tensor product of unitary basis changes. -/
theorem dualDensMatTransport_eq_mapL (ψs ψt : ONB N) {ps pt : Fin N → ℝ} (hps : ∀ i, 0 < ps i)
    (hpt : ∀ i, 0 < pt i) : dualDensMatTransport ψs ψt ps pt =
      HilbertTensor.mapL (basisChangeCLM ψs ψt) (basisChangeCLM ψs ψt) :=
  gns_hom_ext_basis ψs fun i j ↦ by rw [dualDensMatTransport_tmul ψs ψt hps hpt,
    HilbertTensor.mapL_tmul, basisChangeCLM_apply_basis, basisChangeCLM_apply_basis]
/-- `dualDensMatTransport` is an isometry (`U† U = 1`). -/
theorem dualDensMatTransport_adjoint_mul_self (ψs ψt : ONB N) {ps pt : Fin N → ℝ}
    (hps : ∀ i, 0 < ps i) (hpt : ∀ i, 0 < pt i) :
    (dualDensMatTransport ψs ψt ps pt).adjoint * dualDensMatTransport ψs ψt ps pt = 1 := by
  rw [dualDensMatTransport_eq_mapL ψs ψt hps hpt, HilbertTensor.adjoint_mapL,
    adjoint_basisChangeCLM, ← HilbertTensor.mapL_mul, basisChangeCLM_mul_symm,
    HilbertTensor.mapL_one_one]
/-- `dualDensMatTransport` is a coisometry (`U U† = 1`). -/
theorem dualDensMatTransport_mul_adjoint_self (ψs ψt : ONB N) {ps pt : Fin N → ℝ}
    (hps : ∀ i, 0 < ps i) (hpt : ∀ i, 0 < pt i) :
    dualDensMatTransport ψs ψt ps pt * (dualDensMatTransport ψs ψt ps pt).adjoint = 1 := by
  rw [dualDensMatTransport_eq_mapL ψs ψt hps hpt, HilbertTensor.adjoint_mapL,
    adjoint_basisChangeCLM, ← HilbertTensor.mapL_mul, basisChangeCLM_mul_symm,
    HilbertTensor.mapL_one_one]
/-- **Commutative case**: when `ψt = ψs`, `dualDensMatTransport` is `1` (flat m-connection). -/
theorem dualDensMatTransport_eq_one_of_commuting (ψ : ONB N) {ps pt : Fin N → ℝ}
    (hps : ∀ i, 0 < ps i) (hpt : ∀ i, 0 < pt i) : dualDensMatTransport ψ ψ ps pt = 1 := by
  rw [dualDensMatTransport_eq_mapL ψ ψ hps hpt, basisChangeCLM_self, HilbertTensor.mapL_one_one]
/-- Self-dual `α = 0` parallel transport operator `Π_0(γ)^t_s = T_t⁻¹ Π★(γ)^t_s T_s` on
`GnsHilbert N` for `T_θ = ρ_θ^(-1/4) ⊗ I`. -/
def selfDualDensMatTransport (ψs ψt : ONB N) (ps pt : Fin N → ℝ) :
    GnsHilbert N →L[ℂ] GnsHilbert N :=
  leftRep N (matRpow (spectralDensity ψt pt) (1 / 4 : ℝ)) * dualDensMatTransport ψs ψt ps pt *
    densMatMetricOp ψs ps
/-- Action of `selfDualDensMatTransport` on pure basis tensors:
`ψs i ⊗ ψs j ↦ (pt i)^(1/4) (ps i)^(-1/4) (ψt i ⊗ ψt j)`. -/
theorem selfDualDensMatTransport_tmul (ψs ψt : ONB N) {ps pt : Fin N → ℝ} (hps : ∀ i, 0 < ps i)
    (hpt : ∀ i, 0 < pt i) (i j : Fin N) :
    selfDualDensMatTransport ψs ψt ps pt (HilbertTensor.tmul ℂ (ψs i) (ψs j)) =
      (((pt i) ^ (1 / 4 : ℝ) * (ps i) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
        HilbertTensor.tmul ℂ (ψt i) (ψt j) := by
  simp only [selfDualDensMatTransport, mul_apply_eq_comp, densMatMetricOp_tmul ψs hps, map_smul,
    dualDensMatTransport_tmul ψs ψt hps hpt, matRpow_spectralDensity ψt hpt, leftRep_tmul,
    toEuclideanCLM_spectralDensity, spectralCLM_apply_basis, HilbertTensor.smul_tmul', smul_smul,
    ← Complex.ofReal_mul]; congr 2; ring
/-- Equivalent product expression for `selfDualDensMatTransport`:
`T_t Π T_s⁻¹ = (ρ_t^(-1/4) ⊗ I) Π (ρ_s^(1/4) ⊗ I)`. -/
theorem selfDualDensMatTransport_eq_metricOp_mul_transport (ψs ψt : ONB N) {ps pt : Fin N → ℝ}
    (hps : ∀ i, 0 < ps i) (hpt : ∀ i, 0 < pt i) :
    selfDualDensMatTransport ψs ψt ps pt =
      densMatMetricOp ψt pt * densMatTransport ψs ψt ps pt *
        leftRep N (matRpow (spectralDensity ψs ps) (1 / 4 : ℝ)) := by
  refine gns_hom_ext_basis ψs fun i j ↦ ?_
  rw [selfDualDensMatTransport_tmul ψs ψt hps hpt]
  simp only [mul_apply_eq_comp, matRpow_spectralDensity ψs hps, leftRep_tmul,
    toEuclideanCLM_spectralDensity, spectralCLM_apply_basis, HilbertTensor.smul_tmul', map_smul,
    densMatTransport_tmul, densMatMetricOp_tmul ψt hpt, smul_smul, ← Complex.ofReal_mul]
  congr 2
  have hs_pow : (Real.sqrt (ps i))⁻¹ = (ps i) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg (hps i).le, Real.sqrt_eq_rpow]
  have ht_pow : Real.sqrt (pt i) = (pt i) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (pt i)
  calc (pt i) ^ (1 / 4 : ℝ) * (ps i) ^ (-(1 / 4 : ℝ))
      = ((pt i) ^ (-(1 / 4 : ℝ)) * (pt i) ^ (1 / 2 : ℝ)) *
          ((ps i) ^ (1 / 4 : ℝ) * (ps i) ^ (-(1 / 2 : ℝ))) := by
        rw [← Real.rpow_add (hpt i), ← Real.rpow_add (hps i)]; norm_num
    _ = (ps i) ^ (1 / 4 : ℝ) * (Real.sqrt (pt i) / Real.sqrt (ps i) * (pt i) ^ (-(1 / 4 : ℝ))) := by
        rw [← ht_pow, ← hs_pow, div_eq_mul_inv]; ring
/-- Algebraic self-duality of `selfDualDensMatTransport` with respect to `T_θ = ρ_θ^(-1/4) ⊗ I`:
`T_t^(-2) * (Π_0^s_t)† * T_s^2 = Π_0^t_s`. -/
theorem selfDualDensMatTransport_selfDual (ψs ψt : ONB N) {ps pt : Fin N → ℝ}
    (hps : ∀ i, 0 < ps i) (hpt : ∀ i, 0 < pt i) :
    leftRep N (matRpow (spectralDensity ψt pt) (1 / 2 : ℝ)) *
        (selfDualDensMatTransport ψt ψs pt ps).adjoint *
        leftRep N (matRpow (spectralDensity ψs ps) (-(1 / 2 : ℝ))) =
      selfDualDensMatTransport ψs ψt ps pt := by
  refine gns_hom_ext_basis ψs fun i j ↦ ?_
  have hts : (selfDualDensMatTransport ψt ψs pt ps).adjoint (HilbertTensor.tmul ℂ (ψs i) (ψs j)) =
      (((ps i) ^ (1 / 4 : ℝ) * (pt i) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
        HilbertTensor.tmul ℂ (ψt i) (ψt j) := gns_ext_inner_basis ψt fun a b ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right, selfDualDensMatTransport_tmul ψt ψs hpt hps,
      inner_smul_left, inner_smul_right, HilbertTensor.inner_tmul, HilbertTensor.inner_tmul]
    simp_rw [orthonormal_iff_ite.mp ψs.orthonormal, orthonormal_iff_ite.mp ψt.orthonormal]
    split_ifs <;> simp_all
  have hp_combine (x : ℝ) (hx : 0 < x) (a b : ℝ) : x ^ a * x ^ b = x ^ (a + b) :=
    (Real.rpow_add hx a b).symm
  simp only [mul_apply_eq_comp, matRpow_spectralDensity ψs hps, matRpow_spectralDensity ψt hpt,
    leftRep_tmul, toEuclideanCLM_spectralDensity, spectralCLM_apply_basis, HilbertTensor.smul_tmul',
    map_smul, hts, smul_smul, selfDualDensMatTransport_tmul ψs ψt hps hpt, ← Complex.ofReal_mul]
  congr 2
  calc (ps i) ^ (-(1 / 2 : ℝ)) * (((ps i) ^ (1 / 4 : ℝ) * (pt i) ^ (-(1 / 4 : ℝ))) *
        (pt i) ^ (1 / 2 : ℝ))
      = ((pt i) ^ (-(1 / 4 : ℝ)) * (pt i) ^ (1 / 2 : ℝ)) *
          ((ps i) ^ (-(1 / 2 : ℝ)) * (ps i) ^ (1 / 4 : ℝ)) := by ring
    _ = (pt i) ^ (1 / 4 : ℝ) * (ps i) ^ (-(1 / 4 : ℝ)) := by
          rw [hp_combine _ (hpt i), hp_combine _ (hps i)]; norm_num
end ExplicitGNS
end Papers.arxiv_2401_17908
