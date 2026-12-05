module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Berti, Alberto Maspero, Paolo
   Ventura, "First isola of modulational instability of Stokes waves in deep water",
   arXiv:2401.14689, https://arxiv.org/abs/2401.14689. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2401_14689.Defs
public import Papers.arxiv_2401_14689.StokesOperators
public import Papers.arxiv_2401_14689.UnperturbedResolvent
public import Papers.arxiv_2401_14689.UnperturbedSpectrum
public import Papers.arxiv_2401_14689.KatoProjection
public import Papers.arxiv_2401_14689.KatoSymmetries

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.Contour.Cycle.Circle

/-!
# Symplectic Basis `ℱ`, Reduced Operator `𝔅(μ, ε)`, and Reduced Matrix `L̃(μ, ε)`

Section 3 and Section 1 (`\label{basisF}`, `\label{Bgotico}`, `\label{tocomputematrix}`,
`\label{bmuzero}`) of Berti–Maspero–Ventura (`arXiv:2401.14689`,
`PD7.tex`): complex symplectic and reversible basis `ℱ` of the
perturbed two-dimensional spectral subspace `V_{μ,ε}`, reduced Hamiltonian operator `𝔅(μ, ε)`,
reduced matrices `B̃(μ, ε)` and `L̃(μ, ε) = J̃ B̃(μ, ε)`, matrix representation of
`L_{μ,ε}|_{V_{μ,ε}}`, two-sided real analyticity for even `p ≥ 2` and one-sided real-analytic
extensions for odd `p ≥ 3`, and explicit `ε = 0` evaluation, proved under standard Lean axioms.

## Formalization notes

In `PD7.tex` Lemma `lem:Kato1` and the subsequent matrix representation, analyticity of the
reduced entries `α(μ, ε), β(μ, ε), γ(μ, ε)` is stated on a two-sided rectangle around `(μ̄_p, 0)`
for all `p ≥ 2`. At odd `p ≥ 3` (`μ̄_p = 0`), `|D + μ|` is piecewise affine across `μ = 0`;
`katoReduction_analytic_right` and `katoReduction_analytic_left` establish the sharp one-sided
real-analytic extensions on `[0, δ₀) × (-ε₀, ε₀)` and `(-δ₀, 0] × (-ε₀, ε₀)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_14689

open Complex Filter MeasureTheory Metric Set TauCeti TauCeti.Contour
open scoped Topology ComplexConjugate Real

/-! ### 1. Symplectic and reversible basis `ℱ` of `V_{μ,ε}` (`\label{basisF}`) -/

private theorem kIdx_ne_kPrimeIdx {p : ℕ} (hp : 2 ≤ p) : kIdx p ≠ kPrimeIdx p := by
  rw [kPrimeIdx_def]; omega

private theorem omegaStar_pos {p : ℕ} (hp : 2 ≤ p) : 0 < omegaStar p := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  rw [omegaStar_def]; nlinarith

private theorem add_muBar_ne_zero {p : ℕ} (hp : 2 ≤ p) {j : ℤ} {σ : Sign}
    (hw : omegaVal j σ (muBar p) = omegaStar p) : (j : ℝ) + muBar p ≠ 0 := fun h0 ↦ by
  have hω0 : omegaVal j σ (muBar p) = 0 := by simp [omegaVal_def, OmegaVal_def, h0]
  linarith [omegaStar_pos hp]

private theorem katoP_zero_fEig_of_sph (S : StokesWaveFamily) {p : ℕ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsph : ∀ z ∈ sphere (I * (omegaStar p : ℂ)) |r₀|,
      ∀ j' : ℤ, ∀ σ' : Sign, z ≠ I * (omegaVal j' σ' (muBar p) : ℂ))
    {j : ℤ} {σ : Sign} (hw : omegaVal j σ (muBar p) = omegaStar p) :
    katoP S p r₀ (muBar p) 0 (fEig j σ (muBar p)) = fEig j σ (muBar p) := by
  let c : ℂ := I * (omegaStar p : ℂ)
  have hcont : ContinuousOn (R0_XY (muBar p)) (Cycle.trace (circleCycle c r₀)) := by
    rw [Cycle.trace_circleCycle]; exact continuousOn_R0_XY_sphere hsph
  have hcomm := Cycle.integral_comp_comm
    (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcont hγ)
    (ContinuousLinearMap.apply ℂ YSpace (inclYX (fEig j σ (muBar p))))
  rw [katoP_def, katoP_Y_op_def, ContinuousLinearMap.comp_apply, katoP_XY_op_def, LOp_zero]
  simp only [perturbedResXY_op_self (muBar p), ← Cycle.integral_circleCycle]
  change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • (ContinuousLinearMap.apply ℂ YSpace
    (inclYX (fEig j σ (muBar p)))) (Cycle.integral (R0_XY (muBar p)) (circleCycle c r₀)) = _
  rw [← hcomm]; simp only [ContinuousLinearMap.apply_apply]
  have hcongr : Cycle.integral (fun z ↦ R0_XY (muBar p) z (inclYX (fEig j σ (muBar p))))
      (circleCycle c r₀) =
      Cycle.integral (fun z : ℂ ↦ (z - c)⁻¹ • fEig j σ (muBar p)) (circleCycle c r₀) :=
    Cycle.integral_congr fun z hz ↦ by
      rw [Cycle.trace_circleCycle] at hz; rw [R0_XY_fEig (hsph z hz) j σ, hw]
  rw [hcongr, Cycle.integral_smul_const, smul_smul]
  have hnotmem : c ∉ Cycle.trace (circleCycle c r₀) := by
    rw [Cycle.trace_circleCycle, Metric.mem_sphere, dist_self, abs_of_pos hr₀]; exact hr₀.ne
  have hwn := Cycle.windingNumber_eq_integral_of_not_mem_trace (circleCycle c r₀) hnotmem
  rw [Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by simpa using hr₀)] at hwn
  rw [← hwn, one_smul]

/-- First perturbed symplectic basis vector `f^+(μ, ε) = U(μ, ε) f_{k'}^+` (`\label{basisF}`). -/
def basisFPos (S : StokesWaveFamily) (p : ℕ) (r₀ μ ε : ℝ) : YSpace :=
  katoU S p r₀ μ ε (fEig (kPrimeIdx p) .pos (muBar p))

theorem basisFPos_def (S : StokesWaveFamily) (p : ℕ) (r₀ μ ε : ℝ) :
    basisFPos S p r₀ μ ε = katoU S p r₀ μ ε (fEig (kPrimeIdx p) .pos (muBar p)) := by rfl

/-- Second perturbed symplectic basis vector `f^-(μ, ε) = U(μ, ε) f_k^-` (`\label{basisF}`). -/
def basisFNeg (S : StokesWaveFamily) (p : ℕ) (r₀ μ ε : ℝ) : YSpace :=
  katoU S p r₀ μ ε (fEig (kIdx p) .neg (muBar p))

theorem basisFNeg_def (S : StokesWaveFamily) (p : ℕ) (r₀ μ ε : ℝ) :
    basisFNeg S p r₀ μ ε = katoU S p r₀ μ ε (fEig (kIdx p) .neg (muBar p)) := by rfl

/-- Ordered basis family `ℱ = (f^+(μ, ε), f^-(μ, ε))` of `V_{μ,ε}` (`\label{basisF}`). -/
def basisF (S : StokesWaveFamily) (p : ℕ) (r₀ μ ε : ℝ) : Fin 2 → YSpace :=
  ![basisFPos S p r₀ μ ε, basisFNeg S p r₀ μ ε]

theorem basisF_def (S : StokesWaveFamily) (p : ℕ) (r₀ μ ε : ℝ) :
    basisF S p r₀ μ ε = ![basisFPos S p r₀ μ ε, basisFNeg S p r₀ μ ε] := by rfl

@[simp] theorem basisF_zero (S : StokesWaveFamily) (p : ℕ) (r₀ μ ε : ℝ) :
    basisF S p r₀ μ ε 0 = basisFPos S p r₀ μ ε := by simp [basisF_def]

@[simp] theorem basisF_one (S : StokesWaveFamily) (p : ℕ) (r₀ μ ε : ℝ) :
    basisF S p r₀ μ ε 1 = basisFNeg S p r₀ μ ε := by simp [basisF_def]

theorem basisFPos_mem_spectralSubspaceY (S : StokesWaveFamily) {p : ℕ} (hp : 2 ≤ p)
    {r₀ μ ε : ℝ} (h : KatoSpectralAt S p r₀ μ ε) :
    basisFPos S p r₀ μ ε ∈ spectralSubspaceY S p r₀ μ ε := by
  have hmem0 : fEig (kPrimeIdx p) .pos (muBar p) ∈ spectralSubspaceY S p r₀ (muBar p) 0 :=
    spectralSubspaceY_def S p r₀ (muBar p) 0 ▸
      ⟨fEig (kPrimeIdx p) .pos (muBar p),
        katoP_zero_fEig_of_sph S h.r₀_pos h.hsph (omegaVal_kPrimeIdx_pos hp)⟩
  rw [basisFPos_def, ← SetLike.mem_coe, ← h.katoU_image_Y]
  exact Set.mem_image_of_mem _ hmem0

theorem basisFNeg_mem_spectralSubspaceY (S : StokesWaveFamily) {p : ℕ} (hp : 2 ≤ p)
    {r₀ μ ε : ℝ} (h : KatoSpectralAt S p r₀ μ ε) :
    basisFNeg S p r₀ μ ε ∈ spectralSubspaceY S p r₀ μ ε := by
  have hmem0 : fEig (kIdx p) .neg (muBar p) ∈ spectralSubspaceY S p r₀ (muBar p) 0 :=
    spectralSubspaceY_def S p r₀ (muBar p) 0 ▸
      ⟨fEig (kIdx p) .neg (muBar p),
        katoP_zero_fEig_of_sph S h.r₀_pos h.hsph (omegaVal_kIdx_neg hp)⟩
  rw [basisFNeg_def, ← SetLike.mem_coe, ← h.katoU_image_Y]
  exact Set.mem_image_of_mem _ hmem0

theorem basisF_mem_spectralSubspaceY (S : StokesWaveFamily) {p : ℕ} (hp : 2 ≤ p)
    {r₀ μ ε : ℝ} (h : KatoSpectralAt S p r₀ μ ε) (i : Fin 2) :
    basisF S p r₀ μ ε i ∈ spectralSubspaceY S p r₀ μ ε := by
  fin_cases i
  · exact basisFPos_mem_spectralSubspaceY S hp h
  · exact basisFNeg_mem_spectralSubspaceY S hp h

/-- Complex symplectic basis relations for `ℱ = {f^+(μ, ε), f^-(μ, ε)}` (`\label{basisF}`). -/
theorem sympForm_basisF (S : StokesWaveFamily) {p : ℕ} (hp : 2 ≤ p) {r₀ μ ε : ℝ}
    (h : KatoSpectralAt S p r₀ μ ε) :
    sympForm (inclYX (basisFPos S p r₀ μ ε)) (inclYX (basisFPos S p r₀ μ ε)) = -I ∧
    sympForm (inclYX (basisFNeg S p r₀ μ ε)) (inclYX (basisFNeg S p r₀ μ ε)) = I ∧
    sympForm (inclYX (basisFPos S p r₀ μ ε)) (inclYX (basisFNeg S p r₀ μ ε)) = 0 ∧
    sympForm (inclYX (basisFNeg S p r₀ μ ε)) (inclYX (basisFPos S p r₀ μ ε)) = 0 := by
  have hk' := add_muBar_ne_zero hp (omegaVal_kPrimeIdx_pos hp)
  have hk := add_muBar_ne_zero hp (omegaVal_kIdx_neg hp)
  have hne := kIdx_ne_kPrimeIdx hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [basisFPos_def, h.sympForm_katoU, sympForm_fEig hk']; simp
  · rw [basisFNeg_def, h.sympForm_katoU, sympForm_fEig hk]; simp
  · rw [basisFPos_def, basisFNeg_def, h.sympForm_katoU, sympForm_fEig hk']
    simp [hne.symm]
  · rw [basisFPos_def, basisFNeg_def, h.sympForm_katoU, sympForm_fEig hk]
    simp [hne]

/-- Reversibility of `ℱ = {f^+(μ, ε), f^-(μ, ε)}`: `ρ̄ f^+ = f^+` and `ρ̄ f^- = -f^-`. -/
theorem revRhoY_basisF (S : StokesWaveFamily) {p : ℕ} {r₀ μ ε : ℝ}
    (h : KatoSpectralAt S p r₀ μ ε) :
    revRhoY (basisFPos S p r₀ μ ε) = basisFPos S p r₀ μ ε ∧
      revRhoY (basisFNeg S p r₀ μ ε) = -basisFNeg S p r₀ μ ε := by
  refine ⟨?_, ?_⟩
  · rw [basisFPos_def, h.revRhoY_katoU, revRho_fEig_pos]
  · rw [basisFNeg_def, h.revRhoY_katoU, revRho_fEig_neg, map_neg]

theorem linearIndependent_basisF (S : StokesWaveFamily) {p : ℕ} (hp : 2 ≤ p) {r₀ μ ε : ℝ}
    (h : KatoSpectralAt S p r₀ μ ε) :
    LinearIndependent ℂ (basisF S p r₀ μ ε) := by
  obtain ⟨hpp, hnn, hpn, hnp⟩ := sympForm_basisF S hp h
  refine Fintype.linearIndependent_iff.2 fun g hg i ↦ ?_
  rw [Fin.sum_univ_two, basisF_zero, basisF_one] at hg
  have hlin := congrArg inclYX hg
  rw [map_add, map_smul, map_smul, map_zero] at hlin
  fin_cases i
  · have hpair := congrArg (sympForm · (inclYX (basisFPos S p r₀ μ ε))) hlin
    rw [sympForm_add_left, sympForm_smul_left, sympForm_smul_left, hpp, hnp, mul_zero, add_zero,
      sympForm_def, map_zero, sesqForm_zero_left] at hpair
    exact (mul_eq_zero.1 hpair).resolve_right (neg_ne_zero.2 I_ne_zero)
  · have hpair := congrArg (sympForm · (inclYX (basisFNeg S p r₀ μ ε))) hlin
    rw [sympForm_add_left, sympForm_smul_left, sympForm_smul_left, hpn, hnn, mul_zero, zero_add,
      sympForm_def, map_zero, sesqForm_zero_left] at hpair
    exact (mul_eq_zero.1 hpair).resolve_right I_ne_zero

theorem span_basisF_eq_spectralSubspaceY (S : StokesWaveFamily) {p : ℕ} (hp : 2 ≤ p)
    {r₀ μ ε : ℝ} (h : KatoSpectralAt S p r₀ μ ε) :
    Submodule.span ℂ (Set.range (basisF S p r₀ μ ε)) = spectralSubspaceY S p r₀ μ ε := by
  have : FiniteDimensional ℂ (spectralSubspaceY S p r₀ μ ε) :=
    Module.finite_of_finrank_pos (by rw [h.finrank_Y]; exact two_pos)
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨i, rfl⟩; exact basisF_mem_spectralSubspaceY S hp h i
  · rw [finrank_span_eq_card (linearIndependent_basisF S hp h), Fintype.card_fin, h.finrank_Y]

/-- `Module.Basis` on `V_{μ,ε}` formed by `ℱ = {f^+(μ, ε), f^-(μ, ε)}` (`\label{basisF}`). -/
def basisFSubspace (S : StokesWaveFamily) {p : ℕ} (hp : 2 ≤ p) {r₀ μ ε : ℝ}
    (h : KatoSpectralAt S p r₀ μ ε) :
    Module.Basis (Fin 2) ℂ (spectralSubspaceY S p r₀ μ ε) :=
  let v : Fin 2 → spectralSubspaceY S p r₀ μ ε :=
    fun i ↦ ⟨basisF S p r₀ μ ε i, basisF_mem_spectralSubspaceY S hp h i⟩
  have hli : LinearIndependent ℂ v :=
    LinearIndependent.of_comp (spectralSubspaceY S p r₀ μ ε).subtype
      (linearIndependent_basisF S hp h)
  Module.Basis.mk (v := v) hli fun u _ ↦ by
    have hu : u.1 ∈ Submodule.span ℂ (Set.range (basisF S p r₀ μ ε)) := by
      rw [span_basisF_eq_spectralSubspaceY S hp h]; exact u.2
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hu
    have hsum : ∑ i, c i • v i = u := Subtype.ext <| by
      rw [Submodule.coe_sum]; simp_rw [Submodule.coe_smul]; exact hc
    rw [← hsum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

@[simp] theorem coe_basisFSubspace (S : StokesWaveFamily) {p : ℕ} (hp : 2 ≤ p) {r₀ μ ε : ℝ}
    (h : KatoSpectralAt S p r₀ μ ε) (i : Fin 2) :
    (basisFSubspace S hp h i : YSpace) = basisF S p r₀ μ ε i := by
  simp [basisFSubspace]

/-! ### 2. Reduced operator `𝔅(μ, ε)` and matrices (`\label{Bgotico}`, `\label{tocomputematrix}`) -/

/-- Reduced self-adjoint operator `𝔅(μ, ε) = P(μ̄_p, 0)^* U(μ, ε)^* B(μ, ε) U(μ, ε) P(μ̄_p, 0)`
on `X` (`\label{Bgotico}`). -/
def kB (S : StokesWaveFamily) (p : ℕ) (r₀ μ ε : ℝ) : XSpace →L[ℂ] XSpace :=
  let T : XSpace →L[ℂ] XSpace :=
    inclYX.comp ((katoU S p r₀ μ ε).comp (katoPXY S p r₀ (muBar p) 0))
  let M : XSpace →L[ℂ] XSpace :=
    (BOp S μ ε).comp ((katoU S p r₀ μ ε).comp (katoPXY S p r₀ (muBar p) 0))
  T.adjoint.comp M

theorem kB_def (S : StokesWaveFamily) (p : ℕ) (r₀ μ ε : ℝ) :
    kB S p r₀ μ ε =
      (inclYX.comp ((katoU S p r₀ μ ε).comp (katoPXY S p r₀ (muBar p) 0))).adjoint.comp
        ((BOp S μ ε).comp ((katoU S p r₀ μ ε).comp (katoPXY S p r₀ (muBar p) 0))) := by rfl

theorem sesqForm_kB_eq (S : StokesWaveFamily) (p : ℕ) (r₀ μ ε : ℝ) {u v : YSpace}
    (hu : katoP S p r₀ (muBar p) 0 u = u) (hv : katoP S p r₀ (muBar p) 0 v = v) :
    sesqForm (kB S p r₀ μ ε (inclYX u)) (inclYX v) =
      sesqForm (BOp S μ ε (katoU S p r₀ μ ε u)) (inclYX (katoU S p r₀ μ ε v)) := by
  let T : XSpace →L[ℂ] XSpace :=
    inclYX.comp ((katoU S p r₀ μ ε).comp (katoPXY S p r₀ (muBar p) 0))
  let M : XSpace →L[ℂ] XSpace :=
    (BOp S μ ε).comp ((katoU S p r₀ μ ε).comp (katoPXY S p r₀ (muBar p) 0))
  have hPu : katoPXY S p r₀ (muBar p) 0 (inclYX u) = u := by
    rw [← ContinuousLinearMap.comp_apply, katoPXY_comp_inclYX, hu]
  have hPv : katoPXY S p r₀ (muBar p) 0 (inclYX v) = v := by
    rw [← ContinuousLinearMap.comp_apply, katoPXY_comp_inclYX, hv]
  change sesqForm (T.adjoint (M (inclYX u))) (inclYX v) = _
  rw [sesqForm_def, ContinuousLinearMap.adjoint_inner_right, ← sesqForm_def]
  simp only [T, M, ContinuousLinearMap.comp_apply, hPu, hPv]

/-- Diagonal `(0, 0)` real entry `α(μ, ε) = (𝔅(μ, ε) f_{k'}^+, f_{k'}^+)`
(`\label{tocomputematrix}`). -/
def tAlpha (S : StokesWaveFamily) (p : ℕ) (r₀ μ ε : ℝ) : ℝ :=
  (sesqForm (kB S p r₀ μ ε (inclYX (fEig (kPrimeIdx p) .pos (muBar p))))
    (inclYX (fEig (kPrimeIdx p) .pos (muBar p)))).re

theorem tAlpha_def (S : StokesWaveFamily) (p : ℕ) (r₀ μ ε : ℝ) :
    tAlpha S p r₀ μ ε =
      (sesqForm (kB S p r₀ μ ε (inclYX (fEig (kPrimeIdx p) .pos (muBar p))))
        (inclYX (fEig (kPrimeIdx p) .pos (muBar p)))).re := by rfl

/-- Off-diagonal real parameter `β(μ, ε)` satisfying
`(𝔅(μ, ε) f_k^-, f_{k'}^+) = i β(μ, ε)` (`\label{tocomputematrix}`). -/
def tBeta (S : StokesWaveFamily) (p : ℕ) (r₀ μ ε : ℝ) : ℝ :=
  (-I * sesqForm (kB S p r₀ μ ε (inclYX (fEig (kIdx p) .neg (muBar p))))
    (inclYX (fEig (kPrimeIdx p) .pos (muBar p)))).re

theorem tBeta_def (S : StokesWaveFamily) (p : ℕ) (r₀ μ ε : ℝ) :
    tBeta S p r₀ μ ε =
      (-I * sesqForm (kB S p r₀ μ ε (inclYX (fEig (kIdx p) .neg (muBar p))))
        (inclYX (fEig (kPrimeIdx p) .pos (muBar p)))).re := by rfl

/-- Diagonal `(1, 1)` real entry `γ(μ, ε) = (𝔅(μ, ε) f_k^-, f_k^-)` (`\label{tocomputematrix}`). -/
def tGamma (S : StokesWaveFamily) (p : ℕ) (r₀ μ ε : ℝ) : ℝ :=
  (sesqForm (kB S p r₀ μ ε (inclYX (fEig (kIdx p) .neg (muBar p))))
    (inclYX (fEig (kIdx p) .neg (muBar p)))).re

theorem tGamma_def (S : StokesWaveFamily) (p : ℕ) (r₀ μ ε : ℝ) :
    tGamma S p r₀ μ ε =
      (sesqForm (kB S p r₀ μ ε (inclYX (fEig (kIdx p) .neg (muBar p))))
        (inclYX (fEig (kIdx p) .neg (muBar p)))).re := by rfl

theorem sesqForm_kB_eq_BOp_basisF (S : StokesWaveFamily) {p : ℕ} (hp : 2 ≤ p) {r₀ μ ε : ℝ}
    (h : KatoSpectralAt S p r₀ μ ε) :
    sesqForm (kB S p r₀ μ ε (inclYX (fEig (kPrimeIdx p) .pos (muBar p))))
        (inclYX (fEig (kPrimeIdx p) .pos (muBar p))) =
      sesqForm (BOp S μ ε (basisFPos S p r₀ μ ε)) (inclYX (basisFPos S p r₀ μ ε)) ∧
    sesqForm (kB S p r₀ μ ε (inclYX (fEig (kIdx p) .neg (muBar p))))
        (inclYX (fEig (kPrimeIdx p) .pos (muBar p))) =
      sesqForm (BOp S μ ε (basisFNeg S p r₀ μ ε)) (inclYX (basisFPos S p r₀ μ ε)) ∧
    sesqForm (kB S p r₀ μ ε (inclYX (fEig (kPrimeIdx p) .pos (muBar p))))
        (inclYX (fEig (kIdx p) .neg (muBar p))) =
      sesqForm (BOp S μ ε (basisFPos S p r₀ μ ε)) (inclYX (basisFNeg S p r₀ μ ε)) ∧
    sesqForm (kB S p r₀ μ ε (inclYX (fEig (kIdx p) .neg (muBar p))))
        (inclYX (fEig (kIdx p) .neg (muBar p))) =
      sesqForm (BOp S μ ε (basisFNeg S p r₀ μ ε)) (inclYX (basisFNeg S p r₀ μ ε)) := by
  have hp1 := katoP_zero_fEig_of_sph S h.r₀_pos h.hsph (omegaVal_kPrimeIdx_pos hp)
  have hp2 := katoP_zero_fEig_of_sph S h.r₀_pos h.hsph (omegaVal_kIdx_neg hp)
  exact ⟨sesqForm_kB_eq S p r₀ μ ε hp1 hp1, sesqForm_kB_eq S p r₀ μ ε hp2 hp1,
    sesqForm_kB_eq S p r₀ μ ε hp1 hp2, sesqForm_kB_eq S p r₀ μ ε hp2 hp2⟩

theorem sesqForm_kB_diag_im (S : StokesWaveFamily) {p : ℕ} (hp : 2 ≤ p) {r₀ μ ε : ℝ}
    (h : KatoSpectralAt S p r₀ μ ε) :
    (sesqForm (kB S p r₀ μ ε (inclYX (fEig (kPrimeIdx p) .pos (muBar p))))
      (inclYX (fEig (kPrimeIdx p) .pos (muBar p)))).im = 0 ∧
    (sesqForm (kB S p r₀ μ ε (inclYX (fEig (kIdx p) .neg (muBar p))))
      (inclYX (fEig (kIdx p) .neg (muBar p)))).im = 0 := by
  obtain ⟨h00, -, -, h11⟩ := sesqForm_kB_eq_BOp_basisF S hp h
  have hreal (u : YSpace) : (sesqForm (BOp S μ ε u) (inclYX u)).im = 0 :=
    Complex.conj_eq_iff_im.1 <| by
      rw [← Complex.star_def, ← sesqForm_symm, sesqForm_BOp]
  exact ⟨h00 ▸ hreal _, h11 ▸ hreal _⟩

theorem sesqForm_kB_offdiag_re (S : StokesWaveFamily) {p : ℕ} (hp : 2 ≤ p) {r₀ μ ε : ℝ}
    (h : KatoSpectralAt S p r₀ μ ε) :
    (sesqForm (kB S p r₀ μ ε (inclYX (fEig (kIdx p) .neg (muBar p))))
      (inclYX (fEig (kPrimeIdx p) .pos (muBar p)))).re = 0 ∧
    (sesqForm (kB S p r₀ μ ε (inclYX (fEig (kPrimeIdx p) .pos (muBar p))))
      (inclYX (fEig (kIdx p) .neg (muBar p)))).re = 0 := by
  obtain ⟨-, h01, h10, -⟩ := sesqForm_kB_eq_BOp_basisF S hp h
  obtain ⟨hrev1, hrev2⟩ := revRhoY_basisF S h
  have hstar : star (sesqForm (BOp S μ ε (basisFNeg S p r₀ μ ε))
      (inclYX (basisFPos S p r₀ μ ε))) =
      -sesqForm (BOp S μ ε (basisFNeg S p r₀ μ ε)) (inclYX (basisFPos S p r₀ μ ε)) := by
    rw [← sesqForm_revRhoX, ← BOp_revRhoY, hrev2, map_neg, ← inclYX_revRhoY, hrev1,
      sesqForm_neg_left]
  have hre01 : (sesqForm (BOp S μ ε (basisFNeg S p r₀ μ ε))
      (inclYX (basisFPos S p r₀ μ ε))).re = 0 := by
    have hre := congrArg Complex.re hstar
    simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
    linarith
  have hconj : sesqForm (BOp S μ ε (basisFPos S p r₀ μ ε)) (inclYX (basisFNeg S p r₀ μ ε)) =
      star (sesqForm (BOp S μ ε (basisFNeg S p r₀ μ ε))
        (inclYX (basisFPos S p r₀ μ ε))) := by
    rw [← sesqForm_symm, sesqForm_BOp]
  refine ⟨h01 ▸ hre01, h10 ▸ ?_⟩
  rw [hconj, Complex.star_def, Complex.conj_re, hre01]

theorem sesqForm_kB_entries (S : StokesWaveFamily) {p : ℕ} (hp : 2 ≤ p) {r₀ μ ε : ℝ}
    (h : KatoSpectralAt S p r₀ μ ε) :
    sesqForm (kB S p r₀ μ ε (inclYX (fEig (kPrimeIdx p) .pos (muBar p))))
        (inclYX (fEig (kPrimeIdx p) .pos (muBar p))) = (tAlpha S p r₀ μ ε : ℂ) ∧
    sesqForm (kB S p r₀ μ ε (inclYX (fEig (kIdx p) .neg (muBar p))))
        (inclYX (fEig (kPrimeIdx p) .pos (muBar p))) = I * (tBeta S p r₀ μ ε : ℂ) ∧
    sesqForm (kB S p r₀ μ ε (inclYX (fEig (kPrimeIdx p) .pos (muBar p))))
        (inclYX (fEig (kIdx p) .neg (muBar p))) = -I * (tBeta S p r₀ μ ε : ℂ) ∧
    sesqForm (kB S p r₀ μ ε (inclYX (fEig (kIdx p) .neg (muBar p))))
        (inclYX (fEig (kIdx p) .neg (muBar p))) = (tGamma S p r₀ μ ε : ℂ) := by
  obtain ⟨him00, him11⟩ := sesqForm_kB_diag_im S hp h
  obtain ⟨hre01, -⟩ := sesqForm_kB_offdiag_re S hp h
  obtain ⟨h00, h01, h10, h11⟩ := sesqForm_kB_eq_BOp_basisF S hp h
  have e01 : sesqForm (kB S p r₀ μ ε (inclYX (fEig (kIdx p) .neg (muBar p))))
      (inclYX (fEig (kPrimeIdx p) .pos (muBar p))) = I * (tBeta S p r₀ μ ε : ℂ) := by
    apply Complex.ext <;> simp [tBeta_def, hre01]
  have e10 : sesqForm (kB S p r₀ μ ε (inclYX (fEig (kPrimeIdx p) .pos (muBar p))))
      (inclYX (fEig (kIdx p) .neg (muBar p))) = -I * (tBeta S p r₀ μ ε : ℂ) := by
    have hconj : sesqForm (BOp S μ ε (basisFPos S p r₀ μ ε)) (inclYX (basisFNeg S p r₀ μ ε)) =
        star (sesqForm (BOp S μ ε (basisFNeg S p r₀ μ ε))
          (inclYX (basisFPos S p r₀ μ ε))) := by
      rw [← sesqForm_symm, sesqForm_BOp]
    rw [h10, hconj, ← h01, e01, star_mul, Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal, mul_comm]
  exact ⟨Complex.ext (by simp [tAlpha_def]) (by simp [him00]), e01, e10,
    Complex.ext (by simp [tGamma_def]) (by simp [him11])⟩

/-- Canonical `2 × 2` symplectic matrix `J̃ = diag(-i, i)` (`\label{tocomputematrix}`). -/
def tJ : Matrix (Fin 2) (Fin 2) ℂ := !![-I, 0; 0, I]

theorem tJ_def : tJ = !![-I, 0; 0, I] := by rfl

/-- Reduced Hermitian `2 × 2` matrix `B̃(μ, ε)` (`\label{tocomputematrix}`). -/
def tB (S : StokesWaveFamily) (p : ℕ) (r₀ μ ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(tAlpha S p r₀ μ ε : ℂ), I * (tBeta S p r₀ μ ε : ℂ);
    -I * (tBeta S p r₀ μ ε : ℂ), (tGamma S p r₀ μ ε : ℂ)]

theorem tB_def (S : StokesWaveFamily) (p : ℕ) (r₀ μ ε : ℝ) :
    tB S p r₀ μ ε = !![(tAlpha S p r₀ μ ε : ℂ), I * (tBeta S p r₀ μ ε : ℂ);
      -I * (tBeta S p r₀ μ ε : ℂ), (tGamma S p r₀ μ ε : ℂ)] := by rfl

/-- Reduced Hamiltonian-reversible `2 × 2` matrix `L̃(μ, ε) = J̃ B̃(μ, ε)`
(`\label{tocomputematrix}`). -/
def tL (S : StokesWaveFamily) (p : ℕ) (r₀ μ ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  tJ * tB S p r₀ μ ε

theorem tL_def (S : StokesWaveFamily) (p : ℕ) (r₀ μ ε : ℝ) :
    tL S p r₀ μ ε = tJ * tB S p r₀ μ ε := by rfl

theorem tL_eq (S : StokesWaveFamily) (p : ℕ) (r₀ μ ε : ℝ) :
    tL S p r₀ μ ε =
      !![-(I * (tAlpha S p r₀ μ ε : ℂ)), (tBeta S p r₀ μ ε : ℂ);
        (tBeta S p r₀ μ ε : ℂ), I * (tGamma S p r₀ μ ε : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tL_def, tJ_def, tB_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
    · ring_nf; simp [I_sq]

/-! ### 3. Matrix representation of `L_{μ,ε}` on `V_{μ,ε}` -/

/-- Restriction of `L_{μ,ε}` to the `L_{μ,ε}`-invariant spectral subspace `V_{μ,ε}`. -/
def restrictedLOp (S : StokesWaveFamily) {p : ℕ} {r₀ μ ε : ℝ} (h : KatoSpectralAt S p r₀ μ ε) :
    spectralSubspaceY S p r₀ μ ε →ₗ[ℂ] spectralSubspaceY S p r₀ μ ε where
  toFun u := ⟨(h.invariant_LOp u.1 u.2).choose, (h.invariant_LOp u.1 u.2).choose_spec.1⟩
  map_add' u v := Subtype.ext <| inclYX_injective <| by
    have huv := (h.invariant_LOp (u + v).1 (u + v).2).choose_spec.2
    have hu := (h.invariant_LOp u.1 u.2).choose_spec.2
    have hv := (h.invariant_LOp v.1 v.2).choose_spec.2
    change inclYX (h.invariant_LOp (u + v).1 (u + v).2).choose =
      inclYX ((h.invariant_LOp u.1 u.2).choose + (h.invariant_LOp v.1 v.2).choose)
    rw [← huv, map_add, ← hu, ← hv, Submodule.coe_add, map_add]
  map_smul' c u := Subtype.ext <| inclYX_injective <| by
    have hcu := (h.invariant_LOp (c • u).1 (c • u).2).choose_spec.2
    have hu := (h.invariant_LOp u.1 u.2).choose_spec.2
    rw [RingHom.id_apply]
    change inclYX (h.invariant_LOp (c • u).1 (c • u).2).choose =
      inclYX (c • (h.invariant_LOp u.1 u.2).choose)
    rw [← hcu, map_smul, ← hu, Submodule.coe_smul, map_smul]

@[simp] theorem inclYX_restrictedLOp (S : StokesWaveFamily) {p : ℕ} {r₀ μ ε : ℝ}
    (h : KatoSpectralAt S p r₀ μ ε) (u : spectralSubspaceY S p r₀ μ ε) :
    inclYX (restrictedLOp S h u : YSpace) = LOp S μ ε u.1 :=
  (h.invariant_LOp u.1 u.2).choose_spec.2.symm

/-- Matrix representation of `L_{μ,ε}|_{V_{μ,ε}}` in the symplectic basis `ℱ`
(`\label{tocomputematrix}`). -/
theorem matrix_rep_LOp (S : StokesWaveFamily) {p : ℕ} (hp : 2 ≤ p) {r₀ μ ε : ℝ}
    (h : KatoSpectralAt S p r₀ μ ε) :
    LinearMap.toMatrix (basisFSubspace S hp h) (basisFSubspace S hp h) (restrictedLOp S h) =
      tL S p r₀ μ ε := by
  let b := basisFSubspace S hp h
  obtain ⟨hpp, hnn, hpn, hnp⟩ := sympForm_basisF S hp h
  obtain ⟨e00, e01, e10, e11⟩ := sesqForm_kB_entries S hp h
  obtain ⟨b00, b01, b10, b11⟩ := sesqForm_kB_eq_BOp_basisF S hp h
  have hsymp_LOp (u v : YSpace) :
      sympForm (LOp S μ ε u) (inclYX v) = -sesqForm (BOp S μ ε u) (inclYX v) := by
    rw [LOp_def, sympForm_def, ContinuousLinearMap.comp_apply, cJX_apply_cJX, sesqForm_neg_left]
  ext i j
  rw [LinearMap.toMatrix_apply, tL_eq]
  have hw (j : Fin 2) : (b.repr (restrictedLOp S h (b j))) 0 • inclYX (basisFPos S p r₀ μ ε) +
      (b.repr (restrictedLOp S h (b j))) 1 • inclYX (basisFNeg S p r₀ μ ε) =
      LOp S μ ε (b j : YSpace) := by
    have hsum := congrArg (fun x : spectralSubspaceY S p r₀ μ ε ↦ inclYX (x : YSpace))
      (b.sum_repr (restrictedLOp S h (b j)))
    rwa [inclYX_restrictedLOp, Submodule.coe_sum, Fin.sum_univ_two, map_add,
      Submodule.coe_smul, Submodule.coe_smul, map_smul, map_smul, coe_basisFSubspace,
      coe_basisFSubspace, basisF_zero, basisF_one] at hsum
  have hcol0 (j : Fin 2) : (b.repr (restrictedLOp S h (b j))) 0 =
      -I * sesqForm (BOp S μ ε (b j : YSpace)) (inclYX (basisFPos S p r₀ μ ε)) := by
    have hp0 := congrArg (sympForm · (inclYX (basisFPos S p r₀ μ ε))) (hw j)
    rw [sympForm_add_left, sympForm_smul_left, sympForm_smul_left, hpp, hnp, mul_zero, add_zero,
      hsymp_LOp] at hp0
    linear_combination I * hp0 + (b.repr (restrictedLOp S h (b j))) 0 * I_sq
  have hcol1 (j : Fin 2) : (b.repr (restrictedLOp S h (b j))) 1 =
      I * sesqForm (BOp S μ ε (b j : YSpace)) (inclYX (basisFNeg S p r₀ μ ε)) := by
    have hp1 := congrArg (sympForm · (inclYX (basisFNeg S p r₀ μ ε))) (hw j)
    rw [sympForm_add_left, sympForm_smul_left, sympForm_smul_left, hpn, hnn, mul_zero, zero_add,
      hsymp_LOp] at hp1
    linear_combination -I * hp1 + (b.repr (restrictedLOp S h (b j))) 1 * I_sq
  revert i j
  simp only [Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · change (b.repr (restrictedLOp S h (b 0))) 0 = _
    rw [hcol0 0, coe_basisFSubspace, basisF_zero, ← b00, e00]; simp [neg_mul]
  · change (b.repr (restrictedLOp S h (b 1))) 0 = _
    rw [hcol0 1, coe_basisFSubspace, basisF_one, ← b01, e01]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring_nf; simp [I_sq]
  · change (b.repr (restrictedLOp S h (b 0))) 1 = _
    rw [hcol1 0, coe_basisFSubspace, basisF_zero, ← b10, e10]
    simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring_nf; simp [I_sq]
  · change (b.repr (restrictedLOp S h (b 1))) 1 = _
    rw [hcol1 1, coe_basisFSubspace, basisF_one, ← b11, e11]; simp

/-! ### 4. Real-analyticity of `α(μ, ε), β(μ, ε), γ(μ, ε)` -/

private def sesqFormBL : XSpace →L[ℝ] XSpace →L[ℝ] ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun f ↦
        { toFun := fun g ↦ sesqForm f g
          map_add' := fun _ _ ↦ sesqForm_add_right _ _ _
          map_smul' := fun r x ↦ by
            simp only [RingHom.id_apply, ← Complex.coe_smul, sesqForm_smul_right,
              Complex.star_def, Complex.conj_ofReal, smul_eq_mul] }
      map_add' := fun _ _ ↦ by ext x; exact sesqForm_add_left _ _ _
      map_smul' := fun r f ↦ by
        ext x; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          ← Complex.coe_smul, sesqForm_smul_left, smul_eq_mul, RingHom.id_apply] }
    1 fun f g ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, sesqForm_def]
      exact (norm_inner_le_norm g f).trans_eq (mul_comm _ _)

private theorem analyticOnNhd_tMatrix_of_complexification (S : StokesWaveFamily)
    (LC : ℂ → ℂ → (YSpace →L[ℂ] XSpace)) {p : ℕ} (hp : 2 ≤ p) {r₀ : ℝ}
    (hr₀ : IsSpectralGapRadius p r₀)
    (hLC : AnalyticAt ℂ (fun z : ℂ × ℂ ↦ LC z.1 z.2) ((muBar p : ℂ), 0))
    (hLC0 : LC (muBar p : ℂ) 0 = L0 (muBar p)) :
    ∃ ρ > (0 : ℝ), ∃ αC βC γC : ℝ × ℝ → ℝ,
      AnalyticAt ℝ αC (muBar p, 0) ∧ AnalyticAt ℝ βC (muBar p, 0) ∧
      AnalyticAt ℝ γC (muBar p, 0) ∧ AnalyticOnNhd ℝ αC (Metric.ball (muBar p, 0) ρ) ∧
      AnalyticOnNhd ℝ βC (Metric.ball (muBar p, 0) ρ) ∧
      AnalyticOnNhd ℝ γC (Metric.ball (muBar p, 0) ρ) ∧
      ∀ μ ε : ℝ, (μ, ε) ∈ Metric.ball (muBar p, 0) ρ → LC (μ : ℂ) (ε : ℂ) = LOp S μ ε →
        αC (μ, ε) = tAlpha S p r₀ μ ε ∧ βC (μ, ε) = tBeta S p r₀ μ ε ∧
        γC (μ, ε) = tGamma S p r₀ μ ε ∧ KatoSpectralAt S p r₀ μ ε := by
  obtain ⟨ρ₁, hρ₁, -, haUC, -, -, hpts⟩ := kato_of_complexification S LC hp hr₀ hLC hLC0
  obtain ⟨ρ₂, hρ₂, haLC_ball⟩ := Metric.eventually_nhds_iff.1 hLC.eventually_analyticAt
  let ρ := min ρ₁ ρ₂
  have hρ : 0 < ρ := lt_min hρ₁ hρ₂
  let emb : ℝ × ℝ →L[ℝ] ℂ × ℂ := Complex.ofRealCLM.prodMap Complex.ofRealCLM
  let BC (z : ℂ × ℂ) : YSpace →L[ℂ] XSpace := (-cJX).comp (LC z.1 z.2)
  let UC (z : ℂ × ℂ) : YSpace →L[ℂ] YSpace := katoU_Y LC p r₀ z.1 z.2
  let entryC (u v : YSpace) (q : ℝ × ℝ) : ℂ :=
    sesqForm (BC ((q.1 : ℂ), (q.2 : ℂ)) (UC ((q.1 : ℂ), (q.2 : ℂ)) u))
      (inclYX (UC ((q.1 : ℂ), (q.2 : ℂ)) v))
  have ha_entry (u v : YSpace) : AnalyticOnNhd ℝ (entryC u v) (Metric.ball (muBar p, 0) ρ) := by
    intro q hq
    have hzmem : emb q ∈ Metric.ball ((muBar p : ℂ), 0) ρ := by
      simpa [emb, Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Complex.dist_eq,
        ← Complex.ofReal_sub] using hq
    have haLC_z : AnalyticAt ℂ (fun z : ℂ × ℂ ↦ LC z.1 z.2) (emb q) :=
      haLC_ball (Metric.mem_ball.1 (Metric.ball_subset_ball (min_le_right _ _) hzmem))
    have haUC_z : AnalyticAt ℂ UC (emb q) :=
      haUC (emb q) (Metric.ball_subset_ball (min_le_left _ _) hzmem)
    have haBC_z : AnalyticAt ℂ BC (emb q) :=
      ((ContinuousLinearMap.compL ℂ YSpace XSpace XSpace (-cJX)).analyticAt _).comp haLC_z
    have haL_z : AnalyticAt ℂ (fun z : ℂ × ℂ ↦ (BC z) (UC z u)) (emb q) :=
      ((ContinuousLinearMap.apply ℂ XSpace).analyticAt_bilinear _).comp₂
        (((ContinuousLinearMap.apply ℂ YSpace u).analyticAt _).comp haUC_z) haBC_z
    have haR_z : AnalyticAt ℂ (fun z : ℂ × ℂ ↦ inclYX (UC z v)) (emb q) :=
      (inclYX.analyticAt _).comp (((ContinuousLinearMap.apply ℂ YSpace v).analyticAt _).comp haUC_z)
    exact ((sesqFormBL.analyticAt_bilinear _).comp₂
      (haL_z.restrictScalars.fun_comp (emb.analyticAt q))
      (haR_z.restrictScalars.fun_comp (emb.analyticAt q)))
  let f₁ := fEig (kPrimeIdx p) .pos (muBar p)
  let f₂ := fEig (kIdx p) .neg (muBar p)
  let αC : ℝ × ℝ → ℝ := fun q ↦ (entryC f₁ f₁ q).re
  let βC : ℝ × ℝ → ℝ := fun q ↦ (-I * entryC f₂ f₁ q).re
  let γC : ℝ × ℝ → ℝ := fun q ↦ (entryC f₂ f₂ q).re
  have haα : AnalyticOnNhd ℝ αC (Metric.ball (muBar p, 0) ρ) :=
    fun q hq ↦ (Complex.reCLM.analyticAt _).comp (ha_entry f₁ f₁ q hq)
  have haβ : AnalyticOnNhd ℝ βC (Metric.ball (muBar p, 0) ρ) :=
    fun q hq ↦ (Complex.reCLM.analyticAt _).comp (analyticAt_const.mul (ha_entry f₂ f₁ q hq))
  have haγ : AnalyticOnNhd ℝ γC (Metric.ball (muBar p, 0) ρ) :=
    fun q hq ↦ (Complex.reCLM.analyticAt _).comp (ha_entry f₂ f₂ q hq)
  refine ⟨ρ, hρ, αC, βC, γC, haα _ (Metric.mem_ball_self hρ), haβ _ (Metric.mem_ball_self hρ),
    haγ _ (Metric.mem_ball_self hρ), haα, haβ, haγ, fun μ ε hmem heqL ↦ ?_⟩
  obtain ⟨-, -, heqU, hspec⟩ := hpts μ ε (Metric.ball_subset_ball (min_le_left _ _) hmem) heqL
  have hB_eq : BC ((μ : ℂ), (ε : ℂ)) = BOp S μ ε := by
    dsimp only [BC]; rw [heqL, BOp_eq_neg_cJX_comp_LOp]
  have hU_eq : UC ((μ : ℂ), (ε : ℂ)) = katoU S p r₀ μ ε := heqU
  have hp1 := katoP_zero_fEig_of_sph S hspec.r₀_pos hspec.hsph (omegaVal_kPrimeIdx_pos hp)
  have hp2 := katoP_zero_fEig_of_sph S hspec.r₀_pos hspec.hsph (omegaVal_kIdx_neg hp)
  have he11 : entryC f₁ f₁ (μ, ε) = sesqForm (kB S p r₀ μ ε (inclYX f₁)) (inclYX f₁) := by
    dsimp only [entryC]; rw [hB_eq, hU_eq, ← sesqForm_kB_eq S p r₀ μ ε hp1 hp1]
  have he21 : entryC f₂ f₁ (μ, ε) = sesqForm (kB S p r₀ μ ε (inclYX f₂)) (inclYX f₁) := by
    dsimp only [entryC]; rw [hB_eq, hU_eq, ← sesqForm_kB_eq S p r₀ μ ε hp2 hp1]
  have he22 : entryC f₂ f₂ (μ, ε) = sesqForm (kB S p r₀ μ ε (inclYX f₂)) (inclYX f₂) := by
    dsimp only [entryC]; rw [hB_eq, hU_eq, ← sesqForm_kB_eq S p r₀ μ ε hp2 hp2]
  exact ⟨by simp [αC, he11, tAlpha_def, f₁], by simp [βC, he21, tBeta_def, f₁, f₂],
    by simp [γC, he22, tGamma_def, f₂], hspec⟩

/-- Two-sided real-analyticity of `α, β, γ` at `(μ̄_p, 0)` for even `p ≥ 2` (`μ̄_p = 1/4 ∉ ℤ`). -/
theorem katoReduction_analytic_even (S : StokesWaveFamily) {p : ℕ} (hp : 2 ≤ p) (hev : Even p)
    {r₀ : ℝ} (hr₀ : IsSpectralGapRadius p r₀) :
    ∃ δ > (0 : ℝ),
      AnalyticAt ℝ (fun q : ℝ × ℝ ↦ tAlpha S p r₀ q.1 q.2) (muBar p, 0) ∧
      AnalyticAt ℝ (fun q : ℝ × ℝ ↦ tBeta S p r₀ q.1 q.2) (muBar p, 0) ∧
      AnalyticAt ℝ (fun q : ℝ × ℝ ↦ tGamma S p r₀ q.1 q.2) (muBar p, 0) ∧
      AnalyticOnNhd ℝ (fun q : ℝ × ℝ ↦ tAlpha S p r₀ q.1 q.2) (Metric.ball (muBar p, 0) δ) ∧
      AnalyticOnNhd ℝ (fun q : ℝ × ℝ ↦ tBeta S p r₀ q.1 q.2) (Metric.ball (muBar p, 0) δ) ∧
      AnalyticOnNhd ℝ (fun q : ℝ × ℝ ↦ tGamma S p r₀ q.1 q.2) (Metric.ball (muBar p, 0) δ) ∧
      ∀ μ ε : ℝ, |μ - muBar p| < δ → |ε| < δ → KatoSpectralAt S p r₀ μ ε := by
  have hnotInt : muBar p ∉ Set.range (Int.cast : ℤ → ℝ) := by
    rintro ⟨n, hn⟩; simp only [muBar_def, hev, ↓reduceIte] at hn
    have h1 : (4 * n : ℤ) = 1 := by exact_mod_cast (by linarith : (4 * (n : ℝ)) = 1)
    omega
  obtain ⟨ρ, hρ, αC, βC, γC, -, -, -, haα, haβ, haγ, hpts⟩ :=
    analyticOnNhd_tMatrix_of_complexification S (LOpC_of_notInt S (muBar p)) hp hr₀
      (analyticAt_LOpC_of_notInt S (muBar p)) (LOpC_of_notInt_self S (muBar p))
  obtain ⟨r₆, hr₆, heq_L⟩ := Metric.eventually_nhds_iff.1 (LOpC_of_notInt_eq_LOp S hnotInt)
  let δ := min ρ r₆
  have hδ : 0 < δ := lt_min hρ hr₆
  have heq_ball : ∀ q ∈ Metric.ball (muBar p, 0) δ,
      αC q = tAlpha S p r₀ q.1 q.2 ∧ βC q = tBeta S p r₀ q.1 q.2 ∧
      γC q = tGamma S p r₀ q.1 q.2 ∧ KatoSpectralAt S p r₀ q.1 q.2 := fun q hq ↦
    hpts q.1 q.2 (Metric.ball_subset_ball (min_le_left _ _) hq)
      (heq_L (Metric.ball_subset_ball (min_le_right _ _) hq))
  have haα' : AnalyticOnNhd ℝ (fun q : ℝ × ℝ ↦ tAlpha S p r₀ q.1 q.2)
      (Metric.ball (muBar p, 0) δ) :=
    (haα.mono (Metric.ball_subset_ball (min_le_left _ _))).congr Metric.isOpen_ball
      (fun _ hq ↦ (heq_ball _ hq).1)
  have haβ' : AnalyticOnNhd ℝ (fun q : ℝ × ℝ ↦ tBeta S p r₀ q.1 q.2)
      (Metric.ball (muBar p, 0) δ) :=
    (haβ.mono (Metric.ball_subset_ball (min_le_left _ _))).congr Metric.isOpen_ball
      (fun _ hq ↦ (heq_ball _ hq).2.1)
  have haγ' : AnalyticOnNhd ℝ (fun q : ℝ × ℝ ↦ tGamma S p r₀ q.1 q.2)
      (Metric.ball (muBar p, 0) δ) :=
    (haγ.mono (Metric.ball_subset_ball (min_le_left _ _))).congr Metric.isOpen_ball
      (fun _ hq ↦ (heq_ball _ hq).2.2.1)
  refine ⟨δ, hδ, haα' _ (Metric.mem_ball_self hδ), haβ' _ (Metric.mem_ball_self hδ),
    haγ' _ (Metric.mem_ball_self hδ), haα', haβ', haγ', fun μ ε hμ hε ↦ (heq_ball (μ, ε) ?_).2.2.2⟩
  simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff] using ⟨hμ, hε⟩

/-- Right-sided real-analytic extensions of `α, β, γ` at `0` for odd `p ≥ 3`, agreeing with
`tAlpha, tBeta, tGamma` on `[0, δ₀) × (-ε₀, ε₀)`. -/
theorem katoReduction_analytic_right (S : StokesWaveFamily) {p : ℕ} (hp : 3 ≤ p) (hodd : Odd p)
    {r₀ : ℝ} (hr₀ : IsSpectralGapRadius p r₀) :
    ∃ δ₀ > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ αR βR γR : ℝ × ℝ → ℝ,
      AnalyticAt ℝ αR 0 ∧ AnalyticAt ℝ βR 0 ∧ AnalyticAt ℝ γR 0 ∧
      AnalyticOnNhd ℝ αR (Metric.ball 0 ρ) ∧ AnalyticOnNhd ℝ βR (Metric.ball 0 ρ) ∧
      AnalyticOnNhd ℝ γR (Metric.ball 0 ρ) ∧
      ∀ μ ε : ℝ, 0 ≤ μ → μ < δ₀ → |ε| < ε₀ →
        αR (μ, ε) = tAlpha S p r₀ μ ε ∧ βR (μ, ε) = tBeta S p r₀ μ ε ∧
        γR (μ, ε) = tGamma S p r₀ μ ε ∧ KatoSpectralAt S p r₀ μ ε := by
  have hmu0 : muBar p = 0 := by simp [muBar_def, Nat.not_even_iff_odd.2 hodd]
  obtain ⟨ρ, hρ, αR, βR, γR, haα0, haβ0, haγ0, haα, haβ, haγ, hpts⟩ :=
    analyticOnNhd_tMatrix_of_complexification S (LOpC_right S) (by omega) hr₀
      (by rw [hmu0, Complex.ofReal_zero]; exact analyticAt_LOpC_right S)
      (by rw [hmu0, Complex.ofReal_zero]; exact LOpC_right_zero S)
  obtain ⟨ε₁, hε₁, heqL⟩ := LOpC_right_eq_LOp S
  rw [hmu0] at haα0 haβ0 haγ0 haα haβ haγ hpts
  refine ⟨min ρ 1, lt_min hρ one_pos, min ρ ε₁, lt_min hρ hε₁, ρ, hρ, αR, βR, γR,
    haα0, haβ0, haγ0, haα, haβ, haγ, fun μ ε hμ0 hμd hεd ↦ hpts μ ε (by
      simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_of_nonneg hμ0] using
        ⟨hμd.trans_le (min_le_left _ _), hεd.trans_le (min_le_left _ _)⟩)
      (heqL μ ⟨hμ0, hμd.le.trans (min_le_right _ _)⟩ ε (hεd.trans_le (min_le_right _ _)))⟩

/-- Left-sided real-analytic extensions of `α, β, γ` at `0` for odd `p ≥ 3`, agreeing with
`tAlpha, tBeta, tGamma` on `(-δ₀, 0] × (-ε₀, ε₀)`. -/
theorem katoReduction_analytic_left (S : StokesWaveFamily) {p : ℕ} (hp : 3 ≤ p) (hodd : Odd p)
    {r₀ : ℝ} (hr₀ : IsSpectralGapRadius p r₀) :
    ∃ δ₀ > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ αL βL γL : ℝ × ℝ → ℝ,
      AnalyticAt ℝ αL 0 ∧ AnalyticAt ℝ βL 0 ∧ AnalyticAt ℝ γL 0 ∧
      AnalyticOnNhd ℝ αL (Metric.ball 0 ρ) ∧ AnalyticOnNhd ℝ βL (Metric.ball 0 ρ) ∧
      AnalyticOnNhd ℝ γL (Metric.ball 0 ρ) ∧
      ∀ μ ε : ℝ, -δ₀ < μ → μ ≤ 0 → |ε| < ε₀ →
        αL (μ, ε) = tAlpha S p r₀ μ ε ∧ βL (μ, ε) = tBeta S p r₀ μ ε ∧
        γL (μ, ε) = tGamma S p r₀ μ ε ∧ KatoSpectralAt S p r₀ μ ε := by
  have hmu0 : muBar p = 0 := by simp [muBar_def, Nat.not_even_iff_odd.2 hodd]
  obtain ⟨ρ, hρ, αL, βL, γL, haα0, haβ0, haγ0, haα, haβ, haγ, hpts⟩ :=
    analyticOnNhd_tMatrix_of_complexification S (LOpC_left S) (by omega) hr₀
      (by rw [hmu0, Complex.ofReal_zero]; exact analyticAt_LOpC_left S)
      (by rw [hmu0, Complex.ofReal_zero]; exact LOpC_left_zero S)
  obtain ⟨ε₁, hε₁, heqL⟩ := LOpC_left_eq_LOp S
  rw [hmu0] at haα0 haβ0 haγ0 haα haβ haγ hpts
  refine ⟨min ρ 1, lt_min hρ one_pos, min ρ ε₁, lt_min hρ hε₁, ρ, hρ, αL, βL, γL,
    haα0, haβ0, haγ0, haα, haβ, haγ, fun μ ε hμd hμ0 hεd ↦ hpts μ ε (by
      simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_of_nonpos hμ0] using
        ⟨by linarith [min_le_left ρ 1], hεd.trans_le (min_le_left _ _)⟩)
      (heqL μ ⟨by linarith [min_le_right ρ 1], hμ0⟩ ε (hεd.trans_le (min_le_right _ _)))⟩

/-! ### 5. Unperturbed evaluation `B̃(μ, 0)` (`\label{bmuzero}`) -/

private theorem single_eq_sum_fEig {j : ℤ} {μ : ℝ} (hj : (j : ℝ) + μ ≠ 0) (v : E2) :
    ∃ α β : ℂ, CircleSobolev.single j v = α • fEig j .pos μ + β • fEig j .neg μ := by
  let Ω := OmegaVal j μ
  have hOm : 0 < Ω := by dsimp only [Ω]; rw [OmegaVal_def]; exact Real.sqrt_pos.2 (abs_pos.2 hj)
  let r := Real.sqrt (2 * Ω)
  have hr0 : r ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hr2 : ((r / 2 : ℝ) : ℂ) * ((1 / r : ℝ) : ℂ) = 1 / 2 := by
    simpa using congrArg Complex.ofReal (by field_simp [hr0] : (r / 2) * (1 / r) = 1 / 2)
  let α : ℂ := ((r / 2 : ℝ) : ℂ) * (-v 0 / (Ω : ℂ) - I * v 1)
  let β : ℂ := ((r / 2 : ℝ) : ℂ) * (I * v 0 / (Ω : ℂ) + v 1)
  have hα : α * ((1 / r : ℝ) : ℂ) = (1 / 2 : ℂ) * (-v 0 / (Ω : ℂ) - I * v 1) := by
    dsimp only [α]; rw [mul_right_comm, hr2]
  have hβ : β * ((1 / r : ℝ) : ℂ) = (1 / 2 : ℂ) * (I * v 0 / (Ω : ℂ) + v 1) := by
    dsimp only [β]; rw [mul_right_comm, hr2]
  have hv : α • fEigVec j .pos μ + β • fEigVec j .neg μ = v := by
    have hOmC : (Ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hOm.ne'
    refine ext_E2 ?_ ?_
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, fEigVec_apply_zero,
        Sign.cSqrt_pos, Sign.cSqrt_neg]
      change α * -(((1 / r : ℝ) : ℂ) * 1 * (Ω : ℂ)) +
          β * -(((1 / r : ℝ) : ℂ) * I * (Ω : ℂ)) = v 0
      rw [mul_one, mul_neg, mul_neg, ← mul_assoc, hα,
        show β * (((1 / r : ℝ) : ℂ) * I * (Ω : ℂ)) = β * ((1 / r : ℝ) : ℂ) * I * (Ω : ℂ) by
          ring, hβ]
      field_simp [hOmC]; ring_nf; simp [I_sq]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, fEigVec_apply_one,
        Sign.flip_pos, Sign.flip_neg, Sign.cSqrt_pos, Sign.cSqrt_neg]
      change α * (((1 / r : ℝ) : ℂ) * I) + β * (((1 / r : ℝ) : ℂ) * 1) = v 1
      rw [← mul_assoc, hα, mul_one, hβ]; field_simp [hOmC]; ring_nf; simp [I_sq]; ring
  exact ⟨α, β, by rw [fEig_def, fEig_def, ← map_smul, ← map_smul, ← map_add, hv]⟩

private theorem perturbedResXY_zero_eq_R0_XY {S : StokesWaveFamily} {p : ℕ} {r₀ μ : ℝ}
    (h : KatoSpectralAt S p r₀ μ 0) {z : ℂ} (hz : z ∈ sphere (I * (omegaStar p : ℂ)) |r₀|) :
    perturbedResXY_op (LOp S μ 0) (muBar p) z = R0_XY μ z := by
  have hz' : z ∈ sphere (I * (omegaStar p : ℂ)) r₀ := by rwa [abs_of_pos h.r₀_pos] at hz
  have hres := h.sphere_resolvent hz'
  have hlam : ∀ j : ℤ, ∀ σ : Sign, z ≠ I * (omegaVal j σ μ : ℂ) := fun j σ heq ↦ by
    have hsp : z ∈ (LUnbounded S μ 0).spectrum := by
      rw [spectrum_LUnbounded_zero]; exact ⟨(j, σ), heq.symm⟩
    exact ((LUnbounded S μ 0).mem_spectrum_iff z).1 hsp hres
  ext x : 1
  have h1 := congrArg (fun M : XSpace →L[ℂ] XSpace ↦ M x) <|
    (resolvent_LUnbounded_eq S (h.hsph z hz) (h.hunit z hz)).symm.trans
      (inclYX_comp_R0_XY_eq_resolvent S hlam)
  exact inclYX_injective h1

private theorem katoP_zero_eq_R0_XY {S : StokesWaveFamily} {p : ℕ} {r₀ μ : ℝ}
    (h : KatoSpectralAt S p r₀ μ 0) (u : YSpace) :
    katoP S p r₀ μ 0 u = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      Cycle.integral (fun z : ℂ ↦ R0_XY μ z (inclYX u))
        (circleCycle (I * (omegaStar p : ℂ)) r₀) := by
  let c : ℂ := I * (omegaStar p : ℂ)
  have hcont : ContinuousOn (perturbedResXY_op (LOp S μ 0) (muBar p))
      (Cycle.trace (circleCycle c r₀)) := by
    rw [Cycle.trace_circleCycle]; exact continuousOn_perturbedResXY_op (LOp S μ 0) h.hsph h.hunit
  have hcomm := Cycle.integral_comp_comm
    (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcont hγ)
    (ContinuousLinearMap.apply ℂ YSpace (inclYX u))
  rw [katoP_def, katoP_Y_op_def, ContinuousLinearMap.comp_apply, katoP_XY_op_def, smul_apply,
    ← Cycle.integral_circleCycle]
  change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • (ContinuousLinearMap.apply ℂ YSpace (inclYX u))
    (Cycle.integral (perturbedResXY_op (LOp S μ 0) (muBar p)) (circleCycle c r₀)) = _
  rw [← hcomm]; simp only [ContinuousLinearMap.apply_apply]; congr 1
  refine Cycle.integral_congr fun z hz ↦ ?_
  rw [Cycle.trace_circleCycle] at hz
  rw [perturbedResXY_zero_eq_R0_XY h hz]

private theorem katoP_zero_coeff_eq_zero {S : StokesWaveFamily} {p : ℕ} {r₀ μ : ℝ}
    (h : KatoSpectralAt S p r₀ μ 0) (n : ℤ) (u : YSpace) (hu : u.coeff n = 0) :
    (katoP S p r₀ μ 0 u).coeff n = 0 := by
  let c : ℂ := I * (omegaStar p : ℂ)
  have hlam : ∀ z ∈ Cycle.trace (circleCycle c r₀),
      ∀ j : ℤ, ∀ σ : Sign, z ≠ I * (omegaVal j σ μ : ℂ) := by
    intro z hz j σ heq
    rw [Cycle.trace_circleCycle, abs_of_pos h.r₀_pos] at hz
    have hsp : z ∈ (LUnbounded S μ 0).spectrum := by
      rw [spectrum_LUnbounded_zero]; exact ⟨(j, σ), heq.symm⟩
    exact ((LUnbounded S μ 0).mem_spectrum_iff z).1 hsp (h.sphere_resolvent hz)
  have hcont : ContinuousOn (fun z : ℂ ↦ R0_XY μ z (inclYX u))
      (Cycle.trace (circleCycle c r₀)) := by
    rw [Cycle.trace_circleCycle]
    intro z hz
    have hres := h.sphere_resolvent (by rwa [abs_of_pos h.r₀_pos] at hz)
    have hlamz : ∀ j : ℤ, ∀ σ : Sign, z ≠ I * (omegaVal j σ μ : ℂ) := fun j σ heq ↦
      ((LUnbounded S μ 0).mem_spectrum_iff z).1
        (by rw [spectrum_LUnbounded_zero]; exact ⟨(j, σ), heq.symm⟩) hres
    exact ((ContinuousLinearMap.apply ℂ YSpace (inclYX u)).continuous.continuousAt.comp
      (analyticAt_R0_XY hlamz).continuousAt).continuousWithinAt
  have hcomm := Cycle.integral_comp_comm (f := fun z : ℂ ↦ R0_XY μ z (inclYX u))
    (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcont hγ) (CircleSobolev.coeffCLM n)
  rw [katoP_zero_eq_R0_XY h, ← CircleSobolev.coeffCLM_apply n, map_smul, ← hcomm, smul_eq_zero]
  right
  refine (Cycle.integral_congr (g := fun _ ↦ (0 : ℂ) • (0 : E2)) fun z hz ↦ ?_).trans
    (by rw [Cycle.integral_smul_const, smul_zero])
  simp only [CircleSobolev.coeffCLM_apply, zero_smul]
  refine ext_E2 ?_ ?_ <;>
    simp [coeff_R0_XY_zero (hlam z hz), coeff_R0_XY_one (hlam z hz), hu]

private theorem katoU_op_preserves_coeff_zero {P P₀ : YSpace →L[ℂ] YSpace}
    (hnorm : ‖(P - P₀) ^ 2‖ < 1) (n : ℤ)
    (hP : ∀ w : YSpace, w.coeff n = 0 → (P w).coeff n = 0)
    (hP₀ : ∀ w : YSpace, w.coeff n = 0 → (P₀ w).coeff n = 0)
    (u : YSpace) (hu : u.coeff n = 0) : (katoU_op P P₀ u).coeff n = 0 := by
  let D := (P - P₀) ^ 2
  have hD (w : YSpace) (hw : w.coeff n = 0) : (D w).coeff n = 0 := by
    have hsub (x : YSpace) (hx : x.coeff n = 0) : ((P - P₀) x).coeff n = 0 := by
      simp [sub_apply, hP x hx, hP₀ x hx]
    dsimp only [D]; rw [sq, mul_apply_eq_comp]; exact hsub _ (hsub w hw)
  have hPow (m : ℕ) (w : YSpace) (hw : w.coeff n = 0) : ((D ^ m) w).coeff n = 0 := by
    induction m generalizing w with
    | zero => simpa using hw
    | succ m ih => rw [pow_succ', mul_apply_eq_comp]; exact hD _ (ih w hw)
  have hS (w : YSpace) (hw : w.coeff n = 0) : (katoS_op P P₀ w).coeff n = 0 := by
    have hs := (summable_norm_invSqrtOneSub hnorm).of_norm
    have h1 := (hs.hasSum.mapL (ContinuousLinearMap.apply ℂ YSpace w)).tsum_eq
    rw [← CircleSobolev.coeffCLM_apply n ((katoS_op P P₀) w),
      ← ContinuousLinearMap.apply_apply (𝕜 := ℂ) w (katoS_op P P₀),
      katoS_op_def, invSqrtOneSub_def, ← h1,
      (CircleSobolev.coeffCLM n).map_tsum
        (hs.hasSum.mapL (ContinuousLinearMap.apply ℂ YSpace w)).summable]
    refine (tsum_congr fun m ↦ ?_).trans tsum_zero
    simp only [ContinuousLinearMap.apply_apply, map_smul, CircleSobolev.coeffCLM_apply]
    rw [hPow m w hw, smul_zero]
  have hA : ((P * P₀ + (1 - P) * (1 - P₀)) u).coeff n = 0 := by
    have h1P (x : YSpace) (hx : x.coeff n = 0) : ((1 - P) x).coeff n = 0 := by
      simp [sub_apply, hx, hP x hx]
    have h1P₀ (x : YSpace) (hx : x.coeff n = 0) : ((1 - P₀) x).coeff n = 0 := by
      simp [sub_apply, hx, hP₀ x hx]
    rw [add_apply, CircleSobolev.coeff_add, Pi.add_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      hP _ (hP₀ u hu), h1P _ (h1P₀ u hu), add_zero]
  rw [katoU_op_def, mul_apply_eq_comp]; exact hS _ hA

private theorem katoP_zero_fEig_of_dist {S : StokesWaveFamily} {p : ℕ} {r₀ μ : ℝ}
    (h : KatoSpectralAt S p r₀ μ 0) (j : ℤ) (σ : Sign)
    (hne : |omegaVal j σ μ - omegaStar p| ≠ r₀) :
    katoP S p r₀ μ 0 (fEig j σ μ) =
      if |omegaVal j σ μ - omegaStar p| < r₀ then fEig j σ μ else 0 := by
  let c : ℂ := I * (omegaStar p : ℂ)
  let w : ℂ := I * (omegaVal j σ μ : ℂ)
  have hlam : ∀ z ∈ Cycle.trace (circleCycle c r₀),
      ∀ j' : ℤ, ∀ σ' : Sign, z ≠ I * (omegaVal j' σ' μ : ℂ) := by
    intro z hz j' σ' heq
    rw [Cycle.trace_circleCycle, abs_of_pos h.r₀_pos] at hz
    exact ((LUnbounded S μ 0).mem_spectrum_iff z).1
      (by rw [spectrum_LUnbounded_zero]; exact ⟨(j', σ'), heq.symm⟩) (h.sphere_resolvent hz)
  have hcongr : Cycle.integral (fun z ↦ R0_XY μ z (inclYX (fEig j σ μ))) (circleCycle c r₀) =
      Cycle.integral (fun z : ℂ ↦ (z - w)⁻¹ • fEig j σ μ) (circleCycle c r₀) :=
    Cycle.integral_congr fun z hz ↦ R0_XY_fEig (hlam z hz) j σ
  have hnotmem : w ∉ Cycle.trace (circleCycle c r₀) := fun hm ↦
    hne <| by
      rw [Cycle.trace_circleCycle, Metric.mem_sphere, abs_of_pos h.r₀_pos, dist_eq_norm, ← mul_sub,
        ← Complex.ofReal_sub, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs] at hm
      exact hm
  have hwn := Cycle.windingNumber_eq_integral_of_not_mem_trace (circleCycle c r₀) hnotmem
  have hdist : dist w c = |omegaVal j σ μ - omegaStar p| := by
    rw [dist_eq_norm, ← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
  rw [katoP_zero_eq_R0_XY h, hcongr, Cycle.integral_smul_const, smul_smul, ← hwn]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp only [hlt, ↓reduceIte,
      Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (hdist ▸ hlt), one_smul]
  · simp only [not_lt.2 hgt.le, ↓reduceIte,
      Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist h.r₀_pos.le (hdist ▸ hgt), zero_smul]

private theorem sesqForm_B0_fEig (j : ℤ) (σ : Sign) {μ : ℝ} (hj : (j : ℝ) + μ ≠ 0) :
    sesqForm (B0 μ (fEig j σ μ)) (inclYX (fEig j σ μ)) =
      -σ.toComplex * (omegaVal j σ μ : ℂ) := by
  have hB : B0 μ = (-cJX).comp (L0 μ) := by
    ext1 u; simp [L0_def, ContinuousLinearMap.comp_apply, cJX_apply_cJX]
  rw [hB, ContinuousLinearMap.comp_apply, neg_apply, sesqForm_neg_left,
    L0_fEig, map_smul, sesqForm_smul_left, ← sympForm_def, sympForm_fEig hj]
  simp only [and_self, ↓reduceIte]
  ring_nf; simp only [I_sq]; ring

/-- Unperturbed evaluation of `tBeta, tAlpha, tGamma` at `ε = 0` near `μ = μ̄_p`
(`\label{bmuzero}`). -/
theorem bmuzero (S : StokesWaveFamily) {p : ℕ} (hp : 2 ≤ p) {r₀ : ℝ}
    (hr₀ : IsSpectralGapRadius p r₀) :
    ∃ δ > (0 : ℝ), ∀ μ : ℝ, |μ - muBar p| < δ →
      tBeta S p r₀ μ 0 = 0 ∧
      tAlpha S p r₀ μ 0 = -omegaVal (kPrimeIdx p) .pos μ ∧
      tGamma S p r₀ μ 0 = omegaVal (kIdx p) .neg μ := by
  obtain ⟨hr₀_pos, hr₀_gap⟩ := (isSpectralGapRadius_def p r₀).1 hr₀
  obtain ⟨δ₁, hδ₁, hspec₁⟩ := katoSpectralAt_zero_nhds S hp hr₀
  have hcont_ω (j : ℤ) (σ : Sign) : Continuous fun μ : ℝ ↦ omegaVal j σ μ := by
    simp only [omegaVal_def, OmegaVal_def]
    exact (continuous_const.add continuous_id).sub
      (continuous_const.mul ((continuous_const.add continuous_id).abs.sqrt))
  have h1 : ∀ᶠ μ in 𝓝 (muBar p), (kPrimeIdx p : ℝ) + μ ≠ 0 :=
    (continuous_const.add continuous_id).continuousAt.eventually_ne
      (add_muBar_ne_zero hp (omegaVal_kPrimeIdx_pos hp))
  have h2 : ∀ᶠ μ in 𝓝 (muBar p), (kIdx p : ℝ) + μ ≠ 0 :=
    (continuous_const.add continuous_id).continuousAt.eventually_ne
      (add_muBar_ne_zero hp (omegaVal_kIdx_neg hp))
  have h3 : ∀ᶠ μ in 𝓝 (muBar p), |omegaVal (kPrimeIdx p) .pos μ - omegaStar p| < r₀ :=
    ((hcont_ω (kPrimeIdx p) .pos).sub continuous_const).abs.continuousAt.eventually_lt
      continuousAt_const (by simpa [omegaVal_kPrimeIdx_pos hp] using hr₀_pos)
  have h4 : ∀ᶠ μ in 𝓝 (muBar p), r₀ < |omegaVal (kPrimeIdx p) .neg μ - omegaStar p| :=
    continuousAt_const.eventually_lt
      ((hcont_ω (kPrimeIdx p) .neg).sub continuous_const).abs.continuousAt <| by
        have hgap := hr₀_gap (kPrimeIdx p) .neg (by simp [(kIdx_ne_kPrimeIdx hp).symm]) (by simp)
        linarith [hr₀_pos]
  have h5 : ∀ᶠ μ in 𝓝 (muBar p), |omegaVal (kIdx p) .neg μ - omegaStar p| < r₀ :=
    ((hcont_ω (kIdx p) .neg).sub continuous_const).abs.continuousAt.eventually_lt
      continuousAt_const (by simpa [omegaVal_kIdx_neg hp] using hr₀_pos)
  have h6 : ∀ᶠ μ in 𝓝 (muBar p), r₀ < |omegaVal (kIdx p) .pos μ - omegaStar p| :=
    continuousAt_const.eventually_lt
      ((hcont_ω (kIdx p) .pos).sub continuous_const).abs.continuousAt <| by
        have hgap := hr₀_gap (kIdx p) .pos (by simp) (by simp [kIdx_ne_kPrimeIdx hp])
        linarith [hr₀_pos]
  obtain ⟨δ₂, hδ₂, hball⟩ := Metric.eventually_nhds_iff.1
    (h1.and (h2.and (h3.and (h4.and (h5.and h6)))))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun μ hμ ↦ ?_⟩
  have h : KatoSpectralAt S p r₀ μ 0 := hspec₁ μ (hμ.trans_le (min_le_left _ _))
  have h₀ : KatoSpectralAt S p r₀ (muBar p) 0 := hspec₁ (muBar p) (by simpa using hδ₁)
  obtain ⟨hk'ne, hkne, hkp_lt, hkn_gt, hkn_lt, hkp_gt⟩ := hball
    (by simpa [Real.dist_eq] using hμ.trans_le (min_le_right _ _))
  obtain ⟨b00, b01, -, b11⟩ := sesqForm_kB_eq_BOp_basisF S hp h
  let u₁ := basisFPos S p r₀ μ 0
  let u₂ := basisFNeg S p r₀ μ 0
  have hu₁_supp (n : ℤ) (hn : n ≠ kPrimeIdx p) : u₁.coeff n = 0 := by
    dsimp only [u₁]; rw [basisFPos_def, katoU_def]
    exact katoU_op_preserves_coeff_zero h.hnormY n (katoP_zero_coeff_eq_zero h n)
      (katoP_zero_coeff_eq_zero h₀ n) _ (by simp [hn])
  have hu₂_supp (n : ℤ) (hn : n ≠ kIdx p) : u₂.coeff n = 0 := by
    dsimp only [u₂]; rw [basisFNeg_def, katoU_def]
    exact katoU_op_preserves_coeff_zero h.hnormY n (katoP_zero_coeff_eq_zero h n)
      (katoP_zero_coeff_eq_zero h₀ n) _ (by simp [hn])
  have hβ : tBeta S p r₀ μ 0 = 0 := by
    have hzero : sesqForm (BOp S μ 0 u₂) (inclYX u₁) = 0 := by
      rw [sesqForm_eq_tsum, BOp_zero]
      refine (tsum_congr fun n ↦ ?_).trans tsum_zero
      by_cases hnk : n = kIdx p
      · have hnkp : n ≠ kPrimeIdx p := hnk ▸ kIdx_ne_kPrimeIdx hp
        simp [hu₁_supp n hnkp]
      · simp [hu₂_supp n hnk]
    rw [tBeta_def, b01]
    change (-I * sesqForm (BOp S μ 0 u₂) (inclYX u₁)).re = 0
    rw [hzero, mul_zero, Complex.zero_re]
  have hu₁_eig : ∃ c₁ : ℂ, u₁ = c₁ • fEig (kPrimeIdx p) .pos μ := by
    have hu₁_s : u₁ = CircleSobolev.single (kPrimeIdx p) (u₁.coeff (kPrimeIdx p)) :=
      CircleSobolev.ext <| funext fun n ↦ by
        by_cases hn : n = kPrimeIdx p
        · subst hn; simp
        · simp [hn, hu₁_supp n hn]
    obtain ⟨c₁, c₂, hc⟩ := single_eq_sum_fEig hk'ne (u₁.coeff (kPrimeIdx p))
    rw [← hu₁_s] at hc
    have hPu₁ : katoP S p r₀ μ 0 u₁ = u₁ := by
      have hu₁ : u₁ ∈ spectralSubspaceY S p r₀ μ 0 := basisFPos_mem_spectralSubspaceY S hp h
      rw [spectralSubspaceY_def] at hu₁; obtain ⟨w, hw⟩ := hu₁
      rw [← hw]
      exact congrArg (fun M : YSpace →L[ℂ] YSpace ↦ M w) h.katoP_mul_self
    have hPpos := katoP_zero_fEig_of_dist h (kPrimeIdx p) .pos hkp_lt.ne
    have hPneg := katoP_zero_fEig_of_dist h (kPrimeIdx p) .neg hkn_gt.ne'
    simp only [hkp_lt, ↓reduceIte] at hPpos; simp only [not_lt.2 hkn_gt.le, ↓reduceIte] at hPneg
    refine ⟨c₁, ?_⟩
    rw [← hPu₁, hc, map_add, map_smul, map_smul, hPpos, hPneg, smul_zero, add_zero]
  have hu₂_eig : ∃ c₂ : ℂ, u₂ = c₂ • fEig (kIdx p) .neg μ := by
    have hu₂_s : u₂ = CircleSobolev.single (kIdx p) (u₂.coeff (kIdx p)) :=
      CircleSobolev.ext <| funext fun n ↦ by
        by_cases hn : n = kIdx p
        · subst hn; simp
        · simp [hn, hu₂_supp n hn]
    obtain ⟨c₁, c₂, hc⟩ := single_eq_sum_fEig hkne (u₂.coeff (kIdx p))
    rw [← hu₂_s] at hc
    have hPu₂ : katoP S p r₀ μ 0 u₂ = u₂ := by
      have hu₂ : u₂ ∈ spectralSubspaceY S p r₀ μ 0 := basisFNeg_mem_spectralSubspaceY S hp h
      rw [spectralSubspaceY_def] at hu₂; obtain ⟨w, hw⟩ := hu₂
      rw [← hw]
      exact congrArg (fun M : YSpace →L[ℂ] YSpace ↦ M w) h.katoP_mul_self
    have hPpos := katoP_zero_fEig_of_dist h (kIdx p) .pos hkp_gt.ne'
    have hPneg := katoP_zero_fEig_of_dist h (kIdx p) .neg hkn_lt.ne
    simp only [not_lt.2 hkp_gt.le, ↓reduceIte] at hPpos; simp only [hkn_lt, ↓reduceIte] at hPneg
    refine ⟨c₂, ?_⟩
    rw [← hPu₂, hc, map_add, map_smul, map_smul, hPpos, hPneg, smul_zero, zero_add]
  obtain ⟨hpp, hnn, -, -⟩ := sympForm_basisF S hp h
  obtain ⟨c₁, hc₁⟩ := hu₁_eig
  obtain ⟨c₂, hc₂⟩ := hu₂_eig
  have hc₁_norm : c₁ * star c₁ = 1 := by
    have hs : c₁ * star c₁ * (-I) = 1 * (-I) := by
      calc c₁ * star c₁ * (-I)
          = sympForm (inclYX (c₁ • fEig (kPrimeIdx p) .pos μ))
              (inclYX (c₁ • fEig (kPrimeIdx p) .pos μ)) := by
            rw [map_smul, sympForm_smul_left, sympForm_smul_right, sympForm_fEig hk'ne]
            simp [mul_assoc]
        _ = 1 * (-I) := by rw [← hc₁]; exact hpp.trans (one_mul _).symm
    exact mul_right_cancel₀ (neg_ne_zero.2 I_ne_zero) hs
  have hc₂_norm : c₂ * star c₂ = 1 := by
    have hs : c₂ * star c₂ * I = 1 * I := by
      calc c₂ * star c₂ * I
          = sympForm (inclYX (c₂ • fEig (kIdx p) .neg μ))
              (inclYX (c₂ • fEig (kIdx p) .neg μ)) := by
            rw [map_smul, sympForm_smul_left, sympForm_smul_right, sympForm_fEig hkne]
            simp [mul_assoc]
        _ = 1 * I := by rw [← hc₂]; exact hnn.trans (one_mul _).symm
    exact mul_right_cancel₀ I_ne_zero hs
  have hα : tAlpha S p r₀ μ 0 = -omegaVal (kPrimeIdx p) .pos μ := by
    rw [tAlpha_def, b00]
    change (sesqForm (BOp S μ 0 u₁) (inclYX u₁)).re = _
    rw [BOp_zero, hc₁, map_smul, map_smul, sesqForm_smul_left, sesqForm_smul_right,
      sesqForm_B0_fEig (kPrimeIdx p) .pos hk'ne, Sign.toComplex_pos, ← mul_assoc, mul_left_comm,
      hc₁_norm]
    simp
  have hγ : tGamma S p r₀ μ 0 = omegaVal (kIdx p) .neg μ := by
    rw [tGamma_def, b11]
    change (sesqForm (BOp S μ 0 u₂) (inclYX u₂)).re = _
    rw [BOp_zero, hc₂, map_smul, map_smul, sesqForm_smul_left, sesqForm_smul_right,
      sesqForm_B0_fEig (kIdx p) .neg hkne, Sign.toComplex_neg, ← mul_assoc, mul_left_comm,
      hc₂_norm]
    simp
  exact ⟨hβ, hα, hγ⟩

theorem tB_muBar_zero (S : StokesWaveFamily) {p : ℕ} (hp : 2 ≤ p) {r₀ : ℝ}
    (hr₀ : IsSpectralGapRadius p r₀) :
    tB S p r₀ (muBar p) 0 = !![-(omegaStar p : ℂ), 0; 0, (omegaStar p : ℂ)] := by
  obtain ⟨δ, hδ, hb⟩ := bmuzero S hp hr₀
  obtain ⟨hβ, hα, hγ⟩ := hb (muBar p) (by simpa using hδ)
  rw [tB_def, hα, hβ, hγ, omegaVal_kPrimeIdx_pos hp, omegaVal_kIdx_neg hp]
  simp

end Papers.arxiv_2401_14689

end
