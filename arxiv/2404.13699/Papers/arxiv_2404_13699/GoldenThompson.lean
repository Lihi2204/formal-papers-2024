module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Malavolta, Tomoyuki Morimae, Michael
   Walter, Takashi Yamakawa, "Exponential Quantum One-Wayness and EFI Pairs", arXiv:2404.13699,
   https://arxiv.org/abs/2404.13699. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropy
import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropyConvexity
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Golden–Thompson Inequality and Matrix Multiplicative Weights Update

This module proves the Golden–Thompson inequality for finite-dimensional complex Hermitian matrices
and derives the Matrix Multiplicative Weights Update (MMWU) mistake bound used in Aaronson's shadow
tomography protocol.

The proof of Golden–Thompson proceeds cleanly from joint convexity of quantum relative entropy
(`Cslib.Quantum.relativeEntropy_sum_smul_le`):
1. The Gibbs variational principle expresses `log Re Tr(exp(B + log Y))` as the maximum of
   `Re Tr(ρ B) - S(ρ ‖ Y)` over density matrices `ρ`.
2. Joint convexity of relative entropy yields Lieb concavity of `Y ↦ Re Tr(exp(B + log Y))`.
3. Combining Lieb concavity with `log(1 + t Z) ≤ t Z` and the first-order directional derivative of
   `t ↦ Tr(exp(B + t Z))` at `t = 0` yields `Re Tr(exp(A + B)) ≤ Re Tr(exp A * exp B)`.

## Main definitions

* `Papers.arxiv_2404_13699.gibbsDensity`: normalized exponential state `exp H / Re Tr(exp H)`.

## Main results

* `Papers.arxiv_2404_13699.golden_thompson`: `Re Tr(exp(A + B)) ≤ Re Tr(exp A * exp B)` for
  Hermitian matrices `A` and `B`.
* `Papers.arxiv_2404_13699.mmwu_regret_bound`: general MMWU regret bound for Hermitian loss
  matrices in `[-I, I]`.
* `Papers.arxiv_2404_13699.mmwu_mistake_bound`: if every round incurs a mistake of margin `γ`,
  then the number of rounds satisfies `R ≤ 4 log d / γ²`.
-/

namespace Papers.arxiv_2404_13699

public section

open Matrix Cslib.Quantum Finset Filter Topology
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Spectral and Functional Calculus Helpers -/

private theorem trace_re_mul_comm {κ : Type*} [Fintype κ] (A B : Matrix κ κ ℂ) :
    (A * B).trace.re = (B * A).trace.re := by
  rw [Matrix.trace_mul_comm]

private theorem isHermitian_cfc {A : Matrix ι ι ℂ} (_hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).IsHermitian :=
  (cfc_predicate (R := ℝ) (a := A) f).isHermitian

private theorem posSemidef_cfc_of_nonneg {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {f : ℝ → ℝ}
    (hf : ∀ x ∈ spectrum ℝ A, 0 ≤ f x) : (cfc f A).PosSemidef := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc]
  refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ _
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  have hi : hA.eigenvalues i ∈ spectrum ℝ A := by
    rw [hA.spectrum_real_eq_range_eigenvalues]; exact Set.mem_range_self i
  exact Complex.zero_le_real.mpr (hf _ hi)

private theorem posDef_cfc_of_pos {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {f : ℝ → ℝ}
    (hf : ∀ x ∈ spectrum ℝ A, 0 < f x) : (cfc f A).PosDef := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc]
  have hdiag : (diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues : ι → ℂ)).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    have hi : hA.eigenvalues i ∈ spectrum ℝ A := by
      rw [hA.spectrum_real_eq_range_eigenvalues]; exact Set.mem_range_self i
    exact Complex.zero_lt_real.mpr (hf _ hi)
  have hu : IsUnit (hA.eigenvectorUnitary : Matrix ι ι ℂ) :=
    ⟨⟨hA.eigenvectorUnitary, star (hA.eigenvectorUnitary : Matrix ι ι ℂ),
      congrArg Subtype.val (Unitary.mul_star_self hA.eigenvectorUnitary),
      congrArg Subtype.val (Unitary.star_mul_self hA.eigenvectorUnitary)⟩, rfl⟩
  exact hdiag.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr hu)

private theorem cfc_le_cfc_of_le {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {f g : ℝ → ℝ}
    (hfg : ∀ x ∈ spectrum ℝ A, f x ≤ g x) : cfc f A ≤ cfc g A := by
  rw [Matrix.le_iff]
  have hsub : cfc g A - cfc f A = cfc (fun x => g x - f x) A := by
    rw [← cfc_sub (hf := A.finite_real_spectrum.continuousOn _)
      (hg := A.finite_real_spectrum.continuousOn _) (a := A)]
  rw [hsub]
  exact posSemidef_cfc_of_nonneg hA fun x hx => sub_nonneg.mpr (hfg x hx)

private theorem posDef_cfc_exp {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (cfc Real.exp A).PosDef :=
  posDef_cfc_of_pos hA fun x _ => Real.exp_pos x

private theorem trace_cfc_exp_eq_sum {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (cfc Real.exp A).trace.re = ∑ i : ι, Real.exp (hA.eigenvalues i) := by
  rw [hA.trace_cfc Real.exp]
  simp [Complex.re_sum, Complex.exp_ofReal_re]

private theorem trace_cfc_exp_pos [Nonempty ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    0 < (cfc Real.exp A).trace.re := by
  rw [trace_cfc_exp_eq_sum hA]
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty

private theorem cfc_log_cfc_exp {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    cfc Real.log (cfc Real.exp A) = A := by
  rw [← cfc_comp (R := ℝ) (g := Real.log) (f := Real.exp)
    (hg := (A.finite_real_spectrum.image Real.exp).continuousOn _)
    (hf := A.finite_real_spectrum.continuousOn _) (a := A)]
  have hcongr : cfc (R := ℝ) (Real.log ∘ Real.exp) A = cfc (R := ℝ) id A :=
    cfc_congr fun x _ => Real.log_exp x
  rw [hcongr, cfc_id ℝ A]

private theorem cfc_exp_cfc_log {Y : Matrix ι ι ℂ} (hY : Y.PosDef) :
    cfc Real.exp (cfc Real.log Y) = Y := by
  have hYh := hY.isHermitian
  rw [← cfc_comp (R := ℝ) (g := Real.exp) (f := Real.log)
    (hg := (Y.finite_real_spectrum.image Real.log).continuousOn _)
    (hf := Y.finite_real_spectrum.continuousOn _) (a := Y)]
  have hcongr : cfc (R := ℝ) (Real.exp ∘ Real.log) Y = cfc (R := ℝ) id Y := by
    refine cfc_congr fun x hx => ?_
    rw [hYh.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact Real.exp_log (hY.eigenvalues_pos i)
  rw [hcongr, cfc_id ℝ Y]

private theorem supportLE_of_posDef {κ : Type*} [Fintype κ] {ρ Y : Matrix κ κ ℂ} (hY : Y.PosDef) :
    SupportLE ρ Y := by
  intro v hv
  have hv0 : v = 0 := by
    by_contra hne
    have hpos := hY.dotProduct_mulVec_pos hne
    rw [hv, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  rw [hv0, mulVec_zero]

private theorem cfc_log_one : cfc Real.log (1 : Matrix ι ι ℂ) = 0 := by
  have h1 : (1 : Matrix ι ι ℂ) = algebraMap ℝ (Matrix ι ι ℂ) 1 := (map_one _).symm
  rw [h1, cfc_algebraMap, Real.log_one, map_zero]

private theorem cfc_log_smul {Y : Matrix ι ι ℂ} (hY : Y.PosDef) {c : ℝ} (hc : 0 < c) :
    cfc Real.log (c • Y) = (Real.log c : ℂ) • (1 : Matrix ι ι ℂ) + cfc Real.log Y := by
  have hYh := hY.isHermitian
  have hsmul : c • Y = cfc (fun x : ℝ => c * x) Y := by
    have h := cfc_const_mul c (id : ℝ → ℝ) Y (Y.finite_real_spectrum.continuousOn _)
    simp only [id_eq] at h
    rw [cfc_id' ℝ Y] at h
    exact h.symm
  rw [hsmul, ← cfc_comp (g := Real.log) (f := fun x : ℝ => c * x)
    (hg := (Y.finite_real_spectrum.image (fun x : ℝ => c * x)).continuousOn _)
    (hf := Y.finite_real_spectrum.continuousOn _) (a := Y)]
  have hcongr : cfc (Real.log ∘ fun x : ℝ => c * x) Y =
      cfc (fun x : ℝ => Real.log c + Real.log x) Y := by
    refine cfc_congr fun x hx => ?_
    rw [hYh.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact Real.log_mul hc.ne' (hY.eigenvalues_pos i).ne'
  rw [hcongr, cfc_add (hf := Y.finite_real_spectrum.continuousOn _)
    (hg := Y.finite_real_spectrum.continuousOn _) (a := Y),
    cfc_const (Real.log c) Y, Algebra.algebraMap_eq_smul_one]
  ext i j; simp [Complex.real_smul]

private theorem trace_re_posSemidef_mul_le {κ : Type*} [Fintype κ] {A B ρ : Matrix κ κ ℂ}
    (hρ : ρ.PosSemidef) (hAB : A ≤ B) :
    (ρ * A).trace.re ≤ (ρ * B).trace.re := by
  have hdiff : (B - A).PosSemidef := Matrix.le_iff.mp hAB
  have hnn := Matrix.PosSemidef.trace_mul_nonneg hρ hdiff
  have hre : 0 ≤ (ρ * (B - A)).trace.re := (Complex.nonneg_iff.mp hnn).1
  rw [mul_sub, trace_sub, Complex.sub_re] at hre
  linarith

private theorem posDef_rsmul {κ : Type*} {M : Matrix κ κ ℂ} (hM : M.PosDef)
    {c : ℝ} (hc : 0 < c) : (c • M).PosDef := by
  have heq : c • M = (c : ℂ) • M := by ext i j; simp [Complex.real_smul]
  rw [heq]
  exact hM.smul (Complex.zero_lt_real.mpr hc)

/-! ### Gibbs Density Matrix and Variational Principle -/

/-- Normalized Gibbs state `exp(H) / Re Tr(exp(H))` for a Hermitian matrix `H`. -/
noncomputable def gibbsDensity (H : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ((cfc Real.exp H).trace.re)⁻¹ • cfc Real.exp H

theorem posDef_gibbsDensity [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (gibbsDensity H).PosDef :=
  posDef_rsmul (posDef_cfc_exp hH) (inv_pos.mpr (trace_cfc_exp_pos hH))

theorem isDensityMatrix_gibbsDensity [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    IsDensityMatrix (gibbsDensity H) := by
  have hpos := posDef_gibbsDensity hH
  have hZ : 0 < (cfc Real.exp H).trace.re := trace_cfc_exp_pos hH
  have him : (cfc Real.exp H).trace.im = 0 := by
    rw [hH.trace_cfc Real.exp]
    simp [Complex.im_sum]
  refine ⟨hpos.posSemidef, ?_⟩
  rw [gibbsDensity, trace_smul]
  have htr : (cfc Real.exp H).trace = ((cfc Real.exp H).trace.re : ℂ) :=
    Complex.ext rfl (by simp [him])
  calc ((cfc Real.exp H).trace.re)⁻¹ • (cfc Real.exp H).trace
      = (((cfc Real.exp H).trace.re : ℂ)⁻¹) * ((cfc Real.exp H).trace.re : ℂ) := by
        rw [Complex.real_smul, Complex.ofReal_inv]
        congr 1
    _ = 1 := inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hZ.ne')

private theorem gibbs_variational_identity [Nonempty ι] {ρ B Y : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hB : B.IsHermitian) (hY : Y.PosDef) :
    let H := B + cfc Real.log Y
    relativeEntropyReal ρ (gibbsDensity H) =
      relativeEntropyReal ρ Y - (ρ * B).trace.re + Real.log ((cfc Real.exp H).trace.re) := by
  intro H
  have hH : H.IsHermitian := hB.add (isHermitian_cfc hY.isHermitian Real.log)
  have hZ : 0 < (cfc Real.exp H).trace.re := trace_cfc_exp_pos hH
  have hlogσ : cfc Real.log (gibbsDensity H) =
      ((-Real.log ((cfc Real.exp H).trace.re) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + H := by
    rw [gibbsDensity, cfc_log_smul (posDef_cfc_exp hH) (inv_pos.mpr hZ), cfc_log_cfc_exp hH,
      Real.log_inv]
  rw [relativeEntropyReal, relativeEntropyReal, hlogσ]
  have hsplit : ρ * (cfc Real.log ρ -
      (((-Real.log ((cfc Real.exp H).trace.re) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) +
        (B + cfc Real.log Y))) =
      ρ * (cfc Real.log ρ - cfc Real.log Y) - ρ * B +
        ((Real.log ((cfc Real.exp H).trace.re) : ℝ) : ℂ) • ρ := by
    have hneg : ρ * (((-Real.log ((cfc Real.exp H).trace.re) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) =
        -(((Real.log ((cfc Real.exp H).trace.re) : ℝ) : ℂ) • ρ) := by
      rw [Matrix.mul_smul, mul_one, Complex.ofReal_neg, neg_smul]
    rw [mul_sub, mul_add, mul_add, hneg, mul_sub]
    abel
  rw [hsplit, trace_add, trace_sub, trace_smul, hρ.trace_eq_one, smul_eq_mul, mul_one]
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]

/-- Gibbs variational lower bound: for any density matrix `ρ`, Hermitian `B`, and positive definite
`Y`, `Re Tr(ρ B) - S(ρ ‖ Y) ≤ log Re Tr(exp(B + log Y))`. -/
private theorem gibbs_variational_le [Nonempty ι] {ρ B Y : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hB : B.IsHermitian) (hY : Y.PosDef) :
    (ρ * B).trace.re - relativeEntropyReal ρ Y ≤
      Real.log ((cfc Real.exp (B + cfc Real.log Y)).trace.re) := by
  have hH : (B + cfc Real.log Y).IsHermitian := hB.add (isHermitian_cfc hY.isHermitian Real.log)
  have hnn : 0 ≤ relativeEntropyReal ρ (gibbsDensity (B + cfc Real.log Y)) :=
    relativeEntropyReal_nonneg hρ (isDensityMatrix_gibbsDensity hH)
      (supportLE_of_posDef (posDef_gibbsDensity hH))
  rw [gibbs_variational_identity hρ hB hY] at hnn
  linarith

/-- Gibbs variational attainment at `gibbsDensity (B + log Y)`. -/
private theorem gibbs_variational_eq [Nonempty ι] {B Y : Matrix ι ι ℂ}
    (hB : B.IsHermitian) (hY : Y.PosDef) :
    let σ := gibbsDensity (B + cfc Real.log Y)
    (σ * B).trace.re - relativeEntropyReal σ Y =
      Real.log ((cfc Real.exp (B + cfc Real.log Y)).trace.re) := by
  intro σ
  have hH : (B + cfc Real.log Y).IsHermitian := hB.add (isHermitian_cfc hY.isHermitian Real.log)
  have hσ := isDensityMatrix_gibbsDensity hH
  have hzero : relativeEntropyReal σ σ = 0 := by
    simp [relativeEntropyReal]
  have hid := gibbs_variational_identity hσ hB hY
  dsimp only [σ] at hid hzero
  rw [hzero] at hid
  linarith

/-- Monotonicity of `H ↦ Re Tr(exp H)` in the Loewner order on Hermitian matrices. -/
theorem trace_cfc_exp_mono [Nonempty ι] {H₁ H₂ : Matrix ι ι ℂ}
    (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian) (hle : H₁ ≤ H₂) :
    (cfc Real.exp H₁).trace.re ≤ (cfc Real.exp H₂).trace.re := by
  have h1pd : (1 : Matrix ι ι ℂ).PosDef := Matrix.PosDef.one
  have hσ₁ := isDensityMatrix_gibbsDensity hH₁
  have hZ₁ : 0 < (cfc Real.exp H₁).trace.re := trace_cfc_exp_pos hH₁
  have hZ₂ : 0 < (cfc Real.exp H₂).trace.re := trace_cfc_exp_pos hH₂
  have heq := gibbs_variational_eq hH₁ h1pd
  have hle' := gibbs_variational_le hσ₁ hH₂ h1pd
  rw [cfc_log_one, add_zero] at heq hle'
  have htr : (gibbsDensity H₁ * H₁).trace.re ≤ (gibbsDensity H₁ * H₂).trace.re :=
    trace_re_posSemidef_mul_le hσ₁.posSemidef hle
  have hlog : Real.log ((cfc Real.exp H₁).trace.re) ≤ Real.log ((cfc Real.exp H₂).trace.re) := by
    linarith
  exact (Real.log_le_log_iff hZ₁ hZ₂).mp hlog

/-! ### Lieb Concavity from Joint Convexity of Relative Entropy -/

private theorem relativeEntropyReal_smul_right_posDef {ρ Y : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hY : Y.PosDef) {c : ℝ} (hc : 0 < c) :
    relativeEntropyReal ρ (c • Y) = relativeEntropyReal ρ Y - Real.log c := by
  rw [relativeEntropyReal, relativeEntropyReal, cfc_log_smul hY hc]
  have hsplit : ρ * (cfc Real.log ρ - ((Real.log c : ℂ) • (1 : Matrix ι ι ℂ) + cfc Real.log Y)) =
      ρ * (cfc Real.log ρ - cfc Real.log Y) - (Real.log c : ℂ) • ρ := by
    simp only [mul_add, mul_sub, Matrix.mul_smul, mul_one]
    abel
  rw [hsplit, trace_sub, trace_smul, hρ.trace_eq_one, smul_eq_mul, mul_one,
    Complex.sub_re, Complex.ofReal_re]

/-- Lieb's concavity theorem: for Hermitian `B`, `Y ↦ Re Tr(exp(B + log Y))` is concave on
positive definite matrices. -/
private theorem lieb_concavity [Nonempty ι] {B Y₁ Y₂ : Matrix ι ι ℂ}
    (hB : B.IsHermitian) (hY₁ : Y₁.PosDef) (hY₂ : Y₂.PosDef) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (1 - t) * (cfc Real.exp (B + cfc Real.log Y₁)).trace.re +
        t * (cfc Real.exp (B + cfc Real.log Y₂)).trace.re ≤
      (cfc Real.exp (B + cfc Real.log ((1 - t) • Y₁ + t • Y₂))).trace.re := by
  have hH₁ : (B + cfc Real.log Y₁).IsHermitian := hB.add (isHermitian_cfc hY₁.isHermitian Real.log)
  have hH₂ : (B + cfc Real.log Y₂).IsHermitian := hB.add (isHermitian_cfc hY₂.isHermitian Real.log)
  set Z₁ : ℝ := (cfc Real.exp (B + cfc Real.log Y₁)).trace.re
  set Z₂ : ℝ := (cfc Real.exp (B + cfc Real.log Y₂)).trace.re
  have hZ₁ : 0 < Z₁ := trace_cfc_exp_pos hH₁
  have hZ₂ : 0 < Z₂ := trace_cfc_exp_pos hH₂
  set w₁ : ℝ := (1 - t) * Z₁
  set w₂ : ℝ := t * Z₂
  have hw₁ : 0 < w₁ := mul_pos (by linarith) hZ₁
  have hw₂ : 0 < w₂ := mul_pos ht0 hZ₂
  set W : ℝ := w₁ + w₂
  have hW : 0 < W := add_pos hw₁ hw₂
  set α₁ : ℝ := w₁ / W
  set α₂ : ℝ := w₂ / W
  have hα₁ : 0 < α₁ := div_pos hw₁ hW
  have hα₂ : 0 < α₂ := div_pos hw₂ hW
  have hα_sum : α₁ + α₂ = 1 := by simp only [α₁, α₂, W]; field_simp [hW.ne']
  set σ₁ := gibbsDensity (B + cfc Real.log Y₁)
  set σ₂ := gibbsDensity (B + cfc Real.log Y₂)
  have hσ₁ := isDensityMatrix_gibbsDensity hH₁
  have hσ₂ := isDensityMatrix_gibbsDensity hH₂
  set Yt : Matrix ι ι ℂ := (1 - t) • Y₁ + t • Y₂
  have hYt : Yt.PosDef := (posDef_rsmul hY₁ (by linarith)).add (posDef_rsmul hY₂ ht0)
  have hHt : (B + cfc Real.log Yt).IsHermitian := hB.add (isHermitian_cfc hYt.isHermitian Real.log)
  have hZt : 0 < (cfc Real.exp (B + cfc Real.log Yt)).trace.re := trace_cfc_exp_pos hHt
  set ρbar : Matrix ι ι ℂ := α₁ • σ₁ + α₂ • σ₂
  have hρbar : IsDensityMatrix ρbar := by
    refine ⟨(hσ₁.posSemidef.smul hα₁.le).add (hσ₂.posSemidef.smul hα₂.le), ?_⟩
    rw [trace_add, trace_smul, trace_smul, hσ₁.trace_eq_one, hσ₂.trace_eq_one,
      Complex.real_smul, Complex.real_smul, mul_one, mul_one, ← Complex.ofReal_add, hα_sum,
      Complex.ofReal_one]
  let wt : Bool → ℝ := fun b => if b then α₂ else α₁
  let ρf : Bool → Matrix ι ι ℂ := fun b => if b then σ₂ else σ₁
  let τf : Bool → Matrix ι ι ℂ := fun b => if b then Z₂⁻¹ • Y₂ else Z₁⁻¹ • Y₁
  have hY₁' : (Z₁⁻¹ • Y₁).PosDef := posDef_rsmul hY₁ (inv_pos.mpr hZ₁)
  have hY₂' : (Z₂⁻¹ • Y₂).PosDef := posDef_rsmul hY₂ (inv_pos.mpr hZ₂)
  have hYt' : (W⁻¹ • Yt).PosDef := posDef_rsmul hYt (inv_pos.mpr hW)
  have hconv := relativeEntropy_sum_smul_le wt
    (fun b => by cases b <;> simp [wt, hα₁.le, hα₂.le])
    ρf τf
    (fun b => by cases b with | false => exact hσ₁.posSemidef | true => exact hσ₂.posSemidef)
    (fun b => by cases b with | false => exact hY₁'.posSemidef | true => exact hY₂'.posSemidef)
  have hsum_ρ : ∑ b : Bool, wt b • ρf b = ρbar := by
    rw [Fintype.sum_bool, add_comm]
    simp only [wt, ρf, Bool.false_eq_true, ↓reduceIte, ρbar]
  have hsum_τ : ∑ b : Bool, wt b • τf b = W⁻¹ • Yt := by
    rw [Fintype.sum_bool, add_comm]
    simp only [wt, τf, Bool.false_eq_true, ↓reduceIte, Yt, smul_add, smul_smul]
    congr 1
    · congr 1; simp only [α₁, w₁]; field_simp [hW.ne', hZ₁.ne']
    · congr 1; simp only [α₂, w₂]; field_simp [hW.ne', hZ₂.ne']
  rw [hsum_ρ, hsum_τ, Fintype.sum_bool, add_comm] at hconv
  simp only [wt, ρf, τf, Bool.false_eq_true, ↓reduceIte,
    relativeEntropy_of_supportLE (supportLE_of_posDef hYt'),
    relativeEntropy_of_supportLE (supportLE_of_posDef hY₁'),
    relativeEntropy_of_supportLE (supportLE_of_posDef hY₂')] at hconv
  have hconvR : relativeEntropyReal ρbar (W⁻¹ • Yt) ≤
      α₁ * relativeEntropyReal σ₁ (Z₁⁻¹ • Y₁) + α₂ * relativeEntropyReal σ₂ (Z₂⁻¹ • Y₂) := by
    have hcoe : ((relativeEntropyReal ρbar (W⁻¹ • Yt) : ℝ) : WithTop ℝ) ≤
        ((α₁ * relativeEntropyReal σ₁ (Z₁⁻¹ • Y₁) +
          α₂ * relativeEntropyReal σ₂ (Z₂⁻¹ • Y₂) : ℝ) : WithTop ℝ) := by
      simpa only [WithTop.coe_mul, WithTop.coe_add] using hconv
    exact WithTop.coe_le_coe.mp hcoe
  rw [relativeEntropyReal_smul_right_posDef hρbar hYt (inv_pos.mpr hW),
    relativeEntropyReal_smul_right_posDef hσ₁ hY₁ (inv_pos.mpr hZ₁),
    relativeEntropyReal_smul_right_posDef hσ₂ hY₂ (inv_pos.mpr hZ₂),
    Real.log_inv, Real.log_inv, Real.log_inv] at hconvR
  have heq₁ := gibbs_variational_eq hB hY₁
  have heq₂ := gibbs_variational_eq hB hY₂
  have htr_bar : (ρbar * B).trace.re =
      α₁ * (σ₁ * B).trace.re + α₂ * (σ₂ * B).trace.re := by
    simp only [ρbar, add_mul, Matrix.smul_mul, trace_add, trace_smul, Complex.add_re,
      Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hvar := gibbs_variational_le hρbar hB hYt
  have hlogW : Real.log W ≤ Real.log ((cfc Real.exp (B + cfc Real.log Yt)).trace.re) := by
    have h1 : relativeEntropyReal σ₁ Y₁ + Real.log Z₁ = (σ₁ * B).trace.re := by linarith
    have h2 : relativeEntropyReal σ₂ Y₂ + Real.log Z₂ = (σ₂ * B).trace.re := by linarith
    nlinarith
  exact (Real.log_le_log_iff hW hZt).mp hlogW

/-! ### First-Order Expansion of `Tr(exp(B + t Z))` at `t = 0` -/

end

section FirstOrderExp

open Matrix Cslib.Quantum Finset Filter Topology
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable local instance instL2OpNormedAlgebraReal : NormedAlgebra ℝ (Matrix ι ι ℂ) :=
  Matrix.l2OpNormedAlgebraReal

private theorem trace_cfc_exp_eq_normedSpace_exp {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    cfc Real.exp A = NormedSpace.exp A :=
  CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint

private def firstOrderPower (B Z : Matrix ι ι ℂ) : ℕ → Matrix ι ι ℂ
  | 0 => 0
  | n + 1 => ∑ k : Fin (n + 1), B ^ k.1 * Z * B ^ (n - k.1)

private theorem firstOrderPower_succ (B Z : Matrix ι ι ℂ) (n : ℕ) :
    firstOrderPower B Z (n + 1) = firstOrderPower B Z n * B + B ^ n * Z := by
  cases n with
  | zero =>
    simp [firstOrderPower]
  | succ n =>
    change (∑ k : Fin (n + 2), B ^ k.1 * Z * B ^ (n + 1 - k.1)) =
      (∑ k : Fin (n + 1), B ^ k.1 * Z * B ^ (n - k.1)) * B + B ^ (n + 1) * Z
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, pow_zero, mul_one]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : n + 1 - k.1 = (n - k.1) + 1 := by omega
    rw [hk, pow_succ, ← mul_assoc]

private theorem trace_firstOrderPower (B Z : Matrix ι ι ℂ) (n : ℕ) :
    (firstOrderPower B Z (n + 1)).trace = ((n + 1 : ℕ) : ℂ) * (B ^ n * Z).trace := by
  simp only [firstOrderPower, trace_sum]
  have hterm (k : Fin (n + 1)) : (B ^ k.1 * Z * B ^ (n - k.1)).trace = (B ^ n * Z).trace := by
    rw [Matrix.trace_mul_comm (B ^ k.1 * Z) (B ^ (n - k.1)), ← mul_assoc, ← pow_add,
      show n - k.1 + k.1 = n by omega]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem norm_pow_add_sub_le (B Z : Matrix ι ι ℂ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (n : ℕ) : ‖(B + t • Z) ^ n - B ^ n‖ ≤ t * (n : ℝ) * (‖B‖ + ‖Z‖ + 1) ^ n := by
  set M : ℝ := ‖B‖ + ‖Z‖ + 1
  have hM1 : 1 ≤ M := by
    have := norm_nonneg B; have := norm_nonneg Z; dsimp [M]; linarith
  have hB_le : ‖B‖ ≤ M := by have := norm_nonneg Z; dsimp [M]; linarith
  have hZ_le : ‖Z‖ ≤ M := by have := norm_nonneg B; dsimp [M]; linarith
  have hBZ_le : ‖B + t • Z‖ ≤ M := by
    calc ‖B + t • Z‖ ≤ ‖B‖ + ‖t • Z‖ := norm_add_le _ _
      _ = ‖B‖ + |t| * ‖Z‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = ‖B‖ + t * ‖Z‖ := by rw [abs_of_nonneg ht0]
      _ ≤ ‖B‖ + 1 * ‖Z‖ := by gcongr
      _ ≤ M := by dsimp [M]; linarith
  have hpowB (k : ℕ) : ‖B ^ k‖ ≤ M ^ k := by
    induction k with
    | zero =>
      simp only [pow_zero]
      exact Matrix.l2_opNorm_one_le
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact (norm_mul_le _ _).trans (mul_le_mul ih hB_le (norm_nonneg _) (by positivity))
  induction n with
  | zero => simp
  | succ n ih =>
    have hid : (B + t • Z) ^ (n + 1) - B ^ (n + 1) =
        ((B + t • Z) ^ n - B ^ n) * (B + t • Z) + B ^ n * (t • Z) := by
      rw [pow_succ, pow_succ, sub_mul, mul_add, mul_add]
      abel
    rw [hid]
    calc ‖((B + t • Z) ^ n - B ^ n) * (B + t • Z) + B ^ n * (t • Z)‖
        ≤ ‖((B + t • Z) ^ n - B ^ n) * (B + t • Z)‖ + ‖B ^ n * (t • Z)‖ := norm_add_le _ _
      _ ≤ ‖(B + t • Z) ^ n - B ^ n‖ * ‖B + t • Z‖ + ‖B ^ n‖ * ‖t • Z‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ (t * (n : ℝ) * M ^ n) * M + M ^ n * (t * M) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul ih hBZ_le (norm_nonneg _) (by positivity)
          · have htz : ‖t • Z‖ ≤ t * M := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
              exact mul_le_mul_of_nonneg_left hZ_le ht0
            exact mul_le_mul (hpowB n) htz (norm_nonneg _) (by positivity)
      _ = t * ((n + 1 : ℕ) : ℝ) * M ^ (n + 1) := by rw [pow_succ]; push_cast; ring

private theorem norm_pow_add_sub_firstOrder_le (B Z : Matrix ι ι ℂ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (n : ℕ) :
    ‖(B + t • Z) ^ n - B ^ n - t • firstOrderPower B Z n‖ ≤
      t ^ 2 * ((n : ℝ) ^ 2) * (‖B‖ + ‖Z‖ + 1) ^ n := by
  set M : ℝ := ‖B‖ + ‖Z‖ + 1
  have hB_le : ‖B‖ ≤ M := by have := norm_nonneg Z; dsimp [M]; linarith
  have hZ_le : ‖Z‖ ≤ M := by have := norm_nonneg B; dsimp [M]; linarith
  have hM0 : 0 ≤ M := by have := norm_nonneg B; have := norm_nonneg Z; dsimp [M]; linarith
  induction n with
  | zero => simp [firstOrderPower]
  | succ n ih =>
    have hid : (B + t • Z) ^ (n + 1) - B ^ (n + 1) - t • firstOrderPower B Z (n + 1) =
        ((B + t • Z) ^ n - B ^ n - t • firstOrderPower B Z n) * B +
          ((B + t • Z) ^ n - B ^ n) * (t • Z) := by
      rw [pow_succ, pow_succ, firstOrderPower_succ, smul_add, sub_mul, sub_mul, sub_mul, mul_add,
        smul_mul_assoc, mul_smul_comm, mul_smul_comm]
      abel
    rw [hid]
    have hdiff := norm_pow_add_sub_le B Z ht0 ht1 n
    have htz : ‖t • Z‖ ≤ t * M := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
      exact mul_le_mul_of_nonneg_left hZ_le ht0
    calc ‖((B + t • Z) ^ n - B ^ n - t • firstOrderPower B Z n) * B +
            ((B + t • Z) ^ n - B ^ n) * (t • Z)‖
        ≤ ‖((B + t • Z) ^ n - B ^ n - t • firstOrderPower B Z n) * B‖ +
            ‖((B + t • Z) ^ n - B ^ n) * (t • Z)‖ := norm_add_le _ _
      _ ≤ ‖(B + t • Z) ^ n - B ^ n - t • firstOrderPower B Z n‖ * ‖B‖ +
            ‖(B + t • Z) ^ n - B ^ n‖ * ‖t • Z‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ (t ^ 2 * (n : ℝ) ^ 2 * M ^ n) * M + (t * (n : ℝ) * M ^ n) * (t * M) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul ih hB_le (norm_nonneg _) (by positivity)
          · exact mul_le_mul hdiff htz (norm_nonneg _) (by positivity)
      _ = t ^ 2 * ((n : ℝ) ^ 2 + (n : ℝ)) * M ^ (n + 1) := by rw [pow_succ]; ring
      _ ≤ t ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 2) * M ^ (n + 1) := by
          have hnn : (n : ℝ) ^ 2 + (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
            push_cast; nlinarith
          have hfac : 0 ≤ t ^ 2 * M ^ (n + 1) := by positivity
          nlinarith

private theorem hasSum_trace_exp_matrix (A : Matrix ι ι ℂ) :
    HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • (A ^ n).trace)
      (NormedSpace.exp A).trace := by
  let tr : Matrix ι ι ℂ →ₗ[ℝ] ℂ :=
    (Matrix.traceLinearMap ι ℂ ℂ).restrictScalars ℝ
  have hcont : Continuous tr := by
    change Continuous fun M : Matrix ι ι ℂ => ∑ i : ι, M i i
    fun_prop
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).map tr hcont
  refine hs.congr_fun fun n => ?_
  exact (tr.map_smul (n.factorial : ℝ)⁻¹ (A ^ n)).symm

private theorem trace_exp_firstOrder_bound [Nonempty ι] {B Z : Matrix ι ι ℂ}
    (hB : B.IsHermitian) (hZ : Z.IsHermitian) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ((cfc Real.exp (B + (t : ℂ) • Z)).trace.re - (cfc Real.exp B).trace.re) / t ≤
        (cfc Real.exp B * Z).trace.re + C * t := by
  set M : ℝ := ‖B‖ + ‖Z‖ + 1
  have hM0 : 0 ≤ M := by have := norm_nonneg B; have := norm_nonneg Z; dsimp [M]; linarith
  have htr_norm (A : Matrix ι ι ℂ) : |(A.trace).re| ≤ (Fintype.card ι : ℝ) * ‖A‖ :=
    (Complex.abs_re_le_norm _).trans (Matrix.norm_trace_le_card_mul_l2_opNorm A)
  -- Summability of `(n! : ℝ)⁻¹ * n^2 * M^n`
  have hsum_maj : Summable (fun n : ℕ => (n.factorial : ℝ)⁻¹ * ((n : ℝ) ^ 2) * M ^ n) := by
    have h2 : Summable (fun n : ℕ => (4 : ℝ) * ((2 * M + 2) ^ n / (n.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial (2 * M + 2)).mul_left 4
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h2
    have hn2 : (n : ℝ) ^ 2 ≤ 4 * (2 : ℝ) ^ n := by
      have h2n : ∀ k : ℕ, (k : ℝ) ^ 2 ≤ 4 * (2 : ℝ) ^ k := by
        intro k
        induction k with
        | zero => norm_num
        | succ k ih =>
          cases k with
          | zero => norm_num
          | succ k =>
            cases k with
            | zero => norm_num
            | succ k =>
              cases k with
              | zero => norm_num
              | succ k =>
                have hk : (3 : ℝ) ≤ (k + 3 : ℝ) := by
                  have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
                  linarith
                push_cast at ih ⊢
                rw [pow_succ (2 : ℝ)]
                nlinarith
      exact h2n n
    have hmul : (2 : ℝ) ^ n * M ^ n ≤ (2 * M + 2) ^ n := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) n
    rw [div_eq_mul_inv, mul_comm ((2 * M + 2) ^ n)]
    have hfac : 0 ≤ (n.factorial : ℝ)⁻¹ := by positivity
    calc (n.factorial : ℝ)⁻¹ * (n : ℝ) ^ 2 * M ^ n
        ≤ (n.factorial : ℝ)⁻¹ * (4 * (2 : ℝ) ^ n) * M ^ n := by gcongr
      _ = 4 * ((n.factorial : ℝ)⁻¹ * ((2 : ℝ) ^ n * M ^ n)) := by ring
      _ ≤ 4 * ((n.factorial : ℝ)⁻¹ * (2 * M + 2) ^ n) := by gcongr
  refine ⟨(Fintype.card ι : ℝ) * ∑' n : ℕ, (n.factorial : ℝ)⁻¹ * ((n : ℝ) ^ 2) * M ^ n, ?_⟩
  intro t ht0 ht1
  have hBtZ : (B + (t : ℂ) • Z).IsHermitian := by
    refine hB.add ?_
    rw [Matrix.IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hZ.eq]
  have hsmul_eq : (t : ℂ) • Z = (t : ℝ) • Z := by ext i j; simp [Complex.real_smul]
  rw [trace_cfc_exp_eq_normedSpace_exp hBtZ, trace_cfc_exp_eq_normedSpace_exp hB, hsmul_eq]
  -- HasSum for `Tr(exp(B + t • Z))`, `Tr(exp B)`, and `Tr(exp B * Z)`
  have hs1 := (hasSum_trace_exp_matrix (B + t • Z)).map Complex.reCLM Complex.reCLM.continuous
  have hs2 := (hasSum_trace_exp_matrix B).map Complex.reCLM Complex.reCLM.continuous
  -- Series for `Tr(exp B * Z)` shifted to index `n` matching `firstOrderPower B Z n`
  have hs3_raw : HasSum (fun m : ℕ => ((m.factorial : ℝ)⁻¹ * ((B ^ m * Z).trace.re)))
      ((NormedSpace.exp B * Z).trace.re) := by
    let f : Matrix ι ι ℂ →ₗ[ℝ] ℝ :=
      { toFun := fun X => (X * Z).trace.re
        map_add' := fun X Y => by simp [add_mul, trace_add]
        map_smul' := fun r X => by
          simp [trace_smul, Complex.real_smul] }
    have hcont : Continuous f := by
      change Continuous fun X : Matrix ι ι ℂ => (∑ i : ι, (X * Z) i i).re
      fun_prop
    refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B).map f hcont).congr_fun fun m => ?_
    exact (f.map_smul (m.factorial : ℝ)⁻¹ (B ^ m)).symm
  have hs3 : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ * (firstOrderPower B Z n).trace.re)
      ((NormedSpace.exp B * Z).trace.re) := by
    rw [← hasSum_nat_add_iff' 1]
    have h0 : firstOrderPower B Z 0 = 0 := rfl
    simp only [Finset.range_one, Finset.sum_singleton, h0, trace_zero,
      Complex.zero_re, mul_zero, sub_zero]
    refine hs3_raw.congr_fun fun m => ?_
    rw [trace_firstOrderPower, Nat.factorial_succ]
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
      Nat.cast_mul]
    have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hm]
  have hs_diff : HasSum
      (fun n : ℕ => (n.factorial : ℝ)⁻¹ *
        (((B + t • Z) ^ n - B ^ n - t • firstOrderPower B Z n).trace.re))
      ((NormedSpace.exp (B + t • Z)).trace.re - (NormedSpace.exp B).trace.re -
        t * (NormedSpace.exp B * Z).trace.re) := by
    have hcomb := (hs1.sub hs2).sub (hs3.mul_left t)
    refine hcomb.congr_fun fun n => ?_
    simp only [Function.comp_def, Complex.reCLM_apply,
      trace_sub, trace_smul, Complex.sub_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hterm_le (n : ℕ) :
      (n.factorial : ℝ)⁻¹ *
          (((B + t • Z) ^ n - B ^ n - t • firstOrderPower B Z n).trace.re) ≤
        ((Fintype.card ι : ℝ) * t ^ 2) *
          ((n.factorial : ℝ)⁻¹ * ((n : ℝ) ^ 2) * M ^ n) := by
    have h1 := le_abs_self (((B + t • Z) ^ n - B ^ n - t • firstOrderPower B Z n).trace.re)
    have h2 := htr_norm ((B + t • Z) ^ n - B ^ n - t • firstOrderPower B Z n)
    have h3 := norm_pow_add_sub_firstOrder_le B Z ht0.le ht1 n
    have hfac : 0 ≤ (n.factorial : ℝ)⁻¹ := by positivity
    have hcard : 0 ≤ (Fintype.card ι : ℝ) := by positivity
    calc (n.factorial : ℝ)⁻¹ *
          (((B + t • Z) ^ n - B ^ n - t • firstOrderPower B Z n).trace.re)
        ≤ (n.factorial : ℝ)⁻¹ * ((Fintype.card ι : ℝ) *
            (t ^ 2 * (n : ℝ) ^ 2 * M ^ n)) := by
          gcongr; exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hcard))
      _ = ((Fintype.card ι : ℝ) * t ^ 2) * ((n.factorial : ℝ)⁻¹ * (n : ℝ) ^ 2 * M ^ n) := by
          ring
  have hsum_le :
      (NormedSpace.exp (B + t • Z)).trace.re - (NormedSpace.exp B).trace.re -
          t * (NormedSpace.exp B * Z).trace.re ≤
        ((Fintype.card ι : ℝ) * t ^ 2) *
          ∑' n : ℕ, (n.factorial : ℝ)⁻¹ * ((n : ℝ) ^ 2) * M ^ n :=
    hasSum_le hterm_le hs_diff (hsum_maj.hasSum.mul_left _)
  rw [div_le_iff₀ ht0]
  have : ((Fintype.card ι : ℝ) * t ^ 2) *
      (∑' n : ℕ, (n.factorial : ℝ)⁻¹ * (n : ℝ) ^ 2 * M ^ n) =
      ((Fintype.card ι : ℝ) * ∑' n : ℕ, (n.factorial : ℝ)⁻¹ * (n : ℝ) ^ 2 * M ^ n) * t * t := by
    ring
  linarith

end FirstOrderExp

public section

open Matrix Cslib.Quantum Finset Filter Topology
open scoped BigOperators ComplexOrder MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Golden–Thompson Inequality -/

/-- **Golden–Thompson inequality**: for any Hermitian matrices `A, B : Matrix ι ι ℂ`,
`Re Tr(exp(A + B)) ≤ Re Tr(exp(A) * exp(B))`. -/
theorem golden_thompson {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (cfc Real.exp (A + B)).trace.re ≤ (cfc Real.exp A * cfc Real.exp B).trace.re := by
  by_cases hne : Nonempty ι
  · have : Nonempty ι := hne
    set Y : Matrix ι ι ℂ := cfc Real.exp A
    have hY : Y.PosDef := posDef_cfc_exp hA
    set Z : Matrix ι ι ℂ := Y - 1
    have hZ : Z.IsHermitian := hY.isHermitian.sub Matrix.isHermitian_one
    obtain ⟨C, hC⟩ := trace_exp_firstOrder_bound hB hZ
    have hbound : ∀ t : ℝ, 0 < t → t < 1 →
        (cfc Real.exp (A + B)).trace.re - (cfc Real.exp B).trace.re ≤
          (cfc Real.exp B * Z).trace.re + C * t := by
      intro t ht0 ht1
      have hlieb := lieb_concavity hB Matrix.PosDef.one hY ht0 ht1
      rw [cfc_log_one, add_zero, cfc_log_cfc_exp hA, add_comm B A] at hlieb
      have hYt_eq : (1 - t) • (1 : Matrix ι ι ℂ) + t • Y =
          (1 : Matrix ι ι ℂ) + (t : ℂ) • Z := by
        ext i j
        simp only [Z, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul,
          smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]
        ring
      have hYt_pd : ((1 : Matrix ι ι ℂ) + (t : ℂ) • Z).PosDef := by
        rw [← hYt_eq]
        exact (posDef_rsmul Matrix.PosDef.one (by linarith)).add (posDef_rsmul hY ht0)
      have hlog_le : cfc Real.log ((1 : Matrix ι ι ℂ) + (t : ℂ) • Z) ≤ (t : ℂ) • Z := by
        have hsub : (t : ℂ) • Z = ((1 : Matrix ι ι ℂ) + (t : ℂ) • Z) - 1 := by abel
        have hsub_cfc : ((1 : Matrix ι ι ℂ) + (t : ℂ) • Z) - 1 =
            cfc (fun x : ℝ => x - 1) ((1 : Matrix ι ι ℂ) + (t : ℂ) • Z) := by
          rw [cfc_sub (hf := ((1 : Matrix ι ι ℂ) + (t : ℂ) • Z).finite_real_spectrum.continuousOn _)
            (hg := ((1 : Matrix ι ι ℂ) + (t : ℂ) • Z).finite_real_spectrum.continuousOn _)
            (a := (1 : Matrix ι ι ℂ) + (t : ℂ) • Z), cfc_id' ℝ _, cfc_const (1 : ℝ) _, map_one]
        conv_rhs => rw [hsub, hsub_cfc]
        refine cfc_le_cfc_of_le hYt_pd.isHermitian fun x hx => ?_
        rw [hYt_pd.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
        obtain ⟨i, rfl⟩ := hx
        exact Real.log_le_sub_one_of_pos (hYt_pd.eigenvalues_pos i)
      have hHle : B + cfc Real.log ((1 : Matrix ι ι ℂ) + (t : ℂ) • Z) ≤ B + (t : ℂ) • Z := by
        rw [Matrix.le_iff] at hlog_le ⊢
        simpa [add_sub_add_left_eq_sub] using hlog_le
      have hH1 : (B + cfc Real.log ((1 : Matrix ι ι ℂ) + (t : ℂ) • Z)).IsHermitian :=
        hB.add (isHermitian_cfc hYt_pd.isHermitian Real.log)
      have hH2 : (B + (t : ℂ) • Z).IsHermitian := by
        refine hB.add ?_
        rw [Matrix.IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hZ.eq]
      have hmono := trace_cfc_exp_mono hH1 hH2 hHle
      rw [hYt_eq] at hlieb
      have hdiv : (cfc Real.exp (A + B)).trace.re - (cfc Real.exp B).trace.re ≤
          ((cfc Real.exp (B + (t : ℂ) • Z)).trace.re - (cfc Real.exp B).trace.re) / t := by
        rw [le_div_iff₀ ht0]
        linarith
      exact hdiv.trans (hC t ht0 ht1.le)
    have hmain : (cfc Real.exp (A + B)).trace.re - (cfc Real.exp B).trace.re ≤
        (cfc Real.exp B * Z).trace.re := by
      by_contra hlt
      push Not at hlt
      set δ := ((cfc Real.exp (A + B)).trace.re - (cfc Real.exp B).trace.re) -
        (cfc Real.exp B * Z).trace.re
      have hδ : 0 < δ := by linarith
      set t := min (1 / 2) (δ / (2 * (|C| + 1)))
      have ht0 : 0 < t := lt_min (by norm_num) (div_pos hδ (by positivity))
      have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
      have hCt : C * t ≤ δ / 2 := by
        have h1 : C * t ≤ |C| * t := mul_le_mul_of_nonneg_right (le_abs_self C) ht0.le
        have h2 : t ≤ δ / (2 * (|C| + 1)) := min_le_right _ _
        have h3 : |C| * (δ / (2 * (|C| + 1))) ≤ δ / 2 := by
          have hpos : 0 < 2 * (|C| + 1) := by positivity
          rw [mul_div_assoc', div_le_div_iff₀ hpos (by norm_num)]
          nlinarith [abs_nonneg C]
        exact h1.trans ((mul_le_mul_of_nonneg_left h2 (abs_nonneg C)).trans h3)
      have hb := hbound t ht0 ht1
      linarith
    have hZexp : (cfc Real.exp B * Z).trace.re =
        (cfc Real.exp A * cfc Real.exp B).trace.re - (cfc Real.exp B).trace.re := by
      simp only [Z, mul_sub, mul_one, trace_sub, Complex.sub_re]
      rw [trace_re_mul_comm (cfc Real.exp B) Y]
    linarith
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    simp [Matrix.trace]

/-! ### Matrix Multiplicative Weights Update (MMWU) -/

/-- Quadratic upper bound on the real exponential: `exp x ≤ 1 + x + x ^ 2` for `|x| ≤ 1`. -/
theorem scalar_exp_le_quad {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have h1 : x ≤ 1 := (le_abs_self x).trans hx
  have h2 : -1 ≤ x := by linarith [neg_le_abs x]
  by_cases hneg : x ≤ 0
  · have hpos : 0 < 1 - x := by linarith
    have hexp_inv : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have hrec : Real.exp x ≤ (1 - x)⁻¹ := by
      rw [Real.exp_neg] at hexp_inv
      have h := inv_anti₀ hpos hexp_inv
      rwa [inv_inv] at h
    have hpoly : (1 - x)⁻¹ ≤ 1 + x + x ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ hpos]
      nlinarith
    exact hrec.trans hpoly
  · have hbd := Real.exp_bound (x := x) (n := 3) (by rw [abs_of_nonneg (by linarith)]; exact h1)
      (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, div_one, zero_add] at hbd
    have habs : |x| = x := abs_of_nonneg (by linarith)
    rw [habs] at hbd
    have hupper := (abs_le.mp hbd).2
    nlinarith

/-- One-step MMWU potential bound via Golden–Thompson. -/
private theorem mmwu_step_bound [Nonempty ι] {A M : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hM : M.IsHermitian) (hM_lo : -(1 : Matrix ι ι ℂ) ≤ M)
    (hM_hi : M ≤ 1) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    (cfc Real.exp (A + ((-η : ℝ) : ℂ) • M)).trace.re ≤
      (cfc Real.exp A).trace.re *
        Real.exp (η ^ 2 - η * (gibbsDensity A * M).trace.re) := by
  have hηM : (((-η : ℝ) : ℂ) • M).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hM.eq]
  have hgt := golden_thompson hA hηM
  have hexp_le : cfc Real.exp (((-η : ℝ) : ℂ) • M) ≤
      ((1 + η ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - (η : ℂ) • M := by
    have hsm : ((-η : ℝ) : ℂ) • M = cfc (fun x : ℝ => (-η) * x) M := by
      have h := cfc_const_mul (-η) (id : ℝ → ℝ) M (M.finite_real_spectrum.continuousOn _)
      simp only [id_eq] at h
      rw [cfc_id' ℝ M] at h
      have hrc : ((-η : ℝ) : ℂ) • M = (-η) • M := by ext i j; simp [Complex.real_smul]
      exact hrc.trans h.symm
    have hrhs : ((1 + η ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - (η : ℂ) • M =
        cfc (fun x : ℝ => (1 + η ^ 2) - η * x) M := by
      rw [cfc_sub (hf := M.finite_real_spectrum.continuousOn _)
          (hg := M.finite_real_spectrum.continuousOn _) (a := M),
        cfc_const (1 + η ^ 2) M, Algebra.algebraMap_eq_smul_one]
      have h := cfc_const_mul η (id : ℝ → ℝ) M (M.finite_real_spectrum.continuousOn _)
      simp only [id_eq] at h
      rw [cfc_id' ℝ M] at h
      rw [h]
      ext i j; simp [Complex.real_smul]
    rw [hsm, ← cfc_comp (g := Real.exp) (f := fun x : ℝ => (-η) * x)
        (hg := (M.finite_real_spectrum.image (fun x : ℝ => (-η) * x)).continuousOn _)
        (hf := M.finite_real_spectrum.continuousOn _) (a := M), hrhs]
    refine cfc_le_cfc_of_le hM fun x hx => ?_
    rw [hM.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    -- Eigenvalues of `M` lie in `[-1, 1]`
    have hv_norm : ‖(hM.eigenvectorBasis i : EuclideanSpace ℂ ι)‖ = 1 :=
      hM.eigenvectorBasis.orthonormal.1 i
    have hvec_ne : (hM.eigenvectorBasis i : ι → ℂ) ≠ 0 := by
      intro h0
      have : (hM.eigenvectorBasis i : EuclideanSpace ℂ ι) = 0 := by
        ext j; exact congrFun h0 j
      rw [this, norm_zero] at hv_norm
      norm_num at hv_norm
    have hdot1 : star (hM.eigenvectorBasis i : ι → ℂ) ⬝ᵥ (hM.eigenvectorBasis i : ι → ℂ) = 1 := by
      have hinner := hM.eigenvectorBasis.orthonormal.1 i
      have hsq : ‖(hM.eigenvectorBasis i : EuclideanSpace ℂ ι)‖ ^ 2 = 1 := by rw [hinner]; norm_num
      have := EuclideanSpace.norm_sq_eq (hM.eigenvectorBasis i)
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
      have hsum : ∑ j : ι, (‖(hM.eigenvectorBasis i).ofLp j‖ ^ 2 : ℂ) = 1 := by
        exact_mod_cast (by linarith : ∑ j : ι, ‖(hM.eigenvectorBasis i).ofLp j‖ ^ 2 = 1)
      simpa using hsum
    have hMv : M *ᵥ (hM.eigenvectorBasis i : ι → ℂ) =
        (hM.eigenvalues i : ℂ) • (hM.eigenvectorBasis i : ι → ℂ) :=
      hM.mulVec_eigenvectorBasis i
    have hquad_hi := (Matrix.le_iff.mp hM_hi).dotProduct_mulVec_nonneg
      (hM.eigenvectorBasis i : ι → ℂ)
    have hquad_lo := (Matrix.le_iff.mp hM_lo).dotProduct_mulVec_nonneg
      (hM.eigenvectorBasis i : ι → ℂ)
    simp only [sub_mulVec, add_mulVec, one_mulVec, hMv, dotProduct_sub, dotProduct_add,
      dotProduct_smul, smul_eq_mul, hdot1, mul_one, sub_neg_eq_add] at hquad_hi hquad_lo
    have hxi_le : hM.eigenvalues i ≤ 1 := by
      have hre := (Complex.nonneg_iff.mp hquad_hi).1
      simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re] at hre
      linarith
    have hxi_ge : -1 ≤ hM.eigenvalues i := by
      have hre := (Complex.nonneg_iff.mp hquad_lo).1
      simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re] at hre
      linarith
    have habs : |(-η) * hM.eigenvalues i| ≤ 1 := by
      rw [abs_mul, abs_neg, abs_of_pos hη0]
      have hxi_abs : |hM.eigenvalues i| ≤ 1 := abs_le.mpr ⟨hxi_ge, hxi_le⟩
      nlinarith
    have hquad := scalar_exp_le_quad habs
    have hsq : ((-η) * hM.eigenvalues i) ^ 2 ≤ η ^ 2 := by
      have : hM.eigenvalues i ^ 2 ≤ 1 := by nlinarith
      nlinarith
    simp only [Function.comp_apply]
    linarith
  have htr_le := trace_re_posSemidef_mul_le (posDef_cfc_exp hA).posSemidef hexp_le
  have htr_rhs : (cfc Real.exp A *
      (((1 + η ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - (η : ℂ) • M)).trace.re =
      (cfc Real.exp A).trace.re * (1 + η ^ 2 - η * (gibbsDensity A * M).trace.re) := by
    have hZ : (cfc Real.exp A).trace.re ≠ 0 := (trace_cfc_exp_pos hA).ne'
    have hgibbs : (gibbsDensity A * M).trace.re =
        ((cfc Real.exp A).trace.re)⁻¹ * (cfc Real.exp A * M).trace.re := by
      simp only [gibbsDensity, Matrix.smul_mul, trace_smul, Complex.real_smul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [mul_sub, Matrix.mul_smul, Matrix.mul_smul, mul_one, trace_sub, trace_smul, trace_smul,
      smul_eq_mul, smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, zero_mul, sub_zero, sub_zero, hgibbs]
    field_simp [hZ]
  have hlin_exp : 1 + (η ^ 2 - η * (gibbsDensity A * M).trace.re) ≤
      Real.exp (η ^ 2 - η * (gibbsDensity A * M).trace.re) := by
    linarith [Real.add_one_le_exp (η ^ 2 - η * (gibbsDensity A * M).trace.re)]
  have hZpos : 0 ≤ (cfc Real.exp A).trace.re := (trace_cfc_exp_pos hA).le
  calc (cfc Real.exp (A + ((-η : ℝ) : ℂ) • M)).trace.re
      ≤ (cfc Real.exp A * cfc Real.exp (((-η : ℝ) : ℂ) • M)).trace.re := hgt
    _ ≤ (cfc Real.exp A *
          (((1 + η ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - (η : ℂ) • M)).trace.re := htr_le
    _ = (cfc Real.exp A).trace.re * (1 + (η ^ 2 - η * (gibbsDensity A * M).trace.re)) := by
        rw [htr_rhs]; ring
    _ ≤ (cfc Real.exp A).trace.re * Real.exp (η ^ 2 - η * (gibbsDensity A * M).trace.re) :=
        mul_le_mul_of_nonneg_left hlin_exp hZpos

/-- Nonpositivity of `relativeEntropyReal ρ 1` (von Neumann negative entropy) for any density
matrix `ρ`. -/
private theorem relativeEntropyReal_one_nonpos {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    relativeEntropyReal ρ (1 : Matrix ι ι ℂ) ≤ 0 := by
  have hρh := hρ.posSemidef.isHermitian
  have hlog1 : cfc Real.log (1 : Matrix ι ι ℂ) = 0 := cfc_log_one
  rw [relativeEntropyReal, hlog1, sub_zero]
  have hprod : ρ * cfc Real.log ρ = cfc (fun x : ℝ => x * Real.log x) ρ := by
    rw [cfc_mul (hf := ρ.finite_real_spectrum.continuousOn _)
      (hg := ρ.finite_real_spectrum.continuousOn _) (a := ρ), cfc_id' ℝ ρ]
  rw [hprod, hρh.trace_cfc]
  simp only [Complex.re_sum]
  refine Finset.sum_nonpos fun i _ => ?_
  have hge : 0 ≤ hρh.eigenvalues i := hρ.posSemidef.eigenvalues_nonneg i
  have hsum_tr : ∑ j : ι, hρh.eigenvalues j = 1 := by
    have htr := hρh.trace_eq_sum_eigenvalues
    rw [hρ.trace_eq_one] at htr
    have hre := congrArg Complex.re htr
    simp only [Complex.one_re, Complex.re_sum] at hre
    exact hre.symm
  have hle : hρh.eigenvalues i ≤ 1 := by
    rw [← hsum_tr]
    exact Finset.single_le_sum (fun j _ => hρ.posSemidef.eigenvalues_nonneg j) (Finset.mem_univ i)
  by_cases h0 : hρh.eigenvalues i = 0
  · simp [h0]
  · have hpos : 0 < hρh.eigenvalues i := lt_of_le_of_ne hge (Ne.symm h0)
    exact mul_nonpos_of_nonneg_of_nonpos hge (Real.log_nonpos hpos.le hle)

/-- General MMWU regret bound: for Hermitian loss matrices `M_0, ..., M_{R-1}` satisfying
`-I ≤ M_r ≤ I`, learning rate `0 < η ≤ 1`, cumulative exponent `A_k = ∑_{r < k} (-η) • M_r`,
and any reference density matrix `ρ`,
`∑_{r < R} (Re Tr(σ_r M_r) - Re Tr(ρ M_r)) ≤ log |ι| / η + R · η`. -/
theorem mmwu_regret_bound [Nonempty ι] {R : ℕ} (M : Fin R → Matrix ι ι ℂ)
    (hM : ∀ r, (M r).IsHermitian) (hM_lo : ∀ r, -(1 : Matrix ι ι ℂ) ≤ M r)
    (hM_hi : ∀ r, M r ≤ 1) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    let A : ℕ → Matrix ι ι ℂ := fun k =>
      ∑ r : Fin R, if r.1 < k then ((-η : ℝ) : ℂ) • M r else 0
    ∑ r : Fin R, ((gibbsDensity (A r.1) * M r).trace.re - (ρ * M r).trace.re) ≤
      Real.log (Fintype.card ι : ℝ) / η + (R : ℝ) * η := by
  intro A
  have hA_herm (k : ℕ) : (A k).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs
    · rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hM r).eq]
    · exact Matrix.isHermitian_zero
  -- Inductive upper bound on `Tr(exp(A k))` for `k ≤ R`
  have hupper : ∀ k (hk : k ≤ R),
      (cfc Real.exp (A k)).trace.re ≤
        (Fintype.card ι : ℝ) *
          Real.exp ((k : ℝ) * η ^ 2 -
            η * ∑ r : Fin R, if r.1 < k then (gibbsDensity (A r.1) * M r).trace.re else 0) := by
    intro k hk
    induction k with
    | zero =>
      have hA0 : A 0 = 0 := by simp [A]
      rw [hA0]
      have hexp0 : cfc Real.exp (0 : Matrix ι ι ℂ) = 1 := by
        have h0 : (0 : Matrix ι ι ℂ) = algebraMap ℝ (Matrix ι ι ℂ) 0 := (map_zero _).symm
        rw [h0, cfc_algebraMap, Real.exp_zero, map_one]
      rw [hexp0]
      simp
    | succ k ih =>
      have hk' : k ≤ R := by omega
      have hlt : k < R := by omega
      let r₀ : Fin R := ⟨k, hlt⟩
      have hA_step : A (k + 1) = A k + ((-η : ℝ) : ℂ) • M r₀ := by
        simp only [A]
        have hsum_eq :
            (∑ r : Fin R, if r.1 < k + 1 then ((-η : ℝ) : ℂ) • M r else 0) =
            (∑ r : Fin R, if r.1 < k then ((-η : ℝ) : ℂ) • M r else 0) +
              ∑ r : Fin R, if r = r₀ then ((-η : ℝ) : ℂ) • M r else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases h1 : r.1 < k
          · have h2 : r.1 < k + 1 := by omega
            have h3 : r ≠ r₀ := fun h => by have := congrArg Fin.val h; dsimp [r₀] at this; omega
            simp [h1, h2, h3]
          · by_cases h3 : r = r₀
            · subst h3; simp [r₀]
            · have h2 : ¬(r.1 < k + 1) := by
                intro hlt'; apply h3; exact Fin.ext (by dsimp [r₀]; omega)
              simp [h1, h2, h3]
        rw [hsum_eq, Finset.sum_ite_eq' Finset.univ r₀]
        simp
      have hsum_step :
          (∑ r : Fin R, if r.1 < k + 1 then (gibbsDensity (A r.1) * M r).trace.re else 0) =
          (∑ r : Fin R, if r.1 < k then (gibbsDensity (A r.1) * M r).trace.re else 0) +
            (gibbsDensity (A k) * M r₀).trace.re := by
        have hsum_eq :
            (∑ r : Fin R, if r.1 < k + 1 then (gibbsDensity (A r.1) * M r).trace.re else 0) =
            (∑ r : Fin R, if r.1 < k then (gibbsDensity (A r.1) * M r).trace.re else 0) +
              ∑ r : Fin R, if r = r₀ then (gibbsDensity (A r.1) * M r).trace.re else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases h1 : r.1 < k
          · have h2 : r.1 < k + 1 := by omega
            have h3 : r ≠ r₀ := fun h => by have := congrArg Fin.val h; dsimp [r₀] at this; omega
            simp [h1, h2, h3]
          · by_cases h3 : r = r₀
            · subst h3; simp [r₀]
            · have h2 : ¬(r.1 < k + 1) := by
                intro hlt'; apply h3; exact Fin.ext (by dsimp [r₀]; omega)
              simp [h1, h2, h3]
        rw [hsum_eq, Finset.sum_ite_eq' Finset.univ r₀]
        simp [r₀]
      rw [hA_step, hsum_step]
      have hstep := mmwu_step_bound (hA_herm k) (hM r₀) (hM_lo r₀) (hM_hi r₀) hη0 hη1
      calc (cfc Real.exp (A k + ((-η : ℝ) : ℂ) • M r₀)).trace.re
          ≤ (cfc Real.exp (A k)).trace.re *
              Real.exp (η ^ 2 - η * (gibbsDensity (A k) * M r₀).trace.re) := hstep
        _ ≤ ((Fintype.card ι : ℝ) *
              Real.exp ((k : ℝ) * η ^ 2 -
                η * ∑ r : Fin R, if r.1 < k then (gibbsDensity (A r.1) * M r).trace.re else 0)) *
              Real.exp (η ^ 2 - η * (gibbsDensity (A k) * M r₀).trace.re) :=
            mul_le_mul_of_nonneg_right (ih hk') (Real.exp_pos _).le
        _ = (Fintype.card ι : ℝ) *
              Real.exp (((k + 1 : ℕ) : ℝ) * η ^ 2 -
                η * ((∑ r : Fin R, if r.1 < k then (gibbsDensity (A r.1) * M r).trace.re else 0) +
                  (gibbsDensity (A k) * M r₀).trace.re)) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2; push_cast; ring
  have hupR := hupper R le_rfl
  simp only [Fin.is_lt, ↓reduceIte] at hupR
  -- Lower bound from Gibbs variational principle at `Y = 1`
  have hlow := gibbs_variational_le hρ (hA_herm R) Matrix.PosDef.one
  have hlog1 : cfc Real.log (1 : Matrix ι ι ℂ) = 0 := cfc_log_one
  rw [hlog1, add_zero] at hlow
  have hent := relativeEntropyReal_one_nonpos hρ
  have hAR_tr : (ρ * A R).trace.re = -η * ∑ r : Fin R, (ρ * M r).trace.re := by
    have hAR : A R = ∑ r : Fin R, ((-η : ℝ) : ℂ) • M r := by
      simp [A]
    rw [hAR, Finset.mul_sum, trace_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [trace_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  have hZpos : 0 < (cfc Real.exp (A R)).trace.re := trace_cfc_exp_pos (hA_herm R)
  have hcardpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlog_up : Real.log ((cfc Real.exp (A R)).trace.re) ≤
      Real.log (Fintype.card ι : ℝ) +
        ((R : ℝ) * η ^ 2 - η * ∑ r : Fin R, (gibbsDensity (A r.1) * M r).trace.re) := by
    have h := (Real.log_le_log_iff hZpos (mul_pos hcardpos (Real.exp_pos _))).mpr hupR
    rw [Real.log_mul hcardpos.ne' (Real.exp_pos _).ne', Real.log_exp] at h
    exact h
  have hcomb : η * ∑ r : Fin R, ((gibbsDensity (A r.1) * M r).trace.re - (ρ * M r).trace.re) ≤
      Real.log (Fintype.card ι : ℝ) + (R : ℝ) * η ^ 2 := by
    rw [Finset.sum_sub_distrib, mul_sub]
    linarith
  have hdiv := (le_div_iff₀ hη0).mpr (by linarith :
    (∑ r : Fin R, ((gibbsDensity (A r.1) * M r).trace.re - (ρ * M r).trace.re)) * η ≤
      Real.log (Fintype.card ι : ℝ) + (R : ℝ) * η ^ 2)
  calc ∑ r : Fin R, ((gibbsDensity (A r.1) * M r).trace.re - (ρ * M r).trace.re)
      ≤ (Real.log (Fintype.card ι : ℝ) + (R : ℝ) * η ^ 2) / η := hdiv
    _ = Real.log (Fintype.card ι : ℝ) / η + (R : ℝ) * η := by
        field_simp [hη0.ne']

/-- **MMWU mistake bound**: if every round `r < R` satisfies
`Re Tr(σ_r M_r) - Re Tr(ρ M_r) ≥ γ` with `0 < γ ≤ 2` and `-I ≤ M_r ≤ I`, using learning rate
`η = γ / 2`, then `(R : ℝ) ≤ 4 * log |ι| / γ²`. -/
theorem mmwu_mistake_bound [Nonempty ι] {R : ℕ} (M : Fin R → Matrix ι ι ℂ)
    (hM : ∀ r, (M r).IsHermitian) (hM_lo : ∀ r, -(1 : Matrix ι ι ℂ) ≤ M r)
    (hM_hi : ∀ r, M r ≤ 1) {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ ≤ 2)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (hmistake : ∀ r : Fin R,
      γ ≤ (gibbsDensity (∑ s : Fin R, if s.1 < r.1 then ((-(γ / 2) : ℝ) : ℂ) • M s else 0) *
            M r).trace.re - (ρ * M r).trace.re) :
    (R : ℝ) ≤ 4 * Real.log (Fintype.card ι : ℝ) / γ ^ 2 := by
  have hreg := mmwu_regret_bound M hM hM_lo hM_hi (η := γ / 2) (by linarith) (by linarith) hρ
  have hsum_ge : (R : ℝ) * γ ≤
      ∑ r : Fin R,
        ((gibbsDensity (∑ s : Fin R, if s.1 < r.1 then ((-(γ / 2) : ℝ) : ℂ) • M s else 0) *
          M r).trace.re - (ρ * M r).trace.re) := by
    calc (R : ℝ) * γ = ∑ _ : Fin R, γ := by simp
      _ ≤ _ := Finset.sum_le_sum fun r _ => hmistake r
  have h1 : (R : ℝ) * (γ / 2) ≤ Real.log (Fintype.card ι : ℝ) / (γ / 2) := by
    linarith
  have h2 : (R : ℝ) * γ ^ 2 ≤ 4 * Real.log (Fintype.card ι : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2 * γ by linarith)
    have hlhs : (R : ℝ) * (γ / 2) * (2 * γ) = (R : ℝ) * γ ^ 2 := by ring
    have hrhs : Real.log (Fintype.card ι : ℝ) / (γ / 2) * (2 * γ) =
        4 * Real.log (Fintype.card ι : ℝ) := by field_simp [hγ0.ne']; ring
    linarith
  exact (le_div_iff₀ (sq_pos_of_pos hγ0)).mpr h2

end

end Papers.arxiv_2404_13699
