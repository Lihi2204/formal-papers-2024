module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Imanuvilov, Masahiro Yamamoto,
   "One-dimensional coefficient inverse problems by transformation operators", arXiv:2407.12205,
   https://arxiv.org/abs/2407.12205, DOI: https://doi.org/10.1088/1361-6420/adcf13. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2407_12205.Defs
public import Papers.arxiv_2407_12205.GoursatVolterra

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Goursat Problem for the Transformation Kernel

Constructs the transformation-operator kernel `goursatKernel ℓ P Q` solving the matrix Goursat
integral equation (`Lemma 1` / `\label{Asol}`) via characteristic coordinates
`ξ = (x + y)/2`, `η = (x - y)/2` and the Banach fixed-point theorem in a weighted sup-norm on
`charDomain ℓ`.

## Main declarations

* `Papers.«arxiv-2407.12205».goursatCharKernel`, `goursatKernel`: characteristic and physical
  Volterra fixed-point kernels on `charDomain ℓ` and `omegaClosed ℓ`.
* `Papers.«arxiv-2407.12205».continuous_goursatCharKernel`, `continuous_goursatKernel`: global
  continuity for `C⁰` potentials.
* `Papers.«arxiv-2407.12205».goursatCharKernel_eq_j1_j2`, `goursatCharKernel_eq_volterra`,
  `goursatCharKernel_unique`, `goursatKernel_unique_volterra`: existence and uniqueness of the
  characteristic Volterra solution.

## Source correspondence

* `main.tex` (`arXiv:2407.12205v1`):
  - Section 2, Lemma 1 (`\label{Asol}`, lines 728–744): characteristic Volterra existence and
    uniqueness underlying the transformation kernel `K`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_12205

open Filter Matrix MeasureTheory Set Topology
open scoped BoundedContinuousFunction ContDiff Interval NNReal

/-! ### 1. Characteristic Volterra Picard Construction and Uniqueness -/

section CharacteristicPicard

open scoped Matrix.Norms.Operator

private def volterraOp {N : ℕ} (P Q : ℝ → Matrix (Fin N) (Fin N) ℂ)
    (B : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ) (ξ η : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  (1 / 2 : ℝ) • (∫ r in 0..ξ, (Q r - P r)) + (1 / 2 : ℝ) • (∫ r in 0..η, (Q r - P r)) +
    termJ1 (goursatF P Q B) η + termJ2 (goursatF P Q B) ξ η

private lemma continuous_volterraOp {N : ℕ} {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ}
    {B : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : Continuous P) (hQ : Continuous Q)
    (hB : Continuous (Function.uncurry B)) :
    Continuous (Function.uncurry (volterraOp P Q B)) := by
  have hQP : Continuous (fun r ↦ Q r - P r) := hQ.sub hP
  have hint1 : Continuous (fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) • ∫ r in 0..q.1, (Q r - P r)) :=
    continuous_smul_matrix continuous_const
      ((continuous_matrix_intervalIntegral_right hQP 0).comp continuous_fst)
  have hint2 : Continuous (fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) • ∫ r in 0..q.2, (Q r - P r)) :=
    continuous_smul_matrix continuous_const
      ((continuous_matrix_intervalIntegral_right hQP 0).comp continuous_snd)
  have hG := continuous_goursatF hP hQ hB
  have hj1 : Continuous (fun q : ℝ × ℝ ↦ termJ1 (goursatF P Q B) q.2) := by
    have hinner : Continuous (fun r ↦ ∫ τ in 0..r, goursatF P Q B r τ) :=
      continuous_matrix_parametric_intervalIntegral (G := fun r τ ↦ goursatF P Q B r τ)
        hG continuous_const continuous_id
    change Continuous (fun q : ℝ × ℝ ↦ termJ1 (goursatF P Q B) q.2)
    have heq : (fun q : ℝ × ℝ ↦ termJ1 (goursatF P Q B) q.2) =
        (fun x ↦ ∫ r in 0..x, ∫ τ in 0..r, goursatF P Q B r τ) ∘ Prod.snd := by
      ext q i j; simp [termJ1_def]
    rw [heq]
    exact (continuous_matrix_intervalIntegral_right hinner 0).comp continuous_snd
  have hj2 : Continuous (fun q : ℝ × ℝ ↦ termJ2 (goursatF P Q B) q.1 q.2) := by
    have hinner : Continuous (fun p : ℝ × ℝ ↦ ∫ r in p.2..p.1, goursatF P Q B r p.2) := by
      have hpr : Continuous (fun pr : (ℝ × ℝ) × ℝ ↦ (pr.2, pr.1.2)) :=
        continuous_snd.prodMk ((continuous_snd : Continuous fun p : ℝ × ℝ ↦ p.2).comp
          (continuous_fst : Continuous fun pr : (ℝ × ℝ) × ℝ ↦ pr.1))
      exact continuous_matrix_parametric_intervalIntegral
        (G := fun (p : ℝ × ℝ) (r : ℝ) ↦ goursatF P Q B r p.2)
        ((hG.comp hpr).congr fun _ ↦ rfl) continuous_snd continuous_fst
    have hqτ : Continuous (fun qτ : (ℝ × ℝ) × ℝ ↦ (qτ.1.1, qτ.2)) :=
      ((continuous_fst : Continuous fun p : ℝ × ℝ ↦ p.1).comp
        (continuous_fst : Continuous fun qτ : (ℝ × ℝ) × ℝ ↦ qτ.1)).prodMk continuous_snd
    have heq : (fun q : ℝ × ℝ ↦ termJ2 (goursatF P Q B) q.1 q.2) =
        fun q ↦ ∫ τ in 0..q.2,
          (fun p : ℝ × ℝ ↦ ∫ r in p.2..p.1, goursatF P Q B r p.2) (q.1, τ) := by
      ext q i j; simp [termJ2_def]
    rw [heq]
    exact continuous_matrix_parametric_intervalIntegral
      (G := fun (q : ℝ × ℝ) (τ : ℝ) ↦ ∫ r in τ..q.1, goursatF P Q B r τ)
      ((hinner.comp hqτ).congr fun _ ↦ rfl) continuous_const continuous_snd
  exact ((hint1.add hint2).add hj1).add hj2

private def picardLambda {N : ℕ} (ℓ : ℝ) (P Q : ℝ → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  3 * (supNormIcc (max 0 ℓ) Q + supNormIcc (max 0 ℓ) P) + 1

private lemma one_le_picardLambda {N : ℕ} (ℓ : ℝ) (P Q : ℝ → Matrix (Fin N) (Fin N) ℂ) :
    1 ≤ picardLambda ℓ P Q := by
  have hM : 0 ≤ supNormIcc (max 0 ℓ) Q + supNormIcc (max 0 ℓ) P :=
    add_nonneg (supNormIcc_nonneg _ _) (supNormIcc_nonneg _ _)
  simp only [picardLambda]
  linarith

private def liftChar {N : ℕ} (ℓ : ℝ) (lam : ℝ)
    (g : charDomain (max 0 ℓ) →ᵇ Matrix (Fin N) (Fin N) ℂ) (ξ η : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  let q' := retractChar (max 0 ℓ) (ξ, η)
  Real.exp (lam * (q'.1 + q'.2)) • g ⟨q', retractChar_mem (le_max_left 0 ℓ) (ξ, η)⟩

private lemma continuous_liftChar {N : ℕ} (ℓ lam : ℝ)
    (g : charDomain (max 0 ℓ) →ᵇ Matrix (Fin N) (Fin N) ℂ) :
    Continuous (Function.uncurry (liftChar ℓ lam g)) := by
  have hret := continuous_retractChar (max 0 ℓ)
  have hexp : Continuous (fun q : ℝ × ℝ ↦
      Real.exp (lam * ((retractChar (max 0 ℓ) q).1 + (retractChar (max 0 ℓ) q).2))) :=
    Real.continuous_exp.comp
      (continuous_const.mul ((continuous_fst.comp hret).add (continuous_snd.comp hret)))
  have hg : Continuous (fun q : ℝ × ℝ ↦
      g ⟨retractChar (max 0 ℓ) q, retractChar_mem (le_max_left 0 ℓ) q⟩) :=
    continuous_of_linftyOp (g.continuous.comp (hret.subtype_mk _))
  exact continuous_smul_matrix hexp hg

private def weightedPicardMap {N : ℕ} (ℓ : ℝ) (P Q : ℝ → Matrix (Fin N) (Fin N) ℂ)
    (hP : IsC0MatrixOn (max 0 ℓ) P) (hQ : IsC0MatrixOn (max 0 ℓ) Q)
    (g : charDomain (max 0 ℓ) →ᵇ Matrix (Fin N) (Fin N) ℂ) :
    charDomain (max 0 ℓ) →ᵇ Matrix (Fin N) (Fin N) ℂ :=
  let _inst : CompactSpace (charDomain (max 0 ℓ)) :=
    isCompact_iff_compactSpace.mp (isCompact_charDomain (max 0 ℓ))
  let ℓ₀ := max 0 ℓ
  let lam := picardLambda ℓ P Q
  let P₀ := extendC0 ℓ₀ P
  let Q₀ := extendC0 ℓ₀ Q
  let hP₀ := continuous_extendC0 (le_max_left 0 ℓ) (isC0MatrixOn_iff_continuousOn.mp hP)
  let hQ₀ := continuous_extendC0 (le_max_left 0 ℓ) (isC0MatrixOn_iff_continuousOn.mp hQ)
  let hcont : Continuous (fun q : charDomain ℓ₀ ↦ Real.exp (-lam * (q.1.1 + q.1.2)) •
      volterraOp P₀ Q₀ (liftChar ℓ lam g) q.1.1 q.1.2) :=
    continuous_smul_matrix
      (Real.continuous_exp.comp (continuous_const.mul
        ((continuous_fst.comp continuous_subtype_val).add
          (continuous_snd.comp continuous_subtype_val))))
      ((continuous_volterraOp hP₀ hQ₀ (continuous_liftChar ℓ lam g)).comp continuous_subtype_val)
  BoundedContinuousFunction.mkOfCompact
    ⟨fun q ↦ Real.exp (-lam * (q.1.1 + q.1.2)) •
        volterraOp P₀ Q₀ (liftChar ℓ lam g) q.1.1 q.1.2,
      continuous_linftyOp_of_continuous hcont⟩

private lemma goursatF_sub_j1_j2 {N : ℕ} {P₀ Q₀ : ℝ → Matrix (Fin N) (Fin N) ℂ}
    {B₁ B₂ : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hP₀ : Continuous P₀) (hQ₀ : Continuous Q₀)
    (hB₁ : Continuous (Function.uncurry B₁)) (hB₂ : Continuous (Function.uncurry B₂))
    (ξ η : ℝ) :
    (termJ1 (goursatF P₀ Q₀ B₁) η + termJ2 (goursatF P₀ Q₀ B₁) ξ η) -
      (termJ1 (goursatF P₀ Q₀ B₂) η + termJ2 (goursatF P₀ Q₀ B₂) ξ η) =
    termJ1 (goursatF P₀ Q₀ fun r τ ↦ B₁ r τ - B₂ r τ) η +
      termJ2 (goursatF P₀ Q₀ fun r τ ↦ B₁ r τ - B₂ r τ) ξ η := by
  let ΔB : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ := fun r τ ↦ B₁ r τ - B₂ r τ
  have hF₁ := continuous_goursatF hP₀ hQ₀ hB₁
  have hF₂ := continuous_goursatF hP₀ hQ₀ hB₂
  have hj1 : termJ1 (goursatF P₀ Q₀ B₁) η - termJ1 (goursatF P₀ Q₀ B₂) η =
      termJ1 (goursatF P₀ Q₀ ΔB) η := by
    simp only [termJ1_def]
    have hi1 : Continuous (fun r ↦ ∫ τ in 0..r, goursatF P₀ Q₀ B₁ r τ) :=
      continuous_matrix_parametric_intervalIntegral (G := fun r τ ↦ goursatF P₀ Q₀ B₁ r τ)
        hF₁ continuous_const continuous_id
    have hi2 : Continuous (fun r ↦ ∫ τ in 0..r, goursatF P₀ Q₀ B₂ r τ) :=
      continuous_matrix_parametric_intervalIntegral (G := fun r τ ↦ goursatF P₀ Q₀ B₂ r τ)
        hF₂ continuous_const continuous_id
    rw [intervalIntegral_sub_matrix hi1 hi2]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [intervalIntegral_sub_matrix
      (f := fun τ ↦ goursatF P₀ Q₀ B₁ r τ) (g := fun τ ↦ goursatF P₀ Q₀ B₂ r τ)
      (hF₁.comp (continuous_const.prodMk continuous_id))
      (hF₂.comp (continuous_const.prodMk continuous_id))]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    simp [goursatF_def, ΔB, mul_sub, sub_mul]; abel
  have hj2 : termJ2 (goursatF P₀ Q₀ B₁) ξ η - termJ2 (goursatF P₀ Q₀ B₂) ξ η =
      termJ2 (goursatF P₀ Q₀ ΔB) ξ η := by
    simp only [termJ2_def]
    have hi1 : Continuous (fun τ ↦ ∫ r in τ..ξ, goursatF P₀ Q₀ B₁ r τ) :=
      continuous_matrix_parametric_intervalIntegral (G := fun τ r ↦ goursatF P₀ Q₀ B₁ r τ)
        (hF₁.comp continuous_swap) continuous_id continuous_const
    have hi2 : Continuous (fun τ ↦ ∫ r in τ..ξ, goursatF P₀ Q₀ B₂ r τ) :=
      continuous_matrix_parametric_intervalIntegral (G := fun τ r ↦ goursatF P₀ Q₀ B₂ r τ)
        (hF₂.comp continuous_swap) continuous_id continuous_const
    rw [intervalIntegral_sub_matrix hi1 hi2]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [intervalIntegral_sub_matrix
      (f := fun r ↦ goursatF P₀ Q₀ B₁ r τ) (g := fun r ↦ goursatF P₀ Q₀ B₂ r τ)
      (hF₁.comp (continuous_id.prodMk continuous_const))
      (hF₂.comp (continuous_id.prodMk continuous_const))]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    simp [goursatF_def, ΔB, mul_sub, sub_mul]; abel
  calc (termJ1 (goursatF P₀ Q₀ B₁) η + termJ2 (goursatF P₀ Q₀ B₁) ξ η) -
        (termJ1 (goursatF P₀ Q₀ B₂) η + termJ2 (goursatF P₀ Q₀ B₂) ξ η)
      = (termJ1 (goursatF P₀ Q₀ B₁) η - termJ1 (goursatF P₀ Q₀ B₂) η) +
          (termJ2 (goursatF P₀ Q₀ B₁) ξ η - termJ2 (goursatF P₀ Q₀ B₂) ξ η) := by abel
    _ = termJ1 (goursatF P₀ Q₀ ΔB) η + termJ2 (goursatF P₀ Q₀ ΔB) ξ η := by rw [hj1, hj2]

private lemma contractingWith_weightedPicardMap {N : ℕ} {ℓ : ℝ}
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hP : IsC0MatrixOn (max 0 ℓ) P) (hQ : IsC0MatrixOn (max 0 ℓ) Q) :
    ContractingWith (1 / 2 : ℝ≥0) (weightedPicardMap ℓ P Q hP hQ) := by
  refine ⟨by norm_num, fun g₁ g₂ ↦ ?_⟩
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  let ℓ₀ := max 0 ℓ
  have hℓ₀ : 0 ≤ ℓ₀ := le_max_left 0 ℓ
  let M := supNormIcc ℓ₀ Q + supNormIcc ℓ₀ P
  let lam := picardLambda ℓ P Q
  have hM : 0 ≤ M := add_nonneg (supNormIcc_nonneg _ _) (supNormIcc_nonneg _ _)
  have hlam : 0 < lam := by linarith [one_le_picardLambda ℓ P Q]
  have hPcont : ContinuousOn P (Icc 0 ℓ₀) := isC0MatrixOn_iff_continuousOn.mp hP
  have hQcont : ContinuousOn Q (Icc 0 ℓ₀) := isC0MatrixOn_iff_continuousOn.mp hQ
  let P₀ := extendC0 ℓ₀ P
  let Q₀ := extendC0 ℓ₀ Q
  have hP₀ := continuous_extendC0 hℓ₀ hPcont
  have hQ₀ := continuous_extendC0 hℓ₀ hQcont
  have _instNE : Nonempty (charDomain ℓ₀) :=
    ⟨⟨(0, 0), mem_charDomain_iff.mpr ⟨le_rfl, le_rfl, by simpa using hℓ₀⟩⟩⟩
  rw [BoundedContinuousFunction.dist_le (by positivity)]
  intro q
  have hq := mem_charDomain_iff.mp q.2
  rw [dist_eq_norm]
  let B₁ := liftChar ℓ lam g₁
  let B₂ := liftChar ℓ lam g₂
  let ΔB : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ := fun r τ ↦ B₁ r τ - B₂ r τ
  have hB₁ : Continuous (Function.uncurry B₁) := continuous_liftChar ℓ lam g₁
  have hB₂ : Continuous (Function.uncurry B₂) := continuous_liftChar ℓ lam g₂
  have hdiff : volterraOp P₀ Q₀ B₁ q.1.1 q.1.2 - volterraOp P₀ Q₀ B₂ q.1.1 q.1.2 =
      termJ1 (goursatF P₀ Q₀ ΔB) q.1.2 + termJ2 (goursatF P₀ Q₀ ΔB) q.1.1 q.1.2 := by
    have hsub := goursatF_sub_j1_j2 hP₀ hQ₀ hB₁ hB₂ q.1.1 q.1.2
    calc volterraOp P₀ Q₀ B₁ q.1.1 q.1.2 - volterraOp P₀ Q₀ B₂ q.1.1 q.1.2
        = (termJ1 (goursatF P₀ Q₀ B₁) q.1.2 + termJ2 (goursatF P₀ Q₀ B₁) q.1.1 q.1.2) -
            (termJ1 (goursatF P₀ Q₀ B₂) q.1.2 + termJ2 (goursatF P₀ Q₀ B₂) q.1.1 q.1.2) := by
          simp only [volterraOp]; abel
      _ = termJ1 (goursatF P₀ Q₀ ΔB) q.1.2 + termJ2 (goursatF P₀ Q₀ ΔB) q.1.1 q.1.2 := hsub
  have hbound : ∀ r τ, 0 ≤ τ → τ ≤ r → r + τ ≤ q.1.1 + q.1.2 →
      ‖goursatF P₀ Q₀ ΔB r τ‖ ≤ (M * dist g₁ g₂) * Real.exp (lam * (r + τ)) := by
    intro r τ hτ hτr hrτ
    have hmem : (r, τ) ∈ charDomain ℓ₀ :=
      mem_charDomain_iff.mpr ⟨hτ, hτr, hrτ.trans hq.2.2⟩
    have hadd : r + τ ∈ Icc 0 ℓ₀ := ⟨by linarith, hrτ.trans hq.2.2⟩
    have hsub : r - τ ∈ Icc 0 ℓ₀ := ⟨by linarith, by linarith [hq.2.2]⟩
    have hQle : ‖Q₀ (r + τ)‖ ≤ supNormIcc ℓ₀ Q := by
      simpa [Q₀, extendC0_of_mem Q hadd] using norm_le_supNormIcc hQcont hadd
    have hPle : ‖P₀ (r - τ)‖ ≤ supNormIcc ℓ₀ P := by
      simpa [P₀, extendC0_of_mem P hsub] using norm_le_supNormIcc hPcont hsub
    have hΔle : ‖ΔB r τ‖ ≤ dist g₁ g₂ * Real.exp (lam * (r + τ)) := by
      have hr_eq : retractChar ℓ₀ (r, τ) = (r, τ) := retractChar_of_mem hmem
      have hsum : (retractChar ℓ₀ (r, τ)).1 + (retractChar ℓ₀ (r, τ)).2 = r + τ := by
        rw [hr_eq]
      dsimp only [ΔB, B₁, B₂, liftChar]
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm, hsum]
      exact mul_le_mul_of_nonneg_right
        ((BoundedContinuousFunction.dist_coe_le_dist _).trans' (dist_eq_norm _ _).ge)
        (Real.exp_pos _).le
    have hQnn : 0 ≤ supNormIcc ℓ₀ Q := supNormIcc_nonneg _ _
    have hΔnn : 0 ≤ dist g₁ g₂ * Real.exp (lam * (r + τ)) :=
      mul_nonneg dist_nonneg (Real.exp_pos _).le
    rw [goursatF_def]
    calc ‖Q₀ (r + τ) * ΔB r τ - ΔB r τ * P₀ (r - τ)‖
        ≤ ‖Q₀ (r + τ) * ΔB r τ‖ + ‖ΔB r τ * P₀ (r - τ)‖ := norm_sub_le _ _
      _ ≤ ‖Q₀ (r + τ)‖ * ‖ΔB r τ‖ + ‖ΔB r τ‖ * ‖P₀ (r - τ)‖ :=
          add_le_add (Matrix.linfty_opNorm_mul _ _) (Matrix.linfty_opNorm_mul _ _)
      _ ≤ supNormIcc ℓ₀ Q * (dist g₁ g₂ * Real.exp (lam * (r + τ))) +
            (dist g₁ g₂ * Real.exp (lam * (r + τ))) * supNormIcc ℓ₀ P := by gcongr
      _ = (M * dist g₁ g₂) * Real.exp (lam * (r + τ)) := by simp only [M]; ring
  have hJ := norm_termJ1_add_termJ2_le (G := goursatF P₀ Q₀ ΔB)
    (mul_nonneg hM dist_nonneg) hlam hq.1 hq.2.1 hbound
  change ‖Real.exp (-lam * (q.1.1 + q.1.2)) • volterraOp P₀ Q₀ B₁ q.1.1 q.1.2 -
      Real.exp (-lam * (q.1.1 + q.1.2)) • volterraOp P₀ Q₀ B₂ q.1.1 q.1.2‖ ≤
      ((1 / 2 : ℝ≥0) : ℝ) * dist g₁ g₂
  rw [← smul_sub, hdiff, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (-lam * (q.1.1 + q.1.2)) *
        ‖termJ1 (goursatF P₀ Q₀ ΔB) q.1.2 + termJ2 (goursatF P₀ Q₀ ΔB) q.1.1 q.1.2‖
      ≤ Real.exp (-lam * (q.1.1 + q.1.2)) *
          ((3 / 2 : ℝ) * (M * dist g₁ g₂) * Real.exp (lam * (q.1.1 + q.1.2)) / lam ^ 2) := by
        gcongr
    _ = ((3 / 2 : ℝ) * M / lam ^ 2) * dist g₁ g₂ := by
        have hmul : Real.exp (-lam * (q.1.1 + q.1.2)) * Real.exp (lam * (q.1.1 + q.1.2)) = 1 := by
          rw [← Real.exp_add]; simp
        calc Real.exp (-lam * (q.1.1 + q.1.2)) *
              ((3 / 2 : ℝ) * (M * dist g₁ g₂) * Real.exp (lam * (q.1.1 + q.1.2)) / lam ^ 2)
            = (Real.exp (-lam * (q.1.1 + q.1.2)) * Real.exp (lam * (q.1.1 + q.1.2))) *
                ((3 / 2 : ℝ) * M / lam ^ 2) * dist g₁ g₂ := by ring
          _ = ((3 / 2 : ℝ) * M / lam ^ 2) * dist g₁ g₂ := by rw [hmul, one_mul]
    _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist g₁ g₂ := by
        refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
        have hlam1 : 1 ≤ lam := one_le_picardLambda ℓ P Q
        have hsq : lam ≤ lam ^ 2 := by nlinarith
        have h3M : (3 / 2 : ℝ) * M ≤ (1 / 2 : ℝ) * lam ^ 2 := by
          have : (3 : ℝ) * M ≤ lam := by simp only [lam, picardLambda, M]; linarith
          linarith
        rw [div_le_iff₀ (sq_pos_of_pos hlam)]
        simpa using h3M

private def goursatCharLift {N : ℕ} (ℓ : ℝ) (P Q : ℝ → Matrix (Fin N) (Fin N) ℂ)
    (ξ η : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  by
    classical
    exact if h : IsC0MatrixOn (max 0 ℓ) P ∧ IsC0MatrixOn (max 0 ℓ) Q then
      let f := weightedPicardMap ℓ P Q h.1 h.2
      let hc := contractingWith_weightedPicardMap h.1 h.2
      let g := hc.efixedPoint f 0 (edist_ne_top _ _)
      liftChar ℓ (picardLambda ℓ P Q) g ξ η
    else 0

private lemma continuous_goursatCharLift {N : ℕ} (ℓ : ℝ)
    (P Q : ℝ → Matrix (Fin N) (Fin N) ℂ) :
    Continuous (Function.uncurry (goursatCharLift ℓ P Q)) := by
  classical
  by_cases h : IsC0MatrixOn (max 0 ℓ) P ∧ IsC0MatrixOn (max 0 ℓ) Q
  · have heq : Function.uncurry (goursatCharLift ℓ P Q) = Function.uncurry
        (liftChar ℓ (picardLambda ℓ P Q) ((contractingWith_weightedPicardMap h.1 h.2).efixedPoint
          (weightedPicardMap ℓ P Q h.1 h.2) 0 (edist_ne_top _ _))) := by
      ext ⟨ξ, η⟩; simp [goursatCharLift, h]
    rw [heq]
    exact continuous_liftChar _ _ _
  · have heq : Function.uncurry (goursatCharLift ℓ P Q) = 0 := by
      ext ⟨ξ, η⟩; simp [goursatCharLift, h]
    rw [heq]
    exact continuous_zero

/-- Characteristic transformation kernel `B(ξ, η)` solving the characteristic Volterra equation on
`charDomain ℓ`, extended across `ℝ²` via `extendC0` and `goursatCharLift`. -/
def goursatCharKernel {N : ℕ} (ℓ : ℝ) (P Q : ℝ → Matrix (Fin N) (Fin N) ℂ)
    (ξ η : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  volterraOp (extendC0 (max 0 ℓ) P) (extendC0 (max 0 ℓ) Q) (goursatCharLift ℓ P Q) ξ η

/-- Physical transformation kernel `K(x, y) = B((x + y)/2, (x - y)/2)` solving the Goursat
problem `(2.1)`. -/
def goursatKernel {N : ℕ} (ℓ : ℝ) (P Q : ℝ → Matrix (Fin N) (Fin N) ℂ)
    (x y : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  goursatCharKernel ℓ P Q ((x + y) / 2) ((x - y) / 2)

theorem goursatKernel_def {N : ℕ} (ℓ : ℝ) (P Q : ℝ → Matrix (Fin N) (Fin N) ℂ) (x y : ℝ) :
    goursatKernel ℓ P Q x y = goursatCharKernel ℓ P Q ((x + y) / 2) ((x - y) / 2) := by rfl

private lemma goursatCharKernel_eq_lift {N : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC0MatrixOn ℓ P) (hQ : IsC0MatrixOn ℓ Q)
    {q : ℝ × ℝ} (hq : q ∈ charDomain ℓ) :
    goursatCharKernel ℓ P Q q.1 q.2 = goursatCharLift ℓ P Q q.1 q.2 := by
  have hmax : max 0 ℓ = ℓ := max_eq_right hℓ
  have hPQ : IsC0MatrixOn (max 0 ℓ) P ∧ IsC0MatrixOn (max 0 ℓ) Q := by
    rw [hmax]; exact ⟨hP, hQ⟩
  let f := weightedPicardMap ℓ P Q hPQ.1 hPQ.2
  let hc := contractingWith_weightedPicardMap hPQ.1 hPQ.2
  let g := hc.efixedPoint f 0 (edist_ne_top _ _)
  have hfix : f g = g := hc.efixedPoint_isFixedPt (edist_ne_top _ _)
  have hq' : q ∈ charDomain (max 0 ℓ) := by rw [hmax]; exact hq
  have hfg : f g ⟨q, hq'⟩ = g ⟨q, hq'⟩ := congrFun (congrArg DFunLike.coe hfix) ⟨q, hq'⟩
  have hret : retractChar (max 0 ℓ) q = q := retractChar_of_mem hq'
  have hgl : goursatCharLift ℓ P Q q.1 q.2 =
      Real.exp (picardLambda ℓ P Q * (q.1 + q.2)) • g ⟨q, hq'⟩ := by
    classical
    simp [goursatCharLift, hPQ, liftChar, hret, f, g]
  have hgl' : goursatCharLift ℓ P Q = liftChar ℓ (picardLambda ℓ P Q) g := by
    classical
    ext r τ; simp [goursatCharLift, hPQ, f, g]
  rw [hgl, ← hfg]
  change volterraOp (extendC0 (max 0 ℓ) P) (extendC0 (max 0 ℓ) Q) (goursatCharLift ℓ P Q)
      q.1 q.2 =
    Real.exp (picardLambda ℓ P Q * (q.1 + q.2)) •
      (Real.exp (-picardLambda ℓ P Q * (q.1 + q.2)) •
        volterraOp (extendC0 (max 0 ℓ) P) (extendC0 (max 0 ℓ) Q)
          (liftChar ℓ (picardLambda ℓ P Q) g) q.1 q.2)
  rw [← hgl', smul_smul, ← Real.exp_add]
  simp

/-- Global continuity of the characteristic transformation kernel `goursatCharKernel`. -/
theorem continuous_goursatCharKernel {N : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC0MatrixOn ℓ P) (hQ : IsC0MatrixOn ℓ Q) :
    Continuous (Function.uncurry (goursatCharKernel ℓ P Q)) := by
  have hℓ₀ : 0 ≤ max 0 ℓ := le_max_left 0 ℓ
  have hmax : max 0 ℓ = ℓ := max_eq_right hℓ
  have hP' : IsC0MatrixOn (max 0 ℓ) P := by rw [hmax]; exact hP
  have hQ' : IsC0MatrixOn (max 0 ℓ) Q := by rw [hmax]; exact hQ
  have hP₀ := continuous_extendC0 hℓ₀ (isC0MatrixOn_iff_continuousOn.mp hP')
  have hQ₀ := continuous_extendC0 hℓ₀ (isC0MatrixOn_iff_continuousOn.mp hQ')
  exact continuous_volterraOp hP₀ hQ₀ (continuous_goursatCharLift ℓ P Q)

/-- Global continuity of the physical transformation kernel `goursatKernel`. -/
theorem continuous_goursatKernel {N : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC0MatrixOn ℓ P) (hQ : IsC0MatrixOn ℓ Q) :
    Continuous (Function.uncurry (goursatKernel ℓ P Q)) := by
  have hcomp : Function.uncurry (goursatKernel ℓ P Q) =
      Function.uncurry (goursatCharKernel ℓ P Q) ∘ toChar := by
    ext ⟨x, y⟩ i j
    simp only [Function.uncurry_def, Function.comp_apply, goursatKernel, toChar_apply]
  rw [hcomp]
  exact (continuous_goursatCharKernel hℓ hP hQ).comp continuous_toChar

/-- `goursatCharKernel ℓ P Q` solves the `J₁ + J₂` characteristic Volterra equation on
`charDomain ℓ`. -/
theorem goursatCharKernel_eq_j1_j2 {N : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC0MatrixOn ℓ P) (hQ : IsC0MatrixOn ℓ Q)
    {ξ η : ℝ} (hq : (ξ, η) ∈ charDomain ℓ) :
    let B := goursatCharKernel ℓ P Q
    B ξ η = (1 / 2 : ℝ) • (∫ r in 0..ξ, (Q r - P r)) +
        (1 / 2 : ℝ) • (∫ r in 0..η, (Q r - P r)) +
        (∫ r in 0..η, ∫ τ in 0..r, (Q (r + τ) * B r τ - B r τ * P (r - τ))) +
        (∫ τ in 0..η, ∫ r in τ..ξ, (Q (r + τ) * B r τ - B r τ * P (r - τ))) := by
  dsimp only
  have hq' := mem_charDomain_iff.mp hq
  have hmax : max 0 ℓ = ℓ := max_eq_right hℓ
  let P₀ := extendC0 (max 0 ℓ) P
  let Q₀ := extendC0 (max 0 ℓ) Q
  change volterraOp P₀ Q₀ (goursatCharLift ℓ P Q) ξ η = _
  simp only [volterraOp, termJ1_def, termJ2_def, goursatF_def]
  have hi1 : ∫ r in 0..ξ, (Q₀ r - P₀ r) = ∫ r in 0..ξ, (Q r - P r) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le (hq'.1.trans hq'.2.1)] at hr
    have hmem : r ∈ Icc 0 (max 0 ℓ) := by
      rw [hmax]; exact ⟨hr.1, hr.2.trans (by linarith [hq'.1, hq'.2.2])⟩
    simp [P₀, Q₀, extendC0_of_mem Q hmem, extendC0_of_mem P hmem]
  have hi2 : ∫ r in 0..η, (Q₀ r - P₀ r) = ∫ r in 0..η, (Q r - P r) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hq'.1] at hr
    have hmem : r ∈ Icc 0 (max 0 ℓ) := by
      rw [hmax]; exact ⟨hr.1, hr.2.trans (hq'.2.1.trans (by linarith [hq'.1, hq'.2.2]))⟩
    simp [P₀, Q₀, extendC0_of_mem Q hmem, extendC0_of_mem P hmem]
  have hj1 : ∫ r in 0..η, ∫ τ in 0..r,
        (Q₀ (r + τ) * goursatCharLift ℓ P Q r τ - goursatCharLift ℓ P Q r τ * P₀ (r - τ)) =
      ∫ r in 0..η, ∫ τ in 0..r,
        (Q (r + τ) * goursatCharKernel ℓ P Q r τ - goursatCharKernel ℓ P Q r τ * P (r - τ)) := by
    refine intervalIntegral.integral_congr fun r hr ↦ intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hq'.1] at hr; rw [uIcc_of_le hr.1] at hτ
    have hmem : (r, τ) ∈ charDomain ℓ :=
      mem_charDomain_iff.mpr ⟨hτ.1, hτ.2, by linarith [hr.2, hτ.2, hq'.2.1, hq'.2.2]⟩
    have hmem' := mem_charDomain_iff.mp hmem
    have hadd : r + τ ∈ Icc 0 (max 0 ℓ) := by rw [hmax]; exact ⟨by linarith [hτ.1, hτ.2], hmem'.2.2⟩
    have hsub : r - τ ∈ Icc 0 (max 0 ℓ) := by
      rw [hmax]; exact ⟨by linarith [hτ.2], by linarith [hτ.1, hmem'.2.2]⟩
    rw [← goursatCharKernel_eq_lift hℓ hP hQ hmem]
    simp [P₀, Q₀, extendC0_of_mem Q hadd, extendC0_of_mem P hsub]
  have hj2 : ∫ τ in 0..η, ∫ r in τ..ξ,
        (Q₀ (r + τ) * goursatCharLift ℓ P Q r τ - goursatCharLift ℓ P Q r τ * P₀ (r - τ)) =
      ∫ τ in 0..η, ∫ r in τ..ξ,
        (Q (r + τ) * goursatCharKernel ℓ P Q r τ - goursatCharKernel ℓ P Q r τ * P (r - τ)) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hq'.1] at hτ; rw [uIcc_of_le (hτ.2.trans hq'.2.1)] at hr
    have hmem : (r, τ) ∈ charDomain ℓ :=
      mem_charDomain_iff.mpr ⟨hτ.1, hr.1, by linarith [hr.2, hτ.2, hq'.2.2]⟩
    have hmem' := mem_charDomain_iff.mp hmem
    have hadd : r + τ ∈ Icc 0 (max 0 ℓ) := by rw [hmax]; exact ⟨by linarith [hτ.1, hr.1], hmem'.2.2⟩
    have hsub : r - τ ∈ Icc 0 (max 0 ℓ) := by
      rw [hmax]; exact ⟨by linarith [hr.1], by linarith [hτ.1, hmem'.2.2]⟩
    rw [← goursatCharKernel_eq_lift hℓ hP hQ hmem]
    simp [P₀, Q₀, extendC0_of_mem Q hadd, extendC0_of_mem P hsub]
  rw [hi1, hi2, hj1, hj2]

/-- `goursatCharKernel ℓ P Q` solves the paper's characteristic Volterra integral equation on
`charDomain ℓ`. -/
theorem goursatCharKernel_eq_volterra {N : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC0MatrixOn ℓ P) (hQ : IsC0MatrixOn ℓ Q)
    {ξ η : ℝ} (hq : (ξ, η) ∈ charDomain ℓ) :
    let B := goursatCharKernel ℓ P Q
    B ξ η = (1 / 2 : ℝ) • (∫ r in 0..ξ, (Q r - P r)) +
        (1 / 2 : ℝ) • (∫ r in 0..η, (Q r - P r)) +
        (2 : ℝ) • (∫ r in 0..η, ∫ τ in 0..r, (Q (r + τ) * B r τ - B r τ * P (r - τ))) +
        (∫ r in η..ξ, ∫ τ in 0..η, (Q (r + τ) * B r τ - B r τ * P (r - τ))) := by
  dsimp only
  have hq' := mem_charDomain_iff.mp hq
  have hP₀ := continuous_extendC0 hℓ (isC0MatrixOn_iff_continuousOn.mp hP)
  have hQ₀ := continuous_extendC0 hℓ (isC0MatrixOn_iff_continuousOn.mp hQ)
  have hB := continuous_goursatCharKernel hℓ hP hQ
  have hG := continuous_goursatF hP₀ hQ₀ hB
  let G := goursatF (extendC0 ℓ P) (extendC0 ℓ Q) (goursatCharKernel ℓ P Q)
  have hswap := termJ1_add_termJ2_eq (continuous_linftyOp_of_continuous hG) ξ hq'.1
  have h1 : goursatCharKernel ℓ P Q ξ η =
      (1 / 2 : ℝ) • (∫ r in 0..ξ, (Q r - P r)) + (1 / 2 : ℝ) • (∫ r in 0..η, (Q r - P r)) +
        (termJ1 G η + termJ2 G ξ η) := by
    have hj := goursatCharKernel_eq_j1_j2 hℓ hP hQ hq
    dsimp only at hj
    rw [hj, add_assoc]
    congr 1
    simp only [termJ1_def, termJ2_def, G, goursatF_def]
    congr 1
    · refine intervalIntegral.integral_congr fun r hr ↦
        intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hq'.1] at hr; rw [uIcc_of_le hr.1] at hτ
      have hmem : r + τ ≤ ℓ := by linarith [hr.2, hτ.2, hq'.2.1, hq'.2.2]
      have hadd : r + τ ∈ Icc 0 ℓ := ⟨by linarith [hτ.1, hτ.2], hmem⟩
      have hsub : r - τ ∈ Icc 0 ℓ := ⟨by linarith [hτ.2], by linarith [hτ.1, hmem]⟩
      rw [extendC0_of_mem Q hadd, extendC0_of_mem P hsub]
    · refine intervalIntegral.integral_congr fun τ hτ ↦
        intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hq'.1] at hτ; rw [uIcc_of_le (hτ.2.trans hq'.2.1)] at hr
      have hmem : r + τ ≤ ℓ := by linarith [hr.2, hτ.2, hq'.2.2]
      have hadd : r + τ ∈ Icc 0 ℓ := ⟨by linarith [hτ.1, hr.1], hmem⟩
      have hsub : r - τ ∈ Icc 0 ℓ := ⟨by linarith [hr.1], by linarith [hτ.1, hmem]⟩
      rw [extendC0_of_mem Q hadd, extendC0_of_mem P hsub]
  rw [h1, hswap]
  have hJ1eq : termJ1 G η = ∫ r in 0..η, ∫ τ in 0..r,
      (Q (r + τ) * goursatCharKernel ℓ P Q r τ - goursatCharKernel ℓ P Q r τ * P (r - τ)) := by
    rw [termJ1_def]
    refine intervalIntegral.integral_congr fun r hr ↦ intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hq'.1] at hr; rw [uIcc_of_le hr.1] at hτ
    have hmem : r + τ ≤ ℓ := by linarith [hr.2, hτ.2, hq'.2.1, hq'.2.2]
    have hadd : r + τ ∈ Icc 0 ℓ := ⟨by linarith [hτ.1, hτ.2], hmem⟩
    have hsub : r - τ ∈ Icc 0 ℓ := ⟨by linarith [hτ.2], by linarith [hτ.1, hmem]⟩
    simp [G, goursatF_def, extendC0_of_mem Q hadd, extendC0_of_mem P hsub]
  have hIeq : ∫ r in η..ξ, ∫ τ in 0..η, G r τ = ∫ r in η..ξ, ∫ τ in 0..η,
      (Q (r + τ) * goursatCharKernel ℓ P Q r τ - goursatCharKernel ℓ P Q r τ * P (r - τ)) := by
    refine intervalIntegral.integral_congr fun r hr ↦ intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hq'.2.1] at hr; rw [uIcc_of_le hq'.1] at hτ
    have hmem : r + τ ≤ ℓ := by linarith [hr.2, hτ.2, hq'.2.2]
    have hadd : r + τ ∈ Icc 0 ℓ := ⟨by linarith [hτ.1, hτ.2.trans hr.1], hmem⟩
    have hsub : r - τ ∈ Icc 0 ℓ := ⟨by linarith [hτ.2.trans hr.1], by linarith [hτ.1, hmem]⟩
    simp [G, goursatF_def, extendC0_of_mem Q hadd, extendC0_of_mem P hsub]
  rw [hJ1eq, hIeq, ← add_assoc]

/-- Uniqueness of continuous solutions to the characteristic Volterra equation on
`charDomain ℓ`. -/
theorem goursatCharKernel_unique {N : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC0MatrixOn ℓ P) (hQ : IsC0MatrixOn ℓ Q)
    {B : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hB : ContinuousOn (Function.uncurry B) (charDomain ℓ))
    (hvol : ∀ q ∈ charDomain ℓ,
      B q.1 q.2 = (1 / 2 : ℝ) • (∫ r in 0..q.1, (Q r - P r)) +
        (1 / 2 : ℝ) • (∫ r in 0..q.2, (Q r - P r)) +
        (2 : ℝ) • (∫ r in 0..q.2, ∫ τ in 0..r, (Q (r + τ) * B r τ - B r τ * P (r - τ))) +
        (∫ r in q.2..q.1, ∫ τ in 0..q.2, (Q (r + τ) * B r τ - B r τ * P (r - τ)))) :
    ∀ q ∈ charDomain ℓ, B q.1 q.2 = goursatCharKernel ℓ P Q q.1 q.2 := by
  let B₀ := goursatCharKernel ℓ P Q
  let D : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ := fun ξ η ↦ B ξ η - B₀ ξ η
  have hD : ContinuousOn (Function.uncurry D) (charDomain ℓ) :=
    hB.sub (continuous_goursatCharKernel hℓ hP hQ).continuousOn
  let P₀ := extendC0 ℓ P
  let Q₀ := extendC0 ℓ Q
  have hP₀ := continuous_extendC0 hℓ (isC0MatrixOn_iff_continuousOn.mp hP)
  have hQ₀ := continuous_extendC0 hℓ (isC0MatrixOn_iff_continuousOn.mp hQ)
  let B' : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ := fun r τ ↦
    let q' := retractChar ℓ (r, τ)
    B q'.1 q'.2
  have hB' : Continuous (Function.uncurry B') :=
    hB.comp_continuous (continuous_retractChar ℓ) (retractChar_mem hℓ)
  have hB₀ : Continuous (Function.uncurry B₀) := continuous_goursatCharKernel hℓ hP hQ
  let D₀ : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ := fun r τ ↦ B' r τ - B₀ r τ
  have hD₀ : Continuous (Function.uncurry D₀) := hB'.sub hB₀
  have hFB' := continuous_goursatF hP₀ hQ₀ hB'
  have hFB₀ := continuous_goursatF hP₀ hQ₀ hB₀
  have hFD₀ := continuous_goursatF hP₀ hQ₀ hD₀
  have heq : ∀ q ∈ charDomain ℓ, D q.1 q.2 = (0 : Matrix (Fin N) (Fin N) ℂ) +
      (2 : ℝ) • (∫ r in 0..q.2, ∫ τ in 0..r, (Q (r + τ) * D r τ - D r τ * P (r - τ))) +
      (∫ r in q.2..q.1, ∫ τ in 0..q.2, (Q (r + τ) * D r τ - D r τ * P (r - τ))) := by
    intro q hq
    have hq' := mem_charDomain_iff.mp hq
    have h0 := goursatCharKernel_eq_volterra hℓ hP hQ hq
    dsimp only at h0
    have hqvol := hvol q hq
    have hsub := goursatF_sub_j1_j2 hP₀ hQ₀ hB' hB₀ q.1 q.2
    rw [termJ1_add_termJ2_eq (continuous_linftyOp_of_continuous hFB') q.1 hq'.1,
      termJ1_add_termJ2_eq (continuous_linftyOp_of_continuous hFB₀) q.1 hq'.1,
      termJ1_add_termJ2_eq (continuous_linftyOp_of_continuous hFD₀) q.1 hq'.1] at hsub
    have hB1 : termJ1 (goursatF P₀ Q₀ B') q.2 =
        ∫ r in 0..q.2, ∫ τ in 0..r, (Q (r + τ) * B r τ - B r τ * P (r - τ)) := by
      rw [termJ1_def]
      refine intervalIntegral.integral_congr fun r hr ↦
        intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hq'.1] at hr; rw [uIcc_of_le hr.1] at hτ
      have hmem : (r, τ) ∈ charDomain ℓ :=
        mem_charDomain_iff.mpr ⟨hτ.1, hτ.2, by linarith [hr.2, hτ.2, hq'.2.1, hq'.2.2]⟩
      have hmem' := mem_charDomain_iff.mp hmem
      have hadd : r + τ ∈ Icc 0 ℓ := ⟨by linarith [hτ.1, hτ.2], hmem'.2.2⟩
      have hsubI : r - τ ∈ Icc 0 ℓ := ⟨by linarith [hτ.2], by linarith [hτ.1, hmem'.2.2]⟩
      simp only [goursatF_def, B', retractChar_of_mem hmem, P₀, Q₀]
      rw [extendC0_of_mem Q hadd, extendC0_of_mem P hsubI]
    have hB01 : termJ1 (goursatF P₀ Q₀ B₀) q.2 =
        ∫ r in 0..q.2, ∫ τ in 0..r, (Q (r + τ) * B₀ r τ - B₀ r τ * P (r - τ)) := by
      rw [termJ1_def]
      refine intervalIntegral.integral_congr fun r hr ↦
        intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hq'.1] at hr; rw [uIcc_of_le hr.1] at hτ
      have hmem : r + τ ≤ ℓ := by linarith [hr.2, hτ.2, hq'.2.1, hq'.2.2]
      have hadd : r + τ ∈ Icc 0 ℓ := ⟨by linarith [hτ.1, hτ.2], hmem⟩
      have hsubI : r - τ ∈ Icc 0 ℓ := ⟨by linarith [hτ.2], by linarith [hτ.1, hmem]⟩
      simp only [goursatF_def, P₀, Q₀]
      rw [extendC0_of_mem Q hadd, extendC0_of_mem P hsubI]
    have hD1 : termJ1 (goursatF P₀ Q₀ fun r τ ↦ B' r τ - B₀ r τ) q.2 =
        ∫ r in 0..q.2, ∫ τ in 0..r, (Q (r + τ) * D r τ - D r τ * P (r - τ)) := by
      rw [termJ1_def]
      refine intervalIntegral.integral_congr fun r hr ↦
        intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hq'.1] at hr; rw [uIcc_of_le hr.1] at hτ
      have hmem : (r, τ) ∈ charDomain ℓ :=
        mem_charDomain_iff.mpr ⟨hτ.1, hτ.2, by linarith [hr.2, hτ.2, hq'.2.1, hq'.2.2]⟩
      have hmem' := mem_charDomain_iff.mp hmem
      have hadd : r + τ ∈ Icc 0 ℓ := ⟨by linarith [hτ.1, hτ.2], hmem'.2.2⟩
      have hsubI : r - τ ∈ Icc 0 ℓ := ⟨by linarith [hτ.2], by linarith [hτ.1, hmem'.2.2]⟩
      simp only [goursatF_def, B', D, retractChar_of_mem hmem, P₀, Q₀]
      rw [extendC0_of_mem Q hadd, extendC0_of_mem P hsubI]
    have hB2 : (∫ r in q.2..q.1, ∫ τ in 0..q.2, goursatF P₀ Q₀ B' r τ) =
        ∫ r in q.2..q.1, ∫ τ in 0..q.2, (Q (r + τ) * B r τ - B r τ * P (r - τ)) := by
      refine intervalIntegral.integral_congr fun r hr ↦
        intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hq'.2.1] at hr; rw [uIcc_of_le hq'.1] at hτ
      have hmem : (r, τ) ∈ charDomain ℓ :=
        mem_charDomain_iff.mpr ⟨hτ.1, hτ.2.trans hr.1, by linarith [hr.2, hτ.2, hq'.2.2]⟩
      have hmem' := mem_charDomain_iff.mp hmem
      have hadd : r + τ ∈ Icc 0 ℓ := ⟨by linarith [hτ.1, hτ.2.trans hr.1], hmem'.2.2⟩
      have hsubI : r - τ ∈ Icc 0 ℓ := ⟨by linarith [hτ.2.trans hr.1], by linarith [hτ.1, hmem'.2.2]⟩
      simp only [goursatF_def, B', retractChar_of_mem hmem, P₀, Q₀]
      rw [extendC0_of_mem Q hadd, extendC0_of_mem P hsubI]
    have hB02 : (∫ r in q.2..q.1, ∫ τ in 0..q.2, goursatF P₀ Q₀ B₀ r τ) =
        ∫ r in q.2..q.1, ∫ τ in 0..q.2, (Q (r + τ) * B₀ r τ - B₀ r τ * P (r - τ)) := by
      refine intervalIntegral.integral_congr fun r hr ↦
        intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hq'.2.1] at hr; rw [uIcc_of_le hq'.1] at hτ
      have hmem : r + τ ≤ ℓ := by linarith [hr.2, hτ.2, hq'.2.2]
      have hadd : r + τ ∈ Icc 0 ℓ := ⟨by linarith [hτ.1, hτ.2.trans hr.1], hmem⟩
      have hsubI : r - τ ∈ Icc 0 ℓ := ⟨by linarith [hτ.2.trans hr.1], by linarith [hτ.1, hmem]⟩
      simp only [goursatF_def, P₀, Q₀]
      rw [extendC0_of_mem Q hadd, extendC0_of_mem P hsubI]
    have hD2 : (∫ r in q.2..q.1, ∫ τ in 0..q.2, goursatF P₀ Q₀ (fun r τ ↦ B' r τ - B₀ r τ) r τ) =
        ∫ r in q.2..q.1, ∫ τ in 0..q.2, (Q (r + τ) * D r τ - D r τ * P (r - τ)) := by
      refine intervalIntegral.integral_congr fun r hr ↦
        intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hq'.2.1] at hr; rw [uIcc_of_le hq'.1] at hτ
      have hmem : (r, τ) ∈ charDomain ℓ :=
        mem_charDomain_iff.mpr ⟨hτ.1, hτ.2.trans hr.1, by linarith [hr.2, hτ.2, hq'.2.2]⟩
      have hmem' := mem_charDomain_iff.mp hmem
      have hadd : r + τ ∈ Icc 0 ℓ := ⟨by linarith [hτ.1, hτ.2.trans hr.1], hmem'.2.2⟩
      have hsubI : r - τ ∈ Icc 0 ℓ := ⟨by linarith [hτ.2.trans hr.1], by linarith [hτ.1, hmem'.2.2]⟩
      simp only [goursatF_def, B', D, retractChar_of_mem hmem, P₀, Q₀]
      rw [extendC0_of_mem Q hadd, extendC0_of_mem P hsubI]
    rw [hB1, hB01, hD1, hB2, hB02, hD2] at hsub
    calc D q.1 q.2 = B q.1 q.2 - B₀ q.1 q.2 := rfl
      _ = ((2 : ℝ) • (∫ r in 0..q.2, ∫ τ in 0..r, (Q (r + τ) * B r τ - B r τ * P (r - τ))) +
            (∫ r in q.2..q.1, ∫ τ in 0..q.2, (Q (r + τ) * B r τ - B r τ * P (r - τ)))) -
            ((2 : ℝ) • (∫ r in 0..q.2, ∫ τ in 0..r, (Q (r + τ) * B₀ r τ - B₀ r τ * P (r - τ))) +
            (∫ r in q.2..q.1, ∫ τ in 0..q.2, (Q (r + τ) * B₀ r τ - B₀ r τ * P (r - τ)))) := by
          dsimp only [B₀] at h0 ⊢; rw [hqvol, h0]; abel
      _ = (0 : Matrix (Fin N) (Fin N) ℂ) +
          (2 : ℝ) • (∫ r in 0..q.2, ∫ τ in 0..r, (Q (r + τ) * D r τ - D r τ * P (r - τ))) +
          (∫ r in q.2..q.1, ∫ τ in 0..q.2, (Q (r + τ) * D r τ - D r τ * P (r - τ))) := by
          rw [zero_add, ← hsub]
  have hbound := volterra_char_bound (A₀ := 0) hℓ le_rfl hP hQ hD (H := fun _ _ ↦ 0)
    (fun _ _ ↦ by rw [norm_zero]) heq
  intro q hq
  have hle := hbound q hq
  simp only [mul_zero, zero_mul] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- Uniqueness of physical kernels `K` satisfying the characteristic Volterra equation on
`omegaClosed ℓ`. -/
theorem goursatKernel_unique_volterra {N : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC0MatrixOn ℓ P) (hQ : IsC0MatrixOn ℓ Q)
    {K : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hK : ContinuousOn (Function.uncurry K) (omegaClosed ℓ))
    (hvol : ∀ q ∈ charDomain ℓ,
      let B := fun ξ η ↦ K (ξ + η) (ξ - η)
      B q.1 q.2 = (1 / 2 : ℝ) • (∫ r in 0..q.1, (Q r - P r)) +
        (1 / 2 : ℝ) • (∫ r in 0..q.2, (Q r - P r)) +
        (2 : ℝ) • (∫ r in 0..q.2, ∫ τ in 0..r, (Q (r + τ) * B r τ - B r τ * P (r - τ))) +
        (∫ r in q.2..q.1, ∫ τ in 0..q.2, (Q (r + τ) * B r τ - B r τ * P (r - τ)))) :
    ∀ p ∈ omegaClosed ℓ, K p.1 p.2 = goursatKernel ℓ P Q p.1 p.2 := by
  let B : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ := fun ξ η ↦ K (ξ + η) (ξ - η)
  have hB : ContinuousOn (Function.uncurry B) (charDomain ℓ) :=
    (hK.comp continuous_fromChar.continuousOn fun q hq ↦
      fromChar_mem_omegaClosed_iff.mpr hq).congr fun ⟨ξ, η⟩ _ ↦ by
        simp [B, fromChar_apply]
  have huniq := goursatCharKernel_unique hℓ hP hQ hB hvol
  rintro ⟨x, y⟩ hp
  have hpq := huniq (toChar (x, y)) (toChar_mem_charDomain_iff.mpr hp)
  have hadd : (x + y) / 2 + (x - y) / 2 = x := by ring
  have hsub : (x + y) / 2 - (x - y) / 2 = y := by ring
  rw [toChar_apply] at hpq
  dsimp only [B] at hpq
  rw [hadd, hsub] at hpq
  rw [goursatKernel_def]
  exact hpq

end CharacteristicPicard

end Papers.arxiv_2407_12205
