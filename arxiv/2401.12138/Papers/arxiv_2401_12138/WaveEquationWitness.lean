/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuwei Geng, Jasdeep Singh, Lili Ju, Boris
   Kramer, Zhu Wang, "Gradient Preserving Operator Inference: Data-Driven Reduced-Order Models
   for Equations with Gradient Structure", arXiv:2401.12138, https://arxiv.org/abs/2401.12138,
   DOI: https://doi.org/10.1016/j.cma.2024.117033. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12138.WaveEquationModels

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section 5.2.1 Witness: Non-Degenerate Semi-Discrete Wave Model on `ZMod 4`

Concrete non-degenerate `ZMod 4` oscillating trajectory and discrete error-decomposition witness
for the semi-discrete parameterized wave equation in Section 5.2.1 (lines 995–1294) of Yuwei Geng,
Jasdeep Singh, Lili Ju, Boris Kramer, and Zhu Wang, *Gradient Preserving Operator Inference:
Data-Driven Reduced-Order Models for Equations with Gradient Structure* (`arXiv:2401.12138`,
`manuscript_R1.tex`), accompanying
`Papers.«arxiv-2401.12138».WaveEquationModels`.

## Main declarations

- `Papers.«arxiv-2401.12138».wave_fom_spg_gpOpInf_witness_zmod_four`: non-degenerate `ZMod 4`
  witness (`c = 1/10`, `dx = 1/10`) with cotangent-lift block POD basis
  `Phi = blockPODBasis PhiU PhiU`, explicit non-constant oscillating FOM and *SP-G* / *GP-OpInf*
  ROM trajectories conserving `waveH` and `waveScaledH`, and exact discrete Pythagorean error
  decomposition.

## Source correspondence

- `manuscript_R1.tex`, Section 5.2.1 (L1026–1117), strictly before
  `\end{document}`.

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2401_12138

section Witness

private lemma hasDerivAt_cos_mul (c t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.cos (c * τ)) (-(c * Real.sin (c * t))) t := by
  rw [show -(c * Real.sin (c * t)) = -Real.sin (c * t) * c by ring]
  have hlin : HasDerivAt (fun τ : ℝ ↦ c * τ) c t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul c
  exact (Real.hasDerivAt_cos (c * t)).comp t hlin

private lemma hasDerivAt_sin_mul (c t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.sin (c * τ)) (c * Real.cos (c * t)) t := by
  rw [show c * Real.cos (c * t) = Real.cos (c * t) * c by ring]
  have hlin : HasDerivAt (fun τ : ℝ ↦ c * τ) c t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul c
  exact (Real.hasDerivAt_sin (c * t)).comp t hlin

private lemma hasDerivAt_neg_mul_sin_mul (c t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ -(c * Real.sin (c * τ))) (-(c * c) * Real.cos (c * t)) t := by
  rw [show -(c * c) * Real.cos (c * t) = -(c * (c * Real.cos (c * t))) by ring]
  exact ((hasDerivAt_sin_mul c t).const_mul c).neg

private def zmod4Vec (a b c d : ℝ) : ZMod 4 → ℝ :=
  fun i ↦ match i.val with | 0 => a | 1 => b | 2 => c | _ => d

private lemma zmod4_ext {f g : ZMod 4 → ℝ}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) : f = g := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma sum_zmod4 (f : ZMod 4 → ℝ) :
    ∑ i : ZMod 4, f i = f 0 + f 1 + f 2 + f 3 := by
  exact Fin.sum_univ_four f

private lemma zmod4_periodicLaplacianNeg_alt :
    periodicLaplacianNeg 4 *ᵥ zmod4Vec (1 / 2) (-(1 / 2)) (1 / 2) (-(1 / 2)) =
      (-4 : ℝ) • zmod4Vec (1 / 2) (-(1 / 2)) (1 / 2) (-(1 / 2)) := by
  apply zmod4_ext <;> rw [periodicLaplacianNeg_mulVec]
  · rw [show (0 : ZMod 4) + 1 = 1 from by decide, show (0 : ZMod 4) - 1 = 3 from by decide]
    change (-(1 / 2 : ℝ)) - 2 * (1 / 2) + (-(1 / 2)) = (-4 : ℝ) * (1 / 2); norm_num
  · rw [show (1 : ZMod 4) + 1 = 2 from by decide, show (1 : ZMod 4) - 1 = 0 from by decide]
    change (1 / 2 : ℝ) - 2 * (-(1 / 2)) + (1 / 2) = (-4 : ℝ) * (-(1 / 2)); norm_num
  · rw [show (2 : ZMod 4) + 1 = 3 from by decide, show (2 : ZMod 4) - 1 = 1 from by decide]
    change (-(1 / 2 : ℝ)) - 2 * (1 / 2) + (-(1 / 2)) = (-4 : ℝ) * (1 / 2); norm_num
  · rw [show (3 : ZMod 4) + 1 = 0 from by decide, show (3 : ZMod 4) - 1 = 2 from by decide]
    change (1 / 2 : ℝ) - 2 * (-(1 / 2)) + (1 / 2) = (-4 : ℝ) * (-(1 / 2)); norm_num

/-- Non-degenerate `ZMod 4` witness for the semi-discrete wave equation (`c = 1/10`, `dx = 1/10`)
with cotangent-lift block POD basis `Phi = blockPODBasis PhiU PhiU`, explicit non-constant
oscillating FOM and *SP-G* ROM trajectories conserving `waveH` and `waveScaledH`, and exact
discrete Pythagorean error decomposition. -/
theorem wave_fom_spg_gpOpInf_witness_zmod_four :
    let c : ℝ := 1 / 10
    let dx : ℝ := 1 / 10
    let mode : ZMod 4 → ℝ := fun i ↦ if i = 0 ∨ i = 2 then (1 / 2 : ℝ) else -(1 / 2)
    let PhiU : Matrix (ZMod 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ mode i
    let Phi : Matrix (ZMod 4 ⊕ ZMod 4) (Fin 1 ⊕ Fin 1) ℝ := blockPODBasis PhiU PhiU
    let y : ℝ → ZMod 4 ⊕ ZMod 4 → ℝ := fun t ↦
      Sum.elim (Real.cos (2 * t) • mode) ((-(2 * Real.sin (2 * t))) • mode)
    let yr : ℝ → Fin 1 ⊕ Fin 1 → ℝ := fun t ↦
      Sum.elim (fun _ ↦ Real.cos (2 * t)) (fun _ ↦ -(2 * Real.sin (2 * t)))
    let yr_pert : Fin 2 → Fin 1 ⊕ Fin 1 → ℝ := fun _ ↦ Sum.elim ![1] ![0]
    let y_samp : Fin 2 → ZMod 4 ⊕ ZMod 4 → ℝ := fun j ↦ y (j : ℝ)
    Matrix.IsQOrthonormal (1 : Matrix (ZMod 4 ⊕ ZMod 4) (ZMod 4 ⊕ ZMod 4) ℝ) Phi ∧
      reducedOperator Phi (canonicalSymplecticMat (ZMod 4)) = canonicalSymplecticMat (Fin 1) ∧
      IsGradientFOMTrajectoryOn (canonicalSymplecticMat (ZMod 4)) (waveGradH c dx 4) y Set.univ ∧
      (∀ t : ℝ, waveH c dx 4 (y t) = waveH c dx 4 (y 0)) ∧
      (∀ t : ℝ, waveScaledH c dx 4 (y t) = waveScaledH c dx 4 (y 0)) ∧
      IsGradientFOMTrajectoryOn (reducedOperator Phi (canonicalSymplecticMat (ZMod 4)))
        (reducedGradH (waveGradH c dx 4) Phi) yr Set.univ ∧
      (∀ t : ℝ, reducedH (waveH c dx 4) Phi (yr t) = reducedH (waveH c dx 4) Phi (yr 0)) ∧
      discreteApproxErrorMeasure 1 dx y_samp yr_pert Phi =
        discreteProjErrorMeasure 1 dx y_samp Phi +
          ((1 : ℝ) * dx / 2) *
            ∑ j : Fin 2, Matrix.qNormSq (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
              (Phiᵀ *ᵥ y_samp j - yr_pert j) := by
  dsimp only
  let c : ℝ := 1 / 10
  let dx : ℝ := 1 / 10
  let mode : ZMod 4 → ℝ := fun i ↦ if i = 0 ∨ i = 2 then (1 / 2 : ℝ) else -(1 / 2)
  let PhiU : Matrix (ZMod 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ mode i
  let Phi : Matrix (ZMod 4 ⊕ ZMod 4) (Fin 1 ⊕ Fin 1) ℝ := blockPODBasis PhiU PhiU
  let y : ℝ → ZMod 4 ⊕ ZMod 4 → ℝ := fun t ↦
    Sum.elim (Real.cos (2 * t) • mode) ((-(2 * Real.sin (2 * t))) • mode)
  let yr : ℝ → Fin 1 ⊕ Fin 1 → ℝ := fun t ↦
    Sum.elim (fun _ ↦ Real.cos (2 * t)) (fun _ ↦ -(2 * Real.sin (2 * t)))
  let yr_pert : Fin 2 → Fin 1 ⊕ Fin 1 → ℝ := fun _ ↦ Sum.elim ![1] ![0]
  let y_samp : Fin 2 → ZMod 4 ⊕ ZMod 4 → ℝ := fun j ↦ y (j : ℝ)
  have hmode0 : mode 0 = 1 / 2 := by simp [mode]
  have hmode1 : mode 1 = -(1 / 2) := by
    have h10 : (1 : ZMod 4) ≠ 0 := by decide
    have h12 : (1 : ZMod 4) ≠ 2 := by decide
    simp [mode, h10, h12]
  have hmode2 : mode 2 = 1 / 2 := by simp [mode]
  have hmode3 : mode 3 = -(1 / 2) := by
    have h30 : (3 : ZMod 4) ≠ 0 := by decide
    have h32 : (3 : ZMod 4) ≠ 2 := by decide
    simp [mode, h30, h32]
  have hmode_eq : mode = zmod4Vec (1 / 2) (-(1 / 2)) (1 / 2) (-(1 / 2)) :=
    zmod4_ext hmode0 hmode1 hmode2 hmode3
  have hsum_mode : (∑ i : ZMod 4, mode i * mode i) = 1 := by
    rw [sum_zmod4, hmode0, hmode1, hmode2, hmode3]
    norm_num
  have hPhiU : Matrix.IsQOrthonormal (1 : Matrix (ZMod 4) (ZMod 4) ℝ) PhiU := by
    rw [Matrix.isQOrthonormal_def, Matrix.mul_one]
    ext i j; fin_cases i; fin_cases j
    simpa [PhiU, Matrix.mul_apply, transpose_apply] using hsum_mode
  have hPhi : Matrix.IsQOrthonormal (1 : Matrix (ZMod 4 ⊕ ZMod 4) (ZMod 4 ⊕ ZMod 4) ℝ) Phi :=
    blockPODBasis_isQOrthonormal hPhiU hPhiU
  have hPhiU_id : PhiUᵀ * PhiU = 1 := by
    simpa only [Matrix.mul_one] using
      (Matrix.isQOrthonormal_def (1 : Matrix (ZMod 4) (ZMod 4) ℝ) PhiU).mp hPhiU
  have hredJ : reducedOperator Phi (canonicalSymplecticMat (ZMod 4)) =
      canonicalSymplecticMat (Fin 1) :=
    reducedOperator_blockPOD_canonicalSymplectic_cotangent hPhiU_id
  have hmode : waveNegA c dx 4 *ᵥ mode = (-4 : ℝ) • mode := by
    rw [waveNegA_def, smul_mulVec, hmode_eq, zmod4_periodicLaplacianNeg_alt, smul_smul]
    congr 1; norm_num [c, dx]
  have htrajY : IsGradientFOMTrajectoryOn (canonicalSymplecticMat (ZMod 4))
      (waveGradH c dx 4) y Set.univ := by
    refine isGradientFOMTrajectoryOn_iff.mpr fun t _ ↦ ?_
    rw [← fomRhs_def, show y t = Sum.elim (Real.cos (2 * t) • mode)
      ((-(2 * Real.sin (2 * t))) • mode) from rfl, wave_fomRhs_eq, mulVec_smul, hmode, smul_smul]
    rw [hasDerivAt_pi]
    rintro (i | i)
    · simpa [y] using (hasDerivAt_cos_mul 2 t).smul_const (mode i)
    · have h2 : HasDerivAt (fun τ : ℝ ↦ -(2 * Real.sin (2 * τ))) (Real.cos (2 * t) * -4) t := by
        convert hasDerivAt_neg_mul_sin_mul 2 t using 1; ring
      simpa [y, smul_eq_mul] using h2.smul_const (mode i)
  have hconsY : ∀ t : ℝ, waveH c dx 4 (y t) = waveH c dx 4 (y 0) :=
    fun t ↦ wave_fom_conserves_H c dx 4 (htrajY.mono (Set.subset_univ _))
  have hconsScaledY : ∀ t : ℝ, waveScaledH c dx 4 (y t) = waveScaledH c dx 4 (y 0) :=
    fun t ↦ wave_fom_conserves_scaledH c dx 4 (htrajY.mono (Set.subset_univ _))
  have hPhiU_vec : ∀ s : ℝ, PhiU *ᵥ (fun _ : Fin 1 ↦ s) = s • mode := fun s ↦ by
    ext i; simp [PhiU, mulVec, dotProduct, mul_comm]
  have hPhiU_adj : ∀ s : ℝ, PhiUᵀ *ᵥ (s • mode) = fun _ : Fin 1 ↦ s := fun s ↦ by
    ext j; fin_cases j
    calc (PhiUᵀ *ᵥ (s • mode)) 0 = ∑ i : ZMod 4, mode i * (s * mode i) := by
          simp [PhiU, mulVec, dotProduct]
      _ = s * ∑ i : ZMod 4, mode i * mode i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = s := by rw [hsum_mode, mul_one]
  have htrajYr : IsGradientFOMTrajectoryOn
      (reducedOperator Phi (canonicalSymplecticMat (ZMod 4)))
      (reducedGradH (waveGradH c dx 4) Phi) yr Set.univ := by
    refine isGradientFOMTrajectoryOn_iff.mpr fun t _ ↦ ?_
    have hPhi_yr : Phi *ᵥ yr t = y t := by
      dsimp only [Phi]
      rw [blockPODBasis_def, fromBlocks_mulVec, zero_mulVec, add_zero, zero_mulVec, zero_add]
      change Sum.elim (PhiU *ᵥ (fun _ : Fin 1 ↦ Real.cos (2 * t)))
        (PhiU *ᵥ (fun _ : Fin 1 ↦ -(2 * Real.sin (2 * t)))) = y t
      rw [hPhiU_vec, hPhiU_vec]
    have hgradr : reducedGradH (waveGradH c dx 4) Phi (yr t) =
        Sum.elim (fun _ : Fin 1 ↦ 4 * Real.cos (2 * t))
          (fun _ : Fin 1 ↦ -(2 * Real.sin (2 * t))) := by
      rw [reducedGradH_def, hPhi_yr, waveGradH_def]
      have hy1 : y t ∘ Sum.inl = Real.cos (2 * t) • mode := rfl
      have hy2 : y t ∘ Sum.inr = (-(2 * Real.sin (2 * t))) • mode := rfl
      rw [hy1, hy2, Matrix.neg_mulVec, Matrix.mulVec_smul, hmode, smul_smul, ← neg_smul,
        show -(Real.cos (2 * t) * (-4)) = 4 * Real.cos (2 * t) by ring]
      dsimp only [Phi]
      rw [blockPODBasis_def, fromBlocks_transpose, transpose_zero, fromBlocks_mulVec,
        zero_mulVec, add_zero, zero_mulVec, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr,
        hPhiU_adj, hPhiU_adj]
    rw [hredJ, hgradr, canonicalSymplecticMat_mulVec, hasDerivAt_pi]
    rintro (j | j)
    · exact hasDerivAt_cos_mul 2 t
    · exact (hasDerivAt_neg_mul_sin_mul 2 t).congr_deriv (by
        simp only [Sum.elim_inr, Pi.neg_apply]; ring)
  have hconsYr : ∀ t : ℝ, reducedH (waveH c dx 4) Phi (yr t) =
      reducedH (waveH c dx 4) Phi (yr 0) :=
    fun t ↦ wave_spg_conserves_H c dx 4 Phi (htrajYr.mono (Set.subset_univ _))
  exact ⟨hPhi, hredJ, htrajY, hconsY, hconsScaledY, htrajYr, hconsYr,
    discreteApproxErrorMeasure_eq_add_reduced 1 dx y_samp yr_pert hPhi⟩

end Witness

end Papers.arxiv_2401_12138
