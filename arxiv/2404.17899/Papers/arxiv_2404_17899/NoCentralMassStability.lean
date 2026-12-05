module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna-Monika Muscas, Daniel Pasca, Cristina
   Stoica, "Stability of the regular $n$-gon rotating equilibria with logarithm interaction",
   arXiv:2404.17899, https://arxiv.org/abs/2404.17899. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17899.Linearization
public import Papers.arxiv_2404_17899.BiquadraticStability

/-!
# Linear Stability of the Regular $n$-Ring Without a Central Mass

This module formalizes Section 5 of `arXiv:2404.17899` (`main.tex:1002-1168`): the co-rotating
linearization of the regular $n$-gon relative equilibrium in the central-massless ($M = 0$)
logarithmic $n$-body problem, discrete Fourier block-diagonalization of the $4n \times 4n$
linearization matrix into $n$ mode-wise quartic polynomials, exact evaluation of the mode
determinants $P_j$, and the sharp stability threshold $n \in \{2, 3, 4, 5, 6, 7\}$ (together with
the strict-positivity threshold $n \in \{2, 3, 4, 5, 6\}$ and the $n = 7$ zero-mode boundary).

## Main declarations

- **Co-rotating linearized variations and diagonal coefficient**:
  `masslessLinearizedCorotatingAccel`, `masslessLinearizedCorotatingAccel_eq_sum`,
  `star_masslessLinearizedCorotatingAccel_eq_sum`, `masslessCoeffB`, `masslessCoeffB_def`,
  `masslessCoeffB_eq_complex_sum`, `masslessCoeffB_eq_of_angVelSq`,
  `masslessLinearizedCorotatingAccel_eq`.
- **Block-circulant linearization matrix**: `masslessBlockD`, `masslessBlockN`,
  `masslessStiffnessBlockSeq`, `masslessStiffnessBlockCirculant`, `masslessLinearizationMatrix`.
- **Fourier block-diagonalization and quartic mode polynomials**: `masslessModeStiffnessBlock`,
  `blockCirculantFreq_masslessStiffnessBlockSeq_neg`, `masslessModeProdP`,
  `masslessModeProdP_def`, `masslessModeCharPoly`, `det_masslessModeCharMatrix`,
  `charpoly_masslessLinearizationMatrix`, `masslessModeDiscriminant_nonneg`,
  `masslessModeProdP_eq_one_sub_sq`, `masslessModeProdP_eq`,
  `allRootsPurelyImaginary_masslessModeCharPoly_iff`, `pos_masslessModeProdP_iff`.
- **Stability classification and $n = 7$ boundary**:
  `isSpectrallyLinearlyStable_masslessLinearizationMatrix_iff`,
  `isSpectrallyLinearlyStable_masslessLinearizationMatrix_iff_le`, `forall_modeProdP_pos_iff`,
  `not_isSpectrallyLinearlyStable_masslessLinearizationMatrix_of_eight_le`,
  `isSpectrallyLinearlyStable_massless_seven_witness`, `massless_seven_zero_mode_witness`.

## Source correspondence

Anchored to `main.tex` (Section 5):

- `\label{wcm1}`: `isMasslessLogNBodySolution_ngon_iff` (in `RelativeEquilibrium.lean`).
- `\label{wcm2}`, `\label{wcm3}`: `masslessLinearizedCorotatingAccel`,
  `masslessLinearizedCorotatingAccel_eq_sum`, `star_masslessLinearizedCorotatingAccel_eq_sum`,
  `masslessLinearizedCorotatingAccel_eq`.
- `\label{wcm4}`, `\label{wcm5}`: `masslessCoeffB`, `masslessCoeffB_def`,
  `masslessCoeffB_eq_complex_sum`, `masslessCoeffB_eq_of_angVelSq`, `masslessBlockD`,
  `masslessBlockN`, `masslessStiffnessBlockSeq`, `masslessStiffnessBlockCirculant`,
  `masslessLinearizationMatrix`.
- `\label{wcm8}`, `\label{wcm11}`:
  `masslessModeStiffnessBlock`, `blockCirculantFreq_masslessStiffnessBlockSeq_neg`,
  `masslessModeProdP`, `masslessModeCharPoly`, `det_masslessModeCharMatrix`,
  `charpoly_masslessLinearizationMatrix`, `masslessModeDiscriminant_nonneg`,
  `masslessModeProdP_eq_one_sub_sq`, `masslessModeProdP_eq`,
  `allRootsPurelyImaginary_masslessModeCharPoly_iff`.
- `\label{th: sec}`: `isSpectrallyLinearlyStable_masslessLinearizationMatrix_iff`,
  `isSpectrallyLinearlyStable_masslessLinearizationMatrix_iff_le`, `forall_modeProdP_pos_iff`,
  `not_isSpectrallyLinearlyStable_masslessLinearizationMatrix_of_eight_le`,
  `isSpectrallyLinearlyStable_massless_seven_witness`, `massless_seven_zero_mode_witness`.

## Formalization Notes

- In `\label{wcm5}` (`main.tex:1087`), a minus sign before the off-diagonal block
  `[[0, b], [b, 0]]` in `D` was omitted in TeX (whereas `\label{wcm2}` has `- e^{i\theta_{k-j}}`
  and `\label{wcm8}` uses `C_j / r^2 - b`).
- In `\label{wcm5}` (`main.tex:1094`), the factor `1 / r^2` in `N_k` was omitted in TeX
  (whereas `\label{wcm2}` and `\label{wcm8}` carry `1 / r^2`).
- In the unnumbered display following `\label{wcm11}` (`main.tex:1150`), the overall positive
  factor `\omega^4 = (n - 1)^2 / (4 r^4)` from `\label{wcm11}` was omitted.
- In Theorem `\label{th: sec}` (`main.tex:1167`), the statement lists `n = 2, 3, 4, 5, 6`,
  omitting the boundary ring `n = 7` where `P_3 = P_4 = 0` and all characteristic roots
  `0, 0, ± i \sqrt{2} \omega` still lie on the imaginary axis (`Re(\lambda) = 0`).
-/

namespace Papers.arxiv_2404_17899

open scoped Kronecker Matrix

public section

/-! ### Linearized co-rotating variations and diagonal coefficient
-/

/-- Linearized co-rotating acceleration operator for the central-massless logarithmic $n$-ring
(excluding the Coriolis term `-2 i ω δ\dot{w}_j`):
`ω^2 * δw_j + ∑_{k ≠ j} logForceDeriv ε_{k,j,e} δε_{k,j}`. -/
noncomputable def masslessLinearizedCorotatingAccel (r ω : ℝ) (n : ℕ)
    (δw : Fin n → ℂ) (j : Fin n) : ℂ :=
  (ω : ℂ) ^ 2 * δw j +
    ∑ k ∈ Finset.univ.erase j,
      logForceDeriv (corotatingRelDisp n (corotatingEquilibrium r n) k.castSucc j.castSucc)
        (corotatingRelDisp n (Fin.lastCases 0 δw) k.castSucc j.castSucc)

/-- Explicit sum representation of `masslessLinearizedCorotatingAccel`: for
`r ≠ 0`,
`ω^2 * δw_j + ∑_{k ≠ j} (conj(δw_k) - exp(I * θ_{k-j}) * conj(δw_j)) / (4 r^2 sin^2(π(k-j)/n))`. -/
theorem masslessLinearizedCorotatingAccel_eq_sum {r : ℝ} (hr : r ≠ 0) (ω : ℝ) (n : ℕ)
    (δw : Fin n → ℂ) (j : Fin n) :
    masslessLinearizedCorotatingAccel r ω n δw j =
      (ω : ℂ) ^ 2 * δw j +
        ∑ k ∈ Finset.univ.erase j,
          (star (δw k) - ngonRoot n (k - j).val * star (δw j)) /
            ((4 * r ^ 2 * Real.sin (Real.pi * ((k - j).val : ℕ) / n) ^ 2 : ℝ) : ℂ) := by
  rw [masslessLinearizedCorotatingAccel]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [logForceDeriv_equilibrium_outer hr n (Finset.ne_of_mem_erase hk)]
  simp only [Fin.lastCases_castSucc]

/-- Complex-conjugate linearized co-rotating acceleration equation. -/
theorem star_masslessLinearizedCorotatingAccel_eq_sum {r : ℝ} (hr : r ≠ 0) (ω : ℝ) (n : ℕ)
    (δw : Fin n → ℂ) (j : Fin n) :
    star (masslessLinearizedCorotatingAccel r ω n δw j) =
      (ω : ℂ) ^ 2 * star (δw j) +
        ∑ k ∈ Finset.univ.erase j,
          (δw k - star (ngonRoot n (k - j).val) * δw j) /
            ((4 * r ^ 2 * Real.sin (Real.pi * ((k - j).val : ℕ) / n) ^ 2 : ℝ) : ℂ) := by
  have hstar_real : ∀ x : ℝ, star (x : ℂ) = (x : ℂ) := fun x ↦ Complex.conj_ofReal x
  rw [masslessLinearizedCorotatingAccel_eq_sum hr]
  simp only [star_add, star_mul, star_pow, star_sum, star_div₀, star_sub, star_star, hstar_real]
  refine congr_arg₂ _ (by ring) (Finset.sum_congr rfl fun k _ ↦ ?_)
  ring

/-- Diagonal linearization coefficient
`b = (1 / (4 * r^2)) * ∑_{k=1}^{n-1} cos(2 * π * k / n) / sin^2(π * k / n)`. -/
@[expose] noncomputable def masslessCoeffB (r : ℝ) (n : ℕ) : ℝ :=
  (1 / (4 * r ^ 2)) * PaperLib.Real.fourierCosecantSqSum n 1

/-- Definitional unfolding of `masslessCoeffB`. -/
theorem masslessCoeffB_def (r : ℝ) (n : ℕ) :
    masslessCoeffB r n = (1 / (4 * r ^ 2)) * PaperLib.Real.fourierCosecantSqSum n 1 :=
  rfl

/-- Complex exponential sum identity for `masslessCoeffB`:
`(b : ℂ) = (1 / (4 * r^2)) * ∑_{k=1}^{n-1} exp(-2 * π * I * k / n) / sin^2(π * k / n)`. -/
theorem masslessCoeffB_eq_complex_sum (r : ℝ) (n : ℕ) :
    (masslessCoeffB r n : ℂ) =
      ((1 / (4 * r ^ 2) : ℝ) : ℂ) *
        ∑ k ∈ Finset.Ico 1 n,
          Complex.exp (-2 * Real.pi * Complex.I * k / n) /
            (Real.sin (Real.pi * k / n) : ℂ) ^ 2 := by
  have hsum :
      ∑ k ∈ Finset.Ico 1 n,
          Complex.exp (-2 * Real.pi * Complex.I * k / n) /
            (Real.sin (Real.pi * k / n) : ℂ) ^ 2 =
        (PaperLib.Real.fourierCosecantSqSum n 1 : ℂ) := by
    have h1 := PaperLib.Complex.sum_exp_neg_two_pi_I_mul_div_sin_sq n 1
    simp only [Nat.cast_one, mul_one] at h1
    rw [h1, PaperLib.Complex.fourierCosecantSqSum_eq_ofReal]
  rw [masslessCoeffB_def, Complex.ofReal_mul, hsum]

/-- Closed-form evaluation `b = ω^2 * (n - 5) / 6` under `r^2 * ω^2 = (n - 1) / 2` for `2 ≤ n`
and `r ≠ 0`. -/
theorem masslessCoeffB_eq_of_angVelSq {n : ℕ} (hn : 2 ≤ n) {r ω : ℝ} (hr : r ≠ 0)
    (hrel : r ^ 2 * ω ^ 2 = ((n : ℝ) - 1) / 2) :
    masslessCoeffB r n = ω ^ 2 * ((n : ℝ) - 5) / 6 := by
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  have hinv : 1 / (4 * r ^ 2) = ω ^ 2 / (2 * ((n : ℝ) - 1)) := by
    field_simp [hr2, hn1]
    linarith
  rw [masslessCoeffB_def, hinv, PaperLib.Real.fourierCosecantSqSum_one (by omega : 1 ≤ n)]
  field_simp [hn1]
  ring

/-- Separated diagonal and off-diagonal form of `masslessLinearizedCorotatingAccel` for `2 ≤ n` and
`r ≠ 0`. -/
theorem masslessLinearizedCorotatingAccel_eq {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : r ≠ 0)
    (ω : ℝ) (δw : Fin n → ℂ) (j : Fin n) :
    masslessLinearizedCorotatingAccel r ω n δw j =
      (ω : ℂ) ^ 2 * δw j + ((-masslessCoeffB r n : ℝ) : ℂ) * star (δw j) +
        ∑ k ∈ Finset.univ.erase j,
          (1 / ((4 * r ^ 2 * Real.sin (Real.pi * ((k - j).val : ℕ) / n) ^ 2 : ℝ) : ℂ)) *
            star (δw k) := by
  rw [masslessLinearizedCorotatingAccel_eq_sum hr]
  have hterm : ∀ k ∈ Finset.univ.erase j,
      (star (δw k) - ngonRoot n (k - j).val * star (δw j)) /
          ((4 * r ^ 2 * Real.sin (Real.pi * ((k - j).val : ℕ) / n) ^ 2 : ℝ) : ℂ) =
        (-((1 / (4 * r ^ 2) : ℝ) : ℂ) *
            (ngonRoot n (k - j).val /
              ((Real.sin (Real.pi * ((k - j).val : ℕ) / n) ^ 2 : ℝ) : ℂ)) * star (δw j)) +
          (1 / ((4 * r ^ 2 * Real.sin (Real.pi * ((k - j).val : ℕ) / n) ^ 2 : ℝ) : ℂ)) *
            star (δw k) := by
    intro k _
    push_cast; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    sum_ngonRoot_div_sin_sq hn j]
  have hb :
      -((1 / (4 * r ^ 2) : ℝ) : ℂ) * ((((n : ℝ) - 1) * ((n : ℝ) - 5) / 3 : ℝ) : ℂ) =
        ((-masslessCoeffB r n : ℝ) : ℂ) := by
    rw [masslessCoeffB_def, PaperLib.Real.fourierCosecantSqSum_one (by omega : 1 ≤ n)]
    push_cast; ring
  rw [hb]; ring

/-! ### Block-circulant linearization matrix -/

/-- Diagonal `2 × 2` stiffness block `D` for the central-massless $n$-ring. -/
noncomputable def masslessBlockD (r ω : ℝ) (n : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b : Fin 2 ↦
    if a = b then (ω : ℂ) ^ 2 else ((-masslessCoeffB r n : ℝ) : ℂ)

/-- Off-diagonal `2 × 2` circulant stiffness block `N_k` for the central-massless $n$-ring. -/
noncomputable def masslessBlockN (r : ℝ) (n : ℕ) (k : Fin n) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b : Fin 2 ↦
    if a = b then 0 else 1 / ((4 * r ^ 2 * Real.sin (Real.pi * k.val / n) ^ 2 : ℝ) : ℂ)

/-- Generating sequence `m ↦ B m` for `Matrix.blockCirculant`: `B 0 = D` and `B (-k) = N_k` for
`k ≠ 0`. -/
noncomputable def masslessStiffnessBlockSeq (r ω : ℝ) (n : ℕ) (m : Fin n) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  if m.val = 0 then masslessBlockD r ω n else masslessBlockN r n (-m)

/-- Lower-left `2n × 2n` block-circulant stiffness matrix for the central-massless $n$-ring. -/
noncomputable def masslessStiffnessBlockCirculant (r ω : ℝ) (n : ℕ) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
  Matrix.blockCirculant (masslessStiffnessBlockSeq r ω n)

/-- Full `4n × 4n` first-order linearization matrix for the central-massless regular $n$-ring. -/
noncomputable def masslessLinearizationMatrix (r ω : ℝ) (n : ℕ) :
    Matrix ((Fin n × Fin 2) ⊕ (Fin n × Fin 2)) ((Fin n × Fin 2) ⊕ (Fin n × Fin 2)) ℂ :=
  blockCompanionMatrix (masslessStiffnessBlockCirculant r ω n)
    ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ blockOmega ω)

/-! ### Fourier block-diagonalization and quartic mode polynomials (`\label{wcm8}`–`\label{wcm11}`)
-/

/-- Explicit `2 × 2` mode-`j` stiffness block `D + ∑_{k=1}^{n-1} ρ_j^k N_k` for the
central-massless $n$-ring. -/
noncomputable def masslessModeStiffnessBlock (r ω : ℝ) (n : ℕ) (j : Fin n) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b : Fin 2 ↦
    if a = b then (ω : ℂ) ^ 2
    else (((1 / r ^ 2) * modeCoeffC n j.val - masslessCoeffB r n : ℝ) : ℂ)

private lemma exp_neg_fin_mul_eq_ngonRoot {n : ℕ} [NeZero n] (j k : Fin n) :
    Complex.exp (2 * Real.pi * Complex.I * ((-j : Fin n) : ℂ) * ((-k : Fin n) : ℂ) / (n : ℂ)) =
      ngonRoot n (j.val * k.val) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hmod_neg : ∀ x : Fin n, ((-x : Fin n).val : ℤ) ≡ -(x.val : ℤ) [ZMOD (n : ℤ)] := by
    intro x
    rw [Fin.val_neg]
    split_ifs with hx0
    · simp [hx0]
    · have hxle : x.val ≤ n := x.isLt.le
      have hdiff : ((n - x.val : ℕ) : ℤ) = (n : ℤ) + (-(x.val : ℤ)) := by omega
      rw [hdiff]; simp
  have hprod : ((-j : Fin n).val : ℤ) * ((-k : Fin n).val : ℤ) ≡
      (j.val : ℤ) * (k.val : ℤ) [ZMOD (n : ℤ)] := by
    simpa [neg_mul_neg] using (hmod_neg j).mul (hmod_neg k)
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hprod.symm
  have hq_c : (((-j : Fin n).val : ℂ) * ((-k : Fin n).val : ℂ)) =
      (j.val : ℂ) * (k.val : ℂ) + (n : ℂ) * (q : ℂ) := by
    have hq' : ((-j : Fin n).val : ℤ) * ((-k : Fin n).val : ℤ) =
        (j.val : ℤ) * (k.val : ℤ) + (n : ℤ) * q := by linarith
    exact_mod_cast hq'
  rw [ngonRoot_def, ngonAngle_def]
  have harg : 2 * Real.pi * Complex.I * ((-j : Fin n) : ℂ) * ((-k : Fin n) : ℂ) / (n : ℂ) =
      Complex.I * ((2 * Real.pi * ((j.val * k.val : ℕ) : ℝ) / n : ℝ) : ℂ) +
        (q : ℂ) * (2 * Real.pi * Complex.I) := by
    have hmul : 2 * Real.pi * Complex.I * ((-j : Fin n) : ℂ) * ((-k : Fin n) : ℂ) =
        2 * Real.pi * Complex.I * (((-j : Fin n).val : ℂ) * ((-k : Fin n).val : ℂ)) := by ring
    rw [hmul, hq_c]; push_cast; field_simp [hn0]
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Fourier block evaluation at dual mode `-j`:
`Matrix.blockCirculantFreq (masslessStiffnessBlockSeq r ω n) (-j) =`
`masslessModeStiffnessBlock r ω n j` for every `2 ≤ n` and `j : Fin n`. -/
theorem blockCirculantFreq_masslessStiffnessBlockSeq_neg {n : ℕ} (hn : 2 ≤ n) (r ω : ℝ)
    (j : Fin n) :
    Matrix.blockCirculantFreq (masslessStiffnessBlockSeq r ω n) (-j) =
      masslessModeStiffnessBlock r ω n j := by
  have hne : NeZero n := ⟨by omega⟩
  rw [Matrix.blockCirculantFreq_def,
    ← Equiv.sum_comp (Equiv.neg (Fin n))
      (fun d ↦ Complex.exp (2 * Real.pi * Complex.I * ((-j : Fin n) : ℂ) * (d : ℂ) /
        (n : ℂ)) • masslessStiffnessBlockSeq r ω n d),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))]
  simp only [Equiv.neg_apply]
  have h0 :
      Complex.exp (2 * Real.pi * Complex.I * ((-j : Fin n) : ℂ) * ((-0 : Fin n) : ℂ) /
        (n : ℂ)) • masslessStiffnessBlockSeq r ω n (-0) = masslessBlockD r ω n := by
    simp [masslessStiffnessBlockSeq]
  rw [h0]
  have hsum :
      ∑ k ∈ Finset.univ.erase (0 : Fin n),
          Complex.exp (2 * Real.pi * Complex.I * ((-j : Fin n) : ℂ) * ((-k : Fin n) : ℂ) /
            (n : ℂ)) • masslessStiffnessBlockSeq r ω n (-k) =
        ∑ m ∈ Finset.Ico 1 n,
          ngonRoot n (j.val * m) •
            Matrix.of fun a b : Fin 2 ↦
              if a = b then 0
              else 1 / ((4 * r ^ 2 * Real.sin (Real.pi * m / n) ^ 2 : ℝ) : ℂ) := by
    have hterm : ∀ k ∈ Finset.univ.erase (0 : Fin n),
        Complex.exp (2 * Real.pi * Complex.I * ((-j : Fin n) : ℂ) * ((-k : Fin n) : ℂ) /
          (n : ℂ)) • masslessStiffnessBlockSeq r ω n (-k) =
          ngonRoot n (j.val * k.val) •
            Matrix.of fun a b : Fin 2 ↦
              if a = b then 0
              else 1 / ((4 * r ^ 2 * Real.sin (Real.pi * k.val / n) ^ 2 : ℝ) : ℂ) := by
      intro k hk
      have hk0 : k ≠ 0 := Finset.ne_of_mem_erase hk
      have hneg_k0 : (-k).val ≠ 0 := fun hval ↦ hk0 (neg_eq_zero.mp (Fin.ext hval))
      simp only [masslessStiffnessBlockSeq, hneg_k0, ↓reduceIte, neg_neg,
        exp_neg_fin_mul_eq_ngonRoot]
      rfl
    rw [Finset.sum_congr rfl hterm]
    exact PaperLib.Fin.sum_univ_erase_zero_eq_sum_Ico (fun m : ℕ ↦
      ngonRoot n (j.val * m) •
        Matrix.of fun a b : Fin 2 ↦
          if a = b then 0
          else 1 / ((4 * r ^ 2 * Real.sin (Real.pi * m / n) ^ 2 : ℝ) : ℂ))
  rw [hsum]
  have hoff_sum :
      ∑ m ∈ Finset.Ico 1 n,
          ngonRoot n (j.val * m) *
            (1 / ((4 * r ^ 2 * Real.sin (Real.pi * m / n) ^ 2 : ℝ) : ℂ)) =
        ((1 / r ^ 2 : ℝ) : ℂ) * (modeCoeffC n j.val : ℂ) := by
    have h1 :
        ∑ m ∈ Finset.Ico 1 n,
            ngonRoot n (j.val * m) / ((4 * Real.sin (Real.pi * m / n) ^ 2 : ℝ) : ℂ) =
          ((1 / 4 : ℝ) : ℂ) * PaperLib.Complex.fourierCosecantSqSum n j.val := by
      rw [PaperLib.Complex.fourierCosecantSqSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [ngonRoot_def, ngonAngle_def]
      have harg : Complex.I * ((2 * Real.pi * ((j.val * m : ℕ) : ℝ) / n : ℝ) : ℂ) =
          2 * Real.pi * Complex.I * (m : ℂ) * (j.val : ℂ) / (n : ℂ) := by push_cast; ring
      rw [harg]; push_cast; ring
    have hc : ∑ m ∈ Finset.Ico 1 n,
        ngonRoot n (j.val * m) / ((4 * Real.sin (Real.pi * m / n) ^ 2 : ℝ) : ℂ) =
        (modeCoeffC n j.val : ℂ) := by
      rw [h1, PaperLib.Complex.fourierCosecantSqSum_eq_ofReal, modeCoeffC_def]; push_cast; ring
    rw [← hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    push_cast; ring
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply,
      masslessBlockD, masslessModeStiffnessBlock, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
      zero_ne_one, one_ne_zero, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero]
  · rw [hoff_sum]; push_cast; ring
  · rw [hoff_sum]; push_cast; ring

/-- Mode-`j` quadratic product `P_j = ω^4 - (C_j / r^2 - b)^2`. -/
@[expose] noncomputable def masslessModeProdP (r ω : ℝ) (n : ℕ) (j : Fin n) : ℝ :=
  ω ^ 4 - ((1 / r ^ 2) * modeCoeffC n j.val - masslessCoeffB r n) ^ 2

/-- Definitional unfolding of `masslessModeProdP`. -/
theorem masslessModeProdP_def (r ω : ℝ) (n : ℕ) (j : Fin n) :
    masslessModeProdP r ω n j =
      ω ^ 4 - ((1 / r ^ 2) * modeCoeffC n j.val - masslessCoeffB r n) ^ 2 :=
  rfl

/-- Mode-`j` quartic characteristic polynomial
`λ^4 + 2 ω^2 λ^2 + P_j = biquadraticPoly (2 * ω^2) (masslessModeProdP r ω n j)`. -/
noncomputable def masslessModeCharPoly (r ω : ℝ) (n : ℕ) (j : Fin n) : Polynomial ℂ :=
  biquadraticPoly (2 * ω ^ 2) (masslessModeProdP r ω n j)

/-- Determinant of the `2 × 2` mode-`j` characteristic matrix
`X^2 I - X Ω - masslessModeStiffnessBlock` equals `masslessModeCharPoly r ω n j`. -/
theorem det_masslessModeCharMatrix (r ω : ℝ) (n : ℕ) (j : Fin n) :
    ((Polynomial.X : Polynomial ℂ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) -
      (Polynomial.X : Polynomial ℂ) • (blockOmega ω).map Polynomial.C -
      (masslessModeStiffnessBlock r ω n j).map Polynomial.C).det =
      masslessModeCharPoly r ω n j := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
    Matrix.of_apply, blockOmega_apply, masslessModeStiffnessBlock, smul_eq_mul,
    zero_ne_one, one_ne_zero, ↓reduceIte, mul_one, mul_zero,
    map_zero, zero_sub]
  have hI2 : (Polynomial.C Complex.I : Polynomial ℂ) ^ 2 = -1 := by
    rw [sq, ← Polynomial.C_mul, Complex.I_mul_I, Polynomial.C_neg, Polynomial.C_1]
  simp only [Polynomial.C_neg, Polynomial.C_mul, Polynomial.C_pow, map_ofNat]
  have hexp :
      ((Polynomial.X : Polynomial ℂ) ^ 2 -
          (Polynomial.X : Polynomial ℂ) * (-2 * Polynomial.C Complex.I * Polynomial.C (ω : ℂ)) -
          Polynomial.C (ω : ℂ) ^ 2) *
        ((Polynomial.X : Polynomial ℂ) ^ 2 -
          (Polynomial.X : Polynomial ℂ) * (2 * Polynomial.C Complex.I * Polynomial.C (ω : ℂ)) -
          Polynomial.C (ω : ℂ) ^ 2) =
      (Polynomial.X : Polynomial ℂ) ^ 4 -
        4 * (Polynomial.C Complex.I) ^ 2 *
          Polynomial.C (ω : ℂ) ^ 2 * (Polynomial.X : Polynomial ℂ) ^ 2 -
        2 * Polynomial.C (ω : ℂ) ^ 2 * (Polynomial.X : Polynomial ℂ) ^ 2 +
        Polynomial.C (ω : ℂ) ^ 4 := by
    ring
  rw [hexp, hI2]
  have hC2 : (Polynomial.C ((2 * ω ^ 2 : ℝ) : ℂ) : Polynomial ℂ) =
      2 * Polynomial.C (ω : ℂ) ^ 2 := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow, Polynomial.C_mul,
      map_ofNat, Polynomial.C_pow]
  simp only [masslessModeCharPoly, biquadraticPoly_def, masslessModeProdP_def, Complex.ofReal_sub,
    Complex.ofReal_pow, Polynomial.C_sub, Polynomial.C_pow, hC2]
  ring

/-- Characteristic polynomial factorization of the central-massless `4n × 4n` linearization matrix
for `2 ≤ n`:
`(masslessLinearizationMatrix r ω n).charpoly = ∏ j : Fin n, masslessModeCharPoly r ω n j`. -/
theorem charpoly_masslessLinearizationMatrix {n : ℕ} (hn : 2 ≤ n) (r ω : ℝ) :
    (masslessLinearizationMatrix r ω n).charpoly =
      ∏ j : Fin n, masslessModeCharPoly r ω n j := by
  have hne : NeZero n := ⟨by omega⟩
  rw [masslessLinearizationMatrix, charpoly_blockCompanionMatrix]
  set U : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
    Matrix.posDFTMatrix n ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hU_unit : U * Uᴴ = 1 := by
    simp only [U, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.posDFTMatrix_mul_conjTranspose_self, Matrix.one_mul,
      Matrix.one_kronecker_one]
  have hU_det : (U.map Polynomial.C).det * (Uᴴ.map Polynomial.C).det = 1 := by
    rw [← Matrix.det_mul, ← Matrix.map_mul, hU_unit]; simp
  set P : Matrix (Fin n × Fin 2) (Fin n × Fin 2) (Polynomial ℂ) :=
    (Polynomial.X : Polynomial ℂ) ^ 2 •
        (1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) (Polynomial ℂ)) -
      (Polynomial.X : Polynomial ℂ) •
        (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ blockOmega ω).map Polynomial.C) -
      (masslessStiffnessBlockCirculant r ω n).map Polynomial.C
  have hconj :
      (U.map Polynomial.C) * P * (Uᴴ.map Polynomial.C) =
        Matrix.blockDiagRect fun k : Fin n ↦
          (Polynomial.X : Polynomial ℂ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) -
            (Polynomial.X : Polynomial ℂ) • (blockOmega ω).map Polynomial.C -
            (Matrix.blockCirculantFreq (masslessStiffnessBlockSeq r ω n) k).map Polynomial.C := by
    have hcomm :
        U * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ blockOmega ω) * Uᴴ =
          Matrix.blockDiagRect fun _ : Fin n ↦ blockOmega ω := by
      simp only [U, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.posDFTMatrix_mul_conjTranspose_self,
        Matrix.one_mul]
      ext ⟨k, a⟩ ⟨l, b⟩
      rw [Matrix.blockDiagRect_apply, Matrix.kroneckerMap_apply]
      by_cases hkl : k = l <;> simp [hkl, Matrix.one_apply]
    have hcirc :
        U * masslessStiffnessBlockCirculant r ω n * Uᴴ =
          Matrix.blockDiagRect
            (Matrix.blockCirculantFreq (masslessStiffnessBlockSeq r ω n)) := by
      simp only [U, masslessStiffnessBlockCirculant, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one]
      exact Matrix.posDFTMatrix_kronecker_one_mul_blockCirculant_mul_conjTranspose
        (masslessStiffnessBlockSeq r ω n)
    simp only [P, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, ← Matrix.map_mul, hU_unit, hcomm, hcirc,
      Matrix.blockDiagRect_sub, Matrix.blockDiagRect_map _ Polynomial.C_0,
      Matrix.blockDiagRect_smul]
    congr 2
    rw [Matrix.blockDiagRect_one]
    simp
  have hdet_blockDiagRect :
      ∀ B : Fin n → Matrix (Fin 2) (Fin 2) (Polynomial ℂ),
        (Matrix.blockDiagRect B).det = ∏ k : Fin n, (B k).det := by
    intro B
    have heq : Matrix.blockDiagRect B =
        (Matrix.blockDiagonal B).submatrix (Equiv.prodComm (Fin n) (Fin 2))
          (Equiv.prodComm (Fin n) (Fin 2)) := by
      ext ⟨k, a⟩ ⟨l, b⟩
      simp [Matrix.blockDiagRect_apply, Matrix.blockDiagonal_apply]
    rw [heq, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal]
  have hdet_P := congrArg Matrix.det hconj
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, hU_det, one_mul,
    hdet_blockDiagRect] at hdet_P
  rw [hdet_P, ← Equiv.prod_comp (Equiv.neg (Fin n)) _]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Equiv.neg_apply, blockCirculantFreq_masslessStiffnessBlockSeq_neg hn,
    det_masslessModeCharMatrix]

/-- Nonnegativity of the quadratic discriminant `Δ_j = (2 ω^2)^2 - 4 P_j = 4 (C_j / r^2 - b)^2`. -/
theorem masslessModeDiscriminant_nonneg (r ω : ℝ) (n : ℕ) (j : Fin n) :
    0 ≤ (2 * ω ^ 2) ^ 2 - 4 * masslessModeProdP r ω n j := by
  rw [masslessModeProdP_def]
  have hsq :
      (2 * ω ^ 2) ^ 2 - 4 * (ω ^ 4 - ((1 / r ^ 2) * modeCoeffC n j.val - masslessCoeffB r n) ^ 2) =
        (2 * ((1 / r ^ 2) * modeCoeffC n j.val - masslessCoeffB r n)) ^ 2 := by
    ring
  rw [hsq]
  exact sq_nonneg _

/-- First closed form of `masslessModeProdP` under `r^2 * ω^2 = (n - 1) / 2`. -/
theorem masslessModeProdP_eq_one_sub_sq {n : ℕ} (hn : 2 ≤ n) {r ω : ℝ} (hr : r ≠ 0)
    (hrel : r ^ 2 * ω ^ 2 = ((n : ℝ) - 1) / 2) (j : Fin n) :
    masslessModeProdP r ω n j =
      ω ^ 4 * (1 - ((12 * modeCoeffC n j.val - ((n : ℝ) - 1) * ((n : ℝ) - 5)) /
        (6 * ((n : ℝ) - 1))) ^ 2) := by
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  have hinv : 1 / r ^ 2 = 2 * ω ^ 2 / ((n : ℝ) - 1) := by
    field_simp [hr2, hn1]; linarith
  rw [masslessModeProdP_def, masslessCoeffB_eq_of_angVelSq hn hr hrel, hinv]
  have hdiff :
      (2 * ω ^ 2 / ((n : ℝ) - 1)) * modeCoeffC n j.val - ω ^ 2 * ((n : ℝ) - 5) / 6 =
        ω ^ 2 * ((12 * modeCoeffC n j.val - ((n : ℝ) - 1) * ((n : ℝ) - 5)) /
          (6 * ((n : ℝ) - 1))) := by
    field_simp [hn1]; ring
  rw [hdiff]; ring

/-- Factored polynomial evaluation of `masslessModeProdP` (`main.tex:1150`):
`P_j = ω^4 * j * (n - j) * (j^2 - j * n + 2 * (n - 1)) / (n - 1)^2`. -/
theorem masslessModeProdP_eq {n : ℕ} (hn : 2 ≤ n) {r ω : ℝ} (hr : r ≠ 0)
    (hrel : r ^ 2 * ω ^ 2 = ((n : ℝ) - 1) / 2) (j : Fin n) :
    masslessModeProdP r ω n j =
      ω ^ 4 * ((j.val : ℝ) * ((n : ℝ) - j.val) *
        ((j.val : ℝ) ^ 2 - (j.val : ℝ) * n + 2 * ((n : ℝ) - 1))) / ((n : ℝ) - 1) ^ 2 := by
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  rw [masslessModeProdP_eq_one_sub_sq hn hr hrel j, modeCoeffC_def,
    PaperLib.Real.fourierCosecantSqSum_eq (by omega : 1 ≤ n) j.isLt.le]
  field_simp [hn1]; ring

private lemma omega_pow_four_pos_of_angVelSq {n : ℕ} (hn : 2 ≤ n) {r ω : ℝ}
    (hrel : r ^ 2 * ω ^ 2 = ((n : ℝ) - 1) / 2) : 0 < ω ^ 4 := by
  have hn_pos : (0 : ℝ) < ((n : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  have hω2_ne : ω ^ 2 ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hrel; linarith
  have hω2_pos : 0 < ω ^ 2 := lt_of_le_of_ne (sq_nonneg ω) hω2_ne.symm
  rw [show ω ^ 4 = (ω ^ 2) ^ 2 by ring]
  exact sq_pos_of_pos hω2_pos

private lemma pos_prefactor_div_nonneg_iff {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    0 ≤ a * b / c ↔ 0 ≤ b := by
  rw [div_nonneg_iff]
  constructor
  · rintro (⟨hab, _⟩ | ⟨_, hcn⟩)
    · exact nonneg_of_mul_nonneg_right hab ha
    · linarith
  · intro hb
    exact Or.inl ⟨mul_nonneg ha.le hb, hc.le⟩

private lemma pos_prefactor_div_pos_iff {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    0 < a * b / c ↔ 0 < b := by
  rw [div_pos_iff]
  constructor
  · rintro (⟨hab, _⟩ | ⟨_, hcn⟩)
    · exact pos_of_mul_pos_right hab ha.le
    · linarith
  · intro hb
    exact Or.inl ⟨mul_pos ha hb, hc⟩

/-- Mode-`j` spectral stability criterion (`main.tex:1153`): for `2 ≤ n` and `r ≠ 0` with
`r^2 * ω^2 = (n - 1) / 2`, all roots of `masslessModeCharPoly r ω n j` are purely imaginary if and
only if `0 ≤ j^2 - j * n + 2 * (n - 1)`. -/
theorem allRootsPurelyImaginary_masslessModeCharPoly_iff {n : ℕ} (hn : 2 ≤ n) {r ω : ℝ}
    (hr : r ≠ 0) (hrel : r ^ 2 * ω ^ 2 = ((n : ℝ) - 1) / 2) (j : Fin n) :
    AllRootsPurelyImaginary (masslessModeCharPoly r ω n j) ↔
      0 ≤ (j.val : ℝ) ^ 2 - (j.val : ℝ) * n + 2 * ((n : ℝ) - 1) := by
  have h2w : 0 ≤ 2 * ω ^ 2 := mul_nonneg (by norm_num) (sq_nonneg ω)
  rw [masslessModeCharPoly,
    biquadratic_allRootsPurelyImaginary_of_nonneg h2w (masslessModeDiscriminant_nonneg r ω n j),
    masslessModeProdP_eq hn hr hrel j]
  have hω4 : 0 < ω ^ 4 := omega_pow_four_pos_of_angVelSq hn hrel
  have hn_ge2 : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hn1_pos : (0 : ℝ) < ((n : ℝ) - 1) ^ 2 := sq_pos_of_pos (by linarith)
  rcases Nat.eq_zero_or_pos j.val with hj0 | hj_pos
  · simp only [hj0, Nat.cast_zero, zero_mul, sub_zero]
    exact ⟨fun _ ↦ by linarith, fun _ ↦ by norm_num⟩
  · have hj_r : (0 : ℝ) < j.val := Nat.cast_pos.mpr hj_pos
    have hnj_r : (0 : ℝ) < (n : ℝ) - j.val := by
      have : (j.val : ℝ) < n := Nat.cast_lt.mpr j.isLt
      linarith
    have hfac : 0 < ω ^ 4 * ((j.val : ℝ) * ((n : ℝ) - j.val)) := by positivity
    rw [show ω ^ 4 * ((j.val : ℝ) * ((n : ℝ) - j.val) *
        ((j.val : ℝ) ^ 2 - (j.val : ℝ) * n + 2 * ((n : ℝ) - 1))) =
      (ω ^ 4 * ((j.val : ℝ) * ((n : ℝ) - j.val))) *
        ((j.val : ℝ) ^ 2 - (j.val : ℝ) * n + 2 * ((n : ℝ) - 1)) by ring]
    exact pos_prefactor_div_nonneg_iff hfac hn1_pos

/-- Strict positivity criterion for `masslessModeProdP r ω n j` when `2 ≤ n`, `r ≠ 0`, and
`r^2 * ω^2 = (n - 1) / 2`. -/
theorem pos_masslessModeProdP_iff {n : ℕ} (hn : 2 ≤ n) {r ω : ℝ} (hr : r ≠ 0)
    (hrel : r ^ 2 * ω ^ 2 = ((n : ℝ) - 1) / 2) (j : Fin n) :
    0 < masslessModeProdP r ω n j ↔
      j.val ≠ 0 ∧ 0 < (j.val : ℝ) ^ 2 - (j.val : ℝ) * n + 2 * ((n : ℝ) - 1) := by
  rw [masslessModeProdP_eq hn hr hrel j]
  have hω4 : 0 < ω ^ 4 := omega_pow_four_pos_of_angVelSq hn hrel
  have hn_ge2 : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hn1_pos : (0 : ℝ) < ((n : ℝ) - 1) ^ 2 := sq_pos_of_pos (by linarith)
  rcases Nat.eq_zero_or_pos j.val with hj0 | hj_pos
  · simp [hj0]
  · have hj_r : (0 : ℝ) < j.val := Nat.cast_pos.mpr hj_pos
    have hnj_r : (0 : ℝ) < (n : ℝ) - j.val := by
      have : (j.val : ℝ) < n := Nat.cast_lt.mpr j.isLt
      linarith
    have hfac : 0 < ω ^ 4 * ((j.val : ℝ) * ((n : ℝ) - j.val)) := by positivity
    rw [show ω ^ 4 * ((j.val : ℝ) * ((n : ℝ) - j.val) *
        ((j.val : ℝ) ^ 2 - (j.val : ℝ) * n + 2 * ((n : ℝ) - 1))) =
      (ω ^ 4 * ((j.val : ℝ) * ((n : ℝ) - j.val))) *
        ((j.val : ℝ) ^ 2 - (j.val : ℝ) * n + 2 * ((n : ℝ) - 1)) by ring,
      pos_prefactor_div_pos_iff hfac hn1_pos]
    exact ⟨fun h ↦ ⟨hj_pos.ne', h⟩, fun h ↦ h.2⟩

/-! ### Main stability theorem and exact $n = 7$ boundary -/

private lemma mode_quad_pos_of_two_le_le_six {n : ℕ} (hn2 : 2 ≤ n) (hn6 : n ≤ 6) (x : ℝ) :
    0 < x ^ 2 - x * n + 2 * ((n : ℝ) - 1) := by
  have hn_cases : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases hn_cases with rfl | rfl | rfl | rfl | rfl <;> push_cast <;>
    nlinarith [sq_nonneg (2 * x - 2), sq_nonneg (2 * x - 3), sq_nonneg (2 * x - 4),
      sq_nonneg (2 * x - 5), sq_nonneg (2 * x - 6)]

private lemma mode_quad_seven_nonneg (j : ℕ) :
    0 ≤ (j : ℝ) ^ 2 - (j : ℝ) * (7 : ℕ) + 2 * ((7 : ℕ) - 1) := by
  have hfac :
      (j : ℝ) ^ 2 - (j : ℝ) * (7 : ℕ) + 2 * ((7 : ℕ) - 1) =
        ((j : ℝ) - 3) * ((j : ℝ) - 4) := by
    push_cast; ring
  rw [hfac]
  rcases le_or_gt j 3 with hj3 | hj4
  · have hj3_r : (j : ℝ) ≤ 3 := Nat.cast_le.mpr hj3
    nlinarith
  · have hj4_r : (4 : ℝ) ≤ j := Nat.cast_le.mpr hj4
    nlinarith

private lemma mode_quad_mid_neg_of_eight_le {n : ℕ} (hn : 8 ≤ n) :
    ((n / 2 : ℕ) : ℝ) ^ 2 - ((n / 2 : ℕ) : ℝ) * n + 2 * ((n : ℝ) - 1) < 0 := by
  have hm_lo_r : 2 * ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n 2
  have hm_hi_r : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
    have : n ≤ 2 * (n / 2) + 1 := by omega
    exact_mod_cast this
  have hn_r : (8 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hdiff_sq : (2 * ((n / 2 : ℕ) : ℝ) - n) ^ 2 ≤ 1 := by nlinarith
  have hn4_sq : (16 : ℝ) ≤ ((n : ℝ) - 4) ^ 2 := by nlinarith
  nlinarith

/-- Instability of the central-massless regular $n$-ring for all `n ≥ 8`: mode `j = ⌊n / 2⌋` has
`P_j < 0`, producing a positive real eigenvalue. -/
theorem not_isSpectrallyLinearlyStable_masslessLinearizationMatrix_of_eight_le {n : ℕ}
    (hn : 8 ≤ n) {r ω : ℝ} (hr : r ≠ 0) (hrel : r ^ 2 * ω ^ 2 = ((n : ℝ) - 1) / 2) :
    ¬ IsSpectrallyLinearlyStable (masslessLinearizationMatrix r ω n) := by
  have hne : NeZero n := ⟨by omega⟩
  rw [isSpectrallyLinearlyStable_iff,
    charpoly_masslessLinearizationMatrix (by omega : 2 ≤ n),
    allRootsPurelyImaginary_prod_iff]
  push Not
  let jMid : Fin n := ⟨n / 2, Nat.div_lt_self (by omega) (by decide)⟩
  refine ⟨jMid, Finset.mem_univ jMid, ?_⟩
  rw [allRootsPurelyImaginary_masslessModeCharPoly_iff (by omega : 2 ≤ n) hr hrel jMid]
  push Not
  exact mode_quad_mid_neg_of_eight_le hn

/-- Exact spectral linear stability classification for the central-massless regular $n$-ring
(`2 ≤ n`, `r ≠ 0`, `r^2 * ω^2 = (n - 1) / 2`):
`IsSpectrallyLinearlyStable (masslessLinearizationMatrix r ω n)` holds if and only if
`n ∈ {2, 3, 4, 5, 6, 7}`. -/
theorem isSpectrallyLinearlyStable_masslessLinearizationMatrix_iff {n : ℕ} (hn : 2 ≤ n)
    {r ω : ℝ} (hr : r ≠ 0) (hrel : r ^ 2 * ω ^ 2 = ((n : ℝ) - 1) / 2) :
    IsSpectrallyLinearlyStable (masslessLinearizationMatrix r ω n) ↔
      n ∈ ({2, 3, 4, 5, 6, 7} : Finset ℕ) := by
  have hne : NeZero n := ⟨by omega⟩
  constructor
  · intro hstab
    have hlt8 : ¬ 8 ≤ n := fun hn8 ↦
      not_isSpectrallyLinearlyStable_masslessLinearizationMatrix_of_eight_le hn8 hr hrel hstab
    have hn_cases : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
    rcases hn_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro hmem
    rw [isSpectrallyLinearlyStable_iff, charpoly_masslessLinearizationMatrix hn,
      allRootsPurelyImaginary_prod_iff]
    intro j _
    rw [allRootsPurelyImaginary_masslessModeCharPoly_iff hn hr hrel j]
    have hn_cases : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      omega
    rcases hn_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (mode_quad_pos_of_two_le_le_six (by decide) (by decide) _).le
    · exact (mode_quad_pos_of_two_le_le_six (by decide) (by decide) _).le
    · exact (mode_quad_pos_of_two_le_le_six (by decide) (by decide) _).le
    · exact (mode_quad_pos_of_two_le_le_six (by decide) (by decide) _).le
    · exact (mode_quad_pos_of_two_le_le_six (by decide) (by decide) _).le
    · exact mode_quad_seven_nonneg j.val

/-- Equivalent inequality formulation of the central-massless spectral stability classification:
for `2 ≤ n` and `r ≠ 0` with `r^2 * ω^2 = (n - 1) / 2`,
`IsSpectrallyLinearlyStable (masslessLinearizationMatrix r ω n) ↔ n ≤ 7`. -/
theorem isSpectrallyLinearlyStable_masslessLinearizationMatrix_iff_le {n : ℕ} (hn : 2 ≤ n)
    {r ω : ℝ} (hr : r ≠ 0) (hrel : r ^ 2 * ω ^ 2 = ((n : ℝ) - 1) / 2) :
    IsSpectrallyLinearlyStable (masslessLinearizationMatrix r ω n) ↔ n ≤ 7 := by
  rw [isSpectrallyLinearlyStable_masslessLinearizationMatrix_iff hn hr hrel]
  constructor
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    omega
  · intro hn7
    have hn_cases : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
    rcases hn_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Strict mode-product positivity criterion (`0 < P_j` for all nonzero modes `j.val ≠ 0`) holds
for `2 ≤ n` and `r ≠ 0` with `r^2 * ω^2 = (n - 1) / 2` if and only if
`n ∈ {2, 3, 4, 5, 6}`. -/
theorem forall_modeProdP_pos_iff {n : ℕ} (hn : 2 ≤ n) {r ω : ℝ} (hr : r ≠ 0)
    (hrel : r ^ 2 * ω ^ 2 = ((n : ℝ) - 1) / 2) :
    (∀ j : Fin n, j.val ≠ 0 → 0 < masslessModeProdP r ω n j) ↔
      n ∈ ({2, 3, 4, 5, 6} : Finset ℕ) := by
  constructor
  · intro hall
    by_cases hn7 : n = 7
    · subst hn7
      have hpos3 := hall ⟨3, by decide⟩ (by decide)
      rw [pos_masslessModeProdP_iff (by decide) hr hrel] at hpos3
      norm_num at hpos3
    · have hlt8 : ¬ 8 ≤ n := by
        intro hn8
        let jMid : Fin n := ⟨n / 2, Nat.div_lt_self (by omega) (by decide)⟩
        have hjMid_ne : jMid.val ≠ 0 := by dsimp only [jMid]; omega
        have hpos := hall jMid hjMid_ne
        rw [pos_masslessModeProdP_iff hn hr hrel] at hpos
        linarith [mode_quad_mid_neg_of_eight_le hn8]
      have hn_cases : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
      rcases hn_cases with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro hmem j hj0
    rw [pos_masslessModeProdP_iff hn hr hrel]
    refine ⟨hj0, ?_⟩
    have hn_cases : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      omega
    rcases hn_cases with rfl | rfl | rfl | rfl | rfl
    · exact mode_quad_pos_of_two_le_le_six (by decide) (by decide) _
    · exact mode_quad_pos_of_two_le_le_six (by decide) (by decide) _
    · exact mode_quad_pos_of_two_le_le_six (by decide) (by decide) _
    · exact mode_quad_pos_of_two_le_le_six (by decide) (by decide) _
    · exact mode_quad_pos_of_two_le_le_six (by decide) (by decide) _

/-- Boundary stability witness at `n = 7`, `r = 1`, `ω = √3`: the regular heptagon ring without
a central mass is spectrally linearly stable (`Re(λ) = 0` for all eigenvalues), correcting the
omission of `n = 7` in Theorem `\label{th: sec}`. -/
theorem isSpectrallyLinearlyStable_massless_seven_witness :
    IsSpectrallyLinearlyStable (masslessLinearizationMatrix 1 (Real.sqrt 3) 7) := by
  have hrel : (1 : ℝ) ^ 2 * (Real.sqrt 3) ^ 2 = ((7 : ℕ) - 1) / 2 := by
    rw [one_pow, one_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  exact
    (isSpectrallyLinearlyStable_masslessLinearizationMatrix_iff (by decide) one_ne_zero hrel).mpr
      (by decide)

/-- Zero-mode spectral boundary witness at `n = 7`, `r = 1`, `ω = √3`: modes `j = 3` and `j = 4`
have `P_3 = P_4 = 0`, violating strict positivity `0 < P_j`, while `masslessModeCharPoly` at
`j = 3` is `X^4 + 6 X^2` with purely imaginary roots `0` and `± i √6`. -/
theorem massless_seven_zero_mode_witness :
    let j3 : Fin 7 := ⟨3, by decide⟩
    let j4 : Fin 7 := ⟨4, by decide⟩
    masslessModeProdP 1 (Real.sqrt 3) 7 j3 = 0 ∧
      masslessModeProdP 1 (Real.sqrt 3) 7 j4 = 0 ∧
      ¬ (∀ j : Fin 7, j.val ≠ 0 → 0 < masslessModeProdP 1 (Real.sqrt 3) 7 j) ∧
      (masslessModeCharPoly 1 (Real.sqrt 3) 7 j3).IsRoot 0 ∧
      (masslessModeCharPoly 1 (Real.sqrt 3) 7 j3).IsRoot (Complex.I * Real.sqrt 6) ∧
      (masslessModeCharPoly 1 (Real.sqrt 3) 7 j3).IsRoot (-Complex.I * Real.sqrt 6) := by
  intro j3 j4
  have hrel : (1 : ℝ) ^ 2 * (Real.sqrt 3) ^ 2 = ((7 : ℕ) - 1) / 2 := by
    rw [one_pow, one_mul, Real.sq_sqrt (by norm_num)]; norm_num
  have hP3 : masslessModeProdP 1 (Real.sqrt 3) 7 j3 = 0 := by
    rw [masslessModeProdP_eq (by decide) one_ne_zero hrel j3]; norm_num [j3]
  have hP4 : masslessModeProdP 1 (Real.sqrt 3) 7 j4 = 0 := by
    rw [masslessModeProdP_eq (by decide) one_ne_zero hrel j4]; norm_num [j4]
  have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hsq6 : ((Real.sqrt 6 : ℝ) : ℂ) ^ 2 = 6 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * hI2
  have hroot_pm : ∀ s : ℂ, s ^ 2 = -1 → s ^ 4 = 1 →
      (masslessModeCharPoly 1 (Real.sqrt 3) 7 j3).IsRoot (s * Real.sqrt 6) := by
    intro s hs2 hs4
    rw [masslessModeCharPoly, hP3, biquadraticPoly_isRoot_iff]
    simp only [Complex.ofReal_zero, add_zero, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_pow]
    calc
      (s * (Real.sqrt 6 : ℝ)) ^ 4 +
          2 * ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 * (s * (Real.sqrt 6 : ℝ)) ^ 2
        = s ^ 4 * (((Real.sqrt 6 : ℝ) : ℂ) ^ 2) ^ 2 +
            2 * ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 * (s ^ 2 * ((Real.sqrt 6 : ℝ) : ℂ) ^ 2) := by ring
      _ = 1 * 6 ^ 2 + 2 * 3 * (-1 * 6) := by rw [hs4, hsq6, hsq3, hs2]
      _ = 0 := by norm_num
  refine ⟨hP3, hP4, fun hall ↦ by linarith [hall j3 (by decide)], ?_,
    hroot_pm Complex.I hI2 hI4,
    hroot_pm (-Complex.I) (by linear_combination hI2) (by linear_combination hI4)⟩
  rw [masslessModeCharPoly, hP3, biquadraticPoly_isRoot_iff]; simp

end

end Papers.arxiv_2404_17899
