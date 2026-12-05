module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théophile Dolmaire, Eleni Hübner-Rosenau,
   "One-dimensional inelastic collapse of four particles: asymmetric collision sequences and
   spherical billiard reduction", arXiv:2411.10324, https://arxiv.org/abs/2411.10324, DOI:
   https://doi.org/10.1088/1361-6544/adc9ee. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10324.PatternAbabcb.Homography

/-!
# Six-Step Trajectory Formulas and Position Eliminations for `ababcb`

Explicit eigenvector expressions `(ababcbUExpr, ababcbVExpr)`, six-step velocity and position
formulas `ababcbStepQ0`–`ababcbStepQ6` and `ababcbStepP0`–`ababcbStepP6`, and resultant
eliminations of active velocities and intermediate contact positions against `ababcbCp64`,
proved under standard Lean axioms.

## Source correspondence

`asymmetric_patterns_eleni.tex` (`arXiv:2411.10324`),
`\eqref{eq:expressions for uvx}` and Steps 3.1–3.2 (lines 53–69, 249–295).

## Formalization Notes

None.
-/

public section

open Matrix WithLp

namespace Papers.arxiv_2411_10324

/-! ### Eigenvector expressions and six-step velocity formulas -/

section SixStepVelocityIdentities

/-- Eigenvector denominator `-r^3 + 6 r^2 - r + 4 λ` in `\eqref{eq:expressions for uvx}`. -/
noncomputable def ababcbEigDenExpr (r lam : ℝ) : ℝ := -r ^ 3 + 6 * r ^ 2 - r + 4 * lam
theorem ababcbEigDenExpr_def :
    ababcbEigDenExpr = fun r lam : ℝ ↦ -r ^ 3 + 6 * r ^ 2 - r + 4 * lam := by rfl
@[simp, grind =] theorem ababcbEigDenExpr_apply (r lam : ℝ) :
    ababcbEigDenExpr r lam = -r ^ 3 + 6 * r ^ 2 - r + 4 * lam := by rfl

/-- Explicit eigenvector component `u(r, λ)` from `\eqref{eq:expressions for uvx}`. -/
noncomputable def ababcbUExpr (r lam : ℝ) : ℝ :=
  r * (16 * lam - r ^ 4 + 8 * r ^ 3 + 2 * r ^ 2 + 8 * r - 1) /
    (2 * (r + 1) * ababcbEigDenExpr r lam)
theorem ababcbUExpr_def : ababcbUExpr = fun r lam : ℝ ↦
    r * (16 * lam - r ^ 4 + 8 * r ^ 3 + 2 * r ^ 2 + 8 * r - 1) /
      (2 * (r + 1) * ababcbEigDenExpr r lam) := by rfl
@[simp, grind =] theorem ababcbUExpr_apply (r lam : ℝ) : ababcbUExpr r lam =
    r * (16 * lam - r ^ 4 + 8 * r ^ 3 + 2 * r ^ 2 + 8 * r - 1) /
      (2 * (r + 1) * ababcbEigDenExpr r lam) := by rfl

/-- Explicit eigenvector component `v(r, λ)` from `\eqref{eq:expressions for uvx}`. -/
noncomputable def ababcbVExpr (r lam : ℝ) : ℝ :=
  -(lam * (64 * lam - r ^ 6 + 10 * r ^ 5 - 23 * r ^ 4 + 44 * r ^ 3 + r ^ 2 + 42 * r - 9) +
      r ^ 2 * (20 * r ^ 4 - 32 * r ^ 3 + 8 * r ^ 2 + 4)) /
    (4 * (r + 1) ^ 2 * ababcbEigDenExpr r lam)
theorem ababcbVExpr_def : ababcbVExpr = fun r lam : ℝ ↦
    -(lam * (64 * lam - r ^ 6 + 10 * r ^ 5 - 23 * r ^ 4 + 44 * r ^ 3 + r ^ 2 + 42 * r - 9) +
        r ^ 2 * (20 * r ^ 4 - 32 * r ^ 3 + 8 * r ^ 2 + 4)) /
      (4 * (r + 1) ^ 2 * ababcbEigDenExpr r lam) := by rfl
@[simp, grind =] theorem ababcbVExpr_apply (r lam : ℝ) : ababcbVExpr r lam =
    -(lam * (64 * lam - r ^ 6 + 10 * r ^ 5 - 23 * r ^ 4 + 44 * r ^ 3 + r ^ 2 + 42 * r - 9) +
        r ^ 2 * (20 * r ^ 4 - 32 * r ^ 3 + 8 * r ^ 2 + 4)) /
      (4 * (r + 1) ^ 2 * ababcbEigDenExpr r lam) := by rfl

/-- Core numerator factor `16 λ - r^4 + 8 r^3 + 2 r^2 + 8 r - 1` of `u` and `q_2(t_5)`. -/
noncomputable def ababcbVelUCore (r lam : ℝ) : ℝ :=
  16 * lam - r ^ 4 + 8 * r ^ 3 + 2 * r ^ 2 + 8 * r - 1
@[simp, grind =] theorem ababcbVelUCore_apply (r lam : ℝ) :
    ababcbVelUCore r lam = 16 * lam - r ^ 4 + 8 * r ^ 3 + 2 * r ^ 2 + 8 * r - 1 := by rfl

/-- Core factor `λ - r^2` governing `q_2(t_1)`. -/
noncomputable def ababcbVelQ1Core (r lam : ℝ) : ℝ := lam - r ^ 2
@[simp, grind =] theorem ababcbVelQ1Core_apply (r lam : ℝ) :
    ababcbVelQ1Core r lam = lam - r ^ 2 := by rfl

/-- Core factor `-(r^2 - 6 r + 1) λ + 4 r^3` governing `q_1(t_2)`. -/
noncomputable def ababcbVelQ2Core (r lam : ℝ) : ℝ := -(r ^ 2 - 6 * r + 1) * lam + 4 * r ^ 3
@[simp, grind =] theorem ababcbVelQ2Core_apply (r lam : ℝ) :
    ababcbVelQ2Core r lam = -(r ^ 2 - 6 * r + 1) * lam + 4 * r ^ 3 := by rfl

/-- Core factor `-(r^4 - 8 r^3 - 2 r^2 - 8 r + 1) λ + 16 r^4` governing `q_2(t_3)`. -/
noncomputable def ababcbVelQ3Core (r lam : ℝ) : ℝ :=
  -(r ^ 4 - 8 * r ^ 3 - 2 * r ^ 2 - 8 * r + 1) * lam + 16 * r ^ 4
@[simp, grind =] theorem ababcbVelQ3Core_apply (r lam : ℝ) : ababcbVelQ3Core r lam =
    -(r ^ 4 - 8 * r ^ 3 - 2 * r ^ 2 - 8 * r + 1) * lam + 16 * r ^ 4 := by rfl

/-- Core quadratic factor governing `q_3(t_4)` and the denominator of `p_1(t_5)`. -/
noncomputable def ababcbVelQ4Core (r lam : ℝ) : ℝ :=
  16 * lam ^ 2 + (r ^ 5 - 9 * r ^ 4 + 6 * r ^ 3 - 6 * r ^ 2 + 9 * r - 1) * lam - 16 * r ^ 5
@[simp, grind =] theorem ababcbVelQ4Core_apply (r lam : ℝ) : ababcbVelQ4Core r lam =
    16 * lam ^ 2 + (r ^ 5 - 9 * r ^ 4 + 6 * r ^ 3 - 6 * r ^ 2 + 9 * r - 1) * lam -
      16 * r ^ 5 := by rfl

/-- Step 3.1 expression `q_2(t_1) = u - (1 + r)/2`. -/
noncomputable def ababcbVelQ1 (r u : ℝ) : ℝ := u - (1 + r) / 2
@[simp, grind =] theorem ababcbVelQ1_apply (r u : ℝ) :
    ababcbVelQ1 r u = u - (1 + r) / 2 := by rfl

/-- Step 3.1 expression `q_1(t_2) = (1 + r)/2 u - (r - 1)^2 / 4`. -/
noncomputable def ababcbVelQ2 (r u : ℝ) : ℝ := (1 + r) / 2 * u - (r - 1) ^ 2 / 4
@[simp, grind =] theorem ababcbVelQ2_apply (r u : ℝ) :
    ababcbVelQ2 r u = (1 + r) / 2 * u - (r - 1) ^ 2 / 4 := by rfl

/-- Step 3.1 expression `q_2(t_3) = (r - 1)^2/4 u - (r^3 - 5 r^2 - 5 r + 1)/8`. -/
noncomputable def ababcbVelQ3 (r u : ℝ) : ℝ :=
  (r - 1) ^ 2 / 4 * u - (r ^ 3 - 5 * r ^ 2 - 5 * r + 1) / 8
@[simp, grind =] theorem ababcbVelQ3_apply (r u : ℝ) : ababcbVelQ3 r u =
    (r - 1) ^ 2 / 4 * u - (r ^ 3 - 5 * r ^ 2 - 5 * r + 1) / 8 := by rfl

/-- Step 3.1 expression for `q_3(t_4)` in terms of `(r, u, v)`. -/
noncomputable def ababcbVelQ4 (r u v : ℝ) : ℝ :=
  (r ^ 3 - r ^ 2 + 3 * r + 5) / 8 * u + v - (r + 1) ^ 2 * (r ^ 2 - 6 * r + 5) / 16
@[simp, grind =] theorem ababcbVelQ4_apply (r u v : ℝ) : ababcbVelQ4 r u v =
    (r ^ 3 - r ^ 2 + 3 * r + 5) / 8 * u + v -
      (r + 1) ^ 2 * (r ^ 2 - 6 * r + 5) / 16 := by rfl

/-- Step 3.1 expression for `q_2(t_5)` in terms of `(r, u, v)`. -/
noncomputable def ababcbVelQ5 (r u v : ℝ) : ℝ :=
  (r ^ 4 - 4 * r ^ 3 + 10 * r ^ 2 + 4 * r + 5) / 16 * u + (1 + r) / 2 * v -
    (r + 1) * (r ^ 4 - 8 * r ^ 3 + 18 * r ^ 2 + 5) / 32
@[simp, grind =] theorem ababcbVelQ5_apply (r u v : ℝ) : ababcbVelQ5 r u v =
    (r ^ 4 - 4 * r ^ 3 + 10 * r ^ 2 + 4 * r + 5) / 16 * u + (1 + r) / 2 * v -
      (r + 1) * (r ^ 4 - 8 * r ^ 3 + 18 * r ^ 2 + 5) / 32 := by rfl

/-- Resultant of `ababcbCp64` and `ababcbEigDenExpr`. -/
theorem ababcbCp64_eigDen_resultant {r lam : ℝ} (hcp : ababcbCp64 r lam = 0)
    (hden : ababcbEigDenExpr r lam = 0) :
    4 * r * (r - 1) ^ 4 * (r ^ 2 - 10 * r + 1) * ababcbQDen r = 0 := by
  have hres := ababcbCp64_sylvester31 hcp (b₁ := 4) (b₀ := -r ^ 3 + 6 * r ^ 2 - r)
    (by rw [ababcbEigDenExpr_apply] at hden; linear_combination hden)
  simp only [ababcbTraceNum_apply, ababcbQuadNum_apply, ababcbQDen_apply] at hres ⊢
  linear_combination hres

/-- Resultant of `ababcbCp64` and `ababcbVelUCore`. -/
theorem ababcbCp64_velUCore_resultant {r lam : ℝ} (hcp : ababcbCp64 r lam = 0)
    (hu : ababcbVelUCore r lam = 0) :
    16 * (r - 1) ^ 4 * (r + 1) ^ 3 * (r ^ 2 - 10 * r + 1) * ababcbP3 r = 0 := by
  have hres := ababcbCp64_sylvester31 hcp (b₁ := 16)
    (b₀ := -r ^ 4 + 8 * r ^ 3 + 2 * r ^ 2 + 8 * r - 1)
    (by rw [ababcbVelUCore_apply] at hu; linear_combination hu)
  simp only [ababcbTraceNum_apply, ababcbQuadNum_apply, ababcbP3_apply] at hres ⊢
  linear_combination hres

/-- Resultant of `ababcbCp64` and `ababcbVelQ1Core`. -/
theorem ababcbCp64_velQ1Core_resultant {r lam : ℝ} (hcp : ababcbCp64 r lam = 0)
    (hq : ababcbVelQ1Core r lam = 0) :
    r ^ 2 * (r - 1) ^ 3 * (r + 1) ^ 3 * (r ^ 2 - 10 * r + 1) = 0 := by
  have hres := ababcbCp64_sylvester31 hcp (b₁ := 1) (b₀ := -r ^ 2)
    (by rw [ababcbVelQ1Core_apply] at hq; linear_combination hq)
  simp only [ababcbTraceNum_apply, ababcbQuadNum_apply] at hres ⊢
  linear_combination hres

/-- Resultant of `ababcbCp64` and `ababcbVelQ2Core`. -/
theorem ababcbCp64_velQ2Core_resultant {r lam : ℝ} (hcp : ababcbCp64 r lam = 0)
    (hq : ababcbVelQ2Core r lam = 0) :
    -4 * r ^ 3 * (r - 1) ^ 4 * (r ^ 2 - 10 * r + 1) * ababcbQDenRev r = 0 := by
  have hres := ababcbCp64_sylvester31 hcp (b₁ := -(r ^ 2 - 6 * r + 1)) (b₀ := 4 * r ^ 3)
    (by rw [ababcbVelQ2Core_apply] at hq; linear_combination hq)
  simp only [ababcbTraceNum_apply, ababcbQuadNum_apply, ababcbQDenRev_apply] at hres ⊢
  linear_combination hres

/-- Resultant of `ababcbCp64` and `ababcbVelQ3Core`. -/
theorem ababcbCp64_velQ3Core_resultant {r lam : ℝ} (hcp : ababcbCp64 r lam = 0)
    (hq : ababcbVelQ3Core r lam = 0) :
    16 * r ^ 4 * (r - 1) ^ 4 * (r + 1) ^ 3 * (r ^ 2 - 10 * r + 1) * ababcbP3Rev r = 0 := by
  have hres := ababcbCp64_sylvester31 hcp (b₁ := -(r ^ 4 - 8 * r ^ 3 - 2 * r ^ 2 - 8 * r + 1))
    (b₀ := 16 * r ^ 4) (by rw [ababcbVelQ3Core_apply] at hq; linear_combination hq)
  simp only [ababcbTraceNum_apply, ababcbQuadNum_apply, ababcbP3Rev_apply] at hres ⊢
  linear_combination hres

/-- Resultant of `ababcbCp64` and `ababcbVelQ4Core`. -/
theorem ababcbCp64_velQ4Core_resultant {r lam : ℝ} (hcp : ababcbCp64 r lam = 0)
    (hq : ababcbVelQ4Core r lam = 0) :
    -256 * r ^ 5 * (r - 1) ^ 5 * (r + 1) ^ 6 * (r ^ 2 - 10 * r + 1) ^ 2 *
      (5 * r ^ 2 - 2 * r + 5) = 0 := by
  have hres := ababcbCp64_sylvester32 hcp (b₂ := 16)
    (b₁ := r ^ 5 - 9 * r ^ 4 + 6 * r ^ 3 - 6 * r ^ 2 + 9 * r - 1) (b₀ := -16 * r ^ 5)
    (by rw [ababcbVelQ4Core_apply] at hq; linear_combination hq)
  simp only [sylvester32Poly_def, ababcbTraceNum_apply, ababcbQuadNum_apply] at hres ⊢
  linear_combination hres

/-- Nonvanishing of `ababcbEigDenExpr` and all five velocity cores on `(0, r_crit)`. -/
theorem ababcb_velCores_ne_zero_of_mem_Ioo_crit {r lam : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) ababcbCritR) (hcp : ababcbCp64 r lam = 0) :
    ababcbEigDenExpr r lam ≠ 0 ∧ ababcbVelUCore r lam ≠ 0 ∧ ababcbVelQ1Core r lam ≠ 0 ∧
      ababcbVelQ2Core r lam ≠ 0 ∧ ababcbVelQ3Core r lam ≠ 0 ∧
      ababcbVelQ4Core r lam ≠ 0 := by
  have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans ababcbCritR_lt_one⟩
  have hr_ne : r ≠ 0 := hr.1.ne'
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr01.2.ne
  have hrn1 : r + 1 ≠ 0 := by linarith [hr.1]
  have hq : r ^ 2 - 10 * r + 1 ≠ 0 := ((quadCrit_pos_iff hr01).mpr hr.2).ne'
  have hQD : ababcbQDen r ≠ 0 := ababcbQDen_ne_zero_of_mem_Ioc_crit ⟨hr.1, hr.2.le⟩
  have hP3 : ababcbP3 r ≠ 0 := (ababcbP3_pos_of_mem_Ioc_crit ⟨hr.1, hr.2.le⟩).ne'
  have hQDR : ababcbQDenRev r ≠ 0 := ababcbQDenRev_ne_zero_of_mem_Ioc_crit ⟨hr.1, hr.2.le⟩
  have hP3R : ababcbP3Rev r ≠ 0 := (ababcbP3Rev_pos_of_mem_Ioc_crit ⟨hr.1, hr.2.le⟩).ne'
  have h525 : 5 * r ^ 2 - 2 * r + 5 ≠ 0 := (five_mul_r_sq_sub_two_r_add_five_pos r).ne'
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := ababcbCp64_eigDen_resultant hcp h
    simp [-ababcbQDen_apply, hr_ne, hr1, hq, hQD] at this
  · have := ababcbCp64_velUCore_resultant hcp h
    simp [-ababcbP3_apply, hr1, hrn1, hq, hP3] at this
  · have := ababcbCp64_velQ1Core_resultant hcp h
    simp [hr_ne, hr1, hrn1, hq] at this
  · have := ababcbCp64_velQ2Core_resultant hcp h
    simp [-ababcbQDenRev_apply, hr_ne, hr1, hq, hQDR] at this
  · have := ababcbCp64_velQ3Core_resultant hcp h
    simp [-ababcbP3Rev_apply, hr_ne, hr1, hrn1, hq, hP3R] at this
  · have := ababcbCp64_velQ4Core_resultant hcp h
    simp [hr_ne, hr1, hrn1, hq, h525] at this

/-- Initial relative velocity `!₂[-1, u, v]` for the 6-step `ababcb` trajectory. -/
noncomputable def ababcbStepQ0 (u v : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[-1, u, v]
/-- Relative velocity after step 1 (`a`). -/
noncomputable def ababcbStepQ1 (r u v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  collisionOp r .a (ababcbStepQ0 u v)
/-- Relative velocity after step 2 (`b`). -/
noncomputable def ababcbStepQ2 (r u v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  collisionOp r .b (ababcbStepQ1 r u v)
/-- Relative velocity after step 3 (`a`). -/
noncomputable def ababcbStepQ3 (r u v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  collisionOp r .a (ababcbStepQ2 r u v)
/-- Relative velocity after step 4 (`b`). -/
noncomputable def ababcbStepQ4 (r u v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  collisionOp r .b (ababcbStepQ3 r u v)
/-- Relative velocity after step 5 (`c`). -/
noncomputable def ababcbStepQ5 (r u v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  collisionOp r .c (ababcbStepQ4 r u v)
/-- Relative velocity after step 6 (`b`). -/
noncomputable def ababcbStepQ6 (r u v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  collisionOp r .b (ababcbStepQ5 r u v)

@[simp] theorem ababcbStepQ0_zero (u v : ℝ) : ababcbStepQ0 u v 0 = -1 := by rfl
@[simp] theorem ababcbStepQ0_one (u v : ℝ) : ababcbStepQ0 u v 1 = u := by rfl
@[simp] theorem ababcbStepQ0_two (u v : ℝ) : ababcbStepQ0 u v 2 = v := by rfl
theorem ababcbStepQ1_def (r u v : ℝ) :
    ababcbStepQ1 r u v = collisionOp r .a (ababcbStepQ0 u v) := by rfl
theorem ababcbStepQ2_def (r u v : ℝ) :
    ababcbStepQ2 r u v = collisionOp r .b (ababcbStepQ1 r u v) := by rfl
theorem ababcbStepQ3_def (r u v : ℝ) :
    ababcbStepQ3 r u v = collisionOp r .a (ababcbStepQ2 r u v) := by rfl
theorem ababcbStepQ4_def (r u v : ℝ) :
    ababcbStepQ4 r u v = collisionOp r .b (ababcbStepQ3 r u v) := by rfl
theorem ababcbStepQ5_def (r u v : ℝ) :
    ababcbStepQ5 r u v = collisionOp r .c (ababcbStepQ4 r u v) := by rfl
theorem ababcbStepQ6_def (r u v : ℝ) :
    ababcbStepQ6 r u v = collisionOp r .b (ababcbStepQ5 r u v) := by rfl

/-- Exact paper formulas (`Step 3.1`) for the active colliding velocity components. -/
theorem ababcbStepQ_vel_eq (r u v : ℝ) :
    ababcbStepQ1 r u v 1 = ababcbVelQ1 r u ∧ ababcbStepQ2 r u v 0 = ababcbVelQ2 r u ∧
      ababcbStepQ3 r u v 1 = ababcbVelQ3 r u ∧ ababcbStepQ4 r u v 2 = ababcbVelQ4 r u v ∧
      ababcbStepQ5 r u v 1 = ababcbVelQ5 r u v := by
  simp only [ababcbStepQ1_def, ababcbStepQ2_def, ababcbStepQ3_def, ababcbStepQ4_def,
    ababcbStepQ5_def, ababcbStepQ0_zero, ababcbStepQ0_one, ababcbStepQ0_two,
    collisionOp_a_zero, collisionOp_a_one, collisionOp_a_two, collisionOp_b_zero,
    collisionOp_b_one, collisionOp_b_two, collisionOp_c_one, ababcbVelQ1_apply,
    ababcbVelQ2_apply, ababcbVelQ3_apply, ababcbVelQ4_apply, ababcbVelQ5_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

private lemma stepQ12_coords {r lam : ℝ} (hrn1 : r + 1 ≠ 0)
    (hden : ababcbEigDenExpr r lam ≠ 0) :
    let u := ababcbUExpr r lam; let v := ababcbVExpr r lam
    ababcbStepQ1 r u v 0 = r ∧
    ababcbStepQ1 r u v 1 =
      -2 * (r - 1) ^ 2 * ababcbVelQ1Core r lam / ((r + 1) * ababcbEigDenExpr r lam) ∧
    ababcbStepQ1 r u v 2 = v ∧
    ababcbStepQ2 r u v 0 = ababcbVelQ2Core r lam / ababcbEigDenExpr r lam ∧
    ababcbStepQ2 r u v 1 =
      2 * r * (r - 1) ^ 2 * ababcbVelQ1Core r lam / ((r + 1) * ababcbEigDenExpr r lam) ∧
    ababcbStepQ2 r u v 2 =
      -(64 * lam ^ 2 - lam * r ^ 6 + 10 * lam * r ^ 5 - 19 * lam * r ^ 4 + 44 * lam * r ^ 3 -
        7 * lam * r ^ 2 + 42 * lam * r - 5 * lam + 16 * r ^ 6 - 32 * r ^ 5 + 16 * r ^ 4) /
        (4 * (r + 1) ^ 2 * ababcbEigDenExpr r lam) := by
  dsimp only
  have h10 : ababcbStepQ1 r (ababcbUExpr r lam) (ababcbVExpr r lam) 0 = r := by
    simp [ababcbStepQ1_def]
  have h11 : ababcbStepQ1 r (ababcbUExpr r lam) (ababcbVExpr r lam) 1 =
      -2 * (r - 1) ^ 2 * ababcbVelQ1Core r lam / ((r + 1) * ababcbEigDenExpr r lam) := by
    simp only [ababcbStepQ1_def, collisionOp_a_one, ababcbStepQ0_zero, ababcbStepQ0_one,
      ababcbUExpr_apply]
    field_simp [hrn1, hden]; simp only [ababcbVelQ1Core_apply, ababcbEigDenExpr_apply]; ring
  have h12 : ababcbStepQ1 r (ababcbUExpr r lam) (ababcbVExpr r lam) 2 = ababcbVExpr r lam := by
    simp [ababcbStepQ1_def]
  refine ⟨h10, h11, h12, ?_, ?_, ?_⟩
  · simp only [ababcbStepQ2_def, collisionOp_b_zero, h10, h11]
    field_simp [hrn1, hden]
    simp only [ababcbVelQ1Core_apply, ababcbVelQ2Core_apply, ababcbEigDenExpr_apply]; ring
  · simp only [ababcbStepQ2_def, collisionOp_b_one, h11]; ring
  · simp only [ababcbStepQ2_def, collisionOp_b_two, h11, h12]
    rw [ababcbVExpr_apply]; field_simp [hrn1, hden]
    simp only [ababcbVelQ1Core_apply]; ring

private lemma stepQ345_coords {r lam : ℝ} (hrn1 : r + 1 ≠ 0)
    (hden : ababcbEigDenExpr r lam ≠ 0) :
    let u := ababcbUExpr r lam; let v := ababcbVExpr r lam
    ababcbStepQ3 r u v 0 = -r * ababcbVelQ2Core r lam / ababcbEigDenExpr r lam ∧
    ababcbStepQ3 r u v 1 = ababcbVelQ3Core r lam / (2 * (r + 1) * ababcbEigDenExpr r lam) ∧
    ababcbStepQ3 r u v 2 = ababcbStepQ2 r u v 2 ∧
    ababcbStepQ4 r u v 0 =
      -lam * (r - 1) ^ 2 * (r ^ 2 - 10 * r + 1) / (4 * ababcbEigDenExpr r lam) ∧
    ababcbStepQ4 r u v 1 = -r * ababcbVelQ3Core r lam / (2 * (r + 1) * ababcbEigDenExpr r lam) ∧
    ababcbStepQ4 r u v 2 = -ababcbVelQ4Core r lam / ((r + 1) ^ 2 * ababcbEigDenExpr r lam) ∧
    ababcbStepQ5 r u v 0 = ababcbStepQ4 r u v 0 ∧
    ababcbStepQ5 r u v 1 = -lam * ababcbVelUCore r lam / (2 * (r + 1) * ababcbEigDenExpr r lam) ∧
    ababcbStepQ5 r u v 2 =
      r * ababcbVelQ4Core r lam / ((r + 1) ^ 2 * ababcbEigDenExpr r lam) := by
  dsimp only
  obtain ⟨_, _, _, h20, h21, h22⟩ := stepQ12_coords hrn1 hden
  have h30 : ababcbStepQ3 r (ababcbUExpr r lam) (ababcbVExpr r lam) 0 =
      -r * ababcbVelQ2Core r lam / ababcbEigDenExpr r lam := by
    simp only [ababcbStepQ3_def, collisionOp_a_zero, h20]; ring
  have h31 : ababcbStepQ3 r (ababcbUExpr r lam) (ababcbVExpr r lam) 1 =
      ababcbVelQ3Core r lam / (2 * (r + 1) * ababcbEigDenExpr r lam) := by
    simp only [ababcbStepQ3_def, collisionOp_a_one, h20, h21]
    field_simp [hrn1, hden]
    simp only [ababcbVelQ2Core_apply, ababcbVelQ1Core_apply, ababcbVelQ3Core_apply]; ring
  have h32 : ababcbStepQ3 r (ababcbUExpr r lam) (ababcbVExpr r lam) 2 =
      ababcbStepQ2 r (ababcbUExpr r lam) (ababcbVExpr r lam) 2 := by
    simp [ababcbStepQ3_def]
  have h40 : ababcbStepQ4 r (ababcbUExpr r lam) (ababcbVExpr r lam) 0 =
      -lam * (r - 1) ^ 2 * (r ^ 2 - 10 * r + 1) / (4 * ababcbEigDenExpr r lam) := by
    simp only [ababcbStepQ4_def, collisionOp_b_zero, h30, h31]
    field_simp [hrn1, hden]; simp only [ababcbVelQ2Core_apply, ababcbVelQ3Core_apply]; ring
  have h41 : ababcbStepQ4 r (ababcbUExpr r lam) (ababcbVExpr r lam) 1 =
      -r * ababcbVelQ3Core r lam / (2 * (r + 1) * ababcbEigDenExpr r lam) := by
    simp only [ababcbStepQ4_def, collisionOp_b_one, h31]; ring
  have h42 : ababcbStepQ4 r (ababcbUExpr r lam) (ababcbVExpr r lam) 2 =
      -ababcbVelQ4Core r lam / ((r + 1) ^ 2 * ababcbEigDenExpr r lam) := by
    simp only [ababcbStepQ4_def, collisionOp_b_two, h31, h32, h22]
    field_simp [hrn1, hden]; simp only [ababcbVelQ3Core_apply, ababcbVelQ4Core_apply]; ring
  refine ⟨h30, h31, h32, h40, h41, h42, by simp [ababcbStepQ5_def], ?_, ?_⟩
  · simp only [ababcbStepQ5_def, collisionOp_c_one, h41, h42]
    field_simp [hrn1, hden]
    simp only [ababcbVelQ3Core_apply, ababcbVelQ4Core_apply, ababcbVelUCore_apply]; ring
  · simp only [ababcbStepQ5_def, collisionOp_c_two, h42]; ring

/-- Rational expressions of `ababcbUExpr` and the active velocity components in terms of
`ababcbVel*Core` and `ababcbEigDenExpr`. -/
theorem ababcbStepQ_coords_expr {r lam : ℝ} (hrn1 : r + 1 ≠ 0)
    (hden : ababcbEigDenExpr r lam ≠ 0) :
    ababcbUExpr r lam = r * ababcbVelUCore r lam / (2 * (r + 1) * ababcbEigDenExpr r lam) ∧
    ababcbStepQ1 r (ababcbUExpr r lam) (ababcbVExpr r lam) 1 =
      -2 * (r - 1) ^ 2 * ababcbVelQ1Core r lam / ((r + 1) * ababcbEigDenExpr r lam) ∧
    ababcbStepQ2 r (ababcbUExpr r lam) (ababcbVExpr r lam) 0 =
      ababcbVelQ2Core r lam / ababcbEigDenExpr r lam ∧
    ababcbStepQ3 r (ababcbUExpr r lam) (ababcbVExpr r lam) 1 =
      ababcbVelQ3Core r lam / (2 * (r + 1) * ababcbEigDenExpr r lam) ∧
    ababcbStepQ4 r (ababcbUExpr r lam) (ababcbVExpr r lam) 2 =
      -ababcbVelQ4Core r lam / ((r + 1) ^ 2 * ababcbEigDenExpr r lam) ∧
    ababcbStepQ5 r (ababcbUExpr r lam) (ababcbVExpr r lam) 1 =
      -lam * ababcbVelUCore r lam / (2 * (r + 1) * ababcbEigDenExpr r lam) := by
  obtain ⟨_, h11, _, h20, _, _⟩ := stepQ12_coords hrn1 hden
  obtain ⟨_, h31, _, _, _, h42, _, h51, _⟩ := stepQ345_coords hrn1 hden
  exact ⟨by simp, h11, h20, h31, h42, h51⟩

/-- Eigenvector property `q_6 = λ • q_0` for `(ababcbUExpr, ababcbVExpr)` mod `ababcbCp64 = 0`. -/
theorem ababcbStepQ6_eq_smul {r lam : ℝ} (hrn1 : r + 1 ≠ 0)
    (hden : ababcbEigDenExpr r lam ≠ 0) (hcp : ababcbCp64 r lam = 0) :
    ababcbStepQ6 r (ababcbUExpr r lam) (ababcbVExpr r lam) =
      lam • ababcbStepQ0 (ababcbUExpr r lam) (ababcbVExpr r lam) := by
  obtain ⟨_, _, _, h40, _, _, h50, h51, h52⟩ := stepQ345_coords hrn1 hden
  have h0 : ababcbStepQ6 r (ababcbUExpr r lam) (ababcbVExpr r lam) 0 =
      (lam • ababcbStepQ0 (ababcbUExpr r lam) (ababcbVExpr r lam)) 0 := by
    simp only [ababcbStepQ6_def, collisionOp_b_zero, h50, h40, h51, PiLp.smul_apply, smul_eq_mul,
      ababcbStepQ0_zero]
    field_simp [hrn1, hden]; simp only [ababcbVelUCore_apply, ababcbEigDenExpr_apply]; ring
  have h1 : ababcbStepQ6 r (ababcbUExpr r lam) (ababcbVExpr r lam) 1 =
      (lam • ababcbStepQ0 (ababcbUExpr r lam) (ababcbVExpr r lam)) 1 := by
    rw [ababcbStepQ6_def, collisionOp_b_one, h51, PiLp.smul_apply, smul_eq_mul, ababcbStepQ0_one,
      ababcbUExpr_apply, ← ababcbVelUCore_apply]
    field_simp [hrn1, hden]
  have h2 : ababcbStepQ6 r (ababcbUExpr r lam) (ababcbVExpr r lam) 2 =
      (lam • ababcbStepQ0 (ababcbUExpr r lam) (ababcbVExpr r lam)) 2 := by
    rw [ababcbStepQ6_def, collisionOp_b_two, h51, h52, PiLp.smul_apply, smul_eq_mul,
      ababcbStepQ0_two, ababcbVExpr_apply]
    field_simp [hrn1, hden]
    simp only [ababcbVelUCore_apply, ababcbVelQ4Core_apply]
    rw [ababcbCp64_apply, ababcbTraceNum_apply, ababcbQuadNum_apply] at hcp
    linear_combination 4 * hcp
  ext i; fin_cases i <;> [exact h0; exact h1; exact h2]

/-- Nonvanishing of `u` and all five active velocity components on `(0, r_crit)`. -/
theorem ababcb_stepQ_ne_zero_of_mem_Ioo_crit {r lam : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) ababcbCritR) (hcp : ababcbCp64 r lam = 0) :
    ababcbUExpr r lam ≠ 0 ∧
      ababcbStepQ1 r (ababcbUExpr r lam) (ababcbVExpr r lam) 1 ≠ 0 ∧
      ababcbStepQ2 r (ababcbUExpr r lam) (ababcbVExpr r lam) 0 ≠ 0 ∧
      ababcbStepQ3 r (ababcbUExpr r lam) (ababcbVExpr r lam) 1 ≠ 0 ∧
      ababcbStepQ4 r (ababcbUExpr r lam) (ababcbVExpr r lam) 2 ≠ 0 ∧
      ababcbStepQ5 r (ababcbUExpr r lam) (ababcbVExpr r lam) 1 ≠ 0 := by
  have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans ababcbCritR_lt_one⟩
  have hr_ne : r ≠ 0 := hr.1.ne'
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr01.2.ne
  have hrn1 : r + 1 ≠ 0 := by linarith [hr.1]
  have hlam : lam ≠ 0 := lam_ne_zero_of_ababcbCp64_eq_zero hr_ne hcp
  obtain ⟨hden, hu, hq1, hq2, hq3, hq4⟩ := ababcb_velCores_ne_zero_of_mem_Ioo_crit hr hcp
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := ababcbStepQ_coords_expr hrn1 hden
  rw [e1, e2, e3, e4, e5, e0]
  refine ⟨div_ne_zero (mul_ne_zero hr_ne hu) (mul_ne_zero (mul_ne_zero two_ne_zero hrn1) hden),
    div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hr1)) hq1)
      (mul_ne_zero hrn1 hden),
    div_ne_zero hq2 hden,
    div_ne_zero hq3 (mul_ne_zero (mul_ne_zero two_ne_zero hrn1) hden),
    div_ne_zero (neg_ne_zero.mpr hq4) (mul_ne_zero (pow_ne_zero 2 hrn1) hden),
    div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hlam) hu)
      (mul_ne_zero (mul_ne_zero two_ne_zero hrn1) hden)⟩

end SixStepVelocityIdentities

/-! ### Six-step position trajectories and `p_3(t_4), p_1(t_5)` elimination -/

section SixStepPositionIdentities

/-- Initial relative position vector `!₂[1, 0, x]` for the 6-step `ababcb` trajectory. -/
noncomputable def ababcbStepP0 (x : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, x]
@[simp] theorem ababcbStepP0_zero (x : ℝ) : ababcbStepP0 x 0 = 1 := by rfl
@[simp] theorem ababcbStepP0_one (x : ℝ) : ababcbStepP0 x 1 = 0 := by rfl
@[simp] theorem ababcbStepP0_two (x : ℝ) : ababcbStepP0 x 2 = x := by rfl

/-- Position vector after step 1 (`a`). -/
noncomputable def ababcbStepP1 (_r u v x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ababcbStepP0 x + (-ababcbStepP0 x 0 / ababcbStepQ0 u v 0) • ababcbStepQ0 u v
/-- Position vector after step 2 (`b`). -/
noncomputable def ababcbStepP2 (r u v x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ababcbStepP1 r u v x + (-ababcbStepP1 r u v x 1 / ababcbStepQ1 r u v 1) • ababcbStepQ1 r u v
/-- Position vector after step 3 (`a`). -/
noncomputable def ababcbStepP3 (r u v x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ababcbStepP2 r u v x + (-ababcbStepP2 r u v x 0 / ababcbStepQ2 r u v 0) • ababcbStepQ2 r u v
/-- Position vector after step 4 (`b`). -/
noncomputable def ababcbStepP4 (r u v x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ababcbStepP3 r u v x + (-ababcbStepP3 r u v x 1 / ababcbStepQ3 r u v 1) • ababcbStepQ3 r u v
/-- Position vector after step 5 (`c`). -/
noncomputable def ababcbStepP5 (r u v x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ababcbStepP4 r u v x + (-ababcbStepP4 r u v x 2 / ababcbStepQ4 r u v 2) • ababcbStepQ4 r u v
/-- Position vector after step 6 (`b`). -/
noncomputable def ababcbStepP6 (r u v x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ababcbStepP5 r u v x + (-ababcbStepP5 r u v x 1 / ababcbStepQ5 r u v 1) • ababcbStepQ5 r u v

theorem ababcbStepP1_def (_r u v x : ℝ) : ababcbStepP1 _r u v x =
    ababcbStepP0 x + (-ababcbStepP0 x 0 / ababcbStepQ0 u v 0) • ababcbStepQ0 u v := by rfl
theorem ababcbStepP2_def (r u v x : ℝ) : ababcbStepP2 r u v x =
    ababcbStepP1 r u v x +
      (-ababcbStepP1 r u v x 1 / ababcbStepQ1 r u v 1) • ababcbStepQ1 r u v := by rfl
theorem ababcbStepP3_def (r u v x : ℝ) : ababcbStepP3 r u v x =
    ababcbStepP2 r u v x +
      (-ababcbStepP2 r u v x 0 / ababcbStepQ2 r u v 0) • ababcbStepQ2 r u v := by rfl
theorem ababcbStepP4_def (r u v x : ℝ) : ababcbStepP4 r u v x =
    ababcbStepP3 r u v x +
      (-ababcbStepP3 r u v x 1 / ababcbStepQ3 r u v 1) • ababcbStepQ3 r u v := by rfl
theorem ababcbStepP5_def (r u v x : ℝ) : ababcbStepP5 r u v x =
    ababcbStepP4 r u v x +
      (-ababcbStepP4 r u v x 2 / ababcbStepQ4 r u v 2) • ababcbStepQ4 r u v := by rfl
theorem ababcbStepP6_def (r u v x : ℝ) : ababcbStepP6 r u v x =
    ababcbStepP5 r u v x +
      (-ababcbStepP5 r u v x 1 / ababcbStepQ5 r u v 1) • ababcbStepQ5 r u v := by rfl

/-- Denominator `16 (r^4 - 8 r^3 - 2 r^2 - 8 r + 1) λ - 256 r^4` of `p_3(t_4)`. -/
noncomputable def ababcbP3t4Den (r lam : ℝ) : ℝ :=
  16 * (r ^ 4 - 8 * r ^ 3 - 2 * r ^ 2 - 8 * r + 1) * lam - 256 * r ^ 4
@[simp, grind =] theorem ababcbP3t4Den_apply (r lam : ℝ) : ababcbP3t4Den r lam =
    16 * (r ^ 4 - 8 * r ^ 3 - 2 * r ^ 2 - 8 * r + 1) * lam - 256 * r ^ 4 := by rfl

/-- Constant-in-`x` quadratic factor `PosQ4(r, λ)` in `p_3(t_4)`. -/
noncomputable def ababcbPosQ4 (r lam : ℝ) : ℝ :=
  (-64 * r ^ 2 + 384 * r - 64) * lam ^ 2 +
    (r ^ 8 - 16 * r ^ 7 + 84 * r ^ 6 - 192 * r ^ 5 + 222 * r ^ 4 -
      208 * r ^ 3 + 196 * r ^ 2 - 96 * r + 9) * lam +
    (-16 * r ^ 8 + 128 * r ^ 7 - 288 * r ^ 6 - 80 * r ^ 4)
@[simp, grind =] theorem ababcbPosQ4_apply (r lam : ℝ) : ababcbPosQ4 r lam =
    (-64 * r ^ 2 + 384 * r - 64) * lam ^ 2 +
      (r ^ 8 - 16 * r ^ 7 + 84 * r ^ 6 - 192 * r ^ 5 + 222 * r ^ 4 -
        208 * r ^ 3 + 196 * r ^ 2 - 96 * r + 9) * lam +
      (-16 * r ^ 8 + 128 * r ^ 7 - 288 * r ^ 6 - 80 * r ^ 4) := by rfl

/-- Numerator `ababcbP3t4Den r lam * x + ababcbPosQ4 r lam` of `p_3(t_4)`. -/
noncomputable def ababcbP3t4Num (r lam x : ℝ) : ℝ :=
  ababcbP3t4Den r lam * x + ababcbPosQ4 r lam
@[simp, grind =] theorem ababcbP3t4Num_apply (r lam x : ℝ) :
    ababcbP3t4Num r lam x = ababcbP3t4Den r lam * x + ababcbPosQ4 r lam := by rfl

/-- Denominator of `p_1(t_5)` (`= 64 * ababcbVelQ4Core r lam`). -/
noncomputable def ababcbP1t5Den (r lam : ℝ) : ℝ := 64 * ababcbVelQ4Core r lam
@[simp, grind =] theorem ababcbP1t5Den_apply (r lam : ℝ) :
    ababcbP1t5Den r lam = 64 * ababcbVelQ4Core r lam := by rfl

/-- Linear-in-`x` coefficient `-16 λ (r^2 - 1)^2 (r^2 - 10 r + 1)` in `p_1(t_5)`. -/
noncomputable def ababcbP1t5C1 (r lam : ℝ) : ℝ :=
  -16 * lam * (r ^ 2 - 1) ^ 2 * (r ^ 2 - 10 * r + 1)
@[simp, grind =] theorem ababcbP1t5C1_apply (r lam : ℝ) :
    ababcbP1t5C1 r lam = -16 * lam * (r ^ 2 - 1) ^ 2 * (r ^ 2 - 10 * r + 1) := by rfl

/-- Constant-in-`x` coefficient in the numerator of `p_1(t_5)`. -/
noncomputable def ababcbP1t5C0 (r lam : ℝ) : ℝ :=
  (64 * r ^ 4 - 512 * r ^ 3 - 128 * r ^ 2 - 512 * r + 64) * lam ^ 2 +
    (-r ^ 10 + 18 * r ^ 9 - 101 * r ^ 8 + 216 * r ^ 7 - 66 * r ^ 6 + 652 * r ^ 5 -
      594 * r ^ 4 + 24 * r ^ 3 - 253 * r ^ 2 + 114 * r - 9) * lam +
    (-64 * r ^ 9 + 512 * r ^ 8 + 128 * r ^ 7 + 512 * r ^ 6 - 64 * r ^ 5)
@[simp, grind =] theorem ababcbP1t5C0_apply (r lam : ℝ) : ababcbP1t5C0 r lam =
    (64 * r ^ 4 - 512 * r ^ 3 - 128 * r ^ 2 - 512 * r + 64) * lam ^ 2 +
      (-r ^ 10 + 18 * r ^ 9 - 101 * r ^ 8 + 216 * r ^ 7 - 66 * r ^ 6 + 652 * r ^ 5 -
        594 * r ^ 4 + 24 * r ^ 3 - 253 * r ^ 2 + 114 * r - 9) * lam +
      (-64 * r ^ 9 + 512 * r ^ 8 + 128 * r ^ 7 + 512 * r ^ 6 - 64 * r ^ 5) := by rfl

/-- Numerator `ababcbP1t5C1 r lam * x + ababcbP1t5C0 r lam` of `p_1(t_5)`. -/
noncomputable def ababcbP1t5Num (r lam x : ℝ) : ℝ :=
  ababcbP1t5C1 r lam * x + ababcbP1t5C0 r lam
@[simp, grind =] theorem ababcbP1t5Num_apply (r lam x : ℝ) :
    ababcbP1t5Num r lam x = ababcbP1t5C1 r lam * x + ababcbP1t5C0 r lam := by rfl

/-- Irreducible quadratic factor `PosQ5(r, λ)` from eliminating `x` in `p_1(t_5) = 0`. -/
noncomputable def ababcbPosQ5 (r lam : ℝ) : ℝ :=
  (-64 * r ^ 2 + 512 * r + 64) * lam ^ 2 +
    (r ^ 8 - 18 * r ^ 7 + 102 * r ^ 6 - 234 * r ^ 5 + 104 * r ^ 4 -
      310 * r ^ 3 + 314 * r ^ 2 + 50 * r - 9) * lam +
    (64 * r ^ 7 - 512 * r ^ 6 - 64 * r ^ 5)
@[simp, grind =] theorem ababcbPosQ5_apply (r lam : ℝ) : ababcbPosQ5 r lam =
    (-64 * r ^ 2 + 512 * r + 64) * lam ^ 2 +
      (r ^ 8 - 18 * r ^ 7 + 102 * r ^ 6 - 234 * r ^ 5 + 104 * r ^ 4 -
        310 * r ^ 3 + 314 * r ^ 2 + 50 * r - 9) * lam +
      (64 * r ^ 7 - 512 * r ^ 6 - 64 * r ^ 5) := by rfl

/-- Denominator `64 (r^4 - 8 r^3 - 2 r^2 - 8 r + 1 - 16 λ) = -64 * velUCore` of `p_1(t_6)`. -/
noncomputable def ababcbP1t6Den (r lam : ℝ) : ℝ := -64 * ababcbVelUCore r lam
@[simp, grind =] theorem ababcbP1t6Den_apply (r lam : ℝ) :
    ababcbP1t6Den r lam = -64 * ababcbVelUCore r lam := by rfl

/-- Numerator `(c x + d)/λ` of `p_1(t_6)`. -/
noncomputable def ababcbP1t6Num (r lam x : ℝ) : ℝ :=
  16 * (r - 1) ^ 2 * (r + 1) ^ 2 * (r ^ 2 - 10 * r + 1) * x -
    64 * (r ^ 4 - 8 * r ^ 3 - 2 * r ^ 2 - 8 * r + 1) * lam +
    (r ^ 10 - 18 * r ^ 9 + 101 * r ^ 8 - 216 * r ^ 7 + 66 * r ^ 6 + 372 * r ^ 5 +
      594 * r ^ 4 - 24 * r ^ 3 + 253 * r ^ 2 - 114 * r + 9)
@[simp, grind =] theorem ababcbP1t6Num_apply (r lam x : ℝ) : ababcbP1t6Num r lam x =
    16 * (r - 1) ^ 2 * (r + 1) ^ 2 * (r ^ 2 - 10 * r + 1) * x -
      64 * (r ^ 4 - 8 * r ^ 3 - 2 * r ^ 2 - 8 * r + 1) * lam +
      (r ^ 10 - 18 * r ^ 9 + 101 * r ^ 8 - 216 * r ^ 7 + 66 * r ^ 6 + 372 * r ^ 5 +
        594 * r ^ 4 - 24 * r ^ 3 + 253 * r ^ 2 - 114 * r + 9) := by rfl

/-- Denominator `λ * ababcbP1t6Den r lam` of `p_3(t_6)`. -/
noncomputable def ababcbP3t6Den (r lam : ℝ) : ℝ := lam * ababcbP1t6Den r lam
@[simp, grind =] theorem ababcbP3t6Den_apply (r lam : ℝ) :
    ababcbP3t6Den r lam = lam * ababcbP1t6Den r lam := by rfl

/-- Numerator `a x + b` of `p_3(t_6)`. -/
noncomputable def ababcbP3t6Num (r lam x : ℝ) : ℝ := ababcbA r lam * x + ababcbB r lam
@[simp, grind =] theorem ababcbP3t6Num_apply (r lam x : ℝ) :
    ababcbP3t6Num r lam x = ababcbA r lam * x + ababcbB r lam := by rfl

private lemma stepP123_coords {r lam x : ℝ} (hr1 : r - 1 ≠ 0) (hrn1 : r + 1 ≠ 0)
    (hden : ababcbEigDenExpr r lam ≠ 0) (hq1 : ababcbVelQ1Core r lam ≠ 0)
    (hq2 : ababcbVelQ2Core r lam ≠ 0) :
    let u := ababcbUExpr r lam; let v := ababcbVExpr r lam
    ababcbStepP2 r u v x 0 =
      r ^ 2 * ababcbVelUCore r lam / (4 * (r - 1) ^ 2 * ababcbVelQ1Core r lam) ∧
    ababcbStepP2 r u v x 1 = 0 ∧
    ababcbStepP2 r u v x 2 =
      x - (lam * (64 * lam - r ^ 6 + 10 * r ^ 5 - 23 * r ^ 4 + 44 * r ^ 3 + r ^ 2 + 42 * r - 9) +
        r ^ 2 * (20 * r ^ 4 - 32 * r ^ 3 + 8 * r ^ 2 + 4)) /
        (16 * (r - 1) ^ 2 * ababcbVelQ1Core r lam) ∧
    ababcbStepP3 r u v x 0 = 0 ∧
    ababcbStepP3 r u v x 1 =
      -r ^ 3 * ababcbVelUCore r lam / (2 * (r + 1) * ababcbVelQ2Core r lam) ∧
    ababcbStepP3 r u v x 2 =
      x + (64 * lam ^ 2 * r ^ 2 - 128 * lam ^ 2 * r + 64 * lam ^ 2 - lam * r ^ 8 +
        12 * lam * r ^ 7 - 44 * lam * r ^ 6 + 100 * lam * r ^ 5 - 46 * lam * r ^ 4 +
        212 * lam * r ^ 3 - 28 * lam * r ^ 2 + 60 * lam * r - 9 * lam + 16 * r ^ 8 -
        48 * r ^ 7 + 160 * r ^ 6 + 32 * r ^ 5 + 80 * r ^ 4 + 16 * r ^ 3) /
        (16 * (r + 1) ^ 2 * ababcbVelQ2Core r lam) := by
  dsimp only
  obtain ⟨h10, h11, h12, h20, h21, h22⟩ := stepQ12_coords hrn1 hden
  have h11_ne : ababcbStepQ1 r (ababcbUExpr r lam) (ababcbVExpr r lam) 1 ≠ 0 := by
    rw [h11]; exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hr1)) hq1)
      (mul_ne_zero hrn1 hden)
  have h20_ne : ababcbStepQ2 r (ababcbUExpr r lam) (ababcbVExpr r lam) 0 ≠ 0 := by
    rw [h20]; exact div_ne_zero hq2 hden
  have hp20 : ababcbStepP2 r (ababcbUExpr r lam) (ababcbVExpr r lam) x 0 =
      r ^ 2 * ababcbVelUCore r lam / (4 * (r - 1) ^ 2 * ababcbVelQ1Core r lam) := by
    simp only [ababcbStepP2_def, ababcbStepP1_def, ababcbStepP0_zero, ababcbStepP0_one,
      ababcbStepQ0_zero, ababcbStepQ0_one, h10, h11, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [ababcbUExpr_apply]; field_simp [hr1, hrn1, hden, hq1]
    simp only [ababcbVelUCore_apply, ababcbVelQ1Core_apply, ababcbEigDenExpr_apply]; ring
  have hp21 : ababcbStepP2 r (ababcbUExpr r lam) (ababcbVExpr r lam) x 1 = 0 := by
    simp only [ababcbStepP2_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [h11_ne]; ring
  have hp22 : ababcbStepP2 r (ababcbUExpr r lam) (ababcbVExpr r lam) x 2 =
      x - (lam * (64 * lam - r ^ 6 + 10 * r ^ 5 - 23 * r ^ 4 + 44 * r ^ 3 + r ^ 2 + 42 * r - 9) +
        r ^ 2 * (20 * r ^ 4 - 32 * r ^ 3 + 8 * r ^ 2 + 4)) /
        (16 * (r - 1) ^ 2 * ababcbVelQ1Core r lam) := by
    simp only [ababcbStepP2_def, ababcbStepP1_def, ababcbStepP0_zero, ababcbStepP0_one,
      ababcbStepP0_two, ababcbStepQ0_zero, ababcbStepQ0_one, ababcbStepQ0_two, h11, h12,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [ababcbUExpr_apply, ababcbVExpr_apply]; field_simp [hr1, hrn1, hden, hq1]
    simp only [ababcbVelQ1Core_apply, ababcbEigDenExpr_apply]; ring
  have hp30 : ababcbStepP3 r (ababcbUExpr r lam) (ababcbVExpr r lam) x 0 = 0 := by
    simp only [ababcbStepP3_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [h20_ne]; ring
  have hp31 : ababcbStepP3 r (ababcbUExpr r lam) (ababcbVExpr r lam) x 1 =
      -r ^ 3 * ababcbVelUCore r lam / (2 * (r + 1) * ababcbVelQ2Core r lam) := by
    simp only [ababcbStepP3_def, hp21, hp20, h20, h21, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    field_simp [hr1, hrn1, hden, hq1, hq2]
    simp only [ababcbVelUCore_apply, ababcbVelQ2Core_apply]; ring
  have hp32 : ababcbStepP3 r (ababcbUExpr r lam) (ababcbVExpr r lam) x 2 =
      x + (64 * lam ^ 2 * r ^ 2 - 128 * lam ^ 2 * r + 64 * lam ^ 2 - lam * r ^ 8 +
        12 * lam * r ^ 7 - 44 * lam * r ^ 6 + 100 * lam * r ^ 5 - 46 * lam * r ^ 4 +
        212 * lam * r ^ 3 - 28 * lam * r ^ 2 + 60 * lam * r - 9 * lam + 16 * r ^ 8 -
        48 * r ^ 7 + 160 * r ^ 6 + 32 * r ^ 5 + 80 * r ^ 4 + 16 * r ^ 3) /
        (16 * (r + 1) ^ 2 * ababcbVelQ2Core r lam) := by
    simp only [ababcbStepP3_def, hp20, hp22, h20, h22, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    field_simp [hr1, hrn1, hden, hq1, hq2]
    simp only [ababcbVelUCore_apply, ababcbVelQ1Core_apply, ababcbVelQ2Core_apply]; ring
  exact ⟨hp20, hp21, hp22, hp30, hp31, hp32⟩

private lemma stepP45_coords {r lam x : ℝ} (hr1 : r - 1 ≠ 0) (hrn1 : r + 1 ≠ 0)
    (hden : ababcbEigDenExpr r lam ≠ 0) (hq1 : ababcbVelQ1Core r lam ≠ 0)
    (hq2 : ababcbVelQ2Core r lam ≠ 0) (hq3 : ababcbVelQ3Core r lam ≠ 0)
    (hq4 : ababcbVelQ4Core r lam ≠ 0) :
    let u := ababcbUExpr r lam; let v := ababcbVExpr r lam
    ababcbStepP4 r u v x 0 = -r ^ 4 * ababcbVelUCore r lam / ababcbVelQ3Core r lam ∧
    ababcbStepP4 r u v x 1 = 0 ∧
    ababcbStepP4 r u v x 2 = ababcbP3t4Num r lam x / ababcbP3t4Den r lam ∧
    ababcbStepP5 r u v x 0 = ababcbP1t5Num r lam x / ababcbP1t5Den r lam ∧
    ababcbStepP5 r u v x 1 = r * (r + 1) * ababcbP3t4Num r lam x / (32 * ababcbVelQ4Core r lam) ∧
    ababcbStepP5 r u v x 2 = 0 := by
  dsimp only
  obtain ⟨_, _, _, hp30, hp31, hp32⟩ := stepP123_coords (x := x) hr1 hrn1 hden hq1 hq2
  obtain ⟨_, _, _, _, _, h22⟩ := stepQ12_coords hrn1 hden
  obtain ⟨h30, h31, h32, h40, h41, h42, _, _, _⟩ := stepQ345_coords hrn1 hden
  have h31_ne : ababcbStepQ3 r (ababcbUExpr r lam) (ababcbVExpr r lam) 1 ≠ 0 := by
    rw [h31]; exact div_ne_zero hq3 (mul_ne_zero (mul_ne_zero two_ne_zero hrn1) hden)
  have h42_ne : ababcbStepQ4 r (ababcbUExpr r lam) (ababcbVExpr r lam) 2 ≠ 0 := by
    rw [h42]; exact div_ne_zero (neg_ne_zero.mpr hq4) (mul_ne_zero (pow_ne_zero 2 hrn1) hden)
  have hp3t4 : ababcbP3t4Den r lam = -16 * ababcbVelQ3Core r lam := by
    simp only [ababcbP3t4Den_apply, ababcbVelQ3Core_apply]; ring
  have hp40 : ababcbStepP4 r (ababcbUExpr r lam) (ababcbVExpr r lam) x 0 =
      -r ^ 4 * ababcbVelUCore r lam / ababcbVelQ3Core r lam := by
    simp only [ababcbStepP4_def, hp30, hp31, h30, h31, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    field_simp [hrn1, hden, hq2, hq3]
    simp only [ababcbVelUCore_apply, ababcbVelQ3Core_apply]; ring
  have hp41 : ababcbStepP4 r (ababcbUExpr r lam) (ababcbVExpr r lam) x 1 = 0 := by
    simp only [ababcbStepP4_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [h31_ne]; ring
  have hp42 : ababcbStepP4 r (ababcbUExpr r lam) (ababcbVExpr r lam) x 2 =
      ababcbP3t4Num r lam x / ababcbP3t4Den r lam := by
    simp only [ababcbStepP4_def, hp31, hp32, h31, h32, h22, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, ababcbP3t4Num_apply, hp3t4]
    field_simp [hrn1, hden, hq2, hq3]
    simp only [ababcbVelUCore_apply, ababcbVelQ2Core_apply, ababcbVelQ3Core_apply,
      ababcbPosQ4_apply]; ring
  refine ⟨hp40, hp41, hp42, ?_, ?_, ?_⟩
  · simp only [ababcbStepP5_def, hp40, hp42, h40, h42, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, ababcbP1t5Den_apply, ababcbP3t4Num_apply, hp3t4]
    field_simp [hrn1, hden, hq3, hq4]
    simp only [ababcbVelUCore_apply, ababcbVelQ3Core_apply, ababcbVelQ4Core_apply,
      ababcbPosQ4_apply, ababcbP1t5Num_apply, ababcbP1t5C1_apply, ababcbP1t5C0_apply]; ring
  · simp only [ababcbStepP5_def, hp41, hp42, h41, h42, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, ababcbP3t4Num_apply, hp3t4]
    field_simp [hrn1, hden, hq3, hq4]; ring
  · simp only [ababcbStepP5_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [h42_ne]; ring

/-- Exact rational expressions for intermediate step positions `p_1(t_1)` through `p_5(t_5)`. -/
theorem ababcbStepP_coords_expr {r lam x : ℝ} (hr1 : r - 1 ≠ 0) (hrn1 : r + 1 ≠ 0)
    (hden : ababcbEigDenExpr r lam ≠ 0) (hq1 : ababcbVelQ1Core r lam ≠ 0)
    (hq2 : ababcbVelQ2Core r lam ≠ 0) (hq3 : ababcbVelQ3Core r lam ≠ 0)
    (hq4 : ababcbVelQ4Core r lam ≠ 0) :
    ababcbStepP1 r (ababcbUExpr r lam) (ababcbVExpr r lam) x 1 = ababcbUExpr r lam ∧
    ababcbStepP2 r (ababcbUExpr r lam) (ababcbVExpr r lam) x 0 =
      r ^ 2 * ababcbVelUCore r lam / (4 * (r - 1) ^ 2 * ababcbVelQ1Core r lam) ∧
    ababcbStepP3 r (ababcbUExpr r lam) (ababcbVExpr r lam) x 1 =
      -r ^ 3 * ababcbVelUCore r lam / (2 * (r + 1) * ababcbVelQ2Core r lam) ∧
    ababcbStepP4 r (ababcbUExpr r lam) (ababcbVExpr r lam) x 0 =
      -r ^ 4 * ababcbVelUCore r lam / ababcbVelQ3Core r lam ∧
    ababcbStepP4 r (ababcbUExpr r lam) (ababcbVExpr r lam) x 2 =
      ababcbP3t4Num r lam x / ababcbP3t4Den r lam ∧
    ababcbStepP5 r (ababcbUExpr r lam) (ababcbVExpr r lam) x 0 =
      ababcbP1t5Num r lam x / ababcbP1t5Den r lam ∧
    ababcbStepP5 r (ababcbUExpr r lam) (ababcbVExpr r lam) x 1 =
      r * (r + 1) * ababcbP3t4Num r lam x / (32 * ababcbVelQ4Core r lam) := by
  obtain ⟨hp20, _, _, _, hp31, _⟩ := stepP123_coords (x := x) hr1 hrn1 hden hq1 hq2
  obtain ⟨hp40, _, hp42, hp50, hp51, _⟩ := stepP45_coords (x := x) hr1 hrn1 hden hq1 hq2 hq3 hq4
  exact ⟨by simp [ababcbStepP1_def], hp20, hp31, hp40, hp42, hp50, hp51⟩

/-- Exact rational expression for `p_3(t_4)` along the 6-step `ababcb` trajectory. -/
theorem ababcbStepP4_two {r lam x : ℝ} (hr1 : r - 1 ≠ 0) (hrn1 : r + 1 ≠ 0)
    (hden : ababcbEigDenExpr r lam ≠ 0) (hq1 : ababcbVelQ1Core r lam ≠ 0)
    (hq2 : ababcbVelQ2Core r lam ≠ 0) (hq3 : ababcbVelQ3Core r lam ≠ 0) :
    ababcbStepP4 r (ababcbUExpr r lam) (ababcbVExpr r lam) x 2 =
      ababcbP3t4Num r lam x / ababcbP3t4Den r lam := by
  obtain ⟨_, _, _, _, hp31, hp32⟩ := stepP123_coords (x := x) hr1 hrn1 hden hq1 hq2
  obtain ⟨_, _, _, _, _, h22⟩ := stepQ12_coords hrn1 hden
  obtain ⟨_, h31, h32, _, _, _⟩ := stepQ345_coords hrn1 hden
  have hp3t4 : ababcbP3t4Den r lam = -16 * ababcbVelQ3Core r lam := by
    simp only [ababcbP3t4Den_apply, ababcbVelQ3Core_apply]; ring
  simp only [ababcbStepP4_def, hp31, hp32, h31, h32, h22, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, ababcbP3t4Num_apply, hp3t4]
  field_simp [hrn1, hden, hq2, hq3]
  simp only [ababcbVelUCore_apply, ababcbVelQ2Core_apply, ababcbVelQ3Core_apply,
    ababcbPosQ4_apply]; ring

/-- Exact rational expression for `p_1(t_5)` along the 6-step `ababcb` trajectory. -/
theorem ababcbStepP5_zero {r lam x : ℝ} (hr1 : r - 1 ≠ 0) (hrn1 : r + 1 ≠ 0)
    (hden : ababcbEigDenExpr r lam ≠ 0) (hq1 : ababcbVelQ1Core r lam ≠ 0)
    (hq2 : ababcbVelQ2Core r lam ≠ 0) (hq3 : ababcbVelQ3Core r lam ≠ 0)
    (hq4 : ababcbVelQ4Core r lam ≠ 0) :
    ababcbStepP5 r (ababcbUExpr r lam) (ababcbVExpr r lam) x 0 =
      ababcbP1t5Num r lam x / ababcbP1t5Den r lam :=
  (stepP45_coords hr1 hrn1 hden hq1 hq2 hq3 hq4).2.2.2.1

/-- Exact rational expressions for `p_1(t_6)`, `p_3(t_6)`, and the homography equation
`p_3(t_6) (c x + d) = p_1(t_6) (a x + b)`. -/
theorem ababcbStepP6_coords_and_homog {r lam x : ℝ} (hr1 : r - 1 ≠ 0) (hrn1 : r + 1 ≠ 0)
    (hlam : lam ≠ 0) (hden : ababcbEigDenExpr r lam ≠ 0) (hu : ababcbVelUCore r lam ≠ 0)
    (hq1 : ababcbVelQ1Core r lam ≠ 0) (hq2 : ababcbVelQ2Core r lam ≠ 0)
    (hq3 : ababcbVelQ3Core r lam ≠ 0) (hq4 : ababcbVelQ4Core r lam ≠ 0) :
    ababcbStepP6 r (ababcbUExpr r lam) (ababcbVExpr r lam) x 0 =
      ababcbP1t6Num r lam x / ababcbP1t6Den r lam ∧
    ababcbStepP6 r (ababcbUExpr r lam) (ababcbVExpr r lam) x 2 =
      ababcbP3t6Num r lam x / ababcbP3t6Den r lam ∧
    ababcbStepP6 r (ababcbUExpr r lam) (ababcbVExpr r lam) x 2 *
        (ababcbC r lam * x + ababcbD r lam) =
      ababcbStepP6 r (ababcbUExpr r lam) (ababcbVExpr r lam) x 0 *
        (ababcbA r lam * x + ababcbB r lam) := by
  obtain ⟨_, _, _, hp50, hp51, hp52⟩ := stepP45_coords (x := x) hr1 hrn1 hden hq1 hq2 hq3 hq4
  obtain ⟨_, _, _, h40, _, _, h50q, h51q, h52q⟩ := stepQ345_coords hrn1 hden
  rw [h40] at h50q
  have hp60 : ababcbStepP6 r (ababcbUExpr r lam) (ababcbVExpr r lam) x 0 =
      ababcbP1t6Num r lam x / ababcbP1t6Den r lam := by
    simp only [ababcbStepP6_def, hp50, hp51, h50q, h51q, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, ababcbP1t5Den_apply, ababcbP1t6Den_apply]
    field_simp [hrn1, hlam, hden, hu, hq4]
    simp only [ababcbVelUCore_apply, ababcbVelQ4Core_apply, ababcbP3t4Num_apply,
      ababcbP3t4Den_apply, ababcbPosQ4_apply, ababcbP1t5Num_apply, ababcbP1t5C1_apply,
      ababcbP1t5C0_apply, ababcbP1t6Num_apply]; ring
  have hp62 : ababcbStepP6 r (ababcbUExpr r lam) (ababcbVExpr r lam) x 2 =
      ababcbP3t6Num r lam x / ababcbP3t6Den r lam := by
    simp only [ababcbStepP6_def, hp51, hp52, h51q, h52q, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, ababcbP3t6Den_apply, ababcbP1t6Den_apply]
    field_simp [hrn1, hlam, hden, hu, hq4]
    simp only [ababcbVelUCore_apply, ababcbP3t4Num_apply, ababcbP3t4Den_apply,
      ababcbPosQ4_apply, ababcbP3t6Num_apply, ababcbA_apply, ababcbB_apply]; ring
  refine ⟨hp60, hp62, ?_⟩
  rw [hp60, hp62, ababcbP3t6Num_apply, ababcbP3t6Den_apply]
  have hcd : ababcbC r lam * x + ababcbD r lam = lam * ababcbP1t6Num r lam x := by
    simp only [ababcbC_apply, ababcbD_apply, ababcbP1t6Num_apply]; ring
  rw [hcd]; field_simp [hlam, show ababcbP1t6Den r lam ≠ 0 from mul_ne_zero (by norm_num) hu]

/-- Algebraic `x`-elimination identity for `p_3(t_4)` against the fixed-point quadratic. -/
theorem ababcb_p3t4_elim (r lam : ℝ) :
    ababcbC r lam * ababcbPosQ4 r lam ^ 2 -
        (ababcbD r lam - ababcbA r lam) * ababcbP3t4Den r lam * ababcbPosQ4 r lam -
        ababcbB r lam * ababcbP3t4Den r lam ^ 2 =
      1024 * lam * r ^ 4 * ababcbVelUCore r lam ^ 2 * ababcbPosQ4 r lam := by
  simp only [ababcbA_apply, ababcbB_apply, ababcbC_apply, ababcbD_apply, ababcbPosQ4_apply,
    ababcbP3t4Den_apply, ababcbVelUCore_apply]; ring

/-- Algebraic `x`-elimination identity for `p_1(t_5)` against the fixed-point quadratic. -/
theorem ababcb_p1t5_elim (r lam : ℝ) :
    ababcbC r lam * ababcbP1t5C0 r lam ^ 2 -
        (ababcbD r lam - ababcbA r lam) * ababcbP1t5C1 r lam * ababcbP1t5C0 r lam -
        ababcbB r lam * ababcbP1t5C1 r lam ^ 2 =
      -1024 * lam * r ^ 5 * (r - 1) ^ 3 * (r + 1) ^ 3 * (r ^ 2 - 10 * r + 1) *
        ababcbVelUCore r lam * ababcbPosQ5 r lam := by
  simp only [ababcbA_apply, ababcbB_apply, ababcbC_apply, ababcbD_apply, ababcbP1t5C1_apply,
    ababcbP1t5C0_apply, ababcbVelUCore_apply, ababcbPosQ5_apply]; ring

/-- Resultant of `ababcbCp64` and `ababcbPosQ4`. -/
theorem ababcbCp64_posQ4_resultant {r lam : ℝ} (hcp : ababcbCp64 r lam = 0)
    (hq4 : ababcbPosQ4 r lam = 0) :
    16384 * r ^ 4 * (r - 1) ^ 6 * (r + 1) ^ 6 * (r ^ 2 - 10 * r + 1) *
      (5 * r ^ 4 - 40 * r ^ 3 + 102 * r ^ 2 - 40 * r + 5) ^ 2 = 0 := by
  have hres := ababcbCp64_sylvester32 hcp (b₂ := -64 * r ^ 2 + 384 * r - 64)
    (b₁ := r ^ 8 - 16 * r ^ 7 + 84 * r ^ 6 - 192 * r ^ 5 + 222 * r ^ 4 -
      208 * r ^ 3 + 196 * r ^ 2 - 96 * r + 9)
    (b₀ := -16 * r ^ 8 + 128 * r ^ 7 - 288 * r ^ 6 - 80 * r ^ 4)
    (by rw [ababcbPosQ4_apply] at hq4; linear_combination hq4)
  simp only [sylvester32Poly_def, ababcbTraceNum_apply, ababcbQuadNum_apply] at hres ⊢
  linear_combination hres

/-- Resultant of `ababcbCp64` and `ababcbPosQ5`. -/
theorem ababcbCp64_posQ5_resultant {r lam : ℝ} (hcp : ababcbCp64 r lam = 0)
    (hq5 : ababcbPosQ5 r lam = 0) :
    -65536 * r ^ 5 * (r - 1) ^ 5 * (r + 1) ^ 6 * (r ^ 2 - 10 * r + 1) *
      (r ^ 2 + 14 * r + 1) ^ 2 * ababcbP3 r = 0 := by
  have hres := ababcbCp64_sylvester32 hcp (b₂ := -64 * r ^ 2 + 512 * r + 64)
    (b₁ := r ^ 8 - 18 * r ^ 7 + 102 * r ^ 6 - 234 * r ^ 5 + 104 * r ^ 4 -
      310 * r ^ 3 + 314 * r ^ 2 + 50 * r - 9)
    (b₀ := 64 * r ^ 7 - 512 * r ^ 6 - 64 * r ^ 5)
    (by rw [ababcbPosQ5_apply] at hq5; linear_combination hq5)
  simp only [sylvester32Poly_def, ababcbTraceNum_apply, ababcbQuadNum_apply,
    ababcbP3_apply] at hres ⊢
  linear_combination hres

/-- Nonvanishing of `ababcbPosQ4`, `ababcbPosQ5`, `ababcbP3t4Num`, and `ababcbP1t5Num` on
`(0, r_crit)` whenever `cp64 = 0` and `(lam, x)` solves the fixed-point quadratic. -/
theorem ababcb_posQ4_posQ5_ne_zero_of_mem_Ioo_crit {r lam x : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) ababcbCritR) (hcp : ababcbCp64 r lam = 0)
    (hfix : ababcbC r lam * x ^ 2 + (ababcbD r lam - ababcbA r lam) * x -
      ababcbB r lam = 0) :
    ababcbPosQ4 r lam ≠ 0 ∧ ababcbPosQ5 r lam ≠ 0 ∧
      ababcbP3t4Num r lam x ≠ 0 ∧ ababcbP1t5Num r lam x ≠ 0 := by
  have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans ababcbCritR_lt_one⟩
  have hr_ne : r ≠ 0 := hr.1.ne'
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr01.2.ne
  have hrn1 : r + 1 ≠ 0 := by linarith [hr.1]
  have hq : r ^ 2 - 10 * r + 1 ≠ 0 := ((quadCrit_pos_iff hr01).mpr hr.2).ne'
  have h5 : 5 * r ^ 4 - 40 * r ^ 3 + 102 * r ^ 2 - 40 * r + 5 ≠ 0 :=
    (five_mul_r_pow_four_sub_pos r).ne'
  have h14 : r ^ 2 + 14 * r + 1 ≠ 0 := (r_sq_add_fourteen_mul_r_add_one_pos hr.1.le).ne'
  have hP3 : ababcbP3 r ≠ 0 := (ababcbP3_pos_of_mem_Ioc_crit ⟨hr.1, hr.2.le⟩).ne'
  have hlam : lam ≠ 0 := lam_ne_zero_of_ababcbCp64_eq_zero hr_ne hcp
  obtain ⟨_, hu, _, _, _, _⟩ := ababcb_velCores_ne_zero_of_mem_Ioo_crit hr hcp
  have hq4 : ababcbPosQ4 r lam ≠ 0 := fun h ↦ by
    have := ababcbCp64_posQ4_resultant hcp h; simp [hr_ne, hr1, hrn1, hq, h5] at this
  have hq5 : ababcbPosQ5 r lam ≠ 0 := fun h ↦ by
    have := ababcbCp64_posQ5_resultant hcp h
    simp [-ababcbP3_apply, hr_ne, hr1, hrn1, hq, h14, hP3] at this
  refine ⟨hq4, hq5, fun hp4 ↦ ?_, fun hp5 ↦ ?_⟩
  · have hsyl := sylvester21_eq_zero
      (show ababcbC r lam * x ^ 2 + (ababcbD r lam - ababcbA r lam) * x + (-ababcbB r lam) = 0
        by linear_combination hfix)
      (show ababcbP3t4Den r lam * x + ababcbPosQ4 r lam = 0 by simpa using hp4)
    have hid : ababcbC r lam * ababcbPosQ4 r lam ^ 2 -
        (ababcbD r lam - ababcbA r lam) * ababcbP3t4Den r lam * ababcbPosQ4 r lam -
        ababcbB r lam * ababcbP3t4Den r lam ^ 2 = 0 := by linear_combination hsyl
    rw [ababcb_p3t4_elim] at hid
    simp [-ababcbVelUCore_apply, -ababcbPosQ4_apply, hlam, hr_ne, hu, hq4] at hid
  · have hsyl := sylvester21_eq_zero
      (show ababcbC r lam * x ^ 2 + (ababcbD r lam - ababcbA r lam) * x + (-ababcbB r lam) = 0
        by linear_combination hfix)
      (show ababcbP1t5C1 r lam * x + ababcbP1t5C0 r lam = 0 by simpa using hp5)
    have hid : ababcbC r lam * ababcbP1t5C0 r lam ^ 2 -
        (ababcbD r lam - ababcbA r lam) * ababcbP1t5C1 r lam * ababcbP1t5C0 r lam -
        ababcbB r lam * ababcbP1t5C1 r lam ^ 2 = 0 := by linear_combination hsyl
    rw [ababcb_p1t5_elim] at hid
    simp [-ababcbVelUCore_apply, -ababcbPosQ5_apply, hlam, hr_ne, hr1, hrn1, hq, hu, hq5] at hid

end SixStepPositionIdentities

end Papers.arxiv_2411_10324
