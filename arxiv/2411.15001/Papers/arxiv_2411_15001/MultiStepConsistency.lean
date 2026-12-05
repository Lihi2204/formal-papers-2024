module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gauthier Wissocq, Yongle Liu, Rémi Abgrall,
   "A Positive- And Bound-Preserving Vectorial Lattice Boltzmann Method in Two Dimensions",
   arXiv:2411.15001, https://arxiv.org/abs/2411.15001, DOI: https://doi.org/10.1137/24m1712412.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2411.15001/README.md.
-/

public import Papers.arxiv_2411_15001.SecondOrderScheme

/-!
# Multi-Step Finite-Difference Reformulation and Consistency of the Second-Order D2Q5 Scheme

Formalizes Proposition 5 (`\label{eq:multistep_FD}`–`\label{eq:A_ad}`, lines 360–389) and
Appendix A (`\label{eq:D2Q5_with_T}`–`\label{eq:monolithic_scheme_short}`, lines 983–1088) of
Wissocq, Liu, and Abgrall (*A positive- and bound-preserving vectorial lattice Boltzmann method in
two dimensions*), built on `Papers.«arxiv-2411.15001».SecondOrderScheme`:

## Main declarations

- **Spatial shift, difference & averaging operators** (`\label{eq:A_ad}`, Appendix A):
  `VectorialLBM.d2q5ShiftOp`, `VectorialLBM.d2q5ShiftOp_comm`,
  `VectorialLBM.d2q5Dx`, `VectorialLBM.d2q5Dy`, `VectorialLBM.d2q5Ax`, `VectorialLBM.d2q5Ay`,
  `VectorialLBM.d2q5DxBar`, `VectorialLBM.d2q5DyBar`, `VectorialLBM.d2q5Aa`, corrected
  `VectorialLBM.d2q5Ad`, and paper-typo `VectorialLBM.d2q5AdPaperTypo`.
- **Monolithic moment transition operator & 5-step FD scheme** (`\label{eq:D2Q5_with_T}`,
  `\label{eq:monolithic_scheme_short}`, `\label{eq:multistep_FD}`, Appendix A):
  `VectorialLBM.d2q5MomTransitionOp`, `VectorialLBM.d2q5MomTransitionInvOp`,
  `VectorialLBM.d2q5MomTransitionOp_mul_inv`, `VectorialLBM.d2q5MomTransitionInvOp_mul`,
  `VectorialLBM.d2q5MomApply_secondOrderStep_eq_transitionOp`,
  `VectorialLBM.d2q5SecondOrderStep_iff_momTransitionOp`, `VectorialLBM.d2q5CayleyHamilton`,
  `VectorialLBM.d2q5CayleyHamilton_factored`, `VectorialLBM.d2q5Bx`, `VectorialLBM.d2q5By`,
  `VectorialLBM.d2q5Bx_add_d2q5By`, `VectorialLBM.d2q5MomTransitionOp_sq_add_row0`,
  `VectorialLBM.d2q5MomTransitionInvOp_sq_add_row0`, `VectorialLBM.d2q5MultistepFDResidual`,
  `VectorialLBM.d2q5SecondOrder_multistep_fd`.
- **Taylor consistency with the 2D hyperbolic PDE** (Proposition 5):
  `VectorialLBM.tendsto_d2q5MultistepFDResidual_div_sixteen_dt`,
  `VectorialLBM.tendsto_d2q5MultistepFDResidual_exactStreaming`.
- **Source-errata counterexample witnesses**:
  `VectorialLBM.not_d2q5CayleyHamilton_of_paperAd`,
  `VectorialLBM.not_d2q5MultistepFDResidual_eq_zero_of_paperAd`,
  `VectorialLBM.d2q5Bx_ne_d2q5By_witness`.

## Source correspondence

Corresponds to `main.tex` lines 360–389 (Proposition 5,
`\label{eq:multistep_FD}`, `\label{eq:A_ad}`) and lines 983–1088 (Appendix A,
`\label{eq:D2Q5_with_T}`, `\label{eq:monolithic_scheme_short}`). See
`README.md#formalization-notes`.
-/

@[expose] public section

open scoped Filter

noncomputable section

namespace Papers.arxiv_2411_15001.VectorialLBM

/-! ### 1. Spatial Shift, Difference, and Averaging Operators -/

section SpatialOperators

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Spatial integer shift operator `(i, j) ↦ u (i + di, j + dj)` on `ℤ × ℤ → E`. -/
def d2q5ShiftOp (di dj : ℤ) : Module.End ℝ (ℤ × ℤ → E) where
  toFun u p := u (p.1 + di, p.2 + dj)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem d2q5ShiftOp_def (di dj : ℤ) (u : ℤ × ℤ → E) (p : ℤ × ℤ) :
    d2q5ShiftOp di dj u p = u (p.1 + di, p.2 + dj) := rfl

@[simp, grind =] theorem d2q5ShiftOp_apply (di dj : ℤ) (u : ℤ × ℤ → E) (i j : ℤ) :
    d2q5ShiftOp di dj u (i, j) = u (i + di, j + dj) := rfl

@[simp, grind =] theorem d2q5ShiftOp_zero : d2q5ShiftOp (E := E) 0 0 = 1 := by
  ext u ⟨i, j⟩; simp

@[simp, grind =] theorem d2q5ShiftOp_mul (di₁ dj₁ di₂ dj₂ : ℤ) :
    d2q5ShiftOp (E := E) di₁ dj₁ * d2q5ShiftOp di₂ dj₂ =
      d2q5ShiftOp (di₁ + di₂) (dj₁ + dj₂) := by
  ext u ⟨i, j⟩; simp [mul_apply_eq_comp, add_assoc]

/-- Commutativity of spatial integer shift operators on `ℤ × ℤ → E`. -/
theorem d2q5ShiftOp_comm (di₁ dj₁ di₂ dj₂ : ℤ) :
    d2q5ShiftOp (E := E) di₁ dj₁ * d2q5ShiftOp di₂ dj₂ =
      d2q5ShiftOp di₂ dj₂ * d2q5ShiftOp di₁ dj₁ := by
  rw [d2q5ShiftOp_mul, d2q5ShiftOp_mul, add_comm di₁ di₂, add_comm dj₁ dj₂]

/-- Centered spatial $x$-difference operator $D_x = \frac{1}{2}(x^+ - x^-)$. -/
def d2q5Dx : Module.End ℝ (ℤ × ℤ → E) := (1 / 2 : ℝ) • (d2q5ShiftOp 1 0 - d2q5ShiftOp (-1) 0)

/-- Centered spatial $y$-difference operator $D_y = \frac{1}{2}(y^+ - y^-)$. -/
def d2q5Dy : Module.End ℝ (ℤ × ℤ → E) := (1 / 2 : ℝ) • (d2q5ShiftOp 0 1 - d2q5ShiftOp 0 (-1))

/-- Centered spatial $x$-average operator $A_x = \frac{1}{2}(x^+ + x^-)$. -/
def d2q5Ax : Module.End ℝ (ℤ × ℤ → E) := (1 / 2 : ℝ) • (d2q5ShiftOp 1 0 + d2q5ShiftOp (-1) 0)

/-- Centered spatial $y$-average operator $A_y = \frac{1}{2}(y^+ + y^-)$. -/
def d2q5Ay : Module.End ℝ (ℤ × ℤ → E) := (1 / 2 : ℝ) • (d2q5ShiftOp 0 1 + d2q5ShiftOp 0 (-1))

/-- Three-row $y$-averaged $x$-difference $\overline{D}_x = \frac{1}{3}(y^- + 1 + y^+) D_x$. -/
def d2q5DxBar : Module.End ℝ (ℤ × ℤ → E) :=
  (1 / 3 : ℝ) • ((d2q5ShiftOp 0 (-1) + 1 + d2q5ShiftOp 0 1) * d2q5Dx)

/-- Three-column $x$-averaged $y$-difference $\overline{D}_y = \frac{1}{3}(x^- + 1 + x^+) D_y$. -/
def d2q5DyBar : Module.End ℝ (ℤ × ℤ → E) :=
  (1 / 3 : ℝ) • ((d2q5ShiftOp (-1) 0 + 1 + d2q5ShiftOp 1 0) * d2q5Dy)

/-- Axial four-neighbor average operator $A_a = \frac{1}{4}(x^+ + x^- + y^+ + y^-)$. -/
def d2q5Aa : Module.End ℝ (ℤ × ℤ → E) :=
  (1 / 4 : ℝ) • (d2q5ShiftOp 1 0 + d2q5ShiftOp (-1) 0 + d2q5ShiftOp 0 1 + d2q5ShiftOp 0 (-1))

/-- Corrected diagonal four-neighbor average operator
$A_d = \frac{1}{4}(x^+ y^+ + x^- y^+ + x^+ y^- + x^- y^-)$ (`\label{eq:A_ad}`). -/
def d2q5Ad : Module.End ℝ (ℤ × ℤ → E) :=
  (1 / 4 : ℝ) • (d2q5ShiftOp 1 1 + d2q5ShiftOp (-1) 1 + d2q5ShiftOp 1 (-1) + d2q5ShiftOp (-1) (-1))

/-- Literal typo diagonal average repeating `(i - 1, j + 1)` and omitting `(i + 1, j - 1)`. -/
def d2q5AdPaperTypo : Module.End ℝ (ℤ × ℤ → E) :=
  (1 / 4 : ℝ) • (d2q5ShiftOp 1 1 + d2q5ShiftOp (-1) 1 + d2q5ShiftOp (-1) 1 + d2q5ShiftOp (-1) (-1))

theorem d2q5Dx_def : d2q5Dx (E := E) = (1 / 2 : ℝ) • (d2q5ShiftOp 1 0 - d2q5ShiftOp (-1) 0) := rfl
theorem d2q5Dy_def : d2q5Dy (E := E) = (1 / 2 : ℝ) • (d2q5ShiftOp 0 1 - d2q5ShiftOp 0 (-1)) := rfl
theorem d2q5Ax_def : d2q5Ax (E := E) = (1 / 2 : ℝ) • (d2q5ShiftOp 1 0 + d2q5ShiftOp (-1) 0) := rfl
theorem d2q5Ay_def : d2q5Ay (E := E) = (1 / 2 : ℝ) • (d2q5ShiftOp 0 1 + d2q5ShiftOp 0 (-1)) := rfl
theorem d2q5DxBar_def :
    d2q5DxBar (E := E) = (1 / 3 : ℝ) • ((d2q5ShiftOp 0 (-1) + 1 + d2q5ShiftOp 0 1) * d2q5Dx) := rfl
theorem d2q5DyBar_def :
    d2q5DyBar (E := E) = (1 / 3 : ℝ) • ((d2q5ShiftOp (-1) 0 + 1 + d2q5ShiftOp 1 0) * d2q5Dy) := rfl
theorem d2q5Aa_def : d2q5Aa (E := E) =
    (1 / 4 : ℝ) • (d2q5ShiftOp 1 0 + d2q5ShiftOp (-1) 0 + d2q5ShiftOp 0 1 + d2q5ShiftOp 0 (-1)) :=
  rfl
theorem d2q5Ad_def : d2q5Ad (E := E) =
    (1 / 4 : ℝ) •
      (d2q5ShiftOp 1 1 + d2q5ShiftOp (-1) 1 + d2q5ShiftOp 1 (-1) + d2q5ShiftOp (-1) (-1)) := rfl
theorem d2q5AdPaperTypo_def : d2q5AdPaperTypo (E := E) =
    (1 / 4 : ℝ) •
      (d2q5ShiftOp 1 1 + d2q5ShiftOp (-1) 1 + d2q5ShiftOp (-1) 1 + d2q5ShiftOp (-1) (-1)) := rfl

@[simp, grind =] theorem d2q5Dx_apply (u : ℤ × ℤ → E) (i j : ℤ) :
    d2q5Dx u (i, j) = (1 / 2 : ℝ) • (u (i + 1, j) - u (i - 1, j)) := by
  simp [d2q5Dx_def, sub_eq_add_neg]
@[simp, grind =] theorem d2q5Dy_apply (u : ℤ × ℤ → E) (i j : ℤ) :
    d2q5Dy u (i, j) = (1 / 2 : ℝ) • (u (i, j + 1) - u (i, j - 1)) := by
  simp [d2q5Dy_def, sub_eq_add_neg]
@[simp, grind =] theorem d2q5Ax_apply (u : ℤ × ℤ → E) (i j : ℤ) :
    d2q5Ax u (i, j) = (1 / 2 : ℝ) • (u (i + 1, j) + u (i - 1, j)) := by
  simp [d2q5Ax_def, sub_eq_add_neg]
@[simp, grind =] theorem d2q5Ay_apply (u : ℤ × ℤ → E) (i j : ℤ) :
    d2q5Ay u (i, j) = (1 / 2 : ℝ) • (u (i, j + 1) + u (i, j - 1)) := by
  simp [d2q5Ay_def, sub_eq_add_neg]
@[simp, grind =] theorem d2q5DxBar_apply (u : ℤ × ℤ → E) (i j : ℤ) : d2q5DxBar u (i, j) =
    (1 / 3 : ℝ) • (d2q5Dx u (i, j - 1) + d2q5Dx u (i, j) + d2q5Dx u (i, j + 1)) := by
  simp [d2q5DxBar_def, sub_eq_add_neg]
@[simp, grind =] theorem d2q5DyBar_apply (u : ℤ × ℤ → E) (i j : ℤ) : d2q5DyBar u (i, j) =
    (1 / 3 : ℝ) • (d2q5Dy u (i - 1, j) + d2q5Dy u (i, j) + d2q5Dy u (i + 1, j)) := by
  simp [d2q5DyBar_def, sub_eq_add_neg]
@[simp, grind =] theorem d2q5Aa_apply (u : ℤ × ℤ → E) (i j : ℤ) : d2q5Aa u (i, j) =
    (1 / 4 : ℝ) • (u (i + 1, j) + u (i - 1, j) + u (i, j + 1) + u (i, j - 1)) := by
  simp [d2q5Aa_def, sub_eq_add_neg]
@[simp, grind =] theorem d2q5Ad_apply (u : ℤ × ℤ → E) (i j : ℤ) : d2q5Ad u (i, j) = (1 / 4 : ℝ) •
    (u (i + 1, j + 1) + u (i - 1, j + 1) + u (i + 1, j - 1) + u (i - 1, j - 1)) := by
  simp [d2q5Ad_def, sub_eq_add_neg]
@[simp, grind =] theorem d2q5AdPaperTypo_apply (u : ℤ × ℤ → E) (i j : ℤ) :
    d2q5AdPaperTypo u (i, j) = (1 / 4 : ℝ) •
      (u (i + 1, j + 1) + u (i - 1, j + 1) + u (i - 1, j + 1) + u (i - 1, j - 1)) := by
  simp [d2q5AdPaperTypo_def, sub_eq_add_neg]

private lemma d2q5Ax_add_d2q5Ay : d2q5Ax (E := E) + d2q5Ay = (2 : ℝ) • d2q5Aa := by
  ext u ⟨i, j⟩; simp; module

private lemma d2q5Ax_mul_d2q5Ay : d2q5Ax (E := E) * d2q5Ay = d2q5Ad := by
  ext u ⟨i, j⟩; simp [mul_apply_eq_comp]; module

private lemma commute_d2q5Ax_d2q5Ay : Commute (d2q5Ax (E := E)) d2q5Ay := by
  rw [Commute, SemiconjBy, d2q5Ax_mul_d2q5Ay]
  ext u ⟨i, j⟩; simp [mul_apply_eq_comp]; module

end SpatialOperators

/-! ### 2. Monolithic Moment Transition Operator, Cayley–Hamilton, and 5-Step FD Form -/

section MonolithicAndMultistep

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private def d2q5StreamEnd (k : Fin 5) : Module.End ℝ (ℤ × ℤ → E) := match k with
  | 0 => d2q5ShiftOp (-1) 0 | 1 => d2q5ShiftOp 1 0
  | 2 => d2q5ShiftOp 0 (-1) | 3 => d2q5ShiftOp 0 1 | 4 => 1

private def d2q5StreamInvEnd (k : Fin 5) : Module.End ℝ (ℤ × ℤ → E) := match k with
  | 0 => d2q5ShiftOp 1 0 | 1 => d2q5ShiftOp (-1) 0
  | 2 => d2q5ShiftOp 0 1 | 3 => d2q5ShiftOp 0 (-1) | 4 => 1

private lemma d2q5StreamEnd_mul_inv (k : Fin 5) :
    d2q5StreamEnd (E := E) k * d2q5StreamInvEnd k = 1 := by
  fin_cases k <;> simp [d2q5StreamEnd, d2q5StreamInvEnd]

private lemma d2q5StreamInvEnd_mul (k : Fin 5) :
    d2q5StreamInvEnd (E := E) k * d2q5StreamEnd k = 1 := by
  fin_cases k <;> simp [d2q5StreamEnd, d2q5StreamInvEnd]

private lemma d2q5StreamEnd_eq_shift (k : Fin 5) :
    d2q5StreamEnd (E := E) k = d2q5ShiftOp (-d2q5ShiftX k) (-d2q5ShiftY k) := by
  fin_cases k <;> simp [d2q5StreamEnd]

private lemma d2q5MomApply_pt (v : Fin 5 → ℤ × ℤ → E) (k : Fin 5) (p : ℤ × ℤ) :
    d2q5MomApply v k p = d2q5MomApply (fun l ↦ v l p) k := by
  simp only [d2q5MomApply_def, Finset.sum_apply, Pi.smul_apply]

private lemma d2q5MomInvApply_pt (m : Fin 5 → ℤ × ℤ → E) (k : Fin 5) (p : ℤ × ℤ) :
    d2q5MomInvApply m k p = d2q5MomInvApply (fun l ↦ m l p) k := by
  simp only [d2q5MomInvApply_def, Finset.sum_apply, Pi.smul_apply]

private lemma d2q5MomInvApply_neg (m : Fin 5 → E) :
    d2q5MomInvApply (-m) = -d2q5MomInvApply m := by
  rw [← d2q5MomEquiv_symm_apply (E := E), map_neg, d2q5MomEquiv_symm_apply]

private lemma d2q5MomInvApply_sub_smul (c : ℝ) (v w : Fin 5 → E) :
    d2q5MomInvApply (v - c • w) = d2q5MomInvApply v - c • d2q5MomInvApply w := by
  rw [← d2q5MomEquiv_symm_apply (E := E), map_sub, map_smul,
    d2q5MomEquiv_symm_apply, d2q5MomEquiv_symm_apply]

/-- Monolithic moment transition operator `A = -Q T Q⁻¹` acting on 5-moment fields
`Fin 5 → ℤ × ℤ → E` (`\label{eq:monolithic_scheme_short}`). -/
def d2q5MomTransitionOp : Module.End ℝ (Fin 5 → ℤ × ℤ → E) where
  toFun m :=
    ![-m 0 + d2q5Dx (m 1) + d2q5Dy (m 2) + (m 3 - d2q5Ax (m 3)) + (m 4 - d2q5Ay (m 4)),
      -d2q5Ax (m 1) + d2q5Dx (m 3), -d2q5Ay (m 2) + d2q5Dy (m 4),
      d2q5Dx (m 1) - d2q5Ax (m 3), d2q5Dy (m 2) - d2q5Ay (m 4)]
  map_add' m₁ m₂ := by ext k p; fin_cases k <;> simp <;> module
  map_smul' c m := by ext k p; fin_cases k <;> simp <;> module

/-- Inverse monolithic moment transition operator `A⁻¹ = -Q T⁻¹ Q⁻¹` acting on 5-moment fields
`Fin 5 → ℤ × ℤ → E`. -/
def d2q5MomTransitionInvOp : Module.End ℝ (Fin 5 → ℤ × ℤ → E) where
  toFun m :=
    ![-m 0 - d2q5Dx (m 1) - d2q5Dy (m 2) + (m 3 - d2q5Ax (m 3)) + (m 4 - d2q5Ay (m 4)),
      -d2q5Ax (m 1) - d2q5Dx (m 3), -d2q5Ay (m 2) - d2q5Dy (m 4),
      -d2q5Dx (m 1) - d2q5Ax (m 3), -d2q5Dy (m 2) - d2q5Ay (m 4)]
  map_add' m₁ m₂ := by ext k p; fin_cases k <;> simp <;> module
  map_smul' c m := by ext k p; fin_cases k <;> simp <;> module

@[simp] theorem d2q5MomTransitionOp_apply (m : Fin 5 → ℤ × ℤ → E) :
    d2q5MomTransitionOp m =
      ![-m 0 + d2q5Dx (m 1) + d2q5Dy (m 2) + (m 3 - d2q5Ax (m 3)) + (m 4 - d2q5Ay (m 4)),
        -d2q5Ax (m 1) + d2q5Dx (m 3), -d2q5Ay (m 2) + d2q5Dy (m 4),
        d2q5Dx (m 1) - d2q5Ax (m 3), d2q5Dy (m 2) - d2q5Ay (m 4)] := rfl

@[simp] theorem d2q5MomTransitionInvOp_apply (m : Fin 5 → ℤ × ℤ → E) :
    d2q5MomTransitionInvOp m =
      ![-m 0 - d2q5Dx (m 1) - d2q5Dy (m 2) + (m 3 - d2q5Ax (m 3)) + (m 4 - d2q5Ay (m 4)),
        -d2q5Ax (m 1) - d2q5Dx (m 3), -d2q5Ay (m 2) - d2q5Dy (m 4),
        -d2q5Dx (m 1) - d2q5Ax (m 3), -d2q5Dy (m 2) - d2q5Ay (m 4)] := rfl

/-- First row (`r₁ A`) of `d2q5MomTransitionOp`. -/
theorem d2q5MomTransitionOp_zero (m : Fin 5 → ℤ × ℤ → E) : d2q5MomTransitionOp m 0 =
    -m 0 + d2q5Dx (m 1) + d2q5Dy (m 2) + (m 3 - d2q5Ax (m 3)) + (m 4 - d2q5Ay (m 4)) := rfl

/-- First row (`r₁ A⁻¹`) of `d2q5MomTransitionInvOp`. -/
theorem d2q5MomTransitionInvOp_zero (m : Fin 5 → ℤ × ℤ → E) : d2q5MomTransitionInvOp m 0 =
    -m 0 - d2q5Dx (m 1) - d2q5Dy (m 2) + (m 3 - d2q5Ax (m 3)) + (m 4 - d2q5Ay (m 4)) := rfl

private lemma d2q5MomTransitionOp_eq_conj (m : Fin 5 → ℤ × ℤ → E) :
    d2q5MomTransitionOp m =
      -d2q5MomApply (fun k ↦ d2q5StreamEnd k (d2q5MomInvApply m k)) := by
  rw [d2q5MomTransitionOp_apply]; ext k ⟨i, j⟩
  fin_cases k <;> simp [d2q5StreamEnd] <;> simp only [sub_eq_add_neg] <;> norm_num <;> module

private lemma d2q5MomTransitionInvOp_eq_conj (m : Fin 5 → ℤ × ℤ → E) :
    d2q5MomTransitionInvOp m =
      -d2q5MomApply (fun k ↦ d2q5StreamInvEnd k (d2q5MomInvApply m k)) := by
  rw [d2q5MomTransitionInvOp_apply]; ext k ⟨i, j⟩
  fin_cases k <;> simp [d2q5StreamInvEnd] <;> simp only [sub_eq_add_neg] <;> norm_num <;> module

private lemma d2q5MomInvApply_neg_apply (w : Fin 5 → ℤ × ℤ → E) :
    d2q5MomInvApply (-d2q5MomApply w) = -w := by
  rw [d2q5MomInvApply_neg, d2q5MomInvApply_apply]

/-- Right-inverse identity `A * A⁻¹ = 1` on `Fin 5 → ℤ × ℤ → E`. -/
@[simp] theorem d2q5MomTransitionOp_mul_inv :
    d2q5MomTransitionOp (E := E) * d2q5MomTransitionInvOp = 1 := by
  refine LinearMap.ext fun m ↦ funext fun k ↦ funext fun p ↦ ?_
  rw [mul_apply_eq_comp, d2q5MomTransitionOp_eq_conj, d2q5MomTransitionInvOp_eq_conj,
    d2q5MomInvApply_neg_apply]
  simp only [Pi.neg_apply, map_neg, ← mul_apply_eq_comp, d2q5StreamEnd_mul_inv, one_apply_eq_self]
  change (-d2q5MomApply (-(fun k ↦ d2q5MomInvApply m k))) k p = m k p
  rw [d2q5MomApply_neg, neg_neg, d2q5MomApply_inv]

/-- Left-inverse identity `A⁻¹ * A = 1` on `Fin 5 → ℤ × ℤ → E`. -/
@[simp] theorem d2q5MomTransitionInvOp_mul :
    d2q5MomTransitionInvOp (E := E) * d2q5MomTransitionOp = 1 := by
  refine LinearMap.ext fun m ↦ funext fun k ↦ funext fun p ↦ ?_
  rw [mul_apply_eq_comp, d2q5MomTransitionInvOp_eq_conj, d2q5MomTransitionOp_eq_conj,
    d2q5MomInvApply_neg_apply]
  simp only [Pi.neg_apply, map_neg, ← mul_apply_eq_comp, d2q5StreamInvEnd_mul, one_apply_eq_self]
  change (-d2q5MomApply (-(fun k ↦ d2q5MomInvApply m k))) k p = m k p
  rw [d2q5MomApply_neg, neg_neg, d2q5MomApply_inv]

/-- Moment-space formula for `d2q5SecondOrderStep` (`\label{eq:monolithic_scheme_short}`):
for `a ≠ 0`, `m^{n+1} = A (m^n - 2 m^{eq,n})`. -/
theorem d2q5MomApply_secondOrderStep_eq_transitionOp (f g : E → E) (α : ℝ) {a : ℝ} (ha : a ≠ 0)
    (uDist : Fin 5 → ℤ × ℤ → E) :
    (fun k p ↦ d2q5MomApply (fun l ↦ d2q5SecondOrderStep f g α a uDist l p.1 p.2) k) =
      d2q5MomTransitionOp
        ((fun k p ↦ d2q5MomApply (fun l ↦ uDist l p) k) -
          (2 : ℝ) • (fun k p ↦ d2q5EqMom f g α a (d2q5MacroOfDist uDist p) k)) := by
  let m : Fin 5 → ℤ × ℤ → E := fun k p ↦ d2q5MomApply (fun l ↦ uDist l p) k
  let meq : Fin 5 → ℤ × ℤ → E := fun k p ↦ d2q5EqMom f g α a (d2q5MacroOfDist uDist p) k
  rw [d2q5MomTransitionOp_eq_conj]; ext k ⟨x, y⟩
  have hsub : ∀ l p, d2q5MomInvApply (m - (2 : ℝ) • meq) l p =
      uDist l p - (2 : ℝ) • d2q5Maxwellian f g α a l (d2q5MacroOfDist uDist p) := by
    intro l p; rw [d2q5MomInvApply_pt]
    have hmax := congrArg d2q5MomInvApply
      (d2q5MomApply_maxwellian f g α ha (d2q5MacroOfDist uDist p))
    rw [d2q5MomInvApply_apply] at hmax
    change d2q5MomInvApply ((fun c ↦ m c p) - (2 : ℝ) • (fun c ↦ meq c p)) l = _
    rw [d2q5MomInvApply_sub_smul, d2q5MomInvApply_apply, ← hmax]; rfl
  have hst : (fun l ↦ d2q5StreamEnd l (d2q5MomInvApply (m - (2 : ℝ) • meq) l)) =
      -(fun l p ↦ d2q5SecondOrderStep f g α a uDist l p.1 p.2) := by
    ext l ⟨x', y'⟩
    rw [d2q5StreamEnd_eq_shift, d2q5ShiftOp_apply,
      show x' + -d2q5ShiftX l = x' - d2q5ShiftX l by ring,
      show y' + -d2q5ShiftY l = y' - d2q5ShiftY l by ring,
      hsub l (x' - d2q5ShiftX l, y' - d2q5ShiftY l)]
    simp only [Pi.neg_apply]; rw [d2q5SecondOrderStep_def]; module
  rw [hst, d2q5MomApply_neg, neg_neg, d2q5MomApply_pt]

/-- Exact equivalence between one second-order kinetic step `d2q5SecondOrderStep` (`a ≠ 0`) and
the monolithic moment transition relation `m^{n+1} = A (m^n - 2 m^{eq,n})`
(`\label{eq:monolithic_scheme_short}`). -/
theorem d2q5SecondOrderStep_iff_momTransitionOp (f g : E → E) (α : ℝ) {a : ℝ} (ha : a ≠ 0)
    (uDist uDistNext : Fin 5 → ℤ × ℤ → E) :
    (∀ (k : Fin 5) (i j : ℤ),
      uDistNext k (i, j) = d2q5SecondOrderStep f g α a uDist k i j) ↔
    (fun k p ↦ d2q5MomApply (fun l ↦ uDistNext l p) k) =
      d2q5MomTransitionOp
        ((fun k p ↦ d2q5MomApply (fun l ↦ uDist l p) k) -
          (2 : ℝ) • (fun k p ↦ d2q5EqMom f g α a (d2q5MacroOfDist uDist p) k)) := by
  rw [← d2q5MomApply_secondOrderStep_eq_transitionOp f g α ha uDist]; constructor
  · intro h; ext k ⟨i, j⟩
    exact congrFun (congrArg d2q5MomApply (funext fun l ↦ h l i j)) k
  · intro h k i j
    have hpt : d2q5MomApply (fun l ↦ uDistNext l (i, j)) =
        d2q5MomApply (fun l ↦ d2q5SecondOrderStep f g α a uDist l i j) :=
      funext fun c ↦ congrFun (congrFun h c) (i, j)
    simpa only [d2q5MomInvApply_apply] using congrFun (congrArg d2q5MomInvApply hpt) k

private lemma d2q5MomTransitionOp_pow_eq_conj (n : ℕ) (m : Fin 5 → ℤ × ℤ → E) :
    (d2q5MomTransitionOp ^ n) m =
      (-1 : ℝ) ^ n • d2q5MomApply (fun k ↦ (d2q5StreamEnd k ^ n) (d2q5MomInvApply m k)) := by
  induction n with
  | zero => simp [d2q5MomApply_inv]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, d2q5MomTransitionOp_eq_conj,
      d2q5MomInvApply_apply, pow_succ]
    ext k p; simp only [Pi.smul_apply, Pi.neg_apply, pow_succ', mul_apply_eq_comp]; module

private lemma d2q5StreamEnd_annihilates (k : Fin 5) :
    -(d2q5StreamEnd (E := E) k ^ 5) +
        ((4 : ℝ) • d2q5Aa + (1 : Module.End ℝ (ℤ × ℤ → E))) *
          (d2q5StreamEnd k ^ 4 - d2q5StreamEnd k) +
        ((4 : ℝ) • d2q5Aa + (4 : ℝ) • d2q5Ad +
            (2 : ℝ) • (1 : Module.End ℝ (ℤ × ℤ → E))) *
          (-(d2q5StreamEnd k ^ 3) + d2q5StreamEnd k ^ 2) +
        1 = 0 := by
  fin_cases k
  case «4» => simp [d2q5StreamEnd]
  all_goals
    ext u ⟨i, j⟩
    simp only [d2q5StreamEnd, d2q5Aa_def, d2q5Ad_def, pow_succ, pow_zero, one_mul,
      mul_apply_eq_comp, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.smul_apply, LinearMap.zero_apply, one_apply_eq_self, d2q5ShiftOp_apply,
      Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.zero_apply, add_assoc]
    norm_num
    module

private lemma d2q5MomApply_commute_spatial (S : Module.End ℝ (ℤ × ℤ → E))
    (v : Fin 5 → ℤ × ℤ → E) (k : Fin 5) :
    S (d2q5MomApply v k) = d2q5MomApply (fun l ↦ S (v l)) k := by
  simp only [d2q5MomApply_def, map_sum, map_smul]

/-- **Cayley–Hamilton identity** for the monolithic D2Q5 moment transition operator:
`[A^5 + (4 A_a + I)(A^4 + A) + (4 A_a + 4 A_d + 2 I)(A^3 + A^2) + I] m = 0`. -/
theorem d2q5CayleyHamilton (m : Fin 5 → ℤ × ℤ → E) (k : Fin 5) :
    (d2q5MomTransitionOp ^ 5) m k +
      ((4 : ℝ) • d2q5Aa ((d2q5MomTransitionOp ^ 4) m k + d2q5MomTransitionOp m k) +
        ((d2q5MomTransitionOp ^ 4) m k + d2q5MomTransitionOp m k)) +
      ((4 : ℝ) • d2q5Aa ((d2q5MomTransitionOp ^ 3) m k + (d2q5MomTransitionOp ^ 2) m k) +
        (4 : ℝ) • d2q5Ad ((d2q5MomTransitionOp ^ 3) m k + (d2q5MomTransitionOp ^ 2) m k) +
        (2 : ℝ) • ((d2q5MomTransitionOp ^ 3) m k + (d2q5MomTransitionOp ^ 2) m k)) +
      m k = 0 := by
  let S1 : Module.End ℝ (ℤ × ℤ → E) := (4 : ℝ) • d2q5Aa + 1
  let S2 : Module.End ℝ (ℤ × ℤ → E) := (4 : ℝ) • d2q5Aa + (4 : ℝ) • d2q5Ad + (2 : ℝ) • 1
  have hp1 : d2q5MomTransitionOp m = (-1 : ℝ) ^ 1 •
      d2q5MomApply (fun l ↦ (d2q5StreamEnd l ^ 1) (d2q5MomInvApply m l)) := by
    simpa only [pow_one] using d2q5MomTransitionOp_pow_eq_conj 1 m
  change (d2q5MomTransitionOp ^ 5) m k +
      S1 ((d2q5MomTransitionOp ^ 4) m k + d2q5MomTransitionOp m k) +
      S2 ((d2q5MomTransitionOp ^ 3) m k + (d2q5MomTransitionOp ^ 2) m k) + m k = 0
  rw [d2q5MomTransitionOp_pow_eq_conj 5, d2q5MomTransitionOp_pow_eq_conj 4, hp1,
    d2q5MomTransitionOp_pow_eq_conj 3, d2q5MomTransitionOp_pow_eq_conj 2]
  norm_num only
  simp only [Pi.smul_apply, one_smul, neg_one_smul, map_add, map_neg, d2q5MomApply_commute_spatial]
  have hm : m k = d2q5MomApply (fun l ↦ d2q5MomInvApply m l) k := by rw [d2q5MomApply_inv]
  conv_lhs => rhs; rw [hm]
  have hsum_neg : ∀ (g : Fin 5 → ℤ × ℤ → E),
      -(∑ l : Fin 5, d2q5MomMat k l • g l) = ∑ l : Fin 5, d2q5MomMat k l • (-g l) := fun g ↦ by
    simp only [← Finset.sum_neg_distrib, ← smul_neg]
  simp only [d2q5MomApply_def, hsum_neg, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [← smul_add, ← smul_add, ← smul_add, ← smul_add, ← smul_add]
  have hann := LinearMap.congr_fun (d2q5StreamEnd_annihilates (E := E) l) (d2q5MomInvApply m l)
  simp only [LinearMap.add_apply, LinearMap.neg_apply, mul_apply_eq_comp,
    one_apply_eq_self, LinearMap.zero_apply] at hann
  have heq : -(d2q5StreamEnd l ^ 5) (d2q5MomInvApply m l) +
      (S1 ((d2q5StreamEnd l ^ 4) (d2q5MomInvApply m l)) +
        -S1 ((d2q5StreamEnd l ^ 1) (d2q5MomInvApply m l))) +
      (-S2 ((d2q5StreamEnd l ^ 3) (d2q5MomInvApply m l)) +
        S2 ((d2q5StreamEnd l ^ 2) (d2q5MomInvApply m l))) +
      d2q5MomInvApply m l = 0 := by
    rw [pow_one, ← sub_eq_add_neg, ← map_sub S1, ← map_neg S2, ← map_add S2]
    simpa only [S1, S2, LinearMap.add_apply, LinearMap.neg_apply, one_apply_eq_self,
      sub_eq_add_neg, add_assoc] using hann
  rw [heq, smul_zero]

private lemma d2q5MomTransitionOp_commute_shift (di dj : ℤ) (w : Fin 5 → ℤ × ℤ → E) (k : Fin 5) :
    d2q5MomTransitionOp (fun l ↦ d2q5ShiftOp di dj (w l)) k =
      d2q5ShiftOp di dj (d2q5MomTransitionOp w k) := by
  ext ⟨i, j⟩
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, d2q5MomTransitionOp_apply, Nat.succ_eq_add_one,
      Nat.reduceAdd, Matrix.cons_val', Pi.add_apply, Pi.neg_apply, d2q5ShiftOp_apply,
      d2q5Dx_apply, one_div, d2q5Dy_apply, Pi.sub_apply, d2q5Ax_apply, smul_add, d2q5Ay_apply,
      neg_add_rev, Matrix.cons_val_fin_one, Matrix.cons_val_zero]
    rw [add_right_comm i 1 di, ← add_sub_right_comm i di 1,
      add_right_comm j 1 dj, ← add_sub_right_comm j dj 1]
  · simp only [Fin.mk_one, Fin.isValue, d2q5MomTransitionOp_apply, Nat.succ_eq_add_one,
      Nat.reduceAdd, Matrix.cons_val', Pi.add_apply, Pi.neg_apply, d2q5ShiftOp_apply,
      d2q5Dx_apply, one_div, d2q5Dy_apply, Pi.sub_apply, d2q5Ax_apply, smul_add, d2q5Ay_apply,
      neg_add_rev, Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [add_right_comm i 1 di, ← add_sub_right_comm i di 1]
  · simp only [Fin.reduceFinMk, d2q5MomTransitionOp_apply, Nat.succ_eq_add_one, Nat.reduceAdd,
      Fin.isValue, Matrix.cons_val', Pi.add_apply, Pi.neg_apply, d2q5ShiftOp_apply, d2q5Dx_apply,
      one_div, d2q5Dy_apply, Pi.sub_apply, d2q5Ax_apply, smul_add, d2q5Ay_apply, neg_add_rev,
      Matrix.cons_val_fin_one, Matrix.cons_val, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [add_right_comm j 1 dj, ← add_sub_right_comm j dj 1]
  · simp only [Fin.reduceFinMk, d2q5MomTransitionOp_apply, Nat.succ_eq_add_one, Nat.reduceAdd,
      Fin.isValue, Matrix.cons_val', Pi.add_apply, Pi.neg_apply, d2q5ShiftOp_apply, d2q5Dx_apply,
      one_div, d2q5Dy_apply, Pi.sub_apply, d2q5Ax_apply, smul_add, d2q5Ay_apply, neg_add_rev,
      Matrix.cons_val_fin_one, Matrix.cons_val, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [add_right_comm i 1 di, ← add_sub_right_comm i di 1]
  · simp only [Fin.reduceFinMk, d2q5MomTransitionOp_apply, Nat.succ_eq_add_one, Nat.reduceAdd,
      Fin.isValue, Matrix.cons_val', Pi.add_apply, Pi.neg_apply, d2q5ShiftOp_apply, d2q5Dx_apply,
      one_div, d2q5Dy_apply, Pi.sub_apply, d2q5Ax_apply, smul_add, d2q5Ay_apply, neg_add_rev,
      Matrix.cons_val_fin_one, Matrix.cons_val, Matrix.cons_val_one]
    rw [add_right_comm j 1 dj, ← add_sub_right_comm j dj 1]

private lemma d2q5MomTransitionOp_commute_aa (w : Fin 5 → ℤ × ℤ → E) (k : Fin 5) :
    d2q5MomTransitionOp (fun l ↦ d2q5Aa (w l)) k = d2q5Aa (d2q5MomTransitionOp w k) := by
  simp only [d2q5Aa_def, LinearMap.smul_apply, LinearMap.add_apply]
  change d2q5MomTransitionOp ((1 / 4 : ℝ) • ((fun l ↦ d2q5ShiftOp 1 0 (w l)) +
    (fun l ↦ d2q5ShiftOp (-1) 0 (w l)) + (fun l ↦ d2q5ShiftOp 0 1 (w l)) +
    (fun l ↦ d2q5ShiftOp 0 (-1) (w l)))) k = _
  simp only [map_smul, map_add, Pi.smul_apply, Pi.add_apply, d2q5MomTransitionOp_commute_shift]

private lemma d2q5MomTransitionOp_commute_ad (w : Fin 5 → ℤ × ℤ → E) (k : Fin 5) :
    d2q5MomTransitionOp (fun l ↦ d2q5Ad (w l)) k = d2q5Ad (d2q5MomTransitionOp w k) := by
  simp only [d2q5Ad_def, LinearMap.smul_apply, LinearMap.add_apply]
  change d2q5MomTransitionOp ((1 / 4 : ℝ) • ((fun l ↦ d2q5ShiftOp 1 1 (w l)) +
    (fun l ↦ d2q5ShiftOp (-1) 1 (w l)) + (fun l ↦ d2q5ShiftOp 1 (-1) (w l)) +
    (fun l ↦ d2q5ShiftOp (-1) (-1) (w l)))) k = _
  simp only [map_smul, map_add, Pi.smul_apply, Pi.add_apply, d2q5MomTransitionOp_commute_shift]

/-- Factored Cayley–Hamilton form
`(A + I)(A^4 + 4 A_a A^3 + (2 + 4 A_d) A^2 + 4 A_a A + I) m = 0`. -/
theorem d2q5CayleyHamilton_factored (m : Fin 5 → ℤ × ℤ → E) (k : Fin 5) :
    let q : Fin 5 → ℤ × ℤ → E := fun l ↦
      (d2q5MomTransitionOp ^ 4) m l + (4 : ℝ) • d2q5Aa ((d2q5MomTransitionOp ^ 3) m l) +
        ((2 : ℝ) • (d2q5MomTransitionOp ^ 2) m l +
          (4 : ℝ) • d2q5Ad ((d2q5MomTransitionOp ^ 2) m l)) +
        (4 : ℝ) • d2q5Aa (d2q5MomTransitionOp m l) + m l
    d2q5MomTransitionOp q k + q k = 0 := by
  intro q
  have hAq : d2q5MomTransitionOp q k =
      (d2q5MomTransitionOp ^ 5) m k + (4 : ℝ) • d2q5Aa ((d2q5MomTransitionOp ^ 4) m k) +
        ((2 : ℝ) • (d2q5MomTransitionOp ^ 3) m k +
          (4 : ℝ) • d2q5Ad ((d2q5MomTransitionOp ^ 3) m k)) +
        (4 : ℝ) • d2q5Aa ((d2q5MomTransitionOp ^ 2) m k) + d2q5MomTransitionOp m k := by
    change d2q5MomTransitionOp ((d2q5MomTransitionOp ^ 4) m +
      (4 : ℝ) • (fun l ↦ d2q5Aa ((d2q5MomTransitionOp ^ 3) m l)) +
      ((2 : ℝ) • (d2q5MomTransitionOp ^ 2) m +
        (4 : ℝ) • (fun l ↦ d2q5Ad ((d2q5MomTransitionOp ^ 2) m l))) +
      (4 : ℝ) • (fun l ↦ d2q5Aa (d2q5MomTransitionOp m l)) + m) k = _
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, d2q5MomTransitionOp_commute_aa,
      d2q5MomTransitionOp_commute_ad, ← mul_apply_eq_comp, ← pow_two, ← pow_succ']
  rw [hAq, ← d2q5CayleyHamilton m k, map_add d2q5Aa, map_add d2q5Aa, map_add d2q5Ad]
  dsimp only [q]; module

/-- Fourth-component row-projection operator $B_x = 4 A_a - 2 A_d - A_x - 1$. -/
def d2q5Bx : Module.End ℝ (ℤ × ℤ → E) := (4 : ℝ) • d2q5Aa - (2 : ℝ) • d2q5Ad - d2q5Ax - 1

/-- Fifth-component row-projection operator $B_y = 4 A_a - 2 A_d - A_y - 1$. -/
def d2q5By : Module.End ℝ (ℤ × ℤ → E) := (4 : ℝ) • d2q5Aa - (2 : ℝ) • d2q5Ad - d2q5Ay - 1

theorem d2q5Bx_def : d2q5Bx (E := E) = (4 : ℝ) • d2q5Aa - (2 : ℝ) • d2q5Ad - d2q5Ax - 1 := rfl
theorem d2q5By_def : d2q5By (E := E) = (4 : ℝ) • d2q5Aa - (2 : ℝ) • d2q5Ad - d2q5Ay - 1 := rfl

@[simp, grind =] theorem d2q5Bx_apply (u : ℤ × ℤ → E) (i j : ℤ) : d2q5Bx u (i, j) =
    (4 : ℝ) • d2q5Aa u (i, j) - (2 : ℝ) • d2q5Ad u (i, j) - d2q5Ax u (i, j) - u (i, j) := by
  simp [d2q5Bx_def]

@[simp, grind =] theorem d2q5By_apply (u : ℤ × ℤ → E) (i j : ℤ) : d2q5By u (i, j) =
    (4 : ℝ) • d2q5Aa u (i, j) - (2 : ℝ) • d2q5Ad u (i, j) - d2q5Ay u (i, j) - u (i, j) := by
  simp [d2q5By_def]

/-- Sum identity `B_x + B_y = 2 (3 A_a - 2 A_d - 1)`. -/
theorem d2q5Bx_add_d2q5By :
    d2q5Bx (E := E) + d2q5By = (2 : ℝ) • ((3 : ℝ) • d2q5Aa - (2 : ℝ) • d2q5Ad - 1) := by
  ext u p
  have hax := congrFun (LinearMap.congr_fun (d2q5Ax_add_d2q5Ay (E := E)) u) p
  simp only [d2q5Bx_def, d2q5By_def, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, one_apply_eq_self, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    at hax ⊢
  rw [show (4 : ℝ) • d2q5Aa u p - (2 : ℝ) • d2q5Ad u p - d2q5Ax u p - u p +
      ((4 : ℝ) • d2q5Aa u p - (2 : ℝ) • d2q5Ad u p - d2q5Ay u p - u p) =
      (8 : ℝ) • d2q5Aa u p - (4 : ℝ) • d2q5Ad u p - (d2q5Ax u p + d2q5Ay u p) -
        (2 : ℝ) • u p by module, hax]
  module

/-- Exact first-row identity `r₁ [A² + (4 A_a + 1) A]` with distinct columns `(B_x, B_y)`. -/
theorem d2q5MomTransitionOp_sq_add_row0 (m : Fin 5 → ℤ × ℤ → E) :
    (d2q5MomTransitionOp ^ 2) m 0 +
        ((4 : ℝ) • d2q5Aa (d2q5MomTransitionOp m 0) + d2q5MomTransitionOp m 0) =
      -((4 : ℝ) • d2q5Aa (m 0)) + (3 : ℝ) • d2q5DxBar (m 1) + (3 : ℝ) • d2q5DyBar (m 2) +
        d2q5Bx (m 3) + d2q5By (m 4) := by
  ext ⟨i, j⟩
  simp [pow_two, mul_apply_eq_comp]; simp only [sub_eq_add_neg, add_assoc]; norm_num; module

/-- Exact first-row identity `r₁ [(4 A_a + 1) A⁻¹ + A⁻²]` with distinct columns `(B_x, B_y)`. -/
theorem d2q5MomTransitionInvOp_sq_add_row0 (m : Fin 5 → ℤ × ℤ → E) :
    ((4 : ℝ) • d2q5Aa (d2q5MomTransitionInvOp m 0) + d2q5MomTransitionInvOp m 0) +
        (d2q5MomTransitionInvOp ^ 2) m 0 =
      -((4 : ℝ) • d2q5Aa (m 0)) - (3 : ℝ) • d2q5DxBar (m 1) - (3 : ℝ) • d2q5DyBar (m 2) +
        d2q5Bx (m 3) + d2q5By (m 4) := by
  ext ⟨i, j⟩
  simp [pow_two, mul_apply_eq_comp]; simp only [sub_eq_add_neg, add_assoc]; norm_num; module

/-- Multi-step finite-difference residual operator (`\label{eq:multistep_FD}`) with corrected
diagonal average `d2q5Ad`, evaluated at time step `n : ℕ` for macro-variable history `u` and
speed sequence `a`. -/
def d2q5MultistepFDResidual (f g : E → E) (α : ℝ) (a : ℕ → ℝ) (u : ℕ → ℤ × ℤ → E)
    (n : ℕ) (i j : ℤ) : E :=
  let u41 : ℤ × ℤ → E := fun p ↦ u (n + 4) p - u (n + 1) p
  let u32 : ℤ × ℤ → E := fun p ↦ u (n + 3) p - u (n + 2) p
  (u (n + 5) (i, j) + ((4 : ℝ) • d2q5Aa u41 (i, j) - u41 (i, j)) +
      ((4 : ℝ) • d2q5Ad u32 (i, j) - (4 : ℝ) • d2q5Aa u32 (i, j) + (2 : ℝ) • u32 (i, j)) -
      u n (i, j)) +
    (2 : ℝ) •
      (d2q5Dx (fun p ↦ (a (n + 4))⁻¹ • f (u (n + 4) p)) (i, j) +
        (3 : ℝ) • d2q5DxBar (fun p ↦ (a (n + 3))⁻¹ • f (u (n + 3) p)) (i, j) +
        (3 : ℝ) • d2q5DxBar (fun p ↦ (a (n + 2))⁻¹ • f (u (n + 2) p)) (i, j) +
        d2q5Dx (fun p ↦ (a (n + 1))⁻¹ • f (u (n + 1) p)) (i, j)) +
    (2 : ℝ) •
      (d2q5Dy (fun p ↦ (a (n + 4))⁻¹ • g (u (n + 4) p)) (i, j) +
        (3 : ℝ) • d2q5DyBar (fun p ↦ (a (n + 3))⁻¹ • g (u (n + 3) p)) (i, j) +
        (3 : ℝ) • d2q5DyBar (fun p ↦ (a (n + 2))⁻¹ • g (u (n + 2) p)) (i, j) +
        d2q5Dy (fun p ↦ (a (n + 1))⁻¹ • g (u (n + 1) p)) (i, j)) +
    (2 * (1 - α)) •
      ((u41 (i, j) - d2q5Aa u41 (i, j)) +
        ((3 : ℝ) • d2q5Aa u32 (i, j) - (2 : ℝ) • d2q5Ad u32 (i, j) - u32 (i, j)))

theorem d2q5MultistepFDResidual_def (f g : E → E) (α : ℝ) (a : ℕ → ℝ) (u : ℕ → ℤ × ℤ → E)
    (n : ℕ) (i j : ℤ) :
    d2q5MultistepFDResidual f g α a u n i j =
      (u (n + 5) (i, j) + ((4 : ℝ) • d2q5Aa (fun p ↦ u (n + 4) p - u (n + 1) p) (i, j) -
          (u (n + 4) (i, j) - u (n + 1) (i, j))) +
        ((4 : ℝ) • d2q5Ad (fun p ↦ u (n + 3) p - u (n + 2) p) (i, j) -
          (4 : ℝ) • d2q5Aa (fun p ↦ u (n + 3) p - u (n + 2) p) (i, j) +
          (2 : ℝ) • (u (n + 3) (i, j) - u (n + 2) (i, j))) - u n (i, j)) +
      (2 : ℝ) • (d2q5Dx (fun p ↦ (a (n + 4))⁻¹ • f (u (n + 4) p)) (i, j) +
        (3 : ℝ) • d2q5DxBar (fun p ↦ (a (n + 3))⁻¹ • f (u (n + 3) p)) (i, j) +
        (3 : ℝ) • d2q5DxBar (fun p ↦ (a (n + 2))⁻¹ • f (u (n + 2) p)) (i, j) +
        d2q5Dx (fun p ↦ (a (n + 1))⁻¹ • f (u (n + 1) p)) (i, j)) +
      (2 : ℝ) • (d2q5Dy (fun p ↦ (a (n + 4))⁻¹ • g (u (n + 4) p)) (i, j) +
        (3 : ℝ) • d2q5DyBar (fun p ↦ (a (n + 3))⁻¹ • g (u (n + 3) p)) (i, j) +
        (3 : ℝ) • d2q5DyBar (fun p ↦ (a (n + 2))⁻¹ • g (u (n + 2) p)) (i, j) +
        d2q5Dy (fun p ↦ (a (n + 1))⁻¹ • g (u (n + 1) p)) (i, j)) +
      (2 * (1 - α)) • ((u (n + 4) (i, j) - u (n + 1) (i, j) -
          d2q5Aa (fun p ↦ u (n + 4) p - u (n + 1) p) (i, j)) +
        ((3 : ℝ) • d2q5Aa (fun p ↦ u (n + 3) p - u (n + 2) p) (i, j) -
          (2 : ℝ) • d2q5Ad (fun p ↦ u (n + 3) p - u (n + 2) p) (i, j) -
          (u (n + 3) (i, j) - u (n + 2) (i, j)))) := rfl

private lemma d2q5MultistepFD_algebra (α : ℝ)
    (u5 u4 u3 u2 u1 u0 aa4 aa3 aa2 aa1 ad3 ad2 : E)
    (dx4 dx1 dxb3 dxb2 dy4 dy1 dyb3 dyb2 d41 d42 d11 d12 d31 d32 d21 d22 : E)
    (hmain :
      u5 + ((4 : ℝ) • (aa4 + aa1) + (u4 + u1)) +
          ((4 : ℝ) • (aa3 + aa2) + (4 : ℝ) • (ad3 + ad2) + (2 : ℝ) • (u3 + u2)) + u0 +
        (2 : ℝ) • ((-u4 + dx4 + dy4 + d41 + d42) +
          (-((4 : ℝ) • aa3) + (3 : ℝ) • dxb3 + (3 : ℝ) • dyb3 + d31 + d32) -
          (-((4 : ℝ) • aa2) - (3 : ℝ) • dxb2 - (3 : ℝ) • dyb2 + d21 + d22) -
          (-u1 - dx1 - dy1 + d11 + d12) - ((4 : ℝ) • aa2 + (4 : ℝ) • ad2 + (2 : ℝ) • u2) -
          ((4 : ℝ) • aa1 + u1) - u0) = 0)
    (hd4 : d41 + d42 = (1 - α) • (u4 - aa4)) (hd1 : d11 + d12 = (1 - α) • (u1 - aa1))
    (hd3 : d31 + d32 = (1 - α) • ((3 : ℝ) • aa3 - (2 : ℝ) • ad3 - u3))
    (hd2 : d21 + d22 = (1 - α) • ((3 : ℝ) • aa2 - (2 : ℝ) • ad2 - u2)) :
    (u5 + ((4 : ℝ) • (aa4 - aa1) - (u4 - u1)) +
        ((4 : ℝ) • (ad3 - ad2) - (4 : ℝ) • (aa3 - aa2) + (2 : ℝ) • (u3 - u2)) - u0) +
      (2 : ℝ) • (dx4 + (3 : ℝ) • dxb3 + (3 : ℝ) • dxb2 + dx1) +
      (2 : ℝ) • (dy4 + (3 : ℝ) • dyb3 + (3 : ℝ) • dyb2 + dy1) +
      (2 * (1 - α)) • ((u4 - u1 - (aa4 - aa1)) +
        ((3 : ℝ) • (aa3 - aa2) - (2 : ℝ) • (ad3 - ad2) - (u3 - u2))) = 0 := by
  rw [add_assoc _ d41 d42, add_assoc _ d31 d32, add_assoc _ d21 d22, add_assoc _ d11 d12,
    hd4, hd1, hd3, hd2] at hmain
  rw [← hmain]; module

private lemma d2q5Bx_eqMom_add_d2q5By_eqMom (f g : E → E) (α a : ℝ) (u : ℤ × ℤ → E) (i j : ℤ) :
    d2q5Bx (fun p ↦ d2q5EqMom f g α a (u p) 3) (i, j) +
        d2q5By (fun p ↦ d2q5EqMom f g α a (u p) 4) (i, j) =
      (1 - α) • ((3 : ℝ) • d2q5Aa u (i, j) - (2 : ℝ) • d2q5Ad u (i, j) - u (i, j)) := by
  have hsum := congrFun (LinearMap.congr_fun (d2q5Bx_add_d2q5By (E := E))
    (fun p ↦ d2q5EqMom f g α a (u p) 3)) (i, j)
  rw [LinearMap.add_apply, Pi.add_apply] at hsum
  have h34 : (fun p ↦ d2q5EqMom f g α a (u p) 4) = fun p ↦ d2q5EqMom f g α a (u p) 3 := by
    ext p; simp only [d2q5EqMom_three, d2q5EqMom_four]
  have h3 : (fun p ↦ d2q5EqMom f g α a (u p) 3) = ((1 - α) / 2 : ℝ) • u := by
    ext p; simp only [d2q5EqMom_three, Pi.smul_apply]
  rw [h34, hsum, h3]
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, one_apply_eq_self, Pi.smul_apply,
    Pi.sub_apply, map_smul, smul_sub, smul_smul]
  norm_num; module

private lemma d2q5Ax_eqMom_add_d2q5Ay_eqMom (f g : E → E) (α a : ℝ) (u : ℤ × ℤ → E) (i j : ℤ) :
    (d2q5EqMom f g α a (u (i, j)) 3 - d2q5Ax (fun p ↦ d2q5EqMom f g α a (u p) 3) (i, j)) +
        (d2q5EqMom f g α a (u (i, j)) 4 - d2q5Ay (fun p ↦ d2q5EqMom f g α a (u p) 4) (i, j)) =
      (1 - α) • (u (i, j) - d2q5Aa u (i, j)) := by
  have hax := congrFun (LinearMap.congr_fun (d2q5Ax_add_d2q5Ay (E := E)) u) (i, j)
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply] at hax
  have h3 : (fun p ↦ d2q5EqMom f g α a (u p) 3) = ((1 - α) / 2 : ℝ) • u := by
    ext p; simp only [d2q5EqMom_three, Pi.smul_apply]
  have h4 : (fun p ↦ d2q5EqMom f g α a (u p) 4) = ((1 - α) / 2 : ℝ) • u := by
    ext p; simp only [d2q5EqMom_four, Pi.smul_apply]
  rw [h3, h4]; simp only [Pi.smul_apply, map_smul, smul_sub, d2q5EqMom_three, d2q5EqMom_four]
  rw [show ∀ x1 x2 : E, (((1 - α) / 2 : ℝ) • u (i, j) - ((1 - α) / 2 : ℝ) • x1) +
      (((1 - α) / 2 : ℝ) • u (i, j) - ((1 - α) / 2 : ℝ) • x2) =
      ((1 - α) / 2 : ℝ) • ((2 : ℝ) • u (i, j) - (x1 + x2)) from fun _ _ ↦ by module, hax]
  module

/-- **Exact 5-step finite-difference reformulation** (`\label{eq:multistep_FD}`): any trajectory
`uDist : ℕ → Fin 5 → ℤ × ℤ → E` of `d2q5SecondOrderStep` with nonzero kinetic speeds `∀ n, a n ≠ 0`
satisfies `d2q5MultistepFDResidual f g α a (fun k p ↦ d2q5MacroOfDist (uDist k) p) n i j = 0`. -/
theorem d2q5SecondOrder_multistep_fd (f g : E → E) (α : ℝ) (a : ℕ → ℝ) (ha : ∀ n : ℕ, a n ≠ 0)
    (uDist : ℕ → Fin 5 → ℤ × ℤ → E)
    (hstep : ∀ (n : ℕ) (k : Fin 5) (i j : ℤ),
      uDist (n + 1) k (i, j) = d2q5SecondOrderStep f g α (a n) (uDist n) k i j)
    (n : ℕ) (i j : ℤ) :
    d2q5MultistepFDResidual f g α a (fun k p ↦ d2q5MacroOfDist (uDist k) p) n i j = 0 := by
  let A := d2q5MomTransitionOp (E := E)
  let Ainv := d2q5MomTransitionInvOp (E := E)
  let uM : ℕ → ℤ × ℤ → E := fun t p ↦ d2q5MacroOfDist (uDist t) p
  let m : ℕ → Fin 5 → ℤ × ℤ → E := fun t k p ↦ d2q5MomApply (fun l ↦ uDist t l p) k
  let meq : ℕ → Fin 5 → ℤ × ℤ → E := fun t k p ↦ d2q5EqMom f g α (a t) (uM t p) k
  have hm0 : ∀ t, m t 0 = uM t := fun t ↦ by
    ext p; simp [m, uM, d2q5MacroOfDist_def, Fin.sum_univ_five]
  have hstep_mom : ∀ t : ℕ, A (m t) = m (t + 1) + (2 : ℝ) • A (meq t) := fun t ↦ by
    have hmon := ((d2q5SecondOrderStep_iff_momTransitionOp f g α (ha t)
      (uDist t) (uDist (t + 1))).mp (hstep t)).symm
    change A (m t - (2 : ℝ) • meq t) = m (t + 1) at hmon
    rw [map_sub, map_smul] at hmon; exact eq_add_of_sub_eq hmon
  have hA1 : A (m n) = m (n + 1) + (2 : ℝ) • A (meq n) := hstep_mom n
  have hA2 : (A ^ 2) (m n) = m (n + 2) + (2 : ℝ) • A (meq (n + 1)) + (2 : ℝ) • (A ^ 2) (meq n) := by
    rw [pow_two, mul_apply_eq_comp, hA1, map_add, map_smul, hstep_mom (n + 1), ← mul_apply_eq_comp,
      ← pow_two]
  have hA3 : (A ^ 3) (m n) = m (n + 3) + (2 : ℝ) • A (meq (n + 2)) +
      (2 : ℝ) • (A ^ 2) (meq (n + 1)) + (2 : ℝ) • (A ^ 3) (meq n) := by
    rw [pow_succ' A 2, mul_apply_eq_comp, hA2, map_add, map_add, map_smul, map_smul,
      hstep_mom (n + 2)]; simp only [← mul_apply_eq_comp, ← pow_two, ← pow_succ']
  have hA4 : (A ^ 4) (m n) = m (n + 4) + (2 : ℝ) • A (meq (n + 3)) +
      (2 : ℝ) • (A ^ 2) (meq (n + 2)) + (2 : ℝ) • (A ^ 3) (meq (n + 1)) +
      (2 : ℝ) • (A ^ 4) (meq n) := by
    rw [pow_succ' A 3, mul_apply_eq_comp, hA3, map_add, map_add, map_add, map_smul, map_smul,
      map_smul, hstep_mom (n + 3)]; simp only [← mul_apply_eq_comp, ← pow_two, ← pow_succ']
  have hA5 : (A ^ 5) (m n) = m (n + 5) + (2 : ℝ) • A (meq (n + 4)) +
      (2 : ℝ) • (A ^ 2) (meq (n + 3)) + (2 : ℝ) • (A ^ 3) (meq (n + 2)) +
      (2 : ℝ) • (A ^ 4) (meq (n + 1)) + (2 : ℝ) • (A ^ 5) (meq n) := by
    rw [pow_succ' A 4, mul_apply_eq_comp, hA4, map_add, map_add, map_add, map_add, map_smul,
      map_smul, map_smul, map_smul, hstep_mom (n + 4)]
    simp only [← mul_apply_eq_comp, ← pow_two, ← pow_succ']
  have hAAinv : ∀ w, A (Ainv w) = w := fun w ↦ by
    rw [← mul_apply_eq_comp, d2q5MomTransitionOp_mul_inv, one_apply_eq_self]
  have hAk_inv : ∀ (k : ℕ) w, (A ^ (k + 1)) (Ainv w) = (A ^ k) w :=
    fun k w ↦ by rw [pow_succ, mul_apply_eq_comp, hAAinv]
  have hAk_inv2 : ∀ (k : ℕ) w, (A ^ (k + 2)) ((Ainv ^ 2) w) = (A ^ k) w := fun k w ↦ by
    rw [pow_two, mul_apply_eq_comp, show k + 2 = (k + 1) + 1 by ring, hAk_inv, hAk_inv]
  let L1 : Module.End ℝ (ℤ × ℤ → E) := (4 : ℝ) • d2q5Aa + 1
  let L2 : Module.End ℝ (ℤ × ℤ → E) := (4 : ℝ) • d2q5Aa + (4 : ℝ) • d2q5Ad + (2 : ℝ) • 1
  have hL1 : ∀ u : ℤ × ℤ → E, L1 u = (4 : ℝ) • d2q5Aa u + u := fun _ ↦ rfl
  have hL2 : ∀ u : ℤ × ℤ → E, L2 u = (4 : ℝ) • d2q5Aa u + (4 : ℝ) • d2q5Ad u + (2 : ℝ) • u :=
    fun _ ↦ rfl
  have hch_main := d2q5CayleyHamilton (m n) 0
  have hch_eq0 := d2q5CayleyHamilton (meq n) 0
  have hch_eq1 := d2q5CayleyHamilton (Ainv (meq (n + 1))) 0
  have hch_eq2 := d2q5CayleyHamilton ((Ainv ^ 2) (meq (n + 2))) 0
  rw [← hL1, ← hL2] at hch_main hch_eq0 hch_eq1 hch_eq2
  rw [hAk_inv 4, hAk_inv 3, hAk_inv 2, hAk_inv 1, pow_one, hAAinv] at hch_eq1
  rw [hAk_inv2 3, hAk_inv2 2, hAk_inv2 1, hAk_inv2 0, pow_zero, one_apply_eq_self, pow_one,
    show A ((Ainv ^ 2) (meq (n + 2))) = Ainv (meq (n + 2)) from by
      rw [pow_two, mul_apply_eq_comp, hAAinv]] at hch_eq2
  have he0 := eq_neg_of_add_eq_zero_left hch_eq0
  have he1 : (A ^ 4) (meq (n + 1)) 0 + L1 ((A ^ 3) (meq (n + 1)) 0) +
      L2 ((A ^ 2) (meq (n + 1)) 0 + A (meq (n + 1)) 0) =
      -(L1 (meq (n + 1) 0) + Ainv (meq (n + 1)) 0) :=
    eq_neg_of_add_eq_zero_left (by rw [← hch_eq1, map_add L1]; module)
  have he2 : (A ^ 3) (meq (n + 2)) 0 + L1 ((A ^ 2) (meq (n + 2)) 0) + L2 (A (meq (n + 2)) 0) =
      -(L2 (meq (n + 2) 0) + L1 (Ainv (meq (n + 2)) 0) + (Ainv ^ 2) (meq (n + 2)) 0) :=
    eq_neg_of_add_eq_zero_left (by rw [← hch_eq2, map_add L1, map_add L2]; module)
  rw [hA1, hA2, hA3, hA4, hA5] at hch_main
  simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul] at hch_main
  have hmain_exp : m (n + 5) 0 + L1 (m (n + 4) 0 + m (n + 1) 0) +
      L2 (m (n + 3) 0 + m (n + 2) 0) + m n 0 +
      (2 : ℝ) • (A (meq (n + 4)) 0 + ((A ^ 2) (meq (n + 3)) 0 + L1 (A (meq (n + 3)) 0)) -
        (L1 (Ainv (meq (n + 2)) 0) + (Ainv ^ 2) (meq (n + 2)) 0) -
        Ainv (meq (n + 1)) 0 - L2 (meq (n + 2) 0) - L1 (meq (n + 1) 0) - meq n 0) = 0 := by
    have hsplit : m (n + 5) 0 + L1 (m (n + 4) 0 + m (n + 1) 0) +
        L2 (m (n + 3) 0 + m (n + 2) 0) + m n 0 +
        (2 : ℝ) • (A (meq (n + 4)) 0 + ((A ^ 2) (meq (n + 3)) 0 + L1 (A (meq (n + 3)) 0)) +
          ((A ^ 3) (meq (n + 2)) 0 + L1 ((A ^ 2) (meq (n + 2)) 0) + L2 (A (meq (n + 2)) 0)) +
          ((A ^ 4) (meq (n + 1)) 0 + L1 ((A ^ 3) (meq (n + 1)) 0) +
            L2 ((A ^ 2) (meq (n + 1)) 0 + A (meq (n + 1)) 0)) +
          ((A ^ 5) (meq n) 0 + L1 ((A ^ 4) (meq n) 0 + A (meq n) 0) +
            L2 ((A ^ 3) (meq n) 0 + (A ^ 2) (meq n) 0))) = 0 := by
      rw [← hch_main, map_add L1, map_add L1, map_add L2, map_add L2, map_add L2]; module
    rw [he0, he1, he2] at hsplit; rw [← hsplit]; module
  have hrow_p := d2q5MomTransitionOp_sq_add_row0 (meq (n + 3))
  have hrow_m := d2q5MomTransitionInvOp_sq_add_row0 (meq (n + 2))
  have hrow_1 := d2q5MomTransitionOp_zero (meq (n + 4))
  have hrow_m1 := d2q5MomTransitionInvOp_zero (meq (n + 1))
  rw [← hL1] at hrow_p hrow_m
  change (A ^ 2) (meq (n + 3)) 0 + L1 (A (meq (n + 3)) 0) = _ at hrow_p
  change L1 (Ainv (meq (n + 2)) 0) + (Ainv ^ 2) (meq (n + 2)) 0 = _ at hrow_m
  change A (meq (n + 4)) 0 = _ at hrow_1; change Ainv (meq (n + 1)) 0 = _ at hrow_m1
  rw [hrow_p, hrow_m, hrow_1, hrow_m1] at hmain_exp
  have hmain_pt := congrFun hmain_exp (i, j)
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.zero_apply, hL1, hL2]
    at hmain_pt
  have hmeq0 : ∀ t, meq t 0 = uM t := fun _ ↦ rfl
  have hmeq1 : ∀ t, meq t 1 = fun p ↦ (a t)⁻¹ • f (uM t p) := fun _ ↦ rfl
  have hmeq2 : ∀ t, meq t 2 = fun p ↦ (a t)⁻¹ • g (uM t p) := fun _ ↦ rfl
  have hlin_op : ∀ (S : Module.End ℝ (ℤ × ℤ → E)) (u1 u2 : ℤ × ℤ → E),
      S (fun p ↦ u1 p - u2 p) = S u1 - S u2 := fun S u1 u2 ↦ map_sub S u1 u2
  simp only [hm0, hmeq0, hmeq1, hmeq2, map_add, Pi.add_apply] at hmain_pt
  rw [d2q5MultistepFDResidual_def]; simp only [hlin_op, Pi.sub_apply]
  exact d2q5MultistepFD_algebra (hmain := hmain_pt)
    (hd4 := d2q5Ax_eqMom_add_d2q5Ay_eqMom f g α (a (n + 4)) (uM (n + 4)) i j)
    (hd1 := d2q5Ax_eqMom_add_d2q5Ay_eqMom f g α (a (n + 1)) (uM (n + 1)) i j)
    (hd3 := d2q5Bx_eqMom_add_d2q5By_eqMom f g α (a (n + 3)) (uM (n + 3)) i j)
    (hd2 := d2q5Bx_eqMom_add_d2q5By_eqMom f g α (a (n + 2)) (uM (n + 2)) i j)

end MonolithicAndMultistep

/-! ### 3. Taylor Consistency with the 2D Hyperbolic Conservation Law -/

section TaylorConsistency

private lemma hasFDerivAt_tendsto_rescaled {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ × ℝ × ℝ → E} {Dφ : (ℝ × ℝ × ℝ) →L[ℝ] E} {t x y : ℝ}
    (hφ : HasFDerivAt φ Dφ (t, x, y)) {l : Filter ι} {dt dx w : ι → ℝ}
    (hw : Filter.Tendsto w l (nhds 0)) (hw_ne : ∀ᶠ s in l, w s ≠ 0)
    {C : ℝ} (hC : 0 ≤ C) (hdt_le : ∀ᶠ s in l, |dt s| ≤ C * |w s|)
    (hdx_le : ∀ᶠ s in l, |dx s| ≤ C * |w s|) (ct cx cy : ℝ) :
    Filter.Tendsto (fun s ↦ (w s)⁻¹ •
        (φ (t + ct * dt s, x + cx * dx s, y + cy * dx s) - φ (t, x, y)) -
        ((ct * (dt s / w s)) • Dφ (1, 0, 0) + (cx * (dx s / w s)) • Dφ (0, 1, 0) +
          (cy * (dx s / w s)) • Dφ (0, 0, 1)))
      l (nhds 0) := by
  let p : ι → ℝ × ℝ × ℝ := fun s ↦ (ct * dt s, cx * dx s, cy * dx s)
  let M : ℝ := (|ct| + |cx| + |cy|) * C + 1
  have hM : 0 < M := by positivity
  have hp_le : ∀ᶠ s in l, ‖p s‖ ≤ M * |w s| := (hdt_le.and hdx_le).mono fun s ⟨h1, h2⟩ ↦ by
    have hbd : ∀ a b : ℝ, |b| ≤ C * |w s| → |a| ≤ |ct| + |cx| + |cy| → |a * b| ≤ M * |w s| :=
      fun a b hb ha ↦ by
        rw [abs_mul]
        calc |a| * |b| ≤ |a| * (C * |w s|) := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
          _ = (|a| * C) * |w s| := (mul_assoc _ _ _).symm
          _ ≤ M * |w s| := mul_le_mul_of_nonneg_right
              ((mul_le_mul_of_nonneg_right ha hC).trans (le_add_of_nonneg_right zero_le_one))
              (abs_nonneg _)
    simpa only [p, Prod.norm_def, Real.norm_eq_abs] using
      max_le (hbd ct (dt s) h1 (by linarith [abs_nonneg cx, abs_nonneg cy]))
        (max_le (hbd cx (dx s) h2 (by linarith [abs_nonneg ct, abs_nonneg cy]))
          (hbd cy (dx s) h2 (by linarith [abs_nonneg ct, abs_nonneg cx])))
  have hp0 : Filter.Tendsto p l (nhds 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hp_le
      (by simpa only [abs_zero, mul_zero, Real.norm_eq_abs] using hw.norm.const_mul M))
  rw [Metric.tendsto_nhds]; intro ε hε
  have hδ : 0 < ε / (2 * M) := by positivity
  refine (hw_ne.and (hp_le.and
    (hp0.eventually ((hasFDerivAt_iff_isLittleO_nhds_zero.mp hφ).bound hδ)))).mono
    fun s ⟨hws, hps, hos⟩ ↦ ?_
  have hadd : (t, x, y) + p s = (t + ct * dt s, x + cx * dx s, y + cy * dx s) := rfl
  have hp_lin : p s =
      (ct * dt s) • (1, 0, 0) + (cx * dx s) • (0, 1, 0) + (cy * dx s) • (0, 0, 1) := by
    ext <;> simp [p]
  have hD : (w s)⁻¹ • Dφ (p s) = (ct * (dt s / w s)) • Dφ (1, 0, 0) +
      (cx * (dx s / w s)) • Dφ (0, 1, 0) + (cy * (dx s / w s)) • Dφ (0, 0, 1) := by
    rw [hp_lin, map_add, map_add, map_smul, map_smul, map_smul,
      smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    simp only [div_eq_mul_inv]; ring_nf
  have hrew : (w s)⁻¹ • (φ (t + ct * dt s, x + cx * dx s, y + cy * dx s) - φ (t, x, y)) -
      ((ct * (dt s / w s)) • Dφ (1, 0, 0) + (cx * (dx s / w s)) • Dφ (0, 1, 0) +
        (cy * (dx s / w s)) • Dφ (0, 0, 1)) =
      (w s)⁻¹ • (φ ((t, x, y) + p s) - φ (t, x, y) - Dφ (p s)) := by
    simp only [← hD, ← hadd, smul_sub]
  rw [dist_zero_right, hrew, norm_smul, Real.norm_eq_abs, abs_inv]
  have hwpos : 0 < |w s| := abs_pos.mpr hws
  have hle : |w s|⁻¹ * ‖φ ((t, x, y) + p s) - φ (t, x, y) - Dφ (p s)‖ ≤ ε / 2 := by
    calc |w s|⁻¹ * ‖φ ((t, x, y) + p s) - φ (t, x, y) - Dφ (p s)‖
        ≤ |w s|⁻¹ * (ε / (2 * M) * ‖p s‖) := mul_le_mul_of_nonneg_left hos (inv_nonneg.mpr hwpos.le)
      _ ≤ |w s|⁻¹ * (ε / (2 * M) * (M * |w s|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hps hδ.le) (inv_nonneg.mpr hwpos.le)
      _ = ε / 2 := by field_simp [hwpos.ne', hM.ne']
  linarith

private lemma hasFDerivAt_tendsto_timeDiff {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ × ℝ × ℝ → E} {Dφ : (ℝ × ℝ × ℝ) →L[ℝ] E} {t x y : ℝ}
    (hφ : HasFDerivAt φ Dφ (t, x, y)) {l : Filter ι} {dt dx : ι → ℝ}
    (hdt : Filter.Tendsto dt l (nhds 0)) (hdt_ne : ∀ᶠ s in l, dt s ≠ 0)
    {C : ℝ} (hdx_le : ∀ᶠ s in l, |dx s| ≤ C * |dt s|) (ct₁ ct₂ cx cy : ℝ) :
    Filter.Tendsto (fun s ↦ (dt s)⁻¹ •
        (φ (t + ct₁ * dt s, x + cx * dx s, y + cy * dx s) -
          φ (t + ct₂ * dt s, x + cx * dx s, y + cy * dx s)))
      l (nhds ((ct₁ - ct₂) • Dφ (1, 0, 0))) := by
  have hdt_le : ∀ᶠ s in l, |dt s| ≤ max C 1 * |dt s| :=
    Filter.Eventually.of_forall fun s ↦ le_mul_of_one_le_left (abs_nonneg _) (le_max_right C 1)
  have hdx_le' : ∀ᶠ s in l, |dx s| ≤ max C 1 * |dt s| :=
    hdx_le.mono fun s h ↦ h.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (abs_nonneg _))
  have hsub :=
    (hasFDerivAt_tendsto_rescaled hφ hdt hdt_ne (by positivity) hdt_le hdx_le' ct₁ cx cy).sub
    (hasFDerivAt_tendsto_rescaled hφ hdt hdt_ne (by positivity) hdt_le hdx_le' ct₂ cx cy)
  rw [sub_self] at hsub
  have hadd := hsub.add (tendsto_const_nhds (x := (ct₁ - ct₂) • Dφ (1, 0, 0)))
  rw [zero_add] at hadd
  refine hadd.congr' (hdt_ne.mono fun s hs ↦ ?_)
  simp only [div_self hs, mul_one]; module

private lemma hasFDerivAt_tendsto_spaceDiff {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ × ℝ × ℝ → E} {Dφ : (ℝ × ℝ × ℝ) →L[ℝ] E} {t x y : ℝ}
    (hφ : HasFDerivAt φ Dφ (t, x, y)) {l : Filter ι} {dt dx : ι → ℝ}
    (hdx : Filter.Tendsto dx l (nhds 0)) (hdx_ne : ∀ᶠ s in l, dx s ≠ 0)
    {C : ℝ} (hdt_le : ∀ᶠ s in l, |dt s| ≤ C * |dx s|) (ct cx₁ cy₁ cx₂ cy₂ : ℝ) :
    Filter.Tendsto (fun s ↦ (dx s)⁻¹ •
        (φ (t + ct * dt s, x + cx₁ * dx s, y + cy₁ * dx s) -
          φ (t + ct * dt s, x + cx₂ * dx s, y + cy₂ * dx s)))
      l (nhds ((cx₁ - cx₂) • Dφ (0, 1, 0) + (cy₁ - cy₂) • Dφ (0, 0, 1))) := by
  have hdx_le : ∀ᶠ s in l, |dx s| ≤ max C 1 * |dx s| :=
    Filter.Eventually.of_forall fun s ↦ le_mul_of_one_le_left (abs_nonneg _) (le_max_right C 1)
  have hdt_le' : ∀ᶠ s in l, |dt s| ≤ max C 1 * |dx s| :=
    hdt_le.mono fun s h ↦ h.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (abs_nonneg _))
  have hsub :=
    (hasFDerivAt_tendsto_rescaled hφ hdx hdx_ne (by positivity) hdt_le' hdx_le ct cx₁ cy₁).sub
    (hasFDerivAt_tendsto_rescaled hφ hdx hdx_ne (by positivity) hdt_le' hdx_le ct cx₂ cy₂)
  rw [sub_self] at hsub
  have hadd := hsub.add
    (tendsto_const_nhds (x := (cx₁ - cx₂) • Dφ (0, 1, 0) + (cy₁ - cy₂) • Dφ (0, 0, 1)))
  rw [zero_add] at hadd
  refine hadd.congr' (hdx_ne.mono fun s hs ↦ ?_)
  simp only [div_self hs, mul_one]; module

private lemma tendsto_d2q5MultistepFD_fluxCombine {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {dt : ι → ℝ} {v₁ v₂ v₃ v₄ : ι → E} {L : E}
    (h1 : Filter.Tendsto (fun s ↦ (dt s)⁻¹ • v₁ s) l (nhds L))
    (h2 : Filter.Tendsto (fun s ↦ (dt s)⁻¹ • v₂ s) l (nhds L))
    (h3 : Filter.Tendsto (fun s ↦ (dt s)⁻¹ • v₃ s) l (nhds L))
    (h4 : Filter.Tendsto (fun s ↦ (dt s)⁻¹ • v₄ s) l (nhds L)) :
    Filter.Tendsto (fun s ↦ (16 * dt s)⁻¹ •
        ((2 : ℝ) • (v₄ s + (3 : ℝ) • v₃ s + (3 : ℝ) • v₂ s + v₁ s))) l (nhds L) := by
  have htot := (((h4.add (h3.const_smul (3 : ℝ))).add
    (h2.const_smul (3 : ℝ))).add h1).const_smul (16⁻¹ * 2 : ℝ)
  rw [show (16⁻¹ * 2 : ℝ) • (L + (3 : ℝ) • L + (3 : ℝ) • L + L) = L by
      rw [show L + (3 : ℝ) • L + (3 : ℝ) • L + L = (8 : ℝ) • L by module, smul_smul]; norm_num]
    at htot
  refine htot.congr fun s ↦ ?_
  have h2s : ∀ x : E, (16⁻¹ * 2 : ℝ) • ((dt s)⁻¹ • x) = (16 * dt s)⁻¹ • (2 : ℝ) • x :=
    fun x ↦ by rw [smul_smul, smul_smul]; congr 1; ring
  have h3s : ∀ x : E, (16⁻¹ * 2 : ℝ) • ((3 : ℝ) • ((dt s)⁻¹ • x)) =
      (16 * dt s)⁻¹ • (2 : ℝ) • ((3 : ℝ) • x) :=
    fun x ↦ by simp only [smul_smul]; congr 1; ring
  simp only [smul_add, h2s, h3s]

private lemma tendsto_d2q5_fourPt_timeDiff {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ × ℝ × ℝ → E} {Du : (ℝ × ℝ × ℝ) →L[ℝ] E} {t x y : ℝ}
    (hu : HasFDerivAt u Du (t, x, y)) {l : Filter ι} {dt dx : ι → ℝ}
    (hdt : Filter.Tendsto dt l (nhds 0)) (hdt_ne : ∀ᶠ s in l, dt s ≠ 0)
    {c₂ : ℝ} (hdx_le : ∀ᶠ s in l, |dx s| ≤ c₂ * |dt s|) (k₁ k₂ : ℕ)
    (p₁ p₂ p₃ p₄ : ℤ × ℤ) :
    let ug : ι → ℕ → ℤ × ℤ → E :=
      fun s k p ↦ u (t + (k : ℝ) * dt s, x + (p.1 : ℝ) * dx s, y + (p.2 : ℝ) * dx s)
    Filter.Tendsto (fun s ↦ (dt s)⁻¹ • ((1 / 4 : ℝ) •
        ((ug s k₁ p₁ - ug s k₂ p₁) + (ug s k₁ p₂ - ug s k₂ p₂) +
          (ug s k₁ p₃ - ug s k₂ p₃) + (ug s k₁ p₄ - ug s k₂ p₄))))
      l (nhds (((k₁ : ℝ) - k₂) • Du (1, 0, 0))) := by
  intro ug
  have hpt : ∀ q : ℤ × ℤ, Filter.Tendsto
      (fun s ↦ (dt s)⁻¹ • (ug s k₁ q - ug s k₂ q)) l (nhds (((k₁ : ℝ) - k₂) • Du (1, 0, 0))) :=
    fun q ↦ hasFDerivAt_tendsto_timeDiff hu hdt hdt_ne hdx_le k₁ k₂ q.1 q.2
  have h4 := ((((hpt p₁).add (hpt p₂)).add (hpt p₃)).add (hpt p₄)).const_smul (1 / 4 : ℝ)
  rw [show (1 / 4 : ℝ) • ((((k₁ : ℝ) - k₂) • Du (1, 0, 0) + ((k₁ : ℝ) - k₂) • Du (1, 0, 0)) +
      ((k₁ : ℝ) - k₂) • Du (1, 0, 0) + ((k₁ : ℝ) - k₂) • Du (1, 0, 0)) =
      ((k₁ : ℝ) - k₂) • Du (1, 0, 0) by module] at h4
  refine h4.congr fun s ↦ ?_
  have hq : (dt s)⁻¹ * (1 / 4 : ℝ) = (1 / 4 : ℝ) * (dt s)⁻¹ := mul_comm _ _
  simp only [smul_add, smul_smul, hq]

private lemma tendsto_d2q5MultistepFD_time_and_damp {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ × ℝ × ℝ → E} {Du : (ℝ × ℝ × ℝ) →L[ℝ] E} {t x y : ℝ}
    (hu : HasFDerivAt u Du (t, x, y)) (α : ℝ) {l : Filter ι} {dt dx : ι → ℝ}
    (hdt : Filter.Tendsto dt l (nhds 0)) (hdt_ne : ∀ᶠ s in l, dt s ≠ 0)
    {c₂ : ℝ} (hdx_le : ∀ᶠ s in l, |dx s| ≤ c₂ * |dt s|) (n : ℕ) (i j : ℤ) :
    let ug : ι → ℕ → ℤ × ℤ → E :=
      fun s k p ↦ u (t + (k : ℝ) * dt s, x + (p.1 : ℝ) * dx s, y + (p.2 : ℝ) * dx s)
    Filter.Tendsto (fun s ↦ (16 * dt s)⁻¹ •
        ((ug s (n + 5) (i, j) +
            ((4 : ℝ) • d2q5Aa (fun p ↦ ug s (n + 4) p - ug s (n + 1) p) (i, j) -
              (ug s (n + 4) (i, j) - ug s (n + 1) (i, j))) +
            ((4 : ℝ) • d2q5Ad (fun p ↦ ug s (n + 3) p - ug s (n + 2) p) (i, j) -
              (4 : ℝ) • d2q5Aa (fun p ↦ ug s (n + 3) p - ug s (n + 2) p) (i, j) +
              (2 : ℝ) • (ug s (n + 3) (i, j) - ug s (n + 2) (i, j))) -
            ug s n (i, j)) +
          (2 * (1 - α)) •
            ((ug s (n + 4) (i, j) - ug s (n + 1) (i, j) -
                d2q5Aa (fun p ↦ ug s (n + 4) p - ug s (n + 1) p) (i, j)) +
              ((3 : ℝ) • d2q5Aa (fun p ↦ ug s (n + 3) p - ug s (n + 2) p) (i, j) -
                (2 : ℝ) • d2q5Ad (fun p ↦ ug s (n + 3) p - ug s (n + 2) p) (i, j) -
                (ug s (n + 3) (i, j) - ug s (n + 2) (i, j))))))
      l (nhds (Du (1, 0, 0))) := by
  intro ug
  have htd : ∀ (k₁ k₂ : ℕ), Filter.Tendsto (fun s ↦ (dt s)⁻¹ • (ug s k₁ (i, j) - ug s k₂ (i, j)))
      l (nhds (((k₁ : ℝ) - k₂) • Du (1, 0, 0))) := fun k₁ k₂ ↦
    hasFDerivAt_tendsto_timeDiff hu hdt hdt_ne hdx_le k₁ k₂ i j
  have hAa_t : ∀ k₁ k₂, Filter.Tendsto (fun s ↦ (dt s)⁻¹ •
      d2q5Aa (fun p ↦ ug s k₁ p - ug s k₂ p) (i, j)) l (nhds (((k₁ : ℝ) - k₂) • Du (1, 0, 0))) :=
    fun k₁ k₂ ↦ by
      simpa only [d2q5Aa_apply] using
        tendsto_d2q5_fourPt_timeDiff hu hdt hdt_ne hdx_le k₁ k₂
          (i + 1, j) (i - 1, j) (i, j + 1) (i, j - 1)
  have hAd_t : ∀ k₁ k₂, Filter.Tendsto (fun s ↦ (dt s)⁻¹ •
      d2q5Ad (fun p ↦ ug s k₁ p - ug s k₂ p) (i, j)) l (nhds (((k₁ : ℝ) - k₂) • Du (1, 0, 0))) :=
    fun k₁ k₂ ↦ by
      simpa only [d2q5Ad_apply] using
        tendsto_d2q5_fourPt_timeDiff hu hdt hdt_ne hdx_le k₁ k₂
          (i + 1, j + 1) (i - 1, j + 1) (i + 1, j - 1) (i - 1, j - 1)
  have hinv16 : ∀ s : ι, (16 * dt s)⁻¹ = (16⁻¹ : ℝ) * (dt s)⁻¹ := fun s ↦ by ring
  have htime : Filter.Tendsto (fun s ↦ (16 * dt s)⁻¹ •
      (ug s (n + 5) (i, j) +
        ((4 : ℝ) • d2q5Aa (fun p ↦ ug s (n + 4) p - ug s (n + 1) p) (i, j) -
          (ug s (n + 4) (i, j) - ug s (n + 1) (i, j))) +
        ((4 : ℝ) • d2q5Ad (fun p ↦ ug s (n + 3) p - ug s (n + 2) p) (i, j) -
          (4 : ℝ) • d2q5Aa (fun p ↦ ug s (n + 3) p - ug s (n + 2) p) (i, j) +
          (2 : ℝ) • (ug s (n + 3) (i, j) - ug s (n + 2) (i, j))) -
        ug s n (i, j))) l (nhds (Du (1, 0, 0))) := by
    have hsum := (((htd (n + 5) n).add (((hAa_t (n + 4) (n + 1)).const_smul (4 : ℝ)).sub
      (htd (n + 4) (n + 1)))).add ((((hAd_t (n + 3) (n + 2)).const_smul (4 : ℝ)).sub
      ((hAa_t (n + 3) (n + 2)).const_smul (4 : ℝ))).add
      ((htd (n + 3) (n + 2)).const_smul (2 : ℝ)))).const_smul (16⁻¹ : ℝ)
    rw [show (16⁻¹ : ℝ) • (((((n + 5 : ℕ) : ℝ) - n) • Du (1, 0, 0) +
          ((4 : ℝ) • (((n + 4 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) • Du (1, 0, 0) -
            (((n + 4 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) • Du (1, 0, 0))) +
          (((4 : ℝ) • (((n + 3 : ℕ) : ℝ) - ((n + 2 : ℕ) : ℝ)) • Du (1, 0, 0) -
            (4 : ℝ) • (((n + 3 : ℕ) : ℝ) - ((n + 2 : ℕ) : ℝ)) • Du (1, 0, 0)) +
            (2 : ℝ) • (((n + 3 : ℕ) : ℝ) - ((n + 2 : ℕ) : ℝ)) • Du (1, 0, 0))) =
        Du (1, 0, 0) by push_cast; module] at hsum
    refine hsum.congr fun s ↦ ?_; simp only [smul_add, smul_sub, smul_smul, hinv16 s]; module
  have hinv_d : ∀ s : ι, (16 * dt s)⁻¹ * (2 * (1 - α)) = 16⁻¹ * (2 * (1 - α)) * (dt s)⁻¹ :=
    fun s ↦ by ring
  have hdamp : Filter.Tendsto (fun s ↦ (16 * dt s)⁻¹ • ((2 * (1 - α)) •
      ((ug s (n + 4) (i, j) - ug s (n + 1) (i, j) -
          d2q5Aa (fun p ↦ ug s (n + 4) p - ug s (n + 1) p) (i, j)) +
        ((3 : ℝ) • d2q5Aa (fun p ↦ ug s (n + 3) p - ug s (n + 2) p) (i, j) -
          (2 : ℝ) • d2q5Ad (fun p ↦ ug s (n + 3) p - ug s (n + 2) p) (i, j) -
          (ug s (n + 3) (i, j) - ug s (n + 2) (i, j)))))) l (nhds (0 : E)) := by
    have h0 := (((htd (n + 4) (n + 1)).sub (hAa_t (n + 4) (n + 1))).add
      ((((hAa_t (n + 3) (n + 2)).const_smul (3 : ℝ)).sub
        ((hAd_t (n + 3) (n + 2)).const_smul (2 : ℝ))).sub
        (htd (n + 3) (n + 2)))).const_smul (16⁻¹ * (2 * (1 - α)))
    rw [show (16⁻¹ * (2 * (1 - α)) : ℝ) •
          (((((n + 4 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) • Du (1, 0, 0) -
              (((n + 4 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) • Du (1, 0, 0)) +
            ((3 : ℝ) • (((n + 3 : ℕ) : ℝ) - ((n + 2 : ℕ) : ℝ)) • Du (1, 0, 0) -
              (2 : ℝ) • (((n + 3 : ℕ) : ℝ) - ((n + 2 : ℕ) : ℝ)) • Du (1, 0, 0) -
              (((n + 3 : ℕ) : ℝ) - ((n + 2 : ℕ) : ℝ)) • Du (1, 0, 0))) = 0 by module] at h0
    refine h0.congr fun s ↦ ?_; simp only [smul_add, smul_sub, smul_smul, hinv_d s]; module
  simpa only [add_zero, smul_add] using htime.add hdamp

/-- **Taylor consistency of `\label{eq:multistep_FD}` with `\label{eq:hyperbolic_PDE}`**: for
`f, g` Fréchet differentiable at `u (t, x, y)` and `u` Fréchet differentiable at `(t, x, y)`,
under comparable mesh refinements `c₁ * |dt s| ≤ |dx s| ≤ c₂ * |dt s|` (`0 < c₁`) and asymptotic
CFL ratios `(dx s / dt s) / a s (n + k) → 1` (`k ∈ {1, 2, 3, 4}`), the residual divided by
`16 * dt` converges to `∂_t u + ∂_x f(u) + ∂_y g(u)` at `(t, x, y)`. -/
theorem tendsto_d2q5MultistepFDResidual_div_sixteen_dt {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → E} {Df Dg : E →L[ℝ] E} {u : ℝ × ℝ × ℝ → E}
    {Du : (ℝ × ℝ × ℝ) →L[ℝ] E} {t x y : ℝ}
    (hu : HasFDerivAt u Du (t, x, y))
    (hf : HasFDerivAt f Df (u (t, x, y)))
    (hg : HasFDerivAt g Dg (u (t, x, y)))
    (α : ℝ) {l : Filter ι} {dt dx : ι → ℝ} {a : ι → ℕ → ℝ}
    (hdt : Filter.Tendsto dt l (nhds 0)) (hdt_ne : ∀ᶠ s in l, dt s ≠ 0)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hdx_dt : ∀ᶠ s in l, c₁ * |dt s| ≤ |dx s| ∧ |dx s| ≤ c₂ * |dt s|)
    (n : ℕ) (i j : ℤ)
    (ha_lim : ∀ k ∈ ({1, 2, 3, 4} : Finset ℕ),
      Filter.Tendsto (fun s ↦ (dx s / dt s) / a s (n + k)) l (nhds 1)) :
    Filter.Tendsto
      (fun s ↦ (16 * dt s)⁻¹ •
        d2q5MultistepFDResidual f g α (a s)
          (fun k p ↦ u (t + (k : ℝ) * dt s, x + (p.1 : ℝ) * dx s, y + (p.2 : ℝ) * dx s))
          n i j)
      l (nhds (Du (1, 0, 0) + Df (Du (0, 1, 0)) + Dg (Du (0, 0, 1)))) := by
  let ug : ι → ℕ → ℤ × ℤ → E :=
    fun s k p ↦ u (t + (k : ℝ) * dt s, x + (p.1 : ℝ) * dx s, y + (p.2 : ℝ) * dx s)
  have hdx_le : ∀ᶠ s in l, |dx s| ≤ max c₂ 0 * |dt s| := hdx_dt.mono fun s ⟨_, h2⟩ ↦
    h2.trans (mul_le_mul_of_nonneg_right (le_max_left c₂ 0) (abs_nonneg _))
  have hdt_le : ∀ᶠ s in l, |dt s| ≤ c₁⁻¹ * |dx s| := hdx_dt.mono fun s ⟨h1, _⟩ ↦ by
    rw [← mul_le_mul_iff_right₀ hc₁]
    calc c₁ * |dt s| ≤ |dx s| := h1
      _ = c₁ * (c₁⁻¹ * |dx s|) := by field_simp [hc₁.ne']
  have hdx : Filter.Tendsto dx l (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hdx_le
      (by simpa only [abs_zero, mul_zero, Real.norm_eq_abs] using hdt.norm.const_mul (max c₂ 0)))
  have hdx_ne : ∀ᶠ s in l, dx s ≠ 0 := (hdt_ne.and hdx_dt).mono fun s ⟨hdt0, h1, _⟩ ↦
    abs_pos.mp (lt_of_lt_of_le (mul_pos hc₁ (abs_pos.mpr hdt0)) h1)
  have ha_ne : ∀ k ∈ ({1, 2, 3, 4} : Finset ℕ), ∀ᶠ s in l, a s (n + k) ≠ 0 := fun k hk ↦
    ((ha_lim k hk).eventually_ne one_ne_zero).mono fun s hne ha0 ↦ hne (by simp [ha0])
  have hfu : HasFDerivAt (fun p ↦ f (u p)) (Df.comp Du) (t, x, y) := hf.comp (t, x, y) hu
  have hgu : HasFDerivAt (fun p ↦ g (u p)) (Dg.comp Du) (t, x, y) := hg.comp (t, x, y) hu
  have htdamp := tendsto_d2q5MultistepFD_time_and_damp hu α hdt hdt_ne hdx_le n i j
  have hflux_aux : ∀ {φ : E → E} {Dφ : (ℝ × ℝ × ℝ) →L[ℝ] E}
      (hφu : HasFDerivAt (fun p ↦ φ (u p)) Dφ (t, x, y)) {v : ℝ × ℝ × ℝ} {L : E}
      (hL : Dφ v = L) {k : ℕ} (hk : k ∈ ({1, 2, 3, 4} : Finset ℕ)) {p₁ p₂ : ℤ × ℤ}
      (hp : (p₁.1 : ℝ) - p₂.1 = 2 * v.2.1 ∧ (p₁.2 : ℝ) - p₂.2 = 2 * v.2.2 ∧ v.1 = 0),
      Filter.Tendsto (fun s ↦ (dt s)⁻¹ • ((1 / 2 : ℝ) •
          ((a s (n + k))⁻¹ • φ (ug s (n + k) p₁) - (a s (n + k))⁻¹ • φ (ug s (n + k) p₂))))
        l (nhds L) := by
    intro φ Dφ hφu v L hL k hk p₁ p₂ ⟨hp1, hp2, hv0⟩
    have hsp : Filter.Tendsto (fun s ↦ (dx s)⁻¹ •
        (φ (ug s (n + k) p₁) - φ (ug s (n + k) p₂))) l (nhds ((2 : ℝ) • L)) := by
      have hsd := hasFDerivAt_tendsto_spaceDiff hφu hdx hdx_ne hdt_le (n + k)
        p₁.1 p₁.2 p₂.1 p₂.2
      rw [hp1, hp2, show (2 * v.2.1) • Dφ (0, 1, 0) + (2 * v.2.2) • Dφ (0, 0, 1) =
          (2 : ℝ) • Dφ (0, v.2.1, v.2.2) by
        rw [show (0, v.2.1, v.2.2) =
            v.2.1 • ((0, 1, 0) : ℝ × ℝ × ℝ) + v.2.2 • ((0, 0, 1) : ℝ × ℝ × ℝ) from by ext <;> simp]
        rw [map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul],
        show (0, v.2.1, v.2.2) = v from by ext <;> simp [hv0], hL] at hsd
      simpa only [ug, Nat.cast_add] using hsd
    have hmul := ((ha_lim k hk).smul hsp).const_smul (2⁻¹ : ℝ)
    rw [show (2⁻¹ : ℝ) • ((1 : ℝ) • (2 : ℝ) • L) = L by module] at hmul
    refine hmul.congr' ((hdx_ne.and (hdt_ne.and (ha_ne k hk))).mono fun s ⟨hxs, hts, has⟩ ↦ ?_)
    have hc : 2⁻¹ * (dx s / dt s / a s (n + k) * (dx s)⁻¹) =
        (dt s)⁻¹ * (1 / 2 * (a s (n + k))⁻¹) := by field_simp [hxs, hts, has]
    simp only [smul_sub, smul_smul, hc]
  have hfluxX_pt : ∀ k ∈ ({1, 2, 3, 4} : Finset ℕ), ∀ py : ℤ, Filter.Tendsto (fun s ↦
      (dt s)⁻¹ • d2q5Dx (fun p ↦ (a s (n + k))⁻¹ • f (ug s (n + k) p)) (i, py))
      l (nhds (Df (Du (0, 1, 0)))) := fun k hk py ↦ by
    simpa only [d2q5Dx_apply] using
      hflux_aux hfu (ContinuousLinearMap.comp_apply Df Du (0, 1, 0)) hk
        ⟨by push_cast; ring, by push_cast; ring, rfl⟩
  have hfluxY_pt : ∀ k ∈ ({1, 2, 3, 4} : Finset ℕ), ∀ px : ℤ, Filter.Tendsto (fun s ↦
      (dt s)⁻¹ • d2q5Dy (fun p ↦ (a s (n + k))⁻¹ • g (ug s (n + k) p)) (px, j))
      l (nhds (Dg (Du (0, 0, 1)))) := fun k hk px ↦ by
    simpa only [d2q5Dy_apply] using
      hflux_aux hgu (ContinuousLinearMap.comp_apply Dg Du (0, 0, 1)) hk
        ⟨by push_cast; ring, by push_cast; ring, rfl⟩
  have havg3 : ∀ {v₁ v₂ v₃ : ι → E} {L : E},
      Filter.Tendsto (fun s ↦ (dt s)⁻¹ • v₁ s) l (nhds L) →
      Filter.Tendsto (fun s ↦ (dt s)⁻¹ • v₂ s) l (nhds L) →
      Filter.Tendsto (fun s ↦ (dt s)⁻¹ • v₃ s) l (nhds L) →
      Filter.Tendsto (fun s ↦ (dt s)⁻¹ • ((1 / 3 : ℝ) • (v₁ s + v₂ s + v₃ s))) l (nhds L) := by
    intro v₁ v₂ v₃ L h1 h2 h3
    have hlim := ((h1.add h2).add h3).const_smul (1 / 3 : ℝ)
    rw [show (1 / 3 : ℝ) • (L + L + L) = L by module] at hlim
    refine hlim.congr fun s ↦ ?_; simp only [smul_add, smul_comm (1 / 3 : ℝ) (dt s)⁻¹]
  have hxb : ∀ k ∈ ({2, 3} : Finset ℕ), Filter.Tendsto (fun s ↦ (dt s)⁻¹ •
      d2q5DxBar (fun p ↦ (a s (n + k))⁻¹ • f (ug s (n + k) p)) (i, j))
      l (nhds (Df (Du (0, 1, 0)))) := fun k hk ↦ by
    have hk4 : k ∈ ({1, 2, 3, 4} : Finset ℕ) := by fin_cases hk <;> simp
    simpa only [d2q5DxBar_apply] using
      havg3 (hfluxX_pt k hk4 (j - 1)) (hfluxX_pt k hk4 j) (hfluxX_pt k hk4 (j + 1))
  have hyb : ∀ k ∈ ({2, 3} : Finset ℕ), Filter.Tendsto (fun s ↦ (dt s)⁻¹ •
      d2q5DyBar (fun p ↦ (a s (n + k))⁻¹ • g (ug s (n + k) p)) (i, j))
      l (nhds (Dg (Du (0, 0, 1)))) := fun k hk ↦ by
    have hk4 : k ∈ ({1, 2, 3, 4} : Finset ℕ) := by fin_cases hk <;> simp
    simpa only [d2q5DyBar_apply] using
      havg3 (hfluxY_pt k hk4 (i - 1)) (hfluxY_pt k hk4 i) (hfluxY_pt k hk4 (i + 1))
  have hfluxX := tendsto_d2q5MultistepFD_fluxCombine
    (hfluxX_pt 1 (by simp) j) (hxb 2 (by simp)) (hxb 3 (by simp)) (hfluxX_pt 4 (by simp) j)
  have hfluxY := tendsto_d2q5MultistepFD_fluxCombine
    (hfluxY_pt 1 (by simp) i) (hyb 2 (by simp)) (hyb 3 (by simp)) (hfluxY_pt 4 (by simp) i)
  refine ((htdamp.add hfluxX).add hfluxY).congr fun s ↦ ?_
  rw [d2q5MultistepFDResidual_def]; simp only [ug, smul_add]; module

/-- **Exact-streaming specialization of Taylor consistency**: with constant kinetic speed `a₀ ≠ 0`
and exact streaming `dx = a₀ * dt`, `(16 * dt)⁻¹ • d2q5MultistepFDResidual` converges to
`∂_t u + ∂_x f(u) + ∂_y g(u)` as `dt → 0` (`dt ≠ 0`). -/
theorem tendsto_d2q5MultistepFDResidual_exactStreaming {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → E} {Df Dg : E →L[ℝ] E} {u : ℝ × ℝ × ℝ → E}
    {Du : (ℝ × ℝ × ℝ) →L[ℝ] E} {t x y : ℝ}
    (hu : HasFDerivAt u Du (t, x, y)) (hf : HasFDerivAt f Df (u (t, x, y)))
    (hg : HasFDerivAt g Dg (u (t, x, y))) (α : ℝ) {a₀ : ℝ} (ha₀ : a₀ ≠ 0) (n : ℕ) (i j : ℤ) :
    Filter.Tendsto
      (fun dt : ℝ ↦ (16 * dt)⁻¹ •
        d2q5MultistepFDResidual f g α (fun _ ↦ a₀)
          (fun k p ↦ u (t + (k : ℝ) * dt, x + (p.1 : ℝ) * (a₀ * dt), y + (p.2 : ℝ) * (a₀ * dt)))
          n i j)
      (nhdsWithin 0 {0}ᶜ) (nhds (Du (1, 0, 0) + Df (Du (0, 1, 0)) + Dg (Du (0, 0, 1)))) := by
  refine tendsto_d2q5MultistepFDResidual_div_sixteen_dt hu hf hg α (c₂ := |a₀|)
    (tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id) self_mem_nhdsWithin
    (abs_pos.mpr ha₀) (Filter.Eventually.of_forall fun dt ↦ ?_) n i j fun k _ ↦ ?_
  · rw [abs_mul]; exact ⟨le_rfl, le_rfl⟩
  · refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun dt hdt ↦ ?_)
    have hdt0 : dt ≠ 0 := hdt; dsimp; field_simp [ha₀, hdt0]

end TaylorConsistency

/-! ### 4. Source-Errata Counterexample Witnesses -/

section ErrataWitnesses

/-- **Diagonal-average typo counterexample**: replacing `d2q5Ad` with the literal typo
`d2q5AdPaperTypo` falsifies `d2q5CayleyHamilton`. -/
theorem not_d2q5CayleyHamilton_of_paperAd :
    ∃ (m : Fin 5 → ℤ × ℤ → ℝ) (k : Fin 5),
      (d2q5MomTransitionOp ^ 5) m k (0, 0) +
        ((4 : ℝ) • d2q5Aa ((d2q5MomTransitionOp ^ 4) m k + d2q5MomTransitionOp m k) (0, 0) +
          ((d2q5MomTransitionOp ^ 4) m k + d2q5MomTransitionOp m k) (0, 0)) +
        ((4 : ℝ) • d2q5Aa ((d2q5MomTransitionOp ^ 3) m k + (d2q5MomTransitionOp ^ 2) m k) (0, 0) +
          (4 : ℝ) • d2q5AdPaperTypo
            ((d2q5MomTransitionOp ^ 3) m k + (d2q5MomTransitionOp ^ 2) m k) (0, 0) +
          (2 : ℝ) • ((d2q5MomTransitionOp ^ 3) m k + (d2q5MomTransitionOp ^ 2) m k) (0, 0)) +
        m k (0, 0) ≠ 0 := by
  let d : ℤ × ℤ → ℝ := fun p ↦ if p = (-1, -1) then 1 else 0
  let m : Fin 5 → ℤ × ℤ → ℝ := ![d, d, 0, d, 0]
  refine ⟨m, 0, ?_⟩
  have hch := congrFun (d2q5CayleyHamilton m 0) (0, 0)
  rw [Pi.zero_apply] at hch
  have hm_inv : d2q5MomInvApply m = ![d, 0, 0, 0, 0] := by
    ext l p; rw [d2q5MomInvApply_pt]; fin_cases l <;> simp [m]; ring
  have hpow2 : (d2q5MomTransitionOp ^ 2) m 0 (1, -1) = 1 ∧
      (d2q5MomTransitionOp ^ 2) m 0 (-1, 1) = 0 := by
    rw [d2q5MomTransitionOp_pow_eq_conj (E := ℝ) 2 m, hm_inv]
    simp [pow_two, mul_apply_eq_comp, d2q5StreamEnd, d]
  have hpow3 : (d2q5MomTransitionOp ^ 3) m 0 (1, -1) = 0 ∧
      (d2q5MomTransitionOp ^ 3) m 0 (-1, 1) = 0 := by
    rw [d2q5MomTransitionOp_pow_eq_conj (E := ℝ) 3 m, hm_inv]
    simp [pow_succ, mul_apply_eq_comp, d2q5StreamEnd, d]
  have hdiff : ((4 : ℝ) • d2q5AdPaperTypo ((d2q5MomTransitionOp ^ 3) m 0 +
      (d2q5MomTransitionOp ^ 2) m 0) (0, 0) -
      (4 : ℝ) • d2q5Ad ((d2q5MomTransitionOp ^ 3) m 0 + (d2q5MomTransitionOp ^ 2) m 0) (0, 0)) =
      -1 := by
    simp only [d2q5AdPaperTypo_apply, d2q5Ad_apply, smul_eq_mul, Pi.add_apply]
    norm_num; rw [hpow2.1, hpow2.2, hpow3.1, hpow3.2]; ring
  intro heq
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hch hdiff heq
  linarith [hch, hdiff, heq]

private def paperAdWitnessDist : ℕ → Fin 5 → ℤ × ℤ → ℝ
  | 0 => fun k p ↦ if k = 0 ∧ p = (-1, -1) then 1 else 0
  | n + 1 => fun k ⟨i, j⟩ ↦ d2q5SecondOrderStep 0 0 1 1 (paperAdWitnessDist n) k i j

private lemma paperAdWitnessDist_succ (n : ℕ) (k : Fin 5) (i j : ℤ) :
    paperAdWitnessDist (n + 1) k (i, j) =
      d2q5SecondOrderStep 0 0 1 1 (paperAdWitnessDist n) k i j := rfl

private lemma paperAdWitnessDist_eq_zero_j : ∀ (n : ℕ) (k : Fin 5) (i j : ℤ),
    (k = 1 ∨ k = 2 ∨ k = 3 ∨ j ≠ -1) → paperAdWitnessDist n k (i, j) = 0 := by
  intro n; induction n with
  | zero =>
    intro k i j hk; simp only [paperAdWitnessDist, ite_eq_right_iff, and_imp, Prod.mk.injEq]
    intro hk0 _ hj; rcases hk with rfl | rfl | rfl | hne <;> simp_all
  | succ n ih =>
    intro k i j hk; simp only [paperAdWitnessDist, d2q5SecondOrderStep_def]
    rcases hk with rfl | rfl | rfl | hne
    · simp [ih 1 (i + 1) j (Or.inl rfl)]
    · simp [ih 2 i (j - 1) (Or.inr (Or.inl rfl))]
    · simp [ih 3 i (j + 1) (Or.inr (Or.inr (Or.inl rfl)))]
    · fin_cases k
      · simp [ih 0 (i - 1) j (Or.inr (Or.inr (Or.inr hne)))]
      · simp [ih 1 (i + 1) j (Or.inl rfl)]
      · simp [ih 2 i (j - 1) (Or.inr (Or.inl rfl))]
      · simp [ih 3 i (j + 1) (Or.inr (Or.inr (Or.inl rfl)))]
      · simp only [d2q5MacroOfDist_def, Fin.sum_univ_five]
        simp [ih 0 i j (Or.inr (Or.inr (Or.inr hne))), ih 1 i j (Or.inl rfl),
          ih 2 i j (Or.inr (Or.inl rfl)), ih 3 i j (Or.inr (Or.inr (Or.inl rfl))),
          ih 4 i j (Or.inr (Or.inr (Or.inr hne)))]

private lemma paperAdWitnessDist_zero_row : ∀ (n : ℕ) (i : ℤ),
    paperAdWitnessDist n 0 (i, -1) = if i = (n : ℤ) - 1 then (-1 : ℝ) ^ n else 0 := by
  intro n; induction n with
  | zero => intro i; simp [paperAdWitnessDist]
  | succ n ih =>
    intro i; simp only [paperAdWitnessDist, d2q5SecondOrderStep_zero, d2q5Maxwellian_zero, sub_self,
      zero_smul, zero_div, ih (i - 1)]
    split_ifs with h1 h2 <;> simp_all [pow_succ]

/-- **Multi-step FD typo counterexample**: replacing `d2q5Ad` with `d2q5AdPaperTypo` falsifies
`\label{eq:multistep_FD}` on an explicit second-order D2Q5 trajectory (`α = 1`, `a = 1`,
`f = g = 0`). -/
theorem not_d2q5MultistepFDResidual_eq_zero_of_paperAd :
    ∃ (uDist : ℕ → Fin 5 → ℤ × ℤ → ℝ),
      (∀ (n : ℕ) (k : Fin 5) (i j : ℤ),
        uDist (n + 1) k (i, j) = d2q5SecondOrderStep 0 0 1 1 (uDist n) k i j) ∧
      let u := fun n p ↦ d2q5MacroOfDist (uDist n) p
      let u41 : ℤ × ℤ → ℝ := fun p ↦ u 4 p - u 1 p
      let u32 : ℤ × ℤ → ℝ := fun p ↦ u 3 p - u 2 p
      (u 5 (0, 0) + ((4 : ℝ) • d2q5Aa u41 (0, 0) - u41 (0, 0)) +
          ((4 : ℝ) • d2q5AdPaperTypo u32 (0, 0) - (4 : ℝ) • d2q5Aa u32 (0, 0) +
            (2 : ℝ) • u32 (0, 0)) - u 0 (0, 0)) +
        (2 : ℝ) •
          (d2q5Dx (fun _ ↦ (0 : ℝ)) (0, 0) + (3 : ℝ) • d2q5DxBar (fun _ ↦ (0 : ℝ)) (0, 0) +
            (3 : ℝ) • d2q5DxBar (fun _ ↦ (0 : ℝ)) (0, 0) + d2q5Dx (fun _ ↦ (0 : ℝ)) (0, 0)) +
        (2 : ℝ) •
          (d2q5Dy (fun _ ↦ (0 : ℝ)) (0, 0) + (3 : ℝ) • d2q5DyBar (fun _ ↦ (0 : ℝ)) (0, 0) +
            (3 : ℝ) • d2q5DyBar (fun _ ↦ (0 : ℝ)) (0, 0) + d2q5Dy (fun _ ↦ (0 : ℝ)) (0, 0)) +
        (2 * (1 - (1 : ℝ))) •
          ((u41 (0, 0) - d2q5Aa u41 (0, 0)) +
            ((3 : ℝ) • d2q5Aa u32 (0, 0) - (2 : ℝ) • d2q5AdPaperTypo u32 (0, 0) -
              u32 (0, 0))) ≠ 0 := by
  refine ⟨paperAdWitnessDist, fun _ _ _ _ ↦ rfl, ?_⟩
  have htrue := d2q5SecondOrder_multistep_fd (0 : ℝ → ℝ) 0 1 (fun _ ↦ 1) (fun _ ↦ one_ne_zero)
    paperAdWitnessDist (fun _ _ _ _ ↦ rfl) 0 0 0
  rw [d2q5MultistepFDResidual_def] at htrue
  have hu_off : ∀ n, d2q5MacroOfDist (paperAdWitnessDist n) (-1, 1) = 0 := fun n ↦ by
    rw [d2q5MacroOfDist_def, Fin.sum_univ_five]
    simp [paperAdWitnessDist_eq_zero_j n _ (-1) 1 (Or.inr (Or.inr (Or.inr (by norm_num))))]
  have hf0 : ∀ t : ℕ, paperAdWitnessDist t 0 (1, -1) = if t = 2 then 1 else 0 := fun t ↦ by
    rw [paperAdWitnessDist_zero_row]
    have ht : (1 : ℤ) = (t : ℤ) - 1 ↔ t = 2 := by omega
    simp only [ht]
    split_ifs with ht2
    · subst ht2; norm_num
    · rfl
  have h123 : ∀ t (k : Fin 5), k = 1 ∨ k = 2 ∨ k = 3 → paperAdWitnessDist t k (1, -1) = 0 :=
    fun t k hk ↦ paperAdWitnessDist_eq_zero_j t k 1 (-1) (by tauto)
  have hmacro : ∀ t, d2q5MacroOfDist (paperAdWitnessDist t) (1, -1) =
      paperAdWitnessDist t 0 (1, -1) + paperAdWitnessDist t 4 (1, -1) := fun t ↦ by
    rw [d2q5MacroOfDist_def, Fin.sum_univ_five]
    simp [h123 t 1 (Or.inl rfl), h123 t 2 (Or.inr (Or.inl rfl)),
      h123 t 3 (Or.inr (Or.inr rfl))]
  have h40 : paperAdWitnessDist 0 4 (1, -1) = 0 := by simp [paperAdWitnessDist]
  have hu0 : d2q5MacroOfDist (paperAdWitnessDist 0) (1, -1) = 0 := by
    rw [hmacro, hf0, h40]; norm_num
  have h41 : paperAdWitnessDist 1 4 (1, -1) = 0 := by
    rw [paperAdWitnessDist_succ, d2q5SecondOrderStep_four, d2q5Maxwellian_four, hu0, h40]; norm_num
  have hu1 : d2q5MacroOfDist (paperAdWitnessDist 1) (1, -1) = 0 := by
    rw [hmacro, hf0, h41]; norm_num
  have h42 : paperAdWitnessDist 2 4 (1, -1) = 0 := by
    rw [paperAdWitnessDist_succ, d2q5SecondOrderStep_four, d2q5Maxwellian_four, hu1, h41]; norm_num
  have hu2 : d2q5MacroOfDist (paperAdWitnessDist 2) (1, -1) = 1 := by
    rw [hmacro, hf0, h42]; norm_num
  have h43 : paperAdWitnessDist 3 4 (1, -1) = 2 := by
    rw [paperAdWitnessDist_succ, d2q5SecondOrderStep_four, d2q5Maxwellian_four, hu2, h42]; norm_num
  have hu3 : d2q5MacroOfDist (paperAdWitnessDist 3) (1, -1) = 2 := by
    rw [hmacro, hf0, h43]; norm_num
  simp only [Pi.zero_apply, inv_one, d2q5Dx_apply, d2q5Dy_apply, d2q5DxBar_apply,
    d2q5DyBar_apply, sub_self, smul_zero, add_zero, mul_zero, zero_smul] at htrue ⊢
  have hdiff : ((4 : ℝ) • d2q5AdPaperTypo (fun p ↦ d2q5MacroOfDist (paperAdWitnessDist 3) p -
      d2q5MacroOfDist (paperAdWitnessDist 2) p) (0, 0) -
      (4 : ℝ) • d2q5Ad (fun p ↦ d2q5MacroOfDist (paperAdWitnessDist 3) p -
      d2q5MacroOfDist (paperAdWitnessDist 2) p) (0, 0)) = -1 := by
    simp only [d2q5AdPaperTypo_apply, d2q5Ad_apply, smul_eq_mul]
    norm_num; rw [hu_off 3, hu_off 2, hu2, hu3]; ring
  linarith [htrue, hdiff]

/-- **Row-projection column-5 discrepancy witness**: `d2q5Bx ≠ d2q5By`, so column 5 of
`r₁ [A² + (4 A_a + 1) A]` cannot equal `d2q5Bx` in general (even though
`d2q5Bx + d2q5By = 2 (3 A_a - 2 A_d - 1)` restores `\label{eq:multistep_FD}` whenever
`m^{eq}_3 = m^{eq}_4`). -/
theorem d2q5Bx_ne_d2q5By_witness :
    d2q5Bx (E := ℝ) ≠ d2q5By ∧
      ∃ (u : ℤ × ℤ → ℝ) (m : Fin 5 → ℤ × ℤ → ℝ),
        d2q5Bx u (0, 0) = 1 / 2 ∧ d2q5By u (0, 0) = 1 ∧
        ((d2q5MomTransitionOp ^ 2) m 0 +
            ((4 : ℝ) • d2q5Aa (d2q5MomTransitionOp m 0) + d2q5MomTransitionOp m 0)) (0, 0) ≠
          (-((4 : ℝ) • d2q5Aa (m 0)) + (3 : ℝ) • d2q5DxBar (m 1) +
            (3 : ℝ) • d2q5DyBar (m 2) + d2q5Bx (m 3) + d2q5Bx (m 4)) (0, 0) := by
  let u : ℤ × ℤ → ℝ := fun p ↦ if p = (1, 0) then 1 else 0
  let m : Fin 5 → ℤ × ℤ → ℝ := ![0, 0, 0, 0, u]
  have hbx : d2q5Bx u (0, 0) = 1 / 2 := by
    simp only [d2q5Bx_apply, d2q5Aa_apply, d2q5Ad_apply, d2q5Ax_apply, smul_eq_mul, u]; norm_num
  have hby : d2q5By u (0, 0) = 1 := by
    simp only [d2q5By_apply, d2q5Aa_apply, d2q5Ad_apply, d2q5Ay_apply, smul_eq_mul, u]; norm_num
  have hne : d2q5Bx (E := ℝ) ≠ d2q5By := by
    intro h
    have heq := congrFun (LinearMap.congr_fun h u) (0, 0)
    linarith [hbx, hby, heq]
  refine ⟨hne, u, m, hbx, hby, ?_⟩
  have hrow := congrFun (d2q5MomTransitionOp_sq_add_row0 m) (0, 0)
  simp only [m, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    map_zero, Pi.add_apply, Pi.zero_apply, smul_zero, neg_zero, zero_add] at hrow
  simp only [m, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    map_zero, Pi.add_apply, Pi.zero_apply, smul_zero, neg_zero, zero_add]
  rw [hrow, hbx, hby]; norm_num

end ErrataWitnesses

end Papers.arxiv_2411_15001.VectorialLBM
