module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sunghyun Kim, Zhichen Liu, and Richard A. Klemm,
"An advance in the arithmetic of the Lie groups as an alternative to the forms of the
Campbell-Baker-Hausdorff-Dynkin theorem", arXiv:2401.15732 (v1), https://arxiv.org/abs/2401.15732,
published in Physica Scripta vol. 99, 08219 (2024), https://doi.org/10.1088/1402-4896/ad5e11.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2401_15732.MainTheorem

/-!
# The Twelve Product Transformation Forms of $\mathrm{e}^{a X + b Y + c Z}$

This module formalizes Section IV ("Discussion", Eqs. (36)–(41), Table II `\label{Table2}`, and
Table III `\label{Table3}`) from Kim, Liu, and Klemm, *An advance in the arithmetic of the Lie
groups as an alternative to the forms of the Campbell-Baker-Hausdorff-Dynkin theorem*
(`arXiv:2401.15732v1` / *Physica Scripta* 99, 08219 (2024)), together with abstract disproofs of
the printed `-p_2` subscript typo in Table III, Rows 1 and 2 (`main.tex` lines 470 and 478).

## Main declarations

* `Papers.arxiv_2401_15732.paramR`, `paramP1`–`paramP6`, `paramQ1`–`paramQ6`, and
  `paramQ1'`–`paramQ6'`: the radius parameter $r = \sqrt{a^2 + b^2 + c^2}$ and all eighteen angle
  parameters $p_i, q_i, q'_i$ ($i = 1, \dots, 6$) from Section IV, Eqs. (36)–(41), Table II, and
  Table III.
* `Papers.arxiv_2401_15732.IsCyclicLieTriple.exp_linearComb3_table2_row1` through
  `exp_linearComb3_table2_row4`, together with their unconditional existential counterparts: all
  four $Z$-first factorizations of $\mathrm{e}^{a X + b Y + c Z}$ (Table II `\label{Table2}`).
* `Papers.arxiv_2401_15732.IsCyclicLieTriple.exp_linearComb3_table3_row1` through
  `exp_linearComb3_table3_row8`, together with their unconditional existential counterparts: all
  eight $X$-first and $Y$-first factorizations obtained by cyclic permutation of $(X, Y, Z)$ and
  $(a, b, c)$ (Table III `\label{Table3}`).
* `Papers.arxiv_2401_15732.IsCyclicLieTriple.twelve_forms_exp_linearComb3_arctan` and
  `twelve_forms_exp_linearComb3_exists`: joint 12-ordering factorization theorems combining all
  four rows of Table II and all eight rows of Table III.
* `Papers.arxiv_2401_15732.IsCyclicLieTriple.table3_row1_printed_p2_ne_exp` and
  `table3_row2_printed_p2_ne_exp`: formal disproofs of the printed rightmost factor
  $\mathrm{e}^{-p_2 X}$ in Table III Rows 1 and 2 (`main.tex` lines 470 and 478), confirming that
  $\mathrm{e}^{-p_3 X}$ is required.

## Source correspondence

* Section IV, Eqs. (36)–(37), lines 385–390 ->
  `paramQ1'`, `IsCyclicLieTriple.expTransform_table2_row2`,
  `IsCyclicLieTriple.exp_linearComb3_table2_row2`,
  `IsCyclicLieTriple.exists_exp_linearComb3_eq_conj_Z_Y_Z_sqrt`.
* Section IV, Eqs. (38)–(39), lines 392–399 ->
  `paramP2`, `paramQ2`, `IsCyclicLieTriple.expTransform_Z_linearComb3_arctan_Y`,
  `IsCyclicLieTriple.expTransform_table2_row3`,
  `IsCyclicLieTriple.exp_linearComb3_table2_row3`,
  `IsCyclicLieTriple.exists_exp_linearComb3_eq_conj_Z_X_Y_sqrt`.
* Section IV, Eqs. (40)–(41), lines 401–406 ->
  `paramQ2'`, `IsCyclicLieTriple.expTransform_table2_row4`,
  `IsCyclicLieTriple.exp_linearComb3_table2_row4`,
  `IsCyclicLieTriple.exists_exp_linearComb3_eq_conj_Z_X_Z_sqrt`.
* Section IV, Table II, lines 409–450 ->
  `IsCyclicLieTriple.exp_linearComb3_table2_row1` through `exp_linearComb3_table2_row4`.
* Section IV, Table III, lines 452–529 ->
  `paramP3`–`paramQ6'`, `IsCyclicLieTriple.exp_linearComb3_table3_row1` through
  `exp_linearComb3_table3_row8`, `IsCyclicLieTriple.twelve_forms_exp_linearComb3_arctan`,
  `IsCyclicLieTriple.twelve_forms_exp_linearComb3_exists`.

## Formalization Notes

* **Table III, Rows 1 and 2 (`main.tex` lines 470 and 478)**: In Table III, the first two rows list
  the $X$-first transformations with parameter $p_3 = \frac{1}{\kappa}\tan^{-1}(c/b)$, but the
  rightmost exponential factor in the Equivalence column is printed as
  $\mathrm{e}^{-p_2 \mathbf{X}}$ instead of $\mathrm{e}^{-p_3 \mathbf{X}}$. Cyclic permutation
  $(X, Y, Z) \mapsto (Y, Z, X)$ and $(a, b, c) \mapsto (b, c, a)$ of Table II Rows 1–2 yields
  $\mathrm{e}^{-p_3 \mathbf{X}}$. We prove the repaired identities in
  `exp_linearComb3_table3_row1` and `exp_linearComb3_table3_row2`, and disprove the literal
  $-p_2$ expression at $a = b = c = 1$, $\kappa = 1$ for every cyclic Lie triple with $Z \neq 0$
  in `table3_row1_printed_p2_ne_exp` and `table3_row2_printed_p2_ne_exp`.
-/

public section

namespace Papers.arxiv_2401_15732

/-! ### Section 1: Parameter Definitions for Table II and Table III (Section IV) -/

/-- The common Euclidean norm parameter $r = \sqrt{a^2 + b^2 + c^2}$ appearing in Corollary 1,
Table II, and Table III (Section III, Eq. (33) `\label{q1}`; Section IV, line 407). -/
noncomputable def paramR (a b c : ℝ) : ℝ :=
  Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)

/-- Definitional expansion of `paramR`. -/
theorem paramR_def (a b c : ℝ) :
    paramR a b c = Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := by rfl

/-- Cyclic invariance of `paramR` under $(a, b, c) \mapsto (b, c, a)$. -/
theorem paramR_perm_bca (a b c : ℝ) : paramR b c a = paramR a b c := by
  rw [paramR_def, paramR_def]
  congr 1
  ring

/-- Cyclic invariance of `paramR` under $(a, b, c) \mapsto (c, a, b)$. -/
theorem paramR_perm_cab (a b c : ℝ) : paramR c a b = paramR a b c := by
  rw [paramR_def, paramR_def]
  congr 1
  ring

/-- Parameter $p_1 = \frac{1}{\kappa}\arctan(b / a)$ from Corollary 1 and Table II, Rows 1–2
(Section III, Eqs. (19), (28); Section IV, Table II, lines 417–426). -/
noncomputable def paramP1 (κ a b : ℝ) : ℝ :=
  κ⁻¹ * Real.arctan (b / a)

/-- Definitional expansion of `paramP1`. -/
theorem paramP1_def (κ a b : ℝ) :
    paramP1 κ a b = κ⁻¹ * Real.arctan (b / a) := by rfl

/-- Parameter $q_1 = -\frac{1}{\kappa}\arctan\left(\frac{c}{\sqrt{a^2 + b^2}}\right)$ from
Corollary 1 and Table II, Row 1 (Section III, Eq. (30); Section IV, Table II, lines 420–421). -/
noncomputable def paramQ1 (κ a b c : ℝ) : ℝ :=
  -κ⁻¹ * Real.arctan (c / Real.sqrt (a ^ 2 + b ^ 2))

/-- Definitional expansion of `paramQ1`. -/
theorem paramQ1_def (κ a b c : ℝ) :
    paramQ1 κ a b c = -κ⁻¹ * Real.arctan (c / Real.sqrt (a ^ 2 + b ^ 2)) := by rfl

/-- Parameter $q'_1 = \frac{1}{\kappa}\arctan\left(\frac{\sqrt{a^2 + b^2}}{c}\right)$ from
Section IV, Eq. (37) and Table II, Row 2 (lines 389 and 428–429). -/
noncomputable def paramQ1' (κ a b c : ℝ) : ℝ :=
  κ⁻¹ * Real.arctan (Real.sqrt (a ^ 2 + b ^ 2) / c)

/-- Definitional expansion of `paramQ1'`. -/
theorem paramQ1'_def (κ a b c : ℝ) :
    paramQ1' κ a b c = κ⁻¹ * Real.arctan (Real.sqrt (a ^ 2 + b ^ 2) / c) := by rfl

/-- Parameter $p_2 = -\frac{1}{\kappa}\arctan(a / b)$ from Section IV, Eq. (39) and
Table II, Rows 3–4 (lines 397 and 433–442). -/
noncomputable def paramP2 (κ a b : ℝ) : ℝ :=
  -κ⁻¹ * Real.arctan (a / b)

/-- Definitional expansion of `paramP2`. -/
theorem paramP2_def (κ a b : ℝ) :
    paramP2 κ a b = -κ⁻¹ * Real.arctan (a / b) := by rfl

/-- Parameter $q_2 = \frac{1}{\kappa}\arctan\left(\frac{c}{\sqrt{a^2 + b^2}}\right)$ from
Section IV, Eq. (39) and Table II, Row 3 (lines 398 and 436–437). -/
noncomputable def paramQ2 (κ a b c : ℝ) : ℝ :=
  κ⁻¹ * Real.arctan (c / Real.sqrt (a ^ 2 + b ^ 2))

/-- Definitional expansion of `paramQ2`. -/
theorem paramQ2_def (κ a b c : ℝ) :
    paramQ2 κ a b c = κ⁻¹ * Real.arctan (c / Real.sqrt (a ^ 2 + b ^ 2)) := by rfl

/-- Parameter $q'_2 = -\frac{1}{\kappa}\arctan\left(\frac{\sqrt{a^2 + b^2}}{c}\right)$ from
Section IV, Eq. (41) and Table II, Row 4 (lines 405 and 444–445). -/
noncomputable def paramQ2' (κ a b c : ℝ) : ℝ :=
  -κ⁻¹ * Real.arctan (Real.sqrt (a ^ 2 + b ^ 2) / c)

/-- Definitional expansion of `paramQ2'`. -/
theorem paramQ2'_def (κ a b c : ℝ) :
    paramQ2' κ a b c = -κ⁻¹ * Real.arctan (Real.sqrt (a ^ 2 + b ^ 2) / c) := by rfl

/-- Parameter $p_3 = \frac{1}{\kappa}\arctan(c / b)$ from Section IV, Table III, Rows 1–2
(lines 464–465 and 472–473). -/
noncomputable def paramP3 (κ b c : ℝ) : ℝ :=
  κ⁻¹ * Real.arctan (c / b)

/-- Definitional expansion of `paramP3`. -/
theorem paramP3_def (κ b c : ℝ) :
    paramP3 κ b c = κ⁻¹ * Real.arctan (c / b) := by rfl

/-- Parameter $q_3 = -\frac{1}{\kappa}\arctan\left(\frac{a}{\sqrt{b^2 + c^2}}\right)$ from
Section IV, Table III, Row 1 (lines 467–468). -/
noncomputable def paramQ3 (κ a b c : ℝ) : ℝ :=
  -κ⁻¹ * Real.arctan (a / Real.sqrt (b ^ 2 + c ^ 2))

/-- Definitional expansion of `paramQ3`. -/
theorem paramQ3_def (κ a b c : ℝ) :
    paramQ3 κ a b c = -κ⁻¹ * Real.arctan (a / Real.sqrt (b ^ 2 + c ^ 2)) := by rfl

/-- Parameter $q'_3 = \frac{1}{\kappa}\arctan\left(\frac{\sqrt{b^2 + c^2}}{a}\right)$ from
Section IV, Table III, Row 2 (lines 475–476). -/
noncomputable def paramQ3' (κ a b c : ℝ) : ℝ :=
  κ⁻¹ * Real.arctan (Real.sqrt (b ^ 2 + c ^ 2) / a)

/-- Definitional expansion of `paramQ3'`. -/
theorem paramQ3'_def (κ a b c : ℝ) :
    paramQ3' κ a b c = κ⁻¹ * Real.arctan (Real.sqrt (b ^ 2 + c ^ 2) / a) := by rfl

/-- Parameter $p_4 = -\frac{1}{\kappa}\arctan(b / c)$ from Section IV, Table III, Rows 3–4
(lines 480–481 and 488–489). -/
noncomputable def paramP4 (κ b c : ℝ) : ℝ :=
  -κ⁻¹ * Real.arctan (b / c)

/-- Definitional expansion of `paramP4`. -/
theorem paramP4_def (κ b c : ℝ) :
    paramP4 κ b c = -κ⁻¹ * Real.arctan (b / c) := by rfl

/-- Parameter $q_4 = \frac{1}{\kappa}\arctan\left(\frac{a}{\sqrt{b^2 + c^2}}\right)$ from
Section IV, Table III, Row 3 (lines 483–484). -/
noncomputable def paramQ4 (κ a b c : ℝ) : ℝ :=
  κ⁻¹ * Real.arctan (a / Real.sqrt (b ^ 2 + c ^ 2))

/-- Definitional expansion of `paramQ4`. -/
theorem paramQ4_def (κ a b c : ℝ) :
    paramQ4 κ a b c = κ⁻¹ * Real.arctan (a / Real.sqrt (b ^ 2 + c ^ 2)) := by rfl

/-- Parameter $q'_4 = -\frac{1}{\kappa}\arctan\left(\frac{\sqrt{b^2 + c^2}}{a}\right)$ from
Section IV, Table III, Row 4 (lines 491–492). -/
noncomputable def paramQ4' (κ a b c : ℝ) : ℝ :=
  -κ⁻¹ * Real.arctan (Real.sqrt (b ^ 2 + c ^ 2) / a)

/-- Definitional expansion of `paramQ4'`. -/
theorem paramQ4'_def (κ a b c : ℝ) :
    paramQ4' κ a b c = -κ⁻¹ * Real.arctan (Real.sqrt (b ^ 2 + c ^ 2) / a) := by rfl

/-- Parameter $p_5 = \frac{1}{\kappa}\arctan(a / c)$ from Section IV, Table III, Rows 5–6
(lines 496–497 and 504–505). -/
noncomputable def paramP5 (κ a c : ℝ) : ℝ :=
  κ⁻¹ * Real.arctan (a / c)

/-- Definitional expansion of `paramP5`. -/
theorem paramP5_def (κ a c : ℝ) :
    paramP5 κ a c = κ⁻¹ * Real.arctan (a / c) := by rfl

/-- Parameter $q_5 = -\frac{1}{\kappa}\arctan\left(\frac{b}{\sqrt{c^2 + a^2}}\right)$ from
Section IV, Table III, Row 5 (lines 499–500). -/
noncomputable def paramQ5 (κ a b c : ℝ) : ℝ :=
  -κ⁻¹ * Real.arctan (b / Real.sqrt (c ^ 2 + a ^ 2))

/-- Definitional expansion of `paramQ5`. -/
theorem paramQ5_def (κ a b c : ℝ) :
    paramQ5 κ a b c = -κ⁻¹ * Real.arctan (b / Real.sqrt (c ^ 2 + a ^ 2)) := by rfl

/-- Parameter $q'_5 = \frac{1}{\kappa}\arctan\left(\frac{\sqrt{c^2 + a^2}}{b}\right)$ from
Section IV, Table III, Row 6 (lines 507–508). -/
noncomputable def paramQ5' (κ a b c : ℝ) : ℝ :=
  κ⁻¹ * Real.arctan (Real.sqrt (c ^ 2 + a ^ 2) / b)

/-- Definitional expansion of `paramQ5'`. -/
theorem paramQ5'_def (κ a b c : ℝ) :
    paramQ5' κ a b c = κ⁻¹ * Real.arctan (Real.sqrt (c ^ 2 + a ^ 2) / b) := by rfl

/-- Parameter $p_6 = -\frac{1}{\kappa}\arctan(c / a)$ from Section IV, Table III, Rows 7–8
(lines 512–513 and 520–521). -/
noncomputable def paramP6 (κ a c : ℝ) : ℝ :=
  -κ⁻¹ * Real.arctan (c / a)

/-- Definitional expansion of `paramP6`. -/
theorem paramP6_def (κ a c : ℝ) :
    paramP6 κ a c = -κ⁻¹ * Real.arctan (c / a) := by rfl

/-- Parameter $q_6 = \frac{1}{\kappa}\arctan\left(\frac{b}{\sqrt{c^2 + a^2}}\right)$ from
Section IV, Table III, Row 7 (lines 515–516). -/
noncomputable def paramQ6 (κ a b c : ℝ) : ℝ :=
  κ⁻¹ * Real.arctan (b / Real.sqrt (c ^ 2 + a ^ 2))

/-- Definitional expansion of `paramQ6`. -/
theorem paramQ6_def (κ a b c : ℝ) :
    paramQ6 κ a b c = κ⁻¹ * Real.arctan (b / Real.sqrt (c ^ 2 + a ^ 2)) := by rfl

/-- Parameter $q'_6 = -\frac{1}{\kappa}\arctan\left(\frac{\sqrt{c^2 + a^2}}{b}\right)$ from
Section IV, Table III, Row 8 (lines 523–524). -/
noncomputable def paramQ6' (κ a b c : ℝ) : ℝ :=
  -κ⁻¹ * Real.arctan (Real.sqrt (c ^ 2 + a ^ 2) / b)

/-- Definitional expansion of `paramQ6'`. -/
theorem paramQ6'_def (κ a b c : ℝ) :
    paramQ6' κ a b c = -κ⁻¹ * Real.arctan (Real.sqrt (c ^ 2 + a ^ 2) / b) := by rfl

/-! ### Section 2: Table II — All Four $Z$-First Transformations of $\mathrm{e}^V$ -/

section TableII

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {κ : ℝ} {X Y Z : A}

private theorem sqrt_sq_sqrt_add_sq (a b c : ℝ) :
    Real.sqrt (Real.sqrt (a ^ 2 + b ^ 2) ^ 2 + c ^ 2) = paramR a b c := by
  rw [paramR_def, Real.sq_sqrt (by positivity)]

private theorem sqrt_sq_add_sq_sqrt (a b c : ℝ) :
    Real.sqrt (c ^ 2 + Real.sqrt (a ^ 2 + b ^ 2) ^ 2) = paramR a b c := by
  rw [paramR_def, Real.sq_sqrt (by positivity), add_comm (c ^ 2)]

/-- Unrestricted existence of a $Z$-transformation parameter $p$ reducing $a X + b Y$ to
$\sqrt{a^2 + b^2} X$ (Section III, Eqs. (20)–(21)). -/
theorem IsCyclicLieTriple.exists_expTransform_Z_linearComb2_eq_sqrt_X
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) (a b : ℝ) :
    ∃ p : ℝ, expTransform p Z (linearComb2 a b X Y) = Real.sqrt (a ^ 2 + b ^ 2) • X := by
  obtain ⟨θ, hcos, hsin⟩ := exists_angle_cos_sin_eq_sqrt a b
  refine ⟨κ⁻¹ * θ, h.expTransform_Z_linearComb2_of_cos_sin ?_ ?_⟩
  · simpa [mul_inv_cancel_left₀ hκ] using hcos
  · simpa [mul_inv_cancel_left₀ hκ] using hsin

/-- Unrestricted existence of a $Z$-transformation parameter $p'$ reducing $a X + b Y$ to
$\sqrt{a^2 + b^2} Y$ (Section III, Eqs. (24)–(25)). -/
theorem IsCyclicLieTriple.exists_expTransform_Z_linearComb2_eq_sqrt_Y
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) (a b : ℝ) :
    ∃ p' : ℝ, expTransform p' Z (linearComb2 a b X Y) = Real.sqrt (a ^ 2 + b ^ 2) • Y := by
  obtain ⟨θ, hcos, hsin⟩ := exists_angle_cos_sin_eq_sqrt b a
  refine ⟨-(κ⁻¹ * θ), ?_⟩
  rw [h.expTransform_Z_linearComb2, mul_neg, mul_inv_cancel_left₀ hκ, Real.cos_neg, Real.sin_neg]
  have hX : a * Real.cos θ + b * -Real.sin θ = 0 := by linarith
  have hY : -a * -Real.sin θ + b * Real.cos θ = Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [add_comm (b ^ 2) (a ^ 2)] at hcos
    linarith
  rw [hX, hY, zero_smul, zero_add]

/-- **Table II, Row 1 (`\label{Table2}`, $Z\text{-}Y\text{-}X$, `p₁, q₁`, lines 417–423)**:
for $\kappa \neq 0$, $a > 0$, and $b, c \in \mathbb{R}$,
$\mathrm{e}^{a X + b Y + c Z} =
\mathrm{e}^{p_1 Z} \mathrm{e}^{q_1 Y} \mathrm{e}^{r X} \mathrm{e}^{-q_1 Y} \mathrm{e}^{-p_1 Z}$. -/
theorem IsCyclicLieTriple.exp_linearComb3_table2_row1
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    NormedSpace.exp (linearComb3 a b c X Y Z) =
      NormedSpace.exp (paramP1 κ a b • Z) *
        NormedSpace.exp (paramQ1 κ a b c • Y) *
        NormedSpace.exp (paramR a b c • X) *
        NormedSpace.exp ((-paramQ1 κ a b c) • Y) *
        NormedSpace.exp ((-paramP1 κ a b) • Z) :=
  h.exp_linearComb3_eq_conj_Z_Y_X_arctan hκ ha b c

/-- **Equations (36)–(37), two-step transformation** (Section IV, lines 385–390):
for $\kappa \neq 0$, $a > 0$, $b \in \mathbb{R}$, and $c > 0$, transforming $V$ first by $Z$ with
$p_1$ and then by $Y$ with $q'_1$ kills the $X$-coefficient and yields $r Z$. -/
theorem IsCyclicLieTriple.expTransform_table2_row2
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) {a c : ℝ} (ha : 0 < a) (b : ℝ) (hc : 0 < c) :
    expTransform (paramQ1' κ a b c) Y
        (expTransform (paramP1 κ a b) Z (linearComb3 a b c X Y Z)) =
      paramR a b c • Z := by
  rw [paramP1_def, h.expTransform_Z_linearComb3_arctan_X hκ ha b c,
    add_comm (Real.sqrt (a ^ 2 + b ^ 2) • X) (c • Z), ← linearComb2_def, paramQ1'_def,
    h.perm_zxy.expTransform_Z_linearComb2_arctan_X hκ hc (Real.sqrt (a ^ 2 + b ^ 2)),
    sqrt_sq_add_sq_sqrt]

/-- **Table II, Row 2 and Equations (36)–(37)** (`\label{Table2}`, $Z\text{-}Y\text{-}Z$,
`p₁, q'₁`, Section IV, lines 385–390 and 425–431):
for $\kappa \neq 0$, $a > 0$, $b \in \mathbb{R}$, and $c > 0$,
$\mathrm{e}^{a X + b Y + c Z} =
\mathrm{e}^{p_1 Z} \mathrm{e}^{q'_1 Y} \mathrm{e}^{r Z}
\mathrm{e}^{-q'_1 Y} \mathrm{e}^{-p_1 Z}$. -/
theorem IsCyclicLieTriple.exp_linearComb3_table2_row2
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) {a c : ℝ} (ha : 0 < a) (b : ℝ) (hc : 0 < c) :
    NormedSpace.exp (linearComb3 a b c X Y Z) =
      NormedSpace.exp (paramP1 κ a b • Z) *
        NormedSpace.exp (paramQ1' κ a b c • Y) *
        NormedSpace.exp (paramR a b c • Z) *
        NormedSpace.exp ((-paramQ1' κ a b c) • Y) *
        NormedSpace.exp ((-paramP1 κ a b) • Z) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  exact exp_eq_double_conj_of_expTransform_eq (h.expTransform_table2_row2 hκ ha b hc)

/-- **Table II, Row 2, general existential $Z\text{-}Y\text{-}Z$ factorization** (Section IV,
Eq. (36) and Table II, lines 385–390 and 425–431):
for any $\kappa \neq 0$ and any $a, b, c \in \mathbb{R}$, there exist $p_1, q'_1 \in \mathbb{R}$
such that $\mathrm{e}^{a X + b Y + c Z} =
\mathrm{e}^{p_1 Z} \mathrm{e}^{q'_1 Y} \mathrm{e}^{r Z}
\mathrm{e}^{-q'_1 Y} \mathrm{e}^{-p_1 Z}$. -/
theorem IsCyclicLieTriple.exists_exp_linearComb3_eq_conj_Z_Y_Z_sqrt
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) (a b c : ℝ) :
    ∃ p₁ q₁' : ℝ,
      NormedSpace.exp (linearComb3 a b c X Y Z) =
        NormedSpace.exp (p₁ • Z) * NormedSpace.exp (q₁' • Y) *
          NormedSpace.exp (paramR a b c • Z) *
          NormedSpace.exp ((-q₁') • Y) * NormedSpace.exp ((-p₁) • Z) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  obtain ⟨p₁, hp₁⟩ := h.exists_expTransform_Z_linearComb2_eq_sqrt_X hκ a b
  obtain ⟨q₁', hq₁'⟩ :=
    h.perm_zxy.exists_expTransform_Z_linearComb2_eq_sqrt_X hκ c (Real.sqrt (a ^ 2 + b ^ 2))
  refine ⟨p₁, q₁', exp_eq_double_conj_of_expTransform_eq ?_⟩
  rw [linearComb3_eq_linearComb2_add, expTransform_add_right, hp₁, expTransform_smul_right,
    expTransform_self, add_comm (Real.sqrt (a ^ 2 + b ^ 2) • X) (c • Z), ← linearComb2_def,
    hq₁', sqrt_sq_add_sq_sqrt]

/-- **Equations (38)–(39), first-step $Z$-transformation to $Y$ and $Z$** (`\label{p2}`,
Section IV, lines 392–399):
for $\kappa \neq 0$, $a, c \in \mathbb{R}$, and $b > 0$, transforming $V(X, Y, Z)$ by $Z$ with
$p_2 = -\frac{1}{\kappa}\arctan(a / b)$ kills the $X$-coefficient and gives
$\mathrm{e}^{-p_2 Z} V \mathrm{e}^{p_2 Z} = \sqrt{a^2 + b^2} Y + c Z$. -/
theorem IsCyclicLieTriple.expTransform_Z_linearComb3_arctan_Y
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) (a : ℝ) {b : ℝ} (hb : 0 < b) (c : ℝ) :
    expTransform (paramP2 κ a b) Z (linearComb3 a b c X Y Z) =
      Real.sqrt (a ^ 2 + b ^ 2) • Y + c • Z := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  rw [paramP2_def, linearComb3_eq_linearComb2_add, expTransform_add_right,
    h.expTransform_Z_linearComb2_arctan_Y hκ a hb, expTransform_smul_right, expTransform_self]

/-- **Equations (38)–(39), two-step transformation** (`\label{p2}`, Section IV, lines 392–399):
for $\kappa \neq 0$, $a, c \in \mathbb{R}$, and $b > 0$, transforming $V$ first by $Z$ with $p_2$
and then by $X$ with $q_2$ kills the $Z$-coefficient and yields $r Y$. -/
theorem IsCyclicLieTriple.expTransform_table2_row3
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) (a : ℝ) {b : ℝ} (hb : 0 < b) (c : ℝ) :
    expTransform (paramQ2 κ a b c) X
        (expTransform (paramP2 κ a b) Z (linearComb3 a b c X Y Z)) =
      paramR a b c • Y := by
  have hab : 0 < Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [h.expTransform_Z_linearComb3_arctan_Y hκ a hb c, ← linearComb2_def, paramQ2_def,
    h.perm_yzx.expTransform_Z_linearComb2_arctan_X hκ hab c, sqrt_sq_sqrt_add_sq]

/-- **Table II, Row 3 and Equations (38)–(39)** (`\label{p2}`,
$Z\text{-}X\text{-}Y$, `p₂, q₂`, Section IV, lines 392–399 and 433–439):
for $\kappa \neq 0$, $a, c \in \mathbb{R}$, and $b > 0$,
$\mathrm{e}^{a X + b Y + c Z} =
\mathrm{e}^{p_2 Z} \mathrm{e}^{q_2 X} \mathrm{e}^{r Y} \mathrm{e}^{-q_2 X} \mathrm{e}^{-p_2 Z}$. -/
theorem IsCyclicLieTriple.exp_linearComb3_table2_row3
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) (a : ℝ) {b : ℝ} (hb : 0 < b) (c : ℝ) :
    NormedSpace.exp (linearComb3 a b c X Y Z) =
      NormedSpace.exp (paramP2 κ a b • Z) *
        NormedSpace.exp (paramQ2 κ a b c • X) *
        NormedSpace.exp (paramR a b c • Y) *
        NormedSpace.exp ((-paramQ2 κ a b c) • X) *
        NormedSpace.exp ((-paramP2 κ a b) • Z) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  exact exp_eq_double_conj_of_expTransform_eq (h.expTransform_table2_row3 hκ a hb c)

/-- **Table II, Row 3, general existential $Z\text{-}X\text{-}Y$ factorization** (Section IV,
Eq. (38) and Table II, lines 392–399 and 433–439):
for any $\kappa \neq 0$ and any $a, b, c \in \mathbb{R}$, there exist $p_2, q_2 \in \mathbb{R}$
such that $\mathrm{e}^{a X + b Y + c Z} =
\mathrm{e}^{p_2 Z} \mathrm{e}^{q_2 X} \mathrm{e}^{r Y} \mathrm{e}^{-q_2 X} \mathrm{e}^{-p_2 Z}$. -/
theorem IsCyclicLieTriple.exists_exp_linearComb3_eq_conj_Z_X_Y_sqrt
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) (a b c : ℝ) :
    ∃ p₂ q₂ : ℝ,
      NormedSpace.exp (linearComb3 a b c X Y Z) =
        NormedSpace.exp (p₂ • Z) * NormedSpace.exp (q₂ • X) *
          NormedSpace.exp (paramR a b c • Y) *
          NormedSpace.exp ((-q₂) • X) * NormedSpace.exp ((-p₂) • Z) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  obtain ⟨p₂, hp₂⟩ := h.exists_expTransform_Z_linearComb2_eq_sqrt_Y hκ a b
  obtain ⟨q₂, hq₂⟩ :=
    h.perm_yzx.exists_expTransform_Z_linearComb2_eq_sqrt_X hκ (Real.sqrt (a ^ 2 + b ^ 2)) c
  refine ⟨p₂, q₂, exp_eq_double_conj_of_expTransform_eq ?_⟩
  rw [linearComb3_eq_linearComb2_add, expTransform_add_right, hp₂, expTransform_smul_right,
    expTransform_self, ← linearComb2_def, hq₂, sqrt_sq_sqrt_add_sq]

/-- **Equations (40)–(41), two-step transformation** (Section IV, lines 401–406):
for $\kappa \neq 0$, $a \in \mathbb{R}$, $b > 0$, and $c > 0$, transforming $V$ first by $Z$ with
$p_2$ and then by $X$ with $q'_2$ kills the $Y$-coefficient and yields $r Z$. -/
theorem IsCyclicLieTriple.expTransform_table2_row4
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) (a : ℝ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    expTransform (paramQ2' κ a b c) X
        (expTransform (paramP2 κ a b) Z (linearComb3 a b c X Y Z)) =
      paramR a b c • Z := by
  rw [h.expTransform_Z_linearComb3_arctan_Y hκ a hb c, ← linearComb2_def, paramQ2'_def,
    h.perm_yzx.expTransform_Z_linearComb2_arctan_Y hκ (Real.sqrt (a ^ 2 + b ^ 2)) hc,
    sqrt_sq_sqrt_add_sq]

/-- **Table II, Row 4 and Equations (40)–(41)** (`\label{Table2}`, $Z\text{-}X\text{-}Z$,
`p₂, q'₂`, Section IV, lines 401–406 and 441–447):
for $\kappa \neq 0$, $a \in \mathbb{R}$, $b > 0$, and $c > 0$,
$\mathrm{e}^{a X + b Y + c Z} =
\mathrm{e}^{p_2 Z} \mathrm{e}^{q'_2 X} \mathrm{e}^{r Z}
\mathrm{e}^{-q'_2 X} \mathrm{e}^{-p_2 Z}$. -/
theorem IsCyclicLieTriple.exp_linearComb3_table2_row4
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) (a : ℝ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    NormedSpace.exp (linearComb3 a b c X Y Z) =
      NormedSpace.exp (paramP2 κ a b • Z) *
        NormedSpace.exp (paramQ2' κ a b c • X) *
        NormedSpace.exp (paramR a b c • Z) *
        NormedSpace.exp ((-paramQ2' κ a b c) • X) *
        NormedSpace.exp ((-paramP2 κ a b) • Z) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  exact exp_eq_double_conj_of_expTransform_eq (h.expTransform_table2_row4 hκ a hb hc)

/-- **Table II, Row 4, general existential $Z\text{-}X\text{-}Z$ factorization** (Section IV,
Eq. (40) and Table II, lines 401–406 and 441–447):
for any $\kappa \neq 0$ and any $a, b, c \in \mathbb{R}$, there exist $p_2, q'_2 \in \mathbb{R}$
such that $\mathrm{e}^{a X + b Y + c Z} =
\mathrm{e}^{p_2 Z} \mathrm{e}^{q'_2 X} \mathrm{e}^{r Z}
\mathrm{e}^{-q'_2 X} \mathrm{e}^{-p_2 Z}$. -/
theorem IsCyclicLieTriple.exists_exp_linearComb3_eq_conj_Z_X_Z_sqrt
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) (a b c : ℝ) :
    ∃ p₂ q₂' : ℝ,
      NormedSpace.exp (linearComb3 a b c X Y Z) =
        NormedSpace.exp (p₂ • Z) * NormedSpace.exp (q₂' • X) *
          NormedSpace.exp (paramR a b c • Z) *
          NormedSpace.exp ((-q₂') • X) * NormedSpace.exp ((-p₂) • Z) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  obtain ⟨p₂, hp₂⟩ := h.exists_expTransform_Z_linearComb2_eq_sqrt_Y hκ a b
  obtain ⟨q₂', hq₂'⟩ :=
    h.perm_yzx.exists_expTransform_Z_linearComb2_eq_sqrt_Y hκ (Real.sqrt (a ^ 2 + b ^ 2)) c
  refine ⟨p₂, q₂', exp_eq_double_conj_of_expTransform_eq ?_⟩
  rw [linearComb3_eq_linearComb2_add, expTransform_add_right, hp₂, expTransform_smul_right,
    expTransform_self, ← linearComb2_def, hq₂', sqrt_sq_sqrt_add_sq]

end TableII

/-! ### Section 3: Table III — All Eight $X$-First and $Y$-First Transformations -/

section TableIII

variable {𝕂 : Type*} {A : Type*}

/-- Cyclic permutation of `linearComb3` under $(X, Y, Z) \mapsto (Y, Z, X)$ and
$(a, b, c) \mapsto (b, c, a)$ (Section IV, lines 383 and 452). -/
theorem linearComb3_perm_yzx [CommRing 𝕂] [Ring A] [Module 𝕂 A] (a b c : 𝕂) (X Y Z : A) :
    linearComb3 a b c X Y Z = linearComb3 b c a Y Z X := by
  rw [linearComb3_def, linearComb3_def]
  abel

/-- Cyclic permutation of `linearComb3` under $(X, Y, Z) \mapsto (Z, X, Y)$ and
$(a, b, c) \mapsto (c, a, b)$ (Section IV, lines 383 and 452). -/
theorem linearComb3_perm_zxy [CommRing 𝕂] [Ring A] [Module 𝕂 A] (a b c : 𝕂) (X Y Z : A) :
    linearComb3 a b c X Y Z = linearComb3 c a b Z X Y := by
  rw [linearComb3_def, linearComb3_def]
  abel

variable [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {κ : ℝ} {X Y Z : A}

/-- **Table III, Row 1** (`\label{Table3}`, $X\text{-}Z\text{-}Y$, `p₃, q₃`, Section IV,
lines 464–470, with the printed right-hand subscript $-p_2$ repaired to $-p_3$):
for $\kappa \neq 0$, $a, c \in \mathbb{R}$, and $b > 0$,
$\mathrm{e}^{a X + b Y + c Z} =
\mathrm{e}^{p_3 X} \mathrm{e}^{q_3 Z} \mathrm{e}^{r Y} \mathrm{e}^{-q_3 Z} \mathrm{e}^{-p_3 X}$. -/
theorem IsCyclicLieTriple.exp_linearComb3_table3_row1
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) (a : ℝ) {b : ℝ} (hb : 0 < b) (c : ℝ) :
    NormedSpace.exp (linearComb3 a b c X Y Z) =
      NormedSpace.exp (paramP3 κ b c • X) *
        NormedSpace.exp (paramQ3 κ a b c • Z) *
        NormedSpace.exp (paramR a b c • Y) *
        NormedSpace.exp ((-paramQ3 κ a b c) • Z) *
        NormedSpace.exp ((-paramP3 κ b c) • X) := by
  rw [linearComb3_perm_yzx, ← paramR_perm_bca a b c]
  exact h.perm_yzx.exp_linearComb3_table2_row1 hκ hb c a

/-- **Table III, Row 1, general existential $X\text{-}Z\text{-}Y$ factorization** (Section IV,
Table III, lines 464–470):
for any $\kappa \neq 0$ and any $a, b, c \in \mathbb{R}$, there exist $p_3, q_3 \in \mathbb{R}$
such that $\mathrm{e}^{a X + b Y + c Z} =
\mathrm{e}^{p_3 X} \mathrm{e}^{q_3 Z} \mathrm{e}^{r Y} \mathrm{e}^{-q_3 Z} \mathrm{e}^{-p_3 X}$. -/
theorem IsCyclicLieTriple.exists_exp_linearComb3_eq_conj_X_Z_Y_sqrt
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) (a b c : ℝ) :
    ∃ p₃ q₃ : ℝ,
      NormedSpace.exp (linearComb3 a b c X Y Z) =
        NormedSpace.exp (p₃ • X) * NormedSpace.exp (q₃ • Z) *
          NormedSpace.exp (paramR a b c • Y) *
          NormedSpace.exp ((-q₃) • Z) * NormedSpace.exp ((-p₃) • X) := by
  rw [linearComb3_perm_yzx, ← paramR_perm_bca a b c, paramR_def]
  exact h.perm_yzx.exists_exp_linearComb3_eq_conj_Z_Y_X_sqrt hκ b c a

/-- **Table III, Row 2** (`\label{Table3}`, $X\text{-}Z\text{-}X$, `p₃, q'₃`, Section IV,
lines 472–478, with the printed right-hand subscript $-p_2$ repaired to $-p_3$):
for $\kappa \neq 0$, $a > 0$, $b > 0$, and $c \in \mathbb{R}$,
$\mathrm{e}^{a X + b Y + c Z} =
\mathrm{e}^{p_3 X} \mathrm{e}^{q'_3 Z} \mathrm{e}^{r X}
\mathrm{e}^{-q'_3 Z} \mathrm{e}^{-p_3 X}$. -/
theorem IsCyclicLieTriple.exp_linearComb3_table3_row2
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    NormedSpace.exp (linearComb3 a b c X Y Z) =
      NormedSpace.exp (paramP3 κ b c • X) *
        NormedSpace.exp (paramQ3' κ a b c • Z) *
        NormedSpace.exp (paramR a b c • X) *
        NormedSpace.exp ((-paramQ3' κ a b c) • Z) *
        NormedSpace.exp ((-paramP3 κ b c) • X) := by
  rw [linearComb3_perm_yzx, ← paramR_perm_bca a b c]
  exact h.perm_yzx.exp_linearComb3_table2_row2 hκ hb c ha

/-- **Table III, Row 2, general existential $X\text{-}Z\text{-}X$ factorization** (Section IV,
Table III, lines 472–478):
for any $\kappa \neq 0$ and any $a, b, c \in \mathbb{R}$, there exist $p_3, q'_3 \in \mathbb{R}$
such that $\mathrm{e}^{a X + b Y + c Z} =
\mathrm{e}^{p_3 X} \mathrm{e}^{q'_3 Z} \mathrm{e}^{r X}
\mathrm{e}^{-q'_3 Z} \mathrm{e}^{-p_3 X}$. -/
theorem IsCyclicLieTriple.exists_exp_linearComb3_eq_conj_X_Z_X_sqrt
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) (a b c : ℝ) :
    ∃ p₃ q₃' : ℝ,
      NormedSpace.exp (linearComb3 a b c X Y Z) =
        NormedSpace.exp (p₃ • X) * NormedSpace.exp (q₃' • Z) *
          NormedSpace.exp (paramR a b c • X) *
          NormedSpace.exp ((-q₃') • Z) * NormedSpace.exp ((-p₃) • X) := by
  rw [linearComb3_perm_yzx, ← paramR_perm_bca a b c]
  exact h.perm_yzx.exists_exp_linearComb3_eq_conj_Z_Y_Z_sqrt hκ b c a

/-- **Table III, Row 3** (`\label{Table3}`, $X\text{-}Y\text{-}Z$, `p₄, q₄`, Section IV,
lines 480–486):
for $\kappa \neq 0$, $a, b \in \mathbb{R}$, and $c > 0$,
$\mathrm{e}^{a X + b Y + c Z} =
\mathrm{e}^{p_4 X} \mathrm{e}^{q_4 Y} \mathrm{e}^{r Z} \mathrm{e}^{-q_4 Y} \mathrm{e}^{-p_4 X}$. -/
theorem IsCyclicLieTriple.exp_linearComb3_table3_row3
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) (a b : ℝ) {c : ℝ} (hc : 0 < c) :
    NormedSpace.exp (linearComb3 a b c X Y Z) =
      NormedSpace.exp (paramP4 κ b c • X) *
        NormedSpace.exp (paramQ4 κ a b c • Y) *
        NormedSpace.exp (paramR a b c • Z) *
        NormedSpace.exp ((-paramQ4 κ a b c) • Y) *
        NormedSpace.exp ((-paramP4 κ b c) • X) := by
  rw [linearComb3_perm_yzx, ← paramR_perm_bca a b c]
  exact h.perm_yzx.exp_linearComb3_table2_row3 hκ b hc a

/-- **Table III, Row 3, general existential $X\text{-}Y\text{-}Z$ factorization** (Section IV,
Table III, lines 480–486):
for any $\kappa \neq 0$ and any $a, b, c \in \mathbb{R}$, there exist $p_4, q_4 \in \mathbb{R}$
such that $\mathrm{e}^{a X + b Y + c Z} =
\mathrm{e}^{p_4 X} \mathrm{e}^{q_4 Y} \mathrm{e}^{r Z} \mathrm{e}^{-q_4 Y} \mathrm{e}^{-p_4 X}$. -/
theorem IsCyclicLieTriple.exists_exp_linearComb3_eq_conj_X_Y_Z_sqrt
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) (a b c : ℝ) :
    ∃ p₄ q₄ : ℝ,
      NormedSpace.exp (linearComb3 a b c X Y Z) =
        NormedSpace.exp (p₄ • X) * NormedSpace.exp (q₄ • Y) *
          NormedSpace.exp (paramR a b c • Z) *
          NormedSpace.exp ((-q₄) • Y) * NormedSpace.exp ((-p₄) • X) := by
  rw [linearComb3_perm_yzx, ← paramR_perm_bca a b c]
  exact h.perm_yzx.exists_exp_linearComb3_eq_conj_Z_X_Y_sqrt hκ b c a

/-- **Table III, Row 4** (`\label{Table3}`, $X\text{-}Y\text{-}X$, `p₄, q'₄`, Section IV,
lines 488–494):
for $\kappa \neq 0$, $a > 0$, $b \in \mathbb{R}$, and $c > 0$,
$\mathrm{e}^{a X + b Y + c Z} =
\mathrm{e}^{p_4 X} \mathrm{e}^{q'_4 Y} \mathrm{e}^{r X}
\mathrm{e}^{-q'_4 Y} \mathrm{e}^{-p_4 X}$. -/
theorem IsCyclicLieTriple.exp_linearComb3_table3_row4
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) {a c : ℝ} (ha : 0 < a) (b : ℝ) (hc : 0 < c) :
    NormedSpace.exp (linearComb3 a b c X Y Z) =
      NormedSpace.exp (paramP4 κ b c • X) *
        NormedSpace.exp (paramQ4' κ a b c • Y) *
        NormedSpace.exp (paramR a b c • X) *
        NormedSpace.exp ((-paramQ4' κ a b c) • Y) *
        NormedSpace.exp ((-paramP4 κ b c) • X) := by
  rw [linearComb3_perm_yzx, ← paramR_perm_bca a b c]
  exact h.perm_yzx.exp_linearComb3_table2_row4 hκ b hc ha

/-- **Table III, Row 4, general existential $X\text{-}Y\text{-}X$ factorization** (Section IV,
Table III, lines 488–494):
for any $\kappa \neq 0$ and any $a, b, c \in \mathbb{R}$, there exist $p_4, q'_4 \in \mathbb{R}$
such that $\mathrm{e}^{a X + b Y + c Z} =
\mathrm{e}^{p_4 X} \mathrm{e}^{q'_4 Y} \mathrm{e}^{r X}
\mathrm{e}^{-q'_4 Y} \mathrm{e}^{-p_4 X}$. -/
theorem IsCyclicLieTriple.exists_exp_linearComb3_eq_conj_X_Y_X_sqrt
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) (a b c : ℝ) :
    ∃ p₄ q₄' : ℝ,
      NormedSpace.exp (linearComb3 a b c X Y Z) =
        NormedSpace.exp (p₄ • X) * NormedSpace.exp (q₄' • Y) *
          NormedSpace.exp (paramR a b c • X) *
          NormedSpace.exp ((-q₄') • Y) * NormedSpace.exp ((-p₄) • X) := by
  rw [linearComb3_perm_yzx, ← paramR_perm_bca a b c]
  exact h.perm_yzx.exists_exp_linearComb3_eq_conj_Z_X_Z_sqrt hκ b c a

/-- **Table III, Row 5** (`\label{Table3}`, $Y\text{-}X\text{-}Z$, `p₅, q₅`, Section IV,
lines 496–502):
for $\kappa \neq 0$, $a, b \in \mathbb{R}$, and $c > 0$,
$\mathrm{e}^{a X + b Y + c Z} =
\mathrm{e}^{p_5 Y} \mathrm{e}^{q_5 X} \mathrm{e}^{r Z} \mathrm{e}^{-q_5 X} \mathrm{e}^{-p_5 Y}$. -/
theorem IsCyclicLieTriple.exp_linearComb3_table3_row5
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) (a b : ℝ) {c : ℝ} (hc : 0 < c) :
    NormedSpace.exp (linearComb3 a b c X Y Z) =
      NormedSpace.exp (paramP5 κ a c • Y) *
        NormedSpace.exp (paramQ5 κ a b c • X) *
        NormedSpace.exp (paramR a b c • Z) *
        NormedSpace.exp ((-paramQ5 κ a b c) • X) *
        NormedSpace.exp ((-paramP5 κ a c) • Y) := by
  rw [linearComb3_perm_zxy, ← paramR_perm_cab a b c]
  exact h.perm_zxy.exp_linearComb3_table2_row1 hκ hc a b

/-- **Table III, Row 5, general existential $Y\text{-}X\text{-}Z$ factorization** (Section IV,
Table III, lines 496–502):
for any $\kappa \neq 0$ and any $a, b, c \in \mathbb{R}$, there exist $p_5, q_5 \in \mathbb{R}$
such that $\mathrm{e}^{a X + b Y + c Z} =
\mathrm{e}^{p_5 Y} \mathrm{e}^{q_5 X} \mathrm{e}^{r Z} \mathrm{e}^{-q_5 X} \mathrm{e}^{-p_5 Y}$. -/
theorem IsCyclicLieTriple.exists_exp_linearComb3_eq_conj_Y_X_Z_sqrt
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) (a b c : ℝ) :
    ∃ p₅ q₅ : ℝ,
      NormedSpace.exp (linearComb3 a b c X Y Z) =
        NormedSpace.exp (p₅ • Y) * NormedSpace.exp (q₅ • X) *
          NormedSpace.exp (paramR a b c • Z) *
          NormedSpace.exp ((-q₅) • X) * NormedSpace.exp ((-p₅) • Y) := by
  rw [linearComb3_perm_zxy, ← paramR_perm_cab a b c, paramR_def]
  exact h.perm_zxy.exists_exp_linearComb3_eq_conj_Z_Y_X_sqrt hκ c a b

/-- **Table III, Row 6** (`\label{Table3}`, $Y\text{-}X\text{-}Y$, `p₅, q'₅`, Section IV,
lines 504–510):
for $\kappa \neq 0$, $a \in \mathbb{R}$, $b > 0$, and $c > 0$,
$\mathrm{e}^{a X + b Y + c Z} =
\mathrm{e}^{p_5 Y} \mathrm{e}^{q'_5 X} \mathrm{e}^{r Y}
\mathrm{e}^{-q'_5 X} \mathrm{e}^{-p_5 Y}$. -/
theorem IsCyclicLieTriple.exp_linearComb3_table3_row6
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) (a : ℝ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    NormedSpace.exp (linearComb3 a b c X Y Z) =
      NormedSpace.exp (paramP5 κ a c • Y) *
        NormedSpace.exp (paramQ5' κ a b c • X) *
        NormedSpace.exp (paramR a b c • Y) *
        NormedSpace.exp ((-paramQ5' κ a b c) • X) *
        NormedSpace.exp ((-paramP5 κ a c) • Y) := by
  rw [linearComb3_perm_zxy, ← paramR_perm_cab a b c]
  exact h.perm_zxy.exp_linearComb3_table2_row2 hκ hc a hb

/-- **Table III, Row 6, general existential $Y\text{-}X\text{-}Y$ factorization** (Section IV,
Table III, lines 504–510):
for any $\kappa \neq 0$ and any $a, b, c \in \mathbb{R}$, there exist $p_5, q'_5 \in \mathbb{R}$
such that $\mathrm{e}^{a X + b Y + c Z} =
\mathrm{e}^{p_5 Y} \mathrm{e}^{q'_5 X} \mathrm{e}^{r Y}
\mathrm{e}^{-q'_5 X} \mathrm{e}^{-p_5 Y}$. -/
theorem IsCyclicLieTriple.exists_exp_linearComb3_eq_conj_Y_X_Y_sqrt
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) (a b c : ℝ) :
    ∃ p₅ q₅' : ℝ,
      NormedSpace.exp (linearComb3 a b c X Y Z) =
        NormedSpace.exp (p₅ • Y) * NormedSpace.exp (q₅' • X) *
          NormedSpace.exp (paramR a b c • Y) *
          NormedSpace.exp ((-q₅') • X) * NormedSpace.exp ((-p₅) • Y) := by
  rw [linearComb3_perm_zxy, ← paramR_perm_cab a b c]
  exact h.perm_zxy.exists_exp_linearComb3_eq_conj_Z_Y_Z_sqrt hκ c a b

/-- **Table III, Row 7** (`\label{Table3}`, $Y\text{-}Z\text{-}X$, `p₆, q₆`, Section IV,
lines 512–518):
for $\kappa \neq 0$, $a > 0$, and $b, c \in \mathbb{R}$,
$\mathrm{e}^{a X + b Y + c Z} =
\mathrm{e}^{p_6 Y} \mathrm{e}^{q_6 Z} \mathrm{e}^{r X} \mathrm{e}^{-q_6 Z} \mathrm{e}^{-p_6 Y}$. -/
theorem IsCyclicLieTriple.exp_linearComb3_table3_row7
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    NormedSpace.exp (linearComb3 a b c X Y Z) =
      NormedSpace.exp (paramP6 κ a c • Y) *
        NormedSpace.exp (paramQ6 κ a b c • Z) *
        NormedSpace.exp (paramR a b c • X) *
        NormedSpace.exp ((-paramQ6 κ a b c) • Z) *
        NormedSpace.exp ((-paramP6 κ a c) • Y) := by
  rw [linearComb3_perm_zxy, ← paramR_perm_cab a b c]
  exact h.perm_zxy.exp_linearComb3_table2_row3 hκ c ha b

/-- **Table III, Row 7, general existential $Y\text{-}Z\text{-}X$ factorization** (Section IV,
Table III, lines 512–518):
for any $\kappa \neq 0$ and any $a, b, c \in \mathbb{R}$, there exist $p_6, q_6 \in \mathbb{R}$
such that $\mathrm{e}^{a X + b Y + c Z} =
\mathrm{e}^{p_6 Y} \mathrm{e}^{q_6 Z} \mathrm{e}^{r X} \mathrm{e}^{-q_6 Z} \mathrm{e}^{-p_6 Y}$. -/
theorem IsCyclicLieTriple.exists_exp_linearComb3_eq_conj_Y_Z_X_sqrt
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) (a b c : ℝ) :
    ∃ p₆ q₆ : ℝ,
      NormedSpace.exp (linearComb3 a b c X Y Z) =
        NormedSpace.exp (p₆ • Y) * NormedSpace.exp (q₆ • Z) *
          NormedSpace.exp (paramR a b c • X) *
          NormedSpace.exp ((-q₆) • Z) * NormedSpace.exp ((-p₆) • Y) := by
  rw [linearComb3_perm_zxy, ← paramR_perm_cab a b c]
  exact h.perm_zxy.exists_exp_linearComb3_eq_conj_Z_X_Y_sqrt hκ c a b

/-- **Table III, Row 8** (`\label{Table3}`, $Y\text{-}Z\text{-}Y$, `p₆, q'₆`, Section IV,
lines 520–526):
for $\kappa \neq 0$, $a > 0$, $b > 0$, and $c \in \mathbb{R}$,
$\mathrm{e}^{a X + b Y + c Z} =
\mathrm{e}^{p_6 Y} \mathrm{e}^{q'_6 Z} \mathrm{e}^{r Y}
\mathrm{e}^{-q'_6 Z} \mathrm{e}^{-p_6 Y}$. -/
theorem IsCyclicLieTriple.exp_linearComb3_table3_row8
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    NormedSpace.exp (linearComb3 a b c X Y Z) =
      NormedSpace.exp (paramP6 κ a c • Y) *
        NormedSpace.exp (paramQ6' κ a b c • Z) *
        NormedSpace.exp (paramR a b c • Y) *
        NormedSpace.exp ((-paramQ6' κ a b c) • Z) *
        NormedSpace.exp ((-paramP6 κ a c) • Y) := by
  rw [linearComb3_perm_zxy, ← paramR_perm_cab a b c]
  exact h.perm_zxy.exp_linearComb3_table2_row4 hκ c ha hb

/-- **Table III, Row 8, general existential $Y\text{-}Z\text{-}Y$ factorization** (Section IV,
Table III, lines 520–526):
for any $\kappa \neq 0$ and any $a, b, c \in \mathbb{R}$, there exist $p_6, q'_6 \in \mathbb{R}$
such that $\mathrm{e}^{a X + b Y + c Z} =
\mathrm{e}^{p_6 Y} \mathrm{e}^{q'_6 Z} \mathrm{e}^{r Y}
\mathrm{e}^{-q'_6 Z} \mathrm{e}^{-p_6 Y}$. -/
theorem IsCyclicLieTriple.exists_exp_linearComb3_eq_conj_Y_Z_Y_sqrt
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) (a b c : ℝ) :
    ∃ p₆ q₆' : ℝ,
      NormedSpace.exp (linearComb3 a b c X Y Z) =
        NormedSpace.exp (p₆ • Y) * NormedSpace.exp (q₆' • Z) *
          NormedSpace.exp (paramR a b c • Y) *
          NormedSpace.exp ((-q₆') • Z) * NormedSpace.exp ((-p₆) • Y) := by
  rw [linearComb3_perm_zxy, ← paramR_perm_cab a b c]
  exact h.perm_zxy.exists_exp_linearComb3_eq_conj_Z_X_Z_sqrt hκ c a b

/-- **The Twelve Transformation Orderings of $\mathrm{e}^{V(X, Y, Z)}$ (explicit `arctan`)**
(Section IV, lines 382–384, 452–453, Table II `\label{Table2}`, and Table III `\label{Table3}`):
for any 3-cyclic Lie triple $(X, Y, Z)$ with $\kappa \neq 0$ and any positive scalars
$a, b, c > 0$, $\mathrm{e}^{a X + b Y + c Z}$ admits all twelve 5-factor single-generator
exponential decompositions of Tables II and III. -/
theorem IsCyclicLieTriple.twelve_forms_exp_linearComb3_arctan
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let V := linearComb3 a b c X Y Z
    let r := paramR a b c
    (NormedSpace.exp V =
      NormedSpace.exp (paramP1 κ a b • Z) * NormedSpace.exp (paramQ1 κ a b c • Y) *
        NormedSpace.exp (r • X) * NormedSpace.exp ((-paramQ1 κ a b c) • Y) *
        NormedSpace.exp ((-paramP1 κ a b) • Z)) ∧
    (NormedSpace.exp V =
      NormedSpace.exp (paramP1 κ a b • Z) * NormedSpace.exp (paramQ1' κ a b c • Y) *
        NormedSpace.exp (r • Z) * NormedSpace.exp ((-paramQ1' κ a b c) • Y) *
        NormedSpace.exp ((-paramP1 κ a b) • Z)) ∧
    (NormedSpace.exp V =
      NormedSpace.exp (paramP2 κ a b • Z) * NormedSpace.exp (paramQ2 κ a b c • X) *
        NormedSpace.exp (r • Y) * NormedSpace.exp ((-paramQ2 κ a b c) • X) *
        NormedSpace.exp ((-paramP2 κ a b) • Z)) ∧
    (NormedSpace.exp V =
      NormedSpace.exp (paramP2 κ a b • Z) * NormedSpace.exp (paramQ2' κ a b c • X) *
        NormedSpace.exp (r • Z) * NormedSpace.exp ((-paramQ2' κ a b c) • X) *
        NormedSpace.exp ((-paramP2 κ a b) • Z)) ∧
    (NormedSpace.exp V =
      NormedSpace.exp (paramP3 κ b c • X) * NormedSpace.exp (paramQ3 κ a b c • Z) *
        NormedSpace.exp (r • Y) * NormedSpace.exp ((-paramQ3 κ a b c) • Z) *
        NormedSpace.exp ((-paramP3 κ b c) • X)) ∧
    (NormedSpace.exp V =
      NormedSpace.exp (paramP3 κ b c • X) * NormedSpace.exp (paramQ3' κ a b c • Z) *
        NormedSpace.exp (r • X) * NormedSpace.exp ((-paramQ3' κ a b c) • Z) *
        NormedSpace.exp ((-paramP3 κ b c) • X)) ∧
    (NormedSpace.exp V =
      NormedSpace.exp (paramP4 κ b c • X) * NormedSpace.exp (paramQ4 κ a b c • Y) *
        NormedSpace.exp (r • Z) * NormedSpace.exp ((-paramQ4 κ a b c) • Y) *
        NormedSpace.exp ((-paramP4 κ b c) • X)) ∧
    (NormedSpace.exp V =
      NormedSpace.exp (paramP4 κ b c • X) * NormedSpace.exp (paramQ4' κ a b c • Y) *
        NormedSpace.exp (r • X) * NormedSpace.exp ((-paramQ4' κ a b c) • Y) *
        NormedSpace.exp ((-paramP4 κ b c) • X)) ∧
    (NormedSpace.exp V =
      NormedSpace.exp (paramP5 κ a c • Y) * NormedSpace.exp (paramQ5 κ a b c • X) *
        NormedSpace.exp (r • Z) * NormedSpace.exp ((-paramQ5 κ a b c) • X) *
        NormedSpace.exp ((-paramP5 κ a c) • Y)) ∧
    (NormedSpace.exp V =
      NormedSpace.exp (paramP5 κ a c • Y) * NormedSpace.exp (paramQ5' κ a b c • X) *
        NormedSpace.exp (r • Y) * NormedSpace.exp ((-paramQ5' κ a b c) • X) *
        NormedSpace.exp ((-paramP5 κ a c) • Y)) ∧
    (NormedSpace.exp V =
      NormedSpace.exp (paramP6 κ a c • Y) * NormedSpace.exp (paramQ6 κ a b c • Z) *
        NormedSpace.exp (r • X) * NormedSpace.exp ((-paramQ6 κ a b c) • Z) *
        NormedSpace.exp ((-paramP6 κ a c) • Y)) ∧
    (NormedSpace.exp V =
      NormedSpace.exp (paramP6 κ a c • Y) * NormedSpace.exp (paramQ6' κ a b c • Z) *
        NormedSpace.exp (r • Y) * NormedSpace.exp ((-paramQ6' κ a b c) • Z) *
        NormedSpace.exp ((-paramP6 κ a c) • Y)) :=
  ⟨h.exp_linearComb3_table2_row1 hκ ha b c,
   h.exp_linearComb3_table2_row2 hκ ha b hc,
   h.exp_linearComb3_table2_row3 hκ a hb c,
   h.exp_linearComb3_table2_row4 hκ a hb hc,
   h.exp_linearComb3_table3_row1 hκ a hb c,
   h.exp_linearComb3_table3_row2 hκ ha hb c,
   h.exp_linearComb3_table3_row3 hκ a b hc,
   h.exp_linearComb3_table3_row4 hκ ha b hc,
   h.exp_linearComb3_table3_row5 hκ a b hc,
   h.exp_linearComb3_table3_row6 hκ a hb hc,
   h.exp_linearComb3_table3_row7 hκ ha b c,
   h.exp_linearComb3_table3_row8 hκ ha hb c⟩

/-- **The Twelve Transformation Orderings of $\mathrm{e}^{V(X, Y, Z)}$ (unconditional)**
(Section IV, Tables II and III): for any 3-cyclic Lie triple $(X, Y, Z)$ with $\kappa \neq 0$ and
arbitrary real coefficients $a, b, c \in \mathbb{R}$, all twelve 5-factor single-generator
exponential decompositions hold with $r = \sqrt{a^2 + b^2 + c^2}$. -/
theorem IsCyclicLieTriple.twelve_forms_exp_linearComb3_exists
    (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) (a b c : ℝ) :
    let V := linearComb3 a b c X Y Z
    let r := paramR a b c
    (∃ p q : ℝ, NormedSpace.exp V =
      NormedSpace.exp (p • Z) * NormedSpace.exp (q • Y) * NormedSpace.exp (r • X) *
        NormedSpace.exp ((-q) • Y) * NormedSpace.exp ((-p) • Z)) ∧
    (∃ p q : ℝ, NormedSpace.exp V =
      NormedSpace.exp (p • Z) * NormedSpace.exp (q • Y) * NormedSpace.exp (r • Z) *
        NormedSpace.exp ((-q) • Y) * NormedSpace.exp ((-p) • Z)) ∧
    (∃ p q : ℝ, NormedSpace.exp V =
      NormedSpace.exp (p • Z) * NormedSpace.exp (q • X) * NormedSpace.exp (r • Y) *
        NormedSpace.exp ((-q) • X) * NormedSpace.exp ((-p) • Z)) ∧
    (∃ p q : ℝ, NormedSpace.exp V =
      NormedSpace.exp (p • Z) * NormedSpace.exp (q • X) * NormedSpace.exp (r • Z) *
        NormedSpace.exp ((-q) • X) * NormedSpace.exp ((-p) • Z)) ∧
    (∃ p q : ℝ, NormedSpace.exp V =
      NormedSpace.exp (p • X) * NormedSpace.exp (q • Z) * NormedSpace.exp (r • Y) *
        NormedSpace.exp ((-q) • Z) * NormedSpace.exp ((-p) • X)) ∧
    (∃ p q : ℝ, NormedSpace.exp V =
      NormedSpace.exp (p • X) * NormedSpace.exp (q • Z) * NormedSpace.exp (r • X) *
        NormedSpace.exp ((-q) • Z) * NormedSpace.exp ((-p) • X)) ∧
    (∃ p q : ℝ, NormedSpace.exp V =
      NormedSpace.exp (p • X) * NormedSpace.exp (q • Y) * NormedSpace.exp (r • Z) *
        NormedSpace.exp ((-q) • Y) * NormedSpace.exp ((-p) • X)) ∧
    (∃ p q : ℝ, NormedSpace.exp V =
      NormedSpace.exp (p • X) * NormedSpace.exp (q • Y) * NormedSpace.exp (r • X) *
        NormedSpace.exp ((-q) • Y) * NormedSpace.exp ((-p) • X)) ∧
    (∃ p q : ℝ, NormedSpace.exp V =
      NormedSpace.exp (p • Y) * NormedSpace.exp (q • X) * NormedSpace.exp (r • Z) *
        NormedSpace.exp ((-q) • X) * NormedSpace.exp ((-p) • Y)) ∧
    (∃ p q : ℝ, NormedSpace.exp V =
      NormedSpace.exp (p • Y) * NormedSpace.exp (q • X) * NormedSpace.exp (r • Y) *
        NormedSpace.exp ((-q) • X) * NormedSpace.exp ((-p) • Y)) ∧
    (∃ p q : ℝ, NormedSpace.exp V =
      NormedSpace.exp (p • Y) * NormedSpace.exp (q • Z) * NormedSpace.exp (r • X) *
        NormedSpace.exp ((-q) • Z) * NormedSpace.exp ((-p) • Y)) ∧
    (∃ p q : ℝ, NormedSpace.exp V =
      NormedSpace.exp (p • Y) * NormedSpace.exp (q • Z) * NormedSpace.exp (r • Y) *
        NormedSpace.exp ((-q) • Z) * NormedSpace.exp ((-p) • Y)) :=
  ⟨by simpa [paramR_def] using h.exists_exp_linearComb3_eq_conj_Z_Y_X_sqrt hκ a b c,
   h.exists_exp_linearComb3_eq_conj_Z_Y_Z_sqrt hκ a b c,
   h.exists_exp_linearComb3_eq_conj_Z_X_Y_sqrt hκ a b c,
   h.exists_exp_linearComb3_eq_conj_Z_X_Z_sqrt hκ a b c,
   h.exists_exp_linearComb3_eq_conj_X_Z_Y_sqrt hκ a b c,
   h.exists_exp_linearComb3_eq_conj_X_Z_X_sqrt hκ a b c,
   h.exists_exp_linearComb3_eq_conj_X_Y_Z_sqrt hκ a b c,
   h.exists_exp_linearComb3_eq_conj_X_Y_X_sqrt hκ a b c,
   h.exists_exp_linearComb3_eq_conj_Y_X_Z_sqrt hκ a b c,
   h.exists_exp_linearComb3_eq_conj_Y_X_Y_sqrt hκ a b c,
   h.exists_exp_linearComb3_eq_conj_Y_Z_X_sqrt hκ a b c,
   h.exists_exp_linearComb3_eq_conj_Y_Z_Y_sqrt hκ a b c⟩

end TableIII

/-! ### Section 4: Disproof of the Printed $-p_2$ Subscript in Table III, Rows 1 and 2 -/

section TableIIIErrata

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {X Y Z : A}

private theorem exp_smul_mul_left_cancel (p : ℝ) (O : A) {U V : A}
    (h : NormedSpace.exp (p • O) * U = NormedSpace.exp (p • O) * V) : U = V := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  calc
    U = NormedSpace.exp ((-p) • O) * (NormedSpace.exp (p • O) * U) := by
      rw [← mul_assoc, exp_neg_smul_mul_exp_smul, one_mul]
    _ = NormedSpace.exp ((-p) • O) * (NormedSpace.exp (p • O) * V) := by rw [h]
    _ = V := by rw [← mul_assoc, exp_neg_smul_mul_exp_smul, one_mul]

private theorem exp_five_mul_cancel_left (p₁ p₂ p₃ p₄ : ℝ) (O₁ O₂ O₃ O₄ : A) {U V : A}
    (h :
      NormedSpace.exp (p₁ • O₁) * NormedSpace.exp (p₂ • O₂) *
          NormedSpace.exp (p₃ • O₃) * NormedSpace.exp (p₄ • O₄) * U =
        NormedSpace.exp (p₁ • O₁) * NormedSpace.exp (p₂ • O₂) *
          NormedSpace.exp (p₃ • O₃) * NormedSpace.exp (p₄ • O₄) * V) :
    U = V := by
  simp only [mul_assoc] at h
  exact exp_smul_mul_left_cancel p₄ O₄
    (exp_smul_mul_left_cancel p₃ O₃
      (exp_smul_mul_left_cancel p₂ O₂
        (exp_smul_mul_left_cancel p₁ O₁ h)))

private theorem exp_neg_paramP2_one_ne_exp_neg_paramP3_one
    (h : IsCyclicLieTriple (1 : ℝ) X Y Z) (hZ : Z ≠ 0) :
    NormedSpace.exp ((-paramP2 1 1 1) • X) ≠ NormedSpace.exp ((-paramP3 1 1 1) • X) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  intro hexp_neg
  have hexp_pos :
      NormedSpace.exp (paramP2 1 1 1 • X) = NormedSpace.exp (paramP3 1 1 1 • X) := by
    apply exp_smul_mul_left_cancel (-paramP2 1 1 1) X
    rw [exp_neg_smul_mul_exp_smul, hexp_neg, exp_neg_smul_mul_exp_smul]
  have htr : expTransform (paramP2 1 1 1) X Y = expTransform (paramP3 1 1 1) X Y := by
    rw [expTransform_def, expTransform_def, hexp_neg, hexp_pos]
  have hp3 : paramP3 1 1 1 = Real.pi / 4 := by
    rw [paramP3_def, inv_one, one_mul, div_self one_ne_zero, Real.arctan_one]
  have hp2 : paramP2 1 1 1 = -(Real.pi / 4) := by
    rw [paramP2_def, inv_one, neg_one_mul, div_self one_ne_zero, Real.arctan_one]
  rw [h.expTransform_X_Y, h.expTransform_X_Y, one_mul, one_mul, hp2, hp3,
    Real.cos_neg, Real.sin_neg, neg_smul, sub_neg_eq_add] at htr
  have hZ2 : ((2 : ℝ) * Real.sin (Real.pi / 4)) • Z = 0 := by
    calc
      ((2 : ℝ) * Real.sin (Real.pi / 4)) • Z
        = (Real.cos (Real.pi / 4) • Y + Real.sin (Real.pi / 4) • Z) -
            (Real.cos (Real.pi / 4) • Y - Real.sin (Real.pi / 4) • Z) := by
          rw [two_mul, add_smul]
          abel
      _ = 0 := sub_eq_zero.mpr htr
  have hsin_pos : 0 < (2 : ℝ) * Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four]
    positivity
  exact hZ ((smul_eq_zero.mp hZ2).resolve_left hsin_pos.ne')

/-- **Disproof of the printed $-p_2$ subscript in Table III, Row 1** (`main.tex` line 470):
for any 3-cyclic Lie triple $(X, Y, Z)$ with $\kappa = 1$ and $Z \neq 0$, at $a = b = c = 1 > 0$,
the printed Table III Row 1 expression
$\mathrm{e}^{p_3 X}\mathrm{e}^{q_3 Z}\mathrm{e}^{r Y}\mathrm{e}^{-q_3 Z}\mathrm{e}^{-p_2 X}$
is strictly distinct from $\mathrm{e}^{X + Y + Z}$. -/
theorem IsCyclicLieTriple.table3_row1_printed_p2_ne_exp
    (h : IsCyclicLieTriple (1 : ℝ) X Y Z) (hZ : Z ≠ 0) :
    NormedSpace.exp (paramP3 1 1 1 • X) *
        NormedSpace.exp (paramQ3 1 1 1 1 • Z) *
        NormedSpace.exp (paramR 1 1 1 • Y) *
        NormedSpace.exp ((-paramQ3 1 1 1 1) • Z) *
        NormedSpace.exp ((-paramP2 1 1 1) • X) ≠
      NormedSpace.exp (linearComb3 (1 : ℝ) 1 1 X Y Z) := by
  rw [h.exp_linearComb3_table3_row1 one_ne_zero 1 zero_lt_one 1]
  intro hEq
  exact exp_neg_paramP2_one_ne_exp_neg_paramP3_one h hZ
    (exp_five_mul_cancel_left _ _ _ _ _ _ _ _ hEq)

/-- **Disproof of the printed $-p_2$ subscript in Table III, Row 2** (`main.tex` line 478):
for any 3-cyclic Lie triple $(X, Y, Z)$ with $\kappa = 1$ and $Z \neq 0$, at $a = b = c = 1 > 0$,
the printed Table III Row 2 expression
$\mathrm{e}^{p_3 X}\mathrm{e}^{q'_3 Z}\mathrm{e}^{r X}\mathrm{e}^{-q'_3 Z}\mathrm{e}^{-p_2 X}$
is strictly distinct from $\mathrm{e}^{X + Y + Z}$. -/
theorem IsCyclicLieTriple.table3_row2_printed_p2_ne_exp
    (h : IsCyclicLieTriple (1 : ℝ) X Y Z) (hZ : Z ≠ 0) :
    NormedSpace.exp (paramP3 1 1 1 • X) *
        NormedSpace.exp (paramQ3' 1 1 1 1 • Z) *
        NormedSpace.exp (paramR 1 1 1 • X) *
        NormedSpace.exp ((-paramQ3' 1 1 1 1) • Z) *
        NormedSpace.exp ((-paramP2 1 1 1) • X) ≠
      NormedSpace.exp (linearComb3 (1 : ℝ) 1 1 X Y Z) := by
  rw [h.exp_linearComb3_table3_row2 one_ne_zero zero_lt_one zero_lt_one 1]
  intro hEq
  exact exp_neg_paramP2_one_ne_exp_neg_paramP3_one h hZ
    (exp_five_mul_cancel_left _ _ _ _ _ _ _ _ hEq)

end TableIIIErrata

end Papers.arxiv_2401_15732
