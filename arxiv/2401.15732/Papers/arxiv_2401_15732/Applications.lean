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

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import Papers.arxiv_2401_15732.TwelveForms

/-!
# Non-Multiplicativity, Concrete Matrix Models, and Gottfried's Spin-Resonance Factorization

This module formalizes Section I Eqs. (1)–(2),
Section II Eq. (8), and concrete physical instantiations of Theorem 1,
Corollary 1, and the Table III Rows 1–2 errata counterexamples on the canonical Lie algebras
$\mathfrak{so}(3) = \mathrm{LieAlgebra.Orthogonal.so}\ (\mathrm{Fin}\ 3)\ \mathbb{R}$ and
spin-$1/2$ / $\mathfrak{su}(2)$ via `TauCeti.pauli` from Kim, Liu, and Klemm,
*An advance in the arithmetic of the Lie groups as an alternative to the forms of the
Campbell-Baker-Hausdorff-Dynkin theorem* (`arXiv:2401.15732v1` / *Physica Scripta* 99, 08219
(2024)).

## Main declarations

* `Papers.arxiv_2401_15732.exists_exp_linearComb2_ne_exp_mul_exp` and
  `IsCyclicLieTriple.exists_exp_linearComb2_ne_exp_mul_exp`: non-multiplicativity of the operator
  exponential $\mathrm{e}^{a X + b Y} \neq \mathrm{e}^{a X}\mathrm{e}^{b Y}$ whenever
  $[X, Y] \neq 0$ (Section II, Eq. (8) `\label{weneed}`).
* `Papers.arxiv_2401_15732.so3X`, `so3Y`, `so3Z`, `so3X_mem_so`, `so3Y_mem_so`, `so3Z_mem_so`,
  `isCyclicLieTriple_so3`: standard rotation generators in `LieAlgebra.Orthogonal.so (Fin 3) ℝ`,
  together with concrete specializations `exists_exp_linearComb2_so3_ne_exp_mul_exp`,
  `exists_exp_linearComb2_so3`, `exists_exp_linearComb3_so3`, and concrete Table III errata
  disproofs `table3_row1_printed_p2_so3_ne_exp` and `table3_row2_printed_p2_so3_ne_exp`.
* `Papers.arxiv_2401_15732.spinHalfX`, `spinHalfY`, `spinHalfZ`, `isCyclicLieTriple_spinHalf`,
  `su2X`, `su2Y`, `su2Z`, `isCyclicLieTriple_su2`: spin-$1/2$ angular-momentum operators ($\kappa =
  \mathrm{i}$) and skew-Hermitian $\mathfrak{su}(2)$ generators ($\kappa = 1$) constructed from
  `TauCeti.pauli`, with direct complex Theorem 1 and Corollary 1 specializations
  `exists_exp_linearComb2_spinHalf` and `exists_exp_linearComb3_spinHalf`.
* `Papers.arxiv_2401_15732.gottfriedTransitionFactorOp`,
  `IsCyclicLieTriple.exists_gottfriedTransitionFactorOp_eq_conj`, `gottfriedTransitionFactor`,
  `gottfriedWaveFunction`, `exists_gottfriedTransitionFactor_eq_conj`,
  `exists_gottfriedWaveFunction_eq_conj`, and `exists_gottfriedTransitionFactor_eq_conj_su2`:
  Gottfried's magnetic-resonance transition exponential and wave function (Section I, Eqs. (1)–(2))
  and their factorizations into single-operator exponentials for arbitrary spin triples and
  concretely for spin-$1/2$.

## Source correspondence

* Section I, Eqs. (1)–(2), lines 130–142 ->
  `gottfriedTransitionFactorOp`, `IsCyclicLieTriple.exists_gottfriedTransitionFactorOp_eq_conj`,
  `gottfriedTransitionFactor`, `gottfriedWaveFunction`,
  `exists_gottfriedTransitionFactor_eq_conj`, `exists_gottfriedWaveFunction_eq_conj`,
  `exists_gottfriedTransitionFactor_eq_conj_su2`.
* Section II, Eq. (8), lines 175–180 ->
  `exists_exp_linearComb2_ne_exp_mul_exp`,
  `IsCyclicLieTriple.exists_exp_linearComb2_ne_exp_mul_exp`,
  `exists_exp_linearComb2_so3_ne_exp_mul_exp`.
* Section III, line 200 (spin matrices with $\kappa = \mathrm{i}$) ->
  `spinHalfX`, `spinHalfY`, `spinHalfZ`, `isCyclicLieTriple_spinHalf`,
  `exists_exp_linearComb2_spinHalf`, `exists_exp_linearComb3_spinHalf`.
* Section IV, Table III Rows 1–2 concrete errata witness ->
  `table3_row1_printed_p2_so3_ne_exp`, `table3_row2_printed_p2_so3_ne_exp`.
-/

public section

namespace Papers.arxiv_2401_15732

/-! ### Section 1: Section II Eq. (8) — Non-Multiplicativity of the Operator Exponential -/

section NonMultiplicativity

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

private theorem lie_eq_zero_of_forall_expTransform_eq
    {O U : A} (h : ∀ t : ℝ, expTransform t O U = U) :
    ⁅O, U⁆ = 0 := by
  have hfun : (fun t : ℝ ↦ expTransform t O U) = fun _ : ℝ ↦ U := funext h
  have hd := deriv_expTransform_zero (𝕂 := ℝ) O U
  rw [hfun, deriv_const] at hd
  exact neg_eq_zero.mp hd.symm

/-- **Section II, Equation (8)** (`\label{weneed}`, line 179):
for any two non-commuting elements $X, Y$ ($[X, Y] \neq 0$) in a complete normed algebra over
$\mathbb{R}$, the exponential of $a X + b Y$ is not multiplicative: there exist scalars
$a, b \in \mathbb{R}$ such that $\mathrm{e}^{a X + b Y} \neq \mathrm{e}^{a X} \mathrm{e}^{b Y}$. -/
theorem exists_exp_linearComb2_ne_exp_mul_exp {X Y : A} (hXY : ⁅X, Y⁆ ≠ 0) :
    ∃ a b : ℝ,
      NormedSpace.exp (linearComb2 a b X Y) ≠
        NormedSpace.exp (a • X) * NormedSpace.exp (b • Y) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  by_contra! hall
  have hFixY :
      ∀ b a : ℝ, expTransform a X (NormedSpace.exp (b • Y)) = NormedSpace.exp (b • Y) := by
    intro b a
    have hlin_neg :
        linearComb2 (-a) b X Y = (-(1 : ℝ)) • linearComb2 a (-b) X Y := by
      rw [linearComb2_def, linearComb2_def, neg_one_smul, neg_add, neg_smul, neg_smul, neg_neg]
    have hlin_pos :
        linearComb2 a (-b) X Y = (1 : ℝ) • linearComb2 a (-b) X Y := (one_smul ℝ _).symm
    have hleft_inv :
        (NormedSpace.exp ((-a) • X) * NormedSpace.exp (b • Y)) *
          (NormedSpace.exp (a • X) * NormedSpace.exp ((-b) • Y)) = 1 := by
      rw [← hall (-a) b, ← hall a (-b), hlin_neg]
      nth_rw 2 [hlin_pos]
      exact exp_neg_smul_mul_exp_smul (1 : ℝ) (linearComb2 a (-b) X Y)
    have hright_inv :
        (NormedSpace.exp (a • X) * NormedSpace.exp ((-b) • Y)) *
          (NormedSpace.exp (b • Y) * NormedSpace.exp ((-a) • X)) = 1 := by
      calc
        (NormedSpace.exp (a • X) * NormedSpace.exp ((-b) • Y)) *
            (NormedSpace.exp (b • Y) * NormedSpace.exp ((-a) • X))
          = NormedSpace.exp (a • X) *
              (NormedSpace.exp ((-b) • Y) * NormedSpace.exp (b • Y)) *
              NormedSpace.exp ((-a) • X) := by
            simp only [mul_assoc]
        _ = 1 := by
            rw [exp_neg_smul_mul_exp_smul, mul_one, exp_smul_mul_exp_neg_smul]
    have hinv_eq :
        NormedSpace.exp ((-a) • X) * NormedSpace.exp (b • Y) =
          NormedSpace.exp (b • Y) * NormedSpace.exp ((-a) • X) := by
      calc
        NormedSpace.exp ((-a) • X) * NormedSpace.exp (b • Y)
          = (NormedSpace.exp ((-a) • X) * NormedSpace.exp (b • Y)) *
              ((NormedSpace.exp (a • X) * NormedSpace.exp ((-b) • Y)) *
                (NormedSpace.exp (b • Y) * NormedSpace.exp ((-a) • X))) := by
            rw [hright_inv, mul_one]
        _ = ((NormedSpace.exp ((-a) • X) * NormedSpace.exp (b • Y)) *
              (NormedSpace.exp (a • X) * NormedSpace.exp ((-b) • Y))) *
              (NormedSpace.exp (b • Y) * NormedSpace.exp ((-a) • X)) := by
            simp only [mul_assoc]
        _ = NormedSpace.exp (b • Y) * NormedSpace.exp ((-a) • X) := by
            rw [hleft_inv, one_mul]
    rw [expTransform_def, hinv_eq, mul_assoc, exp_neg_smul_mul_exp_smul, mul_one]
  have hFixX : ∀ b : ℝ, expTransform b Y X = X := by
    intro b
    have hcomm := lie_eq_zero_of_forall_expTransform_eq (hFixY b)
    have hmul : X * NormedSpace.exp (b • Y) = NormedSpace.exp (b • Y) * X :=
      sub_eq_zero.mp (by simpa [Ring.lie_def] using hcomm)
    rw [expTransform_def, mul_assoc, hmul, ← mul_assoc, exp_neg_smul_mul_exp_smul, one_mul]
  have hYX : ⁅Y, X⁆ = 0 := lie_eq_zero_of_forall_expTransform_eq hFixX
  apply hXY
  have hswap : ⁅X, Y⁆ = -⁅Y, X⁆ := by
    rw [Ring.lie_def, Ring.lie_def]
    abel
  rw [hswap, hYX, neg_zero]

/-- **Section II, Equation (8) for any non-degenerate 3-cyclic Lie triple** (`\label{weneed}`,
line 179):
if $(X, Y, Z)$ is a 3-cyclic Lie triple with $\kappa \neq 0$ and $Z \neq 0$, then there exist
$a, b \in \mathbb{R}$ such that $\mathrm{e}^{a X + b Y} \neq \mathrm{e}^{a X} \mathrm{e}^{b Y}$. -/
theorem IsCyclicLieTriple.exists_exp_linearComb2_ne_exp_mul_exp
    {κ : ℝ} {X Y Z : A} (h : IsCyclicLieTriple κ X Y Z) (hκ : κ ≠ 0) (hZ : Z ≠ 0) :
    ∃ a b : ℝ,
      NormedSpace.exp (linearComb2 a b X Y) ≠
        NormedSpace.exp (a • X) * NormedSpace.exp (b • Y) := by
  apply Papers.arxiv_2401_15732.exists_exp_linearComb2_ne_exp_mul_exp
  rw [h.lie_xy]
  exact smul_ne_zero hκ hZ

end NonMultiplicativity

/-! ### Section 2: Concrete $\mathfrak{so}(3)$ Model in `LieAlgebra.Orthogonal.so (Fin 3) ℝ` -/

section SO3Model

open scoped Matrix.Norms.Operator

/-- Standard $\mathfrak{so}(3)$ rotation generator $L_x \in M_3(\mathbb{R})$. -/
def so3X : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0; 0, 0, -1; 0, 1, 0]

/-- Standard $\mathfrak{so}(3)$ rotation generator $L_y \in M_3(\mathbb{R})$. -/
def so3Y : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 1; 0, 0, 0; -1, 0, 0]

/-- Standard $\mathfrak{so}(3)$ rotation generator $L_z \in M_3(\mathbb{R})$. -/
def so3Z : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -1, 0; 1, 0, 0; 0, 0, 0]

/-- Definitional expansion of `so3X`. -/
theorem so3X_def : so3X = !![0, 0, 0; 0, 0, -1; 0, 1, 0] := by rfl

/-- Definitional expansion of `so3Y`. -/
theorem so3Y_def : so3Y = !![0, 0, 1; 0, 0, 0; -1, 0, 0] := by rfl

/-- Definitional expansion of `so3Z`. -/
theorem so3Z_def : so3Z = !![0, -1, 0; 1, 0, 0; 0, 0, 0] := by rfl

/-- `so3X` belongs to the canonical Mathlib Lie algebra `LieAlgebra.Orthogonal.so (Fin 3) ℝ`. -/
theorem so3X_mem_so : so3X ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ := by
  rw [LieAlgebra.Orthogonal.mem_so, so3X_def]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- `so3Y` belongs to the canonical Mathlib Lie algebra `LieAlgebra.Orthogonal.so (Fin 3) ℝ`. -/
theorem so3Y_mem_so : so3Y ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ := by
  rw [LieAlgebra.Orthogonal.mem_so, so3Y_def]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- `so3Z` belongs to the canonical Mathlib Lie algebra `LieAlgebra.Orthogonal.so (Fin 3) ℝ`. -/
theorem so3Z_mem_so : so3Z ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ := by
  rw [LieAlgebra.Orthogonal.mem_so, so3Z_def]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- The standard $\mathfrak{so}(3)$ generators form a 3-cyclic Lie triple with $\kappa = 1$. -/
theorem isCyclicLieTriple_so3 : IsCyclicLieTriple (1 : ℝ) so3X so3Y so3Z := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [Ring.lie_def, so3X_def, so3Y_def, so3Z_def]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_three])

/-- The $\mathfrak{so}(3)$ generator `so3Z` is nonzero (standing non-vacuity witness). -/
theorem so3Z_ne_zero : so3Z ≠ 0 := by
  intro h
  have h10 : so3Z 1 0 = (0 : Matrix (Fin 3) (Fin 3) ℝ) 1 0 := congrFun (congrFun h 1) 0
  norm_num [so3Z_def] at h10

/-- **Section II, Equation (8) on $\mathfrak{so}(3)$** (`\label{weneed}`, line 179):
for the concrete 3D rotation generators $L_x, L_y \in \mathfrak{so}(3) \subset M_3(\mathbb{R})$,
there exist $a, b \in \mathbb{R}$ such that
$\mathrm{e}^{a L_x + b L_y} \neq \mathrm{e}^{a L_x} \mathrm{e}^{b L_y}$. -/
theorem exists_exp_linearComb2_so3_ne_exp_mul_exp :
    ∃ a b : ℝ,
      NormedSpace.exp (linearComb2 a b so3X so3Y) ≠
        NormedSpace.exp (a • so3X) * NormedSpace.exp (b • so3Y) :=
  isCyclicLieTriple_so3.exists_exp_linearComb2_ne_exp_mul_exp one_ne_zero so3Z_ne_zero

/-- **Theorem 1 specialized to $\mathfrak{so}(3)$** (Section III, lines 212–218):
for any $a, b \in \mathbb{R}$, there exists $p \in \mathbb{R}$ such that
$\mathrm{e}^{a L_x + b L_y} =
\mathrm{e}^{p L_z} \mathrm{e}^{\sqrt{a^2 + b^2} L_x} \mathrm{e}^{-p L_z}$. -/
theorem exists_exp_linearComb2_so3 (a b : ℝ) :
    ∃ p : ℝ,
      NormedSpace.exp (linearComb2 a b so3X so3Y) =
        NormedSpace.exp (p • so3Z) *
          NormedSpace.exp (Real.sqrt (a ^ 2 + b ^ 2) • so3X) *
          NormedSpace.exp ((-p) • so3Z) :=
  isCyclicLieTriple_so3.exists_exp_linearComb2_eq_conj_Z_X_sqrt one_ne_zero a b

/-- **Corollary 1 (`Corollary III.1.1`) specialized to $\mathfrak{so}(3)$** (Section III,
Eq. (27) `\label{corollary}`):
for any $a, b, c \in \mathbb{R}$, there exist $p_1, q_1 \in \mathbb{R}$ such that
$\mathrm{e}^{a L_x + b L_y + c L_z} =
\mathrm{e}^{p_1 L_z} \mathrm{e}^{q_1 L_y} \mathrm{e}^{r L_x}
\mathrm{e}^{-q_1 L_y} \mathrm{e}^{-p_1 L_z}$. -/
theorem exists_exp_linearComb3_so3 (a b c : ℝ) :
    ∃ p₁ q₁ : ℝ,
      NormedSpace.exp (linearComb3 a b c so3X so3Y so3Z) =
        NormedSpace.exp (p₁ • so3Z) * NormedSpace.exp (q₁ • so3Y) *
          NormedSpace.exp (paramR a b c • so3X) *
          NormedSpace.exp ((-q₁) • so3Y) * NormedSpace.exp ((-p₁) • so3Z) := by
  rw [paramR_def]
  exact isCyclicLieTriple_so3.exists_exp_linearComb3_eq_conj_Z_Y_X_sqrt one_ne_zero a b c

/-- Concrete counterexample on $\mathfrak{so}(3)$ demonstrating that the printed $-p_2$ subscript
in Table III, Row 1 (`main.tex` line 470) fails at $a = b = c = 1$. -/
theorem table3_row1_printed_p2_so3_ne_exp :
    NormedSpace.exp (paramP3 1 1 1 • so3X) *
        NormedSpace.exp (paramQ3 1 1 1 1 • so3Z) *
        NormedSpace.exp (paramR 1 1 1 • so3Y) *
        NormedSpace.exp ((-paramQ3 1 1 1 1) • so3Z) *
        NormedSpace.exp ((-paramP2 1 1 1) • so3X) ≠
      NormedSpace.exp (linearComb3 (1 : ℝ) 1 1 so3X so3Y so3Z) :=
  isCyclicLieTriple_so3.table3_row1_printed_p2_ne_exp so3Z_ne_zero

/-- Concrete counterexample on $\mathfrak{so}(3)$ demonstrating that the printed $-p_2$ subscript
in Table III, Row 2 (`main.tex` line 478) fails at $a = b = c = 1$. -/
theorem table3_row2_printed_p2_so3_ne_exp :
    NormedSpace.exp (paramP3 1 1 1 • so3X) *
        NormedSpace.exp (paramQ3' 1 1 1 1 • so3Z) *
        NormedSpace.exp (paramR 1 1 1 • so3X) *
        NormedSpace.exp ((-paramQ3' 1 1 1 1) • so3Z) *
        NormedSpace.exp ((-paramP2 1 1 1) • so3X) ≠
      NormedSpace.exp (linearComb3 (1 : ℝ) 1 1 so3X so3Y so3Z) :=
  isCyclicLieTriple_so3.table3_row2_printed_p2_ne_exp so3Z_ne_zero

end SO3Model

/-! ### Section 3: Concrete Spin-$1/2$ and $\mathfrak{su}(2)$ Models via `TauCeti.pauli` -/

section SpinHalfAndSU2Model

open scoped Matrix.Norms.Operator

/-- Spin-$1/2$ operator $J_x = \frac{1}{2}\sigma_x$ built from `TauCeti.pauli`
(Section I, Eqs. (1)–(2); Section III, line 200). -/
noncomputable def spinHalfX : Matrix (Fin 2) (Fin 2) ℂ :=
  ((2 : ℂ)⁻¹) • TauCeti.pauli ![1, 0, 0]

/-- Spin-$1/2$ operator $J_y = \frac{1}{2}\sigma_y$ built from `TauCeti.pauli`
(Section I, Eqs. (1)–(2); Section III, line 200). -/
noncomputable def spinHalfY : Matrix (Fin 2) (Fin 2) ℂ :=
  ((2 : ℂ)⁻¹) • TauCeti.pauli ![0, 1, 0]

/-- Spin-$1/2$ operator $J_z = \frac{1}{2}\sigma_z$ built from `TauCeti.pauli`
(Section I, Eqs. (1)–(2); Section III, line 200). -/
noncomputable def spinHalfZ : Matrix (Fin 2) (Fin 2) ℂ :=
  ((2 : ℂ)⁻¹) • TauCeti.pauli ![0, 0, 1]

/-- Definitional expansion of `spinHalfX`. -/
theorem spinHalfX_def : spinHalfX = ((2 : ℂ)⁻¹) • TauCeti.pauli ![1, 0, 0] := by rfl

/-- Definitional expansion of `spinHalfY`. -/
theorem spinHalfY_def : spinHalfY = ((2 : ℂ)⁻¹) • TauCeti.pauli ![0, 1, 0] := by rfl

/-- Definitional expansion of `spinHalfZ`. -/
theorem spinHalfZ_def : spinHalfZ = ((2 : ℂ)⁻¹) • TauCeti.pauli ![0, 0, 1] := by rfl

/-- Explicit matrix entries of $J_x = \frac{1}{2}\sigma_x$. -/
theorem spinHalfX_eq_matrix :
    spinHalfX = !![(0 : ℂ), (2 : ℂ)⁻¹; (2 : ℂ)⁻¹, (0 : ℂ)] := by
  rw [spinHalfX_def, TauCeti.pauli_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit matrix entries of $J_y = \frac{1}{2}\sigma_y$. -/
theorem spinHalfY_eq_matrix :
    spinHalfY = !![(0 : ℂ), -((2 : ℂ)⁻¹ * Complex.I); (2 : ℂ)⁻¹ * Complex.I, (0 : ℂ)] := by
  rw [spinHalfY_def, TauCeti.pauli_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit matrix entries of $J_z = \frac{1}{2}\sigma_z$. -/
theorem spinHalfZ_eq_matrix :
    spinHalfZ = !![(2 : ℂ)⁻¹, (0 : ℂ); (0 : ℂ), -(2 : ℂ)⁻¹] := by
  rw [spinHalfZ_def, TauCeti.pauli_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma lie_half_pauli (x y : Fin 3 → ℝ) :
    ⁅((2 : ℂ)⁻¹) • TauCeti.pauli x, ((2 : ℂ)⁻¹) • TauCeti.pauli y⁆ =
      Complex.I • (((2 : ℂ)⁻¹) • TauCeti.pauli (crossProduct x y)) := by
  rw [Ring.lie_def, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc, ← smul_sub, ← smul_sub, TauCeti.pauli_mul_sub_mul_pauli, smul_smul,
    smul_smul, smul_smul]
  congr 1
  ring

/-- The spin-$1/2$ angular-momentum operators $(J_x, J_y, J_z)$ form a 3-cyclic Lie triple over
$\mathbb{C}$ with structure constant $\kappa = \mathrm{i}$ (Section III, line 200):
$[J_x, J_y] = \mathrm{i} J_z$, $[J_y, J_z] = \mathrm{i} J_x$, $[J_z, J_x] = \mathrm{i} J_y$. -/
theorem isCyclicLieTriple_spinHalf :
    IsCyclicLieTriple Complex.I spinHalfX spinHalfY spinHalfZ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [spinHalfX_def, spinHalfY_def, spinHalfZ_def, lie_half_pauli]
    have h : crossProduct (![1, 0, 0] : Fin 3 → ℝ) ![0, 1, 0] = ![0, 0, 1] := by
      ext i
      fin_cases i <;> simp [crossProduct]
    rw [h]
  · rw [spinHalfY_def, spinHalfZ_def, spinHalfX_def, lie_half_pauli]
    have h : crossProduct (![0, 1, 0] : Fin 3 → ℝ) ![0, 0, 1] = ![1, 0, 0] := by
      ext i
      fin_cases i <;> simp [crossProduct]
    rw [h]
  · rw [spinHalfZ_def, spinHalfX_def, spinHalfY_def, lie_half_pauli]
    have h : crossProduct (![0, 0, 1] : Fin 3 → ℝ) ![1, 0, 0] = ![0, 1, 0] := by
      ext i
      fin_cases i <;> simp [crossProduct]
    rw [h]

/-- The spin-$1/2$ operator `spinHalfZ` is nonzero. -/
theorem spinHalfZ_ne_zero : spinHalfZ ≠ 0 := by
  intro h
  have h00 : spinHalfZ 0 0 = (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := congrFun (congrFun h 0) 0
  rw [spinHalfZ_eq_matrix] at h00
  norm_num at h00

/-- **Complex Theorem 1 specialized to spin-$1/2$ ($\kappa = \mathrm{i}$)** (Section III,
line 200): for any $a, b \in \mathbb{R}$, there exists $p \in \mathbb{C}$ such that
$\mathrm{e}^{a J_x + b J_y} =
\mathrm{e}^{p J_z} \mathrm{e}^{\sqrt{a^2 + b^2} J_x} \mathrm{e}^{-p J_z}$. -/
theorem exists_exp_linearComb2_spinHalf (a b : ℝ) :
    ∃ p : ℂ,
      NormedSpace.exp (linearComb2 (a : ℂ) (b : ℂ) spinHalfX spinHalfY) =
        NormedSpace.exp (p • spinHalfZ) *
          NormedSpace.exp ((Real.sqrt (a ^ 2 + b ^ 2) : ℂ) • spinHalfX) *
          NormedSpace.exp ((-p) • spinHalfZ) :=
  isCyclicLieTriple_spinHalf.exists_exp_linearComb2_eq_conj_Z_X_complex Complex.I_ne_zero a b

/-- **Complex Corollary 1 specialized to spin-$1/2$ ($\kappa = \mathrm{i}$)** (Section III,
line 200 and Eq. (27)): for any $a, b, c \in \mathbb{R}$, there exist $p_1, q_1 \in \mathbb{C}$
such that $\mathrm{e}^{a J_x + b J_y + c J_z} =
\mathrm{e}^{p_1 J_z} \mathrm{e}^{q_1 J_y} \mathrm{e}^{r J_x}
\mathrm{e}^{-q_1 J_y} \mathrm{e}^{-p_1 J_z}$. -/
theorem exists_exp_linearComb3_spinHalf (a b c : ℝ) :
    ∃ p₁ q₁ : ℂ,
      NormedSpace.exp (linearComb3 (a : ℂ) (b : ℂ) (c : ℂ) spinHalfX spinHalfY spinHalfZ) =
        NormedSpace.exp (p₁ • spinHalfZ) * NormedSpace.exp (q₁ • spinHalfY) *
          NormedSpace.exp ((paramR a b c : ℂ) • spinHalfX) *
          NormedSpace.exp ((-q₁) • spinHalfY) * NormedSpace.exp ((-p₁) • spinHalfZ) := by
  rw [paramR_def]
  exact isCyclicLieTriple_spinHalf.exists_exp_linearComb3_eq_conj_Z_Y_X_complex
    Complex.I_ne_zero a b c

/-- Real-parameterized $\mathfrak{su}(2)$ generator $X_{\mathfrak{su}(2)} = -\mathrm{i} J_x$. -/
noncomputable def su2X : Matrix (Fin 2) (Fin 2) ℂ :=
  (-Complex.I) • spinHalfX

/-- Real-parameterized $\mathfrak{su}(2)$ generator $Y_{\mathfrak{su}(2)} = -\mathrm{i} J_y$. -/
noncomputable def su2Y : Matrix (Fin 2) (Fin 2) ℂ :=
  (-Complex.I) • spinHalfY

/-- Real-parameterized $\mathfrak{su}(2)$ generator $Z_{\mathfrak{su}(2)} = -\mathrm{i} J_z$. -/
noncomputable def su2Z : Matrix (Fin 2) (Fin 2) ℂ :=
  (-Complex.I) • spinHalfZ

/-- Definitional expansion of `su2X`. -/
theorem su2X_def : su2X = (-Complex.I) • spinHalfX := by rfl

/-- Definitional expansion of `su2Y`. -/
theorem su2Y_def : su2Y = (-Complex.I) • spinHalfY := by rfl

/-- Definitional expansion of `su2Z`. -/
theorem su2Z_def : su2Z = (-Complex.I) • spinHalfZ := by rfl

/-- The skew-Hermitian $\mathfrak{su}(2)$ generators $(-\mathrm{i} J_x, -\mathrm{i} J_y,
-\mathrm{i} J_z)$ form a 3-cyclic Lie triple over $\mathbb{R}$ with structure constant
$\kappa = 1$. -/
theorem isCyclicLieTriple_su2 : IsCyclicLieTriple (1 : ℝ) su2X su2Y su2Z := by
  have hC : IsCyclicLieTriple (1 : ℂ) su2X su2Y su2Z := by
    have hsmul := isCyclicLieTriple_spinHalf.smul (-Complex.I)
    have hc : (-Complex.I) * Complex.I = (1 : ℂ) := by simp
    simpa only [hc, su2X_def, su2Y_def, su2Z_def] using hsmul
  refine ⟨?_, ?_, ?_⟩
  · simpa only [one_smul] using hC.lie_xy
  · simpa only [one_smul] using hC.lie_yz
  · simpa only [one_smul] using hC.lie_zx

/-- The $\mathfrak{su}(2)$ generator `su2Z` is nonzero. -/
theorem su2Z_ne_zero : su2Z ≠ 0 := by
  rw [su2Z_def]
  exact smul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) spinHalfZ_ne_zero

end SpinHalfAndSU2Model

/-! ### Section 4: Section I Eqs. (1)–(2) — Gottfried's Magnetic-Resonance Factorization -/

section Gottfried

open scoped Matrix.Norms.Operator

/-- Abstract operator form of Gottfried's magnetic-resonance transition factor
$\mathrm{e}^{-\mathrm{i}[(\omega - \Omega) J_z - \lambda\Omega J_x] t}$ from Section I,
Eqs. (1)–(2) (`\label{gottfriedfunction}`, lines 130–142), defined for any
operators $J_x, J_z$ in a normed $\mathbb{C}$-algebra. -/
noncomputable def gottfriedTransitionFactorOp
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (ω Ω lam t : ℝ) (Jx Jz : A) : A :=
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  NormedSpace.exp
    (linearComb2 ((-Complex.I) * (((ω - Ω) * t : ℝ) : ℂ))
      ((-Complex.I) * ((-(lam * Ω * t) : ℝ) : ℂ)) Jz Jx)

/-- Definitional expansion of `gottfriedTransitionFactorOp`. -/
theorem gottfriedTransitionFactorOp_def
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (ω Ω lam t : ℝ) (Jx Jz : A) :
    gottfriedTransitionFactorOp ω Ω lam t Jx Jz =
      let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
      NormedSpace.exp
        (linearComb2 ((-Complex.I) * (((ω - Ω) * t : ℝ) : ℂ))
          ((-Complex.I) * ((-(lam * Ω * t) : ℝ) : ℂ)) Jz Jx) := by rfl

/-- **Factorization of Gottfried's transition exponential for arbitrary spin operators**
(Section I, Eqs. (1)–(2)):
for any angular-momentum triple $(J_x, J_y, J_z)$ satisfying $[J_i, J_j] = \mathrm{i}\epsilon_{ijk}
J_k$ (`IsCyclicLieTriple Complex.I Jx Jy Jz`) and any real parameters $\omega, \Omega, \lambda, t$,
there exists $p \in \mathbb{C}$ (in fact $p = -\mathrm{i}\theta$ for a real angle $\theta$) such
that
$$\mathrm{e}^{-\mathrm{i}[(\omega - \Omega) J_z - \lambda\Omega J_x] t} =
\mathrm{e}^{p J_y}\,
\mathrm{e}^{-\mathrm{i}\sqrt{((\omega - \Omega)t)^2 + (-\lambda\Omega t)^2}\, J_z}\,
\mathrm{e}^{-p J_y}.$$ -/
theorem IsCyclicLieTriple.exists_gottfriedTransitionFactorOp_eq_conj
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {Jx Jy Jz : A} (h : IsCyclicLieTriple Complex.I Jx Jy Jz) (ω Ω lam t : ℝ) :
    let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
    ∃ p : ℂ,
      gottfriedTransitionFactorOp ω Ω lam t Jx Jz =
        NormedSpace.exp (p • Jy) *
          NormedSpace.exp
            (((-Complex.I) * (Real.sqrt (((ω - Ω) * t) ^ 2 + (-(lam * Ω * t)) ^ 2) : ℂ)) • Jz) *
          NormedSpace.exp ((-p) • Jy) := by
  rw [gottfriedTransitionFactorOp_def]
  exact h.perm_zxy.exists_exp_linearComb2_eq_conj_Z_X_smul_complex Complex.I_ne_zero (-Complex.I)
    ((ω - Ω) * t) (-(lam * Ω * t))

/-- Concrete spin-$1/2$ transition exponential
$\mathrm{e}^{-\mathrm{i}[(\omega - \Omega)\bm{J}_z - \lambda\Omega\bm{J}_x]t}$ from Section I,
Eqs. (1)–(2) (`\label{gottfriedfunction}`, lines 130–142). -/
noncomputable def gottfriedTransitionFactor (ω Ω lam t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  gottfriedTransitionFactorOp ω Ω lam t spinHalfX spinHalfZ

/-- Definitional expansion of `gottfriedTransitionFactor`. -/
theorem gottfriedTransitionFactor_def (ω Ω lam t : ℝ) :
    gottfriedTransitionFactor ω Ω lam t =
      gottfriedTransitionFactorOp ω Ω lam t spinHalfX spinHalfZ := by rfl

/-- Gottfried's time-evolved magnetic-resonance spin-$1/2$ wave function (Section I, Eq. (1)
`\label{gottfriedfunction}`, lines 130–136):
$\Psi(t) = \mathrm{e}^{\mathrm{i}\omega t \bm{J}_z}
\mathrm{e}^{-\mathrm{i}[(\omega - \Omega)\bm{J}_z - \lambda\Omega\bm{J}_x]t} \Psi(0)$. -/
noncomputable def gottfriedWaveFunction (ω Ω lam t : ℝ) (ψ₀ : Fin 2 → ℂ) : Fin 2 → ℂ :=
  (NormedSpace.exp ((Complex.I * ((ω * t : ℝ) : ℂ)) • spinHalfZ) *
    gottfriedTransitionFactor ω Ω lam t).mulVec ψ₀

/-- Definitional expansion of `gottfriedWaveFunction`. -/
theorem gottfriedWaveFunction_def (ω Ω lam t : ℝ) (ψ₀ : Fin 2 → ℂ) :
    gottfriedWaveFunction ω Ω lam t ψ₀ =
      (NormedSpace.exp ((Complex.I * ((ω * t : ℝ) : ℂ)) • spinHalfZ) *
        gottfriedTransitionFactor ω Ω lam t).mulVec ψ₀ := by rfl

/-- Equivalence between Gottfried's spin-$1/2$ transition exponential and the real-parameterized
$\mathfrak{su}(2)$ linear combination `linearComb2 ((ω - Ω) * t) (-(lam * Ω * t)) su2Z su2X`. -/
theorem gottfriedTransitionFactor_eq_exp_linearComb2 (ω Ω lam t : ℝ) :
    gottfriedTransitionFactor ω Ω lam t =
      NormedSpace.exp (linearComb2 ((ω - Ω) * t) (-(lam * Ω * t)) su2Z su2X) := by
  rw [gottfriedTransitionFactor_def, gottfriedTransitionFactorOp_def, linearComb2_def,
    linearComb2_def, su2Z_def, su2X_def]
  congr 1
  simp only [← smul_assoc, Complex.real_smul]
  congr 1 <;> (congr 1; ring)

/-- **Factorization of Gottfried's spin-$1/2$ transition exponential directly in terms of
$(J_x, J_y, J_z)$** (Section I, Eqs. (1)–(2)): for all $\omega, \Omega, \lambda, t \in \mathbb{R}$,
there exists $p \in \mathbb{C}$ such that
$$\mathrm{e}^{-\mathrm{i}[(\omega - \Omega) J_z - \lambda\Omega J_x] t} =
\mathrm{e}^{p J_y}\,
\mathrm{e}^{-\mathrm{i}\sqrt{((\omega - \Omega)t)^2 + (-\lambda\Omega t)^2}\, J_z}\,
\mathrm{e}^{-p J_y}.$$ -/
theorem exists_gottfriedTransitionFactor_eq_conj (ω Ω lam t : ℝ) :
    ∃ p : ℂ,
      gottfriedTransitionFactor ω Ω lam t =
        NormedSpace.exp (p • spinHalfY) *
          NormedSpace.exp
            (((-Complex.I) * (Real.sqrt (((ω - Ω) * t) ^ 2 + (-(lam * Ω * t)) ^ 2) : ℂ)) •
              spinHalfZ) *
          NormedSpace.exp ((-p) • spinHalfY) :=
  isCyclicLieTriple_spinHalf.exists_gottfriedTransitionFactorOp_eq_conj ω Ω lam t

/-- **Factorized form of Gottfried's magnetic-resonance spin-$1/2$ wave function**
(Section I, Eqs. (1)–(2)):
substituting the single-operator exponential factorization of the transition factor into $\Psi(t)$
yields
$$\Psi(t) = \mathrm{e}^{\mathrm{i}\omega t J_z}\, \mathrm{e}^{p J_y}\,
\mathrm{e}^{-\mathrm{i}\sqrt{((\omega - \Omega)t)^2 + (-\lambda\Omega t)^2}\, J_z}\,
\mathrm{e}^{-p J_y}\, \Psi(0).$$ -/
theorem exists_gottfriedWaveFunction_eq_conj (ω Ω lam t : ℝ) (ψ₀ : Fin 2 → ℂ) :
    ∃ p : ℂ,
      gottfriedWaveFunction ω Ω lam t ψ₀ =
        (NormedSpace.exp ((Complex.I * ((ω * t : ℝ) : ℂ)) • spinHalfZ) *
          (NormedSpace.exp (p • spinHalfY) *
            NormedSpace.exp
              (((-Complex.I) * (Real.sqrt (((ω - Ω) * t) ^ 2 + (-(lam * Ω * t)) ^ 2) : ℂ)) •
                spinHalfZ) *
            NormedSpace.exp ((-p) • spinHalfY))).mulVec ψ₀ := by
  obtain ⟨p, hp⟩ := exists_gottfriedTransitionFactor_eq_conj ω Ω lam t
  exact ⟨p, by rw [gottfriedWaveFunction_def, hp]⟩

/-- **Factorization of Gottfried's spin-$1/2$ transition exponential via real-parameterized
$\mathfrak{su}(2)$ generators** (Section I, Eqs. (1)–(2)):
for all $\omega, \Omega, \lambda, t \in \mathbb{R}$, there exists a real angle $p \in \mathbb{R}$
such that
$\mathrm{e}^{-\mathrm{i}[(\omega - \Omega)J_z - \lambda\Omega J_x]t} =
\mathrm{e}^{p Y_{\mathfrak{su}(2)}}
\mathrm{e}^{\sqrt{((\omega - \Omega)t)^2 + (-\lambda\Omega t)^2} Z_{\mathfrak{su}(2)}}
\mathrm{e}^{-p Y_{\mathfrak{su}(2)}}$. -/
theorem exists_gottfriedTransitionFactor_eq_conj_su2 (ω Ω lam t : ℝ) :
    ∃ p : ℝ,
      gottfriedTransitionFactor ω Ω lam t =
        NormedSpace.exp (p • su2Y) *
          NormedSpace.exp
            (Real.sqrt (((ω - Ω) * t) ^ 2 + (-(lam * Ω * t)) ^ 2) • su2Z) *
          NormedSpace.exp ((-p) • su2Y) := by
  rw [gottfriedTransitionFactor_eq_exp_linearComb2]
  exact isCyclicLieTriple_su2.perm_zxy.exists_exp_linearComb2_eq_conj_Z_X_sqrt one_ne_zero
    ((ω - Ω) * t) (-(lam * Ω * t))

end Gottfried

end Papers.arxiv_2401_15732
