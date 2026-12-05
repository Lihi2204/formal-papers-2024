module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elija Perrier, Christopher S. Jackson,
   "Solving the $KP$ problem with the Global Cartan Decomposition", arXiv:2404.02358 (v1),
   https://arxiv.org/abs/2404.02358v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2404_02358.ConstantThetaControl
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import TauCeti.RepresentationTheory.SU2.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# $SU(2)$ Time-Optimal Quantum Control via Global Cartan Decomposition

This module formalizes the $SU(2) / S(U(1) \times U(1))$ time-optimal control solution of
`arXiv:2404.02358v1` (`main.tex`, Section 3.1):

1. **Angular momentum generators `su2J`**: Pauli spin-$1/2$ generators $J_k = \frac{1}{2}\sigma_k$
   via `TauCeti.pauli`, Hermiticity, tracelessness, $\mathfrak{su}(2)$ membership, commutation
   relations, and Killing/trace-form orthonormality.
2. **Cartan conjugation and symmetric decomposition**: $S = e^{-i J_z \pi} = \mathrm{diag}(-i, i)$,
   the involutive Lie automorphism $\sigma(X) = S X S^\dagger$ on `su (Fin 2)`, the symmetric
   pair `(su2K, su2P)` with `[su2P, su2P] = su2K`, and the $KAK$ Cartan projection.
3. **Adjoint trigonometry and Maurer--Cartan splitting**: explicit $\cos(\mathrm{ad}_\Theta)$ and
   $\sin(\mathrm{ad}_\Theta)$ actions on $i J_z$, Euler-angle Maurer--Cartan derivative, and the
   subRiemannian line element $(\dot\psi + \dot\phi\cos\theta)^2 + \dot\theta^2 +
   (\dot\phi\sin\theta)^2$.
4. **Commutant, winding minimization, optimal trajectory, and Boozer bridge**: Pauli matrix
   exponentials, commutant characterization $M = \{\pm I\}$ ($\phi = 2\pi n$), $n = 1$ optimality,
   exact time-optimal $KAK$ trajectory synthesizing $e^{2\eta i J_z}$, Boozer (2012) recovery, and
   non-vacuity of `ConstantThetaOptimalityConjecture` on `su(2)`.

## Main declarations

* `Papers.arxiv_2404_02358.su2J`, `su2CartanS`, `su2CartanSUnit`, `su2K`, `su2P`
* `Papers.arxiv_2404_02358.su2_isSymmetricDecomposition`, `su2_bracketSpan_eq_top`
* `Papers.arxiv_2404_02358.su2_kak_cartanProj`
* `Papers.arxiv_2404_02358.su2_adCos`, `su2_I_smul_adSin`
* `Papers.arxiv_2404_02358.hasDerivAt_su2_kak_maurerCartan`, `su2_lineElement`
* `Papers.arxiv_2404_02358.su2_commutant_iff`, `su2_winding_min_n_one`
* `Papers.arxiv_2404_02358.su2OptimalTime`, `su2OptimalTurnRate`, `su2OptimalTheta`
* `Papers.arxiv_2404_02358.su2OptimalKAK_spec`, `su2_boozer_bridge`
* `Papers.arxiv_2404_02358.nonvacuous_constantThetaOptimalityConjecture_su2`

## Source correspondence

Formalizes Section 3.1 (`L445-L695`, ) of `arXiv:2404.02358v1`
(`main.tex`).

## Formalization Notes

* Line 629 writes $\sin^2\theta = (1 - \eta / (n\pi))^2 = \dots$, omitting `1 -` before
  `(1 - \eta / (n\pi))^2` (the intermediate equality for `sin^2 θ` holds with `1 -`).
* Line 649 writes `H(t) = Ω e^{-i J_z λ t / 2} J_x e^{i J_z λ t / 2}`, which has a factor of
  `1/2` in the exponent when `J_z = σ_z / 2`; using `e^{-i J_z λ t}` (line 645) gives
  `Ω (cos(λ t) J_x + sin(λ t) J_y)` (line 679).
-/

public section

open Complex NormedSpace Topology
open scoped Matrix BigOperators

namespace Papers.arxiv_2404_02358

/-! ### 1. Angular Momentum Generators `su2J` -/

section AngularMomentum

/-- Spin-$1/2$ angular momentum generators $J_k = \frac{1}{2}\sigma_k$ for `k : Fin 3`
(`main.tex` L446), constructed from `TauCeti.pauli`. -/
noncomputable def su2J (k : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((2 : ℝ)⁻¹ : ℝ) • TauCeti.pauli (Pi.single k 1)

/-- Definitional formula for `su2J`. -/
theorem su2J_def (k : Fin 3) :
    su2J k = ((2 : ℝ)⁻¹ : ℝ) • TauCeti.pauli (Pi.single k 1) := by rfl

/-- Entrywise evaluation of `su2J`. -/
@[simp, grind =]
theorem su2J_apply (k : Fin 3) (i j : Fin 2) :
    su2J k i j = ((2 : ℂ)⁻¹) * TauCeti.pauli (Pi.single k 1) i j := by
  simp [su2J_def, Complex.real_smul]

/-- Explicit matrix of $J_x = J_0 = \frac{1}{2}\sigma_x$. -/
theorem su2J_zero_eq :
    su2J 0 = Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else (2 : ℂ)⁻¹ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply]

/-- Explicit matrix of $J_y = J_1 = \frac{1}{2}\sigma_y$. -/
theorem su2J_one_eq :
    su2J 1 = Matrix.of fun i j : Fin 2 ↦
      if i = j then 0 else if i = 0 then -(I / 2) else I / 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply, div_eq_mul_inv] <;> ring

/-- Explicit diagonal matrix of $J_z = J_2 = \frac{1}{2}\sigma_z$. -/
theorem su2J_two_eq :
    su2J 2 = Matrix.diagonal ![(2 : ℂ)⁻¹, -(2 : ℂ)⁻¹] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply]

/-- Scaling relation `2 • su2J k = TauCeti.pauli (Pi.single k 1)` over `ℂ`. -/
theorem two_smul_su2J (k : Fin 3) :
    (2 : ℂ) • su2J k = TauCeti.pauli (Pi.single k 1) := by
  ext i j
  simp

/-- Each generator `su2J k` is Hermitian. -/
theorem su2J_isHermitian (k : Fin 3) : (su2J k).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, su2J_apply, star_mul']
  have hpauli := (TauCeti.isHermitian_pauli (Pi.single k (1 : ℝ))).apply i j
  have h2 : star (2⁻¹ : ℂ) = 2⁻¹ := by norm_num
  rw [h2, hpauli]

/-- Each generator `su2J k` is traceless. -/
theorem trace_su2J (k : Fin 3) : (su2J k).trace = 0 := by
  rw [su2J_def, Matrix.trace_smul, TauCeti.trace_pauli, smul_zero]

/-- `I • su2J k` lies in `LieAlgebra.Unitary.su (Fin 2)`. -/
theorem I_smul_su2J_mem_su (k : Fin 3) :
    I • su2J k ∈ LieAlgebra.Unitary.su (Fin 2) := by
  rw [LieAlgebra.Unitary.mem_su]
  refine ⟨?_, ?_⟩
  · rw [Matrix.conjTranspose_smul, star_def, Complex.conj_I, (su2J_isHermitian k).eq, neg_smul]
  · rw [Matrix.trace_smul, trace_su2J, smul_zero]

/-- `(-I) • su2J k` lies in `LieAlgebra.Unitary.su (Fin 2)`. -/
theorem neg_I_smul_su2J_mem_su (k : Fin 3) :
    (-I) • su2J k ∈ LieAlgebra.Unitary.su (Fin 2) := by
  rw [neg_smul]
  exact (LieAlgebra.Unitary.su (Fin 2)).neg_mem (I_smul_su2J_mem_su k)

/-- General Lie bracket `⁅I • su2J j, I • su2J k⁆` via the cross product on `Fin 3`. -/
theorem bracket_I_smul_su2J (j k : Fin 3) :
    ⁅I • su2J j, I • su2J k⁆ =
      (-I) • (((2 : ℝ)⁻¹ : ℝ) • TauCeti.pauli (Pi.single j 1 ⨯₃ Pi.single k 1)) := by
  have h4 : (4 : ℂ) ≠ 0 := by norm_num
  change (I • su2J j) * (I • su2J k) - (I • su2J k) * (I • su2J j) = _
  have hmul : (4 : ℂ) • (su2J j * su2J k - su2J k * su2J j) =
      TauCeti.pauli (Pi.single j 1) * TauCeti.pauli (Pi.single k 1) -
      TauCeti.pauli (Pi.single k 1) * TauCeti.pauli (Pi.single j 1) := by
    rw [← two_smul_su2J j, ← two_smul_su2J k]
    simp only [smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
    norm_num
  rw [TauCeti.pauli_mul_sub_mul_pauli] at hmul
  have hcomm : su2J j * su2J k - su2J k * su2J j =
      (I / 2) • TauCeti.pauli (Pi.single j 1 ⨯₃ Pi.single k 1) := by
    apply smul_right_injective (Matrix (Fin 2) (Fin 2) ℂ) h4
    dsimp only
    rw [hmul, smul_smul]
    congr 1
    ring
  have hreal : (((2 : ℝ)⁻¹ : ℝ) • TauCeti.pauli (Pi.single j 1 ⨯₃ Pi.single k 1)) =
      ((2 : ℂ)⁻¹) • TauCeti.pauli (Pi.single j 1 ⨯₃ Pi.single k 1) := by
    ext a b
    simp [Complex.real_smul]
  calc (I • su2J j) * (I • su2J k) - (I • su2J k) * (I • su2J j)
      = (I ^ 2) • (su2J j * su2J k - su2J k * su2J j) := by
        simp only [smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul, pow_two]
    _ = (-1 : ℂ) • ((I / 2) • TauCeti.pauli (Pi.single j 1 ⨯₃ Pi.single k 1)) := by
        rw [Complex.I_sq, hcomm]
    _ = (-I) • (((2 : ℝ)⁻¹ : ℝ) • TauCeti.pauli (Pi.single j 1 ⨯₃ Pi.single k 1)) := by
        rw [hreal, smul_smul, smul_smul]
        congr 1
        ring

/-- Cyclic bracket `⁅I • su2J 0, I • su2J 1⁆ = -(I • su2J 2)`. -/
theorem bracket_I_smul_su2J_zero_one :
    ⁅I • su2J 0, I • su2J 1⁆ = -(I • su2J 2) := by
  rw [bracket_I_smul_su2J]
  have hcross : (Pi.single 0 (1 : ℝ) ⨯₃ Pi.single 1 (1 : ℝ)) = Pi.single 2 1 := by
    ext i; fin_cases i <;> simp [crossProduct]
  rw [hcross, ← su2J_def, neg_smul]

/-- Cyclic bracket `⁅I • su2J 1, I • su2J 2⁆ = -(I • su2J 0)`. -/
theorem bracket_I_smul_su2J_one_two :
    ⁅I • su2J 1, I • su2J 2⁆ = -(I • su2J 0) := by
  rw [bracket_I_smul_su2J]
  have hcross : (Pi.single 1 (1 : ℝ) ⨯₃ Pi.single 2 (1 : ℝ)) = Pi.single 0 1 := by
    ext i; fin_cases i <;> simp [crossProduct]
  rw [hcross, ← su2J_def, neg_smul]

/-- Cyclic bracket `⁅I • su2J 2, I • su2J 0⁆ = -(I • su2J 1)`. -/
theorem bracket_I_smul_su2J_two_zero :
    ⁅I • su2J 2, I • su2J 0⁆ = -(I • su2J 1) := by
  rw [bracket_I_smul_su2J]
  have hcross : (Pi.single 2 (1 : ℝ) ⨯₃ Pi.single 0 (1 : ℝ)) = Pi.single 1 1 := by
    ext i; fin_cases i <;> simp [crossProduct]
  rw [hcross, ← su2J_def, neg_smul]

/-- Trace-form orthogonality `traceBilinForm (Fin 2) (I • su2J j) (I • su2J k)`. -/
theorem traceBilinForm_I_smul_su2J (j k : Fin 3) :
    LieAlgebra.Unitary.traceBilinForm (Fin 2) (I • su2J j) (I • su2J k) =
      if j = k then (1 / 2 : ℝ) else 0 := by
  rw [LieAlgebra.Unitary.traceBilinForm_apply, Matrix.conjTranspose_smul, star_def,
    Complex.conj_I, (su2J_isHermitian j).eq, smul_mul_assoc, mul_smul_comm, smul_smul]
  have hmulI : (-I) * I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  rw [hmulI, one_smul]
  have hmul : TauCeti.pauli (Pi.single j 1) * TauCeti.pauli (Pi.single k 1) =
      (4 : ℂ) • (su2J j * su2J k) := by
    rw [← two_smul_su2J j, ← two_smul_su2J k, smul_mul_assoc, mul_smul_comm, smul_smul]
    norm_num
  have h4 : su2J j * su2J k =
      ((4 : ℂ)⁻¹) • (TauCeti.pauli (Pi.single j 1) * TauCeti.pauli (Pi.single k 1)) := by
    rw [hmul, smul_smul]
    norm_num
  rw [h4, Matrix.trace_smul, TauCeti.trace_pauli_mul_pauli, smul_eq_mul]
  have hdot : (Pi.single j (1 : ℝ) ⬝ᵥ Pi.single k (1 : ℝ)) = if j = k then 1 else 0 := by
    fin_cases j <;> fin_cases k <;> simp [dotProduct, Fin.sum_univ_three]
  rw [hdot]
  by_cases hjk : j = k
  · simp [hjk]; norm_num
  · simp [hjk]

end AngularMomentum

/-! ### 2. Cartan Conjugation, Symmetric Decomposition of `su(2)`, and Cartan Projection -/

section CartanDecompositionSU2

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Cartan conjugation matrix $S = \mathrm{diag}(-i, i) = e^{-i J_z \pi}$ (`main.tex` L448). -/
noncomputable def su2CartanS : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![-I, I]

/-- Definitional formula for `su2CartanS`. -/
theorem su2CartanS_def : su2CartanS = Matrix.diagonal ![-I, I] := by rfl

/-- Entrywise evaluation of `su2CartanS`. -/
@[simp, grind =]
theorem su2CartanS_apply (i j : Fin 2) :
    su2CartanS i j = if i = j then (if i = 0 then -I else I) else 0 := by
  by_cases h : i = j
  · subst h; fin_cases i <;> simp [su2CartanS_def]
  · simp [su2CartanS_def, Matrix.diagonal_apply_ne, h]

/-- `su2CartanS * su2CartanS = -1`. -/
theorem su2CartanS_mul_self : su2CartanS * su2CartanS = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Conjugate transpose `su2CartanSᴴ = -su2CartanS`. -/
theorem su2CartanS_conjTranspose : su2CartanSᴴ = -su2CartanS := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

/-- `su2CartanS` belongs to `Matrix.unitaryGroup (Fin 2) ℂ`. -/
theorem su2CartanS_mem_unitaryGroup :
    su2CartanS ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, su2CartanS_conjTranspose,
    mul_neg, su2CartanS_mul_self, neg_neg]

/-- `su2CartanS = exp (-(I • (Real.pi : ℂ) • su2J 2))` (`main.tex` L448). -/
theorem su2CartanS_eq_exp :
    su2CartanS = exp (-(I • (Real.pi : ℂ) • su2J 2)) := by
  have hdiag : -(I • (Real.pi : ℂ) • su2J 2) =
      Matrix.diagonal ![-((Real.pi / 2 : ℝ) : ℂ) * I, ((Real.pi / 2 : ℝ) : ℂ) * I] := by
    rw [su2J_two_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [div_eq_mul_inv] <;> ring
  rw [hdiag, Matrix.exp_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp
  · simp only [Matrix.diagonal_apply_eq, Pi.coe_exp, Matrix.cons_val_zero,
      su2CartanS_apply, ↓reduceIte, ← Complex.exp_eq_exp_ℂ]
    rw [show -((Real.pi / 2 : ℝ) : ℂ) * I = (((-(Real.pi / 2) : ℝ) : ℂ) * I) by push_cast; ring,
      Complex.exp_mul_I]
    simp
  · simp [Matrix.diagonal_apply_ne]
  · simp [Matrix.diagonal_apply_ne]
  · simp only [Matrix.diagonal_apply_eq, Pi.coe_exp, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, su2CartanS_apply, ↓reduceIte, one_ne_zero, ← Complex.exp_eq_exp_ℂ]
    rw [Complex.exp_mul_I]
    simp

/-- `su2CartanS` packaged as a matrix unit for `matrixCartanChi`. -/
noncomputable def su2CartanSUnit : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
  Unitary.toUnits ⟨su2CartanS, su2CartanS_mem_unitaryGroup⟩

/-- Definitional formula for `su2CartanSUnit`. -/
theorem su2CartanSUnit_def :
    su2CartanSUnit = Unitary.toUnits ⟨su2CartanS, su2CartanS_mem_unitaryGroup⟩ := by rfl

/-- Coercion of `su2CartanSUnit` to `Matrix (Fin 2) (Fin 2) ℂ`. -/
@[simp]
theorem coe_su2CartanSUnit :
    (su2CartanSUnit : Matrix (Fin 2) (Fin 2) ℂ) = su2CartanS := by rfl

/-- Coercion of `su2CartanSUnit⁻¹` to `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem coe_su2CartanSUnit_inv :
    ((su2CartanSUnit⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) =
      -su2CartanS := by
  rw [su2CartanSUnit_def, ← map_inv, Unitary.val_toUnits_apply, ← Unitary.star_eq_inv,
    Unitary.coe_star, Matrix.star_eq_conjTranspose, su2CartanS_conjTranspose]

/-- Cartan vertical subalgebra $\mathfrak{k} = \langle -i J_z \rangle \le \mathfrak{su}(2)$
(`main.tex` L456). -/
noncomputable def su2K : LieSubalgebra ℝ (LieAlgebra.Unitary.su (Fin 2)) :=
  { Submodule.span ℝ {⟨(-I) • su2J 2, neg_I_smul_su2J_mem_su 2⟩} with
    lie_mem' := by
      intro x y hx hy
      have hx' : x ∈ Submodule.span ℝ {⟨(-I) • su2J 2, neg_I_smul_su2J_mem_su 2⟩} := hx
      have hy' : y ∈ Submodule.span ℝ {⟨(-I) • su2J 2, neg_I_smul_su2J_mem_su 2⟩} := hy
      rw [Submodule.mem_span_singleton] at hx' hy'
      obtain ⟨a, rfl⟩ := hx'
      obtain ⟨b, rfl⟩ := hy'
      have h0 : ⁅a • (⟨(-I) • su2J 2, neg_I_smul_su2J_mem_su 2⟩ :
            LieAlgebra.Unitary.su (Fin 2)),
          b • (⟨(-I) • su2J 2, neg_I_smul_su2J_mem_su 2⟩ :
            LieAlgebra.Unitary.su (Fin 2))⁆ = 0 := by
        rw [lie_smul, smul_lie, lie_self, smul_zero, smul_zero]
      exact h0 ▸ Submodule.zero_mem _ }

/-- Underlying submodule of `su2K`. -/
theorem su2K_def :
    su2K.toSubmodule =
      Submodule.span ℝ {⟨(-I) • su2J 2, neg_I_smul_su2J_mem_su 2⟩} := by rfl

/-- Membership characterization for `su2K`. -/
@[simp, grind =]
theorem mem_su2K_iff {x : LieAlgebra.Unitary.su (Fin 2)} :
    x ∈ su2K ↔ ∃ r : ℝ, r • (⟨(-I) • su2J 2, neg_I_smul_su2J_mem_su 2⟩ :
      LieAlgebra.Unitary.su (Fin 2)) = x := by
  change x ∈ Submodule.span ℝ {⟨(-I) • su2J 2, neg_I_smul_su2J_mem_su 2⟩} ↔ _
  exact Submodule.mem_span_singleton

/-- Cartan horizontal subspace $\mathfrak{p} = \langle -i J_x, -i J_y \rangle \le \mathfrak{su}(2)$
(`main.tex` L456). -/
noncomputable def su2P : Submodule ℝ (LieAlgebra.Unitary.su (Fin 2)) :=
  Submodule.span ℝ
    {⟨(-I) • su2J 0, neg_I_smul_su2J_mem_su 0⟩,
     ⟨(-I) • su2J 1, neg_I_smul_su2J_mem_su 1⟩}

/-- Definitional expansion of `su2P`. -/
theorem su2P_def :
    su2P = Submodule.span ℝ
      {⟨(-I) • su2J 0, neg_I_smul_su2J_mem_su 0⟩,
       ⟨(-I) • su2J 1, neg_I_smul_su2J_mem_su 1⟩} := by rfl

/-- Membership characterization for `su2P`. -/
@[simp, grind =]
theorem mem_su2P_iff {x : LieAlgebra.Unitary.su (Fin 2)} :
    x ∈ su2P ↔ ∃ a b : ℝ,
      a • (⟨(-I) • su2J 0, neg_I_smul_su2J_mem_su 0⟩ : LieAlgebra.Unitary.su (Fin 2)) +
      b • (⟨(-I) • su2J 1, neg_I_smul_su2J_mem_su 1⟩ : LieAlgebra.Unitary.su (Fin 2)) = x := by
  rw [su2P_def, Submodule.mem_span_pair]

/-- `I • su2J 2` belongs to the embedded `su2K` subalgebra. -/
theorem I_smul_su2J_two_mem_su2K :
    I • su2J 2 ∈ su2K.map (LieAlgebra.Unitary.su (Fin 2)).incl := by
  rw [LieSubalgebra.mem_map]
  refine ⟨⟨I • su2J 2, I_smul_su2J_mem_su 2⟩, ?_, rfl⟩
  rw [mem_su2K_iff]
  refine ⟨-1, Subtype.ext ?_⟩
  simp [neg_smul]

/-- `I • su2J 0` belongs to the embedded `su2P` submodule. -/
theorem I_smul_su2J_zero_mem_su2P :
    I • su2J 0 ∈ su2P.map (LieAlgebra.Unitary.su (Fin 2)).incl.toLinearMap := by
  rw [Submodule.mem_map]
  refine ⟨⟨I • su2J 0, I_smul_su2J_mem_su 0⟩, ?_, rfl⟩
  rw [mem_su2P_iff]
  refine ⟨-1, 0, Subtype.ext ?_⟩
  simp [neg_smul]

/-- `I • su2J 1` belongs to the embedded `su2P` submodule. -/
theorem I_smul_su2J_one_mem_su2P :
    I • su2J 1 ∈ su2P.map (LieAlgebra.Unitary.su (Fin 2)).incl.toLinearMap := by
  rw [Submodule.mem_map]
  refine ⟨⟨I • su2J 1, I_smul_su2J_mem_su 1⟩, ?_, rfl⟩
  rw [mem_su2P_iff]
  refine ⟨0, -1, Subtype.ext ?_⟩
  simp [neg_smul]

/-- Involutive Lie automorphism $\sigma(X) = S X S^\dagger$ on `su (Fin 2)` inducing
`(su2K, su2P)`. -/
noncomputable def su2CartanInvolution :
    LieAlgebra.Unitary.su (Fin 2) ≃ₗ⁅ℝ⁆ LieAlgebra.Unitary.su (Fin 2) where
  toFun X :=
    ⟨su2CartanS * (X : Matrix (Fin 2) (Fin 2) ℂ) * su2CartanSᴴ,
      Matrix.unitary_conj_mem_su ⟨su2CartanS, su2CartanS_mem_unitaryGroup⟩ X.2⟩
  invFun X :=
    ⟨su2CartanS * (X : Matrix (Fin 2) (Fin 2) ℂ) * su2CartanSᴴ,
      Matrix.unitary_conj_mem_su ⟨su2CartanS, su2CartanS_mem_unitaryGroup⟩ X.2⟩
  left_inv X := by
    apply Subtype.ext
    change su2CartanS * (su2CartanS * (X : Matrix (Fin 2) (Fin 2) ℂ) * su2CartanSᴴ) *
      su2CartanSᴴ = X
    rw [su2CartanS_conjTranspose]
    calc su2CartanS * (su2CartanS * (X : Matrix (Fin 2) (Fin 2) ℂ) * -su2CartanS) *
          -su2CartanS
        = (su2CartanS * su2CartanS) * (X : Matrix (Fin 2) (Fin 2) ℂ) *
            (su2CartanS * su2CartanS) := by noncomm_ring
      _ = (-1) * (X : Matrix (Fin 2) (Fin 2) ℂ) * (-1) := by rw [su2CartanS_mul_self]
      _ = (X : Matrix (Fin 2) (Fin 2) ℂ) := by noncomm_ring
  right_inv X := by
    apply Subtype.ext
    change su2CartanS * (su2CartanS * (X : Matrix (Fin 2) (Fin 2) ℂ) * su2CartanSᴴ) *
      su2CartanSᴴ = X
    rw [su2CartanS_conjTranspose]
    calc su2CartanS * (su2CartanS * (X : Matrix (Fin 2) (Fin 2) ℂ) * -su2CartanS) *
          -su2CartanS
        = (su2CartanS * su2CartanS) * (X : Matrix (Fin 2) (Fin 2) ℂ) *
            (su2CartanS * su2CartanS) := by noncomm_ring
      _ = (-1) * (X : Matrix (Fin 2) (Fin 2) ℂ) * (-1) := by rw [su2CartanS_mul_self]
      _ = (X : Matrix (Fin 2) (Fin 2) ℂ) := by noncomm_ring
  map_add' X Y := by
    apply Subtype.ext
    change su2CartanS * ((X : Matrix (Fin 2) (Fin 2) ℂ) + Y) * su2CartanSᴴ = _
    simp [mul_add, add_mul]
  map_smul' r X := by
    apply Subtype.ext
    change su2CartanS * (r • (X : Matrix (Fin 2) (Fin 2) ℂ)) * su2CartanSᴴ = _
    simp
  map_lie' {X Y} := by
    apply Subtype.ext
    have hmul : su2CartanSᴴ * su2CartanS = 1 := by
      rw [su2CartanS_conjTranspose, neg_mul, su2CartanS_mul_self, neg_neg]
    change su2CartanS * ((X : Matrix (Fin 2) (Fin 2) ℂ) * Y - Y * X) * su2CartanSᴴ =
      (su2CartanS * X * su2CartanSᴴ) * (su2CartanS * Y * su2CartanSᴴ) -
      (su2CartanS * Y * su2CartanSᴴ) * (su2CartanS * X * su2CartanSᴴ)
    calc su2CartanS * ((X : Matrix (Fin 2) (Fin 2) ℂ) * Y - Y * X) * su2CartanSᴴ
        = su2CartanS * (X * 1 * Y - Y * 1 * X) * su2CartanSᴴ := by simp
      _ = su2CartanS * (X * (su2CartanSᴴ * su2CartanS) * Y -
            Y * (su2CartanSᴴ * su2CartanS) * X) * su2CartanSᴴ := by rw [hmul]
      _ = (su2CartanS * X * su2CartanSᴴ) * (su2CartanS * Y * su2CartanSᴴ) -
            (su2CartanS * Y * su2CartanSᴴ) * (su2CartanS * X * su2CartanSᴴ) := by noncomm_ring

/-- Definitional application of `su2CartanInvolution`. -/
theorem su2CartanInvolution_def (X : LieAlgebra.Unitary.su (Fin 2)) :
    (su2CartanInvolution X : Matrix (Fin 2) (Fin 2) ℂ) =
      su2CartanS * (X : Matrix (Fin 2) (Fin 2) ℂ) * su2CartanSᴴ := by rfl

/-- Evaluation rule for `su2CartanInvolution`. -/
@[simp, grind =]
theorem coe_su2CartanInvolution_apply (X : LieAlgebra.Unitary.su (Fin 2)) :
    (su2CartanInvolution X : Matrix (Fin 2) (Fin 2) ℂ) =
      su2CartanS * (X : Matrix (Fin 2) (Fin 2) ℂ) * su2CartanSᴴ := by rfl

/-- `su2CartanInvolution` is an involutive Lie automorphism. -/
theorem su2CartanInvolution_isInvolutive : su2CartanInvolution.IsInvolutive := fun X ↦
  su2CartanInvolution.left_inv X

private lemma complex_eq_zero_of_eq_neg {z : ℂ} (h : z = -z) : z = 0 := by
  have h2 : (2 : ℂ) * z = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma complex_eq_zero_of_I_mul_mul_I {z : ℂ} (h : I * z * I = z) : z = 0 := by
  apply complex_eq_zero_of_eq_neg
  calc z = I * z * I := h.symm
    _ = (I * I) * z := by ring
    _ = -z := by rw [Complex.I_mul_I, neg_one_mul]

private lemma su2CartanInvolution_fixedSubalgebra :
    su2CartanInvolution.toLieHom.fixedSubalgebra = su2K := by
  ext X
  rw [LieHom.mem_fixedSubalgebra, LieEquiv.coe_toLieHom, mem_su2K_iff]
  constructor
  · intro hfix
    have hval := congrArg (fun Z : LieAlgebra.Unitary.su (Fin 2) ↦
      (Z : Matrix (Fin 2) (Fin 2) ℂ)) hfix
    rw [coe_su2CartanInvolution_apply, su2CartanS_conjTranspose] at hval
    have h01 : (X : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
      suffices h : I * (X : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * I =
          (X : Matrix (Fin 2) (Fin 2) ℂ) 0 1 from complex_eq_zero_of_I_mul_mul_I h
      simpa [Matrix.mul_apply] using congrFun (congrFun hval 0) 1
    have h10 : (X : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
      suffices h : I * (X : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * I =
          (X : Matrix (Fin 2) (Fin 2) ℂ) 1 0 from complex_eq_zero_of_I_mul_mul_I h
      simpa [Matrix.mul_apply] using congrFun (congrFun hval 1) 0
    have htr : (X : Matrix (Fin 2) (Fin 2) ℂ) 0 0 + (X : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := by
      simpa [Matrix.trace, Fin.sum_univ_two] using LieAlgebra.Unitary.trace_eq_zero_of_mem_su X.2
    have hre : ((X : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re = 0 :=
      LieAlgebra.Unitary.diag_re_eq_zero_of_mem_u (LieAlgebra.Unitary.su_le_u _ X.2) 0
    refine ⟨-2 * ((X : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im, Subtype.ext ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp
    · simp only [su2J_apply, TauCeti.pauli_apply, Pi.single_apply]
      apply Complex.ext
      · simp [hre]
      · simp; ring
    · simp [h01, TauCeti.pauli_apply]
    · simp [h10, TauCeti.pauli_apply]
    · have h11 : (X : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = -((X : Matrix (Fin 2) (Fin 2) ℂ) 0 0) :=
        eq_neg_of_add_eq_zero_right htr
      rw [h11]
      simp only [su2J_apply, TauCeti.pauli_apply, Pi.single_apply]
      apply Complex.ext
      · simp [hre]
      · simp; ring
  · rintro ⟨r, rfl⟩
    apply Subtype.ext
    rw [coe_su2CartanInvolution_apply, su2CartanS_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp <;>
      simp [TauCeti.pauli_apply, Matrix.mul_apply, Complex.real_smul] <;>
      ring_nf <;> norm_num

private lemma su2CartanInvolution_antiFixedSubmodule :
    su2CartanInvolution.antiFixedSubmodule = su2P := by
  ext X
  rw [LieEquiv.mem_antiFixedSubmodule_iff, mem_su2P_iff]
  constructor
  · intro hanti
    have hval := congrArg (fun Z : LieAlgebra.Unitary.su (Fin 2) ↦
      (Z : Matrix (Fin 2) (Fin 2) ℂ)) hanti
    rw [coe_su2CartanInvolution_apply, su2CartanS_conjTranspose] at hval
    have h00 : (X : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 := by
      suffices h : I * (X : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * I =
          (X : Matrix (Fin 2) (Fin 2) ℂ) 0 0 from complex_eq_zero_of_I_mul_mul_I h
      simpa [Matrix.mul_apply] using congrFun (congrFun hval 0) 0
    have h11 : (X : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := by
      suffices h : I * (X : Matrix (Fin 2) (Fin 2) ℂ) 1 1 * I =
          (X : Matrix (Fin 2) (Fin 2) ℂ) 1 1 from complex_eq_zero_of_I_mul_mul_I h
      simpa [Matrix.mul_apply] using congrFun (congrFun hval 1) 1
    have hskew : star ((X : Matrix (Fin 2) (Fin 2) ℂ) 1 0) =
        -((X : Matrix (Fin 2) (Fin 2) ℂ) 0 1) :=
      (LieAlgebra.Unitary.mem_u_iff_entry.mp (LieAlgebra.Unitary.su_le_u _ X.2)) 0 1
    have h01 : (X : Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
        -star ((X : Matrix (Fin 2) (Fin 2) ℂ) 1 0) := by
      calc (X : Matrix (Fin 2) (Fin 2) ℂ) 0 1
          = -(-((X : Matrix (Fin 2) (Fin 2) ℂ) 0 1)) := (neg_neg _).symm
        _ = -star ((X : Matrix (Fin 2) (Fin 2) ℂ) 1 0) := congrArg Neg.neg hskew.symm
    refine ⟨-2 * ((X : Matrix (Fin 2) (Fin 2) ℂ) 1 0).im,
      2 * ((X : Matrix (Fin 2) (Fin 2) ℂ) 1 0).re, Subtype.ext ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp
    · simp [h00, TauCeti.pauli_apply]
    · rw [h01]
      apply Complex.ext <;> simp [TauCeti.pauli_apply] <;> ring
    · apply Complex.ext <;> simp [TauCeti.pauli_apply] <;> ring
    · simp [h11, TauCeti.pauli_apply]
  · rintro ⟨a, b, rfl⟩
    apply Subtype.ext
    rw [coe_su2CartanInvolution_apply, su2CartanS_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp <;>
      simp [TauCeti.pauli_apply, Matrix.mul_apply, Complex.real_smul] <;>
      ring_nf <;> norm_num

/-- `(su2K, su2P)` is a symmetric decomposition of `LieAlgebra.Unitary.su (Fin 2)`
(`main.tex` L456). -/
theorem su2_isSymmetricDecomposition :
    LieAlgebra.IsSymmetricDecomposition su2K su2P := by
  have h := su2CartanInvolution_isInvolutive.isSymmetricDecomposition
    (isUnit_iff_ne_zero.mpr two_ne_zero)
  rwa [su2CartanInvolution_fixedSubalgebra, su2CartanInvolution_antiFixedSubmodule] at h

/-- Bracket generation `[su2P, su2P] = su2K` (`main.tex` L273, L456). -/
theorem su2_bracketSpan_eq_top :
    su2_isSymmetricDecomposition.bracketSpanLieIdeal = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [LieAlgebra.IsSymmetricDecomposition.mem_bracketSpanLieIdeal_iff]
  obtain ⟨r, hr⟩ := mem_su2K_iff.mp x.2
  let j0 : LieAlgebra.Unitary.su (Fin 2) := ⟨(-I) • su2J 0, neg_I_smul_su2J_mem_su 0⟩
  let j1 : LieAlgebra.Unitary.su (Fin 2) := ⟨(-I) • su2J 1, neg_I_smul_su2J_mem_su 1⟩
  have hj0 : j0 ∈ su2P := by rw [mem_su2P_iff]; exact ⟨1, 0, by simp [j0]⟩
  have hj1 : j1 ∈ su2P := by rw [mem_su2P_iff]; exact ⟨0, 1, by simp [j1]⟩
  have hbrack : ⁅j0, j1⁆ = ⟨(-I) • su2J 2, neg_I_smul_su2J_mem_su 2⟩ := by
    apply Subtype.ext
    change ⁅(-I) • su2J 0, (-I) • su2J 1⁆ = (-I) • su2J 2
    rw [neg_smul, neg_smul, lie_neg, neg_lie, neg_neg, bracket_I_smul_su2J_zero_one, neg_smul]
  have hmem : (⟨(-I) • su2J 2, neg_I_smul_su2J_mem_su 2⟩ : LieAlgebra.Unitary.su (Fin 2)) ∈
      Submodule.span ℝ { z : LieAlgebra.Unitary.su (Fin 2) |
        ∃ u ∈ su2P, ∃ v ∈ su2P, ⁅u, v⁆ = z } :=
    Submodule.subset_span ⟨j0, hj0, j1, hj1, hbrack⟩
  rw [← hr]
  exact Submodule.smul_mem _ r hmem

/-- Cartan projection $\pi(k e^{i\theta J_y} c) = e^{2 c^{-1} (i\theta J_y) c}$ for
$k = e^{i\psi J_z}$ and $c = e^{i\phi J_z}$ (`main.tex` L473--L484). -/
theorem su2_kak_cartanProj (ψ θ phi : ℝ) :
    let k := exp (ψ • (I • su2J 2))
    let c := exp (phi • (I • su2J 2))
    let cInv := exp ((-phi) • (I • su2J 2))
    cartanProj (matrixCartanChi su2CartanSUnit)
        (k * exp (I • ((θ : ℂ) • su2J 1)) * c) =
      exp ((2 : ℝ) • (cInv * (I • ((θ : ℂ) • su2J 1)) * c)) := by
  open scoped Matrix.Norms.L2Operator in
  intro k c cInv
  let _ : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℂ) := TauCeti.normedAlgebraRatOfReal
  have hk_su : ψ • (I • su2J 2) ∈ LieAlgebra.Unitary.su (Fin 2) :=
    (LieAlgebra.Unitary.su (Fin 2)).smul_mem ψ (I_smul_su2J_mem_su 2)
  have hc_su : phi • (I • su2J 2) ∈ LieAlgebra.Unitary.su (Fin 2) :=
    (LieAlgebra.Unitary.su (Fin 2)).smul_mem phi (I_smul_su2J_mem_su 2)
  have hk_u : k ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    Matrix.exp_mem_unitaryGroup_of_mem_u (LieAlgebra.Unitary.su_le_u _ hk_su)
  have hc_u : c ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    Matrix.exp_mem_unitaryGroup_of_mem_u (LieAlgebra.Unitary.su_le_u _ hc_su)
  let ku : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := Unitary.toUnits ⟨k, hk_u⟩
  let cu : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := Unitary.toUnits ⟨c, hc_u⟩
  have hku_inv : ((ku⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) = star k := rfl
  have hcu_inv : ((cu⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) = star c := rfl
  have hcInv_eq : cInv = star c := by
    rw [Matrix.star_eq_conjTranspose]
    change exp ((-phi) • (I • su2J 2)) = (exp (phi • (I • su2J 2)))ᴴ
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, star_trivial,
      LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_su (I_smul_su2J_mem_su 2),
      smul_neg, ← neg_smul]
  have hcomm_j2 : Commute su2CartanS (I • su2J 2) := by
    rw [Commute, SemiconjBy]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply, Matrix.mul_apply] <;> ring
  have hcomm_k : Commute su2CartanS k := (hcomm_j2.smul_right ψ).exp_right
  have hcomm_c : Commute su2CartanS c := (hcomm_j2.smul_right phi).exp_right
  have hchi_k : matrixCartanChi su2CartanSUnit (ku : Matrix (Fin 2) (Fin 2) ℂ) =
      (ku⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) := by
    rw [hku_inv]
    exact matrixCartanChi_eq_star_of_commute su2CartanSUnit hcomm_k hk_u
  have hchi_c : matrixCartanChi su2CartanSUnit (cu : Matrix (Fin 2) (Fin 2) ℂ) =
      (cu⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) := by
    rw [hcu_inv]
    exact matrixCartanChi_eq_star_of_commute su2CartanSUnit hcomm_c hc_u
  have hchi_a : matrixCartanChi su2CartanSUnit (exp (I • ((θ : ℂ) • su2J 1))) =
      exp (I • ((θ : ℂ) • su2J 1)) := by
    have hθ_su : I • ((θ : ℂ) • su2J 1) ∈ LieAlgebra.Unitary.su (Fin 2) := by
      have heq : I • ((θ : ℂ) • su2J 1) = θ • (I • su2J 1) := by
        rw [smul_smul, mul_comm, ← smul_smul, ← Complex.coe_smul]
      rw [heq]
      exact (LieAlgebra.Unitary.su (Fin 2)).smul_mem θ (I_smul_su2J_mem_su 1)
    rw [matrixCartanChi_def, ← Matrix.exp_conjTranspose,
      LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_su hθ_su, coe_su2CartanSUnit,
      coe_su2CartanSUnit_inv]
    have hconj_neg : (-su2CartanS) * (-(I • ((θ : ℂ) • su2J 1))) * su2CartanS =
        I • ((θ : ℂ) • su2J 1) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [TauCeti.pauli_apply, Matrix.mul_apply] <;>
        ring_nf <;> norm_num
    have hconj_exp := Matrix.exp_conj (-su2CartanS) (-(I • ((θ : ℂ) • su2J 1)))
      ⟨su2CartanSUnit⁻¹, coe_su2CartanSUnit_inv⟩
    have hinv_eq : (-su2CartanS)⁻¹ = su2CartanS := by
      exact Matrix.inv_eq_right_inv (by
        change (-su2CartanS) * su2CartanS = 1
        rw [neg_mul, su2CartanS_mul_self, neg_neg])
    rw [hinv_eq] at hconj_exp
    rw [← hconj_exp, hconj_neg]
  have hres := cartanProj_kak_exp (matrixCartanChi su2CartanSUnit)
    (matrixCartanChi_mul su2CartanSUnit) ku cu (I • ((θ : ℂ) • su2J 1))
    hchi_k hchi_c hchi_a
  simpa [ku, cu, hcu_inv, hcInv_eq] using hres

end CartanDecompositionSU2

/-! ### 3. Explicit Adjoint Trigonometry and Maurer--Cartan Splitting -/

section AdjointTrigSU2

open scoped Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

private lemma su2J_commutator_one_two :
    su2J 1 * su2J 2 - su2J 2 * su2J 1 = I • su2J 0 := by
  have h := bracket_I_smul_su2J_one_two
  change (I • su2J 1) * (I • su2J 2) - (I • su2J 2) * (I • su2J 1) = -(I • su2J 0) at h
  have h' : (-1 : ℂ) • (su2J 1 * su2J 2 - su2J 2 * su2J 1) = (-1 : ℂ) • (I • su2J 0) := by
    calc (-1 : ℂ) • (su2J 1 * su2J 2 - su2J 2 * su2J 1)
        = (I ^ 2) • (su2J 1 * su2J 2 - su2J 2 * su2J 1) := by rw [Complex.I_sq]
      _ = (I • su2J 1) * (I • su2J 2) - (I • su2J 2) * (I • su2J 1) := by
          simp only [smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul, pow_two]
      _ = -(I • su2J 0) := h
      _ = (-1 : ℂ) • (I • su2J 0) := by simp
  exact neg_inj.mp (by simpa using h')

private lemma su2J_commutator_one_zero :
    su2J 1 * su2J 0 - su2J 0 * su2J 1 = -(I • su2J 2) := by
  have h := bracket_I_smul_su2J_zero_one
  change (I • su2J 0) * (I • su2J 1) - (I • su2J 1) * (I • su2J 0) = -(I • su2J 2) at h
  have h' : (-1 : ℂ) • (su2J 1 * su2J 0 - su2J 0 * su2J 1) = (-1 : ℂ) • (-(I • su2J 2)) := by
    calc (-1 : ℂ) • (su2J 1 * su2J 0 - su2J 0 * su2J 1)
        = -(I ^ 2 • (su2J 0 * su2J 1 - su2J 1 * su2J 0)) := by
          rw [Complex.I_sq]; simp [smul_sub]
      _ = -((I • su2J 0) * (I • su2J 1) - (I • su2J 1) * (I • su2J 0)) := by
          simp only [smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul, pow_two]
      _ = -(-(I • su2J 2)) := by rw [h]
      _ = (-1 : ℂ) • (-(I • su2J 2)) := by simp
  exact neg_inj.mp (by simpa using h')

private lemma su2_commutator_one_I_smul_two (θ : ℝ) :
    TauCeti.Lie.continuousCommutator ℂ ((θ : ℂ) • su2J 1) (I • su2J 2) =
      -(θ : ℂ) • su2J 0 := by
  rw [TauCeti.Lie.continuousCommutator_apply, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
    smul_mul_assoc, ← smul_sub, ← smul_sub, su2J_commutator_one_two, smul_smul, smul_smul]
  congr 1
  calc (θ : ℂ) * I * I = (θ : ℂ) * (I * I) := mul_assoc _ _ _
    _ = (θ : ℂ) * (-1) := by rw [Complex.I_mul_I]
    _ = -(θ : ℂ) := by ring

/-- Eigenvalue equation $\mathrm{ad}_{\theta J_y}^2(i J_z) = \theta^2 (i J_z)$. -/
theorem su2_commutator_sq_I_smul_su2J_two (θ : ℝ) :
    (TauCeti.Lie.continuousCommutator ℂ ((θ : ℂ) • su2J 1) ^ 2) (I • su2J 2) =
      ((θ : ℂ) ^ 2) • (I • su2J 2) := by
  rw [pow_two, mul_apply_eq_comp, su2_commutator_one_I_smul_two,
    TauCeti.Lie.continuousCommutator_apply, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
    smul_mul_assoc, ← smul_sub, ← smul_sub, su2J_commutator_one_zero, smul_smul, smul_neg,
    ← neg_smul, smul_smul, smul_smul ((θ : ℂ) ^ 2)]
  congr 1
  ring

/-- Explicit adjoint cosine formula $\cos(\mathrm{ad}_{\theta J_y})(i J_z) = \cos\theta\,(i J_z)$
(`main.tex` L489, L1777). -/
theorem su2_adCos (θ : ℝ) :
    adCos ((θ : ℂ) • su2J 1) (I • su2J 2) = Real.cos θ • (I • su2J 2) := by
  rw [adCos_of_commutator_sq_real (su2_commutator_sq_I_smul_su2J_two θ), Complex.coe_smul]

/-- Explicit adjoint sine formula $\sin(\mathrm{ad}_{\theta J_y})(i J_z) = -\sin\theta\,J_x$. -/
theorem su2_adSin (θ : ℝ) :
    adSin ((θ : ℂ) • su2J 1) (I • su2J 2) = -(Real.sin θ • su2J 0) := by
  by_cases hθ : θ = 0
  · subst hθ
    have h0 : TauCeti.Lie.continuousCommutator ℂ (((0 : ℝ) : ℂ) • su2J 1) (I • su2J 2) = 0 := by
      simp
    rw [adSin_of_commutator_eq_zero h0]
    simp
  · rw [adSin_of_commutator_sq_real hθ (su2_commutator_sq_I_smul_su2J_two θ),
      su2_commutator_one_I_smul_two, smul_smul, ← neg_smul, ← Complex.coe_smul]
    congr 1
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hθ]

/-- Explicit horizontal drift $i\sin(\mathrm{ad}_{\theta J_y})(i J_z) = -\sin\theta\,(i J_x)$
(`main.tex` L489). -/
theorem su2_I_smul_adSin (θ : ℝ) :
    I • adSin ((θ : ℂ) • su2J 1) (I • su2J 2) = -(Real.sin θ • (I • su2J 0)) := by
  rw [su2_adSin, smul_neg, smul_comm]

private lemma hasDerivAt_exp_smul_I_smul_su2J (f : ℝ → ℝ) (f' t : ℝ)
    (hf : HasDerivAt f f' t) (k : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ exp (f s • (I • su2J k)))
      (exp (f t • (I • su2J k)) * (f' • (I • su2J k))) t := by
  refine hasDerivAt_exp_of_commute (hf.smul_const (I • su2J k)) ?_
  exact (Commute.refl (I • su2J k)).smul_left (f t) |>.smul_right f'

/-- **$SU(2)$ $KAK$ Maurer--Cartan splitting (`eqn:su2mauercartan`, `main.tex` L489)**:
for $U(s) = e^{i\psi(s)J_z} e^{i\theta(s)J_y} e^{i\phi(s)J_z}$, the velocity $U'(t)$ equals
`k(t) * ((ψ' + φ' cos θ(t)) (i J_z) + θ' (i J_y) - (φ' sin θ(t)) (i J_x)) * k(t)⁻¹ * U(t)`. -/
theorem hasDerivAt_su2_kak_maurerCartan {ψ θ phi : ℝ → ℝ} {ψ' θ' phi' t : ℝ}
    (hψ : HasDerivAt ψ ψ' t) (hθ : HasDerivAt θ θ' t) (hphi : HasDerivAt phi phi' t) :
    let k : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun s ↦ exp (ψ s • (I • su2J 2))
    let c : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun s ↦ exp (phi s • (I • su2J 2))
    let U : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun s ↦ k s * exp (I • ((θ s : ℂ) • su2J 1)) * c s
    HasDerivAt U
      (k t * ((ψ' + phi' * Real.cos (θ t)) • (I • su2J 2) + θ' • (I • su2J 1) -
        (phi' * Real.sin (θ t)) • (I • su2J 0)) *
        exp (-(ψ t • (I • su2J 2))) * U t) t := by
  let _ : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℂ) := TauCeti.normedAlgebraRatOfReal
  intro k c U
  let ku : ℝ → (Matrix (Fin 2) (Fin 2) ℂ)ˣ := fun s ↦
    ⟨k s, exp (-(ψ s • (I • su2J 2))),
      by dsimp [k]; rw [← exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel,
        NormedSpace.exp_zero],
      by dsimp [k]; rw [← exp_add_of_commute (Commute.refl _).neg_left, neg_add_cancel,
        NormedSpace.exp_zero]⟩
  let cu : ℝ → (Matrix (Fin 2) (Fin 2) ℂ)ˣ := fun s ↦
    ⟨c s, exp (-(phi s • (I • su2J 2))),
      by dsimp [c]; rw [← exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel,
        NormedSpace.exp_zero],
      by dsimp [c]; rw [← exp_add_of_commute (Commute.refl _).neg_left, neg_add_cancel,
        NormedSpace.exp_zero]⟩
  have hk : HasDerivAt (fun s ↦ (ku s : Matrix (Fin 2) (Fin 2) ℂ))
      (k t * (ψ' • (I • su2J 2))) t :=
    hasDerivAt_exp_smul_I_smul_su2J ψ ψ' t hψ 2
  have hc : HasDerivAt (fun s ↦ (cu s : Matrix (Fin 2) (Fin 2) ℂ))
      (c t * (phi' • (I • su2J 2))) t :=
    hasDerivAt_exp_smul_I_smul_su2J phi phi' t hphi 2
  have hΘ : HasDerivAt (fun s : ℝ ↦ (θ s : ℂ) • su2J 1) ((θ' : ℂ) • su2J 1) t :=
    hθ.ofReal_comp.smul_const (su2J 1)
  have hcomm : Commute ((θ t : ℂ) • su2J 1) ((θ' : ℂ) • su2J 1) :=
    ((Commute.refl (su2J 1)).smul_left (θ t : ℂ)).smul_right (θ' : ℂ)
  have hmc := hasDerivAt_kak_maurerCartan_I_smul hk hΘ hcomm hc
  have hku_left : ((ku t)⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) * (k t * (ψ' • (I • su2J 2))) =
      ψ' • (I • su2J 2) := by
    change exp (-(ψ t • (I • su2J 2))) * (k t * (ψ' • (I • su2J 2))) = _
    rw [← mul_assoc]
    have h1 : exp (-(ψ t • (I • su2J 2))) * k t = 1 := (ku t).inv_mul
    rw [h1, one_mul]
  have hcu_right : (c t * (phi' • (I • su2J 2))) * ((cu t)⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) =
      phi' • (I • su2J 2) := by
    have hc_comm : Commute (c t) (phi' • (I • su2J 2)) :=
      ((Commute.refl (I • su2J 2)).smul_left (phi t)).exp_left.smul_right phi'
    rw [hc_comm.eq, mul_assoc, (cu t).mul_inv, mul_one]
  have hcos_term : adCos ((θ t : ℂ) • su2J 1) (phi' • (I • su2J 2)) =
      (phi' * Real.cos (θ t)) • (I • su2J 2) := by
    rw [show phi' • (I • su2J 2) = (phi' : ℂ) • (I • su2J 2) from (Complex.coe_smul _ _).symm,
      map_smul, su2_adCos, ← Complex.coe_smul (Real.cos (θ t)), smul_smul,
      ← Complex.ofReal_mul, Complex.coe_smul]
  have hsin_term : I • ((θ' : ℂ) • su2J 1 + adSin ((θ t : ℂ) • su2J 1) (phi' • (I • su2J 2))) =
      θ' • (I • su2J 1) - (phi' * Real.sin (θ t)) • (I • su2J 0) := by
    rw [smul_add, show I • ((θ' : ℂ) • su2J 1) = θ' • (I • su2J 1) by
      rw [smul_smul, mul_comm, ← smul_smul, ← Complex.coe_smul]]
    rw [show phi' • (I • su2J 2) = (phi' : ℂ) • (I • su2J 2) from (Complex.coe_smul _ _).symm,
      map_smul, smul_comm I (phi' : ℂ), su2_I_smul_adSin, smul_neg,
      ← Complex.coe_smul (Real.sin (θ t)), smul_smul, ← Complex.ofReal_mul, Complex.coe_smul,
      ← sub_eq_add_neg]
  refine hmc.congr_deriv ?_
  dsimp only [ku, cu, U] at hku_left hcu_right ⊢
  rw [hku_left, hcu_right, hcos_term, hsin_term]
  have hk_inv_val : (((ku t)⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) =
      exp (-(ψ t • (I • su2J 2))) := rfl
  rw [hk_inv_val]
  congr 2
  rw [add_smul, mul_smul]
  abel_nf

/-- **$SU(2)$ subRiemannian line element (`eqn:iduuinv^2`, `main.tex` L502)**:
`2 * traceBilinForm (Fin 2)` of the Maurer--Cartan generator equals
`(ψ' + phi' * Real.cos θ) ^ 2 + θ' ^ 2 + (phi' * Real.sin θ) ^ 2`. -/
theorem su2_lineElement (ψ θ ψ' φ' θ' : ℝ) :
    let k := exp (ψ • (I • su2J 2))
    let kInv := exp (-(ψ • (I • su2J 2)))
    let gen := k * ((ψ' + φ' * Real.cos θ) • (I • su2J 2) + θ' • (I • su2J 1) -
      (φ' * Real.sin θ) • (I • su2J 0)) * kInv
    2 * LieAlgebra.Unitary.traceBilinForm (Fin 2) gen gen =
      (ψ' + φ' * Real.cos θ) ^ 2 + θ' ^ 2 + (φ' * Real.sin θ) ^ 2 := by
  intro k kInv gen
  have hk_u : k ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    Matrix.exp_mem_unitaryGroup_of_mem_u (LieAlgebra.Unitary.su_le_u _
      ((LieAlgebra.Unitary.su (Fin 2)).smul_mem ψ (I_smul_su2J_mem_su 2)))
  have hkInv_eq : kInv = kᴴ := by
    dsimp [k, kInv]
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, star_trivial,
      LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_su (I_smul_su2J_mem_su 2),
      smul_neg, ← neg_smul]
  dsimp only [gen]
  rw [hkInv_eq, traceBilinForm_conj_unitary hk_u]
  set a := ψ' + φ' * Real.cos θ
  set b := θ'
  set c := φ' * Real.sin θ
  have horth : ∀ j m : Fin 3,
      LieAlgebra.Unitary.traceBilinForm (Fin 2) (I • su2J j) (I • su2J m) =
        if j = m then (1 / 2 : ℝ) else 0 :=
    traceBilinForm_I_smul_su2J
  simp only [sub_eq_add_neg, ← neg_smul, map_add, LinearMap.add_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul, horth]
  norm_num
  ring

end AdjointTrigSU2

/-! ### 4. Pauli Exponentials, Commutant, Winding Optimality, and Boozer Bridge -/

section PauliExponentialsSU2

private lemma two_smul_su2J_sq (k : Fin 3) :
    ((2 : ℂ) • su2J k) ^ 2 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [two_smul_su2J, pow_two, TauCeti.pauli_mul_self]
  have hdot : Pi.single k (1 : ℝ) ⬝ᵥ Pi.single k (1 : ℝ) = 1 := by
    fin_cases k <;> simp [dotProduct, Fin.sum_univ_three]
  simp [hdot]

private lemma two_smul_su2J_pow_even (k : Fin 3) (m : ℕ) :
    ((2 : ℂ) • su2J k) ^ (2 * m) = 1 := by
  rw [pow_mul, two_smul_su2J_sq, one_pow]

private lemma two_smul_su2J_pow_odd (k : Fin 3) (m : ℕ) :
    ((2 : ℂ) • su2J k) ^ (2 * m + 1) = (2 : ℂ) • su2J k := by
  rw [pow_succ, two_smul_su2J_pow_even, one_mul]

/-- Explicit Pauli matrix exponential
$\exp(i z J_k) = \cos(z / 2) I + i \sin(z / 2) \sigma_k$ (`main.tex` L446, L650--L679). -/
theorem exp_I_mul_su2J (k : Fin 3) (z : ℂ) :
    exp ((I * z) • su2J k) =
      Complex.cos (z / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (I * Complex.sin (z / 2)) • ((2 : ℂ) • su2J k) := by
  set w : ℂ := z / 2
  set σ : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ) • su2J k
  have harg : (I * z) • su2J k = (I * w) • σ := by
    dsimp only [w, σ]; rw [smul_smul]; congr 1; ring
  rw [harg]
  have hsq : σ ^ 2 = 1 := two_smul_su2J_sq k
  ext i j
  let f : ℕ → ℂ := fun n ↦ (↑n.factorial : ℂ)⁻¹ * (((I * w) • σ) ^ n) i j
  have hexp : HasSum f (exp ((I * w) • σ) i j) := by
    refine (Matrix.exp_series_hasSum_exp_apply ((I * w) • σ) i j).congr_fun fun n ↦ ?_
    simp [f, Rat.smul_def]
  have heven : HasSum (fun m ↦ f (2 * m)) (Complex.cos w * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j) := by
    refine ((Complex.hasSum_cos w).mul_right _).congr_fun fun m ↦ ?_
    simp only [f, smul_pow, pow_mul, hsq, one_pow, mul_pow, Complex.I_sq, Matrix.smul_apply,
      smul_eq_mul, div_eq_mul_inv]
    ring
  have hodd : HasSum (fun m ↦ f (2 * m + 1)) ((I * Complex.sin w) * σ i j) := by
    refine (((Complex.hasSum_sin w).mul_left I).mul_right _).congr_fun fun m ↦ ?_
    have hpow_odd : ((I * w) • σ) ^ (2 * m + 1) = ((I * w) ^ (2 * m + 1)) • σ := by
      rw [smul_pow, two_smul_su2J_pow_odd]
    simp only [f, hpow_odd, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv]
    rw [mul_pow, pow_succ I (2 * m), pow_mul I 2 m, Complex.I_sq]
    ring
  have hsplit := tsum_even_add_odd heven.summable hodd.summable
  rw [hexp.tsum_eq, heven.tsum_eq, hodd.tsum_eq] at hsplit
  simp [← hsplit, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

/-- Identification of $e^{i\phi J_z}$ with `TauCeti.SU2.torusExp (φ / 2)`. -/
theorem exp_I_mul_su2J_two_eq_coe_torusExp (φ : ℝ) :
    exp ((I * (φ : ℂ)) • su2J 2) =
      (TauCeti.SU2.torusExp (φ / 2) : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [exp_I_mul_su2J 2 (φ : ℂ), TauCeti.SU2.coe_torusExp,
    Complex.exp_mul_I, ← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp
  · simp [TauCeti.pauli_apply, mul_comm]
  · simp [TauCeti.pauli_apply]
  · simp [TauCeti.pauli_apply]
  · simp [TauCeti.pauli_apply, mul_comm]

/-- Explicit matrix of $e^{i\theta J_y}$. -/
theorem exp_I_mul_su2J_one (θ : ℝ) :
    exp ((I * (θ : ℂ)) • su2J 1) =
      !![(Real.cos (θ / 2) : ℂ), (Real.sin (θ / 2) : ℂ);
         -(Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)] := by
  rw [exp_I_mul_su2J 1 (θ : ℂ)]
  have hdiv : ((θ : ℂ) / 2) = ((θ / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hdiv, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [two_smul_su2J, TauCeti.pauli_apply] <;>
    ring_nf <;> norm_num

/-- At $\phi = 2\pi n$, $e^{i(2\pi n)J_z} = (-1)^n I \in \{\pm I\}$. -/
theorem exp_I_mul_two_pi_int_smul_su2J_two (n : ℤ) :
    exp ((I * ((2 * Real.pi * n : ℝ) : ℂ)) • su2J 2) =
      (-1 : ℂ) ^ n • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [exp_I_mul_su2J 2]
  have hdiv : ((2 * Real.pi * n : ℝ) : ℂ) / 2 = ((n * Real.pi : ℝ) : ℂ) := by
    push_cast; ring
  rw [hdiv, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_int_mul_pi, Real.sin_int_mul_pi]
  simp

/-- **Commutant characterization (`main.tex` L599--L605)**:
for $\sin\theta \ne 0$, $e^{i\phi J_z}$ commutes with $e^{i\theta J_y}$ iff $\phi = 2\pi n$
for some $n \in \mathbb{Z}$. -/
theorem su2_commutant_iff {θ phi : ℝ} (hθ : Real.sin θ ≠ 0) :
    Commute (exp ((I * (phi : ℂ)) • su2J 2)) (exp ((I * (θ : ℂ)) • su2J 1)) ↔
      ∃ n : ℤ, phi = 2 * Real.pi * n := by
  constructor
  · intro hcomm
    have hθ2 : Real.sin (θ / 2) ≠ 0 := by
      intro h0
      apply hθ
      rw [show θ = 2 * (θ / 2) by ring, Real.sin_two_mul, h0]
      ring
    have hmul : exp ((I * (phi : ℂ)) • su2J 2) * exp ((I * (θ : ℂ)) • su2J 1) =
        exp ((I * (θ : ℂ)) • su2J 1) * exp ((I * (phi : ℂ)) • su2J 2) := hcomm.eq
    have h01 := congrFun (congrFun hmul 0) 1
    rw [exp_I_mul_su2J 2 (phi : ℂ), exp_I_mul_su2J_one θ] at h01
    have hdiv : ((phi : ℂ) / 2) = ((phi / 2 : ℝ) : ℂ) := by push_cast; ring
    have hdivθ : ((θ : ℂ) / 2) = ((θ / 2 : ℝ) : ℂ) := by push_cast; ring
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, zero_ne_one, two_smul_su2J,
      TauCeti.pauli_apply, smul_eq_mul, Pi.single_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at h01
    norm_num at h01
    have hsin : (2 : ℂ) * I * Complex.sin ((phi : ℂ) / 2) *
        Complex.sin ((θ : ℂ) / 2) = 0 := by
      linear_combination h01
    rw [hdiv, hdivθ, ← Complex.ofReal_sin, ← Complex.ofReal_sin] at hsin
    have hsinR : Real.sin (phi / 2) = 0 := by
      rcases mul_eq_zero.mp hsin with h1 | h2
      · rcases mul_eq_zero.mp h1 with h1a | h1b
        · rcases mul_eq_zero.mp h1a with h20 | hI
          · exfalso; exact two_ne_zero h20
          · exfalso; exact Complex.I_ne_zero hI
        · exact Complex.ofReal_eq_zero.mp h1b
      · exfalso; exact hθ2 (Complex.ofReal_eq_zero.mp h2)
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsinR
    exact ⟨n, by linarith⟩
  · rintro ⟨n, rfl⟩
    rw [exp_I_mul_two_pi_int_smul_su2J_two]
    exact (Commute.one_left _).smul_left ((-1 : ℂ) ^ n)

/-- Exact winding-branch arc-length identity (`main.tex` L623--L629):
$2\pi n \sqrt{1 - (1 - \eta / (n\pi))^2} = 2\sqrt{\eta(2\pi n - \eta)}$. -/
theorem su2_winding_arcLength {η : ℝ} (hη0 : 0 < η) (hη2 : η < 2 * Real.pi)
    {n : ℕ} (hn : 1 ≤ n) :
    2 * Real.pi * n * Real.sqrt (1 - (1 - η / (n * Real.pi)) ^ 2) =
      2 * Real.sqrt (η * (2 * Real.pi * n - η)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hnpi : 0 < (n : ℝ) * Real.pi := mul_pos (by linarith) Real.pi_pos
  have hpin : Real.pi ≤ Real.pi * (n : ℝ) := le_mul_of_one_le_right Real.pi_pos.le hn1
  have hid : 1 - (1 - η / (n * Real.pi)) ^ 2 =
      (η * (2 * Real.pi * n - η)) / ((n * Real.pi) ^ 2) := by
    field_simp [hnpi.ne']
    ring
  rw [hid, Real.sqrt_div (mul_nonneg hη0.le (by linarith)), Real.sqrt_sq hnpi.le]
  field_simp [hnpi.ne']

/-- **Winding number optimality $n = 1$ (`main.tex` L624--L626)**:
for $0 < \eta < 2\pi$ and $1 \le n$, the $n = 1$ branch uniquely minimizes
$2\sqrt{\eta(2\pi n - \eta)}$. -/
theorem su2_winding_min_n_one {η : ℝ} (hη0 : 0 < η) (hη2 : η < 2 * Real.pi)
    {n : ℕ} (hn : 1 ≤ n) :
    2 * Real.sqrt (η * (2 * Real.pi - η)) ≤
        2 * Real.sqrt (η * (2 * Real.pi * n - η)) ∧
      (2 * Real.sqrt (η * (2 * Real.pi - η)) =
        2 * Real.sqrt (η * (2 * Real.pi * n - η)) ↔ n = 1) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hpin : Real.pi ≤ Real.pi * (n : ℝ) := le_mul_of_one_le_right Real.pi_pos.le hn1
  have hle : η * (2 * Real.pi - η) ≤ η * (2 * Real.pi * n - η) := by nlinarith
  refine ⟨mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) (by norm_num), ?_⟩
  constructor
  · intro heq
    by_contra hne
    have hgt : (1 : ℝ) < (n : ℝ) := lt_of_le_of_ne hn1 (Ne.symm (by exact_mod_cast hne))
    have hpin_lt : Real.pi < Real.pi * (n : ℝ) := lt_mul_of_one_lt_right Real.pi_pos hgt
    have hlt : η * (2 * Real.pi - η) < η * (2 * Real.pi * n - η) := by nlinarith
    have hsq_lt : Real.sqrt (η * (2 * Real.pi - η)) <
        Real.sqrt (η * (2 * Real.pi * n - η)) :=
      Real.sqrt_lt_sqrt (mul_nonneg hη0.le (by linarith)) hlt
    linarith
  · rintro rfl
    simp

/-- Time-optimal synthesis duration $T = \frac{2\sqrt{\eta(2\pi - \eta)}}{\Omega}$
(`main.tex` L633). -/
noncomputable def su2OptimalTime (Ω η : ℝ) : ℝ :=
  2 * Real.sqrt (η * (2 * Real.pi - η)) / Ω

/-- Definitional formula for `su2OptimalTime`. -/
theorem su2OptimalTime_def (Ω η : ℝ) :
    su2OptimalTime Ω η = 2 * Real.sqrt (η * (2 * Real.pi - η)) / Ω := by rfl

/-- Optimal turning rate $\lambda = \Omega \frac{\pi - \eta}{\sqrt{\eta(2\pi - \eta)}}$
(`eqn:lambdaturningrate`, `main.tex` L640). -/
noncomputable def su2OptimalTurnRate (Ω η : ℝ) : ℝ :=
  Ω * (Real.pi - η) / Real.sqrt (η * (2 * Real.pi - η))

/-- Definitional formula for `su2OptimalTurnRate`. -/
theorem su2OptimalTurnRate_def (Ω η : ℝ) :
    su2OptimalTurnRate Ω η = Ω * (Real.pi - η) / Real.sqrt (η * (2 * Real.pi - η)) := by rfl

/-- Optimal constant polar angle $\theta = \arccos(1 - \eta / \pi)$
(`eqn:costhetaetapi`, `main.tex` L618). -/
noncomputable def su2OptimalTheta (η : ℝ) : ℝ :=
  Real.arccos (1 - η / Real.pi)

/-- Definitional formula for `su2OptimalTheta`. -/
theorem su2OptimalTheta_def (η : ℝ) :
    su2OptimalTheta η = Real.arccos (1 - η / Real.pi) := by rfl

private lemma exp_su2J_two_conj_I_smul_su2J_zero (α : ℝ) :
    exp ((-α) • (I • su2J 2)) * (I • su2J 0) * exp (α • (I • su2J 2)) =
      Real.cos α • (I • su2J 0) + Real.sin α • (I • su2J 1) := by
  have hL : exp ((-α) • (I • su2J 2)) = exp ((I * ((-α : ℝ) : ℂ)) • su2J 2) := by
    congr 1; rw [← Complex.coe_smul, smul_smul]; push_cast; ring_nf
  have hR : exp (α • (I • su2J 2)) = exp ((I * (α : ℂ)) • su2J 2) := by
    congr 1; rw [← Complex.coe_smul, smul_smul, mul_comm]
  rw [hL, hR, exp_I_mul_su2J 2 ((-α : ℝ) : ℂ), exp_I_mul_su2J 2 (α : ℂ),
    show ((-α : ℝ) : ℂ) / 2 = -((α : ℂ) / 2) by push_cast; ring,
    Complex.cos_neg, Complex.sin_neg]
  rw [show Real.cos α • (I • su2J 0) = Complex.cos (α : ℂ) • (I • su2J 0) by
      rw [← Complex.coe_smul, Complex.ofReal_cos],
    show Real.sin α • (I • su2J 1) = Complex.sin (α : ℂ) • (I • su2J 1) by
      rw [← Complex.coe_smul, Complex.ofReal_sin]]
  have hcos : Complex.cos ((α : ℂ) / 2) ^ 2 - Complex.sin ((α : ℂ) / 2) ^ 2 =
      Complex.cos (α : ℂ) := by
    have hc := Complex.cos_two_mul ((α : ℂ) / 2)
    have hcs := Complex.cos_sq_add_sin_sq ((α : ℂ) / 2)
    rw [show (2 : ℂ) * ((α : ℂ) / 2) = (α : ℂ) by ring] at hc
    linear_combination -hc - hcs
  have hsin : 2 * Complex.sin ((α : ℂ) / 2) * Complex.cos ((α : ℂ) / 2) =
      Complex.sin (α : ℂ) := by
    have hs := Complex.sin_two_mul ((α : ℂ) / 2)
    rw [show (2 : ℂ) * ((α : ℂ) / 2) = (α : ℂ) by ring] at hs
    exact hs.symm
  have hI3 : (I : ℂ) ^ 3 = -I := by rw [pow_succ, Complex.I_sq]; ring
  rw [← hcos, ← hsin]
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp
  · simp [Matrix.mul_apply, Fin.sum_univ_two, two_smul_su2J, TauCeti.pauli_apply, su2J_apply]
  · simp only [mul_neg, Fin.isValue, two_smul_su2J, TauCeti.pauli_apply, Pi.single_eq_same,
      Complex.ofReal_one, ne_eq, Fin.reduceEq, not_false_eq_true, Pi.single_eq_of_ne,
      Complex.ofReal_zero, zero_mul, sub_self, add_zero, neg_smul, Matrix.smul_of,
      Matrix.smul_cons, smul_eq_mul, mul_one, mul_zero, Matrix.smul_empty, Matrix.neg_of,
      Matrix.neg_cons, neg_zero, Matrix.neg_empty, neg_neg, Algebra.mul_smul_comm,
      Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, su2J_apply, one_ne_zero, sub_zero,
      Fin.sum_univ_two, Matrix.one_apply_eq, zero_ne_one, Matrix.one_apply_ne,
      Matrix.cons_val_one, zero_add, one_mul, zero_sub]
    ring_nf
    simp only [Complex.I_sq, hI3]
    ring
  · simp only [mul_neg, Fin.isValue, two_smul_su2J, TauCeti.pauli_apply, Pi.single_eq_same,
      Complex.ofReal_one, ne_eq, Fin.reduceEq, not_false_eq_true, Pi.single_eq_of_ne,
      Complex.ofReal_zero, zero_mul, sub_self, add_zero, neg_smul, Matrix.smul_of,
      Matrix.smul_cons, smul_eq_mul, mul_one, mul_zero, Matrix.smul_empty, Matrix.neg_of,
      Matrix.neg_cons, neg_zero, Matrix.neg_empty, neg_neg, Algebra.mul_smul_comm,
      Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, Matrix.cons_val_one, su2J_apply, one_ne_zero, sub_zero,
      Fin.sum_univ_two, Matrix.one_apply_ne, Matrix.cons_val_zero, Matrix.one_apply_eq,
      zero_add, zero_ne_one, one_mul, zero_sub]
    ring_nf
    simp only [Complex.I_sq, hI3]
    ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, two_smul_su2J, TauCeti.pauli_apply, su2J_apply]

end PauliExponentialsSU2

section OptimalControlSU2

open scoped Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Exact $SU(2)$ constant-$\Theta$ optimal trajectory (`main.tex` L632--L680)**:
for $0 < \eta < 2\pi$ and $\Omega > 0$, taking $\Theta_0 = \theta J_y$ with
$\theta = \arccos(1 - \eta/\pi)$ and $X_K = 2\pi i J_z$ produces a smooth horizontal $SU(2)$
trajectory of duration `T = su2OptimalTime Ω η`, constant turning rate
`lam = su2OptimalTurnRate Ω η`, Hamiltonian
`-(I • (Ω • (cos(lam t) J_x + sin(lam t) J_y)))`, speed `Ω`, and final holonomy
`exp ((2η) i J_z)`. -/
theorem su2OptimalKAK_spec {Ω η : ℝ} (hη0 : 0 < η) (hη2 : η < 2 * Real.pi) (hΩ : 0 < Ω) :
    let θ := su2OptimalTheta η
    let Θ₀ := θ • su2J 1
    let X_K := (2 * Real.pi : ℝ) • (I • su2J 2)
    let T := su2OptimalTime Ω η
    let lam := su2OptimalTurnRate Ω η
    let U := constThetaKAKTraj T Θ₀ X_K
    let H := constThetaHamGen T Θ₀ X_K
    I • Θ₀ ∈ su2P.map (LieAlgebra.Unitary.su (Fin 2)).incl.toLinearMap ∧
    X_K ∈ su2K.map (LieAlgebra.Unitary.su (Fin 2)).incl ∧
    0 < T ∧
    constThetaTurnRate T Θ₀ X_K = lam • (I • su2J 2) ∧
    constThetaDriftP T Θ₀ X_K = -(I • (Ω • su2J 0)) ∧
    (∀ t : ℝ,
      H t = -(I • (Ω • (Real.cos (lam * t) • su2J 0 + Real.sin (lam * t) • su2J 1)))) ∧
    (∀ t : ℝ, U t ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
    (∀ t : ℝ, HasDerivAt U (H t * U t) t) ∧
    (∀ t : ℝ, 2 * LieAlgebra.Unitary.traceBilinForm (Fin 2) (H t) (H t) = Ω ^ 2) ∧
    U T * (U 0)ᴴ = exp (((2 * η : ℝ) : ℂ) • (I • su2J 2)) := by
  intro θ Θ₀ X_K T lam U H
  have hS_pos : 0 < Real.sqrt (η * (2 * Real.pi - η)) :=
    Real.sqrt_pos.mpr (mul_pos hη0 (by linarith))
  have hS_ne : Real.sqrt (η * (2 * Real.pi - η)) ≠ 0 := hS_pos.ne'
  have hT_pos : 0 < T := div_pos (mul_pos (by norm_num) hS_pos) hΩ
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hbd1 : -1 ≤ 1 - η / Real.pi := by
    have : η / Real.pi < 2 := (div_lt_iff₀ hpi).mpr (by linarith)
    linarith
  have hbd2 : 1 - η / Real.pi ≤ 1 := by
    have : 0 < η / Real.pi := div_pos hη0 hpi
    linarith
  have hcos_θ : Real.cos θ = 1 - η / Real.pi := Real.cos_arccos hbd1 hbd2
  have hsin_θ : Real.sin θ = Real.sqrt (η * (2 * Real.pi - η)) / Real.pi := by
    dsimp only [θ, su2OptimalTheta]
    rw [Real.sin_arccos]
    have h := su2_winding_arcLength hη0 hη2 (le_refl 1)
    simp only [Nat.cast_one, one_mul, mul_one] at h
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    calc Real.sqrt (1 - (1 - η / Real.pi) ^ 2)
        = (2 * Real.pi * Real.sqrt (1 - (1 - η / Real.pi) ^ 2)) / (2 * Real.pi) := by
          field_simp [h2pi]
      _ = (2 * Real.sqrt (η * (2 * Real.pi - η))) / (2 * Real.pi) := by rw [h]
      _ = Real.sqrt (η * (2 * Real.pi - η)) / Real.pi := by field_simp [hpi.ne']
  have hΘ_eq : Θ₀ = (θ : ℂ) • su2J 1 := (Complex.coe_smul θ (su2J 1)).symm
  have hΘ : I • Θ₀ ∈ su2P.map (LieAlgebra.Unitary.su (Fin 2)).incl.toLinearMap := by
    have hmem : I • Θ₀ = θ • (I • su2J 1) := by rw [hΘ_eq, ← Complex.coe_smul, smul_comm]
    rw [hmem]
    exact (su2P.map (LieAlgebra.Unitary.su (Fin 2)).incl.toLinearMap).smul_mem θ
      I_smul_su2J_one_mem_su2P
  have hX : X_K ∈ su2K.map (LieAlgebra.Unitary.su (Fin 2)).incl :=
    (su2K.map (LieAlgebra.Unitary.su (Fin 2)).incl).smul_mem (2 * Real.pi)
      I_smul_su2J_two_mem_su2K
  have hadCos_val : adCos Θ₀ X_K = (2 * (Real.pi - η)) • (I • su2J 2) := by
    dsimp only [X_K]
    rw [hΘ_eq, show (2 * Real.pi : ℝ) • (I • su2J 2) =
      ((2 * Real.pi : ℝ) : ℂ) • (I • su2J 2) from (Complex.coe_smul _ _).symm,
      map_smul, su2_adCos, hcos_θ, ← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul,
      Complex.coe_smul]
    congr 1
    field_simp [hpi.ne']
  have hIadSin_val : I • adSin Θ₀ X_K =
      -(2 * Real.sqrt (η * (2 * Real.pi - η))) • (I • su2J 0) := by
    dsimp only [X_K]
    rw [hΘ_eq, show (2 * Real.pi : ℝ) • (I • su2J 2) =
      ((2 * Real.pi : ℝ) : ℂ) • (I • su2J 2) from (Complex.coe_smul _ _).symm,
      map_smul, smul_comm I ((2 * Real.pi : ℝ) : ℂ), su2_I_smul_adSin, smul_neg,
      hsin_θ, ← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul, Complex.coe_smul,
      neg_smul]
    congr 2
    field_simp [hpi.ne']
  have hΛ : constThetaTurnRate T Θ₀ X_K = lam • (I • su2J 2) := by
    rw [constThetaTurnRate_def, hadCos_val, smul_smul]
    congr 1
    dsimp only [T, lam, su2OptimalTime, su2OptimalTurnRate]
    field_simp [hS_ne, hΩ.ne']
  have hP0 : constThetaDriftP T Θ₀ X_K = -(I • (Ω • su2J 0)) := by
    rw [constThetaDriftP_def, hIadSin_val, smul_smul,
      show -(I • (Ω • su2J 0)) = (-Ω) • (I • su2J 0) by
        rw [neg_smul, ← Complex.coe_smul, smul_comm, Complex.coe_smul]]
    congr 1
    dsimp only [T, su2OptimalTime]
    field_simp [hS_ne, hΩ.ne']
  have hH_eq : ∀ t : ℝ,
      H t = -(I • (Ω • (Real.cos (lam * t) • su2J 0 + Real.sin (lam * t) • su2J 1))) := by
    intro t
    have hP0' : constThetaDriftP T Θ₀ X_K = -(Ω • (I • su2J 0)) := by
      rw [hP0, ← Complex.coe_smul, smul_comm, Complex.coe_smul]
    dsimp only [H]
    rw [constThetaHamGen_def, hΛ, hP0', mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc,
      smul_smul (-t) lam, smul_smul t lam,
      show -t * lam = -(lam * t) by ring, show t * lam = lam * t by ring,
      exp_su2J_two_conj_I_smul_su2J_zero (lam * t)]
    congr 1
    simp only [← Complex.coe_smul, smul_add, smul_smul]
    congr 2 <;> ring
  have hMem : ∀ t : ℝ, U t ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    fun t ↦ (constThetaTraj_mem_specialUnitary su2_isSymmetricDecomposition T hΘ hX t).2.2.2
  have hDeriv : ∀ t : ℝ, HasDerivAt U (H t * U t) t :=
    fun t ↦ hasDerivAt_constThetaKAK T Θ₀ X_K t
  have hNorm : ∀ t : ℝ, 2 * LieAlgebra.Unitary.traceBilinForm (Fin 2) (H t) (H t) = Ω ^ 2 := by
    intro t
    have hsplit : I • (Ω • (Real.cos (lam * t) • su2J 0 + Real.sin (lam * t) • su2J 1)) =
        (Ω * Real.cos (lam * t)) • (I • su2J 0) +
          (Ω * Real.sin (lam * t)) • (I • su2J 1) := by
      simp only [← Complex.coe_smul, smul_add, smul_smul]
      congr 2 <;> push_cast <;> ring
    rw [hH_eq t, hsplit]
    have horth : ∀ j m : Fin 3,
        LieAlgebra.Unitary.traceBilinForm (Fin 2) (I • su2J j) (I • su2J m) =
          if j = m then (1 / 2 : ℝ) else 0 :=
      traceBilinForm_I_smul_su2J
    simp only [map_neg, LinearMap.neg_apply, map_add, LinearMap.add_apply,
      map_smul, LinearMap.smul_apply, smul_eq_mul, horth]
    norm_num
    linear_combination Ω ^ 2 * Real.cos_sq_add_sin_sq (lam * t)
  have hU0_conj : (U 0)ᴴ = exp (-(I • Θ₀)) := by
    have hΘ_su : I • Θ₀ ∈ LieAlgebra.Unitary.su (Fin 2) := by
      obtain ⟨y, _, hy⟩ := Submodule.mem_map.mp hΘ
      exact hy ▸ y.2
    dsimp only [U]
    rw [constThetaKAKTraj_def, neg_zero, zero_smul, zero_div, zero_smul, NormedSpace.exp_zero,
      one_mul, mul_one, ← Matrix.exp_conjTranspose,
      LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_su hΘ_su]
  have hexp_XK : exp X_K = (-1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have harg : X_K = (I * ((2 * Real.pi * (1 : ℤ) : ℝ) : ℂ)) • su2J 2 := by
      dsimp only [X_K]
      rw [← Complex.coe_smul, smul_smul]
      congr 1
      push_cast
      ring
    rw [harg, exp_I_mul_two_pi_int_smul_su2J_two 1]
    simp
  have hcomm : Commute (exp X_K) (exp (I • Θ₀)) := by
    rw [hexp_XK]
    exact (Commute.one_left _).neg_left
  have hca : Commute (adCos Θ₀ X_K) X_K := by
    rw [hadCos_val]
    exact ((Commute.refl (I • su2J 2)).smul_left _).smul_right _
  have hhol : U T * (U 0)ᴴ = exp (((2 * η : ℝ) : ℂ) • (I • su2J 2)) := by
    have hdiff : X_K - adCos Θ₀ X_K = ((2 * η : ℝ) : ℂ) • (I • su2J 2) := by
      dsimp only [X_K]
      rw [hadCos_val, ← sub_smul, Complex.coe_smul]
      congr 2
      ring
    rw [hU0_conj, (constThetaTraj_commutant_holonomy hT_pos.ne' hcomm).2 hca, hdiff]
  exact ⟨hΘ, hX, hT_pos, hΛ, hP0, hH_eq, hMem, hDeriv, hNorm, hhol⟩

/-- **Boozer (2012) recovery (`main.tex` L683--L694)**:
substituting $\eta = \eta_B / 2$, $\Omega = 2\Omega_B$, and $\nu = 1 - \eta_B / (2\pi)$
recovers $\lambda = \Omega_B \frac{2\nu}{\sqrt{1 - \nu^2}}$ and
$T = \frac{\pi \sqrt{1 - \nu^2}}{\Omega_B}$. -/
theorem su2_boozer_bridge {ηB ΩB : ℝ} (hη0 : 0 < ηB) (hη4 : ηB < 4 * Real.pi)
    (hΩ : 0 < ΩB) :
    let η := ηB / 2
    let Ω := 2 * ΩB
    let ν := 1 - ηB / (2 * Real.pi)
    0 < 1 - ν ^ 2 ∧
    su2OptimalTurnRate Ω η = ΩB * (2 * ν / Real.sqrt (1 - ν ^ 2)) ∧
    su2OptimalTime Ω η = Real.pi * Real.sqrt (1 - ν ^ 2) / ΩB := by
  intro η Ω ν
  have hη0' : 0 < η := by dsimp [η]; linarith
  have hη2' : η < 2 * Real.pi := by dsimp [η]; linarith
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hid : 1 - ν ^ 2 = η * (2 * Real.pi - η) / Real.pi ^ 2 := by
    dsimp only [ν, η]
    field_simp [hpi.ne']
    ring
  have hpos : 0 < 1 - ν ^ 2 := by
    rw [hid]
    exact div_pos (mul_pos hη0' (by linarith)) (sq_pos_of_pos hpi)
  have hsqrt : Real.sqrt (1 - ν ^ 2) = Real.sqrt (η * (2 * Real.pi - η)) / Real.pi := by
    rw [hid, Real.sqrt_div (mul_nonneg hη0'.le (by linarith)), Real.sqrt_sq hpi.le]
  have hS_ne : Real.sqrt (η * (2 * Real.pi - η)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos hη0' (by linarith))).ne'
  have hν_eq : ν = (Real.pi - η) / Real.pi := by
    dsimp only [ν, η]
    field_simp [hpi.ne']
  refine ⟨hpos, ?_, ?_⟩
  · rw [su2OptimalTurnRate_def, hsqrt, hν_eq]
    dsimp only [Ω]
    field_simp [hS_ne, hpi.ne']
  · rw [su2OptimalTime_def, hsqrt]
    dsimp only [Ω]
    field_simp [hpi.ne', hΩ.ne']

/-- Joint non-vacuity witness for `ConstantThetaOptimalityConjecture` at $n = 2$ with
`(su2K, su2P)`, confirming that all hypotheses hold simultaneously on `su (Fin 2)` and both
`sInf` sets in the conjecture are nonempty and bounded below
(`constTheta_control_realizes_cost`). -/
theorem nonvacuous_constantThetaOptimalityConjecture_su2 :
    ∃ (K : LieSubalgebra ℝ (LieAlgebra.Unitary.su (Fin 2)))
      (P : Submodule ℝ (LieAlgebra.Unitary.su (Fin 2)))
      (hKP : LieAlgebra.IsSymmetricDecomposition K P)
      (X_K : Matrix (Fin 2) (Fin 2) ℂ) (Ω : ℝ),
      hKP.bracketSpanLieIdeal = ⊤ ∧
      X_K ∈ K.map (LieAlgebra.Unitary.su (Fin 2)).incl ∧
      0 < Ω ∧
      (let KMat := K.map (LieAlgebra.Unitary.su (Fin 2)).incl
       let PMat := P.map (LieAlgebra.Unitary.su (Fin 2)).incl.toLinearMap
       let normSq := fun A : Matrix (Fin 2) (Fin 2) ℂ ↦
         LieAlgebra.Unitary.traceBilinForm (Fin 2) A A
       let constSet := {L : ℝ | ∃ Θ Φ : Matrix (Fin 2) (Fin 2) ℂ,
         I • Θ ∈ PMat ∧ Φ ∈ KMat ∧ Commute (exp Φ) (exp (I • Θ)) ∧
         exp (-(adCos Θ Φ)) * exp Φ = exp X_K ∧
         L = Real.sqrt (normSq (I • adSin Θ Φ))}
       let ctrlSet := {L : ℝ | ∃ (T : ℝ) (U H : ℝ → Matrix (Fin 2) (Fin 2) ℂ),
         0 < T ∧ U 0 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
         (∀ t ∈ Set.Icc (0 : ℝ) T, H t ∈ PMat ∧ normSq (H t) ≤ Ω ^ 2 ∧
           HasDerivAt U (H t * U t) t) ∧
         U T * (U 0)ᴴ = exp X_K ∧ L = Ω * T}
       constSet.Nonempty ∧ BddBelow constSet ∧ ctrlSet.Nonempty ∧ BddBelow ctrlSet) := by
  let η : ℝ := Real.pi / 2
  let Ω : ℝ := 1
  have hη0 : 0 < η := by positivity [Real.pi_pos]
  have hη2 : η < 2 * Real.pi := by dsimp [η]; linarith [Real.pi_pos]
  have hΩ : (0 : ℝ) < Ω := one_pos
  let X_K : Matrix (Fin 2) (Fin 2) ℂ := ((2 * η : ℝ) : ℂ) • (I • su2J 2)
  let Θ : Matrix (Fin 2) (Fin 2) ℂ := su2OptimalTheta η • su2J 1
  let Φ : Matrix (Fin 2) (Fin 2) ℂ := (2 * Real.pi : ℝ) • (I • su2J 2)
  have hspec := su2OptimalKAK_spec hη0 hη2 hΩ
  dsimp only at hspec
  rcases hspec with ⟨hΘ, hΦ, hT_pos, _, _, _, _, _, hNorm, hhol_traj⟩
  have hXK_mem : X_K ∈ su2K.map (LieAlgebra.Unitary.su (Fin 2)).incl := by
    dsimp only [X_K]
    rw [Complex.coe_smul]
    exact (su2K.map (LieAlgebra.Unitary.su (Fin 2)).incl).smul_mem (2 * η)
      I_smul_su2J_two_mem_su2K
  have hexp_Φ : exp Φ = (-1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have harg : Φ = (I * ((2 * Real.pi * (1 : ℤ) : ℝ) : ℂ)) • su2J 2 := by
      dsimp only [Φ]
      rw [← Complex.coe_smul, smul_smul]
      congr 1
      push_cast
      ring
    rw [harg, exp_I_mul_two_pi_int_smul_su2J_two 1]
    simp
  have hcomm : Commute (exp Φ) (exp (I • Θ)) := by
    rw [hexp_Φ]
    exact (Commute.one_left _).neg_left
  have hU0_conj : (constThetaKAKTraj (su2OptimalTime Ω η) Θ Φ 0)ᴴ = exp (-(I • Θ)) := by
    have hΘ_su : I • Θ ∈ LieAlgebra.Unitary.su (Fin 2) := by
      obtain ⟨y, _, hy⟩ := Submodule.mem_map.mp hΘ
      exact hy ▸ y.2
    rw [constThetaKAKTraj_def, neg_zero, zero_smul, zero_div, zero_smul, NormedSpace.exp_zero,
      one_mul, mul_one, ← Matrix.exp_conjTranspose,
      LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_su hΘ_su]
  have hhol_conj : exp (-(adCos Θ Φ)) * exp Φ = exp X_K := by
    have h1 := (constThetaTraj_commutant_holonomy hT_pos.ne' hcomm).1
    rw [← hU0_conj] at h1
    exact h1.symm.trans hhol_traj
  have hsin_ne : I • adSin Θ Φ ≠ 0 := by
    intro h0
    have hcontra := hNorm 0
    have hP_zero : constThetaDriftP (su2OptimalTime Ω η) Θ Φ = 0 := by
      rw [constThetaDriftP_def, h0, smul_zero]
    have hH_zero : constThetaHamGen (su2OptimalTime Ω η) Θ Φ 0 = 0 := by
      rw [constThetaHamGen_def, hP_zero, mul_zero, zero_mul]
    rw [hH_zero, map_zero] at hcontra
    norm_num [Ω] at hcontra
  have hreal := constTheta_control_realizes_cost su2_isSymmetricDecomposition
    hΘ hΦ hcomm hhol_conj hsin_ne hΩ
  rcases hreal with ⟨hT_r, hU0_r, hCtrl_r, hHol_r, hCost_r⟩
  refine ⟨su2K, su2P, su2_isSymmetricDecomposition, X_K, Ω, su2_bracketSpan_eq_top,
    hXK_mem, hΩ, ?_⟩
  refine ⟨⟨_, Θ, Φ, hΘ, hΦ, hcomm, hhol_conj, rfl⟩,
    ⟨0, fun L hL ↦ by obtain ⟨_, _, _, _, _, _, rfl⟩ := hL; exact Real.sqrt_nonneg _⟩,
    ⟨_, _, _, _, hT_r, hU0_r, hCtrl_r, hHol_r, hCost_r.symm⟩,
    ⟨0, fun L hL ↦ by
      obtain ⟨T, _, _, hT, _, _, _, rfl⟩ := hL
      exact (mul_pos hΩ hT).le⟩⟩

end OptimalControlSU2

end Papers.arxiv_2404_02358
