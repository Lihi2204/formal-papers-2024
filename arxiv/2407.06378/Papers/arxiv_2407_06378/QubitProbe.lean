module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John E. Gough, Nina H. Amini, "An Exact
   Formula for Quantum Entropy Production along Quantum Trajectories", arXiv:2407.06378 (v1),
   https://arxiv.org/abs/2407.06378. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2407_06378.DiscreteEvolution

/-!
# Generic Qubit-Probe Model, GKLS Duality, and Discrete Quantum Filter

Formalization of Section 2.2 (`main.tex`, ll. 265–387, plus ll. 121, 612) of John E. Gough and
Nina H. Amini, *An Exact Formula for Quantum Entropy Production along Quantum Trajectories*
(`arXiv:2407.06378v1`): qubit ancilla & $2 \times 2$ blocks (`ket1`, `ket0`, `qubitZeroState`,
`block2x2`), one-step unitary $V(\tau)$ & GKLS duality (`stepGen`, `stepUnitary`, `effDissipOp`,
`effTopLeftOp`, `heisenbergGKLS`, `singleGKLS`, `trace_mul_heisenbergGKLS`), small-$\tau$
expansions and the l. 303 `(0, 0)` counterexample (`not_exists_stepUnitary_printed_approx_fin2`),
and homodyne readout, innovations, and discrete filter (`homodyneZ`, `homodyneProj`,
`heisenbergHomodyneObs`, `homodyneSignal`, `homodyneReadoutInc`, `homodyneInnov`,
`exists_pos_norm_condStepState_homodyne_sub_le`).

## Source correspondence

Cites `main.tex` (`arXiv:2407.06378v1`, ll. 265–387, 121, 612),
including `\label{eq:discrete_filter}` (l. 368).

## Formalization Notes

In `main.tex` l. 303 (`arXiv:2407.06378v1`), the $(0, 0)$ block of $V(\tau)$ is printed as
$I_s + \tau K$ (`effDissipOp`), whereas the true $O(\tau)$ expansion uses $-\frac{1}{2} L L^\ast -
i H$ (`effTopLeftOp`). Whenever $[L, L^\ast] \neq 0$,
`not_exists_stepUnitary_printed_approx_of_not_commute` (and
`not_exists_stepUnitary_printed_approx_fin2` for $H = 0$, $L = |1\rangle\langle 0|$) refutes this
$O(\tau^{3/2})$ approximation, while `exists_norm_joint_stepUnitary_sub_le` and
`exists_norm_uncondStep_sub_le_sq` show the joint state and $\mathcal{V}_s \rho$ are unaffected.
-/

public section
noncomputable section
open scoped CStarAlgebra ComplexOrder Kronecker Matrix MatrixOrder
namespace Papers.arxiv_2407_06378

/-! ### Qubit Ancilla and $2 \times 2$ Block Operator Representation -/

/-- Qubit ancilla basis vector $|1\rangle = [1, 0]^T$ (`0 : Fin 2` indexes top component). -/
def ket1 : Fin 2 → ℂ := ![1, 0]
@[simp, grind =] theorem ket1_zero : ket1 0 = 1 := by simp [ket1]
@[simp, grind =] theorem ket1_one : ket1 1 = 0 := by simp [ket1]
/-- Qubit ancilla basis vector $|0\rangle = [0, 1]^T$ (`1 : Fin 2` indexes bottom component). -/
def ket0 : Fin 2 → ℂ := ![0, 1]
@[simp, grind =] theorem ket0_zero : ket0 0 = 0 := by simp [ket0]
@[simp, grind =] theorem ket0_one : ket0 1 = 1 := by simp [ket0]

/-- Initial qubit probe density matrix $\sigma = |0\rangle\langle 0|$ before measurement. -/
def qubitZeroState : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
@[simp, grind =] theorem qubitZeroState_apply (i j : Fin 2) :
    qubitZeroState i j = if i = 1 ∧ j = 1 then 1 else 0 := by rfl
theorem qubitZeroState_eq_vecMulVec : qubitZeroState = Matrix.vecMulVec ket0 (star ket0) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply]
@[simp, grind =] theorem conjTranspose_qubitZeroState : qubitZeroStateᴴ = qubitZeroState := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp, grind =] theorem trace_qubitZeroState : qubitZeroState.trace = 1 := by simp [Matrix.trace]
theorem posSemidef_qubitZeroState : qubitZeroState.PosSemidef :=
  (show qubitZeroStateᴴ * qubitZeroState = qubitZeroState by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]) ▸
    Matrix.posSemidef_conjTranspose_mul_self qubitZeroState
/-- The initial qubit probe state $\sigma = |0\rangle\langle 0|$ is a density matrix. -/
theorem isDensityMatrix_qubitZeroState : qubitZeroState.IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨posSemidef_qubitZeroState, trace_qubitZeroState⟩

section Block2x2
variable {s : Type*}

/-- Operator on $\mathfrak{h}_s \otimes \mathbb{C}^2$ as $\begin{bmatrix} A & B \\ C & D
\end{bmatrix}$ (`0` $\mapsto |1\rangle$, `1` $\mapsto |0\rangle$). -/
def block2x2 (A B C D : Matrix s s ℂ) : Matrix (s × Fin 2) (s × Fin 2) ℂ := Matrix.of fun p q ↦
  match p.2, q.2 with
  | 0, 0 => A p.1 q.1 | 0, 1 => B p.1 q.1 | 1, 0 => C p.1 q.1 | 1, 1 => D p.1 q.1
theorem block2x2_apply (A B C D : Matrix s s ℂ) (p q : s × Fin 2) : block2x2 A B C D p q =
    match p.2, q.2 with
    | 0, 0 => A p.1 q.1 | 0, 1 => B p.1 q.1 | 1, 0 => C p.1 q.1 | 1, 1 => D p.1 q.1 := by rfl
@[simp, grind =] theorem block2x2_apply_zero_zero (A B C D : Matrix s s ℂ) (i j : s) :
    block2x2 A B C D (i, 0) (j, 0) = A i j := by rfl
@[simp, grind =] theorem block2x2_apply_zero_one (A B C D : Matrix s s ℂ) (i j : s) :
    block2x2 A B C D (i, 0) (j, 1) = B i j := by rfl
@[simp, grind =] theorem block2x2_apply_one_zero (A B C D : Matrix s s ℂ) (i j : s) :
    block2x2 A B C D (i, 1) (j, 0) = C i j := by rfl
@[simp, grind =] theorem block2x2_apply_one_one (A B C D : Matrix s s ℂ) (i j : s) :
    block2x2 A B C D (i, 1) (j, 1) = D i j := by rfl
/-- Kronecker expansion $A \otimes |1\rangle\langle 1| + B \otimes |1\rangle\langle 0| +
C \otimes |0\rangle\langle 1| + D \otimes |0\rangle\langle 0|$ of `block2x2 A B C D`. -/
theorem block2x2_eq_kronecker_sum (A B C D : Matrix s s ℂ) : block2x2 A B C D =
    A ⊗ₖ Matrix.vecMulVec ket1 (star ket1) + B ⊗ₖ Matrix.vecMulVec ket1 (star ket0) +
    C ⊗ₖ Matrix.vecMulVec ket0 (star ket1) + D ⊗ₖ Matrix.vecMulVec ket0 (star ket0) := by
  ext ⟨_, a⟩ ⟨_, b⟩; fin_cases a <;> fin_cases b <;> simp [Matrix.vecMulVec_apply]
@[simp, grind =] theorem block2x2_zero : block2x2 (0 : Matrix s s ℂ) 0 0 0 = 0 := by
  ext ⟨_, a⟩ ⟨_, b⟩; fin_cases a <;> fin_cases b <;> simp
@[simp, grind =] theorem block2x2_one [DecidableEq s] : block2x2 (1 : Matrix s s ℂ) 0 0 1 = 1 := by
  ext ⟨_, a⟩ ⟨_, b⟩; fin_cases a <;> fin_cases b <;> simp [Matrix.one_apply]
@[simp, grind =] theorem block2x2_add (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix s s ℂ) :
    block2x2 A₁ B₁ C₁ D₁ + block2x2 A₂ B₂ C₂ D₂ =
      block2x2 (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) := by
  ext ⟨_, a⟩ ⟨_, b⟩; fin_cases a <;> fin_cases b <;> simp
@[simp, grind =] theorem block2x2_neg (A B C D : Matrix s s ℂ) :
    -block2x2 A B C D = block2x2 (-A) (-B) (-C) (-D) := by
  ext ⟨_, a⟩ ⟨_, b⟩; fin_cases a <;> fin_cases b <;> simp
@[simp, grind =] theorem block2x2_sub (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix s s ℂ) :
    block2x2 A₁ B₁ C₁ D₁ - block2x2 A₂ B₂ C₂ D₂ =
      block2x2 (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  ext ⟨_, a⟩ ⟨_, b⟩; fin_cases a <;> fin_cases b <;> simp
@[simp, grind =] theorem block2x2_smul {R : Type*} [SMul R ℂ] (c : R) (A B C D : Matrix s s ℂ) :
    c • block2x2 A B C D = block2x2 (c • A) (c • B) (c • C) (c • D) := by
  ext ⟨_, a⟩ ⟨_, b⟩; fin_cases a <;> fin_cases b <;> simp
@[simp, grind =] theorem block2x2_mul [Fintype s] (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix s s ℂ) :
    block2x2 A₁ B₁ C₁ D₁ * block2x2 A₂ B₂ C₂ D₂ = block2x2
      (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂) (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  ext ⟨_, a⟩ ⟨_, b⟩; fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_add_distrib]
@[simp, grind =] theorem block2x2_conjTranspose (A B C D : Matrix s s ℂ) :
    (block2x2 A B C D)ᴴ = block2x2 Aᴴ Cᴴ Bᴴ Dᴴ := by
  ext ⟨_, a⟩ ⟨_, b⟩; fin_cases a <;> fin_cases b <;> simp
/-- Partial trace over the qubit ancilla sums the diagonal operator blocks $A + D$. -/
@[simp, grind =] theorem partialTraceRight_block2x2 (A B C D : Matrix s s ℂ) :
    (block2x2 A B C D).partialTraceRight = A + D := by
  ext; simp [Matrix.partialTraceRight_apply, Fin.sum_univ_two]
/-- Tensoring $\rho$ with $\sigma = |0\rangle\langle 0|$ places $\rho$ in the `(1, 1)` block. -/
theorem kronecker_qubitZeroState (ρ : Matrix s s ℂ) : ρ ⊗ₖ qubitZeroState = block2x2 0 0 0 ρ := by
  ext ⟨_, a⟩ ⟨_, b⟩; fin_cases a <;> fin_cases b <;> simp

end Block2x2

/-! ### One-Step Unitary $V(\tau)$ and GKLS Generator Duality -/

section UnitaryAndGKLS
variable {s : Type*}

/-- Skew-Hermitian exponent $-i\tau H \otimes I_a + \sqrt{\tau} L \otimes |1\rangle\langle 0| -
\sqrt{\tau} L^\ast \otimes |0\rangle\langle 1|$ of $V(\tau)$. -/
def stepGen (τ : ℝ) (H L : Matrix s s ℂ) : Matrix (s × Fin 2) (s × Fin 2) ℂ := block2x2
  ((-Complex.I * τ) • H) ((Real.sqrt τ : ℂ) • L) (-(Real.sqrt τ : ℂ) • Lᴴ) ((-Complex.I * τ) • H)
theorem stepGen_def (τ : ℝ) (H L : Matrix s s ℂ) : stepGen τ H L = block2x2
    ((-Complex.I * τ) • H) ((Real.sqrt τ : ℂ) • L) (-(Real.sqrt τ : ℂ) • Lᴴ)
    ((-Complex.I * τ) • H) := by rfl
@[simp, grind =] theorem stepGen_zero (H L : Matrix s s ℂ) : stepGen 0 H L = 0 := by
  simp [stepGen_def]
theorem stepGen_eq_kronecker (τ : ℝ) (H L : Matrix s s ℂ) :
    stepGen τ H L = (-Complex.I * τ) • (H ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
      (Real.sqrt τ : ℂ) • (L ⊗ₖ Matrix.vecMulVec ket1 (star ket0)) -
      (Real.sqrt τ : ℂ) • (Lᴴ ⊗ₖ Matrix.vecMulVec ket0 (star ket1)) := by
  ext ⟨_, a⟩ ⟨_, b⟩; fin_cases a <;> fin_cases b <;> simp [stepGen_def, Matrix.vecMulVec_apply]
/-- For Hermitian $H$, `stepGen τ H L` is skew-Hermitian. -/
theorem stepGen_conjTranspose_eq_neg {H : Matrix s s ℂ} (hH : H.IsHermitian) (τ : ℝ)
    (L : Matrix s s ℂ) : (stepGen τ H L)ᴴ = -stepGen τ H L := by
  simp [stepGen_def, Matrix.conjTranspose_smul, hH.eq]

/-- Exact one-step system-probe coupling unitary $V(\tau) = \exp(\mathrm{stepGen}\,\tau\,H\,L)$. -/
def stepUnitary [Fintype s] [DecidableEq s] (τ : ℝ) (H L : Matrix s s ℂ) :
    Matrix (s × Fin 2) (s × Fin 2) ℂ := NormedSpace.exp (stepGen τ H L)
theorem stepUnitary_def [Fintype s] [DecidableEq s] (τ : ℝ) (H L : Matrix s s ℂ) :
    stepUnitary τ H L = NormedSpace.exp (stepGen τ H L) := by rfl
@[simp, grind =] theorem stepUnitary_zero [Fintype s] [DecidableEq s] (H L : Matrix s s ℂ) :
    stepUnitary 0 H L = 1 := by simp [stepUnitary_def, NormedSpace.exp_zero]
/-- When $H$ is Hermitian, `stepUnitary τ H L` belongs to `Matrix.unitaryGroup (s × Fin 2) ℂ`. -/
theorem stepUnitary_mem_unitaryGroup [Fintype s] [DecidableEq s] {H : Matrix s s ℂ}
    (hH : H.IsHermitian) (τ : ℝ) (L : Matrix s s ℂ) :
    stepUnitary τ H L ∈ Matrix.unitaryGroup (s × Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, stepUnitary_def,
    ← Matrix.exp_conjTranspose, stepGen_conjTranspose_eq_neg hH τ L,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl (stepGen τ H L)).neg_left, neg_add_cancel,
    NormedSpace.exp_zero]

/-- Effective non-Hermitian damping operator $K = -\frac{1}{2} L^\ast L - i H$. -/
def effDissipOp [Fintype s] (H L : Matrix s s ℂ) : Matrix s s ℂ :=
  -(1 / 2 : ℂ) • (Lᴴ * L) - Complex.I • H
theorem effDissipOp_def [Fintype s] (H L : Matrix s s ℂ) :
    effDissipOp H L = -(1 / 2 : ℂ) • (Lᴴ * L) - Complex.I • H := by rfl
theorem conjTranspose_effDissipOp [Fintype s] {H : Matrix s s ℂ} (hH : H.IsHermitian)
    (L : Matrix s s ℂ) : (effDissipOp H L)ᴴ = -(1 / 2 : ℂ) • (Lᴴ * L) + Complex.I • H := by
  rw [effDissipOp_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH.eq]
  ext; simp
/-- True $O(\tau)$ top-left block operator $-\frac{1}{2} L L^\ast - i H$ of $V(\tau)$. -/
def effTopLeftOp [Fintype s] (H L : Matrix s s ℂ) : Matrix s s ℂ :=
  -(1 / 2 : ℂ) • (L * Lᴴ) - Complex.I • H
theorem effTopLeftOp_def [Fintype s] (H L : Matrix s s ℂ) :
    effTopLeftOp H L = -(1 / 2 : ℂ) • (L * Lᴴ) - Complex.I • H := by rfl
/-- `effTopLeftOp H L = effDissipOp H L` iff $L$ is normal ($[L, L^\ast] = 0$). -/
theorem effTopLeftOp_eq_effDissipOp_iff [Fintype s] (H L : Matrix s s ℂ) :
    effTopLeftOp H L = effDissipOp H L ↔ Commute L Lᴴ := by
  rw [effTopLeftOp_def, effDissipOp_def, sub_left_inj,
    smul_right_inj (by norm_num : -(1 / 2 : ℂ) ≠ 0), Commute, SemiconjBy]

/-- Heisenberg-picture GKLS Lindblad generator
$\mathcal{L}(X) = -i[X, H] + \sum_k \bigl(L_k^\ast X L_k - \frac{1}{2}(L_k^\ast L_k X +
X L_k^\ast L_k)\bigr)$. -/
def heisenbergGKLS {ι : Type*} [Fintype s] [Fintype ι] (H : Matrix s s ℂ)
    (L : ι → Matrix s s ℂ) : Module.End ℂ (Matrix s s ℂ) where
  toFun X := (-Complex.I) • (X * H - H * X) +
    ∑ k : ι, ((L k)ᴴ * X * L k - (1 / 2 : ℂ) • ((L k)ᴴ * L k * X + X * (L k)ᴴ * L k))
  map_add' _ _ := by
    simp only [mul_add, add_mul, smul_add, smul_sub, add_add_add_comm, ← Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (by abel) (Finset.sum_congr rfl fun _ _ ↦ by abel)
  map_smul' c _ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_add, RingHom.id_apply,
      Finset.smul_sum, smul_comm (-Complex.I) c, smul_comm (1 / 2 : ℂ) c]
theorem heisenbergGKLS_def {ι : Type*} [Fintype s] [Fintype ι] (H : Matrix s s ℂ)
    (L : ι → Matrix s s ℂ) : ⇑(heisenbergGKLS H L) = fun X ↦ (-Complex.I) • (X * H - H * X) +
      ∑ k : ι, ((L k)ᴴ * X * L k - (1 / 2 : ℂ) • ((L k)ᴴ * L k * X + X * (L k)ᴴ * L k)) := by rfl
@[simp, grind =] theorem heisenbergGKLS_apply {ι : Type*} [Fintype s] [Fintype ι]
    (H : Matrix s s ℂ) (L : ι → Matrix s s ℂ) (X : Matrix s s ℂ) :
    heisenbergGKLS H L X = (-Complex.I) • (X * H - H * X) +
      ∑ k : ι, ((L k)ᴴ * X * L k - (1 / 2 : ℂ) • ((L k)ᴴ * L k * X + X * (L k)ᴴ * L k)) := by rfl
theorem heisenbergGKLS_eq_commutator_sum {ι : Type*} [Fintype s] [Fintype ι]
    (H : Matrix s s ℂ) (L : ι → Matrix s s ℂ) (X : Matrix s s ℂ) :
    heisenbergGKLS H L X = (-Complex.I) • (X * H - H * X) +
      ∑ k : ι, ((1 / 2 : ℂ) • (((L k)ᴴ * X - X * (L k)ᴴ) * L k) +
        (1 / 2 : ℂ) • ((L k)ᴴ * (X * L k - L k * X))) := by
  rw [heisenbergGKLS_apply]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  ext; simp only [sub_mul, mul_sub, Matrix.mul_assoc, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]; ring
@[grind =] theorem heisenbergGKLS_one {ι : Type*} [Fintype s] [DecidableEq s] [Fintype ι]
    (H : Matrix s s ℂ) (L : ι → Matrix s s ℂ) : heisenbergGKLS H L 1 = 0 := by
  rw [heisenbergGKLS_apply, Matrix.one_mul, Matrix.mul_one, sub_self, smul_zero, zero_add]
  refine Finset.sum_eq_zero fun k _ ↦ ?_; ext; simp; ring
theorem heisenbergGKLS_conjTranspose {ι : Type*} [Fintype s] [Fintype ι] {H : Matrix s s ℂ}
    (hH : H.IsHermitian) (L : ι → Matrix s s ℂ) (X : Matrix s s ℂ) :
    heisenbergGKLS H L (Xᴴ) = (heisenbergGKLS H L X)ᴴ := by
  simp only [heisenbergGKLS_apply, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_sum, hH.eq, RCLike.star_def, map_neg, Complex.conj_I, neg_neg,
    map_div₀, map_one, map_ofNat]
  exact congrArg₂ (· + ·) (by ext; dsimp; ring)
    (Finset.sum_congr rfl fun k _ ↦ by simp only [Matrix.mul_assoc, add_comm (Xᴴ * _)])
/-- Trace duality $\mathrm{tr}_s(\rho\,\mathcal{L} X) = \mathrm{tr}_s(\mathcal{L}^\star \rho\,X)$
between `heisenbergGKLS` ($\mathcal{L}$) and `Matrix.gklsGenerator` ($\mathcal{L}^\star$). -/
theorem trace_mul_heisenbergGKLS {ι : Type*} [Fintype s] [Fintype ι]
    (H : Matrix s s ℂ) (L : ι → Matrix s s ℂ) (ρ X : Matrix s s ℂ) :
    (ρ * heisenbergGKLS H L X).trace = (Matrix.gklsGenerator H L ρ * X).trace := by
  rw [heisenbergGKLS_apply, Matrix.gklsGenerator_apply, Matrix.mul_add, Matrix.add_mul,
    Matrix.trace_add, Matrix.trace_add]
  refine congrArg₂ (· + ·) (by simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm (ρ * X) H]) ?_
  simp only [Matrix.mul_sum, Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 := Matrix.trace_mul_comm (ρ * (L k)ᴴ * X) (L k)
  have h3 := Matrix.trace_mul_comm (ρ * X) ((L k)ᴴ * L k)
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_smul, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Matrix.mul_assoc] at *
  linear_combination h1 - (1 / 2 : ℂ) * h3

/-- Single-channel Schrödinger GKLS generator $\mathcal{L}^\star$ for $(H, L)$. -/
def singleGKLS [Fintype s] (H L : Matrix s s ℂ) : Module.End ℂ (Matrix s s ℂ) :=
  Matrix.gklsGenerator H (fun _ : Unit ↦ L)
theorem singleGKLS_def [Fintype s] (H L : Matrix s s ℂ) :
    singleGKLS H L = Matrix.gklsGenerator H (fun _ : Unit ↦ L) := by rfl
@[simp, grind =] theorem singleGKLS_apply [Fintype s] (H L ρ : Matrix s s ℂ) :
    singleGKLS H L ρ = (-Complex.I) • (H * ρ - ρ * H) +
      (L * ρ * Lᴴ - (1 / 2 : ℂ) • (Lᴴ * L * ρ + ρ * Lᴴ * L)) := by simp [singleGKLS_def]
theorem singleGKLS_eq_effDissipOp [Fintype s] {H : Matrix s s ℂ} (hH : H.IsHermitian)
    (L ρ : Matrix s s ℂ) :
    singleGKLS H L ρ = L * ρ * Lᴴ + effDissipOp H L * ρ + ρ * (effDissipOp H L)ᴴ := by
  rw [singleGKLS_apply, conjTranspose_effDissipOp hH L, effDissipOp_def]
  ext; simp only [sub_mul, mul_add, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, neg_smul,
    Matrix.mul_assoc, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    smul_eq_mul]; ring
@[grind =] theorem trace_singleGKLS_apply [Fintype s] (H L ρ : Matrix s s ℂ) :
    (singleGKLS H L ρ).trace = 0 := Matrix.trace_gklsGenerator_apply H (fun _ : Unit ↦ L) ρ

end UnitaryAndGKLS

/-! ### Homodyne Measurement Operators, Signal, and Innovations -/

/-- Qubit homodyne observable $Z = \begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}$. -/
def homodyneZ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
@[simp, grind =] theorem homodyneZ_apply (i j : Fin 2) :
    homodyneZ i j = if i ≠ j then 1 else 0 := by rfl
theorem isHermitian_homodyneZ : homodyneZ.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp, grind =] theorem homodyneZ_mul_self : homodyneZ * homodyneZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
/-- Normalized $+1$ eigenstate $|+\rangle = \frac{1}{\sqrt{2}} [1, 1]^T$ of `homodyneZ`. -/
def ketPlus : Fin 2 → ℂ := ![(Real.sqrt 2 : ℂ)⁻¹, (Real.sqrt 2 : ℂ)⁻¹]
@[simp, grind =] theorem ketPlus_zero : ketPlus 0 = (Real.sqrt 2 : ℂ)⁻¹ := by simp [ketPlus]
@[simp, grind =] theorem ketPlus_one : ketPlus 1 = (Real.sqrt 2 : ℂ)⁻¹ := by simp [ketPlus]
/-- Normalized $-1$ eigenstate $|-\rangle = \frac{1}{\sqrt{2}} [1, -1]^T$ of `homodyneZ`. -/
def ketMinus : Fin 2 → ℂ := ![(Real.sqrt 2 : ℂ)⁻¹, -(Real.sqrt 2 : ℂ)⁻¹]
@[simp, grind =] theorem ketMinus_zero : ketMinus 0 = (Real.sqrt 2 : ℂ)⁻¹ := by simp [ketMinus]
@[simp, grind =] theorem ketMinus_one : ketMinus 1 = -(Real.sqrt 2 : ℂ)⁻¹ := by simp [ketMinus]
theorem homodyneZ_mulVec_eigenstates :
    homodyneZ *ᵥ ketPlus = ketPlus ∧ homodyneZ *ᵥ ketMinus = -ketMinus := by
  constructor <;> (ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])

/-- Homodyne projective measurement family $M_\pm = |\pm\rangle\langle\pm|$ indexed by `Bool`. -/
def homodyneProj (b : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ (1 / 2 : ℂ) * if i = j then 1 else if b then 1 else -1
@[simp, grind =] theorem homodyneProj_apply (b : Bool) (i j : Fin 2) :
    homodyneProj b i j = (1 / 2 : ℂ) * if i = j then 1 else if b then 1 else -1 := by rfl
theorem homodyneProj_eq_vecMulVec :
    homodyneProj true = Matrix.vecMulVec ketPlus (star ketPlus) ∧
      homodyneProj false = Matrix.vecMulVec ketMinus (star ketMinus) := by
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; norm_num
  constructor <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply, hsq])
@[simp, grind =] theorem conjTranspose_homodyneProj (b : Bool) :
    (homodyneProj b)ᴴ = homodyneProj b := by
  ext i j; fin_cases i <;> fin_cases j <;> cases b <;> simp
@[simp, grind =] theorem homodyneProj_mul_self (b : Bool) :
    homodyneProj b * homodyneProj b = homodyneProj b := by
  ext i j; fin_cases i <;> fin_cases j <;> cases b <;>
    norm_num [homodyneProj_apply, Matrix.mul_apply, Fin.sum_univ_two]
/-- `{M_+, M_-}` satisfies `IsMeasurementFamily homodyneProj`. -/
theorem isMeasurementFamily_homodyneProj : IsMeasurementFamily homodyneProj := by
  rw [isMeasurementFamily_iff, Fintype.sum_bool, conjTranspose_homodyneProj,
    conjTranspose_homodyneProj, homodyneProj_mul_self, homodyneProj_mul_self]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [homodyneProj_apply, Matrix.one_apply]
/-- Spectral decomposition $Z = M_+ - M_-$ of the homodyne observable. -/
theorem homodyneZ_eq_sub_homodyneProj : homodyneZ = homodyneProj true - homodyneProj false := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [homodyneZ_apply, homodyneProj_apply]

/-- Heisenberg-picture homodyne observable $Y(\tau) = \sqrt{\tau}\,V(\tau)(I_s \otimes Z)
V(\tau)^\ast$. -/
def heisenbergHomodyneObs {s : Type*} [Fintype s] [DecidableEq s] (τ : ℝ)
    (H L : Matrix s s ℂ) : Matrix (s × Fin 2) (s × Fin 2) ℂ :=
  (Real.sqrt τ : ℂ) •
    (stepUnitary τ H L * ((1 : Matrix s s ℂ) ⊗ₖ homodyneZ) * (stepUnitary τ H L)ᴴ)
theorem heisenbergHomodyneObs_def {s : Type*} [Fintype s] [DecidableEq s] (τ : ℝ)
    (H L : Matrix s s ℂ) : heisenbergHomodyneObs τ H L = (Real.sqrt τ : ℂ) •
      (stepUnitary τ H L * ((1 : Matrix s s ℂ) ⊗ₖ homodyneZ) * (stepUnitary τ H L)ᴴ) := by rfl
theorem heisenbergHomodyneObs_mul_self {s : Type*} [Fintype s] [DecidableEq s]
    {H : Matrix s s ℂ} (hH : H.IsHermitian) {τ : ℝ} (hτ : 0 ≤ τ) (L : Matrix s s ℂ) :
    (heisenbergHomodyneObs τ H L).IsHermitian ∧
      heisenbergHomodyneObs τ H L * heisenbergHomodyneObs τ H L = (τ : ℂ) • 1 := by
  have hU := stepUnitary_mem_unitaryGroup hH τ L
  have hU1 : (stepUnitary τ H L)ᴴ * stepUnitary τ H L = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hU2 : stepUnitary τ H L * (stepUnitary τ H L)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, heisenbergHomodyneObs_def, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, isHermitian_homodyneZ.eq,
      RCLike.star_def, Complex.conj_ofReal]; simp only [Matrix.mul_assoc]
  · rw [heisenbergHomodyneObs_def, smul_mul_smul_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt hτ]
    congr 1; let Z := (1 : Matrix s s ℂ) ⊗ₖ homodyneZ; let V := stepUnitary τ H L
    have hZ2 : Z * Z = 1 := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, homodyneZ_mul_self, Matrix.one_kronecker_one]
    calc (V * Z * Vᴴ) * (V * Z * Vᴴ) = V * Z * (Vᴴ * V) * Z * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * (Z * Z) * Vᴴ := by rw [hU1, Matrix.mul_one, Matrix.mul_assoc V Z Z]
      _ = 1 := by rw [hZ2, Matrix.mul_one, hU2]

/-- Homodyne signal expectation $\lambda = \mathrm{Re}\,\mathrm{tr}_s(\rho(L + L^\ast))$. -/
def homodyneSignal {s : Type*} [Fintype s] (L ρ : Matrix s s ℂ) : ℝ :=
  RCLike.re (ρ * (L + Lᴴ)).trace
theorem homodyneSignal_def {s : Type*} [Fintype s] (L ρ : Matrix s s ℂ) :
    homodyneSignal L ρ = RCLike.re (ρ * (L + Lᴴ)).trace := by rfl
theorem re_trace_mul_add_conjTranspose_eq_homodyneSignal {s : Type*} [Fintype s]
    (L ρ : Matrix s s ℂ) : RCLike.re (L * ρ + ρ * Lᴴ).trace = homodyneSignal L ρ := by
  rw [homodyneSignal_def, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_mul_comm L ρ]
theorem trace_mul_add_conjTranspose_eq_homodyneSignal {s : Type*} [Fintype s]
    {ρ : Matrix s s ℂ} (hρ : ρ.IsHermitian) (L : Matrix s s ℂ) :
    (ρ * (L + Lᴴ)).trace = (homodyneSignal L ρ : ℂ) := by
  have hconj : star (ρ * (L + Lᴴ)).trace = (ρ * (L + Lᴴ)).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, hρ.eq, add_comm Lᴴ L, Matrix.trace_mul_comm]
  rw [homodyneSignal_def]
  exact Complex.ext rfl ((Complex.conj_eq_iff_im.mp hconj).trans (Complex.ofReal_im _).symm)

/-- Single-step homodyne readout increment $\Delta y_n = y_n - y_{n-1} = \pm\sqrt{\tau}$. -/
def homodyneReadoutInc (τ : ℝ) (b : Bool) : ℝ := (if b then 1 else -1) * Real.sqrt τ
theorem homodyneReadoutInc_def (τ : ℝ) (b : Bool) :
    homodyneReadoutInc τ b = (if b then 1 else -1) * Real.sqrt τ := by rfl
@[simp, grind =] theorem homodyneReadoutInc_true (τ : ℝ) :
    homodyneReadoutInc τ true = Real.sqrt τ := by simp [homodyneReadoutInc_def]
@[simp, grind =] theorem homodyneReadoutInc_false (τ : ℝ) :
    homodyneReadoutInc τ false = -Real.sqrt τ := by simp [homodyneReadoutInc_def]
@[simp, grind =] theorem homodyneReadoutInc_zero (b : Bool) : homodyneReadoutInc 0 b = 0 := by
  simp [homodyneReadoutInc_def]
theorem sq_homodyneReadoutInc {τ : ℝ} (hτ : 0 ≤ τ) (b : Bool) :
    (homodyneReadoutInc τ b) ^ 2 = τ := by cases b <;> simp [Real.sq_sqrt hτ]

/-- Discrete homodyne innovation increment $\Delta I_n = \Delta y_n - \lambda_{n-1}\tau$. -/
def homodyneInnov {s : Type*} [Fintype s] (τ : ℝ) (L ρ : Matrix s s ℂ) (b : Bool) : ℝ :=
  homodyneReadoutInc τ b - homodyneSignal L ρ * τ
theorem homodyneInnov_def {s : Type*} [Fintype s] (τ : ℝ) (L ρ : Matrix s s ℂ) (b : Bool) :
    homodyneInnov τ L ρ b = homodyneReadoutInc τ b - homodyneSignal L ρ * τ := by rfl
@[simp, grind =] theorem homodyneInnov_zero {s : Type*} [Fintype s] (L ρ : Matrix s s ℂ)
    (b : Bool) : homodyneInnov 0 L ρ b = 0 := by simp [homodyneInnov_def]
theorem sq_homodyneInnov {s : Type*} [Fintype s] {τ : ℝ} (hτ : 0 ≤ τ) (L ρ : Matrix s s ℂ)
    (b : Bool) : (homodyneInnov τ L ρ b) ^ 2 = τ -
      2 * homodyneReadoutInc τ b * homodyneSignal L ρ * τ + (homodyneSignal L ρ) ^ 2 * τ ^ 2 := by
  rw [homodyneInnov_def, sub_sq, sq_homodyneReadoutInc hτ b]; ring

/-- Recursive filter update $\widehat{\rho}_{n+1}(w, y) =
\mathrm{condStepState}\,V\,\sigma\,M\,\widehat{\rho}_n(w)\,y$ for PSD $\sigma, \rho_0$. -/
theorem filteredState_snoc_eq_condStepState {s a Y : Type*} [Fintype s] [DecidableEq s]
    [Fintype a] (V : Matrix (s × a) (s × a) ℂ) {σ : Matrix a a ℂ} (hσ : σ.PosSemidef)
    (M : Y → Matrix a a ℂ) (n : ℕ) (w : Fin n → Y) (y : Y) {ρ₀ : Matrix s s ℂ}
    (hρ₀ : ρ₀.PosSemidef) :
    filteredState V σ M (n + 1) (Fin.snoc w y) ρ₀ =
      condStepState V σ M (filteredState V σ M n w ρ₀) y := by
  rw [filteredState_eq_inv_smul_trajMap, trajProb_snoc, trajMap_snoc, LinearMap.comp_apply]
  by_cases hp : trajProb V σ M w ρ₀ = 0
  · simp [(trajMap_eq_zero_iff_trajProb_eq_zero hσ M w hρ₀).mpr hp,
      filteredState_eq_inv_smul_trajMap]
  · have hsmul (c : ℝ) (X : Matrix s s ℂ) :
        condStepMap V σ M y (c • X) = c • condStepMap V σ M y X := by
      have hc (Z : Matrix s s ℂ) : c • Z = (c : ℂ) • Z := by ext; simp [Complex.real_smul]
      rw [hc, map_smul, ← hc]
    have htraj : trajMap V σ M n w ρ₀ = trajProb V σ M w ρ₀ • filteredState V σ M n w ρ₀ := by
      rw [filteredState_eq_inv_smul_trajMap, smul_smul, mul_inv_cancel₀ hp, one_smul]
    have hprob : stepProb V σ M (trajMap V σ M n w ρ₀) y =
        trajProb V σ M w ρ₀ * stepProb V σ M (filteredState V σ M n w ρ₀) y := by
      rw [htraj, stepProb_apply, hsmul, Matrix.trace_smul, RCLike.smul_re, ← stepProb_apply]
    rw [hprob, htraj, hsmul, mul_inv, smul_smul, mul_right_comm, inv_mul_cancel₀ hp, one_mul,
      ← condStepState_apply]

/-! ### Quantitative Small-$\tau$ Taylor Approximations and `(0, 0)` Block Discrepancy -/

/-- Qubit lowering operator $L = E_{01} = |1\rangle\langle 0|$ witnessing $[L, L^\ast] \neq 0$. -/
def loweringJumpOp : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
theorem loweringJumpOp_def : loweringJumpOp = Matrix.single 0 1 1 := by rfl
theorem effTopLeftOp_zero_loweringJumpOp_ne :
    effTopLeftOp (0 : Matrix (Fin 2) (Fin 2) ℂ) loweringJumpOp ≠
      effDissipOp (0 : Matrix (Fin 2) (Fin 2) ℂ) loweringJumpOp := by
  intro h; have h00 := congrArg (fun M ↦ M 0 0) h
  norm_num [effTopLeftOp_def, effDissipOp_def, loweringJumpOp_def, Matrix.mul_apply,
    Fin.sum_univ_two] at h00

section SmallTimeExpansions
open scoped Matrix.Norms.Frobenius

private lemma sqrt_mul_self_eq_rpow32 {τ : ℝ} (hτ : 0 ≤ τ) : Real.sqrt τ * τ = τ ^ (3 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
    Real.rpow_add' hτ (by norm_num), Real.rpow_one]
private lemma sq_le_rpow32 {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) : τ ^ 2 ≤ τ ^ (3 / 2 : ℝ) := by
  rw [← sqrt_mul_self_eq_rpow32 hτ, sq]
  exact mul_le_mul_of_nonneg_right ((Real.mul_self_sqrt hτ).symm.trans_le
    (mul_le_of_le_one_left (Real.sqrt_nonneg τ) (Real.sqrt_le_one.mpr hτ1))) hτ
private lemma rpow32_le_sqrt {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) : τ ^ (3 / 2 : ℝ) ≤ Real.sqrt τ :=
  (sqrt_mul_self_eq_rpow32 hτ) ▸
    (mul_le_mul_of_nonneg_left hτ1 (Real.sqrt_nonneg τ)).trans_eq (mul_one _)
private lemma norm_ofReal_smul {α : Type*} [NormedAddCommGroup α] [NormedSpace ℂ α]
    (r : ℝ) (x : α) : ‖(r : ℂ) • x‖ = |r| * ‖x‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
private lemma norm_ofReal_smul_nonneg {α : Type*} [NormedAddCommGroup α] [NormedSpace ℂ α]
    {r : ℝ} (hr : 0 ≤ r) (x : α) : ‖(r : ℂ) • x‖ = r * ‖x‖ := by
  rw [norm_ofReal_smul, abs_of_nonneg hr]

/-- Quadratic-variation bound $|(\Delta I_n)^2 - \tau| \le C \tau^{3/2}$ on `[0, 1]`. -/
theorem abs_sq_homodyneInnov_sub_le {s : Type*} [Fintype s] (L ρ : Matrix s s ℂ) {τ : ℝ}
    (hτ_mem : τ ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    |(homodyneInnov τ L ρ b) ^ 2 - τ| ≤
      (2 * |homodyneSignal L ρ| + (homodyneSignal L ρ) ^ 2) * τ ^ (3 / 2 : ℝ) := by
  rcases hτ_mem with ⟨hτ, hτ1⟩
  have hread : |homodyneReadoutInc τ b| = Real.sqrt τ := by
    cases b <;> simp [abs_of_nonneg (Real.sqrt_nonneg τ)]
  have hsub : (homodyneInnov τ L ρ b) ^ 2 - τ =
      -(2 * homodyneReadoutInc τ b * homodyneSignal L ρ * τ) +
        (homodyneSignal L ρ) ^ 2 * τ ^ 2 := by linear_combination sq_homodyneInnov hτ L ρ b
  have h1 : |-(2 * homodyneReadoutInc τ b * homodyneSignal L ρ * τ)| =
      2 * |homodyneSignal L ρ| * τ ^ (3 / 2 : ℝ) := by
    simp only [abs_neg, abs_mul, abs_two, hread, abs_of_nonneg hτ]
    rw [← sqrt_mul_self_eq_rpow32 hτ]; ring
  have h2 : |(homodyneSignal L ρ) ^ 2 * τ ^ 2| ≤ (homodyneSignal L ρ) ^ 2 * τ ^ (3 / 2 : ℝ) := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (sq_le_rpow32 hτ hτ1) (sq_nonneg _)
  exact (hsub ▸ abs_add_le _ _).trans (by linarith)

private lemma norm_sq_eq_sum_blocks {s : Type*} [Fintype s]
    (Z : Matrix (s × Fin 2) (s × Fin 2) ℂ) :
    ‖Z‖ ^ 2 = ∑ a : Fin 2, ∑ b : Fin 2, ‖Matrix.of fun i j ↦ Z (i, a) (j, b)‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_add_distrib,
    Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.of_apply]
private lemma norm_block2x2_le {s : Type*} [Fintype s] (A B C D : Matrix s s ℂ) :
    ‖block2x2 A B C D‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_sq_eq_sum_blocks, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two]
  change ‖A‖ ^ 2 + ‖B‖ ^ 2 + (‖C‖ ^ 2 + ‖D‖ ^ 2) ≤ (‖A‖ + ‖B‖ + ‖C‖ + ‖D‖) ^ 2
  nlinarith [norm_nonneg A, norm_nonneg B, norm_nonneg C, norm_nonneg D]
private lemma eq_block2x2_blocks {s : Type*} (Z : Matrix (s × Fin 2) (s × Fin 2) ℂ) :
    Z = block2x2 (Matrix.of fun i j ↦ Z (i, 0) (j, 0)) (Matrix.of fun i j ↦ Z (i, 0) (j, 1))
      (Matrix.of fun i j ↦ Z (i, 1) (j, 0)) (Matrix.of fun i j ↦ Z (i, 1) (j, 1)) := by
  ext ⟨_, a⟩ ⟨_, b⟩; fin_cases a <;> fin_cases b <;> simp
private lemma norm_block_le {s : Type*} [Fintype s] (Z : Matrix (s × Fin 2) (s × Fin 2) ℂ)
    (a b : Fin 2) : ‖Matrix.of fun i j : s ↦ Z (i, a) (j, b)‖ ≤ ‖Z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_sum_blocks, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two]
  have h00 : 0 ≤ ‖Matrix.of fun i j ↦ Z (i, 0) (j, 0)‖ ^ 2 := sq_nonneg _
  have h01 : 0 ≤ ‖Matrix.of fun i j ↦ Z (i, 0) (j, 1)‖ ^ 2 := sq_nonneg _
  have h10 : 0 ≤ ‖Matrix.of fun i j ↦ Z (i, 1) (j, 0)‖ ^ 2 := sq_nonneg _
  have h11 : 0 ≤ ‖Matrix.of fun i j ↦ Z (i, 1) (j, 1)‖ ^ 2 := sq_nonneg _
  fin_cases a <;> fin_cases b <;> dsimp only <;>
    simp only [Fin.zero_eta, Fin.mk_one] at * <;> linarith
private lemma norm_conj_approx_le {m : Type*} [Fintype m] {P P₀ Q Q₀ T ρ : Matrix m m ℂ}
    {c₁ c₂ c₃ c₄ c₅ w : ℝ} (hP : ‖P - P₀‖ ≤ c₁ * w) (hQ_n : ‖Q‖ ≤ c₂)
    (hP₀_n : ‖P₀‖ ≤ c₃) (hQ : ‖Q - Q₀‖ ≤ c₄ * w) (hT : ‖P₀ * ρ * Q₀ᴴ - T‖ ≤ c₅ * w) :
    ‖P * ρ * Qᴴ - T‖ ≤ (c₁ * ‖ρ‖ * c₂ + c₃ * ‖ρ‖ * c₄ + c₅) * w := by
  have h : P * ρ * Qᴴ - T = (P - P₀) * ρ * Qᴴ + P₀ * ρ * (Q - Q₀)ᴴ + (P₀ * ρ * Q₀ᴴ - T) := by
    simp only [Matrix.conjTranspose_sub, sub_mul, mul_sub, Matrix.mul_assoc]; abel
  have hm (X Y Z : Matrix m m ℂ) : ‖X * Y * Zᴴ‖ ≤ ‖X‖ * ‖Y‖ * ‖Z‖ :=
    ((Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right
      (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))).trans_eq
      (by rw [Matrix.frobenius_norm_conjTranspose])
  have h1 : ‖(P - P₀) * ρ * Qᴴ‖ ≤ c₁ * w * ‖ρ‖ * c₂ := (hm _ _ _).trans <|
    mul_le_mul (mul_le_mul_of_nonneg_right hP (norm_nonneg _)) hQ_n (norm_nonneg _)
      (mul_nonneg ((norm_nonneg _).trans hP) (norm_nonneg _))
  have h2 : ‖P₀ * ρ * (Q - Q₀)ᴴ‖ ≤ c₃ * ‖ρ‖ * (c₄ * w) := (hm _ _ _).trans <|
    mul_le_mul (mul_le_mul_of_nonneg_right hP₀_n (norm_nonneg _)) hQ (norm_nonneg _)
      (mul_nonneg ((norm_nonneg _).trans hP₀_n) (norm_nonneg _))
  exact (h ▸ norm_add_le _ _).trans
    ((add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) hT).trans_eq (by ring))
private lemma norm_exp_sub_sum_range_le {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) {N : ℕ} (hN : 1 ≤ N) :
    ‖NormedSpace.exp A - ∑ n ∈ Finset.range N, ((n.factorial : ℂ)⁻¹) • A ^ n‖ ≤
      Real.exp ‖A‖ * ‖A‖ ^ N := by
  have ht := (hasSum_nat_add_iff' N).mpr (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A)
  have hsn : Summable fun k : ℕ ↦ ‖(((k + N).factorial : ℂ)⁻¹) • A ^ (k + N)‖ :=
    (summable_nat_add_iff N).mpr (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) A)
  have hsR : HasSum (fun k : ℕ ↦ ‖A‖ ^ k / (k.factorial : ℝ) * ‖A‖ ^ N)
      (Real.exp ‖A‖ * ‖A‖ ^ N) := by
    refine HasSum.mul_right (‖A‖ ^ N) ?_; rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ‖A‖
  rw [← ht.tsum_eq, ← hsR.tsum_eq]
  refine (norm_tsum_le_tsum_norm hsn).trans (Summable.tsum_le_tsum (fun k ↦ ?_) hsn hsR.summable)
  rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul, mul_assoc]
  exact mul_le_mul (inv_anti₀ (Nat.cast_pos.mpr k.factorial_pos)
    (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_right k N))))
    ((norm_pow_le' A (by omega)).trans_eq (pow_add ‖A‖ k N)) (norm_nonneg _) (by positivity)
private lemma conj_kronecker_qubitZeroState {s : Type*} [Fintype s]
    (V : Matrix (s × Fin 2) (s × Fin 2) ℂ) (ρ : Matrix s s ℂ) :
    let B := Matrix.of fun i j ↦ V (i, 0) (j, 1); let D := Matrix.of fun i j ↦ V (i, 1) (j, 1)
    V * (ρ ⊗ₖ qubitZeroState) * Vᴴ =
      block2x2 (B * ρ * Bᴴ) (B * ρ * Dᴴ) (D * ρ * Bᴴ) (D * ρ * Dᴴ) := by
  intro B D; conv_lhs => rw [eq_block2x2_blocks V, kronecker_qubitZeroState]
  simp [B, D, Matrix.mul_assoc]
private lemma stepGen_eq_split {s : Type*} (τ : ℝ) (H L : Matrix s s ℂ) :
    stepGen τ H L = (Real.sqrt τ : ℂ) • block2x2 0 L (-Lᴴ) 0 +
      (τ : ℂ) • block2x2 (-Complex.I • H) 0 0 (-Complex.I • H) := by
  ext ⟨_, a⟩ ⟨_, b⟩; fin_cases a <;> fin_cases b <;> simp [stepGen_def] <;> ring

section FixedSystem
variable {s : Type*} [Fintype s] [DecidableEq s]

private lemma norm_exp_stepGen_tail_le {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (H L : Matrix s s ℂ)
    {N : ℕ} (hN : 1 ≤ N) :
    let M := ‖block2x2 (0 : Matrix s s ℂ) L (-Lᴴ) 0‖ +
      ‖block2x2 (-Complex.I • H) 0 0 (-Complex.I • H)‖
    ‖NormedSpace.exp (stepGen τ H L) -
        ∑ n ∈ Finset.range N, ((n.factorial : ℂ)⁻¹) • (stepGen τ H L) ^ n‖ ≤
      Real.exp M * M ^ N * (Real.sqrt τ) ^ N := by
  intro M
  have hle : τ ≤ Real.sqrt τ := (Real.mul_self_sqrt hτ).symm.trans_le
    (by simpa using mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr hτ1) (Real.sqrt_nonneg τ))
  have hG : ‖stepGen τ H L‖ ≤ M * Real.sqrt τ := (stepGen_eq_split τ H L ▸ norm_add_le _ _).trans <|
    by rw [norm_ofReal_smul_nonneg (Real.sqrt_nonneg τ), norm_ofReal_smul_nonneg hτ]
       nlinarith [norm_nonneg (block2x2 (-Complex.I • H) 0 0 (-Complex.I • H))]
  have hG1 : ‖stepGen τ H L‖ ≤ M := hG.trans (mul_le_of_le_one_right
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.sqrt_le_one.mpr hτ1))
  exact (norm_exp_sub_sum_range_le (stepGen τ H L) hN).trans <|
    (mul_le_mul (Real.exp_le_exp.mpr hG1) (pow_le_pow_left₀ (norm_nonneg _) hG N)
      (pow_nonneg (norm_nonneg _) N) (Real.exp_nonneg M)).trans_eq (by rw [mul_pow, mul_assoc])

private lemma exists_norm_stepUnitary_and_botRight_sub_le (H L : Matrix s s ℂ) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ‖stepUnitary τ H L - block2x2 (1 + (τ : ℂ) • effTopLeftOp H L) ((Real.sqrt τ : ℂ) • L)
          (-(Real.sqrt τ : ℂ) • Lᴴ) (1 + (τ : ℂ) • effDissipOp H L)‖ ≤ C₁ * τ ^ (3 / 2 : ℝ) ∧
      ‖(Matrix.of fun i j ↦ stepUnitary τ H L (i, 1) (j, 1)) - (1 + (τ : ℂ) • effDissipOp H L)‖ ≤
        C₂ * τ ^ 2 := by
  let A₁ := block2x2 (0 : Matrix s s ℂ) L (-Lᴴ) 0
  let A₂ := block2x2 (-Complex.I • H) 0 0 (-Complex.I • H)
  let B := (1 / 2 : ℂ) • (A₁ * A₂ + A₂ * A₁) + (1 / 6 : ℂ) • (A₁ * A₁ * A₁)
  let R := (1 / 2 : ℂ) • (A₂ * A₂) + (1 / 6 : ℂ) • (A₁ * A₁ * A₂ + A₁ * A₂ * A₁ + A₂ * A₁ * A₁)
  let Q₁ := (1 / 6 : ℂ) • (A₁ * A₂ * A₂ + A₂ * A₁ * A₂ + A₂ * A₂ * A₁)
  let Q₂ := (1 / 6 : ℂ) • (A₂ * A₂ * A₂)
  let Ctail := Real.exp (‖A₁‖ + ‖A₂‖) * (‖A₁‖ + ‖A₂‖) ^ 4; let CR := ‖R‖ + ‖Q₁‖ + ‖Q₂‖
  refine ⟨Ctail + ‖B‖ + CR, Ctail + CR, by positivity, by positivity, fun τ ⟨hτ, hτ1⟩ ↦ ?_⟩
  let S := stepGen τ H L; let r : ℂ := Real.sqrt τ; let t : ℂ := τ
  have hsq : r * r = t := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt hτ]
  have hsq4 : (Real.sqrt τ) ^ 4 = τ ^ 2 := by
    rw [show (Real.sqrt τ) ^ 4 = (Real.sqrt τ * Real.sqrt τ) ^ 2 by ring, Real.mul_self_sqrt hτ]
  have htail : ‖NormedSpace.exp S - ∑ n ∈ Finset.range 4, ((n.factorial : ℂ)⁻¹) • S ^ n‖ ≤
      Ctail * τ ^ 2 := by
    simpa only [Ctail, hsq4] using norm_exp_stepGen_tail_le hτ hτ1 H L (N := 4) (by decide)
  let V₀ := block2x2 (1 + t • effTopLeftOp H L) (r • L) (-r • Lᴴ) (1 + t • effDissipOp H L)
  have hV₀ : 1 + S + (1 / 2 : ℂ) • (t • (A₁ * A₁)) = V₀ := by
    rw [← block2x2_one]; dsimp [S]; rw [stepGen_def]
    simp only [A₁, V₀, r, t, effTopLeftOp_def, effDissipOp_def, block2x2_mul, block2x2_smul,
      block2x2_add, neg_mul, mul_neg, mul_zero, zero_mul, add_zero, zero_add]
    congr 1 <;> (ext; simp) <;> ring
  have hS2 : S * S = t • (A₁ * A₁) + (r * t) • (A₁ * A₂ + A₂ * A₁) + (t * t) • (A₂ * A₂) := by
    rw [show S = r • A₁ + t • A₂ from stepGen_eq_split τ H L]
    simp only [add_mul, mul_add, smul_add, smul_mul_smul_comm, hsq, mul_comm t r]; abel
  have hS3 : S * S * S = (r * t) • (A₁ * A₁ * A₁) +
      (t * t) • (A₁ * A₁ * A₂ + A₁ * A₂ * A₁ + A₂ * A₁ * A₁) +
      (r * (t * t)) • (A₁ * A₂ * A₂ + A₂ * A₁ * A₂ + A₂ * A₂ * A₁) +
      (t * (t * t)) • (A₂ * A₂ * A₂) := by
    rw [hS2, show S = r • A₁ + t • A₂ from stepGen_eq_split τ H L]
    simp only [add_mul, mul_add, smul_add, smul_mul_smul_comm, mul_comm t r,
      show r * t * r = t * t by rw [mul_right_comm, hsq], mul_assoc,
      show t * t * r = r * (t * t) by ring]; abel
  have hsum4 : ∑ n ∈ Finset.range 4, ((n.factorial : ℂ)⁻¹) • S ^ n - V₀ =
      (r * t) • B + (t * t) • (R + r • Q₁ + t • Q₂) := by
    refine sub_eq_iff_eq_add.mpr ?_
    have h4 : ∑ n ∈ Finset.range 4, ((n.factorial : ℂ)⁻¹) • S ^ n =
        1 + S + (1 / 2 : ℂ) • (S * S) + (1 / 6 : ℂ) • (S * S * S) := by
      simp [Finset.sum_range_succ, Nat.factorial, pow_succ]
    rw [h4, hS3, hS2, ← hV₀]; simp only [B, R, Q₁, Q₂, smul_add, smul_smul,
      show (1 / 2 : ℂ) * (r * t) = r * t * (1 / 2) by ring,
      show (1 / 6 : ℂ) * (r * t) = r * t * (1 / 6) by ring,
      show (1 / 2 : ℂ) * (t * t) = t * t * (1 / 2) by ring,
      show (1 / 6 : ℂ) * (t * t) = t * t * (1 / 6) by ring,
      show (1 / 6 : ℂ) * (r * (t * t)) = t * t * (r * (1 / 6)) by ring,
      show (1 / 6 : ℂ) * (t * (t * t)) = t * t * (t * (1 / 6)) by ring]; abel
  have hR_norm : ‖(t * t) • (R + r • Q₁ + t • Q₂)‖ ≤ CR * τ ^ 2 := by
    rw [show t * t = ((τ ^ 2 : ℝ) : ℂ) by simp [t, sq],
      norm_ofReal_smul_nonneg (sq_nonneg τ), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg τ)
    have h1 : ‖r • Q₁‖ ≤ ‖Q₁‖ := (norm_ofReal_smul_nonneg (Real.sqrt_nonneg τ) Q₁).le.trans
      (mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.mpr hτ1))
    have h2 : ‖t • Q₂‖ ≤ ‖Q₂‖ := (norm_ofReal_smul_nonneg hτ Q₂).le.trans
      (mul_le_of_le_one_left (norm_nonneg _) hτ1)
    linarith [norm_add_le (R + r • Q₁) (t • Q₂), norm_add_le R (r • Q₁)]
  have hB_norm : ‖(r * t) • B‖ = ‖B‖ * τ ^ (3 / 2 : ℝ) := by
    rw [show r * t = ((Real.sqrt τ * τ : ℝ) : ℂ) by simp [r, t],
      norm_ofReal_smul_nonneg (mul_nonneg (Real.sqrt_nonneg τ) hτ),
      sqrt_mul_self_eq_rpow32 hτ, mul_comm]
  have hsp : stepUnitary τ H L - V₀ = (NormedSpace.exp S -
        ∑ n ∈ Finset.range 4, ((n.factorial : ℂ)⁻¹) • S ^ n) +
      ((r * t) • B + (t * t) • (R + r • Q₁ + t • Q₂)) := by
    rw [stepUnitary_def, ← hsum4]; exact (sub_add_sub_cancel _ _ _).symm
  refine ⟨?_, ?_⟩
  · have hτ2 := sq_le_rpow32 hτ hτ1
    linarith [hsp ▸ norm_add_le _ _, norm_add_le ((r * t) • B) ((t * t) • (R + r • Q₁ + t • Q₂)),
      mul_le_mul_of_nonneg_left hτ2 (show 0 ≤ Ctail by positivity),
      mul_le_mul_of_nonneg_left hτ2 (show 0 ≤ CR by positivity)]
  · have hB11 (i j : s) : B (i, 1) (j, 1) = 0 := by simp [B, A₁, A₂]
    have hsp11 : (Matrix.of fun i j ↦ stepUnitary τ H L (i, 1) (j, 1)) - (1 + t • effDissipOp H L) =
        (Matrix.of fun i j ↦ (NormedSpace.exp S -
          ∑ n ∈ Finset.range 4, ((n.factorial : ℂ)⁻¹) • S ^ n) (i, 1) (j, 1)) +
        Matrix.of fun i j ↦ ((t * t) • (R + r • Q₁ + t • Q₂)) (i, 1) (j, 1) := by
      ext i j; have hij := congrArg (fun M ↦ M (i, 1) (j, 1)) hsp
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hB11,
        mul_zero, zero_add, V₀, block2x2_apply_one_one] at hij ⊢; exact hij
    exact (hsp11 ▸ norm_add_le _ _).trans <| by
      linarith [norm_block_le (NormedSpace.exp S -
        ∑ n ∈ Finset.range 4, ((n.factorial : ℂ)⁻¹) • S ^ n) 1 1,
        norm_block_le ((t * t) • (R + r • Q₁ + t • Q₂)) 1 1]

/-- Quantitative $O(\tau^{3/2})$ expansion of `stepUnitary τ H L` with `effTopLeftOp` in the
`(0, 0)` block and `effDissipOp` in the `(1, 1)` block. -/
theorem exists_norm_stepUnitary_sub_le (H L : Matrix s s ℂ) :
    ∃ C : ℝ, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ‖stepUnitary τ H L - block2x2 (1 + (τ : ℂ) • effTopLeftOp H L) ((Real.sqrt τ : ℂ) • L)
          (-(Real.sqrt τ : ℂ) • Lᴴ) (1 + (τ : ℂ) • effDissipOp H L)‖ ≤ C * τ ^ (3 / 2 : ℝ) :=
  let ⟨C₁, _, _, _, h⟩ := exists_norm_stepUnitary_and_botRight_sub_le H L
  ⟨C₁, fun τ hτ ↦ (h τ hτ).1⟩

/-- Whenever $[L, L^\ast] \neq 0$, replacing the `(0, 0)` block of `stepUnitary τ H L` by
$I_s + \tau K$ (`effDissipOp`) fails to approximate `stepUnitary τ H L` to order $O(\tau^{3/2})$. -/
theorem not_exists_stepUnitary_printed_approx_of_not_commute (H : Matrix s s ℂ)
    {L : Matrix s s ℂ} (hL : ¬ Commute L Lᴴ) :
    ¬ ∃ C : ℝ, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ‖stepUnitary τ H L - block2x2 (1 + (τ : ℂ) • effDissipOp H L) ((Real.sqrt τ : ℂ) • L)
          (-(Real.sqrt τ : ℂ) • Lᴴ) (1 + (τ : ℂ) • effDissipOp H L)‖ ≤ C * τ ^ (3 / 2 : ℝ) := by
  rintro ⟨C₂, hC₂⟩; obtain ⟨C₁, hC₁⟩ := exists_norm_stepUnitary_sub_le H L
  let Δ := effTopLeftOp H L - effDissipOp H L
  have hΔ_pos : 0 < ‖Δ‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr ((effTopLeftOp_eq_effDissipOp_iff H L).not.mpr hL))
  let K : ℝ := |C₁ + C₂| + 1; have hK_pos : 0 < K := by positivity
  let τ : ℝ := min 1 ((‖Δ‖ / (2 * K)) ^ 2)
  have hτ_pos : 0 < τ := lt_min zero_lt_one (sq_pos_of_pos (div_pos hΔ_pos (by linarith)))
  have hτ_mem : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ_pos.le, min_le_left _ _⟩
  have hdiff : block2x2 ((τ : ℂ) • Δ) 0 0 0 =
      (stepUnitary τ H L - block2x2 (1 + (τ : ℂ) • effDissipOp H L) ((Real.sqrt τ : ℂ) • L)
        (-(Real.sqrt τ : ℂ) • Lᴴ) (1 + (τ : ℂ) • effDissipOp H L)) -
      (stepUnitary τ H L - block2x2 (1 + (τ : ℂ) • effTopLeftOp H L) ((Real.sqrt τ : ℂ) • L)
        (-(Real.sqrt τ : ℂ) • Lᴴ) (1 + (τ : ℂ) • effDissipOp H L)) := by
    ext ⟨_, a⟩ ⟨_, b⟩; fin_cases a <;> fin_cases b <;> simp [Δ]; ring
  have hnorm_lhs : τ * ‖Δ‖ ≤ ‖block2x2 ((τ : ℂ) • Δ) 0 0 0‖ := by
    have hb := norm_block_le (block2x2 ((τ : ℂ) • Δ) 0 0 0) 0 0
    have heq : (Matrix.of fun i j ↦ block2x2 ((τ : ℂ) • Δ) 0 0 0 (i, 0) (j, 0)) =
        (τ : ℂ) • Δ := by rfl
    rwa [heq, norm_ofReal_smul_nonneg hτ_pos.le] at hb
  have hbound : τ * ‖Δ‖ ≤ K * (Real.sqrt τ * τ) := by
    have h1 := hnorm_lhs.trans ((hdiff ▸ norm_sub_le _ _).trans
      (add_le_add (hC₂ τ hτ_mem) (hC₁ τ hτ_mem)))
    have h2 : (C₂ + C₁) * τ ^ (3 / 2 : ℝ) ≤ K * τ ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_right
      (by dsimp [K]; linarith [le_abs_self (C₁ + C₂)]) (Real.rpow_nonneg hτ_pos.le _)
    rw [← sqrt_mul_self_eq_rpow32 hτ_pos.le] at h1 h2; rw [add_mul] at h2; linarith
  have hle : ‖Δ‖ ≤ K * Real.sqrt τ :=
    le_of_mul_le_mul_right (by simpa [mul_assoc, mul_comm τ] using hbound) hτ_pos
  have hlt : K * Real.sqrt τ ≤ ‖Δ‖ / 2 := (mul_le_mul_of_nonneg_left
    ((Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq (by positivity)))
      hK_pos.le).trans_eq (by field_simp)
  linarith

private lemma exists_norm_conj_qubitZeroState_blocks_sub_le (H L ρ : Matrix s s ℂ) :
    ∃ C₁ C₂ : ℝ, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      let B := Matrix.of fun i j ↦ stepUnitary τ H L (i, 0) (j, 1)
      let D := Matrix.of fun i j ↦ stepUnitary τ H L (i, 1) (j, 1)
      let K := effDissipOp H L
      ‖B * ρ * Bᴴ - (τ : ℂ) • (L * ρ * Lᴴ)‖ ≤ C₂ * τ ^ 2 ∧
      ‖D * ρ * Dᴴ - (ρ + (τ : ℂ) • (K * ρ + ρ * Kᴴ))‖ ≤ C₂ * τ ^ 2 ∧
      ‖B * ρ * Dᴴ - (Real.sqrt τ : ℂ) • (L * ρ)‖ ≤ C₁ * τ ^ (3 / 2 : ℝ) ∧
      ‖D * ρ * Bᴴ - (Real.sqrt τ : ℂ) • (ρ * Lᴴ)‖ ≤ C₁ * τ ^ (3 / 2 : ℝ) := by
  obtain ⟨Cv, CD, hCv0, hCD0, hstep⟩ := exists_norm_stepUnitary_and_botRight_sub_le H L
  let K := effDissipOp H L; let nK := ‖(1 : Matrix s s ℂ)‖ + ‖K‖
  let CBB := Cv * ‖ρ‖ * (‖L‖ + Cv) + ‖L‖ * ‖ρ‖ * Cv
  let CDD := CD * ‖ρ‖ * (nK + CD) + nK * ‖ρ‖ * CD + ‖K * ρ * Kᴴ‖
  let CBD := Cv * ‖ρ‖ * (nK + CD) + ‖L‖ * ‖ρ‖ * CD + ‖L * ρ * Kᴴ‖
  let CDB := CD * ‖ρ‖ * (‖L‖ + Cv) + nK * ‖ρ‖ * Cv + ‖K * ρ * Lᴴ‖
  refine ⟨max CBD CDB, max CBB CDD, fun τ ⟨hτ, hτ1⟩ ↦ ?_⟩
  let B := Matrix.of fun i j ↦ stepUnitary τ H L (i, 0) (j, 1)
  let D := Matrix.of fun i j ↦ stepUnitary τ H L (i, 1) (j, 1)
  let B₀ : Matrix s s ℂ := (Real.sqrt τ : ℂ) • L; let D₀ : Matrix s s ℂ := 1 + (τ : ℂ) • K
  let V₀ := block2x2 (1 + (τ : ℂ) • effTopLeftOp H L) B₀ (-(Real.sqrt τ : ℂ) • Lᴴ) D₀
  have hΔB : ‖B - B₀‖ ≤ Cv * τ ^ (3 / 2 : ℝ) :=
    (show B - B₀ = Matrix.of fun i j ↦ (stepUnitary τ H L - V₀) (i, 0) (j, 1) by
      ext; simp [B, B₀, V₀]) ▸
      (norm_block_le (stepUnitary τ H L - V₀) 0 1).trans (hstep τ ⟨hτ, hτ1⟩).1
  have hΔD : ‖D - D₀‖ ≤ CD * τ ^ 2 := (hstep τ ⟨hτ, hτ1⟩).2
  have hΔD32 : ‖D - D₀‖ ≤ CD * τ ^ (3 / 2 : ℝ) :=
    hΔD.trans (mul_le_mul_of_nonneg_left (sq_le_rpow32 hτ hτ1) hCD0)
  have hB₀ : ‖B₀‖ = ‖L‖ * Real.sqrt τ := by
    rw [norm_ofReal_smul_nonneg (Real.sqrt_nonneg τ), mul_comm]
  have hB₀_le : ‖B₀‖ ≤ ‖L‖ :=
    hB₀ ▸ mul_le_of_le_one_right (norm_nonneg _) (Real.sqrt_le_one.mpr hτ1)
  have hB : ‖B‖ ≤ (‖L‖ + Cv) * Real.sqrt τ := by
    have h1 := hΔB.trans (mul_le_mul_of_nonneg_left (rpow32_le_sqrt hτ hτ1) hCv0)
    linarith [sub_add_cancel B B₀ ▸ norm_add_le (B - B₀) B₀]
  have hB_le : ‖B‖ ≤ ‖L‖ + Cv := hB.trans
    (mul_le_of_le_one_right (add_nonneg (norm_nonneg _) hCv0) (Real.sqrt_le_one.mpr hτ1))
  have hD₀ : ‖D₀‖ ≤ nK := (norm_add_le _ _).trans <| add_le_add le_rfl <|
    (norm_ofReal_smul_nonneg hτ K).le.trans (mul_le_of_le_one_left (norm_nonneg K) hτ1)
  have hD : ‖D‖ ≤ nK + CD := by
    have hτ2 : τ ^ 2 ≤ 1 := by nlinarith
    linarith [sub_add_cancel D D₀ ▸ norm_add_le (D - D₀) D₀,
      hΔD.trans (mul_le_of_le_one_right hCD0 hτ2)]
  have hsq : (Real.sqrt τ : ℂ) * (Real.sqrt τ : ℂ) = (τ : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hτ]
  have htBB : ‖B₀ * ρ * B₀ᴴ - (τ : ℂ) • (L * ρ * Lᴴ)‖ ≤ 0 * τ ^ (3 / 2 : ℝ) := by
    have hz : B₀ * ρ * B₀ᴴ - (τ : ℂ) • (L * ρ * Lᴴ) = 0 := by
      ext i j; simp only [B₀, Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      exact sub_eq_zero.mpr (by linear_combination (L * ρ * Lᴴ) i j * hsq)
    rw [hz, norm_zero, zero_mul]
  have hBB : ‖B * ρ * Bᴴ - (τ : ℂ) • (L * ρ * Lᴴ)‖ ≤ CBB * τ ^ 2 := by
    refine (norm_conj_approx_le hΔB hB hB₀.le hΔB htBB).trans_eq ?_
    have h32 : τ ^ (3 / 2 : ℝ) * Real.sqrt τ = τ ^ 2 := by
      rw [← sqrt_mul_self_eq_rpow32 hτ, mul_right_comm, Real.mul_self_sqrt hτ, sq]
    rw [add_zero]; calc _ = CBB * (τ ^ (3 / 2 : ℝ) * Real.sqrt τ) := by ring
      _ = CBB * τ ^ 2 := by rw [h32]
  have htDD : ‖D₀ * ρ * D₀ᴴ - (ρ + (τ : ℂ) • (K * ρ + ρ * Kᴴ))‖ ≤ ‖K * ρ * Kᴴ‖ * τ ^ 2 := by
    have he : D₀ * ρ * D₀ᴴ - (ρ + (τ : ℂ) • (K * ρ + ρ * Kᴴ)) =
        ((τ * τ : ℝ) : ℂ) • (K * ρ * Kᴴ) := by
      simp only [D₀, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
        Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, add_mul, mul_add,
        Matrix.one_mul, Matrix.mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
        Matrix.mul_assoc, smul_add, Complex.ofReal_mul]; abel
    rw [he, norm_ofReal_smul_nonneg (mul_nonneg hτ hτ), ← sq, mul_comm]
  have hDD : ‖D * ρ * Dᴴ - (ρ + (τ : ℂ) • (K * ρ + ρ * Kᴴ))‖ ≤ CDD * τ ^ 2 :=
    norm_conj_approx_le hΔD hD hD₀ hΔD htDD
  have htBD : ‖B₀ * ρ * D₀ᴴ - (Real.sqrt τ : ℂ) • (L * ρ)‖ ≤ ‖L * ρ * Kᴴ‖ * τ ^ (3 / 2 : ℝ) := by
    have he : B₀ * ρ * D₀ᴴ - (Real.sqrt τ : ℂ) • (L * ρ) =
        ((Real.sqrt τ * τ : ℝ) : ℂ) • (L * ρ * Kᴴ) := by
      ext; simp [B₀, D₀, Matrix.mul_add, Matrix.mul_assoc]; ring
    rw [he, norm_ofReal_smul_nonneg (mul_nonneg (Real.sqrt_nonneg τ) hτ),
      sqrt_mul_self_eq_rpow32 hτ, mul_comm]
  have htDB : ‖D₀ * ρ * B₀ᴴ - (Real.sqrt τ : ℂ) • (ρ * Lᴴ)‖ ≤ ‖K * ρ * Lᴴ‖ * τ ^ (3 / 2 : ℝ) := by
    have he : D₀ * ρ * B₀ᴴ - (Real.sqrt τ : ℂ) • (ρ * Lᴴ) =
        ((Real.sqrt τ * τ : ℝ) : ℂ) • (K * ρ * Lᴴ) := by
      ext; simp [B₀, D₀, Matrix.add_mul, Matrix.mul_assoc]; ring
    rw [he, norm_ofReal_smul_nonneg (mul_nonneg (Real.sqrt_nonneg τ) hτ),
      sqrt_mul_self_eq_rpow32 hτ, mul_comm]
  have hBD := (norm_conj_approx_le hΔB hD hB₀_le hΔD32 htBD).trans
    (mul_le_mul_of_nonneg_right (le_max_left CBD CDB) (Real.rpow_nonneg hτ _))
  have hDB := (norm_conj_approx_le hΔD32 hB_le hD₀ hΔB htDB).trans
    (mul_le_mul_of_nonneg_right (le_max_right CBD CDB) (Real.rpow_nonneg hτ _))
  exact ⟨hBB.trans (mul_le_mul_of_nonneg_right (le_max_left CBB CDD) (sq_nonneg τ)),
    hDD.trans (mul_le_mul_of_nonneg_right (le_max_right CBB CDD) (sq_nonneg τ)), hBD, hDB⟩

/-- Quantitative $O(\tau^{3/2})$ joint-state expansion of $V(\tau)(\rho \otimes |0\rangle\langle 0|)
V(\tau)^\ast$ on `[0, 1]`, unaffected by the `(0, 0)` block of $V(\tau)$. -/
theorem exists_norm_joint_stepUnitary_sub_le (H L ρ : Matrix s s ℂ) :
    ∃ C : ℝ, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ‖stepUnitary τ H L * (ρ ⊗ₖ qubitZeroState) * (stepUnitary τ H L)ᴴ -
        block2x2 ((τ : ℂ) • (L * ρ * Lᴴ)) ((Real.sqrt τ : ℂ) • (L * ρ))
          ((Real.sqrt τ : ℂ) • (ρ * Lᴴ))
          (ρ + (τ : ℂ) • (effDissipOp H L * ρ + ρ * (effDissipOp H L)ᴴ))‖ ≤
        C * τ ^ (3 / 2 : ℝ) := by
  obtain ⟨C₁, C₂, hblk⟩ := exists_norm_conj_qubitZeroState_blocks_sub_le H L ρ
  refine ⟨2 * max C₂ 0 + 2 * C₁, fun τ ⟨hτ, hτ1⟩ ↦ ?_⟩
  rcases hblk τ ⟨hτ, hτ1⟩ with ⟨hBB, hDD, hBD, hDB⟩
  rw [conj_kronecker_qubitZeroState, block2x2_sub]
  refine (norm_block2x2_le _ _ _ _).trans ?_
  have hτ2 := sq_le_rpow32 hτ hτ1
  have hBB' := hBB.trans (mul_le_mul_of_nonneg_right (le_max_left C₂ 0) (sq_nonneg τ))
  have hDD' := hDD.trans (mul_le_mul_of_nonneg_right (le_max_left C₂ 0) (sq_nonneg τ))
  linarith [mul_le_mul_of_nonneg_left hτ2 (le_max_right C₂ 0)]

/-- Sharp quantitative $O(\tau^2)$ approximation $\mathcal{V}_s \rho = \rho + \tau \mathcal{L}^\star
\rho + O(\tau^2)$ of the unconditional qubit-probe step for Hermitian $H$. -/
theorem exists_norm_uncondStep_sub_le_sq {H : Matrix s s ℂ} (hH : H.IsHermitian)
    (L ρ : Matrix s s ℂ) :
    ∃ C : ℝ, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ‖uncondStep (stepUnitary τ H L) qubitZeroState ρ - (ρ + (τ : ℂ) • singleGKLS H L ρ)‖ ≤
        C * τ ^ 2 := by
  obtain ⟨_, C₂, hblk⟩ := exists_norm_conj_qubitZeroState_blocks_sub_le H L ρ
  refine ⟨2 * C₂, fun τ hτ_mem ↦ ?_⟩
  rcases hblk τ hτ_mem with ⟨hBB, hDD, _, _⟩
  let B := Matrix.of fun i j ↦ stepUnitary τ H L (i, 0) (j, 1)
  let D := Matrix.of fun i j ↦ stepUnitary τ H L (i, 1) (j, 1)
  have heq : uncondStep (stepUnitary τ H L) qubitZeroState ρ - (ρ + (τ : ℂ) • singleGKLS H L ρ) =
      (B * ρ * Bᴴ - (τ : ℂ) • (L * ρ * Lᴴ)) +
        (D * ρ * Dᴴ - (ρ + (τ : ℂ) • (effDissipOp H L * ρ + ρ * (effDissipOp H L)ᴴ))) := by
    rw [uncondStep_apply, conj_kronecker_qubitZeroState, partialTraceRight_block2x2,
      singleGKLS_eq_effDissipOp hH L ρ]; ext; simp [B, D]; ring
  exact (heq ▸ norm_add_le _ _).trans (by linarith)

private lemma partialTraceRight_conj_homodyneProj (b : Bool)
    (Z : Matrix (s × Fin 2) (s × Fin 2) ℂ) :
    (((1 : Matrix s s ℂ) ⊗ₖ homodyneProj b) * Z *
        ((1 : Matrix s s ℂ) ⊗ₖ homodyneProj b)ᴴ).partialTraceRight =
      (1 / 2 : ℂ) • (Matrix.of (fun i j ↦ Z (i, 0) (j, 0)) +
          Matrix.of (fun i j ↦ Z (i, 1) (j, 1))) +
        (((if b then (1 : ℝ) else -1) * (1 / 2) : ℝ) : ℂ) •
          (Matrix.of (fun i j ↦ Z (i, 0) (j, 1)) + Matrix.of (fun i j ↦ Z (i, 1) (j, 0))) := by
  have hP : ((1 : Matrix s s ℂ) ⊗ₖ homodyneProj b) = (1 / 2 : ℂ) • block2x2 1
      (((if b then (1 : ℝ) else -1) : ℂ) • 1) (((if b then (1 : ℝ) else -1) : ℂ) • 1) 1 := by
    ext ⟨_, u⟩ ⟨_, v⟩; fin_cases u <;> fin_cases v <;> cases b <;> simp [Matrix.one_apply]
  conv_lhs => rw [eq_block2x2_blocks Z]
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, conjTranspose_homodyneProj, hP]
  cases b <;> (simp only [↓reduceIte, Bool.false_eq_true, Complex.ofReal_one, Complex.ofReal_neg,
    one_smul, neg_smul, block2x2_mul, smul_mul_assoc, mul_smul_comm, Matrix.one_mul,
    Matrix.mul_one, neg_mul, mul_neg, block2x2_smul, partialTraceRight_block2x2]; ext; simp; ring)

/-- Quantitative $O(\tau^{3/2})$ expansion of the conditional homodyne step map
$\mathcal{M}_\pm \rho$ for Hermitian $H$. -/
theorem exists_norm_condStepMap_homodyne_sub_le {H : Matrix s s ℂ} (hH : H.IsHermitian)
    (L ρ : Matrix s s ℂ) :
    ∃ C : ℝ, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ b : Bool,
      ‖condStepMap (stepUnitary τ H L) qubitZeroState homodyneProj b ρ - ((1 / 2 : ℂ) • ρ +
          (((if b then (1 : ℝ) else -1) * (1 / 2) * Real.sqrt τ : ℝ) : ℂ) • (L * ρ + ρ * Lᴴ) +
          (((1 / 2) * τ : ℝ) : ℂ) • singleGKLS H L ρ)‖ ≤ C * τ ^ (3 / 2 : ℝ) := by
  obtain ⟨Cz, hCz⟩ := exists_norm_joint_stepUnitary_sub_le H L ρ
  refine ⟨2 * Cz, fun τ hτ_mem b ↦ ?_⟩
  let Z := stepUnitary τ H L * (ρ ⊗ₖ qubitZeroState) * (stepUnitary τ H L)ᴴ
  let Z₀ := block2x2 ((τ : ℂ) • (L * ρ * Lᴴ)) ((Real.sqrt τ : ℂ) • (L * ρ))
    ((Real.sqrt τ : ℂ) • (ρ * Lᴴ)) (ρ + (τ : ℂ) • (effDissipOp H L * ρ + ρ * (effDissipOp H L)ᴴ))
  let P := (1 : Matrix s s ℂ) ⊗ₖ homodyneProj b
  have hZ₀ : (P * Z₀ * Pᴴ).partialTraceRight = (1 / 2 : ℂ) • ρ +
      (((if b then (1 : ℝ) else -1) * (1 / 2) * Real.sqrt τ : ℝ) : ℂ) • (L * ρ + ρ * Lᴴ) +
      (((1 / 2) * τ : ℝ) : ℂ) • singleGKLS H L ρ := by
    rw [partialTraceRight_conj_homodyneProj b Z₀, singleGKLS_eq_effDissipOp hH L ρ]
    cases b <;> (ext; simp [Z₀]; ring)
  have hdiff : condStepMap (stepUnitary τ H L) qubitZeroState homodyneProj b ρ -
      (P * Z₀ * Pᴴ).partialTraceRight = (P * (Z - Z₀) * Pᴴ).partialTraceRight := by
    rw [condStepMap_apply]; simp only [P, Z, Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]
    ext; simp [Matrix.partialTraceRight_apply, Finset.sum_sub_distrib]
  rw [← hZ₀, hdiff, partialTraceRight_conj_homodyneProj b (Z - Z₀)]
  have hblock (c : ℝ) (hc : |c| = 1 / 2) (u₁ v₁ u₂ v₂ : Fin 2) :
      ‖(c : ℂ) • (Matrix.of (fun i j ↦ (Z - Z₀) (i, u₁) (j, v₁)) +
        Matrix.of (fun i j ↦ (Z - Z₀) (i, u₂) (j, v₂)))‖ ≤ ‖Z - Z₀‖ := by
    rw [norm_ofReal_smul, hc]
    linarith [(norm_add_le _ _).trans (add_le_add (norm_block_le (Z - Z₀) u₁ v₁)
      (norm_block_le (Z - Z₀) u₂ v₂))]
  have hb1 := hblock (1 / 2) (by norm_num) 0 0 1 1
  have hb2 := hblock ((if b then (1 : ℝ) else -1) * (1 / 2)) (by cases b <;> norm_num) 0 1 1 0
  push_cast at hb1; exact (norm_add_le _ _).trans (by linarith [hCz τ hτ_mem])

/-- Leading $O(\tau)$ first-order approximation $\mathcal{M}_\pm \rho = \frac{1}{2} \rho \pm
\frac{1}{2}\sqrt{\tau}(L\rho + \rho L^\ast) + O(\tau)$ for Hermitian $H$. -/
theorem exists_norm_condStepMap_homodyne_firstOrder_le {H : Matrix s s ℂ} (hH : H.IsHermitian)
    (L ρ : Matrix s s ℂ) :
    ∃ C : ℝ, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ b : Bool,
      ‖condStepMap (stepUnitary τ H L) qubitZeroState homodyneProj b ρ - ((1 / 2 : ℂ) • ρ +
          (((if b then (1 : ℝ) else -1) * (1 / 2) * Real.sqrt τ : ℝ) : ℂ) • (L * ρ + ρ * Lᴴ))‖ ≤
        C * τ := by
  obtain ⟨Cm, hCm⟩ := exists_norm_condStepMap_homodyne_sub_le hH L ρ
  refine ⟨max Cm 0 + (1 / 2) * ‖singleGKLS H L ρ‖, fun τ ⟨hτ, hτ1⟩ b ↦ ?_⟩
  let A := (1 / 2 : ℂ) • ρ +
    (((if b then (1 : ℝ) else -1) * (1 / 2) * Real.sqrt τ : ℝ) : ℂ) • (L * ρ + ρ * Lᴴ)
  let G := (((1 / 2) * τ : ℝ) : ℂ) • singleGKLS H L ρ
  have hr32_τ : τ ^ (3 / 2 : ℝ) ≤ τ := (sqrt_mul_self_eq_rpow32 hτ) ▸
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr hτ1) hτ).trans_eq (one_mul _)
  have h1 := ((hCm τ ⟨hτ, hτ1⟩ b).trans (mul_le_mul_of_nonneg_right (le_max_left Cm 0)
    (Real.rpow_nonneg hτ _))).trans (mul_le_mul_of_nonneg_left hr32_τ (le_max_right Cm 0))
  have h2 : ‖G‖ = (1 / 2) * ‖singleGKLS H L ρ‖ * τ := by
    rw [norm_ofReal_smul_nonneg (mul_nonneg (by norm_num) hτ)]; ring
  exact ((show condStepMap (stepUnitary τ H L) qubitZeroState homodyneProj b ρ - A =
      (condStepMap (stepUnitary τ H L) qubitZeroState homodyneProj b ρ - (A + G)) + G by abel) ▸
    norm_add_le _ _).trans (by linarith)

/-- Quantitative $O(\tau^{3/2})$ Born-probability expansion $p(\pm 1) = \frac{1}{2} \pm
\frac{1}{2}\sqrt{\tau}\,\mathrm{Re}\,\mathrm{tr}_s(\rho(L + L^\ast)) + O(\tau^{3/2})$. -/
theorem exists_abs_stepProb_homodyne_sub_le {H : Matrix s s ℂ} (hH : H.IsHermitian)
    (L : Matrix s s ℂ) {ρ : Matrix s s ℂ} (hρ : ρ.IsDensityMatrix) :
    ∃ C : ℝ, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ b : Bool,
      |stepProb (stepUnitary τ H L) qubitZeroState homodyneProj ρ b -
        (1 / 2 + (if b then 1 else -1) * (1 / 2) * Real.sqrt τ * RCLike.re (ρ * (L + Lᴴ)).trace)| ≤
        C * τ ^ (3 / 2 : ℝ) := by
  obtain ⟨Cm, hCm⟩ := exists_norm_condStepMap_homodyne_sub_le hH L ρ
  refine ⟨(Fintype.card s : ℝ) * Cm, fun τ hτ_mem b ↦ ?_⟩
  let M₀ := (1 / 2 : ℂ) • ρ + (((1 / 2) * τ : ℝ) : ℂ) • singleGKLS H L ρ +
    (((if b then (1 : ℝ) else -1) * (1 / 2) * Real.sqrt τ : ℝ) : ℂ) • (L * ρ + ρ * Lᴴ)
  have htr : RCLike.re M₀.trace =
      1 / 2 + (if b then 1 else -1) * (1 / 2) * Real.sqrt τ * RCLike.re (ρ * (L + Lᴴ)).trace := by
    have hcyc : (L * ρ + ρ * Lᴴ).trace = (ρ * (L + Lᴴ)).trace := by
      rw [Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_mul_comm L ρ]
    simp only [M₀, Matrix.trace_add, Matrix.trace_smul, hρ.trace, trace_singleGKLS_apply,
      hcyc, smul_eq_mul, mul_one, mul_zero, add_zero, RCLike.re_eq_complex_re,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; norm_num
  rw [stepProb_apply, ← htr, ← map_sub, ← Matrix.trace_sub]
  have hnt :
      ‖(condStepMap (stepUnitary τ H L) qubitZeroState homodyneProj b ρ - M₀).trace‖ ≤
        (Fintype.card s : ℝ) *
          ‖condStepMap (stepUnitary τ H L) qubitZeroState homodyneProj b ρ - M₀‖ :=
    (norm_sum_le _ _).trans <|
      (Finset.sum_le_sum fun i _ ↦ Matrix.norm_apply_le_frobenius_norm _ i i).trans_eq (by simp)
  exact ((Complex.abs_re_le_norm _).trans hnt).trans
    ((mul_le_mul_of_nonneg_left (by simpa [M₀, add_right_comm] using hCm τ hτ_mem b)
      (Nat.cast_nonneg _)).trans_eq (by ring))

/-- Conditional expectation of the homodyne innovation $\Delta I_n$ vanishes to order
$O(\tau^{3/2})$. -/
theorem exists_abs_sum_stepProb_mul_homodyneInnov_le {H : Matrix s s ℂ} (hH : H.IsHermitian)
    (L : Matrix s s ℂ) {ρ : Matrix s s ℂ} (hρ : ρ.IsDensityMatrix) :
    ∃ C : ℝ, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      |∑ b : Bool, stepProb (stepUnitary τ H L) qubitZeroState homodyneProj ρ b *
        homodyneInnov τ L ρ b| ≤ C * τ ^ (3 / 2 : ℝ) := by
  obtain ⟨Cp, hCp⟩ := exists_abs_stepProb_homodyne_sub_le hH L hρ
  refine ⟨2 * max Cp 0, fun τ ⟨hτ, hτ1⟩ ↦ ?_⟩
  let p := stepProb (stepUnitary τ H L) qubitZeroState homodyneProj ρ
  let lam := homodyneSignal L ρ
  have hsum1 : p true + p false = 1 := by
    simpa [p, Fintype.sum_bool] using sum_stepProb_eq_one (stepUnitary_mem_unitaryGroup hH τ L)
      isDensityMatrix_qubitZeroState isMeasurementFamily_homodyneProj hρ
  have hident : (∑ b : Bool, p b * homodyneInnov τ L ρ b) =
      ((p true - (1 / 2 + 1 * (1 / 2) * Real.sqrt τ * lam)) -
        (p false - (1 / 2 + (-1) * (1 / 2) * Real.sqrt τ * lam))) * Real.sqrt τ := by
    rw [Fintype.sum_bool, homodyneInnov_def, homodyneInnov_def, homodyneReadoutInc_true,
      homodyneReadoutInc_false]
    linear_combination -lam * τ * hsum1 + lam * (Real.mul_self_sqrt hτ)
  have ht := (hCp τ ⟨hτ, hτ1⟩ true).trans
    (mul_le_mul_of_nonneg_right (le_max_left Cp 0) (Real.rpow_nonneg hτ _))
  have hf := (hCp τ ⟨hτ, hτ1⟩ false).trans
    (mul_le_mul_of_nonneg_right (le_max_left Cp 0) (Real.rpow_nonneg hτ _))
  simp only [↓reduceIte, Bool.false_eq_true, ← homodyneSignal_def] at ht hf
  rw [hident, abs_mul, abs_of_nonneg (Real.sqrt_nonneg τ)]
  exact (mul_le_mul ((abs_sub _ _).trans (by linarith)) (Real.sqrt_le_one.mpr hτ1)
    (Real.sqrt_nonneg τ) (by positivity)).trans_eq (mul_one _)

/-- Uniform $O(\tau^{3/2})$ discrete homodyne filter difference equation on `[0, 1]` whenever
$p(b) \ge \frac{1}{4}$. -/
theorem exists_norm_condStepState_homodyne_sub_le_of_prob_ge {H : Matrix s s ℂ}
    (hH : H.IsHermitian) (L : Matrix s s ℂ) {ρ : Matrix s s ℂ} (hρ : ρ.IsDensityMatrix) :
    ∃ C : ℝ, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ b : Bool,
      1 / 4 ≤ stepProb (stepUnitary τ H L) qubitZeroState homodyneProj ρ b →
      ‖condStepState (stepUnitary τ H L) qubitZeroState homodyneProj ρ b -
        (ρ + (τ : ℂ) • singleGKLS H L ρ +
          (homodyneInnov τ L ρ b : ℂ) • (L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ))‖ ≤
        C * τ ^ (3 / 2 : ℝ) := by
  obtain ⟨Cm, hCm⟩ := exists_norm_condStepMap_homodyne_sub_le hH L ρ
  obtain ⟨Cp, hCp⟩ := exists_abs_stepProb_homodyne_sub_le hH L hρ
  let lam := homodyneSignal L ρ; let S := L * ρ + ρ * Lᴴ; let G := singleGKLS H L ρ
  let R_alg := ((lam ^ 3 : ℝ) : ℂ) • ρ - ((lam ^ 2 : ℝ) : ℂ) • S + (lam : ℂ) • G
  let MT : ℝ := ‖ρ‖ + ‖G‖ + (1 + |lam|) * ‖S - (lam : ℂ) • ρ‖; let Cp' : ℝ := max Cp 0
  refine ⟨2 * (2 * max Cm 0 + ‖R_alg‖ + 2 * Cp' * MT), fun τ ⟨hτ, hτ1⟩ b hp ↦ ?_⟩
  let p := stepProb (stepUnitary τ H L) qubitZeroState homodyneProj ρ b
  let dy := homodyneReadoutInc τ b
  let T := ρ + (τ : ℂ) • G + (homodyneInnov τ L ρ b : ℂ) • (S - (lam : ℂ) • ρ)
  have hp_pos : 0 < 2 * p := by linarith
  have hinv_le : (2 * p)⁻¹ ≤ 2 := (inv_le_comm₀ hp_pos (by norm_num)).mpr (by linarith)
  have hdy_abs : |dy| = Real.sqrt τ := by cases b <;> simp [dy, abs_of_nonneg (Real.sqrt_nonneg τ)]
  have hinnov : |homodyneInnov τ L ρ b| ≤ 1 + |lam| := (abs_sub _ _).trans <| by
    rw [abs_mul, hdy_abs, abs_of_nonneg hτ]
    linarith [Real.sqrt_le_one.mpr hτ1, mul_le_mul_of_nonneg_left hτ1 (abs_nonneg lam)]
  have hT_norm : ‖T‖ ≤ MT := (norm_add_le _ _).trans <| add_le_add
    ((norm_add_le _ _).trans (by rw [norm_ofReal_smul_nonneg hτ]; nlinarith [norm_nonneg G]))
    (by rw [norm_ofReal_smul]; exact mul_le_mul_of_nonneg_right hinnov (norm_nonneg _))
  have hpoly : ((1 + dy * lam : ℝ) : ℂ) • T - (ρ + (dy : ℂ) • S + (τ : ℂ) • G) =
      ((dy * τ : ℝ) : ℂ) • R_alg := by
    have hsq : (dy : ℂ) * (dy : ℂ) = (τ : ℂ) := by
      exact_mod_cast (by simpa [pow_two, dy] using sq_homodyneReadoutInc hτ b : dy * dy = τ)
    dsimp only [T, R_alg]; rw [homodyneInnov_def]; ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_one]
    linear_combination ((lam : ℂ) * S i j - (lam : ℂ) ^ 2 * ρ i j) * hsq
  have h2M : ‖(2 : ℂ) • condStepMap (stepUnitary τ H L) qubitZeroState homodyneProj b ρ -
      (ρ + (dy : ℂ) • S + (τ : ℂ) • G)‖ ≤ 2 * max Cm 0 * τ ^ (3 / 2 : ℝ) := by
    have hEq : (2 : ℂ) • condStepMap (stepUnitary τ H L) qubitZeroState homodyneProj b ρ -
        (ρ + (dy : ℂ) • S + (τ : ℂ) • G) = (2 : ℂ) • (condStepMap (stepUnitary τ H L) qubitZeroState
          homodyneProj b ρ - ((1 / 2 : ℂ) • ρ + (((if b then (1 : ℝ) else -1) * (1 / 2) *
            Real.sqrt τ : ℝ) : ℂ) • S + (((1 / 2) * τ : ℝ) : ℂ) • G)) := by
      cases b <;> (ext; simp [dy, homodyneReadoutInc_def]; ring)
    rw [hEq, norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact (mul_le_mul_of_nonneg_left ((hCm τ ⟨hτ, hτ1⟩ b).trans
      (mul_le_mul_of_nonneg_right (le_max_left Cm 0) (Real.rpow_nonneg hτ _)))
      (by norm_num)).trans_eq (by ring)
  have h2p : |(1 + dy * lam) - 2 * p| ≤ 2 * Cp' * τ ^ (3 / 2 : ℝ) := by
    have hEq : (1 + dy * lam) - 2 * p = -2 * (p - (1 / 2 + (if b then 1 else -1) * (1 / 2) *
        Real.sqrt τ * RCLike.re (ρ * (L + Lᴴ)).trace)) := by
      rw [← homodyneSignal_def L ρ]
      cases b <;> (simp only [dy, lam, p, homodyneReadoutInc_true, homodyneReadoutInc_false,
        ↓reduceIte, Bool.false_eq_true]; ring)
    rw [hEq, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    exact (mul_le_mul_of_nonneg_left ((hCp τ ⟨hτ, hτ1⟩ b).trans
      (mul_le_mul_of_nonneg_right (le_max_left Cp 0) (Real.rpow_nonneg hτ _)))
      (by norm_num)).trans_eq (by dsimp [Cp']; ring)
  have hR_norm : ‖-(((dy * τ : ℝ) : ℂ) • R_alg)‖ = ‖R_alg‖ * τ ^ (3 / 2 : ℝ) := by
    rw [norm_neg, norm_ofReal_smul, abs_mul, hdy_abs, abs_of_nonneg hτ,
      sqrt_mul_self_eq_rpow32 hτ, mul_comm]
  have hnum : (2 : ℂ) • condStepMap (stepUnitary τ H L) qubitZeroState homodyneProj b ρ -
      ((2 * p : ℝ) : ℂ) • T =
      ((2 : ℂ) • condStepMap (stepUnitary τ H L) qubitZeroState homodyneProj b ρ -
          (ρ + (dy : ℂ) • S + (τ : ℂ) • G)) +
        (-(((dy * τ : ℝ) : ℂ) • R_alg) + (((1 + dy * lam) - 2 * p : ℝ) : ℂ) • T) := by
    ext i j; have hpij := congrArg (fun M ↦ M i j) hpoly
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat] at hpij ⊢
    linear_combination -hpij
  have hstate : condStepState (stepUnitary τ H L) qubitZeroState homodyneProj ρ b - T =
      (((2 * p)⁻¹ : ℝ) : ℂ) • ((2 : ℂ) • condStepMap (stepUnitary τ H L) qubitZeroState
        homodyneProj b ρ - ((2 * p : ℝ) : ℂ) • T) := by
    rw [condStepState_apply]; ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
      Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hp0 : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    change (p : ℂ)⁻¹ * (condStepMap (stepUnitary τ H L) qubitZeroState homodyneProj b ρ) i j -
      T i j = (2 * (p : ℂ))⁻¹ * (2 * (condStepMap (stepUnitary τ H L) qubitZeroState
        homodyneProj b ρ) i j - 2 * (p : ℂ) * T i j)
    field_simp [hp0]
  rw [hstate, norm_ofReal_smul_nonneg (inv_nonneg.mpr hp_pos.le)]
  have hp_term : ‖(((1 + dy * lam) - 2 * p : ℝ) : ℂ) • T‖ ≤ (2 * Cp' * MT) * τ ^ (3 / 2 : ℝ) := by
    rw [norm_ofReal_smul]; nlinarith [mul_le_mul h2p hT_norm (norm_nonneg T) (by positivity)]
  have hsum_num : ‖(2 : ℂ) • condStepMap (stepUnitary τ H L) qubitZeroState homodyneProj b ρ -
      ((2 * p : ℝ) : ℂ) • T‖ ≤ (2 * max Cm 0 + ‖R_alg‖ + 2 * Cp' * MT) * τ ^ (3 / 2 : ℝ) := by
    linarith [(hnum ▸ norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))]
  exact (mul_le_mul hinv_le hsum_num (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- Quantitative discrete quantum filter difference equation: for Hermitian $H$ and density matrix
$\rho$, there exist $\tau_0 > 0$ and $C$ such that on `[0, τ₀]` both outcomes have
$p(b) \ge \frac{1}{4}$ and satisfy the $O(\tau^{3/2})$ filter expansion. -/
theorem exists_pos_norm_condStepState_homodyne_sub_le {H : Matrix s s ℂ} (hH : H.IsHermitian)
    (L : Matrix s s ℂ) {ρ : Matrix s s ℂ} (hρ : ρ.IsDensityMatrix) :
    ∃ τ₀ > 0, ∃ C : ℝ, ∀ τ ∈ Set.Icc (0 : ℝ) τ₀, ∀ b : Bool,
      1 / 4 ≤ stepProb (stepUnitary τ H L) qubitZeroState homodyneProj ρ b ∧
      ‖condStepState (stepUnitary τ H L) qubitZeroState homodyneProj ρ b -
        (ρ + (τ : ℂ) • singleGKLS H L ρ +
          (homodyneInnov τ L ρ b : ℂ) • (L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ))‖ ≤
        C * τ ^ (3 / 2 : ℝ) := by
  obtain ⟨Cp, hCp⟩ := exists_abs_stepProb_homodyne_sub_le hH L hρ
  obtain ⟨Cf, hCf⟩ := exists_norm_condStepState_homodyne_sub_le_of_prob_ge hH L hρ
  let B : ℝ := (1 / 2) * |homodyneSignal L ρ| + max Cp 0 + 1; have hB_pos : 0 < B := by positivity
  refine ⟨min 1 ((1 / (4 * B)) ^ 2), lt_min zero_lt_one (by positivity), Cf,
    fun τ ⟨hτ, hτ_le⟩ b ↦ ?_⟩
  have hτ1 : τ ≤ 1 := hτ_le.trans (min_le_left _ _)
  have hp_ge : 1 / 4 ≤ stepProb (stepUnitary τ H L) qubitZeroState homodyneProj ρ b := by
    have hp_approx := (hCp τ ⟨hτ, hτ1⟩ b).trans
      (mul_le_mul_of_nonneg_right (le_max_left Cp 0) (Real.rpow_nonneg hτ _))
    have hsqrt_le : Real.sqrt τ ≤ 1 / (4 * B) :=
      (Real.sqrt_le_sqrt (hτ_le.trans (min_le_right _ _))).trans_eq (Real.sqrt_sq (by positivity))
    have hlin : |(if b then (1 : ℝ) else -1) * (1 / 2) * Real.sqrt τ *
        RCLike.re (ρ * (L + Lᴴ)).trace| = (1 / 2) * |homodyneSignal L ρ| * Real.sqrt τ := by
      rw [← homodyneSignal_def]
      cases b <;> (simp [abs_mul, abs_of_nonneg (Real.sqrt_nonneg τ)]; ring)
    have hB_sqrt : B * Real.sqrt τ ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left hsqrt_le hB_pos.le).trans_eq (by field_simp)
    have hrem : max Cp 0 * τ ^ (3 / 2 : ℝ) ≤ max Cp 0 * Real.sqrt τ :=
      mul_le_mul_of_nonneg_left (rpow32_le_sqrt hτ hτ1) (le_max_right Cp 0)
    dsimp [B] at hB_sqrt
    linarith [neg_le_of_abs_le hp_approx, neg_le_of_abs_le (le_of_eq hlin), Real.sqrt_nonneg τ]
  exact ⟨hp_ge, hCf τ ⟨hτ, hτ1⟩ b hp_ge⟩

end FixedSystem

/-- Concrete `Fin 2` counterexample (`H = 0`, `L = loweringJumpOp`) refuting the $O(\tau^{3/2})$
expansion of $V(\tau)$ with `effDissipOp` in the `(0, 0)` block under Hermitian $H$. -/
theorem not_exists_stepUnitary_printed_approx_fin2 :
    (0 : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian ∧
    effTopLeftOp (0 : Matrix (Fin 2) (Fin 2) ℂ) loweringJumpOp ≠
      effDissipOp (0 : Matrix (Fin 2) (Fin 2) ℂ) loweringJumpOp ∧
    ¬ ∃ C : ℝ, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ‖stepUnitary τ (0 : Matrix (Fin 2) (Fin 2) ℂ) loweringJumpOp -
        block2x2 (1 + (τ : ℂ) • effDissipOp 0 loweringJumpOp) ((Real.sqrt τ : ℂ) • loweringJumpOp)
          (-(Real.sqrt τ : ℂ) • loweringJumpOpᴴ)
          (1 + (τ : ℂ) • effDissipOp 0 loweringJumpOp)‖ ≤ C * τ ^ (3 / 2 : ℝ) :=
  ⟨Matrix.isHermitian_zero, effTopLeftOp_zero_loweringJumpOp_ne,
    not_exists_stepUnitary_printed_approx_of_not_commute 0
      ((effTopLeftOp_eq_effDissipOp_iff 0 loweringJumpOp).not.mp
        effTopLeftOp_zero_loweringJumpOp_ne)⟩

end SmallTimeExpansions
end Papers.arxiv_2407_06378
