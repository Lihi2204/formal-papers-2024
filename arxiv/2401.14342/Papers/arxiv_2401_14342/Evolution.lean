module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Belhaj, S. E. Ennadifi, L. Jebli,
   "Probing Quantum Entanglement from Quantum Correction to Newtonian Potential Energy",
   arXiv:2401.14342 (v1), https://arxiv.org/abs/2401.14342. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Positional Qubit Hilbert Spaces, Gravitational Time Evolution, and Separability

This module formalizes Section 3 of A. Belhaj, S. E. Ennadifi, and L. Jebli,
*Probing Quantum Entanglement from Quantum Correction to Newtonian Potential Energy*
(`arXiv:2401.14342v1`), developing the single-particle and bipartite positional qubit Hilbert
spaces, the tensor-product isomorphism, Schrödinger unitary evolution under the diagonal
gravitational interaction potential, the exact determinant and phase-quantization
characterization of bipartite separability, the negative sign of the physical induced phase
shift, and counterexamples to three discrepancies in the source text.

## Main declarations

- `Papers.arxiv_2401_14342.SingleParticleSpace`,
  `Papers.arxiv_2401_14342.BipartiteSpace`,
  `Papers.arxiv_2401_14342.posKetPlus`, `Papers.arxiv_2401_14342.posKetMinus`,
  `Papers.arxiv_2401_14342.initialSingleState`,
  `Papers.arxiv_2401_14342.bipartiteKet`,
  `Papers.arxiv_2401_14342.bipartiteTensorEquiv`,
  `Papers.arxiv_2401_14342.initialBipartiteState`: single-particle and bipartite positional
  qubit spaces, orthonormal computational basis states, tensor-product equivalence, and initial
  product state.
- `Papers.arxiv_2401_14342.gravPotentialMatrix`,
  `Papers.arxiv_2401_14342.printedGravPotentialMatrix`,
  `Papers.arxiv_2401_14342.gravTimeEvolutionMatrix`,
  `Papers.arxiv_2401_14342.sameDirPhase`, `Papers.arxiv_2401_14342.oppDirPhase`,
  `Papers.arxiv_2401_14342.inducedPhaseShift`,
  `Papers.arxiv_2401_14342.evolvedBipartiteState`,
  `Papers.arxiv_2401_14342.hasDerivAt_evolvedBipartiteState`,
  `Papers.arxiv_2401_14342.schrodinger_eq_evolvedBipartiteState`,
  `Papers.arxiv_2401_14342.evolvedBipartiteState_eq_phases`,
  `Papers.arxiv_2401_14342.evolvedBipartiteState_eq_factored`: Hermitian gravitational potential
  matrix, unitary matrix-exponential time evolution, Schrödinger differential equation, and
  factored phase form of the evolved state.
- `Papers.arxiv_2401_14342.IsSeparableBipartiteState`,
  `Papers.arxiv_2401_14342.isSeparableBipartiteState_iff_det_eq_zero`,
  `Papers.arxiv_2401_14342.isSeparable_evolvedBipartiteState_iff`,
  `Papers.arxiv_2401_14342.not_isSeparable_of_abs_phase_lt_pi`,
  `Papers.arxiv_2401_14342.physicalPhaseShift`,
  `Papers.arxiv_2401_14342.printedPhaseShift`,
  `Papers.arxiv_2401_14342.physicalPhaseShift_neg`,
  `Papers.arxiv_2401_14342.printedPhaseShift_ne_physicalPhaseShift`,
  `Papers.arxiv_2401_14342.printedGravPotentialMatrix_phase_ne`,
  `Papers.arxiv_2401_14342.exists_separable_of_ne_two_pi_nat`: rank-one determinant
  separability criterion, exact integer-$\pi$ separability quantization, negativity of the
  physical induced phase shift, and counterexamples to the printed potential matrix, the $2\pi n$
  separability condition, and the printed phase sign.

## Source correspondence

- `main.tex` (`arXiv:2401.14342v1`, Section 3):
  - `\label{eq10}`–`\label{eq13}`: `SingleParticleSpace`, `BipartiteSpace`, `posKetPlus`,
    `posKetMinus`, `inner_posKetPlus_self`, `inner_posKetMinus_self`,
    `inner_posKetPlus_posKetMinus`, `initialSingleState`,
    `isNormalizedState_initialSingleState`, `bipartiteKet`, `inner_bipartiteKet`,
    `norm_bipartiteKet`, `isNormalizedState_bipartiteKet`, `bipartiteTensorEquiv`,
    `bipartiteTensorEquiv_tmul`, `initialBipartiteState`, `initialBipartiteState_eq_tensor`,
    `initialBipartiteState_eq_basis_sum`, `isNormalizedState_initialBipartiteState`
  - `\label{eq14}`, `\label{eq16}`–`\label{eq18}`, `\label{eq20}`–`\label{eq21}`:
    `gravPotentialMatrix`, `isHermitian_gravPotentialMatrix`, `gravTimeEvolutionMatrix`,
    `sameDirPhase`, `oppDirPhase`, `inducedPhaseShift`, `oppDirPhase_sub_sameDirPhase`,
    `gravTimeEvolutionMatrix_eq_diagonal`, `gravTimeEvolutionMatrix_mem_unitaryGroup`,
    `evolvedBipartiteState`, `hasDerivAt_evolvedBipartiteState`,
    `schrodinger_eq_evolvedBipartiteState`, `evolvedBipartiteState_eq_phases`,
    `evolvedBipartiteState_eq_factored`, `isNormalizedState_evolvedBipartiteState`
  - `\label{25}`, `\label{eq23}`: `IsSeparableBipartiteState`,
    `isSeparableBipartiteState_iff_tensor`, `isSeparableBipartiteState_iff_det_eq_zero`,
    `isSeparable_evolvedBipartiteState_iff`, `not_isSeparable_evolvedBipartiteState_iff`,
    `not_isSeparable_of_abs_phase_lt_pi`, `physicalPhaseShift`, `physicalPhaseShift_neg`

## Formalization Notes

- Printed off-diagonal entries of $\widehat{V}_g$ between `\label{eq14}` and `\label{eq16}` in
  `arXiv:2401.14342v1`: the opposite-displacement diagonal entries are printed as $\delta V_g$
  (`printedGravPotentialMatrix`) rather than $V_g$ (`gravPotentialMatrix`), which yields
  opposite-displacement phase $\delta V_g \tau / \hbar$ instead of $\phi' = V_g \tau / \hbar$ in
  `\label{eq18}` (`printedGravPotentialMatrix_phase_ne`).
- Separability condition `\label{25}` in `arXiv:2401.14342v1`: the text states that non-zero
  phase shifts guarantee entanglement provided $\delta\phi \neq 2\pi n$ for a positive integer
  $n$, whereas `evolvedBipartiteState` is separable if and only if $\delta\phi = k\pi$ for some
  $k \in \mathbb{Z}$ (`isSeparable_evolvedBipartiteState_iff`), so odd integer multiples of
  $\pi$ (including $\delta\phi = -\pi$) also produce separable states
  (`exists_separable_of_ne_two_pi_nat`).
- Sign of $\delta\phi$ in `\label{eq23}` in `arXiv:2401.14342v1`: combining the negative
  quantum correction $\delta V_g < 0$ from `\label{eq9}` with `\label{eq20}` gives
  $\delta\phi < 0$ (`physicalPhaseShift`, `physicalPhaseShift_neg`), whereas `\label{eq23}`
  prints the opposite positive expression (`printedPhaseShift`,
  `printedPhaseShift_ne_physicalPhaseShift`).
-/

@[expose] public section

open scoped InnerProductSpace Matrix TensorProduct

namespace Papers.arxiv_2401_14342

section PositionalHilbertSpaces

/-- Single-particle positional qubit Hilbert space $\mathbb{C}^2$ spanned by the localized
right- and left-displacement states $|r^+\rangle$ and $|r^-\rangle$. -/
abbrev SingleParticleSpace : Type :=
  EuclideanSpace ℂ (Fin 2)

/-- Bipartite positional qubit Hilbert space $\ell^2(\mathrm{Fin}\,2 \times \mathrm{Fin}\,2,
\mathbb{C}) \cong \mathbb{C}^4$ spanned by $|r_1^a r_2^b\rangle$ for $a, b \in \{+, -\}$. -/
abbrev BipartiteSpace : Type :=
  EuclideanSpace ℂ (Fin 2 × Fin 2)

/-- The right-displaced single-particle positional basis ket $|r^+\rangle \in \mathbb{C}^2$,
represented as the first standard basis vector `EuclideanSpace.single 0 1`. -/
noncomputable def posKetPlus : SingleParticleSpace :=
  EuclideanSpace.single 0 1

/-- Definitional expansion of `posKetPlus`. -/
theorem posKetPlus_def : posKetPlus = EuclideanSpace.single 0 1 :=
  rfl

/-- Coordinate evaluation of the right-displaced positional ket $|r^+\rangle$. -/
@[simp, grind =]
theorem posKetPlus_apply (i : Fin 2) : posKetPlus.ofLp i = if i = 0 then 1 else 0 := by
  simp [posKetPlus_def]

/-- The left-displaced single-particle positional basis ket $|r^-\rangle \in \mathbb{C}^2$,
represented as the second standard basis vector `EuclideanSpace.single 1 1`. -/
noncomputable def posKetMinus : SingleParticleSpace :=
  EuclideanSpace.single 1 1

/-- Definitional expansion of `posKetMinus`. -/
theorem posKetMinus_def : posKetMinus = EuclideanSpace.single 1 1 :=
  rfl

/-- Coordinate evaluation of the left-displaced positional ket $|r^-\rangle$. -/
@[simp, grind =]
theorem posKetMinus_apply (i : Fin 2) : posKetMinus.ofLp i = if i = 1 then 1 else 0 := by
  simp [posKetMinus_def]

/-- Normalization of $|r^+\rangle$: $\langle r^+ \mid r^+ \rangle = 1$. -/
theorem inner_posKetPlus_self : ⟪posKetPlus, posKetPlus⟫_ℂ = 1 := by
  rw [posKetPlus_def, EuclideanSpace.inner_single_left]
  simp

/-- Normalization of $|r^-\rangle$: $\langle r^- \mid r^- \rangle = 1$. -/
theorem inner_posKetMinus_self : ⟪posKetMinus, posKetMinus⟫_ℂ = 1 := by
  rw [posKetMinus_def, EuclideanSpace.inner_single_left]
  simp

/-- Orthogonality of the positional basis states: $\langle r^+ \mid r^- \rangle = 0$. -/
theorem inner_posKetPlus_posKetMinus : ⟪posKetPlus, posKetMinus⟫_ℂ = 0 := by
  rw [posKetPlus_def, posKetMinus_def, EuclideanSpace.inner_single_left]
  simp

/-- The initial single-particle equal superposition state
$|\psi_i(0)\rangle = \frac{1}{\sqrt{2}}(|r_i^+\rangle + |r_i^-\rangle)$. -/
noncomputable def initialSingleState : SingleParticleSpace :=
  ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (posKetPlus + posKetMinus)

/-- Definitional expansion of `initialSingleState`. -/
theorem initialSingleState_def :
    initialSingleState = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (posKetPlus + posKetMinus) :=
  rfl

/-- Coordinate evaluation of `initialSingleState`: both amplitudes equal $1/\sqrt{2}$. -/
@[simp, grind =]
theorem initialSingleState_apply (i : Fin 2) :
    initialSingleState.ofLp i = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
  fin_cases i <;> simp [initialSingleState_def]

/-- The initial single-particle state $|\psi_i(0)\rangle$ has unit norm. -/
theorem isNormalizedState_initialSingleState :
    QuantumInformation.IsNormalizedState initialSingleState := by
  rw [QuantumInformation.isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ), PiLp.inner_apply,
    Fin.sum_univ_two, RCLike.inner_apply, RCLike.inner_apply]
  change initialSingleState.ofLp 0 * star (initialSingleState.ofLp 0) +
    initialSingleState.ofLp 1 * star (initialSingleState.ofLp 1) = 1
  rw [initialSingleState_apply 0, initialSingleState_apply 1]
  dsimp only
  rw [RCLike.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- Product ket $|\psi_1 \psi_2\rangle \in \mathrm{BipartiteSpace}$ formed from two single-particle
states $\psi_1, \psi_2 \in \mathrm{SingleParticleSpace}$, with coordinates
$(\psi_1 \otimes \psi_2)_{a,b} = (\psi_1)_a (\psi_2)_b$. -/
noncomputable def bipartiteKet (ψ₁ ψ₂ : SingleParticleSpace) : BipartiteSpace :=
  WithLp.toLp 2 (fun ab : Fin 2 × Fin 2 ↦ ψ₁.ofLp ab.1 * ψ₂.ofLp ab.2)

/-- Definitional expansion of `bipartiteKet`. -/
theorem bipartiteKet_def (ψ₁ ψ₂ : SingleParticleSpace) :
    bipartiteKet ψ₁ ψ₂ = WithLp.toLp 2 (fun ab : Fin 2 × Fin 2 ↦ ψ₁.ofLp ab.1 * ψ₂.ofLp ab.2) :=
  rfl

/-- Coordinate evaluation of a product ket `bipartiteKet ψ₁ ψ₂`. -/
@[simp, grind =]
theorem bipartiteKet_apply (ψ₁ ψ₂ : SingleParticleSpace) (ab : Fin 2 × Fin 2) :
    (bipartiteKet ψ₁ ψ₂).ofLp ab = ψ₁.ofLp ab.1 * ψ₂.ofLp ab.2 :=
  rfl

/-- Multiplicativity of the inner product on product kets:
$\langle u_1 v_1 \mid u_2 v_2 \rangle = \langle u_1 \mid u_2 \rangle \langle v_1 \mid v_2 \rangle$.
-/
theorem inner_bipartiteKet (u₁ u₂ v₁ v₂ : SingleParticleSpace) :
    ⟪bipartiteKet u₁ v₁, bipartiteKet u₂ v₂⟫_ℂ = ⟪u₁, u₂⟫_ℂ * ⟪v₁, v₂⟫_ℂ := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, RCLike.inner_apply, bipartiteKet_apply,
    map_mul]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- Multiplicativity of the Euclidean norm on product kets:
$\|\psi_1 \otimes \psi_2\| = \|\psi_1\| \|\psi_2\|$. -/
theorem norm_bipartiteKet (ψ₁ ψ₂ : SingleParticleSpace) :
    ‖bipartiteKet ψ₁ ψ₂‖ = ‖ψ₁‖ * ‖ψ₂‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hinner :
      RCLike.re ⟪bipartiteKet ψ₁ ψ₂, bipartiteKet ψ₁ ψ₂⟫_ℂ = ‖ψ₁‖ ^ 2 * ‖ψ₂‖ ^ 2 := by
    rw [inner_bipartiteKet, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), hinner, mul_pow]

/-- The product ket of two normalized single-particle states is a normalized bipartite state. -/
theorem isNormalizedState_bipartiteKet {ψ₁ ψ₂ : SingleParticleSpace}
    (h₁ : QuantumInformation.IsNormalizedState ψ₁)
    (h₂ : QuantumInformation.IsNormalizedState ψ₂) :
    QuantumInformation.IsNormalizedState (bipartiteKet ψ₁ ψ₂) := by
  rw [QuantumInformation.isNormalizedState_iff, norm_bipartiteKet, h₁.norm_eq_one, h₂.norm_eq_one,
    mul_one]

private lemma single_decomposition (ψ : SingleParticleSpace) :
    ∑ i : Fin 2, ψ.ofLp i • EuclideanSpace.single i (1 : ℂ) = ψ := by
  ext j
  fin_cases j <;> simp [Fin.sum_univ_two]

/-- Canonical $\mathbb{C}$-linear isomorphism identifying the algebraic tensor product
$\mathbb{C}^2 \otimes_{\mathbb{C}} \mathbb{C}^2$ with the bipartite positional space
$\ell^2(\mathrm{Fin}\,2 \times \mathrm{Fin}\,2, \mathbb{C})$. -/
noncomputable def bipartiteTensorEquiv :
    (SingleParticleSpace ⊗[ℂ] SingleParticleSpace) ≃ₗ[ℂ] BipartiteSpace :=
  let toLin : (SingleParticleSpace ⊗[ℂ] SingleParticleSpace) →ₗ[ℂ] BipartiteSpace :=
    TensorProduct.lift <|
      LinearMap.mk₂ ℂ bipartiteKet
        (fun ψ₁ φ₁ ψ₂ ↦ by ext ab; simp [add_mul])
        (fun c ψ₁ ψ₂ ↦ by ext ab; simp [mul_assoc])
        (fun ψ₁ ψ₂ φ₂ ↦ by ext ab; simp [mul_add])
        (fun c ψ₁ ψ₂ ↦ by ext ab; simp [mul_left_comm])
  let invLin : BipartiteSpace →ₗ[ℂ] (SingleParticleSpace ⊗[ℂ] SingleParticleSpace) :=
    { toFun := fun ψ ↦
        ∑ ab : Fin 2 × Fin 2,
          ψ.ofLp ab •
            (EuclideanSpace.single ab.1 (1 : ℂ) ⊗ₜ[ℂ] EuclideanSpace.single ab.2 (1 : ℂ))
      map_add' := fun ψ φ ↦ by
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c ψ ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, smul_smul, Finset.smul_sum, RingHom.id_apply] }
  { toLinearMap := toLin
    invFun := invLin
    left_inv := fun x ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul ψ₁ ψ₂ =>
        change invLin (toLin (ψ₁ ⊗ₜ[ℂ] ψ₂)) = ψ₁ ⊗ₜ[ℂ] ψ₂
        have hto : toLin (ψ₁ ⊗ₜ[ℂ] ψ₂) = bipartiteKet ψ₁ ψ₂ := rfl
        rw [hto]
        dsimp [invLin]
        rw [Fintype.sum_prod_type, Fin.sum_univ_two]
        simp only [Fin.sum_univ_two, Fin.isValue]
        have hterm : ∀ a b : Fin 2,
            (ψ₁.ofLp a * ψ₂.ofLp b) •
              (EuclideanSpace.single a (1 : ℂ) ⊗ₜ[ℂ] EuclideanSpace.single b (1 : ℂ)) =
            (ψ₁.ofLp a • EuclideanSpace.single a (1 : ℂ)) ⊗ₜ[ℂ]
              (ψ₂.ofLp b • EuclideanSpace.single b (1 : ℂ)) := by
          intro a b
          rw [mul_comm (ψ₁.ofLp a), mul_smul, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
        have hsum : ∀ ψ : SingleParticleSpace,
            ψ.ofLp 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
              ψ.ofLp 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℂ) = ψ := by
          intro ψ
          simpa [Fin.sum_univ_two] using single_decomposition ψ
        rw [hterm 0 0, hterm 0 1, hterm 1 0, hterm 1 1,
          ← TensorProduct.tmul_add, ← TensorProduct.tmul_add, ← TensorProduct.add_tmul,
          hsum ψ₁, hsum ψ₂]
      | add x y hx hy =>
        simp only [map_add, LinearMap.toFun_eq_coe] at hx hy ⊢
        rw [hx, hy]
    right_inv := fun ψ ↦ by
      change toLin (invLin ψ) = ψ
      dsimp [invLin, toLin]
      rw [map_sum]
      ext ab
      rcases ab with ⟨a, b⟩
      fin_cases a <;> fin_cases b <;>
        simp [Fintype.sum_prod_type, Fin.sum_univ_two] }

/-- On pure tensors $\psi_1 \otimes \psi_2$, `bipartiteTensorEquiv` evaluates to
`bipartiteKet ψ₁ ψ₂`. -/
@[simp]
theorem bipartiteTensorEquiv_tmul (ψ₁ ψ₂ : SingleParticleSpace) :
    bipartiteTensorEquiv (ψ₁ ⊗ₜ[ℂ] ψ₂) = bipartiteKet ψ₁ ψ₂ :=
  rfl

/-- The initial bipartite positional state
$|\psi_{12}(0)\rangle = |\psi_1(0)\rangle \otimes |\psi_2(0)\rangle$. -/
noncomputable def initialBipartiteState : BipartiteSpace :=
  bipartiteKet initialSingleState initialSingleState

/-- Definitional expansion of `initialBipartiteState`. -/
theorem initialBipartiteState_def :
    initialBipartiteState = bipartiteKet initialSingleState initialSingleState :=
  rfl

/-- Coordinate evaluation of `initialBipartiteState`: all four basis amplitudes equal $1/2$. -/
@[simp, grind =]
theorem initialBipartiteState_apply (ab : Fin 2 × Fin 2) :
    initialBipartiteState.ofLp ab = (1 / 2 : ℂ) := by
  rw [initialBipartiteState_def, bipartiteKet_apply, initialSingleState_apply,
    initialSingleState_apply]
  norm_num [← Complex.ofReal_mul, ← mul_inv]

/-- Identification of `initialBipartiteState` with the tensor product of the two initial
single-particle states via `bipartiteTensorEquiv`. -/
theorem initialBipartiteState_eq_tensor :
    initialBipartiteState = bipartiteTensorEquiv (initialSingleState ⊗ₜ[ℂ] initialSingleState) :=
  (bipartiteTensorEquiv_tmul initialSingleState initialSingleState).symm

/-- Computational-basis expansion of the initial bipartite state:
$|\psi_{12}(0)\rangle = \frac{1}{2}(|r_1^+ r_2^+\rangle + |r_1^+ r_2^-\rangle +
|r_1^- r_2^+\rangle + |r_1^- r_2^-\rangle)$. -/
theorem initialBipartiteState_eq_basis_sum :
    initialBipartiteState =
      (1 / 2 : ℂ) •
        (EuclideanSpace.single (0, 0) 1 + EuclideanSpace.single (0, 1) 1 +
          EuclideanSpace.single (1, 0) 1 + EuclideanSpace.single (1, 1) 1) := by
  ext ab
  rcases ab with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp

/-- The initial bipartite state $|\psi_{12}(0)\rangle$ has unit norm. -/
theorem isNormalizedState_initialBipartiteState :
    QuantumInformation.IsNormalizedState initialBipartiteState :=
  isNormalizedState_bipartiteKet isNormalizedState_initialSingleState
    isNormalizedState_initialSingleState

end PositionalHilbertSpaces

section GravitationalEvolution

/-- Diagonal gravitational interaction potential matrix $\widehat{V}_g$ in the computational
basis $\{|r_1^+ r_2^+\rangle, |r_1^+ r_2^-\rangle, |r_1^- r_2^+\rangle, |r_1^- r_2^-\rangle\}$,
taking value $V_g - \delta V_g$ on same-direction displacements ($a = b$) and $V_g$ on
opposite-direction displacements ($a \neq b$). -/
noncomputable def gravPotentialMatrix (V_g δV_g : ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.diagonal fun ab : Fin 2 × Fin 2 ↦
    if ab.1 = ab.2 then ((V_g - δV_g : ℝ) : ℂ) else (V_g : ℂ)

/-- Definitional expansion of `gravPotentialMatrix`. -/
theorem gravPotentialMatrix_def (V_g δV_g : ℝ) :
    gravPotentialMatrix V_g δV_g =
      Matrix.diagonal fun ab : Fin 2 × Fin 2 ↦
        if ab.1 = ab.2 then ((V_g - δV_g : ℝ) : ℂ) else (V_g : ℂ) :=
  rfl

/-- Entrywise evaluation of `gravPotentialMatrix`. -/
@[simp, grind =]
theorem gravPotentialMatrix_apply (V_g δV_g : ℝ) (ab cd : Fin 2 × Fin 2) :
    gravPotentialMatrix V_g δV_g ab cd =
      if ab = cd then
        (if ab.1 = ab.2 then ((V_g - δV_g : ℝ) : ℂ) else (V_g : ℂ))
      else 0 := by
  rw [gravPotentialMatrix_def, Matrix.diagonal_apply]

/-- The gravitational potential matrix $\widehat{V}_g$ is Hermitian for all real parameters
$V_g, \delta V_g \in \mathbb{R}$. -/
theorem isHermitian_gravPotentialMatrix (V_g δV_g : ℝ) :
    (gravPotentialMatrix V_g δV_g).IsHermitian := by
  rw [gravPotentialMatrix_def, Matrix.isHermitian_diagonal_iff]
  intro ab
  split_ifs <;> simp [IsSelfAdjoint]

/-- Literal printed matrix for $\widehat{V}_g$ in the source paper, which places $\delta V_g$ on
the opposite-displacement diagonal entries $|r_1^+ r_2^-\rangle$ and $|r_1^- r_2^+\rangle$
instead of $V_g$. -/
noncomputable def printedGravPotentialMatrix (V_g δV_g : ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.diagonal fun ab : Fin 2 × Fin 2 ↦
    if ab.1 = ab.2 then ((V_g - δV_g : ℝ) : ℂ) else (δV_g : ℂ)

/-- Definitional expansion of `printedGravPotentialMatrix`. -/
theorem printedGravPotentialMatrix_def (V_g δV_g : ℝ) :
    printedGravPotentialMatrix V_g δV_g =
      Matrix.diagonal fun ab : Fin 2 × Fin 2 ↦
        if ab.1 = ab.2 then ((V_g - δV_g : ℝ) : ℂ) else (δV_g : ℂ) :=
  rfl

/-- Unitary time-evolution matrix $U(\tau) = \exp(-i (\tau / \hbar) \widehat{V}_g)$ generated by
`gravPotentialMatrix V_g δV_g`. -/
noncomputable def gravTimeEvolutionMatrix (V_g δV_g ℏ τ : ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  NormedSpace.exp ((-Complex.I * ((τ / ℏ : ℝ) : ℂ)) • gravPotentialMatrix V_g δV_g)

/-- Definitional expansion of `gravTimeEvolutionMatrix`. -/
theorem gravTimeEvolutionMatrix_def (V_g δV_g ℏ τ : ℝ) :
    gravTimeEvolutionMatrix V_g δV_g ℏ τ =
      NormedSpace.exp ((-Complex.I * ((τ / ℏ : ℝ) : ℂ)) • gravPotentialMatrix V_g δV_g) :=
  rfl

/-- Accumulated quantum phase $\phi = \frac{(V_g - \delta V_g)\tau}{\hbar}$ on the same-direction
displacement branches $|r_1^+ r_2^+\rangle$ and $|r_1^- r_2^-\rangle$. -/
noncomputable def sameDirPhase (V_g δV_g ℏ τ : ℝ) : ℝ :=
  (V_g - δV_g) * τ / ℏ

/-- Definitional expansion of `sameDirPhase`. -/
theorem sameDirPhase_def (V_g δV_g ℏ τ : ℝ) :
    sameDirPhase V_g δV_g ℏ τ = (V_g - δV_g) * τ / ℏ :=
  rfl

/-- Accumulated quantum phase $\phi' = \frac{V_g \tau}{\hbar}$ on the opposite-direction
displacement branches $|r_1^+ r_2^-\rangle$ and $|r_1^- r_2^+\rangle$. -/
noncomputable def oppDirPhase (V_g ℏ τ : ℝ) : ℝ :=
  V_g * τ / ℏ

/-- Definitional expansion of `oppDirPhase`. -/
theorem oppDirPhase_def (V_g ℏ τ : ℝ) : oppDirPhase V_g ℏ τ = V_g * τ / ℏ :=
  rfl

/-- Relative gravitationally induced phase shift $\delta\phi = \frac{\delta V_g \tau}{\hbar}$. -/
noncomputable def inducedPhaseShift (δV_g ℏ τ : ℝ) : ℝ :=
  δV_g * τ / ℏ

/-- Definitional expansion of `inducedPhaseShift`. -/
theorem inducedPhaseShift_def (δV_g ℏ τ : ℝ) : inducedPhaseShift δV_g ℏ τ = δV_g * τ / ℏ :=
  rfl

/-- Exact phase-difference identity $\phi' - \phi = \delta\phi$. -/
theorem oppDirPhase_sub_sameDirPhase (V_g δV_g ℏ τ : ℝ) :
    oppDirPhase V_g ℏ τ - sameDirPhase V_g δV_g ℏ τ = inducedPhaseShift δV_g ℏ τ := by
  rw [oppDirPhase_def, sameDirPhase_def, inducedPhaseShift_def]
  ring

/-- Explicit diagonal form of the gravitational time-evolution matrix $U(\tau)$. -/
theorem gravTimeEvolutionMatrix_eq_diagonal (V_g δV_g ℏ τ : ℝ) :
    gravTimeEvolutionMatrix V_g δV_g ℏ τ =
      Matrix.diagonal fun ab : Fin 2 × Fin 2 ↦
        if ab.1 = ab.2 then
          Complex.exp (-Complex.I * (sameDirPhase V_g δV_g ℏ τ : ℂ))
        else
          Complex.exp (-Complex.I * (oppDirPhase V_g ℏ τ : ℂ)) := by
  rw [gravTimeEvolutionMatrix_def, gravPotentialMatrix_def, ← Matrix.diagonal_smul,
    Matrix.exp_diagonal]
  congr 1
  ext ab
  rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
  simp only [Pi.smul_apply, smul_eq_mul, sameDirPhase_def, oppDirPhase_def]
  split_ifs <;>
  · congr 1
    push_cast
    ring

/-- The gravitational time-evolution matrix $U(\tau)$ is unitary for all real parameters
$V_g, \delta V_g, \hbar, \tau \in \mathbb{R}$. -/
theorem gravTimeEvolutionMatrix_mem_unitaryGroup (V_g δV_g ℏ τ : ℝ) :
    gravTimeEvolutionMatrix V_g δV_g ℏ τ ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', gravTimeEvolutionMatrix_eq_diagonal,
    Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  have hdiag : (fun ab : Fin 2 × Fin 2 ↦
      star (if ab.1 = ab.2 then Complex.exp (-Complex.I * (sameDirPhase V_g δV_g ℏ τ : ℂ))
        else Complex.exp (-Complex.I * (oppDirPhase V_g ℏ τ : ℂ))) *
      (if ab.1 = ab.2 then Complex.exp (-Complex.I * (sameDirPhase V_g δV_g ℏ τ : ℂ))
        else Complex.exp (-Complex.I * (oppDirPhase V_g ℏ τ : ℂ)))) = fun _ ↦ 1 := by
    ext ab
    split_ifs <;>
    · simp only [RCLike.star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
        Complex.conj_ofReal, ← Complex.exp_add]
      ring_nf
      simp
  rw [← Matrix.diagonal_one]
  exact congrArg Matrix.diagonal hdiag

/-- Time-evolved bipartite positional state $|\psi_{12}(\tau)\rangle = U(\tau)|\psi_{12}(0)\rangle$
after interaction duration $\tau$. -/
noncomputable def evolvedBipartiteState (V_g δV_g ℏ τ : ℝ) : BipartiteSpace :=
  (gravTimeEvolutionMatrix V_g δV_g ℏ τ).toEuclideanLin initialBipartiteState

/-- Definitional expansion of `evolvedBipartiteState`. -/
theorem evolvedBipartiteState_def (V_g δV_g ℏ τ : ℝ) :
    evolvedBipartiteState V_g δV_g ℏ τ =
      (gravTimeEvolutionMatrix V_g δV_g ℏ τ).toEuclideanLin initialBipartiteState :=
  rfl

/-- Coordinate evaluation of the time-evolved bipartite state $|\psi_{12}(\tau)\rangle$. -/
@[simp, grind =]
theorem evolvedBipartiteState_apply (V_g δV_g ℏ τ : ℝ) (ab : Fin 2 × Fin 2) :
    (evolvedBipartiteState V_g δV_g ℏ τ).ofLp ab =
      if ab.1 = ab.2 then
        (1 / 2 : ℂ) * Complex.exp (-Complex.I * (sameDirPhase V_g δV_g ℏ τ : ℂ))
      else
        (1 / 2 : ℂ) * Complex.exp (-Complex.I * (oppDirPhase V_g ℏ τ : ℂ)) := by
  rw [evolvedBipartiteState_def, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
    gravTimeEvolutionMatrix_eq_diagonal, Matrix.mulVec_diagonal, initialBipartiteState_apply]
  split_ifs <;> ring

private lemma hasDerivAt_phaseExp (a ℏ τ : ℝ) (hℏ : ℏ ≠ 0) :
    HasDerivAt
      (fun t : ℝ ↦ (1 / 2 : ℂ) * Complex.exp (-Complex.I * ((a * t / ℏ : ℝ) : ℂ)))
      ((-Complex.I * (ℏ⁻¹ : ℂ)) *
        ((a : ℂ) * ((1 / 2 : ℂ) * Complex.exp (-Complex.I * ((a * τ / ℏ : ℝ) : ℂ)))))
      τ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ ((a / ℏ : ℝ) : ℂ) * (t : ℂ))
      (((a / ℏ : ℝ) : ℂ) * (1 : ℂ)) τ :=
    Complex.ofRealCLM.hasFDerivAt.hasDerivAt.const_mul _
  have h2 : HasDerivAt (fun t : ℝ ↦ -Complex.I * (((a / ℏ : ℝ) : ℂ) * (t : ℂ)))
      (-Complex.I * (((a / ℏ : ℝ) : ℂ) * (1 : ℂ))) τ :=
    h1.const_mul _
  have heq : (fun t : ℝ ↦ -Complex.I * ((a * t / ℏ : ℝ) : ℂ)) =
      (fun t : ℝ ↦ -Complex.I * (((a / ℏ : ℝ) : ℂ) * (t : ℂ))) := by
    ext t
    push_cast
    ring
  have hlin : HasDerivAt (fun t : ℝ ↦ -Complex.I * ((a * t / ℏ : ℝ) : ℂ))
      (-Complex.I * (((a / ℏ : ℝ) : ℂ) * (1 : ℂ))) τ := by
    rw [heq]
    exact h2
  have hexp := hlin.cexp.const_mul (1 / 2 : ℂ)
  refine hexp.congr_deriv ?_
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  push_cast
  field_simp

/-- Time derivative of `evolvedBipartiteState` with respect to $\tau$:
$\frac{d}{d\tau}|\psi_{12}(\tau)\rangle = -\frac{i}{\hbar}\widehat{V}_g|\psi_{12}(\tau)\rangle$.
-/
theorem hasDerivAt_evolvedBipartiteState (V_g δV_g ℏ τ : ℝ) (hℏ : ℏ ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ evolvedBipartiteState V_g δV_g ℏ t)
      ((-Complex.I * (ℏ⁻¹ : ℂ)) •
        (gravPotentialMatrix V_g δV_g).toEuclideanLin (evolvedBipartiteState V_g δV_g ℏ τ))
      τ := by
  have hpi : HasFDerivAt
      (fun t : ℝ ↦ fun ab : Fin 2 × Fin 2 ↦ (evolvedBipartiteState V_g δV_g ℏ t).ofLp ab)
      (ContinuousLinearMap.pi fun ab : Fin 2 × Fin 2 ↦
        ContinuousLinearMap.toSpanSingleton ℝ
          (((-Complex.I * (ℏ⁻¹ : ℂ)) •
            (gravPotentialMatrix V_g δV_g).toEuclideanLin
              (evolvedBipartiteState V_g δV_g ℏ τ)).ofLp ab))
      τ := by
    rw [hasFDerivAt_pi]
    intro ab
    rw [← hasDerivAt_iff_hasFDerivAt]
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
      gravPotentialMatrix_def, Matrix.mulVec_diagonal]
    by_cases hab : ab.1 = ab.2
    · simp only [hab, ↓reduceIte]
      have hd := hasDerivAt_phaseExp (V_g - δV_g) ℏ τ hℏ
      simpa only [evolvedBipartiteState_apply, hab, ↓reduceIte, sameDirPhase_def] using hd
    · simp only [hab, ↓reduceIte]
      have hd := hasDerivAt_phaseExp V_g ℏ τ hℏ
      simpa only [evolvedBipartiteState_apply, hab, ↓reduceIte, oppDirPhase_def] using hd
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 × Fin 2 ↦ ℂ)).symm.toContinuousLinearMap
  have hfderiv := (e.hasFDerivAt.comp τ hpi).hasDerivAt
  refine hfderiv.congr_deriv ?_
  ext ab
  simp [e]

/-- Schrödinger equation for the bipartite positional state under the gravitational potential:
$i\hbar\,\partial_\tau|\psi_{12}(\tau)\rangle = \widehat{V}_g|\psi_{12}(\tau)\rangle$. -/
theorem schrodinger_eq_evolvedBipartiteState (V_g δV_g ℏ τ : ℝ) (hℏ : ℏ ≠ 0) :
    (Complex.I * (ℏ : ℂ)) •
        deriv (fun t : ℝ ↦ evolvedBipartiteState V_g δV_g ℏ t) τ =
      (gravPotentialMatrix V_g δV_g).toEuclideanLin (evolvedBipartiteState V_g δV_g ℏ τ) := by
  rw [(hasDerivAt_evolvedBipartiteState V_g δV_g ℏ τ hℏ).deriv, smul_smul]
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  have hcoeff : (Complex.I * (ℏ : ℂ)) * (-Complex.I * (ℏ⁻¹ : ℂ)) = 1 := by
    calc
      (Complex.I * (ℏ : ℂ)) * (-Complex.I * (ℏ⁻¹ : ℂ))
          = -(Complex.I * Complex.I) * ((ℏ : ℂ) * (ℏ : ℂ)⁻¹) := by ring
      _ = -(-1) * 1 := by rw [Complex.I_mul_I, mul_inv_cancel₀ hℏC]
      _ = 1 := by norm_num
  rw [hcoeff, one_smul]

/-- Expansion of the evolved bipartite state in the positional basis:
$|\psi_{12}(\tau)\rangle = \frac{1}{2}(e^{-i\phi}|r_1^+ r_2^+\rangle +
e^{-i\phi'}|r_1^+ r_2^-\rangle + e^{-i\phi'}|r_1^- r_2^+\rangle +
e^{-i\phi}|r_1^- r_2^-\rangle)$. -/
theorem evolvedBipartiteState_eq_phases (V_g δV_g ℏ τ : ℝ) :
    evolvedBipartiteState V_g δV_g ℏ τ =
      (1 / 2 : ℂ) •
        (Complex.exp (-Complex.I * (sameDirPhase V_g δV_g ℏ τ : ℂ)) •
            EuclideanSpace.single (0, 0) 1 +
          Complex.exp (-Complex.I * (oppDirPhase V_g ℏ τ : ℂ)) •
            EuclideanSpace.single (0, 1) 1 +
          Complex.exp (-Complex.I * (oppDirPhase V_g ℏ τ : ℂ)) •
            EuclideanSpace.single (1, 0) 1 +
          Complex.exp (-Complex.I * (sameDirPhase V_g δV_g ℏ τ : ℂ)) •
            EuclideanSpace.single (1, 1) 1) := by
  ext ab
  rcases ab with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp

/-- Factored form of the evolved bipartite state exhibiting the relative induced phase $\delta\phi$:
$|\psi_{12}(\tau)\rangle = \frac{e^{-i\phi}}{2}\bigl[(|r_1^+ r_2^+\rangle + |r_1^- r_2^-\rangle)
+ e^{-i\delta\phi}(|r_1^+ r_2^-\rangle + |r_1^- r_2^+\rangle)\bigr]$. -/
theorem evolvedBipartiteState_eq_factored (V_g δV_g ℏ τ : ℝ) :
    evolvedBipartiteState V_g δV_g ℏ τ =
      ((1 / 2 : ℂ) * Complex.exp (-Complex.I * (sameDirPhase V_g δV_g ℏ τ : ℂ))) •
        ((EuclideanSpace.single (0, 0) 1 + EuclideanSpace.single (1, 1) 1) +
          Complex.exp (-Complex.I * (inducedPhaseShift δV_g ℏ τ : ℂ)) •
            (EuclideanSpace.single (0, 1) 1 + EuclideanSpace.single (1, 0) 1)) := by
  have hphase :
      Complex.exp (-(Complex.I * (sameDirPhase V_g δV_g ℏ τ : ℂ))) *
          Complex.exp (-(Complex.I * (inducedPhaseShift δV_g ℏ τ : ℂ))) =
        Complex.exp (-(Complex.I * (oppDirPhase V_g ℏ τ : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    calc
      -(Complex.I * (sameDirPhase V_g δV_g ℏ τ : ℂ)) +
          -(Complex.I * (inducedPhaseShift δV_g ℏ τ : ℂ))
          = -Complex.I *
              ((sameDirPhase V_g δV_g ℏ τ : ℂ) + (inducedPhaseShift δV_g ℏ τ : ℂ)) := by
            ring
      _ = -(Complex.I * (oppDirPhase V_g ℏ τ : ℂ)) := by
            rw [← Complex.ofReal_add, ← oppDirPhase_sub_sameDirPhase, add_sub_cancel]
            ring
  ext ab
  rcases ab with ⟨a, b⟩
  fin_cases a <;> fin_cases b
  · simp
  · simp [mul_assoc, hphase]
  · simp [mul_assoc, hphase]
  · simp

/-- The evolved bipartite state $|\psi_{12}(\tau)\rangle$ remains normalized at all times
$\tau \in \mathbb{R}$. -/
theorem isNormalizedState_evolvedBipartiteState (V_g δV_g ℏ τ : ℝ) :
    QuantumInformation.IsNormalizedState (evolvedBipartiteState V_g δV_g ℏ τ) := by
  have hnorm : ∀ θ : ℝ, ‖Complex.exp (-(Complex.I * (θ : ℂ)))‖ = 1 := by
    intro θ
    rw [Complex.norm_exp]
    simp
  rw [QuantumInformation.isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ), PiLp.inner_apply,
    Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, hnorm]
  norm_num

/-- Counterexample showing that the literal printed potential matrix `printedGravPotentialMatrix`
does not reproduce the opposite-displacement phase factor $\exp(-i V_g \tau / \hbar)$ at
$V_g = -1$, $\delta V_g = -1/4$, $\hbar = 1$, $\tau = 1$. -/
theorem printedGravPotentialMatrix_phase_ne :
    NormedSpace.exp
        ((-Complex.I * (((1 : ℝ) / (1 : ℝ) : ℝ) : ℂ)) •
          printedGravPotentialMatrix (-1) (-1 / 4))
        (0, 1) (0, 1) ≠
      Complex.exp (-Complex.I * (oppDirPhase (-1) 1 1 : ℂ)) := by
  rw [printedGravPotentialMatrix_def, ← Matrix.diagonal_smul, Matrix.exp_diagonal,
    Matrix.diagonal_apply_eq, Pi.coe_exp, Complex.exp_eq_exp_ℂ]
  intro heq
  simp only [Pi.smul_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte, oppDirPhase_def,
    ← Complex.exp_eq_exp_ℂ] at heq
  rw [Complex.exp_eq_exp_iff_exists_int] at heq
  rcases heq with ⟨k, hk⟩
  have h1 : Complex.I * (1 / 4 : ℂ) = Complex.I * 1 + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    convert hk using 1 <;> push_cast <;> ring
  have h2 : ((1 / 4 : ℝ) : ℂ) = ((1 + 2 * (k : ℝ) * Real.pi : ℝ) : ℂ) := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    convert h1 using 1 <;> push_cast <;> ring
  have h3 : (1 / 4 : ℝ) = 1 + 2 * (k : ℝ) * Real.pi := Complex.ofReal_inj.mp h2
  have hpi : 3 < Real.pi := Real.pi_gt_three
  rcases lt_trichotomy k 0 with hkneg | rfl | hkpos
  · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hkneg
    nlinarith
  · norm_num at h3
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
    nlinarith

end GravitationalEvolution

section SeparabilityAndPhaseSign

/-- A bipartite state $\psi \in \mathrm{BipartiteSpace}$ is separable if it factors as a product
ket $|\psi_1 \psi_2\rangle$ of two single-particle states. -/
def IsSeparableBipartiteState (ψ : BipartiteSpace) : Prop :=
  ∃ ψ₁ ψ₂ : SingleParticleSpace, ψ = bipartiteKet ψ₁ ψ₂

/-- Definitional unfolding of `IsSeparableBipartiteState`. -/
theorem isSeparableBipartiteState_def (ψ : BipartiteSpace) :
    IsSeparableBipartiteState ψ ↔ ∃ ψ₁ ψ₂ : SingleParticleSpace, ψ = bipartiteKet ψ₁ ψ₂ :=
  Iff.rfl

/-- Simp characterization of `IsSeparableBipartiteState`. -/
@[simp, grind =]
theorem isSeparableBipartiteState_iff (ψ : BipartiteSpace) :
    IsSeparableBipartiteState ψ ↔ ∃ ψ₁ ψ₂ : SingleParticleSpace, ψ = bipartiteKet ψ₁ ψ₂ :=
  Iff.rfl

/-- Tensor-product characterization of `IsSeparableBipartiteState`: $\psi$ is separable if and
only if it is the image of a pure tensor $\psi_1 \otimes \psi_2$ under `bipartiteTensorEquiv`. -/
theorem isSeparableBipartiteState_iff_tensor (ψ : BipartiteSpace) :
    IsSeparableBipartiteState ψ ↔
      ∃ ψ₁ ψ₂ : SingleParticleSpace, bipartiteTensorEquiv (ψ₁ ⊗ₜ[ℂ] ψ₂) = ψ := by
  rw [isSeparableBipartiteState_iff]
  simp [eq_comm]

/-- $2 \times 2$ amplitude-matrix determinant characterization of bipartite separability:
$\psi$ is separable if and only if $\psi_{00}\psi_{11} - \psi_{01}\psi_{10} = 0$. -/
theorem isSeparableBipartiteState_iff_det_eq_zero (ψ : BipartiteSpace) :
    IsSeparableBipartiteState ψ ↔
      ψ.ofLp (0, 0) * ψ.ofLp (1, 1) - ψ.ofLp (0, 1) * ψ.ofLp (1, 0) = 0 := by
  rw [isSeparableBipartiteState_iff]
  constructor
  · rintro ⟨ψ₁, ψ₂, rfl⟩
    simp only [bipartiteKet_apply]
    ring
  · intro hdet
    have hmul : ψ.ofLp (0, 0) * ψ.ofLp (1, 1) = ψ.ofLp (0, 1) * ψ.ofLp (1, 0) :=
      sub_eq_zero.mp hdet
    by_cases h00 : ψ.ofLp (0, 0) = 0
    · rw [h00, zero_mul] at hmul
      rcases mul_eq_zero.mp hmul.symm with h01 | h10
      · refine ⟨WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![ψ.ofLp (1, 0), ψ.ofLp (1, 1)], ?_⟩
        ext ab
        rcases ab with ⟨a, b⟩
        fin_cases a <;> fin_cases b <;> simp [h00, h01]
      · refine ⟨WithLp.toLp 2 ![ψ.ofLp (0, 1), ψ.ofLp (1, 1)], WithLp.toLp 2 ![0, 1], ?_⟩
        ext ab
        rcases ab with ⟨a, b⟩
        fin_cases a <;> fin_cases b <;> simp [h00, h10]
    · refine ⟨WithLp.toLp 2 ![1, ψ.ofLp (1, 0) / ψ.ofLp (0, 0)],
        WithLp.toLp 2 ![ψ.ofLp (0, 0), ψ.ofLp (0, 1)], ?_⟩
      ext ab
      rcases ab with ⟨a, b⟩
      fin_cases a <;> fin_cases b
      · simp
      · simp
      · simp [div_mul_cancel₀ _ h00]
      · simp only [bipartiteKet_apply]
        change ψ.ofLp (1, 1) = (ψ.ofLp (1, 0) / ψ.ofLp (0, 0)) * ψ.ofLp (0, 1)
        rw [div_mul_eq_mul_div, mul_comm (ψ.ofLp (1, 0)), ← hmul, mul_div_cancel_left₀ _ h00]

/-- Exact separability characterization for the gravitationally evolved state:
$|\psi_{12}(\tau)\rangle$ is separable if and only if $\delta\phi \in \pi\mathbb{Z}$. -/
theorem isSeparable_evolvedBipartiteState_iff (V_g δV_g ℏ τ : ℝ) :
    IsSeparableBipartiteState (evolvedBipartiteState V_g δV_g ℏ τ) ↔
      ∃ k : ℤ, inducedPhaseShift δV_g ℏ τ = k * Real.pi := by
  rw [isSeparableBipartiteState_iff_det_eq_zero]
  simp only [evolvedBipartiteState_apply, ↓reduceIte, Fin.reduceEq]
  set z₁ : ℂ := Complex.exp (-Complex.I * (sameDirPhase V_g δV_g ℏ τ : ℂ))
  set z₂ : ℂ := Complex.exp (-Complex.I * (oppDirPhase V_g ℏ τ : ℂ))
  have hfactor :
      ((1 / 2 : ℂ) * z₁) * ((1 / 2 : ℂ) * z₁) - ((1 / 2 : ℂ) * z₂) * ((1 / 2 : ℂ) * z₂) =
        (1 / 4 : ℂ) * (z₁ ^ 2 - z₂ ^ 2) := by
    ring
  rw [hfactor, mul_eq_zero, or_iff_right (by norm_num), sub_eq_zero]
  have hsq : z₁ ^ 2 = z₂ ^ 2 ↔
      Complex.exp (2 * (-Complex.I * (sameDirPhase V_g δV_g ℏ τ : ℂ))) =
        Complex.exp (2 * (-Complex.I * (oppDirPhase V_g ℏ τ : ℂ))) := by
    simp only [z₁, z₂, sq, ← Complex.exp_add, two_mul]
  rw [hsq, Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun k ↦ ?_
  have hiff1 :
      2 * (-Complex.I * (sameDirPhase V_g δV_g ℏ τ : ℂ)) =
          2 * (-Complex.I * (oppDirPhase V_g ℏ τ : ℂ)) +
            (k : ℂ) * (2 * Real.pi * Complex.I) ↔
        (2 * Complex.I) * ((oppDirPhase V_g ℏ τ - sameDirPhase V_g δV_g ℏ τ : ℝ) : ℂ) =
          (2 * Complex.I) * (((k : ℝ) * Real.pi : ℝ) : ℂ) := by
    push_cast
    constructor <;> intro h <;> linear_combination h
  rw [hiff1, mul_right_inj' (mul_ne_zero two_ne_zero Complex.I_ne_zero),
    Complex.ofReal_inj, oppDirPhase_sub_sameDirPhase]

/-- Exact entanglement characterization for the gravitationally evolved state:
$|\psi_{12}(\tau)\rangle$ is non-separable (entangled) if and only if
$\delta\phi \notin \pi\mathbb{Z}$. -/
theorem not_isSeparable_evolvedBipartiteState_iff (V_g δV_g ℏ τ : ℝ) :
    ¬ IsSeparableBipartiteState (evolvedBipartiteState V_g δV_g ℏ τ) ↔
      ∀ k : ℤ, inducedPhaseShift δV_g ℏ τ ≠ k * Real.pi := by
  rw [isSeparable_evolvedBipartiteState_iff, not_exists]

/-- Any non-zero induced phase shift strictly below $\pi$ in magnitude guarantees entanglement of
$|\psi_{12}(\tau)\rangle$. -/
theorem not_isSeparable_of_abs_phase_lt_pi {V_g δV_g ℏ τ : ℝ}
    (hpos : 0 < |inducedPhaseShift δV_g ℏ τ|) (hlt : |inducedPhaseShift δV_g ℏ τ| < Real.pi) :
    ¬ IsSeparableBipartiteState (evolvedBipartiteState V_g δV_g ℏ τ) := by
  rw [not_isSeparable_evolvedBipartiteState_iff]
  intro k hk
  rw [hk, abs_mul, abs_of_pos Real.pi_pos] at hpos hlt
  rcases eq_or_ne k 0 with rfl | hk0
  · simp at hpos
  · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      exact_mod_cast Int.one_le_abs hk0
    nlinarith [Real.pi_pos]

/-- Physical gravitationally induced phase shift $\delta\phi = \delta V_g \tau / \hbar$ derived
from the harmonic-oscillator quantum correction $\delta V_g < 0$. -/
noncomputable def physicalPhaseShift (G m₁ m₂ d ω₁ ω₂ τ : ℝ) : ℝ :=
  -(G * m₁ * m₂ * τ / d ^ 3) *
    (1 / (m₁ * ω₁) + 1 / (m₂ * ω₂) + 2 / Real.sqrt (m₁ * m₂ * ω₁ * ω₂))

/-- Definitional expansion of `physicalPhaseShift`. -/
theorem physicalPhaseShift_def (G m₁ m₂ d ω₁ ω₂ τ : ℝ) :
    physicalPhaseShift G m₁ m₂ d ω₁ ω₂ τ =
      -(G * m₁ * m₂ * τ / d ^ 3) *
        (1 / (m₁ * ω₁) + 1 / (m₂ * ω₂) + 2 / Real.sqrt (m₁ * m₂ * ω₁ * ω₂)) :=
  rfl

/-- Printed expression for $\delta\phi$ in the source paper, which drops the minus sign. -/
noncomputable def printedPhaseShift (G m₁ m₂ d ω₁ ω₂ τ : ℝ) : ℝ :=
  (G * m₁ * m₂ * τ / d ^ 3) *
    (1 / (m₁ * ω₁) + 1 / (m₂ * ω₂) + 2 / Real.sqrt (m₁ * m₂ * ω₁ * ω₂))

/-- Definitional expansion of `printedPhaseShift`. -/
theorem printedPhaseShift_def (G m₁ m₂ d ω₁ ω₂ τ : ℝ) :
    printedPhaseShift G m₁ m₂ d ω₁ ω₂ τ =
      (G * m₁ * m₂ * τ / d ^ 3) *
        (1 / (m₁ * ω₁) + 1 / (m₂ * ω₂) + 2 / Real.sqrt (m₁ * m₂ * ω₁ * ω₂)) :=
  rfl

/-- For positive physical parameters $G, m_1, m_2, d, \omega_1, \omega_2, \tau > 0$, the physical
induced phase shift `physicalPhaseShift` is strictly negative. -/
theorem physicalPhaseShift_neg {G m₁ m₂ d ω₁ ω₂ τ : ℝ}
    (hG : 0 < G) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hd : 0 < d)
    (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (hτ : 0 < τ) :
    physicalPhaseShift G m₁ m₂ d ω₁ ω₂ τ < 0 := by
  rw [physicalPhaseShift_def]
  have h1 : 0 < G * m₁ * m₂ * τ / d ^ 3 := by positivity
  have h2 : 0 < 1 / (m₁ * ω₁) + 1 / (m₂ * ω₂) + 2 / Real.sqrt (m₁ * m₂ * ω₁ * ω₂) := by
    positivity
  nlinarith

/-- For all positive physical parameters, the printed phase shift `printedPhaseShift` differs from
the physical phase shift `physicalPhaseShift`. -/
theorem printedPhaseShift_ne_physicalPhaseShift {G m₁ m₂ d ω₁ ω₂ τ : ℝ}
    (hG : 0 < G) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hd : 0 < d)
    (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (hτ : 0 < τ) :
    printedPhaseShift G m₁ m₂ d ω₁ ω₂ τ ≠ physicalPhaseShift G m₁ m₂ d ω₁ ω₂ τ := by
  have hneg := physicalPhaseShift_neg hG hm₁ hm₂ hd hω₁ hω₂ hτ
  have hsum : printedPhaseShift G m₁ m₂ d ω₁ ω₂ τ + physicalPhaseShift G m₁ m₂ d ω₁ ω₂ τ = 0 := by
    rw [printedPhaseShift_def, physicalPhaseShift_def]
    ring
  linarith

/-- Counterexample showing that the condition $\delta\phi \neq 2\pi n$ ($n \in \mathbb{N}_{>0}$) is
not sufficient for entanglement: for $V_g = -1$, $\delta V_g = -\pi$, $\hbar = 1$, $\tau = 1$,
every positive integer $n$ satisfies $\delta\phi \neq 2\pi n$, yet $|\psi_{12}(\tau)\rangle$ is
separable. -/
theorem exists_separable_of_ne_two_pi_nat :
    ∃ V_g δV_g ℏ τ : ℝ,
      ℏ ≠ 0 ∧
      (∀ n : ℕ, 0 < n → inducedPhaseShift δV_g ℏ τ ≠ 2 * (n : ℝ) * Real.pi) ∧
      IsSeparableBipartiteState (evolvedBipartiteState V_g δV_g ℏ τ) := by
  refine ⟨-1, -Real.pi, 1, 1, one_ne_zero, ?_, ?_⟩
  · intro n hn
    rw [inducedPhaseShift_def]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  · rw [isSeparable_evolvedBipartiteState_iff]
    refine ⟨-1, ?_⟩
    rw [inducedPhaseShift_def]
    ring

end SeparabilityAndPhaseSign

end Papers.arxiv_2401_14342
