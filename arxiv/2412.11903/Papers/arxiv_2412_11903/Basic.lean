module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Vankov Iliev, "On the Protection
   Against Noise for Measurement-Based Quantum Computation", arXiv:2412.11903 (v1),
   https://arxiv.org/abs/2412.11903. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Notation, Qubit Spaces, Pauli Gates, and Bell States

This module formalizes Section 1 (`\label{1}`, `\label{1.1}`, `\label{1.5}`) of
Valentin Vankov Iliev, *On the Protection Against Noise for Measurement-Based Quantum Computation*
(`arXiv:2412.11903v1`):

1. The index group $\mathbb{Z}_2 = \{0, 1\}$ (`ZMod 2`), eigenvalue signs $\lambda_k = (-1)^k$
   (`spinEigenvalue`), Kronecker delta (`kroneckerDelta`), indexed trigonometric functions
   $\mathrm{tr}_0 \alpha = \cos \alpha$ and $\mathrm{tr}_1 \alpha = \sin \alpha$ (`trigIdx`), and
   the four-factor product $P(\alpha, \beta) = \cos\alpha\cos\beta\sin\alpha\sin\beta$ (`trigProd`).
2. The single-qubit Hilbert space $\mathcal{H} = \ell^2(\mathbb{Z}_2, \mathbb{C})$ (`SingleQubit`),
   computational basis states $|0\rangle, |1\rangle$ (`basisKet`, `ket0`, `ket1`), the Pauli
   matrices $\sigma_1, \sigma_2, \sigma_3$ and Hadamard matrix $H$ (`pauli1`, `pauli2`, `pauli3`,
   `hadamardMat`), and bridges to `TauCeti.pauli` and `QuantumInformation.pauli{X,Y,Z}Mat`.
3. The two-qubit tensor-square Hilbert space $\mathcal{H}^{\otimes 2} =
   \ell^2(\mathbb{Z}_2 \times \mathbb{Z}_2, \mathbb{C})$ (`TwoQubit`), product vectors
   $|uv\rangle$ (`prodKet`), Kronecker operators (`bipartiteOp`), and the four normalized Bell
   states $\psi_{s,t} = \frac{1}{\sqrt{2}}(|0t\rangle + (-1)^s |1(t+1)\rangle)$ (`bellState`).

## Main declarations

- `Papers.arxiv_2412_11903.zmodTwoEquivFinTwo`: equivalence `ZMod 2 ≃ Fin 2`.
- `Papers.arxiv_2412_11903.spinEigenvalue`, `Papers.arxiv_2412_11903.kroneckerDelta`:
  eigenvalues $\lambda_k = (-1)^k \in \{1, -1\}$ and Kronecker delta on `ZMod 2`.
- `Papers.arxiv_2412_11903.trigIdx`, `Papers.arxiv_2412_11903.trigProd`:
  indexed trigonometric functions $\mathrm{tr}_k(\alpha)$ ($k \in \mathbb{Z}_2$) and
  $P(\alpha, \beta)$.
- `Papers.arxiv_2412_11903.SingleQubit`, `Papers.arxiv_2412_11903.TwoQubit`:
  single-qubit and two-qubit unitary spaces $\mathcal{H}$ and $\mathcal{H}^{\otimes 2}$.
- `Papers.arxiv_2412_11903.basisKet`, `Papers.arxiv_2412_11903.prodKet`,
  `Papers.arxiv_2412_11903.bipartiteOp`: computational basis kets, product vectors, and Kronecker
  operators.
- `Papers.arxiv_2412_11903.pauli1`, `Papers.arxiv_2412_11903.pauli2`,
  `Papers.arxiv_2412_11903.pauli3`, `Papers.arxiv_2412_11903.hadamardMat`:
  Pauli and Hadamard gates and their `TauCeti.pauli` / `QuantumInformation` identifications.
- `Papers.arxiv_2412_11903.bellState`,
  `Papers.arxiv_2412_11903.isNormalizedState_bellState`,
  `Papers.arxiv_2412_11903.inner_bellState`:
  the four Bell states $\psi_{s,t}$, unit-sphere membership, and mutual orthonormality.

## Source correspondence

- `main.tex` (`arXiv:2412.11903v1`, `\label{1}`, `\label{1.1}`,
  `\label{1.5}`):
  - Kronecker delta, $\mathbb{Z}_2$, $\lambda_k$: `kroneckerDelta`, `spinEigenvalue`
  - $\mathcal{H}$, $\{|0\rangle, |1\rangle\}$, $\sigma_1, \sigma_2, \sigma_3, H$:
    `SingleQubit`, `basisKet`, `ket0`, `ket1`, `pauli1`, `pauli2`, `pauli3`, `hadamardMat`
  - $\mathcal{H}^{\otimes 2}$, $|uv\rangle$, $\psi_{s,t}$: `TwoQubit`, `prodKet`, `bipartiteOp`,
    `bellState`, `isNormalizedState_bellState`, `inner_bellState`
  - $\mathrm{tr}_0 \alpha, \mathrm{tr}_1 \alpha, P(\alpha, \beta)$: `trigIdx`, `trigProd`
-/

@[expose] public section

open Complex Matrix
open scoped InnerProductSpace Kronecker

namespace Papers.arxiv_2412_11903

/-! ### Index group `ZMod 2`, eigenvalues, and trigonometric shorthand -/

/-- Canonical equivalence between the additive group $\mathbb{Z}_2$ and `Fin 2`. -/
def zmodTwoEquivFinTwo : ZMod 2 ≃ Fin 2 where
  toFun k := ⟨k.val, k.val_lt⟩
  invFun i := (i.val : ZMod 2)
  left_inv k := by
    fin_cases k <;> rfl
  right_inv i := by
    fin_cases i <;> rfl

/-- Evaluating `zmodTwoEquivFinTwo` at `0` gives `0`. -/
@[simp, grind =]
lemma zmodTwoEquivFinTwo_zero : zmodTwoEquivFinTwo (0 : ZMod 2) = 0 :=
  rfl

/-- Evaluating `zmodTwoEquivFinTwo` at `1` gives `1`. -/
@[simp, grind =]
lemma zmodTwoEquivFinTwo_one : zmodTwoEquivFinTwo (1 : ZMod 2) = 1 :=
  rfl

/-- Evaluating `zmodTwoEquivFinTwo.symm` at `0` gives `0`. -/
@[simp, grind =]
lemma zmodTwoEquivFinTwo_symm_zero : zmodTwoEquivFinTwo.symm (0 : Fin 2) = 0 :=
  rfl

/-- Evaluating `zmodTwoEquivFinTwo.symm` at `1` gives `1`. -/
@[simp, grind =]
lemma zmodTwoEquivFinTwo_symm_one : zmodTwoEquivFinTwo.symm (1 : Fin 2) = 1 :=
  rfl

/-- The eigenvalue $\lambda_k = (-1)^k \in \{1, -1\}$ indexed by $k \in \mathbb{Z}_2$, with
$\lambda_0 = 1$ and $\lambda_1 = -1$. -/
def spinEigenvalue (k : ZMod 2) : ℝ :=
  (-1 : ℝ) ^ k.val

/-- The eigenvalue $\lambda_0$ equals $1$. -/
@[simp, grind =]
lemma spinEigenvalue_zero : spinEigenvalue (0 : ZMod 2) = 1 :=
  rfl

private lemma zmod_two_eq_zero_or_one (k : ZMod 2) : k = 0 ∨ k = 1 := by
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The eigenvalue $\lambda_1$ equals $-1$. -/
@[simp, grind =]
lemma spinEigenvalue_one : spinEigenvalue (1 : ZMod 2) = -1 := by
  simp [spinEigenvalue, ZMod.val_one]

/-- Shifting the index in $\mathbb{Z}_2$ by $1$ negates `spinEigenvalue`. -/
@[simp, grind =]
lemma spinEigenvalue_add_one (k : ZMod 2) : spinEigenvalue (k + 1) = -spinEigenvalue k := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod_two_eq_zero_or_one k with rfl | rfl
  · simp
  · rw [h11, spinEigenvalue_zero, spinEigenvalue_one, neg_neg]

/-- The square of `spinEigenvalue k` is always $1$. -/
@[simp, grind =]
lemma spinEigenvalue_sq (k : ZMod 2) : spinEigenvalue k ^ 2 = 1 := by
  rcases zmod_two_eq_zero_or_one k with rfl | rfl
  · simp
  · norm_num [spinEigenvalue_one]

/-- `spinEigenvalue` is multiplicative with respect to addition in $\mathbb{Z}_2$. -/
lemma spinEigenvalue_mul (k l : ZMod 2) :
    spinEigenvalue (k + l) = spinEigenvalue k * spinEigenvalue l := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod_two_eq_zero_or_one k with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one l with rfl | rfl
  · simp
  · simp
  · simp
  · rw [h11, spinEigenvalue_zero, spinEigenvalue_one]
    norm_num

/-- Complex Kronecker delta $\delta_{k,\ell}$ on $\mathbb{Z}_2$. -/
def kroneckerDelta (k l : ZMod 2) : ℂ :=
  if k = l then 1 else 0

/-- Definitional unfolding of `kroneckerDelta`. -/
lemma kroneckerDelta_def (k l : ZMod 2) :
    kroneckerDelta k l = if k = l then 1 else 0 :=
  rfl

/-- Diagonal entries of `kroneckerDelta` equal $1$. -/
@[simp, grind =]
lemma kroneckerDelta_self (k : ZMod 2) : kroneckerDelta k k = 1 := by
  simp [kroneckerDelta]

/-- Off-diagonal entries of `kroneckerDelta` equal $0$. -/
@[simp]
lemma kroneckerDelta_ne {k l : ZMod 2} (h : k ≠ l) : kroneckerDelta k l = 0 := by
  simp [kroneckerDelta, h]

/-- Explicit value of `kroneckerDelta 0 1`. -/
@[grind =]
lemma kroneckerDelta_zero_one : kroneckerDelta (0 : ZMod 2) 1 = 0 :=
  kroneckerDelta_ne (by decide)

/-- Explicit value of `kroneckerDelta 1 0`. -/
@[grind =]
lemma kroneckerDelta_one_zero : kroneckerDelta (1 : ZMod 2) 0 = 0 :=
  kroneckerDelta_ne (by decide)

/-- The indexed trigonometric shorthand $\mathrm{tr}_k(\alpha)$ for $k \in \mathbb{Z}_2$, defined by
$\mathrm{tr}_0 \alpha = \cos \alpha$ and $\mathrm{tr}_1 \alpha = \sin \alpha$. -/
noncomputable def trigIdx (k : ZMod 2) (α : ℝ) : ℝ :=
  if k = 0 then Real.cos α else Real.sin α

/-- Evaluation of `trigIdx` at $k = 0$: $\mathrm{tr}_0 \alpha = \cos \alpha$. -/
@[simp, grind =]
lemma trigIdx_zero (α : ℝ) : trigIdx (0 : ZMod 2) α = Real.cos α :=
  rfl

/-- Evaluation of `trigIdx` at $k = 1$: $\mathrm{tr}_1 \alpha = \sin \alpha$. -/
@[simp, grind =]
lemma trigIdx_one (α : ℝ) : trigIdx (1 : ZMod 2) α = Real.sin α := by
  simp [trigIdx]

/-- Evaluation of `trigIdx (0 + 1)` gives $\sin \alpha$. -/
lemma trigIdx_zero_add_one (α : ℝ) : trigIdx ((0 : ZMod 2) + 1) α = Real.sin α := by
  simp

/-- Evaluation of `trigIdx (1 + 1)` gives $\cos \alpha$. -/
@[simp]
lemma trigIdx_one_add_one (α : ℝ) : trigIdx ((1 : ZMod 2) + 1) α = Real.cos α := by
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h, trigIdx_zero]

/-- Pythagorean identity $\mathrm{tr}_k(\alpha)^2 + \mathrm{tr}_{k+1}(\alpha)^2 = 1$ for any
$k \in \mathbb{Z}_2$ and $\alpha \in \mathbb{R}$. -/
lemma trigIdx_sq_add_trigIdx_add_one_sq (k : ZMod 2) (α : ℝ) :
    trigIdx k α ^ 2 + trigIdx (k + 1) α ^ 2 = 1 := by
  rcases zmod_two_eq_zero_or_one k with rfl | rfl
  · simp [Real.cos_sq_add_sin_sq]
  · simp [Real.sin_sq_add_cos_sq]

/-- Half-angle cosine expansion for $\frac{\mu + (-1)^s \nu}{2}$ with $s \in \mathbb{Z}_2$. -/
lemma trigIdx_zero_half_add_signed (s : ZMod 2) (μ ν : ℝ) :
    trigIdx 0 ((μ + spinEigenvalue s * ν) / 2) =
      trigIdx 0 (μ / 2) * trigIdx 0 (ν / 2) -
        spinEigenvalue s * trigIdx 1 (μ / 2) * trigIdx 1 (ν / 2) := by
  rcases zmod_two_eq_zero_or_one s with rfl | rfl
  · simp only [trigIdx_zero, trigIdx_one, spinEigenvalue_zero, one_mul]
    rw [add_div, Real.cos_add]
  · simp only [trigIdx_zero, trigIdx_one, spinEigenvalue_one, neg_mul, one_mul]
    rw [← sub_eq_add_neg, sub_div, Real.cos_sub]
    ring

/-- Half-angle sine expansion for $\frac{\mu + (-1)^s \nu}{2}$ with $s \in \mathbb{Z}_2$. -/
lemma trigIdx_one_half_add_signed (s : ZMod 2) (μ ν : ℝ) :
    trigIdx 1 ((μ + spinEigenvalue s * ν) / 2) =
      trigIdx 1 (μ / 2) * trigIdx 0 (ν / 2) +
        spinEigenvalue s * trigIdx 0 (μ / 2) * trigIdx 1 (ν / 2) := by
  rcases zmod_two_eq_zero_or_one s with rfl | rfl
  · simp only [trigIdx_zero, trigIdx_one, spinEigenvalue_zero, one_mul]
    rw [add_div, Real.sin_add]
  · simp only [trigIdx_zero, trigIdx_one, spinEigenvalue_one, neg_mul, one_mul]
    rw [← sub_eq_add_neg, sub_div, Real.sin_sub]
    ring

/-- The four-factor trigonometric product
$P(\alpha, \beta) =
\mathrm{tr}_0\alpha\,\mathrm{tr}_0\beta\,\mathrm{tr}_1\alpha\,\mathrm{tr}_1\beta$. -/
noncomputable def trigProd (α β : ℝ) : ℝ :=
  trigIdx 0 α * trigIdx 0 β * trigIdx 1 α * trigIdx 1 β

/-- Definitional unfolding of `trigProd`. -/
lemma trigProd_def (α β : ℝ) :
    trigProd α β = trigIdx 0 α * trigIdx 0 β * trigIdx 1 α * trigIdx 1 β :=
  rfl

/-- Explicit cosine-sine expansion of `trigProd α β`. -/
lemma trigProd_eq_cos_sin (α β : ℝ) :
    trigProd α β = Real.cos α * Real.cos β * Real.sin α * Real.sin β :=
  rfl

/-! ### Single-qubit and two-qubit Hilbert spaces, Pauli matrices, and Bell states -/

/-- The two-dimensional unitary single-qubit state space $\mathcal{H} = \ell^2(\mathbb{Z}_2,
\mathbb{C})$. -/
abbrev SingleQubit : Type :=
  EuclideanSpace ℂ (ZMod 2)

/-- The four-dimensional two-qubit tensor-square state space
$\mathcal{H}^{\otimes 2} = \ell^2(\mathbb{Z}_2 \times \mathbb{Z}_2, \mathbb{C})$. -/
abbrev TwoQubit : Type :=
  EuclideanSpace ℂ (ZMod 2 × ZMod 2)

/-- Isometric equivalence identifying `SingleQubit` with `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def singleQubitEquivFinTwo : SingleQubit ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ zmodTwoEquivFinTwo

/-- Computational basis vector $|k\rangle \in \mathcal{H}$ for $k \in \mathbb{Z}_2$. -/
noncomputable def basisKet (k : ZMod 2) : SingleQubit :=
  EuclideanSpace.single k 1

/-- Computational basis ket $|0\rangle \in \mathcal{H}$. -/
noncomputable def ket0 : SingleQubit :=
  basisKet 0

/-- Definitional unfolding of `ket0`. -/
lemma ket0_def : ket0 = basisKet 0 :=
  rfl

/-- Computational basis ket $|1\rangle \in \mathcal{H}$. -/
noncomputable def ket1 : SingleQubit :=
  basisKet 1

/-- Definitional unfolding of `ket1`. -/
lemma ket1_def : ket1 = basisKet 1 :=
  rfl

/-- Coordinate evaluation of `basisKet k`. -/
@[simp, grind =]
lemma basisKet_apply (k j : ZMod 2) :
    (basisKet k).ofLp j = if j = k then 1 else 0 := by
  simp [basisKet]

/-- Inner product with `basisKet k` on the left extracts the $k$-th amplitude. -/
lemma inner_basisKet_left (k : ZMod 2) (u : SingleQubit) :
    ⟪basisKet k, u⟫_ℂ = u.ofLp k := by
  rw [basisKet, EuclideanSpace.inner_single_left, map_one, one_mul]

/-- Inner product with `basisKet k` on the right extracts the conjugate $k$-th amplitude. -/
lemma inner_basisKet_right (u : SingleQubit) (k : ZMod 2) :
    ⟪u, basisKet k⟫_ℂ = starRingEnd ℂ (u.ofLp k) := by
  rw [basisKet, EuclideanSpace.inner_single_right, one_mul]

/-- The computational basis $\{|0\rangle, |1\rangle\}$ is orthonormal in $\mathcal{H}$. -/
@[simp]
lemma inner_basisKet_basisKet (k j : ZMod 2) :
    ⟪basisKet k, basisKet j⟫_ℂ = kroneckerDelta k j := by
  rw [inner_basisKet_left, basisKet_apply, kroneckerDelta]

/-- Product ket $|uv\rangle \in \mathcal{H}^{\otimes 2}$ of two single-qubit states
$|u\rangle, |v\rangle \in \mathcal{H}$. -/
noncomputable def prodKet (u v : SingleQubit) : TwoQubit :=
  WithLp.toLp 2 (fun p ↦ u.ofLp p.1 * v.ofLp p.2)

/-- Coordinate evaluation of `prodKet u v`. -/
@[simp, grind =]
lemma prodKet_apply (u v : SingleQubit) (p : ZMod 2 × ZMod 2) :
    (prodKet u v).ofLp p = u.ofLp p.1 * v.ofLp p.2 :=
  rfl

/-- Inner product of two product vectors factors as the product of inner products:
$\langle u_1 v_1 | u_2 v_2 \rangle = \langle u_1 | u_2 \rangle \langle v_1 | v_2 \rangle$. -/
lemma inner_prodKet (u₁ v₁ u₂ v₂ : SingleQubit) :
    ⟪prodKet u₁ v₁, prodKet u₂ v₂⟫_ℂ = ⟪u₁, u₂⟫_ℂ * ⟪v₁, v₂⟫_ℂ := by
  simp only [PiLp.inner_apply, prodKet_apply, RCLike.inner_apply, Fintype.sum_prod_type,
    starRingEnd_apply, star_mul']
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Product computational basis vector $|k\ell\rangle = |k\rangle \otimes |\ell\rangle \in
\mathcal{H}^{\otimes 2}$. -/
noncomputable def prodBasisKet (k l : ZMod 2) : TwoQubit :=
  prodKet (basisKet k) (basisKet l)

/-- Definitional unfolding of `prodBasisKet`. -/
lemma prodBasisKet_def (k l : ZMod 2) :
    prodBasisKet k l = prodKet (basisKet k) (basisKet l) :=
  rfl

/-- `prodBasisKet k l` coincides with `EuclideanSpace.single (k, l) 1`. -/
lemma prodBasisKet_eq_single (k l : ZMod 2) :
    prodBasisKet k l = EuclideanSpace.single (k, l) 1 := by
  ext ⟨a, b⟩
  rcases zmod_two_eq_zero_or_one k with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one l with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl <;>
    simp [prodBasisKet]

/-- Inner product with `prodBasisKet k l` on the left extracts the $(k, \ell)$-th amplitude. -/
lemma inner_prodBasisKet_left (k l : ZMod 2) (ψ : TwoQubit) :
    ⟪prodBasisKet k l, ψ⟫_ℂ = ψ.ofLp (k, l) := by
  rw [prodBasisKet_eq_single, EuclideanSpace.inner_single_left, map_one, one_mul]

/-- The product computational basis $\{|k\ell\rangle\}_{k,\ell \in \mathbb{Z}_2}$ is orthonormal. -/
@[simp]
lemma inner_prodBasisKet_prodBasisKet (k₁ l₁ k₂ l₂ : ZMod 2) :
    ⟪prodBasisKet k₁ l₁, prodBasisKet k₂ l₂⟫_ℂ = kroneckerDelta k₁ k₂ * kroneckerDelta l₁ l₂ := by
  rw [prodBasisKet, prodBasisKet, inner_prodKet, inner_basisKet_basisKet, inner_basisKet_basisKet]

/-- Action of a $2 \times 2$ complex matrix on `SingleQubit` by matrix-vector multiplication. -/
noncomputable def applySingleMat (A : Matrix (ZMod 2) (ZMod 2) ℂ) :
    SingleQubit →ₗ[ℂ] SingleQubit where
  toFun u := WithLp.toLp 2 (A *ᵥ u.ofLp)
  map_add' u v := by
    ext k
    simp [Matrix.mulVec_add]
  map_smul' c u := by
    ext k
    simp [Matrix.mulVec_smul]

/-- Coordinate evaluation of `applySingleMat A u`. -/
@[simp, grind =]
lemma applySingleMat_apply (A : Matrix (ZMod 2) (ZMod 2) ℂ) (u : SingleQubit) (k : ZMod 2) :
    (applySingleMat A u).ofLp k = ∑ j : ZMod 2, A k j * u.ofLp j :=
  rfl

/-- Action of a $4 \times 4$ complex matrix on `TwoQubit` by matrix-vector multiplication. -/
noncomputable def applyTwoMat (M : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ) :
    TwoQubit →ₗ[ℂ] TwoQubit where
  toFun ψ := WithLp.toLp 2 (M *ᵥ ψ.ofLp)
  map_add' ψ φ := by
    ext p
    simp [Matrix.mulVec_add]
  map_smul' c ψ := by
    ext p
    simp [Matrix.mulVec_smul]

/-- Coordinate evaluation of `applyTwoMat M ψ`. -/
@[simp, grind =]
lemma applyTwoMat_apply (M : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ) (ψ : TwoQubit)
    (p : ZMod 2 × ZMod 2) :
    (applyTwoMat M ψ).ofLp p = ∑ q : ZMod 2 × ZMod 2, M p q * ψ.ofLp q :=
  rfl

/-- Tensor (Kronecker) product $A \otimes B$ of two single-qubit matrices on
$\mathbb{Z}_2 \times \mathbb{Z}_2$. -/
def bipartiteOp (A B : Matrix (ZMod 2) (ZMod 2) ℂ) :
    Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ :=
  A ⊗ₖ B

/-- Entrywise evaluation of `bipartiteOp A B`. -/
@[simp, grind =]
lemma bipartiteOp_apply (A B : Matrix (ZMod 2) (ZMod 2) ℂ) (p q : ZMod 2 × ZMod 2) :
    bipartiteOp A B p q = A p.1 q.1 * B p.2 q.2 :=
  rfl

/-- A Kronecker product operator $A \otimes B$ acts on a product state $|uv\rangle$ by
$(A \otimes B)|uv\rangle = |(Au)(Bv)\rangle$. -/
theorem applyTwoMat_bipartiteOp_prodKet (A B : Matrix (ZMod 2) (ZMod 2) ℂ) (u v : SingleQubit) :
    applyTwoMat (bipartiteOp A B) (prodKet u v) =
      prodKet (applySingleMat A u) (applySingleMat B v) := by
  ext ⟨k, l⟩
  simp only [applyTwoMat_apply, bipartiteOp_apply, prodKet_apply, applySingleMat_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- Reindexing algebra equivalence from `Matrix (Fin 2) (Fin 2) ℂ` to
`Matrix (ZMod 2) (ZMod 2) ℂ`. -/
def reindexZModTwo : Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ] Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ zmodTwoEquivFinTwo.symm

/-- Definitional unfolding of `reindexZModTwo`. -/
lemma reindexZModTwo_def (M : Matrix (Fin 2) (Fin 2) ℂ) :
    reindexZModTwo M = Matrix.reindexAlgEquiv ℂ ℂ zmodTwoEquivFinTwo.symm M :=
  rfl

/-- Entrywise evaluation of `reindexZModTwo`. -/
@[simp]
lemma reindexZModTwo_apply (M : Matrix (Fin 2) (Fin 2) ℂ) (i j : ZMod 2) :
    reindexZModTwo M i j = M (zmodTwoEquivFinTwo i) (zmodTwoEquivFinTwo j) :=
  rfl

/-- Entrywise evaluation of `reindexZModTwo.symm`. -/
@[simp]
lemma reindexZModTwo_symm_apply (A : Matrix (ZMod 2) (ZMod 2) ℂ) (i j : Fin 2) :
    reindexZModTwo.symm A i j = A (zmodTwoEquivFinTwo.symm i) (zmodTwoEquivFinTwo.symm j) :=
  rfl

/-- The Pauli matrix $\sigma_1 = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
def pauli1 : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => 0

/-- The Pauli matrix $\sigma_2 = \begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$. -/
noncomputable def pauli2 : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => -Complex.I
    | 1, 0 => Complex.I
    | 1, 1 => 0

/-- The Pauli matrix $\sigma_3 = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$. -/
def pauli3 : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => -1

/-- The Hadamard matrix $H = \frac{1}{\sqrt{2}} \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$. -/
noncomputable def hadamardMat : Matrix (ZMod 2) (ZMod 2) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (Matrix.of fun
    | 0, 0 => 1
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => -1 : Matrix (ZMod 2) (ZMod 2) ℂ)

/-- Identification of $\sigma_1$ with `TauCeti.pauli ![1, 0, 0]`. -/
theorem pauli1_eq_pauli : pauli1 = reindexZModTwo (TauCeti.pauli ![1, 0, 0]) := by
  ext k l
  rcases zmod_two_eq_zero_or_one k with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one l with rfl | rfl <;>
    simp [pauli1, reindexZModTwo, TauCeti.pauli_apply]

/-- Identification of $\sigma_2$ with `TauCeti.pauli ![0, 1, 0]`. -/
theorem pauli2_eq_pauli : pauli2 = reindexZModTwo (TauCeti.pauli ![0, 1, 0]) := by
  ext k l
  rcases zmod_two_eq_zero_or_one k with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one l with rfl | rfl <;>
    simp [pauli2, reindexZModTwo, TauCeti.pauli_apply]

/-- Identification of $\sigma_3$ with `TauCeti.pauli ![0, 0, 1]`. -/
theorem pauli3_eq_pauli : pauli3 = reindexZModTwo (TauCeti.pauli ![0, 0, 1]) := by
  ext k l
  rcases zmod_two_eq_zero_or_one k with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one l with rfl | rfl <;>
    simp [pauli3, reindexZModTwo, TauCeti.pauli_apply]

/-- Identification of the Hadamard matrix $H$ with `TauCeti.pauli ![1/√2, 0, 1/√2]`. -/
theorem hadamardMat_eq_pauli :
    hadamardMat = reindexZModTwo (TauCeti.pauli ![1 / Real.sqrt 2, 0, 1 / Real.sqrt 2]) := by
  ext k l
  rcases zmod_two_eq_zero_or_one k with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one l with rfl | rfl <;>
    simp [hadamardMat, reindexZModTwo, TauCeti.pauli_apply, div_eq_inv_mul]

/-- Bridge identifying $\sigma_1$ with `QuantumInformation.pauliXMat`. -/
theorem pauli1_eq_pauliXMat :
    pauli1 = reindexZModTwo (QuantumInformation.pauliXMat.map Complex.ofReal) := by
  ext k l
  rcases zmod_two_eq_zero_or_one k with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one l with rfl | rfl <;>
    simp [pauli1, reindexZModTwo]

/-- Bridge identifying $\sigma_2$ with `QuantumInformation.pauliYMat`. -/
theorem pauli2_eq_pauliYMat :
    pauli2 = reindexZModTwo QuantumInformation.pauliYMat := by
  ext k l
  rcases zmod_two_eq_zero_or_one k with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one l with rfl | rfl <;>
    simp [pauli2, reindexZModTwo]

/-- Bridge identifying $\sigma_3$ with `QuantumInformation.pauliZMat`. -/
theorem pauli3_eq_pauliZMat :
    pauli3 = reindexZModTwo (QuantumInformation.pauliZMat.map Complex.ofReal) := by
  ext k l
  rcases zmod_two_eq_zero_or_one k with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one l with rfl | rfl <;>
    simp [pauli3, reindexZModTwo]

/-- The four Bell states
$\psi_{s,t} = \frac{1}{\sqrt{2}}(|0t\rangle + (-1)^s |1(t+1)\rangle) \in \mathcal{U}^{(2)}$
indexed by $s, t \in \mathbb{Z}_2$. -/
noncomputable def bellState (s t : ZMod 2) : TwoQubit :=
  ((Real.sqrt 2 : ℂ)⁻¹) •
    (prodBasisKet 0 t + ((spinEigenvalue s : ℂ)) • prodBasisKet 1 (t + 1))

/-- Definitional unfolding of `bellState`. -/
lemma bellState_def (s t : ZMod 2) :
    bellState s t =
      ((Real.sqrt 2 : ℂ)⁻¹) •
        (prodBasisKet 0 t + ((spinEigenvalue s : ℂ)) • prodBasisKet 1 (t + 1)) :=
  rfl

/-- Coordinate expansion of the Bell state $\psi_{s,t}$. -/
lemma bellState_apply (s t : ZMod 2) (p : ZMod 2 × ZMod 2) :
    (bellState s t).ofLp p =
      (Real.sqrt 2 : ℂ)⁻¹ *
        ((if p = (0, t) then 1 else 0) +
          (spinEigenvalue s : ℂ) * (if p = (1, t + 1) then 1 else 0)) := by
  simp [bellState, prodBasisKet_eq_single, mul_add]

/-- The four Bell states $\{\psi_{s,t}\}_{s,t \in \mathbb{Z}_2}$ are mutually orthonormal in
$\mathcal{H}^{\otimes 2}$. -/
theorem inner_bellState (s₁ t₁ s₂ t₂ : ZMod 2) :
    ⟪bellState s₁ t₁, bellState s₂ t₂⟫_ℂ = kroneckerDelta s₁ s₂ * kroneckerDelta t₁ t₂ := by
  have hsqrt_real : (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹) = 1 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne]
    linarith
  have hsqrt :
      ((Real.sqrt 2)⁻¹ : ℂ) * (((Real.sqrt 2)⁻¹ : ℂ) + ((Real.sqrt 2)⁻¹ : ℂ)) = 1 := by
    exact_mod_cast hsqrt_real
  simp only [bellState, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    inner_prodBasisKet_prodBasisKet, starRingEnd_apply]
  rcases zmod_two_eq_zero_or_one s₁ with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one t₁ with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one s₂ with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one t₂ with rfl | rfl <;>
    simp [Complex.conj_ofReal, hsqrt]

/-- Every Bell state $\psi_{s,t}$ lies on the unit sphere $\mathcal{U}^{(2)}$ of
$\mathcal{H}^{\otimes 2}$. -/
theorem isNormalizedState_bellState (s t : ZMod 2) :
    QuantumInformation.IsNormalizedState (bellState s t) := by
  rw [QuantumInformation.isNormalizedState_iff]
  have hsq : ((‖bellState s t‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_bellState]
    simp
  have hsq' : ‖bellState s t‖ ^ 2 = 1 := by exact_mod_cast hsq
  nlinarith [norm_nonneg (bellState s t)]

end Papers.arxiv_2412_11903
