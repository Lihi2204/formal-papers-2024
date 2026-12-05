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

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import TauCeti.Geometry.Lie.Adjoint.OperatorExponential

/-!
# Cyclic 3-Operator Lie Triples and Exponential Conjugation Calculus (`arXiv:2401.15732v1`)

This module formalizes the foundational definitions, Lie bracket identities, iterated adjoint
formulas, and exponential conjugation calculus from Sunghyun Kim, Zhichen Liu, and Richard A.
Klemm, *An advance in the arithmetic of the Lie groups as an alternative to the forms of the
Campbell-Baker-Hausdorff-Dynkin theorem* (`arXiv:2401.15732v1`, *Physica Scripta* vol. 99, 08219
(2024), DOI `10.1088/1402-4896/ad5e11`), using Mathlib's canonical associative ring Lie bracket
`⁅X, Y⁆` (`Ring.lie_def`), `NormedSpace.exp`, and TauCeti's `TauCeti.Lie.continuousCommutator`.

## Main declarations

* `Papers.arxiv_2401_15732.jacobi_identity`: the Jacobi identity for the associative ring
  commutator `⁅X, Y⁆ = X * Y - Y * X`.
* `Papers.arxiv_2401_15732.leviCivita3`: the 3-dimensional Levi-Civita symbol
  $\varepsilon_{\mu\nu\lambda} \in \{-1, 0, 1\}$ on `Fin 3`.
* `Papers.arxiv_2401_15732.basisOp`: indexed 3-tuple of operators $\{O_\mu\} = \{X, Y, Z\}$.
* `Papers.arxiv_2401_15732.IsCyclicLieTriple`: the 3-cyclic Lie triple relation
  `⁅X, Y⁆ = κ • Z`, `⁅Y, Z⁆ = κ • X`, `⁅Z, X⁆ = κ • Y`, together with its equivalence to the
  indexed Levi-Civita sum `isCyclicLieTriple_iff_forall_lie_basisOp`.
* `Papers.arxiv_2401_15732.IsCyclicLieTriple.iteratedLie_Z_two_mul_X`,
  `Papers.arxiv_2401_15732.IsCyclicLieTriple.iteratedLie_Z_two_mul_add_one_X`,
  `Papers.arxiv_2401_15732.IsCyclicLieTriple.continuousCommutator_Z_pow_two_mul_X`, and
  `Papers.arxiv_2401_15732.IsCyclicLieTriple.continuousCommutator_Z_pow_two_mul_add_one_X`:
  even and odd iterated adjoint commutator identities.
* `Papers.arxiv_2401_15732.linearComb2` and `Papers.arxiv_2401_15732.linearComb3`: two- and
  three-operator linear combinations $a X + b Y$ and $a X + b Y + c Z$.
* `Papers.arxiv_2401_15732.expTransform`: exponential conjugation
  $\mathrm{e}^{-p O_\mu} O_\nu \mathrm{e}^{p O_\mu}$ together with its power multiplicativity
  `expTransform_pow_right`, exponential compatibility `expTransform_exp_right`, single-conjugation
  inversion `exp_eq_conj_of_expTransform_eq`, and double-conjugation inversion
  `exp_eq_double_conj_of_expTransform_eq`.

## Source correspondence

* Section II, line 172 -> `Ring.lie_def` (`⁅X, Y⁆ = X * Y - Y * X`),
  `TauCeti.Lie.continuousCommutator`.
* Section III, Definition 1, Eq. (8), lines 188–194 ->
  `Papers.arxiv_2401_15732.leviCivita3`, `Papers.arxiv_2401_15732.basisOp`,
  `Papers.arxiv_2401_15732.IsCyclicLieTriple`,
  `Papers.arxiv_2401_15732.isCyclicLieTriple_iff_forall_lie_basisOp`.
* Section III, Eq. (9), lines 196–199 ->
  `Papers.arxiv_2401_15732.ring_lie_self`, `Papers.arxiv_2401_15732.jacobi_identity`.
* Section III, Definition 2, Eq. (10), lines 202–208 ->
  `Papers.arxiv_2401_15732.expTransform`.
* Section III, Eqs. (13)–(14), lines 229–245 ->
  `Papers.arxiv_2401_15732.IsCyclicLieTriple.iteratedLie_Z_two_mul_X`,
  `Papers.arxiv_2401_15732.IsCyclicLieTriple.iteratedLie_Z_two_mul_add_one_X`,
  `Papers.arxiv_2401_15732.IsCyclicLieTriple.continuousCommutator_Z_pow_two_mul_X`,
  `Papers.arxiv_2401_15732.IsCyclicLieTriple.continuousCommutator_Z_pow_two_mul_add_one_X`.
* Section III, Eq. (15), lines 281–284 ->
  `Papers.arxiv_2401_15732.linearComb2`, `Papers.arxiv_2401_15732.linearComb3`.
* Section III, Eq. (20), lines 313–316 ->
  `Papers.arxiv_2401_15732.expTransform_pow_right`.
* Section III, Eq. (21), lines 318–328 ->
  `Papers.arxiv_2401_15732.expTransform_exp_right`,
  `Papers.arxiv_2401_15732.exp_eq_conj_of_expTransform_eq`.
* Section III, Eq. (30), lines 374–380 ->
  `Papers.arxiv_2401_15732.exp_eq_double_conj_of_expTransform_eq`.
-/

public section

namespace Papers.arxiv_2401_15732

/-! ### Section 1: Jacobi Identity for the Ring Commutator -/

section Jacobi

variable {A : Type*} [Ring A]

/-- The Jacobi identity `[X, [Y, Z]] + [Y, [Z, X]] + [Z, [X, Y]] = 0` for the associative ring
commutator `⁅X, Y⁆ = X * Y - Y * X`. -/
theorem jacobi_identity (X Y Z : A) :
    ⁅X, ⁅Y, Z⁆⁆ + ⁅Y, ⁅Z, X⁆⁆ + ⁅Z, ⁅X, Y⁆⁆ = 0 := by
  let _ : LieRing A := LieRing.ofAssociativeRing
  exact lie_jacobi X Y Z

/-- Self-commutation `[X, X] = 0` for the associative ring commutator. -/
theorem ring_lie_self (X : A) : ⁅X, X⁆ = 0 := by
  rw [Ring.lie_def, sub_self]

private lemma ring_lie_swap (X Y : A) : ⁅Y, X⁆ = -⁅X, Y⁆ := by
  rw [Ring.lie_def, Ring.lie_def, neg_sub]

private lemma ring_lie_neg_right (X Y : A) : ⁅X, -Y⁆ = -⁅X, Y⁆ := by
  simp only [Ring.lie_def, mul_neg, neg_mul]
  abel

private lemma ring_lie_smul_right {R : Type*} [CommSemiring R] [Algebra R A] (c : R) (X Y : A) :
    ⁅X, c • Y⁆ = c • ⁅X, Y⁆ := by
  simp [Ring.lie_def, smul_sub]

end Jacobi

/-! ### Section 2: Levi-Civita Symbol and 3-Cyclic Lie Triples -/

/-- The 3-dimensional Levi-Civita symbol $\varepsilon_{\mu\nu\lambda} \in \{-1, 0, 1\}$ on `Fin 3`,
defined via the normalized Vandermonde product
$(\nu - \mu)(\lambda - \mu)(\lambda - \nu) / 2$. -/
def leviCivita3 (μ ν lam : Fin 3) : ℤ :=
  ((ν : ℤ) - (μ : ℤ)) * ((lam : ℤ) - (μ : ℤ)) * ((lam : ℤ) - (ν : ℤ)) / 2

/-- Definitional expansion of `leviCivita3`. -/
theorem leviCivita3_def (μ ν lam : Fin 3) :
    leviCivita3 μ ν lam =
      ((ν : ℤ) - (μ : ℤ)) * ((lam : ℤ) - (μ : ℤ)) * ((lam : ℤ) - (ν : ℤ)) / 2 := by rfl

@[simp] theorem leviCivita3_012 : leviCivita3 0 1 2 = 1 := by decide
@[simp] theorem leviCivita3_120 : leviCivita3 1 2 0 = 1 := by decide
@[simp] theorem leviCivita3_201 : leviCivita3 2 0 1 = 1 := by decide
@[simp] theorem leviCivita3_102 : leviCivita3 1 0 2 = -1 := by decide
@[simp] theorem leviCivita3_210 : leviCivita3 2 1 0 = -1 := by decide
@[simp] theorem leviCivita3_021 : leviCivita3 0 2 1 = -1 := by decide

/-- Vanishing of `leviCivita3` when the first two indices coincide. -/
@[simp]
theorem leviCivita3_eq_zero_of_eq_left (μ lam : Fin 3) : leviCivita3 μ μ lam = 0 := by
  revert μ lam; decide

/-- Vanishing of `leviCivita3` when the first and third indices coincide. -/
@[simp]
theorem leviCivita3_eq_zero_of_eq_mid (μ ν : Fin 3) : leviCivita3 μ ν μ = 0 := by
  revert μ ν; decide

/-- Vanishing of `leviCivita3` when the second and third indices coincide. -/
@[simp]
theorem leviCivita3_eq_zero_of_eq_right (μ ν : Fin 3) : leviCivita3 μ ν ν = 0 := by
  revert μ ν; decide

/-- Antisymmetry of `leviCivita3` under transposition of the first two indices. -/
theorem leviCivita3_swap_left (μ ν lam : Fin 3) :
    leviCivita3 ν μ lam = -leviCivita3 μ ν lam := by
  revert μ ν lam; decide

/-- Cyclic invariance of `leviCivita3`:
$\varepsilon_{\nu\lambda\mu} = \varepsilon_{\mu\nu\lambda}$. -/
theorem leviCivita3_cycle (μ ν lam : Fin 3) :
    leviCivita3 ν lam μ = leviCivita3 μ ν lam := by
  revert μ ν lam; decide

/-- Indexed 3-tuple of operators $\{O_\mu\}_{\mu \in \mathrm{Fin}\,3} = \{X, Y, Z\}$. -/
def basisOp {A : Type*} (X Y Z : A) : Fin 3 → A := ![X, Y, Z]

/-- Definitional expansion of `basisOp`. -/
theorem basisOp_def {A : Type*} (X Y Z : A) : basisOp X Y Z = ![X, Y, Z] := by rfl

@[simp] theorem basisOp_zero {A : Type*} (X Y Z : A) : basisOp X Y Z 0 = X := by rfl
@[simp] theorem basisOp_one {A : Type*} (X Y Z : A) : basisOp X Y Z 1 = Y := by rfl
@[simp] theorem basisOp_two {A : Type*} (X Y Z : A) : basisOp X Y Z 2 = Z := by rfl

/-- A triple of operators $(X, Y, Z)$ in an associative $R$-algebra $A$ forms a 3-cyclic Lie triple
with structure constant $\kappa \in R$ if `⁅X, Y⁆ = κ • Z`, `⁅Y, Z⁆ = κ • X`, and
`⁅Z, X⁆ = κ • Y`. -/
structure IsCyclicLieTriple {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (κ : R) (X Y Z : A) : Prop where
  /-- `[X, Y] = κ • Z`. -/
  lie_xy : ⁅X, Y⁆ = κ • Z
  /-- `[Y, Z] = κ • X`. -/
  lie_yz : ⁅Y, Z⁆ = κ • X
  /-- `[Z, X] = κ • Y`. -/
  lie_zx : ⁅Z, X⁆ = κ • Y

section IsCyclicLieTripleAPI

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {κ : R} {X Y Z : A}

/-- Unfolding characterization of `IsCyclicLieTriple`. -/
@[simp, grind =]
theorem isCyclicLieTriple_iff (κ : R) (X Y Z : A) :
    IsCyclicLieTriple κ X Y Z ↔
      ⁅X, Y⁆ = κ • Z ∧ ⁅Y, Z⁆ = κ • X ∧ ⁅Z, X⁆ = κ • Y :=
  ⟨fun ⟨hxy, hyz, hzx⟩ ↦ ⟨hxy, hyz, hzx⟩, fun ⟨hxy, hyz, hzx⟩ ↦ ⟨hxy, hyz, hzx⟩⟩

/-- Reversed commutator `[Y, X] = -(κ • Z)`. -/
theorem IsCyclicLieTriple.lie_yx (h : IsCyclicLieTriple κ X Y Z) :
    ⁅Y, X⁆ = -(κ • Z) := by
  rw [ring_lie_swap, h.lie_xy]

/-- Reversed commutator `[Z, Y] = -(κ • X)`. -/
theorem IsCyclicLieTriple.lie_zy (h : IsCyclicLieTriple κ X Y Z) :
    ⁅Z, Y⁆ = -(κ • X) := by
  rw [ring_lie_swap, h.lie_yz]

/-- Reversed commutator `[X, Z] = -(κ • Y)`. -/
theorem IsCyclicLieTriple.lie_xz (h : IsCyclicLieTriple κ X Y Z) :
    ⁅X, Z⁆ = -(κ • Y) := by
  rw [ring_lie_swap, h.lie_zx]

/-- Cyclic permutation $(X, Y, Z) \mapsto (Y, Z, X)$ preserves `IsCyclicLieTriple κ`. -/
theorem IsCyclicLieTriple.perm_yzx (h : IsCyclicLieTriple κ X Y Z) :
    IsCyclicLieTriple κ Y Z X :=
  ⟨h.lie_yz, h.lie_zx, h.lie_xy⟩

/-- Cyclic permutation $(X, Y, Z) \mapsto (Z, X, Y)$ preserves `IsCyclicLieTriple κ`. -/
theorem IsCyclicLieTriple.perm_zxy (h : IsCyclicLieTriple κ X Y Z) :
    IsCyclicLieTriple κ Z X Y :=
  ⟨h.lie_zx, h.lie_xy, h.lie_yz⟩

/-- Uniform scalar rescaling $(X, Y, Z) \mapsto (c X, c Y, c Z)$ scales the structure constant
$\kappa \mapsto c \kappa$. -/
theorem IsCyclicLieTriple.smul (h : IsCyclicLieTriple κ X Y Z) (c : R) :
    IsCyclicLieTriple (c * κ) (c • X) (c • Y) (c • Z) where
  lie_xy := by
    rw [Ring.lie_def, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, ← Ring.lie_def,
      h.lie_xy, smul_smul, smul_smul]
    congr 1; ring
  lie_yz := by
    rw [Ring.lie_def, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, ← Ring.lie_def,
      h.lie_yz, smul_smul, smul_smul]
    congr 1; ring
  lie_zx := by
    rw [Ring.lie_def, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, ← Ring.lie_def,
      h.lie_zx, smul_smul, smul_smul]
    congr 1; ring

/-- Every `IsCyclicLieTriple` satisfies the indexed Levi-Civita relation
`⁅O_μ, O_ν⁆ = ∑ λ, ε_{μνλ} • (κ • O_λ)`. -/
theorem IsCyclicLieTriple.lie_basisOp_eq_sum_leviCivita3
    (h : IsCyclicLieTriple κ X Y Z) (μ ν : Fin 3) :
    ⁅basisOp X Y Z μ, basisOp X Y Z ν⁆ =
      ∑ lam : Fin 3, (leviCivita3 μ ν lam : R) • (κ • basisOp X Y Z lam) := by
  fin_cases μ <;> fin_cases ν <;>
    simp [Fin.sum_univ_three, ring_lie_self, h.lie_xy, h.lie_yz, h.lie_zx,
      h.lie_yx, h.lie_zy, h.lie_xz]

/-- Equivalence between `IsCyclicLieTriple κ X Y Z` and the indexed Levi-Civita commutator
relation `⁅O_μ, O_ν⁆ = ∑ λ, ε_{μνλ} • (κ • O_λ)`. -/
theorem isCyclicLieTriple_iff_forall_lie_basisOp (κ : R) (X Y Z : A) :
    IsCyclicLieTriple κ X Y Z ↔
      ∀ μ ν : Fin 3,
        ⁅basisOp X Y Z μ, basisOp X Y Z ν⁆ =
          ∑ lam : Fin 3, (leviCivita3 μ ν lam : R) • (κ • basisOp X Y Z lam) := by
  constructor
  · exact IsCyclicLieTriple.lie_basisOp_eq_sum_leviCivita3
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa [Fin.sum_univ_three] using h 0 1
    · simpa [Fin.sum_univ_three] using h 1 2
    · simpa [Fin.sum_univ_three] using h 2 0

/-- Even iterates of the nested commutator `U ↦ ⁅Z, U⁆` acting on `X`:
`(ad_Z)^(2k)(X) = (-1)^k κ^(2k) • X`. -/
theorem IsCyclicLieTriple.iteratedLie_Z_two_mul_X (h : IsCyclicLieTriple κ X Y Z) (k : ℕ) :
    (fun U ↦ ⁅Z, U⁆)^[2 * k] X = ((-1 : R) ^ k * κ ^ (2 * k)) • X := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : 2 * (k + 1) = 2 + 2 * k := by ring
    rw [hmul, Function.iterate_add_apply, ih]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [ring_lie_smul_right, h.lie_zx, ring_lie_smul_right, ring_lie_smul_right, h.lie_zy,
      smul_neg, ← neg_smul, smul_smul, smul_smul]
    congr 1
    ring

/-- Odd iterates of the nested commutator `U ↦ ⁅Z, U⁆` acting on `X`:
`(ad_Z)^(2k+1)(X) = (-1)^k κ^(2k+1) • Y`. -/
theorem IsCyclicLieTriple.iteratedLie_Z_two_mul_add_one_X (h : IsCyclicLieTriple κ X Y Z) (k : ℕ) :
    (fun U ↦ ⁅Z, U⁆)^[2 * k + 1] X = ((-1 : R) ^ k * κ ^ (2 * k + 1)) • Y := by
  rw [add_comm (2 * k) 1, Function.iterate_add_apply, h.iteratedLie_Z_two_mul_X k]
  simp only [Function.iterate_one, ring_lie_smul_right, h.lie_zx, smul_smul]
  congr 1
  ring

/-- Even iterates of the nested commutator `U ↦ ⁅Z, U⁆` acting on `Y`:
`(ad_Z)^(2k)(Y) = (-1)^k κ^(2k) • Y`. -/
theorem IsCyclicLieTriple.iteratedLie_Z_two_mul_Y (h : IsCyclicLieTriple κ X Y Z) (k : ℕ) :
    (fun U ↦ ⁅Z, U⁆)^[2 * k] Y = ((-1 : R) ^ k * κ ^ (2 * k)) • Y := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : 2 * (k + 1) = 2 + 2 * k := by ring
    rw [hmul, Function.iterate_add_apply, ih]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [ring_lie_smul_right, h.lie_zy, smul_neg, ring_lie_neg_right, ring_lie_smul_right,
      ring_lie_smul_right, h.lie_zx, ← neg_smul, smul_smul, smul_smul]
    congr 1
    ring

/-- Odd iterates of the nested commutator `U ↦ ⁅Z, U⁆` acting on `Y`:
`(ad_Z)^(2k+1)(Y) = -((-1)^k κ^(2k+1)) • X`. -/
theorem IsCyclicLieTriple.iteratedLie_Z_two_mul_add_one_Y (h : IsCyclicLieTriple κ X Y Z) (k : ℕ) :
    (fun U ↦ ⁅Z, U⁆)^[2 * k + 1] Y = (-((-1 : R) ^ k * κ ^ (2 * k + 1))) • X := by
  rw [add_comm (2 * k) 1, Function.iterate_add_apply, h.iteratedLie_Z_two_mul_Y k]
  simp only [Function.iterate_one, ring_lie_smul_right, h.lie_zy, ← neg_smul, smul_smul]
  congr 1
  ring

end IsCyclicLieTripleAPI

section ContinuousCommutatorBridge

variable {𝕂 A : Type*} [RCLike 𝕂] [NormedRing A] [NormedAlgebra 𝕂 A] {κ : 𝕂} {X Y Z : A}

/-- Powers of `TauCeti.Lie.continuousCommutator 𝕂 Z` agree pointwise with iterates of
`U ↦ ⁅Z, U⁆`. -/
theorem continuousCommutator_pow_apply (Z X : A) (m : ℕ) :
    (TauCeti.Lie.continuousCommutator 𝕂 Z ^ m) X = (fun U ↦ ⁅Z, U⁆)^[m] X := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, Function.iterate_succ_apply',
      TauCeti.Lie.continuousCommutator_apply, Ring.lie_def]

/-- Even powers of `TauCeti.Lie.continuousCommutator 𝕂 Z` acting on `X` for a 3-cyclic Lie
triple. -/
theorem IsCyclicLieTriple.continuousCommutator_Z_pow_two_mul_X
    (h : IsCyclicLieTriple κ X Y Z) (k : ℕ) :
    (TauCeti.Lie.continuousCommutator 𝕂 Z ^ (2 * k)) X =
      ((-1 : 𝕂) ^ k * κ ^ (2 * k)) • X := by
  rw [continuousCommutator_pow_apply]
  exact h.iteratedLie_Z_two_mul_X k

/-- Odd powers of `TauCeti.Lie.continuousCommutator 𝕂 Z` acting on `X` for a 3-cyclic Lie
triple. -/
theorem IsCyclicLieTriple.continuousCommutator_Z_pow_two_mul_add_one_X
    (h : IsCyclicLieTriple κ X Y Z) (k : ℕ) :
    (TauCeti.Lie.continuousCommutator 𝕂 Z ^ (2 * k + 1)) X =
      ((-1 : 𝕂) ^ k * κ ^ (2 * k + 1)) • Y := by
  rw [continuousCommutator_pow_apply]
  exact h.iteratedLie_Z_two_mul_add_one_X k

end ContinuousCommutatorBridge

/-! ### Section 3: Linear Combinations and Exponential Conjugation Calculus -/

section LinearCombDefs

variable {R A : Type*} [CommRing R] [Ring A] [Module R A]

/-- Two-operator linear combination $U(X, Y) = a X + b Y$. -/
def linearComb2 (a b : R) (X Y : A) : A :=
  a • X + b • Y

/-- Definitional expansion of `linearComb2`. -/
theorem linearComb2_def (a b : R) (X Y : A) :
    linearComb2 a b X Y = a • X + b • Y := by rfl

/-- Three-operator linear combination $V(X, Y, Z) = a X + b Y + c Z$. -/
def linearComb3 (a b c : R) (X Y Z : A) : A :=
  a • X + b • Y + c • Z

/-- Definitional expansion of `linearComb3`. -/
theorem linearComb3_def (a b c : R) (X Y Z : A) :
    linearComb3 a b c X Y Z = a • X + b • Y + c • Z := by rfl

/-- Decomposition $a X + b Y + c Z = (a X + b Y) + c Z$. -/
theorem linearComb3_eq_linearComb2_add (a b c : R) (X Y Z : A) :
    linearComb3 a b c X Y Z = linearComb2 a b X Y + c • Z := by rfl

end LinearCombDefs

section ExpTransformDefs

variable {R A : Type*} [CommRing R] [Ring A] [TopologicalSpace A] [IsTopologicalRing A] [Module R A]

/-- Exponential conjugation transformation $\mathrm{e}^{-p O_\mu} O_\nu \mathrm{e}^{p O_\mu}$ of
$O_\nu$ by $O_\mu$ with scalar parameter $p$. -/
noncomputable def expTransform (p : R) (Oμ Oν : A) : A :=
  NormedSpace.exp ((-p) • Oμ) * Oν * NormedSpace.exp (p • Oμ)

/-- Definitional expansion of `expTransform`. -/
theorem expTransform_def (p : R) (Oμ Oν : A) :
    expTransform p Oμ Oν = NormedSpace.exp ((-p) • Oμ) * Oν * NormedSpace.exp (p • Oμ) := by rfl

/-- Transformation by parameter $p = 0$ is the identity. -/
@[simp]
theorem expTransform_zero (Oμ Oν : A) : expTransform (0 : R) Oμ Oν = Oν := by
  simp [expTransform]

/-- Transformation with respect to the zero operator is the identity. -/
@[simp]
theorem expTransform_zero_left (p : R) (Oν : A) : expTransform p (0 : A) Oν = Oν := by
  simp [expTransform]

/-- Transformation of $0$ is $0$. -/
@[simp]
theorem expTransform_zero_right (p : R) (Oμ : A) : expTransform p Oμ 0 = 0 := by
  simp [expTransform]

/-- Additivity of `expTransform` in the transformed operator. -/
theorem expTransform_add_right (p : R) (Oμ U V : A) :
    expTransform p Oμ (U + V) = expTransform p Oμ U + expTransform p Oμ V := by
  simp only [expTransform, mul_add, add_mul]

/-- Subtraction linearity of `expTransform` in the transformed operator. -/
theorem expTransform_sub_right (p : R) (Oμ U V : A) :
    expTransform p Oμ (U - V) = expTransform p Oμ U - expTransform p Oμ V := by
  simp only [expTransform, mul_sub, sub_mul]

/-- Negation linearity of `expTransform` in the transformed operator. -/
theorem expTransform_neg_right (p : R) (Oμ U : A) :
    expTransform p Oμ (-U) = -expTransform p Oμ U := by
  simp only [expTransform, mul_neg, neg_mul]

end ExpTransformDefs

section ExpTransformSMul

variable {R A : Type*} [CommRing R] [Ring A] [TopologicalSpace A] [IsTopologicalRing A]
  [Algebra R A]

/-- Scalar homogeneity of `expTransform` in the transformed operator. -/
theorem expTransform_smul_right (p c : R) (Oμ U : A) :
    expTransform p Oμ (c • U) = c • expTransform p Oμ U := by
  simp only [expTransform, mul_smul_comm, smul_mul_assoc]

end ExpTransformSMul

section ExpTransformAlgebra

variable {R A : Type*} [NormedRing A] [NormedAlgebra ℚ A] [CompleteSpace A]
  [CommRing R] [Algebra R A]

/-- Left inverse identity $\mathrm{e}^{-p O_\mu} \mathrm{e}^{p O_\mu} = 1$ in a complete normed
algebra. -/
theorem exp_neg_smul_mul_exp_smul (p : R) (Oμ : A) :
    NormedSpace.exp ((-p) • Oμ) * NormedSpace.exp (p • Oμ) = 1 := by
  have hcomm : Commute ((-p) • Oμ) (p • Oμ) := by
    rw [neg_smul]
    exact (Commute.refl (p • Oμ)).neg_left
  rw [← NormedSpace.exp_add_of_commute hcomm, neg_smul, neg_add_cancel, NormedSpace.exp_zero]

/-- Right inverse identity $\mathrm{e}^{p O_\mu} \mathrm{e}^{-p O_\mu} = 1$ in a complete normed
algebra. -/
theorem exp_smul_mul_exp_neg_smul (p : R) (Oμ : A) :
    NormedSpace.exp (p • Oμ) * NormedSpace.exp ((-p) • Oμ) = 1 := by
  have hcomm : Commute (p • Oμ) ((-p) • Oμ) := by
    rw [neg_smul]
    exact (Commute.refl (p • Oμ)).neg_right
  rw [← NormedSpace.exp_add_of_commute hcomm, neg_smul, add_neg_cancel, NormedSpace.exp_zero]

/-- The invertible unit $\mathrm{e}^{p O_\mu} \in A^\times$ with inverse
$\mathrm{e}^{-p O_\mu}$. -/
noncomputable def expSmulUnit (p : R) (Oμ : A) : Aˣ where
  val := NormedSpace.exp (p • Oμ)
  inv := NormedSpace.exp ((-p) • Oμ)
  val_inv := exp_smul_mul_exp_neg_smul p Oμ
  inv_val := exp_neg_smul_mul_exp_smul p Oμ

@[simp]
theorem expSmulUnit_val (p : R) (Oμ : A) :
    (expSmulUnit p Oμ : A) = NormedSpace.exp (p • Oμ) := by rfl

@[simp]
theorem expSmulUnit_inv_val (p : R) (Oμ : A) :
    ((expSmulUnit p Oμ)⁻¹ : Aˣ) = expSmulUnit (-p) Oμ := by
  ext
  simp [expSmulUnit]

/-- Transformation of $1$ is $1$. -/
@[simp]
theorem expTransform_one_right (p : R) (Oμ : A) : expTransform p Oμ 1 = 1 := by
  rw [expTransform, mul_one, exp_neg_smul_mul_exp_smul]

/-- Any operator is invariant under exponential transformation by itself:
$\mathrm{e}^{-p O_\mu} O_\mu \mathrm{e}^{p O_\mu} = O_\mu$. -/
@[simp]
theorem expTransform_self (p : R) (Oμ : A) : expTransform p Oμ Oμ = Oμ := by
  have hcomm : Commute ((-p) • Oμ) Oμ := (Commute.refl Oμ).smul_left (-p)
  rw [expTransform, (hcomm.exp_left).eq, mul_assoc, exp_neg_smul_mul_exp_smul, mul_one]

/-- Multiplicativity of `expTransform` in the transformed operator. -/
theorem expTransform_mul_right (p : R) (Oμ U V : A) :
    expTransform p Oμ (U * V) = expTransform p Oμ U * expTransform p Oμ V := by
  calc
    expTransform p Oμ (U * V)
      = NormedSpace.exp ((-p) • Oμ) * U *
          (NormedSpace.exp (p • Oμ) * NormedSpace.exp ((-p) • Oμ)) * V *
          NormedSpace.exp (p • Oμ) := by
        rw [exp_smul_mul_exp_neg_smul, mul_one]
        simp only [expTransform, mul_assoc]
    _ = expTransform p Oμ U * expTransform p Oμ V := by
        simp only [expTransform, mul_assoc]

/-- Compatibility of `expTransform` with natural-number powers:
$\mathrm{e}^{-p O_\mu} U^m \mathrm{e}^{p O_\mu} =
(\mathrm{e}^{-p O_\mu} U \mathrm{e}^{p O_\mu})^m$. -/
theorem expTransform_pow_right (p : R) (Oμ U : A) (m : ℕ) :
    expTransform p Oμ (U ^ m) = (expTransform p Oμ U) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, expTransform_mul_right, ih, pow_succ]

/-- Compatibility of `expTransform` with the Banach-algebra exponential:
$\mathrm{e}^{-p O_\mu} \mathrm{e}^U \mathrm{e}^{p O_\mu} =
\exp(\mathrm{e}^{-p O_\mu} U \mathrm{e}^{p O_\mu})$. -/
theorem expTransform_exp_right (p : R) (Oμ U : A) :
    expTransform p Oμ (NormedSpace.exp U) = NormedSpace.exp (expTransform p Oμ U) := by
  simpa [expTransform, expSmulUnit] using
    (NormedSpace.exp_units_conj' (expSmulUnit p Oμ) U).symm

/-- Single-conjugation inversion: if $\mathrm{e}^{-p O_\mu} U \mathrm{e}^{p O_\mu} = W$, then
$\mathrm{e}^U = \mathrm{e}^{p O_\mu} \mathrm{e}^W \mathrm{e}^{-p O_\mu}$. -/
theorem exp_eq_conj_of_expTransform_eq {p : R} {Oμ U W : A}
    (h : expTransform p Oμ U = W) :
    NormedSpace.exp U =
      NormedSpace.exp (p • Oμ) * NormedSpace.exp W * NormedSpace.exp ((-p) • Oμ) := by
  have hexp : expTransform p Oμ (NormedSpace.exp U) = NormedSpace.exp W := by
    rw [expTransform_exp_right, h]
  calc
    NormedSpace.exp U
      = (NormedSpace.exp (p • Oμ) * NormedSpace.exp ((-p) • Oμ)) * NormedSpace.exp U *
          (NormedSpace.exp (p • Oμ) * NormedSpace.exp ((-p) • Oμ)) := by
        rw [exp_smul_mul_exp_neg_smul, one_mul, mul_one]
    _ = NormedSpace.exp (p • Oμ) * expTransform p Oμ (NormedSpace.exp U) *
          NormedSpace.exp ((-p) • Oμ) := by
        simp only [expTransform, mul_assoc]
    _ = NormedSpace.exp (p • Oμ) * NormedSpace.exp W * NormedSpace.exp ((-p) • Oμ) := by
        rw [hexp]

/-- Double-conjugation inversion: if
$\mathrm{e}^{-q O_2} (\mathrm{e}^{-p O_1} V \mathrm{e}^{p O_1}) \mathrm{e}^{q O_2} = W$, then
$\mathrm{e}^V =
\mathrm{e}^{p O_1} \mathrm{e}^{q O_2} \mathrm{e}^W \mathrm{e}^{-q O_2} \mathrm{e}^{-p O_1}$. -/
theorem exp_eq_double_conj_of_expTransform_eq {p q : R} {O₁ O₂ V W : A}
    (h : expTransform q O₂ (expTransform p O₁ V) = W) :
    NormedSpace.exp V =
      NormedSpace.exp (p • O₁) * NormedSpace.exp (q • O₂) * NormedSpace.exp W *
        NormedSpace.exp ((-q) • O₂) * NormedSpace.exp ((-p) • O₁) := by
  have h1 : NormedSpace.exp (expTransform p O₁ V) =
      NormedSpace.exp (q • O₂) * NormedSpace.exp W * NormedSpace.exp ((-q) • O₂) :=
    exp_eq_conj_of_expTransform_eq h
  have h2 : NormedSpace.exp V =
      NormedSpace.exp (p • O₁) * NormedSpace.exp (expTransform p O₁ V) *
        NormedSpace.exp ((-p) • O₁) :=
    exp_eq_conj_of_expTransform_eq rfl
  rw [h2, h1]
  simp only [mul_assoc]

end ExpTransformAlgebra

end Papers.arxiv_2401_15732
