module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Arturo Niño, María Camila Ramírez, and Armando Reyes, "A first approach to the Burchnall-Chaundy
theory for quadratic algebras having PBW bases", arXiv:2401.10023 (v1),
https://arxiv.org/abs/2401.10023. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2401.10023/README.md. -/

public import Papers.arxiv_2401_10023.Basic
public import TauCeti.QuantumGroups.QuantumPlane.Basic

import Mathlib.LinearAlgebra.Isomorphisms

/-!
# PBW Bases and Companion Matrices for Special Families of $Q(a, b, c)$

This module establishes the existence and failure of Poincaré-Birkhoff-Witt (PBW) bases
$\{x^m y^n \mid m, n \in \mathbb{N}\}$ for the concrete families of quadratic algebras $Q(a, b, c)$
studied in the paper, together with the lower-right entries of powers of their companion matrices
and generator commutation formulas.

## Main declarations

- `QuadraticSkewAlgebra.companionMatrix_pow_a_zero_zero`,
  `QuadraticSkewAlgebra.companionMatrix_pow_zero_b_zero`,
  `QuadraticSkewAlgebra.companionMatrix_pow_zero_zero_c`,
  `QuadraticSkewAlgebra.companionMatrix_pow_two_a_negOne_c`,
  `QuadraticSkewAlgebra.companionMatrix_pow_even_a_negOne_c`,
  `QuadraticSkewAlgebra.companionMatrix_pow_odd_a_negOne_c`,
  `QuadraticSkewAlgebra.companionMatrix_pow_two_one_negOne_one`,
  `QuadraticSkewAlgebra.companionMatrix_pow_one_negOne_one`: lower-right entries of powers of the
  companion matrix $M = \begin{pmatrix} b & a \\ -c & 1 \end{pmatrix}$.
- `QuadraticSkewAlgebra.quantumPlaneAlgEquiv`,
  `QuadraticSkewAlgebra.hasPBWBasis_zero_b_zero`,
  `QuadraticSkewAlgebra.y_pow_mul_x_pow_zero_b_zero`: algebra isomorphism between $Q(0, b, 0)$ and
  `TauCeti.QuantumPlane b`, yielding its PBW basis and monomial commutation law.
- `QuadraticSkewAlgebra.y_pow_mul_x_pow_a_zero_zero`,
  `QuadraticSkewAlgebra.hasPBWBasis_a_zero_zero`,
  `QuadraticSkewAlgebra.y_mul_x_pow_zero_zero_c`,
  `QuadraticSkewAlgebra.hasPBWBasis_zero_zero_c`: PBW bases and commutation rules for $Q(a, 0, 0)$
  and $Q(0, 0, c)$ via explicit endomorphism representations on `(ℕ × ℕ) →₀ R`.
- `QuadraticSkewAlgebra.smul_y_sq_mul_x_a_negOne_c`,
  `QuadraticSkewAlgebra.y_sq_mul_x_a_negOne_c`,
  `QuadraticSkewAlgebra.y_mul_x_sq_a_negOne_c`,
  `QuadraticSkewAlgebra.y_mul_x_pow_even_a_negOne_c`,
  `QuadraticSkewAlgebra.y_pow_even_mul_x_a_negOne_c`,
  `QuadraticSkewAlgebra.y_mul_x_pow_odd_a_negOne_c`,
  `QuadraticSkewAlgebra.y_pow_odd_mul_x_a_negOne_c`,
  `QuadraticSkewAlgebra.linearIndependent_pbwMonomial_a_negOne_c`,
  `QuadraticSkewAlgebra.hasPBWBasis_a_negOne_c`,
  `QuadraticSkewAlgebra.hasPBWBasis_a_negOne_c_of_ne`: parity commutation rules and PBW basis for
  $Q(a, -1, c)$ when $1 - a c$ is a unit (in particular $a c \neq 1$ over a field).
- `QuadraticSkewAlgebra.y_sq_mul_x_notMem_span_pbwMonomial_one_negOne_one`,
  `QuadraticSkewAlgebra.not_hasPBWBasis_one_negOne_one`: non-PBW counterexample showing that
  $y^2 x \notin \mathrm{span}_R \{x^m y^n\}$ in $Q(1, -1, 1)$ over any nontrivial commutative ring.

## Source correspondence

- Section 2: companion matrix powers, PBW bases for $Q(a, 0, 0)$,
  $Q(0, 0, c)$, and $Q(0, b, 0)$, linear independence of $\{x^m y^n\}$ in $Q(a, -1, c)$, and
  failure of the PBW property for $Q(1, -1, 1)$.
- Subsection 2.1.1: parity commutation rules and PBW basis for $Q(a, -1, c)$
  when $a c \neq 1$.
- Subsection 2.1.2: $y^n x^k = a^n x^{n + k}$ ($k \ge 1$) and PBW basis for
  $Q(a, 0, 0)$.
- Subsection 2.1.3: identification of $Q(0, b, 0)$ with the quantum plane and
  $y^n x^k = b^{k n} x^k y^n$.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_10023

namespace QuadraticSkewAlgebra

/-! ### Lower-right entries of companion matrix powers -/

section CompanionMatrix

variable (R : Type*) [CommRing R]

private theorem companionMatrix_pow_c_zero (a b : R) (l : ℕ) :
    (companionMatrix R a b 0 ^ l) 1 1 = 1 := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two]
    simp [ih]

/-- For $Q(a, 0, 0)$, every power of the companion matrix has lower-right entry $1$. -/
theorem companionMatrix_pow_a_zero_zero (a : R) (l : ℕ) :
    (companionMatrix R a 0 0 ^ l) 1 1 = 1 :=
  companionMatrix_pow_c_zero R a 0 l

/-- For $Q(0, b, 0)$, every power of the companion matrix has lower-right entry $1$. -/
theorem companionMatrix_pow_zero_b_zero (b : R) (l : ℕ) :
    (companionMatrix R 0 b 0 ^ l) 1 1 = 1 :=
  companionMatrix_pow_c_zero R 0 b l

/-- For $Q(0, 0, c)$, every power of the companion matrix has lower-right entry $1$. -/
theorem companionMatrix_pow_zero_zero_c (c : R) (l : ℕ) :
    (companionMatrix R 0 0 c ^ l) 1 1 = 1 := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
    simp [ih]

/-- The square of the companion matrix of $Q(a, -1, c)$ is the scalar matrix $(1 - a c) I_2$. -/
theorem companionMatrix_pow_two_a_negOne_c (a c : R) :
    companionMatrix R a (-1) c ^ 2 = (1 - a * c) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  rw [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Even powers $M^{2 k}$ of the companion matrix of $Q(a, -1, c)$ have lower-right entry
$(1 - a c)^k$. -/
theorem companionMatrix_pow_even_a_negOne_c (a c : R) (k : ℕ) :
    (companionMatrix R a (-1) c ^ (2 * k)) 1 1 = (1 - a * c) ^ k := by
  rw [pow_mul, companionMatrix_pow_two_a_negOne_c, smul_pow, one_pow, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one]

/-- Odd powers $M^{2 k + 1}$ of the companion matrix of $Q(a, -1, c)$ have lower-right entry
$(1 - a c)^k$. -/
theorem companionMatrix_pow_odd_a_negOne_c (a c : R) (k : ℕ) :
    (companionMatrix R a (-1) c ^ (2 * k + 1)) 1 1 = (1 - a * c) ^ k := by
  rw [pow_succ, pow_mul, companionMatrix_pow_two_a_negOne_c, smul_pow, one_pow,
    Matrix.smul_mul, one_mul, Matrix.smul_apply, companionMatrix_one_one, smul_eq_mul, mul_one]

/-- The companion matrix of $Q(1, -1, 1)$ squares to $0$. -/
theorem companionMatrix_pow_two_one_negOne_one :
    companionMatrix R 1 (-1) 1 ^ 2 = 0 := by
  rw [companionMatrix_pow_two_a_negOne_c]
  simp

/-- For every $l \ge 2$, the $l$-th power of the companion matrix of $Q(1, -1, 1)$ has lower-right
entry $0$. -/
theorem companionMatrix_pow_one_negOne_one {l : ℕ} (hl : 2 ≤ l) :
    (companionMatrix R 1 (-1) 1 ^ l) 1 1 = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [pow_add, companionMatrix_pow_two_one_negOne_one, zero_mul, Matrix.zero_apply]

end CompanionMatrix

/-! ### Case $Q(0, b, 0)$ via the quantum plane -/

section QuantumPlaneCase

variable (R : Type*) [CommRing R] (b : R)

private theorem isQuadPair_quantumPlane :
    IsQuadPair (R := R) 0 b 0 (TauCeti.QuantumPlane.y b) (TauCeti.QuantumPlane.x b) := by
  rw [isQuadPair_iff, zero_smul, zero_smul, zero_add, add_zero]
  exact TauCeti.QuantumPlane.x_mul_y b

private theorem y_mul_x_zero_b_zero :
    y R 0 b 0 * x R 0 b 0 = b • (x R 0 b 0 * y R 0 b 0) := by
  simpa using y_mul_x R 0 b 0

/-- Canonical `R`-algebra isomorphism between $Q(0, b, 0)$ and `TauCeti.QuantumPlane b`, sending
$x \mapsto y_{\mathrm{QP}}$ and $y \mapsto x_{\mathrm{QP}}$ to match the defining relation
$y x = b x y$ with the Ore presentation $x_{\mathrm{QP}} y_{\mathrm{QP}} = b y_{\mathrm{QP}}
x_{\mathrm{QP}}$. -/
def quantumPlaneAlgEquiv :
    QuadraticSkewAlgebra R 0 b 0 ≃ₐ[R] TauCeti.QuantumPlane b :=
  AlgEquiv.ofAlgHom
    (lift R 0 b 0 ⟨(TauCeti.QuantumPlane.y b, TauCeti.QuantumPlane.x b),
      isQuadPair_quantumPlane R b⟩)
    (TauCeti.QuantumPlane.lift (y R 0 b 0) (x R 0 b 0) (y_mul_x_zero_b_zero R b))
    (by
      apply TauCeti.QuantumPlane.algHom_ext
      · simp
      · simp)
    (by
      apply algHom_ext
      · simp
      · simp)

@[simp]
theorem quantumPlaneAlgEquiv_x :
    quantumPlaneAlgEquiv R b (x R 0 b 0) = TauCeti.QuantumPlane.y b := by
  simp [quantumPlaneAlgEquiv]

@[simp]
theorem quantumPlaneAlgEquiv_y :
    quantumPlaneAlgEquiv R b (y R 0 b 0) = TauCeti.QuantumPlane.x b := by
  simp [quantumPlaneAlgEquiv]

@[simp]
theorem quantumPlaneAlgEquiv_symm_x :
    (quantumPlaneAlgEquiv R b).symm (TauCeti.QuantumPlane.x b) = y R 0 b 0 := by
  simp [quantumPlaneAlgEquiv]

@[simp]
theorem quantumPlaneAlgEquiv_symm_y :
    (quantumPlaneAlgEquiv R b).symm (TauCeti.QuantumPlane.y b) = x R 0 b 0 := by
  simp [quantumPlaneAlgEquiv]

/-- `quantumPlaneAlgEquiv` identifies the PBW monomial $x^m y^n \in Q(0, b, 0)$ with the canonical
monomial basis element `TauCeti.QuantumPlane.basis b (m, n)`. -/
theorem quantumPlaneAlgEquiv_pbwMonomial (p : ℕ × ℕ) :
    quantumPlaneAlgEquiv R b (pbwMonomial R 0 b 0 p) = TauCeti.QuantumPlane.basis b p := by
  rcases p with ⟨m, n⟩
  rw [pbwMonomial_apply, map_mul, map_pow, map_pow, quantumPlaneAlgEquiv_x,
    quantumPlaneAlgEquiv_y, TauCeti.QuantumPlane.basis_apply]

/-- The quantum plane $Q(0, b, 0)$ admits the PBW basis $\{x^m y^n \mid m, n \in \mathbb{N}\}$
over every commutative ring `R`. -/
theorem hasPBWBasis_zero_b_zero : HasPBWBasis R 0 b 0 := by
  let B : Module.Basis (ℕ × ℕ) R (QuadraticSkewAlgebra R 0 b 0) :=
    (TauCeti.QuantumPlane.basis b).map (quantumPlaneAlgEquiv R b).symm.toLinearEquiv
  have hB : (B : (ℕ × ℕ) → QuadraticSkewAlgebra R 0 b 0) = pbwMonomial R 0 b 0 := by
    funext p
    change (quantumPlaneAlgEquiv R b).symm (TauCeti.QuantumPlane.basis b p) = pbwMonomial R 0 b 0 p
    rw [← quantumPlaneAlgEquiv_pbwMonomial, AlgEquiv.symm_apply_apply]
  rw [hasPBWBasis_iff, ← hB]
  exact ⟨B.linearIndependent, B.span_eq⟩

/-- Monomial commutation formula $y^n x^k = b^{k n} x^k y^n$ in $Q(0, b, 0)$. -/
theorem y_pow_mul_x_pow_zero_b_zero (n k : ℕ) :
    y R 0 b 0 ^ n * x R 0 b 0 ^ k = b ^ (k * n) • (x R 0 b 0 ^ k * y R 0 b 0 ^ n) := by
  apply (quantumPlaneAlgEquiv R b).injective
  rw [map_mul, map_pow, map_pow, map_smul, map_mul, map_pow, map_pow, quantumPlaneAlgEquiv_x,
    quantumPlaneAlgEquiv_y, TauCeti.QuantumPlane.x_pow_mul_y_pow, Nat.mul_comm]

end QuantumPlaneCase

/-! ### Shared endomorphism representation and spanning criteria -/

section OperatorCriteria

variable {R : Type*} [CommRing R]

variable (R) in
private def shiftXOp : Module.End R ((ℕ × ℕ) →₀ R) :=
  (Finsupp.basisSingleOne (R := R) (ι := ℕ × ℕ)).constr R fun mn ↦
    Finsupp.single (mn.1 + 1, mn.2) 1

private theorem shiftXOp_single (m n : ℕ) :
    shiftXOp R (Finsupp.single (m, n) 1) = Finsupp.single (m + 1, n) 1 := by
  change (Finsupp.basisSingleOne (R := R) (ι := ℕ × ℕ)).constr R _
      (Finsupp.basisSingleOne (m, n)) = _
  exact Module.Basis.constr_basis _ _ _ (m, n)

private theorem shiftXOp_pow_single (k m n : ℕ) :
    (shiftXOp R ^ k) (Finsupp.single (m, n) 1) = Finsupp.single (m + k, n) 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, shiftXOp_single, Nat.add_assoc]

private theorem linearIndependent_pbwMonomial_of_quadPair {a b c : R}
    {yOp : Module.End R ((ℕ × ℕ) →₀ R)}
    (hquad : IsQuadPair (R := R) a b c (shiftXOp R) yOp)
    (hy0 : ∀ n : ℕ, yOp (Finsupp.single (0, n) 1) = Finsupp.single (0, n + 1) 1) :
    LinearIndependent R (pbwMonomial R a b c) := by
  let ρ : QuadraticSkewAlgebra R a b c →ₐ[R] Module.End R ((ℕ × ℕ) →₀ R) :=
    lift R a b c ⟨(shiftXOp R, yOp), hquad⟩
  let ev : QuadraticSkewAlgebra R a b c →ₗ[R] ((ℕ × ℕ) →₀ R) :=
    (LinearMap.applyₗ (Finsupp.single (0, 0) (1 : R))).comp ρ.toLinearMap
  have hy_pow : ∀ n : ℕ, (yOp ^ n) (Finsupp.single (0, 0) 1) = Finsupp.single (0, n) 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, hy0]
  have hcomp : ev ∘ pbwMonomial R a b c = Finsupp.basisSingleOne (R := R) (ι := ℕ × ℕ) := by
    funext ⟨m, n⟩
    change (ρ (pbwMonomial R a b c (m, n))) (Finsupp.single (0, 0) 1) = Finsupp.single (m, n) 1
    rw [pbwMonomial_apply, map_mul, map_pow, map_pow, lift_x, lift_y, mul_apply_eq_comp,
      hy_pow, shiftXOp_pow_single, zero_add]
  refine LinearIndependent.of_comp ev ?_
  rw [hcomp]
  exact (Finsupp.basisSingleOne (R := R) (ι := ℕ × ℕ)).linearIndependent

private theorem span_pbwMonomial_eq_top_of_y_mul {a b c : R}
    (hy : ∀ m n : ℕ, y R a b c * pbwMonomial R a b c (m, n) ∈
      Submodule.span R (Set.range (pbwMonomial R a b c))) :
    Submodule.span R (Set.range (pbwMonomial R a b c)) = ⊤ := by
  let S := Submodule.span R (Set.range (pbwMonomial R a b c))
  have hx_mem : ∀ z ∈ S, x R a b c * z ∈ S := by
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨⟨m, n⟩, rfl⟩
      rw [pbwMonomial_apply, ← mul_assoc, ← pow_succ']
      exact Submodule.subset_span ⟨(m + 1, n), rfl⟩
    · rw [mul_zero]
      exact S.zero_mem
    · intro u v _ _ hu hv
      rw [mul_add]
      exact S.add_mem hu hv
    · intro r u _ hu
      rw [mul_smul_comm]
      exact S.smul_mem r hu
  have hy_mem : ∀ z ∈ S, y R a b c * z ∈ S := by
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨⟨m, n⟩, rfl⟩
      exact hy m n
    · rw [mul_zero]
      exact S.zero_mem
    · intro u v _ _ hu hv
      rw [mul_add]
      exact S.add_mem hu hv
    · intro r u _ hu
      rw [mul_smul_comm]
      exact S.smul_mem r hu
  have hu : ∀ (u : QuadraticSkewAlgebra R a b c), ∀ z ∈ S, u * z ∈ S := by
    intro u
    induction u using induction_on with
    | algebraMap_case r =>
      intro z hz
      rw [← Algebra.smul_def]
      exact S.smul_mem r hz
    | x_case => exact hx_mem
    | y_case => exact hy_mem
    | add_case u₁ u₂ h₁ h₂ =>
      intro z hz
      rw [add_mul]
      exact S.add_mem (h₁ z hz) (h₂ z hz)
    | mul_case u₁ u₂ h₁ h₂ =>
      intro z hz
      rw [mul_assoc]
      exact h₁ _ (h₂ z hz)
  have h1 : (1 : QuadraticSkewAlgebra R a b c) ∈ S := by
    have h00 : pbwMonomial R a b c (0, 0) ∈ S := Submodule.subset_span ⟨(0, 0), rfl⟩
    simpa using h00
  rw [eq_top_iff]
  intro u _
  simpa using hu u 1 h1

end OperatorCriteria

/-! ### Case $Q(a, 0, 0)$ -/

section CaseAZeroZero

variable (R : Type*) [CommRing R] (a : R)

private def yOpAZeroZero : Module.End R ((ℕ × ℕ) →₀ R) :=
  (Finsupp.basisSingleOne (R := R) (ι := ℕ × ℕ)).constr R fun mn ↦
    if mn.1 = 0 then Finsupp.single (0, mn.2 + 1) 1 else a • Finsupp.single (mn.1 + 1, mn.2) 1

private theorem yOpAZeroZero_single (m n : ℕ) :
    yOpAZeroZero R a (Finsupp.single (m, n) 1) =
      if m = 0 then Finsupp.single (0, n + 1) 1 else a • Finsupp.single (m + 1, n) 1 := by
  change (Finsupp.basisSingleOne (R := R) (ι := ℕ × ℕ)).constr R _
      (Finsupp.basisSingleOne (m, n)) = _
  exact Module.Basis.constr_basis _ _ _ (m, n)

private theorem isQuadPair_a_zero_zero_ops :
    IsQuadPair (R := R) a 0 0 (shiftXOp R) (yOpAZeroZero R a) := by
  rw [isQuadPair_iff, zero_smul, zero_smul, add_zero, add_zero]
  refine (Finsupp.basisSingleOne (R := R) (ι := ℕ × ℕ)).ext fun ⟨m, n⟩ ↦ ?_
  change (yOpAZeroZero R a * shiftXOp R) (Finsupp.single (m, n) 1) =
    (a • shiftXOp R ^ 2) (Finsupp.single (m, n) 1)
  rw [mul_apply_eq_comp, shiftXOp_single, yOpAZeroZero_single, LinearMap.smul_apply,
    shiftXOp_pow_single]
  simp

/-- In $Q(a, 0, 0)$, the commutation rule $y^n x^k = a^n x^{n + k}$ holds for all $n \ge 0$ and
$k \ge 1$. -/
theorem y_pow_mul_x_pow_a_zero_zero (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    y R a 0 0 ^ n * x R a 0 0 ^ k = a ^ n • x R a 0 0 ^ (n + k) := by
  have hyx : ∀ m : ℕ, 1 ≤ m → y R a 0 0 * x R a 0 0 ^ m = a • x R a 0 0 ^ (1 + m) := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    have hrel : y R a 0 0 * x R a 0 0 = a • x R a 0 0 ^ 2 := by
      simpa using y_mul_x R a 0 0
    have hexp : 2 + d = 1 + (1 + d) := by omega
    rw [pow_add, pow_one, ← mul_assoc, hrel, smul_mul_assoc, ← pow_add, hexp]
  induction n with
  | zero => simp
  | succ n ih =>
    have hexp : 1 + (n + k) = n + 1 + k := by omega
    rw [pow_succ', mul_assoc, ih, mul_smul_comm, hyx (n + k) (by omega), smul_smul, ← pow_succ,
      hexp]

/-- The quadratic algebra $Q(a, 0, 0)$ admits the PBW basis $\{x^m y^n \mid m, n \in \mathbb{N}\}$
over every commutative ring `R`. -/
theorem hasPBWBasis_a_zero_zero : HasPBWBasis R a 0 0 := by
  rw [hasPBWBasis_iff]
  refine ⟨linearIndependent_pbwMonomial_of_quadPair (isQuadPair_a_zero_zero_ops R a)
    (fun n ↦ by simp [yOpAZeroZero_single]),
    span_pbwMonomial_eq_top_of_y_mul fun m n ↦ ?_⟩
  rcases m with _ | m
  · rw [pbwMonomial_apply, pow_zero, one_mul, ← pow_succ']
    have hmem : pbwMonomial R a 0 0 (0, n + 1) ∈
        Submodule.span R (Set.range (pbwMonomial R a 0 0)) :=
      Submodule.subset_span ⟨(0, n + 1), rfl⟩
    simpa using hmem
  · have hmul : y R a 0 0 * x R a 0 0 ^ (m + 1) = a • x R a 0 0 ^ (m + 2) := by
      have h1 := y_pow_mul_x_pow_a_zero_zero R a 1 (k := m + 1) (by omega)
      have hexp : 1 + (m + 1) = m + 2 := by omega
      rwa [pow_one, pow_one, hexp] at h1
    rw [pbwMonomial_apply, ← mul_assoc, hmul, smul_mul_assoc, ← pbwMonomial_apply]
    exact Submodule.smul_mem _ a (Submodule.subset_span ⟨(m + 2, n), rfl⟩)

end CaseAZeroZero

/-! ### Case $Q(0, 0, c)$ -/

section CaseZeroZeroC

variable (R : Type*) [CommRing R] (c : R)

private def yOpZeroZeroC : Module.End R ((ℕ × ℕ) →₀ R) :=
  (Finsupp.basisSingleOne (R := R) (ι := ℕ × ℕ)).constr R fun mn ↦
    c ^ mn.1 • Finsupp.single (0, mn.1 + mn.2 + 1) 1

private theorem yOpZeroZeroC_single (m n : ℕ) :
    yOpZeroZeroC R c (Finsupp.single (m, n) 1) =
      c ^ m • Finsupp.single (0, m + n + 1) 1 := by
  change (Finsupp.basisSingleOne (R := R) (ι := ℕ × ℕ)).constr R _
      (Finsupp.basisSingleOne (m, n)) = _
  exact Module.Basis.constr_basis _ _ _ (m, n)

private theorem isQuadPair_zero_zero_c_ops :
    IsQuadPair (R := R) 0 0 c (shiftXOp R) (yOpZeroZeroC R c) := by
  rw [isQuadPair_iff, zero_smul, zero_smul, zero_add, zero_add]
  refine (Finsupp.basisSingleOne (R := R) (ι := ℕ × ℕ)).ext fun ⟨m, n⟩ ↦ ?_
  change (yOpZeroZeroC R c * shiftXOp R) (Finsupp.single (m, n) 1) =
    (c • yOpZeroZeroC R c ^ 2) (Finsupp.single (m, n) 1)
  rw [mul_apply_eq_comp, shiftXOp_single, yOpZeroZeroC_single, LinearMap.smul_apply, sq,
    mul_apply_eq_comp, yOpZeroZeroC_single, map_smul, yOpZeroZeroC_single, pow_zero, one_smul,
    zero_add, smul_smul, ← pow_succ']
  have hidx : m + 1 + n + 1 = m + n + 1 + 1 := by omega
  rw [hidx]

/-- In $Q(0, 0, c)$, left multiplication by $y$ satisfies $y x^m = c^m y^{m + 1}$ for all
$m \in \mathbb{N}$. -/
theorem y_mul_x_pow_zero_zero_c (m : ℕ) :
    y R 0 0 c * x R 0 0 c ^ m = c ^ m • y R 0 0 c ^ (m + 1) := by
  have hrel : y R 0 0 c * x R 0 0 c = c • y R 0 0 c ^ 2 := by
    simpa using y_mul_x R 0 0 c
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, pow_succ, mul_assoc, hrel, mul_smul_comm,
      smul_smul, ← pow_succ, ← pow_add]

/-- The quadratic algebra $Q(0, 0, c)$ admits the PBW basis $\{x^m y^n \mid m, n \in \mathbb{N}\}$
over every commutative ring `R`. -/
theorem hasPBWBasis_zero_zero_c : HasPBWBasis R 0 0 c := by
  rw [hasPBWBasis_iff]
  refine ⟨linearIndependent_pbwMonomial_of_quadPair (isQuadPair_zero_zero_c_ops R c)
    (fun n ↦ by simp [yOpZeroZeroC_single]),
    span_pbwMonomial_eq_top_of_y_mul fun m n ↦ ?_⟩
  rw [pbwMonomial_apply, ← mul_assoc, y_mul_x_pow_zero_zero_c, smul_mul_assoc, ← pow_add]
  have hmem : pbwMonomial R 0 0 c (0, m + 1 + n) ∈
      Submodule.span R (Set.range (pbwMonomial R 0 0 c)) :=
    Submodule.subset_span ⟨(0, m + 1 + n), rfl⟩
  simpa using Submodule.smul_mem _ (c ^ m) hmem

end CaseZeroZeroC

/-! ### Case $Q(a, -1, c)$ -/

section CaseANegOneC

section Commutation

variable (R : Type*) [CommRing R] (a c : R)

private theorem y_mul_x_add_x_mul_y_a_negOne_c :
    y R a (-1) c * x R a (-1) c + x R a (-1) c * y R a (-1) c =
      a • x R a (-1) c ^ 2 + c • y R a (-1) c ^ 2 := by
  have h := y_mul_x R a (-1) c
  rw [neg_one_smul] at h
  rw [h]
  abel

private theorem y_sq_mul_x_sub_x_mul_y_sq_a_negOne_c :
    y R a (-1) c ^ 2 * x R a (-1) c - x R a (-1) c * y R a (-1) c ^ 2 =
      a • (y R a (-1) c * x R a (-1) c ^ 2 - x R a (-1) c ^ 2 * y R a (-1) c) := by
  let X := x R a (-1) c
  let Y := y R a (-1) c
  have hsum : Y * X + X * Y = a • X ^ 2 + c • Y ^ 2 :=
    y_mul_x_add_x_mul_y_a_negOne_c R a c
  have hlhs : Y * (Y * X + X * Y) - (Y * X + X * Y) * Y = Y ^ 2 * X - X * Y ^ 2 := by
    rw [mul_add, add_mul, ← mul_assoc Y Y X, ← sq, mul_assoc X Y Y, ← sq, ← mul_assoc Y X Y]
    abel
  have hrhs : Y * (a • X ^ 2 + c • Y ^ 2) - (a • X ^ 2 + c • Y ^ 2) * Y =
      a • (Y * X ^ 2 - X ^ 2 * Y) := by
    rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      ← pow_succ', ← pow_succ, add_sub_add_right_eq_sub, ← smul_sub]
  calc
    Y ^ 2 * X - X * Y ^ 2 = Y * (Y * X + X * Y) - (Y * X + X * Y) * Y := hlhs.symm
    _ = Y * (a • X ^ 2 + c • Y ^ 2) - (a • X ^ 2 + c • Y ^ 2) * Y := by rw [hsum]
    _ = a • (Y * X ^ 2 - X ^ 2 * Y) := hrhs

private theorem y_mul_x_sq_sub_x_sq_mul_y_a_negOne_c :
    y R a (-1) c * x R a (-1) c ^ 2 - x R a (-1) c ^ 2 * y R a (-1) c =
      c • (y R a (-1) c ^ 2 * x R a (-1) c - x R a (-1) c * y R a (-1) c ^ 2) := by
  let X := x R a (-1) c
  let Y := y R a (-1) c
  have hsum : Y * X + X * Y = a • X ^ 2 + c • Y ^ 2 :=
    y_mul_x_add_x_mul_y_a_negOne_c R a c
  have hlhs : (Y * X + X * Y) * X - X * (Y * X + X * Y) = Y * X ^ 2 - X ^ 2 * Y := by
    rw [add_mul, mul_add, mul_assoc Y X X, ← sq, ← mul_assoc X X Y, ← sq, ← mul_assoc X Y X]
    abel
  have hrhs : (a • X ^ 2 + c • Y ^ 2) * X - X * (a • X ^ 2 + c • Y ^ 2) =
      c • (Y ^ 2 * X - X * Y ^ 2) := by
    rw [add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
      ← pow_succ, ← pow_succ', add_sub_add_left_eq_sub, ← smul_sub]
  calc
    Y * X ^ 2 - X ^ 2 * Y = (Y * X + X * Y) * X - X * (Y * X + X * Y) := hlhs.symm
    _ = (a • X ^ 2 + c • Y ^ 2) * X - X * (a • X ^ 2 + c • Y ^ 2) := by rw [hsum]
    _ = c • (Y ^ 2 * X - X * Y ^ 2) := hrhs

/-- In $Q(a, -1, c)$ for arbitrary $a, c \in R$, the scalar $(1 - a c)$ equalizes $y^2 x$ and
$x y^2$. -/
theorem smul_y_sq_mul_x_a_negOne_c :
    (1 - a * c) • (y R a (-1) c ^ 2 * x R a (-1) c) =
      (1 - a * c) • (x R a (-1) c * y R a (-1) c ^ 2) := by
  rw [← sub_eq_zero, ← smul_sub, sub_smul, one_smul]
  have h1 := y_sq_mul_x_sub_x_mul_y_sq_a_negOne_c R a c
  have h2 := y_mul_x_sq_sub_x_sq_mul_y_a_negOne_c R a c
  rw [h2, smul_smul] at h1
  rw [← h1, sub_self]

end Commutation

section UnitCommutation

variable {R : Type*} [CommRing R] {a c : R}

/-- In $Q(a, -1, c)$ with $1 - a c$ a unit, $y^2$ commutes with $x$. -/
theorem y_sq_mul_x_a_negOne_c (hac : IsUnit (1 - a * c)) :
    y R a (-1) c ^ 2 * x R a (-1) c = x R a (-1) c * y R a (-1) c ^ 2 := by
  obtain ⟨u, hu⟩ := hac
  have h := smul_y_sq_mul_x_a_negOne_c R a c
  rw [← hu] at h
  have h' := congrArg ((↑u⁻¹ : R) • ·) h
  simpa [smul_smul] using h'

/-- In $Q(a, -1, c)$ with $1 - a c$ a unit, $y$ commutes with $x^2$. -/
theorem y_mul_x_sq_a_negOne_c (hac : IsUnit (1 - a * c)) :
    y R a (-1) c * x R a (-1) c ^ 2 = x R a (-1) c ^ 2 * y R a (-1) c := by
  rw [← sub_eq_zero, y_mul_x_sq_sub_x_sq_mul_y_a_negOne_c, y_sq_mul_x_a_negOne_c hac,
    sub_self, smul_zero]

/-- In $Q(a, -1, c)$ with $1 - a c$ a unit, $y x^k = x^k y$ for every even $k$. -/
theorem y_mul_x_pow_even_a_negOne_c (hac : IsUnit (1 - a * c)) {k : ℕ} (hk : Even k) :
    y R a (-1) c * x R a (-1) c ^ k = x R a (-1) c ^ k * y R a (-1) c := by
  rcases hk with ⟨m, rfl⟩
  rw [← two_mul, pow_mul]
  exact (Commute.pow_right (y_mul_x_sq_a_negOne_c hac) m).eq

/-- In $Q(a, -1, c)$ with $1 - a c$ a unit, $y^k x = x y^k$ for every even $k$. -/
theorem y_pow_even_mul_x_a_negOne_c (hac : IsUnit (1 - a * c)) {k : ℕ} (hk : Even k) :
    y R a (-1) c ^ k * x R a (-1) c = x R a (-1) c * y R a (-1) c ^ k := by
  rcases hk with ⟨m, rfl⟩
  rw [← two_mul, pow_mul]
  exact (Commute.pow_left (y_sq_mul_x_a_negOne_c hac) m).eq

/-- In $Q(a, -1, c)$ with $1 - a c$ a unit, $y x^k = a x^{k + 1} - x^k y + c x^{k - 1} y^2$ for
every odd $k$. -/
theorem y_mul_x_pow_odd_a_negOne_c (hac : IsUnit (1 - a * c)) {k : ℕ} (hk : Odd k) :
    y R a (-1) c * x R a (-1) c ^ k =
      a • x R a (-1) c ^ (k + 1) - x R a (-1) c ^ k * y R a (-1) c +
        c • (x R a (-1) c ^ (k - 1) * y R a (-1) c ^ 2) := by
  rcases hk with ⟨m, rfl⟩
  have hsub : 2 * m + 1 - 1 = 2 * m := by omega
  rw [hsub]
  calc
    y R a (-1) c * x R a (-1) c ^ (2 * m + 1)
        = (y R a (-1) c * x R a (-1) c ^ (2 * m)) * x R a (-1) c := by
          rw [pow_succ, mul_assoc]
    _ = x R a (-1) c ^ (2 * m) * (y R a (-1) c * x R a (-1) c) := by
          rw [y_mul_x_pow_even_a_negOne_c hac (even_two_mul m), mul_assoc]
    _ = x R a (-1) c ^ (2 * m) *
          (a • x R a (-1) c ^ 2 + (-1 : R) • (x R a (-1) c * y R a (-1) c) +
            c • y R a (-1) c ^ 2) := by
          rw [y_mul_x]
    _ = a • x R a (-1) c ^ (2 * m + 1 + 1) - x R a (-1) c ^ (2 * m + 1) * y R a (-1) c +
          c • (x R a (-1) c ^ (2 * m) * y R a (-1) c ^ 2) := by
          rw [mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, neg_one_smul,
            ← pow_add, ← mul_assoc, ← pow_succ, ← sub_eq_add_neg]

/-- In $Q(a, -1, c)$ with $1 - a c$ a unit, $y^k x = a x^2 y^{k - 1} - x y^k + c y^{k + 1}$ for
every odd $k$. -/
theorem y_pow_odd_mul_x_a_negOne_c (hac : IsUnit (1 - a * c)) {k : ℕ} (hk : Odd k) :
    y R a (-1) c ^ k * x R a (-1) c =
      a • (x R a (-1) c ^ 2 * y R a (-1) c ^ (k - 1)) - x R a (-1) c * y R a (-1) c ^ k +
        c • y R a (-1) c ^ (k + 1) := by
  rcases hk with ⟨m, rfl⟩
  have hsub : 2 * m + 1 - 1 = 2 * m := by omega
  rw [hsub]
  calc
    y R a (-1) c ^ (2 * m + 1) * x R a (-1) c
        = y R a (-1) c * (y R a (-1) c ^ (2 * m) * x R a (-1) c) := by
          rw [pow_succ', mul_assoc]
    _ = (y R a (-1) c * x R a (-1) c) * y R a (-1) c ^ (2 * m) := by
          rw [y_pow_even_mul_x_a_negOne_c hac (even_two_mul m), mul_assoc]
    _ = (a • x R a (-1) c ^ 2 + (-1 : R) • (x R a (-1) c * y R a (-1) c) +
          c • y R a (-1) c ^ 2) * y R a (-1) c ^ (2 * m) := by
          rw [y_mul_x]
    _ = a • (x R a (-1) c ^ 2 * y R a (-1) c ^ (2 * m)) -
          x R a (-1) c * y R a (-1) c ^ (2 * m + 1) +
          c • y R a (-1) c ^ (2 * m + 1 + 1) := by
          rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, neg_one_smul,
            mul_assoc (x R a (-1) c), ← pow_succ', ← pow_add, Nat.add_comm 2 (2 * m),
            ← sub_eq_add_neg]

end UnitCommutation

section BasisANegOneC

private def yOpANegOneC (R : Type*) [CommRing R] (a c : R) :
    Module.End R ((ℕ × ℕ) →₀ R) :=
  (Finsupp.basisSingleOne (R := R) (ι := ℕ × ℕ)).constr R fun mn ↦
    if Even mn.1 then
      Finsupp.single (mn.1, mn.2 + 1) 1
    else
      a • Finsupp.single (mn.1 + 1, mn.2) 1 - Finsupp.single (mn.1, mn.2 + 1) 1 +
        c • Finsupp.single (mn.1 - 1, mn.2 + 2) 1

private theorem yOpANegOneC_single {R : Type*} [CommRing R] (a c : R) (m n : ℕ) :
    yOpANegOneC R a c (Finsupp.single (m, n) 1) =
      if Even m then
        Finsupp.single (m, n + 1) 1
      else
        a • Finsupp.single (m + 1, n) 1 - Finsupp.single (m, n + 1) 1 +
          c • Finsupp.single (m - 1, n + 2) 1 := by
  change (Finsupp.basisSingleOne (R := R) (ι := ℕ × ℕ)).constr R _
      (Finsupp.basisSingleOne (m, n)) = _
  exact Module.Basis.constr_basis _ _ _ (m, n)

private theorem isQuadPair_a_negOne_c_ops (R : Type*) [CommRing R] (a c : R) :
    IsQuadPair (R := R) a (-1) c (shiftXOp R) (yOpANegOneC R a c) := by
  rw [isQuadPair_iff]
  refine (Finsupp.basisSingleOne (R := R) (ι := ℕ × ℕ)).ext fun ⟨m, n⟩ ↦ ?_
  change (yOpANegOneC R a c * shiftXOp R) (Finsupp.single (m, n) 1) =
    (a • shiftXOp R ^ 2 + (-1 : R) • (shiftXOp R * yOpANegOneC R a c) +
      c • yOpANegOneC R a c ^ 2) (Finsupp.single (m, n) 1)
  rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, neg_one_smul, sq, sq, mul_apply_eq_comp, mul_apply_eq_comp,
    mul_apply_eq_comp, mul_apply_eq_comp, shiftXOp_single, shiftXOp_single]
  rcases Nat.even_or_odd m with hm | hm
  · have hm1 : ¬ Even (m + 1) := by
      rw [Nat.not_even_iff_odd]
      exact hm.add_odd odd_one
    simp only [yOpANegOneC_single, hm, hm1, ↓reduceIte, shiftXOp_single, Nat.add_sub_cancel]
    abel
  · have hm_not_even : ¬ Even m := Nat.not_even_iff_odd.mpr hm
    rcases hm with ⟨k, rfl⟩
    have hm1 : Even (2 * k + 1 + 1) := ⟨k + 1, by omega⟩
    have hm_sub : Even (2 * k + 1 - 1) := by
      have hsub : 2 * k + 1 - 1 = 2 * k := by omega
      rw [hsub]
      exact even_two_mul k
    have hsub_add : 2 * k + 1 - 1 + 1 = 2 * k + 1 := by omega
    simp only [yOpANegOneC_single, hm_not_even, hm1, ↓reduceIte, map_add, map_sub, map_smul,
      shiftXOp_single, hsub_add]
    simp only [hm_sub, ↓reduceIte, smul_add, smul_sub]
    abel

/-- The ordered monomials $\{x^m y^n \mid m, n \in \mathbb{N}\}$ are `R`-linearly independent in
$Q(a, -1, c)$ for all $a, c \in R$. -/
theorem linearIndependent_pbwMonomial_a_negOne_c (R : Type*) [CommRing R] (a c : R) :
    LinearIndependent R (pbwMonomial R a (-1) c) :=
  linearIndependent_pbwMonomial_of_quadPair (isQuadPair_a_negOne_c_ops R a c)
    (fun n ↦ by simp [yOpANegOneC_single])

/-- Whenever $1 - a c$ is a unit in `R`, the quadratic algebra $Q(a, -1, c)$ admits the PBW basis
$\{x^m y^n \mid m, n \in \mathbb{N}\}$. -/
theorem hasPBWBasis_a_negOne_c {R : Type*} [CommRing R] {a c : R} (hac : IsUnit (1 - a * c)) :
    HasPBWBasis R a (-1) c := by
  let S := Submodule.span R (Set.range (pbwMonomial R a (-1) c))
  rw [hasPBWBasis_iff]
  refine ⟨linearIndependent_pbwMonomial_a_negOne_c R a c,
    span_pbwMonomial_eq_top_of_y_mul fun m n ↦ ?_⟩
  rcases Nat.even_or_odd m with hm | hm
  · rw [pbwMonomial_apply, ← mul_assoc, y_mul_x_pow_even_a_negOne_c hac hm, mul_assoc,
      ← pow_succ', ← pbwMonomial_apply]
    exact Submodule.subset_span ⟨(m, n + 1), rfl⟩
  · rcases hm with ⟨k, rfl⟩
    have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    have hsub : 2 * k + 1 - 1 = 2 * k := by omega
    rw [pbwMonomial_apply, ← mul_assoc, y_mul_x_pow_odd_a_negOne_c hac hodd, hsub, add_mul,
      sub_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc (x R a (-1) c ^ (2 * k + 1)),
      ← pow_succ', mul_assoc (x R a (-1) c ^ (2 * k)), ← pow_add, ← pbwMonomial_apply,
      ← pbwMonomial_apply, ← pbwMonomial_apply]
    exact S.add_mem
      (S.sub_mem (S.smul_mem a (Submodule.subset_span ⟨(2 * k + 2, n), rfl⟩))
        (Submodule.subset_span ⟨(2 * k + 1, n + 1), rfl⟩))
      (S.smul_mem c (Submodule.subset_span ⟨(2 * k, 2 + n), rfl⟩))

/-- Over a field `k`, the quadratic algebra $Q(a, -1, c)$ admits the PBW basis
$\{x^m y^n \mid m, n \in \mathbb{N}\}$ whenever $a c \neq 1$. -/
theorem hasPBWBasis_a_negOne_c_of_ne {k : Type*} [Field k] {a c : k} (hac : a * c ≠ 1) :
    HasPBWBasis k a (-1) c :=
  hasPBWBasis_a_negOne_c (IsUnit.mk0 (1 - a * c) (sub_ne_zero.mpr hac.symm))

end BasisANegOneC

end CaseANegOneC

/-! ### Failure of the PBW property for $Q(1, -1, 1)$ -/

section NonPBWOneNegOneOne

variable (R : Type*) [CommRing R]

private def listIndicator (l : List (Fin 2)) : R :=
  if l = [1, 0, 0] ∨ l = [1, 1, 0] then 1 else 0

private theorem listIndicator_rel (l₁ l₂ : List (Fin 2)) :
    listIndicator R (l₁ ++ [1, 0] ++ l₂) - listIndicator R (l₁ ++ [0, 0] ++ l₂) +
      listIndicator R (l₁ ++ [0, 1] ++ l₂) - listIndicator R (l₁ ++ [1, 1] ++ l₂) = 0 := by
  have hlen : ∀ l : List (Fin 2), 4 ≤ l.length → listIndicator R l = 0 := by
    intro l hl
    rw [listIndicator, ite_eq_right_iff]
    rintro (rfl | rfl) <;> simp at hl
  rcases l₁ with _ | ⟨a₁, _ | ⟨a₂, t₁⟩⟩
  · rcases l₂ with _ | ⟨b₁, _ | ⟨b₂, t₂⟩⟩
    · simp [listIndicator]
    · fin_cases b₁ <;> simp [listIndicator]
    · simp only [List.nil_append, List.cons_append]
      rw [hlen _ (by simp), hlen _ (by simp), hlen _ (by simp), hlen _ (by simp)]
      simp
  · rcases l₂ with _ | ⟨b₁, t₂⟩
    · fin_cases a₁ <;> simp [listIndicator]
    · simp only [List.cons_append, List.nil_append]
      rw [hlen _ (by simp), hlen _ (by simp), hlen _ (by simp), hlen _ (by simp)]
      simp
  · simp only [List.cons_append, List.append_assoc]
    rw [hlen _ (by simp; omega), hlen _ (by simp; omega), hlen _ (by simp; omega),
      hlen _ (by simp; omega)]
    simp

private def monoidAlgFunctional : MonoidAlgebra R (FreeMonoid (Fin 2)) →ₗ[R] R :=
  (MonoidAlgebra.basis (FreeMonoid (Fin 2)) R).constr R fun w ↦ listIndicator R w.toList

private theorem monoidAlgFunctional_single (w : FreeMonoid (Fin 2)) :
    monoidAlgFunctional R (MonoidAlgebra.single w 1) = listIndicator R w.toList := by
  change (MonoidAlgebra.basis (FreeMonoid (Fin 2)) R).constr R _
      (MonoidAlgebra.basis (FreeMonoid (Fin 2)) R w) = _
  exact Module.Basis.constr_basis _ _ _ w

private def toFreeMonoidAlg : FreeAlgebra R (Fin 2) →ₐ[R] MonoidAlgebra R (FreeMonoid (Fin 2)) :=
  FreeAlgebra.lift R fun i ↦ MonoidAlgebra.single (FreeMonoid.of i) 1

private theorem toFreeMonoidAlg_ι (i : Fin 2) :
    toFreeMonoidAlg R (FreeAlgebra.ι R i) = MonoidAlgebra.single (FreeMonoid.of i) 1 :=
  FreeAlgebra.lift_ι_apply _ i

private def freeFunctional : FreeAlgebra R (Fin 2) →ₗ[R] R :=
  (monoidAlgFunctional R).comp (toFreeMonoidAlg R).toLinearMap

private theorem monoidAlgFunctional_mul_rel_mul
    (u v : MonoidAlgebra R (FreeMonoid (Fin 2))) :
    monoidAlgFunctional R
      (u * (MonoidAlgebra.single (FreeMonoid.of 1 * FreeMonoid.of 0) 1 -
        (MonoidAlgebra.single (FreeMonoid.of 0 * FreeMonoid.of 0) 1 -
          MonoidAlgebra.single (FreeMonoid.of 0 * FreeMonoid.of 1) 1 +
          MonoidAlgebra.single (FreeMonoid.of 1 * FreeMonoid.of 1) 1)) * v) = 0 := by
  let r₀ : MonoidAlgebra R (FreeMonoid (Fin 2)) :=
    MonoidAlgebra.single (FreeMonoid.of 1 * FreeMonoid.of 0) 1 -
      (MonoidAlgebra.single (FreeMonoid.of 0 * FreeMonoid.of 0) 1 -
        MonoidAlgebra.single (FreeMonoid.of 0 * FreeMonoid.of 1) 1 +
        MonoidAlgebra.single (FreeMonoid.of 1 * FreeMonoid.of 1) 1)
  have hbilin : ∀ w₁ w₂ : FreeMonoid (Fin 2),
      monoidAlgFunctional R (MonoidAlgebra.single w₁ 1 * r₀ * MonoidAlgebra.single w₂ 1) = 0 := by
    intro w₁ w₂
    simp only [r₀, mul_sub, sub_mul, mul_add, add_mul, MonoidAlgebra.single_mul_single, one_mul,
      map_sub, map_add, monoidAlgFunctional_single, FreeMonoid.toList_mul, FreeMonoid.toList_of]
    have h := listIndicator_rel R w₁.toList w₂.toList
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h ⊢
    rw [← h]
    abel
  let L : MonoidAlgebra R (FreeMonoid (Fin 2)) →ₗ[R]
      MonoidAlgebra R (FreeMonoid (Fin 2)) →ₗ[R] R :=
    { toFun a :=
        { toFun b := monoidAlgFunctional R (a * r₀ * b)
          map_add' b₁ b₂ := by rw [mul_add, map_add]
          map_smul' r b := by rw [mul_smul_comm, map_smul, RingHom.id_apply] }
      map_add' a₁ a₂ := by
        ext b
        simp [add_mul]
      map_smul' r a := by
        ext b
        simp }
  have hL : L = 0 := by
    refine (MonoidAlgebra.basis (FreeMonoid (Fin 2)) R).ext fun w₁ ↦ ?_
    refine (MonoidAlgebra.basis (FreeMonoid (Fin 2)) R).ext fun w₂ ↦ ?_
    simpa [L] using hbilin w₁ w₂
  exact DFunLike.congr_fun (DFunLike.congr_fun hL u) v

private def qHom : FreeAlgebra R (Fin 2) →ₐ[R] QuadraticSkewAlgebra R 1 (-1) 1 :=
  RingQuot.mkAlgHom R (QuadraticSkewAlgebraRel.Rel R 1 (-1) 1)

private theorem qHom_surjective : Function.Surjective (qHom R).toLinearMap :=
  RingQuot.mkAlgHom_surjective R (QuadraticSkewAlgebraRel.Rel R 1 (-1) 1)

private theorem ker_qHom_le_ker_freeFunctional :
    LinearMap.ker (qHom R).toLinearMap ≤ LinearMap.ker (freeFunctional R) := by
  intro z hz
  rw [LinearMap.mem_ker] at hz ⊢
  have hz' : z ∈ RingHom.ker
      (RingQuot.mkAlgHom R (QuadraticSkewAlgebraRel.Rel R 1 (-1) 1) :
        FreeAlgebra R (Fin 2) →+* RingQuot (QuadraticSkewAlgebraRel.Rel R 1 (-1) 1)) := hz
  rw [RingQuot.mkAlgHom_coe, RingQuot.ker_mkRingHom_eq_span, TwoSidedIdeal.mem_asIdeal] at hz'
  suffices h : ∀ u v : FreeAlgebra R (Fin 2), freeFunctional R (u * z * v) = 0 by
    simpa using h 1 1
  refine TwoSidedIdeal.span_induction
    (p := fun x _ ↦ ∀ u v : FreeAlgebra R (Fin 2), freeFunctional R (u * x * v) = 0)
    ?_ ?_ ?_ ?_ ?_ ?_ hz'
  · rintro _ ⟨p, q, hpq, rfl⟩ u v
    rcases hpq
    change monoidAlgFunctional R (toFreeMonoidAlg R (u * _ * v)) = 0
    simp only [map_mul, map_sub, map_add, toFreeMonoidAlg_ι,
      MonoidAlgebra.single_mul_single, one_mul, one_smul, neg_one_smul, ← sub_eq_add_neg]
    exact monoidAlgFunctional_mul_rel_mul R (toFreeMonoidAlg R u) (toFreeMonoidAlg R v)
  · intro u v
    simp
  · intro x₁ x₂ _ _ h₁ h₂ u v
    rw [mul_add, add_mul, map_add, h₁ u v, h₂ u v, add_zero]
  · intro x₁ _ h₁ u v
    rw [mul_neg, neg_mul, map_neg, h₁ u v, neg_zero]
  · intro a x₁ _ h₁ u v
    simpa [mul_assoc] using h₁ (u * a) v
  · intro b x₁ _ h₁ u v
    simpa [mul_assoc] using h₁ u (b * v)

private def quotFunctional : QuadraticSkewAlgebra R 1 (-1) 1 →ₗ[R] R :=
  ((LinearMap.ker (qHom R).toLinearMap).liftQ
    (freeFunctional R) (ker_qHom_le_ker_freeFunctional R)).comp
    (LinearMap.quotKerEquivOfSurjective (qHom R).toLinearMap
      (qHom_surjective R)).symm.toLinearMap

private theorem quotFunctional_qHom (z : FreeAlgebra R (Fin 2)) :
    quotFunctional R (qHom R z) = freeFunctional R z := by
  change (LinearMap.ker (qHom R).toLinearMap).liftQ (freeFunctional R)
    (ker_qHom_le_ker_freeFunctional R)
    ((LinearMap.quotKerEquivOfSurjective (qHom R).toLinearMap
      (qHom_surjective R)).symm ((qHom R).toLinearMap z)) = freeFunctional R z
  rw [(qHom R).toLinearMap.quotKerEquivOfSurjective_symm_apply (qHom_surjective R) z,
    Submodule.liftQ_apply]

private theorem toFreeMonoidAlg_ι_pow (i : Fin 2) (m : ℕ) :
    toFreeMonoidAlg R (FreeAlgebra.ι R i ^ m) =
      MonoidAlgebra.single (FreeMonoid.of i ^ m) 1 := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero, map_one, MonoidAlgebra.one_def]
  | succ m ih =>
    rw [pow_succ, map_mul, ih, toFreeMonoidAlg_ι, MonoidAlgebra.single_mul_single, one_mul,
      ← pow_succ]

private theorem toList_of_pow (i : Fin 2) (m : ℕ) :
    (FreeMonoid.of i ^ m).toList = List.replicate m i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', FreeMonoid.toList_mul, FreeMonoid.toList_of, ih, List.replicate_succ]
    rfl

private theorem quotFunctional_pbwMonomial (p : ℕ × ℕ) :
    quotFunctional R (pbwMonomial R 1 (-1) 1 p) = 0 := by
  rcases p with ⟨m, n⟩
  have hmk : pbwMonomial R 1 (-1) 1 (m, n) =
      qHom R (FreeAlgebra.ι R 0 ^ m * FreeAlgebra.ι R 1 ^ n) := by
    rw [pbwMonomial_apply, map_mul, map_pow, map_pow]
    rfl
  rw [hmk, quotFunctional_qHom]
  change monoidAlgFunctional R
    (toFreeMonoidAlg R (FreeAlgebra.ι R 0 ^ m * FreeAlgebra.ι R 1 ^ n)) = 0
  rw [map_mul, toFreeMonoidAlg_ι_pow, toFreeMonoidAlg_ι_pow, MonoidAlgebra.single_mul_single,
    one_mul, monoidAlgFunctional_single, FreeMonoid.toList_mul, toList_of_pow, toList_of_pow,
    listIndicator]
  rcases m with _ | m
  · simp only [List.replicate_zero, List.nil_append, ite_eq_right_iff]
    rintro (h | h)
    · have hget := congrArg (fun l : List (Fin 2) ↦ l[2]?) h
      have hn : n = 3 := by simpa using congrArg List.length h
      subst hn
      simp at hget
    · have hget := congrArg (fun l : List (Fin 2) ↦ l[2]?) h
      have hn : n = 3 := by simpa using congrArg List.length h
      subst hn
      simp at hget
  · simp [List.replicate_succ]

private theorem quotFunctional_y_sq_mul_x :
    quotFunctional R (y R 1 (-1) 1 ^ 2 * x R 1 (-1) 1) = 1 := by
  have hmk : y R 1 (-1) 1 ^ 2 * x R 1 (-1) 1 =
      qHom R ((FreeAlgebra.ι R 1 * FreeAlgebra.ι R 1) * FreeAlgebra.ι R 0) := by
    rw [sq, map_mul, map_mul]
    rfl
  rw [hmk, quotFunctional_qHom]
  change monoidAlgFunctional R
    (toFreeMonoidAlg R ((FreeAlgebra.ι R 1 * FreeAlgebra.ι R 1) * FreeAlgebra.ι R 0)) = 1
  simp [toFreeMonoidAlg_ι, MonoidAlgebra.single_mul_single, monoidAlgFunctional_single,
    listIndicator]

/-- Over any nontrivial commutative ring `R`, the element $y^2 x \in Q(1, -1, 1)$ does not lie in
the `R`-linear span of the ordered monomials $\{x^m y^n \mid m, n \in \mathbb{N}\}$. -/
theorem y_sq_mul_x_notMem_span_pbwMonomial_one_negOne_one [Nontrivial R] :
    y R 1 (-1) 1 ^ 2 * x R 1 (-1) 1 ∉
      Submodule.span R (Set.range (pbwMonomial R 1 (-1) 1)) := by
  intro hmem
  have hzero : quotFunctional R (y R 1 (-1) 1 ^ 2 * x R 1 (-1) 1) = 0 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨p, rfl⟩
      exact quotFunctional_pbwMonomial R p
    · exact map_zero _
    · intro u v _ _ hu hv
      rw [map_add, hu, hv, add_zero]
    · intro r u _ hu
      rw [map_smul, hu, smul_zero]
  rw [quotFunctional_y_sq_mul_x] at hzero
  exact one_ne_zero hzero

/-- Over any nontrivial commutative ring `R`, the quadratic algebra $Q(1, -1, 1)$ does not admit
$\{x^m y^n \mid m, n \in \mathbb{N}\}$ as a PBW basis. -/
theorem not_hasPBWBasis_one_negOne_one [Nontrivial R] :
    ¬ HasPBWBasis R 1 (-1) 1 := by
  intro hpbw
  rw [hasPBWBasis_iff] at hpbw
  exact y_sq_mul_x_notMem_span_pbwMonomial_one_negOne_one R (hpbw.2.symm ▸ Submodule.mem_top)

end NonPBWOneNegOneOne

end QuadraticSkewAlgebra

end Papers.arxiv_2401_10023
