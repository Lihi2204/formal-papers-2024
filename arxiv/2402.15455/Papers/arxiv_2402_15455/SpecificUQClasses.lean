module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Danchev, Arash Javan, Omid
   Hasanzadeh, Ahmad Moussavi, "Rings with $u-1$ Quasinilpotent for Each Unit $u$",
   arXiv:2402.15455v1, https://arxiv.org/abs/2402.15455, DOI:
   https://doi.org/10.1142/s0219498825502470. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2402_15455.MatrixQuotientEquivs
public import Papers.arxiv_2402_15455.PeriodicToeplitzEquiv
public import Papers.arxiv_2402_15455.StructureAndSemipotent
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

/-!
# Specific Matrix/Quotient UQ Classes: Example 5.2, Corollary 5.3, and Lemma 5.4

This module completes Section 5 of `arXiv:2402.15455v1` (*Rings with $u - 1$ quasinilpotent for
each unit $u$*, by Peter Danchev, Arash Javan, Omid Hasanzadeh, and Ahmad Moussavi), proved under
standard Lean axioms over arbitrary associative unital rings `R`:

1. **Example 5.2**: explicit $4 \times 4$, $3 \times 3$, and $4 \times 4$ matrix subrings
   `example52SubringA`, `example52SubringB`, and `example52SubringC`, matching
   `blockToeplitzSubringT 2 2 R`, `overlapToeplitzSubringS 2 2 R`, and
   `periodicToeplitzSubringU 4 R`,
   along with `example52CEquivTrivSqZeroExt` showing
   $C_4(R) \simeq U_4(R) \simeq T(T(R, R), M_2(R))$ via `Mat2TrivExtBimodule`.
2. **Corollary 5.3**: the subset constructions `nablaA`, `nablaB`, `nablaC` and
   unit characterizations for $A_{n,m}(R)$, $B_{n,m}(R)$ ($n, m \ge 1$), and $C_n(R)$ ($n \ge 2$).
3. **Lemma 5.4**: UQ equivalences `isUQRing_commQuotRingA_iff`, `isUQRing_noncommQuotRingB_iff`
   ($n, m \ge 1$), and `isUQRing_altQuotRingC_iff` ($n \ge 2$), together with degenerate index
   boundary witnesses over $\mathbb{F}_3$.

## Source correspondence

- `main.tex` Section 5 (`arXiv:2402.15455v1`): Example 5.2 (lines 994–1020), $\nabla_I, \nabla_J,
  \nabla_K$ and Corollary 5.3 (`\label{unit}`, lines 1022–1040), and Lemma 5.4 (lines 1044–1052).

## Formalization Notes

- Lemma 5.4 and Corollary 5.3 require $n, m \ge 1$ for $A_{n,m}(R), B_{n,m}(R)$ and $n \ge 2$ for
  $C_n(R)$; degenerate indices yield zero quotient rings that are UQ even over the non-UQ ring
  $\mathbb{F}_3$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2402_15455

private def subringCongr {α : Type*} [Ring α] {K₁ K₂ : Subring α} (h : K₁ = K₂) : K₁ ≃+* K₂ where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun y := ⟨y.1, h.symm ▸ y.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

/-! ### Example 5.2: Low-index matrix subrings and $T(T(R, R), M_2(R))$ -/

section Example52

/-- Explicit $4 \times 4$ matrix template appearing in Example 5.2(1). -/
def example52MatrixA {R : Type*} [Ring R] (a₁ a₂ a₃ : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦
    if i = j then a₁ else if i = 0 ∧ j = 1 then a₂ else if i = 2 ∧ j = 3 then a₃ else 0

theorem example52MatrixA_def {R : Type*} [Ring R] (a₁ a₂ a₃ : R) :
    example52MatrixA a₁ a₂ a₃ = Matrix.of fun i j : Fin 4 ↦
      if i = j then a₁ else if i = 0 ∧ j = 1 then a₂ else if i = 2 ∧ j = 3 then a₃ else 0 := by
  rfl

@[simp]
theorem example52MatrixA_apply {R : Type*} [Ring R] (a₁ a₂ a₃ : R) (i j : Fin 4) :
    example52MatrixA a₁ a₂ a₃ i j =
      if i = j then a₁ else if i = 0 ∧ j = 1 then a₂ else if i = 2 ∧ j = 3 then a₃ else 0 := by
  rfl

/-- The explicit $4 \times 4$ matrix subring of Example 5.2(1). -/
def example52SubringA (R : Type*) [Ring R] : Subring (Matrix (Fin 4) (Fin 4) R) where
  carrier := {M | ∃ a₁ a₂ a₃ : R, M = example52MatrixA a₁ a₂ a₃}
  zero_mem' := ⟨0, 0, 0, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  one_mem' := ⟨1, 0, 0, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  add_mem' := by
    rintro _ _ ⟨a₁, a₂, a₃, rfl⟩ ⟨b₁, b₂, b₃, rfl⟩
    exact ⟨a₁ + b₁, a₂ + b₂, a₃ + b₃, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  neg_mem' := by
    rintro _ ⟨a₁, a₂, a₃, rfl⟩
    exact ⟨-a₁, -a₂, -a₃, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  mul_mem' := by
    rintro _ _ ⟨a₁, a₂, a₃, rfl⟩ ⟨b₁, b₂, b₃, rfl⟩
    refine ⟨a₁ * b₁, a₁ * b₂ + a₂ * b₁, a₁ * b₃ + a₃ * b₁, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

theorem example52SubringA_def (R : Type*) [Ring R] :
    (example52SubringA R : Set (Matrix (Fin 4) (Fin 4) R)) =
      {M | ∃ a₁ a₂ a₃ : R, M = example52MatrixA a₁ a₂ a₃} := by
  rfl

@[simp]
theorem mem_example52SubringA {R : Type*} [Ring R] {M : Matrix (Fin 4) (Fin 4) R} :
    M ∈ example52SubringA R ↔ ∃ a₁ a₂ a₃ : R, M = example52MatrixA a₁ a₂ a₃ := by
  rfl

/-- Equality of $T_{2,2}(R)$ with the explicit $4 \times 4$ subring in Example 5.2(1). -/
theorem blockToeplitzSubringT_two_two_eq_example52SubringA (R : Type*) [Ring R] :
    blockToeplitzSubringT 2 2 R = example52SubringA R := by
  ext M
  rw [mem_blockToeplitzSubringT, mem_example52SubringA]
  constructor
  · rintro ⟨htri, hdiag, hzero, _, _⟩
    refine ⟨M 0 0, M 0 1, M 2 3, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [example52MatrixA_apply]
    · rfl
    · rfl
    · exact hzero 0 2 (by decide) (by decide)
    · exact hzero 0 3 (by decide) (by decide)
    · exact htri (by decide : (0 : Fin 4) < 1)
    · exact hdiag ⟨1, by decide⟩ 0
    · exact hzero 1 2 (by decide) (by decide)
    · exact hzero 1 3 (by decide) (by decide)
    · exact htri (by decide : (0 : Fin 4) < 2)
    · exact htri (by decide : (1 : Fin 4) < 2)
    · exact hdiag ⟨2, by decide⟩ 0
    · rfl
    · exact htri (by decide : (0 : Fin 4) < 3)
    · exact htri (by decide : (1 : Fin 4) < 3)
    · exact htri (by decide : (2 : Fin 4) < 3)
    · exact hdiag ⟨3, by decide⟩ 0
  · rintro ⟨a₁, a₂, a₃, rfl⟩
    refine ⟨fun i j hji ↦ ?_, fun i j ↦ ?_, fun i j hi hj ↦ ?_,
      fun i j i' j' hij hj hi'j' hj' hd ↦ ?_, fun i j i' j' hi hij hi' hi'j' hd ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def]
    · fin_cases i <;> fin_cases j <;> simp
    · fin_cases i <;> fin_cases j <;> simp_all
    · have h1 : i.1 ≤ j.1 := hij; have h2 : i'.1 ≤ j'.1 := hi'j'
      rcases eq_or_ne i j with rfl | hijne
      · have heq : i' = j' := Fin.ext (by omega)
        subst heq; simp
      · have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hijne
        have hi0 : i = 0 := Fin.ext (show i.1 = 0 by omega)
        have hj1 : j = 1 := Fin.ext (show j.1 = 1 by omega)
        have hi0' : i' = 0 := Fin.ext (show i'.1 = 0 by omega)
        have hj1' : j' = 1 := Fin.ext (show j'.1 = 1 by omega)
        subst hi0 hj1 hi0' hj1'; rfl
    · have h1 : i.1 ≤ j.1 := hij; have h2 : i'.1 ≤ j'.1 := hi'j'
      have hj4 : j.1 < 4 := j.isLt; have hj4' : j'.1 < 4 := j'.isLt
      rcases eq_or_ne i j with rfl | hijne
      · have heq : i' = j' := Fin.ext (by omega)
        subst heq; simp
      · have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hijne
        have hi2 : i = 2 := Fin.ext (show i.1 = 2 by omega)
        have hj3 : j = 3 := Fin.ext (show j.1 = 3 by omega)
        have hi2' : i' = 2 := Fin.ext (show i'.1 = 2 by omega)
        have hj3' : j' = 3 := Fin.ext (show j'.1 = 3 by omega)
        subst hi2 hj3 hi2' hj3'; rfl

/-- **Example 5.2(1)**:
$R[x, y \mid x^2 = xy = y^2 = 0] = A_{2,2}(R) \simeq \mathrm{example52SubringA}\,R$. -/
noncomputable def example52AEquiv (R : Type*) [Ring R] :
    CommQuotRingA 2 2 R ≃+* example52SubringA R :=
  (commQuotRingAEquivBlockToeplitzT R).trans
    (subringCongr (blockToeplitzSubringT_two_two_eq_example52SubringA R))

/-- Explicit $3 \times 3$ matrix template appearing in Example 5.2(2). -/
def example52MatrixB {R : Type*} [Ring R] (a₁ a₂ a₃ a₄ : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦
    if i = j then a₁ else
      if i = 0 ∧ j = 1 then a₂ else if i = 0 ∧ j = 2 then a₃ else if i = 1 ∧ j = 2 then a₄ else 0

theorem example52MatrixB_def {R : Type*} [Ring R] (a₁ a₂ a₃ a₄ : R) :
    example52MatrixB a₁ a₂ a₃ a₄ = Matrix.of fun i j : Fin 3 ↦
      if i = j then a₁ else
        if i = 0 ∧ j = 1 then a₂ else
          if i = 0 ∧ j = 2 then a₃ else if i = 1 ∧ j = 2 then a₄ else 0 := by
  rfl

@[simp]
theorem example52MatrixB_apply {R : Type*} [Ring R] (a₁ a₂ a₃ a₄ : R) (i j : Fin 3) :
    example52MatrixB a₁ a₂ a₃ a₄ i j =
      if i = j then a₁ else
        if i = 0 ∧ j = 1 then a₂ else
          if i = 0 ∧ j = 2 then a₃ else if i = 1 ∧ j = 2 then a₄ else 0 := by
  rfl

/-- The explicit $3 \times 3$ matrix subring of Example 5.2(2). -/
def example52SubringB (R : Type*) [Ring R] : Subring (Matrix (Fin 3) (Fin 3) R) where
  carrier := {M | ∃ a₁ a₂ a₃ a₄ : R, M = example52MatrixB a₁ a₂ a₃ a₄}
  zero_mem' := ⟨0, 0, 0, 0, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  one_mem' := ⟨1, 0, 0, 0, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  add_mem' := by
    rintro _ _ ⟨a₁, a₂, a₃, a₄, rfl⟩ ⟨b₁, b₂, b₃, b₄, rfl⟩
    exact ⟨a₁ + b₁, a₂ + b₂, a₃ + b₃, a₄ + b₄, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  neg_mem' := by
    rintro _ ⟨a₁, a₂, a₃, a₄, rfl⟩
    exact ⟨-a₁, -a₂, -a₃, -a₄, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  mul_mem' := by
    rintro _ _ ⟨a₁, a₂, a₃, a₄, rfl⟩ ⟨b₁, b₂, b₃, b₄, rfl⟩
    refine ⟨a₁ * b₁, a₁ * b₂ + a₂ * b₁, a₁ * b₃ + a₂ * b₄ + a₃ * b₁, a₁ * b₄ + a₄ * b₁, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, add_assoc]

theorem example52SubringB_def (R : Type*) [Ring R] :
    (example52SubringB R : Set (Matrix (Fin 3) (Fin 3) R)) =
      {M | ∃ a₁ a₂ a₃ a₄ : R, M = example52MatrixB a₁ a₂ a₃ a₄} := by
  rfl

@[simp]
theorem mem_example52SubringB {R : Type*} [Ring R] {M : Matrix (Fin 3) (Fin 3) R} :
    M ∈ example52SubringB R ↔ ∃ a₁ a₂ a₃ a₄ : R, M = example52MatrixB a₁ a₂ a₃ a₄ := by
  rfl

/-- Equality of $S_{2,2}(R)$ with the explicit $3 \times 3$ subring in Example 5.2(2). -/
theorem overlapToeplitzSubringS_two_two_eq_example52SubringB (R : Type*) [Ring R] :
    overlapToeplitzSubringS 2 2 R = example52SubringB R := by
  ext M
  rw [mem_overlapToeplitzSubringS, mem_example52SubringB]
  constructor
  · rintro ⟨htri, hdiag, _, _⟩
    refine ⟨M 0 0, M 0 1, M 0 2, M 1 2, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [example52MatrixB_apply]
    · rfl
    · rfl
    · rfl
    · exact htri (by decide : (0 : Fin 3) < 1)
    · exact hdiag ⟨1, by decide⟩ 0
    · rfl
    · exact htri (by decide : (0 : Fin 3) < 2)
    · exact htri (by decide : (1 : Fin 3) < 2)
    · exact hdiag ⟨2, by decide⟩ 0
  · rintro ⟨a₁, a₂, a₃, a₄, rfl⟩
    refine ⟨fun i j hji ↦ ?_, fun i j ↦ ?_,
      fun i j i' j' hij hj hi'j' hj' hd ↦ ?_, fun i j i' j' hi hij hi' hi'j' hd ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def]
    · fin_cases i <;> fin_cases j <;> simp
    · have h1 : i.1 ≤ j.1 := hij; have h2 : i'.1 ≤ j'.1 := hi'j'
      rcases eq_or_ne i j with rfl | hijne
      · have heq : i' = j' := Fin.ext (by omega)
        subst heq; simp
      · have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hijne
        have hi0 : i = 0 := Fin.ext (show i.1 = 0 by omega)
        have hj1 : j = 1 := Fin.ext (show j.1 = 1 by omega)
        have hi0' : i' = 0 := Fin.ext (show i'.1 = 0 by omega)
        have hj1' : j' = 1 := Fin.ext (show j'.1 = 1 by omega)
        subst hi0 hj1 hi0' hj1'; rfl
    · have h1 : i.1 ≤ j.1 := hij; have h2 : i'.1 ≤ j'.1 := hi'j'
      have hj3 : j.1 < 3 := j.isLt; have hj3' : j'.1 < 3 := j'.isLt
      rcases eq_or_ne i j with rfl | hijne
      · have heq : i' = j' := Fin.ext (by omega)
        subst heq; simp
      · have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hijne
        have hi1 : i = 1 := Fin.ext (show i.1 = 1 by omega)
        have hj2 : j = 2 := Fin.ext (show j.1 = 2 by omega)
        have hi1' : i' = 1 := Fin.ext (show i'.1 = 1 by omega)
        have hj2' : j' = 2 := Fin.ext (show j'.1 = 2 by omega)
        subst hi1 hj2 hi1' hj2'; rfl

/-- **Example 5.2(2)**: $R\langle x, y \mid x^2 = xy = y^2 = 0\rangle = B_{2,2}(R) \simeq
\mathrm{example52SubringB}\,R$. -/
noncomputable def example52BEquiv (R : Type*) [Ring R] :
    NoncommQuotRingB 2 2 R ≃+* example52SubringB R :=
  (noncommQuotRingBEquivOverlapToeplitzS R).trans
    (subringCongr (overlapToeplitzSubringS_two_two_eq_example52SubringB R))

/-- Explicit $4 \times 4$ matrix template appearing in Example 5.2(3). -/
def example52MatrixC {R : Type*} [Ring R] (a₁ a₂ a₃ a₄ a₅ a₆ : R) :
    Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦
    if i = j then a₁ else
      if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) then a₂ else
        if i = 0 ∧ j = 2 then a₃ else
          if i = 0 ∧ j = 3 then a₄ else
            if i = 1 ∧ j = 2 then a₅ else if i = 1 ∧ j = 3 then a₆ else 0

theorem example52MatrixC_def {R : Type*} [Ring R] (a₁ a₂ a₃ a₄ a₅ a₆ : R) :
    example52MatrixC a₁ a₂ a₃ a₄ a₅ a₆ = Matrix.of fun i j : Fin 4 ↦
      if i = j then a₁ else
        if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) then a₂ else
          if i = 0 ∧ j = 2 then a₃ else
            if i = 0 ∧ j = 3 then a₄ else
              if i = 1 ∧ j = 2 then a₅ else if i = 1 ∧ j = 3 then a₆ else 0 := by
  rfl

@[simp]
theorem example52MatrixC_apply {R : Type*} [Ring R] (a₁ a₂ a₃ a₄ a₅ a₆ : R) (i j : Fin 4) :
    example52MatrixC a₁ a₂ a₃ a₄ a₅ a₆ i j =
      if i = j then a₁ else
        if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) then a₂ else
          if i = 0 ∧ j = 2 then a₃ else
            if i = 0 ∧ j = 3 then a₄ else
              if i = 1 ∧ j = 2 then a₅ else if i = 1 ∧ j = 3 then a₆ else 0 := by
  rfl

/-- The explicit $4 \times 4$ matrix subring of Example 5.2(3). -/
def example52SubringC (R : Type*) [Ring R] : Subring (Matrix (Fin 4) (Fin 4) R) where
  carrier := {M | ∃ a₁ a₂ a₃ a₄ a₅ a₆ : R, M = example52MatrixC a₁ a₂ a₃ a₄ a₅ a₆}
  zero_mem' := ⟨0, 0, 0, 0, 0, 0, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  one_mem' := ⟨1, 0, 0, 0, 0, 0, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  add_mem' := by
    rintro _ _ ⟨a₁, a₂, a₃, a₄, a₅, a₆, rfl⟩ ⟨b₁, b₂, b₃, b₄, b₅, b₆, rfl⟩
    exact ⟨a₁ + b₁, a₂ + b₂, a₃ + b₃, a₄ + b₄, a₅ + b₅, a₆ + b₆,
      by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  neg_mem' := by
    rintro _ ⟨a₁, a₂, a₃, a₄, a₅, a₆, rfl⟩
    exact ⟨-a₁, -a₂, -a₃, -a₄, -a₅, -a₆, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  mul_mem' := by
    rintro _ _ ⟨a₁, a₂, a₃, a₄, a₅, a₆, rfl⟩ ⟨b₁, b₂, b₃, b₄, b₅, b₆, rfl⟩
    refine ⟨a₁ * b₁, a₁ * b₂ + a₂ * b₁,
      a₁ * b₃ + a₂ * b₅ + a₃ * b₁, a₁ * b₄ + a₂ * b₆ + a₃ * b₂ + a₄ * b₁,
      a₁ * b₅ + a₅ * b₁, a₁ * b₆ + a₅ * b₂ + a₆ * b₁, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, add_assoc]

theorem example52SubringC_def (R : Type*) [Ring R] :
    (example52SubringC R : Set (Matrix (Fin 4) (Fin 4) R)) =
      {M | ∃ a₁ a₂ a₃ a₄ a₅ a₆ : R, M = example52MatrixC a₁ a₂ a₃ a₄ a₅ a₆} := by
  rfl

@[simp]
theorem mem_example52SubringC {R : Type*} [Ring R] {M : Matrix (Fin 4) (Fin 4) R} :
    M ∈ example52SubringC R ↔
      ∃ a₁ a₂ a₃ a₄ a₅ a₆ : R, M = example52MatrixC a₁ a₂ a₃ a₄ a₅ a₆ := by
  rfl

/-- Equality of $U_4(R)$ with the explicit $4 \times 4$ subring in Example 5.2(3). -/
theorem periodicToeplitzSubringU_four_eq_example52SubringC (R : Type*) [Ring R] :
    periodicToeplitzSubringU 4 R = example52SubringC R := by
  ext M
  rw [mem_periodicToeplitzSubringU, mem_example52SubringC]
  constructor
  · rintro ⟨htri, hdiag, hper⟩
    refine ⟨M 0 0, M 0 1, M 0 2, M 0 3, M 1 2, M 1 3, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [example52MatrixC_apply]
    · rfl
    · rfl
    · rfl
    · rfl
    · exact htri (by decide : (0 : Fin 4) < 1)
    · exact hdiag ⟨1, by decide⟩ 0
    · rfl
    · rfl
    · exact htri (by decide : (0 : Fin 4) < 2)
    · exact htri (by decide : (1 : Fin 4) < 2)
    · exact hdiag ⟨2, by decide⟩ 0
    · exact hper 2 3 0 1 (by decide) (by decide) rfl rfl
    · exact htri (by decide : (0 : Fin 4) < 3)
    · exact htri (by decide : (1 : Fin 4) < 3)
    · exact htri (by decide : (2 : Fin 4) < 3)
    · exact hdiag ⟨3, by decide⟩ 0
  · rintro ⟨a₁, a₂, a₃, a₄, a₅, a₆, rfl⟩
    refine ⟨fun i j hji ↦ ?_, fun i j ↦ ?_, fun i j i' j' hij hi'j' hd hmod ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def]
    · fin_cases i <;> fin_cases j <;> simp
    · have h1 : i.1 ≤ j.1 := hij; have h2 : i'.1 ≤ j'.1 := hi'j'
      rcases eq_or_ne i j with rfl | hijne
      · have heq : i' = j' := Fin.ext (by omega)
        subst heq; simp
      · have hdiff : j.1 - i.1 = 1 ∨ j.1 - i.1 = 2 ∨ j.1 - i.1 = 3 := by omega
        rcases hdiff with hd1 | hd2 | hd3
        · rcases Nat.mod_two_eq_zero_or_one i.1 with hm0 | hm1
          · fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
              simp_all [Fin.le_iff_val_le_val]
          · have hi1 : i = 1 := Fin.ext (by omega)
            have hj2 : j = 2 := Fin.ext (by omega)
            have hi1' : i' = 1 := Fin.ext (by omega)
            have hj2' : j' = 2 := Fin.ext (by omega)
            subst hi1 hj2 hi1' hj2'; rfl
        · rcases Nat.mod_two_eq_zero_or_one i.1 with hm0 | hm1
          · have hi0 : i = 0 := Fin.ext (by omega)
            have hj2 : j = 2 := Fin.ext (by omega)
            have hi0' : i' = 0 := Fin.ext (by omega)
            have hj2' : j' = 2 := Fin.ext (by omega)
            subst hi0 hj2 hi0' hj2'; rfl
          · have hi1 : i = 1 := Fin.ext (by omega)
            have hj3 : j = 3 := Fin.ext (by omega)
            have hi1' : i' = 1 := Fin.ext (by omega)
            have hj3' : j' = 3 := Fin.ext (by omega)
            subst hi1 hj3 hi1' hj3'; rfl
        · have hi0 : i = 0 := Fin.ext (by omega)
          have hj3 : j = 3 := Fin.ext (by omega)
          have hi0' : i' = 0 := Fin.ext (by omega)
          have hj3' : j' = 3 := Fin.ext (by omega)
          subst hi0 hj3 hi0' hj3'; rfl

/-- **Example 5.2(3) (matrix isomorphism)**:
$R\langle x, y \mid x^2 = xyx = y^2 = 0\rangle = C_4(R) \simeq \mathrm{example52SubringC}\,R$. -/
noncomputable def example52CEquiv (R : Type*) [Ring R] :
    AltQuotRingC 4 R ≃+* example52SubringC R :=
  (altQuotRingCEquivPeriodicToeplitzU (by decide : 2 ≤ 4) R).trans
    (subringCongr (periodicToeplitzSubringU_four_eq_example52SubringC R))

/-- Embedding of $T(R, R)$ into $M_2(R)$ sending $(a_1, a_2)$ to
$\begin{pmatrix} a_1 & a_2 \\ 0 & a_1 \end{pmatrix}$. -/
def trivSqZeroExtToMatrixTwo (R : Type*) [Ring R] :
    TrivSqZeroExt R R →+* Matrix (Fin 2) (Fin 2) R where
  toFun t := Matrix.of fun i j ↦ if i = j then t.fst else if i = 0 ∧ j = 1 then t.snd else 0
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' s t := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, TrivSqZeroExt.snd_mul, add_comm]
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' s t := by ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem trivSqZeroExtToMatrixTwo_apply {R : Type*} [Ring R] (t : TrivSqZeroExt R R)
    (i j : Fin 2) :
    trivSqZeroExtToMatrixTwo R t i j =
      if i = j then t.fst else if i = 0 ∧ j = 1 then t.snd else 0 := by
  rfl

/-- Wrapper around $M_2(R)$ carrying the $(T(R, R), T(R, R))$-bimodule structure via
`trivSqZeroExtToMatrixTwo`. -/
@[ext]
structure Mat2TrivExtBimodule (R : Type*) where
  /-- Underlying $2 \times 2$ matrix in $M_2(R)$. -/
  mat : Matrix (Fin 2) (Fin 2) R

namespace Mat2TrivExtBimodule

instance instZero {R : Type*} [Zero R] : Zero (Mat2TrivExtBimodule R) := ⟨⟨0⟩⟩
instance instAdd {R : Type*} [Add R] : Add (Mat2TrivExtBimodule R) :=
  ⟨fun x y ↦ ⟨x.mat + y.mat⟩⟩
instance instNeg {R : Type*} [Neg R] : Neg (Mat2TrivExtBimodule R) := ⟨fun x ↦ ⟨-x.mat⟩⟩
instance instSub {R : Type*} [Sub R] : Sub (Mat2TrivExtBimodule R) :=
  ⟨fun x y ↦ ⟨x.mat - y.mat⟩⟩

@[simp] theorem zero_mat {R : Type*} [Zero R] : (0 : Mat2TrivExtBimodule R).mat = 0 := by rfl
@[simp] theorem add_mat {R : Type*} [Add R] (x y : Mat2TrivExtBimodule R) :
    (x + y).mat = x.mat + y.mat := by rfl
@[simp] theorem neg_mat {R : Type*} [Neg R] (x : Mat2TrivExtBimodule R) :
    (-x).mat = -x.mat := by rfl
@[simp] theorem sub_mat {R : Type*} [Sub R] (x y : Mat2TrivExtBimodule R) :
    (x - y).mat = x.mat - y.mat := by rfl

instance instAddCommGroup {R : Type*} [AddCommGroup R] :
    AddCommGroup (Mat2TrivExtBimodule R) where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul n x := ⟨n • x.mat⟩
  nsmul_zero _ := by ext; exact zero_smul ℕ _
  nsmul_succ n _ := by ext; exact succ_nsmul _ n
  zsmul n x := ⟨n • x.mat⟩
  zsmul_zero' _ := by ext; exact zero_zsmul _
  zsmul_succ' n _ := by ext; exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by ext; exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  add_comm _ _ := by ext; exact add_comm _ _

instance instSMulLeft {R : Type*} [Ring R] :
    SMul (TrivSqZeroExt R R) (Mat2TrivExtBimodule R) :=
  ⟨fun t x ↦ ⟨trivSqZeroExtToMatrixTwo R t * x.mat⟩⟩

@[simp]
theorem left_smul_mat {R : Type*} [Ring R] (t : TrivSqZeroExt R R)
    (x : Mat2TrivExtBimodule R) :
    (t • x).mat = trivSqZeroExtToMatrixTwo R t * x.mat := by
  rfl

instance instModuleLeft {R : Type*} [Ring R] :
    Module (TrivSqZeroExt R R) (Mat2TrivExtBimodule R) where
  one_smul _ := Mat2TrivExtBimodule.ext (by simp)
  mul_smul _ _ _ := Mat2TrivExtBimodule.ext (by simp [map_mul, Matrix.mul_assoc])
  smul_zero _ := Mat2TrivExtBimodule.ext (by simp)
  smul_add _ _ _ := Mat2TrivExtBimodule.ext (by simp [Matrix.mul_add])
  add_smul _ _ _ := Mat2TrivExtBimodule.ext (by simp [map_add, Matrix.add_mul])
  zero_smul _ := Mat2TrivExtBimodule.ext (by simp)

instance instSMulRight {R : Type*} [Ring R] :
    SMul (TrivSqZeroExt R R)ᵐᵒᵖ (Mat2TrivExtBimodule R) :=
  ⟨fun t x ↦ ⟨x.mat * trivSqZeroExtToMatrixTwo R t.unop⟩⟩

@[simp]
theorem right_smul_mat {R : Type*} [Ring R] (t : (TrivSqZeroExt R R)ᵐᵒᵖ)
    (x : Mat2TrivExtBimodule R) :
    (t • x).mat = x.mat * trivSqZeroExtToMatrixTwo R t.unop := by
  rfl

instance instModuleRight {R : Type*} [Ring R] :
    Module (TrivSqZeroExt R R)ᵐᵒᵖ (Mat2TrivExtBimodule R) where
  one_smul _ := Mat2TrivExtBimodule.ext (by simp)
  mul_smul _ _ _ :=
    Mat2TrivExtBimodule.ext (by simp [MulOpposite.unop_mul, map_mul, Matrix.mul_assoc])
  smul_zero _ := Mat2TrivExtBimodule.ext (by simp)
  smul_add _ _ _ := Mat2TrivExtBimodule.ext (by simp [Matrix.add_mul])
  add_smul _ _ _ :=
    Mat2TrivExtBimodule.ext (by simp [MulOpposite.unop_add, map_add, Matrix.mul_add])
  zero_smul _ := Mat2TrivExtBimodule.ext (by simp)

instance instSMulCommClass {R : Type*} [Ring R] :
    SMulCommClass (TrivSqZeroExt R R) (TrivSqZeroExt R R)ᵐᵒᵖ (Mat2TrivExtBimodule R) where
  smul_comm _ _ _ := Mat2TrivExtBimodule.ext (by simp [Matrix.mul_assoc])

end Mat2TrivExtBimodule

/-- **Example 5.2(3) (trivial extension isomorphism)**:
$\mathrm{example52SubringC}\,R \simeq T(T(R, R), M_2(R))$. -/
def example52SubringCEquivTrivSqZeroExt (R : Type*) [Ring R] :
    example52SubringC R ≃+* TrivSqZeroExt (TrivSqZeroExt R R) (Mat2TrivExtBimodule R) where
  toFun M :=
    TrivSqZeroExt.inl (TrivSqZeroExt.inl (M.1 0 0) + TrivSqZeroExt.inr (M.1 0 1)) +
      TrivSqZeroExt.inr
        ⟨Matrix.of fun i j : Fin 2 ↦ M.1 (if i = 0 then 0 else 1) (if j = 0 then 2 else 3)⟩
  invFun x := ⟨example52MatrixC x.fst.fst x.fst.snd
    (x.snd.mat 0 0) (x.snd.mat 0 1) (x.snd.mat 1 0) (x.snd.mat 1 1),
    ⟨_, _, _, _, _, _, rfl⟩⟩
  left_inv M := by
    rcases M with ⟨M, a₁, a₂, a₃, a₄, a₅, a₆, rfl⟩
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  right_inv x := by
    refine TrivSqZeroExt.ext (TrivSqZeroExt.ext (by simp) (by simp))
      (Mat2TrivExtBimodule.ext (Matrix.ext fun i j ↦ ?_))
    fin_cases i <;> fin_cases j <;> simp
  map_mul' M N := by
    rcases M with ⟨M, a₁, a₂, a₃, a₄, a₅, a₆, rfl⟩
    rcases N with ⟨N, b₁, b₂, b₃, b₄, b₅, b₆, rfl⟩
    refine TrivSqZeroExt.ext (TrivSqZeroExt.ext ?_ ?_)
      (Mat2TrivExtBimodule.ext (Matrix.ext fun i j ↦ ?_))
    · simp [Matrix.mul_apply, Fin.sum_univ_four]
    · simp [Matrix.mul_apply, Fin.sum_univ_four, TrivSqZeroExt.snd_mul, add_comm]
    · fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two, TrivSqZeroExt.snd_mul,
          add_assoc]
  map_add' M N := by
    rcases M with ⟨M, a₁, a₂, a₃, a₄, a₅, a₆, rfl⟩
    rcases N with ⟨N, b₁, b₂, b₃, b₄, b₅, b₆, rfl⟩
    refine TrivSqZeroExt.ext (TrivSqZeroExt.ext (by simp) (by simp))
      (Mat2TrivExtBimodule.ext (Matrix.ext fun i j ↦ ?_))
    fin_cases i <;> fin_cases j <;> simp

/-- **Example 5.2(3) (combined)**:
$R\langle x, y \mid x^2 = xyx = y^2 = 0\rangle = C_4(R) \simeq T(T(R, R), M_2(R))$. -/
noncomputable def example52CEquivTrivSqZeroExt (R : Type*) [Ring R] :
    AltQuotRingC 4 R ≃+* TrivSqZeroExt (TrivSqZeroExt R R) (Mat2TrivExtBimodule R) :=
  (example52CEquiv R).trans (example52SubringCEquivTrivSqZeroExt R)

end Example52

/-! ### Corollary 5.3: Unit sets $\nabla_I$, $\nabla_J$, $\nabla_K$ -/

section Corollary53

/-- The subset $\nabla_I(A_{n,m}(R)) = \{ a + \sum_{i=1}^{n-1} b_i x^i +
\sum_{j=1}^{m-1} c_j y^j \in A_{n,m}(R) \mid a \in I \}$. -/
def nablaA (n m : ℕ) {R : Type*} [Ring R] (I : Set R) : Set (CommQuotRingA n m R) :=
  {z | ∃ (a : R) (b c : ℕ → R), a ∈ I ∧
    z = coeffA n m R a + (∑ i ∈ Finset.Ico 1 n, coeffA n m R (b i) * genXA n m R ^ i) +
      (∑ j ∈ Finset.Ico 1 m, coeffA n m R (c j) * genYA n m R ^ j)}

theorem nablaA_def (n m : ℕ) {R : Type*} [Ring R] (I : Set R) :
    nablaA n m I = {z : CommQuotRingA n m R | ∃ (a : R) (b c : ℕ → R), a ∈ I ∧
      z = coeffA n m R a + (∑ i ∈ Finset.Ico 1 n, coeffA n m R (b i) * genXA n m R ^ i) +
        (∑ j ∈ Finset.Ico 1 m, coeffA n m R (c j) * genYA n m R ^ j)} := by
  rfl

/-- The subset $\nabla_J(B_{n,m}(R)) = \{ \sum_{i=0}^{m-1} \sum_{j=0}^{n-1} a_{i j} y^i x^j
\in B_{n,m}(R) \mid a_{00} \in J \}$. -/
def nablaB (n m : ℕ) {R : Type*} [Ring R] (J : Set R) : Set (NoncommQuotRingB n m R) :=
  {z | ∃ a : ℕ → ℕ → R, a 0 0 ∈ J ∧
    z = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
      coeffB n m R (a i j) * genYB n m R ^ i * genXB n m R ^ j}

theorem nablaB_def (n m : ℕ) {R : Type*} [Ring R] (J : Set R) :
    nablaB n m J = {z : NoncommQuotRingB n m R | ∃ a : ℕ → ℕ → R, a 0 0 ∈ J ∧
      z = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
        coeffB n m R (a i j) * genYB n m R ^ i * genXB n m R ^ j} := by
  rfl

/-- The subset $\nabla_K(C_n(R)) = \{ a + C_n(R) x + C_n(R) y \in C_n(R) \mid a \in K \}$. -/
def nablaC (n : ℕ) {R : Type*} [Ring R] (K : Set R) : Set (AltQuotRingC n R) :=
  {z | ∃ (a : R) (u v : AltQuotRingC n R), a ∈ K ∧
    z = coeffC n R a + u * genXC n R + v * genYC n R}

theorem nablaC_def (n : ℕ) {R : Type*} [Ring R] (K : Set R) :
    nablaC n K = {z : AltQuotRingC n R | ∃ (a : R) (u v : AltQuotRingC n R), a ∈ K ∧
      z = coeffC n R a + u * genXC n R + v * genYC n R} := by
  rfl

/-- Constant-term projection $A_{n,m}(R) \to+* R$ for $n, m \ge 1$. -/
noncomputable def constA (n m : ℕ) [NeZero n] [NeZero m] (R : Type*) [Ring R] :
    CommQuotRingA n m R →+* R :=
  liftA (RingHom.id R) 0 0 (fun _ ↦ Commute.zero_right _) (fun _ ↦ Commute.zero_right _)
    rfl (zero_pow (NeZero.ne n)) (mul_zero 0) (zero_pow (NeZero.ne m))

@[simp]
theorem constA_coeffA {n m : ℕ} [NeZero n] [NeZero m] {R : Type*} [Ring R] (r : R) :
    constA n m R (coeffA n m R r) = r :=
  liftA_coeffA _ _ _ _ _ _ _ _ _ r

@[simp]
theorem constA_genXA {n m : ℕ} [NeZero n] [NeZero m] {R : Type*} [Ring R] :
    constA n m R (genXA n m R) = 0 :=
  liftA_genXA _ _ _ _ _ _ _ _ _

@[simp]
theorem constA_genYA {n m : ℕ} [NeZero n] [NeZero m] {R : Type*} [Ring R] :
    constA n m R (genYA n m R) = 0 :=
  liftA_genYA _ _ _ _ _ _ _ _ _

/-- Constant-term projection $B_{n,m}(R) \to+* R$ for $n, m \ge 1$. -/
noncomputable def constB (n m : ℕ) [NeZero n] [NeZero m] (R : Type*) [Ring R] :
    NoncommQuotRingB n m R →+* R :=
  liftB (RingHom.id R) 0 0 (fun _ ↦ Commute.zero_right _) (fun _ ↦ Commute.zero_right _)
    (zero_pow (NeZero.ne n)) (mul_zero 0) (zero_pow (NeZero.ne m))

@[simp]
theorem constB_coeffB {n m : ℕ} [NeZero n] [NeZero m] {R : Type*} [Ring R] (r : R) :
    constB n m R (coeffB n m R r) = r :=
  liftB_coeffB _ _ _ _ _ _ _ _ r

@[simp]
theorem constB_genXB {n m : ℕ} [NeZero n] [NeZero m] {R : Type*} [Ring R] :
    constB n m R (genXB n m R) = 0 :=
  liftB_genXB _ _ _ _ _ _ _ _

@[simp]
theorem constB_genYB {n m : ℕ} [NeZero n] [NeZero m] {R : Type*} [Ring R] :
    constB n m R (genYB n m R) = 0 :=
  liftB_genYB _ _ _ _ _ _ _ _

/-- Constant-term projection $C_n(R) \to+* R$ for $n \ge 2$. -/
noncomputable def constC {n : ℕ} (hn : 2 ≤ n) (R : Type*) [Ring R] :
    AltQuotRingC n R →+* R :=
  liftC (RingHom.id R) 0 0 (fun _ ↦ Commute.zero_right _) (fun _ ↦ Commute.zero_right _)
    (by simp) (by
      have hpred : n - 1 = (n - 2) + 1 := by omega
      rw [hpred, altProd_succ]; simp) (by simp)

@[simp]
theorem constC_coeffC {n : ℕ} (hn : 2 ≤ n) {R : Type*} [Ring R] (r : R) :
    constC hn R (coeffC n R r) = r :=
  liftC_coeffC _ _ _ _ _ _ _ _ r

@[simp]
theorem constC_genXC {n : ℕ} (hn : 2 ≤ n) {R : Type*} [Ring R] :
    constC hn R (genXC n R) = 0 :=
  liftC_genXC _ _ _ _ _ _ _ _

@[simp]
theorem constC_genYC {n : ℕ} (hn : 2 ≤ n) {R : Type*} [Ring R] :
    constC hn R (genYC n R) = 0 :=
  liftC_genYC _ _ _ _ _ _ _ _

private lemma constA_eq_matrix_zero_zero {n m : ℕ} [NeZero n] [NeZero m] {R : Type*} [Ring R]
    (z : CommQuotRingA n m R) :
    (commQuotRingAEquivBlockToeplitzT R z).1 0 0 = constA n m R z := by
  induction z using commQuotRingA_induction with
  | hcoeff r => simp
  | hadd a b ha hb => simp only [map_add, Subring.coe_add, Matrix.add_apply, ha, hb]
  | hmulX a ha =>
    rw [map_mul, map_mul, constA_genXA, mul_zero, Subring.coe_mul,
      Matrix.mul_apply_diag_of_isUpperTriangular
        (mem_blockToeplitzSubringT.mp (commQuotRingAEquivBlockToeplitzT R a).2).1
        (mem_blockToeplitzSubringT.mp (commQuotRingAEquivBlockToeplitzT R (genXA n m R)).2).1,
      commQuotRingAEquivBlockToeplitzT_genXA, Matrix.of_apply]
    simp
  | hmulY a ha =>
    rw [map_mul, map_mul, constA_genYA, mul_zero, Subring.coe_mul,
      Matrix.mul_apply_diag_of_isUpperTriangular
        (mem_blockToeplitzSubringT.mp (commQuotRingAEquivBlockToeplitzT R a).2).1
        (mem_blockToeplitzSubringT.mp (commQuotRingAEquivBlockToeplitzT R (genYA n m R)).2).1,
      commQuotRingAEquivBlockToeplitzT_genYA, Matrix.of_apply]
    have := NeZero.pos n
    simp [show ¬ n ≤ 0 by omega]

private lemma constB_eq_matrix_zero_zero {n m : ℕ} [NeZero n] [NeZero m] {R : Type*} [Ring R]
    (z : NoncommQuotRingB n m R) :
    (noncommQuotRingBEquivOverlapToeplitzS R z).1
      ⟨0, by have := NeZero.pos m; have := NeZero.pos n; omega⟩
      ⟨0, by have := NeZero.pos m; have := NeZero.pos n; omega⟩ =
      constB n m R z := by
  induction z using noncommQuotRingB_induction with
  | hcoeff r => simp
  | hadd a b ha hb => simp only [map_add, Subring.coe_add, Matrix.add_apply, ha, hb]
  | hmulX a ha =>
    rw [map_mul, map_mul, constB_genXB, mul_zero, Subring.coe_mul,
      Matrix.mul_apply_diag_of_isUpperTriangular
        (mem_overlapToeplitzSubringS.mp (noncommQuotRingBEquivOverlapToeplitzS R a).2).1
        (mem_overlapToeplitzSubringS.mp
          (noncommQuotRingBEquivOverlapToeplitzS R (genXB n m R)).2).1,
      noncommQuotRingBEquivOverlapToeplitzS_genXB, Matrix.of_apply]
    simp
  | hmulY a ha =>
    rw [map_mul, map_mul, constB_genYB, mul_zero, Subring.coe_mul,
      Matrix.mul_apply_diag_of_isUpperTriangular
        (mem_overlapToeplitzSubringS.mp (noncommQuotRingBEquivOverlapToeplitzS R a).2).1
        (mem_overlapToeplitzSubringS.mp
          (noncommQuotRingBEquivOverlapToeplitzS R (genYB n m R)).2).1,
      noncommQuotRingBEquivOverlapToeplitzS_genYB, Matrix.of_apply]
    simp

private lemma constC_eq_matrix_zero_zero {n : ℕ} (hn : 2 ≤ n) [NeZero n] {R : Type*} [Ring R]
    (z : AltQuotRingC n R) :
    (altQuotRingCEquivPeriodicToeplitzU hn R z).1 0 0 = constC hn R z := by
  induction z using altQuotRingC_induction with
  | hcoeff r => simp
  | hadd a b ha hb => simp only [map_add, Subring.coe_add, Matrix.add_apply, ha, hb]
  | hmulX a ha =>
    rw [map_mul, map_mul, constC_genXC, mul_zero, Subring.coe_mul,
      Matrix.mul_apply_diag_of_isUpperTriangular
        (mem_periodicToeplitzSubringU.mp (altQuotRingCEquivPeriodicToeplitzU hn R a).2).1
        (mem_periodicToeplitzSubringU.mp
          (altQuotRingCEquivPeriodicToeplitzU hn R (genXC n R)).2).1,
      altQuotRingCEquivPeriodicToeplitzU_genXC, Matrix.of_apply]
    simp
  | hmulY a ha =>
    rw [map_mul, map_mul, constC_genYC, mul_zero, Subring.coe_mul,
      Matrix.mul_apply_diag_of_isUpperTriangular
        (mem_periodicToeplitzSubringU.mp (altQuotRingCEquivPeriodicToeplitzU hn R a).2).1
        (mem_periodicToeplitzSubringU.mp
          (altQuotRingCEquivPeriodicToeplitzU hn R (genYC n R)).2).1,
      altQuotRingCEquivPeriodicToeplitzU_genYC, Matrix.of_apply]
    simp

private lemma exists_normalFormA {n m : ℕ} [NeZero n] [NeZero m] {R : Type*} [Ring R]
    (z : CommQuotRingA n m R) :
    ∃ (a : R) (b c : ℕ → R),
      z = coeffA n m R a + (∑ i ∈ Finset.Ico 1 n, coeffA n m R (b i) * genXA n m R ^ i) +
        (∑ j ∈ Finset.Ico 1 m, coeffA n m R (c j) * genYA n m R ^ j) := by
  induction z using commQuotRingA_induction with
  | hcoeff r =>
    refine ⟨r, 0, 0, ?_⟩
    simp
  | hadd x y hx hy =>
    rcases hx with ⟨a₁, b₁, c₁, rfl⟩
    rcases hy with ⟨a₂, b₂, c₂, rfl⟩
    refine ⟨a₁ + a₂, fun i ↦ b₁ i + b₂ i, fun j ↦ c₁ j + c₂ j, ?_⟩
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    abel
  | hmulX x hx =>
    rcases hx with ⟨a, b, c, rfl⟩
    have hn : 1 ≤ n := NeZero.pos n
    have hYsum : (∑ j ∈ Finset.Ico 1 m, coeffA n m R (c j) * genYA n m R ^ j) * genXA n m R =
        0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Ico.mp hj).1
      rw [pow_succ, mul_assoc, mul_assoc, genYA_mul_genXA, mul_zero, mul_zero]
    have hXsum : (coeffA n m R a +
        ∑ i ∈ Finset.Ico 1 n, coeffA n m R (b i) * genXA n m R ^ i) * genXA n m R =
        ∑ i ∈ Finset.Ico 1 n,
          coeffA n m R (if i = 1 then a else b (i - 1)) * genXA n m R ^ i := by
      rw [add_mul, Finset.sum_mul]
      have hterm : ∀ i ∈ Finset.Ico 1 n,
          coeffA n m R (b i) * genXA n m R ^ i * genXA n m R =
            if i + 1 < n then coeffA n m R (b i) * genXA n m R ^ (i + 1) else 0 := fun i _ ↦ by
        rw [mul_assoc, ← pow_succ]
        split_ifs with hlt
        · rfl
        · have hi : i + 1 ≤ n := by
            have := Finset.mem_Ico.mp ‹i ∈ Finset.Ico 1 n›; omega
          have heq : i + 1 = n := by omega
          rw [heq, genXA_pow, mul_zero]
      rw [Finset.sum_congr rfl hterm]
      rcases eq_or_ne n 1 with rfl | hn1
      · have hX0 : genXA 1 m R = 0 := by simpa using (genXA_pow (n := 1) (m := m) (R := R))
        simp [hX0]
      · have h2n : 2 ≤ n := by omega
        have hIco : Finset.Ico 1 n = insert 1 (Finset.Ico 2 n) := by
          ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hsplit : Finset.Ico 1 n = insert (n - 1) (Finset.Ico 1 (n - 1)) := by
          ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        conv_rhs => rw [hIco, Finset.sum_insert (by simp)]
        conv_lhs => rw [hsplit, Finset.sum_insert (by simp)]
        simp only [↓reduceIte, pow_one, show ¬ (n - 1 + 1 < n) by omega, zero_add]
        congr 1
        symm
        calc
          ∑ i ∈ Finset.Ico 2 n,
              coeffA n m R (if i = 1 then a else b (i - 1)) * genXA n m R ^ i
              = ∑ i ∈ Finset.Ico 2 n, coeffA n m R (b (i - 1)) * genXA n m R ^ i := by
                refine Finset.sum_congr rfl fun i hi ↦ ?_
                have hi2 : i ≠ 1 := by have := (Finset.mem_Ico.mp hi).1; omega
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi2]
          _ = ∑ i ∈ Finset.Ico 1 (n - 1), coeffA n m R (b i) * genXA n m R ^ (i + 1) := by
                refine Finset.sum_bij (fun i _ ↦ i - 1)
                  (fun i hi ↦ Finset.mem_Ico.mpr
                    ⟨by have := (Finset.mem_Ico.mp hi).1; omega,
                     by have := (Finset.mem_Ico.mp hi).2; omega⟩)
                  (fun i₁ hi₁ i₂ hi₂ heq ↦ by
                    have := (Finset.mem_Ico.mp hi₁).1
                    have := (Finset.mem_Ico.mp hi₂).1; omega)
                  (fun j hj ↦ ⟨j + 1, Finset.mem_Ico.mpr
                    ⟨by have := (Finset.mem_Ico.mp hj).1; omega,
                     by have := (Finset.mem_Ico.mp hj).2; omega⟩, by omega⟩)
                  (fun i hi ↦ by
                    have hi1 : 1 ≤ i := by have := (Finset.mem_Ico.mp hi).1; omega
                    rw [Nat.sub_add_cancel hi1])
          _ = ∑ i ∈ Finset.Ico 1 (n - 1),
                if i + 1 < n then coeffA n m R (b i) * genXA n m R ^ (i + 1) else 0 := by
                refine Finset.sum_congr rfl fun i hi ↦ ?_
                have hlt : i + 1 < n := by have := (Finset.mem_Ico.mp hi).2; omega
                exact (ite_eq_left_iff.mpr fun h ↦ absurd hlt h).symm
    refine ⟨0, fun i ↦ if i = 1 then a else b (i - 1), 0, ?_⟩
    rw [map_zero, zero_add]
    have hx_eq : (coeffA n m R a +
        ∑ i ∈ Finset.Ico 1 n, coeffA n m R (b i) * genXA n m R ^ i +
        ∑ j ∈ Finset.Ico 1 m, coeffA n m R (c j) * genYA n m R ^ j) * genXA n m R =
        (coeffA n m R a + ∑ i ∈ Finset.Ico 1 n, coeffA n m R (b i) * genXA n m R ^ i) *
          genXA n m R := by
      rw [add_mul, hYsum, add_zero]
    rw [hx_eq, hXsum]
    simp
  | hmulY x hx =>
    rcases hx with ⟨a, b, c, rfl⟩
    have hm : 1 ≤ m := NeZero.pos m
    have hXsum : (∑ i ∈ Finset.Ico 1 n, coeffA n m R (b i) * genXA n m R ^ i) * genYA n m R =
        0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Ico.mp hi).1
      rw [pow_succ, mul_assoc, mul_assoc, genXA_mul_genYA, mul_zero, mul_zero]
    have hYsum : (coeffA n m R a +
        ∑ j ∈ Finset.Ico 1 m, coeffA n m R (c j) * genYA n m R ^ j) * genYA n m R =
        ∑ j ∈ Finset.Ico 1 m,
          coeffA n m R (if j = 1 then a else c (j - 1)) * genYA n m R ^ j := by
      rw [add_mul, Finset.sum_mul]
      have hterm : ∀ j ∈ Finset.Ico 1 m,
          coeffA n m R (c j) * genYA n m R ^ j * genYA n m R =
            if j + 1 < m then coeffA n m R (c j) * genYA n m R ^ (j + 1) else 0 := fun j _ ↦ by
        rw [mul_assoc, ← pow_succ]
        split_ifs with hlt
        · rfl
        · have hj : j + 1 ≤ m := by
            have := Finset.mem_Ico.mp ‹j ∈ Finset.Ico 1 m›; omega
          have heq : j + 1 = m := by omega
          rw [heq, genYA_pow, mul_zero]
      rw [Finset.sum_congr rfl hterm]
      rcases eq_or_ne m 1 with rfl | hm1
      · have hY0 : genYA n 1 R = 0 := by simpa using (genYA_pow (n := n) (m := 1) (R := R))
        simp [hY0]
      · have h2m : 2 ≤ m := by omega
        have hIco : Finset.Ico 1 m = insert 1 (Finset.Ico 2 m) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hsplit : Finset.Ico 1 m = insert (m - 1) (Finset.Ico 1 (m - 1)) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        conv_rhs => rw [hIco, Finset.sum_insert (by simp)]
        conv_lhs => rw [hsplit, Finset.sum_insert (by simp)]
        simp only [↓reduceIte, pow_one, show ¬ (m - 1 + 1 < m) by omega, zero_add]
        congr 1
        symm
        calc
          ∑ j ∈ Finset.Ico 2 m,
              coeffA n m R (if j = 1 then a else c (j - 1)) * genYA n m R ^ j
              = ∑ j ∈ Finset.Ico 2 m, coeffA n m R (c (j - 1)) * genYA n m R ^ j := by
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                have hj2 : j ≠ 1 := by have := (Finset.mem_Ico.mp hj).1; omega
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj2]
          _ = ∑ j ∈ Finset.Ico 1 (m - 1), coeffA n m R (c j) * genYA n m R ^ (j + 1) := by
                refine Finset.sum_bij (fun j _ ↦ j - 1)
                  (fun j hj ↦ Finset.mem_Ico.mpr
                    ⟨by have := (Finset.mem_Ico.mp hj).1; omega,
                     by have := (Finset.mem_Ico.mp hj).2; omega⟩)
                  (fun j₁ hj₁ j₂ hj₂ heq ↦ by
                    have := (Finset.mem_Ico.mp hj₁).1
                    have := (Finset.mem_Ico.mp hj₂).1; omega)
                  (fun l hl ↦ ⟨l + 1, Finset.mem_Ico.mpr
                    ⟨by have := (Finset.mem_Ico.mp hl).1; omega,
                     by have := (Finset.mem_Ico.mp hl).2; omega⟩, by omega⟩)
                  (fun j hj ↦ by
                    have hj1 : 1 ≤ j := by have := (Finset.mem_Ico.mp hj).1; omega
                    rw [Nat.sub_add_cancel hj1])
          _ = ∑ j ∈ Finset.Ico 1 (m - 1),
                if j + 1 < m then coeffA n m R (c j) * genYA n m R ^ (j + 1) else 0 := by
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                have hlt : j + 1 < m := by have := (Finset.mem_Ico.mp hj).2; omega
                exact (ite_eq_left_iff.mpr fun h ↦ absurd hlt h).symm
    refine ⟨0, 0, fun j ↦ if j = 1 then a else c (j - 1), ?_⟩
    rw [map_zero, zero_add]
    have hx_eq : (coeffA n m R a +
        ∑ i ∈ Finset.Ico 1 n, coeffA n m R (b i) * genXA n m R ^ i +
        ∑ j ∈ Finset.Ico 1 m, coeffA n m R (c j) * genYA n m R ^ j) * genYA n m R =
        (coeffA n m R a + ∑ j ∈ Finset.Ico 1 m, coeffA n m R (c j) * genYA n m R ^ j) *
          genYA n m R := by
      calc
        _ = (coeffA n m R a +
                ∑ i ∈ Finset.Ico 1 n, coeffA n m R (b i) * genXA n m R ^ i) * genYA n m R +
              (∑ j ∈ Finset.Ico 1 m, coeffA n m R (c j) * genYA n m R ^ j) * genYA n m R :=
          add_mul _ _ _
        _ = coeffA n m R a * genYA n m R +
              (∑ j ∈ Finset.Ico 1 m, coeffA n m R (c j) * genYA n m R ^ j) * genYA n m R := by
          rw [add_mul, hXsum, add_zero]
        _ = _ := (add_mul _ _ _).symm
    rw [hx_eq, hYsum]
    simp

private lemma exists_normalFormB {n m : ℕ} [NeZero n] [NeZero m] {R : Type*} [Ring R]
    (z : NoncommQuotRingB n m R) :
    ∃ a : ℕ → ℕ → R, z = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
      coeffB n m R (a i j) * genYB n m R ^ i * genXB n m R ^ j := by
  induction z using noncommQuotRingB_induction with
  | hcoeff r =>
    refine ⟨fun i j ↦ if i = 0 ∧ j = 0 then r else 0, ?_⟩
    have hm := NeZero.pos m; have hn := NeZero.pos n
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj; simp [hj]
      · intro h0; exact (h0 (Finset.mem_range.mpr hn)).elim
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
    · intro h0; exact (h0 (Finset.mem_range.mpr hm)).elim
  | hadd x y hx hy =>
    rcases hx with ⟨a, rfl⟩
    rcases hy with ⟨b, rfl⟩
    refine ⟨fun i j ↦ a i j + b i j, ?_⟩
    simp only [map_add, add_mul, Finset.sum_add_distrib]
  | hmulX x hx =>
    rcases hx with ⟨a, rfl⟩
    refine ⟨fun i j ↦ if j = 0 then 0 else a i (j - 1), ?_⟩
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    have hterm : ∀ j ∈ Finset.range n,
        coeffB n m R (a i j) * genYB n m R ^ i * genXB n m R ^ j * genXB n m R =
          if j + 1 < n then
            coeffB n m R (a i j) * genYB n m R ^ i * genXB n m R ^ (j + 1) else 0 :=
      fun j hj ↦ by
        rw [mul_assoc _ (genXB n m R ^ j), ← pow_succ]
        split_ifs with hlt
        · rfl
        · have hjlt : j < n := Finset.mem_range.mp hj
          have heq : j + 1 = n := by omega
          rw [heq, genXB_pow, mul_zero]
    rw [Finset.sum_congr rfl hterm]
    obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    symm
    rw [hn']
    conv_lhs => rw [Finset.sum_range_succ']
    conv_rhs => rw [Finset.sum_range_succ]
    simp only [↓reduceIte, map_zero, zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, Nat.add_sub_cancel, lt_self_iff_false]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j + 1 < n' + 1 := by have := Finset.mem_range.mp hj; omega
    simp [hjlt]
  | hmulY x hx =>
    rcases hx with ⟨a, rfl⟩
    refine ⟨fun i j ↦ if i ≠ 0 ∧ j = 0 then a (i - 1) 0 else 0, ?_⟩
    rw [Finset.sum_mul]
    have hm := NeZero.pos m; have hn := NeZero.pos n
    have hinner : ∀ i ∈ Finset.range m,
        (∑ j ∈ Finset.range n,
          coeffB n m R (a i j) * genYB n m R ^ i * genXB n m R ^ j) * genYB n m R =
          if i + 1 < m then
            coeffB n m R (a i 0) * genYB n m R ^ (i + 1) else 0 := fun i hi ↦ by
      rw [Finset.sum_mul, Finset.sum_eq_single 0]
      · rw [pow_zero, mul_one, mul_assoc, ← pow_succ]
        split_ifs with hlt
        · rfl
        · have hilt : i < m := Finset.mem_range.mp hi
          have heq : i + 1 = m := by omega
          rw [heq, genYB_pow, mul_zero]
      · intro j _ hj
        obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hj)
        simp only [pow_succ, mul_assoc, genXB_mul_genYB, mul_zero]
      · intro h0; exact (h0 (Finset.mem_range.mpr hn)).elim
    rw [Finset.sum_congr rfl hinner]
    have hrhs : ∀ i ∈ Finset.range m,
        (∑ j ∈ Finset.range n,
          coeffB n m R (if i ≠ 0 ∧ j = 0 then a (i - 1) 0 else 0) *
            genYB n m R ^ i * genXB n m R ^ j) =
          if i ≠ 0 then coeffB n m R (a (i - 1) 0) * genYB n m R ^ i else 0 := fun i _ ↦ by
      by_cases hi0 : i = 0
      · simp only [hi0, ne_eq, not_true_eq_false, false_and, ↓reduceIte, map_zero, zero_mul,
          Finset.sum_const_zero]
      · rw [Finset.sum_eq_single 0]
        · simp [hi0]
        · intro j _ hj; simp [hj]
        · intro h0; exact (h0 (Finset.mem_range.mpr hn)).elim
    rw [Finset.sum_congr rfl hrhs]
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
    symm
    rw [hm']
    conv_lhs => rw [Finset.sum_range_succ']
    conv_rhs => rw [Finset.sum_range_succ]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, not_false_eq_true, Nat.add_sub_cancel, lt_self_iff_false]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hilt : i + 1 < m' + 1 := by have := Finset.mem_range.mp hi; omega
    simp [hilt]

private lemma exists_normalFormC (n : ℕ) {R : Type*} [Ring R] (z : AltQuotRingC n R) :
    ∃ (a : R) (u v : AltQuotRingC n R), z = coeffC n R a + u * genXC n R + v * genYC n R := by
  induction z using altQuotRingC_induction with
  | hcoeff r => exact ⟨r, 0, 0, by simp⟩
  | hadd x y hx hy =>
    rcases hx with ⟨a₁, u₁, v₁, rfl⟩
    rcases hy with ⟨a₂, u₂, v₂, rfl⟩
    refine ⟨a₁ + a₂, u₁ + u₂, v₁ + v₂, ?_⟩
    simp only [map_add, add_mul]
    abel
  | hmulX x hx => exact ⟨0, x, 0, by simp⟩
  | hmulY x hx => exact ⟨0, 0, x, by simp⟩

/-- Membership characterization for $\nabla_I(A_{n,m}(R))$ when $n, m \ge 1$. -/
theorem mem_nablaA_iff {n m : ℕ} [NeZero n] [NeZero m] {R : Type*} [Ring R]
    {I : Set R} {z : CommQuotRingA n m R} :
    z ∈ nablaA n m I ↔ constA n m R z ∈ I := by
  constructor
  · rintro ⟨a, b, c, ha, rfl⟩
    have hX0 : constA n m R (∑ i ∈ Finset.Ico 1 n, coeffA n m R (b i) * genXA n m R ^ i) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi1 : i ≠ 0 := by have := (Finset.mem_Ico.mp hi).1; omega
      simp [zero_pow hi1]
    have hY0 : constA n m R (∑ j ∈ Finset.Ico 1 m, coeffA n m R (c j) * genYA n m R ^ j) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj1 : j ≠ 0 := by have := (Finset.mem_Ico.mp hj).1; omega
      simp [zero_pow hj1]
    simpa [map_add, constA_coeffA, hX0, hY0] using ha
  · intro hz
    rcases exists_normalFormA z with ⟨a, b, c, rfl⟩
    have ha : constA n m R (coeffA n m R a +
        (∑ i ∈ Finset.Ico 1 n, coeffA n m R (b i) * genXA n m R ^ i) +
        (∑ j ∈ Finset.Ico 1 m, coeffA n m R (c j) * genYA n m R ^ j)) = a := by
      rw [map_add, map_add, constA_coeffA, map_sum, map_sum]
      have hX0 : (∑ i ∈ Finset.Ico 1 n, constA n m R (coeffA n m R (b i) * genXA n m R ^ i)) =
          0 := Finset.sum_eq_zero fun i hi ↦ by
        have hi1 : i ≠ 0 := by have := (Finset.mem_Ico.mp hi).1; omega
        simp [zero_pow hi1]
      have hY0 : (∑ j ∈ Finset.Ico 1 m, constA n m R (coeffA n m R (c j) * genYA n m R ^ j)) =
          0 := Finset.sum_eq_zero fun j hj ↦ by
        have hj1 : j ≠ 0 := by have := (Finset.mem_Ico.mp hj).1; omega
        simp [zero_pow hj1]
      rw [hX0, hY0, add_zero, add_zero]
    exact ⟨a, b, c, ha ▸ hz, rfl⟩

/-- Membership characterization for $\nabla_J(B_{n,m}(R))$ when $n, m \ge 1$. -/
theorem mem_nablaB_iff {n m : ℕ} [NeZero n] [NeZero m] {R : Type*} [Ring R]
    {J : Set R} {z : NoncommQuotRingB n m R} :
    z ∈ nablaB n m J ↔ constB n m R z ∈ J := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    have hm := NeZero.pos m; have hn := NeZero.pos n
    have hconst : constB n m R (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
        coeffB n m R (a i j) * genYB n m R ^ i * genXB n m R ^ j) = a 0 0 := by
      rw [map_sum, Finset.sum_eq_single 0]
      · rw [map_sum, Finset.sum_eq_single 0]
        · simp
        · intro j _ hj; simp [zero_pow hj]
        · intro h0; exact (h0 (Finset.mem_range.mpr hn)).elim
      · intro i _ hi
        rw [map_sum]
        exact Finset.sum_eq_zero fun j _ ↦ by simp [zero_pow hi]
      · intro h0; exact (h0 (Finset.mem_range.mpr hm)).elim
    rwa [hconst]
  · intro hz
    rcases exists_normalFormB z with ⟨a, rfl⟩
    have hm := NeZero.pos m; have hn := NeZero.pos n
    have ha : constB n m R (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
        coeffB n m R (a i j) * genYB n m R ^ i * genXB n m R ^ j) = a 0 0 := by
      rw [map_sum, Finset.sum_eq_single 0]
      · rw [map_sum, Finset.sum_eq_single 0]
        · simp
        · intro j _ hj; simp [zero_pow hj]
        · intro h0; exact (h0 (Finset.mem_range.mpr hn)).elim
      · intro i _ hi
        rw [map_sum]
        exact Finset.sum_eq_zero fun j _ ↦ by simp [zero_pow hi]
      · intro h0; exact (h0 (Finset.mem_range.mpr hm)).elim
    exact ⟨a, ha ▸ hz, rfl⟩

/-- Membership characterization for $\nabla_K(C_n(R))$ when $n \ge 2$. -/
theorem mem_nablaC_iff {n : ℕ} (hn : 2 ≤ n) {R : Type*} [Ring R]
    {K : Set R} {z : AltQuotRingC n R} :
    z ∈ nablaC n K ↔ constC hn R z ∈ K := by
  constructor
  · rintro ⟨a, u, v, ha, rfl⟩
    simpa [map_add, map_mul, constC_coeffC, constC_genXC, constC_genYC] using ha
  · intro hz
    rcases exists_normalFormC n z with ⟨a, u, v, rfl⟩
    have ha : constC hn R (coeffC n R a + u * genXC n R + v * genYC n R) = a := by
      simp [map_add, map_mul]
    exact ⟨a, u, v, ha ▸ hz, rfl⟩

/-- **Corollary 5.3(1)**: for $n, m \ge 1$,
$U(A_{n,m}(R)) = \nabla_{U(R)}(A_{n,m}(R))$. -/
theorem setOf_isUnit_commQuotRingA {n m : ℕ} [NeZero n] [NeZero m] (R : Type*) [Ring R] :
    {z : CommQuotRingA n m R | IsUnit z} = nablaA n m {r : R | IsUnit r} := by
  ext z
  simp only [Set.mem_ofPred_eq, mem_nablaA_iff]
  rw [← MulEquiv.isUnit_map (commQuotRingAEquivBlockToeplitzT R),
    isUnit_blockToeplitzSubringT_iff, constA_eq_matrix_zero_zero]

/-- **Corollary 5.3(2)**: for $n, m \ge 1$,
$U(B_{n,m}(R)) = \nabla_{U(R)}(B_{n,m}(R))$. -/
theorem setOf_isUnit_noncommQuotRingB {n m : ℕ} [NeZero n] [NeZero m] (R : Type*) [Ring R] :
    {z : NoncommQuotRingB n m R | IsUnit z} = nablaB n m {r : R | IsUnit r} := by
  ext z
  simp only [Set.mem_ofPred_eq, mem_nablaB_iff]
  rw [← MulEquiv.isUnit_map (noncommQuotRingBEquivOverlapToeplitzS R),
    isUnit_overlapToeplitzSubringS_iff, constB_eq_matrix_zero_zero]

/-- **Corollary 5.3(3)**: for $n \ge 2$,
$U(C_n(R)) = \nabla_{U(R)}(C_n(R))$. -/
theorem setOf_isUnit_altQuotRingC {n : ℕ} (hn : 2 ≤ n) (R : Type*) [Ring R] :
    {z : AltQuotRingC n R | IsUnit z} = nablaC n {r : R | IsUnit r} := by
  have : NeZero n := ⟨by omega⟩
  ext z
  simp only [Set.mem_ofPred_eq, mem_nablaC_iff hn]
  rw [← MulEquiv.isUnit_map (altQuotRingCEquivPeriodicToeplitzU hn R),
    isUnit_periodicToeplitzSubringU_iff, constC_eq_matrix_zero_zero hn]

end Corollary53

/-! ### Lemma 5.4: UQ characterizations of $A_{n,m}(R)$, $B_{n,m}(R)$, $C_n(R)$ -/

section Lemma54

/-- **Lemma 5.4(1)**: for $n, m \ge 1$, $A_{n,m}(R)$ is a UQ ring if and only if $R$ is a UQ
ring. -/
theorem isUQRing_commQuotRingA_iff {n m : ℕ} [NeZero n] [NeZero m] {R : Type*} [Ring R] :
    IsUQRing (CommQuotRingA n m R) ↔ IsUQRing R :=
  (isUQRing_ringEquiv_iff (commQuotRingAEquivBlockToeplitzT R)).trans
    isUQRing_blockToeplitzSubringT_iff

/-- **Lemma 5.4(2)**: for $n, m \ge 1$, $B_{n,m}(R)$ is a UQ ring if and only if $R$ is a UQ
ring. -/
theorem isUQRing_noncommQuotRingB_iff {n m : ℕ} [NeZero n] [NeZero m] {R : Type*} [Ring R] :
    IsUQRing (NoncommQuotRingB n m R) ↔ IsUQRing R :=
  (isUQRing_ringEquiv_iff (noncommQuotRingBEquivOverlapToeplitzS R)).trans
    isUQRing_overlapToeplitzSubringS_iff

/-- **Lemma 5.4(3)**: for $n \ge 2$, $C_n(R)$ is a UQ ring if and only if $R$ is a UQ ring. -/
theorem isUQRing_altQuotRingC_iff {n : ℕ} (hn : 2 ≤ n) {R : Type*} [Ring R] :
    IsUQRing (AltQuotRingC n R) ↔ IsUQRing R := by
  have : NeZero n := ⟨by omega⟩
  exact (isUQRing_ringEquiv_iff (altQuotRingCEquivPeriodicToeplitzU hn R)).trans
    isUQRing_periodicToeplitzSubringU_iff

/-- $\mathbb{F}_3$ is not a UQ ring. -/
theorem not_isUQRing_zmod_three : ¬ IsUQRing (ZMod 3) := by
  intro h
  have h2 := (isUQRing_zmod_iff 3).mp h
  rcases h2 with ⟨k, hk⟩
  have hk2 : k ≤ 1 := by
    by_contra hlt
    have h22 : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  interval_cases k <;> simp at hk

/-- Degenerate boundary witness for Lemma 5.4(1): $A_{0,1}(\mathbb{F}_3)$ is the zero ring,
hence trivially a UQ ring even though $\mathbb{F}_3$ is not UQ. -/
theorem isUQRing_commQuotRingA_zero_one_zmod_three :
    IsUQRing (CommQuotRingA 0 1 (ZMod 3)) := by
  have : Subsingleton (CommQuotRingA 0 1 (ZMod 3)) :=
    subsingleton_of_forall_eq 0 fun x ↦ by
      have h10 : (1 : CommQuotRingA 0 1 (ZMod 3)) = 0 := by
        simpa [pow_zero] using (genXA_pow (n := 0) (m := 1) (R := ZMod 3))
      rw [← mul_one x, h10, mul_zero]
  exact inferInstance

/-- Degenerate boundary witness for Lemma 5.4(2): $B_{0,1}(\mathbb{F}_3)$ is the zero ring,
hence trivially a UQ ring even though $\mathbb{F}_3$ is not UQ. -/
theorem isUQRing_noncommQuotRingB_zero_one_zmod_three :
    IsUQRing (NoncommQuotRingB 0 1 (ZMod 3)) := by
  have : Subsingleton (NoncommQuotRingB 0 1 (ZMod 3)) :=
    subsingleton_of_forall_eq 0 fun x ↦ by
      have h10 : (1 : NoncommQuotRingB 0 1 (ZMod 3)) = 0 := by
        simpa [pow_zero] using (genXB_pow (n := 0) (m := 1) (R := ZMod 3))
      rw [← mul_one x, h10, mul_zero]
  exact inferInstance

/-- Degenerate boundary witness for Lemma 5.4(3): $C_1(\mathbb{F}_3)$ is the zero ring, hence
trivially a UQ ring even though $\mathbb{F}_3$ is not UQ. -/
theorem isUQRing_altQuotRingC_one_zmod_three :
    IsUQRing (AltQuotRingC 1 (ZMod 3)) := by
  have : Subsingleton (AltQuotRingC 1 (ZMod 3)) :=
    subsingleton_of_forall_eq 0 fun x ↦ by
      have h10 : (1 : AltQuotRingC 1 (ZMod 3)) = 0 := by
        simpa using (altProd_genXC_genYC_pred (n := 1) (R := ZMod 3))
      rw [← mul_one x, h10, mul_zero]
  exact inferInstance

/-- Degenerate boundary witness for $U_0(\mathbb{F}_3)$: $U_0(\mathbb{F}_3)$ is a subsingleton
ring, hence UQ even though $\mathbb{F}_3$ is not UQ. -/
theorem isUQRing_periodicToeplitzSubringU_zero_zmod_three :
    IsUQRing (periodicToeplitzSubringU 0 (ZMod 3)) := by
  have : Subsingleton (periodicToeplitzSubringU 0 (ZMod 3)) :=
    ⟨fun A B ↦ Subtype.ext <| by ext i; exact Fin.elim0 i⟩
  exact inferInstance

/-- Sharpness witness for $U_1(\mathbb{F}_3) \simeq \mathbb{F}_3$: $U_1(\mathbb{F}_3)$ is not
a UQ ring. -/
theorem not_isUQRing_periodicToeplitzSubringU_one_zmod_three :
    ¬ IsUQRing (periodicToeplitzSubringU 1 (ZMod 3)) := by
  rw [isUQRing_periodicToeplitzSubringU_iff]
  exact not_isUQRing_zmod_three

end Lemma54

end Papers.arxiv_2402_15455

end
