module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuxin Xia, Iacopo Savelli, and Thomas Morstyn, "An Incentive Regulation Approach for Balancing
Stakeholder Interests in Transmission Investment", arXiv:2401.03556 (submitted 2024-01-07),
https://arxiv.org/abs/2401.03556. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Mixed Equality-and-Inequality Free-Variable Linear Programming Duality

This module develops weak duality, complementary slackness, and unconditional strong duality for
mixed equality-and-inequality free-variable linear programs
$\max \{ c \cdot x : E x = d,\; A x \le b \}$ and their duals
$\min \{ d \cdot y + b \cdot z : z \ge 0,\; E^\top y + A^\top z = c \}$
over ordered commutative semirings/rings and arbitrary linearly ordered fields `K`, supporting the
lower-level wholesale market clearing reformulation of `arXiv:2401.03556`:

1. **Feasibility and optimality (`IsMixedPrimalFeasible`, `IsMixedPrimalOptimal`,
   `IsMixedDualFeasible`, `IsMixedDualOptimal`)**: definitions over
   `[CommSemiring R] [PartialOrder R]` with `_def`, `@[simp, grind =] *_iff`, and projections.
2. **Weak duality and complementary slackness**: exact duality gap identity
   `mixed_duality_gap_eq`, semiring-general weak duality `mixed_weak_duality`, complementary
   slackness characterization `mixed_complementary_slackness_iff`, and optimality certificates
   `isMixedPrimalOptimal_of_complementary_slackness`,
   `isMixedDualOptimal_of_complementary_slackness`.
3. **Unconditional strong duality over linearly ordered fields**: reduction of free-variable mixed
   LPs to inequality-form LPs (`LinearProgramming.IsIneqPrimalOptimal` / `IsIneqDualOptimal`) and
   standard-form LPs (`LinearProgramming.IsPrimalOptimal` / `IsDualOptimal`) via variable splitting
   `x = x⁺ - x⁻` and constraint splitting `E x = d` into `E x ≥ d` and `-E x ≥ -d` alongside
   `-A x ≥ -b`, proving `exists_isMixedDualFeasible_of_isMixedPrimalOptimal`,
   `exists_isMixedDualOptimal_of_isMixedPrimalOptimal`,
   `exists_isMixedPrimalFeasible_of_isMixedDualOptimal`,
   `exists_isMixedPrimalOptimal_of_isMixedDualOptimal`,
   `exists_isMixedPrimalOptimal_and_isMixedDualOptimal_of_feasible`,
   `exists_isMixedPrimalOptimal_and_isMixedDualOptimal_of_bddAbove`,
   `isMixedPrimalOptimal_iff_exists_isMixedDualFeasible_eq`, and
   `isMixedDualOptimal_iff_exists_isMixedPrimalFeasible_eq`.
4. **Nontrivial `Fin 2` witnesses**: positive and negative witnesses on `ℝ` for every mixed LP
   predicate and a coupled primal–dual optimality witness with strictly negative free coordinate.

## Main declarations

- `Papers.arxiv_2401_03556.IsMixedPrimalFeasible`,
  `Papers.arxiv_2401_03556.IsMixedPrimalOptimal`,
  `Papers.arxiv_2401_03556.IsMixedDualFeasible`,
  `Papers.arxiv_2401_03556.IsMixedDualOptimal`.
- `Papers.arxiv_2401_03556.mixed_duality_gap_eq`, `Papers.arxiv_2401_03556.mixed_weak_duality`,
  `Papers.arxiv_2401_03556.mixed_complementary_slackness_iff`,
  `Papers.arxiv_2401_03556.isMixedPrimalOptimal_of_complementary_slackness`,
  `Papers.arxiv_2401_03556.isMixedDualOptimal_of_complementary_slackness`.
- `Papers.arxiv_2401_03556.exists_isMixedDualFeasible_of_isMixedPrimalOptimal`,
  `Papers.arxiv_2401_03556.exists_isMixedDualOptimal_of_isMixedPrimalOptimal`,
  `Papers.arxiv_2401_03556.exists_isMixedPrimalFeasible_of_isMixedDualOptimal`,
  `Papers.arxiv_2401_03556.exists_isMixedPrimalOptimal_of_isMixedDualOptimal`,
  `Papers.arxiv_2401_03556.exists_isMixedPrimalOptimal_and_isMixedDualOptimal_of_feasible`,
  `Papers.arxiv_2401_03556.exists_isMixedPrimalOptimal_and_isMixedDualOptimal_of_bddAbove`,
  `Papers.arxiv_2401_03556.isMixedPrimalOptimal_iff_exists_isMixedDualFeasible_eq`,
  `Papers.arxiv_2401_03556.isMixedDualOptimal_iff_exists_isMixedPrimalFeasible_eq`,
  `Papers.arxiv_2401_03556.IsMixedPrimalOptimal.dotProduct_eq_sSup`,
  `Papers.arxiv_2401_03556.IsMixedDualOptimal.dotProduct_add_eq_sInf`,
  `Papers.arxiv_2401_03556.sSup_mixedPrimalObj_eq_sInf_mixedDualObj_of_feasible`.

## Source correspondence

General mixed equality-and-inequality LP duality underpinning the lower-level wholesale market
clearing LP, dual constraints, strong duality
condition, and complementary slackness linearization in `pscc2024_template_clean.tex`
(`arXiv:2401.03556`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2401_03556

/-! ### Mixed equality-and-inequality LP definitions -/

section MixedPrimalDefs
variable {m₁ m₂ n R : Type*} [Fintype n] [CommSemiring R] [PartialOrder R]

/-- Primal feasibility for a mixed equality-and-inequality free-variable LP:
`E *ᵥ x = d` and `(A *ᵥ x) i ≤ b i` for all `i`. -/
def IsMixedPrimalFeasible (E : Matrix m₁ n R) (d : m₁ → R) (A : Matrix m₂ n R) (b : m₂ → R)
    (x : n → R) : Prop :=
  E *ᵥ x = d ∧ ∀ i, (A *ᵥ x) i ≤ b i

lemma isMixedPrimalFeasible_def (E : Matrix m₁ n R) (d : m₁ → R) (A : Matrix m₂ n R) (b : m₂ → R)
    (x : n → R) :
    IsMixedPrimalFeasible E d A b x = (E *ᵥ x = d ∧ ∀ i, (A *ᵥ x) i ≤ b i) := rfl

variable {E : Matrix m₁ n R} {d : m₁ → R} {A : Matrix m₂ n R} {b : m₂ → R} {c x x' : n → R}

@[simp, grind =] lemma isMixedPrimalFeasible_iff :
    IsMixedPrimalFeasible E d A b x ↔ E *ᵥ x = d ∧ ∀ i, (A *ᵥ x) i ≤ b i := .rfl

/-- A mixed primal feasible vector satisfies the equality constraints `E *ᵥ x = d`. -/
theorem IsMixedPrimalFeasible.mulVec_eq (hx : IsMixedPrimalFeasible E d A b x) : E *ᵥ x = d :=
  hx.1

/-- A mixed primal feasible vector satisfies `(A *ᵥ x) i ≤ b i` for every `i`. -/
theorem IsMixedPrimalFeasible.mulVec_le (hx : IsMixedPrimalFeasible E d A b x) (i : m₂) :
    (A *ᵥ x) i ≤ b i := hx.2 i

/-- Primal optimality for a mixed equality-and-inequality free-variable maximization LP:
`x` is mixed primal feasible and maximizes `c ⬝ᵥ x`. -/
def IsMixedPrimalOptimal (E : Matrix m₁ n R) (d : m₁ → R) (A : Matrix m₂ n R) (b : m₂ → R)
    (c : n → R) (x : n → R) : Prop :=
  IsMixedPrimalFeasible E d A b x ∧ ∀ x', IsMixedPrimalFeasible E d A b x' → c ⬝ᵥ x' ≤ c ⬝ᵥ x

lemma isMixedPrimalOptimal_def (E : Matrix m₁ n R) (d : m₁ → R) (A : Matrix m₂ n R) (b : m₂ → R)
    (c : n → R) (x : n → R) :
    IsMixedPrimalOptimal E d A b c x =
      (IsMixedPrimalFeasible E d A b x ∧
        ∀ x', IsMixedPrimalFeasible E d A b x' → c ⬝ᵥ x' ≤ c ⬝ᵥ x) := rfl

@[simp, grind =] lemma isMixedPrimalOptimal_iff :
    IsMixedPrimalOptimal E d A b c x ↔
      IsMixedPrimalFeasible E d A b x ∧
        ∀ x', IsMixedPrimalFeasible E d A b x' → c ⬝ᵥ x' ≤ c ⬝ᵥ x := .rfl

/-- A mixed primal optimal vector is mixed primal feasible. -/
theorem IsMixedPrimalOptimal.isMixedPrimalFeasible (hx : IsMixedPrimalOptimal E d A b c x) :
    IsMixedPrimalFeasible E d A b x := hx.1

/-- A mixed primal optimal vector maximizes `c ⬝ᵥ x` over all mixed primal feasible vectors. -/
theorem IsMixedPrimalOptimal.dotProduct_le (hx : IsMixedPrimalOptimal E d A b c x)
    (hx' : IsMixedPrimalFeasible E d A b x') : c ⬝ᵥ x' ≤ c ⬝ᵥ x := hx.2 x' hx'

end MixedPrimalDefs

section MixedDualDefs
variable {m₁ m₂ n R : Type*} [Fintype m₁] [Fintype m₂] [CommSemiring R] [PartialOrder R]

/-- Dual feasibility for a mixed equality-and-inequality LP:
`0 ≤ z i` for all `i` and `Eᵀ *ᵥ y + Aᵀ *ᵥ z = c`. -/
def IsMixedDualFeasible (E : Matrix m₁ n R) (A : Matrix m₂ n R) (c : n → R)
    (y : m₁ → R) (z : m₂ → R) : Prop :=
  (∀ i, 0 ≤ z i) ∧ Eᵀ *ᵥ y + Aᵀ *ᵥ z = c

lemma isMixedDualFeasible_def (E : Matrix m₁ n R) (A : Matrix m₂ n R) (c : n → R)
    (y : m₁ → R) (z : m₂ → R) :
    IsMixedDualFeasible E A c y z = ((∀ i, 0 ≤ z i) ∧ Eᵀ *ᵥ y + Aᵀ *ᵥ z = c) := rfl

variable {E : Matrix m₁ n R} {d y y' : m₁ → R} {A : Matrix m₂ n R} {b z z' : m₂ → R} {c : n → R}

@[simp, grind =] lemma isMixedDualFeasible_iff :
    IsMixedDualFeasible E A c y z ↔ (∀ i, 0 ≤ z i) ∧ Eᵀ *ᵥ y + Aᵀ *ᵥ z = c := .rfl

/-- Every inequality multiplier of a mixed dual feasible pair `(y, z)` is nonnegative. -/
theorem IsMixedDualFeasible.nonneg (hyz : IsMixedDualFeasible E A c y z) (i : m₂) : 0 ≤ z i :=
  hyz.1 i

/-- A mixed dual feasible pair `(y, z)` satisfies the dual stationarity equation
`Eᵀ *ᵥ y + Aᵀ *ᵥ z = c`. -/
theorem IsMixedDualFeasible.dual_eq (hyz : IsMixedDualFeasible E A c y z) :
    Eᵀ *ᵥ y + Aᵀ *ᵥ z = c := hyz.2

/-- Dual optimality for a mixed equality-and-inequality minimization LP:
`(y, z)` is mixed dual feasible and minimizes `d ⬝ᵥ y + b ⬝ᵥ z`. -/
def IsMixedDualOptimal (E : Matrix m₁ n R) (d : m₁ → R) (A : Matrix m₂ n R) (b : m₂ → R)
    (c : n → R) (y : m₁ → R) (z : m₂ → R) : Prop :=
  IsMixedDualFeasible E A c y z ∧
    ∀ y' z', IsMixedDualFeasible E A c y' z' → d ⬝ᵥ y + b ⬝ᵥ z ≤ d ⬝ᵥ y' + b ⬝ᵥ z'

lemma isMixedDualOptimal_def (E : Matrix m₁ n R) (d : m₁ → R) (A : Matrix m₂ n R) (b : m₂ → R)
    (c : n → R) (y : m₁ → R) (z : m₂ → R) :
    IsMixedDualOptimal E d A b c y z =
      (IsMixedDualFeasible E A c y z ∧
        ∀ y' z', IsMixedDualFeasible E A c y' z' → d ⬝ᵥ y + b ⬝ᵥ z ≤ d ⬝ᵥ y' + b ⬝ᵥ z') := rfl

@[simp, grind =] lemma isMixedDualOptimal_iff :
    IsMixedDualOptimal E d A b c y z ↔
      IsMixedDualFeasible E A c y z ∧
        ∀ y' z', IsMixedDualFeasible E A c y' z' → d ⬝ᵥ y + b ⬝ᵥ z ≤ d ⬝ᵥ y' + b ⬝ᵥ z' := .rfl

/-- A mixed dual optimal pair is mixed dual feasible. -/
theorem IsMixedDualOptimal.isMixedDualFeasible (hyz : IsMixedDualOptimal E d A b c y z) :
    IsMixedDualFeasible E A c y z := hyz.1

/-- A mixed dual optimal pair minimizes `d ⬝ᵥ y + b ⬝ᵥ z` over all mixed dual feasible pairs. -/
theorem IsMixedDualOptimal.le_dotProduct_add (hyz : IsMixedDualOptimal E d A b c y z)
    (hyz' : IsMixedDualFeasible E A c y' z') :
    d ⬝ᵥ y + b ⬝ᵥ z ≤ d ⬝ᵥ y' + b ⬝ᵥ z' := hyz.2 y' z' hyz'

end MixedDualDefs

/-! ### Weak duality, duality gap identity, and complementary slackness -/

section MixedWeakDuality
variable {m₁ m₂ n R : Type*} [Fintype m₁] [Fintype m₂] [Fintype n] [CommSemiring R]
  [PartialOrder R] [IsOrderedRing R]

/-- **Mixed LP weak duality** over an ordered commutative semiring: for any mixed primal feasible
`x` and mixed dual feasible `(y, z)`, `c ⬝ᵥ x ≤ d ⬝ᵥ y + b ⬝ᵥ z`. -/
theorem mixed_weak_duality {E : Matrix m₁ n R} {d : m₁ → R} {A : Matrix m₂ n R} {b : m₂ → R}
    {c x : n → R} {y : m₁ → R} {z : m₂ → R}
    (hx : IsMixedPrimalFeasible E d A b x) (hyz : IsMixedDualFeasible E A c y z) :
    c ⬝ᵥ x ≤ d ⬝ᵥ y + b ⬝ᵥ z := by
  have hc : c ⬝ᵥ x = d ⬝ᵥ y + z ⬝ᵥ (A *ᵥ x) := by
    rw [← hyz.dual_eq, add_dotProduct, Matrix.mulVec_transpose, Matrix.mulVec_transpose,
      ← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec, hx.mulVec_eq, dotProduct_comm d y]
  have hineq : z ⬝ᵥ (A *ᵥ x) ≤ b ⬝ᵥ z := by
    rw [dotProduct_comm b z]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx.mulVec_le i) (hyz.nonneg i)
  rw [hc]
  exact add_le_add_right hineq (d ⬝ᵥ y)

end MixedWeakDuality

section MixedComplementarySlackness
variable {m₁ m₂ n R : Type*} [Fintype m₁] [Fintype m₂] [Fintype n] [CommRing R]

/-- Exact mixed LP duality gap identity: whenever `E *ᵥ x = d` and `Eᵀ *ᵥ y + Aᵀ *ᵥ z = c`,
`(d ⬝ᵥ y + b ⬝ᵥ z) - c ⬝ᵥ x = z ⬝ᵥ (b - A *ᵥ x)`. -/
theorem mixed_duality_gap_eq {E : Matrix m₁ n R} {d : m₁ → R} {A : Matrix m₂ n R} {b : m₂ → R}
    {c x : n → R} {y : m₁ → R} {z : m₂ → R}
    (hEx : E *ᵥ x = d) (hEyz : Eᵀ *ᵥ y + Aᵀ *ᵥ z = c) :
    (d ⬝ᵥ y + b ⬝ᵥ z) - c ⬝ᵥ x = z ⬝ᵥ (b - A *ᵥ x) := by
  have hc : c ⬝ᵥ x = d ⬝ᵥ y + z ⬝ᵥ (A *ᵥ x) := by
    rw [← hEyz, add_dotProduct, Matrix.mulVec_transpose, Matrix.mulVec_transpose,
      ← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec, hEx, dotProduct_comm d y]
  rw [hc, dotProduct_sub, dotProduct_comm z b]
  ring

variable [PartialOrder R] [IsOrderedRing R]
  {E : Matrix m₁ n R} {d : m₁ → R} {A : Matrix m₂ n R} {b : m₂ → R}
  {c x : n → R} {y : m₁ → R} {z : m₂ → R}

/-- **Mixed LP complementary slackness characterization**: for mixed primal feasible `x` and mixed
dual feasible `(y, z)`, `c ⬝ᵥ x = d ⬝ᵥ y + b ⬝ᵥ z` holds iff `z i * (b i - (A *ᵥ x) i) = 0` for
every `i`. -/
theorem mixed_complementary_slackness_iff (hx : IsMixedPrimalFeasible E d A b x)
    (hyz : IsMixedDualFeasible E A c y z) :
    c ⬝ᵥ x = d ⬝ᵥ y + b ⬝ᵥ z ↔ ∀ i, z i * (b i - (A *ᵥ x) i) = 0 := by
  rw [eq_comm, ← sub_eq_zero, mixed_duality_gap_eq hx.mulVec_eq hyz.dual_eq, dotProduct]
  simp only [Pi.sub_apply]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (hyz.nonneg i) (sub_nonneg.mpr (hx.mulVec_le i))]
  simp

/-- Complementary slackness certifies mixed primal optimality. -/
theorem isMixedPrimalOptimal_of_complementary_slackness (hx : IsMixedPrimalFeasible E d A b x)
    (hyz : IsMixedDualFeasible E A c y z) (hcs : ∀ i, z i * (b i - (A *ᵥ x) i) = 0) :
    IsMixedPrimalOptimal E d A b c x :=
  ⟨hx, fun _ hx' ↦
    (mixed_weak_duality hx' hyz).trans_eq ((mixed_complementary_slackness_iff hx hyz).mpr hcs).symm⟩

/-- Complementary slackness certifies mixed dual optimality. -/
theorem isMixedDualOptimal_of_complementary_slackness (hx : IsMixedPrimalFeasible E d A b x)
    (hyz : IsMixedDualFeasible E A c y z) (hcs : ∀ i, z i * (b i - (A *ᵥ x) i) = 0) :
    IsMixedDualOptimal E d A b c y z :=
  ⟨hyz, fun _ _ hyz' ↦
    ((mixed_complementary_slackness_iff hx hyz).mpr hcs).symm.trans_le
      (mixed_weak_duality hx hyz')⟩

end MixedComplementarySlackness

/-! ### Unconditional strong LP duality for mixed equality-and-inequality LPs -/

section MixedStrongDuality

private def mixedMatrix {m₁ m₂ n R : Type*} [Neg R] (E : Matrix m₁ n R) (A : Matrix m₂ n R) :
    Matrix ((m₁ ⊕ m₁) ⊕ m₂) (n ⊕ n) R :=
  Matrix.of fun r k ↦
    match r, k with
    | .inl (.inl i), .inl j => E i j
    | .inl (.inl i), .inr j => -E i j
    | .inl (.inr i), .inl j => -E i j
    | .inl (.inr i), .inr j => E i j
    | .inr i, .inl j => -A i j
    | .inr i, .inr j => A i j

private def mixedRHS {m₁ m₂ R : Type*} [Neg R] (d : m₁ → R) (b : m₂ → R) :
    (m₁ ⊕ m₁) ⊕ m₂ → R :=
  Sum.elim (Sum.elim d (-d)) (-b)

private def mixedCost {n R : Type*} [Neg R] (c : n → R) : n ⊕ n → R :=
  Sum.elim (-c) c

private def mixedDualMatrix {m₁ m₂ n R : Type*} [Neg R] (E : Matrix m₁ n R)
    (A : Matrix m₂ n R) : Matrix n ((m₁ ⊕ m₁) ⊕ m₂) R :=
  Matrix.of fun j r ↦
    match r with
    | .inl (.inl i) => E i j
    | .inl (.inr i) => -E i j
    | .inr i => A i j

private def mixedDualCost {m₁ m₂ R : Type*} [Neg R] (d : m₁ → R) (b : m₂ → R) :
    (m₁ ⊕ m₁) ⊕ m₂ → R :=
  Sum.elim (Sum.elim d (-d)) b

private def unsplitPrimal {n R : Type*} [Sub R] (u : n ⊕ n → R) : n → R :=
  fun j ↦ u (.inl j) - u (.inr j)

private def unsplitDualY {m₁ m₂ R : Type*} [Sub R] (w : (m₁ ⊕ m₁) ⊕ m₂ → R) : m₁ → R :=
  fun i ↦ w (.inl (.inr i)) - w (.inl (.inl i))

private def unsplitDualZ {m₁ m₂ R : Type*} (w : (m₁ ⊕ m₁) ⊕ m₂ → R) : m₂ → R :=
  fun i ↦ w (.inr i)

private def splitSigned {α R : Type*} [LinearOrder R] [Zero R] [Neg R] (v : α → R) :
    α ⊕ α → R :=
  Sum.elim (fun a ↦ max (v a) 0) (fun a ↦ max (-v a) 0)

private lemma splitSigned_nonneg {α R : Type*} [LinearOrder R] [Zero R] [Neg R] (v : α → R)
    (k : α ⊕ α) : 0 ≤ splitSigned v k := by
  cases k with
  | inl a => exact le_max_right _ _
  | inr a => exact le_max_right _ _

private lemma splitSigned_sub {α K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (v : α → K) (a : α) : splitSigned v (.inl a) - splitSigned v (.inr a) = v a := by
  rcases le_total 0 (v a) with ha | ha
  · simp [splitSigned, ha]
  · simp [splitSigned, ha]

private lemma unsplitPrimal_splitSigned {n K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (x : n → K) : unsplitPrimal (splitSigned x) = x :=
  funext fun j ↦ splitSigned_sub x j

private lemma unsplitDualY_splitSigned {m₁ m₂ K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (y : m₁ → K) (z : m₂ → K) :
    unsplitDualY (Sum.elim (splitSigned (-y)) z) = y := funext fun i ↦ by
  have h := splitSigned_sub (-y) i
  simp only [unsplitDualY, Sum.elim_inl, Pi.neg_apply] at h ⊢
  linarith

private lemma mixedMatrix_mulVec_inl_inl {m₁ m₂ n R : Type*} [Fintype n] [CommRing R]
    (E : Matrix m₁ n R) (A : Matrix m₂ n R) (u : n ⊕ n → R) (i : m₁) :
    (mixedMatrix E A *ᵥ u) (.inl (.inl i)) = (E *ᵥ unsplitPrimal u) i := by
  simp only [mixedMatrix, unsplitPrimal, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fintype.sum_sum_type, neg_mul, Finset.sum_neg_distrib, mul_sub, Finset.sum_sub_distrib]
  ring

private lemma mixedMatrix_mulVec_inl_inr {m₁ m₂ n R : Type*} [Fintype n] [CommRing R]
    (E : Matrix m₁ n R) (A : Matrix m₂ n R) (u : n ⊕ n → R) (i : m₁) :
    (mixedMatrix E A *ᵥ u) (.inl (.inr i)) = -(E *ᵥ unsplitPrimal u) i := by
  simp only [mixedMatrix, unsplitPrimal, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fintype.sum_sum_type, neg_mul, Finset.sum_neg_distrib, mul_sub, Finset.sum_sub_distrib]
  ring

private lemma mixedMatrix_mulVec_inr {m₁ m₂ n R : Type*} [Fintype n] [CommRing R]
    (E : Matrix m₁ n R) (A : Matrix m₂ n R) (u : n ⊕ n → R) (i : m₂) :
    (mixedMatrix E A *ᵥ u) (.inr i) = -(A *ᵥ unsplitPrimal u) i := by
  simp only [mixedMatrix, unsplitPrimal, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fintype.sum_sum_type, neg_mul, Finset.sum_neg_distrib, mul_sub, Finset.sum_sub_distrib]
  ring

private lemma mixedCost_dotProduct {n R : Type*} [Fintype n] [CommRing R]
    (c : n → R) (u : n ⊕ n → R) :
    mixedCost c ⬝ᵥ u = -(c ⬝ᵥ unsplitPrimal u) := by
  simp only [mixedCost, unsplitPrimal, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_sub, Finset.sum_sub_distrib]
  ring

private lemma mixedMatrix_transpose_mulVec_inl {m₁ m₂ n R : Type*} [Fintype m₁] [Fintype m₂]
    [CommRing R] (E : Matrix m₁ n R) (A : Matrix m₂ n R) (w : (m₁ ⊕ m₁) ⊕ m₂ → R) (j : n) :
    ((mixedMatrix E A)ᵀ *ᵥ w) (.inl j) =
      -((Eᵀ *ᵥ unsplitDualY w + Aᵀ *ᵥ unsplitDualZ w) j) := by
  simp only [mixedMatrix, unsplitDualY, unsplitDualZ, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_sum_type, Pi.add_apply, neg_mul,
    Finset.sum_neg_distrib, mul_sub, Finset.sum_sub_distrib]
  ring

private lemma mixedMatrix_transpose_mulVec_inr {m₁ m₂ n R : Type*} [Fintype m₁] [Fintype m₂]
    [CommRing R] (E : Matrix m₁ n R) (A : Matrix m₂ n R) (w : (m₁ ⊕ m₁) ⊕ m₂ → R) (j : n) :
    ((mixedMatrix E A)ᵀ *ᵥ w) (.inr j) =
      (Eᵀ *ᵥ unsplitDualY w + Aᵀ *ᵥ unsplitDualZ w) j := by
  simp only [mixedMatrix, unsplitDualY, unsplitDualZ, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_sum_type, Pi.add_apply, neg_mul,
    Finset.sum_neg_distrib, mul_sub, Finset.sum_sub_distrib]
  ring

private lemma mixedRHS_dotProduct {m₁ m₂ R : Type*} [Fintype m₁] [Fintype m₂] [CommRing R]
    (d : m₁ → R) (b : m₂ → R) (w : (m₁ ⊕ m₁) ⊕ m₂ → R) :
    mixedRHS d b ⬝ᵥ w = -(d ⬝ᵥ unsplitDualY w + b ⬝ᵥ unsplitDualZ w) := by
  simp only [mixedRHS, unsplitDualY, unsplitDualZ, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_sub, Finset.sum_sub_distrib]
  ring

private lemma mixedDualMatrix_mulVec {m₁ m₂ n R : Type*} [Fintype m₁] [Fintype m₂] [CommRing R]
    (E : Matrix m₁ n R) (A : Matrix m₂ n R) (w : (m₁ ⊕ m₁) ⊕ m₂ → R) (j : n) :
    (mixedDualMatrix E A *ᵥ w) j =
      (Eᵀ *ᵥ (fun i ↦ w (.inl (.inl i)) - w (.inl (.inr i))) + Aᵀ *ᵥ unsplitDualZ w) j := by
  simp only [mixedDualMatrix, unsplitDualZ, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Matrix.transpose_apply, Fintype.sum_sum_type, Pi.add_apply, neg_mul, Finset.sum_neg_distrib,
    mul_sub, Finset.sum_sub_distrib]
  ring

private lemma mixedDualCost_dotProduct {m₁ m₂ R : Type*} [Fintype m₁] [Fintype m₂] [CommRing R]
    (d : m₁ → R) (b : m₂ → R) (w : (m₁ ⊕ m₁) ⊕ m₂ → R) :
    mixedDualCost d b ⬝ᵥ w =
      d ⬝ᵥ (fun i ↦ w (.inl (.inl i)) - w (.inl (.inr i))) + b ⬝ᵥ unsplitDualZ w := by
  simp only [mixedDualCost, unsplitDualZ, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_sub, Finset.sum_sub_distrib]
  ring

private lemma mixedDualMatrix_transpose_mulVec_inl_inl {m₁ m₂ n R : Type*} [Fintype n] [CommRing R]
    (E : Matrix m₁ n R) (A : Matrix m₂ n R) (x : n → R) (i : m₁) :
    ((mixedDualMatrix E A)ᵀ *ᵥ x) (.inl (.inl i)) = (E *ᵥ x) i := by
  simp [mixedDualMatrix, Matrix.mulVec, dotProduct]

private lemma mixedDualMatrix_transpose_mulVec_inl_inr {m₁ m₂ n R : Type*} [Fintype n] [CommRing R]
    (E : Matrix m₁ n R) (A : Matrix m₂ n R) (x : n → R) (i : m₁) :
    ((mixedDualMatrix E A)ᵀ *ᵥ x) (.inl (.inr i)) = -(E *ᵥ x) i := by
  simp [mixedDualMatrix, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]

private lemma mixedDualMatrix_transpose_mulVec_inr {m₁ m₂ n R : Type*} [Fintype n] [CommRing R]
    (E : Matrix m₁ n R) (A : Matrix m₂ n R) (x : n → R) (i : m₂) :
    ((mixedDualMatrix E A)ᵀ *ᵥ x) (.inr i) = (A *ᵥ x) i := by
  simp [mixedDualMatrix, Matrix.mulVec, dotProduct]

section PrimalReduction
variable {m₁ m₂ n K : Type*} [Fintype n] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private lemma isIneqPrimalFeasible_mixed_of {E : Matrix m₁ n K} {d : m₁ → K}
    {A : Matrix m₂ n K} {b : m₂ → K} {x : n → K} (hx : IsMixedPrimalFeasible E d A b x) :
    LinearProgramming.IsIneqPrimalFeasible (mixedMatrix E A) (mixedRHS d b) (splitSigned x) := by
  rw [LinearProgramming.isIneqPrimalFeasible_iff]
  refine ⟨fun r ↦ ?_, splitSigned_nonneg x⟩
  rcases r with (i | i) | i
  · rw [mixedMatrix_mulVec_inl_inl, unsplitPrimal_splitSigned, hx.mulVec_eq]; rfl
  · rw [mixedMatrix_mulVec_inl_inr, unsplitPrimal_splitSigned, hx.mulVec_eq]; rfl
  · rw [mixedMatrix_mulVec_inr, unsplitPrimal_splitSigned]
    exact neg_le_neg (hx.mulVec_le i)

private lemma isMixedPrimalFeasible_of_ineq {E : Matrix m₁ n K} {d : m₁ → K}
    {A : Matrix m₂ n K} {b : m₂ → K} {u : n ⊕ n → K}
    (hu : LinearProgramming.IsIneqPrimalFeasible (mixedMatrix E A) (mixedRHS d b) u) :
    IsMixedPrimalFeasible E d A b (unsplitPrimal u) := by
  refine ⟨funext fun i ↦ le_antisymm ?_ ?_, fun i ↦ ?_⟩
  · have h := hu.le_mulVec (.inl (.inr i))
    rw [mixedMatrix_mulVec_inl_inr] at h
    exact neg_le_neg_iff.mp h
  · have h := hu.le_mulVec (.inl (.inl i))
    rw [mixedMatrix_mulVec_inl_inl] at h
    exact h
  · have h := hu.le_mulVec (.inr i)
    rw [mixedMatrix_mulVec_inr] at h
    exact neg_le_neg_iff.mp h

private lemma isIneqPrimalOptimal_mixed_of {E : Matrix m₁ n K} {d : m₁ → K}
    {A : Matrix m₂ n K} {b : m₂ → K} {c x : n → K} (hx : IsMixedPrimalOptimal E d A b c x) :
    LinearProgramming.IsIneqPrimalOptimal (mixedMatrix E A) (mixedRHS d b) (mixedCost c)
      (splitSigned x) := by
  rw [LinearProgramming.isIneqPrimalOptimal_iff]
  refine ⟨isIneqPrimalFeasible_mixed_of hx.isMixedPrimalFeasible, fun u hu ↦ ?_⟩
  rw [mixedCost_dotProduct, mixedCost_dotProduct, unsplitPrimal_splitSigned]
  exact neg_le_neg (hx.dotProduct_le (isMixedPrimalFeasible_of_ineq hu))

private lemma isMixedPrimalOptimal_of_ineq {E : Matrix m₁ n K} {d : m₁ → K}
    {A : Matrix m₂ n K} {b : m₂ → K} {c : n → K} {u : n ⊕ n → K}
    (hu : LinearProgramming.IsIneqPrimalOptimal (mixedMatrix E A) (mixedRHS d b) (mixedCost c) u) :
    IsMixedPrimalOptimal E d A b c (unsplitPrimal u) := by
  refine ⟨isMixedPrimalFeasible_of_ineq hu.isIneqPrimalFeasible, fun x' hx' ↦ ?_⟩
  have hle := hu.le_dotProduct (isIneqPrimalFeasible_mixed_of hx')
  rw [mixedCost_dotProduct, mixedCost_dotProduct, unsplitPrimal_splitSigned] at hle
  exact neg_le_neg_iff.mp hle

private lemma isMixedPrimalFeasible_of_dualLP {E : Matrix m₁ n K} {d : m₁ → K}
    {A : Matrix m₂ n K} {b : m₂ → K} {x : n → K}
    (hx : LinearProgramming.IsDualFeasible (mixedDualMatrix E A) (mixedDualCost d b) x) :
    IsMixedPrimalFeasible E d A b x := by
  refine ⟨funext fun i ↦ le_antisymm ?_ ?_, fun i ↦ ?_⟩
  · have h := hx.le (.inl (.inl i))
    rw [mixedDualMatrix_transpose_mulVec_inl_inl] at h
    exact h
  · have h := hx.le (.inl (.inr i))
    rw [mixedDualMatrix_transpose_mulVec_inl_inr] at h
    exact neg_le_neg_iff.mp h
  · have h := hx.le (.inr i)
    rw [mixedDualMatrix_transpose_mulVec_inr] at h
    exact h

end PrimalReduction

section DualReduction
variable {m₁ m₂ n K : Type*} [Fintype m₁] [Fintype m₂] [Field K] [LinearOrder K]
  [IsStrictOrderedRing K]

private lemma isIneqDualFeasible_mixed_of {E : Matrix m₁ n K} {A : Matrix m₂ n K} {c : n → K}
    {y : m₁ → K} {z : m₂ → K} (hyz : IsMixedDualFeasible E A c y z) :
    LinearProgramming.IsIneqDualFeasible (mixedMatrix E A) (mixedCost c)
      (Sum.elim (splitSigned (-y)) z) := by
  rw [LinearProgramming.isIneqDualFeasible_iff]
  refine ⟨fun k ↦ ?_, fun r ↦ ?_⟩
  · cases k with
    | inl j =>
      rw [mixedMatrix_transpose_mulVec_inl, unsplitDualY_splitSigned]
      change -((Eᵀ *ᵥ y + Aᵀ *ᵥ z) j) ≤ -c j
      rw [hyz.dual_eq]
    | inr j =>
      rw [mixedMatrix_transpose_mulVec_inr, unsplitDualY_splitSigned]
      change (Eᵀ *ᵥ y + Aᵀ *ᵥ z) j ≤ c j
      rw [hyz.dual_eq]
  · cases r with
    | inl r' => exact splitSigned_nonneg (-y) r'
    | inr i => exact hyz.nonneg i

private lemma isMixedDualFeasible_of_ineq {E : Matrix m₁ n K} {A : Matrix m₂ n K} {c : n → K}
    {w : (m₁ ⊕ m₁) ⊕ m₂ → K}
    (hw : LinearProgramming.IsIneqDualFeasible (mixedMatrix E A) (mixedCost c) w) :
    IsMixedDualFeasible E A c (unsplitDualY w) (unsplitDualZ w) := by
  refine ⟨fun i ↦ hw.nonneg (.inr i), funext fun j ↦ le_antisymm ?_ ?_⟩
  · have h := hw.le (.inr j)
    rw [mixedMatrix_transpose_mulVec_inr] at h
    exact h
  · have h := hw.le (.inl j)
    rw [mixedMatrix_transpose_mulVec_inl] at h
    exact neg_le_neg_iff.mp h

private lemma isMixedDualOptimal_of_ineq {E : Matrix m₁ n K} {d : m₁ → K}
    {A : Matrix m₂ n K} {b : m₂ → K} {c : n → K} {w : (m₁ ⊕ m₁) ⊕ m₂ → K}
    (hw : LinearProgramming.IsIneqDualOptimal (mixedMatrix E A) (mixedRHS d b) (mixedCost c) w) :
    IsMixedDualOptimal E d A b c (unsplitDualY w) (unsplitDualZ w) := by
  refine ⟨isMixedDualFeasible_of_ineq hw.isIneqDualFeasible, fun y' z' hyz' ↦ ?_⟩
  have hle := hw.dotProduct_le (isIneqDualFeasible_mixed_of hyz')
  rw [mixedRHS_dotProduct, mixedRHS_dotProduct, unsplitDualY_splitSigned] at hle
  exact neg_le_neg_iff.mp hle

private lemma isPrimalFeasible_dualLP_of {E : Matrix m₁ n K} {A : Matrix m₂ n K} {c : n → K}
    {y : m₁ → K} {z : m₂ → K} (hyz : IsMixedDualFeasible E A c y z) :
    LinearProgramming.IsPrimalFeasible (mixedDualMatrix E A) c (Sum.elim (splitSigned y) z) := by
  rw [LinearProgramming.isPrimalFeasible_iff]
  refine ⟨funext fun j ↦ ?_, fun r ↦ ?_⟩
  · rw [mixedDualMatrix_mulVec]
    have hy : (fun i ↦ Sum.elim (splitSigned y) z (.inl (.inl i)) -
        Sum.elim (splitSigned y) z (.inl (.inr i))) = y :=
      funext fun i ↦ splitSigned_sub y i
    rw [hy]
    exact congrFun hyz.dual_eq j
  · cases r with
    | inl r' => exact splitSigned_nonneg y r'
    | inr i => exact hyz.nonneg i

omit [IsStrictOrderedRing K] in
private lemma isMixedDualFeasible_of_dualLP {E : Matrix m₁ n K} {A : Matrix m₂ n K} {c : n → K}
    {w : (m₁ ⊕ m₁) ⊕ m₂ → K}
    (hw : LinearProgramming.IsPrimalFeasible (mixedDualMatrix E A) c w) :
    IsMixedDualFeasible E A c (fun i ↦ w (.inl (.inl i)) - w (.inl (.inr i)))
      (unsplitDualZ w) :=
  ⟨fun i ↦ hw.nonneg (.inr i), funext fun j ↦ by
    rw [← mixedDualMatrix_mulVec, hw.mulVec_eq]⟩

private lemma isPrimalOptimal_dualLP_of {E : Matrix m₁ n K} {d : m₁ → K} {A : Matrix m₂ n K}
    {b : m₂ → K} {c : n → K} {y : m₁ → K} {z : m₂ → K}
    (hyz : IsMixedDualOptimal E d A b c y z) :
    LinearProgramming.IsPrimalOptimal (mixedDualMatrix E A) c (mixedDualCost d b)
      (Sum.elim (splitSigned y) z) := by
  rw [LinearProgramming.isPrimalOptimal_iff]
  refine ⟨isPrimalFeasible_dualLP_of hyz.isMixedDualFeasible, fun w hw ↦ ?_⟩
  rw [mixedDualCost_dotProduct, mixedDualCost_dotProduct]
  have hy : (fun i ↦ Sum.elim (splitSigned y) z (.inl (.inl i)) -
      Sum.elim (splitSigned y) z (.inl (.inr i))) = y :=
    funext fun i ↦ splitSigned_sub y i
  rw [hy]
  exact hyz.le_dotProduct_add (isMixedDualFeasible_of_dualLP hw)

end DualReduction

section FieldStrongDuality
variable {m₁ m₂ n K : Type*} [Fintype m₁] [Fintype m₂] [Fintype n]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Mixed LP strong duality (primal optimal to dual feasible)**: over any linearly ordered field
`K`, every mixed primal optimal `x` admits a mixed dual feasible `(y, z)` attaining
`d ⬝ᵥ y + b ⬝ᵥ z = c ⬝ᵥ x`. -/
theorem exists_isMixedDualFeasible_of_isMixedPrimalOptimal
    {E : Matrix m₁ n K} {d : m₁ → K} {A : Matrix m₂ n K} {b : m₂ → K} {c x : n → K}
    (hx : IsMixedPrimalOptimal E d A b c x) :
    ∃ (y : m₁ → K) (z : m₂ → K), IsMixedDualFeasible E A c y z ∧ d ⬝ᵥ y + b ⬝ᵥ z = c ⬝ᵥ x := by
  obtain ⟨w, hw, hEq⟩ :=
    LinearProgramming.exists_isIneqDualOptimal_of_isIneqPrimalOptimal
      (isIneqPrimalOptimal_mixed_of hx)
  rw [mixedRHS_dotProduct, mixedCost_dotProduct, unsplitPrimal_splitSigned, neg_inj] at hEq
  exact ⟨unsplitDualY w, unsplitDualZ w, isMixedDualFeasible_of_ineq hw.isIneqDualFeasible, hEq⟩

/-- **Mixed LP strong duality (primal optimal to dual optimal)**: over any linearly ordered field
`K`, every mixed primal optimal `x` admits a mixed dual optimal `(y, z)` attaining
`d ⬝ᵥ y + b ⬝ᵥ z = c ⬝ᵥ x`. -/
theorem exists_isMixedDualOptimal_of_isMixedPrimalOptimal
    {E : Matrix m₁ n K} {d : m₁ → K} {A : Matrix m₂ n K} {b : m₂ → K} {c x : n → K}
    (hx : IsMixedPrimalOptimal E d A b c x) :
    ∃ (y : m₁ → K) (z : m₂ → K),
      IsMixedDualOptimal E d A b c y z ∧ d ⬝ᵥ y + b ⬝ᵥ z = c ⬝ᵥ x := by
  obtain ⟨w, hw, hEq⟩ :=
    LinearProgramming.exists_isIneqDualOptimal_of_isIneqPrimalOptimal
      (isIneqPrimalOptimal_mixed_of hx)
  rw [mixedRHS_dotProduct, mixedCost_dotProduct, unsplitPrimal_splitSigned, neg_inj] at hEq
  exact ⟨unsplitDualY w, unsplitDualZ w, isMixedDualOptimal_of_ineq hw, hEq⟩

/-- **Mixed LP strong duality (dual optimal to primal feasible)**: over any linearly ordered field
`K`, every mixed dual optimal `(y, z)` admits a mixed primal feasible `x` attaining
`c ⬝ᵥ x = d ⬝ᵥ y + b ⬝ᵥ z`. -/
theorem exists_isMixedPrimalFeasible_of_isMixedDualOptimal
    {E : Matrix m₁ n K} {d : m₁ → K} {A : Matrix m₂ n K} {b : m₂ → K} {c : n → K}
    {y : m₁ → K} {z : m₂ → K} (hyz : IsMixedDualOptimal E d A b c y z) :
    ∃ x : n → K, IsMixedPrimalFeasible E d A b x ∧ c ⬝ᵥ x = d ⬝ᵥ y + b ⬝ᵥ z := by
  obtain ⟨x, hx, hEq⟩ :=
    LinearProgramming.exists_isDualOptimal_of_isPrimalOptimal (isPrimalOptimal_dualLP_of hyz)
  rw [mixedDualCost_dotProduct] at hEq
  have hy : (fun i ↦ Sum.elim (splitSigned y) z (.inl (.inl i)) -
      Sum.elim (splitSigned y) z (.inl (.inr i))) = y :=
    funext fun i ↦ splitSigned_sub y i
  rw [hy] at hEq
  exact ⟨x, isMixedPrimalFeasible_of_dualLP hx.isDualFeasible, hEq⟩

/-- **Mixed LP strong duality (dual optimal to primal optimal)**: over any linearly ordered field
`K`, every mixed dual optimal `(y, z)` admits a mixed primal optimal `x` attaining
`c ⬝ᵥ x = d ⬝ᵥ y + b ⬝ᵥ z`. -/
theorem exists_isMixedPrimalOptimal_of_isMixedDualOptimal
    {E : Matrix m₁ n K} {d : m₁ → K} {A : Matrix m₂ n K} {b : m₂ → K} {c : n → K}
    {y : m₁ → K} {z : m₂ → K} (hyz : IsMixedDualOptimal E d A b c y z) :
    ∃ x : n → K, IsMixedPrimalOptimal E d A b c x ∧ c ⬝ᵥ x = d ⬝ᵥ y + b ⬝ᵥ z := by
  obtain ⟨x, hx, hEq⟩ := exists_isMixedPrimalFeasible_of_isMixedDualOptimal hyz
  exact ⟨x, ⟨hx, fun _ hx' ↦ (mixed_weak_duality hx' hyz.isMixedDualFeasible).trans_eq hEq.symm⟩,
    hEq⟩

/-- **Zero-gap optimality characterization (mixed primal)**: over any linearly ordered field `K`,
`x` is mixed primal optimal iff `x` is mixed primal feasible and matches the objective value of some
mixed dual feasible `(y, z)`. -/
theorem isMixedPrimalOptimal_iff_exists_isMixedDualFeasible_eq
    {E : Matrix m₁ n K} {d : m₁ → K} {A : Matrix m₂ n K} {b : m₂ → K} {c x : n → K} :
    IsMixedPrimalOptimal E d A b c x ↔
      IsMixedPrimalFeasible E d A b x ∧
        ∃ (y : m₁ → K) (z : m₂ → K),
          IsMixedDualFeasible E A c y z ∧ c ⬝ᵥ x = d ⬝ᵥ y + b ⬝ᵥ z := by
  refine ⟨fun hx ↦ ?_, fun ⟨hx, y, z, hyz, hEq⟩ ↦
    ⟨hx, fun _ hx' ↦ (mixed_weak_duality hx' hyz).trans_eq hEq.symm⟩⟩
  obtain ⟨y, z, hyz, hEq⟩ := exists_isMixedDualFeasible_of_isMixedPrimalOptimal hx
  exact ⟨hx.isMixedPrimalFeasible, y, z, hyz, hEq.symm⟩

/-- **Zero-gap optimality characterization (mixed dual)**: over any linearly ordered field `K`,
`(y, z)` is mixed dual optimal iff `(y, z)` is mixed dual feasible and matches the objective
value of some mixed primal feasible `x`. -/
theorem isMixedDualOptimal_iff_exists_isMixedPrimalFeasible_eq
    {E : Matrix m₁ n K} {d : m₁ → K} {A : Matrix m₂ n K} {b : m₂ → K} {c : n → K}
    {y : m₁ → K} {z : m₂ → K} :
    IsMixedDualOptimal E d A b c y z ↔
      IsMixedDualFeasible E A c y z ∧
        ∃ x : n → K, IsMixedPrimalFeasible E d A b x ∧ c ⬝ᵥ x = d ⬝ᵥ y + b ⬝ᵥ z := by
  refine ⟨fun hyz ↦ ?_, fun ⟨hyz, x, hx, hEq⟩ ↦
    ⟨hyz, fun _ _ hyz' ↦ hEq.symm.trans_le (mixed_weak_duality hx hyz')⟩⟩
  obtain ⟨x, hx, hEq⟩ := exists_isMixedPrimalFeasible_of_isMixedDualOptimal hyz
  exact ⟨hyz.isMixedDualFeasible, x, hx, hEq⟩

/-- **Unconditional mixed LP strong duality from primal and dual feasibility**: over any linearly
ordered field `K`, whenever a mixed LP is both primal feasible and dual feasible, there exist
mixed primal optimal `x` and mixed dual optimal `(y, z)` attaining `c ⬝ᵥ x = d ⬝ᵥ y + b ⬝ᵥ z`. -/
theorem exists_isMixedPrimalOptimal_and_isMixedDualOptimal_of_feasible
    {E : Matrix m₁ n K} {d : m₁ → K} {A : Matrix m₂ n K} {b : m₂ → K} {c : n → K}
    (hP : ∃ x, IsMixedPrimalFeasible E d A b x)
    (hD : ∃ (y : m₁ → K) (z : m₂ → K), IsMixedDualFeasible E A c y z) :
    ∃ (x : n → K) (y : m₁ → K) (z : m₂ → K),
      IsMixedPrimalOptimal E d A b c x ∧ IsMixedDualOptimal E d A b c y z ∧
        c ⬝ᵥ x = d ⬝ᵥ y + b ⬝ᵥ z := by
  obtain ⟨x₀, hx₀⟩ := hP
  obtain ⟨y₀, z₀, hyz₀⟩ := hD
  obtain ⟨u, w, hu, hw, hEq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible
      ⟨splitSigned x₀, isIneqPrimalFeasible_mixed_of hx₀⟩
      ⟨Sum.elim (splitSigned (-y₀)) z₀, isIneqDualFeasible_mixed_of hyz₀⟩
  rw [mixedCost_dotProduct, mixedRHS_dotProduct, neg_inj] at hEq
  exact ⟨unsplitPrimal u, unsplitDualY w, unsplitDualZ w,
    isMixedPrimalOptimal_of_ineq hu, isMixedDualOptimal_of_ineq hw, hEq⟩

/-- **Unconditional mixed LP strong duality from primal feasibility and boundedness above**: over
any linearly ordered field `K`, if a mixed maximization LP is primal feasible and its primal
objective image is bounded above, then both primal and dual attain optimality with
`c ⬝ᵥ x = d ⬝ᵥ y + b ⬝ᵥ z`. -/
theorem exists_isMixedPrimalOptimal_and_isMixedDualOptimal_of_bddAbove
    {E : Matrix m₁ n K} {d : m₁ → K} {A : Matrix m₂ n K} {b : m₂ → K} {c : n → K}
    (hfeas : ∃ x, IsMixedPrimalFeasible E d A b x)
    (hbdd : BddAbove ((c ⬝ᵥ ·) '' {x | IsMixedPrimalFeasible E d A b x})) :
    ∃ (x : n → K) (y : m₁ → K) (z : m₂ → K),
      IsMixedPrimalOptimal E d A b c x ∧ IsMixedDualOptimal E d A b c y z ∧
        c ⬝ᵥ x = d ⬝ᵥ y + b ⬝ᵥ z := by
  obtain ⟨x₀, hx₀⟩ := hfeas
  obtain ⟨δ, hδ⟩ := hbdd
  have hbdd' : BddBelow ((mixedCost c ⬝ᵥ ·) ''
      {u | LinearProgramming.IsIneqPrimalFeasible (mixedMatrix E A) (mixedRHS d b) u}) :=
    ⟨-δ, by
      rintro _ ⟨u, hu, rfl⟩
      change -δ ≤ mixedCost c ⬝ᵥ u
      rw [mixedCost_dotProduct]
      exact neg_le_neg (hδ ⟨unsplitPrimal u, isMixedPrimalFeasible_of_ineq hu, rfl⟩)⟩
  obtain ⟨u, w, hu, hw, hEq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow
      ⟨splitSigned x₀, isIneqPrimalFeasible_mixed_of hx₀⟩ hbdd'
  rw [mixedCost_dotProduct, mixedRHS_dotProduct, neg_inj] at hEq
  exact ⟨unsplitPrimal u, unsplitDualY w, unsplitDualZ w,
    isMixedPrimalOptimal_of_ineq hu, isMixedDualOptimal_of_ineq hw, hEq⟩

end FieldStrongDuality

end MixedStrongDuality

section MixedRealSupInf
variable {m₁ m₂ n : Type*}

/-- The objective value of any mixed primal optimal solution over `ℝ` equals the supremum of the
mixed primal objective image. -/
theorem IsMixedPrimalOptimal.dotProduct_eq_sSup [Fintype n]
    {E : Matrix m₁ n ℝ} {d : m₁ → ℝ} {A : Matrix m₂ n ℝ} {b : m₂ → ℝ} {c x : n → ℝ}
    (hx : IsMixedPrimalOptimal E d A b c x) :
    c ⬝ᵥ x = sSup ((c ⬝ᵥ ·) '' {x' : n → ℝ | IsMixedPrimalFeasible E d A b x'}) :=
  (show IsGreatest ((c ⬝ᵥ ·) '' {x' : n → ℝ | IsMixedPrimalFeasible E d A b x'}) (c ⬝ᵥ x) from
    ⟨⟨x, hx.isMixedPrimalFeasible, rfl⟩,
      by rintro _ ⟨x', hx', rfl⟩; exact hx.dotProduct_le hx'⟩).csSup_eq.symm

/-- The objective value of any mixed dual optimal pair over `ℝ` equals the infimum of the mixed
dual objective image. -/
theorem IsMixedDualOptimal.dotProduct_add_eq_sInf [Fintype m₁] [Fintype m₂]
    {E : Matrix m₁ n ℝ} {d : m₁ → ℝ} {A : Matrix m₂ n ℝ} {b : m₂ → ℝ} {c : n → ℝ}
    {y : m₁ → ℝ} {z : m₂ → ℝ} (hyz : IsMixedDualOptimal E d A b c y z) :
    d ⬝ᵥ y + b ⬝ᵥ z =
      sInf ((fun p : (m₁ → ℝ) × (m₂ → ℝ) ↦ d ⬝ᵥ p.1 + b ⬝ᵥ p.2) ''
        {p : (m₁ → ℝ) × (m₂ → ℝ) | IsMixedDualFeasible E A c p.1 p.2}) :=
  (show IsLeast
      ((fun p : (m₁ → ℝ) × (m₂ → ℝ) ↦ d ⬝ᵥ p.1 + b ⬝ᵥ p.2) ''
        {p : (m₁ → ℝ) × (m₂ → ℝ) | IsMixedDualFeasible E A c p.1 p.2})
      (d ⬝ᵥ y + b ⬝ᵥ z) from
    ⟨⟨(y, z), hyz.isMixedDualFeasible, rfl⟩,
      by rintro _ ⟨⟨y', z'⟩, hyz', rfl⟩; exact hyz.le_dotProduct_add hyz'⟩).csInf_eq.symm

/-- For a mixed equality-and-inequality LP over `ℝ` that is both primal and dual feasible, the
supremal primal objective value equals the infimal dual objective value. -/
theorem sSup_mixedPrimalObj_eq_sInf_mixedDualObj_of_feasible
    [Fintype m₁] [Fintype m₂] [Fintype n]
    {E : Matrix m₁ n ℝ} {d : m₁ → ℝ} {A : Matrix m₂ n ℝ} {b : m₂ → ℝ} {c : n → ℝ}
    (hP : ∃ x, IsMixedPrimalFeasible E d A b x)
    (hD : ∃ (y : m₁ → ℝ) (z : m₂ → ℝ), IsMixedDualFeasible E A c y z) :
    sSup ((c ⬝ᵥ ·) '' {x : n → ℝ | IsMixedPrimalFeasible E d A b x}) =
      sInf ((fun p : (m₁ → ℝ) × (m₂ → ℝ) ↦ d ⬝ᵥ p.1 + b ⬝ᵥ p.2) ''
        {p : (m₁ → ℝ) × (m₂ → ℝ) | IsMixedDualFeasible E A c p.1 p.2}) := by
  obtain ⟨x, y, z, hx, hyz, hEq⟩ :=
    exists_isMixedPrimalOptimal_and_isMixedDualOptimal_of_feasible hP hD
  rw [← hx.dotProduct_eq_sSup, ← hyz.dotProduct_add_eq_sInf, hEq]

end MixedRealSupInf

/-! ### Nontrivial `Fin 2` non-vacuity and strong-duality witnesses -/

section Witnesses

private def witnessE : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
private def witnessD : Fin 1 → ℝ := fun _ ↦ 1
private def witnessA : Matrix (Fin 2) (Fin 2) ℝ := 1
private def witnessB : Fin 2 → ℝ := fun _ ↦ 2
private def witnessC : Fin 2 → ℝ := fun j ↦ if j = 0 then 3 else 1
private def witnessX : Fin 2 → ℝ := fun j ↦ if j = 0 then 2 else -1
private def witnessY : Fin 1 → ℝ := fun _ ↦ 1
private def witnessZ : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 0

private lemma witnessX_isMixedPrimalFeasible :
    IsMixedPrimalFeasible witnessE witnessD witnessA witnessB witnessX := by
  refine ⟨funext fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i
    simp [witnessE, witnessD, witnessX, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  · rw [witnessA, Matrix.one_mulVec]
    fin_cases i <;> norm_num [witnessB, witnessX]

private lemma witnessYZ_isMixedDualFeasible :
    IsMixedDualFeasible witnessE witnessA witnessC witnessY witnessZ := by
  refine ⟨fun i ↦ ?_, funext fun j ↦ ?_⟩
  · fin_cases i <;> norm_num [witnessZ]
  · rw [witnessA, Matrix.transpose_one, Matrix.one_mulVec]
    fin_cases j <;>
      norm_num [witnessE, witnessC, witnessY, witnessZ, Matrix.mulVec, dotProduct]

/-- Positive `Fin 2` witness for `IsMixedPrimalFeasible`, with a strictly negative free coordinate
`x 1 = -1`. -/
theorem exists_isMixedPrimalFeasible_fin2 :
    ∃ x : Fin 2 → ℝ,
      IsMixedPrimalFeasible (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) (fun _ ↦ 1)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 2) x :=
  ⟨witnessX, witnessX_isMixedPrimalFeasible⟩

/-- Negative `Fin 2` witness for `IsMixedPrimalFeasible`. -/
theorem exists_not_isMixedPrimalFeasible_fin2 :
    ∃ x : Fin 2 → ℝ,
      ¬ IsMixedPrimalFeasible (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) (fun _ ↦ 1)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 2) x :=
  ⟨fun _ ↦ 0, fun h ↦ by
    have h0 := congrFun h.mulVec_eq 0
    simp [Matrix.mulVec, dotProduct] at h0⟩

/-- Positive `Fin 2` witness for `IsMixedDualFeasible`. -/
theorem exists_isMixedDualFeasible_fin2 :
    ∃ (y : Fin 1 → ℝ) (z : Fin 2 → ℝ),
      IsMixedDualFeasible (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ))
        (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun j ↦ if j = 0 then 3 else 1) y z :=
  ⟨witnessY, witnessZ, witnessYZ_isMixedDualFeasible⟩

/-- Negative `Fin 2` witness for `IsMixedDualFeasible` (negative multiplier violates `0 ≤ z`). -/
theorem exists_not_isMixedDualFeasible_fin2 :
    ∃ (y : Fin 1 → ℝ) (z : Fin 2 → ℝ),
      ¬ IsMixedDualFeasible (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ))
        (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun j ↦ if j = 0 then 3 else 1) y z :=
  ⟨witnessY, fun _ ↦ -1, fun h ↦ by have h0 := h.nonneg 0; norm_num at h0⟩

/-- Coupled `Fin 2` witness for `IsMixedPrimalOptimal` and `IsMixedDualOptimal` with strong
duality `c ⬝ᵥ x = d ⬝ᵥ y + b ⬝ᵥ z = 5` and a strictly negative free variable `x 1 = -1`. -/
theorem exists_mixedStrongDuality_witness_fin2 :
    ∃ (E : Matrix (Fin 1) (Fin 2) ℝ) (d : Fin 1 → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
      (b c x : Fin 2 → ℝ) (y : Fin 1 → ℝ) (z : Fin 2 → ℝ),
      IsMixedPrimalOptimal E d A b c x ∧ IsMixedDualOptimal E d A b c y z ∧
        c ⬝ᵥ x = d ⬝ᵥ y + b ⬝ᵥ z := by
  have hx := witnessX_isMixedPrimalFeasible
  have hyz := witnessYZ_isMixedDualFeasible
  have hcs : ∀ i : Fin 2, witnessZ i * (witnessB i - (witnessA *ᵥ witnessX) i) = 0 := by
    intro i
    rw [witnessA, Matrix.one_mulVec]
    fin_cases i <;> simp [witnessB, witnessX, witnessZ]
  refine ⟨witnessE, witnessD, witnessA, witnessB, witnessC, witnessX, witnessY, witnessZ,
    isMixedPrimalOptimal_of_complementary_slackness hx hyz hcs,
    isMixedDualOptimal_of_complementary_slackness hx hyz hcs,
    (mixed_complementary_slackness_iff hx hyz).mpr hcs⟩

/-- Negative `Fin 2` witness for `IsMixedPrimalOptimal` (primal feasible yet suboptimal). -/
theorem exists_not_isMixedPrimalOptimal_fin2 :
    ∃ x : Fin 2 → ℝ,
      ¬ IsMixedPrimalOptimal (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) (fun _ ↦ 1)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 2) (fun j ↦ if j = 0 then 3 else 1) x := by
  refine ⟨fun j ↦ if j = 0 then 0 else 1, fun h ↦ ?_⟩
  have hle := h.dotProduct_le witnessX_isMixedPrimalFeasible
  simp [witnessX, dotProduct, Fin.sum_univ_two] at hle
  norm_num at hle

/-- Negative `Fin 2` witness for `IsMixedDualOptimal` (dual feasible yet strictly suboptimal). -/
theorem exists_not_isMixedDualOptimal_fin2 :
    ∃ (y : Fin 1 → ℝ) (z : Fin 2 → ℝ),
      ¬ IsMixedDualOptimal (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) (fun _ ↦ 1)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 2) (fun j ↦ if j = 0 then 3 else 1) y z := by
  refine ⟨fun _ ↦ 0, witnessC, fun h ↦ ?_⟩
  have hle := h.le_dotProduct_add witnessYZ_isMixedDualFeasible
  simp [witnessC, witnessY, witnessZ, dotProduct, Fin.sum_univ_two] at hle
  norm_num at hle

end Witnesses

end Papers.arxiv_2401_03556
