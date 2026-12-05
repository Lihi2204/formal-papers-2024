module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengmeng Gao, Dun Zhou, "Dynamics of a
   class of time-period strongly 2-cooperative system: Integer-valued Lyapunov function and
   embedding property of limit sets", arXiv:2401.08137, https://arxiv.org/abs/2401.08137, DOI:
   https://doi.org/10.1016/j.jde.2025.01.004. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08137.SignVariationStrata
public import Papers.arxiv_2401_08137.TwoPositiveMatrices

import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Sign-Parameterized Cyclic Matrix Positivity and Extremal Sign-Variation Strata

This module parameterizes the cyclic `2`-positivity predicates, open dense domain
$\Lambda_\delta$, sign-variation functional $\sigma_\delta$, extremal functionals
$\sigma_{\delta,m}, \sigma_{\delta,M}$, and active zero sets $I_{\delta,x}$ by an arbitrary sign
signature $\delta : \mathrm{Fin}\,n \to \{+1, -1\}$. When $\delta = \mathrm{feedbackSign}$
($\Delta = -1$), every notion reduces identically to the Section 3 definitions
(`IsTwoPositiveMatrix`, `lambdaSet`, `sigma`, `sigmaMin`, `sigmaMax`, `activeZeroSet`); when
$\delta = (1, \dots, 1)$ ($\Delta = +1$), the exact same structure handles positive cyclic feedback
systems after the Section 5.1 gauge reduction.

## Main declarations

- `Papers.arxiv_2401_08137.IsTwoPositiveWith`,
  `Papers.arxiv_2401_08137.IsStrictPrevTwoPositiveWith`,
  `Papers.arxiv_2401_08137.IsStrictNextTwoPositiveWith`,
  `Papers.arxiv_2401_08137.IsStronglyTwoPositiveWith`,
  `Papers.arxiv_2401_08137.strictPrevPerturbWith`,
  `Papers.arxiv_2401_08137.reverseFeedback`.
- `Papers.arxiv_2401_08137.lambdaSetWith`, `Papers.arxiv_2401_08137.sigmaWith`,
  `Papers.arxiv_2401_08137.sigmaMinWith`, `Papers.arxiv_2401_08137.sigmaMaxWith`,
  `Papers.arxiv_2401_08137.activeZeroSetWith`.
- Exact specialization bridges to `feedbackSign`: `isTwoPositiveWith_feedbackSign`,
  `lambdaSetWith_feedbackSign`, `sigmaWith_feedbackSign`, `sigmaMinWith_feedbackSign`,
  `sigmaMaxWith_feedbackSign`, `activeZeroSetWith_feedbackSign`.

## Source correspondence

Supports both the negative-feedback Section 3/4 theory (Eq. (3.2), Definition 3.1,
Proposition 3.3, Theorem 4.2) and the Section 5.1–5.2 general cyclic-signature reduction
(Section 5.1, Theorem 5.1).
-/

public section

namespace Papers.arxiv_2401_08137

open Filter Function Set Topology

section SignParamMatrices

variable {n : ℕ} [NeZero n]

/-- Sign-parameterized non-strict cyclic `2`-positive matrix condition for a sign vector
`δ : Fin n → ℝ`. -/
def IsTwoPositiveWith (δ : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j : Fin n, j ≠ i → j ≠ ODE.cyclicPrev i → j ≠ ODE.cyclicNext i → A i j = 0) ∧
  (∀ i : Fin n, 0 ≤ δ i * A i (ODE.cyclicPrev i)) ∧
  (∀ i : Fin n, 0 ≤ δ (ODE.cyclicNext i) * A i (ODE.cyclicNext i))

theorem isTwoPositiveWith_def (δ : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    IsTwoPositiveWith δ A =
      ((∀ i j : Fin n, j ≠ i → j ≠ ODE.cyclicPrev i → j ≠ ODE.cyclicNext i → A i j = 0) ∧
      (∀ i : Fin n, 0 ≤ δ i * A i (ODE.cyclicPrev i)) ∧
      (∀ i : Fin n, 0 ≤ δ (ODE.cyclicNext i) * A i (ODE.cyclicNext i))) := (rfl)

@[simp, grind =]
theorem isTwoPositiveWith_iff {δ : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) ℝ} :
    IsTwoPositiveWith δ A ↔
      (∀ i j : Fin n, j ≠ i → j ≠ ODE.cyclicPrev i → j ≠ ODE.cyclicNext i → A i j = 0) ∧
      (∀ i : Fin n, 0 ≤ δ i * A i (ODE.cyclicPrev i)) ∧
      (∀ i : Fin n, 0 ≤ δ (ODE.cyclicNext i) * A i (ODE.cyclicNext i)) := Iff.rfl

theorem isTwoPositiveWith_feedbackSign (A : Matrix (Fin n) (Fin n) ℝ) :
    IsTwoPositiveWith feedbackSign A ↔ IsTwoPositiveMatrix A := by
  rw [isTwoPositiveWith_iff, isTwoPositiveMatrix_iff]

/-- Sign-parameterized strict-subdiagonal cyclic `2`-positive condition. -/
def IsStrictPrevTwoPositiveWith (δ : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsTwoPositiveWith δ A ∧ ∀ i : Fin n, 0 < δ i * A i (ODE.cyclicPrev i)

theorem isStrictPrevTwoPositiveWith_def (δ : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    IsStrictPrevTwoPositiveWith δ A =
      (IsTwoPositiveWith δ A ∧ ∀ i : Fin n, 0 < δ i * A i (ODE.cyclicPrev i)) := (rfl)

@[simp, grind =]
theorem isStrictPrevTwoPositiveWith_iff {δ : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) ℝ} :
    IsStrictPrevTwoPositiveWith δ A ↔
      IsTwoPositiveWith δ A ∧ ∀ i : Fin n, 0 < δ i * A i (ODE.cyclicPrev i) := Iff.rfl

theorem isStrictPrevTwoPositiveWith_feedbackSign (A : Matrix (Fin n) (Fin n) ℝ) :
    IsStrictPrevTwoPositiveWith feedbackSign A ↔ IsStrictPrevTwoPositiveMatrix A := by
  rw [isStrictPrevTwoPositiveWith_iff, isStrictPrevTwoPositiveMatrix_iff,
    isTwoPositiveWith_feedbackSign]

/-- Sign-parameterized strict-superdiagonal cyclic `2`-positive condition. -/
def IsStrictNextTwoPositiveWith (δ : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsTwoPositiveWith δ A ∧ ∀ i : Fin n, 0 < δ (ODE.cyclicNext i) * A i (ODE.cyclicNext i)

theorem isStrictNextTwoPositiveWith_def (δ : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    IsStrictNextTwoPositiveWith δ A =
      (IsTwoPositiveWith δ A ∧ ∀ i : Fin n, 0 < δ (ODE.cyclicNext i) * A i (ODE.cyclicNext i)) :=
  (rfl)

@[simp, grind =]
theorem isStrictNextTwoPositiveWith_iff {δ : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) ℝ} :
    IsStrictNextTwoPositiveWith δ A ↔
      IsTwoPositiveWith δ A ∧ ∀ i : Fin n, 0 < δ (ODE.cyclicNext i) * A i (ODE.cyclicNext i) :=
  Iff.rfl

theorem isStrictNextTwoPositiveWith_feedbackSign (A : Matrix (Fin n) (Fin n) ℝ) :
    IsStrictNextTwoPositiveWith feedbackSign A ↔ IsStrictNextTwoPositiveMatrix A := by
  rw [isStrictNextTwoPositiveWith_iff, isStrictNextTwoPositiveMatrix_iff,
    isTwoPositiveWith_feedbackSign]

/-- Sign-parameterized strongly `2`-positive condition (strict subdiagonal or superdiagonal). -/
def IsStronglyTwoPositiveWith (δ : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsStrictPrevTwoPositiveWith δ A ∨ IsStrictNextTwoPositiveWith δ A

theorem isStronglyTwoPositiveWith_def (δ : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    IsStronglyTwoPositiveWith δ A =
      (IsStrictPrevTwoPositiveWith δ A ∨ IsStrictNextTwoPositiveWith δ A) := (rfl)

@[simp]
theorem isStronglyTwoPositiveWith_feedbackSign (A : Matrix (Fin n) (Fin n) ℝ) :
    IsStronglyTwoPositiveWith feedbackSign A ↔ IsStronglyTwoPositiveMatrix A := by
  rw [isStronglyTwoPositiveWith_def, isStronglyTwoPositiveMatrix_iff_strict_prev_or_next,
    isStrictPrevTwoPositiveWith_feedbackSign, isStrictNextTwoPositiveWith_feedbackSign]

theorem isClosed_setOf_isTwoPositiveWith (δ : Fin n → ℝ) :
    IsClosed {A : Matrix (Fin n) (Fin n) ℝ | IsTwoPositiveWith δ A} := by
  have h1 : IsClosed {A : Matrix (Fin n) (Fin n) ℝ |
      ∀ i j : Fin n, j ≠ i → j ≠ ODE.cyclicPrev i → j ≠ ODE.cyclicNext i → A i j = 0} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ ?_
    exact isClosed_eq ((continuous_apply j).comp (continuous_apply i)) continuous_const
  have h2 : IsClosed {A : Matrix (Fin n) (Fin n) ℝ |
      ∀ i : Fin n, 0 ≤ δ i * A i (ODE.cyclicPrev i)} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun i ↦ isClosed_le continuous_const ?_
    exact continuous_const.mul ((continuous_apply (ODE.cyclicPrev i)).comp (continuous_apply i))
  have h3 : IsClosed {A : Matrix (Fin n) (Fin n) ℝ |
      ∀ i : Fin n, 0 ≤ δ (ODE.cyclicNext i) * A i (ODE.cyclicNext i)} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun i ↦ isClosed_le continuous_const ?_
    exact continuous_const.mul ((continuous_apply (ODE.cyclicNext i)).comp (continuous_apply i))
  exact h1.inter (h2.inter h3)

/-- Adding `ε * δ i` to the `(i, cyclicPrev i)` entry of a matrix. -/
def strictPrevPerturbWith (δ : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ A i j + if j = ODE.cyclicPrev i then ε * δ i else 0

@[simp, grind =]
theorem strictPrevPerturbWith_apply (δ : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (i j : Fin n) :
    strictPrevPerturbWith δ A ε i j =
      A i j + if j = ODE.cyclicPrev i then ε * δ i else 0 := (rfl)

theorem isStrictPrevTwoPositiveWith_strictPrevPerturbWith (hn : 3 ≤ n) {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsTwoPositiveWith δ A) {ε : ℝ} (hε : 0 < ε) :
    IsStrictPrevTwoPositiveWith δ (strictPrevPerturbWith δ A ε) := by
  have hprev : ∀ i : Fin n,
      0 < δ i * strictPrevPerturbWith δ A ε i (ODE.cyclicPrev i) := fun i ↦ by
    rw [strictPrevPerturbWith_apply]
    simp only [↓reduceIte]
    have hsq : δ i * δ i = 1 := by rcases hδ i with h | h <;> simp [h]
    have hmul : δ i * (A i (ODE.cyclicPrev i) + ε * δ i) =
        δ i * A i (ODE.cyclicPrev i) + ε := by
      calc δ i * (A i (ODE.cyclicPrev i) + ε * δ i)
          = δ i * A i (ODE.cyclicPrev i) + ε * (δ i * δ i) := by ring
        _ = δ i * A i (ODE.cyclicPrev i) + ε := by rw [hsq, mul_one]
    rw [hmul]
    linarith [hA.2.1 i]
  refine ⟨⟨?_, fun i ↦ (hprev i).le, ?_⟩, hprev⟩
  · intro i j hne hp hnx
    simp only [strictPrevPerturbWith_apply, hp, ↓reduceIte, add_zero]
    exact hA.1 i j hne hp hnx
  · intro i
    simp only [strictPrevPerturbWith_apply, cyclicNext_ne_cyclicPrev hn i, ↓reduceIte, add_zero]
    exact hA.2.2 i

/-- Reversed cyclic sign signature `δRev i = δ (cyclicNext (reversePerm n i))`. -/
def reverseFeedback (δ : Fin n → ℝ) (i : Fin n) : ℝ :=
  δ (ODE.cyclicNext (reversePerm n i))

theorem reverseFeedback_apply (δ : Fin n → ℝ) (i : Fin n) :
    reverseFeedback δ i = δ (ODE.cyclicNext (reversePerm n i)) := (rfl)

theorem reverseFeedback_pm_one {δ : Fin n → ℝ} (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1)
    (i : Fin n) : reverseFeedback δ i = 1 ∨ reverseFeedback δ i = -1 :=
  hδ _

@[simp]
theorem reverseFeedback_cyclicNext (δ : Fin n → ℝ) (i : Fin n) :
    reverseFeedback δ (ODE.cyclicNext i) = δ (reversePerm n i) := by
  rw [reverseFeedback_apply, reversePerm_cyclicNext, ODE.cyclicNext_cyclicPrev]

theorem isTwoPositiveWith_reverseConj_iff (δ : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    IsTwoPositiveWith (reverseFeedback δ) (reverseConj A) ↔ IsTwoPositiveWith δ A := by
  constructor
  · rintro ⟨hz, hp, hn⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i j hne hpr hnx
      have h := hz (reversePerm n i) (reversePerm n j)
        (fun heq ↦ hne ((reversePerm n).injective heq))
        (fun heq ↦ hnx (by simpa [reversePerm_cyclicPrev] using congrArg (reversePerm n) heq))
        (fun heq ↦ hpr (by simpa [reversePerm_cyclicNext] using congrArg (reversePerm n) heq))
      simpa [reverseConj_apply] using h
    · intro i
      have h := hn (reversePerm n i)
      simpa [reverseConj_apply, reverseFeedback_cyclicNext, reversePerm_cyclicNext] using h
    · intro i
      have h := hp (reversePerm n i)
      simpa [reverseConj_apply, reverseFeedback_apply, reversePerm_cyclicPrev] using h
  · rintro ⟨hz, hp, hn⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i j hne hpr hnx
      rw [reverseConj_apply]
      refine hz (reversePerm n i) (reversePerm n j)
        (fun heq ↦ hne ((reversePerm n).injective heq)) ?_ ?_
      · intro heq; apply hnx
        simpa [reversePerm_cyclicPrev] using congrArg (reversePerm n) heq
      · intro heq; apply hpr
        simpa [reversePerm_cyclicNext] using congrArg (reversePerm n) heq
    · intro i
      rw [reverseConj_apply, reverseFeedback_apply, reversePerm_cyclicPrev]
      exact hn (reversePerm n i)
    · intro i
      rw [reverseConj_apply, reverseFeedback_cyclicNext, reversePerm_cyclicNext]
      exact hp (reversePerm n i)

theorem isStrictPrevTwoPositiveWith_reverseConj_iff (δ : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    IsStrictPrevTwoPositiveWith (reverseFeedback δ) (reverseConj A) ↔
      IsStrictNextTwoPositiveWith δ A := by
  rw [IsStrictPrevTwoPositiveWith, IsStrictNextTwoPositiveWith,
    isTwoPositiveWith_reverseConj_iff]
  refine and_congr_right fun _ ↦ ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · have hi := h (reversePerm n i)
    simpa [reverseConj_apply, reverseFeedback_apply, reversePerm_cyclicPrev] using hi
  · rw [reverseConj_apply, reverseFeedback_apply, reversePerm_cyclicPrev]
    exact h (reversePerm n i)

end SignParamMatrices

section SignParamSigma

variable {n : ℕ} [NeZero n]

/-- Sign-parameterized open dense domain $\Lambda_\delta$. -/
def lambdaSetWith (δ : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ |
    ∀ i : Fin n, x i = 0 →
      δ i * δ (ODE.cyclicNext i) * x (ODE.cyclicNext i) * x (ODE.cyclicPrev i) < 0}

theorem lambdaSetWith_def (δ : Fin n → ℝ) :
    lambdaSetWith δ =
      {x : Fin n → ℝ |
        ∀ i : Fin n, x i = 0 →
          δ i * δ (ODE.cyclicNext i) * x (ODE.cyclicNext i) * x (ODE.cyclicPrev i) < 0} :=
  (rfl)

@[simp, grind =]
theorem mem_lambdaSetWith_iff {δ : Fin n → ℝ} {x : Fin n → ℝ} :
    x ∈ lambdaSetWith δ ↔
      ∀ i : Fin n, x i = 0 →
        δ i * δ (ODE.cyclicNext i) * x (ODE.cyclicNext i) * x (ODE.cyclicPrev i) < 0 :=
  Iff.rfl

@[simp]
theorem lambdaSetWith_feedbackSign :
    lambdaSetWith (n := n) feedbackSign = lambdaSet := by
  ext x
  rw [mem_lambdaSetWith_iff, mem_lambdaSet_iff]

theorem nonZeroSet_subset_lambdaSetWith (δ : Fin n → ℝ) :
    nonZeroSet (n := n) ⊆ lambdaSetWith δ :=
  fun _ hx i hxi ↦ absurd hxi (mem_nonZeroSet_iff.mp hx i)

theorem zero_notMem_lambdaSetWith (δ : Fin n → ℝ) : (0 : Fin n → ℝ) ∉ lambdaSetWith δ := by
  intro h
  have h0 := h (0 : Fin n) rfl
  simp at h0

theorem ne_zero_of_mem_lambdaSetWith {δ : Fin n → ℝ} {x : Fin n → ℝ}
    (hx : x ∈ lambdaSetWith δ) : x ≠ 0 :=
  fun h ↦ zero_notMem_lambdaSetWith δ (h ▸ hx)

theorem adjacent_ne_zero_of_mem_lambdaSetWith {δ : Fin n → ℝ} {x : Fin n → ℝ}
    (hx : x ∈ lambdaSetWith δ) (i : Fin n) :
    x i ≠ 0 ∨ x (ODE.cyclicNext i) ≠ 0 := by
  by_contra h
  push Not at h
  have hlt := hx i h.1
  rw [h.2, mul_zero, zero_mul] at hlt
  exact lt_irrefl _ hlt

theorem adjacent_pair_ne_zero_of_mem_lambdaSetWith {δ : Fin n → ℝ} {x : Fin n → ℝ}
    (hx : x ∈ lambdaSetWith δ) (i : Fin n) :
    (x i, x (ODE.cyclicNext i)) ≠ (0, 0) := by
  intro h
  rcases Prod.ext_iff.mp h with ⟨h1, h2⟩
  exact (adjacent_ne_zero_of_mem_lambdaSetWith hx i).elim (fun hn ↦ hn h1) (fun hn ↦ hn h2)

theorem isOpen_lambdaSetWith (δ : Fin n → ℝ) : IsOpen (lambdaSetWith δ) := by
  have heq : lambdaSetWith δ =
      ⋂ i : Fin n,
        {x : Fin n → ℝ | x i ≠ 0} ∪
          {x : Fin n → ℝ |
            δ i * δ (ODE.cyclicNext i) * x (ODE.cyclicNext i) * x (ODE.cyclicPrev i) < 0} := by
    ext x
    simp only [mem_lambdaSetWith_iff, Set.mem_iInter, Set.mem_union, Set.mem_ofPred_eq, ne_eq]
    exact forall_congr' fun _ ↦ by tauto
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  refine (isOpen_ne.preimage (continuous_apply i)).union ?_
  have hcont : Continuous (fun x : Fin n → ℝ ↦
      δ i * δ (ODE.cyclicNext i) * x (ODE.cyclicNext i) * x (ODE.cyclicPrev i)) :=
    ((continuous_const.mul (continuous_apply (ODE.cyclicNext i))).mul
      (continuous_apply (ODE.cyclicPrev i)))
  exact isOpen_lt hcont continuous_const

theorem dense_lambdaSetWith (δ : Fin n → ℝ) : Dense (lambdaSetWith δ) :=
  dense_nonZeroSet.mono (nonZeroSet_subset_lambdaSetWith δ)

/-- Sign-parameterized integer-valued Lyapunov functional $\sigma_\delta$. -/
noncomputable def sigmaWith (δ : Fin n → ℝ) (x : Fin n → ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ δ i * x i * x (ODE.cyclicPrev i) < 0).card +
  (Finset.univ.filter fun i : Fin n ↦ x i = 0).card

theorem sigmaWith_def (δ : Fin n → ℝ) (x : Fin n → ℝ) :
    sigmaWith δ x =
      (Finset.univ.filter fun i : Fin n ↦ δ i * x i * x (ODE.cyclicPrev i) < 0).card +
      (Finset.univ.filter fun i : Fin n ↦ x i = 0).card := (rfl)

@[simp]
theorem sigmaWith_feedbackSign (x : Fin n → ℝ) :
    sigmaWith feedbackSign x = sigma x := by
  rw [sigmaWith_def, sigma_def]

theorem sigmaWith_eq_card_le_zero_of_mem_nonZeroSet (δ : Fin n → ℝ) {x : Fin n → ℝ}
    (hx : x ∈ nonZeroSet) (hδne : ∀ i : Fin n, δ i ≠ 0) :
    sigmaWith δ x =
      (Finset.univ.filter fun i : Fin n ↦ δ i * x i * x (ODE.cyclicPrev i) ≤ 0).card := by
  rw [sigmaWith_def]
  have hx' := mem_nonZeroSet_iff.mp hx
  have hz : Finset.univ.filter (fun i : Fin n ↦ x i = 0) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun i _ ↦ hx' i
  rw [hz, Finset.card_empty, add_zero]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hne : δ i * x i * x (ODE.cyclicPrev i) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hδne i) (hx' i)) (hx' (ODE.cyclicPrev i))
  exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle hne⟩

theorem sigmaWith_le_n (δ : Fin n → ℝ) (x : Fin n → ℝ) : sigmaWith δ x ≤ n := by
  rw [sigmaWith_def]
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin n ↦ δ i * x i * x (ODE.cyclicPrev i) < 0)
      (Finset.univ.filter fun i : Fin n ↦ x i = 0) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    rw [hi2, mul_zero, zero_mul] at hi1
    exact lt_irrefl _ hi1
  rw [← Finset.card_union_of_disjoint hdisj]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

theorem mem_lambdaSetWith_neg_iff (δ : Fin n → ℝ) {x : Fin n → ℝ} :
    -x ∈ lambdaSetWith δ ↔ x ∈ lambdaSetWith δ := by
  simp only [mem_lambdaSetWith_iff, Pi.neg_apply, neg_eq_zero, mul_neg, neg_mul, neg_neg]

theorem sigmaWith_neg (δ : Fin n → ℝ) (x : Fin n → ℝ) : sigmaWith δ (-x) = sigmaWith δ x := by
  rw [sigmaWith_def, sigmaWith_def]
  congr 1 <;> · congr 1; ext i; simp [mul_neg, neg_mul]

theorem sigmaWith_smul (δ : Fin n → ℝ) {c : ℝ} (hc : c ≠ 0) (x : Fin n → ℝ) :
    sigmaWith δ (c • x) = sigmaWith δ x := by
  rw [sigmaWith_def, sigmaWith_def]
  have hc2 : 0 < c * c := mul_self_pos.mpr hc
  congr 1
  · congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.smul_apply, smul_eq_mul]
    have hrew : δ i * (c * x i) * (c * x (ODE.cyclicPrev i)) =
        (c * c) * (δ i * x i * x (ODE.cyclicPrev i)) := by ring
    rw [hrew, mul_neg_iff]
    exact ⟨fun h ↦ h.elim (fun h ↦ h.2) (fun h ↦ absurd h.1 hc2.not_gt), fun h ↦ Or.inl ⟨hc2, h⟩⟩
  · congr 1; ext i; simp [hc]

theorem mem_lambdaSetWith_smul_iff (δ : Fin n → ℝ) {c : ℝ} (hc : c ≠ 0) {x : Fin n → ℝ} :
    c • x ∈ lambdaSetWith δ ↔ x ∈ lambdaSetWith δ := by
  have hc2 : 0 < c * c := mul_self_pos.mpr hc
  simp only [mem_lambdaSetWith_iff, Pi.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right hc]
  refine forall_congr' fun i ↦ forall_congr' fun _ ↦ ?_
  have hrew : δ i * δ (ODE.cyclicNext i) * (c * x (ODE.cyclicNext i)) *
      (c * x (ODE.cyclicPrev i)) =
      (c * c) * (δ i * δ (ODE.cyclicNext i) * x (ODE.cyclicNext i) * x (ODE.cyclicPrev i)) := by
    ring
  rw [hrew, mul_neg_iff]
  exact ⟨fun h ↦ h.elim (fun h ↦ h.2) (fun h ↦ absurd h.1 hc2.not_gt), fun h ↦ Or.inl ⟨hc2, h⟩⟩

theorem sigmaWith_comp_reversePerm (δ : Fin n → ℝ) (x : Fin n → ℝ) :
    sigmaWith (reverseFeedback δ) (x ∘ reversePerm n) = sigmaWith δ x := by
  rw [sigmaWith_def, sigmaWith_def]
  congr 1
  · let e : Fin n ≃ Fin n := (reversePerm n).trans (ODE.cyclicNextEquiv n)
    refine Finset.card_bij (fun i _ ↦ e i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
      rw [reverseFeedback_apply, ← reversePerm_cyclicPrev] at hi
      change δ (ODE.cyclicNext (reversePerm n i)) * x (ODE.cyclicNext (reversePerm n i)) *
          x (ODE.cyclicPrev (ODE.cyclicNext (reversePerm n i))) < 0
      rwa [ODE.cyclicPrev_cyclicNext, ← reversePerm_cyclicPrev, mul_right_comm]
    · intro a _ b _ h; exact e.injective h
    · intro j hj
      refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hj ⊢
      have he : ODE.cyclicNext (reversePerm n (e.symm j)) = j := e.apply_symm_apply j
      have hep : reversePerm n (ODE.cyclicPrev (e.symm j)) = j := by
        rw [reversePerm_cyclicPrev]; exact he
      have hpr : reversePerm n (e.symm j) = ODE.cyclicPrev j := by
        calc reversePerm n (e.symm j)
            = ODE.cyclicPrev (ODE.cyclicNext (reversePerm n (e.symm j))) :=
                (ODE.cyclicPrev_cyclicNext _).symm
          _ = ODE.cyclicPrev j := congrArg ODE.cyclicPrev he
      rw [reverseFeedback_apply, he, hpr, hep, mul_right_comm]
      exact hj
  · refine Finset.card_bij (fun i _ ↦ reversePerm n i) ?_ ?_ ?_
    · intro i hi; simpa using hi
    · intro a _ b _ h; exact (reversePerm n).injective h
    · intro j hj; exact ⟨reversePerm n j, by simpa using hj, by simp⟩

theorem mem_lambdaSetWith_comp_reversePerm_iff (δ : Fin n → ℝ) {x : Fin n → ℝ} :
    (x ∘ reversePerm n) ∈ lambdaSetWith (reverseFeedback δ) ↔ x ∈ lambdaSetWith δ := by
  constructor
  · intro h i hxi
    have h0 := h (reversePerm n i) (by simpa using hxi)
    simp only [Function.comp_apply] at h0
    rw [reverseFeedback_cyclicNext, reverseFeedback_apply,
      reversePerm_cyclicNext, reversePerm_cyclicPrev,
      reversePerm_reversePerm] at h0
    have hrew : δ (ODE.cyclicNext i) * δ i * x (ODE.cyclicPrev i) * x (ODE.cyclicNext i) =
        δ i * δ (ODE.cyclicNext i) * x (ODE.cyclicNext i) * x (ODE.cyclicPrev i) := by
      ring
    rwa [hrew] at h0
  · intro h i hzi
    have h0 := h (reversePerm n i) hzi
    simp only [Function.comp_apply]
    rw [reverseFeedback_cyclicNext, reverseFeedback_apply,
      reversePerm_cyclicNext, reversePerm_cyclicPrev]
    have hrew : δ (ODE.cyclicNext (reversePerm n i)) * δ (reversePerm n i) *
        x (ODE.cyclicPrev (reversePerm n i)) * x (ODE.cyclicNext (reversePerm n i)) =
        δ (reversePerm n i) * δ (ODE.cyclicNext (reversePerm n i)) *
          x (ODE.cyclicNext (reversePerm n i)) * x (ODE.cyclicPrev (reversePerm n i)) := by
      ring
    rwa [hrew]

private lemma sigmaWith_eq_sum_indicator (δ : Fin n → ℝ) (z : Fin n → ℝ) :
    sigmaWith δ z =
      ∑ i : Fin n,
        ((if δ i * z i * z (ODE.cyclicPrev i) < 0 then 1 else 0) +
          (if z i = 0 then 1 else 0)) := by
  rw [sigmaWith_def, Finset.sum_add_distrib]
  congr 1 <;> rw [Finset.card_filter]

/-- Sign-agreement invariance of `sigmaWith δ` on `lambdaSetWith δ`. -/
theorem sigmaWith_eq_of_lambdaSetWith_sign_agree {δ : Fin n → ℝ} {x y : Fin n → ℝ}
    (hx : x ∈ lambdaSetWith δ) (hy : y ∈ lambdaSetWith δ)
    (hagree : ∀ j : Fin n, x j ≠ 0 → 0 < x j * y j) :
    sigmaWith δ y = sigmaWith δ x := by
  classical
  rcases Nat.lt_trichotomy n 1 with hn0 | hn1 | _
  · exact absurd (NeZero.pos n) (by omega)
  · have hx0 : x (0 : Fin n) ≠ 0 := by
      intro h; have hlt := hx 0 h
      rw [show ODE.cyclicNext (0 : Fin n) = 0 by ext; simp [hn1], h, mul_zero, zero_mul] at hlt
      exact lt_irrefl _ hlt
    have hy0 : y (0 : Fin n) ≠ 0 := fun h ↦ by
      have hp := hagree 0 hx0; rw [h, mul_zero] at hp; exact lt_irrefl _ hp
    have heq1 : ∀ z : Fin n → ℝ, z (0 : Fin n) ≠ 0 →
        sigmaWith δ z = if δ 0 < 0 then 1 else 0 := fun z hz ↦ by
      rw [sigmaWith_eq_sum_indicator]
      have hu : (Finset.univ : Finset (Fin n)) = {0} := by
        ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Fin.ext (by have := i.isLt; omega)
      rw [hu, Finset.sum_singleton]
      have hprev : ODE.cyclicPrev (0 : Fin n) = 0 := by ext; simp [hn1]
      rw [hprev]
      have hsq : 0 < z 0 * z 0 := mul_self_pos.mpr hz
      have hneg_iff : δ 0 * z 0 * z 0 < 0 ↔ δ 0 < 0 := by
        rw [mul_assoc, mul_neg_iff]
        exact ⟨fun h ↦ h.elim (fun h ↦ absurd h.2 hsq.not_gt) (fun h ↦ h.1),
          fun h ↦ Or.inr ⟨h, hsq⟩⟩
      simp only [hz, ↓reduceIte, add_zero, hneg_iff]
    exact (heq1 y hy0).trans (heq1 x hx0).symm
  · let eNeg (z : Fin n → ℝ) (i : Fin n) : ℕ :=
      if δ i * z i * z (ODE.cyclicPrev i) < 0 then 1 else 0
    let zAt (z : Fin n → ℝ) (i : Fin n) : ℕ := if z i = 0 then 1 else 0
    let Z : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ x i = 0
    have hZ_next : ∀ i ∈ Z, ODE.cyclicNext i ∉ Z := fun i hi hnext ↦ by
      simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hi hnext
      exact (adjacent_ne_zero_of_mem_lambdaSetWith hx i).elim (fun h ↦ h hi) (fun h ↦ h hnext)
    have hdisj : Disjoint Z (Z.image ODE.cyclicNext) := by
      rw [Finset.disjoint_left]; intro i hi himg
      rw [Finset.mem_image] at himg
      rcases himg with ⟨j, hj, rfl⟩; exact hZ_next j hj hi
    have hsplit_eNeg : ∀ z : Fin n → ℝ,
        (∑ i : Fin n, eNeg z i) =
          (∑ i ∈ Z, eNeg z i) + (∑ i ∈ Z, eNeg z (ODE.cyclicNext i)) +
          (∑ i ∈ Finset.univ \ (Z ∪ Z.image ODE.cyclicNext), eNeg z i) := fun z ↦ by
      have hsum_union : (∑ i ∈ Z ∪ Z.image ODE.cyclicNext, eNeg z i) =
          (∑ i ∈ Z, eNeg z i) + (∑ i ∈ Z, eNeg z (ODE.cyclicNext i)) :=
        (Finset.sum_union hdisj).trans <|
          congrArg _ (Finset.sum_image (fun _ _ _ _ hab ↦ ODE.cyclicNext_injective hab))
      rw [← Finset.sum_sdiff (Finset.subset_univ (Z ∪ Z.image ODE.cyclicNext)), hsum_union]; ring
    have hsplit_zAt : ∀ z : Fin n → ℝ, (∀ i ∉ Z, z i ≠ 0) →
        (∑ i : Fin n, zAt z i) = ∑ i ∈ Z, zAt z i := fun z hnz ↦ by
      rw [← Finset.sum_sdiff (Finset.subset_univ Z)]
      have h0 : ∑ i ∈ Finset.univ \ Z, zAt z i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [zAt, hnz i (Finset.mem_sdiff.mp hi).2]
      rw [h0, zero_add]
    have hxy_nz : ∀ i ∉ Z, y i ≠ 0 := fun i hi hyi ↦ by
      simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hp := hagree i hi; rw [hyi, mul_zero] at hp; exact lt_irrefl _ hp
    have hxx_nz : ∀ i ∉ Z, x i ≠ 0 := fun i hi ↦ by simpa [Z] using hi
    have hblock : ∀ z : Fin n → ℝ,
        (∀ j, x j ≠ 0 → 0 < x j * z j) → z ∈ lambdaSetWith δ →
        ∀ i ∈ Z, zAt z i + eNeg z i + eNeg z (ODE.cyclicNext i) = 1 := by
      intro z hzag _ i hi
      simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hxi_prev : x (ODE.cyclicPrev i) ≠ 0 := by
        have h := adjacent_ne_zero_of_mem_lambdaSetWith hx (ODE.cyclicPrev i)
        rw [ODE.cyclicNext_cyclicPrev] at h; exact h.resolve_right (not_not.mpr hi)
      have hxi_next : x (ODE.cyclicNext i) ≠ 0 :=
        (adjacent_ne_zero_of_mem_lambdaSetWith hx i).resolve_left (not_not.mpr hi)
      have hzi_prev : z (ODE.cyclicPrev i) ≠ 0 := fun h ↦ by
        have hp := hzag _ hxi_prev; rw [h, mul_zero] at hp; exact lt_irrefl _ hp
      have hzi_next : z (ODE.cyclicNext i) ≠ 0 := fun h ↦ by
        have hp := hzag _ hxi_next; rw [h, mul_zero] at hp; exact lt_irrefl _ hp
      by_cases hzi : z i = 0
      · simp [zAt, eNeg, hzi]
      · have hprod_x : δ i * δ (ODE.cyclicNext i) * x (ODE.cyclicNext i) *
            x (ODE.cyclicPrev i) < 0 := hx i hi
        have hprod_z : δ i * δ (ODE.cyclicNext i) * z (ODE.cyclicNext i) *
            z (ODE.cyclicPrev i) < 0 := by
          have hp1 := hzag _ hxi_prev; have hp2 := hzag _ hxi_next
          have hmul : (x (ODE.cyclicNext i) * z (ODE.cyclicNext i)) *
              (x (ODE.cyclicPrev i) * z (ODE.cyclicPrev i)) *
              (δ i * δ (ODE.cyclicNext i) * z (ODE.cyclicNext i) * z (ODE.cyclicPrev i)) =
              (z (ODE.cyclicNext i) ^ 2 * z (ODE.cyclicPrev i) ^ 2) *
                (δ i * δ (ODE.cyclicNext i) * x (ODE.cyclicNext i) * x (ODE.cyclicPrev i)) := by
            ring
          have hpos_xz := mul_pos hp2 hp1
          have hpos_sq := mul_pos (sq_pos_of_ne_zero hzi_next) (sq_pos_of_ne_zero hzi_prev)
          have hneg_rhs := mul_neg_of_pos_of_neg hpos_sq hprod_x
          rw [← hmul] at hneg_rhs
          exact (mul_neg_iff.mp hneg_rhs).elim (fun h ↦ h.2)
            (fun h ↦ absurd h.1 hpos_xz.not_gt)
        let a := δ i * z i * z (ODE.cyclicPrev i)
        let b := δ (ODE.cyclicNext i) * z (ODE.cyclicNext i) * z i
        have hab : a * b < 0 := by
          have hrew : a * b = (δ i * δ (ODE.cyclicNext i) * z (ODE.cyclicNext i) *
              z (ODE.cyclicPrev i)) * z i ^ 2 := by dsimp [a, b]; ring
          rw [hrew]; exact mul_neg_of_neg_of_pos hprod_z (sq_pos_of_ne_zero hzi)
        have hprev_eq : ODE.cyclicPrev (ODE.cyclicNext i) = i := ODE.cyclicPrev_cyclicNext i
        simp only [zAt, eNeg, hzi, ↓reduceIte, hprev_eq, zero_add]
        rcases mul_neg_iff.mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · change (if a < 0 then 1 else 0) + (if b < 0 then 1 else 0) = 1
          simp [ha.not_gt, hb]
        · change (if a < 0 then 1 else 0) + (if b < 0 then 1 else 0) = 1
          simp [ha, hb.not_gt]
    have hrest : ∀ i ∈ Finset.univ \ (Z ∪ Z.image ODE.cyclicNext), eNeg y i = eNeg x i := by
      intro i hi
      rw [Finset.mem_sdiff, Finset.mem_union] at hi
      have hni : i ∉ Z := fun h ↦ hi.2 (Or.inl h)
      have hnprev : ODE.cyclicPrev i ∉ Z := fun h ↦ hi.2 (Or.inr <| Finset.mem_image.mpr
        ⟨ODE.cyclicPrev i, h, ODE.cyclicNext_cyclicPrev i⟩)
      have hxi : x i ≠ 0 := hxx_nz i hni
      have hxprev : x (ODE.cyclicPrev i) ≠ 0 := hxx_nz _ hnprev
      have hpos : 0 < (x i * y i) * (x (ODE.cyclicPrev i) * y (ODE.cyclicPrev i)) :=
        mul_pos (hagree i hxi) (hagree _ hxprev)
      have hy_iff : δ i * y i * y (ODE.cyclicPrev i) < 0 ↔
          δ i * x i * x (ODE.cyclicPrev i) < 0 := by
        have h1 : (x i ^ 2 * x (ODE.cyclicPrev i) ^ 2) * (δ i * y i * y (ODE.cyclicPrev i)) =
            ((x i * y i) * (x (ODE.cyclicPrev i) * y (ODE.cyclicPrev i))) *
              (δ i * x i * x (ODE.cyclicPrev i)) := by ring
        have hsq := mul_pos (sq_pos_of_ne_zero hxi) (sq_pos_of_ne_zero hxprev)
        constructor
        · intro hy_neg; have hn := mul_neg_of_pos_of_neg hsq hy_neg; rw [h1] at hn
          exact (mul_neg_iff.mp hn).elim (fun h ↦ h.2) (fun h ↦ absurd h.1 hpos.not_gt)
        · intro hx_neg; have hn := mul_neg_of_pos_of_neg hpos hx_neg; rw [← h1] at hn
          exact (mul_neg_iff.mp hn).elim (fun h ↦ h.2) (fun h ↦ absurd h.1 hsq.not_gt)
      simp only [eNeg, hy_iff]
    have hsigma_eq : ∀ z : Fin n → ℝ,
        (∀ j, x j ≠ 0 → 0 < x j * z j) → z ∈ lambdaSetWith δ → (∀ i ∉ Z, z i ≠ 0) →
        sigmaWith δ z = Z.card + ∑ i ∈ Finset.univ \ (Z ∪ Z.image ODE.cyclicNext), eNeg z i := by
      intro z hzag hzlam hnz
      rw [sigmaWith_eq_sum_indicator, Finset.sum_add_distrib, hsplit_eNeg z, hsplit_zAt z hnz]
      have hregroup :
          (∑ i ∈ Z, eNeg z i) + (∑ i ∈ Z, eNeg z (ODE.cyclicNext i)) +
            (∑ i ∈ Finset.univ \ (Z ∪ Z.image ODE.cyclicNext), eNeg z i) +
            ∑ i ∈ Z, zAt z i =
          (∑ i ∈ Z, (zAt z i + eNeg z i + eNeg z (ODE.cyclicNext i))) +
            ∑ i ∈ Finset.univ \ (Z ∪ Z.image ODE.cyclicNext), eNeg z i := by
        simp only [Finset.sum_add_distrib]; ring
      rw [hregroup]; congr 1
      calc ∑ i ∈ Z, (zAt z i + eNeg z i + eNeg z (ODE.cyclicNext i))
          = ∑ _i ∈ Z, (1 : ℕ) := Finset.sum_congr rfl fun i hi ↦ hblock z hzag hzlam i hi
        _ = Z.card := by simp
    rw [hsigma_eq y hagree hy hxy_nz,
      hsigma_eq x (fun j hj ↦ mul_self_pos.mpr hj) hx hxx_nz]
    congr 1; exact Finset.sum_congr rfl hrest

theorem sigmaWith_perturbToO_eq {δ : Fin n → ℝ} {x : Fin n → ℝ} (hx : x ∈ lambdaSetWith δ)
    {ε : ℝ} (hε : ε ≠ 0) : sigmaWith δ (perturbToO x ε) = sigmaWith δ x := by
  refine sigmaWith_eq_of_lambdaSetWith_sign_agree hx
    (nonZeroSet_subset_lambdaSetWith δ (mem_nonZeroSet_perturbToO x hε)) fun j hj ↦ ?_
  simp only [perturbToO_apply, hj, ↓reduceIte]
  exact mul_self_pos.mpr hj

theorem locally_constant_sigmaWith_on_lambdaSetWith {δ : Fin n → ℝ} {x : Fin n → ℝ}
    (hx : x ∈ lambdaSetWith δ) :
    ∃ U : Set (Fin n → ℝ), IsOpen U ∧ x ∈ U ∧ U ⊆ lambdaSetWith δ ∧
      ∀ y ∈ U, sigmaWith δ y = sigmaWith δ x := by
  let S : Set (Fin n → ℝ) := {y : Fin n → ℝ | ∀ j : Fin n, x j ≠ 0 → 0 < x j * y j}
  have hS_open : IsOpen S := by
    have heq : S = ⋂ j : Fin n, {y : Fin n → ℝ | x j ≠ 0 → 0 < x j * y j} := by
      ext y; simp [S]
    rw [heq]; refine isOpen_iInter_of_finite fun j ↦ ?_
    by_cases hj : x j = 0
    · simp [hj]
    · simp only [hj, ne_eq, not_false_eq_true, forall_true_left]
      exact isOpen_lt continuous_const (continuous_const.mul (continuous_apply j))
  refine ⟨lambdaSetWith δ ∩ S, (isOpen_lambdaSetWith δ).inter hS_open,
    ⟨hx, fun j hj ↦ mul_self_pos.mpr hj⟩, Set.inter_subset_left, ?_⟩
  rintro y ⟨hy, hyS⟩
  exact sigmaWith_eq_of_lambdaSetWith_sign_agree hx hy hyS

end SignParamSigma

section SignParamExtremaAndStrata

variable {n : ℕ} [NeZero n]

private lemma nonempty_lambdaSetWith_ball (δ : Fin n → ℝ) (x : Fin n → ℝ) {r : ℝ}
    (hr : 0 < r) : (Metric.ball x r ∩ lambdaSetWith δ).Nonempty := by
  obtain ⟨y, hy_b, hy_l⟩ := Metric.dense_iff.mp (dense_lambdaSetWith δ) x r hr
  exact ⟨y, hy_b, hy_l⟩

/-- Lower sign-variation functional $\sigma_{\delta, m}(x)$. -/
noncomputable def sigmaMinWith (δ : Fin n → ℝ) (x : Fin n → ℝ) : ℕ :=
  sSup {m : ℕ | ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.ball x r ∩ lambdaSetWith δ, m ≤ sigmaWith δ y}

theorem sigmaMinWith_def (δ : Fin n → ℝ) (x : Fin n → ℝ) :
    sigmaMinWith δ x =
      sSup {m : ℕ | ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.ball x r ∩ lambdaSetWith δ, m ≤ sigmaWith δ y} :=
  (rfl)

/-- Upper sign-variation functional $\sigma_{\delta, M}(x)$. -/
noncomputable def sigmaMaxWith (δ : Fin n → ℝ) (x : Fin n → ℝ) : ℕ :=
  sInf {M : ℕ | ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.ball x r ∩ lambdaSetWith δ, sigmaWith δ y ≤ M}

theorem sigmaMaxWith_def (δ : Fin n → ℝ) (x : Fin n → ℝ) :
    sigmaMaxWith δ x =
      sInf {M : ℕ | ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.ball x r ∩ lambdaSetWith δ, sigmaWith δ y ≤ M} :=
  (rfl)

@[simp]
theorem sigmaMinWith_feedbackSign (x : Fin n → ℝ) :
    sigmaMinWith feedbackSign x = sigmaMin x := by
  rw [sigmaMinWith_def, sigmaMin_def]
  simp only [lambdaSetWith_feedbackSign, sigmaWith_feedbackSign]

@[simp]
theorem sigmaMaxWith_feedbackSign (x : Fin n → ℝ) :
    sigmaMaxWith feedbackSign x = sigmaMax x := by
  rw [sigmaMaxWith_def, sigmaMax_def]
  simp only [lambdaSetWith_feedbackSign, sigmaWith_feedbackSign]

private lemma sigmaMinWith_set_bddAbove (δ : Fin n → ℝ) (x : Fin n → ℝ) :
    BddAbove
      {m : ℕ | ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.ball x r ∩ lambdaSetWith δ, m ≤ sigmaWith δ y} := by
  refine ⟨n, ?_⟩
  rintro m ⟨r, hr, hm⟩
  obtain ⟨y, hy⟩ := nonempty_lambdaSetWith_ball δ x hr
  exact (hm y hy).trans (sigmaWith_le_n δ y)

theorem exists_ball_sigmaMinWith_sigmaMaxWith (δ : Fin n → ℝ) (x : Fin n → ℝ) :
    ∃ r₀ > 0,
      (∀ y ∈ Metric.ball x r₀ ∩ lambdaSetWith δ,
        sigmaMinWith δ x ≤ sigmaWith δ y ∧ sigmaWith δ y ≤ sigmaMaxWith δ x) ∧
      (∀ r > 0, (∃ y₁ ∈ Metric.ball x r ∩ lambdaSetWith δ, sigmaWith δ y₁ = sigmaMinWith δ x) ∧
        (∃ y₂ ∈ Metric.ball x r ∩ lambdaSetWith δ, sigmaWith δ y₂ = sigmaMaxWith δ x)) := by
  have hmin_mem : sigmaMinWith δ x ∈
      {m : ℕ | ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.ball x r ∩ lambdaSetWith δ, m ≤ sigmaWith δ y} :=
    Nat.sSup_mem ⟨0, 1, one_pos, fun _ _ ↦ Nat.zero_le _⟩ (sigmaMinWith_set_bddAbove δ x)
  have hmax_mem : sigmaMaxWith δ x ∈
      {M : ℕ | ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.ball x r ∩ lambdaSetWith δ, sigmaWith δ y ≤ M} :=
    Nat.sInf_mem ⟨n, 1, one_pos, fun y _ ↦ sigmaWith_le_n δ y⟩
  rcases hmin_mem with ⟨r₁, hr₁, hmin_bound⟩
  rcases hmax_mem with ⟨r₂, hr₂, hmax_bound⟩
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_, ?_⟩
  · intro y ⟨hy_b, hy_l⟩
    exact ⟨hmin_bound y ⟨Metric.ball_subset_ball (min_le_left _ _) hy_b, hy_l⟩,
      hmax_bound y ⟨Metric.ball_subset_ball (min_le_right _ _) hy_b, hy_l⟩⟩
  · intro r hr
    constructor
    · by_contra hno; push Not at hno
      have hm_lt : sigmaMinWith δ x + 1 ∈
          {m : ℕ | ∃ r' : ℝ, 0 < r' ∧
            ∀ y ∈ Metric.ball x r' ∩ lambdaSetWith δ, m ≤ sigmaWith δ y} := by
        refine ⟨min r r₁, lt_min hr hr₁, fun y ⟨hy_b, hy_l⟩ ↦ ?_⟩
        have hle := hmin_bound y ⟨Metric.ball_subset_ball (min_le_right _ _) hy_b, hy_l⟩
        have hne := hno y ⟨Metric.ball_subset_ball (min_le_left _ _) hy_b, hy_l⟩
        omega
      have hle := le_csSup (sigmaMinWith_set_bddAbove δ x) hm_lt
      change sigmaMinWith δ x + 1 ≤ sigmaMinWith δ x at hle
      omega
    · by_cases hM0 : sigmaMaxWith δ x = 0
      · obtain ⟨y, hy⟩ := nonempty_lambdaSetWith_ball δ x (lt_min hr hr₂)
        have hle := hmax_bound y ⟨Metric.ball_subset_ball (min_le_right _ _) hy.1, hy.2⟩
        exact ⟨y, ⟨Metric.ball_subset_ball (min_le_left _ _) hy.1, hy.2⟩, by omega⟩
      · by_contra hno; push Not at hno
        have hM_sub : sigmaMaxWith δ x - 1 ∈
            {M : ℕ | ∃ r' : ℝ, 0 < r' ∧
              ∀ y ∈ Metric.ball x r' ∩ lambdaSetWith δ, sigmaWith δ y ≤ M} := by
          refine ⟨min r r₂, lt_min hr hr₂, fun y ⟨hy_b, hy_l⟩ ↦ ?_⟩
          have hle := hmax_bound y ⟨Metric.ball_subset_ball (min_le_right _ _) hy_b, hy_l⟩
          have hne := hno y ⟨Metric.ball_subset_ball (min_le_left _ _) hy_b, hy_l⟩
          omega
        have hle := Nat.sInf_le hM_sub
        change sigmaMaxWith δ x ≤ sigmaMaxWith δ x - 1 at hle
        omega

theorem sigmaMinWith_le_sigmaMaxWith (δ : Fin n → ℝ) (x : Fin n → ℝ) :
    sigmaMinWith δ x ≤ sigmaMaxWith δ x := by
  obtain ⟨r₀, hr₀, hbounds, _⟩ := exists_ball_sigmaMinWith_sigmaMaxWith δ x
  obtain ⟨y, hy⟩ := nonempty_lambdaSetWith_ball δ x hr₀
  exact (hbounds y hy).1.trans (hbounds y hy).2

theorem sigmaMaxWith_le_n (δ : Fin n → ℝ) (x : Fin n → ℝ) : sigmaMaxWith δ x ≤ n := by
  obtain ⟨r₀, hr₀, _, hatt⟩ := exists_ball_sigmaMinWith_sigmaMaxWith δ x
  obtain ⟨y, _, heq⟩ := (hatt r₀ hr₀).2
  exact heq ▸ sigmaWith_le_n δ y

theorem sigmaMinWith_eq_sigmaWith_of_mem_lambdaSetWith {δ : Fin n → ℝ} {x : Fin n → ℝ}
    (hx : x ∈ lambdaSetWith δ) : sigmaMinWith δ x = sigmaWith δ x := by
  obtain ⟨U, hU_open, hxU, _, hU_const⟩ := locally_constant_sigmaWith_on_lambdaSetWith hx
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hU_open x hxU
  obtain ⟨y, hy, hy_eq⟩ :=
    ((exists_ball_sigmaMinWith_sigmaMaxWith δ x).choose_spec.2.2 r hr).1
  rw [← hy_eq, hU_const y (hr_sub hy.1)]

theorem sigmaMaxWith_eq_sigmaWith_of_mem_lambdaSetWith {δ : Fin n → ℝ} {x : Fin n → ℝ}
    (hx : x ∈ lambdaSetWith δ) : sigmaMaxWith δ x = sigmaWith δ x := by
  obtain ⟨U, hU_open, hxU, _, hU_const⟩ := locally_constant_sigmaWith_on_lambdaSetWith hx
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hU_open x hxU
  obtain ⟨y, hy, hy_eq⟩ :=
    ((exists_ball_sigmaMinWith_sigmaMaxWith δ x).choose_spec.2.2 r hr).2
  rw [← hy_eq, hU_const y (hr_sub hy.1)]

theorem sigmaMinWith_le_sigmaMinWith_of_mem_ball (δ : Fin n → ℝ) (x : Fin n → ℝ) :
    ∃ r₀ > 0, ∀ y ∈ Metric.ball x r₀,
      sigmaMinWith δ x ≤ sigmaMinWith δ y ∧ sigmaMaxWith δ y ≤ sigmaMaxWith δ x := by
  obtain ⟨r₀, hr₀, hbounds, _⟩ := exists_ball_sigmaMinWith_sigmaMaxWith δ x
  refine ⟨r₀, hr₀, fun y hy ↦ ?_⟩
  obtain ⟨δ', hδ', hδ'_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball y hy
  obtain ⟨r₁, hr₁, _, hatt⟩ := exists_ball_sigmaMinWith_sigmaMaxWith δ y
  obtain ⟨z₁, hz₁, hz₁_eq⟩ := (hatt (min δ' r₁) (lt_min hδ' hr₁)).1
  obtain ⟨z₂, hz₂, hz₂_eq⟩ := (hatt (min δ' r₁) (lt_min hδ' hr₁)).2
  have hz₁_x : z₁ ∈ Metric.ball x r₀ ∩ lambdaSetWith δ :=
    ⟨hδ'_sub (Metric.ball_subset_ball (min_le_left _ _) hz₁.1), hz₁.2⟩
  have hz₂_x : z₂ ∈ Metric.ball x r₀ ∩ lambdaSetWith δ :=
    ⟨hδ'_sub (Metric.ball_subset_ball (min_le_left _ _) hz₂.1), hz₂.2⟩
  exact ⟨hz₁_eq ▸ (hbounds z₁ hz₁_x).1, hz₂_eq ▸ (hbounds z₂ hz₂_x).2⟩

theorem isOpen_upperOpenSetWith (δ : Fin n → ℝ) (h : ℕ) :
    IsOpen {x : Fin n → ℝ | h < sigmaMinWith δ x} := by
  rw [Metric.isOpen_iff]; intro x hx
  obtain ⟨r₀, hr₀, hball⟩ := sigmaMinWith_le_sigmaMinWith_of_mem_ball δ x
  exact ⟨r₀, hr₀, fun y hy ↦ lt_of_lt_of_le hx (hball y hy).1⟩

theorem isOpen_lowerOpenSetWith (δ : Fin n → ℝ) (h : ℕ) :
    IsOpen {x : Fin n → ℝ | sigmaMaxWith δ x < h} := by
  rw [Metric.isOpen_iff]; intro x hx
  obtain ⟨r₀, hr₀, hball⟩ := sigmaMinWith_le_sigmaMinWith_of_mem_ball δ x
  exact ⟨r₀, hr₀, fun y hy ↦ lt_of_le_of_lt (hball y hy).2 hx⟩

private lemma exists_ball_approx_sigmaWith {δ : Fin n → ℝ} {x : Fin n → ℝ} {r : ℝ} (hr : 0 < r)
    {y : Fin n → ℝ} (hy_O : y ∈ nonZeroSet) (hy_pres : PreservesNonzeroSigns x y) :
    ∃ c ∈ Metric.ball x r ∩ lambdaSetWith δ, sigmaWith δ c = sigmaWith δ y := by
  let c : Fin n → ℝ := fun i ↦ if x i = 0 then (r / 2) * (if 0 < y i then 1 else -1) else x i
  have hc_nz : ∀ i : Fin n, c i ≠ 0 := fun i ↦ by
    dsimp [c]; split_ifs with h1 h2
    · exact mul_ne_zero (half_pos hr).ne' one_ne_zero
    · exact mul_ne_zero (half_pos hr).ne' (by norm_num)
    · exact h1
  have hc_ball : c ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_pi_lt_iff hr]; intro i; dsimp [c]; rw [Real.dist_eq]
    split_ifs with h1 h2
    · rw [h1, sub_zero, abs_mul, abs_one, mul_one, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    · rw [h1, sub_zero, abs_mul, abs_neg, abs_one, mul_one, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    · rw [sub_self, abs_zero]; exact hr
  have hc_agree : ∀ j : Fin n, y j ≠ 0 → 0 < y j * c j := fun j _ ↦ by
    dsimp [c]; split_ifs with h1 h2
    · exact mul_pos h2 (mul_pos (half_pos hr) one_pos)
    · have hyj_neg : y j < 0 := lt_of_le_of_ne (not_lt.mp h2) (mem_nonZeroSet_iff.mp hy_O j)
      nlinarith [half_pos hr]
    · rw [mul_comm]; exact hy_pres.apply h1
  exact ⟨c, ⟨hc_ball, nonZeroSet_subset_lambdaSetWith δ (mem_nonZeroSet_iff.mpr hc_nz)⟩,
    sigmaWith_eq_of_lambdaSetWith_sign_agree (nonZeroSet_subset_lambdaSetWith δ hy_O)
      (nonZeroSet_subset_lambdaSetWith δ (mem_nonZeroSet_iff.mpr hc_nz)) hc_agree⟩

theorem sigmaMinWith_le_sigmaWith_of_preservesNonzeroSigns {δ : Fin n → ℝ} {x y : Fin n → ℝ}
    (hy : y ∈ nonZeroSet) (hpres : PreservesNonzeroSigns x y) :
    sigmaMinWith δ x ≤ sigmaWith δ y := by
  obtain ⟨r₀, hr₀, hbounds, _⟩ := exists_ball_sigmaMinWith_sigmaMaxWith δ x
  obtain ⟨c, hc_mem, hc_sig⟩ := exists_ball_approx_sigmaWith hr₀ hy hpres
  rw [← hc_sig]
  exact (hbounds c hc_mem).1

theorem sigmaWith_le_sigmaMaxWith_of_preservesNonzeroSigns {δ : Fin n → ℝ} {x y : Fin n → ℝ}
    (hy : y ∈ nonZeroSet) (hpres : PreservesNonzeroSigns x y) :
    sigmaWith δ y ≤ sigmaMaxWith δ x := by
  obtain ⟨r₀, hr₀, hbounds, _⟩ := exists_ball_sigmaMinWith_sigmaMaxWith δ x
  obtain ⟨c, hc_mem, hc_sig⟩ := exists_ball_approx_sigmaWith hr₀ hy hpres
  rw [← hc_sig]
  exact (hbounds c hc_mem).2

private lemma cyclic_flip_strict_lt_with {δ : Fin n → ℝ} {y₁ y₂ : Fin n → ℝ} {k : Fin n}
    (hy₁_O : y₁ ∈ nonZeroSet) (hy₂_O : y₂ ∈ nonZeroSet)
    (hy₂_def : ∀ j : Fin n, y₂ j = if j = k then -y₁ k else y₁ j)
    (he1_k : ¬ δ k * y₁ k * y₁ (ODE.cyclicPrev k) < 0)
    (he1_nk : ¬ δ (ODE.cyclicNext k) * y₁ (ODE.cyclicNext k) * y₁ k < 0)
    (he2_k : δ k * y₂ k * y₂ (ODE.cyclicPrev k) < 0) :
    sigmaWith δ y₁ < sigmaWith δ y₂ := by
  rw [sigmaWith_def, sigmaWith_def]
  have hz1 : Finset.univ.filter (fun j : Fin n ↦ y₁ j = 0) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun j _ ↦ mem_nonZeroSet_iff.mp hy₁_O j
  have hz2 : Finset.univ.filter (fun j : Fin n ↦ y₂ j = 0) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun j _ ↦ mem_nonZeroSet_iff.mp hy₂_O j
  rw [hz1, hz2, Finset.card_empty, add_zero, add_zero]
  have he1_nk' : ¬ δ (ODE.cyclicNext k) * y₁ (ODE.cyclicNext k) *
      y₁ (ODE.cyclicPrev (ODE.cyclicNext k)) < 0 := by rwa [ODE.cyclicPrev_cyclicNext]
  have hsub : Finset.univ.filter (fun j : Fin n ↦ δ j * y₁ j * y₁ (ODE.cyclicPrev j) < 0) ⊂
      Finset.univ.filter (fun j : Fin n ↦ δ j * y₂ j * y₂ (ODE.cyclicPrev j) < 0) := by
    rw [Finset.ssubset_iff_subset_ne]; constructor
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hjk : j ≠ k := fun h ↦ he1_k (h ▸ hj)
      have hjnk : j ≠ ODE.cyclicNext k := fun h ↦ he1_nk' (h ▸ hj)
      have hj_pk : ODE.cyclicPrev j ≠ k := fun h ↦
        hjnk (by have := congrArg ODE.cyclicNext h; rwa [ODE.cyclicNext_cyclicPrev] at this)
      rw [hy₂_def j, ite_eq_right_iff.mpr fun h ↦ absurd h hjk,
        hy₂_def (ODE.cyclicPrev j), ite_eq_right_iff.mpr fun h ↦ absurd h hj_pk]
      exact hj
    · intro heq_f
      have hk_mem : k ∈ Finset.univ.filter
          (fun j : Fin n ↦ δ j * y₁ j * y₁ (ODE.cyclicPrev j) < 0) := by
        rw [heq_f]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, he2_k⟩
      exact he1_k (Finset.mem_filter.mp hk_mem).2
  exact Finset.card_lt_card hsub

/-- Characterization of `lambdaSetWith δ` for `3 ≤ n` and `x ≠ 0`:
`x ∈ lambdaSetWith δ ↔ sigmaMinWith δ x = sigmaMaxWith δ x`. -/
theorem mem_lambdaSetWith_iff_sigmaMinWith_eq_sigmaMaxWith (hn : 3 ≤ n) {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1) {x : Fin n → ℝ} (hx : x ≠ 0) :
    x ∈ lambdaSetWith δ ↔ sigmaMinWith δ x = sigmaMaxWith δ x := by
  have hδne : ∀ i : Fin n, δ i ≠ 0 := fun i ↦ by rcases hδ i with h | h <;> norm_num [h]
  have hδsq : ∀ i : Fin n, δ i * δ i = 1 := fun i ↦ by rcases hδ i with h | h <;> simp [h]
  constructor
  · intro hlam
    rw [sigmaMinWith_eq_sigmaWith_of_mem_lambdaSetWith hlam,
      sigmaMaxWith_eq_sigmaWith_of_mem_lambdaSetWith hlam]
  · intro heq
    by_contra hnot
    rw [mem_lambdaSetWith_iff] at hnot; push Not at hnot
    obtain ⟨i₀, hi₀_zero, hi₀_nonneg⟩ := hnot
    obtain ⟨j₀, hj₀_nz⟩ := Function.ne_iff.mp hx
    have hk_ex : ∃ k : Fin n, x k = 0 ∧ x (ODE.cyclicPrev k) ≠ 0 ∧
        (x (ODE.cyclicNext k) = 0 ∨
          0 ≤ δ k * δ (ODE.cyclicNext k) * x (ODE.cyclicNext k) * x (ODE.cyclicPrev k)) := by
      by_cases hp : x (ODE.cyclicPrev i₀) = 0
      · obtain ⟨m₀, hm₀⟩ := exists_iterate_cyclicPrev i₀ j₀
        let P : ℕ → Prop := fun m ↦ x (ODE.cyclicPrev^[m] i₀) ≠ 0
        classical
        have hex_m : ∃ m : ℕ, P m := ⟨m₀, by dsimp [P]; rw [hm₀]; exact hj₀_nz⟩
        let m_min := Nat.find hex_m
        have hm_pos : 2 ≤ m_min := by
          by_contra hlt2
          have h01 : m_min = 0 ∨ m_min = 1 := by omega
          rcases h01 with h0 | h1
          · have hspec : P m_min := Nat.find_spec hex_m; rw [h0] at hspec; exact hspec hi₀_zero
          · have hspec : P m_min := Nat.find_spec hex_m; rw [h1] at hspec; exact hspec hp
        have hm1_zero : x (ODE.cyclicPrev^[m_min - 1] i₀) = 0 := by
          by_contra hnz; exact Nat.find_min hex_m (by omega : m_min - 1 < m_min) hnz
        have hm2_zero : x (ODE.cyclicPrev^[m_min - 2] i₀) = 0 := by
          by_contra hnz; exact Nat.find_min hex_m (by omega : m_min - 2 < m_min) hnz
        let k := ODE.cyclicPrev^[m_min - 1] i₀
        have hk_prev : ODE.cyclicPrev k = ODE.cyclicPrev^[m_min] i₀ := by
          dsimp [k]; rw [← Function.iterate_succ_apply' ODE.cyclicPrev (m_min - 1) i₀]
          congr 1; omega
        have hk_next : ODE.cyclicNext k = ODE.cyclicPrev^[m_min - 2] i₀ := by
          dsimp [k]; have hstep : m_min - 1 = (m_min - 2) + 1 := by omega
          rw [hstep, Function.iterate_succ_apply', ODE.cyclicNext_cyclicPrev]
        exact ⟨k, hm1_zero, hk_prev ▸ Nat.find_spec hex_m, Or.inl (hk_next ▸ hm2_zero)⟩
      · exact ⟨i₀, hi₀_zero, hp, Or.inr hi₀_nonneg⟩
    obtain ⟨k, hk0, hkprev, hbad⟩ := hk_ex
    have hne_pk : ODE.cyclicPrev k ≠ k := cyclicPrev_ne_self (by omega) k
    have hne_nk : ODE.cyclicNext k ≠ k := cyclicNext_ne_self (by omega) k
    have hne_np : ODE.cyclicNext k ≠ ODE.cyclicPrev k := cyclicNext_ne_cyclicPrev hn k
    have hmul_sq : ∀ a : ℝ, δ k * (δ k * a) * a = a ^ 2 := fun a ↦ by
      calc δ k * (δ k * a) * a = (δ k * δ k) * (a * a) := by ring
        _ = a ^ 2 := by rw [hδsq k, one_mul, pow_two]
    have hmul_sq_nk : ∀ a : ℝ,
        δ (ODE.cyclicNext k) * (δ (ODE.cyclicNext k) * a) * a = a ^ 2 := fun a ↦ by
      calc _ = (δ (ODE.cyclicNext k) * δ (ODE.cyclicNext k)) * (a * a) := by ring
        _ = a ^ 2 := by rw [hδsq (ODE.cyclicNext k), one_mul, pow_two]
    by_cases hkn : x (ODE.cyclicNext k) = 0
    · let y₁ : Fin n → ℝ := fun j ↦
        if x j ≠ 0 then x j
        else if j = k then δ k * x (ODE.cyclicPrev k)
        else if j = ODE.cyclicNext k then
          δ (ODE.cyclicNext k) * (δ k * x (ODE.cyclicPrev k))
        else 1
      let y₂ : Fin n → ℝ := fun j ↦ if j = k then -y₁ k else y₁ j
      have hy₁_O : y₁ ∈ nonZeroSet := mem_nonZeroSet_iff.mpr fun j ↦ by
        dsimp [y₁]; by_cases h1 : x j ≠ 0
        · simp [h1]
        · simp only [h1, ↓reduceIte]; by_cases h2 : j = k
          · simp [h2, mul_ne_zero (hδne k) hkprev]
          · simp only [h2, ↓reduceIte]; by_cases h3 : j = ODE.cyclicNext k
            · simp [h3, mul_ne_zero (hδne _) (mul_ne_zero (hδne k) hkprev)]
            · simp [h3]
      have hy₂_O : y₂ ∈ nonZeroSet := mem_nonZeroSet_iff.mpr fun j ↦ by
        dsimp [y₂]; split_ifs
        · exact neg_ne_zero.mpr (mem_nonZeroSet_iff.mp hy₁_O k)
        · exact mem_nonZeroSet_iff.mp hy₁_O j
      have hy₁_pres : PreservesNonzeroSigns x y₁ := preservesNonzeroSigns_iff.mpr fun j hj ↦ by
        dsimp [y₁]; simp only [hj, not_false_eq_true, ↓reduceIte]; exact mul_self_pos.mpr hj
      have hy₂_pres : PreservesNonzeroSigns x y₂ := preservesNonzeroSigns_iff.mpr fun j hj ↦ by
        have hjk : j ≠ k := fun h ↦ hj (h ▸ hk0)
        dsimp [y₂]; simp only [hjk, ↓reduceIte]; exact hy₁_pres.apply hj
      have hy₁_p : y₁ (ODE.cyclicPrev k) = x (ODE.cyclicPrev k) := by dsimp [y₁]; simp [hkprev]
      have hy₁_k : y₁ k = δ k * x (ODE.cyclicPrev k) := by dsimp [y₁]; simp [hk0]
      have hy₁_n : y₁ (ODE.cyclicNext k) =
          δ (ODE.cyclicNext k) * (δ k * x (ODE.cyclicPrev k)) := by
        dsimp [y₁]; simp [hkn, hne_nk]
      have he1_k : ¬ δ k * y₁ k * y₁ (ODE.cyclicPrev k) < 0 := by
        rw [hy₁_k, hy₁_p, hmul_sq]; exact not_lt.mpr (sq_nonneg _)
      have he1_nk : ¬ δ (ODE.cyclicNext k) * y₁ (ODE.cyclicNext k) * y₁ k < 0 := by
        rw [hy₁_n, hy₁_k, hmul_sq_nk]; exact not_lt.mpr (sq_nonneg _)
      have he2_k : δ k * y₂ k * y₂ (ODE.cyclicPrev k) < 0 := by
        have hp2 : y₂ (ODE.cyclicPrev k) = y₁ (ODE.cyclicPrev k) := by dsimp [y₂]; simp [hne_pk]
        have hk2 : y₂ k = -y₁ k := by dsimp [y₂]; simp
        rw [hk2, hp2, hy₁_k, hy₁_p, mul_neg, neg_mul, hmul_sq]
        exact neg_lt_zero.mpr (sq_pos_of_ne_zero hkprev)
      have h1 := sigmaMinWith_le_sigmaWith_of_preservesNonzeroSigns (δ := δ) hy₁_O hy₁_pres
      have h2 := sigmaWith_le_sigmaMaxWith_of_preservesNonzeroSigns (δ := δ) hy₂_O hy₂_pres
      have hlt := cyclic_flip_strict_lt_with hy₁_O hy₂_O (fun _ ↦ rfl) he1_k he1_nk he2_k
      omega
    · have hsign : 0 < δ k * δ (ODE.cyclicNext k) *
          x (ODE.cyclicNext k) * x (ODE.cyclicPrev k) := by
        have hne0 : δ k * δ (ODE.cyclicNext k) *
            x (ODE.cyclicNext k) * x (ODE.cyclicPrev k) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero (hδne k) (hδne _)) hkn) hkprev
        exact lt_of_le_of_ne (hbad.resolve_left hkn) hne0.symm
      let y₁ : Fin n → ℝ := fun j ↦
        if x j ≠ 0 then x j else if j = k then δ k * x (ODE.cyclicPrev k) else 1
      let y₂ : Fin n → ℝ := fun j ↦ if j = k then -y₁ k else y₁ j
      have hy₁_O : y₁ ∈ nonZeroSet := mem_nonZeroSet_iff.mpr fun j ↦ by
        dsimp [y₁]; by_cases h1 : x j ≠ 0
        · simp [h1]
        · simp only [h1, ↓reduceIte]; by_cases h2 : j = k
          · simp [h2, mul_ne_zero (hδne k) hkprev]
          · simp [h2]
      have hy₂_O : y₂ ∈ nonZeroSet := mem_nonZeroSet_iff.mpr fun j ↦ by
        dsimp [y₂]; split_ifs
        · exact neg_ne_zero.mpr (mem_nonZeroSet_iff.mp hy₁_O k)
        · exact mem_nonZeroSet_iff.mp hy₁_O j
      have hy₁_pres : PreservesNonzeroSigns x y₁ := preservesNonzeroSigns_iff.mpr fun j hj ↦ by
        dsimp [y₁]; simp only [hj, not_false_eq_true, ↓reduceIte]; exact mul_self_pos.mpr hj
      have hy₂_pres : PreservesNonzeroSigns x y₂ := preservesNonzeroSigns_iff.mpr fun j hj ↦ by
        have hjk : j ≠ k := fun h ↦ hj (h ▸ hk0)
        dsimp [y₂]; simp only [hjk, ↓reduceIte]; exact hy₁_pres.apply hj
      have hy₁_p : y₁ (ODE.cyclicPrev k) = x (ODE.cyclicPrev k) := by dsimp [y₁]; simp [hkprev]
      have hy₁_k : y₁ k = δ k * x (ODE.cyclicPrev k) := by dsimp [y₁]; simp [hk0]
      have hy₁_n : y₁ (ODE.cyclicNext k) = x (ODE.cyclicNext k) := by dsimp [y₁]; simp [hkn]
      have he1_k : ¬ δ k * y₁ k * y₁ (ODE.cyclicPrev k) < 0 := by
        rw [hy₁_k, hy₁_p, hmul_sq]; exact not_lt.mpr (sq_nonneg _)
      have he1_nk : ¬ δ (ODE.cyclicNext k) * y₁ (ODE.cyclicNext k) * y₁ k < 0 := by
        rw [hy₁_n, hy₁_k]
        have heq_w : δ (ODE.cyclicNext k) * x (ODE.cyclicNext k) * (δ k * x (ODE.cyclicPrev k)) =
            δ k * δ (ODE.cyclicNext k) * x (ODE.cyclicNext k) * x (ODE.cyclicPrev k) := by ring
        rw [heq_w]; exact not_lt.mpr hsign.le
      have he2_k : δ k * y₂ k * y₂ (ODE.cyclicPrev k) < 0 := by
        have hp2 : y₂ (ODE.cyclicPrev k) = y₁ (ODE.cyclicPrev k) := by dsimp [y₂]; simp [hne_pk]
        have hk2 : y₂ k = -y₁ k := by dsimp [y₂]; simp
        rw [hk2, hp2, hy₁_k, hy₁_p, mul_neg, neg_mul, hmul_sq]
        exact neg_lt_zero.mpr (sq_pos_of_ne_zero hkprev)
      have h1 := sigmaMinWith_le_sigmaWith_of_preservesNonzeroSigns (δ := δ) hy₁_O hy₁_pres
      have h2 := sigmaWith_le_sigmaMaxWith_of_preservesNonzeroSigns (δ := δ) hy₂_O hy₂_pres
      have hlt := cyclic_flip_strict_lt_with hy₁_O hy₂_O (fun _ ↦ rfl) he1_k he1_nk he2_k
      omega

/-- Sign-parameterized active zero set $I_{\delta, x}$. -/
noncomputable def activeZeroSetWith (δ : Fin n → ℝ) (x : Fin n → ℝ) : Set (Fin n) :=
  {i : Fin n |
    x (ODE.cyclicPrev i) ≠ 0 ∧ x i = 0 ∧
      0 ≤ δ i * δ (ODE.cyclicNext i) * x (ODE.cyclicNext i) * x (ODE.cyclicPrev i)}

theorem activeZeroSetWith_def (δ : Fin n → ℝ) (x : Fin n → ℝ) :
    activeZeroSetWith δ x =
      {i : Fin n |
        x (ODE.cyclicPrev i) ≠ 0 ∧ x i = 0 ∧
          0 ≤ δ i * δ (ODE.cyclicNext i) * x (ODE.cyclicNext i) * x (ODE.cyclicPrev i)} := (rfl)

@[simp, grind =]
theorem mem_activeZeroSetWith_iff {δ : Fin n → ℝ} {x : Fin n → ℝ} {i : Fin n} :
    i ∈ activeZeroSetWith δ x ↔
      x (ODE.cyclicPrev i) ≠ 0 ∧ x i = 0 ∧
        0 ≤ δ i * δ (ODE.cyclicNext i) * x (ODE.cyclicNext i) * x (ODE.cyclicPrev i) :=
  Iff.rfl

@[simp]
theorem activeZeroSetWith_feedbackSign (x : Fin n → ℝ) :
    activeZeroSetWith feedbackSign x = activeZeroSet x := by
  ext i
  rw [mem_activeZeroSetWith_iff, mem_activeZeroSet_iff]

theorem activeZeroSetWith_nonempty_of_ne_zero_notMem_lambdaSetWith {δ : Fin n → ℝ}
    {x : Fin n → ℝ} (hx_nz : x ≠ 0) (hx_not : x ∉ lambdaSetWith δ) :
    (activeZeroSetWith δ x).Nonempty := by
  rw [mem_lambdaSetWith_iff] at hx_not; push Not at hx_not
  obtain ⟨i₀, hi₀_zero, hi₀_nonneg⟩ := hx_not
  obtain ⟨j₀, hj₀_nz⟩ := Function.ne_iff.mp hx_nz
  by_cases hp : x (ODE.cyclicPrev i₀) = 0
  · obtain ⟨m₀, hm₀⟩ := exists_iterate_cyclicPrev i₀ j₀
    let P : ℕ → Prop := fun m ↦ x (ODE.cyclicPrev^[m] i₀) ≠ 0
    classical
    have hex_m : ∃ m : ℕ, P m := ⟨m₀, by dsimp [P]; rw [hm₀]; exact hj₀_nz⟩
    let m_min := Nat.find hex_m
    have hm_pos : 2 ≤ m_min := by
      by_contra hlt2
      have h01 : m_min = 0 ∨ m_min = 1 := by omega
      rcases h01 with h0 | h1
      · have hspec : P m_min := Nat.find_spec hex_m; rw [h0] at hspec; exact hspec hi₀_zero
      · have hspec : P m_min := Nat.find_spec hex_m; rw [h1] at hspec; exact hspec hp
    have hm1_zero : x (ODE.cyclicPrev^[m_min - 1] i₀) = 0 := by
      by_contra hnz; exact Nat.find_min hex_m (by omega : m_min - 1 < m_min) hnz
    have hm2_zero : x (ODE.cyclicPrev^[m_min - 2] i₀) = 0 := by
      by_contra hnz; exact Nat.find_min hex_m (by omega : m_min - 2 < m_min) hnz
    let k := ODE.cyclicPrev^[m_min - 1] i₀
    have hk_prev : ODE.cyclicPrev k = ODE.cyclicPrev^[m_min] i₀ := by
      dsimp [k]; rw [← Function.iterate_succ_apply' ODE.cyclicPrev (m_min - 1) i₀]
      congr 1; omega
    have hk_next : ODE.cyclicNext k = ODE.cyclicPrev^[m_min - 2] i₀ := by
      dsimp [k]; have hstep : m_min - 1 = (m_min - 2) + 1 := by omega
      rw [hstep, Function.iterate_succ_apply', ODE.cyclicNext_cyclicPrev]
    refine ⟨k, mem_activeZeroSetWith_iff.mpr ⟨?_, hm1_zero, ?_⟩⟩
    · rw [hk_prev]; exact Nat.find_spec hex_m
    · rw [hk_next, hm2_zero, mul_zero, zero_mul]
  · exact ⟨i₀, mem_activeZeroSetWith_iff.mpr ⟨hp, hi₀_zero, hi₀_nonneg⟩⟩

theorem activeZeroSetWith_disjoint_pair {δ : Fin n → ℝ} {x : Fin n → ℝ} {i j : Fin n}
    (hi : i ∈ activeZeroSetWith δ x) (hj : j ∈ activeZeroSetWith δ x) (hij : i ≠ j) :
    i ≠ ODE.cyclicNext j ∧ ODE.cyclicNext i ≠ ODE.cyclicNext j := by
  refine ⟨?_, fun h ↦ hij (ODE.cyclicNext_injective h)⟩
  intro h
  have hprev : ODE.cyclicPrev i = j := by rw [h, ODE.cyclicPrev_cyclicNext]
  exact (mem_activeZeroSetWith_iff.mp hi).1 (hprev ▸ (mem_activeZeroSetWith_iff.mp hj).2.1)

end SignParamExtremaAndStrata

end Papers.arxiv_2401_08137
