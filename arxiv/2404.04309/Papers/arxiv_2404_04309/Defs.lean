module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasile Berinde, "An inertial self-adaptive
   algorithm for solving split feasibility problems and fixed point problems in the class of
   demicontractive mappings", arXiv:2404.04309v1, https://arxiv.org/abs/2404.04309. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.Demiclosedness
public import PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Definitions for Split Feasibility and Inertial Self-Adaptive Algorithms

This module defines the core mathematical objects and iterative sequences for solving the split
feasibility problem (SFP) and fixed-point problem for $k$-demicontractive mappings in real
Hilbert spaces:

- **Split feasibility set, proximity objective, and gradient**: `sfpSet`
  ($\mathrm{SFP}(C, Q) = \{x \in C \mid A x \in Q\}$), `sfpObjective`
  ($f(x) = \frac{1}{2} \|(I - P_Q) A x\|^2$), and `sfpGrad`
  ($\nabla f(x) = A^*(I - P_Q) A x$), together with unfolding and evaluation lemmas.
- **Mapping classes and demiclosedness**: `IsNonexpansiveMap`, `IsQuasiNonexpansiveMap`,
  `IsStrictlyPseudocontractiveMap`, `IsDemicontractiveMap`, and `IsDemiclosedAtZero`, directly
  defined via the canonical predicates `IsNonexpansiveOn`, `IsQuasiNonexpansiveOn`,
  `IsStrictlyPseudocontractiveOn`, `IsDemicontractiveOn`, and `IsDemiclosedAtOn`.
- **Inertial self-adaptive hybrid algorithm**: `inertialTheta`, `inertialExtrapolate`,
  `adaptiveStepsize`, `hybridInertialStepY`, `hybridInertialPair`, `hybridInertialSeq`, and
  `hybridInertialAuxV`, formalizing the iterative scheme of Algorithm 1.

## Main declarations

- `sfpSet`, `sfpSet_def`, `mem_sfpSet_iff`, `sfpSet_eq_inter_preimage`, `isClosed_sfpSet`,
  `convex_sfpSet`
- `sfpObjective`, `sfpObjective_def`, `sfpObjective_nonneg`, `sfpObjective_eq_zero_iff`
- `sfpGrad`, `sfpGrad_def`
- `IsNonexpansiveMap`, `IsQuasiNonexpansiveMap`, `IsStrictlyPseudocontractiveMap`,
  `IsDemicontractiveMap`, `IsDemiclosedAtZero`
- `inertialTheta`, `inertialTheta_def`, `inertialTheta_of_ne`, `inertialTheta_of_eq`,
  `inertialTheta_nonneg`, `inertialTheta_le`, `inertialTheta_mul_norm_le`
- `inertialExtrapolate`, `inertialExtrapolate_def`, `inertialExtrapolate_apply`
- `adaptiveStepsize`, `adaptiveStepsize_def`, `adaptiveStepsize_apply`,
  `adaptiveStepsize_eq_div`, `adaptiveStepsize_nonneg`, `adaptiveStepsize_mul_norm_sq_eq`,
  `adaptiveStepsize_of_sfpGrad_eq_zero`, `adaptiveStepsize_of_sfpGrad_ne_zero`
- `hybridInertialStepY`, `hybridInertialStepY_def`, `hybridInertialStepY_apply`,
  `hybridInertialStepY_mem`
- `hybridInertialPair`, `hybridInertialSeq`, `hybridInertialSeq_zero`, `hybridInertialSeq_one`,
  `hybridInertialSeq_add_two`
- `hybridInertialAuxV`, `hybridInertialAuxV_def`, `hybridInertialAuxV_apply`,
  `hybridInertialSeq_add_two_eq_auxV`

## Source correspondence

Anchored to `main.tex` (`arXiv:2404.04309v1`):
- Eq. (1), Eq. (2): `sfpSet`, `sfpSet_def`, `mem_sfpSet_iff`,
  `sfpSet_eq_inter_preimage`
- Eq. (5), Eq. (6): `sfpObjective`, `sfpObjective_def`, `sfpGrad`, `sfpGrad_def`
- Definition 1: `IsNonexpansiveMap`, `IsQuasiNonexpansiveMap`,
  `IsStrictlyPseudocontractiveMap`, `IsDemicontractiveMap`
- Definition 2: `IsDemiclosedAtZero`
- Eq. (18), Eq. (19), Eq. (24): `inertialTheta`, `inertialExtrapolate`,
  `adaptiveStepsize`, `hybridInertialStepY`, `hybridInertialSeq`, `hybridInertialAuxV`
-/

public section

namespace Papers.arxiv_2404_04309

open Set

section SplitFeasibility

variable {H₁ H₂ : Type*}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- The solution set $\mathrm{SFP}(C, Q) = \{x \in C \mid A x \in Q\}$ of the split feasibility
problem for subsets $C \subseteq H_1$, $Q \subseteq H_2$ and a bounded linear operator
$A : H_1 \to_L H_2$. -/
def sfpSet (C : Set H₁) (Q : Set H₂) (A : H₁ →L[ℝ] H₂) : Set H₁ :=
  {x ∈ C | A x ∈ Q}

/-- Definitional equality for `sfpSet`. -/
theorem sfpSet_def (C : Set H₁) (Q : Set H₂) (A : H₁ →L[ℝ] H₂) :
    sfpSet C Q A = {x ∈ C | A x ∈ Q} := by
  unfold sfpSet
  rfl

/-- Membership characterization for `sfpSet`. -/
@[simp, grind =]
theorem mem_sfpSet_iff {C : Set H₁} {Q : Set H₂} {A : H₁ →L[ℝ] H₂} {x : H₁} :
    x ∈ sfpSet C Q A ↔ x ∈ C ∧ A x ∈ Q := by
  unfold sfpSet
  rfl

/-- Characterization of `sfpSet C Q A` as $C \cap A^{-1}(Q)$. -/
theorem sfpSet_eq_inter_preimage (C : Set H₁) (Q : Set H₂) (A : H₁ →L[ℝ] H₂) :
    sfpSet C Q A = C ∩ A ⁻¹' Q := by
  unfold sfpSet
  rfl

/-- The solution set $\mathrm{SFP}(C, Q)$ is closed whenever $C$ and $Q$ are closed. -/
theorem isClosed_sfpSet {C : Set H₁} (hC : IsClosed C) {Q : Set H₂} (hQ : IsClosed Q)
    (A : H₁ →L[ℝ] H₂) : IsClosed (sfpSet C Q A) :=
  hC.inter (hQ.preimage A.continuous)

/-- The solution set $\mathrm{SFP}(C, Q)$ is convex whenever $C$ and $Q$ are convex. -/
theorem convex_sfpSet {C : Set H₁} (hC : Convex ℝ C) {Q : Set H₂} (hQ : Convex ℝ Q)
    (A : H₁ →L[ℝ] H₂) : Convex ℝ (sfpSet C Q A) :=
  hC.inter (hQ.linear_preimage A.toLinearMap)

/-- The split-feasibility proximity objective
$f(x) = \frac{1}{2} \|A x - P_Q(A x)\|^2 = \frac{1}{2} \|(I - P_Q) A x\|^2$. -/
noncomputable def sfpObjective [CompleteSpace H₂] (Q : Set H₂) (hneQ : Q.Nonempty)
    (hclQ : IsClosed Q) (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂) (x : H₁) : ℝ :=
  (1 / 2 : ℝ) * ‖A x - GameTheory.hilbertProjection Q hneQ hclQ.isComplete hconvQ (A x)‖ ^ 2

/-- Definitional equality for `sfpObjective`. -/
theorem sfpObjective_def [CompleteSpace H₂] (Q : Set H₂) (hneQ : Q.Nonempty) (hclQ : IsClosed Q)
    (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂) (x : H₁) :
    sfpObjective Q hneQ hclQ hconvQ A x =
      (1 / 2 : ℝ) *
        ‖A x - GameTheory.hilbertProjection Q hneQ hclQ.isComplete hconvQ (A x)‖ ^ 2 := by
  unfold sfpObjective
  rfl

/-- Nonnegativity of `sfpObjective`. -/
theorem sfpObjective_nonneg [CompleteSpace H₂] (Q : Set H₂) (hneQ : Q.Nonempty) (hclQ : IsClosed Q)
    (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂) (x : H₁) :
    0 ≤ sfpObjective Q hneQ hclQ hconvQ A x := by
  rw [sfpObjective_def]
  positivity

/-- The proximity objective $f(x)$ vanishes if and only if $A x \in Q$. -/
theorem sfpObjective_eq_zero_iff [CompleteSpace H₂] {Q : Set H₂} (hneQ : Q.Nonempty)
    (hclQ : IsClosed Q) (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂) {x : H₁} :
    sfpObjective Q hneQ hclQ hconvQ A x = 0 ↔ A x ∈ Q := by
  rw [sfpObjective_def, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  constructor
  · rintro (h | h)
    · norm_num at h
    · rw [h]
      exact GameTheory.hilbertProjection_mem Q hneQ hclQ.isComplete hconvQ (A x)
  · intro hxQ
    right
    exact (GameTheory.hilbertProjection_eq_self hneQ hclQ.isComplete hconvQ hxQ).symm

/-- The gradient $\nabla f(x) = A^*(A x - P_Q(A x)) = A^*(I - P_Q) A x$ of the proximity
objective `sfpObjective`. -/
noncomputable def sfpGrad [CompleteSpace H₁] [CompleteSpace H₂] (Q : Set H₂) (hneQ : Q.Nonempty)
    (hclQ : IsClosed Q) (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂) (x : H₁) : H₁ :=
  A.adjoint (A x - GameTheory.hilbertProjection Q hneQ hclQ.isComplete hconvQ (A x))

/-- Definitional equality for `sfpGrad`. -/
theorem sfpGrad_def [CompleteSpace H₁] [CompleteSpace H₂] (Q : Set H₂) (hneQ : Q.Nonempty)
    (hclQ : IsClosed Q) (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂) (x : H₁) :
    sfpGrad Q hneQ hclQ hconvQ A x =
      A.adjoint (A x - GameTheory.hilbertProjection Q hneQ hclQ.isComplete hconvQ (A x)) := by
  unfold sfpGrad
  rfl

end SplitFeasibility

section MappingClasses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A self-mapping $T : H \to H$ is nonexpansive on $C \subseteq H$ if
$\|T x - T y\| \le \|x - y\|$ for all $x, y \in C$. -/
abbrev IsNonexpansiveMap (C : Set H) (T : H → H) : Prop :=
  IsNonexpansiveOn C T

/-- A self-mapping $T : H \to H$ is quasi-nonexpansive on $C \subseteq H$ if
$C \cap \mathrm{Fix}(T) \ne \emptyset$ and $\|T x - y\| \le \|x - y\|$ for all $x \in C$ and
$y \in C \cap \mathrm{Fix}(T)$. -/
abbrev IsQuasiNonexpansiveMap (C : Set H) (T : H → H) : Prop :=
  IsQuasiNonexpansiveOn C T

/-- A self-mapping $T : H \to H$ is $k$-strictly pseudocontractive on $C \subseteq H$ if
$k < 1$ and $\|T x - T y\|^2 \le \|x - y\|^2 + k \|x - y - T x + T y\|^2$ for all
$x, y \in C$. -/
abbrev IsStrictlyPseudocontractiveMap (C : Set H) (k : ℝ) (T : H → H) : Prop :=
  IsStrictlyPseudocontractiveOn C k T

/-- A self-mapping $T : H \to H$ is $k$-demicontractive on $C \subseteq H$ if
$C \cap \mathrm{Fix}(T) \ne \emptyset$, $k < 1$, and
$\|T x - y\|^2 \le \|x - y\|^2 + k \|x - T x\|^2$ for all $x \in C$ and
$y \in C \cap \mathrm{Fix}(T)$. -/
abbrev IsDemicontractiveMap (C : Set H) (k : ℝ) (T : H → H) : Prop :=
  IsDemicontractiveOn C k T

/-- A mapping $S : H \to H$ is demiclosed at $0$ on $C \subseteq H$ if for every sequence
$(x_k)$ in $C$ converging weakly to $x$ with $S(x_k) \to 0$ in norm, we have $x \in C$ and
$S(x) = 0$. -/
abbrev IsDemiclosedAtZero (C : Set H) (S : H → H) : Prop :=
  IsDemiclosedAtOn C S 0

end MappingClasses

section InertialDefs

variable {H₁ : Type*} [NormedAddCommGroup H₁]

/-- The adaptive inertial parameter $\theta_n$ defined in Algorithm 1:
$\theta_n = \min\{\theta, \varepsilon_n / \|x_n - x_{n-1}\|\}$ if $x_n \ne x_{n-1}$, and
$\theta_n = \theta$ otherwise. -/
noncomputable def inertialTheta (θ : ℝ) (ε : ℕ → ℝ) (x : ℕ → H₁) (n : ℕ) : ℝ :=
  @ite ℝ (x n ≠ x (n - 1)) (Classical.propDecidable _)
    (min θ (ε n / ‖x n - x (n - 1)‖)) θ

/-- Definitional equality for `inertialTheta`. -/
theorem inertialTheta_def (θ : ℝ) (ε : ℕ → ℝ) (x : ℕ → H₁) (n : ℕ) :
    inertialTheta θ ε x n =
      @ite ℝ (x n ≠ x (n - 1)) (Classical.propDecidable _)
        (min θ (ε n / ‖x n - x (n - 1)‖)) θ := by
  unfold inertialTheta
  rfl

/-- Evaluation of `inertialTheta` when `x n ≠ x (n - 1)`. -/
theorem inertialTheta_of_ne {θ : ℝ} {ε : ℕ → ℝ} {x : ℕ → H₁} {n : ℕ}
    (hne : x n ≠ x (n - 1)) :
    inertialTheta θ ε x n = min θ (ε n / ‖x n - x (n - 1)‖) := by
  rw [inertialTheta_def, ite_eq_left]
  exact fun h ↦ False.elim (hne h)

/-- Evaluation of `inertialTheta` when `x n = x (n - 1)`. -/
theorem inertialTheta_of_eq {θ : ℝ} {ε : ℕ → ℝ} {x : ℕ → H₁} {n : ℕ}
    (heq : x n = x (n - 1)) :
    inertialTheta θ ε x n = θ := by
  rw [inertialTheta_def, ite_eq_right]
  exact fun h ↦ False.elim (h heq)

/-- Nonnegativity of `inertialTheta` when `0 ≤ θ` and `0 ≤ ε n`. -/
theorem inertialTheta_nonneg {θ : ℝ} (hθ : 0 ≤ θ) {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n)
    (x : ℕ → H₁) (n : ℕ) : 0 ≤ inertialTheta θ ε x n := by
  by_cases hne : x n ≠ x (n - 1)
  · rw [inertialTheta_of_ne hne]
    exact le_min hθ (div_nonneg (hε n) (norm_nonneg _))
  · push Not at hne
    rw [inertialTheta_of_eq hne]
    exact hθ

/-- Upper bound `inertialTheta θ ε x n ≤ θ`. -/
theorem inertialTheta_le {θ : ℝ} {ε : ℕ → ℝ}
    (x : ℕ → H₁) (n : ℕ) : inertialTheta θ ε x n ≤ θ := by
  by_cases hne : x n ≠ x (n - 1)
  · rw [inertialTheta_of_ne hne]
    exact min_le_left _ _
  · push Not at hne
    rw [inertialTheta_of_eq hne]

/-- Key inertial product bound $\theta_n \|x_n - x_{n-1}\| \le \varepsilon_n$ for
$0 \le \varepsilon_n$. -/
theorem inertialTheta_mul_norm_le (θ : ℝ) {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n)
    (x : ℕ → H₁) (n : ℕ) :
    inertialTheta θ ε x n * ‖x n - x (n - 1)‖ ≤ ε n := by
  by_cases hne : x n ≠ x (n - 1)
  · rw [inertialTheta_of_ne hne]
    have hpos : 0 < ‖x n - x (n - 1)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    calc min θ (ε n / ‖x n - x (n - 1)‖) * ‖x n - x (n - 1)‖
        ≤ (ε n / ‖x n - x (n - 1)‖) * ‖x n - x (n - 1)‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le
      _ = ε n := div_mul_cancel₀ _ hpos.ne'
  · push Not at hne
    rw [inertialTheta_of_eq hne, hne, sub_self, norm_zero, mul_zero]
    exact hε n

variable [Module ℝ H₁]

/-- The inertial extrapolated point $u_n = x_n + \theta_n (x_n - x_{n-1})$. -/
noncomputable def inertialExtrapolate (θ : ℝ) (ε : ℕ → ℝ) (x : ℕ → H₁) (n : ℕ) : H₁ :=
  x n + inertialTheta θ ε x n • (x n - x (n - 1))

/-- Definitional equality for `inertialExtrapolate`. -/
theorem inertialExtrapolate_def (θ : ℝ) (ε : ℕ → ℝ) (x : ℕ → H₁) :
    inertialExtrapolate θ ε x = fun n ↦ x n + inertialTheta θ ε x n • (x n - x (n - 1)) := by
  unfold inertialExtrapolate
  rfl

/-- Pointwise evaluation for `inertialExtrapolate`. -/
@[simp, grind =]
theorem inertialExtrapolate_apply (θ : ℝ) (ε : ℕ → ℝ) (x : ℕ → H₁) (n : ℕ) :
    inertialExtrapolate θ ε x n = x n + inertialTheta θ ε x n • (x n - x (n - 1)) := by
  unfold inertialExtrapolate
  rfl

/-- The auxiliary convex combination $v_n = \frac{1}{1 - \alpha_n}(\beta_n u_n + \gamma_n y_n)$
used in the convergence analysis. -/
noncomputable def hybridInertialAuxV (α β γ : ℕ → ℝ) (u y : ℕ → H₁) (n : ℕ) : H₁ :=
  (1 - α n)⁻¹ • (β n • u n + γ n • y n)

/-- Definitional equality for `hybridInertialAuxV`. -/
theorem hybridInertialAuxV_def (α β γ : ℕ → ℝ) (u y : ℕ → H₁) :
    hybridInertialAuxV α β γ u y = fun n ↦ (1 - α n)⁻¹ • (β n • u n + γ n • y n) := by
  unfold hybridInertialAuxV
  rfl

/-- Pointwise evaluation for `hybridInertialAuxV`. -/
@[simp, grind =]
theorem hybridInertialAuxV_apply (α β γ : ℕ → ℝ) (u y : ℕ → H₁) (n : ℕ) :
    hybridInertialAuxV α β γ u y n = (1 - α n)⁻¹ • (β n • u n + γ n • y n) := by
  unfold hybridInertialAuxV
  rfl

end InertialDefs

section AlgorithmDefs

variable {H₁ H₂ : Type*}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- The self-adaptive step size $\tau_n$: explicitly $0$ when $\nabla f(u_n) = 0$, and
$\frac{\rho_n f(u_n)}{\|\nabla f(u_n)\|^2}$ otherwise. Setting $\tau_n = 0$ when
$\nabla f(u_n) = 0$ keeps Algorithm 1 total as an infinite sequence rather than halting at
Step 3 (`main.tex:326`), matching the paper's infinite-sequence convergence analysis and avoiding
premature termination outside $\mathrm{Fix}(S) \cap \mathrm{SFP}(C, Q)$. -/
noncomputable def adaptiveStepsize (Q : Set H₂) (hneQ : Q.Nonempty) (hclQ : IsClosed Q)
    (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂) (ρ : ℕ → ℝ) (u : ℕ → H₁) (n : ℕ) : ℝ :=
  @ite ℝ (sfpGrad Q hneQ hclQ hconvQ A (u n) = 0) (Classical.propDecidable _) 0
    (ρ n * sfpObjective Q hneQ hclQ hconvQ A (u n) /
      ‖sfpGrad Q hneQ hclQ hconvQ A (u n)‖ ^ 2)

/-- Definitional equality for `adaptiveStepsize`. -/
theorem adaptiveStepsize_def (Q : Set H₂) (hneQ : Q.Nonempty) (hclQ : IsClosed Q)
    (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂) (ρ : ℕ → ℝ) (u : ℕ → H₁) (n : ℕ) :
    adaptiveStepsize Q hneQ hclQ hconvQ A ρ u n =
      @ite ℝ (sfpGrad Q hneQ hclQ hconvQ A (u n) = 0) (Classical.propDecidable _) 0
        (ρ n * sfpObjective Q hneQ hclQ hconvQ A (u n) /
          ‖sfpGrad Q hneQ hclQ hconvQ A (u n)‖ ^ 2) := by
  unfold adaptiveStepsize
  rfl

/-- Pointwise evaluation for `adaptiveStepsize`. -/
@[simp, grind =]
theorem adaptiveStepsize_apply (Q : Set H₂) (hneQ : Q.Nonempty) (hclQ : IsClosed Q)
    (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂) (ρ : ℕ → ℝ) (u : ℕ → H₁) (n : ℕ) :
    adaptiveStepsize Q hneQ hclQ hconvQ A ρ u n =
      @ite ℝ (sfpGrad Q hneQ hclQ hconvQ A (u n) = 0) (Classical.propDecidable _) 0
        (ρ n * sfpObjective Q hneQ hclQ hconvQ A (u n) /
          ‖sfpGrad Q hneQ hclQ hconvQ A (u n)‖ ^ 2) := by
  unfold adaptiveStepsize
  rfl

/-- Unconditional fraction form of `adaptiveStepsize` (equal to `0` when
$\nabla f(u_n) = 0$). -/
theorem adaptiveStepsize_eq_div (Q : Set H₂) (hneQ : Q.Nonempty) (hclQ : IsClosed Q)
    (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂) (ρ : ℕ → ℝ) (u : ℕ → H₁) (n : ℕ) :
    adaptiveStepsize Q hneQ hclQ hconvQ A ρ u n =
      ρ n * sfpObjective Q hneQ hclQ hconvQ A (u n) /
        ‖sfpGrad Q hneQ hclQ hconvQ A (u n)‖ ^ 2 := by
  rw [adaptiveStepsize_def]
  split_ifs with hgrad
  · simp [hgrad]
  · rfl

/-- Nonnegativity of `adaptiveStepsize` when `0 ≤ ρ n`. -/
theorem adaptiveStepsize_nonneg (Q : Set H₂) (hneQ : Q.Nonempty) (hclQ : IsClosed Q)
    (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂) {ρ : ℕ → ℝ} (hρ : ∀ n, 0 ≤ ρ n)
    (u : ℕ → H₁) (n : ℕ) : 0 ≤ adaptiveStepsize Q hneQ hclQ hconvQ A ρ u n := by
  rw [adaptiveStepsize_eq_div]
  exact div_nonneg (mul_nonneg (hρ n) (sfpObjective_nonneg Q hneQ hclQ hconvQ A (u n)))
    (sq_nonneg _)

/-- Clearing denominators in `adaptiveStepsize` when `sfpGrad ... ≠ 0`. -/
theorem adaptiveStepsize_mul_norm_sq_eq (Q : Set H₂) (hneQ : Q.Nonempty) (hclQ : IsClosed Q)
    (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂) (ρ : ℕ → ℝ) (u : ℕ → H₁) (n : ℕ)
    (hgrad : sfpGrad Q hneQ hclQ hconvQ A (u n) ≠ 0) :
    adaptiveStepsize Q hneQ hclQ hconvQ A ρ u n *
      ‖sfpGrad Q hneQ hclQ hconvQ A (u n)‖ ^ 2 =
      ρ n * sfpObjective Q hneQ hclQ hconvQ A (u n) := by
  rw [adaptiveStepsize_eq_div]
  exact div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hgrad))

/-- When `sfpGrad ... = 0`, `adaptiveStepsize` evaluates to `0`. -/
theorem adaptiveStepsize_of_sfpGrad_eq_zero (Q : Set H₂) (hneQ : Q.Nonempty) (hclQ : IsClosed Q)
    (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂) (ρ : ℕ → ℝ) (u : ℕ → H₁) (n : ℕ)
    (hgrad : sfpGrad Q hneQ hclQ hconvQ A (u n) = 0) :
    adaptiveStepsize Q hneQ hclQ hconvQ A ρ u n = 0 := by
  rw [adaptiveStepsize_def]
  simp [hgrad]

/-- Evaluation of `adaptiveStepsize` when `sfpGrad ... ≠ 0`. -/
theorem adaptiveStepsize_of_sfpGrad_ne_zero (Q : Set H₂) (hneQ : Q.Nonempty) (hclQ : IsClosed Q)
    (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂) (ρ : ℕ → ℝ) (u : ℕ → H₁) (n : ℕ)
    (hgrad : sfpGrad Q hneQ hclQ hconvQ A (u n) ≠ 0) :
    adaptiveStepsize Q hneQ hclQ hconvQ A ρ u n =
      ρ n * sfpObjective Q hneQ hclQ hconvQ A (u n) /
        ‖sfpGrad Q hneQ hclQ hconvQ A (u n)‖ ^ 2 := by
  rw [adaptiveStepsize_def]
  simp [hgrad]

/-- The intermediate projected averaged point
$y_n = P_C\big((1 - \delta_n)(u_n - \tau_n \nabla f(u_n)) + \delta_n S_\lambda(u_n)\big)$. -/
noncomputable def hybridInertialStepY (C : Set H₁) (hneC : C.Nonempty) (hclC : IsClosed C)
    (hconvC : Convex ℝ C) (Q : Set H₂) (hneQ : Q.Nonempty) (hclQ : IsClosed Q)
    (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂) (S : H₁ → H₁) (lam : ℝ)
    (ρ δ : ℕ → ℝ) (u : ℕ → H₁) (n : ℕ) : H₁ :=
  GameTheory.hilbertProjection C hneC hclC.isComplete hconvC
    ((1 - δ n) • (u n - adaptiveStepsize Q hneQ hclQ hconvQ A ρ u n •
        sfpGrad Q hneQ hclQ hconvQ A (u n)) +
      δ n • krasnoselskiiAvg lam S (u n))

/-- Definitional equality for `hybridInertialStepY`. -/
theorem hybridInertialStepY_def (C : Set H₁) (hneC : C.Nonempty) (hclC : IsClosed C)
    (hconvC : Convex ℝ C) (Q : Set H₂) (hneQ : Q.Nonempty) (hclQ : IsClosed Q)
    (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂) (S : H₁ → H₁) (lam : ℝ)
    (ρ δ : ℕ → ℝ) (u : ℕ → H₁) (n : ℕ) :
    hybridInertialStepY C hneC hclC hconvC Q hneQ hclQ hconvQ A S lam ρ δ u n =
      GameTheory.hilbertProjection C hneC hclC.isComplete hconvC
        ((1 - δ n) • (u n - adaptiveStepsize Q hneQ hclQ hconvQ A ρ u n •
            sfpGrad Q hneQ hclQ hconvQ A (u n)) +
          δ n • krasnoselskiiAvg lam S (u n)) := by
  unfold hybridInertialStepY
  rfl

/-- Pointwise evaluation for `hybridInertialStepY`. -/
@[simp, grind =]
theorem hybridInertialStepY_apply (C : Set H₁) (hneC : C.Nonempty) (hclC : IsClosed C)
    (hconvC : Convex ℝ C) (Q : Set H₂) (hneQ : Q.Nonempty) (hclQ : IsClosed Q)
    (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂) (S : H₁ → H₁) (lam : ℝ)
    (ρ δ : ℕ → ℝ) (u : ℕ → H₁) (n : ℕ) :
    hybridInertialStepY C hneC hclC hconvC Q hneQ hclQ hconvQ A S lam ρ δ u n =
      GameTheory.hilbertProjection C hneC hclC.isComplete hconvC
        ((1 - δ n) • (u n - adaptiveStepsize Q hneQ hclQ hconvQ A ρ u n •
            sfpGrad Q hneQ hclQ hconvQ A (u n)) +
          δ n • krasnoselskiiAvg lam S (u n)) := by
  unfold hybridInertialStepY
  rfl

/-- Every iterate $y_n$ belongs to $C$. -/
theorem hybridInertialStepY_mem (C : Set H₁) (hneC : C.Nonempty) (hclC : IsClosed C)
    (hconvC : Convex ℝ C) (Q : Set H₂) (hneQ : Q.Nonempty) (hclQ : IsClosed Q)
    (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂) (S : H₁ → H₁) (lam : ℝ)
    (ρ δ : ℕ → ℝ) (u : ℕ → H₁) (n : ℕ) :
    hybridInertialStepY C hneC hclC hconvC Q hneQ hclQ hconvQ A S lam ρ δ u n ∈ C :=
  GameTheory.hilbertProjection_mem C hneC hclC.isComplete hconvC _

/-- Auxiliary consecutive-pair state `(x_n, x_{n+1})` for Algorithm 1. Continues as a total
infinite sequence (setting $\tau_n = 0$ when $\nabla f(u_n) = 0$) rather than halting at Step 3
(`main.tex:326`), matching the convergence proofs of Lemmas 6–7 and Theorem 1. -/
noncomputable def hybridInertialPair (C : Set H₁) (hneC : C.Nonempty) (hclC : IsClosed C)
    (hconvC : Convex ℝ C) (Q : Set H₂) (hneQ : Q.Nonempty) (hclQ : IsClosed Q)
    (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂) (S : H₁ → H₁) (g : H₁ → H₁)
    (x₀ x₁ : H₁) (θ lam : ℝ) (ε ρ α β γ δ : ℕ → ℝ) : ℕ → H₁ × H₁
  | 0 => (x₀, x₁)
  | m + 1 =>
    let p := hybridInertialPair C hneC hclC hconvC Q hneQ hclQ hconvQ A S g x₀ x₁
      θ lam ε ρ α β γ δ m
    let xPrev := p.1
    let xCurr := p.2
    let θm := @ite ℝ (xCurr ≠ xPrev) (Classical.propDecidable _)
      (min θ (ε (m + 1) / ‖xCurr - xPrev‖)) θ
    let um := xCurr + θm • (xCurr - xPrev)
    let ym := GameTheory.hilbertProjection C hneC hclC.isComplete hconvC
      ((1 - δ (m + 1)) • (um - adaptiveStepsize Q hneQ hclQ hconvQ A ρ
          (fun _ ↦ um) (m + 1) • sfpGrad Q hneQ hclQ hconvQ A um) +
        δ (m + 1) • krasnoselskiiAvg lam S um)
    let xNext := α (m + 1) • g xCurr + β (m + 1) • um + γ (m + 1) • ym
    (xCurr, xNext)

private theorem hybridInertialPair_snd (C : Set H₁) (hneC : C.Nonempty) (hclC : IsClosed C)
    (hconvC : Convex ℝ C) (Q : Set H₂) (hneQ : Q.Nonempty) (hclQ : IsClosed Q)
    (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂) (S : H₁ → H₁) (g : H₁ → H₁)
    (x₀ x₁ : H₁) (θ lam : ℝ) (ε ρ α β γ δ : ℕ → ℝ) (m : ℕ) :
    (hybridInertialPair C hneC hclC hconvC Q hneQ hclQ hconvQ A S g x₀ x₁
      θ lam ε ρ α β γ δ m).2 =
    (hybridInertialPair C hneC hclC hconvC Q hneQ hclQ hconvQ A S g x₀ x₁
      θ lam ε ρ α β γ δ (m + 1)).1 :=
  rfl

/-- Two-step recursion generating the total infinite sequence $\{x_n\}_{n \ge 0}$ of Algorithm 1
from initial points $x_0, x_1 \in H_1$ (continuing with $\tau_n = 0$ when $\nabla f(u_n) = 0$
rather than stopping at Step 3, `main.tex:326`; see `README.md#formalization-notes`). -/
noncomputable def hybridInertialSeq (C : Set H₁) (hneC : C.Nonempty) (hclC : IsClosed C)
    (hconvC : Convex ℝ C) (Q : Set H₂) (hneQ : Q.Nonempty) (hclQ : IsClosed Q)
    (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂) (S : H₁ → H₁) (g : H₁ → H₁)
    (x₀ x₁ : H₁) (θ lam : ℝ) (ε ρ α β γ δ : ℕ → ℝ) (n : ℕ) : H₁ :=
  (hybridInertialPair C hneC hclC hconvC Q hneQ hclQ hconvQ A S g x₀ x₁
    θ lam ε ρ α β γ δ n).1

/-- Initial value $x_0$ of `hybridInertialSeq`. -/
@[simp]
theorem hybridInertialSeq_zero (C : Set H₁) (hneC : C.Nonempty) (hclC : IsClosed C)
    (hconvC : Convex ℝ C) (Q : Set H₂) (hneQ : Q.Nonempty) (hclQ : IsClosed Q)
    (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂) (S : H₁ → H₁) (g : H₁ → H₁)
    (x₀ x₁ : H₁) (θ lam : ℝ) (ε ρ α β γ δ : ℕ → ℝ) :
    hybridInertialSeq C hneC hclC hconvC Q hneQ hclQ hconvQ A S g x₀ x₁
      θ lam ε ρ α β γ δ 0 = x₀ := by
  unfold hybridInertialSeq hybridInertialPair
  rfl

/-- Second initial value $x_1$ of `hybridInertialSeq`. -/
@[simp]
theorem hybridInertialSeq_one (C : Set H₁) (hneC : C.Nonempty) (hclC : IsClosed C)
    (hconvC : Convex ℝ C) (Q : Set H₂) (hneQ : Q.Nonempty) (hclQ : IsClosed Q)
    (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂) (S : H₁ → H₁) (g : H₁ → H₁)
    (x₀ x₁ : H₁) (θ lam : ℝ) (ε ρ α β γ δ : ℕ → ℝ) :
    hybridInertialSeq C hneC hclC hconvC Q hneQ hclQ hconvQ A S g x₀ x₁
      θ lam ε ρ α β γ δ 1 = x₁ := by
  unfold hybridInertialSeq hybridInertialPair
  rfl

/-- Recurrence identity for $x_{n+1}$ ($n \ge 1$, written as $m + 2$ with $m + 1 = n$) in
`hybridInertialSeq`. -/
theorem hybridInertialSeq_add_two (C : Set H₁) (hneC : C.Nonempty) (hclC : IsClosed C)
    (hconvC : Convex ℝ C) (Q : Set H₂) (hneQ : Q.Nonempty) (hclQ : IsClosed Q)
    (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂) (S : H₁ → H₁) (g : H₁ → H₁)
    (x₀ x₁ : H₁) (θ lam : ℝ) (ε ρ α β γ δ : ℕ → ℝ) (m : ℕ) :
    let x := hybridInertialSeq C hneC hclC hconvC Q hneQ hclQ hconvQ A S g x₀ x₁
      θ lam ε ρ α β γ δ
    let u := inertialExtrapolate θ ε x
    let y := hybridInertialStepY C hneC hclC hconvC Q hneQ hclQ hconvQ A S lam ρ δ u
    x (m + 2) = α (m + 1) • g (x (m + 1)) + β (m + 1) • u (m + 1) +
      γ (m + 1) • y (m + 1) := by
  dsimp only [hybridInertialSeq, hybridInertialPair, inertialExtrapolate,
    hybridInertialStepY]
  rw [Nat.add_sub_cancel]
  set p := hybridInertialPair C hneC hclC hconvC Q hneQ hclQ hconvQ A S g x₀ x₁
    θ lam ε ρ α β γ δ
  have hθeq :
      @ite ℝ ((p m).2 ≠ (p m).1) (Classical.propDecidable _)
        (min θ (ε (m + 1) / ‖(p m).2 - (p m).1‖)) θ =
      inertialTheta θ ε (fun n ↦ (p n).1) (m + 1) := by
    by_cases hne : (p m).2 ≠ (p m).1
    · have hne' : (p (m + 1)).1 ≠ (p (m + 1 - 1)).1 := hne
      rw [ite_eq_left, inertialTheta_of_ne hne']
      · rfl
      · exact fun h ↦ False.elim (hne h)
    · have heq : (p m).2 = (p m).1 := not_not.mp hne
      have heq' : (p (m + 1)).1 = (p (m + 1 - 1)).1 := heq
      rw [ite_eq_right, inertialTheta_of_eq heq']
      exact hne
  rw [hθeq, hybridInertialPair_snd]
  dsimp only [adaptiveStepsize]
  rfl

/-- Identity $x_{m+2} = \alpha_{m+1} g(x_{m+1}) + (1 - \alpha_{m+1}) v_{m+1}$ when
$\alpha_{m+1} \ne 1$. -/
theorem hybridInertialSeq_add_two_eq_auxV (C : Set H₁) (hneC : C.Nonempty) (hclC : IsClosed C)
    (hconvC : Convex ℝ C) (Q : Set H₂) (hneQ : Q.Nonempty) (hclQ : IsClosed Q)
    (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂) (S : H₁ → H₁) (g : H₁ → H₁)
    (x₀ x₁ : H₁) (θ lam : ℝ) (ε ρ α β γ δ : ℕ → ℝ) {m : ℕ} (hα : α (m + 1) ≠ 1) :
    let x := hybridInertialSeq C hneC hclC hconvC Q hneQ hclQ hconvQ A S g x₀ x₁
      θ lam ε ρ α β γ δ
    let u := inertialExtrapolate θ ε x
    let y := hybridInertialStepY C hneC hclC hconvC Q hneQ hclQ hconvQ A S lam ρ δ u
    let v := hybridInertialAuxV α β γ u y
    x (m + 2) = α (m + 1) • g (x (m + 1)) + (1 - α (m + 1)) • v (m + 1) := by
  dsimp only
  have h1α : 1 - α (m + 1) ≠ 0 := sub_ne_zero.mpr hα.symm
  rw [hybridInertialSeq_add_two, hybridInertialAuxV_apply, add_assoc, smul_inv_smul₀ h1α]

end AlgorithmDefs

end Papers.arxiv_2404_04309
