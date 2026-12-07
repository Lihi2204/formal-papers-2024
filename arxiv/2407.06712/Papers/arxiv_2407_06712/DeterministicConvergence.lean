module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arsenii Mustafin, Aleksei Pakharev, Alex
   Olshevsky, Ioannis Ch. Paschalidis, "MDP Geometry, Normalization and Reward Balancing
   Solvers", arXiv:2407.06712 (v4), https://arxiv.org/abs/2407.06712. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06712.RewardBalancing
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Deterministic RB-S Contraction, Advantage-Reward Convergence, and Action Filtering

Complete formalization of the deterministic Safe Reward Balancing (RB-S) convergence rate,
advantage-reward convergence bound, and exact optimal-policy recovery via static and dynamic
action filtering from *MDP Geometry, Normalization and Reward Balancing Solvers*
(`arXiv:2407.06712v4`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2407.06712».jacobiDiag`, `Papers.«arxiv-2407.06712».jacobiDiagInv`,
  `Papers.«arxiv-2407.06712».jacobiSplitting`,
  `Papers.«arxiv-2407.06712».linfty_opNorm_jacobiSplitting`: diagonal part $D$, inverse $D^{-1}$,
  Jacobi splitting $W = I - D^{-1}(I - \gamma P)$, and exact $\ell_\infty$ operator norm.
* `Papers.«arxiv-2407.06712».rbsAlpha`, `Papers.«arxiv-2407.06712».rbsBeta`,
  `Papers.«arxiv-2407.06712».rbsL`, `Papers.«arxiv-2407.06712».rbsEps`: RB-S parameters
  $\alpha, \beta, l, \epsilon_t$ and equivalences to extrema over $S \times \mathrm{Policy}$.
* `Papers.«arxiv-2407.06712».rbsDelta_rbsStep_le_jacobiSplitting_mulVec`,
  `Papers.«arxiv-2407.06712».norm_rbsDelta_rbsSeq_le`,
  `Papers.«arxiv-2407.06712».isEpsOptimalLe_rbsUpdatePolicy`,
  `Papers.«arxiv-2407.06712».isEpsOptimalLe_rbsGreedyPolicy`: Jacobi domination, geometric decay,
  and $\epsilon_t$-optimality of `rbsUpdatePolicy` and `rbsGreedyPolicy`.
* `Papers.«arxiv-2407.06712».norm_optVal_add_rbsCumDelta_le`,
  `Papers.«arxiv-2407.06712».rbsSeq_sub_advantage_eq`,
  `Papers.«arxiv-2407.06712».abs_rbsSeq_sub_advantage_le`: optimal-value contraction and
  convergence of transformed rewards $r_t^a$ to $\mathrm{adv}(a, \pi^*)$.
* `Papers.«arxiv-2407.06712».actionFilterThreshold`, `Papers.«arxiv-2407.06712».minSuboptGap`,
  `Papers.«arxiv-2407.06712».rbsFilteredIter`,
  `Papers.«arxiv-2407.06712».rbsFilteredActions_eq_image_of_pow_lt`,
  `Papers.«arxiv-2407.06712».exists_nat_rbsFilteredActions_eq_image`: static and dynamic iterative
  action filtering and exact finite-time convergence to a unique optimal policy.

## Source correspondence

* Section 4 (`main.tex`, lines 411–435): Theorem 4.4
  (`thm:rb_conv`) and Corollary 4.5 (`cor:adv_rew_conv`).
* Appendix B.3 (`main.tex`, lines 682–792): Lemma B.1 (`lemma:stochnorm`) and the proofs of
  Theorem 4.4 and Corollary 4.5.
* Appendix C.3 (`main.tex`, lines 1078–1122): Algorithm 4 (`alg:rbs_with_action_filtering`,
  RB-S with Action Filtering) and its finite-time convergence analysis.
-/

public section

namespace Papers.arxiv_2407_06712

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Jacobi Splitting Matrix and Stochastic Infinity-Norm Bound -/

section JacobiSplitting
variable {S : Type*}

/-- Diagonal matrix $D = \mathrm{diag}(1 - \gamma P_{ss})$ extracted from $I - \gamma P$. -/
def jacobiDiag [DecidableEq S] (P : Matrix S S ℝ) (γ : ℝ) : Matrix S S ℝ :=
  Matrix.diagonal fun s ↦ 1 - γ * P s s
lemma jacobiDiag_def [DecidableEq S] (P : Matrix S S ℝ) (γ : ℝ) :
    jacobiDiag P γ = Matrix.diagonal fun s ↦ 1 - γ * P s s := by rfl
@[simp, grind =] lemma jacobiDiag_apply_self [DecidableEq S] (P : Matrix S S ℝ) (γ : ℝ) (s : S) :
    jacobiDiag P γ s s = 1 - γ * P s s := by simp [jacobiDiag]
@[simp, grind =] lemma jacobiDiag_apply_ne [DecidableEq S] (P : Matrix S S ℝ) (γ : ℝ) {i j : S}
    (h : i ≠ j) : jacobiDiag P γ i j = 0 := by simp [jacobiDiag, h]

/-- Explicit inverse diagonal matrix $D^{-1} = \mathrm{diag}((1 - \gamma P_{ss})^{-1})$. -/
noncomputable def jacobiDiagInv [DecidableEq S] (P : Matrix S S ℝ) (γ : ℝ) : Matrix S S ℝ :=
  Matrix.diagonal fun s ↦ (1 - γ * P s s)⁻¹
lemma jacobiDiagInv_def [DecidableEq S] (P : Matrix S S ℝ) (γ : ℝ) :
    jacobiDiagInv P γ = Matrix.diagonal fun s ↦ (1 - γ * P s s)⁻¹ := by rfl
@[simp, grind =] lemma jacobiDiagInv_apply_self [DecidableEq S] (P : Matrix S S ℝ) (γ : ℝ)
    (s : S) : jacobiDiagInv P γ s s = (1 - γ * P s s)⁻¹ := by simp [jacobiDiagInv]
@[simp, grind =] lemma jacobiDiagInv_apply_ne [DecidableEq S] (P : Matrix S S ℝ) (γ : ℝ) {i j : S}
    (h : i ≠ j) : jacobiDiagInv P γ i j = 0 := by simp [jacobiDiagInv, h]
@[simp, grind =] lemma jacobiDiag_mulVec [Fintype S] [DecidableEq S] (P : Matrix S S ℝ) (γ : ℝ)
    (v : S → ℝ) (s : S) : (jacobiDiag P γ *ᵥ v) s = (1 - γ * P s s) * v s := by
  rw [jacobiDiag_def, Matrix.mulVec_diagonal]
@[simp, grind =] lemma jacobiDiagInv_mulVec [Fintype S] [DecidableEq S] (P : Matrix S S ℝ) (γ : ℝ)
    (v : S → ℝ) (s : S) : (jacobiDiagInv P γ *ᵥ v) s = (1 - γ * P s s)⁻¹ * v s := by
  rw [jacobiDiagInv_def, Matrix.mulVec_diagonal]

private lemma one_sub_gamma_mul_diag_pos [Fintype S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    0 < 1 - γ * P s s := by
  have hle : P s s ≤ 1 := by
    rw [← hP.row_sum s]; exact Finset.single_le_sum (fun j _ ↦ hP.nonneg s j) (Finset.mem_univ s)
  nlinarith

/-- Right-inverse identity `jacobiDiag P γ * jacobiDiagInv P γ = 1` for stochastic `P`. -/
theorem jacobiDiag_mul_jacobiDiagInv [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    jacobiDiag P γ * jacobiDiagInv P γ = 1 := by
  rw [jacobiDiag_def, jacobiDiagInv_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext s; exact mul_inv_cancel₀ (one_sub_gamma_mul_diag_pos hP hγ₀ hγ₁ s).ne'

/-- Left-inverse identity `jacobiDiagInv P γ * jacobiDiag P γ = 1` for stochastic `P`. -/
theorem jacobiDiagInv_mul_jacobiDiag [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    jacobiDiagInv P γ * jacobiDiag P γ = 1 := by
  rw [jacobiDiag_def, jacobiDiagInv_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext s; exact inv_mul_cancel₀ (one_sub_gamma_mul_diag_pos hP hγ₀ hγ₁ s).ne'

/-- Nonsingular matrix inverse `(jacobiDiag P γ)⁻¹ = jacobiDiagInv P γ` for stochastic `P`. -/
theorem jacobiDiag_inv_eq [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    (jacobiDiag P γ)⁻¹ = jacobiDiagInv P γ :=
  Matrix.inv_eq_right_inv (jacobiDiag_mul_jacobiDiagInv hP hγ₀ hγ₁)

/-- Jacobi splitting matrix $W = I - D^{-1}(I - \gamma P)$ associated with `(P, γ)`. -/
noncomputable def jacobiSplitting [Fintype S] [DecidableEq S] (P : Matrix S S ℝ) (γ : ℝ) :
    Matrix S S ℝ := 1 - jacobiDiagInv P γ * (1 - γ • P)
lemma jacobiSplitting_def [Fintype S] [DecidableEq S] (P : Matrix S S ℝ) (γ : ℝ) :
    jacobiSplitting P γ = 1 - jacobiDiagInv P γ * (1 - γ • P) := by rfl

/-- Diagonal entries of `jacobiSplitting P γ` vanish for stochastic `P` and `0 ≤ γ < 1`. -/
theorem jacobiSplitting_apply_self [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (i : S) :
    jacobiSplitting P γ i i = 0 := by
  rw [jacobiSplitting_def, Matrix.sub_apply, Matrix.one_apply_eq, jacobiDiagInv_def,
    Matrix.diagonal_mul, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul,
    inv_mul_cancel₀ (one_sub_gamma_mul_diag_pos hP hγ₀ hγ₁ i).ne', sub_self]

/-- Off-diagonal entry formula `γ * P i j / (1 - γ * P i i)` for `jacobiSplitting P γ`. -/
theorem jacobiSplitting_apply_ne [Fintype S] [DecidableEq S] (P : Matrix S S ℝ) (γ : ℝ)
    {i j : S} (hij : i ≠ j) : jacobiSplitting P γ i j = γ * P i j / (1 - γ * P i i) := by
  rw [jacobiSplitting_def, Matrix.sub_apply, Matrix.one_apply_ne hij, jacobiDiagInv_def,
    Matrix.diagonal_mul, Matrix.sub_apply, Matrix.one_apply_ne hij, Matrix.smul_apply,
    smul_eq_mul, div_eq_inv_mul]; ring

/-- Nonnegativity of all entries of `jacobiSplitting P γ` for stochastic `P` and `0 ≤ γ < 1`. -/
theorem jacobiSplitting_nonneg [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (i j : S) :
    0 ≤ jacobiSplitting P γ i j := by
  by_cases hij : i = j
  · subst hij; rw [jacobiSplitting_apply_self hP hγ₀ hγ₁ i]
  · rw [jacobiSplitting_apply_ne P γ hij]
    exact div_nonneg (mul_nonneg hγ₀ (hP.nonneg i j)) (one_sub_gamma_mul_diag_pos hP hγ₀ hγ₁ i).le

/-- Absolute row sum `(γ - γ * P i i) / (1 - γ * P i i)` of `jacobiSplitting P γ` at row `i`. -/
theorem sum_abs_jacobiSplitting_row [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (i : S) :
    ∑ j : S, |jacobiSplitting P γ i j| = (γ - γ * P i i) / (1 - γ * P i i) := by
  rw [Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (jacobiSplitting_nonneg hP hγ₀ hγ₁ i j),
    ← Finset.add_sum_erase Finset.univ (fun j ↦ jacobiSplitting P γ i j) (Finset.mem_univ i),
    jacobiSplitting_apply_self hP hγ₀ hγ₁ i, zero_add,
    Finset.sum_congr rfl fun j hj ↦ jacobiSplitting_apply_ne P γ (Finset.ne_of_mem_erase hj).symm]
  have hrow := Finset.add_sum_erase Finset.univ (fun j ↦ P i j) (Finset.mem_univ i)
  rw [hP.row_sum i] at hrow
  have herase : ∑ j ∈ Finset.univ.erase i, P i j = 1 - P i i := by linarith
  rw [← Finset.sum_div, ← Finset.mul_sum, herase]; ring

/-- Exact $\ell_\infty$ operator norm of $W = I - D^{-1}(I - \gamma P)$ for row-stochastic $P$. -/
theorem linfty_opNorm_jacobiSplitting [Fintype S] [Nonempty S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    (open scoped Matrix.Norms.Operator in ‖jacobiSplitting P γ‖) =
      Finset.univ.sup' Finset.univ_nonempty (fun i : S ↦ (γ - γ * P i i) / (1 - γ * P i i)) := by
  open scoped Matrix.Norms.Operator in
  rw [Matrix.linfty_opNorm_def]
  have hrow : ∀ i : S, (↑(∑ j : S, ‖jacobiSplitting P γ i j‖₊) : ℝ) =
      (γ - γ * P i i) / (1 - γ * P i i) := fun i ↦ by
    push_cast; simpa [Real.norm_eq_abs] using sum_abs_jacobiSplitting_row hP hγ₀ hγ₁ i
  apply le_antisymm
  · obtain ⟨i₀⟩ := ‹Nonempty S›
    have hsup0 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
        (fun i : S ↦ (γ - γ * P i i) / (1 - γ * P i i)) := by
      refine le_trans ?_ (Finset.le_sup' (fun i : S ↦ (γ - γ * P i i) / (1 - γ * P i i))
        (Finset.mem_univ i₀))
      rw [← hrow i₀]; exact NNReal.coe_nonneg _
    rw [← NNReal.coe_mk _ hsup0, NNReal.coe_le_coe]
    exact Finset.sup_le fun i _ ↦ by
      rw [← NNReal.coe_le_coe, hrow i]
      exact Finset.le_sup' (fun k : S ↦ (γ - γ * P k k) / (1 - γ * P k k)) (Finset.mem_univ i)
  · refine Finset.sup'_le _ _ fun i hi ↦ ?_
    rw [← hrow i, NNReal.coe_le_coe]
    exact Finset.le_sup (f := fun k : S ↦ ∑ j : S, ‖jacobiSplitting P γ k j‖₊) hi

/-- Supremum-norm contraction bound for `jacobiSplitting P γ *ᵥ v`. -/
theorem norm_jacobiSplitting_mulVec_le [Fintype S] [Nonempty S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (v : S → ℝ) : ‖jacobiSplitting P γ *ᵥ v‖ ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun i : S ↦ (γ - γ * P i i) / (1 - γ * P i i)) * ‖v‖ := by
  open scoped Matrix.Norms.Operator in
  rw [← linfty_opNorm_jacobiSplitting hP hγ₀ hγ₁]
  exact Matrix.linfty_opNorm_mulVec (jacobiSplitting P γ) v

end JacobiSplitting

/-! ### 2. Contraction Parameters and Convergence Rate of Safe Reward Balancing -/

/-- Finite deterministic policy space `Policy st` when `S` and `A` are finite. -/
noncomputable instance instFintypePolicy {S A : Type*} [Fintype S] [Fintype A] (st : A → S) :
    Fintype (Policy st) := by
  classical
  exact Fintype.ofEquiv {f : S → A // ∀ s : S, st (f s) = s}
    ⟨fun f ↦ ⟨f.1, f.2⟩, fun π ↦ ⟨π.toFun, π.st_eq⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

lemma action_univ_nonempty {S A : Type*} [Nonempty S] [Fintype A] {st : A → S}
    (hst : Function.Surjective st) : (Finset.univ : Finset A).Nonempty := by
  obtain ⟨s⟩ := ‹Nonempty S›; obtain ⟨a, -⟩ := hst s; exact ⟨a, Finset.mem_univ a⟩

lemma state_policy_univ_nonempty {S A : Type*} [Fintype S] [Nonempty S] [Fintype A]
    {st : A → S} (hst : Function.Surjective st) :
    (Finset.univ : Finset (S × Policy st)).Nonempty := by
  have : Nonempty (Policy st) := nonempty_policy_of_surjective hst; exact Finset.univ_nonempty

private lemma toReal_selfLoop_le_one {S A : Type*} (P : A → PMF S) (a : A) (s : S) :
    (P a s).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one (P a) s)

private lemma exists_policy_apply_eq {S A : Type*} {st : A → S} (hst : Function.Surjective st)
    (a : A) : ∃ π : Policy st, π (st a) = a := by
  classical
  obtain ⟨π₀⟩ := nonempty_policy_of_surjective hst
  refine ⟨⟨fun s ↦ if s = st a then a else π₀ s,
    fun s ↦ by split_ifs with hs <;> [exact hs.symm; exact π₀.apply_st s]⟩, ?_⟩
  change (if st a = st a then a else π₀ (st a)) = a; simp

section ActionLevelParams
variable {S A : Type*} [Nonempty S] [Fintype A] (st : A → S) (P : A → PMF S)
  (hst : Function.Surjective st)

/-- RB-S contraction factor $\alpha = \max_a \frac{\gamma - \gamma P(\mathrm{st}(a) \mid a)}{1 -
\gamma P(\mathrm{st}(a) \mid a)}$. -/
noncomputable def rbsAlpha (γ : ℝ) : ℝ := Finset.univ.sup' (action_univ_nonempty hst)
  (fun a : A ↦ (γ - γ * (P a (st a)).toReal) / (1 - γ * (P a (st a)).toReal))
lemma rbsAlpha_def (γ : ℝ) : rbsAlpha st P hst γ = Finset.univ.sup' (action_univ_nonempty hst)
    (fun a : A ↦ (γ - γ * (P a (st a)).toReal) / (1 - γ * (P a (st a)).toReal)) := by rfl

/-- RB-S maximum discounted self-loop probability $\beta = \max_a \gamma P(\mathrm{st}(a)|a)$. -/
noncomputable def rbsBeta (γ : ℝ) : ℝ :=
  Finset.univ.sup' (action_univ_nonempty hst) (fun a : A ↦ γ * (P a (st a)).toReal)
lemma rbsBeta_def (γ : ℝ) : rbsBeta st P hst γ =
    Finset.univ.sup' (action_univ_nonempty hst) (fun a : A ↦ γ * (P a (st a)).toReal) := by rfl

/-- RB-S upper diagonal scale $l = 1 - \gamma \min_a P(\mathrm{st}(a) \mid a)$. -/
noncomputable def rbsL (γ : ℝ) : ℝ :=
  1 - γ * Finset.univ.inf' (action_univ_nonempty hst) (fun a : A ↦ (P a (st a)).toReal)
lemma rbsL_def (γ : ℝ) : rbsL st P hst γ = 1 -
    γ * Finset.univ.inf' (action_univ_nonempty hst) (fun a : A ↦ (P a (st a)).toReal) := by rfl

/-- Nonnegativity of the contraction parameter `rbsAlpha` when `0 ≤ γ < 1`. -/
theorem rbsAlpha_nonneg {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : 0 ≤ rbsAlpha st P hst γ := by
  obtain ⟨a, ha⟩ := action_univ_nonempty hst; rw [rbsAlpha_def]
  have hnum : 0 ≤ γ - γ * (P a (st a)).toReal := by nlinarith [toReal_selfLoop_le_one P a (st a)]
  exact (div_nonneg hnum (one_sub_gamma_mul_toReal_pos hγ₀ hγ₁ P a (st a)).le).trans
    (Finset.le_sup'
      (fun b : A ↦ (γ - γ * (P b (st b)).toReal) / (1 - γ * (P b (st b)).toReal)) ha)

/-- Upper bound `rbsAlpha st P hst γ ≤ γ` when `0 ≤ γ < 1`. -/
theorem rbsAlpha_le_gamma {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : rbsAlpha st P hst γ ≤ γ := by
  rw [rbsAlpha_def]; refine Finset.sup'_le _ _ fun a _ ↦ ?_
  rw [div_le_iff₀ (one_sub_gamma_mul_toReal_pos hγ₀ hγ₁ P a (st a))]
  nlinarith [mul_nonneg hγ₀ (ENNReal.toReal_nonneg : 0 ≤ (P a (st a)).toReal)]

/-- Strict contraction bound `rbsAlpha st P hst γ < 1` when `0 ≤ γ < 1`. -/
theorem rbsAlpha_lt_one {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : rbsAlpha st P hst γ < 1 :=
  (rbsAlpha_le_gamma st P hst hγ₀ hγ₁).trans_lt hγ₁

/-- Nonnegativity of `rbsBeta` for `0 ≤ γ`. -/
theorem rbsBeta_nonneg {γ : ℝ} (hγ₀ : 0 ≤ γ) : 0 ≤ rbsBeta st P hst γ := by
  obtain ⟨a, ha⟩ := action_univ_nonempty hst; rw [rbsBeta_def]
  exact (mul_nonneg hγ₀ ENNReal.toReal_nonneg).trans
    (Finset.le_sup' (fun b : A ↦ γ * (P b (st b)).toReal) ha)

/-- Upper bound `rbsBeta st P hst γ ≤ γ` for `0 ≤ γ`. -/
theorem rbsBeta_le_gamma {γ : ℝ} (hγ₀ : 0 ≤ γ) : rbsBeta st P hst γ ≤ γ := by
  rw [rbsBeta_def]; exact Finset.sup'_le _ _ fun a _ ↦ by
    simpa using mul_le_mul_of_nonneg_left (toReal_selfLoop_le_one P a (st a)) hγ₀

/-- Positivity of `1 - rbsBeta st P hst γ` when `0 ≤ γ < 1`. -/
theorem one_sub_rbsBeta_pos {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    0 < 1 - rbsBeta st P hst γ := by linarith [rbsBeta_le_gamma st P hst hγ₀]

/-- Lower bound `1 - γ ≤ rbsL st P hst γ` for `0 ≤ γ`. -/
theorem one_sub_gamma_le_rbsL {γ : ℝ} (hγ₀ : 0 ≤ γ) : 1 - γ ≤ rbsL st P hst γ := by
  rw [rbsL_def]; obtain ⟨a, ha⟩ := action_univ_nonempty hst
  have hinf := (Finset.inf'_le (fun b : A ↦ (P b (st b)).toReal) ha).trans
    (toReal_selfLoop_le_one P a (st a))
  nlinarith

/-- Positivity of `rbsL st P hst γ` when `0 ≤ γ < 1`. -/
theorem rbsL_pos {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : 0 < rbsL st P hst γ := by
  linarith [one_sub_gamma_le_rbsL st P hst hγ₀]

/-- Upper bound `rbsL st P hst γ ≤ 1` for `0 ≤ γ`. -/
theorem rbsL_le_one {γ : ℝ} (hγ₀ : 0 ≤ γ) : rbsL st P hst γ ≤ 1 := by
  rw [rbsL_def]
  have hinf : 0 ≤ Finset.univ.inf' (action_univ_nonempty hst) (fun b : A ↦ (P b (st b)).toReal) :=
    Finset.le_inf' _ _ fun _ _ ↦ ENNReal.toReal_nonneg
  nlinarith

private lemma one_sub_mul_selfLoop_le_rbsL {γ : ℝ} (hγ₀ : 0 ≤ γ) (a : A) :
    1 - γ * (P a (st a)).toReal ≤ rbsL st P hst γ := by
  rw [rbsL_def]; linarith [mul_le_mul_of_nonneg_left
    (Finset.inf'_le (fun b : A ↦ (P b (st b)).toReal) (Finset.mem_univ a)) hγ₀]

end ActionLevelParams

/-- Matrix norm bound $\|(I - \gamma P)^{-1}\|_\infty \le 1 / (1 - \gamma)$ on stochastic $P$. -/
theorem linfty_opNorm_one_sub_smul_inv_le {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    (open scoped Matrix.Norms.Operator in ‖(1 - γ • P)⁻¹‖) ≤ 1 / (1 - γ) := by
  open scoped Matrix.Norms.Operator in
  rw [Matrix.linfty_opNorm_eq_opNorm]
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg zero_le_one (sub_pos.mpr hγ₁).le)
    fun v ↦ ?_
  change ‖(1 - γ • P)⁻¹ *ᵥ v‖ ≤ 1 / (1 - γ) * ‖v‖; rw [one_div_mul_eq_div]
  exact ProbabilityTheory.norm_one_sub_smul_inv_mulVec_le hP hγ₀ hγ₁ v

section StepIdentities
variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] (st : A → S) (P : A → PMF S)
  (hst : Function.Surjective st)

/-- Matrix representation $\Delta = -D_\pi^{-1} r^\pi$ for $\pi = \mathrm{rbsUpdatePolicy}$. -/
theorem rbsDelta_eq_neg_jacobiDiagInv_mulVec (γ : ℝ) (r : A → ℝ) :
    rbsDelta st P hst γ r =
      -(jacobiDiagInv (policyTransitionMatrix P (rbsUpdatePolicy st P hst γ r)) γ *ᵥ
        policyReward r (rbsUpdatePolicy st P hst γ r)) := by
  ext s; rw [Pi.neg_apply, jacobiDiagInv_mulVec, policyTransitionMatrix_apply, policyReward_apply,
    ← div_eq_inv_mul, rbsUpdatePolicy_apply_eq, neg_neg]

/-- Policy-reward update identity along `rbsUpdatePolicy` after one `rbsStep`. -/
theorem policyReward_rbsStep_rbsUpdatePolicy_eq {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : A → ℝ) :
    let π := rbsUpdatePolicy st P hst γ r;
    policyReward (rbsStep st P hst γ r) π = policyReward r π -
      (1 - γ • policyTransitionMatrix P π) *ᵥ
        (jacobiDiagInv (policyTransitionMatrix P π) γ *ᵥ policyReward r π) := by
  intro π
  have hval : policyVal P (rbsStep st P hst γ r) hγ₀ hγ₁ π = policyVal P r hγ₀ hγ₁ π -
      jacobiDiagInv (policyTransitionMatrix P π) γ *ᵥ policyReward r π := by
    rw [rbsStep_def, policyVal_transformReward, rbsDelta_eq_neg_jacobiDiagInv_mulVec,
      sub_eq_add_neg]
  rw [← one_sub_smul_policyTransitionMatrix_mulVec_policyVal P (rbsStep st P hst γ r) hγ₀ hγ₁ π,
    hval, Matrix.mulVec_sub, one_sub_smul_policyTransitionMatrix_mulVec_policyVal]

/-- Coordinatewise Jacobi splitting inequality $\Delta_{t+1} \le W_{\pi_t} \Delta_t$. -/
theorem rbsDelta_rbsStep_le_jacobiSplitting_mulVec {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : A → ℝ) (s : S) : rbsDelta st P hst γ (rbsStep st P hst γ r) s ≤
      (jacobiSplitting (policyTransitionMatrix P (rbsUpdatePolicy st P hst γ r)) γ *ᵥ
        rbsDelta st P hst γ r) s := by
  let π := rbsUpdatePolicy st P hst γ r
  let Dinv := jacobiDiagInv (policyTransitionMatrix P π) γ
  let M := 1 - γ • policyTransitionMatrix P π
  have hle : rbsDelta st P hst γ (rbsStep st P hst γ r) s ≤
      (-(Dinv *ᵥ policyReward (rbsStep st P hst γ r) π)) s := by
    have hdiv := div_le_neg_rbsDelta st P hst γ (rbsStep st P hst γ r) (π.apply_st s)
    rw [Pi.neg_apply, jacobiDiagInv_mulVec, policyTransitionMatrix_apply, policyReward_apply,
      ← div_eq_inv_mul]; linarith
  have heq : -(Dinv *ᵥ policyReward (rbsStep st P hst γ r) π) =
      jacobiSplitting (policyTransitionMatrix P π) γ *ᵥ rbsDelta st P hst γ r := by
    let u := -(Dinv *ᵥ policyReward r π)
    rw [policyReward_rbsStep_rbsUpdatePolicy_eq st P hst hγ₀ hγ₁ r,
      rbsDelta_eq_neg_jacobiDiagInv_mulVec st P hst γ r, jacobiSplitting_def]
    change -(Dinv *ᵥ (policyReward r π - M *ᵥ (Dinv *ᵥ policyReward r π))) = (1 - Dinv * M) *ᵥ u
    conv_lhs => rw [Matrix.mulVec_sub]
    conv_rhs =>
      rw [show u = -(Dinv *ᵥ policyReward r π) from rfl, Matrix.mulVec_neg, Matrix.sub_mulVec,
        Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  exact hle.trans_eq (congr_fun heq s)

end StepIdentities

section ConvergenceRateBounds
variable {S A : Type*} [Fintype S] [Nonempty S] [Fintype A] (st : A → S) (P : A → PMF S)
  (hst : Function.Surjective st)

private lemma sup'_state_policy_eq (f : A → ℝ) :
    (Finset.univ : Finset (S × Policy st)).sup' (state_policy_univ_nonempty hst)
      (fun sp ↦ f (sp.2 sp.1)) = Finset.univ.sup' (action_univ_nonempty hst) f := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun sp _ ↦ Finset.le_sup' f (Finset.mem_univ (sp.2 sp.1))
  · refine Finset.sup'_le _ _ fun a _ ↦ ?_
    obtain ⟨π, hπ⟩ := exists_policy_apply_eq hst a
    have h := Finset.le_sup' (fun sp : S × Policy st ↦ f (sp.2 sp.1)) (Finset.mem_univ (st a, π))
    dsimp only at h; rwa [hπ] at h

private lemma inf'_state_policy_eq (f : A → ℝ) :
    (Finset.univ : Finset (S × Policy st)).inf' (state_policy_univ_nonempty hst)
      (fun sp ↦ f (sp.2 sp.1)) = Finset.univ.inf' (action_univ_nonempty hst) f := by
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun a _ ↦ ?_
    obtain ⟨π, hπ⟩ := exists_policy_apply_eq hst a
    have h := Finset.inf'_le (fun sp : S × Policy st ↦ f (sp.2 sp.1)) (Finset.mem_univ (st a, π))
    dsimp only at h; rwa [hπ] at h
  · exact Finset.le_inf' _ _ fun sp _ ↦ Finset.inf'_le f (Finset.mem_univ (sp.2 sp.1))

/-- Equivalence of `rbsAlpha` with $\max_{s, \pi} \frac{\gamma - \gamma [P_\pi]_{ss}}{1 - \gamma
[P_\pi]_{ss}}$. -/
theorem rbsAlpha_eq_sup_policy (γ : ℝ) : rbsAlpha st P hst γ =
    (Finset.univ : Finset (S × Policy st)).sup' (state_policy_univ_nonempty hst)
      (fun sp ↦ (γ - γ * policyTransitionMatrix P sp.2 sp.1 sp.1) /
        (1 - γ * policyTransitionMatrix P sp.2 sp.1 sp.1)) := by
  rw [rbsAlpha_def, ← sup'_state_policy_eq st hst]
  exact Finset.sup'_congr _ rfl fun sp _ ↦ by simp [policyTransitionMatrix_apply, sp.2.apply_st]

/-- Equivalence of `rbsBeta` with $\max_{s, \pi} \gamma [P_\pi]_{ss}$. -/
theorem rbsBeta_eq_sup_policy (γ : ℝ) : rbsBeta st P hst γ =
    (Finset.univ : Finset (S × Policy st)).sup' (state_policy_univ_nonempty hst)
      (fun sp ↦ γ * policyTransitionMatrix P sp.2 sp.1 sp.1) := by
  rw [rbsBeta_def, ← sup'_state_policy_eq st hst]
  exact Finset.sup'_congr _ rfl fun sp _ ↦ by simp [policyTransitionMatrix_apply, sp.2.apply_st]

/-- Equivalence of `rbsL` with $1 - \gamma \min_{s, \pi} [P_\pi]_{ss}$. -/
theorem rbsL_eq_sub_inf_policy (γ : ℝ) : rbsL st P hst γ =
    1 - γ * (Finset.univ : Finset (S × Policy st)).inf' (state_policy_univ_nonempty hst)
      (fun sp ↦ policyTransitionMatrix P sp.2 sp.1 sp.1) := by
  rw [rbsL_def, ← inf'_state_policy_eq st hst]; congr 2
  exact Finset.inf'_congr _ rfl fun sp _ ↦ by simp [policyTransitionMatrix_apply, sp.2.apply_st]

/-- Suboptimality bound schedule $\epsilon_t = \alpha^t \frac{l}{(1 - \beta)(1 - \gamma)}
r_{\max}$. -/
noncomputable def rbsEps (γ : ℝ) (r₀ : A → ℝ) (t : ℕ) : ℝ :=
  (rbsAlpha st P hst γ) ^ t *
    (rbsL st P hst γ / ((1 - rbsBeta st P hst γ) * (1 - γ))) * rMax st hst r₀
lemma rbsEps_def (γ : ℝ) (r₀ : A → ℝ) : rbsEps st P hst γ r₀ = fun t ↦ (rbsAlpha st P hst γ) ^ t *
    (rbsL st P hst γ / ((1 - rbsBeta st P hst γ) * (1 - γ))) * rMax st hst r₀ := by rfl
@[simp, grind =] lemma rbsEps_apply (γ : ℝ) (r₀ : A → ℝ) (t : ℕ) : rbsEps st P hst γ r₀ t =
    (rbsAlpha st P hst γ) ^ t *
      (rbsL st P hst γ / ((1 - rbsBeta st P hst γ) * (1 - γ))) * rMax st hst r₀ := by rfl

/-- Exponential contraction `‖Δ_t‖ ≤ α^t * ‖Δ_0‖` along `rbsSeq` for nonpositive `r₀`. -/
theorem norm_rbsDelta_rbsSeq_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r₀ : A → ℝ}
    (hr₀ : ∀ a : A, r₀ a ≤ 0) (t : ℕ) :
    ‖rbsDelta st P hst γ (rbsSeq st P hst γ r₀ t)‖ ≤
      (rbsAlpha st P hst γ) ^ t * ‖rbsDelta st P hst γ r₀‖ := by
  classical
  have hstep : ∀ {r : A → ℝ}, (∀ a, r a ≤ 0) →
      ‖rbsDelta st P hst γ (rbsStep st P hst γ r)‖ ≤
        rbsAlpha st P hst γ * ‖rbsDelta st P hst γ r‖ := fun {r} hr ↦ by
    refine (pi_norm_le_iff_of_nonneg
      (mul_nonneg (rbsAlpha_nonneg st P hst hγ₀ hγ₁) (norm_nonneg _))).mpr fun s ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg
      (rbsDelta_nonneg st P hst hγ₀ hγ₁ (rbsStep_nonpos st P hst hγ₀ hγ₁ hr) s)]
    let π := rbsUpdatePolicy st P hst γ r
    have hW : (open scoped Matrix.Norms.Operator in
        ‖jacobiSplitting (policyTransitionMatrix P π) γ‖) ≤ rbsAlpha st P hst γ := by
      rw [linfty_opNorm_jacobiSplitting (isStochasticMatrix_policyTransitionMatrix P π) hγ₀ hγ₁]
      refine Finset.sup'_le _ _ fun i _ ↦ ?_; rw [rbsAlpha_def, policyTransitionMatrix_apply]
      have h := Finset.le_sup' (fun b : A ↦
        (γ - γ * (P b (st b)).toReal) / (1 - γ * (P b (st b)).toReal)) (Finset.mem_univ (π i))
      rwa [π.apply_st i] at h
    have hpi := norm_le_pi_norm
      (jacobiSplitting (policyTransitionMatrix P π) γ *ᵥ rbsDelta st P hst γ r) s
    rw [Real.norm_eq_abs] at hpi
    open scoped Matrix.Norms.Operator in
    exact ((((rbsDelta_rbsStep_le_jacobiSplitting_mulVec st P hst hγ₀ hγ₁ r s).trans
      (le_abs_self _)).trans hpi).trans (Matrix.linfty_opNorm_mulVec _ _)).trans
      (mul_le_mul_of_nonneg_right hW (norm_nonneg _))
  induction t with
  | zero => simp
  | succ t ih =>
    rw [rbsSeq_succ, pow_succ', mul_assoc]
    exact (hstep (rbsSeq_nonpos st P hst hγ₀ hγ₁ hr₀ t)).trans
      (mul_le_mul_of_nonneg_left ih (rbsAlpha_nonneg st P hst hγ₀ hγ₁))

/-- Initial update bound `‖Δ_0‖ ≤ rMax / (1 - rbsBeta)` for nonpositive rewards `r₀`. -/
theorem norm_rbsDelta_le_rMax_div {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r₀ : A → ℝ}
    (hr₀ : ∀ a : A, r₀ a ≤ 0) :
    ‖rbsDelta st P hst γ r₀‖ ≤ rMax st hst r₀ / (1 - rbsBeta st P hst γ) := by
  have h1β := one_sub_rbsBeta_pos st P hst hγ₀ hγ₁; have hrmax := rMax_nonneg_of_nonpos hst hr₀
  refine (pi_norm_le_iff_of_nonneg (div_nonneg hrmax h1β.le)).mpr fun s ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (rbsDelta_nonneg st P hst hγ₀ hγ₁ hr₀ s)]
  obtain ⟨a, hsa, ha_eq⟩ := exists_action_stateMaxReward_eq hst r₀ s
  have hle1 : rbsDelta st P hst γ r₀ s ≤ (-r₀ a) / (1 - γ * (P a s).toReal) := by
    rw [neg_div]; linarith [div_le_neg_rbsDelta st P hst γ r₀ hsa]
  have hnum : -r₀ a ≤ rMax st hst r₀ := by
    have hge := neg_rMax_le_stateMaxReward hst r₀ s; rw [← ha_eq] at hge; linarith
  have hden : 1 - rbsBeta st P hst γ ≤ 1 - γ * (P a s).toReal := by
    rw [rbsBeta_def]
    have hβ := Finset.le_sup' (fun b : A ↦ γ * (P b (st b)).toReal) (Finset.mem_univ a)
    rw [hsa] at hβ; linarith
  exact (hle1.trans (div_le_div_of_nonneg_right hnum
    (one_sub_gamma_mul_toReal_pos hγ₀ hγ₁ P a s).le)).trans
    (div_le_div_of_nonneg_left hrmax h1β hden)

private lemma mul_norm_rbsDelta_div_le_rbsEps {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r₀ : A → ℝ}
    (hr₀ : ∀ a : A, r₀ a ≤ 0) (t : ℕ) :
    rbsL st P hst γ * ‖rbsDelta st P hst γ (rbsSeq st P hst γ r₀ t)‖ / (1 - γ) ≤
      rbsEps st P hst γ r₀ t := by
  have hdt := norm_rbsDelta_rbsSeq_le st P hst hγ₀ hγ₁ hr₀ t
  have hd0 := norm_rbsDelta_le_rMax_div st P hst hγ₀ hγ₁ hr₀
  have h1γ := sub_pos.mpr hγ₁; have h1β := one_sub_rbsBeta_pos st P hst hγ₀ hγ₁
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hdt.trans (mul_le_mul_of_nonneg_left hd0 (pow_nonneg (rbsAlpha_nonneg st P hst hγ₀ hγ₁) t)))
    (rbsL_pos st P hst hγ₀ hγ₁).le) h1γ.le).trans_eq ?_
  rw [rbsEps_apply]; field_simp [h1γ.ne', h1β.ne']

/-- Policy value infinity-norm bound $\|V_t^{\pi_t}\|_\infty \le \epsilon_t$ along `rbsSeq`. -/
theorem norm_policyVal_rbsUpdatePolicy_rbsSeq_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {r₀ : A → ℝ} (hr₀ : ∀ a : A, r₀ a ≤ 0) (t : ℕ) :
    ‖policyVal P (rbsSeq st P hst γ r₀ t) hγ₀ hγ₁
      (rbsUpdatePolicy st P hst γ (rbsSeq st P hst γ r₀ t))‖ ≤ rbsEps st P hst γ r₀ t := by
  classical
  let rt := rbsSeq st P hst γ r₀ t; let πt := rbsUpdatePolicy st P hst γ rt
  have hrew : policyReward rt πt =
      -(jacobiDiag (policyTransitionMatrix P πt) γ *ᵥ rbsDelta st P hst γ rt) := by
    ext s; rw [policyReward_apply, Pi.neg_apply, jacobiDiag_mulVec, policyTransitionMatrix_apply,
      rbsUpdatePolicy_reward_eq st P hst hγ₀ hγ₁ rt s]; ring
  have hval : policyVal P rt hγ₀ hγ₁ πt = -(((1 - γ • policyTransitionMatrix P πt)⁻¹ *
      jacobiDiag (policyTransitionMatrix P πt) γ) *ᵥ rbsDelta st P hst γ rt) := by
    rw [policyVal_eq_inv_mulVec P rt hγ₀ hγ₁ πt, hrew, Matrix.mulVec_neg, Matrix.mulVec_mulVec]
  have hD : (open scoped Matrix.Norms.Operator in
      ‖jacobiDiag (policyTransitionMatrix P πt) γ‖) ≤ rbsL st P hst γ := by
    open scoped Matrix.Norms.Operator in
    rw [jacobiDiag_def, Matrix.linfty_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (rbsL_pos st P hst hγ₀ hγ₁).le).mpr fun s ↦ ?_
    rw [policyTransitionMatrix_apply, Real.norm_eq_abs,
      abs_of_pos (one_sub_gamma_mul_toReal_pos hγ₀ hγ₁ P (πt s) s)]
    have hle := one_sub_mul_selfLoop_le_rbsL st P hst hγ₀ (πt s); rwa [πt.apply_st s] at hle
  change ‖policyVal P rt hγ₀ hγ₁ πt‖ ≤ rbsEps st P hst γ r₀ t; rw [hval, norm_neg]
  open scoped Matrix.Norms.Operator in
  have hprod : ‖(1 - γ • policyTransitionMatrix P πt)⁻¹ *
      jacobiDiag (policyTransitionMatrix P πt) γ‖ ≤ rbsL st P hst γ / (1 - γ) :=
    ((Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul
      (linfty_opNorm_one_sub_smul_inv_le (isStochasticMatrix_policyTransitionMatrix P πt) hγ₀ hγ₁)
      hD (norm_nonneg _) (div_nonneg zero_le_one (sub_pos.mpr hγ₁).le))).trans_eq
      (one_div_mul_eq_div _ _)
  exact (((Matrix.linfty_opNorm_mulVec _ _).trans
    (mul_le_mul_of_nonneg_right hprod (norm_nonneg _))).trans_eq (div_mul_eq_mul_div _ _ _)).trans
    (mul_norm_rbsDelta_div_le_rbsEps st P hst hγ₀ hγ₁ hr₀ t)

/-- Non-strict $\epsilon_t$-optimality of `rbsUpdatePolicy` after `t` RB-S iterations. -/
theorem isEpsOptimalLe_rbsUpdatePolicy {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r₀ : A → ℝ}
    (hr₀ : ∀ a : A, r₀ a ≤ 0) (t : ℕ) :
    IsEpsOptimalLe P r₀ hst hγ₀ hγ₁ (rbsEps st P hst γ r₀ t)
      (rbsUpdatePolicy st P hst γ (rbsSeq st P hst γ r₀ t)) := by
  rw [← isEpsOptimalLe_rbsSeq_iff st P hst hγ₀ hγ₁ r₀ t, isEpsOptimalLe_iff]; intro s
  let rt := rbsSeq st P hst γ r₀ t; let πt := rbsUpdatePolicy st P hst γ rt
  obtain ⟨πopt, -, hopt⟩ := exists_optimal_policy P rt hst hγ₀ hγ₁
  have hopt_le : optVal st P rt hst hγ₀ hγ₁ s ≤ 0 :=
    hopt ▸ policyVal_nonpos_of_nonpos P rt hγ₀ hγ₁ πopt (rbsSeq_nonpos st P hst hγ₀ hγ₁ hr₀ t) s
  have hpt := (norm_le_pi_norm (policyVal P rt hγ₀ hγ₁ πt) s).trans
    (norm_policyVal_rbsUpdatePolicy_rbsSeq_le st P hst hγ₀ hγ₁ hr₀ t)
  rw [Real.norm_eq_abs] at hpt
  change optVal st P rt hst hγ₀ hγ₁ s - policyVal P rt hγ₀ hγ₁ πt s ≤ rbsEps st P hst γ r₀ t
  linarith [neg_le_abs (policyVal P rt hγ₀ hγ₁ πt s)]

/-- Non-strict $\epsilon_t$-optimality of `rbsGreedyPolicy` after `t` RB-S iterations. -/
theorem isEpsOptimalLe_rbsGreedyPolicy {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r₀ : A → ℝ}
    (hr₀ : ∀ a : A, r₀ a ≤ 0) (t : ℕ) :
    IsEpsOptimalLe P r₀ hst hγ₀ hγ₁ (rbsEps st P hst γ r₀ t)
      (rbsGreedyPolicy st P hst γ r₀ t) := by
  rw [← isEpsOptimalLe_rbsSeq_iff st P hst hγ₀ hγ₁ r₀ t]
  let rt := rbsSeq st P hst γ r₀ t; let πt := rbsUpdatePolicy st P hst γ rt
  have hrt := rbsSeq_nonpos st P hst hγ₀ hγ₁ hr₀ t
  have hge : ∀ s : S,
      -(rbsL st P hst γ * ‖rbsDelta st P hst γ rt‖) ≤ stateMaxReward st hst rt s := fun s ↦ by
    have hmax := le_stateMaxReward hst rt (πt s)
    rw [πt.apply_st s, rbsUpdatePolicy_reward_eq st P hst hγ₀ hγ₁ rt s] at hmax
    have hl_le : 1 - γ * (P (πt s) s).toReal ≤ rbsL st P hst γ := by
      have h := one_sub_mul_selfLoop_le_rbsL st P hst hγ₀ (πt s); rwa [πt.apply_st s] at h
    have hd0 := rbsDelta_nonneg st P hst hγ₀ hγ₁ hrt s
    have hd_le : rbsDelta st P hst γ rt s ≤ ‖rbsDelta st P hst γ rt‖ := by
      have h := norm_le_pi_norm (rbsDelta st P hst γ rt) s
      rwa [Real.norm_eq_abs, abs_of_nonneg hd0] at h
    linarith [mul_le_mul hl_le hd_le hd0 (rbsL_pos st P hst hγ₀ hγ₁).le]
  have hmid := isEpsOptimalLe_of_ge_of_nonpos hst P hγ₀ hγ₁ hrt hge
    (rbsGreedyPolicy st P hst γ r₀ t) (rbsGreedyPolicy_reward_eq st P hst γ r₀ t)
  rw [neg_neg, isEpsOptimalLe_iff] at hmid; rw [isEpsOptimalLe_iff]
  exact fun s ↦ (hmid s).trans (mul_norm_rbsDelta_div_le_rbsEps st P hst hγ₀ hγ₁ hr₀ t)

/-- Strict $\epsilon$-optimality of `rbsUpdatePolicy` whenever `rbsEps st P hst γ r₀ t < ε`. -/
theorem isEpsOptimalPolicy_rbsUpdatePolicy_of_lt {γ ε : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {r₀ : A → ℝ} (hr₀ : ∀ a : A, r₀ a ≤ 0) {t : ℕ} (hε : rbsEps st P hst γ r₀ t < ε) :
    IsEpsOptimalPolicy P r₀ hst hγ₀ hγ₁ ε
      (rbsUpdatePolicy st P hst γ (rbsSeq st P hst γ r₀ t)) := by
  have hle := isEpsOptimalLe_rbsUpdatePolicy st P hst hγ₀ hγ₁ hr₀ t
  rw [isEpsOptimalLe_iff] at hle; rw [isEpsOptimalPolicy_iff]; exact fun s ↦ (hle s).trans_lt hε

/-- Strict $\epsilon$-optimality of `rbsGreedyPolicy` whenever `rbsEps st P hst γ r₀ t < ε`. -/
theorem isEpsOptimalPolicy_rbsGreedyPolicy_of_lt {γ ε : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {r₀ : A → ℝ} (hr₀ : ∀ a : A, r₀ a ≤ 0) {t : ℕ} (hε : rbsEps st P hst γ r₀ t < ε) :
    IsEpsOptimalPolicy P r₀ hst hγ₀ hγ₁ ε (rbsGreedyPolicy st P hst γ r₀ t) := by
  have hle := isEpsOptimalLe_rbsGreedyPolicy st P hst hγ₀ hγ₁ hr₀ t
  rw [isEpsOptimalLe_iff] at hle; rw [isEpsOptimalPolicy_iff]; exact fun s ↦ (hle s).trans_lt hε

/-- Non-strict $\epsilon_t$-optimality of RB-S after initial shift `shiftRewardsMax r`. -/
theorem isEpsOptimalLe_rbsGreedyPolicy_shiftRewardsMax [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (r : A → ℝ) (t : ℕ) :
    IsEpsOptimalLe P r hst hγ₀ hγ₁ (rbsEps st P hst γ (shiftRewardsMax r) t)
      (rbsGreedyPolicy st P hst γ (shiftRewardsMax r) t) := by
  have h := isEpsOptimalLe_rbsGreedyPolicy st P hst hγ₀ hγ₁ (shiftRewardsMax_nonpos r) t
  rw [shiftRewardsMax_def, isEpsOptimalLe_shiftRewards_iff] at h; rwa [← shiftRewardsMax_def] at h

end ConvergenceRateBounds

/-! ### 3. Optimal-Value Contraction and Advantage-Reward Convergence -/

section AdvantageRewardConvergence

private lemma le_sum_toReal_mul {S : Type*} [Fintype S] (p : PMF S) {v : S → ℝ} {c : ℝ}
    (hv : ∀ s : S, c ≤ v s) : c ≤ ∑ s : S, (p s).toReal * v s := by
  have hc : c = ∑ s : S, (p s).toReal * c := by
    rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  exact hc.trans_le (Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hv s)
    ENNReal.toReal_nonneg)

private lemma abs_sub_mul_sum_le_of_bounds {S : Type*} [Fintype S] (p : PMF S) {γ B : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hB : 0 ≤ B) {d : S → ℝ}
    (hd : ∀ s : S, -B ≤ d s ∧ d s ≤ 0) (s₀ : S) :
    |d s₀ - γ * ∑ s' : S, (p s').toReal * d s'| ≤ B := by
  have hhi : γ * ∑ s' : S, (p s').toReal * d s' ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hγ₀ (Finset.sum_nonpos fun s' _ ↦
      mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg (hd s').2)
  have hlo : -B ≤ γ * ∑ s' : S, (p s').toReal * d s' := (by nlinarith : -B ≤ γ * (-B)).trans
    (mul_le_mul_of_nonneg_left (le_sum_toReal_mul p fun s' ↦ (hd s').1) hγ₀)
  rw [abs_le]; exact ⟨by linarith [(hd s₀).1], by linarith [(hd s₀).2]⟩

private lemma rMax_mul_pow_div_nonneg {S A : Type*} [Fintype S] [Nonempty S] [Fintype A]
    {st : A → S} (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r₀ : A → ℝ}
    (hr₀ : ∀ a : A, r₀ a ≤ 0) (t : ℕ) : 0 ≤ rMax st hst r₀ * (γ ^ t / (1 - γ)) :=
  mul_nonneg (rMax_nonneg_of_nonpos hst hr₀) (div_nonneg (pow_nonneg hγ₀ t) (sub_pos.mpr hγ₁).le)

/-- For nonpositive rewards and `0 ≤ γ < 1`, `-stateMaxReward st hst r s ≤ rbsDelta ... r s`. -/
theorem neg_stateMaxReward_le_rbsDelta {S A : Type*} [Fintype A] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r : A → ℝ}
    (hr : ∀ a : A, r a ≤ 0) (s : S) : -stateMaxReward st hst r s ≤ rbsDelta st P hst γ r s := by
  let a := rbsUpdatePolicy st P hst γ r s
  have hmax : -stateMaxReward st hst r s ≤ -r a := by
    have h := le_stateMaxReward hst r a; rw [(rbsUpdatePolicy st P hst γ r).apply_st s] at h
    linarith
  have hrew := rbsUpdatePolicy_reward_eq st P hst hγ₀ hγ₁ r s
  have hle_delta : -r a ≤ rbsDelta st P hst γ r s := by
    change -r (rbsUpdatePolicy st P hst γ r s) ≤ rbsDelta st P hst γ r s; rw [hrew]
    nlinarith [rbsDelta_nonneg st P hst hγ₀ hγ₁ hr s, mul_nonneg hγ₀
      (ENNReal.toReal_nonneg : 0 ≤ (P a s).toReal)]
  exact hmax.trans hle_delta

section GeneralStateSpace
variable {S A : Type*} [Fintype S] [Fintype A] (st : A → S) (P : A → PMF S)
  (hst : Function.Surjective st)

/-- Optimal values `optVal` at every RB-S iterate `rbsSeq` are nonpositive for `r₀ ≤ 0`. -/
theorem optVal_rbsSeq_nonpos {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r₀ : A → ℝ}
    (hr₀ : ∀ a : A, r₀ a ≤ 0) (t : ℕ) (s : S) :
    optVal st P (rbsSeq st P hst γ r₀ t) hst hγ₀ hγ₁ s ≤ 0 := by
  obtain ⟨πopt, -, hopt⟩ := exists_optimal_policy P (rbsSeq st P hst γ r₀ t) hst hγ₀ hγ₁
  exact hopt ▸ policyVal_nonpos_of_nonpos P _ hγ₀ hγ₁ πopt
    (rbsSeq_nonpos st P hst hγ₀ hγ₁ hr₀ t) s

/-- Exact residual decomposition $r_t^a - \mathrm{adv}(a, \pi^*) = d_t(\mathrm{st}(a)) -
\gamma \sum_{s'} P(s' \mid a)\,d_t(s')$ for $d_t = V_t^*$ and any optimal policy $\pi^*$. -/
theorem rbsSeq_sub_advantage_eq {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r₀ : A → ℝ)
    {πopt : Policy st} (hπ : IsOptimalPolicy P r₀ hγ₀ hγ₁ πopt) (t : ℕ) (a : A) :
    rbsSeq st P hst γ r₀ t a - advantage P r₀ st hγ₀ hγ₁ a πopt =
      optVal st P (rbsSeq st P hst γ r₀ t) hst hγ₀ hγ₁ (st a) -
        γ * ∑ s' : S, (P a s').toReal * optVal st P (rbsSeq st P hst γ r₀ t) hst hγ₀ hγ₁ s' := by
  have hval := (policyVal_eq_optVal_iff_isOptimalPolicy P r₀ hst hγ₀ hγ₁ πopt).mpr hπ
  rw [optVal_rbsSeq]
  conv_lhs => rw [rbsSeq_eq_transformReward_rbsCumDelta, transformReward_apply]
  rw [advantage_def, hval, advantageVal_def]
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring

end GeneralStateSpace

section NonemptyStateSpace
variable {S A : Type*} [Fintype S] [Nonempty S] [Fintype A] (st : A → S) (P : A → PMF S)
  (hst : Function.Surjective st)

/-- Geometric lower bound `-rMax * (γ ^ t / (1 - γ)) ≤ optVal (rbsSeq ... t) s`. -/
theorem neg_rMax_mul_pow_div_le_optVal_rbsSeq {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r₀ : A → ℝ}
    (hr₀ : ∀ a : A, r₀ a ≤ 0) (t : ℕ) (s : S) :
    -(rMax st hst r₀ * (γ ^ t / (1 - γ))) ≤
      optVal st P (rbsSeq st P hst γ r₀ t) hst hγ₀ hγ₁ s := by
  induction t generalizing s with
  | zero =>
    rw [rbsSeq_zero, pow_zero]; let πg := rbsGreedyPolicy st P hst γ r₀ 0
    have hge : ∀ s' : S, -rMax st hst r₀ ≤ r₀ (πg s') := fun s' ↦ by
      have hrew := rbsGreedyPolicy_reward_eq st P hst γ r₀ 0 s'; rw [rbsSeq_zero] at hrew
      exact (neg_rMax_le_stateMaxReward hst r₀ s').trans_eq hrew.symm
    have hval := (div_one_sub_le_policyVal_of_ge P r₀ hγ₀ hγ₁ πg hge s).trans
      (policyVal_le_optVal P r₀ hst hγ₀ hγ₁ πg s)
    linarith [show (-rMax st hst r₀) / (1 - γ) = -(rMax st hst r₀ * (1 / (1 - γ))) by ring]
  | succ t ih =>
    let rt := rbsSeq st P hst γ r₀ t
    obtain ⟨a, hsa, ha_eq⟩ := exists_action_stateMaxReward_eq hst rt s
    have hbell := bellmanActionVal_le_optBellmanOp st P rt hst γ (optVal st P rt hst hγ₀ hγ₁) a
    rw [hsa, optBellmanOp_optVal, bellmanActionVal_def, ha_eq] at hbell
    have hstep : γ * ∑ s' : S, (P a s').toReal * optVal st P rt hst hγ₀ hγ₁ s' ≤
        optVal st P (rbsStep st P hst γ rt) hst hγ₀ hγ₁ s := by
      rw [rbsStep_def, optVal_transformReward, Pi.add_apply]
      linarith [neg_stateMaxReward_le_rbsDelta st P hst hγ₀ hγ₁
        (rbsSeq_nonpos st P hst hγ₀ hγ₁ hr₀ t) s]
    rw [rbsSeq_succ]
    have hpow : γ * -(rMax st hst r₀ * (γ ^ t / (1 - γ))) =
        -(rMax st hst r₀ * (γ ^ (t + 1) / (1 - γ))) := by rw [pow_succ']; ring
    linarith [mul_le_mul_of_nonneg_left (le_sum_toReal_mul (P a) ih) hγ₀]

/-- Infinity-norm contraction $\|V_0^* + \sum_{k=0}^{t-1} \Delta_k\|_\infty \le r_{\max}
\frac{\gamma^t}{1 - \gamma}$. -/
theorem norm_optVal_add_rbsCumDelta_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r₀ : A → ℝ}
    (hr₀ : ∀ a : A, r₀ a ≤ 0) (t : ℕ) :
    ‖optVal st P r₀ hst hγ₀ hγ₁ + rbsCumDelta st P hst γ r₀ t‖ ≤
      rMax st hst r₀ * (γ ^ t / (1 - γ)) := by
  rw [← optVal_rbsSeq st P hst hγ₀ hγ₁ r₀ t]
  have hB := rMax_mul_pow_div_nonneg hst hγ₀ hγ₁ hr₀ t
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun s ↦ ?_
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨neg_rMax_mul_pow_div_le_optVal_rbsSeq st P hst hγ₀ hγ₁ hr₀ t s,
    (optVal_rbsSeq_nonpos st P hst hγ₀ hγ₁ hr₀ t s).trans hB⟩

/-- Sharp single-factor advantage-reward convergence bound
$|r_t^a - \mathrm{adv}(a, \pi^*)| \le r_{\max} \frac{\gamma^t}{1 - \gamma}$. -/
theorem abs_rbsSeq_sub_advantage_le_sharp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r₀ : A → ℝ}
    (hr₀ : ∀ a : A, r₀ a ≤ 0) {πopt : Policy st} (hπ : IsOptimalPolicy P r₀ hγ₀ hγ₁ πopt)
    (t : ℕ) (a : A) :
    |rbsSeq st P hst γ r₀ t a - advantage P r₀ st hγ₀ hγ₁ a πopt| ≤
      rMax st hst r₀ * (γ ^ t / (1 - γ)) := by
  rw [rbsSeq_sub_advantage_eq st P hst hγ₀ hγ₁ r₀ hπ t a]
  exact abs_sub_mul_sum_le_of_bounds (P a) hγ₀ hγ₁ (rMax_mul_pow_div_nonneg hst hγ₀ hγ₁ hr₀ t)
    (fun s ↦ ⟨neg_rMax_mul_pow_div_le_optVal_rbsSeq st P hst hγ₀ hγ₁ hr₀ t s,
      optVal_rbsSeq_nonpos st P hst hγ₀ hγ₁ hr₀ t s⟩) (st a)

/-- Advantage-reward convergence bound $|r_t^a - \mathrm{adv}(a, \pi^*)| \le 2 r_{\max}
\frac{\gamma^t}{1 - \gamma}$ for all $a \in A$. -/
theorem abs_rbsSeq_sub_advantage_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r₀ : A → ℝ}
    (hr₀ : ∀ a : A, r₀ a ≤ 0) {πopt : Policy st} (hπ : IsOptimalPolicy P r₀ hγ₀ hγ₁ πopt)
    (t : ℕ) (a : A) :
    |rbsSeq st P hst γ r₀ t a - advantage P r₀ st hγ₀ hγ₁ a πopt| ≤
      2 * rMax st hst r₀ * (γ ^ t / (1 - γ)) := by
  linarith [abs_rbsSeq_sub_advantage_le_sharp st P hst hγ₀ hγ₁ hr₀ hπ t a,
    rMax_mul_pow_div_nonneg hst hγ₀ hγ₁ hr₀ t]

end NonemptyStateSpace

end AdvantageRewardConvergence

/-! ### 4. Safe Reward Balancing with Static and Dynamic Action Filtering -/

section ActionFiltering

/-- Action filtering threshold $-2 r_{\max} \frac{\gamma^t}{1 - \gamma}$ at iteration $t$. -/
noncomputable def actionFilterThreshold (rMaxVal γ : ℝ) (t : ℕ) : ℝ :=
  -2 * rMaxVal * (γ ^ t / (1 - γ))
lemma actionFilterThreshold_def :
    actionFilterThreshold = fun rMaxVal γ t ↦ -2 * rMaxVal * (γ ^ t / (1 - γ)) := by rfl
@[simp, grind =] lemma actionFilterThreshold_apply (rMaxVal γ : ℝ) (t : ℕ) :
    actionFilterThreshold rMaxVal γ t = -2 * rMaxVal * (γ ^ t / (1 - γ)) := by rfl

private lemma lt_threshold_of_abs_sub_le {x adv rMaxVal γ : ℝ} {t : ℕ} (hγ₁ : γ < 1)
    (habs : |x - adv| ≤ 2 * rMaxVal * (γ ^ t / (1 - γ)))
    (ht : 4 * rMaxVal * γ ^ t < (1 - γ) * (-adv)) :
    |x - adv| ≤ (-adv) / 2 ∧ x < -((-adv) / 2) ∧ x < actionFilterThreshold rMaxVal γ t := by
  have hdiv : 4 * rMaxVal * γ ^ t / (1 - γ) < -adv :=
    (div_lt_iff₀ (sub_pos.mpr hγ₁)).mpr (by linarith)
  have hB_lt : 2 * rMaxVal * (γ ^ t / (1 - γ)) < (-adv) / 2 := by
    have heq : 2 * rMaxVal * (γ ^ t / (1 - γ)) = (4 * rMaxVal * γ ^ t / (1 - γ)) / 2 := by ring
    linarith
  have hhi := (abs_le.mp habs).2; rw [actionFilterThreshold_apply]
  exact ⟨(habs.trans_lt hB_lt).le, by linarith, by linarith⟩

/-- Uniqueness of an optimal policy `πopt` is equivalent to every non-selected action having
strictly negative advantage with respect to `πopt`. -/
theorem forall_optimalPolicy_eq_iff_advantage_lt_zero {S A : Type*} [Fintype S] {st : A → S}
    (P : A → PMF S) (r : A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {πopt : Policy st}
    (hπ : IsOptimalPolicy P r hγ₀ hγ₁ πopt) :
    (∀ π : Policy st, IsOptimalPolicy P r hγ₀ hγ₁ π → π = πopt) ↔
      ∀ a : A, πopt (st a) ≠ a → advantage P r st hγ₀ hγ₁ a πopt < 0 := by
  refine ⟨fun huniq a hne ↦ ?_, fun hneg π hπ' ↦ ?_⟩
  · refine lt_of_le_of_ne ((isOptimalPolicy_iff_forall_advantage_nonpos P r hγ₀ hγ₁ πopt).mp hπ a)
      fun hadv0 ↦ hne ?_
    classical
    let π' : Policy st := ⟨fun s ↦ if s = st a then a else πopt s,
      fun s ↦ by split_ifs with hs <;> [exact hs.symm; exact πopt.apply_st s]⟩
    have hbell : policyBellman P r γ π' (policyVal P r hγ₀ hγ₁ πopt) =
        policyVal P r hγ₀ hγ₁ πopt := by
      ext s; rw [policyBellman_apply]
      by_cases hs : s = st a
      · subst hs; have hpa : π' (st a) = a := by simp [π']
        rw [hpa]; rw [advantage_def, advantageVal_def] at hadv0; linarith
      · have hpa : π' s = πopt s := by simp [π', hs]
        rw [hpa, ← policyVal_eq_bellman P r hγ₀ hγ₁ πopt s]
    have hval_eq := (policyVal_unique P r hγ₀ hγ₁ π' hbell).symm
    have hπ'_opt : IsOptimalPolicy P r hγ₀ hγ₁ π' := by
      rw [isOptimalPolicy_iff] at hπ ⊢; intro π'' s; rw [hval_eq]; exact hπ π'' s
    simpa [π'] using (congr_arg (fun p : Policy st ↦ p (st a)) (huniq π' hπ'_opt)).symm
  · ext s
    have hval_eq : policyVal P r hγ₀ hγ₁ π = policyVal P r hγ₀ hγ₁ πopt :=
      le_antisymm (fun s' ↦ (isOptimalPolicy_iff _ _ _ _ _).mp hπ π s')
        (fun s' ↦ (isOptimalPolicy_iff _ _ _ _ _).mp hπ' πopt s')
    have hadv0 : advantage P r st hγ₀ hγ₁ (π s) πopt = 0 := by
      rw [advantage_def, ← hval_eq, ← advantage_def, advantage_apply_self]
    by_contra hne; exact (hneg (π s) (by rw [π.apply_st s]; exact Ne.symm hne)).ne hadv0

/-- Minimum suboptimality gap $h^{\max} = -\max_{a : \pi^*(\mathrm{st}(a)) \ne a}
\mathrm{adv}(a, \pi^*)$ across actions outside `πopt` (`0` if all actions belong to `πopt`). -/
noncomputable def minSuboptGap {S A : Type*} [Fintype S] [Fintype A] (st : A → S) (P : A → PMF S)
    (r : A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (πopt : Policy st) : ℝ := by
  classical
  exact if h : (Finset.univ.filter (fun a : A ↦ πopt (st a) ≠ a)).Nonempty then
    (Finset.univ.filter (fun a : A ↦ πopt (st a) ≠ a)).inf' h
      (fun a ↦ -advantage P r st hγ₀ hγ₁ a πopt) else 0

lemma minSuboptGap_def {S A : Type*} [Fintype S] [Fintype A] (st : A → S) (P : A → PMF S)
    (r : A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (πopt : Policy st) :
    minSuboptGap st P r hγ₀ hγ₁ πopt = by
      classical
      exact if h : (Finset.univ.filter (fun a : A ↦ πopt (st a) ≠ a)).Nonempty then
        (Finset.univ.filter (fun a : A ↦ πopt (st a) ≠ a)).inf' h
          (fun a ↦ -advantage P r st hγ₀ hγ₁ a πopt)
      else 0 := by rfl

/-- Representation of `minSuboptGap` as the negative supremum of suboptimal advantages. -/
theorem minSuboptGap_eq_neg_sup {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A]
    (st : A → S) (P : A → PMF S) (r : A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (πopt : Policy st) (hne : (Finset.univ.filter (fun a : A ↦ πopt (st a) ≠ a)).Nonempty) :
    minSuboptGap st P r hγ₀ hγ₁ πopt =
      -((Finset.univ.filter (fun a : A ↦ πopt (st a) ≠ a)).sup' hne
        (fun a ↦ advantage P r st hγ₀ hγ₁ a πopt)) := by
  let sub := Finset.univ.filter (fun a : A ↦ πopt (st a) ≠ a)
  have hgap : minSuboptGap st P r hγ₀ hγ₁ πopt =
      sub.inf' hne (fun a ↦ -advantage P r st hγ₀ hγ₁ a πopt) := by
    rw [minSuboptGap_def]; split
    · exact Finset.inf'_congr _ (by ext a; simp [sub]) fun _ _ ↦ rfl
    · next h => obtain ⟨a, ha⟩ := hne; exact (h ⟨a, by simpa [sub] using ha⟩).elim
  rw [hgap]; change sub.inf' hne _ = -(sub.sup' hne _); apply le_antisymm
  · rw [le_neg]; exact Finset.sup'_le _ _ fun a ha ↦ by
      linarith [Finset.inf'_le (fun b ↦ -advantage P r st hγ₀ hγ₁ b πopt) ha]
  · exact Finset.le_inf' _ _ fun a ha ↦ by
      linarith [Finset.le_sup' (fun b ↦ advantage P r st hγ₀ hγ₁ b πopt) ha]

/-- For any action `a` not selected by `πopt`, `minSuboptGap` bounds `-advantage ... a πopt`. -/
theorem minSuboptGap_le_neg_advantage {S A : Type*} [Fintype S] [Fintype A] (st : A → S)
    (P : A → PMF S) (r : A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (πopt : Policy st)
    {a : A} (ha : πopt (st a) ≠ a) :
    minSuboptGap st P r hγ₀ hγ₁ πopt ≤ -advantage P r st hγ₀ hγ₁ a πopt := by
  classical
  have hmem : a ∈ Finset.univ.filter (fun b : A ↦ πopt (st b) ≠ b) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
  rw [minSuboptGap_def]; split
  · exact Finset.inf'_le (fun b ↦ -advantage P r st hγ₀ hγ₁ b πopt) hmem
  · next h => exact (h ⟨a, hmem⟩).elim

/-- Strict positivity of `minSuboptGap` when suboptimal actions have negative advantage. -/
theorem minSuboptGap_pos {S A : Type*} [Fintype S] [Fintype A] (st : A → S) (P : A → PMF S)
    (r : A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {πopt : Policy st}
    (huniq : ∀ a : A, πopt (st a) ≠ a → advantage P r st hγ₀ hγ₁ a πopt < 0)
    (hsub : ∃ a : A, πopt (st a) ≠ a) : 0 < minSuboptGap st P r hγ₀ hγ₁ πopt := by
  classical
  rw [minSuboptGap_def]; obtain ⟨a₀, ha₀⟩ := hsub; split
  · rw [Finset.lt_inf'_iff]; exact fun a ha ↦ neg_pos.mpr (huniq a (Finset.mem_filter.mp ha).2)
  · next h => exact (h ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, ha₀⟩⟩).elim

section StaticFiltering
variable {S A : Type*} [Fintype S] [Nonempty S] [Fintype A] (st : A → S) (P : A → PMF S)
  (hst : Function.Surjective st)

/-- If `rbsSeq ... t a < actionFilterThreshold (rMax ... r₀) γ t`, then `adv(a, πopt) < 0`. -/
theorem advantage_lt_zero_of_rbsSeq_lt_threshold {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {r₀ : A → ℝ} (hr₀ : ∀ a : A, r₀ a ≤ 0) {πopt : Policy st}
    (hπ : IsOptimalPolicy P r₀ hγ₀ hγ₁ πopt) {t : ℕ} {a : A}
    (hlt : rbsSeq st P hst γ r₀ t a < actionFilterThreshold (rMax st hst r₀) γ t) :
    advantage P r₀ st hγ₀ hγ₁ a πopt < 0 := by
  have hlo := (abs_le.mp (abs_rbsSeq_sub_advantage_le st P hst hγ₀ hγ₁ hr₀ hπ t a)).1
  rw [actionFilterThreshold_apply] at hlt; linarith

/-- Actions with `rbsSeq` strictly below `actionFilterThreshold` are outside `πopt`. -/
theorem ne_optimal_action_of_rbsSeq_lt_threshold {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {r₀ : A → ℝ} (hr₀ : ∀ a : A, r₀ a ≤ 0) {πopt : Policy st}
    (hπ : IsOptimalPolicy P r₀ hγ₀ hγ₁ πopt) {t : ℕ} {a : A}
    (hlt : rbsSeq st P hst γ r₀ t a < actionFilterThreshold (rMax st hst r₀) γ t) :
    πopt (st a) ≠ a := fun heq ↦
  (advantage_lt_zero_of_rbsSeq_lt_threshold st P hst hγ₀ hγ₁ hr₀ hπ hlt).ne
    (advantage_eq_zero_of_mem P r₀ hγ₀ hγ₁ heq)

/-- Finite-time filtering guarantee (division-free form valid for all `rMax ≥ 0`). -/
theorem rbsSeq_lt_threshold_of_mul_pow_lt {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r₀ : A → ℝ}
    (hr₀ : ∀ b : A, r₀ b ≤ 0) {πopt : Policy st} (hπ : IsOptimalPolicy P r₀ hγ₀ hγ₁ πopt)
    {t : ℕ} {a : A}
    (ht : 4 * rMax st hst r₀ * γ ^ t < (1 - γ) * (-advantage P r₀ st hγ₀ hγ₁ a πopt)) :
    |rbsSeq st P hst γ r₀ t a - advantage P r₀ st hγ₀ hγ₁ a πopt| ≤
        (-advantage P r₀ st hγ₀ hγ₁ a πopt) / 2 ∧
      rbsSeq st P hst γ r₀ t a < -((-advantage P r₀ st hγ₀ hγ₁ a πopt) / 2) ∧
      rbsSeq st P hst γ r₀ t a < actionFilterThreshold (rMax st hst r₀) γ t :=
  lt_threshold_of_abs_sub_le hγ₁ (abs_rbsSeq_sub_advantage_le st P hst hγ₀ hγ₁ hr₀ hπ t a) ht

/-- Ratio form of the finite-time filtering guarantee when `0 < rMax`. -/
theorem rbsSeq_lt_threshold_of_pow_lt {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r₀ : A → ℝ}
    (hr₀ : ∀ b : A, r₀ b ≤ 0) (hrmax : 0 < rMax st hst r₀) {πopt : Policy st}
    (hπ : IsOptimalPolicy P r₀ hγ₀ hγ₁ πopt) {t : ℕ} {a : A}
    (ht : γ ^ t < (1 - γ) * (-advantage P r₀ st hγ₀ hγ₁ a πopt) / (4 * rMax st hst r₀)) :
    |rbsSeq st P hst γ r₀ t a - advantage P r₀ st hγ₀ hγ₁ a πopt| ≤
        (-advantage P r₀ st hγ₀ hγ₁ a πopt) / 2 ∧
      rbsSeq st P hst γ r₀ t a < actionFilterThreshold (rMax st hst r₀) γ t := by
  have hmul : 4 * rMax st hst r₀ * γ ^ t < (1 - γ) * (-advantage P r₀ st hγ₀ hγ₁ a πopt) := by
    linarith [(lt_div_iff₀ (by linarith : 0 < 4 * rMax st hst r₀)).mp ht]
  obtain ⟨h1, -, h3⟩ := rbsSeq_lt_threshold_of_mul_pow_lt st P hst hγ₀ hγ₁ hr₀ hπ hmul
  exact ⟨h1, h3⟩

/-- Logarithmic finite-time filtering guarantee when `0 < γ < 1`, `0 < rMax`, and `adv < 0`. -/
theorem rbsSeq_lt_threshold_of_log_lt {γ : ℝ} (hγ_pos : 0 < γ) (hγ₁ : γ < 1) {r₀ : A → ℝ}
    (hr₀ : ∀ b : A, r₀ b ≤ 0) (hrmax : 0 < rMax st hst r₀) {πopt : Policy st}
    (hπ : IsOptimalPolicy P r₀ hγ_pos.le hγ₁ πopt) {t : ℕ} {a : A}
    (hadv : advantage P r₀ st hγ_pos.le hγ₁ a πopt < 0)
    (ht : Real.log ((1 - γ) * (-advantage P r₀ st hγ_pos.le hγ₁ a πopt) /
        (4 * rMax st hst r₀)) / Real.log γ < (t : ℝ)) :
    |rbsSeq st P hst γ r₀ t a - advantage P r₀ st hγ_pos.le hγ₁ a πopt| ≤
        (-advantage P r₀ st hγ_pos.le hγ₁ a πopt) / 2 ∧
      rbsSeq st P hst γ r₀ t a < actionFilterThreshold (rMax st hst r₀) γ t := by
  have hrhs : 0 < (1 - γ) * (-advantage P r₀ st hγ_pos.le hγ₁ a πopt) / (4 * rMax st hst r₀) :=
    div_pos (mul_pos (sub_pos.mpr hγ₁) (neg_pos.mpr hadv)) (by linarith)
  rw [div_lt_iff_of_neg (Real.log_neg hγ_pos hγ₁), ← Real.log_pow,
    Real.log_lt_log_iff (pow_pos hγ_pos t) hrhs] at ht
  exact rbsSeq_lt_threshold_of_pow_lt st P hst hγ_pos.le hγ₁ hr₀ hrmax hπ ht

/-- Exact static action-filtering recovery: once `4 * rMax * γ ^ t < (1 - γ) * minSuboptGap`,
the set of actions surviving `actionFilterThreshold` equals `Set.range πopt`. -/
theorem surviving_rbsSeq_eq_range_of_mul_pow_lt {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {r₀ : A → ℝ} (hr₀ : ∀ b : A, r₀ b ≤ 0) {πopt : Policy st}
    (hπ : IsOptimalPolicy P r₀ hγ₀ hγ₁ πopt) {t : ℕ}
    (ht : 4 * rMax st hst r₀ * γ ^ t < (1 - γ) * minSuboptGap st P r₀ hγ₀ hγ₁ πopt) :
    {a : A | actionFilterThreshold (rMax st hst r₀) γ t ≤ rbsSeq st P hst γ r₀ t a} =
      Set.range πopt := by
  ext a; change (actionFilterThreshold _ γ t ≤ rbsSeq st P hst γ r₀ t a) ↔ a ∈ Set.range πopt
  rw [Set.mem_range]; refine ⟨fun hge ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
  · by_contra hnot; have hne : πopt (st a) ≠ a := fun h ↦ hnot ⟨st a, h⟩
    have hmul := ht.trans_le (mul_le_mul_of_nonneg_left
      (minSuboptGap_le_neg_advantage st P r₀ hγ₀ hγ₁ πopt hne) (sub_pos.mpr hγ₁).le)
    exact (rbsSeq_lt_threshold_of_mul_pow_lt st P hst hγ₀ hγ₁ hr₀ hπ hmul).2.2.not_ge hge
  · subst hs; have habs := abs_rbsSeq_sub_advantage_le st P hst hγ₀ hγ₁ hr₀ hπ t (πopt s)
    rw [advantage_apply_self, sub_zero] at habs; rw [actionFilterThreshold_apply]
    linarith [(abs_le.mp habs).1]

end StaticFiltering

section DynamicIterativeFiltering

/-- RB-S state update restricted to an active action subset `acts : Finset A`. -/
noncomputable def rbsFilteredDelta {S A : Type*} (st : A → S) (P : A → PMF S) (γ : ℝ)
    (acts : Finset A) (r : A → ℝ) (s : S) : ℝ := by
  classical
  exact if h : (acts.filter (fun a : A ↦ st a = s)).Nonempty then
    -((acts.filter (fun a : A ↦ st a = s)).sup' h (fun a ↦ r a / (1 - γ * (P a s).toReal)))
  else 0

lemma rbsFilteredDelta_def {S A : Type*} (st : A → S) (P : A → PMF S) (γ : ℝ)
    (acts : Finset A) (r : A → ℝ) : rbsFilteredDelta st P γ acts r = fun s ↦ by
      classical
      exact if h : (acts.filter (fun a : A ↦ st a = s)).Nonempty then
        -((acts.filter (fun a : A ↦ st a = s)).sup' h (fun a ↦ r a / (1 - γ * (P a s).toReal)))
      else 0 := by rfl

/-- Policy extracted from an action subset `acts : Finset A` by choosing an active action at each
state when available (falling back to `hst` otherwise). -/
noncomputable def rbsFilteredPolicy {S A : Type*} (st : A → S) (hst : Function.Surjective st)
    (acts : Finset A) : Policy st := by
  classical
  refine ⟨fun s ↦ if h : ∃ a ∈ acts, st a = s then h.choose else (hst s).choose, fun s ↦ ?_⟩
  split
  · next h => exact h.choose_spec.2
  · exact (hst s).choose_spec

private lemma policy_injective {S A : Type*} {st : A → S} (π : Policy st) :
    Function.Injective π.toFun := fun s₁ s₂ h ↦ by
  have h1 := π.apply_st s₁; have h2 := π.apply_st s₂
  change st (π.toFun s₁) = s₁ at h1; change st (π.toFun s₂) = s₂ at h2; rw [← h1, ← h2, h]

variable {S A : Type*} [Fintype S] [Nonempty S] [Fintype A] (st : A → S) (P : A → PMF S)
  (hst : Function.Surjective st)

/-- Dynamic RB-S with Action Filtering state `(A_t, r_t)` at iteration `t`, initialized at
`(Finset.univ, r₀)` and iteratively updating rewards and pruning below `actionFilterThreshold`. -/
noncomputable def rbsFilteredIter (γ : ℝ) (r₀ : A → ℝ) : ℕ → Finset A × (A → ℝ)
  | 0 => (Finset.univ, r₀)
  | t + 1 => by
    classical
    let prev := rbsFilteredIter γ r₀ t
    let rNext := transformReward st P γ (rbsFilteredDelta st P γ prev.1 prev.2) prev.2
    exact (prev.1.filter fun a ↦
      actionFilterThreshold (rMax st hst r₀) γ (t + 1) ≤ rNext a, rNext)

/-- Active action set $\mathcal{A}_t$ after $t$ dynamic filtering iterations. -/
noncomputable def rbsFilteredActions (γ : ℝ) (r₀ : A → ℝ) (t : ℕ) : Finset A :=
  (rbsFilteredIter st P hst γ r₀ t).1

/-- Transformed reward vector $r_t$ after $t$ dynamic filtering iterations. -/
noncomputable def rbsFilteredReward (γ : ℝ) (r₀ : A → ℝ) (t : ℕ) : A → ℝ :=
  (rbsFilteredIter st P hst γ r₀ t).2

@[simp, grind =] lemma rbsFilteredActions_zero (γ : ℝ) (r₀ : A → ℝ) :
    rbsFilteredActions st P hst γ r₀ 0 = Finset.univ := by rfl
@[simp, grind =] lemma rbsFilteredReward_zero (γ : ℝ) (r₀ : A → ℝ) :
    rbsFilteredReward st P hst γ r₀ 0 = r₀ := by rfl
@[simp, grind =] lemma rbsFilteredReward_succ (γ : ℝ) (r₀ : A → ℝ) (t : ℕ) :
    rbsFilteredReward st P hst γ r₀ (t + 1) = transformReward st P γ
      (rbsFilteredDelta st P γ
        (rbsFilteredActions st P hst γ r₀ t) (rbsFilteredReward st P hst γ r₀ t))
      (rbsFilteredReward st P hst γ r₀ t) := by rfl

lemma mem_rbsFilteredActions_succ_iff (γ : ℝ) (r₀ : A → ℝ) (t : ℕ) (a : A) :
    a ∈ rbsFilteredActions st P hst γ r₀ (t + 1) ↔ a ∈ rbsFilteredActions st P hst γ r₀ t ∧
      actionFilterThreshold (rMax st hst r₀) γ (t + 1) ≤
        rbsFilteredReward st P hst γ r₀ (t + 1) a := by
  classical
  change a ∈ (rbsFilteredActions st P hst γ r₀ t).filter _ ↔ _; exact Finset.mem_filter

/-- Cumulative state adjustment accumulated over `t` steps of dynamic action filtering. -/
noncomputable def rbsFilteredCumDelta (γ : ℝ) (r₀ : A → ℝ) (t : ℕ) : S → ℝ :=
  ∑ k ∈ Finset.range t, rbsFilteredDelta st P γ
    (rbsFilteredActions st P hst γ r₀ k) (rbsFilteredReward st P hst γ r₀ k)
lemma rbsFilteredCumDelta_def (γ : ℝ) (r₀ : A → ℝ) (t : ℕ) : rbsFilteredCumDelta st P hst γ r₀ t =
    ∑ k ∈ Finset.range t, rbsFilteredDelta st P γ
      (rbsFilteredActions st P hst γ r₀ k) (rbsFilteredReward st P hst γ r₀ k) := by rfl
@[simp, grind =] lemma rbsFilteredCumDelta_zero (γ : ℝ) (r₀ : A → ℝ) :
    rbsFilteredCumDelta st P hst γ r₀ 0 = 0 := by simp [rbsFilteredCumDelta_def]
@[simp, grind =] lemma rbsFilteredCumDelta_succ (γ : ℝ) (r₀ : A → ℝ) (t : ℕ) :
    rbsFilteredCumDelta st P hst γ r₀ (t + 1) = rbsFilteredCumDelta st P hst γ r₀ t +
      rbsFilteredDelta st P γ
        (rbsFilteredActions st P hst γ r₀ t) (rbsFilteredReward st P hst γ r₀ t) := by
  rw [rbsFilteredCumDelta_def, Finset.sum_range_succ, ← rbsFilteredCumDelta_def]

/-- Identity expressing `rbsFilteredReward` via `transformReward` and `rbsFilteredCumDelta`. -/
theorem rbsFilteredReward_eq_transformReward (γ : ℝ) (r₀ : A → ℝ) (t : ℕ) :
    rbsFilteredReward st P hst γ r₀ t =
      transformReward st P γ (rbsFilteredCumDelta st P hst γ r₀ t) r₀ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [rbsFilteredReward_succ]; nth_rw 2 [ih]
    rw [transformReward_add, rbsFilteredCumDelta_succ, add_comm]

/-- Residual identity relating `rbsFilteredReward` minus `advantage` to `optVal` plus `Δ`. -/
theorem rbsFilteredReward_sub_advantage_eq {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r₀ : A → ℝ)
    {πopt : Policy st} (hπ : IsOptimalPolicy P r₀ hγ₀ hγ₁ πopt) (t : ℕ) (a : A) :
    let dt := optVal st P r₀ hst hγ₀ hγ₁ + rbsFilteredCumDelta st P hst γ r₀ t;
    rbsFilteredReward st P hst γ r₀ t a - advantage P r₀ st hγ₀ hγ₁ a πopt =
      dt (st a) - γ * ∑ s' : S, (P a s').toReal * dt s' := by
  intro dt
  have hval := (policyVal_eq_optVal_iff_isOptimalPolicy P r₀ hst hγ₀ hγ₁ πopt).mpr hπ
  rw [rbsFilteredReward_eq_transformReward, transformReward_apply, advantage_def, hval,
    advantageVal_def]; simp only [dt, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring

/-- Simultaneous inductive invariant of dynamic RB-S with Action Filtering:
(1) every optimal action `πopt s` remains in `rbsFilteredActions`,
(2) all active actions have nonpositive transformed rewards, and
(3) `-(rMax * (γ ^ t / (1 - γ))) ≤ (optVal r₀ + rbsFilteredCumDelta t) s ≤ 0`. -/
theorem rbsFilteredIter_invariants {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r₀ : A → ℝ}
    (hr₀ : ∀ a : A, r₀ a ≤ 0) {πopt : Policy st} (hπ : IsOptimalPolicy P r₀ hγ₀ hγ₁ πopt)
    (t : ℕ) :
    (∀ s : S, πopt s ∈ rbsFilteredActions st P hst γ r₀ t) ∧
      (∀ a ∈ rbsFilteredActions st P hst γ r₀ t, rbsFilteredReward st P hst γ r₀ t a ≤ 0) ∧
      (∀ s : S,
        -(rMax st hst r₀ * (γ ^ t / (1 - γ))) ≤
            (optVal st P r₀ hst hγ₀ hγ₁ + rbsFilteredCumDelta st P hst γ r₀ t) s ∧
          (optVal st P r₀ hst hγ₀ hγ₁ + rbsFilteredCumDelta st P hst γ r₀ t) s ≤ 0) := by
  induction t with
  | zero =>
    refine ⟨fun s ↦ Finset.mem_univ (πopt s), fun a _ ↦ hr₀ a, fun s ↦ ?_⟩
    rw [rbsFilteredCumDelta_zero, add_zero]
    have hlo := neg_rMax_mul_pow_div_le_optVal_rbsSeq st P hst hγ₀ hγ₁ hr₀ 0 s
    have hhi := optVal_rbsSeq_nonpos st P hst hγ₀ hγ₁ hr₀ 0 s
    rw [rbsSeq_zero] at hlo hhi; exact ⟨hlo, hhi⟩
  | succ t ih =>
    classical
    obtain ⟨ih_mem, ih_nonpos, ih_d⟩ := ih
    let At := rbsFilteredActions st P hst γ r₀ t; let rt := rbsFilteredReward st P hst γ r₀ t
    let Δt := rbsFilteredDelta st P γ At rt
    have hΔ0 : ∀ s' : S, 0 ≤ Δt s' := fun s' ↦ by
      change 0 ≤ rbsFilteredDelta st P γ At rt s'; rw [rbsFilteredDelta_def]; dsimp only; split
      · rw [neg_nonneg]; exact Finset.sup'_le _ _ fun a ha ↦ div_nonpos_of_nonpos_of_nonneg
          (ih_nonpos a (Finset.mem_filter.mp ha).1)
          (one_sub_gamma_mul_toReal_pos hγ₀ hγ₁ P a s').le
      · exact le_rfl
    have hnext0 : ∀ a ∈ At, rbsFilteredReward st P hst γ r₀ (t + 1) a ≤ 0 := fun a ha ↦ by
      rw [rbsFilteredReward_succ, transformReward_apply]
      have hsplit := (Finset.add_sum_erase Finset.univ (fun s' ↦ (P a s').toReal * Δt s')
        (Finset.mem_univ (st a))).symm
      have htail : 0 ≤ γ * ∑ s' ∈ Finset.univ.erase (st a), (P a s').toReal * Δt s' :=
        mul_nonneg hγ₀ (Finset.sum_nonneg fun s' _ ↦ mul_nonneg ENNReal.toReal_nonneg (hΔ0 s'))
      have hdiv : rt a / (1 - γ * (P a (st a)).toReal) ≤ -Δt (st a) := by
        have hmem : a ∈ At.filter (fun b : A ↦ st b = st a) := Finset.mem_filter.mpr ⟨ha, rfl⟩
        change _ ≤ -rbsFilteredDelta st P γ At rt (st a); rw [rbsFilteredDelta_def]; dsimp only
        split
        · rw [neg_neg]; exact Finset.le_sup' (fun b ↦ rt b / (1 - γ * (P b (st a)).toReal)) hmem
        · next h => exact (h ⟨a, hmem⟩).elim
      have hmul := (div_le_iff₀ (one_sub_gamma_mul_toReal_pos hγ₀ hγ₁ P a (st a))).mp hdiv
      change rt a - (γ * ∑ s' : S, (P a s').toReal * Δt s' - Δt (st a)) ≤ 0; rw [hsplit]; linarith
    have hd_next : ∀ s : S,
        -(rMax st hst r₀ * (γ ^ (t + 1) / (1 - γ))) ≤
            (optVal st P r₀ hst hγ₀ hγ₁ + rbsFilteredCumDelta st P hst γ r₀ (t + 1)) s ∧
          (optVal st P r₀ hst hγ₀ hγ₁ + rbsFilteredCumDelta st P hst γ r₀ (t + 1)) s ≤ 0 := by
      intro s; refine ⟨?_, ?_⟩
      · have hne : (At.filter (fun b : A ↦ st b = s)).Nonempty :=
          ⟨πopt s, Finset.mem_filter.mpr ⟨ih_mem s, πopt.apply_st s⟩⟩
        obtain ⟨a, ha_mem, ha_sup⟩ := Finset.exists_mem_eq_sup' hne
          (fun b ↦ rt b / (1 - γ * (P b s).toReal))
        have hsa := (Finset.mem_filter.mp ha_mem).2
        have ha_eq : rt a / (1 - γ * (P a s).toReal) = -Δt s := by
          change _ = -rbsFilteredDelta st P γ At rt s; rw [rbsFilteredDelta_def]; dsimp only
          split
          · rw [neg_neg, ha_sup]
          · next h => exact (h hne).elim
        have ha_rew : rt a = -(1 - γ * (P a s).toReal) * Δt s := by
          field_simp [(one_sub_gamma_mul_toReal_pos hγ₀ hγ₁ P a s).ne'] at ha_eq; linarith
        let dt := optVal st P r₀ hst hγ₀ hγ₁ + rbsFilteredCumDelta st P hst γ r₀ t
        have hres : rt a - advantage P r₀ st hγ₀ hγ₁ a πopt =
            dt (st a) - γ * ∑ s' : S, (P a s').toReal * dt s' :=
          rbsFilteredReward_sub_advantage_eq st P hst hγ₀ hγ₁ r₀ hπ t a
        rw [hsa, ha_rew] at hres
        have hadv := (isOptimalPolicy_iff_forall_advantage_nonpos P r₀ hγ₀ hγ₁ πopt).mp hπ a
        have hgp := mul_nonneg (mul_nonneg hγ₀ (ENNReal.toReal_nonneg : 0 ≤ (P a s).toReal))
          (hΔ0 s)
        have hmul_sum := mul_le_mul_of_nonneg_left
          (le_sum_toReal_mul (P a) fun s' ↦ (ih_d s').1) hγ₀
        have hpow : γ * -(rMax st hst r₀ * (γ ^ t / (1 - γ))) =
            -(rMax st hst r₀ * (γ ^ (t + 1) / (1 - γ))) := by rw [pow_succ']; ring
        rw [rbsFilteredCumDelta_succ]; simp only [Pi.add_apply] at dt ⊢
        linarith [show optVal st P r₀ hst hγ₀ hγ₁ s + rbsFilteredCumDelta st P hst γ r₀ t s = dt s
          from rfl]
      · have hval_opt := (policyVal_eq_optVal_iff_isOptimalPolicy P r₀ hst hγ₀ hγ₁ πopt).mpr hπ
        have hval_next : optVal st P r₀ hst hγ₀ hγ₁ + rbsFilteredCumDelta st P hst γ r₀ (t + 1) =
            policyVal P (rbsFilteredReward st P hst γ r₀ (t + 1)) hγ₀ hγ₁ πopt := by
          rw [rbsFilteredReward_eq_transformReward, policyVal_transformReward, hval_opt]
        rw [hval_next]; refine policyVal_le_of_policyBellman_le P
          (rbsFilteredReward st P hst γ r₀ (t + 1)) hγ₀ hγ₁ πopt (v := 0) (fun s' ↦ ?_) s
        simp only [policyBellman_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
        exact hnext0 (πopt s') (ih_mem s')
    refine ⟨fun s ↦ ?_, fun a ha ↦ hnext0 a
      ((mem_rbsFilteredActions_succ_iff st P hst γ r₀ t a).mp ha).1, hd_next⟩
    rw [mem_rbsFilteredActions_succ_iff]; refine ⟨ih_mem s, ?_⟩
    have habs : |rbsFilteredReward st P hst γ r₀ (t + 1) (πopt s) -
        advantage P r₀ st hγ₀ hγ₁ (πopt s) πopt| ≤ rMax st hst r₀ * (γ ^ (t + 1) / (1 - γ)) := by
      rw [rbsFilteredReward_sub_advantage_eq st P hst hγ₀ hγ₁ r₀ hπ (t + 1) (πopt s)]
      exact abs_sub_mul_sum_le_of_bounds (P (πopt s)) hγ₀ hγ₁
        (rMax_mul_pow_div_nonneg hst hγ₀ hγ₁ hr₀ (t + 1)) hd_next (st (πopt s))
    rw [advantage_apply_self, sub_zero] at habs; rw [actionFilterThreshold_apply]
    linarith [(abs_le.mp habs).1, rMax_mul_pow_div_nonneg hst hγ₀ hγ₁ hr₀ (t + 1)]

/-- Every optimal policy action `πopt s` survives in `rbsFilteredActions` at all steps `t`. -/
theorem optimal_mem_rbsFilteredActions {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r₀ : A → ℝ}
    (hr₀ : ∀ a : A, r₀ a ≤ 0) {πopt : Policy st} (hπ : IsOptimalPolicy P r₀ hγ₀ hγ₁ πopt)
    (t : ℕ) (s : S) : πopt s ∈ rbsFilteredActions st P hst γ r₀ t :=
  (rbsFilteredIter_invariants st P hst hγ₀ hγ₁ hr₀ hπ t).1 s

/-- Every state fiber of `rbsFilteredActions` remains nonempty for nonpositive `r₀`. -/
theorem rbsFilteredActions_fiber_nonempty [DecidableEq S] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {r₀ : A → ℝ} (hr₀ : ∀ a : A, r₀ a ≤ 0) (t : ℕ) (s : S) :
    ((rbsFilteredActions st P hst γ r₀ t).filter (fun a : A ↦ st a = s)).Nonempty := by
  obtain ⟨πopt, hπ, -⟩ := exists_optimal_policy P r₀ hst hγ₀ hγ₁
  exact ⟨πopt s, Finset.mem_filter.mpr
    ⟨optimal_mem_rbsFilteredActions st P hst hγ₀ hγ₁ hr₀ hπ t s, πopt.apply_st s⟩⟩

/-- Every surviving action in `rbsFilteredActions` has nonpositive `rbsFilteredReward`. -/
theorem rbsFilteredReward_nonpos_of_mem {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r₀ : A → ℝ}
    (hr₀ : ∀ a : A, r₀ a ≤ 0) (t : ℕ) {a : A} (ha : a ∈ rbsFilteredActions st P hst γ r₀ t) :
    rbsFilteredReward st P hst γ r₀ t a ≤ 0 := by
  obtain ⟨πopt, hπ, -⟩ := exists_optimal_policy P r₀ hst hγ₀ hγ₁
  exact (rbsFilteredIter_invariants st P hst hγ₀ hγ₁ hr₀ hπ t).2.1 a ha

/-- Advantage-reward convergence bound along dynamic iterative pruning:
`|rbsFilteredReward ... t a - adv(a, πopt)| ≤ 2 * rMax * (γ ^ t / (1 - γ))`. -/
theorem abs_rbsFilteredReward_sub_advantage_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {r₀ : A → ℝ} (hr₀ : ∀ a : A, r₀ a ≤ 0) {πopt : Policy st}
    (hπ : IsOptimalPolicy P r₀ hγ₀ hγ₁ πopt) (t : ℕ) (a : A) :
    |rbsFilteredReward st P hst γ r₀ t a - advantage P r₀ st hγ₀ hγ₁ a πopt| ≤
      2 * rMax st hst r₀ * (γ ^ t / (1 - γ)) := by
  have hd := (rbsFilteredIter_invariants st P hst hγ₀ hγ₁ hr₀ hπ t).2.2
  have hB := rMax_mul_pow_div_nonneg hst hγ₀ hγ₁ hr₀ t
  have h1 : |rbsFilteredReward st P hst γ r₀ t a - advantage P r₀ st hγ₀ hγ₁ a πopt| ≤
      rMax st hst r₀ * (γ ^ t / (1 - γ)) := by
    rw [rbsFilteredReward_sub_advantage_eq st P hst hγ₀ hγ₁ r₀ hπ t a]
    exact abs_sub_mul_sum_le_of_bounds (P a) hγ₀ hγ₁ hB hd (st a)
  linarith

/-- Stopping-criterion exactness: whenever `rbsFilteredActions ... t` has cardinality at most
`Fintype.card S`, it equals `Finset.univ.image πopt`, has cardinality `Fintype.card S`, and
`rbsFilteredPolicy` outputs `πopt`. -/
theorem rbsFilteredActions_eq_image_of_card_le [DecidableEq A] {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {r₀ : A → ℝ} (hr₀ : ∀ a : A, r₀ a ≤ 0) {πopt : Policy st}
    (hπ : IsOptimalPolicy P r₀ hγ₀ hγ₁ πopt) {t : ℕ}
    (hcard : (rbsFilteredActions st P hst γ r₀ t).card ≤ Fintype.card S) :
    rbsFilteredActions st P hst γ r₀ t = Finset.univ.image πopt ∧
      (rbsFilteredActions st P hst γ r₀ t).card = Fintype.card S ∧
      rbsFilteredPolicy st hst (rbsFilteredActions st P hst γ r₀ t) = πopt := by
  have hsub : Finset.univ.image πopt ⊆ rbsFilteredActions st P hst γ r₀ t := fun a ha ↦ by
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp ha
    exact optimal_mem_rbsFilteredActions st P hst hγ₀ hγ₁ hr₀ hπ t s
  have himg_card : (Finset.univ.image πopt).card = Fintype.card S := by
    rw [Finset.card_image_of_injective Finset.univ (policy_injective πopt), Finset.card_univ]
  have heq := (Finset.eq_of_subset_of_card_le hsub (hcard.trans_eq himg_card.symm)).symm
  refine ⟨heq, heq.symm ▸ himg_card, ?_⟩; ext s; classical
  have hex : ∃ a ∈ rbsFilteredActions st P hst γ r₀ t, st a = s :=
    ⟨πopt s, optimal_mem_rbsFilteredActions st P hst hγ₀ hγ₁ hr₀ hπ t s, πopt.apply_st s⟩
  have hmem_act : rbsFilteredPolicy st hst (rbsFilteredActions st P hst γ r₀ t) s ∈
      rbsFilteredActions st P hst γ r₀ t := by
    change (if h : ∃ a ∈ rbsFilteredActions st P hst γ r₀ t, st a = s then h.choose
      else (hst s).choose) ∈ _; split
    · next h => exact h.choose_spec.1
    · next h => exact (h hex).elim
  have hmem_img : rbsFilteredPolicy st hst (rbsFilteredActions st P hst γ r₀ t) s ∈
      Finset.univ.image πopt := by rw [← heq]; exact hmem_act
  obtain ⟨s', -, hs'⟩ := Finset.mem_image.mp hmem_img
  have hss' : s' = s := by
    rw [← πopt.apply_st s', hs', (rbsFilteredPolicy st hst _).apply_st s]
  exact hs'.symm.trans (congr_arg πopt.toFun hss')

/-- Finite-time convergence of dynamic RB-S with Action Filtering (division-free form). -/
theorem rbsFilteredActions_eq_image_of_mul_pow_lt [DecidableEq A] {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {r₀ : A → ℝ} (hr₀ : ∀ a : A, r₀ a ≤ 0) {πopt : Policy st}
    (hπ : IsOptimalPolicy P r₀ hγ₀ hγ₁ πopt) {t : ℕ} (ht_pos : 1 ≤ t)
    (ht : 4 * rMax st hst r₀ * γ ^ t < (1 - γ) * minSuboptGap st P r₀ hγ₀ hγ₁ πopt) :
    rbsFilteredActions st P hst γ r₀ t = Finset.univ.image πopt ∧
      (rbsFilteredActions st P hst γ r₀ t).card = Fintype.card S ∧
      rbsFilteredPolicy st hst (rbsFilteredActions st P hst γ r₀ t) = πopt := by
  have hsub_img : rbsFilteredActions st P hst γ r₀ t ⊆ Finset.univ.image πopt := fun a ha ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht_pos
    have hthresh := ((mem_rbsFilteredActions_succ_iff st P hst γ r₀ k a).mp ha).2
    by_contra hnot
    have hne : πopt (st a) ≠ a := fun h ↦ hnot (Finset.mem_image.mpr ⟨st a, Finset.mem_univ _, h⟩)
    have hmul := ht.trans_le (mul_le_mul_of_nonneg_left
      (minSuboptGap_le_neg_advantage st P r₀ hγ₀ hγ₁ πopt hne) (sub_pos.mpr hγ₁).le)
    exact (lt_threshold_of_abs_sub_le hγ₁
      (abs_rbsFilteredReward_sub_advantage_le st P hst hγ₀ hγ₁ hr₀ hπ (k + 1) a) hmul).2.2.not_ge
      hthresh
  have himg_card : (Finset.univ.image πopt).card = Fintype.card S := by
    rw [Finset.card_image_of_injective Finset.univ (policy_injective πopt), Finset.card_univ]
  exact rbsFilteredActions_eq_image_of_card_le st P hst hγ₀ hγ₁ hr₀ hπ
    ((Finset.card_le_card hsub_img).trans_eq himg_card)

/-- Ratio form of finite-time convergence for dynamic RB-S with Action Filtering when `0 < rMax`
and `γ ^ t < (1 - γ) * minSuboptGap / (4 * rMax)`. -/
theorem rbsFilteredActions_eq_image_of_pow_lt [DecidableEq A] {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {r₀ : A → ℝ} (hr₀ : ∀ a : A, r₀ a ≤ 0) (hrmax : 0 < rMax st hst r₀)
    {πopt : Policy st} (hπ : IsOptimalPolicy P r₀ hγ₀ hγ₁ πopt) {t : ℕ} (ht_pos : 1 ≤ t)
    (ht : γ ^ t < (1 - γ) * minSuboptGap st P r₀ hγ₀ hγ₁ πopt / (4 * rMax st hst r₀)) :
    rbsFilteredActions st P hst γ r₀ t = Finset.univ.image πopt ∧
      (rbsFilteredActions st P hst γ r₀ t).card = Fintype.card S ∧
      rbsFilteredPolicy st hst (rbsFilteredActions st P hst γ r₀ t) = πopt := by
  have hmul : 4 * rMax st hst r₀ * γ ^ t < (1 - γ) * minSuboptGap st P r₀ hγ₀ hγ₁ πopt := by
    linarith [(lt_div_iff₀ (by linarith : 0 < 4 * rMax st hst r₀)).mp ht]
  exact rbsFilteredActions_eq_image_of_mul_pow_lt st P hst hγ₀ hγ₁ hr₀ hπ ht_pos hmul

/-- Eventual exact convergence under a unique optimal policy: there exists `T : ℕ` such that for
all `t ≥ T`, `rbsFilteredActions ... t = Finset.univ.image πopt` and `rbsFilteredPolicy` equals
`πopt`. -/
theorem exists_nat_rbsFilteredActions_eq_image [DecidableEq A] {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {r₀ : A → ℝ} (hr₀ : ∀ a : A, r₀ a ≤ 0) {πopt : Policy st}
    (hπ : IsOptimalPolicy P r₀ hγ₀ hγ₁ πopt)
    (huniq : ∀ a : A, πopt (st a) ≠ a → advantage P r₀ st hγ₀ hγ₁ a πopt < 0) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      rbsFilteredActions st P hst γ r₀ t = Finset.univ.image πopt ∧
        (rbsFilteredActions st P hst γ r₀ t).card = Fintype.card S ∧
        rbsFilteredPolicy st hst (rbsFilteredActions st P hst γ r₀ t) = πopt := by
  by_cases hsub : ∃ a : A, πopt (st a) ≠ a
  · have hrhs_pos : 0 < (1 - γ) * minSuboptGap st P r₀ hγ₀ hγ₁ πopt :=
      mul_pos (sub_pos.mpr hγ₁) (minSuboptGap_pos st P r₀ hγ₀ hγ₁ huniq hsub)
    by_cases hrmax : 0 < rMax st hst r₀
    · obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
        (div_pos hrhs_pos (by linarith : 0 < 4 * rMax st hst r₀)) hγ₁
      exact ⟨N + 1, fun t ht ↦ rbsFilteredActions_eq_image_of_pow_lt st P hst hγ₀ hγ₁ hr₀ hrmax
        hπ (by omega) ((pow_le_pow_of_le_one hγ₀ hγ₁.le (by omega : N ≤ t)).trans_lt hN)⟩
    · have hrmax0 : rMax st hst r₀ = 0 := le_antisymm (not_lt.mp hrmax)
        (rMax_nonneg_of_nonpos hst hr₀)
      exact ⟨1, fun t ht ↦ rbsFilteredActions_eq_image_of_mul_pow_lt st P hst hγ₀ hγ₁ hr₀ hπ ht
        (by simpa [hrmax0] using hrhs_pos)⟩
  · push Not at hsub
    refine ⟨0, fun t _ ↦ rbsFilteredActions_eq_image_of_card_le st P hst hγ₀ hγ₁ hr₀ hπ ?_⟩
    have huniv : Finset.univ.image πopt = Finset.univ := by
      ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨st a, hsub a⟩
    have hcard_eq : Fintype.card A = Fintype.card S := by
      rw [← Finset.card_univ, ← huniv,
        Finset.card_image_of_injective Finset.univ (policy_injective πopt), Finset.card_univ]
    exact (Finset.card_le_univ _).trans_eq hcard_eq

end DynamicIterativeFiltering

end ActionFiltering

end Papers.arxiv_2407_06712
