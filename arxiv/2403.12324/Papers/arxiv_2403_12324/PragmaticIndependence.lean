module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Edward D. Weinberger,
"Towards a Theory of Pragmatic Information", arXiv:2403.12324 (v8),
https://arxiv.org/abs/2403.12324. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2403_12324/README.md.
-/

public import Papers.arxiv_2403_12324.Ensemble

/-!
# Pragmatic Independence and Worked Boolean Example

Formalization of the worked Boolean example (Section 3.2, lines 393–445) and Section 3.3
(Pragmatic Independence of Messages, lines 446–494) of Edward D. Weinberger, *Towards a Theory of
Pragmatic Information* (`arXiv:2403.12324v8`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Worked Boolean example**: `boolExamplePhi`, `boolExamplePhi'`, `boolExamplePhiJoint`,
  `boolExamplePrior`, `boolExamplePrior'`, `boolExamplePriorJoint`, `boolExamplePriorCond`,
  `boolExamplePostJoint`, `boolExamplePostCond`, `boolExampleFullJoint`, `boolExamplePost`,
  `boolExamplePost'`, structural and marginal consistency (`sum_boolExamplePostJoint`,
  `boolExamplePostJoint_eq_mul_cond`, `boolExamplePost_eq_marginal`,
  `boolExamplePost'_eq_marginal`, `boolExample_prob_indep`, `exists_boolExample_indepFun_msg`),
  exact values (`jointEnsemblePragmaticInfo_boolExample`, `condEnsemblePragmaticInfo_boolExample`,
  `ensemblePragmaticInfo_boolExample_M`, `ensemblePragmaticInfo_boolExample_M'`,
  `ensemblePragmaticInfo_boolExample_M'_lt_cond`), and chain-rule verification
  (`boolExample_chain_rule`).
- **Pragmatic independence**: `ArePragmaticallyIndependent`, `phiJoint_eq_mul_of_fullJoint_prod`,
  `pJoint_eq_mul_of_fullJoint_prod`, `arePragmaticallyIndependent_of_fullJoint_prod`,
  `arePragmaticallyIndependent_of_product`, non-necessity
  (`arePragmaticallyIndependent_of_uninformative_right`,
  `exists_bool_arePragmaticallyIndependent_not_product_msgDist`), marginal-uninformativeness
  counterexample (`exists_bool_not_arePragmaticallyIndependent_of_uninformative_right_marginal`),
  and non-sufficiency of probabilistic independence (`not_arePragmaticallyIndependent_boolExample`).

## Source correspondence

In `082526_first_prag_info_paper.tex`:
- Section 3.2 worked Boolean example (lines 393–445): `boolExamplePhi` through
  `boolExample_chain_rule` (including `ensemblePragmaticInfo_boolExample_M'_lt_cond`).
- Section 3.3 pragmatic independence (lines 446–494): `ArePragmaticallyIndependent` through
  `not_arePragmaticallyIndependent_boolExample` (including
  `exists_bool_not_arePragmaticallyIndependent_of_uninformative_right_marginal`).

## Formalization notes

- **Section 3.3, uninformative right ensemble remark (lines 486–487)**: The text claims that the
  product condition `\eqref{eq:PragIndependenceCond}` is not necessary because any message $m$ is
  pragmatically independent of any ensemble $\mathcal{M}'$ satisfying
  $D_{\Delta'}(\mathbf{p}'_{m'} \Vert \mathbf{q}') = 0$ for all $m' \in \mathcal{M}'$ (printed as
  $m' \in \mathcal{M}$ and $D_{\Delta'}(\mathbf{p}_{m'} \Vert \mathbf{q}) = 0$). Marginal
  uninformativeness $\mathbf{p}'_{m'} = \mathbf{q}'$ alone is insufficient: by the chain rule,
  $\Phi_{\Delta, \Delta'} = \Phi_\Delta + \Phi_{\Delta' | \Delta}$, so pragmatic independence also
  requires conditional uninformativeness $p'_{i' | i, m, m'} = q'_{i' | i}$
  (`arePragmaticallyIndependent_of_uninformative_right`). Without
  $p'_{i' | i, m, m'} = q'_{i' | i}$, an XOR one-time-pad coupling on `Bool` has uniform
  independent messages and priors, $\mathbf{p}'_{m'} = \mathbf{q}'$ and
  $D_{\Delta'}(\mathbf{p}'_{m'} \Vert \mathbf{q}') = 0$ for all $m'$, and $\Phi_{\Delta'} = 0$,
  yet $\Phi_{\Delta, \Delta'} = 2 \ne 1 + 0$
  (`exists_bool_not_arePragmaticallyIndependent_of_uninformative_right_marginal`).
- Note also the prose cross-reference on line 455 ("Theorem 3.2.3" referring to Theorem 3.2.4,
  as stated in the Corollary on line 458).
-/

public section

noncomputable section

open scoped BigOperators
open InformationTheory MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2403_12324

/-! ### Worked Boolean example: conditioning can increase pragmatic information -/

section WorkedBooleanExample

/-- Message distribution $\varphi_m = 1/2$ for the first Boolean message $M$. -/
def boolExamplePhi (_ : Bool) : ℝ := 1 / 2
/-- Definitional unfolding of `boolExamplePhi`. -/
lemma boolExamplePhi_def : boolExamplePhi = fun _ ↦ 1 / 2 := by rfl
/-- Pointwise evaluation of `boolExamplePhi`. -/
lemma boolExamplePhi_apply (m : Bool) : boolExamplePhi m = 1 / 2 := by rfl

/-- Message distribution $\varphi'_{m'}$ for $M'$: $1/4$ at `true` and $3/4$ at `false`. -/
def boolExamplePhi' (m' : Bool) : ℝ := if m' then 1 / 4 else 3 / 4
/-- Definitional unfolding of `boolExamplePhi'`. -/
lemma boolExamplePhi'_def : boolExamplePhi' = fun m' ↦ if m' then 1 / 4 else 3 / 4 := by rfl
/-- Pointwise evaluation of `boolExamplePhi'`. -/
lemma boolExamplePhi'_apply (m' : Bool) :
    boolExamplePhi' m' = if m' then 1 / 4 else 3 / 4 := by rfl

/-- Joint message distribution $\varphi_{m, m'} = \varphi_m \varphi'_{m'}$ for $M$ and $M'$. -/
def boolExamplePhiJoint (m m' : Bool) : ℝ := boolExamplePhi m * boolExamplePhi' m'
/-- Definitional unfolding of `boolExamplePhiJoint`. -/
lemma boolExamplePhiJoint_def (m : Bool) :
    boolExamplePhiJoint m = fun m' ↦ boolExamplePhi m * boolExamplePhi' m' := by rfl
/-- Pointwise evaluation of `boolExamplePhiJoint`. -/
lemma boolExamplePhiJoint_apply (m m' : Bool) :
    boolExamplePhiJoint m m' = boolExamplePhi m * boolExamplePhi' m' := by rfl

/-- Uniform prior probability $q_i = 1/2$ for the first Boolean decision maker $\Delta$. -/
def boolExamplePrior (_ : Bool) : ℝ := 1 / 2
/-- Definitional unfolding of `boolExamplePrior`. -/
lemma boolExamplePrior_def : boolExamplePrior = fun _ ↦ 1 / 2 := by rfl
/-- Pointwise evaluation of `boolExamplePrior`. -/
lemma boolExamplePrior_apply (i : Bool) : boolExamplePrior i = 1 / 2 := by rfl

/-- Uniform prior probability $q'_{i'} = 1/2$ for the second Boolean decision maker $\Delta'$. -/
def boolExamplePrior' (i' : Bool) : ℝ := boolExamplePrior i'
/-- Definitional unfolding of `boolExamplePrior'`. -/
lemma boolExamplePrior'_def : boolExamplePrior' = boolExamplePrior := by rfl
/-- Pointwise evaluation of `boolExamplePrior'`. -/
lemma boolExamplePrior'_apply (i' : Bool) : boolExamplePrior' i' = 1 / 2 := by rfl

/-- Uniform independent joint prior $q_{i, i'} = q_i q'_{i'} = 1/4$ on `Bool × Bool`. -/
def boolExamplePriorJoint (_ _ : Bool) : ℝ := 1 / 4
/-- Definitional unfolding of `boolExamplePriorJoint`. -/
lemma boolExamplePriorJoint_def (i : Bool) : boolExamplePriorJoint i = fun _ ↦ 1 / 4 := by rfl
/-- Pointwise evaluation of `boolExamplePriorJoint`. -/
lemma boolExamplePriorJoint_apply (i i' : Bool) : boolExamplePriorJoint i i' = 1 / 4 := by rfl

/-- Uniform conditional prior $q'_{i' | i} = q'_{i'} = 1/2$ for $\Delta'$ given $\omega_i$. -/
def boolExamplePriorCond (_ _ : Bool) : ℝ := 1 / 2
/-- Definitional unfolding of `boolExamplePriorCond`. -/
lemma boolExamplePriorCond_def (i : Bool) : boolExamplePriorCond i = fun _ ↦ 1 / 2 := by rfl
/-- Pointwise evaluation of `boolExamplePriorCond`. -/
lemma boolExamplePriorCond_apply (i i' : Bool) : boolExamplePriorCond i i' = 1 / 2 := by rfl

/-- Joint posterior $p_{i, i' | m, m'} = \mathbf{1}_{i = m \land i' = m \land m'}$ updating
$\omega = M$ and $\omega' = M \land M'$ deterministically. -/
def boolExamplePostJoint (m m' i i' : Bool) : ℝ :=
  if i = m ∧ i' = (m && m') then 1 else 0
/-- Definitional unfolding of `boolExamplePostJoint`. -/
lemma boolExamplePostJoint_def (m m' i : Bool) :
    boolExamplePostJoint m m' i = fun i' ↦ if i = m ∧ i' = (m && m') then 1 else 0 := by rfl
/-- Pointwise evaluation of `boolExamplePostJoint`. -/
lemma boolExamplePostJoint_apply (m m' i i' : Bool) :
    boolExamplePostJoint m m' i i' = if i = m ∧ i' = (m && m') then 1 else 0 := by rfl

/-- Conditional posterior $p'_{i' | i, m, m'} = \mathbf{1}_{i' = m \land m'}$ of $\Delta'$. -/
def boolExamplePostCond (m m' _ i' : Bool) : ℝ := if i' = (m && m') then 1 else 0
/-- Definitional unfolding of `boolExamplePostCond`. -/
lemma boolExamplePostCond_def (m m' i : Bool) :
    boolExamplePostCond m m' i = fun i' ↦ if i' = (m && m') then 1 else 0 := by rfl
/-- Pointwise evaluation of `boolExamplePostCond`. -/
lemma boolExamplePostCond_apply (m m' i i' : Bool) :
    boolExamplePostCond m m' i i' = if i' = (m && m') then 1 else 0 := by rfl

/-- Full joint probability $p_{i, i', m, m'} = \varphi_{m, m'} p_{i, i' | m, m'}$. -/
def boolExampleFullJoint (i i' m m' : Bool) : ℝ :=
  boolExamplePhiJoint m m' * boolExamplePostJoint m m' i i'
/-- Definitional unfolding of `boolExampleFullJoint`. -/
lemma boolExampleFullJoint_def (i i' m : Bool) :
    boolExampleFullJoint i i' m =
      fun m' ↦ boolExamplePhiJoint m m' * boolExamplePostJoint m m' i i' := by rfl
/-- Pointwise evaluation of `boolExampleFullJoint`. -/
lemma boolExampleFullJoint_apply (i i' m m' : Bool) :
    boolExampleFullJoint i i' m m' =
      boolExamplePhiJoint m m' * boolExamplePostJoint m m' i i' := by rfl

/-- Marginal posterior $p_{i | m} = \mathbf{1}_{i = m}$ for $\Delta$ receiving only $M = m$. -/
def boolExamplePost (m i : Bool) : ℝ := if i = m then 1 else 0
/-- Definitional unfolding of `boolExamplePost`. -/
lemma boolExamplePost_def (m : Bool) :
    boolExamplePost m = fun i ↦ if i = m then 1 else 0 := by rfl
/-- Pointwise evaluation of `boolExamplePost`. -/
lemma boolExamplePost_apply (m i : Bool) :
    boolExamplePost m i = if i = m then 1 else 0 := by rfl

/-- Marginal posterior $p'_{i' | m'}$ for $\Delta'$ receiving only $M' = m'$: uniform $(1/2, 1/2)$
when $m' = \mathrm{true}$, and point mass at $\mathrm{false}$ when $m' = \mathrm{false}$. -/
def boolExamplePost' (m' i' : Bool) : ℝ := if m' then 1 / 2 else if i' then 0 else 1
/-- Definitional unfolding of `boolExamplePost'`. -/
lemma boolExamplePost'_def (m' : Bool) :
    boolExamplePost' m' = fun i' ↦ if m' then 1 / 2 else if i' then 0 else 1 := by rfl
/-- Pointwise evaluation of `boolExamplePost'`. -/
lemma boolExamplePost'_apply (m' i' : Bool) :
    boolExamplePost' m' i' = if m' then 1 / 2 else if i' then 0 else 1 := by rfl

private lemma boolExamplePhi_pos (m : Bool) : 0 < boolExamplePhi m := by
  rw [boolExamplePhi_apply]; norm_num

private lemma sum_boolExamplePhi : ∑ m : Bool, boolExamplePhi m = 1 := by
  rw [Fintype.sum_bool, boolExamplePhi_apply, boolExamplePhi_apply]; norm_num

private lemma boolExamplePhi'_pos (m' : Bool) : 0 < boolExamplePhi' m' := by
  cases m' <;> simp [boolExamplePhi'_apply]

private lemma sum_boolExamplePhi' : ∑ m' : Bool, boolExamplePhi' m' = 1 := by
  rw [Fintype.sum_bool, boolExamplePhi'_apply, boolExamplePhi'_apply]; norm_num

private lemma boolExamplePrior_pos (i : Bool) : 0 < boolExamplePrior i := by
  rw [boolExamplePrior_apply]; norm_num

private lemma boolExamplePost_eq_unitDist (m : Bool) : boolExamplePost m = unitDist m := by
  ext i; rw [boolExamplePost_apply, unitDist_apply]

/-- Each conditional joint posterior $\mathbf{p}_{m, m'}$ in the Boolean example sums to `1`. -/
lemma sum_boolExamplePostJoint (m m' : Bool) :
    ∑ i : Bool, ∑ i' : Bool, boolExamplePostJoint m m' i i' = 1 := by
  cases m <;> cases m' <;>
    (simp only [Fintype.sum_bool, boolExamplePostJoint_apply]; norm_num)

/-- Chain-rule posterior factorization $p_{i, i' | m, m'} = p_{i | m} p'_{i' | i, m, m'}$ in the
worked Boolean example. -/
lemma boolExamplePostJoint_eq_mul_cond (m m' i i' : Bool) :
    boolExamplePostJoint m m' i i' =
      boolExamplePost m i * boolExamplePostCond m m' i i' := by
  cases m <;> cases m' <;> cases i <;> cases i' <;>
    simp [boolExamplePostJoint_apply, boolExamplePost_apply, boolExamplePostCond_apply]

/-- Marginal consistency for $\Delta$'s posterior: $p_{i | m} = \big(\sum_{m', i'}
p_{i, i', m, m'}\big) / \varphi_m$. -/
lemma boolExamplePost_eq_marginal (m i : Bool) :
    boolExamplePost m i =
      (∑ m' : Bool, ∑ i' : Bool, boolExampleFullJoint i i' m m') / boolExamplePhi m := by
  cases m <;> cases i <;>
    (simp only [Fintype.sum_bool, boolExamplePost_apply, boolExampleFullJoint_apply,
      boolExamplePhiJoint_apply, boolExamplePhi_apply, boolExamplePhi'_apply,
      boolExamplePostJoint_apply]; norm_num)

/-- Marginal consistency for $\Delta'$'s posterior: $p'_{i' | m'} = \big(\sum_{m, i}
p_{i, i', m, m'}\big) / \varphi'_{m'}$. -/
lemma boolExamplePost'_eq_marginal (m' i' : Bool) :
    boolExamplePost' m' i' =
      (∑ m : Bool, ∑ i : Bool, boolExampleFullJoint i i' m m') / boolExamplePhi' m' := by
  cases m' <;> cases i' <;>
    (simp only [Fintype.sum_bool, boolExamplePost'_apply, boolExampleFullJoint_apply,
      boolExamplePhiJoint_apply, boolExamplePhi_apply, boolExamplePhi'_apply,
      boolExamplePostJoint_apply]; norm_num)

/-- Probabilistic independence of the Boolean messages $M$ and $M'$: $\varphi_m$ and
$\varphi'_{m'}$ are the marginals of $\varphi_{m, m'}$, and $\varphi_{m, m'} =
\varphi_m \varphi'_{m'}$. -/
lemma boolExample_prob_indep :
    (∀ m : Bool, ∑ m' : Bool, boolExamplePhiJoint m m' = boolExamplePhi m) ∧
    (∀ m' : Bool, ∑ m : Bool, boolExamplePhiJoint m m' = boolExamplePhi' m') ∧
    (∀ m m' : Bool, boolExamplePhiJoint m m' = boolExamplePhi m * boolExamplePhi' m') := by
  refine ⟨fun m ↦ ?_, fun m' ↦ ?_, boolExamplePhiJoint_apply⟩
  · simp_rw [boolExamplePhiJoint_apply, ← Finset.mul_sum, sum_boolExamplePhi', mul_one]
  · simp_rw [boolExamplePhiJoint_apply, ← Finset.sum_mul, sum_boolExamplePhi, one_mul]

/-- Genuine `ProbabilityTheory.IndepFun` product-measure witness for the independent Boolean
messages $M$ and $M'$ in the worked example. -/
theorem exists_boolExample_indepFun_msg :
    ∃ P : Measure (Bool × Bool), IsProbabilityMeasure P ∧
      (∀ m m', P.real {(m, m')} = boolExamplePhiJoint m m') ∧
      (∀ m, P.real (Prod.fst ⁻¹' {m}) = boolExamplePhi m) ∧
      (∀ m', P.real (Prod.snd ⁻¹' {m'}) = boolExamplePhi' m') ∧
      IndepFun (Prod.fst : Bool × Bool → Bool) Prod.snd P := by
  let p1 := PMF.ofFintype (fun m ↦ ENNReal.ofReal (boolExamplePhi m)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun m _ ↦ (boolExamplePhi_pos m).le,
      sum_boolExamplePhi, ENNReal.ofReal_one])
  let p2 := PMF.ofFintype (fun m' ↦ ENNReal.ofReal (boolExamplePhi' m')) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun m' _ ↦ (boolExamplePhi'_pos m').le,
      sum_boolExamplePhi', ENNReal.ofReal_one])
  let P : Measure (Bool × Bool) := p1.toMeasure.prod p2.toMeasure
  refine ⟨P, inferInstance, fun m m' ↦ ?_, fun m ↦ ?_, fun m' ↦ ?_,
    indepFun_prod measurable_id measurable_id⟩
  · have hs : ({(m, m')} : Set (Bool × Bool)) = ({m} : Set Bool) ×ˢ ({m'} : Set Bool) :=
      Set.singleton_prod_singleton.symm
    rw [measureReal_def, hs, Measure.prod_prod, ENNReal.toReal_mul,
      p1.toMeasure_apply_singleton m (measurableSet_singleton m),
      p2.toMeasure_apply_singleton m' (measurableSet_singleton m'), boolExamplePhiJoint_apply]
    simp [p1, p2, ENNReal.toReal_ofReal (boolExamplePhi_pos m).le,
      ENNReal.toReal_ofReal (boolExamplePhi'_pos m').le]
  · have hp : (Prod.fst : Bool × Bool → Bool) ⁻¹' {m} = ({m} : Set Bool) ×ˢ Set.univ := by
      ext x; simp
    rw [measureReal_def, hp, Measure.prod_prod, measure_univ, mul_one,
      p1.toMeasure_apply_singleton m (measurableSet_singleton m)]
    simp [p1, ENNReal.toReal_ofReal (boolExamplePhi_pos m).le]
  · have hp : (Prod.snd : Bool × Bool → Bool) ⁻¹' {m'} = Set.univ ×ˢ ({m'} : Set Bool) := by
      ext x; simp
    rw [measureReal_def, hp, Measure.prod_prod, measure_univ, one_mul,
      p2.toMeasure_apply_singleton m' (measurableSet_singleton m')]
    simp [p2, ENNReal.toReal_ofReal (boolExamplePhi'_pos m').le]

private lemma logb_two_two : Real.logb 2 2 = 1 := Real.logb_self_eq_one one_lt_two

private lemma logb_two_four : Real.logb 2 4 = 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb, Real.log_pow,
    Nat.cast_ofNat, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']

/-- Exact joint ensemble pragmatic information $\Phi_{\Delta, \Delta'}(\mathcal{M}, \mathcal{M}';
\Omega, \Omega') = 2$ in the worked Boolean example. -/
theorem jointEnsemblePragmaticInfo_boolExample :
    jointEnsemblePragmaticInfo boolExamplePhiJoint boolExamplePostJoint
      boolExamplePriorJoint = 2 := by
  rw [jointEnsemblePragmaticInfo_def]
  simp only [Fintype.sum_bool, boolExamplePhiJoint_apply, boolExamplePhi_apply,
    boolExamplePhi'_apply, boolExamplePostJoint_apply, boolExamplePriorJoint_apply,
    Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Bool.and_self, Bool.false_and,
    Bool.and_false, and_self, and_false, false_and, zero_mul, mul_zero, add_zero, zero_add]
  norm_num only [one_div]; rw [logb_two_four]; norm_num

/-- Exact conditional ensemble pragmatic information $\Phi_{\Delta' | \Delta}(\mathcal{M}';
\Omega' \mid \mathcal{M}, \Omega) = 1$ in the worked Boolean example. -/
theorem condEnsemblePragmaticInfo_boolExample :
    condEnsemblePragmaticInfo boolExampleFullJoint boolExamplePostCond
      boolExamplePriorCond = 1 := by
  rw [condEnsemblePragmaticInfo_def]
  simp only [Fintype.sum_bool, boolExampleFullJoint_apply, boolExamplePhiJoint_apply,
    boolExamplePhi_apply, boolExamplePhi'_apply, boolExamplePostJoint_apply,
    boolExamplePostCond_apply, boolExamplePriorCond_apply, Bool.false_eq_true, Bool.true_eq_false,
    ↓reduceIte, Bool.and_self, Bool.false_and, Bool.and_false, and_self, and_false, false_and,
    zero_mul, mul_zero, add_zero, zero_add]
  norm_num only [one_div]; rw [logb_two_two]; norm_num

/-- Exact marginal ensemble pragmatic information $\Phi_\Delta(\mathcal{M}; \Omega) = 1$ for
$\Delta$ receiving $M$ in the worked Boolean example. -/
theorem ensemblePragmaticInfo_boolExample_M :
    ensemblePragmaticInfo boolExamplePhi boolExamplePost boolExamplePrior = 1 := by
  have hpost : boolExamplePost = fun m ↦ unitDist m := funext boolExamplePost_eq_unitDist
  rw [hpost, ensemblePragmaticInfo_unitDist boolExamplePhi (fun m ↦ m) boolExamplePrior_pos]
  simp only [Fintype.sum_bool, boolExamplePhi_apply, boolExamplePrior_apply,
    show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.logb_inv, logb_two_two]
  norm_num

/-- Exact marginal ensemble pragmatic information $\Phi_{\Delta'}(\mathcal{M}'; \Omega') = 3/4$
for $\Delta'$ receiving $M'$ alone in the worked Boolean example. -/
theorem ensemblePragmaticInfo_boolExample_M' :
    ensemblePragmaticInfo boolExamplePhi' boolExamplePost' boolExamplePrior' = 3 / 4 := by
  rw [ensemblePragmaticInfo_def]
  simp only [Fintype.sum_bool, pragmaticInfo_def, boolExamplePhi'_apply, boolExamplePost'_apply,
    boolExamplePrior'_apply, Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]
  norm_num only [div_self (show (1 / 2 : ℝ) ≠ 0 by norm_num), Real.logb_one, mul_zero, zero_add]
  rw [logb_two_two]; norm_num

/-- Conditioning can strictly increase pragmatic information: in the worked Boolean example,
$\Phi_{\Delta'}(\mathcal{M}'; \Omega') = 3/4 < 1 =
\Phi_{\Delta' | \Delta}(\mathcal{M}'; \Omega' \mid \mathcal{M}, \Omega)$. -/
theorem ensemblePragmaticInfo_boolExample_M'_lt_cond :
    ensemblePragmaticInfo boolExamplePhi' boolExamplePost' boolExamplePrior' <
      condEnsemblePragmaticInfo boolExampleFullJoint boolExamplePostCond
        boolExamplePriorCond := by
  rw [ensemblePragmaticInfo_boolExample_M', condEnsemblePragmaticInfo_boolExample]; norm_num

/-- **Chain-rule verification for the worked Boolean example**: all hypotheses of
`ensemblePragmaticInfo_chain_rule` hold for the worked Boolean distributions, so
$\Phi_{\Delta, \Delta'}(\mathcal{M}, \mathcal{M}'; \Omega, \Omega') =
\Phi_\Delta(\mathcal{M}; \Omega) +
\Phi_{\Delta' | \Delta}(\mathcal{M}'; \Omega' \mid \mathcal{M}, \Omega)$. -/
theorem boolExample_chain_rule :
    jointEnsemblePragmaticInfo boolExamplePhiJoint boolExamplePostJoint boolExamplePriorJoint =
      ensemblePragmaticInfo boolExamplePhi boolExamplePost boolExamplePrior +
        condEnsemblePragmaticInfo boolExampleFullJoint boolExamplePostCond
          boolExamplePriorCond := by
  have hφ : ∀ m : Bool, boolExamplePhi m = ∑ m' : Bool, boolExamplePhiJoint m m' :=
    fun m ↦ (boolExample_prob_indep.1 m).symm
  have hp : ∀ m i : Bool, 0 ≤ boolExamplePost m i := fun m i ↦ by
    rw [boolExamplePost_eq_unitDist m]
    exact unitDist_nonneg m i
  have hq : ∀ i : Bool, 0 < boolExamplePrior i := boolExamplePrior_pos
  have hpCond : ∀ m m' i i' : Bool, 0 ≤ boolExamplePostCond m m' i i' := fun m m' i i' ↦ by
    rw [boolExamplePostCond_apply]
    split_ifs <;> norm_num
  have hqCond : ∀ i i' : Bool, 0 < boolExamplePriorCond i i' := fun i i' ↦ by
    rw [boolExamplePriorCond_apply]
    norm_num
  have hpCondSum : ∀ m m' i : Bool, ∑ i' : Bool, boolExamplePostCond m m' i i' = 1 :=
    fun m m' i ↦ by
      rw [Fintype.sum_bool]
      cases m <;> cases m' <;> simp [boolExamplePostCond_apply]
  have hpJoint : ∀ m m' i i' : Bool,
      boolExamplePostJoint m m' i i' = boolExamplePost m i * boolExamplePostCond m m' i i' :=
    boolExamplePostJoint_eq_mul_cond
  have hqJoint : ∀ i i' : Bool,
      boolExamplePriorJoint i i' = boolExamplePrior i * boolExamplePriorCond i i' :=
    fun i i' ↦ by
      rw [boolExamplePriorJoint_apply, boolExamplePrior_apply, boolExamplePriorCond_apply]
      norm_num
  have hFull : ∀ i i' m m' : Bool,
      boolExampleFullJoint i i' m m' = boolExamplePhiJoint m m' * boolExamplePostJoint m m' i i' :=
    boolExampleFullJoint_apply
  exact ensemblePragmaticInfo_chain_rule hφ hp hq hpCond hqCond hpCondSum hpJoint hqJoint hFull

end WorkedBooleanExample

/-! ### Pragmatic independence of message ensembles -/

section PragmaticIndependence

variable {M M' Ω Ω' : Type*}

/-- Two message ensembles $\mathcal{M}$ and $\mathcal{M}'$ acting on $\Delta$ and $\Delta'$ are
**pragmatically independent** when
$\Phi_{\Delta, \Delta'}(\mathcal{M}, \mathcal{M}'; \Omega, \Omega') =
\Phi_\Delta(\mathcal{M}; \Omega) + \Phi_{\Delta'}(\mathcal{M}'; \Omega')$. -/
def ArePragmaticallyIndependent [Fintype M] [Fintype M'] [Fintype Ω] [Fintype Ω']
    (φJoint : M → M' → ℝ) (pJoint : M → M' → Ω → Ω' → ℝ) (qJoint : Ω → Ω' → ℝ)
    (φ : M → ℝ) (p : M → Ω → ℝ) (q : Ω → ℝ)
    (φ' : M' → ℝ) (p' : M' → Ω' → ℝ) (q' : Ω' → ℝ) : Prop :=
  jointEnsemblePragmaticInfo φJoint pJoint qJoint =
    ensemblePragmaticInfo φ p q + ensemblePragmaticInfo φ' p' q'

/-- Definitional unfolding of `ArePragmaticallyIndependent`. -/
lemma arePragmaticallyIndependent_def [Fintype M] [Fintype M'] [Fintype Ω] [Fintype Ω']
    (φJoint : M → M' → ℝ) (pJoint : M → M' → Ω → Ω' → ℝ) (qJoint : Ω → Ω' → ℝ)
    (φ : M → ℝ) (p : M → Ω → ℝ) (q : Ω → ℝ)
    (φ' : M' → ℝ) (p' : M' → Ω' → ℝ) (q' : Ω' → ℝ) :
    ArePragmaticallyIndependent φJoint pJoint qJoint φ p q φ' p' q' =
      (jointEnsemblePragmaticInfo φJoint pJoint qJoint =
        ensemblePragmaticInfo φ p q + ensemblePragmaticInfo φ' p' q') := by rfl

/-- Equivalence characterization of `ArePragmaticallyIndependent`. -/
@[simp, grind =] lemma arePragmaticallyIndependent_iff
    [Fintype M] [Fintype M'] [Fintype Ω] [Fintype Ω']
    (φJoint : M → M' → ℝ) (pJoint : M → M' → Ω → Ω' → ℝ) (qJoint : Ω → Ω' → ℝ)
    (φ : M → ℝ) (p : M → Ω → ℝ) (q : Ω → ℝ)
    (φ' : M' → ℝ) (p' : M' → Ω' → ℝ) (q' : Ω' → ℝ) :
    ArePragmaticallyIndependent φJoint pJoint qJoint φ p q φ' p' q' ↔
      jointEnsemblePragmaticInfo φJoint pJoint qJoint =
        ensemblePragmaticInfo φ p q + ensemblePragmaticInfo φ' p' q' := by rfl

/-- **Message-weight factorization from full-joint product**: summing
$p_{i, i', m, m'} = (\varphi_m p_{i | m})(\varphi'_{m'} p'_{i' | m'})$ over $(i, i')$ gives
$\varphi_{m, m'} = \varphi_m \varphi'_{m'}$. -/
theorem phiJoint_eq_mul_of_fullJoint_prod [Fintype Ω] [Fintype Ω']
    {φJoint : M → M' → ℝ} {pJoint : M → M' → Ω → Ω' → ℝ}
    {φ : M → ℝ} {p : M → Ω → ℝ} {φ' : M' → ℝ} {p' : M' → Ω' → ℝ}
    {fullJoint : Ω → Ω' → M → M' → ℝ}
    (hpSum : ∀ m, ∑ i : Ω, p m i = 1) (hp'Sum : ∀ m', ∑ i' : Ω', p' m' i' = 1)
    (hpJointSum : ∀ m m', ∑ i : Ω, ∑ i' : Ω', pJoint m m' i i' = 1)
    (hFull : ∀ i i' m m', fullJoint i i' m m' = φJoint m m' * pJoint m m' i i')
    (hProd : ∀ i i' m m', fullJoint i i' m m' = (φ m * p m i) * (φ' m' * p' m' i'))
    (m : M) (m' : M') : φJoint m m' = φ m * φ' m' := by
  calc φJoint m m'
      = φJoint m m' * ∑ i : Ω, ∑ i' : Ω', pJoint m m' i i' := by
        rw [hpJointSum m m', mul_one]
    _ = ∑ i : Ω, ∑ i' : Ω', fullJoint i i' m m' := by simp_rw [Finset.mul_sum, hFull]
    _ = ∑ i : Ω, ∑ i' : Ω', (φ m * p m i) * (φ' m' * p' m' i') := by simp_rw [hProd]
    _ = (φ m * ∑ i : Ω, p m i) * (φ' m' * ∑ i' : Ω', p' m' i') := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rw [← Finset.mul_sum]
    _ = φ m * φ' m' := by rw [hpSum m, hp'Sum m', mul_one, mul_one]

/-- **Conditional-posterior factorization from full-joint product**: whenever $\varphi_m \ne 0$
and $\varphi'_{m'} \ne 0$, $p_{i, i' | m, m'} = p_{i | m} p'_{i' | m'}$. -/
theorem pJoint_eq_mul_of_fullJoint_prod [Fintype Ω] [Fintype Ω']
    {φJoint : M → M' → ℝ} {pJoint : M → M' → Ω → Ω' → ℝ}
    {φ : M → ℝ} {p : M → Ω → ℝ} {φ' : M' → ℝ} {p' : M' → Ω' → ℝ}
    {fullJoint : Ω → Ω' → M → M' → ℝ}
    (hpSum : ∀ m, ∑ i : Ω, p m i = 1) (hp'Sum : ∀ m', ∑ i' : Ω', p' m' i' = 1)
    (hpJointSum : ∀ m m', ∑ i : Ω, ∑ i' : Ω', pJoint m m' i i' = 1)
    (hFull : ∀ i i' m m', fullJoint i i' m m' = φJoint m m' * pJoint m m' i i')
    (hProd : ∀ i i' m m', fullJoint i i' m m' = (φ m * p m i) * (φ' m' * p' m' i'))
    {m : M} {m' : M'} (hφm : φ m ≠ 0) (hφ'm' : φ' m' ≠ 0) (i : Ω) (i' : Ω') :
    pJoint m m' i i' = p m i * p' m' i' := by
  have hφJoint := phiJoint_eq_mul_of_fullJoint_prod hpSum hp'Sum hpJointSum hFull hProd m m'
  apply mul_left_cancel₀ (mul_ne_zero hφm hφ'm')
  calc (φ m * φ' m') * pJoint m m' i i'
      = φJoint m m' * pJoint m m' i i' := by rw [hφJoint]
    _ = fullJoint i i' m m' := (hFull i i' m m').symm
    _ = (φ m * p m i) * (φ' m' * p' m' i') := hProd i i' m m'
    _ = (φ m * φ' m') * (p m i * p' m' i') := by ring

/-- **Additivity of pragmatic information from full-joint product factorization**: if
$q_{i, i'} = q_i q'_{i'}$ and
$p_{i, i', m, m'} = (\varphi_m p_{i | m})(\varphi'_{m'} p'_{i' | m'})$
with normalized distributions, then $\mathcal{M}$ and $\mathcal{M}'$ are pragmatically
independent. -/
theorem arePragmaticallyIndependent_of_fullJoint_prod
    [Fintype M] [Fintype M'] [Fintype Ω] [Fintype Ω']
    {φJoint : M → M' → ℝ} {pJoint : M → M' → Ω → Ω' → ℝ} {qJoint : Ω → Ω' → ℝ}
    {φ : M → ℝ} {p : M → Ω → ℝ} {q : Ω → ℝ}
    {φ' : M' → ℝ} {p' : M' → Ω' → ℝ} {q' : Ω' → ℝ}
    {fullJoint : Ω → Ω' → M → M' → ℝ}
    (hq : ∀ i, 0 < q i) (hq' : ∀ i', 0 < q' i')
    (hqJoint : ∀ i i', qJoint i i' = q i * q' i')
    (hp : ∀ m i, 0 ≤ p m i) (hp' : ∀ m' i', 0 ≤ p' m' i')
    (hpSum : ∀ m, ∑ i : Ω, p m i = 1) (hp'Sum : ∀ m', ∑ i' : Ω', p' m' i' = 1)
    (hpJointSum : ∀ m m', ∑ i : Ω, ∑ i' : Ω', pJoint m m' i i' = 1)
    (hφSum : ∑ m : M, φ m = 1) (hφ'Sum : ∑ m' : M', φ' m' = 1)
    (hFull : ∀ i i' m m', fullJoint i i' m m' = φJoint m m' * pJoint m m' i i')
    (hProd : ∀ i i' m m', fullJoint i i' m m' = (φ m * p m i) * (φ' m' * p' m' i')) :
    ArePragmaticallyIndependent φJoint pJoint qJoint φ p q φ' p' q' := by
  rw [arePragmaticallyIndependent_iff, jointEnsemblePragmaticInfo_eq_sum_pragmaticInfo]
  have hterm : ∀ m m',
      φJoint m m' *
          pragmaticInfo (fun x : Ω × Ω' ↦ pJoint m m' x.1 x.2)
            (fun x : Ω × Ω' ↦ qJoint x.1 x.2) =
        (φ m * φ' m') * (pragmaticInfo (p m) q + pragmaticInfo (p' m') q') := fun m m' ↦ by
    have hφJoint := phiJoint_eq_mul_of_fullJoint_prod hpSum hp'Sum hpJointSum hFull hProd m m'
    by_cases hφm : φ m = 0
    · simp [hφJoint, hφm]
    · by_cases hφ'm' : φ' m' = 0
      · simp [hφJoint, hφ'm']
      · have hadd := pragmaticInfo_add_of_indep
          (pJoint := fun x : Ω × Ω' ↦ pJoint m m' x.1 x.2)
          (qJoint := fun x : Ω × Ω' ↦ qJoint x.1 x.2)
          (hp m) hq (hp' m') hq' (hpSum m) (hp'Sum m')
          (pJoint_eq_mul_of_fullJoint_prod hpSum hp'Sum hpJointSum hFull hProd hφm hφ'm') hqJoint
        rw [hφJoint, hadd]
  simp_rw [hterm, mul_add, Finset.sum_add_distrib, ensemblePragmaticInfo_def]
  congr 1
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hrow : ∀ m' : M',
        φ m * φ' m' * pragmaticInfo (p m) q = φ' m' * (φ m * pragmaticInfo (p m) q) :=
      fun _ ↦ by ring
    simp_rw [hrow, ← Finset.sum_mul, hφ'Sum, one_mul]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    have hcol : ∀ m : M,
        φ m * φ' m' * pragmaticInfo (p' m') q' = φ m * (φ' m' * pragmaticInfo (p' m') q') :=
      fun _ ↦ by ring
    simp_rw [hcol, ← Finset.sum_mul, hφSum, one_mul]

/-- **Additivity of pragmatic information under direct product factorization**: when
$\varphi_{m, m'} = \varphi_m \varphi'_{m'}$, $p_{i, i' | m, m'} = p_{i | m} p'_{i' | m'}$, and
$q_{i, i'} = q_i q'_{i'}$, $\mathcal{M}$ and $\mathcal{M}'$ are pragmatically independent. -/
theorem arePragmaticallyIndependent_of_product
    [Fintype M] [Fintype M'] [Fintype Ω] [Fintype Ω']
    {φJoint : M → M' → ℝ} {pJoint : M → M' → Ω → Ω' → ℝ} {qJoint : Ω → Ω' → ℝ}
    {φ : M → ℝ} {p : M → Ω → ℝ} {q : Ω → ℝ}
    {φ' : M' → ℝ} {p' : M' → Ω' → ℝ} {q' : Ω' → ℝ}
    (hq : ∀ i, 0 < q i) (hq' : ∀ i', 0 < q' i')
    (hqJoint : ∀ i i', qJoint i i' = q i * q' i')
    (hp : ∀ m i, 0 ≤ p m i) (hp' : ∀ m' i', 0 ≤ p' m' i')
    (hpSum : ∀ m, ∑ i : Ω, p m i = 1) (hp'Sum : ∀ m', ∑ i' : Ω', p' m' i' = 1)
    (hφSum : ∑ m : M, φ m = 1) (hφ'Sum : ∑ m' : M', φ' m' = 1)
    (hφJoint : ∀ m m', φJoint m m' = φ m * φ' m')
    (hpJoint : ∀ m m' i i', pJoint m m' i i' = p m i * p' m' i') :
    ArePragmaticallyIndependent φJoint pJoint qJoint φ p q φ' p' q' := by
  have hpJointSum : ∀ m m', ∑ i : Ω, ∑ i' : Ω', pJoint m m' i i' = 1 := fun m m' ↦ by
    simp_rw [hpJoint m m', ← Finset.mul_sum, hp'Sum m', mul_one, hpSum m]
  exact arePragmaticallyIndependent_of_fullJoint_prod hq hq' hqJoint hp hp' hpSum hp'Sum
    hpJointSum hφSum hφ'Sum (fun _ _ _ _ ↦ rfl) fun i i' m m' ↦ by
      rw [hφJoint m m', hpJoint m m' i i']; ring

/-- **Non-necessity of full-joint factorization**: if the chain-rule hypotheses hold,
$\mathbf{p}'_{m'} = \mathbf{q}'$ for all $m'$, and $p'_{i' | i, m, m'} = q'_{i' | i}$, then
$\mathcal{M}$ and $\mathcal{M}'$ are pragmatically independent even without product factorization.
-/
theorem arePragmaticallyIndependent_of_uninformative_right
    [Fintype M] [Fintype M'] [Fintype Ω] [Fintype Ω']
    {φ : M → ℝ} {φJoint : M → M' → ℝ} {p : M → Ω → ℝ} {q : Ω → ℝ}
    {pCond : M → M' → Ω → Ω' → ℝ} {qCond : Ω → Ω' → ℝ}
    {pJoint : M → M' → Ω → Ω' → ℝ} {qJoint : Ω → Ω' → ℝ}
    {fullJoint : Ω → Ω' → M → M' → ℝ}
    {φ' : M' → ℝ} {p' : M' → Ω' → ℝ} {q' : Ω' → ℝ}
    (hφ : ∀ m, φ m = ∑ m' : M', φJoint m m')
    (hp : ∀ m i, 0 ≤ p m i) (hq : ∀ i, 0 < q i)
    (hpCond : ∀ m m' i i', 0 ≤ pCond m m' i i') (hqCond : ∀ i i', 0 < qCond i i')
    (hpCondSum : ∀ m m' i, ∑ i' : Ω', pCond m m' i i' = 1)
    (hpJoint : ∀ m m' i i', pJoint m m' i i' = p m i * pCond m m' i i')
    (hqJoint : ∀ i i', qJoint i i' = q i * qCond i i')
    (hFull : ∀ i i' m m', fullJoint i i' m m' = φJoint m m' * pJoint m m' i i')
    (hp' : ∀ m', p' m' = q')
    (hpCond_eq : ∀ m m' i i', pCond m m' i i' = qCond i i') :
    ArePragmaticallyIndependent φJoint pJoint qJoint φ p q φ' p' q' := by
  have hchain := ensemblePragmaticInfo_chain_rule hφ hp hq hpCond hqCond hpCondSum hpJoint
    hqJoint hFull
  have hcond_zero : condEnsemblePragmaticInfo fullJoint pCond qCond = 0 := by
    rw [condEnsemblePragmaticInfo_def]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun i' _ ↦
      Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun m' _ ↦ ?_
    rw [hpCond_eq m m' i i', div_self (hqCond i i').ne', Real.logb_one, mul_zero]
  have hright_zero : ensemblePragmaticInfo φ' p' q' = 0 := by
    rw [ensemblePragmaticInfo_def]
    exact Finset.sum_eq_zero fun m' _ ↦ by rw [hp' m', pragmaticInfo_self, mul_zero]
  rw [arePragmaticallyIndependent_iff, hchain, hcond_zero, hright_zero, add_zero]

/-- **Concrete `Bool` witness of pragmatic independence without product factorization**: strictly
correlated messages ($\varphi_{m, m'} = \frac{1}{2} \mathbf{1}_{m = m'} \ne
\varphi_m \varphi'_{m'}$) with $\Phi_\Delta > 0$ and $\mathbf{p}'_{m'} = \mathbf{q}'$ are
pragmatically independent. -/
theorem exists_bool_arePragmaticallyIndependent_not_product_msgDist :
    ∃ (φJoint : Bool → Bool → ℝ) (pJoint : Bool → Bool → Bool → Bool → ℝ)
      (qJoint : Bool → Bool → ℝ) (φ : Bool → ℝ) (p : Bool → Bool → ℝ) (q : Bool → ℝ)
      (φ' : Bool → ℝ) (p' : Bool → Bool → ℝ) (q' : Bool → ℝ),
      (∀ m m', 0 ≤ φJoint m m') ∧ (∑ m, ∑ m', φJoint m m' = 1) ∧
      (∀ m, φ m = ∑ m', φJoint m m') ∧ (∀ m', φ' m' = ∑ m, φJoint m m') ∧
      (∀ m m' i i', 0 ≤ pJoint m m' i i') ∧ (∀ m m', ∑ i, ∑ i', pJoint m m' i i' = 1) ∧
      (∀ i i', 0 < qJoint i i') ∧ (∑ i, ∑ i', qJoint i i' = 1) ∧
      (∀ m i, 0 ≤ p m i) ∧ (∀ m, ∑ i, p m i = 1) ∧
      (∀ i, 0 < q i) ∧ (∑ i, q i = 1) ∧
      (∀ m' i', 0 ≤ p' m' i') ∧ (∀ m', ∑ i', p' m' i' = 1) ∧
      (∀ i', 0 < q' i') ∧ (∑ i', q' i' = 1) ∧
      (∃ m m', φJoint m m' ≠ φ m * φ' m') ∧
      0 < ensemblePragmaticInfo φ p q ∧ (∀ m', p' m' = q') ∧
      ArePragmaticallyIndependent φJoint pJoint qJoint φ p q φ' p' q' := by
  let φJoint : Bool → Bool → ℝ := fun m m' ↦ if m = m' then 1 / 2 else 0
  let φ : Bool → ℝ := fun _ ↦ 1 / 2; let φ' : Bool → ℝ := fun _ ↦ 1 / 2
  let q : Bool → ℝ := fun _ ↦ 1 / 2; let q' : Bool → ℝ := fun _ ↦ 1 / 2
  let qCond : Bool → Bool → ℝ := fun _ _ ↦ 1 / 2; let qJoint : Bool → Bool → ℝ := fun _ _ ↦ 1 / 4
  let p : Bool → Bool → ℝ := fun m i ↦ unitDist m i; let p' : Bool → Bool → ℝ := fun _ i' ↦ q' i'
  let pCond : Bool → Bool → Bool → Bool → ℝ := fun _ _ i i' ↦ qCond i i'
  let pJoint : Bool → Bool → Bool → Bool → ℝ := fun m m' i i' ↦ p m i * pCond m m' i i'
  let fullJoint : Bool → Bool → Bool → Bool → ℝ := fun i i' m m' ↦ φJoint m m' * pJoint m m' i i'
  have hφ : ∀ m : Bool, φ m = ∑ m' : Bool, φJoint m m' := fun m ↦ by
    cases m <;> simp [φ, φJoint]
  have hφ' : ∀ m' : Bool, φ' m' = ∑ m : Bool, φJoint m m' := fun m' ↦ by
    cases m' <;> simp [φ', φJoint]
  have hq : ∀ i : Bool, 0 < q i := fun _ ↦ by dsimp [q]; norm_num
  have hq' : ∀ i' : Bool, 0 < q' i' := fun _ ↦ by dsimp [q']; norm_num
  have hq'Sum : ∑ i' : Bool, q' i' = 1 := by rw [Fintype.sum_bool]; dsimp [q']; norm_num
  have hqCond : ∀ i i' : Bool, 0 < qCond i i' := fun _ _ ↦ by dsimp [qCond]; norm_num
  have hpCondSum : ∀ m m' i : Bool, ∑ i' : Bool, pCond m m' i i' = 1 := fun _ _ _ ↦ by
    rw [Fintype.sum_bool]; dsimp [pCond, qCond]; norm_num
  have hInfoPos : 0 < ensemblePragmaticInfo φ p q := by
    rw [show p = fun m ↦ unitDist m from rfl,
      ensemblePragmaticInfo_unitDist φ (fun m ↦ m) fun m ↦ hq m]
    simp only [Fintype.sum_bool, φ, q, show (1 / 2 : ℝ) = 2⁻¹ by norm_num,
      Real.logb_inv, logb_two_two]; norm_num
  have hIndep := arePragmaticallyIndependent_of_uninformative_right
    (φ := φ) (φJoint := φJoint) (p := p) (q := q) (pCond := pCond) (qCond := qCond)
    (pJoint := pJoint) (qJoint := qJoint) (fullJoint := fullJoint)
    (φ' := φ') (p' := p') (q' := q')
    hφ unitDist_nonneg hq (fun _ _ i i' ↦ (hqCond i i').le) hqCond hpCondSum
    (fun _ _ _ _ ↦ rfl) (fun _ _ ↦ by dsimp [qJoint, q, qCond]; norm_num)
    (fun _ _ _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
  refine ⟨φJoint, pJoint, qJoint, φ, p, q, φ', p', q',
    fun _ _ ↦ by dsimp [φJoint]; split_ifs <;> norm_num,
    by simp only [Fintype.sum_bool, φJoint, ↓reduceIte]; norm_num, hφ, hφ',
    fun m m' i i' ↦ mul_nonneg (unitDist_nonneg m i) (hqCond i i').le,
    fun m m' ↦ by simp_rw [pJoint, p, ← Finset.mul_sum, hpCondSum m m', mul_one, sum_unitDist m],
    fun _ _ ↦ by dsimp [qJoint]; norm_num, by simp only [Fintype.sum_bool, qJoint]; norm_num,
    unitDist_nonneg, sum_unitDist, hq, by rw [Fintype.sum_bool]; dsimp [q]; norm_num,
    fun _ i' ↦ (hq' i').le, fun _ ↦ hq'Sum, hq', hq'Sum,
    ⟨true, false, by simp [φJoint, φ, φ']⟩, hInfoPos, fun _ ↦ rfl, hIndep⟩

/-- **Counterexample showing marginal uninformativeness is insufficient for pragmatic
independence**: on `Bool`, an XOR one-time-pad joint posterior $p_{i, i' | m, m'} =
\mathbf{1}_{i = m \land i' = m \oplus m'}$ with uniform independent messages and priors has
marginal posterior $\mathbf{p}'_{m'} = \mathbf{q}'$ and
$D_{\Delta'}(\mathbf{p}'_{m'} \Vert \mathbf{q}') = 0$ for every $m'$, hence
$\Phi_{\Delta'}(\mathcal{M}'; \Omega') = 0$, while
$\Phi_{\Delta, \Delta'}(\mathcal{M}, \mathcal{M}'; \Omega, \Omega') = 2 \ne 1 + 0 =
\Phi_\Delta(\mathcal{M}; \Omega) + \Phi_{\Delta'}(\mathcal{M}'; \Omega')$. -/
theorem exists_bool_not_arePragmaticallyIndependent_of_uninformative_right_marginal :
    ∃ (φJoint : Bool → Bool → ℝ) (pJoint : Bool → Bool → Bool → Bool → ℝ)
      (qJoint : Bool → Bool → ℝ) (φ : Bool → ℝ) (p : Bool → Bool → ℝ) (q : Bool → ℝ)
      (φ' : Bool → ℝ) (p' : Bool → Bool → ℝ) (q' : Bool → ℝ)
      (fullJoint : Bool → Bool → Bool → Bool → ℝ),
      (∀ m m', 0 ≤ φJoint m m') ∧ (∑ m, ∑ m', φJoint m m' = 1) ∧
      (∀ m m', φJoint m m' = φ m * φ' m') ∧
      (∀ m, 0 < φ m) ∧ (∑ m, φ m = 1) ∧ (∀ m', 0 < φ' m') ∧ (∑ m', φ' m' = 1) ∧
      (∀ m, φ m = ∑ m', φJoint m m') ∧ (∀ m', φ' m' = ∑ m, φJoint m m') ∧
      (∀ m m' i i', 0 ≤ pJoint m m' i i') ∧ (∀ m m', ∑ i, ∑ i', pJoint m m' i i' = 1) ∧
      (∀ i i', 0 < qJoint i i') ∧ (∑ i, ∑ i', qJoint i i' = 1) ∧
      (∀ i i', qJoint i i' = q i * q' i') ∧
      (∀ m i, 0 ≤ p m i) ∧ (∀ m, ∑ i, p m i = 1) ∧ (∀ i, 0 < q i) ∧ (∑ i, q i = 1) ∧
      (∀ i i' m m', fullJoint i i' m m' = φJoint m m' * pJoint m m' i i') ∧
      (∀ m i, p m i = (∑ m', ∑ i', fullJoint i i' m m') / φ m) ∧
      (∀ m' i', p' m' i' = (∑ m, ∑ i, fullJoint i i' m m') / φ' m') ∧
      (∀ m' i', 0 ≤ p' m' i') ∧ (∀ m', ∑ i', p' m' i' = 1) ∧
      (∀ i', 0 < q' i') ∧ (∑ i', q' i' = 1) ∧
      (∀ m', p' m' = q') ∧ (∀ m', pragmaticInfo (p' m') q' = 0) ∧
      jointEnsemblePragmaticInfo φJoint pJoint qJoint = 2 ∧
      ensemblePragmaticInfo φ p q = 1 ∧
      ensemblePragmaticInfo φ' p' q' = 0 ∧
      ¬ArePragmaticallyIndependent φJoint pJoint qJoint φ p q φ' p' q' := by
  let φJoint : Bool → Bool → ℝ := fun _ _ ↦ 1 / 4
  let φ : Bool → ℝ := fun _ ↦ 1 / 2
  let φ' : Bool → ℝ := fun _ ↦ 1 / 2
  let q : Bool → ℝ := fun _ ↦ 1 / 2
  let q' : Bool → ℝ := fun _ ↦ 1 / 2
  let qJoint : Bool → Bool → ℝ := fun _ _ ↦ 1 / 4
  let p : Bool → Bool → ℝ := fun m i ↦ unitDist m i
  let pJoint : Bool → Bool → Bool → Bool → ℝ :=
    fun m m' i i' ↦ if i = m ∧ i' = xor m m' then 1 else 0
  let fullJoint : Bool → Bool → Bool → Bool → ℝ :=
    fun i i' m m' ↦ φJoint m m' * pJoint m m' i i'
  let p' : Bool → Bool → ℝ :=
    fun m' i' ↦ (∑ m : Bool, ∑ i : Bool, fullJoint i i' m m') / φ' m'
  have hpJoint_sum : ∀ m m' : Bool, ∑ i : Bool, ∑ i' : Bool, pJoint m m' i i' = 1 :=
    fun m m' ↦ by
      rw [Finset.sum_eq_single m (fun i _ hi ↦ Finset.sum_eq_zero fun i' _ ↦ by
          simp [pJoint, hi]) (fun hm ↦ False.elim (hm (Finset.mem_univ m))),
        Finset.sum_eq_single (xor m m') (fun i' _ hi' ↦ by simp [pJoint, hi'])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simp [pJoint]
  have hp_eq : ∀ m i : Bool, p m i = (∑ m' : Bool, ∑ i' : Bool, fullJoint i i' m m') / φ m :=
    fun m i ↦ by
      by_cases him : i = m
      · subst him
        have hinner : ∀ m' : Bool, ∑ i' : Bool, fullJoint i i' i m' = 1 / 4 := fun m' ↦ by
          rw [Finset.sum_eq_single (xor i m')
            (fun i' _ hi' ↦ by simp [fullJoint, pJoint, hi'])
            (fun h ↦ False.elim (h (Finset.mem_univ _)))]
          simp [fullJoint, φJoint, pJoint]
        simp_rw [hinner, Fintype.sum_bool]
        dsimp [p, φ]
        rw [unitDist_self]
        norm_num
      · have hzero : ∀ m' i' : Bool, fullJoint i i' m m' = 0 := fun m' i' ↦ by
          simp [fullJoint, pJoint, him]
        simp [p, unitDist_apply, him, hzero]
  have hp'_eq_q' : ∀ m' : Bool, p' m' = q' := fun m' ↦ by
    ext i'
    have hinner : ∀ m : Bool,
        ∑ i : Bool, fullJoint i i' m m' = if i' = xor m m' then 1 / 4 else 0 := fun m ↦ by
      rw [Finset.sum_eq_single m
        (fun i _ hi ↦ by simp [fullJoint, pJoint, hi])
        (fun h ↦ False.elim (h (Finset.mem_univ m)))]
      simp [fullJoint, φJoint, pJoint]
    change (∑ m : Bool, ∑ i : Bool, fullJoint i i' m m') / φ' m' = 1 / 2
    simp_rw [hinner]
    rw [Fintype.sum_bool, show φ' m' = 1 / 2 from rfl]
    cases m' <;> cases i' <;>
      simp only [Bool.false_xor, Bool.true_xor, Bool.false_eq_true, Bool.true_eq_false,
        ↓reduceIte] <;> norm_num
  have hp'_prag : ∀ m' : Bool, pragmaticInfo (p' m') q' = 0 := fun m' ↦ by
    rw [hp'_eq_q' m', pragmaticInfo_self]
  have hjoint_val : jointEnsemblePragmaticInfo φJoint pJoint qJoint = 2 := by
    have hpJoint_unit : ∀ m m' : Bool,
        (fun x : Bool × Bool ↦ pJoint m m' x.1 x.2) = unitDist (m, xor m m') := fun m m' ↦ by
      ext ⟨i, i'⟩
      simp [pJoint, unitDist_apply, Prod.ext_iff]
    rw [jointEnsemblePragmaticInfo_eq_sum_pragmaticInfo]
    have hterm : ∀ m m' : Bool,
        φJoint m m' *
            pragmaticInfo (fun x : Bool × Bool ↦ pJoint m m' x.1 x.2)
              (fun x : Bool × Bool ↦ qJoint x.1 x.2) = 1 / 2 := fun m m' ↦ by
      rw [hpJoint_unit m m',
        pragmaticInfo_unitDist (m, xor m m') (show 0 < qJoint m (xor m m') by
          dsimp [qJoint]; norm_num)]
      dsimp [φJoint, qJoint]
      rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, Real.logb_inv, neg_neg, logb_two_four]
      norm_num
    simp_rw [hterm, Fintype.sum_bool]
    norm_num
  have hleft_val : ensemblePragmaticInfo φ p q = 1 := by
    rw [show p = fun m ↦ unitDist m from rfl,
      ensemblePragmaticInfo_unitDist φ (fun m ↦ m) (fun _ ↦ by dsimp [q]; norm_num)]
    simp only [Fintype.sum_bool, φ, q, show (1 / 2 : ℝ) = 2⁻¹ by norm_num,
      Real.logb_inv, logb_two_two]
    norm_num
  have hright_val : ensemblePragmaticInfo φ' p' q' = 0 := by
    rw [ensemblePragmaticInfo_def]
    exact Finset.sum_eq_zero fun m' _ ↦ by rw [hp'_prag m', mul_zero]
  have hnot_indep : ¬ArePragmaticallyIndependent φJoint pJoint qJoint φ p q φ' p' q' := by
    rw [arePragmaticallyIndependent_iff, hjoint_val, hleft_val, hright_val]
    norm_num
  refine ⟨φJoint, pJoint, qJoint, φ, p, q, φ', p', q', fullJoint,
    fun _ _ ↦ by dsimp [φJoint]; norm_num,
    by simp only [Fintype.sum_bool, φJoint]; norm_num,
    fun _ _ ↦ by dsimp [φJoint, φ, φ']; norm_num,
    fun _ ↦ by dsimp [φ]; norm_num,
    by simp only [Fintype.sum_bool, φ]; norm_num,
    fun _ ↦ by dsimp [φ']; norm_num,
    by simp only [Fintype.sum_bool, φ']; norm_num,
    fun _ ↦ by simp only [Fintype.sum_bool, φ, φJoint]; norm_num,
    fun _ ↦ by simp only [Fintype.sum_bool, φ', φJoint]; norm_num,
    fun _ _ _ _ ↦ by dsimp [pJoint]; split_ifs <;> norm_num,
    hpJoint_sum,
    fun _ _ ↦ by dsimp [qJoint]; norm_num,
    by simp only [Fintype.sum_bool, qJoint]; norm_num,
    fun _ _ ↦ by dsimp [qJoint, q, q']; norm_num,
    unitDist_nonneg, sum_unitDist,
    fun _ ↦ by dsimp [q]; norm_num,
    by simp only [Fintype.sum_bool, q]; norm_num,
    fun _ _ _ _ ↦ rfl, hp_eq, fun _ _ ↦ rfl,
    fun m' i' ↦ by rw [hp'_eq_q' m']; dsimp [q']; norm_num,
    fun m' ↦ by simp_rw [hp'_eq_q' m', Fintype.sum_bool, q']; norm_num,
    fun _ ↦ by dsimp [q']; norm_num,
    by simp only [Fintype.sum_bool, q']; norm_num,
    hp'_eq_q', hp'_prag, hjoint_val, hleft_val, hright_val, hnot_indep⟩

/-- **Non-sufficiency of probabilistic independence**: in the worked Boolean example, messages $M$
and $M'$ are probabilistically independent (`boolExample_prob_indep`), yet they are not
pragmatically independent because $2 \ne 1 + 3/4$. -/
theorem not_arePragmaticallyIndependent_boolExample :
    ¬ArePragmaticallyIndependent
      boolExamplePhiJoint boolExamplePostJoint boolExamplePriorJoint
      boolExamplePhi boolExamplePost boolExamplePrior
      boolExamplePhi' boolExamplePost' boolExamplePrior' := by
  rw [arePragmaticallyIndependent_iff, jointEnsemblePragmaticInfo_boolExample,
    ensemblePragmaticInfo_boolExample_M, ensemblePragmaticInfo_boolExample_M']
  norm_num

end PragmaticIndependence

end Papers.arxiv_2403_12324

end
