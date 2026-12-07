module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fanchen Bu, Hyeonsoo Jo, Soo Yong Lee, Sungsoo Ahn, and Kijung Shin, "Tackling Prevalent
Conditions in Unsupervised Combinatorial Optimization: Cardinality, Minimum, Covering, and More",
arXiv:2405.08424 (v2), https://arxiv.org/abs/2405.08424. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Optimization.Combinatorial.PseudoBoolean.Basic
public import TauCeti.Probability.Distributions.PoissonBinomial.Basic

/-!
# Core Definitions and Probabilistic Preliminaries for UL4CO

Foundational definitions and structural API for unsupervised learning for combinatorial optimization
(UL4CO) over finite discrete decision spaces:

1. **Chosen node subsets and independent Bernoulli product distributions**: `chosenSet`,
   `bernoulliProb`, `bernoulliExp`, `bernoulliEventProb`, normalization, linearity, monotonicity,
   indicator evaluations, Poisson-binomial weight bridge `bernoulliProb_eq_poissonBinomialWeight`,
   and multilinear Möbius extension bridge `bernoulliExp_eq_evalReal_mobiusCoeff`.
2. **Binary local derandomization, entry-wise concavity, and greedy derandomization**: `localDer`,
   `IsEntrywiseConcave`, `IsDiscreteProb`, `IsGreedyLocalMin`, `GreedyDerStep`, and closure/descent
   lemmas.
3. **Non-binary categorical product distributions and local derandomization**: `isRowStochastic`,
   `catProb`, `catExp`, `catEventProb`, `localDerNonbin`, `IsEntrywiseConcaveNonbin`,
   `IsDiscreteProbNonbin`, `IsGreedyLocalMinNonbin`, `GreedyDerStepNonbin`, and categorical
   expectation and descent properties.
4. **Configuration extrema and tight upper bounds (TUB)**: `configMinVal`, `configArgMin`,
   `IsTightUB`, indicator characterization `isTightUB_indicator_iff`, scaling/addition preservation,
   and expectation lower bounds `bernoulliExp_ge_configMinVal`, `bernoulliExp_tightUB_ge`,
   `catExp_ge_configMinVal`, and `catExp_tightUB_ge`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2405_08424`:

- `chosenSet`, `bernoulliProb`,
  `bernoulliExp`, `bernoulliEventProb`: chosen node subset and
  independent Bernoulli product distribution, expectation, and event probability.
- `localDer`, `IsEntrywiseConcave`,
  `IsDiscreteProb`, `IsGreedyLocalMin`,
  `GreedyDerStep`: binary local derandomization, entry-wise concavity, discrete
  configurations, and greedy derandomization predicates.
- `isRowStochastic`, `catProb`,
  `catExp`, `catEventProb`,
  `localDerNonbin`, `IsEntrywiseConcaveNonbin`,
  `IsDiscreteProbNonbin`, `IsGreedyLocalMinNonbin`,
  `GreedyDerStepNonbin`: non-binary categorical product distributions and local
  derandomization framework.
- `configMinVal`, `configArgMin`,
  `IsTightUB`: configuration minimum value, minimizer set, and tight upper
  bounds.

## Source correspondence

Compiled LaTeX source `arXiv:2405.08424v2`:

- `020prelm.tex`: `chosenSet`,
  `bernoulliProb`, `bernoulliExp`, `bernoulliEventProb`, `localDer`, `IsEntrywiseConcave`.
- `040anlys.tex`: `configMinVal`, `configArgMin`, `IsTightUB`,
  `isTightUB_indicator_iff`, `IsDiscreteProb`, `IsGreedyLocalMin`, `GreedyDerStep`.
- `A07theor.tex`: `isRowStochastic`, `catProb`, `catExp`,
  `catEventProb`, `localDerNonbin`, `IsEntrywiseConcaveNonbin`, `IsDiscreteProbNonbin`,
  `IsGreedyLocalMinNonbin`, `GreedyDerStepNonbin`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_08424

open PaperLib

/-! ### Chosen Subset and Binary Bernoulli Product Distribution -/

section BernoulliDistribution

/-- The chosen subset $V_X := \{v \in V \mid X_v = \mathrm{true}\}$ of a binary decision vector
$X : V \to \mathrm{Bool}$. -/
def chosenSet {V : Type*} [Fintype V] (X : V → Bool) : Finset V :=
  Finset.univ.filter (fun v ↦ X v = true)

/-- Definitional unfolding of `Papers.arxiv_2405_08424.chosenSet`. -/
lemma chosenSet_def {V : Type*} [Fintype V] (X : V → Bool) :
    chosenSet X = Finset.univ.filter (fun v ↦ X v = true) := rfl

/-- A node $v \in V$ belongs to `chosenSet X` if and only if $X_v = \mathrm{true}$. -/
@[simp, grind =]
lemma mem_chosenSet_iff {V : Type*} [Fintype V] {X : V → Bool} {v : V} :
    v ∈ chosenSet X ↔ X v = true := by
  simp [chosenSet]

/-- The chosen subset of the all-`false` binary vector is empty. -/
@[simp, grind =]
lemma chosenSet_const_false {V : Type*} [Fintype V] :
    chosenSet (fun _ : V ↦ false) = ∅ := by
  ext v
  simp

/-- The chosen subset of the all-`true` binary vector is `Finset.univ`. -/
@[simp, grind =]
lemma chosenSet_const_true {V : Type*} [Fintype V] :
    chosenSet (fun _ : V ↦ true) = Finset.univ := by
  ext v
  simp

/-- Updating coordinate $i$ of $X$ to `true` inserts $i$ into `chosenSet X`. -/
lemma chosenSet_update_true {V : Type*} [Fintype V] [DecidableEq V]
    (X : V → Bool) (i : V) :
    chosenSet (Function.update X i true) = insert i (chosenSet X) := by
  ext v
  by_cases hv : v = i <;> simp [hv]

/-- Updating coordinate $i$ of $X$ to `false` erases $i$ from `chosenSet X`. -/
lemma chosenSet_update_false {V : Type*} [Fintype V] [DecidableEq V]
    (X : V → Bool) (i : V) :
    chosenSet (Function.update X i false) = (chosenSet X).erase i := by
  ext v
  by_cases hv : v = i <;> simp [hv]

/-- Independent Bernoulli product probability $\Pr_p[X] = \prod_{v \in V_X} p_v
\prod_{u \in V \setminus V_X} (1 - p_u)$ of a binary decision vector $X : V \to \mathrm{Bool}$. -/
def bernoulliProb {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → ℝ) (X : V → Bool) : ℝ :=
  (∏ v ∈ chosenSet X, p v) * ∏ u ∈ (chosenSet X)ᶜ, (1 - p u)

/-- Definitional unfolding of `Papers.arxiv_2405_08424.bernoulliProb`. -/
lemma bernoulliProb_def {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → ℝ) (X : V → Bool) :
    bernoulliProb p X =
      (∏ v ∈ chosenSet X, p v) * ∏ u ∈ (chosenSet X)ᶜ, (1 - p u) := rfl

/-- Coordinatewise product form of `bernoulliProb p X`. -/
lemma bernoulliProb_eq_prod {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → ℝ) (X : V → Bool) :
    bernoulliProb p X = ∏ v : V, if X v then p v else 1 - p v := by
  rw [bernoulliProb_def]
  have h1 : (∏ v ∈ chosenSet X, p v) =
      ∏ v ∈ chosenSet X, if X v then p v else 1 - p v := by
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    simp [mem_chosenSet_iff.mp hv]
  have h2 : (∏ u ∈ (chosenSet X)ᶜ, (1 - p u)) =
      ∏ u ∈ (chosenSet X)ᶜ, if X u then p u else 1 - p u := by
    refine Finset.prod_congr rfl fun u hu ↦ ?_
    have hu' : X u ≠ true := fun h ↦ (Finset.mem_compl.mp hu) (mem_chosenSet_iff.mpr h)
    simp [hu']
  rw [h1, h2, Finset.prod_mul_prod_compl]

/-- Nonnegativity of `bernoulliProb p X` when $p_v \in [0, 1]$ for all $v \in V$. -/
lemma bernoulliProb_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {p : V → ℝ} (hp : ∀ v, p v ∈ Set.Icc 0 1) (X : V → Bool) :
    0 ≤ bernoulliProb p X := by
  rw [bernoulliProb_def]
  exact mul_nonneg
    (Finset.prod_nonneg fun v _ ↦ (hp v).1)
    (Finset.prod_nonneg fun u _ ↦ sub_nonneg.mpr (hp u).2)

/-- Total mass of `bernoulliProb p` over $V \to \mathrm{Bool}$ equals $1$. -/
lemma sum_bernoulliProb_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → ℝ) :
    ∑ X : V → Bool, bernoulliProb p X = 1 := by
  simp_rw [bernoulliProb_eq_prod]
  rw [← Fintype.prod_sum (fun v (b : Bool) ↦ if b then p v else 1 - p v)]
  simp

/-- Evaluating `bernoulliProb` on the $\{0, 1\}$-indicator of $Y$ yields the Kronecker delta
$\mathbb{1}[X = Y]$. -/
lemma bernoulliProb_boolIndicator {V : Type*} [Fintype V] [DecidableEq V]
    (X Y : V → Bool) :
    bernoulliProb (fun v ↦ if Y v then (1 : ℝ) else 0) X = if X = Y then 1 else 0 := by
  rw [bernoulliProb_eq_prod]
  split_ifs with hXY
  · subst hXY
    refine Finset.prod_eq_one fun v _ ↦ ?_
    cases X v <;> simp
  · have hex : ∃ v : V, X v ≠ Y v := by
      by_contra! h
      exact hXY (funext h)
    obtain ⟨v, hv⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
    cases hXv : X v <;> cases hYv : Y v <;> simp_all

/-- Evaluating `bernoulliProb` after setting coordinate $i$ to $\mathbb{1}[b]$. -/
lemma bernoulliProb_update_bool {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → ℝ) (i : V) (b : Bool) (X : V → Bool) :
    bernoulliProb (Function.update p i (if b then 1 else 0)) X =
      if X i = b then
        ∏ v ∈ Finset.univ.erase i, (if X v then p v else 1 - p v)
      else 0 := by
  rw [bernoulliProb_eq_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest : (∏ v ∈ Finset.univ.erase i,
      if X v then Function.update p i (if b then 1 else 0) v
      else 1 - Function.update p i (if b then 1 else 0) v) =
      ∏ v ∈ Finset.univ.erase i, (if X v then p v else 1 - p v) := by
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
  rw [hrest, Function.update_self]
  cases X i <;> cases b <;> simp

/-- Bridge between `Papers.arxiv_2405_08424.bernoulliProb` and
`TauCeti.Probability.poissonBinomialWeight`. -/
lemma bernoulliProb_eq_poissonBinomialWeight {V : Type*} [Fintype V] [DecidableEq V]
    {p : V → ℝ} (hp : ∀ v, p v ∈ Set.Icc 0 1) (X : V → Bool) :
    bernoulliProb p X =
      (TauCeti.Probability.poissonBinomialWeight
        (fun v ↦ ⟨p v, hp v⟩) (chosenSet X) : ℝ) := by
  rw [bernoulliProb_def, TauCeti.Probability.poissonBinomialWeight_def]
  simp [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]

/-- Expectation $\mathbb{E}_{X \sim p}[g(X)] = \sum_{X \in \{0,1\}^V} \Pr_p[X] g(X)$ under the
independent Bernoulli product distribution $p : V \to \mathbb{R}$. -/
def bernoulliExp {V : Type*} [Fintype V] [DecidableEq V]
    (g : (V → Bool) → ℝ) (p : V → ℝ) : ℝ :=
  ∑ X : V → Bool, bernoulliProb p X * g X

/-- Definitional unfolding of `Papers.arxiv_2405_08424.bernoulliExp`. -/
lemma bernoulliExp_def {V : Type*} [Fintype V] [DecidableEq V]
    (g : (V → Bool) → ℝ) (p : V → ℝ) :
    bernoulliExp g p = ∑ X : V → Bool, bernoulliProb p X * g X := rfl

/-- Bernoulli expectation of the zero function is $0$. -/
@[simp, grind =]
lemma bernoulliExp_zero {V : Type*} [Fintype V] [DecidableEq V] (p : V → ℝ) :
    bernoulliExp (0 : (V → Bool) → ℝ) p = 0 := by
  simp [bernoulliExp_def]

/-- Linearity of `bernoulliExp` under pointwise addition. -/
lemma bernoulliExp_add {V : Type*} [Fintype V] [DecidableEq V]
    (g h : (V → Bool) → ℝ) (p : V → ℝ) :
    bernoulliExp (g + h) p = bernoulliExp g p + bernoulliExp h p := by
  simp [bernoulliExp_def, mul_add, Finset.sum_add_distrib]

/-- Linearity of `bernoulliExp` under pointwise subtraction. -/
lemma bernoulliExp_sub {V : Type*} [Fintype V] [DecidableEq V]
    (g h : (V → Bool) → ℝ) (p : V → ℝ) :
    bernoulliExp (g - h) p = bernoulliExp g p - bernoulliExp h p := by
  simp [bernoulliExp_def, mul_sub, Finset.sum_sub_distrib]

/-- Linearity of `bernoulliExp` under negation. -/
lemma bernoulliExp_neg {V : Type*} [Fintype V] [DecidableEq V]
    (g : (V → Bool) → ℝ) (p : V → ℝ) :
    bernoulliExp (-g) p = -bernoulliExp g p := by
  simp [bernoulliExp_def]

/-- Homogeneity of `bernoulliExp` under scalar multiplication. -/
lemma bernoulliExp_smul {V : Type*} [Fintype V] [DecidableEq V]
    (c : ℝ) (g : (V → Bool) → ℝ) (p : V → ℝ) :
    bernoulliExp (c • g) p = c * bernoulliExp g p := by
  simp [bernoulliExp_def, Finset.mul_sum, mul_left_comm]

/-- Bernoulli expectation of a constant function $c$ equals $c$. -/
lemma bernoulliExp_const {V : Type*} [Fintype V] [DecidableEq V]
    (c : ℝ) (p : V → ℝ) :
    bernoulliExp (fun _ : V → Bool ↦ c) p = c := by
  rw [bernoulliExp_def, ← Finset.sum_mul, sum_bernoulliProb_eq_one, one_mul]

/-- Nonnegativity of `bernoulliExp g p` for nonnegative $g$ and $p \in [0, 1]^V$. -/
lemma bernoulliExp_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {g : (V → Bool) → ℝ} (hg : ∀ X, 0 ≤ g X)
    {p : V → ℝ} (hp : ∀ v, p v ∈ Set.Icc 0 1) :
    0 ≤ bernoulliExp g p := by
  rw [bernoulliExp_def]
  exact Finset.sum_nonneg fun X _ ↦ mul_nonneg (bernoulliProb_nonneg hp X) (hg X)

/-- Monotonicity of `bernoulliExp` for $p \in [0, 1]^V$. -/
lemma bernoulliExp_mono {V : Type*} [Fintype V] [DecidableEq V]
    {g h : (V → Bool) → ℝ} (hgh : ∀ X, g X ≤ h X)
    {p : V → ℝ} (hp : ∀ v, p v ∈ Set.Icc 0 1) :
    bernoulliExp g p ≤ bernoulliExp h p := by
  rw [bernoulliExp_def, bernoulliExp_def]
  exact Finset.sum_le_sum fun X _ ↦
    mul_le_mul_of_nonneg_left (hgh X) (bernoulliProb_nonneg hp X)

/-- Evaluating `bernoulliExp g` on the $\{0, 1\}$-indicator of $Y$ returns $g(Y)$. -/
lemma bernoulliExp_boolIndicator {V : Type*} [Fintype V] [DecidableEq V]
    (g : (V → Bool) → ℝ) (Y : V → Bool) :
    bernoulliExp g (fun v ↦ if Y v then 1 else 0) = g Y := by
  simp [bernoulliExp_def, bernoulliProb_boolIndicator]

private lemma bernoulliExp_affine_decomp {V : Type*} [Fintype V] [DecidableEq V]
    (g : (V → Bool) → ℝ) (p : V → ℝ) (i : V) :
    bernoulliExp g p =
      (1 - p i) * bernoulliExp g (Function.update p i 0) +
        p i * bernoulliExp g (Function.update p i 1) := by
  simp only [bernoulliExp_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  have h0 : (Function.update p i (0 : ℝ)) =
      Function.update p i (if false then (1 : ℝ) else 0) := by simp
  have h1 : (Function.update p i (1 : ℝ)) =
      Function.update p i (if true then (1 : ℝ) else 0) := by simp
  rw [h0, h1, bernoulliProb_update_bool, bernoulliProb_update_bool, bernoulliProb_eq_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  cases X i <;> simp <;> ring

private lemma card_nonBool_update_lt {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → ℝ) {i : V} (hi : p i ≠ 0 ∧ p i ≠ 1) {c : ℝ} (hc : c = 0 ∨ c = 1) :
    (Finset.univ.filter (fun v ↦ Function.update p i c v ≠ 0 ∧
      Function.update p i c v ≠ 1)).card <
      (Finset.univ.filter (fun v ↦ p v ≠ 0 ∧ p v ≠ 1)).card := by
  let S := Finset.univ.filter (fun v ↦ p v ≠ 0 ∧ p v ≠ 1)
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  have hsub : Finset.univ.filter (fun v ↦ Function.update p i c v ≠ 0 ∧
      Function.update p i c v ≠ 1) ⊆ S.erase i := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have hvi : v ≠ i := by
      rintro rfl
      rcases hc with rfl | rfl <;> simp at hv
    rw [Finset.mem_erase]
    refine ⟨hvi, Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩⟩
    simpa [hvi] using hv
  calc
    (Finset.univ.filter (fun v ↦ Function.update p i c v ≠ 0 ∧
        Function.update p i c v ≠ 1)).card
      ≤ (S.erase i).card := Finset.card_le_card hsub
    _ = S.card - 1 := Finset.card_erase_of_mem hiS
    _ < S.card := Nat.sub_lt (Finset.card_pos.mpr ⟨i, hiS⟩) Nat.one_pos

private lemma bernoulliExp_eq_evalReal_mobiusCoeff_aux {V : Type*} [Fintype V] [DecidableEq V]
    (g : (V → Bool) → ℝ) :
    ∀ (k : ℕ) (p : V → ℝ),
      (Finset.univ.filter (fun v ↦ p v ≠ 0 ∧ p v ≠ 1)).card = k →
      bernoulliExp g p =
        Optimization.PseudoBoolean.evalReal
          (Optimization.PseudoBoolean.mobiusCoeff g) p := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro p hk
    let S := Finset.univ.filter (fun v ↦ p v ≠ 0 ∧ p v ≠ 1)
    change S.card = k at hk
    by_cases hS : S = ∅
    · let Y : V → Bool := fun v ↦ decide (p v = 1)
      have hpY : p = fun v ↦ if Y v then (1 : ℝ) else 0 := by
        ext v
        have hv : v ∉ S := hS ▸ Finset.notMem_empty v
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hv
        by_cases hp1 : p v = 1
        · simp [Y, hp1]
        · have hp0 : p v = 0 := by
            by_contra hne
            exact hp1 (hv hne)
          simp [Y, hp0]
      rw [hpY, bernoulliExp_boolIndicator,
        Optimization.PseudoBoolean.evalReal_boolIndicator,
        Optimization.PseudoBoolean.evalCube_mobiusCoeff]
    · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have hi_prop : p i ≠ 0 ∧ p i ≠ 1 := (Finset.mem_filter.mp hi).2
      have hcard0 : (Finset.univ.filter (fun v ↦ Function.update p i 0 v ≠ 0 ∧
          Function.update p i 0 v ≠ 1)).card < k :=
        hk ▸ card_nonBool_update_lt p hi_prop (Or.inl rfl)
      have hcard1 : (Finset.univ.filter (fun v ↦ Function.update p i 1 v ≠ 0 ∧
          Function.update p i 1 v ≠ 1)).card < k :=
        hk ▸ card_nonBool_update_lt p hi_prop (Or.inr rfl)
      have ih0 := ih _ hcard0 (Function.update p i 0) rfl
      have ih1 := ih _ hcard1 (Function.update p i 1) rfl
      rw [bernoulliExp_affine_decomp g p i,
        Optimization.PseudoBoolean.evalReal_eq_one_sub_mul_update_zero_add_mul_update_one]
      exact congrArg₂ (· + ·)
        (congrArg ((1 - p i) * ·) ih0)
        (congrArg (p i * ·) ih1)

/-- Bridge between `Papers.arxiv_2405_08424.bernoulliExp` and the multilinear extension
`Optimization.PseudoBoolean.evalReal` of the Möbius transform `mobiusCoeff g`. -/
lemma bernoulliExp_eq_evalReal_mobiusCoeff {V : Type*} [Fintype V] [DecidableEq V]
    (g : (V → Bool) → ℝ) (p : V → ℝ) :
    bernoulliExp g p =
      Optimization.PseudoBoolean.evalReal
        (Optimization.PseudoBoolean.mobiusCoeff g) p :=
  bernoulliExp_eq_evalReal_mobiusCoeff_aux g _ p rfl

/-- Event probability $\Pr_{X \sim p}[P(X)] = \sum_{X : P(X)} \Pr_p[X]$ under the independent
Bernoulli product distribution $p : V \to \mathbb{R}$. -/
def bernoulliEventProb {V : Type*} [Fintype V] [DecidableEq V]
    (P : (V → Bool) → Prop) [DecidablePred P] (p : V → ℝ) : ℝ :=
  ∑ X : V → Bool with P X, bernoulliProb p X

/-- Definitional unfolding of `Papers.arxiv_2405_08424.bernoulliEventProb`. -/
lemma bernoulliEventProb_def {V : Type*} [Fintype V] [DecidableEq V]
    (P : (V → Bool) → Prop) [DecidablePred P] (p : V → ℝ) :
    bernoulliEventProb P p = ∑ X : V → Bool with P X, bernoulliProb p X := rfl

/-- Expressing `bernoulliEventProb P p` as the Bernoulli expectation of the $\{0, 1\}$-indicator of
$P$. -/
lemma bernoulliEventProb_eq_bernoulliExp {V : Type*} [Fintype V] [DecidableEq V]
    (P : (V → Bool) → Prop) [DecidablePred P] (p : V → ℝ) :
    bernoulliEventProb P p = bernoulliExp (fun X ↦ if P X then 1 else 0) p := by
  rw [bernoulliEventProb_def, bernoulliExp_def, Finset.sum_filter]
  simp [mul_ite]

/-- Nonnegativity of `bernoulliEventProb P p` when $p \in [0, 1]^V$. -/
lemma bernoulliEventProb_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (P : (V → Bool) → Prop) [DecidablePred P]
    {p : V → ℝ} (hp : ∀ v, p v ∈ Set.Icc 0 1) :
    0 ≤ bernoulliEventProb P p := by
  rw [bernoulliEventProb_eq_bernoulliExp]
  exact bernoulliExp_nonneg (fun X ↦ by split_ifs <;> norm_num) hp

/-- Upper bound `bernoulliEventProb P p ≤ 1` when $p \in [0, 1]^V$. -/
lemma bernoulliEventProb_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (P : (V → Bool) → Prop) [DecidablePred P]
    {p : V → ℝ} (hp : ∀ v, p v ∈ Set.Icc 0 1) :
    bernoulliEventProb P p ≤ 1 := by
  rw [bernoulliEventProb_eq_bernoulliExp]
  calc
    bernoulliExp (fun X ↦ if P X then 1 else 0) p
      ≤ bernoulliExp (fun _ : V → Bool ↦ 1) p :=
        bernoulliExp_mono (fun X ↦ by split_ifs <;> norm_num) hp
    _ = 1 := bernoulliExp_const 1 p

/-- Complement rule for `bernoulliEventProb`. -/
lemma bernoulliEventProb_compl {V : Type*} [Fintype V] [DecidableEq V]
    (P : (V → Bool) → Prop) [DecidablePred P] (p : V → ℝ) :
    bernoulliEventProb (fun X ↦ ¬ P X) p = 1 - bernoulliEventProb P p := by
  rw [eq_sub_iff_add_eq, bernoulliEventProb_eq_bernoulliExp, bernoulliEventProb_eq_bernoulliExp,
    ← bernoulliExp_add]
  have hsum : (fun X ↦ if ¬ P X then (1 : ℝ) else 0) + (fun X ↦ if P X then 1 else 0) =
      fun _ : V → Bool ↦ 1 := by
    ext X
    by_cases hX : P X <;> simp [hX]
  rw [hsum, bernoulliExp_const]

/-- Monotonicity of `bernoulliEventProb` under event implication when $p \in [0, 1]^V$. -/
lemma bernoulliEventProb_mono {V : Type*} [Fintype V] [DecidableEq V]
    {P Q : (V → Bool) → Prop} [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ X, P X → Q X)
    {p : V → ℝ} (hp : ∀ v, p v ∈ Set.Icc 0 1) :
    bernoulliEventProb P p ≤ bernoulliEventProb Q p := by
  rw [bernoulliEventProb_eq_bernoulliExp, bernoulliEventProb_eq_bernoulliExp]
  refine bernoulliExp_mono (fun X ↦ ?_) hp
  by_cases hP : P X
  · simp [hP, hPQ X hP]
  · simp [hP]; split_ifs <;> norm_num

end BernoulliDistribution

/-! ### Binary Local Derandomization, Entry-Wise Concavity, and Greedy Derandomization -/

section BinaryDerandomization

/-- Local derandomization $\mathrm{der}(i, x; p)$ setting entry $i$ of $p$ to
$\mathbb{1}[x] \in \{0, 1\}$ while leaving all other entries unchanged. -/
def localDer {V : Type*} [DecidableEq V] (i : V) (x : Bool) (p : V → ℝ) : V → ℝ :=
  Function.update p i (if x then 1 else 0)

/-- Definitional unfolding of `Papers.arxiv_2405_08424.localDer`. -/
lemma localDer_def {V : Type*} [DecidableEq V] (i : V) (x : Bool) (p : V → ℝ) :
    localDer i x p = Function.update p i (if x then 1 else 0) := rfl

/-- Evaluating `localDer i x p` at the updated coordinate $i$ returns $\mathbb{1}[x]$. -/
@[simp, grind =]
lemma localDer_self {V : Type*} [DecidableEq V] (i : V) (x : Bool) (p : V → ℝ) :
    localDer i x p i = if x then 1 else 0 := by
  simp [localDer]

/-- Evaluating `localDer i x p` at any coordinate $j \neq i$ returns $p_j$. -/
lemma localDer_ne {V : Type*} [DecidableEq V] (i : V) (x : Bool) (p : V → ℝ)
    {j : V} (hji : j ≠ i) :
    localDer i x p j = p j := by
  simp [localDer, hji]

/-- Local derandomization preserves membership in $[0, 1]^V$. -/
lemma localDer_mem_Icc {V : Type*} [DecidableEq V] (i : V) (x : Bool)
    {p : V → ℝ} (hp : ∀ v, p v ∈ Set.Icc 0 1) (v : V) :
    localDer i x p v ∈ Set.Icc 0 1 := by
  by_cases hvi : v = i
  · subst hvi
    rw [localDer_self]
    cases x <;> simp
  · rw [localDer_ne i x p hvi]
    exact hp v

/-- Entry-wise concavity of a binary probabilistic objective $\tilde{f} : (V \to \mathbb{R}) \to
\mathbb{R}$: for all $p \in [0, 1]^V$ and $i \in V$,
$p_i \tilde{f}(\mathrm{der}(i, \mathrm{true}; p)) +
(1 - p_i) \tilde{f}(\mathrm{der}(i, \mathrm{false}; p)) \le \tilde{f}(p)$. -/
def IsEntrywiseConcave {V : Type*} [DecidableEq V] (ftilde : (V → ℝ) → ℝ) : Prop :=
  ∀ p : V → ℝ, (∀ v, p v ∈ Set.Icc 0 1) →
    ∀ i : V,
      p i * ftilde (localDer i true p) + (1 - p i) * ftilde (localDer i false p) ≤
        ftilde p

/-- Definitional unfolding of `Papers.arxiv_2405_08424.IsEntrywiseConcave`. -/
lemma isEntrywiseConcave_def {V : Type*} [DecidableEq V] (ftilde : (V → ℝ) → ℝ) :
    IsEntrywiseConcave ftilde ↔
      ∀ p : V → ℝ, (∀ v, p v ∈ Set.Icc 0 1) →
        ∀ i : V,
          p i * ftilde (localDer i true p) + (1 - p i) * ftilde (localDer i false p) ≤
            ftilde p :=
  Iff.rfl

/-- `Papers.arxiv_2405_08424.IsEntrywiseConcave` is closed under addition. -/
lemma IsEntrywiseConcave.add {V : Type*} [DecidableEq V]
    {ftilde gtilde : (V → ℝ) → ℝ}
    (hf : IsEntrywiseConcave ftilde) (hg : IsEntrywiseConcave gtilde) :
    IsEntrywiseConcave (ftilde + gtilde) := by
  rw [isEntrywiseConcave_def]
  intro p hp i
  simp only [Pi.add_apply]
  linarith [hf p hp i, hg p hp i]

/-- `Papers.arxiv_2405_08424.IsEntrywiseConcave` is closed under multiplication by nonnegative
scalars. -/
lemma IsEntrywiseConcave.smul_nonneg {V : Type*} [DecidableEq V]
    {c : ℝ} (hc : 0 ≤ c) {ftilde : (V → ℝ) → ℝ} (hf : IsEntrywiseConcave ftilde) :
    IsEntrywiseConcave (c • ftilde) := by
  rw [isEntrywiseConcave_def]
  intro p hp i
  simp only [Pi.smul_apply, smul_eq_mul]
  have hi := hf p hp i
  calc
    p i * (c * ftilde (localDer i true p)) + (1 - p i) * (c * ftilde (localDer i false p))
      = c * (p i * ftilde (localDer i true p) + (1 - p i) * ftilde (localDer i false p)) := by ring
    _ ≤ c * ftilde p := mul_le_mul_of_nonneg_left hi hc

/-- For an entry-wise concave function $\tilde{f}$ and $p \in [0, 1]^V$, at least one local
derandomization at coordinate $i$ does not increase $\tilde{f}$. -/
lemma IsEntrywiseConcave.min_localDer_le {V : Type*} [DecidableEq V]
    {ftilde : (V → ℝ) → ℝ} (hf : IsEntrywiseConcave ftilde)
    {p : V → ℝ} (hp : ∀ v, p v ∈ Set.Icc 0 1) (i : V) :
    min (ftilde (localDer i true p)) (ftilde (localDer i false p)) ≤ ftilde p := by
  let m := min (ftilde (localDer i true p)) (ftilde (localDer i false p))
  have h1 : m ≤ ftilde (localDer i true p) := min_le_left _ _
  have h0 : m ≤ ftilde (localDer i false p) := min_le_right _ _
  have hpi0 : 0 ≤ p i := (hp i).1
  have hpi1 : 0 ≤ 1 - p i := sub_nonneg.mpr (hp i).2
  calc
    m = p i * m + (1 - p i) * m := by ring
    _ ≤ p i * ftilde (localDer i true p) + (1 - p i) * ftilde (localDer i false p) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 hpi0) (mul_le_mul_of_nonneg_left h0 hpi1)
    _ ≤ ftilde p := hf p hp i

/-- A vector $p : V \to \mathbb{R}$ is discrete (deterministic) if $p_v \in \{0, 1\}$ for every
$v \in V$. -/
def IsDiscreteProb {V : Type*} (p : V → ℝ) : Prop :=
  ∀ v, p v = 0 ∨ p v = 1

/-- Definitional unfolding of `Papers.arxiv_2405_08424.IsDiscreteProb`. -/
lemma isDiscreteProb_def {V : Type*} (p : V → ℝ) :
    IsDiscreteProb p ↔ ∀ v, p v = 0 ∨ p v = 1 :=
  Iff.rfl

/-- Characterization of `IsDiscreteProb p` via $\{0, 1\}$-indicators of Boolean configurations. -/
lemma isDiscreteProb_iff_exists_bool {V : Type*} (p : V → ℝ) :
    IsDiscreteProb p ↔ ∃ X : V → Bool, p = fun v ↦ if X v then 1 else 0 := by
  refine ⟨fun hp ↦ ⟨fun v ↦ decide (p v = 1), funext fun v ↦ ?_⟩, ?_⟩
  · rcases hp v with h0 | h1
    · simp [h0]
    · simp [h1]
  · rintro ⟨X, rfl⟩ v
    cases X v <;> simp

/-- Every discrete probability vector $p : V \to \mathbb{R}$ lies in $[0, 1]^V$. -/
lemma isDiscreteProb_mem_Icc {V : Type*} {p : V → ℝ} (hp : IsDiscreteProb p) (v : V) :
    p v ∈ Set.Icc 0 1 := by
  rcases hp v with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Local derandomization preserves `IsDiscreteProb`. -/
lemma IsDiscreteProb.localDer {V : Type*} [DecidableEq V]
    {p : V → ℝ} (hp : IsDiscreteProb p) (i : V) (x : Bool) :
    IsDiscreteProb (localDer i x p) := by
  intro v
  by_cases hvi : v = i
  · subst hvi
    rw [localDer_self]
    cases x <;> simp
  · rw [localDer_ne i x p hvi]
    exact hp v

/-- A point $p : V \to \mathbb{R}$ is a greedy local minimum of $\tilde{f}$ if no single-coordinate
local derandomization strictly decreases $\tilde{f}$. -/
def IsGreedyLocalMin {V : Type*} [DecidableEq V]
    (ftilde : (V → ℝ) → ℝ) (p : V → ℝ) : Prop :=
  ∀ i : V, ∀ x : Bool, ftilde p ≤ ftilde (localDer i x p)

/-- Definitional unfolding of `Papers.arxiv_2405_08424.IsGreedyLocalMin`. -/
lemma isGreedyLocalMin_def {V : Type*} [DecidableEq V]
    (ftilde : (V → ℝ) → ℝ) (p : V → ℝ) :
    IsGreedyLocalMin ftilde p ↔ ∀ i : V, ∀ x : Bool, ftilde p ≤ ftilde (localDer i x p) :=
  Iff.rfl

/-- One step of greedy derandomization $p \mapsto p'$ chooses a pair
$(i, x) \in V \times \mathrm{Bool}$ minimizing $\tilde{f}(\mathrm{der}(i, x; p))$. -/
def GreedyDerStep {V : Type*} [DecidableEq V]
    (ftilde : (V → ℝ) → ℝ) (p p' : V → ℝ) : Prop :=
  ∃ i : V, ∃ x : Bool,
    p' = localDer i x p ∧ ∀ j : V, ∀ y : Bool, ftilde p' ≤ ftilde (localDer j y p)

/-- Definitional unfolding of `Papers.arxiv_2405_08424.GreedyDerStep`. -/
lemma greedyDerStep_def {V : Type*} [DecidableEq V]
    (ftilde : (V → ℝ) → ℝ) (p p' : V → ℝ) :
    GreedyDerStep ftilde p p' ↔
      ∃ i : V, ∃ x : Bool,
        p' = localDer i x p ∧ ∀ j : V, ∀ y : Bool, ftilde p' ≤ ftilde (localDer j y p) :=
  Iff.rfl

end BinaryDerandomization

/-! ### Non-Binary Categorical Product Distributions and Local Derandomization -/

section NonbinaryDerandomization

/-- A probability table $p : V \to \mathrm{Fin}\,c \to \mathbb{R}$ is row-stochastic if all
entries lie in $[0, 1]$ and each row sums to $1$. -/
def isRowStochastic {V : Type*} {c : ℕ} (p : V → Fin c → ℝ) : Prop :=
  (∀ i r, p i r ∈ Set.Icc 0 1) ∧ ∀ i, ∑ r, p i r = 1

/-- Definitional unfolding of `Papers.arxiv_2405_08424.isRowStochastic`. -/
lemma isRowStochastic_def {V : Type*} {c : ℕ} (p : V → Fin c → ℝ) :
    isRowStochastic p ↔ (∀ i r, p i r ∈ Set.Icc 0 1) ∧ ∀ i, ∑ r, p i r = 1 :=
  Iff.rfl

/-- Independent categorical product probability $\Pr_p[X] = \prod_{v \in V} p_{v, X_v}$ of a
non-binary decision vector $X : V \to \mathrm{Fin}\,c$. -/
def catProb {V : Type*} [Fintype V] {c : ℕ}
    (p : V → Fin c → ℝ) (X : V → Fin c) : ℝ :=
  ∏ v : V, p v (X v)

/-- Definitional unfolding of `Papers.arxiv_2405_08424.catProb`. -/
lemma catProb_def {V : Type*} [Fintype V] {c : ℕ}
    (p : V → Fin c → ℝ) (X : V → Fin c) :
    catProb p X = ∏ v : V, p v (X v) := rfl

/-- Nonnegativity of `catProb p X` for row-stochastic $p$. -/
lemma catProb_nonneg {V : Type*} [Fintype V] {c : ℕ}
    {p : V → Fin c → ℝ} (hp : isRowStochastic p) (X : V → Fin c) :
    0 ≤ catProb p X := by
  rw [catProb_def]
  exact Finset.prod_nonneg fun v _ ↦ (hp.1 v (X v)).1

/-- Total mass of `catProb p` over $V \to \mathrm{Fin}\,c$ equals $1$ when $p$ is
row-stochastic. -/
lemma sum_catProb_eq_one {V : Type*} [Fintype V] [DecidableEq V] {c : ℕ}
    {p : V → Fin c → ℝ} (hp : isRowStochastic p) :
    ∑ X : V → Fin c, catProb p X = 1 := by
  simp_rw [catProb_def]
  rw [← Fintype.prod_sum (fun v (r : Fin c) ↦ p v r)]
  simp [hp.2]

/-- Evaluating `catProb` on the one-hot indicator of $Y : V \to \mathrm{Fin}\,c$ yields the
Kronecker delta $\mathbb{1}[X = Y]$. -/
lemma catProb_indicator {V : Type*} [Fintype V] {c : ℕ} (X Y : V → Fin c) :
    catProb (fun v r ↦ if r = Y v then (1 : ℝ) else 0) X = if X = Y then 1 else 0 := by
  rw [catProb_def]
  split_ifs with hXY
  · subst hXY
    simp
  · have hex : ∃ v : V, X v ≠ Y v := by
      by_contra! h
      exact hXY (funext h)
    obtain ⟨v, hv⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])

/-- Expectation $\mathbb{E}_{X \sim p}[g(X)] = \sum_{X : V \to \mathrm{Fin}\,c} \Pr_p[X] g(X)$
under the independent categorical product distribution $p$. -/
noncomputable def catExp {V : Type*} [Fintype V] {c : ℕ}
    (g : (V → Fin c) → ℝ) (p : V → Fin c → ℝ) : ℝ := by
  classical exact ∑ X : V → Fin c, catProb p X * g X

/-- Definitional unfolding of `Papers.arxiv_2405_08424.catExp`. -/
lemma catExp_def {V : Type*} [Fintype V] {c : ℕ}
    (g : (V → Fin c) → ℝ) (p : V → Fin c → ℝ) :
    catExp g p = by classical exact ∑ X : V → Fin c, catProb p X * g X := rfl

/-- Explicit sum formula for `catExp` when `[DecidableEq V]` is available. -/
lemma catExp_eq_sum {V : Type*} [Fintype V] [DecidableEq V] {c : ℕ}
    (g : (V → Fin c) → ℝ) (p : V → Fin c → ℝ) :
    catExp g p = ∑ X : V → Fin c, catProb p X * g X := by
  rw [catExp_def]
  refine congr_arg (Finset.sum · _) ?_
  ext X
  simp

/-- Categorical expectation of the zero function is $0$. -/
@[simp, grind =]
lemma catExp_zero {V : Type*} [Fintype V] {c : ℕ} (p : V → Fin c → ℝ) :
    catExp (0 : (V → Fin c) → ℝ) p = 0 := by
  classical
  simp [catExp_eq_sum]

/-- Linearity of `catExp` under pointwise addition. -/
lemma catExp_add {V : Type*} [Fintype V] {c : ℕ}
    (g h : (V → Fin c) → ℝ) (p : V → Fin c → ℝ) :
    catExp (g + h) p = catExp g p + catExp h p := by
  classical
  simp [catExp_eq_sum, mul_add, Finset.sum_add_distrib]

/-- Linearity of `catExp` under pointwise subtraction. -/
lemma catExp_sub {V : Type*} [Fintype V] {c : ℕ}
    (g h : (V → Fin c) → ℝ) (p : V → Fin c → ℝ) :
    catExp (g - h) p = catExp g p - catExp h p := by
  classical
  simp [catExp_eq_sum, mul_sub, Finset.sum_sub_distrib]

/-- Linearity of `catExp` under negation. -/
lemma catExp_neg {V : Type*} [Fintype V] {c : ℕ}
    (g : (V → Fin c) → ℝ) (p : V → Fin c → ℝ) :
    catExp (-g) p = -catExp g p := by
  classical
  simp [catExp_eq_sum]

/-- Homogeneity of `catExp` under scalar multiplication. -/
lemma catExp_smul {V : Type*} [Fintype V] {c : ℕ}
    (a : ℝ) (g : (V → Fin c) → ℝ) (p : V → Fin c → ℝ) :
    catExp (a • g) p = a * catExp g p := by
  classical
  simp [catExp_eq_sum, Finset.mul_sum, mul_left_comm]

/-- Categorical expectation of a constant function $a$ under a row-stochastic distribution equals
$a$. -/
lemma catExp_const {V : Type*} [Fintype V] {c : ℕ}
    (a : ℝ) {p : V → Fin c → ℝ} (hp : isRowStochastic p) :
    catExp (fun _ : V → Fin c ↦ a) p = a := by
  classical
  rw [catExp_eq_sum, ← Finset.sum_mul, sum_catProb_eq_one hp, one_mul]

/-- Nonnegativity of `catExp g p` for nonnegative $g$ and row-stochastic $p$. -/
lemma catExp_nonneg {V : Type*} [Fintype V] {c : ℕ}
    {g : (V → Fin c) → ℝ} (hg : ∀ X, 0 ≤ g X)
    {p : V → Fin c → ℝ} (hp : isRowStochastic p) :
    0 ≤ catExp g p := by
  classical
  rw [catExp_eq_sum]
  exact Finset.sum_nonneg fun X _ ↦ mul_nonneg (catProb_nonneg hp X) (hg X)

/-- Monotonicity of `catExp` for row-stochastic $p$. -/
lemma catExp_mono {V : Type*} [Fintype V] {c : ℕ}
    {g h : (V → Fin c) → ℝ} (hgh : ∀ X, g X ≤ h X)
    {p : V → Fin c → ℝ} (hp : isRowStochastic p) :
    catExp g p ≤ catExp h p := by
  classical
  rw [catExp_eq_sum, catExp_eq_sum]
  exact Finset.sum_le_sum fun X _ ↦
    mul_le_mul_of_nonneg_left (hgh X) (catProb_nonneg hp X)

/-- Evaluating `catExp g` on the one-hot indicator of $Y$ returns $g(Y)$. -/
lemma catExp_indicator {V : Type*} [Fintype V] {c : ℕ}
    (g : (V → Fin c) → ℝ) (Y : V → Fin c) :
    catExp g (fun v r ↦ if r = Y v then 1 else 0) = g Y := by
  classical
  rw [catExp_eq_sum]
  simp_rw [catProb_indicator, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp

/-- Event probability $\Pr_{X \sim p}[P(X)] = \sum_{X : P(X)} \Pr_p[X]$ under the independent
categorical product distribution $p$. -/
noncomputable def catEventProb {V : Type*} [Fintype V] {c : ℕ}
    (P : (V → Fin c) → Prop) [DecidablePred P] (p : V → Fin c → ℝ) : ℝ := by
  classical exact ∑ X : V → Fin c with P X, catProb p X

/-- Definitional unfolding of `Papers.arxiv_2405_08424.catEventProb`. -/
lemma catEventProb_def {V : Type*} [Fintype V] {c : ℕ}
    (P : (V → Fin c) → Prop) [DecidablePred P] (p : V → Fin c → ℝ) :
    catEventProb P p = by classical exact ∑ X : V → Fin c with P X, catProb p X := rfl

/-- Expressing `catEventProb P p` as the categorical expectation of the $\{0, 1\}$-indicator of
$P$. -/
lemma catEventProb_eq_catExp {V : Type*} [Fintype V] {c : ℕ}
    (P : (V → Fin c) → Prop) [DecidablePred P] (p : V → Fin c → ℝ) :
    catEventProb P p = catExp (fun X ↦ if P X then 1 else 0) p := by
  classical
  rw [catEventProb_def, catExp_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  by_cases hX : P X <;> simp [hX]

/-- Nonnegativity of `catEventProb P p` for row-stochastic $p$. -/
lemma catEventProb_nonneg {V : Type*} [Fintype V] {c : ℕ}
    (P : (V → Fin c) → Prop) [DecidablePred P]
    {p : V → Fin c → ℝ} (hp : isRowStochastic p) :
    0 ≤ catEventProb P p := by
  rw [catEventProb_eq_catExp]
  exact catExp_nonneg (fun X ↦ by split_ifs <;> norm_num) hp

/-- Upper bound `catEventProb P p ≤ 1` for row-stochastic $p$. -/
lemma catEventProb_le_one {V : Type*} [Fintype V] {c : ℕ}
    (P : (V → Fin c) → Prop) [DecidablePred P]
    {p : V → Fin c → ℝ} (hp : isRowStochastic p) :
    catEventProb P p ≤ 1 := by
  rw [catEventProb_eq_catExp]
  calc
    catExp (fun X ↦ if P X then 1 else 0) p
      ≤ catExp (fun _ : V → Fin c ↦ 1) p :=
        catExp_mono (fun X ↦ by split_ifs <;> norm_num) hp
    _ = 1 := catExp_const 1 hp

/-- Complement rule for `catEventProb` under a row-stochastic distribution. -/
lemma catEventProb_compl {V : Type*} [Fintype V] {c : ℕ}
    (P : (V → Fin c) → Prop) [DecidablePred P]
    {p : V → Fin c → ℝ} (hp : isRowStochastic p) :
    catEventProb (fun X ↦ ¬ P X) p = 1 - catEventProb P p := by
  rw [eq_sub_iff_add_eq, catEventProb_eq_catExp, catEventProb_eq_catExp, ← catExp_add]
  have hsum : (fun X ↦ if ¬ P X then (1 : ℝ) else 0) + (fun X ↦ if P X then 1 else 0) =
      fun _ : V → Fin c ↦ 1 := by
    ext X
    by_cases hX : P X <;> simp [hX]
  rw [hsum, catExp_const 1 hp]

/-- Monotonicity of `catEventProb` under event implication for row-stochastic $p$. -/
lemma catEventProb_mono {V : Type*} [Fintype V] {c : ℕ}
    {P Q : (V → Fin c) → Prop} [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ X, P X → Q X)
    {p : V → Fin c → ℝ} (hp : isRowStochastic p) :
    catEventProb P p ≤ catEventProb Q p := by
  rw [catEventProb_eq_catExp, catEventProb_eq_catExp]
  refine catExp_mono (fun X ↦ ?_) hp
  by_cases hP : P X
  · simp [hP, hPQ X hP]
  · simp [hP]; split_ifs <;> norm_num

/-- Non-binary local derandomization setting row $i$ of $p$ to the one-hot vector at
$x \in \mathrm{Fin}\,c$. -/
def localDerNonbin {V : Type*} [DecidableEq V] {c : ℕ}
    (i : V) (x : Fin c) (p : V → Fin c → ℝ) : V → Fin c → ℝ :=
  Function.update p i (fun r ↦ if r = x then 1 else 0)

/-- Definitional unfolding of `Papers.arxiv_2405_08424.localDerNonbin`. -/
lemma localDerNonbin_def {V : Type*} [DecidableEq V] {c : ℕ}
    (i : V) (x : Fin c) (p : V → Fin c → ℝ) :
    localDerNonbin i x p = Function.update p i (fun r ↦ if r = x then 1 else 0) := rfl

/-- Evaluating `localDerNonbin i x p` at `(i, x)` returns $1$. -/
@[simp, grind =]
lemma localDerNonbin_self_self {V : Type*} [DecidableEq V] {c : ℕ}
    (i : V) (x : Fin c) (p : V → Fin c → ℝ) :
    localDerNonbin i x p i x = 1 := by
  simp [localDerNonbin]

/-- Evaluating `localDerNonbin i x p` at `(i, r)` with $r \neq x$ returns $0$. -/
lemma localDerNonbin_self_ne {V : Type*} [DecidableEq V] {c : ℕ}
    (i : V) (x : Fin c) (p : V → Fin c → ℝ) {r : Fin c} (hrx : r ≠ x) :
    localDerNonbin i x p i r = 0 := by
  simp [localDerNonbin, hrx]

/-- Evaluating `localDerNonbin i x p` at any row $j \neq i$ returns $p_j$. -/
lemma localDerNonbin_ne {V : Type*} [DecidableEq V] {c : ℕ}
    (i : V) (x : Fin c) (p : V → Fin c → ℝ) {j : V} (hji : j ≠ i) :
    localDerNonbin i x p j = p j := by
  simp [localDerNonbin, hji]

/-- Non-binary local derandomization preserves row-stochasticity. -/
lemma isRowStochastic.localDerNonbin {V : Type*} [DecidableEq V] {c : ℕ}
    {p : V → Fin c → ℝ} (hp : isRowStochastic p) (i : V) (x : Fin c) :
    isRowStochastic (localDerNonbin i x p) := by
  refine ⟨fun j r ↦ ?_, fun j ↦ ?_⟩
  · by_cases hji : j = i
    · subst hji
      by_cases hrx : r = x
      · subst hrx
        simp
      · rw [localDerNonbin_self_ne j x p hrx]
        simp
    · rw [localDerNonbin_ne i x p hji]
      exact hp.1 j r
  · by_cases hji : j = i
    · subst hji
      simp [localDerNonbin_def]
    · rw [localDerNonbin_ne i x p hji]
      exact hp.2 j

/-- Entry-wise concavity of a non-binary probabilistic objective
$\tilde{f} : (V \to \mathrm{Fin}\,c \to \mathbb{R}) \to \mathbb{R}$: for every row-stochastic $p$
and $i \in V$, $\sum_{r \in \mathrm{Fin}\,c} p_{i,r} \tilde{f}(\mathrm{der}(i, r; p)) \le
\tilde{f}(p)$. -/
def IsEntrywiseConcaveNonbin {V : Type*} [DecidableEq V] {c : ℕ}
    (ftilde : (V → Fin c → ℝ) → ℝ) : Prop :=
  ∀ p : V → Fin c → ℝ, isRowStochastic p →
    ∀ i : V, ∑ r : Fin c, p i r * ftilde (localDerNonbin i r p) ≤ ftilde p

/-- Definitional unfolding of `Papers.arxiv_2405_08424.IsEntrywiseConcaveNonbin`. -/
lemma isEntrywiseConcaveNonbin_def {V : Type*} [DecidableEq V] {c : ℕ}
    (ftilde : (V → Fin c → ℝ) → ℝ) :
    IsEntrywiseConcaveNonbin ftilde ↔
      ∀ p : V → Fin c → ℝ, isRowStochastic p →
        ∀ i : V, ∑ r : Fin c, p i r * ftilde (localDerNonbin i r p) ≤ ftilde p :=
  Iff.rfl

/-- `Papers.arxiv_2405_08424.IsEntrywiseConcaveNonbin` is closed under addition. -/
lemma IsEntrywiseConcaveNonbin.add {V : Type*} [DecidableEq V] {c : ℕ}
    {ftilde gtilde : (V → Fin c → ℝ) → ℝ}
    (hf : IsEntrywiseConcaveNonbin ftilde) (hg : IsEntrywiseConcaveNonbin gtilde) :
    IsEntrywiseConcaveNonbin (ftilde + gtilde) := by
  intro p hp i
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  exact add_le_add (hf p hp i) (hg p hp i)

/-- `IsEntrywiseConcaveNonbin` is closed under multiplication by nonnegative
scalars. -/
lemma IsEntrywiseConcaveNonbin.smul_nonneg {V : Type*} [DecidableEq V] {c : ℕ}
    {a : ℝ} (ha : 0 ≤ a) {ftilde : (V → Fin c → ℝ) → ℝ}
    (hf : IsEntrywiseConcaveNonbin ftilde) :
    IsEntrywiseConcaveNonbin (a • ftilde) := by
  intro p hp i
  simp only [Pi.smul_apply, smul_eq_mul]
  calc
    ∑ r : Fin c, p i r * (a * ftilde (localDerNonbin i r p))
      = a * ∑ r : Fin c, p i r * ftilde (localDerNonbin i r p) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        ring
    _ ≤ a * ftilde p := mul_le_mul_of_nonneg_left (hf p hp i) ha

/-- For a non-binary entry-wise concave function $\tilde{f}$ and row-stochastic $p$, some local
derandomization at row $i$ does not increase $\tilde{f}$. -/
lemma IsEntrywiseConcaveNonbin.exists_localDerNonbin_le {V : Type*} [DecidableEq V] {c : ℕ}
    {ftilde : (V → Fin c → ℝ) → ℝ} (hf : IsEntrywiseConcaveNonbin ftilde)
    {p : V → Fin c → ℝ} (hp : isRowStochastic p) (i : V) :
    ∃ r : Fin c, ftilde (localDerNonbin i r p) ≤ ftilde p := by
  by_contra! h
  have hsum_gt : ftilde p < ∑ r : Fin c, p i r * ftilde (localDerNonbin i r p) := by
    calc
      ftilde p = (∑ r : Fin c, p i r) * ftilde p := by rw [hp.2 i, one_mul]
      _ = ∑ r : Fin c, p i r * ftilde p := Finset.sum_mul _ _ _
      _ < ∑ r : Fin c, p i r * ftilde (localDerNonbin i r p) := by
        have hex : ∃ r : Fin c, 0 < p i r := by
          by_contra! hle
          have hzero : ∑ r : Fin c, p i r = 0 :=
            Finset.sum_eq_zero fun r _ ↦ le_antisymm (hle r) (hp.1 i r).1
          linarith [hp.2 i]
        obtain ⟨r₀, hr₀⟩ := hex
        exact Finset.sum_lt_sum
          (fun r _ ↦ mul_le_mul_of_nonneg_left (le_of_lt (h r)) (hp.1 i r).1)
          ⟨r₀, Finset.mem_univ r₀, mul_lt_mul_of_pos_left (h r₀) hr₀⟩
  exact not_le_of_gt hsum_gt (hf p hp i)

/-- A categorical probability table $p : V \to \mathrm{Fin}\,c \to \mathbb{R}$ is discrete if
every row is a one-hot basis vector. -/
def IsDiscreteProbNonbin {V : Type*} {c : ℕ} (p : V → Fin c → ℝ) : Prop :=
  ∀ i : V, ∃ x : Fin c, p i = fun r ↦ if r = x then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2405_08424.IsDiscreteProbNonbin`. -/
lemma isDiscreteProbNonbin_def {V : Type*} {c : ℕ} (p : V → Fin c → ℝ) :
    IsDiscreteProbNonbin p ↔
      ∀ i : V, ∃ x : Fin c, p i = fun r ↦ if r = x then 1 else 0 :=
  Iff.rfl

/-- Characterization of `IsDiscreteProbNonbin p` via one-hot indicators of functions
$X : V \to \mathrm{Fin}\,c$. -/
lemma isDiscreteProbNonbin_iff_exists_fun {V : Type*} {c : ℕ} (p : V → Fin c → ℝ) :
    IsDiscreteProbNonbin p ↔ ∃ X : V → Fin c, p = fun i r ↦ if r = X i then 1 else 0 := by
  refine ⟨fun hp ↦ ?_, ?_⟩
  · choose X hX using hp
    exact ⟨X, funext hX⟩
  · rintro ⟨X, rfl⟩ i
    exact ⟨X i, rfl⟩

/-- Every discrete categorical probability table is row-stochastic. -/
lemma IsDiscreteProbNonbin.isRowStochastic {V : Type*} {c : ℕ}
    {p : V → Fin c → ℝ} (hp : IsDiscreteProbNonbin p) :
    isRowStochastic p := by
  refine ⟨fun i r ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hp i
    rw [hx]
    by_cases hrx : r = x <;> simp [hrx]
  · obtain ⟨x, hx⟩ := hp i
    rw [hx]
    simp

/-- Non-binary local derandomization preserves `IsDiscreteProbNonbin`. -/
lemma IsDiscreteProbNonbin.localDerNonbin {V : Type*} [DecidableEq V] {c : ℕ}
    {p : V → Fin c → ℝ} (hp : IsDiscreteProbNonbin p) (i : V) (x : Fin c) :
    IsDiscreteProbNonbin (localDerNonbin i x p) := by
  intro j
  by_cases hji : j = i
  · subst hji
    exact ⟨x, by ext r; simp [localDerNonbin_def]⟩
  · rw [localDerNonbin_ne i x p hji]
    exact hp j

/-- A categorical probability table $p$ is a greedy local minimum of $\tilde{f}$ if no
single-row local derandomization strictly decreases $\tilde{f}$. -/
def IsGreedyLocalMinNonbin {V : Type*} [DecidableEq V] {c : ℕ}
    (ftilde : (V → Fin c → ℝ) → ℝ) (p : V → Fin c → ℝ) : Prop :=
  ∀ i : V, ∀ x : Fin c, ftilde p ≤ ftilde (localDerNonbin i x p)

/-- Definitional unfolding of `Papers.arxiv_2405_08424.IsGreedyLocalMinNonbin`. -/
lemma isGreedyLocalMinNonbin_def {V : Type*} [DecidableEq V] {c : ℕ}
    (ftilde : (V → Fin c → ℝ) → ℝ) (p : V → Fin c → ℝ) :
    IsGreedyLocalMinNonbin ftilde p ↔
      ∀ i : V, ∀ x : Fin c, ftilde p ≤ ftilde (localDerNonbin i x p) :=
  Iff.rfl

/-- One step of non-binary greedy derandomization $p \mapsto p'$ chooses a pair
$(i, x) \in V \times \mathrm{Fin}\,c$ minimizing $\tilde{f}(\mathrm{der}(i, x; p))$. -/
def GreedyDerStepNonbin {V : Type*} [DecidableEq V] {c : ℕ}
    (ftilde : (V → Fin c → ℝ) → ℝ) (p p' : V → Fin c → ℝ) : Prop :=
  ∃ i : V, ∃ x : Fin c,
    p' = localDerNonbin i x p ∧ ∀ j : V, ∀ y : Fin c, ftilde p' ≤ ftilde (localDerNonbin j y p)

/-- Definitional unfolding of `Papers.arxiv_2405_08424.GreedyDerStepNonbin`. -/
lemma greedyDerStepNonbin_def {V : Type*} [DecidableEq V] {c : ℕ}
    (ftilde : (V → Fin c → ℝ) → ℝ) (p p' : V → Fin c → ℝ) :
    GreedyDerStepNonbin ftilde p p' ↔
      ∃ i : V, ∃ x : Fin c,
        p' = localDerNonbin i x p ∧
          ∀ j : V, ∀ y : Fin c, ftilde p' ≤ ftilde (localDerNonbin j y p) :=
  Iff.rfl

end NonbinaryDerandomization

/-! ### Configuration Extrema and Tight Upper Bounds -/

section TightUpperBound

/-- Minimum value $\min_{X \in \alpha} g(X)$ of a real-valued objective over a nonempty finite
configuration space $\alpha$. -/
def configMinVal {α : Type*} [Fintype α] [Nonempty α] (g : α → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty g

/-- Definitional unfolding of `Papers.arxiv_2405_08424.configMinVal`. -/
lemma configMinVal_def {α : Type*} [Fintype α] [Nonempty α] (g : α → ℝ) :
    configMinVal g = Finset.univ.inf' Finset.univ_nonempty g := rfl

/-- Pointwise lower bound `configMinVal g ≤ g X`. -/
lemma configMinVal_le {α : Type*} [Fintype α] [Nonempty α] (g : α → ℝ) (X : α) :
    configMinVal g ≤ g X :=
  Finset.inf'_le g (Finset.mem_univ X)

/-- Universal lower bound characterization for `configMinVal g`. -/
lemma le_configMinVal_iff {α : Type*} [Fintype α] [Nonempty α] (g : α → ℝ) (c : ℝ) :
    c ≤ configMinVal g ↔ ∀ X, c ≤ g X := by
  simp [configMinVal_def]

/-- Attainment of `configMinVal g` on the finite configuration space $\alpha$. -/
lemma exists_eq_configMinVal {α : Type*} [Fintype α] [Nonempty α] (g : α → ℝ) :
    ∃ X : α, g X = configMinVal g := by
  obtain ⟨X, _, hX⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty g
  exact ⟨X, hX.symm⟩

/-- Set of global minimizers $\arg\min_{X \in \alpha} g(X) = \{X \mid g(X) = \min_{Y} g(Y)\}$. -/
def configArgMin {α : Type*} [Fintype α] [Nonempty α] (g : α → ℝ) : Set α :=
  {X | g X = configMinVal g}

/-- Definitional unfolding of `Papers.arxiv_2405_08424.configArgMin`. -/
lemma configArgMin_def {α : Type*} [Fintype α] [Nonempty α] (g : α → ℝ) :
    configArgMin g = {X | g X = configMinVal g} := rfl

/-- Membership in `configArgMin g` holds iff $g(X) = \mathrm{configMinVal}\,g$. -/
@[simp, grind =]
lemma mem_configArgMin_iff {α : Type*} [Fintype α] [Nonempty α]
    {g : α → ℝ} {X : α} :
    X ∈ configArgMin g ↔ g X = configMinVal g :=
  Iff.rfl

/-- Nonemptiness of the global minimizer set `configArgMin g`. -/
lemma configArgMin_nonempty {α : Type*} [Fintype α] [Nonempty α] (g : α → ℝ) :
    (configArgMin g).Nonempty :=
  exists_eq_configMinVal g

/-- A function $\hat{g} : \alpha \to \mathbb{R}$ is a tight upper bound (TUB) of $g$ if
$\hat{g}(X) \ge g(X)$ for all $X$, $\min_X \hat{g}(X) = \min_X g(X)$, and
$\arg\min_X \hat{g}(X) = \arg\min_X g(X)$. -/
def IsTightUB {α : Type*} [Fintype α] [Nonempty α] (g ghat : α → ℝ) : Prop :=
  (∀ X, g X ≤ ghat X) ∧
    configMinVal ghat = configMinVal g ∧
    configArgMin ghat = configArgMin g

/-- Definitional unfolding of `Papers.arxiv_2405_08424.IsTightUB`. -/
lemma isTightUB_def {α : Type*} [Fintype α] [Nonempty α] (g ghat : α → ℝ) :
    IsTightUB g ghat ↔
      (∀ X, g X ≤ ghat X) ∧
        configMinVal ghat = configMinVal g ∧
        configArgMin ghat = configArgMin g :=
  Iff.rfl

/-- Every function $g$ is a tight upper bound of itself. -/
lemma isTightUB_self {α : Type*} [Fintype α] [Nonempty α] (g : α → ℝ) :
    IsTightUB g g :=
  ⟨fun _ ↦ le_rfl, rfl, rfl⟩

/-- Characterization of tight upper bounds for constraint-violation indicators
$\mathbb{1}[X \notin \mathcal{C}]$ on nonempty feasible sets $\mathcal{C}$: $\hat{g}$ is a TUB iff
$\hat{g}(X) \ge 1$ for all $X \notin \mathcal{C}$ and $\hat{g}(X) = 0$ for all
$X \in \mathcal{C}$. -/
lemma isTightUB_indicator_iff {α : Type*} [Fintype α] [Nonempty α]
    {C : Set α} [DecidablePred (· ∈ C)] (hC : C.Nonempty) (ghat : α → ℝ) :
    IsTightUB (fun X ↦ if X ∉ C then (1 : ℝ) else 0) ghat ↔
      (∀ X ∉ C, 1 ≤ ghat X) ∧ (∀ X ∈ C, ghat X = 0) := by
  let g : α → ℝ := fun X ↦ if X ∉ C then 1 else 0
  obtain ⟨X₀, hX₀⟩ := hC
  have hg_min : configMinVal g = 0 := by
    refine le_antisymm ?_ ?_
    · calc
        configMinVal g ≤ g X₀ := configMinVal_le g X₀
        _ = 0 := by simp [g, hX₀]
    · rw [le_configMinVal_iff]
      intro X
      by_cases hX : X ∈ C <;> simp [g, hX]
  have hg_argmin : configArgMin g = C := by
    ext X
    rw [mem_configArgMin_iff, hg_min]
    by_cases hX : X ∈ C <;> simp [g, hX]
  refine ⟨fun ⟨hub, hmin, harg⟩ ↦ ⟨fun X hX ↦ ?_, fun X hX ↦ ?_⟩, fun ⟨h1, h0⟩ ↦ ?_⟩
  · have hle := hub X
    simpa [g, hX] using hle
  · have hmem : X ∈ configArgMin ghat := by
      rw [harg, hg_argmin]
      exact hX
    rw [mem_configArgMin_iff, hmin, hg_min] at hmem
    exact hmem
  · have hub : ∀ X, g X ≤ ghat X := by
      intro X
      by_cases hX : X ∈ C
      · simp [g, hX, h0 X hX]
      · simp [g, hX, h1 X hX]
    have hmin_hat : configMinVal ghat = 0 := by
      refine le_antisymm ?_ ?_
      · calc
          configMinVal ghat ≤ ghat X₀ := configMinVal_le ghat X₀
          _ = 0 := h0 X₀ hX₀
      · rw [le_configMinVal_iff]
        intro X
        by_cases hX : X ∈ C
        · rw [h0 X hX]
        · linarith [h1 X hX]
    have harg_hat : configArgMin ghat = C := by
      ext X
      rw [mem_configArgMin_iff, hmin_hat]
      by_cases hX : X ∈ C
      · simp [hX, h0 X hX]
      · have hne : ghat X ≠ 0 := by linarith [h1 X hX]
        simp [hX, hne]
    exact ⟨hub, hmin_hat.trans hg_min.symm, harg_hat.trans hg_argmin.symm⟩

/-- Positive scalar multiplication preserves `IsTightUB`. -/
lemma isTightUB_smul_pos {α : Type*} [Fintype α] [Nonempty α]
    {c : ℝ} (hc : 0 < c) {g ghat : α → ℝ} (hg : IsTightUB g ghat) :
    IsTightUB (c • g) (c • ghat) := by
  have hmin_smul : ∀ f : α → ℝ, configMinVal (c • f) = c * configMinVal f := by
    intro f
    obtain ⟨X₀, hX₀⟩ := exists_eq_configMinVal f
    refine le_antisymm ?_ ?_
    · calc
        configMinVal (c • f) ≤ (c • f) X₀ := configMinVal_le (c • f) X₀
        _ = c * configMinVal f := by simp [hX₀]
    · rw [le_configMinVal_iff]
      intro X
      exact mul_le_mul_of_nonneg_left (configMinVal_le f X) hc.le
  have harg_smul : ∀ f : α → ℝ, configArgMin (c • f) = configArgMin f := by
    intro f
    ext X
    simp only [mem_configArgMin_iff, Pi.smul_apply, smul_eq_mul, hmin_smul f]
    exact mul_eq_mul_left_iff.trans (or_iff_left hc.ne')
  refine ⟨fun X ↦ mul_le_mul_of_nonneg_left (hg.1 X) hc.le, ?_, ?_⟩
  · rw [hmin_smul ghat, hmin_smul g, hg.2.1]
  · rw [harg_smul ghat, harg_smul g, hg.2.2]

private lemma configMinVal_add_of_common_min {α : Type*} [Fintype α] [Nonempty α]
    {g₁ g₂ : α → ℝ} (hcommon : (configArgMin g₁ ∩ configArgMin g₂).Nonempty) :
    configMinVal (g₁ + g₂) = configMinVal g₁ + configMinVal g₂ := by
  obtain ⟨X₀, hX₀₁, hX₀₂⟩ := hcommon
  rw [mem_configArgMin_iff] at hX₀₁ hX₀₂
  refine le_antisymm ?_ ?_
  · calc
      configMinVal (g₁ + g₂) ≤ (g₁ + g₂) X₀ := configMinVal_le (g₁ + g₂) X₀
      _ = configMinVal g₁ + configMinVal g₂ := by simp [hX₀₁, hX₀₂]
  · rw [le_configMinVal_iff]
    intro X
    exact add_le_add (configMinVal_le g₁ X) (configMinVal_le g₂ X)

private lemma configArgMin_add_of_common_min {α : Type*} [Fintype α] [Nonempty α]
    {g₁ g₂ : α → ℝ} (hcommon : (configArgMin g₁ ∩ configArgMin g₂).Nonempty) :
    configArgMin (g₁ + g₂) = configArgMin g₁ ∩ configArgMin g₂ := by
  ext X
  simp only [mem_configArgMin_iff, Pi.add_apply, Set.mem_inter_iff,
    configMinVal_add_of_common_min hcommon]
  refine ⟨fun hsum ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  have h1le := configMinVal_le g₁ X
  have h2le := configMinVal_le g₂ X
  exact ⟨by linarith, by linarith⟩

/-- Sum of tight upper bounds is a tight upper bound when the base objectives share a global
minimizer. -/
lemma isTightUB_add_of_common_min {α : Type*} [Fintype α] [Nonempty α]
    {g₁ ghat₁ g₂ ghat₂ : α → ℝ}
    (hg₁ : IsTightUB g₁ ghat₁) (hg₂ : IsTightUB g₂ ghat₂)
    (hcommon : (configArgMin g₁ ∩ configArgMin g₂).Nonempty) :
    IsTightUB (g₁ + g₂) (ghat₁ + ghat₂) := by
  have hcommon_hat : (configArgMin ghat₁ ∩ configArgMin ghat₂).Nonempty := by
    simpa [hg₁.2.2, hg₂.2.2] using hcommon
  refine ⟨fun X ↦ add_le_add (hg₁.1 X) (hg₂.1 X), ?_, ?_⟩
  · rw [configMinVal_add_of_common_min hcommon_hat,
      configMinVal_add_of_common_min hcommon, hg₁.2.1, hg₂.2.1]
  · rw [configArgMin_add_of_common_min hcommon_hat,
      configArgMin_add_of_common_min hcommon, hg₁.2.2, hg₂.2.2]

/-- Bernoulli expectation over $p \in [0, 1]^V$ is bounded below by `configMinVal g`. -/
lemma bernoulliExp_ge_configMinVal {V : Type*} [Fintype V] [DecidableEq V]
    (g : (V → Bool) → ℝ) {p : V → ℝ} (hp : ∀ v, p v ∈ Set.Icc 0 1) :
    configMinVal g ≤ bernoulliExp g p := by
  calc
    configMinVal g
      = bernoulliExp (fun _ : V → Bool ↦ configMinVal g) p :=
        (bernoulliExp_const (configMinVal g) p).symm
    _ ≤ bernoulliExp g p :=
        bernoulliExp_mono (fun X ↦ configMinVal_le g X) hp

/-- Bernoulli expectation of a tight upper bound $\hat{g}$ of $g$ over $p \in [0, 1]^V$ is bounded
below by `configMinVal g`. -/
lemma bernoulliExp_tightUB_ge {V : Type*} [Fintype V] [DecidableEq V]
    {g ghat : (V → Bool) → ℝ} (hg : IsTightUB g ghat)
    {p : V → ℝ} (hp : ∀ v, p v ∈ Set.Icc 0 1) :
    configMinVal g ≤ bernoulliExp ghat p := by
  rw [← hg.2.1]
  exact bernoulliExp_ge_configMinVal ghat hp

/-- Categorical expectation over a row-stochastic distribution $p$ is bounded below by
`configMinVal g`. -/
lemma catExp_ge_configMinVal {V : Type*} [Fintype V] [DecidableEq V] {c : ℕ}
    [Nonempty (V → Fin c)]
    (g : (V → Fin c) → ℝ) {p : V → Fin c → ℝ} (hp : isRowStochastic p) :
    configMinVal g ≤ catExp g p := by
  calc
    configMinVal g
      = catExp (fun _ : V → Fin c ↦ configMinVal g) p :=
        (catExp_const (configMinVal g) hp).symm
    _ ≤ catExp g p :=
        catExp_mono (fun X ↦ configMinVal_le g X) hp

/-- Categorical expectation of a tight upper bound $\hat{g}$ of $g$ over a row-stochastic
distribution $p$ is bounded below by `configMinVal g`. -/
lemma catExp_tightUB_ge {V : Type*} [Fintype V] [DecidableEq V] {c : ℕ}
    [Nonempty (V → Fin c)]
    {g ghat : (V → Fin c) → ℝ} (hg : IsTightUB g ghat)
    {p : V → Fin c → ℝ} (hp : isRowStochastic p) :
    configMinVal g ≤ catExp ghat p := by
  rw [← hg.2.1]
  exact catExp_ge_configMinVal ghat hp

end TightUpperBound

end Papers.arxiv_2405_08424
