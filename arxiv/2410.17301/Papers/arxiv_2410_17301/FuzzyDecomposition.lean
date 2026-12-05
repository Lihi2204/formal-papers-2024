module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suei-Wen Chen, "A Fuzzy Decomposition
   Method to Establish Functional Inequalities", arXiv:2410.17301,
   https://arxiv.org/abs/2410.17301. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17301.JensenAndTwoState

/-!
# Fuzzy Partition Decomposition and Main Functional Inequality Theorem

Formalization of fuzzy partitions, induced projection and restriction Markov chains, block
couplings and coupling quality $\chi$, decompositions of variance, entropy, and Dirichlet forms,
and Theorem 1.1 from Suei-Wen Chen, *A Fuzzy Decomposition Method to
Establish Functional Inequalities* (`arXiv:2410.17301`, Sections 1.2–1.3 and Section 3).

## Main declarations

- `Papers.arxiv_2410_17301.IsFuzzyPartition`: fuzzy partition $a : \Omega \times I \to [0, 1]$
  with unit row sums and nonempty positive-membership classes $\Lambda_i$.
- `Papers.arxiv_2410_17301.fuzzyClass`, `Papers.arxiv_2410_17301.FuzzyBlock`: positive
  membership class $\Lambda_i = \{x \in \Omega : a_i(x) > 0\}$.
- `Papers.arxiv_2410_17301.fuzzyProjMeasure`, `Papers.arxiv_2410_17301.fuzzyBlockMeasure`:
  induced stationary distributions $\hat{\pi}(i)$ and $\pi_i(x)$.
- `Papers.arxiv_2410_17301.fuzzyProjGen`, `Papers.arxiv_2410_17301.fuzzyRestrGen`:
  projection generator $\hat{Q}$ and restriction generators $Q_i$.
- `Papers.arxiv_2410_17301.IsBlockCoupling`, `Papers.arxiv_2410_17301.couplingQuality`:
  couplings $\kappa_{ij}$ of $(\pi_i, \pi_j)$ and coupling quality $\chi$.
- `Papers.arxiv_2410_17301.variance_fuzzy_decomp`,
  `Papers.arxiv_2410_17301.entropy_fuzzy_decomp`: variance and entropy decompositions.
- `Papers.arxiv_2410_17301.fuzzy_decomposition_poincare`,
  `Papers.arxiv_2410_17301.fuzzy_decomposition_mlsi`,
  `Papers.arxiv_2410_17301.fuzzy_decomposition_lsi`,
  `Papers.arxiv_2410_17301.fuzzy_partition`: Theorem 1.1.

## Source correspondence

`main.tex` (`arXiv:2410.17301`):
- Section 1.2 (lines 118–120): `IsFuzzyPartition`, `fuzzyClass`, `FuzzyBlock`.
- Section 1.3 (lines 125–150): `fuzzyProjMeasure`, `fuzzyBlockMeasure`, `fuzzyProjGen`,
  `fuzzyRestrGen`, `IsBlockCoupling`, `couplingQuality`, `fuzzy_partition` (Theorem 1.1).
- Section 3 (lines 267–341): `variance_fuzzy_decomp`, `entropy_fuzzy_decomp`,
  `fuzzy_decomposition_poincare`, `fuzzy_decomposition_mlsi`, `fuzzy_decomposition_lsi`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2410_17301

open scoped BigOperators Matrix
open Finset ProbabilityTheory

/-! ### 1. Fuzzy Partitions and Induced Measures -/

section FuzzyPartitionDefs

variable {Ω I : Type*}

/-- A fuzzy decomposition (or fuzzy partition) of $\Omega$ with classes $I$ is a map
$a : \Omega \to I \to [0, 1]$ such that $\sum_{i \in I} a(x, i) = 1$ for all $x \in \Omega$ and
every class $i \in I$ has at least one state $x$ with $a(x, i) > 0$ (Section 1.2, line 119). -/
def IsFuzzyPartition [Fintype I] (a : Ω → I → ℝ) : Prop :=
  (∀ x : Ω, ∀ i : I, 0 ≤ a x i ∧ a x i ≤ 1) ∧
  (∀ x : Ω, ∑ i : I, a x i = 1) ∧
  (∀ i : I, ∃ x : Ω, 0 < a x i)

/-- Class $\Lambda_i = \{x \in \Omega \mid a_i(x) > 0\}$ as a finite subset of $\Omega$. -/
noncomputable def fuzzyClass [Fintype Ω] (a : Ω → I → ℝ) (i : I) : Finset Ω :=
  by
    classical
    exact univ.filter (fun x : Ω ↦ 0 < a x i)

/-- Membership criterion for `fuzzyClass`. -/
@[simp]
theorem mem_fuzzyClass [Fintype Ω] {a : Ω → I → ℝ} {i : I} {x : Ω} :
    x ∈ fuzzyClass a i ↔ 0 < a x i := by
  classical
  simp [fuzzyClass]

/-- Subtype carrier $\Lambda_i = \{x \in \Omega \mid a_i(x) > 0\}$ for class $i$. -/
abbrev FuzzyBlock [Fintype Ω] (a : Ω → I → ℝ) (i : I) : Type _ :=
  {x : Ω // x ∈ fuzzyClass a i}

/-- Nonemptiness of `FuzzyBlock a i` under `IsFuzzyPartition a`. -/
lemma nonempty_fuzzyBlock [Fintype Ω] [Fintype I] {a : Ω → I → ℝ}
    (ha : IsFuzzyPartition a) (i : I) :
    Nonempty (FuzzyBlock a i) := by
  obtain ⟨x, hx⟩ := ha.2.2 i
  exact ⟨⟨x, mem_fuzzyClass.mpr hx⟩⟩

/-- Nonemptiness of the class index type `I` when `Ω` is nonempty and `IsFuzzyPartition a`. -/
lemma nonempty_of_isFuzzyPartition [Nonempty Ω] [Fintype I] {a : Ω → I → ℝ}
    (ha : IsFuzzyPartition a) :
    Nonempty I := by
  obtain ⟨x₀⟩ := ‹Nonempty Ω›
  by_contra hI
  rw [not_nonempty_iff] at hI
  have hsum := ha.2.1 x₀
  simp at hsum

/-- Projection probability measure $\hat{\pi}(i) = \sum_{x \in \Lambda_i} a_i(x) \pi(x)$
on $I$ (Section 1.3, line 128). -/
def fuzzyProjMeasure [Fintype Ω] (π : Ω → ℝ) (a : Ω → I → ℝ) (i : I) : ℝ :=
  ∑ x : Ω, a x i * π x

/-- Definitional unfolding of `fuzzyProjMeasure`. -/
lemma fuzzyProjMeasure_def [Fintype Ω] (π : Ω → ℝ) (a : Ω → I → ℝ) (i : I) :
    fuzzyProjMeasure π a i = ∑ x : Ω, a x i * π x :=
  rfl

/-- `fuzzyProjMeasure π a i` equals the sum restricted to $\Lambda_i$. -/
theorem fuzzyProjMeasure_eq_sum_class [Fintype Ω] {π : Ω → ℝ} {a : Ω → I → ℝ}
    (ha : ∀ x i, 0 ≤ a x i) (i : I) :
    fuzzyProjMeasure π a i = ∑ x ∈ fuzzyClass a i, a x i * π x := by
  rw [fuzzyProjMeasure_def]
  symm
  refine sum_subset (subset_univ _) fun x _ hx ↦ ?_
  rw [mem_fuzzyClass, not_lt] at hx
  have h0 : a x i = 0 := le_antisymm hx (ha x i)
  simp [h0]

/-- Positivity of `fuzzyProjMeasure π a i` when `π` is strictly positive on `Ω`. -/
theorem fuzzyProjMeasure_pos [Fintype Ω] [Fintype I] {π : Ω → ℝ} (hπ_pos : ∀ x, 0 < π x)
    {a : Ω → I → ℝ} (ha : IsFuzzyPartition a) (i : I) :
    0 < fuzzyProjMeasure π a i := by
  obtain ⟨x₀, hx₀⟩ := ha.2.2 i
  exact lt_of_lt_of_le (mul_pos hx₀ (hπ_pos x₀))
    (single_le_sum (fun x _ ↦ mul_nonneg (ha.1 x i).1 (hπ_pos x).le) (mem_univ x₀))

/-- `fuzzyProjMeasure π a` is a probability distribution on `I`. -/
theorem isProbDist_fuzzyProjMeasure [Fintype Ω] [Fintype I] {π : Ω → ℝ} (hπ : IsProbDist π)
    {a : Ω → I → ℝ} (ha : IsFuzzyPartition a) :
    IsProbDist (fuzzyProjMeasure π a) where
  left i := sum_nonneg fun x _ ↦ mul_nonneg (ha.1 x i).1 (hπ.nonneg x)
  right := by
    simp only [fuzzyProjMeasure_def]
    rw [sum_comm]
    have hrow : ∀ x : Ω, ∑ i : I, a x i * π x = π x := by
      intro x
      rw [← sum_mul, ha.2.1 x, one_mul]
    simp only [hrow, hπ.sum_eq_one]

/-- Class conditional probability measure $\pi_i(x) = \frac{a_i(x) \pi(x)}{\hat{\pi}(i)}$
on $\Lambda_i$ (Section 1.3, line 130). -/
noncomputable def fuzzyBlockMeasure [Fintype Ω] (π : Ω → ℝ) (a : Ω → I → ℝ) (i : I)
    (u : FuzzyBlock a i) : ℝ :=
  a u.1 i * π u.1 / fuzzyProjMeasure π a i

/-- Definitional unfolding of `fuzzyBlockMeasure`. -/
lemma fuzzyBlockMeasure_def [Fintype Ω] (π : Ω → ℝ) (a : Ω → I → ℝ) (i : I)
    (u : FuzzyBlock a i) :
    fuzzyBlockMeasure π a i u = a u.1 i * π u.1 / fuzzyProjMeasure π a i :=
  rfl

/-- Positivity of `fuzzyBlockMeasure` on `FuzzyBlock a i` when `π` is strictly positive. -/
theorem fuzzyBlockMeasure_pos [Fintype Ω] [Fintype I] {π : Ω → ℝ} (hπ_pos : ∀ x, 0 < π x)
    {a : Ω → I → ℝ} (ha : IsFuzzyPartition a) (i : I) (u : FuzzyBlock a i) :
    0 < fuzzyBlockMeasure π a i u :=
  div_pos (mul_pos (mem_fuzzyClass.mp u.2) (hπ_pos u.1)) (fuzzyProjMeasure_pos hπ_pos ha i)

/-- `fuzzyBlockMeasure π a i` is a probability distribution on `FuzzyBlock a i`. -/
theorem isProbDist_fuzzyBlockMeasure [Fintype Ω] [Fintype I] {π : Ω → ℝ}
    (hπ_pos : ∀ x, 0 < π x) {a : Ω → I → ℝ} (ha : IsFuzzyPartition a) (i : I) :
    IsProbDist (fuzzyBlockMeasure π a i) where
  left u := (fuzzyBlockMeasure_pos hπ_pos ha i u).le
  right := by
    simp only [fuzzyBlockMeasure_def, ← sum_div]
    have hsum : ∑ u : FuzzyBlock a i, a u.1 i * π u.1 = fuzzyProjMeasure π a i := by
      rw [fuzzyProjMeasure_eq_sum_class (fun x j ↦ (ha.1 x j).1) i]
      exact Finset.sum_coe_sort (fuzzyClass a i) (fun x ↦ a x i * π x)
    rw [hsum]
    exact div_self (fuzzyProjMeasure_pos hπ_pos ha i).ne'

/-- Restriction of a function $f : \Omega \to \mathbb{R}$ to $\Lambda_i$. -/
def restrictToBlock [Fintype Ω] (a : Ω → I → ℝ) (i : I) (f : Ω → ℝ) (u : FuzzyBlock a i) : ℝ :=
  f u.1

/-- Projected function $\hat{f}(i) = \mathbb{E}_{\pi_i}[f|_{\Lambda_i}]$ on $I$
(Section 3, line 288). -/
noncomputable def fuzzyProjFunc [Fintype Ω] (π : Ω → ℝ) (a : Ω → I → ℝ) (f : Ω → ℝ) (i : I) : ℝ :=
  expectation (fuzzyBlockMeasure π a i) (restrictToBlock a i f)

/-- Identity $\hat{\pi}(i) \hat{f}(i) = \sum_{x \in \Omega} a_i(x) \pi(x) f(x)$. -/
theorem fuzzyProjMeasure_mul_fuzzyProjFunc [Fintype Ω] [Fintype I] {π : Ω → ℝ}
    (hπ_pos : ∀ x, 0 < π x) {a : Ω → I → ℝ} (ha : IsFuzzyPartition a) (f : Ω → ℝ) (i : I) :
    fuzzyProjMeasure π a i * fuzzyProjFunc π a f i = ∑ x : Ω, a x i * π x * f x := by
  have hpi := fuzzyProjMeasure_pos hπ_pos ha i
  simp only [fuzzyProjFunc, expectation_def, fuzzyBlockMeasure_def, restrictToBlock]
  have hterm : ∀ u : FuzzyBlock a i,
      a u.1 i * π u.1 / fuzzyProjMeasure π a i * f u.1 =
        (a u.1 i * π u.1 * f u.1) / fuzzyProjMeasure π a i := fun _ ↦ by ring
  simp only [hterm, ← sum_div]
  rw [mul_div_cancel₀ _ hpi.ne', Finset.sum_coe_sort (fuzzyClass a i) (fun x ↦ a x i * π x * f x)]
  refine sum_subset (subset_univ _) fun x _ hx ↦ ?_
  rw [mem_fuzzyClass, not_lt] at hx
  have h0 : a x i = 0 := le_antisymm hx (ha.1 x i).1
  simp [h0]

/-- Expectation preservation $\mathbb{E}_{\hat{\pi}}[\hat{f}] = \mathbb{E}_\pi[f]$. -/
theorem expectation_fuzzyProjFunc [Fintype Ω] [Fintype I] {π : Ω → ℝ} (hπ_pos : ∀ x, 0 < π x)
    {a : Ω → I → ℝ} (ha : IsFuzzyPartition a) (f : Ω → ℝ) :
    expectation (fuzzyProjMeasure π a) (fuzzyProjFunc π a f) = expectation π f := by
  simp only [expectation_def, fuzzyProjMeasure_mul_fuzzyProjFunc hπ_pos ha f]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  have hrow : ∑ i : I, a x i * π x * f x = (∑ i : I, a x i) * (π x * f x) := by
    rw [sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring
  rw [hrow, ha.2.1 x, one_mul]

/-- Positivity of $\hat{f}(i)$ when $f > 0$ on $\Omega$. -/
theorem fuzzyProjFunc_pos [Fintype Ω] [Fintype I] {π : Ω → ℝ} (hπ_pos : ∀ x, 0 < π x)
    {a : Ω → I → ℝ} (ha : IsFuzzyPartition a) {f : Ω → ℝ} (hf : ∀ x, 0 < f x) (i : I) :
    0 < fuzzyProjFunc π a f i :=
  expectation_pos (isProbDist_fuzzyBlockMeasure hπ_pos ha i)
    (fuzzyBlockMeasure_pos hπ_pos ha i) (fun u ↦ hf u.1)

end FuzzyPartitionDefs

/-! ### 2. Projection Chain, Restriction Chains, and Couplings -/

section InducedChains

variable {Ω I : Type*} [Fintype Ω]

/-- Projection Markov generator $\hat{Q}$ on $I$ (Section 1.3, lines 131–133):
$\hat{Q}(i, j) = \frac{1}{\hat{\pi}(i)} \sum_{x \in \Omega} \sum_{y \ne x}
a_i(x) a_j(y) \pi(x) Q(x, y)$ for $i \ne j$, with zero row sums. -/
noncomputable def fuzzyProjGen [Fintype I] [DecidableEq Ω] [DecidableEq I]
    (Q : Matrix Ω Ω ℝ) (π : Ω → ℝ) (a : Ω → I → ℝ) :
    Matrix I I ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      -∑ k ∈ univ.erase i, (1 / fuzzyProjMeasure π a i) *
        ∑ x : Ω, ∑ y ∈ univ.erase x, a x i * a y k * π x * Q x y
    else
      (1 / fuzzyProjMeasure π a i) *
        ∑ x : Ω, ∑ y ∈ univ.erase x, a x i * a y j * π x * Q x y

/-- Off-diagonal entries of `fuzzyProjGen`. -/
@[simp]
theorem fuzzyProjGen_apply_of_ne [Fintype I] [DecidableEq Ω] [DecidableEq I]
    (Q : Matrix Ω Ω ℝ) (π : Ω → ℝ) (a : Ω → I → ℝ)
    {i j : I} (hij : i ≠ j) :
    fuzzyProjGen Q π a i j =
      (1 / fuzzyProjMeasure π a i) *
        ∑ x : Ω, ∑ y ∈ univ.erase x, a x i * a y j * π x * Q x y := by
  simp [fuzzyProjGen, hij]

/-- Diagonal entries of `fuzzyProjGen`. -/
theorem fuzzyProjGen_apply_self [Fintype I] [DecidableEq Ω] [DecidableEq I]
    (Q : Matrix Ω Ω ℝ) (π : Ω → ℝ) (a : Ω → I → ℝ) (i : I) :
    fuzzyProjGen Q π a i i =
      -∑ k ∈ univ.erase i, fuzzyProjGen Q π a i k := by
  simp only [fuzzyProjGen, Matrix.of_apply, ↓reduceIte]
  congr 1
  refine sum_congr rfl fun k hk ↦ ?_
  have hik : i ≠ k := Ne.symm (mem_erase.mp hk).1
  simp [hik]

/-- `fuzzyProjGen Q π a` is a continuous-time Markov generator on `I`. -/
theorem isMarkovGenerator_fuzzyProjGen [Fintype I] [DecidableEq Ω] [DecidableEq I]
    {Q : Matrix Ω Ω ℝ} {π : Ω → ℝ} {a : Ω → I → ℝ}
    (hQ : IsMarkovGenerator Q) (hπ_pos : ∀ x, 0 < π x) (ha : IsFuzzyPartition a) :
    IsMarkovGenerator (fuzzyProjGen Q π a) where
  left i j hij := by
    rw [fuzzyProjGen_apply_of_ne Q π a hij]
    refine mul_nonneg (one_div_nonneg.mpr (fuzzyProjMeasure_pos hπ_pos ha i).le) ?_
    refine sum_nonneg fun x _ ↦ sum_nonneg fun y hy ↦ ?_
    have hxy : x ≠ y := Ne.symm (mem_erase.mp hy).1
    have h1 : 0 ≤ a x i * a y j := mul_nonneg (ha.1 x i).1 (ha.1 y j).1
    exact mul_nonneg (mul_nonneg h1 (hπ_pos x).le) (hQ.1 x y hxy)
  right i := by
    rw [← add_sum_erase _ _ (mem_univ i), fuzzyProjGen_apply_self]
    ring

/-- `fuzzyProjGen Q π a` is reversible with respect to `fuzzyProjMeasure π a`. -/
theorem isReversibleMeasure_fuzzyProjGen [Fintype I] [DecidableEq Ω] [DecidableEq I]
    {Q : Matrix Ω Ω ℝ} {π : Ω → ℝ} {a : Ω → I → ℝ}
    (hrev : IsReversibleMeasure Q π) (hπ_pos : ∀ x, 0 < π x) (ha : IsFuzzyPartition a) :
    IsReversibleMeasure (fuzzyProjGen Q π a) (fuzzyProjMeasure π a) := by
  intro i j
  by_cases hij : i = j
  · subst hij; rfl
  · have hpi := fuzzyProjMeasure_pos hπ_pos ha i
    have hpj := fuzzyProjMeasure_pos hπ_pos ha j
    rw [fuzzyProjGen_apply_of_ne Q π a hij, fuzzyProjGen_apply_of_ne Q π a (Ne.symm hij)]
    have hlhs : fuzzyProjMeasure π a i * ((1 / fuzzyProjMeasure π a i) *
        ∑ x : Ω, ∑ y ∈ univ.erase x, a x i * a y j * π x * Q x y) =
        ∑ x : Ω, ∑ y ∈ univ.erase x, a x i * a y j * π x * Q x y := by
      field_simp [hpi.ne']
    have hrhs : fuzzyProjMeasure π a j * ((1 / fuzzyProjMeasure π a j) *
        ∑ x : Ω, ∑ y ∈ univ.erase x, a x j * a y i * π x * Q x y) =
        ∑ x : Ω, ∑ y ∈ univ.erase x, a x j * a y i * π x * Q x y := by
      field_simp [hpj.ne']
    rw [hlhs, hrhs]
    have hpair : ∀ i' j' : I,
        ∑ x : Ω, ∑ y ∈ univ.erase x, a x i' * a y j' * π x * Q x y =
          ∑ p ∈ univ.filter (fun p : Ω × Ω ↦ p.1 ≠ p.2),
            a p.1 i' * a p.2 j' * π p.1 * Q p.1 p.2 := by
      intro i' j'
      rw [sum_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [← sum_filter]
      congr 1
      ext y
      simp [ne_comm]
    rw [hpair i j, hpair j i]
    refine sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp ⊢
      exact Ne.symm hp
    · intro p₁ _ p₂ _ h
      exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro q hq
      simp only [mem_filter, mem_univ, true_and] at hq
      exact ⟨(q.2, q.1), by simp [Ne.symm hq], rfl⟩
    · intro p _
      have hrev_p := hrev p.1 p.2
      calc a p.1 i * a p.2 j * π p.1 * Q p.1 p.2
          = a p.1 i * a p.2 j * (π p.1 * Q p.1 p.2) := by ring
        _ = a p.1 i * a p.2 j * (π p.2 * Q p.2 p.1) := by rw [hrev_p]
        _ = a p.2 j * a p.1 i * π p.2 * Q p.2 p.1 := by ring

/-- Restriction Markov generator $Q_i$ on $\Lambda_i$ (Section 1.3, line 133):
$Q_i(u, w) = a_i(w) Q(u, w)$ for $u \ne w$ and $Q_i(u, u) = -\sum_{w \ne u} Q_i(u, w)$. -/
noncomputable def fuzzyRestrGen [DecidableEq Ω] (Q : Matrix Ω Ω ℝ) (a : Ω → I → ℝ) (i : I) :
    Matrix (FuzzyBlock a i) (FuzzyBlock a i) ℝ :=
  Matrix.of fun u w ↦
    if u = w then
      -∑ v ∈ univ.erase u, a v.1 i * Q u.1 v.1
    else
      a w.1 i * Q u.1 w.1

/-- Off-diagonal entries of `fuzzyRestrGen`. -/
@[simp]
theorem fuzzyRestrGen_apply_of_ne [DecidableEq Ω] (Q : Matrix Ω Ω ℝ) (a : Ω → I → ℝ) (i : I)
    {u w : FuzzyBlock a i} (huw : u ≠ w) :
    fuzzyRestrGen Q a i u w = a w.1 i * Q u.1 w.1 := by
  simp [fuzzyRestrGen, huw]

/-- Diagonal entries of `fuzzyRestrGen`. -/
theorem fuzzyRestrGen_apply_self [DecidableEq Ω] (Q : Matrix Ω Ω ℝ) (a : Ω → I → ℝ) (i : I)
    (u : FuzzyBlock a i) :
    fuzzyRestrGen Q a i u u = -∑ v ∈ univ.erase u, fuzzyRestrGen Q a i u v := by
  simp only [fuzzyRestrGen, Matrix.of_apply, ↓reduceIte]
  congr 1
  refine sum_congr rfl fun v hv ↦ ?_
  have huv : u ≠ v := Ne.symm (mem_erase.mp hv).1
  simp [huv]

/-- `fuzzyRestrGen Q a i` is a continuous-time Markov generator on `FuzzyBlock a i`. -/
theorem isMarkovGenerator_fuzzyRestrGen [Fintype I] [DecidableEq Ω]
    {Q : Matrix Ω Ω ℝ} {a : Ω → I → ℝ}
    (hQ : IsMarkovGenerator Q) (ha : IsFuzzyPartition a) (i : I) :
    IsMarkovGenerator (fuzzyRestrGen Q a i) where
  left u w huw := by
    rw [fuzzyRestrGen_apply_of_ne Q a i huw]
    have huw' : u.1 ≠ w.1 := fun h ↦ huw (Subtype.ext h)
    exact mul_nonneg (ha.1 w.1 i).1 (hQ.1 u.1 w.1 huw')
  right u := by
    rw [← add_sum_erase _ _ (mem_univ u), fuzzyRestrGen_apply_self]
    ring

/-- `fuzzyRestrGen Q a i` is reversible with respect to `fuzzyBlockMeasure π a i`. -/
theorem isReversibleMeasure_fuzzyRestrGen [DecidableEq Ω]
    {Q : Matrix Ω Ω ℝ} {π : Ω → ℝ} {a : Ω → I → ℝ}
    (hrev : IsReversibleMeasure Q π) (i : I) :
    IsReversibleMeasure (fuzzyRestrGen Q a i) (fuzzyBlockMeasure π a i) := by
  intro u w
  by_cases huw : u = w
  · subst huw; rfl
  · rw [fuzzyRestrGen_apply_of_ne Q a i huw, fuzzyRestrGen_apply_of_ne Q a i (Ne.symm huw)]
    simp only [fuzzyBlockMeasure_def]
    have hrev_uw := hrev u.1 w.1
    calc a u.1 i * π u.1 / fuzzyProjMeasure π a i * (a w.1 i * Q u.1 w.1)
        = (a u.1 i * a w.1 i * (π u.1 * Q u.1 w.1)) / fuzzyProjMeasure π a i := by ring
      _ = (a u.1 i * a w.1 i * (π w.1 * Q w.1 u.1)) / fuzzyProjMeasure π a i := by rw [hrev_uw]
      _ = a w.1 i * π w.1 / fuzzyProjMeasure π a i * (a u.1 i * Q w.1 u.1) := by ring

variable [Fintype I] [DecidableEq Ω] [DecidableEq I]

/-- A family of probability distributions $\kappa_{ij}$ on $\Lambda_i \times \Lambda_j$ for
$i \ne j$ with $\hat{Q}(i, j) > 0$ is a valid system of couplings of $(\pi_i, \pi_j)$
(Section 1.3, lines 138–139). -/
def IsBlockCoupling (Q : Matrix Ω Ω ℝ) (π : Ω → ℝ) (a : Ω → I → ℝ)
    (κ : (i j : I) → FuzzyBlock a i → FuzzyBlock a j → ℝ) : Prop :=
  ∀ ⦃i j : I⦄, i ≠ j → 0 < fuzzyProjGen Q π a i j →
    (∀ (u : FuzzyBlock a i) (w : FuzzyBlock a j), 0 ≤ κ i j u w) ∧
    (∀ u : FuzzyBlock a i, ∑ w : FuzzyBlock a j, κ i j u w = fuzzyBlockMeasure π a i u) ∧
    (∀ w : FuzzyBlock a j, ∑ u : FuzzyBlock a i, κ i j u w = fuzzyBlockMeasure π a j w)

/-- Coupling quality $\chi$ of a coupling system $\kappa$ (Section 1.3, line 140):
$\chi = \min \frac{a_i(x) a_j(y) \pi(x) Q(x, y)}{\hat{\pi}(i) \hat{Q}(i, j) \kappa_{ij}(x, y)}$
over all $(i, j, x, y)$ with $i \ne j$, $\hat{Q}(i, j) > 0$, $x \ne y$, and
$\kappa_{ij}(x, y) > 0$ (and $0$ if the support is empty). -/
noncomputable def couplingQuality (Q : Matrix Ω Ω ℝ) (π : Ω → ℝ) (a : Ω → I → ℝ)
    (κ : (i j : I) → FuzzyBlock a i → FuzzyBlock a j → ℝ) : ℝ :=
  let S : Finset ℝ :=
    univ.biUnion fun i : I ↦
      (univ.erase i).biUnion fun j : I ↦
        if 0 < fuzzyProjGen Q π a i j then
          univ.biUnion fun u : FuzzyBlock a i ↦
            (univ.filter fun w : FuzzyBlock a j ↦ u.1 ≠ w.1 ∧ 0 < κ i j u w).image fun w ↦
              (a u.1 i * a w.1 j * π u.1 * Q u.1 w.1) /
                (fuzzyProjMeasure π a i * fuzzyProjGen Q π a i j * κ i j u w)
        else
          ∅
  if h : S.Nonempty then S.min' h else 0

/-- Nonnegativity of `couplingQuality`. -/
theorem couplingQuality_nonneg {Q : Matrix Ω Ω ℝ} {π : Ω → ℝ} {a : Ω → I → ℝ}
    (hQ : IsMarkovGenerator Q) (hπ_pos : ∀ x, 0 < π x) (ha : IsFuzzyPartition a)
    (κ : (i j : I) → FuzzyBlock a i → FuzzyBlock a j → ℝ) :
    0 ≤ couplingQuality Q π a κ := by
  dsimp only [couplingQuality]
  split_ifs with hne
  · rw [Finset.le_min'_iff]
    intro r hr
    simp only [mem_biUnion, mem_univ, true_and, mem_erase] at hr
    obtain ⟨i, j, hji, hr2⟩ := hr
    split_ifs at hr2 with hQij
    · simp only [mem_biUnion, mem_univ, true_and, mem_image, mem_filter] at hr2
      obtain ⟨u, w, ⟨huw, hkuw⟩, rfl⟩ := hr2
      have hnum : 0 ≤ a u.1 i * a w.1 j * π u.1 * Q u.1 w.1 :=
        mul_nonneg (mul_nonneg (mul_nonneg (ha.1 u.1 i).1 (ha.1 w.1 j).1) (hπ_pos u.1).le)
          (hQ.1 u.1 w.1 huw)
      have hden : 0 < fuzzyProjMeasure π a i * fuzzyProjGen Q π a i j * κ i j u w :=
        mul_pos (mul_pos (fuzzyProjMeasure_pos hπ_pos ha i) hQij) hkuw
      exact div_nonneg hnum hden.le
    · simp at hr2
  · exact le_rfl

/-- Fundamental ratio inequality for `couplingQuality` (Section 3, line 321):
$\chi \hat{\pi}(i) \hat{Q}(i, j) \kappa_{ij}(u, w) \le a_i(u) a_j(w) \pi(u) Q(u, w)$
for all $i \ne j$, $\hat{Q}(i, j) > 0$, $u \in \Lambda_i$, $w \in \Lambda_j$. -/
theorem couplingQuality_spec {Q : Matrix Ω Ω ℝ} {π : Ω → ℝ} {a : Ω → I → ℝ}
    (hQ : IsMarkovGenerator Q) (hπ_pos : ∀ x, 0 < π x) (ha : IsFuzzyPartition a)
    {κ : (i j : I) → FuzzyBlock a i → FuzzyBlock a j → ℝ}
    (hκ : IsBlockCoupling Q π a κ)
    {i j : I} (hij : i ≠ j) (hQij : 0 < fuzzyProjGen Q π a i j)
    (u : FuzzyBlock a i) (w : FuzzyBlock a j) (huw : u.1 ≠ w.1) :
    couplingQuality Q π a κ * fuzzyProjMeasure π a i * fuzzyProjGen Q π a i j * κ i j u w ≤
      a u.1 i * a w.1 j * π u.1 * Q u.1 w.1 := by
  have hkuw_nn : 0 ≤ κ i j u w := (hκ hij hQij).1 u w
  rcases eq_or_lt_of_le hkuw_nn with hkuw0 | hkuw_pos
  · rw [← hkuw0, mul_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (ha.1 u.1 i).1 (ha.1 w.1 j).1) (hπ_pos u.1).le)
      (hQ.1 u.1 w.1 huw)
  · set r : ℝ := (a u.1 i * a w.1 j * π u.1 * Q u.1 w.1) /
        (fuzzyProjMeasure π a i * fuzzyProjGen Q π a i j * κ i j u w)
    have hmem : r ∈
        (univ.biUnion fun i' : I ↦
          (univ.erase i').biUnion fun j' : I ↦
            if 0 < fuzzyProjGen Q π a i' j' then
              univ.biUnion fun u' : FuzzyBlock a i' ↦
                (univ.filter fun w' : FuzzyBlock a j' ↦ u'.1 ≠ w'.1 ∧ 0 < κ i' j' u' w').image
                  fun w' ↦ (a u'.1 i' * a w'.1 j' * π u'.1 * Q u'.1 w'.1) /
                    (fuzzyProjMeasure π a i' * fuzzyProjGen Q π a i' j' * κ i' j' u' w')
            else ∅) := by
      simp only [mem_biUnion, mem_univ, true_and, mem_erase]
      refine ⟨i, j, ⟨Ne.symm hij, trivial⟩, ?_⟩
      simp only [hQij, ↓reduceIte, mem_biUnion, mem_univ, true_and, mem_image, mem_filter]
      exact ⟨u, w, ⟨huw, hkuw_pos⟩, rfl⟩
    have hle : couplingQuality Q π a κ ≤ r := by
      dsimp only [couplingQuality]
      split_ifs with hne
      · exact min'_le _ _ hmem
      · exact absurd ⟨r, hmem⟩ hne
    have hden : 0 < fuzzyProjMeasure π a i * fuzzyProjGen Q π a i j * κ i j u w :=
      mul_pos (mul_pos (fuzzyProjMeasure_pos hπ_pos ha i) hQij) hkuw_pos
    have hmul := mul_le_mul_of_nonneg_right hle hden.le
    dsimp only [r] at hmul
    rw [div_mul_cancel₀ _ hden.ne'] at hmul
    calc couplingQuality Q π a κ * fuzzyProjMeasure π a i * fuzzyProjGen Q π a i j * κ i j u w
        = couplingQuality Q π a κ *
            (fuzzyProjMeasure π a i * fuzzyProjGen Q π a i j * κ i j u w) := by ring
      _ ≤ a u.1 i * a w.1 j * π u.1 * Q u.1 w.1 := hmul

/-- Lower bound characterization for `couplingQuality` when at least one active cross-block pair
exists. -/
theorem le_couplingQuality {Q : Matrix Ω Ω ℝ} {π : Ω → ℝ} {a : Ω → I → ℝ}
    (hπ_pos : ∀ x, 0 < π x) (ha : IsFuzzyPartition a)
    {κ : (i j : I) → FuzzyBlock a i → FuzzyBlock a j → ℝ}
    (hex : ∃ (i j : I) (u : FuzzyBlock a i) (w : FuzzyBlock a j),
      i ≠ j ∧ 0 < fuzzyProjGen Q π a i j ∧ u.1 ≠ w.1 ∧ 0 < κ i j u w)
    {c : ℝ}
    (hc : ∀ ⦃i j : I⦄ (u : FuzzyBlock a i) (w : FuzzyBlock a j),
      i ≠ j → 0 < fuzzyProjGen Q π a i j → u.1 ≠ w.1 → 0 < κ i j u w →
      c * fuzzyProjMeasure π a i * fuzzyProjGen Q π a i j * κ i j u w ≤
        a u.1 i * a w.1 j * π u.1 * Q u.1 w.1) :
    c ≤ couplingQuality Q π a κ := by
  dsimp only [couplingQuality]
  split_ifs with hne
  · rw [Finset.le_min'_iff]
    intro r hr
    simp only [mem_biUnion, mem_univ, true_and, mem_erase] at hr
    obtain ⟨i, j, ⟨hji, _⟩, hr2⟩ := hr
    split_ifs at hr2 with hQij
    · simp only [mem_biUnion, mem_univ, true_and, mem_image, mem_filter] at hr2
      obtain ⟨u, w, ⟨huw, hkuw⟩, rfl⟩ := hr2
      have hden : 0 < fuzzyProjMeasure π a i * fuzzyProjGen Q π a i j * κ i j u w :=
        mul_pos (mul_pos (fuzzyProjMeasure_pos hπ_pos ha i) hQij) hkuw
      rw [le_div_iff₀ hden]
      have hstep := hc u w (Ne.symm hji) hQij huw hkuw
      linarith [show c * (fuzzyProjMeasure π a i * fuzzyProjGen Q π a i j * κ i j u w) =
        c * fuzzyProjMeasure π a i * fuzzyProjGen Q π a i j * κ i j u w by ring]
    · simp at hr2
  · exfalso
    obtain ⟨i, j, u, w, hij, hQij, huw, hkuw⟩ := hex
    apply hne
    refine ⟨(a u.1 i * a w.1 j * π u.1 * Q u.1 w.1) /
      (fuzzyProjMeasure π a i * fuzzyProjGen Q π a i j * κ i j u w), ?_⟩
    simp only [mem_biUnion, mem_univ, true_and, mem_erase]
    refine ⟨i, j, ⟨Ne.symm hij, trivial⟩, ?_⟩
    simp only [hQij, ↓reduceIte, mem_biUnion, mem_univ, true_and, mem_image, mem_filter]
    exact ⟨u, w, ⟨huw, hkuw⟩, rfl⟩

end InducedChains

/-! ### 3. Decompositions of Variance, Entropy, and Dirichlet Forms (Section 3) -/

section Decompositions

variable {Ω I : Type*} [Fintype Ω] [Fintype I]

/-- Variance decomposition along a fuzzy partition (Section 3, lines 290–298):
$\mathrm{Var}_\pi(f) = \sum_{i \in I} \hat{\pi}(i) \mathrm{Var}_{\pi_i}(f|_{\Lambda_i}) +
  \mathrm{Var}_{\hat{\pi}}(\hat{f})$. -/
theorem variance_fuzzy_decomp {π : Ω → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {a : Ω → I → ℝ} (ha : IsFuzzyPartition a) (f : Ω → ℝ) :
    variance π f =
      (∑ i : I, fuzzyProjMeasure π a i *
        variance (fuzzyBlockMeasure π a i) (restrictToBlock a i f)) +
      variance (fuzzyProjMeasure π a) (fuzzyProjFunc π a f) := by
  have hpihat := isProbDist_fuzzyProjMeasure hπ ha
  have hpi_block : ∀ i : I, IsProbDist (fuzzyBlockMeasure π a i) :=
    isProbDist_fuzzyBlockMeasure hπ_pos ha
  have h1 : ∑ i : I, fuzzyProjMeasure π a i *
      variance (fuzzyBlockMeasure π a i) (restrictToBlock a i f) =
      expectation π (fun x ↦ f x ^ 2) -
        ∑ i : I, fuzzyProjMeasure π a i * (fuzzyProjFunc π a f i) ^ 2 := by
    have hterm : ∀ i : I, fuzzyProjMeasure π a i *
        variance (fuzzyBlockMeasure π a i) (restrictToBlock a i f) =
        (∑ x : Ω, a x i * π x * f x ^ 2) -
          fuzzyProjMeasure π a i * (fuzzyProjFunc π a f i) ^ 2 := by
      intro i
      rw [variance_def, mul_sub]
      congr 1
      have hf2 := fuzzyProjMeasure_mul_fuzzyProjFunc hπ_pos ha (fun x ↦ f x ^ 2) i
      dsimp only [fuzzyProjFunc, restrictToBlock] at hf2 ⊢
      exact hf2
    simp only [hterm, sum_sub_distrib]
    congr 1
    rw [sum_comm]
    simp only [expectation_def]
    refine sum_congr rfl fun x _ ↦ ?_
    have hrow : ∑ i : I, a x i * π x * f x ^ 2 = (∑ i : I, a x i) * (π x * f x ^ 2) := by
      rw [sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring
    rw [hrow, ha.2.1 x, one_mul]
  have h2 : variance (fuzzyProjMeasure π a) (fuzzyProjFunc π a f) =
      (∑ i : I, fuzzyProjMeasure π a i * (fuzzyProjFunc π a f i) ^ 2) -
        (expectation π f) ^ 2 := by
    rw [variance_def, expectation_fuzzyProjFunc hπ_pos ha f]
    rfl
  rw [variance_def, h1, h2]
  ring

/-- Entropy decomposition along a fuzzy partition (Section 3, lines 300–306):
$\mathrm{Ent}_\pi(f) = \sum_{i \in I} \hat{\pi}(i) \mathrm{Ent}_{\pi_i}(f|_{\Lambda_i}) +
  \mathrm{Ent}_{\hat{\pi}}(\hat{f})$ for $f > 0$. -/
theorem entropy_fuzzy_decomp {π : Ω → ℝ} (hπ_pos : ∀ x, 0 < π x)
    {a : Ω → I → ℝ} (ha : IsFuzzyPartition a) {f : Ω → ℝ} (_hf : ∀ x, 0 < f x) :
    entropy π f =
      (∑ i : I, fuzzyProjMeasure π a i *
        entropy (fuzzyBlockMeasure π a i) (restrictToBlock a i f)) +
      entropy (fuzzyProjMeasure π a) (fuzzyProjFunc π a f) := by
  have h1 : ∑ i : I, fuzzyProjMeasure π a i *
      entropy (fuzzyBlockMeasure π a i) (restrictToBlock a i f) =
      expectation π (fun x ↦ f x * Real.log (f x)) -
        ∑ i : I, fuzzyProjMeasure π a i *
          (fuzzyProjFunc π a f i * Real.log (fuzzyProjFunc π a f i)) := by
    have hterm : ∀ i : I, fuzzyProjMeasure π a i *
        entropy (fuzzyBlockMeasure π a i) (restrictToBlock a i f) =
        (∑ x : Ω, a x i * π x * (f x * Real.log (f x))) -
          fuzzyProjMeasure π a i *
            (fuzzyProjFunc π a f i * Real.log (fuzzyProjFunc π a f i)) := by
      intro i
      rw [entropy_def, mul_sub]
      congr 1
      have hfl := fuzzyProjMeasure_mul_fuzzyProjFunc hπ_pos ha (fun x ↦ f x * Real.log (f x)) i
      dsimp only [fuzzyProjFunc, restrictToBlock] at hfl ⊢
      exact hfl
    simp only [hterm, sum_sub_distrib]
    congr 1
    rw [sum_comm]
    simp only [expectation_def]
    refine sum_congr rfl fun x _ ↦ ?_
    have hrow : ∑ i : I, a x i * π x * (f x * Real.log (f x)) =
        (∑ i : I, a x i) * (π x * (f x * Real.log (f x))) := by
      rw [sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring
    rw [hrow, ha.2.1 x, one_mul]
  have h2 : entropy (fuzzyProjMeasure π a) (fuzzyProjFunc π a f) =
      (∑ i : I, fuzzyProjMeasure π a i *
        (fuzzyProjFunc π a f i * Real.log (fuzzyProjFunc π a f i))) -
        expectation π f * Real.log (expectation π f) := by
    rw [entropy_def, expectation_fuzzyProjFunc hπ_pos ha f]
    rfl
  rw [entropy_def, h1, h2]
  ring

/-- Intra-block Dirichlet sum identity (Section 3, line 316):
$\frac{1}{2} \sum_{i \in I} \sum_{x, y \in \Omega} a_i(x) \pi(x) a_i(y) Q(x, y) \Psi(g(x), g(y)) =
  \sum_{i \in I} \hat{\pi}(i) \mathcal{E}_{Q_i}(g|_{\Lambda_i}, g|_{\Lambda_i})$. -/
private lemma dirichletForm_fuzzy_intra [DecidableEq Ω]
    {Q : Matrix Ω Ω ℝ} {π : Ω → ℝ} {a : Ω → I → ℝ}
    (hQ : IsMarkovGenerator Q) (hrev : IsReversibleMeasure Q π)
    (hπ_pos : ∀ x, 0 < π x) (ha : IsFuzzyPartition a) (g : Ω → ℝ) :
    (1 / 2 : ℝ) * ∑ i : I, ∑ x : Ω, ∑ y : Ω,
        a x i * π x * a y i * Q x y * (g x - g y) ^ 2 =
      ∑ i : I, fuzzyProjMeasure π a i *
        dirichletForm (fuzzyRestrGen Q a i) (fuzzyBlockMeasure π a i)
          (restrictToBlock a i g) (restrictToBlock a i g) := by
  rw [mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have hpi := fuzzyProjMeasure_pos hπ_pos ha i
  rw [dirichletForm_eq_half_sum (isMarkovGenerator_fuzzyRestrGen hQ ha i)
    (isReversibleMeasure_fuzzyRestrGen hrev i)]
  have hmul : fuzzyProjMeasure π a i * ((1 / 2 : ℝ) *
      ∑ u : FuzzyBlock a i, ∑ w : FuzzyBlock a i,
        fuzzyBlockMeasure π a i u * fuzzyRestrGen Q a i u w *
          (restrictToBlock a i g u - restrictToBlock a i g w) *
            (restrictToBlock a i g u - restrictToBlock a i g w)) =
      (1 / 2 : ℝ) * ∑ u : FuzzyBlock a i, ∑ w : FuzzyBlock a i,
        fuzzyProjMeasure π a i * fuzzyBlockMeasure π a i u * fuzzyRestrGen Q a i u w *
          (g u.1 - g w.1) ^ 2 := by
    simp only [mul_sum, restrictToBlock]
    congr 1; funext u
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [hmul]
  congr 1
  have hblock_eq : ∑ u : FuzzyBlock a i, ∑ w : FuzzyBlock a i,
      fuzzyProjMeasure π a i * fuzzyBlockMeasure π a i u * fuzzyRestrGen Q a i u w *
        (g u.1 - g w.1) ^ 2 =
      ∑ x ∈ fuzzyClass a i, ∑ y ∈ fuzzyClass a i,
        a x i * π x * a y i * Q x y * (g x - g y) ^ 2 := by
    have hinner : ∀ u : FuzzyBlock a i,
        ∑ w : FuzzyBlock a i,
          fuzzyProjMeasure π a i * fuzzyBlockMeasure π a i u * fuzzyRestrGen Q a i u w *
            (g u.1 - g w.1) ^ 2 =
          ∑ y ∈ fuzzyClass a i, a u.1 i * π u.1 * a y i * Q u.1 y * (g u.1 - g y) ^ 2 := by
      intro u
      rw [← Finset.sum_coe_sort (fuzzyClass a i) fun y : Ω ↦
        a u.1 i * π u.1 * a y i * Q u.1 y * (g u.1 - g y) ^ 2]
      refine sum_congr rfl fun w _ ↦ ?_
      by_cases huw : u = w
      · subst huw; ring
      · rw [fuzzyRestrGen_apply_of_ne Q a i huw, fuzzyBlockMeasure_def]
        field_simp [hpi.ne']
    simp only [hinner]
    exact Finset.sum_coe_sort (fuzzyClass a i) fun x : Ω ↦
      ∑ y ∈ fuzzyClass a i, a x i * π x * a y i * Q x y * (g x - g y) ^ 2
  rw [hblock_eq]
  symm
  have hzero_y : ∀ x : Ω,
      ∑ y ∈ fuzzyClass a i, a x i * π x * a y i * Q x y * (g x - g y) ^ 2 =
        ∑ y : Ω, a x i * π x * a y i * Q x y * (g x - g y) ^ 2 := by
    intro x
    refine sum_subset (subset_univ _) fun y _ hy ↦ ?_
    rw [mem_fuzzyClass, not_lt] at hy
    have h0 : a y i = 0 := le_antisymm hy (ha.1 y i).1
    simp [h0]
  simp only [← hzero_y]
  refine sum_subset (subset_univ _) fun x _ hx ↦ ?_
  rw [mem_fuzzyClass, not_lt] at hx
  have h0 : a x i = 0 := le_antisymm hx (ha.1 x i).1
  simp [h0]

/-- Intra-block modified log-Sobolev Dirichlet sum identity (Section 3, line 316). -/
private lemma dirichletForm_fuzzy_intra_log [DecidableEq Ω]
    {Q : Matrix Ω Ω ℝ} {π : Ω → ℝ} {a : Ω → I → ℝ}
    (hQ : IsMarkovGenerator Q) (hrev : IsReversibleMeasure Q π)
    (hπ_pos : ∀ x, 0 < π x) (ha : IsFuzzyPartition a) {f : Ω → ℝ} (_hf : ∀ x, 0 < f x) :
    (1 / 2 : ℝ) * ∑ i : I, ∑ x : Ω, ∑ y : Ω,
        a x i * π x * a y i * Q x y * (f x - f y) * (Real.log (f x) - Real.log (f y)) =
      ∑ i : I, fuzzyProjMeasure π a i *
        dirichletForm (fuzzyRestrGen Q a i) (fuzzyBlockMeasure π a i)
          (restrictToBlock a i f) (fun u ↦ Real.log (restrictToBlock a i f u)) := by
  rw [mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have hpi := fuzzyProjMeasure_pos hπ_pos ha i
  rw [dirichletForm_eq_half_sum (isMarkovGenerator_fuzzyRestrGen hQ ha i)
    (isReversibleMeasure_fuzzyRestrGen hrev i)]
  have hmul : fuzzyProjMeasure π a i * ((1 / 2 : ℝ) *
      ∑ u : FuzzyBlock a i, ∑ w : FuzzyBlock a i,
        fuzzyBlockMeasure π a i u * fuzzyRestrGen Q a i u w *
          (restrictToBlock a i f u - restrictToBlock a i f w) *
            (Real.log (restrictToBlock a i f u) - Real.log (restrictToBlock a i f w))) =
      (1 / 2 : ℝ) * ∑ u : FuzzyBlock a i, ∑ w : FuzzyBlock a i,
        fuzzyProjMeasure π a i * fuzzyBlockMeasure π a i u * fuzzyRestrGen Q a i u w *
          (f u.1 - f w.1) * (Real.log (f u.1) - Real.log (f w.1)) := by
    simp only [mul_sum, restrictToBlock]
    congr 1; funext u
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [hmul]
  congr 1
  have hblock_eq : ∑ u : FuzzyBlock a i, ∑ w : FuzzyBlock a i,
      fuzzyProjMeasure π a i * fuzzyBlockMeasure π a i u * fuzzyRestrGen Q a i u w *
        (f u.1 - f w.1) * (Real.log (f u.1) - Real.log (f w.1)) =
      ∑ x ∈ fuzzyClass a i, ∑ y ∈ fuzzyClass a i,
        a x i * π x * a y i * Q x y * (f x - f y) * (Real.log (f x) - Real.log (f y)) := by
    have hinner : ∀ u : FuzzyBlock a i,
        ∑ w : FuzzyBlock a i,
          fuzzyProjMeasure π a i * fuzzyBlockMeasure π a i u * fuzzyRestrGen Q a i u w *
            (f u.1 - f w.1) * (Real.log (f u.1) - Real.log (f w.1)) =
          ∑ y ∈ fuzzyClass a i,
            a u.1 i * π u.1 * a y i * Q u.1 y * (f u.1 - f y) *
              (Real.log (f u.1) - Real.log (f y)) := by
      intro u
      rw [← Finset.sum_coe_sort (fuzzyClass a i) fun y : Ω ↦
        a u.1 i * π u.1 * a y i * Q u.1 y * (f u.1 - f y) *
          (Real.log (f u.1) - Real.log (f y))]
      refine sum_congr rfl fun w _ ↦ ?_
      by_cases huw : u = w
      · subst huw; simp only [sub_self, mul_zero]
      · rw [fuzzyRestrGen_apply_of_ne Q a i huw, fuzzyBlockMeasure_def]
        field_simp [hpi.ne']
    simp only [hinner]
    exact Finset.sum_coe_sort (fuzzyClass a i) fun x : Ω ↦
      ∑ y ∈ fuzzyClass a i,
        a x i * π x * a y i * Q x y * (f x - f y) * (Real.log (f x) - Real.log (f y))
  rw [hblock_eq]
  symm
  have hzero_y : ∀ x : Ω,
      ∑ y ∈ fuzzyClass a i,
        a x i * π x * a y i * Q x y * (f x - f y) * (Real.log (f x) - Real.log (f y)) =
        ∑ y : Ω,
          a x i * π x * a y i * Q x y * (f x - f y) * (Real.log (f x) - Real.log (f y)) := by
    intro x
    refine sum_subset (subset_univ _) fun y _ hy ↦ ?_
    rw [mem_fuzzyClass, not_lt] at hy
    have h0 : a y i = 0 := le_antisymm hy (ha.1 y i).1
    simp [h0]
  simp only [← hzero_y]
  refine sum_subset (subset_univ _) fun x _ hx ↦ ?_
  rw [mem_fuzzyClass, not_lt] at hx
  have h0 : a x i = 0 := le_antisymm hx (ha.1 x i).1
  simp [h0]

/-- General cross-block lower bound for any kernel $\Psi$ nonnegative on a domain $D$ and
satisfying the finite Jensen inequality with respect to couplings $\kappa_{ij}$
(Section 3, lines 318–329). -/
private lemma dirichletForm_fuzzy_cross_lower [DecidableEq Ω] [DecidableEq I]
    {Q : Matrix Ω Ω ℝ} {π : Ω → ℝ} {a : Ω → I → ℝ}
    (hQ : IsMarkovGenerator Q) (hπ_pos : ∀ x, 0 < π x) (ha : IsFuzzyPartition a)
    {κ : (i j : I) → FuzzyBlock a i → FuzzyBlock a j → ℝ}
    (hκ : IsBlockCoupling Q π a κ)
    {D : ℝ → Prop} {Ψ : ℝ → ℝ → ℝ}
    (hΨ_nn : ∀ {u v}, D u → D v → 0 ≤ Ψ u v)
    (hΨ_diag : ∀ u, Ψ u u = 0)
    (hΨ_jensen : ∀ (i j : I) (_hij : i ≠ j) (_hQij : 0 < fuzzyProjGen Q π a i j)
      (g : Ω → ℝ) (_hg : ∀ x, D (g x)),
      Ψ (fuzzyProjFunc π a g i) (fuzzyProjFunc π a g j) ≤
        ∑ u : FuzzyBlock a i, ∑ w : FuzzyBlock a j, κ i j u w * Ψ (g u.1) (g w.1))
    {g : Ω → ℝ} (hg : ∀ x, D (g x)) :
    couplingQuality Q π a κ *
        ((1 / 2 : ℝ) * ∑ i : I, ∑ j : I,
          fuzzyProjMeasure π a i * fuzzyProjGen Q π a i j *
            Ψ (fuzzyProjFunc π a g i) (fuzzyProjFunc π a g j)) ≤
      (1 / 2 : ℝ) * ∑ i : I, ∑ j ∈ univ.erase i, ∑ x : Ω, ∑ y : Ω,
        a x i * a y j * π x * Q x y * Ψ (g x) (g y) := by
  have hχ_nn : 0 ≤ couplingQuality Q π a κ := couplingQuality_nonneg hQ hπ_pos ha κ
  have hdiag_drop : ∑ i : I, ∑ j : I,
      fuzzyProjMeasure π a i * fuzzyProjGen Q π a i j *
        Ψ (fuzzyProjFunc π a g i) (fuzzyProjFunc π a g j) =
      ∑ i : I, ∑ j ∈ univ.erase i,
        fuzzyProjMeasure π a i * fuzzyProjGen Q π a i j *
          Ψ (fuzzyProjFunc π a g i) (fuzzyProjFunc π a g j) := by
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← add_sum_erase _ _ (mem_univ i), hΨ_diag, mul_zero, zero_add]
  rw [hdiag_drop, mul_left_comm, mul_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ ?_) (by norm_num)
  rw [mul_sum]
  refine sum_le_sum fun j hj ↦ ?_
  have hij : i ≠ j := Ne.symm (mem_erase.mp hj).1
  have hQij_nn : 0 ≤ fuzzyProjGen Q π a i j :=
    (isMarkovGenerator_fuzzyProjGen hQ hπ_pos ha).1 i j hij
  rcases eq_or_lt_of_le hQij_nn with hQij0 | hQij_pos
  · rw [← hQij0]
    simp only [mul_zero, zero_mul]
    refine sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ ?_
    by_cases hxy : x = y
    · subst hxy; simp [hΨ_diag]
    · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (ha.1 x i).1 (ha.1 y j).1)
        (hπ_pos x).le) (hQ.1 x y hxy)) (hΨ_nn (hg x) (hg y))
  · have hjen := mul_le_mul_of_nonneg_left (hΨ_jensen i j hij hQij_pos g hg)
        (mul_nonneg (mul_nonneg hχ_nn (fuzzyProjMeasure_pos hπ_pos ha i).le) hQij_pos.le)
    have hsum_coup : couplingQuality Q π a κ * fuzzyProjMeasure π a i * fuzzyProjGen Q π a i j *
        (∑ u : FuzzyBlock a i, ∑ w : FuzzyBlock a j, κ i j u w * Ψ (g u.1) (g w.1)) ≤
        ∑ x : Ω, ∑ y : Ω, a x i * a y j * π x * Q x y * Ψ (g x) (g y) := by
      simp only [mul_sum]
      have hblock_sum : ∑ u : FuzzyBlock a i, ∑ w : FuzzyBlock a j,
          couplingQuality Q π a κ * fuzzyProjMeasure π a i * fuzzyProjGen Q π a i j *
            (κ i j u w * Ψ (g u.1) (g w.1)) ≤
          ∑ u : FuzzyBlock a i, ∑ w : FuzzyBlock a j,
            a u.1 i * a w.1 j * π u.1 * Q u.1 w.1 * Ψ (g u.1) (g w.1) := by
        refine sum_le_sum fun u _ ↦ sum_le_sum fun w _ ↦ ?_
        by_cases huw : u.1 = w.1
        · simp [huw, hΨ_diag]
        · have hspec := couplingQuality_spec hQ hπ_pos ha hκ hij hQij_pos u w huw
          calc couplingQuality Q π a κ * fuzzyProjMeasure π a i * fuzzyProjGen Q π a i j *
                (κ i j u w * Ψ (g u.1) (g w.1))
              = (couplingQuality Q π a κ * fuzzyProjMeasure π a i * fuzzyProjGen Q π a i j *
                  κ i j u w) * Ψ (g u.1) (g w.1) := by ring
            _ ≤ (a u.1 i * a w.1 j * π u.1 * Q u.1 w.1) * Ψ (g u.1) (g w.1) :=
                mul_le_mul_of_nonneg_right hspec (hΨ_nn (hg u.1) (hg w.1))
      refine hblock_sum.trans (le_of_eq ?_)
      have hinner : ∀ u : FuzzyBlock a i,
          ∑ w : FuzzyBlock a j, a u.1 i * a w.1 j * π u.1 * Q u.1 w.1 * Ψ (g u.1) (g w.1) =
            ∑ y : Ω, a u.1 i * a y j * π u.1 * Q u.1 y * Ψ (g u.1) (g y) := by
        intro u
        rw [Finset.sum_coe_sort (fuzzyClass a j) fun y : Ω ↦
          a u.1 i * a y j * π u.1 * Q u.1 y * Ψ (g u.1) (g y)]
        refine sum_subset (subset_univ _) fun y _ hy ↦ ?_
        rw [mem_fuzzyClass, not_lt] at hy
        have h0 : a y j = 0 := le_antisymm hy (ha.1 y j).1
        simp [h0]
      simp only [hinner]
      rw [Finset.sum_coe_sort (fuzzyClass a i) fun x : Ω ↦
        ∑ y : Ω, a x i * a y j * π x * Q x y * Ψ (g x) (g y)]
      refine sum_subset (subset_univ _) fun x _ hx ↦ ?_
      rw [mem_fuzzyClass, not_lt] at hx
      have h0 : a x i = 0 := le_antisymm hx (ha.1 x i).1
      simp [h0]
    linarith

/-- Decomposition of a full double sum over $\Omega \times \Omega$ into diagonal class sums and
off-diagonal class sums (Section 3, lines 310–313). -/
private lemma sum_fuzzy_split_diag [DecidableEq I] (a : Ω → I → ℝ) (ha : IsFuzzyPartition a)
    (F : Ω → Ω → ℝ) :
    ∑ x : Ω, ∑ y : Ω, F x y =
      (∑ i : I, ∑ x : Ω, ∑ y : Ω, a x i * a y i * F x y) +
      ∑ i : I, ∑ j ∈ univ.erase i, ∑ x : Ω, ∑ y : Ω, a x i * a y j * F x y := by
  have hpart : ∀ x y : Ω,
      F x y = (∑ i : I, a x i * a y i * F x y) +
        ∑ i : I, ∑ j ∈ univ.erase i, a x i * a y j * F x y := by
    intro x y
    have htot : ∑ i : I, ∑ j : I, a x i * a y j * F x y = F x y := by
      have hsum1 : ∑ i : I, ∑ j : I, a x i * a y j = 1 := by
        simp only [← mul_sum, ha.2.1 y, mul_one, ha.2.1 x]
      calc ∑ i : I, ∑ j : I, a x i * a y j * F x y
          = (∑ i : I, ∑ j : I, a x i * a y j) * F x y := by
            simp only [sum_mul]
        _ = 1 * F x y := by rw [hsum1]
        _ = F x y := one_mul _
    have hdiag : ∀ i : I, ∑ j : I, a x i * a y j * F x y =
        a x i * a y i * F x y + ∑ j ∈ univ.erase i, a x i * a y j * F x y := by
      intro i
      rw [← add_sum_erase _ _ (mem_univ i)]
    rw [Finset.sum_congr rfl fun i _ ↦ hdiag i, sum_add_distrib] at htot
    linarith
  rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ hpart x y]
  simp only [sum_add_distrib]
  congr 1
  · calc ∑ x : Ω, ∑ y : Ω, ∑ i : I, a x i * a y i * F x y
        = ∑ y : Ω, ∑ x : Ω, ∑ i : I, a x i * a y i * F x y := sum_comm
      _ = ∑ y : Ω, ∑ i : I, ∑ x : Ω, a x i * a y i * F x y :=
          sum_congr rfl fun _ _ ↦ sum_comm
      _ = ∑ i : I, ∑ y : Ω, ∑ x : Ω, a x i * a y i * F x y := sum_comm
      _ = ∑ i : I, ∑ x : Ω, ∑ y : Ω, a x i * a y i * F x y :=
          sum_congr rfl fun _ _ ↦ sum_comm
  · calc ∑ x : Ω, ∑ y : Ω, ∑ i : I, ∑ j ∈ univ.erase i, a x i * a y j * F x y
        = ∑ y : Ω, ∑ x : Ω, ∑ i : I, ∑ j ∈ univ.erase i, a x i * a y j * F x y := sum_comm
      _ = ∑ y : Ω, ∑ i : I, ∑ x : Ω, ∑ j ∈ univ.erase i, a x i * a y j * F x y :=
          sum_congr rfl fun _ _ ↦ sum_comm
      _ = ∑ i : I, ∑ y : Ω, ∑ x : Ω, ∑ j ∈ univ.erase i, a x i * a y j * F x y := sum_comm
      _ = ∑ i : I, ∑ y : Ω, ∑ j ∈ univ.erase i, ∑ x : Ω, a x i * a y j * F x y :=
          sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_comm
      _ = ∑ i : I, ∑ j ∈ univ.erase i, ∑ y : Ω, ∑ x : Ω, a x i * a y j * F x y :=
          sum_congr rfl fun _ _ ↦ sum_comm
      _ = ∑ i : I, ∑ j ∈ univ.erase i, ∑ x : Ω, ∑ y : Ω, a x i * a y j * F x y :=
          sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_comm

variable [DecidableEq Ω] [DecidableEq I]

private lemma blockCoupling_prod_facts {Q : Matrix Ω Ω ℝ} {π : Ω → ℝ} {a : Ω → I → ℝ}
    (hπ_pos : ∀ x, 0 < π x) (ha : IsFuzzyPartition a)
    {κ : (i j : I) → FuzzyBlock a i → FuzzyBlock a j → ℝ}
    (hκ : IsBlockCoupling Q π a κ) {i j : I} (hij : i ≠ j)
    (hQij : 0 < fuzzyProjGen Q π a i j) (g : Ω → ℝ) :
    (∀ p : FuzzyBlock a i × FuzzyBlock a j, 0 ≤ κ i j p.1 p.2) ∧
    (∑ p : FuzzyBlock a i × FuzzyBlock a j, κ i j p.1 p.2 = 1) ∧
    (∑ p : FuzzyBlock a i × FuzzyBlock a j, κ i j p.1 p.2 * g p.1.1 = fuzzyProjFunc π a g i) ∧
    (∑ p : FuzzyBlock a i × FuzzyBlock a j, κ i j p.1 p.2 * g p.2.1 = fuzzyProjFunc π a g j) := by
  refine ⟨fun p ↦ (hκ hij hQij).1 p.1 p.2, ?_, ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [(hκ hij hQij).2.1]
    exact (isProbDist_fuzzyBlockMeasure hπ_pos ha i).sum_eq_one
  · rw [Fintype.sum_prod_type]
    simp only [← sum_mul, (hκ hij hQij).2.1]
    rfl
  · rw [Fintype.sum_prod_type, sum_comm]
    simp only [← sum_mul, (hκ hij hQij).2.2]
    rfl

/-- Decomposition inequality for $\mathcal{E}(g, g)$ (Section 3, line 333):
$\mathcal{E}(g, g) \ge \sum_{i \in I} \hat{\pi}(i) \mathcal{E}_{Q_i}(g|_{\Lambda_i}, g|_{\Lambda_i})
  + \chi \mathcal{E}_{\hat{Q}}(\hat{g}, \hat{g})$. -/
theorem dirichletForm_fuzzy_decomp_self {Q : Matrix Ω Ω ℝ} {π : Ω → ℝ} {a : Ω → I → ℝ}
    (hQ : IsMarkovGenerator Q) (hrev : IsReversibleMeasure Q π)
    (hπ_pos : ∀ x, 0 < π x) (ha : IsFuzzyPartition a)
    {κ : (i j : I) → FuzzyBlock a i → FuzzyBlock a j → ℝ}
    (hκ : IsBlockCoupling Q π a κ) (g : Ω → ℝ) :
    (∑ i : I, fuzzyProjMeasure π a i *
        dirichletForm (fuzzyRestrGen Q a i) (fuzzyBlockMeasure π a i)
          (restrictToBlock a i g) (restrictToBlock a i g)) +
      couplingQuality Q π a κ *
        dirichletForm (fuzzyProjGen Q π a) (fuzzyProjMeasure π a)
          (fuzzyProjFunc π a g) (fuzzyProjFunc π a g) ≤
      dirichletForm Q π g g := by
  have hcross := dirichletForm_fuzzy_cross_lower hQ hπ_pos ha hκ
    (D := fun _ ↦ True) (Ψ := fun u v ↦ (u - v) ^ 2)
    (fun _ _ ↦ sq_nonneg _)
    (fun _ ↦ by ring)
    (fun i j hij hQij g' _ ↦ by
      obtain ⟨hw_nn, hw_one, hu_eq, hv_eq⟩ := blockCoupling_prod_facts hπ_pos ha hκ hij hQij g'
      have hj := jensen_sq_sub hw_nn hw_one
        (u := fun p : FuzzyBlock a i × FuzzyBlock a j ↦ g' p.1.1)
        (v := fun p : FuzzyBlock a i × FuzzyBlock a j ↦ g' p.2.1)
      rw [hu_eq, hv_eq, Fintype.sum_prod_type] at hj
      exact hj)
    (g := g) (fun _ ↦ trivial)
  rw [← dirichletForm_fuzzy_intra hQ hrev hπ_pos ha g,
    dirichletForm_eq_half_sum (isMarkovGenerator_fuzzyProjGen hQ hπ_pos ha)
      (isReversibleMeasure_fuzzyProjGen hrev hπ_pos ha),
    dirichletForm_eq_half_sum hQ hrev]
  have hsplit : (1 / 2 : ℝ) * ∑ x : Ω, ∑ y : Ω, π x * Q x y * (g x - g y) * (g x - g y) =
      ((1 / 2 : ℝ) * ∑ i : I, ∑ x : Ω, ∑ y : Ω, a x i * π x * a y i * Q x y * (g x - g y) ^ 2) +
      ((1 / 2 : ℝ) * ∑ i : I, ∑ j ∈ univ.erase i, ∑ x : Ω, ∑ y : Ω,
        a x i * a y j * π x * Q x y * (g x - g y) ^ 2) := by
    rw [← mul_add]
    congr 1
    rw [sum_fuzzy_split_diag a ha fun x y ↦ π x * Q x y * (g x - g y) * (g x - g y)]
    congr 1
    · refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
    · refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦
        sum_congr rfl fun _ _ ↦ by ring
  have hsq_form : (1 / 2 : ℝ) * ∑ i : I, ∑ j : I,
      fuzzyProjMeasure π a i * fuzzyProjGen Q π a i j *
        (fuzzyProjFunc π a g i - fuzzyProjFunc π a g j) *
          (fuzzyProjFunc π a g i - fuzzyProjFunc π a g j) =
      (1 / 2 : ℝ) * ∑ i : I, ∑ j : I,
        fuzzyProjMeasure π a i * fuzzyProjGen Q π a i j *
          (fuzzyProjFunc π a g i - fuzzyProjFunc π a g j) ^ 2 := by
    congr 1
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  rw [hsq_form, hsplit]
  linarith

/-- Decomposition inequality for $\mathcal{E}(f, \log f)$ (Section 3, line 333):
$\mathcal{E}(f, \log f) \ge \sum_{i \in I} \hat{\pi}(i)
  \mathcal{E}_{Q_i}(f|_{\Lambda_i}, \log f|_{\Lambda_i}) +
  \chi \mathcal{E}_{\hat{Q}}(\hat{f}, \log \hat{f})$. -/
theorem dirichletForm_fuzzy_decomp_log {Q : Matrix Ω Ω ℝ} {π : Ω → ℝ} {a : Ω → I → ℝ}
    (hQ : IsMarkovGenerator Q) (hrev : IsReversibleMeasure Q π)
    (hπ_pos : ∀ x, 0 < π x) (ha : IsFuzzyPartition a)
    {κ : (i j : I) → FuzzyBlock a i → FuzzyBlock a j → ℝ}
    (hκ : IsBlockCoupling Q π a κ) {f : Ω → ℝ} (hf : ∀ x, 0 < f x) :
    (∑ i : I, fuzzyProjMeasure π a i *
        dirichletForm (fuzzyRestrGen Q a i) (fuzzyBlockMeasure π a i)
          (restrictToBlock a i f) (fun u ↦ Real.log (restrictToBlock a i f u))) +
      couplingQuality Q π a κ *
        dirichletForm (fuzzyProjGen Q π a) (fuzzyProjMeasure π a)
          (fuzzyProjFunc π a f) (fun i ↦ Real.log (fuzzyProjFunc π a f i)) ≤
      dirichletForm Q π f (fun x ↦ Real.log (f x)) := by
  have hcross := dirichletForm_fuzzy_cross_lower hQ hπ_pos ha hκ
    (D := fun r ↦ 0 < r) (Ψ := fun u v ↦ (u - v) * (Real.log u - Real.log v))
    (fun {u v} hu _ ↦ by
      rcases le_total u v with hle | hle
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
          (sub_nonpos.mpr (Real.log_le_log hu hle))
      · exact mul_nonneg (sub_nonneg.mpr hle)
          (sub_nonneg.mpr (Real.log_le_log (by linarith) hle)))
    (fun _ ↦ by ring)
    (fun i j hij hQij g' hg' ↦ by
      have : Nonempty (FuzzyBlock a i × FuzzyBlock a j) :=
        ⟨(Classical.choice (nonempty_fuzzyBlock ha i), Classical.choice (nonempty_fuzzyBlock ha j))⟩
      obtain ⟨hw_nn, hw_one, hu_eq, hv_eq⟩ := blockCoupling_prod_facts hπ_pos ha hκ hij hQij g'
      have hj := jensen_sub_mul_log_sub hw_nn hw_one
        (u := fun p : FuzzyBlock a i × FuzzyBlock a j ↦ g' p.1.1)
        (v := fun p : FuzzyBlock a i × FuzzyBlock a j ↦ g' p.2.1)
        (fun p ↦ hg' p.1.1) (fun p ↦ hg' p.2.1)
      rw [hu_eq, hv_eq, Fintype.sum_prod_type] at hj
      exact hj)
    hf
  rw [← dirichletForm_fuzzy_intra_log hQ hrev hπ_pos ha hf,
    dirichletForm_eq_half_sum (isMarkovGenerator_fuzzyProjGen hQ hπ_pos ha)
      (isReversibleMeasure_fuzzyProjGen hrev hπ_pos ha),
    dirichletForm_eq_half_sum hQ hrev]
  have hsplit : (1 / 2 : ℝ) * ∑ x : Ω, ∑ y : Ω,
      π x * Q x y * (f x - f y) * (Real.log (f x) - Real.log (f y)) =
      ((1 / 2 : ℝ) * ∑ i : I, ∑ x : Ω, ∑ y : Ω,
        a x i * π x * a y i * Q x y * (f x - f y) * (Real.log (f x) - Real.log (f y))) +
      ((1 / 2 : ℝ) * ∑ i : I, ∑ j ∈ univ.erase i, ∑ x : Ω, ∑ y : Ω,
        a x i * a y j * π x * Q x y * (f x - f y) * (Real.log (f x) - Real.log (f y))) := by
    rw [← mul_add]
    congr 1
    rw [sum_fuzzy_split_diag a ha fun x y ↦
      π x * Q x y * (f x - f y) * (Real.log (f x) - Real.log (f y))]
    congr 1
    · refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
    · refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦
        sum_congr rfl fun _ _ ↦ by ring
  have hassoc : (1 / 2 : ℝ) * ∑ i : I, ∑ j ∈ univ.erase i, ∑ x : Ω, ∑ y : Ω,
      a x i * a y j * π x * Q x y * (f x - f y) * (Real.log (f x) - Real.log (f y)) =
      (1 / 2 : ℝ) * ∑ i : I, ∑ j ∈ univ.erase i, ∑ x : Ω, ∑ y : Ω,
        a x i * a y j * π x * Q x y * ((f x - f y) * (Real.log (f x) - Real.log (f y))) := by
    congr 1
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦
      sum_congr rfl fun _ _ ↦ by ring
  have hlog_form : (1 / 2 : ℝ) * ∑ i : I, ∑ j : I,
      fuzzyProjMeasure π a i * fuzzyProjGen Q π a i j *
        (fuzzyProjFunc π a f i - fuzzyProjFunc π a f j) *
          (Real.log (fuzzyProjFunc π a f i) - Real.log (fuzzyProjFunc π a f j)) =
      (1 / 2 : ℝ) * ∑ i : I, ∑ j : I,
        fuzzyProjMeasure π a i * fuzzyProjGen Q π a i j *
          ((fuzzyProjFunc π a f i - fuzzyProjFunc π a f j) *
            (Real.log (fuzzyProjFunc π a f i) - Real.log (fuzzyProjFunc π a f j))) := by
    congr 1
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  rw [hlog_form, hsplit, hassoc]
  linarith

/-- Decomposition inequality for $\mathcal{E}(\sqrt{f}, \sqrt{f})$ (Section 3, line 333):
$\mathcal{E}(\sqrt{f}, \sqrt{f}) \ge \sum_{i \in I} \hat{\pi}(i)
  \mathcal{E}_{Q_i}(\sqrt{f|_{\Lambda_i}}, \sqrt{f|_{\Lambda_i}}) +
  \chi \mathcal{E}_{\hat{Q}}(\sqrt{\hat{f}}, \sqrt{\hat{f}})$. -/
theorem dirichletForm_fuzzy_decomp_sqrt {Q : Matrix Ω Ω ℝ} {π : Ω → ℝ} {a : Ω → I → ℝ}
    (hQ : IsMarkovGenerator Q) (hrev : IsReversibleMeasure Q π)
    (hπ_pos : ∀ x, 0 < π x) (ha : IsFuzzyPartition a)
    {κ : (i j : I) → FuzzyBlock a i → FuzzyBlock a j → ℝ}
    (hκ : IsBlockCoupling Q π a κ) {f : Ω → ℝ} (hf : ∀ x, 0 < f x) :
    (∑ i : I, fuzzyProjMeasure π a i *
        dirichletForm (fuzzyRestrGen Q a i) (fuzzyBlockMeasure π a i)
          (fun u ↦ Real.sqrt (restrictToBlock a i f u))
          (fun u ↦ Real.sqrt (restrictToBlock a i f u))) +
      couplingQuality Q π a κ *
        dirichletForm (fuzzyProjGen Q π a) (fuzzyProjMeasure π a)
          (fun i ↦ Real.sqrt (fuzzyProjFunc π a f i))
          (fun i ↦ Real.sqrt (fuzzyProjFunc π a f i)) ≤
      dirichletForm Q π (fun x ↦ Real.sqrt (f x)) (fun x ↦ Real.sqrt (f x)) := by
  have hcross := dirichletForm_fuzzy_cross_lower hQ hπ_pos ha hκ
    (D := fun r ↦ 0 ≤ r) (Ψ := fun u v ↦ (Real.sqrt u - Real.sqrt v) ^ 2)
    (fun _ _ ↦ sq_nonneg _)
    (fun _ ↦ by ring)
    (fun i j hij hQij g' hg' ↦ by
      obtain ⟨hw_nn, hw_one, hu_eq, hv_eq⟩ := blockCoupling_prod_facts hπ_pos ha hκ hij hQij g'
      have hj := jensen_sqrt_sub_sq hw_nn hw_one
        (u := fun p : FuzzyBlock a i × FuzzyBlock a j ↦ g' p.1.1)
        (v := fun p : FuzzyBlock a i × FuzzyBlock a j ↦ g' p.2.1)
        (fun p ↦ hg' p.1.1) (fun p ↦ hg' p.2.1)
      rw [hu_eq, hv_eq, Fintype.sum_prod_type] at hj
      exact hj)
    (fun x ↦ (hf x).le)
  have hintra := dirichletForm_fuzzy_intra hQ hrev hπ_pos ha (fun x ↦ Real.sqrt (f x))
  change (1 / 2 : ℝ) * ∑ i : I, ∑ x : Ω, ∑ y : Ω,
      a x i * π x * a y i * Q x y * (Real.sqrt (f x) - Real.sqrt (f y)) ^ 2 =
    ∑ i : I, fuzzyProjMeasure π a i *
      dirichletForm (fuzzyRestrGen Q a i) (fuzzyBlockMeasure π a i)
        (fun u ↦ Real.sqrt (restrictToBlock a i f u))
        (fun u ↦ Real.sqrt (restrictToBlock a i f u)) at hintra
  rw [← hintra,
    dirichletForm_eq_half_sum (isMarkovGenerator_fuzzyProjGen hQ hπ_pos ha)
      (isReversibleMeasure_fuzzyProjGen hrev hπ_pos ha),
    dirichletForm_eq_half_sum hQ hrev]
  have hsplit : (1 / 2 : ℝ) * ∑ x : Ω, ∑ y : Ω,
      π x * Q x y * (Real.sqrt (f x) - Real.sqrt (f y)) * (Real.sqrt (f x) - Real.sqrt (f y)) =
      ((1 / 2 : ℝ) * ∑ i : I, ∑ x : Ω, ∑ y : Ω,
        a x i * π x * a y i * Q x y * (Real.sqrt (f x) - Real.sqrt (f y)) ^ 2) +
      ((1 / 2 : ℝ) * ∑ i : I, ∑ j ∈ univ.erase i, ∑ x : Ω, ∑ y : Ω,
        a x i * a y j * π x * Q x y * (Real.sqrt (f x) - Real.sqrt (f y)) ^ 2) := by
    rw [← mul_add]
    congr 1
    rw [sum_fuzzy_split_diag a ha fun x y ↦
      π x * Q x y * (Real.sqrt (f x) - Real.sqrt (f y)) * (Real.sqrt (f x) - Real.sqrt (f y))]
    congr 1
    · refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
    · refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦
        sum_congr rfl fun _ _ ↦ by ring
  have hsq_form : (1 / 2 : ℝ) * ∑ i : I, ∑ j : I,
      fuzzyProjMeasure π a i * fuzzyProjGen Q π a i j *
        (Real.sqrt (fuzzyProjFunc π a f i) - Real.sqrt (fuzzyProjFunc π a f j)) *
          (Real.sqrt (fuzzyProjFunc π a f i) - Real.sqrt (fuzzyProjFunc π a f j)) =
      (1 / 2 : ℝ) * ∑ i : I, ∑ j : I,
        fuzzyProjMeasure π a i * fuzzyProjGen Q π a i j *
          (Real.sqrt (fuzzyProjFunc π a f i) - Real.sqrt (fuzzyProjFunc π a f j)) ^ 2 := by
    congr 1
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  rw [hsq_form, hsplit]
  linarith

end Decompositions

/-! ### 4. Main Fuzzy Decomposition Theorem (Theorem 1.1) -/

section MainTheorem

private lemma fuzzy_decomp_combine {Ω I : Type*} [Fintype Ω] [Fintype I] [Nonempty I]
    [DecidableEq Ω] [DecidableEq I]
    {Q : Matrix Ω Ω ℝ} {π : Ω → ℝ} {a : Ω → I → ℝ}
    (hQ : IsMarkovGenerator Q) (hπ_pos : ∀ x, 0 < π x) (ha : IsFuzzyPartition a)
    (κ : (i j : I) → FuzzyBlock a i → FuzzyBlock a j → ℝ)
    {Vtot Etot Vproj Eproj cproj : ℝ} {Vblock Eblock cblock : I → ℝ}
    (hV : Vtot = (∑ i : I, fuzzyProjMeasure π a i * Vblock i) + Vproj)
    (hE : (∑ i : I, fuzzyProjMeasure π a i * Eblock i) + couplingQuality Q π a κ * Eproj ≤ Etot)
    (hproj_ineq : cproj * Vproj ≤ Eproj) (hVproj : 0 ≤ Vproj)
    (hblock_ineq : ∀ i, cblock i * Vblock i ≤ Eblock i) (hVblock : ∀ i, 0 ≤ Vblock i) :
    min (couplingQuality Q π a κ * cproj) (univ.inf' univ_nonempty cblock) * Vtot ≤ Etot := by
  set c : ℝ := min (couplingQuality Q π a κ * cproj) (univ.inf' univ_nonempty cblock)
  have hχ : 0 ≤ couplingQuality Q π a κ := couplingQuality_nonneg hQ hπ_pos ha κ
  have hproj_bound : c * Vproj ≤ couplingQuality Q π a κ * Eproj := by
    have h2 := mul_le_mul_of_nonneg_left hproj_ineq hχ
    have h3 : c ≤ couplingQuality Q π a κ * cproj := min_le_left _ _
    nlinarith
  have hsum_blocks : c * ∑ i : I, fuzzyProjMeasure π a i * Vblock i ≤
      ∑ i : I, fuzzyProjMeasure π a i * Eblock i := by
    rw [mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    have hb : c * Vblock i ≤ Eblock i := by
      have h1 := hblock_ineq i
      have h2 : c ≤ cblock i := (min_le_right _ _).trans (inf'_le _ (mem_univ i))
      have h3 := hVblock i
      nlinarith
    calc c * (fuzzyProjMeasure π a i * Vblock i)
        = fuzzyProjMeasure π a i * (c * Vblock i) := by ring
      _ ≤ fuzzyProjMeasure π a i * Eblock i :=
          mul_le_mul_of_nonneg_left hb (fuzzyProjMeasure_pos hπ_pos ha i).le
  rw [hV, mul_add]
  linarith

variable {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq Ω] [DecidableEq I]

/-- Poincaré inequality bound in Theorem 1.1 (`\label{fuzzy-partition}`, line 146):
$\lambda(Q) \ge \min \{ \chi \lambda(\hat{Q}), \min_{i \in I} \lambda(Q_i) \}$. -/
theorem fuzzy_decomposition_poincare {Q : Matrix Ω Ω ℝ} {π : Ω → ℝ} {a : Ω → I → ℝ}
    (hQ : IsMarkovGenerator Q) (hrev : IsReversibleMeasure Q π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) (ha : IsFuzzyPartition a)
    {κ : (i j : I) → FuzzyBlock a i → FuzzyBlock a j → ℝ}
    (hκ : IsBlockCoupling Q π a κ)
    (hex : ∃ f : Ω → ℝ, (∀ x, 0 < f x) ∧ 0 < variance π f) :
    have : Nonempty Ω := hπ.nonempty
    have : Nonempty I := nonempty_of_isFuzzyPartition ha
    min (couplingQuality Q π a κ * poincareConstant (fuzzyProjGen Q π a) (fuzzyProjMeasure π a))
      (univ.inf' univ_nonempty fun i : I ↦
        poincareConstant (fuzzyRestrGen Q a i) (fuzzyBlockMeasure π a i)) ≤
      poincareConstant Q π := by
  have : Nonempty Ω := hπ.nonempty
  have : Nonempty I := nonempty_of_isFuzzyPartition ha
  have hc0 : 0 ≤ min
      (couplingQuality Q π a κ * poincareConstant (fuzzyProjGen Q π a) (fuzzyProjMeasure π a))
      (univ.inf' univ_nonempty fun i : I ↦
        poincareConstant (fuzzyRestrGen Q a i) (fuzzyBlockMeasure π a i)) := le_min
    (mul_nonneg (couplingQuality_nonneg hQ hπ_pos ha κ) (poincareConstant_nonneg _ _))
    (le_inf' _ _ fun i _ ↦ poincareConstant_nonneg _ _)
  refine le_poincareConstant_of_exists_pos hex hc0 fun f hf ↦
    fuzzy_decomp_combine hQ hπ_pos ha κ
      (variance_fuzzy_decomp hπ hπ_pos ha f)
      (dirichletForm_fuzzy_decomp_self hQ hrev hπ_pos ha hκ f)
      (poincareConstant_mul_variance_le
        (isMarkovGenerator_fuzzyProjGen hQ hπ_pos ha)
        (isReversibleMeasure_fuzzyProjGen hrev hπ_pos ha)
        (isProbDist_fuzzyProjMeasure hπ ha).nonneg
        (fuzzyProjFunc_pos hπ_pos ha hf))
      (variance_nonneg (isProbDist_fuzzyProjMeasure hπ ha) _)
      (fun i ↦ poincareConstant_mul_variance_le
        (isMarkovGenerator_fuzzyRestrGen hQ ha i)
        (isReversibleMeasure_fuzzyRestrGen hrev i)
        (isProbDist_fuzzyBlockMeasure hπ_pos ha i).nonneg
        (f := restrictToBlock a i f) (fun u ↦ hf u.1))
      (fun i ↦ variance_nonneg (isProbDist_fuzzyBlockMeasure hπ_pos ha i) _)

/-- Modified log-Sobolev inequality bound in Theorem 1.1 (`\label{fuzzy-partition}`, line 147):
$\alpha(Q) \ge \min \{ \chi \alpha(\hat{Q}), \min_{i \in I} \alpha(Q_i) \}$. -/
theorem fuzzy_decomposition_mlsi {Q : Matrix Ω Ω ℝ} {π : Ω → ℝ} {a : Ω → I → ℝ}
    (hQ : IsMarkovGenerator Q) (hrev : IsReversibleMeasure Q π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) (ha : IsFuzzyPartition a)
    {κ : (i j : I) → FuzzyBlock a i → FuzzyBlock a j → ℝ}
    (hκ : IsBlockCoupling Q π a κ)
    (hex : ∃ f : Ω → ℝ, (∀ x, 0 < f x) ∧ 0 < entropy π f) :
    have : Nonempty Ω := hπ.nonempty
    have : Nonempty I := nonempty_of_isFuzzyPartition ha
    min (couplingQuality Q π a κ * mlsiConstant (fuzzyProjGen Q π a) (fuzzyProjMeasure π a))
      (univ.inf' univ_nonempty fun i : I ↦
        mlsiConstant (fuzzyRestrGen Q a i) (fuzzyBlockMeasure π a i)) ≤
      mlsiConstant Q π := by
  have : Nonempty Ω := hπ.nonempty
  have : Nonempty I := nonempty_of_isFuzzyPartition ha
  have hc0 : 0 ≤ min
      (couplingQuality Q π a κ * mlsiConstant (fuzzyProjGen Q π a) (fuzzyProjMeasure π a))
      (univ.inf' univ_nonempty fun i : I ↦
        mlsiConstant (fuzzyRestrGen Q a i) (fuzzyBlockMeasure π a i)) := le_min
    (mul_nonneg (couplingQuality_nonneg hQ hπ_pos ha κ) (mlsiConstant_nonneg _ _))
    (le_inf' _ _ fun i _ ↦ mlsiConstant_nonneg _ _)
  refine le_mlsiConstant_of_exists_pos hex hc0 fun f hf ↦
    fuzzy_decomp_combine hQ hπ_pos ha κ
      (entropy_fuzzy_decomp hπ_pos ha hf)
      (dirichletForm_fuzzy_decomp_log hQ hrev hπ_pos ha hκ hf)
      (mlsiConstant_mul_entropy_le
        (isMarkovGenerator_fuzzyProjGen hQ hπ_pos ha)
        (isReversibleMeasure_fuzzyProjGen hrev hπ_pos ha)
        (isProbDist_fuzzyProjMeasure hπ ha).nonneg
        (fuzzyProjFunc_pos hπ_pos ha hf))
      (entropy_nonneg (isProbDist_fuzzyProjMeasure hπ ha)
        (fuzzyProjMeasure_pos hπ_pos ha) (fuzzyProjFunc_pos hπ_pos ha hf))
      (fun i ↦ mlsiConstant_mul_entropy_le
        (isMarkovGenerator_fuzzyRestrGen hQ ha i)
        (isReversibleMeasure_fuzzyRestrGen hrev i)
        (isProbDist_fuzzyBlockMeasure hπ_pos ha i).nonneg
        (f := restrictToBlock a i f) (fun u ↦ hf u.1))
      (fun i ↦ entropy_nonneg (isProbDist_fuzzyBlockMeasure hπ_pos ha i)
        (fuzzyBlockMeasure_pos hπ_pos ha i) (fun u ↦ hf u.1))

/-- Log-Sobolev inequality bound in Theorem 1.1 (`\label{fuzzy-partition}`, line 148):
$\rho(Q) \ge \min \{ \chi \rho(\hat{Q}), \min_{i \in I} \rho(Q_i) \}$. -/
theorem fuzzy_decomposition_lsi {Q : Matrix Ω Ω ℝ} {π : Ω → ℝ} {a : Ω → I → ℝ}
    (hQ : IsMarkovGenerator Q) (hrev : IsReversibleMeasure Q π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) (ha : IsFuzzyPartition a)
    {κ : (i j : I) → FuzzyBlock a i → FuzzyBlock a j → ℝ}
    (hκ : IsBlockCoupling Q π a κ)
    (hex : ∃ f : Ω → ℝ, (∀ x, 0 < f x) ∧ 0 < entropy π f) :
    have : Nonempty Ω := hπ.nonempty
    have : Nonempty I := nonempty_of_isFuzzyPartition ha
    min (couplingQuality Q π a κ * lsiConstant (fuzzyProjGen Q π a) (fuzzyProjMeasure π a))
      (univ.inf' univ_nonempty fun i : I ↦
        lsiConstant (fuzzyRestrGen Q a i) (fuzzyBlockMeasure π a i)) ≤
      lsiConstant Q π := by
  have : Nonempty Ω := hπ.nonempty
  have : Nonempty I := nonempty_of_isFuzzyPartition ha
  have hc0 : 0 ≤ min
      (couplingQuality Q π a κ * lsiConstant (fuzzyProjGen Q π a) (fuzzyProjMeasure π a))
      (univ.inf' univ_nonempty fun i : I ↦
        lsiConstant (fuzzyRestrGen Q a i) (fuzzyBlockMeasure π a i)) := le_min
    (mul_nonneg (couplingQuality_nonneg hQ hπ_pos ha κ) (lsiConstant_nonneg _ _))
    (le_inf' _ _ fun i _ ↦ lsiConstant_nonneg _ _)
  refine le_lsiConstant_of_exists_pos hex hc0 fun f hf ↦
    fuzzy_decomp_combine hQ hπ_pos ha κ
      (entropy_fuzzy_decomp hπ_pos ha hf)
      (dirichletForm_fuzzy_decomp_sqrt hQ hrev hπ_pos ha hκ hf)
      (lsiConstant_mul_entropy_le
        (isMarkovGenerator_fuzzyProjGen hQ hπ_pos ha)
        (isReversibleMeasure_fuzzyProjGen hrev hπ_pos ha)
        (isProbDist_fuzzyProjMeasure hπ ha).nonneg
        (fuzzyProjFunc_pos hπ_pos ha hf))
      (entropy_nonneg (isProbDist_fuzzyProjMeasure hπ ha)
        (fuzzyProjMeasure_pos hπ_pos ha) (fuzzyProjFunc_pos hπ_pos ha hf))
      (fun i ↦ lsiConstant_mul_entropy_le
        (isMarkovGenerator_fuzzyRestrGen hQ ha i)
        (isReversibleMeasure_fuzzyRestrGen hrev i)
        (isProbDist_fuzzyBlockMeasure hπ_pos ha i).nonneg
        (f := restrictToBlock a i f) (fun u ↦ hf u.1))
      (fun i ↦ entropy_nonneg (isProbDist_fuzzyBlockMeasure hπ_pos ha i)
        (fuzzyBlockMeasure_pos hπ_pos ha i) (fun u ↦ hf u.1))

/-- Theorem 1.1 (`\label{fuzzy-partition}`, lines 143–150): simultaneous lower bounds on the
Poincaré constant $\lambda(Q)$, modified log-Sobolev constant $\alpha(Q)$, and log-Sobolev
constant $\rho(Q)$ of a reversible Markov chain $(Q, \pi)$ from a fuzzy partition $a$ and
block couplings $\kappa_{ij}$. -/
theorem fuzzy_partition {Q : Matrix Ω Ω ℝ} {π : Ω → ℝ} {a : Ω → I → ℝ}
    (hQ : IsMarkovGenerator Q) (hrev : IsReversibleMeasure Q π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) (ha : IsFuzzyPartition a)
    {κ : (i j : I) → FuzzyBlock a i → FuzzyBlock a j → ℝ}
    (hκ : IsBlockCoupling Q π a κ)
    (hex_var : ∃ f : Ω → ℝ, (∀ x, 0 < f x) ∧ 0 < variance π f)
    (hex_ent : ∃ f : Ω → ℝ, (∀ x, 0 < f x) ∧ 0 < entropy π f) :
    have : Nonempty Ω := hπ.nonempty
    have : Nonempty I := nonempty_of_isFuzzyPartition ha
    (min (couplingQuality Q π a κ * poincareConstant (fuzzyProjGen Q π a) (fuzzyProjMeasure π a))
      (univ.inf' univ_nonempty fun i : I ↦
        poincareConstant (fuzzyRestrGen Q a i) (fuzzyBlockMeasure π a i)) ≤
      poincareConstant Q π) ∧
    (min (couplingQuality Q π a κ * mlsiConstant (fuzzyProjGen Q π a) (fuzzyProjMeasure π a))
      (univ.inf' univ_nonempty fun i : I ↦
        mlsiConstant (fuzzyRestrGen Q a i) (fuzzyBlockMeasure π a i)) ≤
      mlsiConstant Q π) ∧
    (min (couplingQuality Q π a κ * lsiConstant (fuzzyProjGen Q π a) (fuzzyProjMeasure π a))
      (univ.inf' univ_nonempty fun i : I ↦
        lsiConstant (fuzzyRestrGen Q a i) (fuzzyBlockMeasure π a i)) ≤
      lsiConstant Q π) :=
  ⟨fuzzy_decomposition_poincare hQ hrev hπ hπ_pos ha hκ hex_var,
   fuzzy_decomposition_mlsi hQ hrev hπ hπ_pos ha hκ hex_ent,
   fuzzy_decomposition_lsi hQ hrev hπ hπ_pos ha hκ hex_ent⟩

end MainTheorem

end Papers.arxiv_2410_17301
