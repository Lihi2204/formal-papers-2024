module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiaki Itoh, "Narayana numbers in
   "explicit sufficient invariants for an interacting particle system ( by Itoh, Mallows, and
   Shepp)"", arXiv:2412.14777 (v1), https://arxiv.org/abs/2412.14777v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Narayana
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Interacting Particle System on Graphs and Narayana Martingale Invariants on $S_2$

Formalizes Sections 1 and 2 of Yoshiaki Itoh, *"Narayana numbers in 'explicit sufficient
invariants for an interacting particle system (by Itoh, Mallows, and Shepp)'"*
(`arXiv:2412.14777v1`).

## Main declarations

* `Papers.arxiv_2412_14777.positiveSupport`,
  `Papers.arxiv_2412_14777.IsGraphDeathState`,
  `Papers.arxiv_2412_14777.IsNormalizedGraphDeathState`: support $\{i \in V \mid X_i > 0\}$
  of a graph particle state and the death-state condition that the positive support is an
  independent subset (`SimpleGraph.IsIndepSet`) of the graph $G$.
* `Papers.arxiv_2412_14777.starGraphS2`,
  `Papers.arxiv_2412_14777.indepFinsetsS2`,
  `Papers.arxiv_2412_14777.mem_indepFinsetsS2_iff`: the star graph $S_2$ on `Fin 3` with
  central root `0` and leaves `1, 2` (`SimpleGraph.starGraph (0 : Fin 3)`), and the complete
  classification of its nonempty independent vertex subsets as $\{\{1\}, \{0\}, \{2\}, \{1, 2\}\}$.
* `Papers.arxiv_2412_14777.IsNormalizedGraphDeathState.leaf_monomial_eq`: in any normalized
  death state $X$ of $S_2$, $X_1^i X_2^{n-i} = X_1^i (1 - X_1)^{n-i}$ for all $n \ge 2$ and
  $1 \le i \le n - 1$.
* `Papers.arxiv_2412_14777.itoCovariation`,
  `Papers.arxiv_2412_14777.itoDrift`,
  `Papers.arxiv_2412_14777.isHomogeneous_itoDrift`: the Itô calculus multiplication table
  $(dX_i)^2 = X_i \sum_{j \in \mathcal{N}_i} X_j \, dt$ and $(dX_i)(dX_j) = -X_i X_j \, dt$ for
  $j \in \mathcal{N}_i$ ($0$ otherwise), the resulting second-order Itô drift operator $R$ on
  `MvPolynomial V ℝ`, and preservation of degree-$n$ homogeneity.
* `Papers.arxiv_2412_14777.narayanaMartingalePoly`,
  `Papers.arxiv_2412_14777.isHomogeneous_narayanaMartingalePoly`,
  `Papers.arxiv_2412_14777.inv_smul_narayanaMartingalePoly_eq_sum_narayanaNumber`: the
  homogeneous degree-$n$ polynomial invariants
  $Y_n = \sum_{i=1}^{n-1} \binom{n}{i}\binom{n-2}{i-1}(-1)^i X_1^i X_2^{n-i}$ and the identity
  showing that $\frac{1}{n} Y_n$ has signed Narayana-number coefficients
  $(-1)^i N(n - 1, i)$.
* `Papers.arxiv_2412_14777.narayanaDriftFirstSum`,
  `Papers.arxiv_2412_14777.narayanaDriftSecondSum`,
  `Papers.arxiv_2412_14777.itoDrift_narayanaMartingalePoly_eq_add_factorial_sums`,
  `Papers.arxiv_2412_14777.itoDrift_narayanaMartingalePoly_eq_zero`: the paper's explicit
  factorial expansion of the Itô drift $R$ of $Y_n$ on $S_2$ and its exact telescoping
  cancellation $R = 0$ for all $n \ge 2$.
-/

public section

namespace Papers.arxiv_2412_14777

open Finset MvPolynomial SimpleGraph
open scoped Nat
open PaperLib

noncomputable section

/-! ### Section 1: Graph particle states, positive support, and death states -/

variable {V : Type*}

/-- The positive support $J(X) = \{i \in V \mid X_i > 0\}$ of a vertex state $X : V \to \mathbb{R}$
(`main.tex`, line 101). -/
def positiveSupport (X : V → ℝ) : Set V :=
  {i : V | 0 < X i}

/-- Definitional expansion of `positiveSupport`. -/
theorem positiveSupport_def (X : V → ℝ) :
    positiveSupport X = {i : V | 0 < X i} := by
  unfold positiveSupport
  rfl

@[simp]
theorem mem_positiveSupport_iff {X : V → ℝ} {i : V} :
    i ∈ positiveSupport X ↔ 0 < X i := by
  unfold positiveSupport
  rfl

/-- A state $X : V \to \mathbb{R}$ is a death state for a simple graph $G$ if its positive
support $J(X) = \{i \in V \mid X_i > 0\}$ is an independent subset of $G$
(`main.tex`, lines 49–52 and 100–102). -/
def IsGraphDeathState (G : SimpleGraph V) (X : V → ℝ) : Prop :=
  G.IsIndepSet (positiveSupport X)

/-- Definitional expansion of `IsGraphDeathState`. -/
theorem isGraphDeathState_def (G : SimpleGraph V) (X : V → ℝ) :
    IsGraphDeathState G X = G.IsIndepSet (positiveSupport X) := by
  unfold IsGraphDeathState
  rfl

theorem isGraphDeathState_iff (G : SimpleGraph V) (X : V → ℝ) :
    IsGraphDeathState G X ↔
      ∀ ⦃i j : V⦄, 0 < X i → 0 < X j → i ≠ j → ¬G.Adj i j := by
  rw [isGraphDeathState_def, positiveSupport_def, SimpleGraph.isIndepSet_iff, Set.Pairwise]
  exact ⟨fun h i j hi hj ↦ h hi hj, fun h i hi j hj ↦ h hi hj⟩

/-- A normalized death state on a finite graph $G$ is a nonnegative state with total mass $1$
whose positive support is an independent set of $G$ (`main.tex`, lines 57–61, 100–102, 176). -/
structure IsNormalizedGraphDeathState [Fintype V] (G : SimpleGraph V) (X : V → ℝ) : Prop where
  nonneg : ∀ i : V, 0 ≤ X i
  sum_eq_one : ∑ i : V, X i = 1
  isDeathState : IsGraphDeathState G X

theorem IsNormalizedGraphDeathState.le_one [Fintype V] {G : SimpleGraph V} {X : V → ℝ}
    (hX : IsNormalizedGraphDeathState G X) (i : V) :
    X i ≤ 1 := by
  rw [← hX.sum_eq_one]
  exact single_le_sum (fun j _ ↦ hX.nonneg j) (mem_univ i)

theorem IsNormalizedGraphDeathState.mul_eq_zero_of_adj [Fintype V] {G : SimpleGraph V}
    {X : V → ℝ} (hX : IsNormalizedGraphDeathState G X) {i j : V} (hadj : G.Adj i j) :
    X i * X j = 0 := by
  by_contra hne
  rcases mul_ne_zero_iff.mp hne with ⟨hi, hj⟩
  have hpi : 0 < X i := lt_of_le_of_ne (hX.nonneg i) (Ne.symm hi)
  have hpj : 0 < X j := lt_of_le_of_ne (hX.nonneg j) (Ne.symm hj)
  exact hX.isDeathState hpi hpj hadj.ne hadj

/-! ### Section 2: The star graph $S_2$, its independent subsets, and death-state monomials -/

/-- The star graph $S_2$ with $3$ vertices (`Fin 3`) and $2$ edges connecting the central root
`0` to the two leaves `1` and `2` (`main.tex`, lines 60–61 and 89–96). -/
abbrev starGraphS2 : SimpleGraph (Fin 3) :=
  SimpleGraph.starGraph (0 : Fin 3)

theorem starGraphS2_adj_iff (i j : Fin 3) :
    starGraphS2.Adj i j ↔ i ≠ j ∧ (i = 0 ∨ j = 0) :=
  SimpleGraph.starGraph_adj

theorem starGraphS2_adj_zero_one : starGraphS2.Adj 0 1 := by decide

theorem starGraphS2_adj_zero_two : starGraphS2.Adj 0 2 := by decide

theorem starGraphS2_adj_one_zero : starGraphS2.Adj 1 0 := by decide

theorem starGraphS2_adj_two_zero : starGraphS2.Adj 2 0 := by decide

theorem starGraphS2_not_adj_one_two : ¬starGraphS2.Adj 1 2 := by decide

theorem starGraphS2_not_adj_two_one : ¬starGraphS2.Adj 2 1 := by decide

theorem neighborFinset_starGraphS2_zero :
    starGraphS2.neighborFinset 0 = ({1, 2} : Finset (Fin 3)) := by
  decide

theorem neighborFinset_starGraphS2_one :
    starGraphS2.neighborFinset 1 = ({0} : Finset (Fin 3)) := by
  decide

theorem neighborFinset_starGraphS2_two :
    starGraphS2.neighborFinset 2 = ({0} : Finset (Fin 3)) := by
  decide

/-- The four nonempty independent vertex subsets $\{1\}, \{0\}, \{2\}, \{1, 2\}$ of the star
graph $S_2$ (`main.tex`, lines 97–98). -/
def indepFinsetsS2 : Finset (Finset (Fin 3)) :=
  {{1}, {0}, {2}, {1, 2}}

/-- Definitional expansion of `indepFinsetsS2`. -/
theorem indepFinsetsS2_def :
    indepFinsetsS2 = ({{1}, {0}, {2}, {1, 2}} : Finset (Finset (Fin 3))) := by
  unfold indepFinsetsS2
  rfl

/-- Complete classification of the nonempty independent subsets of the star graph $S_2$:
a subset $s \subseteq \{0, 1, 2\}$ is nonempty and independent in $S_2$ if and only if
$s \in \{\{1\}, \{0\}, \{2\}, \{1, 2\}\}$ (`main.tex`, lines 97–98). -/
theorem mem_indepFinsetsS2_iff (s : Finset (Fin 3)) :
    s ∈ indepFinsetsS2 ↔ s.Nonempty ∧ starGraphS2.IsIndepSet (s : Set (Fin 3)) := by
  unfold indepFinsetsS2
  revert s
  decide

/-- In any normalized death state $X$ of the star graph $S_2$, either the root coordinate vanishes
($X_0 = 0$ and $X_2 = 1 - X_1$) or both leaf coordinates vanish ($X_1 = 0$ and $X_2 = 0$). -/
theorem IsNormalizedGraphDeathState.root_eq_zero_or_leaves_eq_zero
    {X : Fin 3 → ℝ} (hX : IsNormalizedGraphDeathState starGraphS2 X) :
    (X 0 = 0 ∧ X 2 = 1 - X 1) ∨ (X 1 = 0 ∧ X 2 = 0) := by
  have hsum : X 0 + X 1 + X 2 = 1 := by
    have h := hX.sum_eq_one
    rw [Fin.sum_univ_three] at h
    exact h
  have h01 : X 0 * X 1 = 0 := hX.mul_eq_zero_of_adj starGraphS2_adj_zero_one
  have h02 : X 0 * X 2 = 0 := hX.mul_eq_zero_of_adj starGraphS2_adj_zero_two
  rcases mul_eq_zero.mp h01 with h0 | h1
  · left
    exact ⟨h0, by linarith⟩
  · rcases mul_eq_zero.mp h02 with h0 | h2
    · left
      exact ⟨h0, by linarith⟩
    · right
      exact ⟨h1, h2⟩

/-- **Death-state leaf monomial reduction on $S_2$** (`main.tex`, line 176):
for any normalized death state $X$ of $S_2$, $n \ge 2$, and $1 \le i \le n - 1$,
$X_1^i X_2^{n-i} = X_1^i (1 - X_1)^{n-i}$. -/
theorem IsNormalizedGraphDeathState.leaf_monomial_eq
    {X : Fin 3 → ℝ} (hX : IsNormalizedGraphDeathState starGraphS2 X)
    {n i : ℕ} (hi : 1 ≤ i) :
    X 1 ^ i * X 2 ^ (n - i) = X 1 ^ i * (1 - X 1) ^ (n - i) := by
  have hi0 : i ≠ 0 := by omega
  rcases hX.root_eq_zero_or_leaves_eq_zero with ⟨_, h2⟩ | ⟨h1, h2⟩
  · rw [h2]
  · rw [h1, h2, zero_pow hi0, zero_mul, zero_mul]

/-! ### Itô multiplication table and drift operator on homogeneous polynomials -/

section ItoCalculus

private lemma isHomogeneous_pderiv_of_ge_one {Y : MvPolynomial V ℝ} {n : ℕ}
    (hY : Y.IsHomogeneous n) (hn : 1 ≤ n) (i : V) :
    (pderiv i Y).IsHomogeneous (n - 1) := by
  intro d hd
  rw [coeff_pderiv] at hd
  have hne : Y.coeff (d + Finsupp.single i 1) ≠ 0 := left_ne_zero_of_mul hd
  have hdeg : (Finsupp.weight 1) (d + Finsupp.single i 1) = n := hY hne
  rw [map_add, Finsupp.weight_single, Pi.one_apply, smul_eq_mul, mul_one] at hdeg
  omega

private lemma pderiv_pderiv_eq_zero_of_isHomogeneous_lt_two {Y : MvPolynomial V ℝ} {n : ℕ}
    (hY : Y.IsHomogeneous n) (hn : n < 2) (i j : V) :
    pderiv i (pderiv j Y) = 0 := by
  ext d
  simp only [coeff_pderiv, AddMonoidAlgebra.coeff_zero]
  by_contra hne
  have hne1 : Y.coeff (d + Finsupp.single i 1 + Finsupp.single j 1) ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul hne)
  have hdeg : (Finsupp.weight 1) (d + Finsupp.single i 1 + Finsupp.single j 1) = n := hY hne1
  simp only [map_add, Finsupp.weight_single, Pi.one_apply, smul_eq_mul, mul_one] at hdeg
  omega

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The Itô quadratic covariation polynomial $\langle dX_i, dX_j \rangle_G / dt$ in
`MvPolynomial V ℝ` defined by the multiplication table (`main.tex`, lines 107–119):
$$(dX_i)^2 = X_i \sum_{k \in \mathcal{N}_i} X_k \, dt, \qquad
(dX_i)(dX_j) = \begin{cases} -X_i X_j \, dt & j \in \mathcal{N}_i, \\
0 & j \notin \mathcal{N}_i \ (i \neq j). \end{cases}$$ -/
def itoCovariation (i j : V) : MvPolynomial V ℝ :=
  if i = j then
    X i * ∑ k ∈ G.neighborFinset i, X k
  else if G.Adj i j then
    -(X i * X j)
  else
    0

/-- Definitional expansion of `itoCovariation`. -/
theorem itoCovariation_def (i j : V) :
    itoCovariation G i j =
      if i = j then
        X i * ∑ k ∈ G.neighborFinset i, X k
      else if G.Adj i j then
        -(X i * X j)
      else
        0 := by
  unfold itoCovariation
  rfl

@[simp]
theorem itoCovariation_self (i : V) :
    itoCovariation G i i = X i * ∑ k ∈ G.neighborFinset i, X k := by
  simp [itoCovariation_def]

theorem itoCovariation_of_adj {i j : V} (h : G.Adj i j) :
    itoCovariation G i j = -(X i * X j) := by
  simp [itoCovariation_def, h.ne, h]

theorem itoCovariation_of_ne_of_not_adj {i j : V} (hne : i ≠ j) (h : ¬G.Adj i j) :
    itoCovariation G i j = 0 := by
  simp [itoCovariation_def, hne, h]

theorem itoCovariation_comm (i j : V) :
    itoCovariation G i j = itoCovariation G j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · by_cases hadj : G.Adj i j
    · rw [itoCovariation_of_adj G hadj, itoCovariation_of_adj G hadj.symm, mul_comm]
    · have hnot : ¬G.Adj j i := fun h ↦ hadj h.symm
      rw [itoCovariation_of_ne_of_not_adj G hij hadj,
        itoCovariation_of_ne_of_not_adj G (Ne.symm hij) hnot]

/-- Every entry of the Itô multiplication table `itoCovariation G i j` is a homogeneous
polynomial of degree $2$. -/
theorem isHomogeneous_itoCovariation (i j : V) :
    (itoCovariation G i j).IsHomogeneous 2 := by
  rw [itoCovariation_def]
  split_ifs with hij hadj
  · have hsum : (∑ k ∈ G.neighborFinset i, (X k : MvPolynomial V ℝ)).IsHomogeneous 1 :=
      IsHomogeneous.sum _ _ 1 fun k _ ↦ isHomogeneous_X ℝ k
    simpa using (isHomogeneous_X ℝ i).mul hsum
  · exact ((isHomogeneous_X ℝ i).mul (isHomogeneous_X ℝ j)).neg
  · exact isHomogeneous_zero V ℝ 2

/-- The Itô drift operator $R(Y) = \frac{1}{2} \sum_{i, j \in V} \langle dX_i, dX_j \rangle_G
\frac{\partial^2 Y}{\partial X_i \partial X_j}$ on multivariate polynomials
`Y : MvPolynomial V ℝ` for the graph diffusion $dX_i = \sum_{j \in \mathcal{N}_i} \sqrt{X_i X_j}\,
dB_{ij}$ (`main.tex`, Eq. (1) and lines 110–128). -/
def itoDrift (Y : MvPolynomial V ℝ) : MvPolynomial V ℝ :=
  C (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, itoCovariation G i j * pderiv i (pderiv j Y)

/-- Definitional expansion of `itoDrift`. -/
theorem itoDrift_def (Y : MvPolynomial V ℝ) :
    itoDrift G Y =
      C (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, itoCovariation G i j * pderiv i (pderiv j Y) := by
  unfold itoDrift
  rfl

@[simp]
theorem itoDrift_zero : itoDrift G (0 : MvPolynomial V ℝ) = 0 := by
  simp [itoDrift_def]

theorem itoDrift_add (Y₁ Y₂ : MvPolynomial V ℝ) :
    itoDrift G (Y₁ + Y₂) = itoDrift G Y₁ + itoDrift G Y₂ := by
  simp only [itoDrift_def, map_add, mul_add, sum_add_distrib]

theorem itoDrift_C_mul (c : ℝ) (Y : MvPolynomial V ℝ) :
    itoDrift G (C c * Y) = C c * itoDrift G Y := by
  simp only [itoDrift_def, pderiv_C_mul, mul_sum]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

/-- **Homogeneity preservation of the Itô drift** (`main.tex`, lines 122–128):
if $Y$ is a homogeneous polynomial of degree $n$ in $X_i$ ($i \in G$), then the Itô drift
$R = \text{itoDrift } G\ Y$ in $dY = Q\, dB + R\, dt$ is again a homogeneous polynomial of degree
$n$. -/
theorem isHomogeneous_itoDrift {Y : MvPolynomial V ℝ} {n : ℕ} (hY : Y.IsHomogeneous n) :
    (itoDrift G Y).IsHomogeneous n := by
  rcases lt_or_ge n 2 with hn | hn
  · have hzero : itoDrift G Y = 0 := by
      rw [itoDrift_def]
      simp [pderiv_pderiv_eq_zero_of_isHomogeneous_lt_two hY hn]
    rw [hzero]
    exact isHomogeneous_zero V ℝ n
  · rw [itoDrift_def]
    refine IsHomogeneous.C_mul ?_ (1 / 2 : ℝ)
    refine IsHomogeneous.sum _ _ n fun i _ ↦ ?_
    refine IsHomogeneous.sum _ _ n fun j _ ↦ ?_
    have hp1 : (pderiv j Y).IsHomogeneous (n - 1) :=
      isHomogeneous_pderiv_of_ge_one hY (by omega) j
    have hp2 : (pderiv i (pderiv j Y)).IsHomogeneous (n - 2) := by
      have h := isHomogeneous_pderiv_of_ge_one hp1 (by omega) i
      rwa [show n - 1 - 1 = n - 2 by omega] at h
    have hmul := (isHomogeneous_itoCovariation G i j).mul hp2
    rwa [show 2 + (n - 2) = n by omega] at hmul

end ItoCalculus

/-! ### Narayana martingale polynomial invariants $Y_n$ and drift cancellation on $S_2$ -/

/-- Explicit Itô covariation entries on the star graph $S_2$:
$(dX_1)^2 = X_1 X_0\, dt$, $(dX_2)^2 = X_2 X_0\, dt$, and $(dX_1)(dX_2) = 0$
(`main.tex`, Eq. (2) and lines 110–119). -/
theorem itoCovariation_starGraphS2_leaves :
    itoCovariation starGraphS2 1 1 = X 1 * X 0 ∧
      itoCovariation starGraphS2 2 2 = X 2 * X 0 ∧
      itoCovariation starGraphS2 1 2 = 0 ∧
      itoCovariation starGraphS2 2 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [itoCovariation_self, neighborFinset_starGraphS2_one]
  · simp [itoCovariation_self, neighborFinset_starGraphS2_two]
  · exact itoCovariation_of_ne_of_not_adj starGraphS2 (by decide) starGraphS2_not_adj_one_two
  · exact itoCovariation_of_ne_of_not_adj starGraphS2 (by decide) starGraphS2_not_adj_two_one

/-- For any polynomial $Y \in \mathbb{R}[X_0, X_1, X_2]$ independent of the root variable $X_0$
($\frac{\partial Y}{\partial X_0} = 0$), the Itô drift on $S_2$ simplifies to
$R(Y) = \frac{1}{2} X_1 X_0 \frac{\partial^2 Y}{\partial X_1^2} +
\frac{1}{2} X_2 X_0 \frac{\partial^2 Y}{\partial X_2^2}$ (`main.tex`, lines 143–149). -/
theorem itoDrift_starGraphS2_of_pderiv_zero_eq_zero {Y : MvPolynomial (Fin 3) ℝ}
    (h0 : pderiv (0 : Fin 3) Y = 0) :
    itoDrift starGraphS2 Y =
      C (1 / 2 : ℝ) * (X 1 * X 0 * pderiv 1 (pderiv 1 Y) +
        X 2 * X 0 * pderiv 2 (pderiv 2 Y)) := by
  have hp0 : ∀ i : Fin 3, pderiv 0 (pderiv i Y) = 0 := fun i ↦ by
    rw [pderiv_comm 0 i Y, h0, map_zero]
  rw [itoDrift_def]
  congr 1
  rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  rcases itoCovariation_starGraphS2_leaves with ⟨_, _, h12, h21⟩
  simp [h0, hp0, h12, h21, neighborFinset_starGraphS2_one, neighborFinset_starGraphS2_two]

/-- The degree-$n$ homogeneous polynomial martingale invariant on $S_2$ (`main.tex`, Eq. (3),
lines 152–155):
$$Y_n = \sum_{i=1}^{n-1} \binom{n}{i} \binom{n-2}{i-1} (-1)^i X_1^i X_2^{n-i}.$$ -/
def narayanaMartingalePoly (n : ℕ) : MvPolynomial (Fin 3) ℝ :=
  ∑ i ∈ Icc 1 (n - 1),
    C ((n.choose i : ℝ) * ((n - 2).choose (i - 1) : ℝ) * (-1 : ℝ) ^ i) *
      X 1 ^ i * X 2 ^ (n - i)

/-- Definitional expansion of `narayanaMartingalePoly`. -/
theorem narayanaMartingalePoly_def (n : ℕ) :
    narayanaMartingalePoly n =
      ∑ i ∈ Icc 1 (n - 1),
        C ((n.choose i : ℝ) * ((n - 2).choose (i - 1) : ℝ) * (-1 : ℝ) ^ i) *
          X 1 ^ i * X 2 ^ (n - i) := by
  unfold narayanaMartingalePoly
  rfl

/-- Evaluation of `narayanaMartingalePoly n` at a state vector $x : \mathrm{Fin}\ 3 \to
\mathbb{R}$. -/
@[simp]
theorem eval_narayanaMartingalePoly (n : ℕ) (x : Fin 3 → ℝ) :
    MvPolynomial.eval x (narayanaMartingalePoly n) =
      ∑ i ∈ Icc 1 (n - 1),
        (n.choose i : ℝ) * ((n - 2).choose (i - 1) : ℝ) * (-1 : ℝ) ^ i *
          x 1 ^ i * x 2 ^ (n - i) := by
  simp [narayanaMartingalePoly_def]

/-- `narayanaMartingalePoly n` is a homogeneous polynomial of degree $n$ (`main.tex`,
lines 122–128 and 150–156). -/
theorem isHomogeneous_narayanaMartingalePoly (n : ℕ) :
    (narayanaMartingalePoly n).IsHomogeneous n := by
  rw [narayanaMartingalePoly_def]
  refine IsHomogeneous.sum _ _ n fun i hi ↦ ?_
  have hin : i ≤ n := by
    have := (mem_Icc.mp hi).2
    omega
  have h1 : (C ((n.choose i : ℝ) * ((n - 2).choose (i - 1) : ℝ) * (-1 : ℝ) ^ i) *
      (X (1 : Fin 3) : MvPolynomial (Fin 3) ℝ) ^ i).IsHomogeneous i :=
    isHomogeneous_C_mul_X_pow _ _ _
  have h2 : ((X (2 : Fin 3) : MvPolynomial (Fin 3) ℝ) ^ (n - i)).IsHomogeneous (n - i) :=
    isHomogeneous_X_pow _ _
  simpa [Nat.add_sub_of_le hin] using h1.mul h2

/-- Division-free combinatorial identity connecting the coefficients of $Y_n$ (`main.tex`,
Eq. (3) and Section 4) to the canonical Narayana numbers `Nat.narayanaNumber (n - 1) i`:
for $n \ge 2$ and $1 \le i \le n - 1$,
$\binom{n}{i} \binom{n - 2}{i - 1} = n \cdot N(n - 1, i)$. -/
theorem choose_mul_choose_sub_two_eq_mul_narayanaNumber {n i : ℕ} (hn : 2 ≤ n) (hi : 1 ≤ i) :
    n.choose i * (n - 2).choose (i - 1) = n * Nat.narayanaNumber (n - 1) i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hnar := Nat.mul_narayanaNumber_succ m k
  have habs := Nat.add_one_mul_choose_eq (m + 1) k
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k)
  calc (k + 1) * ((m + 1 + 1).choose (k + 1) * m.choose k)
      = ((m + 1 + 1).choose (k + 1) * (k + 1)) * m.choose k := by ring
    _ = ((m + 1 + 1) * (m + 1).choose k) * m.choose k := by rw [← habs]
    _ = (m + 2) * (m.choose k * (m + 1).choose k) := by ring
    _ = (m + 2) * ((k + 1) * Nat.narayanaNumber (m + 1) (k + 1)) := by rw [← hnar]
    _ = (k + 1) * ((m + 2) * Nat.narayanaNumber (m + 1) (k + 1)) := by ring

/-- As noted in `main.tex`, line 156, $\frac{1}{n} Y_n$ is a homogeneous polynomial of degree $n$
with coefficients of Narayana numbers:
$$\frac{1}{n} Y_n = \sum_{i=1}^{n-1} N(n - 1, i) (-1)^i X_1^i X_2^{n-i}.$$ -/
theorem inv_smul_narayanaMartingalePoly_eq_sum_narayanaNumber {n : ℕ} (hn : 2 ≤ n) :
    C (1 / (n : ℝ)) * narayanaMartingalePoly n =
      ∑ i ∈ Icc 1 (n - 1),
        C ((Nat.narayanaNumber (n - 1) i : ℝ) * (-1 : ℝ) ^ i) *
          X 1 ^ i * X 2 ^ (n - i) := by
  rw [narayanaMartingalePoly_def, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi1 : 1 ≤ i := (mem_Icc.mp hi).1
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hid : (n.choose i : ℝ) * ((n - 2).choose (i - 1) : ℝ) =
      (n : ℝ) * (Nat.narayanaNumber (n - 1) i : ℝ) := by
    exact_mod_cast choose_mul_choose_sub_two_eq_mul_narayanaNumber hn hi1
  rw [← mul_assoc, ← mul_assoc, ← C_mul]
  congr 2
  rw [hid]
  field_simp [hn0]

/-- The first factorial sum in the Itô drift expansion of $Y_n$ on $S_2$ (`main.tex`,
lines 145–146):
$$\frac{1}{2} \sum_{i=2}^{n-1} \frac{n!}{(n-i)!(i-1)!}\,
\frac{(n-2)!}{(n-i-1)!(i-2)!} (-1)^i X_1^{i-1} X_2^{n-i} X_0.$$ -/
def narayanaDriftFirstSum (n : ℕ) : MvPolynomial (Fin 3) ℝ :=
  C (1 / 2 : ℝ) * ∑ i ∈ Icc 2 (n - 1),
    C (((n.factorial : ℝ) / (((n - i).factorial : ℝ) * ((i - 1).factorial : ℝ))) *
      (((n - 2).factorial : ℝ) / (((n - i - 1).factorial : ℝ) * ((i - 2).factorial : ℝ))) *
      (-1 : ℝ) ^ i) * X 1 ^ (i - 1) * X 2 ^ (n - i) * X 0

/-- Definitional expansion of `narayanaDriftFirstSum`. -/
theorem narayanaDriftFirstSum_def (n : ℕ) :
    narayanaDriftFirstSum n =
      C (1 / 2 : ℝ) * ∑ i ∈ Icc 2 (n - 1),
        C (((n.factorial : ℝ) / (((n - i).factorial : ℝ) * ((i - 1).factorial : ℝ))) *
          (((n - 2).factorial : ℝ) / (((n - i - 1).factorial : ℝ) * ((i - 2).factorial : ℝ))) *
          (-1 : ℝ) ^ i) * X 1 ^ (i - 1) * X 2 ^ (n - i) * X 0 := by
  unfold narayanaDriftFirstSum
  rfl

/-- The second factorial sum in the Itô drift expansion of $Y_n$ on $S_2$ (`main.tex`,
lines 147–148):
$$\frac{1}{2} \sum_{i=1}^{n-2} \frac{n!}{(n-i-1)!i!}\,
\frac{(n-2)!}{(n-i-2)!(i-1)!} (-1)^i X_1^i X_2^{n-i-1} X_0.$$ -/
def narayanaDriftSecondSum (n : ℕ) : MvPolynomial (Fin 3) ℝ :=
  C (1 / 2 : ℝ) * ∑ i ∈ Icc 1 (n - 2),
    C (((n.factorial : ℝ) / (((n - i - 1).factorial : ℝ) * (i.factorial : ℝ))) *
      (((n - 2).factorial : ℝ) / (((n - i - 2).factorial : ℝ) * ((i - 1).factorial : ℝ))) *
      (-1 : ℝ) ^ i) * X 1 ^ i * X 2 ^ (n - i - 1) * X 0

/-- Definitional expansion of `narayanaDriftSecondSum`. -/
theorem narayanaDriftSecondSum_def (n : ℕ) :
    narayanaDriftSecondSum n =
      C (1 / 2 : ℝ) * ∑ i ∈ Icc 1 (n - 2),
        C (((n.factorial : ℝ) / (((n - i - 1).factorial : ℝ) * (i.factorial : ℝ))) *
          (((n - 2).factorial : ℝ) / (((n - i - 2).factorial : ℝ) * ((i - 1).factorial : ℝ))) *
          (-1 : ℝ) ^ i) * X 1 ^ i * X 2 ^ (n - i - 1) * X 0 := by
  unfold narayanaDriftSecondSum
  rfl

private lemma pderiv_zero_narayanaMartingalePoly (n : ℕ) :
    pderiv (0 : Fin 3) (narayanaMartingalePoly n) = 0 := by
  have h01 : (1 : Fin 3) ≠ 0 := by decide
  have h02 : (2 : Fin 3) ≠ 0 := by decide
  rw [narayanaMartingalePoly_def, map_sum]
  refine sum_eq_zero fun i _ ↦ ?_
  simp [pderiv_X_of_ne h01, pderiv_X_of_ne h02]

private lemma choose_mul_self_eq_factorial_div {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    (m.choose k : ℝ) * (k : ℝ) =
      (m.factorial : ℝ) / (((m - k).factorial : ℝ) * ((k - 1).factorial : ℝ)) := by
  have hfact := Nat.choose_mul_factorial_mul_factorial hkm
  have hk_fact : k.factorial = k * (k - 1).factorial := by
    cases k with
    | zero => omega
    | succ j => simp [Nat.factorial_succ]
  have hne1 : ((m - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne2 : ((k - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [eq_div_iff (mul_ne_zero hne1 hne2)]
  have hnat : m.choose k * k * ((m - k).factorial * (k - 1).factorial) = m.factorial := by
    calc m.choose k * k * ((m - k).factorial * (k - 1).factorial)
        = m.choose k * (k * (k - 1).factorial) * (m - k).factorial := by ring
      _ = m.choose k * k.factorial * (m - k).factorial := by rw [← hk_fact]
      _ = m.factorial := hfact
  exact_mod_cast hnat

private lemma choose_mul_sub_eq_factorial_div {m k : ℕ} (hkm : k < m) :
    (m.choose k : ℝ) * ((m - k : ℕ) : ℝ) =
      (m.factorial : ℝ) / (((m - k - 1).factorial : ℝ) * (k.factorial : ℝ)) := by
  have h1 : 1 ≤ m - k := by omega
  have h2 : m - k ≤ m := by omega
  have h := choose_mul_self_eq_factorial_div h1 h2
  rw [Nat.choose_symm (by omega : k ≤ m), show m - (m - k) = k by omega] at h
  simpa [mul_comm ((m - k - 1).factorial : ℝ)] using h

private lemma first_half_itoDrift_narayanaMartingalePoly (n : ℕ) :
    C (1 / 2 : ℝ) * (X 1 * X 0 * pderiv 1 (pderiv 1 (narayanaMartingalePoly n))) =
      narayanaDriftFirstSum n := by
  have h12 : (2 : Fin 3) ≠ 1 := by decide
  rw [narayanaMartingalePoly_def, map_sum, map_sum, mul_sum, narayanaDriftFirstSum_def]
  congr 1
  have hsplit : ∑ i ∈ Icc 1 (n - 1),
      X (1 : Fin 3) * X 0 *
        pderiv 1 (pderiv 1 (C ((n.choose i : ℝ) * ((n - 2).choose (i - 1) : ℝ) * (-1 : ℝ) ^ i) *
          X 1 ^ i * X 2 ^ (n - i))) =
      ∑ i ∈ Icc 2 (n - 1),
        X (1 : Fin 3) * X 0 *
          pderiv 1 (pderiv 1 (C ((n.choose i : ℝ) * ((n - 2).choose (i - 1) : ℝ) * (-1 : ℝ) ^ i) *
            X 1 ^ i * X 2 ^ (n - i))) := by
    refine (sum_subset (Icc_subset_Icc (by decide) le_rfl) fun i hi hni ↦ ?_).symm
    have hi1 : i = 1 := by
      have h1 := mem_Icc.mp hi
      have h2 : ¬(2 ≤ i ∧ i ≤ n - 1) := by rwa [mem_Icc] at hni
      omega
    subst hi1
    simp [pderiv_X_of_ne h12]
  rw [hsplit]
  refine sum_congr rfl fun i hi ↦ ?_
  rcases mem_Icc.mp hi with ⟨hi2, hin1⟩
  have hderiv1 : pderiv (1 : Fin 3) (X 1 ^ i * X (2 : Fin 3) ^ (n - i) : MvPolynomial (Fin 3) ℝ) =
      C (i : ℝ) * X 1 ^ (i - 1) * X 2 ^ (n - i) := by
    simp only [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_self, pderiv_X_of_ne h12,
      smul_eq_mul, mul_one, mul_zero, nsmul_eq_mul, ← C_eq_natCast]
    ring
  have hderiv2 : pderiv (1 : Fin 3) (X 1 ^ (i - 1) * X (2 : Fin 3) ^ (n - i) :
      MvPolynomial (Fin 3) ℝ) =
      C ((i - 1 : ℕ) : ℝ) * X 1 ^ (i - 2) * X 2 ^ (n - i) := by
    simp only [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_self, pderiv_X_of_ne h12,
      smul_eq_mul, mul_one, mul_zero, nsmul_eq_mul, ← C_eq_natCast,
      show i - 1 - 1 = i - 2 by omega]
    ring
  rw [mul_assoc (C _), pderiv_C_mul, hderiv1, mul_assoc (C (i : ℝ)), pderiv_C_mul,
    pderiv_C_mul, hderiv2]
  have hpow : (X (1 : Fin 3) : MvPolynomial (Fin 3) ℝ) * X 1 ^ (i - 2) = X 1 ^ (i - 1) := by
    rw [← pow_succ', show i - 2 + 1 = i - 1 by omega]
  have hf1 : (n.choose i : ℝ) * (i : ℝ) =
      (n.factorial : ℝ) / (((n - i).factorial : ℝ) * ((i - 1).factorial : ℝ)) :=
    choose_mul_self_eq_factorial_div (by omega) (by omega)
  have hf2 : ((n - 2).choose (i - 1) : ℝ) * ((i - 1 : ℕ) : ℝ) =
      ((n - 2).factorial : ℝ) / (((n - i - 1).factorial : ℝ) * ((i - 2).factorial : ℝ)) := by
    have h := choose_mul_self_eq_factorial_div (m := n - 2) (k := i - 1) (by omega) (by omega)
    simpa [show n - 2 - (i - 1) = n - i - 1 by omega, show i - 1 - 1 = i - 2 by omega] using h
  have hcoeff : ((n.choose i : ℝ) * ((n - 2).choose (i - 1) : ℝ) * (-1 : ℝ) ^ i) *
      (i : ℝ) * ((i - 1 : ℕ) : ℝ) =
      ((n.factorial : ℝ) / (((n - i).factorial : ℝ) * ((i - 1).factorial : ℝ))) *
      (((n - 2).factorial : ℝ) / (((n - i - 1).factorial : ℝ) * ((i - 2).factorial : ℝ))) *
      (-1 : ℝ) ^ i := by
    calc ((n.choose i : ℝ) * ((n - 2).choose (i - 1) : ℝ) * (-1 : ℝ) ^ i) *
          (i : ℝ) * ((i - 1 : ℕ) : ℝ)
        = ((n.choose i : ℝ) * (i : ℝ)) *
          (((n - 2).choose (i - 1) : ℝ) * ((i - 1 : ℕ) : ℝ)) * (-1 : ℝ) ^ i := by ring
      _ = _ := by rw [hf1, hf2]
  calc X (1 : Fin 3) * X 0 *
        (C ((n.choose i : ℝ) * ((n - 2).choose (i - 1) : ℝ) * (-1 : ℝ) ^ i) *
          (C (i : ℝ) * (C ((i - 1 : ℕ) : ℝ) * X 1 ^ (i - 2) * X 2 ^ (n - i))))
      = (C ((n.choose i : ℝ) * ((n - 2).choose (i - 1) : ℝ) * (-1 : ℝ) ^ i) *
          C (i : ℝ) * C ((i - 1 : ℕ) : ℝ)) *
        (X 1 * X 1 ^ (i - 2)) * X 2 ^ (n - i) * X 0 := by ring
    _ = _ := by rw [← C_mul, ← C_mul, hcoeff, hpow]

private lemma second_half_itoDrift_narayanaMartingalePoly (n : ℕ) :
    C (1 / 2 : ℝ) * (X 2 * X 0 * pderiv 2 (pderiv 2 (narayanaMartingalePoly n))) =
      narayanaDriftSecondSum n := by
  have h21 : (1 : Fin 3) ≠ 2 := by decide
  rw [narayanaMartingalePoly_def, map_sum, map_sum, mul_sum, narayanaDriftSecondSum_def]
  congr 1
  have hle : n - 2 ≤ n - 1 := by omega
  have hsplit : ∑ i ∈ Icc 1 (n - 1),
      X (2 : Fin 3) * X 0 *
        pderiv 2 (pderiv 2 (C ((n.choose i : ℝ) * ((n - 2).choose (i - 1) : ℝ) * (-1 : ℝ) ^ i) *
          X 1 ^ i * X 2 ^ (n - i))) =
      ∑ i ∈ Icc 1 (n - 2),
        X (2 : Fin 3) * X 0 *
          pderiv 2 (pderiv 2 (C ((n.choose i : ℝ) * ((n - 2).choose (i - 1) : ℝ) * (-1 : ℝ) ^ i) *
            X 1 ^ i * X 2 ^ (n - i))) := by
    refine (sum_subset (Icc_subset_Icc le_rfl hle) fun i hi hni ↦ ?_).symm
    rcases mem_Icc.mp hi with ⟨hi1, hin1⟩
    have hnot : ¬(1 ≤ i ∧ i ≤ n - 2) := by rwa [mem_Icc] at hni
    have hsub : n - i = 1 := by omega
    rw [hsub]
    simp [pderiv_X_of_ne h21]
  rw [hsplit]
  refine sum_congr rfl fun i hi ↦ ?_
  rcases mem_Icc.mp hi with ⟨hi1, hin2⟩
  have hderiv1 : pderiv (2 : Fin 3) (X (1 : Fin 3) ^ i * X 2 ^ (n - i) : MvPolynomial (Fin 3) ℝ) =
      C ((n - i : ℕ) : ℝ) * X 1 ^ i * X 2 ^ (n - i - 1) := by
    simp only [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_self, pderiv_X_of_ne h21,
      smul_eq_mul, mul_one, mul_zero, nsmul_eq_mul, ← C_eq_natCast]
    ring
  have hderiv2 : pderiv (2 : Fin 3) (X (1 : Fin 3) ^ i * X 2 ^ (n - i - 1) :
      MvPolynomial (Fin 3) ℝ) =
      C ((n - i - 1 : ℕ) : ℝ) * X 1 ^ i * X 2 ^ (n - i - 2) := by
    simp only [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_self, pderiv_X_of_ne h21,
      smul_eq_mul, mul_one, mul_zero, nsmul_eq_mul, ← C_eq_natCast,
      show n - i - 1 - 1 = n - i - 2 by omega]
    ring
  rw [mul_assoc (C _), pderiv_C_mul, hderiv1, mul_assoc (C ((n - i : ℕ) : ℝ)), pderiv_C_mul,
    pderiv_C_mul, hderiv2]
  have hpow : (X (2 : Fin 3) : MvPolynomial (Fin 3) ℝ) * X 2 ^ (n - i - 2) =
      X 2 ^ (n - i - 1) := by
    rw [← pow_succ', show n - i - 2 + 1 = n - i - 1 by omega]
  have hf1 : (n.choose i : ℝ) * ((n - i : ℕ) : ℝ) =
      (n.factorial : ℝ) / (((n - i - 1).factorial : ℝ) * (i.factorial : ℝ)) :=
    choose_mul_sub_eq_factorial_div (by omega)
  have hf2 : ((n - 2).choose (i - 1) : ℝ) * ((n - i - 1 : ℕ) : ℝ) =
      ((n - 2).factorial : ℝ) / (((n - i - 2).factorial : ℝ) * ((i - 1).factorial : ℝ)) := by
    have h := choose_mul_sub_eq_factorial_div (m := n - 2) (k := i - 1) (by omega)
    rwa [show n - 2 - (i - 1) - 1 = n - i - 2 by omega,
      show n - 2 - (i - 1) = n - i - 1 by omega] at h
  have hcoeff : ((n.choose i : ℝ) * ((n - 2).choose (i - 1) : ℝ) * (-1 : ℝ) ^ i) *
      ((n - i : ℕ) : ℝ) * ((n - i - 1 : ℕ) : ℝ) =
      ((n.factorial : ℝ) / (((n - i - 1).factorial : ℝ) * (i.factorial : ℝ))) *
      (((n - 2).factorial : ℝ) / (((n - i - 2).factorial : ℝ) * ((i - 1).factorial : ℝ))) *
      (-1 : ℝ) ^ i := by
    calc ((n.choose i : ℝ) * ((n - 2).choose (i - 1) : ℝ) * (-1 : ℝ) ^ i) *
          ((n - i : ℕ) : ℝ) * ((n - i - 1 : ℕ) : ℝ)
        = ((n.choose i : ℝ) * ((n - i : ℕ) : ℝ)) *
          (((n - 2).choose (i - 1) : ℝ) * ((n - i - 1 : ℕ) : ℝ)) * (-1 : ℝ) ^ i := by ring
      _ = _ := by rw [hf1, hf2]
  calc X (2 : Fin 3) * X 0 *
        (C ((n.choose i : ℝ) * ((n - 2).choose (i - 1) : ℝ) * (-1 : ℝ) ^ i) *
          (C ((n - i : ℕ) : ℝ) * (C ((n - i - 1 : ℕ) : ℝ) * X 1 ^ i * X 2 ^ (n - i - 2))))
      = (C ((n.choose i : ℝ) * ((n - 2).choose (i - 1) : ℝ) * (-1 : ℝ) ^ i) *
          C ((n - i : ℕ) : ℝ) * C ((n - i - 1 : ℕ) : ℝ)) *
        X 1 ^ i * (X 2 * X 2 ^ (n - i - 2)) * X 0 := by ring
    _ = _ := by rw [← C_mul, ← C_mul, hcoeff, hpow]

/-- **Explicit factorial expansion of the Itô drift $R$ of $Y_n$ on $S_2$** (`main.tex`,
lines 143–149):
$$R = \text{narayanaDriftFirstSum } n + \text{narayanaDriftSecondSum } n.$$ -/
theorem itoDrift_narayanaMartingalePoly_eq_add_factorial_sums (n : ℕ) :
    itoDrift starGraphS2 (narayanaMartingalePoly n) =
      narayanaDriftFirstSum n + narayanaDriftSecondSum n := by
  rw [itoDrift_starGraphS2_of_pderiv_zero_eq_zero (pderiv_zero_narayanaMartingalePoly n),
    mul_add, first_half_itoDrift_narayanaMartingalePoly,
    second_half_itoDrift_narayanaMartingalePoly]

/-- The two factorial sums in the Itô drift $R$ of $Y_n$ on $S_2$ are exact negatives of one
another via the index shift $i \mapsto i + 1$ (`main.tex`, lines 144–155). -/
theorem narayanaDriftFirstSum_eq_neg_secondSum (n : ℕ) :
    narayanaDriftFirstSum n = -narayanaDriftSecondSum n := by
  rw [narayanaDriftFirstSum_def, narayanaDriftSecondSum_def, ← mul_neg, ← sum_neg_distrib]
  congr 1
  refine sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
  · intro i hi
    rcases mem_Icc.mp hi with ⟨hi2, hin1⟩
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 := (mem_Icc.mp hi₁).1
    have h2 := (mem_Icc.mp hi₂).1
    omega
  · intro j hj
    rcases mem_Icc.mp hj with ⟨hj1, hjn2⟩
    exact ⟨j + 1, mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel j 1⟩
  · intro i hi
    rcases mem_Icc.mp hi with ⟨hi2, hin1⟩
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simp only [Nat.add_sub_cancel, show j + 1 - 2 = j - 1 by omega,
      show n - (j + 1) = n - j - 1 by omega, show n - j - 1 - 1 = n - j - 2 by omega,
      pow_succ, mul_neg, mul_one, map_neg]
    ring

/-- **Vanishing of the Itô drift of the Narayana polynomial invariants $Y_n$ on $S_2$**
(`main.tex`, lines 143–156): for every $n \in \mathbb{N}$ (in particular every $n \ge 2$),
$R(Y_n) = \text{itoDrift } S_2\ Y_n = 0$. -/
@[simp]
theorem itoDrift_narayanaMartingalePoly_eq_zero (n : ℕ) :
    itoDrift starGraphS2 (narayanaMartingalePoly n) = 0 := by
  rw [itoDrift_narayanaMartingalePoly_eq_add_factorial_sums,
    narayanaDriftFirstSum_eq_neg_secondSum, neg_add_cancel]

/-- By linearity, the normalized Narayana polynomial $\frac{1}{n} Y_n$ (`main.tex`, line 156)
also has identically zero Itô drift on $S_2$. -/
theorem itoDrift_inv_smul_narayanaMartingalePoly_eq_zero (n : ℕ) :
    itoDrift starGraphS2 (C (1 / (n : ℝ)) * narayanaMartingalePoly n) = 0 := by
  rw [itoDrift_C_mul, itoDrift_narayanaMartingalePoly_eq_zero, mul_zero]

end

end Papers.arxiv_2412_14777
