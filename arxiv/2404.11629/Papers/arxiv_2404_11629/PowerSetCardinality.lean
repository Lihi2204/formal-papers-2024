module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Zhou, "Rules and Algorithms for
   Objective Construction of Fuzzy Sets", arXiv:2404.11629 (v1),
   https://arxiv.org/abs/2404.11629. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_11629.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Power-Set Scalar Cardinality and Nested-Brace Interchangeability

Formalization of Theorems 1 and 2 from `arXiv:2404.11629v1` (*Rules and Algorithms for Objective
Construction of Fuzzy Sets* by Lei Zhou), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Power-set scalar cardinality (Theorem 1)**: For any fuzzy set $\tilde{A} : X \to [0, 1]$ on
   a finite universe $X$, the induced fuzzy set $\tilde{B}$ on $\mathcal{P}(X)$ satisfies
   $\mathrm{card}(\tilde{B}) = 2^{\mathrm{card}(\tilde{A})}$.
2. **Nested-brace interchangeability (Theorem 2)**: For all integers $m, n \in \mathbb{Z}$ and
   every $u \ge 0$ (in particular $u \in [0, 1]$), the forward/backward membership iterations
   $u_k(t)$ satisfy $u_m(u_n(u)) = u_{m+n}(u) = u_n(u_m(u))$, and restrict to endomaps
   `nestedBraceMemI k : unitInterval → unitInterval`.

## Main declarations

- `Papers.arxiv_2404_11629.sum_powerSetFuzzySet_powerset`: finite-subset induction identity
  $\sum_{y \in \mathcal{P}(S)} \mu_{\tilde{B}}(y) = 2^{\sum_{x \in S} \mu_{\tilde{A}}(x)}$.
- `Papers.arxiv_2404_11629.scalarCard_powerSetFuzzySet`: Theorem 1,
  $\mathrm{card}(\tilde{B}) = 2^{\mathrm{card}(\tilde{A})}$.
- `Papers.arxiv_2404_11629.scalarCardLFuzzy_powerSetFuzzySet`: bundled `LFuzzySet` version of
  Theorem 1.
- `Papers.arxiv_2404_11629.nestedBraceMem_succ`,
  `Papers.arxiv_2404_11629.nestedBraceMem_sub_one`: two-sided recurrence identities
  $u_{k+1}(t) = 2^{u_k(t)} - 1$ and $u_{k-1}(t) = \log_2(u_k(t) + 1)$ for $t \ge 0$.
- `Papers.arxiv_2404_11629.nestedBraceMemI`: restriction of `nestedBraceMem k` to `unitInterval`.
- `Papers.arxiv_2404_11629.nestedBraceMem_add`, `Papers.arxiv_2404_11629.nestedBraceMem_comm`,
  `Papers.arxiv_2404_11629.nestedBraceMemI_add`, `Papers.arxiv_2404_11629.nestedBraceMemI_comm`:
  Theorem 2, additive composition and commutativity of nested-brace membership operators.

## Source correspondence

- Section 2 (`arXiv:2404.11629v1`, Theorem 1, eq. (10)): `sum_powerSetFuzzySet_powerset`,
  `scalarCard_powerSetFuzzySet`, `scalarCardLFuzzy_powerSetFuzzySet`.
- Section 3 (`arXiv:2404.11629v1`, Theorem 2, eqs. (16)–(17)): `nestedBraceMem_succ_of_nonneg`,
  `nestedBraceMem_sub_one_of_le_zero`, `nestedBraceMem_succ`, `nestedBraceMem_sub_one`,
  `nestedBraceMem_mem_unitInterval`, `nestedBraceMemI`, `nestedBraceMem_add`,
  `nestedBraceMem_comm`, `nestedBraceMemI_add`, `nestedBraceMemI_comm`.
-/

@[expose] public section

namespace Papers.arxiv_2404_11629

open unitInterval

section PowerSetCardinality

/-- Multiplicative step law for `powerSetFuzzySet` upon inserting a fresh element `x ∉ s`. -/
theorem coe_powerSetFuzzySet_insert {X : Type*} [DecidableEq X] (A : X → I)
    {x : X} {s : Finset X} (hx : x ∉ s) :
    (powerSetFuzzySet X A (insert x s) : ℝ) =
      ((2 : ℝ) ^ (A x : ℝ) - 1) * (powerSetFuzzySet X A s : ℝ) := by
  rw [coe_powerSetFuzzySet_apply, Finset.prod_insert hx, coe_powerSetFuzzySet_apply]

/-- Inductive form of Theorem 1 over any finite subset `S : Finset X`:
$$\sum_{y \in \mathcal{P}(S)} \mu_{\tilde{B}}(y) = 2^{\sum_{x \in S} \mu_{\tilde{A}}(x)}.$$
The proof splits $\mathcal{P}(S \cup \{x\})$ into $\mathcal{P}(S)$ and
$\{y \cup \{x\} : y \in \mathcal{P}(S)\}$, matching the combinatorial decomposition in
`arXiv:2404.11629v1` Section 2. -/
theorem sum_powerSetFuzzySet_powerset {X : Type*} (A : X → I) (S : Finset X) :
    ∑ y ∈ S.powerset, (powerSetFuzzySet X A y : ℝ) = (2 : ℝ) ^ ∑ x ∈ S, (A x : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp
  | @insert x S hx ih =>
      have hdisj : Disjoint S.powerset (S.powerset.image (insert x)) := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        rw [Finset.mem_powerset] at hy1
        rcases Finset.mem_image.mp hy2 with ⟨z, _, rfl⟩
        exact hx (hy1 (Finset.mem_insert_self x z))
      have hinj : Set.InjOn (insert x) (S.powerset : Set (Finset X)) := by
        intro y₁ hy₁ y₂ hy₂ h_eq
        have hx₁ : x ∉ y₁ := fun h ↦ hx (Finset.mem_powerset.mp hy₁ h)
        have hx₂ : x ∉ y₂ := fun h ↦ hx (Finset.mem_powerset.mp hy₂ h)
        simpa [hx₁, hx₂] using congrArg (fun t ↦ t.erase x) h_eq
      have himg :
          (∑ y ∈ S.powerset.image (insert x), (powerSetFuzzySet X A y : ℝ)) =
            ((2 : ℝ) ^ (A x : ℝ) - 1) * ∑ y ∈ S.powerset, (powerSetFuzzySet X A y : ℝ) := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hxy : x ∉ y := fun h ↦ hx (Finset.mem_powerset.mp hy h)
        exact coe_powerSetFuzzySet_insert A hxy
      calc
        (∑ y ∈ (insert x S).powerset, (powerSetFuzzySet X A y : ℝ))
          = (∑ y ∈ S.powerset ∪ S.powerset.image (insert x), (powerSetFuzzySet X A y : ℝ)) := by
              rw [Finset.powerset_insert]
        _ = (∑ y ∈ S.powerset, (powerSetFuzzySet X A y : ℝ)) +
              ∑ y ∈ S.powerset.image (insert x), (powerSetFuzzySet X A y : ℝ) :=
              Finset.sum_union hdisj
        _ = (∑ y ∈ S.powerset, (powerSetFuzzySet X A y : ℝ)) +
              ((2 : ℝ) ^ (A x : ℝ) - 1) * ∑ y ∈ S.powerset, (powerSetFuzzySet X A y : ℝ) := by
              rw [himg]
        _ = (∑ y ∈ S.powerset, (powerSetFuzzySet X A y : ℝ)) * (2 : ℝ) ^ (A x : ℝ) := by
              ring
        _ = ((2 : ℝ) ^ ∑ z ∈ S, (A z : ℝ)) * (2 : ℝ) ^ (A x : ℝ) := by
              rw [ih]
        _ = (2 : ℝ) ^ ((∑ z ∈ S, (A z : ℝ)) + (A x : ℝ)) := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        _ = (2 : ℝ) ^ ∑ z ∈ insert x S, (A z : ℝ) := by
              rw [Finset.sum_insert hx, add_comm]

/-- **Theorem 1** (`arXiv:2404.11629v1`, Section 2): For a fuzzy set $\tilde{A} : X \to [0, 1]$ on
a finite universe $X$, the induced fuzzy set $\tilde{B} = \mathrm{powerSetFuzzySet}\ X\ \tilde{A}$
on $\mathcal{P}(X)$ satisfies
$$\mathrm{card}(\tilde{B}) = 2^{\mathrm{card}(\tilde{A})}.$$ -/
theorem scalarCard_powerSetFuzzySet {X : Type*} [Fintype X] (A : X → I) :
    scalarCard (powerSetFuzzySet X A) = (2 : ℝ) ^ scalarCard A := by
  calc
    scalarCard (powerSetFuzzySet X A)
      = ∑ y : Finset X, (powerSetFuzzySet X A y : ℝ) := scalarCard_def _
    _ = ∑ y ∈ (Finset.univ : Finset X).powerset, (powerSetFuzzySet X A y : ℝ) := by
          rw [Finset.powerset_univ]
    _ = (2 : ℝ) ^ ∑ x ∈ (Finset.univ : Finset X), (A x : ℝ) :=
          sum_powerSetFuzzySet_powerset A Finset.univ
    _ = (2 : ℝ) ^ scalarCard A := rfl

/-- Bundled `FuzzySet.LFuzzySet` formulation of Theorem 1 via `fuzzySetOrderIsoLFuzzySet`. -/
theorem scalarCardLFuzzy_powerSetFuzzySet {X : Type*} [Fintype X] (A : X → I) :
    scalarCardLFuzzy (fuzzySetOrderIsoLFuzzySet (Finset X) (powerSetFuzzySet X A)) =
      (2 : ℝ) ^ scalarCard A := by
  rw [scalarCardLFuzzy_def, OrderIso.symm_apply_apply]
  exact scalarCard_powerSetFuzzySet A

/-- For the empty fuzzy set `⊥`, the power-set fuzzy set has scalar cardinality `1`. -/
theorem scalarCard_powerSetFuzzySet_bot (X : Type*) [Fintype X] :
    scalarCard (powerSetFuzzySet X (⊥ : X → I)) = 1 := by
  rw [scalarCard_powerSetFuzzySet, scalarCard_bot, Real.rpow_zero]

/-- For the universal crisp fuzzy set `⊤`, the power-set fuzzy set has scalar cardinality
$2^{|X|}$. -/
theorem scalarCard_powerSetFuzzySet_top (X : Type*) [Fintype X] :
    scalarCard (powerSetFuzzySet X (⊤ : X → I)) = (2 : ℝ) ^ (Fintype.card X : ℝ) := by
  rw [scalarCard_powerSetFuzzySet, scalarCard_top]

/-- The scalar cardinality of `powerSetFuzzySet X A` is always at least `1`. -/
theorem one_le_scalarCard_powerSetFuzzySet {X : Type*} [Fintype X] (A : X → I) :
    1 ≤ scalarCard (powerSetFuzzySet X A) := by
  rw [scalarCard_powerSetFuzzySet]
  exact Real.one_le_rpow (by norm_num) (scalarCard_nonneg A)

/-- The scalar cardinality of `powerSetFuzzySet X A` is bounded above by $2^{|X|}$. -/
theorem scalarCard_powerSetFuzzySet_le {X : Type*} [Fintype X] (A : X → I) :
    scalarCard (powerSetFuzzySet X A) ≤ (2 : ℝ) ^ (Fintype.card X : ℝ) := by
  rw [scalarCard_powerSetFuzzySet]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (scalarCard_le_card A)

end PowerSetCardinality

section NestedBracesInterchangeability

private lemma expTwoSubOne_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ expTwoSubOne t := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ t := Real.one_le_rpow (by norm_num) ht
  linarith [expTwoSubOne_def t]

private lemma expTwoSubOne_iterate_nonneg (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ expTwoSubOne^[n] t := by
  induction n with
  | zero => exact ht
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact expTwoSubOne_nonneg ih

private lemma logTwoAddOne_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ logTwoAddOne t := by
  rw [logTwoAddOne_def]
  exact Real.logb_nonneg (by norm_num) (by linarith)

private lemma logTwoAddOne_iterate_nonneg (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ logTwoAddOne^[n] t := by
  induction n with
  | zero => exact ht
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact logTwoAddOne_nonneg ih

/-- Every integer iterate $u_k(t)$ preserves nonnegativity ($0 \le t \implies 0 \le u_k(t)$),
keeping all iterates inside the domain $(-1, \infty)$ where $2^{(\cdot)} - 1$ and
$\log_2(\cdot + 1)$ are mutual two-sided inverses. -/
theorem nestedBraceMem_nonneg (k : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ nestedBraceMem k t := by
  cases k with
  | ofNat n => exact expTwoSubOne_iterate_nonneg n ht
  | negSucc n => exact logTwoAddOne_iterate_nonneg (n + 1) ht

/-- Forward recurrence $u_{k+1}(t) = 2^{u_k(t)} - 1$ for all $k \ge 0$ and all
$t \in \mathbb{R}$. -/
theorem nestedBraceMem_succ_of_nonneg (k : ℤ) (hk : 0 ≤ k) (t : ℝ) :
    nestedBraceMem (k + 1) t = expTwoSubOne (nestedBraceMem k t) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  have hcast : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by omega
  rw [hcast, nestedBraceMem_natCast, nestedBraceMem_natCast, Function.iterate_succ_apply']

/-- Backward recurrence $u_{k-1}(t) = \log_2(u_k(t) + 1)$ for all $k \le 0$ and all
$t \in \mathbb{R}$. -/
theorem nestedBraceMem_sub_one_of_le_zero (k : ℤ) (hk : k ≤ 0) (t : ℝ) :
    nestedBraceMem (k - 1) t = logTwoAddOne (nestedBraceMem k t) := by
  cases k with
  | ofNat n =>
      cases n with
      | zero => rfl
      | succ n => simp at hk; linarith
  | negSucc n =>
      have hcast : Int.negSucc n - 1 = Int.negSucc (n + 1) := by omega
      rw [hcast, nestedBraceMem_negSucc, nestedBraceMem_negSucc, Function.iterate_succ_apply']

/-- Universal forward recurrence $u_{k+1}(t) = 2^{u_k(t)} - 1$ for all $k \in \mathbb{Z}$
whenever $0 \le t$. -/
theorem nestedBraceMem_succ (k : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    nestedBraceMem (k + 1) t = expTwoSubOne (nestedBraceMem k t) := by
  by_cases hk : 0 ≤ k
  · exact nestedBraceMem_succ_of_nonneg k hk t
  · have hk1 : k + 1 ≤ 0 := by omega
    have hback : nestedBraceMem k t = logTwoAddOne (nestedBraceMem (k + 1) t) := by
      have h := nestedBraceMem_sub_one_of_le_zero (k + 1) hk1 t
      simpa using h
    have hgt : -1 < nestedBraceMem (k + 1) t := by
      linarith [nestedBraceMem_nonneg (k + 1) ht]
    rw [hback, expTwoSubOne_logTwoAddOne hgt]

/-- Universal backward recurrence $u_{k-1}(t) = \log_2(u_k(t) + 1)$ for all $k \in \mathbb{Z}$
whenever $0 \le t$. -/
theorem nestedBraceMem_sub_one (k : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    nestedBraceMem (k - 1) t = logTwoAddOne (nestedBraceMem k t) := by
  have hsucc : nestedBraceMem k t = expTwoSubOne (nestedBraceMem (k - 1) t) := by
    have h := nestedBraceMem_succ (k - 1) ht
    simpa using h
  rw [hsucc, logTwoAddOne_expTwoSubOne]

private lemma expTwoSubOne_iterate_mem_unitInterval (n : ℕ) {t : ℝ} (ht : t ∈ I) :
    expTwoSubOne^[n] t ∈ I := by
  induction n with
  | zero => exact ht
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact expTwoSubOne_mem_unitInterval ih

private lemma logTwoAddOne_iterate_mem_unitInterval (n : ℕ) {t : ℝ} (ht : t ∈ I) :
    logTwoAddOne^[n] t ∈ I := by
  induction n with
  | zero => exact ht
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact logTwoAddOne_mem_unitInterval ih

/-- Every integer iterate `nestedBraceMem k` maps `unitInterval` into `unitInterval`. -/
theorem nestedBraceMem_mem_unitInterval (k : ℤ) {t : ℝ} (ht : t ∈ I) :
    nestedBraceMem k t ∈ I := by
  cases k with
  | ofNat n => exact expTwoSubOne_iterate_mem_unitInterval n ht
  | negSucc n => exact logTwoAddOne_iterate_mem_unitInterval (n + 1) ht

/-- Integer-indexed nested-brace iteration $u_k : [0, 1] \to [0, 1]$ on `unitInterval`. -/
noncomputable def nestedBraceMemI (k : ℤ) (t : I) : I :=
  ⟨nestedBraceMem k (t : ℝ), nestedBraceMem_mem_unitInterval k t.2⟩

/-- Real coercion of `nestedBraceMemI`. -/
@[simp] lemma coe_nestedBraceMemI (k : ℤ) (t : I) :
    (nestedBraceMemI k t : ℝ) = nestedBraceMem k (t : ℝ) := rfl

/-- At $k = 0$, `nestedBraceMemI 0` is the identity on `unitInterval`. -/
@[simp] lemma nestedBraceMemI_zero (t : I) :
    nestedBraceMemI 0 t = t := Subtype.ext rfl

/-- At $k = 1$, `nestedBraceMemI 1` equals `expTwoSubOneI`. -/
@[simp] lemma nestedBraceMemI_one (t : I) :
    nestedBraceMemI 1 t = expTwoSubOneI t := Subtype.ext rfl

/-- At $t = 0$, $u_k(0) = 0$ for every $k \in \mathbb{Z}$. -/
@[simp] theorem nestedBraceMem_zero_eq (k : ℤ) :
    nestedBraceMem k 0 = 0 := by
  induction k using Int.induction_on with
  | zero => rfl
  | succ k ih => rw [nestedBraceMem_succ k le_rfl, ih, expTwoSubOne_zero]
  | pred k ih => rw [nestedBraceMem_sub_one (-↑k) le_rfl, ih, logTwoAddOne_zero]

/-- At $t = 1$, $u_k(1) = 1$ for every $k \in \mathbb{Z}$. -/
@[simp] theorem nestedBraceMem_one_eq (k : ℤ) :
    nestedBraceMem k 1 = 1 := by
  induction k using Int.induction_on with
  | zero => rfl
  | succ k ih => rw [nestedBraceMem_succ k zero_le_one, ih, expTwoSubOne_one]
  | pred k ih => rw [nestedBraceMem_sub_one (-↑k) zero_le_one, ih, logTwoAddOne_one]

/-- **Theorem 2, additive law** (`arXiv:2404.11629v1`, Section 3): For all $m, n \in \mathbb{Z}$
and every $u \ge 0$,
$$u_m(u_n(u)) = u_{m+n}(u).$$ -/
theorem nestedBraceMem_add (m n : ℤ) {u : ℝ} (hu : 0 ≤ u) :
    nestedBraceMem m (nestedBraceMem n u) = nestedBraceMem (m + n) u := by
  have hnu : 0 ≤ nestedBraceMem n u := nestedBraceMem_nonneg n hu
  induction m using Int.induction_on with
  | zero =>
      simp
  | succ m ih =>
      have hidx : (m : ℤ) + 1 + n = ((m : ℤ) + n) + 1 := by omega
      rw [nestedBraceMem_succ m hnu, ih, hidx, nestedBraceMem_succ (m + n) hu]
  | pred m ih =>
      have hidx : -(m : ℤ) - 1 + n = (-(m : ℤ) + n) - 1 := by omega
      rw [nestedBraceMem_sub_one (-↑m) hnu, ih, hidx, nestedBraceMem_sub_one (-↑m + n) hu]

/-- **Theorem 2, commutativity** (`arXiv:2404.11629v1`, Section 3): For all $m, n \in \mathbb{Z}$
and every $u \ge 0$,
$$u_m(u_n(u)) = u_n(u_m(u)).$$ -/
theorem nestedBraceMem_comm (m n : ℤ) {u : ℝ} (hu : 0 ≤ u) :
    nestedBraceMem m (nestedBraceMem n u) = nestedBraceMem n (nestedBraceMem m u) := by
  rw [nestedBraceMem_add m n hu, nestedBraceMem_add n m hu, add_comm]

/-- **Theorem 2, additive law on `[0, 1]`**: For all $m, n \in \mathbb{Z}$ and $u \in [0, 1]$,
`nestedBraceMemI m (nestedBraceMemI n u) = nestedBraceMemI (m + n) u`. -/
theorem nestedBraceMemI_add (m n : ℤ) (u : I) :
    nestedBraceMemI m (nestedBraceMemI n u) = nestedBraceMemI (m + n) u := by
  ext
  exact nestedBraceMem_add m n u.2.1

/-- **Theorem 2, commutativity on `[0, 1]`**: For all $m, n \in \mathbb{Z}$ and $u \in [0, 1]$,
`nestedBraceMemI m (nestedBraceMemI n u) = nestedBraceMemI n (nestedBraceMemI m u)`. -/
theorem nestedBraceMemI_comm (m n : ℤ) (u : I) :
    nestedBraceMemI m (nestedBraceMemI n u) = nestedBraceMemI n (nestedBraceMemI m u) := by
  ext
  exact nestedBraceMem_comm m n u.2.1

/-- Cancellation case of Theorem 2 (`arXiv:2404.11629v1`, Section 3): when $m + n = 0$ and
$u \ge 0$, $u_m(u_n(u)) = u$. -/
theorem nestedBraceMem_add_eq_self_of_add_eq_zero {m n : ℤ} (hmn : m + n = 0)
    {u : ℝ} (hu : 0 ≤ u) :
    nestedBraceMem m (nestedBraceMem n u) = u := by
  rw [nestedBraceMem_add m n hu, hmn, nestedBraceMem_zero]

/-- Positive-net-nesting case of Theorem 2 (`arXiv:2404.11629v1`, Section 3): when $m + n > 0$ and
$u \ge 0$, $u_m(u_n(u))$ equals $(2^{(\cdot)} - 1)^{m+n}(u)$. -/
theorem nestedBraceMem_add_eq_exp_of_add_pos {m n : ℤ} (hmn : 0 < m + n)
    {u : ℝ} (hu : 0 ≤ u) :
    nestedBraceMem m (nestedBraceMem n u) = expTwoSubOne^[(m + n).toNat] u := by
  rw [nestedBraceMem_add m n hu]
  have hcast : (((m + n).toNat : ℕ) : ℤ) = m + n := Int.toNat_of_nonneg (le_of_lt hmn)
  conv_lhs => rw [← hcast]
  rfl

/-- Negative-net-nesting case of Theorem 2 (`arXiv:2404.11629v1`, Section 3): when $m + n < 0$ and
$u \ge 0$, $u_m(u_n(u))$ equals $(\log_2(\cdot + 1))^{|m+n|}(u)$. -/
theorem nestedBraceMem_add_eq_log_of_add_neg {m n : ℤ} (hmn : m + n < 0)
    {u : ℝ} (hu : 0 ≤ u) :
    nestedBraceMem m (nestedBraceMem n u) = logTwoAddOne^[(-(m + n)).toNat] u := by
  rw [nestedBraceMem_add m n hu]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, m + n = Int.negSucc k := ⟨(-(m + n)).toNat - 1, by omega⟩
  have htoNat : (-(m + n)).toNat = k + 1 := by omega
  rw [htoNat, hk, nestedBraceMem_negSucc]

/-- Superstructure correspondence for nonnegative nested braces (`arXiv:2404.11629v1`,
Section 3): applying the singleton constructor $y \mapsto \{y\}$ $n$ times to an atom $x \in X$
yields real membership degree $u_n(\mu_{\tilde{A}}(x))$. -/
theorem coe_superstructureMem_singleton_iterate {X : Type*} (A : X → I) (x : X) (n : ℕ) :
    (superstructureMem A ((fun y : Superstructure X ↦ Superstructure.set [y])^[n] (.atom x)) : ℝ) =
      nestedBraceMem (n : ℤ) (A x : ℝ) := by
  induction n with
  | zero =>
      rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', coe_superstructureMem_set]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [ih, ← expTwoSubOne_def, ← nestedBraceMem_succ_of_nonneg (n : ℤ) (Int.natCast_nonneg n)]
      have hcast : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by omega
      rw [hcast]

end NestedBracesInterchangeability

end Papers.arxiv_2404_11629
