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

public import PaperLib.Logic.ManyValued.CompositionalInference
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Definitions, Superstructure Rules, and Binary Sequences for Objective Fuzzy Set Construction

Core definitions and structural identities for `arXiv:2404.11629v1` (*Rules and Algorithms for
Objective Construction of Fuzzy Sets* by Lei Zhou), built on canonical `unitInterval`-valued fuzzy
sets `U → unitInterval` and `FuzzySet.LFuzzySet unitInterval U`:

1. **Scalar cardinality**: `scalarCard` summing membership degrees over a finite universe.
2. **Superstructure and construction rules (Rules 1–4)**: `Superstructure X`, `superstructureRank`,
   `superstructureMem`, `constructFuzzySet`, `powerSetFuzzySet`, and the fuzzy ZFC pairing,
   power-set, union, and classical `{0, 1}` consistency identities.
3. **Nested-brace iteration and binary sequences (Rules 5–6)**: `expTwoSubOne`, `logTwoAddOne`,
   `nestedBraceMem`, `BinarySeq`, and the scalar-cardinality series `cardSeries`.

## Main declarations

- `Papers.arxiv_2404_11629.scalarCard`: scalar cardinality $\mathrm{card}(\tilde{A})$.
- `Papers.arxiv_2404_11629.Superstructure`: hereditarily finite superstructure $S(X)$ over $X$.
- `Papers.arxiv_2404_11629.superstructureMem`, `Papers.arxiv_2404_11629.powerSetFuzzySet`:
  recursive superstructure and power-set fuzzy membership rules.
- `Papers.arxiv_2404_11629.nestedBraceMem`: forward/backward exponential-logarithmic iteration
  $u_k(t)$ indexed by $k \in \mathbb{Z}$.
- `Papers.arxiv_2404_11629.BinarySeq`, `Papers.arxiv_2404_11629.cardSeries`: binary sequences
  $\mathbf{a} = (a_{m^*}, a_{m^*+1}, \dots)$ with $m^* \le 0$, $a_{m^*} = a_0 = 1$, and their
  scalar-cardinality series $G_{\mathbf{a}}(t)$.

## Source correspondence

- Section 1 (`arXiv:2404.11629v1`, eqs. (1)–(3)): `scalarCard`, `Superstructure`,
  `superstructureRank`.
- Section 2 (`arXiv:2404.11629v1`, eqs. (4)–(9), Rules 1–4): `superstructureMem`,
  `constructFuzzySet`, `powerSetFuzzySet`, `fuzzy_pairing_axiom`, `fuzzy_power_set_axiom`,
  `fuzzy_union_axiom`, `superstructureMem_eq_one_of_all_one`,
  `superstructureMem_set_eq_zero_of_mem_zero`.
- Section 3 (`arXiv:2404.11629v1`, eqs. (11)–(17), Rules 5–6): `expTwoSubOne`, `logTwoAddOne`,
  `nestedBraceMem`, `BinarySeq`, `cardSeries`.

## Formalization Notes

None in definitions; see `README.md#formalization-notes` for minor notation notes in Section 3.
-/

@[expose] public section

namespace Papers.arxiv_2404_11629

open unitInterval

section ScalarCardinality

variable {U : Type*}

/-- The scalar cardinality $\mathrm{card}(\tilde{A}) = \sum_{x \in U} \mu_{\tilde{A}}(x)$ of a
unit-interval fuzzy set $\tilde{A} : U \to [0, 1]$ on a finite universe `U`. -/
def scalarCard [Fintype U] (A : U → I) : ℝ :=
  ∑ x : U, (A x : ℝ)

/-- Definitional unfolding of `scalarCard`. -/
lemma scalarCard_def [Fintype U] (A : U → I) :
    scalarCard A = ∑ x : U, (A x : ℝ) := rfl

/-- Scalar cardinality of an `LFuzzySet unitInterval U` via `fuzzySetOrderIsoLFuzzySet`. -/
noncomputable def scalarCardLFuzzy [Fintype U] (μ : FuzzySet.LFuzzySet I U) : ℝ :=
  scalarCard ((fuzzySetOrderIsoLFuzzySet U).symm μ)

/-- Definitional unfolding of `scalarCardLFuzzy`. -/
lemma scalarCardLFuzzy_def [Fintype U] (μ : FuzzySet.LFuzzySet I U) :
    scalarCardLFuzzy μ = scalarCard ((fuzzySetOrderIsoLFuzzySet U).symm μ) := rfl

/-- Scalar cardinality is nonnegative. -/
theorem scalarCard_nonneg [Fintype U] (A : U → I) : 0 ≤ scalarCard A :=
  Finset.sum_nonneg fun x _ ↦ (A x).2.1

/-- Scalar cardinality is bounded above by the cardinality of the universe `U`. -/
theorem scalarCard_le_card [Fintype U] (A : U → I) :
    scalarCard A ≤ (Fintype.card U : ℝ) := by
  calc
    scalarCard A = ∑ x : U, (A x : ℝ) := rfl
    _ ≤ ∑ _x : U, (1 : ℝ) := Finset.sum_le_sum fun x _ ↦ (A x).2.2
    _ = (Fintype.card U : ℝ) := by simp

/-- The empty fuzzy set `⊥` has scalar cardinality `0`. -/
@[simp] theorem scalarCard_bot [Fintype U] : scalarCard (⊥ : U → I) = 0 := by
  simp [scalarCard_def]

/-- The universal fuzzy set `⊤` has scalar cardinality equal to `Fintype.card U`. -/
@[simp] theorem scalarCard_top [Fintype U] :
    scalarCard (⊤ : U → I) = (Fintype.card U : ℝ) := by
  simp [scalarCard_def]

/-- The scalar cardinality of a crisp indicator fuzzy set `crispFuzzySet s` equals `s.card`. -/
theorem scalarCard_crispFuzzySet [Fintype U] (s : Finset U) :
    scalarCard (crispFuzzySet (s : Set U)) = (s.card : ℝ) := by
  classical
  have hsum : (∑ x : U, (crispFuzzySet (s : Set U) x : ℝ)) =
      ∑ x : U, if x ∈ s then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [crispFuzzySet_apply, Finset.mem_coe]
    split_ifs <;> simp
  rw [scalarCard_def, hsum, Finset.sum_boole]
  simp

end ScalarCardinality

section SuperstructureRules

/-- Hereditarily finite sets in the superstructure $S(X) = \bigcup_{j=0}^\infty S_j(X)$ over a
universe `X` of atoms (`atom x` lies in $S_0(X)$, and `set l` represents a finite collection of
lower-rank superstructure elements). -/
inductive Superstructure (X : Type*) : Type _ where
  | atom : X → Superstructure X
  | set : List (Superstructure X) → Superstructure X

mutual
/-- Cumulative stage rank $j$ such that $y \in S_j(X)$, where $S_0(X) = X$ and
$S_{j+1}(X) = S_j(X) \cup \mathcal{P}(S_j(X))$. -/
def superstructureRank {X : Type*} : Superstructure X → ℕ
  | .atom _ => 0
  | .set l => superstructureRankList l + 1

/-- Maximum rank across a list of superstructure elements. -/
def superstructureRankList {X : Type*} : List (Superstructure X) → ℕ
  | [] => 0
  | y :: ys => max (superstructureRank y) (superstructureRankList ys)
end

/-- Definitional unfolding of `superstructureRank` on an atom. -/
@[simp] lemma superstructureRank_atom {X : Type*} (x : X) :
    superstructureRank (Superstructure.atom x) = 0 := rfl

/-- Definitional unfolding of `superstructureRank` on a set. -/
@[simp] lemma superstructureRank_set {X : Type*} (l : List (Superstructure X)) :
    superstructureRank (Superstructure.set l) = superstructureRankList l + 1 := rfl

/-- Predicate asserting that `y : Superstructure X` belongs to stage $S_j(X)$ of the
superstructure over `X`. -/
def InSuperstructureStage {X : Type*} (j : ℕ) (y : Superstructure X) : Prop :=
  superstructureRank y ≤ j

/-- Definitional unfolding of `InSuperstructureStage`. -/
@[simp] lemma inSuperstructureStage_iff {X : Type*} (j : ℕ) (y : Superstructure X) :
    InSuperstructureStage j y ↔ superstructureRank y ≤ j := Iff.rfl

/-- Every element of `Superstructure X` lies in some finite stage $S_j(X)$. -/
theorem exists_inSuperstructureStage {X : Type*} (y : Superstructure X) :
    ∃ j : ℕ, InSuperstructureStage j y :=
  ⟨superstructureRank y, le_rfl⟩

/-- The elementary membership transformation $t \mapsto 2^t - 1$ on $\mathbb{R}$. -/
noncomputable def expTwoSubOne (t : ℝ) : ℝ :=
  (2 : ℝ) ^ t - 1

/-- Definitional unfolding of `expTwoSubOne`. -/
lemma expTwoSubOne_def (t : ℝ) : expTwoSubOne t = (2 : ℝ) ^ t - 1 := rfl

/-- `expTwoSubOne 0 = 0`. -/
@[simp] lemma expTwoSubOne_zero : expTwoSubOne 0 = 0 := by
  simp [expTwoSubOne_def]

/-- `expTwoSubOne 1 = 1`. -/
@[simp] lemma expTwoSubOne_one : expTwoSubOne 1 = 1 := by
  norm_num [expTwoSubOne_def]

/-- `expTwoSubOne` maps `[0, 1]` into `[0, 1]`. -/
lemma expTwoSubOne_mem_unitInterval {t : ℝ} (ht : t ∈ I) :
    expTwoSubOne t ∈ I := by
  refine ⟨?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ t :=
      Real.one_le_rpow (by norm_num) ht.1
    linarith [expTwoSubOne_def t]
  · have h2 : (2 : ℝ) ^ t ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) ht.2
    norm_num at h2
    linarith [expTwoSubOne_def t]

/-- `expTwoSubOne` as an endomap on `unitInterval`. -/
noncomputable def expTwoSubOneI (t : I) : I :=
  ⟨expTwoSubOne (t : ℝ), expTwoSubOne_mem_unitInterval t.2⟩

/-- Real coercion of `expTwoSubOneI`. -/
@[simp] lemma coe_expTwoSubOneI (t : I) :
    (expTwoSubOneI t : ℝ) = expTwoSubOne (t : ℝ) := rfl

mutual
/-- Recursive superstructure membership degree $\mu^*(y) \in [0, 1]$ induced by a fuzzy set
$\tilde{A} : X \to [0, 1]$ via Rules 2, 3, and 4:
- $\mu^*(\mathrm{atom}(x)) = \mu_{\tilde{A}}(x)$ (Rule 2);
- $\mu^*(\mathrm{set}(l)) = \prod_{z \in l} \left(2^{\mu^*(z)} - 1\right)$ (Rules 3 and 4). -/
noncomputable def superstructureMem {X : Type*} (A : X → I) : Superstructure X → I
  | .atom x => A x
  | .set l => superstructureMemList A l

/-- Product of `expTwoSubOneI (superstructureMem A z)` across a list `l` in `unitInterval`. -/
noncomputable def superstructureMemList {X : Type*} (A : X → I) : List (Superstructure X) → I
  | [] => 1
  | z :: zs => expTwoSubOneI (superstructureMem A z) * superstructureMemList A zs
end

/-- Rule 2: on an atom `x : X`, `superstructureMem A (.atom x)` equals `A x`. -/
@[simp] lemma superstructureMem_atom {X : Type*} (A : X → I) (x : X) :
    superstructureMem A (.atom x) = A x := rfl

private lemma coe_superstructureMemList {X : Type*} (A : X → I) :
    ∀ l : List (Superstructure X),
      (superstructureMemList A l : ℝ) =
        (l.map fun z ↦ (2 : ℝ) ^ (superstructureMem A z : ℝ) - 1).prod
  | [] => by simp [superstructureMemList]
  | z :: zs => by
      simp only [superstructureMemList, Set.Icc.coe_mul, coe_expTwoSubOneI, expTwoSubOne_def,
        List.map_cons, List.prod_cons]
      rw [coe_superstructureMemList A zs]

/-- Rule 4: on a list `l : List (Superstructure X)`, the real membership value of
`superstructureMem A (.set l)` is $\prod_{z \in l} (2^{\mu^*(z)} - 1)$. -/
@[simp] theorem coe_superstructureMem_set {X : Type*} (A : X → I)
    (l : List (Superstructure X)) :
    (superstructureMem A (.set l) : ℝ) =
      (l.map fun z ↦ (2 : ℝ) ^ (superstructureMem A z : ℝ) - 1).prod :=
  coe_superstructureMemList A l

/-- Rule 3: the empty set in `Superstructure X` always has membership degree `1`. -/
@[simp] theorem superstructureMem_empty {X : Type*} (A : X → I) :
    superstructureMem A (.set []) = 1 := rfl

/-- Constructing a new fuzzy set $\tilde{B} : Y \to [0, 1]$ from $\tilde{A} : X \to [0, 1]$ on
any universe `Y` embedded into the superstructure $S(X)$ (Rule 1). -/
noncomputable def constructFuzzySet {X Y : Type*} (A : X → I)
    (embed : Y → Superstructure X) : Y → I :=
  fun y ↦ superstructureMem A (embed y)

/-- Pointwise evaluation of `constructFuzzySet`. -/
@[simp] lemma constructFuzzySet_apply {X Y : Type*} (A : X → I)
    (embed : Y → Superstructure X) (y : Y) :
    constructFuzzySet A embed y = superstructureMem A (embed y) := rfl

/-- The fuzzy set $\tilde{B}$ induced on the power set $\mathcal{P}(X)$ (`Finset X`) of a
universe `X` by Rules 3 and 4:
$\mu_{\tilde{B}}(s) = \prod_{x \in s} (2^{\mu_{\tilde{A}}(x)} - 1)$. -/
noncomputable def powerSetFuzzySet (X : Type*) (A : X → I) : Finset X → I :=
  fun s ↦
    ⟨∏ x ∈ s, (expTwoSubOneI (A x) : ℝ),
      ⟨Finset.prod_nonneg fun x _ ↦ (expTwoSubOneI (A x)).2.1,
       Finset.prod_le_one₀ (fun x _ ↦ (expTwoSubOneI (A x)).2.1)
         (fun x _ ↦ (expTwoSubOneI (A x)).2.2)⟩⟩

/-- Pointwise real value of `powerSetFuzzySet X A s`. -/
@[simp] theorem coe_powerSetFuzzySet_apply {X : Type*} (A : X → I) (s : Finset X) :
    (powerSetFuzzySet X A s : ℝ) = ∏ x ∈ s, ((2 : ℝ) ^ (A x : ℝ) - 1) := by
  simp [powerSetFuzzySet, expTwoSubOne_def]

/-- On `∅`, `powerSetFuzzySet X A ∅ = 1` (Rule 3). -/
@[simp] theorem powerSetFuzzySet_empty {X : Type*} (A : X → I) :
    powerSetFuzzySet X A ∅ = 1 := by
  ext; simp

/-- Fuzzy Axiom of Pairing (eq. (4)): if $\mu_{\tilde{A}}(x) = 1$ for all $x \in X$ and
$\mu_{\tilde{B}}(y) = 1$ for all $y \in Y$, then the induced membership degrees at $X$ and $Y$
both equal `1`. -/
theorem fuzzy_pairing_axiom {X Y : Type*} [Fintype X] [Fintype Y]
    {A : X → I} {B : Y → I} (hA : ∀ x, A x = 1) (hB : ∀ y, B y = 1) :
    powerSetFuzzySet X A Finset.univ = 1 ∧ powerSetFuzzySet Y B Finset.univ = 1 := by
  refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩ <;>
  · simp only [coe_powerSetFuzzySet_apply, hA, hB, Set.Icc.coe_one, Real.rpow_one,
      Finset.prod_const, Finset.card_univ]
    norm_num

/-- Fuzzy Axiom of Power Set (eq. (6)): if $\mu_{\tilde{A}}(x) = 1$ for all $x \in X$, then
$\mu_{\tilde{B}}(y) = 1$ for every $y \in \mathcal{P}(X)$. -/
theorem fuzzy_power_set_axiom {X : Type*} {A : X → I} (hA : ∀ x, A x = 1)
    (y : Finset X) : powerSetFuzzySet X A y = 1 := by
  ext
  simp only [coe_powerSetFuzzySet_apply, hA, Set.Icc.coe_one, Real.rpow_one, Finset.prod_const]
  norm_num

/-- Fuzzy Axiom of Union (eq. (5)): if $\mu_{\tilde{A}}(x) = 1$ for every $x \in X$, then for
every $x \in X$ and every $y \in x$ in the superstructure, setting $\mu_{\tilde{B}}(y) = 1$
satisfies the unit-membership condition on $\bigcup X$. -/
theorem fuzzy_union_axiom {X : Type*} {A : X → I} (hA : ∀ x, A x = 1)
    {x : X} {y : Superstructure X} (hy : y = .atom x) :
    superstructureMem A y = 1 := by
  subst hy; exact hA x

/-- Classical set consistency (Section 2): if every atom in `X` has membership `1`, then every
element in `Superstructure X` has membership `1`. -/
theorem superstructureMem_eq_one_of_all_one {X : Type*} {A : X → I} (hA : ∀ x, A x = 1) :
    ∀ y : Superstructure X, superstructureMem A y = 1
  | .atom x => hA x
  | .set l => by
      ext
      rw [coe_superstructureMem_set]
      have hmap :
          (l.map fun z ↦ (2 : ℝ) ^ (superstructureMem A z : ℝ) - 1) = l.map fun _ ↦ (1 : ℝ) := by
        refine List.map_congr_left fun z _ ↦ ?_
        rw [superstructureMem_eq_one_of_all_one hA z]
        norm_num
      simp [hmap]

/-- Classical set consistency (Section 2): if a set `l` in `Superstructure X` contains an element
`z` with membership `0`, then `superstructureMem A (.set l) = 0`. -/
theorem superstructureMem_set_eq_zero_of_mem_zero {X : Type*} (A : X → I)
    {l : List (Superstructure X)} {z : Superstructure X}
    (hz : z ∈ l) (hz0 : superstructureMem A z = 0) :
    superstructureMem A (.set l) = 0 := by
  ext
  rw [coe_superstructureMem_set]
  apply List.prod_eq_zero
  refine List.mem_map.mpr ⟨z, hz, ?_⟩
  simp [hz0]

end SuperstructureRules

section NestedBracesAndBinarySeq

/-- The inverse elementary membership transformation $t \mapsto \log_2(t + 1)$ on $\mathbb{R}$. -/
noncomputable def logTwoAddOne (t : ℝ) : ℝ :=
  Real.logb 2 (t + 1)

/-- Definitional unfolding of `logTwoAddOne`. -/
lemma logTwoAddOne_def (t : ℝ) : logTwoAddOne t = Real.logb 2 (t + 1) := rfl

/-- `logTwoAddOne 0 = 0`. -/
@[simp] lemma logTwoAddOne_zero : logTwoAddOne 0 = 0 := by
  simp [logTwoAddOne_def]

/-- `logTwoAddOne 1 = 1`. -/
@[simp] lemma logTwoAddOne_one : logTwoAddOne 1 = 1 := by
  rw [logTwoAddOne_def]
  norm_num

/-- `logTwoAddOne` is a left inverse to `expTwoSubOne` on all of $\mathbb{R}$. -/
@[simp] theorem logTwoAddOne_expTwoSubOne (t : ℝ) :
    logTwoAddOne (expTwoSubOne t) = t := by
  rw [logTwoAddOne_def, expTwoSubOne_def, sub_add_cancel]
  exact Real.logb_rpow (by norm_num) (by norm_num)

/-- `expTwoSubOne` is a left inverse to `logTwoAddOne` whenever `t > -1`. -/
@[simp] theorem expTwoSubOne_logTwoAddOne {t : ℝ} (ht : -1 < t) :
    expTwoSubOne (logTwoAddOne t) = t := by
  rw [expTwoSubOne_def, logTwoAddOne_def, Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
  ring

/-- `logTwoAddOne` maps `[0, 1]` into `[0, 1]`. -/
lemma logTwoAddOne_mem_unitInterval {t : ℝ} (ht : t ∈ I) :
    logTwoAddOne t ∈ I := by
  refine ⟨?_, ?_⟩
  · rw [logTwoAddOne_def]
    exact Real.logb_nonneg (by norm_num) (by linarith [ht.1])
  · rw [logTwoAddOne_def, Real.logb_le_iff_le_rpow (by norm_num) (by linarith [ht.1])]
    norm_num
    linarith [ht.2]

/-- Integer-indexed nested-brace membership iteration $u_k(t)$ (eqs. (16)–(17), Rule 6):
- $u_0(t) = t$;
- $u_{k+1}(t) = 2^{u_k(t)} - 1$ for $k \ge 0$ (and in fact all $k \in \mathbb{Z}$);
- $u_{k-1}(t) = \log_2(u_k(t) + 1)$ for $k \le 0$ (and in fact all $k \in \mathbb{Z}$). -/
noncomputable def nestedBraceMem : ℤ → ℝ → ℝ
  | (n : ℕ), t => expTwoSubOne^[n] t
  | Int.negSucc n, t => logTwoAddOne^[n + 1] t

/-- At $k = 0$, $u_0(t) = t$. -/
@[simp] lemma nestedBraceMem_zero (t : ℝ) : nestedBraceMem 0 t = t := rfl

/-- At $k = 1$, $u_1(t) = 2^t - 1$. -/
@[simp] lemma nestedBraceMem_one (t : ℝ) : nestedBraceMem 1 t = expTwoSubOne t := rfl

/-- At $k = -1$, $u_{-1}(t) = \log_2(t + 1)$. -/
@[simp] lemma nestedBraceMem_neg_one (t : ℝ) : nestedBraceMem (-1) t = logTwoAddOne t := rfl

/-- For nonnegative $n : \mathbb{N}$, `nestedBraceMem n t = expTwoSubOne^[n] t`. -/
lemma nestedBraceMem_natCast (n : ℕ) (t : ℝ) :
    nestedBraceMem (n : ℤ) t = expTwoSubOne^[n] t := rfl

/-- For `Int.negSucc n`, `nestedBraceMem (Int.negSucc n) t = logTwoAddOne^[n + 1] t`. -/
lemma nestedBraceMem_negSucc (n : ℕ) (t : ℝ) :
    nestedBraceMem (Int.negSucc n) t = logTwoAddOne^[n + 1] t := rfl

/-- A binary sequence $\mathbf{a} = (a_{m^*}, a_{m^*+1}, \dots)$ with $m^* \le 0$,
$a_{m^*} = 1$, $a_0 = 1$, and $a_k \in \{0, 1\}$ for all $k \ge m^*$ (eq. (13)). -/
@[ext]
structure BinarySeq where
  /-- Starting index $m^* \le 0$ of the sequence. -/
  mStar : ℤ
  /-- Proof that $m^* \le 0$. -/
  mStar_le_zero : mStar ≤ 0
  /-- Indicator coefficient $a_k \in \{\mathrm{false}, \mathrm{true}\}$ for $k \in \mathbb{Z}$. -/
  coeff : ℤ → Bool
  /-- The leading coefficient at $m^*$ is $1$: $a_{m^*} = 1$. -/
  coeff_mStar : coeff mStar = true
  /-- The anchor coefficient at $0$ is $1$: $a_0 = 1$. -/
  coeff_zero : coeff 0 = true
  /-- All entries strictly before $m^*$ vanish: $a_k = 0$ for $k < m^*$. -/
  coeff_of_lt : ∀ {k : ℤ}, k < mStar → coeff k = false

/-- The canonical trivial binary sequence $\mathbf{a} = (|)$ having $m^* = 0$ and $a_0 = 1$ as its
sole nonzero entry. -/
def BinarySeq.trivial : BinarySeq where
  mStar := 0
  mStar_le_zero := le_rfl
  coeff k := decide (k = 0)
  coeff_mStar := rfl
  coeff_zero := rfl
  coeff_of_lt hk := by simp [ne_of_lt hk]

/-- A binary sequence is finite if only finitely many indices have `coeff k = true`. -/
def BinarySeq.IsFinite (a : BinarySeq) : Prop :=
  Set.Finite {k : ℤ | a.coeff k = true}

/-- Definitional unfolding of `BinarySeq.IsFinite`. -/
lemma BinarySeq.isFinite_iff (a : BinarySeq) :
    a.IsFinite ↔ Set.Finite {k : ℤ | a.coeff k = true} := Iff.rfl

/-- `BinarySeq.trivial` is finite. -/
theorem BinarySeq.isFinite_trivial : BinarySeq.trivial.IsFinite := by
  rw [BinarySeq.isFinite_iff]
  have hsub : {k : ℤ | BinarySeq.trivial.coeff k = true} ⊆ ({0} : Set ℤ) := by
    intro k hk
    simp only [Set.mem_ofPred_eq, BinarySeq.trivial, decide_eq_true_eq] at hk
    exact hk
  exact (Set.finite_singleton 0).subset hsub

/-- The scalar-cardinality series $G_{\mathbf{a}}(t) = \sum_{k=m^*}^\infty a_k u_k(t)$
associated to a binary sequence $\mathbf{a}$ and $t \in \mathbb{R}$ (eq. (18)). -/
noncomputable def cardSeries (a : BinarySeq) (t : ℝ) : ℝ :=
  ∑' k : ℤ, if a.coeff k then nestedBraceMem k t else 0

/-- Definitional unfolding of `cardSeries`. -/
lemma cardSeries_def (a : BinarySeq) (t : ℝ) :
    cardSeries a t = ∑' k : ℤ, if a.coeff k then nestedBraceMem k t else 0 := rfl

/-- For the trivial binary sequence $\mathbf{a} = (|)$, $G_{(|)}(t) = t$ for all $t \in \mathbb{R}$.
-/
@[simp] theorem cardSeries_trivial (t : ℝ) :
    cardSeries BinarySeq.trivial t = t := by
  rw [cardSeries_def, tsum_eq_single (0 : ℤ)]
  · simp [BinarySeq.trivial]
  · intro k hk
    simp [BinarySeq.trivial, hk]

end NestedBracesAndBinarySeq

end Papers.arxiv_2404_11629
