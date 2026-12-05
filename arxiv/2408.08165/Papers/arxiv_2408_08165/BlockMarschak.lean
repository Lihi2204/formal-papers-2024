module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hans Colonius,
"A technical note on finite best-worst random utility model representations",
arXiv:2408.08165 (v2), https://arxiv.org/abs/2408.08165. Original paper copyright (c) 2024
Hans Colonius, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See Papers/arxiv-2408.08165/README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Interval.Set.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Best-Worst Choice Probabilities and Block–Marschak Polynomials

Formalization (under standard Lean axioms) of Section 1 and Subsection 1.1 of Hans Colonius,
*A technical note on finite best-worst random utility model representations* (`arXiv:2408.08165v2`,
https://arxiv.org/abs/2408.08165).

Given a finite base set of alternatives $A$, a best-worst choice probability assignment specifies,
for every offered subset $B \subseteq A$ with $|B| \ge 2$ and every pair of distinct alternatives
$a, b \in B$, the probability $BW_B(a, b) \in [0, 1]$ that $a$ is chosen as best and $b$ as worst
in $B$, normalized over all ordered distinct pairs in $B$. The associated best-worst Block–Marschak
polynomials $K_{ab, B}$ are alternating linear combinations of best-worst choice probabilities on
complements $A \setminus C$ ($C \subseteq B$), from which the choice probabilities $BW_{A \setminus
B}(a, b)$ are uniquely recovered via Boolean-lattice Möbius inversion over the power set of $B$.

We also construct concrete best-worst choice probability models: the uniform model on any finite
type, a four-alternative model exhibiting a strictly negative Block–Marschak value, and a
four-alternative benchmark model (after Doignon, 2023) whose Block–Marschak polynomials are
strictly positive at all valid arguments while assigning $BW_{\{0, 1\}}(0, 1) = 2 / 3$ and
$BW_{\{0, 1, c\}}(x, y) = 1 / 6$ on $3$-element supersets.

## Main declarations

- **Subset cardinality families**:
  - `Papers.arxiv_2408_08165.nonemptySubsets`, `Papers.arxiv_2408_08165.nonemptySubsets_def`,
    `Papers.arxiv_2408_08165.mem_nonemptySubsets`: family $\Phi(A)$ of nonempty subsets of $A$.
  - `Papers.arxiv_2408_08165.subsetsGe`, `Papers.arxiv_2408_08165.subsetsGe_def`,
    `mem_subsetsGe`: family $\mathscr{P}(A, \ge c)$ of subsets of size $\ge c$.
  - `Papers.arxiv_2408_08165.subsetsLe`, `Papers.arxiv_2408_08165.subsetsLe_def`,
    `mem_subsetsLe`: family $\mathscr{P}(A, \le c)$ of subsets of size $\le c$.
- **Best-worst choice probabilities**:
  - `BestWorstChoiceProb`: bundled best-worst choice probability assignment on a
    finite type `A`, equipped with `CoeFun`, `@[ext]`, `coe_mk`, `ext_iff`, `nonneg`,
    `sum_offDiag_eq_one`, `le_one`, `mem_Icc`, and binary pair normalization
    `apply_pair_add_swap_eq_one`.
- **Best-worst Block–Marschak polynomials and Möbius inversion**:
  - `Papers.arxiv_2408_08165.BestWorstChoiceProb.blockMarschak`,
    `Papers.arxiv_2408_08165.BestWorstChoiceProb.blockMarschak_def`,
    `Papers.arxiv_2408_08165.BestWorstChoiceProb.blockMarschak_eq_sum_powerset`: Definition 2
    ($K_{ab, B}$) in cardinality-graded and single-sum Boolean Möbius forms.
  - `Papers.arxiv_2408_08165.BestWorstChoiceProb.blockMarschak_empty`,
    `Papers.arxiv_2408_08165.BestWorstChoiceProb.blockMarschak_singleton`,
    `Papers.arxiv_2408_08165.BestWorstChoiceProb.blockMarschak_singleton_eq_sub`,
    `Papers.arxiv_2408_08165.BestWorstChoiceProb.blockMarschak_pair`,
    `Papers.arxiv_2408_08165.BestWorstChoiceProb.blockMarschak_pair_eq_sub`,
    `Papers.arxiv_2408_08165.BestWorstChoiceProb.blockMarschak_triple`,
    `Papers.arxiv_2408_08165.BestWorstChoiceProb.blockMarschak_triple_eq_sub`: explicit expanded and
    recursive formulas for $|B| \in \{0, 1, 2, 3\}$.
  - `Papers.arxiv_2408_08165.BestWorstChoiceProb.apply_sdiff_eq_sum_blockMarschak`,
    `Papers.arxiv_2408_08165.BestWorstChoiceProb.apply_eq_sum_blockMarschak_sdiff`,
    `Papers.arxiv_2408_08165.BestWorstChoiceProb.eq_blockMarschak_of_forall_sum_powerset_eq`: Möbius
    inversion recovery and uniqueness on `Finset.powerset`.
- **Concrete models on arbitrary finite types and `Fin 4`**:
  - `uniformBestWorstChoiceProb`: uniform best-worst choice probabilities on any
    finite type `A`.
  - `Papers.arxiv_2408_08165.negBMChoiceProb`,
    `blockMarschak_negBMChoiceProb_lt_zero`: valid `BestWorstChoiceProb (Fin 4)`
    with a strictly negative Block–Marschak polynomial $K_{01, \{2\}} = -5 / 6 < 0$.
  - `Papers.arxiv_2408_08165.strictPosBMChoiceProb`,
    `Papers.arxiv_2408_08165.strictPosBMChoiceProb_zero_one`,
    `Papers.arxiv_2408_08165.strictPosBMChoiceProb_triple`,
    `blockMarschak_strictPosBMChoiceProb_pos`: valid `BestWorstChoiceProb (Fin 4)`
    with strictly positive Block–Marschak polynomials on all valid subsets $B$ and distinct
    $a, b \in A \setminus B$.

## Source correspondence

Anchored to the compiled source of `arXiv:2408.08165v2` (Section 1 & Subsection 1.1, lines
142–315 of `Colonius_Technical_Note_on_BestWorstRUM_Rev_10-09-2024.tex`):

- Section 1 subset families ($\Phi(A)$, $\mathscr{P}(A, \ge c)$, $\mathscr{P}(A, \le c)$):
  `Papers.arxiv_2408_08165.nonemptySubsets`, `Papers.arxiv_2408_08165.subsetsGe`,
  `Papers.arxiv_2408_08165.subsetsLe`.
- Section 1, Definition 1 (best-worst choice probabilities):
  `Papers.arxiv_2408_08165.BestWorstChoiceProb`.
- Subsection 1.1, Definition 2:
  `Papers.arxiv_2408_08165.BestWorstChoiceProb.blockMarschak`,
  `Papers.arxiv_2408_08165.BestWorstChoiceProb.blockMarschak_empty`,
  `Papers.arxiv_2408_08165.BestWorstChoiceProb.blockMarschak_singleton`,
  `Papers.arxiv_2408_08165.BestWorstChoiceProb.blockMarschak_singleton_eq_sub`,
  `Papers.arxiv_2408_08165.BestWorstChoiceProb.blockMarschak_pair`,
  `Papers.arxiv_2408_08165.BestWorstChoiceProb.blockMarschak_pair_eq_sub`,
  `Papers.arxiv_2408_08165.BestWorstChoiceProb.blockMarschak_triple`,
  `Papers.arxiv_2408_08165.BestWorstChoiceProb.blockMarschak_triple_eq_sub`.
- Subsection 1.1, Theorem 3:
  `Papers.arxiv_2408_08165.BestWorstChoiceProb.apply_sdiff_eq_sum_blockMarschak`,
  `Papers.arxiv_2408_08165.BestWorstChoiceProb.apply_eq_sum_blockMarschak_sdiff`,
  `Papers.arxiv_2408_08165.BestWorstChoiceProb.eq_blockMarschak_of_forall_sum_powerset_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2408_08165

/-! ### Subset cardinality families -/

section SubsetFamilies

variable (A : Type*) [Fintype A]

/-- The finset $\Phi(A)$ of all nonempty subsets of a finite type `A`. -/
def nonemptySubsets : Finset (Finset A) :=
  Finset.univ.powerset.filter Finset.Nonempty

/-- Unfolding identity for `nonemptySubsets`. -/
theorem nonemptySubsets_def :
    nonemptySubsets A = Finset.univ.powerset.filter Finset.Nonempty :=
  rfl

/-- The finset $\mathscr{P}(A, \ge c)$ of all subsets of `A` of cardinality at least `c`. -/
def subsetsGe (c : ℕ) : Finset (Finset A) :=
  Finset.univ.powerset.filter (fun B ↦ c ≤ B.card)

/-- Unfolding identity for `subsetsGe`. -/
theorem subsetsGe_def (c : ℕ) :
    subsetsGe A c = Finset.univ.powerset.filter (fun B ↦ c ≤ B.card) :=
  rfl

/-- The finset $\mathscr{P}(A, \le c)$ of all subsets of `A` of cardinality at most `c`. -/
def subsetsLe (c : ℕ) : Finset (Finset A) :=
  Finset.univ.powerset.filter (fun B ↦ B.card ≤ c)

/-- Unfolding identity for `subsetsLe`. -/
theorem subsetsLe_def (c : ℕ) :
    subsetsLe A c = Finset.univ.powerset.filter (fun B ↦ B.card ≤ c) :=
  rfl

end SubsetFamilies

section SubsetFamiliesMem

variable {A : Type*} [Fintype A] {c : ℕ} {B : Finset A}

/-- A subset `B` belongs to `nonemptySubsets A` if and only if `B` is nonempty. -/
@[simp, grind =]
theorem mem_nonemptySubsets : B ∈ nonemptySubsets A ↔ B.Nonempty := by
  simp [nonemptySubsets]

/-- A subset `B` belongs to `subsetsGe A c` if and only if `c ≤ B.card`. -/
@[simp, grind =]
theorem mem_subsetsGe : B ∈ subsetsGe A c ↔ c ≤ B.card := by
  simp [subsetsGe]

/-- A subset `B` belongs to `subsetsLe A c` if and only if `B.card ≤ c`. -/
@[simp, grind =]
theorem mem_subsetsLe : B ∈ subsetsLe A c ↔ B.card ≤ c := by
  simp [subsetsLe]

end SubsetFamiliesMem

/-! ### Finite best-worst choice probability assignments -/

/-- A best-worst choice probability assignment on a finite set of alternatives `A`, assigning to
each subset `B : Finset A` with `2 ≤ B.card` and distinct alternatives `a, b ∈ B` a nonnegative
real probability `bw B a b` that `a` is chosen as best and `b` as worst in `B`, normalized so that
the sum over all ordered distinct pairs `(a, b) ∈ B.offDiag` equals `1`. -/
structure BestWorstChoiceProb (A : Type*) [Fintype A] where
  /-- Underlying choice-probability function `B ↦ a ↦ b ↦ BW_B(a, b)`. -/
  toFun : Finset A → A → A → ℝ
  /-- Nonnegativity of `toFun B a b` for distinct `a, b ∈ B` when `2 ≤ B.card`. -/
  nonneg' : ∀ ⦃B : Finset A⦄, 2 ≤ B.card →
    ∀ ⦃a : A⦄, a ∈ B → ∀ ⦃b : A⦄, b ∈ B → a ≠ b → 0 ≤ toFun B a b
  /-- Normalization of `toFun B` over all ordered distinct pairs in `B.offDiag` when
  `2 ≤ B.card`. -/
  sum_offDiag_eq_one' : ∀ ⦃B : Finset A⦄, 2 ≤ B.card →
    ∑ x ∈ B.offDiag, toFun B x.1 x.2 = 1

namespace BestWorstChoiceProb

section Basic

variable {A : Type*} [Fintype A]

/-- Coercion function projecting `BestWorstChoiceProb A` to `Finset A → A → A → ℝ`. -/
@[coe]
def coeFn (bw : BestWorstChoiceProb A) : Finset A → A → A → ℝ :=
  bw.toFun

/-- Function coercion from `BestWorstChoiceProb A` to `Finset A → A → A → ℝ`. -/
instance instCoeFun : CoeFun (BestWorstChoiceProb A) (fun _ ↦ Finset A → A → A → ℝ) :=
  ⟨BestWorstChoiceProb.coeFn⟩

/-- Normalizes `bw.toFun` to the coerced function `⇑bw`. -/
@[simp, grind =]
theorem toFun_eq_coe (bw : BestWorstChoiceProb A) : bw.toFun = ⇑bw :=
  rfl

/-- Coercion of `BestWorstChoiceProb.mk` recovers the underlying function. -/
@[simp, grind =]
theorem coe_mk (f : Finset A → A → A → ℝ)
    (h_nonneg : ∀ ⦃B : Finset A⦄, 2 ≤ B.card →
      ∀ ⦃a : A⦄, a ∈ B → ∀ ⦃b : A⦄, b ∈ B → a ≠ b → 0 ≤ f B a b)
    (h_sum : ∀ ⦃B : Finset A⦄, 2 ≤ B.card → ∑ x ∈ B.offDiag, f B x.1 x.2 = 1) :
    ⇑(BestWorstChoiceProb.mk f h_nonneg h_sum) = f :=
  rfl

/-- Two best-worst choice probability assignments are equal if and only if they agree at every
subset and pair of alternatives (also generating `BestWorstChoiceProb.ext_iff`). -/
@[ext]
theorem ext {bw₁ bw₂ : BestWorstChoiceProb A}
    (h : ∀ B a b, bw₁ B a b = bw₂ B a b) : bw₁ = bw₂ := by
  cases bw₁
  cases bw₂
  congr
  funext B a b
  exact h B a b

/-- Every best-worst choice probability on distinct elements of a subset of size at least `2` is
nonnegative. -/
theorem nonneg (bw : BestWorstChoiceProb A) {B : Finset A} (hB : 2 ≤ B.card)
    {a b : A} (ha : a ∈ B) (hb : b ∈ B) (hab : a ≠ b) :
    0 ≤ bw B a b :=
  bw.nonneg' hB ha hb hab

/-- The best-worst choice probabilities over all ordered distinct pairs in a subset of size at
least `2` sum to `1`. -/
theorem sum_offDiag_eq_one (bw : BestWorstChoiceProb A) {B : Finset A} (hB : 2 ≤ B.card) :
    ∑ x ∈ B.offDiag, bw B x.1 x.2 = 1 :=
  bw.sum_offDiag_eq_one' hB

/-- Every best-worst choice probability on distinct elements of a subset of size at least `2` is at
most `1`. -/
theorem le_one (bw : BestWorstChoiceProb A) {B : Finset A} (hB : 2 ≤ B.card)
    {a b : A} (ha : a ∈ B) (hb : b ∈ B) (hab : a ≠ b) :
    bw B a b ≤ 1 := by
  have hmem : (a, b) ∈ B.offDiag := Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩
  calc
    bw B a b ≤ ∑ x ∈ B.offDiag, bw B x.1 x.2 :=
      Finset.single_le_sum
        (fun x hx ↦ bw.nonneg hB (Finset.mem_offDiag.mp hx).1
          (Finset.mem_offDiag.mp hx).2.1 (Finset.mem_offDiag.mp hx).2.2)
        hmem
    _ = 1 := bw.sum_offDiag_eq_one hB

/-- Every best-worst choice probability on distinct elements of a subset of size at least `2` lies
in the unit interval `[0, 1]`. -/
theorem mem_Icc (bw : BestWorstChoiceProb A) {B : Finset A} (hB : 2 ≤ B.card)
    {a b : A} (ha : a ∈ B) (hb : b ∈ B) (hab : a ≠ b) :
    bw B a b ∈ Set.Icc 0 1 :=
  ⟨bw.nonneg hB ha hb hab, bw.le_one hB ha hb hab⟩

/-- On any binary offered set `{a, b}` with `a ≠ b`, the two best-worst choice probabilities
`bw {a, b} a b` and `bw {a, b} b a` sum to `1`. -/
theorem apply_pair_add_swap_eq_one [DecidableEq A] (bw : BestWorstChoiceProb A)
    {a b : A} (hab : a ≠ b) :
    bw {a, b} a b + bw {a, b} b a = 1 := by
  have hcard : 2 ≤ ({a, b} : Finset A).card := by
    rw [Finset.card_pair hab]
  have hoff : ({a, b} : Finset A).offDiag = {(a, b), (b, a)} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl | rfl, rfl | rfl, hne⟩
      · exact absurd rfl hne
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hne
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨Or.inl rfl, Or.inr rfl, hab⟩
      · exact ⟨Or.inr rfl, Or.inl rfl, hab.symm⟩
  have hpair_ne : (a, b) ≠ (b, a) := fun h ↦ hab (Prod.mk.inj h).1
  have hsum := bw.sum_offDiag_eq_one hcard
  rwa [hoff, Finset.sum_pair hpair_ne] at hsum

end Basic

/-! ### Best-worst Block–Marschak polynomials and Möbius inversion -/

section MoebiusHelpers

variable {A : Type*}

private lemma sum_powerset_neg_one_pow_card (s : Finset A) :
    ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card = if s.card = 0 then 1 else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx _ih =>
    have hne : (insert x s).card ≠ 0 :=
      Finset.card_ne_zero.mpr (Finset.insert_nonempty x s)
    rw [ite_eq_right hne, Finset.sum_powerset_insert hx]
    have hneg :
        (∑ t ∈ s.powerset, (-1 : ℝ) ^ (insert x t).card) =
          -(∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hxt : x ∉ t := fun hxt ↦ hx (Finset.mem_powerset.mp ht hxt)
      rw [Finset.card_insert_of_notMem hxt]
      ring
    rw [hneg, add_neg_cancel]

private lemma moebius_sum_powerset (g : Finset A → ℝ) (B : Finset A) :
    (∑ C ∈ B.powerset, ∑ D ∈ C.powerset, (-1 : ℝ) ^ (C.card - D.card) * g D) = g B := by
  classical
  rw [Finset.sum_sigma' B.powerset (fun C ↦ C.powerset)]
  have hbij :
      (∑ p ∈ B.powerset.sigma (fun D ↦ (B \ D).powerset), (-1 : ℝ) ^ p.2.card * g p.1) =
        ∑ q ∈ B.powerset.sigma (fun C ↦ C.powerset), (-1 : ℝ) ^ (q.1.card - q.2.card) * g q.2 := by
    refine Finset.sum_bij (fun p _ ↦ ⟨p.1 ∪ p.2, p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨D, E⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powerset] at hp ⊢
      exact ⟨Finset.union_subset hp.1 (hp.2.trans Finset.sdiff_subset), Finset.subset_union_left⟩
    · rintro ⟨D₁, E₁⟩ hp₁ ⟨D₂, E₂⟩ hp₂ heq
      simp only [Sigma.mk.injEq] at heq
      rcases heq with ⟨hun, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_powerset] at hp₁ hp₂
      have hdisj₁ : Disjoint D₁ E₁ :=
        Finset.disjoint_of_subset_right hp₁.2 disjoint_sdiff_self_right
      have hdisj₂ : Disjoint D₁ E₂ :=
        Finset.disjoint_of_subset_right hp₂.2 disjoint_sdiff_self_right
      have hE : E₁ = E₂ := by
        have hs := congrArg (· \ D₁) hun
        rwa [Finset.union_sdiff_cancel_left hdisj₁, Finset.union_sdiff_cancel_left hdisj₂] at hs
      subst hE
      rfl
    · rintro ⟨C, D⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_powerset] at hq
      refine ⟨⟨D, C \ D⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_powerset]
        exact ⟨hq.2.trans hq.1, Finset.sdiff_subset_sdiff hq.1 (Finset.Subset.refl D)⟩
      · simp [Finset.union_sdiff_of_subset hq.2]
    · rintro ⟨D, E⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powerset] at hp
      have hdisj : Disjoint D E :=
        Finset.disjoint_of_subset_right hp.2 disjoint_sdiff_self_right
      rw [Finset.card_union_of_disjoint hdisj, Nat.add_sub_cancel_left]
  rw [← hbij, Finset.sum_sigma B.powerset (fun D ↦ (B \ D).powerset)]
  have hinner :
      (∑ D ∈ B.powerset, ∑ E ∈ (B \ D).powerset, (-1 : ℝ) ^ E.card * g D) =
        ∑ D ∈ B.powerset, (if (B \ D).card = 0 then 1 else 0) * g D := by
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    rw [← Finset.sum_mul, sum_powerset_neg_one_pow_card]
  rw [hinner, Finset.sum_eq_single B]
  · simp
  · intro D hD hne
    have hsub : D ⊆ B := Finset.mem_powerset.mp hD
    have hsdiff_ne : B \ D ≠ ∅ := by
      intro hemp
      exact hne (Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp hemp))
    simp [hsdiff_ne]
  · intro hB
    exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl B)) hB

private lemma moebius_inv_sum_powerset {f g : Finset A → ℝ} {U : Finset A}
    (hg : ∀ B ∈ U.powerset, ∑ C ∈ B.powerset, f C = g B) {B : Finset A}
    (hBU : B ∈ U.powerset) :
    (∑ D ∈ B.powerset, (-1 : ℝ) ^ (B.card - D.card) * g D) = f B := by
  classical
  have hsubU : B ⊆ U := Finset.mem_powerset.mp hBU
  have hstep :
      (∑ D ∈ B.powerset, (-1 : ℝ) ^ (B.card - D.card) * g D) =
        ∑ D ∈ B.powerset, ∑ C ∈ D.powerset, (-1 : ℝ) ^ (B.card - D.card) * f C := by
    refine Finset.sum_congr rfl fun D hD ↦ ?_
    have hDU : D ∈ U.powerset := Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hD).trans hsubU)
    rw [← hg D hDU, Finset.mul_sum]
  rw [hstep, Finset.sum_sigma' B.powerset (fun D ↦ D.powerset)]
  have hbij :
      (∑ p ∈ B.powerset.sigma (fun C ↦ (B \ C).powerset), (-1 : ℝ) ^ p.2.card * f p.1) =
        ∑ q ∈ B.powerset.sigma (fun D ↦ D.powerset),
          (-1 : ℝ) ^ (B.card - q.1.card) * f q.2 := by
    refine Finset.sum_bij (fun p _ ↦ ⟨B \ p.2, p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨C, E⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powerset] at hp ⊢
      refine ⟨Finset.sdiff_subset, fun x hx ↦ Finset.mem_sdiff.mpr ⟨hp.1 hx, fun hxE ↦ ?_⟩⟩
      exact (Finset.mem_sdiff.mp (hp.2 hxE)).2 hx
    · rintro ⟨C₁, E₁⟩ hp₁ ⟨C₂, E₂⟩ hp₂ heq
      simp only [Sigma.mk.injEq] at heq
      rcases heq with ⟨hsdiff, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_powerset] at hp₁ hp₂
      have hE₁ : E₁ ⊆ B := hp₁.2.trans Finset.sdiff_subset
      have hE₂ : E₂ ⊆ B := hp₂.2.trans Finset.sdiff_subset
      have hE : E₁ = E₂ := by
        rw [← Finset.sdiff_sdiff_eq_self hE₁, hsdiff, Finset.sdiff_sdiff_eq_self hE₂]
      subst hE
      rfl
    · rintro ⟨D, C⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_powerset] at hq
      refine ⟨⟨C, B \ D⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_powerset]
        exact ⟨hq.2.trans hq.1, Finset.sdiff_subset_sdiff (Finset.Subset.refl B) hq.2⟩
      · simp [Finset.sdiff_sdiff_eq_self hq.1]
    · rintro ⟨C, E⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powerset] at hp
      have hEB : E ⊆ B := hp.2.trans Finset.sdiff_subset
      rw [Finset.card_sdiff_of_subset hEB, Nat.sub_sub_self (Finset.card_le_card hEB)]
  rw [← hbij, Finset.sum_sigma B.powerset (fun C ↦ (B \ C).powerset)]
  have hinner :
      (∑ C ∈ B.powerset, ∑ E ∈ (B \ C).powerset, (-1 : ℝ) ^ E.card * f C) =
        ∑ C ∈ B.powerset, (if (B \ C).card = 0 then 1 else 0) * f C := by
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [← Finset.sum_mul, sum_powerset_neg_one_pow_card]
  rw [hinner, Finset.sum_eq_single B]
  · simp
  · intro C hC hne
    have hsub : C ⊆ B := Finset.mem_powerset.mp hC
    have hsdiff_ne : B \ C ≠ ∅ := by
      intro hemp
      exact hne (Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp hemp))
    simp [hsdiff_ne]
  · intro hB
    exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl B)) hB

end MoebiusHelpers

section BlockMarschak

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The best-worst Block–Marschak polynomial $K_{ab, B}$ associated with `bw`, alternatives
`a, b : A`, and excluded subset `B : Finset A`, defined by
$$\sum_{i=0}^{|B|} (-1)^i \sum_{C \in \mathscr{P}(B, |B| - i)} BW_{A \setminus C}(a, b).$$ -/
def blockMarschak (bw : BestWorstChoiceProb A) (a b : A) (B : Finset A) : ℝ :=
  ∑ i ∈ Finset.range (B.card + 1),
    (-1 : ℝ) ^ i * ∑ C ∈ B.powersetCard (B.card - i), bw (Finset.univ \ C) a b

/-- Unfolding identity for `BestWorstChoiceProb.blockMarschak`. -/
theorem blockMarschak_def (bw : BestWorstChoiceProb A) (a b : A) (B : Finset A) :
    bw.blockMarschak a b B =
      ∑ i ∈ Finset.range (B.card + 1),
        (-1 : ℝ) ^ i * ∑ C ∈ B.powersetCard (B.card - i), bw (Finset.univ \ C) a b :=
  rfl

/-- Single-sum Boolean Möbius representation of the best-worst Block–Marschak polynomial over
`B.powerset`. -/
theorem blockMarschak_eq_sum_powerset (bw : BestWorstChoiceProb A) (a b : A) (B : Finset A) :
    bw.blockMarschak a b B =
      ∑ C ∈ B.powerset, (-1 : ℝ) ^ (B.card - C.card) * bw (Finset.univ \ C) a b := by
  rw [blockMarschak_def]
  have hrefl :=
    Finset.sum_range_reflect
      (fun j ↦ (-1 : ℝ) ^ (B.card - j) * ∑ C ∈ B.powersetCard j, bw (Finset.univ \ C) a b)
      (B.card + 1)
  simp only [Nat.add_sub_cancel] at hrefl
  have hcongr :
      (∑ i ∈ Finset.range (B.card + 1),
          (-1 : ℝ) ^ i * ∑ C ∈ B.powersetCard (B.card - i), bw (Finset.univ \ C) a b) =
        ∑ i ∈ Finset.range (B.card + 1),
          (-1 : ℝ) ^ (B.card - (B.card - i)) *
            ∑ C ∈ B.powersetCard (B.card - i), bw (Finset.univ \ C) a b := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ B.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.sub_sub_self hi_le]
  rw [hcongr, hrefl, Finset.sum_powerset]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun C hC ↦ ?_
  rw [(Finset.mem_powersetCard.mp hC).2]

/-- At the empty excluded set `∅`, the Block–Marschak polynomial equals `bw Finset.univ a b`. -/
@[simp, grind =]
theorem blockMarschak_empty (bw : BestWorstChoiceProb A) (a b : A) :
    bw.blockMarschak a b ∅ = bw Finset.univ a b := by
  simp [blockMarschak_eq_sum_powerset]

/-- Explicit formula for the Block–Marschak polynomial at a singleton `{c}`:
$K_{ab, \{c\}} = BW_{A \setminus \{c\}}(a, b) - BW_A(a, b)$. -/
theorem blockMarschak_singleton (bw : BestWorstChoiceProb A) (a b c : A) :
    bw.blockMarschak a b {c} = bw (Finset.univ \ {c}) a b - bw Finset.univ a b := by
  rw [blockMarschak_eq_sum_powerset]
  have hc : c ∉ (∅ : Finset A) := Finset.notMem_empty c
  have hrew : ({c} : Finset A) = insert c ∅ := rfl
  rw [hrew, Finset.sum_powerset_insert hc]
  simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, Finset.insert_empty,
    Finset.card_singleton, Nat.sub_zero, Nat.sub_self, pow_one, pow_zero, Finset.sdiff_empty]
  ring

/-- Recursive formula for the Block–Marschak polynomial at a singleton `{c}` in terms of `∅`:
$K_{ab, \{c\}} = BW_{A \setminus \{c\}}(a, b) - K_{ab, \emptyset}$. -/
theorem blockMarschak_singleton_eq_sub (bw : BestWorstChoiceProb A) (a b c : A) :
    bw.blockMarschak a b {c} = bw (Finset.univ \ {c}) a b - bw.blockMarschak a b ∅ := by
  rw [bw.blockMarschak_singleton a b c, bw.blockMarschak_empty a b]

/-- Explicit inclusion-exclusion formula for the Block–Marschak polynomial at a pair `{c, d}` of
distinct elements:
$K_{ab, \{c, d\}} = BW_{A \setminus \{c, d\}}(a, b)
  - (BW_{A \setminus \{c\}}(a, b) + BW_{A \setminus \{d\}}(a, b)) + BW_A(a, b)$. -/
theorem blockMarschak_pair (bw : BestWorstChoiceProb A) (a b : A) {c d : A} (hcd : c ≠ d) :
    bw.blockMarschak a b {c, d} =
      bw (Finset.univ \ {c, d}) a b -
        (bw (Finset.univ \ {c}) a b + bw (Finset.univ \ {d}) a b) +
        bw Finset.univ a b := by
  rw [blockMarschak_eq_sum_powerset]
  have hc : c ∉ ({d} : Finset A) := by simp [hcd]
  have hd : d ∉ (∅ : Finset A) := Finset.notMem_empty d
  have hcard : ({c, d} : Finset A).card = 2 := Finset.card_pair hcd
  rw [Finset.sum_powerset_insert hc]
  have hrew : ({d} : Finset A).powerset = (insert d (∅ : Finset A)).powerset := rfl
  rw [hrew, Finset.sum_powerset_insert hd, Finset.sum_powerset_insert hd]
  simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.insert_empty, hcard,
    Finset.card_empty, Finset.card_singleton, Finset.sdiff_empty]
  ring

/-- Recursive formula for the Block–Marschak polynomial at `{c, d}` (`c ≠ d`) in terms of proper
subsets:
$K_{ab, \{c, d\}} = BW_{A \setminus \{c, d\}}(a, b) - K_{ab, \{c\}} - K_{ab, \{d\}}
  - K_{ab, \emptyset}$. -/
theorem blockMarschak_pair_eq_sub (bw : BestWorstChoiceProb A) (a b : A) {c d : A}
    (hcd : c ≠ d) :
    bw.blockMarschak a b {c, d} =
      bw (Finset.univ \ {c, d}) a b - bw.blockMarschak a b {c} -
        bw.blockMarschak a b {d} - bw.blockMarschak a b ∅ := by
  rw [bw.blockMarschak_pair a b hcd, bw.blockMarschak_singleton a b c,
    bw.blockMarschak_singleton a b d, bw.blockMarschak_empty a b]
  ring

/-- Explicit inclusion-exclusion formula for the Block–Marschak polynomial at a triple `{c, d, e}`
of pairwise distinct elements. -/
theorem blockMarschak_triple (bw : BestWorstChoiceProb A) (a b : A) {c d e : A}
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    bw.blockMarschak a b {c, d, e} =
      bw (Finset.univ \ {c, d, e}) a b -
        (bw (Finset.univ \ {c, d}) a b + bw (Finset.univ \ {c, e}) a b +
          bw (Finset.univ \ {d, e}) a b) +
        (bw (Finset.univ \ {c}) a b + bw (Finset.univ \ {d}) a b +
          bw (Finset.univ \ {e}) a b) -
        bw Finset.univ a b := by
  rw [blockMarschak_eq_sum_powerset]
  have hc_de : c ∉ ({d, e} : Finset A) := by simp [hcd, hce]
  have hd_e : d ∉ ({e} : Finset A) := by simp [hde]
  have he_emp : e ∉ (∅ : Finset A) := Finset.notMem_empty e
  have hcard_de : ({d, e} : Finset A).card = 2 := Finset.card_pair hde
  have hcard_cd : ({c, d} : Finset A).card = 2 := Finset.card_pair hcd
  have hcard_ce : ({c, e} : Finset A).card = 2 := Finset.card_pair hce
  have hcard_cde : ({c, d, e} : Finset A).card = 3 := by
    rw [Finset.card_insert_of_notMem hc_de, hcard_de]
  rw [Finset.sum_powerset_insert hc_de, Finset.sum_powerset_insert hd_e,
    Finset.sum_powerset_insert hd_e]
  have hrew : ({e} : Finset A).powerset = (insert e (∅ : Finset A)).powerset := rfl
  rw [hrew, Finset.sum_powerset_insert he_emp, Finset.sum_powerset_insert he_emp,
    Finset.sum_powerset_insert he_emp, Finset.sum_powerset_insert he_emp]
  simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.insert_empty, hcard_cde,
    hcard_cd, hcard_ce, hcard_de, Finset.card_empty, Finset.card_singleton, Finset.sdiff_empty]
  ring

/-- Recursive formula for the Block–Marschak polynomial at `{c, d, e}` (pairwise distinct) in terms
of proper subsets. -/
theorem blockMarschak_triple_eq_sub (bw : BestWorstChoiceProb A) (a b : A) {c d e : A}
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    bw.blockMarschak a b {c, d, e} =
      bw (Finset.univ \ {c, d, e}) a b -
        bw.blockMarschak a b {c, d} - bw.blockMarschak a b {c, e} -
        bw.blockMarschak a b {d, e} - bw.blockMarschak a b {c} -
        bw.blockMarschak a b {d} - bw.blockMarschak a b {e} -
        bw.blockMarschak a b ∅ := by
  rw [bw.blockMarschak_triple a b hcd hce hde, bw.blockMarschak_pair a b hcd,
    bw.blockMarschak_pair a b hce, bw.blockMarschak_pair a b hde,
    bw.blockMarschak_singleton a b c, bw.blockMarschak_singleton a b d,
    bw.blockMarschak_singleton a b e, bw.blockMarschak_empty a b]
  ring

/-- Möbius inversion for best-worst Block–Marschak polynomials: for every subset `B : Finset A`
and alternatives `a, b : A`, $BW_{A \setminus B}(a, b) = \sum_{C \subseteq B} K_{ab, C}$. -/
theorem apply_sdiff_eq_sum_blockMarschak (bw : BestWorstChoiceProb A) (B : Finset A) (a b : A) :
    bw (Finset.univ \ B) a b = ∑ C ∈ B.powerset, bw.blockMarschak a b C := by
  simp_rw [bw.blockMarschak_eq_sum_powerset a b]
  exact (moebius_sum_powerset (fun D ↦ bw (Finset.univ \ D) a b) B).symm

/-- Complementary Möbius inversion formula recovering `bw D a b` on any subset `D : Finset A` as
the sum of Block–Marschak polynomials over all subsets of `Finset.univ \ D`. -/
theorem apply_eq_sum_blockMarschak_sdiff (bw : BestWorstChoiceProb A) (D : Finset A) (a b : A) :
    bw D a b = ∑ C ∈ (Finset.univ \ D).powerset, bw.blockMarschak a b C := by
  have h := bw.apply_sdiff_eq_sum_blockMarschak (Finset.univ \ D) a b
  rwa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ D)] at h

/-- Uniqueness of best-worst Block–Marschak polynomials under Boolean-lattice Möbius inversion on
`U.powerset`: any function `f : Finset A → ℝ` whose downward sums over `B.powerset` equal
`bw (Finset.univ \ B) a b` for all `B ∈ U.powerset` coincides with `bw.blockMarschak a b` on
`U.powerset`. -/
theorem eq_blockMarschak_of_forall_sum_powerset_eq (bw : BestWorstChoiceProb A) {a b : A}
    {U : Finset A} {f : Finset A → ℝ}
    (hf : ∀ B ∈ U.powerset, ∑ C ∈ B.powerset, f C = bw (Finset.univ \ B) a b)
    {B : Finset A} (hB : B ∈ U.powerset) :
    f B = bw.blockMarschak a b B := by
  rw [bw.blockMarschak_eq_sum_powerset a b B]
  exact (moebius_inv_sum_powerset hf hB).symm

end BlockMarschak

end BestWorstChoiceProb

/-! ### Concrete best-worst choice probability models and `Fin 4` benchmarks -/

/-- The uniform best-worst choice probability assignment on a finite type `A`, assigning equal
probability `1 / (B.card * (B.card - 1))` to every ordered pair of distinct elements in `B` (and
`0` off-domain). -/
noncomputable def uniformBestWorstChoiceProb (A : Type*) [Fintype A] [DecidableEq A] :
    BestWorstChoiceProb A where
  toFun B a b :=
    if a ∈ B ∧ b ∈ B ∧ a ≠ b then (1 : ℝ) / (B.card * (B.card - 1)) else 0
  nonneg' := by
    intro B hB a ha b hb hab
    rw [ite_eq_left ⟨ha, hb, hab⟩]
    have hB_real : (2 : ℝ) ≤ B.card := by exact_mod_cast hB
    have h1 : (0 : ℝ) < B.card := lt_of_lt_of_le (by norm_num) hB_real
    have h2 : (0 : ℝ) < B.card - 1 := sub_pos.mpr (lt_of_lt_of_le (by norm_num) hB_real)
    exact le_of_lt (div_pos zero_lt_one (mul_pos h1 h2))
  sum_offDiag_eq_one' := by
    intro B hB
    have hcongr :
        (∑ x ∈ B.offDiag,
            if x.1 ∈ B ∧ x.2 ∈ B ∧ x.1 ≠ x.2 then (1 : ℝ) / (B.card * (B.card - 1)) else 0) =
          ∑ _x ∈ B.offDiag, (1 : ℝ) / (B.card * (B.card - 1)) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      exact ite_eq_left (Finset.mem_offDiag.mp hx)
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, Finset.offDiag_card,
      Nat.cast_sub (Nat.le_mul_self B.card), Nat.cast_mul]
    have hB_real : (2 : ℝ) ≤ B.card := by exact_mod_cast hB
    have h1 : (0 : ℝ) < B.card := lt_of_lt_of_le (by norm_num) hB_real
    have h2 : (0 : ℝ) < B.card - 1 := sub_pos.mpr (lt_of_lt_of_le (by norm_num) hB_real)
    have hne : (B.card : ℝ) * (B.card - 1) ≠ 0 := ne_of_gt (mul_pos h1 h2)
    have hsub : (B.card : ℝ) * B.card - B.card = B.card * (B.card - 1) := by ring
    rw [hsub, mul_one_div_cancel hne]

/-- Unfolding identity for `uniformBestWorstChoiceProb` at `(B, a, b)`. -/
theorem uniformBestWorstChoiceProb_def (A : Type*) [Fintype A] [DecidableEq A]
    (B : Finset A) (a b : A) :
    uniformBestWorstChoiceProb A B a b =
      if a ∈ B ∧ b ∈ B ∧ a ≠ b then (1 : ℝ) / (B.card * (B.card - 1)) else 0 :=
  rfl

/-- Pointwise evaluation of `uniformBestWorstChoiceProb`. -/
@[simp, grind =]
theorem uniformBestWorstChoiceProb_apply {A : Type*} [Fintype A] [DecidableEq A]
    (B : Finset A) (a b : A) :
    uniformBestWorstChoiceProb A B a b =
      if a ∈ B ∧ b ∈ B ∧ a ≠ b then (1 : ℝ) / (B.card * (B.card - 1)) else 0 :=
  rfl

/-- A valid best-worst choice probability assignment on `Fin 4` that concentrates full mass on
`(0, 1)` on the grand set `Finset.univ` and coincides with `uniformBestWorstChoiceProb (Fin 4)` on
all proper subsets, exhibiting a strictly negative Block–Marschak polynomial. -/
noncomputable def negBMChoiceProb : BestWorstChoiceProb (Fin 4) where
  toFun B a b :=
    if B = Finset.univ then
      if a = 0 ∧ b = 1 then 1 else 0
    else
      uniformBestWorstChoiceProb (Fin 4) B a b
  nonneg' := by
    intro B hB a ha b hb hab
    by_cases hBu : B = Finset.univ
    · rw [ite_eq_left hBu]
      split_ifs <;> norm_num
    · rw [ite_eq_right hBu]
      exact (uniformBestWorstChoiceProb (Fin 4)).nonneg hB ha hb hab
  sum_offDiag_eq_one' := by
    intro B hB
    by_cases hBu : B = Finset.univ
    · subst hBu
      have hcongr :
          (∑ x ∈ (Finset.univ : Finset (Fin 4)).offDiag,
              if (Finset.univ : Finset (Fin 4)) = Finset.univ then
                if x.1 = 0 ∧ x.2 = 1 then (1 : ℝ) else 0
              else uniformBestWorstChoiceProb (Fin 4) Finset.univ x.1 x.2) =
            ∑ x ∈ (Finset.univ : Finset (Fin 4)).offDiag,
              if x.1 = 0 ∧ x.2 = 1 then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun _ _ ↦ by simp
      rw [hcongr, Finset.sum_eq_single ((0 : Fin 4), (1 : Fin 4))]
      · simp
      · rintro ⟨x, y⟩ _ hne
        have hnot : ¬ (x = 0 ∧ y = 1) := fun ⟨hx, hy⟩ ↦ hne (Prod.ext hx hy)
        exact ite_eq_right hnot
      · intro hmem
        exact absurd (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, by decide⟩)
          hmem
    · have hcongr :
          (∑ x ∈ B.offDiag,
              if B = Finset.univ then
                if x.1 = 0 ∧ x.2 = 1 then (1 : ℝ) else 0
              else uniformBestWorstChoiceProb (Fin 4) B x.1 x.2) =
            ∑ x ∈ B.offDiag, uniformBestWorstChoiceProb (Fin 4) B x.1 x.2 := by
        refine Finset.sum_congr rfl fun _ _ ↦ ite_eq_right hBu
      rw [hcongr]
      exact (uniformBestWorstChoiceProb (Fin 4)).sum_offDiag_eq_one hB

/-- Unfolding identity for `negBMChoiceProb`. -/
theorem negBMChoiceProb_def (B : Finset (Fin 4)) (a b : Fin 4) :
    negBMChoiceProb B a b =
      if B = Finset.univ then
        if a = 0 ∧ b = 1 then 1 else 0
      else
        uniformBestWorstChoiceProb (Fin 4) B a b :=
  rfl

/-- Pointwise evaluation of `negBMChoiceProb`. -/
@[simp, grind =]
theorem negBMChoiceProb_apply (B : Finset (Fin 4)) (a b : Fin 4) :
    negBMChoiceProb B a b =
      if B = Finset.univ then
        if a = 0 ∧ b = 1 then 1 else 0
      else
        uniformBestWorstChoiceProb (Fin 4) B a b :=
  rfl

/-- Explicit value $K_{01, \{2\}} = -5 / 6$ of the Block–Marschak polynomial of `negBMChoiceProb`
at `(0, 1)` and `{2}`. -/
theorem blockMarschak_negBMChoiceProb_eq :
    negBMChoiceProb.blockMarschak 0 1 {2} = -5 / 6 := by
  rw [BestWorstChoiceProb.blockMarschak_singleton]
  have hne_univ : (Finset.univ \ ({2} : Finset (Fin 4))) ≠ Finset.univ := by
    intro h
    have h2 : (2 : Fin 4) ∈ Finset.univ \ ({2} : Finset (Fin 4)) := h.symm ▸ Finset.mem_univ 2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_singleton_self 2)
  have hcard : (Finset.univ \ ({2} : Finset (Fin 4))).card = 3 := by decide
  have hmem :
      (0 : Fin 4) ∈ Finset.univ \ ({2} : Finset (Fin 4)) ∧
        (1 : Fin 4) ∈ Finset.univ \ ({2} : Finset (Fin 4)) ∧
        (0 : Fin 4) ≠ 1 := by
    decide
  simp only [negBMChoiceProb_apply, uniformBestWorstChoiceProb_apply, hne_univ, hmem, hcard,
    ↓reduceIte]
  norm_num

/-- The valid best-worst choice probability assignment `negBMChoiceProb` on `Fin 4` admits a
strictly negative Block–Marschak polynomial value $K_{01, \{2\}} < 0$. -/
theorem blockMarschak_negBMChoiceProb_lt_zero :
    negBMChoiceProb.blockMarschak 0 1 {2} < 0 := by
  rw [blockMarschak_negBMChoiceProb_eq]
  norm_num

/-- Four-alternative best-worst choice probability assignment on `Fin 4` assigning `1 / 12` on the
$4$-element set, `1 / 6` on all $3$-element subsets, `2 / 3` and `1 / 3` to `(0, 1)` and `(1, 0)`
on `{0, 1}`, and `1 / 2` on all other $2$-element subsets (with `0` off-domain). -/
noncomputable def strictPosBMChoiceProb : BestWorstChoiceProb (Fin 4) where
  toFun B a b :=
    if a ∈ B ∧ b ∈ B ∧ a ≠ b then
      if B.card = 4 then (1 : ℝ) / 12
      else if B.card = 3 then (1 : ℝ) / 6
      else if B = {0, 1} then
        if a = 0 ∧ b = 1 then (2 : ℝ) / 3 else (1 : ℝ) / 3
      else (1 : ℝ) / 2
    else 0
  nonneg' := by
    intro B _hB a ha b hb hab
    rw [ite_eq_left ⟨ha, hb, hab⟩]
    split_ifs <;> norm_num
  sum_offDiag_eq_one' := by
    intro B hB
    have hle : B.card ≤ 4 := by
      simpa using Finset.card_le_univ B
    have hcases : B.card = 4 ∨ B.card = 3 ∨ B.card = 2 := by omega
    rcases hcases with h4 | h3 | h2
    · have hcongr :
          (∑ x ∈ B.offDiag,
              if x.1 ∈ B ∧ x.2 ∈ B ∧ x.1 ≠ x.2 then
                if B.card = 4 then (1 : ℝ) / 12
                else if B.card = 3 then (1 : ℝ) / 6
                else if B = {0, 1} then
                  if x.1 = 0 ∧ x.2 = 1 then (2 : ℝ) / 3 else (1 : ℝ) / 3
                else (1 : ℝ) / 2
              else 0) =
            ∑ _x ∈ B.offDiag, (1 : ℝ) / 12 := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hmem := Finset.mem_offDiag.mp hx
        simp [hmem, h4]
      rw [hcongr, Finset.sum_const, Finset.offDiag_card, h4]
      norm_num
    · have hcongr :
          (∑ x ∈ B.offDiag,
              if x.1 ∈ B ∧ x.2 ∈ B ∧ x.1 ≠ x.2 then
                if B.card = 4 then (1 : ℝ) / 12
                else if B.card = 3 then (1 : ℝ) / 6
                else if B = {0, 1} then
                  if x.1 = 0 ∧ x.2 = 1 then (2 : ℝ) / 3 else (1 : ℝ) / 3
                else (1 : ℝ) / 2
              else 0) =
            ∑ _x ∈ B.offDiag, (1 : ℝ) / 6 := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hmem := Finset.mem_offDiag.mp hx
        simp [hmem, h3]
      rw [hcongr, Finset.sum_const, Finset.offDiag_card, h3]
      norm_num
    · by_cases hB01 : B = {0, 1}
      · subst hB01
        have hoff :
            ({0, 1} : Finset (Fin 4)).offDiag = {((0 : Fin 4), (1 : Fin 4)), (1, 0)} := by
          decide
        have hpair_ne : ((0 : Fin 4), (1 : Fin 4)) ≠ (1, 0) := by decide
        have hm01 :
            (0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) ∧
              (1 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) ∧
              (0 : Fin 4) ≠ 1 := by
          decide
        have hm10 :
            (1 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) ∧
              (0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) ∧
              (1 : Fin 4) ≠ 0 := by
          decide
        rw [hoff, Finset.sum_pair hpair_ne]
        simp only [hm01, hm10, h2, ↓reduceIte]
        norm_num
      · have hcongr :
            (∑ x ∈ B.offDiag,
                if x.1 ∈ B ∧ x.2 ∈ B ∧ x.1 ≠ x.2 then
                  if B.card = 4 then (1 : ℝ) / 12
                  else if B.card = 3 then (1 : ℝ) / 6
                  else if B = {0, 1} then
                    if x.1 = 0 ∧ x.2 = 1 then (2 : ℝ) / 3 else (1 : ℝ) / 3
                  else (1 : ℝ) / 2
                else 0) =
              ∑ _x ∈ B.offDiag, (1 : ℝ) / 2 := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hmem := Finset.mem_offDiag.mp hx
          simp [hmem, h2, hB01]
        rw [hcongr, Finset.sum_const, Finset.offDiag_card, h2]
        norm_num

/-- Unfolding identity for `strictPosBMChoiceProb`. -/
theorem strictPosBMChoiceProb_def (B : Finset (Fin 4)) (a b : Fin 4) :
    strictPosBMChoiceProb B a b =
      if a ∈ B ∧ b ∈ B ∧ a ≠ b then
        if B.card = 4 then (1 : ℝ) / 12
        else if B.card = 3 then (1 : ℝ) / 6
        else if B = {0, 1} then
          if a = 0 ∧ b = 1 then (2 : ℝ) / 3 else (1 : ℝ) / 3
        else (1 : ℝ) / 2
      else 0 :=
  rfl

/-- Pointwise evaluation of `strictPosBMChoiceProb`. -/
@[simp, grind =]
theorem strictPosBMChoiceProb_apply (B : Finset (Fin 4)) (a b : Fin 4) :
    strictPosBMChoiceProb B a b =
      if a ∈ B ∧ b ∈ B ∧ a ≠ b then
        if B.card = 4 then (1 : ℝ) / 12
        else if B.card = 3 then (1 : ℝ) / 6
        else if B = {0, 1} then
          if a = 0 ∧ b = 1 then (2 : ℝ) / 3 else (1 : ℝ) / 3
        else (1 : ℝ) / 2
      else 0 :=
  rfl

/-- On the binary subset `{0, 1}`, `strictPosBMChoiceProb` assigns probability `2 / 3` to the pair
`(0, 1)`. -/
theorem strictPosBMChoiceProb_zero_one :
    strictPosBMChoiceProb {0, 1} 0 1 = 2 / 3 := by
  have hmem :
      (0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) ∧
        (1 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) ∧
        (0 : Fin 4) ≠ 1 := by
    decide
  have hcard : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
  simp only [strictPosBMChoiceProb_apply, hmem, hcard, ↓reduceIte]
  norm_num

/-- On every $3$-element subset `{0, 1, c}` (`c ≠ 0`, `c ≠ 1`) of `Fin 4`, `strictPosBMChoiceProb`
assigns probability `1 / 6` to every ordered pair of distinct elements. -/
theorem strictPosBMChoiceProb_triple {c : Fin 4} (hc0 : c ≠ 0) (hc1 : c ≠ 1)
    {x : Fin 4} (hx : x ∈ ({0, 1, c} : Finset (Fin 4)))
    {y : Fin 4} (hy : y ∈ ({0, 1, c} : Finset (Fin 4))) (hxy : x ≠ y) :
    strictPosBMChoiceProb {0, 1, c} x y = 1 / 6 := by
  have h0 : (0 : Fin 4) ∉ ({1, c} : Finset (Fin 4)) := by
    simp [hc0.symm]
  have h1 : (1 : Fin 4) ∉ ({c} : Finset (Fin 4)) := by
    simp [hc1.symm]
  have hcard : ({0, 1, c} : Finset (Fin 4)).card = 3 := by
    rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1, Finset.card_singleton]
  rw [strictPosBMChoiceProb_apply, ite_eq_left ⟨hx, hy, hxy⟩, hcard]
  norm_num

/-- Every best-worst Block–Marschak polynomial $K_{ab, B}$ of `strictPosBMChoiceProb` is strictly
positive for all `B : Finset (Fin 4)` and all distinct `a, b ∈ Finset.univ \ B`. -/
theorem blockMarschak_strictPosBMChoiceProb_pos {B : Finset (Fin 4)}
    {a : Fin 4} (ha : a ∈ Finset.univ \ B)
    {b : Fin 4} (hb : b ∈ Finset.univ \ B) (hab : a ≠ b) :
    0 < strictPosBMChoiceProb.blockMarschak a b B := by
  have h2le : 2 ≤ (Finset.univ \ B).card := Finset.one_lt_card.mpr ⟨a, ha, b, hb, hab⟩
  have huniv_card : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
  have hsdiff_card : (Finset.univ \ B).card = 4 - B.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), huniv_card]
  have hBle : B.card ≤ 2 := by omega
  have ha_univ : a ∈ (Finset.univ : Finset (Fin 4)) := (Finset.mem_sdiff.mp ha).1
  have hb_univ : b ∈ (Finset.univ : Finset (Fin 4)) := (Finset.mem_sdiff.mp hb).1
  have hval_univ : strictPosBMChoiceProb Finset.univ a b = 1 / 12 := by
    rw [strictPosBMChoiceProb_apply, ite_eq_left ⟨ha_univ, hb_univ, hab⟩, ite_eq_left huniv_card]
  have hcases : B.card = 0 ∨ B.card = 1 ∨ B.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · obtain rfl : B = ∅ := Finset.card_eq_zero.mp h0
    rw [BestWorstChoiceProb.blockMarschak_empty, hval_univ]
    norm_num
  · obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp h1
    rw [BestWorstChoiceProb.blockMarschak_singleton, hval_univ]
    have hcard_c : (Finset.univ \ ({c} : Finset (Fin 4))).card = 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ {c}), huniv_card, Finset.card_singleton]
    rw [strictPosBMChoiceProb_apply, ite_eq_left ⟨ha, hb, hab⟩, hcard_c]
    norm_num
  · obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.mp h2
    rw [BestWorstChoiceProb.blockMarschak_pair _ a b hcd, hval_univ]
    have ha_not : a ∉ ({c, d} : Finset (Fin 4)) := (Finset.mem_sdiff.mp ha).2
    have hb_not : b ∉ ({c, d} : Finset (Fin 4)) := (Finset.mem_sdiff.mp hb).2
    have hac : a ∈ Finset.univ \ ({c} : Finset (Fin 4)) :=
      Finset.mem_sdiff.mpr ⟨ha_univ, fun h ↦
        ha_not (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h)))⟩
    have had : a ∈ Finset.univ \ ({d} : Finset (Fin 4)) :=
      Finset.mem_sdiff.mpr ⟨ha_univ, fun h ↦ ha_not (Finset.mem_insert.mpr (Or.inr h))⟩
    have hbc : b ∈ Finset.univ \ ({c} : Finset (Fin 4)) :=
      Finset.mem_sdiff.mpr ⟨hb_univ, fun h ↦
        hb_not (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h)))⟩
    have hbd : b ∈ Finset.univ \ ({d} : Finset (Fin 4)) :=
      Finset.mem_sdiff.mpr ⟨hb_univ, fun h ↦ hb_not (Finset.mem_insert.mpr (Or.inr h))⟩
    have hcard_c : (Finset.univ \ ({c} : Finset (Fin 4))).card = 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ {c}), huniv_card, Finset.card_singleton]
    have hcard_d : (Finset.univ \ ({d} : Finset (Fin 4))).card = 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ {d}), huniv_card, Finset.card_singleton]
    have hcard_cd : (Finset.univ \ ({c, d} : Finset (Fin 4))).card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ {c, d}), huniv_card,
        Finset.card_pair hcd]
    have hval_c : strictPosBMChoiceProb (Finset.univ \ {c}) a b = 1 / 6 := by
      rw [strictPosBMChoiceProb_apply, ite_eq_left ⟨hac, hbc, hab⟩, hcard_c]
      norm_num
    have hval_d : strictPosBMChoiceProb (Finset.univ \ {d}) a b = 1 / 6 := by
      rw [strictPosBMChoiceProb_apply, ite_eq_left ⟨had, hbd, hab⟩, hcard_d]
      norm_num
    rw [hval_c, hval_d, strictPosBMChoiceProb_apply, ite_eq_left ⟨ha, hb, hab⟩, hcard_cd]
    split_ifs <;> norm_num at *

end Papers.arxiv_2408_08165
