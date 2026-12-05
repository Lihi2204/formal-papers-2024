module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dhruv Mubayi, Jacques Verstraete, "On the order of Erdős-Rogers functions", arXiv:2401.02548v2
(submitted 2024-01-04, revised 2024-02-08), https://arxiv.org/abs/2401.02548v2. Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2401_02548/README.md. -/

public import PaperLib.Combinatorics.Configuration.HermitianUnital
public import PaperLib.Probability.Combinatorics.LovaszLocalLemma
public import PaperLib.Probability.Percolation.BernoulliProduct
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2401_02548.GraphModel
public import Papers.arxiv_2401_02548.PointSampling
public import Papers.arxiv_2401_02548.ProbTools
public import TauCeti.Probability.Independence.DisjointBlocks

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Sigma
import Papers.arxiv_2401_02548.Defs

/-!
# Bad Events, Disjoint Block Families, and Lemma 4 (`A_X` Bound)

This module formalizes Section 4.3 of Mubayi and Verstraete,
*On the order of Erdős–Rogers functions* (`arXiv:2401.02548v2`), together with the
coordinate-support
and edge-support decomposition used in Section 5:

1. **Disjoint block families and edge supports**: canonical family `disjointBlockFamily X p b`
   ($\Pi_p(X)$) of $\lfloor |X_p| / b \rfloor$ pairwise disjoint $b$-element subsets of $X_p$,
   unordered pair sets `offDiagSym2`, and edge support `edgeSupport P X b` ($\hat{E}(X)$) with
   exact cardinality formula and upper bound `card_edgeSupport_le`.
2. **Bad events and Property `(C)`**: `badBlockEvent` ($A_Y$), `badPointEvent` ($A_{X,p}$),
   `badSetEvent` ($A_X$), and `badFanEvent` ($A_K$), with the avoidance implication
   `avoidance_implies_cliqueFree_and_subgraphs` (`(C)`).
3. **Coordinate supports and `blockSigma` measurability**: `blockCoordSupport`, `setCoordSupport`,
   and `fanCoordSupport`, proving `blockSigma` measurability and support-disjointness criteria.
4. **Probability bounds (Lemma 4)**: `badBlockEvent_prob_le` ($\Pr(A_Y) \le \exp(-b / (16s))$),
   `badSetEvent_prob_le` ($\Pr(A_X) \le \exp(-(1/(32s)) \sum_{p \in P_X} |X_p|)$), and
   `badFanEvent_prob_eq` ($\Pr(A_K) = \rho^{\binom{s+1}{2}}$).

## Source correspondence

* `ErdosRogers-revised.tex` (`arXiv:2401.02548v2`):
  - Section 4.3 (lines 355–390): `disjointBlockFamily`, `badBlockEvent`,
    `badPointEvent`, `badSetEvent`, and Lemma 4 (Eq. (7)): `badSetEvent_prob_le`.
  - Section 5 (lines 399–430, 470): `badFanEvent`, Property `(C)`
    (`avoidance_implies_cliqueFree_and_subgraphs`), `edgeSupport` ($\hat{E}(X)$),
    `card_edgeSupport_le` (Eq. (8)), and `badFanEvent_prob_eq`.
-/

public section

namespace Papers.arxiv_2401_02548

open Configuration MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory

/-! ### 1. Disjoint Block Families and Edge Support `Ê(X)` -/

section BlocksAndSupports

/-- Canonical `i`-th block of size `b` inside `concurrentLines X p`, for
`i < (concurrentLines X p).card / b`. -/
noncomputable def disjointBlockFun {P L : Type*} [Membership P L] (X : Finset L) (p : P)
    (b : ℕ) (i : Fin ((concurrentLines X p).card / b)) : Finset L := by
  classical
  let e : Fin (concurrentLines X p).card ≃ concurrentLines X p :=
    (concurrentLines X p).equivFin.symm
  refine (Finset.univ : Finset (Fin b)).map ⟨fun j ↦ (e ⟨i.1 * b + j.1, ?_⟩).1, ?_⟩
  · have h1 : i.1 * b + j.1 < (i.1 + 1) * b := by
      rw [Nat.add_mul, one_mul]
      exact Nat.add_lt_add_left j.isLt _
    have h2 : (i.1 + 1) * b ≤ ((concurrentLines X p).card / b) * b :=
      Nat.mul_le_mul_right b i.isLt
    exact lt_of_lt_of_le (lt_of_lt_of_le h1 h2) (Nat.div_mul_le_self _ _)
  · intro j₁ j₂ h
    have heq := congrArg Fin.val (e.injective (Subtype.ext h))
    dsimp only at heq
    exact Fin.ext (by omega)

/-- Family $\Pi_p(X)$ of $\lfloor |X_p| / b \rfloor$ pairwise disjoint $b$-element subsets of
`concurrentLines X p`. -/
@[expose]
noncomputable def disjointBlockFamily {P L : Type*} [Membership P L] (X : Finset L) (p : P)
    (b : ℕ) : Finset (Finset L) := by
  classical
  exact (Finset.univ : Finset (Fin ((concurrentLines X p).card / b))).image
    (disjointBlockFun X p b)

/-- Definitional unfolding of `disjointBlockFamily`. -/
lemma disjointBlockFamily_def {P L : Type*} [Membership P L] (X : Finset L) (p : P) (b : ℕ) :
    disjointBlockFamily X p b =
      by classical
         exact (Finset.univ : Finset (Fin ((concurrentLines X p).card / b))).image
           (disjointBlockFun X p b) := by
  classical
  rfl

/-- Every block `Y ∈ disjointBlockFamily X p b` is a subset of `concurrentLines X p`. -/
theorem subset_concurrentLines_of_mem_disjointBlockFamily {P L : Type*} [Membership P L]
    {X : Finset L} {p : P} {b : ℕ} {Y : Finset L} (hY : Y ∈ disjointBlockFamily X p b) :
    Y ⊆ concurrentLines X p := by
  classical
  rw [disjointBlockFamily_def] at hY
  rcases Finset.mem_image.mp hY with ⟨i, _, rfl⟩
  intro l hl
  simp only [disjointBlockFun, Finset.mem_map, Finset.mem_univ, true_and] at hl
  rcases hl with ⟨j, rfl⟩
  exact (((concurrentLines X p).equivFin.symm _).2)

/-- Every block `Y ∈ disjointBlockFamily X p b` is a subset of `X`. -/
theorem subset_of_mem_disjointBlockFamily {P L : Type*} [Membership P L] {X : Finset L} {p : P}
    {b : ℕ} {Y : Finset L} (hY : Y ∈ disjointBlockFamily X p b) : Y ⊆ X :=
  (subset_concurrentLines_of_mem_disjointBlockFamily hY).trans (concurrentLines_subset X p)

/-- Every line `l` in a block `Y ∈ disjointBlockFamily X p b` passes through `p`. -/
theorem mem_of_mem_disjointBlockFamily {P L : Type*} [Membership P L] {X : Finset L} {p : P}
    {b : ℕ} {Y : Finset L} (hY : Y ∈ disjointBlockFamily X p b) {l : L} (hl : l ∈ Y) :
    p ∈ l :=
  (mem_concurrentLines_iff.mp (subset_concurrentLines_of_mem_disjointBlockFamily hY hl)).2

/-- Every block `Y ∈ disjointBlockFamily X p b` has cardinality `b`. -/
theorem card_of_mem_disjointBlockFamily {P L : Type*} [Membership P L] {X : Finset L} {p : P}
    {b : ℕ} {Y : Finset L} (hY : Y ∈ disjointBlockFamily X p b) : Y.card = b := by
  classical
  rw [disjointBlockFamily_def] at hY
  rcases Finset.mem_image.mp hY with ⟨i, _, rfl⟩
  simp [disjointBlockFun]

/-- Distinct blocks in `disjointBlockFamily X p b` are disjoint. -/
theorem disjoint_of_mem_disjointBlockFamily {P L : Type*} [Membership P L] {X : Finset L} {p : P}
    {b : ℕ} {Y₁ Y₂ : Finset L} (hY₁ : Y₁ ∈ disjointBlockFamily X p b)
    (hY₂ : Y₂ ∈ disjointBlockFamily X p b) (hne : Y₁ ≠ Y₂) : Disjoint Y₁ Y₂ := by
  classical
  rw [disjointBlockFamily_def] at hY₁ hY₂
  rcases Finset.mem_image.mp hY₁ with ⟨i₁, _, rfl⟩
  rcases Finset.mem_image.mp hY₂ with ⟨i₂, _, rfl⟩
  have hi : i₁ ≠ i₂ := fun h ↦ hne (by rw [h])
  rw [Finset.disjoint_left]
  intro l hl₁ hl₂
  simp only [disjointBlockFun, Finset.mem_map, Finset.mem_univ, true_and] at hl₁ hl₂
  rcases hl₁ with ⟨j₁, rfl⟩
  rcases hl₂ with ⟨j₂, hj₂⟩
  let e := (concurrentLines X p).equivFin.symm
  have heq : i₁.1 * b + j₁.1 = i₂.1 * b + j₂.1 :=
    congrArg Fin.val (e.injective (Subtype.ext hj₂.symm))
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hlt
  · have hle : (i₁.1 + 1) * b ≤ i₂.1 * b := Nat.mul_le_mul_right b hlt
    have h1 : i₁.1 * b + j₁.1 < (i₁.1 + 1) * b := by rw [Nat.add_mul, one_mul]; omega
    omega
  · have hle : (i₂.1 + 1) * b ≤ i₁.1 * b := Nat.mul_le_mul_right b hlt
    have h2 : i₂.1 * b + j₂.1 < (i₂.1 + 1) * b := by rw [Nat.add_mul, one_mul]; omega
    omega

/-- Whenever `1 ≤ b`, `disjointBlockFamily X p b` has cardinality `(concurrentLines X p).card / b`.
-/
theorem card_disjointBlockFamily {P L : Type*} [Membership P L] {X : Finset L} {p : P} {b : ℕ}
    (hb : 1 ≤ b) :
    (disjointBlockFamily X p b).card = (concurrentLines X p).card / b := by
  classical
  rw [disjointBlockFamily_def, Finset.card_image_of_injective]
  · simp
  · intro i₁ i₂ h
    let e := (concurrentLines X p).equivFin.symm
    let j₀ : Fin b := ⟨0, hb⟩
    have hlt₁ : i₁.1 * b + 0 < (concurrentLines X p).card := by
      have h1 : i₁.1 * b + 0 < (i₁.1 + 1) * b := by rw [Nat.add_mul, one_mul]; omega
      have h2 : (i₁.1 + 1) * b ≤ ((concurrentLines X p).card / b) * b :=
        Nat.mul_le_mul_right b i₁.isLt
      exact lt_of_lt_of_le (lt_of_lt_of_le h1 h2) (Nat.div_mul_le_self _ _)
    have hl_mem : (e ⟨i₁.1 * b + j₀.1, hlt₁⟩).1 ∈ disjointBlockFun X p b i₁ := by
      simp only [disjointBlockFun, Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨j₀, rfl⟩
    rw [h] at hl_mem
    simp only [disjointBlockFun, Finset.mem_map, Finset.mem_univ, true_and] at hl_mem
    rcases hl_mem with ⟨j₂, hj₂⟩
    have heq : i₂.1 * b + j₂.1 = i₁.1 * b + j₀.1 :=
      congrArg Fin.val (e.injective (Subtype.ext hj₂))
    have h0 : j₀.1 = 0 := rfl
    have hlt2 : j₂.1 < b := j₂.isLt
    by_contra hi
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hlt
    · have hle : (i₁.1 + 1) * b ≤ i₂.1 * b := Nat.mul_le_mul_right b hlt
      rw [Nat.add_mul, one_mul] at hle
      omega
    · have hle : (i₂.1 + 1) * b ≤ i₁.1 * b := Nat.mul_le_mul_right b hlt
      rw [Nat.add_mul, one_mul] at hle
      omega

/-- Unordered pairs of distinct elements of a finset `Y : Finset L`. -/
@[expose]
noncomputable def offDiagSym2 {L : Type*} (Y : Finset L) : Finset (Sym2 L) := by
  classical exact Y.offDiag.image Sym2.mk.uncurry

/-- Definitional unfolding of `offDiagSym2`. -/
lemma offDiagSym2_def {L : Type*} (Y : Finset L) :
    offDiagSym2 Y = by classical exact Y.offDiag.image Sym2.mk.uncurry := by
  classical rfl

/-- Membership in `offDiagSym2 Y` holds iff `e = s(l₁, l₂)` for distinct `l₁, l₂ ∈ Y`. -/
@[simp, grind =]
lemma mem_offDiagSym2_iff {L : Type*} {Y : Finset L} {e : Sym2 L} :
    e ∈ offDiagSym2 Y ↔ ∃ l₁ ∈ Y, ∃ l₂ ∈ Y, l₁ ≠ l₂ ∧ e = s(l₁, l₂) := by
  classical
  rw [offDiagSym2_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨l₁, l₂⟩, hl, rfl⟩
    rcases Finset.mem_offDiag.mp hl with ⟨hl₁, hl₂, hne⟩
    exact ⟨l₁, hl₁, l₂, hl₂, hne, rfl⟩
  · rintro ⟨l₁, hl₁, l₂, hl₂, hne, rfl⟩
    exact ⟨(l₁, l₂), Finset.mem_offDiag.mpr ⟨hl₁, hl₂, hne⟩, rfl⟩

/-- `offDiagSym2 Y` has cardinality `Y.card.choose 2`. -/
@[simp]
lemma card_offDiagSym2 {L : Type*} (Y : Finset L) :
    (offDiagSym2 Y).card = Y.card.choose 2 := by
  classical
  rw [offDiagSym2_def]
  convert Sym2.card_image_offDiag (s := Y)

/-- In a partial linear space, `offDiagSym2 Y₁` and `offDiagSym2 Y₂` are disjoint whenever
`Y₁` passes through `p₁`, `Y₂` passes through `p₂`, and either `p₁ ≠ p₂` or `Disjoint Y₁ Y₂`. -/
theorem disjoint_offDiagSym2 {P L : Type*} [Membership P L] [PartialLinear P L] {p₁ p₂ : P}
    {Y₁ Y₂ : Finset L} (hp₁ : ∀ l ∈ Y₁, p₁ ∈ l) (hp₂ : ∀ l ∈ Y₂, p₂ ∈ l)
    (hdisj : p₁ = p₂ → Disjoint Y₁ Y₂) :
    Disjoint (offDiagSym2 Y₁) (offDiagSym2 Y₂) := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  rcases mem_offDiagSym2_iff.mp he₁ with ⟨l₁, hl₁, l₂, hl₂, hne, rfl⟩
  rcases mem_offDiagSym2_iff.mp he₂ with ⟨m₁, hm₁, m₂, hm₂, _, heq⟩
  rw [Sym2.eq_iff] at heq
  have hl₁_in : l₁ ∈ Y₂ := by rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
  have hl₂_in : l₂ ∈ Y₂ := by rcases heq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
  by_cases hp : p₁ = p₂
  · exact Finset.disjoint_left.mp (hdisj hp) hl₁ hl₁_in
  · exact hp (PartialLinear.eq_of_ne_line hne (hp₁ l₁ hl₁) (hp₂ l₁ hl₁_in)
      (hp₁ l₂ hl₂) (hp₂ l₂ hl₂_in))

/-- Edge support $\hat{E}(X) = \bigcup_{p \in P_X} \bigcup_{Y \in \Pi_p(X)} E(G[Y])$ determining
`badSetEvent P s b X`. -/
@[expose]
noncomputable def edgeSupport (P : Type*) {L : Type*} [Membership P L] [Fintype P]
    (X : Finset L) (b : ℕ) : Finset (Sym2 L) := by
  classical
  exact (heavyPoints P X b).biUnion fun p ↦ (disjointBlockFamily X p b).biUnion offDiagSym2

/-- Definitional unfolding of `edgeSupport`. -/
lemma edgeSupport_def (P : Type*) {L : Type*} [Membership P L] [Fintype P]
    (X : Finset L) (b : ℕ) :
    edgeSupport P X b =
      by classical
         exact (heavyPoints P X b).biUnion fun p ↦
           (disjointBlockFamily X p b).biUnion offDiagSym2 :=
  by classical rfl

/-- Exact cardinality of `edgeSupport P X b` in a partial linear space when `1 ≤ b`:
`|(Ê(X))| = ∑ p ∈ P_X, ⌊|X_p| / b⌋ * choose b 2`. -/
theorem card_edgeSupport_eq {P L : Type*} [Membership P L] [PartialLinear P L] [Fintype P]
    (X : Finset L) {b : ℕ} (hb : 1 ≤ b) :
    (edgeSupport P X b).card =
      ∑ p ∈ heavyPoints P X b, ((concurrentLines X p).card / b) * b.choose 2 := by
  classical
  rw [edgeSupport_def, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.card_biUnion]
    · simp_rw [card_offDiagSym2]
      have hterm : ∀ Y ∈ disjointBlockFamily X p b, Y.card.choose 2 = b.choose 2 := fun Y hY ↦ by
        rw [card_of_mem_disjointBlockFamily hY]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, card_disjointBlockFamily hb]
    · intro Y₁ hY₁ Y₂ hY₂ hne
      exact disjoint_offDiagSym2
        (fun _ hl ↦ mem_of_mem_disjointBlockFamily hY₁ hl)
        (fun _ hl ↦ mem_of_mem_disjointBlockFamily hY₂ hl)
        (fun _ ↦ disjoint_of_mem_disjointBlockFamily hY₁ hY₂ hne)
  · intro p₁ _ p₂ _ hpne
    rw [Function.onFun, Finset.disjoint_biUnion_left]
    intro Y₁ hY₁
    rw [Finset.disjoint_biUnion_right]
    intro Y₂ hY₂
    exact disjoint_offDiagSym2
      (fun _ hl ↦ mem_of_mem_disjointBlockFamily hY₁ hl)
      (fun _ hl ↦ mem_of_mem_disjointBlockFamily hY₂ hl)
      (fun heq ↦ False.elim (hpne heq))

/-- Upper bound on the cardinality of `edgeSupport P X b` in terms of the heavy-point degree sum
`∑ p ∈ heavyPoints P X b, (concurrentLines X p).card`. -/
theorem card_edgeSupport_le {P L : Type*} [Membership P L] [PartialLinear P L] [Fintype P]
    (X : Finset L) {b : ℕ} (hb : 1 ≤ b) :
    ((edgeSupport P X b).card : ℝ) ≤
      (1 / 2 : ℝ) * b * ∑ p ∈ heavyPoints P X b, ((concurrentLines X p).card : ℝ) := by
  rw [card_edgeSupport_eq X hb]
  have h2_nat : ∀ p : P, 2 * (((concurrentLines X p).card / b) * b.choose 2) ≤
      b * (concurrentLines X p).card := fun p ↦ by
    have hch : 2 * b.choose 2 ≤ b * b := by
      rw [Nat.choose_two_right]
      calc
        2 * (b * (b - 1) / 2) ≤ b * (b - 1) := Nat.mul_div_le (b * (b - 1)) 2
        _ ≤ b * b := Nat.mul_le_mul_left b (Nat.sub_le b 1)
    calc
      2 * (((concurrentLines X p).card / b) * b.choose 2)
        = ((concurrentLines X p).card / b) * (2 * b.choose 2) := by ring
      _ ≤ ((concurrentLines X p).card / b) * (b * b) := Nat.mul_le_mul_left _ hch
      _ = b * (((concurrentLines X p).card / b) * b) := by ring
      _ ≤ b * (concurrentLines X p).card := Nat.mul_le_mul_left b (Nat.div_mul_le_self _ _)
  have hsum_nat : 2 * ∑ p ∈ heavyPoints P X b, ((concurrentLines X p).card / b) * b.choose 2 ≤
      b * ∑ p ∈ heavyPoints P X b, (concurrentLines X p).card := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ ↦ h2_nat p
  have hsum_real : (2 : ℝ) *
      ((∑ p ∈ heavyPoints P X b, ((concurrentLines X p).card / b) * b.choose 2 : ℕ) : ℝ) ≤
      (b : ℝ) * ∑ p ∈ heavyPoints P X b, ((concurrentLines X p).card : ℝ) := by
    exact_mod_cast hsum_nat
  push_cast at hsum_real ⊢
  linarith

end BlocksAndSupports

/-! ### 2. Bad Events `A_Y`, `A_{X,p}`, `A_X`, `A_K` and Avoidance Implication -/

section BadEvents

/-- Event $A_Y$ that `(sampledSubgraph P ω.1 ω.2).induce (Y : Set L)` is $K_s$-free. -/
@[expose]
def badBlockEvent (P : Type*) {L : Type*} [Membership P L] (s : ℕ) (Y : Finset L) :
    Set (SampleSpace P L s) :=
  {ω | ((sampledSubgraph P ω.1 ω.2).induce (Y : Set L)).CliqueFree s}

/-- Membership in `badBlockEvent P s Y`. -/
@[simp, grind =]
lemma mem_badBlockEvent_iff {P L : Type*} [Membership P L] {s : ℕ} {Y : Finset L}
    {ω : SampleSpace P L s} :
    ω ∈ badBlockEvent P s Y ↔ ((sampledSubgraph P ω.1 ω.2).induce (Y : Set L)).CliqueFree s :=
  Iff.rfl

/-- Event $A_{X,p} = \bigcap_{Y \in \Pi_p(X)} A_Y$ that `X_p` is bad. -/
@[expose]
def badPointEvent (P : Type*) {L : Type*} [Membership P L] (s b : ℕ) (X : Finset L) (p : P) :
    Set (SampleSpace P L s) :=
  ⋂ Y ∈ disjointBlockFamily X p b, badBlockEvent P s Y

/-- Membership in `badPointEvent P s b X p`. -/
@[simp, grind =]
lemma mem_badPointEvent_iff {P L : Type*} [Membership P L] {s b : ℕ} {X : Finset L} {p : P}
    {ω : SampleSpace P L s} :
    ω ∈ badPointEvent P s b X p ↔ ∀ Y ∈ disjointBlockFamily X p b, ω ∈ badBlockEvent P s Y := by
  simp [badPointEvent]

/-- Event $A_X = \bigcap_{p \in P_X} A_{X,p}$ that `X` is bad. -/
@[expose]
def badSetEvent (P : Type*) {L : Type*} [Membership P L] [Fintype P] (s b : ℕ) (X : Finset L) :
    Set (SampleSpace P L s) :=
  ⋂ p ∈ heavyPoints P X b, badPointEvent P s b X p

/-- Membership in `badSetEvent P s b X`. -/
@[simp, grind =]
lemma mem_badSetEvent_iff {P L : Type*} [Membership P L] [Fintype P] {s b : ℕ} {X : Finset L}
    {ω : SampleSpace P L s} :
    ω ∈ badSetEvent P s b X ↔ ∀ p ∈ heavyPoints P X b, ω ∈ badPointEvent P s b X p := by
  simp [badSetEvent]

/-- Event $A_K$ that all edges of `K` survive in `edgeSampledSubgraph P ω.2` ($G[K] \subseteq
G_\rho$). -/
@[expose]
def badFanEvent (P : Type*) {L : Type*} [Membership P L] (s : ℕ) (K : Finset L) :
    Set (SampleSpace P L s) :=
  {ω | (edgeSampledSubgraph P ω.2).IsClique (K : Set L)}

/-- Membership in `badFanEvent P s K`. -/
@[simp, grind =]
lemma mem_badFanEvent_iff {P L : Type*} [Membership P L] {s : ℕ} {K : Finset L}
    {ω : SampleSpace P L s} :
    ω ∈ badFanEvent P s K ↔ (edgeSampledSubgraph P ω.2).IsClique (K : Set L) := Iff.rfl

/-- If `ω` avoids every fan event `badFanEvent P s K` (for `(s + 1)`-fans `K`) and every bad set
event `badSetEvent P s b X` (for `X` of size `m`), then `sampledSubgraph P ω.1 ω.2` is
`K_{s+1}`-free and every `m`-subset `X` induces a subgraph containing `K_s`. -/
theorem avoidance_implies_cliqueFree_and_subgraphs {P L : Type*} [Membership P L] [Fintype P]
    {s b m : ℕ}
    (hconn : ∀ F : Finset L, F.card = s + 1 →
      (∀ l₁ ∈ F, ∀ l₂ ∈ F, l₁ ≠ l₂ → ∃ p : P, p ∈ l₁ ∧ p ∈ l₂) →
      (∃ p : P, ∀ l ∈ F, p ∈ l) ∨ IsFan P (s + 1) F)
    {ω : SampleSpace P L s}
    (hnoK : ∀ K : Finset L, IsFan P (s + 1) K → ω ∉ badFanEvent P s K)
    (hnoX : ∀ X : Finset L, X.card = m → ω ∉ badSetEvent P s b X) :
    (sampledSubgraph P ω.1 ω.2).CliqueFree (s + 1) ∧
      ∀ X : Finset L, X.card = m →
        ¬ ((sampledSubgraph P ω.1 ω.2).induce (X : Set L)).CliqueFree s := by
  refine ⟨?_, ?_⟩
  · intro K hK
    rcases sampledSubgraph_isNClique_isFan hconn ω.1 ω.2 hK with ⟨hfan, hclique⟩
    exact hnoK K hfan hclique
  · intro X hX hcf
    have hbad := hnoX X hX
    simp only [mem_badSetEvent_iff, mem_badPointEvent_iff, mem_badBlockEvent_iff,
      not_forall] at hbad
    rcases hbad with ⟨p, _, Y, hY, hnot⟩
    exact hnot (cliqueFree_induce_subset hcf (subset_of_mem_disjointBlockFamily hY))

end BadEvents

/-! ### 3. Coordinate Supports and `blockSigma` Measurability -/

section CoordSupports

/-- Coordinate support of `badBlockEvent P s Y` for `Y ⊆ concurrentLines X p`. -/
@[expose]
noncomputable def blockCoordSupport (P : Type*) {L : Type*} (p : P) (Y : Finset L) :
    Set ((P × L) ⊕ Sym2 L) :=
  (fun l : L ↦ Sum.inl (p, l)) '' (Y : Set L) ∪
    (fun e : Sym2 L ↦ Sum.inr e) '' (offDiagSym2 Y : Set (Sym2 L))

/-- Coordinate support of `badSetEvent P s b X`. -/
@[expose]
noncomputable def setCoordSupport (P : Type*) {L : Type*} [Membership P L] [Fintype P]
    (X : Finset L) (b : ℕ) : Set ((P × L) ⊕ Sym2 L) :=
  ⋃ p ∈ heavyPoints P X b, ⋃ Y ∈ disjointBlockFamily X p b, blockCoordSupport P p Y

/-- Coordinate support of `badFanEvent P s K`. -/
@[expose]
noncomputable def fanCoordSupport (P L : Type*) (K : Finset L) : Set ((P × L) ⊕ Sym2 L) :=
  (fun e : Sym2 L ↦ Sum.inr e) '' (offDiagSym2 K : Set (Sym2 L))

/-- `badBlockEvent P s Y` is measurable with respect to
`blockSigma coordFun (blockCoordSupport P p Y)` whenever all lines in `Y` pass through `p` in a
partial linear space. -/
theorem measurableSet_blockSigma_badBlockEvent {P L : Type*} [Membership P L] [PartialLinear P L]
    {s : ℕ} {p : P} {Y : Finset L} (hp : ∀ l ∈ Y, p ∈ l) :
    MeasurableSet[TauCeti.Probability.blockSigma (coordFun (P := P) (L := L) (s := s))
      (blockCoordSupport P p Y)] (badBlockEvent P s Y) := by
  classical
  let mS := TauCeti.Probability.blockSigma (coordFun (P := P) (L := L) (s := s))
    (blockCoordSupport P p Y)
  have heq : badBlockEvent P s Y =
      ⋂ T ∈ Y.powersetCard s,
        (⋂ l₁ ∈ T, ⋂ l₂ ∈ T, ⋂ (_ : l₁ ≠ l₂),
          {ω : SampleSpace P L s | ω.2 s(l₁, l₂) = true} ∩
            (⋃ c : Fin s, {ω : SampleSpace P L s | ω.1 (p, l₁) = c} ∩
              {ω : SampleSpace P L s | ω.1 (p, l₂) = c})ᶜ)ᶜ := by
    ext ω
    simp only [mem_badBlockEvent_iff, induce_cliqueFree_iff, Set.mem_iInter,
      Finset.mem_powersetCard, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_iUnion,
      Set.mem_ofPred_eq, not_exists, not_and, and_imp]
    constructor
    · intro h T hTY hTs hT
      refine h T hTY hTs fun l₁ hl₁ l₂ hl₂ hne ↦ ?_
      have hsub := hT l₁ hl₁ l₂ hl₂ hne
      rw [sampledSubgraph_adj]
      refine ⟨⟨hne, p, hp l₁ (hTY hl₁), hp l₂ (hTY hl₂)⟩, hsub.1, fun q hq₁ hq₂ ↦ ?_⟩
      have hqp : q = p :=
        PartialLinear.eq_of_ne_line hne hq₁ (hp l₁ (hTY hl₁)) hq₂ (hp l₂ (hTY hl₂))
      rw [hqp]
      intro hc
      exact hsub.2 (ω.1 (p, l₁)) rfl hc.symm
    · intro h T hTY hTs hc
      refine h T hTY hTs fun l₁ hl₁ l₂ hl₂ hne ↦ ?_
      have hadj := (sampledSubgraph_adj ω.1 ω.2 l₁ l₂).mp (hc hl₁ hl₂ hne)
      refine ⟨hadj.2.1, fun c hc₁ hc₂ ↦ hadj.2.2 p (hp l₁ (hTY hl₁)) (hp l₂ (hTY hl₂)) ?_⟩
      exact hc₁.trans hc₂.symm
  rw [heq]
  refine Finset.measurableSet_biInter (Y.powersetCard s) fun T hT ↦ ?_
  have hTY : T ⊆ Y := (Finset.mem_powersetCard.mp hT).1
  refine MeasurableSet.compl ?_
  refine Finset.measurableSet_biInter T fun l₁ hl₁ ↦ Finset.measurableSet_biInter T fun l₂ hl₂ ↦
    MeasurableSet.iInter fun hne ↦ ?_
  have hm_edge : MeasurableSet[mS] {ω : SampleSpace P L s | ω.2 s(l₁, l₂) = true} := by
    have hmem : Sum.inr s(l₁, l₂) ∈ blockCoordSupport P p Y := by
      refine Or.inr ⟨s(l₁, l₂), ?_, rfl⟩
      exact Finset.mem_coe.mpr (mem_offDiagSym2_iff.mpr ⟨l₁, hTY hl₁, l₂, hTY hl₂, hne, rfl⟩)
    exact (measurableSet_singleton true).preimage (measurable_edge_blockSigma hmem)
  have hm_col₁ : ∀ c : Fin s, MeasurableSet[mS] {ω : SampleSpace P L s | ω.1 (p, l₁) = c} :=
    fun c ↦ by
      have hmem : Sum.inl (p, l₁) ∈ blockCoordSupport P p Y :=
        Or.inl ⟨l₁, Finset.mem_coe.mpr (hTY hl₁), rfl⟩
      exact (measurableSet_singleton c).preimage (measurable_color_blockSigma hmem)
  have hm_col₂ : ∀ c : Fin s, MeasurableSet[mS] {ω : SampleSpace P L s | ω.1 (p, l₂) = c} :=
    fun c ↦ by
      have hmem : Sum.inl (p, l₂) ∈ blockCoordSupport P p Y :=
        Or.inl ⟨l₂, Finset.mem_coe.mpr (hTY hl₂), rfl⟩
      exact (measurableSet_singleton c).preimage (measurable_color_blockSigma hmem)
  exact hm_edge.inter (MeasurableSet.compl (MeasurableSet.iUnion fun c ↦
    (hm_col₁ c).inter (hm_col₂ c)))

/-- `badSetEvent P s b X` is measurable with respect to
`blockSigma coordFun (setCoordSupport P X b)`. -/
theorem measurableSet_blockSigma_badSetEvent {P L : Type*} [Membership P L] [PartialLinear P L]
    [Fintype P] {s b : ℕ} (X : Finset L) :
    MeasurableSet[TauCeti.Probability.blockSigma (coordFun (P := P) (L := L) (s := s))
      (setCoordSupport P X b)] (badSetEvent P s b X) := by
  classical
  refine Finset.measurableSet_biInter (heavyPoints P X b) fun p hp ↦
    Finset.measurableSet_biInter (disjointBlockFamily X p b) fun Y hY ↦ ?_
  have hsub : blockCoordSupport P p Y ⊆ setCoordSupport P X b :=
    Set.subset_biUnion_of_mem (u := fun p ↦ ⋃ Y ∈ disjointBlockFamily X p b,
      blockCoordSupport P p Y) hp |>.trans' (Set.subset_biUnion_of_mem hY)
  exact TauCeti.Probability.blockSigma_mono hsub _
    (measurableSet_blockSigma_badBlockEvent fun _ hl ↦ mem_of_mem_disjointBlockFamily hY hl)

/-- `badFanEvent P s K` is measurable with respect to `blockSigma coordFun (fanCoordSupport P L K)`
whenever `K` is a clique in `intersectionGraph P L`. -/
theorem measurableSet_blockSigma_badFanEvent {P L : Type*} [Membership P L] {s : ℕ}
    {K : Finset L} (hK : (intersectionGraph P L).IsClique (K : Set L)) :
    MeasurableSet[TauCeti.Probability.blockSigma (coordFun (P := P) (L := L) (s := s))
      (fanCoordSupport P L K)] (badFanEvent P s K) := by
  classical
  have heq : badFanEvent P s K =
      ⋂ l₁ ∈ K, ⋂ l₂ ∈ K, ⋂ (_ : l₁ ≠ l₂),
        {ω : SampleSpace P L s | ω.2 s(l₁, l₂) = true} := by
    ext ω
    simp only [mem_badFanEvent_iff, SimpleGraph.IsClique, Set.Pairwise, Finset.mem_coe,
      edgeSampledSubgraph_adj, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h l₁ hl₁ l₂ hl₂ hne ↦ (h hl₁ hl₂ hne).2,
      fun h l₁ hl₁ l₂ hl₂ hne ↦ ⟨hK hl₁ hl₂ hne, h l₁ hl₁ l₂ hl₂ hne⟩⟩
  rw [heq]
  refine Finset.measurableSet_biInter K fun l₁ hl₁ ↦ Finset.measurableSet_biInter K fun l₂ hl₂ ↦
    MeasurableSet.iInter fun hne ↦ ?_
  have hmem : Sum.inr s(l₁, l₂) ∈ fanCoordSupport P L K :=
    ⟨s(l₁, l₂), Finset.mem_coe.mpr (mem_offDiagSym2_iff.mpr ⟨l₁, hl₁, l₂, hl₂, hne, rfl⟩), rfl⟩
  exact (measurableSet_singleton true).preimage (measurable_edge_blockSigma hmem)

/-- Disjointness of block supports across distinct `(p, Y)` pairs in a partial linear space. -/
theorem disjoint_blockCoordSupport {P L : Type*} [Membership P L] [PartialLinear P L]
    {p₁ p₂ : P} {Y₁ Y₂ : Finset L} (hp₁ : ∀ l ∈ Y₁, p₁ ∈ l) (hp₂ : ∀ l ∈ Y₂, p₂ ∈ l)
    (hdisj : p₁ = p₂ → Disjoint Y₁ Y₂) :
    Disjoint (blockCoordSupport P p₁ Y₁) (blockCoordSupport P p₂ Y₂) := by
  rw [Set.disjoint_left]
  rintro v (⟨l, hl, rfl⟩ | ⟨e, he, rfl⟩) (⟨l', hl', heq⟩ | ⟨e', he', heq⟩)
  · rcases Sum.inl.inj heq with hpeq
    have hpe : p₁ = p₂ := (congrArg Prod.fst hpeq).symm
    have hle : l = l' := (congrArg Prod.snd hpeq).symm
    subst hle
    exact Finset.disjoint_left.mp (hdisj hpe) hl hl'
  · cases heq
  · cases heq
  · have he_eq : e = e' := (Sum.inr.inj heq).symm
    subst he_eq
    exact Finset.disjoint_left.mp (disjoint_offDiagSym2 hp₁ hp₂ hdisj) he he'

/-- Disjointness of fan coordinate supports reduces to disjointness of `offDiagSym2`. -/
theorem disjoint_fanCoordSupport_of_disjoint {P L : Type*} {K₁ K₂ : Finset L}
    (h : Disjoint (offDiagSym2 K₁) (offDiagSym2 K₂)) :
    Disjoint (fanCoordSupport P L K₁) (fanCoordSupport P L K₂) := by
  rw [Set.disjoint_left]
  rintro _ ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, heq⟩
  have he_eq : e₂ = e₁ := Sum.inr.inj heq
  subst he_eq
  exact Finset.disjoint_left.mp h he₁ he₂

/-- Disjointness of a fan coordinate support and a set coordinate support reduces to
`Disjoint (offDiagSym2 K) (edgeSupport P X b)`. -/
theorem disjoint_fanCoordSupport_setCoordSupport {P L : Type*} [Membership P L] [Fintype P]
    {K X : Finset L} {b : ℕ} (h : Disjoint (offDiagSym2 K) (edgeSupport P X b)) :
    Disjoint (fanCoordSupport P L K) (setCoordSupport P X b) := by
  rw [Set.disjoint_left]
  rintro _ ⟨e₁, he₁, rfl⟩ hmem
  simp only [setCoordSupport, Set.mem_iUnion, blockCoordSupport, Set.mem_union,
    Set.mem_image] at hmem
  rcases hmem with ⟨p, hp, Y, hY, ⟨l, _, heq⟩ | ⟨e₂, he₂, heq⟩⟩
  · cases heq
  · have he_eq : e₂ = e₁ := Sum.inr.inj heq
    subst he_eq
    have he₂_mem : e₂ ∈ edgeSupport P X b := by
      classical
      rw [edgeSupport_def]
      exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_biUnion.mpr ⟨Y, hY, he₂⟩⟩
    exact Finset.disjoint_left.mp h he₁ he₂_mem

end CoordSupports

/-! ### 4. Probability Bounds for `A_Y`, `A_X` (Lemma 4), and `A_K` -/

section ProbabilityBounds

private lemma real_two_mul_sq_le_two_pow {s : ℕ} (hs : 3 ≤ s) :
    (32 : ℝ) * (s : ℝ) ^ 2 ≤ (2 : ℝ) ^ (40 * s) := by
  have hs_nat : s ≤ 2 ^ s := Nat.lt_two_pow_self.le
  have h1 : 32 * s ^ 2 ≤ 2 ^ 5 * (2 ^ s) ^ 2 := by
    have hsq : s ^ 2 ≤ (2 ^ s) ^ 2 := Nat.pow_le_pow_left hs_nat 2
    nlinarith
  have h2 : 2 ^ 5 * (2 ^ s) ^ 2 = 2 ^ (2 * s + 5) := by ring
  have h3 : 2 ^ (2 * s + 5) ≤ 2 ^ (40 * s) := Nat.pow_le_pow_right (by omega) (by omega)
  exact_mod_cast (h1.trans_eq h2).trans h3

private lemma badBlock_numerical_combine {s b : ℕ} (hs : 3 ≤ s) (hb : 2 ^ (40 * s) ≤ b) :
    (s : ℝ) * Real.exp (-(b : ℝ) / (8 * s)) + Real.exp (-((2 : ℝ) ^ (2 * s - 4) * b)) ≤
      Real.exp (-(b : ℝ) / (16 * s)) := by
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hs_real : (3 : ℝ) ≤ s := by exact_mod_cast hs
  have hb_real : (2 : ℝ) ^ (40 * s) ≤ b := by exact_mod_cast hb
  let x : ℝ := (b : ℝ) / (16 * s)
  have hx_ge : 2 * (s : ℝ) ≤ x := by
    have h32 := (real_two_mul_sq_le_two_pow hs).trans hb_real
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 16 * s)]
    linarith
  have hexp_x : 2 * (s : ℝ) ≤ Real.exp x :=
    hx_ge.trans (by linarith [Real.add_one_le_exp x])
  have hhalf1 : (s : ℝ) * Real.exp (-(b : ℝ) / (8 * s)) ≤ (1 / 2 : ℝ) * Real.exp (-x) := by
    have hsplit : -(b : ℝ) / (8 * s) = -x + (-x) := by simp only [x]; ring
    rw [hsplit, Real.exp_add]
    have hinv : Real.exp (-x) ≤ 1 / (2 * (s : ℝ)) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) hexp_x
    have hmul := mul_le_mul_of_nonneg_left hinv (Real.exp_pos (-x)).le
    have hmul2 := mul_le_mul_of_nonneg_left hmul hs_pos.le
    calc
      (s : ℝ) * (Real.exp (-x) * Real.exp (-x))
        ≤ (s : ℝ) * (Real.exp (-x) * (1 / (2 * (s : ℝ)))) := hmul2
      _ = (1 / 2 : ℝ) * Real.exp (-x) := by field_simp [hs_pos.ne']
  have hhalf2 : Real.exp (-((2 : ℝ) ^ (2 * s - 4) * b)) ≤ (1 / 2 : ℝ) * Real.exp (-x) := by
    have hpow4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * s - 4) := by
      have h : (2 : ℕ) ^ 2 ≤ 2 ^ (2 * s - 4) := Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast h
    have hx_sub : Real.log 2 ≤ ((2 : ℝ) ^ (2 * s - 4) - 1 / (16 * s)) * b := by
      have hs16 : 1 / (16 * (s : ℝ)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hb1 : (1 : ℝ) ≤ b := by
        have h1 : (2 : ℝ) ^ (40 * s) ≥ 1 := one_le_pow₀ (by norm_num)
        linarith
      have h3 : (3 : ℝ) ≤ ((2 : ℝ) ^ (2 * s - 4) - 1 / (16 * s)) * b := by nlinarith
      exact (lt_trans Real.log_two_lt_d9 (by norm_num : (0.6931471808 : ℝ) < 3)).le.trans h3
    have hle_arg : Real.log 2 + -((2 : ℝ) ^ (2 * s - 4) * b) ≤ -x := by
      have : x = (1 / (16 * (s : ℝ))) * b := by simp only [x]; ring
      linarith
    have h1 := Real.exp_le_exp.mpr hle_arg
    rw [Real.exp_add, Real.exp_log (by norm_num)] at h1
    linarith
  have hx_eq : -(b : ℝ) / (16 * s) = -x := by simp only [x]; ring
  rw [hx_eq]
  linarith

private lemma badColoring_prob_le {P L : Type*} [Fintype P] [Fintype L] {s b : ℕ}
    (hs : 0 < s) (p : P) {Y : Finset L} (hYb : Y.card = b) :
    ((colorMeasure P L s).map (fun χ l ↦ χ (p, (l : Y).1))).real
      {χ : Y → Fin s |
        ¬ ∀ c : Fin s, (b : ℝ) / (2 * s) ≤ (#(Finset.univ.filter fun l : Y ↦ χ l = c) : ℝ)} ≤
      (s : ℝ) * Real.exp (-(b : ℝ) / (8 * s)) := by
  classical
  let _ := isProbabilityMeasure_colorMeasure P L hs
  let f₁ : ((P × L) → Fin s) → (Y → Fin s) := fun χ l ↦ χ (p, l.1)
  have hm₁ : Measurable f₁ := Measurable.of_eval fun l ↦ measurable_pi_apply (p, l.1)
  let ν₁ : Measure (Y → Fin s) := (colorMeasure P L s).map f₁
  have _ : IsProbabilityMeasure ν₁ :=
    (Measure.isProbabilityMeasure_map_iff hm₁.aemeasurable).mpr inferInstance
  have hcardY : Fintype.card Y = b := by rw [Fintype.card_coe, hYb]
  let BadSet : Set (Y → Fin s) :=
    {χ : Y → Fin s |
      ¬ ∀ c : Fin s, (b : ℝ) / (2 * s) ≤ (#(Finset.univ.filter fun l : Y ↦ χ l = c) : ℝ)}
  let E_c : Fin s → Set (Y → Fin s) := fun c ↦
    {χ : Y → Fin s | (#(Finset.univ.filter fun l : Y ↦ χ l = c) : ℝ) < (b : ℝ) / (2 * s)}
  have hBad_sub : BadSet ⊆ ⋃ c : Fin s, E_c c := by
    intro χ hχ
    simp only [BadSet, Set.mem_ofPred_eq, not_forall, not_le] at hχ
    rcases hχ with ⟨c, hc⟩
    exact Set.mem_iUnion.mpr ⟨c, hc⟩
  have hBad_le_sum : ν₁.real BadSet ≤ ∑ c : Fin s, ν₁.real (E_c c) :=
    (measureReal_mono hBad_sub (measure_ne_top _ _)).trans (measureReal_iUnion_fintype_le E_c)
  have hp1s : (1 : ℝ) / s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hs) (by positivity)⟩
  have hEc_le : ∀ c : Fin s, ν₁.real (E_c c) ≤ Real.exp (-(b : ℝ) / (8 * s)) := fun c ↦ by
    let g : Y → P × L := fun l ↦ (p, l.1)
    have hginj : Function.Injective g := fun l₁ l₂ h ↦ Subtype.ext (congrArg Prod.snd h)
    let φ : (Y → Fin s) → Set Y := fun χ ↦ {l : Y | χ l = c}
    have hmφ : Measurable φ := MeasurableEquiv.setOfPred.measurable.comp
      (Measurable.of_eval fun l ↦
        (measurable_of_countable (fun x : Fin s ↦ x = c)).comp (measurable_pi_apply l))
    have hmap_ν₁ : ν₁.map φ = setBer((Set.univ : Set Y), ⟨(1 : ℝ) / s, hp1s⟩) := by
      dsimp only [ν₁]
      rw [Measure.map_map hmφ hm₁]
      exact map_decide_colorMeasure_restrict hs hginj c hp1s
    let T : Set (Set Y) :=
      {S : Set Y | (#((Finset.univ : Finset Y).filter (· ∈ S)) : ℝ) <
        (1 - 1 / 2 : ℝ) * (((⟨(1 : ℝ) / s, hp1s⟩ : unitInterval) : ℝ) *
          (#(Finset.univ : Finset Y) : ℝ))}
    have hpre_Ec : E_c c = φ ⁻¹' T := by
      ext χ
      simp only [E_c, φ, T, Set.mem_preimage, Set.mem_ofPred_eq, Finset.card_univ, hcardY]
      have hmean : (1 - 1 / 2 : ℝ) * ((1 / (s : ℝ)) * b) = (b : ℝ) / (2 * s) := by ring
      rw [hmean]
    have hm_count : Measurable
        (fun S : Set Y ↦ (#((Finset.univ : Finset Y).filter (· ∈ S)) : ℝ)) := by
      have heq : (fun S : Set Y ↦ (#((Finset.univ : Finset Y).filter (· ∈ S)) : ℝ)) =
          fun S : Set Y ↦ ∑ l : Y, if l ∈ S then (1 : ℝ) else 0 := by
        ext S
        simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Nat.cast_ite,
          Nat.cast_one, Nat.cast_zero]
      rw [heq]
      exact Finset.measurable_sum Finset.univ fun l _ ↦
        Measurable.ite (measurableSet_mem l) measurable_const measurable_const
    have hmT : MeasurableSet T := measurableSet_lt hm_count measurable_const
    rw [hpre_Ec, ← map_measureReal_apply hmφ hmT, hmap_ν₁]
    have hch := setBernoulli_card_filter_lt_le (Finset.univ : Finset Y) (Set.subset_univ _)
      ⟨(1 : ℝ) / s, hp1s⟩ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have hrate : -((1 / 2 : ℝ) ^ 2 *
        (((⟨(1 : ℝ) / s, hp1s⟩ : unitInterval) : ℝ) * #(Finset.univ : Finset Y))) / 2 =
        -(b : ℝ) / (8 * s) := by
      have hcoe : ((⟨(1 : ℝ) / s, hp1s⟩ : unitInterval) : ℝ) = (1 : ℝ) / s := rfl
      rw [hcoe, Finset.card_univ, hcardY]
      ring
    rwa [hrate] at hch
  calc
    ν₁.real BadSet ≤ ∑ c : Fin s, ν₁.real (E_c c) := hBad_le_sum
    _ ≤ ∑ _c : Fin s, Real.exp (-(b : ℝ) / (8 * s)) := Finset.sum_le_sum fun c _ ↦ hEc_le c
    _ = (s : ℝ) * Real.exp (-(b : ℝ) / (8 * s)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Single-block bad-event bound**: for any block `Y` of `b ≥ 2 ^ (40 * s)` lines concurrent
at `p` in a partial linear space, when `s ≥ 3` and `ρ = (8 * s / b) ^ (2 / s)`,
`Pr(A_Y) ≤ exp (- b / (16 * s))`. -/
theorem badBlockEvent_prob_le {P L : Type*} [Membership P L] [PartialLinear P L]
    [Fintype P] [Fintype L] {s b : ℕ} (hs : 3 ≤ s) (hb : 2 ^ (40 * s) ≤ b)
    {ρ : unitInterval} (hρ : (ρ : ℝ) = (8 * (s : ℝ) / b) ^ ((2 : ℝ) / s))
    {p : P} {Y : Finset L} (hYb : Y.card = b) (hp : ∀ l ∈ Y, p ∈ l) :
    (sampleMeasure P L s ρ).real (badBlockEvent P s Y) ≤ Real.exp (-(b : ℝ) / (16 * s)) := by
  classical
  have hs_pos : 0 < s := by omega
  let _ := isProbabilityMeasure_colorMeasure P L hs_pos
  let _ := isProbabilityMeasure_sampleMeasure P L hs_pos ρ
  let f₁ : ((P × L) → Fin s) → (Y → Fin s) := fun χ l ↦ χ (p, l.1)
  let f₂ : (Sym2 L → Bool) → Set (Sym2 Y) :=
    fun e ↦ Sym2.map (Subtype.val : Y → L) ⁻¹' {u : Sym2 L | e u = true}
  have hm₁ : Measurable f₁ := Measurable.of_eval fun l ↦ measurable_pi_apply (p, l.1)
  have hm₂ : Measurable f₂ :=
    (measurable_preimage_set (Sym2.map (Subtype.val : Y → L))).comp
      (MeasurableEquiv.setOfPred.measurable.comp
        (Measurable.of_eval fun u ↦ (measurable_of_countable (· = true)).comp
          (measurable_pi_apply u)))
  let ν₁ : Measure (Y → Fin s) := (colorMeasure P L s).map f₁
  let ν₂ : Measure (Set (Sym2 Y)) := (bernoulliHomMeasure (Sym2 L) ρ).map f₂
  have _ : IsProbabilityMeasure ν₁ :=
    (Measure.isProbabilityMeasure_map_iff hm₁.aemeasurable).mpr inferInstance
  have hν₂_eq : ν₂ = setBer((Set.univ : Set (Sym2 Y)), ρ) := by
    have hcomp : f₂ = (Set.preimage (Sym2.map (Subtype.val : Y → L))) ∘
        (fun e : Sym2 L → Bool ↦ {u : Sym2 L | e u = true}) := rfl
    have hmf : Measurable (fun e : Sym2 L → Bool ↦ {u : Sym2 L | e u = true}) :=
      MeasurableEquiv.setOfPred.measurable.comp
        (Measurable.of_eval fun u ↦ (measurable_of_countable (· = true)).comp
          (measurable_pi_apply u))
    dsimp only [ν₂]
    rw [hcomp, ← Measure.map_map (measurable_preimage_set _) hmf,
      map_trueSet_bernoulliHomMeasure_eq_setBernoulli (Sym2 L) ρ,
      map_preimage_setBernoulli_of_injective (Sym2.map.injective Subtype.val_injective)
        Set.univ ρ]
    rfl
  let E : Set ((Y → Fin s) × Set (Sym2 Y)) :=
    {z | (randomMultipartiteGraph z.1 z.2).CliqueFree s}
  have hpre_E : badBlockEvent P s Y = (fun ω : SampleSpace P L s ↦ (f₁ ω.1, f₂ ω.2)) ⁻¹' E := by
    ext ω
    simp only [mem_badBlockEvent_iff, Set.mem_preimage, Set.mem_ofPred_eq, E, f₁, f₂]
    rw [sampledSubgraph_induce_eq_randomMultipartiteGraph ω.1 ω.2 p Y hp]
  let F : (Y → Fin s) → Set (Set (Sym2 Y)) :=
    fun χ ↦ {S : Set (Sym2 Y) | (randomMultipartiteGraph χ S).CliqueFree s}
  have hE_union : E = ⋃ χ : Y → Fin s, ({χ} : Set (Y → Fin s)) ×ˢ F χ := by
    ext ⟨χ, S⟩; simp [E, F]
  have hm_sing : ∀ χ : Y → Fin s, MeasurableSet ({χ} : Set (Y → Fin s)) := fun χ ↦ by
    have hsing : ({χ} : Set (Y → Fin s)) = Set.univ.pi (fun l ↦ {χ l}) := by
      ext χ'; simp [funext_iff]
    rw [hsing]; exact MeasurableSet.univ_pi fun l ↦ measurableSet_singleton (χ l)
  have hm_rect : ∀ χ : Y → Fin s, MeasurableSet (({χ} : Set (Y → Fin s)) ×ˢ F χ) := fun χ ↦
    (hm_sing χ).prod (measurableSet_cliqueFree_randomMultipartiteGraph χ)
  have hmE : MeasurableSet E := hE_union ▸ MeasurableSet.iUnion hm_rect
  have hm_pair : Measurable (fun ω : SampleSpace P L s ↦ (f₁ ω.1, f₂ ω.2)) :=
    (hm₁.comp measurable_fst).prodMk (hm₂.comp measurable_snd)
  have hmap_real : (sampleMeasure P L s ρ).real (badBlockEvent P s Y) = (ν₁.prod ν₂).real E := by
    rw [hpre_E, ← map_measureReal_apply hm_pair hmE, map_pair_sampleMeasure hs_pos ρ hm₁ hm₂]
  have hdisj_rect : ((Finset.univ : Finset (Y → Fin s)) : Set (Y → Fin s)).PairwiseDisjoint
      (fun χ ↦ ({χ} : Set (Y → Fin s)) ×ˢ F χ) := by
    intro χ₁ _ χ₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨χ, _⟩ h₁ h₂
    exact hne (h₁.1.symm.trans h₂.1)
  have hE_bi : E = ⋃ χ ∈ (Finset.univ : Finset (Y → Fin s)), ({χ} : Set (Y → Fin s)) ×ˢ F χ := by
    rw [hE_union]; ext ⟨χ, S⟩; simp
  have hsum_eq : (sampleMeasure P L s ρ).real (badBlockEvent P s Y) =
      ∑ χ : Y → Fin s, ν₁.real {χ} * ν₂.real (F χ) := by
    rw [hmap_real, hE_bi, measureReal_biUnion_finset hdisj_rect (fun χ _ ↦ hm_rect χ)
      (fun _ _ ↦ measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]; rfl
  let Good : Finset (Y → Fin s) := Finset.univ.filter fun χ ↦
    ∀ c : Fin s, (b : ℝ) / (2 * s) ≤ (#(Finset.univ.filter fun l : Y ↦ χ l = c) : ℝ)
  let Bad : Finset (Y → Fin s) := Finset.univ.filter fun χ ↦
    ¬ ∀ c : Fin s, (b : ℝ) / (2 * s) ≤ (#(Finset.univ.filter fun l : Y ↦ χ l = c) : ℝ)
  have hsplit : ∑ χ : Y → Fin s, ν₁.real {χ} * ν₂.real (F χ) =
      (∑ χ ∈ Good, ν₁.real {χ} * ν₂.real (F χ)) +
        ∑ χ ∈ Bad, ν₁.real {χ} * ν₂.real (F χ) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
  have hcardY : Fintype.card Y = b := by rw [Fintype.card_coe, hYb]
  have hgood_sum : ∑ χ ∈ Good, ν₁.real {χ} * ν₂.real (F χ) ≤
      Real.exp (-((2 : ℝ) ^ (2 * s - 4) * b)) := by
    have hterm : ∀ χ ∈ Good, ν₁.real {χ} * ν₂.real (F χ) ≤
        ν₁.real {χ} * Real.exp (-((2 : ℝ) ^ (2 * s - 4) * b)) := fun χ hχ ↦ by
      have hclass : ∀ c : Fin s, (Fintype.card Y : ℝ) / (2 * s) ≤
          (Fintype.card {l : Y // χ l = c} : ℝ) := fun c ↦ by
        have hc := (Finset.mem_filter.mp hχ).2 c
        have hce : Fintype.card {l : Y // χ l = c} = #(Finset.univ.filter fun l : Y ↦ χ l = c) :=
          Fintype.card_of_subtype _ fun _ ↦ by simp
        rwa [hcardY, hce]
      have hjan := randomMultipartiteGraph_cliqueFree_prob_le_of_subset χ (Set.subset_univ _)
        hs (by simpa [hcardY] using hb) hclass (by simpa [hcardY] using hρ)
      rw [← hν₂_eq, hcardY] at hjan
      exact mul_le_mul_of_nonneg_left hjan measureReal_nonneg
    have hprob_le : ∑ χ ∈ Good, ν₁.real {χ} ≤ 1 := by
      calc
        ∑ χ ∈ Good, ν₁.real {χ} ≤ ∑ χ : Y → Fin s, ν₁.real {χ} :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ measureReal_nonneg
        _ = ν₁.real (⋃ χ ∈ (Finset.univ : Finset (Y → Fin s)), ({χ} : Set (Y → Fin s))) :=
          (measureReal_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
            (fun χ _ ↦ hm_sing χ) (fun _ _ ↦ measure_ne_top _ _)).symm
        _ = ν₁.real Set.univ := by congr 1; ext χ; simp
        _ = 1 := probReal_univ
    calc
      ∑ χ ∈ Good, ν₁.real {χ} * ν₂.real (F χ)
        ≤ (∑ χ ∈ Good, ν₁.real {χ}) * Real.exp (-((2 : ℝ) ^ (2 * s - 4) * b)) :=
          (Finset.sum_le_sum hterm).trans_eq (Finset.sum_mul Good (fun χ ↦ ν₁.real {χ}) _).symm
      _ ≤ 1 * Real.exp (-((2 : ℝ) ^ (2 * s - 4) * b)) :=
          mul_le_mul_of_nonneg_right hprob_le (Real.exp_pos _).le
      _ = Real.exp (-((2 : ℝ) ^ (2 * s - 4) * b)) := one_mul _
  have hbad_sum : ∑ χ ∈ Bad, ν₁.real {χ} * ν₂.real (F χ) ≤
      (s : ℝ) * Real.exp (-(b : ℝ) / (8 * s)) := by
    have hterm : ∑ χ ∈ Bad, ν₁.real {χ} * ν₂.real (F χ) ≤ ∑ χ ∈ Bad, ν₁.real {χ} :=
      Finset.sum_le_sum fun χ _ ↦ mul_le_of_le_one_right measureReal_nonneg
        (by rw [hν₂_eq]; exact measureReal_le_one)
    have hBad_eq : ∑ χ ∈ Bad, ν₁.real {χ} =
        ν₁.real {χ : Y → Fin s |
          ¬ ∀ c : Fin s, (b : ℝ) / (2 * s) ≤ (#(Finset.univ.filter fun l : Y ↦ χ l = c) : ℝ)} :=
      (measureReal_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
        (fun χ _ ↦ hm_sing χ) (fun _ _ ↦ measure_ne_top _ _)).symm.trans
        (by congr 1; ext χ; simp [Bad])
    exact (hterm.trans_eq hBad_eq).trans (badColoring_prob_le hs_pos p hYb)
  rw [hsum_eq, hsplit, add_comm]
  exact (add_le_add hbad_sum hgood_sum).trans (badBlock_numerical_combine hs hb)

/-- Factorization of `sampleMeasure P L s ρ` over finite intersections of events measurable in
pairwise disjoint coordinate blocks `blockSigma coordFun (S i)`. -/
theorem measureReal_biInter_of_disjoint_blockSigma {P L ι : Type*} [Fintype P] [Fintype L]
    {s : ℕ} (hs : 0 < s) (ρ : unitInterval) (J : Finset ι)
    (S : ι → Set ((P × L) ⊕ Sym2 L)) (A : ι → Set (SampleSpace P L s))
    (hA : ∀ i ∈ J,
      MeasurableSet[TauCeti.Probability.blockSigma (coordFun (P := P) (L := L) (s := s)) (S i)]
        (A i))
    (hS : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (S i) (S j)) :
    (sampleMeasure P L s ρ).real (⋂ i ∈ J, A i) =
      ∏ i ∈ J, (sampleMeasure P L s ρ).real (A i) := by
  classical
  let _ := isProbabilityMeasure_sampleMeasure P L hs ρ
  let D : Digraph J := ⊥
  let A' : J → Set (SampleSpace P L s) := fun i ↦ A i.1
  let S' : J → Set ((P × L) ⊕ Sym2 L) := fun i ↦ S i.1
  have hD : IsEventDependencyDigraph D A' (sampleMeasure P L s ρ) := by
    refine isEventDependencyDigraph_of_blockSigma measurable_coordFun
      (iIndepFun_coordFun P L hs ρ) S' (fun i ↦ hA i.1 i.2) fun i j hij hnd ↦ ?_
    exact False.elim (hnd (hS i.1 i.2 j.1 j.2 (Subtype.coe_ne_coe.mpr hij.symm)))
  have hprod : ∀ T : Finset J,
      (sampleMeasure P L s ρ) (⋂ i ∈ T, A' i) = ∏ i ∈ T, (sampleMeasure P L s ρ) (A' i) := by
    intro T
    induction T using Finset.induction with
    | empty => simp
    | @insert a T ha ih =>
      rw [Finset.set_biInter_insert, Finset.prod_insert ha, ← ih]
      have hm1 : MeasurableSet[MeasurableSpace.generateFrom {A' a}] (A' a) :=
        MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _)
      have hm2 : MeasurableSet[MeasurableSpace.generateFrom
          (A' '' {j : J | j ≠ a ∧ ¬ D.Adj a j})] (⋂ j ∈ T, A' j) := by
        refine Finset.measurableSet_biInter T fun j hj ↦
          MeasurableSpace.measurableSet_generateFrom ⟨j, ⟨fun h ↦ ha (h ▸ hj), ?_⟩, rfl⟩
        simp [D]
      exact (Indep_iff _ _ _).mp (hD.indep a) _ _ hm1 hm2
  have hT := hprod Finset.univ
  have hreal := congrArg ENNReal.toReal hT
  have hfin : ∀ i ∈ (Finset.univ : Finset J), (sampleMeasure P L s ρ) (A' i) ≠ ⊤ :=
    fun _ _ ↦ measure_ne_top _ _
  rw [ENNReal.toReal_prod] at hreal
  have hlhs : (⋂ i ∈ J, A i) = ⋂ i ∈ (Finset.univ : Finset J), A' i := by
    ext ω; simp [A']
  have hrhs : ∏ i ∈ J, (sampleMeasure P L s ρ).real (A i) =
      ∏ i ∈ (Finset.univ : Finset J), (sampleMeasure P L s ρ).real (A' i) :=
    (Finset.prod_coe_sort J fun i ↦ (sampleMeasure P L s ρ).real (A i)).symm
  rw [hlhs, hrhs]
  exact hreal

/-- **Bad line-set probability bound**: for `s ≥ 3`, `b ≥ 2 ^ (40 * s)`,
`ρ = (8 * s / b) ^ (2 / s)`, and any `X : Finset L`, the probability of `badSetEvent P s b X`
is at most `Real.exp (-(1 / (32 * s)) * ∑ p ∈ heavyPoints P X b, (concurrentLines X p).card)`. -/
theorem badSetEvent_prob_le {P L : Type*} [Membership P L] [PartialLinear P L]
    [Fintype P] [Fintype L] {s b : ℕ} (hs : 3 ≤ s) (hb : 2 ^ (40 * s) ≤ b)
    {ρ : unitInterval} (hρ : (ρ : ℝ) = (8 * (s : ℝ) / b) ^ ((2 : ℝ) / s)) (X : Finset L) :
    (sampleMeasure P L s ρ).real (badSetEvent P s b X) ≤
      Real.exp (-(1 / (32 * (s : ℝ))) *
        ∑ p ∈ heavyPoints P X b, ((concurrentLines X p).card : ℝ)) := by
  classical
  have hs_pos : 0 < s := by omega
  have hb1 : 1 ≤ b := le_trans (by exact_mod_cast Nat.one_le_two_pow) hb
  let J : Finset (Σ _ : P, Finset L) :=
    (heavyPoints P X b).sigma fun p ↦ disjointBlockFamily X p b
  let S : (Σ _ : P, Finset L) → Set ((P × L) ⊕ Sym2 L) := fun x ↦ blockCoordSupport P x.1 x.2
  let A : (Σ _ : P, Finset L) → Set (SampleSpace P L s) := fun x ↦ badBlockEvent P s x.2
  have hA_supp : ∀ x ∈ J,
      MeasurableSet[TauCeti.Probability.blockSigma (coordFun (P := P) (L := L) (s := s)) (S x)]
        (A x) := fun x hx ↦ by
    rcases Finset.mem_sigma.mp hx with ⟨_, hY⟩
    exact measurableSet_blockSigma_badBlockEvent fun _ hl ↦ mem_of_mem_disjointBlockFamily hY hl
  have hS_disj : ∀ x ∈ J, ∀ y ∈ J, x ≠ y → Disjoint (S x) (S y) := by
    intro x hx y hy hxy
    rcases Finset.mem_sigma.mp hx with ⟨_, hYx⟩
    rcases Finset.mem_sigma.mp hy with ⟨_, hYy⟩
    refine disjoint_blockCoordSupport
      (fun _ hl ↦ mem_of_mem_disjointBlockFamily hYx hl)
      (fun _ hl ↦ mem_of_mem_disjointBlockFamily hYy hl) fun hp ↦ ?_
    rcases x with ⟨px, Yx⟩
    rcases y with ⟨py, Yy⟩
    dsimp only at hp
    subst hp
    have hne : Yx ≠ Yy := fun h ↦ hxy (by subst h; rfl)
    exact disjoint_of_mem_disjointBlockFamily hYx hYy hne
  have hInter : badSetEvent P s b X = ⋂ x ∈ J, A x := by
    ext ω
    simp only [mem_badSetEvent_iff, mem_badPointEvent_iff, mem_badBlockEvent_iff, Set.mem_iInter,
      Finset.mem_sigma, J, A, Sigma.forall]
    exact ⟨fun h a b hab ↦ h a hab.1 b hab.2, fun h a ha b hb ↦ h a b ⟨ha, hb⟩⟩
  rw [hInter, measureReal_biInter_of_disjoint_blockSigma hs_pos ρ J S A hA_supp hS_disj]
  rw [Finset.prod_sigma]
  have hpoint : ∀ p ∈ heavyPoints P X b,
      ∏ Y ∈ disjointBlockFamily X p b, (sampleMeasure P L s ρ).real (badBlockEvent P s Y) ≤
        Real.exp (-((concurrentLines X p).card : ℝ) / (32 * s)) := fun p hp ↦ by
    have hfactor : ∀ Y ∈ disjointBlockFamily X p b,
        (sampleMeasure P L s ρ).real (badBlockEvent P s Y) ≤
          Real.exp (-(b : ℝ) / (16 * s)) := fun Y hY ↦
      badBlockEvent_prob_le hs hb hρ (card_of_mem_disjointBlockFamily hY)
        (fun _ hl ↦ mem_of_mem_disjointBlockFamily hY hl)
    have hprod_le :
        ∏ Y ∈ disjointBlockFamily X p b, (sampleMeasure P L s ρ).real (badBlockEvent P s Y) ≤
          ∏ _Y ∈ disjointBlockFamily X p b, Real.exp (-(b : ℝ) / (16 * s)) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) hfactor
    rw [Finset.prod_const, card_disjointBlockFamily hb1, ← Real.exp_nat_mul] at hprod_le
    refine hprod_le.trans (Real.exp_le_exp.mpr ?_)
    have hXp : b ≤ (concurrentLines X p).card := mem_heavyPoints_iff.mp hp
    have hq : 1 ≤ (concurrentLines X p).card / b := Nat.div_pos hXp hb1
    have hlt := Nat.mod_lt (concurrentLines X p).card hb1
    have hdiv := Nat.div_add_mod (concurrentLines X p).card b
    have hnat : (concurrentLines X p).card ≤ 2 * (b * ((concurrentLines X p).card / b)) := by
      have hmul : (concurrentLines X p).card % b < b * ((concurrentLines X p).card / b) := by
        calc
          (concurrentLines X p).card % b < b := hlt
          _ = b * 1 := (mul_one b).symm
          _ ≤ b * ((concurrentLines X p).card / b) := Nat.mul_le_mul_left b hq
      omega
    have hreal : ((concurrentLines X p).card : ℝ) ≤
        2 * ((b : ℝ) * (((concurrentLines X p).card / b : ℕ) : ℝ)) := by exact_mod_cast hnat
    have hs_pos_r : (0 : ℝ) < s := by exact_mod_cast hs_pos
    have hneg : (((concurrentLines X p).card / b : ℕ) : ℝ) * (-(b : ℝ) / (16 * s)) =
        -((b : ℝ) * (((concurrentLines X p).card / b : ℕ) : ℝ)) / (16 * s) := by ring
    rw [hneg]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc
    ∏ p ∈ heavyPoints P X b,
        ∏ Y ∈ disjointBlockFamily X p b, (sampleMeasure P L s ρ).real (badBlockEvent P s Y)
      ≤ ∏ p ∈ heavyPoints P X b, Real.exp (-((concurrentLines X p).card : ℝ) / (32 * s)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg) hpoint
    _ = Real.exp (∑ p ∈ heavyPoints P X b, -((concurrentLines X p).card : ℝ) / (32 * s)) :=
        (Real.exp_sum _ _).symm
    _ = Real.exp (-(1 / (32 * (s : ℝ))) *
          ∑ p ∈ heavyPoints P X b, ((concurrentLines X p).card : ℝ)) := by
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ by ring

/-- **Fan bad-event probability**: if `K : Finset L` has `K.card = s + 1` and induces a clique in
`intersectionGraph P L`, then `Pr(A_K) = ρ ^ choose (s + 1) 2`. -/
theorem badFanEvent_prob_eq {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    {s : ℕ} (hs : 0 < s) (ρ : unitInterval) {K : Finset L}
    (hK : (intersectionGraph P L).IsClique (K : Set L)) (hcard : K.card = s + 1) :
    (sampleMeasure P L s ρ).real (badFanEvent P s K) = (ρ : ℝ) ^ (s + 1).choose 2 := by
  let _ := isProbabilityMeasure_sampleMeasure P L hs ρ
  let ψ : SampleSpace P L s → Set (Sym2 L) := fun ω ↦ {u : Sym2 L | ω.2 u = true}
  have hm_edge : Measurable (fun e : Sym2 L → Bool ↦ {u : Sym2 L | e u = true}) :=
    MeasurableEquiv.setOfPred.measurable.comp
      (Measurable.of_eval fun u ↦ (measurable_of_countable (· = true)).comp (measurable_pi_apply u))
  have hmψ : Measurable ψ := hm_edge.comp measurable_snd
  have hmap : (sampleMeasure P L s ρ).map ψ = setBer((Set.univ : Set (Sym2 L)), ρ) := by
    have hcomp : ψ = (fun e : Sym2 L → Bool ↦ {u : Sym2 L | e u = true}) ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map hm_edge measurable_snd, map_snd_sampleMeasure P L hs ρ,
      map_trueSet_bernoulliHomMeasure_eq_setBernoulli]
  let T : Set (Set (Sym2 L)) := {S : Set (Sym2 L) | (offDiagSym2 K : Set (Sym2 L)) ⊆ S}
  have hpre : badFanEvent P s K = ψ ⁻¹' T := by
    ext ω
    simp only [mem_badFanEvent_iff, SimpleGraph.IsClique, Set.Pairwise, Finset.mem_coe,
      edgeSampledSubgraph_adj, T, ψ, Set.mem_preimage, Set.mem_ofPred_eq, Set.subset_def,
      mem_offDiagSym2_iff]
    constructor
    · rintro h u ⟨l₁, hl₁, l₂, hl₂, hne, rfl⟩
      exact (h hl₁ hl₂ hne).2
    · intro h l₁ hl₁ l₂ hl₂ hne
      exact ⟨hK hl₁ hl₂ hne, h s(l₁, l₂) ⟨l₁, hl₁, l₂, hl₂, hne, rfl⟩⟩
  rw [hpre, ← map_measureReal_apply hmψ (measurableSet_subset_finset (offDiagSym2 K)), hmap,
    setBernoulli_real_subset_finset ρ (Set.subset_univ _), card_offDiagSym2, hcard]

end ProbabilityBounds

end Papers.arxiv_2401_02548
