module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Carles Cardó, "A note on the probability of a groupoid having deficient sets", arXiv:2407.16766
(v1, 2024-07-23), https://arxiv.org/abs/2407.16766v1. Original paper copyright (c) 2024 Carles
Cardó,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Data.Nat.Factorial.Basic
public import Papers.arxiv_2407_16766.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm

/-!
# General Lower Bounds and Upper-Bound Constraints for Subset Exceedance

Formalization of Section 3's final claim (line 346) from
`anotedef.tex` (`arXiv:2407.16766v1`, 2024-07-23):
for every `s ≥ 2`, a random finite groupoid of order `n` has non-vanishing probability of admitting
an `s`-element subset of exceedance `ε ≥ s^2 - 2 * s`, both in the sharp exact-exceedance range
`s^2 - 2 * s ≤ ε ≤ s^2 - s` and for exceedance-at-most (`opExceedance op X ≤ ε`) for all
`ε ≥ s^2 - 2 * s`, together with the impossibility theorem when `ε > s^2 - s`.

## Main declarations

- `Papers.arxiv_2407_16766.opExceedance_le_sq_sub`,
  `Papers.arxiv_2407_16766.exceedance_le_sq_sub`:
  universal upper bound $|X \cdot X| - |X| \le |X|^2 - |X|$.
- `Papers.arxiv_2407_16766.probReal_exists_exceedance_eq_zero_of_gt`,
  `Papers.arxiv_2407_16766.tendsto_probReal_exists_exceedance_eq_zero_of_gt`,
  `Papers.arxiv_2407_16766.tendsto_probReal_exists_exceedance_two_three_eq_zero`:
  exact zero probability (and `s = 2`, `ε = 3` counterexample) when `ε > s^2 - s`.
- `Papers.arxiv_2407_16766.eventually_probReal_exists_exceedance_ge`,
  `Papers.arxiv_2407_16766.not_tendsto_probReal_exists_exceedance_eq_zero`:
  Paley-Zygmund lower bound `1 / (2 + s !)` for exact exceedance in `s^2 - 2 * s ≤ ε ≤ s^2 - s`,
  showing the limiting probability cannot tend to `0`.
- `Papers.arxiv_2407_16766.eventually_probReal_exists_exceedance_le`,
  `Papers.arxiv_2407_16766.not_tendsto_probReal_exists_exceedance_le_zero`:
  non-vanishing lower bound `1 / (2 + s !)` for `opExceedance op X ≤ ε` whenever
  `ε ≥ s^2 - 2 * s`.

## Source correspondence

Source file: `anotedef.tex` (`arXiv:2407.16766v1`):
- Section 3, lines 326--327: `Papers.arxiv_2407_16766.opExceedance_le_sq_sub`,
  `Papers.arxiv_2407_16766.exceedance_le_sq_sub`.
- Section 3, line 346 (exact exceedance, sharp range `s^2 - 2*s ≤ ε ≤ s^2 - s`):
  `Papers.arxiv_2407_16766.eventually_probReal_exists_exceedance_ge`,
  `Papers.arxiv_2407_16766.not_tendsto_probReal_exists_exceedance_eq_zero`.
- Section 3, line 346 (exceedance-at-most reading, all `ε ≥ s^2 - 2*s`):
  `Papers.arxiv_2407_16766.eventually_probReal_exists_exceedance_le`,
  `Papers.arxiv_2407_16766.not_tendsto_probReal_exists_exceedance_le_zero`.
- Section 3, line 346 (upper-bound erratum on exact exceedance):
  `Papers.arxiv_2407_16766.probReal_exists_exceedance_eq_zero_of_gt`,
  `Papers.arxiv_2407_16766.tendsto_probReal_exists_exceedance_eq_zero_of_gt`,
  `Papers.arxiv_2407_16766.tendsto_probReal_exists_exceedance_two_three_eq_zero`.

## Formalization Notes

Line 346 of `anotedef.tex` (`arXiv:2407.16766v1`, 2024-07-23) states
that the probability of a groupoid having an $s$-element subset with exceedance $\varepsilon \ge
s^2 - 2s$ ($s > 1$) is not null. Under the exact exceedance definition $|X \cdot X| = |X| +
\varepsilon$ (lines 326--327), we always have $|X \cdot X| \le |X|^2 = s^2$, so $\varepsilon \le
s^2 - s$; for $\varepsilon > s^2 - s$ (for instance $s = 2, \varepsilon = 3$), the probability is
identically $0$ for every finite order $n$. The non-vanishing claim holds verbatim for exact
exceedance throughout $s^2 - 2s \le \varepsilon \le s^2 - s$, and holds for all
$\varepsilon \ge s^2 - 2s$ under the "exceedance at most $\varepsilon$" reading (`opExceedance op
X ≤ ε`, matching line 341).
-/

@[expose] public section

namespace Papers.arxiv_2407_16766

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped Nat

/-! ### Universal upper bound and exact-exceedance impossibility above `s^2 - s` -/

/-- For any finite subset `X` and binary operation `op`, $|X \cdot X| \le |X|^2$, so the
exceedance satisfies `opExceedance op X ≤ (X.card : ℤ) ^ 2 - X.card`. -/
theorem opExceedance_le_sq_sub {A : Type*} [DecidableEq A] (op : A → A → A) (X : Finset A) :
    opExceedance op X ≤ (X.card : ℤ) ^ 2 - (X.card : ℤ) := by
  rw [opExceedance_def]
  have him : opImage op X = (X ×ˢ X).image fun p ↦ op p.1 p.2 := by
    ext z
    simp only [mem_opImage_iff, Finset.mem_image, Finset.mem_product, Prod.exists]
    tauto
  have hcard : (opImage op X).card ≤ X.card ^ 2 := by
    rw [him]
    exact Finset.card_image_le.trans_eq (by rw [Finset.card_product, sq])
  have hcardZ : ((opImage op X).card : ℤ) ≤ (X.card : ℤ) ^ 2 := by
    exact_mod_cast hcard
  omega

/-- For any finite subset `X` of a groupoid `[Mul A]`,
`exceedance X ≤ (X.card : ℤ) ^ 2 - X.card`. -/
theorem exceedance_le_sq_sub {A : Type*} [DecidableEq A] [Mul A] (X : Finset A) :
    exceedance X ≤ (X.card : ℤ) ^ 2 - (X.card : ℤ) := by
  rw [exceedance_eq_opExceedance]
  exact opExceedance_le_sq_sub _ X

/-- If `(s : ℤ) ^ 2 - s < ε`, then no labelled groupoid of order `n` admits an `s`-element
subset with exact exceedance `ε`, so the probability is `0`. -/
theorem probReal_exists_exceedance_eq_zero_of_gt {s : ℕ} (n : ℕ) {ε : ℤ}
    (hε : (s : ℤ) ^ 2 - (s : ℤ) < ε) :
    (uniformGroupoidMeasure n).real
        {op | ∃ X : Finset (Fin n), X.card = s ∧ opExceedance op X = ε} = 0 := by
  have hempty :
      {op : Fin n → Fin n → Fin n |
        ∃ X : Finset (Fin n), X.card = s ∧ opExceedance op X = ε} = ∅ := by
    ext op
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro X hX heq
    have hle := opExceedance_le_sq_sub op X
    rw [hX] at hle
    omega
  rw [hempty, measureReal_empty]

/-- For `(s : ℤ) ^ 2 - s < ε`, the limiting probability of a random groupoid having an
`s`-element subset of exact exceedance `ε` is `0`. -/
theorem tendsto_probReal_exists_exceedance_eq_zero_of_gt {s : ℕ} {ε : ℤ}
    (hε : (s : ℤ) ^ 2 - (s : ℤ) < ε) :
    Tendsto (fun n : ℕ ↦ (uniformGroupoidMeasure n).real
        {op | ∃ X : Finset (Fin n), X.card = s ∧ opExceedance op X = ε})
      atTop (𝓝 0) := by
  simp_rw [probReal_exists_exceedance_eq_zero_of_gt _ hε]
  exact tendsto_const_nhds

/-- For `s = 2` and `ε = 3`, we have `1 < s` and `(s : ℤ) ^ 2 - 2 * s ≤ ε`, yet the limiting
probability of having a 2-element subset of exact exceedance `3` is `0`. -/
theorem tendsto_probReal_exists_exceedance_two_three_eq_zero :
    Tendsto (fun n : ℕ ↦ (uniformGroupoidMeasure n).real
        {op | ∃ X : Finset (Fin n), X.card = 2 ∧ opExceedance op X = 3})
      atTop (𝓝 0) :=
  tendsto_probReal_exists_exceedance_eq_zero_of_gt (s := 2) (ε := 3) (by decide)

/-! ### Cycle-plus-chord cell family and second-moment combinatorial lemmas -/

private def cycleNext {s : ℕ} (hs : 0 < s) (i : Fin s) : Fin s :=
  ⟨(i.1 + 1) % s, Nat.mod_lt _ hs⟩

private lemma cycleNext_iterate_val {s : ℕ} (hs : 0 < s) (i : Fin s) :
    ∀ k : ℕ, ((cycleNext hs)^[k] i).1 = (i.1 + k) % s
  | 0 => by simp [Nat.mod_eq_of_lt i.2]
  | k + 1 => by
    rw [Function.iterate_succ_apply', cycleNext]
    dsimp only
    rw [cycleNext_iterate_val hs i k, Nat.mod_add_mod, Nat.add_assoc]

private lemma exists_cycleNext_notMem {s : ℕ} (hs : 0 < s) {Y : Finset (Fin s)}
    (hYne : Y.Nonempty) (hYuniv : Y ≠ Finset.univ) :
    ∃ i ∈ Y, cycleNext hs i ∉ Y := by
  by_contra! hclosed
  obtain ⟨y₀, hy₀⟩ := hYne
  have hiter : ∀ k : ℕ, (cycleNext hs)^[k] y₀ ∈ Y := by
    intro k
    induction k with
    | zero => exact hy₀
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hclosed _ ih
  apply hYuniv
  rw [Finset.eq_univ_iff_forall]
  intro z
  let k := z.1 + s - y₀.1
  have hval : ((cycleNext hs)^[k] y₀).1 = z.1 := by
    rw [cycleNext_iterate_val hs y₀ k]
    have hk : y₀.1 + k = z.1 + s := by omega
    rw [hk, Nat.add_mod_right, Nat.mod_eq_of_lt z.2]
  have heq : (cycleNext hs)^[k] y₀ = z := Fin.ext hval
  exact heq ▸ hiter k

private def cycleEdgeCells {s : ℕ} (hs : 0 < s) : Finset (Fin s × Fin s) :=
  Finset.univ.image fun i : Fin s ↦ (i, cycleNext hs i)

private def chordCell {s : ℕ} (hs : 2 ≤ s) : Fin s × Fin s :=
  (⟨0, by omega⟩, ⟨2 % s, Nat.mod_lt _ (by omega)⟩)

private def cycleChordCells {s : ℕ} (hs : 2 ≤ s) : Finset (Fin s × Fin s) :=
  insert (chordCell hs) (cycleEdgeCells (by omega))

private lemma chordCell_notMem_cycleEdgeCells {s : ℕ} (hs : 2 ≤ s) :
    chordCell hs ∉ cycleEdgeCells (by omega) := by
  intro hmem
  rw [cycleEdgeCells, Finset.mem_image] at hmem
  obtain ⟨i, -, hi⟩ := hmem
  have h1 : i.1 = 0 := congrArg (fun p : Fin s × Fin s ↦ p.1.1) hi
  have h2 : (i.1 + 1) % s = 2 % s := congrArg (fun p : Fin s × Fin s ↦ p.2.1) hi
  rw [h1, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < s)] at h2
  rcases (by omega : s = 2 ∨ 3 ≤ s) with rfl | hs3
  · norm_num at h2
  · rw [Nat.mod_eq_of_lt (by omega : 2 < s)] at h2
    omega

private lemma card_cycleChordCells {s : ℕ} (hs : 2 ≤ s) :
    (cycleChordCells hs).card = s + 1 := by
  rw [cycleChordCells, Finset.card_insert_of_notMem (chordCell_notMem_cycleEdgeCells hs),
    cycleEdgeCells, Finset.card_image_of_injective _ (fun i j hij ↦
      Fin.ext (congrArg (fun p : Fin s × Fin s ↦ p.1.1) hij)),
    Finset.card_univ, Fintype.card_fin]

private lemma card_inter_cycleChordCells_le {s : ℕ} (hs : 2 ≤ s) {Y : Finset (Fin s)}
    (hY : Y ≠ Finset.univ) {B : Finset (Fin s × Fin s)} (hB : B ⊆ cycleChordCells hs) :
    ((Y ×ˢ Y) ∩ B).card ≤ Y.card := by
  rcases Y.eq_empty_or_nonempty with rfl | hYne
  · simp
  · obtain ⟨i₀, hi₀, hnext⟩ := exists_cycleNext_notMem (by omega : 0 < s) hYne hY
    have hcycleSub : (Y ×ˢ Y) ∩ cycleEdgeCells (by omega) ⊆
        (Y.erase i₀).image fun i : Fin s ↦ (i, cycleNext (by omega) i) := by
      intro p hp
      rw [Finset.mem_inter, Finset.mem_product, cycleEdgeCells, Finset.mem_image] at hp
      obtain ⟨⟨hp1, hp2⟩, i, -, rfl⟩ := hp
      refine Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨fun hEq ↦ ?_, hp1⟩, rfl⟩
      subst hEq
      exact hnext hp2
    have hcycleCard : ((Y ×ˢ Y) ∩ cycleEdgeCells (by omega)).card ≤ Y.card - 1 := by
      refine (Finset.card_le_card hcycleSub).trans (Finset.card_image_le.trans ?_)
      rw [Finset.card_erase_of_mem hi₀]
    have hsub : (Y ×ˢ Y) ∩ B ⊆ insert (chordCell hs) ((Y ×ˢ Y) ∩ cycleEdgeCells (by omega)) := by
      intro p hp
      rw [Finset.mem_inter] at hp
      have hpC : p ∈ cycleChordCells hs := hB hp.2
      rw [cycleChordCells, Finset.mem_insert] at hpC
      rcases hpC with rfl | hpE
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hp.1, hpE⟩)
    calc
      ((Y ×ˢ Y) ∩ B).card
          ≤ (insert (chordCell hs) ((Y ×ˢ Y) ∩ cycleEdgeCells (by omega))).card :=
        Finset.card_le_card hsub
      _ ≤ ((Y ×ˢ Y) ∩ cycleEdgeCells (by omega)).card + 1 := Finset.card_insert_le _ _
      _ ≤ (Y.card - 1) + 1 := Nat.add_le_add_right hcycleCard 1
      _ = Y.card := Nat.sub_add_cancel hYne.card_pos

private def HasCyclePattern {s n : ℕ} (op : Fin n → Fin n → Fin n)
    (x : Fin s ↪ Fin n) (B : Finset (Fin s × Fin s)) : Prop :=
  ∃ v₀ : Fin n,
    (∀ p ∈ B, op (x p.1) (x p.2) = v₀) ∧
    (∀ p ∉ B, op (x p.1) (x p.2) ≠ v₀) ∧
    (∀ p ∉ B, ∀ q ∉ B, op (x p.1) (x p.2) = op (x q.1) (x q.2) → p = q)

private lemma card_opImage_of_hasCyclePattern {s n : ℕ} {op : Fin n → Fin n → Fin n}
    {x : Fin s ↪ Fin n} {B : Finset (Fin s × Fin s)} (hBne : B.Nonempty)
    (hpat : HasCyclePattern op x B) :
    (opImage op (Finset.univ.image x)).card = s ^ 2 - B.card + 1 := by
  classical
  let f : Fin s × Fin s → Fin n := fun p ↦ op (x p.1) (x p.2)
  have him : opImage op (Finset.univ.image x) = Finset.univ.image f := by
    ext z
    simp only [mem_opImage_iff, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists, f]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      exact ⟨i, j, rfl⟩
    · rintro ⟨i, j, rfl⟩
      exact ⟨x i, ⟨i, rfl⟩, x j, ⟨j, rfl⟩, rfl⟩
  obtain ⟨v₀, hvB, hvOut, hinj⟩ := hpat
  have hsplit : Finset.univ.image f = insert v₀ ((Finset.univ \ B).image f) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, Finset.mem_sdiff, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨p, rfl⟩
      by_cases hp : p ∈ B
      · exact Or.inl (hvB p hp)
      · exact Or.inr ⟨p, hp, rfl⟩
    · rintro (rfl | ⟨p, -, rfl⟩)
      · obtain ⟨p₀, hp₀⟩ := hBne
        exact ⟨p₀, hvB p₀ hp₀⟩
      · exact ⟨p, rfl⟩
  have hvNot : v₀ ∉ (Finset.univ \ B).image f := by
    rintro hmem
    rw [Finset.mem_image] at hmem
    obtain ⟨p, hp, hfp⟩ := hmem
    rw [Finset.mem_sdiff] at hp
    exact hvOut p hp.2 hfp
  have hInjOn : Set.InjOn f ↑(Finset.univ \ B) := by
    intro p hp q hq heq
    rw [Finset.mem_coe, Finset.mem_sdiff] at hp hq
    exact hinj p hp.2 q hq.2 heq
  rw [him, hsplit, Finset.card_insert_of_notMem hvNot, Finset.card_image_of_injOn hInjOn,
    Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, sq]

private lemma opExceedance_of_hasCyclePattern {s n : ℕ} {op : Fin n → Fin n → Fin n}
    {x : Fin s ↪ Fin n} {B : Finset (Fin s × Fin s)} (hBne : B.Nonempty)
    {ε : ℤ} (hm : ((s : ℤ) ^ 2 - (B.card : ℤ) + 1 : ℤ) = (s : ℤ) + ε)
    (hBcard : B.card ≤ s ^ 2) (hpat : HasCyclePattern op x B) :
    opExceedance op (Finset.univ.image x) = ε := by
  rw [opExceedance_def, Finset.card_image_of_injective _ x.injective, Finset.card_univ,
    Fintype.card_fin, card_opImage_of_hasCyclePattern hBne hpat]
  have hsub : ((s ^ 2 - B.card : ℕ) : ℤ) = (s : ℤ) ^ 2 - (B.card : ℤ) := by
    zify [hBcard]
  omega

private def cellOf {s n : ℕ} (x : Fin s ↪ Fin n) : (Fin s × Fin s) ↪ (Fin n × Fin n) where
  toFun p := (x p.1, x p.2)
  inj' _ _ h := Prod.ext (x.injective (Prod.ext_iff.mp h).1) (x.injective (Prod.ext_iff.mp h).2)

private lemma cellOf_apply {s n : ℕ} (x : Fin s ↪ Fin n) (p : Fin s × Fin s) :
    cellOf x p = (x p.1, x p.2) :=
  rfl

private def cellSet {s n : ℕ} (x : Fin s ↪ Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.image (cellOf x)

private lemma card_cellSet {s n : ℕ} (x : Fin s ↪ Fin n) : (cellSet x).card = s ^ 2 := by
  rw [cellSet, Finset.card_image_of_injective _ (cellOf x).injective, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, sq]

private lemma mem_cellSet_pair {s n : ℕ} (x : Fin s ↪ Fin n) (p : Fin s × Fin s) :
    (x p.1, x p.2) ∈ cellSet x :=
  Finset.mem_image_of_mem (cellOf x) (Finset.mem_univ p)

private noncomputable def invCell {s n : ℕ} (x : Fin s ↪ Fin n) (q : Fin n × Fin n)
    (hq : q ∈ cellSet x) : Fin s × Fin s := by
  classical
  have hq' : q ∈ Finset.univ.image (cellOf x) := hq
  exact (Finset.mem_image.mp hq').choose

private lemma cellOf_invCell {s n : ℕ} (x : Fin s ↪ Fin n) {q : Fin n × Fin n}
    (hq : q ∈ cellSet x) : cellOf x (invCell x q hq) = q := by
  classical
  have hq' : q ∈ Finset.univ.image (cellOf x) := hq
  exact (Finset.mem_image.mp hq').choose_spec.2

private lemma invCell_pair {s n : ℕ} (x : Fin s ↪ Fin n) (p : Fin s × Fin s)
    (hp : (x p.1, x p.2) ∈ cellSet x) : invCell x (x p.1, x p.2) hp = p :=
  (cellOf x).injective (cellOf_invCell x hp)

private noncomputable def patternToEmb {s n : ℕ} {op : Fin n → Fin n → Fin n}
    {x : Fin s ↪ Fin n} {B : Finset (Fin s × Fin s)} (hBne : B.Nonempty)
    (hpat : HasCyclePattern op x B) :
    (Unit ⊕ {p : Fin s × Fin s // p ∉ B}) ↪ Fin n where
  toFun := Sum.elim (fun _ ↦ op (x hBne.choose.1) (x hBne.choose.2))
    fun p ↦ op (x p.1.1) (x p.1.2)
  inj' := by
    obtain ⟨v₀, hvB, hvOut, hinj⟩ := hpat
    have hv0 : op (x hBne.choose.1) (x hBne.choose.2) = v₀ := hvB _ hBne.choose_spec
    rintro (a | p) (b | q) hab
    · rfl
    · simp only [Sum.elim_inl, Sum.elim_inr, hv0] at hab
      exact absurd hab.symm (hvOut q.1 q.2)
    · simp only [Sum.elim_inr, Sum.elim_inl, hv0] at hab
      exact absurd hab (hvOut p.1 p.2)
    · simp only [Sum.elim_inr] at hab
      exact congrArg Sum.inr (Subtype.ext (hinj p.1 p.2 q.1 q.2 hab))

private lemma patternToEmb_inl {s n : ℕ} {op : Fin n → Fin n → Fin n}
    {x : Fin s ↪ Fin n} {B : Finset (Fin s × Fin s)} (hBne : B.Nonempty)
    (hpat : HasCyclePattern op x B) (u : Unit) :
    patternToEmb hBne hpat (Sum.inl u) = op (x hBne.choose.1) (x hBne.choose.2) :=
  rfl

private lemma patternToEmb_inr {s n : ℕ} {op : Fin n → Fin n → Fin n}
    {x : Fin s ↪ Fin n} {B : Finset (Fin s × Fin s)} (hBne : B.Nonempty)
    (hpat : HasCyclePattern op x B) (p : {p : Fin s × Fin s // p ∉ B}) :
    patternToEmb hBne hpat (Sum.inr p) = op (x p.1.1) (x p.1.2) :=
  rfl

private lemma eq_on_cellSet_of_patternToEmb_eq {s n : ℕ} {op op' : Fin n → Fin n → Fin n}
    {x : Fin s ↪ Fin n} {B : Finset (Fin s × Fin s)} (hBne : B.Nonempty)
    (hpat : HasCyclePattern op x B) (hpat' : HasCyclePattern op' x B)
    (hg : patternToEmb hBne hpat = patternToEmb hBne hpat')
    {a b : Fin n} (hab : (a, b) ∈ cellSet x) : op a b = op' a b := by
  let p := invCell x (a, b) hab
  have hp : (x p.1, x p.2) = (a, b) := cellOf_invCell x hab
  have ha : x p.1 = a := congrArg Prod.fst hp
  have hb : x p.2 = b := congrArg Prod.snd hp
  rw [← ha, ← hb]
  by_cases hpB : p ∈ B
  · have h0 : op (x hBne.choose.1) (x hBne.choose.2) =
        op' (x hBne.choose.1) (x hBne.choose.2) := by
      simpa [patternToEmb_inl] using DFunLike.congr_fun hg (Sum.inl ())
    obtain ⟨v₀, hvB, -⟩ := hpat
    obtain ⟨v₀', hvB', -⟩ := hpat'
    rw [hvB p hpB, ← hvB _ hBne.choose_spec, h0, hvB' _ hBne.choose_spec, ← hvB' p hpB]
  · simpa [patternToEmb_inr] using DFunLike.congr_fun hg (Sum.inr ⟨p, hpB⟩)

private lemma card_unit_sum_sdiff {s : ℕ} (B : Finset (Fin s × Fin s)) :
    Fintype.card (Unit ⊕ {p : Fin s × Fin s // p ∉ B}) = s ^ 2 - B.card + 1 := by
  rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_subtype_compl,
    Fintype.card_prod, Fintype.card_fin, ← sq, Fintype.card_coe, add_comm]

private lemma card_compl_union_cellSet {s n k : ℕ} {x₁ x₂ : Fin s ↪ Fin n}
    (hcard : (cellSet x₁ ∪ cellSet x₂).card = k) :
    Fintype.card {q : Fin n × Fin n // q ∉ cellSet x₁ ∪ cellSet x₂} = n ^ 2 - k := by
  rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin, ← sq,
    Fintype.card_coe, hcard]

private lemma card_filter_hasCyclePattern {s n : ℕ}
    (x : Fin s ↪ Fin n) {B : Finset (Fin s × Fin s)} (hBne : B.Nonempty)
    [DecidablePred (fun op : Fin n → Fin n → Fin n ↦ HasCyclePattern op x B)] :
    #{op : Fin n → Fin n → Fin n | HasCyclePattern op x B} =
      n.descFactorial (s ^ 2 - B.card + 1) * n ^ (n ^ 2 - s ^ 2) := by
  classical
  let α := Unit ⊕ {p : Fin s × Fin s // p ∉ B}
  have hout : Fintype.card {q : Fin n × Fin n // q ∉ cellSet x} = n ^ 2 - s ^ 2 := by
    rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin, ← sq,
      Fintype.card_coe, card_cellSet]
  let invOp (r : (α ↪ Fin n) × ({q : Fin n × Fin n // q ∉ cellSet x} → Fin n)) :
      Fin n → Fin n → Fin n := fun a b ↦
    if h : (a, b) ∈ cellSet x then
      let p := invCell x (a, b) h
      if hp : p ∈ B then r.1 (Sum.inl ()) else r.1 (Sum.inr ⟨p, hp⟩)
    else r.2 ⟨(a, b), h⟩
  have hinvOp_pair (r : (α ↪ Fin n) × ({q : Fin n × Fin n // q ∉ cellSet x} → Fin n))
      (p : Fin s × Fin s) :
      invOp r (x p.1) (x p.2) =
        if hp : p ∈ B then r.1 (Sum.inl ()) else r.1 (Sum.inr ⟨p, hp⟩) := by
    dsimp only [invOp]
    simp only [mem_cellSet_pair x p, ↓reduceDIte, invCell_pair x p]
  have hinvOp_pat (r : (α ↪ Fin n) × ({q : Fin n × Fin n // q ∉ cellSet x} → Fin n)) :
      HasCyclePattern (invOp r) x B := by
    refine ⟨r.1 (Sum.inl ()), fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp q hq hEq ↦ ?_⟩
    · simp only [hinvOp_pair r p, hp, ↓reduceDIte]
    · simp only [hinvOp_pair r p, hp, ↓reduceDIte]
      exact fun hEq ↦ Sum.inr_ne_inl (r.1.injective hEq)
    · simp only [hinvOp_pair r p, hp, ↓reduceDIte, hinvOp_pair r q, hq] at hEq
      exact congrArg Subtype.val (Sum.inr.inj (r.1.injective hEq))
  let e : {op : Fin n → Fin n → Fin n // HasCyclePattern op x B} ≃
      (α ↪ Fin n) × ({q : Fin n × Fin n // q ∉ cellSet x} → Fin n) :=
    { toFun := fun op ↦ (patternToEmb hBne op.2, fun q ↦ op.1 q.1.1 q.1.2)
      invFun := fun r ↦ ⟨invOp r, hinvOp_pat r⟩
      left_inv := by
        rintro ⟨op, hop⟩
        refine Subtype.ext (funext fun a ↦ funext fun b ↦ ?_)
        dsimp only [invOp]
        split_ifs with h hpB
        · obtain ⟨v₀, hvB, -⟩ := hop
          let p := invCell x (a, b) h
          have hp : (x p.1, x p.2) = (a, b) := cellOf_invCell x h
          have ha : x p.1 = a := congrArg Prod.fst hp
          have hb : x p.2 = b := congrArg Prod.snd hp
          rw [patternToEmb_inl, hvB _ hBne.choose_spec, ← hvB p hpB, ha, hb]
        · let p := invCell x (a, b) h
          have hp : (x p.1, x p.2) = (a, b) := cellOf_invCell x h
          have ha : x p.1 = a := congrArg Prod.fst hp
          have hb : x p.2 = b := congrArg Prod.snd hp
          rw [patternToEmb_inr]
          exact congrArg₂ op ha hb
        · rfl
      right_inv := fun r ↦ by
        refine Prod.ext (DFunLike.ext _ _ fun k ↦ ?_) (funext fun q ↦ ?_)
        · cases k with
          | inl u =>
            rcases u with ⟨⟩
            change invOp r (x hBne.choose.1) (x hBne.choose.2) = r.1 (Sum.inl ())
            rw [hinvOp_pair]; simp only [hBne.choose_spec, ↓reduceDIte]
          | inr p =>
            change invOp r (x p.1.1) (x p.1.2) = r.1 (Sum.inr p)
            rw [hinvOp_pair]; simp only [p.2, ↓reduceDIte]
        · dsimp only [invOp]; simp only [q.2, ↓reduceDIte] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod, Fintype.card_embedding_eq,
    Fintype.card_fin, card_unit_sum_sdiff B, Fintype.card_fun, Fintype.card_fin, hout]

private noncomputable def countHasCyclePattern (s n : ℕ) (B : Finset (Fin s × Fin s))
    (op : Fin n → Fin n → Fin n) : ℕ := by
  classical
  exact #{x : Fin s ↪ Fin n | HasCyclePattern op x B}

private lemma sum_countHasCyclePattern {s n : ℕ}
    {B : Finset (Fin s × Fin s)} (hBne : B.Nonempty) :
    ∑ op : Fin n → Fin n → Fin n, countHasCyclePattern s n B op =
      n.descFactorial s * n.descFactorial (s ^ 2 - B.card + 1) * n ^ (n ^ 2 - s ^ 2) := by
  classical
  simp_rw [countHasCyclePattern, Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ x : Fin s ↪ Fin n,
      (∑ op : Fin n → Fin n → Fin n, if HasCyclePattern op x B then 1 else 0) =
        n.descFactorial (s ^ 2 - B.card + 1) * n ^ (n ^ 2 - s ^ 2) := by
    intro x
    rw [← Finset.card_filter]
    exact card_filter_hasCyclePattern x hBne
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq,
    Fintype.card_fin, smul_eq_mul, mul_assoc]

private noncomputable def interCard {s n : ℕ} (x₁ x₂ : Fin s ↪ Fin n) : ℕ := by
  classical
  exact (Finset.univ.image x₁ ∩ Finset.univ.image x₂).card

private lemma interCard_le {s n : ℕ} (x₁ x₂ : Fin s ↪ Fin n) :
    interCard x₁ x₂ ≤ s := by
  classical
  calc
    (Finset.univ.image x₁ ∩ Finset.univ.image x₂).card
        ≤ (Finset.univ.image x₁).card := Finset.card_le_card Finset.inter_subset_left
    _ = s := by
      rw [Finset.card_image_of_injective _ x₁.injective, Finset.card_univ, Fintype.card_fin]

private lemma orderEmbOfFin_congr {α : Type*} [LinearOrder α] {s₁ s₂ : Finset α} {k : ℕ}
    (hs : s₁ = s₂) (h₁ : s₁.card = k) (h₂ : s₂.card = k) (i : Fin k) :
    s₁.orderEmbOfFin h₁ i = s₂.orderEmbOfFin h₂ i := by
  subst hs; rfl

private lemma card_pairs_interCard_eq {s n r : ℕ} (hr : r ≤ s) :
    #{p : (Fin s ↪ Fin n) × (Fin s ↪ Fin n) | interCard p.1 p.2 = r} ≤
      s.choose r * s ^ r * n ^ (2 * s - r) := by
  classical
  let hitSet (p : (Fin s ↪ Fin n) × (Fin s ↪ Fin n)) : Finset (Fin s) :=
    Finset.univ.filter fun j ↦ p.2 j ∈ Finset.univ.image p.1
  have hhit_img (p : (Fin s ↪ Fin n) × (Fin s ↪ Fin n)) :
      (hitSet p).image p.2 = Finset.univ.image p.1 ∩ Finset.univ.image p.2 := by
    ext a
    simp only [hitSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_inter]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨hj, j, rfl⟩
    · rintro ⟨ha1, j, rfl⟩
      exact ⟨j, ha1, rfl⟩
  have hhit_card (p : (Fin s ↪ Fin n) × (Fin s ↪ Fin n)) :
      (hitSet p).card = interCard p.1 p.2 := by
    rw [interCard, ← hhit_img p, Finset.card_image_of_injective _ p.2.injective]
  have hcomp_card (I : Finset (Fin s)) (hIc : I.card = r) :
      (Finset.univ \ I).card = s - r := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hIc]
  let T := (Finset.univ : Finset (Fin s)).powersetCard r ×
    (Fin s → Fin n) × (Fin r → Fin s) × (Fin (s - r) → Fin n)
  let phi : {p : (Fin s ↪ Fin n) × (Fin s ↪ Fin n) // interCard p.1 p.2 = r} → T := fun p ↦
    let I := hitSet p.1
    have hIc : I.card = r := (hhit_card p.1).trans p.2
    let e₂ := (Finset.univ \ I).orderEmbOfFin (hcomp_card I hIc)
    let g : Fin r → Fin s := fun k ↦
      (Finset.mem_image.mp (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem I hIc k)).2).choose
    (⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hIc⟩⟩, p.1.1, g, fun k ↦ p.1.2 (e₂ k))
  have hphi_inj : Function.Injective phi := by
    rintro ⟨⟨x₁, x₂⟩, hp⟩ ⟨⟨y₁, y₂⟩, hq⟩ heq
    have hI : hitSet (x₁, x₂) = hitSet (y₁, y₂) := congrArg (fun t : T ↦ t.1.1) heq
    have hf1 : x₁ = y₁ := DFunLike.ext x₁ y₁ (congr_fun (congrArg (fun t : T ↦ t.2.1) heq))
    have hg : (phi ⟨(x₁, x₂), hp⟩).2.2.1 = (phi ⟨(y₁, y₂), hq⟩).2.2.1 :=
      congrArg (fun t : T ↦ t.2.2.1) heq
    have hh : (phi ⟨(x₁, x₂), hp⟩).2.2.2 = (phi ⟨(y₁, y₂), hq⟩).2.2.2 :=
      congrArg (fun t : T ↦ t.2.2.2) heq
    have hcx : (hitSet (x₁, x₂)).card = r := (hhit_card _).trans hp
    have hcy : (hitSet (y₁, y₂)).card = r := (hhit_card _).trans hq
    refine Subtype.ext (Prod.ext hf1 (DFunLike.ext x₂ y₂ fun j ↦ ?_))
    by_cases hj : j ∈ hitSet (x₁, x₂)
    · have hjimg : j ∈ Finset.image ((hitSet (x₁, x₂)).orderEmbOfFin hcx) Finset.univ := by
        rwa [Finset.image_orderEmbOfFin_univ]
      obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hjimg
      have hky : (hitSet (y₁, y₂)).orderEmbOfFin hcy k = j :=
        (orderEmbOfFin_congr hI.symm hcy hcx k).trans hk
      have hx_spec : x₁ ((phi ⟨(x₁, x₂), hp⟩).2.2.1 k) =
          x₂ ((hitSet (x₁, x₂)).orderEmbOfFin hcx k) :=
        (Finset.mem_image.mp (Finset.mem_filter.mp
          (Finset.orderEmbOfFin_mem (hitSet (x₁, x₂)) hcx k)).2).choose_spec.2
      have hy_spec : y₁ ((phi ⟨(y₁, y₂), hq⟩).2.2.1 k) =
          y₂ ((hitSet (y₁, y₂)).orderEmbOfFin hcy k) :=
        (Finset.mem_image.mp (Finset.mem_filter.mp
          (Finset.orderEmbOfFin_mem (hitSet (y₁, y₂)) hcy k)).2).choose_spec.2
      have hxj : x₂ j = x₁ ((phi ⟨(x₁, x₂), hp⟩).2.2.1 k) := hk ▸ hx_spec.symm
      have hyj : y₂ j = y₁ ((phi ⟨(y₁, y₂), hq⟩).2.2.1 k) := hky ▸ hy_spec.symm
      rw [hxj, hyj, hg, hf1]
    · have hjcomp : j ∈ Finset.univ \ hitSet (x₁, x₂) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩
      have hjimg : j ∈ Finset.image
          ((Finset.univ \ hitSet (x₁, x₂)).orderEmbOfFin (hcomp_card _ hcx)) Finset.univ := by
        rwa [Finset.image_orderEmbOfFin_univ]
      obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hjimg
      have hky : (Finset.univ \ hitSet (y₁, y₂)).orderEmbOfFin (hcomp_card _ hcy) k = j :=
        (orderEmbOfFin_congr (congrArg (Finset.univ \ ·) hI).symm
          (hcomp_card _ hcy) (hcomp_card _ hcx) k).trans hk
      have hxj : x₂ j = (phi ⟨(x₁, x₂), hp⟩).2.2.2 k := by dsimp only [phi]; rw [hk]
      have hyj : y₂ j = (phi ⟨(y₁, y₂), hq⟩).2.2.2 k := by dsimp only [phi]; rw [hky]
      rw [hxj, hyj, hh]
  have hcard_T : Fintype.card T = s.choose r * s ^ r * n ^ (2 * s - r) := by
    simp only [T, Fintype.card_prod, Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    have hexp : s + (s - r) = 2 * s - r := by omega
    calc
      s.choose r * (n ^ s * (s ^ r * n ^ (s - r)))
          = s.choose r * s ^ r * (n ^ s * n ^ (s - r)) := by ring
      _ = s.choose r * s ^ r * n ^ (2 * s - r) := by rw [← pow_add, hexp]
  rw [← Fintype.card_subtype]
  exact (Fintype.card_le_of_injective phi hphi_inj).trans_eq hcard_T

private lemma card_filter_hasCyclePattern_and_disjoint {s n : ℕ}
    {x₁ x₂ : Fin s ↪ Fin n} (hdisj : interCard x₁ x₂ = 0)
    {B : Finset (Fin s × Fin s)} (hBne : B.Nonempty)
    [DecidablePred (fun op : Fin n → Fin n → Fin n ↦
      HasCyclePattern op x₁ B ∧ HasCyclePattern op x₂ B)] :
    #{op : Fin n → Fin n → Fin n | HasCyclePattern op x₁ B ∧ HasCyclePattern op x₂ B} ≤
      (n.descFactorial (s ^ 2 - B.card + 1)) ^ 2 * n ^ (n ^ 2 - 2 * s ^ 2) := by
  classical
  have hSdisj : Disjoint (cellSet x₁) (cellSet x₂) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    rw [cellSet, Finset.mem_image] at hq1 hq2
    obtain ⟨p₁, -, hp1⟩ := hq1
    obtain ⟨p₂, -, hp2⟩ := hq2
    have hqfst : x₁ p₁.1 = x₂ p₂.1 := congrArg Prod.fst (hp1.trans hp2.symm)
    have hmem : x₁ p₁.1 ∈ Finset.univ.image x₁ ∩ Finset.univ.image x₂ :=
      Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
        hqfst ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    rw [Finset.card_eq_zero.mp hdisj] at hmem
    simp at hmem
  have hSunion : (cellSet x₁ ∪ cellSet x₂).card = 2 * s ^ 2 := by
    rw [Finset.card_union_of_disjoint hSdisj, card_cellSet, card_cellSet, two_mul]
  let α := Unit ⊕ {p : Fin s × Fin s // p ∉ B}
  have hout := card_compl_union_cellSet hSunion
  let phi : {op : Fin n → Fin n → Fin n // HasCyclePattern op x₁ B ∧ HasCyclePattern op x₂ B} →
      (α ↪ Fin n) × (α ↪ Fin n) × ({q : Fin n × Fin n // q ∉ cellSet x₁ ∪ cellSet x₂} → Fin n) :=
    fun op ↦ (patternToEmb hBne op.2.1, patternToEmb hBne op.2.2, fun q ↦ op.1 q.1.1 q.1.2)
  have hphi_inj : Function.Injective phi := by
    rintro ⟨op, hop1, hop2⟩ ⟨op', hop1', hop2'⟩ heq
    refine Subtype.ext (funext fun a ↦ funext fun b ↦ ?_)
    dsimp only
    by_cases h1 : (a, b) ∈ cellSet x₁
    · exact eq_on_cellSet_of_patternToEmb_eq hBne hop1 hop1' (congrArg Prod.fst heq) h1
    · by_cases h2 : (a, b) ∈ cellSet x₂
      · exact eq_on_cellSet_of_patternToEmb_eq hBne hop2 hop2'
          (congrArg (fun t ↦ t.2.1) heq) h2
      · exact congr_fun (congrArg (fun t ↦ t.2.2) heq) ⟨(a, b), by simp [h1, h2]⟩
  rw [← Fintype.card_subtype]
  refine (Fintype.card_le_of_injective phi hphi_inj).trans_eq ?_
  simp only [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fun, Fintype.card_fin,
    α, card_unit_sum_sdiff B, hout]
  ring

private lemma eq_outside_of_mem_sdiff_and_const {s n : ℕ}
    {op op' : Fin n → Fin n → Fin n} {x₁ x₂ : Fin s ↪ Fin n}
    {B T : Finset (Fin s × Fin s)} (hBne : B.Nonempty)
    (hop1 : HasCyclePattern op x₁ B) (hop1' : HasCyclePattern op' x₁ B)
    (hop2 : HasCyclePattern op x₂ B) (hop2' : HasCyclePattern op' x₂ B)
    (hg1 : patternToEmb hBne hop1 = patternToEmb hBne hop1')
    (hT_mem : ∀ p : Fin s × Fin s, p ∈ T ↔ cellOf x₂ p ∈ cellSet x₁)
    (hUT_eq : (fun p : {p : Fin s × Fin s // p ∈ (Finset.univ \ B) \ T} ↦
        op (x₂ p.1.1) (x₂ p.1.2)) =
      fun p ↦ op' (x₂ p.1.1) (x₂ p.1.2))
    (hout_eq : (fun q : {q : Fin n × Fin n // q ∉ cellSet x₁ ∪ cellSet x₂} ↦
        op q.1.1 q.1.2) =
      fun q ↦ op' q.1.1 q.1.2)
    {p₀ : Fin s × Fin s} (hp₀B : p₀ ∈ B)
    (hp₀_eq : op (x₂ p₀.1) (x₂ p₀.2) = op' (x₂ p₀.1) (x₂ p₀.2))
    (a b : Fin n) : op a b = op' a b := by
  by_cases h1 : (a, b) ∈ cellSet x₁
  · exact eq_on_cellSet_of_patternToEmb_eq hBne hop1 hop1' hg1 h1
  · by_cases h2 : (a, b) ∈ cellSet x₂
    · let p := invCell x₂ (a, b) h2
      have hp_eq : (x₂ p.1, x₂ p.2) = (a, b) := cellOf_invCell x₂ h2
      have ha : x₂ p.1 = a := congrArg Prod.fst hp_eq
      have hb : x₂ p.2 = b := congrArg Prod.snd hp_eq
      have hp_notT : p ∉ T := fun hpT ↦ h1 (hp_eq ▸ (hT_mem p).mp hpT)
      rw [← ha, ← hb]
      by_cases hpB : p ∈ B
      · obtain ⟨v₂, hv₂, -⟩ := hop2
        obtain ⟨v₂', hv₂', -⟩ := hop2'
        rw [hv₂ p hpB, ← hv₂ p₀ hp₀B, hp₀_eq, hv₂' p₀ hp₀B, ← hv₂' p hpB]
      · exact congr_fun hUT_eq
          ⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpB⟩, hp_notT⟩⟩
    · exact congr_fun hout_eq ⟨(a, b), by simp [h1, h2]⟩

private lemma card_filter_hasCyclePattern_and_interCard_nonempty {s n r : ℕ} (hs : 2 ≤ s)
    (hr1 : 1 ≤ r) (hrs : r < s) (hn : s ^ 2 ≤ n)
    {x₁ x₂ : Fin s ↪ Fin n}
    {B : Finset (Fin s × Fin s)} (hB : B ⊆ cycleChordCells hs) (hBne : B.Nonempty)
    (hBcard : B.card ≤ s ^ 2)
    (hS_union_card : (cellSet x₁ ∪ cellSet x₂).card = 2 * s ^ 2 - r ^ 2)
    {Y₂ : Finset (Fin s)} (hY₂_card : Y₂.card = r)
    (hT_mem : ∀ p : Fin s × Fin s, p ∈ Y₂ ×ˢ Y₂ ↔ cellOf x₂ p ∈ cellSet x₁)
    (hTB : ((Y₂ ×ˢ Y₂) ∩ B).Nonempty)
    [DecidablePred (fun op : Fin n → Fin n → Fin n ↦
      HasCyclePattern op x₁ B ∧ HasCyclePattern op x₂ B)] :
    #{op : Fin n → Fin n → Fin n | HasCyclePattern op x₁ B ∧ HasCyclePattern op x₂ B} ≤
      n ^ (s ^ 2 - B.card + 1) * n ^ ((s ^ 2 - B.card + 1) - (r ^ 2 - r + 1)) *
        n ^ (n ^ 2 - (2 * s ^ 2 - r ^ 2)) := by
  classical
  have hn_pos : 0 < n := by nlinarith
  let m := s ^ 2 - B.card + 1
  let T := Y₂ ×ˢ Y₂
  let U := (Finset.univ : Finset (Fin s × Fin s)) \ B
  have hT_card : T.card = r ^ 2 := by rw [Finset.card_product, hY₂_card, sq]
  have hU_card : U.card = m - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, ← sq]; omega
  have hTB_card : (T ∩ B).card ≤ r := by
    rcases (by omega : r = 1 ∨ 2 ≤ r) with rfl | hr2
    · exact (Finset.card_le_card Finset.inter_subset_left).trans_eq (by rw [hT_card]; norm_num)
    · have hYne : Y₂ ≠ Finset.univ := fun heq ↦ by
        have hc : Y₂.card = s := by rw [heq, Finset.card_univ, Fintype.card_fin]
        omega
      exact (card_inter_cycleChordCells_le hs hYne hB).trans_eq hY₂_card
  obtain ⟨p₀, hp₀⟩ := hTB
  have hp₀T : p₀ ∈ T := (Finset.mem_inter.mp hp₀).1
  have hp₀B : p₀ ∈ B := (Finset.mem_inter.mp hp₀).2
  have hUT_card : (U \ T).card ≤ m - (r ^ 2 - r + 1) := by
    have hsub : U ∩ T = T \ (T ∩ B) := by
      ext p; simp only [U, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
    have hUint : (U ∩ T).card = T.card - (T ∩ B).card := by
      rw [hsub, Finset.card_sdiff_of_subset Finset.inter_subset_left]
    have hUT_sdiff : (U \ T).card = U.card - (U ∩ T).card := by
      rw [← Finset.card_sdiff_add_card_inter U T]; omega
    have hr2_le : r ≤ r ^ 2 := by nlinarith
    rw [hUT_sdiff, hU_card, hUint, hT_card]; omega
  let α := Unit ⊕ {p : Fin s × Fin s // p ∉ B}
  let phi : {op : Fin n → Fin n → Fin n // HasCyclePattern op x₁ B ∧ HasCyclePattern op x₂ B} →
      (α ↪ Fin n) × ({p : Fin s × Fin s // p ∈ U \ T} → Fin n) ×
        ({q : Fin n × Fin n // q ∉ cellSet x₁ ∪ cellSet x₂} → Fin n) :=
    fun op ↦ (patternToEmb hBne op.2.1, fun p ↦ op.1 (x₂ p.1.1) (x₂ p.1.2),
      fun q ↦ op.1 q.1.1 q.1.2)
  have hphi_inj : Function.Injective phi := by
    rintro ⟨op, hop1, hop2⟩ ⟨op', hop1', hop2'⟩ heq
    refine Subtype.ext (funext fun a ↦ funext fun b ↦ ?_)
    dsimp only
    have hg1 : patternToEmb hBne hop1 = patternToEmb hBne hop1' := congrArg Prod.fst heq
    exact eq_outside_of_mem_sdiff_and_const hBne hop1 hop1' hop2 hop2' hg1 hT_mem
      (congrArg (fun t ↦ t.2.1) heq) (congrArg (fun t ↦ t.2.2) heq) hp₀B
      (eq_on_cellSet_of_patternToEmb_eq hBne hop1 hop1' hg1 ((hT_mem p₀).mp hp₀T)) a b
  rw [← Fintype.card_subtype]
  refine (Fintype.card_le_of_injective phi hphi_inj).trans ?_
  simp only [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fun, Fintype.card_coe,
    Fintype.card_fin, α, card_unit_sum_sdiff B, card_compl_union_cellSet hS_union_card, ← mul_assoc]
  gcongr
  exact Nat.descFactorial_le_pow n m

private lemma card_filter_hasCyclePattern_and_interCard_empty {s n r : ℕ}
    (hr1 : 1 ≤ r) (hn_pos : 0 < n)
    {x₁ x₂ : Fin s ↪ Fin n}
    {B : Finset (Fin s × Fin s)} (hBne : B.Nonempty) (hBcard : B.card ≤ s ^ 2)
    (hS_union_card : (cellSet x₁ ∪ cellSet x₂).card = 2 * s ^ 2 - r ^ 2)
    {Y₂ : Finset (Fin s)} (hY₂_card : Y₂.card = r)
    (hT_mem : ∀ p : Fin s × Fin s, p ∈ Y₂ ×ˢ Y₂ ↔ cellOf x₂ p ∈ cellSet x₁)
    (hTB : ¬ ((Y₂ ×ˢ Y₂) ∩ B).Nonempty)
    [DecidablePred (fun op : Fin n → Fin n → Fin n ↦
      HasCyclePattern op x₁ B ∧ HasCyclePattern op x₂ B)] :
    #{op : Fin n → Fin n → Fin n | HasCyclePattern op x₁ B ∧ HasCyclePattern op x₂ B} ≤
      n ^ (s ^ 2 - B.card + 1) * n ^ ((s ^ 2 - B.card + 1) - (r ^ 2 - r + 1)) *
        n ^ (n ^ 2 - (2 * s ^ 2 - r ^ 2)) := by
  classical
  let m := s ^ 2 - B.card + 1
  let T := Y₂ ×ˢ Y₂
  let U := (Finset.univ : Finset (Fin s × Fin s)) \ B
  have hT_card : T.card = r ^ 2 := by rw [Finset.card_product, hY₂_card, sq]
  have hU_card : U.card = m - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, ← sq]; omega
  have hT_sub_U : T ⊆ U := fun p hp ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hpB ↦ hTB ⟨p, Finset.mem_inter.mpr ⟨hp, hpB⟩⟩⟩
  have hUT_card : (U \ T).card = m - 1 - r ^ 2 := by
    rw [Finset.card_sdiff_of_subset hT_sub_U, hU_card, hT_card]
  have hT_le_U : r ^ 2 ≤ m - 1 := by
    simpa [hT_card, hU_card] using Finset.card_le_card hT_sub_U
  let α := Unit ⊕ {p : Fin s × Fin s // p ∉ B}
  let p₀ := hBne.choose
  let phi : {op : Fin n → Fin n → Fin n // HasCyclePattern op x₁ B ∧ HasCyclePattern op x₂ B} →
      (α ↪ Fin n) × Fin n × ({p : Fin s × Fin s // p ∈ U \ T} → Fin n) ×
        ({q : Fin n × Fin n // q ∉ cellSet x₁ ∪ cellSet x₂} → Fin n) :=
    fun op ↦ (patternToEmb hBne op.2.1, op.1 (x₂ p₀.1) (x₂ p₀.2),
      fun p ↦ op.1 (x₂ p.1.1) (x₂ p.1.2), fun q ↦ op.1 q.1.1 q.1.2)
  have hphi_inj : Function.Injective phi := by
    rintro ⟨op, hop1, hop2⟩ ⟨op', hop1', hop2'⟩ heq
    refine Subtype.ext (funext fun a ↦ funext fun b ↦ ?_)
    dsimp only
    exact eq_outside_of_mem_sdiff_and_const hBne hop1 hop1' hop2 hop2'
      (congrArg Prod.fst heq) hT_mem (congrArg (fun t ↦ t.2.2.1) heq)
      (congrArg (fun t ↦ t.2.2.2) heq) hBne.choose_spec (congrArg (fun t ↦ t.2.1) heq) a b
  rw [← Fintype.card_subtype]
  refine (Fintype.card_le_of_injective phi hphi_inj).trans ?_
  simp only [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fun, Fintype.card_coe,
    Fintype.card_fin, α, card_unit_sum_sdiff B, card_compl_union_cellSet hS_union_card, hUT_card]
  have hpow_le : n * n ^ (m - 1 - r ^ 2) ≤ n ^ (m - (r ^ 2 - r + 1)) := by
    have hr2_le : r ≤ r ^ 2 := by nlinarith
    have hexp : 1 + (m - 1 - r ^ 2) ≤ m - (r ^ 2 - r + 1) := by omega
    calc
      n * n ^ (m - 1 - r ^ 2) = n ^ (1 + (m - 1 - r ^ 2)) := by ring
      _ ≤ n ^ (m - (r ^ 2 - r + 1)) := Nat.pow_le_pow_right hn_pos hexp
  calc
    n.descFactorial m * (n * (n ^ (m - 1 - r ^ 2) * n ^ (n ^ 2 - (2 * s ^ 2 - r ^ 2))))
        = n.descFactorial m * (n * n ^ (m - 1 - r ^ 2)) * n ^ (n ^ 2 - (2 * s ^ 2 - r ^ 2)) :=
      by ring
    _ ≤ n ^ m * n ^ (m - (r ^ 2 - r + 1)) * n ^ (n ^ 2 - (2 * s ^ 2 - r ^ 2)) := by
      gcongr
      exact Nat.descFactorial_le_pow n m

private lemma card_filter_hasCyclePattern_and_interCard {s n r : ℕ} (hs : 2 ≤ s)
    (hr1 : 1 ≤ r) (hrs : r < s) (hn : s ^ 2 ≤ n)
    {x₁ x₂ : Fin s ↪ Fin n} (hinter : interCard x₁ x₂ = r)
    {B : Finset (Fin s × Fin s)} (hB : B ⊆ cycleChordCells hs) (hBne : B.Nonempty)
    (hBcard : B.card ≤ s ^ 2)
    [DecidablePred (fun op : Fin n → Fin n → Fin n ↦
      HasCyclePattern op x₁ B ∧ HasCyclePattern op x₂ B)] :
    #{op : Fin n → Fin n → Fin n | HasCyclePattern op x₁ B ∧ HasCyclePattern op x₂ B} ≤
      n ^ (s ^ 2 - B.card + 1) * n ^ ((s ^ 2 - B.card + 1) - (r ^ 2 - r + 1)) *
        n ^ (n ^ 2 - (2 * s ^ 2 - r ^ 2)) := by
  classical
  have hn_pos : 0 < n := by nlinarith
  let X₁ := Finset.univ.image x₁
  let X₂ := Finset.univ.image x₂
  let Y₂ : Finset (Fin s) := Finset.univ.filter fun j ↦ x₂ j ∈ X₁
  have hY₂_img : Y₂.image x₂ = X₁ ∩ X₂ := by
    ext a
    simp only [Y₂, X₁, X₂, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_inter]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨hj, j, rfl⟩
    · rintro ⟨ha1, j, rfl⟩
      exact ⟨j, ha1, rfl⟩
  have hY₂_card : Y₂.card = r := by
    rw [← Finset.card_image_of_injective Y₂ x₂.injective, hY₂_img]; exact hinter
  have hT_mem (p : Fin s × Fin s) : p ∈ Y₂ ×ˢ Y₂ ↔ cellOf x₂ p ∈ cellSet x₁ := by
    simp only [Finset.mem_product, Y₂, Finset.mem_filter, Finset.mem_univ, true_and,
      cellSet, Finset.mem_image, cellOf_apply, X₁, Prod.exists, Prod.ext_iff]
    exact ⟨fun ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩ ↦ ⟨i₁, j₁, hi₁, hj₁⟩,
      fun ⟨i₁, j₁, hi₁, hj₁⟩ ↦ ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩⟩
  have hS_inter : cellSet x₁ ∩ cellSet x₂ = (Y₂ ×ˢ Y₂).image (cellOf x₂) := by
    ext q
    simp only [Finset.mem_inter, Finset.mem_image]
    constructor
    · rintro ⟨hq1, hq2⟩
      rw [cellSet, Finset.mem_image] at hq2
      obtain ⟨p, -, hp⟩ := hq2
      exact ⟨p, (hT_mem p).mpr (hp ▸ hq1), hp⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(hT_mem p).mp hp, mem_cellSet_pair x₂ p⟩
  have hS_inter_card : (cellSet x₁ ∩ cellSet x₂).card = r ^ 2 := by
    rw [hS_inter, Finset.card_image_of_injective _ (cellOf x₂).injective, Finset.card_product,
      hY₂_card, sq]
  have hS_union_card : (cellSet x₁ ∪ cellSet x₂).card = 2 * s ^ 2 - r ^ 2 := by
    have hadd := Finset.card_union_add_card_inter (cellSet x₁) (cellSet x₂)
    rw [card_cellSet, card_cellSet, hS_inter_card] at hadd; omega
  by_cases hTB : ((Y₂ ×ˢ Y₂) ∩ B).Nonempty
  · exact card_filter_hasCyclePattern_and_interCard_nonempty hs hr1 hrs hn hB hBne hBcard
      hS_union_card hY₂_card hT_mem hTB
  · exact card_filter_hasCyclePattern_and_interCard_empty hr1 hn_pos hBne hBcard
      hS_union_card hY₂_card hT_mem hTB

private lemma card_filter_image_eq {s n : ℕ} (x₁ : Fin s ↪ Fin n) :
    #{x₂ : Fin s ↪ Fin n | Finset.univ.image x₂ = Finset.univ.image x₁} ≤ s ! := by
  classical
  let getIdx (x₂ : Fin s ↪ Fin n) (hx₂ : Finset.univ.image x₂ = Finset.univ.image x₁)
      (i : Fin s) : Fin s :=
    (Finset.mem_image.mp (by
      rw [← hx₂]; exact Finset.mem_image_of_mem x₂ (Finset.mem_univ i))).choose
  have hgetIdx_spec (x₂ : Fin s ↪ Fin n) (hx₂ : Finset.univ.image x₂ = Finset.univ.image x₁)
      (i : Fin s) : x₁ (getIdx x₂ hx₂ i) = x₂ i :=
    (Finset.mem_image.mp (by
      rw [← hx₂]; exact Finset.mem_image_of_mem x₂ (Finset.mem_univ i))).choose_spec.2
  let phi : {x₂ : Fin s ↪ Fin n // Finset.univ.image x₂ = Finset.univ.image x₁} →
      Equiv.Perm (Fin s) := fun x₂ ↦
    let f : Fin s → Fin s := getIdx x₂.1 x₂.2
    have hf_inj : Function.Injective f := fun i j hij ↦ by
      dsimp only [f] at hij
      exact x₂.1.injective (by rw [← hgetIdx_spec x₂.1 x₂.2 i, ← hgetIdx_spec x₂.1 x₂.2 j, hij])
    Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hphi_inj : Function.Injective phi := by
    rintro ⟨x₂, hx₂⟩ ⟨y₂, hy₂⟩ heq
    refine Subtype.ext (DFunLike.ext x₂ y₂ fun i ↦ ?_)
    have h1 : x₁ ((phi ⟨x₂, hx₂⟩) i) = x₂ i := hgetIdx_spec x₂ hx₂ i
    have h2 : x₁ ((phi ⟨y₂, hy₂⟩) i) = y₂ i := hgetIdx_spec y₂ hy₂ i
    rw [← h1, ← h2, heq]
  rw [← Fintype.card_subtype]
  exact (Fintype.card_le_of_injective phi hphi_inj).trans_eq (by simp [Fintype.card_perm])

private noncomputable def countHasCyclePatternPair {s n : ℕ} (B : Finset (Fin s × Fin s))
    (x₁ x₂ : Fin s ↪ Fin n) : ℕ := by
  classical
  exact #{op : Fin n → Fin n → Fin n | HasCyclePattern op x₁ B ∧ HasCyclePattern op x₂ B}

private lemma countHasCyclePatternPair_eq_card {s n : ℕ} (B : Finset (Fin s × Fin s))
    (x₁ x₂ : Fin s ↪ Fin n)
    [DecidablePred (fun op : Fin n → Fin n → Fin n ↦
      HasCyclePattern op x₁ B ∧ HasCyclePattern op x₂ B)] :
    countHasCyclePatternPair B x₁ x₂ =
      #{op : Fin n → Fin n → Fin n | HasCyclePattern op x₁ B ∧ HasCyclePattern op x₂ B} := by
  classical
  simp only [countHasCyclePatternPair]
  congr 1
  ext op
  simp

private lemma sum_sq_countHasCyclePattern_eq_fiberwise {s n : ℕ} (hs : 1 ≤ s)
    (B : Finset (Fin s × Fin s)) :
    ∑ op : Fin n → Fin n → Fin n, (countHasCyclePattern s n B op) ^ 2 =
      (∑ p ∈ (Finset.univ : Finset ((Fin s ↪ Fin n) × (Fin s ↪ Fin n))).filter
          (fun p ↦ interCard p.1 p.2 = 0),
        countHasCyclePatternPair B p.1 p.2) +
      (∑ r ∈ Finset.Ico 1 s,
        ∑ p ∈ (Finset.univ : Finset ((Fin s ↪ Fin n) × (Fin s ↪ Fin n))).filter
            (fun p ↦ interCard p.1 p.2 = r),
          countHasCyclePatternPair B p.1 p.2) +
      (∑ p ∈ (Finset.univ : Finset ((Fin s ↪ Fin n) × (Fin s ↪ Fin n))).filter
          (fun p ↦ interCard p.1 p.2 = s),
        countHasCyclePatternPair B p.1 p.2) := by
  classical
  let P := (Fin s ↪ Fin n) × (Fin s ↪ Fin n)
  let cOp (p : P) : ℕ := countHasCyclePatternPair B p.1 p.2
  have hsum_sq : ∑ op : Fin n → Fin n → Fin n, (countHasCyclePattern s n B op) ^ 2 =
      ∑ p : P, cOp p := by
    have hsq : ∀ op : Fin n → Fin n → Fin n,
        (countHasCyclePattern s n B op) ^ 2 =
          ∑ x₁ : Fin s ↪ Fin n, ∑ x₂ : Fin s ↪ Fin n,
            if HasCyclePattern op x₁ B ∧ HasCyclePattern op x₂ B then 1 else 0 := by
      intro op
      rw [countHasCyclePattern, Finset.card_filter, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ ?_
      by_cases h1 : HasCyclePattern op x₁ B <;> by_cases h2 : HasCyclePattern op x₂ B <;>
        simp [h1, h2]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    have hcomm : (∑ x₁ : Fin s ↪ Fin n, ∑ op : Fin n → Fin n → Fin n, ∑ x₂ : Fin s ↪ Fin n,
        if HasCyclePattern op x₁ B ∧ HasCyclePattern op x₂ B then 1 else 0) =
        ∑ x₁ : Fin s ↪ Fin n, ∑ x₂ : Fin s ↪ Fin n, countHasCyclePatternPair B x₁ x₂ := by
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      rw [← Finset.card_filter, ← countHasCyclePatternPair_eq_card]
    rw [hcomm, ← Fintype.sum_prod_type']
  have hfib : (∑ p : P, cOp p) =
      ∑ r ∈ Finset.range (s + 1),
        ∑ p ∈ (Finset.univ : Finset P).filter (fun p ↦ interCard p.1 p.2 = r), cOp p := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun p _ ↦ ?_) _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (interCard_le p.1 p.2))
  rw [hsum_sq, hfib, Finset.sum_range_succ]
  have hsplit : Finset.range s = insert 0 (Finset.Ico 1 s) := by
    ext r
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]

private lemma sum_fiber_zero_le {s n m : ℕ}
    {B : Finset (Fin s × Fin s)} (hBne : B.Nonempty) (hm_eq : s ^ 2 - B.card + 1 = m) :
    (∑ p ∈ (Finset.univ : Finset ((Fin s ↪ Fin n) × (Fin s ↪ Fin n))).filter
        (fun p ↦ interCard p.1 p.2 = 0), countHasCyclePatternPair B p.1 p.2) ≤
      (n.descFactorial s * n.descFactorial m) ^ 2 * n ^ (n ^ 2 - 2 * s ^ 2) := by
  classical
  have hterm : ∀ p ∈ (Finset.univ : Finset ((Fin s ↪ Fin n) × (Fin s ↪ Fin n))).filter
      (fun p ↦ interCard p.1 p.2 = 0),
      countHasCyclePatternPair B p.1 p.2 ≤
        (n.descFactorial m) ^ 2 * n ^ (n ^ 2 - 2 * s ^ 2) := by
    intro p hp
    have hp0 : interCard p.1 p.2 = 0 := (Finset.mem_filter.mp hp).2
    rw [countHasCyclePatternPair_eq_card]
    simpa [hm_eq] using card_filter_hasCyclePattern_and_disjoint hp0 hBne
  have hle1 := (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, smul_eq_mul])
  have hcnt : #{p : (Fin s ↪ Fin n) × (Fin s ↪ Fin n) | interCard p.1 p.2 = 0} ≤
      (n.descFactorial s) ^ 2 := by
    refine (Finset.card_filter_le _ _).trans_eq ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fin,
      ← sq]
  calc
    (∑ p ∈ (Finset.univ : Finset ((Fin s ↪ Fin n) × (Fin s ↪ Fin n))).filter
        (fun p ↦ interCard p.1 p.2 = 0), countHasCyclePatternPair B p.1 p.2)
        ≤ #{p : (Fin s ↪ Fin n) × (Fin s ↪ Fin n) | interCard p.1 p.2 = 0} *
            ((n.descFactorial m) ^ 2 * n ^ (n ^ 2 - 2 * s ^ 2)) := hle1
    _ ≤ (n.descFactorial s) ^ 2 * ((n.descFactorial m) ^ 2 * n ^ (n ^ 2 - 2 * s ^ 2)) :=
      Nat.mul_le_mul_right _ hcnt
    _ = (n.descFactorial s * n.descFactorial m) ^ 2 * n ^ (n ^ 2 - 2 * s ^ 2) := by ring

private lemma sum_fiber_mid_le {s n m : ℕ} (hs : 2 ≤ s) (hn : s ^ 2 ≤ n)
    (hm_lo : s ^ 2 - s ≤ m) (hm_hi : m ≤ s ^ 2)
    {B : Finset (Fin s × Fin s)} (hB : B ⊆ cycleChordCells hs) (hBne : B.Nonempty)
    (hB_le : B.card ≤ s ^ 2) (hm_eq : s ^ 2 - B.card + 1 = m) :
    (∑ r ∈ Finset.Ico 1 s,
      ∑ p ∈ (Finset.univ : Finset ((Fin s ↪ Fin n) × (Fin s ↪ Fin n))).filter
          (fun p ↦ interCard p.1 p.2 = r),
        countHasCyclePatternPair B p.1 p.2) ≤
      (∑ r ∈ Finset.Ico 1 s, s.choose r * s ^ r) *
        n ^ (n ^ 2 + 2 * (s - (s ^ 2 - m)) - 1) := by
  classical
  have hs2_le_n2 : 2 * s ^ 2 ≤ n ^ 2 := by
    have h2s2 : 2 ≤ s ^ 2 := by nlinarith
    have hsq : (s ^ 2) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn 2
    nlinarith
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun r hr ↦ ?_
  rw [Finset.mem_Ico] at hr
  have hr1 : 1 ≤ r := hr.1
  have hrs : r < s := hr.2
  have hterm : ∀ p ∈ (Finset.univ : Finset ((Fin s ↪ Fin n) × (Fin s ↪ Fin n))).filter
      (fun p ↦ interCard p.1 p.2 = r),
      countHasCyclePatternPair B p.1 p.2 ≤
        n ^ m * n ^ (m - (r ^ 2 - r + 1)) * n ^ (n ^ 2 - (2 * s ^ 2 - r ^ 2)) := by
    intro p hp
    have hpr : interCard p.1 p.2 = r := (Finset.mem_filter.mp hp).2
    rw [countHasCyclePatternPair_eq_card]
    simpa [hm_eq] using card_filter_hasCyclePattern_and_interCard hs hr1 hrs hn hpr hB hBne hB_le
  have hle1 := (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, smul_eq_mul])
  have hcnt := card_pairs_interCard_eq (n := n) hrs.le
  have hr_sq : r ≤ r ^ 2 := by nlinarith
  have hr_bound : r ^ 2 - r + 1 ≤ m := by
    have h1 : (r - 1) * r ≤ (s - 2) * (s - 1) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : r ^ 2 - r = (r - 1) * r := by zify [hr_sq, hr1]; ring
    have hs_le_sq : s ≤ s ^ 2 := by nlinarith
    have h3 : (s - 2) * (s - 1) + 1 ≤ s ^ 2 - s := by
      zify [hs_le_sq, show 2 ≤ s from hs, show 1 ≤ s from by omega]; nlinarith
    omega
  have hr2_le_s2 : r ^ 2 ≤ 2 * s ^ 2 := by nlinarith
  have hsub_le_n2 : 2 * s ^ 2 - r ^ 2 ≤ n ^ 2 := by omega
  have hexp : 2 * s - r + m + (m - (r ^ 2 - r + 1)) + (n ^ 2 - (2 * s ^ 2 - r ^ 2)) =
      n ^ 2 + 2 * (s - (s ^ 2 - m)) - 1 := by
    have hcs : s ^ 2 - m ≤ s := by omega
    have h1 : 1 ≤ n ^ 2 + 2 * (s - (s ^ 2 - m)) := by omega
    zify [show r ≤ 2 * s by omega, hr_sq, hr_bound, hr2_le_s2, hsub_le_n2, hm_hi, hcs, h1]
    ring
  calc
    ∑ p ∈ (Finset.univ : Finset ((Fin s ↪ Fin n) × (Fin s ↪ Fin n))).filter
        (fun p ↦ interCard p.1 p.2 = r), countHasCyclePatternPair B p.1 p.2
        ≤ #{p : (Fin s ↪ Fin n) × (Fin s ↪ Fin n) | interCard p.1 p.2 = r} *
            (n ^ m * n ^ (m - (r ^ 2 - r + 1)) * n ^ (n ^ 2 - (2 * s ^ 2 - r ^ 2))) := hle1
    _ ≤ (s.choose r * s ^ r * n ^ (2 * s - r)) *
          (n ^ m * n ^ (m - (r ^ 2 - r + 1)) * n ^ (n ^ 2 - (2 * s ^ 2 - r ^ 2))) :=
      Nat.mul_le_mul_right _ hcnt
    _ = s.choose r * s ^ r *
          n ^ (2 * s - r + m + (m - (r ^ 2 - r + 1)) + (n ^ 2 - (2 * s ^ 2 - r ^ 2))) := by
      simp only [pow_add]; ring
    _ = s.choose r * s ^ r * n ^ (n ^ 2 + 2 * (s - (s ^ 2 - m)) - 1) := by rw [hexp]

private lemma sum_fiber_diag_le {s n : ℕ} (B : Finset (Fin s × Fin s)) :
    (∑ p ∈ (Finset.univ : Finset ((Fin s ↪ Fin n) × (Fin s ↪ Fin n))).filter
        (fun p ↦ interCard p.1 p.2 = s), countHasCyclePatternPair B p.1 p.2) ≤
      s ! * ∑ op : Fin n → Fin n → Fin n, countHasCyclePattern s n B op := by
  classical
  let P := (Fin s ↪ Fin n) × (Fin s ↪ Fin n)
  have hsub_eq : (Finset.univ : Finset P).filter (fun p ↦ interCard p.1 p.2 = s) ⊆
      (Finset.univ : Finset P).filter (fun p ↦ Finset.univ.image p.2 = Finset.univ.image p.1) := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hinter_s : (Finset.univ.image p.1 ∩ Finset.univ.image p.2).card = s := hp.2
    have hc1 : (Finset.univ.image p.1).card = s := by
      rw [Finset.card_image_of_injective _ p.1.injective, Finset.card_univ, Fintype.card_fin]
    have hc2 : (Finset.univ.image p.2).card = s := by
      rw [Finset.card_image_of_injective _ p.2.injective, Finset.card_univ, Fintype.card_fin]
    exact (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)).symm.trans
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega))
  have hterm_gs : ∀ p ∈ (Finset.univ : Finset P).filter
      (fun p ↦ Finset.univ.image p.2 = Finset.univ.image p.1),
      countHasCyclePatternPair B p.1 p.2 ≤
        #{op : Fin n → Fin n → Fin n | HasCyclePattern op p.1 B} := by
    intro p _
    rw [countHasCyclePatternPair_eq_card]
    exact Finset.card_le_card fun op hop ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hop ⊢
      exact hop.1
  have hsum1 :
      ∑ p ∈ (Finset.univ : Finset P).filter (fun p ↦ interCard p.1 p.2 = s),
          countHasCyclePatternPair B p.1 p.2 ≤
        ∑ p ∈ (Finset.univ : Finset P).filter
            (fun p ↦ Finset.univ.image p.2 = Finset.univ.image p.1),
          #{op : Fin n → Fin n → Fin n | HasCyclePattern op p.1 B} :=
    (Finset.sum_le_sum_of_subset hsub_eq).trans (Finset.sum_le_sum hterm_gs)
  have hsum2 :
      ∑ p ∈ (Finset.univ : Finset P).filter
          (fun p ↦ Finset.univ.image p.2 = Finset.univ.image p.1),
          #{op : Fin n → Fin n → Fin n | HasCyclePattern op p.1 B} =
        ∑ x₁ : Fin s ↪ Fin n,
          #{x₂ : Fin s ↪ Fin n | Finset.univ.image x₂ = Finset.univ.image x₁} *
            #{op : Fin n → Fin n → Fin n | HasCyclePattern op x₁ B} := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  have hsum3 :
      ∑ x₁ : Fin s ↪ Fin n,
          #{x₂ : Fin s ↪ Fin n | Finset.univ.image x₂ = Finset.univ.image x₁} *
            #{op : Fin n → Fin n → Fin n | HasCyclePattern op x₁ B} ≤
        s ! * ∑ x₁ : Fin s ↪ Fin n,
          #{op : Fin n → Fin n → Fin n | HasCyclePattern op x₁ B} := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x₁ _ ↦ Nat.mul_le_mul_right _ (card_filter_image_eq x₁)
  have hsum4 :
      ∑ x₁ : Fin s ↪ Fin n, #{op : Fin n → Fin n → Fin n | HasCyclePattern op x₁ B} =
        ∑ op : Fin n → Fin n → Fin n, countHasCyclePattern s n B op := by
    simp_rw [countHasCyclePattern, Finset.card_filter]
    exact Finset.sum_comm
  exact hsum1.trans (hsum2.trans_le (hsum3.trans_eq (congrArg (s ! * ·) hsum4)))

private lemma sum_sq_countHasCyclePattern_le {s n m : ℕ} (hs : 2 ≤ s) (hn : s ^ 2 ≤ n)
    (hm_lo : s ^ 2 - s ≤ m) (hm_hi : m ≤ s ^ 2)
    {B : Finset (Fin s × Fin s)} (hB : B ⊆ cycleChordCells hs) (hBne : B.Nonempty)
    (hBcard : B.card = s ^ 2 - m + 1) :
    ∑ op : Fin n → Fin n → Fin n, (countHasCyclePattern s n B op) ^ 2 ≤
      (n.descFactorial s * n.descFactorial m) ^ 2 * n ^ (n ^ 2 - 2 * s ^ 2) +
        (∑ r ∈ Finset.Ico 1 s, s.choose r * s ^ r) *
          n ^ (n ^ 2 + 2 * (s - (s ^ 2 - m)) - 1) +
        s ! * (∑ op : Fin n → Fin n → Fin n, countHasCyclePattern s n B op) := by
  have hB_le : B.card ≤ s ^ 2 := by
    have hs2 : s + 2 ≤ s ^ 2 := by nlinarith
    have hsub : 2 ≤ s ^ 2 - s := by omega
    omega
  have hm_eq : s ^ 2 - B.card + 1 = m := by omega
  rw [sum_sq_countHasCyclePattern_eq_fiberwise (by omega : 1 ≤ s) B]
  exact Nat.add_le_add
    (Nat.add_le_add (sum_fiber_zero_le hBne hm_eq)
      (sum_fiber_mid_le hs hn hm_lo hm_hi hB hBne hB_le hm_eq))
    (sum_fiber_diag_le B)

private lemma tendsto_descFactorial_div_pow (k : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n.descFactorial k : ℕ) : ℝ) / (n : ℝ) ^ k) atTop (𝓝 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hfac : Tendsto (fun n : ℕ ↦ 1 - (k : ℝ) / (n : ℝ)) atTop (𝓝 (1 - 0)) := by
      refine tendsto_const_nhds.sub ?_
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹)) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa [div_eq_mul_inv] using hinv.const_mul (k : ℝ)
    rw [sub_zero] at hfac
    have hmul : Tendsto (fun n : ℕ ↦
        (1 - (k : ℝ) / (n : ℝ)) * (((n.descFactorial k : ℕ) : ℝ) / (n : ℝ) ^ k))
        atTop (𝓝 (1 * 1)) := hfac.mul ih
    rw [mul_one] at hmul
    refine hmul.congr' (eventually_atTop.mpr ⟨k + 1, fun n hn ↦ ?_⟩)
    dsimp only
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega : k ≤ n), pow_succ']
    field_simp [hn0]

private lemma second_moment_real_bound {s n m K : ℕ} (hs : 2 ≤ s) (hn : s ^ 2 ≤ n)
    (hm_lo : s ^ 2 - s ≤ m) (hm_hi : m ≤ s ^ 2)
    (u : ℝ) (hu_def : u = (((n.descFactorial s : ℕ) : ℝ) / (n : ℝ) ^ s) *
      (((n.descFactorial m : ℕ) : ℝ) / (n : ℝ) ^ m))
    (hbound : (K : ℝ) / ((n : ℝ) * u ^ 2) + (s ! : ℝ) / u ≤ (s ! : ℝ) + 1)
    {E S₂ : ℕ}
    (hE_eq : E = n.descFactorial s * n.descFactorial m * n ^ (n ^ 2 - s ^ 2))
    (hS₂_nat : S₂ ≤ (n.descFactorial s * n.descFactorial m) ^ 2 * n ^ (n ^ 2 - 2 * s ^ 2) +
        K * n ^ (n ^ 2 + 2 * (s - (s ^ 2 - m)) - 1) + s ! * E) :
    ((n ^ (n ^ 2) : ℕ) : ℝ) * (S₂ : ℝ) ≤ (2 + (s ! : ℝ)) * (E : ℝ) ^ 2 := by
  have hs_le_n : s ≤ n := le_trans (by nlinarith) hn
  have hm_le_n : m ≤ n := le_trans hm_hi hn
  have hs2_le_n2 : s ^ 2 ≤ n ^ 2 := le_trans (by nlinarith) (Nat.pow_le_pow_left hn 2)
  have hn_pos : (0 : ℝ) < n := by
    have : 4 ≤ n := le_trans (by nlinarith) hn
    positivity
  have hE_pos : (0 : ℝ) < E := by
    rw [hE_eq]
    have hd1 : 0 < n.descFactorial s := Nat.descFactorial_pos.mpr hs_le_n
    have hd2 : 0 < n.descFactorial m := Nat.descFactorial_pos.mpr hm_le_n
    have hp : 0 < n ^ (n ^ 2 - s ^ 2) := Nat.pow_pos (by nlinarith)
    positivity
  have hu_pos : 0 < u := by
    rw [hu_def]
    have hd1 : 0 < n.descFactorial s := Nat.descFactorial_pos.mpr hs_le_n
    have hd2 : 0 < n.descFactorial m := Nat.descFactorial_pos.mpr hm_le_n
    positivity
  let c : ℕ := s ^ 2 - m
  have hc_le : c ≤ s := by omega
  have hN : ((n ^ (n ^ 2) : ℕ) : ℝ) = (n : ℝ) ^ (n ^ 2) := by push_cast; rfl
  have hE_real : (E : ℝ) = u * (n : ℝ) ^ (n ^ 2 + s - c) := by
    rw [hE_eq, hu_def]
    push_cast
    have hexp : s + m + (n ^ 2 - s ^ 2) = n ^ 2 + s - c := by omega
    have hpow : (n : ℝ) ^ s * (n : ℝ) ^ m * (n : ℝ) ^ (n ^ 2 - s ^ 2) =
        (n : ℝ) ^ (n ^ 2 + s - c) := by
      rw [← pow_add, ← pow_add, hexp]
    rw [← hpow]
    field_simp [hn_pos.ne']
  have ht1 : ((n ^ (n ^ 2) : ℕ) : ℝ) *
      (((n.descFactorial s * n.descFactorial m) ^ 2 * n ^ (n ^ 2 - 2 * s ^ 2) : ℕ) : ℝ) =
      (E : ℝ) ^ 2 := by
    rw [hE_eq]
    simp only [Nat.cast_mul, Nat.cast_pow]
    have hexp : n ^ 2 + (n ^ 2 - 2 * s ^ 2) = 2 * (n ^ 2 - s ^ 2) := by
      have h2s2 : 2 * s ^ 2 ≤ n ^ 2 := by nlinarith
      omega
    calc
      (n : ℝ) ^ (n ^ 2) *
          (((n.descFactorial s : ℝ) * (n.descFactorial m : ℝ)) ^ 2 *
            (n : ℝ) ^ (n ^ 2 - 2 * s ^ 2))
          = ((n.descFactorial s : ℝ) * (n.descFactorial m : ℝ)) ^ 2 *
              ((n : ℝ) ^ (n ^ 2) * (n : ℝ) ^ (n ^ 2 - 2 * s ^ 2)) := by ring
      _ = ((n.descFactorial s : ℝ) * (n.descFactorial m : ℝ)) ^ 2 *
            (n : ℝ) ^ (2 * (n ^ 2 - s ^ 2)) := by rw [← pow_add, hexp]
      _ = ((n.descFactorial s : ℝ) * (n.descFactorial m : ℝ)) ^ 2 *
            ((n : ℝ) ^ (n ^ 2 - s ^ 2)) ^ 2 := by rw [mul_comm 2 (n ^ 2 - s ^ 2), pow_mul]
      _ = ((n.descFactorial s : ℝ) * (n.descFactorial m : ℝ) *
            (n : ℝ) ^ (n ^ 2 - s ^ 2)) ^ 2 := by rw [← mul_pow]
  have ht2 : ((n ^ (n ^ 2) : ℕ) : ℝ) * ((K * n ^ (n ^ 2 + 2 * (s - c) - 1) : ℕ) : ℝ) =
      ((K : ℝ) / ((n : ℝ) * u ^ 2)) * (E : ℝ) ^ 2 := by
    rw [hE_real]
    simp only [Nat.cast_mul, Nat.cast_pow]
    have hexp1 : 1 ≤ n ^ 2 + 2 * (s - c) := by nlinarith
    have hexp2 : n ^ 2 + (n ^ 2 + 2 * (s - c) - 1) + 1 = 2 * (n ^ 2 + s - c) := by omega
    have hpow : (n : ℝ) ^ (n ^ 2) * (n : ℝ) ^ (n ^ 2 + 2 * (s - c) - 1) * (n : ℝ) =
        ((n : ℝ) ^ (n ^ 2 + s - c)) ^ 2 := by
      calc
        (n : ℝ) ^ (n ^ 2) * (n : ℝ) ^ (n ^ 2 + 2 * (s - c) - 1) * (n : ℝ)
            = (n : ℝ) ^ (n ^ 2 + (n ^ 2 + 2 * (s - c) - 1)) * (n : ℝ) ^ 1 := by
          rw [pow_add, pow_one]
        _ = (n : ℝ) ^ (2 * (n ^ 2 + s - c)) := by rw [← pow_add, hexp2]
        _ = ((n : ℝ) ^ (n ^ 2 + s - c)) ^ 2 := by rw [mul_comm 2 (n ^ 2 + s - c), pow_mul]
    rw [mul_pow]
    calc
      (n : ℝ) ^ (n ^ 2) * ((K : ℝ) * (n : ℝ) ^ (n ^ 2 + 2 * (s - c) - 1))
          = (K : ℝ) * ((n : ℝ) ^ (n ^ 2) * (n : ℝ) ^ (n ^ 2 + 2 * (s - c) - 1) * (n : ℝ)) /
              (n : ℝ) := by field_simp [hn_pos.ne']
      _ = (K : ℝ) * ((n : ℝ) ^ (n ^ 2 + s - c)) ^ 2 / (n : ℝ) := by rw [hpow]
      _ = (K : ℝ) / ((n : ℝ) * u ^ 2) * (u ^ 2 * ((n : ℝ) ^ (n ^ 2 + s - c)) ^ 2) := by
        field_simp [hn_pos.ne', hu_pos.ne']
  have ht3 : ((n ^ (n ^ 2) : ℕ) : ℝ) * ((s ! * E : ℕ) : ℝ) ≤
      ((s ! : ℝ) / u) * (E : ℝ) ^ 2 := by
    have hE_div : (E : ℝ) / ((n ^ (n ^ 2) : ℕ) : ℝ) = u * (n : ℝ) ^ (s - c) := by
      rw [hE_real, hN]
      have hexp : n ^ 2 + (s - c) = n ^ 2 + s - c := by omega
      have hpow : (n : ℝ) ^ (n ^ 2 + s - c) = (n : ℝ) ^ (n ^ 2) * (n : ℝ) ^ (s - c) := by
        rw [← pow_add, hexp]
      rw [hpow]
      field_simp [hn_pos.ne']
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by nlinarith : 1 ≤ n)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ (s - c) := one_le_pow₀ h1n
    have hden_le : u ≤ (E : ℝ) / ((n ^ (n ^ 2) : ℕ) : ℝ) := by
      rw [hE_div]
      exact le_mul_of_one_le_right hu_pos.le hn1
    have hfrac_le : (s ! : ℝ) / ((E : ℝ) / ((n ^ (n ^ 2) : ℕ) : ℝ)) ≤ (s ! : ℝ) / u :=
      div_le_div_of_nonneg_left (by positivity) hu_pos hden_le
    calc
      ((n ^ (n ^ 2) : ℕ) : ℝ) * ((s ! * E : ℕ) : ℝ)
          = ((s ! : ℝ) / ((E : ℝ) / ((n ^ (n ^ 2) : ℕ) : ℝ))) * (E : ℝ) ^ 2 := by
        push_cast
        field_simp [hE_pos.ne', hn_pos.ne']
      _ ≤ ((s ! : ℝ) / u) * (E : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hfrac_le (sq_nonneg _)
  have hS₂_cast : ((n ^ (n ^ 2) : ℕ) : ℝ) * (S₂ : ℝ) ≤
      ((n ^ (n ^ 2) : ℕ) : ℝ) *
          (((n.descFactorial s * n.descFactorial m) ^ 2 * n ^ (n ^ 2 - 2 * s ^ 2) : ℕ) : ℝ) +
        ((n ^ (n ^ 2) : ℕ) : ℝ) * ((K * n ^ (n ^ 2 + 2 * (s - c) - 1) : ℕ) : ℝ) +
        ((n ^ (n ^ 2) : ℕ) : ℝ) * ((s ! * E : ℕ) : ℝ) := by
    have hS₂_nat_cast : (S₂ : ℝ) ≤
        (((n.descFactorial s * n.descFactorial m) ^ 2 * n ^ (n ^ 2 - 2 * s ^ 2) : ℕ) : ℝ) +
          ((K * n ^ (n ^ 2 + 2 * (s - c) - 1) : ℕ) : ℝ) +
          ((s ! * E : ℕ) : ℝ) := by
      exact_mod_cast hS₂_nat
    nlinarith
  calc
    ((n ^ (n ^ 2) : ℕ) : ℝ) * (S₂ : ℝ)
        ≤ (E : ℝ) ^ 2 + ((K : ℝ) / ((n : ℝ) * u ^ 2)) * (E : ℝ) ^ 2 +
            ((s ! : ℝ) / u) * (E : ℝ) ^ 2 := by
      linarith [ht1, ht2, ht3, hS₂_cast]
    _ = (1 + ((K : ℝ) / ((n : ℝ) * u ^ 2) + (s ! : ℝ) / u)) * (E : ℝ) ^ 2 := by ring
    _ ≤ (1 + ((s ! : ℝ) + 1)) * (E : ℝ) ^ 2 := by gcongr
    _ = (2 + (s ! : ℝ)) * (E : ℝ) ^ 2 := by ring

private lemma eventually_second_moment_ratio_le (s m K : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      (K : ℝ) / ((n : ℝ) *
          ((((n.descFactorial s : ℕ) : ℝ) / (n : ℝ) ^ s) *
            (((n.descFactorial m : ℕ) : ℝ) / (n : ℝ) ^ m)) ^ 2) +
        (s ! : ℝ) /
          ((((n.descFactorial s : ℕ) : ℝ) / (n : ℝ) ^ s) *
            (((n.descFactorial m : ℕ) : ℝ) / (n : ℝ) ^ m)) ≤ (s ! : ℝ) + 1 := by
  let u : ℕ → ℝ := fun n ↦
    (((n.descFactorial s : ℕ) : ℝ) / (n : ℝ) ^ s) *
      (((n.descFactorial m : ℕ) : ℝ) / (n : ℝ) ^ m)
  have hu : Tendsto u atTop (𝓝 1) := by
    simpa only [mul_one] using
      (tendsto_descFactorial_div_pow s).mul (tendsto_descFactorial_div_pow m)
  have hK_lim : Tendsto (fun n : ℕ ↦ (K : ℝ) / ((n : ℝ) * (u n) ^ 2)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hu2 : Tendsto (fun n : ℕ ↦ ((u n) ^ 2)⁻¹) atTop (𝓝 ((1 : ℝ) ^ 2)⁻¹) :=
      (hu.pow 2).inv₀ (by norm_num)
    rw [one_pow, inv_one] at hu2
    have hprod := (tendsto_const_nhds (x := (K : ℝ))).mul (hinv.mul hu2)
    rw [zero_mul, mul_zero] at hprod
    exact hprod.congr' (Eventually.of_forall fun n ↦ by ring)
  have hs_lim : Tendsto (fun n : ℕ ↦ (s ! : ℝ) / u n) atTop (𝓝 (s ! : ℝ)) := by
    convert (tendsto_const_nhds (x := (s ! : ℝ))).div hu one_ne_zero using 1
    rw [div_one]
  have hsum_lim : Tendsto (fun n : ℕ ↦ (K : ℝ) / ((n : ℝ) * (u n) ^ 2) + (s ! : ℝ) / u n)
      atTop (𝓝 (s ! : ℝ)) := by
    simpa only [zero_add] using hK_lim.add hs_lim
  exact (hsum_lim.eventually (gt_mem_nhds (by linarith : (s ! : ℝ) < (s ! : ℝ) + 1))).mono
    fun _ h ↦ h.le

/-! ### Main non-vanishing theorems for exact exceedance and exceedance-at-most -/

/-- For every `s ≥ 2` and every `ε : ℤ` with `(s : ℤ) ^ 2 - 2 * s ≤ ε` and
`ε ≤ (s : ℤ) ^ 2 - s`, the probability that a random labelled groupoid of order `n` has an
`s`-element subset of exact exceedance `ε` is eventually at least `1 / (2 + s !)`. -/
theorem eventually_probReal_exists_exceedance_ge {s : ℕ} (hs : 2 ≤ s) {ε : ℤ}
    (hlo : (s : ℤ) ^ 2 - 2 * (s : ℤ) ≤ ε) (hhi : ε ≤ (s : ℤ) ^ 2 - (s : ℤ)) :
    ∀ᶠ n in atTop, (1 : ℝ) / (2 + (s ! : ℝ)) ≤
      (uniformGroupoidMeasure n).real
        {op | ∃ X : Finset (Fin n), X.card = s ∧ opExceedance op X = ε} := by
  classical
  let m : ℕ := ((s : ℤ) + ε).toNat
  have hm_int : (m : ℤ) = (s : ℤ) + ε := Int.toNat_of_nonneg (by nlinarith)
  have hm_lo : s ^ 2 - s ≤ m := by
    have : (s : ℤ) ^ 2 - (s : ℤ) ≤ (m : ℤ) := by omega
    zify [show s ≤ s ^ 2 by nlinarith]; exact this
  have hm_hi : m ≤ s ^ 2 := by
    have : (m : ℤ) ≤ (s : ℤ) ^ 2 := by omega
    zify; exact this
  let c : ℕ := s ^ 2 - m
  have hc_le : c ≤ s := by omega
  have hB_card_le : c + 1 ≤ (cycleChordCells hs).card := by rw [card_cycleChordCells hs]; omega
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hB_card_le
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hm_eq_B : ((s : ℤ) ^ 2 - (B.card : ℤ) + 1 : ℤ) = (s : ℤ) + ε := by
    have hc_int : (c : ℤ) = (s : ℤ) ^ 2 - (m : ℤ) := by dsimp only [c]; zify [hm_hi]
    omega
  have hm_pos : 1 ≤ m := by
    have hs2 : s + 2 ≤ s ^ 2 := by nlinarith
    omega
  have hB_le : B.card ≤ s ^ 2 := by dsimp only [c] at hBcard; omega
  have hm_eq : s ^ 2 - B.card + 1 = m := by dsimp only [c] at hBcard; omega
  let K : ℕ := ∑ r ∈ Finset.Ico 1 s, s.choose r * s ^ r
  refine ((eventually_second_moment_ratio_le s m K).and (eventually_ge_atTop (s ^ 2))).mono
      fun n ⟨hbound, hn⟩ ↦ ?_
  have hs_le_n : s ≤ n := le_trans (by nlinarith) hn
  have hm_le_n : m ≤ n := le_trans hm_hi hn
  have hsub_ev : {op : Fin n → Fin n → Fin n | 1 ≤ countHasCyclePattern s n B op} ⊆
      {op | ∃ X : Finset (Fin n), X.card = s ∧ opExceedance op X = ε} := by
    intro op hop
    rw [Set.mem_ofPred_eq, countHasCyclePattern, Nat.succ_le_iff, Finset.card_pos,
      Finset.filter_nonempty_iff] at hop
    obtain ⟨x, -, hpat⟩ := hop
    refine ⟨Finset.univ.image x, ?_, opExceedance_of_hasCyclePattern hBne hm_eq_B hB_le hpat⟩
    rw [Finset.card_image_of_injective _ x.injective, Finset.card_univ, Fintype.card_fin]
  have hmono : (uniformGroupoidMeasure n).real {op | 1 ≤ countHasCyclePattern s n B op} ≤
      (uniformGroupoidMeasure n).real
        {op | ∃ X : Finset (Fin n), X.card = s ∧ opExceedance op X = ε} :=
    measureReal_mono hsub_ev (measure_ne_top (uniformGroupoidMeasure n) _)
  refine le_trans ?_ hmono
  rw [uniformGroupoidMeasure_real_apply]
  let A : Finset (Fin n → Fin n → Fin n) :=
    Finset.univ.filter fun op ↦ 1 ≤ countHasCyclePattern s n B op
  have hA_card : #(Finset.univ.filter (· ∈ {op : Fin n → Fin n → Fin n |
      1 ≤ countHasCyclePattern s n B op})) = A.card :=
    congrArg Finset.card (Finset.ext fun _ ↦ by simp [A])
  rw [hA_card]
  let E : ℕ := ∑ op : Fin n → Fin n → Fin n, countHasCyclePattern s n B op
  let S₂ : ℕ := ∑ op : Fin n → Fin n → Fin n, (countHasCyclePattern s n B op) ^ 2
  have hE_eq : E = n.descFactorial s * n.descFactorial m * n ^ (n ^ 2 - s ^ 2) := by
    dsimp only [E]
    rw [sum_countHasCyclePattern hBne, hm_eq]
  have hE_pos : (0 : ℝ) < E := by
    rw [hE_eq]
    have hd1 : 0 < n.descFactorial s := Nat.descFactorial_pos.mpr hs_le_n
    have hd2 : 0 < n.descFactorial m := Nat.descFactorial_pos.mpr hm_le_n
    have hp : 0 < n ^ (n ^ 2 - s ^ 2) := Nat.pow_pos (by nlinarith)
    positivity
  have hCS : (E : ℝ) ^ 2 ≤ (A.card : ℝ) * (S₂ : ℝ) := by
    have hE_A : (E : ℝ) = ∑ op ∈ A, (countHasCyclePattern s n B op : ℝ) := by
      rw [← Nat.cast_sum]
      congr 1
      dsimp only [E, A]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun op _ ↦ ?_
      split_ifs with h
      · rfl
      · omega
    have hS₂_A : ∑ op ∈ A, (countHasCyclePattern s n B op : ℝ) ^ 2 ≤ (S₂ : ℝ) := by
      norm_cast
      exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ ↦ (1 : ℝ))
      (fun op ↦ (countHasCyclePattern s n B op : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, ← hE_A] at hsq
    exact hsq.trans (mul_le_mul_of_nonneg_left hS₂_A (Nat.cast_nonneg _))
  have hS₂_nat := sum_sq_countHasCyclePattern_le hs hn hm_lo hm_hi hBsub hBne hBcard
  have hS₂_real : ((n ^ (n ^ 2) : ℕ) : ℝ) * (S₂ : ℝ) ≤ (2 + (s ! : ℝ)) * (E : ℝ) ^ 2 :=
    second_moment_real_bound hs hn hm_lo hm_hi _ rfl hbound hE_eq hS₂_nat
  have hA_mul : ((n ^ (n ^ 2) : ℕ) : ℝ) * (E : ℝ) ^ 2 ≤
      (A.card : ℝ) * (2 + (s ! : ℝ)) * (E : ℝ) ^ 2 := by
    calc
      ((n ^ (n ^ 2) : ℕ) : ℝ) * (E : ℝ) ^ 2
          ≤ ((n ^ (n ^ 2) : ℕ) : ℝ) * ((A.card : ℝ) * (S₂ : ℝ)) :=
        mul_le_mul_of_nonneg_left hCS (Nat.cast_nonneg _)
      _ = (A.card : ℝ) * (((n ^ (n ^ 2) : ℕ) : ℝ) * (S₂ : ℝ)) := by ring
      _ ≤ (A.card : ℝ) * ((2 + (s ! : ℝ)) * (E : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hS₂_real (Nat.cast_nonneg _)
      _ = (A.card : ℝ) * (2 + (s ! : ℝ)) * (E : ℝ) ^ 2 := by ring
  have hA_le : ((n ^ (n ^ 2) : ℕ) : ℝ) ≤ (A.card : ℝ) * (2 + (s ! : ℝ)) :=
    le_of_mul_le_mul_right hA_mul (sq_pos_of_pos hE_pos)
  have hN_pos : (0 : ℝ) < ((n ^ (n ^ 2) : ℕ) : ℝ) := by
    have : 4 ≤ n := le_trans (by nlinarith) hn
    positivity
  have hden_pos : (0 : ℝ) < 2 + (s ! : ℝ) := by positivity
  rw [le_div_iff₀ hN_pos, div_mul_eq_mul_div, div_le_iff₀ hden_pos, one_mul]
  exact hA_le

private lemma not_tendsto_of_eventually_ge {f : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ n in atTop, c ≤ f n) : ¬ Tendsto f atTop (𝓝 0) := fun ht ↦
  let ⟨_, hn1, hn2⟩ := (h.and (ht.eventually (gt_mem_nhds hc))).exists
  by linarith

/-- For every `s ≥ 2` and every `ε : ℤ` with `(s : ℤ) ^ 2 - 2 * s ≤ ε ≤ (s : ℤ) ^ 2 - s`, the
probability that a random groupoid has an `s`-element subset of exact exceedance `ε` does not tend
to `0`. -/
theorem not_tendsto_probReal_exists_exceedance_eq_zero {s : ℕ} (hs : 2 ≤ s) {ε : ℤ}
    (hlo : (s : ℤ) ^ 2 - 2 * (s : ℤ) ≤ ε) (hhi : ε ≤ (s : ℤ) ^ 2 - (s : ℤ)) :
    ¬ Tendsto (fun n : ℕ ↦ (uniformGroupoidMeasure n).real
        {op | ∃ X : Finset (Fin n), X.card = s ∧ opExceedance op X = ε})
      atTop (𝓝 0) :=
  not_tendsto_of_eventually_ge (by positivity)
    (eventually_probReal_exists_exceedance_ge hs hlo hhi)

/-- For every `s ≥ 2` and every `ε : ℤ` with `(s : ℤ) ^ 2 - 2 * s ≤ ε`, the probability that a
random groupoid of order `n` has an `s`-element subset with `opExceedance op X ≤ ε` is eventually
at least `1 / (2 + s !)`. -/
theorem eventually_probReal_exists_exceedance_le {s : ℕ} (hs : 2 ≤ s) {ε : ℤ}
    (hlo : (s : ℤ) ^ 2 - 2 * (s : ℤ) ≤ ε) :
    ∀ᶠ n in atTop, (1 : ℝ) / (2 + (s ! : ℝ)) ≤
      (uniformGroupoidMeasure n).real
        {op | ∃ X : Finset (Fin n), X.card = s ∧ opExceedance op X ≤ ε} := by
  let ε' : ℤ := min ε ((s : ℤ) ^ 2 - (s : ℤ))
  refine (eventually_probReal_exists_exceedance_ge hs (le_min hlo (by omega))
    (min_le_right _ _)).mono fun n hn ↦ ?_
  refine hn.trans (measureReal_mono ?_ (measure_ne_top (uniformGroupoidMeasure n) _))
  intro op ⟨X, hX, heq⟩
  exact ⟨X, hX, heq.le.trans (min_le_left _ _)⟩

/-- For every `s ≥ 2` and every `ε : ℤ` with `(s : ℤ) ^ 2 - 2 * s ≤ ε`, the probability that a
random groupoid has an `s`-element subset with `opExceedance op X ≤ ε` does not tend to `0`. -/
theorem not_tendsto_probReal_exists_exceedance_le_zero {s : ℕ} (hs : 2 ≤ s) {ε : ℤ}
    (hlo : (s : ℤ) ^ 2 - 2 * (s : ℤ) ≤ ε) :
    ¬ Tendsto (fun n : ℕ ↦ (uniformGroupoidMeasure n).real
        {op | ∃ X : Finset (Fin n), X.card = s ∧ opExceedance op X ≤ ε})
      atTop (𝓝 0) :=
  not_tendsto_of_eventually_ge (by positivity) (eventually_probReal_exists_exceedance_le hs hlo)

end Papers.arxiv_2407_16766
