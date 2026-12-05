module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Dang, Zhiyi Huang, "Robust Max
   Selection", arXiv:2409.06014, https://arxiv.org/abs/2409.06014. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06014.Defs
public import Cslib.Probability.PMF
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Robust Max Selection: Stage-2 Sampling Model and Lemma 13 Counterexample

This module defines the exact Stage-2 sampling distribution of Algorithm 2 (`PruneAndRank`,
`alg:prune-and-rank`, `main.tex:408-415`) and establishes a concrete counterexample to the
literal statement of Lemma 13 (`lem:pairwise-comparison-high-prob`, `main.tex:449-451`).

## Main definitions

* `sampleRank G X x A`: the empirical rank `w_x` counting how many of the `q` draws in
  `A : Fin q → {y // y ∈ X.erase x}` are larger than `x` in `G`.
* `stage2SampleDist X hX q`: the uniform product `PMF` over independent `q`-element samples
  with replacement from `X \ {x}` for every `x ∈ X`.

## Main results

* `sampleRank_eq_prob`: exact binomial law for `w_x`.
* `stage2SampleDist_eval_prob`, `stage2SampleDist_pair_indep`, `stage2SampleDist_indep_rest`:
  marginal and independence laws for `stage2SampleDist`.
* `pairwiseComparison_literal_counterexample`: concrete counterexample to literal Lemma 13
  (`main.tex:449-451`) at `k = 4, c = 1, |X| = 16, r_i = 8, r_j = 7` for both
  `q = ⌊3 k^{2c} log k⌋ = 66` and `q = ⌈3 k^{2c} log k⌉ = 67`.
-/

public section

namespace Papers.arxiv_2409_06014

open Cslib.Probability

/-! ### Exact Stage-2 Sampling Model (`main.tex:408-415`) -/

/-- Type of `q` draws with replacement from `X \ {x}`. -/
public abbrev ElemSample {n : ℕ} (X : Finset (Fin n)) (x : Fin n) (q : ℕ) :=
  Fin q → {y : Fin n // y ∈ X.erase x}

/-- Joint sample space for all elements `x ∈ X` in Stage 2 of Algorithm 2. -/
public abbrev Stage2Sample {n : ℕ} (X : Finset (Fin n)) (q : ℕ) :=
  (x : {u : Fin n // u ∈ X}) → ElemSample X x.1 q

/-- Empirical rank `w_x`: number of draws in `A` that are larger than `x` in `G`. -/
def sampleRank {n : ℕ} (G : CompGraph n) (X : Finset (Fin n)) (x : Fin n) {q : ℕ}
    (A : ElemSample X x q) : ℕ :=
  (Finset.univ.filter fun l : Fin q ↦ G.gt (A l).1 x).card

theorem sampleRank_eq_card_filter {n : ℕ} (G : CompGraph n) (X : Finset (Fin n)) (x : Fin n)
    {q : ℕ} (A : ElemSample X x q) :
    sampleRank G X x A = (Finset.univ.filter fun l : Fin q ↦ G.gt (A l).1 x).card := by rfl

theorem sampleRank_le_q {n : ℕ} (G : CompGraph n) (X : Finset (Fin n)) (x : Fin n)
    {q : ℕ} (A : ElemSample X x q) : sampleRank G X x A ≤ q := by
  simpa [sampleRank] using Finset.card_filter_le (Finset.univ : Finset (Fin q))
    (fun l ↦ G.gt (A l).1 x)

/-- Nonemptiness of `X.erase x` whenever `2 ≤ X.card`. -/
theorem nonempty_erase_of_two_le_card {n : ℕ} {X : Finset (Fin n)} (hX : 2 ≤ X.card)
    (x : Fin n) : Nonempty {y : Fin n // y ∈ X.erase x} := by
  have hpos : 0 < (X.erase x).card := by
    have := Finset.card_erase_le (s := X) (a := x)
    by_cases hx : x ∈ X
    · rw [Finset.card_erase_of_mem hx]; omega
    · rw [Finset.erase_eq_of_notMem hx]; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
  exact ⟨⟨y, hy⟩⟩

/-- Uniform distribution over `q` i.i.d. draws from `X \ {x}` for a single element `x`. -/
noncomputable def elemSampleDist {n : ℕ} (X : Finset (Fin n)) (hX : 2 ≤ X.card) (x : Fin n)
    (q : ℕ) : PMF (ElemSample X x q) :=
  have : Nonempty {y : Fin n // y ∈ X.erase x} := nonempty_erase_of_two_le_card hX x
  PMF.uniformOfFintype (ElemSample X x q)

/-- Joint uniform product distribution over independent `q`-element samples for all `x ∈ X`. -/
noncomputable def stage2SampleDist {n : ℕ} (X : Finset (Fin n)) (hX : 2 ≤ X.card) (q : ℕ) :
    PMF (Stage2Sample X q) :=
  have : ∀ x : {u : Fin n // u ∈ X}, Nonempty {y : Fin n // y ∈ X.erase x.1} :=
    fun x ↦ nonempty_erase_of_two_le_card hX x.1
  PMF.uniformOfFintype (Stage2Sample X q)

theorem stage2SampleDist_eq_uniformOfFintype {n : ℕ} (X : Finset (Fin n)) (hX : 2 ≤ X.card)
    (q : ℕ) [Nonempty (Stage2Sample X q)] :
    stage2SampleDist X hX q = PMF.uniformOfFintype (Stage2Sample X q) := by
  unfold stage2SampleDist
  congr

/-- Exact binomial PMF term `C(q, m) * p^m * (1 - p)^(q - m)`. -/
def binomTerm (q m : ℕ) (p : ℝ) : ℝ :=
  (q.choose m : ℝ) * p ^ m * (1 - p) ^ (q - m)

theorem binomTerm_eq (q m : ℕ) (p : ℝ) :
    binomTerm q m p = (q.choose m : ℝ) * p ^ m * (1 - p) ^ (q - m) := by rfl

theorem binomTerm_zero_zero (p : ℝ) : binomTerm 0 0 p = 1 := by
  simp [binomTerm]

theorem binomTerm_eq_zero_of_lt {q m : ℕ} (h : q < m) (p : ℝ) : binomTerm q m p = 0 := by
  simp [binomTerm, Nat.choose_eq_zero_of_lt h]

theorem binomTerm_nonneg (q m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binomTerm q m p := by
  unfold binomTerm
  positivity

/-- Exact counting formula: the number of functions `f : Fin q → α` landing in `B ⊆ α` on
exactly `m` coordinates equals `C(q, m) * |B|^m * (|α| - |B|)^(q - m)`. -/
private theorem card_functions_hit_count {α : Type*} [Fintype α] [DecidableEq α]
    (q m : ℕ) (B : Finset α) :
    (Finset.univ.filter fun f : Fin q → α ↦
      (Finset.univ.filter fun l : Fin q ↦ f l ∈ B).card = m).card =
      q.choose m * B.card ^ m * (Fintype.card α - B.card) ^ (q - m) := by
  classical
  set S_all := Finset.univ.filter fun f : Fin q → α ↦
    (Finset.univ.filter fun l : Fin q ↦ f l ∈ B).card = m
  set Pow := (Finset.univ : Finset (Fin q)).powersetCard m
  -- Partition S_all by the exact hitting set I = {l | f l ∈ B}.
  have hpart : S_all = Pow.biUnion fun I ↦
      Finset.univ.filter fun f : Fin q → α ↦ (Finset.univ.filter fun l ↦ f l ∈ B) = I := by
    ext f
    simp only [S_all, Pow, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard]
    constructor
    · intro hcard
      exact ⟨Finset.univ.filter fun l ↦ f l ∈ B, ⟨Finset.subset_univ _, hcard⟩, rfl⟩
    · rintro ⟨I, ⟨_, hIcard⟩, rfl⟩
      exact hIcard
  have hdisj : (Pow : Set (Finset (Fin q))).PairwiseDisjoint fun I ↦
      Finset.univ.filter fun f : Fin q → α ↦ (Finset.univ.filter fun l ↦ f l ∈ B) = I := by
    intro I _ J _ hIJ
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro f hfI hfJ
    exact hIJ ((Finset.mem_filter.mp hfI).2.symm.trans (Finset.mem_filter.mp hfJ).2)
  rw [hpart, Finset.card_biUnion hdisj]
  -- For each I of size m, count functions with f l ∈ B ↔ l ∈ I.
  have hfiber : ∀ I ∈ Pow,
      (Finset.univ.filter fun f : Fin q → α ↦
        (Finset.univ.filter fun l ↦ f l ∈ B) = I).card =
      B.card ^ m * (Fintype.card α - B.card) ^ (q - m) := by
    intro I hI
    have hIcard : I.card = m := (Finset.mem_powersetCard.mp hI).2
    let T : Fin q → Finset α := fun l ↦ if l ∈ I then B else Bᶜ
    have hset : (Finset.univ.filter fun f : Fin q → α ↦
        (Finset.univ.filter fun l ↦ f l ∈ B) = I) = Fintype.piFinset T := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, T]
      constructor
      · intro heq l
        by_cases hl : l ∈ I
        · simp only [hl, ↓reduceIte]
          have : l ∈ Finset.univ.filter fun l ↦ f l ∈ B := heq.symm ▸ hl
          exact (Finset.mem_filter.mp this).2
        · simp only [hl, ↓reduceIte, Finset.mem_compl]
          intro hmem
          apply hl
          rw [← heq]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ l, hmem⟩
      · intro hf
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hfl := hf l
        by_cases hl : l ∈ I
        · simp only [hl, ↓reduceIte] at hfl
          exact iff_of_true hfl hl
        · simp only [hl, ↓reduceIte, Finset.mem_compl] at hfl
          exact iff_of_false hfl hl
    rw [hset, Fintype.card_piFinset]
    have hprod : ∏ l : Fin q, (T l).card =
        (∏ _l ∈ I, B.card) * (∏ _l ∈ Iᶜ, (Bᶜ : Finset α).card) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ I)]
      congr 1
      · have hfilt : (Finset.univ.filter (· ∈ I)) = I := by ext l; simp
        rw [hfilt]
        refine Finset.prod_congr rfl fun l hl ↦ by simp [T, hl]
      · have hfilt : (Finset.univ.filter (· ∉ I)) = Iᶜ := by ext l; simp
        rw [hfilt]
        refine Finset.prod_congr rfl fun l hl ↦ by
          simp [T, Finset.mem_compl.mp hl]
    rw [hprod, Finset.prod_const, Finset.prod_const, Finset.card_compl, Finset.card_compl,
      Fintype.card_fin, hIcard]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, mul_assoc]

/-- Exact binomial probability mass of `sampleRank G X x` under `elemSampleDist X hX x q`. -/
theorem sampleRank_eq_prob {n : ℕ} (G : CompGraph n) (X : Finset (Fin n)) (hX : 2 ≤ X.card)
    {x : Fin n} (hx : x ∈ X) (q m : ℕ) :
    ((elemSampleDist X hX x q).toOuterMeasure
      {A : ElemSample X x q | sampleRank G X x A = m}).toReal =
      binomTerm q m ((G.inDeg X x : ℝ) / ((X.card - 1 : ℕ) : ℝ)) := by
  classical
  have : Nonempty {y : Fin n // y ∈ X.erase x} := nonempty_erase_of_two_le_card hX x
  unfold elemSampleDist
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  set α := {y : Fin n // y ∈ X.erase x}
  set B : Finset α := Finset.univ.filter fun y : α ↦ G.gt y.1 x
  have hcard_α : Fintype.card α = X.card - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem hx]
  have hcard_B : B.card = G.inDeg X x := by
    rw [← G.inDeg_erase_self X x, CompGraph.inDeg_eq_card_filter]
    have hbij : B.card = ((X.erase x).filter fun y ↦ G.gt y x).card := by
      refine Finset.card_bij (fun y _ ↦ y.1) ?_ ?_ ?_
      · intro y hy
        exact Finset.mem_filter.mpr ⟨y.2, (Finset.mem_filter.mp hy).2⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro y hy
        obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
        exact ⟨⟨y, hy1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy2⟩, rfl⟩
    exact hbij
  have hfilt : (Finset.univ.filter fun A : Fin q → α ↦
      A ∈ {A : ElemSample X x q | sampleRank G X x A = m}) =
      Finset.univ.filter fun A : Fin q → α ↦
        (Finset.univ.filter fun l : Fin q ↦ A l ∈ B).card = m := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change sampleRank G X x A = m ↔ (Finset.univ.filter fun l : Fin q ↦ A l ∈ B).card = m
    simp only [sampleRank, B, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hfilt, card_functions_hit_count q m B, Fintype.card_fun, Fintype.card_fin, hcard_α, hcard_B]
  set d := X.card - 1
  set r := G.inDeg X x
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_le : r ≤ d := by
    have := G.inDeg_le_card_erase X x
    rw [Finset.card_erase_of_mem hx] at this
    exact this
  have h1sub : (1 : ℝ) - (r : ℝ) / (d : ℝ) = ((d - r : ℕ) : ℝ) / (d : ℝ) := by
    rw [Nat.cast_sub hr_le]
    field_simp
  by_cases hmq : m ≤ q
  · unfold binomTerm
    rw [h1sub, div_pow, div_pow]
    have hpow : (d : ℝ) ^ m * (d : ℝ) ^ (q - m) = (d : ℝ) ^ q := by
      rw [← pow_add, Nat.add_sub_of_le hmq]
    push_cast
    field_simp
    rw [mul_assoc _ ((d : ℝ) ^ m), hpow]
  · have hchoose : q.choose m = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hmq)
    simp [binomTerm, hchoose]

/-- Exact binomial tail probability of `sampleRank G X x ≥ s` under `elemSampleDist`. -/
theorem sampleRank_ge_prob {n : ℕ} (G : CompGraph n) (X : Finset (Fin n)) (hX : 2 ≤ X.card)
    {x : Fin n} (hx : x ∈ X) (q s : ℕ) :
    ((elemSampleDist X hX x q).toOuterMeasure
      {A : ElemSample X x q | s ≤ sampleRank G X x A}).toReal =
      ∑ m ∈ Finset.Icc s q, binomTerm q m ((G.inDeg X x : ℝ) / ((X.card - 1 : ℕ) : ℝ)) := by
  classical
  have : Nonempty {y : Fin n // y ∈ X.erase x} := nonempty_erase_of_two_le_card hX x
  have hdisj : (Finset.Icc s q : Set ℕ).PairwiseDisjoint fun m ↦
      Finset.univ.filter fun A : ElemSample X x q ↦ sampleRank G X x A = m := by
    intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro A ha hb
    exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
  have hunion : (Finset.univ.filter fun A : ElemSample X x q ↦
      A ∈ {A | s ≤ sampleRank G X x A}) =
      (Finset.Icc s q).biUnion fun m ↦
        Finset.univ.filter fun A : ElemSample X x q ↦ sampleRank G X x A = m := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Finset.mem_biUnion,
      Finset.mem_Icc]
    constructor
    · intro hge
      exact ⟨sampleRank G X x A, ⟨hge, sampleRank_le_q G X x A⟩, rfl⟩
    · rintro ⟨m, ⟨h1, _⟩, h2⟩; omega
  have hprob_m : ∀ m : ℕ,
      ((Finset.univ.filter fun A : ElemSample X x q ↦ sampleRank G X x A = m).card : ℝ) /
        (Fintype.card (ElemSample X x q) : ℝ) =
      binomTerm q m ((G.inDeg X x : ℝ) / ((X.card - 1 : ℕ) : ℝ)) := by
    intro m
    have h := sampleRank_eq_prob G X hX hx q m
    unfold elemSampleDist at h
    rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal] at h
    exact h
  unfold elemSampleDist
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, hunion,
    Finset.card_biUnion hdisj, Nat.cast_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun m _ ↦ hprob_m m

/-- Marginal law of a single coordinate `ω ⟨x, hx⟩` under `stage2SampleDist` equals
`elemSampleDist`. -/
theorem stage2SampleDist_eval_prob {n : ℕ} (X : Finset (Fin n)) (hX : 2 ≤ X.card) (q : ℕ)
    {x : Fin n} (hx : x ∈ X) (E : Set (ElemSample X x q)) :
    ((stage2SampleDist X hX q).toOuterMeasure
      {ω : Stage2Sample X q | ω ⟨x, hx⟩ ∈ E}).toReal =
      ((elemSampleDist X hX x q).toOuterMeasure E).toReal := by
  classical
  have : ∀ u : {v : Fin n // v ∈ X}, Nonempty {y : Fin n // y ∈ X.erase u.1} :=
    fun u ↦ nonempty_erase_of_two_le_card hX u.1
  have : Nonempty {y : Fin n // y ∈ X.erase x} := nonempty_erase_of_two_le_card hX x
  have hmap : (stage2SampleDist X hX q).map (fun ω : Stage2Sample X q ↦ ω ⟨x, hx⟩) =
      elemSampleDist X hX x q := by
    -- Restricting a uniform product PMF to a singleton coordinate gives the uniform coordinate PMF.
    let e : Stage2Sample X q ≃
        ElemSample X x q × ((u : {v : {u : Fin n // u ∈ X} // v ≠ ⟨x, hx⟩}) →
          ElemSample X u.1.1 q) :=
      { toFun := fun ω ↦ (ω ⟨x, hx⟩, fun u ↦ ω u.1)
        invFun := fun p u ↦ if hu : u = ⟨x, hx⟩ then hu ▸ p.1 else p.2 ⟨u, hu⟩
        left_inv := fun ω ↦ by
          funext u
          by_cases hu : u = ⟨x, hx⟩
          · subst hu; simp
          · simp [hu]
        right_inv := fun ⟨a, b⟩ ↦ by
          ext
          · simp
          · rename_i u l
            simp [u.2] }
    have hcomp : (fun ω : Stage2Sample X q ↦ ω ⟨x, hx⟩) = Prod.fst ∘ e := rfl
    rw [hcomp, ← PMF.map_comp, stage2SampleDist,
      PMF.uniformOfFintype_map_equiv e,
      Cslib.Probability.PMF.uniformOfFintype_prod_map_fst]
    rfl
  have hpre : {ω : Stage2Sample X q | ω ⟨x, hx⟩ ∈ E} =
      (fun ω : Stage2Sample X q ↦ ω ⟨x, hx⟩) ⁻¹' E := rfl
  rw [hpre, ← PMF.toOuterMeasure_map_apply, hmap]

/-- Independence of the samples for two distinct elements `x ≠ y` in `X`. -/
theorem stage2SampleDist_pair_indep {n : ℕ} (X : Finset (Fin n)) (hX : 2 ≤ X.card) (q : ℕ)
    {x y : Fin n} (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y)
    (Ex : Set (ElemSample X x q)) (Ey : Set (ElemSample X y q)) :
    ((stage2SampleDist X hX q).toOuterMeasure
      {ω : Stage2Sample X q | ω ⟨x, hx⟩ ∈ Ex ∧ ω ⟨y, hy⟩ ∈ Ey}).toReal =
      ((elemSampleDist X hX x q).toOuterMeasure Ex).toReal *
      ((elemSampleDist X hX y q).toOuterMeasure Ey).toReal := by
  classical
  have : ∀ u : {v : Fin n // v ∈ X}, Nonempty {z : Fin n // z ∈ X.erase u.1} :=
    fun u ↦ nonempty_erase_of_two_le_card hX u.1
  have : Nonempty {z : Fin n // z ∈ X.erase x} := nonempty_erase_of_two_le_card hX x
  have : Nonempty {z : Fin n // z ∈ X.erase y} := nonempty_erase_of_two_le_card hX y
  have hne : (⟨x, hx⟩ : {u : Fin n // u ∈ X}) ≠ ⟨y, hy⟩ := fun h ↦ hxy (congrArg Subtype.val h)
  let Rest := (u : {v : {u : Fin n // u ∈ X} // v ≠ ⟨x, hx⟩ ∧ v ≠ ⟨y, hy⟩}) →
    ElemSample X u.1.1 q
  let e : Stage2Sample X q ≃ (ElemSample X x q × ElemSample X y q) × Rest :=
    { toFun := fun ω ↦ ((ω ⟨x, hx⟩, ω ⟨y, hy⟩), fun u ↦ ω u.1)
      invFun := fun p u ↦
        if h1 : u = ⟨x, hx⟩ then h1 ▸ p.1.1
        else if h2 : u = ⟨y, hy⟩ then h2 ▸ p.1.2
        else p.2 ⟨u, h1, h2⟩
      left_inv := fun ω ↦ by
        funext u
        by_cases h1 : u = ⟨x, hx⟩
        · subst h1; simp
        · by_cases h2 : u = ⟨y, hy⟩
          · subst h2; simp [h1]
          · simp [h1, h2]
      right_inv := fun ⟨⟨a, b⟩, r⟩ ↦ by
        ext
        · simp
        · simp [hne.symm]
        · rename_i u l
          simp [u.2.1, u.2.2] }
  have hmap : (stage2SampleDist X hX q).map
      (fun ω : Stage2Sample X q ↦ (ω ⟨x, hx⟩, ω ⟨y, hy⟩)) =
      PMF.uniformOfFintype (ElemSample X x q × ElemSample X y q) := by
    have hcomp : (fun ω : Stage2Sample X q ↦ (ω ⟨x, hx⟩, ω ⟨y, hy⟩)) = Prod.fst ∘ e := rfl
    rw [hcomp, ← PMF.map_comp, stage2SampleDist, PMF.uniformOfFintype_map_equiv e,
      Cslib.Probability.PMF.uniformOfFintype_prod_map_fst]
  have hpre : {ω : Stage2Sample X q | ω ⟨x, hx⟩ ∈ Ex ∧ ω ⟨y, hy⟩ ∈ Ey} =
      (fun ω : Stage2Sample X q ↦ (ω ⟨x, hx⟩, ω ⟨y, hy⟩)) ⁻¹' (Ex ×ˢ Ey) := rfl
  rw [hpre, ← PMF.toOuterMeasure_map_apply, hmap,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal,
    elemSampleDist, elemSampleDist,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hfilt : (Finset.univ.filter fun p : ElemSample X x q × ElemSample X y q ↦
      p ∈ Ex ×ˢ Ey) =
      (Finset.univ.filter fun a : ElemSample X x q ↦ a ∈ Ex) ×ˢ
      (Finset.univ.filter fun b : ElemSample X y q ↦ b ∈ Ey) := by
    ext ⟨a, b⟩
    simp
  rw [hfilt, Finset.card_product, Fintype.card_prod]
  push_cast
  ring

/-- Independence of `ω ⟨m, hm⟩` from any event depending only on the remaining coordinates
`u ≠ ⟨m, hm⟩`. -/
theorem stage2SampleDist_indep_rest {n : ℕ} (X : Finset (Fin n)) (hX : 2 ≤ X.card) (q : ℕ)
    {m : Fin n} (hm : m ∈ X)
    (Em : Set (ElemSample X m q)) (Erest : Set (Stage2Sample X q))
    (hrest : ∀ ω₁ ω₂ : Stage2Sample X q,
      (∀ u : {v : Fin n // v ∈ X}, u ≠ ⟨m, hm⟩ → ω₁ u = ω₂ u) → (ω₁ ∈ Erest ↔ ω₂ ∈ Erest)) :
    ((stage2SampleDist X hX q).toOuterMeasure
      {ω : Stage2Sample X q | ω ⟨m, hm⟩ ∈ Em ∧ ω ∈ Erest}).toReal =
      ((elemSampleDist X hX m q).toOuterMeasure Em).toReal *
      ((stage2SampleDist X hX q).toOuterMeasure Erest).toReal := by
  classical
  have : ∀ u : {v : Fin n // v ∈ X}, Nonempty {z : Fin n // z ∈ X.erase u.1} :=
    fun u ↦ nonempty_erase_of_two_le_card hX u.1
  have : Nonempty {z : Fin n // z ∈ X.erase m} := nonempty_erase_of_two_le_card hX m
  let Rest := (u : {v : {u : Fin n // u ∈ X} // v ≠ ⟨m, hm⟩}) → ElemSample X u.1.1 q
  let e : Stage2Sample X q ≃ ElemSample X m q × Rest :=
    { toFun := fun ω ↦ (ω ⟨m, hm⟩, fun u ↦ ω u.1)
      invFun := fun p u ↦ if h1 : u = ⟨m, hm⟩ then h1 ▸ p.1 else p.2 ⟨u, h1⟩
      left_inv := fun ω ↦ by
        funext u
        by_cases h1 : u = ⟨m, hm⟩
        · subst h1; simp
        · simp [h1]
      right_inv := fun ⟨a, r⟩ ↦ by
        ext
        · simp
        · rename_i u l; simp [u.2] }
  let a₀ : ElemSample X m q := Classical.arbitrary _
  let Erest' : Set Rest := {r | e.symm (a₀, r) ∈ Erest}
  have hmem_rest : ∀ ω : Stage2Sample X q, ω ∈ Erest ↔ (e ω).2 ∈ Erest' := by
    intro ω
    refine hrest ω (e.symm (a₀, (e ω).2)) fun u hu ↦ ?_
    simp [e, hu]
  have hbij_both : (Finset.univ.filter fun ω : Stage2Sample X q ↦
      ω ∈ {ω | ω ⟨m, hm⟩ ∈ Em ∧ ω ∈ Erest}).card =
      (Finset.univ.filter fun a : ElemSample X m q ↦ a ∈ Em).card *
      (Finset.univ.filter fun r : Rest ↦ r ∈ Erest').card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun ω _ ↦ e ω) ?_ ?_ ?_
    · intro ω hω
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hω).2
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_rest ω).mp h2⟩⟩
    · intro a _ b _ h; exact e.injective h
    · intro ⟨a, r⟩ har
      obtain ⟨ha, hr⟩ := Finset.mem_product.mp har
      refine ⟨e.symm (a, r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
        e.apply_symm_apply _⟩
      · simpa [e] using (Finset.mem_filter.mp ha).2
      · rw [hmem_rest, e.apply_symm_apply]
        exact (Finset.mem_filter.mp hr).2
  have hbij_rest : (Finset.univ.filter fun ω : Stage2Sample X q ↦ ω ∈ Erest).card =
      Fintype.card (ElemSample X m q) *
      (Finset.univ.filter fun r : Rest ↦ r ∈ Erest').card := by
    have : Fintype.card (ElemSample X m q) = (Finset.univ : Finset (ElemSample X m q)).card := rfl
    rw [this, ← Finset.card_product]
    refine Finset.card_bij (fun ω _ ↦ e ω) ?_ ?_ ?_
    · intro ω hω
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_rest ω).mp (Finset.mem_filter.mp hω).2⟩⟩
    · intro a _ b _ h; exact e.injective h
    · intro ⟨a, r⟩ har
      obtain ⟨_, hr⟩ := Finset.mem_product.mp har
      refine ⟨e.symm (a, r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply _⟩
      rw [hmem_rest, e.apply_symm_apply]
      exact (Finset.mem_filter.mp hr).2
  have hcard_tot : Fintype.card (Stage2Sample X q) =
      Fintype.card (ElemSample X m q) * Fintype.card Rest := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  unfold stage2SampleDist elemSampleDist
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal,
    hbij_both, hbij_rest, hcard_tot]
  have hpos : (Fintype.card (ElemSample X m q) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set a : ℝ := ((Finset.univ.filter fun x : ElemSample X m q ↦ x ∈ Em).card : ℝ)
  set b : ℝ := ((Finset.univ.filter fun r : Rest ↦ r ∈ Erest').card : ℝ)
  set c : ℝ := (Fintype.card (ElemSample X m q) : ℝ)
  set d : ℝ := (Fintype.card Rest : ℝ)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
  change (a * b) / (c * d) = (a / c) * ((c * b) / (c * d))
  have hcancel : (c * b) / (c * d) = b / d := mul_div_mul_left b d hpos
  rw [hcancel]
  ring

/-! ### Counterexample 1: Disproof of Literal Lemma 13 (`lem:pairwise-comparison-high-prob`) -/

/-- Exact sample count bounds for `k = 4, c = 1`: `3 * 4^(2 * 1) * log 4 ∈ (66, 67)`. -/
theorem lemma13_counterexample_sample_count :
    Nat.floor (3 * (4 : ℝ) ^ (2 * (1 : ℝ)) * Real.log 4) = 66 ∧
    Nat.ceil (3 * (4 : ℝ) ^ (2 * (1 : ℝ)) * Real.log 4) = 67 := by
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    ring
  have hval : 3 * (4 : ℝ) ^ (2 * (1 : ℝ)) * Real.log 4 = 96 * Real.log 2 := by
    rw [hlog4]
    norm_num
    ring
  have hlo : (66 : ℝ) < 96 * Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hhi : 96 * Real.log 2 < (67 : ℝ) := by
    have := Real.log_two_lt_d9
    linarith
  rw [hval]
  constructor
  · exact Nat.floor_eq_iff (by linarith) |>.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  · exact Nat.ceil_eq_iff (by norm_num) |>.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩

/-- **Counterexample to literal Lemma 13** (`lem:pairwise-comparison-high-prob`,
`main.tex:449-451`): on a valid `Instance 16 4` satisfying all standing (`n = 16 > 2 * 4 + 1`)
and local (`|X| = 16 ≤ 4^(1 + 1)`, `c = 1 ∈ (0, 1]`, `r_i - r_j = 1 ≥ 4^(1 - 1)`) hypotheses,
for both `q = ⌊3 * 4^2 * log 4⌋ = 66` and `q = ⌈3 * 4^2 * log 4⌉ = 67`, the probability that
`w_i > w_j` is strictly less than `1 - 1 / 4^(2 + 1)`. -/
theorem pairwiseComparison_literal_counterexample (q : ℕ) (hq : q = 66 ∨ q = 67) :
    let I : Instance 16 4 := Instance.transitive 16 4 (by omega)
    let x_i : Fin 16 := ⟨7, by omega⟩
    let x_j : Fin 16 := ⟨8, by omega⟩
    (I.graph.rank x_i : ℝ) - (I.graph.rank x_j : ℝ) ≥ (4 : ℝ) ^ (1 - (1 : ℝ)) ∧
    ((stage2SampleDist (Finset.univ : Finset (Fin 16)) (by decide) q).toOuterMeasure
      {ω | sampleRank I.graph Finset.univ x_i (ω ⟨x_i, Finset.mem_univ _⟩) >
           sampleRank I.graph Finset.univ x_j (ω ⟨x_j, Finset.mem_univ _⟩)}).toReal <
      1 - 1 / (4 : ℝ) ^ (2 + (1 : ℝ)) := by
  intro I x_i x_j
  have hri : I.graph.rank x_i = 8 := by
    rw [Instance.transitive_graph, CompGraph.transitive_rank]
    rfl
  have hrj : I.graph.rank x_j = 7 := by
    rw [Instance.transitive_graph, CompGraph.transitive_rank]
    rfl
  refine ⟨by rw [hri, hrj]; norm_num, ?_⟩
  set μ := stage2SampleDist (Finset.univ : Finset (Fin 16)) (by decide) q
  set Egt : Set (Stage2Sample (Finset.univ : Finset (Fin 16)) q) :=
    {ω | sampleRank I.graph Finset.univ x_i (ω ⟨x_i, Finset.mem_univ _⟩) >
         sampleRank I.graph Finset.univ x_j (ω ⟨x_j, Finset.mem_univ _⟩)}
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ Egt
  suffices hfail : (1 / 64 : ℝ) < (μ.toOuterMeasure Egtᶜ).toReal by
    have hpow : (4 : ℝ) ^ (2 + (1 : ℝ)) = 64 := by norm_num
    rw [hpow]
    linarith
  -- Bound Pr[w_i ≤ w_j] from below by Pr[w_i ∈ {31,32,33} ∧ w_j ∈ {q-33, q-32, q-31}].
  set B_i : Finset ℕ := {31, 32, 33}
  set B_j : Finset ℕ := {q - 33, q - 32, q - 31}
  set Ei : Set (ElemSample (Finset.univ : Finset (Fin 16)) x_i q) :=
    {A | sampleRank I.graph Finset.univ x_i A ∈ B_i}
  set Ej : Set (ElemSample (Finset.univ : Finset (Fin 16)) x_j q) :=
    {A | sampleRank I.graph Finset.univ x_j A ∈ B_j}
  have hsub : {ω : Stage2Sample (Finset.univ : Finset (Fin 16)) q |
      ω ⟨x_i, Finset.mem_univ _⟩ ∈ Ei ∧ ω ⟨x_j, Finset.mem_univ _⟩ ∈ Ej} ⊆ Egtᶜ := by
    intro ω ⟨h1, h2⟩
    change ¬ (sampleRank I.graph Finset.univ x_j (ω ⟨x_j, Finset.mem_univ _⟩) <
              sampleRank I.graph Finset.univ x_i (ω ⟨x_i, Finset.mem_univ _⟩))
    simp only [Ei, Ej, Set.mem_ofPred_eq, B_i, B_j, Finset.mem_insert,
      Finset.mem_singleton] at h1 h2
    omega
  have hmono := Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ hsub
  have hind := stage2SampleDist_pair_indep (Finset.univ : Finset (Fin 16)) (by decide) q
    (Finset.mem_univ x_i) (Finset.mem_univ x_j) (by decide) Ei Ej
  -- Compute Pr[w_i ∈ B_i] and Pr[w_j ∈ B_j] as sums of 3 exact binomial terms.
  have hsum_set : ∀ (x : Fin 16) (S : Finset ℕ),
      ((elemSampleDist (Finset.univ : Finset (Fin 16)) (by decide) x q).toOuterMeasure
        {A | sampleRank I.graph Finset.univ x A ∈ S}).toReal =
      ∑ m ∈ S, binomTerm q m ((I.graph.rank x : ℝ) / 15) := by
    intro x S
    classical
    have : Nonempty {y : Fin 16 // y ∈ (Finset.univ : Finset (Fin 16)).erase x} :=
      nonempty_erase_of_two_le_card (by decide) x
    have hdisj : (S : Set ℕ).PairwiseDisjoint fun m ↦
        Finset.univ.filter fun A : ElemSample (Finset.univ : Finset (Fin 16)) x q ↦
          sampleRank I.graph Finset.univ x A = m := by
      intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro A ha hb
      exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
    have hunion : (Finset.univ.filter fun A : ElemSample (Finset.univ : Finset (Fin 16)) x q ↦
        A ∈ {A | sampleRank I.graph Finset.univ x A ∈ S}) =
        S.biUnion fun m ↦ Finset.univ.filter fun A ↦ sampleRank I.graph Finset.univ x A = m := by
      ext A; simp
    have hprob_m : ∀ m : ℕ,
        ((Finset.univ.filter fun A : ElemSample (Finset.univ : Finset (Fin 16)) x q ↦
          sampleRank I.graph Finset.univ x A = m).card : ℝ) /
          (Fintype.card (ElemSample (Finset.univ : Finset (Fin 16)) x q) : ℝ) =
        binomTerm q m ((I.graph.rank x : ℝ) / 15) := by
      intro m
      have h := sampleRank_eq_prob I.graph (Finset.univ : Finset (Fin 16)) (by decide)
        (Finset.mem_univ x) q m
      unfold elemSampleDist at h
      rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal] at h
      simpa [CompGraph.rank_eq_inDeg_univ] using h
    unfold elemSampleDist
    rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, hunion,
      Finset.card_biUnion hdisj, Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun m _ ↦ hprob_m m
  have hpi : ((elemSampleDist (Finset.univ : Finset (Fin 16)) (by decide) x_i q).toOuterMeasure
      Ei).toReal = ∑ m ∈ B_i, binomTerm q m (8 / 15 : ℝ) := by
    simpa [Ei, hri] using hsum_set x_i B_i
  have hpj : ((elemSampleDist (Finset.univ : Finset (Fin 16)) (by decide) x_j q).toOuterMeasure
      Ej).toReal = ∑ m ∈ B_j, binomTerm q m (7 / 15 : ℝ) := by
    simpa [Ej, hrj] using hsum_set x_j B_j
  have hsymm_term : ∀ m ≤ q, binomTerm q (q - m) (7 / 15 : ℝ) = binomTerm q m (8 / 15 : ℝ) := by
    intro m hmq
    unfold binomTerm
    rw [Nat.choose_symm hmq, Nat.sub_sub_self hmq]
    norm_num
    ring
  have hsum3 : ∀ {a b c : ℕ} (f : ℕ → ℝ), a ≠ b → a ≠ c → b ≠ c →
      ∑ m ∈ ({a, b, c} : Finset ℕ), f m = f a + f b + f c := by
    intro a b c f h1 h2 h3
    rw [Finset.sum_insert (by simp [h1, h2]), Finset.sum_insert (by simp [h3]),
      Finset.sum_singleton]
    ring
  have hp_eq : ((elemSampleDist (Finset.univ : Finset (Fin 16)) (by decide) x_j q).toOuterMeasure
      Ej).toReal =
      ((elemSampleDist (Finset.univ : Finset (Fin 16)) (by decide) x_i q).toOuterMeasure
        Ei).toReal := by
    rw [hpi, hpj]
    rcases hq with rfl | rfl
    · rw [hsum3 _ (by decide) (by decide) (by decide),
        hsum3 _ (by decide) (by decide) (by decide)]
      have h31 := hsymm_term 31 (by omega)
      have h32 := hsymm_term 32 (by omega)
      have h33 := hsymm_term 33 (by omega)
      linarith
    · rw [hsum3 _ (by decide) (by decide) (by decide),
        hsum3 _ (by decide) (by decide) (by decide)]
      have h31 := hsymm_term 31 (by omega)
      have h32 := hsymm_term 32 (by omega)
      have h33 := hsymm_term 33 (by omega)
      linarith
  have hgt_eighth : (1 / 8 : ℝ) <
      ((elemSampleDist (Finset.univ : Finset (Fin 16)) (by decide) x_i q).toOuterMeasure
        Ei).toReal := by
    rw [hpi]
    rw [hsum3 _ (by decide) (by decide) (by decide)]
    have hchoose : ∀ a b c : ℕ, b ≤ a →
        c * b.factorial * (a - b).factorial = a.factorial → a.choose b = c := by
      intro a b c hba heq
      have h1 := Nat.choose_mul_factorial_mul_factorial hba
      have hpos1 : 0 < b.factorial := Nat.factorial_pos b
      have hpos2 : 0 < (a - b).factorial := Nat.factorial_pos (a - b)
      have hmul : a.choose b * (b.factorial * (a - b).factorial) =
          c * (b.factorial * (a - b).factorial) := by
        calc a.choose b * (b.factorial * (a - b).factorial)
            = a.choose b * b.factorial * (a - b).factorial := by ring
          _ = a.factorial := h1
          _ = c * b.factorial * (a - b).factorial := heq.symm
          _ = c * (b.factorial * (a - b).factorial) := by ring
      exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hpos1 hpos2) hmul
    rcases hq with rfl | rfl
    · have hc31 : Nat.choose 66 31 = 6406484391866534976 :=
        hchoose 66 31 _ (by omega) (by norm_num [Nat.factorial])
      have hc32 : Nat.choose 66 32 = 7007092303604022630 :=
        hchoose 66 32 _ (by omega) (by norm_num [Nat.factorial])
      have hc33 : Nat.choose 66 33 = 7219428434016265740 :=
        hchoose 66 33 _ (by omega) (by norm_num [Nat.factorial])
      simp only [binomTerm, hc31, hc32, hc33]
      norm_num
    · have hc31 : Nat.choose 67 31 = 11923179284862717872 :=
        hchoose 67 31 _ (by omega) (by norm_num [Nat.factorial])
      have hc32 : Nat.choose 67 32 = 13413576695470557606 :=
        hchoose 67 32 _ (by omega) (by norm_num [Nat.factorial])
      have hc33 : Nat.choose 67 33 = 14226520737620288370 :=
        hchoose 67 33 _ (by omega) (by norm_num [Nat.factorial])
      simp only [binomTerm, hc31, hc32, hc33]
      norm_num
  have hprod_gt : (1 / 64 : ℝ) <
      ((elemSampleDist (Finset.univ : Finset (Fin 16)) (by decide) x_i q).toOuterMeasure
        Ei).toReal *
      ((elemSampleDist (Finset.univ : Finset (Fin 16)) (by decide) x_j q).toOuterMeasure
        Ej).toReal := by
    rw [hp_eq]
    nlinarith
  linarith

end Papers.arxiv_2409_06014

end
