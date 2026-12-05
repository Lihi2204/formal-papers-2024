module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Krivelevich, Alan Lew, Peleg
   Michaeli, "Minimum degree conditions for graph rigidity", arXiv:2412.14364,
   https://arxiv.org/abs/2412.14364, DOI: https://doi.org/10.1112/blms.70279. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2412_14364.Preliminaries

/-!
# Uniform Subset Expansion and Random Coloring Distribution Setup

Formalization of uniform random $K$-subset expansion, the probability vector $\mathbf{q}$, and
the product probability distribution over $(d + 1)$-colorings from Section 4.1 (`dirac.tex`,
lines 643--646 and 904--1010) of Michael Krivelevich, Alan Lew, and Peleg Michaeli, *Minimum
degree conditions for graph rigidity* (`arXiv:2412.14364`), under standard Lean axioms:

1. **External neighborhoods and random uniform subset expansion**: `externalNeighbors` and
   concentration of $|N_G(U)|$ for a uniform $K$-subset $U \subseteq V$ when
   $d \le \delta(G) \le \Delta(G) \le n / (4K)$.
2. **Probability vector $\mathbf{q}$**: `randomColWeight` and marginal lower bounds
   $q_i \ge 1 / (2d)$ and $q_i \ge 1 / (4d')$.
3. **Product $(d + 1)$-coloring distribution**: `randomColSubset` ($|V'| \ge |V| - d$),
   `randomColMeasure`, mutual independence across $v \in V'$, marginal lower bounds
   $\mathbb{P}(v \in V_i) \ge 1 / (2d)$, and subset-avoidance bounds.

## Main declarations

* `Papers.«arxiv-2412.14364».externalNeighbors`,
  `Papers.«arxiv-2412.14364».card_filter_externalNeighbors_le_of_powersetCard`,
  `Papers.«arxiv-2412.14364».card_filter_externalNeighbors_lt_of_powersetCard`,
  `Papers.«arxiv-2412.14364».card_filter_externalNeighbors_ge_of_powersetCard`.
* `Papers.«arxiv-2412.14364».randomColWeight`,
  `Papers.«arxiv-2412.14364».randomColWeight_ge_one_div_two_mul`,
  `Papers.«arxiv-2412.14364».randomColWeight_ge_one_div_four_mul_sub`,
  `Papers.«arxiv-2412.14364».randomColWeight_bounds`.
* `Papers.«arxiv-2412.14364».randomColSubset`,
  `Papers.«arxiv-2412.14364».card_randomColSubset_ge`,
  `Papers.«arxiv-2412.14364».randomColMeasure`,
  `Papers.«arxiv-2412.14364».iIndepFun_randomColMeasure_subset`,
  `Papers.«arxiv-2412.14364».iIndepSet_randomColMeasure_mem`,
  `Papers.«arxiv-2412.14364».randomColMeasure_real_mem_ge`,
  `Papers.«arxiv-2412.14364».randomColMeasure_real_disjoint`.

## Source correspondence

* Notation (`dirac.tex`, lines 643--646): `externalNeighbors`.
* Section 4.1 (`dirac.tex`, lines 904--961, `\label{lem:random_uniform_subset}`):
  `card_filter_externalNeighbors_le_of_powersetCard`,
  `card_filter_externalNeighbors_lt_of_powersetCard`,
  `card_filter_externalNeighbors_ge_of_powersetCard`.
* Section 4.1 (`dirac.tex`, lines 977--1003, `\label{claim:vector_q}`):
  `randomColWeight`, `randomColWeight_ge_one_div_two_mul`,
  `randomColWeight_ge_one_div_four_mul_sub`, `randomColWeight_bounds`.
* Section 4.1 (`dirac.tex`, lines 969--1010, first item of `\label{lem:randomcol}`):
  `randomColSubset`, `randomColMeasure`, `iIndepFun_randomColMeasure_subset`,
  `iIndepSet_randomColMeasure_mem`, `randomColMeasure_real_mem_ge`,
  `randomColMeasure_real_disjoint`.

-/

public section

open Finset MeasureTheory
open scoped ProbabilityTheory ENNReal

namespace Papers.arxiv_2412_14364

/-! ### 1. External neighborhoods and expansion of uniform random subsets -/

section UniformSubsetExpansion

/-- The external neighborhood $N_G(A)$ of a vertex set $A \subseteq V$: all vertices outside $A$
that are adjacent in $G$ to at least one vertex of $A$. -/
def externalNeighbors {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) : Finset V :=
  (A.biUnion (fun u ↦ G.neighborFinset u)) \ A

theorem externalNeighbors_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) :
    externalNeighbors G A = (A.biUnion (fun u ↦ G.neighborFinset u)) \ A := by rfl

@[simp, grind =]
theorem mem_externalNeighbors_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {A : Finset V} {v : V} :
    v ∈ externalNeighbors G A ↔ v ∉ A ∧ ∃ u ∈ A, G.Adj u v := by
  simp only [externalNeighbors, Finset.mem_sdiff, Finset.mem_biUnion,
    SimpleGraph.mem_neighborFinset, and_comm]

/-- The external neighborhood $N_G(A)$ is disjoint from $A$. -/
theorem disjoint_externalNeighbors_self {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    Disjoint (externalNeighbors G A) A :=
  Finset.sdiff_disjoint

private def dirOutNeighbors {V : Type*} [DecidableEq V] (F : V → Finset V) (A : Finset V) :
    Finset V :=
  (A.biUnion F) \ A

private lemma dirOutNeighbors_subset_externalNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {F : V → Finset V}
    (hF : ∀ u : V, F u ⊆ G.neighborFinset u) (A : Finset V) :
    dirOutNeighbors F A ⊆ externalNeighbors G A :=
  Finset.sdiff_subset_sdiff (Finset.biUnion_mono fun u _ ↦ hF u) Finset.Subset.rfl

private lemma card_dirOutNeighbors_insert_bounds {V : Type*} [DecidableEq V] {F : V → Finset V}
    {d : ℕ} (hFcard : ∀ u : V, (F u).card ≤ d) (A₀ : Finset V) (w : V) :
    ((dirOutNeighbors F A₀).card : ℝ) - 1 ≤ ((dirOutNeighbors F (insert w A₀)).card : ℝ) ∧
      ((dirOutNeighbors F (insert w A₀)).card : ℝ) ≤ ((dirOutNeighbors F A₀).card : ℝ) + d := by
  set N₀ := dirOutNeighbors F A₀
  set N₁ := dirOutNeighbors F (insert w A₀)
  have hlow_sub : N₀.erase w ⊆ N₁ := fun z hz ↦ by
    rcases Finset.mem_erase.mp hz with ⟨hzw, hzN₀⟩
    rcases Finset.mem_sdiff.mp hzN₀ with ⟨hzB, hzA₀⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.biUnion_subset_biUnion_of_subset_left F
      (Finset.subset_insert w A₀) hzB, by simp [hzw, hzA₀]⟩
  have hlow_nat : N₀.card ≤ N₁.card + 1 := by
    calc N₀.card ≤ (insert w (N₀.erase w)).card :=
          Finset.card_le_card fun z hz ↦ by
            by_cases hzw : z = w
            · exact hzw ▸ Finset.mem_insert_self w (N₀.erase w)
            · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzw, hz⟩)
      _ ≤ (N₀.erase w).card + 1 := Finset.card_insert_le w _
      _ ≤ N₁.card + 1 := Nat.add_le_add_right (Finset.card_le_card hlow_sub) 1
  have hhigh_sub : N₁ ⊆ N₀ ∪ F w := fun z hz ↦ by
    rcases Finset.mem_sdiff.mp hz with ⟨hzB, hzins⟩
    have hzA₀ : z ∉ A₀ := fun h ↦ hzins (Finset.mem_insert_of_mem h)
    rw [Finset.biUnion_insert] at hzB
    rcases Finset.mem_union.mp hzB with hzFw | hzBA₀
    · exact Finset.mem_union_right _ hzFw
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hzBA₀, hzA₀⟩)
  have hhigh_nat : N₁.card ≤ N₀.card + d :=
    (Finset.card_le_card hhigh_sub).trans
      ((Finset.card_union_le N₀ (F w)).trans (Nat.add_le_add_left (hFcard w) N₀.card))
  have hlow_r : (N₀.card : ℝ) ≤ (N₁.card : ℝ) + 1 := by exact_mod_cast hlow_nat
  have hhigh_r : (N₁.card : ℝ) ≤ (N₀.card : ℝ) + (d : ℝ) := by exact_mod_cast hhigh_nat
  exact ⟨by linarith, hhigh_r⟩

private lemma abs_card_dirOutNeighbors_sub_le {V : Type*} [DecidableEq V] {F : V → Finset V}
    {d K : ℕ} (hFcard : ∀ u : V, (F u).card ≤ d) {A B : Finset V} (hA : A.card = K)
    (hB : B.card = K) (hsymm : (symmDiff A B).card = 2) :
    |((dirOutNeighbors F A).card : ℝ) - ((dirOutNeighbors F B).card : ℝ)| ≤ (d : ℝ) + 1 := by
  have hsd_eq : symmDiff A B = (A \ B) ∪ (B \ A) := Finset.symmDiff_def A B
  have hdisj_sd : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_sdiff.mp hx1).1
  have hcard_sd : (A \ B).card + (B \ A).card = 2 := by
    rw [← Finset.card_union_of_disjoint hdisj_sd, ← hsd_eq, hsymm]
  have hA_split : (A ∩ B).card + (A \ B).card = K := by
    rw [Finset.card_inter_add_card_sdiff, hA]
  have hB_split : (A ∩ B).card + (B \ A).card = K := by
    rw [Finset.inter_comm, Finset.card_inter_add_card_sdiff, hB]
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (show (A \ B).card = 1 by omega)
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (show (B \ A).card = 1 by omega)
  have hA_eq : A = insert a (A ∩ B) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_inter]
    have ha' : x ∈ A \ B ↔ x = a := by rw [ha, Finset.mem_singleton]
    rw [Finset.mem_sdiff] at ha'
    tauto
  have hB_eq : B = insert b (A ∩ B) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_inter]
    have hb' : x ∈ B \ A ↔ x = b := by rw [hb, Finset.mem_singleton]
    rw [Finset.mem_sdiff] at hb'
    tauto
  have h1 := card_dirOutNeighbors_insert_bounds hFcard (A ∩ B) a
  have h2 := card_dirOutNeighbors_insert_bounds hFcard (A ∩ B) b
  have hsub : |((dirOutNeighbors F (insert a (A ∩ B))).card : ℝ) -
      ((dirOutNeighbors F (insert b (A ∩ B))).card : ℝ)| ≤ (d : ℝ) + 1 := by
    rw [abs_le]; constructor <;> linarith
  rwa [← hA_eq, ← hB_eq] at hsub

private lemma card_filter_mem_powersetCard {V : Type*} [Fintype V] [DecidableEq V] {K : ℕ}
    (u : V) :
    Fintype.card V *
      #(((Finset.univ : Finset V).powersetCard K).filter (fun U ↦ u ∈ U)) =
      #((Finset.univ : Finset V).powersetCard K) * K := by
  let Ω := (Finset.univ : Finset V).powersetCard K
  have hsame : ∀ w : V, #(Ω.filter (fun U ↦ w ∈ U)) = #(Ω.filter (fun U ↦ u ∈ U)) := fun w ↦ by
    let σ := Equiv.swap w u
    refine Finset.card_bij (fun U _ ↦ U.map σ.toEmbedding) (fun U hU ↦ ?_) (fun U₁ _ U₂ _ h ↦ ?_)
      (fun U hU ↦ ?_)
    · rcases Finset.mem_filter.mp hU with ⟨hUΩ, hwU⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [Finset.card_map, (Finset.mem_powersetCard.mp hUΩ).2]⟩,
        Finset.mem_map.mpr ⟨w, hwU, by simp [σ]⟩⟩
    · ext x; simpa using Finset.ext_iff.mp h (σ x)
    · rcases Finset.mem_filter.mp hU with ⟨hUΩ, huU⟩
      exact ⟨U.map σ.toEmbedding, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_map, (Finset.mem_powersetCard.mp hUΩ).2]⟩,
        Finset.mem_map.mpr ⟨u, huU, by simp [σ]⟩⟩, by ext x; simp [σ]⟩
  calc Fintype.card V * #(Ω.filter (fun U ↦ u ∈ U))
      = ∑ w : V, #(Ω.filter (fun U ↦ w ∈ U)) := by simp [hsame]
    _ = ∑ w : V, ∑ U ∈ Ω, (if w ∈ U then 1 else 0) := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
    _ = ∑ U ∈ Ω, ∑ w : V, (if w ∈ U then 1 else 0) := Finset.sum_comm
    _ = #Ω * K := by
        have hU : ∀ U ∈ Ω, (∑ w : V, if w ∈ U then 1 else 0) = K := fun U hU ↦ by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            ← Finset.card_eq_sum_ones, (Finset.mem_powersetCard.mp hU).2]
        rw [Finset.sum_congr rfl hU, Finset.sum_const, smul_eq_mul]

private lemma card_filter_mem_pair_powersetCard {V : Type*} [Fintype V] [DecidableEq V] {K : ℕ}
    {u₁ u₂ : V} (hne : u₁ ≠ u₂) :
    (Fintype.card V * (Fintype.card V - 1)) *
      #(((Finset.univ : Finset V).powersetCard K).filter (fun U ↦ u₁ ∈ U ∧ u₂ ∈ U)) =
      #((Finset.univ : Finset V).powersetCard K) * (K * (K - 1)) := by
  let Ω := (Finset.univ : Finset V).powersetCard K
  have hpair_val : ∀ {a b : V}, a ≠ b →
      #(Ω.filter (fun U ↦ a ∈ U ∧ b ∈ U)) =
        if 2 ≤ K then (Fintype.card V - 2).choose (K - 2) else 0 := by
    intro a b hab
    split_ifs with hK2
    · have hcard_er : (((Finset.univ : Finset V).erase a).erase b).card = Fintype.card V - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
          Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
        omega
      rw [← hcard_er, ← Finset.card_powersetCard]
      refine Finset.card_bij (fun U _ ↦ (U.erase a).erase b) (fun U hU ↦ ?_)
        (fun U₁ hU₁ U₂ hU₂ heq ↦ ?_) (fun R hR ↦ ?_)
      · rcases Finset.mem_filter.mp hU with ⟨hUΩ, haU, hbU⟩
        refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase b
          (Finset.erase_subset_erase a (Finset.subset_univ U)), ?_⟩
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hbU⟩),
          Finset.card_erase_of_mem haU, (Finset.mem_powersetCard.mp hUΩ).2]
        omega
      · rcases (Finset.mem_filter.mp hU₁).2 with ⟨ha₁, hb₁⟩
        rcases (Finset.mem_filter.mp hU₂).2 with ⟨ha₂, hb₂⟩
        have h1 : insert b ((U₁.erase a).erase b) = U₁.erase a :=
          Finset.insert_erase (Finset.mem_erase.mpr ⟨hab.symm, hb₁⟩)
        have h2 : insert b ((U₂.erase a).erase b) = U₂.erase a :=
          Finset.insert_erase (Finset.mem_erase.mpr ⟨hab.symm, hb₂⟩)
        have heq' : U₁.erase a = U₂.erase a := by rw [← h1, ← h2, heq]
        rw [← Finset.insert_erase ha₁, ← Finset.insert_erase ha₂, heq']
      · rcases Finset.mem_powersetCard.mp hR with ⟨hRsub, hRcard⟩
        have hbR : b ∉ R := fun h ↦ (Finset.mem_erase.mp (hRsub h)).1 rfl
        have haR : a ∉ R := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (hRsub h)).2).1 rfl
        refine ⟨insert a (insert b R), Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self a _,
          Finset.mem_insert_of_mem (Finset.mem_insert_self b R)⟩, ?_⟩
        · rw [Finset.card_insert_of_notMem (by simp [hab, haR]),
            Finset.card_insert_of_notMem hbR, hRcard]
          omega
        · rw [Finset.erase_insert (by simp [hab, haR]), Finset.erase_insert hbR]
    · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun U hU ⟨haU, hbU⟩ ↦ ?_)
      have hle : ({a, b} : Finset V).card ≤ U.card := Finset.card_le_card fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact haU
        · exact (Finset.mem_singleton.mp hx') ▸ hbU
      rw [Finset.card_pair hab, (Finset.mem_powersetCard.mp hU).2] at hle
      omega
  have hoff_card : (Finset.univ : Finset V).offDiag.card =
      Fintype.card V * (Fintype.card V - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ]
    rcases Fintype.card V with _ | m
    · rfl
    · rw [Nat.add_sub_cancel, mul_add, mul_one, Nat.add_sub_cancel]
  calc (Fintype.card V * (Fintype.card V - 1)) * #(Ω.filter (fun U ↦ u₁ ∈ U ∧ u₂ ∈ U))
      = ∑ p ∈ (Finset.univ : Finset V).offDiag, #(Ω.filter (fun U ↦ p.1 ∈ U ∧ p.2 ∈ U)) := by
        rw [Finset.sum_congr rfl fun p hp ↦
          (hpair_val (Finset.mem_offDiag.mp hp).2.2).trans (hpair_val hne).symm,
          Finset.sum_const, hoff_card, smul_eq_mul]
    _ = ∑ p ∈ (Finset.univ : Finset V).offDiag, ∑ U ∈ Ω,
          (if p.1 ∈ U ∧ p.2 ∈ U then 1 else 0) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
    _ = ∑ U ∈ Ω, ∑ p ∈ (Finset.univ : Finset V).offDiag,
          (if p.1 ∈ U ∧ p.2 ∈ U then 1 else 0) := Finset.sum_comm
    _ = #Ω * (K * (K - 1)) := by
        have hU : ∀ U ∈ Ω,
            (∑ p ∈ (Finset.univ : Finset V).offDiag, if p.1 ∈ U ∧ p.2 ∈ U then 1 else 0) =
              K * (K - 1) := fun U hU ↦ by
          rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
          have hflt : ((Finset.univ : Finset V).offDiag.filter (fun p ↦ p.1 ∈ U ∧ p.2 ∈ U)) =
              U.offDiag := by
            ext ⟨a, b⟩
            simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
            tauto
          rw [hflt, Finset.offDiag_card, (Finset.mem_powersetCard.mp hU).2]
          rcases K with _ | m
          · rfl
          · rw [Nat.add_sub_cancel, mul_add, mul_one, Nat.add_sub_cancel]
        rw [Finset.sum_congr rfl hU, Finset.sum_const, smul_eq_mul]

private lemma prob_mem_pair_powersetCard_le {V : Type*} [Fintype V] [DecidableEq V] {K : ℕ}
    (hK : 1 ≤ K) (hKV : 2 ≤ Fintype.card V) (hKn : K ≤ Fintype.card V) {u₁ u₂ : V}
    (hne : u₁ ≠ u₂) :
    (#(((Finset.univ : Finset V).powersetCard K).filter (fun U ↦ u₁ ∈ U ∧ u₂ ∈ U)) : ℝ) /
        (#((Finset.univ : Finset V).powersetCard K) : ℝ) ≤
      (K : ℝ) ^ 2 / (Fintype.card V : ℝ) ^ 2 := by
  let Ω := (Finset.univ : Finset V).powersetCard K
  set n := Fintype.card V
  have hΩ_pos : (0 : ℝ) < (#Ω : ℝ) := by
    rw [Finset.card_powersetCard, Finset.card_univ]
    exact Nat.cast_pos.mpr (Nat.choose_pos hKn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hid : ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) *
      (#(Ω.filter (fun U ↦ u₁ ∈ U ∧ u₂ ∈ U)) : ℝ) =
      (#Ω : ℝ) * ((K : ℝ) * ((K - 1 : ℕ) : ℝ)) := by
    exact_mod_cast card_filter_mem_pair_powersetCard (K := K) hne
  have hdiv : (#(Ω.filter (fun U ↦ u₁ ∈ U ∧ u₂ ∈ U)) : ℝ) / (#Ω : ℝ) =
      ((K : ℝ) * ((K - 1 : ℕ) : ℝ)) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) := by
    rw [div_eq_div_iff hΩ_pos.ne' (mul_pos hn_pos hn1_pos).ne']
    linarith
  rw [hdiv, div_le_div_iff₀ (mul_pos hn_pos hn1_pos) (sq_pos_of_pos hn_pos),
    Nat.cast_sub hK, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hKn_r : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast hKn
  have hK_nonneg : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hdiff : (K : ℝ) ^ 2 * ((n : ℝ) * ((n : ℝ) - 1)) -
      (K : ℝ) * ((K : ℝ) - 1) * (n : ℝ) ^ 2 = (K : ℝ) * (n : ℝ) * ((n : ℝ) - (K : ℝ)) := by ring
  have hnonneg : 0 ≤ (K : ℝ) * (n : ℝ) * ((n : ℝ) - (K : ℝ)) :=
    mul_nonneg (mul_nonneg hK_nonneg hn_pos.le) (sub_nonneg.mpr hKn_r)
  linarith

private lemma prob_mem_notMem_powersetCard_ge {V : Type*} [Fintype V] [DecidableEq V] {K : ℕ}
    (hK : 1 ≤ K) (hKV : 2 ≤ Fintype.card V) (hKn : K ≤ Fintype.card V) {u v : V}
    (hne : u ≠ v) :
    ((K : ℝ) / (Fintype.card V : ℝ)) * (1 - (K : ℝ) / (Fintype.card V : ℝ)) ≤
      (#(((Finset.univ : Finset V).powersetCard K).filter (fun U ↦ u ∈ U ∧ v ∉ U)) : ℝ) /
        (#((Finset.univ : Finset V).powersetCard K) : ℝ) := by
  let Ω := (Finset.univ : Finset V).powersetCard K
  set n := Fintype.card V
  have hΩ_pos : (0 : ℝ) < (#Ω : ℝ) := by
    rw [Finset.card_powersetCard, Finset.card_univ]
    exact Nat.cast_pos.mpr (Nat.choose_pos hKn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpart : #(Ω.filter (fun U ↦ u ∈ U ∧ v ∉ U)) + #(Ω.filter (fun U ↦ u ∈ U ∧ v ∈ U)) =
      #(Ω.filter (fun U ↦ u ∈ U)) := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun U h1 h2 ↦
      (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2)]
    congr 1; ext U; simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hv : v ∈ U <;> simp [hv]
  have h1 : (#(Ω.filter (fun U ↦ u ∈ U)) : ℝ) / (#Ω : ℝ) = (K : ℝ) / (n : ℝ) := by
    have hid : (n : ℝ) * (#(Ω.filter (fun U ↦ u ∈ U)) : ℝ) = (#Ω : ℝ) * (K : ℝ) := by
      exact_mod_cast card_filter_mem_powersetCard (K := K) u
    rw [div_eq_div_iff hΩ_pos.ne' hn_pos.ne']; linarith
  have hsum_r : (#(Ω.filter (fun U ↦ u ∈ U ∧ v ∉ U)) : ℝ) / (#Ω : ℝ) +
      (#(Ω.filter (fun U ↦ u ∈ U ∧ v ∈ U)) : ℝ) / (#Ω : ℝ) = (K : ℝ) / (n : ℝ) := by
    rw [← add_div, ← Nat.cast_add, hpart, h1]
  have h2 := prob_mem_pair_powersetCard_le hK hKV hKn hne
  have halg : (K : ℝ) / (n : ℝ) - (K : ℝ) ^ 2 / (n : ℝ) ^ 2 =
      ((K : ℝ) / (n : ℝ)) * (1 - (K : ℝ) / (n : ℝ)) := by
    field_simp [hn_pos.ne']
  linarith

private lemma pointwise_bonferroni_dirOutNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    (F : V → Finset V) (U : Finset V) (v : V) :
    let inN : Finset V := Finset.univ.filter (fun u ↦ v ∈ F u)
    (∑ u ∈ inN, if u ∈ U ∧ v ∉ U then (1 : ℝ) else 0) -
        (∑ p ∈ inN.offDiag, if p.1 ∈ U ∧ p.2 ∈ U then (1 : ℝ) else 0) ≤
      (if v ∈ dirOutNeighbors F U then (1 : ℝ) else 0) := by
  intro inN
  by_cases hvU : v ∈ U
  · have hnot : v ∉ dirOutNeighbors F U := fun h ↦ (Finset.mem_sdiff.mp h).2 hvU
    simp only [hvU, not_true_eq_false, and_false, ↓reduceIte, Finset.sum_const_zero, zero_sub,
      hnot, neg_nonpos]
    exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  · simp only [hvU, not_false_eq_true, and_true]
    let M : Finset V := inN.filter (fun u ↦ u ∈ U)
    have hsum1 : (∑ u ∈ inN, if u ∈ U then (1 : ℝ) else 0) = (M.card : ℝ) := by
      rw [← Finset.sum_filter, Finset.card_eq_sum_ones, Nat.cast_sum]; simp [M]
    have hsum2 : (∑ p ∈ inN.offDiag, if p.1 ∈ U ∧ p.2 ∈ U then (1 : ℝ) else 0) =
        (M.card : ℝ) * ((M.card : ℝ) - 1) := by
      rw [← Finset.sum_filter, Finset.card_eq_sum_ones, Nat.cast_sum]
      have hflt : inN.offDiag.filter (fun p ↦ p.1 ∈ U ∧ p.2 ∈ U) = M.offDiag := by
        ext ⟨a, b⟩; simp only [M, Finset.mem_filter, Finset.mem_offDiag]; tauto
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at *
      rw [hflt, Finset.offDiag_card]
      rcases M.card with _ | k
      · simp
      · have hk : (k + 1) * (k + 1) - (k + 1) = (k + 1) * k := by
          rw [mul_add, mul_one, Nat.add_sub_cancel]
        rw [hk]; push_cast; ring
    rw [hsum1, hsum2]
    rcases M.eq_empty_or_nonempty with hMe | ⟨u, huM⟩
    · rw [hMe, Finset.card_empty, Nat.cast_zero]
      split_ifs <;> norm_num
    · rcases Finset.mem_filter.mp huM with ⟨hu_inN, huU⟩
      have hv_mem : v ∈ dirOutNeighbors F U := Finset.mem_sdiff.mpr
        ⟨Finset.mem_biUnion.mpr ⟨u, huU, (Finset.mem_filter.mp hu_inN).2⟩, hvU⟩
      rw [ite_eq_left_iff.mpr fun h ↦ (h hv_mem).elim]
      have hsq : 0 ≤ ((M.card : ℝ) - 1) ^ 2 := sq_nonneg _
      nlinarith

/-- Upper-tail failure bound (`≤ dK / 3`) for the external neighborhood size of a uniform random
$K$-subset in a graph with $d \le \delta(G) \le \Delta(G) \le n / (4K)$. -/
theorem card_filter_externalNeighbors_le_of_powersetCard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {K d : ℕ}
    (hK : 1 ≤ K) (hd : 1 ≤ d) (hdV : (d : ℝ) ≤ (Fintype.card V : ℝ) / (4 * (K : ℝ)))
    (hmin : d ≤ G.minDegree) (hmax : (G.maxDegree : ℝ) ≤ (Fintype.card V : ℝ) / (4 * (K : ℝ))) :
    (#(((Finset.univ : Finset V).powersetCard K).filter
        (fun U ↦ ((externalNeighbors G U).card : ℝ) ≤ (d : ℝ) * (K : ℝ) / 3)) : ℝ) /
      (#((Finset.univ : Finset V).powersetCard K) : ℝ) ≤
      2 * Real.exp (-(K : ℝ) / 288) := by
  set n := Fintype.card V
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h4Kn : 4 * (K : ℝ) ≤ (n : ℝ) := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (K : ℝ))).mp (hd_ge1.trans hdV)
    linarith
  have h4Kn_nat : 4 * K ≤ n := by exact_mod_cast h4Kn
  have hKn : K ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub_ex : ∀ u : V, ∃ Fu : Finset V, Fu ⊆ G.neighborFinset u ∧ Fu.card = d := fun u ↦
    Finset.exists_subset_card_eq (by
      rw [G.card_neighborFinset_eq_degree]
      exact hmin.trans (G.minDegree_le_degree u))
  let F : V → Finset V := fun u ↦ (hsub_ex u).choose
  have hF_sub : ∀ u : V, F u ⊆ G.neighborFinset u := fun u ↦ (hsub_ex u).choose_spec.1
  have hF_card : ∀ u : V, (F u).card = d := fun u ↦ (hsub_ex u).choose_spec.2
  let Ω := (Finset.univ : Finset V).powersetCard K
  have hΩ_pos : (0 : ℝ) < (#Ω : ℝ) := by
    rw [Finset.card_powersetCard, Finset.card_univ]
    exact Nat.cast_pos.mpr (Nat.choose_pos hKn)
  let f : Finset V → ℝ := fun U ↦ ((dirOutNeighbors F U).card : ℝ)
  let inN : V → Finset V := fun v ↦ Finset.univ.filter (fun u ↦ v ∈ F u)
  have hinN_sub : ∀ v : V, inN v ⊆ G.neighborFinset v := fun v u hu ↦
    (G.mem_neighborFinset v u).mpr ((G.mem_neighborFinset u v).mp
      (hF_sub u (Finset.mem_filter.mp hu).2)).symm
  have hinN_le_max : ∀ v : V, (inN v).card ≤ G.maxDegree := fun v ↦
    (Finset.card_le_card (hinN_sub v)).trans
      ((G.card_neighborFinset_eq_degree v).trans_le (G.degree_le_maxDegree v))
  have hsum_inN : ∑ v : V, (inN v).card = n * d := by
    calc ∑ v : V, (inN v).card
        = ∑ v : V, ∑ u : V, (if v ∈ F u then 1 else 0) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
      _ = ∑ u : V, ∑ v : V, (if v ∈ F u then 1 else 0) := Finset.sum_comm
      _ = n * d := by
          have hu : ∀ u : V, (∑ v : V, if v ∈ F u then 1 else 0) = d := fun u ↦ by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              ← Finset.card_eq_sum_ones, hF_card u]
          simp [hu, n]
  have hsum_offDiag : ∑ v : V, (inN v).offDiag.card ≤ G.maxDegree * (n * d) := by
    calc ∑ v : V, (inN v).offDiag.card
        ≤ ∑ v : V, G.maxDegree * (inN v).card := Finset.sum_le_sum fun v _ ↦ by
          rw [Finset.offDiag_card]
          exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (hinN_le_max v))
      _ = G.maxDegree * (n * d) := by rw [← Finset.mul_sum, hsum_inN]
  have hmean_ge : (d : ℝ) * (K : ℝ) / 2 ≤ (∑ U ∈ Ω, f U) / (#Ω : ℝ) := by
    have hf_eq : ∀ U ∈ Ω, f U = ∑ v : V, (if v ∈ dirOutNeighbors F U then (1 : ℝ) else 0) :=
      fun U _ ↦ by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        simp [f]
    have havg_sum : (∑ U ∈ Ω, f U) / (#Ω : ℝ) =
        ∑ v : V, ((∑ U ∈ Ω, if v ∈ dirOutNeighbors F U then (1 : ℝ) else 0) / (#Ω : ℝ)) := by
      rw [Finset.sum_congr rfl hf_eq, Finset.sum_comm, Finset.sum_div]
    rw [havg_sum]
    have hv_lb : ∀ v : V,
        ((inN v).card : ℝ) * (((K : ℝ) / (n : ℝ)) * (1 - (K : ℝ) / (n : ℝ))) -
          ((inN v).offDiag.card : ℝ) * ((K : ℝ) ^ 2 / (n : ℝ) ^ 2) ≤
          (∑ U ∈ Ω, if v ∈ dirOutNeighbors F U then (1 : ℝ) else 0) / (#Ω : ℝ) := fun v ↦ by
      have hbonf : (∑ u ∈ inN v,
            (#(Ω.filter (fun U ↦ u ∈ U ∧ v ∉ U)) : ℝ) / (#Ω : ℝ)) -
          (∑ p ∈ (inN v).offDiag,
            (#(Ω.filter (fun U ↦ p.1 ∈ U ∧ p.2 ∈ U)) : ℝ) / (#Ω : ℝ)) ≤
          (∑ U ∈ Ω, if v ∈ dirOutNeighbors F U then (1 : ℝ) else 0) / (#Ω : ℝ) := by
        have h1 : ∀ u ∈ inN v, (#(Ω.filter (fun U ↦ u ∈ U ∧ v ∉ U)) : ℝ) =
            ∑ U ∈ Ω, (if u ∈ U ∧ v ∉ U then (1 : ℝ) else 0) := fun _ _ ↦ by
          rw [← Finset.sum_filter, Finset.card_eq_sum_ones, Nat.cast_sum]; simp
        have h2 : ∀ p ∈ (inN v).offDiag, (#(Ω.filter (fun U ↦ p.1 ∈ U ∧ p.2 ∈ U)) : ℝ) =
            ∑ U ∈ Ω, (if p.1 ∈ U ∧ p.2 ∈ U then (1 : ℝ) else 0) := fun _ _ ↦ by
          rw [← Finset.sum_filter, Finset.card_eq_sum_ones, Nat.cast_sum]; simp
        rw [← Finset.sum_div, ← Finset.sum_div, ← sub_div, Finset.sum_congr rfl h1,
          Finset.sum_congr rfl h2, Finset.sum_comm, Finset.sum_comm (s := (inN v).offDiag),
          ← Finset.sum_sub_distrib]
        exact div_le_div_of_nonneg_right
          (Finset.sum_le_sum fun U _ ↦ pointwise_bonferroni_dirOutNeighbors F U v) hΩ_pos.le
      have hterm1 : ((inN v).card : ℝ) * (((K : ℝ) / (n : ℝ)) * (1 - (K : ℝ) / (n : ℝ))) ≤
          ∑ u ∈ inN v, (#(Ω.filter (fun U ↦ u ∈ U ∧ v ∉ U)) : ℝ) / (#Ω : ℝ) := by
        calc ((inN v).card : ℝ) * (((K : ℝ) / (n : ℝ)) * (1 - (K : ℝ) / (n : ℝ)))
            = ∑ _u ∈ inN v, (((K : ℝ) / (n : ℝ)) * (1 - (K : ℝ) / (n : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ u ∈ inN v, (#(Ω.filter (fun U ↦ u ∈ U ∧ v ∉ U)) : ℝ) / (#Ω : ℝ) :=
              Finset.sum_le_sum fun u hu ↦ prob_mem_notMem_powersetCard_ge hK hn2 hKn
                ((G.ne_of_adj ((G.mem_neighborFinset v u).mp (hinN_sub v hu))).symm)
      have hterm2 : ∑ p ∈ (inN v).offDiag,
          (#(Ω.filter (fun U ↦ p.1 ∈ U ∧ p.2 ∈ U)) : ℝ) / (#Ω : ℝ) ≤
          ((inN v).offDiag.card : ℝ) * ((K : ℝ) ^ 2 / (n : ℝ) ^ 2) := by
        calc ∑ p ∈ (inN v).offDiag,
              (#(Ω.filter (fun U ↦ p.1 ∈ U ∧ p.2 ∈ U)) : ℝ) / (#Ω : ℝ)
            ≤ ∑ _p ∈ (inN v).offDiag, ((K : ℝ) ^ 2 / (n : ℝ) ^ 2) :=
              Finset.sum_le_sum fun p hp ↦ prob_mem_pair_powersetCard_le hK hn2 hKn
                (Finset.mem_offDiag.mp hp).2.2
          _ = ((inN v).offDiag.card : ℝ) * ((K : ℝ) ^ 2 / (n : ℝ) ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      linarith
    have htot := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ hv_lb v
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum,
      ← Nat.cast_sum, hsum_inN, Nat.cast_mul] at htot
    have hKn_quarter : (K : ℝ) / (n : ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
    have hp1 : ((n : ℝ) * (d : ℝ)) * (((K : ℝ) / (n : ℝ)) * (3 / 4)) ≤
        ((n : ℝ) * (d : ℝ)) * (((K : ℝ) / (n : ℝ)) * (1 - (K : ℝ) / (n : ℝ))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith)
        (by positivity)) (by positivity)
    have hp1_eq : ((n : ℝ) * (d : ℝ)) * (((K : ℝ) / (n : ℝ)) * (3 / 4)) =
        3 * (d : ℝ) * (K : ℝ) / 4 := by field_simp [hn_pos.ne']
    have hp2 : ((∑ x : V, (inN x).offDiag.card : ℕ) : ℝ) * ((K : ℝ) ^ 2 / (n : ℝ) ^ 2) ≤
        ((n : ℝ) / (4 * (K : ℝ)) * ((n : ℝ) * (d : ℝ))) * ((K : ℝ) ^ 2 / (n : ℝ) ^ 2) := by
      have hcast : ((∑ x : V, (inN x).offDiag.card : ℕ) : ℝ) ≤
          (G.maxDegree : ℝ) * ((n : ℝ) * (d : ℝ)) := by exact_mod_cast hsum_offDiag
      exact mul_le_mul_of_nonneg_right
        (hcast.trans (mul_le_mul_of_nonneg_right hmax (by positivity))) (by positivity)
    have hp2_eq : ((n : ℝ) / (4 * (K : ℝ)) * ((n : ℝ) * (d : ℝ))) *
        ((K : ℝ) ^ 2 / (n : ℝ) ^ 2) = (d : ℝ) * (K : ℝ) / 4 := by
      field_simp [hn_pos.ne', hK_pos.ne']
    linarith
  have hazuma := azuma_without_replacement_univ_lower_tail (t := K) (d := (d : ℝ) + 1)
    (ν := (d : ℝ) * (K : ℝ) / 6) (f := f) (by positivity) hK hKn (by positivity)
    (fun A hA B hB hsymm ↦ abs_card_dirOutNeighbors_sub_le (fun u ↦ (hF_card u).le)
      (Finset.mem_powersetCard.mp hA).2 (Finset.mem_powersetCard.mp hB).2 hsymm)
  have hsub_flt : Ω.filter (fun U ↦ ((externalNeighbors G U).card : ℝ) ≤ (d : ℝ) * (K : ℝ) / 3) ⊆
      Ω.filter (fun U ↦ f U ≤ (∑ P ∈ Ω, f P) / (#Ω : ℝ) - (d : ℝ) * (K : ℝ) / 6) :=
    fun U hU ↦ by
      rcases Finset.mem_filter.mp hU with ⟨hUΩ, hle⟩
      have hfU : f U ≤ ((externalNeighbors G U).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (dirOutNeighbors_subset_externalNeighbors G hF_sub U))
      exact Finset.mem_filter.mpr ⟨hUΩ, by linarith⟩
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub_flt))
    hΩ_pos.le).trans (hazuma.trans ?_)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
  have hd1_sq : ((d : ℝ) + 1) ^ 2 ≤ 4 * (d : ℝ) ^ 2 := by nlinarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hrate : (K : ℝ) / 288 ≤
      ((d : ℝ) * (K : ℝ) / 6) ^ 2 / (2 * (K : ℝ) * ((d : ℝ) + 1) ^ 2) := by
    calc (K : ℝ) / 288
        = ((d : ℝ) * (K : ℝ) / 6) ^ 2 / (2 * (K : ℝ) * (4 * (d : ℝ) ^ 2)) := by
          field_simp [hK_pos.ne', hd_pos.ne']; norm_num
      _ ≤ ((d : ℝ) * (K : ℝ) / 6) ^ 2 / (2 * (K : ℝ) * ((d : ℝ) + 1) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hd1_sq (by positivity))
  have h1 : -((d : ℝ) * (K : ℝ) / 6) ^ 2 / (2 * (K : ℝ) * ((d : ℝ) + 1) ^ 2) =
      -(((d : ℝ) * (K : ℝ) / 6) ^ 2 / (2 * (K : ℝ) * ((d : ℝ) + 1) ^ 2)) := by ring
  have h2 : -(K : ℝ) / 288 = -((K : ℝ) / 288) := by ring
  linarith

/-- Strict lower-tail failure bound (`< dK / 3`) for the external neighborhood size of a uniform
random $K$-subset in a graph with $d \le \delta(G) \le \Delta(G) \le n / (4K)$. -/
theorem card_filter_externalNeighbors_lt_of_powersetCard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {K d : ℕ}
    (hK : 1 ≤ K) (hd : 1 ≤ d) (hdV : (d : ℝ) ≤ (Fintype.card V : ℝ) / (4 * (K : ℝ)))
    (hmin : d ≤ G.minDegree) (hmax : (G.maxDegree : ℝ) ≤ (Fintype.card V : ℝ) / (4 * (K : ℝ))) :
    (#(((Finset.univ : Finset V).powersetCard K).filter
        (fun U ↦ ((externalNeighbors G U).card : ℝ) < (d : ℝ) * (K : ℝ) / 3)) : ℝ) /
      (#((Finset.univ : Finset V).powersetCard K) : ℝ) ≤
      2 * Real.exp (-(K : ℝ) / 288) := by
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun U hU ↦ ?_))
    (Nat.cast_nonneg _)).trans
    (card_filter_externalNeighbors_le_of_powersetCard G hK hd hdV hmin hmax)
  rcases Finset.mem_filter.mp hU with ⟨hUΩ, hlt⟩
  exact Finset.mem_filter.mpr ⟨hUΩ, hlt.le⟩

/-- Expansion of uniform random $K$-subsets: if $K, d \ge 1$, $d \le |V| / (4K)$, and
$d \le \delta(G) \le \Delta(G) \le |V| / (4K)$, then at least a $1 - 2\exp(-K / 288)$ fraction of
$K$-subsets $U \subseteq V$ satisfy $|N_G(U)| \ge dK / 3$. -/
theorem card_filter_externalNeighbors_ge_of_powersetCard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {K d : ℕ}
    (hK : 1 ≤ K) (hd : 1 ≤ d) (hdV : (d : ℝ) ≤ (Fintype.card V : ℝ) / (4 * (K : ℝ)))
    (hmin : d ≤ G.minDegree) (hmax : (G.maxDegree : ℝ) ≤ (Fintype.card V : ℝ) / (4 * (K : ℝ))) :
    1 - 2 * Real.exp (-(K : ℝ) / 288) ≤
      (#(((Finset.univ : Finset V).powersetCard K).filter
          (fun U ↦ (d : ℝ) * (K : ℝ) / 3 ≤ ((externalNeighbors G U).card : ℝ))) : ℝ) /
        (#((Finset.univ : Finset V).powersetCard K) : ℝ) := by
  let Ω := (Finset.univ : Finset V).powersetCard K
  have h4Kn : 4 * (K : ℝ) ≤ (Fintype.card V : ℝ) := by
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (K : ℝ))).mp (hd_ge1.trans hdV)
    linarith
  have hKn : K ≤ Fintype.card V := by
    have : 4 * K ≤ Fintype.card V := by exact_mod_cast h4Kn
    omega
  have hΩ_pos : (0 : ℝ) < (#Ω : ℝ) := by
    rw [Finset.card_powersetCard, Finset.card_univ]
    exact Nat.cast_pos.mpr (Nat.choose_pos hKn)
  have hpart :
      #(Ω.filter (fun U ↦ (d : ℝ) * (K : ℝ) / 3 ≤ ((externalNeighbors G U).card : ℝ))) +
        #(Ω.filter (fun U ↦ ((externalNeighbors G U).card : ℝ) < (d : ℝ) * (K : ℝ) / 3)) = #Ω := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun U h1 h2 ↦
      not_lt_of_ge (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)]
    congr 1; ext U; simp only [Finset.mem_union, Finset.mem_filter]
    rcases le_or_gt ((d : ℝ) * (K : ℝ) / 3) ((externalNeighbors G U).card : ℝ) with h | h <;>
      simp [h, not_lt_of_ge, not_le_of_gt]
  have hsum_div :
      (#(Ω.filter (fun U ↦ (d : ℝ) * (K : ℝ) / 3 ≤ ((externalNeighbors G U).card : ℝ))) : ℝ) /
          (#Ω : ℝ) +
        (#(Ω.filter (fun U ↦ ((externalNeighbors G U).card : ℝ) < (d : ℝ) * (K : ℝ) / 3)) : ℝ) /
          (#Ω : ℝ) = 1 := by
    rw [← add_div, ← Nat.cast_add, hpart, div_self hΩ_pos.ne']
  linarith [card_filter_externalNeighbors_lt_of_powersetCard G hK hd hdV hmin hmax]

end UniformSubsetExpansion

/-! ### 2. Assignment colorings and probability vector $\mathbf{q}$ -/

section ProbabilityVectorQ

/-- Coordinate probability weights $\mathbf{q} = (q_0, \dots, q_d)$ for the random
$(d + 1)$-coloring given high-degree count $\ell \le d$: uniform $1 / (d + 1)$ when $\ell = 0$
or $\ell = d$, and otherwise $1 / (2\ell)$ on the first $\ell$ colors and
$1 / (2(d + 1 - \ell))$ on the remaining $d + 1 - \ell$ colors. -/
noncomputable def randomColWeight (d ℓ : ℕ) (i : Fin (d + 1)) : ℝ :=
  if ℓ = 0 ∨ ℓ = d then 1 / ((d : ℝ) + 1)
  else if i.val < ℓ then 1 / (2 * (ℓ : ℝ))
  else 1 / (2 * ((d : ℝ) + 1 - (ℓ : ℝ)))

theorem randomColWeight_def (d ℓ : ℕ) (i : Fin (d + 1)) :
    randomColWeight d ℓ i =
      if ℓ = 0 ∨ ℓ = d then 1 / ((d : ℝ) + 1)
      else if i.val < ℓ then 1 / (2 * (ℓ : ℝ))
      else 1 / (2 * ((d : ℝ) + 1 - (ℓ : ℝ))) := by rfl

/-- When $\ell \le d$, every coordinate of `randomColWeight d ℓ` is nonnegative. -/
theorem randomColWeight_nonneg {d ℓ : ℕ} (hℓd : ℓ ≤ d) (i : Fin (d + 1)) :
    0 ≤ randomColWeight d ℓ i := by
  rw [randomColWeight_def]
  split_ifs with h0d hi
  · positivity
  · positivity
  · have hℓ_lt : (ℓ : ℝ) < (d : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hℓd
    exact div_nonneg zero_le_one (by linarith)

/-- When $\ell \le d$, the weights `randomColWeight d ℓ` sum to $1$ over `Fin (d + 1)`. -/
theorem sum_randomColWeight_eq_one {d ℓ : ℕ} (hℓd : ℓ ≤ d) :
    ∑ i : Fin (d + 1), randomColWeight d ℓ i = 1 := by
  simp only [randomColWeight_def]
  by_cases h0d : ℓ = 0 ∨ ℓ = d
  · simp only [h0d, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    exact mul_one_div_cancel (by positivity)
  · push Not at h0d
    rcases h0d with ⟨hℓ0, hℓ_ne_d⟩
    simp only [hℓ0, hℓ_ne_d, or_self, ↓reduceIte]
    let S₁ : Finset (Fin (d + 1)) := Finset.univ.filter (fun i : Fin (d + 1) ↦ i.val < ℓ)
    let S₂ : Finset (Fin (d + 1)) := Finset.univ.filter (fun i : Fin (d + 1) ↦ ¬ i.val < ℓ)
    have hS₁_card : S₁.card = ℓ := by
      let f : Fin ℓ ↪ Fin (d + 1) := ⟨fun k ↦ ⟨k.val, by omega⟩,
        fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
      have heq : S₁ = Finset.univ.map f := by
        ext i
        simp only [S₁, f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.2⟩
      rw [heq, Finset.card_map, Finset.card_fin]
    have hS₂_card : S₂.card = d + 1 - ℓ := by
      have htot : S₁.card + S₂.card = d + 1 := by
        rw [show S₂ = S₁ᶜ by ext; simp [S₁, S₂], Finset.card_add_card_compl, Fintype.card_fin]
      omega
    have hunion : (Finset.univ : Finset (Fin (d + 1))) = S₁ ∪ S₂ := by
      ext i; simp only [S₁, S₂, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
        true_iff]
      exact em (i.val < ℓ)
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h2 h1
    rw [hunion, Finset.sum_union hdisj]
    have hsum1 : ∑ i ∈ S₁, (if i.val < ℓ then 1 / (2 * (ℓ : ℝ))
        else 1 / (2 * ((d : ℝ) + 1 - (ℓ : ℝ)))) = 1 / 2 := by
      rw [Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦
        (h (Finset.mem_filter.mp hi).2).elim, Finset.sum_const, hS₁_card, nsmul_eq_mul]
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hℓ0)
      field_simp [hℓ_pos.ne']
    have hsum2 : ∑ i ∈ S₂, (if i.val < ℓ then 1 / (2 * (ℓ : ℝ))
        else 1 / (2 * ((d : ℝ) + 1 - (ℓ : ℝ)))) = 1 / 2 := by
      rw [Finset.sum_congr rfl fun i hi ↦ ite_eq_right_iff.mpr fun h ↦
        ((Finset.mem_filter.mp hi).2 h).elim, Finset.sum_const, hS₂_card, nsmul_eq_mul,
        Nat.cast_sub (by omega : ℓ ≤ d + 1), Nat.cast_add, Nat.cast_one]
      have hrem_pos : (0 : ℝ) < (d : ℝ) + 1 - (ℓ : ℝ) := by
        have : (ℓ : ℝ) < (d : ℝ) := by exact_mod_cast lt_of_le_of_ne hℓd hℓ_ne_d
        linarith
      field_simp [hrem_pos.ne']
    linarith

/-- First marginal bound on $\mathbf{q}$: for $1 \le d$, $\ell \le d$, and every color
$i \in \mathrm{Fin}(d + 1)$, $q_i \ge 1 / (2d)$. -/
theorem randomColWeight_ge_one_div_two_mul {d ℓ : ℕ} (hd : 1 ≤ d) (hℓd : ℓ ≤ d)
    (i : Fin (d + 1)) :
    1 / (2 * (d : ℝ)) ≤ randomColWeight d ℓ i := by
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rw [randomColWeight_def]
  by_cases h0d : ℓ = 0 ∨ ℓ = d
  · simp only [h0d, ↓reduceIte]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · push Not at h0d
    rcases h0d with ⟨hℓ0, hℓ_ne_d⟩
    simp only [hℓ0, hℓ_ne_d, or_self, ↓reduceIte]
    have hℓ_ge1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hℓ0
    have hℓ_lt_d : (ℓ : ℝ) < (d : ℝ) := by exact_mod_cast lt_of_le_of_ne hℓd hℓ_ne_d
    split_ifs with hi
    · exact one_div_le_one_div_of_le (by positivity) (by linarith)
    · exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- Second marginal bound on $\mathbf{q}$: when $\ell < d$ and $\ell \le i$, we have
$q_i \ge 1 / (4(d - \ell))$. -/
theorem randomColWeight_ge_one_div_four_mul_sub {d ℓ : ℕ} (hℓd : ℓ < d) {i : Fin (d + 1)}
    (hi : ℓ ≤ i.val) :
    1 / (4 * ((d - ℓ : ℕ) : ℝ)) ≤ randomColWeight d ℓ i := by
  have hd'_ge1 : (1 : ℝ) ≤ ((d - ℓ : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d - ℓ)
  have hsub_eq : ((d - ℓ : ℕ) : ℝ) = (d : ℝ) - (ℓ : ℝ) := Nat.cast_sub hℓd.le
  rw [randomColWeight_def]
  by_cases hℓ0 : ℓ = 0
  · subst hℓ0
    simp only [true_or, ↓reduceIte, Nat.sub_zero]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · have hnot : ¬ (ℓ = 0 ∨ ℓ = d) := by omega
    have hnot_lt : ¬ i.val < ℓ := not_lt_of_ge hi
    simp only [hnot, hnot_lt, ↓reduceIte]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- Combined marginal bounds on the probability vector $\mathbf{q}$: for $1 \le d$ and $\ell \le d$,
every coordinate satisfies $q_i \ge 1 / (2d)$, and when $\ell < d$, every coordinate with
$\ell \le i$ satisfies $q_i \ge 1 / (4(d - \ell))$. -/
theorem randomColWeight_bounds {d ℓ : ℕ} (hd : 1 ≤ d) (hℓd : ℓ ≤ d) :
    (∀ i : Fin (d + 1), 1 / (2 * (d : ℝ)) ≤ randomColWeight d ℓ i) ∧
      (ℓ < d → ∀ i : Fin (d + 1), ℓ ≤ i.val →
        1 / (4 * ((d - ℓ : ℕ) : ℝ)) ≤ randomColWeight d ℓ i) :=
  ⟨randomColWeight_ge_one_div_two_mul hd hℓd, fun hlt _ hi ↦
    randomColWeight_ge_one_div_four_mul_sub hlt hi⟩

end ProbabilityVectorQ

/-! ### 3. Product $(d + 1)$-coloring distribution and marginal/independence API -/

section RandomColoringMeasure

/-- High-degree vertex set $L = \{v \in V : \deg_G(v) \ge 5 d \log |V|\}$ in the random
$(d + 1)$-coloring construction. -/
noncomputable def highDegVertices {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) : Finset V :=
  Finset.univ.filter (fun v ↦
    5 * (d : ℝ) * Real.log (Fintype.card V : ℝ) ≤ (G.degree v : ℝ))

theorem highDegVertices_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) :
    highDegVertices G d = Finset.univ.filter (fun v ↦
      5 * (d : ℝ) * Real.log (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) := by rfl

@[simp, grind =]
theorem mem_highDegVertices_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} {v : V} :
    v ∈ highDegVertices G d ↔
      5 * (d : ℝ) * Real.log (Fintype.card V : ℝ) ≤ (G.degree v : ℝ) := by
  simp [highDegVertices]

/-- Number $\ell = \min(|L|, d)$ of deterministically colored high-degree vertices. -/
noncomputable def chosenHighDegCount {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) : ℕ :=
  min (highDegVertices G d).card d

theorem chosenHighDegCount_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) :
    chosenHighDegCount G d = min (highDegVertices G d).card d := by rfl

/-- The selected high-degree vertex count $\ell$ never exceeds $d$. -/
theorem chosenHighDegCount_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) : chosenHighDegCount G d ≤ d :=
  min_le_right _ _

/-- Ordered list $L' = (v_0, \dots, v_{\ell - 1})$ of $\ell$ high-degree vertices of $G$. -/
noncomputable def chosenHighDegList {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) : List V :=
  ((highDegVertices G d).toList).take (chosenHighDegCount G d)

theorem chosenHighDegList_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) :
    chosenHighDegList G d =
      ((highDegVertices G d).toList).take (chosenHighDegCount G d) := by rfl

/-- Length of `chosenHighDegList G d` equals `chosenHighDegCount G d`. -/
theorem chosenHighDegList_length {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) :
    (chosenHighDegList G d).length = chosenHighDegCount G d := by
  simp only [chosenHighDegList, List.length_take, Finset.length_toList, chosenHighDegCount]
  exact min_eq_left (min_le_left _ _)

/-- `chosenHighDegList G d` has no duplicate vertices. -/
theorem chosenHighDegList_nodup {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) :
    (chosenHighDegList G d).Nodup :=
  (Finset.nodup_toList _).take

/-- Every element of `chosenHighDegList G d` belongs to `highDegVertices G d`. -/
theorem chosenHighDegList_subset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) :
    ∀ v ∈ chosenHighDegList G d, v ∈ highDegVertices G d := fun _ hv ↦
  (Finset.mem_toList).mp (List.mem_of_mem_take hv)

/-- Subset $V' = V \setminus L'$ of vertices colored independently according to $\mathbf{q}$. -/
noncomputable def randomColSubset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : Finset V :=
  Finset.univ \ (chosenHighDegList G d).toFinset

theorem randomColSubset_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    randomColSubset G d = Finset.univ \ (chosenHighDegList G d).toFinset := by rfl

@[simp, grind =]
theorem mem_randomColSubset_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} {v : V} :
    v ∈ randomColSubset G d ↔ v ∉ chosenHighDegList G d := by
  simp [randomColSubset]

/-- Size lower bound $|V'| \ge |V| - d$ for `randomColSubset G d`. -/
theorem card_randomColSubset_ge {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) :
    Fintype.card V - d ≤ (randomColSubset G d).card := by
  rw [randomColSubset, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
    List.card_toFinset, (chosenHighDegList_nodup G d).dedup, chosenHighDegList_length]
  have hle := chosenHighDegCount_le G d
  omega

/-- Probability mass function on `Fin (d + 1)` with coordinate weights `randomColWeight d ℓ`. -/
noncomputable def randomColPMF (d ℓ : ℕ) (hℓd : ℓ ≤ d) : PMF (Fin (d + 1)) :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (randomColWeight d ℓ i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ randomColWeight_nonneg hℓd i,
      sum_randomColWeight_eq_one hℓd, ENNReal.ofReal_one])

/-- Singleton probability under `(randomColPMF d ℓ hℓd).toMeasure` equals
`randomColWeight d ℓ i`. -/
theorem randomColPMF_real_singleton (d ℓ : ℕ) (hℓd : ℓ ≤ d) (i : Fin (d + 1)) :
    (randomColPMF d ℓ hℓd).toMeasure.real ({i} : Set (Fin (d + 1))) = randomColWeight d ℓ i := by
  rw [MeasureTheory.measureReal_def,
    PMF.toMeasure_apply_singleton _ i (measurableSet_singleton i),
    randomColPMF, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (randomColWeight_nonneg hℓd i)]

/-- Per-vertex color distribution on `Fin (d + 1)`: deterministic Dirac mass on color $r$ when
$v = v_r \in L'$, and `randomColPMF` on `V' = V \setminus L'`. -/
noncomputable def randomColCoordMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (v : V) : Measure (Fin (d + 1)) :=
  if hv : v ∈ chosenHighDegList G d then
    Measure.dirac ⟨(chosenHighDegList G d).idxOf v,
      (List.idxOf_lt_length_iff.mpr hv).trans_le
        ((chosenHighDegList_length G d).symm ▸ (chosenHighDegCount_le G d).trans (Nat.le_succ d))⟩
  else (randomColPMF d (chosenHighDegCount G d) (chosenHighDegCount_le G d)).toMeasure

theorem randomColCoordMeasure_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) {v : V} (hv : v ∈ chosenHighDegList G d) :
    randomColCoordMeasure G d v =
      Measure.dirac ⟨(chosenHighDegList G d).idxOf v,
        (List.idxOf_lt_length_iff.mpr hv).trans_le
          ((chosenHighDegList_length G d).symm ▸
            (chosenHighDegCount_le G d).trans (Nat.le_succ d))⟩ := by
  rw [randomColCoordMeasure, dite_eq_left hv]

theorem randomColCoordMeasure_of_notMem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) {v : V} (hv : v ∉ chosenHighDegList G d) :
    randomColCoordMeasure G d v =
      (randomColPMF d (chosenHighDegCount G d) (chosenHighDegCount_le G d)).toMeasure := by
  rw [randomColCoordMeasure, dite_eq_right hv]

/-- Every per-vertex coordinate measure `randomColCoordMeasure G d v` is a probability measure. -/
instance instIsProbabilityMeasureRandomColCoordMeasure {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (v : V) :
    IsProbabilityMeasure (randomColCoordMeasure G d v) := by
  dsimp only [randomColCoordMeasure]
  split_ifs
  · infer_instance
  · exact PMF.toMeasure.isProbabilityMeasure _

/-- Product probability measure on $(d + 1)$-color assignments `V → Fin (d + 1)` with independent
coordinates distributed as `randomColCoordMeasure G d v`. -/
noncomputable def randomColMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : Measure (V → Fin (d + 1)) :=
  Measure.pi (randomColCoordMeasure G d)

theorem randomColMeasure_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    randomColMeasure G d = Measure.pi (randomColCoordMeasure G d) := by rfl

/-- `randomColMeasure G d` is a probability measure on `V → Fin (d + 1)`. -/
instance instIsProbabilityMeasureRandomColMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    IsProbabilityMeasure (randomColMeasure G d) := by
  dsimp only [randomColMeasure]; infer_instance

/-- Coordinate projections `ω ↦ ω v` are mutually independent across all `v : V` under
`randomColMeasure G d`. -/
theorem iIndepFun_randomColMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    ProbabilityTheory.iIndepFun (fun (v : V) (ω : V → Fin (d + 1)) ↦ ω v)
      (randomColMeasure G d) :=
  ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable

/-- Coordinate projections `ω ↦ ω v.1` are mutually independent across `v ∈ randomColSubset G d`. -/
theorem iIndepFun_randomColMeasure_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    ProbabilityTheory.iIndepFun
      (fun (v : ↥(randomColSubset G d)) (ω : V → Fin (d + 1)) ↦ ω v.1)
      (randomColMeasure G d) :=
  (iIndepFun_randomColMeasure G d).precomp Subtype.val_injective

/-- For each color $i \in \mathrm{Fin}(d + 1)$, the membership events
$\{\omega \mid v \in \mathrm{coloringOfAssign}\,\omega\,i\}$ are mutually independent across
$v \in \mathrm{randomColSubset}\,G\,d$. -/
theorem iIndepSet_randomColMeasure_mem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (i : Fin (d + 1)) :
    ProbabilityTheory.iIndepSet
      (fun v : ↥(randomColSubset G d) ↦ {ω : V → Fin (d + 1) | v.1 ∈ coloringOfAssign ω i})
      (randomColMeasure G d) := by
  have heq : ∀ v : ↥(randomColSubset G d),
      {ω : V → Fin (d + 1) | v.1 ∈ coloringOfAssign ω i} =
        (fun ω : V → Fin (d + 1) ↦ ω v.1) ⁻¹' ({i} : Set (Fin (d + 1))) := fun v ↦ by
    ext ω; simp
  rw [ProbabilityTheory.iIndepSet_iff_meas_biInter (fun v ↦ by
    rw [heq v]; exact (measurableSet_singleton i).preimage (measurable_pi_apply v.1))]
  intro s
  simp_rw [heq]
  exact ((iIndepFun_randomColMeasure_subset G d).measure_inter_preimage_eq_mul s
    fun _ _ ↦ measurableSet_singleton i)

/-- Exact marginal color probability $\mathbb{P}(v \in V_i) = q_i$ for every $v \in V'$. -/
theorem randomColMeasure_real_mem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) {v : V} (hv : v ∈ randomColSubset G d)
    (i : Fin (d + 1)) :
    (randomColMeasure G d).real {ω | v ∈ coloringOfAssign ω i} =
      randomColWeight d (chosenHighDegCount G d) i := by
  have hv_not : v ∉ chosenHighDegList G d := (mem_randomColSubset_iff G).mp hv
  have hset : {ω : V → Fin (d + 1) | v ∈ coloringOfAssign ω i} =
      (fun ω : V → Fin (d + 1) ↦ ω v) ⁻¹' ({i} : Set (Fin (d + 1))) := by
    ext ω; simp
  have hpres : MeasurePreserving (fun ω : V → Fin (d + 1) ↦ ω v)
      (randomColMeasure G d) (randomColCoordMeasure G d v) :=
    MeasureTheory.measurePreserving_eval (randomColCoordMeasure G d) v
  rw [hset, MeasureTheory.measureReal_def,
    hpres.measure_preimage (measurableSet_singleton i).nullMeasurableSet]
  change (randomColCoordMeasure G d v).real ({i} : Set (Fin (d + 1))) = _
  rw [randomColCoordMeasure_of_notMem G d hv_not]
  exact randomColPMF_real_singleton d (chosenHighDegCount G d) (chosenHighDegCount_le G d) i

/-- Marginal lower bound $\mathbb{P}(v \in V_i) \ge 1 / (2d)$ for every $v \in V'$ and every color
$i \in \mathrm{Fin}(d + 1)$ when $d \ge 1$. -/
theorem randomColMeasure_real_mem_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d) {v : V}
    (hv : v ∈ randomColSubset G d) (i : Fin (d + 1)) :
    1 / (2 * (d : ℝ)) ≤ (randomColMeasure G d).real {ω | v ∈ coloringOfAssign ω i} := by
  rw [randomColMeasure_real_mem G d hv i]
  exact randomColWeight_ge_one_div_two_mul hd (chosenHighDegCount_le G d) i

/-- Subset-avoidance upper bound: for $d \ge 1$, any color $i \in \mathrm{Fin}(d + 1)$, and any
$S \subseteq V'$, $\mathbb{P}(S \cap V_i = \emptyset) \le (1 - 1 / (2d))^{|S|}$. -/
theorem randomColMeasure_real_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (i : Fin (d + 1)) (S : Finset V) (hS : S ⊆ randomColSubset G d) :
    (randomColMeasure G d).real {ω | Disjoint S (coloringOfAssign ω i)} ≤
      (1 - 1 / (2 * (d : ℝ))) ^ S.card := by
  let A : V → Set (V → Fin (d + 1)) := fun v ↦
    {ω : V → Fin (d + 1) | v ∈ coloringOfAssign ω i}ᶜ
  have hmeas_mem : ∀ v : V,
      MeasurableSet {ω : V → Fin (d + 1) | v ∈ coloringOfAssign ω i} := fun v ↦ by
    have heq : {ω : V → Fin (d + 1) | v ∈ coloringOfAssign ω i} =
        (fun ω : V → Fin (d + 1) ↦ ω v) ⁻¹' ({i} : Set (Fin (d + 1))) := by
      ext ω; simp
    rw [heq]; exact (measurableSet_singleton i).preimage (measurable_pi_apply v)
  have hindep := iIndepFun_randomColMeasure G d
  have hmeas_bi :
      randomColMeasure G d (⋂ v ∈ S, A v) = ∏ v ∈ S, randomColMeasure G d (A v) := by
    have hA_pre : ∀ v : V, A v = (fun ω : V → Fin (d + 1) ↦ ω v) ⁻¹' ({i}ᶜ : Set (Fin (d + 1))) :=
      fun v ↦ by ext ω; simp [A]
    simp_rw [hA_pre]
    exact hindep.measure_inter_preimage_eq_mul S fun _ _ ↦ (measurableSet_singleton i).compl
  have hset : {ω : V → Fin (d + 1) | Disjoint S (coloringOfAssign ω i)} =
      ⋂ v ∈ S, A v := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.disjoint_left, A, Set.mem_compl_iff,
      mem_coloringOfAssign_iff]
  rw [hset, MeasureTheory.measureReal_def, hmeas_bi, ENNReal.toReal_prod]
  have hle : ∀ v ∈ S, ((randomColMeasure G d) (A v)).toReal ≤ 1 - 1 / (2 * (d : ℝ)) :=
    fun v hv ↦ by
      have hcomp : (randomColMeasure G d).real (A v) = 1 -
          (randomColMeasure G d).real {ω | v ∈ coloringOfAssign ω i} := by
        rw [MeasureTheory.measureReal_compl (hmeas_mem v), MeasureTheory.probReal_univ]
      change (randomColMeasure G d).real (A v) ≤ _
      rw [hcomp]
      linarith [randomColMeasure_real_mem_ge G hd (hS hv) i]
  have hprod_le : ∏ v ∈ S, ((randomColMeasure G d) (A v)).toReal ≤
      ∏ _v ∈ S, (1 - 1 / (2 * (d : ℝ))) := by
    gcongr with v hv
    exact hle v hv
  simpa using hprod_le

/-- Singleton mass formula for `randomColMeasure G d` as a product over vertices. -/
theorem randomColMeasure_real_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (ω : V → Fin (d + 1)) :
    (randomColMeasure G d).real ({ω} : Set (V → Fin (d + 1))) =
      ∏ v : V, (randomColCoordMeasure G d v).real ({ω v} : Set (Fin (d + 1))) := by
  rw [MeasureTheory.measureReal_def, randomColMeasure, MeasureTheory.Measure.pi_singleton,
    ENNReal.toReal_prod]
  rfl

/-- Finite-event probability formula for `randomColMeasure G d` by summing over assignments. -/
theorem randomColMeasure_real_setOf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (P : (V → Fin (d + 1)) → Prop)
    [DecidablePred P] :
    (randomColMeasure G d).real {ω | P ω} =
      ∑ ω ∈ Finset.univ.filter P,
        ∏ v : V, (randomColCoordMeasure G d v).real ({ω v} : Set (Fin (d + 1))) := by
  have hset : {ω : V → Fin (d + 1) | P ω} =
      ⋃ ω ∈ Finset.univ.filter P, ({ω} : Set (V → Fin (d + 1))) := by
    ext ω; simp
  have hdisj : (↑(Finset.univ.filter P) : Set (V → Fin (d + 1))).PairwiseDisjoint
      (fun ω ↦ ({ω} : Set (V → Fin (d + 1)))) := fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
  rw [hset, MeasureTheory.measureReal_biUnion_finset hdisj (fun ω _ ↦ measurableSet_singleton ω)]
  exact Finset.sum_congr rfl fun ω _ ↦ randomColMeasure_real_singleton G d ω

end RandomColoringMeasure

end Papers.arxiv_2412_14364
