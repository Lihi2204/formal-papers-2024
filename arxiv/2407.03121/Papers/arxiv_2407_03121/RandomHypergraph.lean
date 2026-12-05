module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dhruv Mubayi and Jacques Verstraëte, "Erdős-Rogers functions for arbitrary pairs of graphs",
arXiv:2407.03121 (v1), https://arxiv.org/abs/2407.03121. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Hypergraph.Girth
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2407_03121.HypergraphGirth
public import TauCeti.Combinatorics.Hypergraph.Basic

import PaperLib.Combinatorics.GirthRamseyTheory.BernoulliGraph
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Sum

/-!
# Random High-Girth Uniform Hypergraph Alteration

This module formalizes Appendix Proposition B (`\label{random}`, lines 487–515) of Dhruv Mubayi
and Jacques Verstraëte, *Erdős-Rogers functions for arbitrary pairs of graphs*
(`arXiv:2407.03121v1`):

For every uniformity $r \ge 2$, setting $\delta = 1 / (5 r^2)$, for all sufficiently large $t$
there exists a $t$-vertex $r$-uniform hypergraph $F^*$ of extended Berge girth at least $r + 2$
(hence without $2$-cycles or loose $\ell$-cycles for $2 \le \ell \le r + 1$) such that every
vertex subset $S$ of size $t^{1 - \delta} \le |S| < t$ has at least
$(1 / 10) \binom{|S|}{r - 1} (t - |S|) t^{1 - r + 1 / (2r)}$ hyperedges $e \in E(F^*)$ with
$|e \cap S| = r - 1$.

## Main declarations

- `eventually_exists_egirth_ge_and_sEdge_card_ge`, `exists_threshold_egirth_ge_and_sEdge_card_ge`

## Source correspondence

- `main.tex` (`arXiv:2407.03121v1`, Appendix):
  - `\label{random}` (Proposition B, lines 487–515):
    `eventually_exists_egirth_ge_and_sEdge_card_ge`,
    `exists_threshold_egirth_ge_and_sEdge_card_ge`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2407_03121

open Finset Hypergraph TauCeti TauCeti.UniformHypergraph

/-! ### 1. Bernoulli Tail Inequalities -/

section TailInequalities

private lemma bernoulliWeight_union_of_disjoint {α : Type*} [DecidableEq α] (p : ℝ)
    {F₁ F₂ A₁ A₂ : Finset α} (hdF : Disjoint F₁ F₂) (hA₁ : A₁ ⊆ F₁) (hA₂ : A₂ ⊆ F₂) :
    Finset.bernoulliWeight p (F₁ ∪ F₂) (A₁ ∪ A₂) =
      Finset.bernoulliWeight p F₁ A₁ * Finset.bernoulliWeight p F₂ A₂ := by
  have hdA : Disjoint A₁ A₂ := Disjoint.mono hA₁ hA₂ hdF
  have hsdiff : (F₁ ∪ F₂) \ (A₁ ∪ A₂) = (F₁ \ A₁) ∪ (F₂ \ A₂) := by
    ext x
    simp only [mem_sdiff, mem_union]
    have hne : ¬ (x ∈ F₁ ∧ x ∈ F₂) := fun ⟨hx₁, hx₂⟩ ↦ disjoint_left.mp hdF hx₁ hx₂
    grind
  have hdsdiff : Disjoint (F₁ \ A₁) (F₂ \ A₂) := Disjoint.mono sdiff_subset sdiff_subset hdF
  rw [Finset.bernoulliWeight_def, Finset.bernoulliWeight_def, Finset.bernoulliWeight_def,
    hsdiff, card_union_of_disjoint hdA, card_union_of_disjoint hdsdiff, pow_add, pow_add]
  ring

private lemma sum_bernoulliWeight_mul_pow_card_inter {α : Type*} [DecidableEq α] (p z : ℝ)
    {F M : Finset α} (hMF : M ⊆ F) :
    ∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * z ^ #(A ∩ M) =
      (p * z + (1 - p)) ^ #M := by
  have hd : Disjoint M (F \ M) := disjoint_sdiff_self_right
  have hunion : M ∪ (F \ M) = F := union_sdiff_of_subset hMF
  have hiu : ∀ B : Finset α, B ∩ M ∪ (B \ M) = B := fun B ↦ by
    ext x
    simp only [mem_union, mem_inter, mem_sdiff]
    by_cases hxM : x ∈ M <;> simp [hxM]
  have hbij : ∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * z ^ #(A ∩ M) =
      ∑ P ∈ M.powerset ×ˢ (F \ M).powerset,
        Finset.bernoulliWeight p F (P.1 ∪ P.2) * z ^ #P.1 := by
    refine sum_bij (fun A _ ↦ (A ∩ M, A \ M)) ?_ ?_ ?_ ?_
    · intro A hA
      exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
        mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp hA) Subset.rfl)⟩
    · intro A₁ _ A₂ _ hEq
      obtain ⟨h1, h2⟩ := Prod.mk.inj hEq
      rw [← hiu A₁, ← hiu A₂, h1, h2]
    · rintro ⟨A₁, A₂⟩ hP
      obtain ⟨hA₁, hA₂⟩ := mem_product.mp hP
      have hA₁M : A₁ ⊆ M := mem_powerset.mp hA₁
      have hA₂FM : A₂ ⊆ F \ M := mem_powerset.mp hA₂
      have hcap : (A₁ ∪ A₂) ∩ M = A₁ := by
        ext x
        simp only [mem_inter, mem_union]
        exact ⟨fun ⟨hx, hxM⟩ ↦ hx.elim id fun hx₂ ↦ absurd hxM (mem_sdiff.mp (hA₂FM hx₂)).2,
          fun hx₁ ↦ ⟨Or.inl hx₁, hA₁M hx₁⟩⟩
      have hsd : (A₁ ∪ A₂) \ M = A₂ := by
        ext x
        simp only [mem_sdiff, mem_union]
        exact ⟨fun ⟨hx, hxM⟩ ↦ hx.elim (fun hx₁ ↦ absurd (hA₁M hx₁) hxM) id,
          fun hx₂ ↦ ⟨Or.inr hx₂, (mem_sdiff.mp (hA₂FM hx₂)).2⟩⟩
      exact ⟨A₁ ∪ A₂, mem_powerset.mpr (union_subset (hA₁M.trans hMF)
        (hA₂FM.trans sdiff_subset)), Prod.ext hcap hsd⟩
    · intro A _
      rw [hiu]
  have hfactor : ∀ P ∈ M.powerset ×ˢ (F \ M).powerset,
      Finset.bernoulliWeight p F (P.1 ∪ P.2) * z ^ #P.1 =
        ((p * z) ^ #P.1 * (1 - p) ^ (#M - #P.1)) *
          Finset.bernoulliWeight p (F \ M) P.2 := by
    rintro ⟨A₁, A₂⟩ hP
    obtain ⟨hA₁, hA₂⟩ := mem_product.mp hP
    have hA₁M : A₁ ⊆ M := mem_powerset.mp hA₁
    nth_rw 1 [← hunion]
    rw [bernoulliWeight_union_of_disjoint p hd hA₁M (mem_powerset.mp hA₂),
      Finset.bernoulliWeight_def p M A₁, card_sdiff_of_subset hA₁M, mul_pow]
    ring
  rw [hbij, sum_congr rfl hfactor, sum_product]
  have hinner : ∀ x ∈ M.powerset,
      ∑ y ∈ (F \ M).powerset,
        ((p * z) ^ #x * (1 - p) ^ (#M - #x)) * Finset.bernoulliWeight p (F \ M) y =
      (p * z) ^ #x * (1 - p) ^ (#M - #x) := by
    intro x _
    rw [← mul_sum, Finset.sum_bernoulliWeight_powerset, mul_one]
  rw [sum_congr rfl hinner,
    sum_powerset_apply_card (fun k ↦ (p * z) ^ k * (1 - p) ^ (#M - k)), add_pow]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [nsmul_eq_mul]
  ring

private lemma sum_bernoulliWeight_card_inter_le_half_le_exp {α : Type*} [DecidableEq α]
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {F M : Finset α} (hMF : M ⊆ F) :
    ∑ A ∈ F.powerset with (#(A ∩ M) : ℝ) ≤ (#M : ℝ) * p / 2, Finset.bernoulliWeight p F A ≤
      Real.exp (- ((#M : ℝ) * p) / 12) := by
  set μ : ℝ := (#M : ℝ) * p
  set z : ℝ := Real.exp (- (1 / 2 : ℝ))
  have hz_le : z ≤ 2 / 3 := by
    have h32 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
      have h := Real.add_one_le_exp (1 / 2 : ℝ)
      linarith
    dsimp only [z]
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    linarith
  have h1 : ∑ A ∈ F.powerset with (#(A ∩ M) : ℝ) ≤ μ / 2, Finset.bernoulliWeight p F A ≤
      Real.exp (μ / 4) * ∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * z ^ #(A ∩ M) := by
    rw [mul_sum, sum_filter]
    refine sum_le_sum fun A _ ↦ ?_
    have hw0 : 0 ≤ Finset.bernoulliWeight p F A := Finset.bernoulliWeight_nonneg hp₀ hp₁ F A
    split_ifs with hle
    · have hexp_ge : 1 ≤ Real.exp (μ / 4) * z ^ #(A ∩ M) := by
        dsimp only [z]
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        exact Real.one_le_exp (by linarith)
      calc Finset.bernoulliWeight p F A = Finset.bernoulliWeight p F A * 1 := (mul_one _).symm
        _ ≤ Finset.bernoulliWeight p F A * (Real.exp (μ / 4) * z ^ #(A ∩ M)) :=
            mul_le_mul_of_nonneg_left hexp_ge hw0
        _ = Real.exp (μ / 4) * (Finset.bernoulliWeight p F A * z ^ #(A ∩ M)) := by ring
    · exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg hw0 (pow_nonneg (Real.exp_nonneg _) _))
  have hbase_nonneg : 0 ≤ p * z + (1 - p) :=
    add_nonneg (mul_nonneg hp₀ (Real.exp_nonneg _)) (sub_nonneg.mpr hp₁)
  have hbase_le : p * z + (1 - p) ≤ Real.exp (- (p / 3)) := by
    have hlin : p * z + (1 - p) ≤ 1 - p / 3 := by nlinarith
    exact hlin.trans (Real.one_sub_le_exp_neg (p / 3))
  calc ∑ A ∈ F.powerset with (#(A ∩ M) : ℝ) ≤ μ / 2, Finset.bernoulliWeight p F A
      ≤ Real.exp (μ / 4) * (p * z + (1 - p)) ^ #M := by
          rwa [sum_bernoulliWeight_mul_pow_card_inter p z hMF] at h1
    _ ≤ Real.exp (μ / 4) * (Real.exp (- (p / 3))) ^ #M :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase_nonneg hbase_le #M)
            (Real.exp_nonneg _)
    _ = Real.exp (- μ / 12) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          dsimp only [μ]
          ring

private lemma sum_bernoulliWeight_exists_disjoint_le {α : Type*} [DecidableEq α]
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {F : Finset α} {ℓ k : ℕ} (hk : 1 ≤ k)
    {Cyc : Finset (Finset α)} (hCyc : Cyc ⊆ F.powersetCard ℓ) :
    ∑ A ∈ F.powerset with
        (∃ D ⊆ Cyc, #D = k ∧ (D : Set (Finset α)).Pairwise Disjoint ∧ ∀ C ∈ D, C ⊆ A),
      Finset.bernoulliWeight p F A ≤
        ((#Cyc : ℝ) * p ^ ℓ * Real.exp 1 / (k : ℝ)) ^ k := by
  classical
  let Pdisj : Finset (Finset (Finset α)) :=
    (Cyc.powersetCard k).filter fun D ↦ (D : Set (Finset α)).Pairwise Disjoint
  have hle_sum :
      ∑ A ∈ F.powerset with
          (∃ D ⊆ Cyc, #D = k ∧ (D : Set (Finset α)).Pairwise Disjoint ∧ ∀ C ∈ D, C ⊆ A),
        Finset.bernoulliWeight p F A ≤
      ∑ D ∈ Pdisj, ∑ A ∈ F.powerset with D.biUnion id ⊆ A, Finset.bernoulliWeight p F A := by
    have hpoint : ∀ A ∈ F.powerset,
        (if (∃ D ⊆ Cyc, #D = k ∧ (D : Set (Finset α)).Pairwise Disjoint ∧ ∀ C ∈ D, C ⊆ A)
         then Finset.bernoulliWeight p F A else 0) ≤
        ∑ D ∈ Pdisj, if D.biUnion id ⊆ A then Finset.bernoulliWeight p F A else 0 := by
      intro A _
      have hw0 : 0 ≤ Finset.bernoulliWeight p F A := Finset.bernoulliWeight_nonneg hp₀ hp₁ F A
      let gD : Finset (Finset α) → ℝ := fun D ↦
        if D.biUnion id ⊆ A then Finset.bernoulliWeight p F A else 0
      have hgD_nonneg : ∀ D ∈ Pdisj, 0 ≤ gD D := fun D _ ↦ by
        dsimp only [gD]; split_ifs <;> [exact hw0; exact le_rfl]
      split_ifs with hex
      · obtain ⟨D₀, hD₀C, hD₀k, hD₀disj, hD₀A⟩ := hex
        have hD₀P : D₀ ∈ Pdisj := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hD₀C, hD₀k⟩, hD₀disj⟩
        have hbiU : D₀.biUnion id ⊆ A := biUnion_subset.mpr hD₀A
        calc Finset.bernoulliWeight p F A
            = gD D₀ := by simp only [gD, hbiU, ↓reduceIte]
          _ ≤ ∑ D ∈ Pdisj, gD D := single_le_sum hgD_nonneg hD₀P
      · exact sum_nonneg hgD_nonneg
    rw [sum_filter]
    calc ∑ A ∈ F.powerset,
            (if ∃ D ⊆ Cyc, #D = k ∧ (D : Set (Finset α)).Pairwise Disjoint ∧ ∀ C ∈ D, C ⊆ A
             then Finset.bernoulliWeight p F A else 0)
        ≤ ∑ A ∈ F.powerset, ∑ D ∈ Pdisj,
            if D.biUnion id ⊆ A then Finset.bernoulliWeight p F A else 0 :=
          sum_le_sum hpoint
      _ = ∑ D ∈ Pdisj, ∑ A ∈ F.powerset with D.biUnion id ⊆ A, Finset.bernoulliWeight p F A := by
          rw [sum_comm]
          exact sum_congr rfl fun _ _ ↦ (sum_filter _ _).symm
  have hterm : ∀ D ∈ Pdisj,
      ∑ A ∈ F.powerset with D.biUnion id ⊆ A, Finset.bernoulliWeight p F A = (p ^ ℓ) ^ k := by
    intro D hD
    obtain ⟨hDcard, hDdisj⟩ := mem_filter.mp hD
    obtain ⟨hDC, hDk⟩ := mem_powersetCard.mp hDcard
    have hbiF : D.biUnion id ⊆ F := biUnion_subset.mpr fun C hC ↦
      (mem_powersetCard.mp (hCyc (hDC hC))).1
    have hcard_bi : #(D.biUnion id) = ℓ * k := by
      have hdisj_id : (D : Set (Finset α)).PairwiseDisjoint id :=
        fun C₁ hC₁ C₂ hC₂ hne ↦ hDdisj hC₁ hC₂ hne
      rw [card_biUnion hdisj_id]
      have hC_eq : ∀ C ∈ D, #(id C) = ℓ := fun C hC ↦ (mem_powersetCard.mp (hCyc (hDC hC))).2
      rw [sum_congr rfl hC_eq, sum_const, hDk, smul_eq_mul, mul_comm]
    rw [Finset.sum_bernoulliWeight_filter_subset p hbiF, hcard_bi, pow_mul]
  have hP_card : (k.factorial : ℝ) * (#Pdisj : ℝ) ≤ (#Cyc : ℝ) ^ k := by
    have hnat : k.factorial * #Pdisj ≤ #Cyc ^ k := calc
      k.factorial * #Pdisj ≤ k.factorial * #(Cyc.powersetCard k) :=
        Nat.mul_le_mul_left _ (card_filter_le _ _)
      _ = k.factorial * (#Cyc).choose k := by rw [card_powersetCard]
      _ = (#Cyc).descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose #Cyc k).symm
      _ ≤ #Cyc ^ k := Nat.descFactorial_le_pow #Cyc k
    exact_mod_cast hnat
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hstirling : (1 : ℝ) / (k.factorial : ℝ) ≤ (Real.exp 1 / (k : ℝ)) ^ k := by
    have hexp := Real.pow_div_factorial_le_exp (k : ℝ) hk_pos.le k
    have hexp_pow : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by simp
    rw [hexp_pow] at hexp
    rw [div_pow, div_le_div_iff₀ hfac_pos (pow_pos hk_pos k), one_mul]
    exact (div_le_iff₀ hfac_pos).mp hexp
  calc ∑ A ∈ F.powerset with
          (∃ D ⊆ Cyc, #D = k ∧ (D : Set (Finset α)).Pairwise Disjoint ∧ ∀ C ∈ D, C ⊆ A),
        Finset.bernoulliWeight p F A
      ≤ (#Pdisj : ℝ) * (p ^ ℓ) ^ k := by
          rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul] at hle_sum
          exact hle_sum
    _ = ((k.factorial : ℝ) * (#Pdisj : ℝ)) * (1 / (k.factorial : ℝ)) * (p ^ ℓ) ^ k := by
          field_simp [hfac_pos.ne']
    _ ≤ (#Cyc : ℝ) ^ k * (Real.exp 1 / (k : ℝ)) ^ k * (p ^ ℓ) ^ k := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul hP_card hstirling (by positivity) (by positivity))
            (pow_nonneg (pow_nonneg hp₀ ℓ) k)
    _ = ((#Cyc : ℝ) * p ^ ℓ * Real.exp 1 / (k : ℝ)) ^ k := by
          rw [← mul_pow, ← mul_pow]
          congr 1
          ring

end TailInequalities

section RandomHighGirthHypergraph

private lemma exists_max_disjoint_subfamily {α : Type*} (G : Finset (Finset α)) :
    ∃ B ⊆ G, (B : Set (Finset α)).Pairwise Disjoint ∧
      ∀ B' ⊆ G, (B' : Set (Finset α)).Pairwise Disjoint → #B' ≤ #B := by
  classical
  let cands : Finset (Finset (Finset α)) :=
    G.powerset.filter fun B ↦ (B : Set (Finset α)).Pairwise Disjoint
  have hne : cands.Nonempty := ⟨∅, mem_filter.mpr ⟨empty_mem_powerset G, by simp⟩⟩
  obtain ⟨B, hB, hmax⟩ := exists_max_image cands card hne
  obtain ⟨hBG, hBdisj⟩ := mem_filter.mp hB
  exact ⟨B, mem_powerset.mp hBG, hBdisj,
    fun B' hB'G hB'disj ↦ hmax B' (mem_filter.mpr ⟨mem_powerset.mpr hB'G, hB'disj⟩)⟩

private def hypergraphFromFinset {V : Type*} (C : Finset (Finset V)) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := {e | ∃ f ∈ C, (f : Set V) = e}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

private lemma mem_edgeSet_hypergraphFromFinset {V : Type*} {C : Finset (Finset V)} {f : Finset V} :
    (f : Set V) ∈ (hypergraphFromFinset C).edgeSet ↔ f ∈ C := by
  change (∃ g ∈ C, (g : Set V) = (f : Set V)) ↔ f ∈ C
  exact ⟨fun ⟨g, hg, hgf⟩ ↦ Finset.coe_injective hgf ▸ hg, fun hf ↦ ⟨f, hf, rfl⟩⟩

private noncomputable def bergeCycleSets (r t ℓ : ℕ) : Finset (Finset (Finset (Fin t))) :=
  @Finset.filter (Finset (Finset (Fin t)))
    (fun C ↦ ∃ (u : Fin t) (w : (hypergraphFromFinset C).Walk u u), w.IsCycle ∧ w.length = ℓ)
    (Classical.decPred _) (((univ : Finset (Fin t)).powersetCard r).powersetCard ℓ)

private lemma mem_bergeCycleSets_iff {r t ℓ : ℕ} {C : Finset (Finset (Fin t))} :
    C ∈ bergeCycleSets r t ℓ ↔
      C ∈ ((univ : Finset (Fin t)).powersetCard r).powersetCard ℓ ∧
        ∃ (u : Fin t) (w : (hypergraphFromFinset C).Walk u u), w.IsCycle ∧ w.length = ℓ := by
  unfold bergeCycleSets
  exact @Finset.mem_filter _ _ (Classical.decPred _) _ _

private lemma bergeCycleSets_subset_powersetCard {r t ℓ : ℕ} :
    bergeCycleSets r t ℓ ⊆ ((univ : Finset (Fin t)).powersetCard r).powersetCard ℓ :=
  fun _ h ↦ (mem_bergeCycleSets_iff.mp h).1

private lemma exists_mem_bergeCycleSets_of_isCycle {r t : ℕ}
    {A : Finset (Finset (Fin t))} (hA : A ⊆ (univ : Finset (Fin t)).powersetCard r)
    {u : Fin t} (w : (hypergraphFromFinset A).Walk u u) (hw : w.IsCycle) :
    ∃ C ∈ bergeCycleSets r t w.length, C ⊆ A ∧
      ∀ f : Finset (Fin t), (f : Set (Fin t)) ∈ w.edges ↔ f ∈ C := by
  classical
  let C : Finset (Finset (Fin t)) := A.filter fun f ↦ (f : Set (Fin t)) ∈ w.edges
  have hCA : C ⊆ A := filter_subset _ _
  have hiff : ∀ f : Finset (Fin t), (f : Set (Fin t)) ∈ w.edges ↔ f ∈ C := fun f ↦ by
    simp only [C, mem_filter]
    exact ⟨fun hmem ↦ ⟨mem_edgeSet_hypergraphFromFinset.mp (w.mem_edgeSet_of_mem_edges hmem), hmem⟩,
      fun h ↦ h.2⟩
  have hC_card : #C = w.length := by
    have himg : w.edges.toFinset = C.image (fun f : Finset (Fin t) ↦ (f : Set (Fin t))) := by
      ext s
      simp only [List.mem_toFinset, mem_image]
      refine ⟨fun hs ↦ ?_, fun ⟨f, hfC, hfEq⟩ ↦ hfEq ▸ (hiff f).mpr hfC⟩
      obtain ⟨f, _, hfs⟩ := w.mem_edgeSet_of_mem_edges hs
      exact ⟨f, (hiff f).mp (hfs ▸ hs), hfs⟩
    have hcard_img : #(C.image (fun f : Finset (Fin t) ↦ (f : Set (Fin t)))) = #C :=
      card_image_of_injective C Finset.coe_injective
    rw [← hcard_img, ← himg, List.toFinset_card_of_nodup hw.2.2, w.length_edges]
  have hlift : ∀ {x y : Fin t} (q : (hypergraphFromFinset A).Walk x y),
      (∀ e ∈ q.edges, e ∈ (hypergraphFromFinset C).edgeSet) →
      ∃ q' : (hypergraphFromFinset C).Walk x y,
        q'.length = q.length ∧ q'.vertices = q.vertices ∧ q'.edges = q.edges := by
    intro x y q
    induction q with
    | nil hx => intro _; exact ⟨.nil (Set.mem_univ _), rfl, rfl, rfl⟩
    | cons e _ ha hb hne p ih =>
      intro hall
      have heC : e ∈ (hypergraphFromFinset C).edgeSet := hall e List.mem_cons_self
      obtain ⟨p', hp1, hp2, hp3⟩ := ih fun e' he' ↦ hall e' (List.mem_cons_of_mem _ he')
      exact ⟨.cons e heC ha hb hne p', by simp [hp1], by simp [hp2], by simp [hp3]⟩
  obtain ⟨wC, hwC_len, hwC_vert, hwC_edge⟩ := hlift w fun e he ↦ by
    obtain ⟨f, _, rfl⟩ := w.mem_edgeSet_of_mem_edges he
    exact mem_edgeSet_hypergraphFromFinset.mpr ((hiff f).mp he)
  have hwC_cyc : wC.IsCycle := by
    rw [Hypergraph.Walk.isCycle_iff, hwC_len, hwC_vert, hwC_edge]
    exact hw
  exact ⟨C, mem_bergeCycleSets_iff.mpr ⟨mem_powersetCard.mpr ⟨hCA.trans hA, hC_card⟩,
    u, wC, hwC_cyc, hwC_len⟩, hCA, hiff⟩

private def sEdges {t : ℕ} (r : ℕ) (S : Finset (Fin t)) : Finset (Finset (Fin t)) :=
  ((univ : Finset (Fin t)).powersetCard r).filter fun e ↦ #(e ∩ S) = r - 1

private lemma card_sEdges {r t : ℕ} (hr : 1 ≤ r) (S : Finset (Fin t)) :
    #(sEdges r S) = (#S).choose (r - 1) * (t - #S) := by
  let P : Finset (Finset (Fin t) × Fin t) := S.powersetCard (r - 1) ×ˢ (univ \ S)
  let f : Finset (Fin t) × Fin t → Finset (Fin t) := fun p ↦ insert p.2 p.1
  have hc : ∀ (A : Finset (Fin t)) (v : Fin t), A ⊆ S → v ∉ S → insert v A ∩ S = A := by
    intro A v hAS hvS
    ext x; simp only [mem_inter, mem_insert]
    exact ⟨fun ⟨hx, hxS⟩ ↦ hx.elim (fun h ↦ absurd (h ▸ hxS) hvS) id,
      fun hxA ↦ ⟨Or.inr hxA, hAS hxA⟩⟩
  have himg : sEdges r S = P.image f := by
    ext e
    simp only [sEdges, mem_filter, mem_powersetCard, subset_univ, true_and, mem_image,
      mem_product, mem_sdiff, mem_univ, P, f]
    constructor
    · intro ⟨her, heS⟩
      have hsd1 : #(e \ S) = 1 := by have := card_sdiff_add_card_inter e S; omega
      obtain ⟨v, hv⟩ := card_eq_one.mp hsd1
      have hvS : v ∉ S := (mem_sdiff.mp (hv ▸ mem_singleton_self v : v ∈ e \ S)).2
      refine ⟨(e ∩ S, v), ⟨⟨inter_subset_right, heS⟩, hvS⟩, ?_⟩
      ext x
      simp only [mem_insert, mem_inter]
      by_cases hxS : x ∈ S
      · simp [hxS, show x ≠ v from fun h ↦ hvS (h ▸ hxS)]
      · have hxv : x ∈ e ↔ x = v := by
          have := congrArg (x ∈ ·) hv
          simpa [mem_sdiff, mem_singleton, hxS] using this
        simp [hxS, hxv]
    · rintro ⟨⟨A, v⟩, ⟨⟨hAS, hAc⟩, hvS⟩, rfl⟩
      have hvA : v ∉ A := fun hv ↦ hvS (hAS hv)
      refine ⟨?_, by rw [hc A v hAS hvS, hAc]⟩
      rw [card_insert_of_notMem hvA, hAc]; omega
  have hinj : Set.InjOn f P := by
    rintro ⟨A₁, v₁⟩ h₁ ⟨A₂, v₂⟩ h₂ hEq
    obtain ⟨hA₁, hv₁⟩ := mem_product.mp h₁
    obtain ⟨hA₂, hv₂⟩ := mem_product.mp h₂
    have hA₁S : A₁ ⊆ S := (mem_powersetCard.mp hA₁).1
    have hA₂S : A₂ ⊆ S := (mem_powersetCard.mp hA₂).1
    have hv₁S : v₁ ∉ S := (mem_sdiff.mp hv₁).2
    have hv₂S : v₂ ∉ S := (mem_sdiff.mp hv₂).2
    have hcap : A₁ = A₂ := by
      have h := congrArg (· ∩ S) hEq
      rwa [hc A₁ v₁ hA₁S hv₁S, hc A₂ v₂ hA₂S hv₂S] at h
    have hv : v₁ = v₂ := by
      have hmem : v₁ ∈ insert v₂ A₂ := by
        have hEq' : insert v₁ A₁ = insert v₂ A₂ := hEq
        rw [← hEq']
        exact mem_insert_self v₁ A₁
      rcases mem_insert.mp hmem with h12 | hv₁A₂
      · exact h12
      · exact absurd (hA₂S hv₁A₂) hv₁S
    exact Prod.ext hcap hv
  rw [himg, card_image_of_injOn hinj, card_product, card_powersetCard,
    card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]

private lemma card_biUnion_bergeCycleSet_le {r t ℓ : ℕ} (hr : 2 ≤ r)
    {C : Finset (Finset (Fin t))} (hC : C ∈ bergeCycleSets r t ℓ) :
    #(C.biUnion id) ≤ ℓ * (r - 1) := by
  classical
  obtain ⟨hCF, u, w, hw_cyc, hw_len⟩ := mem_bergeCycleSets_iff.mp hC
  obtain ⟨hCsub, hCcard⟩ := mem_powersetCard.mp hCF
  let Vt : Finset (Fin t) := w.vertices.tail.toFinset
  have hVt_card : #Vt = ℓ := by
    rw [List.toFinset_card_of_nodup hw_cyc.2.1, List.length_tail, w.length_vertices,
      Nat.add_sub_cancel, hw_len]
  have hu_Vt : u ∈ Vt := by
    cases w with
    | nil _ => have := hw_cyc.1; simp at this
    | cons _ _ _ _ _ p => exact List.mem_toFinset.mpr p.end_mem_vertices
  have hmem_vt : ∀ x ∈ w.vertices, x ∈ Vt := fun x hx ↦ by
    rw [w.vertices_eq_cons_tail, List.mem_cons] at hx
    exact hx.elim (fun hxu ↦ hxu ▸ hu_Vt) List.mem_toFinset.mpr
  have he_in_w : ∀ e ∈ C, (e : Set (Fin t)) ∈ w.edges := by
    by_contra! hex
    obtain ⟨e₀, he₀C, he₀not⟩ := hex
    have hsub_erase :
        w.edges.toFinset ⊆ (C.erase e₀).image (fun f : Finset (Fin t) ↦ (f : Set _)) := by
      intro s hs
      obtain ⟨f, hfC, rfl⟩ := w.mem_edgeSet_of_mem_edges (List.mem_toFinset.mp hs)
      exact mem_image.mpr
        ⟨f, mem_erase.mpr ⟨fun hf0 ↦ he₀not (hf0 ▸ List.mem_toFinset.mp hs), hfC⟩, rfl⟩
    have h1 : #w.edges.toFinset = ℓ := by
      rw [List.toFinset_card_of_nodup hw_cyc.2.2, w.length_edges, hw_len]
    have h2 : #w.edges.toFinset ≤ #(C.erase e₀) :=
      (card_le_card hsub_erase).trans card_image_le
    have h3 : #(C.erase e₀) < #C := card_erase_lt_of_mem he₀C
    omega
  have he_sdiff : ∀ e ∈ C, #(e \ Vt) ≤ r - 2 := fun e heC ↦ by
    obtain ⟨x, hx, y, hy, hxy, hxe, hye⟩ := w.exists_mem_vertices_of_mem_edges (he_in_w e heC)
    have hpair_sub : ({x, y} : Finset (Fin t)) ⊆ e ∩ Vt := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with hzx | hzy
      · exact hzx ▸ mem_inter.mpr ⟨hxe, hmem_vt x hx⟩
      · exact hzy ▸ mem_inter.mpr ⟨hye, hmem_vt y hy⟩
    have hcap2 : 2 ≤ #(e ∩ Vt) := (card_pair hxy).symm.trans_le (card_le_card hpair_sub)
    have her : #e = r := (mem_powersetCard.mp (hCsub heC)).2
    have hsum := card_sdiff_add_card_inter e Vt
    omega
  have hcov : C.biUnion id ⊆ Vt ∪ C.biUnion (fun e ↦ e \ Vt) := by
    intro x hx
    obtain ⟨e, heC, hxe⟩ := mem_biUnion.mp hx
    by_cases hxVt : x ∈ Vt
    · exact mem_union_left _ hxVt
    · exact mem_union_right _ (mem_biUnion.mpr ⟨e, heC, mem_sdiff.mpr ⟨hxe, hxVt⟩⟩)
  calc #(C.biUnion id)
      ≤ #(Vt ∪ C.biUnion (fun e ↦ e \ Vt)) := card_le_card hcov
    _ ≤ #Vt + #(C.biUnion (fun e ↦ e \ Vt)) := card_union_le _ _
    _ ≤ ℓ + ∑ e ∈ C, #(e \ Vt) := by rw [hVt_card]; exact Nat.add_le_add_left card_biUnion_le ℓ
    _ ≤ ℓ + ∑ _e ∈ C, (r - 2) := Nat.add_le_add_left (sum_le_sum he_sdiff) ℓ
    _ = ℓ + ℓ * (r - 2) := by rw [sum_const, hCcard, smul_eq_mul]
    _ = ℓ * (r - 1) := by
        have : 1 + (r - 2) = r - 1 := by omega
        calc ℓ + ℓ * (r - 2) = ℓ * (1 + (r - 2)) := by ring
          _ = ℓ * (r - 1) := by rw [this]

private lemma le_mul_sub_one_of_two_le {r ℓ : ℕ} (hr : 2 ≤ r) (hℓ : 2 ≤ ℓ) :
    r ≤ ℓ * (r - 1) := calc
  r ≤ 2 * (r - 1) := by omega
  _ ≤ ℓ * (r - 1) := Nat.mul_le_mul_right (r - 1) hℓ

private lemma card_bergeCycleSets_inter_sEdges_le {r t ℓ : ℕ} (hr : 2 ≤ r) (hℓ : 2 ≤ ℓ)
    (S : Finset (Fin t)) :
    #((bergeCycleSets r t ℓ).filter fun C ↦ ¬ Disjoint C (sEdges r S)) ≤
      ((ℓ * (r - 1)).choose r).choose ℓ * #(sEdges r S) * t ^ (ℓ * (r - 1) - r) := by
  classical
  set CycS := (bergeCycleSets r t ℓ).filter fun C ↦ ¬ Disjoint C (sEdges r S)
  set m : ℕ := ℓ * (r - 1) - r
  rcases eq_or_ne t 0 with rfl | ht0
  · have hF0 : (univ : Finset (Fin 0)).powersetCard r = ∅ := by
      ext e; simp only [mem_powersetCard, notMem_empty, iff_false]
      intro ⟨_, hcard⟩; rw [eq_empty_of_isEmpty e, card_empty] at hcard; omega
    have hC0 : CycS = ∅ := by
      ext C; simp only [CycS, mem_filter, mem_bergeCycleSets_iff, hF0, mem_powersetCard,
        subset_empty, notMem_empty, iff_false, not_and]
      intro ⟨⟨hCempty, hCℓ⟩, _⟩; rw [hCempty, card_empty] at hCℓ; omega
    simp [hC0]
  have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
  let v0 : Fin t := ⟨0, ht_pos⟩
  have hrm : r + m = ℓ * (r - 1) := by
    have := le_mul_sub_one_of_two_le hr hℓ
    omega
  let Pairs : Finset (Finset (Fin t) × (Fin m → Fin t)) := sEdges r S ×ˢ univ
  let fib : Finset (Fin t) × (Fin m → Fin t) → Finset (Finset (Finset (Fin t))) := fun p ↦
    ((p.1 ∪ univ.image p.2).powersetCard r).powersetCard ℓ
  have hcov : CycS ⊆ Pairs.biUnion fib := by
    intro C hC
    obtain ⟨hC_cyc, hnotdisj⟩ := mem_filter.mp hC
    obtain ⟨e₀, he₀C, he₀S⟩ := not_disjoint_iff.mp hnotdisj
    obtain ⟨hCF, -⟩ := mem_bergeCycleSets_iff.mp hC_cyc
    obtain ⟨hCsub, hCcard⟩ := mem_powersetCard.mp hCF
    have he₀r : #e₀ = r := (mem_powersetCard.mp (hCsub he₀C)).2
    have he₀_sub : e₀ ⊆ C.biUnion id := fun x hx ↦ mem_biUnion.mpr ⟨e₀, he₀C, hx⟩
    have hbi_le : #(C.biUnion id) ≤ ℓ * (r - 1) := card_biUnion_bergeCycleSet_le hr hC_cyc
    set R := C.biUnion id \ e₀
    have hR_le : #R ≤ m := by rw [card_sdiff_of_subset he₀_sub, he₀r]; omega
    let embR : Fin #R ≃ R :=
      ((Fin.castOrderIso (Fintype.card_coe R).symm).toEquiv).trans (Fintype.equivFin R).symm
    let f : Fin m → Fin t := fun i ↦ if hi : i.1 < #R then (embR ⟨i.1, hi⟩).1 else v0
    have hR_sub_img : R ⊆ univ.image f := fun x hx ↦ by
      let j : Fin #R := embR.symm ⟨x, hx⟩
      refine mem_image.mpr ⟨⟨j.1, j.2.trans_le hR_le⟩, mem_univ _, ?_⟩
      simp only [f, j.2, ↓reduceDIte]
      exact congrArg Subtype.val (embR.apply_symm_apply ⟨x, hx⟩)
    have hbi_sub : C.biUnion id ⊆ e₀ ∪ univ.image f := fun x hx ↦ by
      by_cases hxe₀ : x ∈ e₀
      · exact mem_union_left _ hxe₀
      · exact mem_union_right _ (hR_sub_img (mem_sdiff.mpr ⟨hx, hxe₀⟩))
    refine mem_biUnion.mpr ⟨(e₀, f), mem_product.mpr ⟨he₀S, mem_univ f⟩, ?_⟩
    refine mem_powersetCard.mpr ⟨fun e heC ↦ mem_powersetCard.mpr
      ⟨?_, (mem_powersetCard.mp (hCsub heC)).2⟩, hCcard⟩
    exact fun x hxe ↦ hbi_sub (mem_biUnion.mpr ⟨e, heC, hxe⟩)
  have hfib_le : ∀ p ∈ Pairs, #(fib p) ≤ ((ℓ * (r - 1)).choose r).choose ℓ := by
    rintro ⟨e₀, f⟩ hp
    have he₀r : #e₀ = r := (mem_powersetCard.mp (mem_filter.mp (mem_product.mp hp).1).1).2
    have hW_le : #(e₀ ∪ univ.image f) ≤ ℓ * (r - 1) := calc
      #(e₀ ∪ univ.image f) ≤ #e₀ + #(univ.image f) := card_union_le _ _
      _ ≤ r + #(univ : Finset (Fin m)) := by rw [he₀r]; exact Nat.add_le_add_left card_image_le r
      _ = ℓ * (r - 1) := by simpa using hrm
    dsimp only [fib]
    rw [card_powersetCard, card_powersetCard]
    exact Nat.choose_le_choose ℓ (Nat.choose_le_choose r hW_le)
  have hPairs_card : #Pairs = #(sEdges r S) * t ^ m := by simp [Pairs]
  calc #CycS ≤ #(Pairs.biUnion fib) := card_le_card hcov
    _ ≤ ∑ p ∈ Pairs, #(fib p) := card_biUnion_le
    _ ≤ ∑ _p ∈ Pairs, ((ℓ * (r - 1)).choose r).choose ℓ := sum_le_sum hfib_le
    _ = #Pairs * ((ℓ * (r - 1)).choose r).choose ℓ := by rw [sum_const, smul_eq_mul]
    _ = ((ℓ * (r - 1)).choose r).choose ℓ * #(sEdges r S) * t ^ m := by rw [hPairs_card]; ring

private lemma r_sub_one_choose_ge_pow_div_fac {r s : ℕ} (hr : 2 ≤ r)
    (hs : 2 * (r - 1) ≤ s) :
    ((s : ℝ) / 2) ^ (r - 1) / ((r - 1).factorial : ℝ) ≤ (s.choose (r - 1) : ℝ) := by
  set k : ℕ := r - 1
  have hk_pos : 1 ≤ k := by omega
  have hdesc_eq : k.factorial * s.choose k = s.descFactorial k :=
    (Nat.descFactorial_eq_factorial_mul_choose s k).symm
  have hdesc_ge : (s + 1 - k) ^ k ≤ s.descFactorial k := Nat.pow_sub_le_descFactorial s k
  have hsub_ge : ((s : ℝ) / 2) ≤ ((s + 1 - k : ℕ) : ℝ) := by
    have hks : k ≤ s + 1 := by omega
    rw [Nat.cast_sub hks, Nat.cast_add, Nat.cast_one]
    have h2k : 2 * (k : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  have hpow_le : ((s : ℝ) / 2) ^ k ≤ (s.descFactorial k : ℝ) := calc
    ((s : ℝ) / 2) ^ k ≤ (((s + 1 - k : ℕ) : ℝ)) ^ k :=
      pow_le_pow_left₀ (by positivity) hsub_ge k
    _ ≤ (s.descFactorial k : ℝ) := by exact_mod_cast hdesc_ge
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [div_le_iff₀ hfac_pos]
  calc ((s : ℝ) / 2) ^ k ≤ (s.descFactorial k : ℝ) := hpow_le
    _ = (s.choose k : ℝ) * (k.factorial : ℝ) := by rw [← hdesc_eq, Nat.cast_mul, mul_comm]

private noncomputable def maxDisjCycles (r t : ℕ) (A : Finset (Finset (Fin t))) (ℓ : ℕ) :
    Finset (Finset (Finset (Fin t))) :=
  (exists_max_disjoint_subfamily ((bergeCycleSets r t ℓ).filter (· ⊆ A))).choose

private lemma maxDisjCycles_spec {r t : ℕ} (A : Finset (Finset (Fin t))) (ℓ : ℕ) :
    maxDisjCycles r t A ℓ ⊆ (bergeCycleSets r t ℓ).filter (· ⊆ A) ∧
      (maxDisjCycles r t A ℓ : Set (Finset (Finset (Fin t)))).Pairwise Disjoint ∧
      ∀ B' ⊆ (bergeCycleSets r t ℓ).filter (· ⊆ A),
        (B' : Set (Finset (Finset (Fin t)))).Pairwise Disjoint →
        #B' ≤ #(maxDisjCycles r t A ℓ) :=
  (exists_max_disjoint_subfamily ((bergeCycleSets r t ℓ).filter (· ⊆ A))).choose_spec

private noncomputable def delCycleEdges (r t : ℕ) (A : Finset (Finset (Fin t))) :
    Finset (Finset (Fin t)) :=
  (Icc 2 (r + 1)).biUnion fun ℓ ↦ (maxDisjCycles r t A ℓ).biUnion id

private lemma egirth_pruned_ge {r t : ℕ} {A₀ : Finset (Finset (Fin t))}
    (hA₀ : A₀ ⊆ (univ : Finset (Fin t)).powersetCard r) :
    let Fstar : UniformHypergraph r (Fin t) :=
      { edges := A₀ \ delCycleEdges r t A₀
        edge_card := fun _e he ↦ (mem_powersetCard.mp (hA₀ (mem_sdiff.mp he).1)).2 }
    ((r + 2 : ℕ) : ℕ∞) ≤ Fstar.toHypergraph.egirth := by
  classical
  intro Fstar
  rw [Hypergraph.le_egirth]
  intro u w hw
  by_contra! hlt
  have hsub_hg : Fstar.toHypergraph.IsSubhypergraph (hypergraphFromFinset A₀) := by
    refine ⟨fun _ _ ↦ Set.mem_univ _, ?_⟩
    intro s hs
    have hsF : s ∈ Fstar.toHypergraph.edgeSet := hs
    rw [toHypergraph_edgeSet] at hsF
    obtain ⟨f, hf, rfl⟩ := hsF
    exact mem_edgeSet_hypergraphFromFinset.mpr (mem_sdiff.mp hf).1
  let wA := w.ofSubhypergraph hsub_hg
  have hwA_cyc : wA.IsCycle := hw.ofSubhypergraph hsub_hg
  have hwA_len : wA.length = w.length := w.length_ofSubhypergraph hsub_hg
  obtain ⟨C, hC_cyc, hCA₀, hC_edges⟩ := exists_mem_bergeCycleSets_of_isCycle hA₀ wA hwA_cyc
  set ℓ := wA.length
  have hℓI : ℓ ∈ Icc 2 (r + 1) := mem_Icc.mpr ⟨hwA_cyc.1, by omega⟩
  have hC_avail : C ∈ (bergeCycleSets r t ℓ).filter (· ⊆ A₀) := mem_filter.mpr ⟨hC_cyc, hCA₀⟩
  have hnot_all_disj : ¬ ∀ D ∈ maxDisjCycles r t A₀ ℓ, Disjoint C D := by
    intro hall
    have hmd := maxDisjCycles_spec A₀ ℓ (r := r) (t := t)
    have hCnot : C ∉ maxDisjCycles r t A₀ ℓ := fun hCm ↦ by
      have hCempty : C = ∅ := disjoint_self.mp (hall C hCm)
      have hCcard : #C = ℓ := (mem_powersetCard.mp (bergeCycleSets_subset_powersetCard hC_cyc)).2
      rw [hCempty, card_empty] at hCcard
      have := hwA_cyc.1; omega
    have hins_sub : insert C (maxDisjCycles r t A₀ ℓ) ⊆ (bergeCycleSets r t ℓ).filter (· ⊆ A₀) :=
      insert_subset_iff.mpr ⟨hC_avail, hmd.1⟩
    have hins_disj : ((insert C (maxDisjCycles r t A₀ ℓ) : Finset _) :
        Set (Finset (Finset (Fin t)))).Pairwise Disjoint := by
      rw [coe_insert]
      exact Set.pairwise_insert_of_symm.mpr ⟨hmd.2.1, fun D hD _ ↦ hall D hD⟩
    have hle := hmd.2.2 (insert C (maxDisjCycles r t A₀ ℓ)) hins_sub hins_disj
    rw [card_insert_of_notMem hCnot] at hle
    omega
  push Not at hnot_all_disj
  obtain ⟨D, hDmd, hCD⟩ := hnot_all_disj
  obtain ⟨e, heC, heD⟩ := not_disjoint_iff.mp hCD
  have he_del : e ∈ delCycleEdges r t A₀ :=
    mem_biUnion.mpr ⟨ℓ, hℓI, mem_biUnion.mpr ⟨D, hDmd, heD⟩⟩
  have he_w : (e : Set (Fin t)) ∈ w.edges := by
    have : (e : Set (Fin t)) ∈ wA.edges := (hC_edges e).mpr heC
    rwa [w.edges_ofSubhypergraph hsub_hg] at this
  have he_Fstar : e ∈ Fstar.edges :=
    coe_mem_toHypergraph_edgeSet.mp (w.mem_edgeSet_of_mem_edges he_w)
  exact (mem_sdiff.mp he_Fstar).2 he_del

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {A B : Finset α} {g : α → ℝ}
    (hg : ∀ a, 0 ≤ g a) : ∑ a ∈ A ∪ B, g a ≤ ∑ a ∈ A, g a + ∑ a ∈ B, g a := by
  have h := sum_union_inter (s₁ := A) (s₂ := B) (f := g)
  have hnonneg : 0 ≤ ∑ a ∈ A ∩ B, g a := sum_nonneg fun a _ ↦ hg a
  linarith

private lemma sum_biUnion_le_sum_of_nonneg {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (f : ι → Finset α) {g : α → ℝ} (hg : ∀ a, 0 ≤ g a) :
    ∑ a ∈ s.biUnion f, g a ≤ ∑ i ∈ s, ∑ a ∈ f i, g a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    calc ∑ a ∈ f i ∪ s.biUnion f, g a
        ≤ ∑ a ∈ f i, g a + ∑ a ∈ s.biUnion f, g a := sum_union_le_of_nonneg hg
      _ ≤ ∑ a ∈ f i, g a + ∑ j ∈ s, ∑ a ∈ f j, g a := add_le_add le_rfl ih

private lemma badA_krivelevich_bound {r t ℓ : ℕ} (hr : 2 ≤ r) (ht1 : 1 ≤ t) (hℓ2 : 2 ≤ ℓ)
    (hℓr1 : ℓ ≤ r + 1) (Kmax : ℝ)
    (hKmax_le : (((ℓ * (r - 1)).choose r).choose ℓ : ℝ) ≤ Kmax)
    (hK0 : 0 ≤ Kmax)
    (h3 : (Kmax + 1) * 40 * (r : ℝ) * ((r : ℝ) + 1) * Real.exp 1 * (t : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      Real.exp (-(40 * (r : ℝ) * ((r : ℝ) + 1))))
    (S : Finset (Fin t)) (CycS : Finset (Finset (Finset (Fin t))))
    (hCycS_sub : CycS ⊆ ((univ : Finset (Fin t)).powersetCard r).powersetCard ℓ)
    (hCycS_nat : #CycS ≤
      (((ℓ * (r - 1)).choose r).choose ℓ) * #(sEdges r S) * t ^ (ℓ * (r - 1) - r))
    (hCycS_zero : #(sEdges r S) = 0 → #CycS = 0)
    (p μ : ℝ)
    (hp_eq : p = (t : ℝ) ^ ((1 : ℝ) - (r : ℝ) + 1 / (2 * (r : ℝ))))
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hμ_eq : μ = (#(sEdges r S) : ℝ) * p) :
    let F : Finset (Finset (Fin t)) := (univ : Finset (Fin t)).powersetCard r
    let kℓ := ⌊μ / (20 * (r : ℝ) * (ℓ : ℝ))⌋₊ + 1
    ∑ A ∈ @Finset.filter (Finset (Finset (Fin t)))
      (fun A ↦ ∃ D ⊆ CycS, #D = kℓ ∧
        (D : Set (Finset (Finset (Fin t)))).Pairwise Disjoint ∧ ∀ C ∈ D, C ⊆ A)
      (Classical.decPred _) F.powerset,
      Finset.bernoulliWeight p F A ≤ Real.exp (- μ / 12) := by
  classical
  intro F kℓ
  dsimp only [F]
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have htR_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hℓR_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hℓR_le : (ℓ : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast hℓr1
  have hM_nonneg : (0 : ℝ) ≤ (#(sEdges r S) : ℝ) := Nat.cast_nonneg _
  have hμ_nonneg : 0 ≤ μ := by rw [hμ_eq]; exact mul_nonneg hM_nonneg hp₀
  have hk_pos : 1 ≤ kℓ := Nat.succ_pos _
  have hk_ge : μ / (20 * (r : ℝ) * (ℓ : ℝ)) ≤ (kℓ : ℝ) := by
    dsimp only [kℓ]; rw [Nat.cast_add, Nat.cast_one]; exact (Nat.lt_floor_add_one _).le
  have h1_bound := sum_bernoulliWeight_exists_disjoint_le hp₀ hp₁ hk_pos hCycS_sub
  have hCycS_card : (#CycS : ℝ) ≤
      Kmax * (#(sEdges r S) : ℝ) * (t : ℝ) ^ ((ℓ * (r - 1) - r : ℕ) : ℝ) := by
    have hcast : (#CycS : ℝ) ≤
        (((ℓ * (r - 1)).choose r).choose ℓ : ℝ) * (#(sEdges r S) : ℝ) *
          ((t : ℝ) ^ (ℓ * (r - 1) - r)) := by exact_mod_cast hCycS_nat
    rw [Real.rpow_natCast]
    exact hcast.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hKmax_le hM_nonneg) (by positivity))
  have hexp_pt : (t : ℝ) ^ ((ℓ * (r - 1) - r : ℕ) : ℝ) * p ^ ℓ ≤ p * (t : ℝ) ^ (- (1 / 2 : ℝ)) := by
    have hrm_le : r ≤ ℓ * (r - 1) := le_mul_sub_one_of_two_le hr hℓ2
    have hcast_exp : ((ℓ * (r - 1) - r : ℕ) : ℝ) = (ℓ : ℝ) * ((r : ℝ) - 1) - (r : ℝ) := by
      rw [Nat.cast_sub hrm_le, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    have hp_pow : p ^ ℓ = (t : ℝ) ^ ((ℓ : ℝ) * ((1 : ℝ) - (r : ℝ) + 1 / (2 * (r : ℝ)))) := by
      rw [hp_eq, ← Real.rpow_natCast, ← Real.rpow_mul htR_pos.le, mul_comm]
    rw [hp_pow, hp_eq, ← Real.rpow_add htR_pos, hcast_exp, ← Real.rpow_add htR_pos]
    refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ht1) ?_
    have hdiv_le : ((ℓ : ℝ) - 1) / (2 * (r : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hident : ((ℓ : ℝ) * ((r : ℝ) - 1) - (r : ℝ)) +
        (ℓ : ℝ) * ((1 : ℝ) - (r : ℝ) + 1 / (2 * (r : ℝ))) =
        ((1 : ℝ) - (r : ℝ) + 1 / (2 * (r : ℝ))) + (((ℓ : ℝ) - 1) / (2 * (r : ℝ)) - 1) := by
      field_simp [hr_pos.ne']; ring
    linarith
  have hbase_bound : (#CycS : ℝ) * p ^ ℓ * Real.exp 1 / (kℓ : ℝ) ≤
      Real.exp (- (40 * (r : ℝ) * ((r : ℝ) + 1))) := by
    by_cases hM0 : #(sEdges r S) = 0
    · rw [hCycS_zero hM0]; simp [Real.exp_nonneg]
    · have hM_pos : (0 : ℝ) < (#(sEdges r S) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
      have hp_pos : 0 < p := by rw [hp_eq]; exact Real.rpow_pos_of_pos htR_pos _
      have hμ_pos : 0 < μ := by rw [hμ_eq]; exact mul_pos hM_pos hp_pos
      have hden_pos : 0 < μ / (20 * (r : ℝ) * (ℓ : ℝ)) := by positivity
      have hnum_le : (#CycS : ℝ) * p ^ ℓ * Real.exp 1 ≤
          Kmax * (#(sEdges r S) : ℝ) * ((t : ℝ) ^ ((ℓ * (r - 1) - r : ℕ) : ℝ) * p ^ ℓ) *
            Real.exp 1 := by
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCycS_card (pow_nonneg hp₀ ℓ)) (Real.exp_nonneg 1)
        linarith
      calc (#CycS : ℝ) * p ^ ℓ * Real.exp 1 / (kℓ : ℝ)
          ≤ (Kmax * (#(sEdges r S) : ℝ) * ((t : ℝ) ^ ((ℓ * (r - 1) - r : ℕ) : ℝ) * p ^ ℓ) *
              Real.exp 1) / (kℓ : ℝ) :=
              div_le_div_of_nonneg_right hnum_le (by positivity)
        _ ≤ (Kmax * (#(sEdges r S) : ℝ) * ((t : ℝ) ^ ((ℓ * (r - 1) - r : ℕ) : ℝ) * p ^ ℓ) *
              Real.exp 1) / (μ / (20 * (r : ℝ) * (ℓ : ℝ))) :=
              div_le_div_of_nonneg_left (by positivity) hden_pos hk_ge
        _ ≤ (Kmax * (#(sEdges r S) : ℝ) * (p * (t : ℝ) ^ (- (1 / 2 : ℝ))) * Real.exp 1) /
              (μ / (20 * (r : ℝ) * (ℓ : ℝ))) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp_pt (mul_nonneg hK0 hM_pos.le))
                (Real.exp_nonneg 1)) hden_pos.le
        _ = Kmax * 20 * (r : ℝ) * (ℓ : ℝ) * Real.exp 1 * (t : ℝ) ^ (- (1 / 2 : ℝ)) := by
              rw [hμ_eq]; field_simp [hM_pos.ne', hp_pos.ne', hr_pos.ne', hℓR_pos.ne']
        _ ≤ (Kmax + 1) * 40 * (r : ℝ) * ((r : ℝ) + 1) * Real.exp 1 *
              (t : ℝ) ^ (- (1 / 2 : ℝ)) := by
              have hKr : 0 ≤ Kmax * (r : ℝ) := mul_nonneg hK0 hr_pos.le
              have hfac_le : Kmax * 20 * (r : ℝ) * (ℓ : ℝ) ≤
                  (Kmax + 1) * 40 * (r : ℝ) * ((r : ℝ) + 1) := by nlinarith
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hfac_le (Real.exp_nonneg 1))
                (Real.rpow_nonneg htR_pos.le _)
        _ ≤ Real.exp (- (40 * (r : ℝ) * ((r : ℝ) + 1))) := h3
  have hk_ge' : μ / (20 * (r : ℝ) * ((r : ℝ) + 1)) ≤ (kℓ : ℝ) := by
    refine (div_le_div_of_nonneg_left hμ_nonneg (by positivity) ?_).trans hk_ge
    nlinarith
  have hprod : 2 * μ ≤ 40 * (r : ℝ) * ((r : ℝ) + 1) * (kℓ : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hk_ge'
      (by positivity : (0 : ℝ) ≤ 40 * (r : ℝ) * ((r : ℝ) + 1))
    have hsimp : 40 * (r : ℝ) * ((r : ℝ) + 1) * (μ / (20 * (r : ℝ) * ((r : ℝ) + 1))) = 2 * μ := by
      field_simp [hr_pos.ne', (by positivity : (0 : ℝ) < (r : ℝ) + 1).ne']; ring
    linarith
  convert h1_bound.trans ?_
  calc ((#CycS : ℝ) * p ^ ℓ * Real.exp 1 / (kℓ : ℝ)) ^ kℓ
      ≤ (Real.exp (- (40 * (r : ℝ) * ((r : ℝ) + 1)))) ^ kℓ :=
        pow_le_pow_left₀ (by positivity) hbase_bound kℓ
    _ = Real.exp (- (40 * (r : ℝ) * ((r : ℝ) + 1)) * (kℓ : ℝ)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (- μ / 12) := Real.exp_le_exp.mpr (by linarith)

private lemma badA_bernoulliWeight_le {r t : ℕ} (hr : 2 ≤ r) (_htr : r + 2 ≤ t)
    (δ γ c_fac Kmax : ℝ)
    (hγ_eq : γ = (1 : ℝ) - (r : ℝ) + 1 / (2 * (r : ℝ)) + (1 - δ) * ((r : ℝ) - 1))
    (hc_fac_eq : c_fac = (1 : ℝ) / ((2 : ℝ) ^ (r - 1) * ((r - 1).factorial : ℝ)))
    (hKmax_eq : Kmax = ∑ ℓ ∈ Icc 2 (r + 1), (((ℓ * (r - 1)).choose r).choose ℓ : ℝ))
    (h1 : 2 * (r : ℝ) ≤ (t : ℝ) ^ (1 - δ))
    (_h2 : 80 * (r : ℝ) * ((r : ℝ) + 1) ≤ c_fac * (t : ℝ) ^ γ)
    (h3 : (Kmax + 1) * 40 * (r : ℝ) * ((r : ℝ) + 1) * Real.exp 1 * (t : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      Real.exp (-(40 * (r : ℝ) * ((r : ℝ) + 1))))
    {S : Finset (Fin t)} (hS_lo : (t : ℝ) ^ (1 - δ) ≤ (#S : ℝ)) (hS_lt : #S < t) :
    let p : ℝ := (t : ℝ) ^ ((1 : ℝ) - (r : ℝ) + 1 / (2 * (r : ℝ)))
    let F : Finset (Finset (Fin t)) := (univ : Finset (Fin t)).powersetCard r
    ∑ A ∈ F.powerset.filter (fun A ↦
        (#((A \ delCycleEdges r t A) ∩ sEdges r S) : ℝ) <
          ((1 : ℝ) / 10) * ((#S).choose (r - 1) : ℝ) * ((t - #S : ℕ) : ℝ) * p),
      Finset.bernoulliWeight p F A ≤
        ((r : ℝ) + 2) * Real.exp (- (c_fac / 12 * (t : ℝ) ^ γ) * ((t - #S : ℕ) : ℝ)) := by
  classical
  intro p F
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have ht_pos : 0 < t := by omega
  have htR_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
  have hp₀ : 0 ≤ p := Real.rpow_nonneg htR_pos.le _
  have hp₁ : p ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ t))
    have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hdiv : 1 / (2 * (r : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hc_fac_pos : 0 < c_fac := by
    rw [hc_fac_eq]
    have : (0 : ℝ) < ((r - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  set M := sEdges r S
  have hMF : M ⊆ F := filter_subset _ _
  have hM_card : (#M : ℝ) = ((#S).choose (r - 1) : ℝ) * ((t - #S : ℕ) : ℝ) := by
    rw [card_sEdges (by omega) S, Nat.cast_mul]
  set μ : ℝ := (#M : ℝ) * p
  have h2r_le_S : 2 * (r - 1) ≤ #S := by
    have h2rR : (2 * (r : ℝ)) ≤ (#S : ℝ) := h1.trans hS_lo
    have hsub : ((2 * (r - 1) : ℕ) : ℝ) ≤ 2 * (r : ℝ) := by
      have : 2 * (r - 1) ≤ 2 * r := by omega
      exact_mod_cast this
    exact_mod_cast hsub.trans h2rR
  have hchoose_lo : c_fac * (t : ℝ) ^ ((1 - δ) * ((r : ℝ) - 1)) ≤ ((#S).choose (r - 1) : ℝ) := by
    have hch := r_sub_one_choose_ge_pow_div_fac hr h2r_le_S
    have hS_pow : ((t : ℝ) ^ (1 - δ)) ^ (r - 1) ≤ (#S : ℝ) ^ (r - 1) :=
      pow_le_pow_left₀ (by positivity) hS_lo (r - 1)
    have hrpow_eq : ((t : ℝ) ^ (1 - δ)) ^ (r - 1) = (t : ℝ) ^ ((1 - δ) * ((r : ℝ) - 1)) := by
      rw [← Real.rpow_natCast ((t : ℝ) ^ (1 - δ)) (r - 1),
        ← Real.rpow_mul htR_pos.le, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    have hlhs : c_fac * ((t : ℝ) ^ (1 - δ)) ^ (r - 1) ≤
        ((#S : ℝ) / 2) ^ (r - 1) / ((r - 1).factorial : ℝ) := by
      rw [hc_fac_eq, div_pow, div_div]
      have hden : (0 : ℝ) < (2 : ℝ) ^ (r - 1) * ((r - 1).factorial : ℝ) := by
        have : (0 : ℝ) < ((r - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        positivity
      rw [one_div_mul_eq_div, div_le_div_iff_of_pos_right hden]
      exact hS_pow
    rw [hrpow_eq] at hlhs
    exact hlhs.trans hch
  have hd_pos : 1 ≤ t - #S := by omega
  have hdR_pos : (1 : ℝ) ≤ ((t - #S : ℕ) : ℝ) := by exact_mod_cast hd_pos
  have hμ_lo_d : c_fac * (t : ℝ) ^ γ * ((t - #S : ℕ) : ℝ) ≤ μ := by
    dsimp only [μ]
    rw [hM_card]
    have htp : (t : ℝ) ^ ((1 - δ) * ((r : ℝ) - 1)) * p = (t : ℝ) ^ γ := by
      rw [hγ_eq]
      dsimp only [p]
      rw [← Real.rpow_add htR_pos]
      congr 1; ring
    calc c_fac * (t : ℝ) ^ γ * ((t - #S : ℕ) : ℝ)
        = (c_fac * (t : ℝ) ^ ((1 - δ) * ((r : ℝ) - 1))) * ((t - #S : ℕ) : ℝ) * p := by
            rw [← htp]; ring
      _ ≤ ((#S).choose (r - 1) : ℝ) * ((t - #S : ℕ) : ℝ) * p :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hchoose_lo (by positivity)) hp₀
  let Bad := F.powerset.filter fun A ↦
    (#((A \ delCycleEdges r t A) ∩ M) : ℝ) <
      ((1 : ℝ) / 10) * ((#S).choose (r - 1) : ℝ) * ((t - #S : ℕ) : ℝ) * p
  let E₀ : Finset (Finset (Finset (Fin t))) := F.powerset.filter fun A ↦ (#(A ∩ M) : ℝ) ≤ μ / 2
  let CycS (ℓ : ℕ) : Finset (Finset (Finset (Fin t))) :=
    (bergeCycleSets r t ℓ).filter fun C ↦ ¬ Disjoint C M
  let kℓ (ℓ : ℕ) : ℕ := ⌊μ / (20 * (r : ℝ) * (ℓ : ℝ))⌋₊ + 1
  let Eℓ (ℓ : ℕ) : Finset (Finset (Finset (Fin t))) :=
    F.powerset.filter fun A ↦
      ∃ D ⊆ CycS ℓ, #D = kℓ ℓ ∧
        (D : Set (Finset (Finset (Fin t)))).Pairwise Disjoint ∧ ∀ C ∈ D, C ⊆ A
  have hBad_sub : Bad ⊆ E₀ ∪ (Icc 2 (r + 1)).biUnion Eℓ := by
    intro A hA
    obtain ⟨hAF, hAlt⟩ := mem_filter.mp hA
    by_contra hnot
    rw [mem_union, not_or, mem_biUnion] at hnot
    obtain ⟨hnotE₀, hnotEℓ⟩ := hnot
    push Not at hnotEℓ
    have hX_gt : μ / 2 < (#(A ∩ M) : ℝ) := by
      by_contra! hle
      exact hnotE₀ (mem_filter.mpr ⟨hAF, hle⟩)
    let maxDisjS (ℓ : ℕ) := (maxDisjCycles r t A ℓ).filter fun C ↦ ¬ Disjoint C M
    have hdel_sub : delCycleEdges r t A ∩ M ⊆
        (Icc 2 (r + 1)).biUnion fun ℓ ↦ (maxDisjS ℓ).biUnion id := by
      intro e he
      obtain ⟨hedel, heM⟩ := mem_inter.mp he
      obtain ⟨ℓ, hℓI, he_bi⟩ := mem_biUnion.mp hedel
      obtain ⟨C, hC_md, heC⟩ := mem_biUnion.mp he_bi
      exact mem_biUnion.mpr ⟨ℓ, hℓI, mem_biUnion.mpr
        ⟨C, mem_filter.mpr ⟨hC_md, not_disjoint_iff.mpr ⟨e, heC, heM⟩⟩, heC⟩⟩
    have hmaxDisjS_lt : ∀ ℓ ∈ Icc 2 (r + 1),
        (#(maxDisjS ℓ) : ℝ) ≤ μ / (20 * (r : ℝ) * (ℓ : ℝ)) := by
      intro ℓ hℓI
      have hlt_k : #(maxDisjS ℓ) < kℓ ℓ := by
        by_contra! hge_k
        obtain ⟨D, hDsub, hDk⟩ := exists_subset_card_eq hge_k
        have hmd_spec := maxDisjCycles_spec A ℓ (r := r) (t := t)
        have hDCycS : D ⊆ CycS ℓ := fun C hC ↦ by
          obtain ⟨hCmd, hCnd⟩ := mem_filter.mp (hDsub hC)
          exact mem_filter.mpr ⟨(mem_filter.mp (hmd_spec.1 hCmd)).1, hCnd⟩
        have hDdisj : (D : Set (Finset (Finset (Fin t)))).Pairwise Disjoint :=
          hmd_spec.2.1.mono fun C hC ↦ (mem_filter.mp (hDsub hC)).1
        have hDA : ∀ C ∈ D, C ⊆ A := fun C hC ↦
          (mem_filter.mp (hmd_spec.1 (mem_filter.mp (hDsub hC)).1)).2
        exact hnotEℓ ℓ hℓI (mem_filter.mpr ⟨hAF, D, hDCycS, hDk, hDdisj, hDA⟩)
      have hle_floor : #(maxDisjS ℓ) ≤ ⌊μ / (20 * (r : ℝ) * (ℓ : ℝ))⌋₊ := by
        dsimp only [kℓ] at hlt_k; omega
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by
        have := (mem_Icc.mp hℓI).1; exact_mod_cast (by omega : 0 < ℓ)
      exact (Nat.cast_le.mpr hle_floor).trans (Nat.floor_le (by positivity))
    have hdel_card_le : (#(delCycleEdges r t A ∩ M) : ℝ) ≤ μ / 20 := by
      have hnat : #(delCycleEdges r t A ∩ M) ≤ ∑ ℓ ∈ Icc 2 (r + 1), ℓ * #(maxDisjS ℓ) := by
        refine (card_le_card hdel_sub).trans (card_biUnion_le.trans (sum_le_sum fun ℓ _ ↦ ?_))
        refine card_biUnion_le.trans ?_
        have hC_eq : ∀ C ∈ maxDisjS ℓ, #(id C) = ℓ := fun C hC ↦ by
          have hCmd := (mem_filter.mp hC).1
          have hCb := (mem_filter.mp ((maxDisjCycles_spec A ℓ (r := r) (t := t)).1 hCmd)).1
          exact (mem_powersetCard.mp (bergeCycleSets_subset_powersetCard hCb)).2
        rw [sum_congr rfl hC_eq, sum_const, smul_eq_mul, mul_comm]
      calc (#(delCycleEdges r t A ∩ M) : ℝ)
          ≤ ∑ ℓ ∈ Icc 2 (r + 1), (ℓ : ℝ) * (#(maxDisjS ℓ) : ℝ) := by exact_mod_cast hnat
        _ ≤ ∑ ℓ ∈ Icc 2 (r + 1), (ℓ : ℝ) * (μ / (20 * (r : ℝ) * (ℓ : ℝ))) :=
            sum_le_sum fun ℓ hℓI ↦
              mul_le_mul_of_nonneg_left (hmaxDisjS_lt ℓ hℓI) (Nat.cast_nonneg ℓ)
        _ = ∑ _ℓ ∈ Icc 2 (r + 1), (μ / (20 * (r : ℝ))) := sum_congr rfl fun ℓ hℓI ↦ by
            have hℓ0 : (ℓ : ℝ) ≠ 0 := by
              have := (mem_Icc.mp hℓI).1; exact_mod_cast (by omega : ℓ ≠ 0)
            field_simp [hℓ0, hr_pos.ne']
        _ = (r : ℝ) * (μ / (20 * (r : ℝ))) := by
            rw [sum_const, Nat.card_Icc, show r + 1 + 1 - 2 = r by omega, nsmul_eq_mul]
        _ = μ / 20 := by field_simp [hr_pos.ne']
    have hremain : (#(A ∩ M) : ℝ) - (#(delCycleEdges r t A ∩ M) : ℝ) ≤
        (#((A \ delCycleEdges r t A) ∩ M) : ℝ) := by
      have hsub_union : A ∩ M ⊆ ((A \ delCycleEdges r t A) ∩ M) ∪ (delCycleEdges r t A ∩ M) := by
        intro e he
        obtain ⟨heA, heM⟩ := mem_inter.mp he
        by_cases heD : e ∈ delCycleEdges r t A
        · exact mem_union_right _ (mem_inter.mpr ⟨heD, heM⟩)
        · exact mem_union_left _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨heA, heD⟩, heM⟩)
      have hcast : (#(A ∩ M) : ℝ) ≤
          (#((A \ delCycleEdges r t A) ∩ M) : ℝ) + (#(delCycleEdges r t A ∩ M) : ℝ) := by
        exact_mod_cast (card_le_card hsub_union).trans (card_union_le _ _)
      linarith
    have hgoal : ((1 : ℝ) / 10) * ((#S).choose (r - 1) : ℝ) * ((t - #S : ℕ) : ℝ) * p ≤
        (#((A \ delCycleEdges r t A) ∩ M) : ℝ) := by
      have h10 : ((1 : ℝ) / 10) * ((#S).choose (r - 1) : ℝ) * ((t - #S : ℕ) : ℝ) * p = μ / 10 := by
        dsimp only [μ]; rw [hM_card]; ring
      linarith
    exact hAlt.not_ge hgoal
  have hw_E₀ : ∑ A ∈ E₀, Finset.bernoulliWeight p F A ≤ Real.exp (- μ / 12) :=
    sum_bernoulliWeight_card_inter_le_half_le_exp hp₀ hp₁ hMF
  have hK0 : 0 ≤ Kmax := by rw [hKmax_eq]; exact sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hw_Eℓ : ∀ ℓ ∈ Icc 2 (r + 1),
      ∑ A ∈ Eℓ ℓ, Finset.bernoulliWeight p F A ≤ Real.exp (- μ / 12) := by
    intro ℓ hℓI
    obtain ⟨hℓ2, hℓr1⟩ := mem_Icc.mp hℓI
    have hK_le : (((ℓ * (r - 1)).choose r).choose ℓ : ℝ) ≤ Kmax := by
      rw [hKmax_eq]
      exact single_le_sum (f := fun j : ℕ ↦ (((j * (r - 1)).choose r).choose j : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) hℓI
    convert badA_krivelevich_bound hr (by omega : 1 ≤ t) hℓ2 hℓr1 Kmax hK_le hK0 h3 S
      ((bergeCycleSets r t ℓ).filter fun C ↦ ¬ Disjoint C (sEdges r S))
      ((filter_subset _ _).trans bergeCycleSets_subset_powersetCard)
      (card_bergeCycleSets_inter_sEdges_le hr hℓ2 S)
      (fun hM0 ↦ by
        have hle := card_bergeCycleSets_inter_sEdges_le hr hℓ2 S
        rw [hM0, mul_zero, zero_mul, Nat.le_zero] at hle
        exact hle)
      p μ rfl hp₀ hp₁ rfl
  have hnonneg_w : ∀ A, 0 ≤ Finset.bernoulliWeight p F A :=
    fun A ↦ Finset.bernoulliWeight_nonneg hp₀ hp₁ F A
  calc ∑ A ∈ Bad, Finset.bernoulliWeight p F A
      ≤ ∑ A ∈ E₀ ∪ (Icc 2 (r + 1)).biUnion Eℓ, Finset.bernoulliWeight p F A :=
        sum_le_sum_of_subset_of_nonneg hBad_sub fun A _ _ ↦ hnonneg_w A
    _ ≤ ∑ A ∈ E₀, Finset.bernoulliWeight p F A +
          ∑ A ∈ (Icc 2 (r + 1)).biUnion Eℓ, Finset.bernoulliWeight p F A :=
        sum_union_le_of_nonneg hnonneg_w
    _ ≤ Real.exp (- μ / 12) + ∑ ℓ ∈ Icc 2 (r + 1), ∑ A ∈ Eℓ ℓ, Finset.bernoulliWeight p F A :=
        add_le_add hw_E₀ (sum_biUnion_le_sum_of_nonneg _ _ hnonneg_w)
    _ ≤ Real.exp (- μ / 12) + ∑ _ℓ ∈ Icc 2 (r + 1), Real.exp (- μ / 12) :=
        add_le_add le_rfl (sum_le_sum hw_Eℓ)
    _ = ((r : ℝ) + 1) * Real.exp (- μ / 12) := by
        rw [sum_const, Nat.card_Icc, show r + 1 + 1 - 2 = r by omega, nsmul_eq_mul]; ring
    _ ≤ ((r : ℝ) + 2) * Real.exp (- (c_fac / 12 * (t : ℝ) ^ γ) * ((t - #S : ℕ) : ℝ)) :=
        mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by linarith))
          (Real.exp_nonneg _) (by positivity)

/-- **Random high-girth uniform hypergraph alteration**: for every uniformity `2 ≤ r`, setting
`δ = 1 / (5 * r ^ 2)`, for all sufficiently large `t` (`∀ᶠ t in Filter.atTop`), there exists an
`r`-uniform hypergraph `Fstar : UniformHypergraph r (Fin t)` of extended Berge girth at least
`r + 2` (and hence with no `2`-cycles and no loose `ℓ`-cycles for `2 ≤ ℓ ≤ r + 1`) such that for
every vertex subset `S ⊆ Fin t` with `(t : ℝ) ^ (1 - δ) ≤ #S` and `#S < t`, the number of
hyperedges `e ∈ Fstar.edges` with `#(e ∩ S) = r - 1` (equivalently `#(e \ S) = 1`) is at least
`(1 / 10) * (#S).choose (r - 1) * (t - #S) * t ^ (1 - r + 1 / (2 * r))`. -/
theorem eventually_exists_egirth_ge_and_sEdge_card_ge {r : ℕ} (hr : 2 ≤ r) :
    let δ : ℝ := 1 / (5 * (r : ℝ) ^ 2)
    ∀ᶠ t : ℕ in Filter.atTop,
      ∃ Fstar : UniformHypergraph r (Fin t),
        ((r + 2 : ℕ) : ℕ∞) ≤ Fstar.toHypergraph.egirth ∧
        (∀ ℓ, 2 ≤ ℓ → ℓ ≤ r + 1 → ¬ HasLooseCycle Fstar ℓ) ∧
        ∀ S : Finset (Fin t),
          (t : ℝ) ^ (1 - δ) ≤ (#S : ℝ) → #S < t →
            ((1 : ℝ) / 10) * ((#S).choose (r - 1) : ℝ) * ((t - #S : ℕ) : ℝ) *
                (t : ℝ) ^ ((1 : ℝ) - (r : ℝ) + 1 / (2 * (r : ℝ))) ≤
              (#(Fstar.edges.filter fun e ↦ #(e ∩ S) = r - 1) : ℝ) ∧
            #(Fstar.edges.filter fun e ↦ #(e \ S) = 1) =
              #(Fstar.edges.filter fun e ↦ #(e ∩ S) = r - 1) := by
  classical
  intro δ
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hδ_lt_one : 0 < 1 - δ := by
    have hr2 : (4 : ℝ) ≤ (r : ℝ) ^ 2 := by
      have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      nlinarith
    dsimp [δ]
    rw [sub_pos, div_lt_one (by positivity)]
    linarith
  set γ : ℝ := (1 : ℝ) - (r : ℝ) + 1 / (2 * (r : ℝ)) + (1 - δ) * ((r : ℝ) - 1)
  have hγ_pos : 0 < γ := by
    dsimp only [γ, δ]
    have hcalc : (1 : ℝ) - (r : ℝ) + 1 / (2 * (r : ℝ)) +
        (1 - 1 / (5 * (r : ℝ) ^ 2)) * ((r : ℝ) - 1) =
        (3 * (r : ℝ) + 2) / (10 * (r : ℝ) ^ 2) := by
      field_simp [hr_pos.ne']; ring
    rw [hcalc]
    positivity
  set c_fac : ℝ := (1 : ℝ) / ((2 : ℝ) ^ (r - 1) * ((r - 1).factorial : ℝ))
  have hc_fac_pos : 0 < c_fac := by
    dsimp [c_fac]
    have : (0 : ℝ) < ((r - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  set Kmax : ℝ := ∑ ℓ ∈ Icc 2 (r + 1), (((ℓ * (r - 1)).choose r).choose ℓ : ℝ)
  have h_ev1 : ∀ᶠ t : ℕ in Filter.atTop, (2 * (r : ℝ)) ≤ (t : ℝ) ^ (1 - δ) :=
    ((tendsto_rpow_atTop hδ_lt_one).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have h_ev2 : ∀ᶠ t : ℕ in Filter.atTop, 80 * (r : ℝ) * ((r : ℝ) + 1) ≤ c_fac * (t : ℝ) ^ γ :=
    (((tendsto_rpow_atTop hγ_pos).const_mul_atTop hc_fac_pos).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have h_ev3 : ∀ᶠ t : ℕ in Filter.atTop,
      (Kmax + 1) * 40 * (r : ℝ) * ((r : ℝ) + 1) * Real.exp 1 * (t : ℝ) ^ (- (1 / 2 : ℝ)) ≤
        Real.exp (- (40 * (r : ℝ) * ((r : ℝ) + 1))) := by
    have htend0 : Filter.Tendsto
        (fun t : ℕ ↦ (Kmax + 1) * 40 * (r : ℝ) * ((r : ℝ) + 1) * Real.exp 1 *
          (t : ℝ) ^ (- (1 / 2 : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).const_mul
          ((Kmax + 1) * 40 * (r : ℝ) * ((r : ℝ) + 1) * Real.exp 1))
    exact htend0.eventually (ge_mem_nhds (Real.exp_pos _))
  have h_ev4 : ∀ᶠ t : ℕ in Filter.atTop,
      ((r : ℝ) + 2) * (t : ℝ) ^ 2 * Real.exp (- (c_fac / 12 * (t : ℝ) ^ γ)) < 1 := by
    have htend_y : Filter.Tendsto (fun t : ℕ ↦ (t : ℝ) ^ γ) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hγ_pos).comp tendsto_natCast_atTop_atTop
    have htend_prod : Filter.Tendsto
        (fun y : ℝ ↦ ((r : ℝ) + 2) * (y ^ (2 / γ) * Real.exp (- (c_fac / 12) * y)))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 / γ) (c_fac / 12)
        (by positivity)).const_mul ((r : ℝ) + 2)
    have hcomp := (htend_prod.comp htend_y).eventually (gt_mem_nhds zero_lt_one)
    filter_upwards [Filter.eventually_ge_atTop 1, hcomp] with t _ hlt
    have hy_pow : ((t : ℝ) ^ γ) ^ (2 / γ) = (t : ℝ) ^ 2 := by
      rw [← Real.rpow_mul (Nat.cast_nonneg t), mul_div_cancel₀ _ hγ_pos.ne', Real.rpow_two]
    dsimp only [Function.comp_def] at hlt
    rwa [hy_pow, show - (c_fac / 12) * (t : ℝ) ^ γ = - (c_fac / 12 * (t : ℝ) ^ γ) by ring,
      ← mul_assoc] at hlt
  filter_upwards [Filter.eventually_ge_atTop (r + 2), h_ev1, h_ev2, h_ev3, h_ev4]
    with t htr h1 h2 h3 h4
  have htR_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  set p : ℝ := (t : ℝ) ^ ((1 : ℝ) - (r : ℝ) + 1 / (2 * (r : ℝ)))
  have hp₀ : 0 ≤ p := Real.rpow_nonneg htR_pos.le _
  have hp₁ : p ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ t))
    have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hdiv : 1 / (2 * (r : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  set F : Finset (Finset (Fin t)) := (univ : Finset (Fin t)).powersetCard r
  let ValidS : Finset (Finset (Fin t)) :=
    (univ : Finset (Fin t)).powerset.filter fun S ↦ (t : ℝ) ^ (1 - δ) ≤ (#S : ℝ) ∧ #S < t
  let BadA (S : Finset (Fin t)) : Finset (Finset (Finset (Fin t))) :=
    F.powerset.filter fun A ↦
      (#((A \ delCycleEdges r t A) ∩ sEdges r S) : ℝ) <
        ((1 : ℝ) / 10) * ((#S).choose (r - 1) : ℝ) * ((t - #S : ℕ) : ℝ) * p
  let φ : Finset (Finset (Fin t)) → ℝ := fun A ↦
    ∑ S ∈ ValidS, if A ∈ BadA S then (1 : ℝ) else 0
  have hsum_φ_lt_one : ∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * φ A < 1 := by
    have hswap : ∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * φ A =
        ∑ S ∈ ValidS, ∑ A ∈ BadA S, Finset.bernoulliWeight p F A := by
      simp_rw [φ, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun S _ ↦ ?_
      have hrew : ∀ A ∈ F.powerset,
          Finset.bernoulliWeight p F A * (if A ∈ BadA S then (1 : ℝ) else 0) =
          if A ∈ BadA S then Finset.bernoulliWeight p F A else 0 :=
        fun _ _ ↦ by split_ifs <;> simp
      rw [sum_congr rfl hrew, ← sum_filter, filter_mem_eq_inter,
        inter_eq_right.mpr (filter_subset _ _)]
    set B : ℝ := c_fac / 12 * (t : ℝ) ^ γ
    have hx_lt_one : (t : ℝ) * Real.exp (- B) ≤ 1 := by
      have hge1 : 1 ≤ ((r : ℝ) + 2) * (t : ℝ) := by
        have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
        have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        nlinarith
      have hprod : ((r : ℝ) + 2) * (t : ℝ) * ((t : ℝ) * Real.exp (- B)) < 1 := by
        simpa [B, pow_two, mul_assoc] using h4
      nlinarith [Real.exp_pos (- B)]
    have hValidS_sub : ValidS ⊆ (range t).biUnion
        (fun s ↦ (univ : Finset (Fin t)).powersetCard s) := fun S hS ↦ by
      obtain ⟨_, _, hSlt⟩ := mem_filter.mp hS
      exact mem_biUnion.mpr ⟨#S, mem_range.mpr hSlt, mem_powersetCard.mpr ⟨subset_univ S, rfl⟩⟩
    calc ∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * φ A
        = ∑ S ∈ ValidS, ∑ A ∈ BadA S, Finset.bernoulliWeight p F A := hswap
      _ ≤ ∑ S ∈ ValidS, ((r : ℝ) + 2) * Real.exp (- B * ((t - #S : ℕ) : ℝ)) := by
          refine sum_le_sum fun S hS ↦ ?_
          obtain ⟨_, hS_lo, hS_lt⟩ := mem_filter.mp hS
          exact badA_bernoulliWeight_le hr htr δ γ c_fac Kmax rfl rfl rfl h1 h2 h3 hS_lo hS_lt
      _ ≤ ∑ S ∈ (range t).biUnion (fun s ↦ (univ : Finset (Fin t)).powersetCard s),
            ((r : ℝ) + 2) * Real.exp (- B * ((t - #S : ℕ) : ℝ)) :=
          sum_le_sum_of_subset_of_nonneg hValidS_sub fun _ _ _ ↦ by positivity
      _ ≤ ∑ s ∈ range t, ∑ S ∈ (univ : Finset (Fin t)).powersetCard s,
            ((r : ℝ) + 2) * Real.exp (- B * ((t - #S : ℕ) : ℝ)) :=
          sum_biUnion_le_sum_of_nonneg _ _ fun _ ↦ by positivity
      _ ≤ ∑ _s ∈ range t, ((r : ℝ) + 2) * ((t : ℝ) * Real.exp (- B)) := by
          refine sum_le_sum fun s hs ↦ ?_
          have hslt : s < t := mem_range.mp hs
          set d : ℕ := t - s
          have hd1 : 1 ≤ d := by omega
          have hcongr_s : ∀ S ∈ (univ : Finset (Fin t)).powersetCard s,
              ((r : ℝ) + 2) * Real.exp (- B * ((t - #S : ℕ) : ℝ)) =
              ((r : ℝ) + 2) * (Real.exp (- B)) ^ d := fun S hS ↦ by
            rw [(mem_powersetCard.mp hS).2, ← Real.exp_nat_mul]; congr 2; ring
          rw [sum_congr rfl hcongr_s, sum_const, card_powersetCard, card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          have hchoose_d : (t.choose s : ℝ) ≤ (t : ℝ) ^ d := by
            have hsymm : t.choose s = t.choose d := (Nat.choose_symm (by omega : s ≤ t)).symm
            have hnat : t.choose d ≤ t ^ d := calc
              t.choose d ≤ d.factorial * t.choose d :=
                Nat.le_mul_of_pos_left _ (Nat.factorial_pos d)
              _ = t.descFactorial d := (Nat.descFactorial_eq_factorial_mul_choose t d).symm
              _ ≤ t ^ d := Nat.descFactorial_le_pow t d
            rw [hsymm]; exact_mod_cast hnat
          calc (t.choose s : ℝ) * (((r : ℝ) + 2) * (Real.exp (- B)) ^ d)
              = ((r : ℝ) + 2) * ((t.choose s : ℝ) * (Real.exp (- B)) ^ d) := by ring
            _ ≤ ((r : ℝ) + 2) * ((t : ℝ) ^ d * (Real.exp (- B)) ^ d) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hchoose_d (by positivity)) (by positivity)
            _ = ((r : ℝ) + 2) * ((t : ℝ) * Real.exp (- B)) ^ d := by rw [← mul_pow]
            _ ≤ ((r : ℝ) + 2) * ((t : ℝ) * Real.exp (- B)) ^ 1 :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_of_le_one (by positivity) hx_lt_one hd1) (by positivity)
            _ = ((r : ℝ) + 2) * ((t : ℝ) * Real.exp (- B)) := by rw [pow_one]
      _ = ((r : ℝ) + 2) * (t : ℝ) ^ 2 * Real.exp (- B) := by
          rw [sum_const, card_range, nsmul_eq_mul]; ring
      _ < 1 := h4
  obtain ⟨A₀, hA₀F, hφA₀⟩ :=
    Finset.exists_mem_powerset_lt_of_sum_bernoulliWeight_lt hp₀ hp₁ F hsum_φ_lt_one
  have hA₀_sub : A₀ ⊆ F := mem_powerset.mp hA₀F
  let Fstar : UniformHypergraph r (Fin t) :=
    { edges := A₀ \ delCycleEdges r t A₀
      edge_card := fun e he ↦ (mem_powersetCard.mp (hA₀_sub (mem_sdiff.mp he).1)).2 }
  have hgirth : ((r + 2 : ℕ) : ℕ∞) ≤ Fstar.toHypergraph.egirth := egirth_pruned_ge hA₀_sub
  refine ⟨Fstar, hgirth,
    fun ℓ hℓ2 hℓr ↦ not_hasLooseCycle_of_le_egirth Fstar hgirth hℓ2 (by omega),
    fun S hS_lo hS_lt ↦ ?_⟩
  have hS_valid : S ∈ ValidS := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ S), hS_lo, hS_lt⟩
  have hnot_bad : A₀ ∉ BadA S := fun hbad ↦ by
    have hge1 : (1 : ℝ) ≤ φ A₀ := by
      dsimp only [φ]
      calc (1 : ℝ) = if A₀ ∈ BadA S then (1 : ℝ) else 0 := by simp [hbad]
        _ ≤ ∑ S' ∈ ValidS, if A₀ ∈ BadA S' then (1 : ℝ) else 0 :=
            single_le_sum (f := fun S' ↦ if A₀ ∈ BadA S' then (1 : ℝ) else 0)
              (fun _ _ ↦ by split_ifs <;> norm_num) hS_valid
    linarith
  have hge_sEdges :
      ((1 : ℝ) / 10) * ((#S).choose (r - 1) : ℝ) * ((t - #S : ℕ) : ℝ) * p ≤
        (#((A₀ \ delCycleEdges r t A₀) ∩ sEdges r S) : ℝ) := by
    by_contra! hlt
    exact hnot_bad (mem_filter.mpr ⟨hA₀F, hlt⟩)
  have hfilter_eq : Fstar.edges.filter (fun e ↦ #(e ∩ S) = r - 1) =
      (A₀ \ delCycleEdges r t A₀) ∩ sEdges r S := by
    ext e; simp only [Fstar, sEdges, mem_filter, mem_inter, mem_sdiff]
    exact ⟨fun ⟨⟨heA₀, hedel⟩, hcap⟩ ↦ ⟨⟨heA₀, hedel⟩, hA₀_sub heA₀, hcap⟩,
      fun ⟨⟨heA₀, hedel⟩, _, hcap⟩ ↦ ⟨⟨heA₀, hedel⟩, hcap⟩⟩
  have hsdiff_eq : Fstar.edges.filter (fun e ↦ #(e \ S) = 1) =
      Fstar.edges.filter (fun e ↦ #(e ∩ S) = r - 1) := by
    ext e; simp only [mem_filter]
    refine and_congr_right fun heF ↦ ?_
    have her : #e = r := Fstar.edge_card e heF
    have hsum := card_sdiff_add_card_inter e S
    omega
  exact ⟨hfilter_eq ▸ hge_sEdges, congrArg card hsdiff_eq⟩

/-- Explicit threshold form of `eventually_exists_egirth_ge_and_sEdge_card_ge`: for every
`2 ≤ r`, there exists `t₀ : ℕ` such that for all `t ≥ t₀`, the high-girth `r`-uniform hypergraph
`Fstar : UniformHypergraph r (Fin t)` exists. -/
theorem exists_threshold_egirth_ge_and_sEdge_card_ge {r : ℕ} (hr : 2 ≤ r) :
    let δ : ℝ := 1 / (5 * (r : ℝ) ^ 2)
    ∃ t₀ : ℕ, ∀ t ≥ t₀,
      ∃ Fstar : UniformHypergraph r (Fin t),
        ((r + 2 : ℕ) : ℕ∞) ≤ Fstar.toHypergraph.egirth ∧
        (∀ ℓ, 2 ≤ ℓ → ℓ ≤ r + 1 → ¬ HasLooseCycle Fstar ℓ) ∧
        ∀ S : Finset (Fin t),
          (t : ℝ) ^ (1 - δ) ≤ (#S : ℝ) → #S < t →
            ((1 : ℝ) / 10) * ((#S).choose (r - 1) : ℝ) * ((t - #S : ℕ) : ℝ) *
                (t : ℝ) ^ ((1 : ℝ) - (r : ℝ) + 1 / (2 * (r : ℝ))) ≤
              (#(Fstar.edges.filter fun e ↦ #(e ∩ S) = r - 1) : ℝ) ∧
            #(Fstar.edges.filter fun e ↦ #(e \ S) = 1) =
              #(Fstar.edges.filter fun e ↦ #(e ∩ S) = r - 1) :=
  Filter.eventually_atTop.mp (eventually_exists_egirth_ge_and_sEdge_card_ge hr)

end RandomHighGirthHypergraph

end Papers.arxiv_2407_03121

end
