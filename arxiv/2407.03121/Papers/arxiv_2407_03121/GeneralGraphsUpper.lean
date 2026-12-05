module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dhruv Mubayi and Jacques Verstraëte, "Erdős-Rogers functions for arbitrary pairs of graphs",
arXiv:2407.03121 (v1), https://arxiv.org/abs/2407.03121. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2407_03121.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import PaperLib.Combinatorics.GirthRamseyTheory.BernoulliGraph
import PaperLib.Combinatorics.Hypergraph.Girth
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2407_03121.HypergraphGirth

/-!
# Polynomial Upper Bound on $f_{F, G}(n)$ for `2`-Connected $G$ and $\mathrm{hom}(G)$-Free $F$

This module formalizes the first part of Theorem 3 (`\label{general}`, lines 155–157 and
373–391) of Dhruv Mubayi and Jacques Verstraëte, *Erdős-Rogers functions for arbitrary pairs of
graphs* (`arXiv:2407.03121v1`), repaired with the necessary `2`-vertex-connectivity hypothesis on
$G$ (see `ClebschGraph.lean` and `README.md#formalization-notes`):

For every finite `2`-vertex-connected graph $G$ on $k = |V(G)| \ge 3$ vertices, setting
$\varepsilon_G = 1 / (3 k) > 0$, every finite $\mathrm{hom}(G)$-free graph $F$ containing at least
one edge satisfies
$$f_{F, G}(n) = O\bigl(n^{1 - 1 / (3 k)}\bigr)$$
as $n \to \infty$.

Following the proof in `main.tex` (lines 373–391), we construct an $n$-by-$n$ bipartite graph of
minimum left-degree $d = \lfloor n^{1/(3k)} \rfloor$ and girth $> 2k$ via random edge sampling and
short-cycle edge deletion, form the hypergraph on the $n$ left vertices whose hyperedges are the
right neighborhoods (having extended Berge girth $\ge k + 1$), and place an independent random
$V(F)$-blowup inside each hyperedge. By `2`-connectivity of $G$ and high Berge girth, every copy
of $G$ lies inside a single hyperedge, so the resulting graph is $G$-free, while a counting bound
eliminates all $F$-free sets of size $\lceil 2 n |V(F)| \log |V(F)| / d \rceil$.

## Main declarations

- `isBigO_rpow_erdosRogers_of_isVertexConnected_two`
- `exists_eps_isBigO_rpow_erdosRogers_of_isVertexConnected_two`

## Source correspondence

- `main.tex` (`arXiv:2407.03121v1`, Section 1 & Section 4):
  - `\label{general}` (Theorem 3, Part 1, lines 155–157 and 373–391, repaired for `2`-connected
    $G$): `isBigO_rpow_erdosRogers_of_isVertexConnected_two`,
    `exists_eps_isBigO_rpow_erdosRogers_of_isVertexConnected_two`.

## Formalization Notes

- Theorem 3 (`\label{general}`, Part 1, lines 156–157 & line 378) omits `2`-vertex-connectivity of
  $G$ (see `ClebschGraph.lean` for the counterexample $G = C_{16} \vee_0 K_3$,
  $F = C_{16} \sqcup K_3$ and `README.md#formalization-notes` for full details).
-/

public section

namespace Papers.arxiv_2407_03121

open Filter Finset Hypergraph SimpleGraph

universe u v

/-! ### 1. Bernoulli Left-Degree Tail and Bipartite Short-Cycle Deletion -/

section BipartiteHighGirth

private lemma bernoulliWeight_union_disjoint {α : Type*} [DecidableEq α] (p : ℝ)
    {F₁ F₂ A₁ A₂ : Finset α} (hdF : Disjoint F₁ F₂) (hA₁ : A₁ ⊆ F₁) (hA₂ : A₂ ⊆ F₂) :
    Finset.bernoulliWeight p (F₁ ∪ F₂) (A₁ ∪ A₂) =
      Finset.bernoulliWeight p F₁ A₁ * Finset.bernoulliWeight p F₂ A₂ := by
  have hdA : Disjoint A₁ A₂ := Disjoint.mono hA₁ hA₂ hdF
  have hsdiff : (F₁ ∪ F₂) \ (A₁ ∪ A₂) = (F₁ \ A₁) ∪ (F₂ \ A₂) := by
    ext x
    simp only [mem_union]
    have hne : ¬ (x ∈ F₁ ∧ x ∈ F₂) := fun ⟨hx₁, hx₂⟩ ↦ Finset.disjoint_left.mp hdF hx₁ hx₂
    grind
  have hdsdiff : Disjoint (F₁ \ A₁) (F₂ \ A₂) := Disjoint.mono sdiff_subset sdiff_subset hdF
  rw [Finset.bernoulliWeight_def, Finset.bernoulliWeight_def, Finset.bernoulliWeight_def,
    hsdiff, card_union_of_disjoint hdA, card_union_of_disjoint hdsdiff, pow_add, pow_add]
  ring

private lemma sum_bernoulliWeight_mul_pow_inter {α : Type*} [DecidableEq α] (p z : ℝ)
    {F M : Finset α} (hMF : M ⊆ F) :
    ∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * z ^ #(A ∩ M) =
      (p * z + (1 - p)) ^ #M := by
  have hd : Disjoint M (F \ M) := disjoint_sdiff_self_right
  have hunion : M ∪ (F \ M) = F := union_sdiff_of_subset hMF
  have hiu : ∀ B : Finset α, B ∩ M ∪ (B \ M) = B := fun B ↦ by
    ext x
    simp only [mem_union, mem_inter]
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
        rw [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun ⟨hx, hxM⟩ ↦ hx.elim (fun hx₁ ↦ absurd (hA₁M hx₁) hxM) id,
          fun hx₂ ↦ ⟨Or.inr hx₂, (Finset.mem_sdiff.mp (hA₂FM hx₂)).2⟩⟩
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
    conv_lhs => lhs; arg 2; rw [← hunion]
    rw [bernoulliWeight_union_disjoint p hd hA₁M (mem_powerset.mp hA₂),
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

private lemma bernoulli_lower_half_tail {α : Type*} [DecidableEq α]
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {F M : Finset α} (hMF : M ⊆ F) :
    ∑ A ∈ F.powerset with (#(A ∩ M) : ℝ) ≤ (#M : ℝ) * p / 2, Finset.bernoulliWeight p F A ≤
      Real.exp (-((#M : ℝ) * p) / 12) := by
  set μ : ℝ := (#M : ℝ) * p
  set z : ℝ := Real.exp (-(1 / 2 : ℝ))
  have hz_le : z ≤ 2 / 3 := by
    have h32 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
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
    · positivity
  have hbase : p * z + (1 - p) ≤ Real.exp (-μ / (3 * (#M : ℝ))) ∨ #M = 0 := by
    rcases Nat.eq_zero_or_pos #M with h0 | hpos
    · exact Or.inr h0
    · refine Or.inl ?_
      have hM_pos : (0 : ℝ) < (#M : ℝ) := Nat.cast_pos.mpr hpos
      have hsub : p * z + (1 - p) ≤ 1 - p / 3 := by nlinarith
      have hdiv : -μ / (3 * (#M : ℝ)) = -p / 3 := by
        dsimp only [μ]
        field_simp [hM_pos.ne']
      rw [hdiv]
      exact hsub.trans (by linarith [Real.add_one_le_exp (-p / 3)])
  rcases hbase with hle_exp | hM0
  · calc ∑ A ∈ F.powerset with (#(A ∩ M) : ℝ) ≤ μ / 2, Finset.bernoulliWeight p F A
        ≤ Real.exp (μ / 4) * (p * z + (1 - p)) ^ #M := by
          rwa [sum_bernoulliWeight_mul_pow_inter p z hMF] at h1
      _ ≤ Real.exp (μ / 4) * (Real.exp (-μ / (3 * (#M : ℝ)))) ^ #M :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by nlinarith [Real.exp_pos (-(1 / 2 : ℝ))]) hle_exp _)
            (Real.exp_pos _).le
      _ = Real.exp (-μ / 12) := by
          rcases Nat.eq_zero_or_pos #M with h0 | hpos
          · simp [μ, h0]
          · have hM_ne : (#M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hpos).ne'
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            congr 1
            field_simp [hM_ne]
            ring
  · simp only [μ, hM0, Nat.cast_zero, zero_mul, zero_div, neg_zero, Real.exp_zero]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun A _ _ ↦
      Finset.bernoulliWeight_nonneg hp₀ hp₁ F A).trans_eq (Finset.sum_bernoulliWeight_powerset p F)

/-- Bipartite `2ℓ`-cycle edge set on `Fin (2 * n) × Fin n` induced by `ℓ` distinct left vertices
`x : Fin ℓ ↪ Fin (2 * n)` and `ℓ` distinct right vertices `y : Fin ℓ ↪ Fin n`. -/
private def bipCycleEdgeSet (n ℓ : ℕ) (hℓ : 2 ≤ ℓ)
    (xy : (Fin ℓ ↪ Fin (2 * n)) × (Fin ℓ ↪ Fin n)) : Finset (Fin (2 * n) × Fin n) :=
  (univ : Finset (Fin ℓ)).biUnion fun i ↦
    {(xy.1 i, xy.2 i), (xy.1 ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩, xy.2 i)}

private lemma card_bipCycleEdgeSet {n ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (xy : (Fin ℓ ↪ Fin (2 * n)) × (Fin ℓ ↪ Fin n)) :
    #(bipCycleEdgeSet n ℓ hℓ xy) = 2 * ℓ := by
  dsimp only [bipCycleEdgeSet]
  rw [card_biUnion]
  · have heach : ∀ i ∈ (univ : Finset (Fin ℓ)),
        #({(xy.1 i, xy.2 i),
          (xy.1 ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩, xy.2 i)} :
            Finset (Fin (2 * n) × Fin n)) = 2 := fun i _ ↦ by
      refine card_pair fun hEq ↦ ?_
      have hfin : i.1 = (i.1 + 1) % ℓ := congrArg Fin.val (xy.1.injective (Prod.mk.inj hEq).1)
      have hlt : i.1 < ℓ := i.2
      by_cases htop : i.1 + 1 = ℓ
      · rw [htop, Nat.mod_self] at hfin; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hfin; omega
    rw [sum_congr rfl heach, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [mem_insert, mem_singleton] at hp₁ hp₂
    have hy1 : p.2 = xy.2 i := by rcases hp₁ with rfl | rfl <;> rfl
    have hy2 : p.2 = xy.2 j := by rcases hp₂ with rfl | rfl <;> rfl
    exact hij (xy.2.injective (hy1.symm.trans hy2))

/-- Collection of all bipartite `2ℓ`-cycle edge sets for `2 ≤ ℓ ≤ k` on `Fin (2 * n) × Fin n`. -/
private noncomputable def allBipCycleSets (n k : ℕ) : Finset (Finset (Fin (2 * n) × Fin n)) :=
  (Icc 2 k).biUnion fun ℓ ↦
    if hℓ : 2 ≤ ℓ then (univ : Finset ((Fin ℓ ↪ Fin (2 * n)) × (Fin ℓ ↪ Fin n))).image
      (bipCycleEdgeSet n ℓ hℓ)
    else ∅

private lemma card_le_two_mul_of_mem_allBipCycleSets {n k : ℕ}
    {C : Finset (Fin (2 * n) × Fin n)} (hC : C ∈ allBipCycleSets n k) :
    4 ≤ #C ∧ #C ≤ 2 * k := by
  rcases mem_biUnion.mp hC with ⟨ℓ, hℓI, hCℓ⟩
  rcases mem_Icc.mp hℓI with ⟨hℓ2, hℓk⟩
  simp only [hℓ2, ↓reduceDIte] at hCℓ
  rcases mem_image.mp hCℓ with ⟨xy, -, rfl⟩
  rw [card_bipCycleEdgeSet hℓ2 xy]
  omega

private lemma card_fin_embedding_le_pow (ℓ m : ℕ) : Fintype.card (Fin ℓ ↪ Fin m) ≤ m ^ ℓ := by
  have hinj : Function.Injective (fun f : Fin ℓ ↪ Fin m ↦ (f : Fin ℓ → Fin m)) :=
    DFunLike.coe_injective
  simpa using Fintype.card_le_of_injective _ hinj

private lemma sum_biUnion_nonneg_le {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have hunion : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      have h := sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hinter_nn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := sum_nonneg fun b _ ↦ hf b
      linarith
    linarith

private lemma expected_allBipCycleSets_le (n k d : ℕ) (hn1 : 1 ≤ n) (hd1 : 1 ≤ d) :
    ∑ C ∈ allBipCycleSets n k, (2 * (d : ℝ) / (n : ℝ)) ^ #C ≤
      (k : ℝ) * (8 * (d : ℝ) ^ 2) ^ k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h8d_ge1 : (1 : ℝ) ≤ 8 * (d : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    nlinarith
  have hlevel : ∀ ℓ ∈ Icc 2 k,
      ∑ C ∈ (if hℓ : 2 ≤ ℓ then
          (univ : Finset ((Fin ℓ ↪ Fin (2 * n)) × (Fin ℓ ↪ Fin n))).image
            (bipCycleEdgeSet n ℓ hℓ)
        else ∅), (2 * (d : ℝ) / (n : ℝ)) ^ #C ≤ (8 * (d : ℝ) ^ 2) ^ k := by
    intro ℓ hℓI
    rcases mem_Icc.mp hℓI with ⟨hℓ2, hℓk⟩
    simp only [hℓ2, ↓reduceDIte]
    have hterm : ∀ C ∈ (univ : Finset ((Fin ℓ ↪ Fin (2 * n)) × (Fin ℓ ↪ Fin n))).image
        (bipCycleEdgeSet n ℓ hℓ2), (2 * (d : ℝ) / (n : ℝ)) ^ #C =
          (2 * (d : ℝ) / (n : ℝ)) ^ (2 * ℓ) := fun C hC ↦ by
      rcases mem_image.mp hC with ⟨xy, -, rfl⟩
      rw [card_bipCycleEdgeSet hℓ2 xy]
    rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
    have hcard_img :
        (#((univ : Finset ((Fin ℓ ↪ Fin (2 * n)) × (Fin ℓ ↪ Fin n))).image
          (bipCycleEdgeSet n ℓ hℓ2)) : ℝ) ≤ ((2 * n) ^ ℓ * n ^ ℓ : ℝ) := by
      have hnat :
          #((univ : Finset ((Fin ℓ ↪ Fin (2 * n)) × (Fin ℓ ↪ Fin n))).image
            (bipCycleEdgeSet n ℓ hℓ2)) ≤ (2 * n) ^ ℓ * n ^ ℓ :=
        card_image_le.trans (by
          rw [card_univ, Fintype.card_prod]
          exact Nat.mul_le_mul (card_fin_embedding_le_pow ℓ (2 * n))
            (card_fin_embedding_le_pow ℓ n))
      exact_mod_cast hnat
    have hid : ((2 * n) ^ ℓ * n ^ ℓ : ℝ) * (2 * (d : ℝ) / (n : ℝ)) ^ (2 * ℓ) =
        (8 * (d : ℝ) ^ 2) ^ ℓ := by
      have hn2 : (n : ℝ) ^ ℓ * (n : ℝ) ^ ℓ = (n : ℝ) ^ (2 * ℓ) := by
        rw [← pow_add, two_mul]
      have h2pow : (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (2 * ℓ) * (d : ℝ) ^ (2 * ℓ) =
          (8 * (d : ℝ) ^ 2) ^ ℓ := by
        calc (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (2 * ℓ) * (d : ℝ) ^ (2 * ℓ)
            = (2 : ℝ) ^ ℓ * ((2 : ℝ) ^ 2) ^ ℓ * ((d : ℝ) ^ 2) ^ ℓ := by
              rw [← pow_mul, ← pow_mul]
          _ = (8 * (d : ℝ) ^ 2) ^ ℓ := by rw [← mul_pow, ← mul_pow]; norm_num
      calc ((2 * n) ^ ℓ * n ^ ℓ : ℝ) * (2 * (d : ℝ) / (n : ℝ)) ^ (2 * ℓ)
          = ((2 : ℝ) * (n : ℝ)) ^ ℓ * (n : ℝ) ^ ℓ *
              (((2 : ℝ) * (d : ℝ)) ^ (2 * ℓ) / (n : ℝ) ^ (2 * ℓ)) := by rw [div_pow]
        _ = ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ (2 * ℓ) * (d : ℝ) ^ (2 * ℓ)) *
              (((n : ℝ) ^ ℓ * (n : ℝ) ^ ℓ) / (n : ℝ) ^ (2 * ℓ)) := by
            rw [mul_pow, mul_pow]; ring
        _ = (8 * (d : ℝ) ^ 2) ^ ℓ * 1 := by
            rw [h2pow, hn2, div_self (pow_ne_zero _ hn_pos.ne')]
        _ = (8 * (d : ℝ) ^ 2) ^ ℓ := mul_one _
    calc (#((univ : Finset ((Fin ℓ ↪ Fin (2 * n)) × (Fin ℓ ↪ Fin n))).image
            (bipCycleEdgeSet n ℓ hℓ2)) : ℝ) * (2 * (d : ℝ) / (n : ℝ)) ^ (2 * ℓ)
        ≤ ((2 * n) ^ ℓ * n ^ ℓ : ℝ) * (2 * (d : ℝ) / (n : ℝ)) ^ (2 * ℓ) :=
          mul_le_mul_of_nonneg_right hcard_img (by positivity)
      _ = (8 * (d : ℝ) ^ 2) ^ ℓ := hid
      _ ≤ (8 * (d : ℝ) ^ 2) ^ k := pow_le_pow_right₀ h8d_ge1 hℓk
  have hbi : ∑ C ∈ allBipCycleSets n k, (2 * (d : ℝ) / (n : ℝ)) ^ #C ≤
      ∑ ℓ ∈ Icc 2 k, ∑ C ∈ (if hℓ : 2 ≤ ℓ then
          (univ : Finset ((Fin ℓ ↪ Fin (2 * n)) × (Fin ℓ ↪ Fin n))).image
            (bipCycleEdgeSet n ℓ hℓ)
        else ∅), (2 * (d : ℝ) / (n : ℝ)) ^ #C :=
    sum_biUnion_nonneg_le (Icc 2 k) _ fun _ ↦ by positivity
  calc ∑ C ∈ allBipCycleSets n k, (2 * (d : ℝ) / (n : ℝ)) ^ #C
      ≤ ∑ _ℓ ∈ Icc 2 k, (8 * (d : ℝ) ^ 2) ^ k := hbi.trans (sum_le_sum hlevel)
    _ = (#(Icc 2 k) : ℝ) * (8 * (d : ℝ) ^ 2) ^ k := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (k : ℝ) * (8 * (d : ℝ) ^ 2) ^ k := by
        have hcard : #(Icc 2 k) ≤ k := by rw [Nat.card_Icc]; omega
        gcongr

/-- Existence of an `n`-vertex hypergraph indexed by `e : Fin n → Finset (Fin n)` with extended
Berge girth at least `k + 1` and minimum vertex degree at least `d = ⌊n ^ (1 / (3 * k))⌋₊` for
sufficiently large `n`. -/
private lemma exists_high_egirth_degree_hypergraph {k : ℕ} (hk : 3 ≤ k) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let d : ℕ := ⌊(n : ℝ) ^ ((1 : ℝ) / (3 * (k : ℝ)))⌋₊
      2 ≤ d ∧ d ≤ n ∧
      ∃ (e : Fin n → Finset (Fin n)) (H : Hypergraph (Fin n)),
        H.edgeSet = {s : Set (Fin n) | ∃ y : Fin n, 2 ≤ #(e y) ∧ s = (e y : Set (Fin n))} ∧
        ((k + 1 : ℕ) : ℕ∞) ≤ H.egirth ∧
        (∀ y₁ y₂ : Fin n, 2 ≤ #(e y₁) → e y₁ = e y₂ → y₁ = y₂) ∧
        ∀ i : Fin n, d ≤ #(univ.filter fun y : Fin n ↦ i ∈ e y) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hexp_pos : (0 : ℝ) < 1 / (3 * (k : ℝ)) := by positivity
  have hlim_d : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / (3 * (k : ℝ)))) atTop atTop :=
    (tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop
  have hev_d3 : ∀ᶠ n : ℕ in atTop, (4 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (3 * (k : ℝ))) :=
    hlim_d.eventually_ge_atTop 4
  have hev_exp : ∀ᶠ n : ℕ in atTop,
      2 * (n : ℝ) * Real.exp (-(((n : ℝ) ^ ((1 : ℝ) / (3 * (k : ℝ))) - 1) / 6)) < 1 / 2 := by
    have htend0 : Tendsto
        (fun y : ℝ ↦ 2 * (2 : ℝ) ^ (3 * k) * (y ^ ((3 * k : ℕ) : ℝ) * Real.exp (-(1 / 6) * y)))
        atTop (nhds 0) := by
      simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((3 * k : ℕ) : ℝ) (1 / 6)
        (by norm_num)).const_mul (2 * (2 : ℝ) ^ (3 * k))
    have hsub : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / (3 * (k : ℝ))) - 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-1) hlim_d
    filter_upwards [(htend0.comp hsub).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hlim_d.eventually_ge_atTop 2] with n hb hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      by_contra! hle
      have h0 : (n : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg n)
      rw [h0, Real.zero_rpow hexp_pos.ne'] at hn2
      linarith
    set u : ℝ := (n : ℝ) ^ ((1 : ℝ) / (3 * (k : ℝ))) - 1
    have hu_nn : 0 ≤ u := by dsimp [u]; linarith
    have hn_eq : (n : ℝ) = (u + 1) ^ (3 * k) := by
      have hu1 : u + 1 = (n : ℝ) ^ ((1 : ℝ) / (3 * (k : ℝ))) := by dsimp [u]; ring
      rw [hu1, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, Nat.cast_mul, Nat.cast_ofNat]
      have : (1 / (3 * (k : ℝ))) * (3 * (k : ℝ)) = 1 := one_div_mul_cancel (by positivity)
      rw [this, Real.rpow_one]
    have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ (3 * k) * u ^ ((3 * k : ℕ) : ℝ) := by
      rw [hn_eq, Real.rpow_natCast, ← mul_pow]
      exact pow_le_pow_left₀ (by linarith) (by dsimp [u]; linarith) (3 * k)
    have hexp_eq : Real.exp (-(u / 6)) = Real.exp (-(1 / 6 : ℝ) * u) := by congr 1; ring
    dsimp only [Function.comp_def] at hb
    rw [hexp_eq]
    calc 2 * (n : ℝ) * Real.exp (-(1 / 6 : ℝ) * u)
        ≤ 2 * ((2 : ℝ) ^ (3 * k) * u ^ ((3 * k : ℕ) : ℝ)) * Real.exp (-(1 / 6 : ℝ) * u) := by
          gcongr
      _ = 2 * (2 : ℝ) ^ (3 * k) * (u ^ ((3 * k : ℕ) : ℝ) * Real.exp (-(1 / 6) * u)) := by ring
      _ < 1 / 2 := hb
  have hev_cyc : ∀ᶠ n : ℕ in atTop,
      (k : ℝ) * (8 : ℝ) ^ k * (n : ℝ) ^ ((2 : ℝ) / 3) < (n : ℝ) / 2 := by
    have hlim_n13 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 3)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hlim_n13.eventually_gt_atTop (2 * (k : ℝ) * (8 : ℝ) ^ k),
      Filter.eventually_ge_atTop 1] with n hn_big hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_split : (n : ℝ) = (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hmul : (k : ℝ) * (8 : ℝ) ^ k * (n : ℝ) ^ ((2 : ℝ) / 3) <
        ((1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3)) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
      refine mul_lt_mul_of_pos_right ?_ (Real.rpow_pos_of_pos hn_pos _)
      linarith
    linarith
  filter_upwards [Filter.eventually_ge_atTop 1, hev_d3, hev_exp, hev_cyc] with n hn1 hd3 hexp hcyc
  intro d
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hd_gt : (n : ℝ) ^ ((1 : ℝ) / (3 * (k : ℝ))) - 1 < (d : ℝ) :=
    Nat.sub_one_lt_floor _
  have hd_leR : (d : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (3 * (k : ℝ))) :=
    Nat.floor_le (by positivity)
  have hd2 : 2 ≤ d := by
    have : (2 : ℝ) ≤ (d : ℝ) := by linarith
    exact_mod_cast this
  have hd_le_n : d ≤ n := by
    have hle : (n : ℝ) ^ ((1 : ℝ) / (3 * (k : ℝ))) ≤ (n : ℝ) :=
      Real.rpow_le_self_of_one_le hn_ge1 (by
        rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ 3 * k))
    exact_mod_cast hd_leR.trans hle
  refine ⟨hd2, hd_le_n, ?_⟩
  let p : ℝ := 2 * (d : ℝ) / (n : ℝ)
  have hp₀ : 0 ≤ p := by positivity
  have hp₁ : p ≤ 1 := by
    dsimp [p]
    rw [div_le_one hn_pos]
    have h4d : (2 * (d : ℝ)) ^ 3 ≤ (n : ℝ) ^ 3 := by
      have hd_le3 : (d : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) :=
        hd_leR.trans (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by
          rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
          linarith [show (3 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]))
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by
        have hd_ge3 : (3 : ℝ) ≤ (d : ℝ) := by linarith
        exact hd_ge3.trans (by exact_mod_cast hd_le_n)
      calc (2 * (d : ℝ)) ^ 3 = 8 * (d : ℝ) ^ 3 := by ring
        _ ≤ 8 * ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by gcongr
        _ = 8 * (n : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        _ ≤ (n : ℝ) ^ 3 := by nlinarith [sq_nonneg (n : ℝ)]
    by_contra! hgt
    have h3 : (n : ℝ) ^ 3 < (2 * (d : ℝ)) ^ 3 := pow_lt_pow_left₀ hgt hn_pos.le (by decide)
    linarith
  let U : Finset (Fin (2 * n) × Fin n) := univ
  let row : Fin (2 * n) → Finset (Fin (2 * n) × Fin n) := fun x ↦
    (univ : Finset (Fin n)).image fun y ↦ (x, y)
  have hrow_card : ∀ x, #(row x) = n := fun x ↦ by
    rw [card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), card_univ, Fintype.card_fin]
  let badDeg : Fin (2 * n) → Finset (Finset (Fin (2 * n) × Fin n)) := fun x ↦
    U.powerset.filter fun A ↦ #(A ∩ row x) ≤ d
  have hbadDeg_le : ∀ x : Fin (2 * n),
      ∑ A ∈ badDeg x, Finset.bernoulliWeight p U A ≤
        Real.exp (-(((n : ℝ) ^ ((1 : ℝ) / (3 * (k : ℝ))) - 1) / 6)) := fun x ↦ by
    have hsub : badDeg x ⊆
        U.powerset.filter fun A ↦ (#(A ∩ row x) : ℝ) ≤ (#(row x) : ℝ) * p / 2 := by
      intro A hA
      rcases mem_filter.mp hA with ⟨hAU, hle_d⟩
      refine mem_filter.mpr ⟨hAU, ?_⟩
      have hμ : (#(row x) : ℝ) * p / 2 = (d : ℝ) := by
        rw [hrow_card x]; dsimp [p]; field_simp [hn_pos.ne']
      rw [hμ]
      exact_mod_cast hle_d
    calc ∑ A ∈ badDeg x, Finset.bernoulliWeight p U A
        ≤ ∑ A ∈ U.powerset with (#(A ∩ row x) : ℝ) ≤ (#(row x) : ℝ) * p / 2,
            Finset.bernoulliWeight p U A :=
          sum_le_sum_of_subset_of_nonneg hsub fun A _ _ ↦ Finset.bernoulliWeight_nonneg hp₀ hp₁ U A
      _ ≤ Real.exp (-((#(row x) : ℝ) * p) / 12) :=
          bernoulli_lower_half_tail hp₀ hp₁ (subset_univ _)
      _ = Real.exp (-(2 * (d : ℝ)) / 12) := by
          rw [hrow_card x]; dsimp [p]; field_simp [hn_pos.ne']
      _ ≤ Real.exp (-(((n : ℝ) ^ ((1 : ℝ) / (3 * (k : ℝ))) - 1) / 6)) :=
          Real.exp_le_exp.mpr (by linarith)
  let Cyc := allBipCycleSets n k
  let badCyc : Finset (Finset (Fin (2 * n) × Fin n)) :=
    U.powerset.filter fun A ↦ n ≤ #(Cyc.filter fun C ↦ C ⊆ A)
  have hbadCyc_lt : ∑ A ∈ badCyc, Finset.bernoulliWeight p U A < 1 / 2 := by
    have hexp_sum :
        ∑ A ∈ U.powerset, Finset.bernoulliWeight p U A * (#(Cyc.filter fun C ↦ C ⊆ A) : ℝ) =
          ∑ C ∈ Cyc, p ^ #C := by
      simp_rw [card_eq_sum_ones, sum_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero, mul_sum]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun C _ ↦ ?_
      have h1 : ∀ A ∈ U.powerset,
          Finset.bernoulliWeight p U A * (if C ⊆ A then (1 : ℝ) else 0) =
            if C ⊆ A then Finset.bernoulliWeight p U A else 0 := fun A _ ↦ by
        split_ifs <;> ring
      rw [sum_congr rfl h1, ← sum_filter]
      have hsub_w := Finset.sum_bernoulliWeight_filter_subset p (subset_univ C)
      simpa only [card_eq_sum_ones] using hsub_w
    have h8dk_le : (k : ℝ) * (8 * (d : ℝ) ^ 2) ^ k ≤
        (k : ℝ) * (8 : ℝ) ^ k * (n : ℝ) ^ ((2 : ℝ) / 3) := by
      have hd2_le : (d : ℝ) ^ 2 ≤ ((n : ℝ) ^ ((1 : ℝ) / (3 * (k : ℝ)))) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg d) hd_leR 2
      have hpowk : (8 * (d : ℝ) ^ 2) ^ k ≤ (8 : ℝ) ^ k * (n : ℝ) ^ ((2 : ℝ) / 3) := by
        calc (8 * (d : ℝ) ^ 2) ^ k
            = (8 : ℝ) ^ k * ((d : ℝ) ^ 2) ^ k := mul_pow _ _ _
          _ ≤ (8 : ℝ) ^ k * (((n : ℝ) ^ ((1 : ℝ) / (3 * (k : ℝ)))) ^ 2) ^ k := by gcongr
          _ = (8 : ℝ) ^ k * (n : ℝ) ^ ((2 : ℝ) / 3) := by
              congr 1
              rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, Nat.cast_mul,
                Nat.cast_ofNat]
              congr 1
              field_simp [hk_pos.ne']
      calc (k : ℝ) * (8 * (d : ℝ) ^ 2) ^ k
          ≤ (k : ℝ) * ((8 : ℝ) ^ k * (n : ℝ) ^ ((2 : ℝ) / 3)) := by gcongr
        _ = (k : ℝ) * (8 : ℝ) ^ k * (n : ℝ) ^ ((2 : ℝ) / 3) := by ring
    have hmarkov : (n : ℝ) * ∑ A ∈ badCyc, Finset.bernoulliWeight p U A ≤
        ∑ A ∈ U.powerset, Finset.bernoulliWeight p U A * (#(Cyc.filter fun C ↦ C ⊆ A) : ℝ) := by
      rw [mul_sum, sum_filter]
      refine sum_le_sum fun A _ ↦ ?_
      have hw0 : 0 ≤ Finset.bernoulliWeight p U A := Finset.bernoulliWeight_nonneg hp₀ hp₁ U A
      split_ifs with hge
      · have hgeR : (n : ℝ) ≤ (#(Cyc.filter fun C ↦ C ⊆ A) : ℝ) := by exact_mod_cast hge
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hgeR hw0
      · positivity
    have htot_lt : (n : ℝ) * ∑ A ∈ badCyc, Finset.bernoulliWeight p U A < (n : ℝ) * (1 / 2) := by
      calc (n : ℝ) * ∑ A ∈ badCyc, Finset.bernoulliWeight p U A
          ≤ ∑ C ∈ Cyc, p ^ #C := hexp_sum ▸ hmarkov
        _ ≤ (k : ℝ) * (8 * (d : ℝ) ^ 2) ^ k :=
            expected_allBipCycleSets_le n k d hn1 (by omega)
        _ ≤ (k : ℝ) * (8 : ℝ) ^ k * (n : ℝ) ^ ((2 : ℝ) / 3) := h8dk_le
        _ < (n : ℝ) / 2 := hcyc
        _ = (n : ℝ) * (1 / 2) := by ring
    exact lt_of_mul_lt_mul_left htot_lt hn_pos.le
  let allBad := ((univ : Finset (Fin (2 * n))).biUnion badDeg) ∪ badCyc
  have hallBad_lt : ∑ A ∈ allBad, Finset.bernoulliWeight p U A < 1 := by
    have hdeg_sum : ∑ A ∈ (univ : Finset (Fin (2 * n))).biUnion badDeg,
        Finset.bernoulliWeight p U A < 1 / 2 := by
      calc ∑ A ∈ (univ : Finset (Fin (2 * n))).biUnion badDeg, Finset.bernoulliWeight p U A
          ≤ ∑ x : Fin (2 * n), ∑ A ∈ badDeg x, Finset.bernoulliWeight p U A :=
            sum_biUnion_nonneg_le univ badDeg fun A ↦ Finset.bernoulliWeight_nonneg hp₀ hp₁ U A
        _ ≤ ∑ _x : Fin (2 * n), Real.exp (-(((n : ℝ) ^ ((1 : ℝ) / (3 * (k : ℝ))) - 1) / 6)) :=
            sum_le_sum fun x _ ↦ hbadDeg_le x
        _ = 2 * (n : ℝ) * Real.exp (-(((n : ℝ) ^ ((1 : ℝ) / (3 * (k : ℝ))) - 1) / 6)) := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
        _ < 1 / 2 := hexp
    have hunion_le : ∑ A ∈ allBad, Finset.bernoulliWeight p U A ≤
        (∑ A ∈ (univ : Finset (Fin (2 * n))).biUnion badDeg, Finset.bernoulliWeight p U A) +
          ∑ A ∈ badCyc, Finset.bernoulliWeight p U A := by
      have h := sum_union_inter (s₁ := (univ : Finset (Fin (2 * n))).biUnion badDeg)
        (s₂ := badCyc) (f := Finset.bernoulliWeight p U)
      have hinter_nn : 0 ≤ ∑ A ∈ ((univ : Finset (Fin (2 * n))).biUnion badDeg) ∩ badCyc,
          Finset.bernoulliWeight p U A :=
        sum_nonneg fun A _ ↦ Finset.bernoulliWeight_nonneg hp₀ hp₁ U A
      linarith
    linarith
  have hsum_ind_lt : ∑ A ∈ U.powerset,
      Finset.bernoulliWeight p U A * (if A ∈ allBad then (1 : ℝ) else 0) < 1 := by
    have h1 : ∑ A ∈ U.powerset,
        Finset.bernoulliWeight p U A * (if A ∈ allBad then (1 : ℝ) else 0) =
          ∑ A ∈ allBad, Finset.bernoulliWeight p U A := by
      have h2 : ∀ A ∈ U.powerset,
          Finset.bernoulliWeight p U A * (if A ∈ allBad then (1 : ℝ) else 0) =
            if A ∈ allBad then Finset.bernoulliWeight p U A else 0 := fun A _ ↦ by
        split_ifs <;> ring
      rw [sum_congr rfl h2, ← sum_filter, filter_mem_eq_inter,
        inter_eq_right.mpr (union_subset (biUnion_subset.mpr fun _ _ ↦ filter_subset _ _)
          (filter_subset _ _))]
    linarith
  obtain ⟨A₀, hA₀U, hA₀_not_bad⟩ :=
    Finset.exists_mem_powerset_lt_of_sum_bernoulliWeight_lt hp₀ hp₁ U hsum_ind_lt
  have hA₀_out : A₀ ∉ allBad := fun hmem ↦ by
    simp [hmem] at hA₀_not_bad
  have hA₀_deg : ∀ x : Fin (2 * n), d < #(A₀ ∩ row x) := fun x ↦ by
    by_contra! hle
    exact hA₀_out (mem_union_left _ (mem_biUnion.mpr
      ⟨x, mem_univ x, mem_filter.mpr ⟨hA₀U, hle⟩⟩))
  have hA₀_cyc : #(Cyc.filter fun C ↦ C ⊆ A₀) < n := by
    by_contra! hge
    exact hA₀_out (mem_union_right _ (mem_filter.mpr ⟨hA₀U, hge⟩))
  let delE : Finset (Fin (2 * n) × Fin n) :=
    (Cyc.filter fun C ↦ C ⊆ A₀).biUnion fun C ↦
      if h : C.Nonempty then {h.choose} else ∅
  have hdelE_card : #delE < n := by
    have hle : #delE ≤ #(Cyc.filter fun C ↦ C ⊆ A₀) := by
      refine card_biUnion_le.trans ?_
      calc ∑ C ∈ Cyc.filter (fun C ↦ C ⊆ A₀), #(if h : C.Nonempty then {h.choose} else ∅)
          ≤ ∑ _C ∈ Cyc.filter (fun C ↦ C ⊆ A₀), 1 := sum_le_sum fun C _ ↦ by
            split_ifs <;> simp
        _ = #(Cyc.filter fun C ↦ C ⊆ A₀) := by simp
    omega
  let A' : Finset (Fin (2 * n) × Fin n) := A₀ \ delE
  have hA'_no_cyc : ∀ C ∈ Cyc, ¬ (C ⊆ A') := fun C hC hCA' ↦ by
    have hCA₀ : C ⊆ A₀ := hCA'.trans sdiff_subset
    have hC_filt : C ∈ Cyc.filter (fun C ↦ C ⊆ A₀) := mem_filter.mpr ⟨hC, hCA₀⟩
    have hC_ne : C.Nonempty :=
      card_pos.mp (by have := (card_le_two_mul_of_mem_allBipCycleSets hC).1; omega)
    have hch_mem : hC_ne.choose ∈ delE :=
      mem_biUnion.mpr ⟨C, hC_filt, by simp [hC_ne]⟩
    exact (mem_sdiff.mp (hCA' hC_ne.choose_spec)).2 hch_mem
  let badLeft : Finset (Fin (2 * n)) := univ.filter fun x ↦ #(A' ∩ row x) ≤ d
  have hbadLeft_card : #badLeft ≤ n - 1 := by
    have hex_del : ∀ x ∈ badLeft, ∃ y : Fin n, (x, y) ∈ delE := fun x hx ↦ by
      have hle_d : #(A' ∩ row x) ≤ d := (mem_filter.mp hx).2
      have hgt_d : d < #(A₀ ∩ row x) := hA₀_deg x
      have hnot_sub : ¬ (A₀ ∩ row x ⊆ A' ∩ row x) :=
        fun hsub ↦ absurd (card_le_card hsub) (by omega)
      obtain ⟨p, hp₀, hp'⟩ := not_subset.mp hnot_sub
      rcases mem_inter.mp hp₀ with ⟨hpA₀, hprow⟩
      rcases mem_image.mp hprow with ⟨y, -, rfl⟩
      refine ⟨y, ?_⟩
      by_contra hndel
      exact hp' (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hpA₀, hndel⟩, hprow⟩)
    choose yOf hyOf using hex_del
    have hinj : ∀ x₁ (hx₁ : x₁ ∈ badLeft) x₂ (hx₂ : x₂ ∈ badLeft),
        (x₁, yOf x₁ hx₁) = (x₂, yOf x₂ hx₂) → x₁ = x₂ :=
      fun _ _ _ _ hEq ↦ (Prod.mk.inj hEq).1
    have hle_del : #badLeft ≤ #delE :=
      card_le_card_of_injOn
        (fun x ↦ if hx : x ∈ badLeft then (x, yOf x hx) else (⟨0, by omega⟩, ⟨0, by omega⟩))
        (fun x hx ↦ by rw [mem_coe] at hx; dsimp only; split_ifs; exact hyOf x hx)
        (fun x₁ hx₁ x₂ hx₂ hEq ↦ by
          rw [mem_coe] at hx₁ hx₂
          dsimp only at hEq
          split_ifs at hEq
          exact hinj x₁ hx₁ x₂ hx₂ hEq)
    have hdelE_le : #delE ≤ n - 1 := by omega
    exact hle_del.trans hdelE_le
  have hgood_card : n ≤ #(univ \ badLeft) := by
    rw [card_sdiff_of_subset (subset_univ badLeft), card_univ, Fintype.card_fin]
    omega
  obtain ⟨L, hL_sub, hL_card⟩ := exists_subset_card_eq hgood_card
  let eL : Fin n ≃ L := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hL_card])).symm
  let e : Fin n → Finset (Fin n) := fun y ↦ univ.filter fun i : Fin n ↦ ((eL i).1, y) ∈ A'
  let H : Hypergraph (Fin n) :=
    { vertexSet := Set.univ
      edgeSet := {s : Set (Fin n) | ∃ y : Fin n, 2 ≤ #(e y) ∧ s = (e y : Set (Fin n))}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ _ _ ↦ Set.mem_univ _ }
  refine ⟨e, H, rfl, ?_, fun y₁ y₂ hy₁ hEq ↦ ?_, fun i ↦ ?_⟩
  · rw [Hypergraph.le_egirth]
    intro v w hw
    by_contra! hlt
    set ℓ : ℕ := w.length
    have hℓ_le : ℓ ≤ k := by omega
    rw [Hypergraph.Walk.isCycle_iff] at hw
    rcases hw with ⟨hℓ2, hnodup_v, hnodup_e⟩
    have hlen_vt : w.vertices.tail.length = ℓ := by
      rw [List.length_tail, w.length_vertices]; omega
    have hlen_ed : w.edges.length = ℓ := w.length_edges
    have hget_end : ∀ {x y : Fin n} (p : H.Walk x y), p.getVert p.length = y := by
      intro x y p
      induction p with
      | nil _ => rfl
      | cons _ _ _ _ _ _ ih => simpa using ih
    have hget_tail : ∀ {x y : Fin n} (p : H.Walk x y) {j : ℕ} (hj : j < p.length),
        p.vertices.tail[j]'(by rw [List.length_tail, p.length_vertices]; omega) =
          p.getVert (j + 1) := by
      intro x y p
      induction p with
      | nil _ => intro j hj; simp at hj
      | cons _ _ _ _ _ p ih =>
        intro j hj
        cases j with
        | zero => cases p <;> rfl
        | succ j =>
          cases p with
          | nil _ => simp at hj
          | cons _ _ _ _ _ _ => exact ih (Nat.lt_of_succ_lt_succ hj)
    have hget_eq_tail : ∀ m : Fin ℓ,
        w.getVert m.1 = w.vertices.tail[(m.1 + ℓ - 1) % ℓ]'(by
          rw [hlen_vt]; exact Nat.mod_lt _ (by omega)) := fun m ↦ by
      rcases Nat.eq_zero_or_pos m.1 with hm0 | hmpos
      · have hmod : (m.1 + ℓ - 1) % ℓ = ℓ - 1 := by
          rw [hm0, zero_add, Nat.mod_eq_of_lt (by omega)]
        have htail : w.vertices.tail[(m.1 + ℓ - 1) % ℓ]'(by
            rw [hlen_vt]; exact Nat.mod_lt _ (by omega)) =
            w.vertices.tail[ℓ - 1]'(by rw [hlen_vt]; omega) := by congr 1
        rw [htail, hget_tail w (by omega), show ℓ - 1 + 1 = w.length by omega,
          hget_end w, hm0, w.getVert_zero]
      · have hmod : (m.1 + ℓ - 1) % ℓ = m.1 - 1 := by
          rw [show m.1 + ℓ - 1 = (m.1 - 1) + ℓ by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        have htail : w.vertices.tail[(m.1 + ℓ - 1) % ℓ]'(by
            rw [hlen_vt]; exact Nat.mod_lt _ (by omega)) =
            w.vertices.tail[m.1 - 1]'(by rw [hlen_vt]; omega) := by congr 1
        rw [htail, hget_tail w (by omega), show m.1 - 1 + 1 = m.1 by omega]
    let vx : Fin ℓ ↪ Fin n :=
      ⟨fun m ↦ w.getVert m.1, fun m₁ m₂ hEq ↦ by
        dsimp only at hEq
        rw [hget_eq_tail m₁, hget_eq_tail m₂] at hEq
        have hidx : (⟨(m₁.1 + ℓ - 1) % ℓ, by rw [hlen_vt]; exact Nat.mod_lt _ (by omega)⟩ :
            Fin w.vertices.tail.length) =
            ⟨(m₂.1 + ℓ - 1) % ℓ, by rw [hlen_vt]; exact Nat.mod_lt _ (by omega)⟩ :=
          (List.nodup_iff_injective_getElem.mp hnodup_v) hEq
        have hfin : (m₁.1 + ℓ - 1) % ℓ = (m₂.1 + ℓ - 1) % ℓ := congrArg Fin.val hidx
        have hm₁ : m₁.1 < ℓ := m₁.2
        have hm₂ : m₂.1 < ℓ := m₂.2
        by_cases h1 : m₁.1 = 0 <;> by_cases h2 : m₂.1 = 0
        · exact Fin.ext (by omega)
        · have r1 : (m₁.1 + ℓ - 1) % ℓ = ℓ - 1 := by
            rw [h1, zero_add, Nat.mod_eq_of_lt (by omega)]
          have r2 : (m₂.1 + ℓ - 1) % ℓ = m₂.1 - 1 := by
            rw [show m₂.1 + ℓ - 1 = (m₂.1 - 1) + ℓ by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [r1, r2] at hfin; omega
        · have r1 : (m₁.1 + ℓ - 1) % ℓ = m₁.1 - 1 := by
            rw [show m₁.1 + ℓ - 1 = (m₁.1 - 1) + ℓ by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          have r2 : (m₂.1 + ℓ - 1) % ℓ = ℓ - 1 := by
            rw [h2, zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [r1, r2] at hfin; omega
        · have r1 : (m₁.1 + ℓ - 1) % ℓ = m₁.1 - 1 := by
            rw [show m₁.1 + ℓ - 1 = (m₁.1 - 1) + ℓ by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          have r2 : (m₂.1 + ℓ - 1) % ℓ = m₂.1 - 1 := by
            rw [show m₂.1 + ℓ - 1 = (m₂.1 - 1) + ℓ by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [r1, r2] at hfin; exact Fin.ext (by omega)⟩
    let fe : Fin ℓ → Set (Fin n) := fun m ↦ w.edges[m.1]'(by omega)
    have hfe_inj : Function.Injective fe := fun m₁ m₂ hEq ↦ by
      have hidx : (⟨m₁.1, by omega⟩ : Fin w.edges.length) = ⟨m₂.1, by omega⟩ :=
        (List.nodup_iff_injective_getElem.mp hnodup_e :
          Function.Injective fun idx : Fin w.edges.length ↦ w.edges[idx]) hEq
      exact Fin.ext (congrArg (Fin.val (n := w.edges.length)) hidx)
    have hfe_mem : ∀ m : Fin ℓ, ∃ y : Fin n, 2 ≤ #(e y) ∧ fe m = (e y : Set (Fin n)) := fun m ↦
      w.mem_edgeSet_of_mem_edges (List.getElem_mem _)
    choose vy _ hvy_eq using hfe_mem
    have hvy_inj : Function.Injective vy := fun m₁ m₂ hEq ↦
      hfe_inj ((hvy_eq m₁).trans (hEq ▸ (hvy_eq m₂).symm))
    let xEmb : Fin ℓ ↪ Fin (2 * n) :=
      vx.trans (eL.toEmbedding.trans (Function.Embedding.subtype _))
    let yEmb : Fin ℓ ↪ Fin n := ⟨vy, hvy_inj⟩
    have hℓ2' : 2 ≤ ℓ := hℓ2
    have hC_mem : bipCycleEdgeSet n ℓ hℓ2 (xEmb, yEmb) ∈ Cyc :=
      mem_biUnion.mpr ⟨ℓ, mem_Icc.mpr ⟨hℓ2, hℓ_le⟩, by
        split_ifs; exact mem_image_of_mem _ (mem_univ _)⟩
    apply hA'_no_cyc (bipCycleEdgeSet n ℓ hℓ2 (xEmb, yEmb)) hC_mem
    intro q hq
    rcases mem_biUnion.mp hq with ⟨m, -, hqm⟩
    have hv_next : vx ⟨(m.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ = w.getVert (m.1 + 1) := by
      change w.getVert ((m.1 + 1) % ℓ) = w.getVert (m.1 + 1)
      by_cases htop : m.1 + 1 = ℓ
      · have hmod : (m.1 + 1) % ℓ = 0 := by rw [htop, Nat.mod_self]
        rw [hmod, w.getVert_zero, htop, show ℓ = w.length from rfl, hget_end w]
      · rw [Nat.mod_eq_of_lt (by omega : m.1 + 1 < ℓ)]
    have walk_edge_mem : ∀ {u₁ u₂ : Fin n} (p : H.Walk u₁ u₂) {j : ℕ} (hj : j < p.length),
        p.getVert j ∈ p.edges[j]'(by rw [p.length_edges]; exact hj) ∧
        p.getVert (j + 1) ∈ p.edges[j]'(by rw [p.length_edges]; exact hj) := by
      intro u₁ u₂ p
      induction p with
      | nil _ => intro j hj; simp at hj
      | cons e _ ha hb _ p ih =>
        intro j hj
        cases j with
        | zero => exact ⟨ha, by simpa using hb⟩
        | succ j => exact ih (Nat.lt_of_succ_lt_succ hj)
    have hmem0 : w.getVert m.1 ∈ fe m := (walk_edge_mem w m.2).1
    have hmem1 : w.getVert (m.1 + 1) ∈ fe m := (walk_edge_mem w m.2).2
    rw [hvy_eq m, Finset.mem_coe, mem_filter] at hmem0 hmem1
    simp only [mem_insert, mem_singleton] at hqm
    rcases hqm with rfl | rfl
    · exact hmem0.2
    · have h1 := hmem1.2
      rw [← hv_next] at h1
      exact h1
  · by_contra hy_ne
    rcases one_lt_card_iff.mp (by omega : 1 < #(e y₁)) with ⟨i₁, i₂, hi₁, hi₂, hi12⟩
    have hi₁' : i₁ ∈ e y₂ := hEq ▸ hi₁
    have hi₂' : i₂ ∈ e y₂ := hEq ▸ hi₂
    let xEmb : Fin 2 ↪ Fin (2 * n) :=
      ⟨![(eL i₁).1, (eL i₂).1], fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> dsimp at hab <;>
          first | rfl | exact absurd (eL.injective (Subtype.ext hab)) hi12 |
            exact absurd (eL.injective (Subtype.ext hab)).symm hi12⟩
    let yEmb : Fin 2 ↪ Fin n :=
      ⟨![y₁, y₂], fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> dsimp at hab <;>
          first | rfl | exact absurd hab hy_ne | exact absurd hab.symm hy_ne⟩
    have hC_mem : bipCycleEdgeSet n 2 le_rfl (xEmb, yEmb) ∈ Cyc :=
      mem_biUnion.mpr ⟨2, mem_Icc.mpr ⟨le_rfl, by omega⟩, by
        simp only [le_rfl, ↓reduceDIte]; exact mem_image_of_mem _ (mem_univ _)⟩
    apply hA'_no_cyc (bipCycleEdgeSet n 2 le_rfl (xEmb, yEmb)) hC_mem
    intro q hq
    rcases mem_biUnion.mp hq with ⟨m, -, hqm⟩
    simp only [mem_insert, mem_singleton] at hqm
    fin_cases m <;> rcases hqm with rfl | rfl
    · exact (mem_filter.mp hi₁).2
    · exact (mem_filter.mp hi₂).2
    · exact (mem_filter.mp hi₂').2
    · exact (mem_filter.mp hi₁').2
  · have hx_good : (eL i).1 ∈ univ \ badLeft := hL_sub (eL i).2
    have hnot_bad : (eL i).1 ∉ badLeft := (mem_sdiff.mp hx_good).2
    have hgt_d : d < #(A' ∩ row (eL i).1) := by
      by_contra! hle
      exact hnot_bad (mem_filter.mpr ⟨mem_univ _, hle⟩)
    have hbij : #(univ.filter fun y : Fin n ↦ i ∈ e y) = #(A' ∩ row (eL i).1) := by
      refine card_bij (fun y _ ↦ ((eL i).1, y)) ?_ ?_ ?_
      · intro y hy
        have hmem : ((eL i).1, y) ∈ A' := (mem_filter.mp (mem_filter.mp hy).2).2
        exact mem_inter.mpr ⟨hmem, mem_image_of_mem _ (mem_univ y)⟩
      · intro _ _ _ _ hEq; exact (Prod.mk.inj hEq).2
      · intro p hp
        rcases mem_inter.mp hp with ⟨hpA', hprow⟩
        rcases mem_image.mp hprow with ⟨y, -, rfl⟩
        exact ⟨y, mem_filter.mpr ⟨mem_univ y, mem_filter.mpr ⟨mem_univ i, hpA'⟩⟩, rfl⟩
    omega

end BipartiteHighGirth

/-! ### 2. Hypergraph-to-Graph Blowup Reduction and Theorem 3 (Part 1) -/

section GeneralUpperBound

private lemma nat_choose_le_pow_self (m k : ℕ) : m.choose k ≤ m ^ k := by
  induction m generalizing k with
  | zero => cases k <;> simp
  | succ m ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.choose_succ_succ]
      calc m.choose k + m.choose (k + 1)
          ≤ m ^ k + m ^ (k + 1) := Nat.add_le_add (ih k) (ih (k + 1))
        _ = m ^ k * (m + 1) := by rw [pow_succ, mul_add, mul_one, add_comm]
        _ ≤ (m + 1) ^ k * (m + 1) :=
            Nat.mul_le_mul_right (m + 1) (Nat.pow_le_pow_left (Nat.le_succ m) k)
        _ = (m + 1) ^ (k + 1) := (pow_succ (m + 1) k).symm

private lemma card_filter_exists_forall_ne_le {α W : Type*} [Fintype α] [DecidableEq α]
    [Fintype W] [DecidableEq W] (S : Finset α) :
    #{f : α → W | ∃ w : W, ∀ x ∈ S, f x ≠ w} ≤
      Fintype.card W *
        ((Fintype.card W - 1) ^ #S * (Fintype.card W) ^ (Fintype.card α - #S)) := by
  let block : W → Finset (α → W) := fun w ↦
    Fintype.piFinset fun x : α ↦ if x ∈ S then univ.erase w else univ
  have hsub : univ.filter (fun f : α → W ↦ ∃ w : W, ∀ x ∈ S, f x ≠ w) ⊆
      univ.biUnion block := by
    intro f hf
    rcases (mem_filter.mp hf).2 with ⟨w, hw⟩
    refine mem_biUnion.mpr ⟨w, mem_univ w, Fintype.mem_piFinset.mpr fun x ↦ ?_⟩
    split_ifs with hx
    · exact mem_erase.mpr ⟨hw x hx, mem_univ _⟩
    · exact mem_univ _
  have hblock_card : ∀ w : W,
      #(block w) = (Fintype.card W - 1) ^ #S * (Fintype.card W) ^ (Fintype.card α - #S) := by
    intro w
    dsimp [block]
    rw [Fintype.card_piFinset]
    have hite : ∀ x : α, #(if x ∈ S then (univ : Finset W).erase w else univ) =
        if x ∈ S then Fintype.card W - 1 else Fintype.card W := fun x ↦ by
      split_ifs
      · rw [card_erase_of_mem (mem_univ w), card_univ]
      · rw [card_univ]
    simp_rw [hite]
    rw [prod_ite, filter_mem_eq_inter, univ_inter, prod_const, prod_const]
    have hnot : #(univ.filter (fun x : α ↦ x ∉ S)) = Fintype.card α - #S := by
      have heq : univ.filter (fun x : α ↦ x ∉ S) = univ \ S := by ext x; simp
      rw [heq, card_sdiff_of_subset (subset_univ S), card_univ]
    rw [hnot]
  calc #{f : α → W | ∃ w : W, ∀ x ∈ S, f x ≠ w}
      ≤ #(univ.biUnion block) := card_le_card hsub
    _ ≤ ∑ w : W, #(block w) := card_biUnion_le
    _ = ∑ _w : W, ((Fintype.card W - 1) ^ #S * (Fintype.card W) ^ (Fintype.card α - #S)) :=
        sum_congr rfl fun w _ ↦ hblock_card w
    _ = Fintype.card W *
          ((Fintype.card W - 1) ^ #S * (Fintype.card W) ^ (Fintype.card α - #S)) := by
        rw [sum_const, card_univ, smul_eq_mul]

private def hyperedgeBlowupGraph {W : Type v} {n : ℕ} (e : Fin n → Finset (Fin n))
    (F : SimpleGraph W) (χ : ∀ y : Fin n, ↥(e y) → W) : SimpleGraph (Fin n) where
  Adj x₁ x₂ :=
    x₁ ≠ x₂ ∧ ∃ (y : Fin n) (h₁ : x₁ ∈ e y) (h₂ : x₂ ∈ e y),
      F.Adj (χ y ⟨x₁, h₁⟩) (χ y ⟨x₂, h₂⟩)
  symm := ⟨fun _ _ ⟨hne, y, h₁, h₂, hadj⟩ ↦ ⟨hne.symm, y, h₂, h₁, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma hyperedgeBlowupGraph_free_of_isVertexConnected_two {W₁ : Type u} [Fintype W₁]
    {G : SimpleGraph W₁} (hG : G.IsVertexConnected 2) {W₂ : Type v} {F : SimpleGraph W₂}
    (hF : IsHomFree F G) {n : ℕ} {e : Fin n → Finset (Fin n)} {H : Hypergraph (Fin n)}
    (hH_edges : H.edgeSet =
      {s : Set (Fin n) | ∃ y : Fin n, 2 ≤ #(e y) ∧ s = (e y : Set (Fin n))})
    (hgirth : ((Fintype.card W₁ + 1 : ℕ) : ℕ∞) ≤ H.egirth)
    (hinj_e : ∀ y₁ y₂ : Fin n, 2 ≤ #(e y₁) → e y₁ = e y₂ → y₁ = y₂)
    (χ : ∀ y : Fin n, ↥(e y) → W₂) :
    G.Free (hyperedgeBlowupGraph e F χ) := by
  rintro ⟨ψ⟩
  have hcov : ∀ ⦃u v : Fin n⦄, (hyperedgeBlowupGraph e F χ).Adj u v →
      ∃ s ∈ H.edgeSet, u ∈ s ∧ v ∈ s := by
    rintro u v ⟨huv, y, hu, hv, -⟩
    have h2 : 2 ≤ #(e y) := by
      rw [← card_pair huv]
      exact card_le_card (insert_subset hu (singleton_subset_iff.mpr hv))
    exact ⟨(e y : Set (Fin n)), hH_edges ▸ ⟨y, h2, rfl⟩, hu, hv⟩
  obtain ⟨s, hsH, hrange⟩ :=
    exists_mem_edgeSet_range_subset_of_isVertexConnected_two hgirth hcov hG le_rfl ψ
  rw [hH_edges] at hsH
  rcases hsH with ⟨y, -, rfl⟩
  have hψ_mem : ∀ w : W₁, ψ w ∈ e y := fun w ↦ hrange ⟨w, rfl⟩
  refine (isHomFree_iff_isEmpty_hom.mp hF).false
    ⟨fun w ↦ χ y ⟨ψ w, hψ_mem w⟩, fun {u w} huw ↦ ?_⟩
  obtain ⟨-, y', hu', hw', hadj'⟩ := ψ.toHom.map_adj huw
  by_cases hyy' : y = y'
  · subst hyy'
    exact hadj'
  · have h3 : (3 : ℕ∞) ≤ H.egirth := by
      have hcard3 : (3 : ℕ∞) ≤ ((Fintype.card W₁ + 1 : ℕ) : ℕ∞) := by
        have hlt := (SimpleGraph.isVertexConnected_two_iff.mp hG).1
        rw [ENat.card_eq_coe_fintype_card] at hlt
        exact hlt.trans (by exact_mod_cast Nat.le_succ (Fintype.card W₁))
      exact hcard3.trans hgirth
    have hlin := Hypergraph.three_le_egirth_iff_isLinear.mp h3
    have h2_y : 2 ≤ #(e y) := by
      rw [← card_pair (ψ.injective.ne (G.ne_of_adj huw))]
      exact card_le_card (insert_subset (hψ_mem u) (singleton_subset_iff.mpr (hψ_mem w)))
    have h2_y' : 2 ≤ #(e y') := by
      rw [← card_pair (ψ.injective.ne (G.ne_of_adj huw))]
      exact card_le_card (insert_subset hu' (singleton_subset_iff.mpr hw'))
    have hne_set : (e y : Set (Fin n)) ≠ (e y' : Set (Fin n)) := fun hEq ↦
      hyy' (hinj_e y y' h2_y (Finset.coe_injective hEq))
    exact absurd (hlin.inter_subsingleton (hH_edges ▸ ⟨y, h2_y, rfl⟩)
      (hH_edges ▸ ⟨y', h2_y', rfl⟩) hne_set ⟨hψ_mem u, hu'⟩ ⟨hψ_mem w, hw'⟩)
      (ψ.injective.ne (G.ne_of_adj huw))

/-- Hypergraph-to-graph random blowup upper bound: if `H` has extended Berge girth at least
`Fintype.card W₁ + 1`, minimum vertex degree at least `d`, and `N ≤ n` satisfies
`N * log n + n * log (Fintype.card W₂) < d * N / Fintype.card W₂`, then `erdosRogers F G n < N`. -/
private lemma erdosRogers_lt_of_egirth_degree_hypergraph {W₁ : Type u} [Fintype W₁]
    {G : SimpleGraph W₁} (hG : G.IsVertexConnected 2) {W₂ : Type v} [Fintype W₂]
    {F : SimpleGraph W₂} (hF : IsHomFree F G) (hF_edge : F.edgeSet.Nonempty)
    {n d N : ℕ} (hn1 : 1 ≤ n) (hNn : N ≤ n)
    {e : Fin n → Finset (Fin n)} {H : Hypergraph (Fin n)}
    (hH_edges : H.edgeSet =
      {s : Set (Fin n) | ∃ y : Fin n, 2 ≤ #(e y) ∧ s = (e y : Set (Fin n))})
    (hgirth : ((Fintype.card W₁ + 1 : ℕ) : ℕ∞) ≤ H.egirth)
    (hinj_e : ∀ y₁ y₂ : Fin n, 2 ≤ #(e y₁) → e y₁ = e y₂ → y₁ = y₂)
    (hdeg : ∀ i : Fin n, d ≤ #(univ.filter fun y : Fin n ↦ i ∈ e y))
    (hN_bound : (N : ℝ) * Real.log (n : ℝ) + (n : ℝ) * Real.log (Fintype.card W₂ : ℝ) <
      (d : ℝ) * (N : ℝ) / (Fintype.card W₂ : ℝ)) :
    erdosRogers F G n < N := by
  classical
  obtain ⟨e₀, he₀⟩ := hF_edge
  have hW₂_two : ∃ u₀ v₀ : W₂, u₀ ≠ v₀ := by
    induction e₀ using Sym2.ind with
    | _ u₀ v₀ =>
      have hadj : F.Adj u₀ v₀ := by simpa using he₀
      exact ⟨u₀, v₀, F.ne_of_adj hadj⟩
  obtain ⟨u₀, v₀, huv₀⟩ := hW₂_two
  have : Nonempty W₂ := ⟨u₀⟩
  set t : ℕ := Fintype.card W₂
  have ht2 : 2 ≤ t := Fintype.one_lt_card_iff.mpr ⟨u₀, v₀, huv₀⟩
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hN_pos : 1 ≤ N := by
    by_contra! h0
    have hN0 : N = 0 := by omega
    rw [hN0, Nat.cast_zero, zero_mul, zero_add, mul_zero, zero_div] at hN_bound
    have hlog_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    nlinarith
  set S : ℕ := ∑ y : Fin n, #(e y)
  let Ω := ∀ y : Fin n, ↥(e y) → W₂
  have hcard_Ω : Fintype.card Ω = t ^ S := by
    simp only [Ω, Fintype.card_pi, prod_const, card_univ, Fintype.card_coe, S]
    rw [Finset.prod_pow_eq_pow_sum]
  let badFor : Finset (Fin n) → Finset Ω := fun Z ↦
    univ.filter fun χ : Ω ↦ F.Free ((hyperedgeBlowupGraph e F χ).induce (Z : Set (Fin n)))
  have hbad_card : ∀ Z ∈ (univ : Finset (Fin n)).powersetCard N,
      #(badFor Z) ≤ t ^ n * (t - 1) ^ (d * N) * t ^ (S - d * N) := by
    intro Z hZ
    have hZ_card : #Z = N := (mem_powersetCard.mp hZ).2
    let Zy : ∀ y : Fin n, Finset ↥(e y) := fun y ↦ univ.filter fun x : ↥(e y) ↦ x.1 ∈ Z
    have hsum_Zy : d * N ≤ ∑ y : Fin n, #(Zy y) := by
      have h1 : ∀ y : Fin n, #(Zy y) = ∑ x ∈ Z, if x ∈ e y then 1 else 0 := fun y ↦ by
        have hbij : #(Zy y) = #(Z.filter fun x : Fin n ↦ x ∈ e y) := by
          refine card_bij (fun x _ ↦ x.1)
            (fun x hx ↦ mem_filter.mpr ⟨(mem_filter.mp hx).2, x.2⟩)
            (fun _ _ _ _ hEq ↦ Subtype.ext hEq) fun x hx ↦ ?_
          rcases mem_filter.mp hx with ⟨hxZ, hxy⟩
          exact ⟨⟨x, hxy⟩, mem_filter.mpr ⟨mem_univ _, hxZ⟩, rfl⟩
        rw [hbij, card_eq_sum_ones, sum_filter]
      simp_rw [h1]
      rw [Finset.sum_comm]
      have hx_ge : ∀ x ∈ Z, d ≤ ∑ y : Fin n, if x ∈ e y then 1 else 0 := fun x _ ↦ by
        rw [← sum_filter, ← card_eq_sum_ones]
        exact hdeg x
      calc d * N = ∑ _x ∈ Z, d := by rw [sum_const, hZ_card, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ Z, ∑ y : Fin n, if x ∈ e y then 1 else 0 := sum_le_sum hx_ge
    have hZy_le : ∀ y : Fin n, #(Zy y) ≤ #(e y) := fun y ↦
      (card_le_card (subset_univ _)).trans_eq (by simp)
    have hdN_le_S : d * N ≤ S := hsum_Zy.trans (sum_le_sum fun y _ ↦ hZy_le y)
    have hsum_compl : ∑ y : Fin n, (#(e y) - #(Zy y)) = S - ∑ y : Fin n, #(Zy y) := by
      have hadd : (∑ y : Fin n, (#(e y) - #(Zy y))) + ∑ y : Fin n, #(Zy y) = S := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun y _ ↦ Nat.sub_add_cancel (hZy_le y)
      omega
    let localBad : ∀ y : Fin n, Finset (↥(e y) → W₂) := fun y ↦
      univ.filter fun f : ↥(e y) → W₂ ↦ ∃ w : W₂, ∀ x ∈ Zy y, f x ≠ w
    have hsub_pi : badFor Z ⊆ Fintype.piFinset localBad := by
      intro χ hχ
      have hfree : F.Free ((hyperedgeBlowupGraph e F χ).induce (Z : Set (Fin n))) :=
        (mem_filter.mp hχ).2
      refine Fintype.mem_piFinset.mpr fun y ↦ mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_contra hsurj; push Not at hsurj
      choose g hg_mem hg_col using hsurj
      let gZ : W₂ → (Z : Set (Fin n)) := fun w ↦ ⟨(g w).1, (mem_filter.mp (hg_mem w)).2⟩
      have hgZ_inj : Function.Injective gZ := fun w₁ w₂ hEq ↦ by
        have hg_eq : g w₁ = g w₂ := Subtype.ext (Subtype.mk.inj hEq)
        rw [← hg_col w₁, ← hg_col w₂, hg_eq]
      apply hfree
      refine ⟨⟨⟨gZ, fun {w₁ w₂} hadj ↦ ?_⟩, hgZ_inj⟩⟩
      have hg_ne : (gZ w₁).1 ≠ (gZ w₂).1 := fun hEq ↦ F.ne_of_adj hadj (hgZ_inj (Subtype.ext hEq))
      change (hyperedgeBlowupGraph e F χ).Adj (gZ w₁).1 (gZ w₂).1
      refine ⟨hg_ne, y, (g w₁).2, (g w₂).2, ?_⟩
      change F.Adj (χ y (g w₁)) (χ y (g w₂))
      rw [hg_col w₁, hg_col w₂]; exact hadj
    set M := ∑ y : Fin n, #(Zy y)
    have hpow_shift : (t - 1) ^ M * t ^ (S - M) ≤ (t - 1) ^ (d * N) * t ^ (S - d * N) := by
      have hM_le_S : M ≤ S := sum_le_sum fun y _ ↦ hZy_le y
      have hdecomp : M = d * N + (M - d * N) := (Nat.add_sub_of_le hsum_Zy).symm
      have hpow1 : (t - 1) ^ M = (t - 1) ^ (d * N) * (t - 1) ^ (M - d * N) := by
        rw [← pow_add, ← hdecomp]
      have hS_decomp : S - d * N = (M - d * N) + (S - M) := by omega
      calc (t - 1) ^ M * t ^ (S - M)
          = ((t - 1) ^ (d * N) * (t - 1) ^ (M - d * N)) * t ^ (S - M) := by rw [hpow1]
        _ = (t - 1) ^ (d * N) * ((t - 1) ^ (M - d * N) * t ^ (S - M)) := by ring
        _ ≤ (t - 1) ^ (d * N) * (t ^ (M - d * N) * t ^ (S - M)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
              (Nat.pow_le_pow_left (by omega : t - 1 ≤ t) _))
        _ = (t - 1) ^ (d * N) * t ^ (S - d * N) := by
            rw [hS_decomp, pow_add]
    calc #(badFor Z)
        ≤ #(Fintype.piFinset localBad) := card_le_card hsub_pi
      _ = ∏ y : Fin n, #(localBad y) := Fintype.card_piFinset localBad
      _ ≤ ∏ y : Fin n, (t * ((t - 1) ^ #(Zy y) * t ^ (#(e y) - #(Zy y)))) := by
          refine Finset.prod_le_prod fun y _ ↦ ?_
          simpa [localBad, t, Fintype.card_coe] using
            card_filter_exists_forall_ne_le (W := W₂) (Zy y)
      _ = (∏ _y : Fin n, t) *
            ((∏ y : Fin n, (t - 1) ^ #(Zy y)) * (∏ y : Fin n, t ^ (#(e y) - #(Zy y)))) := by
          rw [prod_mul_distrib, prod_mul_distrib]
      _ = t ^ n * ((t - 1) ^ M * t ^ (S - M)) := by
          rw [prod_const, card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum,
            Finset.prod_pow_eq_pow_sum, hsum_compl]
      _ ≤ t ^ n * ((t - 1) ^ (d * N) * t ^ (S - d * N)) :=
          Nat.mul_le_mul_left _ hpow_shift
      _ = t ^ n * (t - 1) ^ (d * N) * t ^ (S - d * N) := by ring
  let allBad : Finset Ω := ((univ : Finset (Fin n)).powersetCard N).biUnion badFor
  have hallBad_lt : #allBad < #(univ : Finset Ω) := by
    have hstrict : n.choose N * (t ^ n * (t - 1) ^ (d * N)) < t ^ (d * N) := by
      have hreal : ((n.choose N * (t ^ n * (t - 1) ^ (d * N)) : ℕ) : ℝ) <
          ((t ^ (d * N) : ℕ) : ℝ) := by
        have ht_dN_pos : (0 : ℝ) < (t : ℝ) ^ (d * N) := by positivity
        have hchooseR : (n.choose N : ℝ) ≤ (n : ℝ) ^ N := by
          exact_mod_cast nat_choose_le_pow_self n N
        have hbase_exp : (((t - 1 : ℕ) : ℝ) / (t : ℝ)) ≤ Real.exp (-(1 / (t : ℝ))) := by
          have ht_sub : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
          rw [ht_sub, sub_div, div_self ht_pos.ne']
          linarith [Real.add_one_le_exp (-(1 / (t : ℝ)))]
        have hpow_exp : (((t - 1 : ℕ) : ℝ) / (t : ℝ)) ^ (d * N) ≤
            Real.exp (-((d : ℝ) * (N : ℝ) / (t : ℝ))) := by
          calc (((t - 1 : ℕ) : ℝ) / (t : ℝ)) ^ (d * N)
              ≤ (Real.exp (-(1 / (t : ℝ)))) ^ (d * N) :=
                pow_le_pow_left₀ (by positivity) hbase_exp _
            _ = Real.exp (((d * N : ℕ) : ℝ) * (-(1 / (t : ℝ)))) :=
                (Real.exp_nat_mul (-(1 / (t : ℝ))) (d * N)).symm
            _ = Real.exp (-((d : ℝ) * (N : ℝ) / (t : ℝ))) := by
                congr 1; push_cast; ring
        have hnN_exp : (n : ℝ) ^ N * (t : ℝ) ^ n =
            Real.exp ((N : ℝ) * Real.log (n : ℝ) + (n : ℝ) * Real.log (t : ℝ)) := by
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          rw [Real.exp_add, ← Real.rpow_natCast, ← Real.rpow_natCast,
            Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos ht_pos,
            mul_comm (Real.log (n : ℝ)), mul_comm (Real.log (t : ℝ))]
        have hexp_neg : (N : ℝ) * Real.log (n : ℝ) + (n : ℝ) * Real.log (t : ℝ) -
            (d : ℝ) * (N : ℝ) / (t : ℝ) < 0 := by
          dsimp [t] at hN_bound ⊢
          linarith
        have hdiv_lt :
            (n.choose N : ℝ) * ((t : ℝ) ^ n * ((t - 1 : ℕ) : ℝ) ^ (d * N)) /
              (t : ℝ) ^ (d * N) < 1 := by
          calc (n.choose N : ℝ) * ((t : ℝ) ^ n * ((t - 1 : ℕ) : ℝ) ^ (d * N)) /
                (t : ℝ) ^ (d * N)
              = (n.choose N : ℝ) * (t : ℝ) ^ n * (((t - 1 : ℕ) : ℝ) / (t : ℝ)) ^ (d * N) := by
                  rw [div_pow]; ring
            _ ≤ (n : ℝ) ^ N * (t : ℝ) ^ n * Real.exp (-((d : ℝ) * (N : ℝ) / (t : ℝ))) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hchooseR (by positivity))
                    hpow_exp (by positivity) (by positivity)
            _ = Real.exp ((N : ℝ) * Real.log (n : ℝ) + (n : ℝ) * Real.log (t : ℝ) -
                  (d : ℝ) * (N : ℝ) / (t : ℝ)) := by
                  rw [hnN_exp, ← Real.exp_add, sub_eq_add_neg]
            _ < Real.exp 0 := Real.exp_lt_exp.mpr hexp_neg
            _ = 1 := Real.exp_zero
        have hlt_mul := (div_lt_one ht_dN_pos).mp hdiv_lt
        simpa [Nat.cast_mul, Nat.cast_pow] using hlt_mul
      exact_mod_cast hreal
    have hdN_le_S : d * N ≤ S := by
      calc d * N ≤ ∑ _x ∈ (univ : Finset (Fin n)), d := by
            rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
            exact Nat.mul_le_mul_right d hNn
        _ ≤ ∑ i : Fin n, #(univ.filter fun y : Fin n ↦ i ∈ e y) :=
            sum_le_sum fun i _ ↦ hdeg i
        _ = S := by
            simp_rw [card_eq_sum_ones, sum_filter]
            rw [Finset.sum_comm]
            refine sum_congr rfl fun y _ ↦ ?_
            rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← card_eq_sum_ones]
    have hmul_lt := Nat.mul_lt_mul_of_pos_right hstrict
      (Nat.pow_pos (n := S - d * N) (by omega : 0 < t))
    rw [← pow_add, Nat.add_sub_of_le hdN_le_S] at hmul_lt
    rw [card_univ, hcard_Ω]
    calc #allBad
        ≤ ∑ Z ∈ (univ : Finset (Fin n)).powersetCard N, #(badFor Z) := card_biUnion_le
      _ ≤ ∑ _Z ∈ (univ : Finset (Fin n)).powersetCard N,
            (t ^ n * (t - 1) ^ (d * N) * t ^ (S - d * N)) :=
          sum_le_sum fun Z hZ ↦ hbad_card Z hZ
      _ = n.choose N * (t ^ n * (t - 1) ^ (d * N) * t ^ (S - d * N)) := by
          rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
      _ < t ^ S := by simpa [mul_assoc] using hmul_lt
  have hex_good : ∃ χ₀ : Ω, χ₀ ∉ allBad := by
    by_contra hall_in; push Not at hall_in
    have hle : #(univ : Finset Ω) ≤ #allBad := card_le_card fun χ _ ↦ hall_in χ
    omega
  obtain ⟨χ₀, hχ₀⟩ := hex_good
  rw [erdosRogers_lt_iff_card_eq hNn]
  refine ⟨hyperedgeBlowupGraph e F χ₀,
    hyperedgeBlowupGraph_free_of_isVertexConnected_two hG hF hH_edges hgirth hinj_e χ₀,
    fun Z hZ ↦ ?_⟩
  have hZ_mem : Z ∈ (univ : Finset (Fin n)).powersetCard N :=
    mem_powersetCard.mpr ⟨subset_univ Z, hZ⟩
  have hnot_bad : χ₀ ∉ badFor Z := fun hmem ↦ hχ₀ (mem_biUnion.mpr ⟨Z, hZ_mem, hmem⟩)
  by_contra hnc
  exact hnot_bad (mem_filter.mpr ⟨mem_univ χ₀, hnc⟩)

/-- **Theorem 3 (`\label{general}`, Part 1, repaired for `2`-connected $G$)**: for every finite
`2`-vertex-connected graph $G$ on $W_1$ ($k = \mathrm{Nat.card}\, W_1 \ge 3$) and every finite
$\mathrm{hom}(G)$-free graph $F$ on $W_2$ containing at least one edge, setting
$\varepsilon_G = 1 / (3 k) > 0$, we have
$$f_{F, G}(n) = O\bigl(n^{1 - 1 / (3 k)}\bigr)$$
as $n \to \infty$. -/
theorem isBigO_rpow_erdosRogers_of_isVertexConnected_two
    {W₁ : Type u} [Finite W₁] {G : SimpleGraph W₁} (hG : G.IsVertexConnected 2)
    {W₂ : Type v} [Finite W₂] {F : SimpleGraph W₂} (hF : IsHomFree F G)
    (hF_edge : F.edgeSet.Nonempty) :
    (fun n : ℕ ↦ (erdosRogers F G n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) - 1 / (3 * (Nat.card W₁ : ℝ)))) := by
  cases nonempty_fintype W₁
  cases nonempty_fintype W₂
  have hW₂_two : ∃ u₀ v₀ : W₂, u₀ ≠ v₀ := by
    obtain ⟨e₀, he₀⟩ := hF_edge
    induction e₀ using Sym2.ind with
    | _ u₀ v₀ =>
      have hadj : F.Adj u₀ v₀ := by simpa using he₀
      exact ⟨u₀, v₀, F.ne_of_adj hadj⟩
  obtain ⟨u₀, v₀, huv₀⟩ := hW₂_two
  set k : ℕ := Fintype.card W₁
  set t : ℕ := Fintype.card W₂
  have hk3 : 3 ≤ k := by
    have hlt := (SimpleGraph.isVertexConnected_two_iff.mp hG).1
    rw [ENat.card_eq_coe_fintype_card] at hlt
    exact_mod_cast hlt
  have ht2 : 2 ≤ t := Fintype.one_lt_card_iff.mpr ⟨u₀, v₀, huv₀⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hlogt_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
  rw [Asymptotics.isBigO_iff]
  refine ⟨4 * (t : ℝ) * Real.log (t : ℝ) + 1, ?_⟩
  have hlim_d : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / (3 * (k : ℝ)))) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (3 * (k : ℝ)))).comp
      tendsto_natCast_atTop_atTop
  have hev_dlog : ∀ᶠ n : ℕ in atTop,
      4 * (t : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (3 * (k : ℝ))) := by
    have htend0 : Tendsto
        (fun y : ℝ ↦ (4 * (t : ℝ) * (3 * (k : ℝ))) * (y ^ (1 : ℝ) * Real.exp (-1 * y)))
        atTop (nhds 0) := by
      simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 (by norm_num)).const_mul
        (4 * (t : ℝ) * (3 * (k : ℝ)))
    have hlog_tend : Tendsto (fun n : ℕ ↦ (1 / (3 * (k : ℝ))) * Real.log (n : ℝ)) atTop atTop :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
        (by positivity : (0 : ℝ) < 1 / (3 * (k : ℝ)))
    filter_upwards [(htend0.comp hlog_tend).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      Filter.eventually_ge_atTop 2] with n hb hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hexp_eq : Real.exp (-1 * ((1 / (3 * (k : ℝ))) * Real.log (n : ℝ))) =
        ((n : ℝ) ^ ((1 : ℝ) / (3 * (k : ℝ))))⁻¹ := by
      rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_neg]
      congr 1; ring
    dsimp only [Function.comp_def] at hb
    rw [Real.rpow_one, hexp_eq] at hb
    have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / (3 * (k : ℝ))) := Real.rpow_pos_of_pos hn_pos _
    have hmul := mul_lt_mul_of_pos_right hb hrpow_pos
    have hcancel :
        (4 * (t : ℝ) * (3 * (k : ℝ)) *
          (1 / (3 * (k : ℝ)) * Real.log (n : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / (3 * (k : ℝ))))⁻¹)) *
          (n : ℝ) ^ ((1 : ℝ) / (3 * (k : ℝ))) =
        4 * (t : ℝ) * Real.log (n : ℝ) := by
      field_simp [hk_pos.ne', hrpow_pos.ne']
    linarith
  filter_upwards [Filter.eventually_ge_atTop 1, exists_high_egirth_degree_hypergraph hk3,
    hlim_d.eventually_ge_atTop (4 * (t : ℝ) * Real.log (t : ℝ) + 2), hev_dlog] with
      n hn1 hhyp hd_big hdlog
  dsimp only at hhyp
  rcases hhyp with ⟨hd2, hd_le_n, e, H, hH_edges, hgirth, hinj_e, hdeg⟩
  set d : ℕ := ⌊(n : ℝ) ^ ((1 : ℝ) / (3 * (k : ℝ)))⌋₊
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hd_gt : (n : ℝ) ^ ((1 : ℝ) / (3 * (k : ℝ))) - 1 < (d : ℝ) := Nat.sub_one_lt_floor _
  have hd_half : (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (3 * (k : ℝ))) ≤ (d : ℝ) := by nlinarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  set N : ℕ := ⌊2 * (n : ℝ) * (t : ℝ) * Real.log (t : ℝ) / (d : ℝ)⌋₊ + 1
  have hN_gt : 2 * (n : ℝ) * (t : ℝ) * Real.log (t : ℝ) / (d : ℝ) < (N : ℝ) := by
    have := Nat.lt_floor_add_one (2 * (n : ℝ) * (t : ℝ) * Real.log (t : ℝ) / (d : ℝ))
    push_cast [N] at *; linarith
  have hN_leR : (N : ℝ) ≤ 2 * (n : ℝ) * (t : ℝ) * Real.log (t : ℝ) / (d : ℝ) + 1 := by
    have := Nat.floor_le (show 0 ≤ 2 * (n : ℝ) * (t : ℝ) * Real.log (t : ℝ) / (d : ℝ) by positivity)
    push_cast [N] at *; linarith
  have hNn : N ≤ n := by
    have hd_ge_num : 2 * (t : ℝ) * Real.log (t : ℝ) + 1 ≤ (d : ℝ) := by linarith
    have hd_le_nR : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hd_le_n
    have hlt_n : (N : ℝ) ≤ (n : ℝ) := by
      have hdiv_le : 2 * (n : ℝ) * (t : ℝ) * Real.log (t : ℝ) / (d : ℝ) ≤ (n : ℝ) - 1 := by
        rw [div_le_iff₀ hd_pos]
        nlinarith [hd_le_nR]
      linarith
    exact_mod_cast hlt_n
  have hN_bound : (N : ℝ) * Real.log (n : ℝ) + (n : ℝ) * Real.log (t : ℝ) <
      (d : ℝ) * (N : ℝ) / (t : ℝ) := by
    have h1 : 2 * (t : ℝ) * Real.log (n : ℝ) ≤ (d : ℝ) := by linarith
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hterm1 : (N : ℝ) * Real.log (n : ℝ) ≤ ((d : ℝ) * (N : ℝ) / (t : ℝ)) / 2 := by
      rw [le_div_iff₀ (by norm_num), le_div_iff₀ ht_pos]
      nlinarith
    have hterm2 : (n : ℝ) * Real.log (t : ℝ) < ((d : ℝ) * (N : ℝ) / (t : ℝ)) / 2 := by
      rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ ht_pos]
      rw [div_lt_iff₀ hd_pos] at hN_gt
      linarith
    linarith
  have her_lt : erdosRogers F G n < N :=
    erdosRogers_lt_of_egirth_degree_hypergraph hG hF hF_edge hn1 hNn hH_edges hgirth hinj_e hdeg
      hN_bound
  have her_leR : (erdosRogers F G n : ℝ) ≤ (N : ℝ) := by exact_mod_cast her_lt.le
  rw [Nat.card_eq_fintype_card]
  have hn_split : (n : ℝ) =
      (n : ℝ) ^ ((1 : ℝ) - 1 / (3 * (k : ℝ))) * (n : ℝ) ^ ((1 : ℝ) / (3 * (k : ℝ))) := by
    rw [← Real.rpow_add hn_pos, sub_add_cancel, Real.rpow_one]
  have hdiv_le : 2 * (n : ℝ) * (t : ℝ) * Real.log (t : ℝ) / (d : ℝ) ≤
      4 * (t : ℝ) * Real.log (t : ℝ) * (n : ℝ) ^ ((1 : ℝ) - 1 / (3 * (k : ℝ))) := by
    rw [div_le_iff₀ hd_pos]
    have hmul : 2 * (n : ℝ) * (t : ℝ) * Real.log (t : ℝ) =
        (4 * (t : ℝ) * Real.log (t : ℝ) * (n : ℝ) ^ ((1 : ℝ) - 1 / (3 * (k : ℝ)))) *
          ((1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (3 * (k : ℝ)))) := by
      calc 2 * (n : ℝ) * (t : ℝ) * Real.log (t : ℝ)
          = 2 * (t : ℝ) * Real.log (t : ℝ) * (n : ℝ) := by ring
        _ = 2 * (t : ℝ) * Real.log (t : ℝ) *
              ((n : ℝ) ^ ((1 : ℝ) - 1 / (3 * (k : ℝ))) * (n : ℝ) ^ ((1 : ℝ) / (3 * (k : ℝ)))) := by
            rw [← hn_split]
        _ = (4 * (t : ℝ) * Real.log (t : ℝ) * (n : ℝ) ^ ((1 : ℝ) - 1 / (3 * (k : ℝ)))) *
              ((1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (3 * (k : ℝ)))) := by ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_left hd_half (by positivity)
  have hrpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) - 1 / (3 * (k : ℝ))) :=
    Real.one_le_rpow hn_ge1 (by
      have hk_ge1 : (1 : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ 3 * k)
      rw [sub_nonneg, div_le_one (by positivity)]; exact hk_ge1)
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
  calc (erdosRogers F G n : ℝ)
      ≤ (N : ℝ) := her_leR
    _ ≤ 2 * (n : ℝ) * (t : ℝ) * Real.log (t : ℝ) / (d : ℝ) + 1 := hN_leR
    _ ≤ 4 * (t : ℝ) * Real.log (t : ℝ) * (n : ℝ) ^ ((1 : ℝ) - 1 / (3 * (k : ℝ))) +
          1 * (n : ℝ) ^ ((1 : ℝ) - 1 / (3 * (k : ℝ))) := by linarith
    _ = (4 * (t : ℝ) * Real.log (t : ℝ) + 1) * (n : ℝ) ^ ((1 : ℝ) - 1 / (3 * (k : ℝ))) := by ring

/-- Existential-exponent form of Theorem 3 (`\label{general}`, Part 1, repaired for
`2`-connected $G$): for every finite `2`-vertex-connected graph $G$, there exists
$\varepsilon_G > 0$ such that for every finite $\mathrm{hom}(G)$-free graph $F$ containing at
least one edge, $f_{F, G}(n) = O(n^{1 - \varepsilon_G})$ as $n \to \infty$. -/
theorem exists_eps_isBigO_rpow_erdosRogers_of_isVertexConnected_two
    {W₁ : Type u} [Finite W₁] {G : SimpleGraph W₁} (hG : G.IsVertexConnected 2) :
    ∃ ε_G : ℝ, 0 < ε_G ∧
      ∀ {W₂ : Type v} [Finite W₂] {F : SimpleGraph W₂},
        IsHomFree F G → F.edgeSet.Nonempty →
          (fun n : ℕ ↦ (erdosRogers F G n : ℝ)) =O[Filter.atTop]
            (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) - ε_G)) := by
  have hcard : 3 ≤ ENat.card W₁ := (SimpleGraph.isVertexConnected_two_iff.mp hG).1
  rw [ENat.card_eq_coe_natCard] at hcard
  have hcard' : 3 ≤ Nat.card W₁ := by exact_mod_cast hcard
  have hpos : (0 : ℝ) < (Nat.card W₁ : ℝ) := by exact_mod_cast (by omega : 0 < Nat.card W₁)
  refine ⟨1 / (3 * (Nat.card W₁ : ℝ)), by positivity, fun hF hF_edge ↦ ?_⟩
  exact isBigO_rpow_erdosRogers_of_isVertexConnected_two hG hF hF_edge

end GeneralUpperBound

end Papers.arxiv_2407_03121

end
