/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Gao, Suyun Jiang, Hong Liu and Maya
   Sankar, "Generalized Ramsey--Tur\'an density for cliques", arXiv:2403.12919 (v1),
   https://arxiv.org/abs/2403.12919v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Maclaurin
public import Papers.arxiv_2403_12919.Defs

import Mathlib.Data.Fintype.CardEmbedding
import Papers.arxiv_2403_12919.ReductionLB
import Papers.arxiv_2403_12919.ReductionUB

/-!
# Counterexamples to the Balogh–Liu–Sharifzadeh Conjecture

Formalization of Section 4.3 of Gao–Jiang–Liu–Sankar, *Generalized Ramsey–Turán density for
cliques*, together with an elementary graph-to-weighted upper bound bridging graph
$(b, a)$-partitions (`RamseyTuran.AdmitsGraphPartition`) and weighted $(b, a)$-partitions
(`RamseyTuran.WeightedGraph.AdmitsWeightedPartition`) for $t \ge 2s$.

## Main declarations

- **Matching-weighted family**: `RamseyTuran.matchingEdgeWeight`,
  `RamseyTuran.matchingWeightedGraph`, `RamseyTuran.twoValuedWeight`,
  `RamseyTuran.isWeightedCliqueFree_matchingWeightedGraph`,
  `RamseyTuran.cliqueDensity_matchingWeightedGraph_ge`.
- **Weighted-graph Maclaurin bounds**:
  `RamseyTuran.WeightedGraph.cliqueDensity_le_completeBalanced`,
  `RamseyTuran.WeightedGraph.cliqueDensity_le_half_completeBalanced`,
  `RamseyTuran.completeBalancedWeightedGraph_admitsWeightedPartition`,
  `RamseyTuran.oneHalfEdgeWeightedGraph`,
  `RamseyTuran.oneHalfEdgeWeightedGraph_admitsWeightedPartition`,
  `RamseyTuran.oneHalfEdgeDensityPoly_le_balanced`.
- **Graph-to-weighted partition bridge**:
  `RamseyTuran.limsup_chooseCliqueDensity_le_completeBalanced_of_admitsGraphPartition`,
  `RamseyTuran.limsup_chooseCliqueDensity_le_sSup_weightedPartition`,
  `RamseyTuran.not_blsConjecture_of_sSup_lt_weightedTuranDensity`.
- **Concrete counterexamples ($s = 5, t \in \{10, 11\}$)**:
  `RamseyTuran.cexWeightedGraphFiveTen`, `RamseyTuran.isWeightedCliqueFree_cex_5_10`,
  `RamseyTuran.cliqueDensity_cex_5_10_ge`, `RamseyTuran.cliqueDensity_cex_5_10_gt`,
  `RamseyTuran.not_blsWeightedConjecture_5_10`, `RamseyTuran.not_blsConjecture_5_10`,
  `RamseyTuran.cexWeightedGraphFiveEleven`, `RamseyTuran.isWeightedCliqueFree_cex_5_11`,
  `RamseyTuran.cliqueDensity_cex_5_11_eq`, `RamseyTuran.cliqueDensity_cex_5_11_gt`,
  `RamseyTuran.not_blsWeightedConjecture_5_11`, `RamseyTuran.not_blsConjecture_5_11`.
- **Asymptotic counterexamples ($2s \le t \le 2.08s$)**:
  `RamseyTuran.cexWeightedGraphAsymp`, `RamseyTuran.cexWeightedGraphOdd`,
  `RamseyTuran.isWeightedCliqueFree_cex_odd`,
  `RamseyTuran.cliqueDensity_completeBalanced_lt_cex_odd`,
  `RamseyTuran.cexWeightedGraphEven`, `RamseyTuran.isWeightedCliqueFree_cex_even`,
  `RamseyTuran.cliqueDensity_completeBalanced_lt_cex_even`,
  `RamseyTuran.exists_not_blsWeightedConjecture_of_range`,
  `RamseyTuran.exists_not_blsConjecture_of_range`.

## Source correspondence

Corresponds to `main.tex`, Section 4.3 (`\label{Counter}`,
lines 1651–1788): lines 1654–1752 (`s = 5, t = 10`), lines 1754–1759 (`s = 5, t = 11`),
and Lemma at lines 1762–1788 (`2s ≤ t ≤ 2.08s`).
-/

@[expose] public section

open Finset Filter
open scoped Topology

namespace Papers.arxiv_2403_12919

namespace RamseyTuran

/-! ### 1. Matching-Weighted Graph Family -/

section MatchingGraphs

/-- Helper: the number of injective maps `Fin s → Fin m` is `(m)_s`. -/
private lemma card_filter_inj_fin (s m : ℕ) :
    ((univ : Finset (Fin s → Fin m)).filter Function.Injective).card = Nat.descFactorial m s := by
  have hbij : ((univ : Finset (Fin s → Fin m)).filter Function.Injective).card =
      Fintype.card (Fin s ↪ Fin m) := by
    rw [← card_univ]
    exact card_bij (fun σ hσ ↦ ⟨σ, (mem_filter.mp hσ).2⟩) (fun _ _ ↦ mem_univ _)
      (fun _ _ _ _ h ↦ congrArg DFunLike.coe h)
      (fun e _ ↦ ⟨e, mem_filter.mpr ⟨mem_univ _, e.injective⟩, rfl⟩)
  rw [hbij, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

/-- Edge weight of the $k$-matching weighted graph on `Fin m`: pairs $\{2c, 2c + 1\}$ for
$c < k$ carry weight $1/2$, diagonal entries are $0$, and all other pairs carry weight $1$. -/
noncomputable def matchingEdgeWeight (k : ℕ) {m : ℕ} (u v : Fin m) : ℝ :=
  if u = v then 0 else if u.val / 2 = v.val / 2 ∧ u.val / 2 < k then 1 / 2 else 1

/-- The $k$-matching weighted graph on `Fin m` with prescribed vertex weight function `w`. -/
noncomputable def matchingWeightedGraph {m : ℕ} (k : ℕ) (w : Fin m → ℝ) (hw_nn : ∀ v, 0 ≤ w v)
    (hw_sum : ∑ v, w v = 1) : WeightedGraph (Fin m) where
  vWeight := w
  eWeight := matchingEdgeWeight k
  vWeight_nonneg := hw_nn
  sum_vWeight := hw_sum
  eWeight_nonneg _ _ := by unfold matchingEdgeWeight; split_ifs <;> norm_num
  eWeight_le_one _ _ := by unfold matchingEdgeWeight; split_ifs <;> norm_num
  eWeight_symm u v := by
    unfold matchingEdgeWeight; by_cases h : u = v
    · simp [h]
    · simp only [h, Ne.symm h, ↓reduceIte]
      have : (u.val / 2 = v.val / 2 ∧ u.val / 2 < k) ↔
          (v.val / 2 = u.val / 2 ∧ v.val / 2 < k) :=
        ⟨fun ⟨e, l⟩ ↦ ⟨e.symm, e ▸ l⟩, fun ⟨e, l⟩ ↦ ⟨e.symm, e ▸ l⟩⟩
      simp [this]
  eWeight_self _ := by simp [matchingEdgeWeight]

/-- Any $k$-matching weighted graph on `Fin m` with $2k \le m$ is $\mathcal{K}_{2m - k + 1}$-free.
-/
theorem isWeightedCliqueFree_matchingWeightedGraph {m k : ℕ} (hkm : 2 * k ≤ m) (w : Fin m → ℝ)
    (hw_nn : ∀ v, 0 ≤ w v) (hw_sum : ∑ v, w v = 1) :
    (matchingWeightedGraph k w hw_nn hw_sum).IsWeightedCliqueFree (2 * m - k + 1) := by
  intro S₁ S₂ hwc
  have hS₁ : S₁.card ≤ m := by simpa using card_le_univ S₁
  have hS₂ : S₂.card ≤ m - k := by
    let f : S₂ → Fin (m - k) := fun u ↦
      ⟨if u.val.val < 2 * k then u.val.val / 2 else u.val.val - k, by split_ifs <;> omega⟩
    have hinj : Function.Injective f := fun u v huv ↦ by
      by_contra hne
      have hne' : u.val ≠ v.val := fun h ↦ hne (Subtype.ext h)
      have hval := congrArg Fin.val huv; dsimp only [f] at hval
      split_ifs at hval with hu hv
      · have hgt := (hwc.2.2.2.2.2 u.property v.property hne').2
        simp only [matchingWeightedGraph, matchingEdgeWeight, hne', ↓reduceIte, hval,
          show v.val.val / 2 < k by omega, and_self] at hgt; norm_num at hgt
      · omega
      · omega
      · exact hne' (Fin.ext (by omega))
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hinj
  have hsum := hwc.2.2.2.1; omega

/-- Every injective $s$-tuple in `Fin m` uses at most $\min(k, \lfloor s/2 \rfloor)$ weight-$1/2$
edges of the $k$-matching, so its edge-weight product is at least
$(1/2)^{\min(k, \lfloor s/2 \rfloor)}$. -/
lemma matchingEdgeWeight_prod_ge {m k s : ℕ} {σ : Fin s → Fin m} (hσ : Function.Injective σ) :
    (1 / 2 : ℝ) ^ (min k (s / 2)) ≤
      ∏ i : Fin s, ∏ j ∈ univ.filter (fun j ↦ i < j), matchingEdgeWeight k (σ i) (σ j) := by
  let P := univ.sigma (fun i : Fin s ↦ univ.filter (fun j ↦ i < j))
  let isHalf : (Σ _ : Fin s, Fin s) → Prop :=
    fun q ↦ (σ q.1).val / 2 = (σ q.2).val / 2 ∧ (σ q.1).val / 2 < k
  let Phalf := P.filter isHalf
  rw [prod_sigma', prod_congr rfl (g := fun q ↦ if isHalf q then (1 / 2 : ℝ) else 1) fun q hq ↦ by
      have hlt : q.1 < q.2 := (mem_filter.mp (mem_sigma.mp hq).2).2
      simp only [matchingEdgeWeight, hσ.ne hlt.ne, ↓reduceIte, isHalf],
    prod_ite, prod_const, prod_const_one, mul_one]
  have hbucket : ∀ q₁ ∈ Phalf, ∀ q₂ ∈ Phalf,
      (σ q₁.1).val / 2 = (σ q₂.1).val / 2 → q₁ = q₂ := fun q₁ hq₁ q₂ hq₂ hdiv ↦ by
    rcases mem_filter.mp hq₁ with ⟨hq₁P, hpair₁, _⟩
    rcases mem_filter.mp hq₂ with ⟨hq₂P, hpair₂, _⟩
    have hlt₁ : q₁.1 < q₁.2 := (mem_filter.mp (mem_sigma.mp hq₁P).2).2
    have hlt₂ : q₂.1 < q₂.2 := (mem_filter.mp (mem_sigma.mp hq₂P).2).2
    have hne₁ : (σ q₁.1).val ≠ (σ q₁.2).val := fun h ↦ hlt₁.ne (hσ (Fin.ext h))
    have hne₂ : (σ q₂.1).val ≠ (σ q₂.2).val := fun h ↦ hlt₂.ne (hσ (Fin.ext h))
    rcases (show ((σ q₁.1).val = (σ q₂.1).val ∧ (σ q₁.2).val = (σ q₂.2).val) ∨
        ((σ q₁.1).val = (σ q₂.2).val ∧ (σ q₁.2).val = (σ q₂.1).val) by omega) with
      ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Sigma.ext (hσ (Fin.ext e1)) (heq_of_eq (hσ (Fin.ext e2)))
    · exact False.elim (lt_asymm hlt₁ (hσ (Fin.ext e1) ▸ hσ (Fin.ext e2) ▸ hlt₂))
  have hle_k : Phalf.card ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [Phalf, isHalf]
    · simpa using card_le_card_of_injOn (s := Phalf) (t := (univ : Finset (Fin k)))
        (fun q ↦ if h : (σ q.1).val / 2 < k then ⟨(σ q.1).val / 2, h⟩ else ⟨0, hk⟩)
        (fun _ _ ↦ mem_univ _) fun q₁ hq₁ q₂ hq₂ heq ↦ by
          simp only [(mem_filter.mp hq₁).2.2, (mem_filter.mp hq₂).2.2, ↓reduceDIte] at heq
          exact hbucket q₁ hq₁ q₂ hq₂ (congrArg (Fin.val (n := k)) heq)
  have hle_half : Phalf.card ≤ s / 2 := by
    have hdisj : (Phalf : Set (Σ _ : Fin s, Fin s)).PairwiseDisjoint
        (fun q ↦ ({q.1, q.2} : Finset (Fin s))) := fun q₁ hq₁ q₂ hq₂ hne ↦ by
      rw [Function.onFun, disjoint_left]; intro x hx₁ hx₂
      simp only [mem_insert, mem_singleton] at hx₁ hx₂
      exact hne (hbucket q₁ hq₁ q₂ hq₂ (by
        rcases hx₁ with h1 | h1 <;> rcases hx₂ with h2 | h2 <;>
          simp [h1.symm.trans h2, (mem_filter.mp hq₁).2.1, (mem_filter.mp hq₂).2.1]))
    have hle_s : (Phalf.biUnion fun q ↦ ({q.1, q.2} : Finset (Fin s))).card ≤ s := by
      simpa using card_le_univ (Phalf.biUnion fun q ↦ ({q.1, q.2} : Finset (Fin s)))
    rw [card_biUnion hdisj, sum_congr rfl fun q hq ↦ card_pair
      ((mem_filter.mp (mem_sigma.mp (mem_filter.mp hq).1).2).2).ne,
      sum_const, smul_eq_mul] at hle_s; omega
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_min hle_k hle_half)

/-- Two-valued vertex weight function on `Fin m`: weight `p` on the first `2 * k` vertices and
weight `q` on the remaining `m - 2 * k` vertices. -/
def twoValuedWeight (m k : ℕ) (p q : ℝ) (v : Fin m) : ℝ :=
  if v.val < 2 * k then p else q

lemma sum_twoValuedWeight {m k : ℕ} (hkm : 2 * k ≤ m) (p q : ℝ) :
    ∑ v : Fin m, twoValuedWeight m k p q v = (2 * k : ℝ) * p + ((m - 2 * k : ℕ) : ℝ) * q := by
  have himg : univ.filter (fun v : Fin m ↦ v.val < 2 * k) = univ.image (Fin.castLE hkm) := by
    ext v; simp only [mem_filter, mem_univ, true_and, mem_image]
    exact ⟨fun hv ↦ ⟨⟨v.val, hv⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.isLt⟩
  have hA : (univ.filter (fun v : Fin m ↦ v.val < 2 * k)).card = 2 * k := by
    rw [himg, card_image_of_injective _ (Fin.castLE_injective hkm), card_univ, Fintype.card_fin]
  have hB : (univ.filter (fun v : Fin m ↦ ¬ v.val < 2 * k)).card = m - 2 * k := by
    have htot := card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
      (fun v : Fin m ↦ v.val < 2 * k)
    simp only [card_univ, Fintype.card_fin] at htot; omega
  simp only [twoValuedWeight, sum_ite, sum_const, nsmul_eq_mul, hA, hB]; push_cast; rfl

/-- Lower bound on the vertex-weight product along an injective `s`-tuple when `0 ≤ p ≤ q` and
`2 * k ≤ s`. -/
lemma prod_twoValuedWeight_ge {m k s : ℕ} (hks : 2 * k ≤ s) (hkm : 2 * k ≤ m)
    {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) {σ : Fin s → Fin m} (hσ : Function.Injective σ) :
    p ^ (2 * k) * q ^ (s - 2 * k) ≤ ∏ i : Fin s, twoValuedWeight m k p q (σ i) := by
  let A : Finset (Fin s) := univ.filter (fun i : Fin s ↦ (σ i).val < 2 * k)
  have hAle : A.card ≤ 2 * k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [A]
    · simpa using card_le_card_of_injOn (s := A) (t := (univ : Finset (Fin (2 * k))))
        (fun i ↦ if h : (σ i).val < 2 * k then ⟨(σ i).val, h⟩ else ⟨0, by omega⟩)
        (fun _ _ ↦ mem_univ _) fun i₁ hi₁ i₂ hi₂ heq ↦ by
          simp only [(mem_filter.mp hi₁).2, (mem_filter.mp hi₂).2, ↓reduceDIte] at heq
          exact hσ (Fin.ext (congrArg (Fin.val (n := 2 * k)) heq))
  have hB : (univ.filter (fun i : Fin s ↦ ¬ (σ i).val < 2 * k)).card = s - A.card := by
    have htot := card_filter_add_card_filter_not (s := (univ : Finset (Fin s)))
      (fun i : Fin s ↦ (σ i).val < 2 * k)
    simp only [card_univ, Fintype.card_fin] at htot; change A.card + _ = s at htot; omega
  simp only [twoValuedWeight, prod_ite, prod_const, hB]
  change p ^ (2 * k) * q ^ (s - 2 * k) ≤ p ^ A.card * q ^ (s - A.card)
  have hq : 0 ≤ q := hp.trans hpq
  have hpow : p ^ (2 * k - A.card) ≤ q ^ (2 * k - A.card) := pow_le_pow_left₀ hp hpq _
  calc p ^ (2 * k) * q ^ (s - 2 * k)
      = p ^ A.card * (p ^ (2 * k - A.card) * q ^ (s - 2 * k)) := by
        rw [← mul_assoc, ← pow_add, show A.card + (2 * k - A.card) = 2 * k by omega]
    _ ≤ p ^ A.card * (q ^ (2 * k - A.card) * q ^ (s - 2 * k)) := by gcongr
    _ = p ^ A.card * q ^ (s - A.card) := by
        rw [← pow_add, show 2 * k - A.card + (s - 2 * k) = s - A.card by omega]

/-- Uniform lower bound on the $K_s$-density of a two-valued $k$-matching weighted graph. -/
theorem cliqueDensity_matchingWeightedGraph_ge {m k s : ℕ} (hks : 2 * k ≤ s) (hkm : 2 * k ≤ m)
    {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hw_nn : ∀ v : Fin m, 0 ≤ twoValuedWeight m k p q v)
    (hw_sum : ∑ v : Fin m, twoValuedWeight m k p q v = 1) :
    (Nat.descFactorial m s : ℝ) * (p ^ (2 * k) * q ^ (s - 2 * k) * (1 / 2 : ℝ) ^ k) ≤
      (matchingWeightedGraph k (twoValuedWeight m k p q) hw_nn hw_sum).cliqueDensity s := by
  rw [(matchingWeightedGraph k (twoValuedWeight m k p q) hw_nn hw_sum).cliqueDensity_eq_sum_inj s]
  calc (Nat.descFactorial m s : ℝ) * (p ^ (2 * k) * q ^ (s - 2 * k) * (1 / 2 : ℝ) ^ k)
      = ∑ _σ ∈ (univ : Finset (Fin s → Fin m)).filter Function.Injective,
          (p ^ (2 * k) * q ^ (s - 2 * k)) * (1 / 2 : ℝ) ^ k := by
        rw [sum_const, nsmul_eq_mul, card_filter_inj_fin]
    _ ≤ _ := sum_le_sum fun σ hσ ↦ by
        have hσinj : Function.Injective σ := (mem_filter.mp hσ).2
        have he := matchingEdgeWeight_prod_ge (k := k) hσinj
        rw [min_eq_left (by omega : k ≤ s / 2)] at he
        exact mul_le_mul (prod_twoValuedWeight_ge hks hkm hp hpq hσinj) he
          (by positivity) (prod_nonneg fun _ _ ↦ hw_nn _)

end MatchingGraphs

/-! ### 2. Weighted-Graph Density Formulas and Maclaurin Bounds -/

section WeightedBounds

variable {V : Type*} [Fintype V]

/-- Helper: Maclaurin's inequality for every `k : ℕ` (including `k = 0` and `k > s.card`). -/
private lemma esymmSum_le_choose_mul_avg_pow_all {ι : Type*} (s : Finset ι) (k : ℕ)
    {x : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) :
    s.esymmSum k x ≤ (Nat.choose s.card k : ℝ) * ((∑ i ∈ s, x i) / (s.card : ℝ)) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · by_cases hle : k ≤ s.card
    · exact Finset.esymmSum_le_choose_mul_avg_pow s hk hle hx
    · rw [Finset.esymmSum_of_gt s (not_le.mp hle), Nat.choose_eq_zero_of_lt (not_le.mp hle)]; simp

/-- Helper: `s! * univ.esymmSum s x ≤ d_{K_s}(K_r^w) * (∑ x)^s` for `1 ≤ s ≤ r = |ι|`. -/
private lemma factorial_mul_esymmSum_le_completeBalanced {ι : Type*} [Fintype ι] {r s : ℕ}
    (hι : Fintype.card ι = r) (hs₁ : 1 ≤ s) (hs₂ : s ≤ r) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    (s.factorial : ℝ) * (univ : Finset ι).esymmSum s x ≤
      (completeBalancedWeightedGraph r (by omega)).cliqueDensity s * (∑ i, x i) ^ s := by
  have hmac := esymmSum_le_choose_mul_avg_pow (univ : Finset ι) hs₁
    (by simpa [hι] using hs₂) (fun i _ ↦ hx i)
  rw [card_univ, hι] at hmac
  have hdesc : (Nat.descFactorial r s : ℝ) = (s.factorial : ℝ) * (Nat.choose r s : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose r s
  rw [cliqueDensity_completeBalancedWeightedGraph]
  calc (s.factorial : ℝ) * (univ : Finset ι).esymmSum s x
      ≤ (s.factorial : ℝ) * ((Nat.choose r s : ℝ) * ((∑ i, x i) / (r : ℝ)) ^ s) :=
        mul_le_mul_of_nonneg_left hmac (Nat.cast_nonneg _)
    _ = ((Nat.descFactorial r s : ℝ) / (r : ℝ) ^ s) * (∑ i, x i) ^ s := by
        rw [hdesc, div_pow]; ring

/-- Helper: sum over injective `σ : Fin s → V` of `g (univ.image σ)` equals `s!` times the sum
over `s`-subsets `T ⊆ univ`. -/
private lemma sum_inj_image_eq_factorial_mul_sum_powersetCard [DecidableEq V]
    (s : ℕ) (g : Finset V → ℝ) :
    ∑ σ ∈ (univ : Finset (Fin s → V)).filter Function.Injective, g (univ.image σ) =
      (s.factorial : ℝ) * ∑ T ∈ (univ : Finset V).powersetCard s, g T := by
  let S : Finset (Fin s → V) := univ.filter Function.Injective
  have hmaps : ∀ σ ∈ S, univ.image σ ∈ (univ : Finset V).powersetCard s := fun σ hσ ↦
    mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_image_of_injective _ (mem_filter.mp hσ).2, card_univ, Fintype.card_fin]⟩
  rw [← sum_fiberwise_of_maps_to hmaps, mul_sum]
  refine sum_congr rfl fun T hT ↦ ?_
  have hTcard : T.card = s := (mem_powersetCard.mp hT).2
  have hbij : (S.filter (fun σ ↦ univ.image σ = T)).card = Fintype.card (Fin s ↪ T) := by
    rw [← card_univ]
    refine card_bij
      (fun σ hσ ↦ ⟨fun i ↦ ⟨σ i, (mem_filter.mp hσ).2 ▸ mem_image_of_mem σ (mem_univ i)⟩,
        fun _ _ h ↦ (mem_filter.mp (mem_filter.mp hσ).1).2 (congrArg Subtype.val h)⟩)
      (fun _ _ ↦ mem_univ _)
      (fun _ _ _ _ h ↦ funext fun i ↦ congrArg Subtype.val (DFunLike.congr_fun h i))
      fun e _ ↦ ?_
    have hinj : Function.Injective (fun i : Fin s ↦ (e i).val) :=
      Subtype.val_injective.comp e.injective
    exact ⟨fun i ↦ (e i).val, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hinj⟩,
      eq_of_subset_of_card_le
        (fun _ hv ↦ by rcases mem_image.mp hv with ⟨i, _, rfl⟩; exact (e i).property)
        (by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin, hTcard])⟩,
      by ext i; rfl⟩
  rw [sum_congr rfl (fun σ hσ ↦ congrArg g (mem_filter.mp hσ).2), sum_const, nsmul_eq_mul, hbij,
    Fintype.card_embedding_eq, Fintype.card_coe, hTcard, Fintype.card_fin, Nat.descFactorial_self]

/-- Summing a product of vertex weights over all injective `s`-tuples equals `s!` times the
`s`-th elementary symmetric sum. -/
lemma sum_inj_prod_eq_factorial_mul_esymmSum [DecidableEq V] (f : V → ℝ) (s : ℕ) :
    ∑ σ ∈ (univ : Finset (Fin s → V)).filter Function.Injective, ∏ i : Fin s, f (σ i) =
      (s.factorial : ℝ) * (univ : Finset V).esymmSum s f := by
  rw [esymmSum_def, ← sum_inj_image_eq_factorial_mul_sum_powersetCard s (fun T ↦ ∏ v ∈ T, f v)]
  exact sum_congr rfl fun σ hσ ↦ (prod_image fun _ _ _ _ h ↦ (mem_filter.mp hσ).2 h).symm

/-- Helper: express `cliqueDensity` as `s!` times a sum over `s`-element subsets of a linearly
ordered vertex type. -/
private lemma WeightedGraph.cliqueDensity_eq_factorial_mul_sum_powersetCard_aux [LinearOrder V]
    (R : WeightedGraph V) (s : ℕ) :
    R.cliqueDensity s =
      (s.factorial : ℝ) * ∑ T ∈ (univ : Finset V).powersetCard s,
        (∏ v ∈ T, R.vWeight v) * ∏ u ∈ T, ∏ v ∈ T.filter (fun v ↦ u < v), R.eWeight u v := by
  rw [R.cliqueDensity_eq_sum_inj s, ← sum_inj_image_eq_factorial_mul_sum_powersetCard s]
  refine sum_congr rfl fun σ hσ ↦ ?_
  have hinj : Function.Injective σ := (mem_filter.mp hσ).2
  congr 1
  · exact (prod_image fun _ _ _ _ h ↦ hinj h).symm
  · rw [prod_sigma', prod_sigma']
    refine prod_bij (fun q _ ↦ if σ q.1 < σ q.2 then ⟨σ q.1, σ q.2⟩ else ⟨σ q.2, σ q.1⟩)
      (fun q hq ↦ by
        have hlt : q.1 < q.2 := (mem_filter.mp (mem_sigma.mp hq).2).2
        split_ifs with h <;> exact mem_sigma.mpr ⟨mem_image_of_mem σ (mem_univ _),
          mem_filter.mpr ⟨mem_image_of_mem σ (mem_univ _),
            by first | exact h | exact lt_of_le_of_ne (not_lt.mp h) (hinj.ne hlt.ne).symm⟩⟩)
      (fun q₁ hq₁ q₂ hq₂ heq ↦ by
        have hlt₁ : q₁.1 < q₁.2 := (mem_filter.mp (mem_sigma.mp hq₁).2).2
        have hlt₂ : q₂.1 < q₂.2 := (mem_filter.mp (mem_sigma.mp hq₂).2).2
        split_ifs at heq
        · exact Sigma.ext (hinj (congrArg Sigma.fst heq))
            (heq_of_eq (hinj (congrArg Sigma.snd heq)))
        · exact False.elim (lt_asymm hlt₁ (by
            rw [hinj (congrArg Sigma.fst heq), hinj (congrArg Sigma.snd heq)]; exact hlt₂))
        · exact False.elim (lt_asymm hlt₁ (by
            rw [hinj (congrArg Sigma.fst heq), hinj (congrArg Sigma.snd heq)]; exact hlt₂))
        · exact Sigma.ext (hinj (congrArg Sigma.snd heq))
            (heq_of_eq (hinj (congrArg Sigma.fst heq))))
      (fun p hp ↦ by
        rcases mem_sigma.mp hp with ⟨hp1, hp2⟩; rcases mem_filter.mp hp2 with ⟨hp2T, hplt⟩
        rcases mem_image.mp hp1 with ⟨i, _, hi⟩; rcases mem_image.mp hp2T with ⟨j, _, hj⟩
        rcases lt_or_gt_of_ne (show i ≠ j from fun h ↦ hplt.ne (hi.symm.trans (h ▸ hj))) with
          hlt | hgt
        · exact ⟨⟨i, j⟩, mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hlt⟩⟩,
            by simp [hi, hj, hplt]⟩
        · exact ⟨⟨j, i⟩, mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hgt⟩⟩,
            by simp [hi, hj, not_lt.mpr hplt.le]⟩)
      (fun _ _ ↦ by split_ifs <;> [rfl; exact R.eWeight_symm _ _])

/-- Helper: decomposing `∑ T ∈ univ.powersetCard s, (∏ v ∈ T, f v) * (if v₀ ∈ T ∧ v₁ ∈ T then
c else 1)` around a distinguished pair `v₀ ≠ v₁`. -/
private lemma sum_powersetCard_ite_pair [DecidableEq V] {v₀ v₁ : V} (hv₀₁ : v₀ ≠ v₁)
    {s : ℕ} (hs : 2 ≤ s) (f : V → ℝ) (c : ℝ) :
    ∑ T ∈ (univ : Finset V).powersetCard s,
        (∏ v ∈ T, f v) * (if v₀ ∈ T ∧ v₁ ∈ T then c else 1) =
      (((univ : Finset V).erase v₀).erase v₁).esymmSum s f +
      (f v₀ + f v₁) * (((univ : Finset V).erase v₀).erase v₁).esymmSum (s - 1) f +
      c * (f v₀ * f v₁) * (((univ : Finset V).erase v₀).erase v₁).esymmSum (s - 2) f := by
  let S := (univ : Finset V).powersetCard s
  let W := ((univ : Finset V).erase v₀).erase v₁
  have hnot : ∀ U ⊆ W, v₀ ∉ U ∧ v₁ ∉ U := fun U hU ↦
    ⟨fun h ↦ (mem_erase.mp (mem_erase.mp (hU h)).2).1 rfl, fun h ↦ (mem_erase.mp (hU h)).1 rfl⟩
  have hsplit : ∑ T ∈ S, (∏ v ∈ T, f v) * (if v₀ ∈ T ∧ v₁ ∈ T then c else 1) =
      (univ : Finset V).esymmSum s f -
      (1 - c) * ∑ T ∈ S.filter (fun T ↦ v₀ ∈ T ∧ v₁ ∈ T), ∏ v ∈ T, f v := by
    rw [sum_congr rfl (fun T _ ↦ show (∏ v ∈ T, f v) * (if v₀ ∈ T ∧ v₁ ∈ T then c else 1) =
        (∏ v ∈ T, f v) - (if v₀ ∈ T ∧ v₁ ∈ T then (1 - c) * ∏ v ∈ T, f v else 0) by
          split_ifs <;> ring),
      sum_sub_distrib, ← esymmSum_def, sum_ite, sum_const_zero, add_zero, ← mul_sum]
  have himg : S.filter (fun T ↦ v₀ ∈ T ∧ v₁ ∈ T) =
      (W.powersetCard (s - 2)).image (fun U ↦ insert v₀ (insert v₁ U)) := by
    ext T; simp only [S, W, mem_filter, mem_powersetCard, mem_image, subset_univ, true_and]
    refine ⟨fun ⟨hcard, h0, h1⟩ ↦ ⟨(T.erase v₀).erase v₁, ⟨fun v hv ↦ by
        rcases mem_erase.mp hv with ⟨h1', hv'⟩
        exact mem_erase.mpr ⟨h1', mem_erase.mpr ⟨(mem_erase.mp hv').1, mem_univ _⟩⟩,
        by rw [card_erase_of_mem (mem_erase.mpr ⟨hv₀₁.symm, h1⟩),
          card_erase_of_mem h0, hcard]; omega⟩,
        by rw [insert_erase (mem_erase.mpr ⟨hv₀₁.symm, h1⟩), insert_erase h0]⟩, ?_⟩
    rintro ⟨U, ⟨hUW, hUcard⟩, rfl⟩
    obtain ⟨hv0U, hv1U⟩ := hnot U hUW
    have hv0i : v₀ ∉ insert v₁ U := by simp [hv₀₁, hv0U]
    exact ⟨by rw [card_insert_of_notMem hv0i, card_insert_of_notMem hv1U, hUcard]; omega,
      mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _)⟩
  have hS11 : ∑ T ∈ S.filter (fun T ↦ v₀ ∈ T ∧ v₁ ∈ T), ∏ v ∈ T, f v =
      (f v₀ * f v₁) * W.esymmSum (s - 2) f := by
    rw [himg, sum_image (fun U₁ hU₁ U₂ hU₂ heq ↦ by
      obtain ⟨h10, h11⟩ := hnot U₁ (mem_powersetCard.mp hU₁).1
      obtain ⟨h20, h21⟩ := hnot U₂ (mem_powersetCard.mp hU₂).1
      simpa [erase_insert, hv₀₁, h10, h11, h20, h21] using
        congrArg (fun X ↦ (X.erase v₀).erase v₁) heq),
      esymmSum_def, mul_sum]
    refine sum_congr rfl fun U hU ↦ ?_
    obtain ⟨hv0U, hv1U⟩ := hnot U (mem_powersetCard.mp hU).1
    rw [prod_insert (by simp [hv₀₁, hv0U]), prod_insert hv1U]; ring
  rw [hsplit, hS11, esymmSum_pair_decomp (mem_univ v₀) (mem_univ v₁) hv₀₁ hs f]; ring

/-- **Maclaurin upper bound for weighted graphs**: any weighted graph on $r$ vertices has
$K_s$-density at most $d_{K_s}(K_r^w)$ for $1 \le s \le r$. -/
theorem WeightedGraph.cliqueDensity_le_completeBalanced (R : WeightedGraph V) {r s : ℕ}
    (hV : Fintype.card V = r) (hs₁ : 1 ≤ s) (hs₂ : s ≤ r) :
    R.cliqueDensity s ≤ (completeBalancedWeightedGraph r (by omega)).cliqueDensity s := by
  classical
  rw [R.cliqueDensity_eq_sum_inj s]
  refine (sum_le_sum fun _ _ ↦ mul_le_of_le_one_right
    (prod_nonneg fun _ _ ↦ R.vWeight_nonneg _)
    (prod_le_one₀ (fun _ _ ↦ prod_nonneg fun _ _ ↦ R.eWeight_nonneg _ _)
      fun _ _ ↦ prod_le_one₀ (fun _ _ ↦ R.eWeight_nonneg _ _)
        fun _ _ ↦ R.eWeight_le_one _ _)).trans ?_
  rw [sum_inj_prod_eq_factorial_mul_esymmSum]
  simpa [R.sum_vWeight] using
    factorial_mul_esymmSum_le_completeBalanced hV hs₁ hs₂ R.vWeight_nonneg

/-- If an $r$-vertex weighted graph has at least one off-diagonal edge of weight at most $1/2$,
then its $K_r$-density is at most $\frac{1}{2} d_{K_r}(K_r^w)$. -/
theorem WeightedGraph.cliqueDensity_le_half_completeBalanced (R : WeightedGraph V) {r : ℕ}
    (hV : Fintype.card V = r) (hr : 2 ≤ r)
    (hhalf : ∃ u v : V, u ≠ v ∧ R.eWeight u v ≤ 1 / 2) :
    R.cliqueDensity r ≤
      (1 / 2 : ℝ) * (completeBalancedWeightedGraph r (by omega)).cliqueDensity r := by
  classical
  let e : V ≃ Fin r := (Fintype.equivFin V).trans (finCongr hV)
  let R' : WeightedGraph (Fin r) := R.reindex e
  rw [← R.cliqueDensity_reindex e r, R'.cliqueDensity_eq_factorial_mul_sum_powersetCard_aux r,
    cliqueDensity_completeBalancedWeightedGraph,
    show (univ : Finset (Fin r)).powersetCard r = {univ} by
      ext S; simp only [mem_powersetCard, mem_singleton, subset_univ, true_and]
      exact ⟨fun h ↦ eq_univ_of_card S (by simpa using h), fun h ↦ by simp [h]⟩,
    sum_singleton]
  rcases hhalf with ⟨u₀, v₀, huv₀, hew₀⟩
  have hedge : ∏ u : Fin r, ∏ v ∈ univ.filter (fun v ↦ u < v), R'.eWeight u v ≤ 1 / 2 := by
    let P := (univ : Finset (Fin r)).sigma (fun u ↦ univ.filter (fun v ↦ u < v))
    rw [prod_sigma']
    have hle : ∀ q ∈ P, ∏ p ∈ P, R'.eWeight p.1 p.2 ≤ R'.eWeight q.1 q.2 := fun q hq ↦ by
      rw [← mul_prod_erase _ _ hq]
      exact mul_le_of_le_one_right (R'.eWeight_nonneg _ _)
        (prod_le_one₀ (fun _ _ ↦ R'.eWeight_nonneg _ _) fun _ _ ↦ R'.eWeight_le_one _ _)
    rcases lt_or_gt_of_ne (e.injective.ne huv₀) with hlt | hgt
    · exact (hle ⟨e u₀, e v₀⟩ (mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hlt⟩⟩)).trans
        (by simpa [R'] using hew₀)
    · exact (hle ⟨e v₀, e u₀⟩ (mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hgt⟩⟩)).trans
        (by simpa [R', R.eWeight_symm] using hew₀)
  have hprod_le : ∏ v : Fin r, R'.vWeight v ≤ (1 / (r : ℝ)) ^ r := by
    rw [← esymmSum_card]
    simpa [R'.sum_vWeight] using esymmSum_le_choose_mul_avg_pow (univ : Finset (Fin r))
      (by simp; omega) le_rfl (fun v _ ↦ R'.vWeight_nonneg v)
  have hv_nn : 0 ≤ ∏ v : Fin r, R'.vWeight v := prod_nonneg fun _ _ ↦ R'.vWeight_nonneg _
  have he_nn : 0 ≤ ∏ u : Fin r, ∏ v ∈ univ.filter (fun v ↦ u < v), R'.eWeight u v :=
    prod_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ R'.eWeight_nonneg _ _
  calc (r.factorial : ℝ) * ((∏ v : Fin r, R'.vWeight v) *
          ∏ u : Fin r, ∏ v ∈ univ.filter (fun v ↦ u < v), R'.eWeight u v)
      ≤ (r.factorial : ℝ) * ((1 / (r : ℝ)) ^ r * (1 / 2 : ℝ)) := by gcongr
    _ = (1 / 2 : ℝ) * ((Nat.descFactorial r r : ℝ) / (r : ℝ) ^ r) := by
        rw [show (Nat.descFactorial r r : ℝ) = (r.factorial : ℝ) by
          exact_mod_cast Nat.descFactorial_self r, div_pow, one_pow]; ring

/-- Any weighted graph admitting a $(b, a)$-partition with $a < b$ has an off-diagonal edge of
weight $1/2$. -/
lemma WeightedGraph.exists_eWeight_eq_half_of_admitsWeightedPartition {R : WeightedGraph V}
    {s b a : ℕ} (hpart : R.AdmitsWeightedPartition s b a) (hab : a < b) :
    ∃ u v : V, u ≠ v ∧ R.eWeight u v = 1 / 2 := by
  rcases hpart with ⟨hcard, _, _, _, _, B, hB, _, _, _⟩
  have hsum : ∑ i : Fin a, (B i).card = b := hB.sum_card_eq.trans hcard
  have hex : ∃ i : Fin a, 2 ≤ (B i).card := by
    by_contra hall; push Not at hall
    have hle : ∑ i : Fin a, (B i).card ≤ ∑ _i : Fin a, 1 :=
      sum_le_sum fun i _ ↦ by have := hall i; omega
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hle; omega
  rcases hex with ⟨i, hi⟩
  rcases one_lt_card.mp (by omega : 1 < (B i).card) with ⟨u, hu, v, hv, huv⟩
  exact ⟨u, v, huv, hB.2.2.2.2.1 i u hu v hv huv⟩

/-- $K_r^w$ admits a weighted $(r, r)$-partition whenever $2 \le s \le r$. -/
theorem completeBalancedWeightedGraph_admitsWeightedPartition {r s : ℕ}
    (hs : 2 ≤ s) (hsr : s ≤ r) :
    (completeBalancedWeightedGraph r (by omega)).AdmitsWeightedPartition s r r := by
  refine ⟨Fintype.card_fin r, hsr, by omega, le_rfl,
    fun _ _ huv ↦ Or.inr (by simp [huv]), fun i ↦ {i}, ?_, fun _ _ ↦ by simp,
    fun _ _ _ _ _ _ _ ↦ by simp, Or.inr ⟨by omega, fun _ ↦ by simp; omega⟩⟩
  refine ⟨singleton_nonempty, fun _ _ hij ↦ disjoint_singleton.mpr hij,
    fun v ↦ ⟨v, mem_singleton_self v⟩,
    fun _ _ hu _ hv ↦ by simp only [mem_singleton] at hu hv; subst hu; subst hv; rfl,
    fun _ _ hu _ hv huv ↦ by
      simp only [mem_singleton] at hu hv; exact absurd (hu.trans hv.symm) huv,
    fun _ _ hij _ hu _ hv ↦ by
      simp only [mem_singleton] at hu hv; subst hu; subst hv; simp [hij]⟩

/-- The $r$-vertex weighted graph with one edge $\{0, 1\}$ of weight $1/2$ (vertices $0, 1$ carrying
weight $p$) and $r - 2$ remaining vertices carrying equal weight $(1 - 2p)/(r - 2)$. -/
noncomputable def oneHalfEdgeWeightedGraph (r : ℕ) (hr : 3 ≤ r) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : 2 * p ≤ 1) : WeightedGraph (Fin r) :=
  matchingWeightedGraph 1 (twoValuedWeight r 1 p ((1 - 2 * p) / ((r - 2 : ℕ) : ℝ)))
    (fun v ↦ by
      unfold twoValuedWeight; split_ifs
      · exact hp0
      · exact div_nonneg (by linarith) (Nat.cast_nonneg _))
    (by
      rw [sum_twoValuedWeight (by omega)]
      have hr2 : ((r - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [Nat.mul_one]; field_simp [hr2]; ring)

/-- When $3 \le s \le r$ and $p \le 1/r$, `oneHalfEdgeWeightedGraph` admits a weighted
$(r, r - 1)$-partition (including property (A4)). -/
theorem oneHalfEdgeWeightedGraph_admitsWeightedPartition {r s : ℕ} (hs : 3 ≤ s) (hsr : s ≤ r)
    {p : ℝ} (hp0 : 0 ≤ p) (hpr : p ≤ 1 / (r : ℝ)) :
    (oneHalfEdgeWeightedGraph r (by omega) p hp0 (by
      have hr : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 2 ≤ r)
      have : 2 * (1 / (r : ℝ)) ≤ 1 := by
        rw [mul_one_div]; exact (div_le_one (by linarith)).mpr hr
      linarith)).AdmitsWeightedPartition s r (r - 1) := by
  have hpq : p ≤ (1 - 2 * p) / ((r - 2 : ℕ) : ℝ) := by
    have hpr' : p * (r : ℝ) ≤ 1 :=
      (le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < r))).mp (by simpa [one_div] using hpr)
    rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega)), Nat.cast_sub (by omega)]; push_cast; linarith
  let B : Fin (r - 1) → Finset (Fin r) := fun i ↦
    if i.val = 0 then {⟨0, by omega⟩, ⟨1, by omega⟩} else {⟨i.val + 1, by omega⟩}
  have hBmem : ∀ i v, v ∈ B i ↔ (i.val = 0 ∧ v.val < 2) ∨ (i.val ≠ 0 ∧ v.val = i.val + 1) := by
    intro i v; dsimp only [B]; split_ifs with hi <;>
      simp only [mem_insert, mem_singleton, Fin.ext_iff, hi, true_and, false_and, ne_eq,
        not_true_eq_false, not_false_eq_true, or_false, false_or]
    omega
  have hBcard : ∀ i : Fin (r - 1), (B i).card = if i.val = 0 then 2 else 1 := fun i ↦ by
    dsimp only [B]; split_ifs
    · exact card_pair fun h ↦ by have := congrArg Fin.val h; norm_num at this
    · exact card_singleton _
  refine ⟨Fintype.card_fin r, hsr, by omega, by omega,
    fun u v huv ↦ by
      simp only [oneHalfEdgeWeightedGraph, matchingWeightedGraph, matchingEdgeWeight, huv,
        ↓reduceIte]; split_ifs <;> simp,
    B, ?_, fun i j ↦ by rw [hBcard i, hBcard j]; split_ifs <;> omega, ?_,
    Or.inr ⟨by omega, fun i ↦ by rw [hBcard]; split_ifs <;> omega⟩⟩
  · refine ⟨fun i ↦ by rw [← card_pos, hBcard]; split_ifs <;> omega,
      fun i j hij ↦ disjoint_left.mpr fun v hvi hvj ↦ by
        rw [hBmem] at hvi hvj; exact hij (Fin.ext (by omega)),
      fun v ↦ if hv : v.val < 2 then ⟨⟨0, by omega⟩, (hBmem _ _).mpr (Or.inl ⟨rfl, hv⟩)⟩
        else ⟨⟨v.val - 1, by omega⟩, (hBmem _ _).mpr (Or.inr ⟨by simp; omega, by simp; omega⟩)⟩,
      fun i u hu v hv ↦ by
        rw [hBmem] at hu hv; simp only [oneHalfEdgeWeightedGraph, matchingWeightedGraph,
          twoValuedWeight]; split_ifs <;> first | rfl | omega,
      fun i u hu v hv huv ↦ by
        rw [hBmem] at hu hv; have hne : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
        simp only [oneHalfEdgeWeightedGraph, matchingWeightedGraph, matchingEdgeWeight, huv,
          ↓reduceIte]; exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, by omega⟩ h,
      fun i j hij u hu v hv ↦ by
        rw [hBmem] at hu hv; have hij' : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
        have huv : u ≠ v := fun h ↦ by subst h; omega
        simp only [oneHalfEdgeWeightedGraph, matchingWeightedGraph, matchingEdgeWeight, huv,
          ↓reduceIte]; exact ite_eq_right_iff.mpr fun h ↦ by omega⟩
  · intro i j hcard u hu v hv
    rw [hBcard i, hBcard j] at hcard; rw [hBmem] at hu hv
    simp only [oneHalfEdgeWeightedGraph, matchingWeightedGraph, twoValuedWeight]
    rcases hu with ⟨hi, hu2⟩ | ⟨hi, hu2⟩ <;> rcases hv with ⟨hj, hv2⟩ | ⟨hj, hv2⟩ <;>
      simp only [hi, hj, ↓reduceIte] at hcard
    · simp [hu2, hv2]
    · simp only [show u.val < 2 * 1 by omega, show ¬ v.val < 2 * 1 by omega, ↓reduceIte]; exact hpq
    · omega
    · simp [show ¬ u.val < 2 * 1 by omega, show ¬ v.val < 2 * 1 by omega]

/-- The polynomial density factor $f_{r, s}(p)$ associated with `oneHalfEdgeWeightedGraph`:
`d_{K_s}(R) / s!`. -/
noncomputable def oneHalfEdgeDensityPoly (r s : ℕ) (p : ℝ) : ℝ :=
  let q := (1 - 2 * p) / ((r - 2 : ℕ) : ℝ)
  (Nat.choose (r - 2) s : ℝ) * q ^ s +
    2 * (Nat.choose (r - 2) (s - 1) : ℝ) * p * q ^ (s - 1) +
    (1 / 2 : ℝ) * (Nat.choose (r - 2) (s - 2) : ℝ) * p ^ 2 * q ^ (s - 2)

/-- Helper: exact `Finset.powersetCard` weighted sum for `twoValuedWeight r 1 p q` with factor `c`
on subsets containing `{0, 1}`. -/
private lemma sum_powersetCard_twoValued_one {r s : ℕ} (hr : 3 ≤ r) (hs : 2 ≤ s) (p q c : ℝ) :
    ∑ T ∈ (univ : Finset (Fin r)).powersetCard s,
        (∏ v ∈ T, twoValuedWeight r 1 p q v) *
          (if (⟨0, by omega⟩ : Fin r) ∈ T ∧ (⟨1, by omega⟩ : Fin r) ∈ T then c else 1) =
      (Nat.choose (r - 2) s : ℝ) * q ^ s +
        2 * (Nat.choose (r - 2) (s - 1) : ℝ) * p * q ^ (s - 1) +
        c * (Nat.choose (r - 2) (s - 2) : ℝ) * p ^ 2 * q ^ (s - 2) := by
  let v₀ : Fin r := ⟨0, by omega⟩; let v₁ : Fin r := ⟨1, by omega⟩
  have hv₀₁ : v₀ ≠ v₁ := fun h ↦ by have := congrArg Fin.val h; norm_num at this
  let W : Finset (Fin r) := ((univ : Finset (Fin r)).erase v₀).erase v₁
  have hWcard : W.card = r - 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hv₀₁.symm, mem_univ _⟩),
      card_erase_of_mem (mem_univ v₀), card_univ, Fintype.card_fin]; omega
  have hWq : ∀ v ∈ W, twoValuedWeight r 1 p q v = q := fun v hv ↦ ite_eq_right_iff.mpr fun hlt ↦ by
    have h1 : v.val ≠ 1 := fun h ↦ (mem_erase.mp hv).1 (Fin.ext h)
    have h0 : v.val ≠ 0 := fun h ↦ (mem_erase.mp (mem_erase.mp hv).2).1 (Fin.ext h)
    omega
  rw [sum_powersetCard_ite_pair hv₀₁ hs (twoValuedWeight r 1 p q) c,
    esymmSum_congr W s hWq, esymmSum_congr W (s - 1) hWq, esymmSum_congr W (s - 2) hWq,
    esymmSum_const, esymmSum_const, esymmSum_const, hWcard]
  simp only [twoValuedWeight, v₀, v₁, show (0 : ℕ) < 2 * 1 by omega, show (1 : ℕ) < 2 * 1 by omega,
    ↓reduceIte]; ring

/-- Exact $K_s$-density formula for `oneHalfEdgeWeightedGraph` when $2 \le s$. -/
theorem oneHalfEdgeWeightedGraph_cliqueDensity {r s : ℕ} (hr : 3 ≤ r) (hs : 2 ≤ s)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : 2 * p ≤ 1) :
    (oneHalfEdgeWeightedGraph r hr p hp0 hp1).cliqueDensity s =
      (s.factorial : ℝ) * oneHalfEdgeDensityPoly r s p := by
  let R := oneHalfEdgeWeightedGraph r hr p hp0 hp1
  rw [R.cliqueDensity_eq_factorial_mul_sum_powersetCard_aux s]; congr 1
  let v₀ : Fin r := ⟨0, by omega⟩; let v₁ : Fin r := ⟨1, by omega⟩
  have hv₀₁ : v₀ ≠ v₁ := fun h ↦ by have := congrArg Fin.val h; norm_num at this
  have hedge : ∀ T : Finset (Fin r),
      ∏ u ∈ T, ∏ v ∈ T.filter (fun v ↦ u < v), R.eWeight u v =
        if v₀ ∈ T ∧ v₁ ∈ T then 1 / 2 else 1 := fun T ↦ by
    rw [prod_sigma']
    have hother : ∀ q ∈ T.sigma (fun u ↦ T.filter (fun v ↦ u < v)),
        q ≠ ⟨v₀, v₁⟩ → R.eWeight q.1 q.2 = 1 := by
      rintro ⟨u, v⟩ hq hne
      have huv : u < v := (mem_filter.mp (mem_sigma.mp hq).2).2
      simp only [R, oneHalfEdgeWeightedGraph, matchingWeightedGraph, matchingEdgeWeight, huv.ne,
        ↓reduceIte]
      exact ite_eq_right_iff.mpr fun ⟨hdiv, hlt⟩ ↦ False.elim <| hne <|
        Sigma.ext (Fin.ext (by dsimp [v₀]; have : u.val < v.val := huv; omega))
          (heq_of_eq (Fin.ext (by dsimp [v₁]; have : u.val < v.val := huv; omega)))
    split_ifs with hboth
    · have hmem : (⟨v₀, v₁⟩ : Σ _ : Fin r, Fin r) ∈ T.sigma (fun u ↦ T.filter (fun v ↦ u < v)) :=
        mem_sigma.mpr ⟨hboth.1, mem_filter.mpr ⟨hboth.2, Fin.lt_def.mpr (by dsimp [v₀, v₁]; omega)⟩⟩
      rw [← mul_prod_erase _ _ hmem, prod_eq_one fun q hq ↦
        hother q (mem_of_mem_erase hq) (ne_of_mem_erase hq), mul_one]
      simp [R, oneHalfEdgeWeightedGraph, matchingWeightedGraph, matchingEdgeWeight, hv₀₁, v₀, v₁]
    · exact prod_eq_one fun q hq ↦ hother q hq fun heq ↦ by
        subst heq; rcases mem_sigma.mp hq with ⟨h1, h2⟩; exact hboth ⟨h1, (mem_filter.mp h2).1⟩
  simp_rw [hedge]; exact sum_powersetCard_twoValued_one hr hs p _ (1 / 2)

/-- Elementary polynomial inequality: `n (1 - u^(n+1)) ≤ (n + 1) (1 - u^n)` for `0 ≤ u ≤ 1`. -/
private lemma mul_one_sub_pow_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (n : ℕ) :
    (n : ℝ) * (1 - u ^ (n + 1)) ≤ ((n + 1 : ℕ) : ℝ) * (1 - u ^ n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hid : ((k + 2 : ℕ) : ℝ) * (1 - u ^ (k + 1)) - ((k + 1 : ℕ) : ℝ) * (1 - u ^ (k + 2)) =
        (1 - u) * (1 - u ^ (k + 1)) +
          u * (((k + 1 : ℕ) : ℝ) * (1 - u ^ k) - (k : ℝ) * (1 - u ^ (k + 1))) := by
      rw [pow_succ u (k + 1), pow_succ u k]; push_cast; ring
    linarith [mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr (pow_le_one₀ (n := k + 1) hu0 hu1)),
      mul_nonneg hu0 (sub_nonneg.mpr ih)]

/-- Purely algebraic domination: for $2 \le s \le r$ and $1/r \le p \le 1/2$,
`oneHalfEdgeDensityPoly r s p ≤ oneHalfEdgeDensityPoly r s (1 / r)`. -/
lemma oneHalfEdgeDensityPoly_le_balanced {r s : ℕ} (hr : 3 ≤ r) (hs : 2 ≤ s) (hsr : s ≤ r)
    {p : ℝ} (hpr : 1 / (r : ℝ) ≤ p) (hp1 : 2 * p ≤ 1) :
    oneHalfEdgeDensityPoly r s p ≤ oneHalfEdgeDensityPoly r s (1 / (r : ℝ)) := by
  set q : ℝ := (1 - 2 * p) / ((r - 2 : ℕ) : ℝ)
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr2pos : (0 : ℝ) < ((r - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr2_sub : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have hq_nn : 0 ≤ q := div_nonneg (by linarith) hr2pos.le
  have hp_nn : 0 ≤ p := le_trans (by positivity) hpr
  have hq_bal : (1 - 2 * (1 / (r : ℝ))) / ((r - 2 : ℕ) : ℝ) = 1 / (r : ℝ) := by
    rw [hr2_sub]; have hne : (r : ℝ) - 2 ≠ 0 := by linarith [hr2_sub ▸ hr2pos]
    field_simp [hrpos.ne', hne]
  have hpart1 : (Nat.choose (r - 2) s : ℝ) * q ^ s +
      2 * (Nat.choose (r - 2) (s - 1) : ℝ) * p * q ^ (s - 1) +
      (Nat.choose (r - 2) (s - 2) : ℝ) * p ^ 2 * q ^ (s - 2) ≤
      (Nat.choose r s : ℝ) * (1 / (r : ℝ)) ^ s := by
    have hvsum : ∑ x : Fin r, twoValuedWeight r 1 p q x = 1 := by
      rw [sum_twoValuedWeight (by omega)]; simp only [Nat.mul_one, q]; field_simp [hr2pos.ne']; ring
    have hmac := esymmSum_le_choose_mul_avg_pow (univ : Finset (Fin r))
      (x := twoValuedWeight r 1 p q) (by omega : 1 ≤ s) (by simpa using hsr)
      (fun x _ ↦ by unfold twoValuedWeight; split_ifs <;> assumption)
    rw [card_univ, Fintype.card_fin, hvsum, esymmSum_def] at hmac
    have hsum := sum_powersetCard_twoValued_one hr hs p q 1
    simp only [ite_self, mul_one, one_mul] at hsum; linarith
  have hpart2 : (Nat.choose (r - 2) s : ℝ) * q ^ s +
      2 * (Nat.choose (r - 2) (s - 1) : ℝ) * p * q ^ (s - 1) ≤
      ((Nat.choose (r - 2) s : ℝ) + 2 * (Nat.choose (r - 2) (s - 1) : ℝ)) * (1 / (r : ℝ)) ^ s := by
    by_cases hsr1 : s = r
    · rw [hsr1, Nat.choose_eq_zero_of_lt (by omega : r - 2 < r),
        Nat.choose_eq_zero_of_lt (by omega : r - 2 < r - 1)]; simp
    · set u : ℝ := (r : ℝ) * q
      have hu0 : 0 ≤ u := mul_nonneg hrpos.le hq_nn
      have hu1 : u ≤ 1 := by
        have hpr' : 1 ≤ p * (r : ℝ) := (div_le_iff₀ hrpos).mp hpr
        rw [show u = (r : ℝ) * (1 - 2 * p) / ((r - 2 : ℕ) : ℝ) by simp [u, q, mul_div_assoc],
          div_le_one hr2pos, hr2_sub]; linarith
      have hpow_ineq := mul_one_sub_pow_le hu0 hu1 (s - 1)
      rw [show s - 1 + 1 = s by omega] at hpow_ineq
      have hcho : (Nat.choose (r - 2) s : ℝ) * (s : ℝ) =
          (Nat.choose (r - 2) (s - 1) : ℝ) * ((r : ℝ) - 1 - (s : ℝ)) := by
        have hreal : (Nat.choose (r - 2) s : ℝ) * (s : ℝ) =
            (Nat.choose (r - 2) (s - 1) : ℝ) * ((r - 2 - (s - 1) : ℕ) : ℝ) := by
          exact_mod_cast (by simpa [show s - 1 + 1 = s by omega] using
            Nat.choose_succ_right_eq (r - 2) (s - 1) :
            (r - 2).choose s * s = (r - 2).choose (s - 1) * (r - 2 - (s - 1)))
        rwa [Nat.cast_sub (by omega), hr2_sub, Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one,
          show (r : ℝ) - 2 - ((s : ℝ) - 1) = (r : ℝ) - 1 - (s : ℝ) by ring] at hreal
      have hcoef : (s : ℝ) * (((r - 2 : ℕ) : ℝ) * (Nat.choose (r - 2) (s - 1) : ℝ) -
            (Nat.choose (r - 2) s : ℝ)) ≤
          ((s - 1 : ℕ) : ℝ) * (r : ℝ) * (Nat.choose (r - 2) (s - 1) : ℝ) := by
        rw [hr2_sub, Nat.cast_sub (by omega : 1 ≤ s)]; push_cast
        have hc_nn : (0 : ℝ) ≤ (Nat.choose (r - 2) (s - 1) : ℝ) := Nat.cast_nonneg _
        have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
        nlinarith
      have hdiff_nn : 0 ≤ (r : ℝ) * (Nat.choose (r - 2) (s - 1) : ℝ) * (1 - u ^ (s - 1)) -
          (((r - 2 : ℕ) : ℝ) * (Nat.choose (r - 2) (s - 1) : ℝ) - (Nat.choose (r - 2) s : ℝ)) *
            (1 - u ^ s) := by
        refine nonneg_of_mul_nonneg_right ?_ (Nat.cast_pos.mpr (by omega : 0 < s))
        nlinarith [mul_le_mul_of_nonneg_left hpow_ineq
            (mul_nonneg hrpos.le (Nat.cast_nonneg ((r - 2).choose (s - 1)))),
          mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr (pow_le_one₀ (n := s) hu0 hu1))]
      have hus : u * u ^ (s - 1) = u ^ s := by rw [← pow_succ', show s - 1 + 1 = s by omega]
      have h2p : (r : ℝ) * (2 * p) = (r : ℝ) - ((r - 2 : ℕ) : ℝ) * u := by
        dsimp only [u, q]; field_simp [hr2pos.ne']; ring
      have heq : (r : ℝ) ^ s * ((Nat.choose (r - 2) s : ℝ) * q ^ s +
          2 * (Nat.choose (r - 2) (s - 1) : ℝ) * p * q ^ (s - 1)) =
          (Nat.choose (r - 2) s : ℝ) * u ^ s + (Nat.choose (r - 2) (s - 1) : ℝ) *
            ((r : ℝ) - ((r - 2 : ℕ) : ℝ) * u) * u ^ (s - 1) := by
        have hrqs : (r : ℝ) ^ s * q ^ s = u ^ s := by rw [← mul_pow]
        have hrq1 : (r : ℝ) ^ s * (2 * p * q ^ (s - 1)) =
            ((r : ℝ) - ((r - 2 : ℕ) : ℝ) * u) * u ^ (s - 1) := by
          rw [show (r : ℝ) ^ s = (r : ℝ) * (r : ℝ) ^ (s - 1) by
            rw [← pow_succ', show s - 1 + 1 = s by omega],
            show u = (r : ℝ) * q from rfl, mul_pow, ← h2p]; ring
        linear_combination (Nat.choose (r - 2) s : ℝ) * hrqs +
          (Nat.choose (r - 2) (s - 1) : ℝ) * hrq1
      have hid_u : (Nat.choose (r - 2) s : ℝ) + 2 * (Nat.choose (r - 2) (s - 1) : ℝ) -
          ((Nat.choose (r - 2) s : ℝ) * u ^ s + (Nat.choose (r - 2) (s - 1) : ℝ) *
            ((r : ℝ) - ((r - 2 : ℕ) : ℝ) * u) * u ^ (s - 1)) =
          (r : ℝ) * (Nat.choose (r - 2) (s - 1) : ℝ) * (1 - u ^ (s - 1)) -
            (((r - 2 : ℕ) : ℝ) * (Nat.choose (r - 2) (s - 1) : ℝ) -
              (Nat.choose (r - 2) s : ℝ)) * (1 - u ^ s) := by
        rw [hr2_sub]; linear_combination (Nat.choose (r - 2) (s - 1) : ℝ) * ((r : ℝ) - 2) * hus
      rw [show (1 / (r : ℝ)) ^ s = ((r : ℝ) ^ s)⁻¹ by simp [one_div], ← div_eq_mul_inv,
        le_div_iff₀ (pow_pos hrpos s), mul_comm, heq]
      linarith
  have hpascal : (Nat.choose r s : ℝ) = (Nat.choose (r - 2) s : ℝ) +
      2 * (Nat.choose (r - 2) (s - 1) : ℝ) + (Nat.choose (r - 2) (s - 2) : ℝ) := by
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 2 := ⟨s - 2, by omega⟩
    exact_mod_cast (by simp only [Nat.choose_succ_succ]; ring :
      (r' + 2).choose (s' + 2) = r'.choose (s' + 2) + 2 * r'.choose (s' + 1) + r'.choose s')
  have hpow1 : (1 / (r : ℝ)) * (1 / (r : ℝ)) ^ (s - 1) = (1 / (r : ℝ)) ^ s := by
    rw [← pow_succ', show s - 1 + 1 = s by omega]
  have hpow2 : (1 / (r : ℝ)) ^ 2 * (1 / (r : ℝ)) ^ (s - 2) = (1 / (r : ℝ)) ^ s := by
    rw [← pow_add, show 2 + (s - 2) = s by omega]
  have hbal : oneHalfEdgeDensityPoly r s (1 / (r : ℝ)) =
      ((Nat.choose (r - 2) s : ℝ) + 2 * (Nat.choose (r - 2) (s - 1) : ℝ) +
        (1 / 2 : ℝ) * (Nat.choose (r - 2) (s - 2) : ℝ)) * (1 / (r : ℝ)) ^ s := by
    unfold oneHalfEdgeDensityPoly; dsimp only; rw [hq_bal]
    linear_combination 2 * (Nat.choose (r - 2) (s - 1) : ℝ) * hpow1 +
      (1 / 2 : ℝ) * (Nat.choose (r - 2) (s - 2) : ℝ) * hpow2
  rw [hbal]; unfold oneHalfEdgeDensityPoly; dsimp only; rw [hpascal] at hpart1; linarith

end WeightedBounds

/-! ### 3. Graph-to-Weighted Upper Bound for $(b, a)$-Partitions -/

section GraphPartitionBridge

/-- Helper: a finite sum of real sequences converging to `0` converges to `0`. -/
private lemma tendsto_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simpa [sum_insert ha] using (hf a (mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

/-- Exact relation between `interedges` cardinality and `edgeDensity`, valid even for empty sets. -/
private lemma card_interedges_eq_edgeDensity_mul {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    ((G.interedges A B).card : ℝ) = (G.edgeDensity A B : ℝ) * (A.card : ℝ) * (B.card : ℝ) := by
  by_cases hA : A = ∅
  · subst hA; simp
  · by_cases hB : B = ∅
    · subst hB; simp [SimpleGraph.interedges_def]
    · have hA0 : (A.card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (nonempty_iff_ne_empty.mpr hA).card_pos.ne'
      have hB0 : (B.card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (nonempty_iff_ne_empty.mpr hB).card_pos.ne'
      rw [SimpleGraph.edgeDensity_def, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast,
        Rat.cast_natCast, Rat.cast_natCast]; field_simp [hA0, hB0]

/-- Helper: bound any set `S` of labelled `s`-tuples whose vertices at `i ≠ j` form an edge
between `A` and `B` and remaining vertices at `k` lie in `C k`. -/
private lemma card_cliques_pair_le {n s : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {i j : Fin s} (hij : i ≠ j) (A B : Finset (Fin n)) (C : Fin s → Finset (Fin n))
    (S : Finset (Fin s → Fin n))
    (hS : ∀ f ∈ S, G.Adj (f i) (f j) ∧ f i ∈ A ∧ f j ∈ B ∧ ∀ k, k ≠ i → k ≠ j → f k ∈ C k) :
    (S.card : ℝ) ≤ (G.edgeDensity A B : ℝ) * (A.card : ℝ) * (B.card : ℝ) *
      ∏ k ∈ (univ.erase i).erase j, ((C k).card : ℝ) := by
  let Rest := {k : Fin s // k ≠ i ∧ k ≠ j}
  have hnat : S.card ≤
      (G.interedges A B).card * (Fintype.piFinset (fun k : Rest ↦ C k.val)).card := by
    rw [← card_product]
    refine card_le_card_of_injOn (fun f ↦ ((f i, f j), fun k : Rest ↦ f k.val))
      (fun f hf ↦ by
        rcases hS f hf with ⟨hadj, hi, hj, hk⟩
        exact mem_product.mpr ⟨(G.mk_mem_interedges_iff).mpr ⟨hi, hj, hadj⟩,
          Fintype.mem_piFinset.mpr fun k ↦ hk k.val k.property.1 k.property.2⟩)
      (fun f₁ _ f₂ _ heq ↦ funext fun k ↦ by
        by_cases hki : k = i
        · subst hki; exact congrArg (fun x ↦ x.1.1) heq
        · by_cases hkj : k = j
          · subst hkj; exact congrArg (fun x ↦ x.1.2) heq
          · exact congrFun (congrArg Prod.snd heq) ⟨k, hki, hkj⟩)
  have hreal : (S.card : ℝ) ≤ ((G.interedges A B).card : ℝ) *
      ∏ k ∈ (univ.erase i).erase j, ((C k).card : ℝ) := by
    rw [← prod_bij (fun (k : Rest) _ ↦ k.val)
      (fun k _ ↦ mem_erase.mpr ⟨k.property.2, mem_erase.mpr ⟨k.property.1, mem_univ _⟩⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun k hk ↦ ⟨⟨k, (mem_erase.mp (mem_erase.mp hk).2).1, (mem_erase.mp hk).1⟩, mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)]
    simpa [Fintype.card_piFinset] using (Nat.cast_le (α := ℝ)).mpr hnat
  rwa [card_interedges_eq_edgeDensity_mul] at hreal

/-- Bound on labelled `s`-cliques in `G` that place two vertices in the same part of a partition
`U : ι → Finset (Fin n)`. -/
private lemma card_labelledCliques_noninj_le {n s : ℕ} (hs : 2 ≤ s)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : ι → Finset (Fin n)) (partOf : Fin n → ι) (hpart : ∀ v, v ∈ U (partOf v)) :
    (((univ.filter (fun f : Fin s → Fin n ↦ ∀ i j, i ≠ j → G.Adj (f i) (f j))).filter
      (fun f ↦ ¬ Function.Injective (partOf ∘ f))).card : ℝ) ≤
      (s : ℝ) ^ 2 * (∑ p : ι, (G.edgeDensity (U p) (U p) : ℝ)) * (n : ℝ) ^ s := by
  let Cliques := univ.filter (fun f : Fin s → Fin n ↦ ∀ i j, i ≠ j → G.Adj (f i) (f j))
  let Pairs := (univ : Finset (Fin s × Fin s)).filter (fun ij ↦ ij.1 ≠ ij.2)
  let Bad : (Fin s × Fin s) × ι → Finset (Fin s → Fin n) := fun q ↦
    Cliques.filter (fun f ↦ f q.1.1 ∈ U q.2 ∧ f q.1.2 ∈ U q.2)
  have hsub : Cliques.filter (fun f ↦ ¬ Function.Injective (partOf ∘ f)) ⊆
      (Pairs ×ˢ (univ : Finset ι)).biUnion Bad := fun f hf ↦ by
    rcases mem_filter.mp hf with ⟨hfC, hni⟩
    simp only [Function.Injective, Function.comp_apply, not_forall] at hni
    rcases hni with ⟨i, j, heq, hij⟩
    exact mem_biUnion.mpr ⟨⟨⟨i, j⟩, partOf (f i)⟩,
      mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hij⟩, mem_univ _⟩,
      mem_filter.mpr ⟨hfC, hpart (f i), heq ▸ hpart (f j)⟩⟩
  have hbad : ∀ q ∈ Pairs ×ˢ (univ : Finset ι),
      ((Bad q).card : ℝ) ≤ (G.edgeDensity (U q.2) (U q.2) : ℝ) * (n : ℝ) ^ s := by
    rintro ⟨⟨i, j⟩, p⟩ hq
    have hij : i ≠ j := (mem_filter.mp (mem_product.mp hq).1).2
    have hle := card_cliques_pair_le G hij (U p) (U p) (fun _ ↦ univ) (Bad ((i, j), p))
      fun f hf ↦ by
        rcases mem_filter.mp hf with ⟨hfC, hfi, hfj⟩
        exact ⟨(mem_filter.mp hfC).2 i j hij, hfi, hfj, fun _ _ _ ↦ mem_univ _⟩
    have herase : ((univ.erase i).erase j).card = s - 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hij.symm, mem_univ _⟩),
        card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]; omega
    simp only [card_univ, Fintype.card_fin, prod_const, herase] at hle
    have hUn : ((U p).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (card_le_univ (U p)).trans_eq (Fintype.card_fin n)
    have hd_nn : (0 : ℝ) ≤ (G.edgeDensity (U p) (U p) : ℝ) := by
      exact_mod_cast Rel.edgeDensity_nonneg G.Adj (U p) (U p)
    calc ((Bad ((i, j), p)).card : ℝ)
        ≤ (G.edgeDensity (U p) (U p) : ℝ) * (n : ℝ) * (n : ℝ) * (n : ℝ) ^ (s - 2) :=
          hle.trans (by gcongr)
      _ = (G.edgeDensity (U p) (U p) : ℝ) * (n : ℝ) ^ s := by
          rw [mul_assoc, mul_assoc, ← pow_succ', ← pow_succ', show s - 2 + 1 + 1 = s by omega]
  have hcard_real : ((Cliques.filter (fun f ↦ ¬ Function.Injective (partOf ∘ f))).card : ℝ) ≤
      ∑ q ∈ Pairs ×ˢ (univ : Finset ι), ((Bad q).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  refine hcard_real.trans ((sum_le_sum hbad).trans ?_)
  rw [sum_product]; dsimp only; rw [sum_const, nsmul_eq_mul, ← sum_mul, ← mul_assoc]
  have hPairs_le : (Pairs.card : ℝ) ≤ (s : ℝ) ^ 2 := by
    exact_mod_cast ((card_filter_le _ _).trans_eq (by simp [sq]) : Pairs.card ≤ s ^ 2)
  have hsum_nn : 0 ≤ ∑ p : ι, (G.edgeDensity (U p) (U p) : ℝ) :=
    sum_nonneg fun p _ ↦ by exact_mod_cast Rel.edgeDensity_nonneg G.Adj (U p) (U p)
  gcongr

/-- Trivial and pairwise edge-density fiber bounds for a fixed part profile `τ : Fin s → ι`. -/
private lemma card_labelledCliques_fiber_le {n s : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {ι : Type*} [DecidableEq ι] (U : ι → Finset (Fin n))
    (partOf : Fin n → ι) (hpart : ∀ v, v ∈ U (partOf v)) (τ : Fin s → ι) :
    (((univ.filter (fun f : Fin s → Fin n ↦ ∀ i j, i ≠ j → G.Adj (f i) (f j))).filter
      (fun f ↦ partOf ∘ f = τ)).card : ℝ) ≤ ∏ i : Fin s, ((U (τ i)).card : ℝ) := by
  have hsub : (univ.filter (fun f : Fin s → Fin n ↦ ∀ i j, i ≠ j → G.Adj (f i) (f j))).filter
      (fun f ↦ partOf ∘ f = τ) ⊆ Fintype.piFinset (fun i : Fin s ↦ U (τ i)) := fun f hf ↦ by
    rw [Fintype.mem_piFinset]; intro i; exact (congrFun (mem_filter.mp hf).2 i) ▸ hpart (f i)
  exact_mod_cast (card_le_card hsub).trans_eq (Fintype.card_piFinset _)

private lemma card_labelledCliques_fiber_le_pair {n s : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {ι : Type*} [DecidableEq ι] (U : ι → Finset (Fin n))
    (partOf : Fin n → ι) (hpart : ∀ v, v ∈ U (partOf v)) (τ : Fin s → ι)
    {i₀ j₀ : Fin s} (hij : i₀ ≠ j₀) :
    (((univ.filter (fun f : Fin s → Fin n ↦ ∀ i j, i ≠ j → G.Adj (f i) (f j))).filter
      (fun f ↦ partOf ∘ f = τ)).card : ℝ) ≤
      (G.edgeDensity (U (τ i₀)) (U (τ j₀)) : ℝ) * ∏ i : Fin s, ((U (τ i)).card : ℝ) := by
  let Fiber := (univ.filter (fun f : Fin s → Fin n ↦ ∀ i j, i ≠ j → G.Adj (f i) (f j)))
    |>.filter (fun f ↦ partOf ∘ f = τ)
  have hle := card_cliques_pair_le G hij (U (τ i₀)) (U (τ j₀)) (fun k ↦ U (τ k)) Fiber fun f hf ↦ by
    rcases mem_filter.mp hf with ⟨hfC, hτ⟩
    exact ⟨(mem_filter.mp hfC).2 i₀ j₀ hij, (congrFun hτ i₀) ▸ hpart (f i₀),
      (congrFun hτ j₀) ▸ hpart (f j₀), fun k _ _ ↦ (congrFun hτ k) ▸ hpart (f k)⟩
  have hprod_eq : ∏ i : Fin s, ((U (τ i)).card : ℝ) = ((U (τ i₀)).card : ℝ) *
      (((U (τ j₀)).card : ℝ) * ∏ k ∈ (univ.erase i₀).erase j₀, ((U (τ k)).card : ℝ)) := by
    rw [← mul_prod_erase univ (fun i ↦ ((U (τ i)).card : ℝ)) (mem_univ i₀),
      ← mul_prod_erase (univ.erase i₀) (fun i ↦ ((U (τ i)).card : ℝ))
        (mem_erase.mpr ⟨hij.symm, mem_univ _⟩)]
  rw [hprod_eq]; linarith

/-- Helper: flatten a two-level `(Vpart, Vsub)` partition into a pairwise-disjoint covering
partition `U : (Σ i, Fin (bPart i)) → Finset (Fin n)` with total size `n`. -/
private lemma flatPartition_props {n a : ℕ} {bPart : Fin a → ℕ}
    {Vpart : Fin a → Finset (Fin n)} {Vsub : (i : Fin a) → Fin (bPart i) → Finset (Fin n)}
    (hVdisj : ∀ i j, i ≠ j → Disjoint (Vpart i) (Vpart j)) (hVcov : univ.biUnion Vpart = univ)
    (hsub : ∀ i, (∀ j k, j ≠ k → Disjoint (Vsub i j) (Vsub i k)) ∧
      univ.biUnion (Vsub i) = Vpart i) :
    let U : (Σ i : Fin a, Fin (bPart i)) → Finset (Fin n) := fun p ↦ Vsub p.1 p.2
    univ.biUnion U = univ ∧ ∑ p, (U p).card = n := by
  intro U
  have hUdisj : ∀ p q : Σ i : Fin a, Fin (bPart i), p ≠ q → Disjoint (U p) (U q) := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hpq
    by_cases hi : i₁ = i₂
    · subst hi; exact (hsub i₁).1 j₁ j₂ (fun h ↦ hpq (congrArg _ h))
    · exact (hVdisj i₁ i₂ hi).mono
        ((hsub i₁).2 ▸ subset_biUnion_of_mem (Vsub i₁) (mem_univ j₁))
        ((hsub i₂).2 ▸ subset_biUnion_of_mem (Vsub i₂) (mem_univ j₂))
  have hUcov : univ.biUnion U = univ := by
    ext v; simp only [mem_biUnion, mem_univ, true_and, iff_true]
    rcases mem_biUnion.mp (hVcov.symm ▸ mem_univ v) with ⟨i, _, hvi⟩
    rcases mem_biUnion.mp ((hsub i).2.symm ▸ hvi) with ⟨j, _, hvj⟩; exact ⟨⟨i, j⟩, hvj⟩
  exact ⟨hUcov, by
    rw [← card_biUnion (fun p _ q _ hpq ↦ hUdisj p q hpq), hUcov, card_univ, Fintype.card_fin]⟩

/-- Helper: bound `graphCliqueDensity G s` by splitting labelled `s`-cliques into injective and
non-injective part profiles under a covering partition `U : ι → Finset (Fin n)`. -/
private lemma graphCliqueDensity_le_of_partition {n s : ℕ} (hs : 2 ≤ s) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (U : ι → Finset (Fin n))
    (hcov : univ.biUnion U = univ) {M : ℝ}
    (hinj : ∀ (partOf : Fin n → ι), (∀ v, v ∈ U (partOf v)) →
      ∑ τ ∈ (univ : Finset (Fin s → ι)).filter Function.Injective,
        (((univ.filter (fun f : Fin s → Fin n ↦ ∀ i j, i ≠ j → G.Adj (f i) (f j))).filter
          (fun f ↦ partOf ∘ f = τ)).card : ℝ) ≤ M * (n : ℝ) ^ s) :
    graphCliqueDensity G s ≤ M + (s : ℝ) ^ 2 * ∑ p : ι, (G.edgeDensity (U p) (U p) : ℝ) := by
  classical
  choose partOf hpartOf using fun v : Fin n ↦ mem_biUnion.mp (hcov.symm ▸ mem_univ v)
  let Cliques := univ.filter (fun f : Fin s → Fin n ↦ ∀ i j, i ≠ j → G.Adj (f i) (f j))
  have hsplit : (Cliques.card : ℝ) =
      ((Cliques.filter (fun f ↦ Function.Injective (partOf ∘ f))).card : ℝ) +
      ((Cliques.filter (fun f ↦ ¬ Function.Injective (partOf ∘ f))).card : ℝ) := by
    exact_mod_cast (card_filter_add_card_filter_not
      (s := Cliques) (fun f ↦ Function.Injective (partOf ∘ f))).symm
  have hnoninj := card_labelledCliques_noninj_le hs G U partOf (fun v ↦ (hpartOf v).2)
  have hfib : ((Cliques.filter (fun f ↦ Function.Injective (partOf ∘ f))).card : ℝ) =
      ∑ τ ∈ (univ : Finset (Fin s → ι)).filter Function.Injective,
        ((Cliques.filter (fun f ↦ partOf ∘ f = τ)).card : ℝ) := by
    rw [card_eq_sum_card_fiberwise (s := Cliques.filter (fun f ↦ Function.Injective (partOf ∘ f)))
      (t := (univ : Finset (Fin s → ι)).filter Function.Injective)
      (f := fun f ↦ partOf ∘ f) fun f hf ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2⟩,
      Nat.cast_sum]
    refine sum_congr rfl fun τ hτ ↦ congrArg (Nat.cast : ℕ → ℝ) (congrArg card ?_)
    ext f; simp only [mem_filter]
    exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩,
      fun ⟨h1, h3⟩ ↦ ⟨⟨h1, h3.symm ▸ (mem_filter.mp hτ).2⟩, h3⟩⟩
  rw [graphCliqueDensity_def, labelledCliqueCount_def, Fintype.card_fin,
    div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hn) s)]
  linarith [hinj partOf (fun v ↦ (hpartOf v).2)]

/-- Helper: transfer an eventual `graphCliqueDensity` upper bound `≤ B + ε` to a `limsup` upper
bound `≤ B` on `chooseCliqueDensity`. -/
private lemma limsup_chooseCliqueDensity_le_of_eventually
    {s : ℕ} {B : ℝ} (G : (n : ℕ) → SimpleGraph (Fin n)) [∀ n, DecidableRel (G n).Adj]
    (hbound : ∀ ε > 0, ∀ᶠ n in atTop, graphCliqueDensity (G n) s ≤ B + ε) :
    limsup (fun n ↦ chooseCliqueDensity (G n) s) atTop ≤ B := by
  refine le_of_forall_pos_le_add fun ε hε ↦ limsup_le_of_le
    (isCoboundedUnder_le_of_le atTop fun n ↦ chooseCliqueDensity_nonneg (G n) s) ?_
  filter_upwards [hbound (ε / 2) (half_pos hε),
    (tendsto_pow_div_descFactorial s).eventually (ge_mem_nhds (by linarith : (1 : ℝ) < 1 + ε / 2)),
    eventually_ge_atTop s] with n hgn hrn hns
  rw [chooseCliqueDensity_eq_pow_div_descFactorial_mul_graphCliqueDensity (G n)
    (by simpa using hns), Fintype.card_fin]
  have hle1 := graphCliqueDensity_le_one (G n) s
  have hnn := graphCliqueDensity_nonneg (G n) s
  calc ((n : ℝ) ^ s / (Nat.descFactorial n s : ℝ)) * graphCliqueDensity (G n) s
      ≤ (1 + ε / 2) * graphCliqueDensity (G n) s := mul_le_mul_of_nonneg_right hrn hnn
    _ = graphCliqueDensity (G n) s + (ε / 2) * graphCliqueDensity (G n) s := by ring
    _ ≤ (B + ε / 2) + (ε / 2) * 1 := by gcongr
    _ = B + ε := by ring

/-- **Graph-to-weighted Maclaurin upper bound**: any graph family admitting a $(b, a)$-partition
has asymptotic $K_s$-density at most $d_{K_s}(K_b^w)$ for $2 \le s \le b$. -/
theorem limsup_chooseCliqueDensity_le_completeBalanced_of_admitsGraphPartition
    {s b a : ℕ} (hs : 2 ≤ s) (hsb : s ≤ b)
    (G : (n : ℕ) → SimpleGraph (Fin n)) [∀ n, DecidableRel (G n).Adj]
    (hpart : AdmitsGraphPartition G b a) :
    limsup (fun n ↦ chooseCliqueDensity (G n) s) atTop ≤
      (completeBalancedWeightedGraph b (by omega)).cliqueDensity s := by
  classical
  rcases hpart with ⟨_, _, bPart, _, hbSum, Vpart, Vsub, hev_part, _, hdiag, _⟩
  let ι := Σ i : Fin a, Fin (bPart i)
  let U : (n : ℕ) → ι → Finset (Fin n) := fun n p ↦ Vsub n p.1 p.2
  have hι_card : Fintype.card ι = b := by simp [ι, hbSum]
  have herr_tendsto :
      Tendsto (fun n ↦ (s : ℝ) ^ 2 * ∑ p : ι, ((G n).edgeDensity (U n p) (U n p) : ℝ))
        atTop (𝓝 0) := by
    simpa using (tendsto_sum_zero univ fun p _ ↦ hdiag p.1 p.2).const_mul ((s : ℝ) ^ 2)
  refine limsup_chooseCliqueDensity_le_of_eventually G fun ε hε ↦ ?_
  filter_upwards [hev_part, herr_tendsto.eventually (ge_mem_nhds hε),
    eventually_ge_atTop 1] with n ⟨hVdisj, hVcov, hsub⟩ herr hn1
  obtain ⟨hUcov, hUsum⟩ := flatPartition_props hVdisj hVcov fun i ↦ ⟨(hsub i).1, (hsub i).2.1⟩
  refine (graphCliqueDensity_le_of_partition hs hn1 (G n) (U n) hUcov ?_).trans (by linarith)
  intro partOf hpartOf
  refine (sum_le_sum fun τ _ ↦ card_labelledCliques_fiber_le (G n) (U n) partOf hpartOf τ).trans ?_
  rw [sum_inj_prod_eq_factorial_mul_esymmSum (fun p ↦ ((U n p).card : ℝ)) s]
  have hUreal : ∑ p : ι, ((U n p).card : ℝ) = (n : ℝ) := by exact_mod_cast hUsum
  simpa [hUreal] using factorial_mul_esymmSum_le_completeBalanced (x := fun p ↦ ((U n p).card : ℝ))
    hι_card (by omega) hsb (fun p ↦ Nat.cast_nonneg _)

/-- Helper: AM-GM + Maclaurin + algebraic domination for an $r$-element probability distribution
`x : ι → ℝ` with one weight-$1/2$ pair `(p₀, p₁)`. -/
private lemma pair_half_sum_le_sSup_weightedPartition {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r s : ℕ} (hs : 3 ≤ s) (hsr : s ≤ r) (hι : Fintype.card ι = r)
    {p₀ p₁ : ι} (hp₀₁ : p₀ ≠ p₁) {x : ι → ℝ} (hx_nn : ∀ p, 0 ≤ x p) (hx_sum : ∑ p, x p = 1) :
    (s.factorial : ℝ) * ∑ T ∈ (univ : Finset ι).powersetCard s,
        (∏ v ∈ T, x v) * (if p₀ ∈ T ∧ p₁ ∈ T then (1 / 2 : ℝ) else 1) ≤
      sSup {d : ℝ | ∃ R : WeightedGraph (Fin r),
        R.AdmitsWeightedPartition s r (r - 1) ∧ R.cliqueDensity s = d} := by
  let W : Finset ι := ((univ : Finset ι).erase p₀).erase p₁
  have hp₁m : p₁ ∈ (univ : Finset ι).erase p₀ := mem_erase.mpr ⟨hp₀₁.symm, mem_univ _⟩
  have hWcard : W.card = r - 2 := by
    rw [card_erase_of_mem hp₁m, card_erase_of_mem (mem_univ p₀), card_univ, hι]; omega
  set p : ℝ := (x p₀ + x p₁) / 2
  have hp0 : 0 ≤ p := by dsimp only [p]; linarith [hx_nn p₀, hx_nn p₁]
  have hWsum : ∑ v ∈ W, x v = 1 - 2 * p := by
    have h := hx_sum
    rw [← add_sum_erase univ x (mem_univ p₀), ← add_sum_erase (univ.erase p₀) x hp₁m] at h
    dsimp only [p]; linarith
  have hp1 : 2 * p ≤ 1 := by
    have : 0 ≤ ∑ v ∈ W, x v := sum_nonneg fun v _ ↦ hx_nn v; linarith
  have hprod_le_sq : x p₀ * x p₁ ≤ p ^ 2 := by
    dsimp only [p]; nlinarith [sq_nonneg (x p₀ - x p₁)]
  have hpoly_le : ∑ T ∈ (univ : Finset ι).powersetCard s,
        (∏ v ∈ T, x v) * (if p₀ ∈ T ∧ p₁ ∈ T then (1 / 2 : ℝ) else 1) ≤
      oneHalfEdgeDensityPoly r s p := by
    rw [sum_powersetCard_ite_pair hp₀₁ (by omega) x (1 / 2)]
    have hm0 := esymmSum_le_choose_mul_avg_pow_all W s (fun v _ ↦ hx_nn v)
    have hm1 := esymmSum_le_choose_mul_avg_pow_all W (s - 1) (fun v _ ↦ hx_nn v)
    have hm2 := esymmSum_le_choose_mul_avg_pow_all W (s - 2) (fun v _ ↦ hx_nn v)
    rw [hWcard, hWsum] at hm0 hm1 hm2
    have hnn2 : 0 ≤ W.esymmSum (s - 2) x := esymmSum_nonneg W (s - 2) fun v _ ↦ hx_nn v
    have h1 : (x p₀ + x p₁) * W.esymmSum (s - 1) x ≤ 2 * p *
        ((Nat.choose (r - 2) (s - 1) : ℝ) * ((1 - 2 * p) / ((r - 2 : ℕ) : ℝ)) ^ (s - 1)) := by
      rw [show x p₀ + x p₁ = 2 * p by dsimp only [p]; ring]; gcongr
    have h2 : (1 / 2 : ℝ) * (x p₀ * x p₁) * W.esymmSum (s - 2) x ≤ (1 / 2 : ℝ) * p ^ 2 *
        ((Nat.choose (r - 2) (s - 2) : ℝ) * ((1 - 2 * p) / ((r - 2 : ℕ) : ℝ)) ^ (s - 2)) :=
      (by gcongr : (1 / 2 : ℝ) * (x p₀ * x p₁) * W.esymmSum (s - 2) x ≤
        (1 / 2 : ℝ) * p ^ 2 * W.esymmSum (s - 2) x).trans (by gcongr)
    unfold oneHalfEdgeDensityPoly; dsimp only; linarith
  set p' : ℝ := min p (1 / (r : ℝ))
  have hp'0 : 0 ≤ p' := le_min hp0 (by positivity)
  have hp'1 : 2 * p' ≤ 1 := by
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast (by omega : 2 ≤ r)
    have : 2 * (1 / (r : ℝ)) ≤ 1 := mul_one_div 2 (r : ℝ) ▸ (div_le_one (by linarith)).mpr hr2
    linarith [min_le_right p (1 / (r : ℝ))]
  have hopt : oneHalfEdgeDensityPoly r s p ≤ oneHalfEdgeDensityPoly r s p' := by
    by_cases hle : p ≤ 1 / (r : ℝ)
    · rw [show p' = p from min_eq_left hle]
    · rw [show p' = 1 / (r : ℝ) from min_eq_right (le_of_not_ge hle)]
      exact oneHalfEdgeDensityPoly_le_balanced (by omega) (by omega) hsr (le_of_not_ge hle) hp1
  refine (mul_le_mul_of_nonneg_left (hpoly_le.trans hopt) (Nat.cast_nonneg _)).trans ?_
  rw [← oneHalfEdgeWeightedGraph_cliqueDensity (by omega) (by omega) hp'0 hp'1]
  exact le_csSup ⟨1, by rintro _ ⟨R, _, rfl⟩; exact R.cliqueDensity_le_one s⟩
    ⟨oneHalfEdgeWeightedGraph r (by omega) p' hp'0 hp'1,
      oneHalfEdgeWeightedGraph_admitsWeightedPartition hs hsr hp'0 (min_le_right _ _), rfl⟩

/-- **Graph-to-weighted supremum bridge for $t \ge 2s$ ($s \ge 3$)**: any graph family admitting
a $(\lfloor t/2 \rfloor, t - 1 - \lfloor t/2 \rfloor)$-partition has asymptotic $K_s$-density at
most the supremum of $d_{K_s}(R)$ over weighted graphs $R$ admitting a weighted
$(\lfloor t/2 \rfloor, t - 1 - \lfloor t/2 \rfloor)$-partition. -/
theorem limsup_chooseCliqueDensity_le_sSup_weightedPartition
    {s t : ℕ} (hs : 3 ≤ s) (ht : 2 * s ≤ t)
    (G : (n : ℕ) → SimpleGraph (Fin n)) [∀ n, DecidableRel (G n).Adj]
    (hpart : AdmitsGraphPartition G (t / 2) (t - 1 - t / 2)) :
    limsup (fun n ↦ chooseCliqueDensity (G n) s) atTop ≤
      sSup {d : ℝ | ∃ R : WeightedGraph (Fin (t / 2)),
        R.AdmitsWeightedPartition s (t / 2) (t - 1 - t / 2) ∧ R.cliqueDensity s = d} := by
  classical
  set r : ℕ := t / 2; have hsr : s ≤ r := by omega
  by_cases hodd : t % 2 = 1
  · rw [show t - 1 - r = r by omega] at hpart ⊢
    exact (limsup_chooseCliqueDensity_le_completeBalanced_of_admitsGraphPartition (by omega) hsr G
      hpart).trans (le_csSup ⟨1, by rintro _ ⟨R, _, rfl⟩; exact R.cliqueDensity_le_one s⟩
        ⟨completeBalancedWeightedGraph r (by omega),
          completeBalancedWeightedGraph_admitsWeightedPartition (by omega) hsr, rfl⟩)
  · rw [show t - 1 - r = r - 1 by omega] at hpart ⊢
    rcases hpart with ⟨_, _, bPart, _, hbSum, Vpart, Vsub, hev_part, _, hdiag, hcross⟩
    let ι := Σ i : Fin (r - 1), Fin (bPart i)
    let U : (n : ℕ) → ι → Finset (Fin n) := fun n p ↦ Vsub n p.1 p.2
    have hι_card : Fintype.card ι = r := by simp [ι, hbSum]
    have hex_i0 : ∃ i₀ : Fin (r - 1), 2 ≤ bPart i₀ := by
      by_contra hall; push Not at hall
      have hle : ∑ i : Fin (r - 1), bPart i ≤ ∑ _i : Fin (r - 1), 1 :=
        sum_le_sum fun i _ ↦ by have := hall i; omega
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hle; omega
    rcases hex_i0 with ⟨i₀, hi₀⟩
    let p₀ : ι := ⟨i₀, ⟨0, by omega⟩⟩; let p₁ : ι := ⟨i₀, ⟨1, by omega⟩⟩
    have hp₀₁ : p₀ ≠ p₁ := fun h ↦ by
      have := congrArg (fun p : ι ↦ (p.2 : ℕ)) h; norm_num [p₀, p₁] at this
    have hd_tendsto : Tendsto (fun n ↦ ((G n).edgeDensity (U n p₀) (U n p₁) : ℝ))
        atTop (𝓝 (1 / 2)) :=
      hcross i₀ ⟨0, by omega⟩ ⟨1, by omega⟩ fun h ↦ by have := congrArg Fin.val h; norm_num at this
    have herr_tendsto :
        Tendsto (fun n ↦ (s : ℝ) ^ 2 * ∑ p : ι, ((G n).edgeDensity (U n p) (U n p) : ℝ))
          atTop (𝓝 0) := by
      simpa using (tendsto_sum_zero univ fun p _ ↦ hdiag p.1 p.2).const_mul ((s : ℝ) ^ 2)
    set M : ℝ := sSup {d : ℝ | ∃ R : WeightedGraph (Fin r),
      R.AdmitsWeightedPartition s r (r - 1) ∧ R.cliqueDensity s = d}
    refine limsup_chooseCliqueDensity_le_of_eventually G fun ε hε ↦ ?_
    filter_upwards [hev_part, herr_tendsto.eventually (ge_mem_nhds (half_pos hε)),
      hd_tendsto.eventually (ge_mem_nhds (show (1 / 2 : ℝ) < 1 / 2 + ε / 2 by linarith)),
      eventually_ge_atTop 1] with n ⟨hVdisj, hVcov, hsub⟩ herr hdle hn1
    obtain ⟨hUcov, hUsum⟩ := flatPartition_props hVdisj hVcov fun i ↦ ⟨(hsub i).1, (hsub i).2.1⟩
    refine (graphCliqueDensity_le_of_partition (by omega) hn1 (G n) (U n) hUcov
      (M := M + ε / 2) ?_).trans (by linarith)
    intro partOf hpartOf
    let x : ι → ℝ := fun p ↦ ((U n p).card : ℝ) / (n : ℝ)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hns_pos : (0 : ℝ) < (n : ℝ) ^ s := pow_pos hn_pos s
    have hx_nn : ∀ p : ι, 0 ≤ x p := fun p ↦ by positivity
    have hx_sum : ∑ p : ι, x p = 1 := by
      have hUreal : ∑ p : ι, ((U n p).card : ℝ) = (n : ℝ) := by exact_mod_cast hUsum
      simp only [x, div_eq_mul_inv, ← sum_mul, hUreal, mul_inv_cancel₀ hn_pos.ne']
    rw [← div_le_iff₀ hns_pos, div_eq_mul_inv, sum_mul]
    have hterm_le : ∑ τ ∈ (univ : Finset (Fin s → ι)).filter Function.Injective,
        (((univ.filter (fun f : Fin s → Fin n ↦ ∀ i j, i ≠ j → (G n).Adj (f i) (f j))).filter
          (fun f ↦ partOf ∘ f = τ)).card : ℝ) * ((n : ℝ) ^ s)⁻¹ ≤
        ∑ τ ∈ (univ : Finset (Fin s → ι)).filter Function.Injective, (∏ i : Fin s, x (τ i)) *
          (if p₀ ∈ univ.image τ ∧ p₁ ∈ univ.image τ then 1 / 2 + ε / 2 else 1) := by
      refine sum_le_sum fun τ _ ↦ ?_
      have hprod_div : (∏ i : Fin s, ((U n (τ i)).card : ℝ)) * ((n : ℝ) ^ s)⁻¹ =
          ∏ i : Fin s, x (τ i) := by
        simp only [x, div_eq_mul_inv, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
          inv_pow]
      split_ifs with hboth
      · rcases mem_image.mp hboth.1 with ⟨k₀, _, hk₀⟩; rcases mem_image.mp hboth.2 with ⟨k₁, _, hk₁⟩
        have hpair := card_labelledCliques_fiber_le_pair (G n) (U n) partOf hpartOf τ
          (fun h ↦ hp₀₁ (hk₀ ▸ hk₁ ▸ congrArg τ h))
        rw [hk₀, hk₁] at hpair
        rw [mul_comm _ (1 / 2 + ε / 2)]
        refine (mul_le_mul_of_nonneg_right hpair (inv_nonneg.mpr hns_pos.le)).trans ?_
        rw [mul_assoc, hprod_div]
        exact mul_le_mul_of_nonneg_right hdle (prod_nonneg fun _ _ ↦ hx_nn _)
      · rw [mul_one, ← hprod_div]
        exact mul_le_mul_of_nonneg_right
          (card_labelledCliques_fiber_le (G n) (U n) partOf hpartOf τ) (inv_nonneg.mpr hns_pos.le)
    have hsplit_eps : ∑ τ ∈ (univ : Finset (Fin s → ι)).filter Function.Injective,
          (∏ i : Fin s, x (τ i)) *
            (if p₀ ∈ univ.image τ ∧ p₁ ∈ univ.image τ then 1 / 2 + ε / 2 else 1) ≤
        (s.factorial : ℝ) * ∑ T ∈ (univ : Finset ι).powersetCard s,
          (∏ p ∈ T, x p) * (if p₀ ∈ T ∧ p₁ ∈ T then (1 / 2 : ℝ) else 1) +
        (ε / 2) * ((s.factorial : ℝ) * (univ : Finset ι).esymmSum s x) := by
      rw [← sum_inj_image_eq_factorial_mul_sum_powersetCard s,
        ← sum_inj_prod_eq_factorial_mul_esymmSum x s, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun τ hτ ↦ ?_
      rw [prod_image fun _ _ _ _ h ↦ (mem_filter.mp hτ).2 h]
      have hnn : 0 ≤ ∏ i : Fin s, x (τ i) := prod_nonneg fun _ _ ↦ hx_nn _
      split_ifs <;> linarith [mul_nonneg (half_pos hε).le hnn]
    have hsum_le_one : (s.factorial : ℝ) * (univ : Finset ι).esymmSum s x ≤ 1 := by
      have h := factorial_mul_esymmSum_le_completeBalanced hι_card (by omega) hsr hx_nn
      rw [hx_sum, one_pow, mul_one] at h; exact h.trans (WeightedGraph.cliqueDensity_le_one _ _)
    linarith [pair_half_sum_le_sSup_weightedPartition hs hsr hι_card hp₀₁ hx_nn hx_sum,
      mul_le_mul_of_nonneg_left hsum_le_one (half_pos hε).le]

/-- **Conjecture refutation bridge**: whenever $s \ge 3$, $t \ge 2s$, and the supremum of
$d_{K_s}(R)$ over weighted $(\lfloor t/2 \rfloor, t - 1 - \lfloor t/2 \rfloor)$-partition graphs
lies strictly below $\pi_s(\mathcal{K}_t)$, the graph conjecture `BLSConjecture s t` is false. -/
theorem not_blsConjecture_of_sSup_lt_weightedTuranDensity
    {s t : ℕ} (hs : 3 ≤ s) (ht : 2 * s ≤ t)
    (hgap : sSup {d : ℝ | ∃ R : WeightedGraph (Fin (t / 2)),
        R.AdmitsWeightedPartition s (t / 2) (t - 1 - t / 2) ∧ R.cliqueDensity s = d} <
      weightedTuranDensity s t) :
    ¬ BLSConjecture s t := by
  have hred : ramseyTuranDensity s t = weightedTuranDensity s t :=
    le_antisymm (ramseyTuranDensity_le_weightedTuranDensity (by omega) (by omega))
      (weightedTuranDensity_le_ramseyTuranDensity (by omega) (by omega))
  rintro ⟨G, inst, hext, hpart⟩
  rw [Nat.max_eq_right (by omega : s ≤ t / 2)] at hpart
  linarith [hext.2.2.limsup_eq, limsup_chooseCliqueDensity_le_sSup_weightedPartition hs ht G hpart]

end GraphPartitionBridge

/-! ### 4. Concrete Counterexamples for $s = 5, t \in \{10, 11\}$ -/

section ConcreteCex

/-- Counterexample weighted graph $R_2$ for $(s, t) = (5, 10)$: $6$ vertices of uniform weight
$1/6$ with $3$ disjoint edges of weight $1/2$ and all other off-diagonal edges of weight $1$. -/
noncomputable def cexWeightedGraphFiveTen : WeightedGraph (Fin 6) :=
  matchingWeightedGraph 3 (fun _ ↦ 1 / 6) (fun _ ↦ by norm_num) (by simp)

/-- $R_2$ is $\mathcal{K}_{10}$-free. -/
theorem isWeightedCliqueFree_cex_5_10 : cexWeightedGraphFiveTen.IsWeightedCliqueFree 10 :=
  isWeightedCliqueFree_matchingWeightedGraph (m := 6) (k := 3) (by omega) _ _ _

/-- Lower bound $d_{K_5}(R_2) \ge 5 / 216$. -/
theorem cliqueDensity_cex_5_10_ge : (5 : ℝ) / 216 ≤ cexWeightedGraphFiveTen.cliqueDensity 5 := by
  rw [cexWeightedGraphFiveTen.cliqueDensity_eq_sum_inj 5,
    ← show ∑ _σ ∈ (univ : Finset (Fin 5 → Fin 6)).filter Function.Injective,
        ((1 / 6 : ℝ) ^ 5 * (1 / 2 : ℝ) ^ 2) = (5 : ℝ) / 216 by
      rw [sum_const, nsmul_eq_mul, card_filter_inj_fin]; norm_num [Nat.descFactorial]]
  refine sum_le_sum fun σ hσ ↦ ?_
  rw [show ∏ _i : Fin 5, cexWeightedGraphFiveTen.vWeight (σ _i) = (1 / 6 : ℝ) ^ 5 by
    simp [cexWeightedGraphFiveTen, matchingWeightedGraph]]
  exact mul_le_mul_of_nonneg_left (by
    have he := matchingEdgeWeight_prod_ge (k := 3) (mem_filter.mp hσ).2
    rwa [show min 3 (5 / 2) = 2 by omega] at he) (by positivity)

/-- $R_2$ strictly beats $\frac{1}{2} d_{K_5}(K_5^w) = 12/625$. -/
theorem cliqueDensity_cex_5_10_gt :
    (1 / 2 : ℝ) * (completeBalancedWeightedGraph 5 (by norm_num)).cliqueDensity 5 <
      cexWeightedGraphFiveTen.cliqueDensity 5 := by
  have hcb : (1 / 2 : ℝ) * (completeBalancedWeightedGraph 5 (by norm_num)).cliqueDensity 5 =
      12 / 625 := by rw [cliqueDensity_completeBalancedWeightedGraph]; norm_num [Nat.descFactorial]
  linarith [cliqueDensity_cex_5_10_ge]

/-- Refutation of the weighted BLS conjecture for $(s, t) = (5, 10)$. -/
theorem not_blsWeightedConjecture_5_10 : ¬ BLSWeightedConjecture 5 10 := by
  rintro ⟨R, _, hpart, hdens⟩
  obtain ⟨u, v, huv, he⟩ := R.exists_eWeight_eq_half_of_admitsWeightedPartition hpart (by norm_num)
  linarith [R.cliqueDensity_le_half_completeBalanced (r := 5) (by simp) (by omega)
      ⟨u, v, huv, he.le⟩,
    cliqueDensity_le_weightedTuranDensity cexWeightedGraphFiveTen (s := 5)
      isWeightedCliqueFree_cex_5_10, cliqueDensity_cex_5_10_gt]

/-- Refutation of the graph BLS conjecture for $(s, t) = (5, 10)$. -/
theorem not_blsConjecture_5_10 : ¬ BLSConjecture 5 10 := by
  refine not_blsConjecture_of_sSup_lt_weightedTuranDensity (by omega) (by omega) ?_
  rw [show (10 / 2 : ℕ) = 5 by norm_num, show 10 - 1 - 5 = 4 by norm_num]
  have hsup : sSup {d : ℝ | ∃ R : WeightedGraph (Fin 5),
      R.AdmitsWeightedPartition 5 5 4 ∧ R.cliqueDensity 5 = d} ≤
      (1 / 2 : ℝ) * (completeBalancedWeightedGraph 5 (by norm_num)).cliqueDensity 5 :=
    csSup_le ⟨_, oneHalfEdgeWeightedGraph 5 (by omega) (1 / 5) (by norm_num) (by norm_num),
      oneHalfEdgeWeightedGraph_admitsWeightedPartition (by omega) le_rfl (by norm_num)
        (by norm_num), rfl⟩
      fun _ ⟨R, hpart, hEq⟩ ↦ hEq ▸ R.cliqueDensity_le_half_completeBalanced (by simp) (by omega)
        (by
          obtain ⟨u, v, huv, he⟩ :=
            R.exists_eWeight_eq_half_of_admitsWeightedPartition hpart (by omega)
          exact ⟨u, v, huv, he.le⟩)
  exact lt_of_le_of_lt hsup (lt_of_lt_of_le cliqueDensity_cex_5_10_gt
    (cliqueDensity_le_weightedTuranDensity cexWeightedGraphFiveTen (s := 5)
      isWeightedCliqueFree_cex_5_10))

/-- Counterexample weighted graph $R'$ for $(s, t) = (5, 11)$: $6$ vertices with $2$ disjoint
edges of weight $1/2$ (incident vertices of weight $4/25 = 0.16$) and $2$ remaining vertices of
weight $9/50 = 0.18$. -/
noncomputable def cexWeightedGraphFiveEleven : WeightedGraph (Fin 6) :=
  matchingWeightedGraph 2 (twoValuedWeight 6 2 (4 / 25) (9 / 50))
    (fun v ↦ by unfold twoValuedWeight; split_ifs <;> norm_num)
    (by rw [sum_twoValuedWeight (by omega)]; norm_num)

/-- $R'$ is $\mathcal{K}_{11}$-free. -/
theorem isWeightedCliqueFree_cex_5_11 : cexWeightedGraphFiveEleven.IsWeightedCliqueFree 11 :=
  isWeightedCliqueFree_matchingWeightedGraph (m := 6) (k := 2) (by omega) _ _ _

/-- Exact $K_5$-density of $R'$: $d_{K_5}(R') = 76032 / 1953125$ at $p = 4/25, q = 9/50$. -/
theorem cliqueDensity_cex_5_11_eq :
    cexWeightedGraphFiveEleven.cliqueDensity 5 = 76032 / 1953125 := by
  rw [cexWeightedGraphFiveEleven.cliqueDensity_eq_factorial_mul_sum_powersetCard_aux 5]
  have hpow : (univ : Finset (Fin 6)).powersetCard 5 =
      univ.image (fun i : Fin 6 ↦ univ.erase i) := by decide
  rw [hpow, sum_image (fun i _ j _ h ↦ by
    by_contra hij; have := congrArg (fun S ↦ i ∈ S) h; simp [hij] at this)]
  have hf : ∀ i u : Fin 6, (univ.erase i).filter (fun v ↦ u < v) =
      univ.filter (fun v ↦ v ≠ i ∧ u < v) := fun i u ↦ by ext v; simp [and_comm]
  have hu : ∀ i : Fin 6, univ.erase i = univ.filter (fun x : Fin 6 ↦ x ≠ i) :=
    fun i ↦ by ext x; simp
  simp_rw [hf, hu, prod_filter, Fin.sum_univ_succ, Fin.prod_univ_succ,
    Fin.sum_univ_zero, Fin.prod_univ_zero]
  simp only [cexWeightedGraphFiveEleven, matchingWeightedGraph, matchingEdgeWeight, twoValuedWeight,
    Nat.factorial, Fin.ext_iff, Fin.lt_def, Fin.val_succ, Fin.val_zero]
  norm_num

/-- $R'$ strictly beats $d_{K_5}(K_5^w) = 24/625$. -/
theorem cliqueDensity_cex_5_11_gt :
    (completeBalancedWeightedGraph 5 (by norm_num)).cliqueDensity 5 <
      cexWeightedGraphFiveEleven.cliqueDensity 5 := by
  rw [cliqueDensity_completeBalancedWeightedGraph, cliqueDensity_cex_5_11_eq]
  norm_num [Nat.descFactorial]

/-- Refutation of the weighted BLS conjecture for $(s, t) = (5, 11)$. -/
theorem not_blsWeightedConjecture_5_11 : ¬ BLSWeightedConjecture 5 11 := by
  rintro ⟨R, _, _, hdens⟩
  linarith [R.cliqueDensity_le_completeBalanced (by simp) (by omega) (le_rfl : 5 ≤ 5),
    cliqueDensity_le_weightedTuranDensity cexWeightedGraphFiveEleven (s := 5)
      isWeightedCliqueFree_cex_5_11, cliqueDensity_cex_5_11_gt]

/-- Refutation of the graph BLS conjecture for $(s, t) = (5, 11)$. -/
theorem not_blsConjecture_5_11 : ¬ BLSConjecture 5 11 := by
  have hred : ramseyTuranDensity 5 11 = weightedTuranDensity 5 11 :=
    le_antisymm (ramseyTuranDensity_le_weightedTuranDensity (by omega) (by omega))
      (weightedTuranDensity_le_ramseyTuranDensity (by omega) (by omega))
  rintro ⟨G, inst, hext, hpart⟩
  linarith [hext.2.2.limsup_eq,
    limsup_chooseCliqueDensity_le_completeBalanced_of_admitsGraphPartition (s := 5) (by omega)
      le_rfl G (by simpa using hpart : AdmitsGraphPartition G 5 5),
    cliqueDensity_le_weightedTuranDensity cexWeightedGraphFiveEleven (s := 5)
      isWeightedCliqueFree_cex_5_11, cliqueDensity_cex_5_11_gt]

end ConcreteCex

/-! ### 5. Asymptotic Counterexamples for $2s \le t \le 2.08s$ -/

section AsymptoticCex

/-- Falling-factorial identity $(r + 1 - s) (r + 1)_s = (r + 1) (r)_s$ for $s \le r$. -/
private lemma mul_descFactorial_succ {r s : ℕ} (hsr : s ≤ r) :
    (r + 1 - s) * Nat.descFactorial (r + 1) s = (r + 1) * Nat.descFactorial r s := by
  induction s with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, show r + 1 - (k + 1) = r - k by omega,
      ih (by omega)]; ring

/-- General $(r + 1)$-vertex $k$-matching counterexample with weights
$(2k - 1)/(2kr)$ on the $2k$ matched vertices and $1/r$ on the remaining $r + 1 - 2k$ vertices. -/
noncomputable def cexWeightedGraphAsymp (r k : ℕ) (hk : 1 ≤ k) (hr : 2 * k ≤ r) :
    WeightedGraph (Fin (r + 1)) :=
  matchingWeightedGraph k
    (twoValuedWeight (r + 1) k (((2 * k - 1 : ℕ) : ℝ) / ((2 * k : ℕ) * (r : ℝ))) (1 / (r : ℝ)))
    (fun v ↦ by unfold twoValuedWeight; split_ifs <;> positivity)
    (by
      rw [sum_twoValuedWeight (by omega)]
      have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk0 : ((2 * k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_sub (by omega : 2 * k ≤ r + 1)]
      push_cast; field_simp [hr0, hk0]; ring)

/-- Helper: density comparison for `cexWeightedGraphAsymp r k` against $K_r^w$. -/
private lemma cliqueDensity_completeBalanced_lt_cexAsymp {s r k : ℕ}
    (hk : 1 ≤ k) (hks : 2 * k ≤ s) (hsr : s ≤ r)
    (hgap_lt : ((r + 1 - s : ℕ) : ℝ) < ((r + 1 : ℕ) : ℝ) *
      ((((2 * k - 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)) ^ (2 * k) * (1 / 2 : ℝ) ^ k)) :
    (completeBalancedWeightedGraph r (by omega)).cliqueDensity s <
      (cexWeightedGraphAsymp r k hk (by omega)).cliqueDensity s := by
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkpos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hge := cliqueDensity_matchingWeightedGraph_ge (m := r + 1) (k := k) (s := s)
    hks (by omega) (p := ((2 * k - 1 : ℕ) : ℝ) / ((2 * k : ℕ) * (r : ℝ))) (q := 1 / (r : ℝ))
    (by positivity) (by
      rw [div_le_div_iff₀ (mul_pos hkpos hrpos) hrpos]
      have : ((2 * k - 1 : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le (2 * k) 1
      nlinarith)
    (fun v ↦ by unfold twoValuedWeight; split_ifs <;> positivity)
    (cexWeightedGraphAsymp r k hk (by omega)).sum_vWeight
  rw [cliqueDensity_completeBalancedWeightedGraph]; refine lt_of_lt_of_le ?_ hge
  set c : ℝ := (((2 * k - 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)) ^ (2 * k) * (1 / 2 : ℝ) ^ k
  have hpow : (((2 * k - 1 : ℕ) : ℝ) / ((2 * k : ℕ) * (r : ℝ))) ^ (2 * k) *
      (1 / (r : ℝ)) ^ (s - 2 * k) * (1 / 2 : ℝ) ^ k = c / (r : ℝ) ^ s := by
    rw [show (r : ℝ) ^ s = (r : ℝ) ^ (2 * k) * (r : ℝ) ^ (s - 2 * k) by
      rw [← pow_add, show 2 * k + (s - 2 * k) = s by omega]]
    dsimp only [c]; simp only [div_pow, mul_pow, one_pow]; field_simp [hrpos.ne', hkpos.ne']
  rw [hpow, ← mul_div_assoc]; refine div_lt_div_of_pos_right ?_ (pow_pos hrpos s)
  have hid : ((r + 1 - s : ℕ) : ℝ) * (Nat.descFactorial (r + 1) s : ℝ) =
      ((r + 1 : ℕ) : ℝ) * (Nat.descFactorial r s : ℝ) := by
    exact_mod_cast mul_descFactorial_succ hsr
  exact lt_of_mul_lt_mul_left ((mul_lt_mul_of_pos_right hgap_lt
    (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hsr))).trans_eq
    (by linear_combination -c * hid)) (Nat.cast_nonneg _)

/-- Odd-$t$ asymptotic counterexample $R'$ on $r + 1$ vertices ($r \ge 4$): two disjoint edges of
weight $1/2$ whose $4$ incident vertices carry weight $3/(4r)$ and remaining $r - 3$ vertices carry
weight $1/r$. -/
noncomputable def cexWeightedGraphOdd (r : ℕ) (hr : 4 ≤ r) : WeightedGraph (Fin (r + 1)) :=
  cexWeightedGraphAsymp r 2 (by omega) (by omega)

/-- `cexWeightedGraphOdd r hr` is $\mathcal{K}_{2r+1}$-free. -/
theorem isWeightedCliqueFree_cex_odd (r : ℕ) (hr : 4 ≤ r) :
    (cexWeightedGraphOdd r hr).IsWeightedCliqueFree (2 * r + 1) := by
  unfold cexWeightedGraphOdd cexWeightedGraphAsymp
  simpa [show 2 * (r + 1) - 2 + 1 = 2 * r + 1 by omega] using
    isWeightedCliqueFree_matchingWeightedGraph (m := r + 1) (k := 2) (by omega) _ _ _

/-- For $s \ge 25$ and $s \le r$ with $2r + 1 \le 2.08 s$, `cexWeightedGraphOdd r` strictly beats
$d_{K_s}(K_r^w)$. -/
theorem cliqueDensity_completeBalanced_lt_cex_odd {s r : ℕ} (hs : 25 ≤ s) (hsr : s ≤ r)
    (hupper : (2 * r + 1 : ℝ) ≤ (2.08 : ℝ) * (s : ℝ)) :
    (completeBalancedWeightedGraph r (by omega)).cliqueDensity s <
      (cexWeightedGraphOdd r (by omega)).cliqueDensity s := by
  refine cliqueDensity_completeBalanced_lt_cexAsymp (k := 2) (by omega) (by omega) hsr ?_
  have hr_ge : (25 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 25 ≤ r)
  rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; norm_num; linarith

/-- Even-$t$ asymptotic counterexample $R_2$ on $r + 1$ vertices ($r \ge 6$): three disjoint edges
of weight $1/2$ whose $6$ incident vertices carry weight $5/(6r)$ and remaining $r - 5$ vertices
carry weight $1/r$. -/
noncomputable def cexWeightedGraphEven (r : ℕ) (hr : 6 ≤ r) : WeightedGraph (Fin (r + 1)) :=
  cexWeightedGraphAsymp r 3 (by omega) (by omega)

/-- `cexWeightedGraphEven r hr` is $\mathcal{K}_{2r}$-free. -/
theorem isWeightedCliqueFree_cex_even (r : ℕ) (hr : 6 ≤ r) :
    (cexWeightedGraphEven r hr).IsWeightedCliqueFree (2 * r) := by
  unfold cexWeightedGraphEven cexWeightedGraphAsymp
  simpa [show 2 * (r + 1) - 3 + 1 = 2 * r by omega] using
    isWeightedCliqueFree_matchingWeightedGraph (m := r + 1) (k := 3) (by omega) _ _ _

/-- For $s \ge 282$ and $s \le r$ with $2r \le 2.08 s$, `cexWeightedGraphEven r` strictly beats
$d_{K_s}(K_r^w)$. -/
theorem cliqueDensity_completeBalanced_lt_cex_even {s r : ℕ} (hs : 282 ≤ s) (hsr : s ≤ r)
    (hupper : (2 * r : ℝ) ≤ (2.08 : ℝ) * (s : ℝ)) :
    (completeBalancedWeightedGraph r (by omega)).cliqueDensity s <
      (cexWeightedGraphEven r (by omega)).cliqueDensity s := by
  refine cliqueDensity_completeBalanced_lt_cexAsymp (k := 3) (by omega) (by omega) hsr ?_
  have hr_ge : (282 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 282 ≤ r)
  rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; norm_num; linarith

/-- Helper: for $s \ge 282$ and $2s \le t \le 2.08s$, $d_{K_s}(K_{\lfloor t/2 \rfloor}^w) <
\pi_s(\mathcal{K}_t)$. -/
private lemma completeBalanced_lt_weightedTuranDensity_of_range {s t : ℕ}
    (hs : 282 ≤ s) (hlo : 2 * s ≤ t) (hhi : (t : ℝ) ≤ (2.08 : ℝ) * (s : ℝ)) :
    (completeBalancedWeightedGraph (t / 2) (by omega)).cliqueDensity s <
      weightedTuranDensity s t := by
  set r : ℕ := t / 2; have hsr : s ≤ r := by omega
  by_cases hodd : t % 2 = 1
  · have ht : t = 2 * r + 1 := by omega
    exact lt_of_lt_of_le (cliqueDensity_completeBalanced_lt_cex_odd (by omega) hsr
        (by linarith [(by exact_mod_cast ht : (t : ℝ) = 2 * r + 1)]))
      (cliqueDensity_le_weightedTuranDensity (cexWeightedGraphOdd r (by omega)) (s := s)
        (ht ▸ isWeightedCliqueFree_cex_odd r (by omega)))
  · have ht : t = 2 * r := by omega
    exact lt_of_lt_of_le (cliqueDensity_completeBalanced_lt_cex_even hs hsr
        (by rw [show (2 * r : ℝ) = t by exact_mod_cast ht.symm]; exact hhi))
      (cliqueDensity_le_weightedTuranDensity (cexWeightedGraphEven r (by omega)) (s := s)
        (ht ▸ isWeightedCliqueFree_cex_even r (by omega)))

/-- **Asymptotic counterexample theorem (weighted form)**: for all sufficiently large $s$
(in fact $s \ge 282$) and every $t$ with $2s \le t \le 2.08s$, `BLSWeightedConjecture s t` is
false. -/
theorem exists_not_blsWeightedConjecture_of_range :
    ∃ s₀ : ℕ, ∀ s t : ℕ, s₀ ≤ s → 2 * s ≤ t → (t : ℝ) ≤ (2.08 : ℝ) * s →
      ¬ BLSWeightedConjecture s t := by
  refine ⟨282, fun s t hs hlo hhi ⟨R, _, _, hdens⟩ ↦ ?_⟩
  linarith [R.cliqueDensity_le_completeBalanced (r := t / 2) (s := s)
    (by simp [Nat.max_eq_right (by omega : s ≤ t / 2)]) (by omega) (by omega),
    completeBalanced_lt_weightedTuranDensity_of_range hs hlo hhi]

/-- **Asymptotic counterexample theorem (graph form)**: for all sufficiently large $s$
(in fact $s \ge 282$) and every $t$ with $2s \le t \le 2.08s$, `BLSConjecture s t` is false. -/
theorem exists_not_blsConjecture_of_range :
    ∃ s₀ : ℕ, ∀ s t : ℕ, s₀ ≤ s → 2 * s ≤ t → (t : ℝ) ≤ (2.08 : ℝ) * s →
      ¬ BLSConjecture s t := by
  refine ⟨282, fun s t hs hlo hhi ⟨G, inst, hext, hpart⟩ ↦ ?_⟩
  have hred : ramseyTuranDensity s t = weightedTuranDensity s t :=
    le_antisymm (ramseyTuranDensity_le_weightedTuranDensity (by omega) (by omega))
      (weightedTuranDensity_le_ramseyTuranDensity (by omega) (by omega))
  linarith [hext.2.2.limsup_eq,
    limsup_chooseCliqueDensity_le_completeBalanced_of_admitsGraphPartition (s := s) (b := t / 2)
      (by omega) (by omega) G
      (by simpa [Nat.max_eq_right (by omega : s ≤ t / 2)] using hpart),
    completeBalanced_lt_weightedTuranDensity_of_range hs hlo hhi]

end AsymptoticCex

end RamseyTuran

end Papers.arxiv_2403_12919
