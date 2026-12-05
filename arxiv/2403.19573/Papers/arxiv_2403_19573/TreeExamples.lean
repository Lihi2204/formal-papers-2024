module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esme Bajo, Matthias Beck, Andrés R.
   Vindas-Meléndez, "$q$-Chromatic polynomials", arXiv:2403.19573,
   https://arxiv.org/abs/2403.19573. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Papers.arxiv_2403_19573.Defs
public import Papers.arxiv_2403_19573.MobiusAndUniqueness

import PaperLib.Combinatorics.OrderedGraph.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Path and Star Graph Examples for $q$-Chromatic Polynomials

This module formalizes the tree specialization of Theorem 14 (`thm:mobiusformula`) via $\Phi(q, x,
j) = -\frac{1 - (1 + (q - 1)x)^j}{1 - q^j}$, the exact formulas and generating functions for
$\widetilde{\chi}_{P_k}^{\mathbf{1}}(q, x)$ (`ex:paths`) and
$\widetilde{\chi}_{S_{k+1}}^{\mathbf{1}}(q, x)$ (`ex:stars`), and the Section 4 leading
coefficient formulas and generating / Lambert series for paths $P_k$ and stars $S_{k+1}$.

## Main declarations

- `Papers.arxiv_2403_19573.phiPoly`: the signed Möbius factor $\Phi(q, x, j)$.
- `Papers.arxiv_2403_19573.qChromaticPoly_one_eq_sum_subsets_phiPoly_of_isTree`,
  `Papers.arxiv_2403_19573.qChromaticLeadCoeff_one_eq_sum_subsets_of_isTree`: subset expansions
  of $\widetilde{\chi}_T^{\mathbf{1}}(q, x)$ and $c_T^{\mathbf{1}}(q)$ on trees.
- `Papers.arxiv_2403_19573.pathEdgeSetEquivComposition`,
  `Papers.arxiv_2403_19573.qChromaticPoly_pathGraph_one_eq_sum_composition`,
  `Papers.arxiv_2403_19573.pathPolyGenSeries_eq_invOfUnit_sub_one`: path $P_k$ formulas and
  composition generating function (`ex:paths`).
- `Papers.arxiv_2403_19573.edgeFinset_starGraph`,
  `Papers.arxiv_2403_19573.card_edgeFinset_starGraph`,
  `Papers.arxiv_2403_19573.prod_componentVertexFinset_starGraph`,
  `Papers.arxiv_2403_19573.qChromaticPoly_starGraph_one`,
  `Papers.arxiv_2403_19573.starPolyGenSeries`,
  `Papers.arxiv_2403_19573.starPolyGenTerm`,
  `Papers.arxiv_2403_19573.coeff_starPolyGenSeries_eq_coeff_sum`,
  `Papers.arxiv_2403_19573.hasSum_starPolyGenTerm`,
  `Papers.arxiv_2403_19573.tsum_starPolyGenTerm`: star $S_{k+1}$ polynomial formula and
  generating series (`ex:stars`).
- `Papers.arxiv_2403_19573.qChromaticLeadCoeff_pathGraph_one_eq_sum_composition`,
  `Papers.arxiv_2403_19573.pathLeadGenSeries`,
  `Papers.arxiv_2403_19573.pathLeadBlockSeries`,
  `Papers.arxiv_2403_19573.one_sub_pathLeadBlockSeries_mul_one_add_pathLeadGenSeries`,
  `Papers.arxiv_2403_19573.pathLeadGenSeries_eq_inv_sub_one`: leading coefficients and
  generating function for $P_k$.
- `Papers.arxiv_2403_19573.qChromaticLeadCoeff_starGraph_one`,
  `Papers.arxiv_2403_19573.starLeadGenSeries`,
  `Papers.arxiv_2403_19573.starLeadGenTerm`,
  `Papers.arxiv_2403_19573.coeff_starLeadGenSeries_eq_coeff_sum`,
  `Papers.arxiv_2403_19573.hasSum_starLeadGenTerm`,
  `Papers.arxiv_2403_19573.tsum_starLeadGenTerm`,
  `Papers.arxiv_2403_19573.starLeadGenTermOneBased`,
  `Papers.arxiv_2403_19573.hasSum_starLeadGenTermOneBased`,
  `Papers.arxiv_2403_19573.tsum_starLeadGenTermOneBased`,
  `Papers.arxiv_2403_19573.hasSum_subtype_starLeadGenTermOneBased`,
  `Papers.arxiv_2403_19573.tsum_subtype_starLeadGenTermOneBased`: leading coefficients and
  0-indexed / 1-indexed Lambert-series generating functions for $S_{k+1}$.

## Source correspondence

- `qchromatic.tex`:
  - Section 3: `ex:paths` (lines 732–754), `ex:stars` (lines 756–771).
  - Section 4: $P_k$ and $S_{k+1}$ leading coefficients and Lambert series (lines 937–1035).
-/

public section

open scoped Polynomial PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2403_19573

section PhiPolyAndTreeHelper

/-- The signed Möbius polynomial factor
$\Phi(q, x, j) = -\frac{1 - (1 + (q - 1) x)^j}{1 - q^j} \in \mathbb{Q}(q)[X]$. -/
noncomputable def phiPoly (j : ℕ) : Polynomial (RatFunc ℚ) :=
  -mobiusFactor j

/-- Definitional unfolding of `phiPoly`. -/
theorem phiPoly_def (j : ℕ) : phiPoly j = -mobiusFactor j := by
  unfold phiPoly; rfl

/-- At $j = 0$, `phiPoly 0 = 0`. -/
@[simp, grind =] theorem phiPoly_zero : phiPoly 0 = 0 := by
  simp [phiPoly_def]

/-- At $j = 1$, `phiPoly 1 = -X`. -/
@[simp, grind =] theorem phiPoly_one : phiPoly 1 = -Polynomial.X := by
  simp [phiPoly_def]

/-- The constant term of `phiPoly j` is $0$. -/
@[simp, grind =] theorem phiPoly_coeff_zero (j : ℕ) : (phiPoly j).coeff 0 = 0 := by
  simp [phiPoly_def]

/-- Evaluation of `phiPoly j` at $x \in \mathbb{Q}(q)$ equals
$-\frac{1 - (1 + (q - 1) x)^j}{1 - q^j}$. -/
theorem phiPoly_eval (j : ℕ) (x : RatFunc ℚ) :
    (phiPoly j).eval x = -(1 - (1 + (ratFuncQ - 1) * x) ^ j) / (1 - ratFuncQ ^ j) := by
  rw [phiPoly_def, Polynomial.eval_neg, mobiusFactor_def, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring

/-- For $j \ge 1$, the degree of `phiPoly j` equals $j$. -/
theorem phiPoly_natDegree {j : ℕ} (hj : 0 < j) : (phiPoly j).natDegree = j := by
  rw [phiPoly_def, Polynomial.natDegree_neg, mobiusFactor_natDegree hj]

/-- For every $j \in \mathbb{N}$, `(phiPoly j).natDegree ≤ j`. -/
theorem phiPoly_natDegree_le (j : ℕ) : (phiPoly j).natDegree ≤ j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · exact (phiPoly_natDegree hj).le

/-- For $j \ge 1$, the leading $X^j$ coefficient of `phiPoly j` is
$\frac{(q - 1)^j}{1 - q^j}$. -/
theorem phiPoly_coeff_self {j : ℕ} (hj : 0 < j) :
    (phiPoly j).coeff j = (ratFuncQ - 1) ^ j / (1 - ratFuncQ ^ j) := by
  rw [phiPoly_def, Polynomial.coeff_neg, mobiusFactor_coeff_self hj]
  ring

/-- For a finite tree $T$ and any edge subset $S \subseteq E(T)$, the number of edges in $S$
plus the number of connected components of $(V, S)$ equals $|V|$. -/
theorem card_add_card_connectedComponent_edgeSubgraph_of_isTree {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) {S : Finset (Sym2 V)}
    (hS : S ⊆ T.edgeFinset) :
    S.card + Fintype.card (edgeSubgraph T S).ConnectedComponent = Fintype.card V := by
  have hedge : (edgeSubgraph T S).edgeSet = (S : Set (Sym2 V)) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, edgeSubgraph_adj, SetLike.mem_coe]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨SimpleGraph.mem_edgeFinset.mp (hS h), h⟩⟩
  have hacyc : (edgeSubgraph T S).IsAcyclic :=
    hT.isAcyclic.anti (fun u v huv ↦ ((edgeSubgraph_adj T S u v).mp huv).1)
  have heuler := hacyc.ncard_edgeSet_add_card_connectedComponent
  rwa [hedge, Set.ncard_coe_finset, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card] at heuler

/-- Subset expansion of $\widetilde{\chi}_T^{\mathbf{1}}(q, x)$ for a tree $T$ in terms of
`phiPoly` (`ex:paths` / `ex:stars`). -/
theorem qChromaticPoly_one_eq_sum_subsets_phiPoly_of_isTree {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) :
    qChromaticPoly T (fun _ ↦ 1) =
      Polynomial.C ((-ratFuncQ) ^ Fintype.card V) *
        ∑ S ∈ T.edgeFinset.powerset,
          ∏ C : (edgeSubgraph T S).ConnectedComponent,
            phiPoly (componentVertexFinset T S C).card := by
  rw [qChromaticPoly_eq_sum_subsets_of_isTree T hT (fun _ ↦ 1)]
  have hsum_one : (∑ _v : V, (1 : ℕ)) = Fintype.card V := by simp
  rw [hsum_one]
  have hsub_term :
      ∑ S ∈ T.edgeFinset.powerset,
          Polynomial.C ((-1 : RatFunc ℚ) ^ S.card) *
            ∏ C : (edgeSubgraph T S).ConnectedComponent,
              mobiusFactor (subsetWeight (fun _ ↦ 1) (componentVertexFinset T S C)) =
        Polynomial.C ((-1 : RatFunc ℚ) ^ Fintype.card V) *
          ∑ S ∈ T.edgeFinset.powerset,
            ∏ C : (edgeSubgraph T S).ConnectedComponent,
              phiPoly (componentVertexFinset T S C).card := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [Finset.mem_powerset] at hS
    have hcard := card_add_card_connectedComponent_edgeSubgraph_of_isTree T hT hS
    have hprod :
        (∏ C : (edgeSubgraph T S).ConnectedComponent,
            mobiusFactor (subsetWeight (fun _ ↦ 1) (componentVertexFinset T S C))) =
          Polynomial.C ((-1 : RatFunc ℚ) ^
              Fintype.card (edgeSubgraph T S).ConnectedComponent) *
            ∏ C : (edgeSubgraph T S).ConnectedComponent,
              phiPoly (componentVertexFinset T S C).card := by
      have hfac : ∀ C : (edgeSubgraph T S).ConnectedComponent,
          mobiusFactor (subsetWeight (fun _ ↦ 1) (componentVertexFinset T S C)) =
            Polynomial.C (-1 : RatFunc ℚ) * phiPoly (componentVertexFinset T S C).card := by
        intro C
        have hw : subsetWeight (fun _ ↦ 1) (componentVertexFinset T S C) =
            (componentVertexFinset T S C).card := by
          simp [subsetWeight_def]
        rw [hw, phiPoly_def, Polynomial.C_neg, Polynomial.C_1, neg_one_mul, neg_neg]
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← map_pow]
    rw [hprod, ← mul_assoc, ← map_mul, ← pow_add, hcard]
  rw [hsub_term, ← mul_assoc, ← map_mul, ← mul_pow, mul_comm ratFuncQ (-1), neg_one_mul]

private lemma coeff_mul_add_of_natDegree_le_aux {R : Type*} [Semiring R]
    {p q : Polynomial R} {m n : ℕ} (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (m, n)]
  · intro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    by_cases him : m < i
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt him), zero_mul]
    · by_cases hjn : n < j
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt hjn), mul_zero]
      · exfalso
        apply hne
        ext <;> dsimp only <;> omega
  · intro hmem
    exact False.elim (hmem (Finset.mem_antidiagonal.mpr rfl))

private lemma prod_natDegree_le_sum_aux {ι R : Type*} [CommRing R]
    (s : Finset ι) (f : ι → Polynomial R) (d : ι → ℕ)
    (hd : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, d i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    refine Polynomial.natDegree_mul_le.trans ?_
    exact Nat.add_le_add (hd a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hd i (Finset.mem_insert_of_mem hi))

private lemma prod_coeff_sum_of_natDegree_le_aux {ι R : Type*} [CommRing R]
    (s : Finset ι) (f : ι → Polynomial R) (d : ι → ℕ)
    (hd : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    have ha_deg : (f a).natDegree ≤ d a := hd a (Finset.mem_insert_self a s)
    have hs_deg : (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, d i :=
      prod_natDegree_le_sum_aux s f d fun i hi ↦ hd i (Finset.mem_insert_of_mem hi)
    rw [coeff_mul_add_of_natDegree_le_aux ha_deg hs_deg,
      ih fun i hi ↦ hd i (Finset.mem_insert_of_mem hi)]

/-- Subset expansion of the leading coefficient $c_T^{\mathbf{1}}(q)$ for a tree $T$ (`cor:c1T`).
-/
theorem qChromaticLeadCoeff_one_eq_sum_subsets_of_isTree {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) :
    qChromaticLeadCoeff T (fun _ ↦ 1) =
      (ratFuncQ - ratFuncQ ^ 2) ^ Fintype.card V *
        ∑ S ∈ T.edgeFinset.powerset,
          ∏ C : (edgeSubgraph T S).ConnectedComponent,
            (1 - ratFuncQ ^ (componentVertexFinset T S C).card)⁻¹ := by
  rw [qChromaticLeadCoeff_def, qChromaticPoly_one_eq_sum_subsets_phiPoly_of_isTree T hT]
  have hsum_one : (∑ _v : V, (1 : ℕ)) = Fintype.card V := by simp
  rw [hsum_one, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  have hterm : ∀ S ∈ T.edgeFinset.powerset,
      (∏ C : (edgeSubgraph T S).ConnectedComponent,
          phiPoly (componentVertexFinset T S C).card).coeff (Fintype.card V) =
        (ratFuncQ - 1) ^ Fintype.card V *
          ∏ C : (edgeSubgraph T S).ConnectedComponent,
            (1 - ratFuncQ ^ (componentVertexFinset T S C).card)⁻¹ := by
    intro S _
    have hcomp_sum :
        (∑ C : (edgeSubgraph T S).ConnectedComponent,
            (componentVertexFinset T S C).card) = Fintype.card V := by
      simpa [subsetWeight_def] using sum_component_subsetWeight T S (fun _ ↦ 1)
    conv_lhs => rw [← hcomp_sum]
    rw [prod_coeff_sum_of_natDegree_le_aux Finset.univ _ _ fun C _ ↦ phiPoly_natDegree_le _]
    have hcoeff : ∀ C : (edgeSubgraph T S).ConnectedComponent,
        (phiPoly (componentVertexFinset T S C).card).coeff (componentVertexFinset T S C).card =
          (ratFuncQ - 1) ^ (componentVertexFinset T S C).card *
            (1 - ratFuncQ ^ (componentVertexFinset T S C).card)⁻¹ := by
      intro C
      have hpos : 0 < (componentVertexFinset T S C).card :=
        Finset.card_pos.mpr (componentVertexFinset_nonempty T S C)
      rw [phiPoly_coeff_self hpos, div_eq_mul_inv]
    simp_rw [hcoeff, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hcomp_sum]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← mul_assoc, ← mul_pow]
  congr 1
  congr 1
  ring

end PhiPolyAndTreeHelper

section CompositionPowerSeries

private def compTail {k : ℕ} (hk : 0 < k) (μ : Composition k) :
    Composition (k - μ.blocks.head (by intro h; have := μ.blocks_sum; simp [h] at this; omega))
    where
  blocks := μ.blocks.tail
  blocks_pos {i} hi := μ.blocks_pos (List.mem_of_mem_tail hi)
  blocks_sum := by
    have hne : μ.blocks ≠ [] := by
      intro h; have := μ.blocks_sum; simp [h] at this; omega
    have hcons := List.cons_head_tail hne
    have hsum := congrArg List.sum hcons
    rw [List.sum_cons, μ.blocks_sum] at hsum
    omega

private def compositionSplitEquiv {k : ℕ} (hk : 0 < k) :
    Composition k ≃ Σ m : Finset.Icc 1 k, Composition (k - m.1) where
  toFun μ :=
    let hne : μ.blocks ≠ [] := fun h ↦ by have := μ.blocks_sum; simp [h] at this; omega
    let m : ℕ := μ.blocks.head hne
    have hm1 : 1 ≤ m := μ.blocks_pos (List.head_mem hne)
    have hmk : m ≤ k := μ.blocks_le (List.head_mem hne)
    ⟨⟨m, Finset.mem_Icc.mpr ⟨hm1, hmk⟩⟩, compTail hk μ⟩
  invFun p :=
    { blocks := p.1.1 :: p.2.blocks
      blocks_pos := by
        intro i hi
        rw [List.mem_cons] at hi
        rcases hi with rfl | hi
        · exact (Finset.mem_Icc.mp p.1.2).1
        · exact p.2.blocks_pos hi
      blocks_sum := by
        rw [List.sum_cons, p.2.blocks_sum]
        have hle := (Finset.mem_Icc.mp p.1.2).2
        omega }
  left_inv μ := by
    ext1
    exact List.cons_head_tail (fun h ↦ by have := μ.blocks_sum; simp [h] at this; omega)
  right_inv p := by
    rcases p with ⟨⟨m, hm⟩, μ'⟩
    ext1
    · rfl
    · simp [compTail]

private def compProdSum {α : Type*} [CommRing α] (f : ℕ → α) (k : ℕ) : α :=
  ∑ μ : Composition k, (μ.blocks.map f).prod

private lemma compProdSum_zero {α : Type*} [CommRing α] (f : ℕ → α) : compProdSum f 0 = 1 := by
  rw [compProdSum]
  have huniq : ∀ μ : Composition 0, μ = Composition.ones 0 := fun μ ↦ by
    ext1; simp [μ.blocks_eq_nil.mpr rfl]
  rw [Finset.sum_eq_single (Composition.ones 0) (fun μ _ h ↦ absurd (huniq μ) h)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  have hblocks : (Composition.ones 0).blocks = [] := (Composition.ones 0).blocks_eq_nil.mpr rfl
  rw [hblocks, List.map_nil, List.prod_nil]

private lemma compProdSum_succ {α : Type*} [CommRing α] (f : ℕ → α) (k : ℕ) :
    compProdSum f (k + 1) =
      ∑ m ∈ Finset.Icc 1 (k + 1), f m * compProdSum f (k + 1 - m) := by
  rw [compProdSum]
  rw [Fintype.sum_equiv (compositionSplitEquiv (Nat.succ_pos k)) _
      (fun p ↦ f p.1.1 * (p.2.blocks.map f).prod) fun μ ↦ ?_]
  · rw [Fintype.sum_sigma]
    simp_rw [← Finset.mul_sum]
    simpa [compProdSum] using Finset.sum_coe_sort (Finset.Icc 1 (k + 1))
      (fun m ↦ f m * ∑ μ : Composition (k + 1 - m), (μ.blocks.map f).prod)
  · have hne : μ.blocks ≠ [] := fun h ↦ by have := μ.blocks_sum; simp [h] at this
    conv_lhs => rw [← List.cons_head_tail hne]
    rw [List.map_cons, List.prod_cons]
    rfl

private lemma one_sub_mk_mul_one_add_compSeries {α : Type*} [CommRing α] (f : ℕ → α) :
    (1 - PowerSeries.mk fun m ↦ if m = 0 then 0 else f m) *
        (1 + PowerSeries.mk fun k ↦ if k = 0 then 0 else compProdSum f k) = 1 := by
  classical
  let B : α⟦X⟧ := PowerSeries.mk fun m ↦ if m = 0 then 0 else f m
  let G : α⟦X⟧ := 1 + PowerSeries.mk fun k ↦ if k = 0 then 0 else compProdSum f k
  have hG : G = PowerSeries.mk (compProdSum f) := by
    ext k
    rcases k with _ | k <;> simp [G, compProdSum_zero]
  change (1 - B) * G = 1
  rw [sub_mul, one_mul, hG]
  ext k
  rcases k with _ | k
  · simp [B, compProdSum_zero]
  · rw [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k)]
    have hmul : PowerSeries.coeff (k + 1) (B * PowerSeries.mk (compProdSum f)) =
        compProdSum f (k + 1) := by
      rw [PowerSeries.coeff_mul]
      have hterm : ∀ p ∈ Finset.antidiagonal (k + 1),
          PowerSeries.coeff p.1 B * PowerSeries.coeff p.2 (PowerSeries.mk (compProdSum f)) =
            if p.1 = 0 then 0 else f p.1 * compProdSum f (k + 1 - p.1) := by
        intro p hp
        rw [Finset.mem_antidiagonal] at hp
        rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
        split_ifs with h0
        · simp
        · rw [show p.2 = k + 1 - p.1 by omega]
      rw [Finset.sum_congr rfl hterm]
      have hfilt :
          (∑ p ∈ Finset.antidiagonal (k + 1),
              if p.1 = 0 then (0 : α) else f p.1 * compProdSum f (k + 1 - p.1)) =
            ∑ p ∈ (Finset.antidiagonal (k + 1)).filter (fun p : ℕ × ℕ ↦ p.1 ≠ 0),
              f p.1 * compProdSum f (k + 1 - p.1) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases hp : p.1 = 0 <;> simp [hp]
      rw [hfilt, compProdSum_succ]
      refine Finset.sum_bij' (fun p _ ↦ p.1) (fun m hm ↦ (m, k + 1 - m)) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp
        exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hp.2, by omega⟩
      · intro m hm
        rw [Finset.mem_Icc] at hm
        exact Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by omega), by omega⟩
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp
        ext
        · rfl
        · dsimp; omega
      · intro m _; rfl
      · intro _ _; rfl
    rw [hmul, sub_self]

private lemma compSeries_eq_invOfUnit_sub_one {α : Type*} [CommRing α] (f : ℕ → α) :
    (PowerSeries.mk fun k ↦ if k = 0 then 0 else compProdSum f k) =
      PowerSeries.invOfUnit (1 - PowerSeries.mk fun m ↦ if m = 0 then 0 else f m) 1 - 1 := by
  let B : α⟦X⟧ := PowerSeries.mk fun m ↦ if m = 0 then 0 else f m
  let G : α⟦X⟧ := PowerSeries.mk fun k ↦ if k = 0 then 0 else compProdSum f k
  have hconst : PowerSeries.constantCoeff (1 - B) = 1 := by simp [B]
  have hmul :=
    congrArg (PowerSeries.invOfUnit (1 - B) 1 * ·) (one_sub_mk_mul_one_add_compSeries f)
  change PowerSeries.invOfUnit (1 - B) 1 * ((1 - B) * (1 + G)) =
      PowerSeries.invOfUnit (1 - B) 1 * 1 at hmul
  rw [← mul_assoc, PowerSeries.invOfUnit_mul (1 - B) 1 (hconst.trans Units.val_one.symm),
    one_mul, mul_one] at hmul
  exact eq_sub_of_add_eq' hmul

private lemma coeff_one_sub_C_mul_X_mul_zero {R : Type*} [CommRing R] (a : R) (g : R⟦X⟧) :
    PowerSeries.coeff 0 ((1 - PowerSeries.C a * PowerSeries.X) * g) = PowerSeries.coeff 0 g := by
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero]

private lemma coeff_one_sub_C_mul_X_mul_succ {R : Type*} [CommRing R] (a : R) (g : R⟦X⟧)
    (m : ℕ) :
    PowerSeries.coeff (m + 1) ((1 - PowerSeries.C a * PowerSeries.X) * g) =
      PowerSeries.coeff (m + 1) g - a * PowerSeries.coeff m g := by
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]

private lemma invOfUnit_one_sub_C_mul_X_pow {R : Type*} [CommRing R] (a : R) (j : ℕ) :
    (PowerSeries.invOfUnit (1 - PowerSeries.C a * PowerSeries.X) 1) ^ (j + 1) =
      PowerSeries.mk fun m ↦ (Nat.choose (m + j) j : R) * a ^ m := by
  let φ : R⟦X⟧ := 1 - PowerSeries.C a * PowerSeries.X
  let U : R⟦X⟧ := PowerSeries.invOfUnit φ 1
  let M : ℕ → R⟦X⟧ := fun k ↦ PowerSeries.mk fun m ↦ (Nat.choose (m + k) k : R) * a ^ m
  have hc : PowerSeries.constantCoeff φ = 1 := by simp [φ]
  have hinv : U * φ = 1 := PowerSeries.invOfUnit_mul φ 1 (hc.trans Units.val_one.symm)
  have h0 : φ * M 0 = 1 := by
    ext m
    rcases m with _ | m
    · simp [φ, M, coeff_one_sub_C_mul_X_mul_zero]
    · simp only [φ, M, coeff_one_sub_C_mul_X_mul_succ, PowerSeries.coeff_mk, Nat.add_zero,
        Nat.choose_zero_right, Nat.cast_one, one_mul, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m)]
      rw [pow_succ']
      ring
  have hsucc : ∀ k : ℕ, φ * M (k + 1) = M k := by
    intro k
    ext m
    rcases m with _ | m
    · simp [φ, M, coeff_one_sub_C_mul_X_mul_zero]
    · simp only [φ, M, coeff_one_sub_C_mul_X_mul_succ, PowerSeries.coeff_mk]
      have hch : m + 1 + (k + 1) = (m + k + 1) + 1 := by omega
      have hch2 : m + (k + 1) = m + k + 1 := by omega
      rw [hch, hch2, Nat.choose_succ_succ (m + k + 1) k, Nat.cast_add, pow_succ']
      have hch3 : m + 1 + k = m + k + 1 := by omega
      rw [hch3]
      ring
  change U ^ (j + 1) = M j
  induction j with
  | zero => rw [pow_one, ← one_mul (M 0), ← hinv, mul_assoc, h0, mul_one]
  | succ k ih => rw [pow_succ', ih, ← hsucc k, ← mul_assoc, hinv, one_mul]

section
open scoped PowerSeries.WithPiTopology

private lemma hasSum_powerSeries_of_coeff_sum {R : Type*} [CommRing R] [TopologicalSpace R]
    {t : ℕ → R⟦X⟧} {S : R⟦X⟧}
    (hzero : ∀ d j : ℕ, d ≤ j → PowerSeries.coeff d (t j) = 0)
    (hsum : ∀ m N : ℕ, m ≤ N →
      PowerSeries.coeff m S = PowerSeries.coeff m (∑ j ∈ Finset.range N, t j)) :
    HasSum t S := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  have hcoeff := hsum d d le_rfl
  rw [map_sum] at hcoeff
  rw [hcoeff]
  exact hasSum_sum_of_ne_finset_zero fun j hj ↦
    hzero d j (by simpa [Finset.mem_range] using hj)

end

end CompositionPowerSeries

section PathExample

private lemma mem_boundaries_iff_path {k : ℕ} (μ : Composition k) (i : Fin (k - 1)) :
    (⟨1 + i.1, by omega⟩ : Fin (k + 1)) ∈ μ.boundaries ↔
      μ.index ⟨i.1, by omega⟩ ≠ μ.index ⟨i.1 + 1, by omega⟩ := by
  constructor
  · intro hmem heq
    simp only [Composition.boundaries, Finset.mem_map, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding, Fin.ext_iff, Composition.boundary,
      OrderEmbedding.coe_ofStrictMono] at hmem
    obtain ⟨r, hr⟩ := hmem
    rcases le_or_gt r.1 (μ.index ⟨i.1, by omega⟩).1 with hle | hlt
    · have h12 : 1 + i.1 ≤ i.1 := by
        rw [← hr]
        exact (μ.monotone_sizeUpTo hle).trans (μ.sizeUpTo_index_le _)
      omega
    · have h1 := μ.monotone_sizeUpTo (Nat.succ_le_of_lt hlt)
      have h2 := μ.lt_sizeUpTo_index_succ ⟨i.1 + 1, by omega⟩
      rw [← heq] at h2
      simp only [Fin.val_succ, Nat.succ_eq_add_one] at h1 h2
      omega
  · intro hne
    have hle : (μ.index ⟨i.1, by omega⟩).1 ≤ (μ.index ⟨i.1 + 1, by omega⟩).1 := by
      by_contra! hgt
      have h1 := μ.monotone_sizeUpTo (Nat.succ_le_of_lt hgt)
      have h2 := μ.lt_sizeUpTo_index_succ ⟨i.1 + 1, by omega⟩
      have h3 := μ.sizeUpTo_index_le ⟨i.1, by omega⟩
      change μ.sizeUpTo (μ.index ⟨i.1, by omega⟩) ≤ i.1 at h3
      simp only [Fin.val_succ, Nat.succ_eq_add_one] at h1 h2
      omega
    have hlt : (μ.index ⟨i.1, by omega⟩).1 + 1 ≤ (μ.index ⟨i.1 + 1, by omega⟩).1 :=
      Nat.lt_of_le_of_ne hle (Fin.val_ne_iff.mpr hne)
    have h1 := μ.monotone_sizeUpTo hlt
    have h2 := μ.sizeUpTo_index_le ⟨i.1 + 1, by omega⟩
    change μ.sizeUpTo (μ.index ⟨i.1 + 1, by omega⟩) ≤ i.1 + 1 at h2
    have h3 := μ.lt_sizeUpTo_index_succ ⟨i.1, by omega⟩
    simp only [Fin.val_succ] at h1 h2 h3
    have hsum_eq : μ.sizeUpTo ((μ.index ⟨i.1, by omega⟩).1 + 1) = 1 + i.1 := by omega
    simp only [Composition.boundaries, Finset.mem_map, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding, Fin.ext_iff, Composition.boundary,
      OrderEmbedding.coe_ofStrictMono]
    exact ⟨⟨(μ.index ⟨i.1, by omega⟩).1 + 1,
      Nat.succ_lt_succ (μ.index ⟨i.1, by omega⟩).isLt⟩, hsum_eq⟩

/-- Explicit bijection between edge subsets of `SimpleGraph.pathGraph k` and `Composition k`,
where missing edges correspond to boundaries between blocks (`ex:paths`). -/
def pathEdgeSetEquivComposition (k : ℕ) :
    {S : Finset (Sym2 (Fin k)) // S ∈ (SimpleGraph.pathGraph k).edgeFinset.powerset} ≃
      Composition k :=
  let e1 :
      {S : Finset (Sym2 (Fin k)) // S ∈ (SimpleGraph.pathGraph k).edgeFinset.powerset} ≃
        Finset (Fin (k - 1)) :=
    { toFun := fun S ↦ Finset.univ.filter fun i : Fin (k - 1) ↦
        SimpleGraph.pathGraphEdgeEmb k i ∉ S.1
      invFun := fun B ↦
        ⟨(Finset.univ \ B).map (SimpleGraph.pathGraphEdgeEmb k), by
          rw [Finset.mem_powerset, SimpleGraph.edgeFinset_pathGraph]
          exact Finset.map_subset_map.mpr (Finset.subset_univ _)⟩
      left_inv := fun S ↦ by
        ext e
        simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter,
          true_and, not_not]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro he
          have he' : e ∈ (SimpleGraph.pathGraph k).edgeFinset := Finset.mem_powerset.mp S.2 he
          rw [SimpleGraph.edgeFinset_pathGraph, Finset.mem_map] at he'
          obtain ⟨i, _, rfl⟩ := he'
          exact ⟨i, he, rfl⟩
      right_inv := fun B ↦ by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_map, Finset.mem_sdiff,
          true_and, EmbeddingLike.apply_eq_iff_eq, exists_eq_right, not_not] }
  (e1.trans (compositionAsSetEquiv k).symm).trans (compositionEquiv k).symm

private lemma pathEdgeSetEquivComposition_index_eq_iff {k : ℕ}
    (S : {S : Finset (Sym2 (Fin k)) // S ∈ (SimpleGraph.pathGraph k).edgeFinset.powerset})
    (i : Fin (k - 1)) :
    (pathEdgeSetEquivComposition k S).index ⟨i.1, by omega⟩ =
        (pathEdgeSetEquivComposition k S).index ⟨i.1 + 1, by omega⟩ ↔
      SimpleGraph.pathGraphEdgeEmb k i ∈ S.1 := by
  let B : Finset (Fin (k - 1)) :=
    Finset.univ.filter fun j : Fin (k - 1) ↦ SimpleGraph.pathGraphEdgeEmb k j ∉ S.1
  let c : CompositionAsSet k := (compositionAsSetEquiv k).symm B
  let μ : Composition k := (compositionEquiv k).symm c
  have hμ : pathEdgeSetEquivComposition k S = μ := rfl
  rw [hμ]
  have hbound : μ.boundaries = c.boundaries := by
    change c.toComposition.boundaries = c.boundaries
    exact CompositionAsSet.toComposition_boundaries c
  have hmemB : i ∈ B ↔ (⟨1 + i.1, by omega⟩ : Fin (k + 1)) ∈ μ.boundaries := by
    rw [hbound]
    have hinv : compositionAsSetEquiv k c = B := (compositionAsSetEquiv k).apply_symm_apply B
    rw [← hinv]
    simp [compositionAsSetEquiv]
  have hiB : i ∈ B ↔ SimpleGraph.pathGraphEdgeEmb k i ∉ S.1 := by
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← not_iff_not, ← hiB, hmemB, mem_boundaries_iff_path μ i]

private lemma reachable_edgeSubgraph_pathGraph_iff {k : ℕ}
    (S : {S : Finset (Sym2 (Fin k)) // S ∈ (SimpleGraph.pathGraph k).edgeFinset.powerset})
    (u v : Fin k) :
    (edgeSubgraph (SimpleGraph.pathGraph k) S.1).Reachable u v ↔
      (pathEdgeSetEquivComposition k S).index u = (pathEdgeSetEquivComposition k S).index v := by
  let H := edgeSubgraph (SimpleGraph.pathGraph k) S.1
  let μ := pathEdgeSetEquivComposition k S
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => rfl
    | @cons a b c hab _ ih =>
      rw [edgeSubgraph_adj, SimpleGraph.pathGraph_adj] at hab
      have hab_idx : μ.index a = μ.index b := by
        rcases hab.1 with h | h
        · let i : Fin (k - 1) := ⟨a.1, by omega⟩
          have ha : (⟨i.1, by omega⟩ : Fin k) = a := Fin.ext rfl
          have hb : (⟨i.1 + 1, by omega⟩ : Fin k) = b := Fin.ext h
          have hmem : SimpleGraph.pathGraphEdgeEmb k i ∈ S.1 := by
            rw [SimpleGraph.pathGraphEdgeEmb_apply, ha, hb]
            exact hab.2
          have h_eq := (pathEdgeSetEquivComposition_index_eq_iff S i).mpr hmem
          rwa [ha, hb] at h_eq
        · let i : Fin (k - 1) := ⟨b.1, by omega⟩
          have hb : (⟨i.1, by omega⟩ : Fin k) = b := Fin.ext rfl
          have ha : (⟨i.1 + 1, by omega⟩ : Fin k) = a := Fin.ext h
          have hmem : SimpleGraph.pathGraphEdgeEmb k i ∈ S.1 := by
            rw [SimpleGraph.pathGraphEdgeEmb_apply, hb, ha, Sym2.eq_swap]
            exact hab.2
          have h_eq := (pathEdgeSetEquivComposition_index_eq_iff S i).mpr hmem
          rw [ha, hb] at h_eq
          exact h_eq.symm
      exact hab_idx.trans ih
  · intro heq
    let j := μ.index u
    have hstep : ∀ (d : ℕ) (x : Fin k) (hd : x.1 + d < μ.sizeUpTo (j.1 + 1)),
        μ.sizeUpTo j.1 ≤ x.1 → H.Reachable x ⟨x.1 + d, by
          have := μ.sizeUpTo_le (j.1 + 1); omega⟩ := by
      intro d
      induction d with
      | zero =>
        intro x _ _; exact SimpleGraph.Reachable.refl x
      | succ d ih =>
        intro x hd hx
        have hd' : x.1 + d < μ.sizeUpTo (j.1 + 1) := by omega
        have hreach1 := ih x hd' hx
        let y : Fin k := ⟨x.1 + d, by have := μ.sizeUpTo_le (j.1 + 1); omega⟩
        let z : Fin k := ⟨x.1 + (d + 1), by have := μ.sizeUpTo_le (j.1 + 1); omega⟩
        have hy_idx : μ.index y = j := by
          symm
          rw [← μ.mem_range_embedding_iff', μ.mem_range_embedding_iff, Nat.succ_eq_add_one]
          exact ⟨by dsimp [y]; omega, by dsimp [y]; omega⟩
        have hz_idx : μ.index z = j := by
          symm
          rw [← μ.mem_range_embedding_iff', μ.mem_range_embedding_iff, Nat.succ_eq_add_one]
          exact ⟨by dsimp [z]; omega, by dsimp [z]; omega⟩
        let i : Fin (k - 1) := ⟨x.1 + d, by have := μ.sizeUpTo_le (j.1 + 1); omega⟩
        have hmem : SimpleGraph.pathGraphEdgeEmb k i ∈ S.1 :=
          (pathEdgeSetEquivComposition_index_eq_iff S i).mp (hy_idx.trans hz_idx.symm)
        have hadj : H.Adj y z := by
          rw [edgeSubgraph_adj]
          exact ⟨SimpleGraph.pathGraph_adj.mpr (Or.inl rfl), hmem⟩
        exact hreach1.trans hadj.reachable
    have hj_lt : μ.sizeUpTo j.1 < k := by
      have := μ.sizeUpTo_index_le u
      change μ.sizeUpTo j.1 ≤ u.1 at this
      omega
    have hstart : ∀ w : Fin k, μ.index w = j → H.Reachable ⟨μ.sizeUpTo j.1, hj_lt⟩ w := by
      intro w hw
      have hle : μ.sizeUpTo j.1 ≤ w.1 := by
        rw [← hw]; exact μ.sizeUpTo_index_le w
      have hlt : w.1 < μ.sizeUpTo (j.1 + 1) := by
        have := μ.lt_sizeUpTo_index_succ w
        rw [hw, Fin.val_succ] at this
        exact this
      let x₀ : Fin k := ⟨μ.sizeUpTo j.1, hj_lt⟩
      have hreach := hstep (w.1 - μ.sizeUpTo j.1) x₀ (by dsimp [x₀]; omega) le_rfl
      have hfin : (⟨x₀.1 + (w.1 - μ.sizeUpTo j.1), by
          have := μ.sizeUpTo_le (j.1 + 1); dsimp [x₀]; omega⟩ : Fin k) = w := by
        ext; dsimp [x₀]; omega
      rwa [hfin] at hreach
    exact (hstart u rfl).symm.trans (hstart v heq.symm)

/-- For any edge subset $S \subseteq E(P_k)$ and commutative-monoid weight function $f$, the
product of $f(|C|)$ over connected components $C$ of $(V, S)$ equals the product of $f(m)$ over
the parts $m$ of `pathEdgeSetEquivComposition k S` (`ex:paths`). -/
theorem prod_componentVertexFinset_pathGraph {k : ℕ} {α : Type*} [CommMonoid α]
    (f : ℕ → α)
    (S : {S : Finset (Sym2 (Fin k)) // S ∈ (SimpleGraph.pathGraph k).edgeFinset.powerset}) :
    (∏ C : (edgeSubgraph (SimpleGraph.pathGraph k) S.1).ConnectedComponent,
        f (componentVertexFinset (SimpleGraph.pathGraph k) S.1 C).card) =
      ((pathEdgeSetEquivComposition k S).blocks.map f).prod := by
  let H := edgeSubgraph (SimpleGraph.pathGraph k) S.1
  let μ := pathEdgeSetEquivComposition k S
  let e : Fin μ.length ≃ H.ConnectedComponent :=
    { toFun := fun j ↦ H.connectedComponentMk (μ.embedding j ⟨0, μ.one_le_blocksFun j⟩)
      invFun := fun C ↦ Quot.lift μ.index
        (fun u v h ↦ (reachable_edgeSubgraph_pathGraph_iff S u v).mp h) C
      left_inv := fun j ↦ by
        change μ.index (μ.embedding j ⟨0, μ.one_le_blocksFun j⟩) = j
        exact μ.index_embedding j _
      right_inv := fun C ↦ by
        obtain ⟨u, rfl⟩ := C.exists_rep
        apply SimpleGraph.ConnectedComponent.sound
        rw [reachable_edgeSubgraph_pathGraph_iff S]
        change μ.index (μ.embedding (μ.index u) _) = μ.index u
        exact μ.index_embedding _ _ }
  rw [← Fintype.prod_equiv e (fun j ↦ f (μ.blocksFun j)) _ fun j ↦ ?_]
  · rw [← μ.ofFn_blocksFun, List.map_ofFn, Function.comp_def, List.prod_ofFn]
  · congr 1
    have hset : componentVertexFinset (SimpleGraph.pathGraph k) S.1 (e j) =
        Finset.univ.map (μ.embedding j).toEmbedding := by
      ext v
      rw [mem_componentVertexFinset, Finset.mem_map]
      simp only [e, Equiv.coe_fn_mk, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
      change H.connectedComponentMk v =
          H.connectedComponentMk (μ.embedding j ⟨0, μ.one_le_blocksFun j⟩) ↔
        ∃ a : Fin (μ.blocksFun j), μ.embedding j a = v
      rw [SimpleGraph.ConnectedComponent.eq, reachable_edgeSubgraph_pathGraph_iff S,
        μ.index_embedding]
      change μ.index v = j ↔ _
      rw [eq_comm, ← μ.mem_range_embedding_iff']
      simp [Set.mem_range]
    rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Exact subset and composition expansions of $\widetilde{\chi}_{P_k}^{\mathbf{1}}(q, x)$
for $k \ge 1$ (`ex:paths`). -/
theorem qChromaticPoly_pathGraph_one {k : ℕ} (hk : 0 < k) :
    qChromaticPoly (SimpleGraph.pathGraph k) (fun _ ↦ 1) =
      Polynomial.C ((-ratFuncQ) ^ k) *
        ∑ S ∈ (SimpleGraph.pathGraph k).edgeFinset.powerset,
          ∏ C : (edgeSubgraph (SimpleGraph.pathGraph k) S).ConnectedComponent,
            phiPoly (componentVertexFinset (SimpleGraph.pathGraph k) S C).card := by
  simpa using qChromaticPoly_one_eq_sum_subsets_phiPoly_of_isTree (SimpleGraph.pathGraph k)
    (SimpleGraph.isTree_pathGraph.mpr hk.ne')

/-- Composition expansion of $\widetilde{\chi}_{P_k}^{\mathbf{1}}(q, x)$ for $k \ge 1$
(`ex:paths`). -/
theorem qChromaticPoly_pathGraph_one_eq_sum_composition {k : ℕ} (hk : 0 < k) :
    qChromaticPoly (SimpleGraph.pathGraph k) (fun _ ↦ 1) =
      Polynomial.C ((-ratFuncQ) ^ k) *
        ∑ μ : Composition k, (μ.blocks.map phiPoly).prod := by
  rw [qChromaticPoly_pathGraph_one hk]
  congr 1
  rw [← Finset.sum_coe_sort]
  exact Fintype.sum_equiv (pathEdgeSetEquivComposition k) _ _
    fun S ↦ prod_componentVertexFinset_pathGraph phiPoly S

/-- Generating series $\sum_{k \ge 1} \widetilde{\chi}_{P_k}^{\mathbf{1}}(q, x)\, t^k$ in
$\mathbb{Q}(q)[x]\llbracket t \rrbracket$ (`ex:paths`). -/
noncomputable def pathPolyGenSeries : PowerSeries (Polynomial (RatFunc ℚ)) :=
  PowerSeries.mk fun k ↦ if k = 0 then 0 else qChromaticPoly (SimpleGraph.pathGraph k) (fun _ ↦ 1)

/-- Definitional unfolding of `pathPolyGenSeries`. -/
theorem pathPolyGenSeries_def :
    pathPolyGenSeries =
      PowerSeries.mk fun k ↦
        if k = 0 then 0 else qChromaticPoly (SimpleGraph.pathGraph k) (fun _ ↦ 1) := by
  unfold pathPolyGenSeries; rfl

/-- Coefficients of `pathPolyGenSeries`. -/
@[simp, grind =] theorem coeff_pathPolyGenSeries (k : ℕ) :
    PowerSeries.coeff k pathPolyGenSeries =
      if k = 0 then 0 else qChromaticPoly (SimpleGraph.pathGraph k) (fun _ ↦ 1) := by
  rw [pathPolyGenSeries_def, PowerSeries.coeff_mk]

/-- Single-block generating series $\sum_{m \ge 1} \Phi(q, x, m) (-q t)^m$ for paths. -/
noncomputable def pathPolyBlockSeries : PowerSeries (Polynomial (RatFunc ℚ)) :=
  PowerSeries.mk fun m ↦ if m = 0 then 0 else phiPoly m * Polynomial.C ((-ratFuncQ) ^ m)

/-- Definitional unfolding of `pathPolyBlockSeries`. -/
theorem pathPolyBlockSeries_def :
    pathPolyBlockSeries =
      PowerSeries.mk fun m ↦ if m = 0 then 0 else phiPoly m * Polynomial.C ((-ratFuncQ) ^ m) := by
  unfold pathPolyBlockSeries; rfl

/-- Coefficients of `pathPolyBlockSeries`. -/
@[simp, grind =] theorem coeff_pathPolyBlockSeries (m : ℕ) :
    PowerSeries.coeff m pathPolyBlockSeries =
      if m = 0 then 0 else phiPoly m * Polynomial.C ((-ratFuncQ) ^ m) := by
  rw [pathPolyBlockSeries_def, PowerSeries.coeff_mk]

private lemma list_prod_map_mul_pow {α : Type*} [CommRing α] (f : ℕ → α) (a : α) :
    ∀ l : List ℕ, (l.map fun m ↦ f m * a ^ m).prod = (l.map f).prod * a ^ l.sum
  | [] => by simp
  | m :: l => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons, list_prod_map_mul_pow f a l, pow_add]
    ring

private lemma prod_map_phiPoly_mul_C {k : ℕ} (μ : Composition k) :
    (μ.blocks.map fun m ↦ phiPoly m * Polynomial.C ((-ratFuncQ) ^ m)).prod =
      (μ.blocks.map phiPoly).prod * Polynomial.C ((-ratFuncQ) ^ k) := by
  have h := list_prod_map_mul_pow phiPoly (Polynomial.C (-ratFuncQ)) μ.blocks
  simp only [← map_pow, μ.blocks_sum] at h
  exact h

/-- Composition expansion of the path generating function (`ex:paths`). -/
theorem pathPolyGenSeries_eq_sum_composition :
    pathPolyGenSeries =
      PowerSeries.mk fun k ↦
        if k = 0 then 0
        else ∑ μ : Composition k,
          (μ.blocks.map fun m ↦ phiPoly m * Polynomial.C ((-ratFuncQ) ^ m)).prod := by
  ext k
  rw [coeff_pathPolyGenSeries, PowerSeries.coeff_mk]
  split_ifs with hk
  · rfl
  · rw [qChromaticPoly_pathGraph_one_eq_sum_composition (Nat.pos_of_ne_zero hk), mul_comm]
    simp_rw [prod_map_phiPoly_mul_C, ← Finset.sum_mul]

/-- Functional equation $(1 - \mathrm{pathPolyBlockSeries})(1 + \mathrm{pathPolyGenSeries}) = 1$
(`ex:paths`). -/
theorem one_sub_pathPolyBlockSeries_mul_one_add_pathPolyGenSeries :
    (1 - pathPolyBlockSeries) * (1 + pathPolyGenSeries) = 1 := by
  rw [pathPolyBlockSeries_def, pathPolyGenSeries_eq_sum_composition]
  exact one_sub_mk_mul_one_add_compSeries (fun m ↦ phiPoly m * Polynomial.C ((-ratFuncQ) ^ m))

/-- Closed-form inverse formula for `pathPolyGenSeries` (`ex:paths`). -/
theorem pathPolyGenSeries_eq_invOfUnit_sub_one :
    pathPolyGenSeries = PowerSeries.invOfUnit (1 - pathPolyBlockSeries) 1 - 1 := by
  rw [pathPolyBlockSeries_def, pathPolyGenSeries_eq_sum_composition]
  exact compSeries_eq_invOfUnit_sub_one (fun m ↦ phiPoly m * Polynomial.C ((-ratFuncQ) ^ m))

end PathExample

section StarExample

private def starEdgeEmb (k : ℕ) : Fin k ↪ Sym2 (Fin (k + 1)) where
  toFun i := s((0 : Fin (k + 1)), i.succ)
  inj' i j hij := by
    rw [Sym2.eq_iff] at hij
    rcases hij with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Fin.succ_injective _ h2
    · exact absurd h1.symm (Fin.succ_ne_zero j)

private lemma starEdgeEmb_apply (k : ℕ) (i : Fin k) :
    starEdgeEmb k i = s((0 : Fin (k + 1)), i.succ) := rfl

/-- The edge finset of `SimpleGraph.starGraph (0 : Fin (k + 1))` is the image of `Fin k` under
$i \mapsto \{0, i + 1\}$. -/
theorem edgeFinset_starGraph (k : ℕ) :
    (SimpleGraph.starGraph (0 : Fin (k + 1))).edgeFinset =
      Finset.univ.image fun i : Fin k ↦ s((0 : Fin (k + 1)), i.succ) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.starGraph_adj,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, rfl | rfl⟩
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hne.symm
        exact ⟨j, rfl⟩
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hne
        exact ⟨j, Sym2.eq_swap⟩
    · rintro ⟨j, hj⟩
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (u = 0 ∧ v = j.succ) ∨ (u = j.succ ∧ v = 0) := by
        simpa [Sym2.eq_iff] using hj.symm
      · exact ⟨(Fin.succ_ne_zero j).symm, Or.inl rfl⟩
      · exact ⟨Fin.succ_ne_zero j, Or.inr rfl⟩

/-- The star graph $S_{k + 1}$ has exactly $k$ edges. -/
theorem card_edgeFinset_starGraph (k : ℕ) :
    (SimpleGraph.starGraph (0 : Fin (k + 1))).edgeFinset.card = k := by
  have hinj : Function.Injective (fun i : Fin k ↦ s((0 : Fin (k + 1)), i.succ)) :=
    (starEdgeEmb k).injective
  rw [edgeFinset_starGraph, Finset.card_image_of_injective _ hinj,
    Finset.card_univ, Fintype.card_fin]

/-- For any subset $S \subseteq E(S_{k + 1})$ and commutative-monoid weight $f$, the component
product over $(V, S)$ equals $f(|S| + 1) f(1)^{k - |S|}$ (`ex:stars`). -/
theorem prod_componentVertexFinset_starGraph {k : ℕ} {α : Type*} [CommMonoid α] (f : ℕ → α)
    {S : Finset (Sym2 (Fin (k + 1)))}
    (hS : S ∈ (SimpleGraph.starGraph (0 : Fin (k + 1))).edgeFinset.powerset) :
    (∏ C : (edgeSubgraph (SimpleGraph.starGraph (0 : Fin (k + 1))) S).ConnectedComponent,
        f (componentVertexFinset (SimpleGraph.starGraph (0 : Fin (k + 1))) S C).card) =
      f (S.card + 1) * f 1 ^ (k - S.card) := by
  classical
  let G := SimpleGraph.starGraph (0 : Fin (k + 1))
  let H := edgeSubgraph G S
  let active : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ starEdgeEmb k i ∈ S
  have hS_eq : S = active.map (starEdgeEmb k) := by
    ext e
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, active]
    constructor
    · intro he
      have he' := Finset.mem_powerset.mp hS he
      rw [edgeFinset_starGraph, Finset.mem_image] at he'
      obtain ⟨i, _, rfl⟩ := he'
      exact ⟨i, he, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact hi
  have hcard_active : active.card = S.card := by rw [hS_eq, Finset.card_map]
  have hreach0 : ∀ i : Fin k, H.Reachable 0 i.succ ↔ i ∈ active := by
    intro i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, active]
    constructor
    · rintro ⟨p⟩
      have hadj : ∀ {w : Fin (k + 1)}, H.Adj i.succ w → w = 0 ∧ starEdgeEmb k i ∈ S := by
        intro w hw
        rw [edgeSubgraph_adj] at hw
        have h0 : w = 0 := by
          have := SimpleGraph.starGraph_adj.mp hw.1
          rcases this.2 with h | h
          · exact absurd h (Fin.succ_ne_zero i)
          · exact h
        subst h0
        exact ⟨rfl, by simpa [starEdgeEmb_apply, Sym2.eq_swap] using hw.2⟩
      have hstep : ∀ {a b : Fin (k + 1)} (q : H.Walk a b), b = i.succ → a ≠ i.succ →
          starEdgeEmb k i ∈ S := by
        intro a b q
        induction q with
        | nil => intro hb ha; exact absurd hb ha
        | @cons x y z hxy q ih =>
          intro hz hx
          by_cases hy : y = i.succ
          · subst hy
            exact (hadj hxy.symm).2
          · exact ih hz hy
      exact hstep p rfl (Fin.succ_ne_zero i).symm
    · intro hi
      exact SimpleGraph.Adj.reachable (by
        rw [edgeSubgraph_adj]
        exact ⟨SimpleGraph.starGraph_center_adj (Fin.succ_ne_zero i).symm, hi⟩)
  have hiso : ∀ i j : Fin k, i ∉ active → H.Reachable i.succ j.succ → i = j := by
    intro i j hi hreach
    obtain ⟨p⟩ := hreach
    generalize hu : i.succ = u at p
    generalize hv : j.succ = v at p
    cases p with
    | nil => exact Fin.succ_injective _ (hu.trans hv.symm)
    | @cons _ w _ hpw _ =>
      have hpw' : H.Adj i.succ w := hu ▸ hpw
      have hpw_adj := (edgeSubgraph_adj G S i.succ w).mp hpw'
      have hw0 : w = 0 := by
        have := SimpleGraph.starGraph_adj.mp hpw_adj.1
        rcases this.2 with h | h
        · exact absurd h (Fin.succ_ne_zero i)
        · exact h
      subst hw0
      exact absurd ((hreach0 i).mp (SimpleGraph.Adj.reachable hpw'.symm)) hi
  let C₀ : H.ConnectedComponent := H.connectedComponentMk 0
  rw [Finset.prod_eq_mul_prod_sdiff_singleton C₀ _ (fun h ↦ absurd (Finset.mem_univ C₀) h)]
  have hC₀_card : (componentVertexFinset G S C₀).card = S.card + 1 := by
    have hset : componentVertexFinset G S C₀ = insert 0 (active.map (Fin.succEmb k)) := by
      ext v
      rw [mem_componentVertexFinset, Finset.mem_insert, Finset.mem_map]
      change H.connectedComponentMk v = C₀ ↔ v = 0 ∨ ∃ i ∈ active, i.succ = v
      rw [SimpleGraph.ConnectedComponent.eq]
      rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨i, rfl⟩
      · simp
      · simp only [Fin.succ_ne_zero, false_or, Fin.succ_inj, exists_eq_right]
        exact ⟨fun h ↦ (hreach0 i).mp h.symm, fun h ↦ ((hreach0 i).mpr h).symm⟩
    rw [hset, Finset.card_insert_of_notMem (by simp), Finset.card_map, hcard_active, add_comm]
  rw [hC₀_card]
  congr 1
  have hbij :
      (∏ C ∈ Finset.univ \ {C₀}, f (componentVertexFinset G S C).card) =
        ∏ i ∈ Finset.univ \ active, f 1 := by
    symm
    refine Finset.prod_bij (fun i _ ↦ H.connectedComponentMk i.succ) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_sdiff] at hi ⊢
      rw [Finset.mem_singleton]
      refine ⟨Finset.mem_univ _, fun heq ↦ hi.2 ?_⟩
      rw [SimpleGraph.ConnectedComponent.eq] at heq
      exact (hreach0 i).mp heq.symm
    · intro i₁ hi₁ i₂ _ heq
      rw [Finset.mem_sdiff] at hi₁
      rw [SimpleGraph.ConnectedComponent.eq] at heq
      exact hiso i₁ i₂ hi₁.2 heq
    · intro C hC
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hC
      obtain ⟨v, rfl⟩ := C.exists_rep
      have hv0 : v ≠ 0 := fun h0 ↦ hC.2 (by rw [h0]; rfl)
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hv0
      refine ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hact ↦ hC.2 ?_⟩, rfl⟩
      exact SimpleGraph.ConnectedComponent.sound ((hreach0 i).mpr hact).symm
    · intro i hi
      rw [Finset.mem_sdiff] at hi
      congr 1
      have hsing : componentVertexFinset G S (H.connectedComponentMk i.succ) = {i.succ} := by
        ext v
        rw [mem_componentVertexFinset, Finset.mem_singleton]
        change H.connectedComponentMk v = H.connectedComponentMk i.succ ↔ v = i.succ
        rw [SimpleGraph.ConnectedComponent.eq]
        constructor
        · intro hreach
          rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨j, rfl⟩
          · exact absurd ((hreach0 i).mp hreach) hi.2
          · rw [hiso i j hi.2 hreach.symm]
        · rintro rfl
          exact SimpleGraph.Reachable.refl _
      rw [hsing, Finset.card_singleton]
  rw [hbij, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ active),
    Finset.card_univ, Fintype.card_fin, hcard_active]

private lemma sum_powerset_card_eq {α β : Type*} [AddCommMonoid β] (E : Finset α)
    (f : ℕ → β) :
    ∑ S ∈ E.powerset, f S.card = ∑ j ∈ Finset.range (E.card + 1), E.card.choose j • f j := by
  classical
  rw [Finset.powerset_card_biUnion, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_congr rfl (fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]),
      Finset.sum_const, Finset.card_powersetCard]
  · intro i _ j _ hij
    exact Finset.disjoint_powersetCard_of_ne hij E E

private lemma neg_one_pow_add_two_mul {R : Type*} [Ring R] (a b : ℕ) :
    (-1 : R) ^ (a + 2 * b) = (-1 : R) ^ a := by
  rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

/-- Exact binomial expansion of $\widetilde{\chi}_{S_{k+1}}^{\mathbf{1}}(q, x)$ (`ex:stars`). -/
theorem qChromaticPoly_starGraph_one (k : ℕ) :
    qChromaticPoly (SimpleGraph.starGraph (0 : Fin (k + 1))) (fun _ ↦ 1) =
      Polynomial.C ((-ratFuncQ) ^ (k + 1)) *
        ∑ j ∈ Finset.range (k + 1),
          Polynomial.C (k.choose j : RatFunc ℚ) * phiPoly (j + 1) *
            (-Polynomial.X) ^ (k - j) := by
  rw [qChromaticPoly_one_eq_sum_subsets_phiPoly_of_isTree _ (SimpleGraph.isTree_starGraph _),
    Fintype.card_fin]
  congr 1
  have hterm :
      ∑ S ∈ (SimpleGraph.starGraph (0 : Fin (k + 1))).edgeFinset.powerset,
          ∏ C : (edgeSubgraph (SimpleGraph.starGraph (0 : Fin (k + 1))) S).ConnectedComponent,
            phiPoly (componentVertexFinset (SimpleGraph.starGraph (0 : Fin (k + 1))) S C).card =
        ∑ S ∈ (SimpleGraph.starGraph (0 : Fin (k + 1))).edgeFinset.powerset,
          phiPoly (S.card + 1) * (-Polynomial.X) ^ (k - S.card) := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [prod_componentVertexFinset_starGraph phiPoly hS, phiPoly_one]
  rw [hterm, sum_powerset_card_eq _ (fun n ↦ phiPoly (n + 1) * (-Polynomial.X) ^ (k - n)),
    card_edgeFinset_starGraph]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [nsmul_eq_mul, ← map_natCast Polynomial.C, mul_assoc]

/-- Generating series $\sum_{k \ge 0} \widetilde{\chi}_{S_{k+1}}^{\mathbf{1}}(q, x)\, t^{k+1}$
in $\mathbb{Q}(q)[x]\llbracket t \rrbracket$ (`ex:stars`). -/
noncomputable def starPolyGenSeries : PowerSeries (Polynomial (RatFunc ℚ)) :=
  PowerSeries.mk fun m ↦
    match m with
    | 0 => 0
    | k + 1 => qChromaticPoly (SimpleGraph.starGraph (0 : Fin (k + 1))) (fun _ ↦ 1)

/-- Definitional unfolding of `starPolyGenSeries`. -/
theorem starPolyGenSeries_def :
    starPolyGenSeries =
      PowerSeries.mk fun m ↦
        match m with
        | 0 => 0
        | k + 1 => qChromaticPoly (SimpleGraph.starGraph (0 : Fin (k + 1))) (fun _ ↦ 1) := by
  unfold starPolyGenSeries; rfl

/-- Constant coefficient of `starPolyGenSeries`. -/
@[simp, grind =] theorem coeff_starPolyGenSeries_zero :
    PowerSeries.coeff 0 starPolyGenSeries = 0 := by
  rw [starPolyGenSeries_def, PowerSeries.coeff_mk]

/-- Positive-degree coefficients of `starPolyGenSeries`. -/
@[simp, grind =] theorem coeff_starPolyGenSeries_succ (k : ℕ) :
    PowerSeries.coeff (k + 1) starPolyGenSeries =
      qChromaticPoly (SimpleGraph.starGraph (0 : Fin (k + 1))) (fun _ ↦ 1) := by
  rw [starPolyGenSeries_def, PowerSeries.coeff_mk]

/-- The $j$-th summand $(-1)^{j+1} \Phi(q, x, j+1) \left(\frac{q t}{1 - x q t}\right)^{j+1}$ in
the star generating series (`ex:stars`). -/
noncomputable def starPolyGenTerm (j : ℕ) : PowerSeries (Polynomial (RatFunc ℚ)) :=
  PowerSeries.C ((-1 : Polynomial (RatFunc ℚ)) ^ (j + 1) * phiPoly (j + 1)) *
    (PowerSeries.C (Polynomial.C ratFuncQ) * PowerSeries.X) ^ (j + 1) *
    (PowerSeries.invOfUnit
      (1 - PowerSeries.C (Polynomial.X * Polynomial.C ratFuncQ) * PowerSeries.X) 1) ^ (j + 1)

/-- Definitional unfolding of `starPolyGenTerm`. -/
theorem starPolyGenTerm_def (j : ℕ) :
    starPolyGenTerm j =
      PowerSeries.C ((-1 : Polynomial (RatFunc ℚ)) ^ (j + 1) * phiPoly (j + 1)) *
        (PowerSeries.C (Polynomial.C ratFuncQ) * PowerSeries.X) ^ (j + 1) *
        (PowerSeries.invOfUnit
          (1 - PowerSeries.C (Polynomial.X * Polynomial.C ratFuncQ) * PowerSeries.X) 1) ^
            (j + 1) := by
  unfold starPolyGenTerm; rfl

private lemma starPolyGenTerm_eq (j : ℕ) :
    starPolyGenTerm j =
      PowerSeries.X ^ (j + 1) *
        (PowerSeries.C
            ((-1 : Polynomial (RatFunc ℚ)) ^ (j + 1) * phiPoly (j + 1) *
              Polynomial.C ratFuncQ ^ (j + 1)) *
          PowerSeries.mk fun m ↦
            (Nat.choose (m + j) j : Polynomial (RatFunc ℚ)) *
              (Polynomial.X * Polynomial.C ratFuncQ) ^ m) := by
  rw [starPolyGenTerm_def, invOfUnit_one_sub_C_mul_X_pow, mul_pow, ← map_pow]
  simp only [map_mul]
  ring

/-- Coefficients of `starPolyGenTerm j` vanish below degree $j + 1$ (`ex:stars`). -/
theorem coeff_starPolyGenTerm_of_lt {j m : ℕ} (hm : m < j + 1) :
    PowerSeries.coeff m (starPolyGenTerm j) = 0 := by
  rw [starPolyGenTerm_eq, PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le_of_gt hm)]

/-- Coefficient of $t^{k+1}$ in `starPolyGenTerm j` for $j \le k$ (`ex:stars`). -/
theorem coeff_starPolyGenTerm_succ_of_le {j k : ℕ} (hj : j ≤ k) :
    PowerSeries.coeff (k + 1) (starPolyGenTerm j) =
      Polynomial.C ((-ratFuncQ) ^ (k + 1)) *
        (Polynomial.C (k.choose j : RatFunc ℚ) * phiPoly (j + 1) *
          (-Polynomial.X) ^ (k - j)) := by
  rw [starPolyGenTerm_eq, PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega)]
  rw [show k + 1 - (j + 1) = k - j by omega, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  rw [show k - j + j = k by omega, mul_pow (Polynomial.X)]
  have hrq : (-ratFuncQ) ^ (k + 1) = (-1) ^ (k + 1) * ratFuncQ ^ (k + 1) := by
    rw [neg_eq_neg_one_mul, mul_pow]
  have hx : (-Polynomial.X : Polynomial (RatFunc ℚ)) ^ (k - j) =
      (-1) ^ (k - j) * Polynomial.X ^ (k - j) := by
    rw [neg_eq_neg_one_mul, mul_pow]
  have hpow : (-1 : Polynomial (RatFunc ℚ)) ^ (k + 1) * (-1) ^ (k - j) = (-1) ^ (j + 1) := by
    rw [← pow_add, show k + 1 + (k - j) = (j + 1) + 2 * (k - j) by omega,
      neg_one_pow_add_two_mul]
  have hq : Polynomial.C ratFuncQ ^ (j + 1) * Polynomial.C ratFuncQ ^ (k - j) =
      Polynomial.C (ratFuncQ ^ (k + 1)) := by
    rw [← pow_add, show j + 1 + (k - j) = k + 1 by omega, map_pow]
  rw [hrq, map_mul, map_pow, map_neg, map_one, hx, map_natCast, ← hpow, ← hq]
  ring

/-- Coefficient formula for `starPolyGenTerm j` at every degree $m \in \mathbb{N}$ (`ex:stars`).
-/
theorem coeff_starPolyGenTerm (j m : ℕ) :
    PowerSeries.coeff m (starPolyGenTerm j) =
      if j < m then
        Polynomial.C ((-ratFuncQ) ^ m) *
          (Polynomial.C ((m - 1).choose j : RatFunc ℚ) * phiPoly (j + 1) *
            (-Polynomial.X) ^ (m - 1 - j))
      else 0 := by
  rcases m with _ | k
  · simp [coeff_starPolyGenTerm_of_lt (Nat.succ_pos j)]
  · split_ifs with hjk
    · simpa using coeff_starPolyGenTerm_succ_of_le (Nat.lt_succ_iff.mp hjk)
    · exact coeff_starPolyGenTerm_of_lt (by omega)

/-- For every $m \le N$, the coefficient of $t^m$ in `starPolyGenSeries` equals that of the
partial sum $\sum_{j < N} \mathrm{starPolyGenTerm}(j)$ (`ex:stars`). -/
theorem coeff_starPolyGenSeries_eq_coeff_sum {m N : ℕ} (hm : m ≤ N) :
    PowerSeries.coeff m starPolyGenSeries =
      PowerSeries.coeff m (∑ j ∈ Finset.range N, starPolyGenTerm j) := by
  rw [map_sum]
  rcases m with _ | k
  · rw [coeff_starPolyGenSeries_zero, Finset.sum_eq_zero]
    intro j _
    exact coeff_starPolyGenTerm_of_lt (Nat.succ_pos j)
  · rw [coeff_starPolyGenSeries_succ, qChromaticPoly_starGraph_one, Finset.mul_sum]
    symm
    rw [← Finset.sum_subset (Finset.range_mono hm)]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      exact coeff_starPolyGenTerm_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    · intro j _ hjnot
      rw [Finset.mem_range, not_lt] at hjnot
      exact coeff_starPolyGenTerm_of_lt (Nat.lt_succ_of_le hjnot)

/-- Scoped discrete topology on $\mathbb{Q}(q)[x]$ for coefficientwise power-series sums. -/
scoped instance instTopologicalSpacePolyRatFunc : TopologicalSpace (Polynomial (RatFunc ℚ)) := ⊥

/-- Scoped discrete topology instance on $\mathbb{Q}(q)[x]$. -/
scoped instance instDiscreteTopologyPolyRatFunc : DiscreteTopology (Polynomial (RatFunc ℚ)) :=
  discreteTopology_bot _

/-- The generating series `starPolyGenSeries` is the unconditional sum of `starPolyGenTerm` in
the coefficientwise power-series topology (`ex:stars`). -/
theorem hasSum_starPolyGenTerm : HasSum starPolyGenTerm starPolyGenSeries :=
  hasSum_powerSeries_of_coeff_sum
    (fun _ _ hdj ↦ coeff_starPolyGenTerm_of_lt (Nat.lt_succ_of_le hdj))
    (fun _ _ hm ↦ coeff_starPolyGenSeries_eq_coeff_sum hm)

/-- Infinite-series identity $\sum_{j=0}^{\infty} (-1)^{j+1} \Phi(q, x, j+1)
\left(\frac{qt}{1-xqt}\right)^{j+1} = \sum_{k=0}^{\infty} \widetilde{\chi}_{S_{k+1}}^{\mathbf{1}}
(q, x)\, t^{k+1}$ (`ex:stars`). -/
theorem tsum_starPolyGenTerm : (∑' j : ℕ, starPolyGenTerm j) = starPolyGenSeries :=
  hasSum_starPolyGenTerm.tsum_eq

end StarExample

section LeadingCoefficients

/-- Composition expansion of the leading coefficient $c_{P_k}^{\mathbf{1}}(q)$ for $k \ge 1$
(Section 4). -/
theorem qChromaticLeadCoeff_pathGraph_one_eq_sum_composition {k : ℕ} (hk : 0 < k) :
    qChromaticLeadCoeff (SimpleGraph.pathGraph k) (fun _ ↦ 1) =
      (ratFuncQ - ratFuncQ ^ 2) ^ k *
        ∑ μ : Composition k, (μ.blocks.map fun m ↦ (1 - ratFuncQ ^ m)⁻¹).prod := by
  rw [qChromaticLeadCoeff_one_eq_sum_subsets_of_isTree _
    (SimpleGraph.isTree_pathGraph.mpr hk.ne')]
  simp only [Fintype.card_fin]
  congr 1
  rw [← Finset.sum_coe_sort]
  exact Fintype.sum_equiv (pathEdgeSetEquivComposition k) _ _
    fun S ↦ prod_componentVertexFinset_pathGraph (fun m ↦ (1 - ratFuncQ ^ m)⁻¹) S

/-- Generating series $\sum_{k \ge 1} c_{P_k}^{\mathbf{1}}(q)\, t^k \in \mathbb{Q}(q)\llbracket t
\rrbracket$ for path leading coefficients (Section 4). -/
noncomputable def pathLeadGenSeries : PowerSeries (RatFunc ℚ) :=
  PowerSeries.mk fun k ↦
    if k = 0 then 0 else qChromaticLeadCoeff (SimpleGraph.pathGraph k) (fun _ ↦ 1)

/-- Definitional unfolding of `pathLeadGenSeries`. -/
theorem pathLeadGenSeries_def :
    pathLeadGenSeries =
      PowerSeries.mk fun k ↦
        if k = 0 then 0 else qChromaticLeadCoeff (SimpleGraph.pathGraph k) (fun _ ↦ 1) := by
  unfold pathLeadGenSeries; rfl

/-- Coefficients of `pathLeadGenSeries`. -/
@[simp, grind =] theorem coeff_pathLeadGenSeries (k : ℕ) :
    PowerSeries.coeff k pathLeadGenSeries =
      if k = 0 then 0 else qChromaticLeadCoeff (SimpleGraph.pathGraph k) (fun _ ↦ 1) := by
  rw [pathLeadGenSeries_def, PowerSeries.coeff_mk]

/-- Single-block generating series $\sum_{m \ge 1} \frac{((q - q^2) t)^m}{1 - q^m}$ for path
leading coefficients (Section 4). -/
noncomputable def pathLeadBlockSeries : PowerSeries (RatFunc ℚ) :=
  PowerSeries.mk fun m ↦
    if m = 0 then 0 else (1 - ratFuncQ ^ m)⁻¹ * (ratFuncQ - ratFuncQ ^ 2) ^ m

/-- Definitional unfolding of `pathLeadBlockSeries`. -/
theorem pathLeadBlockSeries_def :
    pathLeadBlockSeries =
      PowerSeries.mk fun m ↦
        if m = 0 then 0 else (1 - ratFuncQ ^ m)⁻¹ * (ratFuncQ - ratFuncQ ^ 2) ^ m := by
  unfold pathLeadBlockSeries; rfl

/-- Coefficients of `pathLeadBlockSeries`. -/
@[simp, grind =] theorem coeff_pathLeadBlockSeries (m : ℕ) :
    PowerSeries.coeff m pathLeadBlockSeries =
      if m = 0 then 0 else (1 - ratFuncQ ^ m)⁻¹ * (ratFuncQ - ratFuncQ ^ 2) ^ m := by
  rw [pathLeadBlockSeries_def, PowerSeries.coeff_mk]

/-- Composition expansion of the path leading-coefficient generating function (Section 4). -/
theorem pathLeadGenSeries_eq_sum_composition :
    pathLeadGenSeries =
      PowerSeries.mk fun k ↦
        if k = 0 then 0
        else ∑ μ : Composition k,
          (μ.blocks.map fun m ↦ (1 - ratFuncQ ^ m)⁻¹ * (ratFuncQ - ratFuncQ ^ 2) ^ m).prod := by
  ext k
  rw [coeff_pathLeadGenSeries, PowerSeries.coeff_mk]
  split_ifs with hk
  · rfl
  · rw [qChromaticLeadCoeff_pathGraph_one_eq_sum_composition (Nat.pos_of_ne_zero hk), mul_comm]
    have hterm : ∀ μ : Composition k,
        (μ.blocks.map fun m ↦ (1 - ratFuncQ ^ m)⁻¹ * (ratFuncQ - ratFuncQ ^ 2) ^ m).prod =
          (μ.blocks.map fun m ↦ (1 - ratFuncQ ^ m)⁻¹).prod * (ratFuncQ - ratFuncQ ^ 2) ^ k := by
      intro μ
      have h := list_prod_map_mul_pow (fun m ↦ (1 - ratFuncQ ^ m)⁻¹) (ratFuncQ - ratFuncQ ^ 2)
        μ.blocks
      rwa [μ.blocks_sum] at h
    simp_rw [hterm, ← Finset.sum_mul]

/-- Functional equation $(1 - \mathrm{pathLeadBlockSeries})(1 + \mathrm{pathLeadGenSeries}) = 1$
(Section 4). -/
theorem one_sub_pathLeadBlockSeries_mul_one_add_pathLeadGenSeries :
    (1 - pathLeadBlockSeries) * (1 + pathLeadGenSeries) = 1 := by
  rw [pathLeadBlockSeries_def, pathLeadGenSeries_eq_sum_composition]
  exact one_sub_mk_mul_one_add_compSeries
    (fun m ↦ (1 - ratFuncQ ^ m)⁻¹ * (ratFuncQ - ratFuncQ ^ 2) ^ m)

/-- Closed-form inverse formula for `pathLeadGenSeries` (Section 4). -/
theorem pathLeadGenSeries_eq_inv_sub_one :
    pathLeadGenSeries = PowerSeries.invOfUnit (1 - pathLeadBlockSeries) 1 - 1 := by
  rw [pathLeadBlockSeries_def, pathLeadGenSeries_eq_sum_composition]
  exact compSeries_eq_invOfUnit_sub_one
    (fun m ↦ (1 - ratFuncQ ^ m)⁻¹ * (ratFuncQ - ratFuncQ ^ 2) ^ m)

/-- Exact binomial formula for the star leading coefficient $c_{S_{k+1}}^{\mathbf{1}}(q)$
(Section 4). -/
theorem qChromaticLeadCoeff_starGraph_one (k : ℕ) :
    qChromaticLeadCoeff (SimpleGraph.starGraph (0 : Fin (k + 1))) (fun _ ↦ 1) =
      ratFuncQ ^ (k + 1) *
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : RatFunc ℚ) * (1 - ratFuncQ) ^ (j + 1) / (1 - ratFuncQ ^ (j + 1)) := by
  rw [qChromaticLeadCoeff_one_eq_sum_subsets_of_isTree _ (SimpleGraph.isTree_starGraph _),
    Fintype.card_fin]
  have hterm :
      ∑ S ∈ (SimpleGraph.starGraph (0 : Fin (k + 1))).edgeFinset.powerset,
          ∏ C : (edgeSubgraph (SimpleGraph.starGraph (0 : Fin (k + 1))) S).ConnectedComponent,
            (1 - ratFuncQ ^ (componentVertexFinset (SimpleGraph.starGraph (0 : Fin (k + 1))) S
              C).card)⁻¹ =
        ∑ S ∈ (SimpleGraph.starGraph (0 : Fin (k + 1))).edgeFinset.powerset,
          (1 - ratFuncQ ^ (S.card + 1))⁻¹ * (1 - ratFuncQ ^ 1)⁻¹ ^ (k - S.card) := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    exact prod_componentVertexFinset_starGraph (fun m ↦ (1 - ratFuncQ ^ m)⁻¹) hS
  rw [hterm, sum_powerset_card_eq _ (fun n ↦ (1 - ratFuncQ ^ (n + 1))⁻¹ *
      (1 - ratFuncQ ^ 1)⁻¹ ^ (k - n)), card_edgeFinset_starGraph, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hjmem ↦ ?_
  have hj : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjmem)
  have hq1 : (1 - ratFuncQ : RatFunc ℚ) ≠ 0 := by
    simpa using one_sub_ratFuncQ_pow_ne_zero (k := 1) Nat.one_pos
  have hcancel : (1 - ratFuncQ) ^ (k - j) * (1 - ratFuncQ)⁻¹ ^ (k - j) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hq1, one_pow]
  have h1q : (1 - ratFuncQ) ^ (k + 1) = (1 - ratFuncQ) ^ (j + 1) * (1 - ratFuncQ) ^ (k - j) := by
    rw [← pow_add, show j + 1 + (k - j) = k + 1 by omega]
  rw [nsmul_eq_mul, show ratFuncQ - ratFuncQ ^ 2 = ratFuncQ * (1 - ratFuncQ) by ring, mul_pow,
    h1q, pow_one, div_eq_mul_inv]
  rw [show ratFuncQ ^ (k + 1) * ((1 - ratFuncQ) ^ (j + 1) * (1 - ratFuncQ) ^ (k - j)) *
      ((k.choose j : RatFunc ℚ) * ((1 - ratFuncQ ^ (j + 1))⁻¹ * (1 - ratFuncQ)⁻¹ ^ (k - j))) =
      ratFuncQ ^ (k + 1) *
        ((k.choose j : RatFunc ℚ) * (1 - ratFuncQ) ^ (j + 1) * (1 - ratFuncQ ^ (j + 1))⁻¹) *
        ((1 - ratFuncQ) ^ (k - j) * (1 - ratFuncQ)⁻¹ ^ (k - j)) by ring, hcancel, mul_one]

/-- Generating series $\sum_{k \ge 0} c_{S_{k+1}}^{\mathbf{1}}(q)\, t^{k+1} \in
\mathbb{Q}(q)\llbracket t \rrbracket$ for star leading coefficients (Section 4). -/
noncomputable def starLeadGenSeries : PowerSeries (RatFunc ℚ) :=
  PowerSeries.mk fun m ↦
    match m with
    | 0 => 0
    | k + 1 => qChromaticLeadCoeff (SimpleGraph.starGraph (0 : Fin (k + 1))) (fun _ ↦ 1)

/-- Definitional unfolding of `starLeadGenSeries`. -/
theorem starLeadGenSeries_def :
    starLeadGenSeries =
      PowerSeries.mk fun m ↦
        match m with
        | 0 => 0
        | k + 1 => qChromaticLeadCoeff (SimpleGraph.starGraph (0 : Fin (k + 1))) (fun _ ↦ 1) := by
  unfold starLeadGenSeries; rfl

/-- Constant coefficient of `starLeadGenSeries`. -/
@[simp, grind =] theorem coeff_starLeadGenSeries_zero :
    PowerSeries.coeff 0 starLeadGenSeries = 0 := by
  rw [starLeadGenSeries_def, PowerSeries.coeff_mk]

/-- Positive-degree coefficients of `starLeadGenSeries`. -/
@[simp, grind =] theorem coeff_starLeadGenSeries_succ (k : ℕ) :
    PowerSeries.coeff (k + 1) starLeadGenSeries =
      qChromaticLeadCoeff (SimpleGraph.starGraph (0 : Fin (k + 1))) (fun _ ↦ 1) := by
  rw [starLeadGenSeries_def, PowerSeries.coeff_mk]

/-- The $j$-th Lambert-series summand $\frac{1}{1 - q^{j+1}}
\left(\frac{q t (1 - q)}{1 - q t}\right)^{j+1}$ for star leading coefficients (Section 4). -/
noncomputable def starLeadGenTerm (j : ℕ) : PowerSeries (RatFunc ℚ) :=
  PowerSeries.C (1 - ratFuncQ ^ (j + 1))⁻¹ *
    (PowerSeries.C (ratFuncQ * (1 - ratFuncQ)) * PowerSeries.X *
      PowerSeries.invOfUnit (1 - PowerSeries.C ratFuncQ * PowerSeries.X) 1) ^ (j + 1)

/-- Definitional unfolding of `starLeadGenTerm`. -/
theorem starLeadGenTerm_def (j : ℕ) :
    starLeadGenTerm j =
      PowerSeries.C (1 - ratFuncQ ^ (j + 1))⁻¹ *
        (PowerSeries.C (ratFuncQ * (1 - ratFuncQ)) * PowerSeries.X *
          PowerSeries.invOfUnit (1 - PowerSeries.C ratFuncQ * PowerSeries.X) 1) ^ (j + 1) := by
  unfold starLeadGenTerm; rfl

private lemma starLeadGenTerm_eq (j : ℕ) :
    starLeadGenTerm j =
      PowerSeries.X ^ (j + 1) *
        (PowerSeries.C ((1 - ratFuncQ ^ (j + 1))⁻¹ * (ratFuncQ * (1 - ratFuncQ)) ^ (j + 1)) *
          PowerSeries.mk fun m ↦ (Nat.choose (m + j) j : RatFunc ℚ) * ratFuncQ ^ m) := by
  rw [starLeadGenTerm_def, mul_pow, mul_pow, invOfUnit_one_sub_C_mul_X_pow, ← map_pow]
  simp only [map_mul]
  ring

/-- Coefficients of `starLeadGenTerm j` vanish below degree $j + 1$ (Section 4). -/
theorem coeff_starLeadGenTerm_of_lt {j m : ℕ} (hm : m < j + 1) :
    PowerSeries.coeff m (starLeadGenTerm j) = 0 := by
  rw [starLeadGenTerm_eq, PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le_of_gt hm)]

/-- Coefficient of $t^{k+1}$ in `starLeadGenTerm j` for $j \le k$ (Section 4). -/
theorem coeff_starLeadGenTerm_succ_of_le {j k : ℕ} (hj : j ≤ k) :
    PowerSeries.coeff (k + 1) (starLeadGenTerm j) =
      ratFuncQ ^ (k + 1) *
        ((k.choose j : RatFunc ℚ) * (1 - ratFuncQ) ^ (j + 1) / (1 - ratFuncQ ^ (j + 1))) := by
  rw [starLeadGenTerm_eq, PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega)]
  rw [show k + 1 - (j + 1) = k - j by omega, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  rw [show k - j + j = k by omega, mul_pow, div_eq_mul_inv,
    show k + 1 = (j + 1) + (k - j) by omega, pow_add]
  ring

/-- Coefficient formula for `starLeadGenTerm j` at every degree $m \in \mathbb{N}$ (Section 4). -/
theorem coeff_starLeadGenTerm (j m : ℕ) :
    PowerSeries.coeff m (starLeadGenTerm j) =
      if j < m then
        ratFuncQ ^ m *
          (((m - 1).choose j : RatFunc ℚ) * (1 - ratFuncQ) ^ (j + 1) / (1 - ratFuncQ ^ (j + 1)))
      else 0 := by
  rcases m with _ | k
  · simp [coeff_starLeadGenTerm_of_lt (Nat.succ_pos j)]
  · split_ifs with hjk
    · simpa using coeff_starLeadGenTerm_succ_of_le (Nat.lt_succ_iff.mp hjk)
    · exact coeff_starLeadGenTerm_of_lt (by omega)

/-- For every $m \le N$, the coefficient of $t^m$ in `starLeadGenSeries` equals that of the
partial sum $\sum_{j < N} \mathrm{starLeadGenTerm}(j)$ (Section 4). -/
theorem coeff_starLeadGenSeries_eq_coeff_sum {m N : ℕ} (hm : m ≤ N) :
    PowerSeries.coeff m starLeadGenSeries =
      PowerSeries.coeff m (∑ j ∈ Finset.range N, starLeadGenTerm j) := by
  rw [map_sum]
  rcases m with _ | k
  · rw [coeff_starLeadGenSeries_zero, Finset.sum_eq_zero]
    intro j _
    exact coeff_starLeadGenTerm_of_lt (Nat.succ_pos j)
  · rw [coeff_starLeadGenSeries_succ, qChromaticLeadCoeff_starGraph_one, Finset.mul_sum]
    symm
    rw [← Finset.sum_subset (Finset.range_mono hm)]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      exact coeff_starLeadGenTerm_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    · intro j _ hjnot
      rw [Finset.mem_range, not_lt] at hjnot
      exact coeff_starLeadGenTerm_of_lt (Nat.lt_succ_of_le hjnot)

/-- Scoped discrete topology on $\mathbb{Q}(q)$ for coefficientwise power-series convergence. -/
scoped instance instTopologicalSpaceRatFunc : TopologicalSpace (RatFunc ℚ) := ⊥

/-- Scoped discrete topology instance on $\mathbb{Q}(q)$. -/
scoped instance instDiscreteTopologyRatFunc : DiscreteTopology (RatFunc ℚ) :=
  discreteTopology_bot _

/-- The generating series `starLeadGenSeries` is the unconditional sum of the Lambert-series
terms `starLeadGenTerm` in the coefficientwise power-series topology (Section 4). -/
theorem hasSum_starLeadGenTerm : HasSum starLeadGenTerm starLeadGenSeries :=
  hasSum_powerSeries_of_coeff_sum
    (fun _ _ hdj ↦ coeff_starLeadGenTerm_of_lt (Nat.lt_succ_of_le hdj))
    (fun _ _ hm ↦ coeff_starLeadGenSeries_eq_coeff_sum hm)

/-- Lambert-series identity $\sum_{j=0}^{\infty} \frac{1}{1 - q^{j+1}}
\left(\frac{qt(1-q)}{1-qt}\right)^{j+1} = \sum_{k=0}^{\infty} c_{S_{k+1}}^{\mathbf{1}}(q)\,
t^{k+1}$ (Section 4). -/
theorem tsum_starLeadGenTerm : (∑' j : ℕ, starLeadGenTerm j) = starLeadGenSeries :=
  hasSum_starLeadGenTerm.tsum_eq

/-- The 1-indexed $j$-th Lambert-series summand $\frac{1}{1 - q^j}
\left(\frac{q t (1 - q)}{1 - q t}\right)^j$ (vanishing at $j = 0$) for star leading coefficients
(Section 4). -/
noncomputable def starLeadGenTermOneBased (j : ℕ) : PowerSeries (RatFunc ℚ) :=
  if j = 0 then 0
  else
    PowerSeries.C (1 - ratFuncQ ^ j)⁻¹ *
      (PowerSeries.C (ratFuncQ * (1 - ratFuncQ)) * PowerSeries.X *
        PowerSeries.invOfUnit (1 - PowerSeries.C ratFuncQ * PowerSeries.X) 1) ^ j

/-- Definitional unfolding of `starLeadGenTermOneBased`. -/
theorem starLeadGenTermOneBased_def (j : ℕ) :
    starLeadGenTermOneBased j =
      if j = 0 then 0
      else
        PowerSeries.C (1 - ratFuncQ ^ j)⁻¹ *
          (PowerSeries.C (ratFuncQ * (1 - ratFuncQ)) * PowerSeries.X *
            PowerSeries.invOfUnit (1 - PowerSeries.C ratFuncQ * PowerSeries.X) 1) ^ j := by
  unfold starLeadGenTermOneBased; rfl

/-- Vanishing of `starLeadGenTermOneBased` at $j = 0$. -/
@[simp, grind =] theorem starLeadGenTermOneBased_zero :
    starLeadGenTermOneBased 0 = 0 := by
  rw [starLeadGenTermOneBased_def]
  simp

/-- Shift relation between `starLeadGenTermOneBased` and `starLeadGenTerm`. -/
@[simp, grind =] theorem starLeadGenTermOneBased_succ (j : ℕ) :
    starLeadGenTermOneBased (j + 1) = starLeadGenTerm j := by
  rw [starLeadGenTermOneBased_def, ite_eq_right (Nat.succ_ne_zero j), starLeadGenTerm_def]

/-- Unconditional sum of the 1-indexed Lambert terms `starLeadGenTermOneBased` (Section 4). -/
theorem hasSum_starLeadGenTermOneBased :
    HasSum starLeadGenTermOneBased starLeadGenSeries := by
  refine (Nat.succ_injective.hasSum_iff ?_).mp ?_
  · intro x hx
    cases x with
    | zero => exact starLeadGenTermOneBased_zero
    | succ k => exact False.elim (hx ⟨k, rfl⟩)
  · simpa only [Function.comp_def, starLeadGenTermOneBased_succ] using hasSum_starLeadGenTerm

/-- 1-indexed Lambert-series identity $\sum_{j \ge 1} \frac{1}{1 - q^j}
\left(\frac{qt(1-q)}{1-qt}\right)^j = \sum_{k=0}^{\infty} c_{S_{k+1}}^{\mathbf{1}}(q)\,
t^{k+1}$ (Section 4). -/
theorem tsum_starLeadGenTermOneBased :
    (∑' j : ℕ, starLeadGenTermOneBased j) = starLeadGenSeries :=
  hasSum_starLeadGenTermOneBased.tsum_eq

/-- Unconditional sum over $\{j \in \mathbb{N} \mid 1 \le j\}$ of
`starLeadGenTermOneBased` (Section 4). -/
theorem hasSum_subtype_starLeadGenTermOneBased :
    HasSum (fun j : {j : ℕ // 1 ≤ j} ↦ starLeadGenTermOneBased j.1) starLeadGenSeries := by
  refine (Subtype.val_injective.hasSum_iff ?_).mpr hasSum_starLeadGenTermOneBased
  intro x hx
  have hx0 : x = 0 := by
    by_contra hne
    exact hx ⟨⟨x, Nat.one_le_iff_ne_zero.mpr hne⟩, rfl⟩
  rw [hx0, starLeadGenTermOneBased_zero]

/-- Subtype 1-indexed Lambert-series identity $\sum_{j \ge 1} \frac{1}{1 - q^j}
\left(\frac{qt(1-q)}{1-qt}\right)^j = \sum_{k=0}^{\infty} c_{S_{k+1}}^{\mathbf{1}}(q)\,
t^{k+1}$ (Section 4). -/
theorem tsum_subtype_starLeadGenTermOneBased :
    (∑' j : {j : ℕ // 1 ≤ j}, starLeadGenTermOneBased j.1) = starLeadGenSeries :=
  hasSum_subtype_starLeadGenTermOneBased.tsum_eq

end LeadingCoefficients

end Papers.arxiv_2403_19573
