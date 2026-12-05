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

public import Papers.arxiv_2412_14364.Preliminaries
public import Papers.arxiv_2412_14364.RegularityTriple

import Mathlib.Data.Fintype.Pi

/-!
# Far-From-Bipartite Graphs in Large Dimension

This module formalizes Subsections 4.2.1 and 4.2.2 of Michael Krivelevich, Alan Lew, and Peleg
Michaeli, *Minimum degree conditions for graph rigidity* (`arXiv:2412.14364`), establishing
$d$-rigidity in the large-dimension regime $d = O(n / \log n)$ for graphs that are $\beta$-far from
being bipartite, under standard Lean axioms:

1. **Super-regular triples and strong $d$-rigid partitions**: uniform random $d$-colorings via
   `coloringOfAssign`, the neighborhood color-hitting probability bound
   `claim_neighbor_in_color_inter_part`, the colored-neighborhood edge-hitting probability bound
   `claim_edge_between_colored_neighborhoods`, and existence of strong $d$-rigid partitions in
   pairwise $(\delta, 2\delta)$-super-regular triples
   `admitsStrongRigidPartition_of_superRegular_triple`.
2. **Combinatorial extension lemma**: `exists_degreeIn_ge_of_minDegree_ge` producing a vertex
   outside any subset $A$ ($2d \le |A| < n$) with at least $d$ neighbors in $A$ whenever
   $\delta(G) \ge (n + 2d)/2 - 1$.
3. **Far-from-bipartite $d$-rigidity**: `isRigidGraph_of_isBetaFarBipartite` combining
   `exists_superRegular_triple_of_isBetaFarBipartite`,
   `admitsStrongRigidPartition_of_superRegular_triple`,
   `isRigidGraph_of_admitsStrongRigidPartition`, `exists_degreeIn_ge_of_minDegree_ge`, and
   iterated $0$-extensions via `isRigidGraph_induce_insert_of_degreeIn_ge`.

## Main declarations

* `Papers.«arxiv-2412.14364».claim_neighbor_in_color_inter_part`,
  `Papers.«arxiv-2412.14364».claim_edge_between_colored_neighborhoods`,
  `Papers.«arxiv-2412.14364».admitsStrongRigidPartition_of_superRegular_triple`.
* `Papers.«arxiv-2412.14364».exists_degreeIn_ge_of_minDegree_ge`,
  `Papers.«arxiv-2412.14364».isRigidGraph_of_isBetaFarBipartite`.

## Source correspondence

Corresponds to `dirac.tex`:
* Subsection 4.2.1 (`dirac.tex`, lines 1472--1661):
  * `claim_neighbor_in_color_inter_part` (`\label{claim:n1}`),
  * `claim_edge_between_colored_neighborhoods` (`\label{claim:n2}`),
  * `admitsStrongRigidPartition_of_superRegular_triple` (`\label{prop:triangle}`).
* Subsection 4.2.2 (`dirac.tex`, lines 860--867 and 1663--1718):
  * `exists_degreeIn_ge_of_minDegree_ge` (`\label{lem:comb}`),
  * `isRigidGraph_of_isBetaFarBipartite` (`\label{prop:approx:far}`).
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2412_14364

/-! ### 1. Super-Regular Triples and Uniform Random $d$-Colorings -/

section SuperRegularTriples

private lemma card_filter_forall_ne_color {W : Type*} [Fintype W] [DecidableEq W]
    {d : ℕ} (hd : 1 ≤ d) (S : Finset W) (k : Fin d) :
    (((Finset.univ : Finset (W → Fin d)).filter fun ω ↦ ∀ u ∈ S, ω u ≠ k).card : ℝ) =
      (1 - 1 / (d : ℝ)) ^ S.card * (Fintype.card (W → Fin d) : ℝ) := by
  let allowed : W → Finset (Fin d) := fun u ↦ if u ∈ S then Finset.univ.erase k else Finset.univ
  have heq : ((Finset.univ : Finset (W → Fin d)).filter fun ω ↦ ∀ u ∈ S, ω u ≠ k) =
      Fintype.piFinset allowed := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, allowed]
    refine ⟨fun h u ↦ ?_, fun h u hu ↦ ?_⟩
    · by_cases hu : u ∈ S
      · simp [hu, Finset.mem_erase, h u hu]
      · simp [hu]
    · have hu' := h u
      simp only [hu, ↓reduceIte, Finset.mem_erase, Finset.mem_univ, and_true] at hu'
      exact hu'
  have hprod : (Fintype.piFinset allowed).card =
      d ^ (Finset.univ \ S).card * (d - 1) ^ S.card := by
    rw [Fintype.card_piFinset, ← Finset.prod_sdiff (Finset.subset_univ S)]
    have hp1 : ∏ u ∈ Finset.univ \ S, (allowed u).card = d ^ (Finset.univ \ S).card := by
      calc ∏ u ∈ Finset.univ \ S, (allowed u).card
          = ∏ _u ∈ Finset.univ \ S, d := by
            refine Finset.prod_congr rfl fun u hu ↦ ?_
            simp [allowed, (Finset.mem_sdiff.mp hu).2]
        _ = d ^ (Finset.univ \ S).card := Finset.prod_const d
    have hp2 : ∏ u ∈ S, (allowed u).card = (d - 1) ^ S.card := by
      calc ∏ u ∈ S, (allowed u).card
          = ∏ _u ∈ S, (d - 1) := by
            refine Finset.prod_congr rfl fun u hu ↦ ?_
            simp [allowed, hu, Finset.card_erase_of_mem]
        _ = (d - 1) ^ S.card := Finset.prod_const (d - 1)
    rw [hp1, hp2]
  have hcard_add : (Finset.univ \ S).card + S.card = Fintype.card W := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S), Finset.card_univ]
  have hfun_card : (Fintype.card (W → Fin d) : ℝ) =
      (d : ℝ) ^ (Finset.univ \ S).card * (d : ℝ) ^ S.card := by
    rw [← pow_add]
    norm_cast
    rw [hcard_add, Fintype.card_fun, Fintype.card_fin]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsub_eq : ((d - 1 : ℕ) : ℝ) = (1 - 1 / (d : ℝ)) * (d : ℝ) := by
    rw [Nat.cast_sub hd, Nat.cast_one]
    field_simp [hd_pos.ne']
  rw [heq, hprod]
  push_cast
  rw [hsub_eq, mul_pow, hfun_card]
  ring

private lemma one_sub_inv_pow_le_rpow {m c : ℝ} {n d K : ℕ}
    (hm : 0 < m) (hc : 0 < c) (hn : 2 ≤ n) (hd : 1 ≤ d)
    (hd_le : (d : ℝ) ≤ c * (n : ℝ) / Real.log (n : ℝ))
    (hK : m * (n : ℝ) ≤ (K : ℝ)) :
    (1 - 1 / (d : ℝ)) ^ K ≤ (n : ℝ) ^ (-m / c) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hbase_nn : 0 ≤ 1 - 1 / (d : ℝ) := by
    have hinv_le : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ hd_ge1 hd_pos.le
    linarith
  have hbase_exp : 1 - 1 / (d : ℝ) ≤ Real.exp (-1 / (d : ℝ)) := by
    have h := Real.add_one_le_exp (-(1 / (d : ℝ)))
    have heq : -(1 / (d : ℝ)) = -1 / (d : ℝ) := by ring
    rw [← heq]
    linarith
  have hpow_exp : (1 - 1 / (d : ℝ)) ^ K ≤ Real.exp (-(K : ℝ) / (d : ℝ)) := by
    calc (1 - 1 / (d : ℝ)) ^ K
        ≤ (Real.exp (-1 / (d : ℝ))) ^ K := pow_le_pow_left₀ hbase_nn hbase_exp K
      _ = Real.exp ((K : ℝ) * (-1 / (d : ℝ))) := (Real.exp_nat_mul (-1 / (d : ℝ)) K).symm
      _ = Real.exp (-(K : ℝ) / (d : ℝ)) := by ring_nf
  have hd_mul : (d : ℝ) * Real.log (n : ℝ) ≤ c * (n : ℝ) :=
    (le_div_iff₀ hlogn).mp hd_le
  have hexp_le : -(K : ℝ) / (d : ℝ) ≤ Real.log (n : ℝ) * (-m / c) := by
    have h1 : m * ((d : ℝ) * Real.log (n : ℝ)) ≤ m * (c * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hd_mul hm.le
    have h2 : m * (c * (n : ℝ)) ≤ c * (K : ℝ) := by nlinarith
    have h3 : (m * Real.log (n : ℝ)) * (d : ℝ) ≤ (K : ℝ) * c := by linarith
    have hcd_pos : 0 < c * (d : ℝ) := mul_pos hc hd_pos
    have h4 : (m * Real.log (n : ℝ)) / c ≤ (K : ℝ) / (d : ℝ) := by
      rw [div_le_div_iff₀ hc hd_pos]
      linarith
    have h5 : Real.log (n : ℝ) * (-m / c) = -((m * Real.log (n : ℝ)) / c) := by ring
    have h6 : -(K : ℝ) / (d : ℝ) = -((K : ℝ) / (d : ℝ)) := by ring
    linarith
  calc (1 - 1 / (d : ℝ)) ^ K
      ≤ Real.exp (-(K : ℝ) / (d : ℝ)) := hpow_exp
    _ ≤ Real.exp (Real.log (n : ℝ) * (-m / c)) := Real.exp_le_exp.mpr hexp_le
    _ = (n : ℝ) ^ (-m / c) := (Real.rpow_def_of_pos hn_pos (-m / c)).symm

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hlt : (-1 / 2 : ℝ) + 1 < Real.exp (-1 / 2 : ℝ) :=
    Real.add_one_lt_exp (x := -1 / 2) (by norm_num)
  have h12 : (1 / 2 : ℝ) < (Real.exp (1 / 2 : ℝ))⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg] at hlt
    linarith
  have hexp_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hexp_lt : Real.exp (1 / 2 : ℝ) < 2 := by
    have hmul := mul_lt_mul_of_pos_right h12 hexp_pos
    rw [inv_mul_cancel₀ hexp_pos.ne'] at hmul
    linarith
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp_lt

private lemma prob_filter_ge_of_superset_card_le {Ω : Type*} [Fintype Ω]
    {P : Ω → Prop} {inst : DecidablePred P} {B : Finset Ω} {b : ℝ}
    (hΩ : 0 < Fintype.card Ω)
    (hsub : ∀ ω : Ω, ¬ P ω → ω ∈ B)
    (hB : (B.card : ℝ) ≤ b * (Fintype.card Ω : ℝ)) :
    1 - b ≤ ((@Finset.filter Ω P inst Finset.univ).card : ℝ) / (Fintype.card Ω : ℝ) := by
  let _ : DecidablePred P := inst
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr hΩ
  have hadd : (((Finset.univ : Finset Ω).filter P).card : ℝ) +
      (((Finset.univ : Finset Ω).filter fun ω ↦ ¬ P ω).card : ℝ) =
      (Fintype.card Ω : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not P
  have hbad_le : (((Finset.univ : Finset Ω).filter fun ω ↦ ¬ P ω).card : ℝ) ≤ (B.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (fun ω hω ↦ hsub ω (Finset.mem_filter.mp hω).2)
  rw [le_div_iff₀ hΩ_pos]
  linarith

private lemma exists_both_of_prob_sum_gt_one {Ω : Type*} [Fintype Ω]
    {P₁ P₂ : Ω → Prop} {inst₁ : DecidablePred P₁} {inst₂ : DecidablePred P₂}
    {p₁ p₂ : ℝ} (hΩ : 0 < Fintype.card Ω)
    (hp1 : p₁ ≤ ((@Finset.filter Ω P₁ inst₁ Finset.univ).card : ℝ) / (Fintype.card Ω : ℝ))
    (hp2 : p₂ ≤ ((@Finset.filter Ω P₂ inst₂ Finset.univ).card : ℝ) / (Fintype.card Ω : ℝ))
    (hsum : 1 < p₁ + p₂) : ∃ ω : Ω, P₁ ω ∧ P₂ ω := by
  classical
  let G₁ := @Finset.filter Ω P₁ inst₁ Finset.univ
  let G₂ := @Finset.filter Ω P₂ inst₂ Finset.univ
  by_contra hno
  push Not at hno
  have hdisj : Disjoint G₁ G₂ := Finset.disjoint_left.mpr fun ω h1 h2 ↦
    hno ω (@Finset.mem_filter Ω P₁ inst₁ Finset.univ ω |>.mp h1).2
      (@Finset.mem_filter Ω P₂ inst₂ Finset.univ ω |>.mp h2).2
  have hunion : G₁.card + G₂.card ≤ Fintype.card Ω := by
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ _)
  have hreal : (G₁.card : ℝ) + (G₂.card : ℝ) ≤ (Fintype.card Ω : ℝ) := by
    exact_mod_cast hunion
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr hΩ
  have hdiv : (G₁.card : ℝ) / (Fintype.card Ω : ℝ) +
      (G₂.card : ℝ) / (Fintype.card Ω : ℝ) ≤ 1 := by
    rw [← add_div, div_le_one hΩ_pos]
    exact hreal
  linarith

private lemma superRegular_of_ne {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {δ : ℝ} {A : Fin 3 → Finset V}
    (hsuper : ∀ i j : Fin 3, i < j → IsEpsDeltaSuperRegular G δ (2 * δ) (A i) (A j))
    {i j : Fin 3} (hij : i ≠ j) :
    IsEpsDeltaSuperRegular G δ (2 * δ) (A i) (A j) := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hsuper i j hlt
  · exact (hsuper j i hgt).symm

private lemma delta_le_half_of_superRegular {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {δ : ℝ} {n : ℕ} (hn : 2 ≤ n) {A : Fin 3 → Finset V}
    (hcard : ∀ i : Fin 3, (A i).card = n)
    (hsuper : ∀ i j : Fin 3, i < j → IsEpsDeltaSuperRegular G δ (2 * δ) (A i) (A j)) :
    δ ≤ 1 / 2 := by
  have hA0_ne : (A 0).Nonempty := Finset.card_pos.mp (by rw [hcard 0]; omega)
  obtain ⟨x, hx⟩ := hA0_ne
  have hdeg := (hsuper 0 1 (by decide)).2.1 x hx
  have hle : (G.degreeIn (A 1) x : ℝ) ≤ ((A 1).card : ℝ) :=
    Nat.cast_le.mpr (G.degreeIn_le_card (A 1) x)
  rw [hcard 1] at hdeg hle
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  nlinarith

/-- Bijection splitting $d$-colorings of $V$ into colorings of $U$ and $V \setminus U$. -/
private def splitColoringEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset V) (d : ℕ) :
    (V → Fin d) ≃ (↥U → Fin d) × (↥(Finset.univ \ U : Finset V) → Fin d) where
  toFun ω := (fun u ↦ ω u.1, fun v ↦ ω v.1)
  invFun p v :=
    if hv : v ∈ U then p.1 ⟨v, hv⟩
    else p.2 ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩
  left_inv ω := funext fun v ↦ by by_cases hv : v ∈ U <;> simp [hv]
  right_inv := fun ⟨f, g⟩ ↦ Prod.ext
    (funext fun u ↦ by simp [u.2])
    (funext fun v ↦ by simp [(Finset.mem_sdiff.mp v.2).2])

/-- For a triple of pairwise $(\delta, 2\delta)$-super-regular vertex sets $A_0, A_1, A_2$ each of
size $n \ge 2$ and $1 \le d \le c n / \log n$, a uniformly chosen $d$-coloring
$\omega \colon V \to \mathrm{Fin}\,d$ ensures with probability at least
$1 - 6 n^{2 - 2\delta / c}$ that for every $i \in \mathrm{Fin}\,3$, $v \in A_i$, $j \ne i$, and
$k \in \mathrm{Fin}\,d$, the vertex $v$ has a neighbor in $V_k \cap A_j$. -/
theorem claim_neighbor_in_color_inter_part {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c)
    {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    (hd_le : (d : ℝ) ≤ c * (n : ℝ) / Real.log (n : ℝ))
    {A : Fin 3 → Finset V} (hcard : ∀ i : Fin 3, (A i).card = n)
    (hsuper : ∀ i j : Fin 3, i < j → IsEpsDeltaSuperRegular G δ (2 * δ) (A i) (A j)) :
    1 - 6 * (n : ℝ) ^ (2 - 2 * δ / c) ≤
      (((Finset.univ : Finset (V → Fin d)).filter fun ω ↦
        ∀ i : Fin 3, ∀ v ∈ A i, ∀ j : Fin 3, j ≠ i → ∀ k : Fin d,
          ∃ u ∈ coloringOfAssign ω k ∩ A j, G.Adj v u).card : ℝ) /
        (Fintype.card (V → Fin d) : ℝ) := by
  have hδ_half : δ ≤ 1 / 2 := delta_le_half_of_superRegular hn hcard hsuper
  by_cases hc_log : Real.log 2 < c
  · have hc_half : 1 / 2 < c := half_lt_log_two.trans hc_log
    have hexp_pos : 0 ≤ 2 - 2 * δ / c := by
      have hdiv : 2 * δ / c ≤ 2 := (div_le_iff₀ hc).mpr (by linarith)
      linarith
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hrpow_ge1 : 1 ≤ (n : ℝ) ^ (2 - 2 * δ / c) := Real.one_le_rpow hn_ge1 hexp_pos
    have hlhs_neg : 1 - 6 * (n : ℝ) ^ (2 - 2 * δ / c) ≤ 0 := by linarith
    exact hlhs_neg.trans (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · push Not at hc_log
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog_le : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn2
    have hlogn_pos : 0 < Real.log (n : ℝ) := hlog2_pos.trans_le hlog_le
    have hd_le_n : (d : ℝ) ≤ (n : ℝ) := by
      have hcn : c * (n : ℝ) ≤ Real.log (n : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (hc_log.trans hlog_le) hn_pos.le
      exact hd_le.trans ((div_le_iff₀ hlogn_pos).mpr (by linarith))
    have hΩ_nat : 0 < Fintype.card (V → Fin d) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      exact Nat.pow_pos hd
    have hΩ_pos : (0 : ℝ) < (Fintype.card (V → Fin d) : ℝ) := Nat.cast_pos.mpr hΩ_nat
    let badCell (i : Fin 3) (v : V) (j : Fin 3) (k : Fin d) : Finset (V → Fin d) :=
      (Finset.univ : Finset (V → Fin d)).filter fun ω ↦
        ∀ u ∈ G.neighborFinsetIn (A j) v, ω u ≠ k
    let B : Finset (V → Fin d) :=
      Finset.univ.biUnion fun i : Fin 3 ↦
        (A i).biUnion fun v ↦
          (Finset.univ.erase i).biUnion fun j ↦
            Finset.univ.biUnion fun k : Fin d ↦ badCell i v j k
    refine prob_filter_ge_of_superset_card_le (B := B) hΩ_nat (fun ω hnot ↦ ?_) ?_
    · push Not at hnot
      obtain ⟨i, v, hv, j, hji, k, hno⟩ := hnot
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_biUnion.mpr ⟨v, hv,
          Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩,
            Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k,
              Finset.mem_filter.mpr ⟨Finset.mem_univ ω, fun u hu hωu ↦ ?_⟩⟩⟩⟩⟩
      rcases SimpleGraph.mem_neighborFinsetIn.mp hu with ⟨huA, hadj⟩
      exact hno u (Finset.mem_inter.mpr ⟨mem_coloringOfAssign_iff.mpr hωu, huA⟩) hadj
    · have hbad_nat : B.card ≤
          ∑ i : Fin 3, ∑ v ∈ A i, ∑ j ∈ Finset.univ.erase i, ∑ k : Fin d,
            (badCell i v j k).card := by
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ ↦ ?_)
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun v _ ↦ ?_)
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ ↦ ?_)
        exact Finset.card_biUnion_le
      let q : ℝ := (n : ℝ) ^ (-(2 * δ) / c) * (Fintype.card (V → Fin d) : ℝ)
      have hcell_le : ∀ (i : Fin 3), ∀ v ∈ A i, ∀ j ∈ Finset.univ.erase i, ∀ k : Fin d,
          ((badCell i v j k).card : ℝ) ≤ q := by
        intro i v hv j hj k
        have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        have hdeg := (superRegular_of_ne hsuper hij).2.1 v hv
        rw [hcard j, SimpleGraph.degreeIn_def] at hdeg
        rw [card_filter_forall_ne_color hd]
        exact mul_le_mul_of_nonneg_right
          (one_sub_inv_pow_le_rpow (by positivity) hc hn hd hd_le hdeg) hΩ_pos.le
      have hbad_real : (B.card : ℝ) ≤ 6 * (n : ℝ) * (d : ℝ) * q := by
        have h1 : (B.card : ℝ) ≤
            ∑ i : Fin 3, ∑ v ∈ A i, ∑ j ∈ Finset.univ.erase i, ∑ k : Fin d,
              ((badCell i v j k).card : ℝ) := by
          exact_mod_cast hbad_nat
        refine h1.trans ?_
        calc ∑ i : Fin 3, ∑ v ∈ A i, ∑ j ∈ Finset.univ.erase i, ∑ k : Fin d,
                ((badCell i v j k).card : ℝ)
            ≤ ∑ i : Fin 3, ∑ _v ∈ A i, ∑ _j ∈ Finset.univ.erase i, ∑ _k : Fin d, q :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun v hv ↦
                Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun k _ ↦ hcell_le i v hv j hj k
          _ = 6 * (n : ℝ) * (d : ℝ) * q := by
              have herase : ∀ i : Fin 3, (Finset.univ.erase i).card = 2 := by decide
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, herase, hcard,
                nsmul_eq_mul]
              ring
      have hrpow_nn : 0 ≤ (n : ℝ) ^ (-(2 * δ) / c) := Real.rpow_nonneg hn_pos.le _
      have hmul_dn : 6 * (n : ℝ) * (d : ℝ) * q ≤
          6 * (n : ℝ) ^ 2 * (n : ℝ) ^ (-(2 * δ) / c) * (Fintype.card (V → Fin d) : ℝ) := by
        have hnd : 6 * (n : ℝ) * (d : ℝ) ≤ 6 * (n : ℝ) ^ 2 := by nlinarith
        have h1 := mul_le_mul_of_nonneg_right hnd (mul_nonneg hrpow_nn hΩ_pos.le)
        dsimp only [q]
        linarith
      have hexp_eq : (n : ℝ) ^ 2 * (n : ℝ) ^ (-(2 * δ) / c) = (n : ℝ) ^ (2 - 2 * δ / c) := by
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]
        congr 1
        push_cast
        ring
      linarith [show 6 * (n : ℝ) ^ 2 * (n : ℝ) ^ (-(2 * δ) / c) *
          (Fintype.card (V → Fin d) : ℝ) =
        6 * (n : ℝ) ^ (2 - 2 * δ / c) * (Fintype.card (V → Fin d) : ℝ) by rw [← hexp_eq]; ring]

private lemma otherTwoFin3 (i : Fin 3) :
    ∃ j k : Fin 3, j < k ∧ j ≠ i ∧ k ≠ i := by
  fin_cases i
  · exact ⟨1, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩

private lemma card_highDegNeighbors_ge {V : Type*}
    {G : SimpleGraph V} [DecidableRel G.Adj] {δ : ℝ} (hδ : 0 < δ)
    {n : ℕ} (hn : 2 ≤ n) {A : Fin 3 → Finset V} (hcard : ∀ i : Fin 3, (A i).card = n)
    (hsuper : ∀ i j : Fin 3, i < j → IsEpsDeltaSuperRegular G δ (2 * δ) (A i) (A j))
    {i j k : Fin 3} (hjk : j < k) (hji : j ≠ i) (hki : k ≠ i)
    {x y : V} (hx : x ∈ A i) (hy : y ∈ A i) :
    2 * δ ^ 3 * (n : ℝ) ≤
      (((G.neighborFinsetIn (A j) x).filter fun v ↦
        2 * δ ^ 3 * (n : ℝ) ≤ (G.degreeIn (G.neighborFinsetIn (A k) y) v : ℝ)).card : ℝ) := by
  set X' := G.neighborFinsetIn (A j) x
  set Y' := G.neighborFinsetIn (A k) y
  set L := X'.filter fun v ↦ 2 * δ ^ 3 * (n : ℝ) ≤ (G.degreeIn Y' v : ℝ)
  have hL_sub_X' : L ⊆ X' := fun _ hv ↦ (Finset.mem_filter.mp hv).1
  classical
  by_contra! hlt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hX'_sub : X' ⊆ A j := G.neighborFinsetIn_subset (A j) x
  have hY'_sub : Y' ⊆ A k := G.neighborFinsetIn_subset (A k) y
  have hX'_ge : 2 * δ * (n : ℝ) ≤ (X'.card : ℝ) := by
    have h := (superRegular_of_ne hsuper hji.symm).2.1 x hx
    rwa [hcard j, SimpleGraph.degreeIn_def] at h
  have hY'_ge : 2 * δ * (n : ℝ) ≤ (Y'.card : ℝ) := by
    have h := (superRegular_of_ne hsuper hki.symm).2.1 y hy
    rwa [hcard k, SimpleGraph.degreeIn_def] at h
  have hAj_ne : (A j).Nonempty := Finset.card_pos.mp (by rw [hcard j]; omega)
  have hAk_ne : (A k).Nonempty := Finset.card_pos.mp (by rw [hcard k]; omega)
  have hdense := (hsuper j k hjk).isEpsDeltaDense hAj_ne hAk_ne
  have hX'_δ : δ * ((A j).card : ℝ) ≤ (X'.card : ℝ) := by rw [hcard j]; linarith
  have hY'_δ : δ * ((A k).card : ℝ) ≤ (Y'.card : ℝ) := by rw [hcard k]; linarith
  have hdens_ge : δ ≤ pairDensity G X' Y' := by
    have h := hdense.2 X' hX'_sub Y' hY'_sub hX'_δ hY'_δ
    linarith
  have hX'_pos : (0 : ℝ) < (X'.card : ℝ) := lt_of_lt_of_le (by positivity) hX'_ge
  have hY'_pos : (0 : ℝ) < (Y'.card : ℝ) := lt_of_lt_of_le (by positivity) hY'_ge
  have hXY_pos : (0 : ℝ) < (X'.card : ℝ) * (Y'.card : ℝ) := mul_pos hX'_pos hY'_pos
  rw [pairDensity_def, le_div_iff₀ hXY_pos] at hdens_ge
  have hedges_ge : 4 * δ ^ 3 * (n : ℝ) ^ 2 ≤ ((G.interedges X' Y').card : ℝ) := by
    have hprod : (2 * δ * (n : ℝ)) * (2 * δ * (n : ℝ)) ≤ (X'.card : ℝ) * (Y'.card : ℝ) :=
      mul_le_mul hX'_ge hY'_ge (by positivity) hX'_pos.le
    have hmul := mul_le_mul_of_nonneg_left hprod hδ.le
    nlinarith
  have hedges_sum : ((G.interedges X' Y').card : ℝ) = ∑ v ∈ X', (G.degreeIn Y' v : ℝ) := by
    exact_mod_cast G.cutEdgeCount_eq_sum_degreeIn_left X' Y'
  have hsplit : ∑ v ∈ X', (G.degreeIn Y' v : ℝ) =
      ∑ v ∈ X' \ L, (G.degreeIn Y' v : ℝ) + ∑ v ∈ L, (G.degreeIn Y' v : ℝ) := by
    rw [← Finset.sum_sdiff hL_sub_X']
  have hsum_L : ∑ v ∈ L, (G.degreeIn Y' v : ℝ) < 2 * δ ^ 3 * (n : ℝ) ^ 2 := by
    have h1 : ∑ v ∈ L, (G.degreeIn Y' v : ℝ) ≤ ∑ _v ∈ L, (n : ℝ) := by
      refine Finset.sum_le_sum fun v _ ↦ ?_
      have hle : G.degreeIn Y' v ≤ n :=
        (G.degreeIn_le_card Y' v).trans ((Finset.card_le_card hY'_sub).trans (hcard k).le)
      exact_mod_cast hle
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    nlinarith
  have hsum_rest : ∑ v ∈ X' \ L, (G.degreeIn Y' v : ℝ) ≤ 2 * δ ^ 3 * (n : ℝ) ^ 2 := by
    have h1 : ∑ v ∈ X' \ L, (G.degreeIn Y' v : ℝ) ≤
        ∑ _v ∈ X' \ L, (2 * δ ^ 3 * (n : ℝ)) := by
      refine Finset.sum_le_sum fun v hv ↦ ?_
      rcases Finset.mem_sdiff.mp hv with ⟨hvX, hvL⟩
      have hnot : ¬ 2 * δ ^ 3 * (n : ℝ) ≤ (G.degreeIn Y' v : ℝ) :=
        fun hge ↦ hvL (Finset.mem_filter.mpr ⟨hvX, hge⟩)
      exact (not_le.mp hnot).le
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hcard_rest : ((X' \ L).card : ℝ) ≤ (n : ℝ) := by
      have hle : (X' \ L).card ≤ n :=
        (Finset.card_le_card sdiff_subset).trans ((Finset.card_le_card hX'_sub).trans (hcard j).le)
      exact_mod_cast hle
    have hmul : ((X' \ L).card : ℝ) * (2 * δ ^ 3 * (n : ℝ)) ≤
        (n : ℝ) * (2 * δ ^ 3 * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hcard_rest (by positivity)
    linarith
  linarith

/-- For a triple of pairwise $(\delta, 2\delta)$-super-regular vertex sets $A_0, A_1, A_2$ each of
size $n \ge 2$ and $1 \le d \le c n / \log n$, a uniformly chosen $d$-coloring
$\omega \colon V \to \mathrm{Fin}\,d$ ensures with probability at least
$1 - 6 n^{4 - 2\delta^3 / c}$ that for every $i \in \mathrm{Fin}\,3$, distinct $x, y \in A_i$, and
$r, s \in \mathrm{Fin}\,d$, there is an edge of $G$ between $N(x) \cap V_r$ and $N(y) \cap V_s$. -/
theorem claim_edge_between_colored_neighborhoods {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c)
    {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    (hd_le : (d : ℝ) ≤ c * (n : ℝ) / Real.log (n : ℝ))
    {A : Fin 3 → Finset V} (hcard : ∀ i : Fin 3, (A i).card = n)
    (hsuper : ∀ i j : Fin 3, i < j → IsEpsDeltaSuperRegular G δ (2 * δ) (A i) (A j)) :
    1 - 6 * (n : ℝ) ^ (4 - 2 * δ ^ 3 / c) ≤
      (((Finset.univ : Finset (V → Fin d)).filter fun ω ↦
        ∀ i : Fin 3, ∀ x ∈ A i, ∀ y ∈ A i, x ≠ y → ∀ r s : Fin d,
          (G.interedges (G.neighborFinset x ∩ coloringOfAssign ω r)
            (G.neighborFinset y ∩ coloringOfAssign ω s)).Nonempty).card : ℝ) /
        (Fintype.card (V → Fin d) : ℝ) := by
  have hδ_half : δ ≤ 1 / 2 := delta_le_half_of_superRegular hn hcard hsuper
  by_cases hc_log : Real.log 2 < c
  · have hc_half : 1 / 2 < c := half_lt_log_two.trans hc_log
    have hδ3_le : 2 * δ ^ 3 ≤ 1 / 4 := by nlinarith [sq_nonneg δ]
    have hexp_pos : 0 ≤ 4 - 2 * δ ^ 3 / c := by
      have hdiv : 2 * δ ^ 3 / c ≤ 4 := (div_le_iff₀ hc).mpr (by linarith)
      linarith
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hrpow_ge1 : 1 ≤ (n : ℝ) ^ (4 - 2 * δ ^ 3 / c) := Real.one_le_rpow hn_ge1 hexp_pos
    have hlhs_neg : 1 - 6 * (n : ℝ) ^ (4 - 2 * δ ^ 3 / c) ≤ 0 := by linarith
    exact hlhs_neg.trans (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · push Not at hc_log
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog_le : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn2
    have hlogn_pos : 0 < Real.log (n : ℝ) := hlog2_pos.trans_le hlog_le
    have hd_le_n : (d : ℝ) ≤ (n : ℝ) := by
      have hcn : c * (n : ℝ) ≤ Real.log (n : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (hc_log.trans hlog_le) hn_pos.le
      exact hd_le.trans ((div_le_iff₀ hlogn_pos).mpr (by linarith))
    have hΩ_nat : 0 < Fintype.card (V → Fin d) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      exact Nat.pow_pos hd
    have hΩ_pos : (0 : ℝ) < (Fintype.card (V → Fin d) : ℝ) := Nat.cast_pos.mpr hΩ_nat
    let badPair (x y : V) (r s : Fin d) : Finset (V → Fin d) :=
      (Finset.univ : Finset (V → Fin d)).filter fun ω ↦
        G.interedges (G.neighborFinset x ∩ coloringOfAssign ω r)
          (G.neighborFinset y ∩ coloringOfAssign ω s) = ∅
    let B : Finset (V → Fin d) :=
      Finset.univ.biUnion fun i : Fin 3 ↦
        (A i).offDiag.biUnion fun xy ↦
          Finset.univ.biUnion fun r : Fin d ↦
            Finset.univ.biUnion fun s : Fin d ↦ badPair xy.1 xy.2 r s
    have hsub : ∀ ω : V → Fin d,
        (¬ ∀ i : Fin 3, ∀ x ∈ A i, ∀ y ∈ A i, x ≠ y → ∀ r s : Fin d,
          (G.interedges (G.neighborFinset x ∩ coloringOfAssign ω r)
            (G.neighborFinset y ∩ coloringOfAssign ω s)).Nonempty) → ω ∈ B := by
      intro ω hnot
      push Not at hnot
      obtain ⟨i, x, hx, y, hy, hxy, r, s, hemp⟩ := hnot
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_biUnion.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩,
          Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
            Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s,
              Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hemp⟩⟩⟩⟩⟩
    let q : ℝ := 2 * (n : ℝ) ^ (-(2 * δ ^ 3) / c) * (Fintype.card (V → Fin d) : ℝ)
    have hpair_le : ∀ (i : Fin 3) (xy : V × V), xy ∈ (A i).offDiag → ∀ (r s : Fin d),
        ((badPair xy.1 xy.2 r s).card : ℝ) ≤ q := by
      intro i ⟨x, y⟩ hxy r s
      rcases Finset.mem_offDiag.mp hxy with ⟨hx, hy, _⟩
      obtain ⟨j, k, hjk, hji, hki⟩ := otherTwoFin3 i
      have hdisj_jk : Disjoint (A j) (A k) := (hsuper j k hjk).1.disjoint
      let X' := G.neighborFinsetIn (A j) x
      let Y' := G.neighborFinsetIn (A k) y
      let L := X'.filter fun v ↦ 2 * δ ^ 3 * (n : ℝ) ≤ (G.degreeIn Y' v : ℝ)
      have hL_ge : 2 * δ ^ 3 * (n : ℝ) ≤ (L.card : ℝ) :=
        card_highDegNeighbors_ge hδ hn hcard hsuper hjk hji hki hx hy
      have hL_sub_Aj : L ⊆ A j :=
        (Finset.filter_subset _ X').trans (G.neighborFinsetIn_subset (A j) x)
      let U := A j
      let Uc := Finset.univ \ U
      let eqv := splitColoringEquiv U d
      have hcard_prod : (Fintype.card (V → Fin d) : ℝ) =
          (Fintype.card (↥U → Fin d) : ℝ) * (Fintype.card (↥Uc → Fin d) : ℝ) := by
        have hnat : Fintype.card (V → Fin d) =
            Fintype.card (↥U → Fin d) * Fintype.card (↥Uc → Fin d) := by
          rw [Fintype.card_congr eqv, Fintype.card_prod]
        exact_mod_cast hnat
      let Q : (↥U → Fin d) × (↥Uc → Fin d) → Prop := fun p ↦ eqv.symm p ∈ badPair x y r s
      have hbad_eq_sum : (badPair x y r s).card =
          ∑ f : ↥U → Fin d,
            ((Finset.univ : Finset (↥Uc → Fin d)).filter fun g ↦ Q (f, g)).card := by
        let fib (f : ↥U → Fin d) : Finset ((↥U → Fin d) × (↥Uc → Fin d)) :=
          ((Finset.univ : Finset (↥Uc → Fin d)).filter fun g ↦ Q (f, g)).map
            ⟨(f, ·), Prod.mk_right_injective f⟩
        have hpdisj : ((Finset.univ : Finset (↥U → Fin d)) :
            Set (↥U → Fin d)).PairwiseDisjoint fib := by
          intro f₁ _ f₂ _ hne
          refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
          obtain ⟨_, -, rfl⟩ := Finset.mem_map.mp hp1
          obtain ⟨_, -, heq⟩ := Finset.mem_map.mp hp2
          exact hne (congrArg Prod.fst heq.symm)
        have hbij : (badPair x y r s).card = (Finset.univ.biUnion fib).card := by
          refine Finset.card_bij (fun ω _ ↦ eqv ω)
            (fun ω hω ↦ Finset.mem_biUnion.mpr ⟨(eqv ω).1, Finset.mem_univ _,
              Finset.mem_map.mpr ⟨(eqv ω).2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by simpa [Q] using hω⟩, Prod.mk.eta⟩⟩)
            (fun _ _ _ _ h ↦ eqv.injective h)
            fun p hp ↦ by
              obtain ⟨f, -, hp_map⟩ := Finset.mem_biUnion.mp hp
              obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp hp_map
              exact ⟨eqv.symm (f, g), (Finset.mem_filter.mp hg).2, eqv.apply_symm_apply _⟩
        rw [hbij, Finset.card_biUnion hpdisj]
        exact Finset.sum_congr rfl fun f _ ↦ Finset.card_map _
      let L_sub : Finset ↥U := Finset.univ.filter fun u : ↥U ↦ u.1 ∈ L
      have hL_sub_card : L_sub.card = L.card := by
        refine Finset.card_bij (fun u _ ↦ u.1)
          (fun u hu ↦ (Finset.mem_filter.mp hu).2)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          fun v hv ↦ ⟨⟨v, hL_sub_Aj hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
      let missP : (↥U → Fin d) → Prop := fun f ↦ ∀ u ∈ L_sub, f u ≠ r
      have hsum_split : ∑ f : ↥U → Fin d,
            (((Finset.univ : Finset (↥Uc → Fin d)).filter fun g ↦ Q (f, g)).card : ℝ) =
          (∑ f ∈ (Finset.univ : Finset (↥U → Fin d)).filter missP,
            (((Finset.univ : Finset (↥Uc → Fin d)).filter fun g ↦ Q (f, g)).card : ℝ)) +
          (∑ f ∈ (Finset.univ : Finset (↥U → Fin d)).filter (fun f ↦ ¬ missP f),
            (((Finset.univ : Finset (↥Uc → Fin d)).filter fun g ↦ Q (f, g)).card : ℝ)) := by
        rw [Finset.sum_filter_add_sum_filter_not]
      let r₀ : ℝ := (n : ℝ) ^ (-(2 * δ ^ 3) / c)
      have hmiss_le : ∑ f ∈ (Finset.univ : Finset (↥U → Fin d)).filter missP,
            (((Finset.univ : Finset (↥Uc → Fin d)).filter fun g ↦ Q (f, g)).card : ℝ) ≤
          r₀ * (Fintype.card (V → Fin d) : ℝ) := by
        have h1 : ∑ f ∈ (Finset.univ : Finset (↥U → Fin d)).filter missP,
              (((Finset.univ : Finset (↥Uc → Fin d)).filter fun g ↦ Q (f, g)).card : ℝ) ≤
            ∑ _f ∈ (Finset.univ : Finset (↥U → Fin d)).filter missP,
              (Fintype.card (↥Uc → Fin d) : ℝ) := by
          refine Finset.sum_le_sum fun f _ ↦ ?_
          exact_mod_cast Finset.card_filter_le _ _
        rw [Finset.sum_const, nsmul_eq_mul] at h1
        have h2 : (((Finset.univ : Finset (↥U → Fin d)).filter missP).card : ℝ) ≤
            r₀ * (Fintype.card (↥U → Fin d) : ℝ) := by
          rw [card_filter_forall_ne_color hd L_sub r]
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          exact one_sub_inv_pow_le_rpow (by positivity) hc hn hd hd_le (hL_sub_card ▸ hL_ge)
        calc ∑ f ∈ (Finset.univ : Finset (↥U → Fin d)).filter missP,
              (((Finset.univ : Finset (↥Uc → Fin d)).filter fun g ↦ Q (f, g)).card : ℝ)
            ≤ (((Finset.univ : Finset (↥U → Fin d)).filter missP).card : ℝ) *
                (Fintype.card (↥Uc → Fin d) : ℝ) := h1
          _ ≤ (r₀ * (Fintype.card (↥U → Fin d) : ℝ)) * (Fintype.card (↥Uc → Fin d) : ℝ) :=
              mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
          _ = r₀ * (Fintype.card (V → Fin d) : ℝ) := by rw [hcard_prod]; ring
      have hhit_le : ∑ f ∈ (Finset.univ : Finset (↥U → Fin d)).filter (fun f ↦ ¬ missP f),
            (((Finset.univ : Finset (↥Uc → Fin d)).filter fun g ↦ Q (f, g)).card : ℝ) ≤
          r₀ * (Fintype.card (V → Fin d) : ℝ) := by
        have hper_f : ∀ f ∈ (Finset.univ : Finset (↥U → Fin d)).filter (fun f ↦ ¬ missP f),
            (((Finset.univ : Finset (↥Uc → Fin d)).filter fun g ↦ Q (f, g)).card : ℝ) ≤
              r₀ * (Fintype.card (↥Uc → Fin d) : ℝ) := by
          intro f hf
          have hnot_miss := (Finset.mem_filter.mp hf).2
          dsimp only [missP] at hnot_miss
          push Not at hnot_miss
          obtain ⟨u₀, hu₀_Lsub, hfu₀⟩ := hnot_miss
          have hu₀_L : u₀.1 ∈ L := (Finset.mem_filter.mp hu₀_Lsub).2
          rcases Finset.mem_filter.mp hu₀_L with ⟨hu₀_X', hu₀_deg⟩
          rcases SimpleGraph.mem_neighborFinsetIn.mp hu₀_X' with ⟨_, hxu₀⟩
          let N₀ := G.neighborFinsetIn Y' u₀.1
          have hN₀_sub_Uc : N₀ ⊆ Uc := by
            intro w hw
            have hwY' : w ∈ Y' := G.neighborFinsetIn_subset Y' u₀.1 hw
            have hwAk : w ∈ A k := G.neighborFinsetIn_subset (A k) y hwY'
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, Finset.disjoint_right.mp hdisj_jk hwAk⟩
          let N_sub : Finset ↥Uc := Finset.univ.filter fun w : ↥Uc ↦ w.1 ∈ N₀
          have hN_sub_card : N_sub.card = G.degreeIn Y' u₀.1 := by
            rw [SimpleGraph.degreeIn_def]
            exact Finset.card_bij (fun w _ ↦ w.1)
              (fun w hw ↦ (Finset.mem_filter.mp hw).2)
              (fun _ _ _ _ h ↦ Subtype.ext h)
              fun v hv ↦ ⟨⟨v, hN₀_sub_Uc hv⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
          have hQ_sub : ((Finset.univ : Finset (↥Uc → Fin d)).filter fun g ↦ Q (f, g)) ⊆
              (Finset.univ : Finset (↥Uc → Fin d)).filter fun g ↦ ∀ w ∈ N_sub, g w ≠ s := by
            intro g hg
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ g, fun w hw hgw ↦ ?_⟩
            have hQfg : eqv.symm (f, g) ∈ badPair x y r s := (Finset.mem_filter.mp hg).2
            have hemp : G.interedges (G.neighborFinset x ∩ coloringOfAssign (eqv.symm (f, g)) r)
                (G.neighborFinset y ∩ coloringOfAssign (eqv.symm (f, g)) s) = ∅ :=
              (Finset.mem_filter.mp hQfg).2
            have hwN₀ : w.1 ∈ N₀ := (Finset.mem_filter.mp hw).2
            rcases SimpleGraph.mem_neighborFinsetIn.mp hwN₀ with ⟨hwY', hu₀w⟩
            rcases SimpleGraph.mem_neighborFinsetIn.mp hwY' with ⟨_, hyw⟩
            have hω_u₀ : eqv.symm (f, g) u₀.1 = r := by
              change (if hv : u₀.1 ∈ U then f ⟨u₀.1, hv⟩ else _) = r
              simp [hfu₀]
            have hω_w : eqv.symm (f, g) w.1 = s := by
              have hw_not_U : w.1 ∉ U := (Finset.mem_sdiff.mp w.2).2
              change (if hv : w.1 ∈ U then f ⟨w.1, hv⟩ else _) = s
              simp [hw_not_U, hgw]
            have hmem_inter : (u₀.1, w.1) ∈
                G.interedges (G.neighborFinset x ∩ coloringOfAssign (eqv.symm (f, g)) r)
                  (G.neighborFinset y ∩ coloringOfAssign (eqv.symm (f, g)) s) := by
              rw [SimpleGraph.mk_mem_interedges_iff]
              exact ⟨Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x u₀.1).mpr hxu₀,
                  mem_coloringOfAssign_iff.mpr hω_u₀⟩,
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y w.1).mpr hyw,
                  mem_coloringOfAssign_iff.mpr hω_w⟩,
                hu₀w⟩
            rw [hemp] at hmem_inter
            exact Finset.notMem_empty _ hmem_inter
          have hcard_le1 : (((Finset.univ : Finset (↥Uc → Fin d)).filter fun g ↦ Q (f, g)).card :
              ℝ) ≤ (((Finset.univ : Finset (↥Uc → Fin d)).filter fun g ↦
                ∀ w ∈ N_sub, g w ≠ s).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hQ_sub)
          refine hcard_le1.trans ?_
          rw [card_filter_forall_ne_color hd N_sub s]
          exact mul_le_mul_of_nonneg_right
            (one_sub_inv_pow_le_rpow (by positivity) hc hn hd hd_le (hN_sub_card ▸ hu₀_deg))
            (Nat.cast_nonneg _)
        calc ∑ f ∈ (Finset.univ : Finset (↥U → Fin d)).filter (fun f ↦ ¬ missP f),
              (((Finset.univ : Finset (↥Uc → Fin d)).filter fun g ↦ Q (f, g)).card : ℝ)
            ≤ ∑ _f ∈ (Finset.univ : Finset (↥U → Fin d)).filter (fun f ↦ ¬ missP f),
                (r₀ * (Fintype.card (↥Uc → Fin d) : ℝ)) := Finset.sum_le_sum hper_f
          _ = (((Finset.univ : Finset (↥U → Fin d)).filter (fun f ↦ ¬ missP f)).card : ℝ) *
                (r₀ * (Fintype.card (↥Uc → Fin d) : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Fintype.card (↥U → Fin d) : ℝ) * (r₀ * (Fintype.card (↥Uc → Fin d) : ℝ)) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _))
                (mul_nonneg (Real.rpow_nonneg hn_pos.le _) (Nat.cast_nonneg _))
          _ = r₀ * (Fintype.card (V → Fin d) : ℝ) := by rw [hcard_prod]; ring
      have hbad_pair_real : ((badPair x y r s).card : ℝ) =
          ∑ f : ↥U → Fin d,
            (((Finset.univ : Finset (↥Uc → Fin d)).filter fun g ↦ Q (f, g)).card : ℝ) := by
        exact_mod_cast hbad_eq_sum
      rw [hbad_pair_real, hsum_split]
      dsimp only [q, r₀]
      linarith
    have hbad_nat : B.card ≤
        ∑ i : Fin 3, ∑ xy ∈ (A i).offDiag, ∑ r : Fin d, ∑ s : Fin d,
          (badPair xy.1 xy.2 r s).card := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ ↦ ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun xy _ ↦ ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun r _ ↦ ?_)
      exact Finset.card_biUnion_le
    have hq_nn : 0 ≤ q := mul_nonneg (by positivity) hΩ_pos.le
    have hbad_real : (B.card : ℝ) ≤ 3 * (n : ℝ) ^ 2 * (d : ℝ) ^ 2 * q := by
      have h1 : (B.card : ℝ) ≤
          ∑ i : Fin 3, ∑ xy ∈ (A i).offDiag, ∑ r : Fin d, ∑ s : Fin d,
            ((badPair xy.1 xy.2 r s).card : ℝ) := by
        exact_mod_cast hbad_nat
      refine h1.trans ?_
      calc ∑ i : Fin 3, ∑ xy ∈ (A i).offDiag, ∑ r : Fin d, ∑ s : Fin d,
              ((badPair xy.1 xy.2 r s).card : ℝ)
          ≤ ∑ i : Fin 3, ∑ _xy ∈ (A i).offDiag, ∑ _r : Fin d, ∑ _s : Fin d, q :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun xy hxy ↦
              Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ hpair_le i xy hxy r s
        _ = ∑ i : Fin 3, ((A i).offDiag.card : ℝ) * ((d : ℝ) ^ 2 * q) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
        _ ≤ ∑ _i : Fin 3, (n : ℝ) ^ 2 * ((d : ℝ) ^ 2 * q) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hoff : ((A i).offDiag.card : ℝ) ≤ (n : ℝ) ^ 2 := by
              have hle : (A i).offDiag.card ≤ n * n := by
                have hsub_off : (A i).offDiag ⊆ A i ×ˢ A i := fun p hp ↦
                  Finset.mem_product.mpr ⟨(Finset.mem_offDiag.mp hp).1,
                    (Finset.mem_offDiag.mp hp).2.1⟩
                calc (A i).offDiag.card ≤ (A i ×ˢ A i).card := Finset.card_le_card hsub_off
                  _ = n * n := by rw [Finset.card_product, hcard i]
              have hcast : ((n * n : ℕ) : ℝ) = (n : ℝ) ^ 2 := by push_cast; ring
              exact hcast ▸ Nat.cast_le.mpr hle
            exact mul_le_mul_of_nonneg_right hoff (by positivity)
        _ = 3 * (n : ℝ) ^ 2 * (d : ℝ) ^ 2 * q := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hrpow_nn : 0 ≤ (n : ℝ) ^ (-(2 * δ ^ 3) / c) := Real.rpow_nonneg hn_pos.le _
    have hd2_le_n2 : (d : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg d) hd_le_n 2
    have hmul_dn : 3 * (n : ℝ) ^ 2 * (d : ℝ) ^ 2 * q ≤
        6 * (n : ℝ) ^ 4 * (n : ℝ) ^ (-(2 * δ ^ 3) / c) * (Fintype.card (V → Fin d) : ℝ) := by
      have hnd : 6 * (n : ℝ) ^ 2 * (d : ℝ) ^ 2 ≤ 6 * (n : ℝ) ^ 4 := by nlinarith
      have h1 := mul_le_mul_of_nonneg_right hnd (mul_nonneg hrpow_nn hΩ_pos.le)
      dsimp only [q]
      linarith
    have hexp_eq : (n : ℝ) ^ 4 * (n : ℝ) ^ (-(2 * δ ^ 3) / c) =
        (n : ℝ) ^ (4 - 2 * δ ^ 3 / c) := by
      rw [← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_add hn_pos]
      congr 1
      push_cast
      ring
    have hB_le : (B.card : ℝ) ≤
        6 * (n : ℝ) ^ (4 - 2 * δ ^ 3 / c) * (Fintype.card (V → Fin d) : ℝ) := by
      linarith [show 6 * (n : ℝ) ^ 4 * (n : ℝ) ^ (-(2 * δ ^ 3) / c) *
          (Fintype.card (V → Fin d) : ℝ) =
        6 * (n : ℝ) ^ (4 - 2 * δ ^ 3 / c) * (Fintype.card (V → Fin d) : ℝ) by
          rw [← hexp_eq]; ring]
    exact prob_filter_ge_of_superset_card_le hΩ_nat hsub hB_le

private lemma isStrongRigidPartition_of_goodColoring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n d : ℕ} (hn : 2 ≤ n)
    {A : Fin 3 → Finset V} (hA_col : IsVertexColoring A)
    (hcard : ∀ i : Fin 3, (A i).card = n) {ω : V → Fin d}
    (h1 : ∀ i : Fin 3, ∀ v ∈ A i, ∀ j : Fin 3, j ≠ i → ∀ k : Fin d,
      ∃ u ∈ coloringOfAssign ω k ∩ A j, G.Adj v u)
    (h2 : ∀ i : Fin 3, ∀ x ∈ A i, ∀ y ∈ A i, x ≠ y → ∀ r s : Fin d,
      (G.interedges (G.neighborFinset x ∩ coloringOfAssign ω r)
        (G.neighborFinset y ∩ coloringOfAssign ω s)).Nonempty) :
    IsStrongRigidPartition G (coloringOfAssign ω) := by
  let P := coloringOfAssign ω
  have hP_col : IsVertexColoring P := isVertexColoring_coloringOfAssign ω
  have hA0_ne : (A 0).Nonempty := Finset.card_pos.mp (by rw [hcard 0]; omega)
  have hP_ne : ∀ k : Fin d, (P k).Nonempty := fun k ↦ by
    obtain ⟨v₀, hv₀⟩ := hA0_ne
    obtain ⟨u, hu, _⟩ := h1 0 v₀ hv₀ 1 (by decide) k
    exact ⟨u, (Finset.mem_inter.mp hu).1⟩
  have hmem_part : ∀ v : V, ∃ i : Fin 3, v ∈ A i := fun v ↦ by
    obtain ⟨i, -, hv⟩ := Finset.mem_biUnion.mp (hA_col.2.symm ▸ Finset.mem_univ v)
    exact ⟨i, hv⟩
  refine ⟨⟨hP_col, hP_ne⟩, fun r s ↦ ?_⟩
  by_cases hrs : r = s
  · subst hrs
    obtain ⟨x₀, hx₀⟩ := hP_ne r
    refine (pairSubgraph G (P r) (P r)).connected_iff_exists_forall_reachable.mpr
      ⟨⟨x₀, Finset.mem_union_left _ hx₀⟩, fun y ↦ ?_⟩
    have hyP : y.1 ∈ P r := by simpa using y.2
    have hcase1 : ∀ {i : Fin 3} {a b : V} (haP : a ∈ P r) (hbP : b ∈ P r),
        a ∈ A i → b ∈ A i →
        (pairSubgraph G (P r) (P r)).Reachable
          ⟨a, Finset.mem_union_left _ haP⟩ ⟨b, Finset.mem_union_left _ hbP⟩ := by
      intro i a b haP hbP haA hbA
      by_cases hab : a = b
      · subst hab; exact .rfl
      · obtain ⟨⟨u, v⟩, huv⟩ := h2 i a haA b hbA hab r r
        rw [SimpleGraph.mk_mem_interedges_iff] at huv
        obtain ⟨hu_int, hv_int, hadj_uv⟩ := huv
        rcases Finset.mem_inter.mp hu_int with ⟨huN, huP⟩
        rcases Finset.mem_inter.mp hv_int with ⟨hvN, hvP⟩
        have hadj_au : G.Adj a u := (G.mem_neighborFinset a u).mp huN
        have hadj_bv : G.Adj b v := (G.mem_neighborFinset b v).mp hvN
        have step1 : (pairSubgraph G (P r) (P r)).Adj
            ⟨a, Finset.mem_union_left _ haP⟩ ⟨u, Finset.mem_union_left _ huP⟩ :=
          ⟨hadj_au, Or.inl ⟨haP, huP⟩⟩
        have step2 : (pairSubgraph G (P r) (P r)).Adj
            ⟨u, Finset.mem_union_left _ huP⟩ ⟨v, Finset.mem_union_left _ hvP⟩ :=
          ⟨hadj_uv, Or.inl ⟨huP, hvP⟩⟩
        have step3 : (pairSubgraph G (P r) (P r)).Adj
            ⟨v, Finset.mem_union_left _ hvP⟩ ⟨b, Finset.mem_union_left _ hbP⟩ :=
          ⟨hadj_bv.symm, Or.inl ⟨hvP, hbP⟩⟩
        exact step1.reachable.trans (step2.reachable.trans step3.reachable)
    obtain ⟨i, hxA⟩ := hmem_part x₀
    obtain ⟨j, hyA⟩ := hmem_part y.1
    by_cases hij : i = j
    · subst hij
      exact hcase1 hx₀ hyP hxA hyA
    · obtain ⟨z, hz_int, hadj_yz⟩ := h1 j y.1 hyA i hij r
      rcases Finset.mem_inter.mp hz_int with ⟨hzP, hzA⟩
      have step_zy : (pairSubgraph G (P r) (P r)).Adj
          ⟨z, Finset.mem_union_left _ hzP⟩ y :=
        ⟨hadj_yz.symm, Or.inl ⟨hzP, hyP⟩⟩
      exact (hcase1 hx₀ hzP hxA hzA).trans step_zy.reachable
  · obtain ⟨x₀, hx₀⟩ := hP_ne r
    obtain ⟨i₀, hx₀A⟩ := hmem_part x₀
    refine (pairSubgraph G (P r) (P s)).connected_iff_exists_forall_reachable.mpr
      ⟨⟨x₀, Finset.mem_union_left _ hx₀⟩, fun y ↦ ?_⟩
    have hdisj_rs : Disjoint (P r) (P s) := hP_col.1 r s hrs
    -- Case 1: x ∈ P r ∩ A i, b ∈ P s ∩ A i
    have hcase1 : ∀ {i : Fin 3} {a b : V} (haP : a ∈ P r) (hbP : b ∈ P s),
        a ∈ A i → b ∈ A i →
        (pairSubgraph G (P r) (P s)).Reachable
          ⟨a, Finset.mem_union_left _ haP⟩ ⟨b, Finset.mem_union_right _ hbP⟩ := by
      intro i a b haP hbP haA hbA
      have hab : a ≠ b := fun h ↦ Finset.disjoint_left.mp hdisj_rs haP (h ▸ hbP)
      obtain ⟨⟨u, v⟩, huv⟩ := h2 i a haA b hbA hab s r
      rw [SimpleGraph.mk_mem_interedges_iff] at huv
      obtain ⟨hu_int, hv_int, hadj_uv⟩ := huv
      rcases Finset.mem_inter.mp hu_int with ⟨huN, huPs⟩
      rcases Finset.mem_inter.mp hv_int with ⟨hvN, hvPr⟩
      have hadj_au : G.Adj a u := (G.mem_neighborFinset a u).mp huN
      have hadj_bv : G.Adj b v := (G.mem_neighborFinset b v).mp hvN
      have step1 : (pairSubgraph G (P r) (P s)).Adj
          ⟨a, Finset.mem_union_left _ haP⟩ ⟨u, Finset.mem_union_right _ huPs⟩ :=
        ⟨hadj_au, Or.inl ⟨haP, huPs⟩⟩
      have step2 : (pairSubgraph G (P r) (P s)).Adj
          ⟨u, Finset.mem_union_right _ huPs⟩ ⟨v, Finset.mem_union_left _ hvPr⟩ :=
        ⟨hadj_uv, Or.inr ⟨huPs, hvPr⟩⟩
      have step3 : (pairSubgraph G (P r) (P s)).Adj
          ⟨v, Finset.mem_union_left _ hvPr⟩ ⟨b, Finset.mem_union_right _ hbP⟩ :=
        ⟨hadj_bv.symm, Or.inl ⟨hvPr, hbP⟩⟩
      exact step1.reachable.trans (step2.reachable.trans step3.reachable)
    -- Case 2: a ∈ P r ∩ A i, b ∈ P r ∩ A j, i ≠ j
    have hcase2 : ∀ {i j : Fin 3} {a b : V} (haP : a ∈ P r) (hbP : b ∈ P r),
        i ≠ j → a ∈ A i → b ∈ A j →
        (pairSubgraph G (P r) (P s)).Reachable
          ⟨a, Finset.mem_union_left _ haP⟩ ⟨b, Finset.mem_union_left _ hbP⟩ := by
      intro i j a b haP hbP hij haA hbA
      obtain ⟨z, hz_int, hadj_bz⟩ := h1 j b hbA i hij s
      rcases Finset.mem_inter.mp hz_int with ⟨hzPs, hzAi⟩
      have step_zb : (pairSubgraph G (P r) (P s)).Adj
          ⟨z, Finset.mem_union_right _ hzPs⟩ ⟨b, Finset.mem_union_left _ hbP⟩ :=
        ⟨hadj_bz.symm, Or.inr ⟨hzPs, hbP⟩⟩
      exact (hcase1 haP hzPs haA hzAi).trans step_zb.reachable
    -- Case 3: a ∈ P r ∩ A i, b ∈ P s ∩ A j, i ≠ j
    have hcase3 : ∀ {i j : Fin 3} {a b : V} (haP : a ∈ P r) (hbP : b ∈ P s),
        i ≠ j → a ∈ A i → b ∈ A j →
        (pairSubgraph G (P r) (P s)).Reachable
          ⟨a, Finset.mem_union_left _ haP⟩ ⟨b, Finset.mem_union_right _ hbP⟩ := by
      intro i j a b haP hbP hij haA hbA
      have hex_k : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · exact ⟨2, by decide, by decide⟩
        · exact ⟨1, by decide, by decide⟩
        · exact ⟨2, by decide, by decide⟩
        · exact (hij rfl).elim
        · exact ⟨0, by decide, by decide⟩
        · exact ⟨1, by decide, by decide⟩
        · exact ⟨0, by decide, by decide⟩
        · exact (hij rfl).elim
      obtain ⟨k, hki, hkj⟩ := hex_k
      obtain ⟨z, hz_int, hadj_bz⟩ := h1 j b hbA k hkj r
      rcases Finset.mem_inter.mp hz_int with ⟨hzPr, hzAk⟩
      have step_zb : (pairSubgraph G (P r) (P s)).Adj
          ⟨z, Finset.mem_union_left _ hzPr⟩ ⟨b, Finset.mem_union_right _ hbP⟩ :=
        ⟨hadj_bz.symm, Or.inl ⟨hzPr, hbP⟩⟩
      exact (hcase2 haP hzPr hki.symm haA hzAk).trans step_zb.reachable
    -- Case 4: a ∈ P r ∩ A i, b ∈ P r ∩ A i
    have hcase4 : ∀ {i : Fin 3} {a b : V} (haP : a ∈ P r) (hbP : b ∈ P r),
        a ∈ A i → b ∈ A i →
        (pairSubgraph G (P r) (P s)).Reachable
          ⟨a, Finset.mem_union_left _ haP⟩ ⟨b, Finset.mem_union_left _ hbP⟩ := by
      intro i a b haP hbP haA hbA
      let j : Fin 3 := if i = 0 then 1 else 0
      have hji : j ≠ i := by fin_cases i <;> decide
      obtain ⟨z, hz_int, hadj_bz⟩ := h1 i b hbA j hji s
      rcases Finset.mem_inter.mp hz_int with ⟨hzPs, hzAj⟩
      have step_zb : (pairSubgraph G (P r) (P s)).Adj
          ⟨z, Finset.mem_union_right _ hzPs⟩ ⟨b, Finset.mem_union_left _ hbP⟩ :=
        ⟨hadj_bz.symm, Or.inr ⟨hzPs, hbP⟩⟩
      exact (hcase3 haP hzPs hji.symm haA hzAj).trans step_zb.reachable
    obtain ⟨j, hyA⟩ := hmem_part y.1
    rcases Finset.mem_union.mp y.2 with hyPr | hyPs
    · by_cases hij : i₀ = j
      · subst hij
        exact hcase4 hx₀ hyPr hx₀A hyA
      · exact hcase2 hx₀ hyPr hij hx₀A hyA
    · by_cases hij : i₀ = j
      · subst hij
        exact hcase1 hx₀ hyPs hx₀A hyA
      · exact hcase3 hx₀ hyPs hij hx₀A hyA

/-- For every $\delta > 0$, there exists $c > 0$ such that every graph $G$ whose vertex set is
partitioned into three parts $A_0, A_1, A_2$ each of size $n \ge 2$ with every pair $(A_i, A_j)$
($i < j$) being $(\delta, 2\delta)$-super-regular admits a strong $d$-rigid partition whenever
$1 \le d \le c n / \log n$. No independence assumption on the parts $A_i$ is required, so in
particular this holds for every tripartite graph with sides $A_0, A_1, A_2$. -/
theorem admitsStrongRigidPartition_of_superRegular_triple {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        {n d : ℕ} {A : Fin 3 → Finset V},
        2 ≤ n →
        1 ≤ d →
        (d : ℝ) ≤ c * (n : ℝ) / Real.log (n : ℝ) →
        IsVertexColoring A →
        (∀ i : Fin 3, (A i).card = n) →
        (∀ i j : Fin 3, i < j → IsEpsDeltaSuperRegular G δ (2 * δ) (A i) (A j)) →
        AdmitsStrongRigidPartition G d := by
  let c : ℝ := δ ^ 3 / 5
  have hc : 0 < c := by positivity
  refine ⟨c, hc, fun {V} _ _ G _ {n d A} hn hd hd_le hA_col hcard hsuper ↦ ?_⟩
  have hδ_half : δ ≤ 1 / 2 := delta_le_half_of_superRegular hn hcard hsuper
  have hp1 := claim_neighbor_in_color_inter_part G hδ hc hn hd hd_le hcard hsuper
  have hp2 := claim_edge_between_colored_neighborhoods G hδ hc hn hd hd_le hcard hsuper
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have h2δ3_div_c : 2 * δ ^ 3 / c = 10 := by
    dsimp only [c]
    field_simp [hδ.ne']
    ring
  have h2δ_ge : 10 ≤ 2 * δ / c := by
    have hδ3_le_δ : δ ^ 3 ≤ δ := by nlinarith [sq_nonneg δ]
    calc (10 : ℝ) = 2 * δ ^ 3 / c := h2δ3_div_c.symm
      _ ≤ 2 * δ / c := div_le_div_of_nonneg_right (by linarith) hc.le
  have hrpow1 : (n : ℝ) ^ (2 - 2 * δ / c) ≤ (2 : ℝ) ^ (-6 : ℝ) := by
    have hexp_le : 2 - 2 * δ / c ≤ -6 := by linarith
    calc (n : ℝ) ^ (2 - 2 * δ / c)
        ≤ (n : ℝ) ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_le
      _ ≤ (2 : ℝ) ^ (-6 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hn2 (by norm_num)
  have hrpow2 : (n : ℝ) ^ (4 - 2 * δ ^ 3 / c) ≤ (2 : ℝ) ^ (-6 : ℝ) := by
    rw [h2δ3_div_c, show (4 : ℝ) - 10 = -6 by norm_num]
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) hn2 (by norm_num)
  have h2_neg6 : (2 : ℝ) ^ (-6 : ℝ) = 1 / 64 := by
    rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  have hsum_gt1 : 1 < (1 - 6 * (n : ℝ) ^ (2 - 2 * δ / c)) +
      (1 - 6 * (n : ℝ) ^ (4 - 2 * δ ^ 3 / c)) := by linarith
  have hΩ_nat : 0 < Fintype.card (V → Fin d) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_pos hd
  obtain ⟨ω, hω1, hω2⟩ := exists_both_of_prob_sum_gt_one hΩ_nat hp1 hp2 hsum_gt1
  exact ⟨coloringOfAssign ω, isStrongRigidPartition_of_goodColoring G hn hA_col hcard hω1 hω2⟩

end SuperRegularTriples

/-! ### 2. Combinatorial Extension Degree Lemma and Far-From-Bipartite Graphs -/

section FarFromBipartiteRigidity

/-- In an $n$-vertex graph $G$ with $\delta(G) \ge (n + 2d)/2 - 1$, for every vertex subset $A$
with $2d \le |A| < n$, there exists $x \in V \setminus A$ with $\deg(x, A) \ge d$. -/
theorem exists_degreeIn_ge_of_minDegree_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} {A : Finset V}
    (hmin : ((Fintype.card V : ℝ) + 2 * (d : ℝ)) / 2 - 1 ≤ (G.minDegree : ℝ))
    (hA_ge : 2 * d ≤ A.card) (hA_lt : A.card < Fintype.card V) :
    ∃ x ∈ Finset.univ \ A, d ≤ G.degreeIn A x := by
  let n := Fintype.card V
  let a := A.card
  let B := Finset.univ \ A
  have hAB_disj : Disjoint A B := disjoint_sdiff_self_right
  have hAB_union : A ∪ B = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
  have hB_card : B.card = n - a := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ]
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by rw [hB_card]; omega)
  have hdeg_split : ∀ v : V, G.degree v = G.degreeIn A v + G.degreeIn B v := fun v ↦ by
    have h := G.degreeIn_union hAB_disj v
    rwa [hAB_union, G.degreeIn_univ] at h
  have hdegIn_self_le : ∀ (S : Finset V) {v : V}, v ∈ S → G.degreeIn S v ≤ S.card - 1 := by
    intro S v hv
    rw [SimpleGraph.degreeIn_def]
    have hsub : G.neighborFinsetIn S v ⊆ S.erase v := fun w hw ↦ by
      rcases SimpleGraph.mem_neighborFinsetIn.mp hw with ⟨hwS, hadj⟩
      exact Finset.mem_erase.mpr ⟨hadj.ne', hwS⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_erase_of_mem hv).le
  by_cases hhalf : n ≤ 2 * a
  · obtain ⟨x, hxB⟩ := hB_ne
    refine ⟨x, hxB, ?_⟩
    have hxB_le : G.degreeIn B x ≤ n - a - 1 := by
      have h := hdegIn_self_le B hxB
      rwa [hB_card] at h
    have hmin_x : G.minDegree ≤ G.degreeIn A x + G.degreeIn B x :=
      (G.minDegree_le_degree x).trans (hdeg_split x).le
    have hB_pos : 1 ≤ n - a := by omega
    have hxB_real : (G.degreeIn B x : ℝ) ≤ (n : ℝ) - (a : ℝ) - 1 := by
      have hle : (G.degreeIn B x : ℝ) ≤ ((n - a - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hxB_le
      rw [Nat.cast_sub hB_pos, Nat.cast_sub hA_lt.le, Nat.cast_one] at hle
      exact hle
    have hmin_real : (G.minDegree : ℝ) ≤ (G.degreeIn A x : ℝ) + (G.degreeIn B x : ℝ) := by
      exact_mod_cast hmin_x
    have hhalf_real : (n : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast hhalf
    have hd_real : (d : ℝ) ≤ (G.degreeIn A x : ℝ) := by
      change ((n : ℝ) + 2 * (d : ℝ)) / 2 - 1 ≤ (G.minDegree : ℝ) at hmin
      linarith
    exact Nat.cast_le.mp hd_real
  · push Not at hhalf
    rcases Nat.eq_zero_or_pos a with ha0 | ha_pos
    · obtain ⟨x, hxB⟩ := hB_ne
      have hd0 : d = 0 := by omega
      exact ⟨x, hxB, by omega⟩
    · have hsum_B : (B.card : ℝ) * (d : ℝ) ≤ ∑ x ∈ B, (G.degreeIn A x : ℝ) := by
        have hper_y : ∀ y ∈ A, (n : ℝ) / 2 + (d : ℝ) - (a : ℝ) ≤ (G.degreeIn B y : ℝ) := by
          intro y hyA
          have hyA_le : G.degreeIn A y ≤ a - 1 := hdegIn_self_le A hyA
          have hyA_real : (G.degreeIn A y : ℝ) ≤ (a : ℝ) - 1 := by
            have hle : (G.degreeIn A y : ℝ) ≤ ((a - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hyA_le
            rwa [Nat.cast_sub ha_pos, Nat.cast_one] at hle
          have hmin_y : (G.minDegree : ℝ) ≤ (G.degreeIn A y : ℝ) + (G.degreeIn B y : ℝ) := by
            exact_mod_cast (G.minDegree_le_degree y).trans (hdeg_split y).le
          change ((n : ℝ) + 2 * (d : ℝ)) / 2 - 1 ≤ (G.minDegree : ℝ) at hmin
          linarith
        have hsum_A : (a : ℝ) * ((n : ℝ) / 2 + (d : ℝ) - (a : ℝ)) ≤
            ∑ y ∈ A, (G.degreeIn B y : ℝ) := by
          calc (a : ℝ) * ((n : ℝ) / 2 + (d : ℝ) - (a : ℝ))
              = ∑ _y ∈ A, ((n : ℝ) / 2 + (d : ℝ) - (a : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ y ∈ A, (G.degreeIn B y : ℝ) := Finset.sum_le_sum hper_y
        have h2d_le_a : 2 * (d : ℝ) ≤ (a : ℝ) := by exact_mod_cast hA_ge
        have hn_2a_pos : 0 ≤ (n : ℝ) - 2 * (a : ℝ) := by
          have hlt : 2 * (a : ℝ) < (n : ℝ) := by exact_mod_cast hhalf
          linarith
        have halg : (B.card : ℝ) * (d : ℝ) ≤ (a : ℝ) * ((n : ℝ) / 2 + (d : ℝ) - (a : ℝ)) := by
          have hB_real : (B.card : ℝ) = (n : ℝ) - (a : ℝ) := by
            rw [hB_card, Nat.cast_sub hA_lt.le]
          rw [hB_real]
          nlinarith
        have hcut : ∑ y ∈ A, (G.degreeIn B y : ℝ) = ∑ x ∈ B, (G.degreeIn A x : ℝ) := by
          have hnat : ∑ y ∈ A, G.degreeIn B y = ∑ x ∈ B, G.degreeIn A x := by
            rw [← G.cutEdgeCount_eq_sum_degreeIn_left, G.cutEdgeCount_comm,
              G.cutEdgeCount_eq_sum_degreeIn_left]
          exact_mod_cast hnat
        linarith
      by_contra! hlt_all
      have hsum_lt : ∑ x ∈ B, (G.degreeIn A x : ℝ) < (B.card : ℝ) * (d : ℝ) := by
        have h1 : ∑ x ∈ B, (G.degreeIn A x : ℝ) < ∑ _x ∈ B, (d : ℝ) :=
          Finset.sum_lt_sum_of_nonempty hB_ne fun x hx ↦ Nat.cast_lt.mpr (hlt_all x hx)
        simpa [Finset.sum_const, nsmul_eq_mul] using h1
      linarith

private def subsetOnSub {V : Type*} [DecidableEq V] (S X : Finset V) : Finset ↥(S : Set V) :=
  (S.attach.filter fun u ↦ u.1 ∈ X).map
    ⟨fun u ↦ ⟨u.1, Finset.mem_coe.mpr u.2⟩, fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h)⟩

private lemma mem_subsetOnSub {V : Type*} [DecidableEq V] {S X : Finset V}
    {u : ↥(S : Set V)} : u ∈ subsetOnSub S X ↔ u.1 ∈ X := by
  simp only [subsetOnSub, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and]
  exact ⟨fun ⟨w, hwX, hwu⟩ ↦ congrArg Subtype.val hwu ▸ hwX,
    fun huX ↦ ⟨⟨u.1, Finset.mem_coe.mp u.2⟩, huX, rfl⟩⟩

private lemma card_subsetOnSub {V : Type*} [DecidableEq V] {S X : Finset V} (hXS : X ⊆ S) :
    (subsetOnSub S X).card = X.card :=
  Finset.card_bij (fun u _ ↦ u.1)
    (fun _ hu ↦ mem_subsetOnSub.mp hu)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    fun v hv ↦ ⟨⟨v, Finset.mem_coe.mpr (hXS hv)⟩, mem_subsetOnSub.mpr hv, rfl⟩

private lemma isEpsDeltaSuperRegular_induce {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S A B : Finset V}
    (hAS : A ⊆ S) (hBS : B ⊆ S) {ε δ : ℝ}
    (hreg : IsEpsDeltaSuperRegular G ε δ A B) :
    IsEpsDeltaSuperRegular (G.induce (S : Set V)) ε δ
      (subsetOnSub S A) (subsetOnSub S B) := by
  let H := G.induce (S : Set V)
  have hdisj : Disjoint (subsetOnSub S A) (subsetOnSub S B) :=
    Finset.disjoint_left.mpr fun _ huA huB ↦
      Finset.disjoint_left.mp hreg.1.disjoint (mem_subsetOnSub.mp huA) (mem_subsetOnSub.mp huB)
  have hdeg_eq : ∀ {Y : Finset V} (hYS : Y ⊆ S) (u : ↥(S : Set V)),
      H.degreeIn (subsetOnSub S Y) u = G.degreeIn Y u.1 := by
    intro Y hYS u
    rw [SimpleGraph.degreeIn_def, SimpleGraph.degreeIn_def]
    refine Finset.card_bij (fun w _ ↦ w.1)
      (fun w hw ↦ by
        rcases SimpleGraph.mem_neighborFinsetIn.mp hw with ⟨hwY, hadj⟩
        exact SimpleGraph.mem_neighborFinsetIn.mpr ⟨mem_subsetOnSub.mp hwY, hadj⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      fun v hv ↦ by
        rcases SimpleGraph.mem_neighborFinsetIn.mp hv with ⟨hvY, hadj⟩
        exact ⟨⟨v, Finset.mem_coe.mpr (hYS hvY)⟩,
          SimpleGraph.mem_neighborFinsetIn.mpr ⟨mem_subsetOnSub.mpr hvY, hadj⟩,
          rfl⟩
  have hdens_map : ∀ (X' Y' : Finset ↥(S : Set V)),
      pairDensity H X' Y' =
        pairDensity G (X'.map ⟨Subtype.val, Subtype.val_injective⟩)
          (Y'.map ⟨Subtype.val, Subtype.val_injective⟩) := by
    intro X' Y'
    let X := X'.map ⟨Subtype.val, Subtype.val_injective⟩
    let Y := Y'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hinter : (H.interedges X' Y').card = (G.interedges X Y).card := by
      refine Finset.card_bij (fun p _ ↦ (p.1.1, p.2.1))
        (fun p hp ↦ by
          rw [SimpleGraph.mk_mem_interedges_iff] at hp ⊢
          exact ⟨Finset.mem_map.mpr ⟨p.1, hp.1, rfl⟩,
            Finset.mem_map.mpr ⟨p.2, hp.2.1, rfl⟩, hp.2.2⟩)
        (fun _ _ _ _ h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h))
          (Subtype.ext (congrArg Prod.snd h)))
        fun q hq ↦ by
          rw [SimpleGraph.mk_mem_interedges_iff] at hq
          obtain ⟨u, huX', hu_eq⟩ := Finset.mem_map.mp hq.1
          obtain ⟨v, hvY', hv_eq⟩ := Finset.mem_map.mp hq.2.1
          change u.1 = q.1 at hu_eq
          change v.1 = q.2 at hv_eq
          have hadj : H.Adj u v := by
            change G.Adj u.1 v.1
            rw [hu_eq, hv_eq]
            exact hq.2.2
          exact ⟨(u, v), (H.mk_mem_interedges_iff).mpr ⟨huX', hvY', hadj⟩,
            Prod.ext hu_eq hv_eq⟩
    rw [pairDensity_def, pairDensity_def, hinter, Finset.card_map, Finset.card_map]
  have hmap_sub : ∀ {Z : Finset V} (hZS : Z ⊆ S),
      (subsetOnSub S Z).map ⟨Subtype.val, Subtype.val_injective⟩ = Z := by
    intro Z hZS
    ext v
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨u, huZ, huv⟩ ↦ huv ▸ mem_subsetOnSub.mp huZ,
      fun hvZ ↦ ⟨⟨v, Finset.mem_coe.mpr (hZS hvZ)⟩, mem_subsetOnSub.mpr hvZ, rfl⟩⟩
  refine ⟨⟨hdisj, fun X' hX' Y' hY' hX'c hY'c ↦ ?_⟩, ?_, ?_⟩
  · let X := X'.map ⟨Subtype.val, Subtype.val_injective⟩
    let Y := Y'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hXA : X ⊆ A := by
      rw [← hmap_sub hAS]
      exact Finset.map_subset_map.mpr hX'
    have hYB : Y ⊆ B := by
      rw [← hmap_sub hBS]
      exact Finset.map_subset_map.mpr hY'
    rw [card_subsetOnSub hAS] at hX'c
    rw [card_subsetOnSub hBS] at hY'c
    have hXc : ε * (A.card : ℝ) ≤ (X.card : ℝ) := by simpa [X] using hX'c
    have hYc : ε * (B.card : ℝ) ≤ (Y.card : ℝ) := by simpa [Y] using hY'c
    rw [hdens_map X' Y', hdens_map (subsetOnSub S A) (subsetOnSub S B),
      hmap_sub hAS, hmap_sub hBS]
    exact hreg.1.2 X hXA Y hYB hXc hYc
  · intro u hu
    rw [card_subsetOnSub hBS, hdeg_eq hBS u]
    exact hreg.2.1 u.1 (mem_subsetOnSub.mp hu)
  · intro v hv
    rw [card_subsetOnSub hAS, hdeg_eq hAS v]
    exact hreg.2.2 v.1 (mem_subsetOnSub.mp hv)

/-- For every $\beta > 0$, there exist $c > 0$ and $n_0 \ge 2$ such that for all $n \ge n_0$ and
$1 \le d \le c n / \log n$, every $n$-vertex graph $G$ with $\delta(G) \ge (n + 2d)/2 - 1$ that is
$\beta$-far from being bipartite is $d$-rigid. -/
theorem isRigidGraph_of_isBetaFarBipartite {β : ℝ} (hβ : 0 < β) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ},
        n₀ ≤ Fintype.card V →
        1 ≤ d →
        (d : ℝ) ≤ c * (Fintype.card V : ℝ) / Real.log (Fintype.card V) →
        ((Fintype.card V : ℝ) + 2 * (d : ℝ)) / 2 - 1 ≤ (G.minDegree : ℝ) →
        IsBetaFarBipartite G β →
        G.IsRigidGraph d := by
  obtain ⟨δ, hδ, α, hα, n₁, _, htriple⟩ := exists_superRegular_triple_of_isBetaFarBipartite hβ
  obtain ⟨c', hc', hpart_tri⟩ := admitsStrongRigidPartition_of_superRegular_triple hδ
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let c : ℝ := min (α * c') (α * Real.log 2 / 2)
  have hc : 0 < c := lt_min (mul_pos hα hc') (by positivity)
  let n₀ : ℕ := max (max n₁ 2) ⌈2 / α⌉₊
  have hn₀_ge2 : 2 ≤ n₀ := (le_max_right n₁ 2).trans (le_max_left _ _)
  refine ⟨c, hc, n₀, hn₀_ge2, fun {V} _ _ G _ {d} hn₀ hd1 hd_le hmin hfar ↦ ?_⟩
  let n := Fintype.card V
  have hn₁ : n₁ ≤ n := ((le_max_left n₁ 2).trans (le_max_left _ _)).trans hn₀
  have hn2 : 2 ≤ n := hn₀_ge2.trans hn₀
  have hn_ceil : ⌈2 / α⌉₊ ≤ n := (le_max_right _ _).trans hn₀
  have h2_le_αn : 2 ≤ α * (n : ℝ) := by
    have hdiv : 2 / α ≤ (n : ℝ) := Nat.ceil_le.mp hn_ceil
    linarith [(div_le_iff₀ hα).mp hdiv]
  have hedges_ge : (n : ℝ) ^ 2 / 4 ≤ (G.edgeFinset.card : ℝ) := by
    have hd_real : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
    have hmin_half : (n : ℝ) / 2 ≤ (G.minDegree : ℝ) := by
      change ((n : ℝ) + 2 * (d : ℝ)) / 2 - 1 ≤ (G.minDegree : ℝ) at hmin
      linarith
    have hsum_deg : (n : ℝ) * ((n : ℝ) / 2) ≤ ∑ v : V, (G.degree v : ℝ) := by
      calc (n : ℝ) * ((n : ℝ) / 2)
          = ∑ _v : V, ((n : ℝ) / 2) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n]
        _ ≤ ∑ v : V, (G.degree v : ℝ) := Finset.sum_le_sum fun v _ ↦
            hmin_half.trans (Nat.cast_le.mpr (G.minDegree_le_degree v))
    have h2edges : 2 * (G.edgeFinset.card : ℝ) = ∑ v : V, (G.degree v : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges.symm
    linarith [show (n : ℝ) * ((n : ℝ) / 2) = (n : ℝ) ^ 2 / 2 by ring]
  obtain ⟨A₁, A₂, A₃, G'', _, hG''_le, hd12, hd13, hd23, hc12, hc23, hA₁_ge, hs12, hs13, hs23⟩ :=
    htriple G hn₁ hedges_ge hfar
  let N := A₁.card
  have hA₂_card : A₂.card = N := hc12.symm
  have hA₃_card : A₃.card = N := (hc12.trans hc23).symm
  have hN_ge2 : 2 ≤ N := by
    have hreal : (2 : ℝ) ≤ (N : ℝ) := h2_le_αn.trans hA₁_ge
    exact_mod_cast hreal
  have hN_le_n : N ≤ n := Finset.card_le_univ A₁
  let S : Finset V := A₁ ∪ A₂ ∪ A₃
  have hS_card : S.card = 3 * N := by
    have hd12_3 : Disjoint (A₁ ∪ A₂) A₃ := Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩
    rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12,
      hA₂_card, hA₃_card]
    ring
  have hA₁S : A₁ ⊆ S := Finset.subset_union_left.trans Finset.subset_union_left
  have hA₂S : A₂ ⊆ S := Finset.subset_union_right.trans Finset.subset_union_left
  have hA₃S : A₃ ⊆ S := Finset.subset_union_right
  let A_sub : Fin 3 → Finset ↥(S : Set V) := fun i ↦
    if i = 0 then subsetOnSub S A₁ else if i = 1 then subsetOnSub S A₂ else subsetOnSub S A₃
  have hA_sub_col : IsVertexColoring A_sub := by
    refine ⟨fun i j hij ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact Finset.disjoint_left.mpr fun _ hu1 hu2 ↦
          Finset.disjoint_left.mp hd12 (mem_subsetOnSub.mp hu1) (mem_subsetOnSub.mp hu2)
      · exact Finset.disjoint_left.mpr fun _ hu1 hu3 ↦
          Finset.disjoint_left.mp hd13 (mem_subsetOnSub.mp hu1) (mem_subsetOnSub.mp hu3)
      · exact Finset.disjoint_left.mpr fun _ hu2 hu1 ↦
          Finset.disjoint_left.mp hd12.symm (mem_subsetOnSub.mp hu2) (mem_subsetOnSub.mp hu1)
      · exact (hij rfl).elim
      · exact Finset.disjoint_left.mpr fun _ hu2 hu3 ↦
          Finset.disjoint_left.mp hd23 (mem_subsetOnSub.mp hu2) (mem_subsetOnSub.mp hu3)
      · exact Finset.disjoint_left.mpr fun _ hu3 hu1 ↦
          Finset.disjoint_left.mp hd13.symm (mem_subsetOnSub.mp hu3) (mem_subsetOnSub.mp hu1)
      · exact Finset.disjoint_left.mpr fun _ hu3 hu2 ↦
          Finset.disjoint_left.mp hd23.symm (mem_subsetOnSub.mp hu3) (mem_subsetOnSub.mp hu2)
      · exact (hij rfl).elim
    · ext u
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      rcases Finset.mem_union.mp (Finset.mem_coe.mp u.2) with hu12 | hu3
      · rcases Finset.mem_union.mp hu12 with hu1 | hu2
        · exact ⟨0, mem_subsetOnSub.mpr hu1⟩
        · exact ⟨1, mem_subsetOnSub.mpr hu2⟩
      · exact ⟨2, mem_subsetOnSub.mpr hu3⟩
  have hA_sub_card : ∀ i : Fin 3, (A_sub i).card = N := fun i ↦ by
    fin_cases i
    · exact card_subsetOnSub hA₁S
    · exact (card_subsetOnSub hA₂S).trans hA₂_card
    · exact (card_subsetOnSub hA₃S).trans hA₃_card
  have hA_sub_super : ∀ i j : Fin 3, i < j →
      IsEpsDeltaSuperRegular (G''.induce (S : Set V)) δ (2 * δ) (A_sub i) (A_sub j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (lt_irrefl _ hij).elim
    · exact isEpsDeltaSuperRegular_induce hA₁S hA₂S hs12
    · exact isEpsDeltaSuperRegular_induce hA₁S hA₃S hs13
    · exact (not_lt_of_gt (by decide : (0 : Fin 3) < 1) hij).elim
    · exact (lt_irrefl _ hij).elim
    · exact isEpsDeltaSuperRegular_induce hA₂S hA₃S hs23
    · exact (not_lt_of_gt (by decide : (0 : Fin 3) < 2) hij).elim
    · exact (not_lt_of_gt (by decide : (1 : Fin 3) < 2) hij).elim
    · exact (lt_irrefl _ hij).elim
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlog_N_le_n : Real.log (N : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) (Nat.cast_le.mpr hN_le_n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := hlogN_pos.trans_le hlog_N_le_n
  have hd_le_N : (d : ℝ) ≤ c' * (N : ℝ) / Real.log (N : ℝ) := by
    have hc_le : c ≤ α * c' := min_le_left _ _
    have hnum : c * (n : ℝ) ≤ c' * (N : ℝ) := by
      calc c * (n : ℝ)
          ≤ (α * c') * (n : ℝ) := mul_le_mul_of_nonneg_right hc_le (Nat.cast_nonneg n)
        _ = c' * (α * (n : ℝ)) := by ring
        _ ≤ c' * (N : ℝ) := mul_le_mul_of_nonneg_left hA₁_ge hc'.le
    calc (d : ℝ)
        ≤ c * (n : ℝ) / Real.log (n : ℝ) := hd_le
      _ ≤ (c' * (N : ℝ)) / Real.log (n : ℝ) :=
          div_le_div_of_nonneg_right hnum hlogn_pos.le
      _ ≤ c' * (N : ℝ) / Real.log (N : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hlogN_pos hlog_N_le_n
  have h2d_le_N : 2 * d ≤ N := by
    have hc_le2 : c ≤ α * Real.log 2 / 2 := min_le_right _ _
    have hlog2_le_n : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (Nat.cast_le.mpr hn2)
    have hd_half : (d : ℝ) ≤ (N : ℝ) / 2 := by
      calc (d : ℝ)
          ≤ c * (n : ℝ) / Real.log (n : ℝ) := hd_le
        _ ≤ ((α * Real.log 2 / 2) * (n : ℝ)) / Real.log (n : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hc_le2 (Nat.cast_nonneg n)) hlogn_pos.le
        _ ≤ ((α * Real.log 2 / 2) * (n : ℝ)) / Real.log 2 :=
            div_le_div_of_nonneg_left (by positivity) hlog2_pos hlog2_le_n
        _ = (α * (n : ℝ)) / 2 := by field_simp [hlog2_pos.ne']
        _ ≤ (N : ℝ) / 2 := div_le_div_of_nonneg_right hA₁_ge (by norm_num)
    have h2d_real : (2 * d : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast h2d_real
  have hH''_part : AdmitsStrongRigidPartition (G''.induce (S : Set V)) d :=
    hpart_tri (G''.induce (S : Set V)) hN_ge2 hd1 hd_le_N hA_sub_col hA_sub_card hA_sub_super
  have hS_fintype_card : Fintype.card ↥(S : Set V) = 3 * N := by
    rw [← Finset.card_univ]
    have huniv : (Finset.univ : Finset ↥(S : Set V)) = subsetOnSub S S := by
      ext u
      exact ⟨fun _ ↦ mem_subsetOnSub.mpr (Finset.mem_coe.mp u.2), fun _ ↦ Finset.mem_univ u⟩
    rw [huniv, card_subsetOnSub Subset.rfl, hS_card]
  have hH''_rig : (G''.induce (S : Set V)).IsRigidGraph d :=
    isRigidGraph_of_admitsStrongRigidPartition (by rw [hS_fintype_card]; omega) hH''_part
  have hS_rig : (G.induce (S : Set V)).IsRigidGraph d :=
    SimpleGraph.IsRigidGraph.mono
      (show G''.induce (S : Set V) ≤ G.induce (S : Set V) from fun _ _ huv ↦ hG''_le huv)
      hH''_rig
  have hind : ∀ (k : ℕ) (A : Finset V), n - A.card = k → 2 * d ≤ A.card →
      (G.induce (A : Set V)).IsRigidGraph d → (G.induce (Set.univ : Set V)).IsRigidGraph d := by
    intro k
    induction k with
    | zero =>
      intro A hk _ hArig
      have hAle : A.card ≤ n := Finset.card_le_univ A
      have hAuniv : A = Finset.univ := Finset.eq_univ_of_card A (by omega)
      rwa [hAuniv, Finset.coe_univ] at hArig
    | succ k ih =>
      intro A hk hA_ge hArig
      have hA_lt : A.card < n := by omega
      obtain ⟨x, hxB, hx_deg⟩ := exists_degreeIn_ge_of_minDegree_ge G hmin hA_ge hA_lt
      have hx_notA : x ∉ A := (Finset.mem_sdiff.mp hxB).2
      have hins_rig := isRigidGraph_induce_insert_of_degreeIn_ge G hArig hx_notA hx_deg
      have hins_card : (insert x A).card = A.card + 1 := Finset.card_insert_of_notMem hx_notA
      exact ih (insert x A) (by omega) (by omega) hins_rig
  have huniv_rig : (G.induce (Set.univ : Set V)).IsRigidGraph d :=
    hind (n - S.card) S rfl (by omega) hS_rig
  let φ : G.induce (Set.univ : Set V) ≃g G :=
    { toEquiv := Equiv.Set.univ V, map_rel_iff' := Iff.rfl }
  exact (φ.isRigidGraph_iff d).mp huniv_rig

end FarFromBipartiteRigidity

end Papers.arxiv_2412_14364
