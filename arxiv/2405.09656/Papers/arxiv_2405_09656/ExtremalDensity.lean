module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cooper, Gabrielle Tauscheck,
   "Distance Critical Graphs", arXiv:2405.09656, https://arxiv.org/abs/2405.09656, DOI:
   https://doi.org/10.1007/s00373-025-02943-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Papers.arxiv_2405_09656.GammaConstruction

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2405_09656.Products

/-!
# Extremal Clique Number, Universal Induced Embedding, and Edge Density Bounds

This module formalizes Theorems `\label{thm:clique_density}`, and
`\label{thm:edge-density}` (`main.tex`, lines 614–653) of Joshua Cooper and Gabrielle Tauscheck,
*Distance Critical Graphs* (`arXiv:2405.09656`), under standard Lean axioms.

## Main declarations

* `IsDistanceCritical.two_mul_card_clique_le`,
  `IsDistanceCritical.sqrt_two_mul_card_clique_add_one_sub_one_le`,
  `IsDistanceCritical.two_mul_cliqueNum_le`,
  `IsDistanceCritical.sqrt_two_mul_cliqueNum_add_one_sub_one_le`: Upper bounds on clique size and
  clique number in any finite distance critical graph.
* `maxCliqueNumDC`, `isGreatest_maxCliqueNumDC`, `isTheta_sub_maxCliqueNumDC`: Theorem
  `\label{thm:clique_density}`, among distance critical graphs on $n$ vertices,
  $n - \max_G \omega(G) = \Theta(\sqrt{n})$.
* `gammaPrimeEmbedding`, `isIndContained_gammaPrimeGraph`,
  `exists_gammaPrime_isDistanceCritical_embedding`, `exists_isDistanceCritical_isIndContained`:
  Theorem `\label{thm:embed_any_G}`, every graph is an induced subgraph of some distance critical
  graph.
* `graphEdgeDensity`, `IsDistanceCritical.card_le_card_edgeFinset_compl`,
  `IsDistanceCritical.card_edgeFinset_add_card_le_choose_two`,
  `IsDistanceCritical.graphEdgeDensity_le_one_sub`: Non-edge lower bound $|E(G^c)| \ge |V(G)|$ and
  edge density upper bound $d(G) \le 1 - \frac{2}{|V(G)| - 1}$.
* `maxEdgeDensityDC`, `isGreatest_maxEdgeDensityDC`, `isBigO_inv_one_sub_maxEdgeDensityDC`,
  `isBigO_one_sub_maxEdgeDensityDC_inv_sqrt`, `edge_density_bounds_maxEdgeDensityDC`: Theorem
  `\label{thm:edge-density}`, maximum edge density lies between $1 - O(1/\sqrt{n})$ and
  $1 - \Omega(1/n)$.

## Source correspondence

* `main.tex` (`\label{sec:extremal}`, lines 614–653):
  - Theorem `\label{thm:clique_density}` (lines 614–632):
    `IsDistanceCritical.two_mul_card_clique_le`,
    `IsDistanceCritical.sqrt_two_mul_card_clique_add_one_sub_one_le`,
    `IsDistanceCritical.sqrt_two_mul_cliqueNum_add_one_sub_one_le`,
    `maxCliqueNumDC`, `isGreatest_maxCliqueNumDC`, `isTheta_sub_maxCliqueNumDC`.
  - Theorem `\label{thm:embed_any_G}` (lines 636–642): `gammaPrimeEmbedding`,
    `isIndContained_gammaPrimeGraph`, `exists_gammaPrime_isDistanceCritical_embedding`,
    `exists_isDistanceCritical_isIndContained`.
  - Theorem `\label{thm:edge-density}` (lines 646–652): `graphEdgeDensity`,
    `IsDistanceCritical.card_le_card_edgeFinset_compl`,
    `IsDistanceCritical.graphEdgeDensity_le_one_sub`, `maxEdgeDensityDC`,
    `isGreatest_maxEdgeDensityDC`, `isBigO_inv_one_sub_maxEdgeDensityDC`,
    `isBigO_one_sub_maxEdgeDensityDC_inv_sqrt`, `edge_density_bounds_maxEdgeDensityDC`.

## Formalization Notes

None.
-/

public section

open SimpleGraph
open scoped Asymptotics

namespace Papers.arxiv_2405_09656

universe u

private lemma two_mul_choose_two_add (m : ℕ) : 2 * m.choose 2 + m = m * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

private lemma two_mul_cast_choose_two (m : ℕ) :
    2 * (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
  have h : (2 * m.choose 2 + m : ℝ) = ((m * m : ℕ) : ℝ) := by
    exact_mod_cast two_mul_choose_two_add m
  push_cast at h
  linarith


section CliqueDensity

/-- In any finite distance critical graph $G$, every clique $K$ satisfies
$2 |K| \le (|V(G)| - |K|)(|V(G)| - |K| + 1)$. -/
theorem IsDistanceCritical.two_mul_card_clique_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hdc : IsDistanceCritical G) {K : Finset V} (hK : G.IsClique (K : Set V)) :
    2 * K.card ≤ (Fintype.card V - K.card) * (Fintype.card V - K.card + 1) := by
  classical
  have hall : ∀ v : V, ∃ a b : V, IsDeterminingPair G v a b := fun v ↦
    (hasDeterminingPair_def G v).mp (isDistanceCritical_iff_forall_hasDeterminingPair.mp hdc v)
  choose a b hab using hall
  have hnot_both : ∀ v ∈ K, ¬(a v ∈ K ∧ b v ∈ K) := by
    rintro v _ ⟨haK, hbK⟩
    exact (hab v).not_adj (hK haK hbK (hab v).ne)
  let D : Finset V := K.filter fun v ↦ a v ∈ K ∨ b v ∈ K
  let E : Finset V := K \ D
  have hDE : D.card + E.card = K.card := by
    rw [add_comm]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ K)
  let R : Finset V := Finset.univ \ K
  have hR_card : R.card = Fintype.card V - K.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ K), Finset.card_univ]
  let xOf : V → V := fun v ↦ if a v ∈ K then a v else b v
  let yOf : V → V := fun v ↦ if a v ∈ K then b v else a v
  have hD_spec : ∀ v ∈ D, xOf v ∈ K ∧ yOf v ∈ R ∧ IsDeterminingPair G v (xOf v) (yOf v) := by
    intro v hv
    simp only [D, Finset.mem_filter] at hv
    rcases hv with ⟨hvK, hor⟩
    have hnb := hnot_both v hvK
    by_cases ha : a v ∈ K
    · have hb : b v ∉ K := fun hb ↦ hnb ⟨ha, hb⟩
      exact ⟨by simp [xOf, ha], by simp [yOf, R, ha, hb], by simpa [xOf, yOf, ha] using hab v⟩
    · have hb : b v ∈ K := hor.resolve_left ha
      exact ⟨by simp [xOf, ha, hb], by simp [yOf, R, ha],
        by simpa [xOf, yOf, ha] using (hab v).symm⟩
  have hD_le : D.card ≤ R.card := by
    refine Finset.card_le_card_of_injOn yOf (fun v hv ↦ (hD_spec v hv).2.1) ?_
    intro v hv w hw hy_eq
    have hv' := hD_spec v hv
    have hw' := hD_spec w hw
    have hwK : w ∈ K := (Finset.mem_filter.mp hw).1
    have hwy : G.Adj w (yOf v) := hy_eq ▸ hw'.2.2.adj_right
    have hw_ne_x : w ≠ xOf v := fun hwx ↦ hv'.2.2.not_adj (hwx ▸ hwy)
    have hwx : G.Adj w (xOf v) := hK hwK hv'.1 hw_ne_x
    exact (hv'.2.2.eq_of_adj hwx hwy).symm
  let pairSet : V → Finset V := fun v ↦ {a v, b v}
  have hE_maps : ∀ v ∈ E, pairSet v ∈ R.powersetCard 2 := by
    intro v hv
    simp only [E, D, Finset.mem_sdiff, Finset.mem_filter] at hv
    have hnor : ¬(a v ∈ K ∨ b v ∈ K) := fun hor ↦ hv.2 ⟨hv.1, hor⟩
    push Not at hnor
    rw [Finset.mem_powersetCard]
    refine ⟨?_, Finset.card_pair (hab v).ne⟩
    intro u hu
    simp only [pairSet, Finset.mem_insert, Finset.mem_singleton] at hu
    simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and]
    rcases hu with rfl | rfl
    · exact hnor.1
    · exact hnor.2
  have hE_le : E.card ≤ R.card.choose 2 := by
    rw [← Finset.card_powersetCard 2 R]
    refine Finset.card_le_card_of_injOn pairSet hE_maps ?_
    intro v _ w _ hp_eq
    have hav_mem : a v ∈ pairSet w := hp_eq ▸ Finset.mem_insert_self (a v) {b v}
    have hbv_mem : b v ∈ pairSet w :=
      hp_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self (b v))
    simp only [pairSet, Finset.mem_insert, Finset.mem_singleton] at hav_mem hbv_mem
    have hwa : G.Adj w (a v) := by
      rcases hav_mem with h1 | h1 <;> rw [h1]
      · exact (hab w).adj_left
      · exact (hab w).adj_right
    have hwb : G.Adj w (b v) := by
      rcases hbv_mem with h2 | h2 <;> rw [h2]
      · exact (hab w).adj_left
      · exact (hab w).adj_right
    exact ((hab v).eq_of_adj hwa hwb).symm
  have hR_choose := two_mul_choose_two_add R.card
  rw [← hR_card, ← hDE]
  nlinarith

/-- In any finite distance critical graph $G$, every clique $K$ satisfies
$\sqrt{2 |K| + 1} - 1 \le |V(G)| - |K|$. -/
theorem IsDistanceCritical.sqrt_two_mul_card_clique_add_one_sub_one_le
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hdc : IsDistanceCritical G)
    {K : Finset V} (hK : G.IsClique (K : Set V)) :
    Real.sqrt (2 * (K.card : ℝ) + 1) - 1 ≤ (Fintype.card V : ℝ) - (K.card : ℝ) := by
  have hnat := hdc.two_mul_card_clique_le hK
  have hcard_le : K.card ≤ Fintype.card V := Finset.card_le_univ K
  set r : ℕ := Fintype.card V - K.card
  have hr_eq : (r : ℝ) = (Fintype.card V : ℝ) - (K.card : ℝ) := Nat.cast_sub hcard_le
  have hreal : 2 * (K.card : ℝ) ≤ (r : ℝ) * ((r : ℝ) + 1) := by exact_mod_cast hnat
  have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hsq : 2 * (K.card : ℝ) + 1 ≤ ((r : ℝ) + 1) ^ 2 := by nlinarith
  have hsqrt : Real.sqrt (2 * (K.card : ℝ) + 1) ≤ (r : ℝ) + 1 := by
    calc
      Real.sqrt (2 * (K.card : ℝ) + 1) ≤ Real.sqrt (((r : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (r : ℝ) + 1 := Real.sqrt_sq (by linarith)
  linarith

/-- In any finite distance critical graph $G$, the clique number $\omega(G)$ satisfies
$2 \omega(G) \le (|V(G)| - \omega(G))(|V(G)| - \omega(G) + 1)$. -/
theorem IsDistanceCritical.two_mul_cliqueNum_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hdc : IsDistanceCritical G) :
    2 * G.cliqueNum ≤ (Fintype.card V - G.cliqueNum) * (Fintype.card V - G.cliqueNum + 1) := by
  obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
  rw [← hK.card_eq]
  exact hdc.two_mul_card_clique_le hK.isClique

/-- In any finite distance critical graph $G$, the clique number $\omega(G)$ satisfies
$\sqrt{2 \omega(G) + 1} - 1 \le |V(G)| - \omega(G)$. -/
theorem IsDistanceCritical.sqrt_two_mul_cliqueNum_add_one_sub_one_le
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hdc : IsDistanceCritical G) :
    Real.sqrt (2 * (G.cliqueNum : ℝ) + 1) - 1 ≤ (Fintype.card V : ℝ) - (G.cliqueNum : ℝ) := by
  obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
  rw [← hK.card_eq]
  exact hdc.sqrt_two_mul_card_clique_add_one_sub_one_le hK.isClique

/-- Maximum clique number $\max_G \omega(G)$ over all distance critical simple graphs $G$ on
$\mathrm{Fin}\,n$. -/
noncomputable def maxCliqueNumDC (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ G : SimpleGraph (Fin n), IsDistanceCritical G ∧ G.cliqueNum = k}

theorem maxCliqueNumDC_def (n : ℕ) :
    maxCliqueNumDC n =
      sSup {k : ℕ | ∃ G : SimpleGraph (Fin n), IsDistanceCritical G ∧ G.cliqueNum = k} :=
  id rfl

/-- For every $n \ge 5$, `maxCliqueNumDC n` is the greatest element of the set of clique numbers
of distance critical graphs on $\mathrm{Fin}\,n$. -/
theorem isGreatest_maxCliqueNumDC {n : ℕ} (hn : 5 ≤ n) :
    IsGreatest {k : ℕ | ∃ G : SimpleGraph (Fin n), IsDistanceCritical G ∧ G.cliqueNum = k}
      (maxCliqueNumDC n) := by
  let S : Set (SimpleGraph (Fin n)) := {G | IsDistanceCritical G}
  have hne : (SimpleGraph.cliqueNum '' S).Nonempty :=
    ⟨(cycleGraph n).cliqueNum, cycleGraph n, isDistanceCritical_cycleGraph hn, rfl⟩
  have hfin : (SimpleGraph.cliqueNum '' S).Finite := (Set.toFinite S).image _
  exact hne.isGreatest_csSup hfin

/-- For every $n \ge 5$, $\sqrt{n} \le 2 (n - \mathrm{maxCliqueNumDC}(n))$. -/
theorem sqrt_le_two_mul_sub_maxCliqueNumDC {n : ℕ} (hn : 5 ≤ n) :
    Real.sqrt n ≤ 2 * ((n : ℝ) - (maxCliqueNumDC n : ℝ)) := by
  obtain ⟨⟨G, hdc, hG_eq⟩, _⟩ := isGreatest_maxCliqueNumDC hn
  rw [← hG_eq]
  have hclique_le : G.cliqueNum ≤ n := by
    simpa [Nat.card_eq_fintype_card] using G.cliqueNum_le_natCard
  have hnat : 2 * G.cliqueNum ≤ (n - G.cliqueNum) * (n - G.cliqueNum + 1) := by
    simpa using hdc.two_mul_cliqueNum_le
  set r : ℝ := (n : ℝ) - (G.cliqueNum : ℝ)
  have hr_cast : ((n - G.cliqueNum : ℕ) : ℝ) = r := Nat.cast_sub hclique_le
  have hr_nonneg : 0 ≤ r := sub_nonneg.mpr (Nat.cast_le.mpr hclique_le)
  have hreal : 2 * (G.cliqueNum : ℝ) ≤ r * (r + 1) := by
    have h' : (2 * G.cliqueNum : ℝ) ≤ ((n - G.cliqueNum : ℕ) : ℝ) *
        (((n - G.cliqueNum : ℕ) : ℝ) + 1) := by exact_mod_cast hnat
    rwa [hr_cast] at h'
  have hquad : 2 * (n : ℝ) ≤ r ^ 2 + 3 * r := by
    have hm : (G.cliqueNum : ℝ) = (n : ℝ) - r := by ring
    nlinarith
  have hn_pos : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt_sq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (by linarith)
  have hsqrt_le_n : Real.sqrt n ≤ (n : ℝ) := by
    nlinarith [Real.sqrt_nonneg n]
  by_contra! hlt
  nlinarith [Real.sqrt_nonneg n]

private lemma dense_param_bounds {n : ℕ} (hn : 30 ≤ n) :
    let m := Nat.sqrt (2 * n) + 2
    3 ≤ m ∧ 3 * m ≤ n ∧ n - 3 * m ≤ m.choose 2 ∧ (m : ℝ) ≤ 3 * Real.sqrt n := by
  dsimp only
  set s := Nat.sqrt (2 * n)
  have hs_le : s * s ≤ 2 * n := Nat.sqrt_le (2 * n)
  have hs_gt : 2 * n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (2 * n)
  have hm3 : 3 ≤ s + 2 := by nlinarith
  have h3m_le_n : 3 * (s + 2) ≤ n := by
    by_cases hs8 : s ≤ 8
    · omega
    · nlinarith
  have hn_le_choose : n ≤ (s + 2).choose 2 := by
    have hc := two_mul_choose_two_add (s + 2)
    nlinarith
  have hk_le : n - 3 * (s + 2) ≤ (s + 2).choose 2 := (Nat.sub_le _ _).trans hn_le_choose
  have hm_real : ((s + 2 : ℕ) : ℝ) ≤ 3 * Real.sqrt n := by
    have hs_real : (s : ℝ) * (s : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hs_le
    have hn_real : (30 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsqrt_sq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (by linarith)
    have hsqrt_nonneg : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
    have hs_nonneg : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    have hs_le_2sqrt : (s : ℝ) ≤ 2 * Real.sqrt n := by nlinarith
    have h2_le_sqrt : (2 : ℝ) ≤ Real.sqrt n := by nlinarith
    push_cast
    linarith
  exact ⟨hm3, h3m_le_n, hk_le, hm_real⟩

private lemma exists_fin_isDistanceCritical_dense {n : ℕ} (hn : 30 ≤ n) :
    let m := Nat.sqrt (2 * n) + 2
    ∃ H : SimpleGraph (Fin n),
      IsDistanceCritical H ∧ n - 3 * m ≤ H.cliqueNum ∧
        ∀ [DecidableRel H.Adj], (n - 3 * m).choose 2 ≤ H.edgeFinset.card := by
  classical
  obtain ⟨hm3, h3m_le, hk_le, _⟩ := dense_param_bounds hn
  set m := Nat.sqrt (2 * n) + 2
  set k := n - 3 * m
  have hk_card : k ≤ Fintype.card (UpperTriPair m) := by rwa [card_upperTriPair]
  let pairOf : Fin k ↪ UpperTriPair m :=
    (Fin.castLEEmb hk_card).trans (Fintype.equivFin (UpperTriPair m)).symm.toEmbedding
  let H₀ := gammaPrimeGraph (⊤ : SimpleGraph (Fin k)) m pairOf
  have hcard_eq : Fintype.card (GammaPrimeVertex (Fin k) m) = Fintype.card (Fin n) := by
    rw [card_gammaPrimeVertex, Fintype.card_fin, Fintype.card_fin]
    omega
  let e : GammaPrimeVertex (Fin k) m ≃ Fin n := Fintype.equivOfCardEq hcard_eq
  let H : SimpleGraph (Fin n) := H₀.comap e.symm
  let iso : H₀ ≃g H :=
    { toEquiv := e
      map_rel_iff' := by
        intro x y
        simp [H, SimpleGraph.comap_adj] }
  have hdc : IsDistanceCritical H :=
    (Iso.isDistanceCritical_iff iso).mpr (isDistanceCritical_gammaPrimeGraph ⊤ pairOf hm3)
  let embK : Fin k ↪ Fin n := Function.Embedding.inl.trans e.toEmbedding
  let sK : Finset (Fin n) := Finset.univ.map embK
  have hsK_clique : H.IsClique (sK : Set (Fin n)) := by
    intro x hx y hy hne
    simp only [Finset.mem_coe, sK, Finset.mem_map, Finset.mem_univ, true_and] at hx hy
    rcases hx with ⟨i, rfl⟩
    rcases hy with ⟨j, rfl⟩
    have hij : i ≠ j := fun h ↦ hne (congrArg embK h)
    simp [H, H₀, embK, SimpleGraph.comap_adj, hij]
  have hk_clique : k ≤ H.cliqueNum := by
    calc
      k = sK.card := by simp [sK]
      _ ≤ H.cliqueNum := hsK_clique.card_le_cliqueNum
  refine ⟨H, hdc, hk_clique, fun {inst} ↦ ?_⟩
  let toEdge : UpperTriPair k → Sym2 (Fin n) := fun p ↦ s(embK p.1.1, embK p.1.2)
  have hmaps : ∀ p ∈ (Finset.univ : Finset (UpperTriPair k)), toEdge p ∈ H.edgeFinset := by
    intro p _
    rw [mem_edgeFinset, mem_edgeSet]
    have hij : p.1.1 ≠ p.1.2 := ne_of_lt p.2
    simp [H, H₀, embK, SimpleGraph.comap_adj, hij]
  have hinj :
      Set.InjOn toEdge ((Finset.univ : Finset (UpperTriPair k)) : Set (UpperTriPair k)) := by
    intro p₁ _ p₂ _ heq
    simp only [toEdge, Sym2.eq_iff, embK.injective.eq_iff] at heq
    have h₁ : p₁.1.1 < p₁.1.2 := p₁.2
    have h₂ : p₂.1.1 < p₂.1.2 := p₂.2
    apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
    · rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp only [Fin.ext_iff] at ha hb <;> omega
    · rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp only [Fin.ext_iff] at ha hb <;> omega
  calc
    k.choose 2 = Fintype.card (UpperTriPair k) := (card_upperTriPair k).symm
    _ = (Finset.univ : Finset (UpperTriPair k)).card := Finset.card_univ.symm
    _ ≤ H.edgeFinset.card := Finset.card_le_card_of_injOn toEdge hmaps hinj

/-- For every $n \ge 30$, $n - \mathrm{maxCliqueNumDC}(n) \le 9 \sqrt{n}$. -/
theorem sub_maxCliqueNumDC_le_nine_mul_sqrt {n : ℕ} (hn : 30 ≤ n) :
    (n : ℝ) - (maxCliqueNumDC n : ℝ) ≤ 9 * Real.sqrt n := by
  obtain ⟨_, h3m_le, _, hm_real⟩ := dense_param_bounds hn
  obtain ⟨H, hdc, hk_le, _⟩ := exists_fin_isDistanceCritical_dense hn
  set m := Nat.sqrt (2 * n) + 2
  have hle_max : H.cliqueNum ≤ maxCliqueNumDC n :=
    (isGreatest_maxCliqueNumDC (by omega : 5 ≤ n)).2 ⟨H, hdc, rfl⟩
  have hn_sub : n - 3 * m ≤ maxCliqueNumDC n := hk_le.trans hle_max
  have hcast : (n : ℝ) - 3 * (m : ℝ) ≤ (maxCliqueNumDC n : ℝ) := by
    have h1 : ((n - 3 * m : ℕ) : ℝ) ≤ (maxCliqueNumDC n : ℝ) := by exact_mod_cast hn_sub
    rwa [Nat.cast_sub h3m_le, Nat.cast_mul, Nat.cast_ofNat] at h1
  linarith

/-- Among distance critical graphs on $n$ vertices, the gap $n - \max_G \omega(G)$ between $n$ and
the maximum possible clique number is $\Theta(\sqrt{n})$ as $n \to \infty$. -/
theorem isTheta_sub_maxCliqueNumDC :
    (fun n : ℕ ↦ (n : ℝ) - (maxCliqueNumDC n : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt n) := by
  have hmax_le : ∀ n : ℕ, 5 ≤ n → maxCliqueNumDC n ≤ n := by
    intro n hn
    obtain ⟨⟨G, _, hG⟩, _⟩ := isGreatest_maxCliqueNumDC hn
    rw [← hG]
    simpa [Nat.card_eq_fintype_card] using G.cliqueNum_le_natCard
  refine ⟨?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound 9 ?_
    rw [Filter.eventually_atTop]
    refine ⟨30, fun n hn ↦ ?_⟩
    have hnonneg : 0 ≤ (n : ℝ) - (maxCliqueNumDC n : ℝ) :=
      sub_nonneg.mpr (Nat.cast_le.mpr (hmax_le n (by omega)))
    rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (Real.sqrt_nonneg n)]
    exact sub_maxCliqueNumDC_le_nine_mul_sqrt hn
  · refine Asymptotics.IsBigO.of_bound 2 ?_
    rw [Filter.eventually_atTop]
    refine ⟨5, fun n hn ↦ ?_⟩
    have hnonneg : 0 ≤ (n : ℝ) - (maxCliqueNumDC n : ℝ) :=
      sub_nonneg.mpr (Nat.cast_le.mpr (hmax_le n hn))
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg n), Real.norm_of_nonneg hnonneg]
    exact sqrt_le_two_mul_sub_maxCliqueNumDC hn

end CliqueDensity

section InducedSubgraphEmbedding

/-- Canonical induced subgraph embedding $v \mapsto \mathrm{inl}(v)$ of $G$ into $\Gamma'_m(G)$. -/
def gammaPrimeEmbedding {V : Type*} (G : SimpleGraph V) (m : ℕ)
    (pairOf : V ↪ UpperTriPair m) : G ↪g gammaPrimeGraph G m pairOf where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := gammaPrimeGraph_adj_inl_inl

@[simp]
theorem gammaPrimeEmbedding_apply {V : Type*} (G : SimpleGraph V) (m : ℕ)
    (pairOf : V ↪ UpperTriPair m) (v : V) :
    gammaPrimeEmbedding G m pairOf v = .inl v := by
  rfl

/-- Every graph $G$ equipped with an injection `pairOf` into strictly ordered pairs of
$\mathrm{Fin}\,m$ is an induced subgraph of $\Gamma'_m(G)$. -/
theorem isIndContained_gammaPrimeGraph {V : Type*} (G : SimpleGraph V) (m : ℕ)
    (pairOf : V ↪ UpperTriPair m) : G ⊴ gammaPrimeGraph G m pairOf :=
  (gammaPrimeEmbedding G m pairOf).isIndContained

/-- Every finite simple graph $G$ embeds as an induced subgraph into a distance critical graph of
the form $\Gamma'_m(G)$ with $m \ge 3$ and $|V(\Gamma'_m(G))| = |V(G)| + 3m$. -/
theorem exists_gammaPrime_isDistanceCritical_embedding {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    ∃ (m : ℕ) (pairOf : V ↪ UpperTriPair m),
      3 ≤ m ∧ IsDistanceCritical (gammaPrimeGraph G m pairOf) ∧
        Nonempty (G ↪g gammaPrimeGraph G m pairOf) := by
  let _ := Fintype.ofFinite V
  let m : ℕ := Nat.sqrt (2 * Fintype.card V) + 3
  have hm3 : 3 ≤ m := by omega
  have hcard_le : Fintype.card V ≤ Fintype.card (UpperTriPair m) := by
    rw [card_upperTriPair]
    have hs := Nat.lt_succ_sqrt (2 * Fintype.card V)
    have hc := two_mul_choose_two_add m
    dsimp [m] at hc ⊢
    nlinarith
  let pairOf : V ↪ UpperTriPair m :=
    (Fintype.equivFin V).toEmbedding.trans
      ((Fin.castLEEmb hcard_le).trans (Fintype.equivFin (UpperTriPair m)).symm.toEmbedding)
  exact ⟨m, pairOf, hm3, isDistanceCritical_gammaPrimeGraph G pairOf hm3,
    ⟨gammaPrimeEmbedding G m pairOf⟩⟩

/-- Every simple graph $G$ (finite or infinite) is an induced subgraph of some distance critical
graph in the same universe. -/
theorem exists_isDistanceCritical_isIndContained {V : Type u} (G : SimpleGraph V) :
    ∃ (W : Type u) (H : SimpleGraph W), IsDistanceCritical H ∧ G ⊴ H := by
  let C5u : SimpleGraph (ULift.{u} (Fin 5)) := (cycleGraph 5).comap ULift.down
  let isoC5 : C5u ≃g cycleGraph 5 :=
    { toEquiv := Equiv.ulift
      map_rel_iff' := Iff.rfl }
  have hC5u : IsDistanceCritical C5u :=
    (Iso.isDistanceCritical_iff isoC5).mp (isDistanceCritical_cycleGraph (by decide : 5 ≤ 5))
  exact ⟨V × ULift.{u} (Fin 5), G □ C5u, hC5u.boxProd_right G,
    (SimpleGraph.boxProdLeft (G := G) (H := C5u) (ULift.up.{u} (0 : Fin 5))).isIndContained⟩

end InducedSubgraphEmbedding

section EdgeDensity

/-- Edge density $|E(G)| / \binom{|V(G)|}{2}$ of a finite simple graph $G$ as a real number. -/
noncomputable def graphEdgeDensity {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  (Nat.card G.edgeSet : ℝ) / ((Fintype.card V).choose 2 : ℝ)

theorem graphEdgeDensity_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    graphEdgeDensity G = (Nat.card G.edgeSet : ℝ) / ((Fintype.card V).choose 2 : ℝ) :=
  id rfl

@[simp]
theorem graphEdgeDensity_eq_card_edgeFinset_div {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphEdgeDensity G = (G.edgeFinset.card : ℝ) / ((Fintype.card V).choose 2 : ℝ) := by
  rw [graphEdgeDensity_def, Nat.card_eq_fintype_card, card_edgeSet]

/-- Every finite distance critical graph $G$ has at least $|V(G)|$ non-edges, i.e.,
$|V(G)| \le |E(G^c)|$. -/
theorem IsDistanceCritical.card_le_card_edgeFinset_compl {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdc : IsDistanceCritical G) :
    Fintype.card V ≤ Gᶜ.edgeFinset.card := by
  have hall : ∀ v : V, ∃ a b : V, IsDeterminingPair G v a b := fun v ↦
    (hasDeterminingPair_def G v).mp (isDistanceCritical_iff_forall_hasDeterminingPair.mp hdc v)
  choose a b hab using hall
  let f : V → Sym2 V := fun v ↦ s(a v, b v)
  have hmaps : ∀ v ∈ (Finset.univ : Finset V), f v ∈ Gᶜ.edgeFinset := by
    intro v _
    rw [mem_edgeFinset, mem_edgeSet, compl_adj]
    exact ⟨(hab v).ne, (hab v).not_adj⟩
  have hinj : Set.InjOn f ((Finset.univ : Finset V) : Set V) := by
    intro v _ w _ heq
    simp only [f, Sym2.eq_iff] at heq
    rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ((hab v).eq_of_adj
        (by rw [ha]; exact (hab w).adj_left) (by rw [hb]; exact (hab w).adj_right)).symm
    · exact ((hab v).eq_of_adj
        (by rw [ha]; exact (hab w).adj_right) (by rw [hb]; exact (hab w).adj_left)).symm
  simpa using Finset.card_le_card_of_injOn f hmaps hinj

/-- In every finite distance critical graph $G$, $|E(G)| + |V(G)| \le \binom{|V(G)|}{2}$. -/
theorem IsDistanceCritical.card_edgeFinset_add_card_le_choose_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdc : IsDistanceCritical G) :
    G.edgeFinset.card + Fintype.card V ≤ (Fintype.card V).choose 2 := by
  let _ : DecidableEq V := Classical.decEq V
  have hcompl := hdc.card_le_card_edgeFinset_compl
  have hdisj : Disjoint G.edgeFinset Gᶜ.edgeFinset :=
    disjoint_edgeFinset.mpr disjoint_compl_right
  have hsup_top : (G ⊔ Gᶜ).edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
    ext e
    induction e with
    | h x y =>
      simp only [mem_edgeFinset, mem_edgeSet, sup_adj, compl_adj, top_adj]
      exact ⟨fun h ↦ h.elim G.ne_of_adj And.left,
        fun hne ↦ if h : G.Adj x y then Or.inl h else Or.inr ⟨hne, h⟩⟩
  have htop : G.edgeFinset.card + Gᶜ.edgeFinset.card = (Fintype.card V).choose 2 := by
    rw [← Finset.card_union_of_disjoint hdisj, ← edgeFinset_sup, hsup_top,
      card_edgeFinset_top_eq_card_choose_two]
  omega

/-- Every finite distance critical graph $G$ on at least $2$ vertices has edge density at most
$1 - \frac{2}{|V(G)| - 1}$. -/
theorem IsDistanceCritical.graphEdgeDensity_le_one_sub {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hdc : IsDistanceCritical G) (hn : 2 ≤ Fintype.card V) :
    graphEdgeDensity G ≤ 1 - 2 / ((Fintype.card V : ℝ) - 1) := by
  classical
  rw [graphEdgeDensity_eq_card_edgeFinset_div]
  set n := Fintype.card V
  have hsum := hdc.card_edgeFinset_add_card_le_choose_two
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hchoose_real := two_mul_cast_choose_two n
  have hchoose_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by nlinarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hsum_real : (G.edgeFinset.card : ℝ) + (n : ℝ) ≤ (n.choose 2 : ℝ) := by
    exact_mod_cast hsum
  rw [div_le_iff₀ hchoose_pos]
  have hsub_mul : (1 - 2 / ((n : ℝ) - 1)) * (n.choose 2 : ℝ) = (n.choose 2 : ℝ) - (n : ℝ) := by
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := ne_of_gt hn1_pos
    have hc_eq : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by linarith
    rw [hc_eq]
    field_simp [hn1_ne]
  linarith

/-- Maximum edge density $\max_G d(G)$ over all distance critical simple graphs $G$ on
$\mathrm{Fin}\,n$. -/
noncomputable def maxEdgeDensityDC (n : ℕ) : ℝ :=
  sSup {d : ℝ | ∃ G : SimpleGraph (Fin n), IsDistanceCritical G ∧ graphEdgeDensity G = d}

theorem maxEdgeDensityDC_def (n : ℕ) :
    maxEdgeDensityDC n =
      sSup {d : ℝ | ∃ G : SimpleGraph (Fin n), IsDistanceCritical G ∧ graphEdgeDensity G = d} :=
  id rfl

/-- For every $n \ge 5$, `maxEdgeDensityDC n` is the greatest element of the set of edge densities
of distance critical graphs on $\mathrm{Fin}\,n$. -/
theorem isGreatest_maxEdgeDensityDC {n : ℕ} (hn : 5 ≤ n) :
    IsGreatest {d : ℝ | ∃ G : SimpleGraph (Fin n), IsDistanceCritical G ∧ graphEdgeDensity G = d}
      (maxEdgeDensityDC n) := by
  let S : Set (SimpleGraph (Fin n)) := {G | IsDistanceCritical G}
  have hne : (graphEdgeDensity '' S).Nonempty :=
    ⟨graphEdgeDensity (cycleGraph n), cycleGraph n, isDistanceCritical_cycleGraph hn, rfl⟩
  have hfin : (graphEdgeDensity '' S).Finite := (Set.toFinite S).image _
  exact hne.isGreatest_csSup hfin

/-- For every $n \ge 5$, the maximum edge density among distance critical graphs on $n$ vertices
satisfies $\mathrm{maxEdgeDensityDC}(n) \le 1 - \frac{2}{n - 1}$. -/
theorem maxEdgeDensityDC_le_one_sub {n : ℕ} (hn : 5 ≤ n) :
    maxEdgeDensityDC n ≤ 1 - 2 / ((n : ℝ) - 1) := by
  obtain ⟨⟨G, hdc, hG_eq⟩, _⟩ := isGreatest_maxEdgeDensityDC hn
  rw [← hG_eq]
  simpa using hdc.graphEdgeDensity_le_one_sub (by simpa using le_trans (by decide : 2 ≤ 5) hn)

/-- Lower bound on the edge-density deficit ($1 - \max_G d(G) = \Omega(1/n)$):
$1 / n = O(1 - \mathrm{maxEdgeDensityDC}(n))$ as $n \to \infty$. -/
theorem isBigO_inv_one_sub_maxEdgeDensityDC :
    (fun n : ℕ ↦ 1 / (n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ 1 - maxEdgeDensityDC n) := by
  refine Asymptotics.IsBigO.of_bound ((1 : ℝ) / 2) ?_
  rw [Filter.eventually_atTop]
  refine ⟨5, fun n hn ↦ ?_⟩
  have hn_real : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmax := maxEdgeDensityDC_le_one_sub hn
  have h2_le : 2 / (n : ℝ) ≤ 2 / ((n : ℝ) - 1) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have hdef_ge : 2 / (n : ℝ) ≤ 1 - maxEdgeDensityDC n := by linarith
  have hinv_nonneg : 0 ≤ 1 / (n : ℝ) := by positivity
  have h2_nonneg : 0 ≤ 2 / (n : ℝ) := by positivity
  have hdef_nonneg : 0 ≤ 1 - maxEdgeDensityDC n := by linarith
  have htwo_div : 2 / (n : ℝ) = 2 * (1 / (n : ℝ)) := by ring
  rw [Real.norm_of_nonneg hinv_nonneg, Real.norm_of_nonneg hdef_nonneg]
  linarith

/-- For every $n \ge 30$, $1 - \mathrm{maxEdgeDensityDC}(n) \le 36 / \sqrt{n}$. -/
theorem one_sub_maxEdgeDensityDC_le_mul_inv_sqrt {n : ℕ} (hn : 30 ≤ n) :
    1 - maxEdgeDensityDC n ≤ 36 * (1 / Real.sqrt n) := by
  classical
  obtain ⟨_, h3m_le, _, hm_real⟩ := dense_param_bounds hn
  obtain ⟨H, hdc, _, hk_edges⟩ := exists_fin_isDistanceCritical_dense hn
  set m := Nat.sqrt (2 * n) + 2
  set k := n - 3 * m
  have hle_max : graphEdgeDensity H ≤ maxEdgeDensityDC n :=
    (isGreatest_maxEdgeDensityDC (by omega : 5 ≤ n)).2 ⟨H, hdc, rfl⟩
  have hn_real : (30 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hchoose_n := two_mul_cast_choose_two n
  have hchoose_k := two_mul_cast_choose_two k
  have hchoose_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by nlinarith
  have hd_ge : (k.choose 2 : ℝ) / (n.choose 2 : ℝ) ≤ graphEdgeDensity H := by
    rw [graphEdgeDensity_eq_card_edgeFinset_div, Fintype.card_fin]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hk_edges) (le_of_lt hchoose_pos)
  have hdef_le : 1 - maxEdgeDensityDC n ≤
      ((n : ℝ) * ((n : ℝ) - 1) - (k : ℝ) * ((k : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    have hden_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
    have hfrac_eq : (k.choose 2 : ℝ) / (n.choose 2 : ℝ) =
        ((k : ℝ) * ((k : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
      have hn_eq : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by linarith
      have hk_eq : (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by linarith
      rw [hn_eq, hk_eq, div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have h1 : 1 - ((k : ℝ) * ((k : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1)) =
        ((n : ℝ) * ((n : ℝ) - 1) - (k : ℝ) * ((k : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
      rw [one_sub_div (ne_of_gt hden_pos)]
    linarith
  have hk_cast : (k : ℝ) = (n : ℝ) - 3 * (m : ℝ) := by
    dsimp [k]
    rw [Nat.cast_sub h3m_le, Nat.cast_mul, Nat.cast_ofNat]
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by linarith
  have hnum_le :
      (n : ℝ) * ((n : ℝ) - 1) - (k : ℝ) * ((k : ℝ) - 1) ≤ 6 * (m : ℝ) * (n : ℝ) := by
    have hid : (n : ℝ) * ((n : ℝ) - 1) - (k : ℝ) * ((k : ℝ) - 1) =
        ((n : ℝ) - (k : ℝ)) * ((n : ℝ) + (k : ℝ) - 1) := by ring
    rw [hid]
    have hnk : (n : ℝ) - (k : ℝ) = 3 * (m : ℝ) := by linarith
    rw [hnk]
    nlinarith
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_sq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (by linarith)
  have hden_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  have hbound : ((n : ℝ) * ((n : ℝ) - 1) - (k : ℝ) * ((k : ℝ) - 1)) /
      ((n : ℝ) * ((n : ℝ) - 1)) ≤ 36 / Real.sqrt n := by
    rw [div_le_div_iff₀ hden_pos hsqrt_pos]
    have hstep1 : ((n : ℝ) * ((n : ℝ) - 1) - (k : ℝ) * ((k : ℝ) - 1)) * Real.sqrt n ≤
        6 * (m : ℝ) * (n : ℝ) * Real.sqrt n :=
      mul_le_mul_of_nonneg_right hnum_le (le_of_lt hsqrt_pos)
    have h6m : 6 * (m : ℝ) ≤ 18 * Real.sqrt n := by linarith
    have hstep2 : 6 * (m : ℝ) * (n : ℝ) * Real.sqrt n ≤
        18 * Real.sqrt n * (n : ℝ) * Real.sqrt n :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h6m (Nat.cast_nonneg n)) (le_of_lt hsqrt_pos)
    have hstep3 : 18 * Real.sqrt n * (n : ℝ) * Real.sqrt n = 18 * (n : ℝ) ^ 2 := by
      calc
        18 * Real.sqrt n * (n : ℝ) * Real.sqrt n =
            18 * (n : ℝ) * (Real.sqrt n * Real.sqrt n) := by ring
        _ = 18 * (n : ℝ) ^ 2 := by rw [hsqrt_sq]; ring
    have hstep4 : 18 * (n : ℝ) ^ 2 ≤ 36 * ((n : ℝ) * ((n : ℝ) - 1)) := by nlinarith
    linarith
  calc
    1 - maxEdgeDensityDC n ≤
        ((n : ℝ) * ((n : ℝ) - 1) - (k : ℝ) * ((k : ℝ) - 1)) /
          ((n : ℝ) * ((n : ℝ) - 1)) := hdef_le
    _ ≤ 36 / Real.sqrt n := hbound
    _ = 36 * (1 / Real.sqrt n) := by ring

/-- Upper bound on the edge-density deficit ($\max_G d(G) \ge 1 - O(1/\sqrt{n})$):
$1 - \mathrm{maxEdgeDensityDC}(n) = O(1 / \sqrt{n})$ as $n \to \infty$. -/
theorem isBigO_one_sub_maxEdgeDensityDC_inv_sqrt :
    (fun n : ℕ ↦ 1 - maxEdgeDensityDC n) =O[Filter.atTop]
      (fun n : ℕ ↦ 1 / Real.sqrt n) := by
  refine Asymptotics.IsBigO.of_bound 36 ?_
  rw [Filter.eventually_atTop]
  refine ⟨30, fun n hn ↦ ?_⟩
  have hmax := maxEdgeDensityDC_le_one_sub (by omega : 5 ≤ n)
  have hn_real : (30 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2_pos : 0 ≤ 2 / ((n : ℝ) - 1) := div_nonneg (by norm_num) (by linarith)
  have hdef_nonneg : 0 ≤ 1 - maxEdgeDensityDC n := by linarith
  have hinv_nonneg : 0 ≤ 1 / Real.sqrt n := div_nonneg (by norm_num) (Real.sqrt_nonneg n)
  rw [Real.norm_of_nonneg hdef_nonneg, Real.norm_of_nonneg hinv_nonneg]
  exact one_sub_maxEdgeDensityDC_le_mul_inv_sqrt hn

/-- Among distance critical graphs on $n$ vertices, the maximum edge density
$\mathrm{maxEdgeDensityDC}(n)$ lies between $1 - O(1/\sqrt{n})$ and $1 - \Omega(1/n)$. -/
theorem edge_density_bounds_maxEdgeDensityDC :
    ((fun n : ℕ ↦ 1 - maxEdgeDensityDC n) =O[Filter.atTop]
      (fun n : ℕ ↦ 1 / Real.sqrt n)) ∧
    ((fun n : ℕ ↦ 1 / (n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ 1 - maxEdgeDensityDC n)) :=
  ⟨isBigO_one_sub_maxEdgeDensityDC_inv_sqrt, isBigO_inv_one_sub_maxEdgeDensityDC⟩

end EdgeDensity

end Papers.arxiv_2405_09656
