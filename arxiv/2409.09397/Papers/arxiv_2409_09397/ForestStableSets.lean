module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung Nguyen, Alex Scott, Paul Seymour,
   "Trees and near-linear stable sets", arXiv:2409.09397, https://arxiv.org/abs/2409.09397, DOI:
   https://doi.org/10.1007/s00493-025-00177-9. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ErdosHajnal.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Diam

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import PaperLib.Combinatorics.GirthRamseyTheory.ErdosGirthPower
import PaperLib.Combinatorics.HereditaryGraph.GyarfasSumner
import Papers.arxiv_2409_09397.DfsEnumeration
import Papers.arxiv_2409_09397.GraphLemmas
import Papers.arxiv_2409_09397.KeySparsification

/-!
# Near-Linear Stable Sets and Subpolynomial Colourings for Forest-Free Graphs

This module formalizes the main single-colour theorems of Sections 1–2 of Nguyen–Scott–Seymour,
*Trees and near-linear stable sets* (`arXiv:2409.09397`):

1. **Bounded-degree quantitative lower bound (`\label{sparsemainthm}` /
   `\label{sparsemainthmagain}`)**: iterating the global sparsification lemma
   (`exists_induce_sparse_of_isInducedSubgraphFree`) along $y_i = 2^{-x^i}$ with
   $x = (\log_2 d)^{1/q}$ shows that every $\{T, K_{k+1}\}$-free graph $G$ of maximum degree at
   most $d \ge 2$ satisfies $\alpha(G) \ge 2^{-b (\log_2 d)^{1 - 1/q}} |V(G)|$, where
   $q = (r - 1)(k - 1)$ and $T$ is a finite tree of radius at most $r \ge 2$.
2. **Quantitative global lower bound**: setting $d = |V(G)|$ yields
   $\alpha(G) \ge |V(G)|^{1 - b (\log_2 |V(G)|)^{-1/q}}$ for every $\{T, K_{k+1}\}$-free graph $G$
   with $|V(G)| \ge 2$.
3. **Forest near-linear stable sets and subpolynomial chromatic number**:
   embedding any finite forest $H$ as an induced subgraph of a finite tree yields
   $\alpha(G) \ge |V(G)|^{1 - o(1)}$ and $\chi(G) \le O(|V(G)|^{o(1)})$ (via recursive stable-set
   deletion) for all $\{H, K_{k+1}\}$-free graphs ($k \ge 1$).
4. **Sharpness for non-forests**: via Erdős's quantitative high-girth graphs, for every non-acyclic
   graph $H$ and $k \ge 2$ there is $\varepsilon > 0$ and arbitrarily large $\{H, K_{k+1}\}$-free
   graphs with $\alpha(G) \le |V(G)|^{1 - \varepsilon}$, refuting both the $|V(G)|^{1 - o(1)}$
   independence lower bound and any constant chromatic-number bound.

## Main declarations

- `Papers.arxiv_2409_09397.exists_sparse_indepNum_ge_of_isTree_of_radius_le`,
  `Papers.arxiv_2409_09397.exists_sparse_indepNum_ge_of_isTree_of_exists_eccent_le`
  (`\label{sparsemainthm}` / `\label{sparsemainthmagain}`)
- `Papers.arxiv_2409_09397.exists_indepNum_ge_rpow_of_isTree_of_radius_le`,
  `Papers.arxiv_2409_09397.exists_indepNum_ge_rpow_of_isTree_of_exists_eccent_le`
- `Papers.arxiv_2409_09397.exists_indepNum_ge_rpow_of_isAcyclic`,
  `Papers.arxiv_2409_09397.exists_const_mul_rpow_le_indepNum_of_isAcyclic`,
  `Papers.arxiv_2409_09397.exists_colorable_and_chromaticNumber_le_of_isAcyclic`
- `Papers.arxiv_2409_09397.exists_sharpness_counterexample_of_not_isAcyclic`,
  `Papers.arxiv_2409_09397.not_nearLinear_indepNum_of_not_isAcyclic`,
  `Papers.arxiv_2409_09397.not_chromaticNumber_bounded_of_not_isAcyclic`
- Witnesses: `Papers.arxiv_2409_09397.exists_sparse_indepNum_pathGraph_three`,
  `Papers.arxiv_2409_09397.not_nearLinear_indepNum_cycleGraph_three`

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2409.09397`):
- Section 1, `\label{mainthm1}` (lines 119–123): `exists_indepNum_ge_rpow_of_isAcyclic`,
  `exists_const_mul_rpow_le_indepNum_of_isAcyclic`,
  `exists_colorable_and_chromaticNumber_le_of_isAcyclic`.
- Section 1, sharpness remark (lines 125–132):
  `exists_sharpness_counterexample_of_not_isAcyclic`, `not_nearLinear_indepNum_of_not_isAcyclic`,
  `not_chromaticNumber_bounded_of_not_isAcyclic`.
- Section 1, `\label{mainthm2}` (lines 138–142): `exists_indepNum_ge_rpow_of_isTree_of_radius_le`,
  `exists_indepNum_ge_rpow_of_isTree_of_exists_eccent_le`.
- Sections 1–2, `\label{sparsemainthm}` / `\label{sparsemainthmagain}` (lines 147–154, 502–545):
  `exists_sparse_indepNum_ge_of_isTree_of_radius_le`,
  `exists_sparse_indepNum_ge_of_isTree_of_exists_eccent_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_09397

open SimpleGraph

/-! ### 1. Auxiliary Graph and Real-Exponent Lemmas -/

section Helpers

private lemma cliqueNum_le_of_cliqueFree_succ {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : G.CliqueFree (k + 1)) : G.cliqueNum ≤ k := by
  by_contra hlt; push Not at hlt
  obtain ⟨S, hS_cl, hS_card⟩ := G.exists_isNClique_cliqueNum
  obtain ⟨T, hTS, hT_card⟩ := Finset.exists_subset_card_eq (show k + 1 ≤ S.card by omega)
  exact h T ⟨hS_cl.subset hTS, hT_card⟩

private lemma cliqueFree_of_embedding {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {m : ℕ} (f : G₁ ↪g G₂) (h : G₂.CliqueFree m) : G₁.CliqueFree m := by
  intro S hS
  refine h (S.map f.toEmbedding) ⟨fun a ha b hb hab ↦ ?_, by rw [Finset.card_map, hS.2]⟩
  simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at ha hb
  obtain ⟨u, hu, rfl⟩ := ha; obtain ⟨v, hv, rfl⟩ := hb
  exact f.map_rel_iff.mpr (hS.1 hu hv fun heq ↦ hab (congrArg f heq))

private lemma isIndepSet_of_degree_induce_eq_zero {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V}
    (hdeg : ∀ v : (S : Set V), (G.induce (S : Set V)).degree v = 0) :
    G.IsIndepSet (S : Set V) := by
  intro a ha b hb _ hadj
  have hmem : (⟨b, hb⟩ : (S : Set V)) ∈ (G.induce (S : Set V)).neighborFinset ⟨a, ha⟩ :=
    (mem_neighborFinset _ _ _).mpr hadj
  have hpos : 0 < (G.induce (S : Set V)).degree ⟨a, ha⟩ := by
    rw [← card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨⟨b, hb⟩, hmem⟩
  have h0 := hdeg ⟨a, ha⟩
  omega

private lemma card_le_indepNum_of_isIndepSet {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Finset V} (hS : G.IsIndepSet (S : Set V)) : S.card ≤ G.indepNum := by
  rw [← cliqueNum_compl]
  exact (show Gᶜ.IsClique (S : Set V) from
    fun a ha b hb hab ↦ ⟨hab, hS ha hb hab⟩).card_le_cliqueNum

private lemma isEmpty_of_isInducedSubgraphFree_of_card_eq_one {W V : Type*} [Fintype W]
    {T : SimpleGraph W} {G : SimpleGraph V} (hcard : Fintype.card W = 1)
    (hfree : G.IsInducedSubgraphFree T) : IsEmpty V := by
  have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  refine ⟨fun v ↦ hfree ⟨⟨⟨fun _ ↦ v, fun a b _ ↦ Subsingleton.elim a b⟩, fun {a b} ↦ ?_⟩⟩⟩
  have hab : a = b := Subsingleton.elim a b; subst hab; simp

private lemma radius_le_of_exists_eccent_le {W : Type*} {T : SimpleGraph W} {r : ℕ}
    (h : ∃ ρ : W, T.eccent ρ ≤ (r : ℕ∞)) : T.radius ≤ (r : ℕ∞) := by
  obtain ⟨ρ, hρ⟩ := h; exact (iInf_le (fun u : W ↦ T.eccent u) ρ).trans hρ

private lemma radius_le_card_of_connected {W : Type*} [Fintype W] {T : SimpleGraph W}
    (hconn : T.Connected) : T.radius ≤ (Fintype.card W : ℕ∞) := by
  classical
  obtain ⟨u⟩ := hconn.nonempty
  refine radius_le_of_exists_eccent_le ⟨u, iSup_le fun v ↦ ?_⟩
  obtain ⟨p⟩ := hconn u v
  exact (edist_le p.toPath.1).trans (Nat.cast_le.mpr p.toPath.2.length_lt.le)

private lemma card_le_mul_indepNum_of_colorable {V : Type*} [Fintype V] {G : SimpleGraph V}
    {c : ℕ} (hcol : G.Colorable c) : Fintype.card V ≤ c * G.indepNum := by
  classical
  obtain ⟨f⟩ := hcol
  have hpart : Fintype.card V = ∑ i : Fin c, (Finset.univ.filter fun v : V ↦ f v = i).card := by
    rw [← Finset.card_univ, ← Finset.card_biUnion]
    · congr 1; ext v; simp
    · intro i _ j _ hij; exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hij (h1.symm.trans h2)
  rw [hpart]
  calc
    ∑ i : Fin c, (Finset.univ.filter fun v : V ↦ f v = i).card
        ≤ ∑ _i : Fin c, G.indepNum := Finset.sum_le_sum fun i _ ↦ card_le_indepNum_of_isIndepSet
          fun a ha b hb _ hadj ↦ by
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
            exact f.valid hadj (ha.trans hb.symm)
    _ = c * G.indepNum := by simp

private lemma prod_rpow_eq_rpow_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma prod_range_le_pow {f : ℕ → ℝ} {M : ℝ} (n : ℕ)
    (hf0 : ∀ i, 0 ≤ f i) (hfM : ∀ i, f i ≤ M) :
    ∏ i ∈ Finset.range n, f i ≤ M ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, pow_succ]
    exact mul_le_mul ih (hfM n) (hf0 n) (pow_nonneg ((hf0 0).trans (hfM 0)) n)

private lemma two_rpow_neg_mul_logb_eq_rpow {d b : ℝ} {q : ℕ} (hd : 2 ≤ d) :
    (2 : ℝ) ^ (-b * (Real.logb 2 d) ^ (1 - 1 / (q : ℝ))) =
      d ^ (-b / (Real.logb 2 d) ^ (1 / (q : ℝ))) := by
  set L : ℝ := Real.logb 2 d
  have hL_ge : 1 ≤ L := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hd
  have hL_pos : 0 < L := by linarith
  have hd_eq : (2 : ℝ) ^ L = d := Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
  have hexp : L * (-b / L ^ (1 / (q : ℝ))) = -b * L ^ (1 - 1 / (q : ℝ)) := by
    rw [Real.rpow_sub hL_pos, Real.rpow_one]; ring
  rw [← hd_eq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), hexp]

end Helpers

/-! ### 2. Iterative Sparsification and Sparse Main Theorem -/

section SparseMainTheorem

private lemma exists_sparse_iter_chain
    {W V : Type*} [Fintype W] [Fintype V]
    {T : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj]
    {k r t : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) (ht : 2 ≤ t)
    (hcardT : Fintype.card W = t) (hT : T.IsTree) (hrad : T.radius ≤ (r : ℕ∞))
    {y : Fin ((k - 1) * (r - 1) + 1) → ℝ}
    (hy_mem : ∀ i, 0 < y i ∧ y i < 1)
    (hy_dec : ∀ i : Fin ((k - 1) * (r - 1)), y i.succ ≤ y i.castSucc / (3 * (t : ℝ)))
    (hfree : G.IsInducedSubgraphFree T) (hω : G.cliqueNum ≤ k)
    {d : ℝ} (hd : 0 < d) (hdeg : ∀ v : V, (G.degree v : ℝ) ≤ d) :
    ∃ (S : ℕ → Finset V) (p : ℕ → Fin ((k - 1) * (r - 1))) (D : ℕ → ℝ),
      S 0 = Finset.univ ∧ D 0 = d ∧ (∀ j, 0 < D j) ∧
      (∀ j, D (j + 1) = y (p j).succ * D j) ∧
      (∀ j (v : (S j : Set V)), ((G.induce (S j : Set V)).degree v : ℝ) ≤ D j) ∧
      ∀ j, ((20 * (((k - 1) * (r - 1) : ℕ) : ℝ) * (r : ℝ) * (t : ℝ) * (k : ℝ) ^ t)⁻¹) *
        y (p j).castSucc * ((S j).card : ℝ) ≤ ((S (j + 1)).card : ℝ) := by
  classical
  let q := (k - 1) * (r - 1)
  let c : ℝ := 20 * (q : ℝ) * (r : ℝ) * (t : ℝ) * (k : ℝ) ^ t
  let State := {st : Finset V × ℝ // 0 < st.2 ∧
    ∀ v : (st.1 : Set V), ((G.induce (st.1 : Set V)).degree v : ℝ) ≤ st.2}
  have hstep : ∀ st : State, ∃ (p : Fin q) (st' : State),
      st'.1.2 = y p.succ * st.1.2 ∧
      c⁻¹ * y p.castSucc * (st.1.1.card : ℝ) ≤ (st'.1.1.card : ℝ) := by
    rintro ⟨⟨A, D⟩, hDpos, hAdeg⟩
    let GA : SimpleGraph (A : Set V) := G.induce (A : Set V)
    obtain ⟨p, B, hB_card, hB_deg⟩ := exists_induce_sparse_of_isInducedSubgraphFree hk hr ht
      hcardT hT hrad hy_mem hy_dec (hfree.induce (A : Set V))
      ((G.cliqueNum_induce_le (A : Set V)).trans hω) hDpos hAdeg
    let A' : Finset V := B.map ⟨Subtype.val, Subtype.val_injective⟩
    have hA'_deg : ∀ v : (A' : Set V), ((G.induce (A' : Set V)).degree v : ℝ) ≤ y p.succ * D := by
      intro v; obtain ⟨u, huB, huv⟩ := Finset.mem_map.mp v.2
      have hdeg_eq : (G.induce (A' : Set V)).degree v =
          (GA.induce (B : Set (A : Set V))).degree ⟨u, huB⟩ := by
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
        refine Finset.card_bij
          (fun w _ ↦ let hw := Finset.mem_map.mp w.2
            ⟨⟨w.1, hw.choose_spec.2 ▸ hw.choose.2⟩, by
              have : (⟨w.1, hw.choose_spec.2 ▸ hw.choose.2⟩ : (A : Set V)) = hw.choose :=
                Subtype.ext hw.choose_spec.2.symm
              simpa [this] using hw.choose_spec.1⟩)
          (fun w hw ↦ by
            rw [mem_neighborFinset] at hw ⊢
            change G.Adj u.1 w.1; rw [show u.1 = v.1 from huv]; exact hw)
          (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun z : (B : Set (A : Set V)) ↦ z.1.1) h))
          (fun w hw ↦ by
            rw [mem_neighborFinset] at hw
            refine ⟨⟨w.1.1, Finset.mem_map.mpr ⟨w.1, w.2, rfl⟩⟩, ?_, Subtype.ext (Subtype.ext rfl)⟩
            rw [mem_neighborFinset]; change G.Adj v.1 w.1.1
            rw [← show u.1 = v.1 from huv]; exact hw)
      rw [hdeg_eq]; exact (hB_deg ⟨u, huB⟩).le
    have hcard_eq : (Fintype.card (A : Set V) : ℝ) = (A.card : ℝ) := by
      exact_mod_cast Fintype.card_coe A
    refine ⟨p, ⟨⟨A', y p.succ * D⟩, mul_pos (hy_mem _).1 hDpos, hA'_deg⟩, rfl, ?_⟩
    rw [show (A'.card : ℝ) = (B.card : ℝ) by simp [A']]
    simpa only [c, q, hcard_eq] using hB_card
  choose nextP nextSt hnextD hnextCard using hstep
  have hinit_deg : ∀ v : ((Finset.univ : Finset V) : Set V),
      ((G.induce ((Finset.univ : Finset V) : Set V)).degree v : ℝ) ≤ d := fun v ↦ by
    have hle : (G.induce ((Finset.univ : Finset V) : Set V)).degree v ≤ G.degree v.1 := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      refine Finset.card_le_card_of_injOn Subtype.val (fun w hw ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext h)
      simp only [Finset.mem_coe, mem_neighborFinset] at hw ⊢; exact hw
    exact (Nat.cast_le.mpr hle).trans (hdeg v.1)
  let seq : ℕ → State := Nat.rec ⟨⟨Finset.univ, d⟩, hd, hinit_deg⟩ (fun _ st ↦ nextSt st)
  exact ⟨fun j ↦ (seq j).1.1, fun j ↦ nextP (seq j), fun j ↦ (seq j).1.2,
    rfl, rfl, fun j ↦ (seq j).2.1, fun j ↦ hnextD (seq j), fun j ↦ (seq j).2.2,
    fun j ↦ hnextCard (seq j)⟩

/-- **Sparse main theorem (rooted eccentricity form, `\label{sparsemainthm}` /
`\label{sparsemainthmagain}`).** Let $k, r \ge 2$, $q = (r - 1)(k - 1)$, and let $T$ be a finite
tree with a root vertex of eccentricity at most $r$. Then there exists $b > 0$ such that for every
$d \ge 2$, every $\{T, K_{k+1}\}$-free finite graph $G$ with maximum degree at most $d$ satisfies
$\alpha(G) \ge 2^{-b (\log_2 d)^{1 - 1/q}} |V(G)|$. -/
theorem exists_sparse_indepNum_ge_of_isTree_of_exists_eccent_le.{u, v}
    {W : Type u} [Finite W] {T : SimpleGraph W}
    {k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r)
    (hT : T.IsTree) (hecc : ∃ ρ : W, T.eccent ρ ≤ (r : ℕ∞)) :
    ∃ b : ℝ, 0 < b ∧
      ∀ (d : ℝ), 2 ≤ d →
      ∀ {V : Type v} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsInducedSubgraphFree T → G.CliqueFree (k + 1) →
        (∀ v : V, (G.degree v : ℝ) ≤ d) →
        (2 : ℝ) ^ (-b * (Real.logb 2 d) ^ (1 - 1 / (((r - 1) * (k - 1) : ℕ) : ℝ))) *
          (Fintype.card V : ℝ) ≤ (G.indepNum : ℝ) := by
  have hrad : T.radius ≤ (r : ℕ∞) := radius_le_of_exists_eccent_le hecc
  have : Fintype W := Fintype.ofFinite W
  let t : ℕ := Fintype.card W
  have ht_pos : 1 ≤ t := Fintype.card_pos_iff.mpr hT.connected.nonempty
  by_cases ht1 : t = 1
  · refine ⟨1, zero_lt_one, fun d _ V _ G _ hfree _ _ ↦ ?_⟩
    have : IsEmpty V := isEmpty_of_isInducedSubgraphFree_of_card_eq_one ht1 hfree
    simp
  have ht : 2 ≤ t := by omega
  let q : ℕ := (r - 1) * (k - 1)
  have hq_pos : 1 ≤ q := Nat.mul_pos (by omega) (by omega)
  have hq_comm : (k - 1) * (r - 1) = q := Nat.mul_comm _ _
  let c : ℝ := 20 * (q : ℝ) * (r : ℝ) * (t : ℝ) * (k : ℝ) ^ t
  have hc_ge : 3 * (t : ℝ) ≤ c := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hkt : (1 : ℝ) ≤ (k : ℝ) ^ t := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ k))
    have hqr : (2 : ℝ) ≤ (q : ℝ) * (r : ℝ) := by nlinarith
    have hqrt : 2 * (t : ℝ) ≤ (q : ℝ) * (r : ℝ) * (t : ℝ) := by nlinarith
    dsimp only [c]; nlinarith
  have hc_gt1 : 1 < c := by
    have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have hc_pos : 0 < c := by linarith
  let b : ℝ := Real.logb 2 (4 * c ^ 2)
  have hb_eq : b = 2 * Real.logb 2 c + 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    dsimp only [b]
    rw [Real.logb_mul (by norm_num) (pow_ne_zero 2 hc_pos.ne'), Real.logb_pow, h4,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    push_cast; ring
  have hlogc_pos : 0 < Real.logb 2 c := Real.logb_pos (by norm_num) hc_gt1
  have hb_pos : 0 < b := by linarith
  refine ⟨b, hb_pos, fun d hd V _ G _ hfree hcl hdeg ↦ ?_⟩
  have hd_pos : 0 < d := by linarith
  set L : ℝ := Real.logb 2 d
  have hL_ge : 1 ≤ L := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hd
  have hL_pos : 0 < L := by linarith
  have hd_eq : (2 : ℝ) ^ L = d := Real.rpow_logb (by norm_num) (by norm_num) hd_pos
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by positivity
  let x : ℝ := L ^ (1 / (q : ℝ))
  have hx_ge1 : 1 ≤ x := Real.one_le_rpow hL_ge (by positivity)
  have hx_pos : 0 < x := by linarith
  have hx_pow_q : x ^ q = L := by
    dsimp only [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le, one_div_mul_cancel hqR_pos.ne',
      Real.rpow_one]
  rw [show ((r - 1) * (k - 1) : ℕ) = q from rfl, two_rpow_neg_mul_logb_eq_rpow hd]
  by_cases hx_small : x ≤ b / 2
  · have hbx : 2 ≤ b / x := (le_div_iff₀ hx_pos).mpr (by linarith)
    have hpow_le : d ^ (-b / x) ≤ d ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [neg_div]; linarith)
    have hd2_le : d ^ (-(2 : ℝ)) ≤ (d + 1)⁻¹ := by
      rw [Real.rpow_neg hd_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact inv_anti₀ (by linarith) (by nlinarith)
    calc
      d ^ (-b / x) * (Fintype.card V : ℝ)
          ≤ (d + 1)⁻¹ * (Fintype.card V : ℝ) :=
            mul_le_mul_of_nonneg_right (hpow_le.trans hd2_le) (Nat.cast_nonneg _)
      _ = (Fintype.card V : ℝ) / (d + 1) := by ring
      _ ≤ (G.indepNum : ℝ) := indepNum_ge_div_maxDegree_add_one (G := G) hd_pos.le hdeg
  · push Not at hx_small
    let y : Fin ((k - 1) * (r - 1) + 1) → ℝ := fun i ↦ (2 : ℝ) ^ (-(x ^ i.val))
    have hy_mem : ∀ i, 0 < y i ∧ y i < 1 := fun i ↦
      ⟨Real.rpow_pos_of_pos zero_lt_two _, by
        have hxi : 0 < x ^ i.val := pow_pos hx_pos i.val
        exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)).trans_eq
          (Real.rpow_zero 2)⟩
    have hy_dec : ∀ i : Fin ((k - 1) * (r - 1)), y i.succ ≤ y i.castSucc / (3 * (t : ℝ)) := by
      intro i; rw [le_div_iff₀ (by positivity : (0 : ℝ) < 3 * (t : ℝ))]
      have hxi : 1 ≤ x ^ i.val := one_le_pow₀ hx_ge1
      have hexp_ge : Real.logb 2 c ≤ x ^ (i.val + 1) - x ^ i.val := by
        rw [show x ^ (i.val + 1) - x ^ i.val = x ^ i.val * (x - 1) by rw [pow_succ]; ring]
        nlinarith [show Real.logb 2 c ≤ x - 1 by linarith]
      have h2pow : c ≤ (2 : ℝ) ^ (x ^ (i.val + 1) - x ^ i.val) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hc_pos).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge)
      have hmul : y i.succ * (2 : ℝ) ^ (x ^ (i.val + 1) - x ^ i.val) = y i.castSucc := by
        dsimp only [y]; rw [← Real.rpow_add zero_lt_two]; congr 1
        simp only [Fin.val_succ, Fin.val_castSucc]; ring
      calc
        y i.succ * (3 * (t : ℝ)) ≤ y i.succ * c :=
          mul_le_mul_of_nonneg_left hc_ge (hy_mem _).1.le
        _ ≤ y i.succ * (2 : ℝ) ^ (x ^ (i.val + 1) - x ^ i.val) :=
          mul_le_mul_of_nonneg_left h2pow (hy_mem _).1.le
        _ = y i.castSucc := hmul
    obtain ⟨S, p, D, hS0, hD0, -, hDstep, hSdeg, hScard⟩ :=
      exists_sparse_iter_chain hk hr ht rfl hT hrad hy_mem hy_dec hfree
        (cliqueNum_le_of_cliqueFree_succ hcl) hd_pos hdeg
    have hD_prod : ∀ j, D j = (∏ i ∈ Finset.range j, y (p i).succ) * d := fun j ↦ by
      induction j with
      | zero => simp [hD0]
      | succ j ih => rw [hDstep j, ih, Finset.prod_range_succ]; ring
    have hS_prod : ∀ j,
        (c⁻¹) ^ j * (∏ i ∈ Finset.range j, y (p i).castSucc) * (Fintype.card V : ℝ) ≤
          ((S j).card : ℝ) := fun j ↦ by
      induction j with
      | zero => simp [hS0]
      | succ j ih =>
        have hstep_j : c⁻¹ * y (p j).castSucc * ((S j).card : ℝ) ≤ ((S (j + 1)).card : ℝ) := by
          simpa only [c, hq_comm] using hScard j
        calc
          (c⁻¹) ^ (j + 1) * (∏ i ∈ Finset.range (j + 1), y (p i).castSucc) * (Fintype.card V : ℝ)
              = (c⁻¹ * y (p j).castSucc) *
                ((c⁻¹) ^ j * (∏ i ∈ Finset.range j, y (p i).castSucc) * (Fintype.card V : ℝ)) := by
                rw [pow_succ, Finset.prod_range_succ]; ring
          _ ≤ (c⁻¹ * y (p j).castSucc) * ((S j).card : ℝ) :=
              mul_le_mul_of_nonneg_left ih (mul_nonneg (inv_nonneg.mpr hc_pos.le) (hy_mem _).1.le)
          _ ≤ ((S (j + 1)).card : ℝ) := hstep_j
    have hy_succ_le : ∀ i : Fin ((k - 1) * (r - 1)), y i.succ ≤ (2 : ℝ) ^ (-x) := fun i ↦
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have hpow : x ≤ x ^ i.succ.val := by
          simpa using pow_le_pow_right₀ hx_ge1 (Nat.succ_le_succ (Nat.zero_le _))
        linarith)
    have hD_le_pow : ∀ j, D j ≤ (2 : ℝ) ^ (-((j : ℝ) * x)) * d := fun j ↦ by
      rw [hD_prod j]
      refine mul_le_mul_of_nonneg_right ?_ hd_pos.le
      calc
        ∏ i ∈ Finset.range j, y (p i).succ
            ≤ ((2 : ℝ) ^ (-x)) ^ j :=
              prod_range_le_pow j (fun i ↦ (hy_mem _).1.le) (fun i ↦ hy_succ_le (p i))
        _ = (2 : ℝ) ^ (-((j : ℝ) * x)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
    have hex_zero : ∃ j, ∀ v : (S j : Set V), (G.induce (S j : Set V)).degree v = 0 := by
      let N : ℕ := Nat.ceil L + 1
      refine ⟨N, fun v ↦ ?_⟩
      have hN_gt : L < (N : ℝ) := by
        have := Nat.le_ceil L; push_cast [N]; linarith
      have hNx : L < (N : ℝ) * x := by nlinarith
      have hDN_lt : D N < 1 := calc
        D N ≤ (2 : ℝ) ^ (-((N : ℝ) * x)) * d := hD_le_pow N
        _ = (2 : ℝ) ^ (L - (N : ℝ) * x) := by
            rw [← hd_eq, ← Real.rpow_add zero_lt_two]; congr 1; ring
        _ < (2 : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
        _ = 1 := Real.rpow_zero 2
      have hdeg_nat : (G.induce (S N : Set V)).degree v < 1 := by
        exact_mod_cast (hSdeg N v).trans_lt hDN_lt
      omega
    let n : ℕ := Nat.find hex_zero
    have hn_zero : ∀ v : (S n : Set V), (G.induce (S n : Set V)).degree v = 0 :=
      Nat.find_spec hex_zero
    have hSn_le_indep : ((S n).card : ℝ) ≤ (G.indepNum : ℝ) := by
      exact_mod_cast card_le_indepNum_of_isIndepSet (isIndepSet_of_degree_induce_eq_zero hn_zero)
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · have hS0_card : ((S n).card : ℝ) = (Fintype.card V : ℝ) := by
        rw [hn0, hS0, Finset.card_univ]
      have hpow_le1 : d ^ (-b / x) ≤ 1 :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith)
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hx_pos.le)).trans_eq (Real.rpow_zero d)
      calc
        d ^ (-b / x) * (Fintype.card V : ℝ)
            ≤ 1 * (Fintype.card V : ℝ) := mul_le_mul_of_nonneg_right hpow_le1 (Nat.cast_nonneg _)
        _ = ((S n).card : ℝ) := by rw [one_mul, hS0_card]
        _ ≤ (G.indepNum : ℝ) := hSn_le_indep
    · have hprev_not : ¬ ∀ v : (S (n - 1) : Set V), (G.induce (S (n - 1) : Set V)).degree v = 0 :=
        Nat.find_min hex_zero (by omega)
      push Not at hprev_not; obtain ⟨v₀, hv₀⟩ := hprev_not
      have hD_prev_ge : 1 ≤ D (n - 1) :=
        (show (1 : ℝ) ≤ ((G.induce (S (n - 1) : Set V)).degree v₀ : ℝ) by
          exact_mod_cast Nat.pos_of_ne_zero hv₀).trans (hSdeg (n - 1) v₀)
      have hn1_mul_le : ((n - 1 : ℕ) : ℝ) * x ≤ L := by
        have h2le : (2 : ℝ) ^ (0 : ℝ) ≤ (2 : ℝ) ^ (L - ((n - 1 : ℕ) : ℝ) * x) := by
          rw [Real.rpow_zero]
          calc
            1 ≤ D (n - 1) := hD_prev_ge
            _ ≤ (2 : ℝ) ^ (-(((n - 1 : ℕ) : ℝ) * x)) * d := hD_le_pow (n - 1)
            _ = (2 : ℝ) ^ (L - ((n - 1 : ℕ) : ℝ) * x) := by
                rw [← hd_eq, ← Real.rpow_add zero_lt_two]; congr 1; ring
        linarith [(Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h2le]
      have hn_le : (n : ℝ) ≤ 2 * L / x := by
        have hsub : ((n - 1 : ℕ) : ℝ) ≤ L / x := (le_div_iff₀ hx_pos).mpr hn1_mul_le
        have hLx_ge1 : 1 ≤ L / x := by
          rw [← hx_pow_q, show q = (q - 1) + 1 by omega, pow_succ,
            mul_div_cancel_right₀ _ hx_pos.ne']
          exact one_le_pow₀ hx_ge1
        have hncast : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
          rw [Nat.cast_sub hn_pos]; push_cast; ring
        have h2L : 2 * L / x = 2 * (L / x) := by ring
        linarith
      let Y : ℝ := ∏ i ∈ Finset.range n, y (p i).castSucc
      have hY_pos : 0 < Y := Finset.prod_pos fun i _ ↦ (hy_mem _).1
      have hYx_eq : Y ^ x = ∏ i ∈ Finset.range n, y (p i).succ := by
        rw [prod_rpow_eq_rpow_prod _ _ _ fun i _ ↦ (hy_mem _).1.le]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        dsimp only [y]; rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; simp only [Fin.val_castSucc, Fin.val_succ, pow_succ]; ring
      have hy_last_ge : d⁻¹ ≤ y (p (n - 1)).succ := by
        have hpow_le : x ^ (p (n - 1)).succ.val ≤ L := by
          rw [← hx_pow_q]
          exact pow_le_pow_right₀ hx_ge1 (by have := (p (n - 1)).succ.isLt; omega)
        rw [← hd_eq, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hY_ge : d ^ (-(2 : ℝ) / x) ≤ Y := by
        have hprod_split : Y ^ x =
            (∏ i ∈ Finset.range (n - 1), y (p i).succ) * y (p (n - 1)).succ := by
          conv_lhs => rw [hYx_eq, show n = (n - 1) + 1 by omega, Finset.prod_range_succ]
        have hYx_ge : d ^ (-(2 : ℝ)) ≤ Y ^ x := by
          have h1 : d⁻¹ ≤ ∏ i ∈ Finset.range (n - 1), y (p i).succ := by
            rw [hD_prod (n - 1)] at hD_prev_ge; rw [inv_le_iff_one_le_mul₀' hd_pos]; linarith
          have hinv_eq : d ^ (-(2 : ℝ)) = d⁻¹ * d⁻¹ := by
            rw [Real.rpow_neg hd_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast, sq, mul_inv]
          rw [hinv_eq, hprod_split]
          exact mul_le_mul h1 hy_last_ge (inv_nonneg.mpr hd_pos.le)
            (Finset.prod_nonneg fun i _ ↦ (hy_mem _).1.le)
        have hroot := Real.rpow_le_rpow (Real.rpow_nonneg hd_pos.le _) hYx_ge
          (inv_nonneg.mpr hx_pos.le)
        rw [← Real.rpow_mul hd_pos.le, ← Real.rpow_mul hY_pos.le,
          mul_inv_cancel₀ hx_pos.ne', Real.rpow_one] at hroot
        simpa [div_eq_mul_inv] using hroot
      have hc_pow_ge : c ^ (-(2 * L / x)) ≤ (c⁻¹) ^ n := by
        rw [inv_pow, ← Real.rpow_natCast c n, ← Real.rpow_neg hc_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le hc_gt1.le (by linarith)
      have hcomb_eq : c ^ (-(2 * L / x)) * d ^ (-(2 : ℝ) / x) = d ^ (-b / x) := by
        set Lc : ℝ := Real.logb 2 c
        have hc_eq : (2 : ℝ) ^ Lc = c := Real.rpow_logb (by norm_num) (by norm_num) hc_pos
        rw [← hc_eq, ← hd_eq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add zero_lt_two]
        congr 1; rw [hb_eq]; ring
      calc
        d ^ (-b / x) * (Fintype.card V : ℝ)
            = (c ^ (-(2 * L / x)) * d ^ (-(2 : ℝ) / x)) * (Fintype.card V : ℝ) := by rw [hcomb_eq]
        _ ≤ ((c⁻¹) ^ n * Y) * (Fintype.card V : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hc_pow_ge hY_ge (Real.rpow_nonneg hd_pos.le _) (by positivity))
              (Nat.cast_nonneg _)
        _ ≤ ((S n).card : ℝ) := hS_prod n
        _ ≤ (G.indepNum : ℝ) := hSn_le_indep

/-- **Sparse main theorem (`\label{sparsemainthm}` / `\label{sparsemainthmagain}`).**
Let $k, r \ge 2$, $q = (r - 1)(k - 1)$, and let $T$ be a finite tree of radius at most $r$.
Then there exists $b > 0$ such that for every $d \ge 2$, every $\{T, K_{k+1}\}$-free finite
graph $G$ with maximum degree at most $d$ satisfies
$\alpha(G) \ge 2^{-b (\log_2 d)^{1 - 1/q}} |V(G)|$. -/
theorem exists_sparse_indepNum_ge_of_isTree_of_radius_le.{u, v}
    {W : Type u} [Finite W] {T : SimpleGraph W}
    {k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r)
    (hT : T.IsTree) (hrad : T.radius ≤ (r : ℕ∞)) :
    ∃ b : ℝ, 0 < b ∧
      ∀ (d : ℝ), 2 ≤ d →
      ∀ {V : Type v} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsInducedSubgraphFree T → G.CliqueFree (k + 1) →
        (∀ v : V, (G.degree v : ℝ) ≤ d) →
        (2 : ℝ) ^ (-b * (Real.logb 2 d) ^ (1 - 1 / (((r - 1) * (k - 1) : ℕ) : ℝ))) *
          (Fintype.card V : ℝ) ≤ (G.indepNum : ℝ) := by
  have : Nonempty W := hT.connected.nonempty
  exact exists_sparse_indepNum_ge_of_isTree_of_exists_eccent_le hk hr hT
    (exists_eccent_le_of_radius_le hrad)

end SparseMainTheorem

/-! ### 3. Quantitative Independence Bound -/

section MainTheoremTwo

/-- **Quantitative independence bound.**
Let $k, r \ge 2$, $q = (r - 1)(k - 1)$, and let $T$ be a finite tree of radius at most $r$.
Then there exists $b > 0$ such that every $\{T, K_{k+1}\}$-free finite graph $G$ with
$|V(G)| \ge 2$ satisfies $\alpha(G) \ge |V(G)|^{1 - b (\log_2 |V(G)|)^{-1/q}}$. -/
theorem exists_indepNum_ge_rpow_of_isTree_of_radius_le.{u, v}
    {W : Type u} [Finite W] {T : SimpleGraph W}
    {k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r)
    (hT : T.IsTree) (hrad : T.radius ≤ (r : ℕ∞)) :
    ∃ b : ℝ, 0 < b ∧
      ∀ {V : Type v} [Fintype V] (G : SimpleGraph V),
        2 ≤ Fintype.card V →
        G.IsInducedSubgraphFree T → G.CliqueFree (k + 1) →
        (Fintype.card V : ℝ) ^
            (1 - b * (Real.logb 2 (Fintype.card V : ℝ)) ^
              (-(1 / (((r - 1) * (k - 1) : ℕ) : ℝ)))) ≤
          (G.indepNum : ℝ) := by
  obtain ⟨b, hb_pos, hsparse⟩ :=
    exists_sparse_indepNum_ge_of_isTree_of_radius_le.{u, v} hk hr hT hrad
  refine ⟨b, hb_pos, fun {V} _ G hcard hfree hcl ↦ ?_⟩
  classical
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_ge2 : 2 ≤ n := by dsimp only [n]; exact_mod_cast hcard
  have hn_pos : 0 < n := by linarith
  have hdeg : ∀ v : V, (G.degree v : ℝ) ≤ n := fun v ↦ by
    dsimp only [n]; exact_mod_cast (G.degree_lt_card_verts v).le
  have hbound := hsparse n hn_ge2 G hfree hcl hdeg
  set L : ℝ := Real.logb 2 n
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one <|
    (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)) ▸
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) hn_ge2
  have hn_eq : (2 : ℝ) ^ L = n := Real.rpow_logb (by norm_num) (by norm_num) hn_pos
  set q : ℝ := (((r - 1) * (k - 1) : ℕ) : ℝ)
  have hlhs_eq : n ^ (1 - b * L ^ (-(1 / q))) = (2 : ℝ) ^ (-b * L ^ (1 - 1 / q)) * n := by
    rw [← hn_eq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add zero_lt_two]
    congr 1
    have hLmul : L * L ^ (-(1 / q)) = L ^ (1 - 1 / q) := by
      rw [show (1 - 1 / q : ℝ) = 1 + -(1 / q) by ring, Real.rpow_add hL_pos, Real.rpow_one]
    linear_combination -b * hLmul
  exact hlhs_eq.le.trans hbound

/-- **Quantitative independence bound (rooted eccentricity form).**
Same as `exists_indepNum_ge_rpow_of_isTree_of_radius_le`, formulated via an explicit root
vertex `ρ` of eccentricity at most `r`. -/
theorem exists_indepNum_ge_rpow_of_isTree_of_exists_eccent_le.{u, v}
    {W : Type u} [Finite W] {T : SimpleGraph W}
    {k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r)
    (hT : T.IsTree) (hecc : ∃ ρ : W, T.eccent ρ ≤ (r : ℕ∞)) :
    ∃ b : ℝ, 0 < b ∧
      ∀ {V : Type v} [Fintype V] (G : SimpleGraph V),
        2 ≤ Fintype.card V →
        G.IsInducedSubgraphFree T → G.CliqueFree (k + 1) →
        (Fintype.card V : ℝ) ^
            (1 - b * (Real.logb 2 (Fintype.card V : ℝ)) ^
              (-(1 / (((r - 1) * (k - 1) : ℕ) : ℝ)))) ≤
          (G.indepNum : ℝ) :=
  exists_indepNum_ge_rpow_of_isTree_of_radius_le hk hr hT (radius_le_of_exists_eccent_le hecc)

end MainTheoremTwo

/-! ### 4. Near-Linear Stable Sets and Subpolynomial Colourings -/

section MainTheoremOne

/-- **Near-linear stable sets for forest-free graphs (`\label{mainthm1}`, asymptotic form).**
For every finite forest `H`, every integer `k ≥ 1`, and every `ε > 0`, all sufficiently large
`{H, K_{k+1}}`-free finite graphs `G` satisfy `α(G) ≥ |V(G)|^{1 - ε}`. -/
theorem exists_indepNum_ge_rpow_of_isAcyclic.{u, v}
    {W : Type u} [Finite W] {H : SimpleGraph W} (hH : H.IsAcyclic)
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ,
      ∀ {V : Type v} [Fintype V] (G : SimpleGraph V),
        N₀ ≤ Fintype.card V →
        G.IsInducedSubgraphFree H → G.CliqueFree (k + 1) →
        (Fintype.card V : ℝ) ^ (1 - ε) ≤ (G.indepNum : ℝ) := by
  rcases hk.eq_or_lt with rfl | hk2
  · intro ε hε; refine ⟨1, fun {V} _ G hcard _ hcl ↦ ?_⟩; classical
    have hind : G.IsIndepSet (Finset.univ : Finset V) := fun u _ v _ huv hadj ↦
      hcl {u, v} ⟨fun a ha b hb hab ↦ by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          first | exact absurd rfl hab | exact hadj | exact hadj.symm, Finset.card_pair huv⟩
    have hcard_le : (Fintype.card V : ℝ) ≤ (G.indepNum : ℝ) := by
      exact_mod_cast (Finset.card_univ (α := V) ▸ card_le_indepNum_of_isIndepSet hind)
    exact ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hcard)
      (by linarith)).trans_eq (Real.rpow_one _)).trans hcard_le
  obtain ⟨m, T, hT, hHT⟩ := hH.exists_isTree_isIndContained
  let r : ℕ := max m 2
  have hrad : T.radius ≤ (r : ℕ∞) := (radius_le_card_of_connected hT.connected).trans
    (by rw [Fintype.card_fin]; exact Nat.cast_le.mpr (le_max_left m 2))
  obtain ⟨b, hb_pos, hmain2⟩ :=
    exists_indepNum_ge_rpow_of_isTree_of_radius_le.{0, v} hk2 (le_max_right m 2) hT hrad
  let q : ℕ := (r - 1) * (k - 1)
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by
    have : 1 ≤ q := Nat.mul_pos (by omega) (by omega); positivity
  intro ε hε
  refine ⟨max 2 (Nat.ceil ((2 : ℝ) ^ ((b / ε) ^ q))), fun {V} _ G hcard hfree hcl ↦ ?_⟩
  have hcard2 : 2 ≤ Fintype.card V := (le_max_left 2 _).trans hcard
  have hbound := hmain2 G hcard2 (hfree.mono_right hHT) hcl
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_ge2 : 2 ≤ n := by dsimp only [n]; exact_mod_cast hcard2
  have hn_pos : 0 < n := by linarith
  set L : ℝ := Real.logb 2 n
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one <|
    (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)) ▸
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) hn_ge2
  have hn_ge_pow : (2 : ℝ) ^ ((b / ε) ^ q) ≤ n :=
    (Nat.le_ceil _).trans (by dsimp only [n]; exact_mod_cast (le_max_right 2 _).trans hcard)
  have hL_ge_pow : (b / ε) ^ q ≤ L := by
    rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hn_pos] at hn_ge_pow
    exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hn_ge_pow
  have hroot : b / ε ≤ L ^ (1 / (q : ℝ)) := by
    have hbe_nn : 0 ≤ b / ε := div_nonneg hb_pos.le hε.le
    have h := Real.rpow_le_rpow (pow_nonneg hbe_nn q) hL_ge_pow
      (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))
    rwa [← Real.rpow_natCast (b / ε) q, ← Real.rpow_mul hbe_nn,
      mul_one_div_cancel hqR_pos.ne', Real.rpow_one] at h
  have hexp_le : b * L ^ (-(1 / (q : ℝ))) ≤ ε := by
    rw [Real.rpow_neg hL_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hL_pos _)]
    linarith [(div_le_iff₀ hε).mp hroot]
  exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans hbound

/-- **Near-linear stable sets for forest-free graphs (`\label{mainthm1}`, all-graphs form).**
For every finite forest `H`, every integer `k ≥ 1`, and every `ε > 0`, there exists `C > 0` such
that every nonempty `{H, K_{k+1}}`-free finite graph `G` satisfies
`α(G) ≥ C * |V(G)|^{1 - ε}`. -/
theorem exists_const_mul_rpow_le_indepNum_of_isAcyclic.{u, v}
    {W : Type u} [Finite W] {H : SimpleGraph W} (hH : H.IsAcyclic)
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type v} [Fintype V] [Nonempty V] (G : SimpleGraph V),
        G.IsInducedSubgraphFree H → G.CliqueFree (k + 1) →
        C * (Fintype.card V : ℝ) ^ (1 - ε) ≤ (G.indepNum : ℝ) := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_indepNum_ge_rpow_of_isAcyclic.{u, v} hH hk ε hε
  let M : ℕ := max N₀ 1
  have hM_pos : 1 ≤ M := le_max_right N₀ 1
  have hMR_pos : (0 : ℝ) < (M : ℝ) := by positivity
  refine ⟨(M : ℝ)⁻¹, inv_pos.mpr hMR_pos, fun {V} _ _ G hfree hcl ↦ ?_⟩
  by_cases hcard : N₀ ≤ Fintype.card V
  · have hC_le1 : (M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hM_pos)
    exact ((mul_le_mul_of_nonneg_right hC_le1 (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_eq
      (one_mul _)).trans (hN₀ G hcard hfree hcl)
  · have hV_pos : 1 ≤ Fintype.card V := Fintype.card_pos
    have hrpow_le : (Fintype.card V : ℝ) ^ (1 - ε) ≤ (M : ℝ) :=
      ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hV_pos) (by linarith)).trans_eq
        (Real.rpow_one _)).trans (by exact_mod_cast (show Fintype.card V ≤ M by omega))
    have hind_ge1 : (1 : ℝ) ≤ (G.indepNum : ℝ) := by
      exact_mod_cast (cliqueNum_compl (G := G) ▸ Nat.pos_of_ne_zero Gᶜ.cliqueNum_ne_zero_of_finite)
    exact ((mul_le_mul_of_nonneg_left hrpow_le (inv_nonneg.mpr hMR_pos.le)).trans_eq
      (inv_mul_cancel₀ hMR_pos.ne')).trans hind_ge1

/-- **Subpolynomial chromatic number for forest-free graphs (`\label{mainthm1}`, colouring part).**
For every finite forest `H`, every integer `k ≥ 1`, and every `ε > 0`, there exists `C > 0` such
that every nonempty `{H, K_{k+1}}`-free finite graph `G` is `⌊C * |V(G)|^ε⌋₊`-colourable and hence
satisfies `χ(G) ≤ ⌊C * |V(G)|^ε⌋₊`. -/
theorem exists_colorable_and_chromaticNumber_le_of_isAcyclic.{u, v}
    {W : Type u} [Finite W] {H : SimpleGraph W} (hH : H.IsAcyclic)
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type v} [Fintype V] [Nonempty V] (G : SimpleGraph V),
        G.IsInducedSubgraphFree H → G.CliqueFree (k + 1) →
        G.Colorable ⌊C * (Fintype.card V : ℝ) ^ ε⌋₊ ∧
          G.chromaticNumber ≤ (⌊C * (Fintype.card V : ℝ) ^ ε⌋₊ : ℕ) := by
  intro ε hε
  obtain ⟨C₀, hC₀_pos, hind⟩ :=
    exists_const_mul_rpow_le_indepNum_of_isAcyclic.{u, v} hH hk (ε / 2) (by linarith)
  let M₀ : ℝ := max 1 C₀⁻¹
  have hM₀_ge1 : 1 ≤ M₀ := le_max_left 1 _
  have hM₀_pos : 0 < M₀ := by linarith
  let C : ℝ := M₀ * (2 / ε) * (2 : ℝ) ^ (ε / 2) + 2
  refine ⟨C, by positivity, fun {V} _ _ G hfree hcl ↦ ?_⟩
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_ge1 : 1 ≤ n := by dsimp only [n]; exact_mod_cast (Fintype.card_pos (α := V))
  have hn_pos : 0 < n := by linarith
  let M : ℝ := M₀ * n ^ (ε / 2)
  have hM_ge1 : 1 ≤ M := by nlinarith [Real.one_le_rpow hn_ge1 (by linarith : 0 ≤ ε / 2)]
  have hM_pos : 0 < M := by linarith
  have hind_sub : ∀ S : Finset V, S.Nonempty →
      (S.card : ℝ) / M ≤ ((G.induce (S : Set V)).indepNum : ℝ) := by
    intro S hSne
    have : Nonempty (S : Set V) := ⟨⟨hSne.choose, hSne.choose_spec⟩⟩
    have hS_bound := hind (G.induce (S : Set V)) (hfree.induce _)
      (cliqueFree_of_embedding (Embedding.induce _) hcl)
    rw [show (Fintype.card (S : Set V) : ℝ) = (S.card : ℝ) by exact_mod_cast Fintype.card_coe S]
      at hS_bound
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSne.card_pos
    have hS_le_n : (S.card : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast Finset.card_le_univ S
    have hS_rpow : (S.card : ℝ) ^ (ε / 2) ≤ n ^ (ε / 2) :=
      Real.rpow_le_rpow hS_pos.le hS_le_n (by linarith)
    have hC₀_ge : M₀⁻¹ ≤ C₀ := by
      rw [inv_le_iff_one_le_mul₀ hM₀_pos, mul_comm]
      exact (inv_mul_cancel₀ hC₀_pos.ne').symm.trans_le
        (mul_le_mul_of_nonneg_right (le_max_right 1 _) hC₀_pos.le)
    have hsplit : (S.card : ℝ) = (S.card : ℝ) ^ (1 - ε / 2) * (S.card : ℝ) ^ (ε / 2) := by
      rw [← Real.rpow_add hS_pos, show 1 - ε / 2 + ε / 2 = 1 by ring, Real.rpow_one]
    calc
      (S.card : ℝ) / M
          = ((S.card : ℝ) ^ (1 - ε / 2) * (S.card : ℝ) ^ (ε / 2)) / (M₀ * n ^ (ε / 2)) := by
            rw [← hsplit]
      _ ≤ ((S.card : ℝ) ^ (1 - ε / 2) * n ^ (ε / 2)) / (M₀ * n ^ (ε / 2)) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hS_rpow (Real.rpow_nonneg hS_pos.le _)) hM_pos.le
      _ = M₀⁻¹ * (S.card : ℝ) ^ (1 - ε / 2) := by
            have hne : n ^ (ε / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
            field_simp [hne, hM₀_pos.ne']
      _ ≤ C₀ * (S.card : ℝ) ^ (1 - ε / 2) :=
            mul_le_mul_of_nonneg_right hC₀_ge (Real.rpow_nonneg hS_pos.le _)
      _ ≤ ((G.induce (S : Set V)).indepNum : ℝ) := hS_bound
  have hcol := colorable_of_forall_induce_indepNum_ge hM_ge1 hind_sub
  have hlog_le : Real.log (n + 1) ≤ (2 / ε) * (2 : ℝ) ^ (ε / 2) * n ^ (ε / 2) := by
    have hlog_rpow : (ε / 2) * Real.log (n + 1) ≤ (n + 1) ^ (ε / 2) := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < n + 1) (ε / 2))
      rw [Real.log_rpow (by linarith)] at h; linarith
    have hadd_le : (n + 1) ^ (ε / 2) ≤ (2 : ℝ) ^ (ε / 2) * n ^ (ε / 2) := by
      rw [← Real.mul_rpow (by norm_num) hn_pos.le]
      exact Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    calc
      Real.log (n + 1) = (2 / ε) * ((ε / 2) * Real.log (n + 1)) := by field_simp [hε.ne']
      _ ≤ (2 / ε) * ((2 : ℝ) ^ (ε / 2) * n ^ (ε / 2)) :=
          mul_le_mul_of_nonneg_left (hlog_rpow.trans hadd_le) (by positivity)
      _ = (2 / ε) * (2 : ℝ) ^ (ε / 2) * n ^ (ε / 2) := by ring
  have hceil_le : Nat.ceil (M * Real.log (n + 1)) + 1 ≤ ⌊C * n ^ ε⌋₊ := by
    refine Nat.le_floor ?_
    have hceil_lt : (Nat.ceil (M * Real.log (n + 1)) : ℝ) < M * Real.log (n + 1) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hM_pos.le (Real.log_nonneg (by linarith)))
    have hneps : n ^ (ε / 2) * n ^ (ε / 2) = n ^ ε := by rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hneps_ge1 : 1 ≤ n ^ ε := Real.one_le_rpow hn_ge1 hε.le
    have hMlog : M * Real.log (n + 1) ≤ M₀ * (2 / ε) * (2 : ℝ) ^ (ε / 2) * n ^ ε := calc
      M * Real.log (n + 1) ≤ M * ((2 / ε) * (2 : ℝ) ^ (ε / 2) * n ^ (ε / 2)) :=
        mul_le_mul_of_nonneg_left hlog_le hM_pos.le
      _ = M₀ * (2 / ε) * (2 : ℝ) ^ (ε / 2) * (n ^ (ε / 2) * n ^ (ε / 2)) := by dsimp only [M]; ring
      _ = M₀ * (2 / ε) * (2 : ℝ) ^ (ε / 2) * n ^ ε := by rw [hneps]
    push_cast; dsimp only [C]; nlinarith
  have hcol' : G.Colorable ⌊C * n ^ ε⌋₊ := hcol.mono hceil_le
  exact ⟨hcol', hcol'.chromaticNumber_le⟩

end MainTheoremOne

/-! ### 5. Sharpness for Non-Acyclic Forbidden Graphs (`paper.tex` lines 125–132) -/

section Sharpness

/-- **Sharpness witness (`paper.tex` lines 125–132).** For any graph `H` that is not a forest
(`¬ H.IsAcyclic`) and any `k ≥ 2`, there exists `ε > 0` such that arbitrarily large
`{H, K_{k+1}}`-free graphs `G : SimpleGraph (Fin n)` satisfy `α(G) ≤ n^{1 - ε}`. -/
theorem exists_sharpness_counterexample_of_not_isAcyclic
    {W : Type*} {H : SimpleGraph W} (hH : ¬ H.IsAcyclic) {k : ℕ} (hk : 2 ≤ k) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ N₀ : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      N₀ ≤ n ∧ G.IsInducedSubgraphFree H ∧ G.CliqueFree (k + 1) ∧
      (G.indepNum : ℝ) ≤ (n : ℝ) ^ (1 - ε) :=
  exists_isInducedSubgraphFree_and_cliqueFree_and_indepNum_le_rpow hH hk

/-- **Sharpness of `\label{mainthm1}` (independence number).** If `H` is not a forest and `k ≥ 2`,
then it is false that for every `ε > 0` all sufficiently large `{H, K_{k+1}}`-free graphs satisfy
`α(G) ≥ |V(G)|^{1 - ε}`. -/
theorem not_nearLinear_indepNum_of_not_isAcyclic.{u, v}
    {W : Type u} {H : SimpleGraph W} (hH : ¬ H.IsAcyclic) {k : ℕ} (hk : 2 ≤ k) :
    ¬ (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ,
      ∀ {V : Type v} [Fintype V] (G : SimpleGraph V),
        N₀ ≤ Fintype.card V →
        G.IsInducedSubgraphFree H → G.CliqueFree (k + 1) →
        (Fintype.card V : ℝ) ^ (1 - ε) ≤ (G.indepNum : ℝ)) := by
  intro hall
  refine not_forall_indepNum_ge_rpow_of_not_isAcyclic hH hk fun ε hε ↦ ?_
  obtain ⟨N₀, hN₀⟩ := hall ε hε
  refine ⟨N₀, fun n G hn hfree hcl ↦ ?_⟩
  let G' : SimpleGraph (ULift.{v} (Fin n)) := G.comap ULift.down
  let iso : G' ≃g G := Iso.comap Equiv.ulift G
  have hcard : Fintype.card (ULift.{v} (Fin n)) = n := by simp
  have hbound := hN₀ G' (hcard.symm ▸ hn) ((iso.isInducedSubgraphFree_iff_left H).mpr hfree)
    (cliqueFree_of_embedding iso.toEmbedding hcl)
  rwa [hcard, indepNum_congr iso] at hbound

/-- **Sharpness of the Gyárfás–Sumner conjecture (`paper.tex` lines 125–130).** If `H` is not a
forest and `k ≥ 2`, there is no constant `c : ℕ` bounding `χ(G) ≤ c` for all `{H, K_{k+1}}`-free
finite graphs `G`. -/
theorem not_chromaticNumber_bounded_of_not_isAcyclic.{u, v}
    {W : Type u} {H : SimpleGraph W} (hH : ¬ H.IsAcyclic) {k : ℕ} (hk : 2 ≤ k) :
    ¬ (∃ c : ℕ, ∀ {V : Type v} [Fintype V] (G : SimpleGraph V),
      G.IsInducedSubgraphFree H → G.CliqueFree (k + 1) →
      G.chromaticNumber ≤ (c : ℕ)) := by
  rintro ⟨c, hc⟩
  obtain ⟨ε, hε, hex⟩ := exists_sharpness_counterexample_of_not_isAcyclic hH hk
  let N₀ : ℕ := max 2 (Nat.ceil (((c : ℝ) + 1) ^ (1 / ε)))
  obtain ⟨n, G, hn, hfree, hcl, hind_le⟩ := hex N₀
  let G' : SimpleGraph (ULift.{v} (Fin n)) := G.comap ULift.down
  let iso : G' ≃g G := Iso.comap Equiv.ulift G
  have hcol' : G'.Colorable c := chromaticNumber_le_iff_colorable.mp <|
    hc G' ((iso.isInducedSubgraphFree_iff_left H).mpr hfree)
      (cliqueFree_of_embedding iso.toEmbedding hcl)
  have hcard_le : (n : ℝ) ≤ (c : ℝ) * (G.indepNum : ℝ) := by
    have h := card_le_mul_indepNum_of_colorable (hcol'.of_hom iso.symm.toHom)
    rw [Fintype.card_fin] at h; exact_mod_cast h
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 2 ≤ n := (le_max_left 2 _).trans hn; positivity
  have hn_ge_pow : ((c : ℝ) + 1) ^ (1 / ε) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 _).trans hn)
  have hc_lt_rpow : (c : ℝ) < (n : ℝ) ^ ε := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hn_ge_pow hε.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hε.ne', Real.rpow_one] at h; linarith
  have hn_lt : (c : ℝ) * (n : ℝ) ^ (1 - ε) < (n : ℝ) := calc
    (c : ℝ) * (n : ℝ) ^ (1 - ε) < (n : ℝ) ^ ε * (n : ℝ) ^ (1 - ε) :=
      mul_lt_mul_of_pos_right hc_lt_rpow (Real.rpow_pos_of_pos hn_pos _)
    _ = (n : ℝ) ^ (ε + (1 - ε)) := (Real.rpow_add hn_pos _ _).symm
    _ = (n : ℝ) := by rw [show ε + (1 - ε) = 1 by ring, Real.rpow_one]
  linarith [hcard_le.trans (mul_le_mul_of_nonneg_left hind_le (Nat.cast_nonneg c))]

end Sharpness

/-! ### 6. Witnesses -/

section Witnesses

/-- Concrete witness for `\label{sparsemainthm}` on the nontrivial tree `pathGraph 3` (radius at
most `2`) with `k = 2` and `r = 2`. -/
theorem exists_sparse_indepNum_pathGraph_three :
    ∃ b : ℝ, 0 < b ∧
      ∀ (d : ℝ), 2 ≤ d →
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsInducedSubgraphFree (pathGraph 3) → G.CliqueFree 3 →
        (∀ v : V, (G.degree v : ℝ) ≤ d) →
        (2 : ℝ) ^ (-b * (Real.logb 2 d) ^ (1 - 1 / (((2 - 1) * (2 - 1) : ℕ) : ℝ))) *
          (Fintype.card V : ℝ) ≤ (G.indepNum : ℝ) := by
  have hT : (pathGraph 3).IsTree := isTree_pathGraph.mpr (by decide)
  have hrad : (pathGraph 3).radius ≤ (2 : ℕ∞) := by
    refine radius_le_of_exists_eccent_le ⟨(1 : Fin 3), iSup_le fun v ↦ ?_⟩
    fin_cases v
    · exact (edist_le (Adj.toWalk (by decide : (pathGraph 3).Adj 1 0))).trans (by decide)
    · simp
    · exact (edist_le (Adj.toWalk (by decide : (pathGraph 3).Adj 1 2))).trans (by decide)
  exact exists_sparse_indepNum_ge_of_isTree_of_radius_le le_rfl le_rfl hT hrad

/-- Concrete witness for sharpness on the nontrivial non-acyclic graph `cycleGraph 3` with
`k = 2`. -/
theorem not_nearLinear_indepNum_cycleGraph_three :
    ¬ (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ,
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
        N₀ ≤ Fintype.card V →
        G.IsInducedSubgraphFree (cycleGraph 3) → G.CliqueFree 3 →
        (Fintype.card V : ℝ) ^ (1 - ε) ≤ (G.indepNum : ℝ)) :=
  not_nearLinear_indepNum_of_not_isAcyclic (not_isAcyclic_cycleGraph (by decide)) (k := 2) le_rfl

end Witnesses

end Papers.arxiv_2409_09397
