module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Axenovich, Jakob Zimmermann, "Induced
   Tur\'an problem in bipartite graphs", arXiv:2401.11296, https://arxiv.org/abs/2401.11296v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_11296.BipartiteDefs

import PaperLib.Combinatorics.GirthRamseyTheory.BernoulliGraph
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Probabilistic Deletion Method for Bipartite Turán Lower Bounds

This module proves the bipartite probabilistic deletion-method lower bound for *"Induced Turán
problem in bipartite graphs"* by Maria Axenovich and Jakob Zimmermann (`arXiv:2401.11296`,
Section 2, lines 236--239):

1. **Deletion-exponent properties**: positivity `0 < deletionGamma H` whenever `2 ≤ #H.edgeFinset`
   (`deletionGamma_pos`) and minimum vertex count `3 ≤ Fintype.card V`
   (`three_le_card_of_two_le_card_edgeFinset`).
2. **Finite-family bipartite deletion lemma**
   (`exists_bipartite_free_card_edgeFinset_ge`): for any finite nonempty family
   `H : ∀ i : ι, SimpleGraph (W i)` of finite graphs with `2 ≤ #(H i).edgeFinset`, there exist
   `c > 0` and `n₀ : ℕ` such that every `n > n₀` admits a subgraph
   `G ≤ completeBipartiteGraph (Fin n) (Fin n)` avoiding every `H i` as a subgraph and satisfying
   `c * (n : ℝ) ^ (2 - γ) ≤ (#G.edgeFinset : ℝ)` for
   `γ = sup' univ univ_nonempty (fun i ↦ deletionGamma (H i))`.
3. **Two-graph and bipartite induced-extremal specializations**:
   `exists_bipartite_free_pair_card_edgeFinset_ge`,
   `exists_bipartiteInducedExtremalNumber_ge_of_deletionGamma`, and the
   `(K_{t, t}, W(k, d, r))` instantiation
   `exists_bipartiteInducedExtremalNumber_ge_augmentedHedgehogGraph`, together with
   sharpness of `2 ≤ #H.edgeFinset` on `⊤ : SimpleGraph (Fin 2)`
   (`not_exists_bipartite_free_card_edgeFinset_ge_top_fin_two`).

## Main declarations

* `three_le_card_of_two_le_card_edgeFinset`
* `deletionGamma_pos`
* `exists_bipartite_free_card_edgeFinset_ge`
* `exists_bipartite_free_pair_card_edgeFinset_ge`
* `exists_bipartiteInducedExtremalNumber_ge_of_deletionGamma`
* `exists_bipartiteInducedExtremalNumber_ge_augmentedHedgehogGraph`
* `not_exists_bipartite_free_card_edgeFinset_ge_top_fin_two`

## Source correspondence

Corresponds to `arXiv:2401.11296`, Section 2 and Section 3:
* Deletion-method Lemma (, lines 237--239):
  `exists_bipartite_free_card_edgeFinset_ge`,
  `exists_bipartite_free_pair_card_edgeFinset_ge`,
  `exists_bipartiteInducedExtremalNumber_ge_of_deletionGamma`.
* `(K_{t, t}, W(k, d, r))` lower-bound input (lines 489--491):
  `exists_bipartiteInducedExtremalNumber_ge_augmentedHedgehogGraph`.

## Formalization Notes

In  (lines 237--239 of `arXiv:2401.11296`), the statement assumes only that
each $H \in \mathcal{H}$ is a non-empty graph (`1 ≤ #H.edgeFinset`), whereas the exponent
$\gamma(H) = (|H| - 2) / (\|H\| - 1)$ and the positive-density lower bound require each
$H \in \mathcal{H}$ to have at least two edges (`2 ≤ #H.edgeFinset`), as in Theorem 2.26 of Füredi
and Simonovits (`\cite{FS}`): for a single-edge graph such as $K_2$, $\|K_2\| - 1 = 0$ and every
$K_2$-free graph is edgeless (`not_exists_bipartite_free_card_edgeFinset_ge_top_fin_two`). All
applications in `arXiv:2401.11296` (line 491, to $K_{t, t}$ with $t \ge 3$ and $W(k, d, r)$ with
$r + 2 \le d \le k$) satisfy `2 ≤ #H.edgeFinset`.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2401_11296

/-! ### 1. Basic properties and closed forms for `deletionGamma` -/

section DeletionGammaProps

/-- Any finite simple graph with at least `2` edges has at least `3` vertices. -/
theorem three_le_card_of_two_le_card_edgeFinset {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH : 2 ≤ #H.edgeFinset) :
    3 ≤ Fintype.card W := by
  classical
  have hsub : H.edgeFinset ⊆ (⊤ : SimpleGraph W).edgeFinset := by
    intro e he
    rcases e with ⟨u, v⟩
    rw [mem_edgeFinset, mem_edgeSet] at he ⊢
    exact (top_adj u v).mpr (H.ne_of_adj he)
  have htop : #H.edgeFinset ≤ (Fintype.card W).choose 2 :=
    (Finset.card_le_card hsub).trans_eq card_edgeFinset_top_eq_card_choose_two
  have hle : 2 ≤ (Fintype.card W).choose 2 := hH.trans htop
  rcases hcard : Fintype.card W with _ | _ | _ | k
  · rw [hcard] at hle; simp at hle
  · rw [hcard] at hle; simp at hle
  · rw [hcard] at hle; simp at hle
  · omega

/-- For any finite simple graph `H` with at least `2` edges, the deletion-method exponent
`deletionGamma H = (|V(H)| - 2) / (|E(H)| - 1)` is strictly positive. -/
theorem deletionGamma_pos {W : Type*} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hH : 2 ≤ #H.edgeFinset) : 0 < deletionGamma H := by
  have hv : 3 ≤ Fintype.card W := three_le_card_of_two_le_card_edgeFinset hH
  have hv_cast : (3 : ℝ) ≤ (Fintype.card W : ℝ) := by exact_mod_cast hv
  have he_cast : (2 : ℝ) ≤ (#H.edgeFinset : ℝ) := by exact_mod_cast hH
  rw [deletionGamma_def]
  exact div_pos (by linarith) (by linarith)

private lemma card_edgeFinset_completeBipartiteGraph_fin (m n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] :
    #(completeBipartiteGraph (Fin m) (Fin n)).edgeFinset = m * n := by
  have hprod : #((Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin n))) = m * n := by
    simp
  rw [← hprod]
  symm
  refine Finset.card_bij (fun p _ ↦ s(Sum.inl p.1, Sum.inr p.2))
    (fun p _ ↦ mem_edgeFinset.mpr (by simp))
    (fun _ _ _ _ heq ↦ ?_)
    (fun e he ↦ ?_)
  · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
    · exact False.elim (Sum.inl_ne_inr h1)
  · rcases e with ⟨x, y⟩
    rw [mem_edgeFinset, mem_edgeSet] at he
    rcases x with a | b <;> rcases y with a' | b'
    · simp at he
    · exact ⟨(a, b'), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩
    · exact ⟨(a', b), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, Sym2.eq_swap⟩
    · simp at he

/-- For `2 ≤ m * n`, `completeBipartiteGraph (Fin m) (Fin n)` has at least `2` edges. -/
private lemma two_le_card_edgeFinset_completeBipartiteGraph {m n : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] (hmn : 2 ≤ m * n) :
    2 ≤ #(completeBipartiteGraph (Fin m) (Fin n)).edgeFinset := by
  rwa [card_edgeFinset_completeBipartiteGraph_fin]

/-- For `2 ≤ t`, the deletion-method exponent of `completeBipartiteGraph (Fin t) (Fin t)`
simplifies to `2 / ((t : ℝ) + 1)`. -/
private lemma deletionGamma_completeBipartiteGraph {t : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin t) (Fin t)).Adj] (ht : 2 ≤ t) :
    deletionGamma (completeBipartiteGraph (Fin t) (Fin t)) = 2 / ((t : ℝ) + 1) := by
  have ht_cast : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hsub_ne : (t : ℝ) - 1 ≠ 0 := by linarith
  have hadd_ne : (t : ℝ) + 1 ≠ 0 := by linarith
  rw [deletionGamma_def, Fintype.card_sum, Fintype.card_fin,
    card_edgeFinset_completeBipartiteGraph_fin]
  push_cast
  have hnum : (t : ℝ) + (t : ℝ) - 2 = 2 * ((t : ℝ) - 1) := by ring
  have hden : (t : ℝ) * (t : ℝ) - 1 = ((t : ℝ) + 1) * ((t : ℝ) - 1) := by ring
  rw [hnum, hden, mul_div_mul_right 2 ((t : ℝ) + 1) hsub_ne]

end DeletionGammaProps

/-! ### 2. Bernoulli expectation and edge-deletion helpers -/

section DeletionHelpers

/-- Expectation of `#A` under `Finset.bernoulliWeight p F` over `A ∈ F.powerset` equals `p * #F`. -/
private lemma sum_bernoulliWeight_mul_card {α : Type*} [DecidableEq α] (p : ℝ) (F : Finset α) :
    ∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * (#A : ℝ) = p * (#F : ℝ) := by
  have hcard_eq : ∀ A ∈ F.powerset,
      (#A : ℝ) = ∑ e ∈ F, if e ∈ A then (1 : ℝ) else 0 := fun A hA ↦ by
    have hfilter : F.filter (fun e ↦ e ∈ A) = A := by
      ext e
      simp only [Finset.mem_filter]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_powerset.mp hA h, h⟩⟩
    conv_lhs => rw [← hfilter, Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  have hcongr : ∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * (#A : ℝ) =
      ∑ A ∈ F.powerset, Finset.bernoulliWeight p F A *
        ∑ e ∈ F, if e ∈ A then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun A hA ↦ by rw [hcard_eq A hA]
  rw [hcongr]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have he_sum : ∀ e ∈ F,
      ∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * (if e ∈ A then (1 : ℝ) else 0) = p := by
    intro e he
    have hterm : ∀ A ∈ F.powerset,
        Finset.bernoulliWeight p F A * (if e ∈ A then (1 : ℝ) else 0) =
          if ({e} : Finset α) ⊆ A then Finset.bernoulliWeight p F A else 0 := fun A _ ↦ by
      simp only [Finset.singleton_subset_iff]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
      Finset.sum_bernoulliWeight_filter_subset p (Finset.singleton_subset_iff.mpr he),
      Finset.card_singleton, pow_one]
  rw [Finset.sum_congr rfl he_sum, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- First-moment upper-tail realization: if `0 ≤ p ≤ 1` and `c` is at most the Bernoulli-weighted
expectation of `φ` on `F.powerset`, then some `A ∈ F.powerset` satisfies `c ≤ φ A`. -/
private lemma exists_mem_powerset_ge_of_le_sum_bernoulliWeight {α : Type*} [DecidableEq α]
    {p c : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (F : Finset α) {φ : Finset α → ℝ}
    (hle : c ≤ ∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * φ A) :
    ∃ A ∈ F.powerset, c ≤ φ A := by
  by_contra! hlt
  have hpos_ex : ∃ A₀ ∈ F.powerset, 0 < Finset.bernoulliWeight p F A₀ := by
    by_contra! hnonpos
    have hsum_le : ∑ A ∈ F.powerset, Finset.bernoulliWeight p F A ≤ 0 :=
      Finset.sum_nonpos hnonpos
    rw [Finset.sum_bernoulliWeight_powerset] at hsum_le
    linarith
  obtain ⟨A₀, hA₀, hw₀⟩ := hpos_ex
  have hsum_lt : ∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * φ A < c := calc
    ∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * φ A
      < ∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * c :=
        Finset.sum_lt_sum
          (fun A hA ↦ mul_le_mul_of_nonneg_left (hlt A hA).le
            (Finset.bernoulliWeight_nonneg hp₀ hp₁ F A))
          ⟨A₀, hA₀, mul_lt_mul_of_pos_left (hlt A₀ hA₀) hw₀⟩
    _ = c := by rw [← Finset.sum_mul, Finset.sum_bernoulliWeight_powerset, one_mul]
  exact hsum_lt.not_ge hle

/-- Every subset `A ⊆ G₀.edgeFinset` generates an `edgeSampleGraph A` satisfying
`edgeSampleGraph A ≤ G₀` and `(edgeSampleGraph A).edgeFinset = A`. -/
private lemma edgeSampleGraph_le_and_edgeFinset_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G₀ : SimpleGraph V} [DecidableRel G₀.Adj] {A : Finset (Sym2 V)}
    (hA : A ⊆ G₀.edgeFinset) :
    edgeSampleGraph A ≤ G₀ ∧ (edgeSampleGraph A).edgeFinset = A := by
  refine ⟨fun u v hadj ↦ mem_edgeFinset.mp (hA (edgeSampleGraph_adj.mp hadj).1), ?_⟩
  ext e
  rcases e with ⟨u, v⟩
  rw [mem_edgeFinset, mem_edgeSet, edgeSampleGraph_adj]
  refine ⟨fun h ↦ h.1, fun heA ↦ ⟨heA, G₀.ne_of_adj (mem_edgeFinset.mp (hA heA))⟩⟩

/-- Expected count of active embeddings `f ∈ embSet` whose mapped edge set lies in `A`, bounded by
`(2 * n) ^ |W| * p ^ #K.edgeFinset`. -/
private lemma sum_bernoulliWeight_activeEmbs_le {W : Type*} [Fintype W]
    (K : SimpleGraph W) [DecidableRel K.Adj] {n : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin n) (Fin n)).Adj]
    {p : ℝ} (hp₀ : 0 ≤ p) :
    let E₀ := (completeBipartiteGraph (Fin n) (Fin n)).edgeFinset
    let embSet : Finset (W ↪ Fin n ⊕ Fin n) :=
      Finset.univ.filter fun f : W ↪ Fin n ⊕ Fin n ↦ K.edgeFinset.image (Sym2.map ⇑f) ⊆ E₀
    ∑ A ∈ E₀.powerset, Finset.bernoulliWeight p E₀ A *
        (#(embSet.filter fun f : W ↪ Fin n ⊕ Fin n ↦
          K.edgeFinset.image (Sym2.map ⇑f) ⊆ A) : ℝ) ≤
      (2 * (n : ℝ)) ^ Fintype.card W * p ^ #K.edgeFinset := by
  classical
  intro E₀ embSet
  have hcast : ∀ A : Finset (Sym2 (Fin n ⊕ Fin n)),
      (#(embSet.filter fun f : W ↪ Fin n ⊕ Fin n ↦
          K.edgeFinset.image (Sym2.map ⇑f) ⊆ A) : ℝ) =
        ∑ f ∈ embSet, if K.edgeFinset.image (Sym2.map ⇑f) ⊆ A then (1 : ℝ) else 0 := fun A ↦ by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  simp_rw [hcast, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hf_eq : ∀ f ∈ embSet,
      ∑ A ∈ E₀.powerset, Finset.bernoulliWeight p E₀ A *
        (if K.edgeFinset.image (Sym2.map f) ⊆ A then (1 : ℝ) else 0) = p ^ #K.edgeFinset := by
    intro f hf
    have hf_sub : K.edgeFinset.image (Sym2.map f) ⊆ E₀ := (Finset.mem_filter.mp hf).2
    have hterm : ∀ A ∈ E₀.powerset,
        Finset.bernoulliWeight p E₀ A *
          (if K.edgeFinset.image (Sym2.map f) ⊆ A then (1 : ℝ) else 0) =
        if K.edgeFinset.image (Sym2.map f) ⊆ A then Finset.bernoulliWeight p E₀ A else 0 :=
      fun _ _ ↦ by split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
      Finset.sum_bernoulliWeight_filter_subset p hf_sub,
      Finset.card_image_of_injective _ (Sym2.map.injective f.injective)]
  rw [Finset.sum_congr rfl hf_eq, Finset.sum_const, nsmul_eq_mul]
  have hcard_emb : #embSet ≤ (2 * n) ^ Fintype.card W := calc
    #embSet ≤ #(Finset.univ : Finset (W ↪ Fin n ⊕ Fin n)) := Finset.card_filter_le _ _
    _ = Fintype.card (W ↪ Fin n ⊕ Fin n) := Finset.card_univ
    _ = (Fintype.card (Fin n ⊕ Fin n)).descFactorial (Fintype.card W) :=
      Fintype.card_embedding_eq
    _ ≤ (Fintype.card (Fin n ⊕ Fin n)) ^ Fintype.card W := Nat.descFactorial_le_pow _ _
    _ = (2 * n) ^ Fintype.card W := by
      rw [Fintype.card_sum, Fintype.card_fin, two_mul]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp₀ _)
  exact_mod_cast hcard_emb

/-- Real-power algebraic bound `(2 * n) ^ v * (c₀ * n ^ (-γ)) ^ e ≤ 2 ^ v * c₀ ^ 2 * n ^ (2 - γ)`
for `1 ≤ n`, `0 ≤ c₀ ≤ 1`, `2 ≤ e`, and `deletionGamma K ≤ γ`. -/
private lemma copy_expectation_term_le {W : Type*} [Fintype W]
    {K : SimpleGraph W} [DecidableRel K.Adj] {n : ℕ} {c₀ γ : ℝ}
    (hn : 1 ≤ n) (hc₀_nonneg : 0 ≤ c₀) (hc₀_le : c₀ ≤ 1)
    (hK : 2 ≤ #K.edgeFinset) (hγ : deletionGamma K ≤ γ) :
    (2 * (n : ℝ)) ^ Fintype.card W * (c₀ * (n : ℝ) ^ (-γ)) ^ #K.edgeFinset ≤
      (2 : ℝ) ^ Fintype.card W * c₀ ^ 2 * (n : ℝ) ^ (2 - γ) := by
  set v : ℕ := Fintype.card W
  set e : ℕ := #K.edgeFinset
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have he_cast : (2 : ℝ) ≤ (e : ℝ) := by exact_mod_cast hK
  have hexp_le : (v : ℝ) - γ * (e : ℝ) ≤ 2 - γ := by
    have hden_pos : (0 : ℝ) < (e : ℝ) - 1 := by linarith
    have hdiv : ((v : ℝ) - 2) / ((e : ℝ) - 1) ≤ γ := by
      simpa only [deletionGamma_def, v, e] using hγ
    have hmul : (v : ℝ) - 2 ≤ γ * ((e : ℝ) - 1) := (div_le_iff₀ hden_pos).mp hdiv
    linarith
  have hnpow : (n : ℝ) ^ v * ((n : ℝ) ^ (-γ)) ^ e ≤ (n : ℝ) ^ (2 - γ) := by
    rw [← Real.rpow_natCast (n : ℝ) v, ← Real.rpow_natCast ((n : ℝ) ^ (-γ)) e,
      ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]
    have hexp_eq : (v : ℝ) + -γ * (e : ℝ) = (v : ℝ) - γ * (e : ℝ) := by ring
    rw [hexp_eq]
    exact Real.rpow_le_rpow_of_exponent_le hn1 hexp_le
  have hc₀_pow : c₀ ^ e ≤ c₀ ^ 2 := pow_le_pow_of_le_one hc₀_nonneg hc₀_le hK
  calc
    (2 * (n : ℝ)) ^ v * (c₀ * (n : ℝ) ^ (-γ)) ^ e
      = (2 : ℝ) ^ v * (c₀ ^ e * ((n : ℝ) ^ v * ((n : ℝ) ^ (-γ)) ^ e)) := by
          rw [mul_pow, mul_pow]; ring
    _ ≤ (2 : ℝ) ^ v * (c₀ ^ 2 * (n : ℝ) ^ (2 - γ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul hc₀_pow hnpow (by positivity) (by positivity)
    _ = (2 : ℝ) ^ v * c₀ ^ 2 * (n : ℝ) ^ (2 - γ) := by ring

end DeletionHelpers

/-! ### 3. Main deletion-method theorems -/

section DeletionMain
universe u v

/-- Probabilistic deletion-method lower bound for finite families of forbidden graphs: for any
finite nonempty family `H : ∀ i : ι, SimpleGraph (W i)` of finite simple graphs each having at
least `2` edges, there exist constants `c > 0` and `n₀ : ℕ` such that every `n > n₀` there is a
subgraph `G ≤ completeBipartiteGraph (Fin n) (Fin n)` containing no `H i` as a subgraph and having
at least `c * (n : ℝ) ^ (2 - γ)` edges, where
`γ = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ deletionGamma (H i))`. -/
theorem exists_bipartite_free_card_edgeFinset_ge {ι : Type*} [Fintype ι] [Nonempty ι]
    {W : ι → Type*} [∀ i, Fintype (W i)]
    (H : ∀ i, SimpleGraph (W i)) [∀ i, DecidableRel (H i).Adj]
    (hH : ∀ i, 2 ≤ #(H i).edgeFinset) :
    ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧
      ∀ n : ℕ, n₀ < n →
        ∃ (G : SimpleGraph (Fin n ⊕ Fin n)), ∃ _ : DecidableRel G.Adj,
          G ≤ completeBipartiteGraph (Fin n) (Fin n) ∧
          (∀ i : ι, (H i).Free G) ∧
          c * (n : ℝ) ^ (2 - Finset.univ.sup' Finset.univ_nonempty
            fun i ↦ deletionGamma (H i)) ≤ (#G.edgeFinset : ℝ) := by
  classical
  set γ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ deletionGamma (H i)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hγ_pos : 0 < γ :=
    lt_of_lt_of_le (deletionGamma_pos (hH i₀))
      (Finset.le_sup' (fun i ↦ deletionGamma (H i)) (Finset.mem_univ i₀))
  set S : ℝ := ∑ i : ι, (2 : ℝ) ^ Fintype.card (W i)
  have hS_ge_one : 1 ≤ S := calc
    (1 : ℝ) ≤ (2 : ℝ) ^ Fintype.card (W i₀) := one_le_pow₀ (by norm_num)
    _ ≤ S := Finset.single_le_sum (f := fun i : ι ↦ (2 : ℝ) ^ Fintype.card (W i))
      (fun _ _ ↦ by positivity) (Finset.mem_univ i₀)
  have hS_pos : 0 < S := by linarith
  set c₀ : ℝ := 1 / (2 * S)
  have hc₀_pos : 0 < c₀ := div_pos one_pos (by linarith)
  have hc₀_le_one : c₀ ≤ 1 := by
    rw [div_le_one (by linarith : (0 : ℝ) < 2 * S)]
    linarith
  have hSc₀ : S * c₀ = 1 / 2 := by
    dsimp only [c₀]
    field_simp [hS_pos.ne']
  refine ⟨c₀ / 2, 0, half_pos hc₀_pos, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_cast_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_cast_pos : (0 : ℝ) < (n : ℝ) := by linarith
  set p : ℝ := c₀ * (n : ℝ) ^ (-γ)
  have hp₀ : 0 ≤ p := by positivity
  have hp₁ : p ≤ 1 := by
    have hrpow_le : (n : ℝ) ^ (-γ) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn_cast_one (by linarith : -γ ≤ 0)
    calc
      p = c₀ * (n : ℝ) ^ (-γ) := rfl
      _ ≤ 1 * 1 := mul_le_mul hc₀_le_one hrpow_le (by positivity) zero_le_one
      _ = 1 := one_mul 1
  set E₀ : Finset (Sym2 (Fin n ⊕ Fin n)) := (completeBipartiteGraph (Fin n) (Fin n)).edgeFinset
  let embSet : ∀ i : ι, Finset (W i ↪ Fin n ⊕ Fin n) := fun i ↦
    Finset.univ.filter fun f : W i ↪ Fin n ⊕ Fin n ↦ (H i).edgeFinset.image (Sym2.map ⇑f) ⊆ E₀
  let activeEmbs : ∀ i : ι, Finset (Sym2 (Fin n ⊕ Fin n)) → Finset (W i ↪ Fin n ⊕ Fin n) :=
    fun i A ↦ (embSet i).filter fun f : W i ↪ Fin n ⊕ Fin n ↦
      (H i).edgeFinset.image (Sym2.map ⇑f) ⊆ A
  have hexp_edges :
      ∑ A ∈ E₀.powerset, Finset.bernoulliWeight p E₀ A * (#A : ℝ) =
        c₀ * (n : ℝ) ^ (2 - γ) := by
    rw [sum_bernoulliWeight_mul_card p E₀, card_edgeFinset_completeBipartiteGraph_fin]
    dsimp only [p]
    push_cast
    have hn2 : (n : ℝ) * (n : ℝ) = (n : ℝ) ^ (2 : ℝ) := by
      rw [← sq, ← Real.rpow_natCast]; norm_num
    rw [hn2, mul_assoc, ← Real.rpow_add hn_cast_pos]
    congr 2
    ring
  have hexp_copies :
      ∑ A ∈ E₀.powerset, Finset.bernoulliWeight p E₀ A *
          (∑ i : ι, (#(activeEmbs i A) : ℝ)) ≤
        (1 / 2) * c₀ * (n : ℝ) ^ (2 - γ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      ∑ i : ι, ∑ A ∈ E₀.powerset, Finset.bernoulliWeight p E₀ A * (#(activeEmbs i A) : ℝ)
        ≤ ∑ i : ι, (2 * (n : ℝ)) ^ Fintype.card (W i) * p ^ #(H i).edgeFinset :=
          Finset.sum_le_sum fun i _ ↦ sum_bernoulliWeight_activeEmbs_le (H i) hp₀
      _ ≤ ∑ i : ι, (2 : ℝ) ^ Fintype.card (W i) * c₀ ^ 2 * (n : ℝ) ^ (2 - γ) :=
          Finset.sum_le_sum fun i _ ↦ copy_expectation_term_le hn1 hc₀_pos.le hc₀_le_one (hH i)
            (Finset.le_sup' (fun j ↦ deletionGamma (H j)) (Finset.mem_univ i))
      _ = S * c₀ ^ 2 * (n : ℝ) ^ (2 - γ) := by
          simp_rw [mul_assoc, ← Finset.sum_mul]
          rfl
      _ = (1 / 2) * c₀ * (n : ℝ) ^ (2 - γ) := by
          have h1 : S * c₀ ^ 2 = (S * c₀) * c₀ := by ring
          rw [h1, hSc₀]
  let φ : Finset (Sym2 (Fin n ⊕ Fin n)) → ℝ :=
    fun A ↦ (#A : ℝ) - ∑ i : ι, (#(activeEmbs i A) : ℝ)
  have hexp_diff : (c₀ / 2) * (n : ℝ) ^ (2 - γ) ≤
      ∑ A ∈ E₀.powerset, Finset.bernoulliWeight p E₀ A * φ A := by
    have hsplit : ∑ A ∈ E₀.powerset, Finset.bernoulliWeight p E₀ A * φ A =
        (∑ A ∈ E₀.powerset, Finset.bernoulliWeight p E₀ A * (#A : ℝ)) -
          ∑ A ∈ E₀.powerset, Finset.bernoulliWeight p E₀ A *
            (∑ i : ι, (#(activeEmbs i A) : ℝ)) := by
      simp_rw [φ, mul_sub, Finset.sum_sub_distrib]
    rw [hsplit, hexp_edges]
    linarith
  obtain ⟨A, hA_mem, hφA⟩ :=
    exists_mem_powerset_ge_of_le_sum_bernoulliWeight hp₀ hp₁ E₀ hexp_diff
  have hA_sub : A ⊆ E₀ := Finset.mem_powerset.mp hA_mem
  let eStar : ∀ i : ι, Sym2 (W i) := fun i ↦
    (Finset.card_pos.mp (lt_of_lt_of_le zero_lt_two (hH i))).choose
  have heStar_mem : ∀ i : ι, eStar i ∈ (H i).edgeFinset := fun i ↦
    (Finset.card_pos.mp (lt_of_lt_of_le zero_lt_two (hH i))).choose_spec
  let D : Finset (Sym2 (Fin n ⊕ Fin n)) :=
    Finset.univ.biUnion fun i : ι ↦
      (activeEmbs i A).image fun f : W i ↪ Fin n ⊕ Fin n ↦ Sym2.map ⇑f (eStar i)
  have hD_card : #D ≤ ∑ i : ι, #(activeEmbs i A) :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ ↦ Finset.card_image_le)
  have hAD_sub : A \ D ⊆ E₀ := sdiff_subset.trans hA_sub
  obtain ⟨hG_le, hG_edges⟩ := edgeSampleGraph_le_and_edgeFinset_eq hAD_sub
  refine ⟨edgeSampleGraph (A \ D), inferInstance, hG_le, ?_, ?_⟩
  · intro i ⟨φ_copy⟩
    let f : W i ↪ Fin n ⊕ Fin n := φ_copy.toEmbedding
    have hf_sub_AD : (H i).edgeFinset.image (Sym2.map f) ⊆ A \ D := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨⟨u, w⟩, huw, rfl⟩
      rw [mem_edgeFinset, mem_edgeSet] at huw
      exact (edgeSampleGraph_adj.mp (φ_copy.toHom.map_adj huw)).1
    have hf_emb : f ∈ embSet i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ f, hf_sub_AD.trans hAD_sub⟩
    have hf_act : f ∈ activeEmbs i A :=
      Finset.mem_filter.mpr ⟨hf_emb, hf_sub_AD.trans sdiff_subset⟩
    have hmem_D : Sym2.map f (eStar i) ∈ D :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hf_act⟩
    have hmem_AD : Sym2.map f (eStar i) ∈ A \ D :=
      hf_sub_AD (Finset.mem_image_of_mem _ (heStar_mem i))
    exact (Finset.mem_sdiff.mp hmem_AD).2 hmem_D
  · have hsub_union : A ⊆ (A \ D) ∪ D := fun x hx ↦ by
      by_cases hxD : x ∈ D <;> simp [hx, hxD]
    have hA_le_add : #A ≤ #(A \ D) + #D :=
      (Finset.card_le_card hsub_union).trans (Finset.card_union_le _ _)
    have hA_real : (#A : ℝ) ≤ (#(edgeSampleGraph (A \ D)).edgeFinset : ℝ) + (#D : ℝ) := by
      rw [hG_edges]
      exact_mod_cast hA_le_add
    have hD_real : (#D : ℝ) ≤ ∑ i : ι, (#(activeEmbs i A) : ℝ) := by
      exact_mod_cast hD_card
    dsimp only [φ] at hφA
    linarith

/-- Canonical isomorphism `H.comap Equiv.ulift ≃g H` lifting the vertex type across universes. -/
private def uliftComapIso {W : Type u} (H : SimpleGraph W) :
    H.comap (Equiv.ulift.{v, u} : ULift.{v} W ≃ W) ≃g H where
  toEquiv := Equiv.ulift
  map_rel_iff' := Iff.rfl

/-- Two-graph specialization of the probabilistic deletion-method lower bound: for any two finite
simple graphs `H₁` and `H₂` with `2 ≤ #H₁.edgeFinset` and `2 ≤ #H₂.edgeFinset`, there exist
constants `c > 0` and `n₀ : ℕ` such that every `n > n₀` admits a subgraph
`G ≤ completeBipartiteGraph (Fin n) (Fin n)` that is both `H₁`-free and `H₂`-free and satisfies
`c * (n : ℝ) ^ (2 - max (deletionGamma H₁) (deletionGamma H₂)) ≤ (#G.edgeFinset : ℝ)`. -/
theorem exists_bipartite_free_pair_card_edgeFinset_ge {W₁ : Type u} {W₂ : Type v}
    [Fintype W₁] [Fintype W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (hH₁ : 2 ≤ #H₁.edgeFinset) (hH₂ : 2 ≤ #H₂.edgeFinset) :
    ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧
      ∀ n : ℕ, n₀ < n →
        ∃ (G : SimpleGraph (Fin n ⊕ Fin n)), ∃ _ : DecidableRel G.Adj,
          G ≤ completeBipartiteGraph (Fin n) (Fin n) ∧
          H₁.Free G ∧
          H₂.Free G ∧
          c * (n : ℝ) ^ (2 - max (deletionGamma H₁) (deletionGamma H₂)) ≤ (#G.edgeFinset : ℝ) := by
  let W : Bool → Type (max u v) := fun b ↦
    match b with
    | true => ULift.{v} W₁
    | false => ULift.{u} W₂
  let _ : ∀ b : Bool, Fintype (W b) := fun b ↦
    match b with
    | true => inferInstanceAs (Fintype (ULift.{v} W₁))
    | false => inferInstanceAs (Fintype (ULift.{u} W₂))
  let H : ∀ b : Bool, SimpleGraph (W b) := fun b ↦
    match b with
    | true => H₁.comap Equiv.ulift
    | false => H₂.comap Equiv.ulift
  let _ : ∀ b : Bool, DecidableRel (H b).Adj := fun b ↦
    match b with
    | true => inferInstanceAs (DecidableRel (H₁.comap Equiv.ulift).Adj)
    | false => inferInstanceAs (DecidableRel (H₂.comap Equiv.ulift).Adj)
  have e₁ : H true ≃g H₁ := uliftComapIso.{u, v} H₁
  have e₂ : H false ≃g H₂ := uliftComapIso.{v, u} H₂
  have hH_pair : ∀ b : Bool, 2 ≤ #(H b).edgeFinset := fun b ↦
    match b with
    | true => by simpa only [e₁.card_edgeFinset_eq] using hH₁
    | false => by simpa only [e₂.card_edgeFinset_eq] using hH₂
  obtain ⟨c, n₀, hc, hall⟩ := exists_bipartite_free_card_edgeFinset_ge H hH_pair
  have hsup_eq :
      (Finset.univ.sup' Finset.univ_nonempty fun b : Bool ↦ deletionGamma (H b)) =
        max (deletionGamma H₁) (deletionGamma H₂) := by
    refine le_antisymm (Finset.sup'_le _ _ fun b _ ↦ ?_) (max_le ?_ ?_)
    · cases b
      · exact (deletionGamma_eq_of_iso e₂).trans_le (le_max_right _ _)
      · exact (deletionGamma_eq_of_iso e₁).trans_le (le_max_left _ _)
    · exact (deletionGamma_eq_of_iso e₁).symm.trans_le
        (Finset.le_sup' (fun b : Bool ↦ deletionGamma (H b)) (Finset.mem_univ true))
    · exact (deletionGamma_eq_of_iso e₂).symm.trans_le
        (Finset.le_sup' (fun b : Bool ↦ deletionGamma (H b)) (Finset.mem_univ false))
  refine ⟨c, n₀, hc, fun n hn ↦ ?_⟩
  obtain ⟨G, inst, hG_le, hfree, hcard⟩ := hall n hn
  rw [hsup_eq] at hcard
  exact ⟨G, inst, hG_le, (free_congr e₁ .refl).mp (hfree true),
    (free_congr e₂ .refl).mp (hfree false), hcard⟩

/-- Deletion-method lower bound on `bipartiteInducedExtremalNumber n n H₁ H₂`: for any two finite
simple graphs `H₁` and `H₂` with `2 ≤ #H₁.edgeFinset` and `2 ≤ #H₂.edgeFinset`, there exist
constants `c > 0` and `n₀ : ℕ` such that every `n > n₀` satisfies
`c * (n : ℝ) ^ (2 - max (deletionGamma H₁) (deletionGamma H₂)) ≤`
`(bipartiteInducedExtremalNumber n n H₁ H₂ : ℝ)`. -/
theorem exists_bipartiteInducedExtremalNumber_ge_of_deletionGamma {W₁ : Type u} {W₂ : Type v}
    [Fintype W₁] [Fintype W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (hH₁ : 2 ≤ #H₁.edgeFinset) (hH₂ : 2 ≤ #H₂.edgeFinset) :
    ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧
      ∀ n : ℕ, n₀ < n →
        c * (n : ℝ) ^ (2 - max (deletionGamma H₁) (deletionGamma H₂)) ≤
          (bipartiteInducedExtremalNumber n n H₁ H₂ : ℝ) := by
  obtain ⟨c, n₀, hc, hall⟩ := exists_bipartite_free_pair_card_edgeFinset_ge hH₁ hH₂
  refine ⟨c, n₀, hc, fun n hn ↦ ?_⟩
  obtain ⟨G, _, hG_le, hH₁_free, hH₂_free, hcard⟩ := hall n hn
  have hH₂_not_ind : ¬ (H₂ ⊴ G) := fun hind ↦ hH₂_free hind.isContained
  have hle_ext : #G.edgeFinset ≤ bipartiteInducedExtremalNumber n n H₁ H₂ := by
    simpa only [Fintype.card_fin] using
      card_edgeFinset_le_bipartiteInducedExtremalNumber hG_le hH₁_free hH₂_not_ind
  exact hcard.trans (by exact_mod_cast hle_ext)

/-- Specialization of `exists_bipartiteInducedExtremalNumber_ge_of_deletionGamma` to the pair
`completeBipartiteGraph (Fin t) (Fin t)` and `augmentedHedgehogGraph k d r` when `r + 2 ≤ d ≤ k`
and `2 ≤ t`. -/
theorem exists_bipartiteInducedExtremalNumber_ge_augmentedHedgehogGraph
    {k d r t : ℕ} (hrd : r + 2 ≤ d) (hdk : d ≤ k) (ht : 2 ≤ t) :
    ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧
      ∀ n : ℕ, n₀ < n →
        c * (n : ℝ) ^ (2 - max (2 / ((t : ℝ) + 1))
          (deletionGamma (augmentedHedgehogGraph k d r))) ≤
          (bipartiteInducedExtremalNumber n n
            (completeBipartiteGraph (Fin t) (Fin t)) (augmentedHedgehogGraph k d r) : ℝ) := by
  let _ : DecidableRel (completeBipartiteGraph (Fin t) (Fin t)).Adj := Classical.decRel _
  have hK : 2 ≤ #(completeBipartiteGraph (Fin t) (Fin t)).edgeFinset :=
    two_le_card_edgeFinset_completeBipartiteGraph (by nlinarith)
  have hW : 2 ≤ #(augmentedHedgehogGraph k d r).edgeFinset :=
    two_le_card_edgeFinset_augmentedHedgehogGraph hrd hdk
  obtain ⟨c, n₀, hc, hall⟩ := exists_bipartiteInducedExtremalNumber_ge_of_deletionGamma hK hW
  rw [deletionGamma_completeBipartiteGraph ht] at hall
  exact ⟨c, n₀, hc, hall⟩

/-- Sharpness of the two-edge hypothesis `2 ≤ #H.edgeFinset`: the single-edge graph
`⊤ : SimpleGraph (Fin 2)` satisfies `#(⊤ : SimpleGraph (Fin 2)).edgeFinset = 1`, yet for every
real exponent `γ : ℝ` there do not exist `c > 0` and `n₀ : ℕ` such that every `n > n₀` admits a
`(⊤ : SimpleGraph (Fin 2))`-free subgraph `G ≤ completeBipartiteGraph (Fin n) (Fin n)` with at
least `c * (n : ℝ) ^ (2 - γ)` edges. -/
theorem not_exists_bipartite_free_card_edgeFinset_ge_top_fin_two :
    #(⊤ : SimpleGraph (Fin 2)).edgeFinset = 1 ∧
      ∀ γ : ℝ, ¬ ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧
        ∀ n : ℕ, n₀ < n →
          ∃ (G : SimpleGraph (Fin n ⊕ Fin n)), ∃ _ : DecidableRel G.Adj,
            G ≤ completeBipartiteGraph (Fin n) (Fin n) ∧
            (⊤ : SimpleGraph (Fin 2)).Free G ∧
            c * (n : ℝ) ^ (2 - γ) ≤ (#G.edgeFinset : ℝ) := by
  refine ⟨by decide, fun γ ⟨c, n₀, hc, hall⟩ ↦ ?_⟩
  obtain ⟨G, _, _, hfree, hcard⟩ := hall (n₀ + 1) (by omega)
  have hedge_zero : #G.edgeFinset = 0 := by
    by_contra hpos
    obtain ⟨⟨u, v⟩, he⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hpos)
    have hadj : G.Adj u v := mem_edgeFinset.mp he
    have huv : u ≠ v := G.ne_of_adj hadj
    let f : Fin 2 ↪ Fin (n₀ + 1) ⊕ Fin (n₀ + 1) :=
      { toFun := fun i ↦ if i = 0 then u else v
        inj' := fun i j hij ↦ by
          fin_cases i <;> fin_cases j
          · rfl
          · exact False.elim (huv hij)
          · exact False.elim (huv hij.symm)
          · rfl }
    refine hfree (isContained_iff_exists_le_comap.mpr ⟨f, fun i j hij ↦ ?_⟩)
    fin_cases i <;> fin_cases j
    · exact False.elim ((top_adj 0 0).mp hij rfl)
    · exact hadj
    · exact hadj.symm
    · exact False.elim ((top_adj 1 1).mp hij rfl)
  have hpos_lhs : 0 < c * ((n₀ + 1 : ℕ) : ℝ) ^ (2 - γ) :=
    mul_pos hc (Real.rpow_pos_of_pos (by positivity) _)
  rw [hedge_zero, Nat.cast_zero] at hcard
  linarith

end DeletionMain

end Papers.arxiv_2401_11296
