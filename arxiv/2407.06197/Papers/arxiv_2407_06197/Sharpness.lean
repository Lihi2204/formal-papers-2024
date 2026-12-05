module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sathyanarayanan Rengaswami, Theodora
   Bourni, Vasileios Maroulas, "On the Relation between Graph Ricci Curvature and Community
   Structure", arXiv:2407.06197 (v1), https://arxiv.org/abs/2407.06197. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2407_06197.MainTheorem

/-!
# Section 5 Proposition 5.1, Exact Curvature, Counterexamples, and Non-Vacuity

Formalizes Section 5 of `arXiv:2407.06197v1` under standard Lean axioms, together with exact
curvature analysis, errata counterexamples, and joint non-vacuity witnesses:
- Prism construction (`posCurvGraph`, `posCurvGraphIsoBoxProd`, `prop_pos_curv`,
  `posCurvGraph_lazyOllivierRicci_eq`) and $\alpha < 1/(n+1)$ / $\alpha = 0$ counterexamples
  (`errata_posCurvGraph_alpha_zero`, `errata_posCurvGraph_bound_counterexample`).
- Full-star construction (`posCurvStarGraph`, `prop_pos_curv_star_pos`, `prop_pos_curv_all_alpha`)
  proving Proposition 5.1 for all $n \ge 2$ and all $\alpha \in [0, 1)$, including $\alpha = 0$.
- Unordered-size counterexample (`unorderedCounterexampleGraph`,
  `errata_unordered_sizes_counterexample`) and joint non-vacuity witnesses
  (`nonvacuity_main_thm_witness`, `nonvacuity_main_thm_partition_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2407_06197

open SimpleGraph MeasureTheory
open scoped BigOperators Sym2

private lemma dist_eq_one_of_adj {V : Type*} (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    (G.dist u v : ℝ) = 1 := by
  rw [SimpleGraph.dist_eq_one_iff_adj.2 h]; norm_cast

private lemma sum_const_of_ne {n : ℕ} (i₀ : Fin n) (c : ℝ) :
    (∑ i : Fin n, if i ≠ i₀ then c else 0) = ((n : ℝ) - 1) * c := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
  have h : ∀ x ∈ Finset.univ.erase i₀, (if x ≠ i₀ then c else 0) = c := fun x hx ↦
    ite_eq_left_iff.2 fun he ↦ (he (Finset.ne_of_mem_erase hx)).elim
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
    Finset.card_fin, nsmul_eq_mul, Nat.cast_sub (Fin.pos i₀), Nat.cast_one]

private lemma isCommunity_image {α β : Type*} [DecidableEq β] {G : SimpleGraph β}
    {s : Finset α} (hs : s.Nonempty) (f : α → β) (hadj : ∀ i j, i ≠ j → G.Adj (f i) (f j)) :
    IsCommunity G (s.image f) :=
  ⟨hs.image f, fun _ hu _ hv huv ↦ by
    rcases Finset.mem_image.1 hu with ⟨i, _, rfl⟩; rcases Finset.mem_image.1 hv with ⟨j, _, rfl⟩
    exact hadj i j fun h ↦ huv (congrArg f h)⟩

private lemma isCommunity_map {α β : Type*} {G : SimpleGraph β} {s : Finset α} (hs : s.Nonempty)
    (f : α ↪ β) (hadj : ∀ i j, i ≠ j → G.Adj (f i) (f j)) : IsCommunity G (s.map f) :=
  ⟨hs.map, fun _ hu _ hv huv ↦ by
    rcases Finset.mem_map.1 hu with ⟨i, _, rfl⟩; rcases Finset.mem_map.1 hv with ⟨j, _, rfl⟩
    exact hadj i j fun h ↦ huv (congrArg f h)⟩

private lemma card_intercommunityEdgesBetween_sum {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n))
    [DecidableRel G.Adj] (f g : Fin n → Fin n) (hinj : Function.Injective fun k ↦ (f k, g k))
    (hiff : ∀ i j, G.Adj (Sum.inl i) (Sum.inr j) ↔ ∃ k, f k = i ∧ g k = j) :
    (intercommunityEdgesBetween G (leftCommunityFinset n) (rightCommunityFinset n)).card = n := by
  let emb : Fin n ↪ Sym2 (Fin n ⊕ Fin n) :=
    ⟨fun k ↦ s(Sum.inl (f k), Sum.inr (g k)), fun _ _ h ↦ by
      rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact hinj (Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2))
      · nomatch h1⟩
  have heq : intercommunityEdgesBetween G (leftCommunityFinset n) (rightCommunityFinset n) =
      Finset.univ.map emb := by
    ext e; rw [mem_intercommunityEdgesBetween, Finset.mem_map]; constructor
    · rintro ⟨hadj, u, hu, v, hv, rfl⟩
      rcases (mem_leftCommunityFinset n u).1 hu with ⟨i, rfl⟩
      rcases (mem_rightCommunityFinset n v).1 hv with ⟨j, rfl⟩
      rcases (hiff i j).1 (SimpleGraph.mem_edgeFinset.1 hadj) with ⟨k, rfl, rfl⟩
      exact ⟨k, Finset.mem_univ k, rfl⟩
    · rintro ⟨k, _, rfl⟩
      exact ⟨SimpleGraph.mem_edgeFinset.2 ((hiff _ _).2 ⟨k, rfl, rfl⟩),
        Sum.inl (f k), (mem_leftCommunityFinset n _).2 ⟨_, rfl⟩,
        Sum.inr (g k), (mem_rightCommunityFinset n _).2 ⟨_, rfl⟩, rfl⟩
  rw [heq, Finset.card_map, Finset.card_fin]

private lemma card_erase_image_union_singleton {n : ℕ} (i : Fin n) (f : Fin n → Fin n ⊕ Fin n)
    (hf : Function.Injective f) (z : Fin n ⊕ Fin n) (hz : z ∉ (Finset.univ.erase i).image f) :
    ((Finset.univ.erase i).image f ∪ {z}).card = n := by
  rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.2 hz), Finset.card_singleton,
    Finset.card_image_of_injective _ hf, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_fin]
  exact Nat.sub_add_cancel (Fin.pos i)

/-! ### 1. Section 5 Proposition 5.1: Prism Graph $K_n \square K_2$ -/

/-- Adjacency relation for the sharpness graph $K_n \square K_2$ of **Proposition 5.1**. -/
def posCurvAdj (n : ℕ) : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → Prop
  | Sum.inl i, Sum.inl j => i ≠ j
  | Sum.inr i, Sum.inr j => i ≠ j
  | Sum.inl i, Sum.inr j => i = j
  | Sum.inr i, Sum.inl j => i = j

instance instDecidableRelPosCurvAdj (n : ℕ) : DecidableRel (posCurvAdj n) := fun u v ↦ by
  cases u <;> cases v <;> dsimp [posCurvAdj] <;> infer_instance

/-- Sharpness graph $K_n \square K_2$ of **Proposition 5.1** (Section 5, p. 10, Figure 4): two
cliques $K_n$ on `Fin n ⊕ Fin n` connected by the $n$ parallel edges `(Sum.inl i, Sum.inr i)`. -/
def posCurvGraph (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj := posCurvAdj n
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h.symm⟩
  loopless := ⟨fun u ↦ by cases u <;> simp [posCurvAdj]⟩

instance instDecidableRelPosCurvGraphAdj (n : ℕ) : DecidableRel (posCurvGraph n).Adj :=
  instDecidableRelPosCurvAdj n

@[simp] theorem posCurvGraph_adj_inl_inl (n : ℕ) (i j : Fin n) :
    (posCurvGraph n).Adj (Sum.inl i) (Sum.inl j) ↔ i ≠ j := Iff.rfl
@[simp] theorem posCurvGraph_adj_inr_inr (n : ℕ) (i j : Fin n) :
    (posCurvGraph n).Adj (Sum.inr i) (Sum.inr j) ↔ i ≠ j := Iff.rfl
@[simp] theorem posCurvGraph_adj_inl_inr (n : ℕ) (i j : Fin n) :
    (posCurvGraph n).Adj (Sum.inl i) (Sum.inr j) ↔ i = j := Iff.rfl
@[simp] theorem posCurvGraph_adj_inr_inl (n : ℕ) (i j : Fin n) :
    (posCurvGraph n).Adj (Sum.inr i) (Sum.inl j) ↔ i = j := Iff.rfl

/-- Canonical graph isomorphism `posCurvGraph n ≃g K_n □ K_2`, sending `Sum.inl i ↦ (i, 0)` and
`Sum.inr i ↦ (i, 1)`. -/
def posCurvGraphIsoBoxProd (n : ℕ) :
    posCurvGraph n ≃g ((⊤ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin 2))) where
  toFun | Sum.inl i => (i, 0) | Sum.inr i => (i, 1)
  invFun p := if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  left_inv | Sum.inl _ => rfl | Sum.inr _ => rfl
  right_inv | (_, j) => by fin_cases j <;> rfl
  map_rel_iff' {a b} := by cases a <;> cases b <;> simp [SimpleGraph.boxProd_adj]

theorem isCommunity_left_posCurvGraph {n : ℕ} (hn : 1 ≤ n) :
    IsCommunity (posCurvGraph n) (leftCommunityFinset n) :=
  isCommunity_map ⟨⟨0, hn⟩, Finset.mem_univ _⟩ _ fun _ _ h ↦ h

theorem isCommunity_right_posCurvGraph {n : ℕ} (hn : 1 ≤ n) :
    IsCommunity (posCurvGraph n) (rightCommunityFinset n) :=
  isCommunity_map ⟨⟨0, hn⟩, Finset.mem_univ _⟩ _ fun _ _ h ↦ h

/-- `posCurvGraph n` has exactly $k = n$ intercommunity edges between its two communities. -/
theorem card_intercommunityEdgesBetween_posCurvGraph (n : ℕ) :
    (intercommunityEdgesBetween (posCurvGraph n)
      (leftCommunityFinset n) (rightCommunityFinset n)).card = n :=
  card_intercommunityEdgesBetween_sum (posCurvGraph n) id id
    (fun _ _ h ↦ (Prod.mk.inj h).1) fun i _ ↦
      ⟨fun h ↦ ⟨i, rfl, h⟩, fun ⟨_, h1, h2⟩ ↦ h1.symm.trans h2⟩

theorem posCurvGraph_neighborFinset_inl (n : ℕ) (i : Fin n) :
    (posCurvGraph n).neighborFinset (Sum.inl i) =
      (Finset.univ.erase i).image Sum.inl ∪ {Sum.inr i} := by
  ext v; cases v <;> simp [Finset.mem_erase, eq_comm]

theorem posCurvGraph_neighborFinset_inr (n : ℕ) (i : Fin n) :
    (posCurvGraph n).neighborFinset (Sum.inr i) =
      (Finset.univ.erase i).image Sum.inr ∪ {Sum.inl i} := by
  ext v; cases v <;> simp [Finset.mem_erase, eq_comm]

theorem posCurvGraph_degree_inl (n : ℕ) (i : Fin n) :
    (posCurvGraph n).degree (Sum.inl i) = n := by
  rw [SimpleGraph.degree, posCurvGraph_neighborFinset_inl]
  exact card_erase_image_union_singleton i Sum.inl Sum.inl_injective _ (by simp)

theorem posCurvGraph_degree_inr (n : ℕ) (i : Fin n) :
    (posCurvGraph n).degree (Sum.inr i) = n := by
  rw [SimpleGraph.degree, posCurvGraph_neighborFinset_inr]
  exact card_erase_image_union_singleton i Sum.inr Sum.inr_injective _ (by simp)

/-- Transference plan $\pi$ of **Equation (12)** (Section 5, p. 10) for $(\mathrm{inl}\,i_0,
\mathrm{inr}\,i_0)$ in `posCurvGraph n`. -/
noncomputable def posCurvCoupling (n : ℕ) (α : ℝ) (i₀ : Fin n) :
    (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℝ :=
  let c := min α ((1 - α) / (n : ℝ))
  fun u v ↦ match u, v with
    | Sum.inl i, Sum.inl j => if i = i₀ ∧ j = i₀ then c else 0
    | Sum.inr i, Sum.inr j => if i = i₀ ∧ j = i₀ then c else 0
    | Sum.inl i, Sum.inr j => if i = j then (if i = i₀ then α - c else (1 - α) / (n : ℝ)) else 0
    | Sum.inr i, Sum.inl j => if i = i₀ ∧ j = i₀ then (1 - α) / (n : ℝ) - c else 0

theorem isDiscreteCoupling_posCurvCoupling {n : ℕ} (i₀ : Fin n) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) : IsDiscreteCoupling
      (lazyNeighborWeight (posCurvGraph n) α (Sum.inl i₀))
      (lazyNeighborWeight (posCurvGraph n) α (Sum.inr i₀))
      (posCurvCoupling n α i₀) := by
  have h1α : 0 ≤ (1 - α) / (n : ℝ) := div_nonneg (by linarith) (Nat.cast_nonneg _)
  have hnn : ∀ u v, 0 ≤ posCurvCoupling n α i₀ u v := fun u v ↦ by
    cases u <;> cases v <;> dsimp [posCurvCoupling] <;> split_ifs
    all_goals first
      | exact le_min hα₀ h1α
      | exact sub_nonneg.2 (min_le_left _ _)
      | exact sub_nonneg.2 (min_le_right _ _)
      | exact h1α
      | exact le_rfl
  refine ⟨hnn, fun u ↦ ?_, fun v ↦ ?_⟩
  · rw [Fintype.sum_sum_type]; cases u with
    | inl i =>
      simp only [posCurvCoupling, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      by_cases hi : i = i₀
      · subst hi; simp [lazyNeighborWeight_self]
      · rw [lazyNeighborWeight_of_adj _ _
            (Ne.symm hi : (posCurvGraph n).Adj (Sum.inl i₀) (Sum.inl i)),
          posCurvGraph_degree_inl]; simp [hi]
    | inr i =>
      simp only [posCurvCoupling]; by_cases hi : i = i₀
      · subst hi
        rw [lazyNeighborWeight_of_adj _ _ (rfl : (posCurvGraph n).Adj (Sum.inl i) (Sum.inr i)),
          posCurvGraph_degree_inl]; simp
      · rw [lazyNeighborWeight_of_not_adj _ _ Sum.inr_ne_inl
          (Ne.symm hi : ¬(posCurvGraph n).Adj (Sum.inl i₀) (Sum.inr i))]; simp [hi]
  · rw [Fintype.sum_sum_type]; cases v with
    | inl j =>
      simp only [posCurvCoupling]; by_cases hj : j = i₀
      · subst hj
        rw [lazyNeighborWeight_of_adj _ _ (rfl : (posCurvGraph n).Adj (Sum.inr j) (Sum.inl j)),
          posCurvGraph_degree_inr]; simp
      · rw [lazyNeighborWeight_of_not_adj _ _ Sum.inl_ne_inr
          (Ne.symm hj : ¬(posCurvGraph n).Adj (Sum.inr i₀) (Sum.inl j))]; simp [hj]
    | inr j =>
      simp only [posCurvCoupling, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases hj : j = i₀
      · subst hj; rw [lazyNeighborWeight_self]; simp [sub_add_cancel]
      · rw [lazyNeighborWeight_of_adj _ _
            (Ne.symm hj : (posCurvGraph n).Adj (Sum.inr i₀) (Sum.inr j)),
          posCurvGraph_degree_inr]; simp [hj]

/-- Cost calculation for `posCurvCoupling` (Section 5, p. 10). -/
theorem planCost_posCurvCoupling {n : ℕ} (i₀ : Fin n) {α : ℝ} :
    planCost (posCurvGraph n) (posCurvCoupling n α i₀) =
      1 - 2 * min α ((1 - α) / (n : ℝ)) := by
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast Fin.pos i₀)
  let c := min α ((1 - α) / (n : ℝ))
  have hpt : ∀ u v, posCurvCoupling n α i₀ u v * ((posCurvGraph n).dist u v : ℝ) =
      match u, v with
      | Sum.inl i, Sum.inr j => if i = j then (if i = i₀ then α - c else (1 - α) / (n : ℝ)) else 0
      | Sum.inr i, Sum.inl j => if i = i₀ ∧ j = i₀ then (1 - α) / (n : ℝ) - c else 0
      | _, _ => 0 := fun u v ↦ by
    cases u with
    | inl i =>
      cases v with
      | inl j =>
        dsimp [posCurvCoupling, c]
        split_ifs with h
        · rcases h with ⟨rfl, rfl⟩; simp
        · simp
      | inr j =>
        dsimp [posCurvCoupling, c]
        by_cases h : i = j
        · subst h
          have ha : (posCurvGraph n).Adj (Sum.inl i) (Sum.inr i) := rfl
          simp [dist_eq_one_of_adj _ ha]
        · simp [h]
    | inr i =>
      cases v with
      | inl j =>
        dsimp [posCurvCoupling, c]
        by_cases h : i = i₀ ∧ j = i₀
        · rcases h with ⟨rfl, rfl⟩
          have ha : (posCurvGraph n).Adj (Sum.inr j) (Sum.inl j) := rfl
          simp [dist_eq_one_of_adj _ ha]
        · simp [h]
      | inr j =>
        dsimp [posCurvCoupling, c]
        split_ifs with h
        · rcases h with ⟨rfl, rfl⟩; simp
        · simp
  rw [planCost_def]; simp_rw [hpt, Fintype.sum_sum_type, Finset.sum_add_distrib]
  simp only [Finset.sum_const_zero, add_zero, zero_add, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  have h2 : (∑ i : Fin n, ∑ j : Fin n,
      if i = i₀ ∧ j = i₀ then (1 - α) / (n : ℝ) - c else 0) = (1 - α) / (n : ℝ) - c := by
    rw [Finset.sum_eq_single i₀ (fun _ _ hi ↦ by simp [hi]) (by simp)]; simp
  have h1 : (∑ i : Fin n, if i = i₀ then α - c else (1 - α) / (n : ℝ)) =
      (α - c) + ((n : ℝ) - 1) * ((1 - α) / (n : ℝ)) := by
    have hcongr : ∀ i : Fin n, (if i = i₀ then α - c else (1 - α) / (n : ℝ)) =
        (if i = i₀ then α - c else 0) + (if i ≠ i₀ then (1 - α) / (n : ℝ) else 0) :=
      fun i ↦ by by_cases hi : i = i₀ <;> simp [hi]
    simp_rw [hcongr]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq', sum_const_of_ne]; simp
  rw [h1, h2]
  have hmul : ((n : ℝ) - 1) * ((1 - α) / (n : ℝ)) + (1 - α) / (n : ℝ) = 1 - α := by
    field_simp [hn_ne]; ring
  linarith

/-- **Proposition 5.1 (`prop_pos_curv_general`, Section 5, p. 10)**:
Every intercommunity edge $(\mathrm{inl}\,i, \mathrm{inr}\,i)$ of `posCurvGraph n` satisfies
$\kappa^\alpha(a_i, b_i) \ge 2 \min(\alpha, \frac{1 - \alpha}{n})$. -/
theorem prop_pos_curv_general {n : ℕ} (i : Fin n) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    2 * min α ((1 - α) / (n : ℝ)) ≤
      lazyOllivierRicci (posCurvGraph n) α (Sum.inl i) (Sum.inr i) := by
  have hadj : (posCurvGraph n).Adj (Sum.inl i) (Sum.inr i) := rfl
  have hle := le_lazyOllivierRicci_of_isDiscreteCoupling (posCurvGraph n) hα₁ hadj
    (isDiscreteCoupling_posCurvCoupling i hα₀ hα₁)
  rw [planCost_posCurvCoupling] at hle; linarith

/-- **Proposition 5.1 (`prop_pos_curv`, `prop:pos_curv`, Section 5, p. 10)**:
For $\alpha \in [\frac{1}{n + 1}, 1)$, every intercommunity edge of `posCurvGraph n` satisfies
$\kappa^\alpha(a_i, b_i) \ge \frac{2(1 - \alpha)}{n} > 0$. -/
theorem prop_pos_curv {n : ℕ} (i : Fin n) {α : ℝ}
    (hα_low : 1 / ((n : ℝ) + 1) ≤ α) (hα₁ : α < 1) :
    2 * (1 - α) / (n : ℝ) ≤
      lazyOllivierRicci (posCurvGraph n) α (Sum.inl i) (Sum.inr i) ∧
    0 < 2 * (1 - α) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Fin.pos i
  have hmin : min α ((1 - α) / (n : ℝ)) = (1 - α) / (n : ℝ) := min_eq_right <|
    (div_le_iff₀ hn_pos).2 (by linarith [(div_le_iff₀ (by linarith)).1 hα_low])
  have hb := prop_pos_curv_general i (le_trans (by positivity) hα_low) (le_of_lt hα₁)
  rw [hmin, mul_div_assoc'] at hb; exact ⟨hb, div_pos (by linarith) hn_pos⟩

/-- Every intercommunity edge of `posCurvGraph n` has strictly positive curvature for
$\alpha \in (0, 1)$. -/
theorem prop_pos_curv_pos {n : ℕ} (i : Fin n) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    0 < lazyOllivierRicci (posCurvGraph n) α (Sum.inl i) (Sum.inr i) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Fin.pos i
  have hmin : 0 < min α ((1 - α) / (n : ℝ)) := lt_min hα₀ (div_pos (by linarith) hn_pos)
  linarith [prop_pos_curv_general i (le_of_lt hα₀) (le_of_lt hα₁)]

/-! ### 2. Exact Curvature of `posCurvGraph n` and $\alpha < 1/(n+1)$ Discrepancy -/

/-- Exact $\alpha$-Ollivier–Ricci curvature on `posCurvGraph n` ($K_n \square K_2$) for all
$\alpha \in [0, 1]$: $\kappa^\alpha(\mathrm{inl}\,i, \mathrm{inr}\,i) =
2 \min(\alpha, \frac{1 - \alpha}{n})$. -/
theorem posCurvGraph_lazyOllivierRicci_eq {n : ℕ} (i : Fin n) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    lazyOllivierRicci (posCurvGraph n) α (Sum.inl i) (Sum.inr i) =
      2 * min α ((1 - α) / (n : ℝ)) := by
  refine le_antisymm ?_ (prop_pos_curv_general i hα₀ hα₁)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast Fin.pos i)
  have hadj : (posCurvGraph n).Adj (Sum.inl i) (Sum.inr i) := rfl
  have hpot : ∀ f : Fin n ⊕ Fin n → ℝ,
      (∑ z, f z * (lazyNeighborWeight (posCurvGraph n) α (Sum.inl i) z -
        lazyNeighborWeight (posCurvGraph n) α (Sum.inr i) z)) =
      (α * f (Sum.inl i) + (1 - α) / (n : ℝ) *
        (∑ x ∈ Finset.univ.erase i, f (Sum.inl x) + f (Sum.inr i))) -
      (α * f (Sum.inr i) + (1 - α) / (n : ℝ) *
        (∑ x ∈ Finset.univ.erase i, f (Sum.inr x) + f (Sum.inl i))) := fun f ↦ by
    simp_rw [mul_sub, Finset.sum_sub_distrib, sum_mul_lazyNeighborWeight,
      posCurvGraph_degree_inl, posCurvGraph_degree_inr,
      posCurvGraph_neighborFinset_inl, posCurvGraph_neighborFinset_inr]
    rw [Finset.sum_union (Finset.disjoint_singleton_right.2 (by simp)),
      Finset.sum_union (Finset.disjoint_singleton_right.2 (by simp)), Finset.sum_singleton,
      Finset.sum_singleton, Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h),
      Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
  rcases le_total α ((1 - α) / (n : ℝ)) with hle | hge
  · let f : Fin n ⊕ Fin n → ℝ
      | Sum.inl j => if j = i then 0 else 1
      | Sum.inr j => if j = i then 1 else 0
    have hub := lazyOllivierRicci_le_of_lipschitz (posCurvGraph n) hα₀ hα₁ hadj (f := f)
      fun a b _ ↦ by cases a <;> cases b <;> dsimp [f] <;> split_ifs <;> norm_num
    rw [hpot] at hub
    have hs1 : ∑ x ∈ Finset.univ.erase i, f (Sum.inl x) = (n : ℝ) - 1 := by
      rw [Finset.sum_congr rfl fun x hx ↦ ite_eq_right_iff.2 fun h ↦
          (Finset.ne_of_mem_erase hx h).elim, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, nsmul_eq_mul, mul_one,
        Nat.cast_sub (Fin.pos i), Nat.cast_one]
    have hs2 : ∑ x ∈ Finset.univ.erase i, f (Sum.inr x) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ ite_eq_right_iff.2 fun h ↦ (Finset.ne_of_mem_erase hx h).elim
    rw [hs1, hs2] at hub
    simp only [f, ↓reduceIte, mul_zero, mul_one, zero_add, add_zero, sub_add_cancel] at hub
    rw [div_mul_cancel₀ _ hn_ne] at hub; rw [min_eq_left hle]; linarith
  · let f : Fin n ⊕ Fin n → ℝ | Sum.inl _ => 1 | Sum.inr _ => 0
    have hub := lazyOllivierRicci_le_of_lipschitz (posCurvGraph n) hα₀ hα₁ hadj (f := f)
      fun a b _ ↦ by cases a <;> cases b <;> dsimp [f] <;> norm_num
    rw [hpot] at hub
    simp only [f, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
      nsmul_eq_mul, mul_one, mul_zero, add_zero, zero_add, Nat.cast_sub (Fin.pos i),
      Nat.cast_one] at hub
    rw [min_eq_right hge]
    have halg : (1 - α) / (n : ℝ) * ((n : ℝ) - 1) - (1 - α) / (n : ℝ) =
        (1 - α) - 2 * ((1 - α) / (n : ℝ)) := by field_simp [hn_ne]; ring
    linarith

/-- At $\alpha = 0$, every intercommunity edge of `posCurvGraph n` has zero curvature. -/
theorem errata_posCurvGraph_alpha_zero {n : ℕ} (i : Fin n) :
    (posCurvGraph n).ollivierRicci (Sum.inl i) (Sum.inr i) = 0 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Fin.pos i
  rw [← lazyOllivierRicci_zero, posCurvGraph_lazyOllivierRicci_eq i le_rfl zero_le_one,
    min_eq_left (div_nonneg (by norm_num) (le_of_lt hn_pos))]; ring

/-- Whenever $0 \le \alpha < \frac{1}{n + 1}$, the curvature of `posCurvGraph n` is strictly
smaller than $\frac{2(1 - \alpha)}{n}$. -/
theorem errata_posCurvGraph_bound_counterexample {n : ℕ} (i : Fin n) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα_lt : α < 1 / ((n : ℝ) + 1)) :
    lazyOllivierRicci (posCurvGraph n) α (Sum.inl i) (Sum.inr i) < 2 * (1 - α) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Fin.pos i
  have h1 : α * ((n : ℝ) + 1) < 1 := (lt_div_iff₀ (by linarith)).1 hα_lt
  have hα_lt_div : α < (1 - α) / (n : ℝ) := (lt_div_iff₀ hn_pos).2 (by linarith)
  rw [posCurvGraph_lazyOllivierRicci_eq i hα₀ (by nlinarith), min_eq_left (le_of_lt hα_lt_div)]
  linarith [mul_div_assoc' (2 : ℝ) (1 - α) (n : ℝ)]

/-! ### 3. Full-Star Configuration: Proposition 5.1 for All $\alpha \in [0, 1)$ -/

/-- Adjacency relation for the full-star sharpness graph on `Fin n ⊕ Fin n`: two cliques $K_n$
joined by the $n$ intercommunity edges `Sum.inl 0 ~ Sum.inr j`. -/
def posCurvStarAdj (n : ℕ) [NeZero n] : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → Prop
  | Sum.inl i, Sum.inl j => i ≠ j
  | Sum.inr i, Sum.inr j => i ≠ j
  | Sum.inl i, Sum.inr _ => i = 0
  | Sum.inr _, Sum.inl i => i = 0

instance instDecidableRelPosCurvStarAdj (n : ℕ) [NeZero n] : DecidableRel (posCurvStarAdj n) :=
  fun u v ↦ by cases u <;> cases v <;> dsimp [posCurvStarAdj] <;> infer_instance

/-- Full-star sharpness graph on `Fin n ⊕ Fin n` with $k = n$ edges from `Sum.inl 0` to
`Sum.inr j`. -/
def posCurvStarGraph (n : ℕ) [NeZero n] : SimpleGraph (Fin n ⊕ Fin n) where
  Adj := posCurvStarAdj n
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> first | exact h.symm | exact h⟩
  loopless := ⟨fun u ↦ by cases u <;> simp [posCurvStarAdj]⟩

instance instDecidableRelPosCurvStarGraphAdj (n : ℕ) [NeZero n] :
    DecidableRel (posCurvStarGraph n).Adj :=
  instDecidableRelPosCurvStarAdj n

@[simp] theorem posCurvStarGraph_adj_inl_inl (n : ℕ) [NeZero n] (i j : Fin n) :
    (posCurvStarGraph n).Adj (Sum.inl i) (Sum.inl j) ↔ i ≠ j := Iff.rfl
@[simp] theorem posCurvStarGraph_adj_inr_inr (n : ℕ) [NeZero n] (i j : Fin n) :
    (posCurvStarGraph n).Adj (Sum.inr i) (Sum.inr j) ↔ i ≠ j := Iff.rfl
@[simp] theorem posCurvStarGraph_adj_inl_inr (n : ℕ) [NeZero n] (i j : Fin n) :
    (posCurvStarGraph n).Adj (Sum.inl i) (Sum.inr j) ↔ i = 0 := Iff.rfl
@[simp] theorem posCurvStarGraph_adj_inr_inl (n : ℕ) [NeZero n] (j i : Fin n) :
    (posCurvStarGraph n).Adj (Sum.inr j) (Sum.inl i) ↔ i = 0 := Iff.rfl

theorem isCommunity_left_posCurvStarGraph (n : ℕ) [NeZero n] :
    IsCommunity (posCurvStarGraph n) (leftCommunityFinset n) :=
  isCommunity_map ⟨0, Finset.mem_univ _⟩ _ fun _ _ h ↦ h

theorem isCommunity_right_posCurvStarGraph (n : ℕ) [NeZero n] :
    IsCommunity (posCurvStarGraph n) (rightCommunityFinset n) :=
  isCommunity_map ⟨0, Finset.mem_univ _⟩ _ fun _ _ h ↦ h

/-- `posCurvStarGraph n` has exactly $k = n$ intercommunity edges between its two communities. -/
theorem card_intercommunityEdgesBetween_posCurvStarGraph (n : ℕ) [NeZero n] :
    (intercommunityEdgesBetween (posCurvStarGraph n)
      (leftCommunityFinset n) (rightCommunityFinset n)).card = n :=
  card_intercommunityEdgesBetween_sum (posCurvStarGraph n) (fun _ ↦ 0) id
    (fun _ _ h ↦ (Prod.mk.inj h).2) fun i j ↦
      ⟨fun h ↦ ⟨j, ((posCurvStarGraph_adj_inl_inr n i j).1 h).symm, rfl⟩,
        fun ⟨_, h1, _⟩ ↦ h1.symm⟩

private lemma posCurvStarGraph_degree_inl_zero (n : ℕ) [NeZero n] :
    (posCurvStarGraph n).degree (Sum.inl 0) = 2 * n - 1 := by
  have hnb : (posCurvStarGraph n).neighborFinset (Sum.inl 0) =
      (Finset.univ.erase (0 : Fin n)).image Sum.inl ∪ Finset.univ.image Sum.inr := by
    ext v; cases v <;> simp [Finset.mem_erase, eq_comm]
  rw [SimpleGraph.degree, hnb, Finset.card_union_of_disjoint (Finset.disjoint_left.2 (by simp)),
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective,
    Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin n)), Finset.card_fin]
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n); omega

private lemma posCurvStarGraph_degree_inr (n : ℕ) [NeZero n] (j₀ : Fin n) :
    (posCurvStarGraph n).degree (Sum.inr j₀) = n := by
  have hnb : (posCurvStarGraph n).neighborFinset (Sum.inr j₀) =
      (Finset.univ.erase j₀).image Sum.inr ∪ {Sum.inl 0} := by
    ext v; cases v <;> simp [Finset.mem_erase, eq_comm]
  rw [SimpleGraph.degree, hnb]
  exact card_erase_image_union_singleton j₀ Sum.inr Sum.inr_injective _ (by simp)

private lemma star_row_alg {n α : ℝ} (hn : n ≠ 0) (hd : 2 * n - 1 ≠ 0) :
    (1 - α) / n ^ 2 + (n - 1) * ((1 - α) * (n - 1) / (n ^ 2 * (2 * n - 1))) =
      (1 - α) / (2 * n - 1) := by
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hn) hd)
  simp only [add_mul, mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero 2 hn) hd)]
  rw [← mul_assoc ((1 - α) / n ^ 2), div_mul_cancel₀ _ (pow_ne_zero 2 hn),
    mul_comm (n ^ 2), ← mul_assoc ((1 - α) / (2 * n - 1)), div_mul_cancel₀ _ hd]; ring

private lemma star_col_alg {n α : ℝ} (hn : n ≠ 0) (hd : 2 * n - 1 ≠ 0) :
    (n - 1) * ((1 - α) * (n - 1) / (n ^ 2 * (2 * n - 1))) +
      ((1 - α) * (n - 1) / (n ^ 2 * (2 * n - 1)) + (1 - α) / (2 * n - 1)) = (1 - α) / n := by
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hn) hd)
  simp only [add_mul, mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero 2 hn) hd)]
  rw [mul_comm (n ^ 2), ← mul_assoc ((1 - α) / (2 * n - 1)), div_mul_cancel₀ _ hd]
  field_simp [hn]; ring

private lemma star_cost_alg {n α : ℝ} (hn : n ≠ 0) (hd : 2 * n - 1 ≠ 0) :
    (n - 1) * ((1 - α) / n ^ 2) +
      (α + (n - 1) * ((n - 1) * (2 * ((1 - α) * (n - 1) / (n ^ 2 * (2 * n - 1)))))) +
      (1 - α) / n ^ 2 + (n - 1) * ((1 - α) * (n - 1) / (n ^ 2 * (2 * n - 1))) =
      1 - (1 - α) * (n - 1) / n ^ 2 := by
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hn) hd)
  simp only [add_mul, sub_mul, mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero 2 hn) hd)]
  field_simp [hn]; ring

private noncomputable def posCurvStarCoupling (n : ℕ) [NeZero n] (α : ℝ) (j₀ : Fin n) :
    (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℝ :=
  let a : ℝ := (1 - α) / ((n : ℝ) ^ 2)
  let b : ℝ := (1 - α) * ((n : ℝ) - 1) / ((n : ℝ) ^ 2 * (2 * (n : ℝ) - 1))
  let s : ℝ := (1 - α) / (2 * (n : ℝ) - 1)
  fun u v ↦ match u, v with
    | Sum.inl i, Sum.inl k => if i ≠ 0 ∧ k = 0 then a else 0
    | Sum.inl i, Sum.inr k => if i = 0 then (if k = j₀ then α else 0) else (if k ≠ j₀ then b else 0)
    | Sum.inr j, Sum.inl k => if j = j₀ ∧ k = 0 then a else 0
    | Sum.inr j, Sum.inr k => if j = j₀ then (if k ≠ j₀ then b else 0) else (if k = j then s else 0)

private lemma isDiscreteCoupling_posCurvStarCoupling {n : ℕ} [NeZero n] (hn : 2 ≤ n) (j₀ : Fin n)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) : IsDiscreteCoupling
      (lazyNeighborWeight (posCurvStarGraph n) α (Sum.inl 0))
      (lazyNeighborWeight (posCurvStarGraph n) α (Sum.inr j₀))
      (posCurvStarCoupling n α j₀) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  have h2n_ne : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
  have hdeg_cast : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have ha0 : 0 ≤ (1 - α) / (n : ℝ) ^ 2 := div_nonneg (by linarith) (by positivity)
  have hb0 : 0 ≤ (1 - α) * ((n : ℝ) - 1) / ((n : ℝ) ^ 2 * (2 * (n : ℝ) - 1)) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by positivity) (by linarith))
  have hs0 : 0 ≤ (1 - α) / (2 * (n : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
  have hnn : ∀ u v, 0 ≤ posCurvStarCoupling n α j₀ u v := fun u v ↦ by
    cases u <;> cases v <;> dsimp [posCurvStarCoupling] <;> split_ifs
    all_goals first | exact hα₀ | exact ha0 | exact hb0 | exact hs0 | exact le_rfl
  refine ⟨hnn, fun u ↦ ?_, fun v ↦ ?_⟩
  · rw [Fintype.sum_sum_type]
    cases u with
    | inl i =>
      by_cases hi : i = 0
      · subst hi; simp [posCurvStarCoupling, lazyNeighborWeight_self]
      · rw [lazyNeighborWeight_of_adj _ _
            (Ne.symm hi : (posCurvStarGraph n).Adj (Sum.inl 0) (Sum.inl i)),
          posCurvStarGraph_degree_inl_zero, hdeg_cast]
        simp only [posCurvStarCoupling, hi, ne_eq, not_false_eq_true, true_and, ↓reduceIte,
          Finset.sum_ite_eq', Finset.mem_univ, sum_const_of_ne]
        exact star_row_alg hn_ne h2n_ne
    | inr j =>
      rw [lazyNeighborWeight_of_adj _ _ (rfl : (posCurvStarGraph n).Adj (Sum.inl 0) (Sum.inr j)),
        posCurvStarGraph_degree_inl_zero, hdeg_cast]
      by_cases hj : j = j₀
      · subst hj; simp only [posCurvStarCoupling, ↓reduceIte, true_and, Finset.sum_ite_eq',
          Finset.mem_univ, sum_const_of_ne]; exact star_row_alg hn_ne h2n_ne
      · simp [posCurvStarCoupling, hj]
  · rw [Fintype.sum_sum_type]
    cases v with
    | inl k =>
      by_cases hk : k = 0
      · subst hk
        rw [lazyNeighborWeight_of_adj _ _ (rfl : (posCurvStarGraph n).Adj (Sum.inr j₀) (Sum.inl 0)),
          posCurvStarGraph_degree_inr]
        simp only [posCurvStarCoupling, and_true, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          sum_const_of_ne]; field_simp [hn_ne]; ring
      · rw [lazyNeighborWeight_of_not_adj _ _ Sum.inl_ne_inr
          (hk : ¬(posCurvStarGraph n).Adj (Sum.inr j₀) (Sum.inl k))]; simp [posCurvStarCoupling, hk]
    | inr k =>
      by_cases hk : k = j₀
      · subst hk
        have hz : (∑ j : Fin n, posCurvStarCoupling n α k (Sum.inr j) (Sum.inr k)) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by dsimp [posCurvStarCoupling]; split_ifs <;> simp_all
        rw [hz, add_zero, lazyNeighborWeight_self]; simp [posCurvStarCoupling]
      · rw [lazyNeighborWeight_of_adj _ _
            (Ne.symm hk : (posCurvStarGraph n).Adj (Sum.inr j₀) (Sum.inr k)),
          posCurvStarGraph_degree_inr]
        have h1 : (∑ i : Fin n, posCurvStarCoupling n α j₀ (Sum.inl i) (Sum.inr k)) =
            ((n : ℝ) - 1) * ((1 - α) * ((n : ℝ) - 1) / ((n : ℝ) ^ 2 * (2 * (n : ℝ) - 1))) := by
          have hf : ∀ i : Fin n, posCurvStarCoupling n α j₀ (Sum.inl i) (Sum.inr k) =
              if i ≠ 0 then (1 - α) * ((n : ℝ) - 1) / ((n : ℝ) ^ 2 * (2 * (n : ℝ) - 1)) else 0 :=
            fun i ↦ by by_cases hi : i = 0 <;> simp [posCurvStarCoupling, hi, hk]
          simp_rw [hf]; exact sum_const_of_ne 0 _
        have h2 : (∑ j : Fin n, posCurvStarCoupling n α j₀ (Sum.inr j) (Sum.inr k)) =
            (1 - α) * ((n : ℝ) - 1) / ((n : ℝ) ^ 2 * (2 * (n : ℝ) - 1)) +
              (1 - α) / (2 * (n : ℝ) - 1) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
          simp only [posCurvStarCoupling, ↓reduceIte, hk, ne_eq, not_false_eq_true]
          congr 1; rw [Finset.sum_eq_single k (fun j hj hjk ↦ by
              simp [(Finset.mem_erase.1 hj).1, Ne.symm hjk])
            (fun h ↦ (h (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩)).elim)]; simp [hk]
        rw [h1, h2]; exact star_col_alg hn_ne h2n_ne

private lemma planCost_posCurvStarCoupling_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) (j₀ : Fin n)
    {α : ℝ} (hα₁ : α ≤ 1) :
    planCost (posCurvStarGraph n) (posCurvStarCoupling n α j₀) ≤
      1 - (1 - α) * ((n : ℝ) - 1) / (n : ℝ) ^ 2 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let a : ℝ := (1 - α) / (n : ℝ) ^ 2
  let b : ℝ := (1 - α) * ((n : ℝ) - 1) / ((n : ℝ) ^ 2 * (2 * (n : ℝ) - 1))
  have hb0 : 0 ≤ b :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by positivity) (by linarith))
  let g : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℝ
    | Sum.inl i, Sum.inl k => if i ≠ 0 ∧ k = 0 then a else 0
    | Sum.inl i, Sum.inr k =>
        if i = 0 then (if k = j₀ then α else 0) else (if k ≠ j₀ then 2 * b else 0)
    | Sum.inr j, Sum.inl k => if j = j₀ ∧ k = 0 then a else 0
    | Sum.inr j, Sum.inr k => if j = j₀ then (if k ≠ j₀ then b else 0) else 0
  have hpt : ∀ u v, posCurvStarCoupling n α j₀ u v * ((posCurvStarGraph n).dist u v : ℝ) ≤
      g u v := fun u v ↦ by
    cases u with
    | inl i =>
      cases v with
      | inl k =>
        by_cases h : i ≠ 0 ∧ k = 0
        · rcases h with ⟨hi, rfl⟩
          have ha : (posCurvStarGraph n).Adj (Sum.inl i) (Sum.inl 0) := hi
          simp [posCurvStarCoupling, g, a, hi, dist_eq_one_of_adj _ ha]
        · simp [posCurvStarCoupling, g, h]
      | inr k =>
        by_cases hi : i = 0
        · subst hi
          by_cases hk : k = j₀
          · subst hk
            have ha : (posCurvStarGraph n).Adj (Sum.inl 0) (Sum.inr k) := rfl
            simp [posCurvStarCoupling, g, dist_eq_one_of_adj _ ha]
          · simp [posCurvStarCoupling, g, hk]
        · by_cases hk : k = j₀
          · simp [posCurvStarCoupling, g, hi, hk]
          · have ha1 : (posCurvStarGraph n).Adj (Sum.inl i) (Sum.inl 0) := hi
            have ha2 : (posCurvStarGraph n).Adj (Sum.inl 0) (Sum.inr k) := rfl
            have hd2 : ((posCurvStarGraph n).dist (Sum.inl i) (Sum.inr k) : ℝ) ≤ 2 := by
              exact_mod_cast SimpleGraph.dist_le (ha1.toWalk.append ha2.toWalk)
            simp only [posCurvStarCoupling, g, hi, hk, ne_eq, not_false_eq_true, ↓reduceIte]
            change b * _ ≤ 2 * b; nlinarith
    | inr j =>
      cases v with
      | inl k =>
        by_cases h : j = j₀ ∧ k = 0
        · rcases h with ⟨rfl, rfl⟩
          have ha : (posCurvStarGraph n).Adj (Sum.inr j) (Sum.inl 0) := rfl
          simp [posCurvStarCoupling, g, a, dist_eq_one_of_adj _ ha]
        · simp [posCurvStarCoupling, g, h]
      | inr k =>
        by_cases hj : j = j₀
        · subst hj
          by_cases hk : k = j
          · simp [posCurvStarCoupling, g, hk]
          · have ha : (posCurvStarGraph n).Adj (Sum.inr j) (Sum.inr k) := Ne.symm hk
            simp [posCurvStarCoupling, g, b, hk, dist_eq_one_of_adj _ ha]
        · by_cases hkj : k = j
          · subst hkj; simp [posCurvStarCoupling, g, hj]
          · simp [posCurvStarCoupling, g, hj, hkj]
  calc planCost (posCurvStarGraph n) (posCurvStarCoupling n α j₀)
      ≤ ∑ u, ∑ v, g u v := by
        rw [planCost_def]
        exact Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hpt u v
    _ = 1 - (1 - α) * ((n : ℝ) - 1) / (n : ℝ) ^ 2 := by
        simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
        have h1 : (∑ i : Fin n, ∑ k : Fin n, g (Sum.inl i) (Sum.inl k)) = ((n : ℝ) - 1) * a := by
          have hr : ∀ i : Fin n, (∑ k : Fin n, g (Sum.inl i) (Sum.inl k)) =
              if i ≠ 0 then a else 0 := fun i ↦ by by_cases hi : i = 0 <;> simp [g, hi]
          simp_rw [hr]; exact sum_const_of_ne 0 a
        have h2 : (∑ i : Fin n, ∑ k : Fin n, g (Sum.inl i) (Sum.inr k)) =
            α + ((n : ℝ) - 1) * (((n : ℝ) - 1) * (2 * b)) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n))]
          have hc : ∀ i ∈ Finset.univ.erase (0 : Fin n),
              (∑ k : Fin n, g (Sum.inl i) (Sum.inr k)) = ((n : ℝ) - 1) * (2 * b) := fun i hi ↦ by
            simp only [g, (Finset.mem_erase.1 hi).1, ↓reduceIte, sum_const_of_ne]
          rw [show (∑ k : Fin n, g (Sum.inl 0) (Sum.inr k)) = α by simp [g],
            Finset.sum_congr rfl hc, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin n)), Finset.card_fin, nsmul_eq_mul,
            Nat.cast_sub (Fin.pos (0 : Fin n)), Nat.cast_one]
        have h3 : (∑ j : Fin n, ∑ k : Fin n, g (Sum.inr j) (Sum.inl k)) = a := by
          rw [Finset.sum_eq_single j₀ (fun _ _ hj ↦ by simp [g, hj]) (by simp)]; simp [g]
        have h4 : (∑ j : Fin n, ∑ k : Fin n, g (Sum.inr j) (Sum.inr k)) = ((n : ℝ) - 1) * b := by
          rw [Finset.sum_eq_single j₀ (fun _ _ hj ↦ by simp [g, hj]) (by simp)]
          simp only [g, ↓reduceIte, sum_const_of_ne]
        rw [h1, h2, h3, h4]
        linarith [star_cost_alg (n := (n : ℝ)) (α := α) (by linarith) (by linarith)]

/-- In `posCurvStarGraph n` ($n \ge 2$, $k = n$ edges), every intercommunity edge
$(\mathrm{inl}\,0, \mathrm{inr}\,j_0)$ has strictly positive curvature for **all**
$\alpha \in [0, 1)$, including $\alpha = 0$. -/
theorem prop_pos_curv_star_pos {n : ℕ} [NeZero n] (hn : 2 ≤ n) (j₀ : Fin n) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    0 < lazyOllivierRicci (posCurvStarGraph n) α (Sum.inl 0) (Sum.inr j₀) := by
  have hadj : (posCurvStarGraph n).Adj (Sum.inl 0) (Sum.inr j₀) := rfl
  have hle := le_lazyOllivierRicci_of_isDiscreteCoupling (posCurvStarGraph n) (le_of_lt hα₁) hadj
    (isDiscreteCoupling_posCurvStarCoupling hn j₀ hα₀ (le_of_lt hα₁))
  have hcost := planCost_posCurvStarCoupling_le hn j₀ (le_of_lt hα₁)
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (1 - α) * ((n : ℝ) - 1) / (n : ℝ) ^ 2 :=
    div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
  linarith

/-- **Proposition 5.1 for all $\alpha \in [0, 1)$ (`prop_pos_curv_all_alpha`)**:
For every $n \ge 2$ and $\alpha \in [0, 1)$ (including $\alpha = 0$), there exists a two-community
graph on `Fin n ⊕ Fin n` with equal-size communities $A, B$ of size $n$ and $k = n$ intercommunity
edges such that every intercommunity edge has strictly positive curvature. -/
theorem prop_pos_curv_all_alpha {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    ∃ (G : SimpleGraph (Fin n ⊕ Fin n)) (_ : DecidableRel G.Adj)
      (A B : Finset (Fin n ⊕ Fin n)),
      IsCommunity G A ∧ IsCommunity G B ∧ Disjoint A B ∧ A ∪ B = Finset.univ ∧
      A.card = n ∧ B.card = n ∧
      (intercommunityEdgesBetween G A B).card = n ∧
      ∀ u ∈ A, ∀ v ∈ B, G.Adj u v → 0 < lazyOllivierRicci G α u v := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨posCurvStarGraph n, inferInstance, leftCommunityFinset n, rightCommunityFinset n,
    isCommunity_left_posCurvStarGraph n, isCommunity_right_posCurvStarGraph n,
    disjoint_left_rightCommunityFinset n, by ext z; cases z <;> simp,
    card_leftCommunityFinset n, card_rightCommunityFinset n,
    card_intercommunityEdgesBetween_posCurvStarGraph n, fun u hu v hv hadj ↦ ?_⟩
  rcases (mem_leftCommunityFinset n u).1 hu with ⟨i, rfl⟩
  rcases (mem_rightCommunityFinset n v).1 hv with ⟨j, rfl⟩
  have hi : i = 0 := hadj; subst hi
  exact prop_pos_curv_star_pos hn j hα₀ hα₁

/-! ### 4. Unordered-Size ($m < n$) Counterexample for `README.md#formalization-notes` -/

/-- Adjacency relation for the two-community counterexample graph on `Fin 2 ⊕ Fin 8`. -/
def unorderedCounterexampleAdj : (Fin 2 ⊕ Fin 8) → (Fin 2 ⊕ Fin 8) → Prop
  | Sum.inl i, Sum.inl j => i ≠ j
  | Sum.inr i, Sum.inr j => i ≠ j
  | Sum.inl i, Sum.inr j => (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)
  | Sum.inr j, Sum.inl i => (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)

instance instDecidableRelUnorderedCounterexampleAdj : DecidableRel unorderedCounterexampleAdj :=
  fun u v ↦ by cases u <;> cases v <;> dsimp [unorderedCounterexampleAdj] <;> infer_instance

/-- Two-community counterexample graph on `Fin 2 ⊕ Fin 8` ($|C_1| = m = 2 < 8 = n = |C_2|$,
$k = 3$ edges). -/
def unorderedCounterexampleGraph : SimpleGraph (Fin 2 ⊕ Fin 8) where
  Adj := unorderedCounterexampleAdj
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> first | exact h.symm | exact h⟩
  loopless := ⟨fun u ↦ by cases u <;> simp [unorderedCounterexampleAdj]⟩

instance instDecidableRelUnorderedCounterexampleGraphAdj :
    DecidableRel unorderedCounterexampleGraph.Adj :=
  instDecidableRelUnorderedCounterexampleAdj

/-- Left community $C_1 = \mathrm{inl}(\mathrm{Fin}\,2)$ ($m = 2$). -/
def counterexampleC1 : Finset (Fin 2 ⊕ Fin 8) := Finset.univ.image Sum.inl
/-- Right community $C_2 = \mathrm{inr}(\mathrm{Fin}\,8)$ ($n = 8$). -/
def counterexampleC2 : Finset (Fin 2 ⊕ Fin 8) := Finset.univ.image Sum.inr

theorem isCommunity_counterexampleC1 :
    IsCommunity unorderedCounterexampleGraph counterexampleC1 :=
  isCommunity_image ⟨0, Finset.mem_univ _⟩ Sum.inl fun _ _ h ↦ h

theorem isCommunity_counterexampleC2 :
    IsCommunity unorderedCounterexampleGraph counterexampleC2 :=
  isCommunity_image ⟨0, Finset.mem_univ _⟩ Sum.inr fun _ _ h ↦ h

theorem card_counterexampleC1 : counterexampleC1.card = 2 := by decide
theorem card_counterexampleC2 : counterexampleC2.card = 8 := by decide
theorem card_intercommunityEdgesBetween_unorderedCounterexampleGraph :
    (intercommunityEdgesBetween unorderedCounterexampleGraph
      counterexampleC1 counterexampleC2).card = 3 := by decide

/-- Explicit coupling for `(Sum.inl 0, Sum.inr 0)` in `unorderedCounterexampleGraph` at $\alpha = 0$
(cost $\le 8/9$). -/
noncomputable def unorderedCounterexampleCoupling : (Fin 2 ⊕ Fin 8) → (Fin 2 ⊕ Fin 8) → ℝ :=
  fun u v ↦
    if (u = Sum.inl 1 ∧ (v = Sum.inl 1 ∨ v = Sum.inl 0 ∨ v = Sum.inr 4)) ∨
       (u = Sum.inr 1 ∧ (v = Sum.inr 1 ∨ v = Sum.inr 2 ∨ v = Sum.inr 3)) ∨
       (u = Sum.inr 0 ∧ (v = Sum.inr 5 ∨ v = Sum.inr 6 ∨ v = Sum.inr 7)) then (1 : ℝ) / 9 else 0

theorem isDiscreteCoupling_unorderedCounterexampleCoupling :
    IsDiscreteCoupling
      (lazyNeighborWeight unorderedCounterexampleGraph 0 (Sum.inl 0))
      (lazyNeighborWeight unorderedCounterexampleGraph 0 (Sum.inr 0))
      unorderedCounterexampleCoupling := by
  have hd0 : unorderedCounterexampleGraph.degree (Sum.inl 0) = 3 := by decide
  have hd1 : unorderedCounterexampleGraph.degree (Sum.inr 0) = 9 := by decide
  refine ⟨fun u v ↦ by dsimp [unorderedCounterexampleCoupling]; split_ifs <;> norm_num,
    fun u ↦ ?_, fun v ↦ ?_⟩
  · rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_eight, lazyNeighborWeight_def, hd0]
    rcases u with i | j
    · fin_cases i <;> simp [unorderedCounterexampleCoupling, unorderedCounterexampleGraph,
        unorderedCounterexampleAdj]; norm_num
    · fin_cases j <;> simp [unorderedCounterexampleCoupling, unorderedCounterexampleGraph,
        unorderedCounterexampleAdj] <;> norm_num
  · rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_eight, lazyNeighborWeight_def, hd1]
    rcases v with i | j
    · fin_cases i <;> simp [unorderedCounterexampleCoupling, unorderedCounterexampleGraph,
        unorderedCounterexampleAdj]
    · fin_cases j <;> simp [unorderedCounterexampleCoupling, unorderedCounterexampleGraph,
        unorderedCounterexampleAdj]

/-- **Counterexample to unordered $m < n$ (`errata_unordered_sizes_counterexample`)**:
On `unorderedCounterexampleGraph` ($|C_1| = m = 2$, $|C_2| = n = 8$, $k = 3$), the unordered
bound holds with equality ($3 \le 3$), yet $\kappa(\mathrm{inl}\,0, \mathrm{inr}\,0) \ge 1/9$. -/
theorem errata_unordered_sizes_counterexample :
    ((intercommunityEdgesBetween unorderedCounterexampleGraph
        counterexampleC1 counterexampleC2).card : ℝ) ≤
      (-(counterexampleC1.card : ℝ) +
        Real.sqrt ((counterexampleC1.card : ℝ) ^ 2 +
          4 * ((counterexampleC1.card : ℝ) - 1) * (2 * (counterexampleC2.card : ℝ) - 1))) / 2 ∧
    (1 : ℝ) / 9 ≤ unorderedCounterexampleGraph.ollivierRicci (Sum.inl 0) (Sum.inr 0) := by
  constructor
  · rw [card_intercommunityEdgesBetween_unorderedCounterexampleGraph,
      card_counterexampleC1, card_counterexampleC2]
    have h64 : ((2 : ℝ) ^ 2 + 4 * (2 - 1) * (2 * 8 - 1)) = 8 ^ 2 := by norm_num
    rw [Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat, h64, Real.sqrt_sq (by norm_num)]; norm_num
  · rw [← lazyOllivierRicci_zero unorderedCounterexampleGraph (Sum.inl 0) (Sum.inr 0)]
    have hle := le_lazyOllivierRicci_of_isDiscreteCoupling unorderedCounterexampleGraph zero_le_one
      (by decide : unorderedCounterexampleGraph.Adj (Sum.inl 0) (Sum.inr 0))
      isDiscreteCoupling_unorderedCounterexampleCoupling
    have hd1 : ∀ {u v}, unorderedCounterexampleGraph.Adj u v →
        (unorderedCounterexampleGraph.dist u v : ℝ) = 1 :=
      fun h ↦ dist_eq_one_of_adj unorderedCounterexampleGraph h
    have hd_14 : (unorderedCounterexampleGraph.dist (Sum.inl 1) (Sum.inr 4) : ℝ) ≤ 2 := by
      have h1 : unorderedCounterexampleGraph.Adj (Sum.inl 1) (Sum.inr 0) := by decide
      have h2 : unorderedCounterexampleGraph.Adj (Sum.inr 0) (Sum.inr 4) := by decide
      exact_mod_cast SimpleGraph.dist_le (h1.toWalk.append h2.toWalk)
    have hcost : planCost unorderedCounterexampleGraph unorderedCounterexampleCoupling ≤ 8 / 9 := by
      rw [planCost_def, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_eight]
      simp_rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_eight]
      simp only [unorderedCounterexampleCoupling, SimpleGraph.dist_self, Nat.cast_zero, mul_zero,
        hd1 (by decide : unorderedCounterexampleGraph.Adj (Sum.inl 1) (Sum.inl 0)),
        hd1 (by decide : unorderedCounterexampleGraph.Adj (Sum.inr 1) (Sum.inr 2)),
        hd1 (by decide : unorderedCounterexampleGraph.Adj (Sum.inr 1) (Sum.inr 3)),
        hd1 (by decide : unorderedCounterexampleGraph.Adj (Sum.inr 0) (Sum.inr 5)),
        hd1 (by decide : unorderedCounterexampleGraph.Adj (Sum.inr 0) (Sum.inr 6)),
        hd1 (by decide : unorderedCounterexampleGraph.Adj (Sum.inr 0) (Sum.inr 7)),
        mul_one]; norm_num; linarith
    linarith

/-! ### 5. Joint Non-Vacuity Witnesses for Theorem 1.1 -/

/-- Joint non-vacuity witness for Theorem 1.1 (`thm_main_thm`, `thm_main_thm_strict`, and
`thm_main_thm_ollivierRicci`): `dumbbellGraph 3 4` has communities of sizes $3, 4$ and $k = 1$
intercommunity edge with $\kappa(\mathrm{inl}\,0, \mathrm{inr}\,0) < 0$. -/
theorem nonvacuity_main_thm_witness :
    ∃ (G : SimpleGraph (Fin 3 ⊕ Fin 4)) (_ : DecidableRel G.Adj)
      (C₁ C₂ : Finset (Fin 3 ⊕ Fin 4)) (x y : Fin 3 ⊕ Fin 4),
      IsCommunity G C₁ ∧ IsCommunity G C₂ ∧ Disjoint C₁ C₂ ∧
      C₁.card = 3 ∧ C₂.card = 4 ∧ C₁.card ≤ C₂.card ∧
      x ∈ C₁ ∧ y ∈ C₂ ∧ G.Adj x y ∧
      ((incidentIntercommunityEdges G C₁ C₂).card : ℝ) <
        (-(C₂.card : ℝ) +
          Real.sqrt ((C₂.card : ℝ) ^ 2 + 4 * ((C₂.card : ℝ) - 1) * (2 * (C₁.card : ℝ) - 1))) / 2 ∧
      G.ollivierRicci x y < 0 := by
  let G := dumbbellGraph 3 4
  let C₁ : Finset (Fin 3 ⊕ Fin 4) := Finset.univ.image Sum.inl
  let C₂ : Finset (Fin 3 ⊕ Fin 4) := Finset.univ.image Sum.inr
  refine ⟨G, inferInstance, C₁, C₂, Sum.inl 0, Sum.inr 0,
    isCommunity_image ⟨0, Finset.mem_univ _⟩ Sum.inl fun _ _ h ↦ h,
    isCommunity_image ⟨0, Finset.mem_univ _⟩ Sum.inr fun _ _ h ↦ h,
    by decide, by decide, by decide, by decide, by simp [C₁], by simp [C₂], ⟨rfl, rfl⟩, ?_, ?_⟩
  · rw [show (incidentIntercommunityEdges G C₁ C₂).card = 1 by decide,
      show C₁.card = 3 by decide, show C₂.card = 4 by decide]; norm_num
    have hlt : (6 : ℝ) < Real.sqrt 76 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  · rw [← lazyOllivierRicci_zero G (Sum.inl 0) (Sum.inr 0)]
    exact example_dumbbellGraph_lazyOllivierRicci_neg (by decide) (by decide) le_rfl zero_lt_one

private def threeCommIdx : (Fin 3 ⊕ Fin 4 ⊕ Fin 5) → Fin 3
  | Sum.inl _ => 0 | Sum.inr (Sum.inl _) => 1 | Sum.inr (Sum.inr _) => 2

private def threeCommWitnessGraph : SimpleGraph (Fin 3 ⊕ Fin 4 ⊕ Fin 5) where
  Adj u v := (threeCommIdx u = threeCommIdx v ∧ u ≠ v) ∨
    s(u, v) = s(Sum.inl 0, Sum.inr (Sum.inl 0)) ∨
    s(u, v) = s(Sum.inr (Sum.inl 0), Sum.inr (Sum.inr 0))
  symm := ⟨fun _ _ h ↦ by
    rw [Sym2.eq_swap]; rcases h with ⟨h1, h2⟩ | h | h
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨_, h⟩ | h | h
    · exact h rfl
    all_goals rcases Sym2.eq_iff.1 h with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;> nomatch h'⟩

private instance instDecidableRelThreeCommWitnessGraphAdj :
    DecidableRel threeCommWitnessGraph.Adj := fun u v ↦ by
  dsimp [threeCommWitnessGraph]; infer_instance

/-- Joint non-vacuity witness for the 3-community `CommunityPartition` formulations
(`thm_main_thm_partition` and `thm_main_thm_min_card_partition`): a 3-community graph on
`Fin 3 ⊕ Fin 4 ⊕ Fin 5` with communities of sizes $3, 4, 5$ and $k = 2$ incident intercommunity
edges (one between $C_0$ and $C_1$, one between $C_1$ and $C_2$). -/
theorem nonvacuity_main_thm_partition_witness :
    ∃ (G : SimpleGraph (Fin 3 ⊕ Fin 4 ⊕ Fin 5)) (_ : DecidableRel G.Adj)
      (P : CommunityPartition G (Fin 3)) (x y : Fin 3 ⊕ Fin 4 ⊕ Fin 5),
      (P.community 0).card = 3 ∧ (P.community 1).card = 4 ∧ (P.community 2).card = 5 ∧
      (incidentIntercommunityEdges G (P.community 0) (P.community 1)).card = 2 ∧
      (∀ l : Fin 3, (incidentIntercommunityEdges G (P.community 0) (P.community 1)).card ≤
        (P.community l).card - 1) ∧
      ((incidentIntercommunityEdges G (P.community 0) (P.community 1)).card : ℝ) <
        (-((P.community 1).card : ℝ) +
          Real.sqrt (((P.community 1).card : ℝ) ^ 2 +
            4 * (((P.community 1).card : ℝ) - 1) * (2 * ((P.community 0).card : ℝ) - 1))) / 2 ∧
      x ∈ P.community 0 ∧ y ∈ P.community 1 ∧ G.Adj x y ∧
      (∀ α : ℝ, 0 ≤ α → α ≤ 1 → lazyOllivierRicci G α x y ≤ 0) ∧
      G.ollivierRicci x y < 0 := by
  let G := threeCommWitnessGraph
  let P : CommunityPartition G (Fin 3) :=
    { community := fun l ↦ Finset.univ.filter fun v ↦ threeCommIdx v = l
      isCommunity := fun l ↦ by
        refine ⟨?_, fun u hu v hv huv ↦
          Or.inl ⟨(Finset.mem_filter.1 hu).2.trans (Finset.mem_filter.1 hv).2.symm, huv⟩⟩
        fin_cases l
        · exact ⟨Sum.inl 0, by decide⟩
        · exact ⟨Sum.inr (Sum.inl 0), by decide⟩
        · exact ⟨Sum.inr (Sum.inr 0), by decide⟩
      pairwise_disjoint := fun i j hij ↦
        Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ hij (h1.symm.trans h2)
      cover := fun v ↦ ⟨threeCommIdx v, Finset.mem_filter.2 ⟨Finset.mem_univ v, rfl⟩⟩ }
  have hc0 : (P.community 0).card = 3 := by decide
  have hc1 : (P.community 1).card = 4 := by decide
  have hc2 : (P.community 2).card = 5 := by decide
  have hinc : incidentIntercommunityEdges G (P.community 0) (P.community 1) =
      {s(Sum.inl 0, Sum.inr (Sum.inl 0)), s(Sum.inr (Sum.inl 0), Sum.inr (Sum.inr 0))} := by
    ext e; rw [mem_incidentIntercommunityEdges_iff_partition G P 0 1]
    simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨he, ⟨u, hu, v, hv, rfl⟩ | ⟨l, hl0, hl1, u, hu, v, hv, rfl⟩⟩
      · rcases SimpleGraph.mem_edgeFinset.1 he with ⟨h, _⟩ | h | h
        · exact absurd ((Finset.mem_filter.1 hu).2.symm.trans (h.trans (Finset.mem_filter.1 hv).2))
            (by decide)
        · exact Or.inl h
        · exact Or.inr h
      · rcases SimpleGraph.mem_edgeFinset.1 he with ⟨h, _⟩ | h | h
        · rcases Finset.mem_union.1 hu with hu' | hu'
          · exact (hl0 ((Finset.mem_filter.1 hv).2.symm.trans
              (h.symm.trans (Finset.mem_filter.1 hu').2))).elim
          · exact (hl1 ((Finset.mem_filter.1 hv).2.symm.trans
              (h.symm.trans (Finset.mem_filter.1 hu').2))).elim
        · exact Or.inl h
        · exact Or.inr h
    · rintro (rfl | rfl)
      · exact ⟨SimpleGraph.mem_edgeFinset.2 (by decide),
          Or.inl ⟨Sum.inl 0, by decide, Sum.inr (Sum.inl 0), by decide, rfl⟩⟩
      · exact ⟨SimpleGraph.mem_edgeFinset.2 (by decide),
          Or.inr ⟨2, by decide, by decide, Sum.inr (Sum.inl 0),
            Finset.mem_union_right _ (by decide), Sum.inr (Sum.inr 0), by decide, rfl⟩⟩
  have hcard : (incidentIntercommunityEdges G (P.community 0) (P.community 1)).card = 2 := by
    rw [hinc, Finset.card_pair]; decide
  have hmin : ∀ l : Fin 3, (incidentIntercommunityEdges G (P.community 0) (P.community 1)).card ≤
      (P.community l).card - 1 := fun l ↦ by rw [hcard]; fin_cases l <;> simp [hc0, hc1, hc2]
  have hlt : ((incidentIntercommunityEdges G (P.community 0) (P.community 1)).card : ℝ) <
      (-((P.community 1).card : ℝ) +
        Real.sqrt (((P.community 1).card : ℝ) ^ 2 +
          4 * (((P.community 1).card : ℝ) - 1) * (2 * ((P.community 0).card : ℝ) - 1))) / 2 := by
    rw [hcard, hc0, hc1]; norm_num
    have h64 : (8 : ℝ) < Real.sqrt 76 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hx : Sum.inl 0 ∈ P.community 0 := by decide
  have hy : Sum.inr (Sum.inl 0) ∈ P.community 1 := by decide
  have hadj : G.Adj (Sum.inl 0) (Sum.inr (Sum.inl 0)) := by decide
  refine ⟨G, inferInstance, P, Sum.inl 0, Sum.inr (Sum.inl 0),
    hc0, hc1, hc2, hcard, hmin, hlt, hx, hy, hadj,
    fun α hα₀ hα₁ ↦ thm_main_thm_min_card_partition G P (by decide) hmin hx hy hadj hα₀ hα₁, ?_⟩
  rw [← lazyOllivierRicci_zero]
  exact thm_main_thm_strict G (P.isCommunity 0) (P.isCommunity 1) (P.pairwise_disjoint (by decide))
    (by omega) hlt hx hy hadj le_rfl zero_lt_one

end Papers.arxiv_2407_06197

end
