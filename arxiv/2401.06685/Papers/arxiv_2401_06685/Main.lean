module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung Nguyen, Alex Scott, Paul Seymour, "A
   counterexample to the coarse Menger conjecture", arXiv:2401.06685,
   https://arxiv.org/abs/2401.06685. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Product
public import Papers.arxiv_2401_06685.Counterexample

import PaperLib.Combinatorics.SimpleGraph.CoarseMenger.TwoPaths

/-!
# Refutation of the Coarse Menger Conjecture and Complete `k ≤ 2` Dichotomy (`arxiv-2401.06685`)

This module derives the main conclusions of Nguyen, Scott, and Seymour (`arxiv-2401.06685`,
Sections 1 and 4), combining `SimpleGraph.counterGraph`,
`SimpleGraph.hasCoarseMengerProp_two_three`, and
`SimpleGraph.coarseMengerConjectureAtUniv_dist_one`:

1. **Bounded-degree refutation for `k ≥ 3` and `d ≥ 3` (`\label{conj}`, `\label{construction}`)**:
   defines `SimpleGraph.counterPaddedGraph k ℓ` as the disjoint sum of `counterGraph ℓ` with
   `k - 3` isolated terminal vertices (`SimpleGraph.CounterPaddedVertex`,
   `SimpleGraph.counterPaddedS`, `SimpleGraph.counterPaddedT`). This finite graph has maximum
   degree `3`, admits no `k` `S`–`T` paths at pairwise distance at least `d` (`3 ≤ d`), and admits
   no `ℓ`-coarse separator of size at most `k - 1` (`1 ≤ ℓ`). Consequently,
   `CoarseMengerConjectureAtUniv`, `CoarseMengerConjectureUniv`, and the bounded-degree-`3`
   version all fail whenever `3 ≤ k` and `3 ≤ d`.
2. **Complete coarse Menger dichotomy**:
   combines the `k ≤ 2` resolutions (`CoarseMengerConjectureAtUniv.of_three` with
   `SimpleGraph.coarseMengerConjectureAtUniv_two_three` and base cases `k = 0, 1`) with the
   `k ≥ 3, d ≥ 3` refutation to prove
   `CoarseMengerConjectureAtUniv.{u} k d ↔ k ≤ 2` for all `3 ≤ d`, together with the `d = 1`
   Menger case (`SimpleGraph.coarseMengerConjectureAtUniv_dist_one`).
3. **Disjoint-copy linear-ball lower bound `3r ≤ n` (`\label{conj3}` and `main.tex:1198`)**:
   defines `SimpleGraph.sigmaCounterGraph r ℓ` as `r` copies of `counterGraph ℓ` via
   `SimpleGraph.sigmaGraph`, proves maximum degree at most `3`, failure of `2r + 1` paths at
   pairwise distance `d ≥ 3`, and necessity of at least `3r` balls of radius `ℓ`
   (`3 * r ≤ n` in `LinearBallCoarseMengerConjectureAtUniv (2 * r + 1) d`), paired with
   compiling counterexamples refuting the stronger `n ≥ ⌊3k/2⌋` claim at `main.tex:1198` (both on
   `r` copies via the `3r`-separator `sigmaCounterS r ℓ` and globally at `k = 2` with `n = 1 < 3`).

## Main declarations

* `SimpleGraph.CounterPaddedVertex`, `SimpleGraph.counterPaddedGraph`,
  `SimpleGraph.counterPaddedGraph_def`, `SimpleGraph.counterPaddedS`,
  `SimpleGraph.counterPaddedS_def`, `SimpleGraph.mem_counterPaddedS_iff`,
  `SimpleGraph.counterPaddedT`, `SimpleGraph.counterPaddedT_def`,
  `SimpleGraph.mem_counterPaddedT_iff`.
* `SimpleGraph.counterPaddedGraph_maxDegree_le_three`,
  `SimpleGraph.counterPaddedGraph_exists_deg_three`,
  `SimpleGraph.counterPaddedGraph_not_hasDistSeparatedPaths`,
  `SimpleGraph.counterPaddedGraph_not_hasCoarseSeparatorCardLe`,
  `SimpleGraph.counterPaddedGraph_not_hasCoarseMengerProp`,
  `SimpleGraph.exists_bounded_degree_coarseMenger_counterexample`.
* `SimpleGraph.not_bounded_degree_coarseMenger_at`,
  `SimpleGraph.not_bounded_degree_coarseMenger_of_le`, `SimpleGraph.not_coarseMengerConjectureAt`,
  `SimpleGraph.not_coarseMengerConjectureAtUniv`, `SimpleGraph.not_coarseMengerConjecture`,
  `SimpleGraph.not_coarseMengerConjectureUniv`.
* `SimpleGraph.coarseMengerConjectureAtUniv_of_le_two`,
  `SimpleGraph.coarseMengerConjectureAtUniv_iff_le_two`,
  `SimpleGraph.coarseMengerConjectureAt_iff_le_two`,
  `SimpleGraph.coarseMengerConjectureAtUniv_settled_cases`.
* `SimpleGraph.counterPaddedGraph_witness_pred_paths`,
  `SimpleGraph.counterPaddedGraph_witness_sep`.
* `SimpleGraph.SigmaCounterVertex`, `SimpleGraph.sigmaCounterGraph`,
  `SimpleGraph.sigmaCounterGraph_def`, `SimpleGraph.sigmaCounterGraph_adj_mk_mk`,
  `SimpleGraph.sigmaCounterS`, `SimpleGraph.sigmaCounterS_def`,
  `SimpleGraph.mem_sigmaCounterS_iff`, `SimpleGraph.sigmaCounterT`,
  `SimpleGraph.sigmaCounterT_def`, `SimpleGraph.mem_sigmaCounterT_iff`.
* `SimpleGraph.sigmaCounterGraph_maxDegree_le_three`,
  `SimpleGraph.sigmaCounterGraph_not_hasDistSeparatedPaths`,
  `SimpleGraph.three_mul_le_of_isCoarseSeparator_sigmaCounterGraph`,
  `SimpleGraph.sigmaCounterGraph_not_hasCoarseSeparatorCardLe`,
  `SimpleGraph.three_mul_le_of_linearBallCoarseMenger`,
  `SimpleGraph.sigmaCounterGraph_hasCoarseSeparatorCardLe_three_mul`,
  `SimpleGraph.exists_counterexample_linearBall_floor_bound`,
  `SimpleGraph.not_three_mul_div_two_le_linearBallCoarseMenger`,
  `SimpleGraph.sigmaCounterGraph_witness_two_mul_paths`.

## Source correspondence

Corresponds to `main.tex`:
* Abstract (lines 77–78) and Section 1 (lines 108–123): refutation of `\label{conj}` for all
  `k ≥ 3, d ≥ 3` with maximum degree `3` and dichotomy `k ≤ 2` vs `k ≥ 3`.
* Section 4 (lines 1187–1199): bounded-degree failure for `d > 2`, `\label{conj3}`, and the
  `r`-copy lower bound `3r ≤ n`.
-/

@[expose] public section

namespace Papers.arxiv_2401_06685

open SimpleGraph

/-! ### 1. Disjoint-Sum and Constant-Fiber Union Metric Helpers -/

section WalkHelpers

private lemma sumWalk_toLeft {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {x y : V ⊕ W} (p : (G ⊕g H).Walk x y) {u : V} (hx : x = .inl u) :
    ∃ v : V, y = .inl v ∧ ∃ q : G.Walk u v,
      q.length = p.length ∧
      (∀ w ∈ q.support, (Sum.inl w : V ⊕ W) ∈ p.support) := by
  induction p generalizing u with
  | nil =>
    subst hx
    refine ⟨u, rfl, Walk.nil, rfl, fun w hw ↦ ?_⟩
    have hwu : w = u := by simpa using hw
    subst hwu
    exact Walk.start_mem_support _
  | @cons _ y₁ _ hadj _ ih =>
    subst hx
    rcases y₁ with w₁ | w₁
    · have hadjG : G.Adj u w₁ := sum_adj_inl.mp hadj
      obtain ⟨v, hy, q, hlen, hqp⟩ := ih rfl
      refine ⟨v, hy, Walk.cons hadjG q, by simp [hlen], fun w hw ↦ ?_⟩
      simp only [Walk.support_cons, List.mem_cons] at hw ⊢
      rcases hw with rfl | hw'
      · exact Or.inl rfl
      · exact Or.inr (hqp w hw')
    · exact False.elim (not_adj_sum_inl_inr u w₁ hadj)

private lemma edist_sum_inl_inl {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (u v : V) :
    (G ⊕g H).edist (.inl u) (.inl v) = G.edist u v := by
  refine le_antisymm (Embedding.sumInl.toHom.edist_le u v) ?_
  rw [edist_eq_sInf]
  refine le_sInf ?_
  rintro _ ⟨p, rfl⟩
  obtain ⟨v', hv', q, hlen, _⟩ := sumWalk_toLeft p rfl
  obtain rfl : v' = v := Sum.inl.inj hv'.symm
  exact (Walk.edist_le q).trans_eq (congrArg Nat.cast hlen)

private lemma edist_sum_inr_eq_top_of_ne {V W : Type*} (G : SimpleGraph V) (j : W)
    {x : V ⊕ W} (hx : x ≠ .inr j) :
    (G ⊕g (⊥ : SimpleGraph W)).edist x (.inr j) = ⊤ := by
  refine edist_eq_top_of_not_reachable fun ⟨p⟩ ↦ hx ?_
  have hall : ∀ {x y : V ⊕ W},
      (G ⊕g (⊥ : SimpleGraph W)).Walk x y → y = .inr j → x = .inr j := by
    intro x y q hy
    induction q with
    | nil => exact hy
    | @cons x z _ hadj _ ih =>
      obtain rfl := ih hy
      rcases x with u | w
      · exact False.elim (not_adj_sum_inl_inr u j hadj)
      · have hadjBot : (⊥ : SimpleGraph W).Adj w j := sum_adj_inr.mp hadj
        simp at hadjBot
  exact hall p rfl

private lemma constSigmaAdj_iff {ι V : Type*} {G : SimpleGraph V} {x y : Σ _ : ι, V} :
    (sigmaGraph (fun _ : ι ↦ G)).Adj x y ↔ x.1 = y.1 ∧ G.Adj x.2 y.2 := by
  rw [sigmaGraph_adj_iff]
  exact ⟨fun ⟨h, hadj⟩ ↦ ⟨h, by simpa using hadj⟩, fun ⟨h, hadj⟩ ↦ ⟨h, by simpa using hadj⟩⟩

private lemma constSigmaWalk_proj {ι V : Type*} {G : SimpleGraph V} :
    ∀ {x y : Σ _ : ι, V} (p : (sigmaGraph (fun _ : ι ↦ G)).Walk x y),
      x.1 = y.1 ∧ ∃ q : G.Walk x.2 y.2,
        q.length = p.length ∧
        (∀ u ∈ q.support, (⟨x.1, u⟩ : Σ _ : ι, V) ∈ p.support)
  | x, _, Walk.nil => ⟨rfl, Walk.nil, rfl, fun u hu ↦ by
      have hux : u = x.2 := by simpa using hu
      subst hux; exact Walk.start_mem_support _⟩
  | x, _, @Walk.cons _ _ _ w _ hadj r => by
    obtain ⟨hxw, hadjw⟩ := constSigmaAdj_iff.mp hadj
    obtain ⟨hwy, q, hlen, hqp⟩ := constSigmaWalk_proj r
    refine ⟨hxw.trans hwy, Walk.cons hadjw q, by simp [hlen], fun u hu ↦ ?_⟩
    simp only [Walk.support_cons, List.mem_cons] at hu
    rcases hu with rfl | hu'
    · exact List.mem_cons_self
    · refine List.mem_cons_of_mem x ?_
      have hmem := hqp u hu'
      have hmk : (⟨x.1, u⟩ : Σ _ : ι, V) = ⟨w.1, u⟩ := Sigma.ext hxw (by simp)
      rwa [hmk]

private def constSigmaMkEmb {ι V : Type*} (G : SimpleGraph V) (i : ι) :
    G ↪g sigmaGraph (fun _ : ι ↦ G) where
  toFun u := ⟨i, u⟩
  inj' _ _ h := by cases h; rfl
  map_rel_iff' := sigmaGraph_adj_mk_mk _ _ _

private lemma edist_constSigma_mk_mk {ι V : Type*} (G : SimpleGraph V) (i : ι) (u v : V) :
    (sigmaGraph (fun _ : ι ↦ G)).edist ⟨i, u⟩ ⟨i, v⟩ = G.edist u v := by
  refine le_antisymm ((constSigmaMkEmb G i).toHom.edist_le u v) ?_
  rw [edist_eq_sInf]
  refine le_sInf ?_
  rintro _ ⟨p, rfl⟩
  obtain ⟨_, q, hlen, _⟩ := constSigmaWalk_proj p
  exact (Walk.edist_le q).trans_eq (congrArg Nat.cast hlen)

private lemma edist_constSigma_of_fst_ne {ι V : Type*} (G : SimpleGraph V) {x y : Σ _ : ι, V}
    (hne : x.1 ≠ y.1) :
    (sigmaGraph (fun _ : ι ↦ G)).edist x y = ⊤ :=
  edist_eq_top_of_not_reachable fun ⟨p⟩ ↦ hne (constSigmaWalk_proj p).1

private lemma constSigma_neighborSet_encard {ι V : Type*} (G : SimpleGraph V) (p : Σ _ : ι, V) :
    ((sigmaGraph (fun _ : ι ↦ G)).neighborSet p).encard = (G.neighborSet p.2).encard := by
  have himg :
      (sigmaGraph (fun _ : ι ↦ G)).neighborSet p = Sigma.mk p.1 '' G.neighborSet p.2 := by
    ext ⟨j, v⟩
    simp only [mem_neighborSet, constSigmaAdj_iff, Set.mem_image]
    refine ⟨fun ⟨hji, hadj⟩ ↦ ?_, fun ⟨w, hw, heq⟩ ↦ ?_⟩
    · subst hji
      exact ⟨v, hadj, rfl⟩
    · obtain ⟨rfl, rfl⟩ := heq
      exact ⟨rfl, hw⟩
  rw [himg, sigma_mk_injective.encard_image]

end WalkHelpers

/-! ### 2. Padded Counterexamples for All `k ≥ 3, d ≥ 3` and the `k ≤ 2` Dichotomy -/

section PaddedCounterexample

universe u

/-- Vertex type obtained by disjointly uniting `CounterVertex ℓ` with `k - 3` isolated terminal
vertices. -/
abbrev CounterPaddedVertex (k ℓ : ℕ) : Type :=
  CounterVertex ℓ ⊕ Fin (k - 3)

/-- Padded counterexample graph `(counterGraph ℓ) ⊕g ⊥` on `CounterPaddedVertex k ℓ` for `k ≥ 3`.
-/
def counterPaddedGraph (k ℓ : ℕ) : SimpleGraph (CounterPaddedVertex k ℓ) :=
  (counterGraph ℓ) ⊕g (⊥ : SimpleGraph (Fin (k - 3)))

lemma counterPaddedGraph_def (k ℓ : ℕ) :
    counterPaddedGraph k ℓ = (counterGraph ℓ) ⊕g (⊥ : SimpleGraph (Fin (k - 3))) := rfl

/-- Left terminal set `counterPaddedS k ℓ` obtained by adjoining the `k - 3` isolated vertices to
`counterS ℓ`. -/
def counterPaddedS (k ℓ : ℕ) : Set (CounterPaddedVertex k ℓ) :=
  Sum.inl '' counterS ℓ ∪ Set.range Sum.inr

lemma counterPaddedS_def (k ℓ : ℕ) :
    counterPaddedS k ℓ = Sum.inl '' counterS ℓ ∪ Set.range Sum.inr := rfl

@[simp, grind =] lemma mem_counterPaddedS_iff {k ℓ : ℕ} {x : CounterPaddedVertex k ℓ} :
    x ∈ counterPaddedS k ℓ ↔ x ∈ Sum.inl '' counterS ℓ ∨ x ∈ Set.range Sum.inr := Iff.rfl

/-- Right terminal set `counterPaddedT k ℓ` obtained by adjoining the `k - 3` isolated vertices to
`counterT ℓ`. -/
def counterPaddedT (k ℓ : ℕ) : Set (CounterPaddedVertex k ℓ) :=
  Sum.inl '' counterT ℓ ∪ Set.range Sum.inr

lemma counterPaddedT_def (k ℓ : ℕ) :
    counterPaddedT k ℓ = Sum.inl '' counterT ℓ ∪ Set.range Sum.inr := rfl

@[simp, grind =] lemma mem_counterPaddedT_iff {k ℓ : ℕ} {x : CounterPaddedVertex k ℓ} :
    x ∈ counterPaddedT k ℓ ↔ x ∈ Sum.inl '' counterT ℓ ∨ x ∈ Set.range Sum.inr := Iff.rfl

/-- Every vertex of `counterPaddedGraph k ℓ` has extended degree at most `3`. -/
theorem counterPaddedGraph_maxDegree_le_three (k ℓ : ℕ) (x : CounterPaddedVertex k ℓ) :
    ((counterPaddedGraph k ℓ).neighborSet x).encard ≤ 3 := by
  rw [counterPaddedGraph_def]
  rcases x with v | j
  · rw [neighborSet_sum_inl, Sum.inl_injective.encard_image]
    exact counterGraph_maxDegree_le_three ℓ v
  · rw [neighborSet_sum_inr, neighborSet_bot, Set.image_empty, Set.encard_empty]
    simp

/-- For `1 ≤ ℓ`, `counterPaddedGraph k ℓ` attains maximum degree `3`. -/
theorem counterPaddedGraph_exists_deg_three (k : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ x : CounterPaddedVertex k ℓ, ((counterPaddedGraph k ℓ).neighborSet x).encard = 3 := by
  obtain ⟨v, hv⟩ := counterGraph_exists_deg_three hℓ
  refine ⟨Sum.inl v, ?_⟩
  rw [counterPaddedGraph_def, neighborSet_sum_inl, Sum.inl_injective.encard_image]
  exact hv

/-- For `3 ≤ k`, `3 ≤ d`, and `1 ≤ ℓ`, `counterPaddedGraph k ℓ` admits no `k` `S`–`T` paths at
pairwise distance at least `d`. -/
theorem counterPaddedGraph_not_hasDistSeparatedPaths {k d ℓ : ℕ} (hk : 3 ≤ k) (hd : 3 ≤ d)
    (hℓ : 1 ≤ ℓ) :
    ¬ (counterPaddedGraph k ℓ).HasDistSeparatedPaths
        (counterPaddedS k ℓ) (counterPaddedT k ℓ) k d := by
  intro hpaths
  have h3 : (counterPaddedGraph k ℓ).HasDistSeparatedPaths
      (counterPaddedS k ℓ) (counterPaddedT k ℓ) k 3 := hpaths.anti_dist hd
  rw [counterPaddedGraph_def] at h3
  obtain ⟨a, b, P, ha, hb, _, hpair⟩ := h3
  classical
  let A_inr : Finset (Fin k) := Finset.univ.filter fun i ↦ ∃ j : Fin (k - 3), a i = Sum.inr j
  let A_inl : Finset (Fin k) := Finset.univ.filter fun i ↦ ¬ ∃ j : Fin (k - 3), a i = Sum.inr j
  have hcard_inr : A_inr.card ≤ k - 3 := by
    have hinj : ∀ i₁ ∈ A_inr, ∀ i₂ ∈ A_inr, ∀ {j : Fin (k - 3)},
        a i₁ = Sum.inr j → a i₂ = Sum.inr j → i₁ = i₂ := by
      intro i₁ _ i₂ _ j h1 h2
      by_contra hne
      have hdist := le_edistSets_iff.mp (hpair hne) (a i₁) (P i₁).start_mem_support
        (a i₂) (P i₂).start_mem_support
      rw [h1, h2, edist_self] at hdist
      exact absurd hdist (by decide)
    choose f hf using fun i : A_inr ↦ (Finset.mem_filter.mp i.2).2
    have hf_inj : Function.Injective f := fun i₁ i₂ heq ↦
      Subtype.ext (hinj i₁.1 i₁.2 i₂.1 i₂.2 (hf i₁) (heq ▸ hf i₂))
    simpa using Fintype.card_le_of_injective f hf_inj
  have hcard_sum : A_inr.card + A_inl.card = k := by
    simpa [A_inr, A_inl] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin k))) (p := fun i ↦ ∃ j : Fin (k - 3), a i = Sum.inr j)
  have hcard_inl : 3 ≤ A_inl.card := by omega
  let e3 : Fin 3 ↪ Fin k :=
    (Fin.castLEEmb hcard_inl).trans (A_inl.orderEmbOfFin rfl).toEmbedding
  have he_inl : ∀ m : Fin 3, ∃ s ∈ counterS ℓ, a (e3 m) = Sum.inl s := fun m ↦ by
    have hmem : e3 m ∈ A_inl :=
      Finset.orderEmbOfFin_mem A_inl rfl ⟨m.1, lt_of_lt_of_le m.2 hcard_inl⟩
    have hnot : ¬ ∃ j : Fin (k - 3), a (e3 m) = Sum.inr j := (Finset.mem_filter.mp hmem).2
    rcases mem_counterPaddedS_iff.mp (ha (e3 m)) with ⟨s, hs, hsa⟩ | ⟨j, hj⟩
    · exact ⟨s, hs, hsa.symm⟩
    · exact False.elim (hnot ⟨j, hj.symm⟩)
  choose a' ha' ha'_eq using he_inl
  have hproj : ∀ m : Fin 3, ∃ b' ∈ counterT ℓ, ∃ q : (counterGraph ℓ).Walk (a' m) b',
      (∀ w ∈ q.support, (Sum.inl w : CounterPaddedVertex k ℓ) ∈ (P (e3 m)).support) := fun m ↦ by
    obtain ⟨b', hb'_eq, q, _, hqp⟩ := sumWalk_toLeft (P (e3 m)) (ha'_eq m)
    have hb'T : b' ∈ counterT ℓ := by
      have hbm := hb (e3 m)
      rw [hb'_eq, mem_counterPaddedT_iff] at hbm
      rcases hbm with ⟨t, ht, hteq⟩ | ⟨_, h⟩
      · exact (Sum.inl.inj hteq) ▸ ht
      · cases h
    exact ⟨b', hb'T, q, hqp⟩
  choose b' hb' q hq_sup using hproj
  refine counterGraph_not_hasDistSeparatedPaths_three hℓ
    (hasDistSeparatedPaths_iff_exists_walks.mpr ⟨a', b', q, ha', hb', fun i j hij ↦ ?_⟩)
  dsimp only
  rw [le_edistSets_iff]
  intro x hx y hy
  have h3_pair := le_edistSets_iff.mp (hpair (e3.injective.ne hij))
    (Sum.inl x) (hq_sup i x hx) (Sum.inl y) (hq_sup j y hy)
  rwa [edist_sum_inl_inl] at h3_pair

/-- For `3 ≤ k` and `1 ≤ ℓ`, `counterPaddedGraph k ℓ` admits no `ℓ`-coarse separator of size at
most `k - 1` between `counterPaddedS k ℓ` and `counterPaddedT k ℓ`. -/
theorem counterPaddedGraph_not_hasCoarseSeparatorCardLe {k ℓ : ℕ} (hk : 3 ≤ k) (hℓ : 1 ≤ ℓ) :
    ¬ (counterPaddedGraph k ℓ).HasCoarseSeparatorCardLe
        (counterPaddedS k ℓ) (counterPaddedT k ℓ) (k - 1) ℓ := by
  intro hsep
  rw [counterPaddedGraph_def] at hsep
  obtain ⟨X, hXcard, hXsep⟩ := hasCoarseSeparatorCardLe_iff_exists_finset.mp hsep
  classical
  have hinr_mem : ∀ j : Fin (k - 3), (Sum.inr j : CounterPaddedVertex k ℓ) ∈ X := fun j ↦ by
    obtain ⟨x, hxX, w, hw, hdist⟩ := hXsep (.inr j) (Or.inr ⟨j, rfl⟩)
      (.inr j) (Or.inr ⟨j, rfl⟩) Walk.nil Walk.IsPath.nil
    have hwj : w = Sum.inr j := by simpa using hw
    rw [hwj] at hdist
    have hxeq : x = .inr j := by
      by_contra hne
      rw [edist_sum_inr_eq_top_of_ne (counterGraph ℓ) j hne] at hdist
      exact not_le_of_gt (WithTop.coe_lt_top ℓ) hdist
    exact hxeq ▸ hxX
  let X_inr : Finset (CounterPaddedVertex k ℓ) := Finset.univ.image Sum.inr
  have hsub_inr : X_inr ⊆ X := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact hinr_mem j
  have hcard_Xinr : X_inr.card = k - 3 := by
    rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  let Y : Finset (CounterVertex ℓ) := X.preimage Sum.inl (fun _ _ _ _ h ↦ Sum.inl.inj h)
  have hY_card : Y.card ≤ 2 := by
    have hmap_sub : Y.image Sum.inl ⊆ X \ X_inr := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_preimage.mp hv, fun hmem ↦ ?_⟩
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      cases hj
    have hle := Finset.card_le_card hmap_sub
    rw [Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_sdiff_of_subset hsub_inr, hcard_Xinr] at hle
    omega
  refine counterGraph_not_hasCoarseSeparatorCardLe hℓ
    (hasCoarseSeparatorCardLe_iff_exists_finset.mpr ⟨Y, hY_card, fun u hu v hv p hp ↦ ?_⟩)
  let emb := Embedding.sumInl (G := counterGraph ℓ) (H := (⊥ : SimpleGraph (Fin (k - 3))))
  let p' := p.map emb.toHom
  obtain ⟨x, hxX, w, hw, hdist⟩ := hXsep (.inl u) (Or.inl ⟨u, hu, rfl⟩)
    (.inl v) (Or.inl ⟨v, hv, rfl⟩) p' (hp.map emb.injective)
  have hw_map : ∃ w₀ ∈ p.support, w = Sum.inl w₀ := by
    change w ∈ p'.support at hw
    rw [Walk.support_map, List.mem_map] at hw
    obtain ⟨w₀, hw₀, rfl⟩ := hw
    exact ⟨w₀, hw₀, rfl⟩
  obtain ⟨w₀, hw₀, rfl⟩ := hw_map
  rcases x with x₀ | j
  · refine ⟨x₀, Finset.mem_preimage.mpr hxX, w₀, hw₀, ?_⟩
    rwa [← edist_sum_inl_inl (counterGraph ℓ) (⊥ : SimpleGraph (Fin (k - 3))) x₀ w₀]
  · rw [edist_comm, edist_sum_inr_eq_top_of_ne (counterGraph ℓ) j (by simp)] at hdist
    exact False.elim (not_le_of_gt (WithTop.coe_lt_top ℓ) hdist)

/-- For `3 ≤ k`, `3 ≤ d`, and `1 ≤ ℓ`, `counterPaddedGraph k ℓ` violates
`HasCoarseMengerProp (counterPaddedS k ℓ) (counterPaddedT k ℓ) k d (k - 1) ℓ`. -/
theorem counterPaddedGraph_not_hasCoarseMengerProp {k d ℓ : ℕ} (hk : 3 ≤ k) (hd : 3 ≤ d)
    (hℓ : 1 ≤ ℓ) :
    ¬ (counterPaddedGraph k ℓ).HasCoarseMengerProp
        (counterPaddedS k ℓ) (counterPaddedT k ℓ) k d (k - 1) ℓ := by
  rintro (hp | hs)
  · exact counterPaddedGraph_not_hasDistSeparatedPaths hk hd hℓ hp
  · exact counterPaddedGraph_not_hasCoarseSeparatorCardLe hk hℓ hs

/-- **Bounded-degree counterexample for all `k ≥ 3`, `d ≥ 3`, and `ℓ ≥ 1`**: there exists a
finite simple graph `G` of maximum degree `3` and vertex sets `S, T ⊆ V` failing
`G.HasCoarseMengerProp S T k d (k - 1) ℓ`. -/
theorem exists_bounded_degree_coarseMenger_counterexample {k d ℓ : ℕ} (hk : 3 ≤ k) (hd : 3 ≤ d)
    (hℓ : 1 ≤ ℓ) :
    ∃ (V : Type), Finite V ∧ ∃ (G : SimpleGraph V) (S T : Set V),
      (∀ x : V, (G.neighborSet x).encard ≤ 3) ∧
      (∃ x : V, (G.neighborSet x).encard = 3) ∧
      ¬ G.HasCoarseMengerProp S T k d (k - 1) ℓ :=
  ⟨CounterPaddedVertex k ℓ, inferInstance, counterPaddedGraph k ℓ,
    counterPaddedS k ℓ, counterPaddedT k ℓ,
    counterPaddedGraph_maxDegree_le_three k ℓ,
    counterPaddedGraph_exists_deg_three k hℓ,
    counterPaddedGraph_not_hasCoarseMengerProp hk hd hℓ⟩

/-- **Failure of bounded-degree coarse Menger for `k ≥ 3` and `d ≥ 3`**: restricting to finite
simple graphs of maximum degree at most `3` still does not rescue the `(k, d, k - 1, ℓ)` coarse
Menger property. -/
theorem not_bounded_degree_coarseMenger_at {k d : ℕ} (hk : 3 ≤ k) (hd : 3 ≤ d) :
    ¬ ∃ ℓ : ℕ, ∀ (V : Type) [Finite V] (G : SimpleGraph V) (S T : Set V),
        (∀ x : V, (G.neighborSet x).encard ≤ 3) → G.HasCoarseMengerProp S T k d (k - 1) ℓ := by
  rintro ⟨ℓ, hG⟩
  let ℓ' := max ℓ 1
  have hℓ' : 1 ≤ ℓ' := le_max_right ℓ 1
  have hprop := hG (CounterPaddedVertex k ℓ') (counterPaddedGraph k ℓ')
    (counterPaddedS k ℓ') (counterPaddedT k ℓ') (counterPaddedGraph_maxDegree_le_three k ℓ')
  exact counterPaddedGraph_not_hasCoarseMengerProp hk hd hℓ'
    (hprop.mono (le_refl k) (le_refl d) (le_refl _) (le_max_left ℓ 1))

/-- Any bounded-degree relaxation with degree bound `Δ ≥ 3` fails for `k ≥ 3` and `d ≥ 3`. -/
theorem not_bounded_degree_coarseMenger_of_le {k d Δ : ℕ} (hk : 3 ≤ k) (hd : 3 ≤ d)
    (hΔ : 3 ≤ Δ) :
    ¬ ∃ ℓ : ℕ, ∀ (V : Type) [Finite V] (G : SimpleGraph V) (S T : Set V),
        (∀ x : V, (G.neighborSet x).encard ≤ Δ) → G.HasCoarseMengerProp S T k d (k - 1) ℓ :=
  fun ⟨ℓ, hG⟩ ↦ not_bounded_degree_coarseMenger_at hk hd
    ⟨ℓ, fun V _ G S T hdeg ↦ hG V G S T fun x ↦ (hdeg x).trans (Nat.cast_le.mpr hΔ)⟩

/-- **Refutation of `CoarseMengerConjectureAt k d` for all `k ≥ 3` and `d ≥ 3`**:
`CoarseMengerConjectureAt k d` is false whenever `3 ≤ k` and `3 ≤ d`. -/
theorem not_coarseMengerConjectureAt {k d : ℕ} (hk : 3 ≤ k) (hd : 3 ≤ d) :
    ¬ CoarseMengerConjectureAt k d := by
  rintro ⟨ℓ, _, hG⟩
  exact not_bounded_degree_coarseMenger_at hk hd
    ⟨ℓ, fun V _ G S T _ ↦ hG V G S T⟩

/-- **Universe-polymorphic refutation of `CoarseMengerConjectureAtUniv.{u} k d`** for all `3 ≤ k`
and `3 ≤ d`. -/
theorem not_coarseMengerConjectureAtUniv {k d : ℕ} (hk : 3 ≤ k) (hd : 3 ≤ d) :
    ¬ CoarseMengerConjectureAtUniv.{u} k d :=
  fun h ↦ not_coarseMengerConjectureAt hk hd h.coarseMengerConjectureAt

/-- **Disproof of the Coarse Menger Conjecture**: `¬ CoarseMengerConjecture`. -/
theorem not_coarseMengerConjecture : ¬ CoarseMengerConjecture :=
  fun h ↦ not_coarseMengerConjectureAt (by decide) (by decide) (h 3 3 (by decide) (by decide))

/-- **Universe-polymorphic disproof of `CoarseMengerConjectureUniv.{u}`**:
`¬ CoarseMengerConjectureUniv.{u}`. -/
theorem not_coarseMengerConjectureUniv : ¬ CoarseMengerConjectureUniv.{u} :=
  fun h ↦ not_coarseMengerConjectureAtUniv (by decide) (by decide) (h 3 3 (by decide) (by decide))

/-- **Unconditional `k ≤ 2` coarse Menger theorem**: for `k ≤ 2` and `1 ≤ d`,
`CoarseMengerConjectureAtUniv.{u} k d` holds unconditionally. -/
theorem coarseMengerConjectureAtUniv_of_le_two {k d : ℕ} (hk : k ≤ 2) (hd : 1 ≤ d) :
    CoarseMengerConjectureAtUniv.{u} k d := by
  rcases Nat.lt_or_eq_of_le hk with hk2 | rfl
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk2) with hk1 | rfl
    · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk1
      exact coarseMengerConjectureAtUniv_zero.{u} d
    · exact coarseMengerConjectureAtUniv_one.{u} d
  · exact coarseMengerConjectureAtUniv_two.{u} hd

/-- **Complete coarse Menger dichotomy (`d ≥ 3`)**: for every `d ≥ 3`,
`CoarseMengerConjectureAtUniv.{u} k d ↔ k ≤ 2`. -/
theorem coarseMengerConjectureAtUniv_iff_le_two {k d : ℕ} (hd : 3 ≤ d) :
    CoarseMengerConjectureAtUniv.{u} k d ↔ k ≤ 2 :=
  ⟨fun h ↦ by
    by_contra hgt
    push Not at hgt
    exact not_coarseMengerConjectureAtUniv hgt hd h,
   fun hk ↦ coarseMengerConjectureAtUniv_of_le_two hk (by omega)⟩

/-- **Complete `Type`-level coarse Menger dichotomy (`d ≥ 3`)**:
`CoarseMengerConjectureAt k d ↔ k ≤ 2`. -/
theorem coarseMengerConjectureAt_iff_le_two {k d : ℕ} (hd : 3 ≤ d) :
    CoarseMengerConjectureAt k d ↔ k ≤ 2 :=
  coarseMengerConjectureAtUniv_iff_le_two.{0} hd

/-- **All settled regimes of `CoarseMengerConjectureAtUniv`**: true at `d = 1` for all `k` (via
classical Menger), true at `k ≤ 2` for all `1 ≤ d` (via `k = 0, 1` and `k = 2`), and false for
all `3 ≤ k, 3 ≤ d`. -/
theorem coarseMengerConjectureAtUniv_settled_cases :
    (∀ k : ℕ, CoarseMengerConjectureAtUniv.{u} k 1) ∧
      (∀ k d : ℕ, k ≤ 2 → 1 ≤ d → CoarseMengerConjectureAtUniv.{u} k d) ∧
      (∀ k d : ℕ, 3 ≤ k → 3 ≤ d → ¬ CoarseMengerConjectureAtUniv.{u} k d) :=
  ⟨coarseMengerConjectureAtUniv_dist_one.{u},
   fun _ _ hk hd ↦ coarseMengerConjectureAtUniv_of_le_two.{u} hk hd,
   fun _ _ hk hd ↦ not_coarseMengerConjectureAtUniv.{u} hk hd⟩

/-- Positive `(k - 1)`-paths sharpness witness on `counterPaddedGraph k 1`: for every `k ≥ 3`,
`counterPaddedGraph k 1` admits `k - 1` `counterPaddedS k 1`–`counterPaddedT k 1` paths pairwise at
distance at least `3` (sharp against `k` paths failing). -/
theorem counterPaddedGraph_witness_pred_paths {k : ℕ} (hk : 3 ≤ k) :
    Nontrivial (CounterPaddedVertex k 1) ∧
      (counterPaddedGraph k 1).HasDistSeparatedPaths
        (counterPaddedS k 1) (counterPaddedT k 1) (k - 1) 3 := by
  obtain ⟨hnt, a₂, b₂, P₂, ha₂, hb₂, hP₂, hpair₂⟩ := counterGraph_witness_two_paths
  obtain ⟨x, y, hxy⟩ := hnt
  refine ⟨⟨⟨.inl x, .inl y, fun h ↦ hxy (Sum.inl.inj h)⟩⟩, ?_⟩
  let f : Fin (k - 1) → CounterPaddedVertex k 1 := fun i ↦
    if hi : i.1 < 2 then .inl (a₂ ⟨i.1, hi⟩) else .inr ⟨i.1 - 2, by omega⟩
  let g : Fin (k - 1) → CounterPaddedVertex k 1 := fun i ↦
    if hi : i.1 < 2 then .inl (b₂ ⟨i.1, hi⟩) else .inr ⟨i.1 - 2, by omega⟩
  let emb : counterGraph 1 ↪g counterPaddedGraph k 1 :=
    Embedding.sumInl (G := counterGraph 1) (H := (⊥ : SimpleGraph (Fin (k - 3))))
  let Q : ∀ i : Fin (k - 1), (counterPaddedGraph k 1).Walk (f i) (g i) := fun i ↦
    if hi : i.1 < 2 then
      ((P₂ ⟨i.1, hi⟩).map emb.toHom).copy
        (by dsimp only [f]; split_ifs; rfl) (by dsimp only [g]; split_ifs; rfl)
    else
      (@Walk.nil _ (counterPaddedGraph k 1) (Sum.inr ⟨i.1 - 2, by omega⟩)).copy
        (by dsimp only [f]; split_ifs; rfl) (by dsimp only [g]; split_ifs; rfl)
  refine ⟨f, g, Q, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · dsimp only [f]
    split_ifs with hi
    · exact Or.inl ⟨a₂ ⟨i.1, hi⟩, ha₂ _, rfl⟩
    · exact Or.inr ⟨⟨i.1 - 2, by omega⟩, rfl⟩
  · dsimp only [g]
    split_ifs with hi
    · exact Or.inl ⟨b₂ ⟨i.1, hi⟩, hb₂ _, rfl⟩
    · exact Or.inr ⟨⟨i.1 - 2, by omega⟩, rfl⟩
  · dsimp only [Q]
    split_ifs with hi
    · exact (Walk.isPath_copy _ _ _).mpr ((hP₂ _).map emb.injective)
    · exact (Walk.isPath_copy _ _ _).mpr Walk.IsPath.nil
  · dsimp only; rw [le_edistSets_iff]; intro u hu v hv
    have hsup_inl : ∀ {m : Fin (k - 1)} (hm : m.1 < 2) {z : CounterPaddedVertex k 1},
        z ∈ (Q m).support → ∃ w ∈ (P₂ ⟨m.1, hm⟩).support, z = .inl w := by
      intro m hm z hz
      dsimp only [Q] at hz
      split at hz
      · rw [Walk.support_copy, Walk.support_map, List.mem_map] at hz
        obtain ⟨w, hw, rfl⟩ := hz
        exact ⟨w, hw, rfl⟩
      · contradiction
    have hsup_inr : ∀ {m : Fin (k - 1)} (hm : ¬ m.1 < 2) {z : CounterPaddedVertex k 1},
        z ∈ (Q m).support → z = .inr ⟨m.1 - 2, by omega⟩ := by
      intro m hm z hz
      dsimp only [Q] at hz
      split at hz
      · contradiction
      · rwa [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hz
    by_cases hi : i.1 < 2 <;> by_cases hj : j.1 < 2
    · obtain ⟨u₀, hu₀, rfl⟩ := hsup_inl hi hu
      obtain ⟨v₀, hv₀, rfl⟩ := hsup_inl hj hv
      rw [counterPaddedGraph_def, edist_sum_inl_inl]
      have hij2 : (⟨i.1, hi⟩ : Fin 2) ≠ ⟨j.1, hj⟩ := fun h ↦ hij (Fin.ext (Fin.mk.inj h))
      exact le_edistSets_iff.mp (hpair₂ hij2) u₀ hu₀ v₀ hv₀
    · obtain ⟨u₀, _, rfl⟩ := hsup_inl hi hu
      obtain rfl := hsup_inr hj hv
      rw [counterPaddedGraph_def, edist_sum_inr_eq_top_of_ne _ _ (by simp)]
      exact le_top
    · obtain rfl := hsup_inr hi hu
      obtain ⟨v₀, _, rfl⟩ := hsup_inl hj hv
      rw [counterPaddedGraph_def, edist_comm, edist_sum_inr_eq_top_of_ne _ _ (by simp)]
      exact le_top
    · obtain rfl := hsup_inr hi hu
      obtain rfl := hsup_inr hj hv
      have hne : (Sum.inr ⟨i.1 - 2, by omega⟩ : CounterPaddedVertex k 1) ≠
          .inr ⟨j.1 - 2, by omega⟩ := fun h ↦ by
        have hv' := Fin.mk.inj (Sum.inr.inj h)
        exact hij (Fin.ext (by omega))
      rw [counterPaddedGraph_def, edist_sum_inr_eq_top_of_ne _ _ hne]
      exact le_top

/-- Positive `k`-separator sharpness witness on `counterPaddedGraph k ℓ`: for `3 ≤ k`,
`counterPaddedS k ℓ` has cardinality at most `k` and is a `0`-coarse (hence `ℓ`-coarse) separator
(sharp against `k - 1` failing for `1 ≤ ℓ`). -/
theorem counterPaddedGraph_witness_sep {k : ℕ} (hk : 3 ≤ k) (ℓ : ℕ) :
    (counterPaddedGraph k ℓ).HasCoarseSeparatorCardLe
      (counterPaddedS k ℓ) (counterPaddedT k ℓ) k ℓ := by
  refine ⟨counterPaddedS k ℓ, ?_, (isCoarseSeparator_zero_iff.mpr fun u hu _ _ p _ ↦
    ⟨u, p.start_mem_support, hu⟩).mono_radius (Nat.zero_le ℓ)⟩
  rw [counterPaddedS_def]
  have hS : (Sum.inl '' counterS ℓ : Set (CounterPaddedVertex k ℓ)).encard ≤ 3 := by
    rw [Sum.inl_injective.encard_image]
    exact counterS_encard_le_three ℓ
  have hR : (Set.range (Sum.inr : Fin (k - 3) → CounterPaddedVertex k ℓ)).encard =
      ((k - 3 : ℕ) : ℕ∞) := by
    rw [← Set.image_univ, Sum.inr_injective.encard_image,
      Set.encard_univ, ENat.card_eq_coe_natCard, Nat.card_fin]
  calc (Sum.inl '' counterS ℓ ∪ Set.range (Sum.inr : Fin (k - 3) → _)).encard
      ≤ (Sum.inl '' counterS ℓ : Set (CounterPaddedVertex k ℓ)).encard +
          (Set.range (Sum.inr : Fin (k - 3) → CounterPaddedVertex k ℓ)).encard :=
        Set.encard_union_le _ _
    _ ≤ (3 : ℕ∞) + ((k - 3 : ℕ) : ℕ∞) := add_le_add hS (le_of_eq hR)
    _ = (k : ℕ∞) := by norm_cast; omega

end PaddedCounterexample

/-! ### 3. Disjoint-Copy Lower Bound `3r ≤ n` (`\label{conj3}`) and `main.tex:1198` Erratum -/

section SigmaCounterexample

/-- Vertex type of `r` disjoint copies of `counterGraph ℓ`. -/
abbrev SigmaCounterVertex (r ℓ : ℕ) : Type :=
  Σ _ : Fin r, CounterVertex ℓ

/-- The disjoint union of `r` copies of `counterGraph ℓ`. -/
def sigmaCounterGraph (r ℓ : ℕ) : SimpleGraph (SigmaCounterVertex r ℓ) :=
  sigmaGraph fun _ : Fin r ↦ counterGraph ℓ

lemma sigmaCounterGraph_def (r ℓ : ℕ) :
    sigmaCounterGraph r ℓ = sigmaGraph fun _ : Fin r ↦ counterGraph ℓ := rfl

@[simp, grind =] lemma sigmaCounterGraph_adj_mk_mk {r ℓ : ℕ} {i : Fin r}
    {u v : CounterVertex ℓ} :
    (sigmaCounterGraph r ℓ).Adj ⟨i, u⟩ ⟨i, v⟩ ↔ (counterGraph ℓ).Adj u v :=
  sigmaGraph_adj_mk_mk _ _ _

/-- Union of the left terminal sets `counterS ℓ` across all `r` copies. -/
def sigmaCounterS (r ℓ : ℕ) : Set (SigmaCounterVertex r ℓ) :=
  {p | p.2 ∈ counterS ℓ}

lemma sigmaCounterS_def (r ℓ : ℕ) :
    sigmaCounterS r ℓ = {p : SigmaCounterVertex r ℓ | p.2 ∈ counterS ℓ} := rfl

@[simp, grind =] lemma mem_sigmaCounterS_iff {r ℓ : ℕ} {p : SigmaCounterVertex r ℓ} :
    p ∈ sigmaCounterS r ℓ ↔ p.2 ∈ counterS ℓ := Iff.rfl

/-- Union of the right terminal sets `counterT ℓ` across all `r` copies. -/
def sigmaCounterT (r ℓ : ℕ) : Set (SigmaCounterVertex r ℓ) :=
  {p | p.2 ∈ counterT ℓ}

lemma sigmaCounterT_def (r ℓ : ℕ) :
    sigmaCounterT r ℓ = {p : SigmaCounterVertex r ℓ | p.2 ∈ counterT ℓ} := rfl

@[simp, grind =] lemma mem_sigmaCounterT_iff {r ℓ : ℕ} {p : SigmaCounterVertex r ℓ} :
    p ∈ sigmaCounterT r ℓ ↔ p.2 ∈ counterT ℓ := Iff.rfl

/-- Every vertex of `sigmaCounterGraph r ℓ` has extended degree at most `3`. -/
theorem sigmaCounterGraph_maxDegree_le_three (r ℓ : ℕ) (p : SigmaCounterVertex r ℓ) :
    ((sigmaCounterGraph r ℓ).neighborSet p).encard ≤ 3 := by
  rw [sigmaCounterGraph_def, constSigma_neighborSet_encard]
  exact counterGraph_maxDegree_le_three ℓ p.2

/-- For `3 ≤ d` and `1 ≤ ℓ`, `sigmaCounterGraph r ℓ` contains no `2 * r + 1` paths between
`sigmaCounterS r ℓ` and `sigmaCounterT r ℓ` pairwise at distance at least `d`. -/
theorem sigmaCounterGraph_not_hasDistSeparatedPaths {r d ℓ : ℕ} (hd : 3 ≤ d) (hℓ : 1 ≤ ℓ) :
    ¬ (sigmaCounterGraph r ℓ).HasDistSeparatedPaths
        (sigmaCounterS r ℓ) (sigmaCounterT r ℓ) (2 * r + 1) d := by
  intro hpaths
  have h3 : (sigmaCounterGraph r ℓ).HasDistSeparatedPaths
      (sigmaCounterS r ℓ) (sigmaCounterT r ℓ) (2 * r + 1) 3 := hpaths.anti_dist hd
  rw [sigmaCounterGraph_def] at h3
  obtain ⟨a, b, P, ha, hb, _, hpair⟩ := h3
  classical
  have hfib_le : ∀ i : Fin r,
      (Finset.univ.filter fun k : Fin (2 * r + 1) ↦ (a k).1 = i).card ≤ 2 := fun i ↦ by
    by_contra hgt
    push Not at hgt
    let F := Finset.univ.filter fun k : Fin (2 * r + 1) ↦ (a k).1 = i
    have hcard3 : 3 ≤ F.card := hgt
    let e3 : Fin 3 ↪ Fin (2 * r + 1) :=
      (Fin.castLEEmb hcard3).trans (F.orderEmbOfFin rfl).toEmbedding
    have hproj : ∀ m : Fin 3, (a (e3 m)).1 = i ∧ (b (e3 m)).1 = i ∧
        ∃ q : (counterGraph ℓ).Walk (a (e3 m)).2 (b (e3 m)).2,
          ∀ u ∈ q.support, (⟨i, u⟩ : SigmaCounterVertex r ℓ) ∈ (P (e3 m)).support := fun m ↦ by
      have hmem : e3 m ∈ F := Finset.orderEmbOfFin_mem F rfl ⟨m.1, lt_of_lt_of_le m.2 hcard3⟩
      have hfst : (a (e3 m)).1 = i := (Finset.mem_filter.mp hmem).2
      obtain ⟨hab, q, _, hqp⟩ := constSigmaWalk_proj (P (e3 m))
      exact ⟨hfst, hab.symm.trans hfst, q, fun u hu ↦ by simpa [hfst] using hqp u hu⟩
    choose _ _ q hq_sup using hproj
    refine counterGraph_not_hasDistSeparatedPaths_three hℓ
      (hasDistSeparatedPaths_iff_exists_walks.mpr ⟨fun m ↦ (a (e3 m)).2, fun m ↦ (b (e3 m)).2, q,
        fun m ↦ mem_sigmaCounterS_iff.mp (ha (e3 m)),
        fun m ↦ mem_sigmaCounterT_iff.mp (hb (e3 m)), fun m₁ m₂ hm ↦ ?_⟩)
    dsimp only
    rw [le_edistSets_iff]
    intro x hx y hy
    have h3_pair := le_edistSets_iff.mp (hpair (e3.injective.ne hm))
      ⟨i, x⟩ (hq_sup m₁ x hx) ⟨i, y⟩ (hq_sup m₂ y hy)
    rwa [edist_constSigma_mk_mk] at h3_pair
  have hsum : (Finset.univ : Finset (Fin (2 * r + 1))).card =
      ∑ i : Fin r, (Finset.univ.filter fun k : Fin (2 * r + 1) ↦ (a k).1 = i).card :=
    Finset.card_eq_sum_card_fiberwise fun k _ ↦ Finset.mem_univ (a k).1
  have hle2r : ∑ i : Fin r,
      (Finset.univ.filter fun k : Fin (2 * r + 1) ↦ (a k).1 = i).card ≤ ∑ _ : Fin r, 2 :=
    Finset.sum_le_sum fun i _ ↦ hfib_le i
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle2r
  omega

/-- Every `ℓ`-coarse separator `X` between `sigmaCounterS r ℓ` and `sigmaCounterT r ℓ` in
`sigmaCounterGraph r ℓ` (`1 ≤ ℓ`) has extended cardinality at least `3 * r`. -/
theorem three_mul_le_of_isCoarseSeparator_sigmaCounterGraph {r ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {X : Set (SigmaCounterVertex r ℓ)}
    (hX : (sigmaCounterGraph r ℓ).IsCoarseSeparator (sigmaCounterS r ℓ) (sigmaCounterT r ℓ) ℓ X) :
    ((3 * r : ℕ) : ℕ∞) ≤ X.encard := by
  by_cases htop : X.encard = ⊤
  · rw [htop]; exact le_top
  · classical
    have hXfin : X.Finite := Set.encard_ne_top_iff.mp htop
    let Xf : Finset (SigmaCounterVertex r ℓ) := hXfin.toFinset
    have hXf_coe : (Xf.card : ℕ∞) = X.encard := by
      rw [← Set.encard_coe_eq_coe_finsetCard, hXfin.coe_toFinset]
    rw [← hXf_coe, Nat.cast_le]
    have hfib_ge : ∀ i : Fin r, 3 ≤ (Xf.filter fun p ↦ p.1 = i).card := fun i ↦ by
      let Xi : Finset (CounterVertex ℓ) := (Xf.filter fun p ↦ p.1 = i).image Sigma.snd
      have hge3 : 3 ≤ Xi.card := by
        by_contra hlt
        push Not at hlt
        refine counterGraph_not_hasCoarseSeparatorCardLe hℓ
          (hasCoarseSeparatorCardLe_iff_exists_finset.mpr ⟨Xi, by omega, fun u hu v hv p hp ↦ ?_⟩)
        rw [sigmaCounterGraph_def] at hX
        let p' := p.map (constSigmaMkEmb (counterGraph ℓ) i).toHom
        obtain ⟨x, hxX, w, hw, hdist⟩ :=
          hX ⟨i, u⟩ hu ⟨i, v⟩ hv p' (hp.map (constSigmaMkEmb (counterGraph ℓ) i).injective)
        change w ∈ p'.support at hw
        rw [Walk.support_map, List.mem_map] at hw
        obtain ⟨w₀, hw₀, rfl⟩ := hw
        have hxfst : x.1 = i := by
          by_contra hne
          rw [edist_constSigma_of_fst_ne (counterGraph ℓ) hne] at hdist
          exact not_le_of_gt (WithTop.coe_lt_top ℓ) hdist
        refine ⟨x.2, Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr
          ⟨hXfin.mem_toFinset.mpr hxX, hxfst⟩, rfl⟩, w₀, hw₀, ?_⟩
        have hmk : (⟨i, x.2⟩ : SigmaCounterVertex r ℓ) = x := Sigma.ext hxfst.symm (by simp)
        rw [← edist_constSigma_mk_mk (counterGraph ℓ) i x.2 w₀, hmk]
        exact hdist
      exact hge3.trans Finset.card_image_le
    have hsum : Xf.card = ∑ i : Fin r, (Xf.filter fun p ↦ p.1 = i).card :=
      Finset.card_eq_sum_card_fiberwise fun p _ ↦ Finset.mem_univ p.1
    calc 3 * r = ∑ _ : Fin r, 3 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
      _ ≤ ∑ i : Fin r, (Xf.filter fun p ↦ p.1 = i).card :=
          Finset.sum_le_sum fun i _ ↦ hfib_ge i
      _ = Xf.card := hsum.symm

/-- For `1 ≤ r` and `1 ≤ ℓ`, no set of at most `3 * r - 1` balls of radius `ℓ` separates
`sigmaCounterS r ℓ` from `sigmaCounterT r ℓ` in `sigmaCounterGraph r ℓ`. -/
theorem sigmaCounterGraph_not_hasCoarseSeparatorCardLe {r ℓ : ℕ} (hr : 1 ≤ r) (hℓ : 1 ≤ ℓ) :
    ¬ (sigmaCounterGraph r ℓ).HasCoarseSeparatorCardLe
        (sigmaCounterS r ℓ) (sigmaCounterT r ℓ) (3 * r - 1) ℓ := by
  rintro ⟨X, hXcard, hXsep⟩
  have hle : ((3 * r : ℕ) : ℕ∞) ≤ ((3 * r - 1 : ℕ) : ℕ∞) :=
    (three_mul_le_of_isCoarseSeparator_sigmaCounterGraph hℓ hXsep).trans hXcard
  have hnat := Nat.cast_le.mp hle
  omega

/-- **Linear-ball lower bound**: for `d ≥ 3`, any `(ℓ, n)` witnessing
`HasCoarseMengerProp S T (2 * r + 1) d n ℓ` across all simple graphs must satisfy `3 * r ≤ n`. -/
theorem three_mul_le_of_linearBallCoarseMenger {r d ℓ n : ℕ} (hd : 3 ≤ d)
    (h : ∀ (V : Type) (G : SimpleGraph V) (S T : Set V),
      G.HasCoarseMengerProp S T (2 * r + 1) d n ℓ) :
    3 * r ≤ n := by
  let ℓ' := max ℓ 1
  have hℓ' : 1 ≤ ℓ' := le_max_right ℓ 1
  rcases h (SigmaCounterVertex r ℓ') (sigmaCounterGraph r ℓ')
      (sigmaCounterS r ℓ') (sigmaCounterT r ℓ') with hp | ⟨X, hXcard, hXsep⟩
  · exact False.elim (sigmaCounterGraph_not_hasDistSeparatedPaths hd hℓ' hp)
  · have hge := three_mul_le_of_isCoarseSeparator_sigmaCounterGraph hℓ'
      (hXsep.mono_radius (le_max_left ℓ 1))
    exact Nat.cast_le.mp (hge.trans hXcard)

/-- In `sigmaCounterGraph r ℓ`, `sigmaCounterS r ℓ` itself has extended cardinality at most `3 * r`
and forms a `0`-coarse (hence `ℓ`-coarse) separator between `sigmaCounterS r ℓ` and
`sigmaCounterT r ℓ`. -/
theorem sigmaCounterGraph_hasCoarseSeparatorCardLe_three_mul (r ℓ : ℕ) :
    (sigmaCounterGraph r ℓ).HasCoarseSeparatorCardLe
      (sigmaCounterS r ℓ) (sigmaCounterT r ℓ) (3 * r) ℓ := by
  refine ⟨sigmaCounterS r ℓ, ?_, (isCoarseSeparator_zero_iff.mpr fun u hu _ _ p _ ↦
    ⟨u, p.start_mem_support, hu⟩).mono_radius (Nat.zero_le ℓ)⟩
  let e : ↥((Set.univ : Set (Fin r)) ×ˢ counterS ℓ) ≃ ↥(sigmaCounterS r ℓ) :=
    { toFun := fun p ↦ ⟨⟨p.1.1, p.1.2⟩, p.2.2⟩
      invFun := fun q ↦ ⟨⟨q.1.1, q.1.2⟩, Set.mem_univ _, q.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  calc (sigmaCounterS r ℓ).encard
      = ((Set.univ : Set (Fin r)) ×ˢ counterS ℓ).encard := (Set.encard_congr e).symm
    _ = (Set.univ : Set (Fin r)).encard * (counterS ℓ).encard := Set.encard_prod
    _ = (r : ℕ∞) * (counterS ℓ).encard := by
        rw [Set.encard_univ, ENat.card_eq_coe_natCard, Nat.card_fin]
    _ ≤ (r : ℕ∞) * 3 := mul_le_mul' (le_rfl : (r : ℕ∞) ≤ r) (counterS_encard_le_three ℓ)
    _ = ((3 * r : ℕ) : ℕ∞) := by rw [mul_comm]; norm_cast

/-- **Sharpness counterexample to the `⌊3 * k / 2⌋` bound on `r` copies**: for `k = 2 * r + 1`,
`3 * r < (3 * (2 * r + 1)) / 2`, yet `r` disjoint copies of `counterGraph ℓ` admit the `3 * r`-ball
separator `sigmaCounterS r ℓ`. -/
theorem exists_counterexample_linearBall_floor_bound (r ℓ : ℕ) :
    3 * r < (3 * (2 * r + 1)) / 2 ∧
      (sigmaCounterGraph r ℓ).HasCoarseSeparatorCardLe
        (sigmaCounterS r ℓ) (sigmaCounterT r ℓ) (3 * r) ℓ :=
  ⟨by omega, sigmaCounterGraph_hasCoarseSeparatorCardLe_three_mul r ℓ⟩

/-- **Global counterexample to `n ≥ ⌊3 * k / 2⌋` for small `k`**: for every `d ≥ 1`, the two-path
coarse Menger theorem achieves `HasCoarseMengerProp S T 2 d n ℓ` with `n = 1 < (3 * 2) / 2`, and
the single-path case achieves `n = 0 < (3 * 1) / 2`. -/
theorem not_three_mul_div_two_le_linearBallCoarseMenger {d : ℕ} (hd : 1 ≤ d) :
    (∃ ℓ n : ℕ, n < (3 * 2) / 2 ∧
      ∀ (V : Type) (G : SimpleGraph V) (S T : Set V), G.HasCoarseMengerProp S T 2 d n ℓ) ∧
    (∃ ℓ n : ℕ, n < (3 * 1) / 2 ∧
      ∀ (V : Type) (G : SimpleGraph V) (S T : Set V), G.HasCoarseMengerProp S T 1 d n ℓ) :=
  ⟨⟨d * 161, 1, by decide, fun _ G S T ↦
      ((G.graphPower d).hasCoarseMengerProp_two_three S T).of_graphPower hd⟩,
   ⟨1, 0, by decide, fun _ G S T ↦ G.hasCoarseMengerProp_one_count S T d 1⟩⟩

/-- Positive `2 * r`-paths sharpness witness on `sigmaCounterGraph r 1`: for `1 ≤ r`,
`sigmaCounterGraph r 1` admits `2 * r` paths between `sigmaCounterS r 1` and `sigmaCounterT r 1`
pairwise at distance at least `3` (sharp against `2 * r + 1` paths failing). -/
theorem sigmaCounterGraph_witness_two_mul_paths {r : ℕ} (hr : 1 ≤ r) :
    Nontrivial (SigmaCounterVertex r 1) ∧
      (sigmaCounterGraph r 1).HasDistSeparatedPaths
        (sigmaCounterS r 1) (sigmaCounterT r 1) (2 * r) 3 := by
  obtain ⟨hnt, a₂, b₂, P₂, ha₂, hb₂, hP₂, hpair₂⟩ := counterGraph_witness_two_paths
  obtain ⟨x, y, hxy⟩ := hnt
  let i₀ : Fin r := ⟨0, hr⟩
  refine ⟨⟨⟨⟨i₀, x⟩, ⟨i₀, y⟩, fun h ↦ hxy (by cases h; rfl)⟩⟩, ?_⟩
  let copyIdx : Fin (2 * r) → Fin r := fun k ↦ ⟨k.1 / 2, by omega⟩
  let localIdx : Fin (2 * r) → Fin 2 := fun k ↦ ⟨k.1 % 2, by omega⟩
  let emb : Fin r → counterGraph 1 ↪g sigmaCounterGraph r 1 := fun i ↦
    constSigmaMkEmb (counterGraph 1) i
  let a : Fin (2 * r) → SigmaCounterVertex r 1 :=
    fun k ↦ (emb (copyIdx k)).toHom (a₂ (localIdx k))
  let b : Fin (2 * r) → SigmaCounterVertex r 1 :=
    fun k ↦ (emb (copyIdx k)).toHom (b₂ (localIdx k))
  let Q : ∀ k : Fin (2 * r), (sigmaCounterGraph r 1).Walk (a k) (b k) := fun k ↦
    (P₂ (localIdx k)).map (emb (copyIdx k)).toHom
  refine ⟨a, b, Q,
    fun k ↦ by dsimp only [a, emb, constSigmaMkEmb]; exact mem_sigmaCounterS_iff.mpr (ha₂ _),
    fun k ↦ by dsimp only [b, emb, constSigmaMkEmb]; exact mem_sigmaCounterT_iff.mpr (hb₂ _),
    fun k ↦ (hP₂ _).map (emb (copyIdx k)).injective, fun k₁ k₂ hk ↦ ?_⟩
  dsimp only; rw [le_edistSets_iff]; intro u hu v hv
  change u ∈ (Q k₁).support at hu
  change v ∈ (Q k₂).support at hv
  dsimp only [Q, a, b] at hu hv
  rw [Walk.support_map, List.mem_map] at hu hv
  obtain ⟨u₀, hu₀, rfl⟩ := hu
  obtain ⟨v₀, hv₀, rfl⟩ := hv
  have hemb_apply : ∀ (i : Fin r) (w : CounterVertex 1), (emb i).toHom w = ⟨i, w⟩ :=
    fun _ _ ↦ rfl
  rw [hemb_apply, hemb_apply]
  by_cases hcopy : copyIdx k₁ = copyIdx k₂
  · have hloc : localIdx k₁ ≠ localIdx k₂ := fun heq ↦ hk (Fin.ext (by
      have hc := Fin.mk.inj hcopy
      have hl := Fin.mk.inj heq
      omega))
    have h3 := le_edistSets_iff.mp (hpair₂ hloc) u₀ hu₀ v₀ hv₀
    rwa [hcopy, sigmaCounterGraph_def, edist_constSigma_mk_mk]
  · rw [sigmaCounterGraph_def, edist_constSigma_of_fst_ne (counterGraph 1) hcopy]
    exact le_top

end SigmaCounterexample

end Papers.arxiv_2401_06685
