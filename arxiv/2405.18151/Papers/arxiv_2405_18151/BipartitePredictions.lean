module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Frei, Matthias Gehnen, Dennis Komm,
   Rastislav Královič, Richard Královič, Peter Rossmanith, Moritz Stocker, "Tree Coloring:
   Random Order and Predictions", arXiv:2405.18151, https://arxiv.org/abs/2405.18151. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18151.AnalyticBounds
public import Papers.arxiv_2405_18151.Defs
public import Papers.arxiv_2405_18151.Locality
public import Papers.arxiv_2405_18151.TreePredictionsLower

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Bipartite Graph Coloring with Predictions and `CBip`

Formalization of Section 3.2 (`thm:biperror`, `thm:bipcolors`, and the `CBip` proposition) of
*Tree Coloring: Random Order and Predictions* (`arXiv:2405.18151`).

## Main results

- `adviceCBip_zero_errors_optimal`: with error-free predictions, `AdviceCBip` uses only colors
  from the optimal 2-coloring (and matches `G.chromaticNumber` whenever `pStar` is optimal).
- `theorem_adviceCBip_error_bound`: Theorem `thm:biperror` (`main.tex:511-513`) — with `0` errors
  `AdviceCBip` colors bipartite graphs optimally, and with at most `k ≥ 1` errors it uses at most
  `2 * log₂ k + 4` colors.
- `theorem_adviceCBip_vertex_bound`: Theorem `thm:bipcolors` (`main.tex:555-560`) — on every
  bipartite graph with `n ≥ 1500` vertices, `AdviceCBip` uses at most `2 * log₂ n - 1.64` colors.
- `proposition_cbip_and_lower_bound`: Proposition (`main.tex:603-608`) — `CBip` uses at most
  `2 * log₂ n - 1.999` colors on bipartite graphs with `n ≥ 5770` vertices (and `2 * log₂ n - 2 + ε`
  asymptotically), and no consistent online prediction algorithm beats `CBip` on all bipartite
  graphs.
-/

public section

namespace Papers.arxiv_2405_18151

open Finset

/-! ### Bipartite Walk Parity and Opposite Shore Characterization -/

/-- In a 2-colored graph, endpoints of an even-length walk have the same color and endpoints of
an odd-length walk have different colors. -/
theorem walk_coloring_parity {V : Type*} {G : SimpleGraph V} (pStar : G.Coloring (Fin 2))
    {a b : V} (w : G.Walk a b) :
    (Even w.length → pStar a = pStar b) ∧ (Odd w.length → pStar a ≠ pStar b) := by
  induction w with
  | nil =>
    exact ⟨fun _ => rfl, fun h => by simp at h⟩
  | @cons x y z hadj rest ih =>
    have hxy : pStar x ≠ pStar y := pStar.valid hadj
    constructor
    · intro heven
      have hodd : Odd rest.length := by
        rw [SimpleGraph.Walk.length_cons] at heven
        simpa [Nat.even_add_one] using heven
      have hyz : pStar y ≠ pStar z := ih.2 hodd
      generalize pStar x = a at hxy ⊢
      generalize pStar y = b at hxy hyz
      generalize pStar z = c at hyz ⊢
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
    · intro hodd
      have heven : Even rest.length := by
        rw [SimpleGraph.Walk.length_cons] at hodd
        simpa [Nat.odd_add_one] using hodd
      have hyz : pStar y = pStar z := ih.1 heven
      rw [← hyz]
      exact hxy

/-- Lift a walk in `revealedGraph G σ m` to a walk of equal length in `G`. -/
private def walkRevealedToGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    {σ : Fin (Fintype.card V) ≃ V} {m : Fin (Fintype.card V)}
    {a b : { v : V // σ.symm v ≤ m }} (w : (revealedGraph G σ m).Walk a b) :
    G.Walk a.val b.val :=
  w.map { toFun := Subtype.val, map_rel' := fun h => revealedGraph_adj.mp h }

/-- Monotonicity of reachability in `revealedGraph G σ m` as `m` increases. -/
private theorem revealedGraph_reachable_mono {V : Type*} [Fintype V] {G : SimpleGraph V}
    {σ : Fin (Fintype.card V) ≃ V} {m₁ m₂ : Fin (Fintype.card V)} (hm : m₁ ≤ m₂)
    {a b : { v : V // σ.symm v ≤ m₁ }} (h : (revealedGraph G σ m₁).Reachable a b) :
    (revealedGraph G σ m₂).Reachable ⟨a.val, a.property.trans hm⟩ ⟨b.val, b.property.trans hm⟩ := by
  let f : revealedGraph G σ m₁ →g revealedGraph G σ m₂ :=
    { toFun := fun x => ⟨x.val, x.property.trans hm⟩
      map_rel' := fun hadj =>
        (revealedGraph_adj (i := m₂)).mpr ((revealedGraph_adj (i := m₁)).mp hadj) }
  exact h.map f

/-- Characterization of `oppositeShore` via any 2-coloring `pStar`: a vertex `u` lies in the
opposite shore of `v` at step `σ.symm v` iff `u` arrives earlier, is in the same revealed
connected component, and receives the opposite `pStar` bit. -/
theorem mem_oppositeShore_iff_of_coloring {V : Type*} [Fintype V] {G : SimpleGraph V}
    (pStar : G.Coloring (Fin 2)) (σ : Fin (Fintype.card V) ≃ V) (u v : V) :
    u ∈ oppositeShore G σ (σ.symm v) ↔
      ∃ hu : σ.symm u < σ.symm v,
        (revealedGraph G σ (σ.symm v)).Reachable ⟨u, le_of_lt hu⟩ ⟨v, le_rfl⟩ ∧
          pStar u ≠ pStar v := by
  rw [mem_oppositeShore]
  constructor
  · rintro ⟨hlt, hle, w, hodd⟩
    have htarget : (⟨σ (σ.symm v), by simp⟩ : { x : V // σ.symm x ≤ σ.symm v }) =
        ⟨v, le_rfl⟩ := by
      ext; simp
    let w' := w.copy rfl htarget
    have hodd' : Odd (walkRevealedToGraph w').length := by
      simpa [walkRevealedToGraph, w', SimpleGraph.Walk.length_map, SimpleGraph.Walk.length_copy]
        using hodd
    exact ⟨hlt, ⟨w'⟩, (walk_coloring_parity pStar (walkRevealedToGraph w')).2 hodd'⟩
  · rintro ⟨hlt, ⟨w⟩, hne⟩
    have htarget : (⟨v, le_rfl⟩ : { x : V // σ.symm x ≤ σ.symm v }) =
        ⟨σ (σ.symm v), by simp⟩ := by
      ext; simp
    have hodd : Odd w.length := by
      rcases Nat.even_or_odd w.length with heven | hodd
      · exfalso
        have heq := (walk_coloring_parity pStar (walkRevealedToGraph w)).1
          (by simpa [walkRevealedToGraph] using heven)
        exact hne heq
      · exact hodd
    exact ⟨hlt, le_of_lt hlt, w.copy rfl htarget, by simpa using hodd⟩

/-- If `u` is reachable from `v` (`u ≠ v`) in `revealedGraph G σ (σ.symm v)`, then `v` has at
least one earlier neighbor. -/
private theorem earlierNeighbors_nonempty_of_reachable_ne {V : Type*} [Fintype V]
    {G : SimpleGraph V} {σ : Fin (Fintype.card V) ≃ V} {u v : V}
    (hu : σ.symm u ≤ σ.symm v) (hne : u ≠ v)
    (hreach : (revealedGraph G σ (σ.symm v)).Reachable ⟨u, hu⟩ ⟨v, le_rfl⟩) :
    earlierNeighbors G σ (σ.symm v) ≠ ∅ := by
  rcases hreach.symm with ⟨w⟩
  cases w with
  | nil => exact (hne rfl).elim
  | @cons _ z _ hadj _ =>
    have hzv : z.val ≠ v := by
      intro heq
      exact hadj.ne (Subtype.ext heq.symm)
    have hz_lt : σ.symm z.val < σ.symm v :=
      lt_of_le_of_ne z.property (fun heq => hzv (σ.symm.injective heq))
    have hz_mem : z.val ∈ earlierNeighbors G σ (σ.symm v) :=
      mem_earlierNeighbors.mpr ⟨hz_lt, by simpa using (revealedGraph_adj.mp hadj).symm⟩
    exact Finset.ne_empty_of_mem hz_mem

/-! ### Consistency of `AdviceCBip` with Zero Errors -/

/-- With error-free predictions, `AdviceCBip` assigns every vertex `v` the color
`adviceColor (pStar v)`. -/
theorem adviceCBipColor_eq_adviceColor_of_zero_errors {V : Type*} [Fintype V] {G : SimpleGraph V}
    (pStar : G.Coloring (Fin 2)) (σ : Fin (Fintype.card V) ≃ V) {p : V → Fin 2}
    (hzero : errorCount p pStar = 0) (v : V) :
    adviceCBipColor G σ p v = adviceColor (pStar v) := by
  have hp_eq : ∀ u : V, p u = pStar u := by
    intro u
    by_contra hne
    have hmem : u ∈ Finset.univ.filter (fun x : V => p x ≠ pStar x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne⟩
    have hpos : 0 < errorCount p pStar := by
      rw [errorCount_eq]
      exact Finset.card_pos.mpr ⟨u, hmem⟩
    omega
  suffices h : ∀ (k : ℕ) (i : Fin (Fintype.card V)), i.val = k →
      adviceCBipColor G σ p (σ i) = adviceColor (pStar (σ i)) by
    simpa [σ.apply_symm_apply] using h (σ.symm v).val (σ.symm v) rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i hik
    rw [adviceCBipColor_eq]
    split_ifs with hempty
    · rw [hp_eq]
    · obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hu₀_opp : u₀ ∈ oppositeShore G σ i :=
        earlierNeighbors_subset_oppositeShore G σ i hu₀
      have hu₀_ne : pStar u₀ ≠ pStar (σ i) := by
        have h1 : u₀ ∈ oppositeShore G σ (σ.symm (σ i)) := by simpa using hu₀_opp
        exact ((mem_oppositeShore_iff_of_coloring pStar σ u₀ (σ i)).mp h1).2.2
      have himg : (oppositeShore G σ i).image (adviceCBipColor G σ p) =
          {adviceColor (pStar u₀)} := by
        ext c
        simp only [Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨u, hu, rfl⟩
          have hu' : u ∈ oppositeShore G σ (σ.symm (σ i)) := by simpa using hu
          obtain ⟨hlt, _, hu_ne⟩ := (mem_oppositeShore_iff_of_coloring pStar σ u (σ i)).mp hu'
          rw [σ.symm_apply_apply] at hlt
          have hlt' : (σ.symm u).val < k := by rw [← hik]; exact hlt
          have hcol := ih (σ.symm u).val hlt' (σ.symm u) rfl
          rw [σ.apply_symm_apply] at hcol
          rw [hcol]
          have hsame : pStar u = pStar u₀ := by
            generalize pStar u = a at hu_ne ⊢
            generalize pStar u₀ = b at hu₀_ne ⊢
            generalize pStar (σ i) = d at hu_ne hu₀_ne
            fin_cases a <;> fin_cases b <;> fin_cases d <;> simp_all
          rw [hsame]
        · rintro rfl
          have hu₀' : u₀ ∈ oppositeShore G σ (σ.symm (σ i)) := by simpa using hu₀_opp
          have hlt : (σ.symm u₀).val < k := by
            have h1 := ((mem_oppositeShore_iff_of_coloring pStar σ u₀ (σ i)).mp hu₀').1
            rw [σ.symm_apply_apply] at h1
            rw [← hik]
            exact h1
          have hcol := ih (σ.symm u₀).val hlt (σ.symm u₀) rfl
          rw [σ.apply_symm_apply] at hcol
          exact ⟨u₀, hu₀_opp, hcol⟩
      rw [himg, mexPos_singleton_adviceColor hu₀_ne]

/-- With error-free predictions `pStar`, `AdviceCBip` uses `(Finset.univ.image pStar).card ≤ 2`
colors (exact match with the number of colors used by `pStar`). -/
theorem adviceCBip_zero_errors_numColors {V : Type*} [Fintype V] {G : SimpleGraph V}
    (pStar : G.Coloring (Fin 2)) (σ : Fin (Fintype.card V) ≃ V) {p : V → Fin 2}
    (hzero : errorCount p pStar = 0) :
    numColors (adviceCBipColor G σ p) = (Finset.univ.image pStar).card ∧
      numColors (adviceCBipColor G σ p) ≤ 2 := by
  classical
  have hfn : adviceCBipColor G σ p = fun v => adviceColor (pStar v) :=
    funext (adviceCBipColor_eq_adviceColor_of_zero_errors pStar σ hzero)
  have heq : numColors (adviceCBipColor G σ p) = (Finset.univ.image pStar).card := by
    rw [numColors_eq, hfn]
    change (Finset.univ.image (adviceColor ∘ pStar)).card = (Finset.univ.image pStar).card
    rw [← Finset.image_image]
    exact Finset.card_image_of_injective _ adviceColor_injective
  have hle2 : (Finset.univ.image pStar).card ≤ 2 := by
    calc (Finset.univ.image pStar).card
        ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 2 := by simp
  exact ⟨heq, heq ▸ hle2⟩

/-- With error-free predictions matching an optimal 2-coloring (automatic whenever `G` has at least
one edge, or `Fintype.card V ≤ 1`), `AdviceCBip` achieves the exact chromatic number of `G`. -/
theorem adviceCBip_zero_errors_optimal {V : Type*} [Fintype V] {G : SimpleGraph V}
    (pStar : G.Coloring (Fin 2)) (σ : Fin (Fintype.card V) ≃ V) {p : V → Fin 2}
    (hzero : errorCount p pStar = 0)
    (hopt : ((Finset.univ.image pStar).card : ℕ∞) = G.chromaticNumber) :
    (numColors (adviceCBipColor G σ p) : ℕ∞) = G.chromaticNumber := by
  rw [(adviceCBip_zero_errors_numColors pStar σ hzero).1, hopt]

/-- On any bipartite graph with at least one edge, `AdviceCBip` with zero errors achieves the exact
chromatic number `G.chromaticNumber = 2`. -/
theorem adviceCBip_zero_errors_optimal_of_exists_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    (pStar : G.Coloring (Fin 2)) (σ : Fin (Fintype.card V) ≃ V) {p : V → Fin 2}
    (hzero : errorCount p pStar = 0) (hedge : ∃ u v : V, G.Adj u v) :
    (numColors (adviceCBipColor G σ p) : ℕ∞) = G.chromaticNumber := by
  have hchi_le : G.chromaticNumber ≤ (numColors (adviceCBipColor G σ p) : ℕ∞) :=
    chromaticNumber_le_numColors_of_proper (fun _ _ hadj => adviceCBipColor_isProper G σ p hadj)
  have hnum_le : (numColors (adviceCBipColor G σ p) : ℕ∞) ≤ 2 := by
    exact_mod_cast (adviceCBip_zero_errors_numColors pStar σ hzero).2
  rcases hedge with ⟨u, v, hadj⟩
  have h2_le_chi : (2 : ℕ∞) ≤ G.chromaticNumber := by
    have hne_bot : G ≠ ⊥ := fun hbot => by rw [hbot] at hadj; exact hadj
    have hchi : G.chromaticNumber = 2 :=
      SimpleGraph.chromaticNumber_eq_two_iff.mpr ⟨⟨pStar⟩, hne_bot⟩
    rw [hchi]
  exact le_antisymm (hnum_le.trans h2_le_chi) hchi_le

/-! ### Shared Disjoint Component Splitting Lemma -/

/-- Two vertices on opposite bipartition shores receiving the same color under `AdviceCBip` cannot
lie in the same connected component at the arrival time of the later one. -/
private theorem not_reachable_same_adviceCBipColor {V : Type*} [Fintype V] {G : SimpleGraph V}
    (pStar : G.Coloring (Fin 2)) (σ : Fin (Fintype.card V) ≃ V) (p : V → Fin 2) {u w : V}
    (hpne : pStar u ≠ pStar w) (hceq : adviceCBipColor G σ p u = adviceCBipColor G σ p w) :
    ¬ (revealedGraph G σ (max (σ.symm u) (σ.symm w))).Reachable
        ⟨u, le_max_left _ _⟩ ⟨w, le_max_right _ _⟩ := by
  intro hreach
  have huw : u ≠ w := fun h => hpne (by rw [h])
  have hne_idx : σ.symm u ≠ σ.symm w := fun h => huw (σ.symm.injective h)
  rcases lt_or_gt_of_ne hne_idx with hlt | hgt
  · have hmax : max (σ.symm u) (σ.symm w) = σ.symm w := max_eq_right (le_of_lt hlt)
    have hreach' : (revealedGraph G σ (σ.symm w)).Reachable ⟨u, le_of_lt hlt⟩ ⟨w, le_rfl⟩ :=
      revealedGraph_reachable_mono (le_of_eq hmax) hreach
    have hu_opp : u ∈ oppositeShore G σ (σ.symm w) :=
      (mem_oppositeShore_iff_of_coloring pStar σ u w).mpr ⟨hlt, hreach', hpne⟩
    have hne_empty : earlierNeighbors G σ (σ.symm w) ≠ ∅ :=
      earlierNeighbors_nonempty_of_reachable_ne (le_of_lt hlt) huw hreach'
    have hw_eq : adviceCBipColor G σ p w =
        mexPos ((oppositeShore G σ (σ.symm w)).image (adviceCBipColor G σ p)) := by
      have h := adviceCBipColor_eq G σ p (σ.symm w)
      rw [σ.apply_symm_apply] at h
      simpa [hne_empty] using h
    have hmem : adviceCBipColor G σ p w ∈
        (oppositeShore G σ (σ.symm w)).image (adviceCBipColor G σ p) :=
      Finset.mem_image.mpr ⟨u, hu_opp, hceq⟩
    rw [hw_eq] at hmem
    exact mexPos_not_mem _ hmem
  · have hmax : max (σ.symm u) (σ.symm w) = σ.symm u := max_eq_left (le_of_lt hgt)
    have hreach' : (revealedGraph G σ (σ.symm u)).Reachable ⟨w, le_of_lt hgt⟩ ⟨u, le_rfl⟩ :=
      revealedGraph_reachable_mono (le_of_eq hmax) hreach.symm
    have hw_opp : w ∈ oppositeShore G σ (σ.symm u) :=
      (mem_oppositeShore_iff_of_coloring pStar σ w u).mpr ⟨hgt, hreach', hpne.symm⟩
    have hne_empty : earlierNeighbors G σ (σ.symm u) ≠ ∅ :=
      earlierNeighbors_nonempty_of_reachable_ne (le_of_lt hgt) huw.symm hreach'
    have hu_eq : adviceCBipColor G σ p u =
        mexPos ((oppositeShore G σ (σ.symm u)).image (adviceCBipColor G σ p)) := by
      have h := adviceCBipColor_eq G σ p (σ.symm u)
      rw [σ.apply_symm_apply] at h
      simpa [hne_empty] using h
    have hmem : adviceCBipColor G σ p u ∈
        (oppositeShore G σ (σ.symm u)).image (adviceCBipColor G σ p) :=
      Finset.mem_image.mpr ⟨w, hw_opp, hceq.symm⟩
    rw [hu_eq] at hmem
    exact mexPos_not_mem _ hmem

/-- Two vertices on opposite bipartition shores receiving the same color under `CBip` cannot lie
in the same connected component at the arrival time of the later one. -/
private theorem not_reachable_same_cbipColor {V : Type*} [Fintype V] {G : SimpleGraph V}
    (pStar : G.Coloring (Fin 2)) (σ : Fin (Fintype.card V) ≃ V) {u w : V}
    (hpne : pStar u ≠ pStar w) (hceq : cbipColor G σ u = cbipColor G σ w) :
    ¬ (revealedGraph G σ (max (σ.symm u) (σ.symm w))).Reachable
        ⟨u, le_max_left _ _⟩ ⟨w, le_max_right _ _⟩ := by
  intro hreach
  have huw : u ≠ w := fun h => hpne (by rw [h])
  have hne_idx : σ.symm u ≠ σ.symm w := fun h => huw (σ.symm.injective h)
  rcases lt_or_gt_of_ne hne_idx with hlt | hgt
  · have hmax : max (σ.symm u) (σ.symm w) = σ.symm w := max_eq_right (le_of_lt hlt)
    have hreach' : (revealedGraph G σ (σ.symm w)).Reachable ⟨u, le_of_lt hlt⟩ ⟨w, le_rfl⟩ :=
      revealedGraph_reachable_mono (le_of_eq hmax) hreach
    have hu_opp : u ∈ oppositeShore G σ (σ.symm w) :=
      (mem_oppositeShore_iff_of_coloring pStar σ u w).mpr ⟨hlt, hreach', hpne⟩
    have hw_eq : cbipColor G σ w = mexPos ((oppositeShore G σ (σ.symm w)).image (cbipColor G σ)) :=
      by simpa [σ.apply_symm_apply] using cbipColor_eq G σ (σ.symm w)
    have hmem : cbipColor G σ w ∈ (oppositeShore G σ (σ.symm w)).image (cbipColor G σ) :=
      Finset.mem_image.mpr ⟨u, hu_opp, hceq⟩
    rw [hw_eq] at hmem
    exact mexPos_not_mem _ hmem
  · have hmax : max (σ.symm u) (σ.symm w) = σ.symm u := max_eq_left (le_of_lt hgt)
    have hreach' : (revealedGraph G σ (σ.symm u)).Reachable ⟨w, le_of_lt hgt⟩ ⟨u, le_rfl⟩ :=
      revealedGraph_reachable_mono (le_of_eq hmax) hreach.symm
    have hw_opp : w ∈ oppositeShore G σ (σ.symm u) :=
      (mem_oppositeShore_iff_of_coloring pStar σ w u).mpr ⟨hgt, hreach', hpne.symm⟩
    have hu_eq : cbipColor G σ u = mexPos ((oppositeShore G σ (σ.symm u)).image (cbipColor G σ)) :=
      by simpa [σ.apply_symm_apply] using cbipColor_eq G σ (σ.symm u)
    have hmem : cbipColor G σ u ∈ (oppositeShore G σ (σ.symm u)).image (cbipColor G σ) :=
      Finset.mem_image.mpr ⟨w, hw_opp, hceq.symm⟩
    rw [hu_eq] at hmem
    exact mexPos_not_mem _ hmem

/-- Core four-way disjoint component split shared by `thm:biperror`, `thm:bipcolors`, and the
`CBip` proposition: given `wbar1, wbar2 ∈ oppositeShore v` and `w2 ∈ oppositeShore wbar1` with
`w2` and `wbar2` disconnected at `max (σ.symm w2) (σ.symm wbar2)`, the components
`A = prefixComponent G σ (σ.symm wbar2) wbar2`, `B = prefixComponent G σ (σ.symm w2) w2`,
`{wbar1}`, and `{v}` are all pairwise disjoint, yielding both the cardinality bound
`A.card + B.card + 2 ≤ Fintype.card V` and the additive error-count bound. -/
private theorem split_bipartite_components {V : Type*} [Fintype V] {G : SimpleGraph V}
    (pStar : G.Coloring (Fin 2)) (σ : Fin (Fintype.card V) ≃ V) (p : V → Fin 2)
    {v wbar1 wbar2 w2 : V}
    (hwbar1 : wbar1 ∈ oppositeShore G σ (σ.symm v))
    (hwbar2 : wbar2 ∈ oppositeShore G σ (σ.symm v))
    (hw2 : w2 ∈ oppositeShore G σ (σ.symm wbar1))
    (hnot_reach : ¬ (revealedGraph G σ (max (σ.symm w2) (σ.symm wbar2))).Reachable
        ⟨w2, le_max_left _ _⟩ ⟨wbar2, le_max_right _ _⟩) :
    let A := prefixComponent G σ (σ.symm wbar2) wbar2
    let B := prefixComponent G σ (σ.symm w2) w2
    IsPrefixClosedComponent G σ (σ.symm wbar2) A ∧
    IsPrefixClosedComponent G σ (σ.symm w2) B ∧
    wbar2 ∈ A ∧ w2 ∈ B ∧
    Disjoint A B ∧
    A.card + B.card + 2 ≤ Fintype.card V ∧
    errorCount (fun x : { u : V // u ∈ A } => p x.val) (fun x => pStar x.val) +
      errorCount (fun x : { u : V // u ∈ B } => p x.val) (fun x => pStar x.val) ≤
        errorCount p pStar := by
  classical
  let A := prefixComponent G σ (σ.symm wbar2) wbar2
  let B := prefixComponent G σ (σ.symm w2) w2
  obtain ⟨hi'_lt, _, _⟩ := (mem_oppositeShore_iff_of_coloring pStar σ wbar1 v).mp hwbar1
  obtain ⟨hj2_lt, _, _⟩ := (mem_oppositeShore_iff_of_coloring pStar σ wbar2 v).mp hwbar2
  obtain ⟨hj1_lt, hreach_w2_wbar1, _⟩ := (mem_oppositeShore_iff_of_coloring pStar σ w2 wbar1).mp hw2
  have hA_closed : IsPrefixClosedComponent G σ (σ.symm wbar2) A :=
    isPrefixClosedComponent_prefixComponent G σ (σ.symm wbar2) wbar2
  have hB_closed : IsPrefixClosedComponent G σ (σ.symm w2) B :=
    isPrefixClosedComponent_prefixComponent G σ (σ.symm w2) w2
  have hwbar2_A : wbar2 ∈ A := self_mem_prefixComponent le_rfl
  have hw2_B : w2 ∈ B := self_mem_prefixComponent le_rfl
  have hdisj_AB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases mem_prefixComponent.mp hxA with ⟨hx_j2, _, hreach_x_wbar2⟩
    rcases mem_prefixComponent.mp hxB with ⟨hx_j1, _, hreach_x_w2⟩
    have h1 := revealedGraph_reachable_mono (le_max_left (σ.symm w2) (σ.symm wbar2))
      hreach_x_w2.symm
    have h2 := revealedGraph_reachable_mono (le_max_right (σ.symm w2) (σ.symm wbar2))
      hreach_x_wbar2
    exact hnot_reach (h1.trans h2)
  have hv_not_A : v ∉ A := by
    intro hvA
    have hle := (mem_prefixComponent.mp hvA).1
    exact (not_le_of_gt hj2_lt) hle
  have hv_not_B : v ∉ B := by
    intro hvB
    have hle := (mem_prefixComponent.mp hvB).1
    exact (not_le_of_gt (hj1_lt.trans hi'_lt)) hle
  have hwbar1_not_B : wbar1 ∉ B := by
    intro hB
    have hle := (mem_prefixComponent.mp hB).1
    exact (not_le_of_gt hj1_lt) hle
  have hwbar1_ne_v : wbar1 ≠ v := fun h => ne_of_lt hi'_lt (congrArg σ.symm h)
  have hwbar1_not_A : wbar1 ∉ A := by
    intro hA
    rcases mem_prefixComponent.mp hA with ⟨hi'_le_j2, _, hreach_wbar1_wbar2⟩
    have hmax : max (σ.symm w2) (σ.symm wbar2) = σ.symm wbar2 :=
      max_eq_right ((le_of_lt hj1_lt).trans hi'_le_j2)
    have h1 := revealedGraph_reachable_mono hi'_le_j2 hreach_w2_wbar1
    have h2 : (revealedGraph G σ (σ.symm wbar2)).Reachable
        ⟨w2, (le_of_lt hj1_lt).trans hi'_le_j2⟩ ⟨wbar2, le_rfl⟩ :=
      h1.trans hreach_wbar1_wbar2
    have h3 : (revealedGraph G σ (max (σ.symm w2) (σ.symm wbar2))).Reachable
        ⟨w2, le_max_left _ _⟩ ⟨wbar2, le_max_right _ _⟩ :=
      revealedGraph_reachable_mono (le_of_eq hmax.symm) h2
    exact hnot_reach h3
  have hcard : A.card + B.card + 2 ≤ Fintype.card V := by
    have hsub : insert v (insert wbar1 (A ∪ B)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.card_le_card hsub
    have hv_not : v ∉ insert wbar1 (A ∪ B) := by
      simp [hwbar1_ne_v.symm, hv_not_A, hv_not_B]
    have hwbar1_not : wbar1 ∉ A ∪ B := by
      simp [hwbar1_not_A, hwbar1_not_B]
    rw [Finset.card_insert_of_notMem hv_not, Finset.card_insert_of_notMem hwbar1_not,
      Finset.card_union_of_disjoint hdisj_AB, Finset.card_univ] at hle
    omega
  have herr :
      errorCount (fun x : { u : V // u ∈ A } => p x.val) (fun x => pStar x.val) +
        errorCount (fun x : { u : V // u ∈ B } => p x.val) (fun x => pStar x.val) ≤
          errorCount p pStar := by
    rw [errorCount_eq, errorCount_eq, errorCount_eq]
    have hcard_sub : ∀ (C : Finset V),
        (Finset.univ.filter (fun x : { u : V // u ∈ C } => p x.val ≠ pStar x.val)).card =
          (C.filter (fun u => p u ≠ pStar u)).card := by
      intro C
      refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_filter.mpr ⟨x.property, (Finset.mem_filter.mp hx).2⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huC, hne⟩
        exact ⟨⟨u, huC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩
    rw [hcard_sub A, hcard_sub B]
    have hdisj_f : Disjoint (A.filter (fun u => p u ≠ pStar u))
        (B.filter (fun u => p u ≠ pStar u)) :=
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_AB
    rw [← Finset.card_union_of_disjoint hdisj_f]
    refine Finset.card_le_card fun u hu => ?_
    rcases Finset.mem_union.mp hu with hA | hB
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hA).2⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hB).2⟩
  exact ⟨hA_closed, hB_closed, hwbar2_A, hw2_B, hdisj_AB, hcard, herr⟩

/-- Whenever `AdviceCBip` assigns color `≥ 3` to `v`, the vertex cannot have been isolated at
arrival, so its color equals `mexPos` over the opposite shore. -/
private theorem adviceCBipColor_eq_mexPos_of_ge_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    (σ : Fin (Fintype.card V) ≃ V) (p : V → Fin 2) {v : V} (hv : 3 ≤ adviceCBipColor G σ p v) :
    adviceCBipColor G σ p v =
      mexPos ((oppositeShore G σ (σ.symm v)).image (adviceCBipColor G σ p)) := by
  have h := adviceCBipColor_eq G σ p (σ.symm v)
  rw [σ.apply_symm_apply] at h
  dsimp only at h
  split_ifs at h with hempty
  · have := adviceColor_le_two (p v); omega
  · exact h

/-- Helper extracting `wbar1, wbar2, w2` for `AdviceCBip` when a vertex receives color `ℓ ≥ 5`. -/
private theorem adviceCBip_extract_split {V : Type*} [Fintype V] {G : SimpleGraph V}
    (pStar : G.Coloring (Fin 2)) (σ : Fin (Fintype.card V) ≃ V) (p : V → Fin 2)
    {v : V} {ℓ : ℕ} (hℓ : 5 ≤ ℓ) (hv : adviceCBipColor G σ p v = ℓ) :
    ∃ (wbar1 wbar2 w2 : V),
      wbar1 ∈ oppositeShore G σ (σ.symm v) ∧
      wbar2 ∈ oppositeShore G σ (σ.symm v) ∧
      w2 ∈ oppositeShore G σ (σ.symm wbar1) ∧
      adviceCBipColor G σ p wbar2 = ℓ - 2 ∧
      adviceCBipColor G σ p w2 = ℓ - 2 ∧
      ¬ (revealedGraph G σ (max (σ.symm w2) (σ.symm wbar2))).Reachable
          ⟨w2, le_max_left _ _⟩ ⟨wbar2, le_max_right _ _⟩ := by
  have hv_mex := adviceCBipColor_eq_mexPos_of_ge_three σ p (by omega : 3 ≤ adviceCBipColor G σ p v)
  have hmem1 : ℓ - 1 ∈ (oppositeShore G σ (σ.symm v)).image (adviceCBipColor G σ p) :=
    mem_of_lt_mexPos (by omega) (by rw [← hv_mex, hv]; omega)
  have hmem2 : ℓ - 2 ∈ (oppositeShore G σ (σ.symm v)).image (adviceCBipColor G σ p) :=
    mem_of_lt_mexPos (by omega) (by rw [← hv_mex, hv]; omega)
  rcases Finset.mem_image.mp hmem1 with ⟨wbar1, hwbar1, hwbar1_col⟩
  rcases Finset.mem_image.mp hmem2 with ⟨wbar2, hwbar2, hwbar2_col⟩
  have hwbar1_mex :=
    adviceCBipColor_eq_mexPos_of_ge_three σ p (by omega : 3 ≤ adviceCBipColor G σ p wbar1)
  have hmem3 : ℓ - 2 ∈ (oppositeShore G σ (σ.symm wbar1)).image (adviceCBipColor G σ p) :=
    mem_of_lt_mexPos (by omega) (by rw [← hwbar1_mex, hwbar1_col]; omega)
  rcases Finset.mem_image.mp hmem3 with ⟨w2, hw2, hw2_col⟩
  have hp1 : pStar wbar1 ≠ pStar v :=
    ((mem_oppositeShore_iff_of_coloring pStar σ wbar1 v).mp hwbar1).2.2
  have hp2 : pStar wbar2 ≠ pStar v :=
    ((mem_oppositeShore_iff_of_coloring pStar σ wbar2 v).mp hwbar2).2.2
  have hp3 : pStar w2 ≠ pStar wbar1 :=
    ((mem_oppositeShore_iff_of_coloring pStar σ w2 wbar1).mp hw2).2.2
  have hp_ne : pStar w2 ≠ pStar wbar2 := by
    have heq : pStar wbar1 = pStar wbar2 := by
      generalize pStar wbar1 = a at hp1 ⊢
      generalize pStar wbar2 = b at hp2 ⊢
      generalize pStar v = c at hp1 hp2
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
    rwa [← heq]
  have hnot_reach :=
    not_reachable_same_adviceCBipColor pStar σ p hp_ne (hw2_col.trans hwbar2_col.symm)
  exact ⟨wbar1, wbar2, w2, hwbar1, hwbar2, hw2, hwbar2_col, hw2_col, hnot_reach⟩

/-- Helper extracting `wbar1, wbar2, w2` for `CBip` when a vertex receives color `ℓ ≥ 3`. -/
private theorem cbip_extract_split {V : Type*} [Fintype V] {G : SimpleGraph V}
    (pStar : G.Coloring (Fin 2)) (σ : Fin (Fintype.card V) ≃ V)
    {v : V} {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hv : cbipColor G σ v = ℓ) :
    ∃ (wbar1 wbar2 w2 : V),
      wbar1 ∈ oppositeShore G σ (σ.symm v) ∧
      wbar2 ∈ oppositeShore G σ (σ.symm v) ∧
      w2 ∈ oppositeShore G σ (σ.symm wbar1) ∧
      cbipColor G σ wbar2 = ℓ - 2 ∧
      cbipColor G σ w2 = ℓ - 2 ∧
      ¬ (revealedGraph G σ (max (σ.symm w2) (σ.symm wbar2))).Reachable
          ⟨w2, le_max_left _ _⟩ ⟨wbar2, le_max_right _ _⟩ := by
  have hv_mex : cbipColor G σ v =
      mexPos ((oppositeShore G σ (σ.symm v)).image (cbipColor G σ)) := by
    simpa [σ.apply_symm_apply] using cbipColor_eq G σ (σ.symm v)
  have hmem1 : ℓ - 1 ∈ (oppositeShore G σ (σ.symm v)).image (cbipColor G σ) :=
    mem_of_lt_mexPos (by omega) (by rw [← hv_mex, hv]; omega)
  have hmem2 : ℓ - 2 ∈ (oppositeShore G σ (σ.symm v)).image (cbipColor G σ) :=
    mem_of_lt_mexPos (by omega) (by rw [← hv_mex, hv]; omega)
  rcases Finset.mem_image.mp hmem1 with ⟨wbar1, hwbar1, hwbar1_col⟩
  rcases Finset.mem_image.mp hmem2 with ⟨wbar2, hwbar2, hwbar2_col⟩
  have hwbar1_mex : cbipColor G σ wbar1 =
      mexPos ((oppositeShore G σ (σ.symm wbar1)).image (cbipColor G σ)) := by
    simpa [σ.apply_symm_apply] using cbipColor_eq G σ (σ.symm wbar1)
  have hmem3 : ℓ - 2 ∈ (oppositeShore G σ (σ.symm wbar1)).image (cbipColor G σ) :=
    mem_of_lt_mexPos (by omega) (by rw [← hwbar1_mex, hwbar1_col]; omega)
  rcases Finset.mem_image.mp hmem3 with ⟨w2, hw2, hw2_col⟩
  have hp1 : pStar wbar1 ≠ pStar v :=
    ((mem_oppositeShore_iff_of_coloring pStar σ wbar1 v).mp hwbar1).2.2
  have hp2 : pStar wbar2 ≠ pStar v :=
    ((mem_oppositeShore_iff_of_coloring pStar σ wbar2 v).mp hwbar2).2.2
  have hp3 : pStar w2 ≠ pStar wbar1 :=
    ((mem_oppositeShore_iff_of_coloring pStar σ w2 wbar1).mp hw2).2.2
  have hp_ne : pStar w2 ≠ pStar wbar2 := by
    have heq : pStar wbar1 = pStar wbar2 := by
      generalize pStar wbar1 = a at hp1 ⊢
      generalize pStar wbar2 = b at hp2 ⊢
      generalize pStar v = c at hp1 hp2
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
    rwa [← heq]
  have hnot_reach :=
    not_reachable_same_cbipColor pStar σ hp_ne (hw2_col.trans hwbar2_col.symm)
  exact ⟨wbar1, wbar2, w2, hwbar1, hwbar2, hw2, hwbar2_col, hw2_col, hnot_reach⟩

/-! ### Theorem `thm:biperror`: Error-Dependent Bound for `AdviceCBip` -/

/-- Restrict a proper 2-coloring of `G` to an induced subgraph `G.induce (S : Set V)`. -/
private def induceColoring {V : Type*} {G : SimpleGraph V} (pStar : G.Coloring (Fin 2))
    (S : Finset V) : (G.induce (S : Set V)).Coloring (Fin 2) :=
  SimpleGraph.Coloring.mk (fun x => pStar x.val) (fun hadj => pStar.valid hadj)

/-- Inductive error lower bound (`main.tex:519-547`): if `AdviceCBip` assigns color `ℓ ≥ 3` to
some vertex of a bipartite graph, then the prediction error count is at least
`⌈2 ^ (ℓ / 2 - 2)⌉`. -/
theorem adviceCBip_error_lower :
    ∀ ℓ : ℕ, 3 ≤ ℓ →
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) (pStar : G.Coloring (Fin 2))
        (σ : Fin (Fintype.card V) ≃ V) (p : V → Fin 2) (v : V),
        adviceCBipColor G σ p v = ℓ →
          Nat.ceil ((2 : ℝ) ^ ((ℓ : ℝ) / 2 - 2)) ≤ errorCount p pStar := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | _ ℓ ih =>
    intro hℓ V _ G pStar σ p v hv
    by_cases h5 : 5 ≤ ℓ
    · obtain ⟨wbar1, wbar2, w2, hwbar1, hwbar2, hw2, hwbar2_col, hw2_col, hnot_reach⟩ :=
        adviceCBip_extract_split pStar σ p h5 hv
      obtain ⟨hA_closed, hB_closed, hwbar2_A, hw2_B, _, _, herr⟩ :=
        split_bipartite_components pStar σ p hwbar1 hwbar2 hw2 hnot_reach
      let A := prefixComponent G σ (σ.symm wbar2) wbar2
      let B := prefixComponent G σ (σ.symm w2) w2
      have hA_err := ih (ℓ - 2) (by omega) (by omega)
        (G.induce (A : Set V)) (induceColoring pStar A) (inducedOrdering σ A) (fun x => p x.val)
        ⟨wbar2, hwbar2_A⟩ (by rw [adviceCBipColor_induce_eq hA_closed]; exact hwbar2_col)
      have hB_err := ih (ℓ - 2) (by omega) (by omega)
        (G.induce (B : Set V)) (induceColoring pStar B) (inducedOrdering σ B) (fun x => p x.val)
        ⟨w2, hw2_B⟩ (by rw [adviceCBipColor_induce_eq hB_closed]; exact hw2_col)
      have hrealA : (2 : ℝ) ^ (((ℓ - 2 : ℕ) : ℝ) / 2 - 2) ≤
          (errorCount (fun x : { u : V // u ∈ A } => p x.val) (fun x => pStar x.val) : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hA_err)
      have hrealB : (2 : ℝ) ^ (((ℓ - 2 : ℕ) : ℝ) / 2 - 2) ≤
          (errorCount (fun x : { u : V // u ∈ B } => p x.val) (fun x => pStar x.val) : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hB_err)
      have hpow_step : (2 : ℝ) ^ ((ℓ : ℝ) / 2 - 2) =
          2 * (2 : ℝ) ^ (((ℓ - 2 : ℕ) : ℝ) / 2 - 2) := by
        have hsub : ((ℓ - 2 : ℕ) : ℝ) = (ℓ : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ ℓ)]; norm_num
        rw [hsub]
        have hexp : (ℓ : ℝ) / 2 - 2 = 1 + (((ℓ : ℝ) - 2) / 2 - 2) := by ring
        rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      have hreal_tot : (2 : ℝ) ^ ((ℓ : ℝ) / 2 - 2) ≤ (errorCount p pStar : ℝ) := by
        rw [hpow_step]
        have herr_r :
            (errorCount (fun x : { u : V // u ∈ A } => p x.val) (fun x => pStar x.val) : ℝ) +
              (errorCount (fun x : { u : V // u ∈ B } => p x.val) (fun x => pStar x.val) : ℝ) ≤
                (errorCount p pStar : ℝ) := by
          exact_mod_cast herr
        linarith
      exact Nat.ceil_le.mpr hreal_tot
    · have herr_pos : 1 ≤ errorCount p pStar := by
        by_contra hlt
        have hzero : errorCount p pStar = 0 := by omega
        have hcol := adviceCBipColor_eq_adviceColor_of_zero_errors pStar σ hzero v
        have hle2 := adviceColor_le_two (pStar v)
        omega
      have hexp_le : (ℓ : ℝ) / 2 - 2 ≤ 0 := by
        have : (ℓ : ℝ) ≤ 4 := by exact_mod_cast (show ℓ ≤ 4 by omega)
        linarith
      have hpow_le : (2 : ℝ) ^ ((ℓ : ℝ) / 2 - 2) ≤ 1 := by
        calc (2 : ℝ) ^ ((ℓ : ℝ) / 2 - 2)
            ≤ (2 : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
          _ = 1 := Real.rpow_zero 2
      have hceil1 : Nat.ceil ((2 : ℝ) ^ ((ℓ : ℝ) / 2 - 2)) ≤ 1 :=
        Nat.ceil_le.mpr (by simpa using hpow_le)
      exact hceil1.trans herr_pos

/-- Theorem `thm:biperror` (`main.tex:511-513`): if there are no prediction errors, `AdviceCBip`
colors bipartite graphs optimally (matching the 2-coloring `pStar`, and achieving
`G.chromaticNumber` whenever `pStar` is optimal); if there are at most `k ≥ 1` errors, `AdviceCBip`
uses at most `2 * log₂ k + 4` colors. -/
theorem theorem_adviceCBip_error_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    (pStar : G.Coloring (Fin 2)) (σ : Fin (Fintype.card V) ≃ V) (p : V → Fin 2) :
    (errorCount p pStar = 0 →
      numColors (adviceCBipColor G σ p) = (Finset.univ.image pStar).card ∧
        numColors (adviceCBipColor G σ p) ≤ 2 ∧
        (((Finset.univ.image pStar).card : ℕ∞) = G.chromaticNumber →
          (numColors (adviceCBipColor G σ p) : ℕ∞) = G.chromaticNumber)) ∧
    (∀ k : ℕ, 1 ≤ k → errorCount p pStar ≤ k →
      (numColors (adviceCBipColor G σ p) : ℝ) ≤ 2 * Real.logb 2 (k : ℝ) + 4) := by
  refine ⟨fun hzero => ⟨(adviceCBip_zero_errors_numColors pStar σ hzero).1,
      (adviceCBip_zero_errors_numColors pStar σ hzero).2,
      fun hopt => adviceCBip_zero_errors_optimal pStar σ hzero hopt⟩, ?_⟩
  intro k hk herr_le
  by_cases hc : 3 ≤ numColors (adviceCBipColor G σ p)
  · obtain ⟨v, hv⟩ := exists_color_ge_of_numColors_ge (one_le_adviceCBipColor G σ p)
      (by omega : 1 ≤ numColors (adviceCBipColor G σ p)) le_rfl
    have hceil := adviceCBip_error_lower (adviceCBipColor G σ p v) (hc.trans hv) G pStar σ p v rfl
    have hpow_le : (2 : ℝ) ^ (((numColors (adviceCBipColor G σ p) : ℝ) / 2 - 2)) ≤ (k : ℝ) := by
      calc (2 : ℝ) ^ ((numColors (adviceCBipColor G σ p) : ℝ) / 2 - 2)
          ≤ (2 : ℝ) ^ ((adviceCBipColor G σ p v : ℝ) / 2 - 2) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have hv_r : (numColors (adviceCBipColor G σ p) : ℝ) ≤ (adviceCBipColor G σ p v : ℝ) :=
              by exact_mod_cast hv
            linarith
        _ ≤ (Nat.ceil ((2 : ℝ) ^ ((adviceCBipColor G σ p v : ℝ) / 2 - 2)) : ℝ) := Nat.le_ceil _
        _ ≤ (errorCount p pStar : ℝ) := by exact_mod_cast hceil
        _ ≤ (k : ℝ) := by exact_mod_cast herr_le
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (Real.rpow_pos_of_pos (by norm_num) _) hpow_le
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    linarith
  · have hc_r : (numColors (adviceCBipColor G σ p) : ℝ) ≤ 2 := by
      exact_mod_cast (show numColors (adviceCBipColor G σ p) ≤ 2 by omega)
    have hlog_nonneg : 0 ≤ Real.logb 2 (k : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hk)
    linarith

/-! ### Theorem `thm:bipcolors`: Order-Dependent Bound for `AdviceCBip` -/

/-- Base case `N(3) ≥ 3` (`main.tex:566-568`): assigning color `3` requires at least `3`
vertices. -/
private theorem adviceCBip_card_lower_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    (σ : Fin (Fintype.card V) ≃ V) (p : V → Fin 2) {v : V}
    (hv : adviceCBipColor G σ p v = 3) : 3 ≤ Fintype.card V := by
  classical
  have hv_mex := adviceCBipColor_eq_mexPos_of_ge_three σ p (by omega : 3 ≤ adviceCBipColor G σ p v)
  rcases Finset.mem_image.mp (mem_of_lt_mexPos (by omega) (by rw [← hv_mex, hv]; omega : 1 < _))
    with ⟨u₁, _, hu₁⟩
  rcases Finset.mem_image.mp (mem_of_lt_mexPos (by omega) (by rw [← hv_mex, hv]; omega : 2 < _))
    with ⟨u₂, _, hu₂⟩
  have h12 : u₁ ≠ u₂ := fun h => by rw [h] at hu₁; omega
  have hv1 : v ≠ u₁ := fun h => by rw [h] at hv; omega
  have hv2 : v ≠ u₂ := fun h => by rw [h] at hv; omega
  have hcard := Finset.card_le_card (Finset.subset_univ ({v, u₁, u₂} : Finset V))
  rw [Finset.card_insert_of_notMem (by simp [hv1, hv2]),
    Finset.card_pair h12, Finset.card_univ] at hcard
  exact hcard

/-- Base case `N(4) ≥ 6` (`main.tex:568-572`): assigning color `4` requires at least `6` vertices
(colors `1, 2, 3` on the opposite shore and colors `1, 2, 4` on `v`'s shore). -/
private theorem adviceCBip_card_lower_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    (pStar : G.Coloring (Fin 2)) (σ : Fin (Fintype.card V) ≃ V) (p : V → Fin 2) {v : V}
    (hv : adviceCBipColor G σ p v = 4) : 6 ≤ Fintype.card V := by
  classical
  have hv_mex := adviceCBipColor_eq_mexPos_of_ge_three σ p (by omega : 3 ≤ adviceCBipColor G σ p v)
  rcases Finset.mem_image.mp (mem_of_lt_mexPos (by omega) (by rw [← hv_mex, hv]; omega : 1 < _))
    with ⟨wbar1, hwbar1, hcb1⟩
  rcases Finset.mem_image.mp (mem_of_lt_mexPos (by omega) (by rw [← hv_mex, hv]; omega : 2 < _))
    with ⟨wbar2, hwbar2, hcb2⟩
  rcases Finset.mem_image.mp (mem_of_lt_mexPos (by omega) (by rw [← hv_mex, hv]; omega : 3 < _))
    with ⟨wbar3, hwbar3, hcb3⟩
  have hwbar3_mex :=
    adviceCBipColor_eq_mexPos_of_ge_three σ p (by omega : 3 ≤ adviceCBipColor G σ p wbar3)
  rcases Finset.mem_image.mp
      (mem_of_lt_mexPos (by omega) (by rw [← hwbar3_mex, hcb3]; omega : 1 < _))
    with ⟨w1, hw1, hc1⟩
  rcases Finset.mem_image.mp
      (mem_of_lt_mexPos (by omega) (by rw [← hwbar3_mex, hcb3]; omega : 2 < _))
    with ⟨w2, hw2, hc2⟩
  have hp_wb1 : pStar wbar1 ≠ pStar v :=
    ((mem_oppositeShore_iff_of_coloring pStar σ wbar1 v).mp hwbar1).2.2
  have hp_wb2 : pStar wbar2 ≠ pStar v :=
    ((mem_oppositeShore_iff_of_coloring pStar σ wbar2 v).mp hwbar2).2.2
  have hp_wb3 : pStar wbar3 ≠ pStar v :=
    ((mem_oppositeShore_iff_of_coloring pStar σ wbar3 v).mp hwbar3).2.2
  have hp_w1 : pStar w1 = pStar v := by
    have hne := ((mem_oppositeShore_iff_of_coloring pStar σ w1 wbar3).mp hw1).2.2
    generalize pStar w1 = a at hne ⊢
    generalize pStar wbar3 = b at hne hp_wb3
    generalize pStar v = c at hp_wb3 ⊢
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  have hp_w2 : pStar w2 = pStar v := by
    have hne := ((mem_oppositeShore_iff_of_coloring pStar σ w2 wbar3).mp hw2).2.2
    generalize pStar w2 = a at hne ⊢
    generalize pStar wbar3 = b at hne hp_wb3
    generalize pStar v = c at hp_wb3 ⊢
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  let S₁ : Finset V := {v, w1, w2}
  let S₂ : Finset V := {wbar1, wbar2, wbar3}
  have hS₁ : S₁.card = 3 := by
    have h12 : w1 ≠ w2 := fun h => by rw [h] at hc1; omega
    have hv1 : v ≠ w1 := fun h => by rw [h] at hv; omega
    have hv2 : v ≠ w2 := fun h => by rw [h] at hv; omega
    simp only [S₁]
    rw [Finset.card_insert_of_notMem (by simp [hv1, hv2]), Finset.card_pair h12]
  have hS₂ : S₂.card = 3 := by
    have h23 : wbar2 ≠ wbar3 := fun h => by rw [h] at hcb2; omega
    have h12 : wbar1 ≠ wbar2 := fun h => by rw [h] at hcb1; omega
    have h13 : wbar1 ≠ wbar3 := fun h => by rw [h] at hcb1; omega
    simp only [S₂]
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hpx1 : pStar x = pStar v := by
      simp only [S₁, Finset.mem_insert, Finset.mem_singleton] at hx1
      rcases hx1 with rfl | rfl | rfl
      · rfl
      · exact hp_w1
      · exact hp_w2
    have hpx2 : pStar x ≠ pStar v := by
      simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hx2
      rcases hx2 with rfl | rfl | rfl
      · exact hp_wb1
      · exact hp_wb2
      · exact hp_wb3
    exact hpx2 hpx1
  have hcard := Finset.card_le_card (Finset.subset_univ (S₁ ∪ S₂))
  rw [Finset.card_union_of_disjoint hdisj, hS₁, hS₂, Finset.card_univ] at hcard
  exact hcard

/-- Exact parity-split vertex lower bound for `AdviceCBip` (`main.tex:565-583`): if a vertex
receives color `ℓ ≥ 3`, then `5 * 2 ^ ((ℓ - 3) / 2) ≤ n + 2` (for odd `ℓ`) and
`2 ^ (ℓ / 2 + 1) ≤ n + 2` (for even `ℓ`). -/
theorem adviceCBip_card_lower_parity :
    ∀ ℓ : ℕ, 3 ≤ ℓ →
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) (_ : G.Coloring (Fin 2))
        (σ : Fin (Fintype.card V) ≃ V) (p : V → Fin 2) (v : V),
        adviceCBipColor G σ p v = ℓ →
          if ℓ % 2 = 0 then 2 ^ (ℓ / 2 + 1) ≤ Fintype.card V + 2
          else 5 * 2 ^ ((ℓ - 3) / 2) ≤ Fintype.card V + 2 := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | _ ℓ ih =>
    intro hℓ V _ G pStar σ p v hv
    by_cases h5 : 5 ≤ ℓ
    · obtain ⟨wbar1, wbar2, w2, hwbar1, hwbar2, hw2, hwbar2_col, hw2_col, hnot_reach⟩ :=
        adviceCBip_extract_split pStar σ p h5 hv
      obtain ⟨hA_closed, hB_closed, hwbar2_A, hw2_B, _, hcard_ab, _⟩ :=
        split_bipartite_components pStar σ p hwbar1 hwbar2 hw2 hnot_reach
      let A := prefixComponent G σ (σ.symm wbar2) wbar2
      let B := prefixComponent G σ (σ.symm w2) w2
      have hA_ih := ih (ℓ - 2) (by omega) (by omega)
        (G.induce (A : Set V)) (induceColoring pStar A) (inducedOrdering σ A) (fun x => p x.val)
        ⟨wbar2, hwbar2_A⟩ (by rw [adviceCBipColor_induce_eq hA_closed]; exact hwbar2_col)
      have hB_ih := ih (ℓ - 2) (by omega) (by omega)
        (G.induce (B : Set V)) (induceColoring pStar B) (inducedOrdering σ B) (fun x => p x.val)
        ⟨w2, hw2_B⟩ (by rw [adviceCBipColor_induce_eq hB_closed]; exact hw2_col)
      have hcardA : Fintype.card { x : V // x ∈ (A : Set V) } = A.card :=
        Fintype.card_of_subtype A (fun _ => Iff.rfl)
      have hcardB : Fintype.card { x : V // x ∈ (B : Set V) } = B.card :=
        Fintype.card_of_subtype B (fun _ => Iff.rfl)
      have hcard_ab' : A.card + B.card + 2 ≤ Fintype.card V := hcard_ab
      rw [hcardA] at hA_ih
      rw [hcardB] at hB_ih
      have hmod : (ℓ - 2) % 2 = ℓ % 2 := by omega
      rw [hmod] at hA_ih hB_ih
      split_ifs with heven
      · simp only [heven, ↓reduceIte] at hA_ih hB_ih
        have hdiv : ℓ / 2 + 1 = ((ℓ - 2) / 2 + 1) + 1 := by omega
        rw [hdiv, pow_succ]
        omega
      · simp only [heven, ↓reduceIte] at hA_ih hB_ih
        have hdiv : (ℓ - 3) / 2 = (ℓ - 2 - 3) / 2 + 1 := by omega
        rw [hdiv, pow_succ]
        omega
    · have h34 : ℓ = 3 ∨ ℓ = 4 := by omega
      rcases h34 with rfl | rfl
      · simp only [Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte, Nat.sub_self, Nat.zero_div,
          pow_zero, mul_one]
        have := adviceCBip_card_lower_three σ p hv
        omega
      · simp only [Nat.reduceMod, ↓reduceIte, Nat.reduceDiv, Nat.reduceAdd, Nat.reducePow]
        have := adviceCBip_card_lower_four pStar σ p hv
        omega

/-- Unified real vertex lower bound (`main.tex:584-586`): if `AdviceCBip` assigns color `ℓ ≥ 3`
to some vertex of a bipartite graph on `n` vertices, then `5 * 2 ^ ((ℓ - 3) / 2) ≤ n + 2`. -/
theorem adviceCBip_card_lower_real {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsBipartite) (σ : Fin (Fintype.card V) ≃ V) (p : V → Fin 2)
    {v : V} {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hv : adviceCBipColor G σ p v = ℓ) :
    (5 : ℝ) * (2 : ℝ) ^ (((ℓ : ℝ) - 3) / 2) ≤ (Fintype.card V : ℝ) + 2 := by
  obtain ⟨pStar⟩ := hG
  have hpar := adviceCBip_card_lower_parity ℓ hℓ G pStar σ p v hv
  split_ifs at hpar with heven
  · have hpar_r : (2 : ℝ) ^ (ℓ / 2 + 1) ≤ (Fintype.card V : ℝ) + 2 := by exact_mod_cast hpar
    have hstep : (5 : ℝ) * (2 : ℝ) ^ (((ℓ : ℝ) - 3) / 2) ≤ (2 : ℝ) ^ (ℓ / 2 + 1) := by
      have hℓ_eq : (ℓ : ℝ) = 2 * ((ℓ / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : ℓ = 2 * (ℓ / 2))
      have hexp : ((ℓ : ℝ) - 3) / 2 = ((ℓ / 2 : ℕ) : ℝ) - 3 / 2 := by rw [hℓ_eq]; ring
      rw [hexp, Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, pow_succ]
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (ℓ / 2) := by positivity
      have hcoef : (5 : ℝ) / (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 2 := by
        rw [div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
        have hsq : ((5 : ℝ)) ^ (2 : ℕ) ≤ (2 * (2 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) := by
          rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
          norm_num
        exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity) hsq
      calc (5 : ℝ) * ((2 : ℝ) ^ (ℓ / 2) / (2 : ℝ) ^ (3 / 2 : ℝ))
          = ((5 : ℝ) / (2 : ℝ) ^ (3 / 2 : ℝ)) * (2 : ℝ) ^ (ℓ / 2) := by ring
        _ ≤ 2 * (2 : ℝ) ^ (ℓ / 2) := mul_le_mul_of_nonneg_right hcoef hpow_pos.le
        _ = (2 : ℝ) ^ (ℓ / 2) * 2 := by ring
    exact hstep.trans hpar_r
  · have hpar_r : (5 : ℝ) * (2 : ℝ) ^ ((ℓ - 3) / 2) ≤ (Fintype.card V : ℝ) + 2 := by
      have hcast : ((5 * 2 ^ ((ℓ - 3) / 2) : ℕ) : ℝ) ≤ ((Fintype.card V + 2 : ℕ) : ℝ) :=
        Nat.cast_le.mpr hpar
      push_cast at hcast
      exact hcast
    have hdiv_r : ((ℓ : ℝ) - 3) / 2 = (((ℓ - 3) / 2 : ℕ) : ℝ) := by
      have h1 : ((ℓ - 3 : ℕ) : ℝ) = 2 * (((ℓ - 3) / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : ℓ - 3 = 2 * ((ℓ - 3) / 2))
      have h2 : (ℓ : ℝ) - 3 = ((ℓ - 3 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hℓ]; norm_num
      rw [h2, h1]
      ring
    rw [hdiv_r, Real.rpow_natCast]
    exact hpar_r

/-- General order-dependent bound for `AdviceCBip` (`main.tex:587-588`): on any nonempty bipartite
graph with `n` vertices, `AdviceCBip` uses at most `2 * log₂ (n + 2) + 3 - 2 * log₂ 5` colors. -/
theorem adviceCBip_vertex_bound_general {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hG : G.IsBipartite) (σ : Fin (Fintype.card V) ≃ V) (p : V → Fin 2) :
    (numColors (adviceCBipColor G σ p) : ℝ) ≤
      2 * Real.logb 2 ((Fintype.card V : ℝ) + 2) + 3 - 2 * Real.logb 2 5 := by
  by_cases hc : 3 ≤ numColors (adviceCBipColor G σ p)
  · obtain ⟨v, hv⟩ := exists_color_ge_of_numColors_ge (one_le_adviceCBipColor G σ p)
      (by omega : 1 ≤ numColors (adviceCBipColor G σ p)) le_rfl
    have hlow := adviceCBip_card_lower_real hG σ p (hc.trans hv) rfl
    have hpow_le : (5 : ℝ) * (2 : ℝ) ^ (((numColors (adviceCBipColor G σ p) : ℝ) - 3) / 2) ≤
        (Fintype.card V : ℝ) + 2 := by
      refine le_trans ?_ hlow
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
        (by norm_num)
      have hv_r : (numColors (adviceCBipColor G σ p) : ℝ) ≤ (adviceCBipColor G σ p v : ℝ) := by
        exact_mod_cast hv
      linarith
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)) hpow_le
    rw [Real.logb_mul (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _).ne',
      Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    linarith
  · by_cases hn1 : Fintype.card V = 1
    · have hc1 : numColors (adviceCBipColor G σ p) ≤ 1 := by
        have hle := numColors_le_card (adviceCBipColor G σ p)
        omega
      have hc1_r : (numColors (adviceCBipColor G σ p) : ℝ) ≤ 1 := by exact_mod_cast hc1
      have hcard_r : (Fintype.card V : ℝ) + 2 = 3 := by
        rw [hn1]; norm_num
      rw [hcard_r]
      have hlog : Real.logb 2 5 ≤ Real.logb 2 3 + 1 := by
        rw [← Real.logb_self_eq_one (b := (2 : ℝ)) (by norm_num),
          ← Real.logb_mul (by norm_num) (by norm_num)]
        exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
      linarith
    · have hn2 : 2 ≤ Fintype.card V := by
        have := Fintype.card_pos (α := V)
        omega
      have hc2_r : (numColors (adviceCBipColor G σ p) : ℝ) ≤ 2 := by
        exact_mod_cast (show numColors (adviceCBipColor G σ p) ≤ 2 by omega)
      have hlog1 : (2 : ℝ) ≤ Real.logb 2 ((Fintype.card V : ℝ) + 2) := by
        have h4 : (4 : ℝ) ≤ (Fintype.card V : ℝ) + 2 := by
          have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn2
          linarith
        calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by
              rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
          _ ≤ Real.logb 2 ((Fintype.card V : ℝ) + 2) :=
              Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num; linarith)
      have hlog5 : Real.logb 2 5 ≤ (5 / 2 : ℝ) := by
        have h5le : (5 : ℝ) ≤ (2 : ℝ) ^ (5 / 2 : ℝ) := by
          have hsq : (5 : ℝ) ^ (2 : ℕ) ≤ ((2 : ℝ) ^ (5 / 2 : ℝ)) ^ (2 : ℕ) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
            norm_num
          exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity) hsq
        calc Real.logb 2 5 ≤ Real.logb 2 ((2 : ℝ) ^ (5 / 2 : ℝ)) :=
              Real.logb_le_logb_of_le (by norm_num) (by norm_num) h5le
          _ = 5 / 2 := Real.logb_rpow (by norm_num) (by norm_num)
      linarith

/-- Theorem `thm:bipcolors` (`main.tex:555-560`): on any bipartite graph with `n ≥ 1500` vertices,
`AdviceCBip` uses at most `2 * log₂ n - 1.64` colors. -/
theorem theorem_adviceCBip_vertex_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsBipartite) (hn : 1500 ≤ Fintype.card V)
    (σ : Fin (Fintype.card V) ≃ V) (p : V → Fin 2) :
    (numColors (adviceCBipColor G σ p) : ℝ) ≤
      2 * Real.logb 2 (Fintype.card V : ℝ) - 164 / 100 := by
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact (adviceCBip_vertex_bound_general hG σ p).trans (adviceCBip_num_bound hn)

/-! ### Proposition (`main.tex:603-608`): Improved `CBip` Bound and Lower Bound -/

/-- Exact parity-split vertex lower bound for `CBip` (`main.tex:611-615`): if `CBip` assigns color
`ℓ ≥ 1` to some vertex of a bipartite graph, then `2 ^ (ℓ / 2 + 1) ≤ n + 2` (for even `ℓ`) and
`3 * 2 ^ ((ℓ - 1) / 2) ≤ n + 2` (for odd `ℓ`). -/
theorem cbip_card_lower_parity :
    ∀ ℓ : ℕ, 1 ≤ ℓ →
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) (_ : G.Coloring (Fin 2))
        (σ : Fin (Fintype.card V) ≃ V) (v : V),
        cbipColor G σ v = ℓ →
          if ℓ % 2 = 0 then 2 ^ (ℓ / 2 + 1) ≤ Fintype.card V + 2
          else 3 * 2 ^ ((ℓ - 1) / 2) ≤ Fintype.card V + 2 := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | _ ℓ ih =>
    intro hℓ V _ G pStar σ v hv
    by_cases h3 : 3 ≤ ℓ
    · obtain ⟨wbar1, wbar2, w2, hwbar1, hwbar2, hw2, hwbar2_col, hw2_col, hnot_reach⟩ :=
        cbip_extract_split pStar σ h3 hv
      obtain ⟨hA_closed, hB_closed, hwbar2_A, hw2_B, _, hcard_ab, _⟩ :=
        split_bipartite_components pStar σ (fun _ => 0) hwbar1 hwbar2 hw2 hnot_reach
      let A := prefixComponent G σ (σ.symm wbar2) wbar2
      let B := prefixComponent G σ (σ.symm w2) w2
      have hA_ih := ih (ℓ - 2) (by omega) (by omega)
        (G.induce (A : Set V)) (induceColoring pStar A) (inducedOrdering σ A)
        ⟨wbar2, hwbar2_A⟩ (by rw [cbipColor_induce_eq hA_closed]; exact hwbar2_col)
      have hB_ih := ih (ℓ - 2) (by omega) (by omega)
        (G.induce (B : Set V)) (induceColoring pStar B) (inducedOrdering σ B)
        ⟨w2, hw2_B⟩ (by rw [cbipColor_induce_eq hB_closed]; exact hw2_col)
      have hcardA : Fintype.card { x : V // x ∈ (A : Set V) } = A.card :=
        Fintype.card_of_subtype A (fun _ => Iff.rfl)
      have hcardB : Fintype.card { x : V // x ∈ (B : Set V) } = B.card :=
        Fintype.card_of_subtype B (fun _ => Iff.rfl)
      have hcard_ab' : A.card + B.card + 2 ≤ Fintype.card V := hcard_ab
      rw [hcardA] at hA_ih
      rw [hcardB] at hB_ih
      have hmod : (ℓ - 2) % 2 = ℓ % 2 := by omega
      rw [hmod] at hA_ih hB_ih
      split_ifs with heven
      · simp only [heven, ↓reduceIte] at hA_ih hB_ih
        have hdiv : ℓ / 2 + 1 = ((ℓ - 2) / 2 + 1) + 1 := by omega
        rw [hdiv, pow_succ]
        omega
      · simp only [heven, ↓reduceIte] at hA_ih hB_ih
        have hdiv : (ℓ - 1) / 2 = (ℓ - 2 - 1) / 2 + 1 := by omega
        rw [hdiv, pow_succ]
        omega
    · have h12 : ℓ = 1 ∨ ℓ = 2 := by omega
      rcases h12 with rfl | rfl
      · simp only [Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte, Nat.sub_self, Nat.zero_div,
          pow_zero, mul_one]
        have : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
        omega
      · simp only [Nat.reduceMod, ↓reduceIte, Nat.reduceDiv, Nat.reduceAdd, Nat.reducePow]
        classical
        have hv_mex : cbipColor G σ v =
            mexPos ((oppositeShore G σ (σ.symm v)).image (cbipColor G σ)) := by
          simpa [σ.apply_symm_apply] using cbipColor_eq G σ (σ.symm v)
        rcases Finset.mem_image.mp
            (mem_of_lt_mexPos (by omega) (by rw [← hv_mex, hv]; omega : 1 < _))
          with ⟨u, _, hu⟩
        have hne : v ≠ u := fun h => by rw [h] at hv; omega
        have hcard := Finset.card_le_card (Finset.subset_univ ({v, u} : Finset V))
        rw [Finset.card_pair hne, Finset.card_univ] at hcard
        omega

/-- Unified real vertex lower bound for `CBip` (`main.tex:615`): if `CBip` assigns color `ℓ ≥ 1`
to some vertex of a bipartite graph on `n` vertices, then `2 ^ (ℓ / 2 + 1) ≤ n + 2`. -/
theorem cbip_card_lower_real {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsBipartite) (σ : Fin (Fintype.card V) ≃ V)
    {v : V} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hv : cbipColor G σ v = ℓ) :
    (2 : ℝ) ^ ((ℓ : ℝ) / 2 + 1) ≤ (Fintype.card V : ℝ) + 2 := by
  obtain ⟨pStar⟩ := hG
  have hpar := cbip_card_lower_parity ℓ hℓ G pStar σ v hv
  split_ifs at hpar with heven
  · have hpar_r : (2 : ℝ) ^ (ℓ / 2 + 1) ≤ (Fintype.card V : ℝ) + 2 := by exact_mod_cast hpar
    have hdiv_r : (ℓ : ℝ) / 2 + 1 = ((ℓ / 2 + 1 : ℕ) : ℝ) := by
      have h1 : ℓ = 2 * (ℓ / 2) := by omega
      conv_lhs => rw [h1]
      push_cast
      ring
    rw [hdiv_r, Real.rpow_natCast]
    exact hpar_r
  · have hpar_r : (3 : ℝ) * (2 : ℝ) ^ ((ℓ - 1) / 2) ≤ (Fintype.card V : ℝ) + 2 := by
      exact_mod_cast hpar
    have hstep : (2 : ℝ) ^ ((ℓ : ℝ) / 2 + 1) ≤ (3 : ℝ) * (2 : ℝ) ^ ((ℓ - 1) / 2) := by
      have h1 : ℓ = 2 * ((ℓ - 1) / 2) + 1 := by omega
      have hℓ_r : (ℓ : ℝ) = 2 * (((ℓ - 1) / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
      have hexp : (ℓ : ℝ) / 2 + 1 = (3 / 2 : ℝ) + (((ℓ - 1) / 2 : ℕ) : ℝ) := by rw [hℓ_r]; ring
      rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
      have h32 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
        have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) ≤ (3 : ℝ) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
          norm_num
        exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity) hsq
      exact mul_le_mul_of_nonneg_right h32 (by positivity)
    exact hstep.trans hpar_r

/-- General upper bound for `CBip` (`main.tex:616-617`): on any nonempty bipartite graph with `n`
vertices, `CBip` uses at most `2 * log₂ (n + 2) - 2` colors. -/
theorem cbip_vertex_bound_general {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hG : G.IsBipartite) (σ : Fin (Fintype.card V) ≃ V) :
    (numColors (cbipColor G σ) : ℝ) ≤ 2 * Real.logb 2 ((Fintype.card V : ℝ) + 2) - 2 := by
  have hc1 : 1 ≤ numColors (cbipColor G σ) := one_le_numColors (cbipColor G σ)
  obtain ⟨v, hv⟩ := exists_color_ge_of_numColors_ge (one_le_cbipColor G σ) hc1 le_rfl
  have hlow := cbip_card_lower_real hG σ (hc1.trans hv) rfl
  have hpow_le : (2 : ℝ) ^ ((numColors (cbipColor G σ) : ℝ) / 2 + 1) ≤
      (Fintype.card V : ℝ) + 2 := by
    refine le_trans ?_ hlow
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hv_r : (numColors (cbipColor G σ) : ℝ) ≤ (cbipColor G σ v : ℝ) := by exact_mod_cast hv
    linarith
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (Real.rpow_pos_of_pos (by norm_num) _) hpow_le
  rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  linarith

/-- On any bipartite graph with `n ≥ 5770` vertices, `CBip` uses at most `2 * log₂ n - 1.999`
colors (`main.tex:604-605, 618`). -/
theorem cbip_vertex_bound_5770 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsBipartite) (hn : 5770 ≤ Fintype.card V) (σ : Fin (Fintype.card V) ≃ V) :
    (numColors (cbipColor G σ) : ℝ) ≤ 2 * Real.logb 2 (Fintype.card V : ℝ) - 1999 / 1000 := by
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact (cbip_vertex_bound_general hG σ).trans (cbip_num_bound hn)

/-- Asymptotic upper bound for `CBip` (`main.tex:618-619`): for every `ε > 0`, there exists `N`
such that on every bipartite graph with `n ≥ N` vertices, `CBip` uses at most
`2 * log₂ n - 2 + ε` colors. -/
theorem cbip_vertex_bound_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V], N ≤ Fintype.card V →
      ∀ (G : SimpleGraph V), G.IsBipartite → ∀ (σ : Fin (Fintype.card V) ≃ V),
        (numColors (cbipColor G σ) : ℝ) ≤ 2 * Real.logb 2 (Fintype.card V : ℝ) - 2 + ε := by
  obtain ⟨N, hN1, hN⟩ := cbip_asymptotic_bound hε
  refine ⟨N, fun {V} _ hn G hG σ => ?_⟩
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact (cbip_vertex_bound_general hG σ).trans (hN (Fintype.card V) hn)

/-- On every 3-vertex bipartite graph, `CBip` uses at most `2` colors under every arrival
ordering (`main.tex:623-625`). -/
theorem cbip_three_vertices_le_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsBipartite) (h3 : Fintype.card V = 3) (σ : Fin (Fintype.card V) ≃ V) :
    numColors (cbipColor G σ) ≤ 2 := by
  by_contra hgt
  have hc3 : 3 ≤ numColors (cbipColor G σ) := by omega
  obtain ⟨v, hv⟩ := exists_color_ge_of_numColors_ge (one_le_cbipColor G σ)
    (by omega : 1 ≤ numColors (cbipColor G σ)) le_rfl
  obtain ⟨pStar⟩ := hG
  have hpar := cbip_card_lower_parity (cbipColor G σ v) (by omega) G pStar σ v rfl
  split_ifs at hpar with heven
  · have hge : 4 ≤ cbipColor G σ v := by omega
    have hpow : 8 ≤ 2 ^ (cbipColor G σ v / 2 + 1) := by
      calc (8 : ℕ) = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (cbipColor G σ v / 2 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · have hpow : 6 ≤ 3 * 2 ^ ((cbipColor G σ v - 1) / 2) := by
      have : 2 ≤ 2 ^ ((cbipColor G σ v - 1) / 2) := by
        calc (2 : ℕ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ ((cbipColor G σ v - 1) / 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    omega

/-- No online prediction algorithm consistent on trees (and hence none consistent on bipartite
graphs) can beat `CBip` on all bipartite graphs (`main.tex:620-625`): on some 3-vertex tree `G`,
the algorithm uses at least `3` colors whereas `CBip` uses at most `2` under every ordering. -/
theorem consistent_cannot_beat_cbip {alg : OnlinePredictionAlgorithm}
    (hcons : alg.IsConsistentOnBipartite) :
    ∃ (G : SimpleGraph (Fin 3)) (p : Fin 3 → Fin 2),
      G.IsBipartite ∧
      3 ≤ numColors (alg.run G p) ∧
      ∀ (σ : Fin 3 ≃ Fin 3), numColors (cbipColor G σ) ≤ 2 ∧
        numColors (cbipColor G σ) < numColors (alg.run G p) := by
  obtain ⟨T, p, hT, hcol⟩ := adversarial_tree_exists hcons.toTrees (ℓ := 3) le_rfl
  refine ⟨T, p, hT.isBipartite, hcol, fun σ => ?_⟩
  have hcbip : numColors (cbipColor T σ) ≤ 2 :=
    cbip_three_vertices_le_two hT.isBipartite (Fintype.card_fin 3) σ
  exact ⟨hcbip, by omega⟩

/-- Proposition (`main.tex:603-608`): `CBip` uses at most `2 * log₂ n - 1.999` colors on bipartite
graphs with `n ≥ 5770` vertices, and no consistent online prediction algorithm beats `CBip` on all
bipartite graphs. -/
theorem proposition_cbip_and_lower_bound.{u} :
    (∀ {V : Type u} [Fintype V] (G : SimpleGraph V), G.IsBipartite → 5770 ≤ Fintype.card V →
      ∀ (σ : Fin (Fintype.card V) ≃ V),
        (numColors (cbipColor G σ) : ℝ) ≤
          2 * Real.logb 2 (Fintype.card V : ℝ) - 1999 / 1000) ∧
    (∀ (alg : OnlinePredictionAlgorithm), alg.IsConsistentOnBipartite →
      ∃ (G : SimpleGraph (Fin 3)) (p : Fin 3 → Fin 2),
        G.IsBipartite ∧
        ∀ (σ : Fin 3 ≃ Fin 3), numColors (cbipColor G σ) < numColors (alg.run G p)) := by
  refine ⟨fun G hG hn σ => cbip_vertex_bound_5770 hG hn σ, fun alg hcons => ?_⟩
  obtain ⟨G, p, hG, _, hlt⟩ := consistent_cannot_beat_cbip hcons
  exact ⟨G, p, hG, fun σ => (hlt σ).2⟩

end Papers.arxiv_2405_18151

end
