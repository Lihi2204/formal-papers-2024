module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepak Bal, Louis DeBiasio, Ella
   Oren-Dahan, "On the multicolor Ramsey numbers of balanced double stars", arXiv:2403.05677 (v1),
   https://arxiv.org/abs/2403.05677v1, DOI: https://doi.org/10.1016/j.disc.2025.114748. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05677.Defs
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bipartite Extremal Bounds and Lower Bounds for `arxiv-2403.05677`

Formalization of the Decamillis–Song bipartite double-star extremal theorem and sharpness,
Corollary 1.8 (part (i), disproof and repair of part (ii), asymptotic), Example 1.10 (disproof
without connectedness and connected repair), Lemma 3.1, and Example 1.11 from Bal, DeBiasio, and
Oren-Dahan, *On the multicolor Ramsey numbers of balanced double stars* (`arXiv:2403.05677v1`),
under standard Lean axioms.

## Source correspondence (`main.tex`)

- §1 (`L292–294`): `bipartite_doubleStar_isContained_iff`, `thm_DS`, `thm_DS_isBalancedBipartite`,
  `thm_DS_sharp_regular`, `thm_DS_sharp_split`.
- §1 (`L297–304`, `L320`): `cor_DS_tight_lower`, `bipartiteRamseyNumber_two_doubleStar_le`,
  `cor_DS_i`, `cor_DS_ii_refuted`, `cor_DS_ii_repaired`, `cor_DS_upper_bound_le`,
  `cor_DS_asymptotic`.
- §1 (`L324–333`): `example_DGKRS_refuted`, `example_DGKRS_repaired`.
- §1 (`L337–345`) & §3 (`L470–510`): `lem_2col`, `example_small_even`, `example_small_odd`,
  `example_small` (see `README.md`, `## Formalization Notes`, for Cor. 1.8(ii), Ex. 1.10, and
  Ex. 1.11).
-/

public section

namespace Papers.arxiv_2403_05677

open SimpleGraph

/-! ### 0. Private Bipartite Graph and Edge-Labeling Helpers -/

section PrivateHelpers

private def mkBipGraph {U V : Type*} (R : U → V → Prop) : SimpleGraph (U ⊕ V) where
  Adj x y := match x, y with | .inl u, .inr v => R u v | .inr v, .inl u => R u v | _, _ => False
  symm := ⟨fun x y h ↦ by rcases x with u | v <;> rcases y with u' | v' <;> exact h⟩
  loopless := ⟨fun x h ↦ by rcases x with u | v <;> exact h⟩

private def inlEmb (U V : Type*) : U ↪ U ⊕ V := ⟨Sum.inl, Sum.inl_injective⟩
private def inrEmb (U V : Type*) : V ↪ U ⊕ V := ⟨Sum.inr, Sum.inr_injective⟩

private lemma isBipartiteWith_mkBipGraph {U V : Type*} [Fintype U] [Fintype V] (R : U → V → Prop) :
    (mkBipGraph R).IsBipartiteWith
      ((Finset.univ.map (inlEmb U V) : Finset (U ⊕ V)) : Set (U ⊕ V))
      ((Finset.univ.map (inrEmb U V) : Finset (U ⊕ V)) : Set (U ⊕ V)) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.coe_map, Finset.coe_map, Set.disjoint_left]
    rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h
  · intro x y hxy
    rcases x with u | v <;> rcases y with u' | v'
    · exact False.elim hxy
    · exact Or.inl ⟨by simp [inlEmb], by simp [inrEmb]⟩
    · exact Or.inr ⟨by simp [inrEmb], by simp [inlEmb]⟩
    · exact False.elim hxy

private lemma isBalancedBipartite_mkBipGraph {N : ℕ} (R : Fin N → Fin N → Prop) :
    IsBalancedBipartite (mkBipGraph R) N :=
  isBalancedBipartite_iff.mpr ⟨_, _, isBipartiteWith_mkBipGraph R,
    by rw [Finset.card_map, Finset.card_fin], by rw [Finset.card_map, Finset.card_fin],
    by simp [Fintype.card_sum]; ring⟩

private lemma mkBipGraph_degree_inl {U V : Type*} [Fintype U] [Fintype V] (R : U → V → Prop)
    [DecidableRel (mkBipGraph R).Adj] (u : U) [DecidablePred (R u)] :
    (mkBipGraph R).degree (.inl u) = (Finset.univ.filter fun v : V ↦ R u v).card := by
  rw [← card_neighborFinset_eq_degree, ← Finset.card_map (inrEmb U V)]
  congr 1; ext w; rw [mem_neighborFinset]
  rcases w with u' | v <;> simp [inrEmb, mkBipGraph]

private lemma mkBipGraph_degree_inr {U V : Type*} [Fintype U] [Fintype V] (R : U → V → Prop)
    [DecidableRel (mkBipGraph R).Adj] (v : V) [DecidablePred (fun u ↦ R u v)] :
    (mkBipGraph R).degree (.inr v) = (Finset.univ.filter fun u : U ↦ R u v).card := by
  rw [← card_neighborFinset_eq_degree, ← Finset.card_map (inlEmb U V)]
  congr 1; ext w; rw [mem_neighborFinset]
  rcases w with u | v' <;> simp [inlEmb, mkBipGraph]

private def mkBipEdgeLabeling {U V κ : Type*} (f : U → V → κ) :
    (completeBipartiteGraph U V).EdgeLabeling κ :=
  EdgeLabeling.mk
    (fun x y h ↦ match x, y, h with
      | .inl u, .inr v, _ => f u v | .inr v, .inl u, _ => f u v
      | .inl _, .inl _, h => (by simp at h) | .inr _, .inr _, h => (by simp at h))
    (fun x y h ↦ by rcases x with u | v <;> rcases y with u' | v' <;> rfl)

private lemma mkBipEdgeLabeling_adj_inl_inr {U V κ : Type*} (f : U → V → κ) (c : κ) (u : U)
    (v : V) : ((mkBipEdgeLabeling f).labelGraph c).Adj (.inl u) (.inr v) ↔ f u v = c := by
  rw [EdgeLabeling.labelGraph_adj]; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by simp, h⟩⟩

private lemma mkBipEdgeLabeling_adj_inr_inl {U V κ : Type*} (f : U → V → κ) (c : κ) (v : V)
    (u : U) : ((mkBipEdgeLabeling f).labelGraph c).Adj (.inr v) (.inl u) ↔ f u v = c := by
  rw [EdgeLabeling.labelGraph_adj]; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by simp, h⟩⟩

private lemma mkBipEdgeLabeling_degree_inl {U V κ : Type*} [Fintype U] [Fintype V]
    [DecidableEq κ] (f : U → V → κ) (c : κ) (u : U)
    [DecidableRel ((mkBipEdgeLabeling f).labelGraph c).Adj] :
    ((mkBipEdgeLabeling f).labelGraph c).degree (.inl u) =
      (Finset.univ.filter fun v : V ↦ f u v = c).card := by
  rw [← card_neighborFinset_eq_degree, ← Finset.card_map (inrEmb U V)]
  congr 1; ext w; rcases w with u' | v
  · simp [mem_neighborFinset, EdgeLabeling.labelGraph_adj, inrEmb]
  · simp [mem_neighborFinset, mkBipEdgeLabeling_adj_inl_inr, inrEmb]

private lemma mkBipEdgeLabeling_degree_inr {U V κ : Type*} [Fintype U] [Fintype V]
    [DecidableEq κ] (f : U → V → κ) (c : κ) (v : V)
    [DecidableRel ((mkBipEdgeLabeling f).labelGraph c).Adj] :
    ((mkBipEdgeLabeling f).labelGraph c).degree (.inr v) =
      (Finset.univ.filter fun u : U ↦ f u v = c).card := by
  rw [← card_neighborFinset_eq_degree, ← Finset.card_map (inlEmb U V)]
  congr 1; ext w; rcases w with u | v'
  · simp [mem_neighborFinset, mkBipEdgeLabeling_adj_inr_inl, inlEmb]
  · simp [mem_neighborFinset, EdgeLabeling.labelGraph_adj, inlEmb]

private lemma isBipartiteWith_labelGraph_completeBipartiteGraph {U V κ : Type*}
    [Fintype U] [Fintype V] (C : (completeBipartiteGraph U V).EdgeLabeling κ) (c : κ) :
    (C.labelGraph c).IsBipartiteWith
      ((Finset.univ.map (inlEmb U V) : Finset (U ⊕ V)) : Set (U ⊕ V))
      ((Finset.univ.map (inrEmb U V) : Finset (U ⊕ V)) : Set (U ⊕ V)) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.coe_map, Finset.coe_map, Set.disjoint_left]
    rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h
  · intro x y hxy
    have h := ((EdgeLabeling.labelGraph_adj x y).mp hxy).1
    rcases x with u | v <;> rcases y with u' | v'
    · simp at h
    · exact Or.inl ⟨by simp [inlEmb], by simp [inrEmb]⟩
    · exact Or.inr ⟨by simp [inrEmb], by simp [inlEmb]⟩
    · simp at h

private lemma sum_degree_left_eq_edgeFinset_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {s t : Finset V} (hbi : G.IsBipartiteWith (s : Set V) (t : Set V)) :
    ∑ x ∈ s, G.degree x = G.edgeFinset.card := by
  have := Classical.decEq V
  have hcross : ∀ {a b : Finset V}, G.IsBipartiteWith (a : Set V) (b : Set V) →
      ∑ x ∈ a, G.degree x = crossEdgeCount G a b := fun hab ↦ by
    rw [crossEdgeCount_def]; refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [← card_neighborFinset_eq_degree, Finset.inter_eq_left.mpr fun y hy ↦ by
      rcases hab.mem_of_adj ((mem_neighborFinset G x y).mp hy) with ⟨_, h⟩ | ⟨h, _⟩
      · exact Finset.mem_coe.mp h
      · exact False.elim (Set.disjoint_left.mp hab.disjoint (Finset.mem_coe.mpr hx) h)]
  have heq : ∑ x ∈ s, G.degree x = ∑ y ∈ t, G.degree y := by
    rw [hcross hbi, hcross hbi.symm, crossEdgeCount_comm]
  have hhand := G.sum_degrees_eq_twice_card_edges
  have hsum_all : ∑ v : V, G.degree v = ∑ x ∈ s, G.degree x + ∑ y ∈ t, G.degree y := by
    rw [← Finset.sum_union (Finset.disjoint_coe.mp hbi.disjoint)]
    refine (Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_).symm
    rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw; rcases hbi.mem_of_adj ((mem_neighborFinset G v w).mp hw) with ⟨h, _⟩ | ⟨h, _⟩
    · exact hv (Finset.mem_union_left _ (Finset.mem_coe.mp h))
    · exact hv (Finset.mem_union_right _ (Finset.mem_coe.mp h))
  omega

private lemma sum_degree_inl_completeBipartiteGraph {U V κ : Type*} [Fintype U] [Fintype V]
    [Fintype κ] (C : (completeBipartiteGraph U V).EdgeLabeling κ) (u : U)
    [∀ c, DecidableRel (C.labelGraph c).Adj] :
    ∑ c : κ, (C.labelGraph c).degree (.inl u) = Fintype.card V := by
  have := Classical.decEq κ
  have hdeg : ∀ c : κ, (C.labelGraph c).degree (.inl u) =
      (Finset.univ.filter fun v : V ↦ C ⟨s(.inl u, .inr v), by simp⟩ = c).card := fun c ↦ by
    rw [← card_neighborFinset_eq_degree, ← Finset.card_map (inrEmb U V)]
    congr 1; ext w; rcases w with u' | v <;>
      simp [mem_neighborFinset, EdgeLabeling.labelGraph_adj, inrEmb]
  simp_rw [hdeg]; rw [Finset.sum_card_fiberwise_eq_card_filter]; simp

private lemma sum_degree_inr_completeBipartiteGraph {U V κ : Type*} [Fintype U] [Fintype V]
    [Fintype κ] (C : (completeBipartiteGraph U V).EdgeLabeling κ) (v : V)
    [∀ c, DecidableRel (C.labelGraph c).Adj] :
    ∑ c : κ, (C.labelGraph c).degree (.inr v) = Fintype.card U := by
  have := Classical.decEq κ
  have hdeg : ∀ c : κ, (C.labelGraph c).degree (.inr v) =
      (Finset.univ.filter fun u : U ↦ C ⟨s(.inr v, .inl u), by simp⟩ = c).card := fun c ↦ by
    rw [← card_neighborFinset_eq_degree, ← Finset.card_map (inlEmb U V)]
    congr 1; ext w; rcases w with u | v' <;>
      simp [mem_neighborFinset, EdgeLabeling.labelGraph_adj, inlEmb]
  simp_rw [hdeg]; rw [Finset.sum_card_fiberwise_eq_card_filter]; simp

private lemma sum_edgeFinset_card_completeBipartiteGraph {U V κ : Type*} [Fintype U] [Fintype V]
    [Fintype κ] (C : (completeBipartiteGraph U V).EdgeLabeling κ)
    [∀ c, DecidableRel (C.labelGraph c).Adj] :
    ∑ c : κ, (C.labelGraph c).edgeFinset.card = Fintype.card U * Fintype.card V := by
  have h1 : ∀ c : κ, (C.labelGraph c).edgeFinset.card =
      ∑ u : U, (C.labelGraph c).degree (.inl u) := fun c ↦ by
    rw [← sum_degree_left_eq_edgeFinset_card
      (isBipartiteWith_labelGraph_completeBipartiteGraph C c), Finset.sum_map]; rfl
  rw [Finset.sum_congr rfl fun c _ ↦ h1 c, Finset.sum_comm,
    Finset.sum_congr rfl fun u _ ↦ sum_degree_inl_completeBipartiteGraph C u]; simp

private lemma not_isEdgeRamsey_of_mkBipEdgeLabeling {U V κ W : Type*} {N r : ℕ} {H : SimpleGraph W}
    (eU : Fin N ≃ U) (eV : Fin N ≃ V) (eκ : κ ≃ Fin r) (f : U → V → κ)
    (hfree : ∀ c : κ, ¬ H ⊑ (mkBipEdgeLabeling f).labelGraph c) :
    ¬ (completeBipartiteGraph (Fin N) (Fin N)).IsEdgeRamsey (fun _ : Fin r ↦ H) := by
  intro hR; let g : Fin N → Fin N → Fin r := fun i j ↦ eκ (f (eU i) (eV j))
  obtain ⟨c, hc⟩ := isEdgeRamsey_iff.mp hR (mkBipEdgeLabeling g)
  let iso : (mkBipEdgeLabeling g).labelGraph c ≃g (mkBipEdgeLabeling f).labelGraph (eκ.symm c) :=
    { toEquiv := Equiv.sumCongr eU eV
      map_rel_iff' := fun {x y} ↦ by
        rcases x with i | j <;> rcases y with i' | j'
        · simp [EdgeLabeling.labelGraph_adj]
        · simp [mkBipEdgeLabeling_adj_inl_inr, g, Equiv.eq_symm_apply]
        · simp [mkBipEdgeLabeling_adj_inr_inl, g, Equiv.eq_symm_apply]
        · simp [EdgeLabeling.labelGraph_adj] }
  exact hfree (eκ.symm c) (hc.trans ⟨iso.toCopy⟩)

private lemma bipartiteRamseyNumber_congr_fin {W : Type*} {r₁ r₂ : ℕ} (h : r₁ = r₂)
    (H : SimpleGraph W) :
    bipartiteRamseyNumber (fun _ : Fin r₁ ↦ H) = bipartiteRamseyNumber (fun _ : Fin r₂ ↦ H) := by
  subst h; rfl

private lemma exists_bounded_sum (cnt n R : ℕ) (hR : R ≤ cnt * n) :
    ∃ d : Fin cnt → ℕ, (∀ i, d i ≤ n) ∧ ∑ i : Fin cnt, d i = R := by
  induction cnt generalizing R with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, by simp at hR ⊢; omega⟩
  | succ k ih =>
    let d0 := min n R
    have hR' : R - d0 ≤ k * n := by have := (by ring : (k + 1) * n = k * n + n); omega
    obtain ⟨d', hd'_le, hd'_sum⟩ := ih (R - d0) hR'
    refine ⟨Fin.cons d0 d', fun i ↦ Fin.cases (min_le_left n R) hd'_le i, ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]
    rw [hd'_sum]; have : d0 ≤ R := min_le_right n R; omega

end PrivateHelpers

/-! ### 1. Decamillis–Song Extremal Theorem and Sharpness -/

section DecamillisSong

/-- In any bipartite graph, containment of a double star `S_{n, m}` is equivalent to the
existence of an edge whose endpoints have degrees at least `n + 1` and `m + 1`. -/
theorem bipartite_doubleStar_isContained_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {s t : Set V} (hbi : G.IsBipartiteWith s t) {n m : ℕ} :
    doubleStar n m ⊑ G ↔ ∃ u v : V, G.Adj u v ∧ n + 1 ≤ G.degree u ∧ m + 1 ≤ G.degree v := by
  have := Classical.decEq V
  rw [doubleStar_isContained_iff_exists_adj_degree_card_union]
  refine ⟨fun ⟨u, v, huv, hdu, hdv, _⟩ ↦ ⟨u, v, huv, hdu, hdv⟩,
    fun ⟨u, v, huv, hdu, hdv⟩ ↦ ⟨u, v, huv, hdu, hdv, ?_⟩⟩
  have hdisj : Disjoint (G.neighborFinset u) (G.neighborFinset v) :=
    Finset.disjoint_left.mpr fun w hwu hwv ↦ by
      have hd := Set.disjoint_left.mp hbi.disjoint
      rcases hbi.mem_of_adj huv with ⟨hus, hvt⟩ | ⟨hut, hvs⟩ <;>
        rcases hbi.mem_of_adj ((mem_neighborFinset G u w).mp hwu) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases hbi.mem_of_adj ((mem_neighborFinset G v w).mp hwv) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        first
          | exact hd hus h1 | exact hd h1 hut | exact hd h3 hvt
          | exact hd hvs h3 | exact hd h4 h2 | exact hd h2 h4
  rw [Finset.card_union_of_disjoint hdisj, card_neighborFinset_eq_degree,
    card_neighborFinset_eq_degree]; omega

private lemma thm_DS_arith {N n m a₁ a₂ a₃ b₁ b₂ b₃ : ℕ} (hmn : m ≤ n) (hN : 3 * n + 1 ≤ N)
    (ha : a₁ + a₂ + a₃ = N) (hb : b₁ + b₂ + b₃ = N)
    (ha1 : 1 ≤ a₁) (hb1 : 1 ≤ b₁) (ha3 : n + 1 ≤ a₃) (hb3 : n + 1 ≤ b₃) :
    min a₁ m * b₃ + n * a₂ + m * a₃ + (min b₁ m * a₃ + n * b₂ + m * b₃) ≤
      2 * max (n * N) (2 * m * (N - m)) := by
  by_cases h2m : 2 * m ≤ n
  · have h1 := Nat.mul_le_mul_right b₃ (min_le_right a₁ m)
    have h2 := Nat.mul_le_mul_right a₃ (min_le_right b₁ m)
    have h3 := Nat.mul_le_mul_right a₃ h2m; have h4 := Nat.mul_le_mul_right b₃ h2m
    have h5 : n * (a₂ + a₃) ≤ n * N := Nat.mul_le_mul_left n (by omega)
    have h6 : n * (b₂ + b₃) ≤ n * N := Nat.mul_le_mul_left n (by omega)
    exact (show _ ≤ 2 * (n * N) by linarith).trans (Nat.mul_le_mul_left 2 (le_max_left _ _))
  · push Not at h2m
    set x := min a₁ m; set y := min b₁ m
    have hxm : x ≤ m := min_le_right _ _; have hym : y ≤ m := min_le_right _ _
    have hxa : x ≤ a₁ := min_le_left _ _; have hyb : y ≤ b₁ := min_le_left _ _
    have hx1 : 1 ≤ x := le_min ha1 (by omega); have hy1 : 1 ≤ y := le_min hb1 (by omega)
    have hmN : m ≤ N := by omega
    zify [hmN] at hmn hN ha hb ha1 hb1 ha3 hb3 h2m hxm hym hxa hyb hx1 hy1 ⊢
    set N' : ℤ := (N : ℤ); set n' : ℤ := (n : ℤ); set m' : ℤ := (m : ℤ)
    set x' : ℤ := (x : ℤ); set y' : ℤ := (y : ℤ)
    have hn0 : (0 : ℤ) ≤ n' := by omega
    have hside1 : ∀ c₁ c₂ c₃ u v : ℤ, c₁ + c₂ + c₃ = N' → 0 ≤ c₂ → u ≤ c₁ → 0 ≤ m' + v →
        n' ≤ m' + v → (m' + v) * c₃ + n' * c₂ ≤ (m' + v) * (N' - u) :=
      fun _ _ _ _ _ hc hc2 hu hmv hnv ↦ by nlinarith only [hc, hc2, hu, hmv, hnv]
    have hside2 : ∀ c₁ c₂ c₃ u v : ℤ, c₁ + c₂ + c₃ = N' → u ≤ c₁ → n' + 1 ≤ c₃ →
        m' + v < n' → (m' + v) * c₃ + n' * c₂ ≤ n' * (N' - u) - (n' - m' - v) * (n' + 1) :=
      fun _ _ _ _ _ hc hu hc3 hvn ↦ by nlinarith only [hc, hu, hc3, hvn, hn0]
    have hmix : ∀ u v : ℤ, 1 ≤ u → u ≤ m' → 1 ≤ v → v ≤ m' →
        (m' + v) * (N' - u) + (n' * (N' - v) - (n' - m' - u) * (n' + 1)) ≤
          2 * (2 * m' * (N' - m')) :=
      fun _ _ hu1 hum hv1 hvm ↦ by nlinarith only [hu1, hum, hv1, hvm, hmn, hN, h2m]
    rw [show x' * b₃ + n' * a₂ + m' * a₃ + (y' * a₃ + n' * b₂ + m' * b₃) =
      ((m' + y') * a₃ + n' * a₂) + ((m' + x') * b₃ + n' * b₂) by ring]
    by_cases hny : n' ≤ m' + y' <;> by_cases hnx : n' ≤ m' + x'
    · have hAB := add_le_add (hside1 _ _ _ x' y' ha (by omega) hxa (by omega) hny)
        (hside1 _ _ _ y' x' hb (by omega) hyb (by omega) hnx)
      exact (show _ ≤ 2 * (2 * m' * (N' - m')) by nlinarith only [hAB, hxm, hym, hN, hmn]).trans
        (by gcongr; exact le_max_right _ _)
    · push Not at hnx
      have hAB := add_le_add (hside1 _ _ _ x' y' ha (by omega) hxa (by omega) hny)
        (hside2 _ _ _ y' x' hb hyb hb3 hnx)
      exact (hAB.trans (hmix x' y' hx1 hxm hy1 hym)).trans (by gcongr; exact le_max_right _ _)
    · push Not at hny
      have hAB := add_le_add (hside2 _ _ _ x' y' ha hxa ha3 hny)
        (hside1 _ _ _ y' x' hb (by omega) hyb (by omega) hnx)
      have hm := hmix y' x' hy1 hym hx1 hxm
      exact (show _ ≤ 2 * (2 * m' * (N' - m')) by linarith).trans
        (by gcongr; exact le_max_right _ _)
    · push Not at hny hnx
      have hAB := add_le_add (hside2 _ _ _ x' y' ha hxa ha3 hny)
        (hside2 _ _ _ y' x' hb hyb hb3 hnx)
      exact (show _ ≤ 2 * (n' * N') by nlinarith only [hAB, hx1, hy1, hny, hnx, hn0]).trans
        (by gcongr; exact le_max_left _ _)

private lemma thm_DS_side_bound {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {s t : Finset V} (hbi : G.IsBipartiteWith (s : Set V) (t : Set V)) {N n m : ℕ}
    (hs : s.card = N) (hmn : m ≤ n) (hE : n * N < G.edgeFinset.card)
    (hfree : ¬ (doubleStar n m ⊑ G)) :
    let X₁ := s.filter fun x ↦ n + 1 ≤ G.degree x
    let X₂ := s.filter fun x ↦ m + 1 ≤ G.degree x ∧ G.degree x ≤ n
    let X₃ := s.filter fun x ↦ G.degree x ≤ m
    let Y₃ := t.filter fun y ↦ G.degree y ≤ m
    X₁.card + X₂.card + X₃.card = N ∧ 1 ≤ X₁.card ∧ n + 1 ≤ Y₃.card ∧
      G.edgeFinset.card ≤ min X₁.card m * Y₃.card + n * X₂.card + m * X₃.card := by
  have := Classical.decEq V
  intro X₁ X₂ X₃ Y₃
  have hsum_s := sum_degree_left_eq_edgeFinset_card hbi
  have h12 : Disjoint X₁ X₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have h13 : Disjoint X₁ X₃ := Finset.disjoint_filter.mpr fun _ _ h1 h3 ↦ by omega
  have h23 : Disjoint X₂ X₃ := Finset.disjoint_filter.mpr fun _ _ h2 h3 ↦ by omega
  have hunion : X₁ ∪ X₂ ∪ X₃ = s := by
    ext x; simp only [X₁, X₂, X₃, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ by rcases h with ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h, fun hx ↦ ?_⟩
    by_cases h1 : n + 1 ≤ G.degree x
    · exact Or.inl (Or.inl ⟨hx, h1⟩)
    · by_cases h2 : G.degree x ≤ m
      · exact Or.inr ⟨hx, h2⟩
      · exact Or.inl (Or.inr ⟨hx, by omega, by omega⟩)
  have hpart : X₁.card + X₂.card + X₃.card = N := by
    rw [← Finset.card_union_of_disjoint h12,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩), hunion, hs]
  have hX1_pos : 1 ≤ X₁.card := by
    by_contra h0
    have hle : ∀ x ∈ s, G.degree x ≤ n := fun x hx ↦ by
      by_contra hgt
      have hpos : 0 < X₁.card := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, by omega⟩⟩
      omega
    have : G.edgeFinset.card ≤ n * N := hsum_s.symm.le.trans
      ((Finset.sum_le_sum hle).trans (by rw [Finset.sum_const, hs, smul_eq_mul, mul_comm]))
    omega
  have hN_X1 : ∀ x ∈ X₁, G.neighborFinset x ⊆ Y₃ := fun x hx y hy ↦ by
    have ⟨hxs, hdx⟩ := Finset.mem_filter.mp hx
    have hxy := (mem_neighborFinset G x y).mp hy
    have hyt : y ∈ t := by
      rcases hbi.mem_of_adj hxy with ⟨_, hyt⟩ | ⟨hxt, _⟩
      · exact Finset.mem_coe.mp hyt
      · exact False.elim (Set.disjoint_left.mp hbi.disjoint (Finset.mem_coe.mpr hxs) hxt)
    refine Finset.mem_filter.mpr ⟨hyt, ?_⟩
    by_contra hdy
    exact hfree ((bipartite_doubleStar_isContained_iff hbi).mpr ⟨x, y, hxy, hdx, by omega⟩)
  have hY3_ge : n + 1 ≤ Y₃.card := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < X₁.card)
    exact ((card_neighborFinset_eq_degree G x).symm ▸ (Finset.mem_filter.mp hx).2).trans
      (Finset.card_le_card (hN_X1 x hx))
  have hsplit : G.edgeFinset.card =
      ∑ x ∈ X₁, G.degree x + ∑ x ∈ X₂, G.degree x + ∑ x ∈ X₃, G.degree x := by
    rw [← hsum_s, ← hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
      Finset.sum_union h12]
  have hX1_le1 : ∑ x ∈ X₁, G.degree x ≤ X₁.card * Y₃.card :=
    (Finset.sum_le_sum (g := fun _ ↦ Y₃.card) fun x hx ↦ by
      rw [← card_neighborFinset_eq_degree]; exact Finset.card_le_card (hN_X1 x hx)).trans
      (by rw [Finset.sum_const, smul_eq_mul])
  have hX1_le2 : ∑ x ∈ X₁, G.degree x ≤ m * Y₃.card := by
    have hX1_eq : ∑ x ∈ X₁, G.degree x = crossEdgeCount G X₁ Y₃ := by
      rw [crossEdgeCount_def]
      exact Finset.sum_congr rfl fun x hx ↦ by
        rw [← card_neighborFinset_eq_degree, Finset.inter_eq_left.mpr (hN_X1 x hx)]
    exact (hX1_eq ▸ crossEdgeCount_le_sum_degree_right G X₁ Y₃).trans
      ((Finset.sum_le_sum fun y hy ↦ (Finset.mem_filter.mp hy).2).trans
        (by rw [Finset.sum_const, smul_eq_mul, mul_comm]))
  have hX1_le : ∑ x ∈ X₁, G.degree x ≤ min X₁.card m * Y₃.card := by
    rcases le_total X₁.card m with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  have hX2_le : ∑ x ∈ X₂, G.degree x ≤ n * X₂.card :=
    (Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.mp hx).2.2).trans
      (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
  have hX3_le : ∑ x ∈ X₃, G.degree x ≤ m * X₃.card :=
    (Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.mp hx).2).trans
      (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
  exact ⟨hpart, hX1_pos, hY3_ge, by omega⟩

/-- Decamillis–Song bipartite extremal theorem for double stars: every balanced bipartite graph
with parts of size `N ≥ 3n + 1` and strictly more than `max (n * N) (2 * m * (N - m))` edges
contains `S_{n, m}` whenever `m ≤ n`. -/
theorem thm_DS {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {s t : Finset V} (hbi : G.IsBipartiteWith (s : Set V) (t : Set V)) {N n m : ℕ}
    (hs : s.card = N) (ht : t.card = N) (hmn : m ≤ n) (hN : 3 * n + 1 ≤ N)
    (hE : max (n * N) (2 * m * (N - m)) < G.edgeFinset.card) :
    doubleStar n m ⊑ G := by
  by_contra hfree
  have hEn : n * N < G.edgeFinset.card := lt_of_le_of_lt (le_max_left _ _) hE
  obtain ⟨hXp, hX1, hY3, hbx⟩ := thm_DS_side_bound hbi hs hmn hEn hfree
  obtain ⟨hYp, hY1, hX3, hby⟩ := thm_DS_side_bound hbi.symm ht hmn hEn hfree
  have harith := thm_DS_arith hmn hN hXp hYp hX1 hY1 hX3 hY3; omega

/-- Wrapper of `thm_DS` for graphs satisfying `IsBalancedBipartite G N`. -/
theorem thm_DS_isBalancedBipartite {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {N n m : ℕ}
    (hbal : IsBalancedBipartite G N) (hmn : m ≤ n) (hN : 3 * n + 1 ≤ N)
    (hE : max (n * N) (2 * m * (N - m)) < G.edgeFinset.card) :
    doubleStar n m ⊑ G := by
  rcases isBalancedBipartite_iff.mp hbal with ⟨s, t, hbi, hs, ht, _⟩
  exact thm_DS hbi hs ht hmn hN hE

/-- Sharpness construction for the `n * N` regime of `thm_DS`: a balanced `n`-regular bipartite
graph on `2 * N` vertices has `n * N` edges and avoids `S_{n, m}` for every `m : ℕ`. -/
theorem thm_DS_sharp_regular (N n m : ℕ) (hn : n ≤ N) :
    ∃ G : SimpleGraph (Fin N ⊕ Fin N),
      IsBalancedBipartite G N ∧ (∀ [DecidableRel G.Adj], G.edgeFinset.card = n * N) ∧
        ¬ (doubleStar n m ⊑ G) := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · obtain rfl : n = 0 := by omega
    refine ⟨mkBipGraph (fun _ _ ↦ False), isBalancedBipartite_mkBipGraph _, ?_, ?_⟩
    · intro _; rw [← sum_degree_left_eq_edgeFinset_card (isBipartiteWith_mkBipGraph _)]; simp
    · classical
      intro hsub
      obtain ⟨u, _⟩ := (bipartite_doubleStar_isContained_iff (isBipartiteWith_mkBipGraph _)).mp hsub
      exact u.elim Fin.elim0 Fin.elim0
  · have : NeZero N := ⟨by omega⟩
    let R : Fin N → Fin N → Prop := fun i j ↦ ((j.1 : ZMod N) - (i.1 : ZMod N)).val < n
    have hzmod_card : ∀ (a : ZMod N) (sign : Bool),
        (Finset.univ.filter fun j : Fin N ↦
          (if sign then (j.1 : ZMod N) - a else a - (j.1 : ZMod N)).val < n).card = n := by
      intro a sign
      let emb : Fin n → Fin N := fun k ↦
        ⟨(if sign then a + (k.1 : ZMod N) else a - (k.1 : ZMod N)).val, ZMod.val_lt _⟩
      have hinj : Function.Injective emb := fun k₁ k₂ h ↦ by
        have h2 := ZMod.val_injective N (congrArg Fin.val h)
        have h3 : (k₁.1 : ZMod N) = (k₂.1 : ZMod N) := by
          cases sign <;> simp only [Bool.false_eq_true, ↓reduceIte] at h2
          · simpa using congrArg (fun z ↦ a - z) h2
          · exact add_left_cancel h2
        have h4 : k₁.1 % N = k₂.1 % N := by simpa [ZMod.val_natCast] using congrArg ZMod.val h3
        rw [Nat.mod_eq_of_lt (lt_of_lt_of_le k₁.2 hn),
          Nat.mod_eq_of_lt (lt_of_lt_of_le k₂.2 hn)] at h4
        exact Fin.ext h4
      have hset : (Finset.univ.filter fun j : Fin N ↦
          (if sign then (j.1 : ZMod N) - a else a - (j.1 : ZMod N)).val < n) =
          Finset.univ.image emb := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
        refine ⟨fun hlt ↦ ⟨⟨_, hlt⟩, Fin.ext (by
            cases sign <;> simp [ZMod.val_natCast, Nat.mod_eq_of_lt j.2])⟩,
          fun ⟨k, hk⟩ ↦ by
            rw [← hk]; cases sign <;>
              simp [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le k.2 hn), k.2]⟩
      rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hdeg_inl : ∀ [DecidableRel (mkBipGraph R).Adj] (i : Fin N),
        (mkBipGraph R).degree (.inl i) = n := fun i ↦ by
      rw [mkBipGraph_degree_inl]; simpa [R] using hzmod_card (i.1 : ZMod N) true
    have hdeg_inr : ∀ [DecidableRel (mkBipGraph R).Adj] (j : Fin N),
        (mkBipGraph R).degree (.inr j) = n := fun j ↦ by
      rw [mkBipGraph_degree_inr]; simpa [R] using hzmod_card (j.1 : ZMod N) false
    refine ⟨mkBipGraph R, isBalancedBipartite_mkBipGraph R, ?_, ?_⟩
    · intro _
      rw [← sum_degree_left_eq_edgeFinset_card (isBipartiteWith_mkBipGraph R), Finset.sum_map]
      exact (Finset.sum_congr rfl fun i _ ↦ hdeg_inl i).trans (by simp [mul_comm])
    · classical
      intro hsub
      obtain ⟨u, _, _, hdu, _⟩ :=
        (bipartite_doubleStar_isContained_iff (isBipartiteWith_mkBipGraph R)).mp hsub
      rcases u with i | j
      · rw [hdeg_inl] at hdu; omega
      · rw [hdeg_inr] at hdu; omega

/-- Sharpness construction for the `2 * m * (N - m)` regime of `thm_DS`: the split bipartite
graph connecting an `m`-set on each side to the complementary `(N - m)`-set on the opposite side
has `2 * m * (N - m)` edges and avoids `S_{n, m}` whenever `m ≤ n` and `m ≤ N`. -/
theorem thm_DS_sharp_split (N n m : ℕ) (hm : m ≤ n) (hmN : m ≤ N) :
    ∃ G : SimpleGraph (Fin N ⊕ Fin N),
      IsBalancedBipartite G N ∧ (∀ [DecidableRel G.Adj], G.edgeFinset.card = 2 * m * (N - m)) ∧
        ¬ (doubleStar n m ⊑ G) := by
  let R : Fin N → Fin N → Prop := fun i j ↦ (i.1 < m ∧ m ≤ j.1) ∨ (m ≤ i.1 ∧ j.1 < m)
  have hcard_lt : (Finset.univ.filter fun j : Fin N ↦ j.1 < m).card = m := by
    let emb : Fin m → Fin N := fun k ↦ ⟨k.1, lt_of_lt_of_le k.2 hmN⟩
    have hset : (Finset.univ.filter fun j : Fin N ↦ j.1 < m) = Finset.univ.image emb := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
      exact ⟨fun h ↦ ⟨⟨j.1, h⟩, Fin.ext rfl⟩, fun ⟨k, hk⟩ ↦ by rw [← hk]; exact k.2⟩
    rw [hset, Finset.card_image_of_injective _ (fun _ _ h ↦
      Fin.ext (by simpa [emb] using congrArg (Fin.val : Fin N → ℕ) h)), Finset.card_fin]
  have hcard_ge : (Finset.univ.filter fun j : Fin N ↦ m ≤ j.1).card = N - m := by
    have htot := congrArg Finset.card (show (Finset.univ.filter fun j : Fin N ↦ j.1 < m) ∪
        (Finset.univ.filter fun j : Fin N ↦ m ≤ j.1) = Finset.univ by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ ↦ trivial, fun _ ↦ lt_or_ge j.1 m⟩)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega),
      hcard_lt, Finset.card_univ, Fintype.card_fin] at htot; omega
  have hdeg_inl : ∀ [DecidableRel (mkBipGraph R).Adj] (i : Fin N),
      (mkBipGraph R).degree (.inl i) = if i.1 < m then N - m else m := fun i ↦ by
    rw [mkBipGraph_degree_inl]; split_ifs with hi
    · rw [show (Finset.univ.filter fun j : Fin N ↦ R i j) =
          Finset.univ.filter (fun j : Fin N ↦ m ≤ j.1) by
        ext j; simp [R, hi, not_le.mpr hi], hcard_ge]
    · have hge : m ≤ i.1 := Nat.le_of_not_lt hi
      rw [show (Finset.univ.filter fun j : Fin N ↦ R i j) =
        Finset.univ.filter (fun j : Fin N ↦ j.1 < m) by ext j; simp [R, hi, hge], hcard_lt]
  have hdeg_inr : ∀ [DecidableRel (mkBipGraph R).Adj] (j : Fin N),
      (mkBipGraph R).degree (.inr j) = (mkBipGraph R).degree (.inl j) := fun j ↦ by
    rw [mkBipGraph_degree_inr, mkBipGraph_degree_inl]
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, R]; tauto
  refine ⟨mkBipGraph R, isBalancedBipartite_mkBipGraph R, ?_, ?_⟩
  · intro _
    rw [← sum_degree_left_eq_edgeFinset_card (isBipartiteWith_mkBipGraph R), Finset.sum_map]
    refine (Finset.sum_congr rfl fun i _ ↦ hdeg_inl i).trans ?_
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcard_lt,
      show (Finset.univ.filter fun i : Fin N ↦ ¬ i.1 < m) =
        Finset.univ.filter (fun i : Fin N ↦ m ≤ i.1) by ext i; simp [not_lt],
      hcard_ge, smul_eq_mul, smul_eq_mul]; ring
  · classical
    intro hsub
    obtain ⟨u, v, huv, hdu, hdv⟩ :=
      (bipartite_doubleStar_isContained_iff (isBipartiteWith_mkBipGraph R)).mp hsub
    have hlow : ∀ i j : Fin N, R i j →
        ¬ (m + 1 ≤ (mkBipGraph R).degree (.inl i) ∧ m + 1 ≤ (mkBipGraph R).degree (.inr j)) :=
      fun i j hR ⟨hi, hj⟩ ↦ by
        rw [hdeg_inr, hdeg_inl] at hj; rw [hdeg_inl] at hi
        rcases hR with ⟨_, h2⟩ | ⟨h1, _⟩
        · simp [not_lt.mpr h2] at hj
        · simp [not_lt.mpr h1] at hi
    rcases u with i | j <;> rcases v with i' | j'
    · exact False.elim huv
    · exact hlow i j' huv ⟨by omega, hdv⟩
    · exact hlow i' j huv ⟨by omega, by omega⟩
    · exact False.elim huv

end DecamillisSong

/-! ### 2. Tight Lower Bound and Two-Color Upper Bound -/

section TightLowerAndTwoColor

/-- Proper `r`-edge-coloring of `K_{r, r}` blown up by `n` yields `R_r^{bip}(S_{n, m}) ≥ rn + 1`
for all `r ≥ 1` and `n, m : ℕ`. -/
theorem cor_DS_tight_lower (r n m : ℕ) (hr : 1 ≤ r) :
    ((r * n + 1 : ℕ) : ℕ∞) ≤ bipartiteRamseyNumber (fun _ : Fin r ↦ doubleStar n m) := by
  refine one_add_le_bipartiteRamseyNumber_of_not_isEdgeRamsey fun hpos ↦ ?_
  have hn : 1 ≤ n := by
    by_contra h0
    obtain rfl : n = 0 := by omega
    omega
  have : NeZero r := ⟨by omega⟩
  let f : Fin (r * n) → Fin (r * n) → ZMod r := fun i j ↦ (i.1 / n : ZMod r) + (j.1 / n : ZMod r)
  refine not_isEdgeRamsey_of_mkBipEdgeLabeling (Equiv.refl _) (Equiv.refl _)
    (ZMod.finEquiv r).symm.toEquiv f fun c hsub ↦ ?_
  classical
  obtain ⟨u, _, _, hdu, _⟩ := (bipartite_doubleStar_isContained_iff
    (isBipartiteWith_labelGraph_completeBipartiteGraph (mkBipEdgeLabeling f) c)).mp hsub
  have hdeg_le : ∀ a : Fin (r * n),
      (Finset.univ.filter fun b : Fin (r * n) ↦ f a b = c).card ≤ n := fun a ↦ by
    let target : ℕ := (c - (a.1 / n : ZMod r)).val
    have hsub_img : (Finset.univ.filter fun b : Fin (r * n) ↦ f a b = c).image Fin.val ⊆
        Finset.univ.image (fun q : Fin n ↦ target * n + q.1) := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
      have hb_lt : b.1 / n < r := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq b.2 (mul_comm r n))
      have hb_eq : b.1 / n = target := by
        have h1 : (b.1 / n : ZMod r) = c - (a.1 / n : ZMod r) :=
          eq_sub_of_add_eq' (Finset.mem_filter.mp hb).2
        simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hb_lt, target] using congrArg ZMod.val h1
      refine Finset.mem_image.mpr ⟨⟨b.1 % n, Nat.mod_lt _ hn⟩, Finset.mem_univ _, ?_⟩
      have := Nat.div_add_mod b.1 n; rw [hb_eq, mul_comm] at this; exact this
    exact (Finset.card_image_of_injective _ Fin.val_injective).symm.trans_le
      ((Finset.card_le_card hsub_img).trans (Finset.card_image_le.trans (by rw [Finset.card_fin])))
  rcases u with i | j
  · rw [mkBipEdgeLabeling_degree_inl] at hdu; have := hdeg_le i; omega
  · rw [mkBipEdgeLabeling_degree_inr, show (Finset.univ.filter fun i : Fin (r * n) ↦ f i j = c) =
      Finset.univ.filter fun i : Fin (r * n) ↦ f j i = c by ext i; simp [f, add_comm]] at hdu
    have := hdeg_le j; omega

/-- Self-contained two-color bipartite upper bound: `R_2^{bip}(S_{n, n}) ≤ 2n + 1`. -/
theorem bipartiteRamseyNumber_two_doubleStar_le (n : ℕ) :
    bipartiteRamseyNumber (fun _ : Fin 2 ↦ doubleStar n n) ≤ ((2 * n + 1 : ℕ) : ℕ∞) := by
  classical
  rw [bipartiteRamseyNumber_le_coe_iff (by omega), isEdgeRamsey_iff]
  intro C; by_contra hnone
  have hfree : ∀ c : Fin 2, ¬ (doubleStar n n ⊑ C.labelGraph c) := fun c hc ↦ hnone ⟨c, hc⟩
  have hdx : ∀ x : Fin (2 * n + 1), (C.labelGraph 0).degree (.inl x) +
      (C.labelGraph 1).degree (.inl x) = 2 * n + 1 := fun x ↦ by
    simpa [Fin.sum_univ_two] using sum_degree_inl_completeBipartiteGraph C x
  have hdy : ∀ y : Fin (2 * n + 1), (C.labelGraph 0).degree (.inr y) +
      (C.labelGraph 1).degree (.inr y) = 2 * n + 1 := fun y ↦ by
    simpa [Fin.sum_univ_two] using sum_degree_inr_completeBipartiteGraph C y
  let X (c : Fin 2) :=
    Finset.univ.filter fun x : Fin (2 * n + 1) ↦ n + 1 ≤ (C.labelGraph c).degree (.inl x)
  let Y (c : Fin 2) :=
    Finset.univ.filter fun y : Fin (2 * n + 1) ↦ n + 1 ≤ (C.labelGraph c).degree (.inr y)
  have hY_card : (Y 0).card + (Y 1).card = 2 * n + 1 := by
    have hd : Disjoint (Y 0) (Y 1) :=
      Finset.disjoint_filter.mpr fun y _ h0 h1 ↦ by have := hdy y; omega
    have hu : Y 0 ∪ Y 1 = Finset.univ := by
      ext y; simp only [Y, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have := hdy y; exact ⟨fun _ ↦ trivial, fun _ ↦ by omega⟩
    rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_fin]
  have hno : ∀ (c : Fin 2) (x y : Fin (2 * n + 1)), (C.labelGraph c).Adj (.inl x) (.inr y) →
      x ∈ X c → y ∈ Y c → False := fun c x y hadj hx hy ↦
    hfree c ((bipartite_doubleStar_isContained_iff
      (isBipartiteWith_labelGraph_completeBipartiteGraph C c)).mpr
      ⟨.inl x, .inr y, hadj, (Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2⟩)
  have hX_imp : ∀ (c c' : Fin 2), c ≠ c' → (X c).Nonempty → n + 1 ≤ (Y c').card := by
    intro c c' hne ⟨x, hx⟩
    have hsub : (C.labelGraph c).neighborFinset (.inl x) ⊆
        (Y c').map (inrEmb (Fin (2 * n + 1)) (Fin (2 * n + 1))) := fun w hw ↦ by
      have hadj := (mem_neighborFinset _ _ _).mp hw
      rcases w with x' | y
      · exact False.elim (by simp [EdgeLabeling.labelGraph_adj] at hadj)
      · refine Finset.mem_map.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        have hny : ¬ (n + 1 ≤ (C.labelGraph c).degree (.inr y)) :=
          fun h ↦ hno c x y hadj hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have := hdy y
        fin_cases c <;> fin_cases c' <;> first | exact absurd rfl hne | (dsimp at hny ⊢; omega)
    have hle := Finset.card_le_card hsub
    rw [card_neighborFinset_eq_degree, Finset.card_map] at hle
    exact (Finset.mem_filter.mp hx).2.trans hle
  have hcontra : ∀ (c c' : Fin 2), c ≠ c' → X c = ∅ → False := by
    intro c c' hne hXce
    have hallX : ∀ x : Fin (2 * n + 1), x ∈ X c' := fun x ↦ by
      have hnx : ¬ (n + 1 ≤ (C.labelGraph c).degree (.inl x)) := fun h ↦ by
        have hx : x ∈ X c := Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩
        rw [hXce] at hx; exact absurd hx (by simp)
      have := hdx x; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      fin_cases c <;> fin_cases c' <;> first | exact absurd rfl hne | (dsimp at hnx ⊢; omega)
    have hallY : ∀ y : Fin (2 * n + 1), y ∈ Y c := fun y ↦ by
      by_contra hny
      have hyc' : y ∈ Y c' := by
        have := hdy y; simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hny ⊢
        fin_cases c <;> fin_cases c' <;> first | exact absurd rfl hne | (dsimp at hny ⊢; omega)
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by
        rw [card_neighborFinset_eq_degree]; have := (Finset.mem_filter.mp hyc').2; omega :
        0 < ((C.labelGraph c').neighborFinset (.inr y)).card)
      have hadj := (mem_neighborFinset _ _ _).mp hw
      rcases w with x | y'
      · exact hno c' x y hadj.symm (hallX x) hyc'
      · exact False.elim (by simp [EdgeLabeling.labelGraph_adj] at hadj)
    have hge_c' : (2 * n + 1) * (n + 1) ≤ (C.labelGraph c').edgeFinset.card := by
      rw [← sum_degree_left_eq_edgeFinset_card
        (isBipartiteWith_labelGraph_completeBipartiteGraph C c'), Finset.sum_map]
      exact (by simp : (2 * n + 1) * (n + 1) = ∑ _ : Fin (2 * n + 1), (n + 1)).trans_le
        (Finset.sum_le_sum fun x _ ↦ (Finset.mem_filter.mp (hallX x)).2)
    have hge_c : (2 * n + 1) * (n + 1) ≤ (C.labelGraph c).edgeFinset.card := by
      rw [← sum_degree_left_eq_edgeFinset_card
        (isBipartiteWith_labelGraph_completeBipartiteGraph C c).symm, Finset.sum_map]
      exact (by simp : (2 * n + 1) * (n + 1) = ∑ _ : Fin (2 * n + 1), (n + 1)).trans_le
        (Finset.sum_le_sum fun y _ ↦ (Finset.mem_filter.mp (hallY y)).2)
    have htot := sum_edgeFinset_card_completeBipartiteGraph C
    rw [Fin.sum_univ_two, Fintype.card_fin] at htot
    have hlt : (2 * n + 1) * (2 * n + 1) < 2 * ((2 * n + 1) * (n + 1)) := by nlinarith
    fin_cases c <;> fin_cases c' <;> first | exact absurd rfl hne | (dsimp at hge_c hge_c'; omega)
  rcases (X 0).eq_empty_or_nonempty with h0e | h0ne
  · exact hcontra 0 1 (by decide) h0e
  · rcases (X 1).eq_empty_or_nonempty with h1e | h1ne
    · exact hcontra 1 0 (by decide) h1e
    · have h0 := hX_imp 0 1 (by decide) h0ne; have h1 := hX_imp 1 0 (by decide) h1ne; omega

end TightLowerAndTwoColor

/-! ### 3. Corollary 1.8 (`cor:DS`): Part (i), Disproof & Repair of Part (ii), Asymptotic -/

section CorollaryDS

private lemma bipartite_doubleStar_of_avg_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s t : Set V} (hbi : G.IsBipartiteWith s t)
    {n m : ℕ} (h2m : 2 * m ≤ n) (havg : n * Fintype.card V < 2 * G.edgeFinset.card) :
    doubleStar n m ⊑ G := by
  have := Classical.decEq V
  let P : Finset V → Prop := fun A ↦ n * A.card < ∑ u ∈ A, (G.neighborFinset u ∩ A).card
  have hP_univ : P Finset.univ := by
    simpa only [P, Finset.card_univ, Finset.inter_univ, card_neighborFinset_eq_degree,
      G.sum_degrees_eq_twice_card_edges] using havg
  obtain ⟨A, hA_mem, hA_min⟩ := Finset.exists_min_image
    (Finset.univ.filter fun A : Finset V ↦ P A) Finset.card
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP_univ⟩⟩
  have hPA : P A := (Finset.mem_filter.mp hA_mem).2
  have hmindeg : ∀ v ∈ A, m + 1 ≤ (G.neighborFinset v ∩ A).card := fun v hv ↦ by
    by_contra hle; let A' := A.erase v
    have hcard_A' : A'.card + 1 = A.card := Finset.card_erase_add_one hv
    have hsum_drop : ∑ u ∈ A, (G.neighborFinset u ∩ A).card =
        ∑ u ∈ A', (G.neighborFinset u ∩ A').card + 2 * (G.neighborFinset v ∩ A).card := by
      have h1 : ∑ u ∈ A, (G.neighborFinset u ∩ A).card =
          (G.neighborFinset v ∩ A).card + ∑ u ∈ A', (G.neighborFinset u ∩ A).card :=
        (Finset.add_sum_erase A (fun u ↦ (G.neighborFinset u ∩ A).card) hv).symm
      have hstep : ∀ u ∈ A', (G.neighborFinset u ∩ A).card =
          (G.neighborFinset u ∩ A').card + if G.Adj v u then 1 else 0 := fun u _ ↦ by
        split_ifs with hadj
        · rw [show G.neighborFinset u ∩ A' = (G.neighborFinset u ∩ A).erase v by
            ext w; simp [A', Finset.mem_inter, Finset.mem_erase, and_left_comm],
            Finset.card_erase_add_one
              (Finset.mem_inter.mpr ⟨(mem_neighborFinset G u v).mpr hadj.symm, hv⟩)]
        · rw [add_zero]; congr 1; ext w
          simp only [A', Finset.mem_inter, Finset.mem_erase, mem_neighborFinset]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun hEq ↦ hadj (hEq ▸ h1.symm), h2⟩,
            fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
      have h2 : ∑ u ∈ A', (G.neighborFinset u ∩ A).card =
          ∑ u ∈ A', (G.neighborFinset u ∩ A').card + (G.neighborFinset v ∩ A).card := by
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]; congr 1
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
        congr 1; ext u
        simp only [A', Finset.mem_filter, Finset.mem_erase, Finset.mem_inter, mem_neighborFinset]
        exact ⟨fun ⟨⟨_, hA⟩, hvu⟩ ↦ ⟨hvu, hA⟩, fun ⟨hvu, hA⟩ ↦ ⟨⟨hvu.ne', hA⟩, hvu⟩⟩
      omega
    have hPA' : P A' := by
      dsimp only [P] at hPA ⊢
      have : n * A.card = n * A'.card + n := by rw [← hcard_A', mul_add, mul_one]
      omega
    have := hA_min A' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPA'⟩); omega
  have hex_u : ∃ u ∈ A, n + 1 ≤ (G.neighborFinset u ∩ A).card := by
    by_contra hall; push Not at hall
    have hle : ∑ u ∈ A, (G.neighborFinset u ∩ A).card ≤ n * A.card :=
      (Finset.sum_le_sum fun u hu ↦ Nat.le_of_lt_succ (hall u hu)).trans
        (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
    dsimp only [P] at hPA; omega
  obtain ⟨u, _, hduA⟩ := hex_u
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u ∩ A).card)
  refine (bipartite_doubleStar_isContained_iff hbi).mpr
    ⟨u, v, (mem_neighborFinset G u v).mp (Finset.mem_inter.mp hv).1, ?_, ?_⟩
  · rw [← card_neighborFinset_eq_degree]
    exact hduA.trans (Finset.card_le_card Finset.inter_subset_left)
  · rw [← card_neighborFinset_eq_degree]
    exact (hmindeg v (Finset.mem_inter.mp hv).2).trans
      (Finset.card_le_card Finset.inter_subset_left)

/-- Corollary 1.8(i): for `2m ≤ n`, `R_r^{bip}(S_{n, m}) ≤ rn + 1`. -/
theorem cor_DS_i {r n m : ℕ} (h2m : 2 * m ≤ n) :
    bipartiteRamseyNumber (fun _ : Fin r ↦ doubleStar n m) ≤ ((r * n + 1 : ℕ) : ℕ∞) := by
  classical
  set N := r * n + 1
  rw [bipartiteRamseyNumber_le_coe_iff (by omega), isEdgeRamsey_iff]
  intro C
  have htot := sum_edgeFinset_card_completeBipartiteGraph C; rw [Fintype.card_fin] at htot
  have hex : ∃ c : Fin r, n * N < (C.labelGraph c).edgeFinset.card := by
    by_contra hall; push Not at hall
    have hle : N * N ≤ r * (n * N) := htot.symm.le.trans ((Finset.sum_le_sum fun c _ ↦ hall c).trans
      (by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]))
    have : r * (n * N) < N * N := by dsimp only [N]; nlinarith
    omega
  obtain ⟨c, hc⟩ := hex
  refine ⟨c, bipartite_doubleStar_of_avg_degree
    (isBipartiteWith_labelGraph_completeBipartiteGraph C c) h2m ?_⟩
  simp only [Fintype.card_sum, Fintype.card_fin]
  have : n * (N + N) = 2 * (n * N) := by ring
  omega

/-- Refutation of the literal printed statement of Corollary 1.8(ii) at `r = 2`, `n = 3`, `m = 2`:
without `max (r * n) ...`, `(r + √(r(r-2))) m + 1` gives `5 < 7 ≤ R_2^{bip}(S_{3,2})`. -/
theorem cor_DS_ii_refuted :
    ∃ r n m : ℕ, 2 ≤ r ∧ m ≤ n ∧ n < 2 * m ∧
      ¬ (bipartiteRamseyNumber (fun _ : Fin r ↦ doubleStar n m) ≤
        ((Nat.floor (((r : ℝ) + Real.sqrt ((r : ℝ) * ((r : ℝ) - 2))) * (m : ℝ)) + 1 : ℕ) :
          ℕ∞)) := by
  refine ⟨2, 3, 2, le_rfl, by omega, by omega, ?_⟩
  have hlow := cor_DS_tight_lower 2 3 2 (by omega)
  rw [show Nat.floor ((((2 : ℕ) : ℝ) +
      Real.sqrt (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 2))) * ((2 : ℕ) : ℝ)) = 4 by
    rw [show (((2 : ℕ) : ℝ) + Real.sqrt (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 2))) * ((2 : ℕ) : ℝ) =
      ((4 : ℕ) : ℝ) by norm_num, Nat.floor_natCast]]
  intro hle; have : 7 ≤ 5 := by exact_mod_cast hlow.trans hle
  omega

/-- Sharp repair of Corollary 1.8(ii): for `r ≥ 2` and `m ≤ n < 2m`,
`R_r^{bip}(S_{n, m}) ≤ max (rn) ⌊(r + √(r(r-2))) m⌋ + 1`. -/
theorem cor_DS_ii_repaired {r n m : ℕ} (hr : 2 ≤ r) (hmn : m ≤ n) (h2m : n < 2 * m) :
    bipartiteRamseyNumber (fun _ : Fin r ↦ doubleStar n m) ≤
      ((max (r * n)
        (Nat.floor (((r : ℝ) + Real.sqrt ((r : ℝ) * ((r : ℝ) - 2))) * (m : ℝ))) + 1 : ℕ) :
        ℕ∞) := by
  classical
  rcases eq_or_lt_of_le hr with rfl | hr3
  · rw [show Nat.floor ((((2 : ℕ) : ℝ) +
        Real.sqrt (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 2))) * (m : ℝ)) = 2 * m by
      rw [show (((2 : ℕ) : ℝ) + Real.sqrt (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 2))) * (m : ℝ) =
        ((2 * m : ℕ) : ℝ) by push_cast; norm_num, Nat.floor_natCast], max_eq_left (by omega)]
    exact (bipartiteRamseyNumber_mono_target (fun _ ↦ doubleStar_isContained_mono le_rfl hmn)).trans
      (bipartiteRamseyNumber_two_doubleStar_le n)
  · set B : ℝ := ((r : ℝ) + Real.sqrt ((r : ℝ) * ((r : ℝ) - 2))) * (m : ℝ)
    set N : ℕ := max (r * n) (Nat.floor B) + 1
    have hN_ge : 3 * n + 1 ≤ N := by
      have h1 := Nat.mul_le_mul_right n (show 3 ≤ r by omega)
      have h2 := le_max_left (r * n) (Nat.floor B); omega
    have hrn_lt : r * (n * N) < N * N := by
      have : r * n < N := by have := le_max_left (r * n) (Nat.floor B); omega
      nlinarith
    have h2m_lt : r * (2 * m * (N - m)) < N * N := by
      have hB_lt : B < (N : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one B) (by
        have := le_max_right (r * n) (Nat.floor B)
        exact_mod_cast (show Nat.floor B + 1 ≤ N by omega))
      have hr2_nn : (0 : ℝ) ≤ (r : ℝ) * ((r : ℝ) - 2) := by
        have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 3 ≤ r by omega)
        nlinarith
      have hsq : (Real.sqrt ((r : ℝ) * ((r : ℝ) - 2)) * (m : ℝ)) ^ 2 <
          ((N : ℝ) - (r : ℝ) * (m : ℝ)) ^ 2 := by
        have : 0 ≤ Real.sqrt ((r : ℝ) * ((r : ℝ) - 2)) * (m : ℝ) := by positivity
        dsimp only [B] at hB_lt; nlinarith
      rw [mul_pow, Real.sq_sqrt hr2_nn] at hsq
      exact_mod_cast (show ((r * (2 * m * (N - m)) : ℕ) : ℝ) < ((N * N : ℕ) : ℝ) by
        push_cast [Nat.cast_sub (show m ≤ N by omega)]; nlinarith)
    have hmax_lt : r * max (n * N) (2 * m * (N - m)) < N * N := by
      rw [mul_max]; exact max_lt hrn_lt h2m_lt
    rw [bipartiteRamseyNumber_le_coe_iff (by omega), isEdgeRamsey_iff]
    intro C
    have htot := sum_edgeFinset_card_completeBipartiteGraph C; rw [Fintype.card_fin] at htot
    obtain ⟨c, hc⟩ : ∃ c : Fin r,
        max (n * N) (2 * m * (N - m)) < (C.labelGraph c).edgeFinset.card := by
      by_contra hall; push Not at hall
      have hle : N * N ≤ r * max (n * N) (2 * m * (N - m)) :=
        htot.symm.le.trans ((Finset.sum_le_sum fun c _ ↦ hall c).trans
          (by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]))
      omega
    exact ⟨c, thm_DS (isBipartiteWith_labelGraph_completeBipartiteGraph C c)
      (by rw [Finset.card_map, Finset.card_fin]) (by rw [Finset.card_map, Finset.card_fin])
      hmn hN_ge hc⟩

/-- Exact upper bound `r + √(r(r - 2)) ≤ 2r - 1 - 1/(2r)` for all `r ≥ 2`. -/
theorem cor_DS_upper_bound_le {r : ℕ} (hr : 2 ≤ r) :
    (r : ℝ) + Real.sqrt ((r : ℝ) * ((r : ℝ) - 2)) ≤ 2 * (r : ℝ) - 1 - 1 / (2 * (r : ℝ)) := by
  have hx : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hT_nn : 0 ≤ (r : ℝ) - 1 - 1 / (2 * (r : ℝ)) := by
    have : 1 / (2 * (r : ℝ)) ≤ 1 / 4 :=
      (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
    linarith
  have hsq : (r : ℝ) * ((r : ℝ) - 2) ≤ ((r : ℝ) - 1 - 1 / (2 * (r : ℝ))) ^ 2 := by
    have h1 : ((r : ℝ) - 1 - 1 / (2 * (r : ℝ))) ^ 2 - (r : ℝ) * ((r : ℝ) - 2) =
        1 / (r : ℝ) + 1 / (4 * (r : ℝ) ^ 2) := by field_simp; ring
    have h2 : 0 ≤ 1 / (r : ℝ) + 1 / (4 * (r : ℝ) ^ 2) := by positivity
    linarith
  linarith [(Real.sqrt_le_iff).mpr ⟨hT_nn, hsq⟩]

/-- Asymptotic expansion in Corollary 1.8(ii):
`r + √(r(r - 2)) = 2r - 1 - 1/(2r) + O(1/r^2)` as `r → ∞`. -/
theorem cor_DS_asymptotic :
    (fun r : ℕ ↦ ((r : ℝ) + Real.sqrt ((r : ℝ) * ((r : ℝ) - 2))) -
      (2 * (r : ℝ) - 1 - 1 / (2 * (r : ℝ)))) =O[Filter.atTop]
      (fun r : ℕ ↦ 1 / ((r : ℝ) ^ 2)) := by
  refine Asymptotics.IsBigO.of_bound 4 ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with r hr
  have hx : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  set x : ℝ := (r : ℝ); set S : ℝ := Real.sqrt (x * (x - 2)); set T : ℝ := x - 1 - 1 / (2 * x)
  have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
  have hT_ge : x / 2 ≤ T := by
    have : 1 / (2 * x) ≤ 1 / 6 := (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
    dsimp only [T]; linarith
  have hS_le_T : S ≤ T := by
    have := cor_DS_upper_bound_le (show 2 ≤ r by omega); dsimp only [S, T, x]; linarith
  have hmul : (T - S) * (S + T) = 1 / x + 1 / (4 * x ^ 2) := by
    rw [show (T - S) * (S + T) = T ^ 2 - S ^ 2 by ring, Real.sq_sqrt (by nlinarith)]
    dsimp only [T]; field_simp; ring
  have hnum_le : 1 / x + 1 / (4 * x ^ 2) ≤ 2 / x := by
    have : 1 / (4 * x ^ 2) ≤ 1 / x :=
      (div_le_div_iff₀ (by positivity) (by linarith)).mpr (by nlinarith)
    linarith [show 1 / x + 1 / x = 2 / x by ring]
  have hTS_le : T - S ≤ 4 * (1 / x ^ 2) := by
    have h1 : (T - S) * (x / 2) ≤ 2 / x :=
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith)).trans (hmul ▸ hnum_le)
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * x)
    rw [show (T - S) * (x / 2) * (2 * x) = (T - S) * x ^ 2 by ring,
      show (2 / x) * (2 * x) = 4 by field_simp; norm_num] at h2
    rw [show 4 * (1 / x ^ 2) = 4 / x ^ 2 by ring, le_div_iff₀ (by positivity)]; exact h2
  rw [show x + S - (2 * x - 1 - 1 / (2 * x)) = -(T - S) by dsimp only [T]; ring,
    Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith), Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  exact hTS_le

end CorollaryDS

/-! ### 4. Example 1.10 (`ex:DGKRS`): Disproof and Connected Repair -/

section ExampleDGKRS

/-- Refutation of the literal printed statement of Example 1.10 without connectedness:
for `G = ⊥` on `4` vertices (`n = 1`) and `r = 2`, `G` is balanced bipartite on `2n + 2`
vertices yet `R_2^{bip}(⊥) ≤ 2 < 3 = rn + 1`. -/
theorem example_DGKRS_refuted :
    ∃ (r n : ℕ) (W : Type) (_ : Fintype W) (G : SimpleGraph W),
      1 ≤ r ∧ 1 ≤ n ∧ IsBalancedBipartite G (n + 1) ∧
        ¬ (((if r ≤ 3 then r * n + 1 else if r = 4 then 5 * n + 1 else (2 * r - 4) * n + 1 : ℕ) :
          ℕ∞) ≤ bipartiteRamseyNumber (fun _ : Fin r ↦ G)) := by
  refine ⟨2, 1, Fin 4, inferInstance, ⊥, by omega, by omega, isBalancedBipartite_bot 2, ?_⟩
  have hle :
      bipartiteRamseyNumber (fun _ : Fin 2 ↦ (⊥ : SimpleGraph (Fin 4))) ≤ ((2 : ℕ) : ℕ∞) := by
    rw [bipartiteRamseyNumber_le_coe_iff (by omega), isEdgeRamsey_iff]
    intro C
    let e : Fin 4 ≃ Fin 2 ⊕ Fin 2 := (finSumFinEquiv (m := 2) (n := 2)).symm
    exact ⟨0, ⟨{ toHom := { toFun := e, map_rel' := fun huv ↦ False.elim huv }
                 injective' := e.injective }⟩⟩
  intro hge
  have : 3 ≤ 2 := by exact_mod_cast (show ((3 : ℕ) : ℕ∞) ≤ _ by simpa using hge).trans hle
  omega

/-- General star-component blowup lemma: if every edge of a bipartite relation `M` has
left-degree `1` or right-degree `1`, then its `n`-blowup avoids every connected balanced
bipartite graph on `2(n + 1)` vertices. -/
private lemma not_isContained_star_blowup {A B W : Type*} [Fintype W]
    {n : ℕ} {G : SimpleGraph W} (hG : IsBalancedBipartite G (n + 1)) (hconn : G.Connected)
    (M : A → B → Prop)
    (hstar : ∀ a b, M a b → (∀ b', M a b' → b' = b) ∨ (∀ a', M a' b → a' = a)) :
    ¬ (G ⊑ mkBipGraph (fun (x : A × Fin n) (y : B × Fin n) ↦ M x.1 y.1)) := by
  classical
  intro ⟨f⟩
  rcases hG.exists_partition_univ with ⟨s, t, hbi, hs, ht, hdisj, _⟩
  let H := mkBipGraph (fun (x : A × Fin n) (y : B × Fin n) ↦ M x.1 y.1)
  let Hbase := mkBipGraph M
  let π : (A × Fin n) ⊕ (B × Fin n) → A ⊕ B := Sum.map Prod.fst Prod.fst
  have hf_adj : ∀ {u v : W}, G.Adj u v → H.Adj (f u) (f v) := fun huv ↦ f.toHom.map_rel' huv
  let φ : G →g Hbase :=
    { toFun := fun w ↦ π (f w)
      map_rel' := fun {u v} huv ↦ by
        have hf := hf_adj huv
        rcases hu : f u with ⟨a, i⟩ | ⟨b, j⟩ <;> rcases hv : f v with ⟨a', i'⟩ | ⟨b', j'⟩ <;>
          rw [hu, hv] at hf <;> first | exact False.elim hf | exact hf }
  have hwalk_parity : ∀ {u v : W} (b : Bool), G.Walk u v →
      ((u ∈ s ↔ (f u).isLeft = b) → (v ∈ s ↔ (f v).isLeft = b)) := fun b p ↦ by
    induction p with
    | nil => exact id
    | @cons x y _ hxy _ ih =>
      have hfxy := hf_adj hxy
      have hflipG : (x ∈ s) ↔ ¬ (y ∈ s) := by
        rcases hbi.mem_of_adj hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [Finset.mem_coe.mp h1, Finset.disjoint_right.mp hdisj (Finset.mem_coe.mp h2)]
        · simp [Finset.mem_coe.mp h2, Finset.disjoint_right.mp hdisj (Finset.mem_coe.mp h1)]
      have hflipH : ((f x).isLeft = b) ↔ ¬ ((f y).isLeft = b) := by
        rcases hx : f x with ⟨a, i⟩ | ⟨b', j⟩ <;> rcases hy : f y with ⟨a', i'⟩ | ⟨b'', j'⟩ <;>
          rw [hx, hy] at hfxy <;> simp [H, mkBipGraph] at hfxy ⊢
      exact fun h ↦ ih (by tauto)
  obtain ⟨u₀, hu₀s⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  obtain ⟨v₀, hv₀t⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
  obtain ⟨u₁, hu₀u₁⟩ : ∃ u₁, G.Adj u₀ u₁ := by
    obtain ⟨p⟩ := hconn u₀ v₀
    cases p with
    | nil => exact False.elim (Finset.disjoint_left.mp hdisj hu₀s hv₀t)
    | cons h _ => exact ⟨_, h⟩
  have hsame_side : ∀ b : Bool, ∃ U : Finset W, U.card = n + 1 ∧ ∀ w ∈ U, (f w).isLeft = b := by
    have hall : ∀ w : W, w ∈ s ↔ (f w).isLeft = (f u₀).isLeft := fun w ↦ by
      obtain ⟨p⟩ := hconn u₀ w; exact hwalk_parity _ p (by simp [hu₀s])
    intro b; by_cases hb : (f u₀).isLeft = b
    · exact ⟨s, hs, fun w hw ↦ hb ▸ (hall w).mp hw⟩
    · refine ⟨t, ht, fun w hw ↦ ?_⟩
      have hne : (f w).isLeft ≠ (f u₀).isLeft :=
        fun h ↦ Finset.disjoint_right.mp hdisj hw ((hall w).mpr h)
      cases h1 : (f w).isLeft <;> cases h2 : (f u₀).isLeft <;> cases b <;> simp_all
  obtain ⟨a₀, b₀, hM0, hreach⟩ : ∃ (a₀ : A) (b₀ : B), M a₀ b₀ ∧
      ∀ w : W, Hbase.Reachable (.inl a₀) (φ w) := by
    have hf01 := hf_adj hu₀u₁
    rcases h0 : f u₀ with ⟨a₀, i₀⟩ | ⟨b₀, j₀⟩ <;> rcases h1 : f u₁ with ⟨a₁, i₁⟩ | ⟨b₁, j₁⟩ <;>
      rw [h0, h1] at hf01
    · exact False.elim hf01
    · exact ⟨a₀, b₁, hf01, fun w ↦ by simpa [φ, π, h0] using (hconn u₀ w).map φ⟩
    · exact ⟨a₁, b₀, hf01, fun w ↦ by simpa [φ, π, h1] using (hconn u₁ w).map φ⟩
    · exact False.elim hf01
  have hwalk_closed : ∀ (S : Set (A ⊕ B)), (∀ x y, x ∈ S → Hbase.Adj x y → y ∈ S) →
      ∀ {x y}, Hbase.Walk x y → x ∈ S → y ∈ S := fun S hcl {x y} p ↦ by
    induction p with | nil => exact id | cons h _ ih => exact fun hx ↦ ih (hcl _ _ hx h)
  have hcard_contra : ∀ (U : Finset W) (g : Fin n → (A × Fin n) ⊕ (B × Fin n)),
      U.card = n + 1 → U.image (fun w ↦ f w) ⊆ Finset.univ.image g → False := fun U g hU hsub ↦ by
    have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_image_of_injective _ (show Function.Injective (fun w ↦ f w) from f.injective),
      hU, Finset.card_fin] at hle; omega
  by_cases hdegA : ∀ b', M a₀ b' → b' = b₀
  · let S : Set (A ⊕ B) := {x | x = .inr b₀ ∨ ∃ a, x = .inl a ∧ M a b₀}
    have hcl : ∀ x y, x ∈ S → Hbase.Adj x y → y ∈ S := fun x y hx hxy ↦ by
      rcases hx with rfl | ⟨a, rfl, hMa⟩ <;> rcases y with a' | b'
      · exact Or.inr ⟨a', rfl, hxy⟩
      · exact False.elim hxy
      · exact False.elim hxy
      · by_cases ha : a = a₀
        · subst ha; exact Or.inl (congrArg Sum.inr (hdegA b' hxy))
        · rcases hstar a b₀ hMa with h1 | h2
          · exact Or.inl (congrArg Sum.inr (h1 b' hxy))
          · exact False.elim (ha (h2 a₀ hM0).symm)
    obtain ⟨U, hU, hside⟩ := hsame_side false
    refine hcard_contra U (fun j ↦ .inr (b₀, j)) hU fun x hx ↦ ?_
    rcases Finset.mem_image.mp hx with ⟨w, hwU, rfl⟩
    rcases hfw : f w with ⟨a, i⟩ | ⟨b, j⟩
    · exact False.elim (by simpa [hfw] using hside w hwU)
    · obtain ⟨p⟩ := hreach w
      have hmem := hwalk_closed S hcl p (Or.inr ⟨a₀, rfl, hM0⟩)
      rw [show φ w = .inr b by simp [φ, π, hfw]] at hmem
      rcases hmem with h | ⟨_, h, _⟩
      · rw [Sum.inr.inj h]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
      · cases h
  · push Not at hdegA; obtain ⟨b₁, hMb1, hb1_ne⟩ := hdegA
    let T : Set (A ⊕ B) := {x | x = .inl a₀ ∨ ∃ b, x = .inr b ∧ M a₀ b}
    have hcl : ∀ x y, x ∈ T → Hbase.Adj x y → y ∈ T := fun x y hx hxy ↦ by
      rcases hx with rfl | ⟨b, rfl, hMb⟩ <;> rcases y with a' | b'
      · exact False.elim hxy
      · exact Or.inr ⟨b', rfl, hxy⟩
      · rcases hstar a₀ b hMb with h1 | h2
        · by_cases hbb0 : b = b₀
          · exact False.elim (hb1_ne ((h1 b₁ hMb1).trans hbb0))
          · exact False.elim (hbb0 (h1 b₀ hM0).symm)
        · exact Or.inl (congrArg Sum.inl (h2 a' hxy))
      · exact False.elim hxy
    obtain ⟨U, hU, hside⟩ := hsame_side true
    refine hcard_contra U (fun i ↦ .inl (a₀, i)) hU fun x hx ↦ ?_
    rcases Finset.mem_image.mp hx with ⟨w, hwU, rfl⟩
    rcases hfw : f w with ⟨a, i⟩ | ⟨b, j⟩
    · obtain ⟨p⟩ := hreach w
      have hmem := hwalk_closed T hcl p (Or.inl rfl)
      rw [show φ w = .inl a by simp [φ, π, hfw]] at hmem
      rcases hmem with h | ⟨_, h, _⟩
      · rw [Sum.inl.inj h]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      · cases h
    · exact False.elim (by simpa [hfw] using hside w hwU)

private lemma star_blowup_lower_bound {A B W : Type*} [Fintype A] [Fintype B] [Fintype W]
    {r n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hA : Fintype.card A = k) (hB : Fintype.card B = k)
    {G : SimpleGraph W} (hG : IsBalancedBipartite G (n + 1)) (hconn : G.Connected)
    (M : A → B → Fin r)
    (hstar : ∀ c a b, M a b = c → (∀ b', M a b' = c → b' = b) ∨ (∀ a', M a' b = c → a' = a)) :
    ((k * n + 1 : ℕ) : ℕ∞) ≤ bipartiteRamseyNumber (fun _ : Fin r ↦ G) := by
  refine succ_le_bipartiteRamseyNumber_of_not_isEdgeRamsey (Nat.mul_pos hk hn) ?_
  refine not_isEdgeRamsey_of_mkBipEdgeLabeling
    (Fintype.equivFinOfCardEq (α := A × Fin n) (by simp [Fintype.card_prod, hA])).symm
    (Fintype.equivFinOfCardEq (α := B × Fin n) (by simp [Fintype.card_prod, hB])).symm
    (Equiv.refl _) (fun x y ↦ M x.1 y.1) fun c hsub ↦ ?_
  have hiso : (mkBipEdgeLabeling (fun (x : A × Fin n) (y : B × Fin n) ↦ M x.1 y.1)).labelGraph c ≃g
      mkBipGraph (fun (x : A × Fin n) (y : B × Fin n) ↦ M x.1 y.1 = c) :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := fun {x y} ↦ by
        rcases x with ⟨a, i⟩ | ⟨b, j⟩ <;> rcases y with ⟨a', i'⟩ | ⟨b', j'⟩
        · simp [EdgeLabeling.labelGraph_adj, mkBipGraph]
        · simp [mkBipEdgeLabeling_adj_inl_inr, mkBipGraph]
        · simp [mkBipEdgeLabeling_adj_inr_inl, mkBipGraph]
        · simp [EdgeLabeling.labelGraph_adj, mkBipGraph] }
  exact not_isContained_star_blowup hG hconn (fun a b ↦ M a b = c) (hstar c)
    (hsub.trans ⟨hiso.toCopy⟩)

private def dgKrsMatrix4 : Fin 5 → Fin 5 → Fin 4
  | 0, 0 => 0 | 0, 1 => 2 | 0, 2 => 0 | 0, 3 => 3 | 0, 4 => 1
  | 1, 0 => 2 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 0 | 1, 4 => 1
  | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 1 | 2, 3 => 3 | 2, 4 => 0
  | 3, 0 => 2 | 3, 1 => 1 | 3, 2 => 3 | 3, 3 => 1 | 3, 4 => 0
  | 4, 0 => 3 | 4, 1 => 3 | 4, 2 => 2 | 4, 3 => 2 | 4, 4 => 0

private lemma dgKrsMatrix4_star :
    ∀ (c : Fin 4) (a b : Fin 5), dgKrsMatrix4 a b = c →
      (∀ b', dgKrsMatrix4 a b' = c → b' = b) ∨ (∀ a', dgKrsMatrix4 a' b = c → a' = a) := by
  decide

/-- Repair of Example 1.10 (`[DGKRS]`): for every connected balanced bipartite graph `G` on
`2n + 2` vertices (`n ≥ 1`), `R_r^{bip}(G) ≥ rn + 1` (`1 ≤ r ≤ 3`), `5n + 1` (`r = 4`),
and `(2r - 4)n + 1` (`r ≥ 5`). -/
theorem example_DGKRS_repaired {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) {W : Type*} [Fintype W]
    {G : SimpleGraph W} (hG : IsBalancedBipartite G (n + 1)) (hconn : G.Connected) :
    ((if r ≤ 3 then r * n + 1 else if r = 4 then 5 * n + 1 else (2 * r - 4) * n + 1 : ℕ) : ℕ∞) ≤
      bipartiteRamseyNumber (fun _ : Fin r ↦ G) := by
  split_ifs with hr3 hr4
  · have : NeZero r := ⟨by omega⟩
    let M : ZMod r → ZMod r → Fin r := fun a b ↦ (ZMod.finEquiv r).symm (a + b)
    refine star_blowup_lower_bound hr hn (ZMod.card r) (ZMod.card r) hG hconn M fun c a b hab ↦ ?_
    exact Or.inl fun b' hab' ↦
      add_left_cancel ((ZMod.finEquiv r).symm.injective (hab'.trans hab.symm))
  · subst hr4
    exact star_blowup_lower_bound (by omega) hn (Fintype.card_fin 5) (Fintype.card_fin 5)
      hG hconn dgKrsMatrix4 dgKrsMatrix4_star
  · set d := r - 2
    let c1 : Fin r := ⟨d, by omega⟩; let c2 : Fin r := ⟨d + 1, by omega⟩
    let emb : Fin d → Fin r := fun i ↦ ⟨i.1, by omega⟩
    let M : (Fin 2 × Fin d) → (Fin 2 × Fin d) → Fin r := fun p q ↦
      if p.1 = q.1 then (if p.2 = q.2 then c1 else emb q.2)
      else (if p.2 = q.2 then c2 else emb p.2)
    have hcard : Fintype.card (Fin 2 × Fin d) = 2 * r - 4 := by
      simp [Fintype.card_prod, d]; omega
    refine star_blowup_lower_bound (by omega : 1 ≤ 2 * r - 4) hn hcard hcard hG hconn M ?_
    intro c ⟨s, i⟩ ⟨t, j⟩ hM
    have hfin2 : ∀ a b c : Fin 2, a ≠ b → a ≠ c → b = c := by decide
    have hv : ∀ x y : Fin r, x = y → x.1 = y.1 := fun _ _ h ↦ congrArg Fin.val h
    have hne : ∀ (a b : Fin 2 × Fin d), M a b = c → (a.1 = b.1 ∧ a.2 = b.2 → c.1 = d) ∧
        (a.1 ≠ b.1 ∧ a.2 = b.2 → c.1 = d + 1) ∧ (a.2 ≠ b.2 → c.1 < d) := by
      rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h; dsimp only [M] at h
      refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_, fun h2 ↦ ?_⟩
      · dsimp only at h1 h2; simp only [h1, h2, ite_true] at h; rw [← h]
      · dsimp only at h1 h2; simp only [h1, h2, ite_true, ite_false] at h; rw [← h]
      · dsimp only at h2; by_cases h1 : a1 = b1
        · simp only [h1, h2, ite_true, ite_false] at h; rw [← h]; exact b2.2
        · simp only [h1, h2, ite_false] at h; rw [← h]; exact a2.2
    by_cases hst : s = t <;> by_cases hij : i = j
    · left; rintro ⟨t', j'⟩ hM'
      have hc := (hne _ _ hM).1 ⟨hst, hij⟩
      have h2 : i = j' := by by_contra h; have := (hne _ _ hM').2.2 h; omega
      have h1 : s = t' := by by_contra h; have := (hne _ _ hM').2.1 ⟨h, h2⟩; omega
      exact Prod.ext (h1.symm.trans hst) (h2.symm.trans hij)
    · left; rintro ⟨t', j'⟩ hM'
      dsimp only [M] at hM hM'; simp only [hst, hij, ite_true, ite_false] at hM
      have h2 : i ≠ j' := by
        intro h; by_cases h1 : s = t'
        · simp only [h1, h, ite_true] at hM'
          have := hv _ _ (hM.trans hM'.symm); dsimp [emb, c1] at this; omega
        · simp only [h1, h, ite_true, ite_false] at hM'
          have := hv _ _ (hM.trans hM'.symm); dsimp [emb, c2] at this; omega
      by_cases h1 : s = t'
      · simp only [h1, h2, ite_true, ite_false] at hM'
        have hj' : j' = j := Fin.ext (by simpa [emb] using hv _ _ (hM'.trans hM.symm))
        exact Prod.ext (h1.symm.trans hst) hj'
      · simp only [h1, h2, ite_false] at hM'
        exact False.elim (hij (Fin.ext (by simpa [emb] using hv _ _ (hM'.trans hM.symm))))
    · left; rintro ⟨t', j'⟩ hM'
      have hc := (hne _ _ hM).2.1 ⟨hst, hij⟩
      have h2 : i = j' := by by_contra h; have := (hne _ _ hM').2.2 h; omega
      have h1 : s ≠ t' := by intro h; have := (hne _ _ hM').1 ⟨h, h2⟩; omega
      exact Prod.ext (hfin2 s t' t h1 hst) (h2.symm.trans hij)
    · right; rintro ⟨s', i'⟩ hM'
      dsimp only [M] at hM hM'; simp only [hst, hij, ite_false] at hM
      have h2 : i' ≠ j := by
        intro h; by_cases h1 : s' = t
        · simp only [h1, h, ite_true] at hM'
          have := hv _ _ (hM.trans hM'.symm); dsimp [emb, c1] at this; omega
        · simp only [h1, h, ite_true, ite_false] at hM'
          have := hv _ _ (hM.trans hM'.symm); dsimp [emb, c2] at this; omega
      by_cases h1 : s' = t
      · simp only [h1, h2, ite_true, ite_false] at hM'
        exact False.elim (hij (Fin.ext (by simpa [emb] using hv _ _ (hM.trans hM'.symm))))
      · simp only [h1, h2, ite_false] at hM'
        have hi' : i' = i := Fin.ext (by simpa [emb] using hv _ _ (hM'.trans hM.symm))
        exact Prod.ext (hfin2 t s' s (Ne.symm h1) (Ne.symm hst)) hi'

end ExampleDGKRS

/-! ### 5. Lemma 3.1 (`lem:2col`) and Example 1.11 (`ex:small`) -/

section ExampleSmall

/-- Lemma 3.1 (`lem:2col`): for `1 ≤ n < s ≤ t` with `s - ⌊s * n / t⌋ ≤ n`, there exists a
`2`-edge-coloring of `K_{t, s}` such that every left vertex has color-`0` degree at most `n`
and every right vertex has color-`1` degree at most `n`. -/
theorem lem_2col {t s n : ℕ} (hn : 1 ≤ n) (hns : n < s) (hst : s ≤ t)
    (hdiv : s - s * n / t ≤ n) :
    ∃ C : (completeBipartiteGraph (Fin t) (Fin s)).EdgeLabeling (Fin 2),
      (∀ [DecidableRel (C.labelGraph 0).Adj] (x : Fin t), (C.labelGraph 0).degree (.inl x) ≤ n) ∧
      (∀ [DecidableRel (C.labelGraph 1).Adj] (y : Fin s),
        (C.labelGraph 1).degree (.inr y) ≤ n) := by
  have ht_pos : 0 < t := by omega
  let f : Fin t → Fin s → Fin 2 := fun x y ↦
    if ∃ r : Fin n, (y.1 * n + r.1) % t = x.1 then 1 else 0
  refine ⟨mkBipEdgeLabeling f, fun x ↦ ?_, fun y ↦ ?_⟩
  · have hdec1 : DecidableRel ((mkBipEdgeLabeling f).labelGraph 1).Adj := Classical.decRel _
    have hsum : ((mkBipEdgeLabeling f).labelGraph 0).degree (.inl x) +
        ((mkBipEdgeLabeling f).labelGraph 1).degree (.inl x) = s := by
      let hdec : ∀ c : Fin 2, DecidableRel ((mkBipEdgeLabeling f).labelGraph c).Adj :=
        fun c ↦ match c with | ⟨0, _⟩ => ‹_› | ⟨1, _⟩ => hdec1
      simpa [Fin.sum_univ_two] using
        @sum_degree_inl_completeBipartiteGraph _ _ _ _ _ _ (mkBipEdgeLabeling f) x hdec
    have hdeg1 : s * n / t ≤ ((mkBipEdgeLabeling f).labelGraph 1).degree (.inl x) := by
      rw [mkBipEdgeLabeling_degree_inl]; set q := s * n / t
      let φ : Fin q → Fin s := fun j ↦ ⟨(j.1 * t + x.1) / n, Nat.div_lt_of_lt_mul (by
        have hj1 : (j.1 + 1) * t ≤ q * t := Nat.mul_le_mul_right t j.2
        have hqt : q * t ≤ s * n := Nat.div_mul_le_self (s * n) t
        have hstep : j.1 * t + x.1 < (j.1 + 1) * t := by rw [add_mul, one_mul]; omega
        have hcomm : n * s = s * n := mul_comm n s
        omega)⟩
      have hinj : Function.Injective φ := fun j₁ j₂ h ↦ by
        have hval : (j₁.1 * t + x.1) / n = (j₂.1 * t + x.1) / n := congrArg Fin.val h
        have hmono : ∀ a b : ℕ, a < b → (a * t + x.1) / n < (b * t + x.1) / n := fun a b hab ↦ by
          have hgap : a * t + x.1 + n ≤ b * t + x.1 := by
            have hmul := Nat.mul_le_mul_right t hab; rw [Nat.succ_mul] at hmul; omega
          have hdiv1 := (Nat.add_div_right (a * t + x.1) (by omega : 0 < n)).symm
          have hdiv2 := Nat.div_le_div_right (c := n) hgap
          omega
        by_contra hne
        rcases Nat.lt_or_gt_of_ne (fun h' ↦ hne (Fin.ext h')) with h12 | h21
        · have := hmono j₁.1 j₂.1 h12; omega
        · have := hmono j₂.1 j₁.1 h21; omega
      have hsub : Finset.univ.image φ ⊆ Finset.univ.filter (fun y : Fin s ↦ f x y = 1) := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨j, -, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hex : ∃ r : Fin n, ((φ j).1 * n + r.1) % t = x.1 := by
          refine ⟨⟨(j.1 * t + x.1) % n, Nat.mod_lt _ (by omega)⟩, ?_⟩
          have hdm := Nat.div_add_mod (j.1 * t + x.1) n
          rw [show (φ j).1 * n + (j.1 * t + x.1) % n = j.1 * t + x.1 by dsimp only [φ]; linarith,
            mul_comm j.1 t, Nat.mul_add_mod, Nat.mod_eq_of_lt x.2]
        simp [f, hex]
      exact (by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin] :
        q = (Finset.univ.image φ).card).trans_le (Finset.card_le_card hsub)
    omega
  · rw [mkBipEdgeLabeling_degree_inr]
    let g : Fin n → Fin t := fun r ↦ ⟨(y.1 * n + r.1) % t, Nat.mod_lt _ ht_pos⟩
    have hsub : (Finset.univ.filter fun x : Fin t ↦ f x y = 1) ⊆ Finset.univ.image g := by
      intro x hx; have hfx : f x y = 1 := (Finset.mem_filter.mp hx).2
      have hex : ∃ r : Fin n, (y.1 * n + r.1) % t = x.1 := by
        by_contra hno; rw [show f x y = 0 by simp [f, hno]] at hfx; exact absurd hfx (by decide)
      obtain ⟨r, hr⟩ := hex; exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, Fin.ext hr⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_fin]))

/-- Unified `doubleStar n n`-free `(p + q)`-edge-coloring construction powering both the even
and odd cases of Example 1.11. -/
private lemma example_small_general {p q n t s N : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hn : 1 ≤ n)
    (hns : n < s) (hst : s ≤ t) (hdiv : s - s * n / t ≤ n)
    (dx : Fin (q - 1) → ℕ) (hdx : ∀ j, dx j ≤ n) (dy : Fin (p - 1) → ℕ) (hdy : ∀ i, dy i ≤ n)
    (hX : p * t + ∑ j : Fin (q - 1), dx j = N) (hY : q * s + ∑ i : Fin (p - 1), dy i = N) :
    ((N + 1 : ℕ) : ℕ∞) ≤ bipartiteRamseyNumber (fun _ : Fin (p + q) ↦ doubleStar n n) := by
  classical
  refine succ_le_bipartiteRamseyNumber_of_not_isEdgeRamsey
    (by have := Nat.mul_pos hp (by omega : 0 < t); omega) ?_
  obtain ⟨C₀, hC0_left, hC0_right⟩ := lem_2col hn hns hst hdiv
  let VX := (Fin p × Fin t) ⊕ (Σ j : Fin (q - 1), Fin (dx j))
  let VY := (Fin q × Fin s) ⊕ (Σ i : Fin (p - 1), Fin (dy i))
  let eX : Fin N ≃ VX := (Fintype.equivFinOfCardEq (by
    simp [VX, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, hX])).symm
  let eY : Fin N ≃ VY := (Fintype.equivFinOfCardEq (by
    simp [VY, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, hY])).symm
  let lastA : Fin p := ⟨p - 1, by omega⟩; let lastB : Fin q := ⟨q - 1, by omega⟩
  let liftA : Fin (p - 1) → Fin p := fun i ↦ ⟨i.1, by omega⟩
  let liftB : Fin (q - 1) → Fin q := fun j ↦ ⟨j.1, by omega⟩
  have hA_ne : ∀ i, liftA i ≠ lastA := fun i h ↦ by
    have := congrArg Fin.val h; dsimp [liftA, lastA] at this; omega
  have hB_ne : ∀ j, liftB j ≠ lastB := fun j h ↦ by
    have := congrArg Fin.val h; dsimp [liftB, lastB] at this; omega
  have hA_inj : Function.Injective liftA := fun _ _ h ↦
    Fin.ext (by simpa [liftA] using congrArg Fin.val h)
  have hB_inj : Function.Injective liftB := fun _ _ h ↦
    Fin.ext (by simpa [liftB] using congrArg Fin.val h)
  let c0 : Fin t → Fin s → Fin 2 := fun a b ↦ C₀ ⟨s(.inl a, .inr b), by simp⟩
  let col : VX → VY → Fin p ⊕ Fin q := fun x y ↦
    match x, y with
    | .inl (i, a), .inl (j, b) => if c0 a b = 1 then .inl i else .inr j
    | .inr ⟨j, _⟩, .inl (j', _) => if liftB j = j' then .inr lastB else .inr (liftB j)
    | .inl (i, _), .inr ⟨i', _⟩ => if liftA i' = i then .inl lastA else .inl (liftA i')
    | .inr _, .inr ⟨i, _⟩ => .inl (liftA i)
  refine not_isEdgeRamsey_of_mkBipEdgeLabeling eX eY finSumFinEquiv col fun c hsub ↦ ?_
  obtain ⟨u, v, huv, hdu, hdv⟩ :=
    (bipartite_doubleStar_isContained_iff
      (isBipartiteWith_labelGraph_completeBipartiteGraph (mkBipEdgeLabeling col) c)).mp hsub
  have hkey : ∀ (x : VX) (y : VY), col x y = c →
      ((mkBipEdgeLabeling col).labelGraph c).degree (.inl x) ≤ n ∨
      ((mkBipEdgeLabeling col).labelGraph c).degree (.inr y) ≤ n := fun x y hxy ↦ by
    rcases x with ⟨i, a⟩ | ⟨j, a⟩ <;> rcases y with ⟨j', b⟩ | ⟨i', b⟩
    · dsimp only [col] at hxy; by_cases hc0 : c0 a b = 1
      · simp only [hc0, ite_true] at hxy; right; rw [mkBipEdgeLabeling_degree_inr]
        refine (Finset.card_le_card (t := ((C₀.labelGraph 1).neighborFinset (.inr b)).image
          (fun w ↦ match w with | .inl a' => Sum.inl (i, a') | .inr _ => Sum.inl (i, a))) ?_).trans
          (Finset.card_image_le.trans (by rw [card_neighborFinset_eq_degree]; exact hC0_right b))
        intro x' hx'
        have hcol' : col x' (.inl (j', b)) = .inl i := (Finset.mem_filter.mp hx').2.trans hxy.symm
        rcases x' with ⟨i₁, a₁⟩ | ⟨j₁, a₁⟩ <;> dsimp only [col] at hcol'
        · split_ifs at hcol' with hc1
          rcases Sum.inl.inj hcol' with rfl
          refine Finset.mem_image.mpr ⟨.inl a₁, ?_, rfl⟩
          rw [mem_neighborFinset, EdgeLabeling.labelGraph_adj]
          exact ⟨by simp, by simpa [c0, Sym2.eq_swap] using hc1⟩
        · split_ifs at hcol'
      · simp only [hc0, ite_false] at hxy; left; rw [mkBipEdgeLabeling_degree_inl]
        refine (Finset.card_le_card (t := ((C₀.labelGraph 0).neighborFinset (.inl a)).image
          (fun w ↦ match w with | .inr b' => .inl (j', b') | .inl _ => .inl (j', b))) ?_).trans
          (Finset.card_image_le.trans (by rw [card_neighborFinset_eq_degree]; exact hC0_left a))
        intro y' hy'
        have hcol' : col (.inl (i, a)) y' = .inr j' := (Finset.mem_filter.mp hy').2.trans hxy.symm
        rcases y' with ⟨j₁, b₁⟩ | ⟨i₁, b₁⟩ <;> dsimp only [col] at hcol'
        · split_ifs at hcol' with hc1
          rcases Sum.inr.inj hcol' with rfl
          have hc0' : c0 a b₁ = 0 := Fin.ext (by
            have := (c0 a b₁).2; have : (c0 a b₁).1 ≠ 1 := fun h ↦ hc1 (Fin.ext h); omega)
          refine Finset.mem_image.mpr ⟨.inr b₁, ?_, rfl⟩
          rw [mem_neighborFinset, EdgeLabeling.labelGraph_adj]; exact ⟨by simp, hc0'⟩
        · split_ifs at hcol'
    · left; rw [mkBipEdgeLabeling_degree_inl]
      refine (Finset.card_le_card (t := Finset.univ.image
        (fun b' : Fin (dy i') ↦ (Sum.inr ⟨i', b'⟩ : VY))) ?_).trans
        (Finset.card_image_le.trans (by rw [Finset.card_fin]; exact hdy i'))
      intro y' hy'
      have hcol' : col (.inl (i, a)) y' = col (.inl (i, a)) (.inr ⟨i', b⟩) :=
        (Finset.mem_filter.mp hy').2.trans hxy.symm
      rcases y' with ⟨j₁, b₁⟩ | ⟨i₁, b₁⟩ <;> dsimp only [col] at hcol'
      · split_ifs at hcol' with hc1 h2
        · exact False.elim (hA_ne i' (h2.trans (Sum.inl.inj hcol')))
        · exact False.elim (h2 (Sum.inl.inj hcol').symm)
      · split_ifs at hcol' with h1 h2 h3
        · rcases hA_inj (h1.trans h2.symm) with rfl
          exact Finset.mem_image_of_mem _ (Finset.mem_univ b₁)
        · exact False.elim (hA_ne i' (Sum.inl.inj hcol').symm)
        · exact False.elim (hA_ne i₁ (Sum.inl.inj hcol'))
        · rcases hA_inj (Sum.inl.inj hcol') with rfl
          exact Finset.mem_image_of_mem _ (Finset.mem_univ b₁)
    · right; rw [mkBipEdgeLabeling_degree_inr]
      refine (Finset.card_le_card (t := Finset.univ.image
        (fun a' : Fin (dx j) ↦ (Sum.inr ⟨j, a'⟩ : VX))) ?_).trans
        (Finset.card_image_le.trans (by rw [Finset.card_fin]; exact hdx j))
      intro x' hx'
      have hcol' : col x' (.inl (j', b)) = col (.inr ⟨j, a⟩) (.inl (j', b)) :=
        (Finset.mem_filter.mp hx').2.trans hxy.symm
      rcases x' with ⟨i₁, a₁⟩ | ⟨j₁, a₁⟩ <;> dsimp only [col] at hcol'
      · split_ifs at hcol' with hc1 h2 h3
        · exact False.elim (hB_ne j (h3.trans (Sum.inr.inj hcol')))
        · exact False.elim (h3 (Sum.inr.inj hcol').symm)
      · split_ifs at hcol' with h1 h2 h3
        · rcases hB_inj (h1.trans h2.symm) with rfl
          exact Finset.mem_image_of_mem _ (Finset.mem_univ a₁)
        · exact False.elim (hB_ne j (Sum.inr.inj hcol').symm)
        · exact False.elim (hB_ne j₁ (Sum.inr.inj hcol'))
        · rcases hB_inj (Sum.inr.inj hcol') with rfl
          exact Finset.mem_image_of_mem _ (Finset.mem_univ a₁)
    · left; rw [mkBipEdgeLabeling_degree_inl]
      refine (Finset.card_le_card (t := Finset.univ.image
        (fun b' : Fin (dy i') ↦ (Sum.inr ⟨i', b'⟩ : VY))) ?_).trans
        (Finset.card_image_le.trans (by rw [Finset.card_fin]; exact hdy i'))
      intro y' hy'
      have hcol' : col (.inr ⟨j, a⟩) y' = .inl (liftA i') :=
        (Finset.mem_filter.mp hy').2.trans hxy.symm
      rcases y' with ⟨j₁, b₁⟩ | ⟨i₁, b₁⟩ <;> dsimp only [col] at hcol'
      · split_ifs at hcol'
      · rcases hA_inj (Sum.inl.inj hcol') with rfl
        exact Finset.mem_image_of_mem _ (Finset.mem_univ b₁)
  rcases u with x | y <;> rcases v with x' | y'
  · exact False.elim (by simp [EdgeLabeling.labelGraph_adj] at huv)
  · rcases hkey x y' ((mkBipEdgeLabeling_adj_inl_inr col c x y').mp huv) with h | h <;> omega
  · rcases hkey x' y ((mkBipEdgeLabeling_adj_inr_inl col c y x').mp huv) with h | h <;> omega
  · exact False.elim (by simp [EdgeLabeling.labelGraph_adj] at huv)

/-- Example 1.11 (even case): for `r = 2k` (`k ≥ 1`), `R_{2k}^{bip}(S_{n, n}) ≥ (3k - 1)n + 1`. -/
theorem example_small_even {k n : ℕ} (hk : 1 ≤ k) :
    (((3 * k - 1) * n + 1 : ℕ) : ℕ∞) ≤
      bipartiteRamseyNumber (fun _ : Fin (2 * k) ↦ doubleStar n n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using one_le_bipartiteRamseyNumber (fun _ : Fin (2 * k) ↦ doubleStar 0 0)
  · have hdiv : 2 * n - 2 * n * n / (2 * n) ≤ n := by rw [Nat.mul_div_right _ (by omega)]; omega
    have hsum : k * (2 * n) + ∑ _ : Fin (k - 1), n = (3 * k - 1) * n := by
      simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul]
      rw [show k * (2 * n) + (k - 1) * n = (2 * k + (k - 1)) * n by ring]; congr 1; omega
    have hgen := example_small_general (p := k) (q := k) (n := n) (t := 2 * n) (s := 2 * n)
      (N := (3 * k - 1) * n) hk hk hn (by omega) le_rfl hdiv (fun _ ↦ n) (fun _ ↦ le_rfl)
      (fun _ ↦ n) (fun _ ↦ le_rfl) hsum hsum
    rwa [bipartiteRamseyNumber_congr_fin (by omega : k + k = 2 * k)] at hgen

/-- Example 1.11 (odd case): for `r = 2k - 1` (`k ≥ 2`),
`R_{2k-1}^{bip}(S_{n, n}) ≥ (r - 1 + √(r^2 - 1)/2) n - (r + 1)/2`. -/
theorem example_small_odd {k n : ℕ} (hk : 2 ≤ k) :
    (Nat.ceil ((((2 * k - 1 : ℕ) : ℝ) - 1 +
      Real.sqrt (((2 * k - 1 : ℕ) : ℝ) ^ 2 - 1) / 2) * (n : ℝ) -
      (((2 * k - 1 : ℕ) : ℝ) + 1) / 2) : ℕ∞) ≤
      bipartiteRamseyNumber (fun _ : Fin (2 * k - 1) ↦ doubleStar n n) := by
  set r := 2 * k - 1; set kr : ℝ := (k : ℝ); set nr : ℝ := (n : ℝ)
  set L : ℝ := (((r : ℝ) - 1 + Real.sqrt ((r : ℝ) ^ 2 - 1) / 2) * nr - ((r : ℝ) + 1) / 2)
  have hkr : (2 : ℝ) ≤ kr := by dsimp only [kr]; exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < kr - 1 := by linarith
  have hk_pos : (0 : ℝ) < kr := by linarith
  have hr_eq : (r : ℝ) = 2 * kr - 1 := by
    have h : ((r + 1 : ℕ) : ℝ) = ((2 * k : ℕ) : ℝ) := by
      exact_mod_cast (show r + 1 = 2 * k by omega)
    push_cast at h; linarith
  have hsqrt_eq : Real.sqrt ((r : ℝ) ^ 2 - 1) / 2 = Real.sqrt (kr * (kr - 1)) := by
    rw [show (r : ℝ) ^ 2 - 1 = 4 * (kr * (kr - 1)) by rw [hr_eq]; ring,
      Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ring
  have hL_eq : L = (2 * (kr - 1) + Real.sqrt (kr * (kr - 1))) * nr - kr := by
    dsimp only [L]; rw [hsqrt_eq, hr_eq]; ring
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · rw [Nat.ceil_eq_zero.mpr (by rw [hL_eq]; dsimp only [nr]; norm_num; linarith)]; exact bot_le
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn1) with rfl | hn2
    · have hsq : Real.sqrt (kr * (kr - 1)) ≤ kr :=
        (Real.sqrt_le_iff).mpr ⟨by linarith, by nlinarith⟩
      have hL_le : L ≤ ((r * 1 + 1 : ℕ) : ℝ) := by
        rw [hL_eq, Nat.mul_one, Nat.cast_add, Nat.cast_one, hr_eq]; simp only [nr, Nat.cast_one]
        linarith
      exact (show (Nat.ceil L : ℕ∞) ≤ ((r * 1 + 1 : ℕ) : ℕ∞) by
        exact_mod_cast Nat.ceil_le.mpr hL_le).trans (cor_DS_tight_lower r 1 1 (by omega))
    · have hnr : (2 : ℝ) ≤ nr := by dsimp only [nr]; exact_mod_cast (show 2 ≤ n by omega)
      set a : ℝ := Real.sqrt (kr / (kr - 1)) * nr; set b : ℝ := Real.sqrt ((kr - 1) / kr) * nr
      set t : ℕ := n + Nat.floor a; set s : ℕ := n + Nat.floor b
      set N : ℕ := min ((k - 1) * (t + n)) (k * s + (k - 2) * n)
      have ha_nn : 0 ≤ a := by positivity
      have hb_nn : 0 ≤ b := by positivity
      have hab_mul : a * b = nr ^ 2 := by
        dsimp only [a, b]
        calc _ = Real.sqrt ((kr / (kr - 1)) * ((kr - 1) / kr)) * nr ^ 2 := by
              rw [Real.sqrt_mul (div_nonneg hk_pos.le hk1_pos.le)]; ring
          _ = nr ^ 2 := by
              rw [show (kr / (kr - 1)) * ((kr - 1) / kr) = 1 by field_simp, Real.sqrt_one, one_mul]
      have hns : n < s := by
        have hb2 : (1 : ℝ) < b ^ 2 := by
          dsimp only [b]; rw [mul_pow, Real.sq_sqrt (div_nonneg hk1_pos.le hk_pos.le)]
          have : (1 : ℝ) / 2 ≤ (kr - 1) / kr :=
            (div_le_div_iff₀ (by norm_num) hk_pos).mpr (by linarith)
          nlinarith
        have : 1 ≤ Nat.floor b := Nat.le_floor (by rw [Nat.cast_one]; nlinarith); omega
      have hst : s ≤ t := by
        have hba : b ≤ a := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by
          rw [div_le_div_iff₀ hk_pos hk1_pos]; nlinarith)) (by positivity)
        have hfl : Nat.floor b ≤ Nat.floor a := Nat.floor_mono hba; omega
      have hdiv : s - s * n / t ≤ n := by
        have hpr : ((Nat.floor a : ℕ) : ℝ) * ((Nat.floor b : ℕ) : ℝ) ≤ nr ^ 2 :=
          (mul_le_mul (Nat.floor_le ha_nn) (Nat.floor_le hb_nn) (by positivity) ha_nn).trans
            hab_mul.le
        have hprod : Nat.floor a * Nat.floor b ≤ n * n := by
          exact_mod_cast (show ((Nat.floor a * Nat.floor b : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) by
            push_cast; dsimp only [nr] at hpr; linarith [sq (n : ℝ)])
        have hmul_le : (s - n) * t ≤ s * n := by
          rw [show s - n = Nat.floor b by omega]; dsimp only [t, s]; nlinarith
        have := (Nat.le_div_iff_mul_le (by omega)).mpr hmul_le; omega
      have hka_eq : (kr - 1) * a = Real.sqrt (kr * (kr - 1)) * nr := by
        refine (sq_eq_sq₀ (mul_nonneg hk1_pos.le ha_nn) (by positivity)).mp ?_
        dsimp only [a]; rw [mul_pow, mul_pow, mul_pow,
          Real.sq_sqrt (div_nonneg hk_pos.le hk1_pos.le), Real.sq_sqrt (by positivity)]
        field_simp
      have hkb_eq : kr * b = Real.sqrt (kr * (kr - 1)) * nr := by
        refine (sq_eq_sq₀ (mul_nonneg hk_pos.le hb_nn) (by positivity)).mp ?_
        dsimp only [b]; rw [mul_pow, mul_pow, mul_pow,
          Real.sq_sqrt (div_nonneg hk1_pos.le hk_pos.le), Real.sq_sqrt (by positivity)]
        field_simp
      have hbr1 : L + 1 < (((k - 1) * (t + n) : ℕ) : ℝ) := by
        rw [show (((k - 1) * (t + n) : ℕ) : ℝ) = (kr - 1) * (2 * nr + (Nat.floor a : ℝ)) by
          dsimp only [t, kr, nr]; push_cast [Nat.cast_sub (show 1 ≤ k by omega)]; ring, hL_eq]
        have := mul_lt_mul_of_pos_left (by linarith [Nat.lt_floor_add_one a] : a - 1 < Nat.floor a)
          hk1_pos
        linarith [hka_eq]
      have hbr2 : L < ((k * s + (k - 2) * n : ℕ) : ℝ) := by
        rw [show ((k * s + (k - 2) * n : ℕ) : ℝ) =
            kr * (nr + (Nat.floor b : ℝ)) + (kr - 2) * nr by
          dsimp only [s, kr, nr]; push_cast [Nat.cast_sub hk]; ring, hL_eq]
        have := mul_lt_mul_of_pos_left (by linarith [Nat.lt_floor_add_one b] : b - 1 < Nat.floor b)
          hk_pos
        linarith [hkb_eq]
      have hL_lt_N : L < (N : ℝ) := by
        rw [show (N : ℝ) = min (((k - 1) * (t + n) : ℕ) : ℝ) ((k * s + (k - 2) * n : ℕ) : ℝ) by
          dsimp only [N]; push_cast; rfl]
        exact lt_min (by linarith) hbr2
      have hX_lb : (k - 1) * t ≤ N := by
        refine le_min (Nat.mul_le_mul_left _ (by omega)) ?_
        have h1 : (((k - 1) * t : ℕ) : ℝ) ≤ (kr - 1) * (nr + a) := by
          rw [show (((k - 1) * t : ℕ) : ℝ) = (kr - 1) * (nr + (Nat.floor a : ℝ)) by
            dsimp only [t, kr, nr]; push_cast [Nat.cast_sub (show 1 ≤ k by omega)]; ring]
          exact mul_le_mul_of_nonneg_left (by linarith [Nat.floor_le ha_nn]) hk1_pos.le
        have h2 : (kr - 1) * (nr + a) ≤ L := by
          rw [hL_eq, mul_add, hka_eq]; have := mul_le_mul_of_nonneg_left hnr hk1_pos.le; linarith
        exact_mod_cast le_of_lt (lt_of_le_of_lt (h1.trans h2) hbr2)
      have hY_lb : k * s ≤ N := by
        refine le_min ?_ (Nat.le_add_right _ _)
        rcases eq_or_lt_of_le hk with rfl | hk3
        · have h2b : 2 * b = a := by
            have : (2 * b) ^ 2 = a ^ 2 := by
              dsimp only [a, b, kr]; rw [mul_pow, mul_pow, mul_pow,
                Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; ring
            nlinarith
          have : 2 * Nat.floor b ≤ Nat.floor a :=
            Nat.le_floor (by push_cast; linarith [Nat.floor_le hb_nn, h2b])
          dsimp only [s, t]; omega
        · have hkr3 : (3 : ℝ) ≤ kr := by dsimp only [kr]; exact_mod_cast (show 3 ≤ k by omega)
          have h1 : ((k * s : ℕ) : ℝ) ≤ kr * (nr + b) := by
            rw [show ((k * s : ℕ) : ℝ) = kr * (nr + (Nat.floor b : ℝ)) by
              dsimp only [s, kr, nr]; push_cast; ring]
            exact mul_le_mul_of_nonneg_left (by linarith [Nat.floor_le hb_nn]) hk_pos.le
          have h2 : kr * (nr + b) ≤ L + 1 := by
            rw [hL_eq, mul_add, hkb_eq]
            have := mul_le_mul_of_nonneg_left hnr (show (0 : ℝ) ≤ kr - 2 by linarith); linarith
          exact_mod_cast le_of_lt (lt_of_le_of_lt (h1.trans h2) hbr1)
      obtain ⟨dx, hdx, hdx_sum⟩ := exists_bounded_sum (k - 1) n (N - (k - 1) * t) (by
        have h1 : N ≤ (k - 1) * (t + n) := min_le_left _ _
        have h2 : (k - 1) * (t + n) = (k - 1) * t + (k - 1) * n := mul_add _ _ _; omega)
      obtain ⟨dy, hdy, hdy_sum⟩ := exists_bounded_sum (k - 1 - 1) n (N - k * s) (by
        have h1 : N ≤ k * s + (k - 2) * n := min_le_right _ _
        rw [show k - 1 - 1 = k - 2 by omega]; omega)
      have hgen := example_small_general (p := k - 1) (q := k) (n := n) (t := t) (s := s) (N := N)
        (by omega) (by omega) (by omega) hns hst hdiv dx hdx dy hdy (by omega) (by omega)
      rw [bipartiteRamseyNumber_congr_fin (by omega : k - 1 + k = r)] at hgen
      exact (show (Nat.ceil L : ℕ∞) ≤ ((N + 1 : ℕ) : ℕ∞) by
        exact_mod_cast Nat.ceil_le.mpr (by push_cast; linarith)).trans hgen

/-- Example 1.11 (`ex:small`): combined even and odd lower bounds on `R_r^{bip}(S_{n, n})` for all
`r ≥ 2`. -/
theorem example_small {r n : ℕ} (hr : 2 ≤ r) :
    (if Even r then
      (((3 * r / 2 - 1) * n + 1 : ℕ) : ℕ∞)
    else
      (Nat.ceil (((r : ℝ) - 1 + Real.sqrt ((r : ℝ) ^ 2 - 1) / 2) * (n : ℝ) -
        ((r : ℝ) + 1) / 2) : ℕ∞)) ≤
      bipartiteRamseyNumber (fun _ : Fin r ↦ doubleStar n n) := by
  split_ifs with heven
  · rcases heven with ⟨k, rfl⟩
    rw [show 3 * (k + k) / 2 = 3 * k by omega,
      bipartiteRamseyNumber_congr_fin (by omega : k + k = 2 * k)]
    exact example_small_even (by omega)
  · rcases Nat.not_even_iff_odd.mp heven with ⟨m, rfl⟩
    have hr_eq : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    have h := example_small_odd (k := m + 1) (n := n) (by omega)
    rw [bipartiteRamseyNumber_congr_fin hr_eq] at h; simpa only [hr_eq] using h

end ExampleSmall

end Papers.arxiv_2403_05677
