module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Daniel Neuen, "Counting
   Small Induced Subgraphs: Hardness via Fourier Analysis", arXiv:2407.07051v3,
   https://arxiv.org/abs/2407.07051. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07051.PrefixAdversary
public import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Sublinear Lower Bounds for `#IndSub(Φ)` and `#_p IndSub(Φ)`

This module establishes unconditional sublinear (`O(n^(1/2))`) Turing machine lower bounds for
induced subgraph counting via tape-prefix indistinguishability (`PrefixAdversary`) and Lucas's
theorem over `ZMod p`:

* `indSub_not_sublinear_rat`, `modIndSub_not_sublinear`: sublinear lower bounds whenever `Φ↓(H) ≠ 0`
  for some `k`-vertex graph `H` with `|E(H)| ≥ 1`.
* `indSub_not_sublinear_k1_rat`, `modIndSub_not_sublinear_k1`: sublinear lower bounds at `k = 1`
  whenever `Φ(K_1) ≠ 0`.
-/

public section

namespace Papers.arxiv_2407_07051

open Cslib.Complexity Turing Turing.MultiTapeTM SimpleGraph Finset
open scoped BigOperators

/-! ### Section 1: Unconditional Sublinear Lower Bounds for `#IndSub(Φ)` and `#_p IndSub(Φ)` -/

section SublinearIndSub

private theorem sublinear_half_lt_two_mul_ge {M n : ℕ} (hn : (M + 2) ^ 2 ≤ n)
    {e : ℝ} (he1 : e ≤ 1 / 2) :
    (M : ℝ) * ((n + 1 : ℕ) : ℝ) ^ e + M < 2 * (n : ℝ) := by
  have h1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
  have hpow : ((n + 1 : ℕ) : ℝ) ^ e ≤ ((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1 he1
  set s : ℝ := ((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)
  have hs_nn : 0 ≤ s := by positivity
  have hs_sq : s ^ 2 = (n : ℝ) + 1 := by
    dsimp only [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hs_ge1 : 1 ≤ s := Real.one_le_rpow h1 (by norm_num)
  have hM2_le_s : (M : ℝ) + 2 ≤ s := by
    have hsq : ((M : ℝ) + 2) ^ 2 ≤ s ^ 2 := by
      have hnR : ((M : ℝ) + 2) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    nlinarith
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by
    have h4 : 4 ≤ (M + 2) ^ 2 := by rw [sq]; nlinarith
    have : 4 ≤ n := h4.trans hn
    exact_mod_cast this
  have hmul : (M : ℝ) * ((n + 1 : ℕ) : ℝ) ^ e ≤ (M : ℝ) * s :=
    mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg M)
  nlinarith

private theorem choose_add_mul_prime_pow_zmod (p : ℕ) [Fact p.Prime] {a b j : ℕ}
    (hb : b < p ^ a) :
    (((b + j * p ^ a).choose b : ℕ) : ZMod p) = 1 := by
  have hmod := Choose.choose_modEq_choose_mul_prod_range_choose (p := p) (n := b + j * p ^ a)
    (k := b) a
  have hdiv_b : b / p ^ a = 0 := Nat.div_eq_of_lt hb
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hprod : ∏ i ∈ Finset.range a,
      ((b + j * p ^ a) / p ^ i % p).choose (b / p ^ i % p) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hia : i < a := Finset.mem_range.mp hi
    have hpow_eq : p ^ a = p ^ i * p ^ (a - i) := by rw [← pow_add, Nat.add_sub_of_le hia.le]
    have hdiv : (b + j * p ^ a) / p ^ i = b / p ^ i + j * p ^ (a - i) := by
      rw [hpow_eq, show j * (p ^ i * p ^ (a - i)) = p ^ i * (j * p ^ (a - i)) by ring,
        Nat.add_mul_div_left _ _ (Nat.pow_pos hp_pos)]
    have hmod_eq : (b + j * p ^ a) / p ^ i % p = b / p ^ i % p := by
      rw [hdiv]
      have hdvd : p ∣ j * p ^ (a - i) := by
        have h1 : 1 ≤ a - i := by omega
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' h1
        rw [hd, pow_succ]
        exact dvd_mul_of_dvd_right (dvd_mul_left p _) j
      obtain ⟨q, hq⟩ := hdvd
      rw [hq, Nat.add_mul_mod_self_left]
    rw [hmod_eq, Nat.choose_self]
  rw [hdiv_b, Nat.choose_zero_right, hprod] at hmod
  have hcast := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hmod
  simpa using hcast

private theorem copyCount_bot_eq_choose {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) :
    G.copyCount (⊥ : SimpleGraph (Fin k)) = (Fintype.card V).choose k := by
  classical
  rw [copyCount_eq_card_filter]
  let S : Finset (Finset V) := Finset.univ.powersetCard k
  rw [← Finset.card_univ, ← Finset.card_powersetCard k (Finset.univ : Finset V)]
  have hbij :
      (Finset.univ.filter fun H' : G.Subgraph =>
        Nonempty ((⊥ : SimpleGraph (Fin k)) ≃g H'.coe)).card
        = S.card := by
    refine Finset.card_bij
      (fun H' _ => H'.verts.toFinset)
      (fun H' hH' => ?_)
      (fun H₁ hH₁ H₂ hH₂ heq => ?_)
      (fun A hA => ?_)
    · obtain ⟨e⟩ := (Finset.mem_filter.mp hH').2
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      have hcard := Fintype.card_congr e.symm.toEquiv
      simp only [Fintype.card_fin] at hcard
      rw [← Set.toFinset_card H'.verts] at hcard
      exact hcard
    · obtain ⟨e₁⟩ := (Finset.mem_filter.mp hH₁).2
      obtain ⟨e₂⟩ := (Finset.mem_filter.mp hH₂).2
      have hv : H₁.verts = H₂.verts := by
        ext x; simpa using Finset.ext_iff.mp heq x
      have hadj (H' : G.Subgraph) (e : (⊥ : SimpleGraph (Fin k)) ≃g H'.coe) (u v : V) :
          ¬ H'.Adj u v := by
        intro h
        have h' : H'.coe.Adj ⟨u, H'.edge_vert h⟩ ⟨v, H'.edge_vert h.symm⟩ := h
        exact e.symm.map_rel_iff.mpr h'
      ext u v
      · exact Set.ext_iff.mp hv u
      · simp [hadj H₁ e₁ u v, hadj H₂ e₂ u v]
    · rw [Finset.mem_powersetCard] at hA
      let H' : G.Subgraph :=
        { verts := (A : Set V)
          Adj := fun _ _ => False
          adj_sub := fun h => h.elim
          edge_vert := fun h => h.elim
          symm := ⟨fun _ _ h => h.elim⟩ }
      refine ⟨H', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ext x; simp [H']⟩
      have hcard : Fintype.card H'.verts = k := by
        simpa [H'] using hA.2
      let eqv : Fin k ≃ H'.verts := (Fintype.equivFinOfCardEq hcard).symm
      exact ⟨{ toEquiv := eqv, map_rel_iff' := by intro _ _; simp [H'] }⟩
  exact hbij

private theorem card_edgeFinset_induced_range_encEdges {k n : ℕ} (hn : k ≤ n)
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] :
    (by classical exact #(⟨List.range n,
      encEdgesOfFin H⟩ : Cslib.Complexity.Graph).induced.edgeFinset)
      = #H.edgeFinset := by
  classical
  set G : Cslib.Complexity.Graph := ⟨List.range n, encEdgesOfFin H⟩
  let emb : Fin k ↪ {v : ℕ // v ∈ G.vertices} :=
    ⟨fun i => ⟨i.1, List.mem_range.mpr (lt_of_lt_of_le i.2 hn)⟩,
     fun _ _ h => Fin.ext (congrArg Subtype.val h)⟩
  have hadj_iff (u v : {v : ℕ // v ∈ G.vertices}) :
      G.induced.Adj u v ↔
        ∃ (i j : Fin k), i.1 = u.1 ∧ j.1 = v.1 ∧ H.Adj i j := by
    rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
    simp only [G, mem_encEdgesOfFin_iff]
    constructor
    · rintro ⟨_, ⟨hu, hv, _, hij⟩ | ⟨hv, hu, _, hij⟩⟩
      · exact ⟨⟨u.1, hu⟩, ⟨v.1, hv⟩, rfl, rfl, hij⟩
      · exact ⟨⟨u.1, hu⟩, ⟨v.1, hv⟩, rfl, rfl, hij.symm⟩
    · rintro ⟨i, j, hi, hj, hij⟩
      have hne : u.1 ≠ v.1 := by rw [← hi, ← hj]; exact Fin.val_ne_of_ne hij.ne
      have hu : u.1 < k := hi ▸ i.2
      have hv : v.1 < k := hj ▸ j.2
      have hij' : H.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩ := by
        have h1 : (⟨u.1, hu⟩ : Fin k) = i := Fin.ext hi.symm
        have h2 : (⟨v.1, hv⟩ : Fin k) = j := Fin.ext hj.symm
        rwa [h1, h2]
      refine ⟨hne, ?_⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · left; exact ⟨hu, hv, hlt, hij'⟩
      · right; exact ⟨hv, hu, hgt, hij'.symm⟩
  symm
  refine Finset.card_bij
    (fun e _ => e.map emb)
    (fun e he => ?_)
    (fun e₁ _ e₂ _ heq => Sym2.map.injective emb.injective heq)
    (fun e he => ?_)
  · induction e using Sym2.ind with
    | _ i j =>
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      exact (hadj_iff _ _).mpr ⟨i, j, rfl, rfl, he⟩
  · induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset] at he
      obtain ⟨i, j, hi, hj, hij⟩ := (hadj_iff u v).mp he
      refine ⟨s(i, j), SimpleGraph.mem_edgeFinset.mpr (show s(i, j) ∈ H.edgeSet from hij), ?_⟩
      exact congrArg₂ (fun a b => s(a, b)) (Subtype.ext hi) (Subtype.ext hj)

private theorem copyCount_range_encEdges_of_ge {k n : ℕ} (hn : k ≤ n)
    (H_min F : SimpleGraph (Fin k)) [DecidableRel H_min.Adj] [DecidableRel F.Adj]
    (hge : #H_min.edgeFinset ≤ #F.edgeFinset) :
    (⟨List.range n, encEdgesOfFin H_min⟩ : Cslib.Complexity.Graph).induced.copyCount F =
      by
        classical
        exact if Nonempty (F ≃g H_min) then
          (n - (Finset.univ.filter fun v : Fin k => ∃ w, H_min.Adj v w).card).choose
            (k - (Finset.univ.filter fun v : Fin k => ∃ w, H_min.Adj v w).card)
        else 0 := by
  classical
  set G : Cslib.Complexity.Graph := ⟨List.range n, encEdgesOfFin H_min⟩
  set Gind := G.induced
  let emb : Fin k ↪ {v : ℕ // v ∈ G.vertices} :=
    ⟨fun i => ⟨i.1, List.mem_range.mpr (lt_of_lt_of_le i.2 hn)⟩,
     fun _ _ h => Fin.ext (congrArg Subtype.val h)⟩
  have hadj_iff (u v : {v : ℕ // v ∈ G.vertices}) :
      Gind.Adj u v ↔ ∃ (i j : Fin k), i.1 = u.1 ∧ j.1 = v.1 ∧ H_min.Adj i j := by
    rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
    simp only [G, mem_encEdgesOfFin_iff]
    constructor
    · rintro ⟨_, ⟨hu, hv, _, hij⟩ | ⟨hv, hu, _, hij⟩⟩
      · exact ⟨⟨u.1, hu⟩, ⟨v.1, hv⟩, rfl, rfl, hij⟩
      · exact ⟨⟨u.1, hu⟩, ⟨v.1, hv⟩, rfl, rfl, hij.symm⟩
    · rintro ⟨i, j, hi, hj, hij⟩
      have hne : u.1 ≠ v.1 := by rw [← hi, ← hj]; exact Fin.val_ne_of_ne hij.ne
      have hu : u.1 < k := hi ▸ i.2
      have hv : v.1 < k := hj ▸ j.2
      have hij' : H_min.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩ := by
        have h1 : (⟨u.1, hu⟩ : Fin k) = i := Fin.ext hi.symm
        have h2 : (⟨v.1, hv⟩ : Fin k) = j := Fin.ext hj.symm
        rwa [h1, h2]
      refine ⟨hne, ?_⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · left; exact ⟨hu, hv, hlt, hij'⟩
      · right; exact ⟨hv, hu, hgt, hij'.symm⟩
  let S_noniso : Finset (Fin k) := Finset.univ.filter fun v => ∃ w, H_min.Adj v w
  let S_V : Finset {v : ℕ // v ∈ G.vertices} := S_noniso.map emb
  -- Any subgraph `H'` of `Gind` with `F ≃g H'.coe` must contain ALL edges of `Gind` and hence
  -- all vertices of `S_V`, and therefore `H'.coe ≃g H_min`.
  have hsub_full (H' : Gind.Subgraph) (iso : F ≃g H'.coe) :
      (∀ u v, H'.Adj u v ↔ Gind.Adj u v) ∧ S_V ⊆ H'.verts.toFinset ∧
        H'.verts.toFinset.card = k ∧ Nonempty (H'.coe ≃g H_min) := by
    have hcard_H' : #H'.edgeSet.toFinset = #F.edgeFinset := by
      have h1 : #H'.coe.edgeFinset = #F.edgeFinset := by
        rw [← iso.card_edgeFinset_eq]
      rw [← h1]
      symm
      refine Finset.card_bij
        (fun e _ => e.map (Function.Embedding.subtype (fun v => v ∈ H'.verts)))
        (fun e he => ?_)
        (fun e₁ _ e₂ _ heq =>
          Sym2.map.injective
            (Function.Embedding.injective (Function.Embedding.subtype (fun v => v ∈ H'.verts)))
            heq)
        (fun e he => ?_)
      · induction e using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeFinset] at he
          exact Set.mem_toFinset.mpr he
      · induction e using Sym2.ind with
        | _ u v =>
          rw [Set.mem_toFinset] at he
          refine ⟨s(⟨u, H'.edge_vert he⟩, ⟨v, H'.edge_vert he.symm⟩),
            SimpleGraph.mem_edgeFinset.mpr he, rfl⟩
    have hsub_edges : H'.edgeSet.toFinset ⊆ Gind.edgeFinset := fun e he => by
      induction e using Sym2.ind with
      | _ u v =>
        exact SimpleGraph.mem_edgeFinset.mpr (H'.adj_sub (Set.mem_toFinset.mp he))
    have hGcard : #Gind.edgeFinset = #H_min.edgeFinset :=
      card_edgeFinset_induced_range_encEdges hn H_min
    have hedge_eq : H'.edgeSet.toFinset = Gind.edgeFinset :=
      Finset.eq_of_subset_of_card_le hsub_edges (by omega)
    have hadj_eq (u v : {v : ℕ // v ∈ G.vertices}) : H'.Adj u v ↔ Gind.Adj u v := by
      have := Finset.ext_iff.mp hedge_eq s(u, v)
      simpa [SimpleGraph.mem_edgeFinset] using this
    have hSV_sub : S_V ⊆ H'.verts.toFinset := by
      intro u hu
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨j, hij⟩ := (Finset.mem_filter.mp hi).2
      have hGadj : Gind.Adj (emb i) (emb j) := (hadj_iff _ _).mpr ⟨i, j, rfl, rfl, hij⟩
      exact Set.mem_toFinset.mpr (H'.edge_vert ((hadj_eq _ _).mpr hGadj))
    have hcard_verts : H'.verts.toFinset.card = k := by
      have := Fintype.card_congr iso.symm.toEquiv
      simpa only [Fintype.card_fin, Set.toFinset_card] using this
    -- Construct `H'.coe ≃g H_min`: map `S_V` back via `emb⁻¹` and bijection the isolated remainder.
    let R_H : Finset {v : ℕ // v ∈ G.vertices} := H'.verts.toFinset \ S_V
    let R_k : Finset (Fin k) := Finset.univ \ S_noniso
    have hR_card : Fintype.card R_H = Fintype.card R_k := by
      rw [Fintype.card_coe, Fintype.card_coe, Finset.card_sdiff, Finset.inter_eq_left.mpr hSV_sub,
        Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_map, hcard_verts]
    let eqR : R_H ≃ R_k := Fintype.equivOfCardEq hR_card
    let hbij_to (u : H'.verts) : Fin k :=
      if h : u.1 ∈ S_V then (Finset.mem_map.mp h).choose
      else (eqR ⟨u.1, Finset.mem_sdiff.mpr ⟨Set.mem_toFinset.mpr u.2, h⟩⟩).1
    have hbij_to_SV {i : Fin k} (hi : i ∈ S_noniso) (hu : emb i ∈ H'.verts) :
        hbij_to ⟨emb i, hu⟩ = i := by
      have hmem : emb i ∈ S_V := Finset.mem_map.mpr ⟨i, hi, rfl⟩
      dsimp only [hbij_to]
      rw [dite_eq_left hmem]
      exact emb.injective (Finset.mem_map.mp hmem).choose_spec.2
    have hbij_to_mem_S {u : H'.verts} (hu : u.1 ∈ S_V) : hbij_to u ∈ S_noniso := by
      dsimp only [hbij_to]; rw [dite_eq_left hu]; exact (Finset.mem_map.mp hu).choose_spec.1
    have hbij_to_not_mem_S {u : H'.verts} (hu : u.1 ∉ S_V) : hbij_to u ∉ S_noniso := by
      dsimp only [hbij_to]; rw [dite_eq_right hu]
      exact (Finset.mem_sdiff.mp (eqR ⟨u.1, Finset.mem_sdiff.mpr ⟨Set.mem_toFinset.mpr u.2,
        hu⟩⟩).2).2
    have hbij_inj : Function.Injective hbij_to := by
      intro u v heq
      by_cases hu : u.1 ∈ S_V <;> by_cases hv : v.1 ∈ S_V
      · have h1 := (Finset.mem_map.mp hu).choose_spec.2
        have h2 := (Finset.mem_map.mp hv).choose_spec.2
        dsimp only [hbij_to] at heq
        rw [dite_eq_left hu, dite_eq_left hv] at heq
        exact Subtype.ext (by rw [← h1, heq, h2])
      · exact absurd (heq ▸ hbij_to_mem_S hu) (hbij_to_not_mem_S hv)
      · exact absurd (heq.symm ▸ hbij_to_mem_S hv) (hbij_to_not_mem_S hu)
      · dsimp only [hbij_to] at heq
        rw [dite_eq_right hu, dite_eq_right hv] at heq
        have hsub := eqR.injective (Subtype.ext heq)
        exact Subtype.ext (congrArg (Subtype.val : R_H → {v : ℕ // v ∈ G.vertices}) hsub)
    have hcard_H'_eq : Fintype.card H'.verts = Fintype.card (Fin k) := by
      rw [Fintype.card_fin, ← Set.toFinset_card]; exact hcard_verts
    let eqv : H'.verts ≃ Fin k :=
      Equiv.ofBijective hbij_to ((Fintype.bijective_iff_injective_and_card hbij_to).mpr
        ⟨hbij_inj, hcard_H'_eq⟩)
    have hiso_Hmin : H'.coe ≃g H_min :=
      { toEquiv := eqv
        map_rel_iff' := by
          intro u v
          change H_min.Adj (hbij_to u) (hbij_to v) ↔ H'.Adj u.1 v.1
          rw [hadj_eq]
          constructor
          · intro hadj
            have huS : hbij_to u ∈ S_noniso :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hbij_to v, hadj⟩⟩
            have hvS : hbij_to v ∈ S_noniso :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hbij_to u, hadj.symm⟩⟩
            have huV : u.1 ∈ S_V := by
              by_contra hnot; exact hbij_to_not_mem_S hnot huS
            have hvV : v.1 ∈ S_V := by
              by_contra hnot; exact hbij_to_not_mem_S hnot hvS
            have hu_eq : emb (hbij_to u) = u.1 := by
              dsimp only [hbij_to]; rw [dite_eq_left huV]
              exact (Finset.mem_map.mp huV).choose_spec.2
            have hv_eq : emb (hbij_to v) = v.1 := by
              dsimp only [hbij_to]; rw [dite_eq_left hvV]
              exact (Finset.mem_map.mp hvV).choose_spec.2
            exact (hadj_iff _ _).mpr ⟨hbij_to u, hbij_to v,
              congrArg Subtype.val hu_eq, congrArg Subtype.val hv_eq, hadj⟩
          · intro hadj
            obtain ⟨i, j, hi, hj, hij⟩ := (hadj_iff _ _).mp hadj
            have hiS : i ∈ S_noniso := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hij⟩⟩
            have hjS : j ∈ S_noniso := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hij.symm⟩⟩
            have hu_eq : u = ⟨emb i, by rw [show emb i = u.1 from Subtype.ext hi]; exact u.2⟩ :=
              Subtype.ext (Subtype.ext hi.symm)
            have hv_eq : v = ⟨emb j, by rw [show emb j = v.1 from Subtype.ext hj]; exact v.2⟩ :=
              Subtype.ext (Subtype.ext hj.symm)
            rw [hu_eq, hv_eq, hbij_to_SV hiS, hbij_to_SV hjS]
            exact hij }
    exact ⟨hadj_eq, hSV_sub, hcard_verts, ⟨hiso_Hmin⟩⟩
  rw [copyCount_eq_card_filter]
  split_ifs with hiso
  · obtain ⟨eF⟩ := hiso
    let Pool : Finset {v : ℕ // v ∈ G.vertices} := Finset.univ \ S_V
    have hPool_card : Pool.card = n - S_noniso.card := by
      have hVcard : Fintype.card {v : ℕ // v ∈ G.vertices} = n := by
        rw [← Finset.card_univ]
        have hnd : G.vertices.Nodup := List.nodup_range
        have h1 : (Finset.univ : Finset {v : ℕ // v ∈ G.vertices}).card =
            G.vertices.toFinset.card :=
          Finset.card_bij (fun x _ => x.1) (fun x _ => List.mem_toFinset.mpr x.2)
            (fun _ _ _ _ h => Subtype.ext h) (fun y hy => ⟨⟨y, List.mem_toFinset.mp hy⟩,
              Finset.mem_univ _, rfl⟩)
        rw [h1, List.toFinset_card_of_nodup hnd, List.length_range]
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hVcard, Finset.card_map]
    rw [← hPool_card, ← Finset.card_powersetCard (k - S_noniso.card) Pool]
    refine Finset.card_bij
      (fun H' _ => H'.verts.toFinset \ S_V)
      (fun H' hH' => ?_)
      (fun H₁ hH₁ H₂ hH₂ heq => ?_)
      (fun A hA => ?_)
    · obtain ⟨iso⟩ := (Finset.mem_filter.mp hH').2
      obtain ⟨_, hSV, hcard, _⟩ := hsub_full H' iso
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl, ?_⟩
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSV, Finset.card_map, hcard]
    · obtain ⟨iso₁⟩ := (Finset.mem_filter.mp hH₁).2
      obtain ⟨iso₂⟩ := (Finset.mem_filter.mp hH₂).2
      obtain ⟨hadj₁, hSV₁, _, _⟩ := hsub_full H₁ iso₁
      obtain ⟨hadj₂, hSV₂, _, _⟩ := hsub_full H₂ iso₂
      have hv : H₁.verts.toFinset = H₂.verts.toFinset := by
        rw [← Finset.sdiff_union_of_subset hSV₁, ← Finset.sdiff_union_of_subset hSV₂, heq]
      ext u v
      · simpa using Finset.ext_iff.mp hv u
      · rw [hadj₁, hadj₂]
    · rw [Finset.mem_powersetCard] at hA
      have hdisj : Disjoint A S_V := Finset.sdiff_disjoint.mono_left hA.1
      let Vset : Finset {v : ℕ // v ∈ G.vertices} := A ∪ S_V
      let H' : Gind.Subgraph :=
        { verts := (Vset : Set _)
          Adj := Gind.Adj
          adj_sub := fun h => h
          edge_vert := fun {u v} hadj => by
            obtain ⟨i, j, hi, hj, hij⟩ := (hadj_iff u v).mp hadj
            have hiS : i ∈ S_noniso := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hij⟩⟩
            have hu_mem : u ∈ S_V := Finset.mem_map.mpr ⟨i, hiS, Subtype.ext hi⟩
            exact Finset.mem_coe.mpr (Finset.mem_union_right A hu_mem)
          symm := ⟨fun _ _ h => h.symm⟩ }
      have hS_le_k : S_noniso.card ≤ k := by
        simpa only [Fintype.card_fin] using Finset.card_le_univ S_noniso
      have hVcard : Vset.card = k := by
        rw [Finset.card_union_of_disjoint hdisj, hA.2, Finset.card_map]
        omega
      -- Show `H'.coe ≃g H_min`, hence `F ≃g H'.coe`.
      let R_k : Finset (Fin k) := Finset.univ \ S_noniso
      have hA_card : Fintype.card A = Fintype.card R_k := by
        rw [Fintype.card_coe, Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ,
          Finset.card_univ, Fintype.card_fin, hA.2]
      let eqA : A ≃ R_k := Fintype.equivOfCardEq hA_card
      let toH (u : H'.verts) : Fin k :=
        if h : u.1 ∈ S_V then (Finset.mem_map.mp h).choose
        else (eqA ⟨u.1, by
          have hu : u.1 ∈ A ∪ S_V := Finset.mem_coe.mp u.2
          rcases Finset.mem_union.mp hu with h1 | h2
          · exact h1
          · exact absurd h2 h⟩).1
      have hto_SV {i : Fin k} (hi : i ∈ S_noniso) (hu : emb i ∈ H'.verts) :
          toH ⟨emb i, hu⟩ = i := by
        have hm : emb i ∈ S_V := Finset.mem_map.mpr ⟨i, hi, rfl⟩
        dsimp only [toH]; rw [dite_eq_left hm]
        exact emb.injective (Finset.mem_map.mp hm).choose_spec.2
      have hto_memS {u : H'.verts} (hu : u.1 ∈ S_V) : toH u ∈ S_noniso := by
        dsimp only [toH]; rw [dite_eq_left hu]; exact (Finset.mem_map.mp hu).choose_spec.1
      have hto_notS {u : H'.verts} (hu : u.1 ∉ S_V) : toH u ∉ S_noniso := by
        dsimp only [toH]; rw [dite_eq_right hu]
        exact (Finset.mem_sdiff.mp (eqA _).2).2
      have hto_inj : Function.Injective toH := by
        intro u v heq
        by_cases hu : u.1 ∈ S_V <;> by_cases hv : v.1 ∈ S_V
        · have h1 := (Finset.mem_map.mp hu).choose_spec.2
          have h2 := (Finset.mem_map.mp hv).choose_spec.2
          dsimp only [toH] at heq; rw [dite_eq_left hu, dite_eq_left hv] at heq
          exact Subtype.ext (by rw [← h1, heq, h2])
        · exact absurd (heq ▸ hto_memS hu) (hto_notS hv)
        · exact absurd (heq.symm ▸ hto_memS hv) (hto_notS hu)
        · dsimp only [toH] at heq; rw [dite_eq_right hu, dite_eq_right hv] at heq
          exact Subtype.ext
            (congrArg (Subtype.val : A → {v : ℕ // v ∈ G.vertices})
              (eqA.injective (Subtype.ext heq)))
      let eqv : H'.verts ≃ Fin k :=
        Equiv.ofBijective toH ((Fintype.bijective_iff_injective_and_card toH).mpr
          ⟨hto_inj, by rw [Fintype.card_fin]; simpa [H'] using hVcard⟩)
      have hiso_Hmin : H'.coe ≃g H_min :=
        { toEquiv := eqv
          map_rel_iff' := by
            intro u v
            change H_min.Adj (toH u) (toH v) ↔ Gind.Adj u.1 v.1
            constructor
            · intro hadj
              have huS : toH u ∈ S_noniso :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨toH v, hadj⟩⟩
              have hvS : toH v ∈ S_noniso :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨toH u, hadj.symm⟩⟩
              have huV : u.1 ∈ S_V := by by_contra hnot; exact hto_notS hnot huS
              have hvV : v.1 ∈ S_V := by by_contra hnot; exact hto_notS hnot hvS
              have hu_eq : emb (toH u) = u.1 := by
                dsimp only [toH]; rw [dite_eq_left huV]
                exact (Finset.mem_map.mp huV).choose_spec.2
              have hv_eq : emb (toH v) = v.1 := by
                dsimp only [toH]; rw [dite_eq_left hvV]
                exact (Finset.mem_map.mp hvV).choose_spec.2
              exact (hadj_iff _ _).mpr ⟨toH u, toH v,
                congrArg Subtype.val hu_eq, congrArg Subtype.val hv_eq, hadj⟩
            · intro hadj
              obtain ⟨i, j, hi, hj, hij⟩ := (hadj_iff _ _).mp hadj
              have hiS : i ∈ S_noniso := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hij⟩⟩
              have hjS : j ∈ S_noniso := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hij.symm⟩⟩
              have hu_eq : u = ⟨emb i, by rw [show emb i = u.1 from Subtype.ext hi]; exact u.2⟩ :=
                Subtype.ext (Subtype.ext hi.symm)
              have hv_eq : v = ⟨emb j, by rw [show emb j = v.1 from Subtype.ext hj]; exact v.2⟩ :=
                Subtype.ext (Subtype.ext hj.symm)
              rw [hu_eq, hv_eq, hto_SV hiS, hto_SV hjS]
              exact hij }
      refine ⟨H', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨eF.trans hiso_Hmin.symm⟩⟩, ?_⟩
      ext x
      simp only [H', Vset, Finset.mem_sdiff, Set.mem_toFinset, Finset.mem_coe, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2, hnS⟩
        · exact h1
        · exact absurd h2 hnS
      · intro hx; exact ⟨Or.inl hx, Finset.disjoint_left.mp hdisj hx⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro H' _ ⟨iso⟩
    obtain ⟨_, _, _, ⟨iso2⟩⟩ := hsub_full H' iso
    exact hiso ⟨iso.trans iso2⟩

private theorem indSubCount_sub_empty_eq_altEnum_mul_choose {R : Type*} [CommRing R] {k : ℕ}
    {Φ : GraphInvariant R} (hΦ : Φ.IsKVertex k)
    (H_min : SimpleGraph (Fin k)) [DecidableRel H_min.Adj]
    (hmin_pos : 1 ≤ #H_min.edgeFinset)
    (hmin : ∀ F : SimpleGraph (Fin k),
      1 ≤ (by classical exact #F.edgeFinset) →
      (by classical exact #F.edgeFinset) < #H_min.edgeFinset → Φ.altEnum F = 0)
    {n : ℕ} (hn : k ≤ n) :
    Φ.indSubCount (⟨List.range n, encEdgesOfFin H_min⟩ : Cslib.Complexity.Graph).induced -
      Φ.indSubCount (⟨List.range n, []⟩ : Cslib.Complexity.Graph).induced =
      Φ.altEnum H_min *
        (((n - (Finset.univ.filter fun v : Fin k => ∃ w, H_min.Adj v w).card).choose
          (k - (Finset.univ.filter fun v : Fin k => ∃ w, H_min.Adj v w).card) : ℕ) : R) := by
  classical
  rw [indSubCount_eq_sum_altEnum_mul_copyCount hΦ, indSubCount_eq_sum_altEnum_mul_copyCount hΦ,
    ← Finset.sum_sub_distrib]
  set uMin : UnlabeledGraph k := Quotient.mk (isoSetoid k) H_min
  rw [Finset.sum_eq_single uMin]
  · have hcoeff : Φ.altEnumInvariant.onUnlabeled k uMin = Φ.altEnum H_min := by
      rw [GraphInvariant.onUnlabeled_mk, ← GraphInvariant.eval_fin,
        GraphInvariant.altEnumInvariant_eval]
    have hE_eq : #uMin.out.edgeFinset = #H_min.edgeFinset := by
      have iso := (isoSetoid_r_iff.mp (Quotient.mk_out H_min)).some
      exact iso.card_edgeFinset_eq
    have hiso_out : Nonempty (uMin.out ≃g H_min) := isoSetoid_r_iff.mp (Quotient.mk_out H_min)
    have hc1 := copyCount_range_encEdges_of_ge hn H_min uMin.out (le_of_eq hE_eq.symm)
    rw [ite_eq_left hiso_out] at hc1
    have hc0 : (⟨List.range n, []⟩ : Cslib.Complexity.Graph).induced.copyCount uMin.out = 0 := by
      rw [copyCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro H' _ ⟨iso⟩
      have hne : uMin.out.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨e, he⟩ := hne
      induction e using Sym2.ind with
      | _ i j =>
        have hij := SimpleGraph.mem_edgeFinset.mp he
        have hadj := H'.adj_sub (iso.map_rel_iff.mpr hij)
        rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj] at hadj
        simp at hadj
    rw [← Quotient.out_eq uMin, unlabeledCopyCount_mk, unlabeledCopyCount_mk]
    rw [Quotient.out_eq uMin, hcoeff, hc1, hc0, Nat.cast_zero, mul_zero, sub_zero]
  · intro u _ hne
    by_cases h0 : #u.out.edgeFinset = 0
    · have hbot : u.out = ⊥ := by
        ext a b
        simp only [SimpleGraph.bot_adj, iff_false]
        intro h
        have hm := SimpleGraph.mem_edgeFinset.mpr (show s(a, b) ∈ u.out.edgeSet from h)
        have hpos := Finset.card_pos.mpr ⟨s(a, b), hm⟩
        omega
      rw [← Quotient.out_eq u, unlabeledCopyCount_mk, unlabeledCopyCount_mk,
        hbot, copyCount_bot_eq_choose, copyCount_bot_eq_choose]
      have hcard_eq :
          Fintype.card {v : ℕ // v ∈ (⟨List.range n, encEdgesOfFin H_min⟩ :
            Cslib.Complexity.Graph).vertices} =
          Fintype.card {v : ℕ // v ∈ (⟨List.range n, []⟩ : Cslib.Complexity.Graph).vertices} := rfl
      rw [hcard_eq, sub_self]
    · by_cases hlt : #u.out.edgeFinset < #H_min.edgeFinset
      · have hzero : Φ.altEnum u.out = 0 := hmin u.out (by omega) hlt
        have hcoeff : Φ.altEnumInvariant.onUnlabeled k u = 0 := by
          have : u = Quotient.mk (isoSetoid k) u.out := (Quotient.out_eq u).symm
          rw [this, GraphInvariant.onUnlabeled_mk, ← GraphInvariant.eval_fin,
            GraphInvariant.altEnumInvariant_eval]
          exact hzero
        rw [hcoeff, zero_mul, zero_mul, sub_self]
      · have hge : #H_min.edgeFinset ≤ #u.out.edgeFinset := by omega
        have hnotiso : ¬ Nonempty (u.out ≃g H_min) := by
          intro h
          apply hne
          rw [← Quotient.out_eq u]
          exact Quotient.sound (isoSetoid_r_iff.mpr h)
        have hc1 := copyCount_range_encEdges_of_ge hn H_min u.out hge
        rw [ite_eq_right hnotiso] at hc1
        have hc0 : (⟨List.range n, []⟩ : Cslib.Complexity.Graph).induced.copyCount u.out = 0 := by
          rw [copyCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro H' _ ⟨iso⟩
          have hne' : u.out.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨e, he⟩ := hne'
          induction e using Sym2.ind with
          | _ i j =>
            have hij := SimpleGraph.mem_edgeFinset.mp he
            have hadj := H'.adj_sub (iso.map_rel_iff.mpr hij)
            rw [Cslib.Complexity.Graph.induced_adj,
              Cslib.Complexity.Graph.toSimpleGraph_adj] at hadj
            simp at hadj
        rw [← Quotient.out_eq u, unlabeledCopyCount_mk, unlabeledCopyCount_mk,
          hc1, hc0, Nat.cast_zero, mul_zero, sub_self]
  · intro h; exact absurd (Finset.mem_univ uMin) h

private theorem exists_min_edge_altEnum_ne_zero {R : Type*} [CommRing R] {k : ℕ}
    {Φ : GraphInvariant R}
    (hex : ∃ H : SimpleGraph (Fin k), 1 ≤ (by classical exact #H.edgeFinset) ∧ Φ.altEnum H ≠ 0) :
    ∃ H_min : SimpleGraph (Fin k),
      1 ≤ (by classical exact #H_min.edgeFinset) ∧ Φ.altEnum H_min ≠ 0 ∧
      ∀ F : SimpleGraph (Fin k),
        1 ≤ (by classical exact #F.edgeFinset) →
        (by classical exact #F.edgeFinset) < (by classical exact #H_min.edgeFinset) →
        Φ.altEnum F = 0 := by
  classical
  let P : ℕ → Prop :=
    fun m => ∃ H : SimpleGraph (Fin k), #H.edgeFinset = m ∧ 1 ≤ m ∧ Φ.altEnum H ≠ 0
  have hP : ∃ m, P m := by
    obtain ⟨H, h1, hne⟩ := hex
    exact ⟨#H.edgeFinset, H, rfl, h1, hne⟩
  set m := Nat.find hP
  obtain ⟨H_min, hE, h1, hne⟩ := Nat.find_spec hP
  refine ⟨H_min, hE ▸ h1, hne, fun F hF1 hFlt => ?_⟩
  by_contra hFne
  have hle : m ≤ #F.edgeFinset := Nat.find_min' hP ⟨F, rfl, hF1, hFne⟩
  omega

/-- Shared prefix-adversary witness for `G₁ = ⟨List.range n, []⟩` vs.
`G₂ = ⟨List.range n ++ R₂, E₂⟩`. -/
private theorem range_prefix_sep_witness {β : Type*} {f : Cslib.Complexity.Graph → β}
    {M n : ℕ} {e : ℝ} (hn : (M + 2) ^ 2 ≤ n) (he1 : e ≤ 1 / 2)
    (R₂ : List ℕ) (E₂ : List (ℕ × ℕ))
    (hneq : f ⟨List.range n, []⟩ ≠ f ⟨List.range n ++ R₂, E₂⟩) :
    ∃ (G₁ G₂ : Cslib.Complexity.Graph) (L : ℕ),
      (encGraph G₁).take L = (encGraph G₂).take L ∧
      L ≤ (encGraph G₁).length ∧ L ≤ (encGraph G₂).length ∧
      (M : ℝ) * (G₁.distinctVertices.length + 1 : ℝ) ^ e + (M : ℝ) < (L : ℝ) ∧
      f G₁ ≠ f G₂ := by
  let G₁ : Cslib.Complexity.Graph := ⟨List.range n, []⟩
  let G₂ : Cslib.Complexity.Graph := ⟨List.range n ++ R₂, E₂⟩
  obtain ⟨htake, hL1, hL2⟩ := take_encGraph_eq_of_vertices_prefix (G₁ := G₁) (G₂ := G₂)
    (P := List.range n) (R₁ := []) (R₂ := R₂) (by simp [G₁]) (by simp [G₂])
  rw [List.length_range] at htake hL1 hL2
  refine ⟨G₁, G₂, 2 * n, htake, hL1, hL2, ?_, hneq⟩
  have hdv : G₁.distinctVertices.length = n := by
    rw [Cslib.Complexity.Graph.length_distinctVertices]
    simp [G₁, List.toFinset_card_of_nodup List.nodup_range]
  rw [hdv]
  simpa [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] using
    sublinear_half_lt_two_mul_ge hn he1

/-- Unconditional sublinear (`O(n^(1/2))`) lower bound for `#IndSub(Φ)` over `ℚ` whenever `Φ` has
some `k`-vertex graph `H` with `|E(H)| ≥ 1` and `Φ↓(H) ≠ 0`. -/
theorem indSub_not_sublinear_rat {k : ℕ} {Φ : GraphInvariant ℚ} (hΦ : Φ.IsKVertex k)
    (hex : ∃ H : SimpleGraph (Fin k), 1 ≤ (by classical exact #H.edgeFinset) ∧ Φ.altEnum H ≠ 0)
    {e : ℝ} (he1 : e ≤ 1 / 2) :
    ¬ ComputableInTimeO (fun G : Cslib.Complexity.Graph => Φ.indSubCount G.induced)
        encGraph encRat (fun G => (G.distinctVertices.length + 1 : ℝ) ^ e) := by
  classical
  obtain ⟨H_min, hmin_pos, hmin_ne, hmin⟩ := exists_min_edge_altEnum_ne_zero hex
  refine not_computableInTimeO_of_prefix_sep (fun _ => by positivity) fun M => ?_
  set n := max ((M + 2) ^ 2) k
  have hn_M : (M + 2) ^ 2 ≤ n := le_max_left _ _
  have hn_k : k ≤ n := le_max_right _ _
  refine range_prefix_sep_witness hn_M he1 [] (encEdgesOfFin H_min) ?_
  intro heq
  rw [List.append_nil] at heq
  have hdiff := indSubCount_sub_empty_eq_altEnum_mul_choose hΦ H_min hmin_pos hmin hn_k
  rw [heq, sub_self] at hdiff
  have hr_le : (Finset.univ.filter fun v : Fin k => ∃ w, H_min.Adj v w).card ≤ k := by
    simpa only [Fintype.card_fin] using
      Finset.card_le_univ (Finset.univ.filter fun v : Fin k => ∃ w, H_min.Adj v w)
  have hch_pos : 0 < (n - (Finset.univ.filter fun v : Fin k => ∃ w, H_min.Adj v w).card).choose
      (k - (Finset.univ.filter fun v : Fin k => ∃ w, H_min.Adj v w).card) :=
    Nat.choose_pos (by omega)
  have hch_ne : (((n - (Finset.univ.filter fun v : Fin k => ∃ w, H_min.Adj v w).card).choose
      (k - (Finset.univ.filter fun v : Fin k => ∃ w, H_min.Adj v w).card) : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hch_pos.ne'
  exact mul_ne_zero hmin_ne hch_ne hdiff.symm

/-- Unconditional sublinear (`O(n^(1/2))`) lower bound for `#_p IndSub(Φ)` over `ZMod p` whenever
`Φ` has some `k`-vertex graph `H` with `|E(H)| ≥ 1` and `Φ↓(H) ≠ 0` in `ZMod p`. -/
theorem modIndSub_not_sublinear {p k : ℕ} [Fact p.Prime] {Φ : GraphInvariant (ZMod p)}
    (hΦ : Φ.IsKVertex k)
    (hex : ∃ H : SimpleGraph (Fin k), 1 ≤ (by classical exact #H.edgeFinset) ∧ Φ.altEnum H ≠ 0)
    {e : ℝ} (he1 : e ≤ 1 / 2) :
    ¬ ComputableInTimeO (fun G : Cslib.Complexity.Graph => Φ.indSubCount G.induced)
        encGraph (encZMod p) (fun G => (G.distinctVertices.length + 1 : ℝ) ^ e) := by
  classical
  obtain ⟨H_min, hmin_pos, hmin_ne, hmin⟩ := exists_min_edge_altEnum_ne_zero hex
  refine not_computableInTimeO_of_prefix_sep (fun _ => by positivity) fun M => ?_
  set a := k + 1
  set j := (M + 2) ^ 2 + 1
  set n := k + j * p ^ a
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpa_gt : k < p ^ a := by
    have h1 : k < 2 ^ a := Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by decide) (by omega))
    exact h1.trans_le (Nat.pow_le_pow_left hp2 a)
  have hpa_ge1 : 1 ≤ p ^ a := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hn_M : (M + 2) ^ 2 ≤ n := by
    have h1 : j ≤ j * p ^ a := Nat.le_mul_of_pos_right j hpa_ge1
    have h2 : (M + 2) ^ 2 ≤ j := by dsimp only [j]; omega
    calc (M + 2) ^ 2 ≤ j := h2
      _ ≤ j * p ^ a := h1
      _ ≤ n := by dsimp only [n]; omega
  have hn_k : k ≤ n := by dsimp only [n]; omega
  refine range_prefix_sep_witness hn_M he1 [] (encEdgesOfFin H_min) ?_
  intro heq
  rw [List.append_nil] at heq
  have hdiff := indSubCount_sub_empty_eq_altEnum_mul_choose hΦ H_min hmin_pos hmin hn_k
  rw [heq, sub_self] at hdiff
  set r := (Finset.univ.filter fun v : Fin k => ∃ w, H_min.Adj v w).card
  have hr_le : r ≤ k := by
    simpa only [Fintype.card_fin] using
      Finset.card_le_univ (Finset.univ.filter fun v : Fin k => ∃ w, H_min.Adj v w)
  have hsub_eq : n - r = (k - r) + j * p ^ a := by dsimp only [n]; omega
  have hkr_lt : k - r < p ^ a := by omega
  have hch1 : (((n - r).choose (k - r) : ℕ) : ZMod p) = 1 := by
    rw [hsub_eq]; exact choose_add_mul_prime_pow_zmod p hkr_lt
  rw [hch1, mul_one] at hdiff
  exact hmin_ne hdiff.symm

private theorem indSubCount_k1_range {R : Type*} [CommRing R] {Φ : GraphInvariant R}
    (hΦ : Φ.IsKVertex 1) (n : ℕ) :
    Φ.indSubCount (⟨List.range n, []⟩ : Cslib.Complexity.Graph).induced =
      (n : R) * Φ.toFun 1 ⊥ := by
  classical
  set G : Cslib.Complexity.Graph := ⟨List.range n, []⟩
  rw [GraphInvariant.indSubCount_eq_sum_powersetCard hΦ]
  have h1 (S : Finset {v : ℕ // v ∈ G.vertices}) (hS : S.card = 1) :
      Φ.eval (G.induced.induce (S : Set _)) = Φ.toFun 1 ⊥ := by
    have hcard : Fintype.card S = 1 := by rw [Fintype.card_coe]; exact hS
    let e : S ≃ Fin 1 := Fintype.equivFinOfCardEq hcard
    have hiso : G.induced.induce (S : Set _) ≃g (⊥ : SimpleGraph (Fin 1)) :=
      { toEquiv := e
        map_rel_iff' := by
          intro a b
          simp only [SimpleGraph.bot_adj, SimpleGraph.induce_adj,
            Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj, G,
            List.not_mem_nil, or_self, and_false] }
    rw [Φ.eval_congr hiso, Φ.eval_fin]
  have hsum :
      ∑ S ∈ (Finset.univ : Finset {v : ℕ // v ∈ G.vertices}).powersetCard 1,
        Φ.eval (G.induced.induce (S : Set _)) =
      ∑ _S ∈ (Finset.univ : Finset {v : ℕ // v ∈ G.vertices}).powersetCard 1, Φ.toFun 1 ⊥ :=
    Finset.sum_congr rfl fun S hS => h1 S (Finset.mem_powersetCard.mp hS).2
  rw [hsum, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]
  have hVcard : Fintype.card {v : ℕ // v ∈ G.vertices} = n := by
    rw [← Finset.card_univ]
    have h1 : (Finset.univ : Finset {v : ℕ // v ∈ G.vertices}).card = G.vertices.toFinset.card :=
      Finset.card_bij (fun x _ => x.1) (fun x _ => List.mem_toFinset.mpr x.2)
        (fun _ _ _ _ h => Subtype.ext h) (fun y hy => ⟨⟨y, List.mem_toFinset.mp hy⟩,
          Finset.mem_univ _, rfl⟩)
    rw [h1, List.toFinset_card_of_nodup List.nodup_range, List.length_range]
  rw [hVcard, Nat.choose_one_right]

/-- Unconditional sublinear (`O(n^(1/2))`) lower bound at `k = 1` over `ℚ` when `Φ(K_1) ≠ 0`. -/
theorem indSub_not_sublinear_k1_rat {Φ : GraphInvariant ℚ} (hΦ : Φ.IsKVertex 1)
    (hne : Φ.toFun 1 ⊥ ≠ 0) {e : ℝ} (he1 : e ≤ 1 / 2) :
    ¬ ComputableInTimeO (fun G : Cslib.Complexity.Graph => Φ.indSubCount G.induced)
        encGraph encRat (fun G => (G.distinctVertices.length + 1 : ℝ) ^ e) := by
  refine not_computableInTimeO_of_prefix_sep (fun _ => by positivity) fun M => ?_
  set n := (M + 2) ^ 2
  refine range_prefix_sep_witness (M := M) (n := n) le_rfl he1 [n] [] ?_
  rw [← List.range_succ, indSubCount_k1_range hΦ n, indSubCount_k1_range hΦ (n + 1)]
  intro heq
  have hdiff : ((n + 1 : ℕ) : ℚ) * Φ.toFun 1 ⊥ - (n : ℚ) * Φ.toFun 1 ⊥ = 0 := by linarith
  have : Φ.toFun 1 ⊥ = 0 := by push_cast at hdiff; linarith
  exact hne this

/-- Unconditional sublinear (`O(n^(1/2))`) lower bound at `k = 1` over `ZMod p` when
`Φ(K_1) ≠ 0`. -/
theorem modIndSub_not_sublinear_k1 {p : ℕ} [Fact p.Prime] {Φ : GraphInvariant (ZMod p)}
    (hΦ : Φ.IsKVertex 1) (hne : Φ.toFun 1 ⊥ ≠ 0) {e : ℝ} (he1 : e ≤ 1 / 2) :
    ¬ ComputableInTimeO (fun G : Cslib.Complexity.Graph => Φ.indSubCount G.induced)
        encGraph (encZMod p) (fun G => (G.distinctVertices.length + 1 : ℝ) ^ e) := by
  refine not_computableInTimeO_of_prefix_sep (fun _ => by positivity) fun M => ?_
  set n := (M + 2) ^ 2
  refine range_prefix_sep_witness (M := M) (n := n) le_rfl he1 [n] [] ?_
  rw [← List.range_succ, indSubCount_k1_range hΦ n, indSubCount_k1_range hΦ (n + 1)]
  intro heq
  have hsub : ((n + 1 : ℕ) : ZMod p) * Φ.toFun 1 ⊥ - (n : ZMod p) * Φ.toFun 1 ⊥ = 0 :=
    sub_eq_zero.mpr heq.symm
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_sub_cancel_left] at hsub
  exact hne hsub

end SublinearIndSub

end Papers.arxiv_2407_07051
