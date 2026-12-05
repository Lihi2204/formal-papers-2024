module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert P. Streit, Vijay K. Garg, "The
   Polymatroid Representation of a Greedoid, and Associated Galois Connections",
   arXiv:2411.15363, https://arxiv.org/abs/2411.15363. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_15363.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Nodup

/-!
# Greedy Optimization Theory for Greedoids (arXiv:2411.15363)

This module proves the greedy optimization characterizations, optimism implications, contraction
minor closure, and basis-rank contraction identities for language greedoids under standard Lean
axioms:

- Existence of greedy words (`exists_isGreedyWord`)
- Equivalence of linear greedy optimality and the strong exchange property
  (`greedyOptimal_iff_hasStrongExchange`)
- Korte–Lovász characterization of linear greedy optimality via submodularity and closure of the
  basis rank (`greedyOptimal_iff_basisRank_matroid_and_closed`)
- Strong exchange and linear greedy optimality imply optimism
  (`isOptimistic_of_greedyOptimal`, `isOptimistic_of_hasStrongExchange`)
- Closure of strong exchange and linear greedy optimality under contraction minors
  (`hasStrongExchange_flatMinor`, `greedyOptimal_flatMinor`)
- Basis rank of contraction minors of interval greedoids
  (`flatRank_add_minorBasisRank`, `minorBasisRank_eq_sub_flatRank`,
  `minorBasisRank_eq_contract_basisRank`, `minorBasisRank_cast_eq_contractSetFn`).
-/

public section

namespace Papers.arxiv_2411_15363

open PaperLib.Greedoid PaperLib.Greedoid.LanguageGreedoid

variable {α : Type*} [DecidableEq α]

/-! ### Prefix Helpers and Existence of Greedy Words -/

omit [DecidableEq α] in
private theorem take_append_getElem {u : List α} {i : ℕ} (hi : i < u.length) :
    u.take i ++ [u[i]] = u.take (i + 1) := by
  simp

private theorem mem_cont_take_getElem [Fintype α] {G : LanguageGreedoid α} {u : List α}
    (hu : u ∈ G.words) {i : ℕ} (hi : i < u.length) : u[i] ∈ G.cont (u.take i) := by
  rw [G.mem_cont_iff, take_append_getElem hi]
  exact G.mem_of_prefix (List.take_prefix (i + 1) u) hu

private theorem toFinset_take_succ {u : List α} {i : ℕ} (hi : i < u.length) :
    (u.take (i + 1)).toFinset = insert u[i] (u.take i).toFinset := by
  rw [← take_append_getElem hi, List.toFinset_append]
  ext z; simp [or_comm]

private theorem idxOf_getElem_of_nodup {u : List α} (hnd : u.Nodup) {i : ℕ} (hi : i < u.length) :
    u.idxOf u[i] = i :=
  (hnd.getElem_inj_iff (i := u.idxOf u[i]) (j := i)
    (hi := List.idxOf_lt_length_of_mem (List.getElem_mem hi)) (hj := hi)).mp
    (List.getElem_idxOf (List.idxOf_lt_length_of_mem (List.getElem_mem hi)))

private theorem le_idxOf_of_notMem_take {u : List α} {i : ℕ} {y : α}
    (hy_mem : y ∈ u) (hy_not : y ∉ u.take i) : i ≤ u.idxOf y := by
  by_contra hlt; push Not at hlt
  have hlen := List.idxOf_lt_length_of_mem hy_mem
  have hmem : (u.take i)[u.idxOf y]'(by simp [List.length_take]; omega) ∈ u.take i :=
    List.getElem_mem _
  rw [List.getElem_take, List.getElem_idxOf hlen] at hmem
  exact hy_not hmem

private theorem exists_extend_greedy [Fintype α] (G : LanguageGreedoid α) (w : α → ℝ)
    {u : List α} (hu : u ∈ G.words)
    (hpref : ∀ (i : ℕ) (hi : i < u.length), ∀ y ∈ G.cont (u.take i), w (u[i]) ≤ w y) :
    ∃ g : List α, u <+: g ∧ IsGreedyWord G w g := by
  suffices h : ∀ d : ℕ, ∀ u : List α, u ∈ G.words → G.greedoidRank - u.length ≤ d →
      (∀ (i : ℕ) (hi : i < u.length), ∀ y ∈ G.cont (u.take i), w (u[i]) ≤ w y) →
      ∃ g : List α, u <+: g ∧ IsGreedyWord G w g from
    h (G.greedoidRank - u.length) u hu le_rfl hpref
  intro d
  induction d with
  | zero =>
    intro u hu hd hpref
    have hlen : u.length = G.greedoidRank := by have := G.length_le_greedoidRank hu; omega
    exact ⟨u, List.prefix_refl u, (isGreedyWord_def G w u).mpr
      ⟨(G.isBasic_iff_length_eq_greedoidRank).mpr ⟨hu, hlen⟩, hpref⟩⟩
  | succ d ih =>
    intro u hu hd hpref
    by_cases hbas : G.IsBasic u
    · exact ⟨u, List.prefix_refl u, (isGreedyWord_def G w u).mpr ⟨hbas, hpref⟩⟩
    · have hne : (G.cont u).Nonempty := Finset.nonempty_iff_ne_empty.mpr
        (fun hemp ↦ hbas ((G.cont_eq_empty_iff_isBasic hu).mp hemp))
      obtain ⟨x, hx_cont, hx_min⟩ := Finset.exists_min_image (G.cont u) w hne
      have hux : u ++ [x] ∈ G.words := (G.mem_cont_iff).mp hx_cont
      have hlt : u.length < G.greedoidRank := by
        have := G.length_le_greedoidRank hu
        have hne_len : u.length ≠ G.greedoidRank :=
          fun heq ↦ hbas ((G.isBasic_iff_length_eq_greedoidRank).mpr ⟨hu, heq⟩)
        omega
      have hd' : G.greedoidRank - (u ++ [x]).length ≤ d := by
        simp only [List.length_append, List.length_singleton]; omega
      have hpref' : ∀ (i : ℕ) (hi : i < (u ++ [x]).length),
          ∀ y ∈ G.cont ((u ++ [x]).take i), w ((u ++ [x])[i]) ≤ w y := by
        intro i hi y hy
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hil : i < u.length
        · rw [List.take_append_of_le_length (by omega)] at hy
          rw [List.getElem_append_left hil]
          exact hpref i hil y hy
        · have hi_eq : i = u.length := by omega
          subst hi_eq
          simp only [List.take_left', List.getElem_append_right le_rfl, Nat.sub_self,
            List.getElem_cons_zero] at hy ⊢
          exact hx_min y hy
      obtain ⟨g, hpg, hg⟩ := ih (u ++ [x]) hux hd' hpref'
      exact ⟨g, (List.prefix_append u [x]).trans hpg, hg⟩

/-- Every finite language greedoid admits a greedy basic word for every real weighting. -/
theorem exists_isGreedyWord [Fintype α] (G : LanguageGreedoid α) (w : α → ℝ) :
    ∃ u : List α, IsGreedyWord G w u := by
  obtain ⟨g, -, hg⟩ := exists_extend_greedy G w G.nil_mem (fun i hi ↦ by simp at hi)
  exact ⟨g, hg⟩

/-! ### Equivalence of Linear Greedy Optimality and Strong Exchange -/

/-- Linear greedy optimality is equivalent to the strong exchange property. -/
theorem greedyOptimal_iff_hasStrongExchange [Fintype α] (G : LanguageGreedoid α) :
    GreedyOptimal G ↔ HasStrongExchange G := by
  rw [greedyOptimal_def, hasStrongExchange_def]
  constructor
  · intro hGO u v hu hv huv x hx_not hx_cont
    let R₀ : Finset α := (v.toFinset \ u.toFinset) \ G.cont u
    let R₁ : Finset α := (v.toFinset \ u.toFinset) ∩ G.cont u
    let r : ℝ := (G.greedoidRank : ℝ) + 1
    have hr_pos : 0 < r := by positivity
    let w : α → ℝ := fun z ↦
      if z ∈ u then -100 + (u.idxOf z : ℝ) / r
      else if z ∈ R₀ then -3
      else if z = x then -(5 / 2 : ℝ)
      else if z ∈ R₁ then -2
      else 0
    have hux : u ++ [x] ∈ G.words := (G.mem_cont_iff).mp hx_cont
    have hx_not_u : x ∉ u := fun h ↦ hx_not (huv (List.mem_toFinset.mpr h))
    have hx_not_R₀ : x ∉ R₀ := fun h ↦ hx_not (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1
    have hw_x : w x = -(5 / 2 : ℝ) := by simp [w, hx_not_u, hx_not_R₀]
    have hpref : ∀ (i : ℕ) (hi : i < (u ++ [x]).length),
        ∀ y ∈ G.cont ((u ++ [x]).take i), w ((u ++ [x])[i]) ≤ w y := by
      intro i hi y hy
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hil : i < u.length
      · rw [List.take_append_of_le_length (by omega)] at hy
        rw [List.getElem_append_left hil]
        have hw_ui : w u[i] = -100 + (i : ℝ) / r := by
          simp [w, List.getElem_mem hil, idxOf_getElem_of_nodup (G.nodup hu) hil]
        have hy_nt : y ∉ u.take i := G.notMem_of_append_singleton_mem ((G.mem_cont_iff).mp hy)
        by_cases hyu : y ∈ u
        · have hdiv : (i : ℝ) / r ≤ (u.idxOf y : ℝ) / r :=
            div_le_div_of_nonneg_right
              (Nat.cast_le.mpr (le_idxOf_of_notMem_take hyu hy_nt)) hr_pos.le
          have hw_y : w y = -100 + (u.idxOf y : ℝ) / r := by simp [w, hyu]
          linarith
        · have hi_lt_r : (i : ℝ) < r := by
            have := G.length_le_greedoidRank hu
            dsimp only [r]; exact_mod_cast (show i < G.greedoidRank + 1 by omega)
          have hdiv_lt : (i : ℝ) / r < 1 := (div_lt_one hr_pos).mpr hi_lt_r
          have hw_y_ge : (-3 : ℝ) ≤ w y := by
            simp only [w, hyu, ↓reduceIte]; split_ifs <;> norm_num
          linarith
      · have hi_eq : i = u.length := by omega
        subst hi_eq
        simp only [List.take_left', List.getElem_append_right le_rfl, Nat.sub_self,
          List.getElem_cons_zero] at hy ⊢
        rw [hw_x]
        have hy_nu : y ∉ u := G.notMem_of_append_singleton_mem ((G.mem_cont_iff).mp hy)
        have hy_n0 : y ∉ R₀ := fun h ↦ (Finset.mem_sdiff.mp h).2 hy
        simp only [w, hy_nu, hy_n0, ↓reduceIte]; split_ifs <;> norm_num
    obtain ⟨g, hpg, hg⟩ := exists_extend_greedy G w hux hpref
    have hg_bas : G.IsBasic g := ((isGreedyWord_def G w g).mp hg).1
    have hsum_le : ∑ z ∈ g.toFinset, w z ≤ ∑ z ∈ v.toFinset, w z := hGO w g hg v hv
    have hR₀_u : Disjoint u.toFinset R₀ := Finset.disjoint_left.mpr
      (fun z hzu hzR ↦ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzR).1).2 hzu)
    have hR₁_u : Disjoint u.toFinset R₁ := Finset.disjoint_left.mpr
      (fun z hzu hzR ↦ (Finset.mem_sdiff.mp (Finset.mem_inter.mp hzR).1).2 hzu)
    have hR₀_R₁ : Disjoint R₀ R₁ := Finset.disjoint_left.mpr
      (fun z hz₀ hz₁ ↦ (Finset.mem_sdiff.mp hz₀).2 (Finset.mem_inter.mp hz₁).2)
    have hv_part : v.toFinset = u.toFinset ∪ (R₀ ∪ R₁) := by
      ext z; simp only [Finset.mem_union, R₀, R₁, Finset.mem_sdiff, Finset.mem_inter]
      exact ⟨fun hzv ↦ by by_cases hzu : z ∈ u.toFinset <;> by_cases hzc : z ∈ G.cont u <;> tauto,
        fun h ↦ h.elim (fun hzu ↦ huv hzu)
          (fun h' ↦ h'.elim (fun h'' ↦ h''.1.1) (fun h'' ↦ h''.1.1))⟩
    have hw_R₀ : ∀ z ∈ R₀, w z = -3 := fun z hz ↦ by
      have hzu : z ∉ u := fun h ↦
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz).1).2 (List.mem_toFinset.mpr h)
      simp [w, hzu, hz]
    have hw_R₁ : ∀ z ∈ R₁, w z = -2 := fun z hz ↦ by
      have hzu : z ∉ u := fun h ↦
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz).1).2 (List.mem_toFinset.mpr h)
      have hz0 : z ∉ R₀ := Finset.disjoint_right.mp hR₀_R₁ hz
      have hzx : z ≠ x := fun heq ↦
        hx_not (heq ▸ (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz).1).1)
      simp [w, hzu, hz0, hzx, hz]
    have hsum_v : ∑ z ∈ v.toFinset, w z =
        (∑ z ∈ u.toFinset, w z) - 3 * (R₀.card : ℝ) - 2 * (R₁.card : ℝ) := by
      rw [hv_part, Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hR₀_u, hR₁_u⟩),
        Finset.sum_union hR₀_R₁, Finset.sum_congr rfl hw_R₀, Finset.sum_congr rfl hw_R₁,
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
    have hu_sub_g : u.toFinset ⊆ g.toFinset := fun z hz ↦
      List.mem_toFinset.mpr (hpg.subset (List.mem_append_left [x] (List.mem_toFinset.mp hz)))
    have hx_mem_g : x ∈ g.toFinset :=
      List.mem_toFinset.mpr (hpg.subset (List.mem_append_right u (List.mem_singleton_self x)))
    let g₀ : Finset α := g.toFinset ∩ R₀
    let g₁ : Finset α := g.toFinset ∩ R₁
    let S : Finset α := u.toFinset ∪ ({x} ∪ (g₀ ∪ g₁))
    have hS_sub_g : S ⊆ g.toFinset := fun z hz ↦ by
      simp only [S, g₀, g₁, Finset.mem_union, Finset.mem_singleton, Finset.mem_inter] at hz
      rcases hz with hzu | rfl | ⟨hzg, -⟩ | ⟨hzg, -⟩
      · exact hu_sub_g hzu
      · exact hx_mem_g
      · exact hzg
      · exact hzg
    have hdisj_g₀_g₁ : Disjoint g₀ g₁ :=
      hR₀_R₁.mono Finset.inter_subset_right Finset.inter_subset_right
    have hdisj_x_g : Disjoint ({x} : Finset α) (g₀ ∪ g₁) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_union]
      rintro (h | h)
      · exact hx_not_R₀ (Finset.mem_inter.mp h).2
      · exact hx_not (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_inter.mp h).2).1).1
    have hdisj_u_rest : Disjoint u.toFinset ({x} ∪ (g₀ ∪ g₁)) :=
      Finset.disjoint_union_right.mpr
        ⟨Finset.disjoint_singleton_right.mpr (fun h ↦ hx_not_u (List.mem_toFinset.mp h)),
        Finset.disjoint_union_right.mpr ⟨hR₀_u.mono_right Finset.inter_subset_right,
          hR₁_u.mono_right Finset.inter_subset_right⟩⟩
    have hsum_g : ∑ z ∈ g.toFinset, w z =
        (∑ z ∈ u.toFinset, w z) - (5 / 2 : ℝ) - 3 * (g₀.card : ℝ) - 2 * (g₁.card : ℝ) := by
      have hzero : ∑ z ∈ g.toFinset \ S, w z = 0 := Finset.sum_eq_zero (fun z hz ↦ by
        rw [Finset.mem_sdiff] at hz
        have hzu : z ∉ u := fun h ↦ hz.2 (Finset.mem_union_left _ (List.mem_toFinset.mpr h))
        have hzx : z ≠ x := fun h ↦
          hz.2 (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [h])))
        have hz0 : z ∉ R₀ := fun h ↦ hz.2 (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz.1, h⟩))))
        have hz1 : z ∉ R₁ := fun h ↦ hz.2 (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz.1, h⟩))))
        simp [w, hzu, hz0, hzx, hz1])
      rw [← Finset.union_sdiff_of_subset hS_sub_g, Finset.sum_union Finset.disjoint_sdiff, hzero,
        add_zero]
      simp only [S]
      rw [Finset.sum_union hdisj_u_rest, Finset.sum_union hdisj_x_g, Finset.sum_union hdisj_g₀_g₁,
        Finset.sum_singleton, hw_x,
        Finset.sum_congr rfl (fun z hz ↦ hw_R₀ z (Finset.mem_inter.mp hz).2),
        Finset.sum_congr rfl (fun z hz ↦ hw_R₁ z (Finset.mem_inter.mp hz).2),
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
    have hcard_g_eq_v : g.toFinset.card = v.toFinset.card := by
      rw [← G.length_eq_card_toFinset hg_bas.mem, ← G.length_eq_card_toFinset hv.mem,
        hg_bas.length_eq hv]
    have hcard_v : v.toFinset.card = u.toFinset.card + R₀.card + R₁.card := by
      rw [hv_part, Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hR₀_u, hR₁_u⟩),
        Finset.card_union_of_disjoint hR₀_R₁]; omega
    have hcard_S : S.card = u.toFinset.card + 1 + g₀.card + g₁.card := by
      simp only [S]
      rw [Finset.card_union_of_disjoint hdisj_u_rest, Finset.card_union_of_disjoint hdisj_x_g,
        Finset.card_union_of_disjoint hdisj_g₀_g₁, Finset.card_singleton]; omega
    have hcard_le := Finset.card_le_card hS_sub_g
    have hm₀_le : g₀.card ≤ R₀.card := Finset.card_le_card Finset.inter_subset_right
    have hm₁_le : g₁.card ≤ R₁.card := Finset.card_le_card Finset.inter_subset_right
    have hdiff_nat : 3 * (R₀.card - g₀.card) + 2 * (R₁.card - g₁.card) < 3 := by
      have hreal : ((3 * (R₀.card - g₀.card) + 2 * (R₁.card - g₁.card) : ℕ) : ℝ) < 3 := by
        push_cast [Nat.cast_sub hm₀_le, Nat.cast_sub hm₁_le]
        rw [hsum_g, hsum_v] at hsum_le; linarith
      exact_mod_cast hreal
    have hR₀_sub_g : R₀ ⊆ g.toFinset := by
      have hge : g₀ = R₀ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      intro z hz; rw [← hge] at hz; exact (Finset.mem_inter.mp hz).1
    have hR₁_sdiff_card : (R₁ \ g.toFinset).card = 1 := by
      have h1 : (R₁ \ g.toFinset).card + g₁.card = R₁.card := by
        dsimp only [g₁]; rw [Finset.inter_comm]
        exact Finset.card_sdiff_add_card_inter R₁ g.toFinset
      omega
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hR₁_sdiff_card
    have hy_R₁ : y ∈ R₁ :=
      (Finset.mem_sdiff.mp (by rw [hy_eq]; exact Finset.mem_singleton_self y)).1
    have hy_vu : y ∈ v.toFinset \ u.toFinset := (Finset.mem_inter.mp hy_R₁).1
    refine ⟨y, hy_vu, (Finset.mem_inter.mp hy_R₁).2, ?_⟩
    have hins_sub : insert x (v.toFinset.erase y) ⊆ g.toFinset := fun z hz ↦ by
      rw [Finset.mem_insert, Finset.mem_erase] at hz
      rcases hz with rfl | ⟨hzy, hzv⟩
      · exact hx_mem_g
      · rw [hv_part, Finset.mem_union, Finset.mem_union] at hzv
        rcases hzv with hzu | hz₀ | hz₁
        · exact hu_sub_g hzu
        · exact hR₀_sub_g hz₀
        · by_contra hzg
          have : z ∈ R₁ \ g.toFinset := Finset.mem_sdiff.mpr ⟨hz₁, hzg⟩
          rw [hy_eq, Finset.mem_singleton] at this; exact hzy this
    have hy_v : y ∈ v.toFinset := (Finset.mem_sdiff.mp hy_vu).1
    have hx_ne : x ∉ v.toFinset.erase y := fun h ↦ hx_not (Finset.mem_of_mem_erase h)
    have hcard_ins : (insert x (v.toFinset.erase y)).card = g.toFinset.card := by
      rw [Finset.card_insert_of_notMem hx_ne, Finset.card_erase_of_mem hy_v, hcard_g_eq_v]
      have := Finset.card_pos.mpr ⟨y, hy_v⟩; omega
    rw [Finset.eq_of_subset_of_card_le hins_sub hcard_ins.ge]
    exact G.toFinset_mem_feasibleSupports hg_bas.mem
  · intro hSE w u hu v hv
    obtain ⟨hu_bas, hu_min⟩ := (isGreedyWord_def G w u).mp hu
    have hstep : ∀ k ≤ u.length, ∃ v' : List α, G.IsBasic v' ∧
        (u.take k).toFinset ⊆ v'.toFinset ∧ ∑ x ∈ v'.toFinset, w x ≤ ∑ x ∈ v.toFinset, w x := by
      intro k
      induction k with
      | zero => intro _; exact ⟨v, hv, by simp, le_rfl⟩
      | succ k ih =>
        intro hk
        obtain ⟨v₁, hv₁, hsub₁, hsum₁⟩ := ih (by omega)
        have hlt : k < u.length := by omega
        by_cases hmem : u[k] ∈ v₁.toFinset
        · refine ⟨v₁, hv₁, ?_, hsum₁⟩
          rw [toFinset_take_succ hlt]; exact Finset.insert_subset hmem hsub₁
        · have htm := G.mem_of_prefix (List.take_prefix k u) hu_bas.mem
          obtain ⟨y, hy_sd, hy_c, hsupp⟩ :=
            hSE (u.take k) v₁ htm hv₁ hsub₁ u[k] hmem (mem_cont_take_getElem hu_bas.mem hlt)
          obtain ⟨v₂, hv₂_mem, hv₂_eq⟩ := (G.mem_feasibleSupports_iff).mp hsupp
          have hy_v₁ : y ∈ v₁.toFinset := (Finset.mem_sdiff.mp hy_sd).1
          have hy_nt : y ∉ (u.take k).toFinset := (Finset.mem_sdiff.mp hy_sd).2
          have huk_ne : u[k] ∉ v₁.toFinset.erase y := fun h ↦ hmem (Finset.mem_of_mem_erase h)
          have hv₂_card : v₂.toFinset.card = v₁.toFinset.card := by
            rw [hv₂_eq, Finset.card_insert_of_notMem huk_ne, Finset.card_erase_of_mem hy_v₁]
            have := Finset.card_pos.mpr ⟨y, hy_v₁⟩; omega
          have hv₂_bas : G.IsBasic v₂ := (G.isBasic_iff_length_eq_greedoidRank).mpr
            ⟨hv₂_mem, by rw [G.length_eq_card_toFinset hv₂_mem, hv₂_card,
              ← G.length_eq_card_toFinset hv₁.mem, hv₁.length_eq_greedoidRank]⟩
          have hsub₂ : (u.take (k + 1)).toFinset ⊆ v₂.toFinset := by
            rw [toFinset_take_succ hlt, hv₂_eq]
            exact Finset.insert_subset (Finset.mem_insert_self _ _) (fun z hz ↦
              Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                ⟨fun heq ↦ hy_nt (heq ▸ hz), hsub₁ hz⟩))
          have hw_le : w u[k] ≤ w y := hu_min k hlt y hy_c
          have hsum₂ : ∑ x ∈ v₂.toFinset, w x ≤ ∑ x ∈ v₁.toFinset, w x := by
            rw [hv₂_eq, Finset.sum_insert huk_ne]
            have := Finset.add_sum_erase v₁.toFinset w hy_v₁; linarith
          exact ⟨v₂, hv₂_bas, hsub₂, hsum₂.trans hsum₁⟩
    obtain ⟨v', hv', hsub, hsum⟩ := hstep u.length le_rfl
    rw [List.take_length] at hsub
    have hcard_eq : u.toFinset.card = v'.toFinset.card := by
      rw [← G.length_eq_card_toFinset hu_bas.mem, ← G.length_eq_card_toFinset hv'.mem,
        hu_bas.length_eq hv']
    rwa [Finset.eq_of_subset_of_card_le hsub hcard_eq.ge]

/-! ### Korte–Lovász Characterization of Greedy Optimality -/

private theorem sum_neg_const_ite (s T : Finset α) (c : ℝ) :
    ∑ a ∈ s, (if a ∈ T then -c else (0 : ℝ)) = -c * ((s ∩ T).card : ℝ) := by
  simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
  have h : s.filter (fun a ↦ a ∈ T) = s ∩ T := by ext a; simp
  rw [h]; ring

private theorem greedy_pair_card_inter [Fintype α] {G : LanguageGreedoid α}
    (hGO : GreedyOptimal G) {X Y : Finset α} (hXY : X ⊆ Y) {u : List α}
    (hu : IsGreedyWord G (fun a ↦
      (if a ∈ X then -((G.greedoidRank : ℝ) + 1) else 0) + (if a ∈ Y then -1 else 0)) u) :
    (u.toFinset ∩ X).card = G.basisRank X ∧ (u.toFinset ∩ Y).card = G.basisRank Y := by
  let M : ℝ := (G.greedoidRank : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  let w : α → ℝ := fun a ↦ (if a ∈ X then -M else 0) + (if a ∈ Y then -1 else 0)
  let w' : α → ℝ := fun a ↦ if a ∈ Y then -1 else 0
  obtain ⟨hu_bas, hu_min⟩ := (isGreedyWord_def G w u).mp hu
  have hGO' := (greedyOptimal_def G).mp hGO
  have hu' : IsGreedyWord G w' u := (isGreedyWord_def G w' u).mpr ⟨hu_bas, fun i hi y hy ↦ by
    have hle := hu_min i hi y hy
    by_cases hyY : y ∈ Y
    · have hwy : w y ≤ -1 := by simp only [w, hyY, ↓reduceIte]; split_ifs <;> linarith
      have huY : u[i] ∈ Y := by
        by_contra hnot
        have : w u[i] = 0 := by simp [w, show u[i] ∉ X from fun h ↦ hnot (hXY h), hnot]
        linarith
      simp [w', hyY, huY]
    · simp only [w', hyY, ↓reduceIte]; split_ifs <;> norm_num⟩
  have hsum_w' : ∀ s : Finset α, ∑ a ∈ s, w' a = -((s ∩ Y).card : ℝ) := fun s ↦ by
    have h := sum_neg_const_ite s Y 1; simpa only [w', neg_mul, one_mul] using h
  have hsum_w : ∀ s : Finset α, ∑ a ∈ s, w a = -M * ((s ∩ X).card : ℝ) - ((s ∩ Y).card : ℝ) :=
    fun s ↦ by
      simp only [w, Finset.sum_add_distrib, sum_neg_const_ite]; ring
  obtain ⟨vY, hvY, hvY_card⟩ := G.exists_basic_card_inter_eq_basisRank Y
  have hY_eq : (u.toFinset ∩ Y).card = G.basisRank Y := by
    have h1 := G.card_inter_le_basisRank hu_bas.mem Y
    have h2 := hGO' w' u hu' vY hvY
    rw [hsum_w', hsum_w', hvY_card] at h2
    have h3 : G.basisRank Y ≤ (u.toFinset ∩ Y).card :=
      Nat.cast_le.mp (show (G.basisRank Y : ℝ) ≤ _ by linarith)
    omega
  obtain ⟨vX, hvX, hvX_card⟩ := G.exists_basic_card_inter_eq_basisRank X
  have hX_eq : (u.toFinset ∩ X).card = G.basisRank X := by
    have h1 := G.card_inter_le_basisRank hu_bas.mem X
    have h2 := hGO' w u hu vX hvX
    rw [hsum_w, hsum_w, hvX_card] at h2
    have huY_le : (u.toFinset ∩ Y).card ≤ G.greedoidRank := by
      calc (u.toFinset ∩ Y).card ≤ u.toFinset.card := Finset.card_le_card Finset.inter_subset_left
        _ = u.length := (G.length_eq_card_toFinset hu_bas.mem).symm
        _ = G.greedoidRank := hu_bas.length_eq_greedoidRank
    have hlt : ((G.basisRank X - (u.toFinset ∩ X).card : ℕ) : ℝ) < 1 := by
      rw [Nat.cast_sub h1]
      have hnonneg : (0 : ℝ) ≤ ((vX.toFinset ∩ Y).card : ℝ) := by positivity
      have huY_lt : ((u.toFinset ∩ Y).card : ℝ) < M := by
        dsimp only [M]; exact_mod_cast (show (u.toFinset ∩ Y).card < G.greedoidRank + 1 by omega)
      nlinarith
    have hzero : G.basisRank X - (u.toFinset ∩ X).card < 1 := by exact_mod_cast hlt
    omega
  exact ⟨hX_eq, hY_eq⟩

private theorem rankClosure_idemp_of_mem [Fintype α] (G : LanguageGreedoid α)
    {u : List α} (hu : u ∈ G.words) :
    G.rankClosure (G.rankClosure u.toFinset) = G.rankClosure u.toFinset := by
  let C : Finset α := G.rankClosure u.toFinset
  have hrank_C : G.rank C = u.length := by
    apply le_antisymm
    · by_contra hgt; push Not at hgt
      obtain ⟨δ, hδ_mem, hδ_sub, hδ_len⟩ := G.exists_word_length_eq_rank C
      obtain ⟨x, hx_δ, _, hux⟩ := G.exchange_notMem hδ_mem hu (by omega)
      exact (G.mem_rankClosure_toFinset_iff hu x).mp (hδ_sub (List.mem_toFinset.mpr hx_δ))
        ((G.mem_cont_iff).mpr hux)
    · exact G.length_le_rank hu (G.subset_rankClosure u.toFinset)
  apply Finset.Subset.antisymm _ (G.subset_rankClosure C)
  intro y hy
  rw [G.mem_rankClosure_iff] at hy ⊢
  have hle1 := G.rank_mono (Finset.subset_insert y u.toFinset)
  have hle2 := G.rank_mono (Finset.insert_subset_insert y (G.subset_rankClosure u.toFinset))
  rw [hy, hrank_C] at hle2
  rw [G.rank_toFinset hu] at hle1 ⊢; omega

omit [DecidableEq α] in
private theorem sum_le_sum_of_card_filter_le {A B : Finset α} {w : α → ℝ}
    (hcard : A.card = B.card)
    (h : ∀ t : ℝ, (B.filter (fun x ↦ w x ≤ t)).card ≤ (A.filter (fun x ↦ w x ≤ t)).card) :
    ∑ x ∈ A, w x ≤ ∑ x ∈ B, w x := by
  classical
  suffices key : ∀ n : ℕ, ∀ A B : Finset α, A.card = n → B.card = n →
      (∀ t : ℝ, (B.filter (fun x ↦ w x ≤ t)).card ≤ (A.filter (fun x ↦ w x ≤ t)).card) →
      ∑ x ∈ A, w x ≤ ∑ x ∈ B, w x from key A.card A B rfl hcard.symm h
  intro n
  induction n with
  | zero => intro A B hA hB _; rw [Finset.card_eq_zero.mp hA, Finset.card_eq_zero.mp hB]
  | succ k ih =>
    intro A B hA hB hfilt
    obtain ⟨a, haA, ha_max⟩ := Finset.exists_max_image A w (Finset.card_pos.mp (by omega))
    obtain ⟨b, hbB, hb_max⟩ := Finset.exists_max_image B w (Finset.card_pos.mp (by omega))
    have hwa_le : w a ≤ w b := by
      by_contra hlt; push Not at hlt
      have hB_all : B.filter (fun x ↦ w x ≤ w b) = B :=
        Finset.filter_true_of_mem (fun x hx ↦ hb_max x hx)
      have hA_sub : A.filter (fun x ↦ w x ≤ w b) ⊆ A.erase a := fun x hx ↦ by
        rw [Finset.mem_filter] at hx
        exact Finset.mem_erase.mpr ⟨fun heq ↦ by rw [heq] at hx; linarith, hx.1⟩
      have h1 := hfilt (w b); rw [hB_all, hB] at h1
      have h2 := Finset.card_le_card hA_sub; rw [Finset.card_erase_of_mem haA, hA] at h2; omega
    have hA' : (A.erase a).card = k := by rw [Finset.card_erase_of_mem haA, hA]; omega
    have hB' : (B.erase b).card = k := by rw [Finset.card_erase_of_mem hbB, hB]; omega
    have hfilt' : ∀ t : ℝ, ((B.erase b).filter (fun x ↦ w x ≤ t)).card ≤
        ((A.erase a).filter (fun x ↦ w x ≤ t)).card := by
      intro t
      by_cases ht : t < w a
      · have hAeq : (A.erase a).filter (fun x ↦ w x ≤ t) = A.filter (fun x ↦ w x ≤ t) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun h ↦ ⟨h.1.2, h.2⟩,
            fun h ↦ ⟨⟨fun heq ↦ by rw [heq] at h; linarith, h.1⟩, h.2⟩⟩
        rw [hAeq]
        exact (Finset.card_le_card
          (Finset.filter_subset_filter _ (Finset.erase_subset b B))).trans (hfilt t)
      · push Not at ht
        have hAall : (A.erase a).filter (fun x ↦ w x ≤ t) = A.erase a :=
          Finset.filter_true_of_mem (fun x hx ↦ (ha_max x (Finset.mem_of_mem_erase hx)).trans ht)
        rw [hAall, hA', ← hB']
        exact Finset.card_le_card (Finset.filter_subset _ _)
    have hsum' := ih (A.erase a) (B.erase b) hA' hB' hfilt'
    rw [← Finset.add_sum_erase A w haA, ← Finset.add_sum_erase B w hbB]; linarith

/-- Korte–Lovász characterization of greedy optimality: the greedy algorithm solves every linear
minimization over basic words if and only if the basis rank is a polymatroid (matroid) rank
function and every rank-closed set is basis-rank-closed. -/
theorem greedyOptimal_iff_basisRank_matroid_and_closed [Fintype α] (G : LanguageGreedoid α) :
    GreedyOptimal G ↔
      IsPolymatroidFn (fun X ↦ (G.basisRank X : ℝ)) ∧
        ∀ X : Finset α, G.rankClosure X = X →
          ∀ z : α, z ∉ X → G.basisRank (insert z X) = G.basisRank X + 1 := by
  constructor
  · intro hGO
    refine ⟨?_, ?_⟩
    · rw [isPolymatroidFn_iff]
      refine ⟨by simp [G.basisRank_empty],
        fun X Y hXY ↦ Nat.cast_le.mpr (G.basisRank_mono hXY), ?_⟩
      rw [TauCeti.isSubmodular_def]
      intro A B
      let w : α → ℝ := fun a ↦
        (if a ∈ A ∩ B then -((G.greedoidRank : ℝ) + 1) else 0) + (if a ∈ A ∪ B then -1 else 0)
      obtain ⟨u, hu⟩ := exists_isGreedyWord G w
      have hu_bas : G.IsBasic u := ((isGreedyWord_def G w u).mp hu).1
      obtain ⟨hInter, hUnion⟩ := greedy_pair_card_inter hGO
        (Finset.inter_subset_left.trans Finset.subset_union_left : A ∩ B ⊆ A ∪ B) hu
      have hcard_nat : G.basisRank (A ∪ B) + G.basisRank (A ∩ B) ≤
          G.basisRank A + G.basisRank B := by
        rw [← hUnion, ← hInter]
        have heq1 : (u.toFinset ∩ A) ∪ (u.toFinset ∩ B) = u.toFinset ∩ (A ∪ B) :=
          (Finset.inter_union_distrib_left u.toFinset A B).symm
        have heq2 : (u.toFinset ∩ A) ∩ (u.toFinset ∩ B) = u.toFinset ∩ (A ∩ B) := by
          ext x; simp [and_left_comm]
        have hmod := Finset.card_union_add_card_inter (u.toFinset ∩ A) (u.toFinset ∩ B)
        rw [heq1, heq2] at hmod
        have hA := G.card_inter_le_basisRank hu_bas.mem A
        have hB := G.card_inter_le_basisRank hu_bas.mem B; omega
      exact_mod_cast hcard_nat
    · intro X hX z hz
      have hrank_lt : G.rank X < G.rank (insert z X) := by
        have hle := G.rank_mono (Finset.subset_insert z X)
        have hne : G.rank (insert z X) ≠ G.rank X :=
          fun heq ↦ hz (hX ▸ (G.mem_rankClosure_iff).mpr heq)
        omega
      obtain ⟨a, ha_mem, ha_sub, ha_len⟩ := G.exists_word_length_eq_rank (insert z X)
      let M : ℝ := (G.greedoidRank : ℝ) + 1
      let w : α → ℝ := fun y ↦ (if y ∈ X then -M else 0) + (if y ∈ insert z X then -1 else 0)
      obtain ⟨u, hu⟩ := exists_isGreedyWord G w
      obtain ⟨hu_bas, hu_min⟩ := (isGreedyWord_def G w u).mp hu
      obtain ⟨hX_eq, hY_eq⟩ := greedy_pair_card_inter hGO (Finset.subset_insert z X) hu
      have hex_not_X : ∃ i : ℕ, ∃ hi : i < u.length, u[i] ∉ X := by
        by_contra hall; push Not at hall
        have hu_sub_X : u.toFinset ⊆ X := fun y hy ↦ by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hy); exact hall i hi
        have h1 := G.length_le_rank hu_bas.mem hu_sub_X
        have h2 := G.length_le_greedoidRank ha_mem
        rw [hu_bas.length_eq_greedoidRank] at h1; omega
      classical
      let m : ℕ := Nat.find hex_not_X
      have hm_lt : m < u.length := (Nat.find_spec hex_not_X).1
      have hm_not_X : u[m] ∉ X := (Nat.find_spec hex_not_X).2
      have htake_sub : (u.take m).toFinset ⊆ X := fun y hy ↦ by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hy)
        have hj_lt : j < m := by simp only [List.length_take] at hj; omega
        have hj_X : u[j] ∈ X := by
          by_contra hnot; exact Nat.find_min hex_not_X hj_lt ⟨by omega, hnot⟩
        simpa [List.getElem_take] using hj_X
      have htm : u.take m ∈ G.words := G.mem_of_prefix (List.take_prefix m u) hu_bas.mem
      have htake_len_lt : (u.take m).length < a.length := by
        have := G.length_le_rank htm htake_sub; omega
      obtain ⟨y, hy_a, _, hy_ext⟩ := G.exchange_notMem ha_mem htm htake_len_lt
      have hy_cont : y ∈ G.cont (u.take m) := (G.mem_cont_iff).mpr hy_ext
      have hy_eq_z : y = z := by
        rcases Finset.mem_insert.mp (ha_sub (List.mem_toFinset.mpr hy_a)) with rfl | hyX
        · rfl
        · exfalso
          have hle := hu_min m hm_lt y hy_cont
          have hwy : w y = -M - 1 := by simp [w, hyX]; ring
          have hwm : -1 ≤ w u[m] := by simp only [w, hm_not_X, ↓reduceIte]; split_ifs <;> linarith
          have hM_pos : 0 < M := by positivity
          linarith
      have hwm_le : w u[m] ≤ w z := hu_min m hm_lt z (hy_eq_z ▸ hy_cont)
      have hwz : w z = -1 := by simp [w, hz]
      have hum_eq_z : u[m] = z := by
        by_contra hne
        have hni : u[m] ∉ insert z X := by rw [Finset.mem_insert]; push Not; exact ⟨hne, hm_not_X⟩
        have : w u[m] = 0 := by simp only [w, hm_not_X, hni, ↓reduceIte, add_zero]
        linarith
      have hz_mem_u : z ∈ u.toFinset := by
        rw [← hum_eq_z, List.mem_toFinset]; exact List.getElem_mem hm_lt
      rw [← hY_eq, ← hX_eq, Finset.inter_insert_of_mem hz_mem_u,
        Finset.card_insert_of_notMem (fun h ↦ hz (Finset.mem_inter.mp h).2)]
  · rintro ⟨hb, hclosed⟩
    rw [greedyOptimal_def]
    intro w u hu v hv
    obtain ⟨hu_bas, hu_min⟩ := (isGreedyWord_def G w u).mp hu
    have hthresh : ∀ t : ℝ, (u.toFinset.filter (fun x ↦ w x ≤ t)).card =
        G.basisRank (Finset.univ.filter (fun x ↦ w x ≤ t)) := by
      intro t
      let S : Finset α := Finset.univ.filter (fun x ↦ w x ≤ t)
      have hind : ∀ j ≤ u.length, G.basisRank ((u.take j).toFinset ∪ S) =
          ((u.take j).toFinset \ S).card + G.basisRank S := by
        intro j
        induction j with
        | zero => intro _; simp
        | succ j ih =>
          intro hj
          have hlt : j < u.length := by omega
          have hih := ih (by omega)
          rw [toFinset_take_succ hlt]
          by_cases hmem : u[j] ∈ S
          · rw [Finset.insert_union, Finset.insert_eq_of_mem (Finset.mem_union_right _ hmem),
              Finset.insert_sdiff_of_mem _ hmem, hih]
          · have htm := G.mem_of_prefix (List.take_prefix j u) hu_bas.mem
            have hcont := mem_cont_take_getElem hu_bas.mem hlt
            have huj_nt : u[j] ∉ (u.take j).toFinset := by
              rw [List.mem_toFinset]
              exact G.notMem_of_append_singleton_mem ((G.mem_cont_iff).mp hcont)
            let C : Finset α := G.rankClosure (u.take j).toFinset
            have hS_sub_C : S ⊆ C := fun a ha ↦ by
              rw [G.mem_rankClosure_toFinset_iff htm]
              intro ha_cont
              have hwa_le : w a ≤ t := (Finset.mem_filter.mp ha).2
              have hwt_lt : t < w u[j] := by
                have : ¬ (w u[j] ≤ t) := fun hle ↦
                  hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
                linarith
              have hgreedy := hu_min j hlt a ha_cont; linarith
            have huj_not_C : u[j] ∉ C := by
              rw [G.mem_rankClosure_toFinset_iff htm]; push Not; exact hcont
            have hC_inc := hclosed C (rankClosure_idemp_of_mem G htm) u[j] huj_not_C
            have hmr := hb.marginalReturn_le_of_subset
              (Finset.union_subset (G.subset_rankClosure _) hS_sub_C) u[j]
            rw [marginalReturn_def, marginalReturn_def, hC_inc, Nat.cast_add, Nat.cast_one] at hmr
            have hge : G.basisRank ((u.take j).toFinset ∪ S) + 1 ≤
                G.basisRank (insert u[j] ((u.take j).toFinset ∪ S)) := by
              have hreal : ((G.basisRank ((u.take j).toFinset ∪ S) + 1 : ℕ) : ℝ) ≤
                  (G.basisRank (insert u[j] ((u.take j).toFinset ∪ S)) : ℝ) := by
                push_cast; linarith
              exact Nat.cast_le.mp hreal
            have hle := G.basisRank_insert_le ((u.take j).toFinset ∪ S) u[j]
            rw [Finset.insert_union, Finset.insert_sdiff_of_notMem _ hmem,
              Finset.card_insert_of_notMem (fun h ↦ huj_nt (Finset.mem_sdiff.mp h).1)]
            omega
      have hfull := hind u.length le_rfl
      rw [List.take_length] at hfull
      have hb_top : G.basisRank (u.toFinset ∪ S) = u.toFinset.card := by
        apply le_antisymm
        · rw [← G.length_eq_card_toFinset hu_bas.mem, hu_bas.length_eq_greedoidRank]
          exact G.basisRank_le_greedoidRank _
        · calc u.toFinset.card = u.length := (G.length_eq_card_toFinset hu_bas.mem).symm
            _ = G.basisRank u.toFinset := (G.basisRank_toFinset hu_bas.mem).symm
            _ ≤ G.basisRank (u.toFinset ∪ S) := G.basisRank_mono Finset.subset_union_left
      have hsplit := Finset.card_sdiff_add_card_inter u.toFinset S
      have hfilt_eq : u.toFinset.filter (fun x ↦ w x ≤ t) = u.toFinset ∩ S := by ext x; simp [S]
      rw [hfilt_eq]; change (u.toFinset ∩ S).card = G.basisRank S; omega
    apply sum_le_sum_of_card_filter_le
    · rw [← G.length_eq_card_toFinset hu_bas.mem, ← G.length_eq_card_toFinset hv.mem,
        hu_bas.length_eq hv]
    · intro t
      rw [hthresh t]
      have hfilt_eq : v.toFinset.filter (fun x ↦ w x ≤ t) =
          v.toFinset ∩ Finset.univ.filter (fun x ↦ w x ≤ t) := by ext x; simp
      rw [hfilt_eq]; exact G.card_inter_le_basisRank hv.mem _

/-! ### Strong Exchange Implies Optimism -/

/-- Every greedoid on which the greedy algorithm solves all linear optimizations is optimistic. -/
theorem isOptimistic_of_greedyOptimal [Fintype α] {G : LanguageGreedoid α}
    (hGO : GreedyOptimal G) : IsOptimistic G := by
  rw [isOptimistic_def]
  intro x hx u hu
  by_cases hxu : x ∈ u
  · have hlt := List.idxOf_lt_length_of_mem hxu
    refine ⟨u.idxOf x, hlt.le, ?_⟩
    have hmem := mem_cont_take_getElem hu.mem hlt
    rwa [List.getElem_idxOf hlt] at hmem
  · by_contra hno; push Not at hno
    rw [G.isLoop_iff] at hx; push Not at hx
    obtain ⟨v₀, hv₀, hxv₀⟩ := hx
    obtain ⟨s, hs_bas⟩ := G.exists_extend_basic hv₀
    let v : List α := v₀ ++ s
    have hxv : x ∈ v.toFinset := List.mem_toFinset.mpr (List.mem_append_left s hxv₀)
    have hr_pos_nat : 0 < G.greedoidRank := by
      have := List.length_pos_of_mem hxv₀; have := G.length_le_greedoidRank hv₀; omega
    let r : ℝ := (G.greedoidRank : ℝ) + 1
    have hr_pos : 0 < r := by positivity
    let w : α → ℝ := fun z ↦
      if z ∈ u then ((u.idxOf z : ℝ) + 1) / r - 1
      else if z = x then -(G.greedoidRank : ℝ)
      else 0
    have hu_greedy : IsGreedyWord G w u := (isGreedyWord_def G w u).mpr ⟨hu, fun i hi y hy ↦ by
      have hw_ui : w u[i] = ((i : ℝ) + 1) / r - 1 := by
        simp [w, List.getElem_mem hi, idxOf_getElem_of_nodup (G.nodup hu.mem) hi]
      have hy_ne_x : y ≠ x := fun heq ↦ hno i hi.le (heq ▸ hy)
      have hy_nt : y ∉ u.take i := G.notMem_of_append_singleton_mem ((G.mem_cont_iff).mp hy)
      by_cases hyu : y ∈ u
      · have hcast : (i : ℝ) + 1 ≤ (u.idxOf y : ℝ) + 1 := by
          have : (i : ℝ) ≤ (u.idxOf y : ℝ) :=
            Nat.cast_le.mpr (le_idxOf_of_notMem_take hyu hy_nt)
          linarith
        have hdiv := div_le_div_of_nonneg_right hcast hr_pos.le
        have hw_y : w y = ((u.idxOf y : ℝ) + 1) / r - 1 := by simp [w, hyu]
        linarith
      · have hw_y : w y = 0 := by simp [w, hyu, hy_ne_x]
        have hi_lt : (i : ℝ) + 1 < r := by
          dsimp only [r]
          have : i + 1 < G.greedoidRank + 1 := by rw [← hu.length_eq_greedoidRank]; omega
          exact_mod_cast this
        have hdiv : ((i : ℝ) + 1) / r < 1 := (div_lt_one hr_pos).mpr hi_lt
        linarith⟩
    have hw_nonpos : ∀ z : α, w z ≤ 0 := fun z ↦ by
      simp only [w]
      split_ifs with hzu hzx
      · have hidx_lt : u.idxOf z < G.greedoidRank := by
          rw [← hu.length_eq_greedoidRank]; exact List.idxOf_lt_length_of_mem hzu
        have hnum : (u.idxOf z : ℝ) + 1 < r := by
          dsimp only [r]; exact_mod_cast (show u.idxOf z + 1 < G.greedoidRank + 1 by omega)
        have hdiv : ((u.idxOf z : ℝ) + 1) / r < 1 := (div_lt_one hr_pos).mpr hnum
        linarith
      · exact neg_nonpos.mpr (Nat.cast_nonneg _)
      · exact le_rfl
    have hsum_v_le : ∑ z ∈ v.toFinset, w z ≤ -(G.greedoidRank : ℝ) := by
      have hwx : w x = -(G.greedoidRank : ℝ) := by simp [w, hxu]
      rw [← hwx, ← Finset.add_sum_erase v.toFinset w hxv]
      have hrest : ∑ z ∈ v.toFinset.erase x, w z ≤ 0 := Finset.sum_nonpos (fun z _ ↦ hw_nonpos z)
      linarith
    have hsum_u_gt : -(G.greedoidRank : ℝ) < ∑ z ∈ u.toFinset, w z := by
      have hcard_u : u.toFinset.card = G.greedoidRank := by
        rw [← G.length_eq_card_toFinset hu.mem, hu.length_eq_greedoidRank]
      have hlt : ∑ _z ∈ u.toFinset, (-1 : ℝ) < ∑ z ∈ u.toFinset, w z :=
        Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) (fun z hz ↦ by
          have hzu : z ∈ u := List.mem_toFinset.mp hz
          simp only [w, hzu, ↓reduceIte]
          have hpos : 0 < ((u.idxOf z : ℝ) + 1) / r := by positivity
          linarith)
      rw [Finset.sum_const, nsmul_eq_mul, hcard_u] at hlt; linarith
    have hopt := (greedyOptimal_def G).mp hGO w u hu_greedy v hs_bas
    linarith

/-- Every greedoid with the strong exchange property is optimistic. -/
theorem isOptimistic_of_hasStrongExchange [Fintype α] {G : LanguageGreedoid α}
    (hSE : HasStrongExchange G) : IsOptimistic G :=
  isOptimistic_of_greedyOptimal ((greedyOptimal_iff_hasStrongExchange G).mpr hSE)

/-! ### Closure of Strong Exchange and Greedy Optimality Under Contraction Minors -/

private theorem isBasic_flatMinor_iff (G : LanguageGreedoid α) {γ : List α} (hγ : γ ∈ G.words)
    {v : List α} :
    (G.flatMinor (G.toFlat γ hγ)).IsBasic v ↔ G.IsBasic (γ ++ v) := by
  rw [isBasic_iff, isBasic_iff, G.mem_flatMinor_iff hγ]
  constructor
  · rintro ⟨hγv, hmax⟩
    refine ⟨hγv, fun w hw ↦ ?_⟩
    by_contra hlt; push Not at hlt
    obtain ⟨a, _, _, hγva⟩ := G.exchange_notMem hw hγv hlt
    have hmem : v ++ [a] ∈ (G.flatMinor (G.toFlat γ hγ)).words := by
      rw [G.mem_flatMinor_iff hγ, ← List.append_assoc]; exact hγva
    have := hmax (v ++ [a]) hmem
    simp only [List.length_append, List.length_singleton] at this; omega
  · rintro ⟨hγv, hmax⟩
    refine ⟨hγv, fun s hs ↦ ?_⟩
    have := hmax (γ ++ s) ((G.mem_flatMinor_iff hγ).mp hs)
    simp only [List.length_append] at this; omega

/-- The strong exchange property is preserved under contraction minors by any flat. -/
theorem hasStrongExchange_flatMinor [Fintype α] {G : LanguageGreedoid α}
    (hSE : HasStrongExchange G) (F : G.Flat) : HasStrongExchange (G.flatMinor F) := by
  obtain ⟨γ, hγ, rfl⟩ := G.exists_rep_toFlat F
  rw [hasStrongExchange_def]
  intro u v hu hv huv x hx_not hx_cont
  have hγu : γ ++ u ∈ G.words := (G.mem_flatMinor_iff hγ).mp hu
  have hγv : G.IsBasic (γ ++ v) := (isBasic_flatMinor_iff G hγ).mp hv
  have hγuv : (γ ++ u).toFinset ⊆ (γ ++ v).toFinset := fun z hz ↦ by
    simp only [List.toFinset_append, Finset.mem_union] at hz ⊢
    exact hz.imp_right (fun h ↦ huv h)
  have hx_cont_G : x ∈ G.cont (γ ++ u) := by
    rw [G.mem_cont_iff, List.append_assoc]
    exact (G.mem_flatMinor_iff hγ).mp ((LanguageGreedoid.mem_cont_iff _).mp hx_cont)
  have hx_not_γ : x ∉ γ.toFinset := fun hxγ ↦
    G.notMem_of_append_singleton_mem ((G.mem_cont_iff).mp hx_cont_G)
      (List.mem_append_left u (List.mem_toFinset.mp hxγ))
  have hx_not_γv : x ∉ (γ ++ v).toFinset := by simp [List.toFinset_append, hx_not_γ, hx_not]
  obtain ⟨y, hy_sdiff, hy_cont, hsupp⟩ :=
    (hasStrongExchange_def G).mp hSE (γ ++ u) (γ ++ v) hγu hγv hγuv x hx_not_γv hx_cont_G
  have hy_γv : y ∈ (γ ++ v).toFinset := (Finset.mem_sdiff.mp hy_sdiff).1
  have hy_not_γu : y ∉ (γ ++ u).toFinset := (Finset.mem_sdiff.mp hy_sdiff).2
  have hy_not_γ : y ∉ γ.toFinset := fun h ↦ hy_not_γu (by simp [List.toFinset_append, h])
  have hy_not_u : y ∉ u.toFinset := fun h ↦ hy_not_γu (by simp [List.toFinset_append, h])
  have hy_v : y ∈ v.toFinset := by
    simp only [List.toFinset_append, Finset.mem_union] at hy_γv
    exact hy_γv.resolve_left hy_not_γ
  have hy_cont_minor : y ∈ (G.flatMinor (G.toFlat γ hγ)).cont u := by
    rw [LanguageGreedoid.mem_cont_iff, G.mem_flatMinor_iff hγ, ← List.append_assoc]
    exact (G.mem_cont_iff).mp hy_cont
  obtain ⟨w, hw_mem, hw_eq⟩ := (G.mem_feasibleSupports_iff).mp hsupp
  have hγ_sub_w : γ.toFinset ⊆ w.toFinset := fun z hz ↦ by
    rw [hw_eq]
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
      ⟨fun heq ↦ hy_not_γ (heq ▸ hz), by simp [List.toFinset_append, hz]⟩)
  obtain ⟨π, hγπ_mem, hγπ_eq⟩ := G.exists_append_toFinset_eq hw_mem hγ hγ_sub_w
  have hπ_mem : π ∈ (G.flatMinor (G.toFlat γ hγ)).words := (G.mem_flatMinor_iff hγ).mpr hγπ_mem
  have hdisj_γπ : Disjoint γ.toFinset π.toFinset := Finset.disjoint_left.mpr (fun z hzγ hzπ ↦
    (List.nodup_append.mp (G.nodup hγπ_mem)).2.2 z (List.mem_toFinset.mp hzγ)
      z (List.mem_toFinset.mp hzπ) rfl)
  have hdisj_γv : Disjoint γ.toFinset v.toFinset := Finset.disjoint_left.mpr (fun z hzγ hzv ↦
    (List.nodup_append.mp (G.nodup hγv.mem)).2.2 z (List.mem_toFinset.mp hzγ)
      z (List.mem_toFinset.mp hzv) rfl)
  have hπ_eq : π.toFinset = insert x (v.toFinset.erase y) := by
    ext z
    constructor
    · intro hzπ
      have hz_not_γ := Finset.disjoint_right.mp hdisj_γπ hzπ
      have hz_in : z ∈ (γ ++ π).toFinset := by simp [List.toFinset_append, hzπ]
      rw [hγπ_eq, hw_eq, Finset.mem_insert, Finset.mem_erase, List.toFinset_append,
        Finset.mem_union] at hz_in
      rcases hz_in with rfl | ⟨hzy, hzγ | hzv⟩
      · exact Finset.mem_insert_self _ _
      · exact (hz_not_γ hzγ).elim
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzy, hzv⟩)
    · intro hz
      rw [Finset.mem_insert, Finset.mem_erase] at hz
      have hz_not_γ : z ∉ γ.toFinset :=
        hz.elim (fun h ↦ h ▸ hx_not_γ) (fun h ↦ Finset.disjoint_right.mp hdisj_γv h.2)
      have hz_in : z ∈ (γ ++ π).toFinset := by
        rw [hγπ_eq, hw_eq, Finset.mem_insert, Finset.mem_erase, List.toFinset_append,
          Finset.mem_union]
        exact hz.elim Or.inl (fun h ↦ Or.inr ⟨h.1, Or.inr h.2⟩)
      simp only [List.toFinset_append, Finset.mem_union] at hz_in
      exact hz_in.resolve_left hz_not_γ
  refine ⟨y, Finset.mem_sdiff.mpr ⟨hy_v, hy_not_u⟩, hy_cont_minor, ?_⟩
  rw [← hπ_eq]
  exact (G.flatMinor (G.toFlat γ hγ)).toFinset_mem_feasibleSupports hπ_mem

/-- Linear greedy optimality is preserved under contraction minors by any flat. -/
theorem greedyOptimal_flatMinor [Fintype α] {G : LanguageGreedoid α}
    (hGO : GreedyOptimal G) (F : G.Flat) : GreedyOptimal (G.flatMinor F) :=
  (greedyOptimal_iff_hasStrongExchange (G.flatMinor F)).mpr
    (hasStrongExchange_flatMinor ((greedyOptimal_iff_hasStrongExchange G).mp hGO) F)

/-! ### Basis Rank of Contraction Minors of Interval Greedoids -/

private theorem flatMinor_disjoint_flatKappa [Fintype α] {G : LanguageGreedoid α}
    (hI : G.IsInterval) {F : G.Flat} {s : List α} (hs : s ∈ (G.flatMinor F).words) :
    Disjoint s.toFinset (G.flatKappa F) := by
  obtain ⟨u, hu, rfl⟩ := G.exists_rep_toFlat F
  have hus : u ++ s ∈ G.words := (G.mem_flatMinor_iff hu).mp hs
  rw [Finset.disjoint_left]
  intro x hxs hxK
  let i : ℕ := s.idxOf x
  have hi : i < s.length := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hxs)
  have hpref_mem : u ++ s.take i ∈ G.words :=
    G.mem_of_prefix ⟨s.drop i, by rw [List.append_assoc, List.take_append_drop]⟩ hus
  have hx_cont : x ∈ G.cont (u ++ s.take i) := by
    rw [G.mem_cont_iff, List.append_assoc, ← List.getElem_idxOf hi, take_append_getElem hi]
    exact G.mem_of_prefix ⟨s.drop (i + 1), by rw [List.append_assoc, List.take_append_drop]⟩ hus
  have hle : G.toFlat u hu ≤ G.toFlat (u ++ s.take i) hpref_mem := G.toFlat_le_append hpref_mem
  have hxK' : x ∈ G.flatKappa (G.toFlat (u ++ s.take i) hpref_mem) :=
    hI.flat_le_iff_flatKappa_subset.mp hle hxK
  have hdisj := hI.flatKappa_disjoint_flatCont (G.toFlat (u ++ s.take i) hpref_mem)
  rw [G.flatCont_toFlat hpref_mem] at hdisj
  exact Finset.disjoint_left.mp hdisj hxK' hx_cont

/-- For an interval greedoid `G`, flat `F`, and subset `X`, the flat rank plus the minor basis
rank equals the basis rank of `κ(F) ∪ X`. -/
theorem flatRank_add_minorBasisRank [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    (F : G.Flat) (X : Finset α) :
    G.flatRank F + minorBasisRank G F X = G.basisRank (G.flatKappa F ∪ X) := by
  obtain ⟨u, hu, rfl⟩ := G.exists_rep_toFlat F
  rw [minorBasisRank_def, G.flatRank_toFlat hu]
  apply le_antisymm
  · obtain ⟨s, hs_bas, hs_card⟩ :=
      (G.flatMinor (G.toFlat u hu)).exists_basic_card_inter_eq_basisRank X
    have hus : u ++ s ∈ G.words := (G.mem_flatMinor_iff hu).mp hs_bas.mem
    have hdisj : Disjoint u.toFinset (s.toFinset ∩ X) :=
      (Finset.disjoint_left.mpr (fun z hzu hzs ↦ (List.nodup_append.mp (G.nodup hus)).2.2 z
        (List.mem_toFinset.mp hzu) z (List.mem_toFinset.mp hzs) rfl)).mono_right
        Finset.inter_subset_left
    have hsub : u.toFinset ∪ (s.toFinset ∩ X) ⊆
        (u ++ s).toFinset ∩ (G.flatKappa (G.toFlat u hu) ∪ X) := fun z hz ↦ by
      rw [Finset.mem_inter, List.toFinset_append, Finset.mem_union, Finset.mem_union]
      rw [Finset.mem_union, Finset.mem_inter] at hz
      rcases hz with hzu | ⟨hzs, hzX⟩
      · exact ⟨Or.inl hzu, Or.inl (G.toFinset_subset_flatKappa hu hzu)⟩
      · exact ⟨Or.inr hzs, Or.inr hzX⟩
    rw [← hs_card, G.length_eq_card_toFinset hu, ← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card hsub).trans (G.card_inter_le_basisRank hus _)
  · let K : Finset α := G.flatKappa (G.toFlat u hu)
    obtain ⟨β, hβ_bas, hβ_card⟩ := G.exists_basic_card_inter_eq_basisRank (K ∪ X)
    have hu_le_β : u.length ≤ β.length := by
      rw [hβ_bas.length_eq_greedoidRank]; exact G.length_le_greedoidRank hu
    obtain ⟨s, hs_sub_diff, hus, hlen_us⟩ := G.exists_append_of_length_le hβ_bas.mem hu hu_le_β
    have hs_minor : s ∈ (G.flatMinor (G.toFlat u hu)).words := (G.mem_flatMinor_iff hu).mpr hus
    have hs_disj_K : Disjoint s.toFinset K := flatMinor_disjoint_flatKappa hI hs_minor
    have hs_sub : s.toFinset ⊆ β.toFinset \ K := fun z hz ↦ Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp (hs_sub_diff hz)).1, Finset.disjoint_left.mp hs_disj_K hz⟩
    have hcard_s : u.length + s.toFinset.card = β.toFinset.card := by
      rw [← (G.flatMinor (G.toFlat u hu)).length_eq_card_toFinset hs_minor,
        ← G.length_eq_card_toFinset hβ_bas.mem, ← List.length_append, hlen_us]
    have hcard_β_split := Finset.card_sdiff_add_card_inter β.toFinset K
    have hcard_diff_s := Finset.card_sdiff_add_card_eq_card hs_sub
    have hle1 : ((β.toFinset ∩ (X \ K)) \ s.toFinset).card ≤
        ((β.toFinset \ K) \ s.toFinset).card := Finset.card_le_card (fun z hz ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_inter] at hz ⊢; exact ⟨⟨hz.1.1, hz.1.2.2⟩, hz.2⟩)
    have hle2 : ((β.toFinset ∩ (X \ K)) ∩ s.toFinset).card ≤ (s.toFinset ∩ X).card :=
      Finset.card_le_card (fun z hz ↦ by
        simp only [Finset.mem_inter, Finset.mem_sdiff] at hz ⊢; exact ⟨hz.2, hz.1.2.1⟩)
    have hsplit_XK := Finset.card_sdiff_add_card_inter (β.toFinset ∩ (X \ K)) s.toFinset
    have hunion_eq : (β.toFinset ∩ K) ∪ (β.toFinset ∩ (X \ K)) = β.toFinset ∩ (K ∪ X) := by
      ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hdisj_KX : Disjoint (β.toFinset ∩ K) (β.toFinset ∩ (X \ K)) :=
      Finset.disjoint_left.mpr (fun z h1 h2 ↦
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2)
    have hcard_KX : (β.toFinset ∩ K).card + (β.toFinset ∩ (X \ K)).card =
        G.basisRank (G.flatKappa (G.toFlat u hu) ∪ X) := by
      rw [← Finset.card_union_of_disjoint hdisj_KX, hunion_eq, hβ_card]
    have hs_le_minor : (s.toFinset ∩ X).card ≤ (G.flatMinor (G.toFlat u hu)).basisRank X :=
      (G.flatMinor (G.toFlat u hu)).card_inter_le_basisRank hs_minor X
    omega

/-- In an interval greedoid, the basis rank of a contraction minor `G / F` equals
`b(κ(F) ∪ X) - r(F)`. -/
theorem minorBasisRank_eq_sub_flatRank [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    (F : G.Flat) (X : Finset α) :
    minorBasisRank G F X = G.basisRank (G.flatKappa F ∪ X) - G.flatRank F := by
  have h := flatRank_add_minorBasisRank hI F X
  omega

/-- In an interval greedoid, the basis rank of a contraction minor `G / F` equals the contraction
`b(κ(F) ∪ X) - b(κ(F))`. -/
theorem minorBasisRank_eq_contract_basisRank [Fintype α] {G : LanguageGreedoid α}
    (hI : G.IsInterval) (F : G.Flat) (X : Finset α) :
    minorBasisRank G F X = G.basisRank (G.flatKappa F ∪ X) - G.basisRank (G.flatKappa F) := by
  rw [minorBasisRank_eq_sub_flatRank hI F X, hI.basisRank_flatKappa F]

/-- Real-valued contraction identity equating the minor basis rank with `contractSetFn`. -/
theorem minorBasisRank_cast_eq_contractSetFn [Fintype α] {G : LanguageGreedoid α}
    (hI : G.IsInterval) (F : G.Flat) (X : Finset α) :
    (minorBasisRank G F X : ℝ) =
      contractSetFn (fun S ↦ (G.basisRank S : ℝ)) (G.flatKappa F) X := by
  rw [contractSetFn_def, Finset.union_comm]
  have h := flatRank_add_minorBasisRank hI F X
  rw [← hI.basisRank_flatKappa F] at h
  have hcast : (G.basisRank (G.flatKappa F) : ℝ) + (minorBasisRank G F X : ℝ) =
      (G.basisRank (G.flatKappa F ∪ X) : ℝ) := by exact_mod_cast h
  linarith

end Papers.arxiv_2411_15363
