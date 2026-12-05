module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Gerbner, Hilal Hama Karim, Gaurav
   Kucheriya, "On Turán-Type Problems and the Abstract Chromatic Number", arXiv:2410.09617v1,
   https://arxiv.org/abs/2410.09617v1, DOI: https://doi.org/10.37236/13541. Original paper
   copyright (c) 2024 Dániel Gerbner, Hilal Hama Karim, Gaurav Kucheriya, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09617.BalancedStability

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Positivity

/-!
# Exact Extremal Theorem for Balanced Parameters and Edge-Critical Partitions

Formalization of Claim 4.5 and Theorem 4.3 (`exact_of_isEdgeCritical`, both `a ≥ 0` and literal
`a > 0` formulations) from Section 4 of Dániel Gerbner, Hilal Hama Karim, and Gaurav Kucheriya,
*On Turán-type problems and the abstract chromatic number*
(`main.tex`, lines 320–360), proved under standard Lean axioms.

## Main declarations

- **Claim 4.5 (`Papers.«arxiv-2410.09617»`)**: `claim_no_adj_good_goodOrBad`.
- **Theorem 4.3**:
  `GraphParameter.IsBalancedForNonneg.exact_of_isEdgeCritical`,
  `GraphParameter.IsBalancedFor.exact_of_isEdgeCritical`.

## Source correspondence

Corresponds to `main.tex` (in `Papers.«arxiv-2410.09617»`):
- Lines 347–355 (`Claim 4.5`): `claim_no_adj_good_goodOrBad`.
- Lines 320–360 (`Theorem 4.3`):
  `GraphParameter.IsBalancedForNonneg.exact_of_isEdgeCritical`,
  `GraphParameter.IsBalancedFor.exact_of_isEdgeCritical`.
-/

public section

namespace Papers.arxiv_2410_09617

open Filter Asymptotics Finset SimpleGraph

section ExactnessProof

private lemma not_adj_of_good_and_ext_deg {n ℓ q d_miss : ℕ} (hℓ : 2 ≤ ℓ) (hq : 2 ≤ q)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {c : Fin n → Fin ℓ}
    (hfree : (turanGraphPlus (ℓ * q) ℓ).Free G)
    (hA_card : ∀ j : Fin ℓ, q ≤ #(univ.filter (fun u ↦ c u = j ∧
      #(univ.filter (fun w ↦ c w ≠ c u ∧ ¬ G.Adj u w)) ≤ d_miss)))
    {i : Fin ℓ} {u v : Fin n}
    (hu : c u = i ∧ #(univ.filter (fun w ↦ c w ≠ c u ∧ ¬ G.Adj u w)) ≤ d_miss) (hvW : c v = i)
    (hv_deg : ∀ j : Fin ℓ, j ≠ i → (ℓ * q) * d_miss + q ≤ #(univ.filter (fun w ↦
      (c w = j ∧ #(univ.filter (fun z ↦ c z ≠ c w ∧ ¬ G.Adj w z)) ≤ d_miss) ∧ G.Adj v w))) :
    ¬ G.Adj u v := by
  classical
  intro huv; have huv_ne : u ≠ v := G.ne_of_adj huv
  let missDeg : Fin n → ℕ := fun x ↦ #(univ.filter (fun w ↦ c w ≠ c x ∧ ¬ G.Adj x w))
  let A : Fin ℓ → Finset (Fin n) := fun j ↦ univ.filter (fun x ↦ c x = j ∧ missDeg x ≤ d_miss)
  have hAi_sdiff : q - 2 ≤ #(A i \ {u, v}) := by
    have := Finset.card_sdiff_add_card_inter (A i) {u, v}
    have : #(A i ∩ {u, v}) ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans
      ((Finset.card_insert_le u {v}).trans_eq (by simp))
    have : q ≤ #(A i) := hA_card i; omega
  obtain ⟨R, hR_sub, hR_card⟩ := Finset.exists_subset_card_eq hAi_sdiff
  have huR : u ∉ R := fun h ↦ by have := (Finset.mem_sdiff.mp (hR_sub h)).2; simp at this
  have hvR : v ∉ R := fun h ↦ by have := (Finset.mem_sdiff.mp (hR_sub h)).2; simp at this
  let S_i : Finset (Fin n) := insert u (insert v R)
  have hSi_card : #S_i = q := by
    rw [Finset.card_insert_of_notMem (by simp [huv_ne, huR]),
      Finset.card_insert_of_notMem hvR, hR_card]; omega
  have hSi_part : ∀ x ∈ S_i, c x = i := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hu.1
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hvW
      · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hR_sub hx)).1).2.1
  have hSi_good : ∀ x ∈ S_i, x ≠ v → missDeg x ≤ d_miss := fun x hx hxv ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hu.2
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact absurd rfl hxv
      · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hR_sub hx)).1).2.2
  have hex_S : ∀ m ≤ ℓ, ∃ S : Fin ℓ → Finset (Fin n), S i = S_i ∧
      (∀ j : Fin ℓ, (j = i ∨ j.1 < m) → #(S j) = q) ∧
      (∀ j : Fin ℓ, ¬ (j = i ∨ j.1 < m) → S j = ∅) ∧ (∀ j : Fin ℓ, j ≠ i → S j ⊆ A j) ∧
      (∀ j₁ j₂ : Fin ℓ, j₁ ≠ j₂ → ∀ x ∈ S j₁, ∀ y ∈ S j₂, G.Adj x y) := by
    intro m; induction m with
    | zero =>
      intro _; refine ⟨fun j ↦ if j = i then S_i else ∅, by simp, fun j hj ↦ ?_, fun j hj ↦ ?_,
        fun j hj ↦ by simp [hj], fun j₁ j₂ hj₁₂ x hx y hy ↦ ?_⟩
      · rcases hj with rfl | hj <;> [simp [hSi_card]; omega]
      · simp [show j ≠ i from fun h ↦ hj (Or.inl h)]
      · by_cases h1 : j₁ = i <;> [subst h1; skip] <;> simp_all [hj₁₂.symm]
    | succ m ih =>
      intro hm1; obtain ⟨S, hSi, hScard, hSemp, hSsub, hSadj⟩ := ih (by omega)
      let jm : Fin ℓ := ⟨m, by omega⟩
      by_cases hjm_eq : jm = i
      · refine ⟨S, hSi, fun j hj ↦ hScard j ?_, fun j hj ↦ hSemp j ?_, hSsub, hSadj⟩
        · rcases hj with rfl | hj
          · exact Or.inl rfl
          · exact (Nat.lt_succ_iff_lt_or_eq.mp hj).elim Or.inr
              fun e ↦ Or.inl ((Fin.ext e).trans hjm_eq)
        · exact fun h ↦ hj (h.imp id Nat.lt_succ_of_lt)
      · have hSjm_emp : S jm = ∅ := hSemp jm (by simp [hjm_eq, jm])
        let Prev : Finset (Fin n) := (univ.biUnion S).erase v
        have hPrev_card : #Prev ≤ ℓ * q :=
          Finset.card_erase_le.trans <| Finset.card_biUnion_le.trans <|
            (Finset.sum_le_sum fun j _ ↦ by
              by_cases hj : j = i ∨ j.1 < m <;> [rw [hScard j hj]; (rw [hSemp j hj]; simp)]).trans
              (by simp)
        let Bad : Finset (Fin n) := Prev.biUnion fun z ↦ (A jm).filter (fun w ↦ ¬ G.Adj z w)
        have hBad_card : #Bad ≤ (ℓ * q) * d_miss := by
          refine Finset.card_biUnion_le.trans <| (Finset.sum_le_sum fun z hz ↦ ?_).trans <| by
            rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right d_miss hPrev_card
          obtain ⟨hz_nv, hz_bi⟩ := Finset.mem_erase.mp hz
          obtain ⟨jz, _, hzj⟩ := Finset.mem_biUnion.mp hz_bi
          have hjz_ne : jz ≠ jm := fun h ↦ by subst h; simp [hSjm_emp] at hzj
          have hcz : c z = jz := by
            by_cases hji : jz = i
            · subst hji; exact hSi_part z (hSi ▸ hzj)
            · exact (Finset.mem_filter.mp (hSsub jz hji hzj)).2.1
          have hmz : missDeg z ≤ d_miss := by
            by_cases hji : jz = i
            · subst hji; exact hSi_good z (hSi ▸ hzj) hz_nv
            · exact (Finset.mem_filter.mp (hSsub jz hji hzj)).2.2
          refine (Finset.card_le_card fun w hw ↦ ?_).trans hmz
          obtain ⟨hwA, hnw⟩ := Finset.mem_filter.mp hw
          exact Finset.mem_filter.mpr ⟨mem_univ w,
            by rw [(Finset.mem_filter.mp hwA).2.1, hcz]; exact hjz_ne.symm, hnw⟩
        let Cand : Finset (Fin n) := (A jm).filter (G.Adj v)
        have hCand_card : (ℓ * q) * d_miss + q ≤ #Cand := by
          simpa [Cand, A, missDeg, Finset.filter_filter] using hv_deg jm hjm_eq
        have hRem_card : q ≤ #(Cand \ Bad) := by
          have := Finset.card_sdiff_add_card_inter Cand Bad
          have := Finset.card_le_card (Finset.inter_subset_right (s₁ := Cand) (s₂ := Bad)); omega
        obtain ⟨T_jm, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hRem_card
        let S' : Fin ℓ → Finset (Fin n) := Function.update S jm T_jm
        have hT_adj : ∀ j₁ : Fin ℓ, j₁ ≠ jm → ∀ x ∈ S j₁, ∀ y ∈ T_jm, G.Adj x y := by
          intro j₁ _ x hx y hy; obtain ⟨hyCand, hyBad⟩ := Finset.mem_sdiff.mp (hT_sub hy)
          by_cases hxv : x = v
          · subst hxv; exact (Finset.mem_filter.mp hyCand).2
          · by_contra hnxy; exact hyBad <| Finset.mem_biUnion.mpr
              ⟨x, Finset.mem_erase.mpr ⟨hxv, Finset.mem_biUnion.mpr ⟨j₁, mem_univ j₁, hx⟩⟩,
                Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hyCand).1, hnxy⟩⟩
        refine ⟨S', by simp [S', Function.update_of_ne (Ne.symm hjm_eq), hSi],
          fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, fun j₁ j₂ hj₁₂ x hx y hy ↦ ?_⟩
        · by_cases hjm : j = jm
          · subst hjm; simp [S', hT_card]
          · dsimp only [S']; rw [Function.update_of_ne hjm]
            exact hScard j (hj.imp_right fun h ↦
              Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) (fun e ↦ hjm (Fin.ext e)))
        · have hjm : j ≠ jm := fun h ↦ hj (Or.inr (by subst h; exact Nat.lt_succ_self m))
          dsimp only [S']; rw [Function.update_of_ne hjm]
          exact hSemp j (fun h ↦ hj (h.imp id Nat.lt_succ_of_lt))
        · by_cases hjm : j = jm
          · subst hjm; simpa [S'] using (hT_sub.trans Finset.sdiff_subset).trans
              (Finset.filter_subset _ _)
          · simpa [S', Function.update_of_ne hjm] using hSsub j hj
        · dsimp only [S'] at hx hy
          by_cases h1 : j₁ = jm
          · subst h1; have h2 : j₂ ≠ jm := hj₁₂.symm
            rw [Function.update_self] at hx; rw [Function.update_of_ne h2] at hy
            exact (hT_adj j₂ h2 y hy x hx).symm
          · rw [Function.update_of_ne h1] at hx; by_cases h2 : j₂ = jm
            · subst h2; rw [Function.update_self] at hy; exact hT_adj j₁ h1 x hx y hy
            · rw [Function.update_of_ne h2] at hy; exact hSadj j₁ j₂ hj₁₂ x hx y hy
  obtain ⟨S, hSi, hScard, _, hSsub, hSadj⟩ := hex_S ℓ le_rfl
  have hScard_all : ∀ j : Fin ℓ, #(S j) = q := fun j ↦ hScard j (Or.inr j.2)
  have hS_part : ∀ (j : Fin ℓ) {x : Fin n}, x ∈ S j → c x = j := fun j {x} hx ↦ by
    by_cases hji : j = i
    · subst hji; exact hSi_part x (hSi ▸ hx)
    · exact (Finset.mem_filter.mp (hSsub j hji hx)).2.1
  let e_i : Fin q ↪ Fin n := pairInsertEmb huv_ne huR hvR hR_card
  let jOf : Fin (ℓ * q) → Fin ℓ := fun z ↦ ⟨z.1 % ℓ, Nat.mod_lt _ (by omega)⟩
  let pOf : Fin (ℓ * q) → Fin q := fun z ↦ ⟨z.1 / ℓ, Nat.div_lt_of_lt_mul (by linarith [z.2])⟩
  let fOther : ∀ j : Fin ℓ, Fin q ↪ Fin n :=
    fun j ↦ ((S j).orderEmbOfFin (hScard_all j)).toEmbedding
  let emb : Fin (ℓ * q) → Fin n := fun z ↦ if jOf z = i then e_i (pOf z) else fOther (jOf z) (pOf z)
  have hemb_mem : ∀ z : Fin (ℓ * q), emb z ∈ S (jOf z) := fun z ↦ by
    dsimp [emb, fOther]; split_ifs with hj
    · exact hj ▸ hSi.symm ▸ pairInsertEmb_mem huv_ne huR hvR hR_card (pOf z)
    · exact Finset.orderEmbOfFin_mem (S (jOf z)) (hScard_all (jOf z)) (pOf z)
  have hemb_c : ∀ z : Fin (ℓ * q), c (emb z) = jOf z := fun z ↦ hS_part (jOf z) (hemb_mem z)
  have hemb_inj : Function.Injective emb := by
    intro z₁ z₂ heq
    have hj_eq : jOf z₁ = jOf z₂ := (hemb_c z₁).symm.trans ((congrArg c heq).trans (hemb_c z₂))
    have hp_eq : pOf z₁ = pOf z₂ := by
      dsimp [emb] at heq; by_cases hji : jOf z₁ = i
      · simp only [hji, hj_eq.symm.trans hji, ↓reduceIte] at heq; exact e_i.injective heq
      · have hji2 : jOf z₂ ≠ i := fun h ↦ hji (hj_eq.trans h)
        simp only [hji, hji2, ↓reduceIte] at heq; rw [hj_eq] at heq
        exact (fOther (jOf z₂)).injective heq
    have hmod := congrArg Fin.val hj_eq; have hdiv := congrArg Fin.val hp_eq
    dsimp only [jOf] at hmod; dsimp only [pOf] at hdiv
    exact Fin.ext (by rw [← Nat.div_add_mod z₁.1 ℓ, ← Nat.div_add_mod z₂.1 ℓ, hdiv, hmod])
  let x₀ : Fin (ℓ * q) := ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_right ℓ (by omega))⟩
  let y₀ : Fin (ℓ * q) := ⟨ℓ + i.1, by nlinarith [i.2]⟩
  have hx₀_mod : x₀.1 % ℓ = i.1 := Nat.mod_eq_of_lt i.2
  have hy₀_mod : y₀.1 % ℓ = i.1 := by dsimp [y₀]; rw [Nat.add_mod_left, Nat.mod_eq_of_lt i.2]
  have hemb_x₀ : emb x₀ = u := by
    simp only [emb, show jOf x₀ = i from Fin.ext hx₀_mod, ↓reduceIte]
    exact pairInsertEmb_zero huv_ne huR hvR hR_card (Nat.div_eq_of_lt i.2)
  have hemb_y₀ : emb y₀ = v := by
    have hpy : (pOf y₀).1 = 1 := by
      dsimp [pOf, y₀]; rw [show ℓ + i.1 = i.1 + 1 * ℓ by omega,
        Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt i.2]
    simp only [emb, show jOf y₀ = i from Fin.ext hy₀_mod, ↓reduceIte]
    exact pairInsertEmb_one huv_ne huR hvR hR_card hpy
  have hcont_sup : (turanGraph (ℓ * q) ℓ ⊔ SimpleGraph.edge x₀ y₀) ⊑ G := by
    refine ⟨⟨⟨emb, fun {z₁ z₂} hz ↦ ?_⟩, hemb_inj⟩⟩
    rcases hz with htur | hedge
    · rw [turanGraph_adj] at htur
      exact hSadj (jOf z₁) (jOf z₂) (fun h ↦ htur (congrArg Fin.val h))
        (emb z₁) (hemb_mem z₁) (emb z₂) (hemb_mem z₂)
    · rw [edge_adj] at hedge
      rcases hedge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        [rwa [hemb_x₀, hemb_y₀]; (rw [hemb_y₀, hemb_x₀]; exact huv.symm)]
  have hmin_card := card_turanGraph_part_eq (n := ℓ * q) (by omega) i.2
  rw [Nat.mul_mod_right, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_lt_zero _))] at hmin_card
  obtain ⟨iso⟩ := nonempty_iso_turanGraphPlus_of_mem_smallest_part (by omega) (by nlinarith)
    i.2 hmin_card (Fin.ne_of_val_ne (by dsimp [x₀, y₀]; omega)) hx₀_mod hy₀_mod
  exact hfree (iso.symm.toCopy.isContained.trans hcont_sup)

/-- **Claim 4.5**: in an `(ℓ * q, ℓ)`-critical-free `n`-vertex graph `G` partitioned into `ℓ ≥ 2`
parts by `c : Fin n → Fin ℓ`, let `A i` be the set of vertices in part `i` missing at most `d_miss`
cross-part edges, and `B i` be the set of vertices in part `i` with at least `d_int` internal
neighbors in part `i`. Under quantitative part-size and degree-balance bounds, no `u ∈ A i` is
adjacent in `G` to any `v ∈ A i ∪ B i`. -/
theorem claim_no_adj_good_goodOrBad {n ℓ q d_miss d_int err : ℕ} (hℓ : 2 ≤ ℓ) (hq : 2 ≤ q)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {c : Fin n → Fin ℓ}
    (hfree : (turanGraphPlus (ℓ * q) ℓ).Free G)
    (hA_min : ∀ j : Fin ℓ, (ℓ * q + 1) * d_miss + q ≤ #(univ.filter (fun u ↦ c u = j ∧
      #(univ.filter (fun w ↦ c w ≠ c u ∧ ¬ G.Adj u w)) ≤ d_miss)))
    {i : Fin ℓ}
    (hdeg_part : ∀ v ∈ univ.filter (fun v ↦ c v = i ∧
        d_int ≤ #(univ.filter (fun w ↦ c w = i ∧ G.Adj v w))),
      ∀ j : Fin ℓ, #(univ.filter (fun w ↦ c w = i ∧ G.Adj v w)) ≤
        #(univ.filter (fun w ↦ c w = j ∧ G.Adj v w)) + err)
    (hB_int : (univ.filter (fun v ↦ c v = i ∧
        d_int ≤ #(univ.filter (fun w ↦ c w = i ∧ G.Adj v w)))).Nonempty →
      (ℓ * q) * d_miss + q + err + #(univ.filter (fun u ↦ d_miss <
        #(univ.filter (fun w ↦ c w ≠ c u ∧ ¬ G.Adj u w)))) ≤ d_int) :
    ∀ u ∈ univ.filter (fun u ↦ c u = i ∧
        #(univ.filter (fun w ↦ c w ≠ c u ∧ ¬ G.Adj u w)) ≤ d_miss),
      ∀ v ∈ univ.filter (fun u ↦ c u = i ∧
          #(univ.filter (fun w ↦ c w ≠ c u ∧ ¬ G.Adj u w)) ≤ d_miss) ∪
        univ.filter (fun v ↦ c v = i ∧
          d_int ≤ #(univ.filter (fun w ↦ c w = i ∧ G.Adj v w))), ¬ G.Adj u v := by
  intro u hu v hv
  have hA_card : ∀ j : Fin ℓ, q ≤ #(univ.filter (fun u ↦ c u = j ∧
      #(univ.filter (fun w ↦ c w ≠ c u ∧ ¬ G.Adj u w)) ≤ d_miss)) :=
    fun j ↦ (Nat.le_add_left q _).trans (hA_min j)
  rcases Finset.mem_union.mp hv with hvA | hvB
  · refine not_adj_of_good_and_ext_deg hℓ hq hfree hA_card (Finset.mem_filter.mp hu).2
      (Finset.mem_filter.mp hvA).2.1 fun j hj ↦ ?_
    let Aj := univ.filter (fun w ↦ c w = j ∧
      #(univ.filter (fun z ↦ c z ≠ c w ∧ ¬ G.Adj w z)) ≤ d_miss)
    have := Finset.card_filter_add_card_filter_not (s := Aj) (G.Adj v)
    have hmiss : #(Aj.filter (fun w ↦ ¬ G.Adj v w)) ≤ d_miss := by
      refine (Finset.card_le_card fun w hw ↦ ?_).trans (Finset.mem_filter.mp hvA).2.2
      obtain ⟨hwAj, hnw⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨mem_univ w,
        by rw [(Finset.mem_filter.mp hwAj).2.1, (Finset.mem_filter.mp hvA).2.1]; exact hj, hnw⟩
    have hAj_ge : (ℓ * q) * d_miss + d_miss + q ≤ #Aj := by simpa [Nat.succ_mul] using hA_min j
    have heq : #(univ.filter (fun w ↦ (c w = j ∧
        #(univ.filter (fun z ↦ c z ≠ c w ∧ ¬ G.Adj w z)) ≤ d_miss) ∧ G.Adj v w)) =
        #(Aj.filter (G.Adj v)) := by simp [Aj, Finset.filter_filter]
    rw [heq]; omega
  · refine not_adj_of_good_and_ext_deg hℓ hq hfree hA_card (Finset.mem_filter.mp hu).2
      (Finset.mem_filter.mp hvB).2.1 fun j _ ↦ ?_
    let Wj_nb := univ.filter (fun w ↦ c w = j ∧ G.Adj v w)
    let BadAll := univ.filter (fun w ↦ d_miss < #(univ.filter (fun z ↦ c z ≠ c w ∧ ¬ G.Adj w z)))
    have hd_th : (ℓ * q) * d_miss + q + err + #BadAll ≤ d_int := hB_int ⟨v, hvB⟩
    have hbal : #(univ.filter (fun w ↦ c w = i ∧ G.Adj v w)) ≤ #Wj_nb + err := hdeg_part v hvB j
    have hint_ge := (Finset.mem_filter.mp hvB).2.2
    have hsub : Wj_nb \ BadAll ⊆ univ.filter (fun w ↦ (c w = j ∧
        #(univ.filter (fun z ↦ c z ≠ c w ∧ ¬ G.Adj w z)) ≤ d_miss) ∧ G.Adj v w) := fun w hw ↦ by
      obtain ⟨hw1, hw2⟩ := Finset.mem_sdiff.mp hw; obtain ⟨_, hcw, hadj⟩ := Finset.mem_filter.mp hw1
      exact Finset.mem_filter.mpr ⟨mem_univ w,
        ⟨hcw, not_lt.mp fun hlt ↦ hw2 (Finset.mem_filter.mpr ⟨mem_univ w, hlt⟩)⟩, hadj⟩
    have := Finset.card_sdiff_add_card_inter Wj_nb BadAll
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := Wj_nb) (s₂ := BadAll))
    have := Finset.card_le_card hsub; omega

private lemma exists_optimal_recoloring {n ℓ : ℕ} (hn1 : 1 ≤ n) (hℓ : 2 ≤ ℓ)
    {ε₀ η_ed η_Z η_T : ℝ} (hε₀ : 0 < ε₀) (hη_Z_ε : η_Z ≤ ε₀ / 4) (hη_Z_T : η_Z ≤ η_T / 2)
    (hη_ed_Z : η_ed ≤ ε₀ * η_Z / 2) (hη_ed_T : η_ed ≤ η_T / 2)
    (Gn T₀ : SimpleGraph (Fin n)) [DecidableRel Gn.Adj]
    (hT₀ : IsCompleteMultipartiteWithRealMinPart ℓ (ε₀ * (n : ℝ)) T₀)
    (hed₀ : (editDist Gn T₀ : ℝ) ≤ η_ed * (n : ℝ) ^ 2) :
    ∃ (c_T : Fin n → Fin ℓ) (z_err : ℕ), (z_err : ℝ) ≤ η_Z * (n : ℝ) ∧
      (∀ j : Fin ℓ, (ε₀ / 2) * (n : ℝ) ≤ (#(univ.filter (fun w ↦ c_T w = j)) : ℝ)) ∧
      (editDist Gn ((⊤ : SimpleGraph (Fin ℓ)).comap c_T) : ℝ) ≤ η_T * (n : ℝ) ^ 2 ∧
      (∀ (i j : Fin ℓ) (v : Fin n), c_T v = i →
        #(univ.filter (fun w ↦ c_T w = i ∧ Gn.Adj v w)) ≤
          #(univ.filter (fun w ↦ c_T w = j ∧ Gn.Adj v w)) + 2 * z_err) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  obtain ⟨Vp₀, _, hVp₀_card, ⟨e₀⟩⟩ := (isCompleteMultipartiteWithRealMinPart_def _ _ _).mp hT₀
  let f₀ : Fin n → Fin ℓ := fun v ↦ (e₀ v).1
  let V₀ : Fin ℓ → Finset (Fin n) := fun j ↦ univ.filter (fun w ↦ f₀ w = j)
  have hT₀_adj : ∀ x y : Fin n, T₀.Adj x y ↔ f₀ x ≠ f₀ y := fun _ _ ↦ e₀.map_rel_iff.symm
  have hV₀_card : ∀ j : Fin ℓ, ε₀ * (n : ℝ) ≤ (#(V₀ j) : ℝ) := fun j ↦ by
    let emb : Vp₀ j ↪ Fin n := ⟨fun y ↦ e₀.symm ⟨j, y⟩,
      fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp (e₀.symm.injective h)).2⟩
    have hsub : univ.map emb ⊆ V₀ j := fun w hw ↦ by
      rcases Finset.mem_map.mp hw with ⟨y, _, rfl⟩
      refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩
      change (e₀ (e₀.symm ⟨j, y⟩)).1 = j; rw [e₀.apply_symm_apply]
    have hcard_le : Fintype.card (Vp₀ j) ≤ #(V₀ j) := by
      have := Finset.card_le_card hsub; rwa [Finset.card_map, Finset.card_univ] at this
    exact (hVp₀_card j).trans (Nat.cast_le.mpr hcard_le)
  let h_in₀ : Fin n → Fin ℓ → ℕ := fun v j ↦ #((V₀ j).filter (Gn.Adj v))
  obtain ⟨c_T, hc_T_min⟩ : ∃ c_T : Fin n → Fin ℓ, ∀ v j, h_in₀ v (c_T v) ≤ h_in₀ v j :=
    ⟨fun v ↦ ((univ : Finset (Fin ℓ)).exists_min_image (h_in₀ v)
        ⟨⟨0, by omega⟩, mem_univ _⟩).choose,
     fun v j ↦ ((univ : Finset (Fin ℓ)).exists_min_image (h_in₀ v)
       ⟨⟨0, by omega⟩, mem_univ _⟩).choose_spec.2 j (mem_univ j)⟩
  let Z : Finset (Fin n) := univ.filter (fun v ↦ c_T v ≠ f₀ v)
  have hZ_ub : (#Z : ℝ) ≤ η_Z * (n : ℝ) := by
    let R₀ : Fin n → Fin n → Prop := fun x y ↦
      (Gn.Adj x y ∧ ¬ T₀.Adj x y) ∨ (T₀.Adj x y ∧ ¬ Gn.Adj x y)
    have hv_err : ∀ v ∈ Z, ε₀ * (n : ℝ) ≤ (#(univ.filter (R₀ v)) : ℝ) := fun v hv ↦ by
      have hne_c : c_T v ≠ f₀ v := (Finset.mem_filter.mp hv).2; let j := c_T v
      have hmin_v : #((V₀ j).filter (Gn.Adj v)) ≤ #((V₀ (f₀ v)).filter (Gn.Adj v)) :=
        hc_T_min v (f₀ v)
      have hpart_v := Finset.card_filter_add_card_filter_not (s := V₀ j) (Gn.Adj v)
      have hdisj : Disjoint ((V₀ (f₀ v)).filter (Gn.Adj v))
          ((V₀ j).filter (fun w ↦ ¬ Gn.Adj v w)) := Finset.disjoint_left.mpr fun w hw1 hw2 ↦
        (Finset.mem_filter.mp hw2).2 (Finset.mem_filter.mp hw1).2
      have hsub : (V₀ (f₀ v)).filter (Gn.Adj v) ∪ (V₀ j).filter (fun w ↦ ¬ Gn.Adj v w) ⊆
          univ.filter (R₀ v) := fun w hw ↦ by
        rw [Finset.mem_filter]; refine ⟨mem_univ w, ?_⟩
        rcases Finset.mem_union.mp hw with hw1 | hw2
        · obtain ⟨hwV, hadj⟩ := Finset.mem_filter.mp hw1
          exact Or.inl ⟨hadj,
            by rw [hT₀_adj, (Finset.mem_filter.mp hwV).2]; exact not_ne_iff.mpr rfl⟩
        · obtain ⟨hwV, hnadj⟩ := Finset.mem_filter.mp hw2
          exact Or.inr ⟨by rw [hT₀_adj, (Finset.mem_filter.mp hwV).2]; exact hne_c.symm, hnadj⟩
      have := (Finset.card_union_of_disjoint hdisj).symm.trans_le (Finset.card_le_card hsub)
      exact (hV₀_card j).trans (Nat.cast_le.mpr (by omega))
    have hsum_nat : (∑ v : Fin n, #(univ.filter (R₀ v))) ≤ 2 * editDist Gn T₀ := by
      refine (sum_filter_le_two_mul_card_sym2 R₀).trans
        (Nat.mul_le_mul_left 2 (card_le_editDist ?_))
      intro e he; rcases Finset.mem_image.mp he with ⟨⟨x, y⟩, hxy, rfl⟩
      simpa [R₀, mem_edgeSet] using (Finset.mem_filter.mp hxy).2
    have hZ_sum : (#Z : ℝ) * (ε₀ * (n : ℝ)) ≤ 2 * η_ed * (n : ℝ) ^ 2 :=
      calc (#Z : ℝ) * (ε₀ * (n : ℝ)) = ∑ _v ∈ Z, ε₀ * (n : ℝ) := by simp
        _ ≤ ∑ v ∈ Z, (#(univ.filter (R₀ v)) : ℝ) := Finset.sum_le_sum hv_err
        _ ≤ ∑ v : Fin n, (#(univ.filter (R₀ v)) : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
        _ ≤ ((2 * editDist Gn T₀ : ℕ) : ℝ) := by
            rw [← Nat.cast_sum]; exact Nat.cast_le (α := ℝ).mpr hsum_nat
        _ ≤ 2 * η_ed * (n : ℝ) ^ 2 := by push_cast; linarith
    have hdiv := (le_div_iff₀ (show 0 < ε₀ * (n : ℝ) by positivity)).mpr hZ_sum
    have hsimp : (2 * η_ed * (n : ℝ) ^ 2) / (ε₀ * (n : ℝ)) = (2 * η_ed / ε₀) * (n : ℝ) := by
      have := hn_pos.ne'; have := hε₀.ne'; field_simp
    exact (hsimp ▸ hdiv).trans (mul_le_mul_of_nonneg_right
      (by rw [div_le_iff₀ hε₀]; linarith) hn_pos.le)
  refine ⟨c_T, #Z, hZ_ub, fun j ↦ ?_, ?_, fun i j v hcv ↦ ?_⟩
  · have hsub : V₀ j \ Z ⊆ univ.filter (fun w ↦ c_T w = j) := fun w hw ↦ by
      obtain ⟨hwV, hwZ⟩ := Finset.mem_sdiff.mp hw
      have heq_c : c_T w = f₀ w := not_ne_iff.mp fun h ↦ hwZ (Finset.mem_filter.mpr ⟨mem_univ w, h⟩)
      exact Finset.mem_filter.mpr ⟨mem_univ w, heq_c.trans (Finset.mem_filter.mp hwV).2⟩
    have := Finset.card_sdiff_add_card_inter (V₀ j) Z
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := V₀ j) (s₂ := Z))
    have := Finset.card_le_card hsub
    have hnat_r : (#(V₀ j) : ℝ) ≤ ((#(univ.filter (fun w ↦ c_T w = j)) + #Z : ℕ) : ℝ) :=
      Nat.cast_le.mpr (by omega)
    have hZ_q : (#Z : ℝ) ≤ (ε₀ / 4) * (n : ℝ) :=
      hZ_ub.trans (mul_le_mul_of_nonneg_right hη_Z_ε hn_pos.le)
    push_cast at hnat_r; linarith [hV₀_card j]
  · let T : SimpleGraph (Fin n) := (⊤ : SimpleGraph (Fin ℓ)).comap c_T
    have hed_T₀T : editDist T₀ T ≤ #Z * n := by
      have h1 := editDist_le_card (G := T₀) (H := T)
        (S := (Z ×ˢ univ).image (fun xy : Fin n × Fin n ↦ s(xy.1, xy.2))) fun x y hxy ↦ by
        have hdiff : x ∈ Z ∨ y ∈ Z := by
          by_contra hno; push Not at hno
          have hx : c_T x = f₀ x :=
            not_ne_iff.mp fun h ↦ hno.1 (Finset.mem_filter.mpr ⟨mem_univ x, h⟩)
          have hy : c_T y = f₀ y :=
            not_ne_iff.mp fun h ↦ hno.2 (Finset.mem_filter.mpr ⟨mem_univ y, h⟩)
          have : T₀.Adj x y ↔ T.Adj x y := by
            rw [hT₀_adj]; change f₀ x ≠ f₀ y ↔ c_T x ≠ c_T y; rw [hx, hy]
          tauto
        rcases hdiff with hxZ | hyZ
        · exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hxZ, mem_univ y⟩, rfl⟩
        · exact Finset.mem_image.mpr
            ⟨(y, x), Finset.mem_product.mpr ⟨hyZ, mem_univ x⟩, Sym2.eq_swap⟩
      exact h1.trans (Finset.card_image_le.trans_eq (by simp [Finset.card_product]))
    have htri : (editDist Gn T : ℝ) ≤ ((editDist Gn T₀ + #Z * n : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((editDist_triangle Gn T₀ T).trans (Nat.add_le_add_left hed_T₀T _))
    have hZ_half := hZ_ub.trans (mul_le_mul_of_nonneg_right hη_Z_T hn_pos.le)
    have hZn : (#Z : ℝ) * (n : ℝ) ≤ (η_T / 2) * (n : ℝ) ^ 2 := by nlinarith
    have hed0_half := hed₀.trans (mul_le_mul_of_nonneg_right hη_ed_T (sq_nonneg _))
    push_cast at htri; linarith
  · let Wi_v := univ.filter (fun w ↦ c_T w = i ∧ Gn.Adj v w)
    let Wj_v := univ.filter (fun w ↦ c_T w = j ∧ Gn.Adj v w)
    have hsub1 : Wi_v \ Z ⊆ (V₀ i).filter (Gn.Adj v) := fun w hw ↦ by
      obtain ⟨hw1, hwZ⟩ := Finset.mem_sdiff.mp hw
      obtain ⟨_, hcw, hadj⟩ := Finset.mem_filter.mp hw1
      have heq_f := not_ne_iff.mp fun h ↦ hwZ (Finset.mem_filter.mpr ⟨mem_univ w, h⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_univ w, heq_f.symm.trans hcw⟩, hadj⟩
    have hsub2 : (V₀ j).filter (Gn.Adj v) \ Z ⊆ Wj_v := fun w hw ↦ by
      obtain ⟨hw1, hwZ⟩ := Finset.mem_sdiff.mp hw
      obtain ⟨hwV, hadj⟩ := Finset.mem_filter.mp hw1
      have heq_f := not_ne_iff.mp fun h ↦ hwZ (Finset.mem_filter.mpr ⟨mem_univ w, h⟩)
      exact Finset.mem_filter.mpr ⟨mem_univ w, heq_f.trans (Finset.mem_filter.mp hwV).2, hadj⟩
    have := Finset.card_sdiff_add_card_inter Wi_v Z
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := Wi_v) (s₂ := Z))
    have := Finset.card_le_card hsub1
    have := Finset.card_sdiff_add_card_inter ((V₀ j).filter (Gn.Adj v)) Z
    have := Finset.card_le_card
      (Finset.inter_subset_right (s₁ := (V₀ j).filter (Gn.Adj v)) (s₂ := Z))
    have := Finset.card_le_card hsub2
    have hmin_ij : #((V₀ i).filter (Gn.Adj v)) ≤ #((V₀ j).filter (Gn.Adj v)) := by
      simpa [h_in₀, hcv] using hc_T_min v j
    dsimp [Wi_v, Wj_v] at *; omega

private lemma eq_comap_of_near_balanced {h : GraphParameter} {n ℓ q z_err : ℕ} {a ε₀ C₁ c₄ : ℝ}
    (hn1 : 1 ≤ n) (hℓ : 2 ≤ ℓ) (hq : 2 ≤ q) (hε₀ : 0 < ε₀) (hC₁ : 0 < C₁) (hc₄ : 0 < c₄)
    (Gn : SimpleGraph (Fin n)) [DecidableRel Gn.Adj] (c_T : Fin n → Fin ℓ)
    (hGn_free : (turanGraphPlus (ℓ * q) ℓ).Free Gn)
    (hLip : ∀ G' H' : SimpleGraph (Fin n),
      |h G' - h H'| ≤ C₁ * (editDist G' H' : ℝ) * (n : ℝ) ^ a)
    (hd_lb : ∀ G' : SimpleGraph (Fin n), G' ≤ (⊤ : SimpleGraph (Fin ℓ)).comap c_T →
      c₄ * (editDist ((⊤ : SimpleGraph (Fin ℓ)).comap c_T) G' : ℝ) * (n : ℝ) ^ a ≤
        h ((⊤ : SimpleGraph (Fin ℓ)).comap c_T) - h G')
    (hT_le_G : h ((⊤ : SimpleGraph (Fin ℓ)).comap c_T) ≤ h Gn)
    (hW_card : ∀ j : Fin ℓ, (ε₀ / 2) * (n : ℝ) ≤ (#(univ.filter (fun w ↦ c_T w = j)) : ℝ))
    (hq1_ε : ((q + 1 : ℕ) : ℝ) ≤ (ε₀ / 8) * (n : ℝ))
    (hq1_γ : ((q + 1 : ℕ) : ℝ) ≤
      (min (ε₀ / 8) (c₄ * (ε₀ / (8 * ((ℓ * q + 1 : ℕ) : ℝ))) / (8 * C₁)) / 8) * (n : ℝ))
    (hZ_γ : (z_err : ℝ) ≤
      (min (ε₀ / 8) (c₄ * (ε₀ / (8 * ((ℓ * q + 1 : ℕ) : ℝ))) / (8 * C₁)) / 16) * (n : ℝ))
    (hed_GT : (editDist Gn ((⊤ : SimpleGraph (Fin ℓ)).comap c_T) : ℝ) ≤
      min ((ε₀ / (8 * ((ℓ * q + 1 : ℕ) : ℝ))) * ε₀ / 16)
        (min (ε₀ / (8 * ((ℓ * q + 1 : ℕ) : ℝ)))
          (min (ε₀ / 8) (c₄ * (ε₀ / (8 * ((ℓ * q + 1 : ℕ) : ℝ))) / (8 * C₁)) /
            (4 * ((ℓ * q + 1 : ℕ) : ℝ))) *
          min (ε₀ / 8) (c₄ * (ε₀ / (8 * ((ℓ * q + 1 : ℕ) : ℝ))) / (8 * C₁)) / 16) *
        (n : ℝ) ^ 2)
    (hdeg_W : ∀ (i j : Fin ℓ) (v : Fin n), c_T v = i →
      #(univ.filter (fun w ↦ c_T w = i ∧ Gn.Adj v w)) ≤
        #(univ.filter (fun w ↦ c_T w = j ∧ Gn.Adj v w)) + 2 * z_err) :
    (⊤ : SimpleGraph (Fin ℓ)).comap c_T = Gn := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  let T : SimpleGraph (Fin n) := (⊤ : SimpleGraph (Fin ℓ)).comap c_T
  let W : Fin ℓ → Finset (Fin n) := fun j ↦ univ.filter (fun w ↦ c_T w = j)
  let β₀ : ℝ := ε₀ / (8 * ((ℓ * q + 1 : ℕ) : ℝ)); have hβ₀ : 0 < β₀ := by positivity
  let γ : ℝ := min (ε₀ / 8) (c₄ * β₀ / (8 * C₁)); have hγ : 0 < γ := by positivity
  let δ_A : ℝ := min β₀ (γ / (4 * ((ℓ * q + 1 : ℕ) : ℝ))); have hδ_A : 0 < δ_A := by positivity
  let η_T : ℝ := min (β₀ * ε₀ / 16) (δ_A * γ / 16); have hη_T : 0 < η_T := by positivity
  change (editDist Gn T : ℝ) ≤ η_T * (n : ℝ) ^ 2 at hed_GT
  change ((q + 1 : ℕ) : ℝ) ≤ (γ / 8) * (n : ℝ) at hq1_γ
  change (z_err : ℝ) ≤ (γ / 16) * (n : ℝ) at hZ_γ
  let missDeg : Fin n → ℕ := fun u ↦ #(univ.filter (fun w ↦ c_T w ≠ c_T u ∧ ¬ Gn.Adj u w))
  have hsum_miss_ed : (∑ u : Fin n, missDeg u) ≤ 2 * editDist T (Gn ⊓ T) := by
    refine (sum_filter_le_two_mul_card_sym2 (fun u w ↦ c_T w ≠ c_T u ∧ ¬ Gn.Adj u w)).trans
      (Nat.mul_le_mul_left 2 (card_le_editDist_of_le inf_le_right ?_))
    intro e he; rcases Finset.mem_image.mp he with ⟨⟨x, y⟩, hxy, rfl⟩
    obtain ⟨hne_c, hnadj⟩ := (Finset.mem_filter.mp hxy).2
    exact ⟨hne_c.symm, fun hinf ↦ hnadj hinf.1⟩
  have hsum_miss_ub : ((∑ u : Fin n, missDeg u : ℕ) : ℝ) ≤ 2 * η_T * (n : ℝ) ^ 2 := by
    have hed_le : editDist T (Gn ⊓ T) ≤ editDist Gn T := by have := editDist_inf_add Gn T; omega
    have h1 := Nat.cast_le (α := ℝ).mpr (hsum_miss_ed.trans (Nat.mul_le_mul_left 2 hed_le))
    rw [Nat.cast_mul, Nat.cast_ofNat] at h1; linarith
  let BadOf : ℝ → Finset (Fin n) := fun θ ↦ univ.filter (fun u ↦ ⌊θ * (n : ℝ)⌋₊ < missDeg u)
  have hBad_ub : ∀ {θ : ℝ}, 0 < θ → (#(BadOf θ) : ℝ) ≤ (2 * η_T / θ) * (n : ℝ) := fun {θ} hθ ↦ by
    have hu_lb : ∀ u ∈ BadOf θ, θ * (n : ℝ) ≤ (missDeg u : ℝ) := fun u hu ↦
      le_of_not_ge fun hge ↦ not_le_of_gt (Finset.mem_filter.mp hu).2
        ((Nat.le_floor_iff (by positivity)).mpr hge)
    have hprod : (#(BadOf θ) : ℝ) * (θ * (n : ℝ)) ≤ 2 * η_T * (n : ℝ) ^ 2 :=
      calc (#(BadOf θ) : ℝ) * (θ * (n : ℝ)) = ∑ _u ∈ BadOf θ, θ * (n : ℝ) := by simp
        _ ≤ ∑ u ∈ BadOf θ, (missDeg u : ℝ) := Finset.sum_le_sum hu_lb
        _ ≤ ∑ u : Fin n, (missDeg u : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
        _ ≤ 2 * η_T * (n : ℝ) ^ 2 := by simpa only [Nat.cast_sum] using hsum_miss_ub
    have hdiv := (le_div_iff₀ (show 0 < θ * (n : ℝ) by positivity)).mpr hprod
    have hsimp : (2 * η_T * (n : ℝ) ^ 2) / (θ * (n : ℝ)) = (2 * η_T / θ) * (n : ℝ) := by
      have := hn_pos.ne'; have := hθ.ne'; field_simp
    rwa [hsimp] at hdiv
  have hA_min_of : ∀ {θ : ℝ}, 0 < θ → θ ≤ β₀ → (#(BadOf θ) : ℝ) ≤ (ε₀ / 8) * (n : ℝ) →
      ∀ j : Fin ℓ, (ℓ * q + 1) * ⌊θ * (n : ℝ)⌋₊ + q ≤
        #(univ.filter (fun u ↦ c_T u = j ∧ missDeg u ≤ ⌊θ * (n : ℝ)⌋₊)) := by
    intro θ hθ hθ_le hBad_ε j
    let Goodj := univ.filter (fun u ↦ c_T u = j ∧ missDeg u ≤ ⌊θ * (n : ℝ)⌋₊)
    have hsub : W j \ BadOf θ ⊆ Goodj := fun u hu ↦
      Finset.mem_filter.mpr ⟨mem_univ u, (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2,
        not_lt.mp fun hlt ↦ (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨mem_univ u, hlt⟩)⟩
    have := Finset.card_sdiff_add_card_inter (W j) (BadOf θ)
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := W j) (s₂ := BadOf θ))
    have := Finset.card_le_card hsub
    have hGood_r : (3 * ε₀ / 8) * (n : ℝ) ≤ (#Goodj : ℝ) := by
      have hnat := Nat.cast_le (α := ℝ).mpr (by omega : #(W j) ≤ #Goodj + #(BadOf θ))
      rw [Nat.cast_add] at hnat; linarith [hW_card j]
    have hlhs_r : (((ℓ * q + 1) * ⌊θ * (n : ℝ)⌋₊ + q : ℕ) : ℝ) ≤ (3 * ε₀ / 8) * (n : ℝ) := by
      have hfl := (Nat.floor_le (by positivity : 0 ≤ θ * (n : ℝ))).trans
        (mul_le_mul_of_nonneg_right hθ_le hn_pos.le)
      have hprod : ((ℓ * q + 1 : ℕ) : ℝ) * (β₀ * (n : ℝ)) = (ε₀ / 8) * (n : ℝ) := by
        dsimp [β₀]; have hne : ((ℓ * q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
      have hmul := (mul_le_mul_of_nonneg_left hfl (Nat.cast_nonneg _)).trans_eq hprod
      have hq_r : (q : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ q)
      rw [Nat.cast_add, Nat.cast_mul]; linarith [hq1_ε]
    exact Nat.cast_le.mp (hlhs_r.trans hGood_r)
  have hBad_β₀ : (#(BadOf β₀) : ℝ) ≤ (ε₀ / 8) * (n : ℝ) :=
    (hBad_ub hβ₀).trans (mul_le_mul_of_nonneg_right
      ((div_le_iff₀ hβ₀).mpr (by linarith [min_le_left (β₀ * ε₀ / 16) (δ_A * γ / 16)])) hn_pos.le)
  have hindep_β₀ : ∀ (i : Fin ℓ) {u v : Fin n},
      c_T u = i → missDeg u ≤ ⌊β₀ * (n : ℝ)⌋₊ →
      c_T v = i → missDeg v ≤ ⌊β₀ * (n : ℝ)⌋₊ → ¬ Gn.Adj u v := fun i u v hcu hmu hcv hmv ↦ by
    have hB_empty : univ.filter (fun w ↦ c_T w = i ∧
        n + 1 ≤ #(univ.filter (fun z ↦ c_T z = i ∧ Gn.Adj w z))) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro w _ hw
      have := (Finset.card_le_univ (univ.filter (fun z ↦ c_T z = i ∧ Gn.Adj w z))).trans_eq
        (Fintype.card_fin n); omega
    exact claim_no_adj_good_goodOrBad (d_int := n + 1) (err := 0) hℓ hq hGn_free
      (hA_min_of hβ₀ le_rfl hBad_β₀) (i := i) (by rw [hB_empty]; simp) (by rw [hB_empty]; simp)
      u (Finset.mem_filter.mpr ⟨mem_univ u, hcu, hmu⟩)
      v (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem_univ v, hcv, hmv⟩))
  have hBad_δA_γ : (#(BadOf δ_A) : ℝ) ≤ (γ / 8) * (n : ℝ) :=
    (hBad_ub hδ_A).trans (mul_le_mul_of_nonneg_right
      ((div_le_iff₀ hδ_A).mpr (by linarith [min_le_right (β₀ * ε₀ / 16) (δ_A * γ / 16)])) hn_pos.le)
  have hBad_δA_ε : (#(BadOf δ_A) : ℝ) ≤ (ε₀ / 8) * (n : ℝ) := hBad_δA_γ.trans
    (mul_le_mul_of_nonneg_right (by have : γ ≤ ε₀ / 8 := min_le_left _ _; linarith) hn_pos.le)
  have hint_lt : ∀ v : Fin n,
      (#(univ.filter (fun w ↦ c_T w = c_T v ∧ Gn.Adj v w)) : ℝ) ≤ γ * (n : ℝ) := fun v ↦ by
    let i := c_T v; let d_int : ℕ := ⌈γ * (n : ℝ)⌉₊
    suffices hlt : #(univ.filter (fun w ↦ c_T w = i ∧ Gn.Adj v w)) < d_int from
      (Nat.lt_ceil.mp hlt).le
    by_contra hge; have hge' := not_lt.mp hge
    have hd_int_ge : (ℓ * q) * ⌊δ_A * (n : ℝ)⌋₊ + q + 2 * z_err + #(BadOf δ_A) ≤ d_int := by
      have hfl := (Nat.floor_le (by positivity : 0 ≤ δ_A * (n : ℝ))).trans
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hn_pos.le)
      have h1 : (ℓ : ℝ) * (q : ℝ) * (⌊δ_A * (n : ℝ)⌋₊ : ℝ) ≤ (γ / 4) * (n : ℝ) := by
        have hprod : ((ℓ * q + 1 : ℕ) : ℝ) *
            ((γ / (4 * ((ℓ * q + 1 : ℕ) : ℝ))) * (n : ℝ)) = (γ / 4) * (n : ℝ) := by
          have hne : ((ℓ * q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp
        simpa [Nat.cast_mul, mul_assoc] using (mul_le_mul (Nat.cast_le.mpr (Nat.le_succ (ℓ * q)))
          hfl (Nat.cast_nonneg _) (by positivity)).trans_eq hprod
      have hq_r : (q : ℝ) ≤ (γ / 8) * (n : ℝ) := (Nat.cast_le.mpr (Nat.le_succ q)).trans hq1_γ
      have hc : γ * (n : ℝ) ≤ (d_int : ℝ) := Nat.le_ceil _
      exact Nat.cast_le (α := ℝ).mp (by push_cast; linarith [h1, hq_r, hZ_γ, hBad_δA_γ, hc])
    have hno_good := claim_no_adj_good_goodOrBad (d_miss := ⌊δ_A * (n : ℝ)⌋₊) (d_int := d_int)
      (err := 2 * z_err) hℓ hq hGn_free (hA_min_of hδ_A (min_le_left _ _) hBad_δA_ε) (i := i)
      (fun w hw j ↦ hdeg_W i j w (Finset.mem_filter.mp hw).2.1) (fun _ ↦ hd_int_ge)
    have hsub_bad : univ.filter (fun w ↦ c_T w = i ∧ Gn.Adj v w) ⊆ BadOf δ_A := fun w hw ↦ by
      obtain ⟨_, hcw, hadj⟩ := Finset.mem_filter.mp hw
      refine Finset.mem_filter.mpr ⟨mem_univ w, not_le.mp fun hmw ↦ ?_⟩
      exact hno_good w (Finset.mem_filter.mpr ⟨mem_univ w, hcw, hmw⟩)
        v (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_univ v, rfl, hge'⟩)) hadj.symm
    have hle_bad : (d_int : ℝ) ≤ (#(BadOf δ_A) : ℝ) :=
      Nat.cast_le.mpr (hge'.trans (Finset.card_le_card hsub_bad))
    have hc : γ * (n : ℝ) ≤ (d_int : ℝ) := Nat.le_ceil _
    have hγn_pos : 0 < γ * (n : ℝ) := by positivity
    linarith
  let X : Finset (Fin n) := (BadOf β₀).filter (fun v ↦ ∃ w, c_T w = c_T v ∧ Gn.Adj v w)
  have hed_G_inf : (editDist Gn (Gn ⊓ T) : ℝ) ≤ γ * (#X : ℝ) * (n : ℝ) := by
    let covX : Finset (Sym2 (Fin n)) := X.biUnion fun v ↦
      (univ.filter (fun w ↦ c_T w = c_T v ∧ Gn.Adj v w)).image (fun w ↦ s(v, w))
    have h1 : editDist Gn (Gn ⊓ T) ≤ #covX :=
      editDist_le_card_of_le inf_le_left fun x y hGxy hninf ↦ by
        have hce : c_T x = c_T y := not_ne_iff.mp fun hne ↦ hninf ⟨hGxy, hne⟩
        by_cases hxB : x ∈ BadOf β₀
        · exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨hxB, y, hce.symm, hGxy⟩,
            Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨mem_univ y, hce.symm, hGxy⟩, rfl⟩⟩
        · have hyB : y ∈ BadOf β₀ := by
            by_contra hyB
            exact hindep_β₀ (c_T x) rfl
              (not_lt.mp fun h ↦ hxB (Finset.mem_filter.mpr ⟨mem_univ x, h⟩))
              hce.symm (not_lt.mp fun h ↦ hyB (Finset.mem_filter.mpr ⟨mem_univ y, h⟩)) hGxy
          exact Finset.mem_biUnion.mpr ⟨y, Finset.mem_filter.mpr ⟨hyB, x, hce, hGxy.symm⟩,
            Finset.mem_image.mpr
              ⟨x, Finset.mem_filter.mpr ⟨mem_univ x, hce, hGxy.symm⟩, Sym2.eq_swap⟩⟩
    have h2 : #covX ≤ ∑ v ∈ X, #(univ.filter (fun w ↦ c_T w = c_T v ∧ Gn.Adj v w)) :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun v _ ↦ Finset.card_image_le)
    calc (editDist Gn (Gn ⊓ T) : ℝ)
        ≤ ∑ v ∈ X, (#(univ.filter (fun w ↦ c_T w = c_T v ∧ Gn.Adj v w)) : ℝ) := by
          simpa only [Nat.cast_sum] using Nat.cast_le (α := ℝ).mpr (h1.trans h2)
      _ ≤ ∑ _v ∈ X, γ * (n : ℝ) := Finset.sum_le_sum fun v _ ↦ hint_lt v
      _ = γ * (#X : ℝ) * (n : ℝ) := by simp; ring
  have hed_T_inf : (β₀ / 2) * (#X : ℝ) * (n : ℝ) ≤ (editDist T (Gn ⊓ T) : ℝ) := by
    have hv_lb : ∀ v ∈ X, β₀ * (n : ℝ) ≤ (missDeg v : ℝ) := fun v hv ↦
      le_of_not_ge fun hge ↦ not_le_of_gt (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
        ((Nat.le_floor_iff (by positivity)).mpr hge)
    have hsum_X : (#X : ℝ) * (β₀ * (n : ℝ)) ≤ 2 * (editDist T (Gn ⊓ T) : ℝ) :=
      calc (#X : ℝ) * (β₀ * (n : ℝ)) = ∑ _v ∈ X, β₀ * (n : ℝ) := by simp
        _ ≤ ∑ v ∈ X, (missDeg v : ℝ) := Finset.sum_le_sum hv_lb
        _ ≤ ∑ u : Fin n, (missDeg u : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
        _ ≤ 2 * (editDist T (Gn ⊓ T) : ℝ) := by
            simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] using
              Nat.cast_le (α := ℝ).mpr hsum_miss_ed
    linarith
  have hrpow_a_nn : 0 ≤ (n : ℝ) ^ a := Real.rpow_nonneg hn_pos.le a
  have hrpow_a1_pos : 0 < (n : ℝ) ^ (a + 1) := Real.rpow_pos_of_pos hn_pos (a + 1)
  have hrpow_a1 : (n : ℝ) * (n : ℝ) ^ a = (n : ℝ) ^ (a + 1) := by
    rw [Real.rpow_add hn_pos a 1, Real.rpow_one, mul_comm]
  have hG_sub_inf : h Gn - h (Gn ⊓ T) ≤ C₁ * γ * (#X : ℝ) * (n : ℝ) ^ (a + 1) :=
    calc h Gn - h (Gn ⊓ T)
        ≤ C₁ * (γ * (#X : ℝ) * (n : ℝ)) * (n : ℝ) ^ a :=
          ((le_abs_self _).trans (hLip Gn (Gn ⊓ T))).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hed_G_inf hC₁.le) hrpow_a_nn)
      _ = C₁ * γ * (#X : ℝ) * (n : ℝ) ^ (a + 1) := by rw [← hrpow_a1]; ring
  have hT_sub_inf : (c₄ * β₀ / 2) * (#X : ℝ) * (n : ℝ) ^ (a + 1) ≤ h T - h (Gn ⊓ T) :=
    calc (c₄ * β₀ / 2) * (#X : ℝ) * (n : ℝ) ^ (a + 1)
        = c₄ * ((β₀ / 2) * (#X : ℝ) * (n : ℝ)) * (n : ℝ) ^ a := by rw [← hrpow_a1]; ring
      _ ≤ h T - h (Gn ⊓ T) := (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hed_T_inf hc₄.le) hrpow_a_nn).trans
            (hd_lb (Gn ⊓ T) inf_le_right)
  have hX_zero : #X = 0 := by
    by_contra hX_ne
    have hX_pos : (0 : ℝ) < (#X : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hX_ne)
    have hCγ : C₁ * γ ≤ c₄ * β₀ / 8 := by
      have := (le_div_iff₀ (mul_pos (by norm_num) hC₁)).mp
        (min_le_right (ε₀ / 8) (c₄ * β₀ / (8 * C₁)))
      linarith
    have hub := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCγ hX_pos.le) hrpow_a1_pos.le
    have hpos_term : 0 < (c₄ * β₀ / 8) * (#X : ℝ) * (n : ℝ) ^ (a + 1) :=
      mul_pos (mul_pos (div_pos (mul_pos hc₄ hβ₀) (by norm_num)) hX_pos) hrpow_a1_pos
    linarith
  have hGn_le_T : Gn ≤ T := by
    have hed0 : editDist Gn (Gn ⊓ T) = 0 := by
      rw [hX_zero, Nat.cast_zero, mul_zero, zero_mul] at hed_G_inf
      exact Nat.eq_zero_of_le_zero (Nat.cast_le (α := ℝ).mp (by rwa [Nat.cast_zero]))
    rw [eq_of_le_of_editDist_eq_zero inf_le_left hed0]; exact inf_le_right
  have hed_TGn : editDist T Gn = 0 := by
    have hd_TGn := hd_lb Gn hGn_le_T; by_contra hne0
    have hpos_lhs : 0 < c₄ * (editDist T Gn : ℝ) * (n : ℝ) ^ a := mul_pos
      (mul_pos hc₄ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne0))) (Real.rpow_pos_of_pos hn_pos a)
    linarith
  exact eq_of_le_of_editDist_eq_zero hGn_le_T hed_TGn

/-- **Theorem 4.3 (`a ≥ 0` formulation)**: if `h` is weakly `k`-ESS-stable and balanced with
non-negative exponent (`h.IsBalancedForNonneg k`), and `P` is an edge-critical `GraphPartition`
with abstract chromatic number `k`, then for all sufficiently large `n` there exists an `n`-vertex
complete `(k - 1)`-partite graph `T` such that `partitionTuranFun h n P = h T`. -/
theorem GraphParameter.IsBalancedForNonneg.exact_of_isEdgeCritical {h : GraphParameter} {k : ℕ}
    {P : GraphPartition} (hStab : h.IsWeaklyESSStable k) (hBal : h.IsBalancedForNonneg k)
    (hCrit : P.IsEdgeCritical k) :
    ∀ᶠ n in atTop, ∃ T : SimpleGraph (Fin n),
      IsCompleteMultipartiteWithParts (k - 1) T ∧ partitionTuranFun h n P = h T := by
  classical
  have hk2 : 2 ≤ k := hStab.1.two_le
  obtain ⟨hSuit, hChi, hCrit_free⟩ := (GraphPartition.isEdgeCritical_def P k).mp hCrit
  have hSk : P.IsSuitableAt k := (hSuit.abstractChromaticNumber_eq_coe_iff).mp hChi
  obtain ⟨m_allow, hm_allow⟩ := eventually_atTop.mp hSk.2.1
  obtain ⟨m_crit, hm_crit⟩ := eventually_atTop.mp hCrit_free
  rcases eq_or_lt_of_le hk2 with rfl | hk3
  · let m : ℕ := max 2 m_crit
    filter_upwards [eventually_ge_atTop (max m_allow m)] with n hn
    have hbot_min := isCompleteMultipartiteWithMinPart_one_bot ((le_max_left m_allow m).trans hn)
    obtain ⟨G, hG_all, hG_eq⟩ :=
      exists_eq_partitionTuranFun h ⟨⊥, hm_allow m_allow le_rfl ⊥ hbot_min⟩
    have hG_bot : G = ⊥ := eq_bot_of_turanGraphPlus_one_free (le_max_left 2 m_crit)
      ((le_max_right m_allow m).trans hn) (hm_crit m (le_max_right 2 m_crit) G hG_all)
    exact ⟨⊥, hbot_min.isCompleteMultipartiteWithParts, hG_eq.symm.trans (by rw [hG_bot])⟩
  · let ℓ : ℕ := k - 1; have hℓ : 2 ≤ ℓ := by omega
    have hWrt := hBal.isWeaklyESSStableWrt_of_isSuitable hStab hSuit hChi
    obtain ⟨a, _, hExp⟩ := (GraphParameter.isBalancedForNonneg_def h k).mp hBal
    have hne_ev : ∀ᶠ n in atTop, ∃ H : SimpleGraph (Fin n), P.allowed H := by
      filter_upwards [eventually_ge_atTop (ℓ * m_allow)] with n hn
      exact ⟨turanGraph n ℓ, hm_allow m_allow le_rfl _
        (isCompleteMultipartiteWithMinPart_turanGraph (by omega) hn)⟩
    let G : ∀ n, SimpleGraph (Fin n) := fun n ↦
      if hne : ∃ H : SimpleGraph (Fin n), P.allowed H then
        (exists_eq_partitionTuranFun h hne).choose else ⊥
    have hG_all : ∀ᶠ n in atTop, P.allowed (G n) := by
      filter_upwards [hne_ev] with n hne
      simpa [G, hne] using (exists_eq_partitionTuranFun h hne).choose_spec.1
    have hG_eq : ∀ᶠ n in atTop, h (G n) = partitionTuranFun h n P := by
      filter_upwards [hne_ev] with n hne
      simpa [G, hne] using (exists_eq_partitionTuranFun h hne).choose_spec.2
    obtain ⟨T₀, hT₀_parts, hEdit₀⟩ := hWrt G hG_all
      ⟨fun _ ↦ 0, Asymptotics.isLittleO_zero _ _, by filter_upwards [hG_eq] with n hn; simp [hn]⟩
    obtain ⟨ε₀, hε₀, hT₀_min⟩ :=
      hExp.eventually_realMinPart_of_editDist_littleO hk3 hSuit hChi hG_eq hT₀_parts hEdit₀
    obtain ⟨C₁, hC₁, hLip_ev⟩ := exists_lipschitz_editDist_of_isBalancedForWithExp hExp
    have hExp_d := (GraphParameter.isBalancedForWithExp_def h k a).mp hExp |>.2.2.2.2
    obtain ⟨c₄, _, N_d, hc₄, _, hd_spec⟩ := hExp_d (ε₀ / 2) (by positivity)
    let q : ℕ := max 2 m_crit
    have hm_lq : m_crit ≤ ℓ * q := (le_max_right 2 m_crit).trans
      (Nat.le_mul_of_pos_left q (by omega))
    let β₀ : ℝ := ε₀ / (8 * ((ℓ * q + 1 : ℕ) : ℝ)); have hβ₀ : 0 < β₀ := by positivity
    let γ : ℝ := min (ε₀ / 8) (c₄ * β₀ / (8 * C₁)); have hγ : 0 < γ := by positivity
    let δ_A : ℝ := min β₀ (γ / (4 * ((ℓ * q + 1 : ℕ) : ℝ))); have hδ_A : 0 < δ_A := by positivity
    let η_T : ℝ := min (β₀ * ε₀ / 16) (δ_A * γ / 16); have hη_T : 0 < η_T := by positivity
    let η_Z : ℝ := min (min (ε₀ / 4) (γ / 16)) (η_T / 2); have hη_Z : 0 < η_Z := by positivity
    let η_ed : ℝ := min (ε₀ * η_Z / 2) (η_T / 2)
    let N_big : ℕ := max (max 1 N_d)
      (⌈max ((m_allow : ℝ) / (ε₀ / 2)) (((q + 1 : ℕ) : ℝ) / min (ε₀ / 8) (γ / 8))⌉₊ + 1)
    filter_upwards [eventually_ge_atTop N_big, hG_all, hG_eq, hT₀_min, hLip_ev,
      hEdit₀.bound (show 0 < η_ed by positivity)] with n hn hGn_all hGn_eq hT₀n hLip hedit₀
    have hn1 : 1 ≤ n := ((le_max_left 1 N_d).trans (le_max_left _ _)).trans hn
    have hNd : N_d ≤ n := ((le_max_right 1 N_d).trans (le_max_left _ _)).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hn_thresh : max ((m_allow : ℝ) / (ε₀ / 2))
        (((q + 1 : ℕ) : ℝ) / min (ε₀ / 8) (γ / 8)) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_succ _).trans ((le_max_right _ _).trans hn)))
    have hq1_min : ((q + 1 : ℕ) : ℝ) ≤ min (ε₀ / 8) (γ / 8) * (n : ℝ) := by
      have hpos : (0 : ℝ) < min (ε₀ / 8) (γ / 8) := by positivity
      linarith [(div_le_iff₀ hpos).mp ((le_max_right _ _).trans hn_thresh)]
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)] at hedit₀
    obtain ⟨c_T, z_err, hZ_ub, hW_card, hed_GT, hdeg_W⟩ :=
      exists_optimal_recoloring hn1 hℓ hε₀ ((min_le_left _ _).trans (min_le_left _ _))
        (min_le_right _ _) (min_le_left _ _) (min_le_right _ _) (G n) (T₀ n) hT₀n hedit₀
    let T : SimpleGraph (Fin n) := (⊤ : SimpleGraph (Fin ℓ)).comap c_T
    have hT_min := isCompleteMultipartiteWithRealMinPart_comap_top c_T hW_card
    have hT_all := hm_allow m_allow le_rfl T
      (isCompleteMultipartiteWithMinPart_of_realMinPart (by positivity)
        ((le_max_left _ _).trans hn_thresh) hT_min)
    have hTGn := eq_comap_of_near_balanced hn1 hℓ (le_max_left 2 m_crit) hε₀ hC₁ hc₄ (G n) c_T
      (hm_crit (ℓ * q) hm_lq (G n) hGn_all) hLip
      (fun G' hle ↦ (hd_spec n hNd T G' hT_min hle).1)
      (hGn_eq.symm ▸ le_partitionTuranFun h hT_all) hW_card
      (hq1_min.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn_pos.le))
      (hq1_min.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hn_pos.le))
      (hZ_ub.trans (mul_le_mul_of_nonneg_right
        ((min_le_left _ _).trans (min_le_right _ _)) hn_pos.le)) hed_GT hdeg_W
    exact ⟨T, hT_min.isCompleteMultipartiteWithParts,
      hGn_eq.symm.trans (congrArg (fun G' : SimpleGraph (Fin n) ↦ h G') hTGn.symm)⟩

/-- **Theorem 4.3 (`a > 0` literal formulation)**: specialization of
`GraphParameter.IsBalancedForNonneg.exact_of_isEdgeCritical` to `GraphParameter.IsBalancedFor`. -/
theorem GraphParameter.IsBalancedFor.exact_of_isEdgeCritical {h : GraphParameter} {k : ℕ}
    {P : GraphPartition} (hStab : h.IsWeaklyESSStable k) (hBal : h.IsBalancedFor k)
    (hCrit : P.IsEdgeCritical k) :
    ∀ᶠ n in atTop, ∃ T : SimpleGraph (Fin n),
      IsCompleteMultipartiteWithParts (k - 1) T ∧ partitionTuranFun h n P = h T :=
  hBal.isBalancedForNonneg.exact_of_isEdgeCritical hStab hCrit

end ExactnessProof

end Papers.arxiv_2410_09617
