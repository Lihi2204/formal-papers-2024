module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, "Parameterized Algorithms for Editing to Uniform Cluster Graph", arXiv:2404.10023,
   https://arxiv.org/abs/2404.10023, DOI: https://doi.org/10.1016/j.tcs.2026.116197. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2404_10023.HolyerReduction
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Card

/-!
# Variable- and Buffer-Torus State Extraction (`arXiv:2404.10023`, §3)

Extracts the two-state (`U`-state / `D`-state) rigidity of every variable torus `T_v` and every
`3`-clause buffer torus `T_aux` inside `buildHolyerGraph N clauses`.
-/

public section

namespace Papers.arxiv_2404_10023

open Cslib.Logic.PL Cslib.Complexity Finset

/-- **Variable-Torus Extraction**: Given a `K_3`-edge partition `P` of `buildHolyerGraph N clauses`,
every variable torus `T_v` (`v < N`) is strictly in `U`-state (`σ v = true`) or `D`-state
(`σ v = false`). -/
theorem holyer_varTorus_state {N : ℕ} {clauses : List (List (ℕ × Bool × ℕ))}
    (hval : IsValidAnnotated N clauses)
    {P : Finset (Finset {u // u ∈ (buildHolyerGraph N clauses).vertices})}
    (hP : IsKdEdgePartition (buildHolyerGraph N clauses).induced 3 P)
    (v : ℕ) (hv : v < N) :
    let embed : TorusV → {u // u ∈ (buildHolyerGraph N clauses).vertices} := fun u =>
      ⟨54 * v + torusToNat u, by simp [buildHolyerGraph_def]; have := torusToNat_lt u; omega⟩
    (∀ r c, isUPortCell r c = false → (triU r c).image embed ∈ P) ∨
    (∀ r c, isDPortCell r c = false → (triD r c).image embed ∈ P) := by
  classical
  intro embed
  have hemb_inj : Function.Injective embed := fun a b h =>
    torusToNat_injective (by
      have := congrArg Subtype.val h; dsimp [embed] at this; omega)
  let Pv : Finset (Finset TorusV) :=
    (Finset.univ : Finset (Finset TorusV)).filter fun Q => Q.image embed ∈ P
  have hcl : ∀ Q ∈ Pv, torusGraph.IsNClique 3 Q := by
    intro Q hQ
    rw [Finset.mem_filter] at hQ
    have hclG := hP.isNClique _ hQ.2
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      have hadjG := hclG.1 (Finset.mem_image_of_mem _ ha) (Finset.mem_image_of_mem _ hb)
        (fun h => hab (hemb_inj h))
      exact holyer_adj_within_varTorus hval hv hadjG
    · have h3 := hclG.2
      rw [Finset.card_image_of_injective _ hemb_inj] at h3
      exact h3
  have hdisj : ∀ Q₁ ∈ Pv, ∀ Q₂ ∈ Pv, Q₁ ≠ Q₂ → (Q₁ ∩ Q₂).card ≤ 1 := by
    intro Q₁ hQ₁ Q₂ hQ₂ hne
    rw [Finset.mem_filter] at hQ₁ hQ₂
    have hne' : Q₁.image embed ≠ Q₂.image embed := fun h => hne (by
      ext x; constructor <;> intro hx
      · have := h ▸ Finset.mem_image_of_mem embed hx
        rw [Finset.mem_image] at this
        obtain ⟨y, hy, hyx⟩ := this
        exact hemb_inj hyx ▸ hy
      · have := h.symm ▸ Finset.mem_image_of_mem embed hx
        rw [Finset.mem_image] at this
        obtain ⟨y, hy, hyx⟩ := this
        exact hemb_inj hyx ▸ hy)
    have hle := hP.edge_disjoint _ hQ₁.2 _ hQ₂.2 hne'
    rw [← Finset.image_inter _ _ hemb_inj, Finset.card_image_of_injective _ hemb_inj] at hle
    exact hle
  have hcov : ∀ u w : TorusV, torusGraph.Adj u w → isTorusPortEdge u w = false →
      ∃ Q ∈ Pv, u ∈ Q ∧ w ∈ Q := by
    intro u w huw hnp
    have hnd1 := isDeletedUnitEdge_false_of_nonport hval (v := v) hnp
    have hnp_sym : isTorusPortEdge w u = false :=
      (by decide : ∀ a b : TorusV, isTorusPortEdge a b = false → isTorusPortEdge b a = false)
        u w hnp
    have hnd2 := isDeletedUnitEdge_false_of_nonport hval (v := v) hnp_sym
    have hadjG := varTorus_adj_in_holyer hv huw ⟨hnd1, hnd2⟩
    obtain ⟨Q', hQ'P, hu', hw'⟩ := hP.covers_edges _ _ hadjG
    obtain ⟨a, b, c, hab, hac, hbc, hQ'eq⟩ := Finset.card_eq_three.mp (hP.isNClique Q' hQ'P).2
    have hsub_in : ∀ z ∈ Q', 54 * v ≤ z.1 ∧ z.1 < 54 * (v + 1) := by
      intro z hz
      by_cases hzu : z = embed u
      · rw [hzu]; dsimp [embed]; have := torusToNat_lt u; omega
      · by_cases hzw : z = embed w
        · rw [hzw]; dsimp [embed]; have := torusToNat_lt w; omega
        · have hx_in : 54 * v ≤ (embed u).1 ∧ (embed u).1 < 54 * (v + 1) := by
            dsimp [embed]; have := torusToNat_lt u; omega
          have hy_in : 54 * v ≤ (embed w).1 ∧ (embed w).1 < 54 * (v + 1) := by
            dsimp [embed]; have := torusToNat_lt w; omega
          have hnp' : isTorusPortEdge (natToTorus ((embed u).1 - 54 * v) (by omega))
              (natToTorus ((embed w).1 - 54 * v) (by omega)) = false := by
            have hu_eq : (embed u).1 - 54 * v = torusToNat u := by dsimp [embed]; omega
            have hw_eq : (embed w).1 - 54 * v = torusToNat w := by dsimp [embed]; omega
            simpa [hu_eq, hw_eq, natToTorus_torusToNat] using hnp
          exact varTorus_nonport_tri_inside hval hv hadjG
            ((hP.isNClique Q' hQ'P).1 hu' hz (Ne.symm hzu))
            ((hP.isNClique Q' hQ'P).1 hw' hz (Ne.symm hzw))
            hx_in hy_in hnp'
    let Q : Finset TorusV := (Finset.univ : Finset TorusV).filter fun t => embed t ∈ Q'
    have hQeq : Q.image embed = Q' := by
      ext z
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Q]
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ht
      · intro hz
        have hzin := hsub_in z hz
        refine ⟨natToTorus (z.1 - 54 * v) (by omega), ?_, ?_⟩
        · have hzeq : embed (natToTorus (z.1 - 54 * v) (by omega)) = z := by
            apply Subtype.ext
            dsimp [embed]
            rw [torusToNat_natToTorus (z.1 - 54 * v) (by omega)]
            omega
          rw [hzeq]; exact hz
        · apply Subtype.ext
          dsimp [embed]
          rw [torusToNat_natToTorus (z.1 - 54 * v) (by omega)]
          omega
    refine ⟨Q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQeq.symm ▸ hQ'P⟩, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'⟩
  rcases torus_two_state hcl hdisj hcov with hU | hD
  · left
    intro r c hnp
    exact (Finset.mem_filter.mp (hU r c hnp)).2
  · right
    intro r c hnp
    exact (Finset.mem_filter.mp (hD r c hnp)).2

/-- If variable `v`'s torus `T_v` is in state `val` (`true` = `U`-state, `false` = `D`-state),
then for every opposite-polarity port `(!val, s)` and every edge `(a, b)` of that port, there is
a triangle `Q ∈ P` lying wholly inside `T_v` (from `torusNonPortU`/`torusNonPortD`) that covers
`(a, b)`. In particular, no triangle outside `T_v` (or any port triangle itself) can use `(a,
  b)`. -/
theorem varTorus_state_consumes_opp_port {N : ℕ} {clauses : List (List (ℕ × Bool × ℕ))}
    {P : Finset (Finset {u // u ∈ (buildHolyerGraph N clauses).vertices})}
    {v : ℕ} (hv : v < N) (val : Bool) (s : Fin 3)
    (hstate :
      let embed : TorusV → {u // u ∈ (buildHolyerGraph N clauses).vertices} := fun u =>
        ⟨54 * v + torusToNat u, by simp [buildHolyerGraph]; have := torusToNat_lt u; omega⟩
      if val then (∀ r c, isUPortCell r c = false → (triU r c).image embed ∈ P)
      else (∀ r c, isDPortCell r c = false → (triD r c).image embed ∈ P)) :
    let embed : TorusV → {u // u ∈ (buildHolyerGraph N clauses).vertices} := fun u =>
      ⟨54 * v + torusToNat u, by simp [buildHolyerGraph_def]; have := torusToNat_lt u; omega⟩
    ∀ u ∈ torusPortTri (!val) s, ∀ w ∈ torusPortTri (!val) s, u ≠ w →
      ∃ Q ∈ P, embed u ∈ Q ∧ embed w ∈ Q ∧
        ∃ t ∈ Q, t.1 < 54 * N ∧ t.1 / 54 = v ∧
          inLocalPort (!val) s.1 (t.1 % 54) = false := by
  intro embed u hu w hw hne
  cases val
  · simp only [Bool.false_eq_true, ↓reduceIte] at hstate
    simp only [Bool.not_false] at hu hw ⊢
    obtain ⟨hnc, hu', hw'⟩ := torus_nonport_D_covers.2.1 s u hu w hw hne
    have hQ := hstate (edgeToD u w).1 (edgeToD u w).2 hnc
    have hnot_sub : ∃ t ∈ triD (edgeToD u w).1 (edgeToD u w).2, t ∉ torusPortTri true s := by
      have hcard_le : (triD (edgeToD u w).1 (edgeToD u w).2 ∩ torusPortTri true s).card ≤ 2 := by
        have htri : ∀ r c, isDPortCell r c = false →
            (triD r c ∩ torusPortTri true s).card ≤ 2 :=
          (by decide : ∀ s' r c, isDPortCell r c = false →
            (triD r c ∩ torusPortTri true s').card ≤ 2) s
        exact htri _ _ hnc
      by_contra hall
      push Not at hall
      have hsub : triD (edgeToD u w).1 (edgeToD u w).2 ⊆ torusPortTri true s := hall
      have h3 : (triD (edgeToD u w).1 (edgeToD u w).2).card = 3 := (triD_isNClique _ _).2
      rw [Finset.inter_eq_left.mpr hsub] at hcard_le
      omega
    obtain ⟨t, ht_in, ht_not⟩ := hnot_sub
    refine ⟨(triD (edgeToD u w).1 (edgeToD u w).2).image embed, hQ,
      Finset.mem_image_of_mem _ hu', Finset.mem_image_of_mem _ hw', embed t,
      Finset.mem_image_of_mem _ ht_in, ?_, ?_, ?_⟩
    · dsimp [embed]; have := torusToNat_lt t; omega
    · dsimp [embed]; have := torusToNat_lt t; omega
    · dsimp [embed]
      have hmod : (54 * v + torusToNat t) % 54 = torusToNat t := by
        have := torusToNat_lt t; omega
      rw [hmod]
      exact Bool.eq_false_iff.mpr fun h => ht_not ((inLocalPort_iff true s t).mp h)
  · simp only [↓reduceIte] at hstate
    simp only [Bool.not_true] at hu hw ⊢
    obtain ⟨hnc, hu', hw'⟩ := torus_nonport_U_covers.2.1 s u hu w hw hne
    have hQ := hstate (edgeToU u w).1 (edgeToU u w).2 hnc
    have hnot_sub : ∃ t ∈ triU (edgeToU u w).1 (edgeToU u w).2, t ∉ torusPortTri false s := by
      have hcard_le : (triU (edgeToU u w).1 (edgeToU u w).2 ∩ torusPortTri false s).card ≤ 2 := by
        have htri : ∀ r c, isUPortCell r c = false →
            (triU r c ∩ torusPortTri false s).card ≤ 2 :=
          (by decide : ∀ s' r c, isUPortCell r c = false →
            (triU r c ∩ torusPortTri false s').card ≤ 2) s
        exact htri _ _ hnc
      by_contra hall
      push Not at hall
      have hsub : triU (edgeToU u w).1 (edgeToU u w).2 ⊆ torusPortTri false s := hall
      have h3 : (triU (edgeToU u w).1 (edgeToU u w).2).card = 3 := (triU_isNClique _ _).2
      rw [Finset.inter_eq_left.mpr hsub] at hcard_le
      omega
    obtain ⟨t, ht_in, ht_not⟩ := hnot_sub
    refine ⟨(triU (edgeToU u w).1 (edgeToU u w).2).image embed, hQ,
      Finset.mem_image_of_mem _ hu', Finset.mem_image_of_mem _ hw', embed t,
      Finset.mem_image_of_mem _ ht_in, ?_, ?_, ?_⟩
    · dsimp [embed]; have := torusToNat_lt t; omega
    · dsimp [embed]; have := torusToNat_lt t; omega
    · dsimp [embed]
      have hmod : (54 * v + torusToNat t) % 54 = torusToNat t := by
        have := torusToNat_lt t; omega
      rw [hmod]
      exact Bool.eq_false_iff.mpr fun h => ht_not ((inLocalPort_iff false s t).mp h)

private theorem torus_nonport_edge_has_internal :
    ∀ a b : TorusV, torusGraph.Adj a b → isTorusPortEdge a b = false →
      (torusToNat a ≠ 0 ∧ torusToNat a ≠ 3 ∧ torusToNat a ≠ 4 ∧
       torusToNat a ≠ 6 ∧ torusToNat a ≠ 7 ∧ torusToNat a ≠ 10) ∨
      (torusToNat b ≠ 0 ∧ torusToNat b ≠ 3 ∧ torusToNat b ≠ 4 ∧
       torusToNat b ≠ 6 ∧ torusToNat b ≠ 7 ∧ torusToNat b ≠ 10) := by
  decide

private theorem aux_k9_inter_port2 {N base p0 p1 p2 q0 q1 q2 r0 r1 r2 v0 v1 v2 i : ℕ}
    (hbase : 54 * N ≤ base) (hi : i < 54)
    (hp0 : p0 < 54 * N) (hp1 : p1 < 54 * N) (hp2 : p2 < 54 * N)
    (hq0 : q0 < 54 * N) (hq1 : q1 < 54 * N) (hq2 : q2 < 54 * N)
    (hr0 : r0 < 54 * N) (hr1 : r1 < 54 * N) (hr2 : r2 < 54 * N)
    (hp0d : p0 / 54 = v0) (hp1d : p1 / 54 = v0) (hp2d : p2 / 54 = v0)
    (hq0d : q0 / 54 = v1) (hq1d : q1 / 54 = v1) (hq2d : q2 / 54 = v1)
    (hr0d : r0 / 54 = v2) (hr1d : r1 / 54 = v2) (hr2d : r2 / 54 = v2)
    (hp1_ne : p1 ≠ p0) (hp2_ne : p2 ≠ p0)
    (hv01 : v0 ≠ v1) (hv02 : v0 ≠ v2) (hv12 : v1 ≠ v2)
    (x : Fin 9)
    (hxt : k9VertMap p0 p1 p2 q0 q1 q2 base x.1 = auxVertMap p0 r0 r1 r2 base i) :
    x ∈ k9Port 2 := by
  by_contra hnot
  have hcase_x : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 8 :=
    (by decide : ∀ y : Fin 9, y ∉ k9Port 2 →
      y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 8) x hnot
  have hrhs : auxVertMap p0 r0 r1 r2 base i = p0 ∨
      auxVertMap p0 r0 r1 r2 base i = base + 54 ∨
      auxVertMap p0 r0 r1 r2 base i = base + 55 ∨
      (auxVertMap p0 r0 r1 r2 base i < 54 * N ∧ auxVertMap p0 r0 r1 r2 base i / 54 = v2) ∨
      (base ≤ auxVertMap p0 r0 r1 r2 base i ∧ auxVertMap p0 r0 r1 r2 base i < base + 54) := by
    simp_rw [auxVertMap_def]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hr0, hr0d⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hr1, hr1d⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hr2, hr2d⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
  generalize auxVertMap p0 r0 r1 r2 base i = ev at hrhs hxt
  rcases hcase_x with rfl | rfl | rfl | rfl | rfl | rfl
  · have h1 : p1 = ev := hxt; rcases hrhs with h | h | h | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · have h1 : p2 = ev := hxt; rcases hrhs with h | h | h | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · have h1 : q0 = ev := hxt; rcases hrhs with h | h | h | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · have h1 : q1 = ev := hxt; rcases hrhs with h | h | h | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · have h1 : q2 = ev := hxt; rcases hrhs with h | h | h | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · have h1 : base + 56 = ev := hxt; rcases hrhs with h | h | h | ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- Helper: every edge of `T_aux` (for a `3`-clause `[l₀, l₁, l₂]` at index `j`) is an edge of
`buildHolyerGraph N clauses`, and every non-port triangle touching a non-port edge of `T_aux`
lies wholly inside `T_aux`. -/
theorem holyer_aux_state {N : ℕ} {clauses : List (List (ℕ × Bool × ℕ))}
    (hval : IsValidAnnotated N clauses)
    {P : Finset (Finset {u // u ∈ (buildHolyerGraph N clauses).vertices})}
    (hP : IsKdEdgePartition (buildHolyerGraph N clauses).induced 3 P)
    {j : ℕ} (hj : j < clauses.length) {l₀ l₁ l₂ : ℕ × Bool × ℕ}
    (hc : clauses.getD j [] = [l₀, l₁, l₂]) :
    let p := portVertsNat l₀.1 l₀.2.1 l₀.2.2
    let r := portVertsNat l₂.1 l₂.2.1 l₂.2.2
    let base := 54 * N + 57 * j
    let embed : TorusV → {u // u ∈ (buildHolyerGraph N clauses).vertices} := fun u =>
      ⟨auxVertMap p.1 r.1 r.2.1 r.2.2 base (torusToNat u), by
        simp only [buildHolyerGraph_def, List.mem_range]
        have hc_mem : clauses.getD j [] ∈ clauses := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem hj
        have h0 := portVertsNat_lt (s := l₀.2.2) (hval.2.1 _ hc_mem l₀ (by rw [hc]; simp)).1 l₀.2.1
        have h2 := portVertsNat_lt (s := l₂.2.2) (hval.2.1 _ hc_mem l₂ (by rw [hc]; simp)).1 l₂.2.1
        exact auxVertMap_lt hj h0.1 h2.1 h2.2.1 h2.2.2 (torusToNat_lt u)⟩
    (∀ r' c', isUPortCell r' c' = false → (triU r' c').image embed ∈ P) ∨
    (∀ r' c', isDPortCell r' c' = false → (triD r' c').image embed ∈ P) := by
  classical
  intro p r base embed
  have hc_mem : clauses.getD j [] ∈ clauses := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem hj
  have hl0 := hval.2.1 _ hc_mem l₀ (by rw [hc]; simp)
  have hl2 := hval.2.1 _ hc_mem l₂ (by rw [hc]; simp)
  have hv02 : l₀.1 ≠ l₂.1 := by
    have hnd := hval.2.2.1 _ hc_mem
    rw [hc] at hnd
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or, List.nodup_nil, and_true] at hnd
    exact hnd.1.2
  have hp_lt := portVertsNat_lt (s := l₀.2.2) hl0.1 l₀.2.1
  have hr_lt := portVertsNat_lt (s := l₂.2.2) hl2.1 l₂.2.1
  have hp_div := portVertsNat_div (v := l₀.1) (s := l₀.2.2) l₀.2.1
  have hr_div := portVertsNat_div (v := l₂.1) (s := l₂.2.2) l₂.2.1
  have hr_nd := localPortVerts_nodup l₂.2.1 l₂.2.2
  have hemb_inj : Function.Injective embed := fun a b h =>
    torusToNat_injective (auxVertMap_inj hp_lt.1 hr_lt.1 hr_lt.2.1 hr_lt.2.2
      (fun h' => hv02 (by omega)) (fun h' => hv02 (by omega)) (fun h' => hv02 (by omega))
      (by dsimp [r, portVertsNat_def]; omega) (by dsimp [r, portVertsNat_def]; omega)
      (by dsimp [r, portVertsNat_def]; omega) (torusToNat_lt a) (torusToNat_lt b)
      (congrArg Subtype.val h))
  -- Any vertex `z` of `T_aux` with `torusToNat u ∉ {0, 3, 4, 6, 7, 10}` is a strictly fresh
  -- internal vertex (`base + i` with `i < 54`) whose ONLY neighbors in the entire graph lie in
  -- `T_aux`!
  have haux_adj_of_torus : ∀ u w : TorusV, torusGraph.Adj u w →
      (buildHolyerGraph N clauses).induced.Adj (embed u) (embed w) := by
    intro u w huw
    have hne : torusToNat u ≠ torusToNat w := fun h => huw.ne (torusToNat_injective h)
    have hne_emb : (embed u).1 ≠ (embed w).1 := fun h => huw.ne (hemb_inj (Subtype.ext h))
    rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
    simp only [buildHolyerGraph_def, List.mem_append, List.mem_flatMap, List.mem_range]
    refine ⟨hne_emb, ?_⟩
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · left; right
      refine ⟨j, hj, ?_⟩
      rw [hc]
      simp only [clauseGadgetEdges_def, List.mem_append, List.mem_map]
      left
      refine ⟨(torusToNat u, torusToNat w), ?_, rfl⟩
      exact (mem_torusEdgePairs_iff _ _).mpr ⟨torusToNat_lt u, torusToNat_lt w, hlt, by
        simpa [natToTorus_torusToNat] using huw⟩
    · right; right
      refine ⟨j, hj, ?_⟩
      rw [hc]
      simp only [clauseGadgetEdges_def, List.mem_append, List.mem_map]
      left
      refine ⟨(torusToNat w, torusToNat u), ?_, rfl⟩
      exact (mem_torusEdgePairs_iff _ _).mpr ⟨torusToNat_lt w, torusToNat_lt u, hgt, by
        simpa [natToTorus_torusToNat] using huw.symm⟩
  -- Conversely, two vertices of `T_aux` are adjacent in `buildHolyerGraph` iff adjacent in
  -- `torusGraph`!
  have haux_adj_iff : ∀ u w : TorusV,
      (buildHolyerGraph N clauses).induced.Adj (embed u) (embed w) → torusGraph.Adj u w := by
    intro u w hadj
    have hne_uw : u ≠ w := fun h => hadj.ne (by rw [h])
    rcases holyer_adj_cases hadj with ⟨v', hv', i, k, hik, _, hor⟩ | ⟨j', hj', he⟩
    · -- Both endpoints are `< 54 * N`, so both must be in `{0, 3, 4, 10}` (`p.1` or `r`).
      -- Since `l₀.1 ≠ l₂.1`, both must be in `r = {3, 4, 10} = D(0, 3)`, which is a clique of
      -- `T_aux`!
      obtain ⟨hi_lt, hk_lt, _, _⟩ := (mem_torusEdgePairs_iff i k).mp hik
      have hlt_u : (embed u).1 < 54 * N := by rcases hor with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      have hlt_w : (embed w).1 < 54 * N := by rcases hor with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
      have hdiv_eq : (embed u).1 / 54 = (embed w).1 / 54 := by
        rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      have hin03410 : ∀ t : TorusV, (embed t).1 < 54 * N →
          torusToNat t = 0 ∨ torusToNat t = 3 ∨ torusToNat t = 4 ∨ torusToNat t = 10 := by
        intro t ht
        dsimp [embed, auxVertMap_def, base] at ht
        split_ifs at ht with h0 h6 h7 h3 h4 h10
        · simp only [beq_iff_eq] at h0; exact Or.inl h0
        · omega
        · omega
        · simp only [beq_iff_eq] at h3; exact Or.inr (Or.inl h3)
        · simp only [beq_iff_eq] at h4; exact Or.inr (Or.inr (Or.inl h4))
        · simp only [beq_iff_eq] at h10; exact Or.inr (Or.inr (Or.inr h10))
        · omega
      have hu4 := hin03410 u hlt_u
      have hw4 := hin03410 w hlt_w
      have hnot0 : torusToNat u ≠ 0 ∧ torusToNat w ≠ 0 := by
        constructor <;> intro h0
        · rcases hw4 with h0' | h3 | h4 | h10
          · exact hne_uw (torusToNat_injective (by omega))
          · dsimp [embed, auxVertMap_def, p, r] at hdiv_eq
            simp [h0, h3] at hdiv_eq; exact hv02 (by omega)
          · dsimp [embed, auxVertMap_def, p, r] at hdiv_eq
            simp [h0, h4] at hdiv_eq; exact hv02 (by omega)
          · dsimp [embed, auxVertMap_def, p, r] at hdiv_eq
            simp [h0, h10] at hdiv_eq; exact hv02 (by omega)
        · rcases hu4 with h0' | h3 | h4 | h10
          · exact hne_uw (torusToNat_injective (by omega))
          · dsimp [embed, auxVertMap_def, p, r] at hdiv_eq
            simp [h0, h3] at hdiv_eq; exact hv02 (by omega)
          · dsimp [embed, auxVertMap_def, p, r] at hdiv_eq
            simp [h0, h4] at hdiv_eq; exact hv02 (by omega)
          · dsimp [embed, auxVertMap_def, p, r] at hdiv_eq
            simp [h0, h10] at hdiv_eq; exact hv02 (by omega)
      have huD : u ∈ torusPortTri false 0 := by
        rw [← inLocalPort_iff]; rcases hu4 with h | h | h | h
        · exact absurd h hnot0.1
        · simp [inLocalPort_def, localPortVerts_def, h]
        · simp [inLocalPort_def, localPortVerts_def, h]
        · simp [inLocalPort_def, localPortVerts_def, h]
      have hwD : w ∈ torusPortTri false 0 := by
        rw [← inLocalPort_iff]; rcases hw4 with h | h | h | h
        · exact absurd h hnot0.2
        · simp [inLocalPort_def, localPortVerts_def, h]
        · simp [inLocalPort_def, localPortVerts_def, h]
        · simp [inLocalPort_def, localPortVerts_def, h]
      exact (triD_isNClique _ _).1 huD hwD hne_uw
    · -- Clause edge from clause `j'`. Show `j' = j` (because any port of `T_{v₀}`/`T_{v₂}` is
      -- globally unique to clause `j`, and fresh block `[base, base+57)` is unique to clause `j`!).
      have hjj : j' = j := by
        by_contra hne_j
        have hce : ∀ t : TorusV,
            (54 * N + 57 * j' ≤ (embed t).1 ∧ (embed t).1 < 54 * N + 57 * (j' + 1)) ∨
            (∃ l ∈ clauses.getD j' [], ∃ hs : l.2.2 < 3,
              (embed t).1 / 54 = l.1 ∧ inLocalPort l.2.1 l.2.2 ((embed t).1 % 54) = true) →
            False := by
          intro t h
          rcases h with hfresh | ⟨l', hl', hs', hdiv, hlp⟩
          · have ht_lt := torusToNat_lt t
            dsimp [embed, auxVertMap_def, p, r, base] at hfresh
            split_ifs at hfresh <;> omega
          · have hlt_t : (embed t).1 < 54 * N := by
              have hc' : clauses.getD j' [] ∈ clauses := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
                exact List.getElem_mem hj'
              have := (hval.2.1 _ hc' l' hl').1
              omega
            dsimp [embed, auxVertMap_def] at hlt_t hdiv hlp
            split_ifs at hlt_t hdiv hlp
            · -- `embed t = p.1` (port of `l₀`)
              have hsame_v : l'.1 = l₀.1 := by dsimp [p] at hdiv; omega
              have hmod : p.1 % 54 = (localPortVerts l₀.2.1 l₀.2.2).1 := by
                have := localPortVerts_lt l₀.2.1 l₀.2.2
                dsimp [p, portVertsNat_def]; omega
              rw [hmod] at hlp
              have hsame_s : l'.2.2 = l₀.2.2 := by
                have hloc_in := (inLocalPort_iff l'.2.1 ⟨l'.2.2, hs'⟩
                  (natToTorus (localPortVerts l₀.2.1 l₀.2.2).1
                    (localPortVerts_lt l₀.2.1 l₀.2.2).1)).mp (by
                      rwa [torusToNat_natToTorus])
                have h0_in : natToTorus (localPortVerts l₀.2.1 l₀.2.2).1
                    (localPortVerts_lt l₀.2.1 l₀.2.2).1 ∈
                    torusPortTri l₀.2.1 ⟨l₀.2.2, hl0.2⟩ := by
                  rw [← inLocalPort_iff, torusToNat_natToTorus]
                  simp [inLocalPort_def]
                by_contra hne_s
                have hne_p : (l'.2.1, (⟨l'.2.2, hs'⟩ : Fin 3)) ≠ (l₀.2.1, ⟨l₀.2.2, hl0.2⟩) := by
                  intro he; exact hne_s (congrArg (fun x : Bool × Fin 3 => x.2.1) he)
                exact (torus_ports_dist_ge_two _ _ _ _ hne_p _ hloc_in _ h0_in).1 rfl
              exact hval.2.2.2 j' hj' j hj hne_j l' hl' l₀ (by rw [hc]; simp)
                (Prod.ext hsame_v hsame_s)
            · omega
            · omega
            · -- `embed t = r.1`, `r.2.1`, or `r.2.2` (port of `l₂`)
              have hsame_v : l'.1 = l₂.1 := by dsimp [r] at hdiv; omega
              have hmod : r.1 % 54 = (localPortVerts l₂.2.1 l₂.2.2).1 := by
                have := localPortVerts_lt l₂.2.1 l₂.2.2
                dsimp [r, portVertsNat_def]; omega
              rw [hmod] at hlp
              have hsame_s : l'.2.2 = l₂.2.2 := by
                have hloc_in := (inLocalPort_iff l'.2.1 ⟨l'.2.2, hs'⟩
                  (natToTorus (localPortVerts l₂.2.1 l₂.2.2).1
                    (localPortVerts_lt l₂.2.1 l₂.2.2).1)).mp (by rwa [torusToNat_natToTorus])
                have h2_in : natToTorus (localPortVerts l₂.2.1 l₂.2.2).1
                    (localPortVerts_lt l₂.2.1 l₂.2.2).1 ∈
                    torusPortTri l₂.2.1 ⟨l₂.2.2, hl2.2⟩ := by
                  rw [← inLocalPort_iff, torusToNat_natToTorus]; simp [inLocalPort_def]
                by_contra hne_s
                have hne_p : (l'.2.1, (⟨l'.2.2, hs'⟩ : Fin 3)) ≠ (l₂.2.1, ⟨l₂.2.2, hl2.2⟩) := by
                  intro he; exact hne_s (congrArg (fun x : Bool × Fin 3 => x.2.1) he)
                exact (torus_ports_dist_ge_two _ _ _ _ hne_p _ hloc_in _ h2_in).1 rfl
              exact hval.2.2.2 j' hj' j hj hne_j l' hl' l₂ (by rw [hc]; simp)
                (Prod.ext hsame_v hsame_s)
            · have hsame_v : l'.1 = l₂.1 := by dsimp [r] at hdiv; omega
              have hmod : r.2.1 % 54 = (localPortVerts l₂.2.1 l₂.2.2).2.1 := by
                have := localPortVerts_lt l₂.2.1 l₂.2.2
                dsimp [r, portVertsNat_def]; omega
              rw [hmod] at hlp
              have hsame_s : l'.2.2 = l₂.2.2 := by
                have hloc_in := (inLocalPort_iff l'.2.1 ⟨l'.2.2, hs'⟩
                  (natToTorus (localPortVerts l₂.2.1 l₂.2.2).2.1
                    (localPortVerts_lt l₂.2.1 l₂.2.2).2.1)).mp (by rwa [torusToNat_natToTorus])
                have h2_in : natToTorus (localPortVerts l₂.2.1 l₂.2.2).2.1
                    (localPortVerts_lt l₂.2.1 l₂.2.2).2.1 ∈
                    torusPortTri l₂.2.1 ⟨l₂.2.2, hl2.2⟩ := by
                  rw [← inLocalPort_iff, torusToNat_natToTorus]; simp [inLocalPort_def]
                by_contra hne_s
                have hne_p : (l'.2.1, (⟨l'.2.2, hs'⟩ : Fin 3)) ≠ (l₂.2.1, ⟨l₂.2.2, hl2.2⟩) := by
                  intro he; exact hne_s (congrArg (fun x : Bool × Fin 3 => x.2.1) he)
                exact (torus_ports_dist_ge_two _ _ _ _ hne_p _ hloc_in _ h2_in).1 rfl
              exact hval.2.2.2 j' hj' j hj hne_j l' hl' l₂ (by rw [hc]; simp)
                (Prod.ext hsame_v hsame_s)
            · have hsame_v : l'.1 = l₂.1 := by dsimp [r] at hdiv; omega
              have hmod : r.2.2 % 54 = (localPortVerts l₂.2.1 l₂.2.2).2.2 := by
                have := localPortVerts_lt l₂.2.1 l₂.2.2
                dsimp [r, portVertsNat_def]; omega
              rw [hmod] at hlp
              have hsame_s : l'.2.2 = l₂.2.2 := by
                have hloc_in := (inLocalPort_iff l'.2.1 ⟨l'.2.2, hs'⟩
                  (natToTorus (localPortVerts l₂.2.1 l₂.2.2).2.2
                    (localPortVerts_lt l₂.2.1 l₂.2.2).2.2)).mp (by rwa [torusToNat_natToTorus])
                have h2_in : natToTorus (localPortVerts l₂.2.1 l₂.2.2).2.2
                    (localPortVerts_lt l₂.2.1 l₂.2.2).2.2 ∈
                    torusPortTri l₂.2.1 ⟨l₂.2.2, hl2.2⟩ := by
                  rw [← inLocalPort_iff, torusToNat_natToTorus]; simp [inLocalPort_def]
                by_contra hne_s
                have hne_p : (l'.2.1, (⟨l'.2.2, hs'⟩ : Fin 3)) ≠ (l₂.2.1, ⟨l₂.2.2, hl2.2⟩) := by
                  intro he; exact hne_s (congrArg (fun x : Bool × Fin 3 => x.2.1) he)
                exact (torus_ports_dist_ge_two _ _ _ _ hne_p _ hloc_in _ h2_in).1 rfl
              exact hval.2.2.2 j' hj' j hj hne_j l' hl' l₂ (by rw [hc]; simp)
                (Prod.ext hsame_v hsame_s)
            · omega
        rcases he with h | h
        · exact hce u (clauseEdge_endpoints_in_clause hval hj' h _ (by simp))
        · exact hce u (clauseEdge_endpoints_in_clause hval hj' h _ (by simp))
      subst hjj
      rw [hc] at he
      simp only [clauseGadgetEdges_def, List.mem_append, List.mem_map, Prod.mk.injEq] at he
      -- Note: K_9 non-port edges cannot have BOTH endpoints in T_aux (K_9 ∩ T_aux = {0, 6, 7} = t₂,
      -- and K_9 non-port edges omit t₂!). So the edge must be an auxE edge of T_aux!
      have hnot_k9 : ∀ a b : Fin 9, (k9MinusPorts true true true).Adj a b →
          k9VertMap p.1 p.2.1 p.2.2 (portVertsNat l₁.1 l₁.2.1 l₁.2.2).1
            (portVertsNat l₁.1 l₁.2.1 l₁.2.2).2.1 (portVertsNat l₁.1 l₁.2.1 l₁.2.2).2.2 base a.1 =
            (embed u).1 →
          k9VertMap p.1 p.2.1 p.2.2 (portVertsNat l₁.1 l₁.2.1 l₁.2.2).1
            (portVertsNat l₁.1 l₁.2.1 l₁.2.2).2.1 (portVertsNat l₁.1 l₁.2.1 l₁.2.2).2.2 base b.1 =
            (embed w).1 → False := by
        intro a b hab ha hb
        have hl1 := hval.2.1 _ hc_mem l₁ (by rw [hc]; simp)
        have hq_lt := portVertsNat_lt (s := l₁.2.2) hl1.1 l₁.2.1
        have hq_div := portVertsNat_div (v := l₁.1) (s := l₁.2.2) l₁.2.1
        have hv01 : l₀.1 ≠ l₁.1 := by
          have hnd := hval.2.2.1 _ hc_mem; rw [hc] at hnd
          simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
            or_false, not_or, List.nodup_nil, and_true] at hnd
          exact hnd.1.1
        have hv12 : l₁.1 ≠ l₂.1 := by
          have hnd := hval.2.2.1 _ hc_mem; rw [hc] at hnd
          simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
            or_false, not_or, List.nodup_nil, and_true] at hnd
          exact hnd.2.1
        have hp_nd := localPortVerts_nodup l₀.2.1 l₀.2.2
        have hin067 : ∀ x : Fin 9, ∀ t : TorusV,
            k9VertMap p.1 p.2.1 p.2.2 (portVertsNat l₁.1 l₁.2.1 l₁.2.2).1
              (portVertsNat l₁.1 l₁.2.1 l₁.2.2).2.1 (portVertsNat l₁.1 l₁.2.1 l₁.2.2).2.2 base x.1 =
              (embed t).1 → x ∈ k9Port 2 := fun x t hxt =>
          aux_k9_inter_port2 (by dsimp [base]; omega) (torusToNat_lt t)
            hp_lt.1 hp_lt.2.1 hp_lt.2.2 hq_lt.1 hq_lt.2.1 hq_lt.2.2 hr_lt.1 hr_lt.2.1 hr_lt.2.2
            hp_div.1 hp_div.2.1 hp_div.2.2 hq_div.1 hq_div.2.1 hq_div.2.2
            hr_div.1 hr_div.2.1 hr_div.2.2
            (by dsimp [p, portVertsNat_def]; omega) (by dsimp [p, portVertsNat_def]; omega)
            hv01 hv02 hv12 x hxt
        exact hab.2.2.2 ⟨rfl, hin067 a u ha, hin067 b w hb⟩
      rcases he with (⟨⟨i, k⟩, hik, h1, h2⟩ | ⟨⟨i, k⟩, hik, h1, h2⟩) |
                     (⟨⟨i, k⟩, hik, h1, h2⟩ | ⟨⟨i, k⟩, hik, h1, h2⟩)
      · have hlt := (mem_torusEdgePairs_iff i k).mp hik
        have hu' : natToTorus i hlt.1 = u := hemb_inj (Subtype.ext (by
          dsimp [embed]; rw [torusToNat_natToTorus]; exact h1))
        have hw' : natToTorus k hlt.2.1 = w := hemb_inj (Subtype.ext (by
          dsimp [embed]; rw [torusToNat_natToTorus]; exact h2))
        exact hu' ▸ hw' ▸ hlt.2.2.2
      · have hlt := (mem_k9NonPortEdgePairs_iff i k).mp hik
        exact absurd (hnot_k9 ⟨i, hlt.1⟩ ⟨k, hlt.2.1⟩ hlt.2.2.2 h1 h2) id
      · have hlt := (mem_torusEdgePairs_iff i k).mp hik
        have hw' : natToTorus i hlt.1 = w := hemb_inj (Subtype.ext (by
          dsimp [embed]; rw [torusToNat_natToTorus]; exact h1))
        have hu' : natToTorus k hlt.2.1 = u := hemb_inj (Subtype.ext (by
          dsimp [embed]; rw [torusToNat_natToTorus]; exact h2))
        exact hu' ▸ hw' ▸ hlt.2.2.2.symm
      · have hlt := (mem_k9NonPortEdgePairs_iff i k).mp hik
        exact absurd (hnot_k9 ⟨k, hlt.2.1⟩ ⟨i, hlt.1⟩ hlt.2.2.2.symm h2 h1) id
  -- Now restrict P to triangles wholly inside T_aux and apply torus_two_state!
  let Pa : Finset (Finset TorusV) :=
    (Finset.univ : Finset (Finset TorusV)).filter fun Q => Q.image embed ∈ P
  have hcl : ∀ Q ∈ Pa, torusGraph.IsNClique 3 Q := by
    intro Q hQ
    rw [Finset.mem_filter] at hQ
    have hclG := hP.isNClique _ hQ.2
    refine ⟨fun a ha b hb hab => haux_adj_iff a b
      (hclG.1 (Finset.mem_image_of_mem _ ha) (Finset.mem_image_of_mem _ hb)
        (fun h => hab (hemb_inj h))), ?_⟩
    have h3 := hclG.2
    rw [Finset.card_image_of_injective _ hemb_inj] at h3
    exact h3
  have hdisj : ∀ Q₁ ∈ Pa, ∀ Q₂ ∈ Pa, Q₁ ≠ Q₂ → (Q₁ ∩ Q₂).card ≤ 1 := by
    intro Q₁ hQ₁ Q₂ hQ₂ hne
    rw [Finset.mem_filter] at hQ₁ hQ₂
    have hne' : Q₁.image embed ≠ Q₂.image embed := fun h => hne (by
      ext x; constructor <;> intro hx
      · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (h ▸ Finset.mem_image_of_mem embed hx)
        exact hemb_inj hyx ▸ hy
      · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (h.symm ▸ Finset.mem_image_of_mem embed hx)
        exact hemb_inj hyx ▸ hy)
    have hle := hP.edge_disjoint _ hQ₁.2 _ hQ₂.2 hne'
    rw [← Finset.image_inter _ _ hemb_inj, Finset.card_image_of_injective _ hemb_inj] at hle
    exact hle
  have hcov : ∀ u w : TorusV, torusGraph.Adj u w → isTorusPortEdge u w = false →
      ∃ Q ∈ Pa, u ∈ Q ∧ w ∈ Q := by
    intro u w huw hnp
    have hex_int := torus_nonport_edge_has_internal u w huw hnp
    have hint_nbrs : ∀ t : TorusV,
        (torusToNat t ≠ 0 ∧ torusToNat t ≠ 3 ∧ torusToNat t ≠ 4 ∧
         torusToNat t ≠ 6 ∧ torusToNat t ≠ 7 ∧ torusToNat t ≠ 10) →
        ∀ z : {x // x ∈ (buildHolyerGraph N clauses).vertices},
          (buildHolyerGraph N clauses).induced.Adj (embed t) z →
          ∃ s : TorusV, z = embed s := by
      intro t ht z htz
      have hteq : (embed t).1 = base + torusToNat t := by
        dsimp [embed, auxVertMap_def]
        split_ifs <;> simp_all
      have ht_lt := torusToNat_lt t
      rcases holyer_adj_cases htz with ⟨v', hv', i, k, hik, _, hor⟩ | ⟨j', hj', he⟩
      · exfalso
        obtain ⟨hi_lt, hk_lt, _, _⟩ := (mem_torusEdgePairs_iff i k).mp hik
        rcases hor with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      · have hjj : j' = j := by
          have hce := he.elim
            (fun h => clauseEdge_endpoints_in_clause hval hj' h (embed t).1 (by simp))
            (fun h => clauseEdge_endpoints_in_clause hval hj' h (embed t).1 (by simp))
          rcases hce with hfr | ⟨l', hl', _, hdiv, _⟩
          · omega
          · exfalso
            have hc' : clauses.getD j' [] ∈ clauses := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
              exact List.getElem_mem hj'
            have := (hval.2.1 _ hc' l' hl').1
            omega
        subst hjj
        rw [hc] at he
        simp only [clauseGadgetEdges_def, List.mem_append, List.mem_map, Prod.mk.injEq] at he
        rcases he with (⟨⟨i, k⟩, hik, h1, h2⟩ | ⟨⟨i, k⟩, hik, h1, h2⟩) |
                       (⟨⟨i, k⟩, hik, h1, h2⟩ | ⟨⟨i, k⟩, hik, h1, h2⟩)
        · have hlt := (mem_torusEdgePairs_iff i k).mp hik
          exact ⟨natToTorus k hlt.2.1, Subtype.ext (by
            dsimp [embed]; rw [torusToNat_natToTorus]; exact h2.symm)⟩
        · exfalso
          have hlt := (mem_k9NonPortEdgePairs_iff i k).mp hik
          have hl1 := hval.2.1 _ hc_mem l₁ (by rw [hc]; simp)
          have hq_lt := portVertsNat_lt (s := l₁.2.2) hl1.1 l₁.2.1
          match i, hlt.1 with
          | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ =>
            simp only [k9VertMap_def] at h1; omega
        · have hlt := (mem_torusEdgePairs_iff i k).mp hik
          exact ⟨natToTorus i hlt.1, Subtype.ext (by
            dsimp [embed]; rw [torusToNat_natToTorus]; exact h1.symm)⟩
        · exfalso
          have hlt := (mem_k9NonPortEdgePairs_iff i k).mp hik
          have hl1 := hval.2.1 _ hc_mem l₁ (by rw [hc]; simp)
          have hq_lt := portVertsNat_lt (s := l₁.2.2) hl1.1 l₁.2.1
          match k, hlt.2.1 with
          | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ =>
            simp only [k9VertMap_def] at h2; omega
    obtain ⟨Q', hQ'P, hu', hw'⟩ := hP.covers_edges _ _ (haux_adj_of_torus u w huw)
    have hQ'sub : ∀ z ∈ Q', ∃ s : TorusV, z = embed s := by
      intro z hz
      by_cases hzu : z = embed u
      · exact ⟨u, hzu⟩
      · by_cases hzw : z = embed w
        · exact ⟨w, hzw⟩
        · rcases hex_int with hu_int | hw_int
          · exact hint_nbrs u hu_int z ((hP.isNClique Q' hQ'P).1 hu' hz (Ne.symm hzu))
          · exact hint_nbrs w hw_int z ((hP.isNClique Q' hQ'P).1 hw' hz (Ne.symm hzw))
    let Q : Finset TorusV := (Finset.univ : Finset TorusV).filter fun t => embed t ∈ Q'
    have hQeq : Q.image embed = Q' := by
      ext z
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Q]
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ht
      · intro hz
        obtain ⟨s, rfl⟩ := hQ'sub z hz
        exact ⟨s, hz, rfl⟩
    exact ⟨Q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQeq.symm ▸ hQ'P⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'⟩⟩
  rcases torus_two_state hcl hdisj hcov with hU | hD
  · left
    intro r' c' hnp
    exact (Finset.mem_filter.mp (hU r' c' hnp)).2
  · right
    intro r' c' hnp
    exact (Finset.mem_filter.mp (hD r' c' hnp)).2


end Papers.arxiv_2404_10023
