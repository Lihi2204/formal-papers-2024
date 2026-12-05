module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: EERO RÄTY, ISTVÁN TOMON, "Large cuts in
   hypergraphs via energy", arXiv:2410.01682, https://arxiv.org/abs/2410.01682, DOI:
   https://doi.org/10.1017/s0305004125000362. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01682.CutsAndUnderlying

/-!
# Binary Cut Excess, Involution Pairing, and Greedy Matching Bounds

This module proves the binary-cut excess estimates underlying Section 2.1 (*Basics of cuts*) of
Eero Räty and István Tomon, *Large Cuts in Hypergraphs via Energy* (`arXiv:2410.01682`):

1. Extension of a vertex-subset `2`-coloring (`extCol2`) and the `2`-cut excess above random
   binary coloring (`twoCutExcess`), together with its coincidence `twoCutExcess_eq_surplus`
   with `G.surplus 2 2` when `G` is `2`-uniform.
2. Modular-reversal involution averaging (`twoCutExcess_ge_edges_div_verts`) and its sharp
   specialization `surplus_two_ge_card_edges_div_two_mul_card_verts` (`#G.edges ≤ 2 * #G.verts *
   G.surplus 2 2`).
3. Maximal matching / greedy independent-set coloring bound
   (`twoCutExcess_ge_nonIsolatedVerts`) for hypergraphs with edge sizes in `[2, r]`.

## Main declarations

- `Papers.arxiv_2410_01682.extCol2`, `Papers.arxiv_2410_01682.twoCutExcess`,
  `Papers.arxiv_2410_01682.twoCutExcess_def`, `Papers.arxiv_2410_01682.twoCutExcess_eq_surplus`
- `Papers.arxiv_2410_01682.twoCutExcess_ge_edges_div_verts`,
  `Papers.arxiv_2410_01682.surplus_two_ge_card_edges_div_two_mul_card_verts`,
  `Papers.arxiv_2410_01682.twoCutExcess_ge_nonIsolatedVerts`

## Source correspondence

- `main.tex`, Section 2.1 (lines 238–247):
  internal `2`-cut excess steps used in `CFKSBasicBounds.lean` for `\label{lemma:m/n}` and
  `\label{lemma:surplus>n}`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2410_01682

section TwoCutExcess

/-- Extension of a `2`-coloring on `G.verts` to all of `V` by defaulting to `0` off `G.verts`. -/
@[expose] def extCol2 {V E : Type*} [DecidableEq V] (G : MultiHypergraph V E)
    (ω : G.verts → Fin 2) (v : V) : Fin 2 :=
  if hv : v ∈ G.verts then ω ⟨v, hv⟩ else 0

@[simp]
lemma extCol2_of_mem {V E : Type*} [DecidableEq V] {G : MultiHypergraph V E}
    (ω : G.verts → Fin 2) {v : V} (hv : v ∈ G.verts) :
    extCol2 G ω v = ω ⟨v, hv⟩ := by simp [extCol2, hv]

/-- The `2`-cut excess of `G` over a uniformly random binary coloring of `G.verts`. -/
@[expose] noncomputable def twoCutExcess {V E : Type*} [DecidableEq V]
    (G : MultiHypergraph V E) : ℝ :=
  (G.maxKCut 2 : ℝ) -
    (∑ ω : G.verts → Fin 2, (G.kCutCard 2 (extCol2 G ω) : ℝ)) / (2 : ℝ) ^ #G.verts

lemma twoCutExcess_def {V E : Type*} [DecidableEq V] (G : MultiHypergraph V E) :
    twoCutExcess G = (G.maxKCut 2 : ℝ) -
      (∑ ω : G.verts → Fin 2, (G.kCutCard 2 (extCol2 G ω) : ℝ)) / (2 : ℝ) ^ #G.verts := rfl

lemma twoCutExcess_eq_surplus {V E : Type*} [DecidableEq V] {G : MultiHypergraph V E}
    (hG : G.IsUniform 2) : twoCutExcess G = G.surplus 2 2 := by
  have hcongr : ∑ ω : G.verts → Fin 2, (G.kCutCard 2 (extCol2 G ω) : ℝ) =
      ∑ ω : G.verts → Fin 2,
        (G.kCutCard 2 (fun v ↦ if hv : v ∈ G.verts then ω ⟨v, hv⟩ else ⟨0, by decide⟩) : ℝ) :=
    Finset.sum_congr rfl fun ω _ ↦ congrArg Nat.cast
      (G.kCutCard_congr_on_verts fun v hv ↦ by simp [extCol2, hv])
  have havg := MultiHypergraph.avg_kCutCard_eq (H := G) hG (k := 2) (by decide)
  simp only [Nat.cast_ofNat] at havg
  rw [twoCutExcess_def, hcongr, havg, G.surplus_def 2 2]
  simp only [Nat.stirlingSecond_self, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat]

private lemma card_fun_eq_on_subset {α β : Type*} [DecidableEq α] [Fintype α] [DecidableEq β]
    [Fintype β] (S : Finset α) (g : α → β) :
    #{f : α → β | ∀ x ∈ S, f x = g x} = (Fintype.card β) ^ (Fintype.card α - #S) := by
  have heq : (Finset.univ.filter fun f : α → β ↦ ∀ x ∈ S, f x = g x) =
      Fintype.piFinset fun x ↦ if x ∈ S then {g x} else Finset.univ := by
    ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    exact forall_congr' fun x ↦ by by_cases hx : x ∈ S <;> simp [hx]
  rw [heq, Fintype.card_piFinset]
  simp only [apply_ite Finset.card, Finset.card_singleton, Finset.card_univ, Finset.prod_ite,
    Finset.prod_const_one, one_mul, Finset.prod_const, Finset.filter_not,
    show (Finset.univ.filter fun x : α ↦ x ∈ S) = S by ext x; simp,
    Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]

private lemma not_mem_kCutEdges_two_iff {V E : Type*} {G : MultiHypergraph V E} {c : V → Fin 2}
    {e : E} (he : e ∈ G.edges) :
    e ∉ G.kCutEdges 2 c ↔ (∀ v ∈ G.inc e, c v = 0) ∨ (∀ v ∈ G.inc e, c v = 1) := by
  have hfin2 : ∀ z : Fin 2, z ≠ 0 ↔ z = 1 := by decide
  rw [MultiHypergraph.mem_kCutEdges_iff, Fin.forall_fin_two]; simp only [he, true_and]
  refine ⟨fun h ↦ (not_and_or.mp h).elim
    (fun hn0 ↦ by push Not at hn0; exact Or.inr fun v hv ↦ (hfin2 _).mp (hn0 v hv))
    (fun hn1 ↦ by
      push Not at hn1; exact Or.inl fun v hv ↦ by_contra fun h ↦ hn1 v hv ((hfin2 _).mp h)),
    fun h ⟨⟨v0, hv0, hc0⟩, ⟨v1, hv1, hc1⟩⟩ ↦ h.elim
      (fun hm0 ↦ (by decide : (1 : Fin 2) ≠ 0) (hc1.symm.trans (hm0 v1 hv1)))
      (fun hm1 ↦ (by decide : (0 : Fin 2) ≠ 1) (hc0.symm.trans (hm1 v0 hv0)))⟩

/-- For any edge `e ∈ G.edges` with `2 ≤ #(G.inc e)`, all `2 ^ #G.verts` binary colorings cut `e`
except the `2 * 2 ^ (#G.verts - #(G.inc e))` colorings monochromatic on `G.inc e`. -/
private lemma card_extCol2_cut_add_mono {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : MultiHypergraph V E} {e : E} (he : e ∈ G.edges) (he2 : 2 ≤ #(G.inc e)) :
    #{ω : G.verts → Fin 2 | e ∈ G.kCutEdges 2 (extCol2 G ω)} +
      2 * 2 ^ (#G.verts - #(G.inc e)) = 2 ^ #G.verts := by
  let S : Finset G.verts := Finset.univ.filter fun u ↦ u.1 ∈ G.inc e
  have hScard : #S = #(G.inc e) := card_verts_subtype_filter G (G.inc_subset_verts he)
  obtain ⟨u₀, hu₀⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  let mono (b : Fin 2) : Finset (G.verts → Fin 2) := Finset.univ.filter fun ω ↦ ∀ u ∈ S, ω u = b
  have hmono_iff : ∀ (ω : G.verts → Fin 2) (b : Fin 2),
      (∀ v ∈ G.inc e, extCol2 G ω v = b) ↔ ω ∈ mono b := fun ω b ↦ by
    simp only [mono, S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h u hu ↦ by simpa [extCol2, u.2] using h u.1 hu,
      fun h v hv ↦ by have hvV := G.inc_subset_verts he hv; simp [extCol2, hvV, h ⟨v, hvV⟩ hv]⟩
  have hdisj : Disjoint (mono 0) (mono 1) := Finset.disjoint_left.mpr fun ω h0 h1 ↦
    (by decide : (0 : Fin 2) ≠ 1)
      (((Finset.mem_filter.mp h0).2 u₀ hu₀).symm.trans ((Finset.mem_filter.mp h1).2 u₀ hu₀))
  have hcard_c : ∀ b : Fin 2, #(mono b) = 2 ^ (#G.verts - #(G.inc e)) := fun b ↦ by
    simpa [mono, Fintype.card_fin, Fintype.card_coe, hScard] using
      card_fun_eq_on_subset S (fun _ : G.verts ↦ b)
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (G.verts → Fin 2))) (fun ω ↦ e ∈ G.kCutEdges 2 (extCol2 G ω))
  have hnot_eq : (Finset.univ.filter fun ω ↦ e ∉ G.kCutEdges 2 (extCol2 G ω)) =
      mono 0 ∪ mono 1 := by
    ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      not_mem_kCutEdges_two_iff he, hmono_iff]
  rw [hnot_eq, Finset.card_union_of_disjoint hdisj, hcard_c 0, hcard_c 1, Finset.card_univ,
    Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at htot
  omega

/-- Involutive vertex-pairing gain for `2`-cuts on a multi-hypergraph `G` whose edges satisfy
`2 ≤ #(G.inc e) ≤ r`. -/
private lemma involution_pair_gain {V E : Type*} [DecidableEq V]
    {G : MultiHypergraph V E} {r : ℕ} (hG : ∀ e ∈ G.edges, 2 ≤ #(G.inc e) ∧ #(G.inc e) ≤ r)
    (π : G.verts → G.verts) (hπ : ∀ u, π (π u) = u) :
    ((2 : ℝ) / (2 : ℝ) ^ r) * (#(G.edges.filter fun e ↦
        ∃ u : G.verts, u.1 ∈ G.inc e ∧ (π u).1 ∈ G.inc e ∧ π u ≠ u) : ℝ) ≤
      twoCutExcess G := by
  let _ : DecidableEq E := Classical.decEq E
  let idx : G.verts ≃ Fin #G.verts := G.verts.equivFin
  let pairCol : (G.verts → Fin 2) → V → Fin 2 := fun ω v ↦
    if hv : v ∈ G.verts then
      if (idx (π ⟨v, hv⟩)).1 < (idx ⟨v, hv⟩).1 then ω (π ⟨v, hv⟩) + 1 else ω ⟨v, hv⟩
    else 0
  let hasPair : E → Prop := fun e ↦ ∃ u : G.verts, u.1 ∈ G.inc e ∧ (π u).1 ∈ G.inc e ∧ π u ≠ u
  have hedge : ∀ e ∈ G.edges, #{ω : G.verts → Fin 2 | e ∈ G.kCutEdges 2 (pairCol ω)} =
      #{ω : G.verts → Fin 2 | e ∈ G.kCutEdges 2 (extCol2 G ω)} +
        if hasPair e then 2 * 2 ^ (#G.verts - #(G.inc e)) else 0 := fun e he ↦ by
    by_cases hp : hasPair e
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h, card_extCol2_cut_add_mono he (hG e he).1]
      have hall : (Finset.univ.filter fun ω : G.verts → Fin 2 ↦ e ∈ G.kCutEdges 2 (pairCol ω)) =
          Finset.univ := by
        ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        obtain ⟨u, hu, hπu, hne⟩ := hp
        have hidx_ne : (idx u).1 ≠ (idx (π u)).1 := fun hEq ↦ hne (idx.injective (Fin.ext hEq)).symm
        have hcol_ne : pairCol ω u.1 ≠ pairCol ω (π u).1 := by
          rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
          · have hnot : ¬ (idx (π u)).1 < (idx u).1 := by omega
            simp only [pairCol, u.2, (π u).2, ↓reduceDIte, Subtype.eta, hnot, hlt, hπ u, ↓reduceIte]
            exact (by decide : ∀ x : Fin 2, x ≠ x + 1) _
          · have hnot : ¬ (idx (π (π u))).1 < (idx (π u)).1 := by rw [hπ u]; omega
            simp only [pairCol, u.2, (π u).2, ↓reduceDIte, Subtype.eta, hgt, hnot, ↓reduceIte]
            exact (by decide : ∀ x : Fin 2, x + 1 ≠ x) _
        by_contra hnc
        rcases (not_mem_kCutEdges_two_iff he).mp hnc with hm | hm <;>
          exact hcol_ne ((hm u.1 hu).trans (hm (π u).1 hπu).symm)
      rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp, add_zero]
      let T : G.verts → Prop := fun z ↦ z.1 ∈ G.inc e ∧ (idx (π z)).1 < (idx z).1
      let σ : (G.verts → Fin 2) → G.verts → Fin 2 :=
        fun ω z ↦ if T z ∨ T (π z) then ω (π z) + 1 else ω z
      have hσ_inv : ∀ ω, σ (σ ω) = ω := fun ω ↦ funext fun z ↦ by
        dsimp only [σ]
        by_cases hT : T z ∨ T (π z)
        · have hTs : T (π z) ∨ T z := hT.symm
          simp only [hπ z, hT, hTs, ↓reduceIte]
          exact (by decide : ∀ x : Fin 2, x + 1 + 1 = x) (ω z)
        · simp [hT]
      have hcut_iff : ∀ ω, e ∈ G.kCutEdges 2 (pairCol ω) ↔ e ∈ G.kCutEdges 2 (extCol2 G (σ ω)) :=
        fun ω ↦ mem_kCutEdges_congr_inc fun w hw ↦ by
          have hwV := G.inc_subset_verts he hw
          let u : G.verts := ⟨w, hwV⟩
          dsimp only [pairCol, extCol2, σ]; simp only [hwV, ↓reduceDIte]
          change (if (idx (π u)).1 < (idx u).1 then ω (π u) + 1 else ω u) =
            if T u ∨ T (π u) then ω (π u) + 1 else ω u
          by_cases hlt : (idx (π u)).1 < (idx u).1
          · have hTu : T u ∨ T (π u) := Or.inl ⟨hw, hlt⟩; simp [hlt, hTu]
          · have hnTu : ¬ (T u ∨ T (π u)) := by
              rintro (h1 | h2); · exact hlt h1.2
              exact hp ⟨u, hw, h2.1, fun hEq ↦ by have h2' := h2.2; rw [hEq] at h2'; omega⟩
            simp [hlt, hnTu]
      exact Finset.card_bij (fun ω _ ↦ σ ω)
        (fun ω hω ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (hcut_iff ω).mp (Finset.mem_filter.mp hω).2⟩)
        (fun ω₁ _ ω₂ _ h ↦ by have := congrArg σ h; rwa [hσ_inv, hσ_inv] at this)
        fun ω hω ↦ ⟨σ ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hcut_iff (σ ω)).mpr (by rw [hσ_inv]; exact (Finset.mem_filter.mp hω).2)⟩, hσ_inv ω⟩
  have hle_max := sum_kCutCard_le_pow_mul_maxKCut G 2 2 pairCol
  rw [sum_kCutCard_eq_sum_filter G 2 2 pairCol, Finset.sum_congr rfl hedge, Finset.sum_add_distrib,
    ← sum_kCutCard_eq_sum_filter G 2 2 (extCol2 G)] at hle_max
  have hsum_pair : (∑ x ∈ G.edges, if hasPair x then 2 * 2 ^ (#G.verts - #(G.inc x)) else 0) =
      ∑ x ∈ G.edges.filter hasPair, 2 * 2 ^ (#G.verts - #(G.inc x)) := by
    rw [Finset.sum_filter]
  rw [hsum_pair] at hle_max
  have hle_r : (∑ ω : G.verts → Fin 2, (G.kCutCard 2 (extCol2 G ω) : ℝ)) +
      ∑ e ∈ G.edges.filter hasPair, (2 : ℝ) * (2 : ℝ) ^ (#G.verts - #(G.inc e)) ≤
      (2 : ℝ) ^ #G.verts * (G.maxKCut 2 : ℝ) := by exact_mod_cast hle_max
  have hterm_ge : ∀ e ∈ G.edges.filter hasPair,
      ((2 : ℝ) / (2 : ℝ) ^ r) * (2 : ℝ) ^ #G.verts ≤
        (2 : ℝ) * (2 : ℝ) ^ (#G.verts - #(G.inc e)) := fun e he ↦ by
    have heG := (Finset.mem_filter.mp he).1
    have hpow_le : (2 : ℝ) ^ #(G.inc e) ≤ (2 : ℝ) ^ r :=
      pow_le_pow_right₀ (by norm_num) (hG e heG).2
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), show (2 : ℝ) ^ #G.verts =
      (2 : ℝ) ^ (#G.verts - #(G.inc e)) * (2 : ℝ) ^ #(G.inc e) by
        rw [← pow_add, Nat.sub_add_cancel (Finset.card_le_card (G.inc_subset_verts heG))]]
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (#G.verts - #(G.inc e)) by positivity]
  have hsum_ge : ((2 : ℝ) / (2 : ℝ) ^ r) * (#(G.edges.filter hasPair) : ℝ) * (2 : ℝ) ^ #G.verts ≤
      ∑ e ∈ G.edges.filter hasPair, (2 : ℝ) * (2 : ℝ) ^ (#G.verts - #(G.inc e)) := by
    calc ((2 : ℝ) / (2 : ℝ) ^ r) * (#(G.edges.filter hasPair) : ℝ) * (2 : ℝ) ^ #G.verts
        = ∑ _ ∈ G.edges.filter hasPair, ((2 : ℝ) / (2 : ℝ) ^ r) * (2 : ℝ) ^ #G.verts := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum hterm_ge
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ #G.verts := by positivity
  have hdiv := (le_div_iff₀ h2n_pos).mpr (show
    ((2 : ℝ) / (2 : ℝ) ^ r) * (#(G.edges.filter hasPair) : ℝ) * (2 : ℝ) ^ #G.verts ≤
      (2 : ℝ) ^ #G.verts * (G.maxKCut 2 : ℝ) -
        ∑ ω : G.verts → Fin 2, (G.kCutCard 2 (extCol2 G ω) : ℝ) by linarith)
  rw [sub_div, mul_div_cancel_left₀ _ h2n_pos.ne'] at hdiv
  rw [twoCutExcess_def]
  exact hdiv

/-- Averaging `involution_pair_gain` over `#G.verts` modular-reversal involutions on
`Fin #G.verts` yields `(2 / 2 ^ r) * #G.edges ≤ #G.verts * twoCutExcess G`. -/
theorem twoCutExcess_ge_edges_div_verts {V E : Type*} [DecidableEq V]
    {G : MultiHypergraph V E} {r : ℕ} (hG : ∀ e ∈ G.edges, 2 ≤ #(G.inc e) ∧ #(G.inc e) ≤ r) :
    ((2 : ℝ) / (2 : ℝ) ^ r) * (#G.edges : ℝ) ≤ (#G.verts : ℝ) * twoCutExcess G := by
  let _ : DecidableEq E := Classical.decEq E
  let idx : G.verts ≃ Fin #G.verts := G.verts.equivFin
  let rev (t i : Fin #G.verts) : Fin #G.verts :=
    if h : i.1 ≤ t.1 then ⟨t.1 - i.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.2⟩
    else ⟨#G.verts + t.1 - i.1, by have := t.2; have := i.2; omega⟩
  have hrev : ∀ t i, rev t (rev t i) = i := fun t i ↦ Fin.ext <| by
    dsimp only [rev]
    by_cases h : i.1 ≤ t.1
    · simp only [h, ↓reduceDIte, Nat.sub_le t.1 i.1]; omega
    · have := i.2; have h' : ¬ #G.verts + t.1 - i.1 ≤ t.1 := by omega
      simp only [h, ↓reduceDIte, h']; omega
  let πt (t : Fin #G.verts) (u : G.verts) : G.verts := idx.symm (rev t (idx u))
  let hasP (t : Fin #G.verts) (e : E) : Prop :=
    ∃ u : G.verts, u.1 ∈ G.inc e ∧ (πt t u).1 ∈ G.inc e ∧ πt t u ≠ u
  have hedge_hit : ∀ e ∈ G.edges, 1 ≤ #{t : Fin #G.verts | hasP t e} := fun e he ↦ by
    obtain ⟨u₀, hu₀, v₀, hv₀, huv₀⟩ := Finset.one_lt_card.mp (hG e he).1
    let u : G.verts := ⟨u₀, G.inc_subset_verts he hu₀⟩
    let v : G.verts := ⟨v₀, G.inc_subset_verts he hv₀⟩
    let t₀ : Fin #G.verts :=
      if hlt : (idx u).1 + (idx v).1 < #G.verts then ⟨(idx u).1 + (idx v).1, hlt⟩
      else ⟨(idx u).1 + (idx v).1 - #G.verts, by have := (idx u).2; have := (idx v).2; omega⟩
    have hrev_uv : rev t₀ (idx u) = idx v := Fin.ext <| by
      dsimp only [rev, t₀]
      by_cases hlt : (idx u).1 + (idx v).1 < #G.verts
      · simp only [hlt, ↓reduceDIte, Nat.le_add_right (idx u).1 (idx v).1]; omega
      · have hnle : ¬ (idx u).1 ≤ (idx u).1 + (idx v).1 - #G.verts := by have := (idx v).2; omega
        simp only [hlt, ↓reduceDIte, hnle]; omega
    have hπ_uv : πt t₀ u = v := by simp [πt, hrev_uv]
    exact Finset.card_pos.mpr ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨u, hu₀, hπ_uv ▸ hv₀, hπ_uv ▸ fun h ↦ huv₀ (congrArg Subtype.val h).symm⟩⟩⟩
  have hcount : #G.edges ≤ ∑ t : Fin #G.verts, #(G.edges.filter (hasP t)) := by
    have hedge_hit' : ∀ e ∈ G.edges, 1 ≤ ∑ t : Fin #G.verts, if hasP t e then 1 else 0 :=
      fun e he ↦ by simpa only [Finset.card_filter] using hedge_hit e he
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    exact (by rw [Finset.sum_const, smul_eq_mul, mul_one] : #G.edges = ∑ _ ∈ G.edges, 1).trans_le
      (Finset.sum_le_sum hedge_hit')
  calc ((2 : ℝ) / (2 : ℝ) ^ r) * (#G.edges : ℝ)
      ≤ ((2 : ℝ) / (2 : ℝ) ^ r) * ∑ t : Fin #G.verts, (#(G.edges.filter (hasP t)) : ℝ) := by
        rw [← Nat.cast_sum]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcount) (by positivity)
    _ = ∑ t : Fin #G.verts, ((2 : ℝ) / (2 : ℝ) ^ r) * (#(G.edges.filter (hasP t)) : ℝ) :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ _ : Fin #G.verts, twoCutExcess G :=
        Finset.sum_le_sum fun t _ ↦ involution_pair_gain hG (πt t) (fun u ↦ by simp [πt, hrev])
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Sharp `2`-uniform edge-density lower bound on `2`-cut surplus: every `2`-uniform
multi-hypergraph `G` satisfies `(#G.edges : ℝ) ≤ 2 * (#G.verts : ℝ) * G.surplus 2 2`. -/
theorem surplus_two_ge_card_edges_div_two_mul_card_verts {V E : Type*} (G : MultiHypergraph V E)
    (hG : G.IsUniform 2) : (#G.edges : ℝ) ≤ 2 * (#G.verts : ℝ) * G.surplus 2 2 := by
  let _ : DecidableEq V := Classical.decEq V
  have hbound := twoCutExcess_ge_edges_div_verts (G := G) (r := 2) fun e he ↦ by
    rw [hG e he]; exact ⟨le_rfl, le_rfl⟩
  rw [twoCutExcess_eq_surplus hG] at hbound
  norm_num at hbound
  linarith

/-- Maximal `2`-shadow matching and greedy independent-set coloring bound on `2`-cut excess:
for `2 ≤ r` and any multi-hypergraph `G` whose edges satisfy `2 ≤ #(G.inc e) ≤ r`,
`(1 / (r * 2 ^ r)) * #G.nonIsolatedVerts ≤ twoCutExcess G`. -/
theorem twoCutExcess_ge_nonIsolatedVerts {V E : Type*} [DecidableEq V]
    {G : MultiHypergraph V E} {r : ℕ} (hr : 2 ≤ r)
    (hG : ∀ e ∈ G.edges, 2 ≤ #(G.inc e) ∧ #(G.inc e) ≤ r) :
    ((1 : ℝ) / ((r : ℝ) * (2 : ℝ) ^ r)) * (#G.nonIsolatedVerts : ℝ) ≤ twoCutExcess G := by
  let _ : DecidableEq E := Classical.decEq E
  let adj (u v : G.verts) : Prop := u ≠ v ∧ ∃ e ∈ G.edges, u.1 ∈ G.inc e ∧ v.1 ∈ G.inc e
  let Mset : Finset (G.verts → G.verts) :=
    Finset.univ.filter fun π ↦ (∀ u, π (π u) = u) ∧ ∀ u, π u ≠ u → adj u (π u)
  obtain ⟨π, hπM, hπmax⟩ := Finset.exists_max_image Mset
    (fun f : G.verts → G.verts ↦ #{u : G.verts | f u ≠ u})
    ⟨id, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ rfl, fun _ h ↦ absurd rfl h⟩⟩
  obtain ⟨hπ, hadj⟩ := (Finset.mem_filter.mp hπM).2
  let P : Finset G.verts := Finset.univ.filter fun u ↦ π u ≠ u
  let I : Finset G.verts := Finset.univ.filter fun u ↦ u.1 ∈ G.nonIsolatedVerts ∧ π u = u
  have hNI_le : #G.nonIsolatedVerts ≤ #P + #I := by
    have hsub : G.nonIsolatedVerts ⊆ (P ∪ I).image Subtype.val := fun v hv ↦ by
      have hvV := G.nonIsolatedVerts_subset_verts hv
      by_cases hp : π ⟨v, hvV⟩ = ⟨v, hvV⟩
      · exact Finset.mem_image.mpr ⟨_, Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hp⟩), rfl⟩
      · exact Finset.mem_image.mpr ⟨_, Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩), rfl⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_union_le P I))
  have hI_indep : ∀ u ∈ I, ∀ v ∈ I, ∀ e ∈ G.edges, u.1 ∈ G.inc e → v.1 ∈ G.inc e → u = v :=
    fun u hu v hv e he hue hve ↦ by_contra fun huv ↦ by
      have hvu : v ≠ u := Ne.symm huv
      have hπu : π u = u := (Finset.mem_filter.mp hu).2.2
      have hπv : π v = v := (Finset.mem_filter.mp hv).2.2
      let π' : G.verts → G.verts := fun w ↦ if w = u then v else if w = v then u else π w
      have hπ'M : π' ∈ Mset := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun w ↦ by
          by_cases hwu : w = u; · subst hwu; simp [π', hvu]
          by_cases hwv : w = v; · subst hwv; simp [π']
          have h1 : π w ≠ u := fun h ↦ hwu (by rw [← hπ w, h, hπu])
          have h2 : π w ≠ v := fun h ↦ hwv (by rw [← hπ w, h, hπv])
          simp [π', hwu, hwv, h1, h2, hπ w],
        fun w hw ↦ by
          by_cases hwu : w = u
          · subst hwu; simp only [π', ↓reduceIte]; exact ⟨huv, e, he, hue, hve⟩
          by_cases hwv : w = v
          · subst hwv; simp only [π', hwu, ↓reduceIte]; exact ⟨hvu, e, he, hve, hue⟩
          simp only [π', hwu, hwv, ↓reduceIte] at hw ⊢; exact hadj w hw⟩
      have hset_eq : (Finset.univ.filter fun w : G.verts ↦ π' w ≠ w) = insert u (insert v P) := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, P, π']
        by_cases hwu : w = u; · subst hwu; simp [hvu]
        by_cases hwv : w = v; · subst hwv; simp [hwu, huv]
        simp [hwu, hwv]
      have hle : #{w : G.verts | π' w ≠ w} ≤ #P := hπmax π' hπ'M
      rw [hset_eq, Finset.card_insert_of_notMem (by simp [huv, P, hπu]),
        Finset.card_insert_of_notMem (by simp [P, hπv])] at hle; omega
  by_cases hcase : #G.nonIsolatedVerts ≤ 2 * #P
  · let Ep := G.edges.filter fun e ↦ ∃ u : G.verts, u.1 ∈ G.inc e ∧ (π u).1 ∈ G.inc e ∧ π u ≠ u
    have hP_le : #P ≤ #Ep * r := by
      have hsub : P.image Subtype.val ⊆ Ep.biUnion G.inc := fun x hx ↦ by
        obtain ⟨u, huP, rfl⟩ := Finset.mem_image.mp hx
        have hne := (Finset.mem_filter.mp huP).2
        obtain ⟨_, e, he, hue, hπue⟩ := hadj u hne
        exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨he, u, hue, hπue, hne⟩, hue⟩
      calc #P = #(P.image Subtype.val) :=
            (Finset.card_image_of_injective P Subtype.val_injective).symm
        _ ≤ #(Ep.biUnion G.inc) := Finset.card_le_card hsub
        _ ≤ ∑ e ∈ Ep, #(G.inc e) := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ Ep, r := Finset.sum_le_sum fun e he ↦ (hG e (Finset.mem_filter.mp he).1).2
        _ = #Ep * r := by rw [Finset.sum_const, smul_eq_mul]
    have hNI_ep : (#G.nonIsolatedVerts : ℝ) ≤ 2 * (r : ℝ) * (#Ep : ℝ) := by
      exact_mod_cast (hcase.trans ((Nat.mul_le_mul_left 2 hP_le).trans_eq (by ring)))
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    refine (?_ : _ ≤ ((2 : ℝ) / (2 : ℝ) ^ r) * (#Ep : ℝ)).trans (involution_pair_gain hG π hπ)
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hr_pos h2r_pos)]
    calc (1 : ℝ) * (#G.nonIsolatedVerts : ℝ) ≤ 2 * (r : ℝ) * (#Ep : ℝ) := by linarith
      _ = (2 : ℝ) / (2 : ℝ) ^ r * (#Ep : ℝ) * ((r : ℝ) * (2 : ℝ) ^ r) := by field_simp [h2r_pos.ne']
  · have hI_ge : #G.nonIsolatedVerts ≤ 2 * #I := by omega
    let Eu (u : G.verts) : Finset E := G.edges.filter fun e ↦ u.1 ∈ G.inc e
    let p (b : Fin 2) (u : G.verts) (ω : G.verts → Fin 2) (e : E) : Prop :=
      ∀ w ∈ (G.inc e).erase u.1, extCol2 G ω w = b
    let A (b : Fin 2) (u : G.verts) (ω : G.verts → Fin 2) : ℕ := #((Eu u).filter (p b u ω))
    let D (u : G.verts) (ω : G.verts → Fin 2) : ℕ := (A 1 u ω - A 0 u ω) + (A 0 u ω - A 1 u ω)
    let gBit (u : G.verts) (ω : G.verts → Fin 2) : Fin 2 := if A 0 u ω ≤ A 1 u ω then 0 else 1
    let greedyCol (ω : G.verts → Fin 2) (v : V) : Fin 2 :=
      if hv : v ∈ G.verts then (if ⟨v, hv⟩ ∈ I then gBit ⟨v, hv⟩ ω else ω ⟨v, hv⟩) else 0
    let flipI (ω : G.verts → Fin 2) (z : G.verts) : Fin 2 := if z ∈ I then ω z + 1 else ω z
    have hflip_inv : ∀ ω, flipI (flipI ω) = ω := fun ω ↦ funext fun z ↦ by
      by_cases hz : z ∈ I
      · simp only [flipI, hz, ↓reduceIte]; exact (by decide : ∀ x : Fin 2, x + 1 + 1 = x) (ω z)
      · simp [flipI, hz]
    have hdisj_Eu : (I : Set G.verts).PairwiseDisjoint Eu := fun u hu v hv huv ↦
      Finset.disjoint_left.mpr fun e heu hev ↦ huv (hI_indep u hu v hv e
        (Finset.mem_filter.mp heu).1 (Finset.mem_filter.mp heu).2 (Finset.mem_filter.mp hev).2)
    have hsub_Eu : I.biUnion Eu ⊆ G.edges := fun e he ↦ by
      obtain ⟨_, _, heu⟩ := Finset.mem_biUnion.mp he; exact (Finset.mem_filter.mp heu).1
    have hcut_Eu : ∀ u ∈ I, ∀ ω : G.verts → Fin 2, ∀ e ∈ Eu u, ∀ c : V → Fin 2,
        (∀ w ∈ (G.inc e).erase u.1, c w = extCol2 G ω w) →
        (e ∈ G.kCutEdges 2 c ↔ (p 1 u ω e → c u.1 = 0) ∧ (p 0 u ω e → c u.1 = 1)) := by
      intro u _ ω e he c hcw; obtain ⟨heG, hue⟩ := Finset.mem_filter.mp he
      have hfin2 : ∀ z : Fin 2, z ≠ 0 ↔ z = 1 := by decide
      rw [← not_iff_not, not_mem_kCutEdges_two_iff heG, not_and_or, not_imp, not_imp]
      refine ⟨fun h ↦ h.elim
        (fun h0 ↦ Or.inr ⟨fun w hw ↦ (hcw w hw).symm.trans (h0 w (Finset.mem_of_mem_erase hw)),
          by rw [h0 u.1 hue]; decide⟩)
        (fun h1 ↦ Or.inl ⟨fun w hw ↦ (hcw w hw).symm.trans (h1 w (Finset.mem_of_mem_erase hw)),
          by rw [h1 u.1 hue]; decide⟩),
        fun h ↦ h.elim
          (fun ⟨hp1, hcu⟩ ↦ Or.inr fun v hv ↦ if hvu : v = u.1 then hvu ▸ (hfin2 _).mp hcu
            else (hcw v (Finset.mem_erase.mpr ⟨hvu, hv⟩)).trans
              (hp1 v (Finset.mem_erase.mpr ⟨hvu, hv⟩)))
          (fun ⟨hp0, hcu⟩ ↦ Or.inl fun v hv ↦ if hvu : v = u.1 then
            hvu ▸ by_contra fun hc ↦ hcu ((hfin2 _).mp hc)
            else (hcw v (Finset.mem_erase.mpr ⟨hvu, hv⟩)).trans
              (hp0 v (Finset.mem_erase.mpr ⟨hvu, hv⟩)))⟩
    have hpw_ω : ∀ ω : G.verts → Fin 2, G.kCutCard 2 (extCol2 G ω) +
        G.kCutCard 2 (extCol2 G (flipI ω)) + ∑ u ∈ I, D u ω = 2 * G.kCutCard 2 (greedyCol ω) :=
      fun ω ↦ by
        have hkcard : ∀ c : V → Fin 2, G.kCutCard 2 c =
            (∑ e ∈ G.edges \ I.biUnion Eu, if e ∈ G.kCutEdges 2 c then 1 else 0) +
              ∑ u ∈ I, ∑ e ∈ Eu u, if e ∈ G.kCutEdges 2 c then 1 else 0 := fun c ↦ by
          rw [kCutCard_eq_sum_ite G 2 c]; conv_lhs => rw [← Finset.sdiff_union_of_subset hsub_Eu]
          rw [Finset.sum_union Finset.sdiff_disjoint, Finset.sum_biUnion hdisj_Eu]
        have hrest_eq : (∑ e ∈ G.edges \ I.biUnion Eu,
              if e ∈ G.kCutEdges 2 (extCol2 G ω) then 1 else 0) +
            (∑ e ∈ G.edges \ I.biUnion Eu,
              if e ∈ G.kCutEdges 2 (extCol2 G (flipI ω)) then 1 else 0) =
            2 * ∑ e ∈ G.edges \ I.biUnion Eu,
              if e ∈ G.kCutEdges 2 (greedyCol ω) then 1 else 0 := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e he ↦ ?_
          obtain ⟨heG, hnotU⟩ := Finset.mem_sdiff.mp he
          have hnotI : ∀ w ∈ G.inc e, ∀ hwV : w ∈ G.verts, (⟨w, hwV⟩ : G.verts) ∉ I :=
            fun w hw hwV hwI ↦ hnotU (Finset.mem_biUnion.mpr
              ⟨⟨w, hwV⟩, hwI, Finset.mem_filter.mpr ⟨heG, hw⟩⟩)
          have hc1 : e ∈ G.kCutEdges 2 (extCol2 G (flipI ω)) ↔ e ∈ G.kCutEdges 2 (extCol2 G ω) :=
            mem_kCutEdges_congr_inc fun w hw ↦ by
              have hwV := G.inc_subset_verts heG hw; simp [extCol2, flipI, hwV, hnotI w hw hwV]
          have hc2 : e ∈ G.kCutEdges 2 (greedyCol ω) ↔ e ∈ G.kCutEdges 2 (extCol2 G ω) :=
            mem_kCutEdges_congr_inc fun w hw ↦ by
              have hwV := G.inc_subset_verts heG hw; simp [greedyCol, extCol2, hwV, hnotI w hw hwV]
          simp only [hc1, hc2]; split_ifs <;> omega
        have hper_u : ∀ u ∈ I,
            (∑ e ∈ Eu u, if e ∈ G.kCutEdges 2 (extCol2 G ω) then 1 else 0) +
              (∑ e ∈ Eu u, if e ∈ G.kCutEdges 2 (extCol2 G (flipI ω)) then 1 else 0) + D u ω =
            2 * ∑ e ∈ Eu u, if e ∈ G.kCutEdges 2 (greedyCol ω) then 1 else 0 := fun u hu ↦ by
          have hedge_id : ∀ e ∈ Eu u,
              (if e ∈ G.kCutEdges 2 (extCol2 G ω) then 1 else 0) +
                (if e ∈ G.kCutEdges 2 (extCol2 G (flipI ω)) then 1 else 0) +
                (if p 1 u ω e then 1 else 0) + (if p 0 u ω e then 1 else 0) =
              2 * (if e ∈ G.kCutEdges 2 (greedyCol ω) then 1 else 0) +
                2 * (if A 0 u ω ≤ A 1 u ω then (if p 0 u ω e then 1 else 0)
                     else (if p 1 u ω e then 1 else 0)) := fun e he ↦ by
            obtain ⟨heG, hue⟩ := Finset.mem_filter.mp he
            have hnot_both : ¬ (p 1 u ω e ∧ p 0 u ω e) := fun ⟨h1, h0⟩ ↦ by
              obtain ⟨w, hw⟩ : ((G.inc e).erase u.1).Nonempty := Finset.card_pos.mp <| by
                rw [Finset.card_erase_of_mem hue]; have := (hG e heG).1; omega
              exact (by decide : (1 : Fin 2) ≠ 0) ((h1 w hw).symm.trans (h0 w hw))
            have hnotI_R : ∀ w ∈ (G.inc e).erase u.1, ∀ hwV : w ∈ G.verts,
                (⟨w, hwV⟩ : G.verts) ∉ I := fun w hw hwV hwI ↦
              (Finset.mem_erase.mp hw).1 (congrArg Subtype.val
                (hI_indep ⟨w, hwV⟩ hwI u hu e heG (Finset.mem_of_mem_erase hw) hue))
            have hc_ω := hcut_Eu u hu ω e he (extCol2 G ω) (fun _ _ ↦ rfl)
            have hc_f := hcut_Eu u hu ω e he (extCol2 G (flipI ω)) fun w hw ↦ by
              have hwV := G.inc_subset_verts heG (Finset.mem_of_mem_erase hw)
              simp [extCol2, flipI, hwV, hnotI_R w hw hwV]
            have hc_g := hcut_Eu u hu ω e he (greedyCol ω) fun w hw ↦ by
              have hwV := G.inc_subset_verts heG (Finset.mem_of_mem_erase hw)
              simp [greedyCol, extCol2, hwV, hnotI_R w hw hwV]
            rw [show extCol2 G ω u.1 = ω u by simp [extCol2, u.2]] at hc_ω
            rw [show extCol2 G (flipI ω) u.1 = ω u + 1 by simp [extCol2, flipI, u.2, hu]] at hc_f
            rw [show greedyCol ω u.1 = gBit u ω by simp [greedyCol, u.2, hu]] at hc_g
            by_cases hp1 : p 1 u ω e <;> by_cases hp0 : p 0 u ω e
            · exact absurd ⟨hp1, hp0⟩ hnot_both
            · simp only [hc_ω, hc_f, hc_g, hp1, hp0, gBit]
              by_cases hle : A 0 u ω ≤ A 1 u ω <;> simp only [hle, ↓reduceIte] <;>
                (generalize ω u = x; fin_cases x <;> decide)
            · simp only [hc_ω, hc_f, hc_g, hp1, hp0, gBit]
              by_cases hle : A 0 u ω ≤ A 1 u ω <;> simp only [hle, ↓reduceIte] <;>
                (generalize ω u = x; fin_cases x <;> decide)
            · simp [hc_ω, hc_f, hc_g, hp1, hp0]
          have hsum_e := Finset.sum_congr (s₁ := Eu u) rfl hedge_id
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_e
          have hA_eq : ∀ b, (∑ e ∈ Eu u, if p b u ω e then 1 else 0) = A b u ω := fun b ↦
            (Finset.card_filter (p b u ω) (Eu u)).symm
          have hsplit : (∑ e ∈ Eu u, if A 0 u ω ≤ A 1 u ω then (if p 0 u ω e then 1 else 0)
              else (if p 1 u ω e then 1 else 0)) =
              if A 0 u ω ≤ A 1 u ω then A 0 u ω else A 1 u ω := by
            by_cases hle : A 0 u ω ≤ A 1 u ω <;> simp only [hle, ↓reduceIte, hA_eq]
          rw [hA_eq 1, hA_eq 0, hsplit] at hsum_e; dsimp only [D]
          by_cases hle : A 0 u ω ≤ A 1 u ω <;> simp only [hle, ↓reduceIte] at hsum_e <;> omega
        rw [hkcard (extCol2 G ω), hkcard (extCol2 G (flipI ω)), hkcard (greedyCol ω)]
        have hsum_I := Finset.sum_congr (s₁ := I) rfl hper_u
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_I; omega
    have hdiff_lb : ∀ u ∈ I, 2 * 2 ^ (#G.verts - (r - 1)) ≤ ∑ ω : G.verts → Fin 2, D u ω :=
      fun u hu ↦ by
        obtain ⟨e₀, he₀, hue₀⟩ :=
          MultiHypergraph.mem_nonIsolatedVerts_iff.mp (Finset.mem_filter.mp hu).2.1
        let S₀ : Finset G.verts := Finset.univ.filter fun z ↦ z.1 ∈ (G.inc e₀).erase u.1
        have hS₀_card : #S₀ = #(G.inc e₀) - 1 :=
          (card_verts_subtype_filter G
            ((Finset.erase_subset _ _).trans (G.inc_subset_verts he₀))).trans
            (Finset.card_erase_of_mem hue₀)
        have hS₀_le : #S₀ ≤ r - 1 := by have := (hG e₀ he₀).2; omega
        obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (show 1 ≤ #S₀ by have := (hG e₀ he₀).1; omega)
        let Ω1 : Finset (G.verts → Fin 2) := Finset.univ.filter fun ω ↦ ∀ z ∈ S₀, ω z = 1
        let σ₀ (ω : G.verts → Fin 2) (z : G.verts) : Fin 2 := if z ∈ S₀ then ω z + 1 else ω z
        have hσ₀_inv : ∀ ω, σ₀ (σ₀ ω) = ω := fun ω ↦ funext fun z ↦ by
          by_cases hz : z ∈ S₀
          · simp only [σ₀, hz, ↓reduceIte]; exact (by decide : ∀ x : Fin 2, x + 1 + 1 = x) (ω z)
          · simp [σ₀, hz]
        have hσ₀_inj : Function.Injective σ₀ := fun ω₁ ω₂ h ↦ by
          have := congrArg σ₀ h; rwa [hσ₀_inv, hσ₀_inv] at this
        have hdisjΩ : Disjoint Ω1 (Ω1.map ⟨σ₀, hσ₀_inj⟩) :=
          Finset.disjoint_left.mpr fun ω h1 hm ↦ by
            obtain ⟨ω', hω', rfl⟩ := Finset.mem_map.mp hm
            have h0z : σ₀ ω' z₀ = 0 := by
              rw [show σ₀ ω' z₀ = ω' z₀ + 1 by simp [σ₀, hz₀],
                (Finset.mem_filter.mp hω').2 z₀ hz₀]; decide
            exact (by decide : (0 : Fin 2) ≠ 1)
              (h0z.symm.trans ((Finset.mem_filter.mp h1).2 z₀ hz₀))
        have hΩ1_card : #Ω1 = 2 ^ (#G.verts - #S₀) := by
          simpa [Ω1, Fintype.card_fin, Fintype.card_coe] using
            card_fun_eq_on_subset S₀ (fun _ : G.verts ↦ (1 : Fin 2))
        have hstep_b : ∀ (b : Fin 2) (ω₁ ω₂ : G.verts → Fin 2),
            (∀ z ∈ S₀, ω₂ z = b) → (∃ z₁ ∈ S₀, ω₁ z₁ ≠ b) → (∀ z ∉ S₀, ω₁ z = ω₂ z) →
            A b u ω₁ + 1 ≤ A b u ω₂ := fun b ω₁ ω₂ h₂_S ⟨z₁, hz₁, hz₁_ne⟩ h_out ↦ by
          have he₀_in : e₀ ∈ (Eu u).filter (p b u ω₂) :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he₀, hue₀⟩, fun w hw ↦ by
              have hwV := G.inc_subset_verts he₀ (Finset.mem_of_mem_erase hw)
              simp [extCol2, hwV, h₂_S ⟨w, hwV⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)]⟩
          have he₀_out : e₀ ∉ (Eu u).filter (p b u ω₁) := fun hm ↦
            hz₁_ne (by simpa [extCol2, z₁.2] using
              (Finset.mem_filter.mp hm).2 z₁.1 (Finset.mem_filter.mp hz₁).2)
          have hsub : (Eu u).filter (p b u ω₁) ⊆ ((Eu u).filter (p b u ω₂)).erase e₀ :=
            fun e he ↦ Finset.mem_erase.mpr ⟨fun hEq ↦ he₀_out (hEq ▸ he),
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, fun w hw ↦ by
                have heG := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
                have hwV := G.inc_subset_verts heG (Finset.mem_of_mem_erase hw)
                by_cases hwS : (⟨w, hwV⟩ : G.verts) ∈ S₀
                · simp [extCol2, hwV, h₂_S _ hwS]
                · rw [← (Finset.mem_filter.mp he).2 w hw]
                  simp [extCol2, hwV, (h_out ⟨w, hwV⟩ hwS).symm]⟩⟩
          have hcard := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem he₀_in] at hcard
          have hpos := Finset.card_pos.mpr ⟨e₀, he₀_in⟩
          change #((Eu u).filter (p b u ω₁)) + 1 ≤ #((Eu u).filter (p b u ω₂)); omega
        have hpair_ge : ∀ ω ∈ Ω1, 2 ≤ D u ω + D u (σ₀ ω) := fun ω hω ↦ by
          have hω1 := (Finset.mem_filter.mp hω).2
          have hσ₀_S : ∀ z ∈ S₀, σ₀ ω z = 0 := fun z hz ↦ by
            rw [show σ₀ ω z = ω z + 1 by simp [σ₀, hz], hω1 z hz]; decide
          have hA1 := hstep_b 1 (σ₀ ω) ω hω1 ⟨z₀, hz₀, by rw [hσ₀_S z₀ hz₀]; decide⟩
            fun z hz ↦ by simp [σ₀, hz]
          have hA0 := hstep_b 0 ω (σ₀ ω) hσ₀_S ⟨z₀, hz₀, by rw [hω1 z₀ hz₀]; decide⟩
            fun z hz ↦ by simp [σ₀, hz]
          dsimp only [D]; omega
        calc 2 * 2 ^ (#G.verts - (r - 1))
            ≤ 2 * 2 ^ (#G.verts - #S₀) :=
              Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (by omega))
          _ = ∑ _ ∈ Ω1, 2 := by rw [Finset.sum_const, hΩ1_card, smul_eq_mul, mul_comm]
          _ ≤ ∑ ω ∈ Ω1, (D u ω + D u (σ₀ ω)) := Finset.sum_le_sum hpair_ge
          _ = ∑ ω ∈ Ω1 ∪ Ω1.map ⟨σ₀, hσ₀_inj⟩, D u ω := by
              rw [Finset.sum_union hdisjΩ, Finset.sum_add_distrib, Finset.sum_map]; rfl
          _ ≤ ∑ ω : G.verts → Fin 2, D u ω := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have hflip_sum : ∑ ω : G.verts → Fin 2, G.kCutCard 2 (extCol2 G (flipI ω)) =
        ∑ ω : G.verts → Fin 2, G.kCutCard 2 (extCol2 G ω) :=
      Finset.sum_bij (fun ω _ ↦ flipI ω) (fun _ _ ↦ Finset.mem_univ _)
        (fun ω₁ _ ω₂ _ h ↦ by have := congrArg flipI h; rwa [hflip_inv, hflip_inv] at this)
        (fun ω _ ↦ ⟨flipI ω, Finset.mem_univ _, hflip_inv ω⟩) (fun _ _ ↦ rfl)
    have hsum_nat : 2 * ∑ ω : G.verts → Fin 2, G.kCutCard 2 (extCol2 G ω) +
        #I * (2 * 2 ^ (#G.verts - (r - 1))) ≤ 2 * (2 ^ #G.verts * G.maxKCut 2) := by
      have htot := Finset.sum_congr (s₁ := (Finset.univ : Finset (G.verts → Fin 2))) rfl
        fun ω _ ↦ hpw_ω ω
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hflip_sum] at htot
      rw [Finset.sum_comm (s := Finset.univ) (t := I)] at htot
      have hD_tot : #I * (2 * 2 ^ (#G.verts - (r - 1))) ≤
          ∑ u ∈ I, ∑ ω : G.verts → Fin 2, D u ω :=
        (by rw [Finset.sum_const, smul_eq_mul] :
          #I * (2 * 2 ^ (#G.verts - (r - 1))) = ∑ _ ∈ I, 2 * 2 ^ (#G.verts - (r - 1))).trans_le
          (Finset.sum_le_sum hdiff_lb)
      have hmax_tot := sum_kCutCard_le_pow_mul_maxKCut G 2 2 greedyCol; omega
    have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have hpow_ge : (4 : ℝ) / (2 : ℝ) ^ r * (2 : ℝ) ^ #G.verts ≤
        2 * (2 : ℝ) ^ (#G.verts - (r - 1)) := by
      have hr_pow : (2 : ℝ) ^ r = 2 * (2 : ℝ) ^ (r - 1) := by
        rcases r with _ | m; · omega
        simp [pow_succ, mul_comm]
      rw [div_mul_eq_mul_div, div_le_iff₀ h2r_pos]
      by_cases hrl : r - 1 ≤ #G.verts
      · rw [show (2 : ℝ) ^ #G.verts = (2 : ℝ) ^ (#G.verts - (r - 1)) * (2 : ℝ) ^ (r - 1) by
          rw [← pow_add, Nat.sub_add_cancel hrl], hr_pow]; ring_nf; exact le_rfl
      · have := pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) (show #G.verts ≤ r - 1 by omega)
        rw [show #G.verts - (r - 1) = 0 by omega, pow_zero, mul_one, hr_pow]; linarith
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ #G.verts := by positivity
    have hex_I2 : (2 : ℝ) * (#I : ℝ) / (2 : ℝ) ^ r ≤ twoCutExcess G := by
      have hcast : 2 * (∑ ω : G.verts → Fin 2, (G.kCutCard 2 (extCol2 G ω) : ℝ)) +
          (#I : ℝ) * (2 * (2 : ℝ) ^ (#G.verts - (r - 1))) ≤
          2 * ((2 : ℝ) ^ #G.verts * (G.maxKCut 2 : ℝ)) := by exact_mod_cast hsum_nat
      rw [twoCutExcess_def, ← mul_div_cancel_left₀ (G.maxKCut 2 : ℝ) h2n_pos.ne',
        ← sub_div, le_div_iff₀ h2n_pos]
      linarith [mul_le_mul_of_nonneg_left hpow_ge (Nat.cast_nonneg #I),
        show (2 : ℝ) * (#I : ℝ) / (2 : ℝ) ^ r * (2 : ℝ) ^ #G.verts * 2 =
          (#I : ℝ) * ((4 : ℝ) / (2 : ℝ) ^ r * (2 : ℝ) ^ #G.verts) by ring]
    have h1 : ((1 : ℝ) / ((r : ℝ) * (2 : ℝ) ^ r)) * (#G.nonIsolatedVerts : ℝ) ≤
        ((1 : ℝ) / ((2 : ℝ) * (2 : ℝ) ^ r)) * (#G.nonIsolatedVerts : ℝ) :=
      mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hr) h2r_pos.le)) (Nat.cast_nonneg _)
    have h2 : ((1 : ℝ) / ((2 : ℝ) * (2 : ℝ) ^ r)) * (#G.nonIsolatedVerts : ℝ) ≤
        (2 : ℝ) * (#I : ℝ) / (2 : ℝ) ^ r := by
      have hI_real : (#G.nonIsolatedVerts : ℝ) ≤ 2 * (#I : ℝ) := by exact_mod_cast hI_ge
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) h2r_pos]; nlinarith
    exact (h1.trans h2).trans hex_I2

end TwoCutExcess

end Papers.arxiv_2410_01682
