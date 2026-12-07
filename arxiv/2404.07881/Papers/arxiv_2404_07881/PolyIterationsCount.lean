module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Lucas Pesenti, "Fourier
   Analysis of Iterative Algorithms", arXiv:2404.07881v2, https://arxiv.org/abs/2404.07881.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07881.PolyIterationsExcess

/-!
# Traversal Counting Bound (`lem:walk-number`) for $\mathrm{poly}(n)$ Iterations

Formalizes the injective compression encoding and traversal counting bounds
`walk_number_bound_bar` and `walk_number_bound` (Lemma `lem:walk-number` of `poly-iterations.tex`).
-/

public section

noncomputable section

open Finset BigOperators

namespace Papers.arxiv_2404_07881

/-! ### Private Compression Encoding for Traversals with $M$ Segments -/

private abbrev TravM (q t M : ℕ) :=
  { γ : CanonicalTraversal q t // γ ∈ calWBar q t ∧ γ.contractedEdgeCount = M }

private abbrev Skel (M : ℕ) := Fin M → Bool × Fin 3 × Fin (2 * M + 2)

private def pCount {M : ℕ} (s : Skel M) : ℕ :=
  (Finset.univ.filter fun j : Fin M ↦ (s j).2.1 = 1).card

private abbrev Code (q t M : ℕ) :=
  Σ s : Skel M, { A : Finset (Fin (q * t)) // A.card = pCount s }

private def lexStep {q t : ℕ} (ht : 1 ≤ t) : Fin q × Fin t ≃ Fin (q * t) where
  toFun p := ⟨p.1.1 * t + p.2.1, by
    have h1 := p.1.isLt; have h2 := p.2.isLt
    calc p.1.1 * t + p.2.1 < p.1.1 * t + t := Nat.add_lt_add_left h2 _
      _ = (p.1.1 + 1) * t := by ring
      _ ≤ q * t := Nat.mul_le_mul_right t h1⟩
  invFun k :=
    (⟨k.1 / t, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt (mul_comm q t))⟩,
     ⟨k.1 % t, Nat.mod_lt _ ht⟩)
  left_inv p := by
    ext <;> dsimp only
    · rw [mul_comm, Nat.mul_add_div ht, Nat.div_eq_of_lt p.2.isLt, add_zero]
    · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv k := by ext; dsimp only; rw [mul_comm (k.1 / t), Nat.div_add_mod]

private def segStarts {q t M : ℕ} (ht : 1 ≤ t) (γ : TravM q t M) : Finset (Fin (q * t)) :=
  Finset.univ.filter fun k : Fin (q * t) ↦
    let p := (lexStep ht).symm k
    γ.1.walk p.1 p.2.castSucc ∉ γ.1.passVerts

private theorem segStarts_card {q t M : ℕ} (ht : 1 ≤ t) (γ : TravM q t M) :
    (segStarts ht γ).card = M := by
  classical
  trans γ.1.contractedEdgeCount
  · rw [← nonPass_step_count γ.2.1]
    refine Finset.card_bij (fun k _ ↦ (lexStep ht).symm k) ?_
      (fun _ _ _ _ h ↦ (lexStep ht).symm.injective h) ?_
    · intro k hk; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
    · intro p hp
      exact ⟨lexStep ht p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [(lexStep ht).symm_apply_apply]; exact (Finset.mem_filter.mp hp).2⟩,
        (lexStep ht).symm_apply_apply p⟩
  · exact γ.2.2

private def segPos {q t M : ℕ} (ht : 1 ≤ t) (γ : TravM q t M) (j : Fin M) : Fin q × Fin t :=
  (lexStep ht).symm ((segStarts ht γ).orderEmbOfFin (segStarts_card ht γ) j)

private theorem segPos_start {q t M : ℕ} (ht : 1 ≤ t) (γ : TravM q t M) (j : Fin M) :
    γ.1.walk (segPos ht γ j).1 (segPos ht γ j).2.castSucc ∉ γ.1.passVerts :=
  (Finset.mem_filter.mp ((segStarts ht γ).orderEmbOfFin_mem (segStarts_card ht γ) j)).2

private def segEnd {q t M : ℕ} (ht : 1 ≤ t) (γ : TravM q t M) (j : Fin M) : Fin (t + 1) :=
  Classical.choose (walk_step_unique_segment γ.1 (segPos ht γ j).1 (segPos ht γ j).2
    (segPos_start ht γ j))

private theorem segEnd_spec {q t M : ℕ} (ht : 1 ≤ t) (γ : TravM q t M) (j : Fin M) :
    (segPos ht γ j).2.1 < (segEnd ht γ j).1 ∧
    γ.1.walk (segPos ht γ j).1 (segEnd ht γ j) ∉ γ.1.passVerts ∧
    ∀ k : ℕ, (segPos ht γ j).2.1 < k → (hk : k < (segEnd ht γ j).1) →
      γ.1.walk (segPos ht γ j).1 ⟨k, by omega⟩ ∈ γ.1.passVerts :=
  Classical.choose_spec (walk_step_unique_segment γ.1 (segPos ht γ j).1 (segPos ht γ j).2
    (segPos_start ht γ j))

private def segLen {q t M : ℕ} (ht : 1 ≤ t) (γ : TravM q t M) (j : Fin M) : ℕ :=
  (segEnd ht γ j).1 - (segPos ht γ j).2.1

private theorem segLen_pos {q t M : ℕ} (ht : 1 ≤ t) (γ : TravM q t M) (j : Fin M) :
    1 ≤ segLen ht γ j := by
  have := (segEnd_spec ht γ j).1; dsimp only [segLen]; omega

private theorem seg_next {q t M : ℕ} (ht : 1 ≤ t) (γ : TravM q t M) (j : Fin M) :
    if (segEnd ht γ j).1 = t then
      ((hj1 : j.1 + 1 < M) → (segPos ht γ ⟨j.1 + 1, hj1⟩).1.1 = (segPos ht γ j).1.1 + 1 ∧
        (segPos ht γ ⟨j.1 + 1, hj1⟩).2.1 = 0)
    else
      ∃ hj : j.1 + 1 < M,
        (segPos ht γ ⟨j.1 + 1, hj⟩).1 = (segPos ht γ j).1 ∧
        (segPos ht γ ⟨j.1 + 1, hj⟩).2.1 = (segEnd ht γ j).1 := by
  classical
  let emb := (segStarts ht γ).orderEmbOfFin (segStarts_card ht γ)
  have hstrict : ∀ a b : Fin M, a < b → (emb a).1 < (emb b).1 := fun _ _ hab ↦ emb.strictMono hab
  have hnone_mid : ∀ k : Fin (q * t), (emb j).1 < k.1 →
      k.1 < (segPos ht γ j).1.1 * t + (segEnd ht γ j).1 → k ∉ segStarts ht γ := by
    intro k hk1 hk2 hkmem
    have hp := (Finset.mem_filter.mp hkmem).2
    have hpos_eq : (emb j).1 = (segPos ht γ j).1.1 * t + (segPos ht γ j).2.1 :=
      (congrArg Fin.val ((lexStep ht).apply_symm_apply (emb j))).symm
    have hr_eq : ((lexStep ht).symm k).1 = (segPos ht γ j).1 := by
      ext; change k.1 / t = (segPos ht γ j).1.1
      have h1 : (segPos ht γ j).1.1 * t ≤ k.1 := by omega
      have h2 : k.1 < ((segPos ht γ j).1.1 + 1) * t := by
        have : (segEnd ht γ j).1 ≤ t := Nat.le_of_lt_succ (segEnd ht γ j).isLt
        calc k.1 < (segPos ht γ j).1.1 * t + (segEnd ht γ j).1 := hk2
          _ ≤ (segPos ht γ j).1.1 * t + t := Nat.add_le_add_left this _
          _ = ((segPos ht γ j).1.1 + 1) * t := by ring
      have hd1 := Nat.div_le_div_right (c := t) h1
      rw [Nat.mul_div_cancel _ ht] at hd1
      have hd2 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h2)
      omega
    have hs_eq : ((lexStep ht).symm k).2.1 = k.1 - (segPos ht γ j).1.1 * t := by
      change k.1 % t = k.1 - (segPos ht γ j).1.1 * t
      have : k.1 / t = (segPos ht γ j).1.1 := congrArg Fin.val hr_eq
      have hdm := Nat.div_add_mod k.1 t
      rw [this, mul_comm] at hdm; omega
    have hmem_p := (segEnd_spec ht γ j).2.2 ((lexStep ht).symm k).2.1 (by omega) (by omega)
    rw [← hr_eq] at hmem_p; exact hp hmem_p
  by_cases ht_end : (segEnd ht γ j).1 = t
  · rw [ite_eq_left ht_end]
    intro hj1
    have hnext_r_lt : (segPos ht γ j).1.1 + 1 < q := by
      by_contra hge
      have hlt : (emb j).1 < (emb ⟨j.1 + 1, hj1⟩).1 :=
        hstrict j ⟨j.1 + 1, hj1⟩ (Nat.lt_succ_self j.1)
      have hbound : (emb ⟨j.1 + 1, hj1⟩).1 < q * t := (emb ⟨j.1 + 1, hj1⟩).isLt
      have hqeq : (segPos ht γ j).1.1 + 1 = q := by have := (segPos ht γ j).1.isLt; omega
      have hlt2 : (emb ⟨j.1 + 1, hj1⟩).1 < (segPos ht γ j).1.1 * t + (segEnd ht γ j).1 := by
        rw [ht_end]; calc (emb ⟨j.1 + 1, hj1⟩).1 < q * t := hbound
          _ = ((segPos ht γ j).1.1 + 1) * t := by rw [hqeq]
          _ = (segPos ht γ j).1.1 * t + t := by ring
      exact hnone_mid _ hlt hlt2 ((segStarts ht γ).orderEmbOfFin_mem (segStarts_card ht γ) _)
    let nextK : Fin (q * t) := lexStep ht (⟨(segPos ht γ j).1.1 + 1, hnext_r_lt⟩, ⟨0, ht⟩)
    have hnextK_mem : nextK ∈ segStarts ht γ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [(lexStep ht).symm_apply_apply]
      have h0 : γ.1.walk ⟨(segPos ht γ j).1.1 + 1, hnext_r_lt⟩ (⟨0, ht⟩ : Fin t).castSucc = 0 :=
        γ.1.starts_root _
      dsimp only; rw [h0]; intro hm; exact (Finset.mem_filter.mp hm).2.1 rfl
    have hnextK_gt : emb j < nextK := by
      change (emb j).1 < nextK.1
      have hpos_eq : (emb j).1 = (segPos ht γ j).1.1 * t + (segPos ht γ j).2.1 :=
        (congrArg Fin.val ((lexStep ht).apply_symm_apply (emb j))).symm
      have hnk : nextK.1 = ((segPos ht γ j).1.1 + 1) * t + 0 := rfl
      have := (segPos ht γ j).2.isLt; nlinarith
    have hnext_eq : emb ⟨j.1 + 1, hj1⟩ = nextK := by
      have hle1 : emb ⟨j.1 + 1, hj1⟩ ≤ nextK := by
        obtain ⟨idx, hidx⟩ := (segStarts ht γ).orderIsoOfFin (segStarts_card ht γ) |>.surjective
          ⟨nextK, hnextK_mem⟩
        have hidx_eq : emb idx = nextK := congrArg Subtype.val hidx
        have hlt_idx : j < idx := by
          by_contra hge
          exact not_lt_of_ge (emb.monotone (not_lt.mp hge)) (hidx_eq ▸ hnextK_gt)
        rw [← hidx_eq]; exact emb.monotone (show (⟨j.1 + 1, hj1⟩ : Fin M) ≤ idx from hlt_idx)
      have hge1 : nextK ≤ emb ⟨j.1 + 1, hj1⟩ := by
        by_contra hlt
        have hlt' : (emb ⟨j.1 + 1, hj1⟩).1 < (segPos ht γ j).1.1 * t + (segEnd ht γ j).1 := by
          have hnk : nextK.1 = ((segPos ht γ j).1.1 + 1) * t + 0 := rfl
          have : (emb ⟨j.1 + 1, hj1⟩).1 < nextK.1 := not_le.mp hlt
          rw [ht_end]; nlinarith
        exact hnone_mid _ (hstrict j ⟨j.1 + 1, hj1⟩ (Nat.lt_succ_self j.1)) hlt'
          ((segStarts ht γ).orderEmbOfFin_mem (segStarts_card ht γ) _)
      exact le_antisymm hle1 hge1
    have hpos_next : segPos ht γ ⟨j.1 + 1, hj1⟩ =
      (⟨(segPos ht γ j).1.1 + 1, hnext_r_lt⟩, ⟨0, ht⟩) := by
      change (lexStep ht).symm (emb ⟨j.1 + 1, hj1⟩) = _
      rw [hnext_eq, (lexStep ht).symm_apply_apply]
    rw [hpos_next]; exact ⟨rfl, rfl⟩
  · rw [ite_eq_right ht_end]
    have hlt_t : (segEnd ht γ j).1 < t := by have := (segEnd ht γ j).isLt; omega
    let nextK : Fin (q * t) := lexStep ht ((segPos ht γ j).1, ⟨(segEnd ht γ j).1, hlt_t⟩)
    have hnextK_mem : nextK ∈ segStarts ht γ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [(lexStep ht).symm_apply_apply]; exact (segEnd_spec ht γ j).2.1
    have hnextK_gt : emb j < nextK := by
      change (emb j).1 < nextK.1
      have hpos_eq : (emb j).1 = (segPos ht γ j).1.1 * t + (segPos ht γ j).2.1 :=
        (congrArg Fin.val ((lexStep ht).apply_symm_apply (emb j))).symm
      have hnk : nextK.1 = (segPos ht γ j).1.1 * t + (segEnd ht γ j).1 := rfl
      have := (segEnd_spec ht γ j).1; omega
    obtain ⟨idx, hidx⟩ := (segStarts ht γ).orderIsoOfFin (segStarts_card ht γ) |>.surjective
      ⟨nextK, hnextK_mem⟩
    have hidx_eq : emb idx = nextK := congrArg Subtype.val hidx
    have hlt_idx : j < idx := by
      by_contra hge
      exact not_lt_of_ge (emb.monotone (not_lt.mp hge)) (hidx_eq ▸ hnextK_gt)
    have hj1 : j.1 + 1 < M := Nat.lt_of_le_of_lt hlt_idx idx.isLt
    have hnext_eq : emb ⟨j.1 + 1, hj1⟩ = nextK := by
      have hle1 : emb ⟨j.1 + 1, hj1⟩ ≤ nextK := by
        rw [← hidx_eq]; exact emb.monotone (show (⟨j.1 + 1, hj1⟩ : Fin M) ≤ idx from hlt_idx)
      have hge1 : nextK ≤ emb ⟨j.1 + 1, hj1⟩ := by
        by_contra hlt
        have hnk : nextK.1 = (segPos ht γ j).1.1 * t + (segEnd ht γ j).1 := rfl
        have hlt' : (emb ⟨j.1 + 1, hj1⟩).1 < (segPos ht γ j).1.1 * t + (segEnd ht γ j).1 := by
          have : (emb ⟨j.1 + 1, hj1⟩).1 < nextK.1 := not_le.mp hlt; omega
        exact hnone_mid _ (hstrict j ⟨j.1 + 1, hj1⟩ (Nat.lt_succ_self j.1)) hlt'
          ((segStarts ht γ).orderEmbOfFin_mem (segStarts_card ht γ) _)
      exact le_antisymm hle1 hge1
    have hpos_next : segPos ht γ ⟨j.1 + 1, hj1⟩ =
      ((segPos ht γ j).1, ⟨(segEnd ht γ j).1, hlt_t⟩) := by
      change (lexStep ht).symm (emb ⟨j.1 + 1, hj1⟩) = _
      rw [hnext_eq, (lexStep ht).symm_apply_apply]
    refine ⟨hj1, ?_, ?_⟩ <;> rw [hpos_next]

private theorem seg0 {q t M : ℕ} (hq : 1 ≤ q) (ht : 1 ≤ t) (hM1 : 1 ≤ M) (γ : TravM q t M) :
    segPos ht γ ⟨0, hM1⟩ = (⟨0, hq⟩, ⟨0, ht⟩) := by
  classical
  have hE_pos : 1 ≤ q * t := Nat.mul_pos hq ht
  let emb := (segStarts ht γ).orderEmbOfFin (segStarts_card ht γ)
  have h0mem : (⟨0, hE_pos⟩ : Fin (q * t)) ∈ segStarts ht γ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hs0 : (lexStep ht).symm ⟨0, hE_pos⟩ = (⟨0, hq⟩, ⟨0, ht⟩) := by ext <;> simp [lexStep]
    rw [hs0]
    have h0 : γ.1.walk ⟨0, hq⟩ (⟨0, ht⟩ : Fin t).castSucc = 0 := γ.1.starts_root _
    dsimp only; rw [h0]; intro hm; exact (Finset.mem_filter.mp hm).2.1 rfl
  have hemb0 : emb ⟨0, hM1⟩ = ⟨0, hE_pos⟩ := by
    obtain ⟨idx, hidx⟩ := (segStarts ht γ).orderIsoOfFin (segStarts_card ht γ) |>.surjective
      ⟨⟨0, hE_pos⟩, h0mem⟩
    have h1 : emb ⟨0, hM1⟩ ≤ emb idx := emb.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
    have h2 : emb idx = ⟨0, hE_pos⟩ := congrArg Subtype.val hidx
    rw [h2] at h1; exact le_antisymm h1 (Fin.mk_le_mk.mpr (Nat.zero_le _))
  dsimp only [segPos]; rw [hemb0]; ext <;> simp [lexStep]

private theorem sum_len {q t M : ℕ} (hq : 1 ≤ q) (ht : 1 ≤ t) (hM1 : 1 ≤ M) (γ : TravM q t M) :
    ∀ k ≤ M, ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 < k), segLen ht γ j =
      if hlt : k < M then (segPos ht γ ⟨k, hlt⟩).1.1 * t + (segPos ht γ ⟨k, hlt⟩).2.1
      else q * t := by
  classical
  intro k hk
  induction k with
  | zero =>
    simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty]
    rw [dite_eq_left (by omega : 0 < M), seg0 hq ht hM1 γ]; simp
  | succ k ih =>
    have hfilt : Finset.univ.filter (fun j : Fin M ↦ j.1 < k + 1) =
        insert ⟨k, hk⟩ (Finset.univ.filter fun j : Fin M ↦ j.1 < k) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hnot : (⟨k, hk⟩ : Fin M) ∉ Finset.univ.filter (fun j : Fin M ↦ j.1 < k) := by simp
    rw [hfilt, Finset.sum_insert hnot, ih (by omega), dite_eq_left (by omega : k < M)]
    have hn := seg_next ht γ ⟨k, hk⟩
    by_cases ht_end : (segEnd ht γ ⟨k, hk⟩).1 = t
    · rw [ite_eq_left ht_end] at hn
      by_cases hk1 : k + 1 < M
      · rw [dite_eq_left hk1]
        obtain ⟨hr1, hs1⟩ := hn hk1
        dsimp only [segLen]; rw [ht_end, hr1, hs1]
        have := (segEnd_spec ht γ ⟨k, hk⟩).1
        calc t - (segPos ht γ ⟨k, hk⟩).2.1 +
              ((segPos ht γ ⟨k, hk⟩).1.1 * t + (segPos ht γ ⟨k, hk⟩).2.1)
            = (segPos ht γ ⟨k, hk⟩).1.1 * t + t := by omega
          _ = ((segPos ht γ ⟨k, hk⟩).1.1 + 1) * t + 0 := by ring
      · rw [dite_eq_right hk1]
        have hr_last : (segPos ht γ ⟨k, hk⟩).1.1 = q - 1 := by
          by_contra hne
          have hlt_q : (segPos ht γ ⟨k, hk⟩).1.1 + 1 < q := by
            have := (segPos ht γ ⟨k, hk⟩).1.isLt; omega
          let nk : Fin (q * t) := lexStep ht (⟨(segPos ht γ ⟨k, hk⟩).1.1 + 1, hlt_q⟩, ⟨0, ht⟩)
          have hnk_mem : nk ∈ segStarts ht γ := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [(lexStep ht).symm_apply_apply]
            have h0 : γ.1.walk ⟨(segPos ht γ ⟨k, hk⟩).1.1 + 1, hlt_q⟩
                (⟨0, ht⟩ : Fin t).castSucc = 0 := γ.1.starts_root _
            dsimp only; rw [h0]; intro hm; exact (Finset.mem_filter.mp hm).2.1 rfl
          obtain ⟨idx, hidx⟩ := (segStarts ht γ).orderIsoOfFin (segStarts_card ht γ) |>.surjective
            ⟨nk, hnk_mem⟩
          have hidx_eq : (segStarts ht γ).orderEmbOfFin (segStarts_card ht γ) idx = nk :=
            congrArg Subtype.val hidx
          have hgt : (segStarts ht γ).orderEmbOfFin (segStarts_card ht γ) ⟨k, hk⟩ < nk := by
            change ((segStarts ht γ).orderEmbOfFin (segStarts_card ht γ) ⟨k, hk⟩).1 < nk.1
            have hpos_eq : ((segStarts ht γ).orderEmbOfFin (segStarts_card ht γ) ⟨k, hk⟩).1 =
                (segPos ht γ ⟨k, hk⟩).1.1 * t + (segPos ht γ ⟨k, hk⟩).2.1 :=
              (congrArg Fin.val ((lexStep ht).apply_symm_apply _)).symm
            have hnk_v : nk.1 = ((segPos ht γ ⟨k, hk⟩).1.1 + 1) * t + 0 := rfl
            have := (segPos ht γ ⟨k, hk⟩).2.isLt; nlinarith
          have hlt_idx : (⟨k, hk⟩ : Fin M) < idx := by
            by_contra hge
            exact not_lt_of_ge
              (((segStarts ht γ).orderEmbOfFin (segStarts_card ht γ)).monotone (not_lt.mp hge))
              (hidx_eq ▸ hgt)
          have h1 := idx.isLt; have h2 : k < idx.1 := hlt_idx; omega
        dsimp only [segLen]; rw [ht_end]
        have := (segEnd_spec ht γ ⟨k, hk⟩).1
        calc t - (segPos ht γ ⟨k, hk⟩).2.1 +
              ((segPos ht γ ⟨k, hk⟩).1.1 * t + (segPos ht γ ⟨k, hk⟩).2.1)
            = (segPos ht γ ⟨k, hk⟩).1.1 * t + t := by omega
          _ = ((segPos ht γ ⟨k, hk⟩).1.1 + 1) * t := by ring
          _ = q * t := by rw [hr_last, Nat.sub_add_cancel hq]
    · rw [ite_eq_right ht_end] at hn
      obtain ⟨hk1, hr1, hs1⟩ := hn
      rw [dite_eq_left hk1, hr1, hs1]
      dsimp only [segLen]; have := (segEnd_spec ht γ ⟨k, hk⟩).1; omega

private def keptVerts {q t M : ℕ} (γ : TravM q t M) : List (Fin γ.1.V) :=
  (List.finRange γ.1.V).filter fun v ↦ v ∉ γ.1.passVerts

private theorem keptVerts_idxOf_zero {q t M : ℕ} (γ : TravM q t M) :
    (keptVerts γ).idxOf (0 : Fin γ.1.V) = 0 := by
  classical
  have hne0 : (0 : Fin γ.1.V) ∉ γ.1.passVerts := fun hm ↦ (Finset.mem_filter.mp hm).2.1 rfl
  have hhead : keptVerts γ = 0 :: (((List.finRange γ.1.numNonRoot.1).map
      Fin.succ).filter fun v ↦ v ∉ γ.1.passVerts) := by
    dsimp only [keptVerts, CanonicalTraversal.V_eq]
    rw [List.finRange_succ, List.filter_cons]; simp [hne0]
  rw [hhead, List.idxOf_cons_self]

private theorem keptVerts_length_le {q t M : ℕ} (ht : 1 ≤ t) (γ : TravM q t M) :
    (keptVerts γ).length ≤ M + 1 := by
  classical
  have hlen_eq : (keptVerts γ).length = (Finset.univ \ γ.1.passVerts).card := by
    have hnd : (keptVerts γ).Nodup := (List.nodup_finRange γ.1.V).filter _
    rw [← List.toFinset_card_of_nodup hnd]; congr 1; ext v; simp [keptVerts]
  rw [hlen_eq]
  have hsub : Finset.univ \ γ.1.passVerts ⊆
      insert (0 : Fin γ.1.V) (Finset.univ.image fun j : Fin M ↦
        γ.1.walk (segPos ht γ j).1 (segEnd ht γ j)) := by
    intro v hv
    by_cases hv0 : v = 0
    · subst hv0; exact Finset.mem_insert_self 0 _
    · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ?_)
      obtain ⟨heven, hnb, hlf⟩ := (Finset.mem_filter.mp γ.2.1).2
      have hin := inDeg_ge_two γ.1 heven hnb hlf hv0
      obtain ⟨⟨r, s⟩, hrs⟩ := Finset.card_pos.mp (by omega : 0 < γ.1.inDeg v)
      have hv_at : γ.1.walk r s.succ = v := (Finset.mem_filter.mp hrs).2
      have hv_notP : v ∉ γ.1.passVerts := (Finset.mem_sdiff.mp hv).2
      let Q : ℕ → Prop := fun d ↦ d ≤ s.1 ∧ γ.1.walk r ⟨s.1 - d, by omega⟩ ∉ γ.1.passVerts
      have hQ : ∃ d, Q d := ⟨s.1, le_rfl, by
        have hz : (⟨s.1 - s.1, by omega⟩ : Fin (t + 1)) = 0 := Fin.ext (by simp)
        rw [hz, γ.1.starts_root r]; intro hm; exact (Finset.mem_filter.mp hm).2.1 rfl⟩
      let d := Nat.find hQ
      have hd := Nat.find_spec hQ
      let s₀ : Fin t := ⟨s.1 - d, by omega⟩
      have hs₀_mem : lexStep ht (r, s₀) ∈ segStarts ht γ := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [(lexStep ht).symm_apply_apply]; exact hd.2
      obtain ⟨j, hj⟩ := (segStarts ht γ).orderIsoOfFin (segStarts_card ht γ) |>.surjective
        ⟨lexStep ht (r, s₀), hs₀_mem⟩
      have hj_pos : segPos ht γ j = (r, s₀) := by
        change (lexStep ht).symm ((segStarts ht γ).orderIsoOfFin (segStarts_card ht γ) j).1 =
          (r, s₀)
        rw [hj, (lexStep ht).symm_apply_apply]
      refine ⟨j, Finset.mem_univ j, ?_⟩
      have hsp := segEnd_spec ht γ j; rw [hj_pos] at hsp
      have hse_eq : segEnd ht γ j = s.succ := by
        have hle : (segEnd ht γ j).1 ≤ s.1 + 1 := by
          by_contra hgt
          exact hv_notP (hv_at ▸ hsp.2.2 (s.1 + 1) (by dsimp only [s₀]; omega) (by omega))
        have hge : s.1 + 1 ≤ (segEnd ht γ j).1 := by
          by_contra hlt
          have hstep_d : s.1 - (segEnd ht γ j).1 < d := by dsimp only [s₀] at hsp; omega
          have hQ' : Q (s.1 - (segEnd ht γ j).1) := ⟨by omega, by
            have hidx : (⟨s.1 - (s.1 - (segEnd ht γ j).1), by omega⟩ : Fin (t + 1)) =
                segEnd ht γ j := Fin.ext (by dsimp only; omega)
            rw [hidx]; exact hsp.2.1⟩
          exact Nat.find_min hQ hstep_d hQ'
        exact Fin.ext (le_antisymm hle hge)
      rw [hj_pos, hse_eq, hv_at]
  calc (Finset.univ \ γ.1.passVerts).card
      ≤ (insert (0 : Fin γ.1.V) (Finset.univ.image fun j : Fin M ↦
          γ.1.walk (segPos ht γ j).1 (segEnd ht γ j))).card := Finset.card_le_card hsub
    _ ≤ 1 + (Finset.univ.image fun j : Fin M ↦
          γ.1.walk (segPos ht γ j).1 (segEnd ht γ j)).card := by
        have := Finset.card_insert_le (0 : Fin γ.1.V)
          (Finset.univ.image fun j : Fin M ↦ γ.1.walk (segPos ht γ j).1 (segEnd ht γ j)); omega
    _ ≤ 1 + M := by
        have : (Finset.univ.image fun j : Fin M ↦
            γ.1.walk (segPos ht γ j).1 (segEnd ht γ j)).card ≤ M :=
          Finset.card_image_le.trans (by simp)
        omega
    _ = M + 1 := by omega

private theorem exists_partner {q t M : ℕ} (ht : 1 ≤ t) (γ : TravM q t M) (j : Fin M)
    (hlen : 2 ≤ segLen ht γ j) :
    ∃ (j' : Fin M) (isRev : Bool), j' ≠ j ∧ segLen ht γ j' = segLen ht γ j ∧
      ∀ a : ℕ, (ha : a ≤ segLen ht γ j) → (ha' : a ≤ segLen ht γ j') →
        γ.1.walk (segPos ht γ j').1
          ⟨if isRev then (segEnd ht γ j').1 - a else (segPos ht γ j').2.1 + a, by
            have h1 := (segEnd ht γ j').isLt; have h2 := (segEnd_spec ht γ j').1
            dsimp only [segLen] at ha'; split_ifs <;> omega⟩ =
        γ.1.walk (segPos ht γ j).1 ⟨(segPos ht γ j).2.1 + a, by
          have := (segEnd ht γ j).isLt; dsimp only [segLen] at ha; omega⟩ := by
  classical
  have hsp := segEnd_spec ht γ j
  obtain ⟨r', s₀', s₁', isRev, hne', hlen', hstart', hend', hint', hmatch⟩ :=
    segment_unique_partner γ.2.1 (segPos ht γ j).1 (segPos ht γ j).2 (segEnd ht γ j)
      (by dsimp only [segLen] at hlen; omega) (segPos_start ht γ j) hsp.2.1 hsp.2.2
  have hm' : lexStep ht (r', s₀') ∈ segStarts ht γ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [(lexStep ht).symm_apply_apply]; exact hstart'
  obtain ⟨j', hj'⟩ := (segStarts ht γ).orderIsoOfFin (segStarts_card ht γ) |>.surjective
    ⟨lexStep ht (r', s₀'), hm'⟩
  have hj'_pos : segPos ht γ j' = (r', s₀') := by
    change (lexStep ht).symm ((segStarts ht γ).orderIsoOfFin (segStarts_card ht γ) j').1 = (r', s₀')
    rw [hj', (lexStep ht).symm_apply_apply]
  have hj'_end : segEnd ht γ j' = s₁' := by
    have hsp' := segEnd_spec ht γ j'; rw [hj'_pos] at hsp'; dsimp only at hsp'
    refine Fin.ext (le_antisymm ?_ ?_)
    · by_contra hgt
      exact hend' (hsp'.2.2 s₁'.1 (by dsimp only [segLen] at hlen; omega) (by omega))
    · by_contra hlt
      exact hsp'.2.1 (hint' (segEnd ht γ j').1 hsp'.1 (by omega))
  refine ⟨j', isRev, fun h ↦ hne' (by rw [← hj'_pos, h]),
    by dsimp only [segLen]; rw [hj'_pos, hj'_end]; exact hlen', fun a ha _ha' ↦ ?_⟩
  have h1 := hmatch a ha
  have h2 : γ.1.walk (segPos ht γ j').1
      ⟨if isRev then (segEnd ht γ j').1 - a else (segPos ht γ j').2.1 + a, by
        have h1' := (segEnd ht γ j').isLt; have h2' := (segEnd_spec ht γ j').1
        dsimp only [segLen] at _ha'; split_ifs <;> omega⟩ =
      γ.1.walk r' ⟨if isRev then s₁'.1 - a else s₀'.1 + a, by
        have h1' := s₁'.isLt; dsimp only [segLen] at ha; split_ifs <;> omega⟩ := by
    congr 1; · rw [hj'_pos]
    · ext; simp [hj'_pos, hj'_end]
  exact h2.trans h1

private def partnerOpt {q t M : ℕ} (ht : 1 ≤ t) (γ : TravM q t M) (j : Fin M) :
    Option (Fin M × Bool) :=
  if h : 2 ≤ segLen ht γ j then
    let j' := Classical.choose (exists_partner ht γ j h)
    let isRev := Classical.choose (Classical.choose_spec (exists_partner ht γ j h))
    if j' < j then some (j', isRev) else none
  else none

private theorem partnerOpt_spec {q t M : ℕ} (ht : 1 ≤ t) (γ : TravM q t M) {j j₀ : Fin M}
    {isRev : Bool} (h2j : 2 ≤ segLen ht γ j) (ho : partnerOpt ht γ j = some (j₀, isRev)) :
    j₀ < j ∧ segLen ht γ j₀ = segLen ht γ j ∧
    ∀ a (ha : a ≤ segLen ht γ j) (ha' : a ≤ segLen ht γ j₀),
      γ.1.walk (segPos ht γ j₀).1
        ⟨if isRev then (segEnd ht γ j₀).1 - a else (segPos ht γ j₀).2.1 + a, by
          have h1 := (segEnd ht γ j₀).isLt; have h2 := (segEnd_spec ht γ j₀).1
          dsimp only [segLen] at ha'; split_ifs <;> omega⟩ =
      γ.1.walk (segPos ht γ j).1 ⟨(segPos ht γ j).2.1 + a, by
        have := (segEnd ht γ j).isLt; dsimp only [segLen] at ha; omega⟩ := by
  dsimp only [partnerOpt] at ho; rw [dite_eq_left h2j] at ho
  split_ifs at ho with hlt
  have hsp := Classical.choose_spec (Classical.choose_spec (exists_partner ht γ j h2j))
  have hj_eq : Classical.choose (exists_partner ht γ j h2j) = j₀ := by
    simpa using congrArg Prod.fst (Option.some.inj ho)
  have hr_eq : Classical.choose (Classical.choose_spec (exists_partner ht γ j h2j)) = isRev := by
    simpa using congrArg Prod.snd (Option.some.inj ho)
  rw [← hj_eq, ← hr_eq]; exact ⟨hlt, hsp.2.1, hsp.2.2⟩

private def skelOf {q t M : ℕ} (ht : 1 ≤ t) (γ : TravM q t M) : Skel M := fun j ↦
  let isLast : Bool := decide ((segEnd ht γ j).1 = t)
  if h : 2 ≤ segLen ht γ j then
    match partnerOpt ht γ j with
    | some (j₀, isRev) =>
      (isLast, 2, ⟨2 * j₀.1 + if isRev then 1 else 0, by have := j₀.isLt; split_ifs <;> omega⟩)
    | none =>
      let endIdx := (keptVerts γ).idxOf (γ.1.walk (segPos ht γ j).1 (segEnd ht γ j))
      (isLast, 1, ⟨endIdx, by
        have hmem : γ.1.walk (segPos ht γ j).1 (segEnd ht γ j) ∈ keptVerts γ := by
          simp only [keptVerts, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
          exact (segEnd_spec ht γ j).2.1
        have hlt := List.idxOf_lt_length_of_mem hmem; have hK := keptVerts_length_le ht γ; omega⟩)
  else
    let endIdx := (keptVerts γ).idxOf (γ.1.walk (segPos ht γ j).1 (segEnd ht γ j))
    (isLast, 0, ⟨endIdx, by
      have hmem : γ.1.walk (segPos ht γ j).1 (segEnd ht γ j) ∈ keptVerts γ := by
        simp only [keptVerts, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        exact (segEnd_spec ht γ j).2.1
      have hlt := List.idxOf_lt_length_of_mem hmem; have hK := keptVerts_length_le ht γ; omega⟩)

private def prefixLen {q t M : ℕ} (ht : 1 ≤ t) (γ : TravM q t M) (j : Fin M) : ℕ :=
  (∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ i.1 ≤ j.1 ∧
    (skelOf ht γ i).2.1 = 1), segLen ht γ i) - 1

private theorem prefixLen_lt {q t M : ℕ} (hq : 1 ≤ q) (ht : 1 ≤ t) (hM1 : 1 ≤ M)
    (γ : TravM q t M) (j : Fin M) (hj1 : (skelOf ht γ j).2.1 = 1) :
    prefixLen ht γ j < q * t := by
  have hsum_le : ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ i.1 ≤ j.1 ∧ (skelOf ht γ i).2.1 = 1),
      segLen ht γ i ≤ q * t := by
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ i.1 ≤ j.1 ∧ (skelOf ht γ i).2.1 = 1),
          segLen ht γ i
        ≤ ∑ i : Fin M, segLen ht γ i :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = q * t := by
          have h := sum_len hq ht hM1 γ M le_rfl
          simp only [lt_self_iff_false, ↓reduceDIte] at h
          have huniv : Finset.univ.filter (fun i : Fin M ↦ i.1 < M) = Finset.univ := by
            ext i; simp
          rwa [huniv] at h
  have hpos : 1 ≤ ∑ i ∈ Finset.univ.filter
      (fun i : Fin M ↦ i.1 ≤ j.1 ∧ (skelOf ht γ i).2.1 = 1), segLen ht γ i :=
    (segLen_pos ht γ j).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hj1⟩))
  dsimp only [prefixLen]; omega

private def lenSet {q t M : ℕ} (hq : 1 ≤ q) (ht : 1 ≤ t) (hM1 : 1 ≤ M) (γ : TravM q t M) :
    Finset (Fin (q * t)) :=
  (Finset.univ.filter fun j : Fin M ↦ (skelOf ht γ j).2.1 = 1).attach.image fun j ↦
    ⟨prefixLen ht γ j.1, prefixLen_lt hq ht hM1 γ j.1 (by
      have hm := j.2; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm; exact hm)⟩

private theorem prefixLen_strict {q t M : ℕ} (ht : 1 ≤ t) (γ : TravM q t M) {j₁ j₂ : Fin M}
    (hj₁ : (skelOf ht γ j₁).2.1 = 1) (hj₂ : (skelOf ht γ j₂).2.1 = 1) (hlt : j₁ < j₂) :
    prefixLen ht γ j₁ < prefixLen ht γ j₂ := by
  let A₁ := Finset.univ.filter (fun i : Fin M ↦ i.1 ≤ j₁.1 ∧ (skelOf ht γ i).2.1 = 1)
  let A₂ := Finset.univ.filter (fun i : Fin M ↦ i.1 ≤ j₂.1 ∧ (skelOf ht γ i).2.1 = 1)
  have hsub : insert j₂ A₁ ⊆ A₂ := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi1
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hj₂⟩
    · obtain ⟨hi_le, hi_1⟩ := (Finset.mem_filter.mp hi1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hi_1⟩
  have hnot : j₂ ∉ A₁ := fun h ↦ by have := (Finset.mem_filter.mp h).2.1; omega
  have hsum_lt : (∑ i ∈ A₁, segLen ht γ i) + segLen ht γ j₂ ≤ ∑ i ∈ A₂, segLen ht γ i := by
    rw [add_comm, ← Finset.sum_insert hnot]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
  have hpos1 : 1 ≤ ∑ i ∈ A₁, segLen ht γ i :=
    (segLen_pos ht γ j₁).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hj₁⟩))
  have hpos2 := segLen_pos ht γ j₂
  dsimp only [prefixLen, A₁, A₂] at hsum_lt hpos1 ⊢; omega

private theorem lenSet_card {q t M : ℕ} (hq : 1 ≤ q) (ht : 1 ≤ t) (hM1 : 1 ≤ M) (γ : TravM q t M) :
    (lenSet hq ht hM1 γ).card = pCount (skelOf ht γ) := by
  dsimp only [lenSet, pCount]
  rw [Finset.card_image_of_injective, Finset.card_attach]
  intro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ heq
  have hv : prefixLen ht γ j₁ = prefixLen ht γ j₂ := congrArg Fin.val heq
  by_contra hne
  have hne' : j₁ ≠ j₂ := fun h ↦ hne (Subtype.ext h)
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · exact absurd hv (ne_of_lt (prefixLen_strict ht γ (Finset.mem_filter.mp hj₁).2
      (Finset.mem_filter.mp hj₂).2 hlt))
  · exact absurd hv.symm (ne_of_lt (prefixLen_strict ht γ (Finset.mem_filter.mp hj₂).2
      (Finset.mem_filter.mp hj₁).2 hgt))

private def encTrav {q t M : ℕ} (hq : 1 ≤ q) (ht : 1 ≤ t) (hM1 : 1 ≤ M) (γ : TravM q t M) :
    Code q t M :=
  ⟨skelOf ht γ, ⟨lenSet hq ht hM1 γ, lenSet_card hq ht hM1 γ⟩⟩

/-! ### Injectivity of the Compression Encoding -/

private theorem pref_eq_of_enc_eq {q t M : ℕ} (hq : 1 ≤ q) (ht : 1 ≤ t) (hM1 : 1 ≤ M)
    {γ₁ γ₂ : TravM q t M} (hskel : skelOf ht γ₁ = skelOf ht γ₂)
    (hset : lenSet hq ht hM1 γ₁ = lenSet hq ht hM1 γ₂) :
    ∀ j : Fin M, (skelOf ht γ₁ j).2.1 = 1 → prefixLen ht γ₁ j = prefixLen ht γ₂ j := by
  let J1 := Finset.univ.filter fun j : Fin M ↦ (skelOf ht γ₁ j).2.1 = 1
  have hJ1_eq : Finset.univ.filter (fun j : Fin M ↦ (skelOf ht γ₂ j).2.1 = 1) = J1 := by
    rw [← hskel]
  have hmon : ∀ (γ : TravM q t M)
      (hJ : Finset.univ.filter (fun j : Fin M ↦ (skelOf ht γ j).2.1 = 1) = J1)
      (k : Fin J1.card),
      (⟨prefixLen ht γ ((J1.orderEmbOfFin rfl) k),
        prefixLen_lt hq ht hM1 γ _ (by
          have hm := (Finset.ext_iff.mp hJ _).mpr (J1.orderEmbOfFin_mem rfl k)
          exact (Finset.mem_filter.mp hm).2)⟩ : Fin (q * t)) =
      (lenSet hq ht hM1 γ).orderEmbOfFin
        (by rw [lenSet_card]; dsimp only [pCount]; rw [hJ]) k := by
    intro γ hJ
    have hmem_of : ∀ k : Fin J1.card, (skelOf ht γ ((J1.orderEmbOfFin rfl) k)).2.1 = 1 :=
      fun k ↦ (Finset.mem_filter.mp ((Finset.ext_iff.mp hJ _).mpr
        (J1.orderEmbOfFin_mem rfl k))).2
    let f : Fin J1.card ↪o Fin (q * t) :=
      OrderEmbedding.ofStrictMono
        (fun k ↦ ⟨prefixLen ht γ ((J1.orderEmbOfFin rfl) k),
          prefixLen_lt hq ht hM1 γ _ (hmem_of k)⟩)
        (fun a b hab ↦ prefixLen_strict ht γ (hmem_of a) (hmem_of b)
          ((J1.orderEmbOfFin rfl).strictMono hab))
    have hrange : ∀ a : Fin J1.card, f a ∈ lenSet hq ht hM1 γ := fun a ↦ by
      simp only [lenSet, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨(J1.orderEmbOfFin rfl) a,
        (Finset.ext_iff.mp hJ _).mpr (J1.orderEmbOfFin_mem rfl a), rfl⟩
    intro k
    have heq := Finset.orderEmbOfFin_unique (s := lenSet hq ht hM1 γ)
      (by rw [lenSet_card]; dsimp only [pCount]; rw [hJ]) hrange f.strictMono
    exact congrFun heq k
  have hord_eq : ∀ (A B : Finset (Fin (q * t))) (hAB : A = B)
      (hA : A.card = J1.card) (hB : B.card = J1.card) (k : Fin J1.card),
      A.orderEmbOfFin hA k = B.orderEmbOfFin hB k := by
    rintro A _ rfl hA hB k; rfl
  intro j hj1
  have hj : j ∈ J1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1⟩
  obtain ⟨k, hk⟩ := (J1.orderIsoOfFin rfl).surjective ⟨j, hj⟩
  have hkj : (J1.orderEmbOfFin rfl) k = j := congrArg Subtype.val hk
  have h1v : prefixLen ht γ₁ ((J1.orderEmbOfFin rfl) k) =
      ((lenSet hq ht hM1 γ₁).orderEmbOfFin (lenSet_card hq ht hM1 γ₁) k).1 :=
    congrArg Fin.val (hmon γ₁ rfl k)
  have h2v : prefixLen ht γ₂ ((J1.orderEmbOfFin rfl) k) =
      ((lenSet hq ht hM1 γ₂).orderEmbOfFin
        (by rw [lenSet_card]; dsimp only [pCount]; rw [hJ1_eq]) k).1 :=
    congrArg Fin.val (hmon γ₂ hJ1_eq k)
  rw [hkj] at h1v h2v
  have h3 := hord_eq (lenSet hq ht hM1 γ₁) (lenSet hq ht hM1 γ₂) hset
    (lenSet_card hq ht hM1 γ₁) (by rw [lenSet_card]; dsimp only [pCount]; rw [hJ1_eq]) k
  exact h1v.trans ((congrArg Fin.val h3).trans h2v.symm)

private theorem segLen_eq_of_enc_eq {q t M : ℕ} (hq : 1 ≤ q) (ht : 1 ≤ t) (hM1 : 1 ≤ M)
    {γ₁ γ₂ : TravM q t M} (hskel : skelOf ht γ₁ = skelOf ht γ₂)
    (hset : lenSet hq ht hM1 γ₁ = lenSet hq ht hM1 γ₂) :
    ∀ j : Fin M, segLen ht γ₁ j = segLen ht γ₂ j := by
  let J1 := Finset.univ.filter fun j : Fin M ↦ (skelOf ht γ₁ j).2.1 = 1
  have hJ1_eq : Finset.univ.filter (fun j : Fin M ↦ (skelOf ht γ₂ j).2.1 = 1) = J1 := by
    rw [← hskel]
  have hpref_eq := pref_eq_of_enc_eq hq ht hM1 hskel hset
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have hsk_j := congrFun hskel j
    have hkind_eq : (skelOf ht γ₁ j).2.1 = (skelOf ht γ₂ j).2.1 := congrArg (fun x ↦ x.2.1) hsk_j
    by_cases hk0 : (skelOf ht γ₁ j).2.1 = 0
    · have h1 : segLen ht γ₁ j = 1 := by
        have hpos := segLen_pos ht γ₁ j
        by_contra hne
        have h2 : 2 ≤ segLen ht γ₁ j := by omega
        dsimp only [skelOf] at hk0; rw [dite_eq_left h2] at hk0
        cases hpo : partnerOpt ht γ₁ j with
        | none => rw [hpo] at hk0; simp at hk0
        | some _ => rw [hpo] at hk0; simp at hk0
      have h2 : segLen ht γ₂ j = 1 := by
        rw [hk0] at hkind_eq
        have hpos := segLen_pos ht γ₂ j
        by_contra hne
        have h2' : 2 ≤ segLen ht γ₂ j := by omega
        dsimp only [skelOf] at hkind_eq; rw [dite_eq_left h2'] at hkind_eq
        cases hpo : partnerOpt ht γ₂ j with
        | none => rw [hpo] at hkind_eq; simp at hkind_eq
        | some _ => rw [hpo] at hkind_eq; simp at hkind_eq
      omega
    · by_cases hk1 : (skelOf ht γ₁ j).2.1 = 1
      · have hj_mem : j ∈ J1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩
        let prev := J1.filter fun i ↦ i.1 < j.1
        have hsplit_sum : ∀ (γ : TravM q t M) (hJ : Finset.univ.filter
            (fun i : Fin M ↦ (skelOf ht γ i).2.1 = 1) = J1),
            ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ i.1 ≤ j.1 ∧ (skelOf ht γ i).2.1 = 1),
              segLen ht γ i =
            segLen ht γ j + ∑ i ∈ prev, segLen ht γ i := by
          intro γ hJ
          have heq_f : Finset.univ.filter (fun i : Fin M ↦ i.1 ≤ j.1 ∧ (skelOf ht γ i).2.1 = 1) =
              insert j prev := by
            ext i
            have hi_iff : (skelOf ht γ i).2.1 = 1 ↔ i ∈ J1 := by rw [← hJ]; simp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, prev]
            rw [hi_iff]
            constructor
            · rintro ⟨hle, hm⟩
              rcases eq_or_lt_of_le hle with heq | hlt
              · exact Or.inl (Fin.ext heq)
              · exact Or.inr ⟨hm, hlt⟩
            · rintro (rfl | ⟨hm, hlt⟩)
              · exact ⟨le_rfl, hj_mem⟩
              · exact ⟨le_of_lt hlt, hm⟩
          rw [heq_f, Finset.sum_insert (by simp [prev])]
        have hsp1 := hsplit_sum γ₁ rfl
        have hsp2 := hsplit_sum γ₂ hJ1_eq
        have hsum_prev : ∑ i ∈ prev, segLen ht γ₁ i = ∑ i ∈ prev, segLen ht γ₂ i :=
          Finset.sum_congr rfl fun i hi ↦ ih i (Finset.mem_filter.mp hi).2
        have hp12 := hpref_eq j hk1
        have hpos1 := segLen_pos ht γ₁ j; have hpos2 := segLen_pos ht γ₂ j
        dsimp only [prefixLen] at hp12; omega
      · have h2_1 : 2 ≤ segLen ht γ₁ j := by
          by_contra hlt; dsimp only [skelOf] at hk0
          rw [dite_eq_right hlt] at hk0; exact hk0 rfl
        have h2_2 : 2 ≤ segLen ht γ₂ j := by
          by_contra hlt; dsimp only [skelOf] at hkind_eq; rw [dite_eq_right hlt] at hkind_eq
          exact hk0 hkind_eq
        have hopt1 : ∃ j₀ isRev, partnerOpt ht γ₁ j = some (j₀, isRev) := by
          dsimp only [skelOf] at hk1; rw [dite_eq_left h2_1] at hk1
          cases h : partnerOpt ht γ₁ j with
          | none => rw [h] at hk1; exact absurd rfl hk1
          | some p => exact ⟨p.1, p.2, rfl⟩
        have hopt2 : ∃ j₀ isRev, partnerOpt ht γ₂ j = some (j₀, isRev) := by
          rw [hkind_eq] at hk1; dsimp only [skelOf] at hk1; rw [dite_eq_left h2_2] at hk1
          cases h : partnerOpt ht γ₂ j with
          | none => rw [h] at hk1; exact absurd rfl hk1
          | some p => exact ⟨p.1, p.2, rfl⟩
        obtain ⟨j₁, r₁, ho1⟩ := hopt1
        obtain ⟨j₂, r₂, ho2⟩ := hopt2
        have hpay : (2 * j₁.1 + if r₁ then 1 else 0) = 2 * j₂.1 + if r₂ then 1 else 0 := by
          have h3 := congrArg (fun x ↦ x.2.2.1) hsk_j
          dsimp only [skelOf] at h3
          rw [dite_eq_left h2_1, dite_eq_left h2_2, ho1, ho2] at h3; exact h3
        have hj12 : j₁ = j₂ := Fin.ext (by cases r₁ <;> cases r₂ <;> simp at hpay <;> omega)
        subst hj12
        obtain ⟨hlt, hl1, _⟩ := partnerOpt_spec ht γ₁ h2_1 ho1
        obtain ⟨_, hl2, _⟩ := partnerOpt_spec ht γ₂ h2_2 ho2
        rw [← hl1, ← hl2]; exact ih j₁ hlt

private theorem segPos_end_eq_of_enc_eq {q t M : ℕ} (hq : 1 ≤ q) (ht : 1 ≤ t) (hM1 : 1 ≤ M)
    {γ₁ γ₂ : TravM q t M} (hlen_eq : ∀ j : Fin M, segLen ht γ₁ j = segLen ht γ₂ j) :
    (∀ j : Fin M, segPos ht γ₁ j = segPos ht γ₂ j) ∧
    (∀ j : Fin M, segEnd ht γ₁ j = segEnd ht γ₂ j) := by
  have hpos_eq : ∀ j : Fin M, segPos ht γ₁ j = segPos ht γ₂ j := fun j ↦ by
    have h1 := sum_len hq ht hM1 γ₁ j.1 (le_of_lt j.isLt)
    have h2 := sum_len hq ht hM1 γ₂ j.1 (le_of_lt j.isLt)
    rw [dite_eq_left j.isLt] at h1 h2
    have hsum_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ i.1 < j.1), segLen ht γ₁ i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ i.1 < j.1), segLen ht γ₂ i :=
      Finset.sum_congr rfl fun i _ ↦ hlen_eq i
    have hlex_eq : (segPos ht γ₁ j).1.1 * t + (segPos ht γ₁ j).2.1 =
        (segPos ht γ₂ j).1.1 * t + (segPos ht γ₂ j).2.1 := h1.symm.trans (hsum_eq.trans h2)
    exact (lexStep ht).injective (Fin.ext hlex_eq)
  have hend_eq : ∀ j : Fin M, segEnd ht γ₁ j = segEnd ht γ₂ j := fun j ↦ by
    have h1 := hlen_eq j
    have h2 := congrArg (fun p ↦ p.2.1) (hpos_eq j)
    have hlt1 := (segEnd_spec ht γ₁ j).1; have hlt2 := (segEnd_spec ht γ₂ j).1
    dsimp only [segLen] at h1; exact Fin.ext (by omega)
  exact ⟨hpos_eq, hend_eq⟩

private theorem kIdx_end_eq_of_enc_eq {q t M : ℕ} (hq : 1 ≤ q) (ht : 1 ≤ t) (hM1 : 1 ≤ M)
    {γ₁ γ₂ : TravM q t M} (hskel : skelOf ht γ₁ = skelOf ht γ₂)
    (hlen_eq : ∀ j : Fin M, segLen ht γ₁ j = segLen ht γ₂ j)
    (hpos_eq : ∀ j : Fin M, segPos ht γ₁ j = segPos ht γ₂ j) :
    ∀ j : Fin M,
      (keptVerts γ₁).idxOf (γ₁.1.walk (segPos ht γ₁ j).1 (segEnd ht γ₁ j)) =
      (keptVerts γ₂).idxOf (γ₂.1.walk (segPos ht γ₂ j).1 (segEnd ht γ₂ j)) := by
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have hsk_j := congrFun hskel j
    have hkind_eq : (skelOf ht γ₁ j).2.1 = (skelOf ht γ₂ j).2.1 := congrArg (fun x ↦ x.2.1) hsk_j
    have hpay_eq : (skelOf ht γ₁ j).2.2.1 = (skelOf ht γ₂ j).2.2.1 :=
      congrArg (fun x ↦ x.2.2.1) hsk_j
    by_cases h2 : 2 ≤ segLen ht γ₁ j
    · have h2' : 2 ≤ segLen ht γ₂ j := hlen_eq j ▸ h2
      by_cases hk1 : (skelOf ht γ₁ j).2.1 = 1
      · have hk1' : (skelOf ht γ₂ j).2.1 = 1 := hkind_eq.symm.trans hk1
        have ho1 : partnerOpt ht γ₁ j = none := by
          dsimp only [skelOf] at hk1; rw [dite_eq_left h2] at hk1
          cases h : partnerOpt ht γ₁ j with
          | none => rfl | some p => rw [h] at hk1; simp at hk1
        have ho2 : partnerOpt ht γ₂ j = none := by
          dsimp only [skelOf] at hk1'; rw [dite_eq_left h2'] at hk1'
          cases h : partnerOpt ht γ₂ j with
          | none => rfl | some p => rw [h] at hk1'; simp at hk1'
        dsimp only [skelOf] at hpay_eq
        rw [dite_eq_left h2, dite_eq_left h2', ho1, ho2] at hpay_eq; exact hpay_eq
      · have hopt : ∀ (γ : TravM q t M) (h2g : 2 ≤ segLen ht γ j) (hk : (skelOf ht γ j).2.1 ≠ 1),
            ∃ j₀ isRev, partnerOpt ht γ j = some (j₀, isRev) := by
          intro γ h2g hk; dsimp only [skelOf] at hk; rw [dite_eq_left h2g] at hk
          cases h : partnerOpt ht γ j with
          | none => rw [h] at hk; exact absurd rfl hk
          | some p => exact ⟨p.1, p.2, rfl⟩
        obtain ⟨j₁, r₁, ho1⟩ := hopt γ₁ h2 hk1
        obtain ⟨j₂, r₂, ho2⟩ := hopt γ₂ h2' (hkind_eq ▸ hk1)
        dsimp only [skelOf] at hpay_eq
        rw [dite_eq_left h2, dite_eq_left h2', ho1, ho2] at hpay_eq
        have hj12 : j₁ = j₂ := Fin.ext (by cases r₁ <;> cases r₂ <;> simp at hpay_eq <;> omega)
        have hr12 : r₁ = r₂ := by cases r₁ <;> cases r₂ <;> simp at hpay_eq ⊢ <;> omega
        subst hj12; subst hr12
        have hmatch_end : ∀ (γ : TravM q t M) (h2g : 2 ≤ segLen ht γ j)
            (ho : partnerOpt ht γ j = some (j₁, r₁)),
            j₁ < j ∧
            (if r₁ then γ.1.walk (segPos ht γ j).1 (segEnd ht γ j) =
              γ.1.walk (segPos ht γ j₁).1 (segPos ht γ j₁).2.castSucc
             else γ.1.walk (segPos ht γ j).1 (segEnd ht γ j) =
               γ.1.walk (segPos ht γ j₁).1 (segEnd ht γ j₁)) := by
          intro γ h2g ho
          obtain ⟨hlt, hl, hm⟩ := partnerOpt_spec ht γ h2g ho
          refine ⟨hlt, ?_⟩
          have hlast := hm (segLen ht γ j) le_rfl (le_of_eq hl.symm)
          have he1 : (⟨(segPos ht γ j).2.1 + segLen ht γ j, by
              have := (segEnd ht γ j).isLt; dsimp only [segLen]; omega⟩ : Fin (t + 1)) =
              segEnd ht γ j := Fin.ext (by
                dsimp only [segLen]; have := (segEnd_spec ht γ j).1; omega)
          rw [he1] at hlast
          cases r₁
          · simp only [Bool.false_eq_true, ↓reduceIte] at hlast ⊢
            have he2 : (⟨(segPos ht γ j₁).2.1 + segLen ht γ j, by
                have := (segEnd ht γ j₁).isLt; dsimp only [segLen] at hl ⊢; omega⟩ : Fin (t + 1)) =
                segEnd ht γ j₁ := Fin.ext (by
                  have h2 := (segEnd_spec ht γ j₁).1; dsimp only [segLen] at hl ⊢; omega)
            rw [he2] at hlast; exact hlast.symm
          · simp only [↓reduceIte] at hlast ⊢
            have he2 : (⟨(segEnd ht γ j₁).1 - segLen ht γ j, by omega⟩ : Fin (t + 1)) =
                (segPos ht γ j₁).2.castSucc := Fin.ext (by
                  have h2 := (segEnd_spec ht γ j₁).1
                  simp only [Fin.val_castSucc]; dsimp only [segLen] at hl ⊢; omega)
            rw [he2] at hlast; exact hlast.symm
        obtain ⟨hlt, hm1⟩ := hmatch_end γ₁ h2 ho1
        obtain ⟨_, hm2⟩ := hmatch_end γ₂ h2' ho2
        cases r₁
        · simp only [Bool.false_eq_true, ↓reduceIte] at hm1 hm2
          rw [hm1, hm2]; exact ih j₁ hlt
        · simp only [↓reduceIte] at hm1 hm2
          rw [hm1, hm2]
          by_cases hz : (segPos ht γ₁ j₁).2.1 = 0
          · have hz2 : (segPos ht γ₂ j₁).2.1 = 0 := by rw [← hpos_eq j₁]; exact hz
            have h01 : γ₁.1.walk (segPos ht γ₁ j₁).1 (segPos ht γ₁ j₁).2.castSucc = 0 := by
              have : (segPos ht γ₁ j₁).2.castSucc = 0 := Fin.ext hz
              rw [this, γ₁.1.starts_root]
            have h02 : γ₂.1.walk (segPos ht γ₂ j₁).1 (segPos ht γ₂ j₁).2.castSucc = 0 := by
              have : (segPos ht γ₂ j₁).2.castSucc = 0 := Fin.ext hz2
              rw [this, γ₂.1.starts_root]
            rw [h01, h02, keptVerts_idxOf_zero γ₁, keptVerts_idxOf_zero γ₂]
          · have hj1_pos : 0 < j₁.1 := by
              by_contra h0
              have h0' : j₁ = ⟨0, hM1⟩ := Fin.ext (by dsimp only; omega)
              rw [h0', seg0 hq ht hM1 γ₁] at hz; exact hz rfl
            let jprev : Fin M := ⟨j₁.1 - 1, by omega⟩
            have hprev_eq : ∀ γ : TravM q t M, (segPos ht γ j₁).2.1 ≠ 0 →
                γ.1.walk (segPos ht γ j₁).1 (segPos ht γ j₁).2.castSucc =
                γ.1.walk (segPos ht γ jprev).1 (segEnd ht γ jprev) := fun γ hnz ↦ by
              have hn := seg_next ht γ jprev
              by_cases hte : (segEnd ht γ jprev).1 = t
              · rw [ite_eq_left hte] at hn
                have h0 := (hn (by dsimp only [jprev]; omega)).2
                have hj1_eq : (⟨jprev.1 + 1, by dsimp only [jprev]; omega⟩ : Fin M) = j₁ :=
                  Fin.ext (by dsimp only [jprev]; omega)
                rw [hj1_eq] at h0; exact absurd h0 hnz
              · rw [ite_eq_right hte] at hn
                obtain ⟨hj1', hr', hs'⟩ := hn
                have hj1_eq : (⟨jprev.1 + 1, hj1'⟩ : Fin M) = j₁ :=
                  Fin.ext (by dsimp only [jprev]; omega)
                rw [hj1_eq] at hr' hs'; rw [hr']; congr 1; exact Fin.ext hs'
            rw [hprev_eq γ₁ hz, hprev_eq γ₂ (by rw [← hpos_eq j₁]; exact hz)]
            exact ih jprev (by
              change jprev.1 < j.1; have : j₁.1 < j.1 := hlt; dsimp only [jprev]; omega)
    · have h2' : ¬ 2 ≤ segLen ht γ₂ j := hlen_eq j ▸ h2
      dsimp only [skelOf] at hpay_eq
      rw [dite_eq_right h2, dite_eq_right h2'] at hpay_eq; exact hpay_eq

private theorem loc_passVert {q t M : ℕ} (ht : 1 ≤ t) (γ : TravM q t M)
    (r : Fin q) (s : Fin (t + 1)) (hmem : γ.1.walk r s ∈ γ.1.passVerts) :
    ∃ j : Fin M, (segPos ht γ j).1 = r ∧ (segPos ht γ j).2.1 < s.1 ∧ s.1 < (segEnd ht γ j).1 := by
  classical
  have hs_ne0 : s.1 ≠ 0 := fun h0 ↦ by
    have : s = 0 := Fin.ext h0; rw [this, γ.1.starts_root r] at hmem
    exact (Finset.mem_filter.mp hmem).2.1 rfl
  let Q : ℕ → Prop := fun d ↦ d ≤ s.1 ∧ γ.1.walk r ⟨s.1 - d, by omega⟩ ∉ γ.1.passVerts
  have hQ : ∃ d, Q d := ⟨s.1, le_rfl, by
    have hz : (⟨s.1 - s.1, by omega⟩ : Fin (t + 1)) = 0 := Fin.ext (by simp)
    rw [hz, γ.1.starts_root r]; intro hm; exact (Finset.mem_filter.mp hm).2.1 rfl⟩
  let d := Nat.find hQ
  have hd := Nat.find_spec hQ
  have hd_pos : 0 < d := by
    by_contra h0; have hd0 : d = 0 := by omega
    have h1 := hd.2
    have hidx : (⟨s.1 - d, by omega⟩ : Fin (t + 1)) = s := Fin.ext (by dsimp only; omega)
    rw [hidx] at h1; exact h1 hmem
  let s₀ : Fin t := ⟨s.1 - d, by have := s.isLt; omega⟩
  have hs₀_mem : lexStep ht (r, s₀) ∈ segStarts ht γ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [(lexStep ht).symm_apply_apply]; exact hd.2
  obtain ⟨j, hj⟩ := (segStarts ht γ).orderIsoOfFin (segStarts_card ht γ) |>.surjective
    ⟨lexStep ht (r, s₀), hs₀_mem⟩
  have hj_pos : segPos ht γ j = (r, s₀) := by
    change (lexStep ht).symm ((segStarts ht γ).orderIsoOfFin (segStarts_card ht γ) j).1 = (r, s₀)
    rw [hj, (lexStep ht).symm_apply_apply]
  refine ⟨j, congrArg Prod.fst hj_pos, by rw [hj_pos]; dsimp only [s₀]; omega, ?_⟩
  by_contra hge
  have hsp := segEnd_spec ht γ j; rw [hj_pos] at hsp
  have hlt_d : s.1 - (segEnd ht γ j).1 < d := by dsimp only [s₀] at hsp; omega
  have hQ' : Q (s.1 - (segEnd ht γ j).1) := ⟨by omega, by
    have hidx : (⟨s.1 - (s.1 - (segEnd ht γ j).1), by omega⟩ : Fin (t + 1)) = segEnd ht γ j :=
      Fin.ext (by dsimp only; omega)
    rw [hidx]; exact hsp.2.1⟩
  exact Nat.find_min hQ hlt_d hQ'

private theorem loc_uniq {q t M : ℕ} (ht : 1 ≤ t) (γ : TravM q t M)
    {r : Fin q} {s : Fin (t + 1)} {j₁ j₂ : Fin M}
    (hr1 : (segPos ht γ j₁).1 = r) (ha1 : (segPos ht γ j₁).2.1 < s.1)
    (hb1 : s.1 < (segEnd ht γ j₁).1)
    (hr2 : (segPos ht γ j₂).1 = r) (ha2 : (segPos ht γ j₂).2.1 < s.1)
    (hb2 : s.1 < (segEnd ht γ j₂).1) : j₁ = j₂ := by
  by_contra hne
  wlog hlt : j₁ < j₂ generalizing j₁ j₂
  · exact this hr2 ha2 hb2 hr1 ha1 hb1 (Ne.symm hne)
      (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have hlex_lt : (segPos ht γ j₁).1.1 * t + (segPos ht γ j₁).2.1 <
      (segPos ht γ j₂).1.1 * t + (segPos ht γ j₂).2.1 := by
    have := ((segStarts ht γ).orderEmbOfFin (segStarts_card ht γ)).strictMono hlt
    have h1 : ((segStarts ht γ).orderEmbOfFin (segStarts_card ht γ) j₁).1 =
        (segPos ht γ j₁).1.1 * t + (segPos ht γ j₁).2.1 :=
      (congrArg Fin.val ((lexStep ht).apply_symm_apply _)).symm
    have h2 : ((segStarts ht γ).orderEmbOfFin (segStarts_card ht γ) j₂).1 =
        (segPos ht γ j₂).1.1 * t + (segPos ht γ j₂).2.1 :=
      (congrArg Fin.val ((lexStep ht).apply_symm_apply _)).symm
    omega
  rw [hr1, hr2] at hlex_lt
  have hsp := (segEnd_spec ht γ j₁).2.2 (segPos ht γ j₂).2.1 (by omega) (by omega)
  rw [hr1, ← hr2] at hsp; exact segPos_start ht γ j₂ hsp

private theorem int_eq_iff {q t M : ℕ} (ht : 1 ≤ t) (γ : TravM q t M)
    {j₁ j₂ : Fin M} {a₁ a₂ : ℕ}
    (ha1 : 0 < a₁) (hb1 : a₁ < segLen ht γ j₁) (ha2 : 0 < a₂) (hb2 : a₂ < segLen ht γ j₂) :
    γ.1.walk (segPos ht γ j₁).1 ⟨(segPos ht γ j₁).2.1 + a₁, by
        have := (segEnd ht γ j₁).isLt; dsimp only [segLen] at hb1; omega⟩ =
    γ.1.walk (segPos ht γ j₂).1 ⟨(segPos ht γ j₂).2.1 + a₂, by
        have := (segEnd ht γ j₂).isLt; dsimp only [segLen] at hb2; omega⟩ ↔
    (j₁ = j₂ ∧ a₁ = a₂) ∨
    (∃ isRev : Bool,
      (partnerOpt ht γ j₁ = some (j₂, isRev) ∧
        a₂ = if isRev then segLen ht γ j₁ - a₁ else a₁) ∨
      (partnerOpt ht γ j₂ = some (j₁, isRev) ∧
        a₁ = if isRev then segLen ht γ j₂ - a₂ else a₂)) := by
  classical
  have hv1_P : γ.1.walk (segPos ht γ j₁).1 ⟨(segPos ht γ j₁).2.1 + a₁, by
      have := (segEnd ht γ j₁).isLt; dsimp only [segLen] at hb1; omega⟩ ∈ γ.1.passVerts :=
    (segEnd_spec ht γ j₁).2.2 _ (by omega) (by dsimp only [segLen] at hb1; omega)
  have h2_1 : 2 ≤ segLen ht γ j₁ := by omega
  have h2_2 : 2 ≤ segLen ht γ j₂ := by omega
  constructor
  · intro heq
    set j₁' := Classical.choose (exists_partner ht γ j₁ h2_1)
    set r₁' := Classical.choose (Classical.choose_spec (exists_partner ht γ j₁ h2_1))
    have hsp1 := Classical.choose_spec (Classical.choose_spec (exists_partner ht γ j₁ h2_1))
    have hj1'_ne : j₁' ≠ j₁ := hsp1.1
    have hl1' : segLen ht γ j₁' = segLen ht γ j₁ := hsp1.2.1
    let a₁' : ℕ := if r₁' then segLen ht γ j₁ - a₁ else a₁
    have ha1'_pos : 0 < a₁' := by dsimp only [a₁']; cases r₁' <;> simp <;> omega
    have ha1'_lt : a₁' < segLen ht γ j₁' := by
      rw [hl1']; dsimp only [a₁']; cases r₁' <;> simp <;> omega
    have hv1'_eq : γ.1.walk (segPos ht γ j₁').1 ⟨(segPos ht γ j₁').2.1 + a₁', by
        have := (segEnd ht γ j₁').isLt; dsimp only [segLen] at ha1'_lt; omega⟩ =
        γ.1.walk (segPos ht γ j₁).1 ⟨(segPos ht γ j₁).2.1 + a₁, by
          have := (segEnd ht γ j₁).isLt; dsimp only [segLen] at hb1; omega⟩ := by
      have hm := hsp1.2.2 a₁ (le_of_lt hb1) (by rw [hl1']; exact le_of_lt hb1)
      have hidx : (⟨(segPos ht γ j₁').2.1 + a₁', by
          have := (segEnd ht γ j₁').isLt; dsimp only [segLen] at ha1'_lt; omega⟩ : Fin (t + 1)) =
          ⟨if r₁' then (segEnd ht γ j₁').1 - a₁ else (segPos ht γ j₁').2.1 + a₁, by
            have h1 := (segEnd ht γ j₁').isLt; have h2 := (segEnd_spec ht γ j₁').1
            dsimp only [segLen] at hl1' hb1; split_ifs <;> omega⟩ := by
        ext; have h1 := (segEnd_spec ht γ j₁').1
        dsimp only [a₁', segLen] at hl1' hb1 ⊢
        cases r₁' <;> simp only [Bool.false_eq_true, ↓reduceIte]; omega
      rw [hidx]; exact hm
    let p1 : Fin q × Fin t := ((segPos ht γ j₁).1, ⟨(segPos ht γ j₁).2.1 + a₁, by
      have := (segEnd ht γ j₁).isLt; dsimp only [segLen] at hb1; omega⟩)
    let p1' : Fin q × Fin t := ((segPos ht γ j₁').1, ⟨(segPos ht γ j₁').2.1 + a₁', by
      have := (segEnd ht γ j₁').isLt; dsimp only [segLen] at ha1'_lt; omega⟩)
    let p2 : Fin q × Fin t := ((segPos ht γ j₂).1, ⟨(segPos ht γ j₂).2.1 + a₂, by
      have := (segEnd ht γ j₂).isLt; dsimp only [segLen] at hb2; omega⟩)
    have hp_ne : p1 ≠ p1' := by
      intro hpeq
      have hr := congrArg Prod.fst hpeq; have hs := congrArg (fun p ↦ p.2.1) hpeq
      have hj_eq := loc_uniq ht γ (r := (segPos ht γ j₁).1)
        (s := ⟨(segPos ht γ j₁).2.1 + a₁, by
          have := (segEnd ht γ j₁).isLt; dsimp only [segLen] at hb1; omega⟩)
        rfl (by dsimp only; omega) (by dsimp only [segLen] at hb1; dsimp only; omega)
        hr.symm (by dsimp only [p1, p1'] at hs; dsimp only; omega)
        (by dsimp only [p1, p1'] at hs; dsimp only [segLen] at ha1'_lt; dsimp only; omega)
      exact hj1'_ne hj_eq.symm
    have hp_in_two : ∀ (p : Fin q × Fin t),
        γ.1.walk p.1 p.2.castSucc = γ.1.walk (segPos ht γ j₁).1 ⟨(segPos ht γ j₁).2.1 + a₁, by
          have := (segEnd ht γ j₁).isLt; dsimp only [segLen] at hb1; omega⟩ →
        p = p1 ∨ p = p1' := by
      intro p hp_eq
      have hout2 := (passVerts_inDeg_outDeg _ hv1_P).2
      let F := (Finset.univ : Finset (Fin q × Fin t)).filter fun x ↦
        γ.1.walk x.1 x.2.castSucc = γ.1.walk (segPos ht γ j₁).1 ⟨(segPos ht γ j₁).2.1 + a₁, by
          have := (segEnd ht γ j₁).isLt; dsimp only [segLen] at hb1; omega⟩
      have h1m : p1 ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have h1'm : p1' ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1'_eq⟩
      have hpm : p ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_eq⟩
      have hsub : {p1, p1'} ⊆ F := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact h1m
        · rw [Finset.mem_singleton.mp hx']; exact h1'm
      have hFeq : {p1, p1'} = F :=
        Finset.eq_of_subset_of_card_le hsub
          (le_of_eq (by rw [Finset.card_pair hp_ne]; exact hout2))
      rwa [← hFeq, Finset.mem_insert, Finset.mem_singleton] at hpm
    rcases hp_in_two p2 heq.symm with h21 | h21'
    · left
      have hr := congrArg Prod.fst h21; have hs := congrArg (fun p ↦ p.2.1) h21
      have hj_eq := loc_uniq ht γ (r := (segPos ht γ j₁).1)
        (s := ⟨(segPos ht γ j₁).2.1 + a₁, by
          have := (segEnd ht γ j₁).isLt; dsimp only [segLen] at hb1; omega⟩)
        rfl (by dsimp only; omega) (by dsimp only [segLen] at hb1; dsimp only; omega)
        hr (by dsimp only [p1, p2] at hs; dsimp only; omega)
        (by dsimp only [p1, p2] at hs; dsimp only [segLen] at hb2; dsimp only; omega)
      refine ⟨hj_eq, ?_⟩
      dsimp only [p1, p2] at hs; rw [hj_eq] at hs; omega
    · right
      have hr := congrArg Prod.fst h21'; have hs := congrArg (fun p ↦ p.2.1) h21'
      have hj_eq := loc_uniq ht γ (r := (segPos ht γ j₁').1)
        (s := ⟨(segPos ht γ j₁').2.1 + a₁', by
          have := (segEnd ht γ j₁').isLt; dsimp only [segLen] at ha1'_lt; omega⟩)
        rfl (by dsimp only; omega) (by dsimp only [segLen] at ha1'_lt; dsimp only; omega)
        hr (by dsimp only [p1', p2] at hs; dsimp only; omega)
        (by dsimp only [p1', p2] at hs; dsimp only [segLen] at hb2; dsimp only; omega)
      have ha2_eq : a₂ = a₁' := by dsimp only [p1', p2] at hs; rw [← hj_eq] at hs; omega
      rcases lt_or_gt_of_ne hj1'_ne with hlt | hgt
      · refine ⟨r₁', Or.inl ⟨?_, ha2_eq⟩⟩
        dsimp only [partnerOpt]; rw [dite_eq_left h2_1, ite_eq_left hlt]
        exact congrArg some (Prod.ext hj_eq rfl)
      · set j₂' := Classical.choose (exists_partner ht γ j₂ h2_2)
        set r₂' := Classical.choose (Classical.choose_spec (exists_partner ht γ j₂ h2_2))
        have hsp2 := Classical.choose_spec (Classical.choose_spec (exists_partner ht γ j₂ h2_2))
        have hj2'_ne : j₂' ≠ j₂ := hsp2.1
        have hl2' : segLen ht γ j₂' = segLen ht γ j₂ := hsp2.2.1
        let a₂' : ℕ := if r₂' then segLen ht γ j₂ - a₂ else a₂
        have ha2'_pos : 0 < a₂' := by dsimp only [a₂']; cases r₂' <;> simp <;> omega
        have ha2'_lt : a₂' < segLen ht γ j₂' := by
          rw [hl2']; dsimp only [a₂']; cases r₂' <;> simp <;> omega
        have hv2'_eq : γ.1.walk (segPos ht γ j₂').1 ⟨(segPos ht γ j₂').2.1 + a₂', by
            have := (segEnd ht γ j₂').isLt; dsimp only [segLen] at ha2'_lt; omega⟩ =
            γ.1.walk (segPos ht γ j₁).1 ⟨(segPos ht γ j₁).2.1 + a₁, by
              have := (segEnd ht γ j₁).isLt; dsimp only [segLen] at hb1; omega⟩ := by
          have hm := hsp2.2.2 a₂ (le_of_lt hb2) (by rw [hl2']; exact le_of_lt hb2)
          have hidx : (⟨(segPos ht γ j₂').2.1 + a₂', by
              have := (segEnd ht γ j₂').isLt; dsimp only [segLen] at ha2'_lt; omega⟩ :
              Fin (t + 1)) =
              ⟨if r₂' then (segEnd ht γ j₂').1 - a₂ else (segPos ht γ j₂').2.1 + a₂, by
                have h1 := (segEnd ht γ j₂').isLt; have h2 := (segEnd_spec ht γ j₂').1
                dsimp only [segLen] at hl2' hb2; split_ifs <;> omega⟩ := by
            ext; have h1 := (segEnd_spec ht γ j₂').1
            dsimp only [a₂', segLen] at hl2' hb2 ⊢
            cases r₂' <;> simp only [Bool.false_eq_true, ↓reduceIte]; omega
          rw [hidx, hm]; exact heq.symm
        let p2' : Fin q × Fin t := ((segPos ht γ j₂').1, ⟨(segPos ht γ j₂').2.1 + a₂', by
          have := (segEnd ht γ j₂').isLt; dsimp only [segLen] at ha2'_lt; omega⟩)
        have hj2'_eq : j₂' = j₁ ∧ a₂' = a₁ := by
          rcases hp_in_two p2' hv2'_eq with h1 | h1'
          · have hr' := congrArg Prod.fst h1; have hs' := congrArg (fun p ↦ p.2.1) h1
            have hj_eq' := loc_uniq ht γ (r := (segPos ht γ j₁).1)
              (s := ⟨(segPos ht γ j₁).2.1 + a₁, by
                have := (segEnd ht γ j₁).isLt; dsimp only [segLen] at hb1; omega⟩)
              rfl (by dsimp only; omega) (by dsimp only [segLen] at hb1; dsimp only; omega)
              hr' (by dsimp only [p1, p2'] at hs'; dsimp only; omega)
              (by dsimp only [p1, p2'] at hs'; dsimp only [segLen] at ha2'_lt; dsimp only; omega)
            refine ⟨hj_eq'.symm, ?_⟩
            dsimp only [p1, p2'] at hs'; rw [← hj_eq'] at hs'; omega
          · exfalso
            have hr' := congrArg Prod.fst h1'; have hs' := congrArg (fun p ↦ p.2.1) h1'
            have hj_eq' := loc_uniq ht γ (r := (segPos ht γ j₁').1)
              (s := ⟨(segPos ht γ j₁').2.1 + a₁', by
                have := (segEnd ht γ j₁').isLt; dsimp only [segLen] at ha1'_lt; omega⟩)
              rfl (by dsimp only; omega) (by dsimp only [segLen] at ha1'_lt; dsimp only; omega)
              hr' (by dsimp only [p1', p2'] at hs'; dsimp only; omega)
              (by dsimp only [p1', p2'] at hs'; dsimp only [segLen] at ha2'_lt; dsimp only; omega)
            exact hj2'_ne (hj_eq'.symm.trans hj_eq)
        refine ⟨r₂', Or.inr ⟨?_, hj2'_eq.2.symm⟩⟩
        dsimp only [partnerOpt]
        have hlt2 : j₂' < j₂ := by rw [hj2'_eq.1, ← hj_eq]; exact hgt
        rw [dite_eq_left h2_2, ite_eq_left hlt2]
        exact congrArg some (Prod.ext hj2'_eq.1 rfl)
  · rintro (⟨rfl, rfl⟩ | ⟨isRev, ⟨ho1, ha2⟩ | ⟨ho2, ha1'⟩⟩)
    · rfl
    · obtain ⟨_, hl, hm⟩ := partnerOpt_spec ht γ h2_1 ho1
      have h1 := hm a₁ (le_of_lt hb1) (by rw [hl]; exact le_of_lt hb1)
      have hidx : (⟨if isRev then (segEnd ht γ j₂).1 - a₁ else (segPos ht γ j₂).2.1 + a₁, by
          have h1' := (segEnd ht γ j₂).isLt; have h2' := (segEnd_spec ht γ j₂).1
          dsimp only [segLen] at hl hb1; split_ifs <;> omega⟩ : Fin (t + 1)) =
          ⟨(segPos ht γ j₂).2.1 + a₂, by
            have := (segEnd ht γ j₂).isLt; dsimp only [segLen] at hb2; omega⟩ := by
        ext; have := (segEnd_spec ht γ j₂).1; dsimp only [segLen] at hl ha2 ⊢
        cases isRev <;> simp at ha2 ⊢ <;> omega
      rw [hidx] at h1; exact h1.symm
    · obtain ⟨_, hl, hm⟩ := partnerOpt_spec ht γ h2_2 ho2
      have h1 := hm a₂ (le_of_lt hb2) (by rw [hl]; exact le_of_lt hb2)
      have hidx : (⟨if isRev then (segEnd ht γ j₁).1 - a₂ else (segPos ht γ j₁).2.1 + a₂, by
          have h1' := (segEnd ht γ j₁).isLt; have h2' := (segEnd_spec ht γ j₁).1
          dsimp only [segLen] at hl hb2; split_ifs <;> omega⟩ : Fin (t + 1)) =
          ⟨(segPos ht γ j₁).2.1 + a₁, by
            have := (segEnd ht γ j₁).isLt; dsimp only [segLen] at hb1; omega⟩ := by
        ext; have := (segEnd_spec ht γ j₁).1; dsimp only [segLen] at hl ha1' ⊢
        cases isRev <;> simp at ha1' ⊢ <;> omega
      rw [hidx] at h1; exact h1

private theorem partnerOpt_eq_of_enc_eq {q t M : ℕ} (ht : 1 ≤ t) {γ₁ γ₂ : TravM q t M}
    (hskel : skelOf ht γ₁ = skelOf ht γ₂)
    (hlen_eq : ∀ j : Fin M, segLen ht γ₁ j = segLen ht γ₂ j) :
    ∀ j : Fin M, partnerOpt ht γ₁ j = partnerOpt ht γ₂ j := fun j ↦ by
  have hsk_j := congrFun hskel j
  by_cases h2 : 2 ≤ segLen ht γ₁ j
  · have h2' : 2 ≤ segLen ht γ₂ j := hlen_eq j ▸ h2
    dsimp only [skelOf] at hsk_j; rw [dite_eq_left h2, dite_eq_left h2'] at hsk_j
    cases ho1 : partnerOpt ht γ₁ j with
    | none =>
      rw [ho1] at hsk_j
      cases ho2 : partnerOpt ht γ₂ j with
      | none => rfl
      | some p2 => rw [ho2] at hsk_j; simp at hsk_j
    | some p1 =>
      rw [ho1] at hsk_j
      cases ho2 : partnerOpt ht γ₂ j with
      | none => rw [ho2] at hsk_j; simp at hsk_j
      | some p2 =>
        rw [ho2] at hsk_j
        have hp := congrArg (fun x ↦ x.2.2.1) hsk_j; dsimp only at hp
        rcases p1 with ⟨x1, b1⟩; rcases p2 with ⟨x2, b2⟩; dsimp only at hp ⊢
        exact congrArg some (Prod.ext
          (Fin.ext (by cases b1 <;> cases b2 <;> simp at hp <;> omega))
          (by cases b1 <;> cases b2 <;> simp at hp ⊢ <;> omega))
  · have h2' : ¬ 2 ≤ segLen ht γ₂ j := hlen_eq j ▸ h2
    dsimp only [partnerOpt]; rw [dite_eq_right h2, dite_eq_right h2']

private theorem same_eq_of_enc_eq {q t M : ℕ} (hq : 1 ≤ q) (ht : 1 ≤ t) (hM1 : 1 ≤ M)
    {γ₁ γ₂ : TravM q t M} (hskel : skelOf ht γ₁ = skelOf ht γ₂)
    (hset : lenSet hq ht hM1 γ₁ = lenSet hq ht hM1 γ₂) :
    ∀ p₁ p₂ : Fin q × Fin (t + 1),
      γ₁.1.walk p₁.1 p₁.2 = γ₁.1.walk p₂.1 p₂.2 ↔ γ₂.1.walk p₁.1 p₁.2 = γ₂.1.walk p₂.1 p₂.2 := by
  classical
  have hlen_eq := segLen_eq_of_enc_eq hq ht hM1 hskel hset
  obtain ⟨hpos_eq, hend_eq⟩ := segPos_end_eq_of_enc_eq hq ht hM1 hlen_eq
  have hK_idx_end := kIdx_end_eq_of_enc_eq hq ht hM1 hskel hlen_eq hpos_eq
  have hpartOpt_eq := partnerOpt_eq_of_enc_eq ht hskel hlen_eq
  have hpass_iff : ∀ (r : Fin q) (s : Fin (t + 1)),
      γ₁.1.walk r s ∈ γ₁.1.passVerts ↔ γ₂.1.walk r s ∈ γ₂.1.passVerts := by
    have hdir : ∀ (g₁ g₂ : TravM q t M), (∀ j, segPos ht g₁ j = segPos ht g₂ j) →
        (∀ j, segEnd ht g₁ j = segEnd ht g₂ j) →
        ∀ r s, g₁.1.walk r s ∈ g₁.1.passVerts → g₂.1.walk r s ∈ g₂.1.passVerts := by
      intro g₁ g₂ hp he r s hm
      obtain ⟨j, hrj, h1, h2⟩ := loc_passVert ht g₁ r s hm
      rw [hp j] at hrj h1; rw [he j] at h2
      have hsp := (segEnd_spec ht g₂ j).2.2 s.1 h1 h2; rwa [hrj] at hsp
    exact fun r s ↦ ⟨hdir γ₁ γ₂ hpos_eq hend_eq r s,
      hdir γ₂ γ₁ (fun j ↦ (hpos_eq j).symm) (fun j ↦ (hend_eq j).symm) r s⟩
  have hK_idx_any : ∀ (r : Fin q) (s : Fin (t + 1)),
      γ₁.1.walk r s ∉ γ₁.1.passVerts →
      (keptVerts γ₁).idxOf (γ₁.1.walk r s) = (keptVerts γ₂).idxOf (γ₂.1.walk r s) := by
    intro r s hnot1
    by_cases hs0 : s.1 = 0
    · have hs_z : s = 0 := Fin.ext hs0
      rw [hs_z, γ₁.1.starts_root r, γ₂.1.starts_root r,
        keptVerts_idxOf_zero γ₁, keptVerts_idxOf_zero γ₂]
    · let Q : ℕ → Prop := fun d ↦ d ≤ s.1 - 1 ∧
        γ₁.1.walk r ⟨s.1 - 1 - d, by omega⟩ ∉ γ₁.1.passVerts
      have hQ : ∃ d, Q d := ⟨s.1 - 1, le_rfl, by
        have hz : (⟨s.1 - 1 - (s.1 - 1), by omega⟩ : Fin (t + 1)) = 0 := Fin.ext (by simp)
        rw [hz, γ₁.1.starts_root r]; intro hm; exact (Finset.mem_filter.mp hm).2.1 rfl⟩
      let d := Nat.find hQ; have hd := Nat.find_spec hQ
      let s₀ : Fin t := ⟨s.1 - 1 - d, by have := s.isLt; omega⟩
      have hs₀_mem : lexStep ht (r, s₀) ∈ segStarts ht γ₁ := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [(lexStep ht).symm_apply_apply]; exact hd.2
      obtain ⟨j, hj⟩ := (segStarts ht γ₁).orderIsoOfFin (segStarts_card ht γ₁) |>.surjective
        ⟨lexStep ht (r, s₀), hs₀_mem⟩
      have hj_pos : segPos ht γ₁ j = (r, s₀) := by
        change (lexStep ht).symm ((segStarts ht γ₁).orderIsoOfFin (segStarts_card ht γ₁) j).1 =
          (r, s₀)
        rw [hj, (lexStep ht).symm_apply_apply]
      have hj_end : segEnd ht γ₁ j = s := by
        have hsp := segEnd_spec ht γ₁ j; rw [hj_pos] at hsp
        refine Fin.ext (le_antisymm ?_ ?_)
        · by_contra hgt; exact hnot1 (hsp.2.2 s.1 (by dsimp only [s₀]; omega) (by omega))
        · by_contra hlt
          have hlt_d : s.1 - 1 - (segEnd ht γ₁ j).1 < d := by dsimp only [s₀] at hsp; omega
          have hQ' : Q (s.1 - 1 - (segEnd ht γ₁ j).1) := ⟨by omega, by
            have hidx : (⟨s.1 - 1 - (s.1 - 1 - (segEnd ht γ₁ j).1), by omega⟩ : Fin (t + 1)) =
                segEnd ht γ₁ j := Fin.ext (by dsimp only; omega)
            rw [hidx]; exact hsp.2.1⟩
          exact Nat.find_min hQ hlt_d hQ'
      have hj_pos2 : segPos ht γ₂ j = (r, s₀) := (hpos_eq j).symm.trans hj_pos
      have hj_end2 : segEnd ht γ₂ j = s := (hend_eq j).symm.trans hj_end
      have hke := hK_idx_end j; rw [hj_pos, hj_end, hj_pos2, hj_end2] at hke; exact hke
  intro p₁ p₂
  by_cases hp1 : γ₁.1.walk p₁.1 p₁.2 ∈ γ₁.1.passVerts
  · have hp1' : γ₂.1.walk p₁.1 p₁.2 ∈ γ₂.1.passVerts := (hpass_iff _ _).mp hp1
    by_cases hp2 : γ₁.1.walk p₂.1 p₂.2 ∈ γ₁.1.passVerts
    · obtain ⟨j₁, hr1, ha1, hb1⟩ := loc_passVert ht γ₁ p₁.1 p₁.2 hp1
      obtain ⟨j₂, hr2, ha2, hb2⟩ := loc_passVert ht γ₁ p₂.1 p₂.2 hp2
      let a₁ := p₁.2.1 - (segPos ht γ₁ j₁).2.1
      let a₂ := p₂.2.1 - (segPos ht γ₁ j₂).2.1
      have hiff1 := int_eq_iff ht γ₁ (j₁ := j₁) (j₂ := j₂) (a₁ := a₁) (a₂ := a₂)
        (by omega) (by dsimp only [segLen, a₁]; omega)
        (by omega) (by dsimp only [segLen, a₂]; omega)
      have hiff2 := int_eq_iff ht γ₂ (j₁ := j₁) (j₂ := j₂) (a₁ := a₁) (a₂ := a₂)
        (by omega) (by rw [← hlen_eq j₁]; dsimp only [segLen, a₁]; omega)
        (by omega) (by rw [← hlen_eq j₂]; dsimp only [segLen, a₂]; omega)
      have hw11 : γ₁.1.walk (segPos ht γ₁ j₁).1 ⟨(segPos ht γ₁ j₁).2.1 + a₁, by
          have := (segEnd ht γ₁ j₁).isLt; dsimp only [a₁]; omega⟩ = γ₁.1.walk p₁.1 p₁.2 := by
        rw [hr1]; congr 1; exact Fin.ext (by dsimp only [a₁]; omega)
      have hw12 : γ₁.1.walk (segPos ht γ₁ j₂).1 ⟨(segPos ht γ₁ j₂).2.1 + a₂, by
          have := (segEnd ht γ₁ j₂).isLt; dsimp only [a₂]; omega⟩ = γ₁.1.walk p₂.1 p₂.2 := by
        rw [hr2]; congr 1; exact Fin.ext (by dsimp only [a₂]; omega)
      have hw21 : γ₂.1.walk (segPos ht γ₂ j₁).1 ⟨(segPos ht γ₂ j₁).2.1 + a₁, by
          have := (segEnd ht γ₁ j₁).isLt; rw [← hpos_eq j₁]; dsimp only [a₁]; omega⟩ =
          γ₂.1.walk p₁.1 p₁.2 := by
        congr 1; · rw [← hpos_eq j₁, hr1]
        · refine Fin.ext ?_
          have hp1v : (segPos ht γ₂ j₁).2.1 = (segPos ht γ₁ j₁).2.1 :=
            congrArg (fun p ↦ p.2.1) (hpos_eq j₁).symm
          dsimp only [a₁]; rw [hp1v]; omega
      have hw22 : γ₂.1.walk (segPos ht γ₂ j₂).1 ⟨(segPos ht γ₂ j₂).2.1 + a₂, by
          have := (segEnd ht γ₁ j₂).isLt; rw [← hpos_eq j₂]; dsimp only [a₂]; omega⟩ =
          γ₂.1.walk p₂.1 p₂.2 := by
        congr 1; · rw [← hpos_eq j₂, hr2]
        · refine Fin.ext ?_
          have hp2v : (segPos ht γ₂ j₂).2.1 = (segPos ht γ₁ j₂).2.1 :=
            congrArg (fun p ↦ p.2.1) (hpos_eq j₂).symm
          dsimp only [a₂]; rw [hp2v]; omega
      rw [hw11, hw12] at hiff1; rw [hw21, hw22] at hiff2
      rw [hiff1, hiff2, hpartOpt_eq j₁, hpartOpt_eq j₂, hlen_eq j₁, hlen_eq j₂]
    · have hp2' : γ₂.1.walk p₂.1 p₂.2 ∉ γ₂.1.passVerts := (hpass_iff _ _).not.mp hp2
      exact ⟨fun h ↦ absurd (h ▸ hp1) hp2, fun h ↦ absurd (h ▸ hp1') hp2'⟩
  · have hp1' : γ₂.1.walk p₁.1 p₁.2 ∉ γ₂.1.passVerts := (hpass_iff _ _).not.mp hp1
    by_cases hp2 : γ₁.1.walk p₂.1 p₂.2 ∈ γ₁.1.passVerts
    · have hp2' : γ₂.1.walk p₂.1 p₂.2 ∈ γ₂.1.passVerts := (hpass_iff _ _).mp hp2
      exact ⟨fun h ↦ absurd (h.symm ▸ hp2) hp1, fun h ↦ absurd (h.symm ▸ hp2') hp1'⟩
    · have hp2' : γ₂.1.walk p₂.1 p₂.2 ∉ γ₂.1.passVerts := (hpass_iff _ _).not.mp hp2
      have hm11 : γ₁.1.walk p₁.1 p₁.2 ∈ keptVerts γ₁ := by
        simp only [keptVerts, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        exact hp1
      have hm12 : γ₁.1.walk p₂.1 p₂.2 ∈ keptVerts γ₁ := by
        simp only [keptVerts, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        exact hp2
      have hm21 : γ₂.1.walk p₁.1 p₁.2 ∈ keptVerts γ₂ := by
        simp only [keptVerts, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        exact hp1'
      have hm22 : γ₂.1.walk p₂.1 p₂.2 ∈ keptVerts γ₂ := by
        simp only [keptVerts, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        exact hp2'
      have hiff_idx : ∀ (γ : TravM q t M) {u v : Fin γ.1.V},
          u ∈ keptVerts γ → v ∈ keptVerts γ →
          (u = v ↔ (keptVerts γ).idxOf u = (keptVerts γ).idxOf v) := fun γ _ _ hu hv ↦
        ⟨fun h ↦ h ▸ rfl, fun h ↦ by
          have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hu)
          have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hv)
          rw [← h1, ← h2]; congr 1⟩
      rw [hiff_idx γ₁ hm11 hm12, hiff_idx γ₂ hm21 hm22,
        hK_idx_any p₁.1 p₁.2 hp1, hK_idx_any p₂.1 p₂.2 hp2]

private theorem encTrav_injective {q t M : ℕ} (hq : 1 ≤ q) (ht : 1 ≤ t) (hM1 : 1 ≤ M) :
    Function.Injective (encTrav (M := M) hq ht hM1) := by
  intro γ₁ γ₂ henc
  have hskel : skelOf ht γ₁ = skelOf ht γ₂ := congrArg (fun c : Code q t M ↦ c.1) henc
  have hset : lenSet hq ht hM1 γ₁ = lenSet hq ht hM1 γ₂ :=
    congrArg (fun c : Code q t M ↦ c.2.1) henc
  have hsame_eq := same_eq_of_enc_eq hq ht hM1 hskel hset
  have hsurj1 : ∀ v : Fin γ₁.1.V, ∃ p : Fin q × Fin (t + 1), γ₁.1.walk p.1 p.2 = v := fun v ↦ by
    have hm : v ∈ walkVertexList γ₁.1.walk := by
      rw [← mem_firstVisitList, γ₁.1.canonical]; exact List.mem_finRange v
    obtain ⟨k, hk⟩ := List.mem_ofFn.mp hm
    exact ⟨(travLexEquiv q t).symm k, hk⟩
  let φ : Fin γ₁.1.V → Fin γ₂.1.V := fun v ↦
    let p := Classical.choose (hsurj1 v)
    γ₂.1.walk p.1 p.2
  have hφ_walk : ∀ r s, φ (γ₁.1.walk r s) = γ₂.1.walk r s := fun r s ↦ by
    dsimp only [φ]
    exact (hsame_eq _ (r, s)).mp (Classical.choose_spec (hsurj1 (γ₁.1.walk r s)))
  have hφ_inj : Function.Injective φ := fun u v huv ↦ by
    dsimp only [φ] at huv
    have h1 := Classical.choose_spec (hsurj1 u)
    have h2 := Classical.choose_spec (hsurj1 v)
    rw [← h1, ← h2]; exact (hsame_eq _ _).mpr huv
  have hmap : (walkVertexList γ₁.1.walk).map φ = walkVertexList γ₂.1.walk := by
    simp only [walkVertexList_eq, List.map_ofFn]
    congr 1; funext k; exact hφ_walk _ _
  have hfin_map : (List.finRange γ₁.1.V).map φ = List.finRange γ₂.1.V := by
    rw [← γ₁.1.canonical, ← γ₂.1.canonical, ← firstVisitList_map_of_injective hφ_inj _, hmap]
  have hV_eq : γ₁.1.V = γ₂.1.V := by
    have := congrArg List.length hfin_map
    simp only [List.length_map, List.length_finRange] at this; exact this
  have hφ_val : ∀ k : Fin γ₁.1.V, (φ k).1 = k.1 := fun k ↦ by
    have h1 : ((List.finRange γ₁.1.V).map φ)[k.1]'(by simp [k.isLt]) =
        (List.finRange γ₂.1.V)[k.1]'(by simp [← hV_eq, k.isLt]) := by
      simp_rw [hfin_map]
    simp only [List.getElem_map, List.getElem_finRange] at h1
    exact congrArg Fin.val h1
  apply Subtype.ext
  rcases γ₁ with ⟨⟨n1, w1, hs1, hc1⟩, _⟩
  rcases γ₂ with ⟨⟨n2, w2, hs2, hc2⟩, _⟩
  dsimp only [CanonicalTraversal.V_eq] at hV_eq hφ_walk hφ_val
  have hn_eq : n1 = n2 := Fin.ext (by omega)
  subst hn_eq
  have hw_eq : w1 = w2 := funext fun r ↦ funext fun s ↦
    Fin.ext ((hφ_val (w1 r s)).symm.trans (congrArg Fin.val (hφ_walk r s)))
  subst hw_eq; rfl

private theorem card_code_le {q t M : ℕ} (hM1 : 1 ≤ M) (hME : M ≤ q * t) :
    (Fintype.card (Code q t M) : ℝ) ≤ (24 * Real.exp 1 * ((q * t : ℕ) : ℝ)) ^ M := by
  classical
  let E : ℕ := q * t
  have hsig : Fintype.card (Code q t M) = ∑ s : Skel M, Nat.choose E (pCount s) := by
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have h1 : Fintype.card { A : Finset (Fin E) // A.card = pCount s } =
        ((Finset.univ : Finset (Fin E)).powersetCard (pCount s)).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun ⟨A, hA⟩ ↦ ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA⟩⟩
          invFun := fun ⟨A, hA⟩ ↦ ⟨A, (Finset.mem_powersetCard.mp hA).2⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hskel_card : Fintype.card (Skel M) = (6 * (2 * M + 2)) ^ M := by
    dsimp only [Skel]
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; ring_nf
  have hch_bound : ∀ s : Skel M,
      ((6 * (2 * M + 2) : ℝ) ^ M) * (Nat.choose E (pCount s) : ℝ) ≤
        (24 * Real.exp 1 * (E : ℝ)) ^ M := fun s ↦ by
    have hpM : pCount s ≤ M := (Finset.card_filter_le _ _).trans (by simp)
    have hbase : (6 * (2 * M + 2) : ℝ) ≤ 24 * (M : ℝ) := by
      have : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM1; linarith
    calc ((6 * (2 * M + 2) : ℝ) ^ M) * (Nat.choose E (pCount s) : ℝ)
        ≤ ((24 * (M : ℝ)) ^ M) * (Nat.choose E (pCount s) : ℝ) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase M) (by positivity)
      _ = (24 : ℝ) ^ M * ((M : ℝ) ^ M * (Nat.choose E (pCount s) : ℝ)) := by rw [mul_pow]; ring
      _ ≤ (24 : ℝ) ^ M * (Real.exp 1 * (E : ℝ)) ^ M :=
          mul_le_mul_of_nonneg_left (pow_mul_choose_le_exp_mul_pow hpM hME) (by positivity)
      _ = (24 * Real.exp 1 * (E : ℝ)) ^ M := by rw [← mul_pow]; ring_nf
  have hskel_pos : (0 : ℝ) < (Fintype.card (Skel M) : ℝ) := by rw [hskel_card]; positivity
  have hsum_le : (∑ s : Skel M, (Nat.choose E (pCount s) : ℝ)) ≤
      (24 * Real.exp 1 * (E : ℝ)) ^ M := by
    have h1 : (Fintype.card (Skel M) : ℝ) * (∑ s : Skel M, (Nat.choose E (pCount s) : ℝ)) ≤
        (Fintype.card (Skel M) : ℝ) * (24 * Real.exp 1 * (E : ℝ)) ^ M := by
      rw [Finset.mul_sum]
      calc ∑ s : Skel M, (Fintype.card (Skel M) : ℝ) * (Nat.choose E (pCount s) : ℝ)
          ≤ ∑ _s : Skel M, (24 * Real.exp 1 * (E : ℝ)) ^ M :=
            Finset.sum_le_sum fun s _ ↦ by
              have hsc : (Fintype.card (Skel M) : ℝ) = (6 * (2 * M + 2) : ℝ) ^ M := by
                rw [hskel_card]; push_cast; rfl
              rw [hsc]; exact hch_bound s
        _ = (Fintype.card (Skel M) : ℝ) * (24 * Real.exp 1 * (E : ℝ)) ^ M := by
            simp [Finset.sum_const, nsmul_eq_mul]
    exact le_of_mul_le_mul_left h1 hskel_pos
  have hcast : (Fintype.card (Code q t M) : ℝ) =
      ∑ s : Skel M, (Nat.choose E (pCount s) : ℝ) := by rw [hsig]; push_cast; rfl
  rw [hcast]; exact hsum_le

/-! ### Main Counting Bounds (`lem:walk-number`) -/

/-- **Lemma `lem:walk-number` (generalized to $\overline{\mathcal{W}}_t^q$)**:
for $q \ge 1$, $t \ge 1$, and any $r \in \mathbb{N}$, the number of traversals
$\gamma \in \overline{\mathcal{W}}_t^q$ with $qt - 2(V(\gamma) - 1) = 2r$ (i.e.
$\frac{E}{2} - V + 1 = r$) is at most
$(48 e \cdot q t)^{6r + 2q}$. -/
theorem walk_number_bound_bar {q t : ℕ} (hq : 1 ≤ q) (ht : 1 ≤ t) (r : ℕ) :
    (((calWBar q t).filter fun γ ↦ q * t - 2 * (γ.V - 1) = 2 * r).card : ℝ) ≤
      (48 * Real.exp 1 * ((q * t : ℕ) : ℝ)) ^ (6 * r + 2 * q) := by
  classical
  let E : ℕ := q * t
  have hE_pos : 1 ≤ E := Nat.mul_pos hq ht
  let S_r := (calWBar q t).filter fun γ ↦ E - 2 * (γ.V - 1) = 2 * r
  let Mmax : ℕ := min E (6 * r + 2 * q)
  have hM_range : ∀ γ ∈ S_r, 1 ≤ γ.contractedEdgeCount ∧ γ.contractedEdgeCount ≤ Mmax := by
    intro γ hγ
    obtain ⟨hγW, hreq⟩ := Finset.mem_filter.mp hγ
    have hex := traversal_excess_ge_bar hγW
    have hsc := size_contracted_le hγW
    have hM_pos : 1 ≤ γ.contractedEdgeCount := by
      rw [← nonPass_step_count hγW]
      refine Finset.card_pos.mpr ⟨(⟨0, hq⟩, ⟨0, ht⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have h0 : γ.walk ⟨0, hq⟩ (⟨0, ht⟩ : Fin t).castSucc = 0 := γ.starts_root ⟨0, hq⟩
      rw [h0]; intro hm; exact (Finset.mem_filter.mp hm).2.1 rfl
    have hM_le_6r : γ.contractedEdgeCount ≤ 6 * r + 2 * q := by have := hsc.1; omega
    exact ⟨hM_pos, le_min (Nat.sub_le _ _) hM_le_6r⟩
  let S_M (M : ℕ) := S_r.filter fun γ ↦ γ.contractedEdgeCount = M
  have hcard_split : S_r.card = ∑ M ∈ Finset.Icc 1 Mmax, (S_M M).card := by
    rw [← Finset.card_biUnion (by
      intro m₁ _ m₂ _ hne
      refine Finset.disjoint_left.mpr fun γ h1 h2 ↦ hne ?_
      exact (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)]
    congr 1; ext γ
    simp only [Finset.mem_biUnion, Finset.mem_Icc, S_M, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨γ.contractedEdgeCount, hM_range γ h, h, rfl⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
  have hS_M_bound : ∀ M ∈ Finset.Icc 1 Mmax,
      ((S_M M).card : ℝ) ≤ (24 * Real.exp 1 * (E : ℝ)) ^ M := fun M hM ↦ by
    have hM1 : 1 ≤ M := (Finset.mem_Icc.mp hM).1
    have hME : M ≤ E := (Finset.mem_Icc.mp hM).2.trans (min_le_left _ _)
    let f : S_M M → Code q t M := fun γ ↦
      encTrav hq ht hM1 ⟨γ.1, (Finset.mem_filter.mp (Finset.mem_filter.mp γ.2).1).1,
        (Finset.mem_filter.mp γ.2).2⟩
    have hf_inj : Function.Injective f := fun γ₁ γ₂ h ↦
      Subtype.ext (congrArg (Subtype.val : TravM q t M → _) (encTrav_injective hq ht hM1 h))
    have hcard_le : (S_M M).card ≤ Fintype.card (Code q t M) := by
      rw [← Fintype.card_coe]; exact Fintype.card_le_of_injective f hf_inj
    exact (Nat.cast_le.mpr hcard_le).trans (card_code_le hM1 hME)
  have hbase_ge1 : (1 : ℝ) ≤ 24 * Real.exp 1 * (E : ℝ) := by
    have hE1 : (1 : ℝ) ≤ (E : ℝ) := Nat.one_le_cast.mpr hE_pos
    have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    nlinarith
  have hsum : (S_r.card : ℝ) ≤ (Mmax : ℝ) * (24 * Real.exp 1 * (E : ℝ)) ^ Mmax := by
    rw [hcard_split, Nat.cast_sum]
    calc ∑ M ∈ Finset.Icc 1 Mmax, ((S_M M).card : ℝ)
        ≤ ∑ M ∈ Finset.Icc 1 Mmax, (24 * Real.exp 1 * (E : ℝ)) ^ M := Finset.sum_le_sum hS_M_bound
      _ ≤ ∑ _M ∈ Finset.Icc 1 Mmax, (24 * Real.exp 1 * (E : ℝ)) ^ Mmax :=
          Finset.sum_le_sum fun M hM ↦ pow_le_pow_right₀ hbase_ge1 (Finset.mem_Icc.mp hM).2
      _ = (Mmax : ℝ) * (24 * Real.exp 1 * (E : ℝ)) ^ Mmax := by
          simp [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
  have hMmax_le : Mmax ≤ 6 * r + 2 * q := min_le_right _ _
  have hMmax_pow2 : (Mmax : ℝ) ≤ (2 : ℝ) ^ (6 * r + 2 * q) := by
    exact_mod_cast (le_of_lt Nat.lt_two_pow_self).trans
      (Nat.pow_le_pow_right (by norm_num) hMmax_le)
  calc (S_r.card : ℝ) ≤ (Mmax : ℝ) * (24 * Real.exp 1 * (E : ℝ)) ^ Mmax := hsum
    _ ≤ (2 : ℝ) ^ (6 * r + 2 * q) * (24 * Real.exp 1 * (E : ℝ)) ^ (6 * r + 2 * q) :=
        mul_le_mul hMmax_pow2 (pow_le_pow_right₀ hbase_ge1 hMmax_le) (by positivity) (by positivity)
    _ = (48 * Real.exp 1 * (E : ℝ)) ^ (6 * r + 2 * q) := by rw [← mul_pow]; ring_nf

/-- **Lemma `lem:walk-number`** (`poly-iterations.tex`): for $q \ge 1$, $t \ge 1$, and any
$r \in \mathbb{N}$, the number of traversals $\gamma \in \mathcal{W}_t^q$ with
$qt - 2(V(\gamma) - 1) = 2r$ is at most $(48 e \cdot q t)^{6r + 2q}$. -/
theorem walk_number_bound {q t : ℕ} (hq : 1 ≤ q) (ht : 1 ≤ t) (r : ℕ) :
    (((calW q t).filter fun γ ↦ q * t - 2 * (γ.V - 1) = 2 * r).card : ℝ) ≤
      (48 * Real.exp 1 * ((q * t : ℕ) : ℝ)) ^ (6 * r + 2 * q) := by
  have hsub : (calW q t).filter (fun γ ↦ q * t - 2 * (γ.V - 1) = 2 * r) ⊆
      (calWBar q t).filter (fun γ ↦ q * t - 2 * (γ.V - 1) = 2 * r) := by
    intro γ hγ
    obtain ⟨hW, hreq⟩ := Finset.mem_filter.mp hγ
    obtain ⟨he, hnb, hlf, _⟩ := (Finset.mem_filter.mp hW).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, hnb, hlf⟩, hreq⟩
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (walk_number_bound_bar hq ht r)

end Papers.arxiv_2404_07881

end
