module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Caragiannis, Sebastian
   Homrighausen, "Estimating the Expected Social Welfare and Cost of Random Serial
   Dictatorship", arXiv:2405.14316, https://arxiv.org/abs/2405.14316. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14316.SabanSethuramanPrefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Saban–Sethuraman (2015) Good-Prefix Characterization (Necessity and Sufficiency)

This module proves the exact combinatorial characterization of good active-agent prefixes in the
Saban–Sethuraman (2015) strict RSD gadget (`SabanSethuramanCore`, `SabanSethuramanPrefix`):

1. **Necessity (`ss_necessary`)**: every good prefix of length `s` contains `k` disjoint vertex
   blocks `{vertexBlock m E d v | v ∈ U}` for an independent set `U` of size `k`, respecting all
   edge-pair and vertex-last order constraints. In particular `ssPrefixCoeff m E d k s = 0` for
   all `s < ssMinPrefix d k`, and `cardIndepSets m E k = 0` whenever `ssActiveCount m E d ≤ s_min`.
2. **Sufficiency (`ss_sufficient`)**: every length-`s_min` prefix satisfying `IsValidPrefixFor hG U`
   for a `k`-element independent set `U` is a good prefix.
-/

public section

namespace Papers.arxiv_2405_14316

open Cslib.GameTheory.RandomAssignment Finset

/-- Exact block-ordering predicate for a prefix `τ` of length `s_min` with respect to an
independent set `U` of size `k`. -/
@[expose] def IsValidPrefixFor {m : ℕ} {E : List (ℕ × ℕ)} {d k : ℕ}
    (hG : ValidGraph m E d) (U : Finset (Fin m))
    (τ : ActivePrefix (ssActiveCount m E d) (ssMinPrefix d k)) : Prop :=
  (Finset.univ.image τ.1 = U.biUnion (vertexBlock m E d)) ∧
  ∀ v ∈ U,
    (∀ (t₁ t₂ : Fin (ssMinPrefix d k)) (r : Fin d),
      τ.1 t₁ = pairFirst hG v r → τ.1 t₂ = pairSecond hG v r → t₁.val < t₂.val) ∧
    (∀ (t₁ t₂ : Fin (ssMinPrefix d k)) (j : Fin (2 * d)),
      τ.1 t₁ = (blockElem hG v ⟨j.val, by omega⟩).1 →
      τ.1 t₂ = (blockElem hG v ⟨2 * d, by omega⟩).1 → t₁.val < t₂.val)

/-- Necessity: if `τ` is a good prefix of length `s`, then there exists an independent set `U` of
size `k` such that every vertex block `vertexBlock v` (`v ∈ U`) lies inside `image τ.1` and
respects the edge-pair and vertex-last ordering constraints. -/
lemma ss_necessary {m : ℕ} {E : List (ℕ × ℕ)} {d k s : ℕ}
    (hG : ValidGraph m E d) {τ : ActivePrefix (ssActiveCount m E d) s}
    (hgood : IsGoodPrefix m E d k s τ) :
    ∃ U : Finset (Fin m),
      U.card = k ∧ IsIndepSet m E U ∧
      U.biUnion (vertexBlock m E d) ⊆ Finset.univ.image τ.1 ∧
      ∀ v ∈ U,
        (∀ (t₁ t₂ : Fin s) (r : Fin d),
          τ.1 t₁ = pairFirst hG v r → τ.1 t₂ = pairSecond hG v r → t₁.val < t₂.val) ∧
        (∀ (t₁ t₂ : Fin s) (j : Fin (2 * d)),
          τ.1 t₁ = (blockElem hG v ⟨j.val, by omega⟩).1 →
          τ.1 t₂ = (blockElem hG v ⟨2 * d, by omega⟩).1 → t₁.val < t₂.val) := by
  classical
  obtain ⟨M, σ, hpre, hwin⟩ := hgood
  let P := isRsdProfileTable m E d k M
  let p := profileOfTable P
  have hlen : P.length = ssTotalSize m E d k M := isRsdProfileTable_length m E d k M
  have hA_le : ssActiveCount m E d ≤ P.length := by rw [hlen]; simp only [ssTotalSize_eq]; omega
  let aStar : Fin P.length := ⟨0, by rw [hlen]; simp [ssTotalSize_eq, ssActiveCount_eq]⟩
  have hsd_a : serialDictatorship p σ aStar = aStar := Fin.ext hwin
  have hpos_a : (σ.symm aStar).val = s := by
    have h1 : σ ⟨s, hpre.2.1⟩ = aStar := Fin.ext hpre.2.2
    simpa using (congrArg (fun x ↦ (σ.symm x).val) h1).symm
  have hbefore_mem : ∀ a : Fin P.length, (σ.symm a).val < s →
      (serialDictatorship p σ a).val ∈ ssActivePrefix m E d k a.val ∧
        (serialDictatorship p σ a).val ≠ 0 := by
    intro a ha
    have hlt_pos : (σ.symm a).val < (σ.symm aStar).val := hpos_a ▸ ha
    have hle := serialDictatorship_rank_le_of_lt p σ hlt_pos
    rw [hsd_a] at hle
    have hne : serialDictatorship p σ a ≠ aStar := fun h ↦ by
      have hinj := (serialDictatorship p σ).injective (h.trans hsd_a.symm)
      have := congrArg (fun x ↦ (σ.symm x).val) hinj; omega
    have hlt_rk : ((p a).symm (serialDictatorship p σ a)).val < ((p a).symm aStar).val :=
      lt_of_le_of_ne hle fun hEq ↦ hne ((p a).symm.injective (Fin.ext hEq))
    exact (ssRank_lt_zero_iff a (serialDictatorship p σ a)).mp hlt_rk
  have hbefore_in_tau : ∀ a : Fin P.length, (ha : (σ.symm a).val < s) →
      a.val = (τ.1 ⟨(σ.symm a).val, ha⟩).val := by
    intro a ha
    have h1 := (hpre.1 ⟨(σ.symm a).val, ha⟩).2
    have h2 : σ ⟨(σ.symm a).val, ha.trans hpre.2.1⟩ = a := by simp
    rw [h2] at h1; exact h1
  -- Step 1: Every `q_j = 1 + j` (`j < k`) is taken before `a*` by a vertex agent `u_v`
  have hq_taken : ∀ j : Fin k, ∃ v : Fin m,
      let uv : Fin P.length :=
        ⟨1 + v.val, by have := v.isLt; simp only [ssActiveCount_eq] at hA_le; omega⟩
      (σ.symm uv).val < s ∧ (serialDictatorship p σ uv).val = 1 + j.val := by
    intro j
    have hqj_lt : 1 + j.val < P.length := by
      have hcore : 1 + j.val < ssCoreItemCount m E d k := by
        simp only [ssCoreItemCount_eq]; have := j.isLt; omega
      have hle := ssCoreItemCount_le_ssTotalSize m E d k M; omega
    let qj : Fin P.length := ⟨1 + j.val, hqj_lt⟩
    have hqj_pref : (p aStar).symm qj < (p aStar).symm (serialDictatorship p σ aStar) := by
      rw [hsd_a]
      change ((p aStar).symm qj).val < ((p aStar).symm aStar).val
      refine (ssRank_lt_zero_iff aStar qj).mpr ⟨?_, by dsimp only [qj]; omega⟩
      dsimp only [aStar]
      rw [ssActivePrefix_eq]
      simp only [↓reduceIte, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl ⟨j.val, j.isLt, rfl⟩
    obtain ⟨b, hb_lt, hb_eq⟩ := serialDictatorship_taken_before p σ hqj_pref
    have hb_s : (σ.symm b).val < s := hpos_a ▸ hb_lt
    have hb_mem := (hbefore_mem b hb_s).1
    rw [hb_eq] at hb_mem
    have hb_ne0 : b.val ≠ 0 := by rw [hbefore_in_tau b hb_s]; exact τ.2.2 _
    have hb_v : b.val < 1 + m := mem_ssActivePrefix_itemQ_of_ne_zero j.isLt hb_ne0 hb_mem
    refine ⟨⟨b.val - 1, by omega⟩, ?_, ?_⟩
    · have heq : (⟨1 + (b.val - 1),
          by simp only [ssActiveCount_eq] at hA_le; omega⟩ : Fin P.length) =
          b := Fin.ext (by dsimp only; omega)
      rw [heq]; exact hb_s
    · have heq : (⟨1 + (b.val - 1),
          by simp only [ssActiveCount_eq] at hA_le; omega⟩ : Fin P.length) =
          b := Fin.ext (by dsimp only; omega)
      rw [heq, hb_eq]
  let U : Finset (Fin m) := Finset.univ.filter fun v : Fin m ↦
    let uv : Fin P.length :=
      ⟨1 + v.val, by have := v.isLt; simp only [ssActiveCount_eq] at hA_le; omega⟩
    (σ.symm uv).val < s ∧ 1 ≤ (serialDictatorship p σ uv).val ∧
      (serialDictatorship p σ uv).val < 1 + k
  have hU_card : U.card = k := by
    have hbij : U.card = (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_bij
        (fun v hv ↦
          let uv : Fin P.length :=
            ⟨1 + v.val, by have := v.isLt; simp only [ssActiveCount_eq] at hA_le; omega⟩
          ⟨(serialDictatorship p σ uv).val - 1, by
            have h := (Finset.mem_filter.mp hv).2; dsimp only [uv] at h ⊢; omega⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro v₁ hv₁ v₂ hv₂ hEq
        have h1 := (Finset.mem_filter.mp hv₁).2
        have h2 := (Finset.mem_filter.mp hv₂).2
        dsimp only at h1 h2
        have hval : (serialDictatorship p σ ⟨1 + v₁.val, by
              have := v₁.isLt; simp only [ssActiveCount_eq] at hA_le; omega⟩).val =
            (serialDictatorship p σ ⟨1 + v₂.val, by
              have := v₂.isLt; simp only [ssActiveCount_eq] at hA_le; omega⟩).val := by
          have := congrArg Fin.val hEq; dsimp only at this; omega
        have hinj := (serialDictatorship p σ).injective (Fin.ext hval)
        have := congrArg Fin.val hinj
        dsimp only at this
        exact Fin.ext (by omega)
      · intro j _
        obtain ⟨v, hv_lt, hv_eq⟩ := hq_taken j
        refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_lt, by omega, by
          have := j.isLt; omega⟩, Fin.ext (by dsimp only; omega)⟩
    simpa using hbij
  -- Step 2: Real edge forcing for every `v ∈ U`
  have hreal_forced : ∀ v ∈ U, ∀ (e : ℕ) (he : e < E.length),
      ((E.getD e (0, 0)).1 = v.val ∨ (E.getD e (0, 0)).2 = v.val) →
      let side := if (E.getD e (0, 0)).1 = v.val then 0 else 1
      let other := 1 - side
      let uv : Fin P.length :=
        ⟨1 + v.val, by have := v.isLt; simp only [ssActiveCount_eq] at hA_le; omega⟩
      let wSide : Fin P.length :=
        ⟨1 + m + 2 * e + side, by
          dsimp only [side]; simp only [ssActiveCount_eq] at hA_le; split_ifs <;> omega⟩
      let wOther : Fin P.length :=
        ⟨1 + m + 2 * e + other, by
          dsimp only [other, side]; simp only [ssActiveCount_eq] at hA_le; split_ifs <;> omega⟩
      (σ.symm wOther).val < (σ.symm wSide).val ∧ (σ.symm wSide).val < (σ.symm uv).val ∧
        (serialDictatorship p σ wOther).val = itemRealTop k e ∧
        (serialDictatorship p σ wSide).val = itemRealHalf k e side := by
    intro v hv e he hinc side other uv wSide wOther
    have hv_prop := (Finset.mem_filter.mp hv).2
    dsimp only at hv_prop
    have huv_s : (σ.symm uv).val < s := hv_prop.1
    have hside_lt : side < 2 := by dsimp only [side]; split_ifs <;> omega
    have hh_mem_vh : itemRealHalf k e side ∈ vertexHalfEdges m E d k v.val := by
      rw [vertexHalfEdges_eq]
      refine List.mem_append_left _ (List.mem_map.mpr ⟨e, ?_, ?_⟩)
      · refine List.mem_filter.mpr ⟨List.mem_range.mpr he, ?_⟩
        simp only [Bool.or_eq_true, beq_iff_eq]; exact hinc
      · dsimp only [side]; split_ifs with h1 h2 <;> simp_all
    have hh_ltP : itemRealHalf k e side < P.length := by
      have hcore := (vertexHalfEdges_nodup_and_bounds (m := m) (E := E) (d := d) (k := k)
        (v := v.val)).2 _ hh_mem_vh
      have hle := ssCoreItemCount_le_ssTotalSize m E d k M; omega
    let hItem : Fin P.length := ⟨itemRealHalf k e side, hh_ltP⟩
    have hh_pref_uv : (p uv).symm hItem < (p uv).symm (serialDictatorship p σ uv) := by
      change ((p uv).symm hItem).val < ((p uv).symm (serialDictatorship p σ uv)).val
      have hv1 : uv.val ≠ 0 := by dsimp only [uv]; omega
      have hv2 : uv.val < 1 + m := by dsimp only [uv]; have := v.isLt; omega
      have hsub : uv.val - 1 = v.val := by dsimp only [uv]; omega
      have hpref_uv : ssActivePrefix m E d k uv.val =
          vertexHalfEdges m E d k v.val ++ ((List.range k).map (1 + ·) ++ [0]) := by
        rw [ssActivePrefix_eq]; simp only [hv1, hv2, ↓reduceIte, hsub, List.append_assoc]
      have hmem1 : hItem.val ∈ ssActivePrefix m E d k uv.val := by
        rw [hpref_uv]; exact List.mem_append_left _ hh_mem_vh
      have hmem2 : (serialDictatorship p σ uv).val ∈ ssActivePrefix m E d k uv.val :=
        (hbefore_mem uv huv_s).1
      rw [ssRank_eq_idxOf_of_mem uv hItem hmem1, ssRank_eq_idxOf_of_mem uv _ hmem2,
        hpref_uv, List.idxOf_append_of_mem hh_mem_vh]
      have hnot_vh : (serialDictatorship p σ uv).val ∉ vertexHalfEdges m E d k v.val := by
        intro hmem_bad
        have hlo := (vertexHalfEdges_nodup_and_bounds (m := m) (E := E) (d := d) (k := k)
          (v := v.val)).2 _ hmem_bad
        dsimp only [uv] at hlo hv_prop
        omega
      have hlt1 : (vertexHalfEdges m E d k v.val).idxOf (itemRealHalf k e side) <
          (vertexHalfEdges m E d k v.val).length := List.idxOf_lt_length_of_mem hh_mem_vh
      have hge2 : (vertexHalfEdges m E d k v.val).length ≤
          (vertexHalfEdges m E d k v.val ++ ((List.range k).map (1 + ·) ++ [0])).idxOf
            (serialDictatorship p σ uv).val := by
        rw [List.idxOf_append_of_notMem hnot_vh]; omega
      omega
    obtain ⟨b, hb_lt, hb_eq⟩ := serialDictatorship_taken_before p σ hh_pref_uv
    have hb_s : (σ.symm b).val < s := hb_lt.trans huv_s
    have hb_mem := (hbefore_mem b hb_s).1
    rw [hb_eq] at hb_mem
    have hb_eq_wSide : b = wSide := by
      have hne_uv : b ≠ uv := fun h ↦ by rw [h] at hb_lt; omega
      rcases mem_ssActivePrefix_itemRealHalf he hside_lt hb_mem with hEq | ⟨h1, h2, hcase⟩
      · exact Fin.ext hEq
      · exfalso
        apply hne_uv
        apply Fin.ext
        dsimp only [uv]
        by_cases h1v : (E.getD e (0, 0)).1 = v.val
        · simp only [side, h1v, ↓reduceIte] at hcase
          rcases hcase with ⟨_, h1b⟩ | ⟨hbad, _, _⟩ <;> omega
        · simp only [side, h1v, ↓reduceIte] at hcase
          have h2v : (E.getD e (0, 0)).2 = v.val := hinc.resolve_left h1v
          rcases hcase with ⟨hbad, _⟩ | ⟨_, _, h2b⟩ <;> omega
    subst hb_eq_wSide
    have ht_ltP : itemRealTop k e < P.length := by
      have hcore : itemRealTop k e < ssCoreItemCount m E d k := by
        simp only [itemRealTop_eq, ssCoreItemCount_eq]; omega
      have hle := ssCoreItemCount_le_ssTotalSize m E d k M; omega
    let tItem : Fin P.length := ⟨itemRealTop k e, ht_ltP⟩
    have hpref_wSide : ssActivePrefix m E d k wSide.val =
        [itemRealTop k e, itemRealHalf k e side, 0] := by
      dsimp only [wSide]
      rw [ssActivePrefix_eq]
      have hc0 : ¬1 + m + 2 * e + side = 0 := by omega
      have hc1 : ¬1 + m + 2 * e + side < 1 + m := by omega
      have hc2 : 1 + m + 2 * e + side < 1 + m + 2 * E.length := by omega
      have hd : (1 + m + 2 * e + side - (1 + m)) / 2 = e := by omega
      have hm : (1 + m + 2 * e + side - (1 + m)) % 2 = side := by omega
      simp only [hc0, hc1, hc2, hd, hm, ↓reduceIte]
    have ht_pref_wSide : (p wSide).symm tItem < (p wSide).symm (serialDictatorship p σ wSide) := by
      rw [hb_eq]
      change ((p wSide).symm tItem).val < ((p wSide).symm hItem).val
      have hm1 : tItem.val ∈ ssActivePrefix m E d k wSide.val := by rw [hpref_wSide]; simp [tItem]
      have hm2 : hItem.val ∈ ssActivePrefix m E d k wSide.val := by rw [hpref_wSide]; simp [hItem]
      rw [ssRank_eq_idxOf_of_mem wSide tItem hm1, ssRank_eq_idxOf_of_mem wSide hItem hm2,
        hpref_wSide]
      have hne_th : itemRealTop k e ≠ itemRealHalf k e side := by
        simp only [itemRealTop_eq, itemRealHalf_eq]; omega
      dsimp only [tItem, hItem]
      rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hne_th, List.idxOf_cons_self]
      omega
    obtain ⟨c, hc_lt, hc_eq⟩ := serialDictatorship_taken_before p σ ht_pref_wSide
    have hc_s : (σ.symm c).val < s := hc_lt.trans hb_s
    have hc_mem := (hbefore_mem c hc_s).1
    rw [hc_eq] at hc_mem
    have hc_eq_wOther : c = wOther := by
      have hne_w : c ≠ wSide := fun h ↦ by rw [h] at hc_lt; omega
      rcases mem_ssActivePrefix_itemRealTop he hc_mem with h0 | h1
      · apply Fin.ext; dsimp only [wOther]
        have : side ≠ 0 := fun hs0 ↦ hne_w (Fin.ext (by dsimp only [wSide]; omega))
        omega
      · apply Fin.ext; dsimp only [wOther]
        have : side ≠ 1 := fun hs1 ↦ hne_w (Fin.ext (by dsimp only [wSide]; omega))
        omega
    subst hc_eq_wOther
    exact ⟨hc_lt, hb_lt, congrArg Fin.val hc_eq, congrArg Fin.val hb_eq⟩
  -- Step 3: Pad edge forcing for every `v ∈ U`
  have hpad_forced : ∀ v ∈ U, ∀ (q : ℕ) (hq : q < (padOwners m E d).length),
      (padOwners m E d).getD q 0 = v.val →
      let uv : Fin P.length :=
        ⟨1 + v.val, by have := v.isLt; simp only [ssActiveCount_eq] at hA_le; omega⟩
      let pw0 : Fin P.length :=
        ⟨1 + m + 2 * E.length + 2 * q, by simp only [ssActiveCount_eq] at hA_le; omega⟩
      let pw1 : Fin P.length :=
        ⟨1 + m + 2 * E.length + 2 * q + 1, by simp only [ssActiveCount_eq] at hA_le; omega⟩
      (σ.symm pw0).val < (σ.symm pw1).val ∧ (σ.symm pw1).val < (σ.symm uv).val ∧
        (serialDictatorship p σ pw0).val = itemPadTop k E.length q ∧
        (serialDictatorship p σ pw1).val = itemPadHalf k E.length q := by
    intro v hv q hq hown uv pw0 pw1
    have hv_prop := (Finset.mem_filter.mp hv).2
    dsimp only at hv_prop
    have huv_s : (σ.symm uv).val < s := hv_prop.1
    have hh_mem_vh : itemPadHalf k E.length q ∈ vertexHalfEdges m E d k v.val := by
      rw [vertexHalfEdges_eq]
      refine List.mem_append_right _ (List.mem_map.mpr ⟨q, ?_, rfl⟩)
      exact List.mem_filter.mpr ⟨List.mem_range.mpr hq, by simpa using hown⟩
    have hh_ltP : itemPadHalf k E.length q < P.length := by
      have hcore : itemPadHalf k E.length q < ssCoreItemCount m E d k := by
        simp only [itemPadHalf_eq, ssCoreItemCount_eq]; omega
      have hle := ssCoreItemCount_le_ssTotalSize m E d k M; omega
    let hItem : Fin P.length := ⟨itemPadHalf k E.length q, hh_ltP⟩
    have hh_pref_uv : (p uv).symm hItem < (p uv).symm (serialDictatorship p σ uv) := by
      change ((p uv).symm hItem).val < ((p uv).symm (serialDictatorship p σ uv)).val
      have hv1 : uv.val ≠ 0 := by dsimp only [uv]; omega
      have hv2 : uv.val < 1 + m := by dsimp only [uv]; have := v.isLt; omega
      have hsub : uv.val - 1 = v.val := by dsimp only [uv]; omega
      have hpref_uv : ssActivePrefix m E d k uv.val =
          vertexHalfEdges m E d k v.val ++ ((List.range k).map (1 + ·) ++ [0]) := by
        rw [ssActivePrefix_eq]; simp only [hv1, hv2, ↓reduceIte, hsub, List.append_assoc]
      have hmem1 : hItem.val ∈ ssActivePrefix m E d k uv.val := by
        rw [hpref_uv]; exact List.mem_append_left _ hh_mem_vh
      have hmem2 : (serialDictatorship p σ uv).val ∈ ssActivePrefix m E d k uv.val :=
        (hbefore_mem uv huv_s).1
      rw [ssRank_eq_idxOf_of_mem uv hItem hmem1, ssRank_eq_idxOf_of_mem uv _ hmem2,
        hpref_uv, List.idxOf_append_of_mem hh_mem_vh]
      have hnot_vh : (serialDictatorship p σ uv).val ∉ vertexHalfEdges m E d k v.val := by
        intro hmem_bad
        have hlo := (vertexHalfEdges_nodup_and_bounds (m := m) (E := E) (d := d) (k := k)
          (v := v.val)).2 _ hmem_bad
        dsimp only [uv] at hlo hv_prop
        omega
      have hlt1 : (vertexHalfEdges m E d k v.val).idxOf (itemPadHalf k E.length q) <
          (vertexHalfEdges m E d k v.val).length := List.idxOf_lt_length_of_mem hh_mem_vh
      have hge2 : (vertexHalfEdges m E d k v.val).length ≤
          (vertexHalfEdges m E d k v.val ++ ((List.range k).map (1 + ·) ++ [0])).idxOf
            (serialDictatorship p σ uv).val := by
        rw [List.idxOf_append_of_notMem hnot_vh]; omega
      omega
    obtain ⟨b, hb_lt, hb_eq⟩ := serialDictatorship_taken_before p σ hh_pref_uv
    have hb_s : (σ.symm b).val < s := hb_lt.trans huv_s
    have hb_mem := (hbefore_mem b hb_s).1
    rw [hb_eq] at hb_mem
    have hb_eq_pw1 : b = pw1 := by
      have hne_uv : b ≠ uv := fun h ↦ by rw [h] at hb_lt; omega
      rcases mem_ssActivePrefix_itemPadHalf hb_mem with hEq | ⟨h1, _, hown'⟩
      · exact Fin.ext hEq
      · exact absurd (Fin.ext (by dsimp only [uv]; omega)) hne_uv
    subst hb_eq_pw1
    have ht_ltP : itemPadTop k E.length q < P.length := by
      have hcore : itemPadTop k E.length q < ssCoreItemCount m E d k := by
        simp only [itemPadTop_eq, ssCoreItemCount_eq]; omega
      have hle := ssCoreItemCount_le_ssTotalSize m E d k M; omega
    let tItem : Fin P.length := ⟨itemPadTop k E.length q, ht_ltP⟩
    have hpref_pw1 : ssActivePrefix m E d k pw1.val =
        [itemPadTop k E.length q, itemPadHalf k E.length q, 0] := by
      dsimp only [pw1]
      rw [ssActivePrefix_eq]
      have hc0 : ¬1 + m + 2 * E.length + 2 * q + 1 = 0 := by omega
      have hc1 : ¬1 + m + 2 * E.length + 2 * q + 1 < 1 + m := by omega
      have hc2 : ¬1 + m + 2 * E.length + 2 * q + 1 < 1 + m + 2 * E.length := by omega
      have hc3 : 1 + m + 2 * E.length + 2 * q + 1 <
          1 + m + 2 * E.length + 2 * (padOwners m E d).length := by omega
      have hmod : ¬(1 + m + 2 * E.length + 2 * q + 1 - (1 + m + 2 * E.length)) % 2 = 0 := by omega
      have hdiv : (1 + m + 2 * E.length + 2 * q + 1 - (1 + m + 2 * E.length)) / 2 = q := by omega
      simp only [hc0, hc1, hc2, hc3, hmod, hdiv, ↓reduceIte]
    have ht_pref_pw1 : (p pw1).symm tItem < (p pw1).symm (serialDictatorship p σ pw1) := by
      rw [hb_eq]
      change ((p pw1).symm tItem).val < ((p pw1).symm hItem).val
      have hm1 : tItem.val ∈ ssActivePrefix m E d k pw1.val := by rw [hpref_pw1]; simp [tItem]
      have hm2 : hItem.val ∈ ssActivePrefix m E d k pw1.val := by rw [hpref_pw1]; simp [hItem]
      rw [ssRank_eq_idxOf_of_mem pw1 tItem hm1, ssRank_eq_idxOf_of_mem pw1 hItem hm2, hpref_pw1]
      have hne_th : itemPadTop k E.length q ≠ itemPadHalf k E.length q := by
        simp only [itemPadTop_eq, itemPadHalf_eq]; omega
      dsimp only [tItem, hItem]
      rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hne_th, List.idxOf_cons_self]
      omega
    obtain ⟨c, hc_lt, hc_eq⟩ := serialDictatorship_taken_before p σ ht_pref_pw1
    have hc_s : (σ.symm c).val < s := hc_lt.trans hb_s
    have hc_mem := (hbefore_mem c hc_s).1
    rw [hc_eq] at hc_mem
    have hc_eq_pw0 : c = pw0 := by
      have hne_w : c ≠ pw1 := fun h ↦ by rw [h] at hc_lt; omega
      rcases mem_ssActivePrefix_itemPadTop hc_mem with h0 | h1
      · exact Fin.ext h0
      · exact absurd (Fin.ext h1) hne_w
    subst hc_eq_pw0
    exact ⟨hc_lt, hb_lt, congrArg Fin.val hc_eq, congrArg Fin.val hb_eq⟩
  -- Step 4: Deduce `IsIndepSet m E U`
  have hU_indep : IsIndepSet m E U := by
    intro edge hedge
    rintro ⟨hu, hv, huU, hvU⟩
    have hidx : E.idxOf edge < E.length := List.idxOf_lt_length_of_mem hedge
    have hget : E.getD (E.idxOf edge) (0, 0) = edge := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some,
        List.getElem_idxOf hidx]
    have h1 := hreal_forced ⟨edge.1, hu⟩ huU (E.idxOf edge) hidx (Or.inl (by rw [hget]))
    have h2 := hreal_forced ⟨edge.2, hv⟩ hvU (E.idxOf edge) hidx (Or.inr (by rw [hget]))
    have hne12 : edge.1 ≠ edge.2 := by have := hG.bounds edge hedge; omega
    simp only [hget, ↓reduceIte, hne12] at h1 h2
    have heq_val : itemRealHalf k (E.idxOf edge) 0 = itemRealTop k (E.idxOf edge) :=
      h1.2.2.2.symm.trans h2.2.2.1
    simp only [itemRealHalf_eq, itemRealTop_eq] at heq_val
    omega
  -- Step 5: Every element of `vertexBlock m E d v` (`v ∈ U`) appears in `τ` with required order
  have hpair_info : ∀ v ∈ U, ∀ r : Fin d,
      let f1 : Fin P.length := ⟨(pairFirst hG v r).val, (pairFirst hG v r).isLt.trans_le hA_le⟩
      let f2 : Fin P.length := ⟨(pairSecond hG v r).val, (pairSecond hG v r).isLt.trans_le hA_le⟩
      let uv : Fin P.length :=
        ⟨1 + v.val, by have := v.isLt; simp only [ssActiveCount_eq] at hA_le; omega⟩
      (σ.symm f1).val < (σ.symm f2).val ∧ (σ.symm f2).val < (σ.symm uv).val := by
    intro v hv r f1 f2 uv
    obtain ⟨h1v, h2v⟩ := blockElem_pair_vals hG v r
    have hr' : r.val < (vertexPairs m E d v.val).length := by
      rw [vertexPairs_length hG v.isLt]; exact r.isLt
    set pr := (vertexPairs m E d v.val)[r.val]'hr'
    have hmem : pr ∈ vertexPairs m E d v.val := List.getElem_mem hr'
    simp only [vertexPairs_eq, List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
      Bool.or_eq_true, beq_iff_eq] at hmem
    rcases hmem with ⟨e, ⟨he, hinc⟩, hEq⟩ | ⟨q, ⟨hq, hown⟩, hEq⟩
    · have hf := hreal_forced v hv e he hinc
      by_cases h1 : (E.getD e (0, 0)).1 = v.val
      · simp only [h1, ↓reduceIte] at hEq hf
        have hf1 : f1 = ⟨1 + m + 2 * e + 1, by simp only [ssActiveCount_eq] at hA_le; omega⟩ :=
          Fin.ext (by dsimp only [f1]; rw [h1v, ← hEq])
        have hf2 : f2 = ⟨1 + m + 2 * e + 0, by simp only [ssActiveCount_eq] at hA_le; omega⟩ :=
          Fin.ext (by dsimp only [f2]; rw [h2v, ← hEq]; simp)
        rw [hf1, hf2]; exact ⟨hf.1, hf.2.1⟩
      · simp only [h1, ↓reduceIte] at hEq hf
        have hf1 : f1 = ⟨1 + m + 2 * e + 0, by simp only [ssActiveCount_eq] at hA_le; omega⟩ :=
          Fin.ext (by dsimp only [f1]; rw [h1v, ← hEq]; simp)
        have hf2 : f2 = ⟨1 + m + 2 * e + 1, by simp only [ssActiveCount_eq] at hA_le; omega⟩ :=
          Fin.ext (by dsimp only [f2]; rw [h2v, ← hEq])
        rw [hf1, hf2]; exact ⟨hf.1, hf.2.1⟩
    · have hf := hpad_forced v hv q hq hown
      have hf1 : f1 = ⟨1 + m + 2 * E.length + 2 * q, by
          simp only [ssActiveCount_eq] at hA_le; omega⟩ :=
        Fin.ext (by dsimp only [f1]; rw [h1v, ← hEq])
      have hf2 : f2 = ⟨1 + m + 2 * E.length + 2 * q + 1, by
          simp only [ssActiveCount_eq] at hA_le; omega⟩ :=
        Fin.ext (by dsimp only [f2]; rw [h2v, ← hEq])
      rw [hf1, hf2]; exact ⟨hf.1, hf.2.1⟩
  refine ⟨U, hU_card, hU_indep, ?_, ?_⟩
  · intro a ha
    rw [Finset.mem_biUnion] at ha
    rcases ha with ⟨v, hvU, hav⟩
    have hv_ltP : 1 + v.val < P.length := by
      have := v.isLt; simp only [ssActiveCount_eq] at hA_le; omega
    have hv_s : (σ.symm ⟨1 + v.val, hv_ltP⟩).val < s :=
      (Finset.mem_filter.mp hvU).2.1
    let idx := (blockElem hG v).symm ⟨a, hav⟩
    have ha_eq : a = (blockElem hG v idx).1 := by simp [idx]
    have ha_s : (σ.symm ⟨a.val, a.isLt.trans_le hA_le⟩).val < s := by
      by_cases hlast : idx.val = 2 * d
      · have hval : a.val = 1 + v.val := by
          rw [ha_eq, show idx = ⟨2 * d, by omega⟩ from Fin.ext hlast, blockElem_last_val hG v]
        have heqF : (⟨a.val, a.isLt.trans_le hA_le⟩ : Fin P.length) = ⟨1 + v.val, hv_ltP⟩ :=
          Fin.ext hval
        rw [heqF]; exact hv_s
      · have hlt : idx.val < 2 * d := by have := idx.isLt; omega
        let r : Fin d := ⟨idx.val / 2, by omega⟩
        have hpi := hpair_info v hvU r
        by_cases hmod : idx.val % 2 = 0
        · have hidx_eq : idx = ⟨2 * r.val, by omega⟩ := Fin.ext (by dsimp only [r]; omega)
          have hval : a.val = (pairFirst hG v r).val := by rw [ha_eq, hidx_eq]; rfl
          have heqF : (⟨a.val, a.isLt.trans_le hA_le⟩ : Fin P.length) =
              ⟨(pairFirst hG v r).val, (pairFirst hG v r).isLt.trans_le hA_le⟩ := Fin.ext hval
          rw [heqF]; exact hpi.1.trans (hpi.2.trans hv_s)
        · have hidx_eq : idx = ⟨2 * r.val + 1, by omega⟩ := Fin.ext (by dsimp only [r]; omega)
          have hval : a.val = (pairSecond hG v r).val := by rw [ha_eq, hidx_eq]; rfl
          have heqF : (⟨a.val, a.isLt.trans_le hA_le⟩ : Fin P.length) =
              ⟨(pairSecond hG v r).val, (pairSecond hG v r).isLt.trans_le hA_le⟩ := Fin.ext hval
          rw [heqF]; exact hpi.2.trans hv_s
    refine Finset.mem_image.mpr ⟨⟨(σ.symm ⟨a.val, a.isLt.trans_le hA_le⟩).val, ha_s⟩,
      Finset.mem_univ _, Fin.ext (hbefore_in_tau _ ha_s).symm⟩
  · intro v hvU
    have hpos_tau : ∀ (t : Fin s),
        (σ.symm ⟨(τ.1 t).val, (τ.1 t).isLt.trans_le hA_le⟩).val = t.val := by
      intro t
      have h1 : σ ⟨t.val, (hpre.1 t).1⟩ = ⟨(τ.1 t).val, (τ.1 t).isLt.trans_le hA_le⟩ :=
        Fin.ext (hpre.1 t).2
      simpa using (congrArg (fun x ↦ (σ.symm x).val) h1).symm
    refine ⟨fun t₁ t₂ r h1 h2 ↦ ?_, fun t₁ t₂ j h1 h2 ↦ ?_⟩
    · have hpi := hpair_info v hvU r
      rw [← hpos_tau t₁, ← hpos_tau t₂]
      simp only [h1, h2]
      exact hpi.1
    · have hlt : j.val < 2 * d := j.isLt
      let r : Fin d := ⟨j.val / 2, by omega⟩
      have hpi := hpair_info v hvU r
      rw [← hpos_tau t₁, ← hpos_tau t₂]
      have h2_val : (τ.1 t₂).val = 1 + v.val := by rw [h2, blockElem_last_val hG v]
      have hf2 : (⟨(τ.1 t₂).val, (τ.1 t₂).isLt.trans_le hA_le⟩ : Fin P.length) =
          ⟨1 + v.val, by have := v.isLt; simp only [ssActiveCount_eq] at hA_le; omega⟩ :=
        Fin.ext h2_val
      rw [hf2]
      by_cases hmod : j.val % 2 = 0
      · have hj_eq : (⟨j.val, by omega⟩ : Fin (2 * d + 1)) = ⟨2 * r.val, by omega⟩ :=
          Fin.ext (by dsimp only [r]; omega)
        have h1_val : (τ.1 t₁).val = (pairFirst hG v r).val := by rw [h1, hj_eq]; rfl
        have hf1 : (⟨(τ.1 t₁).val, (τ.1 t₁).isLt.trans_le hA_le⟩ : Fin P.length) =
            ⟨(pairFirst hG v r).val, (pairFirst hG v r).isLt.trans_le hA_le⟩ := Fin.ext h1_val
        rw [hf1]; exact hpi.1.trans hpi.2
      · have hj_eq : (⟨j.val, by omega⟩ : Fin (2 * d + 1)) = ⟨2 * r.val + 1, by omega⟩ :=
          Fin.ext (by dsimp only [r]; omega)
        have h1_val : (τ.1 t₁).val = (pairSecond hG v r).val := by rw [h1, hj_eq]; rfl
        have hf1 : (⟨(τ.1 t₁).val, (τ.1 t₁).isLt.trans_le hA_le⟩ : Fin P.length) =
            ⟨(pairSecond hG v r).val, (pairSecond hG v r).isLt.trans_le hA_le⟩ := Fin.ext h1_val
        rw [hf1]; exact hpi.2

/-- Every prefix strictly shorter than `ssMinPrefix d k = k * (2 * d + 1)` has coefficient `0`. -/
theorem ssPrefixCoeff_eq_zero_of_lt {m : ℕ} {E : List (ℕ × ℕ)} {d k s : ℕ}
    (hG : ValidGraph m E d) (hs : s < ssMinPrefix d k) :
    ssPrefixCoeff m E d k s = 0 := by
  classical
  rw [ssPrefixCoeff_eq_card_filter]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro τ _ hgood
  obtain ⟨U, hU_card, hU_ind, hsub, _⟩ := ss_necessary hG hgood
  have hbi_card : (U.biUnion (vertexBlock m E d)).card = ssMinPrefix d k := by
    rw [Finset.card_biUnion (fun v₁ hv₁ v₂ hv₂ hne ↦
      vertexBlock_disjoint_of_isIndepSet hG hU_ind hv₁ hv₂ hne)]
    simp [vertexBlock_card hG, hU_card, ssMinPrefix_eq]
  have himg_card : (Finset.univ.image τ.1).card = s := by
    rw [Finset.card_image_of_injective _ τ.2.1]; simp
  have hle := Finset.card_le_card hsub
  omega

/-- If `ssActiveCount m E d ≤ ssMinPrefix d k`, no independent set of size `k` exists. -/
theorem cardIndepSets_eq_zero_of_activeCount_le {m : ℕ} {E : List (ℕ × ℕ)} {d k : ℕ}
    (hG : ValidGraph m E d) (hge : ssActiveCount m E d ≤ ssMinPrefix d k) :
    cardIndepSets m E k = 0 := by
  classical
  rw [cardIndepSets_eq_card_filter]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro U _ ⟨hU_card, hU_ind⟩
  have hbi_card : (U.biUnion (vertexBlock m E d)).card = ssMinPrefix d k := by
    rw [Finset.card_biUnion (fun v₁ hv₁ v₂ hv₂ hne ↦
      vertexBlock_disjoint_of_isIndepSet hG hU_ind hv₁ hv₂ hne)]
    simp [vertexBlock_card hG, hU_card, ssMinPrefix_eq]
  have h0not : (⟨0, by simp [ssActiveCount_eq]⟩ : Fin (ssActiveCount m E d)) ∉
      U.biUnion (vertexBlock m E d) := by
    rw [Finset.mem_biUnion]
    rintro ⟨v, _, hv⟩
    have hmem := (Finset.mem_filter.mp hv).2
    have hpos := (vertexBlockList_bounds v.isLt _ hmem).1
    dsimp only at hpos; omega
  have hsub : U.biUnion (vertexBlock m E d) ⊆
      Finset.univ.erase ⟨0, by simp [ssActiveCount_eq]⟩ := fun x hx ↦
    Finset.mem_erase.mpr ⟨fun hEq ↦ h0not (hEq ▸ hx), Finset.mem_univ _⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hle
  have hA_pos : 0 < ssActiveCount m E d := by simp [ssActiveCount_eq]
  omega

/-- Sufficiency: if `τ` of length `s_min < A_cnt` satisfies `IsValidPrefixFor hG U τ` for an
independent set `U` of size `k`, then `IsGoodPrefix m E d k (ssMinPrefix d k) τ` holds. -/
lemma ss_sufficient {m : ℕ} {E : List (ℕ × ℕ)} {d k : ℕ}
    (hG : ValidGraph m E d) (hs_lt : ssMinPrefix d k < ssActiveCount m E d)
    {U : Finset (Fin m)} (hU_card : U.card = k) (hU_ind : IsIndepSet m E U)
    {τ : ActivePrefix (ssActiveCount m E d) (ssMinPrefix d k)}
    (hval : IsValidPrefixFor hG U τ) :
    IsGoodPrefix m E d k (ssMinPrefix d k) τ := by
  classical
  let P := isRsdProfileTable m E d k 0
  let p := profileOfTable P
  have hlen : P.length = ssTotalSize m E d k 0 := isRsdProfileTable_length m E d k 0
  have hA_le : ssActiveCount m E d ≤ P.length := by rw [hlen]; simp only [ssTotalSize_eq]; omega
  have hcard_pos :
      0 < (Finset.univ.filter fun σ : Equiv.Perm (Fin P.length) ↦ HasPrefix τ σ).card := by
    rw [card_perms_with_prefix hA_le hs_lt τ]
    exact Nat.factorial_pos _
  obtain ⟨σ, hσ⟩ := Finset.card_pos.mp hcard_pos
  have hpre : HasPrefix τ σ := (Finset.mem_filter.mp hσ).2
  refine ⟨0, σ, hpre, ?_⟩
  let s := ssMinPrefix d k
  let aStar : Fin P.length := ⟨0, by rw [hlen]; simp [ssTotalSize_eq, ssActiveCount_eq]⟩
  have hpos_a : (σ.symm aStar).val = s := by
    have h1 : σ ⟨s, hpre.2.1⟩ = aStar := Fin.ext hpre.2.2
    simpa using (congrArg (fun x ↦ (σ.symm x).val) h1).symm
  have hmem_bi : ∀ t : Fin s, τ.1 t ∈ U.biUnion (vertexBlock m E d) := fun t ↦
    hval.1 ▸ Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
  have hσ_slot : ∀ t : Fin s, (σ ⟨t.val, (hpre.1 t).1⟩).val = (τ.1 t).val := fun t ↦ (hpre.1 t).2
  -- Trace what every agent at slot `u < s` receives
  have htrace : ∀ (u : ℕ) (hu : u < s),
      let a := σ ⟨u, (hpre.1 ⟨u, hu⟩).1⟩
      let x := serialDictatorship p σ a
      (∀ v ∈ U, ∀ r : Fin d,
        a.val = (pairFirst hG v r).val →
          let pr := (vertexPairs m E d v.val)[r.val]'(by
            rw [vertexPairs_length hG v.isLt]; exact r.isLt)
          (∀ e < E.length, (pr.1 = 1 + m + 2 * e ∨ pr.1 = 1 + m + 2 * e + 1) →
            x.val = itemRealTop k e) ∧
          (∀ q < (padOwners m E d).length, pr.1 = 1 + m + 2 * E.length + 2 * q →
            x.val = itemPadTop k E.length q)) ∧
      (∀ v ∈ U, ∀ r : Fin d,
        a.val = (pairSecond hG v r).val →
          let pr := (vertexPairs m E d v.val)[r.val]'(by
            rw [vertexPairs_length hG v.isLt]; exact r.isLt)
          (∀ e < E.length, ∀ side < 2, pr.2 = 1 + m + 2 * e + side →
            x.val = itemRealHalf k e side) ∧
          (∀ q < (padOwners m E d).length, pr.2 = 1 + m + 2 * E.length + 2 * q + 1 →
            x.val = itemPadHalf k E.length q)) ∧
      (∀ v ∈ U, a.val = 1 + v.val → 1 ≤ x.val ∧ x.val < 1 + k) := by
    intro u
    induction u using Nat.strongRecOn with
    | ind u ih =>
      intro hu
      let t : Fin s := ⟨u, hu⟩
      let a := σ ⟨u, (hpre.1 t).1⟩
      let x := serialDictatorship p σ a
      have ha_eq : a.val = (τ.1 t).val := hσ_slot t
      have hprev_item : ∀ (u' : ℕ) (hu' : u' < u),
          let a' := σ ⟨u', (hpre.1 ⟨u', hu'.trans hu⟩).1⟩
          let x' := serialDictatorship p σ a'
          (∃ v ∈ U, ∃ r : Fin d, a'.val = (pairFirst hG v r).val ∧
            ((∃ e < E.length, (a'.val = 1 + m + 2 * e ∨ a'.val = 1 + m + 2 * e + 1) ∧
                x'.val = itemRealTop k e) ∨
             (∃ q < (padOwners m E d).length, a'.val = 1 + m + 2 * E.length + 2 * q ∧
                x'.val = itemPadTop k E.length q))) ∨
          (∃ v ∈ U, ∃ r : Fin d, a'.val = (pairSecond hG v r).val ∧
            ((∃ e < E.length, ∃ side < 2, a'.val = 1 + m + 2 * e + side ∧
                x'.val = itemRealHalf k e side) ∨
             (∃ q < (padOwners m E d).length, a'.val = 1 + m + 2 * E.length + 2 * q + 1 ∧
                x'.val = itemPadHalf k E.length q))) ∨
          (∃ v ∈ U, a'.val = 1 + v.val ∧ 1 ≤ x'.val ∧ x'.val < 1 + k) := by
        intro u' hu' a' x'
        have hrec := ih u' hu' (hu'.trans hu)
        have hmem' := hmem_bi ⟨u', hu'.trans hu⟩
        rw [Finset.mem_biUnion] at hmem'
        rcases hmem' with ⟨v, hvU, hav⟩
        let idx := (blockElem hG v).symm ⟨τ.1 ⟨u', hu'.trans hu⟩, hav⟩
        have hidx_eq : a'.val = ((blockElem hG v idx).1).val := by
          rw [hσ_slot ⟨u', hu'.trans hu⟩]; simp [idx]
        by_cases hlast : idx.val = 2 * d
        · refine Or.inr (Or.inr ⟨v, hvU, ?_, ?_⟩)
          · rw [hidx_eq, show idx = ⟨2 * d, by omega⟩ from Fin.ext hlast, blockElem_last_val hG v]
          · exact hrec.2.2 v hvU (by
              rw [hidx_eq, show idx = ⟨2 * d, by omega⟩ from Fin.ext hlast,
                blockElem_last_val hG v])
        · have hlt : idx.val < 2 * d := by have := idx.isLt; omega
          let r : Fin d := ⟨idx.val / 2, by omega⟩
          have hr' : r.val < (vertexPairs m E d v.val).length := by
            rw [vertexPairs_length hG v.isLt]; exact r.isLt
          set pr := (vertexPairs m E d v.val)[r.val]'hr'
          have hmemP : pr ∈ vertexPairs m E d v.val := List.getElem_mem hr'
          simp only [vertexPairs_eq, List.mem_append, List.mem_map, List.mem_filter,
            List.mem_range] at hmemP
          obtain ⟨h1v, h2v⟩ := blockElem_pair_vals hG v r
          by_cases hmod : idx.val % 2 = 0
          · have hidx_eq' : idx = ⟨2 * r.val, by omega⟩ := Fin.ext (by dsimp only [r]; omega)
            have ha1 : a'.val = (pairFirst hG v r).val := by rw [hidx_eq, hidx_eq']; rfl
            refine Or.inl ⟨v, hvU, r, ha1, ?_⟩
            rcases hmemP with ⟨e, ⟨he, _⟩, hEq⟩ | ⟨q, ⟨hq, _⟩, hEq⟩
            · dsimp only [pr] at hEq
              refine Or.inl ⟨e, he, ?_, ?_⟩
              · rw [ha1, h1v, ← hEq]; split_ifs <;> simp
              · exact (hrec.1 v hvU r ha1).1 e he (by rw [← hEq]; split_ifs <;> simp)
            · dsimp only [pr] at hEq
              refine Or.inr ⟨q, hq, ?_, ?_⟩
              · rw [ha1, h1v, ← hEq]
              · exact (hrec.1 v hvU r ha1).2 q hq (by rw [← hEq])
          · have hidx_eq' : idx = ⟨2 * r.val + 1, by omega⟩ := Fin.ext (by dsimp only [r]; omega)
            have ha2 : a'.val = (pairSecond hG v r).val := by rw [hidx_eq, hidx_eq']; rfl
            refine Or.inr (Or.inl ⟨v, hvU, r, ha2, ?_⟩)
            rcases hmemP with ⟨e, ⟨he, _⟩, hEq⟩ | ⟨q, ⟨hq, _⟩, hEq⟩
            · dsimp only [pr] at hEq
              refine Or.inl ⟨e, he, ?_⟩
              split_ifs at hEq with hc
              · exact ⟨0, by omega, by rw [ha2, h2v, ← hEq]; simp,
                  (hrec.2.1 v hvU r ha2).1 e he 0 (by omega) (by rw [← hEq]; simp)⟩
              · exact ⟨1, by omega, by rw [ha2, h2v, ← hEq],
                  (hrec.2.1 v hvU r ha2).1 e he 1 (by omega) (by rw [← hEq])⟩
            · dsimp only [pr] at hEq
              refine Or.inr ⟨q, hq, by rw [ha2, h2v, ← hEq],
                (hrec.2.1 v hvU r ha2).2 q hq (by rw [← hEq])⟩
      refine ⟨?_, ?_, ?_⟩
      · -- Role 1: `a = pairFirst v r` takes top item at rank `0`
        intro v hvU r ha1 pr
        obtain ⟨h1v, _⟩ := blockElem_pair_vals hG v r
        refine ⟨fun e he hpr1 ↦ ?_, fun q hq hpr1 ↦ ?_⟩
        · have ht_ltP : itemRealTop k e < P.length := by
            have hcore : itemRealTop k e < ssCoreItemCount m E d k := by
              simp only [itemRealTop_eq, ssCoreItemCount_eq]; omega
            have hle := ssCoreItemCount_le_ssTotalSize m E d k 0; omega
          let tItem : Fin P.length := ⟨itemRealTop k e, ht_ltP⟩
          by_contra hne
          have ha_side : a.val = 1 + m + 2 * e ∨ a.val = 1 + m + 2 * e + 1 := by
            rw [ha1, h1v]; exact hpr1
          have hpref_a : ssActivePrefix m E d k a.val =
              [itemRealTop k e, itemRealHalf k e ((a.val - (1 + m)) % 2), 0] := by
            rw [ssActivePrefix_eq]
            have hc0 : ¬a.val = 0 := by omega
            have hc1 : ¬a.val < 1 + m := by omega
            have hc2 : a.val < 1 + m + 2 * E.length := by omega
            have hd : (a.val - (1 + m)) / 2 = e := by omega
            simp only [hc0, hc1, hc2, hd, ↓reduceIte]
          have hrk0 : ((p a).symm tItem).val = 0 := by
            have hm : tItem.val ∈ ssActivePrefix m E d k a.val := by rw [hpref_a]; simp [tItem]
            rw [ssRank_eq_idxOf_of_mem a tItem hm, hpref_a]; simp [tItem]
          have hlt_rk : (p a).symm tItem < (p a).symm x := by
            change ((p a).symm tItem).val < ((p a).symm x).val
            rw [hrk0]
            exact Nat.pos_of_ne_zero fun h0 ↦ hne (congrArg Fin.val ((p a).symm.injective
              (Fin.ext (h0.trans hrk0.symm))))
          obtain ⟨b, hb_lt, hb_eq⟩ := serialDictatorship_taken_before p σ hlt_rk
          have hu' : (σ.symm b).val < u := by simpa [a] using hb_lt
          have hb_apply : σ ⟨(σ.symm b).val, (hpre.1 ⟨(σ.symm b).val, hu'.trans hu⟩).1⟩ = b := by
            simp
          have hcl := hprev_item (σ.symm b).val hu'
          dsimp only at hcl
          rw [hb_apply, hb_eq] at hcl
          rcases hcl with ⟨v', hv'U, r', hb_f1, (⟨e', he', hb_e', hEq⟩ | ⟨q', _, _, hEq⟩)⟩ |
              ⟨_, _, _, _, (⟨_, _, _, _, _, hEq⟩ | ⟨_, _, _, hEq⟩)⟩ | ⟨_, _, _, _, hhi⟩
          · have he'_eq : e' = e := by
              dsimp only [tItem] at hEq; simp only [itemRealTop_eq] at hEq; omega
            subst he'_eq
            have hb_pair : b.val = pr.1 ∨ b.val = pr.2 := by
              have hpr_mem : pr ∈ vertexPairs m E d v.val := List.getElem_mem _
              simp only [vertexPairs_eq, List.mem_append, List.mem_map, List.mem_filter,
                List.mem_range] at hpr_mem
              rcases hpr_mem with ⟨e₂, _, hEq2⟩ | ⟨_, _, hEq2⟩
              · split_ifs at hEq2 <;> rw [← hEq2] at hpr1 ⊢ <;> dsimp only at hpr1 ⊢ <;> omega
              · rw [← hEq2] at hpr1; dsimp only at hpr1; omega
            have hb_in_v : τ.1 ⟨(σ.symm b).val, hu'.trans hu⟩ ∈ vertexBlock m E d v := by
              rw [mem_vertexBlock_iff]
              have hb_val : (τ.1 ⟨(σ.symm b).val, hu'.trans hu⟩).val = b.val := by
                have := hσ_slot ⟨(σ.symm b).val, hu'.trans hu⟩
                rw [hb_apply] at this; exact this.symm
              rw [hb_val, vertexBlockList_eq]
              refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨pr, List.getElem_mem _, ?_⟩)
              simp [hb_pair]
            have hvv' : v' = v := by
              by_contra hne_vv'
              have hdisj := vertexBlock_disjoint_of_isIndepSet hG hU_ind hv'U hvU hne_vv'
              have hb_in_v' : τ.1 ⟨(σ.symm b).val, hu'.trans hu⟩ ∈ vertexBlock m E d v' := by
                have : τ.1 ⟨(σ.symm b).val, hu'.trans hu⟩ = pairFirst hG v' r' := by
                  apply Fin.ext
                  have := hσ_slot ⟨(σ.symm b).val, hu'.trans hu⟩
                  rw [hb_apply] at this; exact this.symm.trans hb_f1
                rw [this]; exact pairFirst_mem hG v' r'
              exact Finset.disjoint_left.mp hdisj hb_in_v' hb_in_v
            rw [hvv'] at hb_f1
            rcases hb_pair with h1 | h2
            · have hba : b = a := Fin.ext (h1.trans (h1v.symm.trans ha1.symm))
              rw [hba] at hb_lt; omega
            · have hbij := (blockElem hG v).injective
                (Subtype.ext (Fin.ext
                  (hb_f1.symm.trans (h2.trans (blockElem_pair_vals hG v r).2.symm))))
              have hval := congrArg Fin.val hbij
              dsimp only at hval
              omega
          · dsimp only [tItem] at hEq; simp only [itemRealTop_eq, itemPadTop_eq] at hEq; omega
          · dsimp only [tItem] at hEq; simp only [itemRealTop_eq, itemRealHalf_eq] at hEq; omega
          · dsimp only [tItem] at hEq; simp only [itemRealTop_eq, itemPadHalf_eq] at hEq; omega
          · dsimp only [tItem] at hhi; simp only [itemRealTop_eq] at hhi; omega
        · have ht_ltP : itemPadTop k E.length q < P.length := by
            have hcore : itemPadTop k E.length q < ssCoreItemCount m E d k := by
              simp only [itemPadTop_eq, ssCoreItemCount_eq]; omega
            have hle := ssCoreItemCount_le_ssTotalSize m E d k 0; omega
          let tItem : Fin P.length := ⟨itemPadTop k E.length q, ht_ltP⟩
          by_contra hne
          have ha_val : a.val = 1 + m + 2 * E.length + 2 * q := by rw [ha1, h1v]; exact hpr1
          have hpref_a : ssActivePrefix m E d k a.val = [itemPadTop k E.length q, 0] := by
            rw [ssActivePrefix_eq]
            have hc0 : ¬a.val = 0 := by omega
            have hc1 : ¬a.val < 1 + m := by omega
            have hc2 : ¬a.val < 1 + m + 2 * E.length := by omega
            have hc3 : a.val < 1 + m + 2 * E.length + 2 * (padOwners m E d).length := by omega
            have hmod : (a.val - (1 + m + 2 * E.length)) % 2 = 0 := by omega
            have hdiv : (a.val - (1 + m + 2 * E.length)) / 2 = q := by omega
            simp only [hc0, hc1, hc2, hc3, hmod, hdiv, ↓reduceIte]
          have hrk0 : ((p a).symm tItem).val = 0 := by
            have hm : tItem.val ∈ ssActivePrefix m E d k a.val := by rw [hpref_a]; simp [tItem]
            rw [ssRank_eq_idxOf_of_mem a tItem hm, hpref_a]; simp [tItem]
          have hlt_rk : (p a).symm tItem < (p a).symm x := by
            change ((p a).symm tItem).val < ((p a).symm x).val
            rw [hrk0]
            exact Nat.pos_of_ne_zero fun h0 ↦ hne (congrArg Fin.val ((p a).symm.injective
              (Fin.ext (h0.trans hrk0.symm))))
          obtain ⟨b, hb_lt, hb_eq⟩ := serialDictatorship_taken_before p σ hlt_rk
          have hu' : (σ.symm b).val < u := by simpa [a] using hb_lt
          have hb_apply : σ ⟨(σ.symm b).val, (hpre.1 ⟨(σ.symm b).val, hu'.trans hu⟩).1⟩ = b := by
            simp
          have hcl := hprev_item (σ.symm b).val hu'
          dsimp only at hcl
          rw [hb_apply, hb_eq] at hcl
          rcases hcl with ⟨_, _, _, _, (⟨e', he', _, hEq⟩ | ⟨q', _, hb_q', hEq⟩)⟩ |
              ⟨_, _, _, _, (⟨e', he', side', hside', _, hEq⟩ | ⟨_, _, _, hEq⟩)⟩ | ⟨_, _, _, _, hhi⟩
          · dsimp only [tItem] at hEq; simp only [itemRealTop_eq, itemPadTop_eq] at hEq; omega
          · have hq'_eq : q' = q := by
              dsimp only [tItem] at hEq; simp only [itemPadTop_eq] at hEq; omega
            subst hq'_eq
            have hba : b = a := Fin.ext (hb_q'.trans ha_val.symm)
            rw [hba] at hb_lt; omega
          · dsimp only [tItem] at hEq; simp only [itemRealHalf_eq, itemPadTop_eq] at hEq; omega
          · dsimp only [tItem] at hEq; simp only [itemPadHalf_eq, itemPadTop_eq] at hEq; omega
          · dsimp only [tItem] at hhi; simp only [itemPadTop_eq] at hhi; omega
      · -- Role 2: `a = pairSecond v r` takes half-edge item (rank `1`, top item already taken)
        intro v hvU r ha2 pr
        obtain ⟨_, h2v⟩ := blockElem_pair_vals hG v r
        have hf1_mem : pairFirst hG v r ∈ Finset.univ.image τ.1 := by
          rw [hval.1, Finset.mem_biUnion]; exact ⟨v, hvU, pairFirst_mem hG v r⟩
        obtain ⟨t₁, _, ht₁⟩ := Finset.mem_image.mp hf1_mem
        have ht₁_lt : t₁.val < u :=
          (hval.2 v hvU).1 t₁ t r ht₁ (Fin.ext (ha_eq.symm.trans ha2))
        have hf1_rec := (ih t₁.val ht₁_lt t₁.isLt).1 v hvU r (by rw [hσ_slot t₁, ht₁])
        refine ⟨fun e he side hside hpr2 ↦ ?_, fun q hq hpr2 ↦ ?_⟩
        · have ha_val : a.val = 1 + m + 2 * e + side := by rw [ha2, h2v]; exact hpr2
          have hpr1 : pr.1 = 1 + m + 2 * e ∨ pr.1 = 1 + m + 2 * e + 1 := by
            have hpr_mem : pr ∈ vertexPairs m E d v.val := List.getElem_mem _
            simp only [vertexPairs_eq, List.mem_append, List.mem_map, List.mem_filter,
              List.mem_range] at hpr_mem
            rcases hpr_mem with ⟨e₂, _, hEq2⟩ | ⟨_, _, hEq2⟩
            · split_ifs at hEq2 <;> rw [← hEq2] at hpr2 ⊢ <;> dsimp only at hpr2 ⊢ <;> omega
            · rw [← hEq2] at hpr2; dsimp only at hpr2; omega
          have htop_taken : (serialDictatorship p σ (σ ⟨t₁.val, (hpre.1 t₁).1⟩)).val =
              itemRealTop k e := hf1_rec.1 e he hpr1
          have hh_ltP : itemRealHalf k e side < P.length := by
            have hcore : itemRealHalf k e side < ssCoreItemCount m E d k := by
              simp only [itemRealHalf_eq, ssCoreItemCount_eq]; omega
            have hle := ssCoreItemCount_le_ssTotalSize m E d k 0; omega
          let hItem : Fin P.length := ⟨itemRealHalf k e side, hh_ltP⟩
          have hpref_a : ssActivePrefix m E d k a.val =
              [itemRealTop k e, itemRealHalf k e side, 0] := by
            rw [ssActivePrefix_eq]
            have hc0 : ¬a.val = 0 := by omega
            have hc1 : ¬a.val < 1 + m := by omega
            have hc2 : a.val < 1 + m + 2 * E.length := by omega
            have hd : (a.val - (1 + m)) / 2 = e := by omega
            have hm : (a.val - (1 + m)) % 2 = side := by omega
            simp only [hc0, hc1, hc2, hd, hm, ↓reduceIte]
          by_contra hne
          have hrk1 : ((p a).symm hItem).val = 1 := by
            have hm : hItem.val ∈ ssActivePrefix m E d k a.val := by rw [hpref_a]; simp [hItem]
            rw [ssRank_eq_idxOf_of_mem a hItem hm, hpref_a]
            have hne_th : itemRealTop k e ≠ itemRealHalf k e side := by
              simp only [itemRealTop_eq, itemRealHalf_eq]; omega
            dsimp only [hItem]
            rw [List.idxOf_cons_ne _ hne_th, List.idxOf_cons_self]
          have hx_ne_top : x.val ≠ itemRealTop k e := fun hEq ↦ by
            have hinj := (serialDictatorship p σ).injective (Fin.ext (hEq.trans htop_taken.symm))
            have hpos := congrArg (fun z ↦ (σ.symm z).val) hinj
            simp [a] at hpos; omega
          have hx_rk_ne0 : ((p a).symm x).val ≠ 0 := by
            intro h0
            have hm0 : itemRealTop k e ∈ ssActivePrefix m E d k a.val := by rw [hpref_a]; simp
            have ht_ltP : itemRealTop k e < P.length := by
              have hcore : itemRealTop k e < ssCoreItemCount m E d k := by
                simp only [itemRealTop_eq, ssCoreItemCount_eq]; omega
              have hle := ssCoreItemCount_le_ssTotalSize m E d k 0; omega
            have hrk_t : ((p a).symm ⟨itemRealTop k e, ht_ltP⟩).val = 0 := by
              rw [ssRank_eq_idxOf_of_mem a ⟨itemRealTop k e, ht_ltP⟩ hm0, hpref_a]; simp
            exact hx_ne_top (congrArg Fin.val
              ((p a).symm.injective (Fin.ext (h0.trans hrk_t.symm))))
          have hlt_rk : (p a).symm hItem < (p a).symm x := by
            change ((p a).symm hItem).val < ((p a).symm x).val
            have hne_rk : ((p a).symm hItem).val ≠ ((p a).symm x).val := fun h ↦
              hne (congrArg Fin.val ((p a).symm.injective (Fin.ext h))).symm
            omega
          obtain ⟨b, hb_lt, hb_eq⟩ := serialDictatorship_taken_before p σ hlt_rk
          have hu' : (σ.symm b).val < u := by simpa [a] using hb_lt
          have hb_apply : σ ⟨(σ.symm b).val, (hpre.1 ⟨(σ.symm b).val, hu'.trans hu⟩).1⟩ = b := by
            simp
          have hcl := hprev_item (σ.symm b).val hu'
          dsimp only at hcl
          rw [hb_apply, hb_eq] at hcl
          rcases hcl with ⟨_, _, _, _, (⟨_, _, _, hEq⟩ | ⟨_, _, _, hEq⟩)⟩ |
              ⟨_, _, _, _, (⟨e', _, side', hside', hb_s, hEq⟩ | ⟨_, _, _, hEq⟩)⟩ | ⟨_, _, _, _, hhi⟩
          · dsimp only [hItem] at hEq; simp only [itemRealTop_eq, itemRealHalf_eq] at hEq; omega
          · dsimp only [hItem] at hEq; simp only [itemPadTop_eq, itemRealHalf_eq] at hEq; omega
          · dsimp only [hItem] at hEq
            have he'_eq : e' = e := by simp only [itemRealHalf_eq] at hEq; omega
            have hs'_eq : side' = side := by simp only [itemRealHalf_eq] at hEq; omega
            subst he'_eq; subst hs'_eq
            have hba : b = a := Fin.ext (hb_s.trans ha_val.symm)
            rw [hba] at hb_lt; omega
          · dsimp only [hItem] at hEq; simp only [itemPadHalf_eq, itemRealHalf_eq] at hEq; omega
          · dsimp only [hItem] at hhi; simp only [itemRealHalf_eq] at hhi; omega
        · have ha_val : a.val = 1 + m + 2 * E.length + 2 * q + 1 := by rw [ha2, h2v]; exact hpr2
          have hpr1 : pr.1 = 1 + m + 2 * E.length + 2 * q := by
            have hpr_mem : pr ∈ vertexPairs m E d v.val := List.getElem_mem _
            simp only [vertexPairs_eq, List.mem_append, List.mem_map, List.mem_filter,
              List.mem_range] at hpr_mem
            rcases hpr_mem with ⟨e₂, ⟨he₂, _⟩, hEq2⟩ | ⟨_, _, hEq2⟩
            · split_ifs at hEq2 <;> rw [← hEq2] at hpr2 <;> dsimp only at hpr2 <;> omega
            · rw [← hEq2] at hpr2 ⊢; dsimp only at hpr2 ⊢; omega
          have htop_taken : (serialDictatorship p σ (σ ⟨t₁.val, (hpre.1 t₁).1⟩)).val =
              itemPadTop k E.length q := hf1_rec.2 q hq hpr1
          have hh_ltP : itemPadHalf k E.length q < P.length := by
            have hcore : itemPadHalf k E.length q < ssCoreItemCount m E d k := by
              simp only [itemPadHalf_eq, ssCoreItemCount_eq]; omega
            have hle := ssCoreItemCount_le_ssTotalSize m E d k 0; omega
          let hItem : Fin P.length := ⟨itemPadHalf k E.length q, hh_ltP⟩
          have hpref_a : ssActivePrefix m E d k a.val =
              [itemPadTop k E.length q, itemPadHalf k E.length q, 0] := by
            rw [ssActivePrefix_eq]
            have hc0 : ¬a.val = 0 := by omega
            have hc1 : ¬a.val < 1 + m := by omega
            have hc2 : ¬a.val < 1 + m + 2 * E.length := by omega
            have hc3 : a.val < 1 + m + 2 * E.length + 2 * (padOwners m E d).length := by omega
            have hmod : ¬(a.val - (1 + m + 2 * E.length)) % 2 = 0 := by omega
            have hdiv : (a.val - (1 + m + 2 * E.length)) / 2 = q := by omega
            simp only [hc0, hc1, hc2, hc3, hmod, hdiv, ↓reduceIte]
          by_contra hne
          have hrk1 : ((p a).symm hItem).val = 1 := by
            have hm : hItem.val ∈ ssActivePrefix m E d k a.val := by rw [hpref_a]; simp [hItem]
            rw [ssRank_eq_idxOf_of_mem a hItem hm, hpref_a]
            have hne_th : itemPadTop k E.length q ≠ itemPadHalf k E.length q := by
              simp only [itemPadTop_eq, itemPadHalf_eq]; omega
            dsimp only [hItem]
            rw [List.idxOf_cons_ne _ hne_th, List.idxOf_cons_self]
          have hx_ne_top : x.val ≠ itemPadTop k E.length q := fun hEq ↦ by
            have hinj := (serialDictatorship p σ).injective (Fin.ext (hEq.trans htop_taken.symm))
            have hpos := congrArg (fun z ↦ (σ.symm z).val) hinj
            simp [a] at hpos; omega
          have hx_rk_ne0 : ((p a).symm x).val ≠ 0 := by
            intro h0
            have hm0 : itemPadTop k E.length q ∈ ssActivePrefix m E d k a.val := by
              rw [hpref_a]; simp
            have ht_ltP : itemPadTop k E.length q < P.length := by
              have hcore : itemPadTop k E.length q < ssCoreItemCount m E d k := by
                simp only [itemPadTop_eq, ssCoreItemCount_eq]; omega
              have hle := ssCoreItemCount_le_ssTotalSize m E d k 0; omega
            have hrk_t : ((p a).symm ⟨itemPadTop k E.length q, ht_ltP⟩).val = 0 := by
              rw [ssRank_eq_idxOf_of_mem a ⟨itemPadTop k E.length q, ht_ltP⟩ hm0, hpref_a]; simp
            exact hx_ne_top (congrArg Fin.val
              ((p a).symm.injective (Fin.ext (h0.trans hrk_t.symm))))
          have hlt_rk : (p a).symm hItem < (p a).symm x := by
            change ((p a).symm hItem).val < ((p a).symm x).val
            have hne_rk : ((p a).symm hItem).val ≠ ((p a).symm x).val := fun h ↦
              hne (congrArg Fin.val ((p a).symm.injective (Fin.ext h))).symm
            omega
          obtain ⟨b, hb_lt, hb_eq⟩ := serialDictatorship_taken_before p σ hlt_rk
          have hu' : (σ.symm b).val < u := by simpa [a] using hb_lt
          have hb_apply : σ ⟨(σ.symm b).val, (hpre.1 ⟨(σ.symm b).val, hu'.trans hu⟩).1⟩ = b := by
            simp
          have hcl := hprev_item (σ.symm b).val hu'
          dsimp only at hcl
          rw [hb_apply, hb_eq] at hcl
          rcases hcl with ⟨_, _, _, _, (⟨e', he', _, hEq⟩ | ⟨_, _, _, hEq⟩)⟩ |
              ⟨_, _, _, _, (⟨e', he', side', hside', _, hEq⟩ | ⟨q', _, hb_q', hEq⟩)⟩ |
              ⟨_, _, _, _, hhi⟩
          · dsimp only [hItem] at hEq; simp only [itemRealTop_eq, itemPadHalf_eq] at hEq; omega
          · dsimp only [hItem] at hEq; simp only [itemPadTop_eq, itemPadHalf_eq] at hEq; omega
          · dsimp only [hItem] at hEq; simp only [itemRealHalf_eq, itemPadHalf_eq] at hEq; omega
          · dsimp only [hItem] at hEq
            have hq'_eq : q' = q := by simp only [itemPadHalf_eq] at hEq; omega
            subst hq'_eq
            have hba : b = a := Fin.ext (hb_q'.trans ha_val.symm)
            rw [hba] at hb_lt; omega
          · dsimp only [hItem] at hhi; simp only [itemPadHalf_eq] at hhi; omega
      · -- Role 3: `a = u_v` (`v ∈ U`): all `d` half-edges are taken, and some `q_j` is free
        intro v hvU hav
        have hvh_taken : ∀ y ∈ vertexHalfEdges m E d k v.val,
            ∃ u' : Fin u,
              (serialDictatorship p σ
                (σ ⟨u'.val, (hpre.1 ⟨u'.val, u'.isLt.trans hu⟩).1⟩)).val = y := by
          intro y hy
          have hpair_ex : ∃ r : Fin d,
              let pr := (vertexPairs m E d v.val)[r.val]'(by
                rw [vertexPairs_length hG v.isLt]; exact r.isLt)
              (∃ e < E.length, ∃ side < 2, pr.2 = 1 + m + 2 * e + side ∧
                y = itemRealHalf k e side) ∨
              (∃ q < (padOwners m E d).length, pr.2 = 1 + m + 2 * E.length + 2 * q + 1 ∧
                y = itemPadHalf k E.length q) := by
            rw [vertexHalfEdges_eq] at hy
            simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range] at hy
            rcases hy with ⟨e, ⟨he, hinc⟩, rfl⟩ | ⟨q, ⟨hq, hown⟩, rfl⟩
            · have hpmem : (if (E.getD e (0, 0)).1 == v.val then
                  (1 + m + 2 * e + 1, 1 + m + 2 * e) else (1 + m + 2 * e, 1 + m + 2 * e + 1)) ∈
                  vertexPairs m E d v.val := by
                rw [vertexPairs_eq]
                exact List.mem_append_left _ (List.mem_map.mpr
                  ⟨e, List.mem_filter.mpr ⟨List.mem_range.mpr he, hinc⟩, rfl⟩)
              obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hpmem
              refine ⟨⟨idx, by rw [vertexPairs_length hG v.isLt] at hidx; exact hidx⟩, Or.inl ?_⟩
              dsimp only; rw [hget]
              split_ifs <;> [exact ⟨e, he, 0, by omega, rfl, rfl⟩;
                exact ⟨e, he, 1, by omega, rfl, rfl⟩]
            · have hpmem : (1 + m + 2 * E.length + 2 * q, 1 + m + 2 * E.length + 2 * q + 1) ∈
                  vertexPairs m E d v.val := by
                rw [vertexPairs_eq]
                exact List.mem_append_right _ (List.mem_map.mpr
                  ⟨q, List.mem_filter.mpr ⟨List.mem_range.mpr hq, hown⟩, rfl⟩)
              obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hpmem
              refine ⟨⟨idx, by rw [vertexPairs_length hG v.isLt] at hidx; exact hidx⟩, Or.inr ?_⟩
              dsimp only; rw [hget]; exact ⟨q, hq, rfl, rfl⟩
          obtain ⟨r, hr_case⟩ := hpair_ex
          have hf2_mem : pairSecond hG v r ∈ Finset.univ.image τ.1 := by
            rw [hval.1, Finset.mem_biUnion]; exact ⟨v, hvU, pairSecond_mem hG v r⟩
          obtain ⟨t₂, _, ht₂⟩ := Finset.mem_image.mp hf2_mem
          have ht₂_lt : t₂.val < u :=
            (hval.2 v hvU).2 t₂ t ⟨2 * r.val + 1, by omega⟩ ht₂
              (Fin.ext (by rw [← ha_eq, hav, blockElem_last_val hG v]))
          have hf2_rec := (ih t₂.val ht₂_lt t₂.isLt).2.1 v hvU r (by rw [hσ_slot t₂, ht₂])
          refine ⟨⟨t₂.val, ht₂_lt⟩, ?_⟩
          rcases hr_case with ⟨e, he, side, hside, hpr2, rfl⟩ | ⟨q, hq, hpr2, rfl⟩
          · exact hf2_rec.1 e he side hside hpr2
          · exact hf2_rec.2 q hq hpr2
        let takenQ : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦
          ∃ u' : Fin u,
            (serialDictatorship p σ (σ ⟨u'.val, (hpre.1 ⟨u'.val, u'.isLt.trans hu⟩).1⟩)).val =
              1 + j.val
        have htaken_lt : takenQ.card < k := by
          have hle : takenQ.card ≤ (U.erase v).card := by
            have hmap : ∀ j ∈ takenQ, ∃ v' ∈ U.erase v,
                ∃ u' : Fin u,
                  (σ ⟨u'.val, (hpre.1 ⟨u'.val, u'.isLt.trans hu⟩).1⟩).val = 1 + v'.val ∧
                  (serialDictatorship p σ (σ ⟨u'.val, (hpre.1 ⟨u'.val, u'.isLt.trans hu⟩).1⟩)).val =
                    1 + j.val := by
              intro j hj
              obtain ⟨u', hu'eq⟩ := (Finset.mem_filter.mp hj).2
              have hcl := hprev_item u'.val u'.isLt
              dsimp only at hcl
              rw [hu'eq] at hcl
              rcases hcl with ⟨_, _, _, _, (⟨_, _, _, hEq⟩ | ⟨_, _, _, hEq⟩)⟩ |
                  ⟨_, _, _, _, (⟨_, _, _, _, _, hEq⟩ | ⟨_, _, _, hEq⟩)⟩ | ⟨v', hv'U, h1v', _, _⟩
              · simp only [itemRealTop_eq] at hEq; have := j.isLt; omega
              · simp only [itemPadTop_eq] at hEq; have := j.isLt; omega
              · simp only [itemRealHalf_eq] at hEq; have := j.isLt; omega
              · simp only [itemPadHalf_eq] at hEq; have := j.isLt; omega
              · have hne : v' ≠ v := fun hEq ↦ by
                  subst hEq
                  have heq_a : σ ⟨u'.val, (hpre.1 ⟨u'.val, u'.isLt.trans hu⟩).1⟩ = a :=
                    Fin.ext (h1v'.trans hav.symm)
                  have := congrArg (fun z ↦ (σ.symm z).val) heq_a
                  simp [a] at this; have := u'.isLt; omega
                exact ⟨v', Finset.mem_erase.mpr ⟨hne, hv'U⟩, u', h1v', hu'eq⟩
            choose f hf_mem hf_wit using hmap
            refine Finset.card_le_card_of_injOn (fun j ↦ if hj : j ∈ takenQ then f j hj else v)
              (fun j hj ↦ by
                have hj' : j ∈ takenQ := hj
                simp only [hj', ↓reduceDIte]
                exact hf_mem j hj') ?_
            intro j₁ hj₁ j₂ hj₂ hEq
            have hj₁' : j₁ ∈ takenQ := hj₁
            have hj₂' : j₂ ∈ takenQ := hj₂
            simp only [hj₁', hj₂', ↓reduceDIte] at hEq
            obtain ⟨u₁, hu₁a, hu₁x⟩ := hf_wit j₁ hj₁'
            obtain ⟨u₂, hu₂a, hu₂x⟩ := hf_wit j₂ hj₂'
            have hσ_eq : σ ⟨u₁.val, (hpre.1 ⟨u₁.val, u₁.isLt.trans hu⟩).1⟩ =
                σ ⟨u₂.val, (hpre.1 ⟨u₂.val, u₂.isLt.trans hu⟩).1⟩ :=
              Fin.ext (hu₁a.trans ((congrArg (fun z : Fin m ↦ 1 + z.val) hEq).trans hu₂a.symm))
            have hval_eq := congrArg (fun z ↦ (serialDictatorship p σ z).val) hσ_eq
            rw [hu₁x, hu₂x] at hval_eq
            exact Fin.ext (by omega)
          have hcard_erase : (U.erase v).card = k - 1 := by
            rw [Finset.card_erase_of_mem hvU, hU_card]
          have hk_pos : 0 < k := by rw [← hU_card]; exact Finset.card_pos.mpr ⟨v, hvU⟩
          omega
        have hfree_ex : ∃ j₀ : Fin k, j₀ ∉ takenQ := by
          by_contra hall
          push Not at hall
          have hEq : takenQ = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
          rw [hEq, Finset.card_univ, Fintype.card_fin] at htaken_lt
          omega
        obtain ⟨j₀, hj₀⟩ := hfree_ex
        have hqj₀_ltP : 1 + j₀.val < P.length := by
          have hcore : 1 + j₀.val < ssCoreItemCount m E d k := by
            simp only [ssCoreItemCount_eq]; have := j₀.isLt; omega
          have hle := ssCoreItemCount_le_ssTotalSize m E d k 0; omega
        let qj₀ : Fin P.length := ⟨1 + j₀.val, hqj₀_ltP⟩
        have hle_q : ((p a).symm x).val ≤ ((p a).symm qj₀).val := by
          by_contra hgt
          have hlt : (p a).symm qj₀ < (p a).symm x := by
            change ((p a).symm qj₀).val < ((p a).symm x).val; omega
          obtain ⟨b, hb_lt, hb_eq⟩ := serialDictatorship_taken_before p σ hlt
          have hu' : (σ.symm b).val < u := by simpa [a] using hb_lt
          have hb_apply : σ ⟨(σ.symm b).val, (hpre.1 ⟨(σ.symm b).val, hu'.trans hu⟩).1⟩ = b := by
            simp
          exact hj₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(σ.symm b).val, hu'⟩, by
            rw [hb_apply, hb_eq]⟩)
        have hx_not_vh : x.val ∉ vertexHalfEdges m E d k v.val := by
          intro hmem
          obtain ⟨u', htaken⟩ := hvh_taken x.val hmem
          have hinj := (serialDictatorship p σ).injective (Fin.ext htaken)
          have hpos := congrArg (fun z ↦ (σ.symm z).val) hinj
          simp [a] at hpos; have := u'.isLt; omega
        have hpref_a : ssActivePrefix m E d k a.val =
            vertexHalfEdges m E d k v.val ++ ((List.range k).map (1 + ·) ++ [0]) := by
          rw [ssActivePrefix_eq]
          have hc0 : ¬a.val = 0 := by omega
          have hc1 : a.val < 1 + m := by have := v.isLt; omega
          have hsub : a.val - 1 = v.val := by omega
          simp only [hc0, hc1, hsub, ↓reduceIte, List.append_assoc]
        have hqj₀_lt0 : ((p a).symm qj₀).val < ((p a).symm aStar).val := by
          refine (ssRank_lt_zero_iff a qj₀).mpr ⟨?_, by dsimp only [qj₀]; omega⟩
          rw [hpref_a]
          exact List.mem_append_right _ (List.mem_append_left _
            (List.mem_map.mpr ⟨j₀.val, List.mem_range.mpr j₀.isLt, rfl⟩))
        have hx_lt0 : ((p a).symm x).val < ((p a).symm aStar).val := lt_of_le_of_lt hle_q hqj₀_lt0
        obtain ⟨hx_mem, hx_ne0⟩ := (ssRank_lt_zero_iff a x).mp hx_lt0
        rw [hpref_a, List.mem_append, List.mem_append, List.mem_map, List.mem_singleton] at hx_mem
        rcases hx_mem with hbad | ⟨j, hj, hEq⟩ | h0
        · exact absurd hbad hx_not_vh
        · rw [List.mem_range] at hj; rw [← hEq]; exact ⟨by omega, by omega⟩
        · exact absurd h0 hx_ne0
  -- Conclude: no agent before `a*` took `o* = 0`, and all `k` items `q_j` were taken!
  have hno_zero : ∀ (u : ℕ) (hu : u < s),
      (serialDictatorship p σ (σ ⟨u, (hpre.1 ⟨u, hu⟩).1⟩)).val ≠ 0 := by
    intro u hu
    have hrec := htrace u hu
    have hmem := hmem_bi ⟨u, hu⟩
    rw [Finset.mem_biUnion] at hmem
    rcases hmem with ⟨v, hvU, hav⟩
    let idx := (blockElem hG v).symm ⟨τ.1 ⟨u, hu⟩, hav⟩
    have hidx_eq : (σ ⟨u, (hpre.1 ⟨u, hu⟩).1⟩).val = ((blockElem hG v idx).1).val := by
      rw [hσ_slot ⟨u, hu⟩]; simp [idx]
    by_cases hlast : idx.val = 2 * d
    · have := hrec.2.2 v hvU (by
        rw [hidx_eq, show idx = ⟨2 * d, by omega⟩ from Fin.ext hlast, blockElem_last_val hG v])
      omega
    · have hlt : idx.val < 2 * d := by have := idx.isLt; omega
      let r : Fin d := ⟨idx.val / 2, by omega⟩
      have hr' : r.val < (vertexPairs m E d v.val).length := by
        rw [vertexPairs_length hG v.isLt]; exact r.isLt
      set pr := (vertexPairs m E d v.val)[r.val]'hr'
      have hmemP : pr ∈ vertexPairs m E d v.val := List.getElem_mem hr'
      simp only [vertexPairs_eq, List.mem_append, List.mem_map, List.mem_filter,
        List.mem_range] at hmemP
      by_cases hmod : idx.val % 2 = 0
      · have hidx_eq' : idx = ⟨2 * r.val, by omega⟩ := Fin.ext (by dsimp only [r]; omega)
        have ha1 : (σ ⟨u, (hpre.1 ⟨u, hu⟩).1⟩).val = (pairFirst hG v r).val := by
          rw [hidx_eq, hidx_eq']; rfl
        rcases hmemP with ⟨e, ⟨he, _⟩, hEq⟩ | ⟨q, ⟨hq, _⟩, hEq⟩
        · dsimp only [pr] at hEq
          have hx := (hrec.1 v hvU r ha1).1 e he (by rw [← hEq]; split_ifs <;> simp)
          rw [hx]; simp only [itemRealTop_eq]; omega
        · dsimp only [pr] at hEq
          have hx := (hrec.1 v hvU r ha1).2 q hq (by rw [← hEq])
          rw [hx]; simp only [itemPadTop_eq]; omega
      · have hidx_eq' : idx = ⟨2 * r.val + 1, by omega⟩ := Fin.ext (by dsimp only [r]; omega)
        have ha2 : (σ ⟨u, (hpre.1 ⟨u, hu⟩).1⟩).val = (pairSecond hG v r).val := by
          rw [hidx_eq, hidx_eq']; rfl
        rcases hmemP with ⟨e, ⟨he, _⟩, hEq⟩ | ⟨q, ⟨hq, _⟩, hEq⟩
        · dsimp only [pr] at hEq
          split_ifs at hEq
          · have hx := (hrec.2.1 v hvU r ha2).1 e he 0 (by omega) (by rw [← hEq]; simp)
            rw [hx]; simp only [itemRealHalf_eq]; omega
          · have hx := (hrec.2.1 v hvU r ha2).1 e he 1 (by omega) (by rw [← hEq])
            rw [hx]; simp only [itemRealHalf_eq]; omega
        · dsimp only [pr] at hEq
          have hx := (hrec.2.1 v hvU r ha2).2 q hq (by rw [← hEq])
          rw [hx]; simp only [itemPadHalf_eq]; omega
  have hall_q_taken : ∀ j : Fin k, ∃ u : Fin s,
      (serialDictatorship p σ (σ ⟨u.val, (hpre.1 u).1⟩)).val = 1 + j.val := by
    have hv_slot : ∀ v ∈ U, ∃ t : Fin s, τ.1 t = (blockElem hG v ⟨2 * d, by omega⟩).1 := by
      intro v hvU
      have hmem : (blockElem hG v ⟨2 * d, by omega⟩).1 ∈ Finset.univ.image τ.1 := by
        rw [hval.1, Finset.mem_biUnion]
        exact ⟨v, hvU, (blockElem hG v ⟨2 * d, by omega⟩).2⟩
      obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hmem
      exact ⟨t, ht⟩
    choose tOf htOf using hv_slot
    let qOf : U → Fin k := fun v ↦
      ⟨(serialDictatorship p σ (σ ⟨(tOf v.1 v.2).val, (hpre.1 (tOf v.1 v.2)).1⟩)).val - 1, by
        have h := (htrace (tOf v.1 v.2).val (tOf v.1 v.2).isLt).2.2 v.1 v.2 (by
          rw [hσ_slot, htOf v.1 v.2, blockElem_last_val hG v.1])
        omega⟩
    have hqOf_inj : Function.Injective qOf := by
      intro v₁ v₂ hEq
      have h1 := (htrace (tOf v₁.1 v₁.2).val (tOf v₁.1 v₁.2).isLt).2.2 v₁.1 v₁.2 (by
        rw [hσ_slot, htOf v₁.1 v₁.2, blockElem_last_val hG v₁.1])
      have h2 := (htrace (tOf v₂.1 v₂.2).val (tOf v₂.1 v₂.2).isLt).2.2 v₂.1 v₂.2 (by
        rw [hσ_slot, htOf v₂.1 v₂.2, blockElem_last_val hG v₂.1])
      have hval_eq :
          (serialDictatorship p σ (σ ⟨(tOf v₁.1 v₁.2).val, (hpre.1 (tOf v₁.1 v₁.2)).1⟩)).val =
          (serialDictatorship p σ (σ ⟨(tOf v₂.1 v₂.2).val, (hpre.1 (tOf v₂.1 v₂.2)).1⟩)).val := by
        have := congrArg Fin.val hEq; dsimp only [qOf] at this; omega
      have hinj := (serialDictatorship p σ).injective (Fin.ext hval_eq)
      have hval_a := congrArg Fin.val hinj
      rw [hσ_slot, hσ_slot, htOf v₁.1 v₁.2, htOf v₂.1 v₂.2,
        blockElem_last_val hG v₁.1, blockElem_last_val hG v₂.1] at hval_a
      exact Subtype.ext (Fin.ext (by omega))
    have hbij := (Fintype.bijective_iff_injective_and_card qOf).mpr
      ⟨hqOf_inj, by simp [hU_card]⟩
    intro j
    obtain ⟨v, hv⟩ := hbij.2 j
    refine ⟨tOf v.1 v.2, ?_⟩
    have h1 := (htrace (tOf v.1 v.2).val (tOf v.1 v.2).isLt).2.2 v.1 v.2 (by
      rw [hσ_slot, htOf v.1 v.2, blockElem_last_val hG v.1])
    have := congrArg Fin.val hv
    dsimp only [qOf] at this; omega
  by_contra hne0
  have hne : serialDictatorship p σ aStar ≠ aStar := fun h ↦ hne0 (congrArg Fin.val h)
  rcases lt_or_gt_of_ne (fun h ↦ hne ((p aStar).symm.injective (Fin.ext h))) with hlt | hgt
  · obtain ⟨hmem, hne_x0⟩ := (ssRank_lt_zero_iff aStar (serialDictatorship p σ aStar)).mp hlt
    dsimp only [aStar] at hmem
    rw [ssActivePrefix_eq] at hmem
    simp only [↓reduceIte, List.mem_append, List.mem_map, List.mem_range,
      List.mem_singleton] at hmem
    rcases hmem with ⟨j, hj, hEq⟩ | h0
    · obtain ⟨u, hu_eq⟩ := hall_q_taken ⟨j, hj⟩
      have hinj := (serialDictatorship p σ).injective (Fin.ext (hu_eq.trans hEq))
      have hpos := congrArg (fun z ↦ (σ.symm z).val) hinj
      rw [Equiv.symm_apply_apply] at hpos
      dsimp only at hpos
      rw [hpos_a] at hpos
      have := u.isLt; omega
    · exact hne_x0 h0
  · obtain ⟨b, hb_lt, hb_eq⟩ := serialDictatorship_taken_before p σ hgt
    have hu : (σ.symm b).val < s := hpos_a ▸ hb_lt
    have hb_apply : σ ⟨(σ.symm b).val, (hpre.1 ⟨(σ.symm b).val, hu⟩).1⟩ = b := by simp
    exact hno_zero (σ.symm b).val hu (by rw [hb_apply, hb_eq])

end Papers.arxiv_2405_14316
