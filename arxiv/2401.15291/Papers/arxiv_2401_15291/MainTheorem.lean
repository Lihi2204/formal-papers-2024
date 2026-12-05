module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorsa Fathollahi, Mary Wootters, "Improved
   Construction of Robust Gray Code", arXiv:2401.15291 (v1), https://arxiv.org/abs/2401.15291v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.GeomSum
public import Papers.arxiv_2401_15291.DecoderAnalysis
public import Papers.arxiv_2401_15291.Probability

/-!
# Return-Closer Lemma (`lem:returncloser`) and Main Robustness Theorem (`thm:main`)

Formalizes the optimality of `decG` relative to `encG D A j` under `FullChunksCorrect`
(`lem:returncloser`, `L693–L756`) and the exponential tail bound (`thm:main`, `L757–L809`) with
the repaired positive decay constant `α = (1 - 2p)^2 / (4p + 2)`.

## Main declarations

- `Papers.arxiv_2401_15291.hammingDist_received_decG_le`: `lem:returncloser` for an arbitrary
  received vector `x` satisfying `FullChunksCorrect`.
- `Papers.arxiv_2401_15291.hammingDist_add_noise_decG_le`: specialization of
  `hammingDist_received_decG_le` to `x = encG D A j + η`.
- `Papers.arxiv_2401_15291.decG_error_tail_bound_ge`: non-strict tail bound
  `Pr[|j - decG(...)| ≥ t] ≤ γ * exp(-α * t) + 5 * codeFailProb`.
- `Papers.arxiv_2401_15291.decG_error_tail_bound`: strict tail bound (`thm:main`)
  `Pr[|j - decG(...)| > t] ≤ γ * exp(-α * t) + 5 * codeFailProb`.

## Source correspondence

Corresponds to `arxiv_version.tex` (`arXiv:2401.15291v1`):
- `\label{lem:returncloser}` (`L693–L756`): `hammingDist_received_decG_le`,
  `hammingDist_add_noise_decG_le`.
- `\label{thm:main}` (`L757–L809`): `decG_error_tail_bound_ge`, `decG_error_tail_bound`.

## Formalization Notes

- In `thm:main` (`L763`), the sign of `α` in the display `α = -(1 - 2p)^2 / (4p + 2)` is
  reversed; the formalization uses the repaired positive constant `α = (1 - 2p)^2 / (4p + 2)`
  matching `lem:noise-chernoff` (`L689`) and `L783`.
-/

public section

namespace Papers.arxiv_2401_15291

/-! ### List Restriction Helpers and `lem:returncloser` -/

private lemma unaryDec_comp_cast {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ = ℓ₂) (y : Fin ℓ₁ → ZMod 2) :
    unaryDec ℓ₂ (y ∘ Fin.cast hℓ.symm) = unaryDec ℓ₁ y := by
  subst hℓ; rfl

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma hammingDist_add_right {d : ℕ} (a b w : Fin d → ZMod 2) :
    hammingDist (a + w) (b + w) = hammingDist a b := by
  rw [TauCeti.hammingDist_eq_hammingNorm_sub, TauCeti.hammingDist_eq_hammingNorm_sub,
    add_sub_add_right_eq_sub]

private lemma hammingDist_restrictList_eq_card_filter {d : ℕ} (x g : Fin d → ZMod 2)
    (H : List (Fin d)) (hnodup : H.Nodup) :
    hammingDist (restrictList x H) (restrictList g H) =
      (Finset.univ.filter fun p : Fin d ↦ p ∈ H ∧ x p ≠ g p).card := by
  have h1 : hammingDist (restrictList x H) (restrictList g H) =
      (Finset.univ.filter fun m : Fin H.length ↦ restrictList x H m ≠ restrictList g H m).card := by
    rw [TauCeti.hammingDist_eq_ncard_setOf_ne, ← Set.ncard_coe_finset]
    congr 1; ext m; simp
  rw [h1]
  symm
  refine Finset.card_bij (fun p hp ↦ ⟨H.idxOf p, by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact List.idxOf_lt_length_of_mem hp.1⟩) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    simpa [restrictList_def, List.getElem_idxOf] using hp.2
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    have hidx : H.idxOf p₁ = H.idxOf p₂ := congrArg Fin.val heq
    have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hp₁.1)
    have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hp₂.1)
    rw [← h1, ← h2]
    congr 1
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, restrictList_def] at hm
    refine ⟨H[m], Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.getElem_mem m.isLt, hm⟩, ?_⟩
    exact Fin.ext (hnodup.idxOf_getElem m.val m.isLt)

private lemma hammingDist_le_of_eqOn_compl_list {d : ℕ} (x g1 g2 : Fin d → ZMod 2)
    (H : List (Fin d)) (hnodup : H.Nodup) (w : Fin H.length → ZMod 2)
    (heq : ∀ p : Fin d, p ∉ H → g1 p = g2 p)
    (hle : hammingDist (restrictList x H + w) (restrictList g1 H + w) ≤
      hammingDist (restrictList x H + w) (restrictList g2 H + w)) :
    hammingDist x g1 ≤ hammingDist x g2 := by
  have hsplit : ∀ g : Fin d → ZMod 2,
      hammingDist x g = hammingDist (restrictList x H) (restrictList g H) +
        (Finset.univ.filter fun p : Fin d ↦ p ∉ H ∧ x p ≠ g p).card := by
    intro g
    have hx_eq : hammingDist x g = (Finset.univ.filter fun p : Fin d ↦ x p ≠ g p).card := by
      rw [TauCeti.hammingDist_eq_ncard_setOf_ne, ← Set.ncard_coe_finset]
      congr 1; ext p; simp
    rw [hx_eq, hammingDist_restrictList_eq_card_filter x g H hnodup]
    have hdisj : Disjoint (Finset.univ.filter fun p : Fin d ↦ p ∈ H ∧ x p ≠ g p)
        (Finset.univ.filter fun p : Fin d ↦ p ∉ H ∧ x p ≠ g p) :=
      Finset.disjoint_left.mpr fun p h1 h2 ↦ by
        simp only [Finset.mem_filter] at h1 h2; exact h2.2.1 h1.2.1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hcompl : (Finset.univ.filter fun p : Fin d ↦ p ∉ H ∧ x p ≠ g1 p) =
      Finset.univ.filter fun p : Fin d ↦ p ∉ H ∧ x p ≠ g2 p := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨hp, hne⟩ <;> exact ⟨hp, by simpa [heq p hp] using hne⟩
  rw [hammingDist_add_right, hammingDist_add_right] at hle
  rw [hsplit g1, hsplit g2, hcompl]
  exact Nat.add_le_add_right hle _

private lemma list_eq_filter_lt_append_filter_ge {d : ℕ} (xs : List (Fin d))
    (hxs : xs.Pairwise (fun a b ↦ a.val < b.val)) (M : ℕ) :
    xs = xs.filter (fun p ↦ decide (p.val < M)) ++
      xs.filter (fun p ↦ decide (M ≤ p.val)) := by
  induction xs with
  | nil => simp
  | cons x tl ih =>
    have htl := (List.pairwise_cons.mp hxs).2
    have hx_rel := (List.pairwise_cons.mp hxs).1
    by_cases hx : x.val < M
    · have hnot : ¬ (M ≤ x.val) := by omega
      rw [List.filter_cons_of_pos (by simp [hx]), List.filter_cons_of_neg (by simp [hnot]),
        List.cons_append]
      congr 1
      exact ih htl
    · have hall_ge : ∀ y ∈ tl, M ≤ y.val := fun y hy ↦ by
        have := hx_rel y hy
        omega
      have hfilt_lt : tl.filter (fun p ↦ decide (p.val < M)) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy ↦ by
          have := hall_ge y hy
          simp [show ¬ (y.val < M) by omega]
      have hfilt_ge : tl.filter (fun p ↦ decide (M ≤ p.val)) = tl :=
        List.filter_eq_self.mpr fun y hy ↦ by simp [hall_ge y hy]
      have hge : M ≤ x.val := by omega
      rw [List.filter_cons_of_neg (by simp [hx]), hfilt_lt, List.nil_append,
        List.filter_cons_of_pos (by simp [hge]), hfilt_ge]

private lemma list_filter_lt_eq_take {d : ℕ} (xs : List (Fin d))
    (hxs : xs.Pairwise (fun a b ↦ a.val < b.val)) (M : ℕ) :
    xs.filter (fun p ↦ decide (p.val < M)) =
      xs.take (xs.filter (fun p ↦ decide (p.val < M))).length := by
  induction xs with
  | nil => simp
  | cons x tl ih =>
    have htl := (List.pairwise_cons.mp hxs).2
    have hx_rel := (List.pairwise_cons.mp hxs).1
    by_cases hx : x.val < M
    · conv_lhs => rw [List.filter_cons_of_pos (by simp [hx])]
      conv_rhs =>
        rw [List.filter_cons_of_pos (by simp [hx]), List.length_cons, List.take_succ_cons]
      congr 1
      exact ih htl
    · have hall : ∀ y ∈ tl, ¬ (y.val < M) := fun y hy ↦ by
        have := hx_rel y hy
        omega
      have hfilt : tl.filter (fun p ↦ decide (p.val < M)) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy ↦ by simp [hall y hy]
      rw [List.filter_cons_of_neg (by simp [hx]), hfilt, List.length_nil, List.take_zero]

private lemma list_filter_ge_eq_drop {d : ℕ} (xs : List (Fin d))
    (hxs : xs.Pairwise (fun a b ↦ a.val < b.val)) (M : ℕ) :
    xs.filter (fun p ↦ decide (M ≤ p.val)) =
      xs.drop (xs.filter (fun p ↦ decide (p.val < M))).length := by
  set K := (xs.filter (fun p ↦ decide (p.val < M))).length
  have h1 : xs = xs.take K ++ xs.filter (fun p ↦ decide (M ≤ p.val)) := by
    conv_lhs => rw [list_eq_filter_lt_append_filter_ge xs hxs M]
    rw [list_filter_lt_eq_take xs hxs M]
  have h2 : xs = xs.take K ++ xs.drop K := (List.take_append_drop K xs).symm
  exact List.append_cancel_left (h1.symm.trans h2)

private lemma nodup_hVec {k n D i : ℕ} (A : Matrix (Fin k) (Fin n) (ZMod 2)) :
    (hVec D A i).Nodup := by
  rw [hVec_def]
  exact (nodup_diffPosList _ _).sublist (List.dropLast_sublist _)

private lemma pairwise_val_lt_hVec {k n D i : ℕ} (A : Matrix (Fin k) (Fin n) (ZMod 2)) :
    (hVec D A i).Pairwise (fun a b ↦ a.val < b.val) := by
  rw [hVec_def]
  have hpair : (diffPosList (wWord D A i) (wWord D A (i + 1))).Pairwise
      (fun a b : Fin (blockLen n D) ↦ a.val < b.val) :=
    (pairwise_lt_diffPosList _ _).imp fun hab ↦ Fin.lt_def.mp hab
  exact hpair.sublist (List.dropLast_sublist _)

private lemma diffPosList_eq_hVec_concat {k n D i : ℕ} (hD : 0 < D) (hi : i + 1 < 2 ^ k)
    (A : Matrix (Fin k) (Fin n) (ZMod 2)) :
    diffPosList (wWord D A i) (wWord D A (i + 1)) =
      hVec D A i ++ [⟨blockLen n D - 1, by rw [blockLen_def]; omega⟩] := by
  have hΔ : 0 < (diffPosList (wWord D A i) (wWord D A (i + 1))).length := by
    rw [length_diffPosList, hammingDist_wWord_succ D A hi]; omega
  have hne : diffPosList (wWord D A i) (wWord D A (i + 1)) ≠ [] := by
    intro hnil; rw [hnil, List.length_nil] at hΔ; omega
  have hconc := (List.dropLast_concat_getLast hne).symm
  rw [List.getLast_eq_getElem] at hconc
  have hl := diffPosList_last_eq hD hi A
  dsimp only at hl
  have hidx : (diffPosList (wWord D A i) (wWord D A (i + 1)))[
      (diffPosList (wWord D A i) (wWord D A (i + 1))).length - 1]'(Nat.sub_lt hΔ Nat.one_pos) =
      ⟨blockLen n D - 1, by rw [blockLen_def]; omega⟩ := by
    refine Eq.trans ?_ hl
    congr 1
    rw [length_diffPosList]
  rw [hidx] at hconc
  simpa [hVec_def] using hconc

private lemma encG_apply_eq_wWord_of_notMem_diffPosList {k n D i j : ℕ} (hi : i + 1 < 2 ^ k)
    (A : Matrix (Fin k) (Fin n) (ZMod 2)) (hlow : rOffset D A i ≤ j)
    (hhigh : j < rOffset D A (i + 1)) {p : Fin (blockLen n D)}
    (hp : p ∉ diffPosList (wWord D A i) (wWord D A (i + 1))) :
    encG D A j p = wWord D A i p := by
  have hne : wWord D A i p = wWord D A (i + 1) p := by
    by_contra h
    exact hp (mem_diffPosList_iff.mpr h)
  rw [encG_eq_of_mem_block D A hi hlow hhigh, interpWord_def]
  split_ifs with hc
  · exact hne.symm
  · rfl

private lemma encG_apply_last_eq_wWord {k n D i j : ℕ} (hD : 0 < D) (hi : i + 1 < 2 ^ k)
    (A : Matrix (Fin k) (Fin n) (ZMod 2)) (hlow : rOffset D A i ≤ j)
    (hhigh : j < rOffset D A (i + 1)) :
    encG D A j ⟨blockLen n D - 1, by rw [blockLen_def]; omega⟩ =
      wWord D A i ⟨blockLen n D - 1, by rw [blockLen_def]; omega⟩ := by
  set L := diffPosList (wWord D A i) (wWord D A (i + 1))
  have hlen : L.length = hammingDist (wWord D A i) (wWord D A (i + 1)) := length_diffPosList _ _
  have hΔ : 0 < L.length := by
    rw [hlen, hammingDist_wWord_succ D A hi]; omega
  have hlast := diffPosList_last_eq hD hi A
  dsimp only at hlast
  have hsub : j - rOffset D A i ≤ hammingDist (wWord D A i) (wWord D A (i + 1)) - 1 := by
    rw [rOffset_succ] at hhigh; omega
  have hlt_len : hammingDist (wWord D A i) (wWord D A (i + 1)) - 1 <
      (diffPosList (wWord D A i) (wWord D A (i + 1))).length := by
    rw [hlen]; exact Nat.sub_lt (by rw [← hlen]; exact hΔ) Nat.one_pos
  rw [encG_eq_of_mem_block D A hi hlow hhigh, ← hlast]
  exact interpWord_apply_getElem_ge _ _ hsub hlt_len

/-- `lem:returncloser` (`L693–L756`): under `FullChunksCorrect`, the codeword `encG D A (decG ...)`
returned by the decoder is at least as close to the received word `x` as the transmitted codeword
`encG D A j`. -/
theorem hammingDist_received_decG_le {k n : ℕ} {C : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {A : Matrix (Fin k) (Fin n) (ZMod 2)} (hk : 1 ≤ k) (hG : C.IsGeneratorMatrix A)
    (hli : LinearIndependent (ZMod 2) A.row) (decC : (Fin n → ZMod 2) → Fin k → ZMod 2)
    (coins : Fin 3 → Bool) {j : ℕ} (hj : j < blockLengthN (codeMinDist C) A)
    {x : Fin (blockLen n (codeMinDist C)) → ZMod 2}
    (hfull : FullChunksCorrect (codeMinDist C) A decC coins j x) :
    let D := codeMinDist C
    hammingDist x (encG D A (decG D A decC coins x)) ≤ hammingDist x (encG D A j) := by
  intro D
  have hD : 0 < D := codeMinDist_pos_of_isGeneratorMatrix hk hG hli
  set i := locateBlock D A j
  set jhat := decG D A decC coins x
  have hi : i + 1 < 2 ^ k := (locateBlock_spec hk hj).1
  have hlow : rOffset D A i ≤ j := (locateBlock_spec hk hj).2.1
  have hhigh : j < rOffset D A (i + 1) := (locateBlock_spec hk hj).2.2
  have hstep : 0 < hammingDist (wWord D A i) (wWord D A (i + 1)) := by
    rw [hammingDist_wWord_succ D A hi]; omega
  obtain ⟨hb_cases, hc1, hc2, _⟩ :=
    decoder_cases_of_fullChunksCorrect hk hG hli decC coins hj hfull
  have hcompl := encG_eqOn_compl_crossoverLocus hk hG hli decC coins hj hfull
  rcases hb_cases with h1 | h2 | h3
  · -- Case 1: `(1,1,0)` or `(0,0,1)`
    set H₁ := hVecCase1 D A i
    set c1 := grayCodeword A ⟨i, Nat.lt_of_succ_lt hi⟩
    set c2 := grayCodeword A ⟨i + 1, hi⟩
    set X₁ := D + hammingDist c1 c2
    have hnodup : H₁.Nodup := by dsimp only [H₁]; rw [hVecCase1_def]; exact (nodup_hVec A).filter _
    obtain ⟨hj1_lo, hj1_hi, hj1_eq⟩ := decG_case1_mem_block hk hG hli decC coins hj hfull h1
    obtain ⟨hlt_j, hfn_j⟩ := hc1 h1
    have ⟨_, hge_Dn⟩ := hfn_j hlt_j
    have hlen_filt : ((hVec D A i).filter (fun p ↦ decide (p.val < n + D))).length = X₁ := by
      rw [hVec_filter_lt_eq hD hi A (by rw [blockLen_def]; omega), show n + D = D + n by omega]
      exact (length_filter_diffPosList_lt_wWord (D := D) hi A).2.1
    have hH1_drop : H₁ = (hVec D A i).drop X₁ := by
      dsimp only [H₁]; rw [hVecCase1_def, ← hlen_filt]
      exact list_filter_ge_eq_drop (hVec D A i) (pairwise_val_lt_hVec A) (n + D)
    have hlen_idx : j - rOffset D A i - 1 <
        (diffPosList (wWord D A i) (wWord D A (i + 1))).length := by
      rw [length_diffPosList]; rw [rOffset_succ] at hhigh; omega
    have hnot_lt : ¬ (((diffPosList (wWord D A i) (wWord D A (i + 1)))[
        j - rOffset D A i - 1]'hlen_idx).val < D + n) := by
      dsimp only [D, i] at hge_Dn ⊢; omega
    rw [diffPosList_getElem_lt_iff _ _ (D + n) hlen_idx,
      (length_filter_diffPosList_lt_wWord (D := D) hi A).2.1] at hnot_lt
    have hj_ge_X1 : rOffset D A i + X₁ ≤ j := by
      dsimp only [X₁, c1, c2] at *; omega
    have hrestrict : ∀ j' : ℕ, rOffset D A i + X₁ ≤ j' → j' < rOffset D A (i + 1) →
        restrictList (encG D A j' + wWord D A i) H₁ =
          unaryEnc H₁.length (j' - rOffset D A i - X₁) := by
      intro j' hj'_lo hj'_hi
      ext m
      have hm_lt : X₁ + m.val < (hVec D A i).length := by
        have hlen1 := length_hVecCase1 hD hi A
        dsimp only at hlen1
        rw [length_hVec]; have := m.isLt; dsimp only [H₁, X₁, c1, c2] at *; omega
      have hget_eq : H₁[m] = (hVec D A i)[X₁ + m.val]'hm_lt := by
        simp only [Fin.getElem_fin, hH1_drop, List.getElem_drop]
      rw [restrictList_def, hget_eq]
      have hidx : (hVec D A i)[X₁ + m.val]'hm_lt =
          (hVec D A i)[(⟨X₁ + m.val, hm_lt⟩ : Fin (hVec D A i).length)] := rfl
      have hres := encG_add_wWord_restrict_eq_unaryEnc (D := D) hi
        (by omega : rOffset D A i ≤ j') hj'_hi ⟨X₁ + m.val, hm_lt⟩
      rw [hidx, hres, unaryEnc_def, unaryEnc_def]
      dsimp only [Fin.val_mk]
      split_ifs with h_a h_b h_b
      · rfl
      · omega
      · omega
      · rfl
    have heq_compl : ∀ p : Fin (blockLen n D), p ∉ H₁ → encG D A jhat p = encG D A j p := by
      intro p hp
      by_cases hlt_nD : p.val < n + D
      · apply hcompl
        rw [crossoverLocus_def, ite_eq_left h1]
        simp only [Set.mem_ofPred_eq, not_le]
        exact hlt_nD
      · have hp_not_hVec : p ∉ hVec D A i := fun hmem ↦ hp (by
          dsimp only [H₁]; rw [hVecCase1_def, List.mem_filter]
          exact ⟨hmem, decide_eq_true (Nat.le_of_not_lt hlt_nD)⟩)
        by_cases hplast : p = ⟨blockLen n D - 1, by rw [blockLen_def]; omega⟩
        · have hjh_lo : rOffset D A i ≤ jhat := by dsimp only [D, i, jhat] at hj1_lo ⊢; omega
          have hjh_hi : jhat < rOffset D A (i + 1) := by
            dsimp only [D, i, jhat] at hj1_hi ⊢; exact hj1_hi
          rw [hplast]
          exact (encG_apply_last_eq_wWord hD hi A hjh_lo hjh_hi).trans
            (encG_apply_last_eq_wWord hD hi A hlow hhigh).symm
        · have hp_not_L : p ∉ diffPosList (wWord D A i) (wWord D A (i + 1)) := by
            intro hmem
            rw [diffPosList_eq_hVec_concat hD hi A, List.mem_append, List.mem_singleton] at hmem
            rcases hmem with h | h
            · exact hp_not_hVec h
            · exact hplast h
          have hjh_lo : rOffset D A i ≤ jhat := by
            dsimp only [D, i, jhat] at hj1_lo ⊢; omega
          have hjh_hi : jhat < rOffset D A (i + 1) := by
            dsimp only [D, i, jhat] at hj1_hi ⊢; exact hj1_hi
          exact (encG_apply_eq_wWord_of_notMem_diffPosList hi A hjh_lo hjh_hi hp_not_L).trans
            (encG_apply_eq_wWord_of_notMem_diffPosList hi A hlow hhigh hp_not_L).symm
    have hjh_lo : rOffset D A i + X₁ ≤ jhat := by
      dsimp only [D, i, jhat, X₁, c1, c2] at hj1_lo ⊢; omega
    have hjh_hi : jhat < rOffset D A (i + 1) := by
      dsimp only [D, i, jhat] at hj1_hi ⊢; exact hj1_hi
    have h_jhat_sub :
        jhat - rOffset D A i - X₁ = unaryDec H₁.length (restrictList (x + wWord D A i) H₁) := by
      dsimp only [D, i, jhat, H₁, X₁, c1, c2] at hj1_eq ⊢; omega
    have hj_sub_le : j - rOffset D A i - X₁ ≤ H₁.length := by
      have hlen1 := length_hVecCase1 hD hi A
      dsimp only at hlen1
      rw [rOffset_succ] at hhigh; dsimp only [H₁, X₁, c1, c2] at *; omega
    have h_unary := hammingDist_unaryEnc_unaryDec_le H₁.length (restrictList (x + wWord D A i) H₁)
      hj_sub_le
    rw [← h_jhat_sub] at h_unary
    rw [← hrestrict jhat hjh_lo hjh_hi, ← hrestrict j hj_ge_X1 hhigh] at h_unary
    simp only [restrictList_add] at h_unary
    exact hammingDist_le_of_eqOn_compl_list x (encG D A jhat) (encG D A j) H₁ hnodup
      (restrictList (wWord D A i) H₁) heq_compl h_unary
  · -- Case 2: `(0,1,1)` or `(1,0,0)`
    set H₂ := hVecCase2 D A i
    have hnodup : H₂.Nodup := by dsimp only [H₂]; rw [hVecCase2_def]; exact (nodup_hVec A).filter _
    obtain ⟨hj2_lo, _, hj2_hi, hj2_eq⟩ := decG_case2_mem_block hk hG hli decC coins hj hfull h2
    obtain ⟨hlt_j, hfn_j⟩ := hc2 h2
    have ⟨_, hlt_2Dn⟩ := hfn_j hlt_j
    have hH2_len : H₂.length =
        ((hVec D A i).filter (fun p ↦ decide (p.val < n + 2 * D))).length := by
      dsimp only [H₂]; rw [hVecCase2_def]
    have hH2_take : H₂ = (hVec D A i).take H₂.length := by
      rw [hH2_len]
      dsimp only [H₂]
      rw [hVecCase2_def]
      exact list_filter_lt_eq_take (hVec D A i) (pairwise_val_lt_hVec A) (n + 2 * D)
    have hlen_idx : j - rOffset D A i - 1 <
        (diffPosList (wWord D A i) (wWord D A (i + 1))).length := by
      rw [length_diffPosList]; rw [rOffset_succ] at hhigh; omega
    have hlt_w : ((diffPosList (wWord D A i) (wWord D A (i + 1)))[
        j - rOffset D A i - 1]'hlen_idx).val < n + 2 * D := by
      dsimp only [D, i] at hlt_2Dn ⊢; exact hlt_2Dn
    rw [diffPosList_getElem_lt_iff _ _ (n + 2 * D) hlen_idx,
      ← hVec_filter_lt_eq hD hi A (by rw [blockLen_def]; omega), ← hVecCase2_def] at hlt_w
    have hj_sub_le : j - rOffset D A i ≤ H₂.length := by dsimp only [H₂]; omega
    have hrestrict : ∀ j' : ℕ, rOffset D A i ≤ j' → j' < rOffset D A (i + 1) →
        j' - rOffset D A i ≤ H₂.length →
        restrictList (encG D A j' + wWord D A i) H₂ =
          unaryEnc H₂.length (j' - rOffset D A i) := by
      intro j' hj'_lo hj'_hi hj'_len
      ext m
      have hm_lt : m.val < (hVec D A i).length := by
        have hm_len : m.val < H₂.length := m.isLt
        have hlen_le : H₂.length ≤ (hVec D A i).length := by
          dsimp only [H₂]; rw [hVecCase2_def]; exact List.length_filter_le _ _
        omega
      have hget_eq : H₂[m] = (hVec D A i)[m.val]'hm_lt := by
        have hopt := congrArg (fun L : List (Fin (blockLen n D)) ↦ L[m.val]?) hH2_take
        rw [List.getElem?_eq_getElem m.isLt, List.getElem?_eq_getElem (by
          rw [List.length_take]; exact Nat.lt_min.mpr ⟨m.isLt, hm_lt⟩),
          List.getElem_take] at hopt
        exact Option.some.inj hopt
      rw [restrictList_def, hget_eq]
      have hidx : (hVec D A i)[m.val]'hm_lt =
          (hVec D A i)[(⟨m.val, hm_lt⟩ : Fin (hVec D A i).length)] := rfl
      have hres := encG_add_wWord_restrict_eq_unaryEnc (D := D) hi hj'_lo hj'_hi ⟨m.val, hm_lt⟩
      rw [hidx, hres, unaryEnc_def, unaryEnc_def]
    have heq_compl : ∀ p : Fin (blockLen n D), p ∉ H₂ → encG D A jhat p = encG D A j p := by
      intro p hp
      by_cases hge_n2D : n + 2 * D ≤ p.val
      · apply hcompl
        rw [crossoverLocus_def, ite_eq_right (not_case1_of_case2 h2), ite_eq_left h2]
        simp only [Set.mem_ofPred_eq, not_lt]
        exact hge_n2D
      · have hp_not_hVec : p ∉ hVec D A i := fun hmem ↦ hp (by
          dsimp only [H₂]; rw [hVecCase2_def, List.mem_filter]
          exact ⟨hmem, decide_eq_true (Nat.lt_of_not_le hge_n2D)⟩)
        have hnot_last : p ≠ ⟨blockLen n D - 1, by rw [blockLen_def]; omega⟩ := by
          intro heq
          have hv : p.val = 2 * n + 3 * D - 1 := by
            simpa [blockLen_def] using congrArg Fin.val heq
          omega
        have hp_not_L : p ∉ diffPosList (wWord D A i) (wWord D A (i + 1)) := by
          intro hmem
          rw [diffPosList_eq_hVec_concat hD hi A, List.mem_append, List.mem_singleton] at hmem
          rcases hmem with h | h
          · exact hp_not_hVec h
          · exact hnot_last h
        have hjh_lo : rOffset D A i ≤ jhat := by dsimp only [D, i, jhat] at hj2_lo ⊢; exact hj2_lo
        have hjh_hi : jhat < rOffset D A (i + 1) := by
          dsimp only [D, i, jhat] at hj2_hi ⊢; exact hj2_hi
        exact (encG_apply_eq_wWord_of_notMem_diffPosList hi A hjh_lo hjh_hi hp_not_L).trans
          (encG_apply_eq_wWord_of_notMem_diffPosList hi A hlow hhigh hp_not_L).symm
    have hjh_lo : rOffset D A i ≤ jhat := by dsimp only [D, i, jhat] at hj2_lo ⊢; exact hj2_lo
    have hjh_hi : jhat < rOffset D A (i + 1) := by dsimp only [D, i, jhat] at hj2_hi ⊢; exact hj2_hi
    have h_jhat_sub :
        jhat - rOffset D A i = unaryDec H₂.length (restrictList (x + wWord D A i) H₂) := by
      dsimp only [D, i, jhat, H₂] at hj2_eq ⊢; omega
    have hjh_len : jhat - rOffset D A i ≤ H₂.length := by
      rw [h_jhat_sub]; exact unaryDec_le _ _
    have h_unary := hammingDist_unaryEnc_unaryDec_le H₂.length (restrictList (x + wWord D A i) H₂)
      hj_sub_le
    rw [← h_jhat_sub] at h_unary
    rw [← hrestrict jhat hjh_lo hjh_hi hjh_len, ← hrestrict j hlow hhigh hj_sub_le] at h_unary
    simp only [restrictList_add] at h_unary
    exact hammingDist_le_of_eqOn_compl_list x (encG D A jhat) (encG D A j) H₂ hnodup
      (restrictList (wWord D A i) H₂) heq_compl h_unary
  · -- Case 3: `(0,0,0)` or `(1,1,1)`
    set b1 := majBit (coins 0) (chunkS1 x)
    set vhat1 := decC (chunkC1 x)
    set ihat := ((brcEquiv k).symm vhat1).val
    set u1 := unaryDec D (chunkS1 x + Function.const (Fin D) b1)
    set u2 := unaryDec (D - 1) (chunkS3Init x + Function.const (Fin (D - 1)) (b1 + 1))
    set jhat1 := u1 + computeR D A ihat
    set jhat2 := if h0 : ihat = 0 then 0 else
      let vhat := brc k ⟨ihat - 1, by have := ((brcEquiv k).symm vhat1).isLt; omega⟩
      u2 + 2 * D + 2 * hammingDist (encC A vhat) (encC A vhat1) + computeR D A (ihat - 1)
    obtain ⟨_, hu2_le, hj1_prop, hj2_prop, hdec_eq⟩ :=
      decG_case3_bounds hk hG hli decC coins hj hfull h3
    rcases case3_subcases hk hG hli decC coins hj hfull h3 with
      ⟨hihat_eq, _, hj_ltD, hb1_eq⟩ | ⟨hihat_eq, _, _, h_not_low, _, hb1_eq, _⟩
    · -- Subcase 3a: `ihat = i`, `j < r_i + D`
      have hihat_val : ihat = i := hihat_eq
      have hihat_val' : ((brcEquiv k).symm (decC (chunkC1 x))).val = i := hihat_eq
      have hj1_raw := hj1_prop (by rw [hihat_val']; exact hi)
      rw [hihat_val'] at hj1_raw
      have hj1 : rOffset D A i ≤ jhat1 ∧ jhat1 < rOffset D A i + D ∧ jhat1 < rOffset D A (i + 1) ∧
          jhat1 < blockLengthN D A ∧ jhat1 = u1 + rOffset D A i := by
        dsimp only [D, jhat1, u1, b1]; rw [hihat_val]; exact hj1_raw
      have hle_jhat1 : hammingDist x (encG D A jhat) ≤ hammingDist x (encG D A jhat1) := by
        dsimp only [jhat]; rw [hdec_eq]
        change hammingDist x (encG D A (if ihat = 0 then jhat1 else if ihat = 2 ^ k - 1 then jhat2
          else if hammingDist x (encG D A jhat1) ≤ hammingDist x (encG D A jhat2) then jhat1
          else jhat2)) ≤ _
        rw [hihat_val]
        by_cases h0 : i = 0
        · simp [h0]
        · have htop : i ≠ 2 ^ k - 1 := by omega
          simp only [h0, ↓reduceIte, htop]
          split_ifs with hcmp
          · exact le_rfl
          · exact Nat.le_of_not_le hcmp
      refine hle_jhat1.trans ?_
      let H₁ : List (Fin (blockLen n D)) :=
        (List.finRange D).map fun q ↦ ⟨q.val, by rw [blockLen_def]; omega⟩
      have hnodup : H₁.Nodup :=
        (List.nodup_finRange D).map fun a b hab ↦
          Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
      have hlen_H1 : H₁.length = D := by simp [H₁]
      have hcntD := (length_filter_diffPosList_lt_wWord (D := D) hi A).1
      have heq_compl : ∀ p : Fin (blockLen n D), p ∉ H₁ → encG D A jhat1 p = encG D A j p := by
        intro p hp
        have hgeD : D ≤ p.val := by
          by_contra hlt; rw [not_le] at hlt
          apply hp; simp only [H₁, List.mem_map, List.mem_finRange, true_and]
          exact ⟨⟨p.val, hlt⟩, Fin.ext rfl⟩
        have hg1 : encG D A jhat1 p = wWord D A i p := by
          rw [encG_eq_of_mem_block D A hi hj1.1 hj1.2.2.1]
          exact interpWord_wWord_eq_self_of_t_le A D (by rw [hcntD]; omega) hgeD
        have hjl_ltD : j < rOffset D A i + D := by dsimp only [D, i] at hj_ltD ⊢; exact hj_ltD
        have hg2 : encG D A j p = wWord D A i p := by
          rw [encG_eq_of_mem_block D A hi hlow hhigh]
          exact interpWord_wWord_eq_self_of_t_le A D (by rw [hcntD]; omega) hgeD
        exact hg1.trans hg2.symm
      have hrestrict : ∀ j' : ℕ, rOffset D A i ≤ j' → j' < rOffset D A i + D →
          restrictList (encG D A j' + wWord D A i) H₁ =
            unaryEnc H₁.length (j' - rOffset D A i) := by
        intro j' hj'_lo hj'_hi
        ext m
        have hmD : m.val < D := by simpa [hlen_H1] using m.isLt
        have hm_hVec : m.val < (hVec D A i).length := by
          rw [length_hVec, hammingDist_wWord_succ D A hi]; omega
        have hdiff_eq := chunkS1_diff_prefix hD hi A m.val hmD
        have hbl : blockLen n D = 2 * n + 3 * D := blockLen_def n D
        have hget_H1 : H₁[m] = (hVec D A i)[m.val]'hm_hVec := by
          have h1 : H₁[m] = ⟨m.val, by omega⟩ := by
            simp only [H₁, Fin.getElem_fin, List.getElem_map, List.getElem_finRange, Fin.val_cast]
          have h2 : (hVec D A i)[m.val]'hm_hVec =
              (diffPosList (wWord D A i) (wWord D A (i + 1)))[m.val]'(by
                rw [length_diffPosList, hammingDist_wWord_succ D A hi]; omega) := by
            simp [hVec_def]
          rw [h1, h2, hdiff_eq]
        have hj'_hi_block : j' < rOffset D A (i + 1) := by
          have h5 : 5 * D ≤ hammingDist (wWord D A i) (wWord D A (i + 1)) :=
            (hammingDist_wWord_succ_bounds hG hli hi).1
          rw [rOffset_succ]; omega
        have hidx : (hVec D A i)[m.val]'hm_hVec =
            (hVec D A i)[(⟨m.val, hm_hVec⟩ : Fin (hVec D A i).length)] := rfl
        have hres := encG_add_wWord_restrict_eq_unaryEnc (D := D) hi hj'_lo hj'_hi_block
          ⟨m.val, hm_hVec⟩
        rw [restrictList_def, hget_H1, hidx, hres, unaryEnc_def, unaryEnc_def]
      have h_x_restrict : restrictList (x + wWord D A i) H₁ ∘ Fin.cast hlen_H1.symm =
          chunkS1 x + Function.const (Fin D) b1 := by
        ext q
        have hb1' : b1 = parityBit i := by dsimp only [D, i, b1] at hb1_eq ⊢; exact hb1_eq
        have hget_q : H₁[(Fin.cast hlen_H1.symm q)] = ⟨q.val, by rw [blockLen_def]; omega⟩ := by
          simp only [H₁, Fin.getElem_fin, List.getElem_map, List.getElem_finRange, Fin.val_cast]
        simp only [Function.comp_apply, restrictList_add, Pi.add_apply, restrictList_def, hget_q,
          chunkS1_def, hb1', Function.const_apply]
        congr 1
        exact (chunkS1_def (wWord D A i) q).symm.trans
          (congrFun (chunkS1_wWord D A (Nat.lt_of_succ_lt hi)) q)
      have h_jhat1_sub : jhat1 - rOffset D A i = u1 := by
        have h := hj1.2.2.2.2; omega
      have h_u1_eq : u1 = unaryDec H₁.length (restrictList (x + wWord D A i) H₁) := by
        dsimp only [u1]
        rw [← h_x_restrict, unaryDec_comp_cast hlen_H1]
      have h_unary := hammingDist_unaryEnc_unaryDec_le H₁.length (restrictList (x + wWord D A i) H₁)
        (v := j - rOffset D A i) (by rw [hlen_H1]; dsimp only [D, i] at hj_ltD ⊢; omega)
      rw [← h_u1_eq, ← h_jhat1_sub] at h_unary
      rw [← hrestrict jhat1 hj1.1 hj1.2.1,
        ← hrestrict j hlow (by dsimp only [D, i] at hj_ltD ⊢; exact hj_ltD)] at h_unary
      simp only [restrictList_add] at h_unary
      exact hammingDist_le_of_eqOn_compl_list x (encG D A jhat1) (encG D A j) H₁ hnodup
        (restrictList (wWord D A i) H₁) heq_compl h_unary
    · -- Subcase 3b: `ihat = i + 1`, `r_{i+1} - D < j`
      have hihat_val : ihat = i + 1 := hihat_eq
      have hihat_val' : ((brcEquiv k).symm (decC (chunkC1 x))).val = i + 1 := hihat_eq
      obtain ⟨hj2_lo_raw, hj2_sub_lo_raw, hj2_hi_raw, _, _, hj2_eq_raw⟩ :=
        hj2_prop (by rw [hihat_val']; omega) (by rw [hihat_val']; exact hi)
      have hihat_sub : ihat - 1 = i := by rw [hihat_val]; omega
      have hj2_lo : rOffset D A i ≤ jhat2 := by
        rw [← hihat_sub]; exact hj2_lo_raw
      have hj2_sub_lo : rOffset D A (i + 1) - D ≤ jhat2 := by
        rw [← hihat_val]; exact hj2_sub_lo_raw
      have hj2_hi : jhat2 < rOffset D A (i + 1) := by
        rw [← hihat_val]; exact hj2_hi_raw
      have hj2_eq : jhat2 = u2 + (rOffset D A (i + 1) - D) := by
        rw [← hihat_val]; exact hj2_eq_raw
      have hle_jhat2 : hammingDist x (encG D A jhat) ≤ hammingDist x (encG D A jhat2) := by
        dsimp only [jhat]; rw [hdec_eq]
        change hammingDist x (encG D A (if ihat = 0 then jhat1 else if ihat = 2 ^ k - 1 then jhat2
          else if hammingDist x (encG D A jhat1) ≤ hammingDist x (encG D A jhat2) then jhat1
          else jhat2)) ≤ _
        rw [hihat_val, ite_eq_right (by omega : i + 1 ≠ 0)]
        by_cases htop : i + 1 = 2 ^ k - 1
        · simp [htop]
        · simp only [htop, ↓reduceIte]
          split_ifs with hcmp
          · exact hcmp
          · exact le_rfl
      refine hle_jhat2.trans ?_
      let H₃ : List (Fin (blockLen n D)) :=
        (List.finRange (D - 1)).map fun q ↦ ⟨2 * D + 2 * n + q.val, by rw [blockLen_def]; omega⟩
      have hnodup : H₃.Nodup :=
        (List.nodup_finRange (D - 1)).map fun a b hab ↦
          Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
      have hlen_H3 : H₃.length = D - 1 := by simp [H₃]
      have hΔ_eq : hammingDist (wWord D A i) (wWord D A (i + 1)) =
          2 * hammingDist (grayCodeword A ⟨i, Nat.lt_of_succ_lt hi⟩)
            (grayCodeword A ⟨i + 1, hi⟩) + 3 * D := by
        rw [hammingDist_wWord_succ D A hi, grayCodeword_succ A hi,
          TauCeti.hammingDist_eq_hammingNorm_sub', add_sub_cancel_left]
      have hcnt_2D2n := (length_filter_diffPosList_lt_wWord (D := D) hi A).2.2.2
      have hri_diff : rOffset D A (i + 1) - D - rOffset D A i =
          hammingDist (wWord D A i) (wWord D A (i + 1)) - D := by
        rw [rOffset_succ]; omega
      have hj_lo_sub : rOffset D A (i + 1) - D ≤ j := by
        dsimp only [D, i] at h_not_low ⊢; omega
      have heq_compl : ∀ p : Fin (blockLen n D), p ∉ H₃ → encG D A jhat2 p = encG D A j p := by
        intro p hp
        by_cases hlt_2D2n : p.val < 2 * D + 2 * n
        · have hg1 : encG D A jhat2 p = wWord D A (i + 1) p := by
            rw [encG_eq_of_mem_block D A hi hj2_lo hj2_hi]
            refine interpWord_wWord_eq_succ_of_le_t A (2 * D + 2 * n) ?_ ?_ hlt_2D2n
            · rw [hcnt_2D2n]; omega
            · rw [rOffset_succ] at hj2_hi; omega
          have hg2 : encG D A j p = wWord D A (i + 1) p := by
            rw [encG_eq_of_mem_block D A hi hlow hhigh]
            refine interpWord_wWord_eq_succ_of_le_t A (2 * D + 2 * n) ?_ ?_ hlt_2D2n
            · rw [hcnt_2D2n]; omega
            · rw [rOffset_succ] at hhigh; omega
          exact hg1.trans hg2.symm
        · have hplast : p = ⟨blockLen n D - 1, by rw [blockLen_def]; omega⟩ := by
            have hp_lt : p.val < 2 * n + 3 * D := by simpa [blockLen_def] using p.isLt
            have hbl : blockLen n D = 2 * n + 3 * D := blockLen_def n D
            by_contra hne
            have hp_ne : p.val ≠ 2 * n + 3 * D - 1 :=
              fun hv ↦ hne (Fin.ext (by dsimp; omega))
            apply hp; simp only [H₃, List.mem_map, List.mem_finRange, true_and]
            refine ⟨⟨p.val - (2 * D + 2 * n), by omega⟩, Fin.ext (by dsimp; omega)⟩
          rw [hplast]
          exact (encG_apply_last_eq_wWord hD hi A hj2_lo hj2_hi).trans
            (encG_apply_last_eq_wWord hD hi A hlow hhigh).symm
      have hrestrict : ∀ j' : ℕ, rOffset D A (i + 1) - D ≤ j' → j' < rOffset D A (i + 1) →
          restrictList (encG D A j' + wWord D A i) H₃ =
            unaryEnc H₃.length (j' - (rOffset D A (i + 1) - D)) := by
        intro j' hj'_lo hj'_hi
        have hj'_block_lo : rOffset D A i ≤ j' := by
          have h5 : 5 * D ≤ hammingDist (wWord D A i) (wWord D A (i + 1)) :=
            (hammingDist_wWord_succ_bounds hG hli hi).1
          rw [rOffset_succ] at hj'_lo; omega
        ext m
        have hbl : blockLen n D = 2 * n + 3 * D := blockLen_def n D
        have hm_sub : m.val < D - 1 := by simpa [hlen_H3] using m.isLt
        have hm_D : m.val < D := by omega
        have hsuff := chunkS3_diff_suffix hD hi A m.val hm_D
        set Δ := hammingDist (wWord D A i) (wWord D A (i + 1))
        have hget_H3 : H₃[m] = (diffPosList (wWord D A i) (wWord D A (i + 1)))[Δ - D + m.val]'(by
            rw [length_diffPosList]; dsimp only [Δ]
            rw [hammingDist_wWord_succ D A hi]; omega) := by
          rw [hsuff]
          simp only [H₃, Fin.getElem_fin, List.getElem_map, List.getElem_finRange, Fin.val_cast]
        have hlen_L : Δ - D + m.val < (diffPosList (wWord D A i) (wWord D A (i + 1))).length := by
          rw [length_diffPosList]; dsimp only [Δ]; rw [hammingDist_wWord_succ D A hi]; omega
        rw [restrictList_def, Pi.add_apply, encG_eq_of_mem_block D A hi hj'_block_lo hj'_hi,
          hget_H3]
        have hw_i : wWord D A i (diffPosList (wWord D A i) (wWord D A (i + 1)))[Δ - D + m.val] =
            parityBit i := by
          rw [hsuff]
          have h1 : wWord D A i ⟨2 * D + 2 * n + m.val, by omega⟩ =
              chunkS3 (wWord D A i) ⟨m.val, hm_D⟩ :=
            (chunkS3_def (wWord D A i) ⟨m.val, hm_D⟩).symm
          rw [h1, chunkS3_wWord D A (Nat.lt_of_succ_lt hi)]; rfl
        have hw_i1 : wWord D A (i + 1)
            (diffPosList (wWord D A i) (wWord D A (i + 1)))[Δ - D + m.val] = parityBit (i + 1) := by
          rw [hsuff]
          have h1 : wWord D A (i + 1) ⟨2 * D + 2 * n + m.val, by omega⟩ =
              chunkS3 (wWord D A (i + 1)) ⟨m.val, hm_D⟩ :=
            (chunkS3_def (wWord D A (i + 1)) ⟨m.val, hm_D⟩).symm
          rw [h1, chunkS3_wWord D A hi]; rfl
        by_cases hm_lt : m.val < j' - (rOffset D A (i + 1) - D)
        · have hidx_lt : Δ - D + m.val < j' - rOffset D A i := by dsimp only [Δ] at *; omega
          rw [interpWord_apply_getElem_lt _ _ hidx_lt hlen_L, hw_i1, hw_i,
            parityBit_succ_eq_add_one, add_right_comm, zmod2_add_self, zero_add,
            unaryEnc_apply_lt m (by simpa [hlen_H3] using hm_lt)]
        · have hidx_ge : j' - rOffset D A i ≤ Δ - D + m.val := by dsimp only [Δ] at *; omega
          rw [interpWord_apply_getElem_ge _ _ hidx_ge hlen_L, hw_i, zmod2_add_self,
            unaryEnc_apply_ge m (by simpa [hlen_H3] using Nat.le_of_not_lt hm_lt)]
      have h_x_restrict : restrictList (x + wWord D A i) H₃ ∘ Fin.cast hlen_H3.symm =
          chunkS3Init x + Function.const (Fin (D - 1)) (b1 + 1) := by
        ext q
        have hbl : blockLen n D = 2 * n + 3 * D := blockLen_def n D
        have hq_lt : q.val < D - 1 := q.isLt
        have hb1' : b1 + 1 = parityBit i := by
          dsimp only [D, i, b1] at hb1_eq ⊢; rw [hb1_eq, ← parityBit_eq_succ_add_one]
        have hget_q : H₃[(Fin.cast hlen_H3.symm q)] =
            ⟨2 * D + 2 * n + q.val, by omega⟩ := by
          simp only [H₃, Fin.getElem_fin, List.getElem_map, List.getElem_finRange, Fin.val_cast]
        simp only [Function.comp_apply, restrictList_add, Pi.add_apply, restrictList_def, hget_q,
          chunkS3Init_def, hb1', Function.const_apply]
        congr 1
        let q' : Fin D := ⟨q.val, by omega⟩
        have hs3 : wWord D A i ⟨2 * D + 2 * n + q'.val, by omega⟩ =
            chunkS3 (wWord D A i) q' := (chunkS3_def (wWord D A i) q').symm
        rw [hs3, chunkS3_wWord D A (Nat.lt_of_succ_lt hi)]; rfl
      have h_jhat2_sub : jhat2 - (rOffset D A (i + 1) - D) = u2 := by omega
      have h_u2_eq : u2 = unaryDec H₃.length (restrictList (x + wWord D A i) H₃) := by
        dsimp only [u2]
        rw [← h_x_restrict, unaryDec_comp_cast hlen_H3]
      have h_unary := hammingDist_unaryEnc_unaryDec_le H₃.length (restrictList (x + wWord D A i) H₃)
        (v := j - (rOffset D A (i + 1) - D)) (by rw [hlen_H3]; omega)
      rw [← h_u2_eq, ← h_jhat2_sub] at h_unary
      rw [← hrestrict jhat2 hj2_sub_lo hj2_hi, ← hrestrict j hj_lo_sub hhigh] at h_unary
      simp only [restrictList_add] at h_unary
      exact hammingDist_le_of_eqOn_compl_list x (encG D A jhat2) (encG D A j) H₃ hnodup
        (restrictList (wWord D A i) H₃) heq_compl h_unary

/-- Specialization of `hammingDist_received_decG_le` (`lem:returncloser`) to noisy received
word `x = encG D A j + η`. -/
theorem hammingDist_add_noise_decG_le {k n : ℕ} {C : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {A : Matrix (Fin k) (Fin n) (ZMod 2)} (hk : 1 ≤ k) (hG : C.IsGeneratorMatrix A)
    (hli : LinearIndependent (ZMod 2) A.row) (decC : (Fin n → ZMod 2) → Fin k → ZMod 2)
    (coins : Fin 3 → Bool) {j : ℕ} (hj : j < blockLengthN (codeMinDist C) A)
    (η : Fin (blockLen n (codeMinDist C)) → ZMod 2)
    (hfull : FullChunksCorrect (codeMinDist C) A decC coins j (encG (codeMinDist C) A j + η)) :
    let D := codeMinDist C
    hammingDist (encG D A j + η) (encG D A (decG D A decC coins (encG D A j + η))) ≤
      hammingDist (encG D A j + η) (encG D A j) :=
  hammingDist_received_decG_le hk hG hli decC coins hj hfull

/-! ### Main Robustness Tail Bound (`thm:main`) -/

private lemma measureReal_fullChunksCorrect_compl_le {k n : ℕ}
    {C : TauCeti.LinearCode (ZMod 2) (Fin n)} {A : Matrix (Fin k) (Fin n) (ZMod 2)}
    (hk : 1 ≤ k) (hG : C.IsGeneratorMatrix A) (hli : LinearIndependent (ZMod 2) A.row)
    (decC : (Fin n → ZMod 2) → Fin k → ZMod 2) {j : ℕ} (hj : j < blockLengthN (codeMinDist C) A)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    let D := codeMinDist C
    let μ := noiseAndCoinsPMF (blockLen n D) hp0.le (by linarith)
    μ.toMeasure.real
        {q | ¬ FullChunksCorrect D A decC q.2 j (encG D A j + q.1)} ≤
      5 * codeFailProb A decC hp0.le (by linarith) := by
  intro D μ
  have hp1' : p ≤ 1 := by linarith
  have hD : 0 < D := codeMinDist_pos_of_isGeneratorMatrix hk hG hli
  set g := encG D A j
  set i := locateBlock D A j
  have hi : i + 1 < 2 ^ k := (locateBlock_spec hk hj).1
  let S_s1 : Set ((Fin (blockLen n D) → ZMod 2) × (Fin 3 → Bool)) :=
    {q | (chunkS1 g = chunkS1 (wWord D A i) ∨ chunkS1 g = chunkS1 (wWord D A (i + 1))) ∧
      Function.const (Fin D) (majBit (q.2 0) (chunkS1 (g + q.1))) ≠ chunkS1 g}
  let S_c1 : Set ((Fin (blockLen n D) → ZMod 2) × (Fin 3 → Bool)) :=
    {q | (chunkC1 g = chunkC1 (wWord D A i) ∨ chunkC1 g = chunkC1 (wWord D A (i + 1))) ∧
      encC A (decC (chunkC1 (g + q.1))) ≠ chunkC1 g}
  let S_s2 : Set ((Fin (blockLen n D) → ZMod 2) × (Fin 3 → Bool)) :=
    {q | (chunkS2 g = chunkS2 (wWord D A i) ∨ chunkS2 g = chunkS2 (wWord D A (i + 1))) ∧
      Function.const (Fin D) (majBit (q.2 1) (chunkS2 (g + q.1))) ≠ chunkS2 g}
  let S_c2 : Set ((Fin (blockLen n D) → ZMod 2) × (Fin 3 → Bool)) :=
    {q | (chunkC2 g = chunkC2 (wWord D A i) ∨ chunkC2 g = chunkC2 (wWord D A (i + 1))) ∧
      encC A (decC (chunkC2 (g + q.1))) ≠ chunkC2 g}
  let S_s3 : Set ((Fin (blockLen n D) → ZMod 2) × (Fin 3 → Bool)) :=
    {q | (chunkS3 g = chunkS3 (wWord D A i) ∨ chunkS3 g = chunkS3 (wWord D A (i + 1))) ∧
      Function.const (Fin D) (majBit (q.2 2) (chunkS3 (g + q.1))) ≠ chunkS3 g}
  have hsub : {q : (Fin (blockLen n D) → ZMod 2) × (Fin 3 → Bool) |
      ¬ FullChunksCorrect D A decC q.2 j (g + q.1)} ⊆
      S_s1 ∪ S_c1 ∪ S_s2 ∪ S_c2 ∪ S_s3 := by
    intro q hq
    by_contra hnot
    have h1 : ¬ q ∈ S_s1 := fun h ↦ hnot (Or.inl (Or.inl (Or.inl (Or.inl h))))
    have h2 : ¬ q ∈ S_c1 := fun h ↦ hnot (Or.inl (Or.inl (Or.inl (Or.inr h))))
    have h3 : ¬ q ∈ S_s2 := fun h ↦ hnot (Or.inl (Or.inl (Or.inr h)))
    have h4 : ¬ q ∈ S_c2 := fun h ↦ hnot (Or.inl (Or.inr h))
    have h5 : ¬ q ∈ S_s3 := fun h ↦ hnot (Or.inr h)
    apply hq
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · intro hm; by_contra hne; exact h1 ⟨hm, hne⟩
    · intro hm; by_contra hne; exact h2 ⟨hm, hne⟩
    · intro hm; by_contra hne; exact h3 ⟨hm, hne⟩
    · intro hm; by_contra hne; exact h4 ⟨hm, hne⟩
    · intro hm; by_contra hne; exact h5 ⟨hm, hne⟩
  have hS_helper :
      ∀ (idx : Fin 3) (chunkS : (Fin (blockLen n D) → ZMod 2) → Fin D → ZMod 2)
        (hmap : ∀ P : ((Fin D → ZMod 2) × Bool) → Prop,
          μ.toMeasure.real {q | P (chunkS q.1, q.2 idx)} =
            (berVecAndCoinPMF D hp0.le hp1').toMeasure.real {qc | P qc})
        (hadd : ∀ x y, chunkS (x + y) = chunkS x + chunkS y)
        (hs_i : chunkS (wWord D A i) = Function.const (Fin D) (parityBit i))
        (hs_i1 : chunkS (wWord D A (i + 1)) = Function.const (Fin D) (parityBit (i + 1))),
      μ.toMeasure.real
          {q | (chunkS g = chunkS (wWord D A i) ∨ chunkS g = chunkS (wWord D A (i + 1))) ∧
            Function.const (Fin D) (majBit (q.2 idx) (chunkS (g + q.1))) ≠ chunkS g} ≤
        codeFailProb A decC hp0.le hp1' := by
    intro idx chunkS hmap hadd hs_i hs_i1
    by_cases hfull_s : chunkS g = chunkS (wWord D A i) ∨ chunkS g = chunkS (wWord D A (i + 1))
    · have hb : ∃ b : ZMod 2, chunkS g = Function.const (Fin D) b := by
        rcases hfull_s with h | h
        · exact ⟨parityBit i, h.trans hs_i⟩
        · exact ⟨parityBit (i + 1), h.trans hs_i1⟩
      rcases hb with ⟨b, hb_eq⟩
      have hset :
          {q : (Fin (blockLen n D) → ZMod 2) × (Fin 3 → Bool) |
            (chunkS g = chunkS (wWord D A i) ∨ chunkS g = chunkS (wWord D A (i + 1))) ∧
            Function.const (Fin D) (majBit (q.2 idx) (chunkS (g + q.1))) ≠ chunkS g} =
          {q : (Fin (blockLen n D) → ZMod 2) × (Fin 3 → Bool) |
            majBit (q.2 idx) (Function.const (Fin D) b + chunkS q.1) ≠ b} := by
        ext q
        simp only [Set.mem_ofPred_eq]
        rw [hadd, hb_eq]
        constructor
        · intro ⟨_, hne⟩ heq; apply hne; rw [heq]
        · intro hne
          exact ⟨by rw [← hb_eq]; exact hfull_s, fun heq ↦ hne (congrFun heq ⟨0, hD⟩)⟩
      rw [hset, hmap (fun qc ↦ majBit qc.2 (Function.const (Fin D) b + qc.1) ≠ b)]
      exact lem_dist_2dc hk hG hli decC hp0 hp1 b
    · have hempty :
          {q : (Fin (blockLen n D) → ZMod 2) × (Fin 3 → Bool) |
            (chunkS g = chunkS (wWord D A i) ∨ chunkS g = chunkS (wWord D A (i + 1))) ∧
            Function.const (Fin D) (majBit (q.2 idx) (chunkS (g + q.1))) ≠ chunkS g} = ∅ := by
        ext q; simp [hfull_s]
      rw [hempty, MeasureTheory.measureReal_empty]
      exact codeFailProb_nonneg A decC hp0.le hp1'
  have hC_helper :
      ∀ (chunkC : (Fin (blockLen n D) → ZMod 2) → Fin n → ZMod 2)
        (hmap : ∀ P : (Fin n → ZMod 2) → Prop,
          μ.toMeasure.real {q | P (chunkC q.1)} =
            (berVecPMF n hp0.le hp1').toMeasure.real {c | P c})
        (hadd : ∀ x y, chunkC (x + y) = chunkC x + chunkC y)
        (hc_i : chunkC (wWord D A i) = grayCodeword A ⟨i, Nat.lt_of_succ_lt hi⟩)
        (hc_i1 : chunkC (wWord D A (i + 1)) = grayCodeword A ⟨i + 1, hi⟩),
      μ.toMeasure.real
          {q | (chunkC g = chunkC (wWord D A i) ∨ chunkC g = chunkC (wWord D A (i + 1))) ∧
            encC A (decC (chunkC (g + q.1))) ≠ chunkC g} ≤
        codeFailProb A decC hp0.le hp1' := by
    intro chunkC hmap hadd hc_i hc_i1
    by_cases hfull_c : chunkC g = chunkC (wWord D A i) ∨ chunkC g = chunkC (wWord D A (i + 1))
    · have hv : ∃ v : Fin k → ZMod 2, chunkC g = encC A v := by
        rcases hfull_c with h | h
        · exact ⟨brc k ⟨i, Nat.lt_of_succ_lt hi⟩, h.trans (hc_i.trans (encC_brc A _).symm)⟩
        · exact ⟨brc k ⟨i + 1, hi⟩, h.trans (hc_i1.trans (encC_brc A _).symm)⟩
      rcases hv with ⟨v, hv_eq⟩
      have hsub_c :
          {q : (Fin (blockLen n D) → ZMod 2) × (Fin 3 → Bool) |
            (chunkC g = chunkC (wWord D A i) ∨ chunkC g = chunkC (wWord D A (i + 1))) ∧
            encC A (decC (chunkC (g + q.1))) ≠ chunkC g} ⊆
          {q : (Fin (blockLen n D) → ZMod 2) × (Fin 3 → Bool) |
            decC (encC A v + chunkC q.1) ≠ v} := by
        intro q hq
        simp only [Set.mem_ofPred_eq, hadd, hv_eq] at hq ⊢
        intro heq; apply hq.2; rw [heq]
      calc μ.toMeasure.real _ ≤ μ.toMeasure.real
            {q : (Fin (blockLen n D) → ZMod 2) × (Fin 3 → Bool) |
              decC (encC A v + chunkC q.1) ≠ v} := MeasureTheory.measureReal_mono hsub_c
        _ = (berVecPMF n hp0.le hp1').toMeasure.real {η | decC (encC A v + η) ≠ v} :=
          hmap (fun η ↦ decC (encC A v + η) ≠ v)
        _ ≤ codeFailProb A decC hp0.le hp1' := le_codeFailProb A decC hp0.le hp1' v
    · have hempty :
          {q : (Fin (blockLen n D) → ZMod 2) × (Fin 3 → Bool) |
            (chunkC g = chunkC (wWord D A i) ∨ chunkC g = chunkC (wWord D A (i + 1))) ∧
            encC A (decC (chunkC (g + q.1))) ≠ chunkC g} = ∅ := by
        ext q; simp [hfull_c]
      rw [hempty, MeasureTheory.measureReal_empty]
      exact codeFailProb_nonneg A decC hp0.le hp1'
  have hs1 := hS_helper 0 chunkS1 (noiseAndCoinsPMF_toMeasure_real_chunkS1_coin0 n D hp0.le hp1')
    chunkS1_add (chunkS1_wWord D A (Nat.lt_of_succ_lt hi)) (chunkS1_wWord D A hi)
  have hs2 := hS_helper 1 chunkS2 (noiseAndCoinsPMF_toMeasure_real_chunkS2_coin1 n D hp0.le hp1')
    chunkS2_add (chunkS2_wWord D A (Nat.lt_of_succ_lt hi)) (chunkS2_wWord D A hi)
  have hs3 := hS_helper 2 chunkS3 (noiseAndCoinsPMF_toMeasure_real_chunkS3_coin2 n D hp0.le hp1')
    chunkS3_add (chunkS3_wWord D A (Nat.lt_of_succ_lt hi)) (chunkS3_wWord D A hi)
  have hc1 := hC_helper chunkC1 (noiseAndCoinsPMF_toMeasure_real_chunkC1 n D hp0.le hp1')
    chunkC1_add (chunkC1_wWord D A (Nat.lt_of_succ_lt hi)) (chunkC1_wWord D A hi)
  have hc2 := hC_helper chunkC2 (noiseAndCoinsPMF_toMeasure_real_chunkC2 n D hp0.le hp1')
    chunkC2_add (chunkC2_wWord D A (Nat.lt_of_succ_lt hi)) (chunkC2_wWord D A hi)
  have hm0 := MeasureTheory.measureReal_mono (μ := μ.toMeasure) hsub
  have hu1 := MeasureTheory.measureReal_union_le (μ := μ.toMeasure)
    (S_s1 ∪ S_c1 ∪ S_s2 ∪ S_c2) S_s3
  have hu2 := MeasureTheory.measureReal_union_le (μ := μ.toMeasure) (S_s1 ∪ S_c1 ∪ S_s2) S_c2
  have hu3 := MeasureTheory.measureReal_union_le (μ := μ.toMeasure) (S_s1 ∪ S_c1) S_s2
  have hu4 := MeasureTheory.measureReal_union_le (μ := μ.toMeasure) S_s1 S_c1
  linarith

private lemma measureReal_fullChunksCorrect_and_decG_eq_le {k n : ℕ}
    {C : TauCeti.LinearCode (ZMod 2) (Fin n)} {A : Matrix (Fin k) (Fin n) (ZMod 2)}
    (hk : 1 ≤ k) (hG : C.IsGeneratorMatrix A) (hli : LinearIndependent (ZMod 2) A.row)
    (decC : (Fin n → ZMod 2) → Fin k → ZMod 2) {j : ℕ}
    (hj : j < blockLengthN (codeMinDist C) A) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (jhat : ℕ) :
    let D := codeMinDist C
    let α : ℝ := (1 - 2 * p) ^ 2 / (4 * p + 2)
    (noiseAndCoinsPMF (blockLen n D) hp0.le (by linarith)).toMeasure.real
        {q | FullChunksCorrect D A decC q.2 j (encG D A j + q.1) ∧
          decG D A decC q.2 (encG D A j + q.1) = jhat} ≤
      Real.exp (-α * (((j : ℤ) - (jhat : ℤ)).natAbs : ℝ)) := by
  intro D α
  have hp1' : p ≤ 1 := by linarith
  set μ := noiseAndCoinsPMF (blockLen n D) hp0.le hp1'
  let E : Set ((Fin (blockLen n D) → ZMod 2) × (Fin 3 → Bool)) :=
    {q | FullChunksCorrect D A decC q.2 j (encG D A j + q.1) ∧
      decG D A decC q.2 (encG D A j + q.1) = jhat}
  by_cases hne : E.Nonempty
  · obtain ⟨q₀, hq₀_full, hq₀_eq⟩ := hne
    have hdist_eq : hammingDist (encG D A j) (encG D A jhat) =
        ((j : ℤ) - (jhat : ℤ)).natAbs := by
      rw [← hq₀_eq]
      exact hammingDist_encG_decG_eq_natAbs hk hG hli decC q₀.2 hj hq₀_full
    let P : (Fin (blockLen n D) → ZMod 2) → Prop :=
      fun η ↦ hammingDist (encG D A jhat) (encG D A j + η) ≤
        hammingDist (encG D A j) (encG D A j + η)
    have hE_sub : E ⊆ {q | P q.1} := by
      intro q hq
      simp only [Set.mem_ofPred_eq, E, P] at hq ⊢
      rw [hammingDist_comm (encG D A jhat), hammingDist_comm (encG D A j), ← hq.2]
      exact hammingDist_received_decG_le hk hG hli decC q.2 hj hq.1
    calc μ.toMeasure.real E
        ≤ μ.toMeasure.real {q | P q.1} := MeasureTheory.measureReal_mono hE_sub
      _ = (berVecPMF (blockLen n D) hp0.le hp1').toMeasure.real {η | P η} :=
          noiseAndCoinsPMF_toMeasure_real_fst (blockLen n D) hp0.le hp1' P
      _ ≤ Real.exp (-α * (hammingDist (encG D A j) (encG D A jhat) : ℝ)) :=
          lem_noise_chernoff (encG D A j) (encG D A jhat) hp0 hp1
      _ = Real.exp (-α * (((j : ℤ) - (jhat : ℤ)).natAbs : ℝ)) := by rw [hdist_eq]
  · change μ.toMeasure.real E ≤ _
    rw [Set.not_nonempty_iff_eq_empty.mp hne, MeasureTheory.measureReal_empty]
    exact (Real.exp_pos _).le

/-- Non-strict version of `thm:main` (`L794`, `L806`): for `p ∈ (0, 1/2)`, `j < blockLengthN`, and
`t : ℕ`, `Pr[|j - decG(...)| ≥ t] ≤ γ * exp(-α * t) + 5 * P_fail(C)` with the repaired positive
decay constant `α = (1 - 2p)^2 / (4p + 2)` and `γ = 2 / (1 - exp(-α))`. -/
theorem decG_error_tail_bound_ge {k n : ℕ} {C : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {A : Matrix (Fin k) (Fin n) (ZMod 2)} (hk : 1 ≤ k) (hG : C.IsGeneratorMatrix A)
    (hli : LinearIndependent (ZMod 2) A.row) (decC : (Fin n → ZMod 2) → Fin k → ZMod 2)
    {j t : ℕ} (hj : j < blockLengthN (codeMinDist C) A) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    let D := codeMinDist C
    let α : ℝ := (1 - 2 * p) ^ 2 / (4 * p + 2)
    let γ : ℝ := 2 / (1 - Real.exp (-α))
    (noiseAndCoinsPMF (blockLen n D) hp0.le (by linarith)).toMeasure.real
        {q | t ≤ ((j : ℤ) - (decG D A decC q.2 (encG D A j + q.1) : ℤ)).natAbs} ≤
      γ * Real.exp (-α * (t : ℝ)) + 5 * codeFailProb A decC hp0.le (by linarith) := by
  intro D α γ
  have hp1' : p ≤ 1 := by linarith
  set μ := noiseAndCoinsPMF (blockLen n D) hp0.le hp1'
  set N := blockLengthN D A
  let S : Set ((Fin (blockLen n D) → ZMod 2) × (Fin 3 → Bool)) :=
    {q | ¬ FullChunksCorrect D A decC q.2 j (encG D A j + q.1)}
  let E : ℕ → Set ((Fin (blockLen n D) → ZMod 2) × (Fin 3 → Bool)) := fun jhat ↦
    {q | FullChunksCorrect D A decC q.2 j (encG D A j + q.1) ∧
      decG D A decC q.2 (encG D A j + q.1) = jhat}
  have hE_bound : ∀ jhat : ℕ, μ.toMeasure.real (E jhat) ≤
      Real.exp (-α * (((j : ℤ) - (jhat : ℤ)).natAbs : ℝ)) :=
    measureReal_fullChunksCorrect_and_decG_eq_le hk hG hli decC hj hp0 hp1
  let Z : ℕ → Set ((Fin (blockLen n D) → ZMod 2) × (Fin 3 → Bool)) := fun z ↦
    {q | FullChunksCorrect D A decC q.2 j (encG D A j + q.1) ∧
      ((j : ℤ) - (decG D A decC q.2 (encG D A j + q.1) : ℤ)).natAbs = z}
  have hZ_bound : ∀ z : ℕ, μ.toMeasure.real (Z z) ≤ 2 * Real.exp (-α * (z : ℝ)) := by
    intro z
    have hZ_sub : Z z ⊆ E (j + z) ∪ (if z ≤ j then E (j - z) else ∅) := by
      intro q hq
      simp only [Set.mem_ofPred_eq, Z] at hq
      have hcases : decG D A decC q.2 (encG D A j + q.1) = j + z ∨
          (z ≤ j ∧ decG D A decC q.2 (encG D A j + q.1) = j - z) := by omega
      rcases hcases with heq | ⟨hle, heq⟩
      · exact Or.inl ⟨hq.1, heq⟩
      · exact Or.inr (by simp [hle, E, hq.1, heq])
    have h_plus : ((j : ℤ) - ((j + z : ℕ) : ℤ)).natAbs = z := by omega
    have h_union := (MeasureTheory.measureReal_mono (μ := μ.toMeasure) hZ_sub
      (MeasureTheory.measure_ne_top _ _)).trans (MeasureTheory.measureReal_union_le _ _)
    by_cases hzj : z ≤ j
    · have h_minus : ((j : ℤ) - ((j - z : ℕ) : ℤ)).natAbs = z := by omega
      simp only [hzj, ↓reduceIte] at h_union
      have h1 := hE_bound (j + z)
      have h2 := hE_bound (j - z)
      rw [h_plus] at h1
      rw [h_minus] at h2
      linarith
    · simp only [hzj, ↓reduceIte, MeasureTheory.measureReal_empty, add_zero] at h_union
      have h1 := hE_bound (j + z)
      rw [h_plus] at h1
      have hexp := (Real.exp_pos (-α * (z : ℝ))).le
      linarith
  let bad : Set ((Fin (blockLen n D) → ZMod 2) × (Fin 3 → Bool)) :=
    {q | t ≤ ((j : ℤ) - (decG D A decC q.2 (encG D A j + q.1) : ℤ)).natAbs}
  have hbad_sub : bad ⊆ (bad ∩ Sᶜ) ∪ S := by
    intro q hq
    by_cases hS : q ∈ S
    · exact Or.inr hS
    · exact Or.inl ⟨hq, hS⟩
  have hbad_compl_sub : bad ∩ Sᶜ ⊆ ⋃ m ∈ Finset.range (N - t), Z (t + m) := by
    intro q hq
    obtain ⟨ht_le, hnotS⟩ := hq
    have hfull : FullChunksCorrect D A decC q.2 j (encG D A j + q.1) := by
      simpa [S] using hnotS
    have hlt_N : decG D A decC q.2 (encG D A j + q.1) < N := decG_lt_blockLengthN hk hG hli _ _ _
    set z := ((j : ℤ) - (decG D A decC q.2 (encG D A j + q.1) : ℤ)).natAbs
    have hz_ge : t ≤ z := ht_le
    have hz_lt : z < N := by dsimp only [z]; omega
    simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]
    refine ⟨z - t, by omega, hfull, ?_⟩
    change z = t + (z - t)
    omega
  have hα_pos : 0 < α := by
    have hnum : 0 < (1 - 2 * p) ^ 2 := by nlinarith
    have hden : 0 < 4 * p + 2 := by linarith
    exact div_pos hnum hden
  have hr_lt_one : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr_nonneg : 0 ≤ Real.exp (-α) := (Real.exp_pos _).le
  have hgeom : ∑ m ∈ Finset.range (N - t), (Real.exp (-α)) ^ m ≤ 1 / (1 - Real.exp (-α)) := by
    rw [geom_sum_eq hr_lt_one.ne (N - t)]
    have hnum : 1 - (Real.exp (-α)) ^ (N - t) ≤ 1 := by
      have : 0 ≤ (Real.exp (-α)) ^ (N - t) := pow_nonneg hr_nonneg _
      linarith
    have hden_pos : 0 < 1 - Real.exp (-α) := by linarith
    have heq_neg : ((Real.exp (-α)) ^ (N - t) - 1) / (Real.exp (-α) - 1) =
        (1 - (Real.exp (-α)) ^ (N - t)) / (1 - Real.exp (-α)) := by
      rw [← neg_div_neg_eq]; ring_nf
    rw [heq_neg]
    exact div_le_div_of_nonneg_right hnum hden_pos.le
  have hsum_le : μ.toMeasure.real (bad ∩ Sᶜ) ≤ γ * Real.exp (-α * (t : ℝ)) := by
    calc μ.toMeasure.real (bad ∩ Sᶜ)
        ≤ μ.toMeasure.real (⋃ m ∈ Finset.range (N - t), Z (t + m)) :=
          MeasureTheory.measureReal_mono (μ := μ.toMeasure) hbad_compl_sub
            (MeasureTheory.measure_ne_top _ _)
      _ ≤ ∑ m ∈ Finset.range (N - t), μ.toMeasure.real (Z (t + m)) :=
          MeasureTheory.measureReal_biUnion_finset_le _ _
      _ ≤ ∑ m ∈ Finset.range (N - t), 2 * Real.exp (-α * ((t + m : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun m _ ↦ hZ_bound (t + m)
      _ = 2 * Real.exp (-α * (t : ℝ)) *
            ∑ m ∈ Finset.range (N - t), (Real.exp (-α)) ^ m := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Nat.cast_add, mul_add, Real.exp_add, ← Real.exp_nat_mul, mul_comm (m : ℝ) (-α)]
          ring
      _ ≤ 2 * Real.exp (-α * (t : ℝ)) * (1 / (1 - Real.exp (-α))) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = γ * Real.exp (-α * (t : ℝ)) := by dsimp only [γ]; ring
  have hS_le : μ.toMeasure.real S ≤ 5 * codeFailProb A decC hp0.le hp1' :=
    measureReal_fullChunksCorrect_compl_le hk hG hli decC hj hp0 hp1
  calc μ.toMeasure.real bad
      ≤ μ.toMeasure.real ((bad ∩ Sᶜ) ∪ S) := MeasureTheory.measureReal_mono hbad_sub
    _ ≤ μ.toMeasure.real (bad ∩ Sᶜ) + μ.toMeasure.real S :=
        MeasureTheory.measureReal_union_le _ _
    _ ≤ γ * Real.exp (-α * (t : ℝ)) + 5 * codeFailProb A decC hp0.le hp1' :=
        add_le_add hsum_le hS_le

/-- `thm:main` (`L757–L764`): for `p ∈ (0, 1/2)`, `j < blockLengthN`, and `t : ℕ`,
`Pr[|j - decG(...)| > t] ≤ γ * exp(-α * t) + 5 * P_fail(C)` with the repaired positive decay
constant `α = (1 - 2p)^2 / (4p + 2)` and `γ = 2 / (1 - exp(-α))`. -/
theorem decG_error_tail_bound {k n : ℕ} {C : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {A : Matrix (Fin k) (Fin n) (ZMod 2)} (hk : 1 ≤ k) (hG : C.IsGeneratorMatrix A)
    (hli : LinearIndependent (ZMod 2) A.row) (decC : (Fin n → ZMod 2) → Fin k → ZMod 2)
    {j t : ℕ} (hj : j < blockLengthN (codeMinDist C) A) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    let D := codeMinDist C
    let α : ℝ := (1 - 2 * p) ^ 2 / (4 * p + 2)
    let γ : ℝ := 2 / (1 - Real.exp (-α))
    (noiseAndCoinsPMF (blockLen n D) hp0.le (by linarith)).toMeasure.real
        {q | t < ((j : ℤ) - (decG D A decC q.2 (encG D A j + q.1) : ℤ)).natAbs} ≤
      γ * Real.exp (-α * (t : ℝ)) + 5 * codeFailProb A decC hp0.le (by linarith) := by
  have hsub :
      {q : (Fin (blockLen n (codeMinDist C)) → ZMod 2) × (Fin 3 → Bool) |
        t < ((j : ℤ) - (decG (codeMinDist C) A decC q.2
          (encG (codeMinDist C) A j + q.1) : ℤ)).natAbs} ⊆
      {q | t ≤ ((j : ℤ) - (decG (codeMinDist C) A decC q.2
        (encG (codeMinDist C) A j + q.1) : ℤ)).natAbs} :=
    fun _ hq ↦ Nat.le_of_lt hq
  exact (MeasureTheory.measureReal_mono hsub).trans
    (decG_error_tail_bound_ge hk hG hli decC hj hp0 hp1)

end Papers.arxiv_2401_15291
