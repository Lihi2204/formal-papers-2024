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

public import Papers.arxiv_2401_15291.Decoder

/-!
# Decoder Correctness Analysis

Formalizes the chunk-correctness and distance analysis of `decG` (`alg:Dec`) and `encG`
(`def:calg`):

- `lem:chunks-show-up` (`L508–L516`): `crossoverLocus`, `encG_eqOn_compl_crossoverLocus`.
- `lem:alg-case12` (`L517–L562`): `decG_case12` and `hammingDist_encG_eq_natAbs_of_mem_block`.
- `claim:ABC` (`L599–L624`) and `lem:alg-case3-dist` (`L563–L637`):
  `decG_case3_wrongGuess_ABC`, `decG_case3_dist`, and `hammingDist_encG_decG_eq_natAbs`.

## Source correspondence

Corresponds to `arxiv_version.tex` (`arXiv:2401.15291v1`,
lines `508–637`).

## Formalization Notes

- In `lem:alg-case12` (`L518`), `j = r_i` has `\bar{j} = 0` so `h_{i, \bar{j}}` is only defined for
  `r_i < j`; `decG_case12` takes `rOffset D A i < j` while `j = rOffset D A i` is covered by
  `decG_case3_dist`.
- In `claim:ABC` (`L604`), `r_i - D(C)` replaces the typo `r - D(C)`, and `r_{i-1} + 2 \Delta(c_i,
  c_{i-1}) + 2 D(C) = r_i - D(C)` holds from `lem:computer` and `eq:diff`; in `L626`, `B` and `C`
  yield `|j - \hat{j}| \le 2 D(C)` (matching `lem:alg-case3-dist`).
-/

public section

namespace Papers.arxiv_2401_15291

/-! ### Crossover Locus and `lem:chunks-show-up` -/

/-- Set `I \subseteq \{0, \dots, d - 1\}` of positions where the crossover point `h_{i, \bar{j}}`
can lie for a given majority-bit pattern `(b_1, b_2, b_3)` (`lem:chunks-show-up`, `L511`). -/
def crossoverLocus {n : ℕ} (D : ℕ) (b1 b2 b3 : ZMod 2) : Set (Fin (blockLen n D)) :=
  if (b1 = 1 ∧ b2 = 1 ∧ b3 = 0) ∨ (b1 = 0 ∧ b2 = 0 ∧ b3 = 1) then
    {p | n + D ≤ p.val}
  else if (b1 = 0 ∧ b2 = 1 ∧ b3 = 1) ∨ (b1 = 1 ∧ b2 = 0 ∧ b3 = 0) then
    {p | p.val < n + 2 * D}
  else if (b1 = 0 ∧ b2 = 0 ∧ b3 = 0) ∨ (b1 = 1 ∧ b2 = 1 ∧ b3 = 1) then
    {p | p.val < D ∨ blockLen n D - D ≤ p.val}
  else Set.univ

lemma crossoverLocus_def {n : ℕ} (D : ℕ) (b1 b2 b3 : ZMod 2) :
    crossoverLocus D b1 b2 b3 =
      if (b1 = 1 ∧ b2 = 1 ∧ b3 = 0) ∨ (b1 = 0 ∧ b2 = 0 ∧ b3 = 1) then
        {p : Fin (blockLen n D) | n + D ≤ p.val}
      else if (b1 = 0 ∧ b2 = 1 ∧ b3 = 1) ∨ (b1 = 1 ∧ b2 = 0 ∧ b3 = 0) then
        {p : Fin (blockLen n D) | p.val < n + 2 * D}
      else if (b1 = 0 ∧ b2 = 0 ∧ b3 = 0) ∨ (b1 = 1 ∧ b2 = 1 ∧ b3 = 1) then
        {p : Fin (blockLen n D) | p.val < D ∨ blockLen n D - D ≤ p.val}
      else Set.univ := (rfl)

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma zmod2_add_eq_self_cancel (a b : ZMod 2) : a + b + b = a := by
  rw [add_assoc, zmod2_add_self, add_zero]

lemma parityBit_succ_eq_add_one (i : ℕ) : parityBit (i + 1) = parityBit i + 1 := by
  rw [parityBit_def, parityBit_def, Nat.add_mod]
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · simp only [h]; decide
  · simp only [h]; decide

lemma parityBit_eq_succ_add_one (i : ℕ) : parityBit i = parityBit (i + 1) + 1 := by
  rw [parityBit_succ_eq_add_one, zmod2_add_eq_self_cancel]

private lemma length_filter_add_length_filter_lt {d : ℕ} (xs : List (Fin d)) (M : ℕ) :
    (xs.filter (fun p ↦ decide (M ≤ p.val))).length +
      (xs.filter (fun p ↦ decide (p.val < M))).length = xs.length := by
  induction xs with
  | nil => simp
  | cons x tl ih =>
    by_cases hx : x.val < M
    · have hnot : ¬ (M ≤ x.val) := by omega
      simp [hx, hnot]; omega
    · have hge : M ≤ x.val := by omega
      simp [hx, hge]; omega

private lemma filter_lt_diffPosList_eq_take {d : ℕ} (u v : Fin d → ZMod 2) (M : ℕ) :
    (diffPosList u v).filter (fun p ↦ decide (p.val < M)) =
      (diffPosList u v).take ((diffPosList u v).filter (fun p ↦ decide (p.val < M))).length := by
  set L := diffPosList u v
  have hpair : L.Pairwise (fun a b : Fin d ↦ a.val < b.val) :=
    (pairwise_lt_diffPosList u v).imp fun hab ↦ Fin.lt_def.mp hab
  suffices h : ∀ (xs : List (Fin d)), xs.Pairwise (fun a b ↦ a.val < b.val) →
      xs.filter (fun p ↦ decide (p.val < M)) =
        xs.take (xs.filter (fun p ↦ decide (p.val < M))).length from h L hpair
  intro xs hxs
  induction xs with
  | nil => simp
  | cons x tl ih =>
    have htl := (List.pairwise_cons.mp hxs).2
    have hx_rel := (List.pairwise_cons.mp hxs).1
    by_cases hx : x.val < M
    · conv_lhs => rw [List.filter_cons_of_pos (by simp [hx])]
      conv_rhs => rw [List.filter_cons_of_pos (by simp [hx]), List.length_cons, List.take_succ_cons]
      congr 1; exact ih htl
    · have hall : ∀ y ∈ tl, ¬ (y.val < M) := fun y hy ↦ by
        have := hx_rel y hy
        omega
      have hfilt : tl.filter (fun p ↦ decide (p.val < M)) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy ↦ by simp [hall y hy]
      rw [List.filter_cons_of_neg (by simp [hx]), hfilt, List.length_nil, List.take_zero]

private lemma card_filter_shift {d off m : ℕ} (hle : off + m ≤ d)
    (P : Fin d → Prop) [DecidablePred P] (Q : Fin m → Prop) [DecidablePred Q]
    (hiff : ∀ q : Fin m, P ⟨off + q.val, by omega⟩ ↔ Q q) :
    (Finset.univ.filter fun p : Fin d ↦ P p ∧ off ≤ p.val ∧ p.val < off + m).card =
      (Finset.univ.filter Q).card := by
  refine Finset.card_bij (fun p hp ↦ ⟨p.val - off, by
    simp only [Finset.mem_filter] at hp; omega⟩) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    have hpeq : (⟨off + (p.val - off), by omega⟩ : Fin d) = p := Fin.ext (by dsimp; omega)
    exact (hiff ⟨p.val - off, by omega⟩).mp (by simpa [hpeq] using hp.1)
  · intro a ha b hb h
    simp only [Finset.mem_filter] at ha hb
    exact Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact ⟨⟨off + q.val, by omega⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hiff q).mpr hq, by dsimp; omega, by dsimp; omega⟩,
      Fin.ext (by dsimp; omega)⟩

lemma length_filter_diffPosList_lt_wWord {k n D i : ℕ} (hi : i + 1 < 2 ^ k)
    (A : Matrix (Fin k) (Fin n) (ZMod 2)) :
    let c1 := grayCodeword A ⟨i, Nat.lt_of_succ_lt hi⟩
    let c2 := grayCodeword A ⟨i + 1, hi⟩
    let L := diffPosList (wWord D A i) (wWord D A (i + 1))
    (L.filter fun p ↦ decide (p.val < D)).length = D ∧
      (L.filter fun p ↦ decide (p.val < D + n)).length = D + hammingDist c1 c2 ∧
      (L.filter fun p ↦ decide (p.val < 2 * D + n)).length = 2 * D + hammingDist c1 c2 ∧
      (L.filter fun p ↦ decide (p.val < 2 * D + 2 * n)).length =
        2 * D + 2 * hammingDist c1 c2 := by
  intro c1 c2 L
  have hbl : blockLen n D = 2 * n + 3 * D := blockLen_def n D
  let P : Fin (blockLen n D) → Prop := fun p ↦ wWord D A i p ≠ wWord D A (i + 1) p
  have hlen : ∀ M : ℕ, (L.filter fun p ↦ decide (p.val < M)).length =
      (Finset.univ.filter fun p ↦ P p ∧ p.val < M).card := fun M ↦ by
    rw [← List.toFinset_card_of_nodup ((nodup_diffPosList _ _).filter _)]
    congr 1; ext p; simp [P, mem_diffPosList_iff]
  have hhd : (Finset.univ.filter fun q : Fin n ↦ c1 q ≠ c2 q).card = hammingDist c1 c2 := by
    rw [TauCeti.hammingDist_eq_ncard_setOf_ne, ← Set.ncard_coe_finset]; congr 1; ext q; simp
  have hsplit : ∀ {a b : ℕ}, a ≤ b →
      (Finset.univ.filter fun p ↦ P p ∧ p.val < b).card =
        (Finset.univ.filter fun p ↦ P p ∧ p.val < a).card +
        (Finset.univ.filter fun p ↦ P p ∧ a ≤ p.val ∧ p.val < b).card := fun {a b} hab ↦ by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      simp only [Finset.mem_filter] at h1 h2; omega)]
    congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hP, hpb⟩
      by_cases hpa : p.val < a
      · exact Or.inl ⟨hP, hpa⟩
      · exact Or.inr ⟨hP, Nat.le_of_not_lt hpa, hpb⟩
    · rintro (⟨hP, hpa⟩ | ⟨hP, _, hpb⟩)
      · exact ⟨hP, lt_of_lt_of_le hpa hab⟩
      · exact ⟨hP, hpb⟩
  have hD0 : (Finset.univ.filter fun p ↦ P p ∧ 0 ≤ p.val ∧ p.val < 0 + D).card = D := by
    rw [card_filter_shift (by omega) P (fun _ : Fin D ↦ True) fun q ↦ by
      have h1 : wWord D A i ⟨q.val, by omega⟩ = chunkS1 (wWord D A i) q := (chunkS1_def _ q).symm
      have h2 : wWord D A (i + 1) ⟨q.val, by omega⟩ = chunkS1 (wWord D A (i + 1)) q :=
        (chunkS1_def _ q).symm
      simp only [P, Nat.zero_add]; rw [h1, h2, chunkS1_wWord _ _ (Nat.lt_of_succ_lt hi),
        chunkS1_wWord _ _ hi]; exact iff_of_true (parityBit_succ_ne i) trivial]; simp
  have hC1 : (Finset.univ.filter fun p ↦ P p ∧ D ≤ p.val ∧ p.val < D + n).card =
      hammingDist c1 c2 := by
    rw [← hhd]; exact card_filter_shift (by omega) P (fun q : Fin n ↦ c1 q ≠ c2 q) fun q ↦ by
      have h1 : wWord D A i ⟨D + q.val, by omega⟩ = chunkC1 (wWord D A i) q :=
        (chunkC1_def _ q).symm
      have h2 : wWord D A (i + 1) ⟨D + q.val, by omega⟩ = chunkC1 (wWord D A (i + 1)) q :=
        (chunkC1_def _ q).symm
      simp only [P]; rw [h1, h2, chunkC1_wWord _ _ (Nat.lt_of_succ_lt hi), chunkC1_wWord _ _ hi]
  have hD2 : (Finset.univ.filter fun p ↦ P p ∧ D + n ≤ p.val ∧ p.val < D + n + D).card = D := by
    rw [card_filter_shift (by omega) P (fun _ : Fin D ↦ True) fun q ↦ by
      have h1 : wWord D A i ⟨D + n + q.val, by omega⟩ = chunkS2 (wWord D A i) q :=
        (chunkS2_def _ q).symm
      have h2 : wWord D A (i + 1) ⟨D + n + q.val, by omega⟩ = chunkS2 (wWord D A (i + 1)) q :=
        (chunkS2_def _ q).symm
      simp only [P]; rw [h1, h2, chunkS2_wWord _ _ (Nat.lt_of_succ_lt hi),
        chunkS2_wWord _ _ hi]; exact iff_of_true (parityBit_succ_ne i) trivial]; simp
  have hC2 : (Finset.univ.filter fun p ↦
      P p ∧ 2 * D + n ≤ p.val ∧ p.val < 2 * D + n + n).card = hammingDist c1 c2 := by
    rw [← hhd]; exact card_filter_shift (by omega) P (fun q : Fin n ↦ c1 q ≠ c2 q) fun q ↦ by
      have h1 : wWord D A i ⟨2 * D + n + q.val, by omega⟩ = chunkC2 (wWord D A i) q :=
        (chunkC2_def _ q).symm
      have h2 : wWord D A (i + 1) ⟨2 * D + n + q.val, by omega⟩ = chunkC2 (wWord D A (i + 1)) q :=
        (chunkC2_def _ q).symm
      simp only [P]; rw [h1, h2, chunkC2_wWord _ _ (Nat.lt_of_succ_lt hi), chunkC2_wWord _ _ hi]
  have h1 := hlen D; have h2 := hlen (D + n)
  have h3 := hlen (2 * D + n); have h4 := hlen (2 * D + 2 * n)
  have hs12 := hsplit (by omega : D ≤ D + n)
  have hs23 := hsplit (by omega : D + n ≤ 2 * D + n)
  have hs34 := hsplit (by omega : 2 * D + n ≤ 2 * D + 2 * n)
  have hD0' : (Finset.univ.filter fun p ↦ P p ∧ p.val < D).card = D := by
    simpa [Nat.zero_le, Nat.zero_add] using hD0
  have hD2' : (Finset.univ.filter fun p ↦ P p ∧ D + n ≤ p.val ∧ p.val < 2 * D + n).card = D := by
    simpa [show D + n + D = 2 * D + n by omega] using hD2
  have hC2' : (Finset.univ.filter fun p ↦ P p ∧ 2 * D + n ≤ p.val ∧ p.val < 2 * D + 2 * n).card =
      hammingDist c1 c2 := by simpa [show 2 * D + n + n = 2 * D + 2 * n by omega] using hC2
  omega

lemma interpWord_wWord_eq_succ_of_le_t {k n D i t : ℕ}
    (A : Matrix (Fin k) (Fin n) (ZMod 2)) (M : ℕ)
    (hcnt : ((diffPosList (wWord D A i) (wWord D A (i + 1))).filter
      (fun p ↦ decide (p.val < M))).length ≤ t)
    (ht_le : t ≤ hammingDist (wWord D A i) (wWord D A (i + 1)))
    {p : Fin (blockLen n D)} (hp : p.val < M) :
    interpWord (wWord D A i) (wWord D A (i + 1)) t p = wWord D A (i + 1) p := by
  set L := diffPosList (wWord D A i) (wWord D A (i + 1))
  by_cases hdiff : wWord D A i p = wWord D A (i + 1) p
  · rw [interpWord_def]; split_ifs <;> simp [hdiff]
  · have hmem_filt : p ∈ L.filter (fun q ↦ decide (q.val < M)) :=
      List.mem_filter.mpr ⟨mem_diffPosList_iff.mpr hdiff, by simp [hp]⟩
    rw [filter_lt_diffPosList_eq_take] at hmem_filt
    have hmem_take : p ∈ L.take t := by
      rw [List.mem_iff_getElem] at hmem_filt ⊢
      rcases hmem_filt with ⟨m, hm, hget⟩
      have hlen_L : L.length = hammingDist (wWord D A i) (wWord D A (i + 1)) :=
        length_diffPosList _ _
      rw [List.length_take] at hm
      refine ⟨m, by rw [List.length_take]; dsimp only [L] at *; omega, ?_⟩
      rw [List.getElem_take] at hget ⊢; exact hget
    rw [interpWord_def, ite_eq_left hmem_take]

lemma interpWord_wWord_eq_self_of_t_le {k n D i t : ℕ}
    (A : Matrix (Fin k) (Fin n) (ZMod 2)) (M : ℕ)
    (hcnt : t ≤ ((diffPosList (wWord D A i) (wWord D A (i + 1))).filter
      (fun p ↦ decide (p.val < M))).length)
    {p : Fin (blockLen n D)} (hp : M ≤ p.val) :
    interpWord (wWord D A i) (wWord D A (i + 1)) t p = wWord D A i p := by
  set L := diffPosList (wWord D A i) (wWord D A (i + 1))
  by_cases hnot : p ∈ L.take t
  · have hmem_filt : p ∈ L.filter (fun q ↦ decide (q.val < M)) := by
      rw [filter_lt_diffPosList_eq_take]
      rw [List.mem_iff_getElem] at hnot ⊢
      rcases hnot with ⟨m, hm, hget⟩
      rw [List.length_take] at hm
      refine ⟨m, by rw [List.length_take]; dsimp only [L] at *; omega, ?_⟩
      rw [List.getElem_take] at hget ⊢; exact hget
    have hp_lt := (List.mem_filter.mp hmem_filt).2
    simp only [decide_eq_true_eq] at hp_lt; omega
  · rw [interpWord_def, ite_eq_right hnot]

lemma hVec_filter_lt_eq {k n D i : ℕ} (hD : 0 < D) (hi : i + 1 < 2 ^ k)
    (A : Matrix (Fin k) (Fin n) (ZMod 2)) {M : ℕ} (hM : M ≤ blockLen n D - 1) :
    (hVec D A i).filter (fun p ↦ decide (p.val < M)) =
      (diffPosList (wWord D A i) (wWord D A (i + 1))).filter
        (fun p ↦ decide (p.val < M)) := by
  set L := diffPosList (wWord D A i) (wWord D A (i + 1))
  have hΔ : 0 < L.length := by
    dsimp only [L]; rw [length_diffPosList, hammingDist_wWord_succ D A hi]; omega
  have hne : L ≠ [] := by intro he; rw [he, List.length_nil] at hΔ; omega
  have hlast_eq : L[L.length - 1]'(by omega) = ⟨blockLen n D - 1, by rw [blockLen_def]; omega⟩ := by
    simpa [L, length_diffPosList] using diffPosList_last_eq hD hi A
  have hdrop : L = hVec D A i ++ [L[L.length - 1]'(by omega)] := by
    have h := (List.dropLast_concat_getLast hne).symm
    rw [List.getLast_eq_getElem] at h
    simpa [hVec_def] using h
  have hnot_lt : ¬ ((L[L.length - 1]'(by omega)).val < M) := by rw [hlast_eq]; dsimp; omega
  conv_rhs => rw [hdrop, List.filter_append]
  simp [hnot_lt]

lemma length_hVecCase1 {k n D i : ℕ} (hD : 0 < D) (hi : i + 1 < 2 ^ k)
    (A : Matrix (Fin k) (Fin n) (ZMod 2)) :
    let c1 := grayCodeword A ⟨i, Nat.lt_of_succ_lt hi⟩
    let c2 := grayCodeword A ⟨i + 1, hi⟩
    (hVecCase1 D A i).length + (D + hammingDist c1 c2) =
      hammingDist (wWord D A i) (wWord D A (i + 1)) - 1 := by
  have hM : n + D ≤ blockLen n D - 1 := by rw [blockLen_def]; omega
  have h := length_filter_add_length_filter_lt (hVec D A i) (n + D)
  rw [hVec_filter_lt_eq hD hi A hM, ← hVecCase1_def, length_hVec,
    show n + D = D + n by omega, (length_filter_diffPosList_lt_wWord (D := D) hi A).2.1] at h
  exact h

lemma length_hVecCase2 {k n D i : ℕ} (hD : 0 < D) (hi : i + 1 < 2 ^ k)
    (A : Matrix (Fin k) (Fin n) (ZMod 2)) :
    let c1 := grayCodeword A ⟨i, Nat.lt_of_succ_lt hi⟩
    let c2 := grayCodeword A ⟨i + 1, hi⟩
    (hVecCase2 D A i).length = 2 * D + hammingDist c1 c2 := by
  have hM : n + 2 * D ≤ blockLen n D - 1 := by
    rw [blockLen_def]
    by_contra hlt
    have hn0 : n = 0 := by omega
    have hD1 : D = 1 := by omega
    subst hn0 hD1; omega
  rw [hVecCase2_def, hVec_filter_lt_eq hD hi A hM, show n + 2 * D = 2 * D + n by omega]
  exact (length_filter_diffPosList_lt_wWord (D := D) hi A).2.2.1

private lemma brcEquiv_symm_eq_of_encC_eq {k n : ℕ}
    {A : Matrix (Fin k) (Fin n) (ZMod 2)} (hli : LinearIndependent (ZMod 2) A.row)
    {v : Fin k → ZMod 2} {i : ℕ} (hi : i < 2 ^ k)
    (h : encC A v = grayCodeword A ⟨i, hi⟩) :
    (brcEquiv k).symm v = ⟨i, hi⟩ := by
  rw [← encC_brc] at h
  have hv := encC_injective hli h
  subst hv
  exact brcEquiv_symm_brc k ⟨i, hi⟩

lemma not_case1_of_case2 {b1 b2 b3 : ZMod 2}
    (h : (b1 = 0 ∧ b2 = 1 ∧ b3 = 1) ∨ (b1 = 1 ∧ b2 = 0 ∧ b3 = 0)) :
    ¬ ((b1 = 1 ∧ b2 = 1 ∧ b3 = 0) ∨ (b1 = 0 ∧ b2 = 0 ∧ b3 = 1)) := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide

lemma not_case12_of_case3 {b1 b2 b3 : ZMod 2}
    (h : (b1 = 0 ∧ b2 = 0 ∧ b3 = 0) ∨ (b1 = 1 ∧ b2 = 1 ∧ b3 = 1)) :
    ¬ ((b1 = 1 ∧ b2 = 1 ∧ b3 = 0) ∨ (b1 = 0 ∧ b2 = 0 ∧ b3 = 1)) ∧
      ¬ ((b1 = 0 ∧ b2 = 1 ∧ b3 = 1) ∨ (b1 = 1 ∧ b2 = 0 ∧ b3 = 0)) := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide

lemma decG_case1_mem_block {k n : ℕ} {C : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {A : Matrix (Fin k) (Fin n) (ZMod 2)} (hk : 1 ≤ k) (hG : C.IsGeneratorMatrix A)
    (hli : LinearIndependent (ZMod 2) A.row) (decC : (Fin n → ZMod 2) → Fin k → ZMod 2)
    (coins : Fin 3 → Bool) {j : ℕ} (hj : j < blockLengthN (codeMinDist C) A)
    {x : Fin (blockLen n (codeMinDist C)) → ZMod 2}
    (hfull : FullChunksCorrect (codeMinDist C) A decC coins j x)
    (hcase : let b1 := majBit (coins 0) (chunkS1 x)
      let b2 := majBit (coins 1) (chunkS2 x)
      let b3 := majBit (coins 2) (chunkS3 x)
      (b1 = 1 ∧ b2 = 1 ∧ b3 = 0) ∨ (b1 = 0 ∧ b2 = 0 ∧ b3 = 1)) :
    let D := codeMinDist C
    let i := locateBlock D A j
    let jhat := decG D A decC coins x
    let c1 := grayCodeword A ⟨i, Nat.lt_of_succ_lt (locateBlock_spec hk hj).1⟩
    let c2 := grayCodeword A ⟨i + 1, (locateBlock_spec hk hj).1⟩
    rOffset D A i + D + hammingDist c1 c2 ≤ jhat ∧ jhat < rOffset D A (i + 1) ∧
      jhat = unaryDec (hVecCase1 D A i).length
        (restrictList (x + wWord D A i) (hVecCase1 D A i)) +
        D + hammingDist c1 c2 + rOffset D A i := by
  intro D i jhat c1 c2
  have hD : 0 < D := codeMinDist_pos_of_isGeneratorMatrix hk hG hli
  have hi : i + 1 < 2 ^ k := (locateBlock_spec hk hj).1
  obtain ⟨_, hc1, _, _⟩ := decoder_cases_of_fullChunksCorrect hk hG hli decC coins hj hfull
  obtain ⟨hlt, hfn⟩ := hc1 hcase
  have ⟨hv1, _⟩ := hfn hlt
  have hihat_val : ((brcEquiv k).symm (decC (chunkC1 x))).val = i + 1 :=
    congrArg Fin.val (brcEquiv_symm_eq_of_encC_eq hli hi hv1)
  have hc_len := length_hVecCase1 hD hi A; dsimp only at hc_len
  set u := unaryDec (hVecCase1 D A i).length
    (restrictList (x + wWord D A i) (hVecCase1 D A i))
  have hu_le : u ≤ (hVecCase1 D A i).length := unaryDec_le _ _
  have hcomp : computeR D A i = rOffset D A i := computeR_eq_rOffset D A (Nat.lt_of_succ_lt hi)
  have hraw_eq : jhat = u + D + hammingDist c1 c2 + rOffset D A i := by
    dsimp only [jhat]; rw [decG_def]; dsimp only; rw [ite_eq_left hcase]
    have hi_sub : ((brcEquiv k).symm (decC (chunkC1 x))).val - 1 = i := by omega
    have hterm : ∀ m (hm_lt : m < 2 ^ k), m = i →
        unaryDec (hVecCase1 D A m).length
            (restrictList (x + encW n D (parityBit m) (encC A (brc k ⟨m, hm_lt⟩)))
              (hVecCase1 D A m)) +
          D + hammingDist (encC A (brc k ⟨m, hm_lt⟩)) (encC A (decC (chunkC1 x))) +
          computeR D A m = u + D + hammingDist c1 c2 + rOffset D A i := by
      rintro _ hm_lt rfl; rw [encC_brc, ← wWord_def D A hm_lt, hv1, hcomp]
    have heq_sub := hterm (((brcEquiv k).symm (decC (chunkC1 x))).val - 1)
      (by have := ((brcEquiv k).symm (decC (chunkC1 x))).isLt; omega) hi_sub
    have hraw_lt : u + D + hammingDist c1 c2 + rOffset D A i < blockLengthN D A := by
      have hr_le : rOffset D A (i + 1) ≤ blockLengthN D A := by
        rw [blockLengthN_def]; exact rOffset_mono D A (by omega)
      rw [rOffset_succ] at hr_le; dsimp only [c1, c2] at *; omega
    change (if _ < blockLengthN D A then _ else 0) = _; rw [heq_sub, ite_eq_left hraw_lt]
  refine ⟨by omega, ?_, hraw_eq⟩
  rw [hraw_eq, rOffset_succ]; dsimp only [c1, c2] at *; omega

lemma decG_case2_mem_block {k n : ℕ} {C : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {A : Matrix (Fin k) (Fin n) (ZMod 2)} (hk : 1 ≤ k) (hG : C.IsGeneratorMatrix A)
    (hli : LinearIndependent (ZMod 2) A.row) (decC : (Fin n → ZMod 2) → Fin k → ZMod 2)
    (coins : Fin 3 → Bool) {j : ℕ} (hj : j < blockLengthN (codeMinDist C) A)
    {x : Fin (blockLen n (codeMinDist C)) → ZMod 2}
    (hfull : FullChunksCorrect (codeMinDist C) A decC coins j x)
    (hcase : let b1 := majBit (coins 0) (chunkS1 x)
      let b2 := majBit (coins 1) (chunkS2 x)
      let b3 := majBit (coins 2) (chunkS3 x)
      (b1 = 0 ∧ b2 = 1 ∧ b3 = 1) ∨ (b1 = 1 ∧ b2 = 0 ∧ b3 = 0)) :
    let D := codeMinDist C
    let i := locateBlock D A j
    let jhat := decG D A decC coins x
    rOffset D A i ≤ jhat ∧
      jhat ≤ rOffset D A i + 2 * D +
        hammingDist (grayCodeword A ⟨i, Nat.lt_of_succ_lt (locateBlock_spec hk hj).1⟩)
          (grayCodeword A ⟨i + 1, (locateBlock_spec hk hj).1⟩) ∧
      jhat < rOffset D A (i + 1) ∧
      jhat = unaryDec (hVecCase2 D A i).length
        (restrictList (x + wWord D A i) (hVecCase2 D A i)) + rOffset D A i := by
  intro D i jhat
  have hD : 0 < D := codeMinDist_pos_of_isGeneratorMatrix hk hG hli
  have hi : i + 1 < 2 ^ k := (locateBlock_spec hk hj).1
  obtain ⟨_, _, hc2, _⟩ := decoder_cases_of_fullChunksCorrect hk hG hli decC coins hj hfull
  obtain ⟨hlt, hfn⟩ := hc2 hcase
  have ⟨hv2, _⟩ := hfn hlt
  have hihat_val : ((brcEquiv k).symm (decC (chunkC2 x))).val = i :=
    congrArg Fin.val (brcEquiv_symm_eq_of_encC_eq hli (Nat.lt_of_succ_lt hi) hv2)
  have hc_len := length_hVecCase2 hD hi A
  set c1 := grayCodeword A ⟨i, Nat.lt_of_succ_lt hi⟩
  set c2 := grayCodeword A ⟨i + 1, hi⟩
  set u := unaryDec (hVecCase2 D A i).length (restrictList (x + wWord D A i) (hVecCase2 D A i))
  have hu_le : u ≤ (hVecCase2 D A i).length := unaryDec_le _ _
  have hcomp : computeR D A i = rOffset D A i := computeR_eq_rOffset D A (Nat.lt_of_succ_lt hi)
  have hd_eq : hammingDist (wWord D A i) (wWord D A (i + 1)) = 2 * hammingDist c1 c2 + 3 * D := by
    dsimp only [c1, c2]
    rw [hammingDist_wWord_succ D A hi, grayCodeword_succ A hi,
      TauCeti.hammingDist_eq_hammingNorm_sub', add_sub_cancel_left]
  have hraw_eq : jhat = u + rOffset D A i := by
    dsimp only [jhat]; rw [decG_def]; dsimp only
    rw [ite_eq_right (not_case1_of_case2 hcase), ite_eq_left hcase]
    have hterm : ∀ m, m = i →
        unaryDec (hVecCase2 D A m).length
            (restrictList (x + encW n D (parityBit m) (encC A (decC (chunkC2 x))))
              (hVecCase2 D A m)) +
          computeR D A m = u + rOffset D A i := by
      rintro _ rfl; rw [hv2, ← wWord_def D A (Nat.lt_of_succ_lt hi), hcomp]
    have heq_sub := hterm ((brcEquiv k).symm (decC (chunkC2 x))).val hihat_val
    have hraw_lt : u + rOffset D A i < blockLengthN D A := by
      have hr_le : rOffset D A (i + 1) ≤ blockLengthN D A := by
        rw [blockLengthN_def]; exact rOffset_mono D A (by omega)
      rw [rOffset_succ, hd_eq] at hr_le; omega
    change (if _ < blockLengthN D A then _ else 0) = _; rw [heq_sub, ite_eq_left hraw_lt]
  refine ⟨by omega, by rw [hraw_eq]; omega, ?_, hraw_eq⟩
  rw [hraw_eq, rOffset_succ, hd_eq]; omega

lemma decG_case3_bounds {k n : ℕ} {C : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {A : Matrix (Fin k) (Fin n) (ZMod 2)} (hk : 1 ≤ k) (hG : C.IsGeneratorMatrix A)
    (hli : LinearIndependent (ZMod 2) A.row) (decC : (Fin n → ZMod 2) → Fin k → ZMod 2)
    (coins : Fin 3 → Bool) {j : ℕ} (hj : j < blockLengthN (codeMinDist C) A)
    {x : Fin (blockLen n (codeMinDist C)) → ZMod 2}
    (hfull : FullChunksCorrect (codeMinDist C) A decC coins j x)
    (hcase : let b1 := majBit (coins 0) (chunkS1 x)
      let b2 := majBit (coins 1) (chunkS2 x)
      let b3 := majBit (coins 2) (chunkS3 x)
      (b1 = 0 ∧ b2 = 0 ∧ b3 = 0) ∨ (b1 = 1 ∧ b2 = 1 ∧ b3 = 1)) :
    let D := codeMinDist C
    let b1 := majBit (coins 0) (chunkS1 x)
    let vhat1 := decC (chunkC1 x)
    let ihat := ((brcEquiv k).symm vhat1).val
    let u1 := unaryDec D (chunkS1 x + Function.const (Fin D) b1)
    let u2 := unaryDec (D - 1) (chunkS3Init x + Function.const (Fin (D - 1)) (b1 + 1))
    let jhat1 := u1 + computeR D A ihat
    let jhat2 :=
      if h0 : ihat = 0 then 0
      else
        let vhat := brc k ⟨ihat - 1, by have := ((brcEquiv k).symm vhat1).isLt; omega⟩
        u2 + 2 * D + 2 * hammingDist (encC A vhat) (encC A vhat1) + computeR D A (ihat - 1)
    u1 < D ∧
    u2 ≤ D - 1 ∧
    (ihat + 1 < 2 ^ k → rOffset D A ihat ≤ jhat1 ∧ jhat1 < rOffset D A ihat + D ∧
      jhat1 < rOffset D A (ihat + 1) ∧ jhat1 < blockLengthN D A ∧
      jhat1 = u1 + rOffset D A ihat) ∧
    (1 ≤ ihat → ihat < 2 ^ k → rOffset D A (ihat - 1) ≤ jhat2 ∧
      rOffset D A ihat - D ≤ jhat2 ∧ jhat2 < rOffset D A ihat ∧ jhat2 < blockLengthN D A ∧
      rOffset D A (ihat - 1) + 2 * hammingDist (grayCodeword A ⟨ihat - 1, by omega⟩)
        (grayCodeword A ⟨ihat, by omega⟩) + 2 * D = rOffset D A ihat - D ∧
      jhat2 = u2 + (rOffset D A ihat - D)) ∧
    decG D A decC coins x =
      if ihat = 0 then jhat1
      else if ihat = 2 ^ k - 1 then jhat2
      else if hammingDist x (encG D A jhat1) ≤ hammingDist x (encG D A jhat2) then jhat1
      else jhat2 := by
  intro D b1 vhat1 ihat u1 u2 jhat1 jhat2
  have hD : 0 < D := codeMinDist_pos_of_isGeneratorMatrix hk hG hli
  have hu1 : u1 < D := unaryDec_add_majBit_lt hD (coins 0) (chunkS1 x)
  have hu2 : u2 ≤ D - 1 := unaryDec_le _ _
  obtain ⟨_, _, _, hc3⟩ := decoder_cases_of_fullChunksCorrect hk hG hli decC coins hj hfull
  obtain ⟨_, hv1_cases, _, _⟩ := hc3 hcase
  have hi := (locateBlock_spec hk hj).1
  have hihat_lt : ihat < 2 ^ k := by
    rcases hv1_cases with h0 | h1
    · have := congrArg Fin.val (brcEquiv_symm_eq_of_encC_eq hli (Nat.lt_of_succ_lt hi) h0); omega
    · have := congrArg Fin.val (brcEquiv_symm_eq_of_encC_eq hli hi h1); omega
  have hj1_prop : ihat + 1 < 2 ^ k → rOffset D A ihat ≤ jhat1 ∧ jhat1 < rOffset D A ihat + D ∧
      jhat1 < rOffset D A (ihat + 1) ∧ jhat1 < blockLengthN D A ∧
      jhat1 = u1 + rOffset D A ihat := by
    intro hi1
    have hcomp := computeR_eq_rOffset D A hihat_lt
    have hd : 5 * D ≤ hammingDist (wWord D A ihat) (wWord D A (ihat + 1)) :=
      (hammingDist_wWord_succ_bounds hG hli hi1).1
    have hr_le : rOffset D A (ihat + 1) ≤ blockLengthN D A := by
      rw [blockLengthN_def]; exact rOffset_mono D A (by omega)
    rw [rOffset_succ] at hr_le
    dsimp only [jhat1]; rw [hcomp]
    refine ⟨by omega, by omega, ?_, by omega, rfl⟩
    rw [rOffset_succ]; omega
  have hj2_prop : 1 ≤ ihat → ihat < 2 ^ k → rOffset D A (ihat - 1) ≤ jhat2 ∧
      rOffset D A ihat - D ≤ jhat2 ∧ jhat2 < rOffset D A ihat ∧ jhat2 < blockLengthN D A ∧
      rOffset D A (ihat - 1) + 2 * hammingDist (grayCodeword A ⟨ihat - 1, by omega⟩)
        (grayCodeword A ⟨ihat, by omega⟩) + 2 * D = rOffset D A ihat - D ∧
      jhat2 = u2 + (rOffset D A ihat - D) := by
    intro hi1 hi_lt
    have h0 : ihat ≠ 0 := by omega
    have hi_sub : (ihat - 1) + 1 = ihat := by omega
    have hcomp := computeR_eq_rOffset D A (by omega : ihat - 1 < 2 ^ k)
    have hri : rOffset D A ihat = rOffset D A (ihat - 1) +
        hammingDist (wWord D A (ihat - 1)) (wWord D A ihat) := by
      conv_lhs => rw [← hi_sub, rOffset_succ]
      rw [hi_sub]
    have hw_dist : hammingDist (wWord D A (ihat - 1)) (wWord D A ihat) =
        2 * hammingDist (grayCodeword A ⟨ihat - 1, by omega⟩) (grayCodeword A ⟨ihat, hi_lt⟩) +
          3 * D := by
      have hne_p : parityBit (ihat - 1) ≠ parityBit ihat := by
        have := parityBit_succ_ne (ihat - 1); rwa [hi_sub] at this
      rw [wWord_def D A (by omega : ihat - 1 < 2 ^ k), wWord_def D A hi_lt]
      exact hammingDist_encW_of_ne hne_p _ _
    have hvhat1_eq : encC A vhat1 = grayCodeword A ⟨ihat, hi_lt⟩ := by
      have hfin : (brcEquiv k).symm vhat1 = ⟨ihat, hi_lt⟩ := Fin.ext rfl
      rw [← brc_brcEquiv_symm k vhat1, hfin, encC_brc]
    have hvhat_eq : encC A (brc k ⟨ihat - 1, by have := ((brcEquiv k).symm vhat1).isLt; omega⟩) =
        grayCodeword A ⟨ihat - 1, by omega⟩ := encC_brc A _
    have hdiff_eq : rOffset D A (ihat - 1) + 2 * hammingDist (grayCodeword A ⟨ihat - 1, by omega⟩)
        (grayCodeword A ⟨ihat, hi_lt⟩) + 2 * D = rOffset D A ihat - D := by
      rw [hri, hw_dist]; omega
    have hr_le : rOffset D A ihat ≤ blockLengthN D A := by
      rw [blockLengthN_def]; exact rOffset_mono D A (by omega)
    have hj2_val' : jhat2 = u2 + (rOffset D A ihat - D) := by
      dsimp only [jhat2]; rw [dite_eq_right h0, hcomp, hvhat1_eq, hvhat_eq, ← hdiff_eq]; omega
    have hD_le_ri : D ≤ rOffset D A ihat := by rw [hri, hw_dist]; omega
    have hri1_le : rOffset D A (ihat - 1) ≤ rOffset D A ihat - D := by rw [← hdiff_eq]; omega
    exact ⟨by omega, by omega, by omega, by omega, hdiff_eq, hj2_val'⟩
  have hraw_lt : (if ihat = 0 then jhat1
      else if ihat = 2 ^ k - 1 then jhat2
      else if hammingDist x (encG D A jhat1) ≤ hammingDist x (encG D A jhat2) then jhat1
      else jhat2) < blockLengthN D A := by
    have h2k : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk
    split_ifs with h0 htop _
    · exact (hj1_prop (by omega)).2.2.2.1
    · exact (hj2_prop (by omega) hihat_lt).2.2.2.1
    · exact (hj1_prop (by omega)).2.2.2.1
    · exact (hj2_prop (by omega) hihat_lt).2.2.2.1
  refine ⟨hu1, hu2, hj1_prop, hj2_prop, ?_⟩
  obtain ⟨hnot1, hnot2⟩ := not_case12_of_case3 hcase
  rw [decG_def]; dsimp only; rw [ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_left hcase]
  change (if (if ihat = 0 then jhat1 else if ihat = 2 ^ k - 1 then jhat2
      else if hammingDist x (encG D A jhat1) ≤ hammingDist x (encG D A jhat2) then jhat1
      else jhat2) < blockLengthN D A then _ else 0) = _
  rw [ite_eq_left hraw_lt]

lemma diffPosList_getElem_lt_iff {d : ℕ} (u v : Fin d → ZMod 2) (M : ℕ) {m : ℕ}
    (hm : m < (diffPosList u v).length) :
    ((diffPosList u v)[m]'hm).val < M ↔
      m < ((diffPosList u v).filter (fun p ↦ decide (p.val < M))).length := by
  set L := diffPosList u v
  set K := (L.filter (fun p ↦ decide (p.val < M))).length
  have htake := filter_lt_diffPosList_eq_take u v M
  constructor
  · intro hlt
    have hmem : L[m]'hm ∈ L.take K := by
      rw [← htake, List.mem_filter]
      exact ⟨List.getElem_mem hm, decide_eq_true hlt⟩
    rcases List.mem_iff_getElem.mp hmem with ⟨q, hq, hget⟩
    rw [List.getElem_take] at hget
    have hq_lt : q < K := by rw [List.length_take] at hq; omega
    have hq_len : q < L.length := by rw [List.length_take] at hq; omega
    have hinj := (nodup_diffPosList u v).getElem_inj_iff.mp hget
    omega
  · intro hm_lt
    have hmem : L[m]'hm ∈ L.filter (fun p ↦ decide (p.val < M)) := by
      rw [htake, List.mem_iff_getElem]
      refine ⟨m, ?_, by rw [List.getElem_take]⟩
      rw [List.length_take]; dsimp only [K, L] at *; omega
    simpa only [decide_eq_true_eq] using (List.mem_filter.mp hmem).2

private lemma grayCodeword_succ_ne {k n i : ℕ} {A : Matrix (Fin k) (Fin n) (ZMod 2)}
    (hli : LinearIndependent (ZMod 2) A.row) (hi : i + 1 < 2 ^ k) :
    grayCodeword A ⟨i, Nat.lt_of_succ_lt hi⟩ ≠ grayCodeword A ⟨i + 1, hi⟩ := by
  intro heq; rw [← encC_brc, ← encC_brc] at heq
  have hbrc := congrArg Fin.val (brc_injective k (encC_injective hli heq)); dsimp at hbrc; omega

private lemma chunkS1_encG_add_minDist {k n : ℕ} {C : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {A : Matrix (Fin k) (Fin n) (ZMod 2)} (hk : 1 ≤ k) (hG : C.IsGeneratorMatrix A)
    (hli : LinearIndependent (ZMod 2) A.row) {i : ℕ} (hi : i + 1 < 2 ^ k) :
    let D := codeMinDist C
    chunkS1 (encG D A (rOffset D A i + D)) = chunkS1 (wWord D A (i + 1)) := by
  intro D
  have hD : 0 < D := codeMinDist_pos_of_isGeneratorMatrix hk hG hli
  have h5D : 5 * D ≤ hammingDist (wWord D A i) (wWord D A (i + 1)) :=
    (hammingDist_wWord_succ_bounds hG hli hi).1
  have hlow : rOffset D A i < rOffset D A i + D := by omega
  have hhigh : rOffset D A i + D < rOffset D A (i + 1) := by rw [rOffset_succ]; omega
  have hpref := encG_eq_pref_suff D A hi hlow hhigh
  have hidx : rOffset D A i + D - rOffset D A i - 1 = D - 1 := by omega
  have hh_eq := chunkS1_diff_prefix hD hi A (D - 1) (by omega)
  ext q
  have hp := hpref ⟨q.val, by rw [blockLen_def]; omega⟩
  have hle : q.val ≤ ((diffPosList (wWord D A i) (wWord D A (i + 1)))[
      rOffset D A i + D - rOffset D A i - 1]'(by
        rw [length_diffPosList]; rw [rOffset_succ] at hhigh; omega)).val := by
    have : (diffPosList (wWord D A i) (wWord D A (i + 1)))[
        rOffset D A i + D - rOffset D A i - 1]'(by
          rw [length_diffPosList]; rw [rOffset_succ] at hhigh; omega) =
        ⟨D - 1, by rw [blockLen_def]; omega⟩ := by simpa [hidx] using hh_eq
    rw [this]; dsimp; omega
  rw [chunkS1_def, hp, ite_eq_left hle]; exact (chunkS1_def (wWord D A (i + 1)) q).symm

lemma case3_subcases {k n : ℕ} {C : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {A : Matrix (Fin k) (Fin n) (ZMod 2)} (hk : 1 ≤ k) (hG : C.IsGeneratorMatrix A)
    (hli : LinearIndependent (ZMod 2) A.row) (decC : (Fin n → ZMod 2) → Fin k → ZMod 2)
    (coins : Fin 3 → Bool) {j : ℕ} (hj : j < blockLengthN (codeMinDist C) A)
    {x : Fin (blockLen n (codeMinDist C)) → ZMod 2}
    (hfull : FullChunksCorrect (codeMinDist C) A decC coins j x)
    (hcase : let b1 := majBit (coins 0) (chunkS1 x)
      let b2 := majBit (coins 1) (chunkS2 x)
      let b3 := majBit (coins 2) (chunkS3 x)
      (b1 = 0 ∧ b2 = 0 ∧ b3 = 0) ∨ (b1 = 1 ∧ b2 = 1 ∧ b3 = 1)) :
    let D := codeMinDist C
    let i := locateBlock D A j
    let b1 := majBit (coins 0) (chunkS1 x)
    let vhat1 := decC (chunkC1 x)
    let ihat := ((brcEquiv k).symm vhat1).val
    have hi : i + 1 < 2 ^ k := (locateBlock_spec hk hj).1
    have hhigh : j < rOffset D A (i + 1) := (locateBlock_spec hk hj).2.2
    (ihat = i ∧ encC A vhat1 = grayCodeword A ⟨i, Nat.lt_of_succ_lt hi⟩ ∧
      j < rOffset D A i + D ∧ b1 = parityBit i) ∨
    (ihat = i + 1 ∧ encC A vhat1 = grayCodeword A ⟨i + 1, hi⟩ ∧
      rOffset D A i < j ∧ rOffset D A (i + 1) - D < j ∧ 2 ≤ D ∧ b1 = parityBit (i + 1) ∧
      ∀ hlt : rOffset D A i < j, 2 * D + 2 * n ≤
        ((diffPosList (wWord D A i) (wWord D A (i + 1)))[j - rOffset D A i - 1]'(by
          rw [length_diffPosList]; rw [rOffset_succ] at hhigh; exact by omega)).val) := by
  intro D i b1 vhat1 ihat hi hhigh
  have hD : 0 < D := codeMinDist_pos_of_isGeneratorMatrix hk hG hli
  have hlow : rOffset D A i ≤ j := (locateBlock_spec hk hj).2.1
  have hstep : 0 < hammingDist (wWord D A i) (wWord D A (i + 1)) := by
    rw [hammingDist_wWord_succ D A hi]; omega
  obtain ⟨_, hv1_cases, hj_eq, hj_gt⟩ :=
    (decoder_cases_of_fullChunksCorrect hk hG hli decC coins hj hfull).2.2.2 hcase
  rcases hv1_cases with hv_i | hv_i1
  · have hihat_eq : ihat = i :=
      congrArg Fin.val (brcEquiv_symm_eq_of_encC_eq hli (Nat.lt_of_succ_lt hi) hv_i)
    refine Or.inl ⟨hihat_eq, hv_i, ?_⟩
    rcases hlow.eq_or_lt with heq | hlt
    · have hg : encG D A j = wWord D A i := by rw [← heq]; exact encG_rOffset D A hi hstep
      have hs1 := congrFun (hfull.s1 (Or.inl (by rw [hg]))) ⟨0, hD⟩
      rw [hg, chunkS1_wWord D A (Nat.lt_of_succ_lt hi)] at hs1
      exact ⟨by omega, hs1⟩
    · have hgt := hj_gt hlt
      rcases hgt.1 with hltD | hgeD
      · have hb1 := (hgt.2.1 hltD).2.2
        have hlen_idx : j - rOffset D A i - 1 <
            (diffPosList (wWord D A i) (wWord D A (i + 1))).length := by
          rw [length_diffPosList]; rw [rOffset_succ] at hhigh; omega
        have hlt_D : ((diffPosList (wWord D A i) (wWord D A (i + 1)))[
            j - rOffset D A i - 1]'hlen_idx).val < D := hltD
        rw [diffPosList_getElem_lt_iff _ _ D hlen_idx,
          (length_filter_diffPosList_lt_wWord (D := D) hi A).1] at hlt_D
        have hle_D : j ≤ rOffset D A i + D := by omega
        rcases hle_D.eq_or_lt with heqD | hltD'
        · exfalso
          have hs1 : chunkS1 (encG D A j) = chunkS1 (wWord D A (i + 1)) := by
            rw [heqD]; exact chunkS1_encG_add_minDist hk hG hli hi
          have hs1_b := congrFun (hfull.s1 (Or.inr hs1)) ⟨0, hD⟩
          rw [hs1, chunkS1_wWord D A hi] at hs1_b
          exact parityBit_succ_ne i (hb1.symm.trans hs1_b)
        · exact ⟨hltD', hb1⟩
      · exfalso
        have hc1_eq := (hgt.2.2 hgeD).1
        have hv1 := hfull.c1 (Or.inr (by rw [hc1_eq, chunkC1_wWord]))
        rw [hc1_eq] at hv1
        exact grayCodeword_succ_ne hli hi (hv_i.symm.trans hv1)
  · have hihat_eq : ihat = i + 1 := congrArg Fin.val (brcEquiv_symm_eq_of_encC_eq hli hi hv_i1)
    have hlt : rOffset D A i < j := by
      rcases hlow.eq_or_lt with heq | hlt
      · exfalso
        have hc1_eq := (hj_eq heq.symm).1
        have hv1 := hfull.c1 (Or.inl (by rw [hc1_eq, chunkC1_wWord]))
        rw [hc1_eq] at hv1
        exact grayCodeword_succ_ne hli hi (hv1.symm.trans hv_i1)
      · exact hlt
    have hgt := hj_gt hlt
    have hgeD : blockLen n D - D ≤ ((diffPosList (wWord D A i) (wWord D A (i + 1)))[
        j - rOffset D A i - 1]'(by
          rw [length_diffPosList]; rw [rOffset_succ] at hhigh; omega)).val := by
      rcases hgt.1 with hltD | hgeD
      · exfalso
        have hc1_eq := (hgt.2.1 hltD).1
        have hv1 := hfull.c1 (Or.inl (by rw [hc1_eq, chunkC1_wWord]))
        rw [hc1_eq] at hv1
        exact grayCodeword_succ_ne hli hi (hv1.symm.trans hv_i1)
      · exact hgeD
    have hge_2D2n : 2 * D + 2 * n ≤ ((diffPosList (wWord D A i) (wWord D A (i + 1)))[
        j - rOffset D A i - 1]'(by
          rw [length_diffPosList]; rw [rOffset_succ] at hhigh; omega)).val := by
      have hbl := blockLen_def n D; omega
    have hlen_idx : j - rOffset D A i - 1 <
        (diffPosList (wWord D A i) (wWord D A (i + 1))).length := by
      rw [length_diffPosList]; rw [rOffset_succ] at hhigh; omega
    have hnot_lt : ¬ (((diffPosList (wWord D A i) (wWord D A (i + 1)))[
        j - rOffset D A i - 1]'hlen_idx).val < 2 * D + 2 * n) := by omega
    rw [diffPosList_getElem_lt_iff _ _ (2 * D + 2 * n) hlen_idx,
      (length_filter_diffPosList_lt_wWord (D := D) hi A).2.2.2] at hnot_lt
    have hd_eq : hammingDist (wWord D A i) (wWord D A (i + 1)) =
        2 * hammingDist (grayCodeword A ⟨i, Nat.lt_of_succ_lt hi⟩)
          (grayCodeword A ⟨i + 1, hi⟩) + 3 * D := by
      rw [hammingDist_wWord_succ D A hi, grayCodeword_succ A hi,
        TauCeti.hammingDist_eq_hammingNorm_sub', add_sub_cancel_left]
    rw [rOffset_succ] at hhigh
    have hr_lt : rOffset D A (i + 1) - D < j := by rw [rOffset_succ]; omega
    exact Or.inr ⟨hihat_eq, hv_i1, hlt, hr_lt, by omega, (hgt.2.2 hgeD).2.2, fun _ ↦ hge_2D2n⟩

lemma chunkS3_diff_suffix {k n D i : ℕ} (hD : 0 < D) (hi : i + 1 < 2 ^ k)
    (A : Matrix (Fin k) (Fin n) (ZMod 2)) (m : ℕ) (hm : m < D) :
    let Δ := hammingDist (wWord D A i) (wWord D A (i + 1))
    have hm_len : Δ - D + m < (diffPosList (wWord D A i) (wWord D A (i + 1))).length := by
      rw [length_diffPosList]; dsimp only [Δ]; rw [hammingDist_wWord_succ D A hi]; omega
    (diffPosList (wWord D A i) (wWord D A (i + 1)))[Δ - D + m]'hm_len =
      ⟨2 * D + 2 * n + m, by rw [blockLen_def]; omega⟩ := by
  intro Δ hm_len
  have hbl : blockLen n D = 2 * n + 3 * D := blockLen_def n D
  set L := diffPosList (wWord D A i) (wWord D A (i + 1))
  let pref := (List.finRange (2 * D + 2 * n)).map
    (fun q ↦ (⟨q.val, by omega⟩ : Fin (blockLen n D)))
  let suff := (List.finRange D).map
    (fun q ↦ (⟨2 * D + 2 * n + q.val, by omega⟩ : Fin (blockLen n D)))
  have hsplit : List.finRange (blockLen n D) = pref ++ suff := by
    apply List.ext_getElem (by simp [pref, suff]; omega)
    intro r hr1 _
    simp only [List.length_finRange] at hr1
    by_cases hr : r < 2 * D + 2 * n
    · rw [List.getElem_append_left (by simp [pref, hr])]; simp [pref]
    · rw [List.getElem_append_right (by simp [pref]; omega)]
      simp only [List.getElem_finRange, List.getElem_map, List.length_map,
        List.length_finRange, suff, pref]
      ext; dsimp; omega
  have hsuff_filt :
      suff.filter (fun p ↦ decide (wWord D A i p ≠ wWord D A (i + 1) p)) = suff := by
    rw [List.filter_eq_self]; rintro p hp
    simp only [suff, List.mem_map, List.mem_finRange, true_and] at hp
    rcases hp with ⟨q, rfl⟩; simp only [decide_eq_true_eq]
    have h1 : wWord D A i ⟨2 * D + 2 * n + q.val, by omega⟩ = chunkS3 (wWord D A i) q :=
      (chunkS3_def _ q).symm
    have h2 : wWord D A (i + 1) ⟨2 * D + 2 * n + q.val, by omega⟩ =
        chunkS3 (wWord D A (i + 1)) q := (chunkS3_def _ q).symm
    rw [h1, h2, chunkS3_wWord D A (Nat.lt_of_succ_lt hi), chunkS3_wWord D A hi]
    exact parityBit_succ_ne i
  have hL_eq : L = pref.filter (fun p ↦ decide (wWord D A i p ≠ wWord D A (i + 1) p)) ++ suff := by
    dsimp only [L]; rw [diffPosList_def, hsplit, List.filter_append, hsuff_filt]
  have hpref_len :
      (pref.filter (fun p ↦ decide (wWord D A i p ≠ wWord D A (i + 1) p))).length = Δ - D := by
    have hpref_filt :
        pref.filter (fun p ↦ decide (wWord D A i p ≠ wWord D A (i + 1) p)) =
          L.filter (fun p ↦ decide (p.val < 2 * D + 2 * n)) := by
      conv_rhs => rw [hL_eq, List.filter_append]
      have hp1 : (pref.filter (fun p ↦ decide (wWord D A i p ≠ wWord D A (i + 1) p))).filter
          (fun p ↦ decide (p.val < 2 * D + 2 * n)) =
          pref.filter (fun p ↦ decide (wWord D A i p ≠ wWord D A (i + 1) p)) := by
        rw [List.filter_eq_self]; intro p hp
        rcases List.mem_map.mp (List.mem_filter.mp hp).1 with ⟨q, _, rfl⟩; simp [q.isLt]
      have hs1 : suff.filter (fun p ↦ decide (p.val < 2 * D + 2 * n)) = [] := by
        rw [List.filter_eq_nil_iff]; intro p hp
        rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
        simp [show ¬ (2 * D + 2 * n + q.val < 2 * D + 2 * n) by omega]
      rw [hp1, hs1, List.append_nil]
    rw [hpref_filt, (length_filter_diffPosList_lt_wWord (D := D) hi A).2.2.2]
    dsimp only [Δ]; rw [hammingDist_wWord_succ D A hi, grayCodeword_succ A hi,
      TauCeti.hammingDist_eq_hammingNorm_sub', add_sub_cancel_left]; omega
  have hlen_rhs : Δ - D + m <
      (pref.filter (fun p ↦ decide (wWord D A i p ≠ wWord D A (i + 1) p)) ++ suff).length := by
    rw [← hL_eq]; exact hm_len
  have hget : L[Δ - D + m]'hm_len = suff[Δ - D + m -
      (pref.filter (fun p ↦ decide (wWord D A i p ≠ wWord D A (i + 1) p))).length]'(by
        rw [List.length_append] at hlen_rhs; omega) :=
    (show L[Δ - D + m]'hm_len = (pref.filter
      (fun p ↦ decide (wWord D A i p ≠ wWord D A (i + 1) p)) ++ suff)[Δ - D + m]'hlen_rhs by
        congr 1).trans (List.getElem_append_right (by omega))
  rw [hget]; dsimp only [suff]; rw [List.getElem_map, List.getElem_finRange]
  ext; simp only [Fin.val_cast]; omega

/-- `lem:chunks-show-up` (`L508–L516`): if all full chunks are decoded correctly, then `g_{\hat{j}}`
agrees with `g_j` on every coordinate outside `crossoverLocus D b1 b2 b3`. -/
theorem encG_eqOn_compl_crossoverLocus {k n : ℕ} {C : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {A : Matrix (Fin k) (Fin n) (ZMod 2)} (hk : 1 ≤ k) (hG : C.IsGeneratorMatrix A)
    (hli : LinearIndependent (ZMod 2) A.row) (decC : (Fin n → ZMod 2) → Fin k → ZMod 2)
    (coins : Fin 3 → Bool) {j : ℕ} (hj : j < blockLengthN (codeMinDist C) A)
    {x : Fin (blockLen n (codeMinDist C)) → ZMod 2}
    (hfull : FullChunksCorrect (codeMinDist C) A decC coins j x) :
    let D := codeMinDist C
    let b1 := majBit (coins 0) (chunkS1 x)
    let b2 := majBit (coins 1) (chunkS2 x)
    let b3 := majBit (coins 2) (chunkS3 x)
    let jhat := decG D A decC coins x
    ∀ p : Fin (blockLen n D), p ∉ crossoverLocus D b1 b2 b3 →
      encG D A jhat p = encG D A j p := by
  intro D b1 b2 b3 jhat p hp
  have hD : 0 < D := codeMinDist_pos_of_isGeneratorMatrix hk hG hli
  set i := locateBlock D A j
  have hi : i + 1 < 2 ^ k := (locateBlock_spec hk hj).1
  have hlow : rOffset D A i ≤ j := (locateBlock_spec hk hj).2.1
  have hhigh : j < rOffset D A (i + 1) := (locateBlock_spec hk hj).2.2
  obtain ⟨hb_cases, hc1, hc2, _⟩ :=
    decoder_cases_of_fullChunksCorrect hk hG hli decC coins hj hfull
  rcases hb_cases with h1 | h2 | h3
  · have hnot : p.val < D + n := by
      rw [crossoverLocus_def, ite_eq_left h1] at hp
      have : p.val < n + D := by simpa using hp
      omega
    obtain ⟨hlt_j, hfn_j⟩ := hc1 h1
    have ⟨_, hge_Dn⟩ := hfn_j hlt_j
    have hj_mem := decG_case1_mem_block hk hG hli decC coins hj hfull h1
    have hcnt := (length_filter_diffPosList_lt_wWord (D := D) hi A).2.1
    have hg_j : encG D A j p = wWord D A (i + 1) p := by
      rw [encG_eq_of_mem_block D A hi hlow hhigh]
      have hlen_idx : j - rOffset D A i - 1 <
          (diffPosList (wWord D A i) (wWord D A (i + 1))).length := by
        rw [length_diffPosList]; rw [rOffset_succ] at hhigh; omega
      have hnot_lt : ¬ (((diffPosList (wWord D A i) (wWord D A (i + 1)))[
          j - rOffset D A i - 1]'hlen_idx).val < D + n) := by dsimp only [D, i] at hge_Dn ⊢; omega
      rw [diffPosList_getElem_lt_iff _ _ (D + n) hlen_idx] at hnot_lt
      exact interpWord_wWord_eq_succ_of_le_t A (D + n) (by omega)
        (by rw [rOffset_succ] at hhigh; omega) hnot
    have hg_jhat : encG D A jhat p = wWord D A (i + 1) p := by
      have hj_lo : rOffset D A i ≤ jhat := by dsimp only [D, i, jhat] at hj_mem ⊢; omega
      have hj_hi : jhat < rOffset D A (i + 1) := by
        dsimp only [D, i, jhat] at hj_mem ⊢; exact hj_mem.2.1
      rw [encG_eq_of_mem_block D A hi hj_lo hj_hi]
      refine interpWord_wWord_eq_succ_of_le_t A (D + n)
        (by dsimp only [D, i, jhat] at hj_mem hcnt ⊢; omega)
        (by rw [rOffset_succ] at hj_hi; omega) hnot
    exact hg_jhat.trans hg_j.symm
  · have hge : 2 * D + n ≤ p.val := by
      rw [crossoverLocus_def, ite_eq_right (not_case1_of_case2 h2), ite_eq_left h2] at hp
      have : n + 2 * D ≤ p.val := by simpa using hp
      omega
    obtain ⟨hlt_j, hfn_j⟩ := hc2 h2
    have ⟨_, hlt_2Dn⟩ := hfn_j hlt_j
    have hj_mem := decG_case2_mem_block hk hG hli decC coins hj hfull h2
    have hcnt := (length_filter_diffPosList_lt_wWord (D := D) hi A).2.2.1
    have hg_j : encG D A j p = wWord D A i p := by
      rw [encG_eq_of_mem_block D A hi hlow hhigh]
      have hlen_idx : j - rOffset D A i - 1 <
          (diffPosList (wWord D A i) (wWord D A (i + 1))).length := by
        rw [length_diffPosList]; rw [rOffset_succ] at hhigh; omega
      have hlt_w : ((diffPosList (wWord D A i) (wWord D A (i + 1)))[
          j - rOffset D A i - 1]'hlen_idx).val < 2 * D + n := by
        dsimp only [D, i] at hlt_2Dn ⊢; omega
      rw [diffPosList_getElem_lt_iff _ _ (2 * D + n) hlen_idx] at hlt_w
      exact interpWord_wWord_eq_self_of_t_le A (2 * D + n) (by omega) hge
    have hg_jhat : encG D A jhat p = wWord D A i p := by
      have hj_lo : rOffset D A i ≤ jhat := by dsimp only [D, i, jhat] at hj_mem ⊢; exact hj_mem.1
      have hj_hi : jhat < rOffset D A (i + 1) := by
        dsimp only [D, i, jhat] at hj_mem ⊢; exact hj_mem.2.2.1
      rw [encG_eq_of_mem_block D A hi hj_lo hj_hi]
      exact interpWord_wWord_eq_self_of_t_le A (2 * D + n)
        (by dsimp only [D, i, jhat] at hj_mem hcnt ⊢; omega) hge
    exact hg_jhat.trans hg_j.symm
  · obtain ⟨hnot1, hnot2⟩ := not_case12_of_case3 h3
    have hmid : D ≤ p.val ∧ p.val < blockLen n D - D := by
      rw [crossoverLocus_def, ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_left h3] at hp
      simpa only [Set.mem_ofPred_eq, not_or, not_lt, not_le] using hp
    have h2D2n : blockLen n D - D = 2 * D + 2 * n := by rw [blockLen_def]; omega
    obtain ⟨_, _, hj1_prop, hj2_prop, hdec_eq⟩ := decG_case3_bounds hk hG hli decC coins hj hfull h3
    set vhat1 := decC (chunkC1 x)
    set ihat := ((brcEquiv k).symm vhat1).val
    set u1 := unaryDec D (chunkS1 x + Function.const (Fin D) b1)
    set u2 := unaryDec (D - 1) (chunkS3Init x + Function.const (Fin (D - 1)) (b1 + 1))
    set jhat1 := u1 + computeR D A ihat
    set jhat2 := if h0 : ihat = 0 then 0 else
      let vhat := brc k ⟨ihat - 1, by have := ((brcEquiv k).symm vhat1).isLt; omega⟩
      u2 + 2 * D + 2 * hammingDist (encC A vhat) (encC A vhat1) + computeR D A (ihat - 1)
    have hstep : 0 < hammingDist (wWord D A i) (wWord D A (i + 1)) := by
      rw [hammingDist_wWord_succ D A hi]; omega
    have hjhat_eq : ∀ {i₀ : ℕ} (hi₀ : i₀ < 2 ^ k), ihat = i₀ →
        encG D A jhat p = wWord D A i₀ p := fun {i₀} hi₀ hihat_eq ↦ by
      have hihat_raw : ((brcEquiv k).symm (decC (chunkC1 x))).val = i₀ := hihat_eq
      have hjh1 : i₀ + 1 < 2 ^ k → encG D A jhat1 p = wWord D A i₀ p := fun hi₀1 ↦ by
        obtain ⟨hj1_low, hj1_mid, hj1_high, _⟩ := hj1_prop (by rw [hihat_eq]; exact hi₀1)
        rw [hihat_eq] at hj1_low hj1_mid hj1_high
        have hcnt := (length_filter_diffPosList_lt_wWord (D := D) hi₀1 A).1
        rw [encG_eq_of_mem_block D A hi₀1 (by dsimp only [D] at *; exact hj1_low)
          (by dsimp only [D] at *; exact hj1_high)]
        exact interpWord_wWord_eq_self_of_t_le A D
          (by rw [hcnt]; dsimp only [D] at *; omega) hmid.1
      have hjh2 : 1 ≤ i₀ → encG D A jhat2 p = wWord D A i₀ p := fun hi₀_pos ↦ by
        obtain ⟨hj2_low, hj2_mid, hj2_high, _⟩ := hj2_prop (by omega) (by omega)
        rw [hihat_raw] at hj2_low hj2_mid hj2_high
        have hi0_sub : (i₀ - 1) + 1 = i₀ := by omega
        have hi0_lt : (i₀ - 1) + 1 < 2 ^ k := by omega
        rw [encG_eq_of_mem_block D A hi0_lt (by dsimp only [D] at *; exact hj2_low)
          (by dsimp only [D] at *; rw [hi0_sub]; exact hj2_high)]
        have hcnt := (length_filter_diffPosList_lt_wWord (D := D) hi0_lt A).2.2.2
        have hri_diff : rOffset D A i₀ = rOffset D A (i₀ - 1) +
            hammingDist (wWord D A (i₀ - 1)) (wWord D A ((i₀ - 1) + 1)) := by
          conv_lhs => rw [← hi0_sub, rOffset_succ]
        have hd_eq : hammingDist (wWord D A (i₀ - 1)) (wWord D A ((i₀ - 1) + 1)) =
            2 * hammingDist (grayCodeword A ⟨i₀ - 1, by omega⟩)
              (grayCodeword A ⟨(i₀ - 1) + 1, hi0_lt⟩) + 3 * D := by
          rw [hammingDist_wWord_succ D A hi0_lt, grayCodeword_succ A hi0_lt,
            TauCeti.hammingDist_eq_hammingNorm_sub', add_sub_cancel_left]
        have hge_cnt : ((diffPosList (wWord D A (i₀ - 1)) (wWord D A ((i₀ - 1) + 1))).filter
            (fun q ↦ decide (q.val < 2 * D + 2 * n))).length ≤ jhat2 - rOffset D A (i₀ - 1) := by
          rw [hcnt]; dsimp only [D] at *; omega
        have hle_tot : jhat2 - rOffset D A (i₀ - 1) ≤
            hammingDist (wWord D A (i₀ - 1)) (wWord D A ((i₀ - 1) + 1)) := by
          dsimp only [D] at *; omega
        have hp_lt : p.val < 2 * D + 2 * n := by omega
        simpa only [hi0_sub] using
          interpWord_wWord_eq_succ_of_le_t A (2 * D + 2 * n) hge_cnt hle_tot hp_lt
      have h2k : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk
      dsimp only [jhat]; rw [hdec_eq]
      change (if ihat = 0 then jhat1 else if ihat = 2 ^ k - 1 then jhat2
        else if hammingDist x (encG D A jhat1) ≤ hammingDist x (encG D A jhat2) then jhat1
        else jhat2) |> fun t ↦ encG D A t p = wWord D A i₀ p
      rw [hihat_eq]; split_ifs with h0 htop _
      · exact hjh1 (by omega)
      · exact hjh2 (by omega)
      · exact hjh1 (by omega)
      · exact hjh2 (by omega)
    rcases case3_subcases hk hG hli decC coins hj hfull h3 with
      ⟨hihat_eq, _, hj_ltD, _⟩ | ⟨hihat_eq, _, hlt_j, _, _, _, hge_2D2n⟩
    · have hg_j : encG D A j p = wWord D A i p := by
        rcases hlow.eq_or_lt with heq_j | hlt_j
        · rw [← heq_j, encG_rOffset D A hi hstep]
        · have hlen_idx : j - rOffset D A i - 1 <
              (diffPosList (wWord D A i) (wWord D A (i + 1))).length := by
            rw [length_diffPosList]; rw [rOffset_succ] at hhigh; omega
          have hlt_D : ((diffPosList (wWord D A i) (wWord D A (i + 1)))[
              j - rOffset D A i - 1]'hlen_idx).val < D := by
            rw [diffPosList_getElem_lt_iff _ _ D hlen_idx,
              (length_filter_diffPosList_lt_wWord (D := D) hi A).1]
            dsimp only [D, i] at hj_ltD ⊢; omega
          have hpref := encG_eq_pref_suff D A hi hlt_j hhigh p
          rw [ite_eq_right (by dsimp only [D, i] at *; omega)] at hpref; exact hpref
      rw [hg_j]; exact hjhat_eq (Nat.lt_of_succ_lt hi) hihat_eq
    · have hg_j : encG D A j p = wWord D A (i + 1) p := by
        have hpref := encG_eq_pref_suff D A hi hlt_j hhigh p
        have h2d := hge_2D2n hlt_j
        rw [ite_eq_left (by dsimp only [D, i] at *; omega)] at hpref; exact hpref
      rw [hg_j]; exact hjhat_eq hi hihat_eq

/-! ### Same-Block Distance and `lem:alg-case12` -/

/-- Hamming distance between two codewords in the same block `[r_i, r_{i+1})` equals
`|j₁ - j₂|` (`lem:alg-case12` distance identity). -/
lemma hammingDist_encG_eq_natAbs_of_mem_block {k n : ℕ} (D : ℕ)
    (A : Matrix (Fin k) (Fin n) (ZMod 2)) {i j₁ j₂ : ℕ} (hi : i + 1 < 2 ^ k)
    (h1_lo : rOffset D A i ≤ j₁) (h1_hi : j₁ < rOffset D A (i + 1))
    (h2_lo : rOffset D A i ≤ j₂) (h2_hi : j₂ < rOffset D A (i + 1)) :
    hammingDist (encG D A j₁) (encG D A j₂) = ((j₁ : ℤ) - (j₂ : ℤ)).natAbs := by
  rw [encG_eq_of_mem_block D A hi h1_lo h1_hi, encG_eq_of_mem_block D A hi h2_lo h2_hi]
  have h1 : j₁ - rOffset D A i ≤ hammingDist (wWord D A i) (wWord D A (i + 1)) := by
    rw [rOffset_succ] at h1_hi; omega
  have h2 : j₂ - rOffset D A i ≤ hammingDist (wWord D A i) (wWord D A (i + 1)) := by
    rw [rOffset_succ] at h2_hi; omega
  rw [hammingDist_interpWord_interpWord _ _ h1 h2]
  exact congrArg Int.natAbs (by omega)

/-- `lem:alg-case12` (`L517–L562`): when `j ∈ (r_i, r_{i+1})` has crossover point
`h_{i, j̄} ∈ [D(C), d - D(C))` and all full chunks are decoded correctly, `decG` outputs
`jhat ∈ [r_i, r_{i+1})` and `hammingDist (encG D A j) (encG D A jhat) = |j - jhat|`. -/
theorem decG_case12 {k n : ℕ} {C : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {A : Matrix (Fin k) (Fin n) (ZMod 2)} (hk : 1 ≤ k) (hG : C.IsGeneratorMatrix A)
    (hli : LinearIndependent (ZMod 2) A.row) (decC : (Fin n → ZMod 2) → Fin k → ZMod 2)
    (coins : Fin 3 → Bool) {i j : ℕ} (hi : i + 1 < 2 ^ k)
    (hlow : rOffset (codeMinDist C) A i < j) (hhigh : j < rOffset (codeMinDist C) A (i + 1))
    (hh :
      let D := codeMinDist C
      let h := (diffPosList (wWord D A i) (wWord D A (i + 1)))[j - rOffset D A i - 1]'(by
        rw [length_diffPosList]; dsimp only [D] at hhigh ⊢; rw [rOffset_succ] at hhigh; omega)
      D ≤ h.val ∧ h.val < blockLen n D - D)
    {x : Fin (blockLen n (codeMinDist C)) → ZMod 2}
    (hfull : FullChunksCorrect (codeMinDist C) A decC coins j x) :
    let D := codeMinDist C
    let jhat := decG D A decC coins x
    rOffset D A i ≤ jhat ∧ jhat < rOffset D A (i + 1) ∧
      hammingDist (encG D A j) (encG D A jhat) = ((j : ℤ) - (jhat : ℤ)).natAbs := by
  intro D jhat
  have hj : j < blockLengthN D A := by
    rw [blockLengthN_def]; exact lt_of_lt_of_le hhigh (rOffset_mono D A (by omega))
  have hloc : locateBlock D A j = i := (locateBlock_unique hi hlow.le hhigh).symm
  obtain ⟨hb_cases, _, _, hc3⟩ :=
    decoder_cases_of_fullChunksCorrect hk hG hli decC coins hj hfull
  have hj_mem : rOffset D A i ≤ jhat ∧ jhat < rOffset D A (i + 1) := by
    rcases hb_cases with h1 | h2 | h3
    · obtain ⟨h1_lo, h1_hi, _⟩ := decG_case1_mem_block hk hG hli decC coins hj hfull h1
      have hlo : rOffset D A i ≤ jhat := by
        have hlo_raw : rOffset D A (locateBlock D A j) ≤ jhat := by
          dsimp only [D, jhat] at h1_lo ⊢; omega
        dsimp only [D] at hlo_raw ⊢; rwa [hloc] at hlo_raw
      have hhi : jhat < rOffset D A (i + 1) := by
        dsimp only [D, jhat] at h1_hi ⊢; rwa [hloc] at h1_hi
      exact ⟨hlo, hhi⟩
    · obtain ⟨h2_lo, _, h2_hi, _⟩ := decG_case2_mem_block hk hG hli decC coins hj hfull h2
      have hlo : rOffset D A i ≤ jhat := by
        dsimp only [D, jhat] at h2_lo ⊢; rwa [hloc] at h2_lo
      have hhi : jhat < rOffset D A (i + 1) := by
        dsimp only [D, jhat] at h2_hi ⊢; rwa [hloc] at h2_hi
      exact ⟨hlo, hhi⟩
    · exfalso
      obtain ⟨_, _, _, hgt⟩ := hc3 h3
      have hgt' := hgt (by dsimp only [D] at hloc; rw [hloc]; exact hlow)
      have hbad := hgt'.1
      have hterm : ∀ m (hpf : j - rOffset D A m - 1 <
          (diffPosList (wWord D A m) (wWord D A (m + 1))).length), m = i →
          (((diffPosList (wWord D A m) (wWord D A (m + 1)))[j - rOffset D A m - 1]'hpf).val < D ∨
            blockLen n D - D ≤
              ((diffPosList (wWord D A m) (wWord D A (m + 1)))[
                j - rOffset D A m - 1]'hpf).val) → False := by
        intro m hpf hm_eq hbad_m
        subst hm_eq
        dsimp only [D] at hh hbad_m
        rcases hbad_m with hbad_m | hbad_m
        · exact absurd hbad_m (not_lt_of_ge hh.1)
        · exact absurd hbad_m (not_le_of_gt hh.2)
      have hlo_m : rOffset D A (locateBlock D A j) < j := by
        dsimp only [D] at hloc; rw [hloc]; exact hlow
      have hpf_m : j - rOffset D A (locateBlock D A j) - 1 <
          (diffPosList (wWord D A (locateBlock D A j))
            (wWord D A (locateBlock D A j + 1))).length := by
        rw [length_diffPosList]
        have hhm := (locateBlock_spec hk hj).2.2
        rw [rOffset_succ] at hhm
        omega
      exact hterm (locateBlock D A j) hpf_m hloc hbad
  exact ⟨hj_mem.1, hj_mem.2,
    hammingDist_encG_eq_natAbs_of_mem_block D A hi hlow.le hhigh hj_mem.1 hj_mem.2⟩

/-- Interior-block regime in `thm:main` (`L777`): when `r_i + D(C) ≤ j < r_{i+1} - D(C)` and all
full chunks are decoded correctly, `decG` stays in `[r_i, r_{i+1})` and
`hammingDist (encG D A j) (encG D A jhat) = |j - jhat|`. -/
lemma decG_mem_block_of_not_near {k n : ℕ} {C : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {A : Matrix (Fin k) (Fin n) (ZMod 2)} (hk : 1 ≤ k) (hG : C.IsGeneratorMatrix A)
    (hli : LinearIndependent (ZMod 2) A.row) (decC : (Fin n → ZMod 2) → Fin k → ZMod 2)
    (coins : Fin 3 → Bool) {i j : ℕ} (hi : i + 1 < 2 ^ k)
    (hlow : rOffset (codeMinDist C) A i + codeMinDist C ≤ j)
    (hhigh : j < rOffset (codeMinDist C) A (i + 1) - codeMinDist C)
    {x : Fin (blockLen n (codeMinDist C)) → ZMod 2}
    (hfull : FullChunksCorrect (codeMinDist C) A decC coins j x) :
    let D := codeMinDist C
    let jhat := decG D A decC coins x
    rOffset D A i ≤ jhat ∧ jhat < rOffset D A (i + 1) ∧
      hammingDist (encG D A j) (encG D A jhat) = ((j : ℤ) - (jhat : ℤ)).natAbs := by
  intro D jhat
  have hD : 0 < D := codeMinDist_pos_of_isGeneratorMatrix hk hG hli
  have hj_lt : j < rOffset D A (i + 1) := by dsimp only [D] at *; omega
  rcases hlow.eq_or_lt with heq | hgt
  · have hj : j < blockLengthN D A := by
      rw [blockLengthN_def]; dsimp only [D] at *
      exact lt_of_lt_of_le hj_lt (rOffset_mono D A (by omega))
    have hloc : locateBlock D A j = i :=
      (locateBlock_unique hi (by dsimp only [D] at *; omega) hj_lt).symm
    have hpref := encG_eq_pref_suff D A hi
      (by dsimp only [D] at *; omega : rOffset D A i < j) hj_lt
    have hidx : j - rOffset D A i - 1 = D - 1 := by dsimp only [D] at *; omega
    have hh_eq : (diffPosList (wWord D A i) (wWord D A (i + 1)))[j - rOffset D A i - 1]'(by
        rw [length_diffPosList]; rw [rOffset_succ] at hj_lt; dsimp only [D] at *; omega) =
        ⟨D - 1, by rw [blockLen_def]; omega⟩ := by
      simpa [hidx] using chunkS1_diff_prefix hD hi A (D - 1) (by omega)
    have hs1 : chunkS1 (encG D A j) = chunkS1 (wWord D A (i + 1)) := by
      rw [← heq]; exact chunkS1_encG_add_minDist hk hG hli hi
    have hs2 : chunkS2 (encG D A j) = chunkS2 (wWord D A i) := by
      ext q; have hp := hpref ⟨D + n + q.val, by rw [blockLen_def]; omega⟩
      have hnot : ¬ (D + n + q.val ≤ ((diffPosList (wWord D A i) (wWord D A (i + 1)))[
          j - rOffset D A i - 1]'(by
            rw [length_diffPosList]; rw [rOffset_succ] at hj_lt
            dsimp only [D] at *; omega)).val) := by rw [hh_eq]; dsimp; omega
      rw [chunkS2_def, hp, ite_eq_right hnot]; exact (chunkS2_def (wWord D A i) q).symm
    have hs3 : chunkS3 (encG D A j) = chunkS3 (wWord D A i) := by
      ext q; have hp := hpref ⟨2 * D + 2 * n + q.val, by rw [blockLen_def]; omega⟩
      have hnot : ¬ (2 * D + 2 * n + q.val ≤ ((diffPosList (wWord D A i) (wWord D A (i + 1)))[
          j - rOffset D A i - 1]'(by
            rw [length_diffPosList]; rw [rOffset_succ] at hj_lt
            dsimp only [D] at *; omega)).val) := by rw [hh_eq]; dsimp; omega
      rw [chunkS3_def, hp, ite_eq_right hnot]; exact (chunkS3_def (wWord D A i) q).symm
    have hb1 : majBit (coins 0) (chunkS1 x) = parityBit (i + 1) := by
      have hs := congrFun (hfull.s1 (by dsimp only [D] at hloc; rw [hloc]; exact Or.inr hs1))
        ⟨0, hD⟩
      rwa [hs1, chunkS1_wWord D A hi] at hs
    have hb2 : majBit (coins 1) (chunkS2 x) = parityBit i := by
      have hs := congrFun (hfull.s2 (by dsimp only [D] at hloc; rw [hloc]; exact Or.inl hs2))
        ⟨0, hD⟩
      rwa [hs2, chunkS2_wWord D A (Nat.lt_of_succ_lt hi)] at hs
    have hb3 : majBit (coins 2) (chunkS3 x) = parityBit i := by
      have hs := congrFun (hfull.s3 (by dsimp only [D] at hloc; rw [hloc]; exact Or.inl hs3))
        ⟨0, hD⟩
      rwa [hs3, chunkS3_wWord D A (Nat.lt_of_succ_lt hi)] at hs
    have hcase2 : (majBit (coins 0) (chunkS1 x) = 0 ∧ majBit (coins 1) (chunkS2 x) = 1 ∧
        majBit (coins 2) (chunkS3 x) = 1) ∨ (majBit (coins 0) (chunkS1 x) = 1 ∧
        majBit (coins 1) (chunkS2 x) = 0 ∧ majBit (coins 2) (chunkS3 x) = 0) := by
      rw [hb1, hb2, hb3]
      rcases Nat.mod_two_eq_zero_or_one i with hm | hm <;> simp [parityBit_def, Nat.add_mod, hm]
    obtain ⟨h2_lo, _, h2_hi, _⟩ := decG_case2_mem_block hk hG hli decC coins hj hfull hcase2
    dsimp only [D] at hloc
    have hlo : rOffset D A i ≤ jhat := by dsimp only [D, jhat] at h2_lo ⊢; rwa [hloc] at h2_lo
    have hhi : jhat < rOffset D A (i + 1) := by dsimp only [D, jhat] at h2_hi ⊢; rwa [hloc] at h2_hi
    exact ⟨hlo, hhi, hammingDist_encG_eq_natAbs_of_mem_block D A hi
      (by dsimp only [D] at *; omega) hj_lt hlo hhi⟩
  · have hlen_idx : j - rOffset D A i - 1 <
        (diffPosList (wWord D A i) (wWord D A (i + 1))).length := by
      rw [length_diffPosList]; rw [rOffset_succ] at hj_lt; dsimp only [D] at *; omega
    have hcntD := (length_filter_diffPosList_lt_wWord (D := D) hi A).1
    have hcnt2 := (length_filter_diffPosList_lt_wWord (D := D) hi A).2.2.2
    have hD_le : D ≤ ((diffPosList (wWord D A i) (wWord D A (i + 1)))[
        j - rOffset D A i - 1]'hlen_idx).val := by
      by_contra hlt; rw [not_le, diffPosList_getElem_lt_iff _ _ D hlen_idx] at hlt
      dsimp only [D] at *; omega
    have hlt_bnd : ((diffPosList (wWord D A i) (wWord D A (i + 1)))[
        j - rOffset D A i - 1]'hlen_idx).val < blockLen n D - D := by
      have hbl : blockLen n D - D = 2 * D + 2 * n := by rw [blockLen_def]; omega
      rw [hbl, diffPosList_getElem_lt_iff _ _ (2 * D + 2 * n) hlen_idx, hcnt2]
      have hd_eq : hammingDist (wWord D A i) (wWord D A (i + 1)) =
          2 * hammingDist (grayCodeword A ⟨i, Nat.lt_of_succ_lt hi⟩)
            (grayCodeword A ⟨i + 1, hi⟩) + 3 * D := by
        rw [hammingDist_wWord_succ D A hi, grayCodeword_succ A hi,
          TauCeti.hammingDist_eq_hammingNorm_sub', add_sub_cancel_left]
      rw [rOffset_succ] at hhigh; dsimp only [D] at *; omega
    exact decG_case12 hk hG hli decC coins hi (by dsimp only [D] at *; omega) hj_lt
      ⟨hD_le, hlt_bnd⟩ hfull

/-! ### Case 3 Analysis: `claim:ABC`, `lem:alg-case3-dist`, and Global Distance Identity -/

private lemma hammingDist_encG_across_boundary {k n D i₁ j₁ j₂ : ℕ}
    (A : Matrix (Fin k) (Fin n) (ZMod 2)) (hi1 : i₁ + 1 < 2 ^ k) (hi2 : i₁ + 2 < 2 ^ k)
    (hj1_lo : rOffset D A (i₁ + 1) - D ≤ j₁) (hj1_hi : j₁ < rOffset D A (i₁ + 1))
    (hj2_lo : rOffset D A (i₁ + 1) ≤ j₂) (hj2_hi : j₂ < rOffset D A (i₁ + 1) + D) :
    hammingDist (encG D A j₁) (encG D A j₂) = ((j₁ : ℤ) - (j₂ : ℤ)).natAbs := by
  set w := wWord D A (i₁ + 1)
  have hΔ1 : 3 * D ≤ hammingDist (wWord D A i₁) w := by
    dsimp only [w]; rw [hammingDist_wWord_succ D A hi1]; omega
  have hΔ2 : 3 * D ≤ hammingDist w (wWord D A (i₁ + 2)) := by
    dsimp only [w]; rw [hammingDist_wWord_succ D A hi2]; omega
  have hr1 : rOffset D A (i₁ + 1) = rOffset D A i₁ + hammingDist (wWord D A i₁) w :=
    rOffset_succ D A i₁
  have hr2 : rOffset D A (i₁ + 2) = rOffset D A (i₁ + 1) + hammingDist w (wWord D A (i₁ + 2)) :=
    rOffset_succ D A (i₁ + 1)
  have hg1 : encG D A j₁ = interpWord (wWord D A i₁) w (j₁ - rOffset D A i₁) :=
    encG_eq_of_mem_block D A hi1 (by omega) hj1_hi
  have hg2 : encG D A j₂ = interpWord w (wWord D A (i₁ + 2)) (j₂ - rOffset D A (i₁ + 1)) :=
    encG_eq_of_mem_block D A hi2 hj2_lo
      (by rw [show i₁ + 1 + 1 = i₁ + 2 from rfl, hr2]; omega)
  have hdisj : Disjoint (Function.support (encG D A j₁ - w))
      (Function.support (w - encG D A j₂)) := by
    rw [Set.disjoint_left]; intro p hp1 hp2
    rw [Function.mem_support, Pi.sub_apply, sub_ne_zero] at hp1 hp2
    have hge_2D2n : 2 * D + 2 * n ≤ p.val := by
      by_contra hlt; rw [not_le] at hlt
      have hd1 : hammingDist (wWord D A i₁) w =
          2 * hammingDist (grayCodeword A ⟨i₁, Nat.lt_of_succ_lt hi1⟩)
            (grayCodeword A ⟨i₁ + 1, hi1⟩) + 3 * D := by
        dsimp only [w]; rw [hammingDist_wWord_succ D A hi1, grayCodeword_succ A hi1,
          TauCeti.hammingDist_eq_hammingNorm_sub', add_sub_cancel_left]
      have hle_t : ((diffPosList (wWord D A i₁) w).filter
          (fun q ↦ decide (q.val < 2 * D + 2 * n))).length ≤ j₁ - rOffset D A i₁ := by
        dsimp only [w]; rw [(length_filter_diffPosList_lt_wWord (D := D) hi1 A).2.2.2]
        dsimp only [w] at hd1 hr1; omega
      exact hp1 (hg1 ▸ interpWord_wWord_eq_succ_of_le_t A (2 * D + 2 * n) hle_t
        (by dsimp only [w] at hr1; omega) hlt)
    have hlt_D : p.val < D := by
      by_contra hge; rw [not_lt] at hge
      have hle_cnt : j₂ - rOffset D A (i₁ + 1) ≤ ((diffPosList w (wWord D A (i₁ + 2))).filter
          (fun q ↦ decide (q.val < D))).length := by
        dsimp only [w]
        rw [show i₁ + 1 + 1 = i₁ + 2 from rfl,
          (length_filter_diffPosList_lt_wWord (D := D) hi2 A).1]
        omega
      exact hp2.symm (hg2 ▸ interpWord_wWord_eq_self_of_t_le A D hle_cnt hge)
    omega
  have hsub : encG D A j₁ - encG D A j₂ = (encG D A j₁ - w) + (w - encG D A j₂) := by
    ext p; simp [sub_add_sub_cancel]
  rw [TauCeti.hammingDist_eq_hammingNorm_sub, hsub, TauCeti.hammingNorm_add_of_disjoint hdisj,
    ← TauCeti.hammingDist_eq_hammingNorm_sub, ← TauCeti.hammingDist_eq_hammingNorm_sub]
  have hd_left : hammingDist (encG D A j₁) w = rOffset D A (i₁ + 1) - j₁ := by
    have hw_eq : w = interpWord (wWord D A i₁) w (hammingDist (wWord D A i₁) w) :=
      (interpWord_of_le_length _ _ le_rfl).symm
    rw [hg1]; conv_lhs => rhs; rw [hw_eq]
    rw [hammingDist_interpWord_interpWord _ _ (by omega) le_rfl]; omega
  have hd_right : hammingDist w (encG D A j₂) = j₂ - rOffset D A (i₁ + 1) := by
    rw [hg2, hammingDist_interpWord_left _ _ (by omega)]
  rw [hd_left, hd_right]; omega

/-- `claim:ABC` (`L599–L624`): in Case 3, when the decoder guesses `c_i` (`what = w_i`) yet
selects `jhat = jhat2`, parts A, B, and repaired C (`r_i - D ≤ jhat` and
`r_{i-1} + 2 Δ(c_{i-1}, c_i) + 2 D = r_i - D`) hold. -/
lemma decG_case3_wrongGuess_ABC {k n : ℕ} {C : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {A : Matrix (Fin k) (Fin n) (ZMod 2)} (hk : 1 ≤ k) (hG : C.IsGeneratorMatrix A)
    (hli : LinearIndependent (ZMod 2) A.row) (decC : (Fin n → ZMod 2) → Fin k → ZMod 2)
    (coins : Fin 3 → Bool) {i j : ℕ} (hi_pos : 1 ≤ i) (hi : i + 1 < 2 ^ k)
    (hlow : rOffset (codeMinDist C) A i ≤ j) (hhigh : j < rOffset (codeMinDist C) A (i + 1))
    {x : Fin (blockLen n (codeMinDist C)) → ZMod 2}
    (hfull : FullChunksCorrect (codeMinDist C) A decC coins j x)
    (hcase : let b1 := majBit (coins 0) (chunkS1 x)
      let b2 := majBit (coins 1) (chunkS2 x)
      let b3 := majBit (coins 2) (chunkS3 x)
      (b1 = 0 ∧ b2 = 0 ∧ b3 = 0) ∨ (b1 = 1 ∧ b2 = 1 ∧ b3 = 1))
    (hwhat : encC A (decC (chunkC1 x)) = grayCodeword A ⟨i, Nat.lt_of_succ_lt hi⟩)
    (hguess :
      let D := codeMinDist C
      let b1 := majBit (coins 0) (chunkS1 x)
      let vhat1 := decC (chunkC1 x)
      let ihat := ((brcEquiv k).symm vhat1).val
      let u2 := unaryDec (D - 1) (chunkS3Init x + Function.const (Fin (D - 1)) (b1 + 1))
      decG D A decC coins x =
        if h0 : ihat = 0 then 0
        else
          let vhat := brc k ⟨ihat - 1, by have := ((brcEquiv k).symm vhat1).isLt; omega⟩
          u2 + 2 * D + 2 * hammingDist (encC A vhat) (encC A vhat1) + computeR D A (ihat - 1)) :
    let D := codeMinDist C
    let jhat := decG D A decC coins x
    (rOffset D A (i - 1) ≤ jhat ∧ jhat < rOffset D A i) ∧
      j < rOffset D A i + D ∧
      (rOffset D A (i - 1) + 2 * hammingDist (grayCodeword A ⟨i - 1, by omega⟩)
        (grayCodeword A ⟨i, Nat.lt_of_succ_lt hi⟩) + 2 * D = rOffset D A i - D ∧
        rOffset D A i - D ≤ jhat) := by
  intro D jhat
  have hihat : ((brcEquiv k).symm (decC (chunkC1 x))).val = i :=
    congrArg Fin.val (brcEquiv_symm_eq_of_encC_eq hli (Nat.lt_of_succ_lt hi) hwhat)
  have hjN0 : j < blockLengthN D A := by
    rw [blockLengthN_def]; dsimp only [D] at *
    exact lt_of_lt_of_le hhigh (rOffset_mono D A (by omega))
  have hloc : locateBlock D A j = i := (locateBlock_unique hi hlow hhigh).symm
  obtain ⟨_, _, _, hj2_prop, _⟩ := decG_case3_bounds hk hG hli decC coins hjN0 hfull hcase
  have hj2 := hj2_prop (by omega) (by omega)
  have hj_lt_B : j < rOffset D A i + D := by
    rcases case3_subcases hk hG hli decC coins hjN0 hfull hcase with
      ⟨_, _, hj_ltD, _⟩ | ⟨hihat_eq, _, _, _, _, _, _⟩
    · dsimp only [D] at hloc hj_ltD ⊢; rwa [← hloc]
    · exfalso; dsimp only [D] at hihat hihat_eq hloc; omega
  have hA1 : rOffset D A (i - 1) ≤ jhat := by
    dsimp only [jhat, D] at hguess ⊢; rw [hguess]; simpa [hihat] using hj2.1
  have hA2 : jhat < rOffset D A i := by
    dsimp only [jhat, D] at hguess ⊢; rw [hguess]; simpa [hihat] using hj2.2.2.1
  have hC1 : rOffset D A (i - 1) + 2 * hammingDist (grayCodeword A ⟨i - 1, by omega⟩)
      (grayCodeword A ⟨i, Nat.lt_of_succ_lt hi⟩) + 2 * D = rOffset D A i - D := by
    simpa [hihat] using hj2.2.2.2.2.1
  have hC2 : rOffset D A i - D ≤ jhat := by
    dsimp only [jhat, D] at hguess ⊢; rw [hguess]; simpa [hihat] using hj2.2.1
  exact ⟨⟨hA1, hA2⟩, hj_lt_B, hC1, hC2⟩

/-- `lem:alg-case3-dist` (`L563–L637`), generalized to arbitrary `j ∈ [r_i, r_{i+1})`: under
`FullChunksCorrect`, either `decG` remains in `[r_i, r_{i+1})` or (when Case 3 holds near a block
boundary) it lands in an adjacent block within distance `2 D(C)`, and in every case
`hammingDist (encG D A j) (encG D A jhat) = |j - jhat|`. -/
theorem decG_case3_dist {k n : ℕ} {C : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {A : Matrix (Fin k) (Fin n) (ZMod 2)} (hk : 1 ≤ k) (hG : C.IsGeneratorMatrix A)
    (hli : LinearIndependent (ZMod 2) A.row) (decC : (Fin n → ZMod 2) → Fin k → ZMod 2)
    (coins : Fin 3 → Bool) {i j : ℕ} (hi : i + 1 < 2 ^ k)
    (hlow : rOffset (codeMinDist C) A i ≤ j) (hhigh : j < rOffset (codeMinDist C) A (i + 1))
    {x : Fin (blockLen n (codeMinDist C)) → ZMod 2}
    (hfull : FullChunksCorrect (codeMinDist C) A decC coins j x) :
    let D := codeMinDist C
    let jhat := decG D A decC coins x
    (rOffset D A i ≤ jhat ∧ jhat < rOffset D A (i + 1) ∧
      hammingDist (encG D A j) (encG D A jhat) = ((j : ℤ) - (jhat : ℤ)).natAbs) ∨
    (((1 ≤ i ∧ rOffset D A (i - 1) ≤ jhat ∧ jhat < rOffset D A i) ∨
      (i + 2 < 2 ^ k ∧ rOffset D A (i + 1) ≤ jhat ∧ jhat < rOffset D A (i + 2))) ∧
      ((j : ℤ) - (jhat : ℤ)).natAbs ≤ 2 * D ∧
      hammingDist (encG D A j) (encG D A jhat) = ((j : ℤ) - (jhat : ℤ)).natAbs) := by
  intro D jhat
  have hjN : j < blockLengthN D A := by
    rw [blockLengthN_def]; dsimp only [D] at *
    exact lt_of_lt_of_le hhigh (rOffset_mono D A (by omega))
  have hloc : locateBlock (codeMinDist C) A j = i := (locateBlock_unique hi hlow hhigh).symm
  obtain ⟨hb_cases, _, _, _⟩ :=
    decoder_cases_of_fullChunksCorrect hk hG hli decC coins hjN hfull
  rcases hb_cases with h1 | h2 | h3
  · obtain ⟨h1_lo, h1_hi, _⟩ := decG_case1_mem_block hk hG hli decC coins hjN hfull h1
    have hlo : rOffset D A i ≤ jhat := by
      have hlo_raw : rOffset D A (locateBlock D A j) ≤ jhat := by
        dsimp only [D, jhat] at h1_lo ⊢; omega
      dsimp only [D] at hlo_raw ⊢; rwa [hloc] at hlo_raw
    have hhi : jhat < rOffset D A (i + 1) := by
      dsimp only [D, jhat] at h1_hi ⊢; rwa [hloc] at h1_hi
    exact Or.inl ⟨hlo, hhi, hammingDist_encG_eq_natAbs_of_mem_block D A hi hlow hhigh hlo hhi⟩
  · obtain ⟨h2_lo, _, h2_hi, _⟩ := decG_case2_mem_block hk hG hli decC coins hjN hfull h2
    have hlo : rOffset D A i ≤ jhat := by
      dsimp only [D, jhat] at h2_lo ⊢; rwa [hloc] at h2_lo
    have hhi : jhat < rOffset D A (i + 1) := by
      dsimp only [D, jhat] at h2_hi ⊢; rwa [hloc] at h2_hi
    exact Or.inl ⟨hlo, hhi, hammingDist_encG_eq_natAbs_of_mem_block D A hi hlow hhigh hlo hhi⟩
  · obtain ⟨_, _, hj1_prop, hj2_prop, hdec_eq⟩ :=
      decG_case3_bounds hk hG hli decC coins hjN hfull h3
    set b1 := majBit (coins 0) (chunkS1 x)
    set vhat1 := decC (chunkC1 x)
    set ihat := ((brcEquiv k).symm vhat1).val
    set u1 := unaryDec D (chunkS1 x + Function.const (Fin D) b1)
    set u2 := unaryDec (D - 1) (chunkS3Init x + Function.const (Fin (D - 1)) (b1 + 1))
    set jhat1 := u1 + computeR D A ihat
    set jhat2 := if h0 : ihat = 0 then 0 else
      let vhat := brc k ⟨ihat - 1, by have := ((brcEquiv k).symm vhat1).isLt; omega⟩
      u2 + 2 * D + 2 * hammingDist (encC A vhat) (encC A vhat1) + computeR D A (ihat - 1)
    rcases case3_subcases hk hG hli decC coins hjN hfull h3 with
      ⟨hihat_eq, hv_i, _, _⟩ | ⟨hihat_eq, _, _, hnot_low_lt, _, _, _⟩
    · rw [hloc] at hihat_eq
      have hihat_val : ihat = i := hihat_eq
      have hj1 := hj1_prop (by rw [hihat_val]; exact hi)
      rw [hihat_val] at hj1
      by_cases h_guess1 : i = 0 ∨ hammingDist x (encG D A jhat1) ≤ hammingDist x (encG D A jhat2)
      · have hjeq : jhat = jhat1 := by
          dsimp only [jhat]; rw [hdec_eq]
          change (if ihat = 0 then jhat1 else if ihat = 2 ^ k - 1 then jhat2
            else if hammingDist x (encG D A jhat1) ≤ hammingDist x (encG D A jhat2) then jhat1
            else jhat2) = jhat1
          rw [hihat_val]
          rcases h_guess1 with rfl | hcmp
          · simp
          · by_cases h0 : i = 0
            · simp [h0]
            · simp [h0, show i ≠ 2 ^ k - 1 by omega, hcmp]
        have hlo' : rOffset D A i ≤ jhat := by rw [hjeq]; exact hj1.1
        have hhi' : jhat < rOffset D A (i + 1) := by rw [hjeq]; exact hj1.2.2.1
        exact Or.inl
          ⟨hlo', hhi', hammingDist_encG_eq_natAbs_of_mem_block D A hi hlow hhigh hlo' hhi'⟩
      · push Not at h_guess1
        have hi_pos : 1 ≤ i := by omega
        have hjeq : jhat = jhat2 := by
          dsimp only [jhat]; rw [hdec_eq]
          change (if ihat = 0 then jhat1 else if ihat = 2 ^ k - 1 then jhat2
            else if hammingDist x (encG D A jhat1) ≤ hammingDist x (encG D A jhat2) then jhat1
            else jhat2) = jhat2
          rw [hihat_val, ite_eq_right (by omega : i ≠ 0), ite_eq_right (by omega : i ≠ 2 ^ k - 1),
            ite_eq_right (not_le_of_gt h_guess1.2)]
        have hv_i' : encC A (decC (chunkC1 x)) = grayCodeword A ⟨i, Nat.lt_of_succ_lt hi⟩ := by
          have hterm : ∀ m (hm : m < 2 ^ k), m = i →
              encC A (decC (chunkC1 x)) = grayCodeword A ⟨m, hm⟩ →
              encC A (decC (chunkC1 x)) = grayCodeword A ⟨i, Nat.lt_of_succ_lt hi⟩ := by
            rintro _ _ rfl h; exact h
          exact hterm _ _ hloc hv_i
        obtain ⟨⟨hA1, hA2⟩, hB, _, hC2⟩ :=
          decG_case3_wrongGuess_ABC hk hG hli decC coins hi_pos hi hlow hhigh hfull h3 hv_i' hjeq
        have hdist : hammingDist (encG D A j) (encG D A jhat) = ((j : ℤ) - (jhat : ℤ)).natAbs := by
          have hi_sub : (i - 1) + 1 = i := by omega
          have hi_sub2 : (i - 1) + 2 = i + 1 := by omega
          have heq := hammingDist_encG_across_boundary (D := D) (i₁ := i - 1) (j₁ := jhat)
            (j₂ := j) A (by rw [hi_sub]; exact Nat.lt_of_succ_lt hi) (by rw [hi_sub2]; exact hi)
            (by rw [hi_sub]; exact hC2) (by rw [hi_sub]; exact hA2)
            (by rw [hi_sub]; exact hlow) (by rw [hi_sub]; exact hB)
          rw [hammingDist_comm, heq, ← neg_sub (j : ℤ) jhat, Int.natAbs_neg]
        have hj_lt_jhat2D : j < jhat + 2 * D := by
          have hjh_ge : rOffset (codeMinDist C) A i ≤ jhat + codeMinDist C :=
            Nat.sub_le_iff_le_add.mp hC2
          have h1 : j < jhat + codeMinDist C + codeMinDist C :=
            lt_of_lt_of_le hB (Nat.add_le_add_right hjh_ge (codeMinDist C))
          dsimp only [D]; omega
        have hjh_lt_j : jhat < j := lt_of_lt_of_le hA2 hlow
        have h_bnd : ((j : ℤ) - (jhat : ℤ)).natAbs ≤ 2 * D := by
          rw [← Int.ofNat_sub hjh_lt_j.le, Int.natAbs_natCast]
          exact Nat.sub_le_of_le_add (Nat.add_comm jhat (2 * D) ▸ hj_lt_jhat2D.le)
        exact Or.inr ⟨Or.inl ⟨hi_pos, hA1, hA2⟩, h_bnd, hdist⟩
    · rw [hloc] at hihat_eq hnot_low_lt
      have hihat_val : ihat = i + 1 := hihat_eq
      obtain ⟨hj2_lo, _, hj2_hi, _⟩ :=
        hj2_prop (by rw [hihat_eq]; omega) (by rw [hihat_eq]; exact hi)
      rw [hihat_eq] at hj2_lo hj2_hi
      have hnot_low : rOffset D A (i + 1) - D ≤ j := hnot_low_lt.le
      by_cases h_guess2 :
          i + 1 = 2 ^ k - 1 ∨ hammingDist x (encG D A jhat2) < hammingDist x (encG D A jhat1)
      · have hjeq : jhat = jhat2 := by
          dsimp only [jhat]; rw [hdec_eq]
          change (if ihat = 0 then jhat1 else if ihat = 2 ^ k - 1 then jhat2
            else if hammingDist x (encG D A jhat1) ≤ hammingDist x (encG D A jhat2) then jhat1
            else jhat2) = jhat2
          rw [hihat_val, ite_eq_right (by omega : i + 1 ≠ 0)]
          rcases h_guess2 with htop | hcmp
          · rw [ite_eq_left htop]
          · by_cases htop : i + 1 = 2 ^ k - 1
            · rw [ite_eq_left htop]
            · rw [ite_eq_right htop, ite_eq_right (not_le_of_gt hcmp)]
        have hlo' : rOffset D A i ≤ jhat := by
          rw [hjeq]; simpa [show i + 1 - 1 = i by omega] using hj2_lo
        have hhi' : jhat < rOffset D A (i + 1) := by rw [hjeq]; exact hj2_hi
        exact Or.inl
          ⟨hlo', hhi', hammingDist_encG_eq_natAbs_of_mem_block D A hi hlow hhigh hlo' hhi'⟩
      · push Not at h_guess2
        have hi2 : i + 2 < 2 ^ k := by omega
        have hj1 := hj1_prop (by rw [hihat_val]; exact hi2)
        rw [hihat_val] at hj1
        have hjeq : jhat = jhat1 := by
          dsimp only [jhat]; rw [hdec_eq]
          change (if ihat = 0 then jhat1 else if ihat = 2 ^ k - 1 then jhat2
            else if hammingDist x (encG D A jhat1) ≤ hammingDist x (encG D A jhat2) then jhat1
            else jhat2) = jhat1
          rw [hihat_val, ite_eq_right (by omega : i + 1 ≠ 0), ite_eq_right h_guess2.1,
            ite_eq_left h_guess2.2]
        have hlo1 : rOffset D A (i + 1) ≤ jhat := by rw [hjeq]; exact hj1.1
        have hjhat_lt_D : jhat < rOffset D A (i + 1) + D := by rw [hjeq]; exact hj1.2.1
        have hhi1 : jhat < rOffset D A (i + 2) := by rw [hjeq]; exact hj1.2.2.1
        have hdist : hammingDist (encG D A j) (encG D A jhat) = ((j : ℤ) - (jhat : ℤ)).natAbs :=
          hammingDist_encG_across_boundary A hi hi2 hnot_low hhigh hlo1 hjhat_lt_D
        exact Or.inr ⟨Or.inr ⟨hi2, hlo1, hhi1⟩,
          by dsimp only [D] at hnot_low hhigh hlo1 hjhat_lt_D ⊢; omega, hdist⟩

/-- Global distance identity for `decG`: whenever all full chunks are decoded correctly at any
`j < blockLengthN D A`, `hammingDist (encG D A j) (encG D A (decG D A decC coins x))` equals
`|j - decG D A decC coins x|`. -/
theorem hammingDist_encG_decG_eq_natAbs {k n : ℕ} {C : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {A : Matrix (Fin k) (Fin n) (ZMod 2)} (hk : 1 ≤ k) (hG : C.IsGeneratorMatrix A)
    (hli : LinearIndependent (ZMod 2) A.row) (decC : (Fin n → ZMod 2) → Fin k → ZMod 2)
    (coins : Fin 3 → Bool) {j : ℕ} (hj : j < blockLengthN (codeMinDist C) A)
    {x : Fin (blockLen n (codeMinDist C)) → ZMod 2}
    (hfull : FullChunksCorrect (codeMinDist C) A decC coins j x) :
    let D := codeMinDist C
    let jhat := decG D A decC coins x
    hammingDist (encG D A j) (encG D A jhat) = ((j : ℤ) - (jhat : ℤ)).natAbs := by
  intro D jhat
  obtain ⟨hi, hlow, hhigh⟩ := locateBlock_spec hk hj
  rcases decG_case3_dist hk hG hli decC coins hi hlow hhigh hfull with
    ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact h

end Papers.arxiv_2401_15291
