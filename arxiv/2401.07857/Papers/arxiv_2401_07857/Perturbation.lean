module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Borobia, Roberto Canogar, "A
   simplification of the C-realizability criterion for the Nonnegative Inverse Eigenvalue
   Problem for integers", arXiv:2401.07857 (v1), https://arxiv.org/abs/2401.07857v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07857.MoveLaws

/-!
# Entry-Perturbation Validity Lemmas and Trajectory Lifting

Section 6 perturbation lemmas preserving validity of moves of types 1–3 when decreasing a positive
entry and/or increasing a negative entry, together with move-update action commutation and
multi-step `ValidMoveSeq1To3` lifting lemmas (including the Case 6A double-dominant tie
propagation) from Borobia and Canogar (`arXiv:2401.07857v1`).

## Main declarations

* `Papers.arxiv_2401_07857.IntTupleState.isDominantPos_of_sizes_eq_abs_le`,
  `Papers.arxiv_2401_07857.IntTupleState.IsDominantPos.of_eq_of_sameTuple`,
  `Papers.arxiv_2401_07857.IntTupleState.IsDominantPos.setEntry_of_not_sameTuple`
* `Papers.arxiv_2401_07857.StateMove.isValid_of_decrease_pos_increase_neg`,
  `Papers.arxiv_2401_07857.StateMove.isValid_of_decrease_pos_increase_neg_inZnp`,
  `Papers.arxiv_2401_07857.StateMove.isValid_of_decrease_pos`,
  `Papers.arxiv_2401_07857.StateMove.isValid_of_increase_neg`
* `Papers.arxiv_2401_07857.StateMove.apply_setEntry_add`,
  `Papers.arxiv_2401_07857.StateMove.apply_setEntry_pair_add`
* `Papers.arxiv_2401_07857.validMoveSeq1To3_of_sub_one_add_one`,
  `Papers.arxiv_2401_07857.validMoveSeq1To3_of_sub_one`,
  `Papers.arxiv_2401_07857.validMoveSeq1To3_of_add_one`
* `Papers.arxiv_2401_07857.exists_type1_merge_of_validMoveSeq1To3`,
  `Papers.arxiv_2401_07857.untouched_tuple_of_double_dominant_tie`,
  `Papers.arxiv_2401_07857.validMoveSeq1To3_of_double_dominant_tie`

## Source correspondence

* Section 6 (, Lemma 25 ,
  Corollary 26 , Corollary 27 ):
  `StateMove.isValid_of_decrease_pos_increase_neg`,
  `StateMove.isValid_of_decrease_pos_increase_neg_inZnp`,
  `StateMove.isValid_of_decrease_pos`, `StateMove.isValid_of_increase_neg`.
* Section 7 (, Cases 4A, 4B, 5, 6A, and 6B.II trajectory lifting):
  `StateMove.apply_setEntry_add`, `validMoveSeq1To3_of_sub_one_add_one`,
  `validMoveSeq1To3_of_sub_one`, `validMoveSeq1To3_of_add_one`,
  `exists_type1_merge_of_validMoveSeq1To3`, `untouched_tuple_of_double_dominant_tie`,
  `validMoveSeq1To3_of_double_dominant_tie`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_07857

/-! ### 1. Dominance Preservation Helpers -/

namespace IntTupleState

/-- If `Φ` and `Φ'` have the same tuple-size profile, `|Φ'.entry k| ≤ |Φ.entry k|` for every
in-bounds position `k`, and `Φ'.entry i = Φ.entry i`, then dominance of `i` in `Φ` transfers to
`Φ'`. -/
theorem isDominantPos_of_sizes_eq_abs_le {Φ Φ' : IntTupleState} {i : ℕ}
    (hsz : Φ.sizes = Φ'.sizes) (habs : ∀ k < Φ.totalLen, |Φ'.entry k| ≤ |Φ.entry k|)
    (hi_eq : Φ'.entry i = Φ.entry i) (hi_dom : Φ.IsDominantPos i) : Φ'.IsDominantPos i := by
  have htot : Φ'.totalLen = Φ.totalLen := by
    rw [← sizes_sum, ← sizes_sum, hsz]
  rw [isDominantPos_iff]
  refine ⟨htot ▸ hi_dom.lt, fun x hx' ↦ ?_⟩
  have hx : Φ.SameTuple i x := (sameTuple_of_sizes_eq hsz i x).mpr hx'
  rw [hi_eq]; exact (habs x hx.right_lt).trans (hi_dom.abs_le hx)

/-- If `i` is dominant in `Φ`, `j` lies in the same tuple as `i`, and `Φ.entry i = Φ.entry j`,
then `j` is also dominant in `Φ`. -/
theorem IsDominantPos.of_eq_of_sameTuple {Φ : IntTupleState} {i j : ℕ}
    (hi : Φ.IsDominantPos i) (hst : Φ.SameTuple i j) (heq : Φ.entry i = Φ.entry j) :
    Φ.IsDominantPos j := by
  rw [isDominantPos_iff]
  exact ⟨hst.right_lt, fun x hx ↦ heq ▸ hi.abs_le (hst.trans hx)⟩

/-- Updating an entry outside `i`'s component tuple preserves dominance of `i`. -/
theorem IsDominantPos.setEntry_of_not_sameTuple {Φ : IntTupleState} {i k : ℕ}
    (hi : Φ.IsDominantPos i) (hnot : ¬ Φ.SameTuple i k) (v : ℤ) :
    (Φ.setEntry k v).IsDominantPos i := by
  have hik : i ≠ k := fun h ↦ hnot (h ▸ sameTuple_self_iff.mpr hi.lt)
  rw [isDominantPos_iff]
  refine ⟨by simpa using hi.lt, fun x hx' ↦ ?_⟩
  have hx : Φ.SameTuple i x := (sameTuple_setEntry Φ k v i x).mp hx'
  have hxk : x ≠ k := fun h ↦ hnot (h ▸ hx)
  rw [entry_setEntry_of_ne _ _ hxk, entry_setEntry_of_ne _ _ hik]
  exact hi.abs_le hx

end IntTupleState

/-! ### 2. Section 6: Entry-Perturbation Validity Lemmas (Lemma 25, Corollaries 26 & 27) -/

namespace StateMove

/-- **Lemma 25.** Decreasing a positive entry `a`
(`0 ≤ Φ'.entry a < Φ.entry a`) and increasing a negative entry `b` (`Φ.entry b < Φ'.entry b ≤ 0`)
while preserving tuple partition `sizes` and all other in-bounds entries preserves the validity of
any move `M` of types 1–3 that leaves entry `a` unchanged (`(M.apply Φ).entry a = Φ.entry a`). -/
theorem isValid_of_decrease_pos_increase_neg {M : StateMove} {Φ Φ' : IntTupleState} {a b : ℕ}
    (hsz : Φ.sizes = Φ'.sizes) (ha0 : 0 ≤ Φ'.entry a) (ha : Φ'.entry a < Φ.entry a)
    (hb : Φ.entry b < Φ'.entry b) (hb0 : Φ'.entry b ≤ 0)
    (hrest : ∀ k < Φ.totalLen, k ≠ a → k ≠ b → Φ'.entry k = Φ.entry k)
    (hM13 : M.isType1To3) (hMV : M.IsValid Φ) (ha_inv : (M.apply Φ).entry a = Φ.entry a) :
    M.IsValid Φ' := by
  have habs_le (k : ℕ) (hk : k < Φ.totalLen) : |Φ'.entry k| ≤ |Φ.entry k| := by
    by_cases hka : k = a
    · subst hka; rw [abs_of_nonneg ha0, abs_of_pos (by omega)]; omega
    · by_cases hkb : k = b
      · subst hkb; rw [abs_of_nonpos hb0, abs_of_neg (by omega)]; omega
      · rw [hrest k hk hka hkb]
  have hdom {i : ℕ} (hia : i ≠ a) (hi_dom : Φ.IsDominantPos i) : Φ'.IsDominantPos i :=
    IntTupleState.isDominantPos_of_sizes_eq_abs_le hsz habs_le
      (hrest i hi_dom.lt hia fun h ↦ by subst h; have := hi_dom.nonneg; omega) hi_dom
  cases M with
  | type1 d =>
    rw [isValid_type1_iff, ← IntTupleState.sizes_length, ← hsz, IntTupleState.sizes_length]
    exact hMV
  | type2 i =>
    exact hdom (fun h ↦ by subst h; rw [entry_apply_type2_self hMV.lt] at ha_inv; omega) hMV
  | type3 i j =>
    rcases hMV with ⟨hij, hst_ij, hi_dom, hj0⟩
    have hja : j ≠ a := fun h ↦ by subst h; omega
    have hia : i ≠ a := fun h ↦ by
      subst h; rw [entry_apply_type3 hst_ij.left_lt hst_ij.right_lt hij] at ha_inv
      simp only [↓reduceIte] at ha_inv; omega
    refine ⟨hij, (IntTupleState.sameTuple_of_sizes_eq hsz i j).mp hst_ij, hdom hia hi_dom, ?_⟩
    by_cases hjb : j = b
    · exact hjb ▸ hb0
    · rw [hrest j hst_ij.right_lt hja hjb]; exact hj0
  | type4 _ _ | type5 _ _ | type6 _ _ => exact absurd hM13 id

/-- Explicit $\mathbb{Z}^{n, d}$ formulation of Lemma 25 (`isValid_of_decrease_pos_increase_neg`).
-/
theorem isValid_of_decrease_pos_increase_neg_inZnp {M : StateMove} {Φ Φ' : IntTupleState}
    {n d a b : ℕ} (hΦ : Φ.InZnp n d) (hsz : Φ.sizes = Φ'.sizes)
    (ha0 : 0 ≤ Φ'.entry a) (ha : Φ'.entry a < Φ.entry a)
    (hb : Φ.entry b < Φ'.entry b) (hb0 : Φ'.entry b ≤ 0)
    (hrest : ∀ k < n, k ≠ a → k ≠ b → Φ'.entry k = Φ.entry k)
    (hM13 : M.isType1To3) (hMV : M.IsValid Φ) (ha_inv : (M.apply Φ).entry a = Φ.entry a) :
    Φ'.InZnp n d ∧ M.IsValid Φ' :=
  ⟨(IntTupleState.inZnp_of_sizes_eq hsz).mp hΦ,
    isValid_of_decrease_pos_increase_neg hsz ha0 ha hb hb0
      (fun k hk ↦ hrest k (hΦ.totalLen_eq ▸ hk)) hM13 hMV ha_inv⟩

/-- **Corollary 26.** Decreasing a single positive entry `a`
(`0 ≤ Φ'.entry a < Φ.entry a`) while preserving tuple partition `sizes` and all other in-bounds
entries preserves the validity of any move `M` of types 1–3 with `(M.apply Φ).entry a = Φ.entry a`.
-/
theorem isValid_of_decrease_pos {M : StateMove} {Φ Φ' : IntTupleState} {a : ℕ}
    (hsz : Φ.sizes = Φ'.sizes) (ha0 : 0 ≤ Φ'.entry a) (ha : Φ'.entry a < Φ.entry a)
    (hrest : ∀ k < Φ.totalLen, k ≠ a → Φ'.entry k = Φ.entry k)
    (hM13 : M.isType1To3) (hMV : M.IsValid Φ) (ha_inv : (M.apply Φ).entry a = Φ.entry a) :
    M.IsValid Φ' := by
  have habs_le (k : ℕ) (hk : k < Φ.totalLen) : |Φ'.entry k| ≤ |Φ.entry k| := by
    by_cases hka : k = a
    · subst hka; rw [abs_of_nonneg ha0, abs_of_pos (by omega)]; omega
    · rw [hrest k hk hka]
  have hdom {i : ℕ} (hia : i ≠ a) (hi_dom : Φ.IsDominantPos i) : Φ'.IsDominantPos i :=
    IntTupleState.isDominantPos_of_sizes_eq_abs_le hsz habs_le (hrest i hi_dom.lt hia) hi_dom
  cases M with
  | type1 d =>
    rw [isValid_type1_iff, ← IntTupleState.sizes_length, ← hsz, IntTupleState.sizes_length]
    exact hMV
  | type2 i =>
    exact hdom (fun h ↦ by subst h; rw [entry_apply_type2_self hMV.lt] at ha_inv; omega) hMV
  | type3 i j =>
    rcases hMV with ⟨hij, hst_ij, hi_dom, hj0⟩
    have hja : j ≠ a := fun h ↦ by subst h; omega
    have hia : i ≠ a := fun h ↦ by
      subst h; rw [entry_apply_type3 hst_ij.left_lt hst_ij.right_lt hij] at ha_inv
      simp only [↓reduceIte] at ha_inv; omega
    exact ⟨hij, (IntTupleState.sameTuple_of_sizes_eq hsz i j).mp hst_ij,
      hdom hia hi_dom, by rw [hrest j hst_ij.right_lt hja]; exact hj0⟩
  | type4 _ _ | type5 _ _ | type6 _ _ => exact absurd hM13 id

/-- **Corollary 27.** Increasing a single negative entry `b`
(`Φ.entry b < Φ'.entry b ≤ 0`) while preserving tuple partition `sizes` and all other in-bounds
entries preserves the validity of any move `M` of types 1–3. -/
theorem isValid_of_increase_neg {M : StateMove} {Φ Φ' : IntTupleState} {b : ℕ}
    (hsz : Φ.sizes = Φ'.sizes) (hb : Φ.entry b < Φ'.entry b) (hb0 : Φ'.entry b ≤ 0)
    (hrest : ∀ k < Φ.totalLen, k ≠ b → Φ'.entry k = Φ.entry k)
    (hM13 : M.isType1To3) (hMV : M.IsValid Φ) :
    M.IsValid Φ' := by
  have habs_le (k : ℕ) (hk : k < Φ.totalLen) : |Φ'.entry k| ≤ |Φ.entry k| := by
    by_cases hkb : k = b
    · subst hkb; rw [abs_of_nonpos hb0, abs_of_neg (by omega)]; omega
    · rw [hrest k hk hkb]
  have hdom {i : ℕ} (hi_dom : Φ.IsDominantPos i) : Φ'.IsDominantPos i :=
    IntTupleState.isDominantPos_of_sizes_eq_abs_le hsz habs_le
      (hrest i hi_dom.lt fun h ↦ by subst h; have := hi_dom.nonneg; omega) hi_dom
  cases M with
  | type1 d =>
    rw [isValid_type1_iff, ← IntTupleState.sizes_length, ← hsz, IntTupleState.sizes_length]
    exact hMV
  | type2 i => exact hdom hMV
  | type3 i j =>
    rcases hMV with ⟨hij, hst_ij, hi_dom, hj0⟩
    refine ⟨hij, (IntTupleState.sameTuple_of_sizes_eq hsz i j).mp hst_ij, hdom hi_dom, ?_⟩
    by_cases hjb : j = b
    · exact hjb ▸ hb0
    · rw [hrest j hst_ij.right_lt hjb]; exact hj0
  | type4 _ _ | type5 _ _ | type6 _ _ => exact absurd hM13 id

/-! ### 3. Action Commutation with Constant Entry Shifts -/

private def moveDelta : StateMove → ℕ → ℤ
  | type1 _, _ => 0
  | type2 i, k => if k = i then 1 else 0
  | type3 i j, k | type4 i j, k => if k = i then 1 else if k = j then -1 else 0
  | type5 i j, k | type6 i j, k => if k = i then 1 else if k = j then 1 else 0

private theorem entry_apply_eq_add_moveDelta {M : StateMove} {Φ : IntTupleState}
    (hadm : M.IsAdmissible Φ) {k : ℕ} (_hk : k < Φ.totalLen) :
    (M.apply Φ).entry k = Φ.entry k + moveDelta M k := by
  have h3 {i j : ℕ} (hi : i < Φ.totalLen) (hj : j < Φ.totalLen) (hij : i ≠ j) :
      ((type3 i j).apply Φ).entry k =
        Φ.entry k + (if k = i then 1 else if k = j then -1 else 0) := by
    rw [entry_apply_type3 hi hj hij]
    by_cases hki : k = i
    · subst hki; simp
    · by_cases hkj : k = j
      · subst hkj; simp [hki]; omega
      · simp [hki, hkj]
  have h5 {i j : ℕ} (hi : i < Φ.totalLen) (hj : j < Φ.totalLen) (hij : i ≠ j) :
      ((type5 i j).apply Φ).entry k =
        Φ.entry k + (if k = i then 1 else if k = j then 1 else 0) := by
    rw [entry_apply_type5 hi hj hij]
    by_cases hki : k = i
    · subst hki; simp
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
      · simp [hki, hkj]
  cases M with
  | type1 d => simp [moveDelta]
  | type2 i =>
    rw [isAdmissible_type2_iff] at hadm; rw [entry_apply_type2, moveDelta]
    by_cases hki : k = i <;> simp [hki, hadm]
  | type3 i j => exact h3 hadm.1 hadm.2.1 hadm.2.2
  | type4 i j => exact h3 hadm.1 hadm.2.1 hadm.2.2
  | type5 i j => exact h5 hadm.1 hadm.2.1 hadm.2.2
  | type6 i j => exact h5 hadm.1 hadm.2.1 hadm.2.2

/-- Action commutation of an admissible move `M` with an additive shift `δ` at position `k`:
applying `M` after shifting entry `k` by `δ` coincides with shifting entry `k` of `M.apply Φ` by
`δ`. -/
theorem apply_setEntry_add {M : StateMove} {Φ : IntTupleState} (k : ℕ) (δ : ℤ)
    (hadm : M.IsAdmissible Φ) :
    M.apply (Φ.setEntry k (Φ.entry k + δ)) =
      (M.apply Φ).setEntry k ((M.apply Φ).entry k + δ) := by
  by_cases hk : k < Φ.totalLen
  · have hadm' : M.IsAdmissible (Φ.setEntry k (Φ.entry k + δ)) :=
      (isAdmissible_of_sizes_eq (IntTupleState.sizes_setEntry _ _ _)).mpr hadm
    apply IntTupleState.ext_sizes_entry
    · by_cases ht1 : M.isType1
      · cases M with
        | type1 d =>
          rw [sizes_apply_type1, IntTupleState.sizes_setEntry, IntTupleState.sizes_setEntry,
            sizes_apply_type1]
        | _ => exact absurd ht1 id
      · rw [sizes_apply_of_not_isType1 ht1, IntTupleState.sizes_setEntry,
          IntTupleState.sizes_setEntry, sizes_apply_of_not_isType1 ht1]
    · intro r hr; have hr0 : r < Φ.totalLen := by simpa using hr
      rw [entry_apply_eq_add_moveDelta hadm' (by simpa using hr0)]
      by_cases hrk : r = k
      · subst hrk
        rw [IntTupleState.entry_setEntry_self hk,
          IntTupleState.entry_setEntry_self (by simpa using hk),
          entry_apply_eq_add_moveDelta hadm hk]; omega
      · rw [IntTupleState.entry_setEntry_of_ne _ _ hrk,
          IntTupleState.entry_setEntry_of_ne _ _ hrk, entry_apply_eq_add_moveDelta hadm hr0]
  · rw [IntTupleState.setEntry_of_le (by omega), IntTupleState.setEntry_of_le (by simp; omega)]

/-- Two-position action commutation of an admissible move `M` with additive shifts `δ₁`, `δ₂` at
distinct positions `a ≠ b`. -/
theorem apply_setEntry_pair_add {M : StateMove} {Φ : IntTupleState} {a b : ℕ} (hab : a ≠ b)
    (δ₁ δ₂ : ℤ) (hadm : M.IsAdmissible Φ) :
    M.apply ((Φ.setEntry a (Φ.entry a + δ₁)).setEntry b (Φ.entry b + δ₂)) =
      ((M.apply Φ).setEntry a ((M.apply Φ).entry a + δ₁)).setEntry b
        ((M.apply Φ).entry b + δ₂) := by
  have hadm_a : M.IsAdmissible (Φ.setEntry a (Φ.entry a + δ₁)) :=
    (isAdmissible_of_sizes_eq (IntTupleState.sizes_setEntry _ _ _)).mpr hadm
  have h1 := apply_setEntry_add (Φ := Φ.setEntry a (Φ.entry a + δ₁)) b δ₂ hadm_a
  rw [IntTupleState.entry_setEntry_of_ne _ _ hab.symm] at h1
  rw [h1, apply_setEntry_add a δ₁ hadm, IntTupleState.entry_setEntry_of_ne _ _ hab.symm]

end StateMove

/-! ### 4. Multi-Step Sequence Propagation (Cases 4A, 4B, 5, and 6B.II) -/

private theorem lt_totalLen_of_entry_ne_zero {Φ : IntTupleState} {k : ℕ} (h : Φ.entry k ≠ 0) :
    k < Φ.totalLen := by
  by_contra hk; exact h (IntTupleState.entry_eq_zero_of_le (Nat.le_of_not_lt hk))

/-- Sequence propagation for decreasing a positive entry `a` by `1` and increasing a negative entry
`b` by `1` (Section 7, Case 4B): if `ValidMoveSeq1To3 Φ ms Ψ` starts with `1 ≤ Φ.entry a` and
`Φ.entry b ≤ -1` and keeps entry `a` constant along all prefixes of `ms`, then `ms` remains valid
from `(Φ.setEntry a (Φ.entry a - 1)).setEntry b (Φ.entry b + 1)` to
`(Ψ.setEntry a (Ψ.entry a - 1)).setEntry b (Ψ.entry b + 1)`. -/
theorem validMoveSeq1To3_of_sub_one_add_one {Φ Ψ : IntTupleState} {ms : List StateMove} {a b : ℕ}
    (hms : ValidMoveSeq1To3 Φ ms Ψ) (ha1 : 1 ≤ Φ.entry a) (hb1 : Φ.entry b ≤ -1)
    (ha_const : ∀ pfx sfx, ms = pfx ++ sfx → (applyMoves pfx Φ).entry a = Φ.entry a) :
    ValidMoveSeq1To3 ((Φ.setEntry a (Φ.entry a - 1)).setEntry b (Φ.entry b + 1)) ms
      ((Ψ.setEntry a (Ψ.entry a - 1)).setEntry b (Ψ.entry b + 1)) := by
  have hab : a ≠ b := fun h ↦ by subst h; omega
  induction ms generalizing Φ with
  | nil => cases hms; rfl
  | cons M ms ih =>
    rcases hms with ⟨hM13, hMV, hms_tail⟩
    have ha : a < Φ.totalLen := lt_totalLen_of_entry_ne_zero (by omega)
    have hb : b < Φ.totalLen := lt_totalLen_of_entry_ne_zero (by omega)
    have ha_step : (M.apply Φ).entry a = Φ.entry a := by simpa using ha_const [M] ms rfl
    set Φ' := (Φ.setEntry a (Φ.entry a - 1)).setEntry b (Φ.entry b + 1)
    have ha_ent : Φ'.entry a = Φ.entry a - 1 := by
      dsimp [Φ']
      rw [IntTupleState.entry_setEntry_of_ne _ _ hab, IntTupleState.entry_setEntry_self ha]
    have hb_ent : Φ'.entry b = Φ.entry b + 1 :=
      IntTupleState.entry_setEntry_self (by simpa [Φ'] using hb) _
    have hMV' : M.IsValid Φ' := by
      refine StateMove.isValid_of_decrease_pos_increase_neg (a := a) (b := b)
        (by simp [Φ']) (by omega) (by omega) (by omega) (by omega)
        (fun k _ hka hkb ↦ ?_) hM13 hMV ha_step
      dsimp [Φ']
      rw [IntTupleState.entry_setEntry_of_ne _ _ hkb, IntTupleState.entry_setEntry_of_ne _ _ hka]
    have hstep_eq : M.apply Φ' =
        ((M.apply Φ).setEntry a ((M.apply Φ).entry a - 1)).setEntry b
          ((M.apply Φ).entry b + 1) := by
      simpa [Φ', sub_eq_add_neg] using StateMove.apply_setEntry_pair_add hab (-1) 1 hMV.isAdmissible
    have hb_next : (M.apply Φ).entry b ≤ -1 := by
      have := StateMove.apply_entry_le_of_neg (x := b) hM13.isType1236 hMV (by omega); omega
    have ha_const_tail (pfx sfx : List StateMove) (hE : ms = pfx ++ sfx) :
        (applyMoves pfx (M.apply Φ)).entry a = (M.apply Φ).entry a := by
      have h0 := ha_const (M :: pfx) sfx (by simp [hE])
      simp only [applyMoves_cons] at h0; exact h0.trans ha_step.symm
    exact ⟨hM13, hMV', hstep_eq ▸ ih hms_tail (by omega) hb_next ha_const_tail⟩

/-- Sequence propagation for decreasing a single positive entry `a` by `1` (Section 7, Case 4A): if
`ValidMoveSeq1To3 Φ ms Ψ` starts with `1 ≤ Φ.entry a` and keeps entry `a` constant along all
prefixes of `ms`, then `ms` remains valid from `Φ.setEntry a (Φ.entry a - 1)` to
`Ψ.setEntry a (Ψ.entry a - 1)`. -/
theorem validMoveSeq1To3_of_sub_one {Φ Ψ : IntTupleState} {ms : List StateMove} {a : ℕ}
    (hms : ValidMoveSeq1To3 Φ ms Ψ) (ha1 : 1 ≤ Φ.entry a)
    (ha_const : ∀ pfx sfx, ms = pfx ++ sfx → (applyMoves pfx Φ).entry a = Φ.entry a) :
    ValidMoveSeq1To3 (Φ.setEntry a (Φ.entry a - 1)) ms (Ψ.setEntry a (Ψ.entry a - 1)) := by
  induction ms generalizing Φ with
  | nil => cases hms; rfl
  | cons M ms ih =>
    rcases hms with ⟨hM13, hMV, hms_tail⟩
    have ha : a < Φ.totalLen := lt_totalLen_of_entry_ne_zero (by omega)
    have ha_step : (M.apply Φ).entry a = Φ.entry a := by simpa using ha_const [M] ms rfl
    set Φ' := Φ.setEntry a (Φ.entry a - 1)
    have ha_ent : Φ'.entry a = Φ.entry a - 1 := IntTupleState.entry_setEntry_self ha _
    have hMV' : M.IsValid Φ' :=
      StateMove.isValid_of_decrease_pos (by simp [Φ']) (by omega) (by omega)
        (fun k _ hka ↦ IntTupleState.entry_setEntry_of_ne _ _ hka) hM13 hMV ha_step
    have hstep_eq : M.apply Φ' = (M.apply Φ).setEntry a ((M.apply Φ).entry a - 1) := by
      simpa [Φ', sub_eq_add_neg] using StateMove.apply_setEntry_add a (-1) hMV.isAdmissible
    have ha_const_tail (pfx sfx : List StateMove) (hE : ms = pfx ++ sfx) :
        (applyMoves pfx (M.apply Φ)).entry a = (M.apply Φ).entry a := by
      have h0 := ha_const (M :: pfx) sfx (by simp [hE])
      simp only [applyMoves_cons] at h0; exact h0.trans ha_step.symm
    exact ⟨hM13, hMV', hstep_eq ▸ ih hms_tail (by omega) ha_const_tail⟩

/-- Sequence propagation for increasing a single negative entry `b` by `1` (Section 7, Cases 5 and
6B.II): if `ValidMoveSeq1To3 Φ ms Ψ` starts with `Φ.entry b ≤ -1`, then `ms` remains valid from
`Φ.setEntry b (Φ.entry b + 1)` to `Ψ.setEntry b (Ψ.entry b + 1)`. -/
theorem validMoveSeq1To3_of_add_one {Φ Ψ : IntTupleState} {ms : List StateMove} {b : ℕ}
    (hms : ValidMoveSeq1To3 Φ ms Ψ) (hb1 : Φ.entry b ≤ -1) :
    ValidMoveSeq1To3 (Φ.setEntry b (Φ.entry b + 1)) ms (Ψ.setEntry b (Ψ.entry b + 1)) := by
  induction ms generalizing Φ with
  | nil => cases hms; rfl
  | cons M ms ih =>
    rcases hms with ⟨hM13, hMV, hms_tail⟩
    have hb : b < Φ.totalLen := lt_totalLen_of_entry_ne_zero (by omega)
    set Φ' := Φ.setEntry b (Φ.entry b + 1)
    have hb_ent : Φ'.entry b = Φ.entry b + 1 := IntTupleState.entry_setEntry_self hb _
    have hMV' : M.IsValid Φ' :=
      StateMove.isValid_of_increase_neg (by simp [Φ']) (by omega) (by omega)
        (fun k _ hkb ↦ IntTupleState.entry_setEntry_of_ne _ _ hkb) hM13 hMV
    have hstep_eq : M.apply Φ' = (M.apply Φ).setEntry b ((M.apply Φ).entry b + 1) :=
      StateMove.apply_setEntry_add b 1 hMV.isAdmissible
    have hb_next : (M.apply Φ).entry b ≤ -1 := by
      have := StateMove.apply_entry_le_of_neg (x := b) hM13.isType1236 hMV (by omega); omega
    exact ⟨hM13, hMV', hstep_eq ▸ ih hms_tail hb_next⟩

/-! ### 5. Section 7, Case 6A: First-Merge Decomposition and Double-Dominant Tie Propagation -/

/-- **Case 6A(iii) (`main.tex:1364-1370`).** If `i` and `j` lie in different tuples of `Φ` and in
the same tuple of `Ψ` along `ValidMoveSeq1To3 Φ ms Ψ`, then `ms` decomposes at the unique
`StateMove.type1 h` step that merges their tuples. -/
theorem exists_type1_merge_of_validMoveSeq1To3 {Φ Ψ : IntTupleState} {ms : List StateMove}
    {i j : ℕ} (hms : ValidMoveSeq1To3 Φ ms Ψ) (hnot : ¬ Φ.SameTuple i j) (hst : Ψ.SameTuple i j) :
    ∃ pfx h sfx, ms = pfx ++ [StateMove.type1 h] ++ sfx ∧
      ValidMoveSeq1To3 Φ pfx (applyMoves pfx Φ) ∧
      ¬ (applyMoves pfx Φ).SameTuple i j ∧
      (StateMove.type1 h).IsValid (applyMoves pfx Φ) ∧
      ((StateMove.type1 h).apply (applyMoves pfx Φ)).SameTuple i j ∧
      ValidMoveSeq1To3 ((StateMove.type1 h).apply (applyMoves pfx Φ)) sfx Ψ := by
  induction ms generalizing Φ with
  | nil => cases hms; exact absurd hst hnot
  | cons M ms ih =>
    rcases hms with ⟨hM13, hMV, hms_tail⟩
    by_cases hst_next : (M.apply Φ).SameTuple i j
    · have ht1 : M.isType1 := by
        by_contra hnt1
        exact hnot ((StateMove.sameTuple_apply_of_not_isType1 hnt1 Φ i j).mp hst_next)
      cases M with
      | type1 h => exact ⟨[], h, ms, rfl, rfl, hnot, hMV, hst_next, hms_tail⟩
      | _ => exact absurd ht1 id
    · obtain ⟨pfx, h, sfx, rfl, hpfx, hnot_p, hh_val, hst_p, hsfx⟩ := ih hms_tail hst_next
      exact ⟨M :: pfx, h, sfx, rfl, ⟨hM13, hMV, hpfx⟩, hnot_p, hh_val, hst_p, hsfx⟩

namespace StateMove

private theorem not_sameTuple_of_inc_pos {M : StateMove} {Φ : IntTupleState} {i j g : ℕ}
    (hMV : M.IsValid Φ) (hij : i ≠ j) (hst : Φ.SameTuple i j)
    (hi_dom' : (M.apply Φ).IsDominantPos i) (hj_dom' : (M.apply Φ).IsDominantPos j)
    (hg_dom : Φ.IsDominantPos g) (hg_inc : (M.apply Φ).entry g = Φ.entry g + 1)
    (hr_le : ∀ r, r ≠ g → (M.apply Φ).entry r ≤ Φ.entry r) :
    ¬ Φ.SameTuple i g := by
  intro hig
  have hi_dom : Φ.IsDominantPos i := isDominantPos_of_isValid hMV hi_dom'
  have hj_dom : Φ.IsDominantPos j := isDominantPos_of_isValid hMV hj_dom'
  set r := if g = i then j else i
  have hrg : r ≠ g := by dsimp [r]; split_ifs <;> omega
  have hst_rg : Φ.SameTuple r g := by dsimp [r]; split_ifs <;> [exact hst.symm.trans hig; exact hig]
  have hr_dom : Φ.IsDominantPos r := by dsimp [r]; split_ifs <;> assumption
  have hr_dom' : (M.apply Φ).IsDominantPos r := by dsimp [r]; split_ifs <;> assumption
  have heq_rg : Φ.entry r = Φ.entry g := hr_dom.eq_of_sameTuple hg_dom hst_rg
  have hle1 := hr_dom'.le (sameTuple_apply_of_isAdmissible hMV.isAdmissible hst_rg)
  have hle2 := hr_le r hrg
  omega

/-- Single-step Case 6A invariance and validity: if `M` is a valid move of types 1–3 on `Φ`,
`i ≠ j` lie in the same tuple of `Φ`, and both `i` and `j` remain dominant in `M.apply Φ`, then `M`
does not act via `type2` or `type3` on `i`'s tuple, leaves every entry of `i`'s tuple unchanged,
and remains valid after shifting both `i` and `j` by `+1`. -/
theorem untouched_and_isValid_of_double_dominant_tie {M : StateMove} {Φ : IntTupleState}
    {i j : ℕ} (hM13 : M.isType1To3) (hMV : M.IsValid Φ) (hij : i ≠ j) (hst : Φ.SameTuple i j)
    (hi_dom' : (M.apply Φ).IsDominantPos i) (hj_dom' : (M.apply Φ).IsDominantPos j) :
    (∀ g, M = type2 g → ¬ Φ.SameTuple i g) ∧
      (∀ g h, M = type3 g h → ¬ Φ.SameTuple i g ∧ ¬ Φ.SameTuple i h) ∧
      (∀ x, Φ.SameTuple i x → (M.apply Φ).entry x = Φ.entry x) ∧
      M.IsValid ((Φ.setEntry i (Φ.entry i + 1)).setEntry j (Φ.entry j + 1)) := by
  set Φ' := (Φ.setEntry i (Φ.entry i + 1)).setEntry j (Φ.entry j + 1)
  cases M with
  | type1 d =>
    refine ⟨nofun, nofun, fun x _ ↦ entry_apply_type1 d Φ x, ?_⟩
    rw [isValid_type1_iff]; simpa [Φ'] using hMV
  | type2 g =>
    have hnot_ig : ¬ Φ.SameTuple i g :=
      not_sameTuple_of_inc_pos hMV hij hst hi_dom' hj_dom' hMV
        (entry_apply_type2_self hMV.lt) (fun r hrg ↦ le_of_eq (entry_apply_type2_of_ne Φ hrg))
    have hg1 : (Φ.setEntry i (Φ.entry i + 1)).IsDominantPos g :=
      hMV.setEntry_of_not_sameTuple (fun h ↦ hnot_ig h.symm) _
    have hg2 : Φ'.IsDominantPos g :=
      hg1.setEntry_of_not_sameTuple
        (by simpa using fun h : Φ.SameTuple g j ↦ hnot_ig (hst.trans h.symm)) _
    refine ⟨fun _ hE ↦ by cases hE; exact hnot_ig, nofun, fun x hx ↦ ?_, hg2⟩
    exact entry_apply_type2_of_ne Φ (fun h ↦ hnot_ig (h ▸ hx))
  | type3 g h =>
    obtain ⟨hgh, hst_gh, hg_dom, hh0⟩ := hMV
    have hg_inc : ((type3 g h).apply Φ).entry g = Φ.entry g + 1 := by
      rw [entry_apply_type3 hst_gh.left_lt hst_gh.right_lt hgh]; simp
    have hr_le (r : ℕ) (hrg : r ≠ g) : ((type3 g h).apply Φ).entry r ≤ Φ.entry r := by
      rw [entry_apply_type3 hst_gh.left_lt hst_gh.right_lt hgh]
      by_cases hrh : r = h
      · subst hrh; simp [hrg]
      · simp [hrg, hrh]
    have hnot_ig : ¬ Φ.SameTuple i g :=
      not_sameTuple_of_inc_pos (M := type3 g h) ⟨hgh, hst_gh, hg_dom, hh0⟩ hij hst
        hi_dom' hj_dom' hg_dom hg_inc hr_le
    have hnot_ih : ¬ Φ.SameTuple i h := fun hih ↦ hnot_ig (hih.trans hst_gh.symm)
    have hg1 : (Φ.setEntry i (Φ.entry i + 1)).IsDominantPos g :=
      hg_dom.setEntry_of_not_sameTuple (fun hs ↦ hnot_ig hs.symm) _
    have hg2 : Φ'.IsDominantPos g :=
      hg1.setEntry_of_not_sameTuple
        (by simpa using fun hs : Φ.SameTuple g j ↦ hnot_ig (hst.trans hs.symm)) _
    have hhi : h ≠ i := by
      rintro rfl; exact hnot_ih (IntTupleState.sameTuple_self_iff.mpr hst.left_lt)
    have hhj : h ≠ j := by rintro rfl; exact hnot_ih hst
    refine ⟨nofun, fun _ _ hE ↦ by cases hE; exact ⟨hnot_ig, hnot_ih⟩, fun x hx ↦ ?_,
      hgh, by simpa [Φ'] using hst_gh, hg2, ?_⟩
    · rw [entry_apply_type3 hst_gh.left_lt hst_gh.right_lt hgh]
      simp [show x ≠ g from fun heq ↦ hnot_ig (heq ▸ hx),
        show x ≠ h from fun heq ↦ hnot_ih (heq ▸ hx)]
    · dsimp [Φ']
      rw [IntTupleState.entry_setEntry_of_ne _ _ hhj, IntTupleState.entry_setEntry_of_ne _ _ hhi]
      exact hh0
  | type4 _ _ | type5 _ _ | type6 _ _ => exact absurd hM13 id

end StateMove

/-- **Case 6A(iv)–(vi) (`main.tex:1374-1388`).** If `i ≠ j` lie in the same tuple of `Φ` and are
both dominant in `Ψ` along `ValidMoveSeq1To3 Φ sfx Ψ`, then every entry in `i`'s tuple remains
constant from `Φ` to `Ψ`, and no move in `sfx` is a `type2` or `type3` acting on `i`'s tuple. -/
theorem untouched_tuple_of_double_dominant_tie {Φ Ψ : IntTupleState} {sfx : List StateMove}
    {i j : ℕ} (hsfx : ValidMoveSeq1To3 Φ sfx Ψ) (hij : i ≠ j) (hst : Φ.SameTuple i j)
    (hi_dom : Ψ.IsDominantPos i) (hj_dom : Ψ.IsDominantPos j) :
    (∀ x, Φ.SameTuple i x → Ψ.entry x = Φ.entry x) ∧
      ∀ pfx M rest, sfx = pfx ++ M :: rest →
        (∀ g, M = StateMove.type2 g → ¬ (applyMoves pfx Φ).SameTuple i g) ∧
        (∀ g h, M = StateMove.type3 g h →
          ¬ (applyMoves pfx Φ).SameTuple i g ∧ ¬ (applyMoves pfx Φ).SameTuple i h) ∧
        (∀ x, Φ.SameTuple i x → (applyMoves pfx Φ).entry x = Φ.entry x) := by
  induction sfx generalizing Φ with
  | nil =>
    cases hsfx; exact ⟨fun _ _ ↦ rfl, fun pfx _ _ h ↦ by simp at h⟩
  | cons N ms ih =>
    rcases hsfx with ⟨hN13, hNV, hms_tail⟩
    have hi_next : (N.apply Φ).IsDominantPos i :=
      isDominantPos_of_validMoveSeq hms_tail.validMoveSeq hi_dom
    have hj_next : (N.apply Φ).IsDominantPos j :=
      isDominantPos_of_validMoveSeq hms_tail.validMoveSeq hj_dom
    have hst_next : (N.apply Φ).SameTuple i j :=
      StateMove.sameTuple_apply_of_isAdmissible hNV.isAdmissible hst
    obtain ⟨hno2, hno3, hent_step, _⟩ :=
      StateMove.untouched_and_isValid_of_double_dominant_tie hN13 hNV hij hst hi_next hj_next
    obtain ⟨hent_end, hsplits⟩ := ih hms_tail hst_next
    refine ⟨fun x hx ↦ (hent_end x
        (StateMove.sameTuple_apply_of_isAdmissible hNV.isAdmissible hx)).trans (hent_step x hx),
      fun pfx M rest hEq ↦ ?_⟩
    rcases pfx with _ | ⟨K, pfx⟩
    · simp only [List.nil_append, List.cons.injEq] at hEq
      rcases hEq with ⟨rfl, rfl⟩
      exact ⟨hno2, hno3, fun _ _ ↦ rfl⟩
    · simp only [List.cons_append, List.cons.injEq] at hEq
      rcases hEq with ⟨rfl, hEq'⟩
      obtain ⟨h2, h3, he⟩ := hsplits pfx M rest hEq'
      exact ⟨h2, h3, fun x hx ↦ (he x
        (StateMove.sameTuple_apply_of_isAdmissible hNV.isAdmissible hx)).trans (hent_step x hx)⟩

/-- **Case 6A sequence propagation (`main.tex:1410-1414`).** If `i ≠ j` lie in the same tuple of
`Φ` and are both dominant in `Ψ` along `ValidMoveSeq1To3 Φ sfx Ψ`, then shifting `Φ` by `+1` at
both `i` and `j` preserves `ValidMoveSeq1To3` to `Ψ` shifted by `+1` at both `i` and `j`. -/
theorem validMoveSeq1To3_of_double_dominant_tie {Φ Ψ : IntTupleState} {sfx : List StateMove}
    {i j : ℕ} (hsfx : ValidMoveSeq1To3 Φ sfx Ψ) (hij : i ≠ j) (hst : Φ.SameTuple i j)
    (hi_dom : Ψ.IsDominantPos i) (hj_dom : Ψ.IsDominantPos j) :
    ValidMoveSeq1To3 ((Φ.setEntry i (Φ.entry i + 1)).setEntry j (Φ.entry j + 1)) sfx
      ((Ψ.setEntry i (Ψ.entry i + 1)).setEntry j (Ψ.entry j + 1)) := by
  induction sfx generalizing Φ with
  | nil => cases hsfx; rfl
  | cons M ms ih =>
    rcases hsfx with ⟨hM13, hMV, hms_tail⟩
    have hi_next : (M.apply Φ).IsDominantPos i :=
      isDominantPos_of_validMoveSeq hms_tail.validMoveSeq hi_dom
    have hj_next : (M.apply Φ).IsDominantPos j :=
      isDominantPos_of_validMoveSeq hms_tail.validMoveSeq hj_dom
    have hst_next : (M.apply Φ).SameTuple i j :=
      StateMove.sameTuple_apply_of_isAdmissible hMV.isAdmissible hst
    obtain ⟨_, _, _, hMV'⟩ :=
      StateMove.untouched_and_isValid_of_double_dominant_tie hM13 hMV hij hst hi_next hj_next
    have hstep_eq := StateMove.apply_setEntry_pair_add hij 1 1 hMV.isAdmissible
    exact ⟨hM13, hMV', hstep_eq ▸ ih hms_tail hst_next⟩

end Papers.arxiv_2401_07857
