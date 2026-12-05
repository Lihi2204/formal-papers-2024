module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Mark Shattuck, "Avoidance
   of vincular patterns by Catalan words", arXiv:2405.12435 (v1),
   https://arxiv.org/abs/2405.12435. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_2405_12435.Basic

/-!
# Direct Combinatorial Enumerations: `1-32`, `1-22`, `2-31`, `22-1`, and `32-1`

Direct enumerations from Sections 2.1 and 3.1 of Toufik Mansour and Mark Shattuck,
*"Avoidance of vincular patterns by Catalan words"* (`arXiv:2405.12435v1`), proved under
standard Lean axioms:
- **`1-32`** (`avoidsVincular12_132_iff`, `c12_132_eq_fib`): `c_n(1-32) = F_{2n-1}` (`n ≥ 1`).
- **Level-free** (`card_catalanWords_avoidsLevels_eq_motzkin`):
  `|{w ∈ C_n : AvoidsLevels w}| = M_{n-1}`.
- **`1-22`** (`avoidsVincular12_122_iff`, `c12_122_eq_motzkin`): `c_n(1-22) = M_n` (`n ≥ 1`).
- **`2-31`** (`avoidsVincular12_231_iff`, `c12_231_eq_motzkinLeftFactor`): `c_n(2-31) = L_n`.
- **`22-1`** (`avoidsVincular21_221_iff`, `c21_221_eq_motzkinLeftFactor`): `c_n(22-1) = L_n`.
- **`32-1`** (`avoidsVincular21_321_iff`, `two_mul_c21_321_eq`, `c21_321_eq`):
  `c_n(32-1) = (3^{n-1} + 1) / 2`.

## Main declarations & source correspondence

- `avoidsVincular12_132_iff`, `c12_132_eq_fib`, `card_catalanWords_avoidsLevels_eq_motzkin`,
  `avoidsVincular12_122_iff`, `c12_122_eq_motzkin`, `avoidsVincular12_231_iff`,
  `c12_231_eq_motzkinLeftFactor`, `avoidsVincular21_221_iff`, `c21_221_eq_motzkinLeftFactor`,
  `avoidsVincular21_321_iff`, `two_mul_c21_321_eq`, `c21_321_eq` in `Papers.arxiv_2405_12435`.
- Source (`main.tex`, Sections 2.1 (166–197) and 3.1 (505–528)):
  `\label{RcasesTh1}`, level-free bijection, `\label{22-1/32-1}`.
- Source discrepancies: None in Sections 2.1 and 3.1.
-/

@[expose] public section

namespace Papers.arxiv_2405_12435

open Finset

/-! ### Shared list-decomposition, shifting, and index-minimization helpers -/

private def minIdx (B : ℕ) (P : ℕ → Prop) [DecidablePred P] : ℕ :=
  if h : ∃ i < B, P i then ((Finset.range B).filter P).min'
    (let ⟨i, hi, hp⟩ := h; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hp⟩⟩) else 0

private lemma minIdx_spec {B : ℕ} {P : ℕ → Prop} [DecidablePred P] (h : ∃ i < B, P i) :
    minIdx B P < B ∧ P (minIdx B P) ∧ ∀ j < minIdx B P, ¬ P j := by
  simp only [minIdx]; split_ifs; set S := (Finset.range B).filter P
  have hm := Finset.mem_filter.mp (Finset.min'_mem S
    (let ⟨i, hi, hp⟩ := h; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hp⟩⟩))
  exact ⟨Finset.mem_range.mp hm.1, hm.2, fun j hj hjp ↦ absurd (Finset.min'_le S j
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans hj (Finset.mem_range.mp hm.1)), hjp⟩))
    (not_le_of_gt hj)⟩

private lemma minIdx_eq_of {B : ℕ} {P : ℕ → Prop} [DecidablePred P] {k : ℕ}
    (hkB : k < B) (hpk : P k) (hmin : ∀ j < k, ¬ P j) : minIdx B P = k := by
  obtain ⟨_, hpm, hprev⟩ := minIdx_spec ⟨k, hkB, hpk⟩
  rcases lt_trichotomy (minIdx B P) k with h | h | h <;>
    [exact (hmin _ h hpm).elim; exact h; exact (hprev _ h hpk).elim]

private lemma getElem_congr_idx {w : List ℕ} {i j : ℕ} (hij : i = j) (hi : i < w.length)
    (hj : j < w.length) : w[i] = w[j] := by subst hij; rfl

private lemma getElem_drop_eq {w : List ℕ} {k i idx : ℕ} (hidx : k + i = idx)
    (h : idx < w.length) : (w.drop k)[i]'(by simp [List.length_drop]; omega) = w[idx] := by
  subst hidx; simp

private lemma getElem_append_right_eq {u v : List ℕ} (i j : ℕ) (hi : u.length ≤ i)
    (hij : i - u.length = j) (hj : j < v.length) :
    (u ++ v)[i]'(by simp [List.length_append]; omega) = v[j] := by
  subst hij; exact List.getElem_append_right hi

private lemma map_add_sub_cancel {w : List ℕ} {c : ℕ} : (w.map (· + c)).map (· - c) = w := by
  induction w with | nil => rfl | cons _ _ ih => simp [ih]

private lemma map_sub_add_cancel {w : List ℕ} {c : ℕ} (h : ∀ x ∈ w, c ≤ x) :
    (w.map (· - c)).map (· + c) = w := by
  induction w with | nil => rfl | cons x xs ih =>
    simp [show x - c + c = x by have := h x (by simp); omega, ih fun y hy ↦ h y (by simp [hy])]

private lemma head_map_add {w : List ℕ} (hw : w ≠ []) (c : ℕ) :
    (w.map (· + c)).head (by simpa using hw) = w.head hw + c := by
  cases w with | nil => exact (hw rfl).elim | cons _ _ => rfl

private lemma getLastD_eq_getLast {u : List ℕ} (hne : u ≠ []) : u.getLastD 0 = u.getLast hne := by
  induction u with | nil => exact (hne rfl).elim | cons _ ws ih =>
    cases ws with | nil => rfl | cons _ _ => simpa [List.getLastD_cons] using ih (by simp)

private lemma getElem_zero_of_cat {w : List ℕ} (hw : IsCatalanWord w) (h0 : 0 < w.length) :
    w[0] = 1 := by rw [← List.head_eq_getElem_zero (by intro h; simp [h] at h0)]; exact hw.2 _

private lemma cons_one_drop_one_eq {w : List ℕ} (hne : w ≠ []) (hwc : IsCatalanWord w) :
    1 :: w.drop 1 = w := by
  cases w with | nil => exact (hne rfl).elim | cons a ws =>
    have ha : a = 1 := hwc.2 (List.cons_ne_nil a ws); subst ha; simp

private lemma sum_Icc_shift_one {m : ℕ} (hm : 1 ≤ m) (f : ℕ → ℕ) :
    ∑ k ∈ Finset.Icc 2 (m + 1), f k = f 2 + ∑ j ∈ Finset.Icc 2 m, f (j + 1) := by
  have hs : Finset.Icc 2 (m + 1) = insert 2 (Finset.Icc 3 (m + 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hs, Finset.sum_insert (by simp)]; congr 1
  exact Finset.sum_bij (fun k _ ↦ k - 1) (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
    (fun k₁ h₁ k₂ h₂ h ↦ by simp only [Finset.mem_Icc] at h₁ h₂; omega)
    (fun j hj ↦ by simp only [Finset.mem_Icc] at hj; exact ⟨j + 1,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun k hk ↦ by simp only [Finset.mem_Icc] at hk; rw [show k - 1 + 1 = k by omega])

private lemma pairwise_append {R : ℕ → ℕ → Prop} {u v : List ℕ}
    (hu : ∀ i, (hi : i + 1 < u.length) → R u[i] u[i + 1])
    (hv : ∀ i, (hi : i + 1 < v.length) → R v[i] v[i + 1])
    (hjunc : ∀ (hu_ne : u ≠ []) (hv_ne : v ≠ []), R (u.getLast hu_ne) (v.head hv_ne)) :
    ∀ i, (hi : i + 1 < (u ++ v).length) → R (u ++ v)[i] (u ++ v)[i + 1] := by
  intro i hi; rw [List.length_append] at hi; by_cases h1 : i + 1 < u.length
  · rw [List.getElem_append_left h1, List.getElem_append_left (Nat.lt_of_succ_lt h1)]
    exact hu i h1
  · by_cases h2 : u.length ≤ i
    · rw [getElem_append_right_eq i (i - u.length) h2 rfl (by omega),
        getElem_append_right_eq (i + 1) (i - u.length + 1) (by omega) (by omega) (by omega)]
      exact hv (i - u.length) (by omega)
    · have hu_ne : u ≠ [] := by intro h; simp [h] at h2
      have hv_ne : v ≠ [] := by intro h; simp [h] at hi; omega
      have hu_l : u[i]'(by omega) = u.getLast hu_ne := by
        rw [List.getLast_eq_getElem hu_ne]; exact getElem_congr_idx (by omega) (by omega) (by omega)
      rw [List.getElem_append_left (by omega), getElem_append_right_eq (i + 1) 0 (by omega)
        (by omega) (List.length_pos_iff.mpr hv_ne), ← List.head_eq_getElem_zero hv_ne, hu_l]
      exact hjunc hu_ne hv_ne

private lemma isStepWord_map_add {w : List ℕ} {c : ℕ} (hw : IsStepWord w) :
    IsStepWord (w.map (· + c)) :=
  ⟨fun _ hy ↦ by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; have := hw.1 x hx; omega,
    fun i hi ↦ by simp only [List.length_map] at hi; rw [List.getElem_map, List.getElem_map]
                  have := hw.2 i hi; omega⟩

private lemma isCatalanWord_map_sub {w : List ℕ} {c : ℕ} (hw : IsStepWord w)
    (hpos : ∀ x ∈ w, c + 1 ≤ x) (hhd : ∀ h : w ≠ [], w.head h = c + 1) :
    IsCatalanWord (w.map (· - c)) := by
  refine ⟨⟨fun _ hy ↦ by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; have := hpos x hx; omega,
    fun i hi ↦ ?_⟩, fun hne ↦ ?_⟩
  · simp only [List.length_map] at hi; rw [List.getElem_map, List.getElem_map]
    have := hw.2 i hi; have := hpos w[i] (List.getElem_mem (Nat.lt_of_succ_lt hi))
    have := hpos w[i + 1] (List.getElem_mem hi); omega
  · have hne' : w ≠ [] := by simpa using hne
    have hs : (w.map (· - c)).head hne = w.head hne' - c := by
      cases w with | nil => exact (hne' rfl).elim | cons _ _ => rfl
    rw [hs, hhd hne']; omega

private lemma isCatalanWord_cons_one {v : List ℕ} (hne : v ≠ []) (hv : IsCatalanWord v) :
    IsCatalanWord (1 :: v) := by
  have hv0 := getElem_zero_of_cat hv (List.length_pos_iff.mpr hne)
  refine ⟨⟨fun x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ by omega) (hv.1.1 x),
    fun i hi ↦ ?_⟩, fun _ ↦ rfl⟩
  cases i with
  | zero => simp [hv0]
  | succ j => simpa [List.getElem_cons_succ] using hv.1.2 j (by simpa using hi)

private lemma isCatalanWord_cons_map_add_one {w : List ℕ} (hw : IsCatalanWord w) :
    IsCatalanWord (1 :: w.map (· + 1)) := by
  cases w with | nil => simp | cons a ws =>
    have ha : a = 1 := hw.2 (List.cons_ne_nil a ws); subst ha
    exact ⟨isStepWord_cons_cons.mpr ⟨by omega, by simp, isStepWord_map_add hw.1⟩, fun _ ↦ rfl⟩

private lemma isStepWord_take {w : List ℕ} (hw : IsStepWord w) (k : ℕ) : IsStepWord (w.take k) :=
  ⟨fun x hx ↦ hw.1 x (List.mem_of_mem_take hx), fun i hi ↦ by
    have hik : i + 1 < k ∧ i + 1 < w.length := by simpa [List.length_take] using hi
    rw [List.getElem_take, List.getElem_take]; exact hw.2 i hik.2⟩

private lemma isStepWord_drop {w : List ℕ} (hw : IsStepWord w) (k : ℕ) : IsStepWord (w.drop k) :=
  ⟨fun x hx ↦ hw.1 x (List.mem_of_mem_drop hx), fun i hi ↦ by
    have hik : k + (i + 1) < w.length := by simp only [List.length_drop] at hi; omega
    rw [getElem_drop_eq (i := i + 1) (show k + (i + 1) = (k + i) + 1 by omega) hik,
      getElem_drop_eq (i := i) rfl (by omega)]; exact hw.2 (k + i) (by omega)⟩

private lemma isCatalanWord_take {w : List ℕ} (hw : IsCatalanWord w) {k : ℕ} (hk : 1 ≤ k) :
    IsCatalanWord (w.take k) := ⟨isStepWord_take hw.1 k, fun hne ↦ by
  cases w with | nil => simp at hne | cons a ws =>
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    simpa [List.take_succ_cons] using hw.2 (List.cons_ne_nil a ws)⟩

private lemma isStepWord_append {u v : List ℕ} (hu : IsStepWord u) (hv : IsStepWord v)
    (hjunc : ∀ (hu_ne : u ≠ []) (hv_ne : v ≠ []), v.head hv_ne ≤ u.getLast hu_ne + 1) :
    IsStepWord (u ++ v) := ⟨fun x hx ↦ (List.mem_append.mp hx).elim (hu.1 x) (hv.1 x),
  pairwise_append (R := fun x y ↦ y ≤ x + 1) hu.2 hv.2 hjunc⟩

private lemma isCatalanWord_append_catalan {u v : List ℕ} (hu : IsCatalanWord u)
    (hv : IsCatalanWord v) (hu_ne : u ≠ []) : IsCatalanWord (u ++ v) :=
  ⟨isStepWord_append hu.1 hv.1 fun _ hv_ne ↦ by
      rw [hv.2 hv_ne]; have := hu.1.1 _ (List.getLast_mem hu_ne); omega,
    fun _ ↦ by rw [List.head_append_of_ne_nil hu_ne]; exact hu.2 hu_ne⟩

private lemma avoidsLevels_map_add {w : List ℕ} {c : ℕ} :
    AvoidsLevels (w.map (· + c)) ↔ AvoidsLevels w :=
  ⟨fun h i hi ↦ by have hs := h i (by simpa using hi); simp only [List.getElem_map] at hs; omega,
   fun h i hi ↦ by
     simp only [List.length_map] at hi; have := h i hi; simp [List.getElem_map]; omega⟩

private lemma avoidsLevels_map_sub {w : List ℕ} {c : ℕ} (hpos : ∀ x ∈ w, c ≤ x) :
    AvoidsLevels (w.map (· - c)) ↔ AvoidsLevels w := by
  rw [← avoidsLevels_map_add (c := c), map_sub_add_cancel hpos]

private lemma avoidsLevels_drop {w : List ℕ} (hw : AvoidsLevels w) (k : ℕ) :
    AvoidsLevels (w.drop k) := fun i hi ↦ by
  have hik : k + (i + 1) < w.length := by simp only [List.length_drop] at hi; omega
  rw [getElem_drop_eq (i := i + 1) (show k + (i + 1) = (k + i) + 1 by omega) hik,
    getElem_drop_eq (i := i) rfl (by omega)]; exact hw (k + i) (by omega)

private lemma avoidsLevels_cons_one_map_add_one {u : List ℕ} (huc : IsCatalanWord u)
    (hua : AvoidsLevels u) : AvoidsLevels (1 :: u.map (· + 1)) :=
  pairwise_append (R := fun x y ↦ x ≠ y) (avoidsLevels_singleton 1) (avoidsLevels_map_add.mpr hua)
    fun _ hne heq ↦ by have h' : u ≠ [] := by simpa using hne
                       rw [List.getLast_singleton, head_map_add h' 1, huc.2 h'] at heq; omega

private lemma avoidsVincular21_map_add {p₁ p₂ p₃ : ℕ} {w : List ℕ} {c : ℕ} :
    AvoidsVincular21 p₁ p₂ p₃ (w.map (· + c)) ↔ AvoidsVincular21 p₁ p₂ p₃ w := by
  constructor <;> rintro hav ⟨i, k, hik, hk, h⟩ <;> exact hav ⟨i, k, hik, by simpa using hk,
    by rw [isTripleOrderIso_iff_isWordOrderIso] at h ⊢; intro a b; have hab := h a b
       fin_cases a <;> fin_cases b <;> simp_all⟩

private lemma avoidsVincular21_map_sub {p₁ p₂ p₃ : ℕ} {w : List ℕ} {c : ℕ} (hpos : ∀ x ∈ w, c ≤ x) :
    AvoidsVincular21 p₁ p₂ p₃ (w.map (· - c)) ↔ AvoidsVincular21 p₁ p₂ p₃ w := by
  rw [← avoidsVincular21_map_add (c := c), map_sub_add_cancel hpos]

private lemma avoidsVincular21_drop {p₁ p₂ p₃ : ℕ} {w : List ℕ}
    (hw : AvoidsVincular21 p₁ p₂ p₃ w) (k : ℕ) : AvoidsVincular21 p₁ p₂ p₃ (w.drop k) := by
  rintro ⟨i, m, him, hm, hiso⟩
  have hm' : k + m < w.length := by simp only [List.length_drop] at hm; omega
  rw [getElem_drop_eq (i := i) rfl (by omega),
    getElem_drop_eq (i := i + 1) (show k + (i + 1) = (k + i) + 1 by omega) (by omega),
    getElem_drop_eq (i := m) rfl hm'] at hiso; exact hw ⟨k + i, k + m, by omega, hm', hiso⟩

/-! ### Weakly increasing Catalan words -/

private def IsWeaklyInc (w : List ℕ) : Prop := ∀ i : ℕ, (hi : i + 1 < w.length) → w[i] ≤ w[i + 1]

private instance instDecidablePredIsWeaklyInc : DecidablePred IsWeaklyInc := fun w ↦
  decidable_of_iff ((List.range (w.length - 1)).all fun i ↦
      if hi : i + 1 < w.length then decide (w[i] ≤ w[i + 1]) else true) (by
    simp only [IsWeaklyInc]; refine ⟨fun h i hi ↦ by
      simpa [hi] using List.all_eq_true.mp h i (List.mem_range.mpr (by omega)),
      fun h ↦ List.all_eq_true.mpr fun i _ ↦ ?_⟩
    split_ifs with hi <;> [exact decide_eq_true (h i hi); rfl])

private lemma isWeaklyInc_concat_iff {u : List ℕ} (hu_ne : u ≠ []) (b : ℕ) :
    IsWeaklyInc (u ++ [b]) ↔ IsWeaklyInc u ∧ u.getLast hu_ne ≤ b := by
  have hlen : 0 < u.length := List.length_pos_iff.mpr hu_ne; constructor
  · intro hw; refine ⟨fun i hi ↦ ?_, ?_⟩
    · have hs := hw i (by simp; omega)
      rwa [List.getElem_append_left hi, List.getElem_append_left (Nat.lt_of_succ_lt hi)] at hs
    · have hs := hw (u.length - 1) (by simp; omega); rw [List.getElem_append_left (by omega),
        getElem_append_right_eq (u.length - 1 + 1) 0 (by omega) (by omega) (by simp)] at hs
      simpa [List.getLast_eq_getElem] using hs
  · rintro ⟨hu, hlast⟩
    exact pairwise_append hu (fun _ hi ↦ by simp at hi) fun _ _ ↦ by simpa using hlast

private lemma card_catalanWords_weaklyInc :
    ∀ {n : ℕ}, 1 ≤ n → ((catalanWords n).filter IsWeaklyInc).card = 2 ^ (n - 1)
  | 0, hn => by omega | 1, _ => by decide
  | n + 2, _ => by
    have ih := card_catalanWords_weaklyInc (n := n + 1) (by omega)
    have hbij : ((catalanWords (n + 2)).filter IsWeaklyInc).card =
        (((catalanWords (n + 1)).filter IsWeaklyInc) ×ˢ ({false, true} : Finset Bool)).card := by
      refine (Finset.card_bij
        (fun p _ ↦ p.1 ++ [if p.2 then p.1.getLastD 0 + 1 else p.1.getLastD 0]) ?_ ?_ ?_).symm
      · rintro ⟨u, f⟩ huf; rw [Finset.mem_product, Finset.mem_filter, mem_catalanWords_iff] at huf
        obtain ⟨⟨⟨hul, huc⟩, huw⟩, _⟩ := huf; have hne : u ≠ [] := by intro h; simp [h] at hul
        have hu1 : 1 ≤ u.getLast hne := huc.1.1 _ (List.getLast_mem hne)
        rw [getLastD_eq_getLast hne]; cases f <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact Finset.mem_filter.mpr ⟨mem_catalanWords_iff.mpr ⟨by simp [hul],
            (isCatalanWord_concat_iff hne _).mpr ⟨huc, hu1, by omega⟩⟩,
            (isWeaklyInc_concat_iff hne _).mpr ⟨huw, le_rfl⟩⟩
        · exact Finset.mem_filter.mpr ⟨mem_catalanWords_iff.mpr ⟨by simp [hul],
            (isCatalanWord_concat_iff hne _).mpr ⟨huc, by omega, le_rfl⟩⟩,
            (isWeaklyInc_concat_iff hne _).mpr ⟨huw, Nat.le_succ _⟩⟩
      · rintro ⟨u₁, f₁⟩ h₁ ⟨u₂, f₂⟩ h₂ heq
        simp only [Finset.mem_product, Finset.mem_filter, mem_catalanWords_iff] at h₁ h₂
        have hu_eq : u₁ = u₂ := List.append_inj_left heq (by omega); subst hu_eq
        have hb := List.append_inj_right heq rfl
        cases f₁ <;> cases f₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb <;>
          first | rfl | (exfalso; simp at hb)
      · intro w hw; rw [Finset.mem_filter, mem_catalanWords_iff] at hw
        obtain ⟨⟨hwl, hwc⟩, hww⟩ := hw; have hw_ne : w ≠ [] := by intro h; simp [h] at hwl
        set u := w.dropLast; set b := w.getLast hw_ne
        have hsplit : u ++ [b] = w := List.dropLast_append_getLast hw_ne
        have hu_len : u.length = n + 1 := by simp [u, hwl]
        have hu_ne : u ≠ [] := by intro h; simp [h] at hu_len
        rw [← hsplit] at hwc hww; obtain ⟨huc, _, _⟩ := (isCatalanWord_concat_iff hu_ne b).mp hwc
        obtain ⟨huw, _⟩ := (isWeaklyInc_concat_iff hu_ne b).mp hww
        rcases show b = u.getLast hu_ne ∨ b = u.getLast hu_ne + 1 by omega with h | h
        · exact ⟨(u, false), by simp [hu_len, huc, huw], by
            simp only [Bool.false_eq_true, ↓reduceIte]; rw [getLastD_eq_getLast hu_ne, ← h, hsplit]⟩
        · exact ⟨(u, true), by simp [hu_len, huc, huw], by
            simp only [↓reduceIte]; rw [getLastD_eq_getLast hu_ne, ← h, hsplit]⟩
    rw [hbij, Finset.card_product, ih, show ({false, true} : Finset Bool).card = 2 by decide,
      show n + 2 - 1 = (n + 1 - 1) + 1 by omega, pow_succ]

private lemma card_catalanWords_weaklyInc_last_ge_two {n : ℕ} (hn : 1 ≤ n) :
    ((catalanWords n).filter
      (fun w ↦ IsWeaklyInc w ∧ ∃ h : w ≠ [], 2 ≤ w.getLast h)).card = 2 ^ (n - 1) - 1 := by
  have hrep_mem : List.replicate n 1 ∈ (catalanWords n).filter IsWeaklyInc :=
    Finset.mem_filter.mpr ⟨mem_catalanWords_iff.mpr ⟨List.length_replicate,
      ⟨⟨fun _ hx ↦ by simp only [List.mem_replicate] at hx; omega, fun _ hi ↦ by
        simp only [List.length_replicate] at hi; simp [List.getElem_replicate]⟩,
        by obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp⟩⟩,
      fun _ hi ↦ by simp only [List.length_replicate] at hi; simp [List.getElem_replicate]⟩
  have hfilt_eq : (catalanWords n).filter (fun w ↦ IsWeaklyInc w ∧ ∃ h : w ≠ [], 2 ≤ w.getLast h) =
        ((catalanWords n).filter IsWeaklyInc).erase (List.replicate n 1) := by
    ext w; simp only [Finset.mem_filter, Finset.mem_erase, mem_catalanWords_iff]; constructor
    · rintro ⟨⟨hwl, hwc⟩, hww, hne_w, h2⟩; refine ⟨fun hrep ↦ ?_, ⟨hwl, hwc⟩, hww⟩
      have hlast : w.getLast hne_w = 1 := by rw [List.getLast_eq_getElem]; exact
        (List.mem_replicate.mp (by rw [← hrep]; exact List.getElem_mem (by omega))).2
      omega
    · rintro ⟨hne_rep, ⟨hwl, hwc⟩, hww⟩; have hw_ne : w ≠ [] := by intro h; simp [h] at hwl; omega
      refine ⟨⟨hwl, hwc⟩, hww, hw_ne, ?_⟩; by_contra hlt
      have hlast1 : w.getLast hw_ne = 1 := by have := hwc.1.1 _ (List.getLast_mem hw_ne); omega
      have hstep : ∀ i d : ℕ, (hd : i + d < w.length) → w[i] ≤ w[i + d] := fun i d ↦
        Nat.rec (fun _ ↦ le_rfl) (fun d ih hd ↦ le_trans (ih (by omega))
          (by simpa [← add_assoc] using hww (i + d) (by simpa [← add_assoc] using hd))) d
      apply hne_rep; refine List.ext_getElem (by simp [hwl]) fun i hi _ ↦ ?_
      have := hwc.1.1 _ (List.getElem_mem hi)
      have hle' : w[i] ≤ w.getLast hw_ne := le_trans (hstep i (w.length - 1 - i) (by omega))
        (le_of_eq (by rw [List.getLast_eq_getElem]
                      exact getElem_congr_idx (by omega) (by omega) (by omega)))
      rw [List.getElem_replicate]; omega
  rw [hfilt_eq, Finset.card_erase_of_mem hrep_mem, card_catalanWords_weaklyInc hn]

/-! ### Section 2.1: Case `1-32` (`c12 1 3 2 n = Nat.fib (2 * n - 1)`) -/

/-- Characterization of `1-32`-avoiding Catalan words: every strict descent drops to `1`. -/
theorem avoidsVincular12_132_iff {w : List ℕ} (hw : IsCatalanWord w) : AvoidsVincular12 1 3 2 w ↔
      ∀ j : ℕ, (hj : j + 1 < w.length) → w[j + 1] < w[j] → w[j + 1] = 1 := by
  constructor
  · intro hav j hj hdesc; by_contra hne1
    have h2 : 2 ≤ w[j + 1] := by have := hw.1.1 _ (List.getElem_mem hj); omega
    have hj_pos : 0 < j := by
      by_contra hj0; have hjz : j = 0 := (by omega); subst hjz
      have := getElem_zero_of_cat hw (by omega); omega
    have := getElem_zero_of_cat hw (by omega); exact hav ⟨0, j, hj_pos, hj,
      by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> constructor <;> intro <;> omega⟩
  · intro hdesc ⟨i, j, hij, hj, _, _, h02, _, _, h21⟩
    have := hdesc j hj (h21.mpr (by omega)); have := h02.mpr (by omega)
    have := hw.1.1 _ (List.getElem_mem (Nat.lt_trans hij (Nat.lt_of_succ_lt hj))); omega

private lemma c12_132_rec {n : ℕ} (hn : 1 ≤ n) : c12 1 3 2 n = 2 ^ (n - 1) +
      ∑ k ∈ Finset.Icc 2 (n - 1), (2 ^ (k - 1) - 1) * c12 1 3 2 (n - k) := by
  classical
  let P : List ℕ → Prop :=
    fun w ↦ ∀ j : ℕ, (hj : j + 1 < w.length) → w[j + 1] < w[j] → w[j + 1] = 1
  have hfilt_eq : c12 1 3 2 n = ((catalanWords n).filter P).card := congrArg Finset.card (by
    ext w; simp only [mem_catalanAvoid12_iff, Finset.mem_filter, mem_catalanWords_iff]
    exact ⟨fun ⟨hl, hc, ha⟩ ↦ ⟨⟨hl, hc⟩, (avoidsVincular12_132_iff hc).mp ha⟩,
      fun ⟨⟨hl, hc⟩, hp⟩ ↦ ⟨hl, hc, (avoidsVincular12_132_iff hc).mpr hp⟩⟩)
  rw [hfilt_eq, ← Finset.card_filter_add_card_filter_not IsWeaklyInc]; have hwi_sub :
      ((catalanWords n).filter P).filter IsWeaklyInc = (catalanWords n).filter IsWeaklyInc := by
    ext w; simp only [Finset.mem_filter]; exact ⟨fun ⟨⟨hw, _⟩, hwi⟩ ↦ ⟨hw, hwi⟩,
      fun ⟨hw, hwi⟩ ↦ ⟨⟨hw, fun j hj hlt ↦ absurd (hwi j hj) (not_le_of_gt hlt)⟩, hwi⟩⟩
  rw [hwi_sub, card_catalanWords_weaklyInc hn]; congr 1
  let T := ((catalanWords n).filter P).filter (fun w ↦ ¬ IsWeaklyInc w)
  let firstDesc (w : List ℕ) : ℕ :=
    minIdx (n - 1) (fun j ↦ ∃ hj : j + 1 < w.length, w[j + 1] < w[j]) + 1
  have hex : ∀ w ∈ T, ∃ j < n - 1, ∃ hj : j + 1 < w.length, w[j + 1] < w[j] := fun w hw ↦ by
    dsimp only [T] at hw; rw [Finset.mem_filter, Finset.mem_filter, mem_catalanWords_iff] at hw
    have hnot := hw.2; simp only [IsWeaklyInc, not_forall, not_le] at hnot
    obtain ⟨j₀, hj₀, hlt₀⟩ := hnot; exact ⟨j₀, by omega, hj₀, hlt₀⟩
  have hfiber : T.card = ∑ k ∈ Finset.Icc 2 (n - 1),
      (T.filter (fun w ↦ firstDesc w = k)).card := Finset.card_eq_sum_card_fiberwise fun w hw ↦ by
    obtain ⟨_, ⟨_, hm_desc⟩, _⟩ := minIdx_spec (hex w hw)
    have hw' : w ∈ T := hw; dsimp only [T] at hw'
    rw [Finset.mem_filter, Finset.mem_filter, mem_catalanWords_iff] at hw'
    have : 0 < minIdx (n - 1) (fun j ↦ ∃ hj : j + 1 < w.length, w[j + 1] < w[j]) := by
      by_contra h0
      have hz : minIdx (n - 1) (fun j ↦ ∃ hj : j + 1 < w.length, w[j + 1] < w[j]) = 0 := by omega
      have hdesc0 : w[1] < w[0] := by simpa [hz] using hm_desc
      have hw0 : w[0]'(by omega) = 1 := getElem_zero_of_cat hw'.1.1.2 (by omega)
      have hw1 : 1 ≤ w[1]'(by omega) := hw'.1.1.2.1.1 _ (List.getElem_mem (by omega)); omega
    rw [Finset.mem_coe, Finset.mem_Icc]; dsimp only [firstDesc]; omega
  rw [hfiber]; refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_Icc] at hk
  have hbij : (T.filter (fun w ↦ firstDesc w = k)).card =
      (((catalanWords k).filter (fun u ↦ IsWeaklyInc u ∧ ∃ h : u ≠ [], 2 ≤ u.getLast h)) ×ˢ
        (catalanAvoid12 1 3 2 (n - k))).card := by
    refine (Finset.card_bij (fun p _ ↦ p.1 ++ p.2) ?_ ?_ ?_).symm
    · rintro ⟨u, v⟩ huv; simp only [Finset.mem_product, Finset.mem_filter,
        mem_catalanWords_iff, mem_catalanAvoid12_iff] at huv
      obtain ⟨⟨⟨hul, huc⟩, huw, hu_ne, hu_last⟩, ⟨hvl, hvc, hva⟩⟩ := huv
      have hv_ne : v ≠ [] := by intro h; simp [h] at hvl; omega
      have hlen_uv : (u ++ v).length = n := by simp [hul, hvl]; omega
      have hdesc_junc : (u ++ v)[k]'(by omega) < (u ++ v)[k - 1]'(by omega) := by
        have h1 : (u ++ v)[k - 1]'(by omega) = u[k - 1]'(by omega) :=
          List.getElem_append_left (by omega)
        have hu_l : u[k - 1]'(by omega) = u.getLast hu_ne := by
          rw [List.getLast_eq_getElem]; exact getElem_congr_idx (by omega) (by omega) (by omega)
        rw [h1, getElem_append_right_eq k 0 (by omega) (by omega) (List.length_pos_iff.mpr hv_ne),
          hu_l, ← List.head_eq_getElem_zero hv_ne, hvc.2 hv_ne]; omega
      have hmin : minIdx (n - 1) (fun j ↦ ∃ hj : j + 1 < (u ++ v).length,
          (u ++ v)[j + 1] < (u ++ v)[j]) = k - 1 :=
        minIdx_eq_of (by omega) ⟨by omega, by
          rw [getElem_congr_idx (show k - 1 + 1 = k by omega) (by omega) (by omega)]
          exact hdesc_junc⟩ fun j hj ⟨_, hdesc⟩ ↦ by
          have hj1 : j + 1 < u.length := by omega
          rw [List.getElem_append_left hj1, List.getElem_append_left (Nat.lt_of_succ_lt hj1)]
            at hdesc; exact absurd (huw j hj1) (not_le_of_gt hdesc)
      dsimp only [T]; simp only [Finset.mem_filter, mem_catalanWords_iff]
      refine ⟨⟨⟨⟨hlen_uv, isCatalanWord_append_catalan huc hvc hu_ne⟩, pairwise_append
        (R := fun x y ↦ y < x → y = 1) (fun j hj hlt ↦ absurd (huw j hj) (not_le_of_gt hlt))
        ((avoidsVincular12_132_iff hvc).mp hva) (fun _ hv_ne _ ↦ hvc.2 hv_ne)⟩, fun hwi ↦ ?_⟩,
        by simp only [firstDesc, hmin]; omega⟩
      have hstep0 := hwi (k - 1) (by omega)
      rw [getElem_congr_idx (show k - 1 + 1 = k by omega) (by omega) (by omega)] at hstep0; omega
    · rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
      simp only [Finset.mem_product, Finset.mem_filter, mem_catalanWords_iff] at h₁ h₂
      have hu : u₁ = u₂ := List.append_inj_left heq (by omega); subst hu
      exact Prod.ext rfl (List.append_inj_right heq rfl)
    · intro w hw; obtain ⟨hwT, hfd⟩ := Finset.mem_filter.mp hw
      obtain ⟨_, hm_p, hm_min⟩ := minIdx_spec (hex w hwT)
      dsimp only [T] at hwT; simp only [Finset.mem_filter, mem_catalanWords_iff] at hwT
      obtain ⟨⟨⟨hwl, hwc⟩, hwp⟩, _⟩ := hwT
      have hm_eq : minIdx (n - 1) (fun j ↦ ∃ hj : j + 1 < w.length, w[j + 1] < w[j]) = k - 1 := by
        change firstDesc w - 1 = k - 1; rw [hfd]
      rw [hm_eq] at hm_p hm_min; obtain ⟨hm_len, hm_desc⟩ := hm_p
      have hwk_lt : k < w.length := by omega
      have hwk1 : w[k]'hwk_lt = 1 := by
        have h1 := hwp (k - 1) hm_len hm_desc
        rwa [getElem_congr_idx (by omega) hm_len hwk_lt] at h1
      have hdesc_k : w[k]'hwk_lt < w[k - 1]'(by omega) := by
        rwa [getElem_congr_idx (by omega) hm_len hwk_lt] at hm_desc
      have hu_ne : w.take k ≠ [] := fun h ↦ by
        have := congrArg List.length h; simp only [List.length_take, List.length_nil] at this; omega
      have hv_cat : IsCatalanWord (w.drop k) := ⟨isStepWord_drop hwc.1 k, fun _ ↦ by
        rw [List.head_eq_getElem_zero, getElem_drop_eq (add_zero k) (by omega)]; exact hwk1⟩
      refine ⟨(w.take k, w.drop k), ?_, List.take_append_drop k w⟩
      simp only [Finset.mem_product, Finset.mem_filter, mem_catalanWords_iff,
        mem_catalanAvoid12_iff]
      refine ⟨⟨⟨List.length_take_of_le (by omega), isCatalanWord_take hwc (by omega)⟩,
          fun i hi ↦ ?_, hu_ne, ?_⟩, ⟨by simp [List.length_drop, hwl], hv_cat,
          (avoidsVincular12_132_iff hv_cat).mpr fun j hj hdesc ↦ ?_⟩⟩
      · have hik : i + 1 < k ∧ i + 1 < w.length := by simpa [List.length_take] using hi
        rw [List.getElem_take, List.getElem_take]; by_contra hlt
        exact hm_min i (by omega) ⟨by omega, by omega⟩
      · rw [List.getLast_eq_getElem]
        have hlt : (w.take k).length = k := List.length_take_of_le (by omega)
        simp only [hlt, List.getElem_take]; omega
      · have hj' : k + j + 1 < w.length := by simp only [List.length_drop] at hj; omega
        rw [getElem_drop_eq (i := j + 1) (show k + (j + 1) = k + j + 1 by omega) hj',
          getElem_drop_eq (i := j) rfl (by omega)] at hdesc
        rw [getElem_drop_eq (i := j + 1) (show k + (j + 1) = k + j + 1 by omega) hj']
        exact hwp (k + j) hj' hdesc
  rw [hbij, Finset.card_product, card_catalanWords_weaklyInc_last_ge_two (by omega)]; rfl

private lemma sum_fib_two_mul_sub_one :
    ∀ m : ℕ, ∑ r ∈ Finset.Icc 1 m, Nat.fib (2 * r - 1) = Nat.fib (2 * m)
  | 0 => by simp | m + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega), sum_fib_two_mul_sub_one m,
      show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) = 2 * m + 2 by omega,
      Nat.fib_add_two]

/-- Enumeration of `1-32`-avoiding Catalan words by odd Fibonacci numbers:
`c_n(1-32) = F_{2n - 1}` for all `n ≥ 1`. -/
theorem c12_132_eq_fib {n : ℕ} (hn : 1 ≤ n) : c12 1 3 2 n = Nat.fib (2 * n - 1) := by
  have hstep : ∀ m : ℕ, 1 ≤ m →
      c12 1 3 2 (m + 2) = 2 * c12 1 3 2 (m + 1) + ∑ r ∈ Finset.Icc 1 m, c12 1 3 2 r := by
    intro m hm; rw [c12_132_rec (by omega), c12_132_rec (by omega),
      show m + 2 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega]
    have hsplit : ∑ k ∈ Finset.Icc 2 (m + 1), (2 ^ (k - 1) - 1) * c12 1 3 2 (m + 2 - k) =
        c12 1 3 2 m + ∑ j ∈ Finset.Icc 2 m, (2 ^ j - 1) * c12 1 3 2 (m + 1 - j) := by
      rw [sum_Icc_shift_one hm (fun k ↦ (2 ^ (k - 1) - 1) * c12 1 3 2 (m + 2 - k)),
        show (2 ^ (2 - 1) - 1) * c12 1 3 2 (m + 2 - 2) = c12 1 3 2 m by simp]; congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_Icc] at hj
      rw [show j + 1 - 1 = j by omega, show m + 2 - (j + 1) = m + 1 - j by omega]
    have hsum_j : ∑ j ∈ Finset.Icc 2 m, (2 ^ j - 1) * c12 1 3 2 (m + 1 - j) =
        2 * (∑ j ∈ Finset.Icc 2 m, (2 ^ (j - 1) - 1) * c12 1 3 2 (m + 1 - j)) +
          ∑ j ∈ Finset.Icc 2 m, c12 1 3 2 (m + 1 - j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_Icc] at hj
      have := Nat.one_le_pow (j - 1) 2 (by omega)
      have h2j : 2 ^ j = 2 * 2 ^ (j - 1) := by rw [← pow_succ', show j - 1 + 1 = j by omega]
      rw [show 2 ^ j - 1 = 2 * (2 ^ (j - 1) - 1) + 1 by omega]; ring
    have hrev : c12 1 3 2 m + ∑ j ∈ Finset.Icc 2 m, c12 1 3 2 (m + 1 - j) =
        ∑ r ∈ Finset.Icc 1 m, c12 1 3 2 r := by
      have h1m : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1m, Finset.sum_insert (by simp [show ¬ m ≤ m - 1 by omega])]; congr 1
      exact Finset.sum_bij (fun j _ ↦ m + 1 - j)
        (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
        (fun j₁ h₁ j₂ h₂ h ↦ by simp only [Finset.mem_Icc] at h₁ h₂; omega)
        (fun r hr ↦ by simp only [Finset.mem_Icc] at hr; exact ⟨m + 1 - r,
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩) (fun _ _ ↦ rfl)
    rw [hsplit, hsum_j, show 2 ^ (m + 1) = 2 * 2 ^ m by rw [← pow_succ']]; linarith [hrev]
  revert hn; induction n using Nat.strong_induction_on with | ind n ih =>
    intro hn; rcases eq_or_lt_of_le hn with rfl | hn2
    · have hc1 : c12 1 3 2 1 = 1 := (by decide); simp [hc1]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn2) with rfl | hn3
      · have hc2 : c12 1 3 2 2 = 2 := (by decide); simp [hc2, Nat.fib_add_two]
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        rw [hstep m (by omega), ih (m + 1) (by omega) (by omega), Finset.sum_congr rfl fun r hr ↦
            ih r (by simp only [Finset.mem_Icc] at hr; omega) (Finset.mem_Icc.mp hr).1,
          sum_fib_two_mul_sub_one m, show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
          show 2 * (m + 2) - 1 = 2 * m + 3 by omega, Nat.fib_add_two (n := 2 * m + 1),
          Nat.fib_add_two (n := 2 * m)]; ring

/-! ### Shared first-return-to-`1` decompositions -/

private lemma card_split_head_one_two {n : ℕ} (hn : 2 ≤ n) (P : List ℕ → Prop) [DecidablePred P]
    (hcons : ∀ v, v.length = n - 1 → IsCatalanWord v → (P (1 :: v) ↔ P v)) :
    ((catalanWords n).filter P).card = ((catalanWords (n - 1)).filter P).card +
      ((catalanWords n).filter (fun w ↦ P w ∧ w[1]? = some 2)).card := by
  rw [← Finset.card_filter_add_card_filter_not (fun w ↦ w[1]? = some 1)]; congr 1
  · refine Finset.card_bij (fun w _ ↦ w.drop 1) ?_ ?_ ?_
    · intro w hw; simp only [Finset.mem_filter, mem_catalanWords_iff] at hw
      obtain ⟨⟨⟨hwl, hwc⟩, hwp⟩, hw1⟩ := hw; have hw1' := List.getElem?_eq_some_iff.mp hw1
      have hv : IsCatalanWord (w.drop 1) := ⟨isStepWord_drop hwc.1 1, fun _ ↦ by
        rw [List.head_eq_getElem_zero, getElem_drop_eq (add_zero 1) hw1'.1]; exact hw1'.2⟩
      exact Finset.mem_filter.mpr ⟨mem_catalanWords_iff.mpr ⟨by simp [hwl], hv⟩,
        (hcons _ (by simp [hwl]) hv).mp (by
          rwa [cons_one_drop_one_eq (by intro h; simp [h] at hwl; omega) hwc])⟩
    · intro w₁ h₁ w₂ h₂ heq; simp only [Finset.mem_filter, mem_catalanWords_iff] at h₁ h₂
      rw [← cons_one_drop_one_eq (by intro h; simp [h] at h₁) h₁.1.1.2,
        ← cons_one_drop_one_eq (by intro h; simp [h] at h₂) h₂.1.1.2, heq]
    · intro v hv; simp only [Finset.mem_filter, mem_catalanWords_iff] at hv
      obtain ⟨⟨hvl, hvc⟩, hvp⟩ := hv; have hv_ne : v ≠ [] := by intro h; simp [h] at hvl; omega
      have hv0 : v[0]'(by omega) = 1 := getElem_zero_of_cat hvc (by omega)
      refine ⟨1 :: v, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_catalanWords_iff.mpr
        ⟨by simp [hvl]; omega, isCatalanWord_cons_one hv_ne hvc⟩, (hcons v hvl hvc).mpr hvp⟩,
        by simp [List.getElem?_eq_some_iff, hvl, hv0]; omega⟩, rfl⟩
  · congr 1; ext w; simp only [Finset.mem_filter, mem_catalanWords_iff]; constructor
    · rintro ⟨⟨⟨hwl, hwc⟩, hwp⟩, hne1⟩
      have h0 := getElem_zero_of_cat hwc (by omega)
      have h1 := hwc.1.1 _ (List.getElem_mem (by omega : 1 < w.length))
      have h2 : w[1]'(by omega) ≤ w[0]'(by omega) + 1 := by simpa using hwc.1.2 0 (by omega)
      have hne : w[1]'(by omega) ≠ 1 := fun h ↦ hne1 (List.getElem?_eq_some_iff.mpr ⟨by omega, h⟩)
      exact ⟨⟨hwl, hwc⟩, hwp, List.getElem?_eq_some_iff.mpr ⟨by omega, by omega⟩⟩
    · rintro ⟨⟨hwl, hwc⟩, hwp, hw2⟩; have hw2' := List.getElem?_eq_some_iff.mp hw2
      exact ⟨⟨⟨hwl, hwc⟩, hwp⟩, fun hw1 ↦ by have hw1' := List.getElem?_eq_some_iff.mp hw1; omega⟩

private lemma card_split_at_second_one {n : ℕ} (hn : 2 ≤ n)
    (P Q₀ Q₁ Q₂ : List ℕ → Prop)
    [DecidablePred P] [DecidablePred Q₀] [DecidablePred Q₁] [DecidablePred Q₂]
    (hno_fwd : ∀ w, w.length = n → IsCatalanWord w → P w → w[1]? = some 2 → 1 ∉ w.drop 1 →
      (∀ x ∈ w.drop 1, 2 ≤ x) → IsCatalanWord ((w.drop 1).map (· - 1)) →
      Q₀ ((w.drop 1).map (· - 1)))
    (hno_bwd : ∀ u, u.length = n - 1 → IsCatalanWord u → Q₀ u → P (1 :: u.map (· + 1)))
    (hret_fwd : ∀ w, w.length = n → IsCatalanWord w → P w → w[1]? = some 2 →
      ∀ k ∈ Finset.Icc 2 (n - 1), w[k]? = some 1 → (∀ j, 1 ≤ j → j < k → w[j]? ≠ some 1) →
      (∀ x ∈ (w.take k).drop 1, 2 ≤ x) → IsCatalanWord (((w.take k).drop 1).map (· - 1)) →
      IsCatalanWord (w.drop k) → Q₁ (((w.take k).drop 1).map (· - 1)) ∧ Q₂ (w.drop k))
    (hret_bwd : ∀ k ∈ Finset.Icc 2 (n - 1), ∀ u v,
      u.length = k - 1 → IsCatalanWord u → Q₁ u → v.length = n - k → IsCatalanWord v → Q₂ v →
      P ((1 :: u.map (· + 1)) ++ v)) :
    ((catalanWords n).filter (fun w ↦ P w ∧ w[1]? = some 2)).card =
      ((catalanWords (n - 1)).filter Q₀).card + ∑ k ∈ Finset.Icc 2 (n - 1),
          ((catalanWords (k - 1)).filter Q₁).card * ((catalanWords (n - k)).filter Q₂).card := by
  let S := (catalanWords n).filter (fun w ↦ P w ∧ w[1]? = some 2)
  change S.card = _; rw [← Finset.card_filter_add_card_filter_not (fun w ↦ 1 ∉ w.drop 1)]; congr 1
  · refine (Finset.card_bij (fun u _ ↦ 1 :: u.map (· + 1)) ?_ ?_ ?_).symm
    · intro u hu; simp only [Finset.mem_filter, mem_catalanWords_iff] at hu
      obtain ⟨⟨hul, huc⟩, huq⟩ := hu; have hu0 := getElem_zero_of_cat huc (by omega)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_catalanWords_iff.mpr
        ⟨by simp [hul]; omega, isCatalanWord_cons_map_add_one huc⟩, hno_bwd u hul huc huq,
        List.getElem?_eq_some_iff.mpr ⟨by simp [hul]; omega, by simp [hu0]⟩⟩, by
        simp only [List.drop_succ_cons, List.drop_zero, List.mem_map]
        rintro ⟨x, hx, _⟩; have := huc.1.1 x hx; omega⟩
    · intro u₁ _ u₂ _ heq; rw [← map_add_sub_cancel (w := u₁) (c := 1),
        ← map_add_sub_cancel (w := u₂) (c := 1), (List.cons.inj heq).2]
    · intro w hw; dsimp only [S] at hw; simp only [Finset.mem_filter, mem_catalanWords_iff] at hw
      obtain ⟨⟨⟨hwl, hwc⟩, hwp, hw2⟩, hno1⟩ := hw
      have hpos : ∀ x ∈ w.drop 1, 2 ≤ x := fun x hx ↦ by
        have := hwc.1.1 x (List.mem_of_mem_drop hx); have : x ≠ 1 := fun h ↦ hno1 (h ▸ hx); omega
      have hcat : IsCatalanWord ((w.drop 1).map (· - 1)) :=
        isCatalanWord_map_sub (isStepWord_drop hwc.1 1) hpos fun _ ↦ by
          have hw2' := List.getElem?_eq_some_iff.mp hw2
          rw [List.head_eq_getElem_zero, getElem_drop_eq (add_zero 1) hw2'.1]; exact hw2'.2
      refine ⟨(w.drop 1).map (· - 1), Finset.mem_filter.mpr ⟨mem_catalanWords_iff.mpr
        ⟨by simp [hwl], hcat⟩, hno_fwd w hwl hwc hwp hw2 hno1 hpos hcat⟩, by
        rw [map_sub_add_cancel fun x hx ↦ le_trans (by omega) (hpos x hx)]
        exact cons_one_drop_one_eq (by intro h; simp [h] at hwl; omega) hwc⟩
  · let T := S.filter (fun w ↦ ¬ 1 ∉ w.drop 1)
    let retIdx (w : List ℕ) : ℕ := minIdx n (fun j ↦ 1 ≤ j ∧ w[j]? = some 1)
    have h_ex : ∀ w ∈ T, ∃ j < n, 1 ≤ j ∧ w[j]? = some 1 := fun w hw ↦ by
      dsimp only [T, S] at hw; rw [Finset.mem_filter, Finset.mem_filter, mem_catalanWords_iff] at hw
      obtain ⟨⟨⟨hwl, _⟩, _, _⟩, hmem1⟩ := hw; rw [not_not] at hmem1
      obtain ⟨i, hi, hi1⟩ := List.getElem_of_mem hmem1
      have hi' : 1 + i < w.length := by simp only [List.length_drop] at hi; omega
      exact ⟨1 + i, by omega, by omega,
        List.getElem?_eq_some_iff.mpr ⟨hi', by rw [← getElem_drop_eq (i := i) rfl hi']; exact hi1⟩⟩
    have hfiber : T.card = ∑ k ∈ Finset.Icc 2 (n - 1), (T.filter (fun w ↦ retIdx w = k)).card :=
      Finset.card_eq_sum_card_fiberwise fun w hw ↦ by
        obtain ⟨_, ⟨_, hm_w⟩, _⟩ := minIdx_spec (h_ex w hw)
        have hw' : w ∈ T := hw; dsimp only [T, S] at hw'
        rw [Finset.mem_filter, Finset.mem_filter] at hw'
        have : minIdx n (fun j ↦ 1 ≤ j ∧ w[j]? = some 1) ≠ 1 := fun h1 ↦ by
          rw [h1, hw'.1.2.2] at hm_w; simp at hm_w
        rw [Finset.mem_coe, Finset.mem_Icc]; dsimp only [retIdx]; omega
    rw [hfiber]; refine Finset.sum_congr rfl fun k hk ↦ ?_; have hk' := Finset.mem_Icc.mp hk
    have hbij : (T.filter (fun w ↦ retIdx w = k)).card =
        (((catalanWords (k - 1)).filter Q₁) ×ˢ ((catalanWords (n - k)).filter Q₂)).card := by
      refine (Finset.card_bij (fun p _ ↦ (1 :: p.1.map (· + 1)) ++ p.2) ?_ ?_ ?_).symm
      · rintro ⟨u, v⟩ huv; simp only [Finset.mem_product, Finset.mem_filter,
          mem_catalanWords_iff] at huv
        obtain ⟨⟨⟨hul, huc⟩, hq1⟩, ⟨⟨hvl, hvc⟩, hq2⟩⟩ := huv; let w := (1 :: u.map (· + 1)) ++ v
        have hu0 := getElem_zero_of_cat huc (by omega)
        have hv0 := getElem_zero_of_cat hvc (by omega)
        have hpref_len : (1 :: u.map (· + 1)).length = k := by simp [hul]; omega
        have hwl : w.length = n := by simp [w, hvl]; omega
        have hw2 : w[1]? = some 2 := List.getElem?_eq_some_iff.mpr ⟨by omega, by
          dsimp only [w]; rw [List.getElem_append_left (by omega)]; simp [hu0]⟩
        have hwk1 : w[k]? = some 1 := List.getElem?_eq_some_iff.mpr ⟨by omega, by
          dsimp only [w]; rw [getElem_append_right_eq k 0 (by omega) (by omega) (by omega), hv0]⟩
        have hmin : retIdx w = k :=
          minIdx_eq_of (by omega) ⟨by omega, hwk1⟩ fun j hj ⟨hj1, hjw⟩ ↦ by
            obtain ⟨hy_lt, hy⟩ := List.getElem?_eq_some_iff.mp hjw
            rw [show w[j]'hy_lt = (1 :: u.map (· + 1))[j]'(by omega) from
              List.getElem_append_left (by omega)] at hy
            obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
            simp only [List.getElem_cons_succ, List.getElem_map] at hy
            have := huc.1.1 u[j'] (List.getElem_mem (by omega)); omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨mem_catalanWords_iff.mpr ⟨hwl, isCatalanWord_append_catalan
            (isCatalanWord_cons_map_add_one huc) hvc (by simp)⟩,
          hret_bwd k hk u v hul huc hq1 hvl hvc hq2, hw2⟩, by
          rw [not_not, show w.drop 1 = u.map (· + 1) ++ v by simp [w]]
          exact List.mem_append_right _ (by rw [← hv0]; exact List.getElem_mem (by omega))⟩, hmin⟩
      · rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
        simp only [Finset.mem_product, Finset.mem_filter, mem_catalanWords_iff] at h₁ h₂
        have hp := List.append_inj_left heq (by simp [h₁.1.1.1, h₂.1.1.1])
        have hv := List.append_inj_right heq (by simp [h₁.1.1.1, h₂.1.1.1])
        rw [← map_add_sub_cancel (w := u₁) (c := 1), ← map_add_sub_cancel (w := u₂) (c := 1),
          (List.cons.inj hp).2]; exact Prod.ext rfl hv
      · intro w hw; obtain ⟨hwT, hret⟩ := Finset.mem_filter.mp hw
        obtain ⟨_, ⟨_, hm_w⟩, hm_min⟩ := minIdx_spec (h_ex w hwT)
        dsimp only [T, S] at hwT; simp only [Finset.mem_filter, mem_catalanWords_iff] at hwT
        obtain ⟨⟨⟨hwl, hwc⟩, hwp, hw2⟩, _⟩ := hwT
        have hm_eq : minIdx n (fun j ↦ 1 ≤ j ∧ w[j]? = some 1) = k := hret
        rw [hm_eq] at hm_w hm_min; have hprev : ∀ j, 1 ≤ j → j < k → w[j]? ≠ some 1 :=
          fun j hj1 hjk hjw ↦ hm_min j hjk ⟨hj1, hjw⟩
        have hpos : ∀ x ∈ (w.take k).drop 1, 2 ≤ x := fun x hx ↦ by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
          have hj1 : 1 + j < (w.take k).length := by simp only [List.length_drop] at hj; omega
          have hjw : 1 + j < k ∧ 1 + j < w.length := by simpa [List.length_take] using hj1
          rw [getElem_drop_eq (i := j) rfl hj1, List.getElem_take]
          have := hwc.1.1 _ (List.getElem_mem hjw.2); have : w[1 + j] ≠ 1 :=
            fun h ↦ hprev (1 + j) (by omega) hjw.1 (List.getElem?_eq_some_iff.mpr ⟨hjw.2, h⟩)
          omega
        have hu_cat : IsCatalanWord (((w.take k).drop 1).map (· - 1)) :=
          isCatalanWord_map_sub (isStepWord_drop (isStepWord_take hwc.1 k) 1) hpos fun _ ↦ by
            have hw2' := List.getElem?_eq_some_iff.mp hw2
            rw [List.head_eq_getElem_zero, getElem_drop_eq (i := 0) (add_zero 1)
              (by simp [hwl]; omega), List.getElem_take]; exact hw2'.2
        have hwk' := List.getElem?_eq_some_iff.mp hm_w
        have hv_cat : IsCatalanWord (w.drop k) := ⟨isStepWord_drop hwc.1 k, fun _ ↦ by
          rw [List.head_eq_getElem_zero, getElem_drop_eq (add_zero k) hwk'.1]; exact hwk'.2⟩
        obtain ⟨hq1, hq2⟩ := hret_fwd w hwl hwc hwp hw2 k hk hm_w hprev hpos hu_cat hv_cat
        refine ⟨(((w.take k).drop 1).map (· - 1), w.drop k), ?_, by
          rw [map_sub_add_cancel fun x hx ↦ le_trans (by omega) (hpos x hx), cons_one_drop_one_eq
            (by intro h; have := congrArg List.length h; simp [hwl] at this; omega)
            (isCatalanWord_take hwc (by omega)), List.take_append_drop]⟩
        simp only [Finset.mem_product, Finset.mem_filter, mem_catalanWords_iff]
        exact ⟨⟨⟨by simp [hwl]; omega, hu_cat⟩, hq1⟩, ⟨⟨by simp [hwl], hv_cat⟩, hq2⟩⟩
    rw [hbij, Finset.card_product]

/-! ### Section 2.1: Level-free Catalan words and case `1-22` -/

/-- The number of level-free Catalan words of length `n ≥ 1` equals `Nat.motzkin (n - 1)`. -/
theorem card_catalanWords_avoidsLevels_eq_motzkin {n : ℕ} (hn : 1 ≤ n) :
    ((catalanWords n).filter AvoidsLevels).card = Nat.motzkin (n - 1) := by
  let f (m : ℕ) : ℕ := ((catalanWords (m + 1)).filter AvoidsLevels).card
  have hf : ∀ m : ℕ, f m = Nat.motzkin m := by
    refine Nat.eq_motzkin_of_rec (by decide) (by decide) fun m ↦ ?_; dsimp only [f]
    have hsplit_eq : (catalanWords (m + 3)).filter AvoidsLevels =
        (catalanWords (m + 3)).filter (fun w ↦ AvoidsLevels w ∧ w[1]? = some 2) := by
      ext w; simp only [Finset.mem_filter, mem_catalanWords_iff]
      refine ⟨fun ⟨⟨hwl, hwc⟩, hwa⟩ ↦
          ⟨⟨hwl, hwc⟩, hwa, List.getElem?_eq_some_iff.mpr ⟨by omega, ?_⟩⟩,
        fun ⟨hw, hwa, _⟩ ↦ ⟨hw, hwa⟩⟩
      have h0 : w[0]'(by omega) = 1 := getElem_zero_of_cat hwc (by omega)
      have h1p : 1 ≤ w[1]'(by omega) := hwc.1.1 _ (List.getElem_mem (by omega))
      have h1s : w[1]'(by omega) ≤ w[0]'(by omega) + 1 := by simpa using hwc.1.2 0 (by omega)
      have hne : w[0]'(by omega) ≠ w[1]'(by omega) := by simpa using hwa 0 (by omega)
      omega
    rw [hsplit_eq]; have hrec := card_split_at_second_one (n := m + 3) (by omega)
      AvoidsLevels AvoidsLevels AvoidsLevels AvoidsLevels
      (fun w _ hwc hwa _ _ _ _ ↦ (avoidsLevels_map_sub fun x hx ↦
        hwc.1.1 x (List.mem_of_mem_drop hx)).mpr (avoidsLevels_drop hwa 1))
      (fun u _ huc hua ↦ avoidsLevels_cons_one_map_add_one huc hua)
      (fun w _ _ hwa _ k _ _ _ hpos _ _ ↦
        ⟨(avoidsLevels_map_sub fun x hx ↦ le_trans (by omega) (hpos x hx)).mpr
            (avoidsLevels_drop (fun i hi ↦ by
              have hik : i + 1 < k ∧ i + 1 < w.length := by simpa [List.length_take] using hi
              rw [List.getElem_take, List.getElem_take]; exact hwa i hik.2) 1),
          avoidsLevels_drop hwa k⟩)
      (fun k hk u v hul huc hua _ hvc hva ↦
        pairwise_append (avoidsLevels_cons_one_map_add_one huc hua) hva fun hu_ne hv_ne ↦ by
          rw [hvc.2 hv_ne]; cases u with
          | nil => rw [Finset.mem_Icc] at hk; simp at hul; omega
          | cons a us =>
            have hm : (1 :: (a :: us).map (· + 1)).getLast hu_ne ∈ (a :: us).map (· + 1) := by
              rw [List.getLast_cons (by simp)]; exact List.getLast_mem (by simp)
            obtain ⟨x, hx, _⟩ := List.mem_map.mp hm; have := huc.1.1 x hx; omega)
    rw [hrec, show m + 3 - 1 = m + 2 by omega]; congr 1
    exact Finset.sum_bij (fun k _ ↦ k - 2)
      (fun k hk ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega)
      (fun k₁ h₁ k₂ h₂ h ↦ by simp only [Finset.mem_Icc] at h₁ h₂; omega)
      (fun j hj ↦ by simp only [Finset.mem_range] at hj; exact ⟨j + 2, Finset.mem_Icc.mpr
        ⟨by omega, by omega⟩, by omega⟩)
      (fun k hk ↦ by simp only [Finset.mem_Icc] at hk; rw [show k - 1 = (k - 2) + 1 by omega,
        show m + 3 - k = (m - (k - 2)) + 1 by omega])
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; simpa using hf m

/-- Characterization of `1-22`-avoiding Catalan words: every adjacent level `w[j] = w[j + 1]`
has value `1`. -/
theorem avoidsVincular12_122_iff {w : List ℕ} (hw : IsCatalanWord w) : AvoidsVincular12 1 2 2 w ↔
      ∀ j : ℕ, (hj : j + 1 < w.length) → w[j] = w[j + 1] → w[j] = 1 := by
  constructor
  · intro hav j hj hlev; by_contra hne1
    have h2 : 2 ≤ w[j] := by have := hw.1.1 _ (List.getElem_mem (Nat.lt_of_succ_lt hj)); omega
    have hj_pos : 0 < j := by
      by_contra hj0
      have hjz : j = 0 := by omega
      subst hjz
      have := getElem_zero_of_cat hw (by omega)
      omega
    have hw0 : w[0]'(by omega) = 1 := getElem_zero_of_cat hw (by omega)
    exact hav ⟨0, j, hj_pos, hj,
      by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> constructor <;> intro <;> omega⟩
  · intro hlev ⟨i, j, hij, hj, h01, _, _, _, _, _⟩
    have := h01.mpr (by omega); have := hlev j hj (by omega)
    have := hw.1.1 _ (List.getElem_mem (Nat.lt_trans hij (Nat.lt_of_succ_lt hj))); omega

/-- Enumeration of `1-22`-avoiding Catalan words by Motzkin numbers:
`c_n(1-22) = M_n` for all `n ≥ 1`. -/
theorem c12_122_eq_motzkin {n : ℕ} (hn : 1 ≤ n) : c12 1 2 2 n = Nat.motzkin n := by
  revert hn; induction n using Nat.strong_induction_on with | ind n ih =>
    intro hn; rcases eq_or_lt_of_le hn with rfl | hn2
    · have hc1 : c12 1 2 2 1 = 1 := (by decide); simp [hc1]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn2) with rfl | hn3
      · have hc2 : c12 1 2 2 2 = 2 := (by decide); simp [hc2, Nat.motzkin_two]
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
        have hsplit := card_split_head_one_two (n := m + 3) (by omega) (AvoidsVincular12 1 2 2)
          (fun v hvl hvc ↦ by
            have hv_ne : v ≠ [] := by intro h; simp [h] at hvl
            rw [avoidsVincular12_122_iff (isCatalanWord_cons_one hv_ne hvc),
              avoidsVincular12_122_iff hvc]; constructor
            · intro h j hj heq; simpa [List.getElem_cons_succ] using
                h (j + 1) (by simpa using hj) (by simpa [List.getElem_cons_succ] using heq)
            · exact fun h j hj heq ↦ by
                cases j with | zero => rfl | succ j' =>
                  simpa [List.getElem_cons_succ] using
                    h j' (by simpa using hj) (by simpa [List.getElem_cons_succ] using heq))
        have hrec := card_split_at_second_one (n := m + 3) (by omega) (AvoidsVincular12 1 2 2)
          AvoidsLevels AvoidsLevels (AvoidsVincular12 1 2 2)
          (fun w _ hwc hwa _ _ hpos _ ↦ by
            rw [avoidsLevels_map_sub fun x hx ↦ le_trans (by omega) (hpos x hx)]; intro i hi
            have hi' : 1 + (i + 1) < w.length := by simp only [List.length_drop] at hi; omega
            rw [getElem_drop_eq (i := i) rfl (by omega),
              getElem_drop_eq (i := i + 1) (show 1 + (i + 1) = (1 + i) + 1 by omega) hi']
            intro heq; have h1 := (avoidsVincular12_122_iff hwc).mp hwa (1 + i) hi' heq
            have := hpos w[1 + i] (by rw [← getElem_drop_eq (i := i) rfl (by omega)]
                                      exact List.getElem_mem (Nat.lt_of_succ_lt hi)); omega)
          (fun u _ huc hua ↦
            (avoidsVincular12_122_iff (isCatalanWord_cons_map_add_one huc)).mpr fun j hj heq ↦
              absurd heq (avoidsLevels_cons_one_map_add_one huc hua j hj))
          (fun w _ hwc hwa _ k hk _ hprev hpos _ hv_cat ↦ by
            rw [Finset.mem_Icc] at hk
            refine ⟨(avoidsLevels_map_sub fun x hx ↦ le_trans (by omega) (hpos x hx)).mpr
              fun i hi ↦ ?_, (avoidsVincular12_122_iff hv_cat).mpr fun j hj heq ↦ ?_⟩
            · have hi' : 1 + (i + 1) < (w.take k).length := by
                simp only [List.length_drop] at hi; omega
              have hjw : 1 + (i + 1) < k ∧ 1 + (i + 1) < w.length := by
                simpa [List.length_take] using hi'
              rw [getElem_drop_eq (i := i) rfl (by omega), getElem_drop_eq (i := i + 1)
                (show 1 + (i + 1) = (1 + i) + 1 by omega) hi', List.getElem_take, List.getElem_take]
              intro heq; have h1 := (avoidsVincular12_122_iff hwc).mp hwa (1 + i) hjw.2 heq
              exact absurd (List.getElem?_eq_some_iff.mpr ⟨by omega, h1⟩)
                (hprev (1 + i) (by omega) (by omega))
            · have hj' : k + j + 1 < w.length := by simp only [List.length_drop] at hj; omega
              rw [getElem_drop_eq (i := j) rfl (by omega), getElem_drop_eq (i := j + 1)
                (show k + (j + 1) = k + j + 1 by omega) hj'] at heq
              rw [getElem_drop_eq (i := j) rfl (by omega)]
              exact (avoidsVincular12_122_iff hwc).mp hwa (k + j) hj' heq)
          (fun k hk u v hul huc hua _ hvc hva ↦ by
            rw [Finset.mem_Icc] at hk; have h1u_a := avoidsLevels_cons_one_map_add_one huc hua
            have hwc :=
              isCatalanWord_append_catalan (isCatalanWord_cons_map_add_one huc) hvc (by simp)
            refine (avoidsVincular12_122_iff hwc).mpr <| pairwise_append
              (R := fun x y ↦ x = y → x = 1) (fun j hj heq ↦ absurd heq (h1u_a j hj))
              ((avoidsVincular12_122_iff hvc).mp hva) fun hu_ne hv_ne heq ↦ ?_
            rw [hvc.2 hv_ne] at heq; cases u with
            | nil => simp at hul; omega
            | cons a us =>
              have hm : (1 :: (a :: us).map (· + 1)).getLast hu_ne ∈ (a :: us).map (· + 1) := by
                rw [List.getLast_cons (by simp)]; exact List.getLast_mem (by simp)
              obtain ⟨x, hx, _⟩ := List.mem_map.mp hm; have := huc.1.1 x hx; omega)
        change ((catalanWords (m + 3)).filter (AvoidsVincular12 1 2 2)).card = _
        rw [hsplit, hrec, show m + 3 - 1 = m + 2 by omega]; change c12 1 2 2 (m + 2) + _ = _
        rw [ih (m + 2) (by omega) (by omega),
          card_catalanWords_avoidsLevels_eq_motzkin (n := m + 2) (by omega),
          show m + 2 - 1 = m + 1 by omega]
        have hsum_eq : ∑ k ∈ Finset.Icc 2 (m + 2),
            ((catalanWords (k - 1)).filter AvoidsLevels).card *
              ((catalanWords (m + 3 - k)).filter (AvoidsVincular12 1 2 2)).card =
            ∑ j ∈ Finset.range (m + 1), Nat.motzkin j * Nat.motzkin (m + 1 - j) :=
          Finset.sum_bij (fun k _ ↦ k - 2)
            (fun k hk ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega)
            (fun k₁ h₁ k₂ h₂ h ↦ by simp only [Finset.mem_Icc] at h₁ h₂; omega)
            (fun j hj ↦ by simp only [Finset.mem_range] at hj; exact ⟨j + 2, Finset.mem_Icc.mpr
              ⟨by omega, by omega⟩, by omega⟩)
            (fun k hk ↦ by simp only [Finset.mem_Icc] at hk
                           rw [card_catalanWords_avoidsLevels_eq_motzkin (n := k - 1) (by omega),
                             show k - 1 - 1 = k - 2 by omega]
                           change _ * c12 1 2 2 (m + 3 - k) = _
                           rw [ih (m + 3 - k) (by omega) (by omega),
                             show m + 3 - k = m + 1 - (k - 2) by omega])
        rw [hsum_eq, Nat.motzkin_add_two (m + 1), Finset.sum_range_succ (n := m + 1), Nat.sub_self,
          Nat.motzkin_zero, mul_one, show m + 1 + 1 = m + 2 by rfl]; omega

/-! ### Section 2.1: Case `2-31` (`c12 2 3 1 n = motzkinLeftFactor n`) -/

private lemma exists_getElem_eq_of_isCatalanWord {w : List ℕ} (hw : IsCatalanWord w) :
    ∀ {j x : ℕ} (hj : j < w.length), 1 ≤ x → x ≤ w[j] →
      ∃ i : ℕ, ∃ (_ : i < w.length), i ≤ j ∧ w[i] = x
  | 0, _, hj, _, _ => ⟨0, hj, le_rfl, by have := getElem_zero_of_cat hw (by omega); omega⟩
  | j + 1, x, hj, hx1, hxj => by
    by_cases hle : x ≤ w[j]'(Nat.lt_of_succ_lt hj)
    · obtain ⟨i, hi_lt, hij, hi⟩ :=
        exists_getElem_eq_of_isCatalanWord hw (Nat.lt_of_succ_lt hj) hx1 hle
      exact ⟨i, hi_lt, Nat.le_succ_of_le hij, hi⟩
    · have := hw.1.2 j hj; exact ⟨j + 1, hj, le_rfl, by omega⟩

/-- Characterization of `2-31`-avoiding Catalan words: smooth step condition `w[j] ≤ w[j + 1] + 1`
for all `j + 1 < w.length`. -/
theorem avoidsVincular12_231_iff {w : List ℕ} (hw : IsCatalanWord w) : AvoidsVincular12 2 3 1 w ↔
      ∀ j : ℕ, (hj : j + 1 < w.length) → w[j] ≤ w[j + 1] + 1 := by
  constructor
  · intro hav j hj; by_contra hlt
    obtain ⟨i, _, hij, hi⟩ := exists_getElem_eq_of_isCatalanWord hw (Nat.lt_of_succ_lt hj)
      (by omega : 1 ≤ w[j + 1] + 1) (by omega : w[j + 1] + 1 ≤ w[j])
    have hij_lt : i < j := by rcases eq_or_lt_of_le hij with rfl | h <;> [omega; exact h]
    exact hav ⟨i, j, hij_lt, hj,
      by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> constructor <;> intro <;> omega⟩
  · intro hs ⟨i, j, _, hj, h01, _, _, h20, _, _⟩
    have := hs j hj; have := h01.mpr (by omega); have := h20.mpr (by omega); omega

private def motzkinPathToList : ∀ {p j l : ℕ}, Combinatorics.MotzkinPath p j l → List ℕ
  | _, j, _, .nil _ => [j + 1]
  | _, j, _, .cons _ _ tail => (j + 1) :: motzkinPathToList tail

private def IsSmoothFrom (p j : ℕ) (w : List ℕ) : Prop :=
  w.length = p + 1 ∧ (∀ h : w ≠ [], w.head h = j + 1) ∧ (∀ x ∈ w, 1 ≤ x) ∧
    ∀ i : ℕ, (hi : i + 1 < w.length) → w[i + 1] ≤ w[i] + 1 ∧ w[i] ≤ w[i + 1] + 1

private lemma motzkinPathToList_isSmoothFrom :
    ∀ {p j l : ℕ} (ω : Combinatorics.MotzkinPath p j l), IsSmoothFrom p j (motzkinPathToList ω)
  | _, j, _, .nil _ => ⟨rfl, fun _ ↦ rfl, fun x hx ↦ by simp [motzkinPathToList] at hx; omega,
      fun _ hi ↦ by simp [motzkinPathToList] at hi⟩
  | _, j, _, .cons (k := k) s hs tail => by
    obtain ⟨hlen, hhd, hpos, hsm⟩ := motzkinPathToList_isSmoothFrom tail
    have hne : motzkinPathToList tail ≠ [] := by intro h; simp [h] at hlen
    have hstep : k ≤ j + 1 ∧ j ≤ k + 1 := by cases s with
      | up => cases hs; omega | level => cases hs; omega
      | down => cases j with | zero => simp at hs | succ j' => cases hs; omega
    refine ⟨by simp [motzkinPathToList, hlen], fun _ ↦ rfl,
      fun x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ by omega) (hpos x), fun i hi ↦ ?_⟩
    cases i with
    | zero => simp only [motzkinPathToList, List.getElem_cons_zero, List.getElem_cons_succ,
        ← List.head_eq_getElem_zero hne, hhd hne]; omega
    | succ i' => simpa [motzkinPathToList] using hsm i' (by simpa [motzkinPathToList] using hi)

private lemma motzkinPathToList_inj : ∀ {p j l₁ l₂ : ℕ} {ω₁ : Combinatorics.MotzkinPath p j l₁}
      {ω₂ : Combinatorics.MotzkinPath p j l₂},
      motzkinPathToList ω₁ = motzkinPathToList ω₂ → l₁ = l₂ ∧ HEq ω₁ ω₂
  | 0, j, l₁, l₂, ω₁, ω₂, _ => by cases ω₁; cases ω₂; exact ⟨rfl, HEq.rfl⟩
  | p + 1, j, l₁, l₂, ω₁, ω₂, h => by
    cases ω₁ with | @cons _ _ k₁ _ s₁ hs₁ t₁ => cases ω₂ with | @cons _ _ k₂ _ s₂ hs₂ t₂ =>
    have ht : motzkinPathToList t₁ = motzkinPathToList t₂ := (List.cons.inj h).2
    have hsm₁ := motzkinPathToList_isSmoothFrom t₁; have hsm₂ := motzkinPathToList_isSmoothFrom t₂
    have hne₁ : motzkinPathToList t₁ ≠ [] := by intro h0; have := hsm₁.1; simp [h0] at this
    have hk_eq : k₁ = k₂ := by
      have h1 := hsm₁.2.1 hne₁; have h2 := hsm₂.2.1 (by rwa [← ht])
      have hh : k₁ + 1 = k₂ + 1 := by rw [← h1, ← h2]; congr 1
      omega
    subst hk_eq; have hs_eq : s₁ = s₂ := by
      cases s₁ <;> cases s₂ <;> cases j <;> simp at hs₁ hs₂ <;> first | rfl | omega
    subst hs_eq; obtain ⟨hl, ht_heq⟩ := motzkinPathToList_inj ht
    subst hl; obtain rfl := eq_of_heq ht_heq; exact ⟨rfl, HEq.rfl⟩

private lemma motzkinPathToList_surj : ∀ {p j : ℕ} {w : List ℕ}, IsSmoothFrom p j w →
      ∃ l : ℕ, ∃ ω : Combinatorics.MotzkinPath p j l, motzkinPathToList ω = w
  | 0, j, w, ⟨hlen, hhd, _, _⟩ => by
    rcases w with _ | ⟨a, _ | _⟩ <;> try (simp at hlen; done)
    have ha : a = j + 1 := hhd (by simp); exact ⟨j, .nil j, by simp [motzkinPathToList, ha]⟩
  | p + 1, j, w, ⟨hlen, hhd, hpos, hsm⟩ => by
    rcases w with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> try (simp at hlen; done)
    have ha : a = j + 1 := hhd (by simp); have hb1 : 1 ≤ b := hpos b (by simp)
    have h0 := hsm 0 (by simp); simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0
    obtain ⟨l, tail, htail⟩ := motzkinPathToList_surj (p := p) (j := b - 1) (w := b :: rest)
      ⟨by simpa using hlen, fun _ ↦ by change b = (b - 1) + 1; omega,
        fun x hx ↦ hpos x (by simp [hx]), fun i hi ↦ by
          have hs := hsm (i + 1) (by simpa using hi)
          simp only [List.getElem_cons_succ] at hs; exact hs⟩
    by_cases hup : b = j + 2
    · subst hup; exact ⟨l, .cons .up rfl tail, by simp [motzkinPathToList, ha, htail]⟩
    · by_cases hlev : b = j + 1
      · subst hlev; exact ⟨l, .cons .level rfl tail, by simp [motzkinPathToList, ha, htail]⟩
      · have hdn : b = j := by omega
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        subst hdn; exact ⟨l, .cons .down rfl tail, by simp [motzkinPathToList, ha, htail]⟩

/-- Enumeration of `2-31`-avoiding Catalan words by Motzkin left-factors:
`c_n(2-31) = L_n` for all `n ≥ 1`. -/
theorem c12_231_eq_motzkinLeftFactor {n : ℕ} (hn : 1 ≤ n) :
    c12 2 3 1 n = motzkinLeftFactor n := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
  change (catalanAvoid12 2 3 1 (p + 1)).card = _
  rw [← Fintype.card_coe, ← card_sigma_motzkinPath_eq_motzkinLeftFactor p]
  let f : (l : Fin (p + 1)) × Combinatorics.MotzkinPath p 0 l.1 →
      {w : List ℕ // w ∈ catalanAvoid12 2 3 1 (p + 1)} := fun ⟨_, ω⟩ ↦
    ⟨motzkinPathToList ω, by
      obtain ⟨hlen, hhd, hpos, hsm⟩ := motzkinPathToList_isSmoothFrom ω
      have hcat : IsCatalanWord (motzkinPathToList ω) :=
        ⟨⟨hpos, fun i hi ↦ (hsm i hi).1⟩, fun h ↦ by simpa using hhd h⟩
      exact mem_catalanAvoid12_iff.mpr
        ⟨hlen, hcat, (avoidsVincular12_231_iff hcat).mpr fun i hi ↦ (hsm i hi).2⟩⟩
  refine (Fintype.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)).symm
  · rintro ⟨l₁, ω₁⟩ ⟨l₂, ω₂⟩ h; obtain ⟨hl, hω⟩ := motzkinPathToList_inj (congrArg Subtype.val h)
    have hl' : l₁ = l₂ := Fin.ext hl; subst hl'; obtain rfl := eq_of_heq hω; rfl
  · rintro ⟨w, hw⟩; obtain ⟨hwl, hwc, hwa⟩ := mem_catalanAvoid12_iff.mp hw
    obtain ⟨l, ω, hω⟩ := motzkinPathToList_surj
      ⟨hwl, fun h ↦ by simpa using hwc.2 h, hwc.1.1,
        fun i hi ↦ ⟨hwc.1.2 i hi, (avoidsVincular12_231_iff hwc).mp hwa i hi⟩⟩
    exact ⟨⟨⟨l, by have := endHeight_le_of_motzkinPath ω; omega⟩, ω⟩, Subtype.ext hω⟩

/-! ### Section 3.1: Cases `22-1` and `32-1` -/

/-- Characterization of `22-1`-avoiding words: every entry after an adjacent level `w[i] = w[i + 1]`
is at least `w[i]`. -/
theorem avoidsVincular21_221_iff (w : List ℕ) : AvoidsVincular21 2 2 1 w ↔
      ∀ i k : ℕ, (hik : i + 1 < k) → (hk : k < w.length) → w[i] = w[i + 1] → w[i] ≤ w[k] := by
  constructor
  · intro hav i k hik hk heq; by_contra hlt; exact hav ⟨i, k, hik, hk,
      by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> constructor <;> intro <;> omega⟩
  · intro h ⟨i, k, hik, hk, h01, h10, _, h20, _, _⟩; have heq : w[i] = w[i + 1] := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt <;>
        [exact absurd (h01.mp hlt) (by omega); exact absurd (h10.mp hgt) (by omega)]
    have := h i k hik hk heq; have := h20.mpr (by omega); omega

/-- Enumeration of `22-1`-avoiding Catalan words by Motzkin left-factors:
`c_n(22-1) = L_n` for all `n ≥ 1`. -/
theorem c21_221_eq_motzkinLeftFactor {n : ℕ} (hn : 1 ≤ n) :
    c21 2 2 1 n = motzkinLeftFactor n := by
  classical
  revert hn; induction n using Nat.strong_induction_on with | ind n ih =>
    intro hn; rcases eq_or_lt_of_le hn with rfl | hn2
    · have hc1 : c21 2 2 1 1 = 1 := (by decide); simp [hc1]
    · have h221 : c21 2 2 1 n = ((catalanWords n).filter (AvoidsVincular21 2 2 1)).card := rfl
      rw [h221, ← Finset.card_filter_add_card_filter_not AvoidsLevels]
      have ha_eq : ((catalanWords n).filter (AvoidsVincular21 2 2 1)).filter AvoidsLevels =
          (catalanWords n).filter AvoidsLevels := by
        ext w; simp only [Finset.mem_filter]; exact ⟨fun ⟨⟨hw, _⟩, ha⟩ ↦ ⟨hw, ha⟩,
          fun ⟨hw, ha⟩ ↦ ⟨⟨hw, (avoidsVincular21_221_iff w).mpr fun i _ _ _ heq ↦
            absurd heq (ha i (by omega))⟩, ha⟩⟩
      rw [ha_eq, card_catalanWords_avoidsLevels_eq_motzkin hn]
      let T := ((catalanWords n).filter (AvoidsVincular21 2 2 1)).filter (fun w ↦ ¬ AvoidsLevels w)
      let firstLev (w : List ℕ) : ℕ :=
        minIdx (n - 1) (fun j ↦ ∃ hj : j + 1 < w.length, w[j] = w[j + 1]) + 1
      have hex : ∀ w ∈ T, ∃ j < n - 1, ∃ hj : j + 1 < w.length, w[j] = w[j + 1] := fun w hw ↦ by
        dsimp only [T] at hw; simp only [Finset.mem_filter, mem_catalanWords_iff] at hw
        by_contra hno; exact hw.2 fun j hj heq ↦ hno ⟨j, by omega, hj, heq⟩
      have hfiber : T.card = ∑ i ∈ Finset.Icc 1 (n - 1),
          (T.filter (fun w ↦ firstLev w = i)).card :=
        Finset.card_eq_sum_card_fiberwise fun w hw ↦ by
          obtain ⟨_, _, _⟩ := minIdx_spec (hex w hw); rw [Finset.mem_coe, Finset.mem_Icc]
          dsimp only [firstLev]; omega
      rw [hfiber, motzkinLeftFactor_rec hn2]; congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_Icc] at hi
      have hbij : (T.filter (fun w ↦ firstLev w = i)).card =
          (((catalanWords i).filter AvoidsLevels) ×ˢ (catalanAvoid21 2 2 1 (n - i))).card := by
        refine (Finset.card_bij (fun p _ ↦ p.1 ++ p.2.map (· + (p.1.getLastD 0 - 1))) ?_ ?_ ?_).symm
        · rintro ⟨α, β⟩ hab; simp only [Finset.mem_product, Finset.mem_filter,
            mem_catalanWords_iff, mem_catalanAvoid21_iff] at hab
          obtain ⟨⟨⟨hal, hac⟩, haa⟩, ⟨hbl, hbc, hba⟩⟩ := hab
          have ha_ne : α ≠ [] := by intro h; simp [h] at hal; omega
          have hb_ne : β ≠ [] := by intro h; simp [h] at hbl; omega
          let c := α.getLastD 0 - 1; let w := α ++ β.map (· + c)
          have hα_last : α.getLast ha_ne = c + 1 := by
            have := hac.1.1 _ (List.getLast_mem ha_ne)
            dsimp only [c]; rw [getLastD_eq_getLast ha_ne]; omega
          have hwc : IsCatalanWord w := ⟨isStepWord_append hac.1 (isStepWord_map_add hbc.1)
              fun _ _ ↦ by rw [head_map_add hb_ne c, hbc.2 hb_ne, hα_last]; omega,
            fun _ ↦ by rw [List.head_append_of_ne_nil ha_ne]; exact hac.2 ha_ne⟩
          have hwl : w.length = n := by simp [w, hal, hbl]; omega
          have hw_av : AvoidsVincular21 2 2 1 w :=
            (avoidsVincular21_221_iff w).mpr fun j k hjk hk heq ↦ by
              have hwlen : w.length = α.length + (β.map (· + c)).length := by simp [w]
              have hnot : ¬ j + 1 < α.length := fun hlt ↦ by
                dsimp only [w] at heq; rw [List.getElem_append_left hlt,
                  List.getElem_append_left (Nat.lt_of_succ_lt hlt)] at heq; exact haa j hlt heq
              by_cases hj_eq : j + 1 = α.length
              · have h1 : w[j]'(by omega) = α.getLast ha_ne := by
                  dsimp only [w]; rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
                  exact getElem_congr_idx (by omega) (by omega) (by omega)
                have h2 : w[k]'hk = β[k - α.length]'(by simp at hwlen; omega) + c := by
                  dsimp only [w]; rw [List.getElem_append_right (by omega), List.getElem_map]
                have := hbc.1.1 _
                  (List.getElem_mem (by simp at hwlen; omega : k - α.length < β.length))
                rw [h1, h2, hα_last]; omega
              · dsimp only [w] at heq ⊢
                rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
                  List.getElem_map, List.getElem_map] at heq
                rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
                  List.getElem_map, List.getElem_map]
                have heq' : β[j - α.length]'(by omega) =
                    β[j - α.length + 1]'(by simp at hwlen; omega) := by
                  simpa [show j + 1 - α.length = j - α.length + 1 by omega] using heq
                have := (avoidsVincular21_221_iff β).mp hba (j - α.length) (k - α.length)
                  (by omega) (by simp at hwlen; omega) heq'; omega
          have hwi_eq : w[i - 1]'(by omega) = w[i]'(by omega) := by
            have h1 : w[i - 1]'(by omega) = α.getLast ha_ne := by
              dsimp only [w]
              rw [List.getElem_append_left (by omega), List.getLast_eq_getElem ha_ne]
              exact getElem_congr_idx (by omega) (by omega) (by omega)
            have h2 : w[i]'(by omega) = β[0]'(List.length_pos_iff.mpr hb_ne) + c := by
              dsimp only [w]
              rw [getElem_append_right_eq i 0 (by omega) (by omega) (by simp; omega),
                List.getElem_map]
            rw [h1, h2, hα_last, ← List.head_eq_getElem_zero hb_ne, hbc.2 hb_ne]; ring
          have hna : ¬ AvoidsLevels w := fun hav ↦
            hav (i - 1) (by omega) (by simpa [show i - 1 + 1 = i by omega] using hwi_eq)
          have hfl : firstLev w = i := by
            have hmin : minIdx (n - 1) (fun j ↦ ∃ hj : j + 1 < w.length, w[j] = w[j + 1]) =
                i - 1 := minIdx_eq_of (by omega) ⟨by omega, by
                  rw [getElem_congr_idx (show i - 1 + 1 = i by omega) (by omega) (by omega)]
                  exact hwi_eq⟩ fun j hj ⟨_, hlev⟩ ↦ by
                have hj1 : j + 1 < α.length := by omega
                dsimp only [w] at hlev; rw [List.getElem_append_left hj1,
                  List.getElem_append_left (Nat.lt_of_succ_lt hj1)] at hlev; exact haa j hj1 hlev
            simp only [firstLev, hmin]; omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨mem_catalanWords_iff.mpr ⟨hwl, hwc⟩, hw_av⟩, hna⟩, hfl⟩
        · rintro ⟨α₁, β₁⟩ h₁ ⟨α₂, β₂⟩ h₂ heq
          simp only [Finset.mem_product, Finset.mem_filter, mem_catalanWords_iff] at h₁ h₂
          have hα : α₁ = α₂ := List.append_inj_left heq (by omega); subst hα
          have hm : β₁.map (· + (α₁.getLastD 0 - 1)) = β₂.map (· + (α₁.getLastD 0 - 1)) :=
            List.append_inj_right heq rfl
          rw [← map_add_sub_cancel (w := β₁) (c := α₁.getLastD 0 - 1),
            ← map_add_sub_cancel (w := β₂) (c := α₁.getLastD 0 - 1), hm]
        · intro w hw; obtain ⟨hwT, hfl⟩ := Finset.mem_filter.mp hw
          obtain ⟨_, hm_p, hm_min⟩ := minIdx_spec (hex w hwT)
          dsimp only [T] at hwT; simp only [Finset.mem_filter, mem_catalanWords_iff] at hwT
          obtain ⟨⟨⟨hwl, hwc⟩, hwa⟩, _⟩ := hwT
          have hm_eq : minIdx (n - 1) (fun j ↦ ∃ hj : j + 1 < w.length, w[j] = w[j + 1]) = i - 1 :=
            by change firstLev w - 1 = i - 1; rw [hfl]
          rw [hm_eq] at hm_p hm_min; obtain ⟨hm_len, hm_eqv⟩ := hm_p
          have hwi_eq : w[i - 1]'(by omega) = w[i]'(by omega) := by
            simpa [getElem_congr_idx (show i - 1 + 1 = i by omega) hm_len (by omega)] using hm_eqv
          have halpha_ne : w.take i ≠ [] := fun h ↦ by
            have := congrArg List.length h; simp [List.length_take, hwl] at this; omega
          have hc_val : (w.take i).getLastD 0 = w[i - 1]'(by omega) := by
            rw [getLastD_eq_getLast halpha_ne, List.getLast_eq_getElem]
            have hlt : (w.take i).length = i := List.length_take_of_le (by omega)
            simp only [hlt, List.getElem_take]
          have hdrop_ge : ∀ x ∈ w.drop i, w[i - 1]'(by omega) ≤ x := fun x hx ↦ by
            obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hx
            have hr' : i + r < w.length := by simp only [List.length_drop] at hr; omega
            rw [getElem_drop_eq (i := r) rfl hr']
            rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr0
            · exact le_of_eq (hwi_eq.trans (getElem_congr_idx (by omega) (by omega) hr'))
            · exact (avoidsVincular21_221_iff w).mp hwa (i - 1) (i + r) (by omega) hr'
                (by simpa [show i - 1 + 1 = i by omega] using hwi_eq)
          have hdrop_pos : ∀ x ∈ w.drop i, ((w.take i).getLastD 0 - 1) + 1 ≤ x := fun x hx ↦ by
            have := hwc.1.1 _ (List.getElem_mem (by omega : i - 1 < w.length))
            have := hdrop_ge x hx; rw [hc_val]; omega
          refine ⟨(w.take i, (w.drop i).map (· - ((w.take i).getLastD 0 - 1))), ?_,
            by rw [map_sub_add_cancel fun x hx ↦ by have := hdrop_ge x hx; rw [hc_val]; omega,
                   List.take_append_drop]⟩
          simp only [Finset.mem_product, Finset.mem_filter, mem_catalanWords_iff,
            mem_catalanAvoid21_iff]
          refine ⟨⟨⟨List.length_take_of_le (by omega), isCatalanWord_take hwc (by omega)⟩,
            fun j hj ↦ ?_⟩, ⟨by simp [List.length_drop, hwl],
              isCatalanWord_map_sub (isStepWord_drop hwc.1 i) hdrop_pos fun _ ↦ by
                have := hwc.1.1 _ (List.getElem_mem (by omega : i - 1 < w.length))
                rw [List.head_eq_getElem_zero, getElem_drop_eq (add_zero i) (by omega), hc_val,
                  ← hwi_eq]; omega,
              (avoidsVincular21_map_sub fun x hx ↦ by
                have := hdrop_ge x hx; rw [hc_val]; omega).mpr (avoidsVincular21_drop hwa i)⟩⟩
          have hj' : j + 1 < i ∧ j + 1 < w.length := by simpa [List.length_take] using hj
          rw [List.getElem_take, List.getElem_take]
          exact fun hlev ↦ hm_min j (by omega) ⟨by omega, hlev⟩
      rw [hbij, Finset.card_product, card_catalanWords_avoidsLevels_eq_motzkin hi.1]
      change _ * c21 2 2 1 (n - i) = _; rw [ih (n - i) (by omega) (by omega)]

/-- Characterization of `32-1`-avoiding words: every entry strictly to the right of a descent
`w[i + 1] < w[i]` is at least `w[i + 1]`. -/
theorem avoidsVincular21_321_iff (w : List ℕ) : AvoidsVincular21 3 2 1 w ↔
      ∀ i k : ℕ, (hik : i + 1 < k) → (hk : k < w.length) → w[i + 1] < w[i] → w[i + 1] ≤ w[k] := by
  constructor
  · intro hav i k hik hk hdesc; by_contra hlt; exact hav ⟨i, k, hik, hk,
      by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> constructor <;> intro <;> omega⟩
  · intro h ⟨i, k, hik, hk, _, h10, _, _, _, h21⟩
    have := h i k hik hk (h10.mpr (by omega)); have := h21.mpr (by omega); omega

private lemma c21_321_rec {n : ℕ} (hn : 2 ≤ n) : c21 3 2 1 n = 2 * c21 3 2 1 (n - 1) +
      ∑ k ∈ Finset.Icc 2 (n - 1), 2 ^ (k - 2) * c21 3 2 1 (n - k) := by
  have hsplit := card_split_head_one_two hn (AvoidsVincular21 3 2 1) (fun v hvl hvc ↦ by
    have hv0 : v[0]'(by omega) = 1 := getElem_zero_of_cat hvc (by omega)
    rw [avoidsVincular21_321_iff (1 :: v), avoidsVincular21_321_iff v]; constructor
    · intro h i k hik hk hdesc
      have h' := h (i + 1) (k + 1) (by omega) (by simpa using hk) (by simpa using hdesc)
      simpa only [List.getElem_cons_succ] using h'
    · intro h i k hik hk hdesc; cases i with
      | zero => simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hdesc; omega
      | succ i' =>
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have h' := h i' k' (by omega) (by simpa using hk) (by simpa using hdesc)
        simpa only [List.getElem_cons_succ] using h')
  have hrec := card_split_at_second_one hn (AvoidsVincular21 3 2 1)
    (AvoidsVincular21 3 2 1) IsWeaklyInc (AvoidsVincular21 3 2 1)
    (fun w _ _ hwa _ _ hpos _ ↦ (avoidsVincular21_map_sub
      fun x hx ↦ le_trans (by omega) (hpos x hx)).mpr (avoidsVincular21_drop hwa 1))
    (fun u hul huc hua ↦
      (avoidsVincular21_321_iff (1 :: u.map (· + 1))).mpr fun i k hik hk hdesc ↦ by
        cases i with
        | zero =>
          have hu0 : u[0]'(by omega) = 1 := getElem_zero_of_cat huc (by omega)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map] at hdesc
          omega
        | succ i' =>
          obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          simp only [List.getElem_cons_succ] at hdesc ⊢
          exact (avoidsVincular21_321_iff _).mp ((avoidsVincular21_map_add (c := 1)).mpr hua)
            i' k' (by omega) (by simpa using hk) hdesc)
    (fun w _ _ hwa _ k hk hwk _ hpos _ _ ↦ by
      rw [Finset.mem_Icc] at hk; refine ⟨fun j hj ↦ ?_, avoidsVincular21_drop hwa k⟩
      simp only [List.length_map, List.length_drop, List.length_take] at hj
      have hj1 : 1 + (j + 1) < (w.take k).length := by simp only [List.length_take]; omega
      rw [List.getElem_map, List.getElem_map, getElem_drop_eq (i := j) rfl (by omega),
        getElem_drop_eq (i := j + 1) (show 1 + (j + 1) = (1 + j) + 1 by omega) hj1,
        List.getElem_take, List.getElem_take]
      have hwk' := List.getElem?_eq_some_iff.mp hwk; by_contra hlt
      have hm1 := List.getElem_mem (show j < ((w.take k).drop 1).length by
        simp only [List.length_drop, List.length_take]; omega)
      rw [getElem_drop_eq (i := j) rfl (by omega), List.getElem_take] at hm1
      have hm2 := List.getElem_mem (show j + 1 < ((w.take k).drop 1).length by
        simp only [List.length_drop, List.length_take]; omega)
      rw [getElem_drop_eq (i := j + 1) (show 1 + (j + 1) = (1 + j) + 1 by omega) hj1,
        List.getElem_take] at hm2
      have := hpos _ hm1; have := hpos _ hm2
      have := (avoidsVincular21_321_iff w).mp hwa (1 + j) k (by omega) hwk'.1 (by omega); omega)
    (fun k hk u v hul huc huw hvl hvc hva ↦ by
      rw [Finset.mem_Icc] at hk
      have hu0 : u[0]'(by omega) = 1 := getElem_zero_of_cat huc (by omega)
      have h1u_wi : IsWeaklyInc (1 :: u.map (· + 1)) := fun
        | 0, _ => by simp [hu0]
        | j' + 1, hj => by simp only [List.length_cons, List.length_map] at hj
                           simpa [List.getElem_cons_succ, List.getElem_map] using huw j' (by omega)
      refine (avoidsVincular21_321_iff ((1 :: u.map (· + 1)) ++ v)).mpr fun i m him hm hdesc ↦ ?_
      rw [List.length_append] at hm; set L := (1 :: u.map (· + 1)).length; by_cases hi1 : i + 1 < L
      · rw [List.getElem_append_left hi1, List.getElem_append_left (Nat.lt_of_succ_lt hi1)] at hdesc
        exact absurd (h1u_wi i hi1) (not_le_of_gt hdesc)
      · by_cases hi2 : L ≤ i
        · have hm' : L ≤ m := by omega
          rw [getElem_append_right_eq (i + 1) (i - L + 1) (by omega) (by omega) (by omega),
            getElem_append_right_eq i (i - L) hi2 rfl (by omega)] at hdesc
          rw [getElem_append_right_eq (i + 1) (i - L + 1) (by omega) (by omega) (by omega),
            getElem_append_right_eq m (m - L) hm' rfl (by omega)]
          exact (avoidsVincular21_321_iff v).mp hva (i - L) (m - L) (by omega) (by omega) hdesc
        · have hv_ne : v ≠ [] := by intro h; simp [h] at hvl; omega
          have hm' : L ≤ m := by omega
          rw [getElem_append_right_eq (i + 1) 0 (by omega) (by omega)
              (List.length_pos_iff.mpr hv_ne), ← List.head_eq_getElem_zero hv_ne, hvc.2 hv_ne,
            getElem_append_right_eq m (m - L) hm' rfl (by omega)]
          exact hvc.1.1 _ (List.getElem_mem (by omega)))
  change ((catalanWords n).filter (AvoidsVincular21 3 2 1)).card = _
  rw [hsplit, hrec]
  have hsum : ∑ k ∈ Finset.Icc 2 (n - 1), ((catalanWords (k - 1)).filter IsWeaklyInc).card *
      ((catalanWords (n - k)).filter (AvoidsVincular21 3 2 1)).card =
      ∑ k ∈ Finset.Icc 2 (n - 1), 2 ^ (k - 2) * c21 3 2 1 (n - k) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      rw [card_catalanWords_weaklyInc (by omega), show k - 1 - 1 = k - 2 by omega]; rfl
  rw [hsum]; change c21 3 2 1 (n - 1) + (c21 3 2 1 (n - 1) + _) = _; omega

/-- Exact linear form `2 * c_n(32-1) = 3^{n-1} + 1` for `n ≥ 1`. -/
theorem two_mul_c21_321_eq {n : ℕ} (hn : 1 ≤ n) : 2 * c21 3 2 1 n = 3 ^ (n - 1) + 1 := by
  have hstep : ∀ m : ℕ, 1 ≤ m → c21 3 2 1 (m + 2) + 3 * c21 3 2 1 m = 4 * c21 3 2 1 (m + 1) := by
    intro m hm; have hr2 := c21_321_rec (n := m + 2) (by omega)
    have hr1 := c21_321_rec (n := m + 1) (by omega)
    rw [show m + 2 - 1 = m + 1 by omega] at hr2; rw [show m + 1 - 1 = m by omega] at hr1
    have hsplit : ∑ k ∈ Finset.Icc 2 (m + 1), 2 ^ (k - 2) * c21 3 2 1 (m + 2 - k) =
        c21 3 2 1 m + ∑ j ∈ Finset.Icc 2 m, 2 ^ (j - 1) * c21 3 2 1 (m + 1 - j) := by
      rw [sum_Icc_shift_one hm (fun k ↦ 2 ^ (k - 2) * c21 3 2 1 (m + 2 - k)),
        show 2 ^ (2 - 2) * c21 3 2 1 (m + 2 - 2) = c21 3 2 1 m by simp]; congr 1
      exact Finset.sum_congr rfl fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [show j + 1 - 2 = j - 1
        by omega, show m + 2 - (j + 1) = m + 1 - j by omega]
    have hmul : ∑ j ∈ Finset.Icc 2 m, 2 ^ (j - 1) * c21 3 2 1 (m + 1 - j) =
        2 * ∑ j ∈ Finset.Icc 2 m, 2 ^ (j - 2) * c21 3 2 1 (m + 1 - j) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦ by
        rw [Finset.mem_Icc] at hj; rw [show 2 ^ (j - 1) = 2 * 2 ^ (j - 2) by
          rw [← pow_succ', show j - 2 + 1 = j - 1 by omega]]; ring
    linarith [hr2, hr1, hsplit, hmul]
  revert hn; induction n using Nat.strong_induction_on with | ind n ih =>
    intro hn; rcases eq_or_lt_of_le hn with rfl | hn2
    · have hc1 : c21 3 2 1 1 = 1 := (by decide); simp [hc1]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn2) with rfl | hn3
      · have hc2 : c21 3 2 1 2 = 2 := (by decide); simp [hc2]
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩; have hm1 : 1 ≤ m := by omega
        have h1 := ih (m + 1) (by omega) (by omega); have h2 := ih m (by omega) hm1
        have h3 := hstep m hm1; rw [show m + 1 - 1 = m by omega] at h1
        have hp1 : 3 ^ m = 3 * 3 ^ (m - 1) := by
          rw [← pow_succ', show m - 1 + 1 = m by omega]
        have hp2 : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [← pow_succ']
        rw [show m + 2 - 1 = m + 1 by omega]
        omega

/-- Enumeration of `32-1`-avoiding Catalan words:
`c_n(32-1) = (3^{n-1} + 1) / 2` for all `n ≥ 1`. -/
theorem c21_321_eq {n : ℕ} (hn : 1 ≤ n) : c21 3 2 1 n = (3 ^ (n - 1) + 1) / 2 := by
  have h := two_mul_c21_321_eq hn; omega

end Papers.arxiv_2405_12435
