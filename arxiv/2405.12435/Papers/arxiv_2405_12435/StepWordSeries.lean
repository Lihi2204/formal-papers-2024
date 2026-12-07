module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Mark Shattuck, "Avoidance
   of vincular patterns by Catalan words", arXiv:2405.12435 (v2),
   https://arxiv.org/abs/2405.12435. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2405_12435.Basic

/-!
# Bounded Step-Word Families and Generating-Series Recurrences for `1-11` and `2-11`

This module defines the `m`-ary level-free step-word and bounded-height Catalan-word families
and proves the formal generating-series recurrences needed for Section 2.3 of Toufik Mansour
and Mark Shattuck, *"Avoidance of vincular patterns by Catalan words"* (`arXiv:2405.12435v2`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_12435.allBoundedWords`, `maryStepNoLevelWords`, `maryStepNoLevelEndWords`
- `Papers.arxiv_2405_12435.HSeries`, `JSeries`, `catalanNoLevelMaxWords`, `qCount`, `QSeries`,
  `catalanNoLevelMaxEndWords`, `GSeries`, `catalanAvoid12MaxWords`, `pCount`, `PSeries`,
  `catalanAvoid12MaxEndWords`, `kCount`, `KSeries`
- `Papers.arxiv_2405_12435.HSeries_rec`, `JSeries_rec`, `GSeries_rec`, `KSeries_rec`,
  `QSeries_rec`, `PSeries_eq_KSeries_mul_JSeries`

## Source correspondence

- `main.tex`, Section 2.3 (lines 335–483): auxiliary `m`-ary word
  families and algebraic recurrences preceding `\label{1-11lem1}`–`\label{1-11lem4}` and
  `\label{2-11th}`.

## Formalization Notes

None in statements; minor proof-text typo `H_1 = 1` for `H_1 = t` on line 353 of
`main.tex`.
-/

@[expose] public section

namespace Papers.arxiv_2405_12435

open Finset
open scoped PowerSeries

/-! ### Constructive `m`-ary word families and formal generating series -/

/-- All words of length `n` over `{1, …, m}`. -/
def allBoundedWords (m : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 => (Finset.Icc 1 m).biUnion fun a ↦ (allBoundedWords m n).image (a :: ·)

@[simp, grind =] theorem mem_allBoundedWords_iff {m n : ℕ} {w : List ℕ} :
    w ∈ allBoundedWords m n ↔ w.length = n ∧ ∀ x ∈ w, 1 ≤ x ∧ x ≤ m := by
  induction n generalizing w with
  | zero => simp only [allBoundedWords, Finset.mem_singleton, List.length_eq_zero_iff]
            exact ⟨by rintro rfl; simp, by rintro ⟨rfl, _⟩; rfl⟩
  | succ n ih =>
    rw [allBoundedWords, Finset.mem_biUnion]; constructor
    · rintro ⟨a, ha, hw⟩; rw [Finset.mem_Icc] at ha; rw [Finset.mem_image] at hw
      obtain ⟨u, hu, rfl⟩ := hw; obtain ⟨hul, hum⟩ := ih.mp hu
      exact ⟨by simp [hul], fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ ha) (hum x)⟩
    · rintro ⟨hl, hm⟩; rcases w with _ | ⟨a, u⟩; · simp at hl
      exact ⟨a, Finset.mem_Icc.mpr (hm a List.mem_cons_self), Finset.mem_image.mpr
        ⟨u, ih.mpr ⟨by simpa using hl, fun x hx ↦ hm x (List.mem_cons_of_mem a hx)⟩, rfl⟩⟩

/-- `m`-ary step words of length `n` containing no levels. -/
def maryStepNoLevelWords (m n : ℕ) : Finset (List ℕ) :=
  (allBoundedWords m n).filter fun w ↦ IsStepWord w ∧ AvoidsLevels w

@[simp, grind =] theorem mem_maryStepNoLevelWords_iff {m n : ℕ} {w : List ℕ} :
    w ∈ maryStepNoLevelWords m n ↔
      w.length = n ∧ IsStepWord w ∧ AvoidsLevels w ∧ ∀ x ∈ w, x ≤ m := by
  simp only [maryStepNoLevelWords, Finset.mem_filter, mem_allBoundedWords_iff]
  exact ⟨fun ⟨⟨hl, hm⟩, hs, hn⟩ ↦ ⟨hl, hs, hn, fun x hx ↦ (hm x hx).2⟩,
    fun ⟨hl, hs, hn, hle⟩ ↦ ⟨⟨hl, fun x hx ↦ ⟨hs.1 x hx, hle x hx⟩⟩, hs, hn⟩⟩

@[simp] theorem maryStepNoLevelWords_zero_right (m : ℕ) : maryStepNoLevelWords m 0 = {[]} := by
  ext w; simp only [mem_maryStepNoLevelWords_iff, List.length_eq_zero_iff, Finset.mem_singleton]
  exact ⟨by rintro ⟨rfl, _⟩; rfl, by rintro rfl; simp⟩

@[simp] theorem maryStepNoLevelWords_zero_left (n : ℕ) : maryStepNoLevelWords 0 (n + 1) = ∅ := by
  ext w; simp only [mem_maryStepNoLevelWords_iff, Finset.notMem_empty, iff_false, not_and]
  intro hl hs _ hle; rcases w with _ | ⟨a, _⟩; · simp at hl
  have := hs.1 a List.mem_cons_self; have := hle a List.mem_cons_self; omega

/-- Nonempty `m`-ary level-free step words of length `n` ending in `m`. -/
def maryStepNoLevelEndWords (m n : ℕ) : Finset (List ℕ) :=
  (maryStepNoLevelWords m n).filter fun w ↦ w.getLast? = some m

@[simp, grind =] theorem mem_maryStepNoLevelEndWords_iff {m n : ℕ} {w : List ℕ} :
    w ∈ maryStepNoLevelEndWords m n ↔ w.length = n ∧ IsStepWord w ∧ AvoidsLevels w ∧
      (∀ x ∈ w, x ≤ m) ∧ w.getLast? = some m := by simp [maryStepNoLevelEndWords, and_assoc]

@[simp] theorem maryStepNoLevelEndWords_zero_right (m : ℕ) : maryStepNoLevelEndWords m 0 = ∅ := by
  ext w; simp only [mem_maryStepNoLevelEndWords_iff, Finset.notMem_empty, iff_false, not_and]
  intro hl _ _ _; rw [List.length_eq_zero_iff.mp hl]; simp

@[simp] theorem maryStepNoLevelEndWords_zero_left (n : ℕ) : maryStepNoLevelEndWords 0 n = ∅ := by
  cases n <;> simp [maryStepNoLevelEndWords]

private lemma no_two_ones_of_avoidsLevels {w : List ℕ} (hno : AvoidsLevels w)
    (hlen : 2 ≤ w.length) (hstep : IsStepWord w) (hle : ∀ x ∈ w, x ≤ 1) : False := by
  rcases w with _ | ⟨a, _ | ⟨b, ws⟩⟩ <;> simp at hlen
  have := hstep.1 a List.mem_cons_self; have := hle a List.mem_cons_self
  have := hstep.1 b (by simp); have := hle b (by simp)
  have := (avoidsLevels_cons_cons.mp hno).1; omega

private lemma eq_singleton_one_of_len_one {w : List ℕ} (hl : w.length = 1) (hs : IsStepWord w)
    (hle : ∀ x ∈ w, x ≤ 1) : w = [1] := by
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
  have := hs.1 a List.mem_cons_self; have := hle a List.mem_cons_self; simp [show a = 1 by omega]

private lemma le_foldr_max {w : List ℕ} {x : ℕ} (hx : x ∈ w) : x ≤ w.foldr max 0 := by
  induction w with
  | nil => simp at hx
  | cons a ws ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · simp [List.foldr]
    · exact (ih h).trans (le_max_right _ _)

private lemma coeff_eq_X_of_singleton_one {S : ℕ → Finset (List ℕ)} (h0 : S 0 = ∅)
    (h1 : S 1 = {[1]}) (h2 : ∀ n, S (n + 2) = ∅) :
    PowerSeries.mk (fun n ↦ ((S n).card : ℚ)) = PowerSeries.X := by
  ext (_ | _ | n) <;> simp [h0, h1, h2, PowerSeries.coeff_X]

/-- Generating series `H_m(X)` enumerating `maryStepNoLevelEndWords m`. -/
def HSeries (m : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun n ↦ ((maryStepNoLevelEndWords m n).card : ℚ)

@[simp] theorem coeff_HSeries (m n : ℕ) :
    PowerSeries.coeff n (HSeries m) = ((maryStepNoLevelEndWords m n).card : ℚ) := by simp [HSeries]

@[simp] theorem HSeries_zero : HSeries 0 = 0 := by ext n; simp

@[simp] theorem HSeries_one : HSeries 1 = PowerSeries.X := by
  refine coeff_eq_X_of_singleton_one (maryStepNoLevelEndWords_zero_right 1) ?_ ?_
  · ext w; simp only [mem_maryStepNoLevelEndWords_iff, Finset.mem_singleton]
    exact ⟨fun ⟨hl, hs, _, hle, _⟩ ↦ eq_singleton_one_of_len_one hl hs hle, by rintro rfl; simp⟩
  · intro n; ext w
    simp only [mem_maryStepNoLevelEndWords_iff, Finset.notMem_empty, iff_false, not_and]
    intro hl hs hn hle _; exact no_two_ones_of_avoidsLevels hn (by omega) hs hle

/-- Generating series `J_m(X) = ∑_{n ≥ 0} |maryStepNoLevelWords m n| X^n`. -/
def JSeries (m : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun n ↦ ((maryStepNoLevelWords m n).card : ℚ)

@[simp] theorem coeff_JSeries (m n : ℕ) :
    PowerSeries.coeff n (JSeries m) = ((maryStepNoLevelWords m n).card : ℚ) := by simp [JSeries]

@[simp] theorem JSeries_zero : JSeries 0 = 1 := by ext (_ | n) <;> simp [PowerSeries.coeff_one]

@[simp] theorem JSeries_one : JSeries 1 = 1 + PowerSeries.X := by
  ext (_ | _ | n); · simp
  · have h : maryStepNoLevelWords 1 1 = {[1]} := by
      ext w; simp only [mem_maryStepNoLevelWords_iff, Finset.mem_singleton]
      exact ⟨fun ⟨hl, hs, _, hle⟩ ↦ eq_singleton_one_of_len_one hl hs hle, by rintro rfl; simp⟩
    simp [h]
  · have h : maryStepNoLevelWords 1 (n + 2) = ∅ := by
      ext w; simp only [mem_maryStepNoLevelWords_iff, Finset.notMem_empty, iff_false, not_and]
      intro hl hs hn hle; exact no_two_ones_of_avoidsLevels hn (by omega) hs hle
    simp [h, PowerSeries.coeff_X]

/-- Subset `C'_{n, m}` of level-free Catalan words of length `n` with largest letter `m`. -/
def catalanNoLevelMaxWords (n m : ℕ) : Finset (List ℕ) :=
  (catalanWords n).filter fun w ↦ AvoidsLevels w ∧ w.foldr max 0 = m

@[simp, grind =] theorem mem_catalanNoLevelMaxWords_iff {n m : ℕ} {w : List ℕ} :
    w ∈ catalanNoLevelMaxWords n m ↔
      w.length = n ∧ IsCatalanWord w ∧ AvoidsLevels w ∧ w.foldr max 0 = m := by
  simp [catalanNoLevelMaxWords, and_assoc]

/-- Cardinality `q_n(m) = |C'_{n, m}|`. -/
def qCount (n m : ℕ) : ℕ := (catalanNoLevelMaxWords n m).card

/-- Generating series `Q_m(X) = ∑_{n ≥ 0} q_n(m) X^n`. -/
def QSeries (m : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun n ↦ (qCount n m : ℚ)

@[simp] theorem coeff_QSeries (m n : ℕ) : PowerSeries.coeff n (QSeries m) = (qCount n m : ℚ) := by
  simp [QSeries]

@[simp] theorem QSeries_one : QSeries 1 = PowerSeries.X := by
  refine coeff_eq_X_of_singleton_one ?_ ?_ ?_
  · ext w; simp only [mem_catalanNoLevelMaxWords_iff, List.length_eq_zero_iff, Finset.notMem_empty,
      iff_false, not_and]; rintro rfl; simp
  · ext w; simp only [mem_catalanNoLevelMaxWords_iff, Finset.mem_singleton]
    exact ⟨fun ⟨hl, hc, _, hm⟩ ↦
      eq_singleton_one_of_len_one hl hc.1 fun x hx ↦ hm ▸ le_foldr_max hx, by rintro rfl; simp⟩
  · intro n; ext w
    simp only [mem_catalanNoLevelMaxWords_iff, Finset.notMem_empty, iff_false, not_and]
    intro hl hc hn hm
    exact no_two_ones_of_avoidsLevels hn (by omega) hc.1 fun x hx ↦ hm ▸ le_foldr_max hx

/-- Subset `C''_{n, m}` of `C'_{n, m - 1}` whose members end in `m - 1`. -/
def catalanNoLevelMaxEndWords (n m : ℕ) : Finset (List ℕ) :=
  (catalanNoLevelMaxWords n (m - 1)).filter fun w ↦ w.getLast? = some (m - 1)

@[simp, grind =] theorem mem_catalanNoLevelMaxEndWords_iff {n m : ℕ} {w : List ℕ} :
    w ∈ catalanNoLevelMaxEndWords n m ↔ w.length = n ∧ IsCatalanWord w ∧ AvoidsLevels w ∧
      w.foldr max 0 = m - 1 ∧ w.getLast? = some (m - 1) := by
  simp [catalanNoLevelMaxEndWords, and_assoc]

@[simp] theorem catalanNoLevelMaxEndWords_zero_right (n : ℕ) :
    catalanNoLevelMaxEndWords n 0 = ∅ := by
  ext w; simp only [mem_catalanNoLevelMaxEndWords_iff, Finset.notMem_empty, iff_false, not_and]
  intro _ hc _ _ hlast; cases w with
  | nil => simp at hlast | cons a ws => have := hc.1.1 0 (List.mem_of_getLast? hlast); omega

@[simp] theorem catalanNoLevelMaxEndWords_one_right (n : ℕ) :
    catalanNoLevelMaxEndWords n 1 = ∅ := by
  simpa [catalanNoLevelMaxEndWords] using catalanNoLevelMaxEndWords_zero_right n

/-- Generating series `G_m(X)` (`G_1 = 1`, and for `m ≥ 2`, `∑_n |C''_{n, m}| X^n`). -/
noncomputable def GSeries (m : ℕ) : ℚ⟦X⟧ :=
  if m = 1 then 1 else PowerSeries.mk fun n ↦ ((catalanNoLevelMaxEndWords n m).card : ℚ)

@[simp] theorem GSeries_zero : GSeries 0 = 0 := by ext n; simp [GSeries]

@[simp] theorem GSeries_one : GSeries 1 = 1 := by simp [GSeries]

@[simp] theorem coeff_GSeries_of_ne_one {m : ℕ} (hm : m ≠ 1) (n : ℕ) :
    PowerSeries.coeff n (GSeries m) = ((catalanNoLevelMaxEndWords n m).card : ℚ) := by
  simp [GSeries, hm]

@[simp] theorem GSeries_two : GSeries 2 = PowerSeries.X := by
  rw [GSeries, ite_eq_right (by decide)]
  refine coeff_eq_X_of_singleton_one ?_ ?_ ?_
  · ext w; simp only [mem_catalanNoLevelMaxEndWords_iff, List.length_eq_zero_iff,
      Finset.notMem_empty, iff_false, not_and]; rintro rfl; simp
  · ext w; simp only [mem_catalanNoLevelMaxEndWords_iff, Nat.add_one_sub_one, Finset.mem_singleton]
    exact ⟨fun ⟨hl, hc, _, hm, _⟩ ↦
      eq_singleton_one_of_len_one hl hc.1 fun x hx ↦ hm ▸ le_foldr_max hx, by rintro rfl; simp⟩
  · intro n; ext w; simp only [mem_catalanNoLevelMaxEndWords_iff, Nat.add_one_sub_one,
      Finset.notMem_empty, iff_false, not_and]
    intro hl hc hn hm _
    exact no_two_ones_of_avoidsLevels hn (by omega) hc.1 fun x hx ↦ hm ▸ le_foldr_max hx

/-- Subset of `C_n(2-11)` consisting of words with largest letter `m`. -/
def catalanAvoid12MaxWords (n m : ℕ) : Finset (List ℕ) :=
  (catalanAvoid12 2 1 1 n).filter fun w ↦ w.foldr max 0 = m

@[simp, grind =] theorem mem_catalanAvoid12MaxWords_iff {n m : ℕ} {w : List ℕ} :
    w ∈ catalanAvoid12MaxWords n m ↔
      w.length = n ∧ IsCatalanWord w ∧ AvoidsVincular12 2 1 1 w ∧ w.foldr max 0 = m := by
  simp [catalanAvoid12MaxWords, and_assoc]

/-- Cardinality of `catalanAvoid12MaxWords n m`. -/
def pCount (n m : ℕ) : ℕ := (catalanAvoid12MaxWords n m).card

/-- Generating series `P_m(X) = ∑_{n ≥ 0} pCount n m X^n` for `2-11`. -/
def PSeries (m : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun n ↦ (pCount n m : ℚ)

@[simp] theorem coeff_PSeries (m n : ℕ) : PowerSeries.coeff n (PSeries m) = (pCount n m : ℚ) := by
  simp [PSeries]

/-- Subset of `catalanAvoid12MaxWords n (m - 1)` ending in `m - 1`. -/
def catalanAvoid12MaxEndWords (n m : ℕ) : Finset (List ℕ) :=
  (catalanAvoid12MaxWords n (m - 1)).filter fun w ↦ w.getLast? = some (m - 1)

@[simp, grind =] theorem mem_catalanAvoid12MaxEndWords_iff {n m : ℕ} {w : List ℕ} :
    w ∈ catalanAvoid12MaxEndWords n m ↔ w.length = n ∧ IsCatalanWord w ∧
      AvoidsVincular12 2 1 1 w ∧ w.foldr max 0 = m - 1 ∧ w.getLast? = some (m - 1) := by
  simp [catalanAvoid12MaxEndWords, and_assoc]

/-- Cardinality of `catalanAvoid12MaxEndWords n m`. -/
def kCount (n m : ℕ) : ℕ := (catalanAvoid12MaxEndWords n m).card

/-- Auxiliary generating series `K_m(X)` (`K_1 = 1`, `K_m = ∑_n kCount n m X^n` for `m ≥ 2`). -/
noncomputable def KSeries (m : ℕ) : ℚ⟦X⟧ :=
  if m = 1 then 1 else PowerSeries.mk fun n ↦ (kCount n m : ℚ)

@[simp] theorem KSeries_one : KSeries 1 = 1 := by simp [KSeries]

@[simp] theorem coeff_KSeries_of_ne_one {m : ℕ} (hm : m ≠ 1) (n : ℕ) :
    PowerSeries.coeff n (KSeries m) = (kCount n m : ℚ) := by simp [KSeries, hm]

/-! ### Word-splitting helpers and combinatorial decompositions -/

private lemma isStepWord_cons_iff {a : ℕ} {v : List ℕ} (ha : 1 ≤ a) :
    IsStepWord (a :: v) ↔ IsStepWord v ∧ ∀ hv : v ≠ [], v.head hv ≤ a + 1 := by
  cases v with | nil => simp [ha] | cons b ws =>
    rw [isStepWord_cons_cons]
    exact ⟨fun ⟨_, hba, hb⟩ ↦ ⟨hb, fun _ ↦ hba⟩, fun ⟨hb, hbd⟩ ↦ ⟨ha, hbd (by simp), hb⟩⟩

private lemma avoidsLevels_cons_iff {a : ℕ} {v : List ℕ} :
    AvoidsLevels (a :: v) ↔ AvoidsLevels v ∧ ∀ hv : v ≠ [], a ≠ v.head hv := by
  cases v with | nil => simp | cons b ws =>
    rw [avoidsLevels_cons_cons]
    exact ⟨fun ⟨hab, hb⟩ ↦ ⟨hb, fun _ ↦ hab⟩, fun ⟨hb, hbd⟩ ↦ ⟨hbd (by simp), hb⟩⟩

private lemma isStepWord_append_iff :
    ∀ {u v : List ℕ} (hu : u ≠ []) (hv : v ≠ []),
      IsStepWord (u ++ v) ↔ IsStepWord u ∧ IsStepWord v ∧ v.head hv ≤ u.getLast hu + 1
  | [], _, hu, _ => (hu rfl).elim
  | [a], v, _, hv => by
    rw [List.singleton_append]; refine ⟨fun h ↦ ?_, fun ⟨ha, hs, hbd⟩ ↦ ?_⟩
    · have ha := h.1 a List.mem_cons_self; obtain ⟨hs, hbd⟩ := (isStepWord_cons_iff ha).mp h
      exact ⟨isStepWord_singleton.mpr ha, hs, hbd hv⟩
    · exact (isStepWord_cons_iff (isStepWord_singleton.mp ha)).mpr ⟨hs, fun _ ↦ hbd⟩
  | a :: b :: us, v, _, hv => by
    have ih := isStepWord_append_iff (u := b :: us) (v := v) (List.cons_ne_nil b us) hv
    change IsStepWord (a :: b :: (us ++ v)) ↔ _; rw [isStepWord_cons_cons, isStepWord_cons_cons]
    change (1 ≤ a ∧ b ≤ a + 1 ∧ IsStepWord ((b :: us) ++ v)) ↔ _
    rw [ih, List.getLast_cons (List.cons_ne_nil b us)]; tauto

private lemma avoidsLevels_append_iff :
    ∀ {u v : List ℕ} (hu : u ≠ []) (hv : v ≠ []),
      AvoidsLevels (u ++ v) ↔ AvoidsLevels u ∧ AvoidsLevels v ∧ u.getLast hu ≠ v.head hv
  | [], _, hu, _ => (hu rfl).elim
  | [a], v, _, hv => by
    rw [List.singleton_append, avoidsLevels_cons_iff]
    exact ⟨fun ⟨hn, hbd⟩ ↦ ⟨avoidsLevels_singleton a, hn, hbd hv⟩,
      fun ⟨_, hn, hbd⟩ ↦ ⟨hn, fun _ ↦ hbd⟩⟩
  | a :: b :: us, v, _, hv => by
    have ih := avoidsLevels_append_iff (u := b :: us) (v := v) (List.cons_ne_nil b us) hv
    change AvoidsLevels (a :: b :: (us ++ v)) ↔ _
    rw [avoidsLevels_cons_cons, avoidsLevels_cons_cons]
    change (a ≠ b ∧ AvoidsLevels ((b :: us) ++ v)) ↔ _
    rw [ih, List.getLast_cons (List.cons_ne_nil b us)]; tauto

private lemma isStepWord_append_singleton_iff {u : List ℕ} (hu : u ≠ []) {b : ℕ} (hb : 1 ≤ b) :
    IsStepWord (u ++ [b]) ↔ IsStepWord u ∧ b ≤ u.getLast hu + 1 := by
  rw [isStepWord_append_iff hu (List.cons_ne_nil b [])]; simp [hb]

private lemma avoidsLevels_append_singleton_iff {u : List ℕ} (hu : u ≠ []) {b : ℕ} :
    AvoidsLevels (u ++ [b]) ↔ AvoidsLevels u ∧ u.getLast hu ≠ b := by
  rw [avoidsLevels_append_iff hu (List.cons_ne_nil b [])]; simp

private lemma isStepWord_of_append_left {u v : List ℕ} (h : IsStepWord (u ++ v)) :
    IsStepWord u := by
  rcases eq_or_ne u [] with rfl | hu; · exact isStepWord_nil
  rcases eq_or_ne v [] with rfl | hv; · simpa using h
  exact ((isStepWord_append_iff hu hv).mp h).1

private lemma isStepWord_of_append_right {u v : List ℕ} (h : IsStepWord (u ++ v)) :
    IsStepWord v := by
  rcases eq_or_ne u [] with rfl | hu; · simpa using h
  rcases eq_or_ne v [] with rfl | hv; · exact isStepWord_nil
  exact ((isStepWord_append_iff hu hv).mp h).2.1

private lemma avoidsLevels_of_append_left {u v : List ℕ} (h : AvoidsLevels (u ++ v)) :
    AvoidsLevels u := by
  rcases eq_or_ne u [] with rfl | hu; · exact avoidsLevels_nil
  rcases eq_or_ne v [] with rfl | hv; · simpa using h
  exact ((avoidsLevels_append_iff hu hv).mp h).1

private lemma isCatalanWord_of_append_left {u v : List ℕ} (h : IsCatalanWord (u ++ v)) :
    IsCatalanWord u :=
  ⟨isStepWord_of_append_left h.1, fun hu ↦ by
    rw [← List.head_append_of_ne_nil hu]; exact h.2 (by simp [hu])⟩

private lemma foldr_max_le_iff {w : List ℕ} {m : ℕ} : w.foldr max 0 ≤ m ↔ ∀ x ∈ w, x ≤ m := by
  induction w <;> simp_all [List.foldr]

private lemma foldr_max_mem {w : List ℕ} (hw : w ≠ []) : w.foldr max 0 ∈ w := by
  induction w with
  | nil => exact (hw rfl).elim
  | cons a ws ih => cases ws with | nil => simp | cons b bs =>
      change max a ((b :: bs).foldr max 0) ∈ a :: b :: bs
      rcases max_choice a ((b :: bs).foldr max 0) with h | h <;> rw [h]
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih (List.cons_ne_nil b bs))

private lemma foldr_max_append (u v : List ℕ) :
    (u ++ v).foldr max 0 = max (u.foldr max 0) (v.foldr max 0) := by
  induction u <;> simp [List.foldr, *, max_assoc]

/-- The maximum letter of a Catalan word `w` is at most `w.length`. -/
theorem foldr_max_le_length_of_isCatalanWord {w : List ℕ} (hw : IsCatalanWord w) :
    w.foldr max 0 ≤ w.length := by
  rcases eq_or_ne w [] with rfl | hne; · simp
  exact (mem_Icc_of_isCatalanWord hw (foldr_max_mem hne)).2

/-- Every nonempty Catalan word has maximum letter at least `1`. -/
theorem one_le_foldr_max_of_isCatalanWord {w : List ℕ} (hw : IsCatalanWord w) (hne : w ≠ []) :
    1 ≤ w.foldr max 0 := (mem_Icc_of_isCatalanWord hw (foldr_max_mem hne)).1

private lemma mem_of_isStepWord_range {w : List ℕ} (hstep : IsStepWord w) :
    ∀ {i j x : ℕ}, (hj : j < w.length) → (hij : i ≤ j) → w[i]'(by omega) ≤ x → x ≤ w[j] →
      ∃ k, ∃ (hk : k < w.length), i ≤ k ∧ k ≤ j ∧ w[k]'hk = x
  | i, 0, x, hj, hij, hlo, hhi => by
    obtain rfl : i = 0 := by omega
    have hlo' : w[0]'hj ≤ x := hlo; exact ⟨0, hj, le_rfl, le_rfl, by omega⟩
  | i, j + 1, x, hj, hij, hlo, hhi => by
    by_cases hxj : x = w[j + 1]; · exact ⟨j + 1, hj, hij, le_rfl, hxj.symm⟩
    by_cases hij_eq : i = j + 1
    · subst hij_eq; exact (hxj (by have : w[j + 1]'hj ≤ x := hlo; omega)).elim
    have hs := hstep.2 j hj
    obtain ⟨k, hk, hk1, hk2, hkx⟩ :=
      mem_of_isStepWord_range hstep (Nat.lt_of_succ_lt hj) (by omega) hlo (by omega)
    exact ⟨k, hk, hk1, hk2.trans (Nat.le_succ j), hkx⟩

/-- Intermediate value property: every integer in `{1, …, max(w)}` appears in a Catalan word `w`. -/
theorem mem_Icc_of_isCatalanWord_foldr_max {w : List ℕ} (hw : IsCatalanWord w) {m : ℕ}
    (hm : w.foldr max 0 = m) {x : ℕ} (hx1 : 1 ≤ x) (hxm : x ≤ m) : x ∈ w := by
  have hne : w ≠ [] := fun h ↦ by subst h; simp at hm; omega
  obtain ⟨j, hj, hmj⟩ := List.getElem_of_mem (hm ▸ foldr_max_mem hne)
  have h0 : w[0]'(List.length_pos_iff.mpr hne) = 1 := by
    rw [← List.head_eq_getElem_zero hne]; exact hw.2 hne
  obtain ⟨k, hk, _, _, hkx⟩ := mem_of_isStepWord_range hw.1 hj (Nat.zero_le j)
    (by simpa [h0] using hx1) (by simpa [hmj] using hxm)
  exact hkx ▸ List.getElem_mem hk

private lemma avoidsVincular12_211_iff {w : List ℕ} :
    AvoidsVincular12 2 1 1 w ↔ ∀ i j : ℕ, (hij : i < j) → (hj : j + 1 < w.length) →
        w[j] = w[j + 1] → w[i]'(by omega) ≤ w[j] := by
  constructor
  · intro h i j hij hj heq; by_contra! hlt
    exact h ⟨i, j, hij, hj, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · rintro h ⟨i, j, hij, hj, _, h10, _, _, h12, h21⟩
    have := h i j hij hj (by omega); have := h10.mpr (by omega); omega

/-- Characterization of `1-11` avoidance: no level `w[j] = w[j + 1]` is preceded by an earlier
equal letter `w[i] = w[j]`. -/
theorem avoidsVincular12_111_iff {w : List ℕ} :
    AvoidsVincular12 1 1 1 w ↔ ∀ i j : ℕ, (hij : i < j) → (hj : j + 1 < w.length) →
        w[j] = w[j + 1] → w[i]'(by omega) ≠ w[j] := by
  constructor
  · intro h i j hij hj heq hix
    exact h ⟨i, j, hij, hj, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · rintro h ⟨i, j, hij, hj, hiso⟩
    exact h i j hij hj (hiso.eq_second_third.mpr rfl) (hiso.eq_first_second.mpr rfl)

private lemma avoidsVincular12_211_of_append_left {u v : List ℕ}
    (h : AvoidsVincular12 2 1 1 (u ++ v)) : AvoidsVincular12 2 1 1 u := by
  rw [avoidsVincular12_211_iff] at h ⊢; intro i j hij hj heq
  have a1 : (u ++ v)[i]'(by simp; omega) = u[i] := List.getElem_append_left (by omega)
  have a2 : (u ++ v)[j]'(by simp; omega) = u[j] := List.getElem_append_left (by omega)
  have a3 : (u ++ v)[j + 1]'(by simp; omega) = u[j + 1] := List.getElem_append_left hj
  have := h i j hij (by simp; omega) (by rw [a2, a3, heq]); omega

private lemma avoidsLevels_of_avoidsVincular12_211_gt {u v : List ℕ}
    (h : AvoidsVincular12 2 1 1 (u ++ v)) {M : ℕ} (hM : M ∈ u) (hlt : ∀ x ∈ v, x < M) :
    AvoidsLevels v := by
  rw [avoidsVincular12_211_iff] at h; obtain ⟨k, hk, hkM⟩ := List.getElem_of_mem hM; intro j hj heq
  have a0 : (u ++ v)[k]'(by simp; omega) = u[k] := List.getElem_append_left hk
  have a1 : (u ++ v)[u.length + j]'(by simp; omega) = v[j] := by simp [List.getElem_append_right]
  have a2 : (u ++ v)[u.length + j + 1]'(by simp; omega) = v[j + 1] := by
    rw [List.getElem_append_right (by omega)]; congr 1; omega
  have hle := h k (u.length + j) (by omega) (by simp; omega) (by rw [a1, a2, heq])
  rw [a0, hkM, a1] at hle; have hltj := hlt _ (List.getElem_mem (Nat.lt_of_succ_lt hj)); omega

private lemma avoidsVincular12_211_append_of_avoidsLevels {a b : List ℕ}
    (ha : AvoidsVincular12 2 1 1 a) (hb : AvoidsLevels b)
    (hbd : ∀ ha0 : a ≠ [], ∀ hb0 : b ≠ [], a.getLast ha0 ≠ b.head hb0) :
    AvoidsVincular12 2 1 1 (a ++ b) := by
  rw [avoidsVincular12_211_iff] at ha ⊢; intro i j hij hj heq; simp only [List.length_append] at hj
  by_cases hja : j + 1 < a.length
  · have a1 : (a ++ b)[i]'(by simp; omega) = a[i] := List.getElem_append_left (by omega)
    have a2 : (a ++ b)[j]'(by simp; omega) = a[j] := List.getElem_append_left (by omega)
    have a3 : (a ++ b)[j + 1]'(by simp; omega) = a[j + 1] := List.getElem_append_left hja
    have := ha i j hij hja (by rw [← a2, ← a3, heq]); omega
  · exfalso; have hb0 : b ≠ [] := fun h ↦ by simp [h] at hj; omega
    by_cases hj_last : j + 1 = a.length
    · have ha0 : a ≠ [] := fun h ↦ by simp [h] at hj_last
      obtain rfl : j = a.length - 1 := by omega
      have hlen1 : a.length - 1 < (a ++ b).length := by simp only [List.length_append]; omega
      have hlen2 : a.length - 1 + 1 < (a ++ b).length := by simp only [List.length_append]; omega
      have a1 : (a ++ b)[a.length - 1]'hlen1 = a.getLast ha0 := by
        rw [List.getElem_append_left (by omega), List.getLast_eq_getElem ha0]
      have a2 : (a ++ b)[a.length - 1 + 1]'hlen2 = b.head hb0 := by
        rw [List.getElem_append_right (by omega), List.head_eq_getElem_zero hb0]; congr 1; omega
      exact hbd ha0 hb0 (by rw [← a1, ← a2, heq])
    · obtain ⟨r, rfl⟩ : ∃ r, j = a.length + r := ⟨j - a.length, by omega⟩
      have hlen1 : a.length + r < (a ++ b).length := by simp; omega
      have hlen2 : a.length + r + 1 < (a ++ b).length := by simp only [List.length_append]; omega
      have a1 : (a ++ b)[a.length + r]'hlen1 = b[r]'(by omega) := by
        simp [List.getElem_append_right]
      have a2 : (a ++ b)[a.length + r + 1]'hlen2 = b[r + 1]'(by omega) := by
        rw [List.getElem_append_right (by omega)]; congr 1; omega
      exact hb r (by omega) (by rw [← a1, ← a2, heq])

private lemma avoidsVincular12_211_append_singleton {a : List ℕ} (ha : AvoidsVincular12 2 1 1 a)
    (x : ℕ) (hx : ∀ ha0 : a ≠ [], a.getLast ha0 = x → ∀ y ∈ a, y ≤ x) :
    AvoidsVincular12 2 1 1 (a ++ [x]) := by
  rw [avoidsVincular12_211_iff] at ha ⊢; intro i j hij hj heq
  simp only [List.length_append, List.length_singleton] at hj
  by_cases hja : j + 1 < a.length
  · have a1 : (a ++ [x])[i]'(by simp; omega) = a[i] := List.getElem_append_left (by omega)
    have a2 : (a ++ [x])[j]'(by simp; omega) = a[j] := List.getElem_append_left (by omega)
    have a3 : (a ++ [x])[j + 1]'(by simp; omega) = a[j + 1] := List.getElem_append_left hja
    have := ha i j hij hja (by rw [← a2, ← a3, heq]); omega
  · have ha0 : a ≠ [] := fun h ↦ by simp [h] at hj
    obtain rfl : j = a.length - 1 := by omega
    have hl1 : a.length - 1 + 1 = a.length := Nat.sub_add_cancel (List.length_pos_iff.mpr ha0)
    have hlen1 : a.length - 1 < (a ++ [x]).length := by
      simp only [List.length_append, List.length_singleton]; omega
    have hlen2 : a.length - 1 + 1 < (a ++ [x]).length := by
      simp only [List.length_append, List.length_singleton]; omega
    have a0 : (a ++ [x])[i]'(by simp; omega) = a[i] := List.getElem_append_left (by omega)
    have a1 : (a ++ [x])[a.length - 1]'hlen1 = a.getLast ha0 := by
      rw [List.getElem_append_left (by omega), List.getLast_eq_getElem ha0]
    have a2 : (a ++ [x])[a.length - 1 + 1]'hlen2 = x := by simp [hl1]
    have hgl : a.getLast ha0 = x := by
      calc a.getLast ha0 = (a ++ [x])[a.length - 1]'hlen1 := a1.symm
        _ = (a ++ [x])[a.length - 1 + 1]'hlen2 := heq
        _ = x := a2
    have hmem := hx ha0 hgl a[i] (List.getElem_mem (by omega)); rw [a0, a1]; omega

private def splitFirst (a : ℕ) : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | x :: xs => if x = a then ([], xs) else let p := splitFirst a xs; (x :: p.1, p.2)

private lemma splitFirst_spec {a : ℕ} : ∀ {w : List ℕ},
    a ∈ w → (splitFirst a w).1 ++ a :: (splitFirst a w).2 = w ∧ a ∉ (splitFirst a w).1
  | [], ha => by simp at ha
  | x :: xs, ha => by
    simp only [splitFirst]; split_ifs with hxa
    · subst hxa; simp
    · obtain ⟨h1, h2⟩ := splitFirst_spec ((List.mem_cons.mp ha).resolve_left (Ne.symm hxa))
      exact ⟨by simp [h1], by simp [Ne.symm hxa, h2]⟩

private lemma splitFirst_append_cons {a : ℕ} :
    ∀ {u v : List ℕ}, a ∉ u → splitFirst a (u ++ a :: v) = (u, v)
  | [], _, _ => by simp [splitFirst]
  | x :: us, v, hu => by
    have hxa : x ≠ a := fun h ↦ hu (h ▸ List.mem_cons_self)
    simp only [List.cons_append, splitFirst, ite_eq_right hxa,
      splitFirst_append_cons (fun h ↦ hu (List.mem_cons_of_mem x h))]

private def splitLast (a : ℕ) (w : List ℕ) : List ℕ × List ℕ :=
  let p := splitFirst a w.reverse; (p.2.reverse, p.1.reverse)

private lemma splitLast_spec {a : ℕ} {w : List ℕ} (ha : a ∈ w) :
    (splitLast a w).1 ++ a :: (splitLast a w).2 = w ∧ a ∉ (splitLast a w).2 := by
  obtain ⟨h1, h2⟩ := splitFirst_spec (List.mem_reverse.mpr ha)
  exact ⟨by have := congrArg List.reverse h1; simpa [splitLast, List.reverse_append] using this,
    by simpa [splitLast] using h2⟩

private lemma splitLast_append_cons {a : ℕ} {u v : List ℕ} (hv : a ∉ v) :
    splitLast a (u ++ a :: v) = (u, v) := by
  dsimp only [splitLast]
  have hr : (u ++ a :: v).reverse = v.reverse ++ a :: u.reverse := by simp [List.reverse_append]
  rw [hr, splitFirst_append_cons (by simpa using hv)]; simp

private lemma getLast_eq_of_isStepWord_cons_m {m : ℕ} {u : List ℕ} (hu_ne : u ≠ [])
    (hle : ∀ x ∈ u, x ≤ m - 1) (hm : 1 ≤ m) (hstep : IsStepWord (u ++ [m])) :
    u.getLast hu_ne = m - 1 := by
  have hbd := ((isStepWord_append_singleton_iff hu_ne hm).mp hstep).2
  have hmem := hle _ (List.mem_of_getLast? (List.getLast?_eq_some_getLast hu_ne)); omega

private lemma eq_dropLast_append_of_getLast? {w : List ℕ} {a : ℕ} (h : w.getLast? = some a) :
    w.dropLast ++ [a] = w := by
  have hw : w ≠ [] := fun hn ↦ by subst hn; simp at h
  have hgl : w.getLast hw = a := Option.some.inj ((List.getLast?_eq_some_getLast hw).symm.trans h)
  simpa [hgl] using List.dropLast_append_getLast hw

private lemma dropLast_cons_cat {a v : List ℕ} {x : ℕ} (ha : a.getLast? = some x) :
    (a ++ v ++ [x]).dropLast = a.dropLast ++ x :: v := by
  rw [List.dropLast_append_of_ne_nil (by simp)]
  simp only [List.dropLast_singleton, List.append_nil]
  conv_lhs => rw [← eq_dropLast_append_of_getLast? ha]; simp [List.append_assoc]

private lemma mem_dropLast_iff_exists_take {a : ℕ} {w : List ℕ} :
    a ∈ w.dropLast ↔ ∃ k, ∃ (_ : k + 1 < w.length), w[k] = a := by
  constructor
  · intro ha; obtain ⟨k, hk, hka⟩ := List.getElem_of_mem ha
    have hdl : w.dropLast.length = w.length - 1 := List.length_dropLast
    exact ⟨k, by omega, by rwa [List.getElem_dropLast hk] at hka⟩
  · rintro ⟨k, hk, rfl⟩
    have hdl : k < w.dropLast.length := by rw [List.length_dropLast]; omega
    rw [← List.getElem_dropLast hdl]; exact List.getElem_mem hdl

private lemma coeff_succ_X_mul (p : ℚ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.X * p) = PowerSeries.coeff n p := by simp

private lemma card_eq_sum_antidiagonal_nbij {n : ℕ} {S : Finset (List ℕ)}
    (A B : ℕ → Finset (List ℕ)) (fwd : List ℕ → List ℕ × List ℕ) (bwd : List ℕ × List ℕ → List ℕ)
    (hfwd : ∀ w ∈ S, (fwd w).1.length + (fwd w).2.length = n ∧
      (fwd w).1 ∈ A (fwd w).1.length ∧ (fwd w).2 ∈ B (fwd w).2.length)
    (hbwd : ∀ k l, k + l = n → ∀ u ∈ A k, ∀ v ∈ B l, u.length = k ∧ v.length = l ∧ bwd (u, v) ∈ S)
    (hl : ∀ w ∈ S, bwd (fwd w) = w)
    (hr : ∀ k l, k + l = n → ∀ u ∈ A k, ∀ v ∈ B l, fwd (bwd (u, v)) = (u, v)) :
    S.card = ∑ kl ∈ Finset.antidiagonal n, (A kl.1).card * (B kl.2).card := by
  have hbij : S.card = ((Finset.antidiagonal n).sigma fun kl ↦ A kl.1 ×ˢ B kl.2).card := by
    refine Finset.card_nbij' (fun w ↦ ⟨((fwd w).1.length, (fwd w).2.length), fwd w⟩)
      (fun p ↦ bwd p.2) ?_ ?_ ?_ ?_
    · intro w hw; rw [Finset.mem_coe] at hw ⊢; obtain ⟨h1, h2, h3⟩ := hfwd w hw
      rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product]; exact ⟨h1, h2, h3⟩
    · intro ⟨⟨k, l⟩, ⟨u, v⟩⟩ hp; rw [Finset.mem_coe] at hp ⊢
      rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product] at hp
      exact (hbwd k l hp.1 u hp.2.1 v hp.2.2).2.2
    · intro w hw; exact hl w (Finset.mem_coe.mp hw)
    · intro ⟨⟨k, l⟩, ⟨u, v⟩⟩ hp; rw [Finset.mem_coe] at hp
      rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product] at hp
      obtain ⟨rfl, rfl, _⟩ := hbwd k l hp.1 u hp.2.1 v hp.2.2
      have h := hr _ _ hp.1 u hp.2.1 v hp.2.2; simp [h]
  rw [hbij, Finset.card_sigma]; simp [Finset.card_product]

private lemma splitFirst_stepNoLevel {m : ℕ} (hm : 1 ≤ m) {w : List ℕ} (hs : IsStepWord w)
    (hn : AvoidsLevels w) (hle : ∀ x ∈ w, x ≤ m) (hhead : w.head? ≠ some m) (hm_w : m ∈ w) :
    let p := splitFirst m w
    p.1 ++ m :: p.2 = w ∧ m ∉ p.1 ∧ p.1 ∈ maryStepNoLevelEndWords (m - 1) p.1.length ∧
      IsStepWord p.2 ∧ AvoidsLevels p.2 ∧ (∀ x ∈ p.2, x ≤ m) ∧ p.2.head? ≠ some m := by
  obtain ⟨hcat, hnot⟩ := splitFirst_spec hm_w; set p := splitFirst m w
  have hp1 : p.1 ≠ [] := fun h ↦ by
    have : m :: p.2 = w := by simpa [h] using hcat
    rw [← this] at hhead; simp at hhead
  have hs' : IsStepWord (p.1 ++ m :: p.2) := by rwa [hcat]
  have hn' : AvoidsLevels (p.1 ++ m :: p.2) := by rwa [hcat]
  have hsp := (isStepWord_append_iff hp1 (List.cons_ne_nil m p.2)).mp hs'
  have hnp := (avoidsLevels_append_iff hp1 (List.cons_ne_nil m p.2)).mp hn'
  have hp1_le : ∀ x ∈ p.1, x ≤ m - 1 := fun x hx ↦ by
    have := hle x (hcat ▸ List.mem_append_left _ hx); have : x ≠ m := fun h ↦ hnot (h ▸ hx); omega
  have hp1_gl : p.1.getLast hp1 = m - 1 := by
    have := hsp.2.2; have := hp1_le _ (List.mem_of_getLast? (List.getLast?_eq_some_getLast hp1))
    simp only [List.head_cons] at *; omega
  refine ⟨hcat, hnot, mem_maryStepNoLevelEndWords_iff.mpr ⟨rfl, hsp.1, hnp.1, hp1_le,
    by rw [List.getLast?_eq_some_getLast hp1, hp1_gl]⟩,
    ((isStepWord_cons_iff hm).mp hsp.2.1).1, (avoidsLevels_cons_iff.mp hnp.2.1).1,
    fun x hx ↦ hle x (hcat ▸ List.mem_append_right _ (List.mem_cons_of_mem m hx)), ?_⟩
  cases hp2 : p.2 with
  | nil => simp
  | cons b bs => intro hEq; exact (avoidsLevels_cons_iff.mp hnp.2.1).2 (by simp [hp2])
                   (by simpa [hp2] using (Option.some.inj hEq).symm)

private lemma append_cons_stepNoLevel {m : ℕ} (hm : 1 ≤ m) {u v : List ℕ} (hu : u ≠ [])
    (hu_s : IsStepWord u) (hu_n : AvoidsLevels u) (hu_le : ∀ x ∈ u, x ≤ m - 1)
    (hu_gl : u.getLast hu = m - 1) (hv_s : IsStepWord v) (hv_n : AvoidsLevels v)
    (hv_le : ∀ x ∈ v, x ≤ m) (hv_head : v.head? ≠ some m) :
    IsStepWord (u ++ m :: v) ∧ AvoidsLevels (u ++ m :: v) ∧
      (∀ x ∈ u ++ m :: v, x ≤ m) ∧ (u ++ m :: v).head? ≠ some m := by
  have hv_ne_m : ∀ hv0 : v ≠ [], m ≠ v.head hv0 := fun hv0 hEq ↦
    hv_head (by rw [List.head?_eq_some_head hv0, ← hEq])
  have hhd : (u ++ m :: v).head? = u.head? := by
    cases u with | nil => exact (hu rfl).elim | cons _ _ => rfl
  refine ⟨(isStepWord_append_iff hu (List.cons_ne_nil m v)).mpr ⟨hu_s, (isStepWord_cons_iff hm).mpr
    ⟨hv_s, fun hv0 ↦ (hv_le _ (List.head_mem hv0)).trans (Nat.le_succ m)⟩, by simp [hu_gl]; omega⟩,
    (avoidsLevels_append_iff hu (List.cons_ne_nil m v)).mpr ⟨hu_n, avoidsLevels_cons_iff.mpr
      ⟨hv_n, hv_ne_m⟩, by simp [hu_gl]; omega⟩,
    fun x hx ↦ (List.mem_append.mp hx).elim (fun h ↦ (hu_le x h).trans (Nat.sub_le m 1))
      (fun h ↦ (List.mem_cons.mp h).elim (· ▸ le_rfl) (hv_le x)),
    fun hEq ↦ by rw [hhd, List.head?_eq_some_head hu] at hEq
                 have := hu_le _ (List.head_mem hu); have := Option.some.inj hEq; omega⟩

/-! ### Algebraic recurrences for `HSeries`, `JSeries`, `GSeries`, `QSeries`, `KSeries`, `PSeries`
-/

private def stepWordsFlag (endM : Bool) (m n : ℕ) : Finset (List ℕ) :=
  if endM then maryStepNoLevelEndWords m n else maryStepNoLevelWords m n
private def stepStarWords (endM : Bool) (m n : ℕ) : Finset (List ℕ) :=
  (stepWordsFlag endM m n).filter fun w ↦ w.head? = some m
private def stepNonStarWords (endM : Bool) (m n : ℕ) : Finset (List ℕ) :=
  (stepWordsFlag endM m n).filter fun w ↦ w.head? ≠ some m
private def stepFlagSeries (endM : Bool) (m : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((stepWordsFlag endM m n).card : ℚ)
private def stepStarSeries (endM : Bool) (m : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((stepStarWords endM m n).card : ℚ)

private lemma mem_stepWordsFlag_iff {endM : Bool} {m n : ℕ} {w : List ℕ} :
    w ∈ stepWordsFlag endM m n ↔ w.length = n ∧ IsStepWord w ∧ AvoidsLevels w ∧
      (∀ x ∈ w, x ≤ m) ∧ (endM = true → w.getLast? = some m) := by
  cases endM <;> simp [stepWordsFlag]

private lemma card_stepStar_add_nonStar (endM : Bool) (m n : ℕ) :
    (stepWordsFlag endM m n).card =
      (stepStarWords endM m n).card + (stepNonStarWords endM m n).card :=
  (Finset.card_filter_add_card_filter_not (s := stepWordsFlag endM m n)
    fun w ↦ w.head? = some m).symm

private lemma coeff_stepSubStarSeries (endM : Bool) (m n : ℕ) :
    PowerSeries.coeff n (stepFlagSeries endM m - stepStarSeries endM m) =
      ((stepNonStarWords endM m n).card : ℚ) := by
  simp only [map_sub, stepFlagSeries, stepStarSeries, PowerSeries.coeff_mk]
  have hp := card_stepStar_add_nonStar endM m n
  have hle : (stepStarWords endM m n).card ≤ (stepWordsFlag endM m n).card := by omega
  rw [← Nat.cast_sub hle, show (stepWordsFlag endM m n).card - (stepStarWords endM m n).card =
    (stepNonStarWords endM m n).card by omega]

private lemma one_add_X_mul_stepStarSeries (endM : Bool) {m : ℕ} (hm : 1 ≤ m) :
    (1 + PowerSeries.X) * stepStarSeries endM m =
      PowerSeries.X * ((if endM then 1 else 0) + stepFlagSeries endM m) := by
  have h0 : stepStarWords endM m 0 = ∅ := by
    ext w; simp only [stepStarWords, Finset.mem_filter, mem_stepWordsFlag_iff,
      List.length_eq_zero_iff, Finset.notMem_empty, iff_false, not_and]; rintro ⟨rfl, _⟩; simp
  ext (_ | _ | n)
  · simp [add_mul, stepStarSeries, h0]
  · have h1 : stepStarWords endM m 1 = {[m]} := by
      ext w
      simp only [stepStarWords, Finset.mem_filter, mem_stepWordsFlag_iff, Finset.mem_singleton]
      refine ⟨?_, by rintro rfl; simp [hm]⟩
      rintro ⟨⟨hl, _, _, _, _⟩, hhead⟩; obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
      have ham : a = m := by simpa using hhead
      subst a; rfl
    rw [add_mul, one_mul, map_add, coeff_succ_X_mul, coeff_succ_X_mul, map_add]
    simp only [stepStarSeries, stepFlagSeries, PowerSeries.coeff_mk, h0, h1, Finset.card_empty,
      Finset.card_singleton, Nat.cast_zero, Nat.cast_one]
    cases endM <;> simp [stepWordsFlag]
  · have hbij : (stepStarWords endM m (n + 2)).card = (stepNonStarWords endM m (n + 1)).card := by
      refine Finset.card_nbij' List.tail (m :: ·) ?_ ?_ ?_ ?_
      · intro w hw; rw [Finset.mem_coe] at hw ⊢
        dsimp only [stepStarWords] at hw; rw [Finset.mem_filter, mem_stepWordsFlag_iff] at hw
        rcases hw with ⟨⟨hl, hs, hn, hle, hlast⟩, hhead⟩; rcases w with _ | ⟨a, v⟩; · simp at hl
        have ham : a = m := by simpa using hhead
        subst a; have hv : v ≠ [] := fun h ↦ by subst h; simp at hl
        exact Finset.mem_filter.mpr ⟨mem_stepWordsFlag_iff.mpr ⟨by simpa using hl,
          ((isStepWord_cons_iff hm).mp hs).1, (avoidsLevels_cons_iff.mp hn).1,
          fun x hx ↦ hle x (List.mem_cons_of_mem m hx), fun he ↦ by
            cases v with | nil => exact (hv rfl).elim | cons b bs => simpa using hlast he⟩,
          fun h ↦ (avoidsLevels_cons_iff.mp hn).2 hv
            (by cases v with | nil => exact (hv rfl).elim | cons b bs => simpa using h.symm)⟩
      · intro v hv; rw [Finset.mem_coe] at hv ⊢
        dsimp only [stepNonStarWords] at hv; rw [Finset.mem_filter, mem_stepWordsFlag_iff] at hv
        rcases hv with ⟨⟨hl, hs, hn, hle, hlast⟩, hhead⟩
        have hv : v ≠ [] := fun h ↦ by subst h; simp at hl
        have hhd_bd : ∀ _ : v ≠ [], v.head ‹_› ≤ m + 1 :=
          fun _ ↦ (hle _ (List.head_mem hv)).trans (Nat.le_succ m)
        have hhd_ne : ∀ _ : v ≠ [], m ≠ v.head ‹_› := fun _ hEq ↦ hhead
          (by cases v with | nil => exact (hv rfl).elim | cons b bs => simpa using hEq.symm)
        exact Finset.mem_filter.mpr ⟨mem_stepWordsFlag_iff.mpr ⟨by simp [hl],
          (isStepWord_cons_iff hm).mpr ⟨hs, hhd_bd⟩, avoidsLevels_cons_iff.mpr ⟨hn, hhd_ne⟩,
          fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ le_rfl) (hle x), fun he ↦ by
            cases v with | nil => exact (hv rfl).elim | cons b bs => simpa using hlast he⟩, rfl⟩
      · intro w hw; have hw' := Finset.mem_coe.mp hw; dsimp only [stepStarWords] at hw'
        rcases w with _ | ⟨a, v⟩; · simp [mem_stepWordsFlag_iff] at hw'
        have ham : a = m := by simpa using (Finset.mem_filter.mp hw').2
        subst a; rfl
      · intro _ _; rfl
    have hp := card_stepStar_add_nonStar endM m (n + 1)
    rw [add_mul, one_mul, map_add, coeff_succ_X_mul, coeff_succ_X_mul, map_add]
    simp only [stepStarSeries, stepFlagSeries, PowerSeries.coeff_mk]
    have hzero : PowerSeries.coeff (n + 1) (if endM then (1 : ℚ⟦X⟧) else 0) = 0 := by
      cases endM <;> simp [PowerSeries.coeff_one]
    rw [hzero, zero_add]; exact_mod_cast (by omega :
      (stepStarWords endM m (n + 2)).card + (stepStarWords endM m (n + 1)).card =
        (stepWordsFlag endM m (n + 1)).card)

private lemma stepFlagSeries_eq_add_stepStarSeries (endM : Bool) {m : ℕ} (hm : 2 ≤ m) :
    stepFlagSeries endM m =
      (if endM then PowerSeries.X * HSeries (m - 1) else JSeries (m - 1)) +
        stepStarSeries endM m +
      PowerSeries.X * HSeries (m - 1) * (stepFlagSeries endM m - stepStarSeries endM m) := by
  have hm1 : 1 ≤ m := by omega
  ext n; rcases eq_or_ne n 0 with rfl | hn0
  · have h0 : stepStarWords endM m 0 = ∅ := by
      ext w; simp only [stepStarWords, Finset.mem_filter, mem_stepWordsFlag_iff,
        List.length_eq_zero_iff, Finset.notMem_empty, iff_false, not_and]; rintro ⟨rfl, _⟩; simp
    rw [map_add, map_add, mul_assoc, PowerSeries.coeff_zero_X_mul]
    cases endM <;> simp [stepFlagSeries, stepStarSeries, stepWordsFlag, h0]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  by_cases hbase : endM = true ∧ k = 0
  · rcases hbase with ⟨rfl, rfl⟩
    have hH : maryStepNoLevelEndWords m 1 = {[m]} := by
      ext w; simp only [mem_maryStepNoLevelEndWords_iff, Finset.mem_singleton]
      refine ⟨?_, by rintro rfl; simp [hm1]⟩
      rintro ⟨hl, _, _, _, hlast⟩; obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast; rfl
    have hS : stepStarWords true m 1 = {[m]} := by
      ext w; simp only [stepStarWords, Finset.mem_filter, stepWordsFlag, ↓reduceIte, hH,
        Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ rfl⟩⟩
    change PowerSeries.coeff (0 + 1) _ = PowerSeries.coeff (0 + 1) _
    simp only [↓reduceIte]; rw [map_add, map_add, coeff_succ_X_mul, mul_assoc, coeff_succ_X_mul,
      PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero]
    simp [stepFlagSeries, stepStarSeries, stepWordsFlag, hH, hS]
  have hpart1 := card_stepStar_add_nonStar endM m (k + 1)
  let pA (w : List ℕ) : Prop := if endM then m ∈ w.dropLast else m ∈ w
  let A1 := (stepNonStarWords endM m (k + 1)).filter fun w ↦ ¬ pA w
  let A2 := (stepNonStarWords endM m (k + 1)).filter pA
  have hpart2 : (stepNonStarWords endM m (k + 1)).card = A1.card + A2.card := by
    simpa [A1, A2, add_comm] using
      (Finset.card_filter_add_card_filter_not (s := stepNonStarWords endM m (k + 1)) pA).symm
  have hA1 : (A1.card : ℚ) = PowerSeries.coeff (k + 1)
      (if endM then PowerSeries.X * HSeries (m - 1) else JSeries (m - 1)) := by
    cases endM
    · have hset : A1 = maryStepNoLevelWords (m - 1) (k + 1) := by
        ext w; simp only [A1, pA, Bool.false_eq_true, ↓reduceIte, stepNonStarWords,
          Finset.mem_filter, mem_stepWordsFlag_iff, mem_maryStepNoLevelWords_iff]
        constructor
        · rintro ⟨⟨⟨hl, hs, hn, hle, _⟩, _⟩, hnot⟩
          exact ⟨hl, hs, hn, fun x hx ↦ by
            have := hle x hx; have : x ≠ m := fun h ↦ hnot (h ▸ hx); omega⟩
        · rintro ⟨hl, hs, hn, hle⟩; have hnot : m ∉ w := fun h ↦ by have := hle m h; omega
          exact ⟨⟨⟨hl, hs, hn, fun x hx ↦ (hle x hx).trans (Nat.sub_le m 1), by simp⟩,
            fun h ↦ hnot (List.mem_of_mem_head? h)⟩, hnot⟩
      simp [hset]
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
        rcases k with _ | k'; · exact (hbase ⟨rfl, rfl⟩).elim
        exact ⟨k', rfl⟩
      have hbij : A1.card = (maryStepNoLevelEndWords (m - 1) (k' + 1)).card := by
        refine Finset.card_nbij' List.dropLast (· ++ [m]) ?_ ?_ ?_ ?_
        · intro w hw; rw [Finset.mem_coe] at hw ⊢; dsimp only [A1, pA] at hw
          rw [Finset.mem_filter, stepNonStarWords, Finset.mem_filter, mem_stepWordsFlag_iff] at hw
          rcases hw with ⟨⟨⟨hl, hs, hn, hle, hlast⟩, _⟩, hnot⟩
          have hweq := eq_dropLast_append_of_getLast? (hlast rfl)
          have hdl_len : w.dropLast.length = k' + 1 := by rw [List.length_dropLast, hl]; omega
          have hdl : w.dropLast ≠ [] := fun h ↦ by simp [h] at hdl_len
          have hs' : IsStepWord (w.dropLast ++ [m]) := by rwa [hweq]
          have hn' : AvoidsLevels (w.dropLast ++ [m]) := by rwa [hweq]
          have hle' : ∀ x ∈ w.dropLast, x ≤ m - 1 := fun x hx ↦ by
            have := hle x (List.mem_of_mem_dropLast hx)
            have : x ≠ m := fun h ↦ hnot (h ▸ hx); omega
          exact mem_maryStepNoLevelEndWords_iff.mpr ⟨hdl_len, isStepWord_of_append_left hs',
            avoidsLevels_of_append_left hn', hle', by rw [List.getLast?_eq_some_getLast hdl,
              getLast_eq_of_isStepWord_cons_m hdl hle' hm1 hs']⟩
        · intro u hu; rw [Finset.mem_coe] at hu ⊢; rw [mem_maryStepNoLevelEndWords_iff] at hu
          rcases hu with ⟨hl, hs, hn, hle, hlast⟩
          have hu0 : u ≠ [] := fun h ↦ by subst h; simp at hl
          have ugl : u.getLast hu0 = m - 1 :=
            Option.some.inj ((List.getLast?_eq_some_getLast hu0).symm.trans hlast)
          have hhd : (u ++ [m]).head? = u.head? := by
            cases u with | nil => exact (hu0 rfl).elim | cons _ _ => rfl
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_stepWordsFlag_iff.mpr
            ⟨by simp [hl], (isStepWord_append_singleton_iff hu0 hm1).mpr ⟨hs, by omega⟩,
              (avoidsLevels_append_singleton_iff hu0).mpr ⟨hn, by omega⟩,
              fun x hx ↦ (List.mem_append.mp hx).elim (fun h ↦ (hle x h).trans (Nat.sub_le m 1))
                (fun h ↦ by simp only [List.mem_singleton] at h; omega), fun _ ↦ by simp⟩,
            fun h ↦ by rw [hhd, List.head?_eq_some_head hu0] at h
                       have := hle _ (List.head_mem hu0); have := Option.some.inj h; omega⟩, ?_⟩
          have hdl_u : (u ++ [m]).dropLast = u := by simp
          simp only [pA, ↓reduceIte, hdl_u]
          exact fun hmem ↦ by have := hle m hmem; omega
        · intro w hw; have hw' := Finset.mem_coe.mp hw; dsimp only [A1] at hw'
          rw [Finset.mem_filter, stepNonStarWords, Finset.mem_filter, mem_stepWordsFlag_iff]
            at hw'
          exact eq_dropLast_append_of_getLast? (hw'.1.1.2.2.2.2 rfl)
        · intro u _; rw [List.dropLast_append_of_ne_nil (by simp)]; simp
      rw [ite_eq_left rfl, coeff_succ_X_mul, coeff_HSeries, hbij]
  have hA2 : A2.card = ∑ kl ∈ Finset.antidiagonal k,
      (maryStepNoLevelEndWords (m - 1) kl.1).card * (stepNonStarWords endM m kl.2).card := by
    refine card_eq_sum_antidiagonal_nbij (fun j ↦ maryStepNoLevelEndWords (m - 1) j)
      (fun j ↦ stepNonStarWords endM m j) (splitFirst m) (fun p ↦ p.1 ++ m :: p.2) ?_ ?_ ?_ ?_
    · intro w hw; dsimp only [A2] at hw
      rw [Finset.mem_filter, stepNonStarWords, Finset.mem_filter, mem_stepWordsFlag_iff] at hw
      rcases hw with ⟨⟨⟨hl, hs, hn, hle, hlast⟩, hhead⟩, hpa⟩
      have hm_w : m ∈ w := by
        cases endM
        · simpa [pA] using hpa
        · exact List.mem_of_mem_dropLast (by simpa [pA] using hpa)
      obtain ⟨hcat, hnot, hp1_mem, hp2_s, hp2_n, hp2_le, hp2_hd⟩ :=
        splitFirst_stepNoLevel hm1 hs hn hle hhead hm_w
      have hlen_sum : (splitFirst m w).1.length + (splitFirst m w).2.length = k := by
        have := congrArg List.length hcat
        simp only [List.length_append, List.length_cons, hl] at this; omega
      have hp2_last : endM = true → (splitFirst m w).2.getLast? = some m := fun he ↦ by
        have hp2 : (splitFirst m w).2 ≠ [] := fun hp2 ↦ by
          have hw1 : (splitFirst m w).1 ++ [m] = w := by simpa [hp2] using hcat
          have hdl : w.dropLast = (splitFirst m w).1 := by
            calc w.dropLast = ((splitFirst m w).1 ++ [m]).dropLast :=
                  congrArg List.dropLast hw1.symm
              _ = (splitFirst m w).1 := by simp
          have hpa' : m ∈ w.dropLast := by simpa [pA, he] using hpa
          exact hnot (hdl ▸ hpa')
        have hl' := hlast he
        rw [← hcat, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil m _)] at hl'
        cases hp2_eq : (splitFirst m w).2 with
        | nil => exact (hp2 hp2_eq).elim | cons b bs => simpa [hp2_eq] using hl'
      exact ⟨hlen_sum, hp1_mem, Finset.mem_filter.mpr
        ⟨mem_stepWordsFlag_iff.mpr ⟨rfl, hp2_s, hp2_n, hp2_le, hp2_last⟩, hp2_hd⟩⟩
    · intro k1 l hkl u hu v hv
      rw [mem_maryStepNoLevelEndWords_iff] at hu
      dsimp only [stepNonStarWords] at hv; rw [Finset.mem_filter, mem_stepWordsFlag_iff] at hv
      rcases hu with ⟨hu_len, hu_s, hu_n, hu_le, hu_last⟩
      rcases hv with ⟨⟨hv_len, hv_s, hv_n, hv_le, hv_last⟩, hv_head⟩
      have hu0 : u ≠ [] := fun h ↦ by subst h; simp at hu_last
      have hu_gl : u.getLast hu0 = m - 1 :=
        Option.some.inj ((List.getLast?_eq_some_getLast hu0).symm.trans hu_last)
      have hv_last' : endM = true → (u ++ m :: v).getLast? = some m := fun he ↦ by
        have hv0 : v ≠ [] := fun h ↦ by subst h; simp [he] at hv_last
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil m v)]
        cases hv_eq : v with
        | nil => exact (hv0 hv_eq).elim | cons b bs => simpa [hv_eq] using hv_last he
      obtain ⟨hcs, hcn, hcle, hchead⟩ :=
        append_cons_stepNoLevel hm1 hu0 hu_s hu_n hu_le hu_gl hv_s hv_n hv_le hv_head
      refine ⟨hu_len, hv_len, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨mem_stepWordsFlag_iff.mpr ⟨by simp [hu_len, hv_len]; omega, hcs, hcn, hcle, hv_last'⟩,
          hchead⟩, ?_⟩⟩
      cases endM
      · simp [pA]
      · have hv0 : v ≠ [] := fun h ↦ by subst h; simp at hv_last
        dsimp only [pA]; rw [ite_eq_left rfl, mem_dropLast_iff_exists_take]
        exact ⟨u.length, by simpa using List.length_pos_iff.mpr hv0, by simp⟩
    · intro w hw; dsimp only [A2] at hw
      have hm_w : m ∈ w := by
        cases endM
        · simpa [pA] using (Finset.mem_filter.mp hw).2
        · exact List.mem_of_mem_dropLast (by simpa [pA] using (Finset.mem_filter.mp hw).2)
      exact (splitFirst_spec hm_w).1
    · intro _ _ _ u hu v _
      have hm_u : m ∉ u := fun h ↦ by
        have := (mem_maryStepNoLevelEndWords_iff.mp hu).2.2.2.1 m h; omega
      exact splitFirst_append_cons hm_u
  rw [map_add, map_add, show PowerSeries.coeff (k + 1) (stepFlagSeries endM m) =
    ((stepWordsFlag endM m (k + 1)).card : ℚ) by simp [stepFlagSeries],
    show PowerSeries.coeff (k + 1) (stepStarSeries endM m) =
    ((stepStarWords endM m (k + 1)).card : ℚ) by simp [stepStarSeries],
    mul_assoc, coeff_succ_X_mul, PowerSeries.coeff_mul, ← hA1]
  simp_rw [coeff_HSeries, coeff_stepSubStarSeries]
  have hnat : (stepWordsFlag endM m (k + 1)).card = A1.card + (stepStarWords endM m (k + 1)).card +
      ∑ kl ∈ Finset.antidiagonal k,
        (maryStepNoLevelEndWords (m - 1) kl.1).card * (stepNonStarWords endM m kl.2).card := by
    rw [← hA2]; omega
  exact_mod_cast hnat

/-- Recurrence for `HSeries`: `(1 - X * H_{m-1}) * H_m = X * (1 + H_{m-1})` for `m ≥ 2`. -/
theorem HSeries_rec {m : ℕ} (hm : 2 ≤ m) :
    (1 - PowerSeries.X * HSeries (m - 1)) * HSeries m = PowerSeries.X * (1 + HSeries (m - 1)) := by
  have h1 := one_add_X_mul_stepStarSeries true (by omega : 1 ≤ m)
  have h2 := congrArg ((1 + PowerSeries.X) * ·) (stepFlagSeries_eq_add_stepStarSeries true hm)
  have hH : stepFlagSeries true m = HSeries m := by ext n; simp [stepFlagSeries, stepWordsFlag]
  rw [ite_eq_left rfl, hH] at h1 h2
  linear_combination h2 + (1 - PowerSeries.X * HSeries (m - 1)) * h1

/-- Recurrence for `JSeries`: `(1 - X * H_{m-1}) * J_m = (1 + X) * J_{m-1}` for `m ≥ 1`. -/
theorem JSeries_rec {m : ℕ} (hm : 1 ≤ m) :
    (1 - PowerSeries.X * HSeries (m - 1)) * JSeries m = (1 + PowerSeries.X) * JSeries (m - 1) := by
  rcases eq_or_lt_of_le hm with rfl | hm2; · simp
  have h1 := one_add_X_mul_stepStarSeries false (by omega : 1 ≤ m)
  have h2 := congrArg ((1 + PowerSeries.X) * ·) (stepFlagSeries_eq_add_stepStarSeries false hm2)
  have hJ : stepFlagSeries false m = JSeries m := by ext n; simp [stepFlagSeries, stepWordsFlag]
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add, hJ] at h1 h2
  linear_combination h2 + (1 - PowerSeries.X * HSeries (m - 1)) * h1

private def catEndFlagWords (allow211 : Bool) (n m : ℕ) : Finset (List ℕ) :=
  if allow211 then catalanAvoid12MaxEndWords n m else catalanNoLevelMaxEndWords n m
private noncomputable def catEndFlagSeries (allow211 : Bool) (m : ℕ) : ℚ⟦X⟧ :=
  if allow211 then KSeries m else GSeries m

private lemma mem_catEndFlagWords_iff {allow211 : Bool} {n m : ℕ} {w : List ℕ} :
    w ∈ catEndFlagWords allow211 n m ↔ w.length = n ∧ IsCatalanWord w ∧
      (if allow211 then AvoidsVincular12 2 1 1 w else AvoidsLevels w) ∧
      w.foldr max 0 = m - 1 ∧ w.getLast? = some (m - 1) := by
  cases allow211 <;> simp [catEndFlagWords]

private lemma coeff_catEndFlagSeries_of_ne_one {allow211 : Bool} {m : ℕ} (hm : m ≠ 1) (n : ℕ) :
    PowerSeries.coeff n (catEndFlagSeries allow211 m) =
      ((catEndFlagWords allow211 n m).card : ℚ) := by
  cases allow211 <;> simp [catEndFlagSeries, catEndFlagWords, kCount, hm]

private lemma KSeries_two_eq : (1 - PowerSeries.X) * KSeries 2 = PowerSeries.X := by
  have hcard : ∀ n : ℕ, catalanAvoid12MaxEndWords (n + 1) 2 = {List.replicate (n + 1) 1} := by
    intro n; ext w
    simp only [mem_catalanAvoid12MaxEndWords_iff, Nat.add_one_sub_one, Finset.mem_singleton]
    constructor
    · rintro ⟨hl, hc, _, hmax, _⟩; refine List.ext_getElem (by simp [hl]) fun i hi _ ↦ ?_
      have := hc.1.1 w[i] (List.getElem_mem (by omega))
      have := hmax ▸ le_foldr_max (List.getElem_mem (by omega))
      simp only [List.getElem_replicate]; omega
    · rintro rfl
      refine ⟨by simp,
        ⟨⟨fun x hx ↦ ?_, fun _ _ ↦ by simp [List.getElem_replicate]⟩, fun _ ↦ by simp⟩,
        by rw [avoidsVincular12_211_iff]; intro i j _ _ _; simp [List.getElem_replicate],
        ?_, by rw [List.getLast?_eq_some_getLast (by simp)]; simp⟩
      · simp only [List.mem_replicate, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          not_false_eq_true, true_and] at hx; omega
      · induction n with
        | zero => simp
        | succ k ih => rw [List.replicate_succ, List.foldr_cons, ih]; simp
  have h0 : catalanAvoid12MaxEndWords 0 2 = ∅ := by
    ext w; simp only [mem_catalanAvoid12MaxEndWords_iff, List.length_eq_zero_iff,
      Nat.add_one_sub_one, Finset.notMem_empty, iff_false, not_and]; intro h; subst h; simp
  ext (_ | _ | n) <;> rw [sub_mul, one_mul, map_sub, coeff_KSeries_of_ne_one (by decide)]
  · simp [kCount, h0]
  · rw [kCount, hcard 0, Finset.card_singleton, Nat.cast_one, coeff_succ_X_mul,
      coeff_KSeries_of_ne_one (by decide), kCount, h0]; simp [PowerSeries.coeff_X]
  · rw [kCount, hcard (n + 1), Finset.card_singleton, Nat.cast_one, coeff_succ_X_mul,
      coeff_KSeries_of_ne_one (by decide), kCount, hcard n]; simp [PowerSeries.coeff_X]

private lemma catEndFlagSeries_rec_aux (allow211 : Bool) {m : ℕ} (hm : 3 ≤ m) :
    catEndFlagSeries allow211 m = PowerSeries.X * catEndFlagSeries allow211 (m - 1) +
      PowerSeries.X * catEndFlagSeries allow211 m *
        ((if allow211 then 1 else 0) + HSeries (m - 2)) := by
  have hm1 : m ≠ 1 := by omega
  have hm_sub1 : m - 1 ≠ 1 := by omega
  have hm1_pos : 1 ≤ m - 1 := by omega
  let B (l : ℕ) : Finset (List ℕ) :=
    if l = 0 then (if allow211 then {[]} else ∅) else maryStepNoLevelEndWords (m - 2) l
  have hB_card (l : ℕ) : ((B l).card : ℚ) =
      PowerSeries.coeff l ((if allow211 then 1 else 0) + HSeries (m - 2)) := by
    cases l <;> cases allow211 <;>
      simp [B, PowerSeries.coeff_zero_eq_constantCoeff, HSeries, PowerSeries.constantCoeff_mk]
  ext (_ | n)
  · have h0 : catEndFlagWords allow211 0 m = ∅ := by
      ext w; simp only [mem_catEndFlagWords_iff, List.length_eq_zero_iff, Finset.notMem_empty,
        iff_false, not_and]; intro h; subst h; simp
    rw [coeff_catEndFlagSeries_of_ne_one hm1, h0, Finset.card_empty, Nat.cast_zero, map_add,
      mul_assoc, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_X_mul, add_zero]
  · let A1 := (catEndFlagWords allow211 (n + 1) m).filter fun w ↦ m - 1 ∉ w.dropLast
    let A2 := (catEndFlagWords allow211 (n + 1) m).filter fun w ↦ m - 1 ∈ w.dropLast
    have hpart : (catEndFlagWords allow211 (n + 1) m).card = A1.card + A2.card := by
      simpa [A1, A2, add_comm] using (Finset.card_filter_add_card_filter_not
        (s := catEndFlagWords allow211 (n + 1) m) fun w ↦ m - 1 ∈ w.dropLast).symm
    have hA1 : A1.card = (catEndFlagWords allow211 n (m - 1)).card := by
      refine Finset.card_nbij' List.dropLast (· ++ [m - 1]) ?_ ?_ ?_ ?_
      · intro w hw; rw [Finset.mem_coe] at hw ⊢; dsimp only [A1] at hw
        rw [Finset.mem_filter, mem_catEndFlagWords_iff] at hw
        rcases hw with ⟨⟨hl, hc, hcond, hmax, hlast⟩, hnot⟩
        have hweq := eq_dropLast_append_of_getLast? hlast
        have hdl_len : w.dropLast.length = n := by rw [List.length_dropLast, hl]; omega
        have hdl : w.dropLast ≠ [] := fun h ↦ by
          have : w = [m - 1] := by simpa [h] using hweq.symm
          have h0 := hc.2 (by simp [this]); simp [this] at h0; omega
        have hcs : IsCatalanWord (w.dropLast ++ [m - 1]) := by rwa [hweq]
        have hle' : ∀ x ∈ w.dropLast, x ≤ m - 2 := fun x hx ↦ by
          have := hmax ▸ le_foldr_max (List.mem_of_mem_dropLast hx)
          have : x ≠ m - 1 := fun h ↦ hnot (h ▸ hx); omega
        have hgl_dl : w.dropLast.getLast hdl = m - 2 := by
          have := getLast_eq_of_isStepWord_cons_m hdl (m := m - 1)
            (fun x hx ↦ by have := hle' x hx; omega) hm1_pos hcs.1
          simpa [show m - 1 - 1 = m - 2 by omega] using this
        have hmax_dl : w.dropLast.foldr max 0 = m - 2 :=
          le_antisymm (foldr_max_le_iff.mpr hle') (hgl_dl ▸ le_foldr_max (List.getLast_mem hdl))
        refine mem_catEndFlagWords_iff.mpr ⟨hdl_len, isCatalanWord_of_append_left hcs, ?_,
          hmax_dl, by rw [List.getLast?_eq_some_getLast hdl, hgl_dl]; congr 1⟩
        cases allow211
        · exact avoidsLevels_of_append_left
            (by simp only [Bool.false_eq_true, ↓reduceIte] at hcond; rwa [hweq])
        · exact avoidsVincular12_211_of_append_left
            (by simp only [↓reduceIte] at hcond; rwa [hweq])
      · intro u hu; rw [Finset.mem_coe] at hu ⊢; rw [mem_catEndFlagWords_iff] at hu
        rcases hu with ⟨hl, hc, hcond, hmax, hlast⟩
        have hu0 : u ≠ [] := fun h ↦ by subst h; simp at hlast
        have ugl : u.getLast hu0 = m - 2 := by
          have := Option.some.inj ((List.getLast?_eq_some_getLast hu0).symm.trans hlast); omega
        refine Finset.mem_filter.mpr ⟨mem_catEndFlagWords_iff.mpr
          ⟨by simp [hl], (isCatalanWord_concat_iff hu0 (m - 1)).mpr ⟨hc, hm1_pos, by omega⟩, ?_,
            by rw [foldr_max_append, hmax]; simp [List.foldr], by simp⟩, ?_⟩
        · cases allow211
          · exact (avoidsLevels_append_singleton_iff hu0).mpr ⟨by simpa using hcond, by omega⟩
          · exact avoidsVincular12_211_append_singleton
              (by simpa using hcond) (m - 1) (fun _ h ↦ by omega)
        · rw [List.dropLast_append_of_ne_nil (by simp)]
          simp only [List.dropLast_singleton, List.append_nil]
          exact fun hmem ↦ by have := hmax ▸ le_foldr_max hmem; omega
      · intro w hw; have hw' := Finset.mem_coe.mp hw; dsimp only [A1] at hw'
        rw [Finset.mem_filter, mem_catEndFlagWords_iff] at hw'
        exact eq_dropLast_append_of_getLast? hw'.1.2.2.2.2
      · intro u _; rw [List.dropLast_append_of_ne_nil (by simp)]; simp
    have hA2 : A2.card = ∑ kl ∈ Finset.antidiagonal n,
        (catEndFlagWords allow211 kl.1 m).card * (B kl.2).card := by
      refine card_eq_sum_antidiagonal_nbij (fun j ↦ catEndFlagWords allow211 j m) B
        (fun w ↦ let p := splitLast (m - 1) w.dropLast; (p.1 ++ [m - 1], p.2))
        (fun p ↦ p.1 ++ p.2 ++ [m - 1]) ?_ ?_ ?_ ?_
      · intro w hw; dsimp only [A2] at hw; rw [Finset.mem_filter, mem_catEndFlagWords_iff] at hw
        rcases hw with ⟨⟨hl, hc, hcond, hmax, hlast⟩, hmem_dl⟩
        have hweq := eq_dropLast_append_of_getLast? hlast
        obtain ⟨hcat_dl, hnot_dl⟩ := splitLast_spec hmem_dl
        set p := splitLast (m - 1) w.dropLast
        have hw_split : (p.1 ++ [m - 1]) ++ (p.2 ++ [m - 1]) = w := by
          rw [← hweq, ← hcat_dl]; simp [List.append_assoc]
        have hcs_w : IsCatalanWord ((p.1 ++ [m - 1]) ++ (p.2 ++ [m - 1])) := by rwa [hw_split]
        have hlen_sum : (p.1 ++ [m - 1]).length + p.2.length = n := by
          have := congrArg List.length hw_split
          simp only [List.length_append, List.length_singleton, hl] at this
          rw [List.length_append, List.length_singleton]; omega
        have ha_max : (p.1 ++ [m - 1]).foldr max 0 = m - 1 := le_antisymm
          (foldr_max_le_iff.mpr fun x hx ↦
            hmax ▸ le_foldr_max (hw_split ▸ List.mem_append_left _ hx))
          (le_foldr_max (by simp))
        have hcond_a : (if allow211 then AvoidsVincular12 2 1 1 (p.1 ++ [m - 1])
            else AvoidsLevels (p.1 ++ [m - 1])) := by
          cases allow211
          · exact avoidsLevels_of_append_left
              (by simp only [Bool.false_eq_true, ↓reduceIte] at hcond; rwa [hw_split])
          · exact avoidsVincular12_211_of_append_left
              (by simp only [↓reduceIte] at hcond; rwa [hw_split])
        refine ⟨hlen_sum, mem_catEndFlagWords_iff.mpr ⟨rfl,
          isCatalanWord_of_append_left hcs_w, hcond_a, ha_max, by simp⟩, ?_⟩
        cases hp2 : p.2 with
        | nil =>
          cases allow211
          · exfalso
            have hw' : w = p.1 ++ (m - 1) :: [m - 1] := by simpa [hp2] using hw_split.symm
            have hi : p.1.length + 1 < w.length := by rw [hw']; simp
            have h1 : w[p.1.length]'(by omega) = m - 1 := by simp [hw']
            have h2 : w[p.1.length + 1]'hi = m - 1 := by simp [hw']
            exact hcond p.1.length hi (h1.trans h2.symm)
          · simp [B]
        | cons b bs =>
          have hp2_ne : p.2 ≠ [] := by simp [hp2]
          have hp2_le : ∀ x ∈ p.2, x ≤ m - 2 := fun x hx ↦ by
            have := hmax ▸ le_foldr_max
              (hw_split ▸ List.mem_append_right _ (List.mem_append_left _ hx))
            have : x ≠ m - 1 := fun h ↦ hnot_dl (h ▸ hx); omega
          have hsp := (isStepWord_append_iff (by simp) (by simp)).mp hcs_w.1
          have hp2_no : AvoidsLevels p.2 := by
            cases allow211
            · have hn_w : AvoidsLevels ((p.1 ++ [m - 1]) ++ (p.2 ++ [m - 1])) := by
                simp only [Bool.false_eq_true, ↓reduceIte] at hcond; rwa [hw_split]
              exact ((avoidsLevels_append_singleton_iff hp2_ne).mp
                ((avoidsLevels_append_iff (by simp) (by simp)).mp hn_w).2.1).1
            · have h211_w : AvoidsVincular12 2 1 1 (((p.1 ++ [m - 1]) ++ p.2) ++ [m - 1]) := by
                simp only [↓reduceIte] at hcond
                simpa [List.append_assoc] using (by rwa [hw_split] :
                  AvoidsVincular12 2 1 1 ((p.1 ++ [m - 1]) ++ (p.2 ++ [m - 1])))
              exact avoidsLevels_of_avoidsVincular12_211_gt
                (avoidsVincular12_211_of_append_left h211_w)
                (M := m - 1) (by simp) fun x hx ↦ by have := hp2_le x hx; omega
          have hp2_gl : p.2.getLast hp2_ne = m - 2 := by
            have := getLast_eq_of_isStepWord_cons_m hp2_ne
              (fun x hx ↦ by have := hp2_le x hx; omega) hm1_pos hsp.2.1
            simpa [show m - 1 - 1 = m - 2 by omega] using this
          have hmem_bbs : b :: bs ∈ maryStepNoLevelEndWords (m - 2) (b :: bs).length := by
            refine mem_maryStepNoLevelEndWords_iff.mpr
              ⟨rfl, ?_, ?_, fun x hx ↦ hp2_le x (hp2 ▸ hx), ?_⟩
            · rw [← hp2]; exact ((isStepWord_append_singleton_iff hp2_ne hm1_pos).mp hsp.2.1).1
            · rw [← hp2]; exact hp2_no
            · rw [List.getLast?_eq_some_getLast (List.cons_ne_nil b bs)]; congr 1
              rw [← hp2_gl]; congr 1; exact hp2.symm
          simp only [B, List.length_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            ↓reduceIte]
          exact hmem_bbs
      · intro k l hkl a ha v hv
        rw [mem_catEndFlagWords_iff] at ha; rcases ha with ⟨ha_len, ha_c, ha_cond, ha_max, ha_last⟩
        have ha0 : a ≠ [] := fun h ↦ by subst h; simp at ha_last
        have ha_gl : a.getLast ha0 = m - 1 :=
          Option.some.inj ((List.getLast?_eq_some_getLast ha0).symm.trans ha_last)
        rcases eq_or_ne l 0 with rfl | hl0
        · cases allow211
          · simp [B] at hv
          · simp only [B, ↓reduceIte, Finset.mem_singleton] at hv; subst hv
            have hdl : (a ++ [] ++ [m - 1]).dropLast = a := by
              rw [List.append_nil, List.dropLast_append_of_ne_nil (by simp)]; simp
            have hac : IsCatalanWord (a ++ [] ++ [m - 1]) := by
              rw [List.append_nil]
              exact (isCatalanWord_concat_iff ha0 (m - 1)).mpr ⟨ha_c, hm1_pos, by omega⟩
            have ha211 : AvoidsVincular12 2 1 1 (a ++ [] ++ [m - 1]) := by
              rw [List.append_nil]
              exact avoidsVincular12_211_append_singleton (by simpa using ha_cond)
                (m - 1) (fun _ _ y hy ↦ ha_max ▸ le_foldr_max hy)
            refine ⟨ha_len, rfl, ?_⟩; dsimp only
            exact Finset.mem_filter.mpr ⟨mem_catEndFlagWords_iff.mpr
              ⟨by simp [ha_len, show k = n by omega], hac, by simpa using ha211,
                by rw [List.append_nil, foldr_max_append, ha_max]; simp [List.foldr], by simp⟩,
              by rw [hdl]; exact List.mem_of_getLast? ha_last⟩
        · have hv' : v ∈ maryStepNoLevelEndWords (m - 2) l := by simpa [B, hl0] using hv
          rw [mem_maryStepNoLevelEndWords_iff] at hv'
          rcases hv' with ⟨hv_len, hv_s, hv_n, hv_le, hv_last⟩
          have hv0 : v ≠ [] := fun h ↦ by subst h; simp at hv_last
          have hv_gl : v.getLast hv0 = m - 2 :=
            Option.some.inj ((List.getLast?_eq_some_getLast hv0).symm.trans hv_last)
          have hav_c : IsCatalanWord (a ++ v) :=
            ⟨(isStepWord_append_iff ha0 hv0).mpr
                ⟨ha_c.1, hv_s, by have := hv_le _ (List.head_mem hv0); omega⟩,
              fun _ ↦ by rw [List.head_append_of_ne_nil ha0]; exact ha_c.2 ha0⟩
          have hav0 : a ++ v ≠ [] := by simp [ha0]
          have hav_gl : (a ++ v).getLast hav0 = m - 2 := by
            rw [List.getLast_append_of_right_ne_nil a v hv0, hv_gl]
          have hcond_all : (if allow211 then AvoidsVincular12 2 1 1 (a ++ v ++ [m - 1])
              else AvoidsLevels (a ++ v ++ [m - 1])) := by
            cases allow211
            · refine (avoidsLevels_append_singleton_iff hav0).mpr
                ⟨(avoidsLevels_append_iff ha0 hv0).mpr
                  ⟨by simpa using ha_cond, hv_n, by have := hv_le _ (List.head_mem hv0); omega⟩,
                  by rw [hav_gl]; omega⟩
            · simpa [List.append_assoc] using avoidsVincular12_211_append_of_avoidsLevels
                (by simpa using ha_cond)
                ((avoidsLevels_append_singleton_iff hv0).mpr ⟨hv_n, by omega⟩)
                fun _ _ ↦ by rw [List.head_append_of_ne_nil hv0, ha_gl]
                             have := hv_le _ (List.head_mem hv0); omega
          refine ⟨ha_len, hv_len, ?_⟩; dsimp only
          have hlen_avm : (a ++ v ++ [m - 1]).length = n + 1 := by
            simp only [List.length_append, List.length_singleton, ha_len, hv_len]; omega
          have hstep_avm : m - 1 ≤ (a ++ v).getLast hav0 + 1 := by rw [hav_gl]; omega
          exact Finset.mem_filter.mpr ⟨mem_catEndFlagWords_iff.mpr
            ⟨hlen_avm, (isCatalanWord_concat_iff hav0 (m - 1)).mpr ⟨hav_c, hm1_pos, hstep_avm⟩,
              hcond_all, by rw [foldr_max_append, foldr_max_append, ha_max]
                            have := foldr_max_le_iff.mpr hv_le; simp [List.foldr]; omega,
              by simp⟩, by rw [dropLast_cons_cat ha_last]; simp⟩
      · intro w hw; dsimp only [A2] at hw; rw [Finset.mem_filter, mem_catEndFlagWords_iff] at hw
        have h1 := eq_dropLast_append_of_getLast? hw.1.2.2.2.2; have h2 := (splitLast_spec hw.2).1
        dsimp only
        calc ((splitLast (m - 1) w.dropLast).1 ++ [m - 1]) ++
                (splitLast (m - 1) w.dropLast).2 ++ [m - 1]
            = ((splitLast (m - 1) w.dropLast).1 ++
                (m - 1) :: (splitLast (m - 1) w.dropLast).2) ++ [m - 1] := by
                simp [List.append_assoc]
          _ = w.dropLast ++ [m - 1] := by rw [h2]
          _ = w := h1
      · intro _ l _ a ha v hv
        have ha_last := (mem_catEndFlagWords_iff.mp ha).2.2.2.2
        have hm_v : m - 1 ∉ v := by
          rcases eq_or_ne l 0 with rfl | hl0
          · cases allow211
            · simp [B] at hv
            · simp only [B, ↓reduceIte, Finset.mem_singleton] at hv; subst hv; simp
          · have hv' : v ∈ maryStepNoLevelEndWords (m - 2) l := by simpa [B, hl0] using hv
            exact fun h ↦ by
              have := (mem_maryStepNoLevelEndWords_iff.mp hv').2.2.2.1 (m - 1) h; omega
        dsimp only; rw [dropLast_cons_cat ha_last, splitLast_append_cons hm_v]
        simp [eq_dropLast_append_of_getLast? ha_last]
    rw [coeff_catEndFlagSeries_of_ne_one hm1, map_add, coeff_succ_X_mul,
      coeff_catEndFlagSeries_of_ne_one hm_sub1, mul_assoc, coeff_succ_X_mul, PowerSeries.coeff_mul]
    simp_rw [coeff_catEndFlagSeries_of_ne_one hm1, ← hB_card]
    have hnat : (catEndFlagWords allow211 (n + 1) m).card =
        (catEndFlagWords allow211 n (m - 1)).card +
        ∑ kl ∈ Finset.antidiagonal n, (catEndFlagWords allow211 kl.1 m).card * (B kl.2).card := by
      rw [← hA2, ← hA1]; exact hpart
    exact_mod_cast hnat

/-- Recurrence for `GSeries`: `(1 - X * H_{m-2}) * G_m = X * G_{m-1}` for `m ≥ 2`. -/
theorem GSeries_rec {m : ℕ} (hm : 2 ≤ m) :
    (1 - PowerSeries.X * HSeries (m - 2)) * GSeries m = PowerSeries.X * GSeries (m - 1) := by
  rcases eq_or_lt_of_le hm with rfl | hm3; · simp
  have h := catEndFlagSeries_rec_aux false hm3
  simp only [catEndFlagSeries, Bool.false_eq_true, ↓reduceIte, zero_add] at h; linear_combination h

/-- Recurrence for `KSeries`: `(1 - X - X * H_{m-2}) * K_m = X * K_{m-1}` for `m ≥ 2`. -/
theorem KSeries_rec {m : ℕ} (hm : 2 ≤ m) :
    (1 - PowerSeries.X - PowerSeries.X * HSeries (m - 2)) * KSeries m =
      PowerSeries.X * KSeries (m - 1) := by
  rcases eq_or_lt_of_le hm with rfl | hm3; · simpa using KSeries_two_eq
  have h := catEndFlagSeries_rec_aux true hm3
  simp only [catEndFlagSeries, ↓reduceIte] at h; linear_combination h

private lemma QSeries_eq_X_mul_GSeries_mul_JSub {m : ℕ} (hm : 2 ≤ m) :
    QSeries m = PowerSeries.X * GSeries m * (JSeries m - stepStarSeries false m) := by
  have hm1 : m ≠ 1 := by omega
  have hm_pos : 1 ≤ m := by omega
  ext (_ | n)
  · have h0 : catalanNoLevelMaxWords 0 m = ∅ := by
      ext w; simp only [mem_catalanNoLevelMaxWords_iff, List.length_eq_zero_iff,
        Finset.notMem_empty, iff_false, not_and]; intro h _ _ hmax; subst h; simp at hmax; omega
    rw [coeff_QSeries, qCount, h0, Finset.card_empty, Nat.cast_zero, mul_assoc,
      PowerSeries.coeff_zero_X_mul]
  · have hbij : (catalanNoLevelMaxWords (n + 1) m).card = ∑ kl ∈ Finset.antidiagonal n,
        (catalanNoLevelMaxEndWords kl.1 m).card * (stepNonStarWords false m kl.2).card := by
      refine card_eq_sum_antidiagonal_nbij (fun j ↦ catalanNoLevelMaxEndWords j m)
        (fun j ↦ stepNonStarWords false m j) (splitFirst m) (fun p ↦ p.1 ++ m :: p.2) ?_ ?_ ?_ ?_
      · intro w hw; rw [mem_catalanNoLevelMaxWords_iff] at hw; rcases hw with ⟨hl, hc, hn, hmax⟩
        have hw0 : w ≠ [] := fun h ↦ by subst h; simp at hl
        have hhead : w.head? ≠ some m := fun hEq ↦ by
          have : 1 = m := by have := hc.2 hw0; rw [List.head?_eq_some_head hw0] at hEq
                             exact this.symm.trans (Option.some.inj hEq)
          omega
        obtain ⟨hcat, hnot, hp1_mem, hp2_s, hp2_n, hp2_le, hp2_hd⟩ :=
          splitFirst_stepNoLevel hm_pos hc.1 hn (fun x hx ↦ hmax ▸ le_foldr_max hx) hhead
            (hmax ▸ foldr_max_mem hw0)
        have hlen_sum : (splitFirst m w).1.length + (splitFirst m w).2.length = n := by
          have := congrArg List.length hcat
          simp only [List.length_append, List.length_cons, hl] at this; omega
        rw [mem_maryStepNoLevelEndWords_iff] at hp1_mem
        rcases hp1_mem with ⟨_, hp1_s, hp1_n, hp1_le, hp1_last⟩
        have hp1_ne : (splitFirst m w).1 ≠ [] := fun h ↦ by simp [h] at hp1_last
        have hp1_gl : (splitFirst m w).1.getLast hp1_ne = m - 1 :=
          Option.some.inj ((List.getLast?_eq_some_getLast hp1_ne).symm.trans hp1_last)
        have hp1_max : (splitFirst m w).1.foldr max 0 = m - 1 :=
          le_antisymm (foldr_max_le_iff.mpr hp1_le)
            (hp1_gl ▸ le_foldr_max (List.getLast_mem hp1_ne))
        have hc' : IsCatalanWord ((splitFirst m w).1 ++ m :: (splitFirst m w).2) := by rwa [hcat]
        exact ⟨hlen_sum, mem_catalanNoLevelMaxEndWords_iff.mpr ⟨rfl,
          isCatalanWord_of_append_left hc', hp1_n, hp1_max, hp1_last⟩,
          Finset.mem_filter.mpr
            ⟨mem_stepWordsFlag_iff.mpr ⟨rfl, hp2_s, hp2_n, hp2_le, by simp⟩, hp2_hd⟩⟩
      · intro k l hkl u hu v hv
        rw [mem_catalanNoLevelMaxEndWords_iff] at hu
        dsimp only [stepNonStarWords] at hv; rw [Finset.mem_filter, mem_stepWordsFlag_iff] at hv
        rcases hu with ⟨hu_len, hu_c, hu_n, hu_max, hu_last⟩
        rcases hv with ⟨⟨hv_len, hv_s, hv_n, hv_le, _⟩, hv_head⟩
        have hu0 : u ≠ [] := fun h ↦ by subst h; simp at hu_last
        have hu_gl : u.getLast hu0 = m - 1 :=
          Option.some.inj ((List.getLast?_eq_some_getLast hu0).symm.trans hu_last)
        obtain ⟨hcs, hcn, _, _⟩ := append_cons_stepNoLevel hm_pos hu0 hu_c.1 hu_n
          (fun x hx ↦ hu_max ▸ le_foldr_max hx) hu_gl hv_s hv_n hv_le hv_head
        exact ⟨hu_len, hv_len, mem_catalanNoLevelMaxWords_iff.mpr ⟨by simp [hu_len, hv_len]; omega,
          ⟨hcs, fun _ ↦ by rw [List.head_append_of_ne_nil hu0]; exact hu_c.2 hu0⟩, hcn,
          by rw [foldr_max_append, hu_max]; change max (m - 1) (max m (v.foldr max 0)) = m
             have := foldr_max_le_iff.mpr hv_le; omega⟩⟩
      · intro w hw
        have hw0 : w ≠ [] := fun h ↦ by subst h; simp [mem_catalanNoLevelMaxWords_iff] at hw
        exact (splitFirst_spec ((mem_catalanNoLevelMaxWords_iff.mp hw).2.2.2 ▸ foldr_max_mem hw0)).1
      · intro _ _ _ u hu v _
        have hm_u : m ∉ u := fun h ↦ by
          have := (mem_catalanNoLevelMaxEndWords_iff.mp hu).2.2.2.1 ▸ le_foldr_max h; omega
        exact splitFirst_append_cons hm_u
    rw [coeff_QSeries, qCount, mul_assoc, coeff_succ_X_mul, PowerSeries.coeff_mul]
    simp_rw [coeff_GSeries_of_ne_one hm1]
    have hJ (k : ℕ) : PowerSeries.coeff k (JSeries m - stepStarSeries false m) =
        ((stepNonStarWords false m k).card : ℚ) := by
      simpa [stepFlagSeries, stepWordsFlag] using coeff_stepSubStarSeries false m k
    simp_rw [hJ]; exact_mod_cast hbij

/-- Recurrence for `QSeries`: `(1 - X * H_{m-1}) * Q_m = X * G_m * J_{m-1}` for `m ≥ 2`. -/
theorem QSeries_rec {m : ℕ} (hm : 2 ≤ m) :
    (1 - PowerSeries.X * HSeries (m - 1)) * QSeries m =
      PowerSeries.X * GSeries m * JSeries (m - 1) := by
  have hm1 : 1 ≤ m := by omega
  have hq := QSeries_eq_X_mul_GSeries_mul_JSub hm
  have h1 := one_add_X_mul_stepStarSeries false hm1
  have hJ : stepFlagSeries false m = JSeries m := by ext n; simp [stepFlagSeries, stepWordsFlag]
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add, hJ] at h1
  have h2 := JSeries_rec hm1
  have hunit : IsUnit (1 + PowerSeries.X : ℚ⟦X⟧) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  apply hunit.mul_left_cancel
  have hj : (1 + PowerSeries.X) * (JSeries m - stepStarSeries false m) = JSeries m := by
    linear_combination -h1
  calc (1 + PowerSeries.X) * ((1 - PowerSeries.X * HSeries (m - 1)) * QSeries m)
      = (1 - PowerSeries.X * HSeries (m - 1)) * (PowerSeries.X * GSeries m) *
          ((1 + PowerSeries.X) * (JSeries m - stepStarSeries false m)) := by rw [hq]; ring
    _ = (PowerSeries.X * GSeries m) *
          ((1 - PowerSeries.X * HSeries (m - 1)) * JSeries m) := by rw [hj]; ring
    _ = (1 + PowerSeries.X) * (PowerSeries.X * GSeries m * JSeries (m - 1)) := by rw [h2]; ring

/-- Factorization `P_m = K_{m+1} * J_{m-1}` for `m ≥ 1`. -/
theorem PSeries_eq_KSeries_mul_JSeries {m : ℕ} (hm : 1 ≤ m) :
    PSeries m = KSeries (m + 1) * JSeries (m - 1) := by
  have hm1 : m + 1 ≠ 1 := by omega
  ext (_ | n)
  · have hp0 : pCount 0 m = 0 := by
      rw [pCount]; have h0 : catalanAvoid12MaxWords 0 m = ∅ := by
        ext w; simp only [mem_catalanAvoid12MaxWords_iff, List.length_eq_zero_iff,
          Finset.notMem_empty, iff_false, not_and]; intro h _ _ hmax; subst h; simp at hmax; omega
      simp [h0]
    have hk0 : kCount 0 (m + 1) = 0 := by
      rw [kCount]; have h0 : catalanAvoid12MaxEndWords 0 (m + 1) = ∅ := by
        ext w; simp only [mem_catalanAvoid12MaxEndWords_iff, List.length_eq_zero_iff,
          Nat.add_one_sub_one, Finset.notMem_empty, iff_false, not_and]; intro h; subst h; simp
      simp [h0]
    rw [coeff_PSeries, hp0, Nat.cast_zero, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, coeff_KSeries_of_ne_one hm1, hk0]; simp
  · have hbij : (catalanAvoid12MaxWords (n + 1) m).card =
        ∑ kl ∈ Finset.antidiagonal (n + 1),
        (catalanAvoid12MaxEndWords kl.1 (m + 1)).card *
          (maryStepNoLevelWords (m - 1) kl.2).card := by
      refine card_eq_sum_antidiagonal_nbij (fun j ↦ catalanAvoid12MaxEndWords j (m + 1))
        (fun j ↦ maryStepNoLevelWords (m - 1) j)
        (fun w ↦ let p := splitLast m w; (p.1 ++ [m], p.2)) (fun p ↦ p.1 ++ p.2) ?_ ?_ ?_ ?_
      · intro w hw; rw [mem_catalanAvoid12MaxWords_iff] at hw; rcases hw with ⟨hl, hc, h211, hmax⟩
        have hw0 : w ≠ [] := fun h ↦ by subst h; simp at hl
        obtain ⟨hcat, hnot⟩ := splitLast_spec (hmax ▸ foldr_max_mem hw0); set p := splitLast m w
        have hw_split : (p.1 ++ [m]) ++ p.2 = w := by simpa [List.append_assoc] using hcat
        have hc' : IsCatalanWord ((p.1 ++ [m]) ++ p.2) := by rwa [hw_split]
        have h211' : AvoidsVincular12 2 1 1 ((p.1 ++ [m]) ++ p.2) := by rwa [hw_split]
        have hlen_sum : (p.1 ++ [m]).length + p.2.length = n + 1 := by
          have := congrArg List.length hw_split
          simp only [List.length_append, List.length_singleton, hl] at this
          rw [List.length_append, List.length_singleton]; omega
        have hp2_le : ∀ x ∈ p.2, x ≤ m - 1 := fun x hx ↦ by
          have := hmax ▸ le_foldr_max (hw_split ▸ List.mem_append_right _ hx)
          have : x ≠ m := fun h ↦ hnot (h ▸ hx); omega
        have ha_max : (p.1 ++ [m]).foldr max 0 = m := le_antisymm
          (foldr_max_le_iff.mpr fun x hx ↦
            hmax ▸ le_foldr_max (hw_split ▸ List.mem_append_left _ hx)) (le_foldr_max (by simp))
        refine ⟨hlen_sum, mem_catalanAvoid12MaxEndWords_iff.mpr ⟨rfl,
          isCatalanWord_of_append_left hc', avoidsVincular12_211_of_append_left h211', ha_max,
          by simp⟩,
          mem_maryStepNoLevelWords_iff.mpr ⟨rfl, isStepWord_of_append_right hc'.1,
            avoidsLevels_of_avoidsVincular12_211_gt h211' (M := m) (by simp)
              fun x hx ↦ by have := hp2_le x hx; omega, hp2_le⟩⟩
      · intro k l hkl a ha v hv
        rw [mem_catalanAvoid12MaxEndWords_iff] at ha; rw [mem_maryStepNoLevelWords_iff] at hv
        rcases ha with ⟨ha_len, ha_c, ha_211, ha_max, ha_last⟩
        rcases hv with ⟨hv_len, hv_s, hv_n, hv_le⟩
        have ha0 : a ≠ [] := fun h ↦ by subst h; simp at ha_last
        have ha_gl : a.getLast ha0 = m :=
          Option.some.inj ((List.getLast?_eq_some_getLast ha0).symm.trans ha_last)
        have hvs : IsStepWord (a ++ v) := by
          cases v with
          | nil => simpa using ha_c.1
          | cons b bs =>
            exact (isStepWord_append_iff ha0 (by simp)).mpr
              ⟨ha_c.1, hv_s, by simp [ha_gl]; have := hv_le b (by simp); omega⟩
        refine ⟨ha_len, hv_len, mem_catalanAvoid12MaxWords_iff.mpr ⟨by simp [ha_len, hv_len, hkl],
          ⟨hvs, fun _ ↦ by rw [List.head_append_of_ne_nil ha0]; exact ha_c.2 ha0⟩,
          avoidsVincular12_211_append_of_avoidsLevels ha_211 hv_n fun _ hv0 ↦ by
            rw [ha_gl]; have := hv_le _ (List.head_mem hv0); omega,
          by rw [Nat.add_sub_cancel] at ha_max; rw [foldr_max_append, ha_max]
             exact max_eq_left (le_trans (foldr_max_le_iff.mpr hv_le) (by omega))⟩⟩
      · intro w hw
        have hw0 : w ≠ [] := fun h ↦ by subst h; simp [mem_catalanAvoid12MaxWords_iff] at hw
        have hwmax : w.foldr max 0 = m := (mem_catalanAvoid12MaxWords_iff.mp hw).2.2.2
        simpa [List.append_assoc] using (splitLast_spec (hwmax ▸ foldr_max_mem hw0)).1
      · intro _ _ _ a ha v hv
        have ha_last : a.getLast? = some m := by
          simpa using (mem_catalanAvoid12MaxEndWords_iff.mp ha).2.2.2.2
        have ha_eq := eq_dropLast_append_of_getLast? ha_last
        have hm_v : m ∉ v := fun h ↦ by
          have := (mem_maryStepNoLevelWords_iff.mp hv).2.2.2 m h; omega
        dsimp only; conv_lhs => rw [← ha_eq, List.append_assoc, List.singleton_append]
        rw [splitLast_append_cons hm_v]; simp [ha_eq]
    rw [coeff_PSeries, pCount, PowerSeries.coeff_mul]
    simp_rw [coeff_KSeries_of_ne_one hm1, coeff_JSeries]; exact_mod_cast hbij

end Papers.arxiv_2405_12435
