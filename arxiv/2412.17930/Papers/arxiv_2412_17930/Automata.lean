module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Runs in Paperfolding
   Sequences", arXiv:2412.17930, https://arxiv.org/abs/2412.17930, DOI:
   https://doi.org/10.1017/S0004972725100440. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Digits.Defs
public import Papers.arxiv_2412_17930.EndPositions
public import TauCeti.Computability.DFAO

import Mathlib.Tactic.FinCases

/-!
# LSD-First Tape Encodings and Base Automata for Paperfolding Sequences

Formalizes the least-significant-digit-first binary tape encodings and base Walnut automata
(`lnkDFA`, `foldDFAO`, and `assocDFA`) from Section 2 of Jeffrey Shallit, *Runs in Paperfolding
Sequences* (`arXiv:2412.17930`, `arxiv2.tex`):

1. **LSD-first tape utilities**: `lsdBits`, `unpadFoldSym`, `encodeTape2`, `encodeTape3`, and
   exact round-trip/encoding lemmas (`ofDigits_lsdBits`, `unpadFoldSym_padFoldSym`,
   `isFoldSymEncoding_iff_eq_padFoldSym`).
2. **Length-linking automaton** (`lnkDFA`, `arxiv2.tex:291-299`): 3-state `DFA` over
   `FoldSym × Fin 2` accepting valid unfolding encodings paired with `2 ^ |f| - 1`
   (`mem_accepts_lnkDFA`).
3. **Paperfolding evaluation automaton** (`foldDFAO`, `arxiv2.tex:288-290`): 9-state
   `TauCeti.DFAO` computing `pfAt (unpadFoldSym f) n` (`output_eval_foldDFAO`).
4. **Associated unfolding automaton** (`assocDFA`, Figure 3, `assoc.pdf`, `arxiv2.tex:425-443`):
   exact 6 live states plus dead state `DFA` accepting valid pairs `(f, g)` with `|f| ≥ 2` and
   `g = assocList f` (`mem_accepts_assocDFA`), together with the 12-state DFAO `assocFoldDFAO`
   computing `pfAt (assocList f) n` directly from `(f, n)` (`output_eval_assocFoldDFAO`).

## Main declarations

- `lsdBits`, `unpadFoldSym`, `encodeTape2`, `encodeTape3`, `ofDigits_lsdBits`,
  `unpadFoldSym_padFoldSym`, `isFoldSymEncoding_iff_eq_padFoldSym`.
- `lnkDFA`, `mem_accepts_lnkDFA`.
- `FoldState`, `foldDFAO`, `output_eval_foldDFAO`.
- `assocDFA`, `mem_accepts_assocDFA`, `assocFoldDFAO`, `output_eval_assocFoldDFAO`.

## Source correspondence

Corresponds to `arxiv2.tex`, Section 2 (`arXiv:2412.17930v2`):
- Base evaluation & length-linking automata (`arxiv2.tex:288-299`): `foldDFAO`, `lnkDFA`.
- Figure 3 (`\label{fig3}`, `assoc.pdf`, `arxiv2.tex:425-443`): `assocDFA`,
  `mem_accepts_assocDFA`, `assocFoldDFAO`, `output_eval_assocFoldDFAO`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_17930

section TapeUtilities

/-- Least-significant-digit-first `L`-bit binary expansion of `n : ℕ` over `Fin 2`. -/
def lsdBits (n L : ℕ) : List (Fin 2) :=
  (List.range L).map fun i ↦ Fin.ofNat 2 (n / 2 ^ i)

lemma lsdBits_def (n L : ℕ) :
    lsdBits n L = (List.range L).map fun i ↦ Fin.ofNat 2 (n / 2 ^ i) := rfl

@[simp, grind =] lemma length_lsdBits (n L : ℕ) : (lsdBits n L).length = L := by
  simp [lsdBits_def]

@[simp, grind =] lemma lsdBits_zero (n : ℕ) : lsdBits n 0 = [] := rfl

lemma lsdBits_succ (n L : ℕ) :
    lsdBits n (L + 1) = Fin.ofNat 2 n :: lsdBits (n / 2) L := by
  simp only [lsdBits_def, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.pow_zero,
    Nat.div_one]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, Nat.pow_succ', Nat.div_div_eq_div_mul]

/-- Interpreting `lsdBits n L` in base `2` recovers `n % 2 ^ L`. -/
@[simp, grind =] lemma ofDigits_lsdBits_mod (n L : ℕ) :
    Nat.ofDigits 2 ((lsdBits n L).map Fin.val) = n % 2 ^ L := by
  induction L generalizing n with
  | zero => simp [Nat.mod_one]
  | succ L ih =>
    rw [lsdBits_succ, List.map_cons, Nat.ofDigits_cons, ih (n / 2), Fin.val_ofNat, Nat.pow_succ']
    have hdiv := Nat.div_add_mod (n / 2) (2 ^ L)
    have hmod2 := Nat.div_add_mod n 2
    have hlt : n % 2 + 2 * (n / 2 % 2 ^ L) < 2 * 2 ^ L := by
      have := Nat.mod_lt (n / 2) (Nat.two_pow_pos L)
      omega
    have heq : n = (n % 2 + 2 * (n / 2 % 2 ^ L)) + 2 * 2 ^ L * (n / 2 / 2 ^ L) := by
      calc
        n = 2 * (n / 2) + n % 2 := hmod2.symm
        _ = 2 * (2 ^ L * (n / 2 / 2 ^ L) + n / 2 % 2 ^ L) + n % 2 := by rw [hdiv]
        _ = (n % 2 + 2 * (n / 2 % 2 ^ L)) + 2 * 2 ^ L * (n / 2 / 2 ^ L) := by ring
    conv_rhs => rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- For `n < 2 ^ L`, interpreting `lsdBits n L` in base `2` recovers `n`. -/
lemma ofDigits_lsdBits {n L : ℕ} (hn : n < 2 ^ L) :
    Nat.ofDigits 2 ((lsdBits n L).map Fin.val) = n := by
  rw [ofDigits_lsdBits_mod, Nat.mod_eq_of_lt hn]

/-- Extracts the leading non-zero unfolding instruction prefix of a `FoldSym` tape as `List ℤ`. -/
def unpadFoldSym (s : List FoldSym) : List ℤ :=
  (s.takeWhile (· ≠ .zero)).map FoldSym.toInt

lemma unpadFoldSym_def (s : List FoldSym) :
    unpadFoldSym s = (s.takeWhile (· ≠ .zero)).map FoldSym.toInt := rfl

@[simp, grind =] lemma unpadFoldSym_nil : unpadFoldSym [] = [] := rfl

@[simp, grind =] lemma unpadFoldSym_zero_cons (s : List FoldSym) :
    unpadFoldSym (.zero :: s) = [] := rfl

@[simp, grind =] lemma unpadFoldSym_pos_cons (s : List FoldSym) :
    unpadFoldSym (.pos :: s) = 1 :: unpadFoldSym s := rfl

@[simp, grind =] lemma unpadFoldSym_neg_cons (s : List FoldSym) :
    unpadFoldSym (.neg :: s) = (-1) :: unpadFoldSym s := rfl

lemma isUnfoldingList_unpadFoldSym (s : List FoldSym) : IsUnfoldingList (unpadFoldSym s) := by
  induction s with
  | nil => simp
  | cons a s ih => cases a <;> simp [ih]

private lemma takeWhile_ne_zero_map_ofInt_append {f : List ℤ} (hf : IsUnfoldingList f) (k : ℕ) :
    (f.map FoldSym.ofInt ++ List.replicate k FoldSym.zero).takeWhile (· ≠ FoldSym.zero) =
      f.map FoldSym.ofInt := by
  induction f with
  | nil => cases k <;> simp
  | cons a f ih =>
    rw [isUnfoldingList_cons] at hf
    have ha0 : FoldSym.ofInt a ≠ FoldSym.zero := FoldSym.ofInt_ne_zero_of_mem hf.1
    simp only [List.map_cons, List.cons_append, List.takeWhile_cons, decide_eq_true_eq, ne_eq,
      ha0, not_false_eq_true, ↓reduceIte]
    rw [ih hf.2]

/-- Unpadding `padFoldSym L f` recovers `f` for every unfolding list `f`. -/
lemma unpadFoldSym_padFoldSym {f : List ℤ} (hf : IsUnfoldingList f) (L : ℕ) :
    unpadFoldSym (padFoldSym L f) = f := by
  rw [unpadFoldSym_def, padFoldSym_def, takeWhile_ne_zero_map_ofInt_append hf, List.map_map]
  refine List.ext_getElem (by simp) fun i _ hi2 ↦ ?_
  simp only [List.getElem_map, Function.comp_apply]
  rcases hf.getElem hi2 with h | h <;> simp [h]

lemma IsFoldSymEncoding.unpadFoldSym_eq {s : List FoldSym} {f : List ℤ}
    (h : IsFoldSymEncoding s f) : unpadFoldSym s = f := by
  rw [isFoldSymEncoding_def] at h
  rcases h with ⟨hf, k, rfl⟩
  rw [unpadFoldSym_def, takeWhile_ne_zero_map_ofInt_append hf, List.map_map]
  refine List.ext_getElem (by simp) fun i _ hi2 ↦ ?_
  simp only [List.getElem_map, Function.comp_apply]
  rcases hf.getElem hi2 with h | h <;> simp [h]

/-- A `FoldSym` tape `s` encodes `f` iff `f` is an unfolding list of length at most `s.length`
and `s = padFoldSym s.length f`. -/
theorem isFoldSymEncoding_iff_eq_padFoldSym {s : List FoldSym} {f : List ℤ} :
    IsFoldSymEncoding s f ↔
      IsUnfoldingList f ∧ f.length ≤ s.length ∧ s = padFoldSym s.length f := by
  constructor
  · intro h
    have hlen : f.length ≤ s.length := h.length_le
    rw [isFoldSymEncoding_def] at h
    rcases h with ⟨hf, k, rfl⟩
    refine ⟨hf, hlen, ?_⟩
    rw [padFoldSym_def]
    simp only [List.length_append, List.length_map, List.length_replicate, Nat.add_sub_cancel_left]
  · rintro ⟨hf, _, hs⟩
    rw [hs]
    exact isFoldSymEncoding_padFoldSym hf

instance instDecidableIsFoldSymEncoding (s : List FoldSym) (f : List ℤ) :
    Decidable (IsFoldSymEncoding s f) :=
  decidable_of_iff _ isFoldSymEncoding_iff_eq_padFoldSym.symm

/-- Parallel 2-track LSD-first tape encoding an unfolding list `f` and natural number `n` in
length `L`. -/
def encodeTape2 (f : List ℤ) (n L : ℕ) : List (FoldSym × Fin 2) :=
  (padFoldSym L f).zip (lsdBits n L)

lemma encodeTape2_def (f : List ℤ) (n L : ℕ) :
    encodeTape2 f n L = (padFoldSym L f).zip (lsdBits n L) := rfl

@[simp, grind =] lemma length_encodeTape2 {f : List ℤ} {n L : ℕ} (hf : f.length ≤ L) :
    (encodeTape2 f n L).length = L := by
  simp [encodeTape2_def, length_padFoldSym hf]

@[simp, grind =] lemma map_fst_encodeTape2 {f : List ℤ} {n L : ℕ} (hf : f.length ≤ L) :
    (encodeTape2 f n L).map Prod.fst = padFoldSym L f := by
  rw [encodeTape2_def, List.map_fst_zip]
  simp [length_padFoldSym hf]

@[simp, grind =] lemma map_snd_encodeTape2 {f : List ℤ} {n L : ℕ} (hf : f.length ≤ L) :
    (encodeTape2 f n L).map Prod.snd = lsdBits n L := by
  rw [encodeTape2_def, List.map_snd_zip]
  simp [length_padFoldSym hf]

/-- Parallel 3-track LSD-first tape encoding an unfolding list `f` and natural numbers `n, x` in
length `L`. -/
def encodeTape3 (f : List ℤ) (n x L : ℕ) : List (FoldSym × Fin 2 × Fin 2) :=
  (padFoldSym L f).zip ((lsdBits n L).zip (lsdBits x L))

lemma encodeTape3_def (f : List ℤ) (n x L : ℕ) :
    encodeTape3 f n x L = (padFoldSym L f).zip ((lsdBits n L).zip (lsdBits x L)) := rfl

@[simp, grind =] lemma length_encodeTape3 {f : List ℤ} {n x L : ℕ} (hf : f.length ≤ L) :
    (encodeTape3 f n x L).length = L := by
  simp [encodeTape3_def, length_padFoldSym hf]

@[simp, grind =] lemma map_fst_encodeTape3 {f : List ℤ} {n x L : ℕ} (hf : f.length ≤ L) :
    (encodeTape3 f n x L).map Prod.fst = padFoldSym L f := by
  rw [encodeTape3_def, List.map_fst_zip]
  simp [length_padFoldSym hf]

@[simp, grind =] lemma map_snd_fst_encodeTape3 {f : List ℤ} {n x L : ℕ} (hf : f.length ≤ L) :
    (encodeTape3 f n x L).map (fun p ↦ p.2.1) = lsdBits n L := by
  have h1 : (encodeTape3 f n x L).map Prod.snd = (lsdBits n L).zip (lsdBits x L) := by
    rw [encodeTape3_def, List.map_snd_zip]
    simp [length_padFoldSym hf]
  calc
    (encodeTape3 f n x L).map (fun p ↦ p.2.1) =
        ((encodeTape3 f n x L).map Prod.snd).map Prod.fst := by
      rw [List.map_map]; rfl
    _ = ((lsdBits n L).zip (lsdBits x L)).map Prod.fst := by rw [h1]
    _ = lsdBits n L := by rw [List.map_fst_zip]; simp

@[simp, grind =] lemma map_snd_snd_encodeTape3 {f : List ℤ} {n x L : ℕ} (hf : f.length ≤ L) :
    (encodeTape3 f n x L).map (fun p ↦ p.2.2) = lsdBits x L := by
  have h1 : (encodeTape3 f n x L).map Prod.snd = (lsdBits n L).zip (lsdBits x L) := by
    rw [encodeTape3_def, List.map_snd_zip]
    simp [length_padFoldSym hf]
  calc
    (encodeTape3 f n x L).map (fun p ↦ p.2.2) =
        ((encodeTape3 f n x L).map Prod.snd).map Prod.snd := by
      rw [List.map_map]; rfl
    _ = ((lsdBits n L).zip (lsdBits x L)).map Prod.snd := by rw [h1]
    _ = lsdBits x L := by rw [List.map_snd_zip]; simp

end TapeUtilities

section PrivateAutomataHelpers

private def signInt (b : Bool) : ℤ := if b then 1 else -1

private lemma signInt_neg (b : Bool) : signInt (!b) = -signInt b := by
  cases b <;> rfl

private lemma signInt_ne_zero (b : Bool) : signInt b ≠ 0 := by
  cases b <;> decide

private lemma ofDigits_fin2_eq_zero_iff (bs : List (Fin 2)) :
    Nat.ofDigits 2 (bs.map Fin.val) = 0 ↔ ∀ b ∈ bs, b = 0 := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.map_cons, Nat.ofDigits_cons]
    constructor
    · intro h
      have hb0 : b.val = 0 := by omega
      have hbs0 : Nat.ofDigits 2 (bs.map Fin.val) = 0 := by omega
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact Fin.ext hb0
      · exact ih.mp hbs0 x hxs
    · intro h
      have hb : b = 0 := h b List.mem_cons_self
      have hbs : Nat.ofDigits 2 (bs.map Fin.val) = 0 :=
        ih.mpr fun x hx ↦ h x (List.mem_cons_of_mem b hx)
      simp [hb, hbs]

private lemma isFoldSymEncoding_nil_nil :
    IsFoldSymEncoding [] [] := by
  rw [isFoldSymEncoding_def]
  exact ⟨isUnfoldingList_nil, 0, rfl⟩

private lemma isFoldSymEncoding_zero_cons_iff (s : List FoldSym) :
    IsFoldSymEncoding (FoldSym.zero :: s) (unpadFoldSym (FoldSym.zero :: s)) ↔
      ∀ x ∈ s, x = .zero := by
  rw [unpadFoldSym_zero_cons, isFoldSymEncoding_def]
  simp only [isUnfoldingList_nil, List.map_nil, List.nil_append, true_and]
  constructor
  · rintro ⟨k, hk⟩ x hx
    have hmem : x ∈ List.replicate k FoldSym.zero := hk ▸ List.mem_cons_of_mem _ hx
    exact List.eq_of_mem_replicate hmem
  · intro hall
    refine ⟨s.length + 1, ?_⟩
    rw [List.replicate_succ]
    congr 1
    exact List.eq_replicate_iff.mpr ⟨rfl, hall⟩

private lemma isFoldSymEncoding_ne_zero_cons_iff {a : FoldSym} (ha : a ≠ .zero)
    (s : List FoldSym) :
    IsFoldSymEncoding (a :: s) (unpadFoldSym (a :: s)) ↔
      IsFoldSymEncoding s (unpadFoldSym s) := by
  have hunp : unpadFoldSym (a :: s) = a.toInt :: unpadFoldSym s := by
    cases a with
    | neg => rfl
    | zero => exact (ha rfl).elim
    | pos => rfl
  rw [hunp, isFoldSymEncoding_def, isFoldSymEncoding_def]
  simp only [isUnfoldingList_cons, FoldSym.toInt_mem_of_ne_zero ha, true_and, List.map_cons,
    FoldSym.ofInt_toInt, List.cons_append, List.cons.injEq, true_and]

/-- Explicit formula for `pfRunEndAt f n` (`1 ≤ |f|`, `1 ≤ n ≤ 2 ^ (|f| - 1)`):
`2 ^ |f| - 1` at the final run `n = 2 ^ (|f| - 1)`, and
`2 * n - (if pfAt (assocList f) n = 1 then 0 else 1)` otherwise. -/
theorem pfRunEndAt_eq_formula {f : List ℤ} (hf : IsUnfoldingList f) (hf1 : 1 ≤ f.length)
    {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 2 ^ (f.length - 1)) :
    pfRunEndAt f n =
      if n = 2 ^ (f.length - 1) then 2 ^ f.length - 1
      else 2 * n - (if pfAt (assocList f) n = 1 then 0 else 1) := by
  by_cases hlast : n = 2 ^ (f.length - 1)
  · simp only [hlast, ↓reduceIte]
    exact hf.pfRunEndAt_two_pow_sub_one (List.ne_nil_of_length_pos (by omega))
  · have hn_lt : n < 2 ^ (f.length - 1) := by omega
    have hf2 : 2 ≤ f.length := by
      by_contra hlt
      have hf_eq : f.length - 1 = 0 := by omega
      rw [hf_eq, Nat.pow_zero] at hn_lt
      omega
    have h := pfRunEndAt_add_eps_eq_two_mul hf hf2 hn1 hn_lt
    rw [pfEndEps_def] at h
    simp only [hlast, ↓reduceIte]
    by_cases hpe : pfAt (assocList f) n = 1
    · simp only [hpe, ↓reduceIte] at h ⊢; omega
    · simp only [hpe, ↓reduceIte] at h ⊢; omega

/-- Explicit formula for `pfRunStartAt f n` (`1 ≤ |f|`, `1 ≤ n ≤ 2 ^ (|f| - 1)`):
`1` at `n = 1`, and `2 * (n - 1) + (if pfAt (assocList f) (n - 1) = 1 then 1 else 0)` for
`n ≥ 2`. -/
theorem pfRunStartAt_eq_formula {f : List ℤ} (hf : IsUnfoldingList f) (hf1 : 1 ≤ f.length)
    {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 2 ^ (f.length - 1)) :
    pfRunStartAt f n =
      if n = 1 then 1
      else 2 * (n - 1) + (if pfAt (assocList f) (n - 1) = 1 then 1 else 0) := by
  by_cases h1 : n = 1
  · subst h1
    simp only [↓reduceIte]
    exact pfRunStartAt_one (List.ne_nil_of_length_pos (by omega))
  · have hn_ge : 2 ≤ n := by omega
    have hf2 : 2 ≤ f.length := by
      by_contra hlt
      have hf_eq : f.length - 1 = 0 := by omega
      rw [hf_eq, Nat.pow_zero] at hn2
      omega
    have hlen : (pfRuns f).length = 2 ^ (f.length - 1) :=
      length_pfRuns hf (List.ne_nil_of_length_pos (by omega))
    have hsucc : pfRunStartAt f n = pfRunEndAt f (n - 1) + 1 := by
      simpa [show n - 1 + 1 = n by omega] using
        pfRunStartAt_succ (f := f) (n := n - 1) (by omega) (by rw [hlen]; omega)
    have hE := pfRunEndAt_add_eps_eq_two_mul hf hf2 (n := n - 1) (by omega) (by omega)
    rw [pfEndEps_def] at hE
    simp only [h1, ↓reduceIte]
    by_cases hpe : pfAt (assocList f) (n - 1) = 1
    · simp only [hpe, ↓reduceIte] at hE ⊢; omega
    · simp only [hpe, ↓reduceIte] at hE ⊢; omega

/-- Explicit linear formula for `2 * pfRunLenAt f n` (`1 ≤ |f|`, `1 ≤ n ≤ 2 ^ (|f| - 1)`). -/
theorem two_mul_pfRunLenAt_eq_formula {f : List ℤ} (hf : IsUnfoldingList f)
    (hf1 : 1 ≤ f.length) {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 2 ^ (f.length - 1)) :
    2 * (pfRunLenAt f n : ℤ) =
      4 + (if n = 2 ^ (f.length - 1) then (-1 : ℤ) else pfAt (assocList f) n) -
        (if n = 1 then (1 : ℤ) else pfAt (assocList f) (n - 1)) := by
  have h1pow : 1 ≤ 2 ^ (f.length - 1) := Nat.one_le_two_pow
  have hlen : (pfRuns f).length = 2 ^ (f.length - 1) :=
    length_pfRuns hf (List.ne_nil_of_length_pos (by omega))
  have hSR := pfRunStartAt_add_pfRunLenAt (f := f) hn1 (by rw [hlen]; exact hn2)
  rw [pfRunStartAt_eq_formula hf hf1 hn1 hn2, pfRunEndAt_eq_formula hf hf1 hn1 hn2] at hSR
  have hpow : 2 ^ f.length = 2 * 2 ^ (f.length - 1) := by
    conv_lhs => rw [show f.length = (f.length - 1) + 1 by omega, Nat.pow_succ']
  rw [hpow] at hSR
  by_cases hlast : n = 2 ^ (f.length - 1) <;> by_cases h1 : n = 1
  · subst h1
    have hpow1 : 2 ^ (f.length - 1) = 1 := hlast.symm
    simp only [hpow1, ↓reduceIte] at hSR ⊢
    omega
  · subst hlast
    have hmem_m : pfAt (assocList f) (2 ^ (f.length - 1) - 1) = 1 ∨
        pfAt (assocList f) (2 ^ (f.length - 1) - 1) = -1 :=
      hf.assocList.pfAt_mem (by omega) (by rw [length_assocList]; omega)
    simp only [h1, ↓reduceIte] at hSR ⊢
    rcases hmem_m with hm | hm <;> rw [hm] at hSR ⊢ <;> norm_num at hSR ⊢ <;> omega
  · subst h1
    have hmem_n : pfAt (assocList f) 1 = 1 ∨ pfAt (assocList f) 1 = -1 :=
      hf.assocList.pfAt_mem (by omega) (by rw [length_assocList]; omega)
    simp only [↓reduceIte] at hSR ⊢
    simp only [hlast, ↓reduceIte] at hSR ⊢
    rcases hmem_n with hn | hn <;> rw [hn] at hSR ⊢ <;> norm_num at hSR ⊢ <;> omega
  · have hmem_n : pfAt (assocList f) n = 1 ∨ pfAt (assocList f) n = -1 :=
      hf.assocList.pfAt_mem hn1 (by rw [length_assocList]; omega)
    have hmem_m : pfAt (assocList f) (n - 1) = 1 ∨ pfAt (assocList f) (n - 1) = -1 :=
      hf.assocList.pfAt_mem (by omega) (by rw [length_assocList]; omega)
    simp only [h1, hlast, ↓reduceIte] at hSR ⊢
    rcases hmem_n with hn | hn <;> rcases hmem_m with hm | hm <;>
      rw [hn, hm] at hSR ⊢ <;> norm_num at hSR ⊢ <;> omega

end PrivateAutomataHelpers

section LnkAutomaton

/-- Transition function of `lnkDFA`. -/
def lnkStep : Option (Fin 2) → FoldSym × Fin 2 → Option (Fin 2)
  | some 0, (.pos, 1) => some 0
  | some 0, (.neg, 1) => some 0
  | some 0, (.zero, 0) => some 1
  | some 1, (.zero, 0) => some 1
  | _, _ => none

/-- 3-state DFA `lnk` matching `([-1,1]|[1,1])*[0,0]*`: accepts valid
unfolding encodings `f` paired with the LSD-first binary expansion of `2 ^ |f| - 1`. -/
def lnkDFA : DFA (FoldSym × Fin 2) (Option (Fin 2)) where
  step := lnkStep
  start := some 0
  accept := {some 0, some 1}

lemma lnkDFA_def : lnkDFA = ⟨lnkStep, some 0, {some 0, some 1}⟩ := rfl

private lemma lnkDFA_evalFrom_none (w : List (FoldSym × Fin 2)) :
    lnkDFA.evalFrom none w = none := by
  induction w with
  | nil => rfl
  | cons p w ih => simpa [lnkDFA, lnkStep] using ih

private lemma lnkDFA_evalFrom_one (w : List (FoldSym × Fin 2)) :
    lnkDFA.evalFrom (some 1) w ∈ lnkDFA.accept ↔ ∀ p ∈ w, p = (.zero, 0) := by
  induction w with
  | nil => simp [lnkDFA]
  | cons p w ih =>
    rcases p with ⟨sf, b⟩
    cases sf <;> fin_cases b
    all_goals
      try
        change lnkDFA.evalFrom none w ∈ lnkDFA.accept ↔ _
        rw [lnkDFA_evalFrom_none]
        simp [lnkDFA]
    change lnkDFA.evalFrom (some 1) w ∈ lnkDFA.accept ↔ _
    rw [ih]
    simp

/-- Acceptance characterization of `lnkDFA`. -/
theorem mem_accepts_lnkDFA (w : List (FoldSym × Fin 2)) :
    w ∈ lnkDFA.accepts ↔
      IsFoldSymEncoding (w.map Prod.fst) (unpadFoldSym (w.map Prod.fst)) ∧
        Nat.ofDigits 2 ((w.map Prod.snd).map Fin.val) =
          2 ^ (unpadFoldSym (w.map Prod.fst)).length - 1 := by
  rw [DFA.mem_accepts, DFA.eval]
  change lnkDFA.evalFrom (some 0) w ∈ lnkDFA.accept ↔ _
  induction w with
  | nil => simp [lnkDFA, isFoldSymEncoding_nil_nil]
  | cons p w ih =>
    rcases p with ⟨sf, b⟩
    simp only [DFA.evalFrom_cons, List.map_cons, Nat.ofDigits_cons]
    by_cases hsf : sf = .zero
    · subst hsf
      rw [isFoldSymEncoding_zero_cons_iff, unpadFoldSym_zero_cons]
      fin_cases b
      · change lnkDFA.evalFrom (some 1) w ∈ lnkDFA.accept ↔ _
        rw [lnkDFA_evalFrom_one]
        simp only [Nat.zero_add, List.length_nil, Nat.pow_zero, Nat.sub_self,
          Nat.mul_eq_zero, OfNat.ofNat_ne_zero, false_or, ofDigits_fin2_eq_zero_iff]
        constructor
        · intro h
          refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
          · rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩; rw [h q hq]
          · rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩; rw [h q hq]
        · rintro ⟨hf, hb⟩ q hq
          exact Prod.ext (hf q.1 (List.mem_map_of_mem hq)) (hb q.2 (List.mem_map_of_mem hq))
      · change lnkDFA.evalFrom none w ∈ lnkDFA.accept ↔ _
        rw [lnkDFA_evalFrom_none]
        simp [lnkDFA]
    · rw [isFoldSymEncoding_ne_zero_cons_iff hsf]
      have hunp : (unpadFoldSym (sf :: w.map Prod.fst)).length =
          (unpadFoldSym (w.map Prod.fst)).length + 1 := by
        cases sf with
        | neg | pos => simp
        | zero => exact (hsf rfl).elim
      rw [hunp, Nat.pow_succ']
      have h1pow : 1 ≤ 2 ^ (unpadFoldSym (w.map Prod.fst)).length := Nat.one_le_two_pow
      rcases b with ⟨_ | _ | _, hb⟩
      · dsimp only
        have hst : lnkDFA.step (some 0) (sf, 0) = none := by
          cases sf with
          | neg | pos => rfl
          | zero => exact (hsf rfl).elim
        change lnkDFA.evalFrom (lnkDFA.step (some 0) (sf, 0)) w ∈ lnkDFA.accept ↔ _
        rw [hst, lnkDFA_evalFrom_none]
        simp only [lnkDFA, Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_self,
          Nat.zero_add, false_iff, not_and]
        intro _; omega
      · dsimp only
        have hst : lnkDFA.step (some 0) (sf, 1) = some 0 := by
          cases sf with
          | neg | pos => rfl
          | zero => exact (hsf rfl).elim
        change lnkDFA.evalFrom (lnkDFA.step (some 0) (sf, 1)) w ∈ lnkDFA.accept ↔ _
        rw [hst, ih]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
      · omega

end LnkAutomaton

section FoldAutomaton

/-- Nine semantic states of `foldDFAO`. -/
inductive FoldState : Type
  | dead : FoldState
  | wait1 : FoldState
  | wait1Ended : FoldState
  | saw1 (pos : Bool) : FoldState
  | doneLive (val : Bool) : FoldState
  | doneEnded (val : Bool) : FoldState
  deriving DecidableEq, Repr

instance instFintypeFoldState : Fintype FoldState where
  elems := ⟨↑([.dead, .wait1, .wait1Ended, .saw1 false, .saw1 true,
    .doneLive false, .doneLive true, .doneEnded false, .doneEnded true] : List FoldState),
    by decide⟩
  complete s := by
    cases s with
    | dead | wait1 | wait1Ended => decide
    | saw1 b | doneLive b | doneEnded b => cases b <;> decide

/-- Transition function of `foldDFAO`. -/
def foldStep : FoldState → FoldSym × Fin 2 → FoldState
  | .dead, _ => .dead
  | .wait1, (.zero, 0) => .wait1Ended
  | .wait1, (.zero, 1) => .dead
  | .wait1, (_, 0) => .wait1
  | .wait1, (sf, 1) => .saw1 (sf == .pos)
  | .wait1Ended, (.zero, 0) => .wait1Ended
  | .wait1Ended, _ => .dead
  | .saw1 p, (.zero, 0) => .doneEnded p
  | .saw1 _, (.zero, 1) => .dead
  | .saw1 p, (_, 0) => .doneLive p
  | .saw1 p, (_, 1) => .doneLive (!p)
  | .doneLive v, (.zero, 0) => .doneEnded v
  | .doneLive _, (.zero, 1) => .dead
  | .doneLive v, (_, _) => .doneLive v
  | .doneEnded v, (.zero, 0) => .doneEnded v
  | .doneEnded _, _ => .dead

/-- Output function of `foldDFAO`. -/
def foldOutput : FoldState → ℤ
  | .saw1 p => if p then 1 else -1
  | .doneLive v => if v then 1 else -1
  | .doneEnded v => if v then 1 else -1
  | _ => 0

/-- 9-state DFAO `FOLD` evaluating `pfAt (unpadFoldSym f) n` on LSD-first
parallel tapes `(f, n)`. -/
def foldDFAO : TauCeti.DFAO (FoldSym × Fin 2) FoldState ℤ where
  step := foldStep
  start := .wait1
  output := foldOutput

lemma foldDFAO_def : foldDFAO = ⟨foldStep, .wait1, foldOutput⟩ := rfl

private lemma foldDFAO_evalFrom_dead (w : List (FoldSym × Fin 2)) :
    foldDFAO.evalFrom .dead w = .dead := by
  induction w with
  | nil => simp [TauCeti.DFAO.evalFrom_nil]
  | cons _ _ ih => simpa [foldDFAO, foldStep] using ih

private lemma foldDFAO_evalFrom_wait1Ended (w : List (FoldSym × Fin 2)) :
    foldDFAO.output (foldDFAO.evalFrom .wait1Ended w) = 0 := by
  induction w with
  | nil => simp [TauCeti.DFAO.evalFrom_nil, foldDFAO, foldOutput]
  | cons p w ih =>
    rcases p with ⟨sf, b⟩
    cases sf <;> fin_cases b
    all_goals
      simp only [TauCeti.DFAO.evalFrom_cons]
      try change foldDFAO.output (foldDFAO.evalFrom .dead w) = 0
      try rw [foldDFAO_evalFrom_dead]; rfl
    exact ih

private lemma foldDFAO_evalFrom_doneEnded (v : Bool) (w : List (FoldSym × Fin 2)) :
    foldDFAO.output (foldDFAO.evalFrom (.doneEnded v) w) =
      if ∀ p ∈ w, p = (.zero, 0) then signInt v else 0 := by
  induction w with
  | nil => simp [TauCeti.DFAO.evalFrom_nil, foldDFAO, foldOutput, signInt]
  | cons p w ih =>
    rcases p with ⟨sf, b⟩
    cases sf <;> fin_cases b
    all_goals
      simp only [TauCeti.DFAO.evalFrom_cons]
      try
        change foldDFAO.output (foldDFAO.evalFrom .dead w) = _
        rw [foldDFAO_evalFrom_dead]
        simp [foldDFAO, foldOutput]
    change foldDFAO.output (foldDFAO.evalFrom (.doneEnded v) w) = _
    rw [ih]
    simp

private lemma foldDFAO_evalFrom_doneLive (v : Bool) (w : List (FoldSym × Fin 2)) :
    foldDFAO.output (foldDFAO.evalFrom (.doneLive v) w) =
      if IsFoldSymEncoding (w.map Prod.fst) (unpadFoldSym (w.map Prod.fst)) ∧
          Nat.ofDigits 2 ((w.map Prod.snd).map Fin.val) <
            2 ^ (unpadFoldSym (w.map Prod.fst)).length then
        signInt v
      else 0 := by
  induction w with
  | nil =>
    simp [TauCeti.DFAO.evalFrom_nil, foldDFAO, foldOutput, isFoldSymEncoding_nil_nil, signInt]
  | cons p w ih =>
    rcases p with ⟨sf, b⟩
    simp only [TauCeti.DFAO.evalFrom_cons]
    by_cases hsf : sf = .zero
    · subst hsf
      simp only [List.map_cons, Nat.ofDigits_cons]
      simp_rw [isFoldSymEncoding_zero_cons_iff, unpadFoldSym_zero_cons]
      rcases b with ⟨_ | _ | _, hb⟩
      · change foldDFAO.output (foldDFAO.evalFrom (.doneEnded v) w) = _
        rw [foldDFAO_evalFrom_doneEnded]
        congr 1
        refine propext ?_
        simp only [Nat.zero_add, List.length_nil, Nat.pow_zero, Nat.lt_one_iff,
          Nat.mul_eq_zero, OfNat.ofNat_ne_zero, false_or, ofDigits_fin2_eq_zero_iff]
        constructor
        · intro h
          exact ⟨fun x hx ↦ by rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩; rw [h q hq],
            fun y hy ↦ by rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩; rw [h q hq]⟩
        · rintro ⟨h1, h2⟩ q hq
          exact Prod.ext (h1 q.1 (List.mem_map_of_mem hq)) (h2 q.2 (List.mem_map_of_mem hq))
      · change foldDFAO.output (foldDFAO.evalFrom .dead w) = _
        rw [foldDFAO_evalFrom_dead]
        simp [foldDFAO, foldOutput]
      · omega
    · have hst : foldDFAO.step (.doneLive v) (sf, b) = .doneLive v := by
        cases sf with
        | neg | pos => rfl
        | zero => exact (hsf rfl).elim
      change foldDFAO.output (foldDFAO.evalFrom (foldDFAO.step (.doneLive v) (sf, b)) w) = _
      rw [hst, ih]
      simp only [List.map_cons, Nat.ofDigits_cons]
      simp_rw [isFoldSymEncoding_ne_zero_cons_iff hsf]
      have hunp : (unpadFoldSym (sf :: w.map Prod.fst)).length =
          (unpadFoldSym (w.map Prod.fst)).length + 1 := by
        cases sf with
        | neg | pos => simp
        | zero => exact (hsf rfl).elim
      rw [hunp, Nat.pow_succ']
      have hlt : b.val + 2 * Nat.ofDigits 2 ((w.map Prod.snd).map Fin.val) <
          2 * 2 ^ (unpadFoldSym (w.map Prod.fst)).length ↔
          Nat.ofDigits 2 ((w.map Prod.snd).map Fin.val) <
            2 ^ (unpadFoldSym (w.map Prod.fst)).length := by
        have := b.isLt; omega
      simp only [hlt]

private lemma foldDFAO_evalFrom_saw1 (p0 : Bool) (w : List (FoldSym × Fin 2)) :
    foldDFAO.output (foldDFAO.evalFrom (.saw1 p0) w) =
      if IsFoldSymEncoding (w.map Prod.fst) (unpadFoldSym (w.map Prod.fst)) ∧
          Nat.ofDigits 2 ((w.map Prod.snd).map Fin.val) <
            2 ^ (unpadFoldSym (w.map Prod.fst)).length then
        if Nat.ofDigits 2 ((w.map Prod.snd).map Fin.val) % 2 = 0 then signInt p0
        else -signInt p0
      else 0 := by
  cases w with
  | nil =>
    simp [TauCeti.DFAO.evalFrom_nil, foldDFAO, foldOutput, isFoldSymEncoding_nil_nil, signInt]
  | cons p w =>
    rcases p with ⟨sf, b⟩
    simp only [TauCeti.DFAO.evalFrom_cons]
    by_cases hsf : sf = .zero
    · subst hsf
      simp only [List.map_cons, Nat.ofDigits_cons]
      simp_rw [isFoldSymEncoding_zero_cons_iff]
      rcases b with ⟨_ | _ | _, hb⟩
      · dsimp only
        change foldDFAO.output (foldDFAO.evalFrom (.doneEnded p0) w) = _
        rw [foldDFAO_evalFrom_doneEnded]
        have hiff : (∀ q ∈ w, q = (.zero, 0)) ↔
            (∀ x ∈ w.map Prod.fst, x = .zero) ∧
              0 + 2 * Nat.ofDigits 2 ((w.map Prod.snd).map Fin.val) <
                2 ^ (unpadFoldSym (FoldSym.zero :: w.map Prod.fst)).length := by
          simp only [unpadFoldSym_zero_cons, Nat.zero_add, List.length_nil, Nat.pow_zero,
            Nat.lt_one_iff, Nat.mul_eq_zero, OfNat.ofNat_ne_zero, false_or,
            ofDigits_fin2_eq_zero_iff]
          constructor
          · intro h
            exact ⟨fun x hx ↦ by rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩; rw [h q hq],
              fun y hy ↦ by rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩; rw [h q hq]⟩
          · rintro ⟨h1, h2⟩ q hq
            exact Prod.ext (h1 q.1 (List.mem_map_of_mem hq)) (h2 q.2 (List.mem_map_of_mem hq))
        by_cases h1 : ∀ q ∈ w, q = (.zero, 0)
        · have h2 := hiff.mp h1
          simp only [eq_true h1, eq_true h2, ↓reduceIte]
          simp only [Nat.zero_add, Nat.mul_mod_right, ↓reduceIte]
        · have h2 : ¬ ((∀ x ∈ w.map Prod.fst, x = .zero) ∧
              0 + 2 * Nat.ofDigits 2 ((w.map Prod.snd).map Fin.val) <
                2 ^ (unpadFoldSym (FoldSym.zero :: w.map Prod.fst)).length) :=
            fun hc ↦ h1 (hiff.mpr hc)
          simp only [eq_false h1, eq_false h2, ↓reduceIte]
      · change foldDFAO.output (foldDFAO.evalFrom .dead w) = _
        rw [foldDFAO_evalFrom_dead]
        simp [foldDFAO, foldOutput]
      · omega
    · simp only [List.map_cons, Nat.ofDigits_cons]
      simp_rw [isFoldSymEncoding_ne_zero_cons_iff hsf]
      have hunp : (unpadFoldSym (sf :: w.map Prod.fst)).length =
          (unpadFoldSym (w.map Prod.fst)).length + 1 := by
        cases sf with
        | neg | pos => simp
        | zero => exact (hsf rfl).elim
      rcases b with ⟨_ | _ | _, hb⟩
      · dsimp only
        have hst : foldDFAO.step (.saw1 p0) (sf, 0) = .doneLive p0 := by
          cases sf with
          | neg | pos => rfl
          | zero => exact (hsf rfl).elim
        change foldDFAO.output (foldDFAO.evalFrom (foldDFAO.step (.saw1 p0) (sf, 0)) w) = _
        rw [hst, foldDFAO_evalFrom_doneLive]
        have hpow : 2 ^ (unpadFoldSym (sf :: w.map Prod.fst)).length =
            2 * 2 ^ (unpadFoldSym (w.map Prod.fst)).length := by
          rw [hunp, Nat.pow_succ']
        by_cases h1 : IsFoldSymEncoding (w.map Prod.fst) (unpadFoldSym (w.map Prod.fst)) ∧
            Nat.ofDigits 2 ((w.map Prod.snd).map Fin.val) <
              2 ^ (unpadFoldSym (w.map Prod.fst)).length
        · have h2 : IsFoldSymEncoding (w.map Prod.fst) (unpadFoldSym (w.map Prod.fst)) ∧
              0 + 2 * Nat.ofDigits 2 ((w.map Prod.snd).map Fin.val) <
                2 ^ (unpadFoldSym (sf :: w.map Prod.fst)).length :=
            ⟨h1.1, by rw [hpow]; have := h1.2; omega⟩
          simp only [eq_true h1, eq_true h2, ↓reduceIte]
          simp only [Nat.zero_add, Nat.mul_mod_right, ↓reduceIte]
        · have h2 : ¬ (IsFoldSymEncoding (w.map Prod.fst) (unpadFoldSym (w.map Prod.fst)) ∧
              0 + 2 * Nat.ofDigits 2 ((w.map Prod.snd).map Fin.val) <
                2 ^ (unpadFoldSym (sf :: w.map Prod.fst)).length) :=
            fun hc ↦ h1 ⟨hc.1, by have := hc.2; rw [hpow] at this; omega⟩
          simp only [eq_false h1, eq_false h2, ↓reduceIte]
      · dsimp only
        have hst : foldDFAO.step (.saw1 p0) (sf, 1) = .doneLive (!p0) := by
          cases sf with
          | neg | pos => rfl
          | zero => exact (hsf rfl).elim
        change foldDFAO.output (foldDFAO.evalFrom (foldDFAO.step (.saw1 p0) (sf, 1)) w) = _
        rw [hst, foldDFAO_evalFrom_doneLive, signInt_neg]
        have hpow : 2 ^ (unpadFoldSym (sf :: w.map Prod.fst)).length =
            2 * 2 ^ (unpadFoldSym (w.map Prod.fst)).length := by
          rw [hunp, Nat.pow_succ']
        have hmod : ¬ (0 + 1 + 2 * Nat.ofDigits 2 ((w.map Prod.snd).map Fin.val)) % 2 = 0 := by
          omega
        by_cases h1 : IsFoldSymEncoding (w.map Prod.fst) (unpadFoldSym (w.map Prod.fst)) ∧
            Nat.ofDigits 2 ((w.map Prod.snd).map Fin.val) <
              2 ^ (unpadFoldSym (w.map Prod.fst)).length
        · have h2 : IsFoldSymEncoding (w.map Prod.fst) (unpadFoldSym (w.map Prod.fst)) ∧
              0 + 1 + 2 * Nat.ofDigits 2 ((w.map Prod.snd).map Fin.val) <
                2 ^ (unpadFoldSym (sf :: w.map Prod.fst)).length :=
            ⟨h1.1, by rw [hpow]; have := h1.2; omega⟩
          simp only [eq_true h1, eq_true h2, eq_false hmod, ↓reduceIte]
        · have h2 : ¬ (IsFoldSymEncoding (w.map Prod.fst) (unpadFoldSym (w.map Prod.fst)) ∧
              0 + 1 + 2 * Nat.ofDigits 2 ((w.map Prod.snd).map Fin.val) <
                2 ^ (unpadFoldSym (sf :: w.map Prod.fst)).length) :=
            fun hc ↦ h1 ⟨hc.1, by have := hc.2; rw [hpow] at this; omega⟩
          simp only [eq_false h1, eq_false h2, ↓reduceIte]
      · omega

/-- Correctness of `foldDFAO`: evaluates `pfAt (unpadFoldSym f) n` on every valid tape `w`,
and returns `0` on invalid encodings or out-of-range indices. -/
theorem output_eval_foldDFAO (w : List (FoldSym × Fin 2)) :
    foldDFAO.output (foldDFAO.eval w) =
      if IsFoldSymEncoding (w.map Prod.fst) (unpadFoldSym (w.map Prod.fst)) then
        pfAt (unpadFoldSym (w.map Prod.fst)) (Nat.ofDigits 2 ((w.map Prod.snd).map Fin.val))
      else 0 := by
  rw [TauCeti.DFAO.eval_eq_evalFrom]
  change foldDFAO.output (foldDFAO.evalFrom .wait1 w) = _
  induction w with
  | nil => simp [TauCeti.DFAO.evalFrom_nil, foldDFAO, foldOutput]
  | cons p w ih =>
    rcases p with ⟨sf, b⟩
    simp only [TauCeti.DFAO.evalFrom_cons, List.map_cons, Nat.ofDigits_cons]
    by_cases hsf : sf = .zero
    · subst hsf
      rw [unpadFoldSym_zero_cons]
      fin_cases b
      · change foldDFAO.output (foldDFAO.evalFrom .wait1Ended w) = _
        rw [foldDFAO_evalFrom_wait1Ended]
        simp [pfAt_def]
      · change foldDFAO.output (foldDFAO.evalFrom .dead w) = _
        rw [foldDFAO_evalFrom_dead]
        simp [foldDFAO, foldOutput, pfAt_def]
    · simp_rw [isFoldSymEncoding_ne_zero_cons_iff hsf]
      have hunp : unpadFoldSym (sf :: w.map Prod.fst) =
          sf.toInt :: unpadFoldSym (w.map Prod.fst) := by
        cases sf with
        | neg | pos => simp
        | zero => exact (hsf rfl).elim
      rw [hunp]
      rcases b with ⟨_ | _ | _, hb⟩
      · dsimp only
        have hst : foldDFAO.step .wait1 (sf, 0) = .wait1 := by
          cases sf with
          | neg | pos => rfl
          | zero => exact (hsf rfl).elim
        change foldDFAO.output (foldDFAO.evalFrom (foldDFAO.step .wait1 (sf, 0)) w) = _
        rw [hst, ih]
        split_ifs with henc
        · simp only [Nat.zero_add]
          set n' := Nat.ofDigits 2 ((w.map Prod.snd).map Fin.val)
          rcases eq_or_ne n' 0 with hn0 | hn0
          · simp [hn0]
          · by_cases hlt : n' < 2 ^ (unpadFoldSym (w.map Prod.fst)).length
            · rw [pfAt_two_mul (by omega) (by rw [List.length_cons, Nat.pow_succ']; omega)]
            · rw [pfAt_eq_zero_of_le (by omega),
                pfAt_eq_zero_of_le (by rw [List.length_cons, Nat.pow_succ']; omega)]
        · rfl
      · dsimp only
        have hst : foldDFAO.step .wait1 (sf, 1) = .saw1 (sf == .pos) := by
          cases sf with
          | neg | pos => rfl
          | zero => exact (hsf rfl).elim
        change foldDFAO.output (foldDFAO.evalFrom (foldDFAO.step .wait1 (sf, 1)) w) = _
        rw [hst, foldDFAO_evalFrom_saw1]
        set n' := Nat.ofDigits 2 ((w.map Prod.snd).map Fin.val)
        by_cases henc : IsFoldSymEncoding (w.map Prod.fst) (unpadFoldSym (w.map Prod.fst))
        · by_cases hlt : n' < 2 ^ (unpadFoldSym (w.map Prod.fst)).length
          · simp only [henc, hlt, and_self, ↓reduceIte]
            rw [Nat.add_comm 1 (2 * n'),
              pfAt_two_mul_add_one_mod (List.cons_ne_nil _ _)
                (by rw [List.length_cons, Nat.pow_succ']; omega)]
            cases sf with
            | neg | pos => simp [signInt]
            | zero => exact (hsf rfl).elim
          · simp only [henc, hlt, and_false, ↓reduceIte]
            rw [pfAt_eq_zero_of_le (by rw [List.length_cons, Nat.pow_succ']; omega)]
        · simp [henc]
      · omega

end FoldAutomaton

section AssocAutomaton

/-- Transition function of `assocDFA`. -/
def assocStep : Option (Fin 6) → FoldSym × FoldSym → Option (Fin 6)
  | some 0, (.pos, .pos) => some 1
  | some 0, (.pos, .neg) => some 2
  | some 0, (.neg, .pos) => some 3
  | some 0, (.neg, .neg) => some 4
  | some 1, (.pos, .neg) => some 1
  | some 1, (.pos, .pos) => some 2
  | some 1, (.pos, .zero) => some 5
  | some 2, (.neg, .neg) => some 1
  | some 2, (.neg, .pos) => some 2
  | some 2, (.neg, .zero) => some 5
  | some 3, (.neg, .neg) => some 3
  | some 3, (.neg, .pos) => some 4
  | some 3, (.neg, .zero) => some 5
  | some 4, (.pos, .neg) => some 3
  | some 4, (.pos, .pos) => some 4
  | some 4, (.pos, .zero) => some 5
  | some 5, (.zero, .zero) => some 5
  | _, _ => none

/-- 7-state DFA `assoc` (6 live states plus dead state) accepting
valid pairs `(f, g)` with `2 ≤ |f|` and `g = assocList f`. -/
def assocDFA : DFA (FoldSym × FoldSym) (Option (Fin 6)) where
  step := assocStep
  start := some 0
  accept := {some 5}

lemma assocDFA_def : assocDFA = ⟨assocStep, some 0, {some 5}⟩ := rfl

private lemma assocDFA_evalFrom_none (w : List (FoldSym × FoldSym)) :
    assocDFA.evalFrom none w = none := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simpa [assocDFA, assocStep] using ih

private lemma assocDFA_evalFrom_five (w : List (FoldSym × FoldSym)) :
    assocDFA.evalFrom (some 5) w ∈ assocDFA.accept ↔ ∀ p ∈ w, p = (.zero, .zero) := by
  induction w with
  | nil => simp [assocDFA]
  | cons p w ih =>
    rcases p with ⟨af, ag⟩
    cases af <;> cases ag
    all_goals
      try
        change assocDFA.evalFrom none w ∈ assocDFA.accept ↔ _
        rw [assocDFA_evalFrom_none]
        simp [assocDFA]
    change assocDFA.evalFrom (some 5) w ∈ assocDFA.accept ↔ _
    rw [ih]
    simp

private def assocMidState (f0 want : Bool) : Fin 6 :=
  match f0, want with
  | true, true => 1
  | true, false => 2
  | false, false => 3
  | false, true => 4

private lemma assocDFA_evalFrom_mid (w : List (FoldSym × FoldSym)) (f0 want : Bool) :
    assocDFA.evalFrom (some (assocMidState f0 want)) w ∈ assocDFA.accept ↔
      IsFoldSymEncoding (w.map Prod.fst) (unpadFoldSym (w.map Prod.fst)) ∧
        IsFoldSymEncoding (w.map Prod.snd) (unpadFoldSym (w.map Prod.snd)) ∧
        ∃ rest : List ℤ,
          unpadFoldSym (w.map Prod.fst) = signInt want :: rest ∧
          unpadFoldSym (w.map Prod.snd) = rest.map (fun t ↦ -signInt f0 * t) := by
  induction w generalizing want with
  | nil =>
    cases f0 <;> cases want <;> simp [assocDFA, assocMidState]
  | cons p w ih =>
    rcases p with ⟨af, ag⟩
    simp only [DFA.evalFrom_cons, List.map_cons]
    by_cases haf : af = .zero
    · subst haf
      have hst : assocDFA.step (some (assocMidState f0 want)) (.zero, ag) = none := by
        cases f0 <;> cases want <;> cases ag <;> rfl
      rw [hst, assocDFA_evalFrom_none]
      simp [assocDFA]
    · rw [isFoldSymEncoding_ne_zero_cons_iff haf]
      by_cases hmatch : (af == .pos) = want
      · have hunpf : unpadFoldSym (af :: w.map Prod.fst) =
            signInt want :: unpadFoldSym (w.map Prod.fst) := by
          cases af with
          | neg | pos => cases want <;> simp_all [signInt]
          | zero => exact (haf rfl).elim
        by_cases hag : ag = .zero
        · subst hag
          have hst : assocDFA.step (some (assocMidState f0 want)) (af, .zero) = some 5 := by
            cases f0 <;> cases want <;> cases af <;> simp_all [assocDFA, assocStep, assocMidState]
          rw [hst, assocDFA_evalFrom_five, isFoldSymEncoding_zero_cons_iff, hunpf,
            unpadFoldSym_zero_cons]
          constructor
          · intro hall
            have hf0 : ∀ x ∈ w.map Prod.fst, x = .zero := fun x hx ↦ by
              rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩; rw [hall q hq]
            have hg0 : ∀ y ∈ w.map Prod.snd, y = .zero := fun y hy ↦ by
              rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩; rw [hall q hq]
            have hunp0 : unpadFoldSym (w.map Prod.fst) = [] := by
              cases hw : w.map Prod.fst with
              | nil => rfl
              | cons a t =>
                have : a = .zero := hf0 a (hw ▸ List.mem_cons_self)
                subst this; rfl
            refine ⟨?_, hg0, [], ?_, rfl⟩
            · rw [isFoldSymEncoding_def, hunp0]
              exact ⟨isUnfoldingList_nil, (w.map Prod.fst).length,
                by simpa using List.eq_replicate_iff.mpr ⟨rfl, hf0⟩⟩
            · simp [hunp0]
          · rintro ⟨hencf, hg0, rest, hrest, hmap⟩
            simp only [List.cons.injEq, true_and] at hrest
            have hrest_nil : rest = [] := by
              have := congrArg List.length hmap.symm
              simpa using this
            have hunp0 : unpadFoldSym (w.map Prod.fst) = [] := hrest.trans hrest_nil
            have hf0 : ∀ x ∈ w.map Prod.fst, x = .zero := by
              rw [isFoldSymEncoding_def, hunp0] at hencf
              rcases hencf with ⟨_, k, hk⟩
              intro x hx
              exact List.eq_of_mem_replicate (by simpa [hk] using hx)
            intro q hq
            exact Prod.ext (hf0 q.1 (List.mem_map_of_mem hq)) (hg0 q.2 (List.mem_map_of_mem hq))
        · let want' : Bool := (!f0) == (ag == .pos)
          have hst : assocDFA.step (some (assocMidState f0 want)) (af, ag) =
              some (assocMidState f0 want') := by
            cases f0 <;> cases want <;> cases af <;> cases ag <;>
              first
              | rfl
              | exact (haf rfl).elim
              | exact (hag rfl).elim
              | simp_all [assocMidState]
          rw [hst, ih want', isFoldSymEncoding_ne_zero_cons_iff hag, hunpf]
          have hunpg : unpadFoldSym (ag :: w.map Prod.snd) =
              (-signInt f0 * signInt want') :: unpadFoldSym (w.map Prod.snd) := by
            cases f0 <;> cases ag with
            | neg | pos => simp [want', signInt]
            | zero => exact (hag rfl).elim
          rw [hunpg]
          constructor
          · rintro ⟨hf, hg, rest, hrf, hrg⟩
            refine ⟨hf, hg, signInt want' :: rest, by simp [hrf], by simp [hrg]⟩
          · rintro ⟨hf, hg, rest, hrf, hrg⟩
            simp only [List.cons.injEq, true_and] at hrf
            cases rest with
            | nil => simp at hrg
            | cons r rest' =>
              simp only [List.map_cons, List.cons.injEq] at hrg
              have hr : r = signInt want' :=
                (mul_left_cancel₀ (neg_ne_zero.mpr (signInt_ne_zero f0)) hrg.1.symm)
              subst hr
              exact ⟨hf, hg, rest', hrf, hrg.2⟩
      · have hst : assocDFA.step (some (assocMidState f0 want)) (af, ag) = none := by
          cases f0 <;> cases want <;> cases af <;> cases ag <;>
            simp_all [assocDFA, assocStep, assocMidState]
        rw [hst, assocDFA_evalFrom_none]
        simp only [assocDFA, Set.mem_singleton_iff, reduceCtorEq, false_iff, not_and, not_exists]
        intro _ _ rest hrf _
        cases af <;> cases want <;> simp_all [signInt]

/-- Acceptance characterization of `assocDFA`. -/
theorem mem_accepts_assocDFA (w : List (FoldSym × FoldSym)) :
    w ∈ assocDFA.accepts ↔
      IsFoldSymEncoding (w.map Prod.fst) (unpadFoldSym (w.map Prod.fst)) ∧
        IsFoldSymEncoding (w.map Prod.snd) (unpadFoldSym (w.map Prod.snd)) ∧
        2 ≤ (unpadFoldSym (w.map Prod.fst)).length ∧
        unpadFoldSym (w.map Prod.snd) = assocList (unpadFoldSym (w.map Prod.fst)) := by
  rw [DFA.mem_accepts, DFA.eval]
  change assocDFA.evalFrom (some 0) w ∈ assocDFA.accept ↔ _
  cases w with
  | nil => simp [assocDFA]
  | cons p w =>
    rcases p with ⟨af, ag⟩
    simp only [DFA.evalFrom_cons, List.map_cons]
    by_cases haf : af = .zero
    · subst haf
      have hst : assocDFA.step (some 0) (.zero, ag) = none := by cases ag <;> rfl
      rw [hst, assocDFA_evalFrom_none]; simp [assocDFA]
    · by_cases hag : ag = .zero
      · subst hag
        have hst : assocDFA.step (some 0) (af, .zero) = none := by cases af <;> rfl
        rw [hst, assocDFA_evalFrom_none]
        simp only [assocDFA, Set.mem_singleton_iff, reduceCtorEq, false_iff, not_and]
        intro _ _ hf2 hlen
        have := congrArg List.length hlen
        rw [unpadFoldSym_zero_cons, List.length_nil, length_assocList] at this
        omega
      · let f0 : Bool := (af == .pos)
        let want : Bool := (f0 == (ag == .pos))
        have hst : assocDFA.step (some 0) (af, ag) = some (assocMidState f0 want) := by
          cases af <;> cases ag <;>
            first | exact (haf rfl).elim | exact (hag rfl).elim | rfl
        rw [hst, assocDFA_evalFrom_mid]
        simp_rw [isFoldSymEncoding_ne_zero_cons_iff haf, isFoldSymEncoding_ne_zero_cons_iff hag]
        have hunpf : unpadFoldSym (af :: w.map Prod.fst) =
            signInt f0 :: unpadFoldSym (w.map Prod.fst) := by
          cases af with
          | neg | pos => simp [f0, signInt]
          | zero => exact (haf rfl).elim
        have hunpg : unpadFoldSym (ag :: w.map Prod.snd) =
            (signInt f0 * signInt want) :: unpadFoldSym (w.map Prod.snd) := by
          cases af with
          | zero => exact (haf rfl).elim
          | neg | pos =>
            cases ag with
            | neg | pos => simp [f0, want, signInt]
            | zero => exact (hag rfl).elim
        rw [hunpf, hunpg]
        constructor
        · rintro ⟨hf, hg, rest, hrf, hrg⟩
          refine ⟨hf, hg, ?_, ?_⟩
          · rw [hrf]; simp
          · rw [hrf, hrg, assocList_def]
        · rintro ⟨hf, hg, hf2, hge⟩
          cases hwf : unpadFoldSym (w.map Prod.fst) with
          | nil => rw [hwf] at hf2; simp at hf2
          | cons b rest =>
            rw [hwf, assocList_def] at hge
            simp only [List.cons.injEq] at hge
            have hb : b = signInt want :=
              mul_left_cancel₀ (signInt_ne_zero f0) hge.1.symm
            subst hb
            rw [hwf] at hf
            exact ⟨hf, hg, rest, rfl, hge.2⟩

end AssocAutomaton

section AssocFoldAutomaton

/-- Alphabet index `0..5` for transitions over `FoldSym × Fin 2`. -/
def alph2Idx (a : FoldSym × Fin 2) : ℕ :=
  match a.1, a.2.val with
  | .neg, 0 => 0 | .neg, _ => 1 | .zero, 0 => 2 | .zero, _ => 3 | .pos, 0 => 4 | .pos, _ => 5

/-- Alphabet index `0..11` for transitions over `FoldSym × Fin 2 × Fin 2`. -/
def alph3Idx (a : FoldSym × Fin 2 × Fin 2) : ℕ :=
  match a.1, a.2.1.val, a.2.2.val with
  | .neg, 0, 0 => 0 | .neg, 0, _ => 1 | .neg, _, 0 => 2 | .neg, _, _ => 3
  | .zero, 0, 0 => 4 | .zero, 0, _ => 5 | .zero, _, 0 => 6 | .zero, _, _ => 7
  | .pos, 0, 0 => 8 | .pos, 0, _ => 9 | .pos, _, 0 => 10 | .pos, _, _ => 11

/-- Transition function of the 12-state associated-sequence DFAO `assocFoldDFAO`. -/
def assocFoldStep (q : Fin 12) (a : FoldSym × Fin 2) : Fin 12 :=
  match q.val, alph2Idx a with
  | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3 | 0, 3 => 3 | 0, 4 => 4 | 0, 5 => 5
  | 1, 0 => 1 | 1, 1 => 5 | 1, 2 => 3 | 1, 3 => 3 | 1, 4 => 1 | 1, 5 => 5
  | 2, 0 => 6 | 2, 1 => 7 | 2, 2 => 3 | 2, 3 => 3 | 2, 4 => 8 | 2, 5 => 9
  | 3, 0 => 3 | 3, 1 => 3 | 3, 2 => 3 | 3, 3 => 3 | 3, 4 => 3 | 3, 5 => 3
  | 4, 0 => 4 | 4, 1 => 2 | 4, 2 => 3 | 4, 3 => 3 | 4, 4 => 4 | 4, 5 => 2
  | 5, 0 => 8 | 5, 1 => 9 | 5, 2 => 3 | 5, 3 => 3 | 5, 4 => 6 | 5, 5 => 7
  | 6, 0 => 6 | 6, 1 => 9 | 6, 2 => 10 | 6, 3 => 3 | 6, 4 => 6 | 6, 5 => 9
  | 7, 0 => 8 | 7, 1 => 7 | 7, 2 => 3 | 7, 3 => 3 | 7, 4 => 8 | 7, 5 => 7
  | 8, 0 => 8 | 8, 1 => 7 | 8, 2 => 11 | 8, 3 => 3 | 8, 4 => 8 | 8, 5 => 7
  | 9, 0 => 6 | 9, 1 => 9 | 9, 2 => 3 | 9, 3 => 3 | 9, 4 => 6 | 9, 5 => 9
  | 10, 0 => 3 | 10, 1 => 3 | 10, 2 => 10 | 10, 3 => 3 | 10, 4 => 3 | 10, 5 => 3
  | 11, 0 => 3 | 11, 1 => 3 | 11, 2 => 11 | 11, 3 => 3 | 11, 4 => 3 | 11, 5 => 3
  | _, _ => 3

/-- Output map of the 12-state associated-sequence DFAO `assocFoldDFAO`. -/
def assocFoldOutput (q : Fin 12) : ℤ :=
  match q.val with | 6 | 10 => 1 | 8 | 11 => -1 | _ => 0

/-- 12-state DFAO over `FoldSym × Fin 2` evaluating `pfAt (assocList f) n` directly from a
least-significant-digit-first parallel `(f, n)` tape. -/
def assocFoldDFAO : TauCeti.DFAO (FoldSym × Fin 2) (Fin 12) ℤ where
  step := assocFoldStep
  start := 0
  output := assocFoldOutput

private def mulSym (s0 s : FoldSym) : FoldSym :=
  match s0, s with
  | .zero, _ | _, .zero => .zero
  | .pos, .pos | .neg, .neg => .pos
  | .pos, .neg | .neg, .pos => .neg

private def negMulSym (s0 s : FoldSym) : FoldSym :=
  match s0, s with
  | .zero, _ | _, .zero => .zero
  | .pos, .pos | .neg, .neg => .neg
  | .pos, .neg | .neg, .pos => .pos

private def zipShift (gFn : FoldSym → FoldSym) :
    Fin 2 → List (FoldSym × Fin 2) → List (FoldSym × Fin 2)
  | cur_b, [] => [(.zero, cur_b)]
  | cur_b, (sf, bn) :: rest => (gFn sf, cur_b) :: zipShift gFn bn rest

private lemma map_fst_zipShift (gFn : FoldSym → FoldSym) (cur_b : Fin 2)
    (rest : List (FoldSym × Fin 2)) :
    (zipShift gFn cur_b rest).map Prod.fst = (rest.map fun p ↦ gFn p.1) ++ [.zero] := by
  induction rest generalizing cur_b with
  | nil => rfl
  | cons p rest ih => rcases p with ⟨sf, bn⟩; simp [zipShift, ih]

private lemma map_snd_zipShift (gFn : FoldSym → FoldSym) (cur_b : Fin 2)
    (rest : List (FoldSym × Fin 2)) :
    (zipShift gFn cur_b rest).map Prod.snd = cur_b :: rest.map Prod.snd := by
  induction rest generalizing cur_b with
  | nil => rfl
  | cons p rest ih => rcases p with ⟨sf, bn⟩; simp [zipShift, ih]

private def foldPairToPg (f0_pos : Bool) (q : FoldState) (cur_b : Fin 2) : Fin 12 :=
  match q, cur_b.val with
  | .wait1, 0 => if f0_pos then 4 else 1 | .wait1, _ => if f0_pos then 2 else 5
  | .saw1 true, 0 => 6 | .saw1 true, _ => 7 | .saw1 false, 0 => 8 | .saw1 false, _ => 9
  | .doneLive true, 0 => 6 | .doneLive true, _ => 9
  | .doneLive false, 0 => 8 | .doneLive false, _ => 7
  | .doneEnded true, 0 => 10 | .doneEnded false, 0 => 11 | _, _ => 3

private lemma assocFoldDFAO_evalFrom_three (w : List (FoldSym × Fin 2)) :
    assocFoldDFAO.evalFrom 3 w = 3 := by
  induction w with
  | nil => simp [TauCeti.DFAO.evalFrom_nil]
  | cons a w ih =>
    rcases a with ⟨sf, b⟩
    have hst : assocFoldDFAO.step 3 (sf, b) = 3 := by cases sf <;> fin_cases b <;> rfl
    simpa only [TauCeti.DFAO.evalFrom_cons, hst] using ih

private lemma assocFoldDFAO_sim_foldDFAO (s0 : FoldSym) (hs0 : s0 ≠ .zero)
    (q : FoldState) (cur_b : Fin 2) (rest : List (FoldSym × Fin 2)) :
    assocFoldDFAO.output (assocFoldDFAO.evalFrom (foldPairToPg (s0 == .pos) q cur_b) rest) =
      foldDFAO.output (foldDFAO.evalFrom q (zipShift (negMulSym s0) cur_b rest)) := by
  induction rest generalizing q cur_b with
  | nil =>
    simp only [TauCeti.DFAO.evalFrom_nil, zipShift, TauCeti.DFAO.evalFrom_singleton]
    cases s0 with
    | zero => exact (hs0 rfl).elim
    | neg | pos =>
      cases q with
      | dead | wait1 | wait1Ended => fin_cases cur_b <;> rfl
      | saw1 v | doneLive v | doneEnded v => cases v <;> fin_cases cur_b <;> rfl
  | cons p rest ih =>
    rcases p with ⟨sf, bn⟩
    simp only [TauCeti.DFAO.evalFrom_cons, zipShift]
    have hstep : assocFoldDFAO.step (foldPairToPg (s0 == .pos) q cur_b) (sf, bn) =
        foldPairToPg (s0 == .pos) (foldDFAO.step q (negMulSym s0 sf, cur_b)) bn := by
      cases s0 with
      | zero => exact (hs0 rfl).elim
      | neg | pos =>
        cases q with
        | dead | wait1 | wait1Ended => cases sf <;> fin_cases cur_b <;> fin_cases bn <;> rfl
        | saw1 v | doneLive v | doneEnded v =>
          cases v <;> cases sf <;> fin_cases cur_b <;> fin_cases bn <;> rfl
    rw [hstep, ih]

private lemma unpadFoldSym_map_negMulSym_snoc {s0 : FoldSym} (hs0 : s0 ≠ .zero)
    (xs : List FoldSym) :
    unpadFoldSym ((xs.map (negMulSym s0)) ++ [.zero]) =
      (unpadFoldSym xs).map (fun t ↦ -s0.toInt * t) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases s0 with
    | zero => exact (hs0 rfl).elim
    | neg | pos => cases x with | zero => rfl | neg | pos => simp [negMulSym, ih]

private lemma isFoldSymEncoding_map_negMulSym_snoc {s0 : FoldSym} (hs0 : s0 ≠ .zero)
    (xs : List FoldSym) :
    IsFoldSymEncoding ((xs.map (negMulSym s0)) ++ [.zero])
        (unpadFoldSym ((xs.map (negMulSym s0)) ++ [.zero])) ↔
      IsFoldSymEncoding xs (unpadFoldSym xs) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.nil_append, unpadFoldSym_nil, isFoldSymEncoding_nil_nil,
      iff_true]
    exact (isFoldSymEncoding_zero_cons_iff []).mpr (by simp)
  | cons x xs ih =>
    by_cases hx : x = .zero
    · subst hx
      have h0 : negMulSym s0 .zero = .zero := by cases s0 <;> rfl
      simp only [List.map_cons, h0, List.cons_append, isFoldSymEncoding_zero_cons_iff,
        List.mem_append, List.mem_map, List.mem_singleton]
      refine ⟨fun h a ha ↦ ?_, ?_⟩
      · have hz : negMulSym s0 a = .zero := h _ (Or.inl ⟨a, ha, rfl⟩)
        cases s0 with
        | zero => exact (hs0 rfl).elim
        | neg | pos => cases a <;> simp_all [negMulSym]
      · rintro h a (⟨b, hb, rfl⟩ | rfl)
        · rw [h b hb]; exact h0
        · rfl
    · have hnx : negMulSym s0 x ≠ .zero := by
        cases s0 with
        | zero => exact (hs0 rfl).elim
        | neg | pos => cases x <;> first | exact (hx rfl).elim | decide
      simp only [List.map_cons, List.cons_append]
      rw [isFoldSymEncoding_ne_zero_cons_iff hnx, isFoldSymEncoding_ne_zero_cons_iff hx, ih]

private lemma pfAt_nil_assoc (n : ℕ) : pfAt [] n = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact pfAt_zero []
  · exact pfAt_eq_zero_of_le (by simp; omega)

/-- Output characterization of `assocFoldDFAO`: on any parallel `(f, n)` tape `w`, outputs
`pfAt (assocList (unpadFoldSym (w.map Prod.fst))) n` when `w.map Prod.fst` is a valid `FoldSym`
encoding and `0` otherwise. -/
theorem output_eval_assocFoldDFAO (w : List (FoldSym × Fin 2)) :
    assocFoldDFAO.output (assocFoldDFAO.eval w) =
      if IsFoldSymEncoding (w.map Prod.fst) (unpadFoldSym (w.map Prod.fst)) then
        pfAt (assocList (unpadFoldSym (w.map Prod.fst)))
          (Nat.ofDigits 2 ((w.map Prod.snd).map Fin.val))
      else 0 := by
  rcases w with _ | ⟨⟨sf0, b0⟩, _ | ⟨⟨sf1, b1⟩, rest⟩⟩
  · simp [TauCeti.DFAO.eval_nil, assocFoldDFAO, assocFoldOutput]
  · have hout : assocFoldDFAO.output (assocFoldDFAO.eval [(sf0, b0)]) = 0 := by
      rw [TauCeti.DFAO.eval_eq_evalFrom, TauCeti.DFAO.evalFrom_singleton]
      cases sf0 <;> fin_cases b0 <;> rfl
    have hassoc : assocList (unpadFoldSym [sf0]) = [] := by cases sf0 <;> rfl
    rw [hout]; simp [hassoc, pfAt_nil_assoc]
  · by_cases h0 : sf0 = .zero
    · subst h0
      have hst : assocFoldDFAO.step 0 (.zero, b0) = 3 := by fin_cases b0 <;> rfl
      rw [TauCeti.DFAO.eval_eq_evalFrom, show assocFoldDFAO.start = 0 from rfl,
        TauCeti.DFAO.evalFrom_cons, hst, assocFoldDFAO_evalFrom_three]
      simp [assocFoldDFAO, assocFoldOutput, pfAt_nil_assoc]
    · by_cases h1 : sf1 = .zero
      · subst h1
        have hst : assocFoldDFAO.step (assocFoldDFAO.step 0 (sf0, b0)) (.zero, b1) = 3 := by
          cases sf0 <;> fin_cases b0 <;> fin_cases b1 <;> first | exact (h0 rfl).elim | rfl
        rw [TauCeti.DFAO.eval_eq_evalFrom, show assocFoldDFAO.start = 0 from rfl,
          TauCeti.DFAO.evalFrom_cons, TauCeti.DFAO.evalFrom_cons, hst,
          assocFoldDFAO_evalFrom_three]
        have hassoc : assocList (unpadFoldSym (sf0 :: .zero :: rest.map Prod.fst)) = [] := by
          cases sf0 <;> rfl
        simp [assocFoldDFAO, assocFoldOutput, hassoc, pfAt_nil_assoc]
      · have hinit : assocFoldDFAO.step (assocFoldDFAO.step 0 (sf0, b0)) (sf1, b1) =
            foldPairToPg (sf0 == .pos) (foldDFAO.step .wait1 (mulSym sf0 sf1, b0)) b1 := by
          cases sf0 <;> cases sf1 <;> fin_cases b0 <;> fin_cases b1 <;>
            first | exact (h0 rfl).elim | exact (h1 rfl).elim | rfl
        rw [TauCeti.DFAO.eval_eq_evalFrom, show assocFoldDFAO.start = 0 from rfl,
          TauCeti.DFAO.evalFrom_cons, TauCeti.DFAO.evalFrom_cons, hinit,
          assocFoldDFAO_sim_foldDFAO sf0 h0]
        set tape := (mulSym sf0 sf1, b0) :: zipShift (negMulSym sf0) b1 rest
        have hfold : foldDFAO.evalFrom (foldDFAO.step .wait1 (mulSym sf0 sf1, b0))
            (zipShift (negMulSym sf0) b1 rest) = foldDFAO.eval tape := by
          rw [TauCeti.DFAO.eval_eq_evalFrom, TauCeti.DFAO.evalFrom_cons]; rfl
        rw [hfold, output_eval_foldDFAO]
        have hfst : tape.map Prod.fst =
            mulSym sf0 sf1 :: ((rest.map Prod.fst).map (negMulSym sf0) ++ [.zero]) := by
          simp [tape, map_fst_zipShift, List.map_map]
        have hsnd : tape.map Prod.snd =
            ((sf0, b0) :: (sf1, b1) :: rest).map Prod.snd := by
          simp [tape, map_snd_zipShift]
        have hm0 : mulSym sf0 sf1 ≠ .zero := by
          cases sf0 <;> cases sf1 <;> first | exact (h0 rfl).elim | exact (h1 rfl).elim | decide
        rw [hfst, hsnd]
        set g_all := mulSym sf0 sf1 :: ((rest.map Prod.fst).map (negMulSym sf0) ++ [.zero])
        have henc_iff : IsFoldSymEncoding g_all (unpadFoldSym g_all) ↔
            IsFoldSymEncoding (sf0 :: sf1 :: rest.map Prod.fst)
              (unpadFoldSym (sf0 :: sf1 :: rest.map Prod.fst)) := by
          dsimp only [g_all]
          rw [isFoldSymEncoding_ne_zero_cons_iff hm0,
            isFoldSymEncoding_map_negMulSym_snoc h0,
            isFoldSymEncoding_ne_zero_cons_iff h0,
            isFoldSymEncoding_ne_zero_cons_iff h1]
        have hunp_eq : unpadFoldSym g_all =
            assocList (unpadFoldSym (sf0 :: sf1 :: rest.map Prod.fst)) := by
          have hm_unp : unpadFoldSym g_all =
              (mulSym sf0 sf1).toInt ::
                unpadFoldSym ((rest.map Prod.fst).map (negMulSym sf0) ++ [.zero]) := by
            cases sf0 <;> cases sf1 <;> first | exact (h0 rfl).elim | exact (h1 rfl).elim | rfl
          rw [hm_unp, unpadFoldSym_map_negMulSym_snoc h0]
          cases sf0 <;> cases sf1 <;>
            first | exact (h0 rfl).elim | exact (h1 rfl).elim | simp [mulSym, assocList]
        simp only [List.map_cons]
        by_cases hA : IsFoldSymEncoding g_all (unpadFoldSym g_all)
        · rw [ite_eq_left hA, ite_eq_left (henc_iff.mp hA), hunp_eq]
        · rw [ite_eq_right hA, ite_eq_right (mt henc_iff.mpr hA)]

lemma assocFoldStep_foldl_eq {sfs : List FoldSym} {bs : List (Fin 2)}
    (hlen : sfs.length = bs.length) (henc : IsFoldSymEncoding sfs (unpadFoldSym sfs)) :
    assocFoldOutput ((sfs.zip bs).foldl assocFoldStep 0) =
      pfAt (assocList (unpadFoldSym sfs)) (Nat.ofDigits 2 (bs.map Fin.val)) := by
  have hfoldl : assocFoldDFAO.eval (sfs.zip bs) = (sfs.zip bs).foldl assocFoldDFAO.step 0 := by
    rw [TauCeti.DFAO.eval_eq_evalFrom]
    change assocFoldDFAO.evalFrom 0 (sfs.zip bs) = _
    generalize (0 : Fin 12) = s
    induction (sfs.zip bs) generalizing s with
    | nil => simp [TauCeti.DFAO.evalFrom_nil]
    | cons a w ih =>
      simpa only [TauCeti.DFAO.evalFrom_cons, List.foldl_cons] using ih (assocFoldDFAO.step s a)
  have hev := output_eval_assocFoldDFAO (sfs.zip bs)
  rw [hfoldl] at hev
  change assocFoldOutput ((sfs.zip bs).foldl assocFoldStep 0) = _ at hev
  rw [hev, List.map_fst_zip (by omega), List.map_snd_zip (by omega),
    ite_eq_left_iff.mpr fun h ↦ absurd henc h]

lemma pfAt_assocList_cases {f : List ℤ} (hf : IsUnfoldingList f) (u : ℕ) :
    (2 ≤ f.length ∧ 1 ≤ u ∧ u < 2 ^ (f.length - 1) ∧
        (pfAt (assocList f) u = 1 ∨ pfAt (assocList f) u = -1)) ∨
      (¬ (2 ≤ f.length ∧ 1 ≤ u ∧ u < 2 ^ (f.length - 1)) ∧ pfAt (assocList f) u = 0) := by
  by_cases hcond : 2 ≤ f.length ∧ 1 ≤ u ∧ u < 2 ^ (f.length - 1)
  · exact Or.inl ⟨hcond.1, hcond.2.1, hcond.2.2,
      hf.assocList.pfAt_mem hcond.2.1 (by rw [length_assocList]; exact hcond.2.2)⟩
  · refine Or.inr ⟨hcond, ?_⟩
    rcases eq_or_ne u 0 with rfl | hu0
    · exact pfAt_zero _
    · apply pfAt_eq_zero_of_le; rw [length_assocList]
      by_cases hf2 : 2 ≤ f.length
      · omega
      · rw [show f.length - 1 = 0 by omega, Nat.pow_zero]; omega

end AssocFoldAutomaton

end Papers.arxiv_2412_17930
