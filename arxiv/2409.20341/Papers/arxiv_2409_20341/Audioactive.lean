module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Lairez, Aleksandr Storozhenko,
   "Conway's cosmological theorem and automata theory", arXiv:2409.20341,
   https://arxiv.org/abs/2409.20341, DOI: https://doi.org/10.1080/00029890.2025.2549225.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.PNat.Basic
public import Papers.arxiv_2409_20341.Transducer

import Mathlib.Tactic.Tauto

/-!
# Audioactive Derivation, the One-Day Theorem, and Splittings

Formalizes the run-length audioactive derivation `C : ℕ+^* → ℕ+^*`, Theorem 1 (One-Day Theorem),
the finite alphabet `A = {1, 2, 3, d}`, the augmented alphabet `B = A ∪ {◇}`, splittings, atoms,
unique atomic splitting, and day-two projection from Section 3.1 and Section 3.2 of
*Conway's cosmological theorem and automata theory* (`arXiv:2409.20341`) by Pierre Lairez and
Aleksandr Storozhenko.

## Main definitions

- `runs`, `audioactivePNat`: run-length encoding and audioactive derivation `C : ℕ+^* → ℕ+^*`.
- `Sym`, `AugSym`, `projSym`: the finite alphabet `A = {1, 2, 3, d}`, augmented alphabet
  `B = A ∪ {◇}`, and projection `ℕ+ → A`.
- `DayOne`, `audioactive`, `audioactivePlus`: the day-one language `W_day-one ⊂ A^*`, the induced
  map `C : A^* → A^*`, and its marked counterpart `C_+ : B^* → B^*`.
- `SplitsInto`, `IsSplitting`, `IsSplittingFactor`, `IsAtom`, `IsAtomicFactor`: splittings,
  splitting factors, atoms, and atomic factors (Section 3.2).

## Main results

- `one_day_theorem` (Theorem 1, `thm:day-one-theorem`): no day-one sequence `C(w)` in `ℕ+^*`
  contains four consecutive equal symbols.
- `dayTwo_no_adj_ge_four`: no day-two sequence in `ℕ+^*` contains two adjacent symbols `≥ 4`.
- `audioactivePNat_projSym_comm`: `projSym` commutes with `C` on words with no adjacent `≥ 4`.
- `existsUnique_atomic_splitting`: every nonempty word in `A^*` admits a unique splitting into
  atoms.
-/

public section

namespace Papers.arxiv_2409_20341

/-! ### Run-length encoding and the One-Day Theorem -/

section Runs

variable {α : Type*} [DecidableEq α]

/-- Auxiliary helper: indexing into the middle factor `m` of `p ++ m ++ s`. -/
private theorem getElem_infix_eq {β : Type*} {p m s : List β} {j : ℕ} (hj : j < m.length) :
    (p ++ m ++ s)[p.length + j]'(by simp; omega) = m[j]'hj := by
  have h1 : (p ++ m ++ s)[p.length + j]'(by simp; omega) =
      (p ++ m)[p.length + j]'(by simp; omega) :=
    List.getElem_append_left (by simp; omega)
  rw [h1, List.getElem_append_right (by omega)]
  simp

/-- Auxiliary run-length encoder accumulating the current run of `k` copies of `a`. -/
@[expose] def runsAux (a : α) (k : ℕ+) : List α → List (ℕ+ × α)
  | [] => [(k, a)]
  | b :: rest =>
    if b = a then runsAux a (k + 1) rest
    else (k, a) :: runsAux b 1 rest

/-- Decompose a word into its maximal contiguous runs of equal symbols `(length, symbol)`. -/
@[expose] def runs : List α → List (ℕ+ × α)
  | [] => []
  | a :: rest => runsAux a 1 rest

/-- Expand a list of `(length, symbol)` runs back into a word. -/
@[expose] def expandRuns (rs : List (ℕ+ × α)) : List α :=
  rs.flatMap fun p ↦ List.replicate p.1.val p.2

@[simp]
theorem runs_nil : runs ([] : List α) = [] := rfl

@[simp]
theorem runs_cons (a : α) (w : List α) : runs (a :: w) = runsAux a 1 w := rfl

theorem runsAux_nil (a : α) (k : ℕ+) : runsAux a k [] = [(k, a)] := rfl

theorem runsAux_cons (a b : α) (k : ℕ+) (rest : List α) :
    runsAux a k (b :: rest) =
      if b = a then runsAux a (k + 1) rest else (k, a) :: runsAux b 1 rest := rfl

omit [DecidableEq α] in
theorem expandRuns_nil : expandRuns ([] : List (ℕ+ × α)) = [] := rfl

omit [DecidableEq α] in
theorem expandRuns_cons (p : ℕ+ × α) (rs : List (ℕ+ × α)) :
    expandRuns (p :: rs) = List.replicate p.1.val p.2 ++ expandRuns rs := rfl

theorem runsAux_ne_nil (a : α) (k : ℕ+) (w : List α) : runsAux a k w ≠ [] := by
  induction w generalizing a k with
  | nil => simp [runsAux]
  | cons b rest ih =>
    simp only [runsAux]
    split_ifs
    · exact ih a (k + 1)
    · exact List.cons_ne_nil _ _

theorem runsAux_head_snd (a : α) (k : ℕ+) (w : List α) {p : ℕ+ × α}
    (hp : (runsAux a k w).head? = some p) : p.2 = a := by
  induction w generalizing a k with
  | nil =>
    simp only [runsAux, List.head?_cons, Option.some.injEq] at hp
    rw [← hp]
  | cons b rest ih =>
    simp only [runsAux] at hp
    split_ifs at hp with h
    · exact ih a (k + 1) hp
    · simp only [List.head?_cons, Option.some.injEq] at hp
      rw [← hp]

theorem runsAux_getElem_zero_snd (a : α) (k : ℕ+) (w : List α)
    (h0 : 0 < (runsAux a k w).length) : ((runsAux a k w)[0]'h0).2 = a := by
  have hhead : (runsAux a k w).head? = some ((runsAux a k w)[0]'h0) := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0]
  exact runsAux_head_snd a k w hhead

theorem runsAux_adj_ne (a : α) (k : ℕ+) (w : List α) (i : ℕ)
    (hi : i + 1 < (runsAux a k w).length) :
    ((runsAux a k w)[i]'(Nat.lt_of_succ_lt hi)).2 ≠ ((runsAux a k w)[i + 1]'hi).2 := by
  induction w generalizing a k i with
  | nil =>
    simp [runsAux] at hi
  | cons b rest ih =>
    simp only [runsAux] at hi ⊢
    split_ifs with h
    · simp only [h, ↓reduceIte] at hi
      exact ih a (k + 1) i hi
    · simp only [h, ↓reduceIte] at hi
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        rw [runsAux_getElem_zero_snd b 1 rest (by simpa using hi)]
        exact Ne.symm h
      | succ j =>
        simp only [List.getElem_cons_succ]
        exact ih b 1 j (by simpa using hi)

/-- Consecutive maximal runs of any word carry distinct symbols. -/
theorem runs_adj_ne (w : List α) (i : ℕ) (hi : i + 1 < (runs w).length) :
    ((runs w)[i]'(Nat.lt_of_succ_lt hi)).2 ≠ ((runs w)[i + 1]'hi).2 := by
  cases w with
  | nil => simp at hi
  | cons a rest => exact runsAux_adj_ne a 1 rest i hi

theorem runs_eq_nil_iff (w : List α) : runs w = [] ↔ w = [] := by
  cases w with
  | nil => simp
  | cons a rest => simp [runsAux_ne_nil]

theorem expandRuns_runsAux (a : α) (k : ℕ+) (w : List α) :
    expandRuns (runsAux a k w) = List.replicate k.val a ++ w := by
  induction w generalizing a k with
  | nil => simp [runsAux, expandRuns]
  | cons b rest ih =>
    simp only [runsAux]
    split_ifs with h
    · subst h
      rw [ih b (k + 1)]
      have hk : (k + 1 : ℕ+).val = k.val + 1 := rfl
      rw [hk, List.replicate_succ', List.append_assoc, List.singleton_append]
    · have htail := ih b 1
      change List.replicate k.val a ++ expandRuns (runsAux b 1 rest) =
        List.replicate k.val a ++ b :: rest
      rw [htail]
      rfl

theorem expandRuns_runs (w : List α) : expandRuns (runs w) = w := by
  cases w with
  | nil => rfl
  | cons a rest =>
    rw [runs_cons, expandRuns_runsAux]
    rfl

private theorem runsAux_append_of_ne (a b : α) (k : ℕ+) (u v : List α)
    (hne : (u = [] ∧ a ≠ b) ∨ (u ≠ [] ∧ u.getLast? ≠ some b)) :
    runsAux a k (u ++ b :: v) = runsAux a k u ++ runsAux b 1 v := by
  induction u generalizing a k with
  | nil =>
    rcases hne with ⟨_, hab⟩ | ⟨h, _⟩
    · simp only [List.nil_append, runsAux, Ne.symm hab, ↓reduceIte, List.singleton_append]
    · exact absurd rfl h
  | cons c rest ih =>
    simp only [List.cons_append, runsAux]
    have hne' : (rest = [] ∧ c ≠ b) ∨ (rest ≠ [] ∧ rest.getLast? ≠ some b) := by
      rcases hne with ⟨h, _⟩ | ⟨_, hlast⟩
      · exact absurd h (List.cons_ne_nil _ _)
      · cases rest with
        | nil =>
          left
          refine ⟨rfl, fun hcb ↦ hlast ?_⟩
          simp [hcb]
        | cons d rest' =>
          right
          refine ⟨List.cons_ne_nil _ _, ?_⟩
          simpa [List.getLast?_cons_cons] using hlast
    split_ifs with hca
    · subst hca
      exact ih c (k + 1) hne'
    · simp only [List.cons_append, List.cons.injEq, true_and]
      exact ih c 1 hne'

theorem runs_append_of_ne (u v : List α)
    (hne : u = [] ∨ v = [] ∨ u.getLast? ≠ v.head?) :
    runs (u ++ v) = runs u ++ runs v := by
  cases u with
  | nil => simp
  | cons a u' =>
    cases v with
    | nil => simp
    | cons b v' =>
      rcases hne with h | h | hne
      · exact absurd h (List.cons_ne_nil _ _)
      · exact absurd h (List.cons_ne_nil _ _)
      · simp only [List.cons_append, runs_cons]
        apply runsAux_append_of_ne
        cases u' with
        | nil =>
          left
          refine ⟨rfl, fun hab ↦ hne ?_⟩
          simp [hab]
        | cons c u'' =>
          right
          refine ⟨List.cons_ne_nil _ _, ?_⟩
          simpa [List.getLast?_cons_cons] using hne

private theorem runsAux_append_same_length (a b : α) (k : ℕ+) (u v : List α)
    (hsame : (u = [] ∧ a = b) ∨ (u ≠ [] ∧ u.getLast? = some b)) :
    (runsAux a k (u ++ b :: v)).length + 1 = (runsAux a k u).length + (runsAux b 1 v).length := by
  induction u generalizing a k with
  | nil =>
    rcases hsame with ⟨_, rfl⟩ | ⟨h, _⟩
    · simp only [List.nil_append, runsAux, ↓reduceIte, List.length_singleton]
      have hlen : ∀ (c : α) (m₁ m₂ : ℕ+) (w : List α),
          (runsAux c m₁ w).length = (runsAux c m₂ w).length := by
        intro c m₁ m₂ w
        induction w generalizing c m₁ m₂ with
        | nil => simp [runsAux]
        | cons x xs ihw =>
          simp only [runsAux]
          split_ifs
          · exact ihw c (m₁ + 1) (m₂ + 1)
          · simp
      rw [hlen a (k + 1) 1 v]
      omega
    · exact absurd rfl h
  | cons c rest ih =>
    simp only [List.cons_append, runsAux]
    have hsame' : (rest = [] ∧ c = b) ∨ (rest ≠ [] ∧ rest.getLast? = some b) := by
      rcases hsame with ⟨h, _⟩ | ⟨_, hlast⟩
      · exact absurd h (List.cons_ne_nil _ _)
      · cases rest with
        | nil =>
          left
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast
          exact ⟨rfl, hlast⟩
        | cons d rest' =>
          right
          exact ⟨List.cons_ne_nil _ _, by simpa [List.getLast?_cons_cons] using hlast⟩
    split_ifs with hca
    · subst hca
      exact ih c (k + 1) hsame'
    · simp only [List.length_cons]
      have := ih c 1 hsame'
      omega

theorem runs_append_same_length {u v : List α} {a : α}
    (hu : u.getLast? = some a) (hv : v.head? = some a) :
    (runs (u ++ v)).length + 1 = (runs u).length + (runs v).length := by
  cases u with
  | nil => simp at hu
  | cons c u' =>
    cases v with
    | nil => simp at hv
    | cons b v' =>
      simp only [List.head?_cons, Option.some.injEq] at hv
      subst hv
      simp only [List.cons_append, runs_cons]
      apply runsAux_append_same_length
      cases u' with
      | nil =>
        left
        simp only [List.getLast?_singleton, Option.some.injEq] at hu
        exact ⟨rfl, hu⟩
      | cons d u'' =>
        right
        exact ⟨List.cons_ne_nil _ _, by simpa [List.getLast?_cons_cons] using hu⟩

private theorem no_quad_of_runsAux_le_three (a : α) (k : ℕ+) (w : List α)
    (hle : ∀ p ∈ runsAux a k w, p.1.val ≤ 3) (x : α) :
    ¬ ([x, x, x, x] <:+: List.replicate k.val a ++ w) := by
  induction w generalizing a k with
  | nil =>
    intro hinf
    have hk : k.val ≤ 3 := hle (k, a) (by simp [runsAux])
    have hlen := List.IsInfix.length_le hinf
    simp at hlen
    omega
  | cons b rest ih =>
    simp only [runsAux] at hle
    split_ifs at hle with hba
    · subst hba
      have hrep : List.replicate k.val b ++ b :: rest = List.replicate (k + 1).val b ++ rest := by
        have hk : (k + 1 : ℕ+).val = k.val + 1 := rfl
        rw [hk, List.replicate_succ', List.append_assoc, List.singleton_append]
      rw [hrep]
      exact ih b (k + 1) hle
    · have hk : k.val ≤ 3 := hle (k, a) (by simp)
      have hrest : ∀ p ∈ runsAux b 1 rest, p.1.val ≤ 3 :=
        fun p hp ↦ hle p (List.mem_cons_of_mem _ hp)
      have hno_rest : ¬ ([x, x, x, x] <:+: b :: rest) := by
        simpa using ih b 1 hrest
      rintro ⟨p, s, heq⟩
      by_cases hplen : k.val ≤ p.length
      · have hdrop := congrArg (List.drop k.val) heq
        simp only [List.drop_left', List.length_replicate] at hdrop
        rw [List.drop_append_of_le_length (by rw [List.length_append]; omega),
          List.drop_append_of_le_length hplen] at hdrop
        exact hno_rest ⟨p.drop k.val, s, hdrop⟩
      · have hpk : p.length < k.val := Nat.lt_of_not_ge hplen
        have hpos : 0 < k.val := k.pos
        have hidx1 : k.val - 1 < (List.replicate k.val a ++ b :: rest).length := by simp; omega
        have hidx2 : k.val < (List.replicate k.val a ++ b :: rest).length := by simp
        have hget1 : (List.replicate k.val a ++ b :: rest)[k.val - 1]'hidx1 = a := by
          rw [List.getElem_append_left (by simp [hpos])]
          simp
        have hget2 : (List.replicate k.val a ++ b :: rest)[k.val]'hidx2 = b := by
          simp [List.getElem_append_right]
        have hquad : ∀ j : ℕ, (hj : j < 4) →
            (p ++ [x, x, x, x] ++ s)[p.length + j]'(by simp; omega) = x := by
          intro j hj
          rw [getElem_infix_eq (m := [x, x, x, x]) (by simpa using hj)]
          match j, hj with
          | 0, _ => rfl
          | 1, _ => rfl
          | 2, _ => rfl
          | 3, _ => rfl
        have h1 : (List.replicate k.val a ++ b :: rest)[k.val - 1]'hidx1 = x := by
          have := hquad (k.val - 1 - p.length) (by omega)
          have heq_idx : p.length + (k.val - 1 - p.length) = k.val - 1 := by omega
          simpa [heq, heq_idx] using this
        have h2 : (List.replicate k.val a ++ b :: rest)[k.val]'hidx2 = x := by
          have := hquad (k.val - p.length) (by omega)
          have heq_idx : p.length + (k.val - p.length) = k.val := by omega
          simpa [heq, heq_idx] using this
        exact hba (hget2.symm.trans (h2.trans (h1.symm.trans hget1)))

/-- A word contains no four consecutive equal symbols iff every maximal run has length `≤ 3`. -/
theorem mem_runs_le_three_iff (w : List α) :
    (∀ p ∈ runs w, p.1.val ≤ 3) ↔ ∀ a : α, ¬ ([a, a, a, a] <:+: w) := by
  constructor
  · intro hle x
    cases w with
    | nil =>
      rintro ⟨p, s, h⟩
      have := congrArg List.length h
      simp at this
    | cons c rest =>
      simpa using no_quad_of_runsAux_le_three c 1 rest hle x
  · intro hno p hp
    by_contra hgt
    have hge4 : 4 ≤ p.1.val := by omega
    obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hp
    have hexp : w = expandRuns l₁ ++ List.replicate p.1.val p.2 ++ expandRuns l₂ := by
      rw [← expandRuns_runs w, hsplit]
      simp [expandRuns, List.append_assoc]
    have hrep : List.replicate p.1.val p.2 =
        [p.2, p.2, p.2, p.2] ++ List.replicate (p.1.val - 4) p.2 := by
      rw [show [p.2, p.2, p.2, p.2] = List.replicate 4 p.2 from rfl, ← List.replicate_add]
      congr 1
      omega
    rw [hrep] at hexp
    exact hno p.2 ⟨expandRuns l₁, List.replicate (p.1.val - 4) p.2 ++ expandRuns l₂, by
      simpa [List.append_assoc] using hexp.symm⟩

end Runs

/-- Auxiliary lemma: if `rs` produces pairs `[g p, h p.2]` with adjacent `p.2` distinct and `h`
injective, the flattened output contains no `[x, x, x, x]` infix. -/
private theorem no_quad_of_pair_flatMap {α β : Type*} (rs : List (ℕ+ × α)) (g : ℕ+ × α → β)
    (h : α → β) (hinj : Function.Injective h)
    (hadj : ∀ i (hi : i + 1 < rs.length), (rs[i]'(Nat.lt_of_succ_lt hi)).2 ≠ (rs[i + 1]'hi).2)
    (x : β) :
    ¬ ([x, x, x, x] <:+: rs.flatMap fun p ↦ [g p, h p.2]) := by
  set out := rs.flatMap fun p ↦ [g p, h p.2]
  have hlen : out.length = 2 * rs.length := by
    induction rs with
    | nil => rfl
    | cons p rest _ => simp [out]; omega
  have hodd : ∀ (rs' : List (ℕ+ × α)) (i : ℕ) (hi : i < rs'.length),
      (rs'.flatMap fun p ↦ [g p, h p.2])[2 * i + 1]'(by
        have : (rs'.flatMap fun p ↦ [g p, h p.2]).length = 2 * rs'.length := by
          induction rs' with
          | nil => rfl
          | cons _ _ _ => simp; omega
        omega) = h (rs'[i]'hi).2 := by
    intro rs'
    induction rs' with
    | nil => intro i hi; simp at hi
    | cons p rest ih' =>
      intro i hi
      cases i with
      | zero => simp
      | succ j =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ]
        have := ih' j (by simpa using hi)
        simpa [Nat.mul_add] using this
  rintro ⟨pre, suf, heq⟩
  have hlen_eq : pre.length + 4 + suf.length = 2 * rs.length := by
    have := congrArg List.length heq
    simp [hlen] at this
    omega
  have hquad : ∀ j : ℕ, (hj : j < 4) → out[pre.length + j]'(by omega) = x := by
    intro j hj
    have h1 : (pre ++ [x, x, x, x] ++ suf)[pre.length + j]'(by simp; omega) = x := by
      rw [getElem_infix_eq (m := [x, x, x, x]) (by simpa using hj)]
      match j, hj with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
    simpa [heq] using h1
  let i := pre.length / 2
  have hi : i + 1 < rs.length := by omega
  by_cases hpar : pre.length % 2 = 0
  · have h1 := hquad 1 (by omega)
    have h2 := hquad 3 (by omega)
    have he1 : pre.length + 1 = 2 * i + 1 := by omega
    have he2 : pre.length + 3 = 2 * (i + 1) + 1 := by omega
    have ho1 := hodd rs i (Nat.lt_of_succ_lt hi)
    have ho2 := hodd rs (i + 1) hi
    have eq1 : h (rs[i]'(Nat.lt_of_succ_lt hi)).2 = x := by
      rw [← ho1]; simpa [out, he1] using h1
    have eq2 : h (rs[i + 1]'hi).2 = x := by
      rw [← ho2]; simpa [out, he2] using h2
    exact hadj i hi (hinj (eq1.trans eq2.symm))
  · have h1 := hquad 0 (by omega)
    have h2 := hquad 2 (by omega)
    have he1 : pre.length + 0 = 2 * i + 1 := by omega
    have he2 : pre.length + 2 = 2 * (i + 1) + 1 := by omega
    have ho1 := hodd rs i (Nat.lt_of_succ_lt hi)
    have ho2 := hodd rs (i + 1) hi
    have eq1 : h (rs[i]'(Nat.lt_of_succ_lt hi)).2 = x := by
      rw [← ho1]; simpa [out, he1] using h1
    have eq2 : h (rs[i + 1]'hi).2 = x := by
      rw [← ho2]; simpa [out, he2] using h2
    exact hadj i hi (hinj (eq1.trans eq2.symm))

/-- Audioactive ("look-and-say") derivation `C : ℕ+^* → ℕ+^*` on sequences of positive integers
(Section 1 and Section 3.1). -/
@[expose] def audioactivePNat (w : List ℕ+) : List ℕ+ :=
  (runs w).flatMap fun p ↦ [p.1, p.2]

@[simp]
theorem audioactivePNat_nil : audioactivePNat [] = [] := rfl

/-- **Theorem 1 (One-Day Theorem, `thm:day-one-theorem`, main.tex:394–400)**:
No day-one sequence `x ∈ C(ℕ+^*)` contains four consecutive equal symbols (no `aaaa` subword). -/
theorem one_day_theorem (w : List ℕ+) (a : ℕ+) :
    ¬ ([a, a, a, a] <:+: audioactivePNat w) :=
  no_quad_of_pair_flatMap (runs w) Prod.fst id Function.injective_id (runs_adj_ne w) a

/-- Even-indexed elements of `audioactivePNat (audioactivePNat w)` are all `≤ 3`, so no two
symbols `≥ 4` can be adjacent in any day-two sequence in `ℕ+^*` (Section 3.1, main.tex:403–405). -/
theorem dayTwo_no_adj_ge_four (w : List ℕ+) (a b : ℕ+) (ha : 4 ≤ a.val) (hb : 4 ≤ b.val) :
    ¬ ([a, b] <:+: audioactivePNat (audioactivePNat w)) := by
  have hle : ∀ p ∈ runs (audioactivePNat w), p.1.val ≤ 3 :=
    (mem_runs_le_three_iff _).mpr (one_day_theorem w)
  set rs := runs (audioactivePNat w)
  set out := audioactivePNat (audioactivePNat w)
  have hlen : out.length = 2 * rs.length := by
    change (rs.flatMap fun p ↦ [p.1, p.2]).length = 2 * rs.length
    induction rs with
    | nil => rfl
    | cons _ _ ih => simp [ih]; omega
  have heven : ∀ (rs' : List (ℕ+ × ℕ+)) (i : ℕ) (hi : i < rs'.length),
      (rs'.flatMap fun p ↦ [p.1, p.2])[2 * i]'(by
        have : (rs'.flatMap fun p ↦ [p.1, p.2]).length = 2 * rs'.length := by
          induction rs' with
          | nil => rfl
          | cons _ _ _ => simp; omega
        omega) = (rs'[i]'hi).1 := by
    intro rs'
    induction rs' with
    | nil => intro i hi; simp at hi
    | cons p rest ih' =>
      intro i hi
      cases i with
      | zero => simp
      | succ j =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ]
        have := ih' j (by simpa using hi)
        simpa [Nat.mul_add] using this
  rintro ⟨pre, suf, heq⟩
  have hlen_eq : pre.length + 2 + suf.length = 2 * rs.length := by
    have := congrArg List.length heq
    simp [hlen] at this
    omega
  have hpair : ∀ j : ℕ, (hj : j < 2) →
      out[pre.length + j]'(by omega) = (if j = 0 then a else b) := by
    intro j hj
    have h1 : (pre ++ [a, b] ++ suf)[pre.length + j]'(by simp; omega) =
        (if j = 0 then a else b) := by
      rw [getElem_infix_eq (m := [a, b]) (by simpa using hj)]
      match j, hj with
      | 0, _ => rfl
      | 1, _ => rfl
    simpa [heq] using h1
  by_cases hpar : pre.length % 2 = 0
  · let i := pre.length / 2
    have hi : i < rs.length := by omega
    have h0 := hpair 0 (by omega)
    have he0 : pre.length + 0 = 2 * i := by omega
    have hget := heven rs i hi
    have hout_eq : out = rs.flatMap fun p ↦ [p.1, p.2] := rfl
    have haeq : (rs[i]'hi).1 = a := by
      rw [← hget]
      simpa only [hout_eq, he0, ↓reduceIte] using h0
    have hle_i := hle (rs[i]'hi) (List.getElem_mem hi)
    rw [haeq] at hle_i
    omega
  · let i := pre.length / 2 + 1
    have hi : i < rs.length := by omega
    have h1 := hpair 1 (by omega)
    have he1 : pre.length + 1 = 2 * i := by omega
    have hget := heven rs i hi
    have hout_eq : out = rs.flatMap fun p ↦ [p.1, p.2] := rfl
    have hbeq : (rs[i]'hi).1 = b := by
      rw [← hget]
      simpa only [hout_eq, he1, Nat.one_ne_zero, ↓reduceIte] using h1
    have hle_i := hle (rs[i]'hi) (List.getElem_mem hi)
    rw [hbeq] at hle_i
    omega

/-! ### The finite alphabet `A = {1, 2, 3, d}` and augmented alphabet `B = A ∪ {◇}` -/

/-- The four-symbol alphabet `A = {1, 2, 3, d}` (Section 3.1), where `d` represents any integer
`≥ 4`. -/
inductive Sym : Type
  | one
  | two
  | three
  | d
  deriving DecidableEq, Repr

instance instFintypeSym : Fintype Sym where
  elems := {.one, .two, .three, .d}
  complete x := by cases x <;> decide

/-- Encode `Sym` into `Fin 4` (`1 ↦ 0, 2 ↦ 1, 3 ↦ 2, d ↦ 3`). -/
@[expose] def Sym.toFin : Sym → Fin 4
  | .one => 0
  | .two => 1
  | .three => 2
  | .d => 3

/-- Decode `Fin 4` back into `Sym`. -/
@[expose] def Sym.ofFin : Fin 4 → Sym
  | ⟨0, _⟩ => .one
  | ⟨1, _⟩ => .two
  | ⟨2, _⟩ => .three
  | ⟨3, _⟩ => .d

@[simp]
theorem Sym.ofFin_toFin (a : Sym) : Sym.ofFin a.toFin = a := by
  cases a <;> rfl

@[simp]
theorem Sym.toFin_ofFin (i : Fin 4) : (Sym.ofFin i).toFin = i := by
  fin_cases i <;> rfl

theorem Sym.toFin_val_one : Sym.one.toFin.val = 0 := rfl

theorem Sym.toFin_val_two : Sym.two.toFin.val = 1 := rfl

theorem Sym.toFin_val_three : Sym.three.toFin.val = 2 := rfl

theorem Sym.toFin_val_d : Sym.d.toFin.val = 3 := rfl

theorem Sym.toFin_val_injective : Function.Injective (fun a : Sym ↦ a.toFin.val) := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

/-- The augmented alphabet `B = {1, 2, 3, d, ◇}` (Section 3.2). -/
abbrev AugSym : Type := WithMark Sym

instance instFintypeAugSym : Fintype AugSym where
  elems := {.sym .one, .sym .two, .sym .three, .sym .d, .mark}
  complete x := by
    cases x with
    | sym a => cases a <;> simp
    | mark => simp

/-- Encode `AugSym` into `Fin 5` (`1 ↦ 0, 2 ↦ 1, 3 ↦ 2, d ↦ 3, ◇ ↦ 4`). -/
@[expose] def AugSym.toFin : AugSym → Fin 5
  | .sym .one => 0
  | .sym .two => 1
  | .sym .three => 2
  | .sym .d => 3
  | .mark => 4

/-- Decode `Fin 5` back into `AugSym`. -/
@[expose] def AugSym.ofFin : Fin 5 → AugSym
  | ⟨0, _⟩ => .sym .one
  | ⟨1, _⟩ => .sym .two
  | ⟨2, _⟩ => .sym .three
  | ⟨3, _⟩ => .sym .d
  | ⟨4, _⟩ => .mark

@[simp]
theorem AugSym.ofFin_toFin (a : AugSym) : AugSym.ofFin a.toFin = a := by
  cases a with
  | sym s => cases s <;> rfl
  | mark => rfl

@[simp]
theorem AugSym.toFin_ofFin (i : Fin 5) : (AugSym.ofFin i).toFin = i := by
  fin_cases i <;> rfl

/-- Project positive integers `ℕ+` onto the finite alphabet `A = {1, 2, 3, d}` (`n ≥ 4 ↦ d`). -/
@[expose] def projSym (n : ℕ+) : Sym :=
  match n.val with
  | 1 => .one
  | 2 => .two
  | 3 => .three
  | _ => .d

theorem projSym_one : projSym 1 = .one := rfl

theorem projSym_two : projSym 2 = .two := rfl

theorem projSym_three : projSym 3 = .three := rfl

theorem projSym_eq_one_of_val {n : ℕ+} (h : n.val = 1) : projSym n = .one := by
  simp [projSym, h]

theorem projSym_eq_two_of_val {n : ℕ+} (h : n.val = 2) : projSym n = .two := by
  simp [projSym, h]

theorem projSym_eq_three_of_val {n : ℕ+} (h : n.val = 3) : projSym n = .three := by
  simp [projSym, h]

theorem projSym_eq_d_of_ge {n : ℕ+} (h : 4 ≤ n.val) : projSym n = .d := by
  obtain ⟨m, hm⟩ : ∃ m, n.val = m + 4 := ⟨n.val - 4, by omega⟩
  simp [projSym, hm]

theorem projSym_toFin_val_of_le_three {n : ℕ+} (hn : n.val ≤ 3) :
    (projSym n).toFin.val = n.val - 1 := by
  have hp := n.pos
  have : n.val = 1 ∨ n.val = 2 ∨ n.val = 3 := by omega
  rcases this with h | h | h <;> simp [projSym, h, Sym.toFin]

/-- The language `W_day-one ⊂ A^*` of words containing no `aaaa` subword (Section 3.1). -/
def DayOne : Language Sym :=
  { w | ∀ a : Sym, ¬ ([a, a, a, a] <:+: w) }

theorem mem_dayOne_iff {w : List Sym} :
    w ∈ DayOne ↔ ∀ a : Sym, ¬ ([a, a, a, a] <:+: w) := Iff.rfl

theorem mem_dayOne_iff_runs_le_three {w : List Sym} :
    w ∈ DayOne ↔ ∀ p ∈ runs w, p.1.val ≤ 3 :=
  (mem_runs_le_three_iff w).symm

/-- Audioactive derivation `C : A^* → A^*` (agreeing with the run-length derivation on `W_day-one`
where every run has length `1, 2`, or `3`). -/
@[expose] def audioactive (w : List Sym) : List Sym :=
  (runs w).flatMap fun p ↦ [projSym p.1, p.2]

@[simp]
theorem audioactive_nil : audioactive [] = [] := rfl

theorem audioactive_eq_flatMap_runs (w : List Sym) :
    audioactive w = (runs w).flatMap fun p ↦ [projSym p.1, p.2] := rfl

theorem audioactive_eq_nil_iff (w : List Sym) : audioactive w = [] ↔ w = [] := by
  cases w with
  | nil => simp
  | cons a rest =>
    refine ⟨fun h ↦ ?_, fun h ↦ by cases h⟩
    simp only [audioactive, runs_cons, List.flatMap_eq_nil_iff, List.cons_ne_nil] at h
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil (runsAux a 1 rest) (runsAux_ne_nil a 1 rest)
    exact False.elim (h p hp)

/-- Every output of `audioactive` belongs to `W_day-one` (Section 3.1). -/
theorem audioactive_mem_dayOne (w : List Sym) : audioactive w ∈ DayOne :=
  no_quad_of_pair_flatMap (runs w) (fun p ↦ projSym p.1) id Function.injective_id (runs_adj_ne w)

theorem audioactive_iterate_mem_dayOne (w : List Sym) (n : ℕ) (hn : 1 ≤ n) :
    audioactive^[n] w ∈ DayOne := by
  cases n with
  | zero => omega
  | succ k =>
    rw [Function.iterate_succ_apply']
    exact audioactive_mem_dayOne _

theorem audioactive_append_of_ne (u v : List Sym)
    (hne : u = [] ∨ v = [] ∨ u.getLast? ≠ v.head?) :
    audioactive (u ++ v) = audioactive u ++ audioactive v := by
  simp only [audioactive, runs_append_of_ne u v hne, List.flatMap_append]

theorem audioactive_length (w : List Sym) : (audioactive w).length = 2 * (runs w).length := by
  simp only [audioactive]
  induction runs w with
  | nil => rfl
  | cons _ _ ih => simp [ih]; omega

/-- `C(uv) = C(u) C(v)` iff `u = ε`, `v = ε`, or the last symbol of `u` differs from the first
symbol of `v`. -/
theorem audioactive_append_iff (u v : List Sym) :
    audioactive (u ++ v) = audioactive u ++ audioactive v ↔
      u = [] ∨ v = [] ∨ u.getLast? ≠ v.head? := by
  constructor
  · intro heq
    by_contra h
    push Not at h
    obtain ⟨hu, hv, hsame⟩ := h
    cases hlast : u.getLast? with
    | none => exact hu (List.getLast?_eq_none_iff.mp hlast)
    | some a =>
      have hhead : v.head? = some a := hsame.symm.trans hlast
      have hlen := congrArg List.length heq
      rw [List.length_append, audioactive_length, audioactive_length, audioactive_length] at hlen
      have hr := runs_append_same_length hlast hhead
      omega
  · exact audioactive_append_of_ne u v

private theorem projSym_eq_iff {a b : ℕ+} :
    projSym a = projSym b ↔ a = b ∨ (4 ≤ a.val ∧ 4 ≤ b.val) := by
  have ha := a.pos
  have hb := b.pos
  constructor
  · intro h
    by_cases h4a : 4 ≤ a.val
    · by_cases h4b : 4 ≤ b.val
      · exact Or.inr ⟨h4a, h4b⟩
      · obtain ⟨ma, hma⟩ : ∃ m, a.val = m + 4 := ⟨a.val - 4, by omega⟩
        have had : projSym a = .d := by simp [projSym, hma]
        rw [had] at h
        have hbc : b.val = 1 ∨ b.val = 2 ∨ b.val = 3 := by omega
        rcases hbc with hb' | hb' | hb' <;> simp [projSym, hb'] at h
    · have hac : a.val = 1 ∨ a.val = 2 ∨ a.val = 3 := by omega
      by_cases h4b : 4 ≤ b.val
      · obtain ⟨mb, hmb⟩ : ∃ m, b.val = m + 4 := ⟨b.val - 4, by omega⟩
        have hbd : projSym b = .d := by simp [projSym, hmb]
        rw [hbd] at h
        rcases hac with ha' | ha' | ha' <;> simp [projSym, ha'] at h
      · have hbc : b.val = 1 ∨ b.val = 2 ∨ b.val = 3 := by omega
        left
        apply PNat.eq
        rcases hac with ha' | ha' | ha' <;> rcases hbc with hb' | hb' | hb' <;>
          simp [projSym, ha', hb'] at h ⊢
  · rintro (rfl | ⟨h4a, h4b⟩)
    · rfl
    · obtain ⟨ma, hma⟩ : ∃ m, a.val = m + 4 := ⟨a.val - 4, by omega⟩
      obtain ⟨mb, hmb⟩ : ∃ m, b.val = m + 4 := ⟨b.val - 4, by omega⟩
      simp [projSym, hma, hmb]

/-- Projection `projSym` commutes with `audioactivePNat` on words with no adjacent symbols `≥ 4`
(in particular, on all day-two sequences in `ℕ+^*`). -/
theorem audioactivePNat_projSym_comm (w : List ℕ+)
    (hnoAdj : ∀ a b : ℕ+, 4 ≤ a.val → 4 ≤ b.val → ¬ ([a, b] <:+: w)) :
    (audioactivePNat w).map projSym = audioactive (w.map projSym) := by
  have hruns : ∀ (a : ℕ+) (k : ℕ+) (rest : List ℕ+),
      (∀ x y : ℕ+, 4 ≤ x.val → 4 ≤ y.val → ¬ ([x, y] <:+: a :: rest)) →
      (runsAux a k rest).map (fun p ↦ (p.1, projSym p.2)) =
        runsAux (projSym a) k (rest.map projSym) := by
    intro a k rest
    induction rest generalizing a k with
    | nil => intro _; rfl
    | cons b rest' ih =>
      intro hno
      simp only [runsAux, List.map_cons]
      by_cases hba : b = a
      · subst hba
        simp only [↓reduceIte]
        exact ih b (k + 1) (fun x y hx hy hinf ↦ hno x y hx hy (List.infix_cons hinf))
      · have hproj_ne : projSym b ≠ projSym a := by
          intro heq
          rcases projSym_eq_iff.mp heq with h | ⟨hb4, ha4⟩
          · exact hba h
          · exact hno a b ha4 hb4 ⟨[], rest', rfl⟩
        simp only [hba, hproj_ne, ↓reduceIte, List.map_cons, List.cons.injEq, true_and]
        exact ih b 1 (fun x y hx hy hinf ↦ hno x y hx hy (List.infix_cons hinf))
  cases w with
  | nil => rfl
  | cons a rest =>
    simp only [audioactivePNat, audioactive, List.map_flatMap, List.map_cons, runs_cons]
    rw [← hruns a 1 rest hnoAdj, List.flatMap_map]
    rfl

theorem audioactivePNat_iterate_projSym_comm (w : List ℕ+) (n : ℕ) :
    (audioactivePNat^[n + 2] w).map projSym =
      audioactive^[n] ((audioactivePNat^[2] w).map projSym) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hlhs : audioactivePNat^[n + 1 + 2] w = audioactivePNat (audioactivePNat^[n + 2] w) :=
      Function.iterate_succ_apply' audioactivePNat (n + 2) w
    rw [hlhs, Function.iterate_succ_apply' audioactive n, ← ih]
    apply audioactivePNat_projSym_comm
    have hstep : audioactivePNat^[n + 2] w =
        audioactivePNat (audioactivePNat (audioactivePNat^[n] w)) := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [hstep]
    exact dayTwo_no_adj_ge_four (audioactivePNat^[n] w)

/-! ### Blocks, splittings, atoms, and unique atomic splitting -/

/-- Split a word over `B = A ∪ {◇}` at every `◇` into contiguous blocks over `A`.
Always returns a nonempty list of blocks (`[] ↦ [[]]`, `◇ ↦ [[], []]`). -/
@[expose] def splitBlocks : List AugSym → List (List Sym)
  | [] => [[]]
  | .mark :: rest => [] :: splitBlocks rest
  | .sym a :: rest =>
    match splitBlocks rest with
    | [] => [[a]]
    | b :: bs => (a :: b) :: bs

/-- Join a nonempty list of blocks over `A` with `◇` separators. -/
@[expose] def joinBlocks : List (List Sym) → List AugSym
  | [] => []
  | [b] => WithMark.embed b
  | b :: b' :: bs => WithMark.embed b ++ [.mark] ++ joinBlocks (b' :: bs)

/-- Apply `audioactive` to each block of a marked word, preserving all `◇` markers. -/
@[expose] def audioactivePlus (w : List AugSym) : List AugSym :=
  joinBlocks ((splitBlocks w).map audioactive)

theorem splitBlocks_nil : splitBlocks [] = [[]] := rfl

theorem splitBlocks_mark (rest : List AugSym) :
    splitBlocks (.mark :: rest) = [] :: splitBlocks rest := rfl

theorem splitBlocks_sym (a : Sym) (rest : List AugSym) :
    splitBlocks (.sym a :: rest) =
      match splitBlocks rest with
      | [] => [[a]]
      | b :: bs => (a :: b) :: bs := rfl

theorem joinBlocks_nil : joinBlocks [] = [] := rfl

theorem joinBlocks_singleton (b : List Sym) : joinBlocks [b] = WithMark.embed b := rfl

theorem joinBlocks_cons_cons (b b' : List Sym) (bs : List (List Sym)) :
    joinBlocks (b :: b' :: bs) = WithMark.embed b ++ [.mark] ++ joinBlocks (b' :: bs) := rfl

theorem audioactivePlus_eq_joinBlocks (w : List AugSym) :
    audioactivePlus w = joinBlocks ((splitBlocks w).map audioactive) := rfl

theorem splitBlocks_ne_nil (w : List AugSym) : splitBlocks w ≠ [] := by
  induction w with
  | nil => simp [splitBlocks]
  | cons x rest _ =>
    cases x with
    | mark => simp [splitBlocks]
    | sym a =>
      simp only [splitBlocks]
      cases splitBlocks rest with
      | nil => simp
      | cons b bs => simp

@[simp]
theorem splitBlocks_flatten (w : List AugSym) : (splitBlocks w).flatten = WithMark.strip w := by
  induction w with
  | nil => rfl
  | cons x rest ih =>
    cases x with
    | mark => simpa [splitBlocks] using ih
    | sym a =>
      simp only [splitBlocks, WithMark.strip_sym]
      cases h : splitBlocks rest with
      | nil => exact absurd h (splitBlocks_ne_nil rest)
      | cons b bs =>
        rw [h] at ih
        simpa using ih

@[simp]
theorem joinBlocks_splitBlocks (w : List AugSym) : joinBlocks (splitBlocks w) = w := by
  induction w with
  | nil => rfl
  | cons x rest ih =>
    cases x with
    | mark =>
      simp only [splitBlocks]
      cases h : splitBlocks rest with
      | nil => exact absurd h (splitBlocks_ne_nil rest)
      | cons b bs =>
        rw [h] at ih
        simpa [joinBlocks] using ih
    | sym a =>
      simp only [splitBlocks]
      cases h : splitBlocks rest with
      | nil => exact absurd h (splitBlocks_ne_nil rest)
      | cons b bs =>
        rw [h] at ih
        cases bs with
        | nil => simpa [joinBlocks] using ih
        | cons b' bs' => simpa [joinBlocks] using ih

theorem splitBlocks_joinBlocks {bs : List (List Sym)} (hne : bs ≠ []) :
    splitBlocks (joinBlocks bs) = bs := by
  induction bs with
  | nil => exact absurd rfl hne
  | cons b rest ih =>
    cases rest with
    | nil =>
      simp only [joinBlocks]
      induction b with
      | nil => rfl
      | cons a b' ihb => simp [splitBlocks, ihb]
    | cons b' rest' =>
      have hrec := ih (List.cons_ne_nil _ _)
      simp only [joinBlocks]
      clear hne
      induction b with
      | nil => simpa [splitBlocks] using hrec
      | cons a b₁ ihb =>
        simp only [WithMark.embed_cons, List.cons_append, splitBlocks]
        rw [ihb]

theorem strip_joinBlocks (bs : List (List Sym)) : WithMark.strip (joinBlocks bs) = bs.flatten := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    cases rest with
    | nil => simp [joinBlocks]
    | cons b' rest' => simp [joinBlocks, ih]

theorem splitBlocks_audioactivePlus (w : List AugSym) :
    splitBlocks (audioactivePlus w) = (splitBlocks w).map audioactive := by
  unfold audioactivePlus
  exact splitBlocks_joinBlocks (by simpa using splitBlocks_ne_nil w)

theorem strip_audioactivePlus (w : List AugSym) :
    WithMark.strip (audioactivePlus w) = ((splitBlocks w).map audioactive).flatten := by
  unfold audioactivePlus
  exact strip_joinBlocks _

theorem splitBlocks_embed (u : List Sym) : splitBlocks (WithMark.embed u) = [u] := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [splitBlocks, ih]

theorem audioactivePlus_embed (u : List Sym) :
    audioactivePlus (WithMark.embed u) = WithMark.embed (audioactive u) := by
  rw [audioactivePlus_eq_joinBlocks, splitBlocks_embed]
  rfl

theorem splitBlocks_append_mark (u v : List AugSym) :
    splitBlocks (u ++ [.mark] ++ v) = splitBlocks u ++ splitBlocks v := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    cases x with
    | mark => simpa [splitBlocks] using ih
    | sym a =>
      simp only [List.cons_append, splitBlocks]
      rw [ih]
      cases h : splitBlocks u with
      | nil => exact absurd h (splitBlocks_ne_nil u)
      | cons b bs => simp

/-- A word `x ∈ A^*` *splits* into `u₁ … u_r` if `x = u₁ … u_r` and
`C^n(x) = C^n(u₁) … C^n(u_r)` for all `n ≥ 0` (Section 3.2, main.tex:482). -/
def SplitsInto (x : List Sym) (us : List (List Sym)) : Prop :=
  x = us.flatten ∧ ∀ n : ℕ, audioactive^[n] x = (us.map (audioactive^[n])).flatten

/-- A word `w ∈ B^*` (written `u₁ ◇ … ◇ u_r`) is a *splitting* if `u₁ … u_r ∈ W_day-one` and
`C^n(u₁ … u_r) = C^n(u₁) … C^n(u_r)` for all `n ≥ 0` (Section 3.2, main.tex:505–507). -/
def IsSplitting (w : List AugSym) : Prop :=
  WithMark.strip w ∈ DayOne ∧ SplitsInto (WithMark.strip w) (splitBlocks w)

/-- `u` is a *splitting factor* of `x` if `x` splits into `[p, u, s]` for some `p, s`
(Section 3.2, main.tex:485). -/
def IsSplittingFactor (u x : List Sym) : Prop :=
  ∃ p s : List Sym, SplitsInto x [p, u, s]

/-- A nonempty word `x ∈ A^*` is an *atom* if it does not split into two nonempty words
(Section 3.2, main.tex:486). -/
def IsAtom (x : List Sym) : Prop :=
  x ≠ [] ∧ ∀ u v : List Sym, u ≠ [] → v ≠ [] → ¬ SplitsInto x [u, v]

/-- An *atomic factor* of `x` is a splitting factor of `x` that is an atom
(Section 3.2, main.tex:487). -/
def IsAtomicFactor (v x : List Sym) : Prop :=
  IsSplittingFactor v x ∧ IsAtom v

theorem splitsInto_iff {x : List Sym} {us : List (List Sym)} :
    SplitsInto x us ↔
      x = us.flatten ∧ ∀ n : ℕ, audioactive^[n] x = (us.map (audioactive^[n])).flatten :=
  Iff.rfl

theorem isSplitting_iff {w : List AugSym} :
    IsSplitting w ↔ WithMark.strip w ∈ DayOne ∧ SplitsInto (WithMark.strip w) (splitBlocks w) :=
  Iff.rfl

theorem isSplittingFactor_iff {u x : List Sym} :
    IsSplittingFactor u x ↔ ∃ p s : List Sym, SplitsInto x [p, u, s] := Iff.rfl

theorem isAtom_iff {x : List Sym} :
    IsAtom x ↔ x ≠ [] ∧ ∀ u v : List Sym, u ≠ [] → v ≠ [] → ¬ SplitsInto x [u, v] := Iff.rfl

theorem isAtomicFactor_iff {v x : List Sym} :
    IsAtomicFactor v x ↔ IsSplittingFactor v x ∧ IsAtom v := Iff.rfl

theorem splitsInto_two_iff (x u v : List Sym) :
    SplitsInto x [u, v] ↔ x = u ++ v ∧ ∀ n : ℕ,
      audioactive^[n] x = audioactive^[n] u ++ audioactive^[n] v := by
  simp [SplitsInto]

theorem splitsInto_three_iff (x p u s : List Sym) :
    SplitsInto x [p, u, s] ↔ x = p ++ u ++ s ∧ ∀ n : ℕ,
      audioactive^[n] x = audioactive^[n] p ++ audioactive^[n] u ++ audioactive^[n] s := by
  simp [SplitsInto, List.append_assoc]

theorem audioactive_iterate_nil (n : ℕ) : audioactive^[n] [] = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply', ih]

theorem audioactive_iterate_eq_nil_iff (w : List Sym) (n : ℕ) :
    audioactive^[n] w = [] ↔ w = [] := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', audioactive_eq_nil_iff, ih]

theorem audioactive_flatten_len_le (bs : List (List Sym)) :
    (audioactive bs.flatten).length ≤ ((bs.map audioactive).flatten).length := by
  induction bs with
  | nil => simp
  | cons b bs' ih =>
    simp only [List.flatten_cons, List.map_cons, List.length_append]
    have hle : (audioactive (b ++ bs'.flatten)).length ≤
        (audioactive b).length + (audioactive bs'.flatten).length := by
      rw [audioactive_length, audioactive_length, audioactive_length]
      by_cases hne : b = [] ∨ bs'.flatten = [] ∨ b.getLast? ≠ bs'.flatten.head?
      · rw [runs_append_of_ne _ _ hne, List.length_append]; omega
      · push Not at hne
        obtain ⟨hb, _, hsame⟩ := hne
        cases hlast : b.getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp hlast) hb
        | some _ =>
          have hr := runs_append_same_length hlast (hsame.symm.trans hlast)
          omega
    omega

private theorem audioactive_flatten_of_len_eq (bs : List (List Sym))
    (h : (audioactive bs.flatten).length = ((bs.map audioactive).flatten).length) :
    audioactive bs.flatten = (bs.map audioactive).flatten := by
  induction bs with
  | nil => rfl
  | cons b bs' ih =>
    simp only [List.flatten_cons, List.map_cons, List.length_append] at h ⊢
    have hle1 := audioactive_flatten_len_le bs'
    have hne : b = [] ∨ bs'.flatten = [] ∨ b.getLast? ≠ bs'.flatten.head? := by
      by_contra hbad
      push Not at hbad
      obtain ⟨hb, _, hsame⟩ := hbad
      cases hlast : b.getLast? with
      | none => exact hb (List.getLast?_eq_none_iff.mp hlast)
      | some _ =>
        have hr := runs_append_same_length hlast (hsame.symm.trans hlast)
        rw [audioactive_length, audioactive_length] at h
        rw [audioactive_length] at hle1
        omega
    rw [audioactive_append_of_ne b bs'.flatten hne] at h ⊢
    rw [List.length_append] at h
    rw [ih (by omega)]

/-- Auxiliary lemma: `SplitsInto` implies adjacent nonempty factors have differing boundary
symbols after every number of derivations (main.tex:483–484). -/
theorem splitsInto_append_of_splitsInto {u v : List Sym}
    (h : SplitsInto (u ++ v) [u, v]) :
    ∀ n : ℕ, u = [] ∨ v = [] ∨ (audioactive^[n] u).getLast? ≠ (audioactive^[n] v).head? := by
  intro n
  have h1 := h.2 n
  have h2 := h.2 (n + 1)
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil] at h1 h2
  rw [Function.iterate_succ_apply', h1, Function.iterate_succ_apply',
    Function.iterate_succ_apply'] at h2
  have hiff := (audioactive_append_iff (audioactive^[n] u) (audioactive^[n] v)).mp h2
  rcases hiff with hu | hv | hne
  · exact Or.inl ((audioactive_iterate_eq_nil_iff u n).mp hu)
  · exact Or.inr (Or.inl ((audioactive_iterate_eq_nil_iff v n).mp hv))
  · exact Or.inr (Or.inr hne)

theorem splitsInto_two_of_boundary {u v : List Sym}
    (hb : ∀ n : ℕ, u = [] ∨ v = [] ∨ (audioactive^[n] u).getLast? ≠ (audioactive^[n] v).head?) :
    SplitsInto (u ++ v) [u, v] := by
  refine ⟨by simp, fun n ↦ ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil] at ih ⊢
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
      Function.iterate_succ_apply', audioactive_append_iff]
    rcases hb n with rfl | rfl | hne
    · left; exact audioactive_iterate_nil n
    · right; left; exact audioactive_iterate_nil n
    · right; right; exact hne

/-- Cut-refinement lemma: if `a ++ b ++ c` splits at both `a | bc` and `ab | c`, then it splits
into `[a, b, c]`. -/
theorem splitsInto_three_of_two {a b c : List Sym}
    (h₁ : SplitsInto (a ++ b ++ c) [a, b ++ c])
    (h₂ : SplitsInto (a ++ b ++ c) [a ++ b, c]) :
    SplitsInto (a ++ b ++ c) [a, b, c] := by
  have hb₁ := splitsInto_append_of_splitsInto (by simpa [List.append_assoc] using h₁)
  have hb₂ := splitsInto_append_of_splitsInto h₂
  suffices hmain : ∀ n : ℕ,
      audioactive^[n] (a ++ b ++ c) =
        audioactive^[n] a ++ audioactive^[n] b ++ audioactive^[n] c ∧
      audioactive^[n] (a ++ b) = audioactive^[n] a ++ audioactive^[n] b ∧
      audioactive^[n] (b ++ c) = audioactive^[n] b ++ audioactive^[n] c by
    refine ⟨by simp, fun n ↦ ?_⟩
    simpa [List.append_assoc] using (hmain n).1
  intro n
  induction n with
  | zero => simp [List.append_assoc]
  | succ n ih =>
    obtain ⟨_, hab, hbc⟩ := ih
    have hstep_ab : audioactive (audioactive^[n] a ++ audioactive^[n] b) =
        audioactive (audioactive^[n] a) ++ audioactive (audioactive^[n] b) := by
      rw [audioactive_append_iff]
      by_cases ha : a = []
      · left; subst ha; exact audioactive_iterate_nil n
      by_cases hb : b = []
      · right; left; subst hb; exact audioactive_iterate_nil n
      right; right
      rcases hb₁ n with h | h | hne
      · exact absurd h ha
      · exact absurd (List.append_eq_nil_iff.mp h).1 hb
      · rw [hbc] at hne
        have hbn : audioactive^[n] b ≠ [] :=
          fun h0 ↦ hb ((audioactive_iterate_eq_nil_iff b n).mp h0)
        rwa [List.head?_append_of_ne_nil _ hbn] at hne
    have hstep_bc : audioactive (audioactive^[n] b ++ audioactive^[n] c) =
        audioactive (audioactive^[n] b) ++ audioactive (audioactive^[n] c) := by
      rw [audioactive_append_iff]
      by_cases hb : b = []
      · left; subst hb; exact audioactive_iterate_nil n
      by_cases hc : c = []
      · right; left; subst hc; exact audioactive_iterate_nil n
      right; right
      rcases hb₂ n with h | h | hne
      · exact absurd (List.append_eq_nil_iff.mp h).2 hb
      · exact absurd h hc
      · rw [hab] at hne
        have hbn : audioactive^[n] b ≠ [] :=
          fun h0 ↦ hb ((audioactive_iterate_eq_nil_iff b n).mp h0)
        rwa [List.getLast?_append_of_ne_nil _ hbn] at hne
    have h1n := h₁.2 (n + 1)
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil] at h1n
    have hab' : audioactive^[n + 1] (a ++ b) =
        audioactive^[n + 1] a ++ audioactive^[n + 1] b := by
      rw [Function.iterate_succ_apply' audioactive n (a ++ b), hab, hstep_ab,
        ← Function.iterate_succ_apply' audioactive n a,
        ← Function.iterate_succ_apply' audioactive n b]
    have hbc' : audioactive^[n + 1] (b ++ c) =
        audioactive^[n + 1] b ++ audioactive^[n + 1] c := by
      rw [Function.iterate_succ_apply' audioactive n (b ++ c), hbc, hstep_bc,
        ← Function.iterate_succ_apply' audioactive n b,
        ← Function.iterate_succ_apply' audioactive n c]
    exact ⟨by rw [h1n, hbc', List.append_assoc], hab', hbc'⟩

/-- If `x` splits into `us₁ ++ us₂`, then `x` splits into `[us₁.flatten, us₂.flatten]`. -/
theorem splitsInto_two_of_list {x : List Sym} {us₁ us₂ : List (List Sym)}
    (h : SplitsInto x (us₁ ++ us₂)) :
    SplitsInto x [us₁.flatten, us₂.flatten] := by
  have h1 : ∀ n, audioactive^[n] us₁.flatten = (us₁.map (audioactive^[n])).flatten ∧
      audioactive^[n] us₂.flatten = (us₂.map (audioactive^[n])).flatten := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨ih₁, ih₂⟩ := ih
      have hn := h.2 n
      have hn1 := h.2 (n + 1)
      rw [List.map_append, List.flatten_append] at hn hn1
      rw [Function.iterate_succ_apply', hn] at hn1
      set p := us₁.map (audioactive^[n])
      set q := us₂.map (audioactive^[n])
      have hmap_succ : ∀ l : List (List Sym),
          l.map (audioactive^[n + 1]) = (l.map (audioactive^[n])).map audioactive := by
        intro l
        rw [List.map_map]
        exact List.map_congr_left fun _ _ ↦ Function.iterate_succ_apply' audioactive n _
      rw [hmap_succ us₁, hmap_succ us₂] at hn1
      have hlen_pq : (audioactive (p.flatten ++ q.flatten)).length =
          ((p.map audioactive).flatten).length + ((q.map audioactive).flatten).length := by
        have := congrArg List.length hn1
        simpa [p, q] using this
      have hle_p := audioactive_flatten_len_le p
      have hle_q := audioactive_flatten_len_le q
      have hle_app : (audioactive (p.flatten ++ q.flatten)).length ≤
          (audioactive p.flatten).length + (audioactive q.flatten).length := by
        simpa using audioactive_flatten_len_le [p.flatten, q.flatten]
      have hp_eq := audioactive_flatten_of_len_eq p (by omega)
      have hq_eq := audioactive_flatten_of_len_eq q (by omega)
      constructor
      · rw [Function.iterate_succ_apply', ih₁, hmap_succ us₁]
        exact hp_eq
      · rw [Function.iterate_succ_apply', ih₂, hmap_succ us₂]
        exact hq_eq
  refine ⟨by simpa using h.1, fun n ↦ ?_⟩
  have hn := h.2 n
  rw [List.map_append, List.flatten_append, ← (h1 n).1, ← (h1 n).2] at hn
  simpa using hn

theorem splitsInto_mem_isSplittingFactor {x u : List Sym} {us : List (List Sym)}
    (h : SplitsInto x us) (hu : u ∈ us) : IsSplittingFactor u x := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hu
  have h₁ : SplitsInto x [l₁.flatten, (u :: l₂).flatten] := splitsInto_two_of_list h
  have h₂ : SplitsInto x [(l₁ ++ [u]).flatten, l₂.flatten] :=
    splitsInto_two_of_list (by simpa [List.append_assoc] using h)
  have hx : x = l₁.flatten ++ u ++ l₂.flatten := by simpa [List.append_assoc] using h.1
  refine ⟨l₁.flatten, l₂.flatten, ?_⟩
  rw [hx]
  exact splitsInto_three_of_two (by simpa [hx, List.append_assoc] using h₁)
    (by simpa [hx, List.append_assoc] using h₂)

/-- Every nonempty word in `A^*` splits into a list of atoms (Section 3.2, main.tex:488). -/
theorem exists_atomic_splitting (x : List Sym) (hx : x ≠ []) :
    ∃ us : List (List Sym), SplitsInto x us ∧ ∀ u ∈ us, IsAtom u := by
  classical
  induction hn : x.length using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases hat : IsAtom x
    · exact ⟨[x], ⟨by simp, fun _ ↦ by simp⟩, fun u hu ↦ by
        simp only [List.mem_singleton] at hu; exact hu ▸ hat⟩
    · unfold IsAtom at hat
      push Not at hat
      obtain ⟨u, v, hu, hv, huv⟩ := hat hx
      have hxu : x = u ++ v := by simpa using huv.1
      have hlu : u.length < n := by
        have hvpos : 0 < v.length := List.length_pos_of_ne_nil hv
        rw [← hn, hxu, List.length_append]; omega
      have hlv : v.length < n := by
        have hupos : 0 < u.length := List.length_pos_of_ne_nil hu
        rw [← hn, hxu, List.length_append]; omega
      obtain ⟨us₁, hus₁, hat₁⟩ := ih u.length hlu u hu rfl
      obtain ⟨us₂, hus₂, hat₂⟩ := ih v.length hlv v hv rfl
      refine ⟨us₁ ++ us₂, ?_, fun w hw ↦ ?_⟩
      · refine ⟨by rw [List.flatten_append, ← hus₁.1, ← hus₂.1, hxu], fun k ↦ ?_⟩
        have hk := huv.2 k
        simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
          List.append_nil] at hk
        rw [List.map_append, List.flatten_append, ← hus₁.2 k, ← hus₂.2 k, hk]
      · rcases List.mem_append.mp hw with h1 | h2
        · exact hat₁ w h1
        · exact hat₂ w h2

/-- Uniqueness of splitting into atoms (Section 3.2, main.tex:488). -/
theorem atomic_splitting_unique {x : List Sym} {us vs : List (List Sym)}
    (hu : SplitsInto x us) (hau : ∀ u ∈ us, IsAtom u)
    (hv : SplitsInto x vs) (hav : ∀ v ∈ vs, IsAtom v) : us = vs := by
  induction us generalizing x vs with
  | nil =>
    cases vs with
    | nil => rfl
    | cons v vs' =>
      have hx : x = [] := by simpa using hu.1
      have hvx : v ++ vs'.flatten = [] := by simpa [hx] using hv.1.symm
      exact absurd (List.append_eq_nil_iff.mp hvx).1 (hav v List.mem_cons_self).1
  | cons u us' ih =>
    cases vs with
    | nil =>
      have hx : x = [] := by simpa using hv.1
      have hux : u ++ us'.flatten = [] := by simpa [hx] using hu.1.symm
      exact absurd (List.append_eq_nil_iff.mp hux).1 (hau u List.mem_cons_self).1
    | cons v vs' =>
      have hflat : u ++ us'.flatten = v ++ vs'.flatten := by
        simpa using hu.1.symm.trans hv.1
      have hu_cut : SplitsInto x [u, us'.flatten] := by
        simpa using splitsInto_two_of_list (us₁ := [u]) (us₂ := us') hu
      have hv_cut : SplitsInto x [v, vs'.flatten] := by
        simpa using splitsInto_two_of_list (us₁ := [v]) (us₂ := vs') hv
      have huv_eq : u = v := by
        by_contra hne
        by_cases hlt : u.length < v.length
        · have hv_pref : u <+: v := by
            rcases List.append_eq_append_iff.mp hflat with ⟨t, rfl, _⟩ | ⟨t, rfl, _⟩
            · exact ⟨t, rfl⟩
            · simp at hlt
          obtain ⟨t, rfl⟩ := hv_pref
          have ht_ne : t ≠ [] := fun ht ↦ by subst ht; simp at hlt
          have h3 : SplitsInto (u ++ t ++ vs'.flatten) [u, t, vs'.flatten] :=
            splitsInto_three_of_two
              (by
                have hfl : t ++ vs'.flatten = us'.flatten := by
                  simpa [List.append_assoc] using hflat.symm
                simpa [hv.1, List.append_assoc, hfl] using hu_cut)
              (by simpa [hv.1, List.append_assoc] using hv_cut)
          have hut_split : SplitsInto (u ++ t) [u, t] := by
            refine ⟨by simp, fun n ↦ ?_⟩
            have h3n := h3.2 n
            have hv2n := hv_cut.2 n
            simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
              List.append_nil] at h3n hv2n ⊢
            rw [hv.1] at hv2n
            simp only [List.flatten_cons] at hv2n
            rw [← List.append_assoc] at h3n
            exact List.append_cancel_right (hv2n.symm.trans h3n)
          exact (hav (u ++ t) List.mem_cons_self).2 u t (hau u List.mem_cons_self).1 ht_ne hut_split
        · have hlt' : v.length < u.length := by
            have hne_len : u.length ≠ v.length := fun hlen ↦ hne ((List.append_inj hflat hlen).1)
            omega
          have hu_pref : v <+: u := by
            rcases List.append_eq_append_iff.mp hflat.symm with ⟨t, rfl, _⟩ | ⟨t, rfl, _⟩
            · exact ⟨t, rfl⟩
            · simp at hlt'
          obtain ⟨t, rfl⟩ := hu_pref
          have ht_ne : t ≠ [] := fun ht ↦ by subst ht; simp at hlt'
          have h3 : SplitsInto (v ++ t ++ us'.flatten) [v, t, us'.flatten] :=
            splitsInto_three_of_two
              (by
                have hfl : t ++ us'.flatten = vs'.flatten := by
                  simpa [List.append_assoc] using hflat
                simpa [hu.1, List.append_assoc, hfl] using hv_cut)
              (by simpa [hu.1, List.append_assoc] using hu_cut)
          have hvt_split : SplitsInto (v ++ t) [v, t] := by
            refine ⟨by simp, fun n ↦ ?_⟩
            have h3n := h3.2 n
            have hu2n := hu_cut.2 n
            simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
              List.append_nil] at h3n hu2n ⊢
            rw [hu.1] at hu2n
            simp only [List.flatten_cons] at hu2n
            rw [← List.append_assoc] at h3n
            exact List.append_cancel_right (hu2n.symm.trans h3n)
          exact (hau (v ++ t) List.mem_cons_self).2 v t (hav v List.mem_cons_self).1 ht_ne hvt_split
      subst huv_eq
      have htail_eq : us'.flatten = vs'.flatten := List.append_cancel_left hflat
      have hus' : SplitsInto us'.flatten us' := by
        refine ⟨rfl, fun n ↦ ?_⟩
        have hun := hu.2 n
        have h2n := hu_cut.2 n
        simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
          List.append_nil] at hun h2n ⊢
        exact List.append_cancel_left (h2n.symm.trans hun)
      have hvs' : SplitsInto us'.flatten vs' := by
        refine ⟨htail_eq, fun n ↦ ?_⟩
        have hvn := hv.2 n
        have h2n := hv_cut.2 n
        simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
          List.append_nil] at hvn h2n ⊢
        rw [← htail_eq] at h2n
        exact List.append_cancel_left (h2n.symm.trans hvn)
      congr 1
      exact ih hus' (fun w hw ↦ hau w (List.mem_cons_of_mem _ hw))
        hvs' (fun w hw ↦ hav w (List.mem_cons_of_mem _ hw))

/-- Every nonempty word in `A^*` admits a unique splitting into atoms (Section 3.2, main.tex:488).
-/
theorem existsUnique_atomic_splitting (x : List Sym) (hx : x ≠ []) :
    ∃! us : List (List Sym), SplitsInto x us ∧ ∀ u ∈ us, IsAtom u := by
  obtain ⟨us, hus, hat⟩ := exists_atomic_splitting x hx
  exact ⟨us, ⟨hus, hat⟩, fun vs ⟨hvs, hvat⟩ ↦ atomic_splitting_unique hvs hvat hus hat⟩

end Papers.arxiv_2409_20341
