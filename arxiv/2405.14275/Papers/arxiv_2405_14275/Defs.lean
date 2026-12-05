module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Istrate, "A Language-Theoretic
   Approach to the Heapability of Signed Permutations", arXiv:2405.14275,
   https://arxiv.org/abs/2405.14275v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Computability.Language
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.Infix
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# Unsigned and Signed Hammersley Word Processes and $k$-Dominance

This module formalizes the alphabets, word-evolution processes, balance statistics,
$k$-dominance predicates, multiplicity formal power series, and output language from Sections 1–2
of Gabriel Istrate, *"A Language-Theoretic Approach to the Heapability of Signed Permutations"*,
`arXiv:2405.14275v1`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `UnsignedLetter`, `unsignedDecFirst`, `unsignedHammersleyStep`, `InUnsignedHammersleyProcess`:
  the unsigned Hammersley word process $H_k$ over $\Sigma_k = \{0, \dots, k\}$.
* `SignedLetter`, `decFirstOfPol`, `signedHammersleyStep`, `SignedHammersleyTraj`,
  `evalSignedTraj`, `InSignedHammersleyProcess`: the signed alphabet $\Gamma_k$ (`false` for $+$,
  `true` for $-$) and the signed Hammersley process $H_k^{\mathrm{sign}}$.
* `letterCount`, `valLetterCount`, `posBalance`, `negBalance`, `IsKDominant`,
  `IsPrefixKDominant`: letter counts, signed balance functionals, and (prefix) $k$-dominance.
* `FormalPowerSeries`, `signedHammersleySeries`, `signedHammersleyLanguage`: formal power series
  $F_k$ and output language $L(H_k^{\mathrm{sign}})$.

## Source correspondence

* `combheap.tex:85-87, 97-166` (Section 1, Example 1(a)–(b), Figures 1–2):
  `unsignedHammersleyStep`, `InUnsignedHammersleyProcess`, `unsignedHammersley_fig1_steps`,
  `signedHammersleyStep`, `InSignedHammersleyProcess`, `signedHammersley_fig2_steps`.
* `combheap.tex:188-233` (Section 2, Definition 1 `\label{def-1}`, Examples 2–3, $F_k$, and
  $L(H_k^{\mathrm{sign}})$): `posBalance`,
  `negBalance`, `IsKDominant`, `IsPrefixKDominant`, `isKDominant_of_length_eq_one_iff`,
  `posBalance_eq_of_mem_zero_or_last`, `negBalance_eq_of_mem_zero_or_last`,
  `signedHammersleySeries`, `signedHammersleyLanguage`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_14275

/-! ### Unsigned Hammersley word process -/

/-- The unsigned alphabet $\{0, 1, \dots, k\}$ of order $k$. -/
abbrev UnsignedLetter (k : ℕ) := Fin (k + 1)

/-- Decrements by $1$ the leftmost nonzero letter in an unsigned word. -/
def unsignedDecFirst (k : ℕ) : List (UnsignedLetter k) → List (UnsignedLetter k)
  | [] => []
  | a :: v => if 0 < a.val then ⟨a.val - 1, by omega⟩ :: v else a :: unsignedDecFirst k v
@[simp, grind =] theorem unsignedDecFirst_nil (k : ℕ) : unsignedDecFirst k [] = [] := by rfl
theorem unsignedDecFirst_cons (k : ℕ) (a : UnsignedLetter k) (v : List (UnsignedLetter k)) :
    unsignedDecFirst k (a :: v) =
      if 0 < a.val then ⟨a.val - 1, by omega⟩ :: v else a :: unsignedDecFirst k v := by rfl
@[simp, grind =] theorem unsignedDecFirst_cons_of_pos {k : ℕ} {a : UnsignedLetter k}
    (ha : 0 < a.val) (v : List (UnsignedLetter k)) :
    unsignedDecFirst k (a :: v) = ⟨a.val - 1, by omega⟩ :: v := by simp [unsignedDecFirst_cons, ha]
@[simp, grind =] theorem unsignedDecFirst_cons_of_eq_zero {k : ℕ} {a : UnsignedLetter k}
    (ha : a.val = 0) (v : List (UnsignedLetter k)) :
    unsignedDecFirst k (a :: v) = a :: unsignedDecFirst k v := by simp [unsignedDecFirst_cons, ha]
@[simp, grind =] theorem length_unsignedDecFirst (k : ℕ) (v : List (UnsignedLetter k)) :
    (unsignedDecFirst k v).length = v.length := by
  induction v with
  | nil => simp
  | cons _ _ ih => rw [unsignedDecFirst_cons]; split_ifs <;> simp [ih]

/-- One insertion step of the unsigned Hammersley process of order $k$. -/
def unsignedHammersleyStep (k : ℕ) (w : List (UnsignedLetter k))
    (pos : Fin (w.length + 1)) : List (UnsignedLetter k) :=
  w.take pos.val ++ [Fin.last k] ++ unsignedDecFirst k (w.drop pos.val)
theorem unsignedHammersleyStep_def (k : ℕ) (w : List (UnsignedLetter k)) :
    unsignedHammersleyStep k w = fun pos ↦
      w.take pos.val ++ [Fin.last k] ++ unsignedDecFirst k (w.drop pos.val) := by rfl
@[grind =] theorem unsignedHammersleyStep_apply (k : ℕ) (w : List (UnsignedLetter k))
    (pos : Fin (w.length + 1)) : unsignedHammersleyStep k w pos =
      w.take pos.val ++ [Fin.last k] ++ unsignedDecFirst k (w.drop pos.val) := by rfl
@[simp, grind =] theorem length_unsignedHammersleyStep (k : ℕ) (w : List (UnsignedLetter k))
    (pos : Fin (w.length + 1)) : (unsignedHammersleyStep k w pos).length = w.length + 1 := by
  rw [unsignedHammersleyStep_apply]; simp; omega
@[simp, grind =] theorem unsignedHammersleyStep_nil (k : ℕ) (pos : Fin 1) :
    unsignedHammersleyStep k [] pos = [Fin.last k] := by rw [unsignedHammersleyStep_apply]; simp

/-- Nonempty words generated from `[]` by one or more steps of the unsigned Hammersley process. -/
inductive InUnsignedHammersleyProcess (k : ℕ) : List (UnsignedLetter k) → Prop where
  | single : InUnsignedHammersleyProcess k [Fin.last k]
  | step {w : List (UnsignedLetter k)} (hw : InUnsignedHammersleyProcess k w)
      (pos : Fin (w.length + 1)) : InUnsignedHammersleyProcess k (unsignedHammersleyStep k w pos)

theorem InUnsignedHammersleyProcess.ne_nil {k : ℕ} {w : List (UnsignedLetter k)}
    (hw : InUnsignedHammersleyProcess k w) : w ≠ [] := by
  cases hw with
  | single => simp
  | step _ _ => intro h; have := congrArg List.length h; simp at this
@[simp] theorem not_inUnsignedHammersleyProcess_nil (k : ℕ) :
    ¬ InUnsignedHammersleyProcess k [] := fun h ↦ h.ne_nil rfl

/-- Depth-1, depth-2, and depth-3 steps in the binary unsigned Hammersley tree ($k = 2$). -/
theorem unsignedHammersley_fig1_steps :
    unsignedHammersleyStep 2 [] 0 = [2] ∧ unsignedHammersleyStep 2 [2] 0 = [2, 1] ∧
    unsignedHammersleyStep 2 [2] 1 = [2, 2] ∧ unsignedHammersleyStep 2 [2, 1] 0 = [2, 1, 1] ∧
    unsignedHammersleyStep 2 [2, 1] 1 = [2, 2, 0] ∧ unsignedHammersleyStep 2 [2, 1] 2 = [2, 1, 2] ∧
    unsignedHammersleyStep 2 [2, 2] 0 = [2, 1, 2] ∧ unsignedHammersleyStep 2 [2, 2] 1 = [2, 2, 1] ∧
    unsignedHammersleyStep 2 [2, 2] 2 = [2, 2, 2] := by decide

/-! ### Signed alphabet and signed Hammersley process -/

/-- The signed alphabet $\Gamma_k = \{0^+, 0^-, \dots, k^+, k^-\}$ (`false` = $+$, `true` = $-$). -/
abbrev SignedLetter (k : ℕ) := Fin (k + 1) × Bool
/-- The positively signed letter $j^+ \in \Gamma_k$. -/
abbrev posLetter (k : ℕ) (j : Fin (k + 1)) : SignedLetter k := (j, false)
/-- The negatively signed letter $j^- \in \Gamma_k$. -/
abbrev negLetter (k : ℕ) (j : Fin (k + 1)) : SignedLetter k := (j, true)
/-- The top positive letter $k^+ \in \Gamma_k$. -/
abbrev topPos (k : ℕ) : SignedLetter k := (Fin.last k, false)
/-- The top negative letter $k^- \in \Gamma_k$. -/
abbrev topNeg (k : ℕ) : SignedLetter k := (Fin.last k, true)
/-- The top signed letter of polarity `pol` ($k^+$ for `false`, $k^-$ for `true`). -/
abbrev topLetter (k : ℕ) (pol : Bool) : SignedLetter k := (Fin.last k, pol)

/-- Decrements by $1$ the leftmost letter of polarity `pol` and positive value in `v`. -/
def decFirstOfPol (k : ℕ) (pol : Bool) : List (SignedLetter k) → List (SignedLetter k)
  | [] => []
  | a :: v =>
    if a.2 = pol ∧ 0 < a.1.val then (⟨a.1.val - 1, by omega⟩, pol) :: v
    else a :: decFirstOfPol k pol v
@[simp, grind =] theorem decFirstOfPol_nil (k : ℕ) (pol : Bool) :
    decFirstOfPol k pol [] = [] := by rfl
theorem decFirstOfPol_cons (k : ℕ) (pol : Bool) (a : SignedLetter k)
    (v : List (SignedLetter k)) : decFirstOfPol k pol (a :: v) =
      if a.2 = pol ∧ 0 < a.1.val then (⟨a.1.val - 1, by omega⟩, pol) :: v
      else a :: decFirstOfPol k pol v := by rfl
@[simp, grind =] theorem decFirstOfPol_cons_pos_match {k : ℕ} (pol : Bool) {j : Fin (k + 1)}
    (hj : 0 < j.val) (v : List (SignedLetter k)) :
    decFirstOfPol k pol ((j, pol) :: v) = (⟨j.val - 1, by omega⟩, pol) :: v := by
  simp [decFirstOfPol_cons, hj]
@[simp, grind =] theorem decFirstOfPol_cons_of_eq_zero {k : ℕ} (pol : Bool) {j : Fin (k + 1)}
    (hj : j.val = 0) (v : List (SignedLetter k)) :
    decFirstOfPol k pol ((j, pol) :: v) = (j, pol) :: decFirstOfPol k pol v := by
  simp [decFirstOfPol_cons, hj]
@[simp, grind =] theorem decFirstOfPol_cons_of_ne_pol {k : ℕ} {pol b : Bool} (hb : b ≠ pol)
    (j : Fin (k + 1)) (v : List (SignedLetter k)) :
    decFirstOfPol k pol ((j, b) :: v) = (j, b) :: decFirstOfPol k pol v := by
  simp [decFirstOfPol_cons, hb]
@[simp, grind =] theorem length_decFirstOfPol (k : ℕ) (pol : Bool) (v : List (SignedLetter k)) :
    (decFirstOfPol k pol v).length = v.length := by
  induction v with
  | nil => simp
  | cons _ _ ih => rw [decFirstOfPol_cons]; split_ifs <;> simp [ih]

theorem take_decFirstOfPol (k : ℕ) (pol : Bool) (v : List (SignedLetter k)) (m : ℕ) :
    (decFirstOfPol k pol v).take m = decFirstOfPol k pol (v.take m) := by
  induction v generalizing m with
  | nil => simp
  | cons _ _ ih =>
    cases m with
    | zero => simp
    | succ _ =>
      rw [List.take_succ_cons, decFirstOfPol_cons, decFirstOfPol_cons]; split_ifs <;> simp [ih]

theorem decFirstOfPol_append_of_forall {k : ℕ} {pol : Bool} {v₁ : List (SignedLetter k)}
    (hv₁ : ∀ a ∈ v₁, a.2 = pol → a.1.val = 0) (v₂ : List (SignedLetter k)) :
    decFirstOfPol k pol (v₁ ++ v₂) = v₁ ++ decFirstOfPol k pol v₂ := by
  induction v₁ with
  | nil => simp
  | cons a v₁ ih =>
    have ha : ¬ (a.2 = pol ∧ 0 < a.1.val) := fun ⟨hp, _⟩ ↦ by
      have := hv₁ a List.mem_cons_self hp; omega
    have hite : decFirstOfPol k pol (a :: (v₁ ++ v₂)) = a :: decFirstOfPol k pol (v₁ ++ v₂) := by
      rw [decFirstOfPol_cons]; exact ite_eq_right_iff.mpr fun h ↦ absurd h ha
    rw [List.cons_append, hite, ih (fun b hb ↦ hv₁ b (List.mem_cons_of_mem a hb)), List.cons_append]
theorem decFirstOfPol_append_cons_of_forall {k : ℕ} {pol : Bool} {v₁ v₂ : List (SignedLetter k)}
    (hv₁ : ∀ a ∈ v₁, a.2 = pol → a.1.val = 0) {j : Fin (k + 1)} (hj : 0 < j.val) :
    decFirstOfPol k pol (v₁ ++ (j, pol) :: v₂) = v₁ ++ (⟨j.val - 1, by omega⟩, pol) :: v₂ := by
  rw [decFirstOfPol_append_of_forall hv₁, decFirstOfPol_cons_pos_match pol hj]

/-- Dichotomy for `decFirstOfPol` into the unchanged case and first-match decomposition. -/
theorem decFirstOfPol_cases (k : ℕ) (pol : Bool) (v : List (SignedLetter k)) :
    ((∀ a ∈ v, a.2 = pol → a.1.val = 0) ∧ decFirstOfPol k pol v = v) ∨
      ∃ (v₁ v₂ : List (SignedLetter k)) (j : Fin (k + 1)) (hj : 0 < j.val),
        (∀ a ∈ v₁, a.2 = pol → a.1.val = 0) ∧ v = v₁ ++ (j, pol) :: v₂ ∧
          decFirstOfPol k pol v = v₁ ++ (⟨j.val - 1, by omega⟩, pol) :: v₂ := by
  induction v with
  | nil => left; simp
  | cons a v ih =>
    rcases a with ⟨j, b⟩; by_cases hm : b = pol ∧ 0 < j.val
    · rcases hm with ⟨rfl, hj⟩
      exact Or.inr ⟨[], v, j, hj, by simp, rfl, decFirstOfPol_cons_pos_match b hj v⟩
    · have ha0 : b = pol → j.val = 0 := fun hb ↦ by
        have : ¬ 0 < j.val := fun hj ↦ hm ⟨hb, hj⟩; omega
      have hstep : decFirstOfPol k pol ((j, b) :: v) = (j, b) :: decFirstOfPol k pol v := by
        rw [decFirstOfPol_cons]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hm
      rcases ih with ⟨hv0, hveq⟩ | ⟨v₁, v₂, j', hj', hv₁, rfl, hdec⟩
      · refine Or.inl ⟨fun x hx hxp ↦ ?_, by rw [hstep, hveq]⟩
        rcases List.mem_cons.mp hx with rfl | hxv; exacts [ha0 hxp, hv0 x hxv hxp]
      · refine Or.inr ⟨(j, b) :: v₁, v₂, j', hj', fun x hx hxp ↦ ?_, rfl, by simp [hstep, hdec]⟩
        rcases List.mem_cons.mp hx with rfl | hxv; exacts [ha0 hxp, hv₁ x hxv hxp]
theorem decFirstOfPol_eq_self_iff {k : ℕ} {pol : Bool} {v : List (SignedLetter k)} :
    decFirstOfPol k pol v = v ↔ ∀ a ∈ v, a.2 = pol → a.1.val = 0 := by
  rcases decFirstOfPol_cases k pol v with ⟨h0, heq⟩ | ⟨v₁, v₂, j, hj, _, rfl, hdec⟩
  · exact ⟨fun _ ↦ h0, fun _ ↦ heq⟩
  · refine ⟨fun hEq ↦ ?_, fun h0 ↦ by have hj0 : j.val = 0 := h0 (j, pol) (by simp) rfl; omega⟩
    rw [hdec] at hEq
    have hfst := congrArg (fun p : SignedLetter k ↦ p.1.val)
      (List.cons.inj (List.append_inj_right' hEq rfl)).1
    simp at hfst; omega

/-- One insertion step of the signed Hammersley process $H_k^{\mathrm{sign}}$. -/
def signedHammersleyStep (k : ℕ) (w : List (SignedLetter k))
    (pos : Fin (w.length + 1)) (pol : Bool) : List (SignedLetter k) :=
  w.take pos.val ++ [topLetter k pol] ++ decFirstOfPol k (!pol) (w.drop pos.val)
theorem signedHammersleyStep_def (k : ℕ) (w : List (SignedLetter k)) :
    signedHammersleyStep k w = fun pos pol ↦
      w.take pos.val ++ [topLetter k pol] ++ decFirstOfPol k (!pol) (w.drop pos.val) := by rfl
@[grind =] theorem signedHammersleyStep_apply (k : ℕ) (w : List (SignedLetter k))
    (pos : Fin (w.length + 1)) (pol : Bool) : signedHammersleyStep k w pos pol =
      w.take pos.val ++ [topLetter k pol] ++ decFirstOfPol k (!pol) (w.drop pos.val) := by rfl
@[simp, grind =] theorem length_signedHammersleyStep (k : ℕ) (w : List (SignedLetter k))
    (pos : Fin (w.length + 1)) (pol : Bool) :
    (signedHammersleyStep k w pos pol).length = w.length + 1 := by
  rw [signedHammersleyStep_apply]; simp; omega
@[simp] theorem signedHammersleyStep_ne_nil (k : ℕ) (w : List (SignedLetter k))
    (pos : Fin (w.length + 1)) (pol : Bool) : signedHammersleyStep k w pos pol ≠ [] := by
  intro h; have := congrArg List.length h; simp at this
@[simp, grind =] theorem signedHammersleyStep_nil (k : ℕ) (pos : Fin 1) (pol : Bool) :
    signedHammersleyStep k [] pos pol = [topLetter k pol] := by
  rw [signedHammersleyStep_apply]; simp
@[simp, grind =] theorem getElem_signedHammersleyStep_pos (k : ℕ) (w : List (SignedLetter k))
    (pos : Fin (w.length + 1)) (pol : Bool) :
    (signedHammersleyStep k w pos pol)[pos.val]'(by simp) = topLetter k pol := by
  have hlen : (w.take pos.val).length = pos.val := by simp; omega
  simp only [signedHammersleyStep_apply, List.append_assoc]
  rw [List.getElem_append_right (by omega)]; simp [hlen]
@[simp, grind =] theorem take_signedHammersleyStep (k : ℕ) (w : List (SignedLetter k))
    (pos : Fin (w.length + 1)) (pol : Bool) :
    (signedHammersleyStep k w pos pol).take pos.val = w.take pos.val := by
  have hlen : (w.take pos.val).length = pos.val := by simp; omega
  simp only [signedHammersleyStep_apply, List.append_assoc]
  rw [List.take_append_of_le_length (by omega), List.take_take, Nat.min_self]
@[simp, grind =] theorem drop_succ_signedHammersleyStep (k : ℕ) (w : List (SignedLetter k))
    (pos : Fin (w.length + 1)) (pol : Bool) :
    (signedHammersleyStep k w pos pol).drop (pos.val + 1) =
      decFirstOfPol k (!pol) (w.drop pos.val) := by
  have hlen : (w.take pos.val ++ [topLetter k pol]).length = pos.val + 1 := by simp; omega
  rw [signedHammersleyStep_apply, ← hlen, List.drop_left]
theorem take_signedHammersleyStep_of_le (k : ℕ) (w : List (SignedLetter k))
    (pos : Fin (w.length + 1)) (pol : Bool) {m : ℕ} (hm : m ≤ pos.val) :
    (signedHammersleyStep k w pos pol).take m = w.take m := by
  rw [← Nat.min_eq_left hm, ← List.take_take, take_signedHammersleyStep,
    List.take_take, Nat.min_eq_left hm]
theorem take_signedHammersleyStep_of_gt (k : ℕ) (w : List (SignedLetter k))
    (pos : Fin (w.length + 1)) (pol : Bool) {m : ℕ} (hgt : pos.val < m) :
    (signedHammersleyStep k w pos pol).take m =
      signedHammersleyStep k (w.take (m - 1)) ⟨pos.val, by simp; omega⟩ pol := by
  have hlen1 : (w.take pos.val ++ [topLetter k pol]).length = pos.val + 1 := by simp; omega
  rw [signedHammersleyStep_apply, signedHammersleyStep_apply, List.take_append, hlen1,
    take_decFirstOfPol, List.take_drop, List.take_take,
    Nat.min_eq_left (by omega : pos.val ≤ m - 1), List.take_of_length_le (by omega),
    show pos.val + (m - (pos.val + 1)) = m - 1 by omega]

/-! ### Trajectories and output characterization of $H_k^{\mathrm{sign}}$ -/

/-- A single insertion choice `(pos, pol)` when the current word has length `m`. -/
abbrev SignedHammersleyStepChoice (m : ℕ) := Fin (m + 1) × Bool
/-- A length-`n` trajectory of insertion positions and polarities in $H_k^{\mathrm{sign}}$. -/
abbrev SignedHammersleyTraj (n : ℕ) := ∀ m : Fin n, SignedHammersleyStepChoice m.val

/-- Appends one step choice to a trajectory of length `n`. -/
def trajSnoc {n : ℕ} (t : SignedHammersleyTraj n)
    (c : SignedHammersleyStepChoice n) : SignedHammersleyTraj (n + 1) :=
  Fin.snoc (α := fun i : Fin (n + 1) ↦ SignedHammersleyStepChoice i.val) t c
theorem trajSnoc_def {n : ℕ} (t : SignedHammersleyTraj n) (c : SignedHammersleyStepChoice n) :
    trajSnoc t c =
      Fin.snoc (α := fun i : Fin (n + 1) ↦ SignedHammersleyStepChoice i.val) t c := by rfl
@[simp, grind =] theorem init_trajSnoc {n : ℕ} (t : SignedHammersleyTraj n)
    (c : SignedHammersleyStepChoice n) : Fin.init (trajSnoc t c) = t := by
  rw [trajSnoc_def, Fin.init_snoc]
@[simp, grind =] theorem trajSnoc_last {n : ℕ} (t : SignedHammersleyTraj n)
    (c : SignedHammersleyStepChoice n) : trajSnoc t c (Fin.last n) = c := by
  rw [trajSnoc_def, Fin.snoc_last]
@[simp, grind =] theorem trajSnoc_castSucc {n : ℕ} (t : SignedHammersleyTraj n)
    (c : SignedHammersleyStepChoice n) (i : Fin n) : trajSnoc t c i.castSucc = t i := by
  rw [trajSnoc_def, Fin.snoc_castSucc]
@[simp, grind =] theorem trajSnoc_init_last {n : ℕ} (t : SignedHammersleyTraj (n + 1)) :
    trajSnoc (Fin.init t) (t (Fin.last n)) = t := by rw [trajSnoc_def, Fin.snoc_init_self]

/-- Decomposition of length-$(n+1)$ trajectories into their initial $n$ steps and final choice. -/
def trajSnocEquiv (n : ℕ) :
    SignedHammersleyTraj n × SignedHammersleyStepChoice n ≃ SignedHammersleyTraj (n + 1) where
  toFun p := trajSnoc p.1 p.2
  invFun t := (Fin.init t, t (Fin.last n))
  left_inv _ := by simp
  right_inv _ := by simp
theorem trajSnocEquiv_def (n : ℕ) :
    (trajSnocEquiv n : SignedHammersleyTraj n × SignedHammersleyStepChoice n → _) =
      fun p ↦ trajSnoc p.1 p.2 := by rfl
@[simp, grind =] theorem trajSnocEquiv_apply (n : ℕ)
    (p : SignedHammersleyTraj n × SignedHammersleyStepChoice n) :
    trajSnocEquiv n p = trajSnoc p.1 p.2 := by rfl
@[simp, grind =] theorem trajSnocEquiv_symm_apply (n : ℕ) (t : SignedHammersleyTraj (n + 1)) :
    (trajSnocEquiv n).symm t = (Fin.init t, t (Fin.last n)) := by rfl
theorem card_signedHammersleyTraj (n : ℕ) :
    Fintype.card (SignedHammersleyTraj n) = 2 ^ n * n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Fintype.card_congr (trajSnocEquiv n), Fintype.card_prod, ih,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.factorial_succ]; ring

private def evalSignedTrajAux (k : ℕ) :
    {n : ℕ} → SignedHammersleyTraj n → {w : List (SignedLetter k) // w.length = n}
  | 0, _ => ⟨[], rfl⟩
  | n + 1, t =>
    let prev := evalSignedTrajAux k (Fin.init t); let c := t (Fin.last n)
    ⟨signedHammersleyStep k prev.1 ⟨c.1.val, by omega⟩ c.2, by simp [prev.2]⟩
/-- Evaluates a signed Hammersley trajectory of length $n$ starting from `[]`. -/
def evalSignedTraj (k : ℕ) {n : ℕ} (t : SignedHammersleyTraj n) : List (SignedLetter k) :=
  (evalSignedTrajAux k t).1
@[simp, grind =] theorem length_evalSignedTraj (k : ℕ) {n : ℕ} (t : SignedHammersleyTraj n) :
    (evalSignedTraj k t).length = n := by exact (evalSignedTrajAux k t).2
@[simp, grind =] theorem evalSignedTraj_zero (k : ℕ) (t : SignedHammersleyTraj 0) :
    evalSignedTraj k t = [] := by rfl
theorem evalSignedTraj_succ (k : ℕ) {n : ℕ} (t : SignedHammersleyTraj (n + 1)) :
    evalSignedTraj k t = signedHammersleyStep k (evalSignedTraj k (Fin.init t))
      ((t (Fin.last n)).1.cast (by simp)) (t (Fin.last n)).2 := by rfl
@[simp, grind =] theorem evalSignedTraj_snoc (k : ℕ) {n : ℕ} (t : SignedHammersleyTraj n)
    (c : SignedHammersleyStepChoice n) : evalSignedTraj k (trajSnoc t c) =
      signedHammersleyStep k (evalSignedTraj k t) (c.1.cast (by simp)) c.2 := by
  have hinit : Fin.init (α := fun i : Fin (n + 1) ↦ SignedHammersleyStepChoice i.val)
      (trajSnoc t c) = t := init_trajSnoc t c
  rw [evalSignedTraj_succ, signedHammersleyStep_apply, signedHammersleyStep_apply]
  simp only [Fin.val_cast]; rw [hinit, trajSnoc_last]
@[simp, grind =] theorem evalSignedTraj_one (k : ℕ) (t : SignedHammersleyTraj 1) :
    evalSignedTraj k t = [topLetter k (t 0).2] := by
  rw [evalSignedTraj_succ, signedHammersleyStep_apply]; simp

/-- Nonempty words generated from `[]` by one or more steps of $H_k^{\mathrm{sign}}$. -/
inductive InSignedHammersleyProcess (k : ℕ) : List (SignedLetter k) → Prop where
  | single (pol : Bool) : InSignedHammersleyProcess k [topLetter k pol]
  | step {w : List (SignedLetter k)} (hw : InSignedHammersleyProcess k w)
      (pos : Fin (w.length + 1)) (pol : Bool) :
      InSignedHammersleyProcess k (signedHammersleyStep k w pos pol)
theorem InSignedHammersleyProcess.ne_nil {k : ℕ} {w : List (SignedLetter k)}
    (hw : InSignedHammersleyProcess k w) : w ≠ [] := by
  cases hw with | single _ => simp | step _ _ _ => exact signedHammersleyStep_ne_nil _ _ _ _
@[simp] theorem not_inSignedHammersleyProcess_nil (k : ℕ) : ¬ InSignedHammersleyProcess k [] :=
  fun h ↦ h.ne_nil rfl
theorem evalSignedTraj_mem_process (k : ℕ) {n : ℕ} (hn : 1 ≤ n) (t : SignedHammersleyTraj n) :
    InSignedHammersleyProcess k (evalSignedTraj k t) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => rw [evalSignedTraj_one]; exact InSignedHammersleyProcess.single (t 0).2
    | succ _ => rw [evalSignedTraj_succ]; exact InSignedHammersleyProcess.step (ih (by omega) _) _ _
theorem inSignedHammersleyProcess_iff_exists_traj (k : ℕ) (w : List (SignedLetter k)) :
    InSignedHammersleyProcess k w ↔
      ∃ (n : ℕ) (_ : 1 ≤ n) (t : SignedHammersleyTraj n), evalSignedTraj k t = w := by
  refine ⟨fun hw ↦ ?_, fun ⟨n, hn, t, hw⟩ ↦ hw ▸ evalSignedTraj_mem_process k hn t⟩
  induction hw with
  | single pol => exact ⟨1, le_rfl, fun _ ↦ (0, pol), by simp⟩
  | step _ pos pol ih =>
    rcases ih with ⟨n, _, t, rfl⟩
    exact ⟨n + 1, by omega, trajSnoc t (pos.cast (by simp), pol), by simp⟩
theorem inSignedHammersleyProcess_iff_exists_traj_length (k : ℕ) (w : List (SignedLetter k)) :
    InSignedHammersleyProcess k w ↔
      w ≠ [] ∧ ∃ t : SignedHammersleyTraj w.length, evalSignedTraj k t = w := by
  rw [inSignedHammersleyProcess_iff_exists_traj]
  refine ⟨?_, fun ⟨hne, t, ht⟩ ↦ ⟨w.length, List.length_pos_iff.mpr hne, t, ht⟩⟩
  rintro ⟨n, hn, t, hw⟩
  have hlen : n = w.length := by rw [← hw, length_evalSignedTraj]
  subst hlen; exact ⟨List.length_pos_iff.mp hn, t, hw⟩

/-- All depth-1 and depth-2 steps in the binary signed Hammersley tree ($k = 2$). -/
theorem signedHammersley_fig2_steps :
    signedHammersleyStep 2 [] 0 false = [posLetter 2 2] ∧
    signedHammersleyStep 2 [] 0 true = [negLetter 2 2] ∧
    signedHammersleyStep 2 [posLetter 2 2] 0 false = [posLetter 2 2, posLetter 2 2] ∧
    signedHammersleyStep 2 [posLetter 2 2] 1 false = [posLetter 2 2, posLetter 2 2] ∧
    signedHammersleyStep 2 [posLetter 2 2] 1 true = [posLetter 2 2, negLetter 2 2] ∧
    signedHammersleyStep 2 [posLetter 2 2] 0 true = [negLetter 2 2, posLetter 2 1] ∧
    signedHammersleyStep 2 [negLetter 2 2] 0 true = [negLetter 2 2, negLetter 2 2] ∧
    signedHammersleyStep 2 [negLetter 2 2] 1 true = [negLetter 2 2, negLetter 2 2] ∧
    signedHammersleyStep 2 [negLetter 2 2] 1 false = [negLetter 2 2, posLetter 2 2] ∧
    signedHammersleyStep 2 [negLetter 2 2] 0 false = [posLetter 2 2, negLetter 2 1] := by decide

/-! ### Letter counts, balance functionals, and $k$-dominance -/

/-- Number of occurrences $|z|_p$ of signed letter `p` in word `z`. -/
def letterCount {k : ℕ} (z : List (SignedLetter k)) (p : SignedLetter k) : ℕ := z.count p
theorem letterCount_def {k : ℕ} (z : List (SignedLetter k)) :
    letterCount z = fun p ↦ z.count p := by rfl
@[grind =] theorem letterCount_apply {k : ℕ} (z : List (SignedLetter k)) (p : SignedLetter k) :
    letterCount z p = z.count p := by rfl
@[simp, grind =] theorem letterCount_nil {k : ℕ} (p : SignedLetter k) :
    letterCount ([] : List (SignedLetter k)) p = 0 := by rfl
@[simp, grind =] theorem letterCount_cons_self {k : ℕ} (p : SignedLetter k)
    (z : List (SignedLetter k)) : letterCount (p :: z) p = letterCount z p + 1 := by
  simp [letterCount_apply]
@[simp, grind =] theorem letterCount_cons_of_ne {k : ℕ} {a p : SignedLetter k} (h : a ≠ p)
    (z : List (SignedLetter k)) : letterCount (a :: z) p = letterCount z p := by
  simp [letterCount_apply, List.count_cons_of_ne h]
@[simp, grind =] theorem letterCount_append {k : ℕ} (z₁ z₂ : List (SignedLetter k))
    (p : SignedLetter k) : letterCount (z₁ ++ z₂) p = letterCount z₁ p + letterCount z₂ p := by
  simp [letterCount_apply]

/-- Combined count $|z|_j = |z|_{j^+} + |z|_{j^-}$ of unsigned value $j$ in `z`. -/
def valLetterCount {k : ℕ} (z : List (SignedLetter k)) (j : Fin (k + 1)) : ℕ :=
  letterCount z (posLetter k j) + letterCount z (negLetter k j)
theorem valLetterCount_def {k : ℕ} (z : List (SignedLetter k)) : valLetterCount z = fun j ↦
    letterCount z (posLetter k j) + letterCount z (negLetter k j) := by rfl
@[simp, grind =] theorem valLetterCount_apply {k : ℕ} (z : List (SignedLetter k))
    (j : Fin (k + 1)) :
    valLetterCount z j = letterCount z (posLetter k j) + letterCount z (negLetter k j) := by rfl

private def swapPol {k : ℕ} (a : SignedLetter k) : SignedLetter k := (a.1, !a.2)

/-- Single-letter contribution to the balance functional of polarity `pol`. -/
def signedLetterWeight (k : ℕ) (pol : Bool) (a : SignedLetter k) : ℤ :=
  if a.2 = pol then 1 else -((k : ℤ) - (a.1.val : ℤ))
theorem signedLetterWeight_def (k : ℕ) (pol : Bool) : signedLetterWeight k pol =
    fun a : SignedLetter k ↦ if a.2 = pol then 1 else -((k : ℤ) - (a.1.val : ℤ)) := by rfl
@[grind =] theorem signedLetterWeight_apply (k : ℕ) (pol : Bool) (a : SignedLetter k) :
    signedLetterWeight k pol a = if a.2 = pol then 1 else -((k : ℤ) - (a.1.val : ℤ)) := by rfl
@[simp, grind =] theorem signedLetterWeight_same (k : ℕ) (pol : Bool) (j : Fin (k + 1)) :
    signedLetterWeight k pol (j, pol) = 1 := by simp [signedLetterWeight_apply]
@[simp, grind =] theorem signedLetterWeight_of_ne (k : ℕ) {pol b : Bool} (hb : b ≠ pol)
    (j : Fin (k + 1)) : signedLetterWeight k pol (j, b) = -((k : ℤ) - (j.val : ℤ)) := by
  simp [signedLetterWeight_apply, hb]

/-- Single-letter contribution to `posBalance`: $+1$ for $j^+$ and $-(k - j)$ for $j^-$. -/
abbrev posLetterWeight (k : ℕ) := signedLetterWeight k false
/-- Single-letter contribution to `negBalance`: $+1$ for $j^-$ and $-(k - j)$ for $j^+$. -/
abbrev negLetterWeight (k : ℕ) := signedLetterWeight k true

private theorem posLetterWeight_swapPol (k : ℕ) (a : SignedLetter k) :
    posLetterWeight k (swapPol a) = negLetterWeight k a := by
  rcases a with ⟨_, _ | _⟩ <;> simp [signedLetterWeight_apply, swapPol]

/-- The positive signed life-balance functional
$|z|_{k^+} - \sum_{i=1}^k i\,|z|_{(k-i)^-} + \sum_{i=0}^{k-1} |z|_{i^+}$. -/
def posBalance (k : ℕ) (z : List (SignedLetter k)) : ℤ :=
  ↑(letterCount z (topPos k)) -
    ∑ i ∈ Finset.Icc 1 k, (i : ℤ) * ↑(z.countP fun a ↦ a.1.val == k - i && a.2 == true) +
    ∑ i ∈ Finset.range k, ↑(z.countP fun a ↦ a.1.val == i && a.2 == false)
theorem posBalance_def (k : ℕ) : posBalance k = fun z ↦ ↑(letterCount z (topPos k)) -
    ∑ i ∈ Finset.Icc 1 k, (i : ℤ) * ↑(z.countP fun a ↦ a.1.val == k - i && a.2 == true) +
    ∑ i ∈ Finset.range k, ↑(z.countP fun a ↦ a.1.val == i && a.2 == false) := by rfl
@[grind =] theorem posBalance_apply (k : ℕ) (z : List (SignedLetter k)) : posBalance k z =
    ↑(letterCount z (topPos k)) -
      ∑ i ∈ Finset.Icc 1 k, (i : ℤ) * ↑(z.countP fun a ↦ a.1.val == k - i && a.2 == true) +
      ∑ i ∈ Finset.range k, ↑(z.countP fun a ↦ a.1.val == i && a.2 == false) := by rfl

/-- The negative signed life-balance functional
$|z|_{k^-} - \sum_{i=1}^k i\,|z|_{(k-i)^+} + \sum_{i=0}^{k-1} |z|_{i^-}$. -/
def negBalance (k : ℕ) (z : List (SignedLetter k)) : ℤ :=
  ↑(letterCount z (topNeg k)) -
    ∑ i ∈ Finset.Icc 1 k, (i : ℤ) * ↑(z.countP fun a ↦ a.1.val == k - i && a.2 == false) +
    ∑ i ∈ Finset.range k, ↑(z.countP fun a ↦ a.1.val == i && a.2 == true)
theorem negBalance_def (k : ℕ) : negBalance k = fun z ↦ ↑(letterCount z (topNeg k)) -
    ∑ i ∈ Finset.Icc 1 k, (i : ℤ) * ↑(z.countP fun a ↦ a.1.val == k - i && a.2 == false) +
    ∑ i ∈ Finset.range k, ↑(z.countP fun a ↦ a.1.val == i && a.2 == true) := by rfl
@[grind =] theorem negBalance_apply (k : ℕ) (z : List (SignedLetter k)) : negBalance k z =
    ↑(letterCount z (topNeg k)) -
      ∑ i ∈ Finset.Icc 1 k, (i : ℤ) * ↑(z.countP fun a ↦ a.1.val == k - i && a.2 == false) +
      ∑ i ∈ Finset.range k, ↑(z.countP fun a ↦ a.1.val == i && a.2 == true) := by rfl

private theorem countP_val_pol_eq_letterCount {k : ℕ} (z : List (SignedLetter k))
    (m : ℕ) (hm : m < k + 1) (pol : Bool) :
    (z.countP fun a ↦ a.1.val == m && a.2 == pol) = letterCount z (⟨m, hm⟩, pol) := by
  rw [letterCount_apply, List.count_eq_countP]; congr 1

private theorem letterCount_map_swapPol {k : ℕ} (z : List (SignedLetter k)) (p : SignedLetter k) :
    letterCount (z.map swapPol) p = letterCount z (swapPol p) := by
  rw [letterCount_apply, letterCount_apply, List.count_eq_countP, List.count_eq_countP,
    List.countP_map]; congr 1; funext ⟨j, b⟩; rcases p with ⟨jp, bp⟩
  exact Bool.eq_iff_iff.mpr (by cases b <;> cases bp <;> simp [swapPol])

private theorem negBalance_eq_posBalance_map_swapPol (k : ℕ) (z : List (SignedLetter k)) :
    negBalance k z = posBalance k (z.map swapPol) := by
  have h2 (i : ℕ) (pol : Bool) :
      ((z.map swapPol).countP fun a ↦ a.1.val == i && a.2 == pol) =
        z.countP fun a ↦ a.1.val == i && a.2 == !pol := by
    rw [List.countP_map]; congr 1; funext ⟨j, b⟩
    exact Bool.eq_iff_iff.mpr (by cases b <;> cases pol <;> simp [swapPol])
  rw [negBalance_apply, posBalance_apply, letterCount_map_swapPol z (topPos k)]
  simp only [h2]; rfl

@[simp, grind =] theorem posBalance_nil (k : ℕ) : posBalance k [] = 0 := by simp [posBalance_apply]
@[simp, grind =] theorem posBalance_append (k : ℕ) (z₁ z₂ : List (SignedLetter k)) :
    posBalance k (z₁ ++ z₂) = posBalance k z₁ + posBalance k z₂ := by
  simp only [posBalance_apply, letterCount_append, List.countP_append, Nat.cast_add, mul_add,
    Finset.sum_add_distrib]; ring

theorem posBalance_eq_fin_sum (k : ℕ) (z : List (SignedLetter k)) :
    posBalance k z = ↑(letterCount z (topPos k)) -
      ∑ i : Fin k, ((i.val + 1 : ℕ) : ℤ) *
        ↑(letterCount z (negLetter k ⟨k - (i.val + 1), by omega⟩)) +
      ∑ i : Fin k, ↑(letterCount z (posLetter k ⟨i.val, by omega⟩)) := by
  have hsum1 :
      (∑ i ∈ Finset.Icc 1 k, (i : ℤ) * ↑(z.countP fun a ↦ a.1.val == k - i && a.2 == true)) =
        ∑ i : Fin k, ((i.val + 1 : ℕ) : ℤ) *
          ↑(letterCount z (negLetter k ⟨k - (i.val + 1), by omega⟩)) := by
    refine Finset.sum_bij (fun i hi ↦ ⟨i - 1, by rcases Finset.mem_Icc.mp hi; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun i₁ hi₁ i₂ hi₂ hEq ↦ ?_)
      (fun j _ ↦ ⟨j.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ext; simp⟩) (fun i hi ↦ ?_)
    · have hval := congrArg Fin.val hEq
      rcases Finset.mem_Icc.mp hi₁; rcases Finset.mem_Icc.mp hi₂; dsimp at hval; omega
    · rcases Finset.mem_Icc.mp hi; simp only [show i - 1 + 1 = i by omega]
      rw [countP_val_pol_eq_letterCount z (k - i) (by omega) true]
  have hsum2 :
      (∑ i ∈ Finset.range k, (↑(z.countP fun a ↦ a.1.val == i && a.2 == false) : ℤ)) =
        ∑ i : Fin k, (↑(letterCount z (posLetter k ⟨i.val, by omega⟩)) : ℤ) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [countP_val_pol_eq_letterCount z i.val (by omega) false]
  rw [posBalance_apply, hsum1, hsum2]

theorem posBalance_singleton (k : ℕ) (a : SignedLetter k) :
    posBalance k [a] = posLetterWeight k a := by
  dsimp only [posLetterWeight]; rcases a with ⟨j, _ | _⟩
  · rw [posBalance_apply, signedLetterWeight_same, Finset.sum_eq_zero fun _ _ ↦ by simp, sub_zero]
    by_cases hjk : j.val = k
    · have hj : j = Fin.last k := Fin.ext hjk; subst hj
      rw [Finset.sum_eq_zero fun i hi ↦ by simp [(ne_of_lt (Finset.mem_range.mp hi)).symm]]; simp
    · have hne : posLetter k j ≠ topPos k := fun h ↦ hjk (congrArg (fun p ↦ p.1.val) h)
      have hr : (∑ i ∈ Finset.range k,
          (↑(([posLetter k j]).countP fun x ↦ x.1.val == i && x.2 == false) : ℤ)) = 1 :=
        Finset.sum_eq_single j.val (fun _ _ hij ↦ by simp [hij.symm])
          (fun hm ↦ absurd (Finset.mem_range.mpr (by omega)) hm) |>.trans (by simp)
      rw [show letterCount [posLetter k j] (topPos k) = 0 by simp [hne], hr]; simp
  · rw [posBalance_apply, signedLetterWeight_of_ne _ (by decide)]
    rw [show letterCount [negLetter k j] (topPos k) = 0 by simp,
      Finset.sum_eq_zero fun i (_ : i ∈ Finset.range k) ↦ by simp, Nat.cast_zero, add_zero,
      zero_sub]
    by_cases hjk : j.val = k
    · rw [Finset.sum_eq_zero fun i hi ↦ by
        rcases Finset.mem_Icc.mp hi; simp [show j.val ≠ k - i by omega]]; simp [hjk]
    · rw [Finset.sum_eq_single (k - j.val)
        (fun i hi _ ↦ by rcases Finset.mem_Icc.mp hi; simp [show j.val ≠ k - i by omega])
        (fun hm ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hm)]
      simp [show k - (k - j.val) = j.val by omega]; omega
@[simp, grind =] theorem posBalance_cons (k : ℕ) (a : SignedLetter k)
    (z : List (SignedLetter k)) : posBalance k (a :: z) = posLetterWeight k a + posBalance k z := by
  rw [← List.singleton_append, posBalance_append, posBalance_singleton]
theorem posBalance_eq_sum_map (k : ℕ) (z : List (SignedLetter k)) :
    posBalance k z = (z.map (posLetterWeight k)).sum := by
  induction z with | nil => simp | cons _ _ ih => simp [ih]

@[simp, grind =] theorem negBalance_nil (k : ℕ) : negBalance k [] = 0 := by
  rw [negBalance_eq_posBalance_map_swapPol]; simp
@[simp, grind =] theorem negBalance_append (k : ℕ) (z₁ z₂ : List (SignedLetter k)) :
    negBalance k (z₁ ++ z₂) = negBalance k z₁ + negBalance k z₂ := by
  simp [negBalance_eq_posBalance_map_swapPol]
theorem negBalance_singleton (k : ℕ) (a : SignedLetter k) :
    negBalance k [a] = negLetterWeight k a := by
  rw [negBalance_eq_posBalance_map_swapPol, List.map_singleton, posBalance_singleton,
    posLetterWeight_swapPol]
@[simp, grind =] theorem negBalance_cons (k : ℕ) (a : SignedLetter k)
    (z : List (SignedLetter k)) : negBalance k (a :: z) = negLetterWeight k a + negBalance k z := by
  rw [← List.singleton_append, negBalance_append, negBalance_singleton]
theorem negBalance_eq_sum_map (k : ℕ) (z : List (SignedLetter k)) :
    negBalance k z = (z.map (negLetterWeight k)).sum := by
  induction z with | nil => simp | cons _ _ ih => simp [ih]
theorem negBalance_eq_fin_sum (k : ℕ) (z : List (SignedLetter k)) :
    negBalance k z = ↑(letterCount z (topNeg k)) -
      ∑ i : Fin k, ((i.val + 1 : ℕ) : ℤ) *
        ↑(letterCount z (posLetter k ⟨k - (i.val + 1), by omega⟩)) +
      ∑ i : Fin k, ↑(letterCount z (negLetter k ⟨i.val, by omega⟩)) := by
  rw [negBalance_eq_posBalance_map_swapPol, posBalance_eq_fin_sum]
  simp only [letterCount_map_swapPol]; rfl

/-- A signed word `z` is $k$-dominant if it starts with $k^+$ or $k^-$, both signed balances are
nonnegative, and the balance matching the polarity of `z`'s first letter is strictly positive. -/
def IsKDominant (k : ℕ) (z : List (SignedLetter k)) : Prop :=
  (z.head? = some (topPos k) ∧ 0 < posBalance k z ∧ 0 ≤ negBalance k z) ∨
    (z.head? = some (topNeg k) ∧ 0 ≤ posBalance k z ∧ 0 < negBalance k z)
theorem isKDominant_def (k : ℕ) : IsKDominant k = fun z ↦
    (z.head? = some (topPos k) ∧ 0 < posBalance k z ∧ 0 ≤ negBalance k z) ∨
      (z.head? = some (topNeg k) ∧ 0 ≤ posBalance k z ∧ 0 < negBalance k z) := by rfl
@[grind =] theorem isKDominant_iff (k : ℕ) (z : List (SignedLetter k)) : IsKDominant k z ↔
    (z.head? = some (topPos k) ∧ 0 < posBalance k z ∧ 0 ≤ negBalance k z) ∨
      (z.head? = some (topNeg k) ∧ 0 ≤ posBalance k z ∧ 0 < negBalance k z) := by rfl
instance instDecidableIsKDominant (k : ℕ) (z : List (SignedLetter k)) :
    Decidable (IsKDominant k z) := decidable_of_iff _ (isKDominant_iff k z).symm
@[simp] theorem not_isKDominant_nil (k : ℕ) : ¬ IsKDominant k [] := by simp [isKDominant_iff]
theorem IsKDominant.ne_nil {k : ℕ} {z : List (SignedLetter k)} (hz : IsKDominant k z) :
    z ≠ [] := by rintro rfl; exact not_isKDominant_nil k hz
theorem IsKDominant.posBalance_nonneg {k : ℕ} {z : List (SignedLetter k)}
    (hz : IsKDominant k z) : 0 ≤ posBalance k z := by
  rcases (isKDominant_iff k z).mp hz with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> omega
theorem IsKDominant.negBalance_nonneg {k : ℕ} {z : List (SignedLetter k)}
    (hz : IsKDominant k z) : 0 ≤ negBalance k z := by
  rcases (isKDominant_iff k z).mp hz with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega

/-- A signed word `z` is prefix-$k$-dominant if `z` and all nonempty prefixes are $k$-dominant. -/
def IsPrefixKDominant (k : ℕ) (z : List (SignedLetter k)) : Prop :=
  IsKDominant k z ∧ ∀ p : List (SignedLetter k), p ≠ [] → p <+: z → IsKDominant k p
theorem isPrefixKDominant_def (k : ℕ) : IsPrefixKDominant k = fun z ↦
    IsKDominant k z ∧ ∀ p : List (SignedLetter k), p ≠ [] → p <+: z → IsKDominant k p := by rfl
@[grind =] theorem isPrefixKDominant_iff (k : ℕ) (z : List (SignedLetter k)) :
    IsPrefixKDominant k z ↔
      IsKDominant k z ∧ ∀ p : List (SignedLetter k), p ≠ [] → p <+: z → IsKDominant k p := by rfl
instance instDecidableIsPrefixKDominant (k : ℕ) (z : List (SignedLetter k)) :
    Decidable (IsPrefixKDominant k z) :=
  decidable_of_iff (IsKDominant k z ∧ ∀ p ∈ z.inits, p ≠ [] → IsKDominant k p) <| by
    rw [isPrefixKDominant_iff]
    exact ⟨fun ⟨hz, hp⟩ ↦ ⟨hz, fun p hne hpre ↦ hp p ((List.mem_inits p z).mpr hpre) hne⟩,
      fun ⟨hz, hp⟩ ↦ ⟨hz, fun p hmem hne ↦ hp p hne ((List.mem_inits p z).mp hmem)⟩⟩
@[simp] theorem not_isPrefixKDominant_nil (k : ℕ) : ¬ IsPrefixKDominant k [] := by
  simp [isPrefixKDominant_iff]
theorem IsPrefixKDominant.of_prefix {k : ℕ} {p z : List (SignedLetter k)}
    (hz : IsPrefixKDominant k z) (hpne : p ≠ []) (hp : p <+: z) : IsPrefixKDominant k p := by
  rcases (isPrefixKDominant_iff k z).mp hz with ⟨_, hall⟩
  exact (isPrefixKDominant_iff k p).mpr
    ⟨hall p hpne hp, fun q hqne hqp ↦ hall q hqne (hqp.trans hp)⟩
@[simp, grind =] theorem isKDominant_singleton_iff (k : ℕ) (a : SignedLetter k) :
    IsKDominant k [a] ↔ a = topPos k ∨ a = topNeg k := by
  rw [isKDominant_iff]; rcases a with ⟨j, _ | _⟩ <;> simp [Fin.ext_iff] <;> omega
/-- The only words of length $1$ over $\Gamma_k$ that are $k$-dominant are $k^+$ and $k^-$. -/
theorem isKDominant_of_length_eq_one_iff (k : ℕ) {z : List (SignedLetter k)} (hz : z.length = 1) :
    IsKDominant k z ↔ z = [topPos k] ∨ z = [topNeg k] := by
  rcases List.length_eq_one_iff.mp hz with ⟨a, rfl⟩; simp
@[simp, grind =] theorem isPrefixKDominant_singleton_iff (k : ℕ) (a : SignedLetter k) :
    IsPrefixKDominant k [a] ↔ a = topPos k ∨ a = topNeg k := by
  rw [isPrefixKDominant_iff, isKDominant_singleton_iff]
  refine ⟨And.left, fun ha ↦ ⟨ha, fun p hpne ⟨t, ht⟩ ↦ ?_⟩⟩
  rcases p with _ | ⟨b, p'⟩; · exact absurd rfl hpne
  rcases List.cons.inj ht with ⟨rfl, hp'⟩
  rw [(List.append_eq_nil_iff.mp hp').1]; exact (isKDominant_singleton_iff k b).mpr ha

/-- For $k \ge 1$ and $z \in \{0^+, 0^-, k^+, k^-\}^*$, `posBalance` reduces to
$|z|_{k^+} - k\,|z|_{0^-} + |z|_{0^+}$. -/
theorem posBalance_eq_of_mem_zero_or_last {k : ℕ} (hk : 1 ≤ k) {z : List (SignedLetter k)}
    (hz : ∀ a ∈ z, a.1 = 0 ∨ a.1 = Fin.last k) : posBalance k z =
      ↑(letterCount z (topPos k)) - (k : ℤ) * ↑(letterCount z (negLetter k 0)) +
        ↑(letterCount z (posLetter k 0)) := by
  have hne : (0 : Fin (k + 1)) ≠ Fin.last k := fun h ↦ by
    have := congrArg Fin.val h; simp at this; omega
  induction z with
  | nil => simp
  | cons a z ih =>
    have ih' := ih fun b hb ↦ hz b (List.mem_cons_of_mem a hb)
    rcases a with ⟨j, _ | _⟩ <;> rcases hz _ List.mem_cons_self with rfl | rfl <;>
      simp [ih', hne, hne.symm] <;> ring
/-- For $k \ge 1$ and $z \in \{0^+, 0^-, k^+, k^-\}^*$, `negBalance` reduces to
$|z|_{k^-} - k\,|z|_{0^+} + |z|_{0^-}$. -/
theorem negBalance_eq_of_mem_zero_or_last {k : ℕ} (hk : 1 ≤ k) {z : List (SignedLetter k)}
    (hz : ∀ a ∈ z, a.1 = 0 ∨ a.1 = Fin.last k) : negBalance k z =
      ↑(letterCount z (topNeg k)) - (k : ℤ) * ↑(letterCount z (posLetter k 0)) +
        ↑(letterCount z (negLetter k 0)) := by
  have hz' : ∀ a ∈ z.map swapPol, a.1 = 0 ∨ a.1 = Fin.last k := by
    intro a ha; rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩; exact hz b hb
  rw [negBalance_eq_posBalance_map_swapPol, posBalance_eq_of_mem_zero_or_last hk hz']
  simp only [letterCount_map_swapPol]; rfl
theorem posBalance_one (z : List (SignedLetter 1)) : posBalance 1 z =
    ↑(letterCount z (topPos 1)) - ↑(letterCount z (negLetter 1 0)) +
      ↑(letterCount z (posLetter 1 0)) := by
  refine (posBalance_eq_of_mem_zero_or_last le_rfl fun ⟨⟨v, _⟩, _⟩ _ ↦ ?_).trans (by simp)
  rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> simp [Fin.last]
theorem negBalance_one (z : List (SignedLetter 1)) : negBalance 1 z =
    ↑(letterCount z (topNeg 1)) - ↑(letterCount z (posLetter 1 0)) +
      ↑(letterCount z (negLetter 1 0)) := by
  refine (negBalance_eq_of_mem_zero_or_last le_rfl fun ⟨⟨v, _⟩, _⟩ _ ↦ ?_).trans (by simp)
  rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> simp [Fin.last]

/-! ### Formal power series $F_k$ and language $L(H_k^{\mathrm{sign}})$ -/

/-- A noncommutative formal power series with $\mathbb{N}$ coefficients over alphabet `α`. -/
abbrev FormalPowerSeries (α : Type*) := List α → ℕ
/-- The signed Hammersley formal power series $F_k$, counting trajectories evaluating to $w$. -/
def signedHammersleySeries (k : ℕ) : FormalPowerSeries (SignedLetter k) :=
  fun w ↦ if w = [] then 0
    else (Finset.univ.filter fun t : SignedHammersleyTraj w.length ↦ evalSignedTraj k t = w).card
theorem signedHammersleySeries_def (k : ℕ) : signedHammersleySeries k = fun w ↦
    if w = [] then 0 else
      (Finset.univ.filter fun t : SignedHammersleyTraj w.length ↦
        evalSignedTraj k t = w).card := by rfl
@[grind =] theorem signedHammersleySeries_apply (k : ℕ) (w : List (SignedLetter k)) :
    signedHammersleySeries k w = if w = [] then 0 else
      (Finset.univ.filter fun t : SignedHammersleyTraj w.length ↦
        evalSignedTraj k t = w).card := by rfl
theorem signedHammersleySeries_of_ne_nil (k : ℕ) {w : List (SignedLetter k)} (hw : w ≠ []) :
    signedHammersleySeries k w =
      (Finset.univ.filter fun t : SignedHammersleyTraj w.length ↦ evalSignedTraj k t = w).card := by
  simp [signedHammersleySeries_apply, hw]
@[simp, grind =] theorem signedHammersleySeries_nil (k : ℕ) :
    signedHammersleySeries k [] = 0 := by rfl
@[simp, grind =] theorem signedHammersleySeries_singleton_top (k : ℕ) (pol : Bool) :
    signedHammersleySeries k [topLetter k pol] = 1 := by
  rw [signedHammersleySeries_of_ne_nil k (by simp)]
  suffices hS : (Finset.univ.filter fun t : SignedHammersleyTraj 1 ↦
      evalSignedTraj k t = [topLetter k pol]) = {(fun _ ↦ (0, pol) : SignedHammersleyTraj 1)} from
    (congrArg Finset.card hS).trans (Finset.card_singleton _)
  ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, evalSignedTraj_one,
    List.cons.injEq, and_true, Prod.mk.injEq, Finset.mem_singleton]
  refine ⟨fun hpol ↦ funext fun i ↦ ?_, fun ht ↦ ht ▸ rfl⟩
  have hi : i = 0 := Subsingleton.elim i 0; subst hi; rcases hp : t 0 with ⟨⟨v, _⟩, b⟩
  have hb : b = pol := by simpa [hp] using hpol
  have hv0 : v = 0 := by omega
  subst hb hv0; rfl
@[simp, grind =] theorem signedHammersleySeries_pos_iff_inSignedHammersleyProcess (k : ℕ)
    (w : List (SignedLetter k)) :
    0 < signedHammersleySeries k w ↔ InSignedHammersleyProcess k w := by
  by_cases hw : w = []
  · subst hw; simp
  · rw [signedHammersleySeries_of_ne_nil k hw, Finset.card_pos, Finset.filter_nonempty_iff,
      inSignedHammersleyProcess_iff_exists_traj_length]; simp [hw]

/-- One-step trajectory-choice recurrence for $F_k(w)$ when $|w| \ge 2$. -/
theorem signedHammersleySeries_eq_sum_traj_step (k : ℕ) {w : List (SignedLetter k)}
    (hw : 2 ≤ w.length) : signedHammersleySeries k w =
      ∑ p : SignedHammersleyTraj (w.length - 1) × SignedHammersleyStepChoice (w.length - 1),
        if signedHammersleyStep k (evalSignedTraj k p.1) (p.2.1.cast (by simp)) p.2.2 = w
        then 1 else 0 := by
  rw [signedHammersleySeries_of_ne_nil k (List.length_pos_iff.mp (by omega)), Finset.card_filter]
  rcases w with _ | ⟨a, _ | ⟨b, w'⟩⟩; · simp at hw
  · simp at hw
  · dsimp only [List.length_cons, Nat.add_sub_cancel]
    rw [← Equiv.sum_comp (trajSnocEquiv (w'.length + 1))]
    exact Fintype.sum_congr _ _ fun p ↦ by rw [trajSnocEquiv_apply, evalSignedTraj_snoc]

private theorem signedHammersleySeries_eq_card_of_length (k : ℕ) {z : List (SignedLetter k)}
    {m : ℕ} (hm : 1 ≤ m) (hz : z.length = m) : signedHammersleySeries k z =
      (Finset.univ.filter fun t : SignedHammersleyTraj m ↦ evalSignedTraj k t = z).card := by
  subst hz; exact signedHammersleySeries_of_ne_nil k (List.length_pos_iff.mp hm)

/-- Fiberwise preimage recurrence for $F_k(w)$ over words of length $|w| - 1$ when $|w| \ge 2$. -/
theorem signedHammersleySeries_eq_sum_preimages (k : ℕ) {w : List (SignedLetter k)}
    (hw : 2 ≤ w.length) : signedHammersleySeries k w =
      ∑ f : Fin (w.length - 1) → SignedLetter k,
        ∑ c : SignedHammersleyStepChoice (w.length - 1),
          if signedHammersleyStep k (List.ofFn f) (c.1.cast (by simp)) c.2 = w
          then signedHammersleySeries k (List.ofFn f) else 0 := by
  rw [signedHammersleySeries_eq_sum_traj_step k hw, Fintype.sum_prod_type]
  let toTuple : SignedHammersleyTraj (w.length - 1) → (Fin (w.length - 1) → SignedLetter k) :=
    fun t i ↦ (evalSignedTraj k t)[i.val]'(by simp)
  have hofFn (t : SignedHammersleyTraj (w.length - 1)) :
      List.ofFn (toTuple t) = evalSignedTraj k t :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp [toTuple]
  rw [← Finset.sum_fiberwise_of_maps_to (g := toTuple) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hcard : signedHammersleySeries k (List.ofFn f) =
      (Finset.univ.filter fun t : SignedHammersleyTraj (w.length - 1) ↦ toTuple t = f).card := by
    rw [signedHammersleySeries_eq_card_of_length k (by omega) List.length_ofFn]
    refine congrArg Finset.card (Finset.ext fun t ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ht ↦ List.ofFn_injective (by rw [hofFn, ht]), fun h ↦ h ▸ (hofFn t).symm⟩
  have hstep (t : SignedHammersleyTraj (w.length - 1))
      (ht : t ∈ Finset.univ.filter fun t ↦ toTuple t = f) :
      signedHammersleyStep k (evalSignedTraj k t) (c.1.cast (by simp)) c.2 =
        signedHammersleyStep k (List.ofFn f) (c.1.cast (by simp)) c.2 := by
    have htf : evalSignedTraj k t = List.ofFn f := by rw [← (Finset.mem_filter.mp ht).2, hofFn]
    simp only [signedHammersleyStep_apply, Fin.val_cast, htf]
  rw [Finset.sum_congr rfl fun t ht ↦ by rw [hstep t ht], Finset.sum_const, hcard]
  split_ifs <;> simp

/-- The signed Hammersley language $L(H_k^{\mathrm{sign}})$, defined as the support of $F_k$. -/
def signedHammersleyLanguage (k : ℕ) : Language (SignedLetter k) :=
  {w | 0 < signedHammersleySeries k w}
theorem signedHammersleyLanguage_def (k : ℕ) :
    signedHammersleyLanguage k = {w | 0 < signedHammersleySeries k w} := by rfl
theorem mem_signedHammersleyLanguage_iff_series_pos (k : ℕ) (w : List (SignedLetter k)) :
    w ∈ signedHammersleyLanguage k ↔ 0 < signedHammersleySeries k w := by rfl
@[simp, grind =] theorem mem_signedHammersleyLanguage_iff (k : ℕ) (w : List (SignedLetter k)) :
    w ∈ signedHammersleyLanguage k ↔ InSignedHammersleyProcess k w :=
  signedHammersleySeries_pos_iff_inSignedHammersleyProcess k w

end Papers.arxiv_2405_14275
