module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengmeng Gao, Dun Zhou, "Dynamics of a
   class of time-period strongly 2-cooperative system: Integer-valued Lyapunov function and
   embedding property of limit sets", arXiv:2401.08137, https://arxiv.org/abs/2401.08137, DOI:
   https://doi.org/10.1016/j.jde.2025.01.004. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CyclicPartition

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic

/-!
# Cyclic Indexing, Feedback Signs, and Reversal Symmetry

This module provides the discrete `Fin n` cyclic arithmetic, cyclic feedback sign vector
$\delta = (-1, 1, \dots, 1)$, odd-dimensional ceiling $\tilde{n}$, and index-reversal involution
used throughout the integer-valued Lyapunov function and cyclic-feedback formalization.

## Main declarations

- `Papers.arxiv_2401_08137.finLast`, `Papers.arxiv_2401_08137.cyclicAdd`: canonical last
  index $n - 1$ and $k$-step cyclic addition on `Fin n`.
- `Papers.arxiv_2401_08137.feedbackSign`: cyclic sign vector $\delta_0 = -1$ and $\delta_i = 1$
  for $i \ne 0$, with product `prod_feedbackSign : (∏ i : Fin n, feedbackSign i) = -1`.
- `Papers.arxiv_2401_08137.tildeN`: largest odd integer $\le n$.
- `Papers.arxiv_2401_08137.reversePerm`: reversal involution $i \mapsto n - 1 - i$ intertwining
  `ODE.cyclicNext`, `ODE.cyclicPrev`, and `feedbackSign`.

## Source correspondence

Corresponds to notation and Section 3 sign-symmetry setup in
`main.tex` (L192–201, L347–391): `feedbackSign` ($\delta_i$),
`tildeN` ($\tilde{n}$), and `reversePerm`.
-/

public section

namespace Papers.arxiv_2401_08137

section CyclicHelpers

section NeZeroHelpers

variable {n : ℕ} [NeZero n]

/-- The canonical last index `n - 1 : Fin n`. -/
def finLast : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩

/-- Defining equality for `finLast`. -/
theorem finLast_def : (finLast (n := n)) = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := (rfl)

@[simp]
theorem finLast_val : (finLast (n := n)).val = n - 1 := (rfl)

/-- Cyclic addition on `Fin n`: `i ↦ (i + k) mod n`. -/
def cyclicAdd (i : Fin n) (k : ℕ) : Fin n :=
  ⟨(i.val + k) % n, Nat.mod_lt _ (NeZero.pos n)⟩

/-- Defining equality for `cyclicAdd`. -/
theorem cyclicAdd_def (i : Fin n) (k : ℕ) :
    cyclicAdd i k = ⟨(i.val + k) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := (rfl)

@[simp, grind =]
theorem cyclicAdd_val (i : Fin n) (k : ℕ) : (cyclicAdd i k).val = (i.val + k) % n := (rfl)

@[simp, grind =]
theorem cyclicAdd_zero (i : Fin n) : cyclicAdd i 0 = i := by
  ext
  simp [cyclicAdd_val, Nat.mod_eq_of_lt i.isLt]

@[grind =]
theorem cyclicAdd_one (i : Fin n) : cyclicAdd i 1 = ODE.cyclicNext i := by
  ext
  simp [cyclicAdd_val, ODE.cyclicNext_val]

@[simp]
theorem cyclicAdd_succ (i : Fin n) (k : ℕ) :
    cyclicAdd i (k + 1) = ODE.cyclicNext (cyclicAdd i k) := by
  ext
  rw [cyclicAdd_val, ODE.cyclicNext_val, cyclicAdd_val, Nat.mod_add_mod, add_assoc]

theorem cyclicAdd_add (i : Fin n) (a b : ℕ) :
    cyclicAdd (cyclicAdd i a) b = cyclicAdd i (a + b) := by
  ext
  rw [cyclicAdd_val, cyclicAdd_val, cyclicAdd_val, Nat.mod_add_mod, add_assoc]

theorem cyclicAdd_eq_iterate_cyclicNext (i : Fin n) (k : ℕ) :
    cyclicAdd i k = ODE.cyclicNext^[k] i := by
  induction k with
  | zero => simp
  | succ k ih => rw [cyclicAdd_succ, Function.iterate_succ_apply', ← ih]

theorem cyclicPrev_eq_of_pos {i : Fin n} (h : 0 < i.val) :
    ODE.cyclicPrev i = ⟨i.val - 1, by omega⟩ := by
  ext
  have hi := i.isLt
  have h1 : i.val + n - 1 = (i.val - 1) + n := by omega
  rw [ODE.cyclicPrev_val, h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

@[simp]
theorem cyclicPrev_zero : ODE.cyclicPrev (0 : Fin n) = finLast := by
  ext
  have hn := NeZero.pos n
  simp [ODE.cyclicPrev_val, Nat.mod_eq_of_lt (Nat.sub_lt hn Nat.one_pos)]

@[simp]
theorem cyclicNext_last : ODE.cyclicNext (finLast (n := n)) = 0 := by
  ext
  have hn := NeZero.pos n
  have h1 : n - 1 + 1 = n := by omega
  simp [ODE.cyclicNext_val, h1]

theorem cyclicNext_zero (hn : 2 ≤ n) :
    ODE.cyclicNext (0 : Fin n) = ⟨1, by omega⟩ := by
  ext
  simp [ODE.cyclicNext_val, Nat.mod_eq_of_lt (by omega : 1 < n)]

theorem cyclicNext_eq_zero_iff (i : Fin n) : ODE.cyclicNext i = 0 ↔ i = finLast := by
  constructor
  · intro h
    have := congrArg ODE.cyclicPrev h
    rwa [ODE.cyclicPrev_cyclicNext, cyclicPrev_zero] at this
  · rintro rfl
    exact cyclicNext_last

theorem cyclicPrev_eq_last_iff (i : Fin n) : ODE.cyclicPrev i = finLast ↔ i = 0 := by
  constructor
  · intro h
    have := congrArg ODE.cyclicNext h
    rwa [ODE.cyclicNext_cyclicPrev, cyclicNext_last] at this
  · rintro rfl
    exact cyclicPrev_zero

theorem cyclicNext_ne_self (hn : 2 ≤ n) (i : Fin n) : ODE.cyclicNext i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [ODE.cyclicNext_val] at hv
  have hi := i.isLt
  by_cases hlt : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have heq : i.val + 1 = n := by omega
    rw [heq, Nat.mod_self] at hv; omega

theorem cyclicPrev_ne_self (hn : 2 ≤ n) (i : Fin n) : ODE.cyclicPrev i ≠ i := by
  intro h
  have := congrArg ODE.cyclicNext h
  rw [ODE.cyclicNext_cyclicPrev] at this
  exact cyclicNext_ne_self hn i this.symm

theorem cyclicNext_ne_cyclicPrev (hn : 3 ≤ n) (i : Fin n) :
    ODE.cyclicNext i ≠ ODE.cyclicPrev i := by
  intro h
  have hv := congrArg Fin.val (congrArg ODE.cyclicNext h)
  rw [ODE.cyclicNext_cyclicPrev, ODE.cyclicNext_val, ODE.cyclicNext_val] at hv
  rw [Nat.mod_add_mod, add_assoc] at hv
  have hi := i.isLt
  by_cases hlt : i.val + 2 < n
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have hsub : (i.val + 2) % n = i.val + 2 - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hsub] at hv; omega

/-- Transitivity of cyclic predecessor iteration on `Fin n`. -/
theorem exists_iterate_cyclicPrev (a b : Fin n) :
    ∃ k : ℕ, ODE.cyclicPrev^[k] a = b := by
  have hnext : ∃ k : ℕ, ODE.cyclicNext^[k] b = a := by
    refine ⟨(a.val + n - b.val) % n, ?_⟩
    rw [← cyclicAdd_eq_iterate_cyclicNext]; ext; rw [cyclicAdd_val]
    have ha := a.isLt; have hb := b.isLt; have hn := NeZero.pos n
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : b.val + (a.val + n - b.val) = a.val + n := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  obtain ⟨k, hk⟩ := hnext; refine ⟨k, ?_⟩; rw [← hk]; clear hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', ODE.cyclicPrev_cyclicNext]
    exact ih

end NeZeroHelpers

section GeneralHelpers

variable {n : ℕ}

/-- Cyclic feedback sign `δ_i`: `-1` at `i = 0` and `+1` for `i ≠ 0`. -/
def feedbackSign (i : Fin n) : ℝ :=
  if i.val = 0 then -1 else 1

/-- Defining equality for `feedbackSign`. -/
theorem feedbackSign_def (i : Fin n) :
    feedbackSign i = if i.val = 0 then -1 else 1 := (rfl)

@[simp, grind =]
theorem feedbackSign_zero [NeZero n] : feedbackSign (0 : Fin n) = -1 := by
  simp [feedbackSign_def]

@[simp, grind =]
theorem feedbackSign_of_ne_zero [NeZero n] {i : Fin n} (hi : i ≠ 0) :
    feedbackSign i = 1 := by
  have hval : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
  simp [feedbackSign_def, hval]

@[simp, grind =]
theorem feedbackSign_sq (i : Fin n) : feedbackSign i ^ 2 = 1 := by
  rw [feedbackSign_def]
  split_ifs <;> norm_num

@[simp, grind =]
theorem feedbackSign_mul_self (i : Fin n) : feedbackSign i * feedbackSign i = 1 := by
  rw [← sq, feedbackSign_sq]

theorem feedbackSign_mul_self_sq_eq {m : ℕ} (k : Fin m) (a : ℝ) :
    feedbackSign k * (feedbackSign k * a) * a = a ^ 2 := by
  calc feedbackSign k * (feedbackSign k * a) * a
      = (feedbackSign k * feedbackSign k) * (a * a) := by ring
    _ = a ^ 2 := by rw [feedbackSign_mul_self, one_mul, pow_two]

theorem feedbackSign_ne_zero (i : Fin n) : feedbackSign i ≠ 0 := by
  rw [feedbackSign_def]
  split_ifs <;> norm_num

@[simp, grind =]
theorem abs_feedbackSign (i : Fin n) : |feedbackSign i| = 1 := by
  rw [feedbackSign_def]
  split_ifs <;> norm_num

theorem prod_feedbackSign [NeZero n] : (∏ i : Fin n, feedbackSign i) = -1 := by
  rw [Finset.prod_eq_single (0 : Fin n)]
  · exact feedbackSign_zero
  · intro i _ hi
    exact feedbackSign_of_ne_zero hi
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem prod_feedbackSign_cyclicNext [NeZero n] :
    (∏ i : Fin n, feedbackSign (ODE.cyclicNext i)) = -1 := by
  have h := Equiv.prod_comp (ODE.cyclicNextEquiv n) (fun i : Fin n ↦ feedbackSign i)
  simpa [prod_feedbackSign] using h

theorem feedbackSign_mul_feedbackSign_next_two [NeZero n] (hn : n = 2) (k : Fin n) :
    feedbackSign k * feedbackSign (ODE.cyclicNext k) = -1 := by
  have hk_cases : k.val = 0 ∨ k.val = 1 := by have := k.isLt; omega
  rcases hk_cases with h0 | h1
  · have hk_eq : k = 0 := Fin.ext h0
    subst hk_eq
    have hnk_eq : ODE.cyclicNext (0 : Fin n) = ⟨1, by omega⟩ := cyclicNext_zero (by omega)
    have h1_ne : (⟨1, by omega⟩ : Fin n) ≠ 0 := fun h ↦ by
      have := congrArg Fin.val h; simp at this
    rw [feedbackSign_zero, hnk_eq, feedbackSign_of_ne_zero h1_ne]; ring
  · have hk_eq : k = ⟨1, by omega⟩ := Fin.ext h1
    have hnk_eq : ODE.cyclicNext k = 0 := by
      rw [cyclicNext_eq_zero_iff]; ext; simp [finLast_val, hn, h1]
    have h1_ne : (⟨1, by omega⟩ : Fin n) ≠ 0 := fun h ↦ by
      have := congrArg Fin.val h; simp at this
    rw [hnk_eq, hk_eq, feedbackSign_of_ne_zero h1_ne, feedbackSign_zero]; ring

/-- The largest odd integer `≤ n`: `n` if `n` is odd, and `n - 1` if `n` is even. -/
def tildeN (k : ℕ) : ℕ :=
  if Odd k then k else k - 1

/-- Defining equality for `tildeN`. -/
theorem tildeN_def (k : ℕ) : tildeN k = if Odd k then k else k - 1 := (rfl)

theorem tildeN_le (k : ℕ) : tildeN k ≤ k := by
  rw [tildeN_def]
  split_ifs <;> omega

theorem odd_tildeN [NeZero n] : Odd (tildeN n) := by
  have hn : 1 ≤ n := NeZero.pos n
  rw [tildeN_def]
  split_ifs with h
  · exact h
  · rw [Nat.not_odd_iff_even] at h
    rcases h with ⟨m, hm⟩
    refine ⟨m - 1, ?_⟩
    omega

theorem le_tildeN_of_odd_le {k m : ℕ} (hodd : Odd m) (hle : m ≤ k) : m ≤ tildeN k := by
  rw [tildeN_def]
  split_ifs with hk
  · exact hle
  · have hne : m ≠ k := fun h ↦ hk (h ▸ hodd)
    omega

/-- Index-reversal involution `i ↦ n - 1 - i` on `Fin n`. -/
def reversePerm (m : ℕ) : Equiv.Perm (Fin m) where
  toFun i := ⟨m - 1 - i.val, by omega⟩
  invFun i := ⟨m - 1 - i.val, by omega⟩
  left_inv i := by ext; simp; omega
  right_inv i := by ext; simp; omega

@[simp, grind =]
theorem reversePerm_val (m : ℕ) (i : Fin m) : (reversePerm m i).val = m - 1 - i.val := (rfl)

@[simp, grind =]
theorem reversePerm_symm (m : ℕ) : (reversePerm m).symm = reversePerm m := (rfl)

@[simp, grind =]
theorem reversePerm_reversePerm (m : ℕ) (i : Fin m) : reversePerm m (reversePerm m i) = i := by
  ext; simp; omega

@[simp]
theorem reversePerm_zero [NeZero n] : reversePerm n (0 : Fin n) = finLast := by
  ext; simp [finLast_val]

@[simp]
theorem reversePerm_last [NeZero n] : reversePerm n (finLast (n := n)) = 0 := by
  ext; simp [finLast_val]

theorem reversePerm_cyclicNext [NeZero n] (i : Fin n) :
    reversePerm n (ODE.cyclicNext i) = ODE.cyclicPrev (reversePerm n i) := by
  ext
  have hi := i.isLt
  by_cases hlt : i.val + 1 < n
  · rw [reversePerm_val, ODE.cyclicNext_val, Nat.mod_eq_of_lt hlt, ODE.cyclicPrev_val,
      reversePerm_val]
    have h1 : n - 1 - i.val + n - 1 = (n - 1 - (i.val + 1)) + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · have heq : i.val + 1 = n := by omega
    rw [reversePerm_val, ODE.cyclicNext_val, heq, Nat.mod_self, ODE.cyclicPrev_val,
      reversePerm_val]
    have h1 : n - 1 - i.val = 0 := by omega
    rw [h1, zero_add, Nat.mod_eq_of_lt (by omega), Nat.sub_zero]

theorem reversePerm_cyclicPrev [NeZero n] (i : Fin n) :
    reversePerm n (ODE.cyclicPrev i) = ODE.cyclicNext (reversePerm n i) := by
  have h := congrArg (reversePerm n) (reversePerm_cyclicNext (reversePerm n i))
  simpa using h.symm

theorem feedbackSign_reversePerm [NeZero n] (i : Fin n) :
    feedbackSign (reversePerm n i) = feedbackSign (ODE.cyclicNext i) := by
  rw [feedbackSign_def, feedbackSign_def]
  have hiff : (reversePerm n i).val = 0 ↔ (ODE.cyclicNext i).val = 0 := by
    have h1 : (reversePerm n i).val = 0 ↔ i = finLast := by
      constructor
      · intro h; ext; rw [reversePerm_val] at h; rw [finLast_val]; omega
      · rintro rfl; simp
    have h2 : (ODE.cyclicNext i).val = 0 ↔ i = finLast := by
      rw [← cyclicNext_eq_zero_iff]
      exact ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
    exact h1.trans h2.symm
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rfl

theorem feedbackSign_cyclicNext_reversePerm [NeZero n] (i : Fin n) :
    feedbackSign (ODE.cyclicNext (reversePerm n i)) = feedbackSign i := by
  rw [← reversePerm_cyclicPrev, feedbackSign_reversePerm, ODE.cyclicNext_cyclicPrev]

end GeneralHelpers

end CyclicHelpers

end Papers.arxiv_2401_08137
