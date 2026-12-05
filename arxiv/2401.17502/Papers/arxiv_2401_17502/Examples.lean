module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Mark L. Lewis and Shannon M. Tefft, "The Period of Ducci
Cycles on \mathbb{Z}_{2^l} for Tuples of Length 2^k", arXiv:2401.17502 (August
2024 source), https://arxiv.org/abs/2401.17502. Original paper copyright (c) 2024
the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2401_17502/README.md. -/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2401_17502.Defs

import Mathlib.Tactic.Ring

/-!
# Concrete Ducci Sequence Examples on $\mathbb{Z}_4^3$ and $\mathbb{Z}_4^2$

Formalization of the concrete examples and transition-graph properties in Sections 1 and 2 of
Mark L. Lewis and Shannon M. Tefft, *The Period of Ducci Cycles on $\mathbb{Z}_{2^l}$ for Tuples
of Length $2^k$* (`main.tex`, `arXiv:2401.17502`, August 2024).

## Main declarations

- **Concrete tuples in $\mathbb{Z}_4^3$**:
  `Ducci.tuple313`, `Ducci.tuple002`, `Ducci.tuple022`, `Ducci.tuple202`, `Ducci.tuple220`,
  `Ducci.tuple131`.
- **$\mathbb{Z}_4^3$ transitions, predecessors, cycles, lengths, and periods**:
  `Ducci.ducciHom_tuple313`, `Ducci.ducciHom_tuple131`, `Ducci.ducciHom_tuple002`,
  `Ducci.ducciHom_tuple022`, `Ducci.ducciHom_tuple202`, `Ducci.ducciHom_tuple220`,
  `Ducci.not_exists_ducciHom_eq_tuple313`, `Ducci.not_exists_ducciHom_eq_tuple131`,
  `Ducci.ducciHom_eq_tuple002_iff`, `Ducci.iterate_tuple313_ne_tuple131`,
  `Ducci.ducciCycle_tuple313`, `Ducci.ducciCycle_tuple131_eq_tuple313`,
  `Ducci.ducciLen_tuple313`, `Ducci.ducciLen_tuple002`, `Ducci.ducciLen_tuple022`,
  `Ducci.ducciLen_tuple131`, `Ducci.ducciPer_tuple313`, `Ducci.ducciPer_tuple131`,
  `Ducci.ducciPer_tuple022`, `Ducci.ducciPer_tuple002`, `Ducci.ducciPer_tuple202`,
  `Ducci.ducciPer_tuple220`.
- **Concrete tuples and dynamics in $\mathbb{Z}_4^2$ (and $\mathbb{Z}_2^4$ comparison)**:
  `Ducci.tuple23`, `Ducci.tuple13`, `Ducci.iterate_three_ducciHom_two_four`,
  `Ducci.vanishes_two_four`, `Ducci.ducciMaxLen_two_four`, `Ducci.ducciMaxPer_two_four`,
  `Ducci.ducciLen_tuple23`, `Ducci.ducciLen_tuple13`, `Ducci.ducciPer_tuple23`,
  `Ducci.ducciPer_tuple13`, `Ducci.not_exists_ducciHom_eq_tuple23`,
  `Ducci.not_exists_ducciHom_eq_tuple13`, `Ducci.ducciMaxLen_four_two`,
  `Ducci.ducciMaxLen_four_two_ne_three`.

## Source correspondence

- Section 1 (`\label{introduction}`, line 69) and Section 2 (`\label{Background}`, lines 115–153,
  Figure `\ref{n_odd_figure}`): the $\mathbb{Z}_4^3$ transition chain starting from $(3, 1, 3)$ and
  $(1, 3, 1)$, non-existence of predecessors for $(3, 1, 3)$ and $(1, 3, 1)$, exact predecessors
  of $(0, 0, 2)$, shared Ducci cycle $\{(0, 2, 2), (2, 0, 2), (2, 2, 0)\}$, lengths
  $\mathrm{Len}(3, 1, 3) = 2$, $\mathrm{Len}(0, 0, 2) = 1$, $\mathrm{Len}(0, 2, 2) = 0$, and
  period $3$.
- Section 2 (`\label{Background}`, lines 155–200, Figure `\ref{n_even_figure}`): vanishing of all
  tuples in $\mathbb{Z}_4^2$, $L_4(2) = 3$, $P_4(2) = 1$, non-existence of predecessors for
  $(2, 3)$ and $(1, 3)$, and $\mathrm{Len}(2, 3) = 3$, $\mathrm{Len}(1, 3) = 1$.

## Formalization Notes

- Section 2 (`main.tex`, `arXiv:2401.17502`, August 2024 source,
  line 200): in the commentary on Figure `\ref{n_even_figure}` for $\mathbb{Z}_4^2$, the text
  writes `$L_2(4) = 3$`, swapping the subscript $m = 4$ and tuple length $n = 2$. Under the
  paper's definition $L_m(n) = \mathrm{Len}(0, \dots, 0, 1)$ on $\mathbb{Z}_m^n$ (line 79), the
  $\mathbb{Z}_4^2$ value is $L_4(2) = 3$ (`Ducci.ducciMaxLen_two_four`), whereas on
  $\mathbb{Z}_2^4$ one has $L_2(4) = 4 \ne 3$ (`Ducci.ducciMaxLen_four_two`,
  `Ducci.ducciMaxLen_four_two_ne_three`).
-/

@[expose] public section

namespace Ducci

section ZMod4Length3

/-- The tuple $(3, 1, 3) \in \mathbb{Z}_4^3$. -/
def tuple313 : Fin 3 → ZMod 4 := ![3, 1, 3]

/-- Definitional equality for `Ducci.tuple313`. -/
lemma tuple313_def : tuple313 = ![3, 1, 3] := rfl

/-- Simp characterization of coordinates of `Ducci.tuple313`. -/
@[simp, grind =]
lemma tuple313_apply (i : Fin 3) : tuple313 i = ![3, 1, 3] i := rfl

/-- The tuple $(0, 0, 2) \in \mathbb{Z}_4^3$. -/
def tuple002 : Fin 3 → ZMod 4 := ![0, 0, 2]

/-- Definitional equality for `Ducci.tuple002`. -/
lemma tuple002_def : tuple002 = ![0, 0, 2] := rfl

/-- Simp characterization of coordinates of `Ducci.tuple002`. -/
@[simp, grind =]
lemma tuple002_apply (i : Fin 3) : tuple002 i = ![0, 0, 2] i := rfl

/-- The tuple $(0, 2, 2) \in \mathbb{Z}_4^3$. -/
def tuple022 : Fin 3 → ZMod 4 := ![0, 2, 2]

/-- Definitional equality for `Ducci.tuple022`. -/
lemma tuple022_def : tuple022 = ![0, 2, 2] := rfl

/-- Simp characterization of coordinates of `Ducci.tuple022`. -/
@[simp, grind =]
lemma tuple022_apply (i : Fin 3) : tuple022 i = ![0, 2, 2] i := rfl

/-- The tuple $(2, 0, 2) \in \mathbb{Z}_4^3$. -/
def tuple202 : Fin 3 → ZMod 4 := ![2, 0, 2]

/-- Definitional equality for `Ducci.tuple202`. -/
lemma tuple202_def : tuple202 = ![2, 0, 2] := rfl

/-- Simp characterization of coordinates of `Ducci.tuple202`. -/
@[simp, grind =]
lemma tuple202_apply (i : Fin 3) : tuple202 i = ![2, 0, 2] i := rfl

/-- The tuple $(2, 2, 0) \in \mathbb{Z}_4^3$. -/
def tuple220 : Fin 3 → ZMod 4 := ![2, 2, 0]

/-- Definitional equality for `Ducci.tuple220`. -/
lemma tuple220_def : tuple220 = ![2, 2, 0] := rfl

/-- Simp characterization of coordinates of `Ducci.tuple220`. -/
@[simp, grind =]
lemma tuple220_apply (i : Fin 3) : tuple220 i = ![2, 2, 0] i := rfl

/-- The tuple $(1, 3, 1) \in \mathbb{Z}_4^3$. -/
def tuple131 : Fin 3 → ZMod 4 := ![1, 3, 1]

/-- Definitional equality for `Ducci.tuple131`. -/
lemma tuple131_def : tuple131 = ![1, 3, 1] := rfl

/-- Simp characterization of coordinates of `Ducci.tuple131`. -/
@[simp, grind =]
lemma tuple131_apply (i : Fin 3) : tuple131 i = ![1, 3, 1] i := rfl

private lemma ducciHom_vec3_eq {a b c d e f : ZMod 4}
    (h0 : a + b = d) (h1 : b + c = e) (h2 : c + a = f) :
    ducciHom 3 (ZMod 4) ![a, b, c] = ![d, e, f] := by
  ext i
  rw [ducciHom_apply]
  fin_cases i
  · simpa using h0
  · simpa using h1
  · simpa using h2

/-- `D(3, 1, 3) = (0, 0, 2)` in $\mathbb{Z}_4^3$. -/
theorem ducciHom_tuple313 : ducciHom 3 (ZMod 4) tuple313 = tuple002 := by
  rw [tuple313_def, tuple002_def]
  exact ducciHom_vec3_eq (by decide) (by decide) (by decide)

/-- `D(1, 3, 1) = (0, 0, 2)` in $\mathbb{Z}_4^3$. -/
theorem ducciHom_tuple131 : ducciHom 3 (ZMod 4) tuple131 = tuple002 := by
  rw [tuple131_def, tuple002_def]
  exact ducciHom_vec3_eq (by decide) (by decide) (by decide)

/-- `D(0, 0, 2) = (0, 2, 2)` in $\mathbb{Z}_4^3$. -/
theorem ducciHom_tuple002 : ducciHom 3 (ZMod 4) tuple002 = tuple022 := by
  rw [tuple002_def, tuple022_def]
  exact ducciHom_vec3_eq (by decide) (by decide) (by decide)

/-- `D(0, 2, 2) = (2, 0, 2)` in $\mathbb{Z}_4^3$. -/
theorem ducciHom_tuple022 : ducciHom 3 (ZMod 4) tuple022 = tuple202 := by
  rw [tuple022_def, tuple202_def]
  exact ducciHom_vec3_eq (by decide) (by decide) (by decide)

/-- `D(2, 0, 2) = (2, 2, 0)` in $\mathbb{Z}_4^3$. -/
theorem ducciHom_tuple202 : ducciHom 3 (ZMod 4) tuple202 = tuple220 := by
  rw [tuple202_def, tuple220_def]
  exact ducciHom_vec3_eq (by decide) (by decide) (by decide)

/-- `D(2, 2, 0) = (0, 2, 2)` in $\mathbb{Z}_4^3$. -/
theorem ducciHom_tuple220 : ducciHom 3 (ZMod 4) tuple220 = tuple022 := by
  rw [tuple220_def, tuple022_def]
  exact ducciHom_vec3_eq (by decide) (by decide) (by decide)

private lemma vec3_ne_of_zero {a b c d e f : ZMod 4} (h : a ≠ d) :
    (![a, b, c] : Fin 3 → ZMod 4) ≠ ![d, e, f] :=
  fun hxy ↦ h (by simpa using congrFun hxy 0)

private lemma vec3_ne_of_one {a b c d e f : ZMod 4} (h : b ≠ e) :
    (![a, b, c] : Fin 3 → ZMod 4) ≠ ![d, e, f] :=
  fun hxy ↦ h (by simpa using congrFun hxy 1)

private lemma tuple022_ne_tuple202 : tuple022 ≠ tuple202 := by
  rw [tuple022_def, tuple202_def]
  exact vec3_ne_of_zero (by decide)

private lemma tuple022_ne_tuple220 : tuple022 ≠ tuple220 := by
  rw [tuple022_def, tuple220_def]
  exact vec3_ne_of_zero (by decide)

private lemma tuple002_ne_tuple022 : tuple002 ≠ tuple022 := by
  rw [tuple002_def, tuple022_def]
  exact vec3_ne_of_one (by decide)

private lemma tuple002_ne_tuple202 : tuple002 ≠ tuple202 := by
  rw [tuple002_def, tuple202_def]
  exact vec3_ne_of_zero (by decide)

private lemma tuple002_ne_tuple220 : tuple002 ≠ tuple220 := by
  rw [tuple002_def, tuple220_def]
  exact vec3_ne_of_zero (by decide)

/-- The tuples $(3, 1, 3)$ and $(1, 3, 1)$ in $\mathbb{Z}_4^3$ are distinct. -/
theorem tuple313_ne_tuple131 : tuple313 ≠ tuple131 := by
  rw [tuple313_def, tuple131_def]
  exact vec3_ne_of_zero (by decide)

private lemma not_exists_ducciHom_of_sum_odd {u : Fin 3 → ZMod 4}
    (hu : 2 * (u 0 + u 1 + u 2) ≠ 0) :
    ¬ ∃ y, ducciHom 3 (ZMod 4) y = u := by
  rintro ⟨y, hy⟩
  have hsum : u 0 + u 1 + u 2 = 2 * (y 0 + y 1 + y 2) := by
    have h0 := congrFun hy 0
    have h1 := congrFun hy 1
    have h2 := congrFun hy 2
    rw [ducciHom_apply] at h0 h1 h2
    have h01 : (0 : Fin 3) + 1 = 1 := rfl
    have h11 : (1 : Fin 3) + 1 = 2 := rfl
    have h21 : (2 : Fin 3) + 1 = 0 := rfl
    rw [h01] at h0
    rw [h11] at h1
    rw [h21] at h2
    rw [← h0, ← h1, ← h2]
    ring
  apply hu
  rw [hsum]
  have h4 : (4 : ZMod 4) = 0 := by decide
  calc
    2 * (2 * (y 0 + y 1 + y 2)) = 4 * (y 0 + y 1 + y 2) := by ring
    _ = 0 := by rw [h4, zero_mul]

/-- The tuple $(3, 1, 3) \in \mathbb{Z}_4^3$ has no predecessor under `Ducci.ducciHom`. -/
theorem not_exists_ducciHom_eq_tuple313 : ¬ ∃ y, ducciHom 3 (ZMod 4) y = tuple313 := by
  rw [tuple313_def]
  refine not_exists_ducciHom_of_sum_odd ?_
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  decide

/-- The tuple $(1, 3, 1) \in \mathbb{Z}_4^3$ has no predecessor under `Ducci.ducciHom`. -/
theorem not_exists_ducciHom_eq_tuple131 : ¬ ∃ y, ducciHom 3 (ZMod 4) y = tuple131 := by
  rw [tuple131_def]
  refine not_exists_ducciHom_of_sum_odd ?_
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  decide

/-- The tuple $(0, 0, 2) \in \mathbb{Z}_4^3$ has exactly two predecessors under `Ducci.ducciHom`,
namely $(3, 1, 3)$ and $(1, 3, 1)$. -/
theorem ducciHom_eq_tuple002_iff (y : Fin 3 → ZMod 4) :
    ducciHom 3 (ZMod 4) y = tuple002 ↔ y = tuple313 ∨ y = tuple131 := by
  constructor
  · intro hy
    have h0 : y 0 + y 1 = 0 := by
      simpa [ducciHom_apply] using congrFun hy 0
    have h1 : y 1 + y 2 = 0 := by
      simpa [ducciHom_apply] using congrFun hy 1
    have h2 : y 2 + y 0 = 2 := by
      simpa [ducciHom_apply] using congrFun hy 2
    have hy1 : y 1 = -y 0 := eq_neg_of_add_eq_zero_right h0
    have hy2 : y 2 = y 0 := by
      have h : -y 0 + y 2 = 0 := by rwa [← hy1]
      rw [neg_add_eq_zero] at h
      exact h.symm
    have h2y0 : y 0 + y 0 = 2 := by rwa [hy2] at h2
    have hcases : y 0 = 3 ∨ y 0 = 1 := by
      generalize hz : y 0 = z at h2y0
      fin_cases z
      · exact absurd h2y0 (by decide)
      · exact Or.inr rfl
      · exact absurd h2y0 (by decide)
      · exact Or.inl rfl
    rcases hcases with h3 | h1'
    · left
      have hy1' : y 1 = 1 := by rw [hy1, h3]; decide
      ext i
      rw [tuple313_apply]
      fin_cases i
      · simpa using h3
      · simpa using hy1'
      · simpa using hy2.trans h3
    · right
      have hy1' : y 1 = 3 := by rw [hy1, h1']; decide
      ext i
      rw [tuple131_apply]
      fin_cases i
      · simpa using h1'
      · simpa using hy1'
      · simpa using hy2.trans h1'
  · rintro (rfl | rfl)
    · exact ducciHom_tuple313
    · exact ducciHom_tuple131

/-- The tuple $(1, 3, 1)$ does not appear in the Ducci sequence of $(3, 1, 3)$. -/
theorem iterate_tuple313_ne_tuple131 (α : ℕ) :
    (ducciHom 3 (ZMod 4))^[α] tuple313 ≠ tuple131 := by
  cases α with
  | zero => exact tuple313_ne_tuple131
  | succ k =>
    intro h
    apply not_exists_ducciHom_eq_tuple131
    refine ⟨(ducciHom 3 (ZMod 4))^[k] tuple313, ?_⟩
    simpa [Function.iterate_succ_apply'] using h

private lemma iterate_tuple022_mem (k : ℕ) :
    (ducciHom 3 (ZMod 4))^[k] tuple022 = tuple022 ∨
      (ducciHom 3 (ZMod 4))^[k] tuple022 = tuple202 ∨
      (ducciHom 3 (ZMod 4))^[k] tuple022 = tuple220 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h | h
    · rw [h, ducciHom_tuple022]; exact Or.inr (Or.inl rfl)
    · rw [h, ducciHom_tuple202]; exact Or.inr (Or.inr rfl)
    · rw [h, ducciHom_tuple220]; exact Or.inl rfl

private lemma iterate_three_tuple022 :
    (ducciHom 3 (ZMod 4))^[3] tuple022 = tuple022 := by
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one,
    ducciHom_tuple022, ducciHom_tuple202, ducciHom_tuple220]

private lemma tuple022_mem_periodicPts :
    tuple022 ∈ Function.periodicPts (ducciHom 3 (ZMod 4)) :=
  ⟨3, by decide, iterate_three_tuple022⟩

private lemma minimalPeriod_tuple022 :
    Function.minimalPeriod (ducciHom 3 (ZMod 4)) tuple022 = 3 := by
  have hper : Function.IsPeriodicPt (ducciHom 3 (ZMod 4)) 3 tuple022 := iterate_three_tuple022
  have hpos : 0 < Function.minimalPeriod (ducciHom 3 (ZMod 4)) tuple022 :=
    hper.minimalPeriod_pos (by decide)
  have hle : Function.minimalPeriod (ducciHom 3 (ZMod 4)) tuple022 ≤ 3 :=
    hper.minimalPeriod_le (by decide)
  have hp := Function.isPeriodicPt_minimalPeriod (ducciHom 3 (ZMod 4)) tuple022
  set p := Function.minimalPeriod (ducciHom 3 (ZMod 4)) tuple022
  have hp_cases : p = 1 ∨ p = 2 ∨ p = 3 := by omega
  rcases hp_cases with hp1 | hp2 | hp3
  · rw [hp1, Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_one,
      ducciHom_tuple022] at hp
    exact absurd hp.symm tuple022_ne_tuple202
  · rw [hp2, Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ_apply',
      Function.iterate_one, ducciHom_tuple022, ducciHom_tuple202] at hp
    exact absurd hp.symm tuple022_ne_tuple220
  · exact hp3

private lemma notMem_periodicPts_of_not_exists_pred {α : Type*} {f : α → α} {x : α}
    (hx : ¬ ∃ y, f y = x) : x ∉ Function.periodicPts f :=
  fun hmem ↦ hx (Function.periodicPts_subset_range hmem)

private lemma tuple002_notMem_periodicPts :
    tuple002 ∉ Function.periodicPts (ducciHom 3 (ZMod 4)) := by
  rintro ⟨β, hβ, heq⟩
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hβ.ne'
  rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ_apply,
    ducciHom_tuple002] at heq
  rcases iterate_tuple022_mem b with h | h | h
  · exact tuple002_ne_tuple022 (heq.symm.trans h)
  · exact tuple002_ne_tuple202 (heq.symm.trans h)
  · exact tuple002_ne_tuple220 (heq.symm.trans h)

private lemma ducciLen_eq_of_mem_periodicPts {n m : ℕ} [NeZero n] [NeZero m]
    {u : Fin n → ZMod m} {r : ℕ}
    (hr : (ducciHom n (ZMod m))^[r] u ∈ Function.periodicPts (ducciHom n (ZMod m)))
    (hmin : ∀ k < r, (ducciHom n (ZMod m))^[k] u ∉ Function.periodicPts (ducciHom n (ZMod m))) :
    ducciLen n m u = r := by
  refine le_antisymm (ducciLen_le_of_iterate_mem_periodicPts hr) ?_
  by_contra hlt
  push Not at hlt
  exact hmin _ hlt (iterate_ducciLen_mem_periodicPts n m u)

/-- In $\mathbb{Z}_4^3$, $\mathrm{Len}(0, 2, 2) = 0$. -/
theorem ducciLen_tuple022 : ducciLen 3 4 tuple022 = 0 :=
  Nat.eq_zero_of_le_zero (ducciLen_le_of_iterate_mem_periodicPts (α := 0) tuple022_mem_periodicPts)

/-- In $\mathbb{Z}_4^3$, $\mathrm{Len}(0, 0, 2) = 1$. -/
theorem ducciLen_tuple002 : ducciLen 3 4 tuple002 = 1 := by
  refine ducciLen_eq_of_mem_periodicPts ?_ ?_
  · rw [Function.iterate_one, ducciHom_tuple002]
    exact tuple022_mem_periodicPts
  · intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    exact tuple002_notMem_periodicPts

private lemma ducciLen_eq_two_of_step_tuple002 {u : Fin 3 → ZMod 4}
    (hpred : ¬ ∃ y, ducciHom 3 (ZMod 4) y = u) (hstep : ducciHom 3 (ZMod 4) u = tuple002) :
    ducciLen 3 4 u = 2 := by
  refine ducciLen_eq_of_mem_periodicPts ?_ ?_
  · rw [Function.iterate_succ_apply', Function.iterate_one, hstep, ducciHom_tuple002]
    exact tuple022_mem_periodicPts
  · intro k hk
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · exact notMem_periodicPts_of_not_exists_pred hpred
    · rw [Function.iterate_one, hstep]
      exact tuple002_notMem_periodicPts

/-- In $\mathbb{Z}_4^3$, $\mathrm{Len}(3, 1, 3) = 2$. -/
theorem ducciLen_tuple313 : ducciLen 3 4 tuple313 = 2 :=
  ducciLen_eq_two_of_step_tuple002 not_exists_ducciHom_eq_tuple313 ducciHom_tuple313

/-- In $\mathbb{Z}_4^3$, $\mathrm{Len}(1, 3, 1) = 2$. -/
theorem ducciLen_tuple131 : ducciLen 3 4 tuple131 = 2 :=
  ducciLen_eq_two_of_step_tuple002 not_exists_ducciHom_eq_tuple131 ducciHom_tuple131

/-- In $\mathbb{Z}_4^3$, $\mathrm{Per}(0, 2, 2) = 3$. -/
theorem ducciPer_tuple022 : ducciPer 3 4 tuple022 = 3 := by
  rw [ducciPer_eq_minimalPeriod, ducciLen_tuple022, Function.iterate_zero_apply,
    minimalPeriod_tuple022]

/-- In $\mathbb{Z}_4^3$, $\mathrm{Per}(0, 0, 2) = 3$. -/
theorem ducciPer_tuple002 : ducciPer 3 4 tuple002 = 3 := by
  rw [ducciPer_eq_minimalPeriod, ducciLen_tuple002, Function.iterate_one, ducciHom_tuple002,
    minimalPeriod_tuple022]

/-- In $\mathbb{Z}_4^3$, $\mathrm{Per}(3, 1, 3) = 3$. -/
theorem ducciPer_tuple313 : ducciPer 3 4 tuple313 = 3 := by
  rw [ducciPer_eq_minimalPeriod, ducciLen_tuple313, Function.iterate_succ_apply',
    Function.iterate_one, ducciHom_tuple313, ducciHom_tuple002, minimalPeriod_tuple022]

/-- In $\mathbb{Z}_4^3$, $\mathrm{Per}(1, 3, 1) = 3$. -/
theorem ducciPer_tuple131 : ducciPer 3 4 tuple131 = 3 := by
  rw [ducciPer_eq_minimalPeriod, ducciLen_tuple131, Function.iterate_succ_apply',
    Function.iterate_one, ducciHom_tuple131, ducciHom_tuple002, minimalPeriod_tuple022]

/-- In $\mathbb{Z}_4^3$, $\mathrm{Per}(2, 0, 2) = 3$. -/
theorem ducciPer_tuple202 : ducciPer 3 4 tuple202 = 3 := by
  have hmem : tuple202 ∈ Function.periodicPts (ducciHom 3 (ZMod 4)) := by
    rw [← ducciHom_tuple022]
    exact (Function.Commute.refl _).mapsTo_periodicPts tuple022_mem_periodicPts
  have hlen : ducciLen 3 4 tuple202 = 0 :=
    Nat.eq_zero_of_le_zero (ducciLen_le_of_iterate_mem_periodicPts (α := 0) hmem)
  rw [ducciPer_eq_minimalPeriod, hlen, Function.iterate_zero_apply, ← ducciHom_tuple022,
    Function.minimalPeriod_apply tuple022_mem_periodicPts, minimalPeriod_tuple022]

/-- In $\mathbb{Z}_4^3$, $\mathrm{Per}(2, 2, 0) = 3$. -/
theorem ducciPer_tuple220 : ducciPer 3 4 tuple220 = 3 := by
  have h202 : tuple202 ∈ Function.periodicPts (ducciHom 3 (ZMod 4)) := by
    rw [← ducciHom_tuple022]
    exact (Function.Commute.refl _).mapsTo_periodicPts tuple022_mem_periodicPts
  have hmem : tuple220 ∈ Function.periodicPts (ducciHom 3 (ZMod 4)) := by
    rw [← ducciHom_tuple202]
    exact (Function.Commute.refl _).mapsTo_periodicPts h202
  have hlen : ducciLen 3 4 tuple220 = 0 :=
    Nat.eq_zero_of_le_zero (ducciLen_le_of_iterate_mem_periodicPts (α := 0) hmem)
  rw [ducciPer_eq_minimalPeriod, hlen, Function.iterate_zero_apply, ← ducciHom_tuple202,
    Function.minimalPeriod_apply h202, ← ducciHom_tuple022,
    Function.minimalPeriod_apply tuple022_mem_periodicPts, minimalPeriod_tuple022]

/-- The Ducci cycle of $(0, 2, 2)$ in $\mathbb{Z}_4^3$ is $\{(0, 2, 2), (2, 0, 2), (2, 2, 0)\}$. -/
theorem ducciCycle_tuple022 :
    ducciCycle 3 4 tuple022 = {tuple022, tuple202, tuple220} := by
  rw [ducciCycle_eq_periodicOrbit, ducciLen_tuple022, Function.iterate_zero_apply]
  ext v
  change v ∈ Function.periodicOrbit (ducciHom 3 (ZMod 4)) tuple022 ↔ _
  rw [Function.mem_periodicOrbit_iff tuple022_mem_periodicPts]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, rfl⟩
    exact iterate_tuple022_mem k
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, ducciHom_tuple022⟩
    · exact ⟨2, by rw [Function.iterate_succ_apply', Function.iterate_one, ducciHom_tuple022,
        ducciHom_tuple202]⟩

/-- The Ducci cycle of $(3, 1, 3)$ in $\mathbb{Z}_4^3$ is $\{(0, 2, 2), (2, 0, 2), (2, 2, 0)\}$. -/
theorem ducciCycle_tuple313 :
    ducciCycle 3 4 tuple313 = {tuple022, tuple202, tuple220} := by
  have h022 : tuple022 = (ducciHom 3 (ZMod 4))^[ducciLen 3 4 tuple022] tuple022 := by
    rw [ducciLen_tuple022, Function.iterate_zero_apply]
  rw [ducciCycle_eq_periodicOrbit, ducciLen_tuple313, Function.iterate_succ_apply',
    Function.iterate_one, ducciHom_tuple313, ducciHom_tuple002]
  nth_rw 1 [h022]
  rw [← ducciCycle_eq_periodicOrbit, ducciCycle_tuple022]

/-- In $\mathbb{Z}_4^3$, $(1, 3, 1)$ and $(3, 1, 3)$ have the same Ducci cycle. -/
theorem ducciCycle_tuple131_eq_tuple313 :
    ducciCycle 3 4 tuple131 = ducciCycle 3 4 tuple313 := by
  have h022 : tuple022 = (ducciHom 3 (ZMod 4))^[ducciLen 3 4 tuple022] tuple022 := by
    rw [ducciLen_tuple022, Function.iterate_zero_apply]
  rw [ducciCycle_tuple313, ducciCycle_eq_periodicOrbit, ducciLen_tuple131,
    Function.iterate_succ_apply', Function.iterate_one, ducciHom_tuple131, ducciHom_tuple002]
  nth_rw 1 [h022]
  rw [← ducciCycle_eq_periodicOrbit, ducciCycle_tuple022]

end ZMod4Length3

section ZMod4Length2

/-- The tuple $(2, 3) \in \mathbb{Z}_4^2$. -/
def tuple23 : Fin 2 → ZMod 4 := ![2, 3]

/-- Definitional equality for `Ducci.tuple23`. -/
lemma tuple23_def : tuple23 = ![2, 3] := rfl

/-- Simp characterization of coordinates of `Ducci.tuple23`. -/
@[simp, grind =]
lemma tuple23_apply (i : Fin 2) : tuple23 i = ![2, 3] i := rfl

/-- The tuple $(1, 3) \in \mathbb{Z}_4^2$. -/
def tuple13 : Fin 2 → ZMod 4 := ![1, 3]

/-- Definitional equality for `Ducci.tuple13`. -/
lemma tuple13_def : tuple13 = ![1, 3] := rfl

/-- Simp characterization of coordinates of `Ducci.tuple13`. -/
@[simp, grind =]
lemma tuple13_apply (i : Fin 2) : tuple13 i = ![1, 3] i := rfl

private lemma ducciHom_two_const (u : Fin 2 → ZMod 4) (i : Fin 2) :
    ducciHom 2 (ZMod 4) u i = u 0 + u 1 := by
  rw [ducciHom_apply]
  fin_cases i
  · rfl
  · exact add_comm (u 1) (u 0)

/-- Every tuple in $\mathbb{Z}_4^2$ vanishes within three applications of `Ducci.ducciHom`. -/
theorem iterate_three_ducciHom_two_four (u : Fin 2 → ZMod 4) :
    (ducciHom 2 (ZMod 4))^[3] u = 0 := by
  ext i
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one,
    ducciHom_two_const, ducciHom_two_const, ducciHom_two_const, ducciHom_two_const,
    ducciHom_two_const, ducciHom_two_const, ducciHom_two_const]
  have h4 : (4 : ZMod 4) = 0 := by decide
  simp only [Pi.zero_apply]
  calc
    u 0 + u 1 + (u 0 + u 1) + (u 0 + u 1 + (u 0 + u 1)) = 4 * (u 0 + u 1) := by ring
    _ = 0 := by rw [h4, zero_mul]

/-- Every Ducci sequence in $\mathbb{Z}_4^2$ vanishes. -/
theorem vanishes_two_four (u : Fin 2 → ZMod 4) : Vanishes 2 4 u :=
  vanishes_iff_exists_iterate_eq_zero.mpr ⟨3, iterate_three_ducciHom_two_four u⟩

/-- In $\mathbb{Z}_4^2$, $L_4(2) = 3$. -/
theorem ducciMaxLen_two_four : ducciMaxLen 2 4 = 3 := by
  rw [ducciMaxLen_def]
  refine ducciLen_eq_of_iterate_succ_eq_zero (iterate_three_ducciHom_two_four _) ?_
  intro h
  have h0 := congrFun h 0
  rw [Function.iterate_succ_apply', Function.iterate_one, ducciHom_two_const,
    ducciHom_two_const, ducciHom_two_const, basicTuple_apply, basicTuple_apply] at h0
  simp only [Pi.zero_apply] at h0
  exact absurd h0 (by decide)

/-- In $\mathbb{Z}_4^2$, $P_4(2) = 1$. -/
theorem ducciMaxPer_two_four : ducciMaxPer 2 4 = 1 := by
  rw [ducciMaxPer_def, ← vanishes_iff_ducciPer_eq_one]
  exact vanishes_two_four (basicTuple 2 (ZMod 4))

/-- In $\mathbb{Z}_4^2$, $\mathrm{Len}(2, 3) = 3$. -/
theorem ducciLen_tuple23 : ducciLen 2 4 tuple23 = 3 := by
  refine ducciLen_eq_of_iterate_succ_eq_zero (iterate_three_ducciHom_two_four tuple23) ?_
  intro h
  have h0 := congrFun h 0
  rw [Function.iterate_succ_apply', Function.iterate_one, ducciHom_two_const,
    ducciHom_two_const, ducciHom_two_const] at h0
  simp only [tuple23_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.zero_apply] at h0
  exact absurd h0 (by decide)

/-- In $\mathbb{Z}_4^2$, $\mathrm{Len}(1, 3) = 1$. -/
theorem ducciLen_tuple13 : ducciLen 2 4 tuple13 = 1 := by
  refine ducciLen_eq_of_iterate_succ_eq_zero ?_ ?_
  · ext i
    rw [Function.iterate_one, ducciHom_two_const]
    simp only [tuple13_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply]
    decide
  · intro h
    have h0 := congrFun h 0
    simp only [Function.iterate_zero_apply, tuple13_apply, Fin.isValue, Matrix.cons_val_zero,
      Pi.zero_apply] at h0
    exact absurd h0 (by decide)

/-- In $\mathbb{Z}_4^2$, $\mathrm{Per}(2, 3) = 1$. -/
theorem ducciPer_tuple23 : ducciPer 2 4 tuple23 = 1 :=
  vanishes_iff_ducciPer_eq_one.mp (vanishes_two_four tuple23)

/-- In $\mathbb{Z}_4^2$, $\mathrm{Per}(1, 3) = 1$. -/
theorem ducciPer_tuple13 : ducciPer 2 4 tuple13 = 1 :=
  vanishes_iff_ducciPer_eq_one.mp (vanishes_two_four tuple13)

private lemma not_exists_ducciHom_two_of_ne {u : Fin 2 → ZMod 4} (hu : u 0 ≠ u 1) :
    ¬ ∃ y, ducciHom 2 (ZMod 4) y = u := by
  rintro ⟨y, hy⟩
  apply hu
  have h0 := congrFun hy 0
  have h1 := congrFun hy 1
  rw [ducciHom_two_const] at h0 h1
  rw [← h0, ← h1]

private lemma vec2_zero_ne_one {a b : ZMod 4} (h : a ≠ b) :
    (![a, b] : Fin 2 → ZMod 4) 0 ≠ (![a, b] : Fin 2 → ZMod 4) 1 := by
  simpa using h

/-- The tuple $(2, 3) \in \mathbb{Z}_4^2$ has no predecessor under `Ducci.ducciHom`. -/
theorem not_exists_ducciHom_eq_tuple23 : ¬ ∃ y, ducciHom 2 (ZMod 4) y = tuple23 := by
  rw [tuple23_def]
  exact not_exists_ducciHom_two_of_ne (vec2_zero_ne_one (by decide))

/-- The tuple $(1, 3) \in \mathbb{Z}_4^2$ has no predecessor under `Ducci.ducciHom`. -/
theorem not_exists_ducciHom_eq_tuple13 : ¬ ∃ y, ducciHom 2 (ZMod 4) y = tuple13 := by
  rw [tuple13_def]
  exact not_exists_ducciHom_two_of_ne (vec2_zero_ne_one (by decide))

/-- In $\mathbb{Z}_2^4$, $L_2(4) = 4$. -/
theorem ducciMaxLen_four_two : ducciMaxLen 4 2 = 4 := by
  rw [ducciMaxLen_def]
  have hstep : ∀ u : Fin 4 → ZMod 2,
      (ducciHom 4 (ZMod 2))^[4] u = (ducciHom 4 (ZMod 2)) ((ducciHom 4 (ZMod 2))^[3] u) :=
    fun u ↦ Function.iterate_succ_apply' _ 3 u
  refine ducciLen_eq_of_iterate_succ_eq_zero ?_ ?_
  · ext i
    rw [hstep, Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one,
      ducciHom_apply, ducciHom_apply, ducciHom_apply, ducciHom_apply]
    simp only [basicTuple_apply, Pi.zero_apply]
    fin_cases i <;> decide
  · intro h
    have h0 := congrFun h 0
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one,
      ducciHom_apply, ducciHom_apply, ducciHom_apply] at h0
    simp only [basicTuple_apply, Pi.zero_apply] at h0
    exact absurd h0 (by decide)

/-- In $\mathbb{Z}_2^4$, $L_2(4) \ne 3$ (contrasting with $L_4(2) = 3$ on $\mathbb{Z}_4^2$). -/
theorem ducciMaxLen_four_two_ne_three : ducciMaxLen 4 2 ≠ 3 := by
  rw [ducciMaxLen_four_two]
  decide

end ZMod4Length2

end Ducci
