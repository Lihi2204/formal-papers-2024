module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Doehring, Michael
   Schlottke-Lakemper, Gregor J. Gassner, Manuel Torrilhon, "Multirate Time-Integration based on
   Dynamic ODE Partitioning through Adaptively Refined Meshes for Compressible Fluid Dynamics",
   arXiv:2403.05144, https://arxiv.org/abs/2403.05144v1, DOI:
   https://doi.org/10.1016/j.jcp.2024.113223. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# AMR Right-Hand-Side Evaluation Accounting and Degree-of-Optimality Measure

Formalizes Section 6.4 (`\label{sec:Methodology}`, equations `\label{eq:ActualRHSEvals}` through
`\label{eq:OptimalityMeasure}`) of Daniel Doehring, Michael Schlottke-Lakemper, Gregor J. Gassner,
and Manuel Torrilhon, *Multirate Time-Integration based on Dynamic ODE Partitioning through
Adaptively Refined Meshes for Compressible Fluid Dynamics* (`arXiv:2403.05144v1`,
DOI `10.1016/j.jcp.2024.113223`) in Lean with standard axioms, including the level-indexing
discrepancy witnesses and repaired sums.

## Main declarations

- `numAMRIntervals`, `numAMRIntervals_eq_add_sub_div`, `numAMRIntervals_mul_left`,
  `actualLevelEvals`, `paperActualLevelEvals`, `actualRHSEvals`, `paperActualRHSEvals`,
  `fullRangeRHSEvals`, `additionalRHSEvals`, `actualRHSEvals_sub_fullRangeRHSEvals`,
  `hypOptimalRHSEvals`, `hypAdditionalRHSEvals`, `paperHypAdditionalRHSEvals`,
  `hypAdditionalRHSEvals_eq_repaired_sum`, `hypOptimalRHSEvals_mul_left`,
  `hypOptimalRHSEvals_two_mul`, `hypOptimalRuntime`, `hypOptimalRuntime_eq_sub_iff`,
  `cflReducedHypAdditionalRHSEvals`, `hypAdditionalRHSEvals_lt_cflReducedHypAdditionalRHSEvals`,
  `optimalityMeasure`, `optimalityMeasure_pos_and_le_one`,
  `optimalityMeasure_hypOptimalRuntime_pos_and_le_one`,
  `perk3_6_paperActualLevelEvals_zero_discrepancy`,
  `perk3_6_paperHypAdditionalRHSEvals_discrepancy`.

## Source correspondence

- `\label{sec:Methodology}`, `\label{eq:ActualRHSEvals}`–`\label{eq:OptimalityMeasure}`:
  `numAMRIntervals`, `actualRHSEvals`, `paperActualRHSEvals`, `fullRangeRHSEvals`,
  `additionalRHSEvals`, `actualRHSEvals_sub_fullRangeRHSEvals`, `hypOptimalRHSEvals`,
  `hypAdditionalRHSEvals`, `paperHypAdditionalRHSEvals`, `hypAdditionalRHSEvals_eq_repaired_sum`,
  `perk3_6_paperActualLevelEvals_zero_discrepancy`,
  `perk3_6_paperHypAdditionalRHSEvals_discrepancy`, `hypOptimalRHSEvals_two_mul`,
  `hypOptimalRuntime_eq_sub_iff`, `cflReducedHypAdditionalRHSEvals`,
  `optimalityMeasure_pos_and_le_one`.

## Formalization notes

In Section 6.4 of `arXiv:2403.05144v1`, mesh levels $l \in \{1, \dots, L\}$ run from finest
($l = 1$) to coarsest ($l = L$), whereas P-ERK evaluation counts $E = \{E^{(1)}, \dots, E^{(R)}\}$
run from coarsest ($E^{(1)}$) to finest ($E^{(R)}$). Equation `\label{eq:ActualRHSEvals}` writes
$\sum_{l=1}^R E^{(l)} N_C(i, l)$ instead of reversing to $E^{(R + 1 - l)}$, pairing the finest
level with $E^{(1)}$. Consequently, Equation `\label{eq:AdditionalRHSEvalsIdeal}` has a negative
$l = 1$ summand $E^{(1)} - E^{(R)} < 0$ when $E^{(1)} < E^{(R)}$ and omits $l = R$ where
$E^{(1)} - E^{(R)} / 2^{R - 1}$ is non-zero in general
(`perk3_6_paperActualLevelEvals_zero_discrepancy`, `perk3_6_paperHypAdditionalRHSEvals_discrepancy`,
`hypAdditionalRHSEvals_eq_repaired_sum`).
-/

@[expose] public section

namespace Papers.arxiv_2403_05144

section AMREvaluationIntervals
/-- Number of AMR remeshing intervals $\lceil N_t / N_{\mathrm{AMR}} \rceil$. -/
noncomputable def numAMRIntervals (Nt Namr : ℕ) : ℕ := ⌈(Nt : ℝ) / (Namr : ℝ)⌉₊
theorem numAMRIntervals_def (Nt Namr : ℕ) :
    numAMRIntervals Nt Namr = ⌈(Nt : ℝ) / (Namr : ℝ)⌉₊ := rfl
@[simp, grind =] theorem numAMRIntervals_zero_left (Namr : ℕ) :
    numAMRIntervals 0 Namr = 0 := by simp [numAMRIntervals]
/-- For `0 < Namr`, `numAMRIntervals Nt Namr = (Nt + Namr - 1) / Namr`. -/
theorem numAMRIntervals_eq_add_sub_div {Nt Namr : ℕ} (hNamr : 0 < Namr) :
    numAMRIntervals Nt Namr = (Nt + Namr - 1) / Namr := by
  rcases Nat.eq_zero_or_pos Nt with rfl | hNt
  · rw [numAMRIntervals_zero_left, zero_add, Nat.div_eq_of_lt (by omega)]
  · set q : ℕ := (Nt + Namr - 1) / Namr with hq_def
    have hq_pos : 0 < q := Nat.div_pos (by omega) hNamr
    have hdiv := Nat.div_add_mod (Nt + Namr - 1) Namr; rw [← hq_def] at hdiv
    have hmod := Nat.mod_lt (Nt + Namr - 1) hNamr
    have hNamr_pos : (0 : ℝ) < (Namr : ℝ) := by exact_mod_cast hNamr
    rw [numAMRIntervals_def, Nat.ceil_eq_iff hq_pos.ne']
    refine ⟨(lt_div_iff₀ hNamr_pos).mpr ?_, (div_le_iff₀ hNamr_pos).mpr ?_⟩
    · have hsub : Namr * (q - 1) + Namr = Namr * q := by
        simpa [Nat.mul_sub_left_distrib, Nat.mul_one] using
          Nat.sub_add_cancel (Nat.le_mul_of_pos_right Namr hq_pos)
      exact_mod_cast (show (q - 1) * Namr < Nt by rw [Nat.mul_comm]; omega)
    · exact_mod_cast (show Nt ≤ q * Namr by rw [Nat.mul_comm]; omega)
/-- Scaling both `Nt` and `Namr` by `c > 0` leaves `numAMRIntervals` invariant. -/
theorem numAMRIntervals_mul_left {c : ℕ} (hc : 0 < c) (Nt Namr : ℕ) :
    numAMRIntervals (c * Nt) (c * Namr) = numAMRIntervals Nt Namr := by
  rw [numAMRIntervals_def, numAMRIntervals_def, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hc.ne')]
end AMREvaluationIntervals

section AMREvaluationAccounting
variable {R L : ℕ} [NeZero R]
/-- Repaired per-level stage-evaluation assignment (`E (R - 1 - l.1)` on `l.1 < R`, `E 0` else). -/
def actualLevelEvals (E : Fin R → ℝ) (l : Fin L) : ℝ := if l.1 < R then
    E ⟨R - 1 - l.1, (Nat.sub_le _ _).trans_lt (Nat.sub_lt (NeZero.pos R) Nat.one_pos)⟩ else E 0
theorem actualLevelEvals_def (E : Fin R → ℝ) (l : Fin L) : actualLevelEvals E l = if l.1 < R then
    E ⟨R - 1 - l.1, (Nat.sub_le _ _).trans_lt (Nat.sub_lt (NeZero.pos R) Nat.one_pos)⟩ else E 0 :=
  rfl
@[simp, grind =] theorem actualLevelEvals_of_lt (E : Fin R → ℝ) {l : Fin L} (hl : l.1 < R) :
    actualLevelEvals E l =
      E ⟨R - 1 - l.1, (Nat.sub_le _ _).trans_lt (Nat.sub_lt (NeZero.pos R) Nat.one_pos)⟩ := by
  rw [actualLevelEvals_def, ite_eq_left hl]
@[simp, grind =] theorem actualLevelEvals_of_ge (E : Fin R → ℝ) {l : Fin L} (hl : R ≤ l.1) :
    actualLevelEvals E l = E 0 := by rw [actualLevelEvals_def, ite_eq_right (not_lt.mpr hl)]
/-- Literal per-level stage-evaluation assignment from `\label{eq:ActualRHSEvals}`. -/
def paperActualLevelEvals (E : Fin R → ℝ) (l : Fin L) : ℝ :=
  if hl : l.1 < R then E ⟨l.1, hl⟩ else E 0
theorem paperActualLevelEvals_def (E : Fin R → ℝ) (l : Fin L) :
    paperActualLevelEvals E l = if hl : l.1 < R then E ⟨l.1, hl⟩ else E 0 := rfl
@[simp, grind =] theorem paperActualLevelEvals_of_lt (E : Fin R → ℝ) {l : Fin L} (hl : l.1 < R) :
    paperActualLevelEvals E l = E ⟨l.1, hl⟩ := dite_eq_left hl
@[simp, grind =] theorem paperActualLevelEvals_of_ge (E : Fin R → ℝ) {l : Fin L} (hl : R ≤ l.1) :
    paperActualLevelEvals E l = E 0 := dite_eq_right (not_lt.mpr hl)
/-- Repaired scalar right-hand-side evaluation count $N_{\mathrm{RHS}}^{\mathrm{Actual}}$ assigning
`E (R - 1)` to the finest level `l = 0` down to `E 0` on levels `R - 1` through `L - 1`. -/
noncomputable def actualRHSEvals (Nt Namr Nfields k Nd : ℕ) (E : Fin R → ℝ)
    (Nc : ℕ → Fin L → ℝ) : ℝ :=
  ∑ i : Fin (numAMRIntervals Nt Namr),
    (Namr : ℝ) * (Nfields : ℝ) * ((k + 1 : ℝ) ^ Nd) * ∑ l : Fin L, actualLevelEvals E l * Nc i l
theorem actualRHSEvals_def (Nt Namr Nfields k Nd : ℕ) (E : Fin R → ℝ) (Nc : ℕ → Fin L → ℝ) :
    actualRHSEvals Nt Namr Nfields k Nd E Nc = ∑ i : Fin (numAMRIntervals Nt Namr),
      (Namr : ℝ) * (Nfields : ℝ) * ((k + 1 : ℝ) ^ Nd) *
        ∑ l : Fin L, actualLevelEvals E l * Nc i l := rfl
/-- Literal right-hand-side evaluation sum in `\label{eq:ActualRHSEvals}` using `E l.1`. -/
noncomputable def paperActualRHSEvals (Nt Namr Nfields k Nd : ℕ) (E : Fin R → ℝ)
    (Nc : ℕ → Fin L → ℝ) : ℝ :=
  ∑ i : Fin (numAMRIntervals Nt Namr), (Namr : ℝ) * (Nfields : ℝ) * ((k + 1 : ℝ) ^ Nd) *
    ∑ l : Fin L, paperActualLevelEvals E l * Nc i l
theorem paperActualRHSEvals_def (Nt Namr Nfields k Nd : ℕ) (E : Fin R → ℝ) (Nc : ℕ → Fin L → ℝ) :
    paperActualRHSEvals Nt Namr Nfields k Nd E Nc = ∑ i : Fin (numAMRIntervals Nt Namr),
      (Namr : ℝ) * (Nfields : ℝ) * ((k + 1 : ℝ) ^ Nd) *
        ∑ l : Fin L, paperActualLevelEvals E l * Nc i l := rfl
/-- Full-range ($R = L$) right-hand-side evaluation count $N_{\mathrm{RHS}}^{R=L}$ dyadically
halving `E 0` across coarse levels `R ≤ l.1 < L`. -/
noncomputable def fullRangeRHSEvals (Nt Namr Nfields k Nd : ℕ) (E : Fin R → ℝ)
    (Nc : ℕ → Fin L → ℝ) : ℝ :=
  ∑ i : Fin (numAMRIntervals Nt Namr), (Namr : ℝ) * (Nfields : ℝ) * ((k + 1 : ℝ) ^ Nd) *
    ∑ l : Fin L,
      (if l.1 < R then actualLevelEvals E l else E 0 / (2 : ℝ) ^ (l.1 + 1 - R)) * Nc i l
theorem fullRangeRHSEvals_def (Nt Namr Nfields k Nd : ℕ) (E : Fin R → ℝ) (Nc : ℕ → Fin L → ℝ) :
    fullRangeRHSEvals Nt Namr Nfields k Nd E Nc = ∑ i : Fin (numAMRIntervals Nt Namr),
      (Namr : ℝ) * (Nfields : ℝ) * ((k + 1 : ℝ) ^ Nd) * ∑ l : Fin L,
        (if l.1 < R then actualLevelEvals E l else E 0 / (2 : ℝ) ^ (l.1 + 1 - R)) * Nc i l := rfl
/-- Additional right-hand-side evaluations $N_{\mathrm{RHS+}}$ on coarse levels `R ≤ l.1 < L`. -/
noncomputable def additionalRHSEvals (Nt Namr Nfields k Nd : ℕ) (E : Fin R → ℝ)
    (Nc : ℕ → Fin L → ℝ) : ℝ :=
  ∑ i : Fin (numAMRIntervals Nt Namr), (Namr : ℝ) * (Nfields : ℝ) * ((k + 1 : ℝ) ^ Nd) *
    ∑ l ∈ Finset.univ.filter (fun l : Fin L ↦ R ≤ l.1),
      E 0 * (1 - 1 / (2 : ℝ) ^ (l.1 + 1 - R)) * Nc i l
theorem additionalRHSEvals_def (Nt Namr Nfields k Nd : ℕ) (E : Fin R → ℝ) (Nc : ℕ → Fin L → ℝ) :
    additionalRHSEvals Nt Namr Nfields k Nd E Nc = ∑ i : Fin (numAMRIntervals Nt Namr),
      (Namr : ℝ) * (Nfields : ℝ) * ((k + 1 : ℝ) ^ Nd) *
        ∑ l ∈ Finset.univ.filter (fun l : Fin L ↦ R ≤ l.1),
          E 0 * (1 - 1 / (2 : ℝ) ^ (l.1 + 1 - R)) * Nc i l := rfl
/-- Exact coarse-level excess identity `actualRHSEvals - fullRangeRHSEvals = additionalRHSEvals`. -/
theorem actualRHSEvals_sub_fullRangeRHSEvals (Nt Namr Nfields k Nd : ℕ) (E : Fin R → ℝ)
    (Nc : ℕ → Fin L → ℝ) :
    actualRHSEvals Nt Namr Nfields k Nd E Nc - fullRangeRHSEvals Nt Namr Nfields k Nd E Nc =
      additionalRHSEvals Nt Namr Nfields k Nd E Nc := by
  rw [actualRHSEvals_def, fullRangeRHSEvals_def, additionalRHSEvals_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1; rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hl : l.1 < R
  · simp [hl, not_le.mpr hl]
  · have hge : R ≤ l.1 := not_lt.mp hl
    rw [actualLevelEvals_of_ge E hge, ite_eq_right hl, ite_eq_left hge]; ring
/-- Hypothetical gold-standard evaluation count $N_{\mathrm{RHS}}^{\mathrm{Opt}}$ with stage
evaluations $E^{(R)} / 2^{l.1}$ on every level `l : Fin L`. -/
noncomputable def hypOptimalRHSEvals (Nt Namr Nfields k Nd : ℕ) (E : Fin R → ℝ)
    (Nc : ℕ → Fin L → ℝ) : ℝ :=
  ∑ i : Fin (numAMRIntervals Nt Namr), (Namr : ℝ) * (Nfields : ℝ) * ((k + 1 : ℝ) ^ Nd) *
    ∑ l : Fin L, (E ⟨R - 1, Nat.sub_lt (NeZero.pos R) Nat.one_pos⟩ / (2 : ℝ) ^ l.1) * Nc i l
theorem hypOptimalRHSEvals_def (Nt Namr Nfields k Nd : ℕ) (E : Fin R → ℝ) (Nc : ℕ → Fin L → ℝ) :
    hypOptimalRHSEvals Nt Namr Nfields k Nd E Nc = ∑ i : Fin (numAMRIntervals Nt Namr),
      (Namr : ℝ) * (Nfields : ℝ) * ((k + 1 : ℝ) ^ Nd) *
        ∑ l : Fin L, (E ⟨R - 1, Nat.sub_lt (NeZero.pos R) Nat.one_pos⟩ / (2 : ℝ) ^ l.1) * Nc i l :=
  rfl
/-- Hypothetical excess evaluations $N_{\mathrm{RHS+}}^{\mathrm{Hyp}} =
N_{\mathrm{RHS}}^{\mathrm{Actual}} - N_{\mathrm{RHS}}^{\mathrm{Opt}}$. -/
noncomputable def hypAdditionalRHSEvals (Nt Namr Nfields k Nd : ℕ) (E : Fin R → ℝ)
    (Nc : ℕ → Fin L → ℝ) : ℝ :=
  actualRHSEvals Nt Namr Nfields k Nd E Nc - hypOptimalRHSEvals Nt Namr Nfields k Nd E Nc
theorem hypAdditionalRHSEvals_def (Nt Namr Nfields k Nd : ℕ) (E : Fin R → ℝ) (Nc : ℕ → Fin L → ℝ) :
    hypAdditionalRHSEvals Nt Namr Nfields k Nd E Nc =
      actualRHSEvals Nt Namr Nfields k Nd E Nc - hypOptimalRHSEvals Nt Namr Nfields k Nd E Nc := rfl
/-- Literal expanded sum in `\label{eq:AdditionalRHSEvalsIdeal}` summing `E l.1 - E (R-1) / 2^l.1`
over `l.1 + 1 < R`, omitting `l.1 = R - 1`, and summing `E 0 - E (R-1) / 2^l.1` over `R ≤ l.1`. -/
noncomputable def paperHypAdditionalRHSEvals (Nt Namr Nfields k Nd : ℕ) (E : Fin R → ℝ)
    (Nc : ℕ → Fin L → ℝ) : ℝ :=
  ∑ i : Fin (numAMRIntervals Nt Namr), (Namr : ℝ) * (Nfields : ℝ) * ((k + 1 : ℝ) ^ Nd) *
    ((∑ l ∈ Finset.univ.filter (fun l : Fin L ↦ l.1 + 1 < R),
        (paperActualLevelEvals E l -
          E ⟨R - 1, Nat.sub_lt (NeZero.pos R) Nat.one_pos⟩ / (2 : ℝ) ^ l.1) * Nc i l) +
      ∑ l ∈ Finset.univ.filter (fun l : Fin L ↦ R ≤ l.1),
        (E 0 - E ⟨R - 1, Nat.sub_lt (NeZero.pos R) Nat.one_pos⟩ / (2 : ℝ) ^ l.1) * Nc i l)
theorem paperHypAdditionalRHSEvals_def (Nt Namr Nfields k Nd : ℕ) (E : Fin R → ℝ)
    (Nc : ℕ → Fin L → ℝ) :
    paperHypAdditionalRHSEvals Nt Namr Nfields k Nd E Nc = ∑ i : Fin (numAMRIntervals Nt Namr),
      (Namr : ℝ) * (Nfields : ℝ) * ((k + 1 : ℝ) ^ Nd) *
        ((∑ l ∈ Finset.univ.filter (fun l : Fin L ↦ l.1 + 1 < R),
            (paperActualLevelEvals E l -
              E ⟨R - 1, Nat.sub_lt (NeZero.pos R) Nat.one_pos⟩ / (2 : ℝ) ^ l.1) * Nc i l) +
          ∑ l ∈ Finset.univ.filter (fun l : Fin L ↦ R ≤ l.1),
            (E 0 - E ⟨R - 1, Nat.sub_lt (NeZero.pos R) Nat.one_pos⟩ / (2 : ℝ) ^ l.1) * Nc i l) :=
  rfl
/-- Repaired identity for `hypAdditionalRHSEvals`: the `l.1 = 0` finest term vanishes identically,
leaving `1 ≤ l.1 < R` with `E (R - 1 - l.1) - E (R - 1) / 2 ^ l.1` plus `R ≤ l.1 < L` with
`E 0 - E (R - 1) / 2 ^ l.1`. -/
theorem hypAdditionalRHSEvals_eq_repaired_sum (Nt Namr Nfields k Nd : ℕ) (E : Fin R → ℝ)
    (Nc : ℕ → Fin L → ℝ) :
    hypAdditionalRHSEvals Nt Namr Nfields k Nd E Nc =
      ∑ i : Fin (numAMRIntervals Nt Namr), (Namr : ℝ) * (Nfields : ℝ) * ((k + 1 : ℝ) ^ Nd) *
        ((∑ l ∈ Finset.univ.filter (fun l : Fin L ↦ 1 ≤ l.1 ∧ l.1 < R),
            (E ⟨R - 1 - l.1, (Nat.sub_le _ _).trans_lt (Nat.sub_lt (NeZero.pos R) Nat.one_pos)⟩ -
              E ⟨R - 1, Nat.sub_lt (NeZero.pos R) Nat.one_pos⟩ / (2 : ℝ) ^ l.1) * Nc i l) +
          ∑ l ∈ Finset.univ.filter (fun l : Fin L ↦ R ≤ l.1),
            (E 0 - E ⟨R - 1, Nat.sub_lt (NeZero.pos R) Nat.one_pos⟩ / (2 : ℝ) ^ l.1) * Nc i l) := by
  rw [hypAdditionalRHSEvals_def, actualRHSEvals_def, hypOptimalRHSEvals_def,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rcases Nat.eq_zero_or_pos l.1 with hl0 | hlpos
  · have hlR : l.1 < R := hl0 ▸ NeZero.pos R
    rw [actualLevelEvals_of_lt E hlR, ite_eq_right (by omega), ite_eq_right (not_le.mpr hlR)]
    simp only [hl0, Nat.sub_zero, pow_zero, div_one]; ring
  · by_cases hlR : l.1 < R
    · rw [actualLevelEvals_of_lt E hlR, ite_eq_left ⟨hlpos, hlR⟩, ite_eq_right (not_le.mpr hlR)]
      ring
    · have hge : R ≤ l.1 := not_lt.mp hlR
      rw [actualLevelEvals_of_ge E hge, ite_eq_right (fun h ↦ hlR h.2), ite_eq_left hge]; ring
/-- Base-evaluation scaling invariance of `hypOptimalRHSEvals` for any `c > 0`. -/
theorem hypOptimalRHSEvals_mul_left {c : ℕ} (hc : 0 < c) (Nt' Namr' Nfields k Nd : ℕ)
    (E : Fin R → ℝ) (Nc : ℕ → Fin L → ℝ) :
    hypOptimalRHSEvals (c * Nt') (c * Namr') Nfields k Nd E Nc =
      hypOptimalRHSEvals Nt' Namr' Nfields k Nd ((c : ℝ) • E) Nc := by
  let rTop : Fin R := ⟨R - 1, Nat.sub_lt (NeZero.pos R) Nat.one_pos⟩
  have hsum : ∀ n : ℕ,
      (∑ i : Fin n, ((c * Namr' : ℕ) : ℝ) * (Nfields : ℝ) * ((k + 1 : ℝ) ^ Nd) *
          ∑ l : Fin L, (E rTop / (2 : ℝ) ^ l.1) * Nc i l) =
        ∑ i : Fin n, (Namr' : ℝ) * (Nfields : ℝ) * ((k + 1 : ℝ) ^ Nd) *
          ∑ l : Fin L, ((((c : ℝ) • E) rTop) / (2 : ℝ) ^ l.1) * Nc i l :=
    fun n ↦ Finset.sum_congr rfl fun i _ ↦ by
      simp only [Nat.cast_mul, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
      rw [show ∑ l : Fin L, (c : ℝ) * (E rTop / (2 : ℝ) ^ l.1) * Nc i l =
          (c : ℝ) * ∑ l : Fin L, (E rTop / (2 : ℝ) ^ l.1) * Nc i l by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
  rw [hypOptimalRHSEvals_def, hypOptimalRHSEvals_def, numAMRIntervals_mul_left hc, hsum]
/-- Base-evaluation halving invariance: doubling `E` while halving `Nt = 2 * Nt'` and
`Namr = 2 * Namr'` leaves `hypOptimalRHSEvals` strictly invariant. -/
theorem hypOptimalRHSEvals_two_mul (Nt' Namr' Nfields k Nd : ℕ) (E : Fin R → ℝ)
    (Nc : ℕ → Fin L → ℝ) :
    hypOptimalRHSEvals (2 * Nt') (2 * Namr') Nfields k Nd E Nc =
      hypOptimalRHSEvals Nt' Namr' Nfields k Nd ((2 : ℝ) • E) Nc :=
  hypOptimalRHSEvals_mul_left Nat.two_pos Nt' Namr' Nfields k Nd E Nc
/-- Hypothetical optimal runtime $\tau_{\mathrm{Opt}} = N_{\mathrm{RHS}}^{\mathrm{Opt}} \cdot
\tau_{\mathrm{RHS/C}}$. -/
noncomputable def hypOptimalRuntime (Nt Namr Nfields k Nd : ℕ) (E : Fin R → ℝ)
    (Nc : ℕ → Fin L → ℝ) (τRHS : ℝ) : ℝ :=
  hypOptimalRHSEvals Nt Namr Nfields k Nd E Nc * τRHS
theorem hypOptimalRuntime_def (Nt Namr Nfields k Nd : ℕ) (E : Fin R → ℝ) (Nc : ℕ → Fin L → ℝ)
    (τRHS : ℝ) : hypOptimalRuntime Nt Namr Nfields k Nd E Nc τRHS =
      hypOptimalRHSEvals Nt Namr Nfields k Nd E Nc * τRHS := rfl
/-- Equivalence of `\label{eq:DefinitionRuntime}` with `\label{eq:HypotheticalSpeedUp}` iff
`τ = actualRHSEvals * τRHS`. -/
theorem hypOptimalRuntime_eq_sub_iff (Nt Namr Nfields k Nd : ℕ) (E : Fin R → ℝ)
    (Nc : ℕ → Fin L → ℝ) (τ τRHS : ℝ) :
    hypOptimalRuntime Nt Namr Nfields k Nd E Nc τRHS =
        τ - hypAdditionalRHSEvals Nt Namr Nfields k Nd E Nc * τRHS ↔
      τ = actualRHSEvals Nt Namr Nfields k Nd E Nc * τRHS := by
  rw [hypOptimalRuntime_def, hypAdditionalRHSEvals_def]; constructor <;> intro h <;> linarith
/-- CFL-reduced hypothetical excess evaluations
`actualRHSEvals - (cflActual / cflOpt) * hypOptimalRHSEvals`. -/
noncomputable def cflReducedHypAdditionalRHSEvals (Nt Namr Nfields k Nd : ℕ) (E : Fin R → ℝ)
    (Nc : ℕ → Fin L → ℝ) (cflActual cflOpt : ℝ) : ℝ :=
  actualRHSEvals Nt Namr Nfields k Nd E Nc -
    (cflActual / cflOpt) * hypOptimalRHSEvals Nt Namr Nfields k Nd E Nc
theorem cflReducedHypAdditionalRHSEvals_def (Nt Namr Nfields k Nd : ℕ) (E : Fin R → ℝ)
    (Nc : ℕ → Fin L → ℝ) (cflActual cflOpt : ℝ) :
    cflReducedHypAdditionalRHSEvals Nt Namr Nfields k Nd E Nc cflActual cflOpt =
      actualRHSEvals Nt Namr Nfields k Nd E Nc -
        (cflActual / cflOpt) * hypOptimalRHSEvals Nt Namr Nfields k Nd E Nc := rfl
@[simp, grind =] theorem cflReducedHypAdditionalRHSEvals_self (Nt Namr Nfields k Nd : ℕ)
    (E : Fin R → ℝ) (Nc : ℕ → Fin L → ℝ) {cflOpt : ℝ} (hcfl : cflOpt ≠ 0) :
    cflReducedHypAdditionalRHSEvals Nt Namr Nfields k Nd E Nc cflOpt cflOpt =
      hypAdditionalRHSEvals Nt Namr Nfields k Nd E Nc := by
  rw [cflReducedHypAdditionalRHSEvals_def, hypAdditionalRHSEvals_def, div_self hcfl, one_mul]
/-- When `cflActual < cflOpt` (`0 < cflOpt`) and `0 < hypOptimalRHSEvals`, CFL reduction strictly
increases excess evaluations above `hypAdditionalRHSEvals`. -/
theorem hypAdditionalRHSEvals_lt_cflReducedHypAdditionalRHSEvals (Nt Namr Nfields k Nd : ℕ)
    (E : Fin R → ℝ) (Nc : ℕ → Fin L → ℝ) {cflActual cflOpt : ℝ} (hcfl_pos : 0 < cflOpt)
    (hcfl_lt : cflActual < cflOpt) (hopt : 0 < hypOptimalRHSEvals Nt Namr Nfields k Nd E Nc) :
    hypAdditionalRHSEvals Nt Namr Nfields k Nd E Nc <
      cflReducedHypAdditionalRHSEvals Nt Namr Nfields k Nd E Nc cflActual cflOpt := by
  rw [hypAdditionalRHSEvals_def, cflReducedHypAdditionalRHSEvals_def]
  nlinarith [(div_lt_one hcfl_pos).mpr hcfl_lt]
end AMREvaluationAccounting

section OptimalityAndDiscrepancy
/-- Degree-of-optimality ratio $\kappa \coloneqq \tau_{\mathrm{Opt}} / \tau$. -/
noncomputable def optimalityMeasure (τOpt τ : ℝ) : ℝ := τOpt / τ
theorem optimalityMeasure_def (τOpt τ : ℝ) : optimalityMeasure τOpt τ = τOpt / τ := rfl
@[simp, grind =] theorem optimalityMeasure_apply (τOpt τ : ℝ) :
    optimalityMeasure τOpt τ = τOpt / τ := rfl
/-- Whenever `0 < τOpt ≤ τ`, `0 < optimalityMeasure τOpt τ ≤ 1`, with `= 1 ↔ τ = τOpt`. -/
theorem optimalityMeasure_pos_and_le_one {τOpt τ : ℝ} (hpos : 0 < τOpt) (hle : τOpt ≤ τ) :
    0 < optimalityMeasure τOpt τ ∧ optimalityMeasure τOpt τ ≤ 1 ∧
      (optimalityMeasure τOpt τ = 1 ↔ τ = τOpt) := by
  have hτ : 0 < τ := lt_of_lt_of_le hpos hle
  rw [optimalityMeasure_def]
  exact ⟨div_pos hpos hτ, (div_le_one hτ).mpr hle, (div_eq_one_iff_eq hτ.ne').trans eq_comm⟩
/-- Specialization of `optimalityMeasure_pos_and_le_one` to `hypOptimalRuntime`. -/
theorem optimalityMeasure_hypOptimalRuntime_pos_and_le_one {R L : ℕ} [NeZero R]
    (Nt Namr Nfields k Nd : ℕ) (E : Fin R → ℝ) (Nc : ℕ → Fin L → ℝ) {τRHS τ : ℝ}
    (hpos : 0 < hypOptimalRuntime Nt Namr Nfields k Nd E Nc τRHS)
    (hle : hypOptimalRuntime Nt Namr Nfields k Nd E Nc τRHS ≤ τ) :
    0 < optimalityMeasure (hypOptimalRuntime Nt Namr Nfields k Nd E Nc τRHS) τ ∧
      optimalityMeasure (hypOptimalRuntime Nt Namr Nfields k Nd E Nc τRHS) τ ≤ 1 :=
  ⟨(optimalityMeasure_pos_and_le_one hpos hle).1, (optimalityMeasure_pos_and_le_one hpos hle).2.1⟩
/-- On `R = 3, L = 6, E = ![3, 4, 7]`, `paperActualLevelEvals` assigns `3` rather than `7` to the
finest level `l = 0`, and strictly undercounts `actualRHSEvals` on `Nc _ l = 6 - l.1`. -/
theorem perk3_6_paperActualLevelEvals_zero_discrepancy :
    let E : Fin 3 → ℝ := ![3, 4, 7]
    paperActualLevelEvals E (0 : Fin 6) = 3 ∧ actualLevelEvals E (0 : Fin 6) = 7 ∧
      paperActualRHSEvals 20 20 4 3 2 E (fun _ (l : Fin 6) ↦ (6 - l.1 : ℝ)) <
        actualRHSEvals 20 20 4 3 2 E (fun _ (l : Fin 6) ↦ (6 - l.1 : ℝ)) := by
  dsimp only
  have hnum : numAMRIntervals 20 20 = 1 := by rw [numAMRIntervals_eq_add_sub_div (by omega)]
  refine ⟨by norm_num [paperActualLevelEvals_def], by norm_num [actualLevelEvals_def], ?_⟩
  rw [paperActualRHSEvals_def, actualRHSEvals_def, hnum, Fin.sum_univ_one, Fin.sum_univ_one,
    Fin.sum_univ_six, Fin.sum_univ_six]
  norm_num [paperActualLevelEvals_def, actualLevelEvals_def]
/-- Counterexample on `R = 3, L = 6, E = ![3, 4, 7]` with positive cell counts `Nc = fun _ _ ↦ 1`
(`Nt = 20, Namr = 20, Nfields = 4, k = 3, Nd = 2`): `paperHypAdditionalRHSEvals` has negative
`l = 0` coefficient `-4 < 0`, omits `l = 2` (`5 / 4 ≠ 0`), and equals `5080 ≠ 11800`. -/
theorem perk3_6_paperHypAdditionalRHSEvals_discrepancy :
    let E : Fin 3 → ℝ := ![3, 4, 7]
    let Nc : ℕ → Fin 6 → ℝ := fun _ _ ↦ 1
    (E 0 - E 2 / (2 : ℝ) ^ (0 : ℕ) = -4 ∧ (-4 : ℝ) < 0) ∧
      (E 0 - E 2 / (2 : ℝ) ^ (2 : ℕ) = 5 / 4 ∧ (5 / 4 : ℝ) ≠ 0) ∧
      paperHypAdditionalRHSEvals 20 20 4 3 2 E Nc = 5080 ∧
      actualRHSEvals 20 20 4 3 2 E Nc - hypOptimalRHSEvals 20 20 4 3 2 E Nc = 11800 ∧
      paperActualRHSEvals 20 20 4 3 2 E Nc - hypOptimalRHSEvals 20 20 4 3 2 E Nc = 11800 ∧
      paperHypAdditionalRHSEvals 20 20 4 3 2 E Nc ≠
        actualRHSEvals 20 20 4 3 2 E Nc - hypOptimalRHSEvals 20 20 4 3 2 E Nc ∧
      paperHypAdditionalRHSEvals 20 20 4 3 2 E Nc ≠
        paperActualRHSEvals 20 20 4 3 2 E Nc - hypOptimalRHSEvals 20 20 4 3 2 E Nc := by
  dsimp only
  have hnum : numAMRIntervals 20 20 = 1 := by rw [numAMRIntervals_eq_add_sub_div (by omega)]
  have hfilt1 : (Finset.univ.filter fun l : Fin 6 ↦ l.1 + 1 < 3) = ({0, 1} : Finset (Fin 6)) := by
    decide
  have hfilt2 : (Finset.univ.filter fun l : Fin 6 ↦ 3 ≤ l.1) = ({3, 4, 5} : Finset (Fin 6)) := by
    decide
  have hpap : paperHypAdditionalRHSEvals 20 20 4 3 2 (![3, 4, 7] : Fin 3 → ℝ)
      (fun _ (_ : Fin 6) ↦ (1 : ℝ)) = 5080 := by
    rw [paperHypAdditionalRHSEvals_def (R := 3) (L := 6), hnum, Fin.sum_univ_one, hfilt1, hfilt2]
    norm_num [paperActualLevelEvals_def]
  have hact : actualRHSEvals 20 20 4 3 2 (![3, 4, 7] : Fin 3 → ℝ)
      (fun _ (_ : Fin 6) ↦ (1 : ℝ)) = 29440 := by
    rw [actualRHSEvals_def (R := 3) (L := 6), hnum, Fin.sum_univ_one, Fin.sum_univ_six]
    norm_num [actualLevelEvals_def]
  have hpapAct : paperActualRHSEvals 20 20 4 3 2 (![3, 4, 7] : Fin 3 → ℝ)
      (fun _ (_ : Fin 6) ↦ (1 : ℝ)) = 29440 := by
    rw [paperActualRHSEvals_def (R := 3) (L := 6), hnum, Fin.sum_univ_one, Fin.sum_univ_six]
    norm_num [paperActualLevelEvals_def]
  have hopt : hypOptimalRHSEvals 20 20 4 3 2 (![3, 4, 7] : Fin 3 → ℝ)
      (fun _ (_ : Fin 6) ↦ (1 : ℝ)) = 17640 := by
    rw [hypOptimalRHSEvals_def (R := 3) (L := 6), hnum, Fin.sum_univ_one, Fin.sum_univ_six]
    norm_num
  refine ⟨by norm_num, by norm_num, hpap, by linarith, by linarith, by linarith, by linarith⟩
end OptimalityAndDiscrepancy

end Papers.arxiv_2403_05144
