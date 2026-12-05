module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucy Martinez, "A symbolic computational
   approach to the generalized gambler's ruin problem in one and two dimensions",
   arXiv:2412.07667, https://arxiv.org/abs/2412.07667, DOI:
   https://doi.org/10.1080/10236198.2025.2603390. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomWalk.GamblerRuin.IntegerWalk
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Classical One-Dimensional Gambler's Ruin Recurrences and Generating Functions

This module formalizes Section 1.1 and the classical Appendix A
procedures (`GGR.txt`, `ProbN` and `ExpN`) of Lucy Martinez, *"A symbolic computational approach
to the generalized gambler's ruin problem in one and two dimensions"* (`arXiv:2412.07667`,
*Journal of Difference Equations and Applications*, 2025). All results are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and connected directly to the canonical
nearest-neighbor random walk `TauCeti.Probability.integerWalk` on `ℤ`.

## Main declarations

* `Papers.arxiv_2412_07667.IsClassicalSymProbRecurrence`,
  `Papers.arxiv_2412_07667.classical_sym_prob_eq`,
  `Papers.arxiv_2412_07667.classical_sym_prob_solution`,
  `Papers.arxiv_2412_07667.integerWalk_hitBeforeProb_classical_sym`: boundary-value recurrence,
  closed-form solution `x / N`, and Markov-kernel realization for the symmetric classical winning
  probability.
* `Papers.arxiv_2412_07667.IsClassicalSymExpRecurrence`,
  `Papers.arxiv_2412_07667.classical_sym_exp_eq`,
  `Papers.arxiv_2412_07667.classical_sym_exp_solution`,
  `Papers.arxiv_2412_07667.integerWalk_meanSetHittingTime_classical_sym`: boundary-value
  recurrence, quadratic solution `x * (N - x)`, and Markov-kernel realization for the symmetric
  classical expected game duration.
* `Papers.arxiv_2412_07667.IsClassicalSymPGFRecurrence`,
  `Papers.arxiv_2412_07667.classicalSymPGF`,
  `Papers.arxiv_2412_07667.classicalSymPGF_satisfies`,
  `Papers.arxiv_2412_07667.IsClassicalSymShiftedPGFRecurrence`,
  `Papers.arxiv_2412_07667.classical_sym_shifted_pgf_coeff_zero_eq_one`,
  `Papers.arxiv_2412_07667.classical_sym_shifted_pgf_coeff_one_recurrence`,
  `Papers.arxiv_2412_07667.classical_sym_shifted_pgf_coeff_one_eq`: formal power series
  recurrence for the duration probability generating function `F(x, t)` (with concrete inhabitation
  witness for all `0 < N`) and recovery of the expected duration from the linear coefficient of
  `G(x, z) = F(x, 1 + z)`.
* `Papers.arxiv_2412_07667.IsClassicalAsymProbRecurrence`,
  `Papers.arxiv_2412_07667.edwards_diff_step`,
  `Papers.arxiv_2412_07667.edwards_diff_pow`,
  `Papers.arxiv_2412_07667.edwards_sum_geom`,
  `Papers.arxiv_2412_07667.classical_asym_prob_eq`,
  `Papers.arxiv_2412_07667.integerWalk_hitBeforeProb_classical_asym`: asymmetric boundary-value
  recurrence, Edwards' step-by-step telescoping derivation of
  `(1 - (q / p) ^ x) / (1 - (q / p) ^ N)`, and Markov-kernel realization.
* `Papers.arxiv_2412_07667.classicalSymProbList`,
  `Papers.arxiv_2412_07667.classicalSymExpList`,
  `Papers.arxiv_2412_07667.classical_sym_prob_list_ten`,
  `Papers.arxiv_2412_07667.classical_sym_exp_list_ten`: concrete Appendix A `GGR.txt` list
  evaluations at `N = 10`.

## Source correspondence

`main.tex` (`arXiv:2412.07667`):
* `\label{subsec:classical}`, `\label{eq:probclass}`: symmetric winning probability, expected
  duration, probability generating function of duration, and Edwards' telescoping proof for the
  asymmetric winning probability.
* `\label{appendix:maple}` (`GGR.txt`, `ProbN(10)` and `ExpN(10)`):
  `classicalSymProbList`, `classicalSymExpList`, `classical_sym_prob_list_ten`,
  `classical_sym_exp_list_ten`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory PowerSeries ProbabilityTheory TauCeti.Probability

namespace Papers.arxiv_2412_07667

/-! ### 1. Symmetric classical winning probability -/

section SymmetricProbability

/-- Recurrence relation and boundary conditions for the winning probability of the symmetric
classical one-dimensional gambler's ruin game on `{0, …, N}`: `f 0 = 0`, `f N = 1`, and
`f x = (1 / 2) * f (x - 1) + (1 / 2) * f (x + 1)` for `0 < x < N`. -/
def IsClassicalSymProbRecurrence (N : ℕ) (f : ℕ → ℝ) : Prop :=
  f 0 = 0 ∧ f N = 1 ∧ ∀ x, 0 < x → x < N →
    f x = (1 / 2 : ℝ) * f (x - 1) + (1 / 2 : ℝ) * f (x + 1)

/-- Definitional unfolding of `IsClassicalSymProbRecurrence`. -/
theorem isClassicalSymProbRecurrence_def (N : ℕ) (f : ℕ → ℝ) :
    IsClassicalSymProbRecurrence N f ↔
      f 0 = 0 ∧ f N = 1 ∧ ∀ x, 0 < x → x < N →
        f x = (1 / 2 : ℝ) * f (x - 1) + (1 / 2 : ℝ) * f (x + 1) :=
  Iff.rfl

/-- Characterization of `IsClassicalSymProbRecurrence` by its boundary values and interior
three-term recurrence. -/
@[simp, grind =]
theorem isClassicalSymProbRecurrence_iff (N : ℕ) (f : ℕ → ℝ) :
    IsClassicalSymProbRecurrence N f ↔
      f 0 = 0 ∧ f N = 1 ∧ ∀ x, 0 < x → x < N →
        f x = (1 / 2 : ℝ) * f (x - 1) + (1 / 2 : ℝ) * f (x + 1) :=
  Iff.rfl

private lemma sym_harmonic_eq_mul_one {N : ℕ} {h : ℕ → ℝ} (hh0 : h 0 = 0)
    (hh_rec : ∀ x, 0 < x → x < N → h x = (1 / 2 : ℝ) * h (x - 1) + (1 / 2 : ℝ) * h (x + 1)) :
    ∀ x ≤ N, h x = (x : ℝ) * h 1 := by
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    intro hxN
    rcases x with _ | _ | k
    · simp [hh0]
    · simp
    · have hk1 : k + 1 < N := by omega
      have hrec := hh_rec (k + 1) (Nat.succ_pos k) hk1
      simp only [Nat.add_sub_cancel] at hrec
      have ih0 := ih k (by omega) (by omega)
      have ih1 := ih (k + 1) (by omega) (by omega)
      push_cast at ih1 ⊢
      linarith

private lemma sym_harmonic_eq_zero_of_zero_boundaries {N : ℕ} (hN : 0 < N) {h : ℕ → ℝ}
    (hh0 : h 0 = 0) (hhN : h N = 0)
    (hh_rec : ∀ x, 0 < x → x < N → h x = (1 / 2 : ℝ) * h (x - 1) + (1 / 2 : ℝ) * h (x + 1)) :
    ∀ x ≤ N, h x = 0 := by
  have hlin := sym_harmonic_eq_mul_one hh0 hh_rec
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h1 : h 1 = 0 := by
    have hN_eq := hlin N le_rfl
    rw [hhN] at hN_eq
    exact (mul_eq_zero.mp hN_eq.symm).resolve_left hN_ne
  intro x hxN
  rw [hlin x hxN, h1, mul_zero]

/-- For `0 < N`, any function `f : ℕ → ℝ` satisfying `IsClassicalSymProbRecurrence N f` agrees
with `(x : ℝ) / (N : ℝ)` on `{0, …, N}`. -/
theorem classical_sym_prob_eq {N : ℕ} (hN : 0 < N) {f : ℕ → ℝ}
    (hf : IsClassicalSymProbRecurrence N f) :
    ∀ x ≤ N, f x = (x : ℝ) / (N : ℝ) := by
  rw [isClassicalSymProbRecurrence_def] at hf
  rcases hf with ⟨hf0, hfN, hf_rec⟩
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hlin := sym_harmonic_eq_mul_one hf0 hf_rec
  have hf1 : f 1 = 1 / (N : ℝ) := by
    have hN_eq := hlin N le_rfl
    rw [hfN] at hN_eq
    exact eq_div_of_mul_eq hN_ne (by linarith [hN_eq])
  intro x hxN
  rw [hlin x hxN, hf1, mul_one_div]

/-- For `0 < N`, the linear function `fun x ↦ (x : ℝ) / (N : ℝ)` satisfies
`IsClassicalSymProbRecurrence N`. -/
theorem classical_sym_prob_solution {N : ℕ} (hN : 0 < N) :
    IsClassicalSymProbRecurrence N (fun x ↦ (x : ℝ) / (N : ℝ)) := by
  rw [isClassicalSymProbRecurrence_def]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  refine ⟨by simp, div_self hN_ne, fun x hx0 hxN ↦ ?_⟩
  rw [Nat.cast_sub hx0]
  push_cast
  field_simp [hN_ne]
  ring

/-- For `p : unitInterval` with `(p : ℝ) = 1 / 2`, `0 < N`, and `x ≤ N`, the probability that
`TauCeti.Probability.integerWalk p` started at `(x : ℤ)` hits `(N : ℤ)` strictly before `(0 : ℤ)`
equals `(x : ℝ) / (N : ℝ)`. -/
theorem integerWalk_hitBeforeProb_classical_sym {p : unitInterval} (hp : (p : ℝ) = 1 / 2)
    {N x : ℕ} (hN : 0 < N) (hxN : x ≤ N) :
    (integerWalk p).hitBeforeProb {(N : ℤ)} {(0 : ℤ)} (x : ℤ) = (x : ℝ) / (N : ℝ) := by
  rw [integerWalk_hitBeforeProb_right_of_eq_half hp (Int.natCast_pos.mpr hN)
    (Int.natCast_nonneg x) (Int.ofNat_le.mpr hxN)]
  simp

end SymmetricProbability

/-! ### 2. Symmetric classical expected duration -/

section SymmetricExpectedDuration

/-- Recurrence relation and boundary conditions for the expected duration of the symmetric
classical one-dimensional gambler's ruin game on `{0, …, N}`: `g 0 = 0`, `g N = 0`, and
`g x = (1 / 2) * g (x - 1) + (1 / 2) * g (x + 1) + 1` for `0 < x < N`. -/
def IsClassicalSymExpRecurrence (N : ℕ) (g : ℕ → ℝ) : Prop :=
  g 0 = 0 ∧ g N = 0 ∧ ∀ x, 0 < x → x < N →
    g x = (1 / 2 : ℝ) * g (x - 1) + (1 / 2 : ℝ) * g (x + 1) + 1

/-- Definitional unfolding of `IsClassicalSymExpRecurrence`. -/
theorem isClassicalSymExpRecurrence_def (N : ℕ) (g : ℕ → ℝ) :
    IsClassicalSymExpRecurrence N g ↔
      g 0 = 0 ∧ g N = 0 ∧ ∀ x, 0 < x → x < N →
        g x = (1 / 2 : ℝ) * g (x - 1) + (1 / 2 : ℝ) * g (x + 1) + 1 :=
  Iff.rfl

/-- Characterization of `IsClassicalSymExpRecurrence` by its boundary values and interior
inhomogeneous recurrence. -/
@[simp, grind =]
theorem isClassicalSymExpRecurrence_iff (N : ℕ) (g : ℕ → ℝ) :
    IsClassicalSymExpRecurrence N g ↔
      g 0 = 0 ∧ g N = 0 ∧ ∀ x, 0 < x → x < N →
        g x = (1 / 2 : ℝ) * g (x - 1) + (1 / 2 : ℝ) * g (x + 1) + 1 :=
  Iff.rfl

/-- For any `N : ℕ`, the quadratic function `fun x ↦ (x : ℝ) * ((N : ℝ) - (x : ℝ))` satisfies
`IsClassicalSymExpRecurrence N`. -/
theorem classical_sym_exp_solution (N : ℕ) :
    IsClassicalSymExpRecurrence N (fun x ↦ (x : ℝ) * ((N : ℝ) - (x : ℝ))) := by
  rw [isClassicalSymExpRecurrence_def]
  refine ⟨by simp, by simp, fun x hx0 hxN ↦ ?_⟩
  rw [Nat.cast_sub hx0]
  push_cast
  ring

/-- For `0 < N`, any function `g : ℕ → ℝ` satisfying `IsClassicalSymExpRecurrence N g` agrees
with `(x : ℝ) * ((N : ℝ) - (x : ℝ))` on `{0, …, N}`. -/
theorem classical_sym_exp_eq {N : ℕ} (hN : 0 < N) {g : ℕ → ℝ}
    (hg : IsClassicalSymExpRecurrence N g) :
    ∀ x ≤ N, g x = (x : ℝ) * ((N : ℝ) - (x : ℝ)) := by
  have hsol := classical_sym_exp_solution N
  rw [isClassicalSymExpRecurrence_def] at hg hsol
  rcases hg with ⟨hg0, hgN, hg_rec⟩
  rcases hsol with ⟨_, _, hs_rec⟩
  have hzero := sym_harmonic_eq_zero_of_zero_boundaries hN
    (h := fun x ↦ g x - (x : ℝ) * ((N : ℝ) - (x : ℝ)))
    (by simp [hg0]) (by simp [hgN]) fun x hx0 hxN ↦ by
      have h1 := hg_rec x hx0 hxN
      have h2 := hs_rec x hx0 hxN
      linarith
  intro x hxN
  exact sub_eq_zero.mp (hzero x hxN)

/-- For `p : unitInterval` with `(p : ℝ) = 1 / 2`, `0 < N`, and `x ≤ N`, the real expected
entrance time of `TauCeti.Probability.integerWalk p` started at `(x : ℤ)` into `{(0 : ℤ), (N : ℤ)}`
equals `(x : ℝ) * ((N : ℝ) - (x : ℝ))`. -/
theorem integerWalk_meanSetHittingTime_classical_sym {p : unitInterval} (hp : (p : ℝ) = 1 / 2)
    {N x : ℕ} (hN : 0 < N) (hxN : x ≤ N) :
    ((integerWalk p).meanSetHittingTime ({(0 : ℤ), (N : ℤ)} : Set ℤ) (x : ℤ)).toReal =
      (x : ℝ) * ((N : ℝ) - (x : ℝ)) := by
  rw [integerWalk_toReal_meanSetHittingTime_pair_of_eq_half hp (Int.natCast_pos.mpr hN)
    (Int.natCast_nonneg x) (Int.ofNat_le.mpr hxN)]
  simp

end SymmetricExpectedDuration

/-! ### 3. Probability generating function of duration -/

section SymmetricPGF

private lemma coeff_zero_X_mul (P : PowerSeries ℝ) :
    PowerSeries.coeff 0 (PowerSeries.X * P) = 0 := by
  rw [PowerSeries.coeff_mul]
  simp [PowerSeries.coeff_X]

private lemma coeff_succ_X_mul (k : ℕ) (P : PowerSeries ℝ) :
    PowerSeries.coeff (k + 1) (PowerSeries.X * P) = PowerSeries.coeff k P := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (1, k)]
  · rw [PowerSeries.coeff_X, ite_eq_left rfl, one_mul]
  · intro ab hab hne
    rw [Finset.mem_antidiagonal] at hab
    have ha : ab.1 ≠ 1 := fun h1 ↦ hne (Prod.ext h1 (by omega))
    rw [PowerSeries.coeff_X, ite_eq_right ha, zero_mul]
  · intro hmem
    exfalso
    apply hmem
    rw [Finset.mem_antidiagonal]
    omega

/-- Exact step-`k` exit probability for the symmetric classical random walk on `{0, …, N}`
started at `x`. -/
private noncomputable def classicalSymExitAtProb (N : ℕ) : ℕ → ℕ → ℝ
  | 0, x => if x = 0 ∨ x = N then 1 else 0
  | k + 1, x =>
    if x = 0 ∨ x = N then 0
    else (1 / 2 : ℝ) * classicalSymExitAtProb N k (x - 1) +
      (1 / 2 : ℝ) * classicalSymExitAtProb N k (x + 1)

/-- Formal power series recurrence and boundary conditions for the probability generating function
`F x` of the game duration in the symmetric classical one-dimensional gambler's ruin game on
`{0, …, N}`: `F 0 = 1`, `F N = 1`, and
`F x = PowerSeries.X * ((1 / 2 : ℝ) • (F (x - 1) + F (x + 1)))` for `0 < x < N`. -/
def IsClassicalSymPGFRecurrence (N : ℕ) (F : ℕ → PowerSeries ℝ) : Prop :=
  F 0 = 1 ∧ F N = 1 ∧ ∀ x, 0 < x → x < N →
    F x = PowerSeries.X * ((1 / 2 : ℝ) • (F (x - 1) + F (x + 1)))

/-- Definitional unfolding of `IsClassicalSymPGFRecurrence`. -/
theorem isClassicalSymPGFRecurrence_def (N : ℕ) (F : ℕ → PowerSeries ℝ) :
    IsClassicalSymPGFRecurrence N F ↔
      F 0 = 1 ∧ F N = 1 ∧ ∀ x, 0 < x → x < N →
        F x = PowerSeries.X * ((1 / 2 : ℝ) • (F (x - 1) + F (x + 1))) :=
  Iff.rfl

/-- Characterization of `IsClassicalSymPGFRecurrence` by its boundary series and interior
power-series recurrence. -/
@[simp, grind =]
theorem isClassicalSymPGFRecurrence_iff (N : ℕ) (F : ℕ → PowerSeries ℝ) :
    IsClassicalSymPGFRecurrence N F ↔
      F 0 = 1 ∧ F N = 1 ∧ ∀ x, 0 < x → x < N →
        F x = PowerSeries.X * ((1 / 2 : ℝ) • (F (x - 1) + F (x + 1))) :=
  Iff.rfl

/-- Canonical duration probability generating function `F(x, t) = ∑ k, p_k(x) t^k` in
`PowerSeries ℝ` for the symmetric classical gambler's ruin walk on `{0, …, N}`. -/
noncomputable def classicalSymPGF (N x : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun k ↦ classicalSymExitAtProb N k x

/-- For every `N`, `classicalSymPGF N` satisfies `IsClassicalSymPGFRecurrence N`, proving that
the power-series recurrence is inhabited for all grid sizes. -/
theorem classicalSymPGF_satisfies (N : ℕ) :
    IsClassicalSymPGFRecurrence N (classicalSymPGF N) := by
  refine ⟨?_, ?_, ?_⟩
  · ext k; cases k <;> simp [classicalSymPGF, classicalSymExitAtProb]
  · ext k; cases k <;> simp [classicalSymPGF, classicalSymExitAtProb]
  · intro x hx0 hxN
    have hne : ¬(x = 0 ∨ x = N) := by omega
    ext k
    cases k with
    | zero =>
      rw [coeff_zero_X_mul]
      simp [classicalSymPGF, classicalSymExitAtProb, hne]
    | succ k =>
      rw [coeff_succ_X_mul]
      simp [classicalSymPGF, classicalSymExitAtProb, hne]

/-- Shifted formal power series recurrence `G(x, z) = F(x, 1 + z)` obtained under `t ↦ z + 1`:
`G 0 = 1`, `G N = 1`, and
`G x = (1 + PowerSeries.X) * ((1 / 2 : ℝ) • (G (x - 1) + G (x + 1)))` for `0 < x < N`. -/
def IsClassicalSymShiftedPGFRecurrence (N : ℕ) (G : ℕ → PowerSeries ℝ) : Prop :=
  G 0 = 1 ∧ G N = 1 ∧ ∀ x, 0 < x → x < N →
    G x = (1 + PowerSeries.X) * ((1 / 2 : ℝ) • (G (x - 1) + G (x + 1)))

/-- Definitional unfolding of `IsClassicalSymShiftedPGFRecurrence`. -/
theorem isClassicalSymShiftedPGFRecurrence_def (N : ℕ) (G : ℕ → PowerSeries ℝ) :
    IsClassicalSymShiftedPGFRecurrence N G ↔
      G 0 = 1 ∧ G N = 1 ∧ ∀ x, 0 < x → x < N →
        G x = (1 + PowerSeries.X) * ((1 / 2 : ℝ) • (G (x - 1) + G (x + 1))) :=
  Iff.rfl

/-- Characterization of `IsClassicalSymShiftedPGFRecurrence` by its boundary series and interior
recurrence. -/
@[simp, grind =]
theorem isClassicalSymShiftedPGFRecurrence_iff (N : ℕ) (G : ℕ → PowerSeries ℝ) :
    IsClassicalSymShiftedPGFRecurrence N G ↔
      G 0 = 1 ∧ G N = 1 ∧ ∀ x, 0 < x → x < N →
        G x = (1 + PowerSeries.X) * ((1 / 2 : ℝ) • (G (x - 1) + G (x + 1))) :=
  Iff.rfl

/-- Discrete Green operator solving `u x = (1/2) * (u (x - 1) + u (x + 1)) + r x` on `0 < x < N`
with `u 0 = u N = 0`. -/
private noncomputable def classicalGreen1D (N : ℕ) (r : ℕ → ℝ) (x : ℕ) : ℝ :=
  if x ≤ N then
    (2 / (N : ℝ)) *
      ((∑ y ∈ Finset.Ico 1 x, (y : ℝ) * ((N : ℝ) - (x : ℝ)) * r y) +
        (∑ y ∈ Finset.Ico x N, (x : ℝ) * ((N : ℝ) - (y : ℝ)) * r y))
  else 0

private lemma classicalGreen1D_zero (N : ℕ) (r : ℕ → ℝ) : classicalGreen1D N r 0 = 0 := by
  simp [classicalGreen1D]

private lemma classicalGreen1D_N (N : ℕ) (r : ℕ → ℝ) : classicalGreen1D N r N = 0 := by
  simp [classicalGreen1D]

private lemma classicalGreen1D_rec {N : ℕ} (hN : 0 < N) (r : ℕ → ℝ) {x : ℕ}
    (hx0 : 0 < x) (hxN : x < N) :
    classicalGreen1D N r x =
      (1 / 2 : ℝ) * (classicalGreen1D N r (x - 1) + classicalGreen1D N r (x + 1)) + r x := by
  have hx1 : 1 ≤ x := hx0
  have hx_le : x ≤ N := hxN.le
  have hxm1_le : x - 1 ≤ N := by omega
  have hxp1_le : x + 1 ≤ N := by omega
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hxm : ((x - 1 : ℕ) : ℝ) = (x : ℝ) - 1 := by rw [Nat.cast_sub hx1, Nat.cast_one]
  have hxp : ((x + 1 : ℕ) : ℝ) = (x : ℝ) + 1 := by push_cast; ring
  have hsplit_xp1 :
      (∑ y ∈ Finset.Ico 1 (x + 1), (y : ℝ) * ((N : ℝ) - ((x + 1 : ℕ) : ℝ)) * r y) =
        (∑ y ∈ Finset.Ico 1 x, (y : ℝ) * ((N : ℝ) - ((x + 1 : ℕ) : ℝ)) * r y) +
          (x : ℝ) * ((N : ℝ) - ((x + 1 : ℕ) : ℝ)) * r x :=
    Finset.sum_Ico_succ_top hx1 _
  have hsplit_x_top :
      (∑ y ∈ Finset.Ico 1 x, (y : ℝ) * ((N : ℝ) - (x : ℝ)) * r y) =
        (∑ y ∈ Finset.Ico 1 (x - 1), (y : ℝ) * ((N : ℝ) - (x : ℝ)) * r y) +
          ((x - 1 : ℕ) : ℝ) * ((N : ℝ) - (x : ℝ)) * r (x - 1) := by
    rcases eq_or_lt_of_le hx1 with rfl | hx2
    · simp
    · rw [← Nat.sub_add_cancel hx1]
      exact Finset.sum_Ico_succ_top (by omega) _
  have hsplit_xm1_bot :
      (∑ y ∈ Finset.Ico (x - 1) N, ((x - 1 : ℕ) : ℝ) * ((N : ℝ) - (y : ℝ)) * r y) =
        ((x - 1 : ℕ) : ℝ) * ((N : ℝ) - ((x - 1 : ℕ) : ℝ)) * r (x - 1) +
          ∑ y ∈ Finset.Ico x N, ((x - 1 : ℕ) : ℝ) * ((N : ℝ) - (y : ℝ)) * r y := by
    have h := Finset.sum_eq_sum_Ico_succ_bot (by omega : x - 1 < N)
      (fun y ↦ ((x - 1 : ℕ) : ℝ) * ((N : ℝ) - (y : ℝ)) * r y)
    rwa [Nat.sub_add_cancel hx1] at h
  have hsplit_x_bot :
      (∑ y ∈ Finset.Ico x N, (x : ℝ) * ((N : ℝ) - (y : ℝ)) * r y) =
        (x : ℝ) * ((N : ℝ) - (x : ℝ)) * r x +
          ∑ y ∈ Finset.Ico (x + 1) N, (x : ℝ) * ((N : ℝ) - (y : ℝ)) * r y :=
    Finset.sum_eq_sum_Ico_succ_bot hxN _
  have hsplit_xm1_bot2 :
      (∑ y ∈ Finset.Ico x N, ((x - 1 : ℕ) : ℝ) * ((N : ℝ) - (y : ℝ)) * r y) =
        ((x - 1 : ℕ) : ℝ) * ((N : ℝ) - (x : ℝ)) * r x +
          ∑ y ∈ Finset.Ico (x + 1) N, ((x - 1 : ℕ) : ℝ) * ((N : ℝ) - (y : ℝ)) * r y :=
    Finset.sum_eq_sum_Ico_succ_bot hxN _
  have hsplit_xp1_top2 :
      (∑ y ∈ Finset.Ico 1 x, (y : ℝ) * ((N : ℝ) - ((x + 1 : ℕ) : ℝ)) * r y) =
        (∑ y ∈ Finset.Ico 1 (x - 1), (y : ℝ) * ((N : ℝ) - ((x + 1 : ℕ) : ℝ)) * r y) +
          ((x - 1 : ℕ) : ℝ) * ((N : ℝ) - ((x + 1 : ℕ) : ℝ)) * r (x - 1) := by
    rcases eq_or_lt_of_le hx1 with rfl | hx2
    · simp
    · rw [← Nat.sub_add_cancel hx1]
      exact Finset.sum_Ico_succ_top (by omega) _
  have hsum1 : (∑ y ∈ Finset.Ico 1 (x - 1), (y : ℝ) * ((N : ℝ) - (x : ℝ)) * r y) =
      (1 / 2 : ℝ) * ((∑ y ∈ Finset.Ico 1 (x - 1), (y : ℝ) * ((N : ℝ) - ((x - 1 : ℕ) : ℝ)) * r y) +
        (∑ y ∈ Finset.Ico 1 (x - 1), (y : ℝ) * ((N : ℝ) - ((x + 1 : ℕ) : ℝ)) * r y)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hxm, hxp]; ring
  have hsum2 : (∑ y ∈ Finset.Ico (x + 1) N, (x : ℝ) * ((N : ℝ) - (y : ℝ)) * r y) =
      (1 / 2 : ℝ) *
        ((∑ y ∈ Finset.Ico (x + 1) N, ((x - 1 : ℕ) : ℝ) * ((N : ℝ) - (y : ℝ)) * r y) +
          (∑ y ∈ Finset.Ico (x + 1) N, ((x + 1 : ℕ) : ℝ) * ((N : ℝ) - (y : ℝ)) * r y)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hxm, hxp]; ring
  simp only [classicalGreen1D, hx_le, hxm1_le, hxp1_le, ↓reduceIte]
  rw [hsplit_xp1, hsplit_xp1_top2, hsplit_x_top, hsplit_xm1_bot, hsplit_xm1_bot2, hsplit_x_bot,
    hsum1, hsum2, hxm, hxp]
  field_simp [hN_ne]
  simp only [mul_comm]
  ring

/-- Iterative binomial moment sequence `m_k(x)` for the shifted PGF `G(x, z) = F(x, 1 + z)`. -/
private noncomputable def classicalSymBinomMoment (N : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | k + 1, x =>
    classicalGreen1D N (fun y ↦
      (1 / 2 : ℝ) * (classicalSymBinomMoment N k (y - 1) + classicalSymBinomMoment N k (y + 1))) x

/-- Canonical shifted duration probability generating function `G(x, z) = F(x, 1 + z)` in
`PowerSeries ℝ` for the symmetric classical gambler's ruin walk on `{0, …, N}`. -/
noncomputable def classicalSymShiftedPGF (N x : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun k ↦ classicalSymBinomMoment N k x

/-- For every `0 < N`, `classicalSymShiftedPGF N` satisfies
`IsClassicalSymShiftedPGFRecurrence N`, proving non-vacuity for all grid sizes. -/
theorem classicalSymShiftedPGF_satisfies {N : ℕ} (hN : 0 < N) :
    IsClassicalSymShiftedPGFRecurrence N (classicalSymShiftedPGF N) := by
  refine ⟨?_, ?_, ?_⟩
  · ext k; cases k <;> simp [classicalSymShiftedPGF, classicalSymBinomMoment, classicalGreen1D_zero]
  · ext k; cases k <;> simp [classicalSymShiftedPGF, classicalSymBinomMoment, classicalGreen1D_N]
  · intro x hx0 hxN
    ext k
    cases k with
    | zero =>
      rw [add_mul, one_mul, map_add, coeff_zero_X_mul, add_zero]
      simp [classicalSymShiftedPGF, classicalSymBinomMoment, smul_eq_mul]; ring
    | succ k =>
      rw [add_mul, one_mul, map_add, coeff_succ_X_mul]
      simp only [classicalSymShiftedPGF, PowerSeries.coeff_mk, classicalSymBinomMoment,
        map_smul, map_add, smul_eq_mul]
      exact classicalGreen1D_rec hN _ hx0 hxN

/-- The constant coefficient of any solution `G` of `IsClassicalSymShiftedPGFRecurrence N G`
(for `0 < N`) equals `1` for all `x ≤ N`. -/
theorem classical_sym_shifted_pgf_coeff_zero_eq_one {N : ℕ} (hN : 0 < N)
    {G : ℕ → PowerSeries ℝ} (hG : IsClassicalSymShiftedPGFRecurrence N G) :
    ∀ x ≤ N, PowerSeries.coeff 0 (G x) = 1 := by
  rw [isClassicalSymShiftedPGFRecurrence_def] at hG
  rcases hG with ⟨hG0, hGN, hG_rec⟩
  have hzero := sym_harmonic_eq_zero_of_zero_boundaries hN
    (h := fun x ↦ PowerSeries.coeff 0 (G x) - 1)
    (by simp [hG0]) (by simp [hGN]) fun x hx0 hxN ↦ by
      have hrec := congrArg (PowerSeries.coeff 0) (hG_rec x hx0 hxN)
      rw [add_mul, one_mul, map_add, coeff_zero_X_mul, add_zero,
        map_smul, map_add, smul_eq_mul] at hrec
      linarith
  intro x hxN
  exact sub_eq_zero.mp (hzero x hxN)

/-- The linear coefficient `PowerSeries.coeff 1 (G x)` of any solution `G` of
`IsClassicalSymShiftedPGFRecurrence N G` (for `0 < N`) satisfies
`IsClassicalSymExpRecurrence N`. -/
theorem classical_sym_shifted_pgf_coeff_one_recurrence {N : ℕ} (hN : 0 < N)
    {G : ℕ → PowerSeries ℝ} (hG : IsClassicalSymShiftedPGFRecurrence N G) :
    IsClassicalSymExpRecurrence N (fun x ↦ PowerSeries.coeff 1 (G x)) := by
  have hcoeff0 := classical_sym_shifted_pgf_coeff_zero_eq_one hN hG
  rw [isClassicalSymShiftedPGFRecurrence_def] at hG
  rcases hG with ⟨hG0, hGN, hG_rec⟩
  rw [isClassicalSymExpRecurrence_def]
  refine ⟨by simp [hG0], by simp [hGN], fun x hx0 hxN ↦ ?_⟩
  have hrec := congrArg (PowerSeries.coeff 1) (hG_rec x hx0 hxN)
  rw [add_mul, one_mul, map_add, coeff_succ_X_mul,
    map_smul, map_add, smul_eq_mul, map_smul, map_add, smul_eq_mul,
    hcoeff0 (x - 1) (by omega), hcoeff0 (x + 1) (by omega)] at hrec
  linarith

/-- For `0 < N` and any `G` satisfying `IsClassicalSymShiftedPGFRecurrence N G`, the linear
coefficient `PowerSeries.coeff 1 (G x)` (corresponding to `∂_t F(x, 1)`) equals the expected
duration `(x : ℝ) * ((N : ℝ) - (x : ℝ))` for all `x ≤ N`. -/
theorem classical_sym_shifted_pgf_coeff_one_eq {N : ℕ} (hN : 0 < N)
    {G : ℕ → PowerSeries ℝ} (hG : IsClassicalSymShiftedPGFRecurrence N G) :
    ∀ x ≤ N, PowerSeries.coeff 1 (G x) = (x : ℝ) * ((N : ℝ) - (x : ℝ)) :=
  classical_sym_exp_eq hN (classical_sym_shifted_pgf_coeff_one_recurrence hN hG)

end SymmetricPGF

/-! ### 4. Asymmetric classical winning probability (Edwards' telescoping proof) -/

section AsymmetricProbability

/-- Recurrence relation and boundary conditions for the winning probability of the asymmetric
classical one-dimensional gambler's ruin game on `{0, …, N}` with right-step probability `p` and
left-step probability `q`: `f 0 = 0`, `f N = 1`, and `f x = q * f (x - 1) + p * f (x + 1)` for
`0 < x < N`. -/
def IsClassicalAsymProbRecurrence (N : ℕ) (p q : ℝ) (f : ℕ → ℝ) : Prop :=
  f 0 = 0 ∧ f N = 1 ∧ ∀ x, 0 < x → x < N → f x = q * f (x - 1) + p * f (x + 1)

/-- Definitional unfolding of `IsClassicalAsymProbRecurrence`. -/
theorem isClassicalAsymProbRecurrence_def (N : ℕ) (p q : ℝ) (f : ℕ → ℝ) :
    IsClassicalAsymProbRecurrence N p q f ↔
      f 0 = 0 ∧ f N = 1 ∧ ∀ x, 0 < x → x < N → f x = q * f (x - 1) + p * f (x + 1) :=
  Iff.rfl

/-- Characterization of `IsClassicalAsymProbRecurrence` by its boundary values and interior
asymmetric three-term recurrence. -/
@[simp, grind =]
theorem isClassicalAsymProbRecurrence_iff (N : ℕ) (p q : ℝ) (f : ℕ → ℝ) :
    IsClassicalAsymProbRecurrence N p q f ↔
      f 0 = 0 ∧ f N = 1 ∧ ∀ x, 0 < x → x < N → f x = q * f (x - 1) + p * f (x + 1) :=
  Iff.rfl

/-- First-difference step identity in Edwards' proof: when `p + q = 1` and `p ≠ 0`, any interior
solution satisfies `f (x + 1) - f x = (q / p) * (f x - f (x - 1))` for `0 < x < N`. -/
theorem edwards_diff_step {N : ℕ} {p q : ℝ} (hpq : p + q = 1) (hp0 : p ≠ 0) {f : ℕ → ℝ}
    (hf : IsClassicalAsymProbRecurrence N p q f) {x : ℕ} (hx0 : 0 < x) (hxN : x < N) :
    f (x + 1) - f x = (q / p) * (f x - f (x - 1)) := by
  rw [isClassicalAsymProbRecurrence_def] at hf
  have hrec := hf.2.2 x hx0 hxN
  have hmul : p * (f (x + 1) - f x) = q * (f x - f (x - 1)) := by
    linear_combination -hrec - f x * hpq
  field_simp [hp0]
  linarith

/-- Iterated first-difference identity in Edwards' proof: when `p + q = 1` and `p ≠ 0`,
`f (x + 1) - f x = (q / p) ^ x * f 1` for every `x < N`. -/
theorem edwards_diff_pow {N : ℕ} {p q : ℝ} (hpq : p + q = 1) (hp0 : p ≠ 0) {f : ℕ → ℝ}
    (hf : IsClassicalAsymProbRecurrence N p q f) :
    ∀ x < N, f (x + 1) - f x = (q / p) ^ x * f 1 := by
  have hf0 : f 0 = 0 := (isClassicalAsymProbRecurrence_def N p q f).mp hf |>.1
  intro x
  induction x with
  | zero =>
    intro _
    simp [hf0]
  | succ k ih =>
    intro hkN
    rw [edwards_diff_step hpq hp0 hf (Nat.succ_pos k) hkN]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    rw [ih (by omega), pow_succ']
    ring

private lemma one_sub_ratio_ne_zero {p q : ℝ} (hp0 : p ≠ 0) (hp_ne_q : p ≠ q) :
    1 - q / p ≠ 0 := by
  have hpq_ne : p - q ≠ 0 := sub_ne_zero.mpr hp_ne_q
  intro h
  have h1 : (p - q) / p = 0 := by
    calc (p - q) / p = 1 - q / p := by field_simp [hp0]
      _ = 0 := h
  exact (div_ne_zero hpq_ne hp0) h1

private lemma one_sub_ratio_pow_ne_zero {N : ℕ} (hN : 0 < N) {p q : ℝ} (hpq : p + q = 1)
    (hp0 : p ≠ 0) (hp_ne_q : p ≠ q) :
    1 - (q / p) ^ N ≠ 0 := by
  intro h
  have hpow : (q / p) ^ N = 1 := (sub_eq_zero.mp h).symm
  have hsq : ((q / p) ^ 2) ^ N = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hpow, one_pow]
  have hpm : (q / p) ^ 2 = 1 := (pow_eq_one_iff_of_nonneg (sq_nonneg _) hN.ne').mp hsq
  rcases sq_eq_one_iff.mp hpm with hr1 | hrm1
  · exact one_sub_ratio_ne_zero hp0 hp_ne_q (sub_eq_zero.mpr hr1.symm)
  · have hq : q = -p := by
      have hdiv := (div_eq_iff hp0).mp hrm1
      linarith
    linarith

private lemma geom_sum_one_sub (r : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, r ^ j) * (1 - r) = 1 - r ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    ring

/-- Geometric-sum expression in Edwards' proof: when `p + q = 1`, `p ≠ 0`, and `p ≠ q`, for every
`x ≤ N`, `f x = (∑ j ∈ Finset.range x, (q / p) ^ j) * f 1` and
`f x = ((1 - (q / p) ^ x) / (1 - q / p)) * f 1`. -/
theorem edwards_sum_geom {N : ℕ} {p q : ℝ} (hpq : p + q = 1) (hp0 : p ≠ 0) (hp_ne_q : p ≠ q)
    {f : ℕ → ℝ} (hf : IsClassicalAsymProbRecurrence N p q f) :
    ∀ x ≤ N,
      f x = (∑ j ∈ Finset.range x, (q / p) ^ j) * f 1 ∧
        f x = ((1 - (q / p) ^ x) / (1 - q / p)) * f 1 := by
  have hf0 : f 0 = 0 := (isClassicalAsymProbRecurrence_def N p q f).mp hf |>.1
  have hr_ne : 1 - q / p ≠ 0 := one_sub_ratio_ne_zero hp0 hp_ne_q
  have hsum : ∀ x ≤ N, f x = (∑ j ∈ Finset.range x, (q / p) ^ j) * f 1 := by
    intro x
    induction x with
    | zero =>
      intro _
      simp [hf0]
    | succ k ih =>
      intro hkN
      have hdiff := edwards_diff_pow hpq hp0 hf k (by omega)
      have hprev := ih (by omega)
      rw [Finset.sum_range_succ, add_mul, ← hprev]
      linarith
  intro x hxN
  refine ⟨hsum x hxN, ?_⟩
  rw [hsum x hxN]
  congr 1
  exact eq_div_of_mul_eq hr_ne (geom_sum_one_sub (q / p) x)

/-- Closed-form solution for the asymmetric classical winning probability via Edwards' telescoping
proof: when `p + q = 1`, `p ≠ 0`, `p ≠ q`, and `0 < N`, any solution `f` of
`IsClassicalAsymProbRecurrence N p q f` satisfies `f 1 = (1 - q / p) / (1 - (q / p) ^ N)` and
`f x = (1 - (q / p) ^ x) / (1 - (q / p) ^ N)` for every `x ≤ N`. -/
theorem classical_asym_prob_eq {N : ℕ} (hN : 0 < N) {p q : ℝ} (hpq : p + q = 1) (hp0 : p ≠ 0)
    (hp_ne_q : p ≠ q) {f : ℕ → ℝ} (hf : IsClassicalAsymProbRecurrence N p q f) :
    f 1 = (1 - q / p) / (1 - (q / p) ^ N) ∧
      ∀ x ≤ N, f x = (1 - (q / p) ^ x) / (1 - (q / p) ^ N) := by
  have hfN : f N = 1 := (isClassicalAsymProbRecurrence_def N p q f).mp hf |>.2.1
  have hr_ne : 1 - q / p ≠ 0 := one_sub_ratio_ne_zero hp0 hp_ne_q
  have hden_ne : 1 - (q / p) ^ N ≠ 0 := one_sub_ratio_pow_ne_zero hN hpq hp0 hp_ne_q
  have hN_geom := (edwards_sum_geom hpq hp0 hp_ne_q hf N le_rfl).2
  rw [hfN] at hN_geom
  have hf1 : f 1 = (1 - q / p) / (1 - (q / p) ^ N) := by
    field_simp [hr_ne, hden_ne] at hN_geom ⊢
    linarith
  refine ⟨hf1, fun x hxN ↦ ?_⟩
  rw [(edwards_sum_geom hpq hp0 hp_ne_q hf x hxN).2, hf1]
  field_simp [hr_ne, hden_ne]

/-- For `p : unitInterval` with `0 < (p : ℝ) < 1`, `(p : ℝ) ≠ 1 / 2`, `0 < N`, and `x ≤ N`, the
probability that `TauCeti.Probability.integerWalk p` started at `(x : ℤ)` hits `(N : ℤ)` strictly
before `(0 : ℤ)` equals
`(1 - ((1 - (p : ℝ)) / (p : ℝ)) ^ x) / (1 - ((1 - (p : ℝ)) / (p : ℝ)) ^ N)`. -/
theorem integerWalk_hitBeforeProb_classical_asym {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (hp_ne : (p : ℝ) ≠ 1 / 2) {N x : ℕ} (hN : 0 < N) (hxN : x ≤ N) :
    (integerWalk p).hitBeforeProb {(N : ℤ)} {(0 : ℤ)} (x : ℤ) =
      (1 - ((1 - (p : ℝ)) / (p : ℝ)) ^ x) / (1 - ((1 - (p : ℝ)) / (p : ℝ)) ^ N) := by
  rw [integerWalk_hitBeforeProb_right_of_ne_half hp0 hp1 hp_ne (Int.natCast_pos.mpr hN)
    (Int.natCast_nonneg x) (Int.ofNat_le.mpr hxN)]
  simp only [sub_zero, zpow_natCast]

end AsymmetricProbability

/-! ### 5. Concrete Appendix A benchmark (`GGR.txt`) -/

section AppendixABenchmark

/-- The list `[f 1, f 2, …, f (N - 1)]` of interior winning probabilities returned by `ProbN(N)`
in Appendix A (`GGR.txt`). -/
def classicalSymProbList (N : ℕ) (f : ℕ → ℝ) : List ℝ :=
  (List.range (N - 1)).map fun i ↦ f (i + 1)

/-- The list `[g 1, g 2, …, g (N - 1)]` of interior expected durations returned by `ExpN(N)` in
Appendix A (`GGR.txt`). -/
def classicalSymExpList (N : ℕ) (g : ℕ → ℝ) : List ℝ :=
  (List.range (N - 1)).map fun i ↦ g (i + 1)

/-- Concrete Appendix A `GGR.txt` benchmark `ProbN(10)`: for `N = 10`, the unique solution `f` to
`IsClassicalSymProbRecurrence 10 f` evaluates on `x = 1, …, 9` to
`[1/10, 2/10, 3/10, 4/10, 1/2, 3/5, 7/10, 4/5, 9/10]`. -/
theorem classical_sym_prob_list_ten {f : ℕ → ℝ} (hf : IsClassicalSymProbRecurrence 10 f) :
    classicalSymProbList 10 f =
      [1 / 10, 2 / 10, 3 / 10, 4 / 10, 1 / 2, 3 / 5, 7 / 10, 4 / 5, 9 / 10] := by
  have hsol := classical_sym_prob_eq (by decide : 0 < 10) hf
  simp only [classicalSymProbList, Nat.reduceSub, List.range_succ, List.range_zero,
    List.map_cons, List.map_nil, List.nil_append, List.cons_append, Nat.reduceAdd]
  rw [hsol 1 (by decide), hsol 2 (by decide), hsol 3 (by decide), hsol 4 (by decide),
    hsol 5 (by decide), hsol 6 (by decide), hsol 7 (by decide), hsol 8 (by decide),
    hsol 9 (by decide)]
  norm_num

/-- Concrete Appendix A `GGR.txt` benchmark `ExpN(10)`: for `N = 10`, the unique solution `g` to
`IsClassicalSymExpRecurrence 10 g` evaluates on `x = 1, …, 9` to
`[9, 16, 21, 24, 25, 24, 21, 16, 9]`. -/
theorem classical_sym_exp_list_ten {g : ℕ → ℝ} (hg : IsClassicalSymExpRecurrence 10 g) :
    classicalSymExpList 10 g = [9, 16, 21, 24, 25, 24, 21, 16, 9] := by
  have hsol := classical_sym_exp_eq (by decide : 0 < 10) hg
  simp only [classicalSymExpList, Nat.reduceSub, List.range_succ, List.range_zero,
    List.map_cons, List.map_nil, List.nil_append, List.cons_append, Nat.reduceAdd]
  rw [hsol 1 (by decide), hsol 2 (by decide), hsol 3 (by decide), hsol 4 (by decide),
    hsol 5 (by decide), hsol 6 (by decide), hsol 7 (by decide), hsol 8 (by decide),
    hsol 9 (by decide)]
  norm_num

end AppendixABenchmark

end Papers.arxiv_2412_07667
