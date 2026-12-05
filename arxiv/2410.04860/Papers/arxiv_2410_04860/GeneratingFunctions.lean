module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Lazar, Svante Linusson,
   "Set-Valued Catalan Combinatorics", arXiv:2410.04860, https://arxiv.org/abs/2410.04860, DOI:
   https://doi.org/10.1137/24m1700533. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.PowerSeries.Sqrt
public import Papers.arxiv_2410_04860.MotzkinCatalan

/-!
# Generating Functions for Weighted Bicolored Motzkin Paths

This module formalizes Section 5 generating functions for weighted bicolored Motzkin paths of
`arXiv:2410.04860`:
1. Weighted generating polynomials `motzGenPoly`, `motz1GenPoly`, `motz2GenPoly`, `motz12GenPoly`
   and formal power series `motzGF`, `motz1GF`, `motz2GF`, `motz12GF`, together with the
   positive-length series `motz12PosGF := motz12GF - 1` matching the nonempty decomposition of
   the source paper.
2. Functional equations for $\mathbf{E}$, $\mathbf{E}^{\{1\}}$, and $\mathbf{E}^{\{1,2\}}$
   (Theorem 13, eqs. (607), (610), (616)), together with the counterexample and sharp repair for
   $\mathbf{E}^{\{2\}}$ (eq. (613)), which omits the initial-segment factor $(1 - ut)^{-1}$ in the
   source paper.
3. Explicit quadratic radical solutions using `PowerSeries.posSqrt` (Corollaries 14 and 15, eqs.
   (702), (714), (719)), the counterexample and sharp repair for eq. (717), and the first Taylor
   coefficients of $\mathbf{E}^{\{1,2\}}_{>0}$ through degree $4$ (Example 16).
4. Unweighted specialization (`U = D = u = d = 1`) and equal-horizontal specialization
   (`u = d = x`) connecting `motz12PosGF` to `PowerSeries.catalanSeries`.

All declarations are proved under standard Lean axioms.

## Source correspondence

Anchored to `Paper__Clean_for_ArXiv_.tex` (`arXiv:2410.04860v2`, lines 593–731).

## Formalization Notes

In `Paper__Clean_for_ArXiv_.tex` (`arXiv:2410.04860v2`), eq. (613)
and its consequence eq. (717) state
$\mathbf{E}^{\{2\}} = \frac{UDt^2\mathbf{E}}{1 - (UDt^2\mathbf{E} + ut)}$ and
$\mathbf{E}^{\{2\}} = \frac{1 - (u+d)t - \sqrt{\Delta}}{1 - (u-d)t + \sqrt{\Delta}}$.
That expression counts only $\mathrm{Motz}^2$ paths containing a down step and omits the
$u^* = (1 - ut)^{-1}$ prefix factor, giving constant term $0 \ne 1$ and $t^3$ coefficient
$3 \ne 5$ at $U = D = u = d = 1$. The sharp repaired equations proved here are
$(1 - (UDt^2 \mathbf{E} + ut)) \mathbf{E}^{\{2\}} = 1$ and
$(1 - (u - d)t + \sqrt{\Delta}) \mathbf{E}^{\{2\}} = 2$.
Additionally, eqs. (616), (719), and Example 16 omit the constant term $1$ from the empty path
$[] \in \mathrm{Motz}^{1,2}(0)$, so they govern `motz12PosGF := motz12GF - 1` (agreeing with
`motz12GF` in every degree $n \ge 1$).
-/

public section

namespace Papers.arxiv_2410_04860

open PowerSeries

section WeightsAndPolynomials

/-- Monomial weight `U ^ up * D ^ down * u ^ umber * d ^ denim` of a bicolored step list. -/
def stepWordWeight {R : Type*} [CommSemiring R] (U D u d : R) (w : List BicoloredStep) : R :=
  U ^ upCount w * D ^ downCount w * u ^ umberCount w * d ^ denimCount w

/-- Definitional expansion of `stepWordWeight`. -/
theorem stepWordWeight_def {R : Type*} [CommSemiring R] (U D u d : R)
    (w : List BicoloredStep) :
    stepWordWeight U D u d w =
      U ^ upCount w * D ^ downCount w * u ^ umberCount w * d ^ denimCount w := by
  rfl

@[simp] theorem stepWordWeight_nil {R : Type*} [CommSemiring R] (U D u d : R) :
    stepWordWeight U D u d [] = 1 := by
  simp [stepWordWeight_def]

@[simp] theorem stepWordWeight_cons {R : Type*} [CommSemiring R] (U D u d : R)
    (s : BicoloredStep) (w : List BicoloredStep) :
    stepWordWeight U D u d (s :: w) =
      (match s with | .U => U | .D => D | .u => u | .d => d) * stepWordWeight U D u d w := by
  cases s <;> simp only [stepWordWeight_def, upCount_cons, downCount_cons, umberCount_cons,
    denimCount_cons, reduceCtorEq, ↓reduceIte, add_zero, pow_succ] <;> ring

@[simp] theorem stepWordWeight_append {R : Type*} [CommSemiring R] (U D u d : R)
    (w₁ w₂ : List BicoloredStep) :
    stepWordWeight U D u d (w₁ ++ w₂) =
      stepWordWeight U D u d w₁ * stepWordWeight U D u d w₂ := by
  simp only [stepWordWeight_def, upCount_append, downCount_append, umberCount_append,
    denimCount_append, pow_add]
  ring

theorem map_stepWordWeight {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (U D u d : R) (w : List BicoloredStep) :
    φ (stepWordWeight U D u d w) = stepWordWeight (φ U) (φ D) (φ u) (φ d) w := by
  simp [stepWordWeight_def, map_mul, map_pow]

/-- Generating polynomial $E_n(U, D, u, d)$ over `MotzPath n`. -/
def motzGenPoly {R : Type*} [CommSemiring R] (n : ℕ) (U D u d : R) : R :=
  ∑ P : MotzPath n, stepWordWeight U D u d P.toList

/-- Generating polynomial $E_n^{\{1\}}(U, D, u, d)$ over `Motz1Path n`. -/
def motz1GenPoly {R : Type*} [CommSemiring R] (n : ℕ) (U D u d : R) : R :=
  ∑ P : Motz1Path n, stepWordWeight U D u d P.toList

/-- Generating polynomial $E_n^{\{2\}}(U, D, u, d)$ over `Motz2Path n`. -/
def motz2GenPoly {R : Type*} [CommSemiring R] (n : ℕ) (U D u d : R) : R :=
  ∑ P : Motz2Path n, stepWordWeight U D u d P.toList

/-- Generating polynomial $E_n^{\{1,2\}}(U, D, u, d)$ over `Motz12Path n`. -/
def motz12GenPoly {R : Type*} [CommSemiring R] (n : ℕ) (U D u d : R) : R :=
  ∑ P : Motz12Path n, stepWordWeight U D u d P.toList

theorem motzGenPoly_def {R : Type*} [CommSemiring R] (n : ℕ) (U D u d : R) :
    motzGenPoly n U D u d = ∑ P : MotzPath n, stepWordWeight U D u d P.toList := by rfl

theorem motz1GenPoly_def {R : Type*} [CommSemiring R] (n : ℕ) (U D u d : R) :
    motz1GenPoly n U D u d = ∑ P : Motz1Path n, stepWordWeight U D u d P.toList := by rfl

theorem motz2GenPoly_def {R : Type*} [CommSemiring R] (n : ℕ) (U D u d : R) :
    motz2GenPoly n U D u d = ∑ P : Motz2Path n, stepWordWeight U D u d P.toList := by rfl

theorem motz12GenPoly_def {R : Type*} [CommSemiring R] (n : ℕ) (U D u d : R) :
    motz12GenPoly n U D u d = ∑ P : Motz12Path n, stepWordWeight U D u d P.toList := by rfl

/-- Generating power series $\mathbf{E}(U, D, u, d; t) \in R\llbracket X\rrbracket$. -/
noncomputable def motzGF {R : Type*} [CommSemiring R] (U D u d : R) : R⟦X⟧ :=
  PowerSeries.mk (fun n ↦ motzGenPoly n U D u d)

/-- Generating power series $\mathbf{E}^{\{1\}}(U, D, u, d; t) \in R\llbracket X\rrbracket$. -/
noncomputable def motz1GF {R : Type*} [CommSemiring R] (U D u d : R) : R⟦X⟧ :=
  PowerSeries.mk (fun n ↦ motz1GenPoly n U D u d)

/-- Generating power series $\mathbf{E}^{\{2\}}(U, D, u, d; t) \in R\llbracket X\rrbracket$. -/
noncomputable def motz2GF {R : Type*} [CommSemiring R] (U D u d : R) : R⟦X⟧ :=
  PowerSeries.mk (fun n ↦ motz2GenPoly n U D u d)

/-- Generating power series $\mathbf{E}^{\{1,2\}}(U, D, u, d; t) \in R\llbracket X\rrbracket$
(including the degree-$0$ empty path). -/
noncomputable def motz12GF {R : Type*} [CommSemiring R] (U D u d : R) : R⟦X⟧ :=
  PowerSeries.mk (fun n ↦ motz12GenPoly n U D u d)

/-- Positive-length generating power series
$\mathbf{E}^{\{1,2\}}_{>0}(U, D, u, d; t) = \sum_{n \ge 1} E_n^{\{1,2\}} t^n$ over nonempty
birestricted paths. -/
noncomputable def motz12PosGF {R : Type*} [CommSemiring R] (U D u d : R) : R⟦X⟧ :=
  PowerSeries.mk (fun n ↦ if n = 0 then 0 else motz12GenPoly n U D u d)

@[simp] theorem coeff_motzGF {R : Type*} [CommSemiring R] (U D u d : R) (n : ℕ) :
    coeff n (motzGF U D u d) = motzGenPoly n U D u d := coeff_mk n _

@[simp] theorem coeff_motz1GF {R : Type*} [CommSemiring R] (U D u d : R) (n : ℕ) :
    coeff n (motz1GF U D u d) = motz1GenPoly n U D u d := coeff_mk n _

@[simp] theorem coeff_motz2GF {R : Type*} [CommSemiring R] (U D u d : R) (n : ℕ) :
    coeff n (motz2GF U D u d) = motz2GenPoly n U D u d := coeff_mk n _

@[simp] theorem coeff_motz12GF {R : Type*} [CommSemiring R] (U D u d : R) (n : ℕ) :
    coeff n (motz12GF U D u d) = motz12GenPoly n U D u d := coeff_mk n _

@[simp] theorem coeff_motz12PosGF_zero {R : Type*} [CommSemiring R] (U D u d : R) :
    coeff 0 (motz12PosGF U D u d) = 0 := by
  simp [motz12PosGF]

@[simp] theorem coeff_motz12PosGF_succ {R : Type*} [CommSemiring R] (U D u d : R) (n : ℕ) :
    coeff (n + 1) (motz12PosGF U D u d) = motz12GenPoly (n + 1) U D u d := by
  simp [motz12PosGF]

@[simp] theorem motzGenPoly_zero {R : Type*} [CommSemiring R] (U D u d : R) :
    motzGenPoly 0 U D u d = 1 := by
  let _ : Unique (MotzPath 0) :=
    { default := ⟨[], rfl, isNonnegPath_nil, by simp⟩
      uniq := fun P ↦ MotzPath.ext (List.eq_nil_of_length_eq_zero P.length_eq) }
  rw [motzGenPoly_def, Fintype.sum_unique]
  change stepWordWeight U D u d [] = 1; exact stepWordWeight_nil U D u d

@[simp] theorem motz1GenPoly_zero {R : Type*} [CommSemiring R] (U D u d : R) :
    motz1GenPoly 0 U D u d = 1 := by
  let _ : Unique (Motz1Path 0) :=
    { default := ⟨[], rfl, isNonnegPath_nil, by simp, noUmberAtZero_nil⟩
      uniq := fun P ↦ Motz1Path.ext (List.eq_nil_of_length_eq_zero P.length_eq) }
  rw [motz1GenPoly_def, Fintype.sum_unique]
  change stepWordWeight U D u d [] = 1; exact stepWordWeight_nil U D u d

@[simp] theorem motz2GenPoly_zero {R : Type*} [CommSemiring R] (U D u d : R) :
    motz2GenPoly 0 U D u d = 1 := by
  let _ : Unique (Motz2Path 0) :=
    { default := ⟨[], rfl, isNonnegPath_nil, by simp, noDenimBeforeFirstDown_nil⟩
      uniq := fun P ↦ Motz2Path.ext (List.eq_nil_of_length_eq_zero P.length_eq) }
  rw [motz2GenPoly_def, Fintype.sum_unique]
  change stepWordWeight U D u d [] = 1; exact stepWordWeight_nil U D u d

@[simp] theorem motz12GenPoly_zero {R : Type*} [CommSemiring R] (U D u d : R) :
    motz12GenPoly 0 U D u d = 1 := by
  let _ : Unique (Motz12Path 0) :=
    { default := ⟨[], rfl, isNonnegPath_nil, by simp, noUmberAtZero_nil,
        noDenimBeforeFirstDown_nil⟩
      uniq := fun P ↦ Motz12Path.ext (List.eq_nil_of_length_eq_zero P.length_eq) }
  rw [motz12GenPoly_def, Fintype.sum_unique]
  change stepWordWeight U D u d [] = 1; exact stepWordWeight_nil U D u d

@[simp] theorem motz12GenPoly_one {R : Type*} [CommSemiring R] (U D u d : R) :
    motz12GenPoly 1 U D u d = 0 := by
  have := isEmpty_motz12Path_one; rw [motz12GenPoly_def, Fintype.sum_empty]

theorem motz12GF_eq_one_add_motz12PosGF {R : Type*} [CommSemiring R] (U D u d : R) :
    motz12GF U D u d = 1 + motz12PosGF U D u d := by
  ext (_ | m)
  · rw [coeff_motz12GF, motz12GenPoly_zero, map_add, coeff_zero_one, coeff_motz12PosGF_zero,
      add_zero]
  · simp [coeff_one]

theorem motz12PosGF_eq_sub_one {R : Type*} [CommRing R] (U D u d : R) :
    motz12PosGF U D u d = motz12GF U D u d - 1 := by
  rw [motz12GF_eq_one_add_motz12PosGF, add_sub_cancel_left]

@[simp] theorem constantCoeff_motzGF {R : Type*} [CommSemiring R] (U D u d : R) :
    constantCoeff (motzGF U D u d) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_motzGF, motzGenPoly_zero]

@[simp] theorem constantCoeff_motz1GF {R : Type*} [CommSemiring R] (U D u d : R) :
    constantCoeff (motz1GF U D u d) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_motz1GF, motz1GenPoly_zero]

@[simp] theorem constantCoeff_motz2GF {R : Type*} [CommSemiring R] (U D u d : R) :
    constantCoeff (motz2GF U D u d) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_motz2GF, motz2GenPoly_zero]

@[simp] theorem constantCoeff_motz12GF {R : Type*} [CommSemiring R] (U D u d : R) :
    constantCoeff (motz12GF U D u d) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_motz12GF, motz12GenPoly_zero]

@[simp] theorem constantCoeff_motz12PosGF {R : Type*} [CommSemiring R] (U D u d : R) :
    constantCoeff (motz12PosGF U D u d) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_motz12PosGF_zero]

theorem map_motzGF {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S) (U D u d : R) :
    map φ (motzGF U D u d) = motzGF (φ U) (φ D) (φ u) (φ d) := by
  ext n; simp [motzGenPoly_def, map_sum, map_stepWordWeight]

theorem map_motz1GF {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (U D u d : R) : map φ (motz1GF U D u d) = motz1GF (φ U) (φ D) (φ u) (φ d) := by
  ext n; simp [motz1GenPoly_def, map_sum, map_stepWordWeight]

theorem map_motz2GF {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (U D u d : R) : map φ (motz2GF U D u d) = motz2GF (φ U) (φ D) (φ u) (φ d) := by
  ext n; simp [motz2GenPoly_def, map_sum, map_stepWordWeight]

theorem map_motz12GF {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (U D u d : R) : map φ (motz12GF U D u d) = motz12GF (φ U) (φ D) (φ u) (φ d) := by
  ext n; simp [motz12GenPoly_def, map_sum, map_stepWordWeight]

theorem map_motz12PosGF {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (U D u d : R) : map φ (motz12PosGF U D u d) = motz12PosGF (φ U) (φ D) (φ u) (φ d) := by
  ext (_ | m) <;> simp [motz12GenPoly_def, map_sum, map_stepWordWeight]

theorem motzGF_swap_UD {R : Type*} [CommSemiring R] (U D u d : R) :
    motzGF D U u d = motzGF U D u d := by
  ext n; simp only [coeff_motzGF, motzGenPoly_def]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  simp only [stepWordWeight_def, P.upCount_eq_downCount]; ring

theorem motz1GF_swap_UD {R : Type*} [CommSemiring R] (U D u d : R) :
    motz1GF D U u d = motz1GF U D u d := by
  ext n; simp only [coeff_motz1GF, motz1GenPoly_def]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  simp only [stepWordWeight_def, P.upCount_eq_downCount]; ring

theorem motz2GF_swap_UD {R : Type*} [CommSemiring R] (U D u d : R) :
    motz2GF D U u d = motz2GF U D u d := by
  ext n; simp only [coeff_motz2GF, motz2GenPoly_def]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  have h := P.toMotzPath.upCount_eq_downCount
  simp only [Motz2Path.toList_toMotzPath] at h
  simp only [stepWordWeight_def, h]; ring

theorem motz12GF_swap_UD {R : Type*} [CommSemiring R] (U D u d : R) :
    motz12GF D U u d = motz12GF U D u d := by
  ext n; simp only [coeff_motz12GF, motz12GenPoly_def]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  simp only [stepWordWeight_def, P.upCount_eq_downCount]; ring

theorem motz12PosGF_swap_UD {R : Type*} [CommSemiring R] (U D u d : R) :
    motz12PosGF D U u d = motz12PosGF U D u d := by
  ext (_ | m)
  · simp
  · simp only [coeff_motz12PosGF_succ, motz12GenPoly_def]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    simp only [stepWordWeight_def, P.upCount_eq_downCount]; ring

end WeightsAndPolynomials

section PathDecompositions

private lemma prefixHeight_take (w : List BicoloredStep) (m j : ℕ) (hjm : j ≤ m) :
    prefixHeight (w.take m) j = prefixHeight w j := by
  rw [prefixHeight_def, prefixHeight_def, List.take_take, Nat.min_eq_left hjm]

private lemma prefixHeight_cons_horiz {s : BicoloredStep} (hs : s = .u ∨ s = .d)
    (w : List BicoloredStep) (j : ℕ) :
    prefixHeight (s :: w) (j + 1) = prefixHeight w j := by
  have hsd : stepDelta s = 0 := by
    rcases hs with rfl | rfl <;> [exact stepDelta_u; exact stepDelta_d]
  rw [prefixHeight_cons_succ, hsd, zero_add]

private lemma isNonnegPath_cons_horiz_iff {s : BicoloredStep} (hs : s = .u ∨ s = .d)
    (w : List BicoloredStep) :
    IsNonnegPath (s :: w) ↔ IsNonnegPath w := by
  rw [isNonnegPath_iff, isNonnegPath_iff]
  refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
  · simpa only [prefixHeight_cons_horiz hs] using h (j + 1) (by simp; omega)
  · rcases j with _ | j
    · simp
    · simp only [List.length_cons] at hj
      rw [prefixHeight_cons_horiz hs]
      exact h j (by omega)

private lemma prefixHeight_arch_mid {w₁ w₂ : List BicoloredStep} {j : ℕ}
    (hj : j ≤ w₁.length) :
    prefixHeight (.U :: w₁ ++ .D :: w₂) (j + 1) = 1 + prefixHeight w₁ j := by
  have htake : (.U :: w₁ ++ .D :: w₂).take (j + 1) = .U :: w₁.take j := by
    rw [List.cons_append, List.take_succ_cons, List.take_append_of_le_length hj]
  rw [prefixHeight_def, htake, List.map_cons, List.sum_cons, stepDelta_U, ← prefixHeight_def]

private lemma prefixHeight_arch_post {w₁ w₂ : List BicoloredStep}
    (hz : prefixHeight w₁ w₁.length = 0) (j : ℕ) :
    prefixHeight (.U :: w₁ ++ .D :: w₂) (w₁.length + 2 + j) = prefixHeight w₂ j := by
  have htake : (.U :: w₁ ++ .D :: w₂).take (w₁.length + 2 + j) =
      (.U :: w₁ ++ [.D]) ++ w₂.take j := by
    have h1 : w₁.length + 2 + j = (BicoloredStep.U :: w₁ ++ [BicoloredStep.D]).length + j := by
      simp
    have h2 : BicoloredStep.U :: w₁ ++ .D :: w₂ =
        (BicoloredStep.U :: w₁ ++ [BicoloredStep.D]) ++ w₂ := by simp [List.append_assoc]
    rw [h2, h1, List.take_append, List.take_of_length_le (Nat.le_add_right _ j),
      Nat.add_sub_cancel_left]
  have hpref : ((BicoloredStep.U :: w₁ ++ [BicoloredStep.D]).map stepDelta).sum = 0 := by
    have h0 : prefixHeight (BicoloredStep.U :: w₁ ++ [BicoloredStep.D])
        (BicoloredStep.U :: w₁ ++ [BicoloredStep.D]).length = 0 := by
      rw [prefixHeight_length] at hz ⊢
      simp only [List.cons_append, upCount_cons, downCount_cons, upCount_append, downCount_append,
        upCount_nil, downCount_nil, reduceCtorEq, ↓reduceIte, add_zero]; omega
    rwa [prefixHeight_def, List.take_length] at h0
  rw [prefixHeight_def, htake, List.map_append, List.sum_append, hpref, zero_add,
    ← prefixHeight_def]

private lemma isNonnegPath_arch {w₁ w₂ : List BicoloredStep}
    (hz : prefixHeight w₁ w₁.length = 0) (h1 : IsNonnegPath w₁) (h2 : IsNonnegPath w₂) :
    IsNonnegPath (.U :: w₁ ++ .D :: w₂) := by
  rw [isNonnegPath_iff]; intro j _
  rcases j with _ | j
  · simp
  · rcases le_or_gt j w₁.length with hj1 | hj1
    · rw [prefixHeight_arch_mid hj1]; have hp := h1.prefixHeight_nonneg j; omega
    · rw [show j + 1 = w₁.length + 2 + (j - (w₁.length + 1)) by omega, prefixHeight_arch_post hz]
      exact h2.prefixHeight_nonneg (j - (w₁.length + 1))

private lemma firstReturn_arch {n : ℕ} (P : MotzPath (n + 1))
    (hhead : P.toList.head (by intro h; have hl := P.length_eq; simp [h] at hl) = .U) :
    ∃ (a : Fin n) (P₁ : MotzPath a.1) (P₂ : MotzPath (n - 1 - a.1)),
      P.toList = .U :: P₁.toList ++ .D :: P₂.toList ∧
      ∀ k ≤ a.1, 0 < prefixHeight P.toList (k + 1) := by
  have hPne : P.toList ≠ [] := by intro h; have hl := P.length_eq; simp [h] at hl
  rcases hcons : P.toList with _ | ⟨s, rest⟩
  · exact absurd hcons hPne
  · simp only [hcons, List.head_cons] at hhead; subst hhead
    have hrest_len : rest.length = n := by
      have hl := P.length_eq; simp only [hcons, List.length_cons, Nat.add_right_cancel_iff] at hl
      exact hl
    have hnonneg : IsNonnegPath (.U :: rest) := hcons ▸ P.nonneg
    have hend : prefixHeight (.U :: rest) (rest.length + 1) = 0 := by
      have he := P.end_zero; rwa [hcons, ← hrest_len] at he
    have hn_pos : 0 < rest.length := by
      by_contra h0
      have hnil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [hnil] at hend
    let S : Finset (Fin rest.length) :=
      Finset.univ.filter fun m ↦ prefixHeight (.U :: rest) (m.1 + 2) = 0
    have hS : S.Nonempty := ⟨⟨rest.length - 1, Nat.sub_lt hn_pos Nat.one_pos⟩, by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [show rest.length - 1 + 2 = rest.length + 1 by omega]⟩
    let m₀ := S.min' hS
    have hm₀_mem : prefixHeight (.U :: rest) (m₀.1 + 2) = 0 := by
      have hm := Finset.min'_mem S hS
      simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using hm
    have hpos_pre : ∀ k ≤ m₀.1, 0 < prefixHeight (.U :: rest) (k + 1) := by
      intro k hk
      rcases k with _ | k'
      · simp
      · have hk'_lt : k' < rest.length := by omega
        have hk'_not : (⟨k', hk'_lt⟩ : Fin rest.length) ∉ S := fun hmem ↦ by
          have hle : m₀.1 ≤ k' := Finset.min'_le S ⟨k', hk'_lt⟩ hmem; omega
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk'_not
        have hnn := hnonneg.prefixHeight_nonneg (k' + 2)
        rw [show k' + 1 + 1 = k' + 2 by omega]; omega
    have hm₀_step : rest[m₀.1] = .D := by
      have hsucc := prefixHeight_succ_of_lt (.U :: rest) (j := m₀.1 + 1) (by simp [m₀.2])
      simp only [List.getElem_cons_succ, hm₀_mem] at hsucc
      have hpos := hpos_pre m₀.1 le_rfl
      cases hs : rest[m₀.1] with
      | U => rw [hs, stepDelta_U] at hsucc; omega
      | D => rfl
      | u => rw [hs, stepDelta_u] at hsucc; omega
      | d => rw [hs, stepDelta_d] at hsucc; omega
    have hpre_eq_one : prefixHeight (.U :: rest) (m₀.1 + 1) = 1 := by
      have hsucc := prefixHeight_succ_of_lt (.U :: rest) (j := m₀.1 + 1) (by simp [m₀.2])
      simp only [List.getElem_cons_succ, hm₀_step, stepDelta_D, hm₀_mem] at hsucc; omega
    have hsplit : rest = rest.take m₀.1 ++ .D :: rest.drop (m₀.1 + 1) := by
      conv_lhs => rw [← List.take_append_drop m₀.1 rest, List.drop_eq_getElem_cons m₀.2, hm₀_step]
    let w₁ := rest.take m₀.1; let w₂ := rest.drop (m₀.1 + 1)
    have hw₁_len : w₁.length = m₀.1 := List.length_take_of_le m₀.2.le
    have hw₂_len : w₂.length = n - 1 - m₀.1 := by
      simp only [w₂, List.length_drop, hrest_len]; omega
    have hw₁_nonneg : IsNonnegPath w₁ := isNonnegPath_iff.mpr fun j hj ↦ by
      have hle : j ≤ m₀.1 := hw₁_len ▸ hj
      have hp := hpos_pre j hle; rw [prefixHeight_cons_succ, stepDelta_U] at hp
      change 0 ≤ prefixHeight (rest.take m₀.1) j; rw [prefixHeight_take rest m₀.1 j hle]; omega
    have hw₁_end : prefixHeight w₁ m₀.1 = 0 := by
      have hp := hpre_eq_one; rw [prefixHeight_cons_succ, stepDelta_U] at hp
      change prefixHeight (rest.take m₀.1) m₀.1 = 0
      rw [prefixHeight_take rest m₀.1 m₀.1 le_rfl]; omega
    have heq_list : .U :: rest = .U :: w₁ ++ .D :: w₂ := by rw [List.cons_append, ← hsplit]
    have hw₁_end' : prefixHeight w₁ w₁.length = 0 := hw₁_len ▸ hw₁_end
    have hw₂_nonneg : IsNonnegPath w₂ := isNonnegPath_iff.mpr fun j _ ↦ by
      have hp := hnonneg.prefixHeight_nonneg (w₁.length + 2 + j)
      rwa [heq_list, prefixHeight_arch_post hw₁_end'] at hp
    have hw₂_end : prefixHeight w₂ (n - 1 - m₀.1) = 0 := by
      have hm₀_lt : m₀.1 < n := hrest_len ▸ m₀.2
      have hidx : rest.length + 1 = w₁.length + 2 + (n - 1 - m₀.1) := by omega
      have hp := hend; rwa [heq_list, hidx, prefixHeight_arch_post hw₁_end'] at hp
    refine ⟨⟨m₀.1, hrest_len ▸ m₀.2⟩, ⟨w₁, hw₁_len, hw₁_nonneg, hw₁_end⟩,
      ⟨w₂, hw₂_len, hw₂_nonneg, hw₂_end⟩, ?_, hpos_pre⟩
    rw [List.cons_append]; exact congrArg (BicoloredStep.U :: ·) hsplit

private lemma firstReturn_not_lt {a₁ a₂ b₁ b₂ : ℕ} (P₁ : MotzPath a₁) (P₂ : MotzPath a₂)
    (Q₁ : MotzPath b₁) (Q₂ : MotzPath b₂)
    (heq : BicoloredStep.U :: P₁.toList ++ .D :: P₂.toList =
      BicoloredStep.U :: Q₁.toList ++ .D :: Q₂.toList) : ¬ (a₁ < b₁) := by
  intro hlt
  have hpre : prefixHeight (.U :: Q₁.toList ++ .D :: Q₂.toList) (a₁ + 2) =
      1 + prefixHeight Q₁.toList (a₁ + 1) :=
    prefixHeight_arch_mid (by rw [Q₁.length_eq]; omega)
  have hnn := Q₁.nonneg.prefixHeight_nonneg (a₁ + 1)
  rw [← heq] at hpre
  have hp1_end : prefixHeight P₁.toList P₁.toList.length = 0 := by
    rw [P₁.length_eq]; exact P₁.end_zero
  have hzero : prefixHeight (.U :: P₁.toList ++ .D :: P₂.toList) (a₁ + 2) = 0 := by
    have hidx : P₁.toList.length + 2 + 0 = a₁ + 2 := by rw [P₁.length_eq]
    rw [← hidx, prefixHeight_arch_post hp1_end 0, prefixHeight_zero]
  omega

private lemma firstReturn_unique {a₁ a₂ : ℕ} (P₁ : MotzPath a₁) (P₂ : MotzPath a₂)
    {b₁ b₂ : ℕ} (Q₁ : MotzPath b₁) (Q₂ : MotzPath b₂)
    (heq : BicoloredStep.U :: P₁.toList ++ .D :: P₂.toList =
      BicoloredStep.U :: Q₁.toList ++ .D :: Q₂.toList) : a₁ = b₁ :=
  Nat.le_antisymm (not_lt.mp (firstReturn_not_lt Q₁ Q₂ P₁ P₂ heq.symm))
    (not_lt.mp (firstReturn_not_lt P₁ P₂ Q₁ Q₂ heq))

private lemma arch_toLists_eq_of_eq {a₁ a₂ b₁ b₂ : ℕ}
    {P₁ : MotzPath a₁} {Q₁ : MotzPath a₂} {P₂ : MotzPath b₁} {Q₂ : MotzPath b₂} (ha : a₁ = a₂)
    (heq : BicoloredStep.U :: P₁.toList ++ .D :: P₂.toList =
      BicoloredStep.U :: Q₁.toList ++ .D :: Q₂.toList) :
    P₁.toList = Q₁.toList ∧ P₂.toList = Q₂.toList := by
  have h1 : P₁.toList ++ (.D :: P₂.toList) = Q₁.toList ++ (.D :: Q₂.toList) := by
    simpa [List.cons_append] using heq
  have hp1 := List.append_inj h1 (by rw [P₁.length_eq, Q₁.length_eq, ha])
  exact ⟨hp1.1, by simpa using hp1.2⟩

private noncomputable def motzDecompToAux (n : ℕ) :
    (w : List BicoloredStep) → w.length = n + 1 → IsNonnegPath w → prefixHeight w (n + 1) = 0 →
      MotzPath n ⊕ MotzPath n ⊕ (Σ a : Fin n, MotzPath a.1 × MotzPath (n - 1 - a.1))
  | [], hlen, _, _ => False.elim (by simp at hlen)
  | .D :: _, _, hnn, _ => False.elim (by have h1 := hnn.prefixHeight_nonneg 1; simp at h1)
  | .u :: rest, hlen, hnn, hez =>
    Sum.inl ⟨rest, by simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen; exact hlen,
      (isNonnegPath_cons_horiz_iff (Or.inl rfl) rest).mp hnn,
      by rwa [prefixHeight_cons_horiz (Or.inl rfl)] at hez⟩
  | .d :: rest, hlen, hnn, hez =>
    Sum.inr (Sum.inl ⟨rest,
      by simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen; exact hlen,
      (isNonnegPath_cons_horiz_iff (Or.inr rfl) rest).mp hnn,
      by rwa [prefixHeight_cons_horiz (Or.inr rfl)] at hez⟩)
  | .U :: rest, hlen, hnn, hez =>
    let h := firstReturn_arch ⟨.U :: rest, hlen, hnn, hez⟩ rfl
    Sum.inr (Sum.inr ⟨Classical.choose h, Classical.choose (Classical.choose_spec h),
      Classical.choose (Classical.choose_spec (Classical.choose_spec h))⟩)

private lemma motzDecompToAux_eq_of_eq {n : ℕ} {w₁ w₂ : List BicoloredStep} (hw : w₁ = w₂)
    (hlen₁ : w₁.length = n + 1) (hnn₁ : IsNonnegPath w₁) (hez₁ : prefixHeight w₁ (n + 1) = 0)
    (hlen₂ : w₂.length = n + 1) (hnn₂ : IsNonnegPath w₂) (hez₂ : prefixHeight w₂ (n + 1) = 0) :
    motzDecompToAux n w₁ hlen₁ hnn₁ hez₁ = motzDecompToAux n w₂ hlen₂ hnn₂ hez₂ := by
  subst hw; rfl

private def motzDecompInv (n : ℕ) :
    MotzPath n ⊕ MotzPath n ⊕ (Σ a : Fin n, MotzPath a.1 × MotzPath (n - 1 - a.1)) →
      MotzPath (n + 1)
  | Sum.inl Q => ⟨.u :: Q.toList, by simp [Q.length_eq],
      (isNonnegPath_cons_horiz_iff (Or.inl rfl) Q.toList).mpr Q.nonneg,
      by rw [prefixHeight_cons_horiz (Or.inl rfl)]; exact Q.end_zero⟩
  | Sum.inr (Sum.inl Q) => ⟨.d :: Q.toList, by simp [Q.length_eq],
      (isNonnegPath_cons_horiz_iff (Or.inr rfl) Q.toList).mpr Q.nonneg,
      by rw [prefixHeight_cons_horiz (Or.inr rfl)]; exact Q.end_zero⟩
  | Sum.inr (Sum.inr ⟨_, P₁, P₂⟩) =>
    have hp1_end : prefixHeight P₁.toList P₁.toList.length = 0 := by
      rw [P₁.length_eq]; exact P₁.end_zero
    have hlen : (BicoloredStep.U :: P₁.toList ++ .D :: P₂.toList).length = n + 1 := by
      simp [P₁.length_eq, P₂.length_eq]; omega
    have hez : prefixHeight (BicoloredStep.U :: P₁.toList ++ .D :: P₂.toList) (n + 1) = 0 := by
      have hidx : n + 1 = P₁.toList.length + 2 + P₂.toList.length := by
        simp [P₁.length_eq, P₂.length_eq]; omega
      rw [hidx, prefixHeight_arch_post hp1_end, P₂.length_eq]; exact P₂.end_zero
    ⟨.U :: P₁.toList ++ .D :: P₂.toList, hlen, isNonnegPath_arch hp1_end P₁.nonneg P₂.nonneg, hez⟩

private lemma motzDecomp_sigma_ext {n : ℕ} {a a' : Fin n} (ha : a = a')
    {P₁ : MotzPath a.1} {P₁' : MotzPath a'.1}
    {P₂ : MotzPath (n - 1 - a.1)} {P₂' : MotzPath (n - 1 - a'.1)}
    (h1 : P₁.toList = P₁'.toList) (h2 : P₂.toList = P₂'.toList) :
    (⟨a, (P₁, P₂)⟩ : Σ x : Fin n, MotzPath x.1 × MotzPath (n - 1 - x.1)) =
      ⟨a', (P₁', P₂')⟩ := by
  subst ha; exact congrArg (Sigma.mk a) (Prod.ext (MotzPath.ext h1) (MotzPath.ext h2))

/-- First-return decomposition of `MotzPath (n + 1)` into `u Q`, `d Q`, and `U P₁ D P₂`. -/
private noncomputable def motzDecompEquiv (n : ℕ) :
    MotzPath (n + 1) ≃
      MotzPath n ⊕ MotzPath n ⊕ (Σ a : Fin n, MotzPath a.1 × MotzPath (n - 1 - a.1)) where
  toFun P := motzDecompToAux n P.toList P.length_eq P.nonneg P.end_zero
  invFun := motzDecompInv n
  left_inv P := by
    rcases hcons : P.toList with _ | ⟨s, rest⟩
    · exact False.elim (by have hl := P.length_eq; simp [hcons] at hl)
    · have hlen' : (s :: rest).length = n + 1 := by rw [← hcons]; exact P.length_eq
      have hnn' : IsNonnegPath (s :: rest) := by rw [← hcons]; exact P.nonneg
      have hez' : prefixHeight (s :: rest) (n + 1) = 0 := by rw [← hcons]; exact P.end_zero
      dsimp only; rw [motzDecompToAux_eq_of_eq hcons _ _ _ hlen' hnn' hez']
      cases s with
      | u | d => ext1; exact hcons.symm
      | D => have h1 := hnn'.prefixHeight_nonneg 1; simp at h1
      | U =>
        ext1
        have hspec := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
          (firstReturn_arch ⟨.U :: rest, hlen', hnn', hez'⟩ rfl)))).1
        exact hspec.symm.trans hcons.symm
  right_inv x := by
    rcases x with Q | Q | ⟨a, P₁, P₂⟩
    · exact congrArg Sum.inl (MotzPath.ext rfl)
    · exact congrArg (fun q ↦ Sum.inr (Sum.inl q)) (MotzPath.ext rfl)
    · refine congrArg (fun p ↦ Sum.inr (Sum.inr p)) ?_
      let Q := motzDecompInv n (Sum.inr (Sum.inr ⟨a, P₁, P₂⟩))
      let P' : MotzPath (n + 1) :=
        ⟨.U :: (P₁.toList ++ .D :: P₂.toList), Q.length_eq, Q.nonneg, Q.end_zero⟩
      have harch := firstReturn_arch P' rfl
      let a' := Classical.choose harch; let hres := Classical.choose_spec harch
      let P₁' := Classical.choose hres; let hres₁ := Classical.choose_spec hres
      let P₂' := Classical.choose hres₁
      have heq' : BicoloredStep.U :: P₁'.toList ++ .D :: P₂'.toList =
          .U :: P₁.toList ++ .D :: P₂.toList := (Classical.choose_spec hres₁).1.symm
      have ha_fin : a' = a := Fin.ext (firstReturn_unique P₁' P₂' P₁ P₂ heq')
      have hp_eq := arch_toLists_eq_of_eq (congrArg Fin.val ha_fin) heq'
      exact motzDecomp_sigma_ext ha_fin hp_eq.1 hp_eq.2

private lemma list_getElem_arch_right (w₁ w₂ : List BicoloredStep) (m : ℕ)
    (hm : m < w₂.length) :
    (.U :: w₁ ++ .D :: w₂)[w₁.length + 2 + m]'(by simp; omega) = w₂[m] := by
  have h1 : w₁.length + 2 + m = (w₁.length + 1 + m) + 1 := by omega
  simp only [List.cons_append, h1, List.getElem_cons_succ]
  rw [List.getElem_append_right (by omega)]
  have hidx : w₁.length + 1 + m - w₁.length = m + 1 := by omega
  simp [hidx]

private lemma list_getElem_arch_mid_D (w₁ w₂ : List BicoloredStep) :
    (.U :: w₁ ++ .D :: w₂)[w₁.length + 1]'(by simp) = .D := by
  simp only [List.cons_append, List.getElem_cons_succ]
  rw [List.getElem_append_right le_rfl]
  simp

private lemma noUmberAtZero_cons_d_iff (w : List BicoloredStep) :
    NoUmberAtZero (.d :: w) ↔ NoUmberAtZero w := by
  rw [noUmberAtZero_iff, noUmberAtZero_iff]
  refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
  · simpa [prefixHeight_cons_horiz (Or.inr rfl)] using
      h ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ (by simpa using hj)
  · rcases j with ⟨_ | k, hk⟩
    · simp at hj
    · rw [prefixHeight_cons_horiz (Or.inr rfl)]
      exact h ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (by simpa using hj)

private lemma noUmberAtZero_arch_iff {w₁ w₂ : List BicoloredStep}
    (h1 : IsNonnegPath w₁) (hz1 : prefixHeight w₁ w₁.length = 0) :
    NoUmberAtZero (.U :: w₁ ++ .D :: w₂) ↔ NoUmberAtZero w₂ := by
  rw [noUmberAtZero_iff, noUmberAtZero_iff]
  refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
  · have hlt : w₁.length + 2 + j.1 < (.U :: w₁ ++ .D :: w₂).length := by simp; omega
    have hstep : (.U :: w₁ ++ .D :: w₂)[w₁.length + 2 + j.1] = .u := by
      rw [list_getElem_arch_right w₁ w₂ j.1 j.2]; exact hj
    have h0 := h ⟨w₁.length + 2 + j.1, hlt⟩ hstep
    change 0 < prefixHeight (.U :: w₁ ++ .D :: w₂) (w₁.length + 2 + j.1) at h0
    rwa [prefixHeight_arch_post hz1] at h0
  · rcases j with ⟨_ | k, hk⟩
    · simp at hj
    · change 0 < prefixHeight (.U :: w₁ ++ .D :: w₂) (k + 1)
      rcases lt_trichotomy k w₁.length with hk1 | rfl | hk1
      · rw [prefixHeight_arch_mid hk1.le]
        have hp := h1.prefixHeight_nonneg k
        omega
      · have hj' : (.U :: w₁ ++ .D :: w₂)[w₁.length + 1] = .u := hj
        rw [list_getElem_arch_mid_D] at hj'
        cases hj'
      · obtain ⟨m, hm⟩ : ∃ m, k + 1 = w₁.length + 2 + m := ⟨k - w₁.length - 1, by omega⟩
        have hm_lt : m < w₂.length := by simp at hk; omega
        rw [Fin.getElem_fin] at hj
        have hj' : (.U :: w₁ ++ .D :: w₂)[w₁.length + 2 + m] = .u := by
          convert hj using 2; exact hm.symm
        rw [list_getElem_arch_right w₁ w₂ m hm_lt] at hj'
        rw [hm, prefixHeight_arch_post hz1]
        exact h ⟨m, hm_lt⟩ hj'

private lemma noDenimBeforeFirstDown_cons_u_iff (w : List BicoloredStep) :
    NoDenimBeforeFirstDown (.u :: w) ↔ NoDenimBeforeFirstDown w := by
  rw [noDenimBeforeFirstDown_iff, noDenimBeforeFirstDown_iff]
  refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
  · obtain ⟨⟨_ | i, hi⟩, hij, hiD⟩ :=
      h ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ (by simpa using hj)
    · simp at hiD
    · exact ⟨⟨i, Nat.lt_of_succ_lt_succ hi⟩, Nat.lt_of_succ_lt_succ hij, by simpa using hiD⟩
  · rcases j with ⟨_ | k, hk⟩
    · simp at hj
    · obtain ⟨i, hij, hiD⟩ := h ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (by simpa using hj)
      exact ⟨⟨i.1 + 1, Nat.succ_lt_succ i.2⟩, Nat.succ_lt_succ hij, by simpa using hiD⟩

private lemma noDenimBeforeFirstDown_arch_iff (w₁ w₂ : List BicoloredStep) :
    NoDenimBeforeFirstDown (.U :: w₁ ++ .D :: w₂) ↔ NoDenimBeforeFirstDown w₁ := by
  rw [noDenimBeforeFirstDown_iff, noDenimBeforeFirstDown_iff]
  refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
  · have hj_lt : j.1 + 1 < (.U :: w₁ ++ .D :: w₂).length := by simp; omega
    have hstep : (.U :: w₁ ++ .D :: w₂)[j.1 + 1] = .d := by
      simp only [List.cons_append, List.getElem_cons_succ, List.getElem_append_left j.2]; exact hj
    obtain ⟨⟨_ | i, hi⟩, hij, hiD⟩ := h ⟨j.1 + 1, hj_lt⟩ hstep
    · simp at hiD
    · have hij' : i < j.1 := Nat.lt_of_succ_lt_succ hij
      have hi_lt : i < w₁.length := lt_trans hij' j.2
      have hiD' : (.U :: w₁ ++ .D :: w₂)[i + 1] = .D := hiD
      simp only [List.cons_append, List.getElem_cons_succ,
        List.getElem_append_left hi_lt] at hiD'
      exact ⟨⟨i, hi_lt⟩, hij', hiD'⟩
  · rcases j with ⟨_ | k, hk⟩
    · simp at hj
    · rcases lt_trichotomy k w₁.length with hk1 | rfl | hk1
      · have hj' : (.U :: w₁ ++ .D :: w₂)[k + 1] = .d := hj
        simp only [List.cons_append, List.getElem_cons_succ, List.getElem_append_left hk1] at hj'
        obtain ⟨i, hij, hiD⟩ := h ⟨k, hk1⟩ hj'
        refine ⟨⟨i.1 + 1, by simp; omega⟩, Nat.succ_lt_succ hij, ?_⟩
        simp only [Fin.getElem_fin, List.cons_append, List.getElem_cons_succ,
          List.getElem_append_left i.2]
        exact hiD
      · have hj' : (.U :: w₁ ++ .D :: w₂)[w₁.length + 1] = .d := hj
        rw [list_getElem_arch_mid_D] at hj'; cases hj'
      · exact ⟨⟨w₁.length + 1, by simp⟩, Nat.succ_lt_succ hk1, list_getElem_arch_mid_D w₁ w₂⟩

private lemma toList_symm_motzDecompEquiv_inl (n : ℕ) (Q : MotzPath n) :
    ((motzDecompEquiv n).symm (Sum.inl Q)).toList = .u :: Q.toList := rfl

private lemma toList_symm_motzDecompEquiv_inr_inl (n : ℕ) (Q : MotzPath n) :
    ((motzDecompEquiv n).symm (Sum.inr (Sum.inl Q))).toList = .d :: Q.toList := rfl

private lemma toList_symm_motzDecompEquiv_inr_inr (n : ℕ) (a : Fin n)
    (p : MotzPath a.1 × MotzPath (n - 1 - a.1)) :
    ((motzDecompEquiv n).symm (Sum.inr (Sum.inr ⟨a, p⟩))).toList =
      .U :: p.1.toList ++ .D :: p.2.toList := rfl

private noncomputable def motzSubtypeEquiv (n : ℕ) (P : List BicoloredStep → Prop) :
    {Q : MotzPath (n + 1) // P Q.toList} ≃
      {x : MotzPath n ⊕ MotzPath n ⊕ (Σ a : Fin n, MotzPath a.1 × MotzPath (n - 1 - a.1)) //
        P ((motzDecompEquiv n).symm x).toList} where
  toFun Q := ⟨motzDecompEquiv n Q.1, by rw [(motzDecompEquiv n).symm_apply_apply]; exact Q.2⟩
  invFun x := ⟨(motzDecompEquiv n).symm x.1, x.2⟩
  left_inv Q := Subtype.ext ((motzDecompEquiv n).symm_apply_apply Q.1)
  right_inv x := Subtype.ext ((motzDecompEquiv n).apply_symm_apply x.1)

/-- First-return decomposition of `Motz1Path (n + 1)` into `d Q` and `U P₁ D P₂`. -/
private noncomputable def motz1DecompEquiv (n : ℕ) :
    Motz1Path (n + 1) ≃
      Motz1Path n ⊕ (Σ a : Fin n, MotzPath a.1 × Motz1Path (n - 1 - a.1)) :=
  let e1 : Motz1Path (n + 1) ≃ {Q : MotzPath (n + 1) // NoUmberAtZero Q.toList} :=
    ⟨fun P ↦ ⟨P.toMotzPath, by simpa using P.no_umber_zero⟩,
     fun Q ↦ ⟨Q.1.toList, Q.1.length_eq, Q.1.nonneg, Q.1.end_zero, Q.2⟩,
     fun _ ↦ Motz1Path.ext (by simp), fun _ ↦ Subtype.ext (MotzPath.ext (by simp))⟩
  let e2 : {x : MotzPath n ⊕ MotzPath n ⊕
        (Σ a : Fin n, MotzPath a.1 × MotzPath (n - 1 - a.1)) //
        NoUmberAtZero ((motzDecompEquiv n).symm x).toList} ≃
      Motz1Path n ⊕ (Σ a : Fin n, MotzPath a.1 × Motz1Path (n - 1 - a.1)) :=
    { toFun := fun
        | ⟨Sum.inl _, h⟩ => False.elim (by
            rw [toList_symm_motzDecompEquiv_inl] at h
            have h0 := noUmberAtZero_iff.mp h ⟨0, by simp⟩ rfl; simp at h0)
        | ⟨Sum.inr (Sum.inl Q), h⟩ =>
            Sum.inl ⟨Q.toList, Q.length_eq, Q.nonneg, Q.end_zero,
              (noUmberAtZero_cons_d_iff Q.toList).mp
                (by rwa [toList_symm_motzDecompEquiv_inr_inl] at h)⟩
        | ⟨Sum.inr (Sum.inr ⟨a, P₁, P₂⟩), h⟩ =>
            Sum.inr ⟨a, P₁, ⟨P₂.toList, P₂.length_eq, P₂.nonneg, P₂.end_zero,
              (noUmberAtZero_arch_iff P₁.nonneg (by rw [P₁.length_eq]; exact P₁.end_zero)).mp
                (by rwa [toList_symm_motzDecompEquiv_inr_inr] at h)⟩⟩
      invFun := fun
        | Sum.inl Q => ⟨Sum.inr (Sum.inl Q.toMotzPath), by
            rw [toList_symm_motzDecompEquiv_inr_inl, Motz1Path.toList_toMotzPath]
            exact (noUmberAtZero_cons_d_iff Q.toList).mpr Q.no_umber_zero⟩
        | Sum.inr ⟨a, P₁, P₂⟩ => ⟨Sum.inr (Sum.inr ⟨a, P₁, P₂.toMotzPath⟩), by
            rw [toList_symm_motzDecompEquiv_inr_inr, Motz1Path.toList_toMotzPath]
            exact (noUmberAtZero_arch_iff P₁.nonneg
              (by rw [P₁.length_eq]; exact P₁.end_zero)).mpr P₂.no_umber_zero⟩
      left_inv := by
        rintro ⟨Q | Q | ⟨a, P₁, P₂⟩, h⟩
        · exfalso; rw [toList_symm_motzDecompEquiv_inl] at h
          have h0 := noUmberAtZero_iff.mp h ⟨0, by simp⟩ rfl; simp at h0
        · exact Subtype.ext (congrArg (fun q ↦ Sum.inr (Sum.inl q)) (MotzPath.ext (by simp)))
        · exact Subtype.ext (congrArg Sum.inr (congrArg Sum.inr
            (congrArg (Sigma.mk a) (Prod.ext rfl (MotzPath.ext (by simp))))))
      right_inv := by
        rintro (Q | ⟨a, P₁, P₂⟩)
        · exact congrArg Sum.inl (Motz1Path.ext (by simp))
        · exact congrArg Sum.inr
            (congrArg (Sigma.mk a) (Prod.ext rfl (Motz1Path.ext (by simp)))) }
  (e1.trans (motzSubtypeEquiv n NoUmberAtZero)).trans e2

private lemma toList_symm_motz1DecompEquiv_inl (n : ℕ) (Q : Motz1Path n) :
    ((motz1DecompEquiv n).symm (Sum.inl Q)).toList = .d :: Q.toList := by
  simp [motz1DecompEquiv, motzSubtypeEquiv, toList_symm_motzDecompEquiv_inr_inl]

private lemma toList_symm_motz1DecompEquiv_inr (n : ℕ) (a : Fin n)
    (p : MotzPath a.1 × Motz1Path (n - 1 - a.1)) :
    ((motz1DecompEquiv n).symm (Sum.inr ⟨a, p⟩)).toList =
      .U :: p.1.toList ++ .D :: p.2.toList := by
  simp only [motz1DecompEquiv, motzSubtypeEquiv, Equiv.symm_trans_apply, Equiv.coe_fn_symm_mk]
  rw [toList_symm_motzDecompEquiv_inr_inr]
  simp

/-- First-return decomposition of `Motz2Path (n + 1)` into `u Q` and `U P₁ D P₂`. -/
private noncomputable def motz2DecompEquiv (n : ℕ) :
    Motz2Path (n + 1) ≃
      Motz2Path n ⊕ (Σ a : Fin n, Motz2Path a.1 × MotzPath (n - 1 - a.1)) :=
  let e1 : Motz2Path (n + 1) ≃ {Q : MotzPath (n + 1) // NoDenimBeforeFirstDown Q.toList} :=
    ⟨fun P ↦ ⟨P.toMotzPath, by simpa using P.no_denim_before_down⟩,
     fun Q ↦ ⟨Q.1.toList, Q.1.length_eq, Q.1.nonneg, Q.1.end_zero, Q.2⟩,
     fun _ ↦ Motz2Path.ext (by simp), fun _ ↦ Subtype.ext (MotzPath.ext (by simp))⟩
  let e2 : {x : MotzPath n ⊕ MotzPath n ⊕
        (Σ a : Fin n, MotzPath a.1 × MotzPath (n - 1 - a.1)) //
        NoDenimBeforeFirstDown ((motzDecompEquiv n).symm x).toList} ≃
      Motz2Path n ⊕ (Σ a : Fin n, Motz2Path a.1 × MotzPath (n - 1 - a.1)) :=
    { toFun := fun
        | ⟨Sum.inl Q, h⟩ =>
            Sum.inl ⟨Q.toList, Q.length_eq, Q.nonneg, Q.end_zero,
              (noDenimBeforeFirstDown_cons_u_iff Q.toList).mp
                (by rwa [toList_symm_motzDecompEquiv_inl] at h)⟩
        | ⟨Sum.inr (Sum.inl _), h⟩ => False.elim (by
            rw [toList_symm_motzDecompEquiv_inr_inl] at h
            obtain ⟨i, hi, -⟩ := noDenimBeforeFirstDown_iff.mp h ⟨0, by simp⟩ rfl
            exact Nat.not_lt_zero i.1 hi)
        | ⟨Sum.inr (Sum.inr ⟨a, P₁, P₂⟩), h⟩ =>
            Sum.inr ⟨a, ⟨P₁.toList, P₁.length_eq, P₁.nonneg, P₁.end_zero,
              (noDenimBeforeFirstDown_arch_iff P₁.toList P₂.toList).mp
                (by rwa [toList_symm_motzDecompEquiv_inr_inr] at h)⟩, P₂⟩
      invFun := fun
        | Sum.inl Q => ⟨Sum.inl Q.toMotzPath, by
            rw [toList_symm_motzDecompEquiv_inl, Motz2Path.toList_toMotzPath]
            exact (noDenimBeforeFirstDown_cons_u_iff Q.toList).mpr Q.no_denim_before_down⟩
        | Sum.inr ⟨a, P₁, P₂⟩ => ⟨Sum.inr (Sum.inr ⟨a, P₁.toMotzPath, P₂⟩), by
            rw [toList_symm_motzDecompEquiv_inr_inr, Motz2Path.toList_toMotzPath]
            exact (noDenimBeforeFirstDown_arch_iff P₁.toList P₂.toList).mpr
              P₁.no_denim_before_down⟩
      left_inv := by
        rintro ⟨Q | Q | ⟨a, P₁, P₂⟩, h⟩
        · exact Subtype.ext (congrArg Sum.inl (MotzPath.ext (by simp)))
        · exfalso; rw [toList_symm_motzDecompEquiv_inr_inl] at h
          obtain ⟨i, hi, -⟩ := noDenimBeforeFirstDown_iff.mp h ⟨0, by simp⟩ rfl
          exact Nat.not_lt_zero i.1 hi
        · exact Subtype.ext (congrArg Sum.inr (congrArg Sum.inr
            (congrArg (Sigma.mk a) (Prod.ext (MotzPath.ext (by simp)) rfl))))
      right_inv := by
        rintro (Q | ⟨a, P₁, P₂⟩)
        · exact congrArg Sum.inl (Motz2Path.ext (by simp))
        · exact congrArg Sum.inr
            (congrArg (Sigma.mk a) (Prod.ext (Motz2Path.ext (by simp)) rfl)) }
  (e1.trans (motzSubtypeEquiv n NoDenimBeforeFirstDown)).trans e2

private lemma toList_symm_motz2DecompEquiv_inl (n : ℕ) (Q : Motz2Path n) :
    ((motz2DecompEquiv n).symm (Sum.inl Q)).toList = .u :: Q.toList := by
  simp [motz2DecompEquiv, motzSubtypeEquiv, toList_symm_motzDecompEquiv_inl]

private lemma toList_symm_motz2DecompEquiv_inr (n : ℕ) (a : Fin n)
    (p : Motz2Path a.1 × MotzPath (n - 1 - a.1)) :
    ((motz2DecompEquiv n).symm (Sum.inr ⟨a, p⟩)).toList =
      .U :: p.1.toList ++ .D :: p.2.toList := by
  simp only [motz2DecompEquiv, motzSubtypeEquiv, Equiv.symm_trans_apply, Equiv.coe_fn_symm_mk]
  rw [toList_symm_motzDecompEquiv_inr_inr]
  simp

/-- First-return decomposition of `Motz12Path (n + 2)` into `U P₁ D P₂`. -/
private noncomputable def motz12DecompEquiv (n : ℕ) :
    Motz12Path (n + 2) ≃ Σ a : Fin (n + 1), Motz2Path a.1 × Motz1Path (n - a.1) :=
  let e1 : Motz12Path (n + 2) ≃
      {Q : MotzPath (n + 2) // NoUmberAtZero Q.toList ∧ NoDenimBeforeFirstDown Q.toList} :=
    ⟨fun P ↦ ⟨P.toMotzPath, by simpa using P.no_umber_zero,
        by simpa using P.no_denim_before_down⟩,
     fun Q ↦ ⟨Q.1.toList, Q.1.length_eq, Q.1.nonneg, Q.1.end_zero, Q.2.1, Q.2.2⟩,
     fun _ ↦ Motz12Path.ext (by simp), fun _ ↦ Subtype.ext (MotzPath.ext (by simp))⟩
  let e2 : {x : MotzPath (n + 1) ⊕ MotzPath (n + 1) ⊕
        (Σ a : Fin (n + 1), MotzPath a.1 × MotzPath (n - a.1)) //
        NoUmberAtZero ((motzDecompEquiv (n + 1)).symm x).toList ∧
          NoDenimBeforeFirstDown ((motzDecompEquiv (n + 1)).symm x).toList} ≃
      Σ a : Fin (n + 1), Motz2Path a.1 × Motz1Path (n - a.1) :=
    { toFun := fun
        | ⟨Sum.inl _, h⟩ => False.elim (by
            have h1 := h.1; rw [toList_symm_motzDecompEquiv_inl] at h1
            have h0 := noUmberAtZero_iff.mp h1 ⟨0, by simp⟩ rfl; simp at h0)
        | ⟨Sum.inr (Sum.inl _), h⟩ => False.elim (by
            have h2 := h.2; rw [toList_symm_motzDecompEquiv_inr_inl] at h2
            obtain ⟨i, hi, -⟩ := noDenimBeforeFirstDown_iff.mp h2 ⟨0, by simp⟩ rfl
            exact Nat.not_lt_zero i.1 hi)
        | ⟨Sum.inr (Sum.inr ⟨a, P₁, P₂⟩), h⟩ =>
            ⟨a, ⟨P₁.toList, P₁.length_eq, P₁.nonneg, P₁.end_zero,
                (noDenimBeforeFirstDown_arch_iff P₁.toList P₂.toList).mp
                  (by have h2 := h.2; rwa [toList_symm_motzDecompEquiv_inr_inr] at h2)⟩,
              ⟨P₂.toList, P₂.length_eq, P₂.nonneg, P₂.end_zero,
                (noUmberAtZero_arch_iff P₁.nonneg
                  (by rw [P₁.length_eq]; exact P₁.end_zero)).mp
                  (by have h1 := h.1; rwa [toList_symm_motzDecompEquiv_inr_inr] at h1)⟩⟩
      invFun := fun ⟨a, P₁, P₂⟩ ↦ ⟨Sum.inr (Sum.inr ⟨a, P₁.toMotzPath, P₂.toMotzPath⟩), by
        rw [toList_symm_motzDecompEquiv_inr_inr, Motz2Path.toList_toMotzPath,
          Motz1Path.toList_toMotzPath]
        exact ⟨(noUmberAtZero_arch_iff P₁.nonneg
          (by rw [P₁.length_eq]; exact P₁.end_zero)).mpr P₂.no_umber_zero,
          (noDenimBeforeFirstDown_arch_iff P₁.toList P₂.toList).mpr P₁.no_denim_before_down⟩⟩
      left_inv := by
        rintro ⟨Q | Q | ⟨a, P₁, P₂⟩, h⟩
        · exfalso; have h1 := h.1; rw [toList_symm_motzDecompEquiv_inl] at h1
          have h0 := noUmberAtZero_iff.mp h1 ⟨0, by simp⟩ rfl; simp at h0
        · exfalso; have h2 := h.2; rw [toList_symm_motzDecompEquiv_inr_inl] at h2
          obtain ⟨i, hi, -⟩ := noDenimBeforeFirstDown_iff.mp h2 ⟨0, by simp⟩ rfl
          exact Nat.not_lt_zero i.1 hi
        · exact Subtype.ext (congrArg Sum.inr (congrArg Sum.inr
            (congrArg (Sigma.mk a) (Prod.ext (MotzPath.ext (by simp)) (MotzPath.ext (by simp))))))
      right_inv := fun ⟨a, _, _⟩ ↦
        congrArg (Sigma.mk a) (Prod.ext (Motz2Path.ext (by simp)) (Motz1Path.ext (by simp))) }
  (e1.trans (motzSubtypeEquiv (n + 1) (fun w ↦ NoUmberAtZero w ∧ NoDenimBeforeFirstDown w))).trans
    e2

private lemma toList_symm_motz12DecompEquiv (n : ℕ) (a : Fin (n + 1))
    (p : Motz2Path a.1 × Motz1Path (n - a.1)) :
    ((motz12DecompEquiv n).symm ⟨a, p⟩).toList = .U :: p.1.toList ++ .D :: p.2.toList := by
  simp only [motz12DecompEquiv, motzSubtypeEquiv, Equiv.symm_trans_apply, Equiv.coe_fn_symm_mk]
  rw [toList_symm_motzDecompEquiv_inr_inr]
  simp

private lemma stepWordWeight_arch {R : Type*} [CommSemiring R] (U D u d : R)
    (w₁ w₂ : List BicoloredStep) :
    stepWordWeight U D u d (.U :: w₁ ++ .D :: w₂) =
      (U * D) * stepWordWeight U D u d w₁ * stepWordWeight U D u d w₂ := by
  rw [List.cons_append, stepWordWeight_cons, stepWordWeight_append, stepWordWeight_cons]
  ring

end PathDecompositions

section FunctionalEquations

private lemma sum_arch_stepWordWeight {R : Type*} [CommSemiring R]
    {α β : Type*} [Fintype α] [Fintype β] (U D u d : R)
    (f : α → List BicoloredStep) (g : β → List BicoloredStep) :
    (∑ p : α × β, stepWordWeight U D u d (.U :: f p.1 ++ .D :: g p.2)) =
      U * D * ((∑ a : α, stepWordWeight U D u d (f a)) *
        (∑ b : β, stepWordWeight U D u d (g b))) := by
  rw [Fintype.sum_prod_type]
  simp only [stepWordWeight_arch, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]

private lemma sum_fin_prod_eq_antidiag {R : Type*} [CommSemiring R]
    (f g : ℕ → R) (m : ℕ) :
    (∑ a : Fin (m + 1), f a.1 * g (m - a.1)) =
      ∑ p ∈ Finset.antidiagonal m, f p.1 * g p.2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ f i * g (m - i)),
    ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ f i * g j)]

private lemma sum_fin_prod_swap {R : Type*} [CommSemiring R] (f g : ℕ → R) (n : ℕ) :
    (∑ a : Fin n, f a.1 * g (n - 1 - a.1)) = ∑ a : Fin n, g a.1 * f (n - 1 - a.1) := by
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have ha : a.1 < n := a.2
  simp only [Fin.revPerm_apply, Fin.val_rev]
  rw [mul_comm (f _)]
  exact congrArg₂ (· * ·) (congrArg g (by omega)) (congrArg f (by omega))

private lemma sum_fin_prod_swap_succ {R : Type*} [CommSemiring R] (f g : ℕ → R) (n : ℕ) :
    (∑ a : Fin (n + 1), f a.1 * g (n - a.1)) = ∑ a : Fin (n + 1), g a.1 * f (n - a.1) := by
  simpa only [Nat.add_sub_cancel] using sum_fin_prod_swap f g (n + 1)

private lemma coeff_C_mul_X_mul {R : Type*} [CommSemiring R] (a : R) (φ : R⟦X⟧) (n : ℕ) :
    coeff (n + 1) (C a * X * φ) = a * coeff n φ := by
  rw [mul_assoc, coeff_C_mul, ← pow_one (X : R⟦X⟧), coeff_X_pow_mul', ite_eq_left (by omega),
    Nat.add_sub_cancel]

private lemma coeff_C_mul_X_sq_mul_zero {R : Type*} [CommSemiring R] (a : R) (φ : R⟦X⟧) :
    coeff 0 (C a * X ^ 2 * φ) = 0 := by rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']; simp

private lemma coeff_C_mul_X_sq_mul_one {R : Type*} [CommSemiring R] (a : R) (φ : R⟦X⟧) :
    coeff 1 (C a * X ^ 2 * φ) = 0 := by rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']; simp

private lemma coeff_C_mul_X_sq_mul_succ_succ {R : Type*} [CommSemiring R]
    (a : R) (φ : R⟦X⟧) (m : ℕ) : coeff (m + 2) (C a * X ^ 2 * φ) = a * coeff m φ := by
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', ite_eq_left (by omega), Nat.add_sub_cancel]

/-- Recurrence for `motzGenPoly (n + 1)` from first-return path decomposition. -/
theorem motzGenPoly_succ {R : Type*} [CommSemiring R] (n : ℕ) (U D u d : R) :
    motzGenPoly (n + 1) U D u d = (u + d) * motzGenPoly n U D u d +
      U * D * ∑ a : Fin n, motzGenPoly a.1 U D u d * motzGenPoly (n - 1 - a.1) U D u d := by
  rw [motzGenPoly_def, ← Fintype.sum_equiv (motzDecompEquiv n).symm
    (fun x ↦ stepWordWeight U D u d ((motzDecompEquiv n).symm x).toList) _ (fun _ ↦ rfl),
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma]
  have h1 : (∑ Q : MotzPath n, stepWordWeight U D u d
      ((motzDecompEquiv n).symm (Sum.inl Q)).toList) = u * motzGenPoly n U D u d := by
    simp [toList_symm_motzDecompEquiv_inl, motzGenPoly_def, Finset.mul_sum]
  have h2 : (∑ Q : MotzPath n, stepWordWeight U D u d
      ((motzDecompEquiv n).symm (Sum.inr (Sum.inl Q))).toList) = d * motzGenPoly n U D u d := by
    simp [toList_symm_motzDecompEquiv_inr_inl, motzGenPoly_def, Finset.mul_sum]
  have h3 : (∑ a : Fin n, ∑ p : MotzPath a.1 × MotzPath (n - 1 - a.1), stepWordWeight U D u d
      ((motzDecompEquiv n).symm (Sum.inr (Sum.inr ⟨a, p⟩))).toList) =
      U * D * ∑ a : Fin n, motzGenPoly a.1 U D u d * motzGenPoly (n - 1 - a.1) U D u d := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp_rw [toList_symm_motzDecompEquiv_inr_inr]
    simpa only [motzGenPoly_def] using
      sum_arch_stepWordWeight U D u d (fun P : MotzPath a.1 ↦ P.toList)
        (fun P : MotzPath (n - 1 - a.1) ↦ P.toList)
  rw [h1, h2, h3]; ring

/-- Degree-$1$ generating polynomial of unconstrained bicolored Motzkin paths. -/
@[simp] theorem motzGenPoly_one {R : Type*} [CommSemiring R] (U D u d : R) :
    motzGenPoly 1 U D u d = u + d := by simp [motzGenPoly_succ]

/-- Recurrence for `motz1GenPoly (n + 1)` from first-return path decomposition. -/
theorem motz1GenPoly_succ {R : Type*} [CommSemiring R] (n : ℕ) (U D u d : R) :
    motz1GenPoly (n + 1) U D u d = d * motz1GenPoly n U D u d +
      U * D * ∑ a : Fin n, motzGenPoly a.1 U D u d * motz1GenPoly (n - 1 - a.1) U D u d := by
  rw [motz1GenPoly_def, ← Fintype.sum_equiv (motz1DecompEquiv n).symm
    (fun x ↦ stepWordWeight U D u d ((motz1DecompEquiv n).symm x).toList) _ (fun _ ↦ rfl),
    Fintype.sum_sum_type, Fintype.sum_sigma]
  have h1 : (∑ Q : Motz1Path n, stepWordWeight U D u d
      ((motz1DecompEquiv n).symm (Sum.inl Q)).toList) = d * motz1GenPoly n U D u d := by
    simp [toList_symm_motz1DecompEquiv_inl, motz1GenPoly_def, Finset.mul_sum]
  have h2 : (∑ a : Fin n, ∑ p : MotzPath a.1 × Motz1Path (n - 1 - a.1), stepWordWeight U D u d
      ((motz1DecompEquiv n).symm (Sum.inr ⟨a, p⟩)).toList) =
      U * D * ∑ a : Fin n, motzGenPoly a.1 U D u d * motz1GenPoly (n - 1 - a.1) U D u d := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp_rw [toList_symm_motz1DecompEquiv_inr]
    simpa only [motzGenPoly_def, motz1GenPoly_def] using
      sum_arch_stepWordWeight U D u d (fun P : MotzPath a.1 ↦ P.toList)
        (fun P : Motz1Path (n - 1 - a.1) ↦ P.toList)
  rw [h1, h2]

/-- Degree-$1$ generating polynomial of `Motz1Path`. -/
@[simp] theorem motz1GenPoly_one {R : Type*} [CommSemiring R] (U D u d : R) :
    motz1GenPoly 1 U D u d = d := by simp [motz1GenPoly_succ]

/-- Recurrence for `motz2GenPoly (n + 1)` from first-return path decomposition. -/
theorem motz2GenPoly_succ {R : Type*} [CommSemiring R] (n : ℕ) (U D u d : R) :
    motz2GenPoly (n + 1) U D u d = u * motz2GenPoly n U D u d +
      U * D * ∑ a : Fin n, motz2GenPoly a.1 U D u d * motzGenPoly (n - 1 - a.1) U D u d := by
  rw [motz2GenPoly_def, ← Fintype.sum_equiv (motz2DecompEquiv n).symm
    (fun x ↦ stepWordWeight U D u d ((motz2DecompEquiv n).symm x).toList) _ (fun _ ↦ rfl),
    Fintype.sum_sum_type, Fintype.sum_sigma]
  have h1 : (∑ Q : Motz2Path n, stepWordWeight U D u d
      ((motz2DecompEquiv n).symm (Sum.inl Q)).toList) = u * motz2GenPoly n U D u d := by
    simp [toList_symm_motz2DecompEquiv_inl, motz2GenPoly_def, Finset.mul_sum]
  have h2 : (∑ a : Fin n, ∑ p : Motz2Path a.1 × MotzPath (n - 1 - a.1), stepWordWeight U D u d
      ((motz2DecompEquiv n).symm (Sum.inr ⟨a, p⟩)).toList) =
      U * D * ∑ a : Fin n, motz2GenPoly a.1 U D u d * motzGenPoly (n - 1 - a.1) U D u d := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp_rw [toList_symm_motz2DecompEquiv_inr]
    simpa only [motz2GenPoly_def, motzGenPoly_def] using
      sum_arch_stepWordWeight U D u d (fun P : Motz2Path a.1 ↦ P.toList)
        (fun P : MotzPath (n - 1 - a.1) ↦ P.toList)
  rw [h1, h2]

/-- Degree-$1$ generating polynomial of `Motz2Path`. -/
@[simp] theorem motz2GenPoly_one {R : Type*} [CommSemiring R] (U D u d : R) :
    motz2GenPoly 1 U D u d = u := by simp [motz2GenPoly_succ]

/-- Convolution formula for `motz12GenPoly (n + 2)` from first-return decomposition. -/
theorem motz12GenPoly_succ_succ {R : Type*} [CommSemiring R] (n : ℕ) (U D u d : R) :
    motz12GenPoly (n + 2) U D u d =
      U * D * ∑ a : Fin (n + 1), motz2GenPoly a.1 U D u d * motz1GenPoly (n - a.1) U D u d := by
  rw [motz12GenPoly_def, ← Fintype.sum_equiv (motz12DecompEquiv n).symm
    (fun x ↦ stepWordWeight U D u d ((motz12DecompEquiv n).symm x).toList) _ (fun _ ↦ rfl),
    Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp_rw [toList_symm_motz12DecompEquiv]
  simpa only [motz2GenPoly_def, motz1GenPoly_def] using
    sum_arch_stepWordWeight U D u d (fun P : Motz2Path a.1 ↦ P.toList)
      (fun P : Motz1Path (n - a.1) ↦ P.toList)

/-- Quadratic functional equation for `motzGF`:
`E = 1 + C (u + d) * X * E + C (U * D) * X ^ 2 * E ^ 2`. -/
theorem motzGF_eq {R : Type*} [CommSemiring R] (U D u d : R) :
    motzGF U D u d =
      1 + C (u + d) * X * motzGF U D u d + C (U * D) * X ^ 2 * motzGF U D u d ^ 2 := by
  ext n; rcases n with _ | _ | m
  · simp
  · rw [coeff_motzGF, motzGenPoly_one, map_add, map_add, coeff_one, ite_eq_right (by omega),
      zero_add, coeff_C_mul_X_mul, coeff_C_mul_X_sq_mul_one, coeff_motzGF, motzGenPoly_zero,
      mul_one, add_zero]
  · rw [show m + 1 + 1 = m + 2 from rfl, coeff_motzGF, map_add, map_add, coeff_one,
      ite_eq_right (by omega), zero_add, coeff_C_mul_X_mul, coeff_motzGF,
      coeff_C_mul_X_sq_mul_succ_succ, sq, coeff_mul]
    simp only [coeff_motzGF]
    rw [← sum_fin_prod_eq_antidiag (fun i ↦ motzGenPoly i U D u d)
      (fun j ↦ motzGenPoly j U D u d)]
    exact motzGenPoly_succ (m + 1) U D u d

/-- Additive functional equation for `motz1GF`:
`E1 = 1 + (C (U * D) * X ^ 2 * E + C d * X) * E1`. -/
theorem motz1GF_eq_add {R : Type*} [CommSemiring R] (U D u d : R) :
    motz1GF U D u d =
      1 + (C (U * D) * X ^ 2 * motzGF U D u d + C d * X) * motz1GF U D u d := by
  ext n; rcases n with _ | _ | m
  · simp [add_mul, mul_assoc]
  · rw [coeff_motz1GF, motz1GenPoly_one, map_add, coeff_one, ite_eq_right (by omega), zero_add,
      add_mul, map_add, mul_assoc (C (U * D) * X ^ 2), coeff_C_mul_X_sq_mul_one, zero_add,
      coeff_C_mul_X_mul, coeff_motz1GF, motz1GenPoly_zero, mul_one]
  · rw [show m + 1 + 1 = m + 2 from rfl, coeff_motz1GF, map_add, coeff_one,
      ite_eq_right (by omega), zero_add, add_mul, map_add, mul_assoc (C (U * D) * X ^ 2),
      coeff_C_mul_X_sq_mul_succ_succ, coeff_C_mul_X_mul, coeff_motz1GF, coeff_mul]
    simp only [coeff_motzGF, coeff_motz1GF]
    rw [← sum_fin_prod_eq_antidiag (fun i ↦ motzGenPoly i U D u d)
      (fun j ↦ motz1GenPoly j U D u d), add_comm (U * D * _)]
    exact motz1GenPoly_succ (m + 1) U D u d

/-- Functional equation `(1 - (C (U * D) * X ^ 2 * E + C d * X)) * E1 = 1`. -/
theorem motz1GF_eq {R : Type*} [CommRing R] (U D u d : R) :
    (1 - (C (U * D) * X ^ 2 * motzGF U D u d + C d * X)) * motz1GF U D u d = 1 := by
  linear_combination motz1GF_eq_add U D u d

/-- Additive functional equation for `motz2GF`:
`E2 = 1 + (C (U * D) * X ^ 2 * E + C u * X) * E2`. -/
theorem motz2GF_eq_add {R : Type*} [CommSemiring R] (U D u d : R) :
    motz2GF U D u d =
      1 + (C (U * D) * X ^ 2 * motzGF U D u d + C u * X) * motz2GF U D u d := by
  ext n; rcases n with _ | _ | m
  · simp [add_mul, mul_assoc]
  · rw [coeff_motz2GF, motz2GenPoly_one, map_add, coeff_one, ite_eq_right (by omega), zero_add,
      add_mul, map_add, mul_assoc (C (U * D) * X ^ 2), coeff_C_mul_X_sq_mul_one, zero_add,
      coeff_C_mul_X_mul, coeff_motz2GF, motz2GenPoly_zero, mul_one]
  · rw [show m + 1 + 1 = m + 2 from rfl, coeff_motz2GF, map_add, coeff_one,
      ite_eq_right (by omega), zero_add, add_mul, map_add, mul_assoc (C (U * D) * X ^ 2),
      coeff_C_mul_X_sq_mul_succ_succ, coeff_C_mul_X_mul, coeff_motz2GF, coeff_mul]
    simp only [coeff_motz2GF, coeff_motzGF]
    rw [← sum_fin_prod_eq_antidiag (fun i ↦ motzGenPoly i U D u d)
      (fun j ↦ motz2GenPoly j U D u d),
      sum_fin_prod_swap_succ (fun i ↦ motzGenPoly i U D u d) (fun j ↦ motz2GenPoly j U D u d),
      add_comm (U * D * _)]
    exact motz2GenPoly_succ (m + 1) U D u d

/-- Repaired functional equation `(1 - (C (U * D) * X ^ 2 * E + C u * X)) * E2 = 1`. -/
theorem motz2GF_eq {R : Type*} [CommRing R] (U D u d : R) :
    (1 - (C (U * D) * X ^ 2 * motzGF U D u d + C u * X)) * motz2GF U D u d = 1 := by
  linear_combination motz2GF_eq_add U D u d

/-- Product factorization `motz12PosGF U D u d = C (U * D) * X ^ 2 * motz2GF * motz1GF`. -/
theorem motz12PosGF_eq_mul {R : Type*} [CommSemiring R] (U D u d : R) :
    motz12PosGF U D u d = C (U * D) * X ^ 2 * motz2GF U D u d * motz1GF U D u d := by
  ext n; rcases n with _ | _ | m
  · rw [coeff_motz12PosGF_zero, mul_assoc (C (U * D) * X ^ 2), coeff_C_mul_X_sq_mul_zero]
  · rw [coeff_motz12PosGF_succ, motz12GenPoly_one, mul_assoc (C (U * D) * X ^ 2),
      coeff_C_mul_X_sq_mul_one]
  · rw [show m + 1 + 1 = m + 2 from rfl, coeff_motz12PosGF_succ, mul_assoc (C (U * D) * X ^ 2),
      coeff_C_mul_X_sq_mul_succ_succ, coeff_mul]
    simp only [coeff_motz2GF, coeff_motz1GF]
    rw [← sum_fin_prod_eq_antidiag (fun i ↦ motz2GenPoly i U D u d)
      (fun j ↦ motz1GenPoly j U D u d)]
    exact motz12GenPoly_succ_succ m U D u d

/-- Functional equation for the positive-length birestricted generating function `motz12PosGF`. -/
theorem motz12PosGF_eq {R : Type*} [CommRing R] (U D u d : R) :
    (1 - (C u * X + C (U * D) * X ^ 2 * motzGF U D u d)) *
        (1 - (C d * X + C (U * D) * X ^ 2 * motzGF U D u d)) * motz12PosGF U D u d =
      C (U * D) * X ^ 2 := by
  have h1 := motz1GF_eq U D u d; have h2 := motz2GF_eq U D u d
  calc
    (1 - (C u * X + C (U * D) * X ^ 2 * motzGF U D u d)) *
          (1 - (C d * X + C (U * D) * X ^ 2 * motzGF U D u d)) * motz12PosGF U D u d
        = C (U * D) * X ^ 2 *
            ((1 - (C (U * D) * X ^ 2 * motzGF U D u d + C u * X)) * motz2GF U D u d) *
            ((1 - (C (U * D) * X ^ 2 * motzGF U D u d + C d * X)) * motz1GF U D u d) := by
          rw [motz12PosGF_eq_mul]; ring
    _ = C (U * D) * X ^ 2 := by rw [h2, h1, mul_one, mul_one]

/-- Equivalent functional equation stated for `motz12GF U D u d - 1`. -/
theorem motz12GF_sub_one_eq {R : Type*} [CommRing R] (U D u d : R) :
    (1 - (C u * X + C (U * D) * X ^ 2 * motzGF U D u d)) *
        (1 - (C d * X + C (U * D) * X ^ 2 * motzGF U D u d)) * (motz12GF U D u d - 1) =
      C (U * D) * X ^ 2 := by
  rw [← motz12PosGF_eq_sub_one]; exact motz12PosGF_eq U D u d

/-- Erratum witness: at `U = D = u = d = 1`, the source paper's `E^{2}` expression has degree-$0$
coefficient `0`, whereas `coeff 0 (motz2GF 1 1 1 1) = 1`. -/
theorem motz2_paperFormula_coeff_zero :
    coeff 0 (C (1 : ℤ) * X ^ 2 * motzGF 1 1 1 1 * motz2GF 1 1 1 1) = 0 ∧
      coeff 0 (motz2GF (1 : ℤ) 1 1 1) = 1 := by
  refine ⟨?_, by simp⟩
  rw [mul_assoc (C (1 : ℤ) * X ^ 2), coeff_C_mul_X_sq_mul_zero]

/-- Erratum witness: at `U = D = u = d = 1`, the source paper's `E^{2}` expression has degree-$3$
coefficient `3`, whereas `coeff 3 (motz2GF 1 1 1 1) = 5`. -/
theorem motz2_paperFormula_coeff_three :
    coeff 3 (C (1 : ℤ) * X ^ 2 * motzGF 1 1 1 1 * motz2GF 1 1 1 1) = 3 ∧
      coeff 3 (motz2GF (1 : ℤ) 1 1 1) = 5 := by
  have he0 : motzGenPoly 0 (1 : ℤ) 1 1 1 = 1 := motzGenPoly_zero 1 1 1 1
  have he1 : motzGenPoly 1 (1 : ℤ) 1 1 1 = 2 := by norm_num [motzGenPoly_one]
  have he2_0 : motz2GenPoly 0 (1 : ℤ) 1 1 1 = 1 := motz2GenPoly_zero 1 1 1 1
  have he2_1 : motz2GenPoly 1 (1 : ℤ) 1 1 1 = 1 := motz2GenPoly_one 1 1 1 1
  have he2_2 : motz2GenPoly 2 (1 : ℤ) 1 1 1 = 2 := by simp [motz2GenPoly_succ, he2_0, he0]
  have he2_3 : motz2GenPoly 3 (1 : ℤ) 1 1 1 = 5 := by
    simp [motz2GenPoly_succ, Fin.sum_univ_two, he2_0, he0, he1]
  refine ⟨?_, by simp [he2_3]⟩
  rw [mul_assoc (C (1 : ℤ) * X ^ 2), coeff_C_mul_X_sq_mul_succ_succ 1 _ 1, coeff_mul]
  simp only [coeff_motzGF, coeff_motz2GF]
  rw [← sum_fin_prod_eq_antidiag (fun i ↦ motzGenPoly i (1 : ℤ) 1 1 1)
    (fun j ↦ motz2GenPoly j 1 1 1 1), Fin.sum_univ_two]
  simp [he0, he1, he2_0, he2_1]

/-- Erratum counterexample refuting the source paper's stated equation for `E^{2}` at
`U = D = u = d = 1`. -/
theorem motz2_paperFormula_ne :
    (1 - (C ((1 : ℤ) * 1) * X ^ 2 * motzGF 1 1 1 1 + C 1 * X)) * motz2GF 1 1 1 1 ≠
      C (1 * 1) * X ^ 2 * motzGF 1 1 1 1 := by
  intro h; rw [motz2GF_eq] at h
  have hc := congrArg (coeff 0) h
  rw [coeff_zero_one, coeff_C_mul_X_sq_mul_zero] at hc; exact one_ne_zero hc

/-- Erratum witness: `motz12GF` includes the empty path at degree $0$, unlike `motz12PosGF`. -/
theorem motz12GF_ne_motz12PosGF {R : Type*} [CommRing R] [Nontrivial R] (U D u d : R) :
    motz12GF U D u d ≠ motz12PosGF U D u d := by
  intro h; have hc := congrArg (coeff 0) h; simp at hc

end FunctionalEquations

section RadicalFormulas

/-- Discriminant power series `((u + d) * X - 1) ^ 2 - 4 * (U * D) * X ^ 2`. -/
noncomputable def motzDiscriminant {R : Type*} [CommRing R] (U D u d : R) : R⟦X⟧ :=
  (C (u + d) * X - 1) ^ 2 - 4 * C (U * D) * X ^ 2

theorem motzDiscriminant_def {R : Type*} [CommRing R] (U D u d : R) :
    motzDiscriminant U D u d = (C (u + d) * X - 1) ^ 2 - 4 * C (U * D) * X ^ 2 := by rfl

@[simp] theorem constantCoeff_motzDiscriminant {R : Type*} [CommRing R] (U D u d : R) :
    constantCoeff (motzDiscriminant U D u d) = 1 := by simp [motzDiscriminant]

theorem motzDiscriminant_swap_ud {R : Type*} [CommRing R] (U D u d : R) :
    motzDiscriminant U D d u = motzDiscriminant U D u d := by simp [motzDiscriminant, add_comm]

@[simp] theorem motzDiscriminant_one {R : Type*} [CommRing R] :
    motzDiscriminant (1 : R) 1 1 1 = 1 - 4 * X := by simp [motzDiscriminant]; ring

/-- Radical solution for `motzGF` via `PowerSeries.posSqrt`. -/
theorem motzGF_posSqrt_eq {R : Type*} [CommRing R] [Invertible (2 : R)] (U D u d : R) :
    2 * C (U * D) * X ^ 2 * motzGF U D u d =
      1 - C (u + d) * X - posSqrt (motzDiscriminant U D u d) := by
  have hE := motzGF_eq U D u d
  have hsq : ((2 * C (U * D) * X ^ 2) * motzGF U D u d - (1 - C (u + d) * X)) ^ 2 =
      motzDiscriminant U D u d := by
    rw [motzDiscriminant_def]; linear_combination -4 * C (U * D) * X ^ 2 * hE
  have hsub := sub_eq_posSqrt_of_constantCoeff_eq_one (A := 2 * C (U * D) * X ^ 2)
    (B := 1 - C (u + d) * X) (by simp) (by simp) hsq
  linear_combination -hsub

/-- Radical formula `(1 + C (u - d) * X + posSqrt Δ) * motz1GF = 2`. -/
theorem motz1GF_posSqrt_eq {R : Type*} [CommRing R] [Invertible (2 : R)] (U D u d : R) :
    (1 + C (u - d) * X + posSqrt (motzDiscriminant U D u d)) * motz1GF U D u d = 2 := by
  have hE := motzGF_posSqrt_eq U D u d
  rw [map_add] at hE; rw [map_sub]
  linear_combination (2 : R⟦X⟧) * motz1GF_eq U D u d + motz1GF U D u d * hE

/-- Repaired radical formula `(1 - C (u - d) * X + posSqrt Δ) * motz2GF = 2`. -/
theorem motz2GF_posSqrt_eq {R : Type*} [CommRing R] [Invertible (2 : R)] (U D u d : R) :
    (1 - C (u - d) * X + posSqrt (motzDiscriminant U D u d)) * motz2GF U D u d = 2 := by
  have hE := motzGF_posSqrt_eq U D u d
  rw [map_add] at hE; rw [map_sub]
  linear_combination (2 : R⟦X⟧) * motz2GF_eq U D u d + motz2GF U D u d * hE

/-- Erratum counterexample refuting the source paper's radical numerator for `E^{2}` at
`U = D = u = d = 1`. -/
theorem motz2_paperCorollary_ne :
    (1 - C ((1 : ℚ) - 1) * X + posSqrt (motzDiscriminant 1 1 1 1)) * motz2GF 1 1 1 1 ≠
      1 - C ((1 : ℚ) + 1) * X - posSqrt (motzDiscriminant 1 1 1 1) := by
  intro h; have hc := congrArg constantCoeff h; simp at hc

/-- Erratum degree-$3$ coefficient mismatch for the source paper's radical formula for `E^{2}` at
`U = D = u = d = 1`. -/
theorem motz2_paperCorollary_coeff_three :
    coeff 3 ((1 - C ((1 : ℚ) - 1) * X + posSqrt (motzDiscriminant 1 1 1 1)) *
        motz2GF 1 1 1 1) = 0 ∧
      coeff 3 (1 - C ((1 : ℚ) + 1) * X - posSqrt (motzDiscriminant 1 1 1 1)) = 4 := by
  have h2 := motz2GF_posSqrt_eq (1 : ℚ) 1 1 1
  refine ⟨by rw [h2, ← map_ofNat C 2]; simp, ?_⟩
  have hS : coeff 3 (posSqrt (1 - 4 * X : ℚ⟦X⟧)) = -(2 : ℚ) * (catalan 2 : ℚ) :=
    coeff_succ_posSqrt_one_sub_four_mul_X 2
  have hcat : catalan 2 = 2 := by simp [catalan_succ, Fin.sum_univ_two]
  rw [motzDiscriminant_one, map_sub, map_sub, coeff_one, ite_eq_right (by omega), zero_sub]
  have hx : coeff 3 (C ((1 : ℚ) + 1) * X) = 0 := by simp
  rw [hx, hS, hcat]; norm_num

/-- Radical formula for the positive-length birestricted generating function `motz12PosGF`. -/
theorem motz12PosGF_posSqrt_eq {R : Type*} [CommRing R] [Invertible (2 : R)] (U D u d : R) :
    (1 - C (u + d) * X + 2 * C (u * d - U * D) * X ^ 2 +
        posSqrt (motzDiscriminant U D u d)) * motz12PosGF U D u d =
      2 * C (U * D) * X ^ 2 := by
  have hsq : posSqrt (motzDiscriminant U D u d) ^ 2 =
      (C (u + d) * X - 1) ^ 2 - 4 * C (U * D) * X ^ 2 :=
    (posSqrt_sq (constantCoeff_motzDiscriminant U D u d)).trans (motzDiscriminant_def U D u d)
  have h1 := motz1GF_posSqrt_eq U D u d
  have h2 := motz2GF_posSqrt_eq U D u d
  have h12 := motz12PosGF_eq_mul U D u d
  have hfac : 2 * (1 - C (u + d) * X + 2 * C (u * d - U * D) * X ^ 2 +
        posSqrt (motzDiscriminant U D u d)) =
      (1 + C (u - d) * X + posSqrt (motzDiscriminant U D u d)) *
        (1 - C (u - d) * X + posSqrt (motzDiscriminant U D u d)) := by
    simp only [map_add, map_sub, map_mul] at hsq ⊢; linear_combination -hsq
  have h2mul : (2 : R⟦X⟧) * ((1 - C (u + d) * X + 2 * C (u * d - U * D) * X ^ 2 +
      posSqrt (motzDiscriminant U D u d)) * motz12PosGF U D u d) =
      (2 : R⟦X⟧) * (2 * C (U * D) * X ^ 2) := by
    calc
      2 * ((1 - C (u + d) * X + 2 * C (u * d - U * D) * X ^ 2 +
            posSqrt (motzDiscriminant U D u d)) * motz12PosGF U D u d)
          = C (U * D) * X ^ 2 *
              ((1 - C (u - d) * X + posSqrt (motzDiscriminant U D u d)) * motz2GF U D u d) *
              ((1 + C (u - d) * X + posSqrt (motzDiscriminant U D u d)) * motz1GF U D u d) := by
            rw [← mul_assoc 2, hfac, h12]; ring
      _ = 2 * (2 * C (U * D) * X ^ 2) := by rw [h2, h1]; ring
  have hinv := congrArg (C (⅟(2 : R)) * ·) h2mul
  have htwo : C (⅟(2 : R)) * (2 : R⟦X⟧) = 1 := by
    rw [← map_ofNat C 2, ← map_mul, invOf_mul_self, map_one]
  simpa only [← mul_assoc, htwo, one_mul] using hinv

/-- Equivalent radical formula stated for `motz12GF U D u d - 1`. -/
theorem motz12GF_sub_one_posSqrt_eq {R : Type*} [CommRing R] [Invertible (2 : R)]
    (U D u d : R) :
    (1 - C (u + d) * X + 2 * C (u * d - U * D) * X ^ 2 +
        posSqrt (motzDiscriminant U D u d)) * (motz12GF U D u d - 1) =
      2 * C (U * D) * X ^ 2 := by
  rw [← motz12PosGF_eq_sub_one]; exact motz12PosGF_posSqrt_eq U D u d

end RadicalFormulas

section Specializations

@[simp] theorem motz1GenPoly_two {R : Type*} [CommSemiring R] (U D u d : R) :
    motz1GenPoly 2 U D u d = d ^ 2 + U * D := by
  rw [motz1GenPoly_succ 1, Fin.sum_univ_one]; simp [sq]

@[simp] theorem motz2GenPoly_two {R : Type*} [CommSemiring R] (U D u d : R) :
    motz2GenPoly 2 U D u d = u ^ 2 + U * D := by
  rw [motz2GenPoly_succ 1, Fin.sum_univ_one]; simp [sq]

/-- Degree-$2$ coefficient of `motz12PosGF U D u d`. -/
theorem coeff_two_motz12PosGF {R : Type*} [CommSemiring R] (U D u d : R) :
    coeff 2 (motz12PosGF U D u d) = U * D := by
  rw [coeff_motz12PosGF_succ, motz12GenPoly_succ_succ 0, Fin.sum_univ_one]; simp

/-- Degree-$3$ coefficient of `motz12PosGF U D u d`. -/
theorem coeff_three_motz12PosGF {R : Type*} [CommSemiring R] (U D u d : R) :
    coeff 3 (motz12PosGF U D u d) = U * (u + d) * D := by
  rw [coeff_motz12PosGF_succ, motz12GenPoly_succ_succ 1, Fin.sum_univ_two]; simp; ring

/-- Degree-$4$ coefficient of `motz12PosGF U D u d`. -/
theorem coeff_four_motz12PosGF {R : Type*} [CommSemiring R] (U D u d : R) :
    coeff 4 (motz12PosGF U D u d) = U * (d ^ 2 + u * d + 2 * U * D + u ^ 2) * D := by
  rw [coeff_motz12PosGF_succ, motz12GenPoly_succ_succ 2, Fin.sum_univ_three]; simp; ring

/-- Symmetry of `motzGenPoly` under exchanging `u ↔ d`. -/
theorem motzGenPoly_swap_ud {R : Type*} [CommSemiring R] (n : ℕ) (U D u d : R) :
    motzGenPoly n U D d u = motzGenPoly n U D u d := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  cases n with
  | zero => simp
  | succ m =>
    rw [motzGenPoly_succ, motzGenPoly_succ, add_comm d u]; congr 2
    · exact ih m (Nat.lt_succ_self m)
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [ih a.1 (Nat.lt_succ_of_lt a.2), ih (m - 1 - a.1) (by omega)]

/-- Symmetry `motzGF U D d u = motzGF U D u d` under exchanging `u ↔ d`. -/
theorem motzGF_swap_ud {R : Type*} [CommSemiring R] (U D u d : R) :
    motzGF U D d u = motzGF U D u d := by ext n; simp [motzGenPoly_swap_ud]

/-- Exchanging `u ↔ d` maps `motz1GenPoly` to `motz2GenPoly`. -/
theorem motz1GenPoly_eq_motz2GenPoly_swap_ud {R : Type*} [CommSemiring R]
    (n : ℕ) (U D u d : R) :
    motz1GenPoly n U D d u = motz2GenPoly n U D u d := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  cases n with
  | zero => simp
  | succ m =>
    rw [motz1GenPoly_succ, motz2GenPoly_succ, ih m (Nat.lt_succ_self m)]; congr 2
    rw [sum_fin_prod_swap (fun i ↦ motz2GenPoly i U D u d) (fun j ↦ motzGenPoly j U D u d)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [motzGenPoly_swap_ud, ih (m - 1 - a.1) (by omega)]

/-- Exchanging `u ↔ d` maps `motz1GF` to `motz2GF`. -/
theorem motz1GF_eq_motz2GF_swap_ud {R : Type*} [CommSemiring R] (U D u d : R) :
    motz1GF U D d u = motz2GF U D u d := by
  ext n; simp [motz1GenPoly_eq_motz2GenPoly_swap_ud]

/-- Exchanging `u ↔ d` maps `motz2GF` to `motz1GF`. -/
theorem motz2GF_eq_motz1GF_swap_ud {R : Type*} [CommSemiring R] (U D u d : R) :
    motz2GF U D d u = motz1GF U D u d := (motz1GF_eq_motz2GF_swap_ud U D d u).symm

/-- Symmetry `motz12PosGF U D d u = motz12PosGF U D u d` under exchanging `u ↔ d`. -/
theorem motz12PosGF_swap_ud {R : Type*} [CommSemiring R] (U D u d : R) :
    motz12PosGF U D d u = motz12PosGF U D u d := by
  rw [motz12PosGF_eq_mul, motz12PosGF_eq_mul, motz2GF_eq_motz1GF_swap_ud U D u d,
    motz1GF_eq_motz2GF_swap_ud U D u d, mul_right_comm]

/-- Symmetry `motz12GF U D d u = motz12GF U D u d` under exchanging `u ↔ d`. -/
theorem motz12GF_swap_ud {R : Type*} [CommSemiring R] (U D u d : R) :
    motz12GF U D d u = motz12GF U D u d := by
  rw [motz12GF_eq_one_add_motz12PosGF, motz12GF_eq_one_add_motz12PosGF, motz12PosGF_swap_ud]

/-- At unit weights `U = D = u = d = 1`, `[X ^ (n + 2)] motz12PosGF = catalan (n + 1)`. -/
theorem coeff_succ_succ_motz12PosGF_one {R : Type*} [CommSemiring R] (n : ℕ) :
    coeff (n + 2) (motz12PosGF (1 : R) 1 1 1) = (catalan (n + 1) : R) := by
  rw [coeff_motz12PosGF_succ, motz12GenPoly_def]
  simp [stepWordWeight_def, card_motz12Path (n + 2) (by omega)]

/-- At unit weights, `motz12PosGF 1 1 1 1 + X = X * catalanSeries.map (Nat.castRingHom R)`. -/
theorem motz12PosGF_one_add_X {R : Type*} [CommSemiring R] :
    motz12PosGF (1 : R) 1 1 1 + X = X * catalanSeries.map (Nat.castRingHom R) := by
  ext n
  rcases n with _ | _ | m
  · simp
  · rw [map_add, coeff_motz12PosGF_succ, motz12GenPoly_one, zero_add, coeff_X,
      ← pow_one (X : R⟦X⟧), coeff_X_pow_mul']
    simp
  · rw [map_add, show m + 1 + 1 = m + 2 from rfl, coeff_succ_succ_motz12PosGF_one, coeff_X,
      ite_eq_right (by omega), add_zero, ← pow_one (X : R⟦X⟧), coeff_X_pow_mul',
      ite_eq_left (by omega)]
    simp [catalanSeries_coeff]

/-- Quadratic fixed-point equation for `B := X * motzGF y 1 x x`. -/
theorem X_mul_motzGF_eq_self {R : Type*} [CommSemiring R] (y x : R) :
    X * motzGF y 1 x x =
      X * (1 + C (2 * x) * (X * motzGF y 1 x x) + C y * (X * motzGF y 1 x x) ^ 2) := by
  have h := congrArg (X * ·) (motzGF_eq y 1 x x)
  rw [show x + x = 2 * x by ring, show y * 1 = y by ring] at h
  calc
    X * motzGF y 1 x x = X * (1 + C (2 * x) * X * motzGF y 1 x x +
        C y * X ^ 2 * motzGF y 1 x x ^ 2) := h
    _ = X * (1 + C (2 * x) * (X * motzGF y 1 x x) + C y * (X * motzGF y 1 x x) ^ 2) := by ring

/-- Invertibility of `1 + C x * (X * motzGF y 1 x x)` in `R⟦X⟧`. -/
theorem isUnit_one_add_C_mul_X_mul_motzGF {R : Type*} [CommRing R] (y x : R) :
    IsUnit (1 + C x * (X * motzGF y 1 x x)) := isUnit_iff_constantCoeff.mpr (by simp)

/-- Specialization of `motz12PosGF` to equal horizontal weights `(y, 1, x, x)`. -/
theorem motz12PosGF_y_one_x_x_eq {R : Type*} [CommRing R] (y x : R) :
    (1 + C x * (X * motzGF y 1 x x)) ^ 2 * motz12PosGF y 1 x x =
      C y * (X * motzGF y 1 x x) ^ 2 := by
  have hE := motzGF_eq y 1 x x
  have h1 := motz1GF_eq y 1 x x
  have h2 := motz2GF_eq y 1 x x
  have h12 := motz12PosGF_eq_mul y 1 x x
  have hrel : 1 + C x * (X * motzGF y 1 x x) =
      (1 - (C (y * 1) * X ^ 2 * motzGF y 1 x x + C x * X)) * motzGF y 1 x x := by
    rw [show x + x = 2 * x by ring, map_mul, map_ofNat] at hE; linear_combination -hE
  have hprod1 : (1 + C x * (X * motzGF y 1 x x)) * motz1GF y 1 x x = motzGF y 1 x x := by
    linear_combination motzGF y 1 x x * h1 + motz1GF y 1 x x * hrel
  have hprod2 : (1 + C x * (X * motzGF y 1 x x)) * motz2GF y 1 x x = motzGF y 1 x x := by
    linear_combination motzGF y 1 x x * h2 + motz2GF y 1 x x * hrel
  calc
    (1 + C x * (X * motzGF y 1 x x)) ^ 2 * motz12PosGF y 1 x x
        = C y * X ^ 2 * ((1 + C x * (X * motzGF y 1 x x)) * motz2GF y 1 x x) *
            ((1 + C x * (X * motzGF y 1 x x)) * motz1GF y 1 x x) := by
          rw [h12, mul_one]; ring
    _ = C y * (X * motzGF y 1 x x) ^ 2 := by rw [hprod2, hprod1]; ring

end Specializations

end Papers.arxiv_2410_04860
