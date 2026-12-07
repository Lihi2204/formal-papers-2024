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

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2410_04860.GeneratingFunctions
public import Papers.arxiv_2410_04860.PermBijection
public import TauCeti.Combinatorics.Young.HookLength.Formula
public import TauCeti.RingTheory.PowerSeries.Derivative

import Mathlib.Data.Nat.Choose.Sum

/-!
# Enumeration According to Peaks and Anderson–Chen–Tarasca Formula

This module formalizes the Anderson–Chen–Tarasca formula and permutation-peak count from
Section 3 of `arXiv:2410.04860v1` (with Bukata et al.'s generating function formalized in
`PeaksGenFun.lean`):
1. Two-row hook-length formula `standardCount_twoRow_mul` and `cast_standardCount_twoRow` for
   `twoRow r s hsr` via `TauCeti.standardCount_mul_prod_hookLength`.
2. Lagrange–Bürmann inversion for `svSYTCount b k := Fintype.card (SetValuedSYT (twoRowRect b) k)`
   from the weighted Motzkin functional equations (`GeneratingFunctions.lean`), together with the
   second Lagrange inversion step giving the rational series coefficient
   `invOfUnit ((1 - 2 * X) ^ (b - 1) * (1 - X) ^ 3) 1`.
3. Elementary partial-fraction, symmetry, and differential-operator proof of the closed sum
   `actSum b k = svSYTCount b k`, Anderson–Chen–Tarasca formula `actFormula_eq` (eq. (320)),
   repaired permutation-peak enumeration `card_innerPeaks_321_eq_actSum`, and counterexamples to
   the index slips in Corollary `\label{321PeaksCor}` (`arXiv:2410.04860v1`).

All declarations are proved under standard Lean axioms.

## Source correspondence

Anchored to `Paper__Clean_for_ArXiv_.tex` (`arXiv:2410.04860v1`,
Section 3, lines 316–335).

## Formalization Notes

In `Paper__Clean_for_ArXiv_.tex` (`arXiv:2410.04860v1`), lines
324–328 define $a_{n,k}^{\mathrm{pk}}(321)$ as the number of
$321$-avoiding permutations of $[n]$ ($n = 2b + k$) with $k$ inner peaks and state that
$a_{n,k}^{\mathrm{pk}}(321)$ equals the sum `actSum b k` counting $\mathrm{SYT}^{+k}(2 \times b)$.
By Theorem `\label{prop:321_bij}`, $\mathrm{SYT}^{+k}(2 \times b)$ maps bijectively onto
$321$-avoiding permutations of $[2b + k - 1]$ having $b - 1$ inner peaks, so the repaired equality
is `(innerPeakCount321 (2 * b + k - 1) (b - 1) : ℚ) = actSum b k`. At `(b = 2, k = 1)`
(`2b + k = 5`), `innerPeakCount321 5 1 = 32 ≠ 10 = actSum 2 1` while `innerPeakCount321 4 1 = 10`;
at `(b = 1, k = 2)` (`2b + k = 4`), `innerPeakCount321 4 2 = 0 ≠ 3 = actSum 1 2` while
`innerPeakCount321 3 0 = 3`.
-/

public section

namespace Papers.arxiv_2410_04860

open Finset Nat PowerSeries TauCeti

/-! ### Hook-length formula for two-row Young diagrams -/

section TwoRowHookLength

private lemma colLen_twoRow_of_lt_snd {r s j : ℕ} (hsr : s ≤ r) (hjs : j < s) :
    (twoRow r s hsr).colLen j = 2 := by
  have hlt1 : 1 < (twoRow r s hsr).colLen j :=
    YoungDiagram.mem_iff_lt_colLen.mp ((mem_twoRow_iff hsr).mpr (Or.inr ⟨rfl, hjs⟩))
  have hle2 : (twoRow r s hsr).colLen j ≤ 2 := by
    by_contra hgt
    have hmem : (2, j) ∈ twoRow r s hsr := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
    rcases (mem_twoRow_iff hsr).mp hmem with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  omega

private lemma colLen_twoRow_of_le_lt {r s j : ℕ} (hsr : s ≤ r) (hsj : s ≤ j) (hjr : j < r) :
    (twoRow r s hsr).colLen j = 1 := by
  have hlt0 : 0 < (twoRow r s hsr).colLen j :=
    YoungDiagram.mem_iff_lt_colLen.mp ((mem_twoRow_iff hsr).mpr (Or.inl ⟨rfl, hjr⟩))
  have hle1 : (twoRow r s hsr).colLen j ≤ 1 := by
    by_contra hgt
    have hmem : (1, j) ∈ twoRow r s hsr := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
    rcases (mem_twoRow_iff hsr).mp hmem with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
  omega

private lemma hookLength_twoRow_rowOne {r s j : ℕ} (hsr : s ≤ r) (hjs : j < s) :
    YoungDiagram.hookLength (twoRow r s hsr) (1, j) = s - j := by
  rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
    rowLen_twoRow_one, colLen_twoRow_of_lt_snd hsr hjs]
  omega

private lemma hookLength_twoRow_rowZero_left {r s j : ℕ} (hsr : s ≤ r) (hjs : j < s) :
    YoungDiagram.hookLength (twoRow r s hsr) (0, j) = r + 1 - j := by
  rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
    rowLen_twoRow_zero, colLen_twoRow_of_lt_snd hsr hjs]
  omega

private lemma hookLength_twoRow_rowZero_right {r s j : ℕ} (hsr : s ≤ r)
    (hsj : s ≤ j) (hjr : j < r) :
    YoungDiagram.hookLength (twoRow r s hsr) (0, j) = r - j := by
  rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
    rowLen_twoRow_zero, colLen_twoRow_of_le_lt hsr hsj hjr]
  omega

private lemma prod_range_sub_eq_factorial (m : ℕ) :
    ∏ j ∈ Finset.range m, (m - j) = m ! := by
  rw [← Finset.prod_range_reflect (fun j ↦ m - j) m]
  have hcongr : ∏ j ∈ Finset.range m, (m - (m - 1 - j)) = ∏ j ∈ Finset.range m, (j + 1) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have := Finset.mem_range.mp hj
    omega
  rw [hcongr, Finset.prod_range_add_one_eq_factorial]

private lemma prod_Ico_sub_eq_factorial (a b : ℕ) (hab : a ≤ b) :
    ∏ j ∈ Finset.Ico a b, (b - j) = (b - a)! := by
  rw [← prod_range_sub_eq_factorial (b - a)]
  refine Finset.prod_bij (fun j _ ↦ j - a) ?_ ?_ ?_ ?_
  · intro j hj
    rcases Finset.mem_Ico.mp hj with ⟨haj, hjb⟩
    exact Finset.mem_range.mpr (by omega)
  · intro j₁ hj₁ j₂ hj₂ heq
    rcases Finset.mem_Ico.mp hj₁ with ⟨ha1, _⟩
    rcases Finset.mem_Ico.mp hj₂ with ⟨ha2, _⟩
    omega
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    exact ⟨a + k, Finset.mem_Ico.mpr ⟨Nat.le_add_right a k, by omega⟩, by omega⟩
  · intro j hj
    rcases Finset.mem_Ico.mp hj with ⟨haj, _⟩
    omega

private lemma prod_hookLength_twoRow_mul (r s : ℕ) (hsr : s ≤ r) :
    (∏ c ∈ (twoRow r s hsr).cells, YoungDiagram.hookLength (twoRow r s hsr) c) *
        (r - s + 1) =
      s ! * (r + 1)! := by
  let row0 : Finset (ℕ × ℕ) :=
    (Finset.range r).map ⟨fun j ↦ (0, j), fun _ _ h ↦ by simpa using h⟩
  let row1 : Finset (ℕ × ℕ) :=
    (Finset.range s).map ⟨fun j ↦ (1, j), fun _ _ h ↦ by simpa using h⟩
  have hcells : (twoRow r s hsr).cells = row0 ∪ row1 := by
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, mem_twoRow_iff, Finset.mem_union, Finset.mem_map,
      Finset.mem_range, row0, row1]
    constructor
    · rintro (⟨rfl, hj⟩ | ⟨rfl, hj⟩)
      · exact Or.inl ⟨j, hj, rfl⟩
      · exact Or.inr ⟨j, hj, rfl⟩
    · rintro (⟨k, hk, h⟩ | ⟨k, hk, h⟩) <;> cases h
      · exact Or.inl ⟨rfl, hk⟩
      · exact Or.inr ⟨rfl, hk⟩
  have hdisj : Disjoint row0 row1 := by
    refine Finset.disjoint_left.mpr fun c hc0 hc1 ↦ ?_
    rcases Finset.mem_map.mp hc0 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hc1 with ⟨_, _, h⟩
    cases h
  have hrow1 : ∏ c ∈ row1, YoungDiagram.hookLength (twoRow r s hsr) c = s ! := by
    rw [Finset.prod_map]
    calc
      ∏ j ∈ Finset.range s, YoungDiagram.hookLength (twoRow r s hsr) (1, j)
          = ∏ j ∈ Finset.range s, (s - j) := by
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            exact hookLength_twoRow_rowOne hsr (Finset.mem_range.mp hj)
      _ = s ! := prod_range_sub_eq_factorial s
  have hrow0 : ∏ c ∈ row0, YoungDiagram.hookLength (twoRow r s hsr) c =
      (∏ j ∈ Finset.range s, (r + 1 - j)) * (r - s)! := by
    rw [Finset.prod_map]
    have hsplit : Finset.range r = Finset.Ico 0 s ∪ Finset.Ico s r := by
      rw [← Nat.Ico_zero_eq_range, Finset.Ico_union_Ico_eq_Ico (Nat.zero_le s) hsr]
    have hdisj0 : Disjoint (Finset.Ico 0 s) (Finset.Ico s r) :=
      Finset.Ico_disjoint_Ico_consecutive 0 s r
    calc
      ∏ j ∈ Finset.range r, YoungDiagram.hookLength (twoRow r s hsr) (0, j)
          = (∏ j ∈ Finset.Ico 0 s, YoungDiagram.hookLength (twoRow r s hsr) (0, j)) *
              (∏ j ∈ Finset.Ico s r, YoungDiagram.hookLength (twoRow r s hsr) (0, j)) := by
            rw [hsplit, Finset.prod_union hdisj0]
      _ = (∏ j ∈ Finset.range s, (r + 1 - j)) * (∏ j ∈ Finset.Ico s r, (r - j)) := by
            congr 1
            · rw [Nat.Ico_zero_eq_range]
              exact Finset.prod_congr rfl fun j hj ↦
                hookLength_twoRow_rowZero_left hsr (Finset.mem_range.mp hj)
            · refine Finset.prod_congr rfl fun j hj ↦ ?_
              rcases Finset.mem_Ico.mp hj with ⟨hsj, hjr⟩
              exact hookLength_twoRow_rowZero_right hsr hsj hjr
      _ = (∏ j ∈ Finset.range s, (r + 1 - j)) * (r - s)! := by
            rw [prod_Ico_sub_eq_factorial s r hsr]
  have hr1 : (∏ j ∈ Finset.range s, (r + 1 - j)) * (r + 1 - s)! = (r + 1)! := by
    have hsplit : Finset.range (r + 1) = Finset.Ico 0 s ∪ Finset.Ico s (r + 1) := by
      rw [← Nat.Ico_zero_eq_range, Finset.Ico_union_Ico_eq_Ico (Nat.zero_le s) (by omega)]
    rw [← prod_range_sub_eq_factorial (r + 1), hsplit,
      Finset.prod_union (Finset.Ico_disjoint_Ico_consecutive 0 s (r + 1)),
      Nat.Ico_zero_eq_range, prod_Ico_sub_eq_factorial s (r + 1) (by omega)]
  have hfac : (r - s + 1) * (r - s)! = (r + 1 - s)! := by
    rw [show r + 1 - s = (r - s) + 1 by omega, Nat.factorial_succ]
  rw [hcells, Finset.prod_union hdisj, hrow0, hrow1]
  calc
    (∏ j ∈ Finset.range s, (r + 1 - j)) * (r - s)! * s ! * (r - s + 1)
        = s ! * ((∏ j ∈ Finset.range s, (r + 1 - j)) * ((r - s + 1) * (r - s)!)) := by ring
    _ = s ! * ((∏ j ∈ Finset.range s, (r + 1 - j)) * (r + 1 - s)!) := by rw [hfac]
    _ = s ! * (r + 1)! := by rw [hr1]

/-- Multiplicative hook-length formula for the two-row Young diagram `twoRow r s hsr`:
`f^{(r, s)} * s! * (r + 1)! = (r + s)! * (r - s + 1)`. -/
theorem standardCount_twoRow_mul (r s : ℕ) (hsr : s ≤ r) :
    standardCount (twoRow r s hsr) * (s ! * (r + 1)!) = (r + s)! * (r - s + 1) := by
  calc
    standardCount (twoRow r s hsr) * (s ! * (r + 1)!)
        = standardCount (twoRow r s hsr) *
            ((∏ c ∈ (twoRow r s hsr).cells, YoungDiagram.hookLength (twoRow r s hsr) c) *
              (r - s + 1)) := by
          rw [prod_hookLength_twoRow_mul r s hsr]
    _ = (standardCount (twoRow r s hsr) *
            ∏ c ∈ (twoRow r s hsr).cells, YoungDiagram.hookLength (twoRow r s hsr) c) *
          (r - s + 1) := by ring
    _ = (twoRow r s hsr).card ! * (r - s + 1) := by
          rw [TauCeti.standardCount_mul_prod_hookLength]
    _ = (r + s)! * (r - s + 1) := by rw [card_twoRow]

/-- Rational hook-length formula for `twoRow r s hsr`:
`(f^{(r, s)} : ℚ) = (r + s)! * (r - s + 1) / (s! * (r + 1)!)`. -/
theorem cast_standardCount_twoRow (r s : ℕ) (hsr : s ≤ r) :
    (standardCount (twoRow r s hsr) : ℚ) =
      ((r + s)! : ℚ) * (r - s + 1 : ℚ) / ((s ! : ℚ) * ((r + 1)! : ℚ)) := by
  have hden : (s ! : ℚ) * ((r + 1)! : ℚ) ≠ 0 := by positivity
  rw [eq_div_iff hden]
  have h := congrArg (Nat.cast (R := ℚ)) (standardCount_twoRow_mul r s hsr)
  push_cast [hsr] at h
  exact h

end TwoRowHookLength

/-! ### Counts and Lagrange–Bürmann inversion for `#SYT^{+k}(2 × b)` -/

section LagrangeCount

/-- Number of set-valued standard Young tableaux of rectangular $2 \times b$ shape with $k$ extra
entries, `# SYT^{+k}(2 × b)`. -/
noncomputable def svSYTCount (b k : ℕ) : ℕ :=
  Fintype.card (SetValuedSYT (twoRowRect b) k)

theorem svSYTCount_def (b k : ℕ) :
    svSYTCount b k = Fintype.card (SetValuedSYT (twoRowRect b) k) := by
  rfl

/-- Number of $321$-avoiding permutations of `Fin N` having exactly `r` inner peaks. -/
noncomputable def innerPeakCount321 (N r : ℕ) : ℕ :=
  (Finset.univ.filter fun π : {π : Equiv.Perm (Fin N) // Is321Avoiding π} ↦
    (innerPeaks π.1).card = r).card

theorem innerPeakCount321_def (N r : ℕ) :
    innerPeakCount321 N r =
      (Finset.univ.filter fun π : {π : Equiv.Perm (Fin N) // Is321Avoiding π} ↦
        (innerPeaks π.1).card = r).card := by
  rfl

private lemma coeff_motz12PosGF_poly_X (b k : ℕ) (hb : 1 ≤ b) :
    (coeff (2 * b + k) (motz12PosGF (Polynomial.X : Polynomial ℚ) 1 1 1)).coeff b =
      (svSYTCount b k : ℚ) := by
  have hpos : 2 * b + k ≠ 0 := by omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero hpos
  rw [hm, coeff_motz12PosGF_succ, ← hm, motz12GenPoly_def,
    ← Polynomial.lcoeff_apply (R := ℚ) b, map_sum]
  have hterm : ∀ P : Motz12Path (2 * b + k),
      Polynomial.lcoeff ℚ b (stepWordWeight (Polynomial.X : Polynomial ℚ) 1 1 1 P.toList) =
        if upCount P.toList = b then (1 : ℚ) else 0 := by
    intro P
    simp only [Polynomial.lcoeff_apply, stepWordWeight_def, one_pow, mul_one,
      Polynomial.coeff_X_pow]
    by_cases h : upCount P.toList = b
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [hterm, Finset.sum_boole]
  have hfilt : (Finset.univ.filter fun P : Motz12Path (2 * b + k) ↦ upCount P.toList = b) =
      Finset.univ.filter fun P : Motz12Path (2 * b + k) ↦ horizCount P.toList = k := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 := P.upCount_eq_downCount
    have h2 := upCount_add_downCount_add_horizCount P.toList
    rw [P.length_eq] at h2
    omega
  rw [hfilt, svSYTCount_def, Fintype.card_congr (betaEquiv b k), Fintype.card_subtype]

/-- Formal antiderivative `∫₀ˣ f(t) dt` of a power series `f` over a `ℚ`-algebra. -/
noncomputable def psAntideriv {R : Type*} [CommRing R] [Algebra ℚ R] (f : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    if n = 0 then 0 else algebraMap ℚ R (1 / (n : ℚ)) * coeff (n - 1) f

theorem psAntideriv_def {R : Type*} [CommRing R] [Algebra ℚ R] (f : R⟦X⟧) :
    psAntideriv f =
      PowerSeries.mk fun n ↦
        if n = 0 then 0 else algebraMap ℚ R (1 / (n : ℚ)) * coeff (n - 1) f := by
  rfl

@[simp] theorem constantCoeff_psAntideriv {R : Type*} [CommRing R] [Algebra ℚ R] (f : R⟦X⟧) :
    constantCoeff (psAntideriv f) = 0 := by
  simp [psAntideriv_def]

@[simp] theorem coeff_succ_psAntideriv {R : Type*} [CommRing R] [Algebra ℚ R]
    (f : R⟦X⟧) (n : ℕ) :
    coeff (n + 1) (psAntideriv f) = algebraMap ℚ R (1 / ((n + 1 : ℕ) : ℚ)) * coeff n f := by
  simp [psAntideriv_def]

@[simp] theorem derivative_psAntideriv {R : Type*} [CommRing R] [Algebra ℚ R] (f : R⟦X⟧) :
    d⁄dX (psAntideriv f) = f := by
  ext n
  rw [coeff_derivative, coeff_succ_psAntideriv]
  have hcast : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by simp
  push_cast
  rw [mul_right_comm, hcast, ← map_mul, one_div_mul_cancel (by positivity), map_one, one_mul]

private lemma polynomial_coeff_map_C_mul (f : ℚ⟦X⟧) (m n b : ℕ) :
    (coeff n (C ((Polynomial.X : Polynomial ℚ) ^ m) *
        PowerSeries.map Polynomial.C f)).coeff b =
      if m = b then coeff n f else 0 := by
  rw [coeff_C_mul, coeff_map, Polynomial.coeff_X_pow_mul']
  by_cases hmb : m = b
  · subst hmb
    simp
  · rw [ite_eq_right hmb]
    split_ifs with hle
    · exact Polynomial.coeff_C_of_ne_zero (by omega)
    · rfl

private lemma derivative_mul_series {A : Type*} [CommRing A] (f g : A⟦X⟧) :
    d⁄dX (f * g) = f * d⁄dX g + g * d⁄dX f := by
  simpa only [smul_eq_mul] using (PowerSeries.derivative (R := A)).leibniz f g

private lemma derivative_C_mul_series {A : Type*} [CommRing A] (a : A) (f : A⟦X⟧) :
    d⁄dX (C a * f) = C a * d⁄dX f := by
  rw [derivative_mul_series, derivative_C, mul_zero, add_zero]

private lemma mul_svSYTCount_eq_choose_mul_coeff_add (b k : ℕ) (hb : 1 ≤ b) :
    ((2 * b + k : ℕ) : ℚ) * (svSYTCount b k : ℚ) =
      2 * ((2 * b + k).choose (b - 1) : ℚ) *
        coeff k ((1 + 2 * X : ℚ⟦X⟧) ^ (b + k + 1) * invOfUnit ((1 + X : ℚ⟦X⟧) ^ 3) 1) := by
  let Y : Polynomial ℚ := Polynomial.X
  let R := Polynomial ℚ
  let φ : R⟦X⟧ := 1 + 2 * X + C Y * X ^ 2
  have hφ : IsUnit (constantCoeff φ) := by simp [φ]
  let B : R⟦X⟧ := X * motzGF Y 1 1 1
  have hB0 : constantCoeff B = 0 := by simp [B]
  have hBs : HasSubst B := .of_constantCoeff_zero' hB0
  have hφB : φ.subst B = 1 + 2 * B + C Y * B ^ 2 := by
    rw [← coe_substAlgHom hBs]
    simp only [φ, map_add, map_mul, map_pow, map_one, map_ofNat, coe_substAlgHom, subst_C,
      subst_X hBs]
    rfl
  have hBeq : B = lagrangeSeries φ hφ := by
    refine (eq_lagrangeSeries_iff φ hφ).mpr ⟨hB0, ?_⟩
    rw [hφB, ← map_ofNat C 2]
    simpa [B] using X_mul_motzGF_eq_self Y 1
  let u2 : R⟦X⟧ := (1 + X) ^ 2
  have hu2 : constantCoeff u2 = ((1 : Rˣ) : R) := by simp [u2]
  let u3 : R⟦X⟧ := (1 + X) ^ 3
  have hu3 : constantCoeff u3 = ((1 : Rˣ) : R) := by simp [u3]
  let g : R⟦X⟧ := C Y * X ^ 2 * invOfUnit u2 1
  have hg_mul : u2 * g = C Y * X ^ 2 := by
    calc
      u2 * g = C Y * X ^ 2 * (u2 * invOfUnit u2 1) := by dsimp [g]; ring
      _ = C Y * X ^ 2 := by rw [mul_invOfUnit u2 1 hu2, mul_one]
  have hgB : g.subst B = motz12PosGF Y 1 1 1 := by
    have h1 : (1 + B) ^ 2 * g.subst B = C Y * B ^ 2 := by
      have hsub := congrArg (substAlgHom hBs) hg_mul
      simp only [map_mul, map_pow, map_add, map_one, coe_substAlgHom, subst_C,
        subst_X hBs, u2] at hsub
      exact hsub
    have h2 : (1 + B) ^ 2 * motz12PosGF Y 1 1 1 = C Y * B ^ 2 := by
      simpa [B] using motz12PosGF_y_one_x_x_eq Y 1
    have hunit : IsUnit ((1 + B) ^ 2) := (isUnit_iff_constantCoeff.mpr (by simp [hB0])).pow 2
    exact hunit.mul_left_cancel (h1.trans h2.symm)
  have hdg_mul : u3 * d⁄dX g = 2 * C Y * X := by
    have hd := congrArg (fun p : R⟦X⟧ ↦ (1 + X) * d⁄dX p) hg_mul
    have hu2d : d⁄dX u2 = 2 * (1 + X) := by
      dsimp [u2]
      rw [derivative_pow]
      simp
    have hxd : d⁄dX (C Y * X ^ 2) = 2 * C Y * X := by
      rw [derivative_C_mul_series, derivative_pow]
      simp
      ring
    rw [derivative_mul_series, hu2d, hxd] at hd
    have h3 : (1 + X) * (u2 * d⁄dX g + g * (2 * (1 + X))) = u3 * d⁄dX g + 2 * (u2 * g) := by
      dsimp [u2, u3]; ring
    rw [h3, hg_mul] at hd
    linear_combination hd
  have hdg : d⁄dX g = 2 * C Y * X * invOfUnit u3 1 := by
    have hu3_unit : IsUnit u3 := isUnit_iff_constantCoeff.mpr (by simp [hu3])
    refine hu3_unit.mul_left_cancel ?_
    rw [hdg_mul, show u3 * (2 * C Y * X * invOfUnit u3 1) =
      2 * C Y * X * (u3 * invOfUnit u3 1) by ring, mul_invOfUnit u3 1 hu3, mul_one]
  have hlag := nsmul_coeff_succ_subst_lagrangeSeries φ g hφ (2 * b + k - 1)
  have hidx : 2 * b + k - 1 + 1 = 2 * b + k := by omega
  rw [hidx, ← hBeq, hgB, hdg] at hlag
  have hidx2 : 2 * b + k - 1 = (2 * b + k - 2) + 1 := by omega
  have hcoeff_rhs :
      coeff (2 * b + k - 1) (2 * C Y * X * invOfUnit u3 1 * φ ^ (2 * b + k)) =
        2 * Y * coeff (2 * b + k - 2) (invOfUnit u3 1 * φ ^ (2 * b + k)) := by
    rw [show 2 * C Y * X * invOfUnit u3 1 * φ ^ (2 * b + k) =
        C (2 * Y) * (X * (invOfUnit u3 1 * φ ^ (2 * b + k))) by
        rw [map_mul, map_ofNat]; ring]
    rw [coeff_C_mul, hidx2, coeff_succ_X_mul]
  rw [hcoeff_rhs] at hlag
  have hpow : φ ^ (2 * b + k) = ∑ m ∈ Finset.range (2 * b + k + 1),
      ((2 * b + k).choose m : R⟦X⟧) * (C Y * X ^ 2) ^ m * (1 + 2 * X) ^ (2 * b + k - m) := by
    rw [show φ = C Y * X ^ 2 + (1 + 2 * X) by dsimp [φ]; ring, add_pow]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  let qinv : ℚ⟦X⟧ := invOfUnit ((1 + X : ℚ⟦X⟧) ^ 3) 1
  have hqinv_map : PowerSeries.map (Polynomial.C : ℚ →+* R) qinv = invOfUnit u3 1 := by
    have hu3_unit : IsUnit u3 := isUnit_iff_constantCoeff.mpr (by simp [hu3])
    refine hu3_unit.mul_left_cancel ?_
    have hq : (1 + X : ℚ⟦X⟧) ^ 3 * qinv = 1 := mul_invOfUnit _ 1 (by simp)
    have hqm := congrArg (PowerSeries.map (Polynomial.C : ℚ →+* R)) hq
    simp only [map_mul, map_pow, map_add, map_one, map_X] at hqm
    rw [hqm, mul_invOfUnit u3 1 hu3]
  have hsum_coeff :
      (coeff (2 * b + k - 2) (invOfUnit u3 1 * φ ^ (2 * b + k))).coeff (b - 1) =
        ((2 * b + k).choose (b - 1) : ℚ) *
          coeff k ((1 + 2 * X : ℚ⟦X⟧) ^ (b + k + 1) * qinv) := by
    rw [hpow, Finset.mul_sum, map_sum, ← Polynomial.lcoeff_apply (R := ℚ) (b - 1), map_sum]
    have hterm : ∀ m ∈ Finset.range (2 * b + k + 1),
        Polynomial.lcoeff ℚ (b - 1) (coeff (2 * b + k - 2) (invOfUnit u3 1 *
          (((2 * b + k).choose m : R⟦X⟧) * (C Y * X ^ 2) ^ m *
            (1 + 2 * X) ^ (2 * b + k - m)))) =
          if m = b - 1 then ((2 * b + k).choose (b - 1) : ℚ) *
            coeff k ((1 + 2 * X : ℚ⟦X⟧) ^ (b + k + 1) * qinv) else 0 := by
      intro m _
      rw [Polynomial.lcoeff_apply]
      have hterm_eq :
          invOfUnit u3 1 * (((2 * b + k).choose m : R⟦X⟧) * (C Y * X ^ 2) ^ m *
              (1 + 2 * X) ^ (2 * b + k - m)) =
            X ^ (2 * m) * (C (Y ^ m) * PowerSeries.map (Polynomial.C : ℚ →+* R)
              (((2 * b + k).choose m : ℚ⟦X⟧) * (1 + 2 * X : ℚ⟦X⟧) ^ (2 * b + k - m) *
                qinv)) := by
        rw [mul_pow, ← map_pow, ← pow_mul, ← hqinv_map]
        simp only [map_mul, map_pow, map_add, map_one, map_ofNat, map_X, map_natCast]
        ring
      rw [hterm_eq, coeff_X_pow_mul']
      by_cases hmb : m = b - 1
      · subst hmb
        have hle : 2 * (b - 1) ≤ 2 * b + k - 2 := by omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          polynomial_coeff_map_C_mul, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          mul_assoc, coeff_natCast_mul]
        have hsub1 : 2 * b + k - 2 - 2 * (b - 1) = k := by omega
        have hsub2 : 2 * b + k - (b - 1) = b + k + 1 := by omega
        rw [hsub1, hsub2]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmb)]
        split_ifs with hle
        · rw [polynomial_coeff_map_C_mul, ite_eq_right_iff.mpr (fun h ↦ absurd h hmb)]
        · exact Polynomial.coeff_zero _
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]
  have hlhs := congrArg (fun p : Polynomial ℚ ↦ p.coeff b) hlag
  have hb_eq : b = (b - 1) + 1 := by omega
  have hrhs_eq :
      2 * Y * coeff (2 * b + k - 2) (invOfUnit u3 1 * φ ^ (2 * b + k)) =
        Polynomial.C 2 *
          (Polynomial.X * coeff (2 * b + k - 2) (invOfUnit u3 1 * φ ^ (2 * b + k))) := by
    rw [map_ofNat Polynomial.C 2]
    dsimp [Y]
    ring
  have hcoeff_X :
      (Polynomial.X * coeff (2 * b + k - 2) (invOfUnit u3 1 * φ ^ (2 * b + k))).coeff b =
        (coeff (2 * b + k - 2) (invOfUnit u3 1 * φ ^ (2 * b + k))).coeff (b - 1) := by
    conv_lhs => arg 2; rw [hb_eq]
    exact Polynomial.coeff_X_mul (R := ℚ) _ _
  rw [nsmul_eq_mul, Polynomial.coeff_natCast_mul, coeff_motz12PosGF_poly_X b k hb,
    hrhs_eq, Polynomial.coeff_C_mul, hcoeff_X, hsum_coeff] at hlhs
  rw [hlhs]
  ring

private lemma coeff_one_add_two_X_pow_mul_inv (b k : ℕ) (hb : 1 ≤ b) :
    coeff k ((1 + 2 * X : ℚ⟦X⟧) ^ (b + k + 1) * invOfUnit ((1 + X : ℚ⟦X⟧) ^ 3) 1) =
      coeff k (invOfUnit ((1 - 2 * X : ℚ⟦X⟧) ^ (b - 1) * (1 - X) ^ 3) 1) := by
  let φ : ℚ⟦X⟧ := 1 + 2 * X
  have hφ : IsUnit (constantCoeff φ) := by simp [φ]
  let U : ℚ⟦X⟧ := lagrangeSeries φ hφ
  have hU0 : constantCoeff U = 0 := constantCoeff_lagrangeSeries φ hφ
  have hUs : HasSubst U := .of_constantCoeff_zero' hU0
  have hU_eq : U = X * (1 + 2 * U) := by
    have h := lagrangeSeries_eq_X_mul_subst φ hφ
    rw [← coe_substAlgHom hUs] at h
    simpa only [φ, U, map_add, map_mul, map_one, map_ofNat, coe_substAlgHom, subst_X hUs] using h
  have h12U : (1 - 2 * X) * U = X := by linear_combination hU_eq
  have h12_twoU : (1 - 2 * X) * (1 + 2 * U) = 1 := by linear_combination 2 * h12U
  have h12_oneU : (1 - 2 * X) * (1 + U) = 1 - X := by linear_combination h12U
  have h12_dU : (1 - 2 * X) ^ 2 * d⁄dX U = 1 := by
    have hd := congrArg d⁄dX h12U
    have hd2 : d⁄dX (2 * X : ℚ⟦X⟧) = 2 := by
      rw [← map_ofNat C 2, derivative_C_mul_series, derivative_X, mul_one, map_ofNat]
    rw [derivative_mul_series, derivative_X, map_sub, derivative_one, zero_sub, hd2] at hd
    linear_combination (1 - 2 * X) * hd + 2 * h12U
  let qinv : ℚ⟦X⟧ := invOfUnit ((1 + X : ℚ⟦X⟧) ^ 3) 1
  have hqinv : (1 + X : ℚ⟦X⟧) ^ 3 * qinv = 1 := mul_invOfUnit _ 1 (by simp)
  have hqinvU : (1 + U) ^ 3 * qinv.subst U = 1 := by
    have hsub := congrArg (substAlgHom hUs) hqinv
    simp only [map_mul, map_pow, map_add, map_one, coe_substAlgHom, subst_X hUs] at hsub
    exact hsub
  let f : ℚ⟦X⟧ := (1 + 2 * X : ℚ⟦X⟧) ^ b * qinv
  let g : ℚ⟦X⟧ := psAntideriv f
  have hlag := coeff_succ_subst_lagrangeSeries φ g hφ k
  rw [derivative_psAntideriv, Algebra.algebraMap_self, RingHom.id_apply] at hlag
  have hmul_lag : ((k + 1 : ℕ) : ℚ) * coeff (k + 1) (g.subst U) =
      coeff k ((1 + 2 * X : ℚ⟦X⟧) ^ (b + k + 1) * qinv) := by
    have hpow : f * φ ^ (k + 1) = (1 + 2 * X : ℚ⟦X⟧) ^ (b + k + 1) * qinv := by
      dsimp [f, φ]
      rw [show b + k + 1 = b + (k + 1) by omega, pow_add]
      ring
    rw [hlag, hpow]
    push_cast
    rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
  have hd_gU : d⁄dX (g.subst U) = f.subst U * d⁄dX U := by
    rw [derivative_subst hUs, derivative_psAntideriv]
  have hfU : f.subst U = (1 + 2 * U) ^ b * qinv.subst U := by
    rw [← coe_substAlgHom hUs]
    simp only [f, map_mul, map_pow, map_add, map_one, map_ofNat, coe_substAlgHom, subst_X hUs]
  let D : ℚ⟦X⟧ := (1 - 2 * X) ^ (b - 1) * (1 - X) ^ 3
  have hD_const : constantCoeff D = ((1 : ℚˣ) : ℚ) := by simp [D]
  have hD_unit : IsUnit D := isUnit_iff_constantCoeff.mpr (by simp [hD_const])
  have hD_mul : D * d⁄dX (g.subst U) = 1 := by
    have h12_pow : D = ((1 - 2 * X) ^ b) * (1 - 2 * X) ^ 2 * (1 + U) ^ 3 := by
      dsimp [D]
      rw [← h12_oneU, mul_pow, show (1 - 2 * X) ^ (b - 1) * ((1 - 2 * X) ^ 3 * (1 + U) ^ 3) =
        (1 - 2 * X) ^ (b - 1 + 3) * (1 + U) ^ 3 by ring,
        show b - 1 + 3 = b + 2 by omega, pow_add]
    have h12b : (1 - 2 * X) ^ b * (1 + 2 * U) ^ b = 1 := by
      rw [← mul_pow, h12_twoU, one_pow]
    rw [hd_gU, hfU, h12_pow]
    calc
      (1 - 2 * X) ^ b * (1 - 2 * X) ^ 2 * (1 + U) ^ 3 *
            ((1 + 2 * U) ^ b * qinv.subst U * d⁄dX U)
          = ((1 - 2 * X) ^ b * (1 + 2 * U) ^ b) * ((1 - 2 * X) ^ 2 * d⁄dX U) *
              ((1 + U) ^ 3 * qinv.subst U) := by ring
      _ = 1 := by rw [h12b, h12_dU, hqinvU, one_mul, one_mul]
  have hderiv_inv : d⁄dX (g.subst U) = invOfUnit D 1 := by
    refine hD_unit.mul_left_cancel ?_
    rw [hD_mul, mul_invOfUnit D 1 hD_const]
  have hcoeff_der : coeff k (d⁄dX (g.subst U)) =
      ((k + 1 : ℕ) : ℚ) * coeff (k + 1) (g.subst U) := by
    rw [coeff_derivative, Nat.cast_add, Nat.cast_one]
    ring
  rw [← hmul_lag, ← hcoeff_der, hderiv_inv]

/-- Lagrange-inversion count of `#SYT^{+k}(2 × b)` for every `b ≥ 1` and `k ≥ 0`. -/
theorem mul_svSYTCount_eq_choose_mul_coeff (b k : ℕ) (hb : 1 ≤ b) :
    ((2 * b + k : ℕ) : ℚ) * (svSYTCount b k : ℚ) =
      2 * ((2 * b + k).choose (b - 1) : ℚ) *
        coeff k (invOfUnit ((1 - 2 * X : ℚ⟦X⟧) ^ (b - 1) * (1 - X) ^ 3) 1) := by
  rw [mul_svSYTCount_eq_choose_mul_coeff_add b k hb, coeff_one_add_two_X_pow_mul_inv b k hb]

/-- For a $2 \times 1$ rectangle with $k$ extra entries, `#SYT^{+k}(2 × 1) = k + 1`. -/
theorem svSYTCount_one (k : ℕ) : svSYTCount 1 k = k + 1 := by
  have h := mul_svSYTCount_eq_choose_mul_coeff 1 k le_rfl
  simp only [Nat.sub_self, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one,
    mul_one] at h
  let S₁ : ℚ⟦X⟧ := PowerSeries.mk (fun _ ↦ (1 : ℚ))
  have hS₁ : (1 - X : ℚ⟦X⟧) * S₁ = 1 := by
    ext (_ | n) <;> simp [S₁, sub_mul, coeff_succ_X_mul]
  have hinv : invOfUnit ((1 - X : ℚ⟦X⟧) ^ 3) 1 = S₁ ^ 3 := by
    have hu : IsUnit ((1 - X : ℚ⟦X⟧) ^ 3) := isUnit_iff_constantCoeff.mpr (by simp)
    refine hu.mul_left_cancel ?_
    rw [mul_invOfUnit _ 1 (by simp), ← mul_pow, hS₁, one_pow]
  have hS2 : ∀ m : ℕ, coeff m (S₁ ^ 2) = (m + 1 : ℚ) := by
    intro m
    rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [S₁]
  have hsum_val : ∀ m : ℕ,
      ∑ i ∈ Finset.range (m + 1), ((i + 1 : ℕ) : ℚ) =
        ((m + 1 : ℕ) : ℚ) * ((m + 2 : ℕ) : ℚ) / 2 := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have hS3 : coeff k (S₁ ^ 3) = ((k + 1 : ℕ) : ℚ) * ((k + 2 : ℕ) : ℚ) / 2 := by
    rw [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsum : ∑ i ∈ Finset.range (k + 1), coeff i (S₁ ^ 2) * coeff (k - i) S₁ =
        ∑ i ∈ Finset.range (k + 1), ((i + 1 : ℕ) : ℚ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hS2 i]
      simp [S₁]
    rw [hsum, hsum_val k]
  rw [hinv, hS3] at h
  have hq : (svSYTCount 1 k : ℚ) = ((k + 1 : ℕ) : ℚ) := by
    have hne : ((2 * 1 + k : ℕ) : ℚ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hne
    rw [h]
    push_cast
    ring
  exact_mod_cast hq

end LagrangeCount

/-! ### Anderson–Chen–Tarasca formula and permutation-peak enumeration -/

section ACTFormula

/-- The Anderson–Chen–Tarasca closed-form sum counting `#SYT^{+k}(2 × b)` (eqs. (320) and (327)
of `arXiv:2410.04860v1`). -/
noncomputable def actSum (b k : ℕ) : ℚ :=
  ∑ c ∈ Finset.range (k / 2 + 1),
    (((k - 2 * c + 1 : ℕ) : ℚ) ^ 2 /
      (((k - c + 1 : ℕ) : ℚ) * ((b + k - c + 1 : ℕ) : ℚ))) *
      (((b + c - 2).choose c : ℚ) * ((b + k - c - 1).choose (b - 1) : ℚ) *
        ((2 * b + k).choose (b + c) : ℚ))

theorem actSum_def (b k : ℕ) :
    actSum b k = ∑ c ∈ Finset.range (k / 2 + 1),
      (((k - 2 * c + 1 : ℕ) : ℚ) ^ 2 /
        (((k - c + 1 : ℕ) : ℚ) * ((b + k - c + 1 : ℕ) : ℚ))) *
        (((b + c - 2).choose c : ℚ) * ((b + k - c - 1).choose (b - 1) : ℚ) *
          ((2 * b + k).choose (b + c) : ℚ)) := by
  rfl

private lemma cast_choose_eq_div {n m : ℕ} (hmn : m ≤ n) :
    (n.choose m : ℚ) = (n ! : ℚ) / ((m ! : ℚ) * ((n - m)! : ℚ)) := by
  have hmul := congrArg (Nat.cast (R := ℚ)) (Nat.choose_mul_factorial_mul_factorial hmn)
  push_cast at hmul
  rw [eq_div_iff (by positivity)]
  linear_combination hmul

private lemma cast_factorial_eq_mul_pred {m : ℕ} (hm : 1 ≤ m) :
    (m ! : ℚ) = (m : ℚ) * ((m - 1)! : ℚ) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨n, rfl⟩
  rw [Nat.factorial_succ, Nat.succ_sub_one]; push_cast; rfl

private lemma descPochhammer_eval_sub_two {b c : ℕ} (hb : 1 ≤ b) :
    (descPochhammer ℚ c).eval ((b : ℚ) + c - 2) =
      (c ! : ℚ) * ((b + c - 2).choose c : ℚ) := by
  rcases eq_or_lt_of_le hb with rfl | hb2
  · rcases eq_or_ne c 0 with rfl | hc0
    · simp
    · have hcast : ((1 : ℕ) : ℚ) + c - 2 = ((c - 1 : ℕ) : ℚ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast, descPochhammer_eval_natCast_of_lt (by omega),
        Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
  · have hcast : (b : ℚ) + c - 2 = ((b + c - 2 : ℕ) : ℚ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add]; push_cast; ring
    rw [hcast, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast; rfl

/-- Eq. (320): Anderson–Chen–Tarasca formula in terms of standard two-row
Young-tableau counts `standardCount` and falling factorials `descPochhammer`, evaluated to
`actSum b k`. -/
theorem actFormula_eq {b k : ℕ} (hb : 1 ≤ b) :
    (k ! : ℚ)⁻¹ * ∑ c ∈ (Finset.range (k / 2 + 1)).attach,
        (standardCount (twoRow (k - c.1) c.1
          (by have := Finset.mem_range.mp c.2; omega)) : ℚ) *
        (standardCount (twoRow (b + k - c.1) (b + c.1)
          (by have := Finset.mem_range.mp c.2; omega)) : ℚ) *
        (descPochhammer ℚ (k - c.1)).eval ((b : ℚ) + k - c.1 - 1) *
        (descPochhammer ℚ c.1).eval ((b : ℚ) + c.1 - 2) =
      actSum b k := by
  rw [Finset.mul_sum, actSum_def, ← Finset.sum_attach (Finset.range (k / 2 + 1))]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hc : c.1 ≤ k / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp c.2)
  have hcast1 : (b : ℚ) + k - c.1 - 1 = ((b + k - c.1 - 1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add]; ring
  have hsymm : (b + k - c.1 - 1).choose (k - c.1) = (b + k - c.1 - 1).choose (b - 1) := by
    rw [← Nat.choose_symm (by omega : k - c.1 ≤ b + k - c.1 - 1),
      show b + k - c.1 - 1 - (k - c.1) = b - 1 by omega]
  rw [cast_standardCount_twoRow, cast_standardCount_twoRow, hcast1,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
    hsymm, descPochhammer_eval_sub_two hb, cast_choose_eq_div (show b + c.1 ≤ 2 * b + k by omega)]
  have hcast_k2c : ((k - 2 * c.1 + 1 : ℕ) : ℚ) = (k : ℚ) - 2 * c.1 + 1 := by
    rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_mul]; push_cast; ring
  have h1 : ((k - c.1 : ℕ) : ℚ) - (c.1 : ℚ) + 1 = ((k - 2 * c.1 + 1 : ℕ) : ℚ) := by
    rw [hcast_k2c, Nat.cast_sub (by omega)]; ring
  have h2 : ((b + k - c.1 : ℕ) : ℚ) - ((b + c.1 : ℕ) : ℚ) + 1 =
      ((k - 2 * c.1 + 1 : ℕ) : ℚ) := by
    rw [hcast_k2c, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add]; ring
  have hf1 : ((k - c.1 + 1)! : ℚ) = ((k - c.1 + 1 : ℕ) : ℚ) * ((k - c.1)! : ℚ) := by
    simpa using cast_factorial_eq_mul_pred (by omega : 1 ≤ k - c.1 + 1)
  have hf2 : ((b + k - c.1 + 1)! : ℚ) =
      ((b + k - c.1 + 1 : ℕ) : ℚ) * ((b + k - c.1)! : ℚ) := by
    simpa using cast_factorial_eq_mul_pred (by omega : 1 ≤ b + k - c.1 + 1)
  rw [show k - c.1 + c.1 = k by omega, show b + k - c.1 + (b + c.1) = 2 * b + k by omega,
    show 2 * b + k - (b + c.1) = b + k - c.1 by omega, h1, h2, hf1, hf2]
  push_cast
  have d1 : ((k - c.1 + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have d2 : ((b + k - c.1 + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

private lemma actSum_one (k : ℕ) : actSum 1 k = (k + 1 : ℚ) := by
  rw [actSum_def, Finset.sum_eq_single 0]
  · have hch : ((2 * 1 + k).choose (1 + 0) : ℚ) = ((k + 2 : ℕ) : ℚ) := by
      simp [show 2 * 1 + k = k + 2 by omega]
    simp only [mul_zero, Nat.sub_zero, add_zero, Nat.sub_self, Nat.choose_zero_right,
      Nat.cast_one, mul_one, one_mul, hch]
    have h1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : ((k + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp; push_cast; ring
  · intro c _ hc0; simp [Nat.choose_eq_zero_of_lt (by omega : 1 + c - 2 < c)]
  · simp

private noncomputable def actSumTerm (b k c : ℕ) : ℚ :=
  (((k - 2 * c + 1 : ℕ) : ℚ) ^ 2 /
    (((k - c + 1 : ℕ) : ℚ) * ((b + k - c + 1 : ℕ) : ℚ))) *
    (((b + c - 2).choose c : ℚ) * ((b + k - c - 1).choose (b - 1) : ℚ) *
      ((2 * b + k).choose (b + c) : ℚ))

private noncomputable def actRatio (b k c : ℕ) : ℚ :=
  (((2 * b + k : ℕ) : ℚ) * ((k + 1 : ℚ) - 2 * c) ^ 2 /
    (((b + c : ℕ) : ℚ) * ((b + c - 1 : ℕ) : ℚ) *
      ((b + k + 1 - c : ℕ) : ℚ) * ((b + k - c : ℕ) : ℚ))) *
    (((b + k + 1)! : ℚ) / (((b - 2)! : ℚ) * ((k + 1)! : ℚ))) *
    ((k + 1).choose c : ℚ)

private lemma actRatio_mul_choose {b k c : ℕ} (hb : 2 ≤ b) (hc : c ≤ k / 2) :
    ((2 * b + k).choose (b - 1) : ℚ) * actRatio b k c =
      ((2 * b + k : ℕ) : ℚ) * actSumTerm b k c := by
  dsimp [actRatio, actSumTerm]
  rw [cast_choose_eq_div (show b - 1 ≤ 2 * b + k by omega),
    cast_choose_eq_div (show c ≤ k + 1 by omega),
    cast_choose_eq_div (show c ≤ b + c - 2 by omega),
    cast_choose_eq_div (show b - 1 ≤ b + k - c - 1 by omega),
    cast_choose_eq_div (show b + c ≤ 2 * b + k by omega)]
  have hf_bc : ((b + c)! : ℚ) =
      ((b + c : ℕ) : ℚ) * ((b + c - 1 : ℕ) : ℚ) * ((b + c - 2)! : ℚ) := by
    rw [cast_factorial_eq_mul_pred (by omega), cast_factorial_eq_mul_pred (by omega),
      show b + c - 1 - 1 = b + c - 2 by omega]; ring
  have hf_bkc : ((b + k - c)! : ℚ) = ((b + k - c : ℕ) : ℚ) * ((b + k - c - 1)! : ℚ) :=
    cast_factorial_eq_mul_pred (by omega)
  have hf_k1c : ((k + 1 - c)! : ℚ) = ((k - c + 1 : ℕ) : ℚ) * ((k - c)! : ℚ) := by
    simpa [show k + 1 - c - 1 = k - c by omega, show k + 1 - c = k - c + 1 by omega] using
      cast_factorial_eq_mul_pred (by omega : 1 ≤ k + 1 - c)
  have hdiff : ((k - 2 * c + 1 : ℕ) : ℚ) = (k + 1 : ℚ) - 2 * c := by
    rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_mul]; push_cast; ring
  rw [show 2 * b + k - (b - 1) = b + k + 1 by omega, show b + c - 2 - c = b - 2 by omega,
    show b + k - c - 1 - (b - 1) = k - c by omega, show 2 * b + k - (b + c) = b + k - c by omega,
    show b + k + 1 - c = b + k - c + 1 by omega, hf_bc, hf_bkc, hf_k1c, hdiff]
  have d1 : ((b + c : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have d2 : ((b + c - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have d3 : ((b + k - c : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have d4 : ((b + k - c + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have d5 : ((k - c + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

private lemma actRatio_symm {b k c : ℕ} (hb : 2 ≤ b) (hc : c ≤ k + 1) :
    actRatio b k (k + 1 - c) = actRatio b k c := by
  dsimp [actRatio]
  rw [Nat.choose_symm hc]
  have h5 : (k + 1 : ℚ) - 2 * ((k + 1 - c : ℕ) : ℚ) = -((k + 1 : ℚ) - 2 * c) := by
    rw [Nat.cast_sub hc, Nat.cast_add]; push_cast; ring
  rw [show b + (k + 1 - c) - 1 = b + k - c by omega,
    show b + k - (k + 1 - c) = b + c - 1 by omega, show b + (k + 1 - c) = b + k + 1 - c by omega,
    show b + k + 1 - (k + 1 - c) = b + c by omega, h5, neg_sq]
  ring

private lemma two_mul_sum_symm (k : ℕ) (f : ℕ → ℚ)
    (hsym : ∀ c ≤ k + 1, f (k + 1 - c) = f c) (hodd : k % 2 = 1 → f (k / 2 + 1) = 0) :
    2 * ∑ c ∈ Finset.range (k / 2 + 1), f c = ∑ c ∈ Finset.range (k + 2), f c := by
  rcases Nat.even_or_odd' k with ⟨t, rfl | rfl⟩
  · have hrefl : ∑ c ∈ Finset.range (t + 1), f (t + 1 + c) =
        ∑ c ∈ Finset.range (t + 1), f c := by
      rw [← Finset.sum_range_reflect (fun c ↦ f (t + 1 + c)) (t + 1)]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hc' := Finset.mem_range.mp hc
      rw [show t + 1 + (t + 1 - 1 - c) = 2 * t + 1 - c by omega]
      exact hsym c (by omega)
    calc 2 * ∑ c ∈ Finset.range (2 * t / 2 + 1), f c
        = ∑ c ∈ Finset.range (t + 1), f c + ∑ c ∈ Finset.range (t + 1), f (t + 1 + c) := by
          rw [show 2 * t / 2 + 1 = t + 1 by omega, two_mul, hrefl]
      _ = ∑ c ∈ Finset.range (2 * t + 2), f c := by
          conv_rhs => rw [show 2 * t + 2 = (t + 1) + (t + 1) by omega, Finset.sum_range_add]
  · have hmid : f (t + 1 + 0) = 0 := by
      simpa [show (2 * t + 1) / 2 + 1 = t + 1 by omega] using hodd (by omega)
    have hrefl : ∑ c ∈ Finset.range (t + 1), f (t + 1 + (c + 1)) =
        ∑ c ∈ Finset.range (t + 1), f c := by
      rw [← Finset.sum_range_reflect (fun c ↦ f (t + 1 + (c + 1))) (t + 1)]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hc' := Finset.mem_range.mp hc
      rw [show t + 1 + (t + 1 - 1 - c + 1) = 2 * t + 1 + 1 - c by omega]
      exact hsym c (by omega)
    calc 2 * ∑ c ∈ Finset.range ((2 * t + 1) / 2 + 1), f c
        = ∑ c ∈ Finset.range (t + 1), f c +
            (∑ c ∈ Finset.range (t + 1), f (t + 1 + (c + 1)) + f (t + 1 + 0)) := by
          rw [show (2 * t + 1) / 2 + 1 = t + 1 by omega, two_mul, hmid, hrefl, add_zero]
      _ = ∑ c ∈ Finset.range (2 * t + 1 + 2), f c := by
          conv_rhs =>
            rw [show 2 * t + 1 + 2 = (t + 1) + (t + 2) by omega, Finset.sum_range_add]
          congr 1
          rw [Finset.sum_range_succ' (fun x ↦ f (t + 1 + x)) (t + 1), Nat.add_zero]

private lemma two_mul_sum_actRatio {b k : ℕ} (hb : 2 ≤ b) :
    2 * ∑ c ∈ Finset.range (k / 2 + 1), actRatio b k c =
      ∑ c ∈ Finset.range (k + 2), actRatio b k c := by
  refine two_mul_sum_symm k (actRatio b k) (fun c hc ↦ actRatio_symm hb hc) fun hk ↦ ?_
  have hq := congrArg (Nat.cast (R := ℚ)) (by omega : 2 * (k / 2 + 1) = k + 1)
  push_cast at hq
  have hzero : (k + 1 : ℚ) - 2 * ((k / 2 + 1 : ℕ) : ℚ) = 0 := by push_cast; linarith
  dsimp [actRatio]; rw [hzero]; simp

private lemma partial_fraction_actRatio {p q : ℚ}
    (hp : p ≠ 0) (hp1 : p - 1 ≠ 0) (hq : q ≠ 0) (hq1 : q - 1 ≠ 0) :
    (p + q - 1) * (q - p) ^ 2 / (p * (p - 1) * q * (q - 1)) =
      (p + q - 2) * (1 / (p - 1) + 1 / (q - 1)) - (p + q) * (1 / p + 1 / q) := by
  field_simp; ring

private noncomputable def betaBinomJ (r m : ℕ) : ℚ :=
  ∑ c ∈ Finset.range (m + 1), (m.choose c : ℚ) / ((r + c : ℕ) : ℚ)

private noncomputable def betaBinomB (r m : ℕ) : ℚ :=
  (((r + m)! : ℚ) / (((r - 1)! : ℚ) * (m ! : ℚ))) * betaBinomJ r m

private lemma sum_actRatio_eq_betaBinomB {b k : ℕ} (hb : 2 ≤ b) :
    ∑ c ∈ Finset.range (k + 2), actRatio b k c =
      2 * (((2 * b + k - 1 : ℕ) : ℚ) * ((b + k + 1 : ℕ) : ℚ) * betaBinomB (b - 1) (k + 1) -
        ((b - 1 : ℕ) : ℚ) * ((2 * b + k + 1 : ℕ) : ℚ) * betaBinomB b (k + 1)) := by
  let m := k + 1
  have hterm : ∀ c ∈ Finset.range (m + 1), actRatio b k c =
      ((2 * b + k - 1 : ℕ) : ℚ) * ((b + k + 1 : ℕ) : ℚ) *
        (((b - 1 + m)! : ℚ) / (((b - 2)! : ℚ) * (m ! : ℚ))) *
          ((m.choose c : ℚ) / ((b - 1 + c : ℕ) : ℚ) +
            (m.choose c : ℚ) / ((b - 1 + (m - c) : ℕ) : ℚ)) -
      ((b - 1 : ℕ) : ℚ) * ((2 * b + k + 1 : ℕ) : ℚ) *
        (((b + m)! : ℚ) / (((b - 1)! : ℚ) * (m ! : ℚ))) *
          ((m.choose c : ℚ) / ((b + c : ℕ) : ℚ) +
            (m.choose c : ℚ) / ((b + (m - c) : ℕ) : ℚ)) := by
    intro c hc
    have hc' : c ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
    let p : ℚ := ((b + c : ℕ) : ℚ)
    let q : ℚ := ((b + m - c : ℕ) : ℚ)
    have hp_sub : p - 1 = ((b - 1 + c : ℕ) : ℚ) := by
      dsimp [p]; rw [show b + c = (b - 1 + c) + 1 by omega]; push_cast; ring
    have hq_sub : q - 1 = ((b - 1 + (m - c) : ℕ) : ℚ) := by
      dsimp [q, m]; rw [show b + (k + 1) - c = (b - 1 + (k + 1 - c)) + 1 by omega]
      push_cast; ring
    have hpf := partial_fraction_actRatio (by dsimp [p]; exact Nat.cast_ne_zero.mpr (by omega))
      (hp_sub ▸ Nat.cast_ne_zero.mpr (by omega))
      (by dsimp [q]; exact Nat.cast_ne_zero.mpr (by omega))
      (hq_sub ▸ Nat.cast_ne_zero.mpr (by omega))
    have hq_eq : q = ((b + (m - c) : ℕ) : ℚ) := by
      dsimp [q]; rw [show b + m - c = b + (m - c) by omega]
    have hpq1 : p + q - 1 = ((2 * b + k : ℕ) : ℚ) := by
      dsimp [p, q, m]; rw [show b + (k + 1) - c = b + k + 1 - c by omega,
        Nat.cast_sub (by omega)]; push_cast; ring
    have hpq2 : p + q - 2 = ((2 * b + k - 1 : ℕ) : ℚ) := by
      rw [show p + q - 2 = (p + q - 1) - 1 by ring, hpq1,
        show 2 * b + k = (2 * b + k - 1) + 1 by omega]; push_cast; ring
    have hpq : p + q = ((2 * b + k + 1 : ℕ) : ℚ) := by
      rw [show p + q = (p + q - 1) + 1 by ring, hpq1]; push_cast; ring
    have hqp : q - p = (k + 1 : ℚ) - 2 * c := by
      dsimp [p, q, m]; rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hpref1 : (((b + k + 1)! : ℚ) / (((b - 2)! : ℚ) * (m ! : ℚ))) =
        ((b + k + 1 : ℕ) : ℚ) * (((b - 1 + m)! : ℚ) / (((b - 2)! : ℚ) * (m ! : ℚ))) := by
      rw [cast_factorial_eq_mul_pred (by omega : 1 ≤ b + k + 1),
        show b + k + 1 - 1 = b - 1 + m by omega]; ring
    have hfac2 : ((b - 1)! : ℚ) = ((b - 1 : ℕ) : ℚ) * ((b - 2)! : ℚ) := by
      simpa [show b - 1 - 1 = b - 2 by omega] using
        cast_factorial_eq_mul_pred (by omega : 1 ≤ b - 1)
    have hpref2 : (((b + k + 1)! : ℚ) / (((b - 2)! : ℚ) * (m ! : ℚ))) =
        ((b - 1 : ℕ) : ℚ) * (((b + m)! : ℚ) / (((b - 1)! : ℚ) * (m ! : ℚ))) := by
      rw [show b + k + 1 = b + m by omega, hfac2]
      have hne1 : ((b - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    have hact_eq : actRatio b k c =
        ((p + q - 1) * (q - p) ^ 2 / (p * (p - 1) * q * (q - 1))) *
          (((b + k + 1)! : ℚ) / (((b - 2)! : ℚ) * (m ! : ℚ))) * (m.choose c : ℚ) := by
      dsimp [actRatio]
      have hbc1 : ((b + c - 1 : ℕ) : ℚ) = p - 1 := by
        rw [hp_sub, show b + c - 1 = b - 1 + c by omega]
      have hbkc1 : ((b + k - c : ℕ) : ℚ) = q - 1 := by
        rw [hq_sub, show b + k - c = b - 1 + (m - c) by omega]
      rw [hpq1, hqp, hbc1, hbkc1]; dsimp [p, q, m]; ring_nf
    rw [hact_eq, hpf, hpq2, hpq, hp_sub, hq_sub, hq_eq, sub_mul, sub_mul]
    congr 1 <;> [rw [hpref1]; rw [hpref2]] <;> ring
  have hrefl : ∀ r : ℕ, ∑ c ∈ Finset.range (m + 1),
      ((m.choose c : ℚ) / ((r + c : ℕ) : ℚ) + (m.choose c : ℚ) / ((r + (m - c) : ℕ) : ℚ)) =
      2 * betaBinomJ r m := by
    intro r
    rw [Finset.sum_add_distrib]
    have hsym : ∑ c ∈ Finset.range (m + 1), (m.choose c : ℚ) / ((r + (m - c) : ℕ) : ℚ) =
        betaBinomJ r m := by
      rw [← Finset.sum_range_reflect (fun c ↦ (m.choose c : ℚ) / ((r + (m - c) : ℕ) : ℚ)) (m + 1)]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hc' := Finset.mem_range.mp hc
      rw [show m + 1 - 1 - c = m - c by omega, Nat.choose_symm (by omega),
        show m - (m - c) = c by omega]
    rw [hsym, betaBinomJ, two_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hrefl (b - 1), hrefl b]
  dsimp [betaBinomB, m]; rw [show b - 1 - 1 = b - 2 by omega]; ring

private lemma choose_succ_mul_sub (n c : ℕ) :
    (n + 1).choose c * (n + 1 - c) = (n + 1) * n.choose c := by
  rcases le_or_gt c n with hcn | hcn
  · have h1 := Nat.choose_mul_factorial_mul_factorial (show c ≤ n + 1 by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial hcn
    have hfac : (n + 1 - c)! = (n + 1 - c) * (n - c)! := by
      rw [show n + 1 - c = (n - c) + 1 by omega, Nat.factorial_succ]
    rw [hfac] at h1
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos c) (Nat.factorial_pos _))
    calc (n + 1).choose c * (n + 1 - c) * (c ! * (n - c)!)
        = (n + 1).choose c * c ! * ((n + 1 - c) * (n - c)!) := by ring
      _ = (n + 1)! := h1
      _ = (n + 1) * n ! := Nat.factorial_succ n
      _ = (n + 1) * n.choose c * (c ! * (n - c)!) := by rw [← h2]; ring
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hcn) with rfl | hgt
    · simp
    · simp [Nat.choose_eq_zero_of_lt hgt, Nat.choose_eq_zero_of_lt (by omega : n < c)]

private lemma betaBinomJ_rec {r n : ℕ} (hr : 1 ≤ r) :
    ((r + n + 1 : ℕ) : ℚ) * betaBinomJ r (n + 1) =
      (2 : ℚ) ^ (n + 1) + ((n + 1 : ℕ) : ℚ) * betaBinomJ r n := by
  rw [betaBinomJ, Finset.mul_sum]
  have hterm : ∀ c ∈ Finset.range (n + 2),
      ((r + n + 1 : ℕ) : ℚ) * (((n + 1).choose c : ℚ) / ((r + c : ℕ) : ℚ)) =
        ((n + 1).choose c : ℚ) +
          ((n + 1 : ℕ) : ℚ) * ((n.choose c : ℚ) / ((r + c : ℕ) : ℚ)) := by
    intro c hc
    have hc' := Finset.mem_range.mp hc
    have hden : ((r + c : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul := congrArg (Nat.cast (R := ℚ)) (choose_succ_mul_sub n c)
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_mul] at hmul
    push_cast at hmul ⊢; field_simp; linear_combination hmul
  have hpow2 : ∑ c ∈ Finset.range (n + 2), ((n + 1).choose c : ℚ) = (2 : ℚ) ^ (n + 1) := by
    exact_mod_cast Nat.sum_range_choose (n + 1)
  have htail : ∑ c ∈ Finset.range (n + 2), (n.choose c : ℚ) / ((r + c : ℕ) : ℚ) =
      betaBinomJ r n := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),
      Nat.cast_zero, zero_div, add_zero]; rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hpow2, htail]

private lemma betaBinomB_zero {r : ℕ} (hr : 1 ≤ r) : betaBinomB r 0 = 1 := by
  rw [betaBinomB, betaBinomJ, Finset.sum_range_one]
  simp only [add_zero, Nat.factorial_zero, Nat.cast_one, mul_one, Nat.choose_self]
  have h2 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [cast_factorial_eq_mul_pred hr]; field_simp

private lemma betaBinomB_succ {r n : ℕ} (hr : 1 ≤ r) :
    betaBinomB r (n + 1) =
      betaBinomB r n + ((r + n).choose (n + 1) : ℚ) * (2 : ℚ) ^ (n + 1) := by
  have hrec := betaBinomJ_rec (n := n) hr
  have hfac1 : ((r + (n + 1))! : ℚ) = ((r + n + 1 : ℕ) : ℚ) * ((r + n)! : ℚ) := by
    simpa [show r + (n + 1) - 1 = r + n by omega, show r + (n + 1) = r + n + 1 by omega] using
      cast_factorial_eq_mul_pred (by omega : 1 ≤ r + (n + 1))
  have hfac2 : ((n + 1)! : ℚ) = ((n + 1 : ℕ) : ℚ) * (n ! : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; rfl
  have hch : ((r + n).choose (n + 1) : ℚ) =
      ((r + n)! : ℚ) / (((n + 1)! : ℚ) * ((r - 1)! : ℚ)) := by
    rw [cast_choose_eq_div (by omega : n + 1 ≤ r + n), show r + n - (n + 1) = r - 1 by omega]
  have d3 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have d4 : ((r + n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [betaBinomB, betaBinomB, hfac1, hch, hfac2]; field_simp; rw [hrec]; ring

private lemma coeff_succ_two_mul_X_mul (p : ℚ⟦X⟧) (n : ℕ) :
    coeff (n + 1) (2 * X * p) = 2 * coeff n p := by
  rw [← map_ofNat C 2, mul_assoc, coeff_C_mul, coeff_succ_X_mul]

private lemma inv_one_sub_two_X_pow_eq (r : ℕ) (hr : 1 ≤ r) :
    (invOfUnit (1 - 2 * X : ℚ⟦X⟧) 1) ^ r =
      PowerSeries.mk fun m ↦ ((r + m - 1).choose m : ℚ) * (2 : ℚ) ^ m := by
  let v := invOfUnit (1 - 2 * X : ℚ⟦X⟧) 1
  have hv : (1 - 2 * X : ℚ⟦X⟧) * v = 1 := mul_invOfUnit _ 1 (by simp)
  have hu : IsUnit (1 - 2 * X : ℚ⟦X⟧) := isUnit_iff_constantCoeff.mpr (by simp)
  induction r, hr using Nat.le_induction with
  | base =>
    rw [pow_one]; refine hu.mul_left_cancel ?_; rw [hv]
    ext (_ | n)
    · simp
    · rw [sub_mul, map_sub, one_mul, coeff_succ_two_mul_X_mul, coeff_mk, coeff_mk, coeff_one,
        ite_eq_right (Nat.succ_ne_zero n)]
      simp [Nat.choose_self]; ring
  | succ r hr ih =>
    let V' : ℚ⟦X⟧ := PowerSeries.mk fun m ↦ ((r + 1 + m - 1).choose m : ℚ) * (2 : ℚ) ^ m
    have hmul : (1 - 2 * X : ℚ⟦X⟧) * V' = v ^ r := by
      rw [ih]; ext (_ | n)
      · simp [V']
      · rw [sub_mul, map_sub, one_mul, coeff_succ_two_mul_X_mul, coeff_mk, coeff_mk, coeff_mk]
        have hch := congrArg (Nat.cast (R := ℚ)) (Nat.choose_succ_succ (r + n) n)
        push_cast at hch
        rw [show r + 1 + (n + 1) - 1 = r + n + 1 by omega, show r + 1 + n - 1 = r + n by omega,
          show r + (n + 1) - 1 = r + n by omega, hch]; ring
    calc v ^ (r + 1) = v * v ^ r := pow_succ' v r
      _ = v * ((1 - 2 * X : ℚ⟦X⟧) * V') := by rw [hmul]
      _ = V' := by rw [← mul_assoc, mul_comm v, hv, one_mul]

private lemma betaBinomB_eq_coeff_uv {r m : ℕ} (hr : 1 ≤ r) :
    betaBinomB r m =
      coeff m (invOfUnit (1 - X : ℚ⟦X⟧) 1 * (invOfUnit (1 - 2 * X : ℚ⟦X⟧) 1) ^ r) := by
  let u := invOfUnit (1 - X : ℚ⟦X⟧) 1
  let v := invOfUnit (1 - 2 * X : ℚ⟦X⟧) 1
  let G : ℚ⟦X⟧ := PowerSeries.mk (betaBinomB r)
  have hu : (1 - X : ℚ⟦X⟧) * u = 1 := mul_invOfUnit _ 1 (by simp)
  have hG_mul : (1 - X : ℚ⟦X⟧) * G = v ^ r := by
    rw [inv_one_sub_two_X_pow_eq r hr]
    ext (_ | n)
    · simp [G, betaBinomB_zero hr]
    · have hsub : coeff (n + 1) ((1 - X : ℚ⟦X⟧) * G) = coeff (n + 1) G - coeff n G := by
        rw [sub_mul, map_sub, one_mul, coeff_succ_X_mul]
      rw [hsub, coeff_mk, coeff_mk, coeff_mk, betaBinomB_succ hr,
        show r + (n + 1) - 1 = r + n by omega]; ring
  have hG : G = u * v ^ r := by
    calc G = (u * (1 - X : ℚ⟦X⟧)) * G := by rw [mul_comm u, hu, one_mul]
      _ = u * v ^ r := by rw [mul_assoc, hG_mul]
  rw [← hG, coeff_mk]

private noncomputable def thetaOp (f : ℚ⟦X⟧) : ℚ⟦X⟧ := X * d⁄dX f

private lemma coeff_thetaOp (f : ℚ⟦X⟧) (m : ℕ) :
    coeff m (thetaOp f) = (m : ℚ) * coeff m f := by
  cases m with
  | zero => simp [thetaOp]
  | succ n => rw [thetaOp, coeff_succ_X_mul, coeff_derivative]; push_cast; ring

private lemma thetaOp_add (f g : ℚ⟦X⟧) : thetaOp (f + g) = thetaOp f + thetaOp g := by
  simp [thetaOp, mul_add]

private lemma thetaOp_natCast_mul (n : ℕ) (f : ℚ⟦X⟧) :
    thetaOp ((n : ℚ⟦X⟧) * f) = (n : ℚ⟦X⟧) * thetaOp f := by
  rw [← map_natCast C n]; dsimp [thetaOp]; rw [derivative_C_mul_series]; ring

private lemma thetaOp_mul (f g : ℚ⟦X⟧) :
    thetaOp (f * g) = f * thetaOp g + thetaOp f * g := by
  dsimp [thetaOp]; rw [derivative_mul_series]; ring

private lemma thetaOp_u :
    thetaOp (invOfUnit (1 - X : ℚ⟦X⟧) 1) =
      invOfUnit (1 - X : ℚ⟦X⟧) 1 * (invOfUnit (1 - X : ℚ⟦X⟧) 1 - 1) := by
  let u := invOfUnit (1 - X : ℚ⟦X⟧) 1
  have hu : (1 - X : ℚ⟦X⟧) * u = 1 := mul_invOfUnit _ 1 (by simp)
  have hd := congrArg d⁄dX hu
  rw [derivative_mul_series, map_sub, derivative_one, derivative_X, zero_sub] at hd
  have h1 : (1 - X : ℚ⟦X⟧) * thetaOp u = X * u := by dsimp [thetaOp]; linear_combination X * hd
  have h2 : u - 1 = X * u := by linear_combination hu
  calc thetaOp u = u * ((1 - X : ℚ⟦X⟧) * thetaOp u) := by
        rw [← mul_assoc, mul_comm u, hu, one_mul]
    _ = u * (u - 1) := by rw [h1, ← h2]

private lemma thetaOp_v :
    thetaOp (invOfUnit (1 - 2 * X : ℚ⟦X⟧) 1) =
      invOfUnit (1 - 2 * X : ℚ⟦X⟧) 1 * (invOfUnit (1 - 2 * X : ℚ⟦X⟧) 1 - 1) := by
  let v := invOfUnit (1 - 2 * X : ℚ⟦X⟧) 1
  have hv : (1 - 2 * X : ℚ⟦X⟧) * v = 1 := mul_invOfUnit _ 1 (by simp)
  have hd2 : d⁄dX (2 * X : ℚ⟦X⟧) = 2 := by
    rw [← map_ofNat C 2, derivative_C_mul_series, derivative_X, mul_one, map_ofNat]
  have hd := congrArg d⁄dX hv
  rw [derivative_mul_series, map_sub, derivative_one, zero_sub, hd2] at hd
  have h1 : (1 - 2 * X : ℚ⟦X⟧) * thetaOp v = 2 * X * v := by
    dsimp [thetaOp]; linear_combination X * hd
  have h2 : v - 1 = 2 * X * v := by linear_combination hv
  calc thetaOp v = v * ((1 - 2 * X : ℚ⟦X⟧) * thetaOp v) := by
        rw [← mul_assoc, mul_comm v, hv, one_mul]
    _ = v * (v - 1) := by rw [h1, ← h2]

private lemma thetaOp_v_pow (r : ℕ) :
    thetaOp ((invOfUnit (1 - 2 * X : ℚ⟦X⟧) 1) ^ r) =
      (r : ℚ⟦X⟧) * (invOfUnit (1 - 2 * X : ℚ⟦X⟧) 1) ^ r *
        (invOfUnit (1 - 2 * X : ℚ⟦X⟧) 1 - 1) := by
  induction r with
  | zero => simp [thetaOp]
  | succ r ih => rw [pow_succ, thetaOp_mul, ih, thetaOp_v]; push_cast; ring

private lemma two_mul_v_sub_u :
    2 * invOfUnit (1 - 2 * X : ℚ⟦X⟧) 1 - invOfUnit (1 - X : ℚ⟦X⟧) 1 =
      invOfUnit (1 - X : ℚ⟦X⟧) 1 * invOfUnit (1 - 2 * X : ℚ⟦X⟧) 1 := by
  let u := invOfUnit (1 - X : ℚ⟦X⟧) 1
  let v := invOfUnit (1 - 2 * X : ℚ⟦X⟧) 1
  have hu : (1 - X : ℚ⟦X⟧) * u = 1 := mul_invOfUnit _ 1 (by simp)
  have hv : (1 - 2 * X : ℚ⟦X⟧) * v = 1 := mul_invOfUnit _ 1 (by simp)
  have hu1 : IsUnit (1 - X : ℚ⟦X⟧) := isUnit_iff_constantCoeff.mpr (by simp)
  have hv1 : IsUnit (1 - 2 * X : ℚ⟦X⟧) := isUnit_iff_constantCoeff.mpr (by simp)
  refine hv1.mul_left_cancel (hu1.mul_left_cancel ?_)
  calc (1 - X : ℚ⟦X⟧) * ((1 - 2 * X : ℚ⟦X⟧) * (2 * v - u))
      = 2 * (1 - X) * ((1 - 2 * X) * v) - (1 - 2 * X) * ((1 - X) * u) := by ring
    _ = ((1 - X : ℚ⟦X⟧) * u) * ((1 - 2 * X : ℚ⟦X⟧) * v) := by rw [hu, hv]; ring
    _ = (1 - X : ℚ⟦X⟧) * ((1 - 2 * X : ℚ⟦X⟧) * (u * v)) := by ring

private lemma diff_op_uv {b k : ℕ} (hb : 2 ≤ b) :
    ((2 * b + k - 1 : ℕ) : ℚ) * ((b + k + 1 : ℕ) : ℚ) * betaBinomB (b - 1) (k + 1) -
        ((b - 1 : ℕ) : ℚ) * ((2 * b + k + 1 : ℕ) : ℚ) * betaBinomB b (k + 1) =
      2 * coeff k (invOfUnit ((1 - 2 * X : ℚ⟦X⟧) ^ (b - 1) * (1 - X) ^ 3) 1) := by
  let u := invOfUnit (1 - X : ℚ⟦X⟧) 1
  let v := invOfUnit (1 - 2 * X : ℚ⟦X⟧) 1
  have hu : (1 - X : ℚ⟦X⟧) * u = 1 := mul_invOfUnit _ 1 (by simp)
  have hv : (1 - 2 * X : ℚ⟦X⟧) * v = 1 := mul_invOfUnit _ 1 (by simp)
  have hux : u - 1 = X * u := by linear_combination hu
  have hu_sub : u * (u - 1) = X * u ^ 2 := by rw [hux]; ring
  have huv : u * v = 2 * v - u := two_mul_v_sub_u.symm
  let G1 := u * v ^ (b - 1)
  let G2 := u * v ^ b
  have hb1 : (b : ℚ⟦X⟧) = ((b - 1 : ℕ) : ℚ⟦X⟧) + 1 := by
    rw [show b = (b - 1) + 1 by omega]; push_cast; rfl
  have hvpow' : v ^ b = v ^ (b - 1) * v := by rw [← pow_succ, show b - 1 + 1 = b by omega]
  have hP : thetaOp G1 + (b : ℚ⟦X⟧) * G1 = u ^ 2 * v ^ (b - 1) + ((b - 1 : ℕ) : ℚ⟦X⟧) * G2 := by
    dsimp [G1, G2]; rw [thetaOp_mul, thetaOp_u, thetaOp_v_pow, hb1, hvpow']; ring
  have h2b : ((2 * b - 2 : ℕ) : ℚ⟦X⟧) + 2 = ((2 * b : ℕ) : ℚ⟦X⟧) := by
    rw [show 2 * b = (2 * b - 2) + 2 by omega]; push_cast; rfl
  have hb_rel : ((2 * b - 2 : ℕ) : ℚ⟦X⟧) = 2 * ((b - 1 : ℕ) : ℚ⟦X⟧) := by
    rw [show 2 * b - 2 = 2 * (b - 1) by omega]; push_cast; rfl
  have htu2 : thetaOp (u ^ 2 * v ^ (b - 1)) =
      u ^ 2 * v ^ (b - 1) * (2 * (u - 1) + ((b - 1 : ℕ) : ℚ⟦X⟧) * (v - 1)) := by
    rw [thetaOp_mul, sq, thetaOp_mul, thetaOp_u, thetaOp_v_pow]; ring
  have hvpow : G2 = u * v ^ (b - 1) * v := by dsimp [G2]; rw [hvpow']; ring
  have hdiff_series :
      thetaOp (thetaOp G1 + (b : ℚ⟦X⟧) * G1) +
          ((2 * b - 2 : ℕ) : ℚ⟦X⟧) * (thetaOp G1 + (b : ℚ⟦X⟧) * G1) -
          ((b - 1 : ℕ) : ℚ⟦X⟧) * (thetaOp G2 + ((2 * b : ℕ) : ℚ⟦X⟧) * G2) =
        2 * X * u ^ 3 * v ^ (b - 1) := by
    rw [hP, thetaOp_add, thetaOp_natCast_mul]
    calc (thetaOp (u ^ 2 * v ^ (b - 1)) + ((b - 1 : ℕ) : ℚ⟦X⟧) * thetaOp G2) +
          ((2 * b - 2 : ℕ) : ℚ⟦X⟧) * (u ^ 2 * v ^ (b - 1) + ((b - 1 : ℕ) : ℚ⟦X⟧) * G2) -
          ((b - 1 : ℕ) : ℚ⟦X⟧) * (thetaOp G2 + ((2 * b : ℕ) : ℚ⟦X⟧) * G2)
        = thetaOp (u ^ 2 * v ^ (b - 1)) + ((2 * b - 2 : ℕ) : ℚ⟦X⟧) * (u ^ 2 * v ^ (b - 1)) -
            2 * ((b - 1 : ℕ) : ℚ⟦X⟧) * G2 := by rw [← h2b]; ring
      _ = v ^ (b - 1) * (2 * u * (u * (u - 1)) +
            ((b - 1 : ℕ) : ℚ⟦X⟧) * u * (u * v - 2 * v + u)) := by rw [htu2, hvpow, hb_rel]; ring
      _ = 2 * X * u ^ 3 * v ^ (b - 1) := by rw [hu_sub, huv]; ring
  have hinv_eq :
      u ^ 3 * v ^ (b - 1) = invOfUnit ((1 - 2 * X : ℚ⟦X⟧) ^ (b - 1) * (1 - X) ^ 3) 1 := by
    have hu_den : IsUnit ((1 - 2 * X : ℚ⟦X⟧) ^ (b - 1) * (1 - X) ^ 3) :=
      isUnit_iff_constantCoeff.mpr (by simp)
    refine hu_den.mul_left_cancel ?_
    rw [mul_invOfUnit _ 1 (by simp)]
    calc (1 - 2 * X : ℚ⟦X⟧) ^ (b - 1) * (1 - X) ^ 3 * (u ^ 3 * v ^ (b - 1))
        = ((1 - X : ℚ⟦X⟧) * u) ^ 3 * ((1 - 2 * X : ℚ⟦X⟧) * v) ^ (b - 1) := by
          rw [mul_pow, mul_pow]; ring
      _ = 1 := by rw [hu, hv, one_pow, one_pow, mul_one]
  have hc := congrArg (coeff (k + 1)) hdiff_series
  have hlhs_c :
      coeff (k + 1) (thetaOp (thetaOp G1 + (b : ℚ⟦X⟧) * G1) +
          ((2 * b - 2 : ℕ) : ℚ⟦X⟧) * (thetaOp G1 + (b : ℚ⟦X⟧) * G1) -
          ((b - 1 : ℕ) : ℚ⟦X⟧) * (thetaOp G2 + ((2 * b : ℕ) : ℚ⟦X⟧) * G2)) =
        ((2 * b + k - 1 : ℕ) : ℚ) * ((b + k + 1 : ℕ) : ℚ) * betaBinomB (b - 1) (k + 1) -
          ((b - 1 : ℕ) : ℚ) * ((2 * b + k + 1 : ℕ) : ℚ) * betaBinomB b (k + 1) := by
    simp only [map_sub, map_add, ← map_natCast C, coeff_C_mul, coeff_thetaOp]
    rw [← betaBinomB_eq_coeff_uv (by omega), ← betaBinomB_eq_coeff_uv (by omega),
      Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  have hrhs_c : coeff (k + 1) (2 * X * u ^ 3 * v ^ (b - 1)) =
      2 * coeff k (invOfUnit ((1 - 2 * X : ℚ⟦X⟧) ^ (b - 1) * (1 - X) ^ 3) 1) := by
    rw [show 2 * X * u ^ 3 * v ^ (b - 1) = C 2 * (X * (u ^ 3 * v ^ (b - 1))) by
      rw [map_ofNat]; ring, coeff_C_mul, coeff_succ_X_mul, hinv_eq]
  rw [hlhs_c, hrhs_c] at hc; exact hc

/-- Equality between the Anderson–Chen–Tarasca sum `actSum b k` and `#SYT^{+k}(2 × b)` for all
`b ≥ 1` and `k ≥ 0`. -/
theorem actSum_eq_svSYTCount {b k : ℕ} (hb : 1 ≤ b) :
    actSum b k = (svSYTCount b k : ℚ) := by
  rcases eq_or_lt_of_le hb with rfl | hb2
  · rw [actSum_one, svSYTCount_one]; push_cast; rfl
  · have hsum_eq :
        ∑ c ∈ Finset.range (k / 2 + 1), ((2 * b + k).choose (b - 1) : ℚ) * actRatio b k c =
          ∑ c ∈ Finset.range (k / 2 + 1), ((2 * b + k : ℕ) : ℚ) * actSumTerm b k c :=
      Finset.sum_congr rfl fun c hc ↦
        actRatio_mul_choose hb2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc))
    have hmul : ((2 * b + k).choose (b - 1) : ℚ) *
        (2 * ∑ c ∈ Finset.range (k / 2 + 1), actRatio b k c) =
        2 * (((2 * b + k : ℕ) : ℚ) * actSum b k) := by
      rw [mul_left_comm, Finset.mul_sum, hsum_eq, ← Finset.mul_sum, actSum_def]; rfl
    rw [two_mul_sum_actRatio hb2, sum_actRatio_eq_betaBinomB hb2, diff_op_uv hb2] at hmul
    have hlag := mul_svSYTCount_eq_choose_mul_coeff b k hb
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (show 2 * b + k ≠ 0 by omega)) (by linarith)

/-- Repaired Corollary `\label{321PeaksCor}` (eq. (327)): the number of $321$-avoiding
permutations of $[2b + k - 1]$ with $b - 1$ inner peaks equals `actSum b k`. -/
theorem card_innerPeaks_321_eq_actSum {b k : ℕ} (hb : 1 ≤ b) :
    (innerPeakCount321 (2 * b + k - 1) (b - 1) : ℚ) = actSum b k := by
  rw [actSum_eq_svSYTCount hb, svSYTCount_def,
    card_setValuedSYT_twoRowRect_eq_card_innerPeaks hb rfl, innerPeakCount321_def]

/-- Upper bound on inner peaks of $321$-avoiding permutations via `alphaEquiv`:
`2 * ((innerPeaks π.1).card + 1) ≤ N + 1` for `N ≥ 1`. -/
theorem two_mul_card_innerPeaks_add_two_le {N : ℕ} (hN : 1 ≤ N)
    (π : {π : Equiv.Perm (Fin N) // Is321Avoiding π}) :
    2 * ((innerPeaks π.1).card + 1) ≤ N + 1 := by
  let π' := revCompAvoids321Equiv N π
  let T := (alphaEquiv (N + 1) (by omega)).symm π'
  have hcard : (innerPeaks π.1).card = T.numCols - 1 := by
    have h1 : (innerPeaks π.1).card = (innerValleys π'.1).card := by
      rw [show π.1 = revCompPerm π'.1 by simp [π'], card_innerPeaks_revCompPerm]
    have h2 : (alphaEquiv (N + 1) (by omega) T).1 = π'.1 := by simp [T]
    rw [h1, ← h2, card_innerValleys_alphaEquiv]
  have h1 := T.one_le_numCols
  have h2 := T.two_mul_numCols_add_extraCount
  omega

/-- Erratum counterexample at `(b = 2, k = 1)` (`n = 2b + k = 5`): the unshifted eq. (327)
of `\label{321PeaksCor}` gives `innerPeakCount321 5 1 = 32 ≠ 10 = actSum 2 1`, whereas the
repaired count is `innerPeakCount321 4 1 = 10`. -/
theorem erratum_321PeaksCor_b2_k1 :
    innerPeakCount321 5 1 = 32 ∧ actSum 2 1 = 10 ∧
      (innerPeakCount321 5 1 : ℚ) ≠ actSum 2 1 ∧ innerPeakCount321 4 1 = 10 := by
  have h51 := card_innerPeaks_321_eq_actSum (b := 2) (k := 2) (by omega)
  have h41 := card_innerPeaks_321_eq_actSum (b := 2) (k := 1) (by omega)
  have h62 : Nat.choose 6 2 = 15 := by decide
  have h63 : Nat.choose 6 3 = 20 := by decide
  have h52 : Nat.choose 5 2 = 10 := by decide
  have ha22 : actSum 2 2 = 32 := by norm_num [actSum_def, Finset.sum_range_succ, h62, h63]
  have ha21 : actSum 2 1 = 10 := by norm_num [actSum_def, Finset.sum_range_succ, h52]
  have hi51 : innerPeakCount321 5 1 = 32 := by
    have : (innerPeakCount321 5 1 : ℚ) = 32 := h51.trans ha22; exact_mod_cast this
  have hi41 : innerPeakCount321 4 1 = 10 := by
    have : (innerPeakCount321 4 1 : ℚ) = 10 := h41.trans ha21; exact_mod_cast this
  exact ⟨hi51, ha21, by rw [hi51, ha21]; norm_num, hi41⟩

/-- Erratum counterexample at `(b = 1, k = 2)` (`n = 2b + k = 4`): the unshifted eq. (327)
of `\label{321PeaksCor}` gives `innerPeakCount321 4 2 = 0 ≠ 3 = actSum 1 2`, whereas the
repaired count is `innerPeakCount321 3 0 = 3`. -/
theorem erratum_321PeaksCor_b1_k2 :
    innerPeakCount321 4 2 = 0 ∧ actSum 1 2 = 3 ∧
      (innerPeakCount321 4 2 : ℚ) ≠ actSum 1 2 ∧ innerPeakCount321 3 0 = 3 := by
  have hi42 : innerPeakCount321 4 2 = 0 := by
    rw [innerPeakCount321_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro π hπ
    rw [Finset.mem_filter] at hπ
    have hle := two_mul_card_innerPeaks_add_two_le (N := 4) (by omega) π
    omega
  have h30 := card_innerPeaks_321_eq_actSum (b := 1) (k := 2) (by omega)
  have ha12 : actSum 1 2 = 3 := by norm_num [actSum_def, Finset.sum_range_succ]
  have hi30 : innerPeakCount321 3 0 = 3 := by
    have : (innerPeakCount321 3 0 : ℚ) = 3 := h30.trans ha12; exact_mod_cast this
  exact ⟨hi42, ha12, by rw [hi42, ha12]; norm_num, hi30⟩

end ACTFormula

end Papers.arxiv_2410_04860
