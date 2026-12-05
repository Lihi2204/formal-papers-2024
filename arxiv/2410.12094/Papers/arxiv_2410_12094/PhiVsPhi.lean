module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rostyslav Kozhan, Marcus Vaktnäs,
   "Angelesco and AT systems on the Unit Circle", arXiv:2410.12094,
   https://arxiv.org/abs/2410.12094. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12094.Defs

import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Analysis.Complex.Circle
import TauCeti.MeasureTheory.Group.Circle

/-!
# Polynomial `Φ` vs Laurent `φ` Normality

Relates polynomial Type II normality (`IsCapPhiNormal`) and Laurent Type II normality
(`IsPhiNormal`) on the unit circle `Circle` via weighted Laurent orthogonality.

## Main declarations

* Weighted Laurent orthogonality: `IsMonicPhiWithWeight`, `IsWeightedPhiNormal`.
* Polynomial-Laurent bridge: `monicPolyOfCoeff`, `capPhiWeight`,
  `monicPolyOfCoeff_eval_eq_halfPow_mul_monicPhiAnsatz`, `isTypeIICapPhi_monicPolyOfCoeff_iff`,
  `isCapPhiNormal_iff_weightedPhiNormal`, `capPhi_eval_eq_of_isWeightedPhiNormal`,
  `isCapPhiNormal_iff_isPhiNormal_of_single_index`, `isCapPhiNormal_iff_isPhiNormal_of_r_eq_one`.
* Source erratum witness: `remark_phi_vs_phi_sign_discrepancy`.

## Source correspondence

`main.tex` (Section 2):
* `\label{rem:Phi-vs-phi}`: `IsMonicPhiWithWeight`, `IsWeightedPhiNormal`, `capPhiWeight`,
  `isCapPhiNormal_iff_weightedPhiNormal`, `capPhi_eval_eq_of_isWeightedPhiNormal`,
  `isCapPhiNormal_iff_isPhiNormal_of_r_eq_one`.

## Formalization Notes

In `\label{rem:Phi-vs-phi}`, `main.tex` states the weight factor
relating polynomial `Φ`-normality (`IsCapPhiNormal`) to Laurent `φ`-normality as
`d\widehat{\mu}_j(z) = z^{(n_j - |\bm{n}|)/2} d\mu_j(z)` and claims that `Φ_{\bm{n}}(z)` for
`\bm{\mu}` coincides with `z^{|\bm{n}|/2} φ_{\bm{n}}(z)` for `\widehat{\bm{\mu}}`. Substituting
`P(z) = z^{|\bm{n}|/2} φ(z)` into `\int P(z) z^{-k} d\mu_j(z)` with `0 ≤ k < n_j` yields
`\int φ(z) z^{-(k - n_j/2)} z^{(|\bm{n}| - n_j)/2} d\mu_j(z)`, so the matching weight is
`z^{(|\bm{n}| - n_j)/2} d\mu_j(z)` (`capPhiWeight` in `isCapPhiNormal_iff_weightedPhiNormal`).
With the unflipped exponent `z^{(n_j - |\bm{n}|)/2}`, the coincidence fails even for `r = 2`,
`n = (1, 1)`, `\mu_0 = d\theta/(2\pi)`, and `\mu_1 = (1 + \tfrac{1}{2} \cos\theta) d\theta/(2\pi)`:
`Φ_{(1,1)}(z) = z^2`, whereas the `z^{-1/2}`-weighted Laurent solution gives
`z^{|\bm{n}|/2} φ_{(1,1)}(z) = z^2 - 1` (`remark_phi_vs_phi_sign_discrepancy`).
-/

@[expose] public section
noncomputable section

open Complex Finset MeasureTheory Polynomial
open scoped ComplexConjugate Matrix Real

namespace Papers.arxiv_2410_12094

/-- Weighted Type II `φ`-orthogonality with respect to complex weights `w : Fin r → ℂ → ℂ` on a
system of measures `μ : Fin r → Measure Circle`. -/
def IsMonicPhiWithWeight (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (w : Fin r → ℂ → ℂ)
    (n : Fin r → ℕ) (φ : ℂ → ℂ) : Prop :=
  (∃ c : Fin (multiIndexNorm n) → ℂ, φ = monicPhiAnsatz t₀ (multiIndexNorm n) c) ∧
    ∀ (j : Fin r) (s : Fin (n j)),
      ∫ z : Circle,
        φ (z : ℂ) * halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ)) * w j (z : ℂ) ∂(μ j) = 0

theorem isMonicPhiWithWeight_def (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    (w : Fin r → ℂ → ℂ) (n : Fin r → ℕ) (φ : ℂ → ℂ) :
    IsMonicPhiWithWeight t₀ μ w n φ ↔
      (∃ c : Fin (multiIndexNorm n) → ℂ, φ = monicPhiAnsatz t₀ (multiIndexNorm n) c) ∧
        ∀ (j : Fin r) (s : Fin (n j)),
          ∫ z : Circle,
            φ (z : ℂ) * halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ)) * w j (z : ℂ) ∂(μ j) = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isMonicPhiWithWeight_one_iff (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    (n : Fin r → ℕ) (φ : ℂ → ℂ) :
    IsMonicPhiWithWeight t₀ μ (fun _ _ ↦ 1) n φ ↔ IsMonicPhi t₀ μ n φ := by
  rw [isMonicPhiWithWeight_def, isMonicPhi_def]
  simp only [mul_one]

/-- Weighted `φ`-normality with respect to complex weights `w : Fin r → ℂ → ℂ`. -/
def IsWeightedPhiNormal (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (w : Fin r → ℂ → ℂ)
    (n : Fin r → ℕ) : Prop :=
  ∃! φ : ℂ → ℂ, IsMonicPhiWithWeight t₀ μ w n φ

theorem isWeightedPhiNormal_def (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    (w : Fin r → ℂ → ℂ) (n : Fin r → ℕ) :
    IsWeightedPhiNormal t₀ μ w n ↔ ∃! φ : ℂ → ℂ, IsMonicPhiWithWeight t₀ μ w n φ := Iff.rfl

@[simp, grind =]
theorem isWeightedPhiNormal_one_iff (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ) :
    IsWeightedPhiNormal t₀ μ (fun _ _ ↦ 1) n ↔ IsPhiNormal t₀ μ n := by
  rw [isWeightedPhiNormal_def, isPhiNormal_def]
  simp only [isMonicPhiWithWeight_one_iff]

/-- Monic polynomial `X ^ N + ∑ l : Fin N, C (c l) * X ^ l` associated to `c : Fin N → ℂ`. -/
def monicPolyOfCoeff {N : ℕ} (c : Fin N → ℂ) : ℂ[X] :=
  Polynomial.X ^ N + ∑ l : Fin N, Polynomial.C (c l) * Polynomial.X ^ (l : ℕ)

theorem monicPolyOfCoeff_def {N : ℕ} (c : Fin N → ℂ) :
    monicPolyOfCoeff c =
      Polynomial.X ^ N + ∑ l : Fin N, Polynomial.C (c l) * Polynomial.X ^ (l : ℕ) := rfl

@[simp, grind =]
theorem monicPolyOfCoeff_coeff_lt {N : ℕ} (c : Fin N → ℂ) (l : Fin N) :
    (monicPolyOfCoeff c).coeff (l : ℕ) = c l := by
  rw [monicPolyOfCoeff_def, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    ite_eq_right_iff.2 (fun h ↦ (l.isLt.ne h).elim), zero_add, Polynomial.finsetSum_coeff,
    Finset.sum_eq_single l]
  · simp
  · intro x _ hxl
    have hval : (x : ℕ) ≠ (l : ℕ) := fun h ↦ hxl (Fin.ext h)
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hval.symm]
  · intro hl
    exact (hl (Finset.mem_univ l)).elim

private lemma natDegree_sum_C_mul_X_pow_lt {N : ℕ} (hN : 0 < N) (c : Fin N → ℂ) :
    (∑ l : Fin N, Polynomial.C (c l) * Polynomial.X ^ (l : ℕ)).natDegree < N := by
  have hle :
      (∑ l : Fin N, Polynomial.C (c l) * Polynomial.X ^ (l : ℕ)).natDegree ≤ N - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun l _ ↦ ?_
    exact le_trans (Polynomial.natDegree_C_mul_X_pow_le (c l) (l : ℕ)) (Nat.le_pred_of_lt l.isLt)
  omega

/-- Every `monicPolyOfCoeff c` is monic. -/
theorem monicPolyOfCoeff_monic {N : ℕ} (c : Fin N → ℂ) : (monicPolyOfCoeff c).Monic := by
  by_cases hN : N = 0
  · subst hN
    simp [monicPolyOfCoeff_def]
  · rw [monicPolyOfCoeff_def, add_comm]
    refine (Polynomial.monic_X_pow N).add_of_right (Polynomial.degree_lt_degree ?_)
    simpa only [Polynomial.natDegree_X_pow] using
      natDegree_sum_C_mul_X_pow_lt (Nat.pos_of_ne_zero hN) c

/-- Every `monicPolyOfCoeff c` has `natDegree = N`. -/
theorem monicPolyOfCoeff_natDegree {N : ℕ} (c : Fin N → ℂ) :
    (monicPolyOfCoeff c).natDegree = N := by
  by_cases hN : N = 0
  · subst hN
    simp [monicPolyOfCoeff_def]
  · rw [monicPolyOfCoeff_def, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · simpa using natDegree_sum_C_mul_X_pow_lt (Nat.pos_of_ne_zero hN) c

/-- `monicPolyOfCoeff` is injective on `Fin N → ℂ`. -/
theorem monicPolyOfCoeff_injective (N : ℕ) :
    Function.Injective (monicPolyOfCoeff (N := N)) := by
  intro c₁ c₂ h
  funext l
  rw [← monicPolyOfCoeff_coeff_lt c₁ l, h, monicPolyOfCoeff_coeff_lt]

/-- A polynomial `P : ℂ[X]` is monic of degree `N` if and only if `P = monicPolyOfCoeff c` for
some `c : Fin N → ℂ`. -/
theorem exists_monicPolyOfCoeff_iff (N : ℕ) (P : ℂ[X]) :
    (P.Monic ∧ P.natDegree = N) ↔ ∃ c : Fin N → ℂ, P = monicPolyOfCoeff c := by
  constructor
  · rintro ⟨hmon, hdeg⟩
    refine ⟨fun l ↦ P.coeff (l : ℕ), ?_⟩
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    rw [hdeg, Finset.sum_range_succ, add_comm, ← Fin.sum_univ_eq_sum_range, monicPolyOfCoeff_def]
    have hlc : P.coeff N = 1 := hdeg ▸ hmon.leadingCoeff
    rw [hlc, map_one, one_mul]
  · rintro ⟨c, rfl⟩
    exact ⟨monicPolyOfCoeff_monic c, monicPolyOfCoeff_natDegree c⟩

/-- On `ℂ \ {0}`, evaluating `monicPolyOfCoeff c` equals `z^{N/2} * monicPhiAnsatz t₀ N c z`. -/
theorem monicPolyOfCoeff_eval_eq_halfPow_mul_monicPhiAnsatz (t₀ : ℝ) {N : ℕ} (c : Fin N → ℂ)
    {z : ℂ} (hz : z ≠ 0) :
    (monicPolyOfCoeff c).eval z = halfPow t₀ z (N : ℤ) * monicPhiAnsatz t₀ N c z := by
  rw [monicPolyOfCoeff_def, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_finsetSum, monicPhiAnsatz_def, halfSpanEval_def, mul_add, Finset.mul_sum]
  congr 1
  · rw [← halfPow_two_mul_natCast t₀ z N, ← halfPow_add hz]
    congr 1
    ring
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      ← halfPow_two_mul_natCast t₀ z (l : ℕ)]
    calc
      c l * halfPow t₀ z (2 * ((l : ℕ) : ℤ))
          = c l * halfPow t₀ z ((N : ℤ) + (-(N : ℤ) + 2 * (l : ℤ))) := by congr 2; ring
      _ = c l * (halfPow t₀ z (N : ℤ) * halfPow t₀ z (-(N : ℤ) + 2 * (l : ℤ))) := by
            rw [halfPow_add hz]
      _ = halfPow t₀ z (N : ℤ) * (c l * halfPow t₀ z (-(N : ℤ) + 2 * (l : ℤ))) := by ring

/-- Exact weight `z^{(|n| - n_j)/2}` relating `Φ`-normality to weighted `φ`-normality. -/
def capPhiWeight (t₀ : ℝ) {r : ℕ} (n : Fin r → ℕ) (j : Fin r) (z : ℂ) : ℂ :=
  halfPow t₀ z ((multiIndexNorm n : ℤ) - (n j : ℤ))

theorem capPhiWeight_def (t₀ : ℝ) {r : ℕ} (n : Fin r → ℕ) (j : Fin r) (z : ℂ) :
    capPhiWeight t₀ n j z = halfPow t₀ z ((multiIndexNorm n : ℤ) - (n j : ℤ)) := rfl

@[simp, grind =]
theorem capPhiWeight_apply (t₀ : ℝ) {r : ℕ} (n : Fin r → ℕ) (j : Fin r) (z : ℂ) :
    capPhiWeight t₀ n j z = halfPow t₀ z ((multiIndexNorm n : ℤ) - (n j : ℤ)) := rfl

/-- `monicPolyOfCoeff c` satisfies `IsTypeIICapPhi μ n` if and only if
`monicPhiAnsatz t₀ |n| c` satisfies `IsMonicPhiWithWeight t₀ μ (capPhiWeight t₀ n) n`. -/
theorem isTypeIICapPhi_monicPolyOfCoeff_iff (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    (n : Fin r → ℕ) (c : Fin (multiIndexNorm n) → ℂ) :
    IsTypeIICapPhi μ n (monicPolyOfCoeff c) ↔
      IsMonicPhiWithWeight t₀ μ (capPhiWeight t₀ n) n
        (monicPhiAnsatz t₀ (multiIndexNorm n) c) := by
  simp only [isTypeIICapPhi_def, isMonicPhiWithWeight_def, monicPolyOfCoeff_monic,
    monicPolyOfCoeff_natDegree, true_and]
  rw [and_iff_right ⟨c, rfl⟩]
  constructor
  · intro h j s
    convert h j (s : ℕ) s.isLt using 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    have hz : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
    dsimp only
    rw [monicPolyOfCoeff_eval_eq_halfPow_mul_monicPhiAnsatz t₀ c hz, capPhiWeight_apply,
      ← halfPow_two_mul t₀ (z : ℂ) (-(s : ℤ))]
    calc
      monicPhiAnsatz t₀ (multiIndexNorm n) c (z : ℂ) *
          halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ)) *
          halfPow t₀ (z : ℂ) ((multiIndexNorm n : ℤ) - (n j : ℤ))
          = monicPhiAnsatz t₀ (multiIndexNorm n) c (z : ℂ) *
              (halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ)) *
                halfPow t₀ (z : ℂ) ((multiIndexNorm n : ℤ) - (n j : ℤ))) := by ring
      _ = monicPhiAnsatz t₀ (multiIndexNorm n) c (z : ℂ) *
              (halfPow t₀ (z : ℂ) (multiIndexNorm n : ℤ) *
                halfPow t₀ (z : ℂ) (2 * -(s : ℤ))) := by
            rw [← halfPow_add_circle, ← halfPow_add_circle]
            congr 2; ring
      _ = halfPow t₀ (z : ℂ) (multiIndexNorm n : ℤ) *
              monicPhiAnsatz t₀ (multiIndexNorm n) c (z : ℂ) *
              halfPow t₀ (z : ℂ) (2 * -(s : ℤ)) := by ring
  · intro h j k hk
    convert h j ⟨k, hk⟩ using 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    have hz : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
    dsimp only
    rw [monicPolyOfCoeff_eval_eq_halfPow_mul_monicPhiAnsatz t₀ c hz, capPhiWeight_apply,
      ← halfPow_two_mul t₀ (z : ℂ) (-(k : ℤ))]
    calc
      halfPow t₀ (z : ℂ) (multiIndexNorm n : ℤ) *
          monicPhiAnsatz t₀ (multiIndexNorm n) c (z : ℂ) *
          halfPow t₀ (z : ℂ) (2 * -(k : ℤ))
          = monicPhiAnsatz t₀ (multiIndexNorm n) c (z : ℂ) *
              (halfPow t₀ (z : ℂ) (multiIndexNorm n : ℤ) *
                halfPow t₀ (z : ℂ) (2 * -(k : ℤ))) := by ring
      _ = monicPhiAnsatz t₀ (multiIndexNorm n) c (z : ℂ) *
              (halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 * (k : ℤ)) *
                halfPow t₀ (z : ℂ) ((multiIndexNorm n : ℤ) - (n j : ℤ))) := by
            rw [← halfPow_add_circle, ← halfPow_add_circle]
            congr 2; ring
      _ = monicPhiAnsatz t₀ (multiIndexNorm n) c (z : ℂ) *
              halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 * (k : ℤ)) *
              halfPow t₀ (z : ℂ) ((multiIndexNorm n : ℤ) - (n j : ℤ)) := by ring

/-- Equivalence between polynomial `Φ`-normality and weighted Laurent `φ`-normality with
weights `capPhiWeight t₀ n j z = z^{(|n| - n_j)/2}`. -/
theorem isCapPhiNormal_iff_weightedPhiNormal (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    (n : Fin r → ℕ) :
    IsCapPhiNormal μ n ↔ IsWeightedPhiNormal t₀ μ (capPhiWeight t₀ n) n := by
  constructor
  · rintro ⟨P, hP, huniq⟩
    obtain ⟨c, rfl⟩ := (exists_monicPolyOfCoeff_iff (multiIndexNorm n) P).1 ⟨hP.1, hP.2.1⟩
    refine ⟨monicPhiAnsatz t₀ (multiIndexNorm n) c,
      (isTypeIICapPhi_monicPolyOfCoeff_iff t₀ μ n c).1 hP, fun φ hφ ↦ ?_⟩
    obtain ⟨c', rfl⟩ := hφ.1
    have hP' := (isTypeIICapPhi_monicPolyOfCoeff_iff t₀ μ n c').2 hφ
    rw [monicPolyOfCoeff_injective (multiIndexNorm n) (huniq _ hP')]
  · rintro ⟨φ, hφ, huniq⟩
    obtain ⟨c, rfl⟩ := hφ.1
    refine ⟨monicPolyOfCoeff c, (isTypeIICapPhi_monicPolyOfCoeff_iff t₀ μ n c).2 hφ,
      fun P hP ↦ ?_⟩
    obtain ⟨c', rfl⟩ := (exists_monicPolyOfCoeff_iff (multiIndexNorm n) P).1 ⟨hP.1, hP.2.1⟩
    have hφ' := (isTypeIICapPhi_monicPolyOfCoeff_iff t₀ μ n c').1 hP
    rw [monicPhiAnsatz_injective t₀ (multiIndexNorm n) (huniq _ hφ')]

/-- When `P` satisfies `IsTypeIICapPhi μ n P` and `φ` is the unique witness of
`IsWeightedPhiNormal t₀ μ (capPhiWeight t₀ n) n`, then `P(z) = z^{|n|/2} φ(z)` for every
`z ≠ 0`. -/
theorem capPhi_eval_eq_of_isWeightedPhiNormal (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    {n : Fin r → ℕ} {P : ℂ[X]} {φ : ℂ → ℂ} (hP : IsTypeIICapPhi μ n P)
    (huniq : ∀ φ' : ℂ → ℂ, IsMonicPhiWithWeight t₀ μ (capPhiWeight t₀ n) n φ' → φ' = φ)
    {z : ℂ} (hz : z ≠ 0) :
    P.eval z = halfPow t₀ z (multiIndexNorm n : ℤ) * φ z := by
  obtain ⟨c, rfl⟩ := (exists_monicPolyOfCoeff_iff (multiIndexNorm n) P).1 ⟨hP.1, hP.2.1⟩
  have hPφ := (isTypeIICapPhi_monicPolyOfCoeff_iff t₀ μ n c).1 hP
  rw [← huniq _ hPφ]
  exact monicPolyOfCoeff_eval_eq_halfPow_mul_monicPhiAnsatz t₀ c hz

/-- When `n` is concentrated on at most one index (in particular whenever `r = 1`), `Φ`-normality
and `φ`-normality coincide. -/
theorem isCapPhiNormal_iff_isPhiNormal_of_single_index (t₀ : ℝ) {r : ℕ}
    (μ : Fin r → Measure Circle) {n : Fin r → ℕ}
    (hsingle : ∀ j : Fin r, n j = 0 ∨ n j = multiIndexNorm n) :
    IsCapPhiNormal μ n ↔ IsPhiNormal t₀ μ n := by
  rw [isCapPhiNormal_iff_weightedPhiNormal t₀ μ n, isWeightedPhiNormal_def, isPhiNormal_def]
  have heq : ∀ φ : ℂ → ℂ,
      IsMonicPhiWithWeight t₀ μ (capPhiWeight t₀ n) n φ ↔ IsMonicPhi t₀ μ n φ := by
    intro φ
    rw [isMonicPhiWithWeight_def, isMonicPhi_def]
    refine and_congr_right fun _ ↦ forall₂_congr fun j s ↦ ?_
    rcases hsingle j with hj0 | hjn
    · exact Fin.elim0 (hj0 ▸ s)
    · simp [capPhiWeight_apply, hjn]
  simp_rw [heq]

/-- For a single measure (`r = 1`), `Φ`-normality and `φ`-normality coincide. -/
theorem isCapPhiNormal_iff_isPhiNormal_of_r_eq_one (t₀ : ℝ) {r : ℕ} (hr : r = 1)
    (μ : Fin r → Measure Circle) (n : Fin r → ℕ) :
    IsCapPhiNormal μ n ↔ IsPhiNormal t₀ μ n := by
  subst hr
  refine isCapPhiNormal_iff_isPhiNormal_of_single_index t₀ μ fun j ↦ Or.inr ?_
  rw [Fin.eq_zero j, multiIndexNorm_def, Fin.sum_univ_one]

private def haarDensityFun : ℂ → ℝ := fun _ ↦ 1

private def cosineDensityFun : ℂ → ℝ := fun z ↦ 1 + (1 / 2 : ℝ) * z.re

private lemma circleIntegrable_haarDensity : CircleIntegrable haarDensityFun 0 1 :=
  continuous_const.continuousOn.circleIntegrable (by norm_num)

private lemma circleIntegrable_cosineDensity : CircleIntegrable cosineDensityFun 0 1 :=
  (continuous_const.add (continuous_const.mul Complex.continuous_re)).continuousOn.circleIntegrable
    (by norm_num)

private lemma integral_haar_circle_zpow (k : ℤ) :
    ∫ z : Circle, (z : ℂ) ^ k ∂(TauCeti.circleDensityMeasure haarDensityFun) =
      if k = 0 then 1 else 0 := by
  have hint := TauCeti.integral_circleDensityMeasure (E := ℂ)
    circleIntegrable_haarDensity.1.aestronglyMeasurable
    (fun _ _ ↦ by norm_num [haarDensityFun]) (fun ζ : ℂ ↦ ζ ^ k)
  change (∫ z : Circle, (fun ζ : ℂ ↦ ζ ^ k) z ∂TauCeti.circleDensityMeasure haarDensityFun) = _
  rw [hint]
  have hcongr :
      Set.EqOn (fun ζ : ℂ ↦ haarDensityFun ζ • ζ ^ k) (fun ζ : ℂ ↦ ζ ^ k)
        (Metric.sphere (0 : ℂ) |1|) := fun ζ _ ↦ by simp [haarDensityFun]
  rw [Real.circleAverage_congr_sphere hcongr]
  simpa using (TauCeti.circleAverage_sub_zpow (c := 0) (R := 1) k)

private lemma integral_cosine_circle_zpow (k : ℤ) :
    ∫ z : Circle, (z : ℂ) ^ k ∂(TauCeti.circleDensityMeasure cosineDensityFun) =
      (if k = 0 then 1 else 0) +
        (1 / 4 : ℂ) * (if k + 1 = 0 then 1 else 0) +
        (1 / 4 : ℂ) * (if k - 1 = 0 then 1 else 0) := by
  have hnonneg : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 ≤ cosineDensityFun z := by
    intro z hz
    have hnorm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    have hre : -1 ≤ z.re := by linarith [neg_le_of_abs_le (hnorm ▸ Complex.abs_re_le_norm z)]
    dsimp only [cosineDensityFun]; linarith
  have hint := TauCeti.integral_circleDensityMeasure (E := ℂ)
    circleIntegrable_cosineDensity.1.aestronglyMeasurable hnonneg (fun ζ : ℂ ↦ ζ ^ k)
  change (∫ z : Circle, (fun ζ : ℂ ↦ ζ ^ k) z ∂TauCeti.circleDensityMeasure cosineDensityFun) = _
  rw [hint]
  have hcongr :
      Set.EqOn (fun ζ : ℂ ↦ cosineDensityFun ζ • ζ ^ k)
        (fun ζ : ℂ ↦ ζ ^ k + (1 / 4 : ℂ) * ζ ^ (k + 1) + (1 / 4 : ℂ) * ζ ^ (k - 1))
        (Metric.sphere (0 : ℂ) |1|) := by
    intro ζ hζ
    have hnorm : ‖ζ‖ = 1 := by simpa using mem_sphere_zero_iff_norm.1 hζ
    have hne : ζ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm
    have hinv : ζ⁻¹ = starRingEnd ℂ ζ :=
      inv_eq_of_mul_eq_one_right (by rw [Complex.mul_conj', hnorm]; norm_num)
    have hre_c : (ζ.re : ℂ) = (ζ + ζ⁻¹) / 2 := by
      apply eq_div_of_mul_eq two_ne_zero
      rw [mul_comm, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, hinv, Complex.add_conj]
    simp only [cosineDensityFun, Complex.real_smul, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
    rw [hre_c, zpow_add₀ hne, zpow_sub₀ hne, zpow_one]; ring
  rw [Real.circleAverage_congr_sphere hcongr]
  have ci0 : CircleIntegrable (fun ζ : ℂ ↦ ζ ^ k) 0 1 := by
    simpa using (circleIntegrable_const (1 : ℂ) 0 1).sub_zpow_smul (w := 0) k (by simp)
  have ci1 : CircleIntegrable (fun ζ : ℂ ↦ (1 / 4 : ℂ) * ζ ^ (k + 1)) 0 1 := by
    simpa [smul_eq_mul, mul_comm] using
      (circleIntegrable_const (1 / 4 : ℂ) 0 1).sub_zpow_smul (w := 0) (k + 1) (by simp)
  have ci2 : CircleIntegrable (fun ζ : ℂ ↦ (1 / 4 : ℂ) * ζ ^ (k - 1)) 0 1 := by
    simpa [smul_eq_mul, mul_comm] using
      (circleIntegrable_const (1 / 4 : ℂ) 0 1).sub_zpow_smul (w := 0) (k - 1) (by simp)
  change Real.circleAverage
      ((fun ζ : ℂ ↦ ζ ^ k) + (fun ζ : ℂ ↦ (1 / 4 : ℂ) * ζ ^ (k + 1)) +
        (fun ζ : ℂ ↦ (1 / 4 : ℂ) * ζ ^ (k - 1))) 0 1 = _
  rw [Real.circleAverage_add (ci0.add ci1) ci2, Real.circleAverage_add ci0 ci1]
  have hs1 : Real.circleAverage (fun ζ : ℂ ↦ (1 / 4 : ℂ) * ζ ^ (k + 1)) 0 1 =
      (1 / 4 : ℂ) * Real.circleAverage (fun ζ : ℂ ↦ ζ ^ (k + 1)) 0 1 := by
    simpa [Pi.smul_def, smul_eq_mul] using
      Real.circleAverage_smul (a := (1 / 4 : ℂ)) (f := fun ζ : ℂ ↦ ζ ^ (k + 1)) (c := 0) (R := 1)
  have hs2 : Real.circleAverage (fun ζ : ℂ ↦ (1 / 4 : ℂ) * ζ ^ (k - 1)) 0 1 =
      (1 / 4 : ℂ) * Real.circleAverage (fun ζ : ℂ ↦ ζ ^ (k - 1)) 0 1 := by
    simpa [Pi.smul_def, smul_eq_mul] using
      Real.circleAverage_smul (a := (1 / 4 : ℂ)) (f := fun ζ : ℂ ↦ ζ ^ (k - 1)) (c := 0) (R := 1)
  rw [hs1, hs2]
  simpa using congrArg₂ (· + ·)
    (congrArg₂ (· + ·)
      (TauCeti.circleAverage_sub_zpow (c := 0) (R := 1) k)
      (congrArg ((1 / 4 : ℂ) * ·) (TauCeti.circleAverage_sub_zpow (c := 0) (R := 1) (k + 1))))
    (congrArg ((1 / 4 : ℂ) * ·) (TauCeti.circleAverage_sub_zpow (c := 0) (R := 1) (k - 1)))

private lemma integral_circle_three_terms (μ : Measure Circle) [IsProbabilityMeasure μ]
    (k₁ k₂ : ℤ) (a b c : ℂ) :
    ∫ z : Circle, (a * (z : ℂ) ^ k₁ + b * (z : ℂ) ^ k₂ + c) ∂μ =
      a * (∫ z : Circle, (z : ℂ) ^ k₁ ∂μ) + b * (∫ z : Circle, (z : ℂ) ^ k₂ ∂μ) + c := by
  have hi1 : Integrable (fun z : Circle ↦ (z : ℂ) ^ k₁) μ := by
    simpa [halfPow_two_mul] using integrable_halfPow_circle 0 μ (2 * k₁)
  have hi2 : Integrable (fun z : Circle ↦ (z : ℂ) ^ k₂) μ := by
    simpa [halfPow_two_mul] using integrable_halfPow_circle 0 μ (2 * k₂)
  have h12 : Integrable (fun z : Circle ↦ a * (z : ℂ) ^ k₁ + b * (z : ℂ) ^ k₂) μ :=
    (hi1.const_mul a).add (hi2.const_mul b)
  rw [integral_add (f := fun z : Circle ↦ a * (z : ℂ) ^ k₁ + b * (z : ℂ) ^ k₂)
      (g := fun _ : Circle ↦ c) h12 (integrable_const c),
    integral_add (f := fun z : Circle ↦ a * (z : ℂ) ^ k₁)
      (g := fun z : Circle ↦ b * (z : ℂ) ^ k₂) (hi1.const_mul a) (hi2.const_mul b),
    integral_const_mul, integral_const_mul, integral_const]
  simp [Measure.real_def, IsProbabilityMeasure.measure_univ]

/-- Counterexample showing that the unflipped sign `z^{(n_j - |n|)/2}` in the polynomial-vs-Laurent
weight relation fails the claimed identity `Φ_n(z) = z^{|n|/2} φ_n(z)` on a genuine pair of
probability measures `(μ_0, μ_1)` on `Circle` with `n = (1, 1)`. -/
theorem remark_phi_vs_phi_sign_discrepancy :
    ∃ (μ : Fin 2 → Measure Circle) (_ : ∀ j, IsProbabilityMeasure (μ j))
      (P : ℂ[X]) (φ : ℂ → ℂ),
      μ 0 ≠ μ 1 ∧ IsCapPhiNormal μ ![1, 1] ∧ IsTypeIICapPhi μ ![1, 1] P ∧
      IsWeightedPhiNormal 0 μ
        (fun j z ↦ halfPow 0 z (((![1, 1] : Fin 2 → ℕ) j : ℤ) -
          (multiIndexNorm (![1, 1] : Fin 2 → ℕ) : ℤ))) ![1, 1] ∧
      IsMonicPhiWithWeight 0 μ
        (fun j z ↦ halfPow 0 z (((![1, 1] : Fin 2 → ℕ) j : ℤ) -
          (multiIndexNorm (![1, 1] : Fin 2 → ℕ) : ℤ))) ![1, 1] φ ∧
      P.eval (1 : ℂ) ≠ halfPow 0 (1 : ℂ) (multiIndexNorm (![1, 1] : Fin 2 → ℕ) : ℤ) * φ 1 := by
  let μ0 : Measure Circle := TauCeti.circleDensityMeasure haarDensityFun
  let μ1 : Measure Circle := TauCeti.circleDensityMeasure cosineDensityFun
  let μ : Fin 2 → Measure Circle := ![μ0, μ1]
  have hfin0 : IsFiniteMeasure μ0 :=
    TauCeti.isFiniteMeasure_circleDensityMeasure circleIntegrable_haarDensity
  have hfin1 : IsFiniteMeasure μ1 :=
    TauCeti.isFiniteMeasure_circleDensityMeasure circleIntegrable_cosineDensity
  have hprob0 : IsProbabilityMeasure μ0 := ⟨by
    have h1 := integral_haar_circle_zpow 0
    simp only [zpow_zero, integral_const] at h1; norm_num at h1
    exact (ENNReal.toReal_eq_one_iff (μ0 Set.univ)).1
      (Complex.ofReal_injective (by simpa [μ0, Measure.real_def] using h1))⟩
  have hprob1 : IsProbabilityMeasure μ1 := ⟨by
    have h1 := integral_cosine_circle_zpow 0; norm_num at h1
    exact (ENNReal.toReal_eq_one_iff (μ1 Set.univ)).1
      (Complex.ofReal_injective (by simpa [μ1, Measure.real_def] using h1))⟩
  have hprob : ∀ j, IsProbabilityMeasure (μ j) := fun j ↦ by fin_cases j <;> assumption
  have hne : μ 0 ≠ μ 1 := fun heq ↦ by
    have h0 := integral_haar_circle_zpow 1
    have h1 := integral_cosine_circle_zpow 1
    have hi : ∫ z : Circle, (z : ℂ) ^ (1 : ℤ) ∂μ0 = ∫ z : Circle, (z : ℂ) ^ (1 : ℤ) ∂μ1 := by
      change ∫ z : Circle, (z : ℂ) ^ (1 : ℤ) ∂(μ 0) = ∫ z : Circle, (z : ℂ) ^ (1 : ℤ) ∂(μ 1)
      rw [heq]
    rw [h0, h1] at hi; norm_num at hi
  have hn_norm : multiIndexNorm (![1, 1] : Fin 2 → ℕ) = 2 := by rw [multiIndexNorm_def]; simp
  let P : ℂ[X] := Polynomial.X ^ 2
  have hCap_iff : ∀ c : Fin 2 → ℂ, IsTypeIICapPhi μ ![1, 1] (monicPolyOfCoeff c) ↔ c = 0 := by
    intro c
    rw [isTypeIICapPhi_def, and_iff_right (monicPolyOfCoeff_monic c),
      and_iff_right (by rw [monicPolyOfCoeff_natDegree, hn_norm])]
    have heval : ∀ z : Circle, (monicPolyOfCoeff c).eval (z : ℂ) =
        1 * (z : ℂ) ^ (2 : ℤ) + c 1 * (z : ℂ) ^ (1 : ℤ) + c 0 := fun z ↦ by
      simp [monicPolyOfCoeff_def, Fin.sum_univ_two]; ring
    have hint0 : ∫ z : Circle, (1 * (z : ℂ) ^ (2 : ℤ) + c 1 * (z : ℂ) ^ (1 : ℤ) + c 0) ∂μ0 =
        c 0 := by
      rw [integral_circle_three_terms μ0 2 1 1 (c 1) (c 0),
        integral_haar_circle_zpow 2, integral_haar_circle_zpow 1]; norm_num
    have hint1 : ∫ z : Circle, (1 * (z : ℂ) ^ (2 : ℤ) + c 1 * (z : ℂ) ^ (1 : ℤ) + c 0) ∂μ1 =
        (1 / 4 : ℂ) * c 1 + c 0 := by
      rw [integral_circle_three_terms μ1 2 1 1 (c 1) (c 0),
        integral_cosine_circle_zpow 2, integral_cosine_circle_zpow 1]; norm_num; ring
    constructor
    · intro h
      have h0 := h 0 0 (by decide); have h1 := h 1 0 (by decide)
      simp only [Int.ofNat_zero, neg_zero, zpow_zero, mul_one, heval] at h0 h1
      change ∫ z : Circle, (1 * (z : ℂ) ^ (2 : ℤ) + c 1 * (z : ℂ) ^ (1 : ℤ) + c 0) ∂μ0 = 0 at h0
      change ∫ z : Circle, (1 * (z : ℂ) ^ (2 : ℤ) + c 1 * (z : ℂ) ^ (1 : ℤ) + c 0) ∂μ1 = 0 at h1
      rw [hint0] at h0; rw [hint1, h0, add_zero] at h1
      have hc1 : c 1 = 0 := (mul_eq_zero.1 h1).resolve_left (by norm_num)
      funext i; fin_cases i <;> assumption
    · rintro rfl j k hk
      have hj : k = 0 := by fin_cases j <;> simp at hk <;> omega
      subst hj
      simp only [Int.ofNat_zero, neg_zero, zpow_zero, mul_one, heval]
      fin_cases j
      · change ∫ z : Circle, (1 * (z : ℂ) ^ (2 : ℤ) + (0 : ℂ) * (z : ℂ) ^ (1 : ℤ) + 0) ∂μ0 = 0
        simpa using hint0
      · change ∫ z : Circle, (1 * (z : ℂ) ^ (2 : ℤ) + (0 : ℂ) * (z : ℂ) ^ (1 : ℤ) + 0) ∂μ1 = 0
        simpa using hint1
  have hCap_P : IsTypeIICapPhi μ ![1, 1] P := by
    have hP0 : P = monicPolyOfCoeff (0 : Fin 2 → ℂ) := by simp [P, monicPolyOfCoeff_def]
    rw [hP0]; exact (hCap_iff 0).2 rfl
  have hCap_uniq : IsCapPhiNormal μ ![1, 1] := ⟨P, hCap_P, fun Q hQ ↦ by
    obtain ⟨c, rfl⟩ := (exists_monicPolyOfCoeff_iff 2 Q).1 ⟨hQ.1, hQ.2.1.trans hn_norm⟩
    rw [(hCap_iff c).1 hQ]; simp [P, monicPolyOfCoeff_def]⟩
  let wPaper : Fin 2 → ℂ → ℂ := fun j z ↦
    halfPow 0 z (((![1, 1] : Fin 2 → ℕ) j : ℤ) - (multiIndexNorm (![1, 1] : Fin 2 → ℕ) : ℤ))
  let aTarget : Fin 2 → ℂ := ![-1, 0]
  let φ : ℂ → ℂ := monicPhiAnsatz 0 2 aTarget
  have hcast_ansatz : ∀ (a : Fin 2 → ℂ),
      monicPhiAnsatz 0 (multiIndexNorm (![1, 1] : Fin 2 → ℕ)) (fun i ↦ a (Fin.cast hn_norm i)) =
        monicPhiAnsatz 0 2 a := fun a ↦ funext fun z ↦ by
    rw [monicPhiAnsatz_def, monicPhiAnsatz_def, halfSpanEval_def, halfSpanEval_def,
      ← Equiv.sum_comp (finCongr hn_norm)]; simp [hn_norm]
  have hAnsatz_eval : ∀ (a : Fin 2 → ℂ) (z : Circle),
      monicPhiAnsatz 0 2 a (z : ℂ) = 1 * (z : ℂ) ^ (1 : ℤ) + a 0 * (z : ℂ) ^ (-1 : ℤ) + a 1 := by
    intro a z
    simp only [monicPhiAnsatz_def, halfSpanEval_def, Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
    have hp2 : halfPow 0 (z : ℂ) ((2 : ℕ) : ℤ) = (z : ℂ) := by
      simpa using halfPow_two_mul 0 (z : ℂ) 1
    have hpm2 : halfPow 0 (z : ℂ) (-((2 : ℕ) : ℤ) + 2 * ((0 : ℕ) : ℤ)) = (z : ℂ)⁻¹ := by
      simpa using halfPow_two_mul 0 (z : ℂ) (-1)
    have hp0 : halfPow 0 (z : ℂ) (-((2 : ℕ) : ℤ) + 2 * ((1 : ℕ) : ℤ)) = 1 := by norm_num
    rw [hp2, hpm2, hp0]; simp only [zpow_one, zpow_neg_one]; ring
  have hW_iff : ∀ a : Fin 2 → ℂ,
      IsMonicPhiWithWeight 0 μ wPaper ![1, 1] (monicPhiAnsatz 0 2 a) ↔ a = aTarget := by
    intro a
    have hex_c : ∃ c : Fin (multiIndexNorm (![1, 1] : Fin 2 → ℕ)) → ℂ,
        monicPhiAnsatz 0 2 a = monicPhiAnsatz 0 (multiIndexNorm (![1, 1] : Fin 2 → ℕ)) c :=
      ⟨fun i ↦ a (Fin.cast hn_norm i), (hcast_ansatz a).symm⟩
    rw [isMonicPhiWithWeight_def, and_iff_right hex_c]
    have hwt : ∀ (j : Fin 2) (z : Circle),
        halfPow 0 (z : ℂ) ((![1, 1] : Fin 2 → ℕ) j : ℤ) * wPaper j (z : ℂ) = 1 := fun j z ↦ by
      fin_cases j <;> dsimp only [wPaper] <;> simp [hn_norm]
    have hint0 : ∫ z : Circle, (1 * (z : ℂ) ^ (1 : ℤ) + a 0 * (z : ℂ) ^ (-1 : ℤ) + a 1) ∂μ0 =
        a 1 := by
      rw [integral_circle_three_terms μ0 1 (-1) 1 (a 0) (a 1),
        integral_haar_circle_zpow 1, integral_haar_circle_zpow (-1)]; norm_num
    have hint1 : ∫ z : Circle, (1 * (z : ℂ) ^ (1 : ℤ) + a 0 * (z : ℂ) ^ (-1 : ℤ) + a 1) ∂μ1 =
        (1 / 4 : ℂ) + (1 / 4 : ℂ) * a 0 + a 1 := by
      rw [integral_circle_three_terms μ1 1 (-1) 1 (a 0) (a 1),
        integral_cosine_circle_zpow 1, integral_cosine_circle_zpow (-1)]; norm_num; ring
    constructor
    · intro h
      have h0 := h 0 ⟨0, by decide⟩; have h1 := h 1 ⟨0, by decide⟩
      simp only [Int.ofNat_zero, mul_zero, sub_zero, mul_assoc, hwt, mul_one, hAnsatz_eval] at h0 h1
      change ∫ z : Circle, (1 * (z : ℂ) ^ (1 : ℤ) + a 0 * (z : ℂ) ^ (-1 : ℤ) + a 1) ∂μ0 = 0 at h0
      change ∫ z : Circle, (1 * (z : ℂ) ^ (1 : ℤ) + a 0 * (z : ℂ) ^ (-1 : ℤ) + a 1) ∂μ1 = 0 at h1
      rw [hint0] at h0; rw [hint1, h0, add_zero] at h1
      have ha0 : a 0 = -1 := by
        have hlin : (1 / 4 : ℂ) * a 0 = -(1 / 4 : ℂ) := by
          rw [eq_neg_iff_add_eq_zero, add_comm]; exact h1
        linear_combination 4 * hlin
      funext i; fin_cases i
      · exact ha0
      · exact h0
    · rintro rfl j s
      have hs : (s : ℕ) = 0 := by fin_cases j <;> exact Fin.val_eq_zero s
      simp only [hs, Int.ofNat_zero, mul_zero, sub_zero, mul_assoc, hwt, mul_one, hAnsatz_eval]
      fin_cases j
      · change ∫ z : Circle, (1 * (z : ℂ) ^ (1 : ℤ) + aTarget 0 * (z : ℂ) ^ (-1 : ℤ) +
          aTarget 1) ∂μ0 = 0; simpa [aTarget] using hint0
      · change ∫ z : Circle, (1 * (z : ℂ) ^ (1 : ℤ) + aTarget 0 * (z : ℂ) ^ (-1 : ℤ) +
          aTarget 1) ∂μ1 = 0; simpa [aTarget] using hint1
  have hW_φ : IsMonicPhiWithWeight 0 μ wPaper ![1, 1] φ := (hW_iff aTarget).2 rfl
  have hW_uniq : IsWeightedPhiNormal 0 μ wPaper ![1, 1] := ⟨φ, hW_φ, fun ψ hψ ↦ by
    obtain ⟨c, rfl⟩ := hψ.1
    let a : Fin 2 → ℂ := fun i ↦ c (Fin.cast hn_norm.symm i)
    have hψ_eq : monicPhiAnsatz 0 (multiIndexNorm (![1, 1] : Fin 2 → ℕ)) c =
        monicPhiAnsatz 0 2 a := by
      funext z
      rw [monicPhiAnsatz_def, monicPhiAnsatz_def, halfSpanEval_def, halfSpanEval_def,
        ← Equiv.sum_comp (finCongr hn_norm.symm).symm]; simp [a, hn_norm]
    rw [hψ_eq] at hψ ⊢; rw [(hW_iff a).1 hψ]⟩
  have hne_val : P.eval (1 : ℂ) ≠
      halfPow 0 (1 : ℂ) (multiIndexNorm (![1, 1] : Fin 2 → ℕ) : ℤ) * φ 1 := by
    have hP1 : P.eval (1 : ℂ) = 1 := by simp [P]
    have hp1 : halfPow 0 (1 : ℂ) (multiIndexNorm (![1, 1] : Fin 2 → ℕ) : ℤ) = 1 := by
      rw [hn_norm]; simpa using halfPow_two_mul 0 (1 : ℂ) 1
    have hφ1 : φ 1 = 0 := by simpa [φ, aTarget] using hAnsatz_eval aTarget 1
    rw [hP1, hp1, hφ1, mul_zero]; norm_num
  exact ⟨μ, hprob, P, φ, hne, hCap_uniq, hCap_P, hW_uniq, hW_φ, hne_val⟩

end Papers.arxiv_2410_12094
