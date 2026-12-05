module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mensah Folly-Gbetoula, Kwassi Anani,
   "Method of Lie Symmetry for analytical solutions, periodicity and attractivity of a family of
   tenth-order difference equations", arXiv:2409.19244, https://arxiv.org/abs/2409.19244. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_19244/README.md.
-/

public import Papers.arxiv_2409_19244.ConstantCoefficients
public import Papers.arxiv_2409_19244.Hyperbolicity

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Periodic Solutions, Equilibria, and Stability Analysis

Formalization of Section 4 (Theorems 1–6 and Figures 1–5) of `arXiv:2409.19244v1`, proving
periodicity criteria (`20`, `10`, `5`, `1`), concrete orbit benchmarks, origin asymptotic stability
(`|A| > 1`), and equilibrium non-hyperbolicity (`A = 1` at `0`, and `xbar ≠ 0` for all `A`).

## Main declarations

- `Papers.arxiv_2409_19244.constTenthSol_neg_one_periodic_twenty`,
  `constTenthSol_neg_one_minimalPeriod_twenty`, `constTenthSol_neg_one_twenty_orbit`,
  `constTenthSol_neg_one_twenty_block`, `fig1Init`, `fig1_periodic_twenty`,
  `fig1_minimalPeriod_twenty`: period `20` (`A = -1`) and Figure 1.
- `Papers.arxiv_2409_19244.constTenthSol_eq_init_of_fiveLagProd`, `constTenthSol_periodic_ten`,
  `constTenthSol_minimalPeriod_ten`, `fig2Init`, `fig2_periodic_ten`, `fig2_minimalPeriod_ten`:
  period `10` and Figure 2.
- `Papers.arxiv_2409_19244.constTenthSol_periodic_five`, `constTenthSol_minimalPeriod_five`,
  `fig3Init`, `fig3_periodic_five`, `fig3_minimalPeriod_five`: period `5` and Figure 3.
- `Papers.arxiv_2409_19244.constTenthSol_periodic_one`, `fig4_periodic_one`,
  `fig4_minimalPeriod_one`, `fig5_term_ten`, `fig5_not_periodic_one`: period `1` and Figures 4–5.
- `Papers.arxiv_2409_19244.constTenthOp_hasFDerivAt_zero`, `constTenthOp_zero_charpoly`,
  `constTenthOp_one_zero_charpoly_roots`, `constTenthOp_one_zero_isNonHyperbolicFixedPt`,
  `constTenthOp_one_const_fixedPt_iff`, `constTenthOp_one_fixedPt_iff_eq_zero`,
  `constTenthOp_one_zero_exists_nonzero_fixedPt`: $A = 1$ non-hyperbolicity & equilibrium
  uniqueness.
- `Papers.arxiv_2409_19244.constTenthOp_zero_isHyperbolicFixedPt`,
  `constTenthOp_zero_isDiscreteLocallyAsymptoticallyStable`, `constTenthOp_nonzero_fixedPt_eq`,
  `constTenthNonzeroLinear`, `constTenthOp_nonzero_hasFDerivAt`, `charpoly_constTenthNonzeroLinear`,
  `constTenthNonzeroCharpoly_factorization`, `constTenthNonzeroCharpoly_root_exp`,
  `constTenthOp_nonzero_isNonHyperbolicFixedPt`,
  `constTenthOp_nonzero_state_isNonHyperbolicFixedPt`,
  `constTenthOp_exists_nonzero_nonHyperbolicFixedPt`: origin stability (`|A| > 1`),
  `\eqref{charaanot1}`, and nonzero equilibrium non-hyperbolicity.

## Source correspondence

Corresponds to `Article__Folly_Anani_3.tex` (`arXiv:2409.19244v1`,
Section 4, lines 394–544):
- Theorem 1, Fig. 1: `constTenthSol_neg_one_*`, `fig1*`.
- Theorem 2, Fig. 2: `constTenthSol_*_ten`,
  `constTenthSol_eq_init_of_fiveLagProd`, `fig2*`.
- Theorem 3, Fig. 3: `constTenthSol_*_five`, `fig3*`.
- Theorem 4, Figs. 4–5:
  `constTenthSol_periodic_one`, `fig4*`, `fig5*`.
- Theorem 5: `constTenthOp_hasFDerivAt_zero`, `constTenthOp_one_*`.
- Theorem 6: `constTenthOp_zero_*`, `constTenthNonzero*`,
  `charpoly_constTenthNonzeroLinear`, `constTenthOp_nonzero_*`, `constTenthOp_exists_*`.

## Formalization Notes

- Theorem 5 (`\label{eq1cstA1sta}`, lines 521–530) states that $\bar{x} = 0$ is the *only*
  equilibrium point of $x_{n+10} = x_n / (1 + B x_n x_{n+2} x_{n+4} x_{n+6} x_{n+8})$ without
  repeating the $B \ne 0$ assumption stated in Theorems 1–4. Non-hyperbolicity of $\bar{x} = 0$
  holds for all $B \in \mathbb{R}$ (`constTenthOp_one_zero_isNonHyperbolicFixedPt`), uniqueness
  holds when $B \ne 0$ (`constTenthOp_one_fixedPt_iff_eq_zero`), and for $B = 0$ every constant
  tuple is a fixed point (`constTenthOp_one_zero_exists_nonzero_fixedPt`).
-/

public section

namespace Papers.arxiv_2409_19244

open Finset

/-! ### Orbit and periodicity helpers -/

section Helpers

private lemma delayOrbit_constTenthOp_ten (A B : ℝ) (init : Fin 10 → ℝ) :
    Dynamics.delayOrbit (constTenthOp A B) init 10 = constTenthOp A B init := by
  change Dynamics.delayOrbit (constTenthOp A B) init (0 + 10) = constTenthOp A B init
  rw [Dynamics.delayOrbit_add]; congr 1; ext i
  rw [Nat.zero_add, Dynamics.delayOrbit_lt _ _ i.isLt]

private lemma fiveLagProd_delayOrbit_zero {α : Type*} [CommMonoid α]
    (F : (Fin 10 → α) → α) (init : Fin 10 → α) :
    fiveLagProd (Dynamics.delayOrbit F init) 0 =
      init 0 * init 2 * init 4 * init 6 * init 8 := by
  rw [fiveLagProd_apply]; simp [Dynamics.delayOrbit_lt]

private lemma fiveLagProd_delayOrbit_one {α : Type*} [CommMonoid α]
    (F : (Fin 10 → α) → α) (init : Fin 10 → α) :
    fiveLagProd (Dynamics.delayOrbit F init) 1 =
      init 1 * init 3 * init 5 * init 7 * init 9 := by
  rw [fiveLagProd_apply]; simp [Dynamics.delayOrbit_lt]

private lemma periodic_mod_ten {x : ℕ → ℝ} (hx : Function.Periodic x 10) (n : ℕ) :
    x n = x (n % 10) := by
  have hk : ∀ k r : ℕ, x (r + 10 * k) = x r := fun k r ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, hx, ih]
  rw [← hk (n / 10) (n % 10), Nat.add_comm, Nat.div_add_mod]

end Helpers

/-! ### 1. Period-20 solutions for $A = -1$ and Figure 1 -/

section PeriodTwenty

/-- For $A = -1$ with $-1 + B P_0 \ne 0$ and $-1 + B P_1 \ne 0$, every delay solution $x$ of
`constTenthOp (-1) B` is `20`-periodic and its initial `10`-tuple is `20`-periodic under
`Dynamics.delayStep (constTenthOp (-1) B)`. -/
theorem constTenthSol_neg_one_periodic_twenty {B : ℝ} {x : ℕ → ℝ}
    (hx : Dynamics.IsDelaySolution (constTenthOp (-1) B) x)
    (h0 : -1 + B * fiveLagProd x 0 ≠ 0) (h1 : -1 + B * fiveLagProd x 1 ≠ 0) :
    Function.Periodic x 20 ∧
      Function.IsPeriodicPt (Dynamics.delayStep (constTenthOp (-1) B)) 20
        (fun i : Fin 10 ↦ x i.1) := by
  have hper : Function.Periodic x 20 := fun m ↦ by
    have hm1 : m + 20 = 10 * (m / 10 + 2) + m % 10 := by omega
    have hm2 : m = 10 * (m / 10) + m % 10 := by omega
    rw [hm1, constTenthSol_neg_one_cases hx h0 h1]
    conv_rhs => rw [hm2, constTenthSol_neg_one_cases hx h0 h1]
    simp [Nat.even_add, show Even (2 : ℕ) by decide]
  exact ⟨hper, hx.isPeriodicPt_delayStep_iff.mpr hper⟩

/-- Explicit `20`-term repeating orbit description for $A = -1$ in blocks of length `20`. -/
theorem constTenthSol_neg_one_twenty_orbit {B : ℝ} {x : ℕ → ℝ}
    (hx : Dynamics.IsDelaySolution (constTenthOp (-1) B) x)
    (h0 : -1 + B * fiveLagProd x 0 ≠ 0) (h1 : -1 + B * fiveLagProd x 1 ≠ 0) (n k : ℕ) :
    x (20 * n + k) = x k ∧
      x (20 * n + (10 + k)) =
        if Even (k / 2) then x k / (-1 + B * fiveLagProd x (k % 2))
        else x k * (-1 + B * fiveLagProd x (k % 2)) := by
  have hk1 : 20 * n + k = 10 * (2 * n) + k := by omega
  have hk2 : 20 * n + (10 + k) = 10 * (2 * n + 1) + k := by omega
  have hev : Even (2 * n) := even_two_mul n
  have hodd : ¬ Even (2 * n + 1) := Nat.even_add_one.not.mpr (not_not.mpr hev)
  exact ⟨by rw [hk1, constTenthSol_neg_one_cases hx h0 h1, ite_eq_left hev],
    by rw [hk2, constTenthSol_neg_one_cases hx h0 h1, ite_eq_right hodd]⟩

/-- Explicit formulas for terms $x_{10}, \dots, x_{19}$ of the $20$-periodic orbit when $A = -1$.
-/
theorem constTenthSol_neg_one_twenty_block {B : ℝ} {x : ℕ → ℝ}
    (hx : Dynamics.IsDelaySolution (constTenthOp (-1) B) x)
    (h0 : -1 + B * fiveLagProd x 0 ≠ 0) (h1 : -1 + B * fiveLagProd x 1 ≠ 0) :
    x 10 = x 0 / (-1 + B * (x 0 * x 2 * x 4 * x 6 * x 8)) ∧
      x 11 = x 1 / (-1 + B * (x 1 * x 3 * x 5 * x 7 * x 9)) ∧
      x 12 = x 2 * (-1 + B * (x 0 * x 2 * x 4 * x 6 * x 8)) ∧
      x 13 = x 3 * (-1 + B * (x 1 * x 3 * x 5 * x 7 * x 9)) ∧
      x 14 = x 4 / (-1 + B * (x 0 * x 2 * x 4 * x 6 * x 8)) ∧
      x 15 = x 5 / (-1 + B * (x 1 * x 3 * x 5 * x 7 * x 9)) ∧
      x 16 = x 6 * (-1 + B * (x 0 * x 2 * x 4 * x 6 * x 8)) ∧
      x 17 = x 7 * (-1 + B * (x 1 * x 3 * x 5 * x 7 * x 9)) ∧
      x 18 = x 8 / (-1 + B * (x 0 * x 2 * x 4 * x 6 * x 8)) ∧
      x 19 = x 9 / (-1 + B * (x 1 * x 3 * x 5 * x 7 * x 9)) :=
  ⟨by simpa using constTenthSol_neg_one_k01 hx h0 h1 1 (Or.inl rfl),
   by simpa using constTenthSol_neg_one_k01 hx h0 h1 1 (Or.inr rfl),
   by simpa using constTenthSol_neg_one_k23 hx h0 h1 1 (Or.inl rfl),
   by simpa using constTenthSol_neg_one_k23 hx h0 h1 1 (Or.inr rfl),
   by simpa using constTenthSol_neg_one_k45 hx h0 h1 1 (Or.inl rfl),
   by simpa using constTenthSol_neg_one_k45 hx h0 h1 1 (Or.inr rfl),
   by simpa using constTenthSol_neg_one_k67 hx h0 h1 1 (Or.inl rfl),
   by simpa using constTenthSol_neg_one_k67 hx h0 h1 1 (Or.inr rfl),
   by simpa using constTenthSol_neg_one_k89 hx h0 h1 1 (Or.inl rfl),
   by simpa using constTenthSol_neg_one_k89 hx h0 h1 1 (Or.inr rfl)⟩

/-- Initial `10`-tuple `(1, -1, 2, -2, 1/4, 1, -1, 2, -2, 1/4)` used in Figure 1 and Figure 3. -/
noncomputable def fig1Init : Fin 10 → ℝ := ![1, -1, 2, -2, 1 / 4, 1, -1, 2, -2, 1 / 4]

/-- Definitional unfolding of `fig1Init`. -/
theorem fig1Init_def :
    fig1Init = ![1, -1, 2, -2, 1 / 4, 1, -1, 2, -2, 1 / 4] := by rfl

@[simp, grind =] theorem fig1Init_apply (i : Fin 10) :
    fig1Init i = (![1, -1, 2, -2, 1 / 4, 1, -1, 2, -2, 1 / 4] : Fin 10 → ℝ) i := by rfl

/-- The Figure 1 trajectory (`A = -1, B = -1`) is `20`-periodic. -/
theorem fig1_periodic_twenty :
    Function.Periodic (Dynamics.delayOrbit (constTenthOp (-1) (-1)) fig1Init) 20 := by
  have hy := Dynamics.isDelaySolution_delayOrbit (constTenthOp (-1) (-1)) fig1Init
  have h0 : -1 + (-1 : ℝ) * fiveLagProd (Dynamics.delayOrbit (constTenthOp (-1) (-1)) fig1Init) 0 ≠
      0 := by rw [fiveLagProd_delayOrbit_zero]; simp only [fig1Init_apply]; norm_num
  have h1 : -1 + (-1 : ℝ) * fiveLagProd (Dynamics.delayOrbit (constTenthOp (-1) (-1)) fig1Init) 1 ≠
      0 := by rw [fiveLagProd_delayOrbit_one]; simp only [fig1Init_apply]; norm_num
  exact (constTenthSol_neg_one_periodic_twenty hy h0 h1).1

/-- If in addition $x_0 \ne 0$, $-1 + B P_0 \ne 1$, and $x_0 \ne x_4$, then the initial
`10`-tuple has exact minimal period `20` under `Dynamics.delayStep (constTenthOp (-1) B)`. -/
theorem constTenthSol_neg_one_minimalPeriod_twenty {B : ℝ} {x : ℕ → ℝ}
    (hx : Dynamics.IsDelaySolution (constTenthOp (-1) B) x)
    (h0 : -1 + B * fiveLagProd x 0 ≠ 0) (h1 : -1 + B * fiveLagProd x 1 ≠ 0)
    (hx0 : x 0 ≠ 0) (hP0_ne : -1 + B * fiveLagProd x 0 ≠ 1) (hx04 : x 0 ≠ x 4) :
    Function.minimalPeriod (Dynamics.delayStep (constTenthOp (-1) B))
      (fun i : Fin 10 ↦ x i.1) = 20 := by
  have hper20 := (constTenthSol_neg_one_periodic_twenty hx h0 h1).2
  have hmp_pos := hper20.minimalPeriod_pos (by decide)
  have hmp_dvd := hper20.minimalPeriod_dvd
  have hmp_per : Function.Periodic x
      (Function.minimalPeriod (Dynamics.delayStep (constTenthOp (-1) B))
        (fun i : Fin 10 ↦ x i.1)) :=
    hx.minimalPeriod_delayStep_dvd_iff.mp dvd_rfl
  by_contra hne
  have hlt : Function.minimalPeriod (Dynamics.delayStep (constTenthOp (-1) B))
      (fun i : Fin 10 ↦ x i.1) < 20 :=
    lt_of_le_of_ne (Nat.le_of_dvd (by decide) hmp_dvd) hne
  have hdvd :
      Function.minimalPeriod (Dynamics.delayStep (constTenthOp (-1) B))
        (fun i : Fin 10 ↦ x i.1) ∣ 10 ∨
        Function.minimalPeriod (Dynamics.delayStep (constTenthOp (-1) B))
          (fun i : Fin 10 ↦ x i.1) = 4 := by
    generalize hm :
      Function.minimalPeriod (Dynamics.delayStep (constTenthOp (-1) B))
        (fun i : Fin 10 ↦ x i.1) = m at hmp_pos hlt hmp_dvd
    interval_cases m <;>
      first | exact Or.inl (by decide) | exact Or.inr rfl | exact absurd hmp_dvd (by decide)
  rcases hdvd with ⟨k, hk⟩ | h4
  · rw [mul_comm] at hk
    have h10 : x 10 = x 0 := by simpa [← hk] using hmp_per.nat_mul k 0
    have hstep := (isShiftedTenthSol_const_iff_isDelaySolution.mpr hx).apply 0
    rw [Nat.zero_add, h10] at hstep
    exact hP0_ne (mul_left_cancel₀ hx0 (by linarith [(eq_div_iff h0).mp hstep]))
  · rw [h4] at hmp_per
    exact hx04 (by simpa using (hmp_per 0).symm)

/-- The Figure 1 initial state `fig1Init` has exact minimal period `20` under
`Dynamics.delayStep (constTenthOp (-1) (-1))`. -/
theorem fig1_minimalPeriod_twenty :
    Function.minimalPeriod (Dynamics.delayStep (constTenthOp (-1) (-1))) fig1Init = 20 := by
  let y := Dynamics.delayOrbit (constTenthOp (-1) (-1)) fig1Init
  have hinit : (fun i : Fin 10 ↦ y i.1) = fig1Init :=
    funext fun i ↦ Dynamics.delayOrbit_coe _ _ i
  have h0 : -1 + (-1 : ℝ) * fiveLagProd y 0 ≠ 0 := by
    dsimp [y]; rw [fiveLagProd_delayOrbit_zero]; simp only [fig1Init_apply]; norm_num
  have h1 : -1 + (-1 : ℝ) * fiveLagProd y 1 ≠ 0 := by
    dsimp [y]; rw [fiveLagProd_delayOrbit_one]; simp only [fig1Init_apply]; norm_num
  have hy0 : y 0 ≠ 0 := by
    dsimp [y]; rw [Dynamics.delayOrbit_lt _ _ (by decide)]; simp only [fig1Init_apply]; norm_num
  have hP0_ne : -1 + (-1 : ℝ) * fiveLagProd y 0 ≠ 1 := by
    dsimp [y]; rw [fiveLagProd_delayOrbit_zero]; simp only [fig1Init_apply]; norm_num
  have hy04 : y 0 ≠ y 4 := by
    dsimp [y]; rw [Dynamics.delayOrbit_lt _ _ (by decide), Dynamics.delayOrbit_lt _ _ (by decide)]
    simp only [fig1Init_apply]; norm_num
  have hmp := constTenthSol_neg_one_minimalPeriod_twenty
    (Dynamics.isDelaySolution_delayOrbit (constTenthOp (-1) (-1)) fig1Init)
    h0 h1 hy0 hP0_ne hy04
  rwa [hinit] at hmp

end PeriodTwenty

/-! ### 2. Period-10 solutions and Figure 2 -/

section PeriodTen

private lemma fiveLagProd_eq_const_of_init {A B : ℝ} (hB : B ≠ 0) {x : ℕ → ℝ}
    (hx : Dynamics.IsDelaySolution (constTenthOp A B) x)
    (hP0 : fiveLagProd x 0 = (1 - A) / B) (hP1 : fiveLagProd x 1 = (1 - A) / B) :
    ∀ n : ℕ, fiveLagProd x n = (1 - A) / B ∧ A + B * fiveLagProd x n = 1 := by
  have hx_sol := isShiftedTenthSol_const_iff_isDelaySolution.mpr hx
  have hstep : ∀ m : ℕ, fiveLagProd x m = (1 - A) / B := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hm : m < 2
      · interval_cases m <;> assumption
      · have hm2 : m = (m - 2) + 2 := by omega
        have hprev := ih (m - 2) (by omega)
        have hden : A + B * fiveLagProd x (m - 2) = 1 := by
          rw [hprev, mul_div_cancel₀ _ hB]; ring
        rw [hm2, fiveLagProd_add_two hx_sol (m - 2), hden, div_one, hprev]
  exact fun n ↦ ⟨hstep n, by rw [hstep n, mul_div_cancel₀ _ hB]; ring⟩

/-- Under $A \ne 1$, $B \ne 0$, and $P_0 = P_1 = (1 - A) / B$, every solution satisfies
$x_{10n+k} = x_k$ (`\eqref{I3Anot130p}`) for all $n, k \in \mathbb{N}$. -/
theorem constTenthSol_eq_init_of_fiveLagProd {A B : ℝ} (hA : A ≠ 1) (hB : B ≠ 0) {x : ℕ → ℝ}
    (hx : Dynamics.IsDelaySolution (constTenthOp A B) x)
    (hP0 : fiveLagProd x 0 = (1 - A) / B) (hP1 : fiveLagProd x 1 = (1 - A) / B) (n k : ℕ) :
    x (10 * n + k) = x k := by
  have hall := fiveLagProd_eq_const_of_init hB hx hP0 hP1
  have hdenom : ∀ m : ℕ, A + B * fiveLagProd x m ≠ 0 := fun m ↦ by
    rw [(hall m).2]; exact one_ne_zero
  rw [constTenthSol_eq_prod_ne_one hA hx hdenom n k, (hall (k % 2)).1]
  have h1A : 1 - A ≠ 0 := sub_ne_zero.mpr hA.symm
  have hterm : ∀ m : ℕ, A ^ m + B * (1 - A ^ m) / (1 - A) * ((1 - A) / B) = 1 := fun m ↦ by
    field_simp [h1A, hB]; ring
  simp only [hterm, div_one, Finset.prod_const_one, mul_one]

/-- If $A \ne 1$, $B \ne 0$, and $P_0 = P_1 = (1 - A)/B$, then every delay solution $x$ of
`constTenthOp A B` is `10`-periodic and its initial `10`-tuple is `10`-periodic under
`Dynamics.delayStep (constTenthOp A B)`. -/
theorem constTenthSol_periodic_ten {A B : ℝ} (hA : A ≠ 1) (hB : B ≠ 0) {x : ℕ → ℝ}
    (hx : Dynamics.IsDelaySolution (constTenthOp A B) x)
    (hP0 : fiveLagProd x 0 = (1 - A) / B) (hP1 : fiveLagProd x 1 = (1 - A) / B) :
    Function.Periodic x 10 ∧
      Function.IsPeriodicPt (Dynamics.delayStep (constTenthOp A B)) 10
        (fun i : Fin 10 ↦ x i.1) := by
  have hper : Function.Periodic x 10 := fun k ↦ by
    rw [show k + 10 = 10 * 1 + k by omega]
    exact constTenthSol_eq_init_of_fiveLagProd hA hB hx hP0 hP1 1 k
  exact ⟨hper, hx.isPeriodicPt_delayStep_iff.mpr hper⟩

/-- If in addition $x_0 \ne x_2$ and $x_0 \ne x_5$, then the initial `10`-tuple has exact minimal
period `10` under `Dynamics.delayStep (constTenthOp A B)`. -/
theorem constTenthSol_minimalPeriod_ten {A B : ℝ} (hA : A ≠ 1) (hB : B ≠ 0) {x : ℕ → ℝ}
    (hx : Dynamics.IsDelaySolution (constTenthOp A B) x)
    (hP0 : fiveLagProd x 0 = (1 - A) / B) (hP1 : fiveLagProd x 1 = (1 - A) / B)
    (hx02 : x 0 ≠ x 2) (hx05 : x 0 ≠ x 5) :
    Function.minimalPeriod (Dynamics.delayStep (constTenthOp A B)) (fun i : Fin 10 ↦ x i.1) =
      10 := by
  have hper_pt := hx.isPeriodicPt_delayStep_iff.mpr (constTenthSol_periodic_ten hA hB hx hP0 hP1).1
  have hmp_pos := hper_pt.minimalPeriod_pos (by decide)
  have hmp_dvd := hper_pt.minimalPeriod_dvd
  have hmp_per : Function.Periodic x
      (Function.minimalPeriod (Dynamics.delayStep (constTenthOp A B)) (fun i : Fin 10 ↦ x i.1)) :=
    hx.minimalPeriod_delayStep_dvd_iff.mp dvd_rfl
  by_contra hne
  have hlt : Function.minimalPeriod (Dynamics.delayStep (constTenthOp A B))
      (fun i : Fin 10 ↦ x i.1) < 10 := lt_of_le_of_ne (Nat.le_of_dvd (by decide) hmp_dvd) hne
  have hcases :
      Function.minimalPeriod (Dynamics.delayStep (constTenthOp A B)) (fun i : Fin 10 ↦ x i.1) ∣ 2 ∨
        Function.minimalPeriod (Dynamics.delayStep (constTenthOp A B))
          (fun i : Fin 10 ↦ x i.1) = 5 := by
    generalize hm : Function.minimalPeriod (Dynamics.delayStep (constTenthOp A B))
      (fun i : Fin 10 ↦ x i.1) = m at hmp_pos hlt hmp_dvd
    interval_cases m <;>
      first | exact Or.inl (by decide) | exact Or.inr rfl | exact absurd hmp_dvd (by decide)
  rcases hcases with ⟨k, hk⟩ | h5
  · rw [mul_comm] at hk
    exact hx02 (by simpa [← hk] using (hmp_per.nat_mul k 0).symm)
  · rw [h5] at hmp_per; exact hx05 (by simpa using (hmp_per 0).symm)

/-- Initial `10`-tuple `(1, -1, 2, -2, 1/4, -1/4, 3, -3, 2/3, 2/3)` used in Figure 2. -/
noncomputable def fig2Init : Fin 10 → ℝ := ![1, -1, 2, -2, 1 / 4, -1 / 4, 3, -3, 2 / 3, 2 / 3]

/-- Definitional unfolding of `fig2Init`. -/
theorem fig2Init_def :
    fig2Init = ![1, -1, 2, -2, 1 / 4, -1 / 4, 3, -3, 2 / 3, 2 / 3] := by rfl

@[simp, grind =] theorem fig2Init_apply (i : Fin 10) :
    fig2Init i = (![1, -1, 2, -2, 1 / 4, -1 / 4, 3, -3, 2 / 3, 2 / 3] : Fin 10 → ℝ) i := by rfl

/-- The Figure 2 trajectory (`A = 2, B = -1`) is `10`-periodic. -/
theorem fig2_periodic_ten :
    Function.Periodic (Dynamics.delayOrbit (constTenthOp 2 (-1)) fig2Init) 10 := by
  have hy := Dynamics.isDelaySolution_delayOrbit (constTenthOp 2 (-1)) fig2Init
  have hP0 : fiveLagProd (Dynamics.delayOrbit (constTenthOp 2 (-1)) fig2Init) 0 =
      (1 - (2 : ℝ)) / (-1) := by
    rw [fiveLagProd_delayOrbit_zero]; simp only [fig2Init_apply]; norm_num
  have hP1 : fiveLagProd (Dynamics.delayOrbit (constTenthOp 2 (-1)) fig2Init) 1 =
      (1 - (2 : ℝ)) / (-1) := by
    rw [fiveLagProd_delayOrbit_one]; simp only [fig2Init_apply]; norm_num
  exact (constTenthSol_periodic_ten (by norm_num) (by norm_num) hy hP0 hP1).1

/-- The Figure 2 initial state `fig2Init` has exact minimal period `10` under
`Dynamics.delayStep (constTenthOp 2 (-1))`. -/
theorem fig2_minimalPeriod_ten :
    Function.minimalPeriod (Dynamics.delayStep (constTenthOp 2 (-1))) fig2Init = 10 := by
  let y := Dynamics.delayOrbit (constTenthOp 2 (-1)) fig2Init
  have hinit : (fun i : Fin 10 ↦ y i.1) = fig2Init := funext fun i ↦ Dynamics.delayOrbit_coe _ _ i
  have hP0 : fiveLagProd y 0 = (1 - (2 : ℝ)) / (-1) := by
    dsimp [y]; rw [fiveLagProd_delayOrbit_zero]; simp only [fig2Init_apply]; norm_num
  have hP1 : fiveLagProd y 1 = (1 - (2 : ℝ)) / (-1) := by
    dsimp [y]; rw [fiveLagProd_delayOrbit_one]; simp only [fig2Init_apply]; norm_num
  have hx02 : y 0 ≠ y 2 := by
    dsimp [y]; rw [Dynamics.delayOrbit_lt _ _ (by decide), Dynamics.delayOrbit_lt _ _ (by decide)]
    simp only [fig2Init_apply]; norm_num
  have hx05 : y 0 ≠ y 5 := by
    dsimp [y]; rw [Dynamics.delayOrbit_lt _ _ (by decide), Dynamics.delayOrbit_lt _ _ (by decide)]
    simp only [fig2Init_apply]; norm_num
  have hmp := constTenthSol_minimalPeriod_ten (by norm_num) (by norm_num)
    (Dynamics.isDelaySolution_delayOrbit (constTenthOp 2 (-1)) fig2Init) hP0 hP1 hx02 hx05
  rwa [hinit] at hmp

end PeriodTen

/-! ### 3. Period-5 solutions and Figure 3 -/

section PeriodFive

/-- Under $A \ne 1$, $B \ne 0$, $x_0 x_1 x_2 x_3 x_4 = (1 - A)/B$, and $x_i = x_{i+5}$ for
$i < 5$, every delay solution $x$ of `constTenthOp A B` is `5`-periodic and its initial `10`-tuple
is `5`-periodic under `Dynamics.delayStep (constTenthOp A B)`. -/
theorem constTenthSol_periodic_five {A B : ℝ} (hA : A ≠ 1) (hB : B ≠ 0) {x : ℕ → ℝ}
    (hx : Dynamics.IsDelaySolution (constTenthOp A B) x)
    (hP : x 0 * x 1 * x 2 * x 3 * x 4 = (1 - A) / B) (hshift5 : ∀ i < 5, x i = x (i + 5)) :
    Function.Periodic x 5 ∧
      Function.IsPeriodicPt (Dynamics.delayStep (constTenthOp A B)) 5
        (fun i : Fin 10 ↦ x i.1) := by
  have hP0 : fiveLagProd x 0 = (1 - A) / B := by
    rw [fiveLagProd_apply, (hshift5 1 (by decide)).symm, (hshift5 3 (by decide)).symm]
    linarith [hP]
  have hP1 : fiveLagProd x 1 = (1 - A) / B := by
    rw [fiveLagProd_apply, (hshift5 0 (by decide)).symm, (hshift5 2 (by decide)).symm,
      (hshift5 4 (by decide)).symm]
    linarith [hP]
  have hper10 := (constTenthSol_periodic_ten hA hB hx hP0 hP1).1
  have hper5 : Function.Periodic x 5 := fun n ↦ by
    rw [periodic_mod_ten hper10 (n + 5), periodic_mod_ten hper10 n]
    by_cases hr : n % 10 < 5
    · rw [show (n + 5) % 10 = n % 10 + 5 by omega]; exact (hshift5 (n % 10) hr).symm
    · rw [show (n + 5) % 10 = n % 10 - 5 by omega, show n % 10 = (n % 10 - 5) + 5 by omega]
      exact hshift5 (n % 10 - 5) (by omega)
  exact ⟨hper5, hx.isPeriodicPt_delayStep_iff.mpr hper5⟩

/-- If in addition $x_0 \ne x_2$, then the initial `10`-tuple has exact minimal period `5` under
`Dynamics.delayStep (constTenthOp A B)`. -/
theorem constTenthSol_minimalPeriod_five {A B : ℝ} (hA : A ≠ 1) (hB : B ≠ 0) {x : ℕ → ℝ}
    (hx : Dynamics.IsDelaySolution (constTenthOp A B) x)
    (hP : x 0 * x 1 * x 2 * x 3 * x 4 = (1 - A) / B)
    (hshift5 : ∀ i < 5, x i = x (i + 5)) (hx02 : x 0 ≠ x 2) :
    Function.minimalPeriod (Dynamics.delayStep (constTenthOp A B)) (fun i : Fin 10 ↦ x i.1) =
      5 := by
  have hper_pt := hx.isPeriodicPt_delayStep_iff.mpr
    (constTenthSol_periodic_five hA hB hx hP hshift5).1
  have hmp_per : Function.Periodic x
      (Function.minimalPeriod (Dynamics.delayStep (constTenthOp A B)) (fun i : Fin 10 ↦ x i.1)) :=
    hx.minimalPeriod_delayStep_dvd_iff.mp dvd_rfl
  by_contra hne
  have h1 : Function.minimalPeriod (Dynamics.delayStep (constTenthOp A B))
      (fun i : Fin 10 ↦ x i.1) = 1 :=
    ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hper_pt.minimalPeriod_dvd).resolve_right hne
  rw [h1] at hmp_per
  exact hx02 (by simpa using (hmp_per.nat_mul 2 0).symm)

/-- Initial `10`-tuple `(1, -1, 2, -2, 1/4, 1, -1, 2, -2, 1/4)` used in Figure 3. -/
noncomputable def fig3Init : Fin 10 → ℝ := fig1Init

/-- Definitional unfolding of `fig3Init`. -/
theorem fig3Init_def : fig3Init = fig1Init := by rfl

@[simp, grind =] theorem fig3Init_apply (i : Fin 10) : fig3Init i = fig1Init i := by rfl

private lemma fig3_init_conds :
    let y := Dynamics.delayOrbit (constTenthOp 2 (-1)) fig3Init
    y 0 * y 1 * y 2 * y 3 * y 4 = (1 - (2 : ℝ)) / (-1) ∧ ∀ i < 5, y i = y (i + 5) := by
  intro y; refine ⟨?_, fun i hi ↦ ?_⟩
  · dsimp [y]
    simp only [Dynamics.delayOrbit_lt _ _ (by decide : 0 < 10),
      Dynamics.delayOrbit_lt _ _ (by decide : 1 < 10),
      Dynamics.delayOrbit_lt _ _ (by decide : 2 < 10),
      Dynamics.delayOrbit_lt _ _ (by decide : 3 < 10),
      Dynamics.delayOrbit_lt _ _ (by decide : 4 < 10), fig3Init_apply, fig1Init_apply]
    norm_num
  · dsimp [y]; rw [Dynamics.delayOrbit_lt _ _ (by omega), Dynamics.delayOrbit_lt _ _ (by omega)]
    interval_cases i <;> simp [fig3Init_apply, fig1Init_apply]

/-- The Figure 3 trajectory (`A = 2, B = -1`) is `5`-periodic. -/
theorem fig3_periodic_five :
    Function.Periodic (Dynamics.delayOrbit (constTenthOp 2 (-1)) fig3Init) 5 :=
  (constTenthSol_periodic_five (by norm_num) (by norm_num)
    (Dynamics.isDelaySolution_delayOrbit (constTenthOp 2 (-1)) fig3Init)
    fig3_init_conds.1 fig3_init_conds.2).1

/-- The Figure 3 initial state `fig3Init` has exact minimal period `5` under
`Dynamics.delayStep (constTenthOp 2 (-1))`. -/
theorem fig3_minimalPeriod_five :
    Function.minimalPeriod (Dynamics.delayStep (constTenthOp 2 (-1))) fig3Init = 5 := by
  let y := Dynamics.delayOrbit (constTenthOp 2 (-1)) fig3Init
  have hinit : (fun i : Fin 10 ↦ y i.1) = fig3Init := funext fun i ↦ Dynamics.delayOrbit_coe _ _ i
  have hx02 : y 0 ≠ y 2 := by
    dsimp [y]; rw [Dynamics.delayOrbit_lt _ _ (by decide), Dynamics.delayOrbit_lt _ _ (by decide)]
    simp only [fig3Init_apply, fig1Init_apply]; norm_num
  have hmp := constTenthSol_minimalPeriod_five (by norm_num) (by norm_num)
    (Dynamics.isDelaySolution_delayOrbit (constTenthOp 2 (-1)) fig3Init)
    fig3_init_conds.1 fig3_init_conds.2 hx02
  rwa [hinit] at hmp

end PeriodFive

/-! ### 4. Constant (`1`-periodic) solutions and Figures 4–5 (`M31_3`, `M31_4`) -/

section PeriodOne

/-- If $A \ne 1$, $B \ne 0$, and $x_i^5 = (1 - A) / B$ for all $i < 10$, then every delay
solution $x$ of `constTenthOp A B` is constant ($1$-periodic) and its initial `10`-tuple has
minimal period `1` under `Dynamics.delayStep (constTenthOp A B)`. -/
theorem constTenthSol_periodic_one {A B : ℝ} (hA : A ≠ 1) (hB : B ≠ 0) {x : ℕ → ℝ}
    (hx : Dynamics.IsDelaySolution (constTenthOp A B) x)
    (hpow : ∀ i < 10, x i ^ 5 = (1 - A) / B) :
    (∀ n : ℕ, x n = x 0) ∧ Function.Periodic x 1 ∧
      Function.minimalPeriod (Dynamics.delayStep (constTenthOp A B)) (fun i : Fin 10 ↦ x i.1) =
        1 := by
  have hinit_eq : ∀ i < 10, x i = x 0 := fun i hi ↦
    (Odd.strictMono_pow (show Odd 5 by decide)).injective
      ((hpow i hi).trans (hpow 0 (by decide)).symm)
  have hP0 : fiveLagProd x 0 = (1 - A) / B := by
    rw [fiveLagProd_apply, hinit_eq 2 (by decide), hinit_eq 4 (by decide),
      hinit_eq 6 (by decide), hinit_eq 8 (by decide)]
    linarith [hpow 0 (by decide)]
  have hP1 : fiveLagProd x 1 = (1 - A) / B := by
    rw [fiveLagProd_apply, hinit_eq 1 (by decide), hinit_eq 3 (by decide),
      hinit_eq 5 (by decide), hinit_eq 7 (by decide), hinit_eq 9 (by decide)]
    linarith [hpow 0 (by decide)]
  have hper10 := (constTenthSol_periodic_ten hA hB hx hP0 hP1).1
  have hconst : ∀ n : ℕ, x n = x 0 := fun n ↦ by
    rw [periodic_mod_ten hper10 n]; exact hinit_eq (n % 10) (Nat.mod_lt n (by decide))
  have hper1 : Function.Periodic x 1 := fun n ↦ by rw [hconst (n + 1), hconst n]
  exact ⟨hconst, hper1, (hx.minimalPeriod_delayStep_eq_iff Nat.one_pos).mpr
    ⟨hper1, fun d hd0 hd1 ↦ by omega⟩⟩

/-- The Figure 4 trajectory (`A = 2, B = -1, init = fun _ ↦ 1`) is constant and `1`-periodic. -/
theorem fig4_periodic_one :
    Function.Periodic (Dynamics.delayOrbit (constTenthOp 2 (-1)) (fun _ : Fin 10 ↦ (1 : ℝ))) 1 :=
  (constTenthSol_periodic_one (by norm_num) (by norm_num)
    (Dynamics.isDelaySolution_delayOrbit (constTenthOp 2 (-1)) (fun _ : Fin 10 ↦ (1 : ℝ)))
    fun _ hi ↦ by rw [Dynamics.delayOrbit_lt _ _ hi]; norm_num).2.1

/-- The Figure 4 constant initial state `fun _ ↦ 1` has minimal period `1` under
`Dynamics.delayStep (constTenthOp 2 (-1))`. -/
theorem fig4_minimalPeriod_one :
    Function.minimalPeriod (Dynamics.delayStep (constTenthOp 2 (-1)))
      (fun _ : Fin 10 ↦ (1 : ℝ)) = 1 := by
  have hinit : (fun i : Fin 10 ↦
      Dynamics.delayOrbit (constTenthOp 2 (-1)) (fun _ : Fin 10 ↦ (1 : ℝ)) i.1) =
      fun _ : Fin 10 ↦ (1 : ℝ) :=
    funext fun i ↦ Dynamics.delayOrbit_coe _ _ i
  have hmp := (constTenthSol_periodic_one (by norm_num) (by norm_num)
    (Dynamics.isDelaySolution_delayOrbit (constTenthOp 2 (-1)) (fun _ : Fin 10 ↦ (1 : ℝ)))
    fun _ hi ↦ by rw [Dynamics.delayOrbit_lt _ _ hi]; norm_num).2.2
  rwa [hinit] at hmp

/-- In Figure 5 (`A = 3, B = -1, init = fun _ ↦ 1`), the `10`-th iterate equals `1/2 ≠ 1`. -/
theorem fig5_term_ten :
    Dynamics.delayOrbit (constTenthOp 3 (-1)) (fun _ : Fin 10 ↦ (1 : ℝ)) 10 = 1 / 2 := by
  rw [delayOrbit_constTenthOp_ten, constTenthOp_const]; norm_num

/-- Negative benchmark for Figure 5 (`A = 3, B = -1, init = fun _ ↦ 1`): the trajectory is not
`1`-periodic. -/
theorem fig5_not_periodic_one :
    ¬ Function.Periodic
      (Dynamics.delayOrbit (constTenthOp 3 (-1)) (fun _ : Fin 10 ↦ (1 : ℝ))) 1 := by
  intro hper
  have h010 : Dynamics.delayOrbit (constTenthOp 3 (-1)) (fun _ : Fin 10 ↦ (1 : ℝ)) 10 =
      Dynamics.delayOrbit (constTenthOp 3 (-1)) (fun _ : Fin 10 ↦ (1 : ℝ)) 0 := by
    simpa using hper.nat_mul 10 0
  have hy0 : Dynamics.delayOrbit (constTenthOp 3 (-1)) (fun _ : Fin 10 ↦ (1 : ℝ)) 0 = 1 := by
    rw [Dynamics.delayOrbit_lt _ _ (by decide)]
  rw [fig5_term_ten, hy0] at h010; norm_num at h010

end PeriodOne

/-! ### 5. Non-hyperbolic origin and equilibrium uniqueness for $A = 1$ -/

section OriginAndAOne

private lemma sum_charpoly_proj0 (c : ℝ) :
    (∑ j : Fin 10, Polynomial.C ((c • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 10 ↦ ℝ) 0) (Pi.single j 1)) * Polynomial.X ^ (j : ℕ)) =
      Polynomial.C c := by
  simp only [Fin.sum_univ_succ, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Fin.val_zero, Fin.val_succ, pow_zero, mul_one, Pi.single_eq_same]
  norm_num [Pi.single_apply]

private lemma constTenthOp_const_hasFDerivAt (A B c : ℝ) (hD : A + B * c ^ 5 ≠ 0) :
    HasFDerivAt (constTenthOp A B)
      ((A + B * c ^ 5)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ) 0 -
        (c * B * c ^ 4 / (A + B * c ^ 5) ^ 2) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ) 0 +
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ) 2 +
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ) 4 +
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ) 6 +
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ) 8))
      (fun _ : Fin 10 ↦ c) := by
  let u : Fin 10 → ℝ := fun _ ↦ c
  let p : Fin 10 → (Fin 10 → ℝ) →L[ℝ] ℝ := fun j ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ) j
  have hp : ∀ j : Fin 10, HasFDerivAt (fun v : Fin 10 → ℝ ↦ v j) (p j) u := fun j ↦
    (p j).hasFDerivAt
  have hprod : HasFDerivAt (fun v : Fin 10 → ℝ ↦ v 0 * v 2 * v 4 * v 6 * v 8)
      ((c ^ 4) • (p 0 + p 2 + p 4 + p 6 + p 8)) u := by
    refine (((((hp 0).mul (hp 2)).mul (hp 4)).mul (hp 6)).mul (hp 8)).congr_fderiv ?_
    ext z
    simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.mul_apply,
      smul_eq_mul, p, u]
    ring
  have hg : HasFDerivAt (fun v : Fin 10 → ℝ ↦ A + B * (v 0 * v 2 * v 4 * v 6 * v 8))
      ((B * c ^ 4) • (p 0 + p 2 + p 4 + p 6 + p 8)) u :=
    ((hprod.const_mul B).const_add A).congr_fderiv (by rw [smul_smul])
  have hgu : A + B * (u 0 * u 2 * u 4 * u 6 * u 8) = A + B * c ^ 5 := by dsimp [u]; ring
  have hinv_at := (hasFDerivAt_inv (by rw [hgu]; exact hD)).comp u hg
  have hfun : constTenthOp A B =
      fun v : Fin 10 → ℝ ↦ v 0 * (A + B * (v 0 * v 2 * v 4 * v 6 * v 8))⁻¹ := by
    ext v; simp [constTenthOp_apply, div_eq_mul_inv]
  rw [hfun]
  refine ((hp 0).mul hinv_at).congr_fderiv ?_
  ext z
  simp only [sub_apply, add_apply, smul_apply, Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, p, u]
  rw [hgu]; ring

/-- For any $A \ne 0$ and $B \in \mathbb{R}$, `constTenthOp A B` has Fréchet derivative
`(1 / A) • proj 0` at `0 : Fin 10 → ℝ`. -/
theorem constTenthOp_hasFDerivAt_zero {A : ℝ} (hA : A ≠ 0) (B : ℝ) :
    HasFDerivAt (constTenthOp A B)
      ((1 / A) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ) 0) 0 := by
  have h := constTenthOp_const_hasFDerivAt A B 0 (by simpa using hA)
  have h0 : (fun _ : Fin 10 ↦ (0 : ℝ)) = 0 := funext fun _ ↦ by simp
  rw [← h0]; simpa [one_div] using h

/-- At `0`, the characteristic polynomial of the linearized shift map for `constTenthOp A B`
equals $X^{10} - C(1 / A)$. -/
theorem constTenthOp_zero_charpoly (A : ℝ) :
    (LinearMap.toMatrix' (Dynamics.delayStepLinear
      ((1 / A) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ) 0)).toLinearMap
    ).charpoly = Polynomial.X ^ 10 - Polynomial.C (1 / A) := by
  rw [Dynamics.charpoly_toMatrix'_delayStepLinear, sum_charpoly_proj0]

/-- For $A = 1$, every complex root of $X^{10} - 1$ is a $10$-th root of unity and has modulus `1`.
-/
theorem constTenthOp_one_zero_charpoly_roots (μ : ℂ) :
    (Polynomial.aeval μ (Polynomial.X ^ 10 - (1 : Polynomial ℝ)) = 0 ↔ μ ^ 10 = 1) ∧
      (Polynomial.aeval μ (Polynomial.X ^ 10 - (1 : Polynomial ℝ)) = 0 → ‖μ‖ = 1) := by
  have hiff : Polynomial.aeval μ (Polynomial.X ^ 10 - (1 : Polynomial ℝ)) = 0 ↔ μ ^ 10 = 1 := by
    simp [sub_eq_zero]
  refine ⟨hiff, fun hroot ↦ ?_⟩
  have hnorm_pow : ‖μ‖ ^ 10 = 1 := by rw [← norm_pow, hiff.mp hroot, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg μ) (by decide)).mp hnorm_pow

/-- For $A = 1$ and arbitrary $B \in \mathbb{R}$, `0` is a non-hyperbolic fixed point of
`Dynamics.delayStep (constTenthOp 1 B)` (witnessed by `1 : ℂ`). -/
theorem constTenthOp_one_zero_isNonHyperbolicFixedPt (B : ℝ) :
    IsNonHyperbolicFixedPt (Dynamics.delayStep (constTenthOp 1 B)) 0 := by
  refine isNonHyperbolicFixedPt_delayStep_of_charpoly_root_norm_eq_one (xstar := (0 : ℝ))
    (by simp) (constTenthOp_hasFDerivAt_zero one_ne_zero B) ⟨(1 : ℂ), norm_one, ?_⟩
  rw [sum_charpoly_proj0]; simp

/-- Repaired diagonal equilibrium uniqueness for $A = 1$: when $B \ne 0$, a constant tuple
`fun _ ↦ c` is an equilibrium of `constTenthOp 1 B` if and only if $c = 0$. -/
theorem constTenthOp_one_const_fixedPt_iff {B : ℝ} (hB : B ≠ 0) {c : ℝ} :
    constTenthOp 1 B (fun _ ↦ c) = c ↔ c = 0 := by
  constructor
  · intro hc; rw [constTenthOp_const] at hc; by_contra hc0
    have hden : 1 + B * c ^ 5 ≠ 0 := fun h0 ↦ hc0 (by rw [h0, div_zero] at hc; exact hc.symm)
    have hmul := (div_eq_iff hden).mp hc
    exact mul_ne_zero (mul_ne_zero hc0 hB) (pow_ne_zero 5 hc0) (by linarith : c * B * c ^ 5 = 0)
  · rintro rfl; simp

/-- Repaired state-space equilibrium uniqueness for $A = 1$: when $B \ne 0$, `0` is the unique
fixed point of `Dynamics.delayStep (constTenthOp 1 B)`. -/
theorem constTenthOp_one_fixedPt_iff_eq_zero {B : ℝ} (hB : B ≠ 0) {u : Fin 10 → ℝ} :
    Dynamics.delayStep (constTenthOp 1 B) u = u ↔ u = 0 := by
  change Function.IsFixedPt (Dynamics.delayStep (constTenthOp 1 B)) u ↔ u = 0
  rw [Dynamics.isFixedPt_delayStep_iff]
  constructor
  · rintro ⟨c, rfl, hfc⟩; rw [(constTenthOp_one_const_fixedPt_iff hB).mp hfc]; rfl
  · rintro rfl; exact ⟨0, rfl, by simp⟩

/-- Counterexample showing necessity of $B \ne 0$ for equilibrium uniqueness when $A = 1$: for
$B = 0$, `fun _ ↦ 1` is a nonzero fixed point of `Dynamics.delayStep (constTenthOp 1 0)`. -/
theorem constTenthOp_one_zero_exists_nonzero_fixedPt :
    ∃ u : Fin 10 → ℝ, u ≠ 0 ∧ Dynamics.delayStep (constTenthOp 1 0) u = u := by
  refine ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congr_fun h 0), ?_⟩
  change Function.IsFixedPt (Dynamics.delayStep (constTenthOp 1 0)) (fun _ ↦ 1)
  rw [Dynamics.isFixedPt_delayStep_const_iff, constTenthOp_const]; norm_num

end OriginAndAOne

/-! ### 6. Stability of `0` (`|A| > 1`) and nonzero equilibria -/

section StabilityAndNonzeroEquilibria

private lemma constTenthOp_zero_charpoly_roots_lt_one {A : ℝ} (hA : 1 < |A|) (μ : ℂ)
    (hμ : Polynomial.aeval μ (Polynomial.X ^ 10 - ∑ j : Fin 10,
      Polynomial.C (((1 / A) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ) 0)
        (Pi.single j 1)) * Polynomial.X ^ (j : ℕ)) = 0) :
    ‖μ‖ < 1 := by
  rw [sum_charpoly_proj0] at hμ
  simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at hμ
  have hnorm_pow : ‖μ‖ ^ 10 = |1 / A| := by
    rw [← norm_pow, sub_eq_zero.mp hμ]
    change ‖((1 / A : ℝ) : ℂ)‖ = |1 / A|
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hlt1 : ‖μ‖ ^ 10 < 1 := by
    rw [hnorm_pow, abs_div, abs_one, div_lt_one (lt_trans zero_lt_one hA)]; exact hA
  by_contra! hge
  have h1 : 1 ≤ ‖μ‖ ^ 10 := one_le_pow₀ hge
  linarith

/-- For $|A| > 1$ and arbitrary $B \in \mathbb{R}$, `0` is a hyperbolic fixed point of
`Dynamics.delayStep (constTenthOp A B)`. -/
theorem constTenthOp_zero_isHyperbolicFixedPt {A : ℝ} (hA : 1 < |A|) (B : ℝ) :
    IsHyperbolicFixedPt (Dynamics.delayStep (constTenthOp A B)) 0 :=
  isHyperbolicFixedPt_delayStep_of_charpoly_roots_lt_one (xstar := (0 : ℝ))
    (by simp) (constTenthOp_hasFDerivAt_zero (abs_pos.mp (lt_trans zero_lt_one hA)) B)
    (constTenthOp_zero_charpoly_roots_lt_one hA)

/-- For $|A| > 1$ and arbitrary $B \in \mathbb{R}$, `0` is discrete-time locally asymptotically
stable under `Dynamics.delayStep (constTenthOp A B)`. -/
theorem constTenthOp_zero_isDiscreteLocallyAsymptoticallyStable {A : ℝ} (hA : 1 < |A|) (B : ℝ) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (Dynamics.delayStep (constTenthOp A B)) 0 :=
  Dynamics.isDiscreteLocallyAsymptoticallyStable_delayStep_of_charpoly_roots_lt_one
    (xstar := (0 : ℝ)) (by simp)
    (constTenthOp_hasFDerivAt_zero (abs_pos.mp (lt_trans zero_lt_one hA)) B)
    (constTenthOp_zero_charpoly_roots_lt_one hA)

/-- Any nonzero diagonal equilibrium $\bar{x} \ne 0$ of `constTenthOp A B` satisfies
$A + B \bar{x}^5 = 1$. -/
theorem constTenthOp_nonzero_fixedPt_eq {A B xbar : ℝ} (hxbar : xbar ≠ 0)
    (hfix : constTenthOp A B (fun _ ↦ xbar) = xbar) : A + B * xbar ^ 5 = 1 := by
  rw [constTenthOp_const] at hfix
  have hden : A + B * xbar ^ 5 ≠ 0 := fun h0 ↦ hxbar (by rw [h0, div_zero] at hfix; exact hfix.symm)
  exact mul_right_cancel₀ hxbar (by linarith [(div_eq_iff hden).mp hfix])

/-- Linearization functional $L(z) = A z_0 + (A - 1)(z_2 + z_4 + z_6 + z_8)$ of `constTenthOp A B`
at any nonzero diagonal equilibrium $\bar{x}$. -/
noncomputable def constTenthNonzeroLinear (A : ℝ) : (Fin 10 → ℝ) →L[ℝ] ℝ :=
  A • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ) 0 +
    (A - 1) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ) 2 +
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ) 4 +
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ) 6 +
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ) 8)

/-- Definitional unfolding of `constTenthNonzeroLinear`. -/
theorem constTenthNonzeroLinear_def (A : ℝ) :
    constTenthNonzeroLinear A =
      A • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ) 0 +
        (A - 1) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ) 2 +
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ) 4 +
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ) 6 +
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ) 8) := by rfl

@[simp, grind =] theorem constTenthNonzeroLinear_apply (A : ℝ) (z : Fin 10 → ℝ) :
    constTenthNonzeroLinear A z = A * z 0 + (A - 1) * (z 2 + z 4 + z 6 + z 8) := by
  rw [constTenthNonzeroLinear_def]
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]

/-- At any nonzero diagonal equilibrium `fun _ ↦ xbar` of `constTenthOp A B`, the Fréchet
derivative of `constTenthOp A B` is `constTenthNonzeroLinear A`. -/
theorem constTenthOp_nonzero_hasFDerivAt {A B xbar : ℝ} (hxbar : xbar ≠ 0)
    (hfix : constTenthOp A B (fun _ ↦ xbar) = xbar) :
    HasFDerivAt (constTenthOp A B) (constTenthNonzeroLinear A) (fun _ ↦ xbar) := by
  have hfix_eq := constTenthOp_nonzero_fixedPt_eq hxbar hfix
  have h := constTenthOp_const_hasFDerivAt A B xbar (by rw [hfix_eq]; exact one_ne_zero)
  refine h.congr_fderiv ?_
  ext z
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
    constTenthNonzeroLinear_apply, smul_eq_mul]
  rw [hfix_eq, inv_one, one_pow, div_one]
  have hB5 : B * xbar ^ 5 = 1 - A := by linarith
  calc 1 * z 0 - xbar * B * xbar ^ 4 * (z 0 + z 2 + z 4 + z 6 + z 8)
      = z 0 - (B * xbar ^ 5) * (z 0 + z 2 + z 4 + z 6 + z 8) := by ring
    _ = A * z 0 + (A - 1) * (z 2 + z 4 + z 6 + z 8) := by rw [hB5]; ring

/-- Exact characteristic polynomial `\eqref{charaanot1}` of
`delayStepLinear (constTenthNonzeroLinear A)`. -/
theorem charpoly_constTenthNonzeroLinear (A : ℝ) :
    (LinearMap.toMatrix' (Dynamics.delayStepLinear (constTenthNonzeroLinear A)).toLinearMap
    ).charpoly =
      Polynomial.X ^ 10 - Polynomial.C (A - 1) * Polynomial.X ^ 8 -
        Polynomial.C (A - 1) * Polynomial.X ^ 6 - Polynomial.C (A - 1) * Polynomial.X ^ 4 -
        Polynomial.C (A - 1) * Polynomial.X ^ 2 - Polynomial.C A := by
  rw [Dynamics.charpoly_toMatrix'_delayStepLinear]
  have hsum : (∑ j : Fin 10, Polynomial.C (constTenthNonzeroLinear A (Pi.single j 1)) *
      Polynomial.X ^ (j : ℕ)) =
      Polynomial.C A + Polynomial.C (A - 1) * Polynomial.X ^ 2 +
        Polynomial.C (A - 1) * Polynomial.X ^ 4 + Polynomial.C (A - 1) * Polynomial.X ^ 6 +
        Polynomial.C (A - 1) * Polynomial.X ^ 8 := by
    simp only [Fin.sum_univ_succ, constTenthNonzeroLinear_apply, Fin.val_zero, Fin.val_succ,
      pow_zero, mul_one, Pi.single_apply]
    norm_num; ring
  rw [hsum]; ring

/-- Polynomial factorization `\eqref{charaanot1}` (`L539`):
$(1 - X^2) \chi(\lambda) = (1 - X^{10})(X^2 - A)$. -/
theorem constTenthNonzeroCharpoly_factorization (A : ℝ) :
    (1 - Polynomial.X ^ 2) *
      (LinearMap.toMatrix' (Dynamics.delayStepLinear (constTenthNonzeroLinear A)).toLinearMap
      ).charpoly =
      (1 - Polynomial.X ^ 10) * (Polynomial.X ^ 2 - Polynomial.C A) := by
  rw [charpoly_constTenthNonzeroLinear A]; simp only [map_sub, map_one]; ring

/-- The fifth root of unity $\exp(2\pi i / 5)$ has modulus `1` and is a root of the
characteristic polynomial `\eqref{charaanot1}` for every $A \in \mathbb{R}$. -/
theorem constTenthNonzeroCharpoly_root_exp (A : ℝ) :
    ‖Complex.exp (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I)‖ = 1 ∧
      Polynomial.aeval (Complex.exp (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I))
        (LinearMap.toMatrix' (Dynamics.delayStepLinear (constTenthNonzeroLinear A)).toLinearMap
        ).charpoly = 0 := by
  let μ : ℂ := Complex.exp (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I)
  have hnorm : ‖μ‖ = 1 := by dsimp [μ]; rw [Complex.norm_exp]; simp
  have hpow5 : μ ^ 5 = 1 := by
    dsimp [μ]; rw [← Complex.exp_nat_mul]
    rw [show ((5 : ℕ) : ℂ) * (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) =
      2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_two_pi_mul_I]
  have hpow10 : μ ^ 10 = 1 := by rw [show (10 : ℕ) = 5 * 2 by decide, pow_mul, hpow5, one_pow]
  have hsq_ne : μ ^ 2 ≠ 1 := fun hsq ↦ by
    have him := congrArg Complex.im hsq
    have hmu2 : μ ^ 2 = Complex.exp (((4 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by
      dsimp [μ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [hmu2, Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
    have hsin_pos : 0 < Real.sin (4 * Real.pi / 5) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    linarith
  have hfac := congrArg (Polynomial.aeval μ) (constTenthNonzeroCharpoly_factorization A)
  simp only [map_mul, map_sub, map_one, map_pow, Polynomial.aeval_X, hpow10, sub_self,
    zero_mul] at hfac
  exact ⟨hnorm, (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hsq_ne.symm)⟩

/-- Every nonzero diagonal equilibrium `fun _ ↦ xbar` (`xbar ≠ 0`) of `constTenthOp A B` is a
non-hyperbolic fixed point of `Dynamics.delayStep (constTenthOp A B)`. -/
theorem constTenthOp_nonzero_isNonHyperbolicFixedPt {A B xbar : ℝ} (hxbar : xbar ≠ 0)
    (hfix : constTenthOp A B (fun _ ↦ xbar) = xbar) :
    IsNonHyperbolicFixedPt (Dynamics.delayStep (constTenthOp A B)) (fun _ ↦ xbar) := by
  obtain ⟨hnorm, hroot⟩ := constTenthNonzeroCharpoly_root_exp A
  rw [Dynamics.charpoly_toMatrix'_delayStepLinear] at hroot
  exact isNonHyperbolicFixedPt_delayStep_of_charpoly_root_norm_eq_one hfix
    (constTenthOp_nonzero_hasFDerivAt hxbar hfix) ⟨_, hnorm, hroot⟩

/-- State-space form of non-hyperbolicity for nonzero equilibria: every nonzero fixed point
`u ≠ 0` of `Dynamics.delayStep (constTenthOp A B)` is non-hyperbolic. -/
theorem constTenthOp_nonzero_state_isNonHyperbolicFixedPt {A B : ℝ} {u : Fin 10 → ℝ}
    (hu : u ≠ 0) (hfix : Dynamics.delayStep (constTenthOp A B) u = u) :
    IsNonHyperbolicFixedPt (Dynamics.delayStep (constTenthOp A B)) u := by
  have hfix' : Function.IsFixedPt (Dynamics.delayStep (constTenthOp A B)) u := hfix
  obtain ⟨xbar, rfl, hxbar_fix⟩ := Dynamics.isFixedPt_delayStep_iff.mp hfix'
  have hxbar_ne : xbar ≠ 0 := fun h0 ↦ hu (funext fun _ ↦ h0)
  exact constTenthOp_nonzero_isNonHyperbolicFixedPt hxbar_ne hxbar_fix

/-- Non-vacuity witness for nonzero non-hyperbolic equilibria: for any $A \ne 1$ and $B \ne 0$,
there exists $\bar{x} \ne 0$ that is an equilibrium of `constTenthOp A B` and a non-hyperbolic
fixed point of `Dynamics.delayStep (constTenthOp A B)`. -/
theorem constTenthOp_exists_nonzero_nonHyperbolicFixedPt {A B : ℝ} (hA : A ≠ 1) (hB : B ≠ 0) :
    ∃ xbar : ℝ, xbar ≠ 0 ∧ constTenthOp A B (fun _ ↦ xbar) = xbar ∧
      IsNonHyperbolicFixedPt (Dynamics.delayStep (constTenthOp A B))
        (fun _ ↦ xbar) := by
  let t : ℝ := (1 - A) / B
  have ht_ne : t ≠ 0 := div_ne_zero (sub_ne_zero.mpr hA.symm) hB
  let xbar : ℝ := if 0 ≤ t then t ^ (1 / 5 : ℝ) else -((-t) ^ (1 / 5 : ℝ))
  have hpow5 : xbar ^ 5 = t := by
    dsimp [xbar]; split_ifs with ht
    · rw [← Real.rpow_natCast (t ^ (1 / 5 : ℝ)) 5, ← Real.rpow_mul ht]; norm_num
    · have hneg : 0 ≤ -t := by linarith
      rw [Odd.neg_pow (by decide : Odd 5), ← Real.rpow_natCast ((-t) ^ (1 / 5 : ℝ)) 5,
        ← Real.rpow_mul hneg]
      norm_num
  have hxbar_ne : xbar ≠ 0 := fun h0 ↦
    ht_ne (by rw [h0, zero_pow (by decide)] at hpow5; exact hpow5.symm)
  have hfix : constTenthOp A B (fun _ ↦ xbar) = xbar := by
    rw [constTenthOp_const, hpow5]
    rw [show A + B * t = 1 by dsimp [t]; rw [mul_div_cancel₀ _ hB]; ring, div_one]
  exact ⟨xbar, hxbar_ne, hfix, constTenthOp_nonzero_isNonHyperbolicFixedPt hxbar_ne hfix⟩

end StabilityAndNonzeroEquilibria

end Papers.arxiv_2409_19244
