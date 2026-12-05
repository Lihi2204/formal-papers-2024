module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ognyan Kounchev, Hermann Render, and Tsvetomir Tsachev, "Inequalities for exponential polynomials
with applications to moment sequences", arXiv:2409.18136 (arXiv:2409.18136v1),
https://arxiv.org/abs/2409.18136v1 (DOI: https://doi.org/10.4310/arkiv.2026.v64.n2.a5).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2409_18136.Basic
public import Papers.arxiv_2409_18136.ConvolutionAndMain
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Papers.arxiv_2409_18136.Basis
import Papers.arxiv_2409_18136.ExtendedChebyshev
import Papers.arxiv_2409_18136.Monotonicity

/-!
# Source Statement Discrepancy Counterexamples for `arXiv:2409.18136v1`

Formal counterexamples on genuine exponential-polynomial and Borel-measure carriers refuting the
exact unamended statements where `arXiv:2409.18136v1` omits side conditions or prints an
unshifted moment kernel. See `Papers/arxiv_2409_18136/README.md` (`## Formalization Notes`) for
details.

## Main declarations

- `Papers.arxiv_2409_18136.erratum_thmMain1_at_zero`,
  `Papers.arxiv_2409_18136.erratum_thmMain1_zero_params`:
  failure of strict inequality in `ThmMain1` (`main.tex:217-238`) at $x = 0$ and when
  $\Lambda_n = 0$.
- `Papers.arxiv_2409_18136.erratum_thmMain2_at_zero`,
  `Papers.arxiv_2409_18136.erratum_thmMain2_zero_params`,
  `Papers.arxiv_2409_18136.erratum_thmMain12plus_at_zero`,
  `Papers.arxiv_2409_18136.erratum_thmMain12plus_zero_params`:
  failure of positive definiteness in `ThmMain2` (`main.tex:242-267`) and `ThmMain12plus`
  (`main.tex:541-568`) at $x = 0$ and when $\Lambda_n = 0$ for $k \ge 1$.
- `Papers.arxiv_2409_18136.erratum_thmMain3_unshifted_moments`:
  counterexample showing `ThmMain3` (`main.tex:271-283`) requires $(t - a)^k$ rather than $t^k$
  when $a \ne 0$.
- `Papers.arxiv_2409_18136.erratum_example0_det_right_endpoint`,
  `Papers.arxiv_2409_18136.erratum_example0_secondDeriv_right_endpoint`:
  vanishing at the right endpoints in `Example0` (`main.tex:516-536`).
- `Papers.arxiv_2409_18136.erratum_thmMain4_n_zero`,
  `Papers.arxiv_2409_18136.erratum_thmMain4_n_one`,
  `Papers.arxiv_2409_18136.erratum_thmMain4_zero_params`,
  `Papers.arxiv_2409_18136.erratum_thmMain4_outside_Icc`:
  counterexamples to `ThmMain4` (`main.tex:686-697`) when $n = 0$, $n = 1$, $\Lambda_n = 0$, or
  $x > B$.
- `Papers.arxiv_2409_18136.erratum_prop4_n_one_zero_params`:
  counterexample to `Prop4` (`main.tex:807-816`) when $n = 1$ and $\Lambda_1 = (0, 0)$.

## Source correspondence

- `main.tex` (`arXiv:2409.18136v1`):
  - `ThmMain1` (`main.tex:217-238`), `ThmMain2` (`main.tex:242-267`), `ThmMain3`
    (`main.tex:271-283`), `Example0` (`main.tex:516-536`), `ThmMain12plus` (`main.tex:541-568`),
    `ThmMain4` (`main.tex:686-697`), and `Prop4` (`main.tex:807-816`).
-/

public section

namespace Papers.arxiv_2409_18136

open scoped BigOperators
open Matrix MeasureTheory

private theorem hasDerivAt_ofReal (u : ℝ) : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 u :=
  Complex.ofRealCLM.hasDerivAt (x := u)

/-! ### `ThmMain1` counterexamples (`main.tex:217-238`) -/

section ErratumThmMain1

/-- Counterexample to strict `>` at $x = 0$ in `ThmMain1` (`main.tex:217-238`): even when
$\Lambda_n \ne 0$ ($n = 1$, $\Lambda_1 = (0, 1)$, $B = 1$, $R = 1$), equality holds at $x = 0$. -/
theorem erratum_thmMain1_at_zero :
    ¬ ∀ (n : ℕ) (Λ : Fin (n + 1) → ℂ) (B : ℝ),
      Λ ≠ 0 → 0 < B →
      (∀ t : ℝ, (fundamentalFun Λ t).im = 0) →
      (∀ t ∈ Set.Icc 0 B, 0 ≤ (iteratedDeriv (n + 1) (fundamentalFun Λ) t).re) →
      ∀ R : Polynomial ℝ, R ≠ 0 → R.natDegree ≤ n →
        (∀ t ∈ Set.Icc 0 B, 0 ≤ R.eval t) →
        ∀ x ∈ Set.Icc 0 B,
          R.eval x < ∑ k : Fin (n + 1),
            R.coeff k.val * ((Nat.factorial k.val : ℝ) *
              (iteratedDeriv (n - k.val) (fundamentalFun Λ) x).re) := by
  intro hall
  let Λ : Fin 2 → ℂ := Complex.ofReal ∘ ![0, 1]
  have hΛ : Λ ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 1
    simp [Λ] at h1
  have hreal : ∀ t : ℝ, (fundamentalFun Λ t).im = 0 :=
    fun t ↦ fundamentalFun_im_eq_zero_of_conj ⟨Equiv.refl _, fun j ↦ by fin_cases j <;> simp [Λ]⟩ t
  have hphi_eq : fundamentalFun Λ = fun t : ℝ ↦ Complex.exp (t : ℂ) - 1 := by
    let g : ℝ → ℂ := fun t ↦ Complex.exp (t : ℂ) - 1
    have hgc : ContDiff ℝ ⊤ g :=
      (Complex.contDiff_exp.comp Complex.ofRealCLM.contDiff).sub contDiff_const
    have hd : ∀ t : ℝ, HasDerivAt g (Complex.exp (t : ℂ)) t := fun t ↦ by
      change HasDerivAt (fun x : ℝ ↦ Complex.exp (x : ℂ) - 1) (Complex.exp (t : ℂ)) t
      convert ((hasDerivAt_ofReal t).cexp).sub_const (1 : ℂ) using 1
      ring
    have hstep1 : expDiffStep 1 g = fun _ : ℝ ↦ (1 : ℂ) := by
      ext t
      rw [expDiffStep_def, (hd t).deriv]
      simp [g]
    have hLop : expDiffOp Λ g = 0 := by
      rw [expDiffOp_succ]
      have hlast : Λ (Fin.last 1) = 1 := by simp [Λ]
      have hinit : Fin.init Λ = ![0] := by ext i; fin_cases i; simp [Fin.init, Λ]
      rw [hlast, hinit, hstep1, expDiffOp_succ, expDiffOp_zero]
      ext t
      rw [expDiffStep_def, deriv_const]
      simp
    have hg0 : g 0 = 0 := by simp [g]
    have hdg0 : iteratedDeriv 1 g 0 = 1 := by rw [iteratedDeriv_one, (hd 0).deriv]; simp
    exact (fundamentalFun_unique (mem_expPolySpace_iff.mpr ⟨hgc, hLop⟩)
      (fun j hj ↦ by rw [Nat.lt_one_iff.mp hj]; simpa using hg0) hdg0).symm
  have hderiv2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (iteratedDeriv 2 (fundamentalFun Λ) t).re := by
    intro t _
    have hd2 : iteratedDeriv 2 (fundamentalFun Λ) = fun u : ℝ ↦ Complex.exp (u : ℂ) := by
      have hd1 : iteratedDeriv 1 (fundamentalFun Λ) = fun u : ℝ ↦ Complex.exp (u : ℂ) := by
        ext u
        rw [iteratedDeriv_one, hphi_eq]
        simpa using (((hasDerivAt_ofReal u).cexp).sub_const (1 : ℂ)).deriv
      ext u
      rw [iteratedDeriv_succ, hd1]
      simpa using ((hasDerivAt_ofReal u).cexp).deriv
    rw [hd2]
    dsimp only
    rw [← Complex.ofReal_exp, Complex.ofReal_re]
    exact (Real.exp_pos t).le
  have hlt := hall 1 Λ 1 hΛ zero_lt_one hreal hderiv2 1 one_ne_zero (by simp)
    (fun _ _ ↦ by simp) 0 ⟨le_rfl, zero_le_one⟩
  rw [Fin.sum_univ_two] at hlt
  simp [iteratedDeriv_fundamentalFun_zero_self] at hlt

/-- Counterexample to strict `>` on $(0, B]$ when $\Lambda_n = 0$ in `ThmMain1`
(`main.tex:217-238`): for $n = 1$, $\Lambda_1 = (0, 0)$, $B = 1$, $R = 1$, and $x = 1 \in (0, 1]$,
equality holds. -/
theorem erratum_thmMain1_zero_params :
    ¬ ∀ (n : ℕ) (Λ : Fin (n + 1) → ℂ) (B : ℝ),
      0 < B →
      (∀ t : ℝ, (fundamentalFun Λ t).im = 0) →
      (∀ t ∈ Set.Icc 0 B, 0 ≤ (iteratedDeriv (n + 1) (fundamentalFun Λ) t).re) →
      ∀ R : Polynomial ℝ, R ≠ 0 → R.natDegree ≤ n →
        (∀ t ∈ Set.Icc 0 B, 0 ≤ R.eval t) →
        ∀ x ∈ Set.Ioc 0 B,
          R.eval x < ∑ k : Fin (n + 1),
            R.coeff k.val * ((Nat.factorial k.val : ℝ) *
              (iteratedDeriv (n - k.val) (fundamentalFun Λ) x).re) := by
  intro hall
  let Λ : Fin 2 → ℂ := 0
  have hreal : ∀ t : ℝ, (fundamentalFun Λ t).im = 0 := fun t ↦ by
    rw [fundamentalFun_zero_params]; simp
  have hderiv2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (iteratedDeriv 2 (fundamentalFun Λ) t).re :=
    fun t _ ↦ by
      have h0 : iteratedDeriv 2 (fundamentalFun Λ) t = 0 :=
        (iteratedDeriv_succ_fundamentalFun_eq_zero_iff Λ).mpr rfl t
      rw [h0, Complex.zero_re]
  have hlt := hall 1 Λ 1 zero_lt_one hreal hderiv2 1 one_ne_zero (by simp)
    (fun _ _ ↦ by simp) 1 ⟨zero_lt_one, le_rfl⟩
  have hnot := mt (polynomial_strict_ineq_iff Λ hreal hderiv2 (R := 1) one_ne_zero (by simp)
    (fun _ _ ↦ by simp) (x := 1) ⟨zero_le_one, le_rfl⟩).mp (by simp [Λ])
  exact hnot hlt

end ErratumThmMain1

/-! ### `ThmMain2` (`main.tex:242-267`) and `ThmMain12plus` (`main.tex:541-568`) counterexamples -/

section ErratumThmMain2

private theorem thirdDeriv_neg_one_zero_one (t : ℝ) :
    (iteratedDeriv 3 (fundamentalFun (Complex.ofReal ∘ ![-1, 0, 1] : Fin 3 → ℂ)) t).re =
      Real.sinh t := by
  let Λ : Fin 3 → ℂ := Complex.ofReal ∘ ![-1, 0, 1]
  let g : ℝ → ℂ :=
    fun u ↦ (1 / 2 : ℂ) * (Complex.exp (u : ℂ) + Complex.exp (-1 * (u : ℂ))) - 1
  have hd_pos : ∀ u : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.exp (s : ℂ)) (Complex.exp (u : ℂ)) u :=
    fun u ↦ by simpa using (hasDerivAt_ofReal u).cexp
  have hd_neg : ∀ u : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.exp (-1 * (s : ℂ)))
      (-1 * Complex.exp (-1 * (u : ℂ))) u := fun u ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -1 * (s : ℂ)) (-1 : ℂ) u := by
      simpa using (hasDerivAt_ofReal u).const_mul (-1 : ℂ)
    simpa [mul_comm] using hlin.cexp
  have hg_cont : ContDiff ℝ ⊤ g :=
    (contDiff_const.mul ((Complex.contDiff_exp.comp Complex.ofRealCLM.contDiff).add
      (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)))).sub
      contDiff_const
  have hdg : ∀ u : ℝ, HasDerivAt g
      ((1 / 2 : ℂ) * (Complex.exp (u : ℂ) - Complex.exp (-1 * (u : ℂ)))) u := fun u ↦ by
    convert (((hd_pos u).fun_add (hd_neg u)).const_mul (1 / 2 : ℂ)).sub_const (1 : ℂ) using 1
    ring
  have hdg2 : ∀ u : ℝ, HasDerivAt
      (fun s : ℝ ↦ (1 / 2 : ℂ) * (Complex.exp (s : ℂ) - Complex.exp (-1 * (s : ℂ))))
      ((1 / 2 : ℂ) * (Complex.exp (u : ℂ) + Complex.exp (-1 * (u : ℂ)))) u := fun u ↦ by
    convert ((hd_pos u).fun_sub (hd_neg u)).const_mul (1 / 2 : ℂ) using 1
    ring
  have hdg3 : ∀ u : ℝ, HasDerivAt
      (fun s : ℝ ↦ (1 / 2 : ℂ) * (Complex.exp (s : ℂ) + Complex.exp (-1 * (s : ℂ))))
      ((1 / 2 : ℂ) * (Complex.exp (u : ℂ) - Complex.exp (-1 * (u : ℂ)))) u := fun u ↦ by
    convert ((hd_pos u).fun_add (hd_neg u)).const_mul (1 / 2 : ℂ) using 1
    ring
  have hstep1 : expDiffStep 1 g = fun u : ℝ ↦ 1 - Complex.exp (-1 * (u : ℂ)) := by
    ext u
    rw [expDiffStep_def, (hdg u).deriv]
    simp only [g]
    ring
  have hstep2 : expDiffStep 0 (expDiffStep 1 g) = fun u : ℝ ↦ Complex.exp (-1 * (u : ℂ)) := by
    ext u
    rw [hstep1, expDiffStep_def, zero_mul, sub_zero]
    have hd_sub : HasDerivAt (fun s : ℝ ↦ (1 : ℂ) - Complex.exp (-1 * (s : ℂ)))
        (Complex.exp (-1 * (u : ℂ))) u := by
      convert (hasDerivAt_const u (1 : ℂ)).fun_sub (hd_neg u) using 1
      ring
    exact hd_sub.deriv
  have hstep3 : expDiffStep (-1) (expDiffStep 0 (expDiffStep 1 g)) = 0 := by
    ext u
    rw [hstep2, expDiffStep_def, (hd_neg u).deriv, Pi.zero_apply]
    ring
  have hLop : expDiffOp Λ g = 0 := by
    simpa [expDiffOp_succ, expDiffOp_zero, Λ, Fin.init] using hstep3
  have hd1_eq : iteratedDeriv 1 g =
      fun u : ℝ ↦ (1 / 2 : ℂ) * (Complex.exp (u : ℂ) - Complex.exp (-1 * (u : ℂ))) := by
    ext u; rw [iteratedDeriv_one]; exact (hdg u).deriv
  have hd2_eq : iteratedDeriv 2 g =
      fun u : ℝ ↦ (1 / 2 : ℂ) * (Complex.exp (u : ℂ) + Complex.exp (-1 * (u : ℂ))) := by
    ext u; rw [iteratedDeriv_succ, hd1_eq]; exact (hdg2 u).deriv
  have hd3_eq : iteratedDeriv 3 g =
      fun u : ℝ ↦ (1 / 2 : ℂ) * (Complex.exp (u : ℂ) - Complex.exp (-1 * (u : ℂ))) := by
    ext u; rw [iteratedDeriv_succ, hd2_eq]; exact (hdg3 u).deriv
  have hPhi_eq : fundamentalFun Λ = g := by
    refine (fundamentalFun_unique (mem_expPolySpace_iff.mpr ⟨hg_cont, hLop⟩) ?_ ?_).symm
    · intro j hj
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · simp [g]; norm_num
      · rw [hd1_eq]; simp
    · rw [hd2_eq]; simp; norm_num
  rw [show fundamentalFun (Complex.ofReal ∘ ![-1, 0, 1] : Fin 3 → ℂ) = g from hPhi_eq, hd3_eq]
  dsimp only
  have he1 : Complex.exp (t : ℂ) = ((Real.exp t : ℝ) : ℂ) := (Complex.ofReal_exp t).symm
  have he2 : Complex.exp (-1 * (t : ℂ)) = ((Real.exp (-t) : ℝ) : ℂ) := by
    rw [show -1 * (t : ℂ) = ((-t : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_exp]
  rw [he1, he2, Real.sinh_eq]
  have hcast : (1 / 2 : ℂ) * (((Real.exp t : ℝ) : ℂ) - ((Real.exp (-t) : ℝ) : ℂ)) =
      ((((Real.exp t - Real.exp (-t)) / 2 : ℝ) : ℂ)) := by
    push_cast; ring
  rw [hcast, Complex.ofReal_re]

/-- Counterexample to positive definiteness at $x = 0$ in `ThmMain2` (`main.tex:242-267`):
even when $\Lambda_n \ne 0$ ($n = 2$, $k = 1$, $\Lambda_2 = (-1, 0, 1)$, $B = 1$), $H_{2,1}(0)$ is
not positive definite. -/
theorem erratum_thmMain2_at_zero :
    ¬ ∀ (n k : ℕ) (Λ : Fin (n + 1) → ℂ) (B : ℝ),
      Λ ≠ 0 → 2 * k ≤ n → 0 < B →
      (∀ t : ℝ, (fundamentalFun Λ t).im = 0) →
      (∀ t ∈ Set.Icc 0 B, 0 ≤ (iteratedDeriv (n + 1) (fundamentalFun Λ) t).re) →
      ∀ x ∈ Set.Icc 0 B, (hankelMatrix Λ k x).PosDef := by
  intro hall
  let Λ : Fin 3 → ℂ := Complex.ofReal ∘ ![-1, 0, 1]
  have hΛ : Λ ≠ 0 := fun h0 ↦ by have h := congrFun h0 2; simp [Λ] at h
  have hreal : ∀ t : ℝ, (fundamentalFun Λ t).im = 0 := fun t ↦
    fundamentalFun_im_eq_zero_of_conj ⟨Equiv.refl _, fun j ↦ by fin_cases j <;> simp [Λ]⟩ t
  have hderiv3 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (iteratedDeriv 3 (fundamentalFun Λ) t).re :=
    fun t ht ↦ by
      rw [thirdDeriv_neg_one_zero_one, Real.sinh_eq]
      linarith [Real.exp_le_exp.mpr (show -t ≤ t by linarith [ht.1])]
  have hpd := hall 2 1 Λ 1 hΛ le_rfl zero_lt_one hreal hderiv3 0 ⟨le_rfl, zero_le_one⟩
  have hiff := (hankelMatrix_posDef_iff Λ (k := 1) le_rfl hreal hderiv3
    (x := 0) ⟨le_rfl, zero_le_one⟩).mp hpd
  simp at hiff

/-- Counterexample to positive definiteness on $(0, B]$ when $\Lambda_n = 0$ in `ThmMain2`
(`main.tex:242-267`): for $n = 2$, $k = 1$, $\Lambda_2 = 0$, $B = 1$, and $x = 1 \in (0, 1]$,
`hankelMatrix Λ 1 1` is not positive definite. -/
theorem erratum_thmMain2_zero_params :
    ¬ ∀ (n k : ℕ) (Λ : Fin (n + 1) → ℂ) (B : ℝ),
      2 * k ≤ n → 0 < B →
      (∀ t : ℝ, (fundamentalFun Λ t).im = 0) →
      (∀ t ∈ Set.Icc 0 B, 0 ≤ (iteratedDeriv (n + 1) (fundamentalFun Λ) t).re) →
      ∀ x ∈ Set.Ioc 0 B, (hankelMatrix Λ k x).PosDef := by
  intro hall
  let Λ : Fin 3 → ℂ := 0
  have hreal : ∀ t : ℝ, (fundamentalFun Λ t).im = 0 := fun t ↦ by
    rw [fundamentalFun_zero_params, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
      ← Complex.ofReal_div, Complex.ofReal_im]
  have hderiv3 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (iteratedDeriv 3 (fundamentalFun Λ) t).re :=
    fun t _ ↦ by
      rw [(iteratedDeriv_succ_fundamentalFun_eq_zero_iff Λ).mpr rfl t, Complex.zero_re]
  have hpd := hall 2 1 Λ 1 le_rfl zero_lt_one hreal hderiv3 1 ⟨zero_lt_one, le_rfl⟩
  have hiff := (hankelMatrix_posDef_iff Λ (k := 1) le_rfl hreal hderiv3
    (x := 1) ⟨zero_le_one, le_rfl⟩).mp hpd
  simp [Λ] at hiff

/-- Counterexample to positive definiteness at $x = 0$ in `ThmMain12plus` (`main.tex:541-568`):
for $n = 2$, $k = 1$, $\Lambda_2 = (-1, 0, 1) \ne 0$, and $[A, B] = [-1, 1]$,
$\Phi_{\Lambda_2}'''(t) = \sinh t$ is $\le 0$ on $[-1, 0]$ and $\ge 0$ on $[0, 1]$, yet
$H_{2,1}(0)$ is not positive definite. -/
theorem erratum_thmMain12plus_at_zero :
    ¬ ∀ (n k : ℕ) (Λ : Fin (n + 1) → ℂ) (A B : ℝ),
      Λ ≠ 0 → 2 * k ≤ n → A < 0 → 0 < B →
      (∀ t : ℝ, (fundamentalFun Λ t).im = 0) →
      (∀ t ∈ Set.Icc A 0, (iteratedDeriv (n + 1) (fundamentalFun Λ) t).re ≤ 0) →
      (∀ t ∈ Set.Icc 0 B, 0 ≤ (iteratedDeriv (n + 1) (fundamentalFun Λ) t).re) →
      ∀ x ∈ Set.Icc A B, (hankelMatrix Λ k x).PosDef := by
  intro hall
  let Λ : Fin 3 → ℂ := Complex.ofReal ∘ ![-1, 0, 1]
  have hΛ : Λ ≠ 0 := fun h0 ↦ by have h := congrFun h0 2; simp [Λ] at h
  have hreal : ∀ t : ℝ, (fundamentalFun Λ t).im = 0 := fun t ↦
    fundamentalFun_im_eq_zero_of_conj ⟨Equiv.refl _, fun j ↦ by fin_cases j <;> simp [Λ]⟩ t
  have hneg : ∀ t ∈ Set.Icc (-1 : ℝ) 0, (iteratedDeriv 3 (fundamentalFun Λ) t).re ≤ 0 :=
    fun t ht ↦ by
      rw [thirdDeriv_neg_one_zero_one, Real.sinh_eq]
      linarith [Real.exp_le_exp.mpr (show t ≤ -t by linarith [ht.2])]
  have hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (iteratedDeriv 3 (fundamentalFun Λ) t).re :=
    fun t ht ↦ by
      rw [thirdDeriv_neg_one_zero_one, Real.sinh_eq]
      linarith [Real.exp_le_exp.mpr (show -t ≤ t by linarith [ht.1])]
  have hpd := hall 2 1 Λ (-1) 1 hΛ le_rfl (by norm_num) zero_lt_one hreal hneg hpos 0
    ⟨by norm_num, zero_le_one⟩
  have hiff := (hankelMatrix_posDef_twoSided_iff Λ (k := 1) le_rfl (by norm_num) zero_lt_one
    hreal hneg hpos (x := 0) ⟨by norm_num, zero_le_one⟩).mp hpd
  simp at hiff

/-- Counterexample to positive definiteness on $[A, B] \setminus \{0\}$ when $\Lambda_n = 0$ in
`ThmMain12plus` (`main.tex:541-568`): for $n = 2$, $k = 1$, $\Lambda_2 = 0$, $[A, B] = [-1, 1]$,
and $x = 1 \ne 0$, `hankelMatrix Λ 1 1` is not positive definite. -/
theorem erratum_thmMain12plus_zero_params :
    ¬ ∀ (n k : ℕ) (Λ : Fin (n + 1) → ℂ) (A B : ℝ),
      2 * k ≤ n → A < 0 → 0 < B →
      (∀ t : ℝ, (fundamentalFun Λ t).im = 0) →
      (∀ t ∈ Set.Icc A 0, (iteratedDeriv (n + 1) (fundamentalFun Λ) t).re ≤ 0) →
      (∀ t ∈ Set.Icc 0 B, 0 ≤ (iteratedDeriv (n + 1) (fundamentalFun Λ) t).re) →
      ∀ x ∈ Set.Icc A B, x ≠ 0 → (hankelMatrix Λ k x).PosDef := by
  intro hall
  let Λ : Fin 3 → ℂ := 0
  have hreal : ∀ t : ℝ, (fundamentalFun Λ t).im = 0 := fun t ↦ by
    rw [fundamentalFun_zero_params, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
      ← Complex.ofReal_div, Complex.ofReal_im]
  have hneg : ∀ t ∈ Set.Icc (-1 : ℝ) 0, (iteratedDeriv 3 (fundamentalFun Λ) t).re ≤ 0 :=
    fun t _ ↦ by
      rw [(iteratedDeriv_succ_fundamentalFun_eq_zero_iff Λ).mpr rfl t, Complex.zero_re]
  have hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (iteratedDeriv 3 (fundamentalFun Λ) t).re :=
    fun t _ ↦ by
      rw [(iteratedDeriv_succ_fundamentalFun_eq_zero_iff Λ).mpr rfl t, Complex.zero_re]
  have hpd := hall 2 1 Λ (-1) 1 le_rfl (by norm_num) zero_lt_one hreal hneg hpos 1
    ⟨by norm_num, le_rfl⟩ one_ne_zero
  have hiff := (hankelMatrix_posDef_twoSided_iff Λ (k := 1) le_rfl (by norm_num) zero_lt_one
    hreal hneg hpos (x := 1) ⟨by norm_num, le_rfl⟩).mp hpd
  simp [Λ] at hiff

end ErratumThmMain2

/-! ### `ThmMain3` counterexample (`main.tex:271-283`) -/

section ErratumThmMain3

/-- Counterexample showing the body display of `ThmMain3` (`main.tex:271-283`) requires
$(t - a)^k$ rather than $t^k$: for $n = 1$, $\Lambda_1 = (-1, 1)$, $B = 2$, $[a, b] = [1, 2]$,
and $\mu = \delta_1$, no finite Borel measure $\nu$ supported on $[1, 2]$ satisfies
$\int_1^2 k!\, \Phi_{\Lambda_1}^{(1-k)}(x - 1)\, d\mu(x) = \int_1^2 t^k\, d\nu(t)$ for
$k = 0, 1$. -/
theorem erratum_thmMain3_unshifted_moments :
    ¬ ∀ (n : ℕ) (Λ : Fin (n + 1) → ℂ) (B : ℝ),
      0 < B →
      (∀ t : ℝ, (fundamentalFun Λ t).im = 0) →
      (∀ t ∈ Set.Icc 0 B, 0 ≤ (iteratedDeriv (n + 1) (fundamentalFun Λ) t).re) →
      ∀ (a b : ℝ), a ≤ b → b - a < B →
        ∀ μ : Measure ℝ, IsFiniteMeasure μ → μ.support ⊆ Set.Icc a b →
          ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ν.support ⊆ Set.Icc a b ∧
            ∀ k : Fin (n + 1),
              ∫ x in Set.Icc a b,
                  (Nat.factorial k.val : ℝ) *
                    (iteratedDeriv (n - k.val) (fundamentalFun Λ) (x - a)).re ∂μ =
                ∫ t in Set.Icc a b, t ^ k.val ∂ν := by
  intro hall
  let Λr : Fin 2 → ℝ := ![-1, 1]
  let Λ : Fin 2 → ℂ := Complex.ofReal ∘ Λr
  let μ : Measure ℝ := Measure.dirac 1
  have hsym : IsSymmetricFreq Λr := isSymmetricFreq_pair 1
  have hreal : ∀ t : ℝ, (fundamentalFun Λ t).im = 0 := fun t ↦
    fundamentalFun_im_eq_zero_of_conj ⟨Equiv.refl _, fun j ↦ by fin_cases j <;> simp [Λ, Λr]⟩ t
  have hderiv2 : ∀ t ∈ Set.Icc (0 : ℝ) 2, 0 ≤ (iteratedDeriv 2 (fundamentalFun Λ) t).re :=
    fun t ht ↦ iteratedDeriv_nonneg_of_symmetric Λr hsym 2 ht.1
  have hμ_supp : μ.support ⊆ Set.Icc (1 : ℝ) 2 :=
    Measure.support_subset_of_isClosed isClosed_Icc (ae_iff.mpr (by simp [μ]))
  obtain ⟨ν, _, _, hmom⟩ := hall 1 Λ 2 two_pos hreal hderiv2 1 2 (by norm_num) (by norm_num)
    μ inferInstance hμ_supp
  have hk0 : ∫ x in Set.Icc (1 : ℝ) 2,
      (Nat.factorial 0 : ℝ) * (iteratedDeriv (1 - 0) (fundamentalFun Λ) (x - 1)).re ∂μ =
      ∫ t in Set.Icc (1 : ℝ) 2, t ^ 0 ∂ν := hmom 0
  have hk1 : ∫ x in Set.Icc (1 : ℝ) 2,
      (Nat.factorial 1 : ℝ) * (iteratedDeriv (1 - 1) (fundamentalFun Λ) (x - 1)).re ∂μ =
      ∫ t in Set.Icc (1 : ℝ) 2, t ^ 1 ∂ν := hmom 1
  have hdirac : μ.restrict (Set.Icc (1 : ℝ) 2) = μ :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (by simp [μ]))
  have hLHS0 : ∫ x in Set.Icc (1 : ℝ) 2,
      (Nat.factorial 0 : ℝ) * (iteratedDeriv (1 - 0) (fundamentalFun Λ) (x - 1)).re ∂μ = 1 := by
    change ∫ x, (Nat.factorial 0 : ℝ) *
      (iteratedDeriv 1 (fundamentalFun Λ) (x - 1)).re ∂(μ.restrict (Set.Icc (1 : ℝ) 2)) = 1
    rw [hdirac, integral_dirac]
    simp [iteratedDeriv_fundamentalFun_zero_self]
  have hLHS1 : ∫ x in Set.Icc (1 : ℝ) 2,
      (Nat.factorial 1 : ℝ) * (iteratedDeriv (1 - 1) (fundamentalFun Λ) (x - 1)).re ∂μ = 0 := by
    change ∫ x, (Nat.factorial 1 : ℝ) *
      (iteratedDeriv 0 (fundamentalFun Λ) (x - 1)).re ∂(μ.restrict (Set.Icc (1 : ℝ) 2)) = 0
    rw [hdirac, integral_dirac]
    simp [iteratedDeriv_zero, fundamentalFun_succ_dim_zero]
  rw [hLHS0] at hk0
  rw [hLHS1] at hk1
  have hle : ∫ t in Set.Icc (1 : ℝ) 2, t ^ 0 ∂ν ≤ ∫ t in Set.Icc (1 : ℝ) 2, t ^ 1 ∂ν := by
    have : IsFiniteMeasure (ν.restrict (Set.Icc (1 : ℝ) 2)) := inferInstance
    refine setIntegral_mono_on ?_ ?_ measurableSet_Icc fun t ht ↦ by simp [ht.1]
    · exact integrableOn_const
    · exact continuousOn_pow 1 |>.integrableOn_Icc
  linarith [hk0, hk1]

end ErratumThmMain3

/-! ### `Example0` right-endpoint counterexamples (`main.tex:516-536`) -/

section ErratumExample0

/-- Strict negativity of $\det H_{1,1}(x)$ in `Example0` (`main.tex:530`) fails on the closed
interval $[0, \ln(\sqrt{5} + 3)]$ because $\det H_{1,1}(\ln(\sqrt{5} + 3)) = 0$. -/
theorem erratum_example0_det_right_endpoint :
    ¬ ∀ x ∈ Set.Icc (0 : ℝ) (Real.log (Real.sqrt 5 + 3)), (example0Matrix x).det < 0 := by
  intro hall
  have hle : 0 ≤ Real.log (Real.sqrt 5 + 3) :=
    Real.log_nonneg (by linarith [Real.sqrt_nonneg 5])
  have hlt := hall (Real.log (Real.sqrt 5 + 3)) ⟨hle, le_rfl⟩
  rw [example0_matrix_det_zero] at hlt
  exact lt_irrefl 0 hlt

/-- Strict negativity of $\Phi_{\Lambda_1}''(x)$ in `Example0` (`main.tex:533-534`) fails on the
closed interval $[0, 2\ln 2]$ because $\Phi_{\Lambda_1}''(2\ln 2) = 0$. -/
theorem erratum_example0_secondDeriv_right_endpoint :
    ¬ ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.log 2),
      (iteratedDeriv 2 (fundamentalFun example0Λ) x).re < 0 := by
  intro hall
  have hle : 0 ≤ 2 * Real.log 2 := mul_nonneg zero_le_two (Real.log_nonneg (by norm_num))
  have hlt := hall (2 * Real.log 2) ⟨hle, le_rfl⟩
  rw [example0_secondDeriv_zero] at hlt
  exact lt_irrefl 0 hlt

end ErratumExample0

/-! ### `ThmMain4` (`main.tex:686-697`) and `Prop4` (`main.tex:807-816`) counterexamples -/

section ErratumThmMain4AndProp4

/-- Counterexample to `ThmMain4` (`main.tex:686-697`) at $n = 0$: for $\Lambda_0 = (1) \ne 0$,
$B = 1$, and $x = 1 \in (0, 1]$, $(\Phi_{\Lambda_0}'(1))^2 < \frac{0}{0 - 1}\,\Phi_{\Lambda_0}''(1)
\,\Phi_{\Lambda_0}(1) = 0$ fails. -/
theorem erratum_thmMain4_n_zero :
    ¬ ∀ (Λ : Fin 1 → ℂ) (B : ℝ),
      Λ ≠ 0 →
      (∃ σ : Equiv.Perm (Fin 1), ∀ j, star (Λ j) = Λ (σ j)) →
      0 < B →
      (∀ t ∈ Set.Icc 0 B, 0 ≤ (iteratedDeriv 1 (fundamentalFun Λ) t).re) →
      ∀ x ∈ Set.Ioc 0 B,
        ((iteratedDeriv 1 (fundamentalFun Λ) x).re) ^ 2 <
          (((0 : ℕ) : ℝ) / (((0 : ℕ) : ℝ) - 1)) *
            (iteratedDeriv 2 (fundamentalFun Λ) x).re * (fundamentalFun Λ x).re := by
  intro hall
  let Λ : Fin 1 → ℂ := ![1]
  have hΛ : Λ ≠ 0 := fun h0 ↦ by have h := congrFun h0 0; simp [Λ] at h
  have hconj : ∃ σ : Equiv.Perm (Fin 1), ∀ j, star (Λ j) = Λ (σ j) :=
    ⟨Equiv.refl _, fun j ↦ by fin_cases j; simp [Λ]⟩
  have hfun : fundamentalFun Λ = fun t : ℝ ↦ Complex.exp (t : ℂ) := by
    ext t; simp [Λ, fundamentalFun_zero_dim]
  have h1 : iteratedDeriv 1 (fundamentalFun Λ) = fun t : ℝ ↦ Complex.exp (t : ℂ) := by
    ext t
    rw [iteratedDeriv_one, hfun]
    simpa using (hasDerivAt_ofReal t).cexp.deriv
  have hderiv1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (iteratedDeriv 1 (fundamentalFun Λ) t).re :=
    fun t _ ↦ by
      rw [h1]
      dsimp only
      rw [← Complex.ofReal_exp, Complex.ofReal_re]
      exact (Real.exp_pos t).le
  have hlt := hall Λ 1 hΛ hconj zero_lt_one hderiv1 1 ⟨zero_lt_one, le_rfl⟩
  have hcoef : (((0 : ℕ) : ℝ) / (((0 : ℕ) : ℝ) - 1)) = 0 := by norm_num
  rw [hcoef, zero_mul, zero_mul] at hlt
  linarith [sq_nonneg ((iteratedDeriv 1 (fundamentalFun Λ) 1).re)]

/-- Counterexample to `ThmMain4` (`main.tex:686-697`) at $n = 1$: for $\Lambda_1 = (-1, 1) \ne 0$,
$B = 1$, and $x = 1 \in (0, 1]$, the factor $\frac{1}{1 - 1}$ divides by $0$ and
$(\Phi_{\Lambda_1}'(1))^2 < \frac{1}{1 - 1}\,\Phi_{\Lambda_1}''(1)\,\Phi_{\Lambda_1}(1)$ fails. -/
theorem erratum_thmMain4_n_one :
    ¬ ∀ (Λ : Fin 2 → ℂ) (B : ℝ),
      Λ ≠ 0 →
      (∃ σ : Equiv.Perm (Fin 2), ∀ j, star (Λ j) = Λ (σ j)) →
      0 < B →
      (∀ t ∈ Set.Icc 0 B, 0 ≤ (iteratedDeriv 2 (fundamentalFun Λ) t).re) →
      ∀ x ∈ Set.Ioc 0 B,
        ((iteratedDeriv 1 (fundamentalFun Λ) x).re) ^ 2 <
          (((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) - 1)) *
            (iteratedDeriv 2 (fundamentalFun Λ) x).re * (fundamentalFun Λ x).re := by
  intro hall
  let Λr : Fin 2 → ℝ := ![-1, 1]
  let Λ : Fin 2 → ℂ := Complex.ofReal ∘ Λr
  have hΛ : Λ ≠ 0 := fun h0 ↦ by have h := congrFun h0 1; simp [Λ, Λr] at h
  have hconj : ∃ σ : Equiv.Perm (Fin 2), ∀ j, star (Λ j) = Λ (σ j) :=
    ⟨Equiv.refl _, fun j ↦ by fin_cases j <;> simp [Λ, Λr]⟩
  have hderiv2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (iteratedDeriv 2 (fundamentalFun Λ) t).re :=
    fun t ht ↦ iteratedDeriv_nonneg_of_symmetric Λr (isSymmetricFreq_pair 1) 2 ht.1
  have hlt := hall Λ 1 hΛ hconj zero_lt_one hderiv2 1 ⟨zero_lt_one, le_rfl⟩
  have hcoef : (((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) - 1)) = 0 := by norm_num
  rw [hcoef, zero_mul, zero_mul] at hlt
  linarith [sq_nonneg ((iteratedDeriv 1 (fundamentalFun Λ) 1).re)]

/-- Counterexample to `ThmMain4` (`main.tex:686-697`) when $\Lambda_n = 0$: even with $n = 2 \ge 2$
and $x = 1 \in (0, 1]$, equality holds in `\eqref{turanineq1}` for $\Lambda_2 = (0, 0, 0)$. -/
theorem erratum_thmMain4_zero_params :
    ¬ ∀ (n : ℕ), 2 ≤ n →
      ∀ (Λ : Fin (n + 1) → ℂ) (B : ℝ),
        (∃ σ : Equiv.Perm (Fin (n + 1)), ∀ j, star (Λ j) = Λ (σ j)) →
        0 < B →
        (∀ t ∈ Set.Icc 0 B, 0 ≤ (iteratedDeriv (n + 1) (fundamentalFun Λ) t).re) →
        ∀ x ∈ Set.Ioc 0 B,
          ((iteratedDeriv 1 (fundamentalFun Λ) x).re) ^ 2 <
            ((n : ℝ) / ((n : ℝ) - 1)) *
              (iteratedDeriv 2 (fundamentalFun Λ) x).re * (fundamentalFun Λ x).re := by
  intro hall
  let Λ : Fin 3 → ℂ := 0
  have hconj : ∃ σ : Equiv.Perm (Fin 3), ∀ j, star (Λ j) = Λ (σ j) :=
    ⟨Equiv.refl _, fun _ ↦ by simp [Λ]⟩
  have hderiv3 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (iteratedDeriv 3 (fundamentalFun Λ) t).re :=
    fun t _ ↦ by
      rw [(iteratedDeriv_succ_fundamentalFun_eq_zero_iff Λ).mpr rfl t, Complex.zero_re]
  have hlt := hall 2 le_rfl Λ 1 hconj zero_lt_one hderiv3 1 ⟨zero_lt_one, le_rfl⟩
  have hPhi : fundamentalFun Λ = fun t : ℝ ↦ (t : ℂ) ^ 2 / 2 := by
    ext t; rw [fundamentalFun_zero_params]; norm_num
  have h1 : iteratedDeriv 1 (fundamentalFun Λ) = fun t : ℝ ↦ (t : ℂ) := by
    ext t
    rw [iteratedDeriv_one, hPhi]
    have hd := ((hasDerivAt_ofReal t).fun_pow 2).div_const (2 : ℂ)
    rw [hd.deriv]
    simp only [Nat.cast_ofNat]
    ring
  have h2 : iteratedDeriv 2 (fundamentalFun Λ) = fun _ : ℝ ↦ (1 : ℂ) := by
    ext t
    rw [iteratedDeriv_succ, h1]
    exact (hasDerivAt_ofReal t).deriv
  rw [h1, h2, hPhi] at hlt
  norm_num at hlt

/-- Counterexample showing `ThmMain4` (`main.tex:686-697`) cannot conclude for all $x > 0$ when
$\Phi_{\Lambda_n}^{(n+1)} \ge 0$ is assumed only on $[0, B]$: for $n = 2$,
$\Lambda_2 = (1/4, i, -i) \ne 0$, and $B = 1/8 > 0$, $\Phi_{\Lambda_2}'''(t) \ge 0$ on $[0, 1/8]$,
yet at $x = \pi > 0$ the inequality
$(\Phi_{\Lambda_2}'(\pi))^2 < 2\,\Phi_{\Lambda_2}''(\pi)\,\Phi_{\Lambda_2}(\pi)$ fails. -/
theorem erratum_thmMain4_outside_Icc :
    ¬ ∀ (n : ℕ), 2 ≤ n →
      ∀ (Λ : Fin (n + 1) → ℂ) (B : ℝ),
        Λ ≠ 0 →
        (∃ σ : Equiv.Perm (Fin (n + 1)), ∀ j, star (Λ j) = Λ (σ j)) →
        0 < B →
        (∀ t ∈ Set.Icc 0 B, 0 ≤ (iteratedDeriv (n + 1) (fundamentalFun Λ) t).re) →
        ∀ x : ℝ, 0 < x →
          ((iteratedDeriv 1 (fundamentalFun Λ) x).re) ^ 2 <
            ((n : ℝ) / ((n : ℝ) - 1)) *
              (iteratedDeriv 2 (fundamentalFun Λ) x).re * (fundamentalFun Λ x).re := by
  intro hall
  let Λ : Fin 3 → ℂ := ![(1 / 4 : ℂ), Complex.I, -Complex.I]
  have hΛ : Λ ≠ 0 := fun h0 ↦ by have h := congrFun h0 0; simp [Λ] at h
  have hconj : ∃ σ : Equiv.Perm (Fin 3), ∀ j, star (Λ j) = Λ (σ j) := by
    refine ⟨Equiv.swap 1 2, fun j ↦ ?_⟩
    fin_cases j <;> simp [Λ, Equiv.swap_apply_def]
  let φ : ℝ → ℝ :=
    fun t ↦ (16 / 17 : ℝ) * (Real.exp (t / 4) - Real.cos t - (1 / 4 : ℝ) * Real.sin t)
  have hd1 : ∀ t : ℝ, HasDerivAt φ
      ((16 / 17 : ℝ) * ((1 / 4 : ℝ) * Real.exp (t / 4) + Real.sin t -
        (1 / 4 : ℝ) * Real.cos t)) t := fun t ↦ by
    have he : HasDerivAt (fun u : ℝ ↦ Real.exp (u / 4)) ((1 / 4 : ℝ) * Real.exp (t / 4)) t := by
      simpa [mul_comm, div_eq_mul_inv] using ((hasDerivAt_id t).div_const 4).exp
    have hc := Real.hasDerivAt_cos t
    have hs := (Real.hasDerivAt_sin t).const_mul (1 / 4 : ℝ)
    convert ((he.fun_sub hc).fun_sub hs).const_mul (16 / 17 : ℝ) using 1
    ring
  have hd2 : ∀ t : ℝ, HasDerivAt
      (fun u : ℝ ↦ (16 / 17 : ℝ) * ((1 / 4 : ℝ) * Real.exp (u / 4) + Real.sin u -
        (1 / 4 : ℝ) * Real.cos u))
      ((16 / 17 : ℝ) * ((1 / 16 : ℝ) * Real.exp (t / 4) + Real.cos t +
        (1 / 4 : ℝ) * Real.sin t)) t := fun t ↦ by
    have he : HasDerivAt (fun u : ℝ ↦ (1 / 4 : ℝ) * Real.exp (u / 4))
        ((1 / 16 : ℝ) * Real.exp (t / 4)) t := by
      have he0 : HasDerivAt (fun u : ℝ ↦ Real.exp (u / 4)) ((1 / 4 : ℝ) * Real.exp (t / 4)) t := by
        simpa [mul_comm, div_eq_mul_inv] using ((hasDerivAt_id t).div_const 4).exp
      convert he0.const_mul (1 / 4 : ℝ) using 1
      ring
    have hs := Real.hasDerivAt_sin t
    have hc := (Real.hasDerivAt_cos t).const_mul (1 / 4 : ℝ)
    convert ((he.fun_add hs).fun_sub hc).const_mul (16 / 17 : ℝ) using 1
    ring
  have hd3 : ∀ t : ℝ, HasDerivAt
      (fun u : ℝ ↦ (16 / 17 : ℝ) * ((1 / 16 : ℝ) * Real.exp (u / 4) + Real.cos u +
        (1 / 4 : ℝ) * Real.sin u))
      ((16 / 17 : ℝ) * ((1 / 64 : ℝ) * Real.exp (t / 4) - Real.sin t +
        (1 / 4 : ℝ) * Real.cos t)) t := fun t ↦ by
    have he : HasDerivAt (fun u : ℝ ↦ (1 / 16 : ℝ) * Real.exp (u / 4))
        ((1 / 64 : ℝ) * Real.exp (t / 4)) t := by
      have he0 : HasDerivAt (fun u : ℝ ↦ Real.exp (u / 4)) ((1 / 4 : ℝ) * Real.exp (t / 4)) t := by
        simpa [mul_comm, div_eq_mul_inv] using ((hasDerivAt_id t).div_const 4).exp
      convert he0.const_mul (1 / 16 : ℝ) using 1
      ring
    have hc := Real.hasDerivAt_cos t
    have hs := (Real.hasDerivAt_sin t).const_mul (1 / 4 : ℝ)
    convert ((he.fun_add hc).fun_add hs).const_mul (16 / 17 : ℝ) using 1
  have hφ_cont : ContDiff ℝ ⊤ φ :=
    contDiff_const.mul
      (((Real.contDiff_exp.comp (contDiff_id.div_const 4)).sub Real.contDiff_cos).sub
        (contDiff_const.mul Real.contDiff_sin))
  let g : ℝ → ℂ := fun t ↦ (φ t : ℂ)
  have hg_cont : ContDiff ℝ ⊤ g := Complex.ofRealCLM.contDiff.comp hφ_cont
  have hg_der1 : ∀ t : ℝ, deriv g t =
      (((16 / 17 : ℝ) * ((1 / 4 : ℝ) * Real.exp (t / 4) + Real.sin t -
        (1 / 4 : ℝ) * Real.cos t) : ℝ) : ℂ) := fun t ↦
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hd1 t)).deriv
  have hstep1 : expDiffStep (-Complex.I) g = fun t : ℝ ↦
      (((16 / 17 : ℝ) * ((1 / 4 : ℝ) * Real.exp (t / 4) + Real.sin t -
        (1 / 4 : ℝ) * Real.cos t) : ℝ) : ℂ) + Complex.I * (φ t : ℂ) := by
    ext t
    rw [expDiffStep_def, hg_der1 t]
    simp only [g]
    ring
  have hstep2 : expDiffStep Complex.I (expDiffStep (-Complex.I) g) =
      fun t : ℝ ↦ Complex.exp (((t / 4 : ℝ) : ℂ)) := by
    ext t
    rw [hstep1, expDiffStep_def]
    have hdc1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hd2 t)
    have hdc2 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hd1 t)).const_mul Complex.I
    have hder := (hdc1.fun_add hdc2).deriv
    change deriv (fun t : ℝ ↦ (((16 / 17 : ℝ) * ((1 / 4 : ℝ) * Real.exp (t / 4) + Real.sin t -
      (1 / 4 : ℝ) * Real.cos t) : ℝ) : ℂ) + Complex.I * (φ t : ℂ)) t = _ at hder
    rw [hder, ← Complex.ofReal_exp]
    simp only [Complex.ofRealCLM_apply]
    apply Complex.ext
    · simp [φ]; ring
    · simp [φ]; ring
  have hstep3 : expDiffStep (1 / 4 : ℂ)
      (expDiffStep Complex.I (expDiffStep (-Complex.I) g)) = 0 := by
    ext t
    rw [hstep2, expDiffStep_def, Pi.zero_apply]
    have he : HasDerivAt (fun u : ℝ ↦ Real.exp (u / 4)) ((1 / 4 : ℝ) * Real.exp (t / 4)) t := by
      simpa [mul_comm, div_eq_mul_inv] using ((hasDerivAt_id t).div_const 4).exp
    have hdc := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t he).deriv
    change deriv (fun u : ℝ ↦ ((Real.exp (u / 4) : ℝ) : ℂ)) t =
      ((1 / 4 * Real.exp (t / 4) : ℝ) : ℂ) at hdc
    change deriv (fun u : ℝ ↦ Complex.exp (((u / 4 : ℝ) : ℂ))) t - _ = 0
    have hfun : (fun u : ℝ ↦ Complex.exp (((u / 4 : ℝ) : ℂ))) =
        fun u : ℝ ↦ ((Real.exp (u / 4) : ℝ) : ℂ) := by
      ext u; rw [Complex.ofReal_exp]
    rw [hfun, hdc]
    push_cast
    ring
  have hLop : expDiffOp Λ g = 0 := by
    simpa [expDiffOp_succ, expDiffOp_zero, Λ, Fin.init] using hstep3
  have hφ_d1 : iteratedDeriv 1 φ = fun t : ℝ ↦
      (16 / 17 : ℝ) * ((1 / 4 : ℝ) * Real.exp (t / 4) + Real.sin t -
        (1 / 4 : ℝ) * Real.cos t) := by
    ext t; rw [iteratedDeriv_one]; exact (hd1 t).deriv
  have hφ_d2 : iteratedDeriv 2 φ = fun t : ℝ ↦
      (16 / 17 : ℝ) * ((1 / 16 : ℝ) * Real.exp (t / 4) + Real.cos t +
        (1 / 4 : ℝ) * Real.sin t) := by
    ext t; rw [iteratedDeriv_succ, hφ_d1]; exact (hd2 t).deriv
  have hφ_d3 : iteratedDeriv 3 φ = fun t : ℝ ↦
      (16 / 17 : ℝ) * ((1 / 64 : ℝ) * Real.exp (t / 4) - Real.sin t +
        (1 / 4 : ℝ) * Real.cos t) := by
    ext t; rw [iteratedDeriv_succ, hφ_d2]; exact (hd3 t).deriv
  have hPhi_eq : fundamentalFun Λ = g := by
    refine (fundamentalFun_unique (mem_expPolySpace_iff.mpr ⟨hg_cont, hLop⟩) ?_ ?_).symm
    · intro j hj
      have hj' : j = 0 ∨ j = 1 := by omega
      have hof : ∀ k : ℕ, iteratedDeriv k g 0 = ((iteratedDeriv k φ 0 : ℝ) : ℂ) := by
        intro k
        clear hj hj'
        have hcomp : ∀ u : ℝ, iteratedDeriv k g u = ((iteratedDeriv k φ u : ℝ) : ℂ) := by
          intro u
          induction k generalizing u with
          | zero => simp [g]
          | succ k ih =>
            rw [iteratedDeriv_succ, iteratedDeriv_succ]
            have hfn : iteratedDeriv k g = fun v : ℝ ↦ ((iteratedDeriv k φ v : ℝ) : ℂ) :=
              funext ih
            rw [hfn]
            have hdc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u
              ((hφ_cont.differentiable_iteratedDeriv k (by simp)).differentiableAt.hasDerivAt)
            exact hdc.deriv
        exact hcomp 0
      rcases hj' with rfl | rfl
      · simp [hof, φ]
      · simp [hof, hφ_d1]
    · have h2 : iteratedDeriv 2 g 0 = ((iteratedDeriv 2 φ 0 : ℝ) : ℂ) := by
        have h1 : iteratedDeriv 1 g = fun t : ℝ ↦ ((iteratedDeriv 1 φ t : ℝ) : ℂ) := by
          ext t
          rw [iteratedDeriv_one, hg_der1 t, hφ_d1]
        rw [iteratedDeriv_succ, h1]
        have hdc := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
          ((hφ_cont.differentiable_iteratedDeriv 1 (by simp)).differentiableAt.hasDerivAt)).deriv
        change deriv (fun t : ℝ ↦ ((iteratedDeriv 1 φ t : ℝ) : ℂ)) 0 =
          ((deriv (iteratedDeriv 1 φ) 0 : ℝ) : ℂ) at hdc
        rw [hdc, ← iteratedDeriv_succ]
      rw [h2, hφ_d2]
      norm_num
  have hre_Phi : (fun t : ℝ ↦ (fundamentalFun Λ t).re) = φ := by
    ext t; rw [hPhi_eq]; rfl
  have hderiv3 : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 8),
      0 ≤ (iteratedDeriv 3 (fundamentalFun Λ) t).re := by
    intro t ht
    rw [re_iteratedDeriv_fundamentalFun, hre_Phi, hφ_d3]
    dsimp only
    have hpi3 : (1 / 8 : ℝ) ≤ Real.pi / 3 := by linarith [Real.pi_gt_three]
    have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos t := by
      rw [← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨ht.1, ht.2.trans (hpi3.trans (by linarith [Real.pi_pos]))⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (ht.2.trans hpi3)
    have hsin_le : Real.sin t ≤ 1 / 8 := (Real.sin_le ht.1).trans ht.2
    have hexp_pos : 0 < Real.exp (t / 4) := Real.exp_pos _
    nlinarith
  have hlt := hall 2 le_rfl Λ (1 / 8) hΛ hconj (by norm_num) hderiv3 Real.pi Real.pi_pos
  have hpi_phi : 0 < (fundamentalFun Λ Real.pi).re := by
    rw [show (fundamentalFun Λ Real.pi).re = φ Real.pi from congrFun hre_Phi Real.pi]
    simp only [φ, Real.cos_pi, Real.sin_pi]
    have hexp_pos : 0 < Real.exp (Real.pi / 4) := Real.exp_pos _
    linarith
  have hpi_d2 : (iteratedDeriv 2 (fundamentalFun Λ) Real.pi).re < 0 := by
    rw [re_iteratedDeriv_fundamentalFun, hre_Phi, hφ_d2]
    simp only [Real.cos_pi, Real.sin_pi]
    have hexp_lt : Real.exp (Real.pi / 4) < 3 := by
      have hlt1 : Real.pi / 4 < 1 := by linarith [Real.pi_lt_four]
      calc Real.exp (Real.pi / 4) < Real.exp 1 := Real.exp_lt_exp.mpr hlt1
        _ < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hrhs_neg :
      (((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1)) *
        (iteratedDeriv 2 (fundamentalFun Λ) Real.pi).re * (fundamentalFun Λ Real.pi).re < 0 := by
    have hcoef : (((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1)) = 2 := by norm_num
    rw [hcoef]
    nlinarith
  have hlhs_nn : 0 ≤ ((iteratedDeriv 1 (fundamentalFun Λ) Real.pi).re) ^ 2 := sq_nonneg _
  linarith

/-- Counterexample to `Prop4` (`main.tex:807-816`) when $n = 1$ and $\Lambda_1 = (0, 0)$:
indices $0 \ne 1$ satisfy $\lambda_0 + \lambda_1 = 0 \ge 0$, yet $\Phi_{(0, 0)}''(x) = 0$ for all
$x > 0$. -/
theorem erratum_prop4_n_one_zero_params :
    ¬ ∀ (n : ℕ) (Λ : Fin (n + 1) → ℝ) (j k : Fin (n + 1)),
      j ≠ k → 0 ≤ Λ j + Λ k →
      ∀ x : ℝ, 0 < x →
        0 < (iteratedDeriv 1 (fundamentalFun (Complex.ofReal ∘ Λ)) x).re ∧
          0 < (iteratedDeriv 2 (fundamentalFun (Complex.ofReal ∘ Λ)) x).re := by
  intro hall
  have hpos := (hall 1 0 0 1 (by decide) (by simp) 1 zero_lt_one).2
  have h0 : (Complex.ofReal ∘ (0 : Fin 2 → ℝ)) = (0 : Fin 2 → ℂ) := by ext i; simp
  have hzero : iteratedDeriv 2 (fundamentalFun (0 : Fin 2 → ℂ)) 1 = 0 :=
    (iteratedDeriv_succ_fundamentalFun_eq_zero_iff (0 : Fin 2 → ℂ)).mpr rfl 1
  rw [h0, hzero, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

end ErratumThmMain4AndProp4

end Papers.arxiv_2409_18136
