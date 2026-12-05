/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Borichev, Karine Fouchet, Rachid
   Zarouf, "On the Fourier coefficients of powers of a finite Blaschke product",
   arXiv:2401.17520 (v1), https://arxiv.org/abs/2401.17520. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17520.Defs
public import Papers.arxiv_2401_17520.ExamplesGeneral
public import Papers.arxiv_2401_17520.ExamplesLowDegree
public import Papers.arxiv_2401_17520.LowerBound
public import Papers.arxiv_2401_17520.OperatorTheory
public import Papers.arxiv_2401_17520.UpperBound

/-!
# Main Theorems of arXiv:2401.17520

Combines the upper bound (`UpperBound`), stationary-phase lower bound (`LowerBound`), general
degree-$N$ construction (`ExamplesGeneral`), low-degree constructions (`ExamplesLowDegree`), and
operator-theoretic applications (`OperatorTheory`) into the top-level numbered results of
Borichev–Fouchet–Zarouf (*On the Fourier coefficients of powers of a finite Blaschke product*):

* **Theorem 1**: sharp asymptotic
  $\|\widehat{B^n}\|_{\ell^\infty} \asymp n^{-1/N}$ for every finite Blaschke product $B$ with at
  least one nonzero root, where $N = \max_\ell N_\ell \ge 3$ is the maximal critical order of the
  continuous boundary argument $\psi_B$.
* **Theorem 2**: for every $N \ge 3$ there exists a Blaschke
  product of degree $N$ achieving $\|\widehat{B^n}\|_{\ell^\infty} \asymp n^{-1/N}$; moreover
  every nontrivial degree-$1$ Blaschke product achieves $N = 3$, there exists a degree-$2$ example
  for $N = 5$, and there exists a degree-$4$ example for $N = 7$.
* **Propositions 6, 7, 8** (Sections 5.2.1, 5.2.2, 5.3): explicit low-degree families and concrete
  witnesses achieving $N = 5$ (degree $2$) and $N = 7$ (degree $4$).
* **Theorem 3**: re-exported from `OperatorTheory` as
  `Papers.arxiv_2401_17520.theorem_three_operator_theory`.

## Main declarations

* `Papers.arxiv_2401_17520.theorem_one_intrinsic`: intrinsic formulation of Theorem 1 in terms of
  `blaschkeMaxOrder σ`.
* `Papers.arxiv_2401_17520.theorem_one_upper_bd`: exact Theorem 1 in
  terms of an arbitrary continuous boundary argument $\psi$ and enumeration $(\xi_\ell, N_\ell)$ of
  the zeros of $\psi''$ on $[0, 2\pi)$.
* `Papers.arxiv_2401_17520.exists_order_asymptotic`: existential asymptotic eq. (1.4)
  ($\exists N \ge 3,\ \|\widehat{B^n}\|_{\ell^\infty} \asymp n^{-1/N}$).
* `Papers.arxiv_2401_17520.prop_example1_asymptotics`,
  `Papers.arxiv_2401_17520.prop_example1_witness`: Proposition 6 (Example 1, $N = 5$, degree $2$).
* `Papers.arxiv_2401_17520.prop_example2_asymptotics`,
  `Papers.arxiv_2401_17520.prop_example2_witness`: Proposition 7 (Example 2, $N = 5$, degree $2$).
* `Papers.arxiv_2401_17520.prop_example3_asymptotics`,
  `Papers.arxiv_2401_17520.prop_example3_witness`: Proposition 8 (Example 3, $N = 7$, degree $4$).
* `Papers.arxiv_2401_17520.theorem_two_general`, `Papers.arxiv_2401_17520.theorem_two_part_one`,
  `Papers.arxiv_2401_17520.theorem_two_part_two`, `Papers.arxiv_2401_17520.theorem_two_part_three`,
  `Papers.arxiv_2401_17520.theorem_two_constr_examples`: Theorem 2.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (eq. (1.4), lines 270–274): `exists_order_asymptotic`.
- Section 2, Theorem 1 (lines 326–338): `theorem_one_intrinsic`,
  `theorem_one_upper_bd`.
- Section 2, Theorem 2 (lines 349–362): `theorem_two_general`,
  `theorem_two_part_one`, `theorem_two_part_two`, `theorem_two_part_three`,
  `theorem_two_constr_examples`.
- Section 5.2.1, Proposition 6 (lines 1055–1089): `prop_example1_asymptotics`,
  `prop_example1_witness`.
- Section 5.2.2, Proposition 7 (lines 1161–1195): `prop_example2_asymptotics`,
  `prop_example2_witness`.
- Section 5.3, Proposition 8 (lines 1262–1298): `prop_example3_asymptotics`,
  `prop_example3_witness`.
-/

public section

noncomputable section

open Metric Set

namespace Papers.arxiv_2401_17520

/-! ### Sharp $\ell^\infty$-Asymptotics for Powers of a Finite Blaschke Product -/

/-- Sharp $\ell^\infty$-asymptotic for Fourier coefficients of powers of a finite Blaschke product
in intrinsic form: for any finite Blaschke product $B_\sigma$ with zeros in the open unit disc
$\mathbb{D}$ and at least one nonzero zero,
$\|\widehat{B_\sigma^n}\|_{\ell^\infty} \asymp n^{-1/N}$ where
$N = \mathrm{blaschkeMaxOrder}\,\sigma \ge 3$. -/
theorem theorem_one_intrinsic {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ Metric.ball (0 : ℂ) 1) (hne : ∃ j, σ j ≠ 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (-(1 : ℝ) / (blaschkeMaxOrder σ : ℝ)) ≤ blaschkeFourierLinfty σ n ∧
      blaschkeFourierLinfty σ n ≤ C * (n : ℝ) ^ (-(1 : ℝ) / (blaschkeMaxOrder σ : ℝ)) := by
  obtain ⟨c, hc_pos, hc_bd⟩ := blaschkeFourierLinfty_lower_bound hσ hne
  obtain ⟨C, hC_pos, hC_bd⟩ := blaschkeFourierLinfty_upper_bound hσ hne
  exact ⟨c, C, hc_pos, hC_pos, fun n hn ↦ ⟨hc_bd n hn, hC_bd n hn⟩⟩

/-- Sharp $\ell^\infty$-asymptotic for Fourier coefficients of powers of a finite Blaschke product
expressed via an arbitrary continuous boundary argument: let $B_\sigma$ have zeros in $\mathbb{D}$
(not all zero), let $\psi : \mathbb{R} \to \mathbb{R}$ be continuous with
$B_\sigma(e^{\mathrm{i}\theta}) = e^{\mathrm{i}\psi(\theta)}$, and let $(\xi_\ell)_{\ell=1}^s$
enumerate the zeros of $\psi''$ on $[0, 2\pi)$ with respective orders $N_\ell \ge 3$
($\psi''(\xi_\ell) = \dots = \psi^{(N_\ell - 1)}(\xi_\ell) = 0$ and
$\psi^{(N_\ell)}(\xi_\ell) \ne 0$). Then with $N = \max_\ell N_\ell$,
$\|\widehat{B_\sigma^n}\|_{\ell^\infty} \asymp n^{-1/N}$ for all $n \ge 1$. -/
theorem theorem_one_upper_bd {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ Metric.ball (0 : ℂ) 1) (hne : ∃ j, σ j ≠ 0)
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ)
    (hψ_exp : ∀ θ : ℝ, Complex.finiteBlaschkeProd σ (Complex.exp (Complex.I * (θ : ℂ))) =
      Complex.exp (Complex.I * (ψ θ : ℂ)))
    {s : ℕ} {ξ : Fin s → ℝ} {N_ : Fin s → ℕ}
    (hξ_zeros : {x ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | iteratedDeriv 2 ψ x = 0} = Set.range ξ)
    (hN_ : ∀ l : Fin s, 3 ≤ N_ l ∧
      (∀ r, 2 ≤ r → r < N_ l → iteratedDeriv r ψ (ξ l) = 0) ∧
      iteratedDeriv (N_ l) ψ (ξ l) ≠ 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (-(1 : ℝ) / ((Finset.univ.sup N_ : ℕ) : ℝ)) ≤ blaschkeFourierLinfty σ n ∧
      blaschkeFourierLinfty σ n ≤ C * (n : ℝ) ^ (-(1 : ℝ) / ((Finset.univ.sup N_ : ℕ) : ℝ)) := by
  rw [← blaschkeMaxOrder_eq_sup_zeros hσ hne hψ_cont hψ_exp hξ_zeros hN_]
  exact theorem_one_intrinsic hσ hne

/-- Existence of a sharp decay exponent $N \ge 3$: for every finite Blaschke product $B_\sigma$
with zeros in $\mathbb{D}$ and at least one nonzero zero, there exists an integer $N \ge 3$ such
that $\|\widehat{B_\sigma^n}\|_{\ell^\infty} \asymp n^{-1/N}$ for all $n \ge 1$. -/
theorem exists_order_asymptotic {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ Metric.ball (0 : ℂ) 1) (hne : ∃ j, σ j ≠ 0) :
    ∃ N : ℕ, 3 ≤ N ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (-(1 : ℝ) / (N : ℝ)) ≤ blaschkeFourierLinfty σ n ∧
      blaschkeFourierLinfty σ n ≤ C * (n : ℝ) ^ (-(1 : ℝ) / (N : ℝ)) :=
  ⟨blaschkeMaxOrder σ, three_le_blaschkeMaxOrder hσ hne, theorem_one_intrinsic hσ hne⟩

/-! ### Explicit Low-Degree Families ($N = 5$ and $N = 7$) -/

/-- Conjugate-pair degree-$2$ family achieving order $N = 5$: for any $w \in \mathbb{C} \setminus
\{1\}$ with $\mathrm{Re}\, w > 0$, $\mathrm{Re}\, w = \mathrm{Re}(w^3) \ne \mathrm{Re}(w^5)$, and
$\mathrm{Re}(w^{-1}) \ne \mathrm{Re}(w^{-3})$, the degree-$2$ Blaschke product with conjugate
zeros $\lambda_1 = (w - 1)/(w + 1)$ and $\lambda_2 = (\overline{w} - 1)/(\overline{w} + 1)$
satisfies $\|\widehat{B^n}\|_{\ell^\infty} \asymp n^{-1/5}$. -/
theorem prop_example1_asymptotics {w : ℂ} (hw1 : w ≠ 1) (hwre : 0 < w.re)
    (h13 : w.re = (w ^ 3).re) (h35 : (w ^ 3).re ≠ (w ^ 5).re)
    (hinv : w⁻¹.re ≠ (w ^ 3)⁻¹.re) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (-(1 : ℝ) / 5) ≤ blaschkeFourierLinfty (example1Zeros w) n ∧
      blaschkeFourierLinfty (example1Zeros w) n ≤ C * (n : ℝ) ^ (-(1 : ℝ) / 5) := by
  have hσ : ∀ j, example1Zeros w j ∈ Metric.ball (0 : ℂ) 1 :=
    fun j ↦ (example1Zeros_mem_ball_and_ne_zero hw1 hwre j).1
  have hne : ∃ j, example1Zeros w j ≠ 0 :=
    ⟨0, (example1Zeros_mem_ball_and_ne_zero hw1 hwre 0).2⟩
  have hord := blaschkeMaxOrder_example1_eq_five hw1 hwre h13 h35 hinv
  simpa [hord] using theorem_one_intrinsic hσ hne

/-- Concrete conjugate-pair degree-$2$ witness: $w = 2 + \mathrm{i}$ gives a degree-$2$ Blaschke
product with zeros of equal modulus achieving
$\|\widehat{B^n}\|_{\ell^\infty} \asymp n^{-1/5}$. -/
theorem prop_example1_witness :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (-(1 : ℝ) / 5) ≤ blaschkeFourierLinfty (example1Zeros (2 + Complex.I)) n ∧
      blaschkeFourierLinfty (example1Zeros (2 + Complex.I)) n ≤ C * (n : ℝ) ^ (-(1 : ℝ) / 5) := by
  obtain ⟨hw1, hwre, h13, h35, hinv⟩ := example1_witness_satisfies
  exact prop_example1_asymptotics hw1 hwre h13 h35 hinv

/-- Real-zero degree-$2$ family achieving order $N = 5$: for any
$w_1, w_2 \in (0, \infty) \setminus \{1\}$ with $w_1 + w_2 = w_1^3 + w_2^3 \ne w_1^5 + w_2^5$ and
$w_1^{-1} + w_2^{-1} \ne w_1^{-3} + w_2^{-3}$, the degree-$2$ Blaschke product with real zeros
$\lambda_j = (w_j - 1)/(w_j + 1)$ satisfies
$\|\widehat{B^n}\|_{\ell^\infty} \asymp n^{-1/5}$. -/
theorem prop_example2_asymptotics {w₁ w₂ : ℝ}
    (hw₁0 : 0 < w₁) (hw₁1 : w₁ ≠ 1) (hw₂0 : 0 < w₂) (hw₂1 : w₂ ≠ 1)
    (h13 : w₁ + w₂ = w₁ ^ 3 + w₂ ^ 3) (h35 : w₁ ^ 3 + w₂ ^ 3 ≠ w₁ ^ 5 + w₂ ^ 5)
    (hinv : w₁⁻¹ + w₂⁻¹ ≠ w₁⁻¹ ^ 3 + w₂⁻¹ ^ 3) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (-(1 : ℝ) / 5) ≤ blaschkeFourierLinfty (example2Zeros w₁ w₂) n ∧
      blaschkeFourierLinfty (example2Zeros w₁ w₂) n ≤ C * (n : ℝ) ^ (-(1 : ℝ) / 5) := by
  have hσ : ∀ j, example2Zeros w₁ w₂ j ∈ Metric.ball (0 : ℂ) 1 :=
    fun j ↦ (example2Zeros_mem_ball_and_ne_zero hw₁0 hw₁1 hw₂0 hw₂1 j).1
  have hne : ∃ j, example2Zeros w₁ w₂ j ≠ 0 :=
    ⟨0, (example2Zeros_mem_ball_and_ne_zero hw₁0 hw₁1 hw₂0 hw₂1 0).2⟩
  have hord := blaschkeMaxOrder_example2_eq_five hw₁0 hw₁1 hw₂0 hw₂1 h13 h35 hinv
  simpa [hord] using theorem_one_intrinsic hσ hne

/-- Concrete real-zero degree-$2$ witness: $w_1 = 1/2$, $w_2 = (1 + \sqrt{13})/4$ gives a
degree-$2$ Blaschke product with real zeros achieving
$\|\widehat{B^n}\|_{\ell^\infty} \asymp n^{-1/5}$. -/
theorem prop_example2_witness :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (-(1 : ℝ) / 5) ≤
        blaschkeFourierLinfty (example2Zeros (1 / 2) ((1 + Real.sqrt 13) / 4)) n ∧
      blaschkeFourierLinfty (example2Zeros (1 / 2) ((1 + Real.sqrt 13) / 4)) n ≤
        C * (n : ℝ) ^ (-(1 : ℝ) / 5) := by
  obtain ⟨hw₁0, hw₁1, hw₂0, hw₂1, h13, h35, hinv⟩ := example2_witness_satisfies
  exact prop_example2_asymptotics hw₁0 hw₁1 hw₂0 hw₂1 h13 h35 hinv

/-- Conjugate-symmetric degree-$4$ family achieving order $N = 7$: for any
$w_1, w_2 \in \mathbb{C} \setminus \{1\}$ with $\mathrm{Re}\, w_1, \mathrm{Re}\, w_2 > 0$,
$\mathrm{Re}(w_1 + w_2) = \mathrm{Re}(w_1^3 + w_2^3) = \mathrm{Re}(w_1^5 + w_2^5) \ne
\mathrm{Re}(w_1^7 + w_2^7)$, and
$\mathrm{Re}(w_1^{-1} + w_2^{-1}) \ne \mathrm{Re}(w_1^{-3} + w_2^{-3})$, the degree-$4$ Blaschke
product with conjugate-pair zeros $(w_j - 1)/(w_j + 1)$ and
$(\overline{w_j} - 1)/(\overline{w_j} + 1)$ satisfies
$\|\widehat{B^n}\|_{\ell^\infty} \asymp n^{-1/7}$. -/
theorem prop_example3_asymptotics {w₁ w₂ : ℂ}
    (hw₁1 : w₁ ≠ 1) (hw₂1 : w₂ ≠ 1) (hw₁re : 0 < w₁.re) (hw₂re : 0 < w₂.re)
    (h13 : (w₁ + w₂).re = (w₁ ^ 3 + w₂ ^ 3).re)
    (h35 : (w₁ ^ 3 + w₂ ^ 3).re = (w₁ ^ 5 + w₂ ^ 5).re)
    (h57 : (w₁ ^ 5 + w₂ ^ 5).re ≠ (w₁ ^ 7 + w₂ ^ 7).re)
    (hinv : (w₁⁻¹ + w₂⁻¹).re ≠ (w₁⁻¹ ^ 3 + w₂⁻¹ ^ 3).re) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (-(1 : ℝ) / 7) ≤ blaschkeFourierLinfty (example3Zeros w₁ w₂) n ∧
      blaschkeFourierLinfty (example3Zeros w₁ w₂) n ≤ C * (n : ℝ) ^ (-(1 : ℝ) / 7) := by
  have hσ : ∀ j, example3Zeros w₁ w₂ j ∈ Metric.ball (0 : ℂ) 1 :=
    fun j ↦ (example3Zeros_mem_ball_and_ne_zero hw₁1 hw₂1 hw₁re hw₂re j).1
  have hne : ∃ j, example3Zeros w₁ w₂ j ≠ 0 :=
    ⟨0, (example3Zeros_mem_ball_and_ne_zero hw₁1 hw₂1 hw₁re hw₂re 0).2⟩
  have hord := blaschkeMaxOrder_example3_eq_seven hw₁1 hw₂1 hw₁re hw₂re h13 h35 h57 hinv
  simpa [hord] using theorem_one_intrinsic hσ hne

/-- Concrete conjugate-symmetric degree-$4$ witness: $w_1 = 1 + (2/\sqrt{3})\mathrm{i}$,
$w_2 = 2 + (1/\sqrt{3})\mathrm{i}$ gives a degree-$4$ Blaschke product achieving
$\|\widehat{B^n}\|_{\ell^\infty} \asymp n^{-1/7}$. -/
theorem prop_example3_witness :
    let w₁ : ℂ := 1 + ((2 / Real.sqrt 3 : ℝ) : ℂ) * Complex.I
    let w₂ : ℂ := 2 + ((1 / Real.sqrt 3 : ℝ) : ℂ) * Complex.I
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (-(1 : ℝ) / 7) ≤ blaschkeFourierLinfty (example3Zeros w₁ w₂) n ∧
      blaschkeFourierLinfty (example3Zeros w₁ w₂) n ≤ C * (n : ℝ) ^ (-(1 : ℝ) / 7) := by
  obtain ⟨hw₁1, hw₂1, hw₁re, hw₂re, h13, h35, h57, hinv⟩ := example3_witness_satisfies
  exact prop_example3_asymptotics hw₁1 hw₂1 hw₁re hw₂re h13 h35 h57 hinv

/-! ### Constructive Examples Achieving Order $N$ -/

/-- General degree-$N$ construction: for every $N \ge 3$, there exists a finite Blaschke product
of degree $N$ (with all zeros in $\mathbb{D} \setminus \{0\}$) satisfying
$\|\widehat{B^n}\|_{\ell^\infty} \asymp n^{-1/N}$. -/
theorem theorem_two_general {N : ℕ} (hN : 3 ≤ N) :
    ∃ σ : Fin N → ℂ, (∀ j, σ j ∈ Metric.ball (0 : ℂ) 1 ∧ σ j ≠ 0) ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
        c * (n : ℝ) ^ (-(1 : ℝ) / (N : ℝ)) ≤ blaschkeFourierLinfty σ n ∧
        blaschkeFourierLinfty σ n ≤ C * (n : ℝ) ^ (-(1 : ℝ) / (N : ℝ)) := by
  obtain ⟨σ, hσ_all, hord⟩ := exists_degree_eq_blaschkeMaxOrder_eq hN
  have hσ : ∀ j, σ j ∈ Metric.ball (0 : ℂ) 1 := fun j ↦ (hσ_all j).1
  have hne : ∃ j, σ j ≠ 0 := ⟨⟨0, by omega⟩, (hσ_all ⟨0, by omega⟩).2⟩
  refine ⟨σ, hσ_all, ?_⟩
  simpa [hord] using theorem_one_intrinsic hσ hne

/-- Sharpness at $N = 3$: every Blaschke product of degree $1$ different from the identity
(i.e. with zero $\lambda \in \mathbb{D} \setminus \{0\}$) satisfies
$\|\widehat{B^n}\|_{\ell^\infty} \asymp n^{-1/3}$. -/
theorem theorem_two_part_one {σ : Fin 1 → ℂ}
    (hσ : ∀ j, σ j ∈ Metric.ball (0 : ℂ) 1) (hne : σ 0 ≠ 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (-(1 : ℝ) / 3) ≤ blaschkeFourierLinfty σ n ∧
      blaschkeFourierLinfty σ n ≤ C * (n : ℝ) ^ (-(1 : ℝ) / 3) := by
  have hσ_eq : σ = ![σ 0] := by ext j; fin_cases j; rfl
  have hord : blaschkeMaxOrder σ = 3 := by
    rw [hσ_eq]; exact blaschkeMaxOrder_singleton_eq_three (hσ 0) hne
  simpa [hord] using theorem_one_intrinsic hσ ⟨0, hne⟩

/-- Sharpness at $N = 5$: there exists a finite Blaschke product of degree $2$ (with zeros in
$\mathbb{D} \setminus \{0\}$) satisfying $\|\widehat{B^n}\|_{\ell^\infty} \asymp n^{-1/5}$. -/
theorem theorem_two_part_two :
    ∃ σ : Fin 2 → ℂ, (∀ j, σ j ∈ Metric.ball (0 : ℂ) 1 ∧ σ j ≠ 0) ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
        c * (n : ℝ) ^ (-(1 : ℝ) / 5) ≤ blaschkeFourierLinfty σ n ∧
        blaschkeFourierLinfty σ n ≤ C * (n : ℝ) ^ (-(1 : ℝ) / 5) := by
  obtain ⟨hw1, hwre, _, _, _⟩ := example1_witness_satisfies
  exact ⟨example1Zeros (2 + Complex.I),
    example1Zeros_mem_ball_and_ne_zero hw1 hwre,
    prop_example1_witness⟩

/-- Sharpness at $N = 7$: there exists a finite Blaschke product of degree $4$ (with zeros in
$\mathbb{D} \setminus \{0\}$) satisfying $\|\widehat{B^n}\|_{\ell^\infty} \asymp n^{-1/7}$. -/
theorem theorem_two_part_three :
    ∃ σ : Fin 4 → ℂ, (∀ j, σ j ∈ Metric.ball (0 : ℂ) 1 ∧ σ j ≠ 0) ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
        c * (n : ℝ) ^ (-(1 : ℝ) / 7) ≤ blaschkeFourierLinfty σ n ∧
        blaschkeFourierLinfty σ n ≤ C * (n : ℝ) ^ (-(1 : ℝ) / 7) := by
  obtain ⟨hw₁1, hw₂1, hw₁re, hw₂re, _, _, _, _⟩ := example3_witness_satisfies
  exact ⟨example3Zeros (1 + ((2 / Real.sqrt 3 : ℝ) : ℂ) * Complex.I)
      (2 + ((1 / Real.sqrt 3 : ℝ) : ℂ) * Complex.I),
    example3Zeros_mem_ball_and_ne_zero hw₁1 hw₂1 hw₁re hw₂re,
    prop_example3_witness⟩

/-- Combined sharpness constructions: for every $N \ge 3$ there is a degree-$N$ Blaschke product
achieving $\|\widehat{B^n}\|_{\ell^\infty} \asymp n^{-1/N}$; moreover every nontrivial degree-$1$
Blaschke product achieves $N = 3$, a degree-$2$ Blaschke product achieves $N = 5$, and a
degree-$4$ Blaschke product achieves $N = 7$. -/
theorem theorem_two_constr_examples :
    (∀ N : ℕ, 3 ≤ N →
      ∃ σ : Fin N → ℂ, (∀ j, σ j ∈ Metric.ball (0 : ℂ) 1 ∧ σ j ≠ 0) ∧
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
          c * (n : ℝ) ^ (-(1 : ℝ) / (N : ℝ)) ≤ blaschkeFourierLinfty σ n ∧
          blaschkeFourierLinfty σ n ≤ C * (n : ℝ) ^ (-(1 : ℝ) / (N : ℝ))) ∧
    (∀ σ : Fin 1 → ℂ, (∀ j, σ j ∈ Metric.ball (0 : ℂ) 1) → σ 0 ≠ 0 →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
        c * (n : ℝ) ^ (-(1 : ℝ) / 3) ≤ blaschkeFourierLinfty σ n ∧
        blaschkeFourierLinfty σ n ≤ C * (n : ℝ) ^ (-(1 : ℝ) / 3)) ∧
    (∃ σ : Fin 2 → ℂ, (∀ j, σ j ∈ Metric.ball (0 : ℂ) 1 ∧ σ j ≠ 0) ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
        c * (n : ℝ) ^ (-(1 : ℝ) / 5) ≤ blaschkeFourierLinfty σ n ∧
        blaschkeFourierLinfty σ n ≤ C * (n : ℝ) ^ (-(1 : ℝ) / 5)) ∧
    (∃ σ : Fin 4 → ℂ, (∀ j, σ j ∈ Metric.ball (0 : ℂ) 1 ∧ σ j ≠ 0) ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
        c * (n : ℝ) ^ (-(1 : ℝ) / 7) ≤ blaschkeFourierLinfty σ n ∧
        blaschkeFourierLinfty σ n ≤ C * (n : ℝ) ^ (-(1 : ℝ) / 7)) :=
  ⟨fun _ hN ↦ theorem_two_general hN,
   fun _ hσ hne ↦ theorem_two_part_one hσ hne,
   theorem_two_part_two,
   theorem_two_part_three⟩

end Papers.arxiv_2401_17520
