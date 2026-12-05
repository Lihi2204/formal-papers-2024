module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Levin,
"Behaviour Preserving Extensions of Univariate and Bivariate Functions",
arXiv:2410.09423v1, https://arxiv.org/abs/2410.09423 (published in Advances in Quantum
Chemistry, Vol. 68, Academic Press, 2014, pp. 19-42).
Original paper copyright (c) 2014, 2024 David Levin, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2410_09423/README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.AsymptoticRecurrence.Basic
public import PaperLib.NumericalAnalysis.Approximation.AsymptoticRecurrence.Bessel
public import PaperLib.NumericalAnalysis.Approximation.AsymptoticRecurrence.LevinSidi
public import PaperLib.NumericalAnalysis.Approximation.AsymptoticRecurrence.Oscillatory

/-!
# Behaviour Preserving Extensions: Levin–Sidi $B^{(m)}$ Models (`arXiv:2410.09423`, Section 3.3)

Formalization of Section 3.3 (`\label{sec2}`, lines 412–498) of David Levin,
*"Behaviour Preserving Extensions of Univariate and Bivariate Functions"*
(`extension8.tex`, `arXiv:2410.09423v1`), connecting Levin–Sidi
recurrence classes $B^{(m)}$ with Poincaré inverse-power asymptotic coefficients to the paper's
equidistant function samples, algebraic closure rules, Bessel evaluations, and benchmark function
$f_2$.

## Main declarations (`namespace Papers.arxiv_2410_09423`)

- **Equidistant samples and $B^{(m)}$ models (`\label{eq:modela}`, `\label{eq:pi}`)**:
  `levinSampleSeq`, `levinSampleSeq_def`, `levinSampleSeq_apply`, `powerExpSeq`,
  `powerExpSeq_def`, `powerExpSeq_apply`.
- **Power-exponential recurrence (`\label{eq:b1}`, lines 433–442)**:
  `powerExpSeq_ratio_recurrence`, `powerExpSeq_literal_b1_discrepancy`,
  `powerExpSeq_mem_convergentB1`, `powerExpSeq_mem_B1`.
- **Algebraic closure and sharpness (`\label{eq:ls80}`, lines 444–451)**:
  `levinSidi_add_closure`, `levinSidi_mul_closure`, `levinSidi_not_add_closed_unrestricted`.
- **Special functions and benchmark $f_2$ (`\label{eq:f2}`, lines 452–493)**:
  `besselJ_sample_mem_B2`, `levinTestFun2`, `levinTestFun2_def`, `levinTestFun2_apply`,
  `levinTestFun2_sample_mem_B4`.

## Source correspondence (`extension8.tex`)

- **Section 3.3 (`\label{sec2}`, lines 421–442)**: `AsymptoticRecurrence.IsLevinSidiSeq`
  (`\label{eq:modela}`), `AsymptoticRecurrence.IsAsymptoticInvPow` (`\label{eq:pi}`),
  `powerExpSeq_ratio_recurrence` (`\label{eq:b1}`), `powerExpSeq_mem_B1`.
- **Section 3.3 (`\label{eq:ls80}`, lines 444–451)**: `levinSidi_add_closure`,
  `levinSidi_mul_closure`, `levinSidi_not_add_closed_unrestricted`.
- **Section 3.3 (lines 452–455)**: `besselJ_sample_mem_B2` ($J_\nu(kd) \in B^{(2)}$).
- **Section 3.3 (`\label{eq:f2}` & Remark 1, lines 465–493)**: `levinTestFun2`,
  `levinTestFun2_sample_mem_B4` ($f_2 \in B^{(4)}$).

## Formalization Notes

- **Power-exponential recurrence exponent sign (Section 3.3, Eq. (15), line 436)**: Eq. (15)
  writes exponent `+\alpha` instead of `-\alpha` in `a_{k+1} = e^c (1 - 1/(k+1))^{-\alpha} a_k`
  for `a_k = k^\alpha e^{ck}` (`powerExpSeq_literal_b1_discrepancy`).
- **Convergent subclass for algebraic closure (Section 3.3, Eq. (16), lines 444–451)**:
  `levinSidi_add_closure` and `levinSidi_mul_closure` are proved for `IsConvergentLevinSidiSeq`
  (convergent inverse-power coefficients at `∞`), while `levinSidi_not_add_closed_unrestricted`
  shows that unrestricted `IsLevinSidiSeq` fails additive closure.
-/

@[expose] public section

namespace Papers.arxiv_2410_09423

open AsymptoticRecurrence

/-! ### 1. Equidistant Sample Sequences and Power-Exponential Models (`\label{eq:b1}`) -/

/-- Equidistant sample sequence `k ↦ f (a + k * d)` of a univariate function `f : ℝ → ℝ`. -/
def levinSampleSeq (f : ℝ → ℝ) (a d : ℝ) (k : ℕ) : ℝ :=
  f (a + (k : ℝ) * d)

/-- Definitional formula for `levinSampleSeq`. -/
theorem levinSampleSeq_def (f : ℝ → ℝ) (a d : ℝ) :
    levinSampleSeq f a d = fun k : ℕ ↦ f (a + (k : ℝ) * d) := rfl

/-- Pointwise evaluation of `levinSampleSeq`. -/
@[simp, grind =] theorem levinSampleSeq_apply (f : ℝ → ℝ) (a d : ℝ) (k : ℕ) :
    levinSampleSeq f a d k = f (a + (k : ℝ) * d) := rfl

/-- Power-exponential sequence `a_k = k ^ α * exp (c * k)` (`extension8.tex` line 433). -/
noncomputable def powerExpSeq (α c : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) ^ α * Real.exp (c * (k : ℝ))

/-- Definitional formula for `powerExpSeq`. -/
theorem powerExpSeq_def (α c : ℝ) :
    powerExpSeq α c = fun k : ℕ ↦ (k : ℝ) ^ α * Real.exp (c * (k : ℝ)) := rfl

/-- Pointwise evaluation of `powerExpSeq`. -/
@[simp, grind =] theorem powerExpSeq_apply (α c : ℝ) (k : ℕ) :
    powerExpSeq α c k = (k : ℝ) ^ α * Real.exp (c * (k : ℝ)) := rfl

/-- Exact order-1 varying-coefficient recurrence
`a_{k+1} = exp c * (1 - 1 / (k + 1)) ^ (-α) * a_k` for `k ≥ 1`
(repaired exponent `-α` in `extension8.tex`, `\label{eq:b1}`, line 436). -/
theorem powerExpSeq_ratio_recurrence (α c : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    powerExpSeq α c (k + 1) =
      Real.exp c * (1 - 1 / ((k : ℝ) + 1)) ^ (-α) * powerExpSeq α c k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hsub : 1 - 1 / ((k : ℝ) + 1) = (k : ℝ) / ((k : ℝ) + 1) := by
    field_simp [hk1pos.ne']; ring
  simp only [powerExpSeq_apply, Nat.cast_add, Nat.cast_one]
  rw [hsub, Real.rpow_neg (div_nonneg hkpos.le hk1pos.le), Real.div_rpow hkpos.le hk1pos.le,
    inv_div, show c * ((k : ℝ) + 1) = c + c * (k : ℝ) by ring, Real.exp_add]
  have hne : (k : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hkpos α).ne'
  field_simp [hne]

/-- Statement discrepancy witness (`extension8.tex`, Eq. (15), line 436): for `α = 1, c = 0, k = 1`,
`a_k = k ^ α * exp (c * k)` satisfies `a_2 = 2`, whereas `exp 0 * (1 - 1 / 2) ^ 1 * a_1 = 1 / 2`. -/
theorem powerExpSeq_literal_b1_discrepancy :
    powerExpSeq 1 0 2 ≠
      Real.exp 0 * (1 - 1 / ((1 : ℝ) + 1)) ^ (1 : ℝ) * powerExpSeq 1 0 1 := by
  simp only [powerExpSeq_apply, Nat.cast_ofNat, Nat.cast_one, Real.rpow_one, zero_mul,
    Real.exp_zero]
  norm_num

/-- Every power-exponential sequence `k ↦ k ^ α * exp (c * k)` belongs to `B^{(1)}_{conv}`. -/
theorem powerExpSeq_mem_convergentB1 (α c : ℝ) :
    IsConvergentLevinSidiSeq 1 (powerExpSeq α c) :=
  powerExp_mem_convergentLevinSidiSeq α c

/-- Every power-exponential sequence `k ↦ k ^ α * exp (c * k)` belongs to the Levin–Sidi class
`B^{(1)}` (`extension8.tex`, line 440). -/
theorem powerExpSeq_mem_B1 (α c : ℝ) :
    IsLevinSidiSeq 1 (powerExpSeq α c) :=
  (powerExpSeq_mem_convergentB1 α c).isLevinSidiSeq

/-! ### 2. Algebraic Closure Rules (`\label{eq:ls80}`) and Sharpness -/

/-- Additive closure of convergent Levin–Sidi classes: `a ∈ B^{(m₁)}_{conv}` and
`b ∈ B^{(m₂)}_{conv}` imply `a + b ∈ B^{(m₁ + m₂)}_{conv}` (`extension8.tex`, `\label{eq:ls80}`,
line 449). -/
theorem levinSidi_add_closure {m₁ m₂ : ℕ} {a b : ℕ → ℝ}
    (ha : IsConvergentLevinSidiSeq m₁ a) (hb : IsConvergentLevinSidiSeq m₂ b) :
    IsConvergentLevinSidiSeq (m₁ + m₂) (a + b) :=
  ha.add hb

/-- Multiplicative closure of convergent Levin–Sidi classes: `a ∈ B^{(m₁)}_{conv}` and
`b ∈ B^{(m₂)}_{conv}` imply `a * b ∈ B^{(m₁ * m₂)}_{conv}` (`extension8.tex`, `\label{eq:ls80}`,
line 449). -/
theorem levinSidi_mul_closure {m₁ m₂ : ℕ} {a b : ℕ → ℝ}
    (ha : IsConvergentLevinSidiSeq m₁ a) (hb : IsConvergentLevinSidiSeq m₂ b) :
    IsConvergentLevinSidiSeq (m₁ * m₂) (a * b) :=
  ha.mul hb

/-- Sharpness of the subfield/analyticity hypothesis in `\label{eq:ls80}`: without requiring
coefficients to lie in a shift-invariant germ subfield, for every order `m` there exist sequences
`a, b ∈ B^{(1)}` with `a k > 0`, `b k ≠ 0`, and `(a + b) k > 0` whose sum `a + b` lies outside
`B^{(m)}`. -/
theorem levinSidi_not_add_closed_unrestricted (m : ℕ) :
    ∃ a b : ℕ → ℝ, (∀ k, 0 < a k) ∧ (∀ k, b k ≠ 0) ∧ (∀ k, 0 < (a + b) k) ∧
      IsLevinSidiSeq 1 a ∧ IsLevinSidiSeq 1 b ∧ ¬ IsLevinSidiSeq m (a + b) :=
  exists_isLevinSidiSeq_one_add_not_mem m

/-! ### 3. Bessel Evaluations and Benchmark Function `f_2` (`\label{eq:f2}`) -/

/-- For every order `ν : ℝ` and mesh step `d : ℝ`, the equidistant Bessel sequence
`k ↦ J_ν(k * d)` belongs to `B^{(2)}` (`extension8.tex`, lines 452–455). -/
theorem besselJ_sample_mem_B2 (ν d : ℝ) :
    IsLevinSidiSeq 2 (levinSampleSeq (Real.besselJ ν) 0 d) := by
  convert isLevinSidiSeq_besselJ ν d using 1
  ext k
  simp [levinSampleSeq]

/-- Levin's test function `f_2(x) = 5 * cos (2 * x) / (x ^ 2 + 1) + x ^ (3 / 2) * sin x`
(`extension8.tex`, `\label{eq:f2}`, line 466). -/
noncomputable def levinTestFun2 (x : ℝ) : ℝ :=
  5 * Real.cos (2 * x) / (x ^ 2 + 1) + x ^ (3 / 2 : ℝ) * Real.sin x

/-- Definitional formula for `levinTestFun2`. -/
theorem levinTestFun2_def (x : ℝ) :
    levinTestFun2 x = 5 * Real.cos (2 * x) / (x ^ 2 + 1) + x ^ (3 / 2 : ℝ) * Real.sin x := rfl

/-- Pointwise evaluation of `levinTestFun2`. -/
@[simp, grind =] theorem levinTestFun2_apply (x : ℝ) :
    levinTestFun2 x = 5 * Real.cos (2 * x) / (x ^ 2 + 1) + x ^ (3 / 2 : ℝ) * Real.sin x := rfl

/-- Unit-step samples `{f_2(k)}_{k ≥ 0}` of Levin's benchmark function `f_2` belong to `B^{(4)}`
(`extension8.tex`, Section 3.3, Remark 1, line 490). -/
theorem levinTestFun2_sample_mem_B4 :
    IsLevinSidiSeq 4 (levinSampleSeq levinTestFun2 0 1) := by
  have h : levinSampleSeq levinTestFun2 0 1 =
      fun k : ℕ ↦ 5 * Real.cos (2 * (k : ℝ)) / ((k : ℝ) ^ 2 + 1) +
        (k : ℝ) ^ (3 / 2 : ℝ) * Real.sin (k : ℝ) := by
    ext k
    simp [levinSampleSeq, levinTestFun2]
  rw [h]
  exact levinExample_mem_convergentLevinSidiSeq.isLevinSidiSeq

end Papers.arxiv_2410_09423
