module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha Feigin, Leo Kaminski, Ian A. B.
   Strachan, "Legendre transforms for type $A_{n}$ and $B_{n}$ $\vee$-systems",
   arXiv:2407.20349v1, https://arxiv.org/abs/2407.20349, DOI:
   https://doi.org/10.1088/1751-8121/ad8cb3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CothPotential
public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Papers.arxiv_2407_20349.LegendreWDVV

import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Complex $\coth$ Identities, $A_n$ Trigonometric Prepotential, and Third Derivatives

Formalization of the complex hyperbolic cotangent algebraic identities and the first part of
Section 4 (`\label{sn.Antrig}`, Lemmas 4.2--4.4) of Feigin--Kaminski--Strachan
(`arXiv:2407.20349v1`):
* complex exponential, Pythagorean, difference, and cyclic three-term identities for
  `Complex.coth`;
* the multi-parameter $A_n$-type trigonometric prepotential `anTrigPotential`, parameter sum
  `anTrigParamSum`, open regular domain `anTrigDomain` with nonemptiness witness `anTrigWitness`,
  and $C^m$-smoothness `contDiffOn_anTrigPotential`;
* shorthand `anTrigBeta`, third-order derivative blocks `anTrigW` and `anTrigV`, and Lemma 4.2
  (`thirdPartial_anTrigPotential`, `thirdDerivMatrix_anTrigPotential`);
* metric `anTrigEta`, explicit inverse `anTrigInvEta`, Lemma 4.3 (`sum_anTrigV_eq`,
  `sum_thirdDerivMatrix_anTrigPotential_eq`), and repaired Lemma 4.4 (unconditional determinant
  `anTrigEta_det` for `0 < n`, `isUnit_anTrigEta_det_iff`, `anTrigEta_mul_anTrigInvEta`, and
  `anTrigEta_inv_eq`).

## Main declarations

* Complex $\coth$ identities: `Papers.arxiv_2407_20349.exp_two_mul_sub_one_ne_zero_iff`,
  `Papers.arxiv_2407_20349.one_sub_exp_neg_two_mul_ne_zero_iff`,
  `Papers.arxiv_2407_20349.coth_eq_exp_two_mul_add_one_div_sub`,
  `Papers.arxiv_2407_20349.coth_eq_one_add_exp_neg_two_mul_div`,
  `Papers.arxiv_2407_20349.coth_sq_sub_one`, `Papers.arxiv_2407_20349.coth_sub_coth`,
  `Papers.arxiv_2407_20349.coth_mul_exp_sub_exp`,
  `Papers.arxiv_2407_20349.coth_three_sum_eq_neg_one`,
  `Papers.arxiv_2407_20349.coth_three_cyclic`
* Prepotential & domain: `Papers.arxiv_2407_20349.anTrigPotential`,
  `Papers.arxiv_2407_20349.anTrigParamSum`, `Papers.arxiv_2407_20349.anTrigDomain`,
  `Papers.arxiv_2407_20349.isOpen_anTrigDomain`, `Papers.arxiv_2407_20349.anTrigWitness`,
  `Papers.arxiv_2407_20349.anTrigWitness_mem_anTrigDomain`,
  `Papers.arxiv_2407_20349.sinh_sub_ne_zero_of_mem_anTrigDomain`,
  `Papers.arxiv_2407_20349.contDiffOn_anTrigPotential`
* Third derivatives (Lemma 4.2): `Papers.arxiv_2407_20349.anTrigBeta`,
  `Papers.arxiv_2407_20349.anTrigBeta_self`, `Papers.arxiv_2407_20349.anTrigBeta_swap`,
  `Papers.arxiv_2407_20349.anTrigBeta_three_cyclic`, `Papers.arxiv_2407_20349.anTrigW`,
  `Papers.arxiv_2407_20349.anTrigV`,
  `Papers.arxiv_2407_20349.thirdPartial_anTrigPotential`,
  `Papers.arxiv_2407_20349.thirdDerivMatrix_anTrigPotential`
* Metric & inverse (Lemmas 4.3--4.4): `Papers.arxiv_2407_20349.anTrigEta`,
  `Papers.arxiv_2407_20349.anTrigInvEta`, `Papers.arxiv_2407_20349.sum_anTrigV_eq`,
  `Papers.arxiv_2407_20349.sum_thirdDerivMatrix_anTrigPotential_eq`,
  `Papers.arxiv_2407_20349.anTrigEta_det`,
  `Papers.arxiv_2407_20349.isUnit_anTrigEta_det_iff`,
  `Papers.arxiv_2407_20349.anTrigEta_mul_anTrigInvEta`,
  `Papers.arxiv_2407_20349.anTrigEta_inv_eq`

## Source correspondence

Corresponds to `main.tex` Section 4:
`\eqref{eqn: An trig sol}`, `\eqref{eqn: An trig beta def}`,
Lemma 4.2, Lemma 4.3, and
Lemma 4.4.

## Formalization notes

In `main.tex` (`\label{thm: An trig B-1}`, Lemma 4.4), the
proof assumes only that $\eta$ is non-singular yet divides by $b M + c$ when forming $A^{-1}$.
For $n = 1$ with $b M + c = 0$ and $a M^2 + 3 b M + c \neq 0$, $\eta$ is still non-singular
(with $\det \eta = (a M^2 + 3 b M + c) m_1$), whereas `anTrigInvEta` requires $b M + c \neq 0$.
Here `anTrigEta_det` is proved unconditionally for all $0 < n$, `isUnit_anTrigEta_det_iff`
gives the exact invertibility criterion (`n = 1 ∨ b M + c ≠ 0`), and the inverse formulas
explicitly assume `b * anTrigParamSum m + c ≠ 0` and
`a * anTrigParamSum m ^ 2 + 3 * b * anTrigParamSum m + c ≠ 0`. In addition, the display
`\eqref{eqn.Antrig.Vsum3}` inside the proof of Lemma 4.2 omits a factor $m_k$ that is present
in the Lemma 4.2 statement.
-/

public section

namespace Papers.arxiv_2407_20349

open Filter Matrix Set
open scoped ContDiff Topology

/-! ### Complex Hyperbolic Cotangent Algebraic Identities -/

section CothIdentities

/-- Nonvanishing equivalence `Complex.exp (2 * z) - 1 ≠ 0 ↔ Complex.sinh z ≠ 0` for `z : ℂ`. -/
theorem exp_two_mul_sub_one_ne_zero_iff {z : ℂ} :
    Complex.exp (2 * z) - 1 ≠ 0 ↔ Complex.sinh z ≠ 0 := by
  have hfac : Complex.exp (2 * z) - 1 = 2 * Complex.exp z * Complex.sinh z := by
    have hexp : Complex.exp (-z) * Complex.exp z = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    rw [two_mul, Complex.exp_add, mul_right_comm, Complex.two_sinh, sub_mul, hexp]
  rw [hfac]
  simp [Complex.exp_ne_zero]

/-- Nonvanishing equivalence `1 - Complex.exp (-2 * z) ≠ 0 ↔ Complex.sinh z ≠ 0` for `z : ℂ`. -/
theorem one_sub_exp_neg_two_mul_ne_zero_iff {z : ℂ} :
    1 - Complex.exp (-2 * z) ≠ 0 ↔ Complex.sinh z ≠ 0 := by
  have hfac : 1 - Complex.exp (-2 * z) = 2 * Complex.exp (-z) * Complex.sinh z := by
    have hexp : Complex.exp z * Complex.exp (-z) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hneg : -2 * z = (-z) + (-z) := by ring
    rw [hneg, Complex.exp_add, mul_right_comm, Complex.two_sinh, sub_mul, hexp]
  rw [hfac]
  simp [Complex.exp_ne_zero]

/-- Exponential ratio `coth z = (exp (2 * z) + 1) / (exp (2 * z) - 1)` when `sinh z ≠ 0`. -/
theorem coth_eq_exp_two_mul_add_one_div_sub {z : ℂ} (hz : Complex.sinh z ≠ 0) :
    Complex.coth z = (Complex.exp (2 * z) + 1) / (Complex.exp (2 * z) - 1) := by
  have hexp : Complex.exp (-z) * Complex.exp z = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hsub : Complex.exp (2 * z) - 1 = 2 * Complex.exp z * Complex.sinh z := by
    rw [two_mul, Complex.exp_add, mul_right_comm, Complex.two_sinh, sub_mul, hexp]
  have hadd : Complex.exp (2 * z) + 1 = 2 * Complex.exp z * Complex.cosh z := by
    rw [two_mul, Complex.exp_add, mul_right_comm, Complex.two_cosh, add_mul, hexp]
  have hne : 2 * Complex.exp z ≠ 0 := mul_ne_zero two_ne_zero (Complex.exp_ne_zero z)
  rw [Complex.coth_def, hadd, hsub]
  field_simp [hz, hne]

/-- Negative-exponential ratio `coth z = (1 + exp (-2 * z)) / (1 - exp (-2 * z))` when
`sinh z ≠ 0`. -/
theorem coth_eq_one_add_exp_neg_two_mul_div {z : ℂ} (hz : Complex.sinh z ≠ 0) :
    Complex.coth z = (1 + Complex.exp (-2 * z)) / (1 - Complex.exp (-2 * z)) := by
  rw [coth_eq_exp_two_mul_add_one_div_sub hz]
  have hprod : Complex.exp (2 * z) * Complex.exp (-2 * z) = 1 := by
    rw [← Complex.exp_add, show 2 * z + (-2 * z) = 0 by ring, Complex.exp_zero]
  have hne_sub : Complex.exp (2 * z) - 1 ≠ 0 := exp_two_mul_sub_one_ne_zero_iff.mpr hz
  have hne_neg : 1 - Complex.exp (-2 * z) ≠ 0 := one_sub_exp_neg_two_mul_ne_zero_iff.mpr hz
  rw [div_eq_div_iff hne_sub hne_neg]
  linear_combination -2 * hprod

/-- Complex hyperbolic Pythagorean identity `coth z ^ 2 - 1 = 1 / sinh z ^ 2` when
`sinh z ≠ 0`. -/
theorem coth_sq_sub_one {z : ℂ} (hz : Complex.sinh z ≠ 0) :
    Complex.coth z ^ 2 - 1 = 1 / Complex.sinh z ^ 2 := by
  rw [Complex.coth_def]
  have hpyth := Complex.cosh_sq_sub_sinh_sq z
  field_simp [hz]
  linear_combination hpyth

/-- Difference identity `coth u - coth v = sinh (v - u) / (sinh u * sinh v)` for `u, v : ℂ`
with `sinh u ≠ 0` and `sinh v ≠ 0`. -/
theorem coth_sub_coth {u v : ℂ} (hu : Complex.sinh u ≠ 0) (hv : Complex.sinh v ≠ 0) :
    Complex.coth u - Complex.coth v =
      Complex.sinh (v - u) / (Complex.sinh u * Complex.sinh v) := by
  rw [Complex.coth_def, Complex.coth_def, Complex.sinh_sub]
  field_simp [hu, hv]

/-- Signed exponential difference identity
`coth (x - y) * (exp (2 * b * x) - exp (2 * b * y)) = b * (exp (2 * b * x) + exp (2 * b * y))`
for `b ∈ {1, -1}` when `sinh (x - y) ≠ 0`. -/
theorem coth_mul_exp_sub_exp {x y b : ℂ} (hb : b = 1 ∨ b = -1)
    (hxy : Complex.sinh (x - y) ≠ 0) :
    Complex.coth (x - y) * (Complex.exp (2 * b * x) - Complex.exp (2 * b * y)) =
      b * (Complex.exp (2 * b * x) + Complex.exp (2 * b * y)) := by
  rcases hb with rfl | rfl
  · rw [coth_eq_exp_two_mul_add_one_div_sub hxy]
    set E : ℂ := Complex.exp (2 * (x - y))
    set F : ℂ := Complex.exp (2 * y)
    have hne : E - 1 ≠ 0 := exp_two_mul_sub_one_ne_zero_iff.mpr hxy
    have hx : Complex.exp (2 * 1 * x) = E * F := by rw [← Complex.exp_add]; congr 1; ring
    have hy : Complex.exp (2 * 1 * y) = F := by congr 1; ring
    rw [hx, hy]
    field_simp [hne]
  · rw [coth_eq_one_add_exp_neg_two_mul_div hxy]
    set E : ℂ := Complex.exp (-2 * (x - y))
    set F : ℂ := Complex.exp (-2 * y)
    have hne : 1 - E ≠ 0 := one_sub_exp_neg_two_mul_ne_zero_iff.mpr hxy
    have hx : Complex.exp (2 * (-1) * x) = E * F := by rw [← Complex.exp_add]; congr 1; ring
    have hy : Complex.exp (2 * (-1) * y) = F := by congr 1; ring
    rw [hx, hy]
    field_simp [hne]
    ring

/-- Three-term cotangent product identity
`coth u * coth v + coth v * coth w + coth w * coth u = -1` for `u + v + w = 0` with
`sinh u ≠ 0`, `sinh v ≠ 0`, and `sinh w ≠ 0`. -/
theorem coth_three_sum_eq_neg_one {u v w : ℂ} (hsum : u + v + w = 0)
    (hu : Complex.sinh u ≠ 0) (hv : Complex.sinh v ≠ 0) (hw : Complex.sinh w ≠ 0) :
    Complex.coth u * Complex.coth v + Complex.coth v * Complex.coth w +
      Complex.coth w * Complex.coth u = -1 := by
  have hw_eq : w = -(u + v) := eq_neg_of_add_eq_zero_right hsum
  have hcw : Complex.cosh w =
      Complex.cosh u * Complex.cosh v + Complex.sinh u * Complex.sinh v := by
    rw [hw_eq, Complex.cosh_neg, Complex.cosh_add]
  have hsw : Complex.sinh w =
      -(Complex.sinh u * Complex.cosh v + Complex.cosh u * Complex.sinh v) := by
    rw [hw_eq, Complex.sinh_neg, Complex.sinh_add]
  rw [Complex.coth_def, Complex.coth_def, Complex.coth_def]
  field_simp [hu, hv, hw]
  rw [hcw, hsw]
  ring

/-- Cyclic three-point identity
`coth (a - b) * coth (a - c) + coth (a - b) * coth (c - b) + coth (a - c) * coth (b - c) = 1`
whenever `sinh (a - b) ≠ 0`, `sinh (a - c) ≠ 0`, and `sinh (b - c) ≠ 0`. -/
theorem coth_three_cyclic {a b c : ℂ} (hab : Complex.sinh (a - b) ≠ 0)
    (hac : Complex.sinh (a - c) ≠ 0) (hbc : Complex.sinh (b - c) ≠ 0) :
    Complex.coth (a - b) * Complex.coth (a - c) + Complex.coth (a - b) * Complex.coth (c - b) +
      Complex.coth (a - c) * Complex.coth (b - c) = 1 := by
  have hca : Complex.sinh (c - a) ≠ 0 := by
    rw [show c - a = -(a - c) by ring, Complex.sinh_neg]
    exact neg_ne_zero.mpr hac
  have h3 := coth_three_sum_eq_neg_one (u := a - b) (v := b - c) (w := c - a)
    (by ring) hab hbc hca
  have hac_eq : Complex.coth (a - c) = -Complex.coth (c - a) := by
    rw [show a - c = -(c - a) by ring, Complex.coth_neg]
  have hcb_eq : Complex.coth (c - b) = -Complex.coth (b - c) := by
    rw [show c - b = -(b - c) by ring, Complex.coth_neg]
  rw [hac_eq, hcb_eq]
  linear_combination -h3

end CothIdentities

/-! ### Multi-Parameter $A_n$ Trigonometric Prepotential and Domain -/

section AnTrigSetup

variable {n : ℕ}

/-- The multi-parameter $A_n$-type trigonometric prepotential (`\eqref{eqn: An trig sol}`). -/
noncomputable def anTrigPotential (a b c : ℂ) (m : Fin n → ℂ) (y : Fin n → ℂ) : ℂ :=
  (∑ i : Fin n, ∑ j : Fin n,
      if i < j then m i * m j * Complex.cothPotential (y i - y j) else 0) +
    (a / 6) * (∑ i : Fin n, m i * y i) ^ 3 +
    (b / 2) * (∑ i : Fin n, m i * y i) * (∑ j : Fin n, m j * y j ^ 2) +
    (c / 6) * ∑ i : Fin n, m i * y i ^ 3

/-- Definitional unfolding of `anTrigPotential`. -/
theorem anTrigPotential_def (a b c : ℂ) (m y : Fin n → ℂ) :
    anTrigPotential a b c m y =
      (∑ i : Fin n, ∑ j : Fin n,
          if i < j then m i * m j * Complex.cothPotential (y i - y j) else 0) +
        (a / 6) * (∑ i : Fin n, m i * y i) ^ 3 +
        (b / 2) * (∑ i : Fin n, m i * y i) * (∑ j : Fin n, m j * y j ^ 2) +
        (c / 6) * ∑ i : Fin n, m i * y i ^ 3 := by
  rfl

/-- Parameter sum $M = \sum_{i=1}^n m_i$. -/
def anTrigParamSum (m : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, m i

/-- Definitional unfolding of `anTrigParamSum`. -/
theorem anTrigParamSum_def (m : Fin n → ℂ) : anTrigParamSum m = ∑ i : Fin n, m i := by
  rfl

/-- Open regular domain for `anTrigPotential`, requiring `1 - exp (-2 * (y i - y j)) ∈ slitPlane`
for all `i < j`. -/
def anTrigDomain (n : ℕ) : Set (Fin n → ℂ) :=
  {y | ∀ i j : Fin n, i < j → 1 - Complex.exp (-2 * (y i - y j)) ∈ Complex.slitPlane}

/-- Membership characterization of `anTrigDomain`. -/
theorem anTrigDomain_def (n : ℕ) (y : Fin n → ℂ) :
    y ∈ anTrigDomain n ↔
      ∀ i j : Fin n, i < j → 1 - Complex.exp (-2 * (y i - y j)) ∈ Complex.slitPlane := by
  rfl

/-- `anTrigDomain n` is open in `Fin n → ℂ`. -/
theorem isOpen_anTrigDomain (n : ℕ) : IsOpen (anTrigDomain n) := by
  let S : Finset (Fin n × Fin n) := Finset.univ.filter (fun p ↦ p.1 < p.2)
  rw [show anTrigDomain n =
      ⋂ p ∈ (S : Set (Fin n × Fin n)),
        {y : Fin n → ℂ | 1 - Complex.exp (-2 * (y p.1 - y p.2)) ∈ Complex.slitPlane} from by
      ext y; simp [anTrigDomain_def, S]]
  refine S.finite_toSet.isOpen_biInter fun p _ ↦ ?_
  refine Complex.isOpen_slitPlane.preimage ?_
  exact continuous_const.sub
    (Complex.continuous_exp.comp (continuous_const.mul
      ((continuous_apply p.1).sub (continuous_apply p.2))))

/-- Concrete witness point $y_i = n - i$ inside `anTrigDomain n`. -/
def anTrigWitness (n : ℕ) : Fin n → ℂ :=
  fun i ↦ ((n - (i : ℕ) : ℕ) : ℂ)

/-- Definitional unfolding of `anTrigWitness`. -/
theorem anTrigWitness_def (n : ℕ) :
    anTrigWitness n = fun i : Fin n ↦ ((n - (i : ℕ) : ℕ) : ℂ) := by
  rfl

/-- Entry evaluation of `anTrigWitness`. -/
theorem anTrigWitness_apply (n : ℕ) (i : Fin n) :
    anTrigWitness n i = ((n - (i : ℕ) : ℕ) : ℂ) := by
  rfl

/-- `anTrigWitness n` belongs to `anTrigDomain n`, proving nonemptiness for every `n : ℕ`. -/
theorem anTrigWitness_mem_anTrigDomain (n : ℕ) : anTrigWitness n ∈ anTrigDomain n := by
  rw [anTrigDomain_def]
  intro i j hij
  left
  have hlt : (i : ℕ) < (j : ℕ) := hij
  have hj : (j : ℕ) < n := j.isLt
  have hd_pos : 0 < (((n - (i : ℕ) : ℕ) : ℝ) - ((n - (j : ℕ) : ℕ) : ℝ)) := by
    have h1 : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := Nat.cast_lt.mpr hlt
    have h2 : ((j : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hj
    rw [Nat.cast_sub (hlt.le.trans hj.le), Nat.cast_sub hj.le]
    linarith
  have hdiff : anTrigWitness n i - anTrigWitness n j =
      ((((n - (i : ℕ) : ℕ) : ℝ) - ((n - (j : ℕ) : ℕ) : ℝ) : ℝ) : ℂ) := by
    simp [anTrigWitness_apply]
  rw [hdiff, show (-2 : ℂ) *
        ((((n - (i : ℕ) : ℕ) : ℝ) - ((n - (j : ℕ) : ℕ) : ℝ) : ℝ) : ℂ) =
      ((-2 * (((n - (i : ℕ) : ℕ) : ℝ) - ((n - (j : ℕ) : ℕ) : ℝ)) : ℝ) : ℂ) by
      push_cast; ring,
    ← Complex.ofReal_exp]
  simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, sub_pos]
  exact Real.exp_lt_one_iff.mpr (by linarith)

/-- Along `y ∈ anTrigDomain n`, `Complex.sinh (y i - y j) ≠ 0` whenever `i ≠ j`. -/
theorem sinh_sub_ne_zero_of_mem_anTrigDomain {y : Fin n → ℂ} (hy : y ∈ anTrigDomain n)
    {i j : Fin n} (hij : i ≠ j) : Complex.sinh (y i - y j) ≠ 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact one_sub_exp_neg_two_mul_ne_zero_iff.mp (Complex.slitPlane_ne_zero (hy i j hlt))
  · have hji : Complex.sinh (y j - y i) ≠ 0 :=
      one_sub_exp_neg_two_mul_ne_zero_iff.mp (Complex.slitPlane_ne_zero (hy j i hgt))
    rw [show y i - y j = -(y j - y i) by ring, Complex.sinh_neg]
    exact neg_ne_zero.mpr hji

private noncomputable def anTrigPairLinear (i j : Fin n) : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
  (LinearMap.proj i : (Fin n → ℂ) →ₗ[ℂ] ℂ) - LinearMap.proj j

private lemma anTrigPairLinear_single (i j k : Fin n) :
    anTrigPairLinear i j (Pi.single k 1) =
      (if k = i then (1 : ℂ) else 0) - (if k = j then 1 else 0) := by
  simp only [anTrigPairLinear, LinearMap.sub_apply, LinearMap.proj_apply, Pi.single_apply,
    eq_comm]

private lemma contDiffAt_anTrigPair {m : ℕ∞ω} (i j : Fin n) (c : ℂ) {y : Fin n → ℂ}
    (hy : y ∈ anTrigDomain n) :
    ContDiffAt ℂ m
      (fun z ↦ if i < j then c * Complex.cothPotential (anTrigPairLinear i j z + 0) else 0)
      y := by
  by_cases hij : i < j
  · simp only [hij, ↓reduceIte]
    refine contDiffAt_const.mul (contDiffAt_comp_linear (anTrigPairLinear i j) 0 ?_)
    exact Complex.contDiffAt_cothPotential (by simpa [anTrigPairLinear] using hy i j hij)
  · simp only [hij, ↓reduceIte]; exact contDiffAt_const

private noncomputable def anTrigNonPolyPart (m : Fin n → ℂ) (y : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, ∑ j : Fin n,
    if i < j then m i * m j * Complex.cothPotential (anTrigPairLinear i j y + 0) else 0

private noncomputable def anTrigCubicAPart (a : ℂ) (m : Fin n → ℂ) (y : Fin n → ℂ) : ℂ :=
  (a / 6) * (∑ i : Fin n, m i * y i) ^ 3

private noncomputable def anTrigCubicBPart (b : ℂ) (m : Fin n → ℂ) (y : Fin n → ℂ) : ℂ :=
  (b / 2) * (∑ i : Fin n, m i * y i) * (∑ j : Fin n, m j * y j ^ 2)

private noncomputable def anTrigCubicCPart (c : ℂ) (m : Fin n → ℂ) (y : Fin n → ℂ) : ℂ :=
  (c / 6) * ∑ i : Fin n, m i * y i ^ 3

private lemma anTrigPotential_eq_parts (a b c : ℂ) (m : Fin n → ℂ) :
    anTrigPotential a b c m =
      fun y ↦ anTrigNonPolyPart m y + anTrigCubicAPart a m y +
        anTrigCubicBPart b m y + anTrigCubicCPart c m y := by
  funext y
  simp [anTrigPotential_def, anTrigNonPolyPart, anTrigCubicAPart, anTrigCubicBPart,
    anTrigCubicCPart, anTrigPairLinear]

private lemma contDiffAt_anTrigNonPolyPart {k : ℕ∞ω} {m : Fin n → ℂ} {y : Fin n → ℂ}
    (hy : y ∈ anTrigDomain n) : ContDiffAt ℂ k (anTrigNonPolyPart m) y :=
  ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ contDiffAt_anTrigPair i j (m i * m j) hy

private lemma contDiff_anTrigCubicAPart {k : ℕ∞ω} (a : ℂ) (m : Fin n → ℂ) :
    ContDiff ℂ k (anTrigCubicAPart a m) :=
  contDiff_const.mul ((ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_apply ℂ _ i)).pow 3)

private lemma contDiff_anTrigCubicBPart {k : ℕ∞ω} (b : ℂ) (m : Fin n → ℂ) :
    ContDiff ℂ k (anTrigCubicBPart b m) :=
  (contDiff_const.mul (ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_apply ℂ _ i))).mul
    (ContDiff.sum fun j _ ↦ contDiff_const.mul ((contDiff_apply ℂ _ j).pow 2))

private lemma contDiff_anTrigCubicCPart {k : ℕ∞ω} (c : ℂ) (m : Fin n → ℂ) :
    ContDiff ℂ k (anTrigCubicCPart c m) :=
  contDiff_const.mul (ContDiff.sum fun i _ ↦ contDiff_const.mul ((contDiff_apply ℂ _ i).pow 3))

/-- Pointwise $C^m$ regularity of `anTrigPotential` at every `y ∈ anTrigDomain n`. -/
theorem contDiffAt_anTrigPotential {a b c : ℂ} {m : Fin n → ℂ} {k : ℕ∞ω} {y : Fin n → ℂ}
    (hy : y ∈ anTrigDomain n) :
    ContDiffAt ℂ k (anTrigPotential a b c m) y := by
  rw [anTrigPotential_eq_parts]
  exact (((contDiffAt_anTrigNonPolyPart hy).add
    (contDiff_anTrigCubicAPart a m).contDiffAt).add
      (contDiff_anTrigCubicBPart b m).contDiffAt).add
        (contDiff_anTrigCubicCPart c m).contDiffAt

/-- Global $C^m$ regularity of `anTrigPotential` on `anTrigDomain n`. -/
theorem contDiffOn_anTrigPotential {a b c : ℂ} {m : Fin n → ℂ} {k : ℕ∞ω} :
    ContDiffOn ℂ k (anTrigPotential a b c m) (anTrigDomain n) :=
  fun _ hy ↦ (contDiffAt_anTrigPotential hy).contDiffWithinAt

end AnTrigSetup

/-! ### Shorthand `anTrigBeta` and Third-Order Derivative Blocks (Lemma 4.2) -/

section AnTrigThirdDeriv

variable {n : ℕ}

/-- Shorthand $\beta_{ij} = \coth(y_i - y_j)$ for $i \neq j$ and $0$ for $i = j$
(`\eqref{eqn: An trig beta def}`). -/
noncomputable def anTrigBeta (y : Fin n → ℂ) (i j : Fin n) : ℂ :=
  if i = j then 0 else Complex.coth (y i - y j)

/-- Definitional unfolding of `anTrigBeta`. -/
theorem anTrigBeta_def (y : Fin n → ℂ) (i j : Fin n) :
    anTrigBeta y i j = if i = j then 0 else Complex.coth (y i - y j) := by
  rfl

/-- Diagonal vanishing `anTrigBeta y i i = 0`. -/
@[simp, grind =]
theorem anTrigBeta_self (y : Fin n → ℂ) (i : Fin n) : anTrigBeta y i i = 0 := by
  simp [anTrigBeta_def]

/-- Off-diagonal evaluation of `anTrigBeta`. -/
theorem anTrigBeta_of_ne (y : Fin n → ℂ) {i j : Fin n} (hij : i ≠ j) :
    anTrigBeta y i j = Complex.coth (y i - y j) := by
  simp [anTrigBeta_def, hij]

/-- Antisymmetry $\beta_{ji} = -\beta_{ij}$. -/
theorem anTrigBeta_swap (y : Fin n → ℂ) (i j : Fin n) :
    anTrigBeta y j i = -anTrigBeta y i j := by
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    rw [anTrigBeta_of_ne y h', anTrigBeta_of_ne y h, show y j - y i = -(y i - y j) by ring,
      Complex.coth_neg]

/-- Cyclic three-index identity $\beta_{ij}\beta_{ik} + \beta_{ij}\beta_{kj} +
\beta_{ik}\beta_{jk} = 1$ for pairwise distinct `i, j, k` on `anTrigDomain n`. -/
theorem anTrigBeta_three_cyclic {y : Fin n → ℂ} (hy : y ∈ anTrigDomain n)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    anTrigBeta y i j * anTrigBeta y i k + anTrigBeta y i j * anTrigBeta y k j +
      anTrigBeta y i k * anTrigBeta y j k = 1 := by
  rw [anTrigBeta_of_ne y hij, anTrigBeta_of_ne y hik, anTrigBeta_of_ne y (Ne.symm hjk),
    anTrigBeta_of_ne y hjk]
  exact coth_three_cyclic (sinh_sub_ne_zero_of_mem_anTrigDomain hy hij)
    (sinh_sub_ne_zero_of_mem_anTrigDomain hy hik) (sinh_sub_ne_zero_of_mem_anTrigDomain hy hjk)

/-- Polynomial rank-1 block $W_{krs} = a m_k m_r m_s$ in Lemma 4.2. -/
def anTrigW (a : ℂ) (m : Fin n → ℂ) (k r s : Fin n) : ℂ :=
  a * m k * m r * m s

/-- Definitional unfolding of `anTrigW`. -/
theorem anTrigW_def (a : ℂ) (m : Fin n → ℂ) (k r s : Fin n) :
    anTrigW a m k r s = a * m k * m r * m s := by
  rfl

/-- Symmetry of `anTrigW` in its first two indices. -/
theorem anTrigW_symm_fst_snd (a : ℂ) (m : Fin n → ℂ) (k r s : Fin n) :
    anTrigW a m k r s = anTrigW a m r k s := by
  simp only [anTrigW_def]; ring

/-- Symmetry of `anTrigW` in its last two indices. -/
theorem anTrigW_symm_snd_thd (a : ℂ) (m : Fin n → ℂ) (k r s : Fin n) :
    anTrigW a m k r s = anTrigW a m k s r := by
  simp only [anTrigW_def]; ring

/-- Symmetry of `anTrigW` in its first and third indices. -/
theorem anTrigW_symm_fst_thd (a : ℂ) (m : Fin n → ℂ) (k r s : Fin n) :
    anTrigW a m k r s = anTrigW a m s r k := by
  simp only [anTrigW_def]; ring

/-- The trigonometric and $(b, c)$-dependent block $V_{krs}$ in Lemma 4.2. -/
noncomputable def anTrigV (b c : ℂ) (m : Fin n → ℂ) (y : Fin n → ℂ) (k r s : Fin n) : ℂ :=
  (if k = r ∧ r = s then m k * (∑ q : Fin n, m q * anTrigBeta y k q + c) else 0) +
    (if k = r then m k * m s * anTrigBeta y s k else 0) +
    (if k = s then m k * m r * anTrigBeta y r k else 0) +
    (if r = s then m k * m r * anTrigBeta y k r else 0) +
    (if k = r then b * m k * m s else 0) +
    (if k = s then b * m k * m r else 0) +
    (if r = s then b * m k * m r else 0)

/-- Definitional unfolding of `anTrigV`. -/
theorem anTrigV_def (b c : ℂ) (m y : Fin n → ℂ) (k r s : Fin n) :
    anTrigV b c m y k r s =
      (if k = r ∧ r = s then m k * (∑ q : Fin n, m q * anTrigBeta y k q + c) else 0) +
        (if k = r then m k * m s * anTrigBeta y s k else 0) +
        (if k = s then m k * m r * anTrigBeta y r k else 0) +
        (if r = s then m k * m r * anTrigBeta y k r else 0) +
        (if k = r then b * m k * m s else 0) +
        (if k = s then b * m k * m r else 0) +
        (if r = s then b * m k * m r else 0) := by
  rfl

/-- Symmetry of `anTrigV` in its first two indices. -/
theorem anTrigV_symm_fst_snd (b c : ℂ) (m y : Fin n → ℂ) (k r s : Fin n) :
    anTrigV b c m y k r s = anTrigV b c m y r k s := by
  simp only [anTrigV_def]
  by_cases hkr : k = r <;> by_cases hks : k = s <;> by_cases hrs : r = s <;>
    simp_all [eq_comm] <;> ring

/-- Symmetry of `anTrigV` in its last two indices. -/
theorem anTrigV_symm_snd_thd (b c : ℂ) (m y : Fin n → ℂ) (k r s : Fin n) :
    anTrigV b c m y k r s = anTrigV b c m y k s r := by
  simp only [anTrigV_def]
  by_cases hkr : k = r <;> by_cases hks : k = s <;> by_cases hrs : r = s <;>
    simp_all [eq_comm]

/-- Symmetry of `anTrigV` in its first and third indices. -/
theorem anTrigV_symm_fst_thd (b c : ℂ) (m y : Fin n → ℂ) (k r s : Fin n) :
    anTrigV b c m y k r s = anTrigV b c m y s r k := by
  rw [anTrigV_symm_fst_snd, anTrigV_symm_snd_thd, anTrigV_symm_fst_snd]

private lemma iteratedDeriv_three_mul_cube (c z : ℂ) :
    iteratedDeriv 3 (fun w : ℂ ↦ c * w ^ 3) z = 6 * c := by
  have hd1 : ∀ w : ℂ, deriv (fun u : ℂ ↦ c * u ^ 3) w = 3 * c * w ^ 2 := fun w ↦
    (((hasDerivAt_pow 3 w).const_mul c).congr_deriv (by ring)).deriv
  have hd2 : ∀ w : ℂ, deriv (deriv (fun u : ℂ ↦ c * u ^ 3)) w = 6 * c * w := fun w ↦ by
    rw [funext hd1]
    exact (((hasDerivAt_pow 2 w).const_mul (3 * c)).congr_deriv (by simp; ring)).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, funext hd2]
  exact (((hasDerivAt_id z).const_mul (6 * c)).congr_deriv (by ring)).deriv

private lemma sum_pair_eq_of_support {g : Fin n → Fin n → ℂ} {a b : Fin n} (hab : a ≠ b)
    (hsupp : ∀ i j : Fin n, g i j ≠ 0 → (i = a ∧ j = b) ∨ (i = b ∧ j = a)) :
    (∑ i : Fin n, ∑ j : Fin n, g i j) = g a b + g b a := by
  have hrow : ∀ i : Fin n, i ≠ a → i ≠ b → (∑ j : Fin n, g i j) = 0 := fun i hia hib ↦
    Finset.sum_eq_zero fun j _ ↦ by
      by_contra hnz
      rcases hsupp i j hnz with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
  have ha_col : (∑ j : Fin n, g a j) = g a b := by
    refine Finset.sum_eq_single b (fun j _ hjb ↦ ?_) (fun h ↦ absurd (Finset.mem_univ b) h)
    by_contra hnz
    rcases hsupp a j hnz with ⟨_, rfl⟩ | ⟨hba, _⟩
    · exact hjb rfl
    · exact hab hba
  have hb_col : (∑ j : Fin n, g b j) = g b a := by
    refine Finset.sum_eq_single a (fun j _ hja ↦ ?_) (fun h ↦ absurd (Finset.mem_univ a) h)
    by_contra hnz
    rcases hsupp b j hnz with ⟨hba, _⟩ | ⟨_, rfl⟩
    · exact hab.symm hba
    · exact hja rfl
  rw [Finset.sum_eq_add a b hab (fun i _ h ↦ hrow i h.1 h.2)
      (fun h ↦ absurd (Finset.mem_univ a) h) (fun h ↦ absurd (Finset.mem_univ b) h),
    ha_col, hb_col]

private lemma thirdPartial_nonPoly_pair_case (m y : Fin n → ℂ) {u w : Fin n} (huw : u ≠ w) :
    (∑ i : Fin n, ∑ j : Fin n,
        if i < j then
          m i * m j * anTrigPairLinear i j (Pi.single u 1) *
            anTrigPairLinear i j (Pi.single u 1) *
            anTrigPairLinear i j (Pi.single w 1) * anTrigBeta y i j
        else 0) = m u * m w * anTrigBeta y w u := by
  let f : Fin n → Fin n → ℂ := fun i j ↦
    if i < j then
      m i * m j * anTrigPairLinear i j (Pi.single u 1) * anTrigPairLinear i j (Pi.single u 1) *
        anTrigPairLinear i j (Pi.single w 1) * anTrigBeta y i j
    else 0
  change (∑ i : Fin n, ∑ j : Fin n, f i j) = _
  have hlt_eq : ∀ {i j : Fin n}, i < j → f i j =
      m i * m j * ((if u = i then 1 else 0) - (if u = j then 1 else 0)) *
        ((if u = i then 1 else 0) - (if u = j then 1 else 0)) *
        ((if w = i then 1 else 0) - (if w = j then 1 else 0)) * anTrigBeta y i j := fun hij ↦ by
    simp only [f, hij, ↓reduceIte, anTrigPairLinear_single]
  have hsupp : ∀ i j : Fin n, f i j ≠ 0 → (i = u ∧ j = w) ∨ (i = w ∧ j = u) := by
    intro i j hnz
    by_cases hij : i < j
    · have hu : u = i ∨ u = j := by by_contra hnot; simp_all [hlt_eq hij]
      have hw : w = i ∨ w = j := by by_contra hnot; simp_all [hlt_eq hij]
      rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
      · exact absurd rfl huw
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl huw
    · simp [f, hij] at hnz
  rw [sum_pair_eq_of_support huw hsupp]
  rcases lt_trichotomy u w with hlt | rfl | hgt
  · rw [hlt_eq hlt, show f w u = 0 by simp [f, hlt.not_gt], anTrigBeta_swap y w u]
    simp only [hlt.ne, hlt.ne', ↓reduceIte]; ring
  · exact absurd rfl huw
  · rw [hlt_eq hgt, show f u w = 0 by simp [f, hgt.not_gt]]
    simp only [hgt.ne, hgt.ne', ↓reduceIte]; ring

private lemma thirdPartial_nonPoly_sum_pair (m y : Fin n → ℂ) (k r s : Fin n) :
    (∑ i : Fin n, ∑ j : Fin n,
        if i < j then
          m i * m j * anTrigPairLinear i j (Pi.single k 1) *
            anTrigPairLinear i j (Pi.single r 1) *
            anTrigPairLinear i j (Pi.single s 1) * anTrigBeta y i j
        else 0) =
      (if k = r ∧ r = s then m k * ∑ q : Fin n, m q * anTrigBeta y k q else 0) +
        (if k = r then m k * m s * anTrigBeta y s k else 0) +
        (if k = s then m k * m r * anTrigBeta y r k else 0) +
        (if r = s then m k * m r * anTrigBeta y k r else 0) := by
  let f : Fin n → Fin n → ℂ := fun i j ↦
    if i < j then
      m i * m j * anTrigPairLinear i j (Pi.single k 1) * anTrigPairLinear i j (Pi.single r 1) *
        anTrigPairLinear i j (Pi.single s 1) * anTrigBeta y i j
    else 0
  change (∑ i : Fin n, ∑ j : Fin n, f i j) = _
  have hlt_eq : ∀ {i j : Fin n}, i < j → f i j =
      m i * m j * ((if k = i then 1 else 0) - (if k = j then 1 else 0)) *
        ((if r = i then 1 else 0) - (if r = j then 1 else 0)) *
        ((if s = i then 1 else 0) - (if s = j then 1 else 0)) * anTrigBeta y i j := fun hij ↦ by
    simp only [f, hij, ↓reduceIte, anTrigPairLinear_single]
  by_cases hkr : k = r <;> by_cases hrs : r = s
  · subst hkr; subst hrs
    simp only [↓reduceIte, anTrigBeta_self, mul_zero, add_zero]
    have hzero : ∀ {i j : Fin n}, k ≠ i → k ≠ j → f i j = 0 := fun {i j} hki hkj ↦ by
      by_cases hij : i < j
      · simp [hlt_eq hij, hki, hkj]
      · simp [f, hij]
    have hfk : f k k = 0 := by simp [f]
    calc (∑ i : Fin n, ∑ j : Fin n, f i j)
        = (∑ j : Fin n, f k j) + ∑ i ∈ Finset.univ.erase k, ∑ j : Fin n, f i j := by
            rw [← Finset.add_sum_erase Finset.univ (fun i ↦ ∑ j : Fin n, f i j)
              (Finset.mem_univ k)]
      _ = (∑ j : Fin n, f k j) + ∑ i ∈ Finset.univ.erase k, f i k := by
            congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
            exact Finset.sum_eq_single k
              (fun j _ hjk ↦ hzero (Finset.ne_of_mem_erase hi).symm hjk.symm)
              (fun hk ↦ absurd (Finset.mem_univ k) hk)
      _ = ∑ q : Fin n, (f k q + f q k) := by
            rw [← Finset.add_sum_erase Finset.univ (fun j ↦ f k j) (Finset.mem_univ k),
              hfk, zero_add, ← Finset.sum_add_distrib,
              ← Finset.add_sum_erase Finset.univ (fun q ↦ f k q + f q k) (Finset.mem_univ k),
              hfk, add_zero, zero_add]
      _ = m k * ∑ q : Fin n, m q * anTrigBeta y k q := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
            rcases lt_trichotomy k q with hkq | rfl | hqk
            · rw [hlt_eq hkq, show f q k = 0 by simp [f, hkq.not_gt]]
              simp only [hkq.ne, ↓reduceIte]; ring
            · simp [f]
            · rw [hlt_eq hqk, show f k q = 0 by simp [f, hqk.not_gt], anTrigBeta_swap y k q]
              simp only [hqk.ne', ↓reduceIte]; ring
  · subst hkr
    simp only [hrs, ↓reduceIte, and_false, zero_add, add_zero]
    exact thirdPartial_nonPoly_pair_case m y hrs
  · by_cases hks : k = s
    · subst hks; exact absurd hrs.symm hkr
    · subst hrs
      simp only [hkr, false_and, ↓reduceIte, zero_add]
      have hsub : (∑ i : Fin n, ∑ j : Fin n, f i j) =
          ∑ i : Fin n, ∑ j : Fin n, if i < j then
            m i * m j * anTrigPairLinear i j (Pi.single r 1) *
              anTrigPairLinear i j (Pi.single r 1) *
              anTrigPairLinear i j (Pi.single k 1) * anTrigBeta y i j else 0 :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          by_cases hij : i < j
          · simp only [f, hij, ↓reduceIte]; ring
          · simp only [f, hij, ↓reduceIte]
      rw [hsub, thirdPartial_nonPoly_pair_case m y (Ne.symm hkr)]; ring
  · by_cases hks : k = s
    · subst hks
      simp only [hkr, hrs, ↓reduceIte, and_false, zero_add, add_zero]
      have hsub : (∑ i : Fin n, ∑ j : Fin n, f i j) =
          ∑ i : Fin n, ∑ j : Fin n, if i < j then
            m i * m j * anTrigPairLinear i j (Pi.single k 1) *
              anTrigPairLinear i j (Pi.single k 1) *
              anTrigPairLinear i j (Pi.single r 1) * anTrigBeta y i j else 0 :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          by_cases hij : i < j
          · simp only [f, hij, ↓reduceIte]; ring
          · simp only [f, hij, ↓reduceIte]
      rw [hsub, thirdPartial_nonPoly_pair_case m y hkr]
    · simp only [hkr, hks, hrs, ↓reduceIte, false_and, add_zero]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hij : i < j
      · rw [hlt_eq hij]
        have hzero3 : ((if k = i then (1 : ℂ) else 0) - if k = j then 1 else 0) *
            ((if r = i then (1 : ℂ) else 0) - if r = j then 1 else 0) *
            ((if s = i then (1 : ℂ) else 0) - if s = j then 1 else 0) = 0 := by
          by_cases hki : k = i <;> by_cases hkj : k = j <;>
            by_cases hri : r = i <;> by_cases hrj : r = j <;>
            by_cases hsi : s = i <;> by_cases hsj : s = j <;> simp_all
        rw [show m i * m j * ((if k = i then 1 else 0) - if k = j then 1 else 0) *
            ((if r = i then 1 else 0) - if r = j then 1 else 0) *
            ((if s = i then 1 else 0) - if s = j then 1 else 0) * anTrigBeta y i j =
            m i * m j * (((if k = i then 1 else 0) - if k = j then 1 else 0) *
              ((if r = i then 1 else 0) - if r = j then 1 else 0) *
              ((if s = i then 1 else 0) - if s = j then 1 else 0)) * anTrigBeta y i j by ring,
          hzero3, mul_zero, zero_mul]
      · simp [f, hij]

private lemma thirdPartial_anTrigNonPolyPart {m : Fin n → ℂ} {y : Fin n → ℂ}
    (hy : y ∈ anTrigDomain n) (k r s : Fin n) :
    thirdPartial k r s (anTrigNonPolyPart m) y =
      (if k = r ∧ r = s then m k * ∑ q : Fin n, m q * anTrigBeta y k q else 0) +
        (if k = r then m k * m s * anTrigBeta y s k else 0) +
        (if k = s then m k * m r * anTrigBeta y r k else 0) +
        (if r = s then m k * m r * anTrigBeta y k r else 0) := by
  have hsum1 : thirdPartial k r s (fun z ↦ ∑ i : Fin n, ∑ j : Fin n,
      if i < j then m i * m j * Complex.cothPotential (anTrigPairLinear i j z + 0) else 0) y =
      ∑ i : Fin n, thirdPartial k r s (fun z ↦ ∑ j : Fin n,
        if i < j then m i * m j * Complex.cothPotential (anTrigPairLinear i j z + 0) else 0) y :=
    thirdPartial_sum Finset.univ _
      (fun i _ ↦ ContDiffAt.sum fun j _ ↦ contDiffAt_anTrigPair i j (m i * m j) hy) k r s
  change thirdPartial k r s (fun z ↦ ∑ i : Fin n, ∑ j : Fin n,
      if i < j then m i * m j * Complex.cothPotential (anTrigPairLinear i j z + 0) else 0) y = _
  rw [hsum1]
  have hterm : ∀ i j : Fin n,
      thirdPartial k r s (fun z ↦
        if i < j then m i * m j * Complex.cothPotential (anTrigPairLinear i j z + 0) else 0) y =
      if i < j then
        m i * m j * anTrigPairLinear i j (Pi.single k 1) *
          anTrigPairLinear i j (Pi.single r 1) *
          anTrigPairLinear i j (Pi.single s 1) * anTrigBeta y i j
      else 0 := fun i j ↦ by
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      have hcd : ContDiffAt ℂ 3 Complex.cothPotential (anTrigPairLinear i j y + 0) :=
        Complex.contDiffAt_cothPotential (by simpa [anTrigPairLinear] using hy i j hij)
      rw [thirdPartial_const_mul, thirdPartial_comp_linear (anTrigPairLinear i j) 0 hcd,
        show anTrigPairLinear i j y + 0 = y i - y j by simp [anTrigPairLinear],
        Complex.iteratedDeriv_three_cothPotential (hy i j hij), anTrigBeta_of_ne y hij.ne]
      ring
    · simp only [hij, ↓reduceIte, thirdPartial_const]
  simp_rw [thirdPartial_sum Finset.univ _ (fun j _ ↦ contDiffAt_anTrigPair _ j _ hy) k r s, hterm]
  exact thirdPartial_nonPoly_sum_pair m y k r s

private lemma thirdPartial_anTrigCubicAPart (a : ℂ) (m : Fin n → ℂ) (y : Fin n → ℂ)
    (k r s : Fin n) :
    thirdPartial k r s (anTrigCubicAPart a m) y = a * m k * m r * m s := by
  let L : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun z ↦ ∑ i : Fin n, m i * z i
      map_add' := fun x z ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c z ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  have hL : ∀ t : Fin n, L (Pi.single t 1) = m t := fun t ↦ by simp [L, Pi.single_apply]
  have hcomp : anTrigCubicAPart a m = fun z ↦ (a / 6) * (L z + 0) ^ 3 := by
    funext z; simp [anTrigCubicAPart, L]
  rw [hcomp, thirdPartial_comp_linear L 0 (φ := fun u : ℂ ↦ (a / 6) * u ^ 3)
      ((contDiff_const.mul (contDiff_id.pow 3)).contDiffAt),
    hL k, hL r, hL s, iteratedDeriv_three_mul_cube]
  ring

private lemma thirdPartial_anTrigCubicBPart (b : ℂ) (m : Fin n → ℂ) (y : Fin n → ℂ)
    (k r s : Fin n) :
    thirdPartial k r s (anTrigCubicBPart b m) y =
      (if k = r then b * m k * m s else 0) +
        (if k = s then b * m k * m r else 0) +
        (if r = s then b * m k * m r else 0) := by
  have heq : anTrigCubicBPart b m =
      fun z ↦ ∑ i : Fin n, ∑ j : Fin n, ((b / 2) * m i * m j) * (z i * z j * z j) := by
    funext z; simp only [anTrigCubicBPart, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq, thirdPartial_sum Finset.univ _ (fun i _ ↦ ContDiffAt.sum fun j _ ↦ (contDiff_const.mul
    (((contDiff_apply ℂ _ i).mul (contDiff_apply ℂ _ j)).mul
      (contDiff_apply ℂ _ j))).contDiffAt)]
  have hrow : ∀ i : Fin n,
      thirdPartial k r s (fun z ↦ ∑ j : Fin n, ((b / 2) * m i * m j) * (z i * z j * z j)) y =
      ∑ j : Fin n, ((b / 2) * m i * m j) *
        thirdPartial k r s (fun z ↦ z i * z j * z j) y := fun i ↦ by
    rw [thirdPartial_sum Finset.univ _ (fun j _ ↦ (contDiff_const.mul
      (((contDiff_apply ℂ _ i).mul (contDiff_apply ℂ _ j)).mul
        (contDiff_apply ℂ _ j))).contDiffAt)]
    exact Finset.sum_congr rfl fun j _ ↦ thirdPartial_const_mul _ _ y k r s
  simp_rw [hrow, thirdPartial_cubic_term]
  have hsplit : ∀ i j : Fin n, ((b / 2) * m i * m j) *
        ((if i = k ∧ j = r ∧ j = s then (1 : ℂ) else 0) +
          (if i = k ∧ j = s ∧ j = r then 1 else 0) +
          (if i = r ∧ j = k ∧ j = s then 1 else 0) +
          (if i = r ∧ j = s ∧ j = k then 1 else 0) +
          (if i = s ∧ j = k ∧ j = r then 1 else 0) +
          (if i = s ∧ j = r ∧ j = k then 1 else 0)) =
      (if i = k then if j = r then if r = s then b * m k * m r else 0 else 0 else 0) +
      (if i = r then if j = k then if k = s then b * m k * m r else 0 else 0 else 0) +
      (if i = s then if j = k then if k = r then b * m k * m s else 0 else 0 else 0) := by
    intro i j
    by_cases hik : i = k <;> by_cases hir : i = r <;> by_cases his : i = s <;>
      by_cases hjk : j = k <;> by_cases hjr : j = r <;> by_cases hjs : j = s <;>
      simp_all <;> ring
  have hcol : ∀ (a' b' : Fin n) (d : ℂ),
      (∑ i : Fin n, ∑ j : Fin n, if i = a' then if j = b' then d else 0 else 0) = d :=
    fun a' b' d ↦ by simp
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [hcol k r _, hcol r k _, hcol s k _]
  ring

private lemma thirdPartial_anTrigCubicCPart (c : ℂ) (m : Fin n → ℂ) (y : Fin n → ℂ)
    (k r s : Fin n) :
    thirdPartial k r s (anTrigCubicCPart c m) y = if k = r ∧ r = s then c * m k else 0 := by
  let L : Fin n → (Fin n → ℂ) →ₗ[ℂ] ℂ := fun i ↦ LinearMap.proj i
  have heq : anTrigCubicCPart c m = fun z ↦ ∑ i : Fin n, ((c / 6) * m i) * (L i z + 0) ^ 3 := by
    funext z; simp [anTrigCubicCPart, L, Finset.mul_sum, mul_assoc]
  rw [heq, thirdPartial_sum Finset.univ (fun i z ↦ ((c / 6) * m i) * (L i z + 0) ^ 3)
      (fun i _ ↦ (contDiff_const.mul (((L i).toContinuousLinearMap.contDiff.add
        contDiff_const).pow 3)).contDiffAt)]
  have hterm : ∀ i : Fin n,
      thirdPartial k r s (fun z ↦ ((c / 6) * m i) * (L i z + 0) ^ 3) y =
      if k = r ∧ r = s ∧ i = k then c * m i else 0 := fun i ↦ by
    rw [thirdPartial_const_mul, thirdPartial_comp_linear (L i) 0 (φ := fun u : ℂ ↦ u ^ 3)
        ((contDiff_id.pow 3).contDiffAt),
      show (fun u : ℂ ↦ u ^ 3) = fun u : ℂ ↦ (1 : ℂ) * u ^ 3 by funext u; ring,
      iteratedDeriv_three_mul_cube]
    simp only [L, LinearMap.proj_apply, Pi.single_apply]
    by_cases hki : i = k <;> by_cases hri : i = r <;> by_cases hsi : i = s <;>
      simp_all; ring
  simp_rw [hterm]
  by_cases hkr : k = r
  · subst hkr; by_cases hks : k = s
    · simp [hks]
    · simp [hks]
  · simp [hkr]

/-- **Lemma 4.2**: third-order partial derivatives of
`anTrigPotential` on `anTrigDomain n`. -/
theorem thirdPartial_anTrigPotential {a b c : ℂ} {m : Fin n → ℂ} {y : Fin n → ℂ}
    (hy : y ∈ anTrigDomain n) (k r s : Fin n) :
    thirdPartial k r s (anTrigPotential a b c m) y =
      anTrigW a m k r s + anTrigV b c m y k r s := by
  have hc1 : ContDiffAt ℂ 3 (anTrigNonPolyPart m) y := contDiffAt_anTrigNonPolyPart hy
  have hc2 : ContDiffAt ℂ 3 (anTrigCubicAPart a m) y := (contDiff_anTrigCubicAPart a m).contDiffAt
  have hc3 : ContDiffAt ℂ 3 (anTrigCubicBPart b m) y := (contDiff_anTrigCubicBPart b m).contDiffAt
  have hc4 : ContDiffAt ℂ 3 (anTrigCubicCPart c m) y := (contDiff_anTrigCubicCPart c m).contDiffAt
  rw [anTrigPotential_eq_parts, thirdPartial_add ((hc1.add hc2).add hc3) hc4,
    thirdPartial_add (hc1.add hc2) hc3, thirdPartial_add hc1 hc2,
    thirdPartial_anTrigNonPolyPart hy, thirdPartial_anTrigCubicAPart,
    thirdPartial_anTrigCubicBPart, thirdPartial_anTrigCubicCPart, anTrigW_def, anTrigV_def]
  by_cases hkr : k = r <;> by_cases hks : k = s <;> by_cases hrs : r = s <;>
    simp [hkr, hks, hrs] <;> ring

/-- Matrix form of Lemma 4.2. -/
theorem thirdDerivMatrix_anTrigPotential {a b c : ℂ} {m : Fin n → ℂ} {y : Fin n → ℂ}
    (hy : y ∈ anTrigDomain n) (k : Fin n) :
    thirdDerivMatrix (anTrigPotential a b c m) k y =
      Matrix.of fun r s ↦ anTrigW a m k r s + anTrigV b c m y k r s := by
  ext r s; rw [thirdDerivMatrix_apply, Matrix.of_apply, thirdPartial_anTrigPotential hy]

end AnTrigThirdDeriv

/-! ### Metric $\eta$, Its Determinant, and Explicit Inverse (Lemmas 4.3--4.4) -/

section AnTrigMetric

variable {n : ℕ}

/-- The constant metric $\eta_{rs} = (a M + 2 b) m_r m_s + \delta_{rs}(b M + c) m_r$
(Lemma 4.3). -/
def anTrigEta (a b c : ℂ) (m : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun r s ↦
    (a * anTrigParamSum m + 2 * b) * m r * m s +
      if r = s then (b * anTrigParamSum m + c) * m r else 0

/-- Definitional unfolding of `anTrigEta`. -/
theorem anTrigEta_def (a b c : ℂ) (m : Fin n → ℂ) :
    anTrigEta a b c m = Matrix.of fun r s ↦
      (a * anTrigParamSum m + 2 * b) * m r * m s +
        if r = s then (b * anTrigParamSum m + c) * m r else 0 := by
  rfl

/-- Entry evaluation of `anTrigEta`. -/
@[simp, grind =]
theorem anTrigEta_apply (a b c : ℂ) (m : Fin n → ℂ) (r s : Fin n) :
    anTrigEta a b c m r s =
      (a * anTrigParamSum m + 2 * b) * m r * m s +
        if r = s then (b * anTrigParamSum m + c) * m r else 0 := by
  rfl

/-- The explicit inverse metric $\eta^{-1}$ (`\eqref{eqn: An trig B-1}`). -/
noncomputable def anTrigInvEta (a b c : ℂ) (m : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun r s ↦
    (if r = s then 1 / ((b * anTrigParamSum m + c) * m r) else 0) -
      (a * anTrigParamSum m + 2 * b) /
        ((a * anTrigParamSum m ^ 2 + 3 * b * anTrigParamSum m + c) * (b * anTrigParamSum m + c))

/-- Definitional unfolding of `anTrigInvEta`. -/
theorem anTrigInvEta_def (a b c : ℂ) (m : Fin n → ℂ) :
    anTrigInvEta a b c m = Matrix.of fun r s ↦
      (if r = s then 1 / ((b * anTrigParamSum m + c) * m r) else 0) -
        (a * anTrigParamSum m + 2 * b) /
          ((a * anTrigParamSum m ^ 2 + 3 * b * anTrigParamSum m + c) *
            (b * anTrigParamSum m + c)) := by
  rfl

/-- Entry evaluation of `anTrigInvEta`. -/
@[simp, grind =]
theorem anTrigInvEta_apply (a b c : ℂ) (m : Fin n → ℂ) (r s : Fin n) :
    anTrigInvEta a b c m r s =
      (if r = s then 1 / ((b * anTrigParamSum m + c) * m r) else 0) -
        (a * anTrigParamSum m + 2 * b) /
          ((a * anTrigParamSum m ^ 2 + 3 * b * anTrigParamSum m + c) *
            (b * anTrigParamSum m + c)) := by
  rfl

/-- Sum over $k$ of `anTrigW`: $\sum_k W_{krs} = a M m_r m_s$. -/
theorem sum_anTrigW_eq (a : ℂ) (m : Fin n → ℂ) (r s : Fin n) :
    ∑ k : Fin n, anTrigW a m k r s = a * anTrigParamSum m * m r * m s := by
  simp only [anTrigW_def, anTrigParamSum_def]
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- **Lemma 4.3** (`\eqref{eqn.Antrig.sumV}`): $\sum_{k=1}^n V_{krs} =
2 b m_r m_s + \delta_{rs}(b M + c) m_r$. -/
theorem sum_anTrigV_eq (b c : ℂ) (m y : Fin n → ℂ) (r s : Fin n) :
    ∑ k : Fin n, anTrigV b c m y k r s =
      2 * b * m r * m s + if r = s then (b * anTrigParamSum m + c) * m r else 0 := by
  simp only [anTrigV_def, Finset.sum_add_distrib]
  have h1 : (∑ k : Fin n,
      if k = r ∧ r = s then m k * (∑ q : Fin n, m q * anTrigBeta y k q + c) else 0) =
      if r = s then m r * (∑ q : Fin n, m q * anTrigBeta y r q) + c * m r else 0 := by
    by_cases hrs : r = s <;> simp [hrs, mul_add, mul_comm]
  have h2 : (∑ k : Fin n, if k = r then m k * m s * anTrigBeta y s k else 0) =
      m r * m s * anTrigBeta y s r := by simp
  have h3 : (∑ k : Fin n, if k = s then m k * m r * anTrigBeta y r k else 0) =
      m s * m r * anTrigBeta y r s := by simp
  have h4 : (∑ k : Fin n, if r = s then m k * m r * anTrigBeta y k r else 0) =
      if r = s then m r * ∑ k : Fin n, m k * anTrigBeta y k r else 0 := by
    by_cases hrs : r = s
    · simp only [hrs, ↓reduceIte, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    · simp [hrs]
  have h5 : (∑ k : Fin n, if k = r then b * m k * m s else 0) = b * m r * m s := by simp
  have h6 : (∑ k : Fin n, if k = s then b * m k * m r else 0) = b * m s * m r := by simp
  have h7 : (∑ k : Fin n, if r = s then b * m k * m r else 0) =
      if r = s then b * anTrigParamSum m * m r else 0 := by
    by_cases hrs : r = s
    · simp only [hrs, ↓reduceIte, anTrigParamSum_def, Finset.mul_sum, Finset.sum_mul]
    · simp [hrs]
  rw [h1, h2, h3, h4, h5, h6, h7, anTrigBeta_swap y s r]
  have hcancel : (if r = s then m r * ∑ q : Fin n, m q * anTrigBeta y r q else 0) +
      (if r = s then m r * ∑ k : Fin n, m k * anTrigBeta y k r else 0) = 0 := by
    by_cases hrs : r = s
    · simp only [hrs, ↓reduceIte, ← mul_add, ← Finset.sum_add_distrib]
      have h0 : ∀ k : Fin n, m k * (anTrigBeta y s k + anTrigBeta y k s) = 0 := fun k ↦ by
        rw [anTrigBeta_swap y k s]; ring
      simp only [h0, Finset.sum_const_zero, mul_zero]
    · simp [hrs]
  by_cases hrs : r = s
  · simp only [hrs, ↓reduceIte] at hcancel ⊢
    linear_combination hcancel
  · simp only [hrs, ↓reduceIte]; ring

/-- **Lemma 4.3**: $\sum_{k=1}^n F_k(y) = \eta$ for every
$y \in \mathrm{anTrigDomain}(n)$. -/
theorem sum_thirdDerivMatrix_anTrigPotential_eq {a b c : ℂ} {m y : Fin n → ℂ}
    (hy : y ∈ anTrigDomain n) :
    ∑ k : Fin n, thirdDerivMatrix (anTrigPotential a b c m) k y = anTrigEta a b c m := by
  ext r s; rw [Matrix.sum_apply]
  simp only [thirdDerivMatrix_apply, thirdPartial_anTrigPotential hy, Finset.sum_add_distrib,
    sum_anTrigW_eq, sum_anTrigV_eq, anTrigEta_apply]
  by_cases hrs : r = s <;> simp [hrs] <;> ring

/-- **Repaired Lemma 4.4 (Determinant)**: unconditional formula for
$\det \eta$ valid for all $0 < n$, without assuming $b M + c \neq 0$ or invertibility of
$\eta$. -/
theorem anTrigEta_det (a b c : ℂ) {n : ℕ} (hn : 0 < n) (m : Fin n → ℂ) :
    (anTrigEta a b c m).det =
      (a * anTrigParamSum m ^ 2 + 3 * b * anTrigParamSum m + c) *
        (b * anTrigParamSum m + c) ^ (n - 1) * ∏ i : Fin n, m i := by
  let d : Fin n → ℂ := fun i ↦ (b * anTrigParamSum m + c) * m i
  let u : Fin n → ℂ := fun i ↦ (a * anTrigParamSum m + 2 * b) * m i
  have heq : anTrigEta a b c m = Matrix.diagonal d + Matrix.vecMulVec u m := by
    ext r s
    simp only [anTrigEta_apply, Matrix.add_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply,
      d, u]
    by_cases hrs : r = s <;> simp [hrs]; ring
  rw [heq, Matrix.det_diagonal_add_vecMulVec_prod_erase]
  have hprod_d : ∏ i : Fin n, d i = (b * anTrigParamSum m + c) ^ n * ∏ i : Fin n, m i := by
    simp only [d, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsum : (∑ i : Fin n, u i * m i * ∏ j ∈ Finset.univ.erase i, d j) =
      (a * anTrigParamSum m + 2 * b) * anTrigParamSum m *
        (b * anTrigParamSum m + c) ^ (n - 1) * ∏ j : Fin n, m j := by
    have hterm : ∀ i : Fin n, u i * m i * ∏ j ∈ Finset.univ.erase i, d j =
        (a * anTrigParamSum m + 2 * b) * m i * (b * anTrigParamSum m + c) ^ (n - 1) *
          ∏ j : Fin n, m j := fun i ↦ by
      have hcard : (Finset.univ.erase i : Finset (Fin n)).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      have hper : ∏ j ∈ Finset.univ.erase i, d j =
          (b * anTrigParamSum m + c) ^ (n - 1) * ∏ j ∈ Finset.univ.erase i, m j := by
        simp only [d, Finset.prod_mul_distrib, Finset.prod_const, hcard]
      rw [hper]
      calc u i * m i * ((b * anTrigParamSum m + c) ^ (n - 1) * ∏ j ∈ Finset.univ.erase i, m j)
          = (a * anTrigParamSum m + 2 * b) * m i * (b * anTrigParamSum m + c) ^ (n - 1) *
              (m i * ∏ j ∈ Finset.univ.erase i, m j) := by simp only [u]; ring
        _ = _ := by rw [Finset.mul_prod_erase Finset.univ m (Finset.mem_univ i)]
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, anTrigParamSum_def]
  have hpow : (b * anTrigParamSum m + c) ^ n =
      (b * anTrigParamSum m + c) * (b * anTrigParamSum m + c) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  rw [hprod_d, hsum, hpow]
  ring

/-- Exact non-degeneracy criterion for `anTrigEta a b c m` when `0 < n` and `∀ i, m i ≠ 0`,
capturing the `n = 1` branch where $b M + c = 0$ still leaves $\eta$ invertible. -/
theorem isUnit_anTrigEta_det_iff {a b c : ℂ} {n : ℕ} (hn : 0 < n) {m : Fin n → ℂ}
    (hm : ∀ i, m i ≠ 0) :
    IsUnit (anTrigEta a b c m).det ↔
      a * anTrigParamSum m ^ 2 + 3 * b * anTrigParamSum m + c ≠ 0 ∧
        (n = 1 ∨ b * anTrigParamSum m + c ≠ 0) := by
  rw [isUnit_iff_ne_zero, anTrigEta_det a b c hn m]
  have hprod : (∏ i : Fin n, m i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hm i
  rw [mul_ne_zero_iff, mul_ne_zero_iff, and_iff_left hprod]
  refine and_congr_right fun _ ↦ ?_
  rw [ne_eq, pow_eq_zero_iff']
  constructor
  · intro h; by_cases hbc : b * anTrigParamSum m + c = 0
    · left; have : n - 1 = 0 := by tauto
      omega
    · exact Or.inr hbc
  · rintro (rfl | hbc)
    · simp
    · exact fun h ↦ hbc h.1

/-- **Repaired Lemma 4.4 (Right Inverse)**:
`anTrigEta a b c m * anTrigInvEta a b c m = 1` under the sharp non-vanishing conditions
`∀ i, m i ≠ 0`, `b * M + c ≠ 0`, and `a * M^2 + 3 * b * M + c ≠ 0`. -/
theorem anTrigEta_mul_anTrigInvEta {a b c : ℂ} {m : Fin n → ℂ} (hm : ∀ i, m i ≠ 0)
    (h1 : b * anTrigParamSum m + c ≠ 0)
    (h2 : a * anTrigParamSum m ^ 2 + 3 * b * anTrigParamSum m + c ≠ 0) :
    anTrigEta a b c m * anTrigInvEta a b c m = 1 := by
  ext r s; rw [Matrix.mul_apply, Matrix.one_apply]
  set M := anTrigParamSum m; set d := b * M + c
  set α := a * M + 2 * b; set D := a * M ^ 2 + 3 * b * M + c
  have hD_eq : D = d + α * M := by simp only [D, d, α]; ring
  have hsum : (∑ k : Fin n, anTrigEta a b c m r k * anTrigInvEta a b c m k s) =
      (∑ k : Fin n, (α * m r * m k) * (if k = s then 1 / (d * m k) else 0)) -
      (∑ k : Fin n, (α * m r * m k) * (α / (D * d))) +
      (∑ k : Fin n, (if r = k then d * m r else 0) * (if k = s then 1 / (d * m k) else 0)) -
      (∑ k : Fin n, (if r = k then d * m r else 0) * (α / (D * d))) := by
    simp only [anTrigEta_apply, anTrigInvEta_apply, M, d, α, D]
    simp_rw [add_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
  have ht1 : (∑ k : Fin n, (α * m r * m k) * (if k = s then 1 / (d * m k) else 0)) =
      α * m r / d := by
    have hsub : ∀ k : Fin n, (α * m r * m k) * (if k = s then 1 / (d * m k) else 0) =
        if k = s then (α * m r * m k) * (1 / (d * m k)) else 0 := fun k ↦ by
      by_cases hks : k = s <;> simp [hks]
    simp only [hsub, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    field_simp [h1, hm s]
  have ht2 : (∑ k : Fin n, (α * m r * m k) * (α / (D * d))) =
      α ^ 2 * m r * M / (D * d) := by
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    change α * m r * anTrigParamSum m * (α / (D * d)) = _
    rw [show anTrigParamSum m = M from rfl]; ring
  have ht3 : (∑ k : Fin n,
      (if r = k then d * m r else 0) * (if k = s then 1 / (d * m k) else 0)) =
      if r = s then 1 else 0 := by
    have hsub : ∀ k : Fin n,
        (if r = k then d * m r else 0) * (if k = s then 1 / (d * m k) else 0) =
        if k = r then (if r = s then 1 else 0) else 0 := fun k ↦ by
      by_cases hkr : k = r
      · by_cases hrs : r = s
        · simp only [hkr, hrs, ↓reduceIte]; field_simp [h1, hm s]
        · simp only [hkr, hrs, ↓reduceIte, mul_zero]
      · simp [hkr, Ne.symm hkr]
    simp only [hsub, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have ht4 : (∑ k : Fin n, (if r = k then d * m r else 0) * (α / (D * d))) =
      d * m r * α / (D * d) := by
    have hsub : ∀ k : Fin n, (if r = k then d * m r else 0) * (α / (D * d)) =
        if k = r then d * m r * (α / (D * d)) else 0 := fun k ↦ by
      by_cases hkr : k = r
      · simp only [hkr, ↓reduceIte]
      · simp [hkr, Ne.symm hkr]
    simp only [hsub, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  rw [hsum, ht1, ht2, ht3, ht4]
  have hzero : α * m r / d - α ^ 2 * m r * M / (D * d) - d * m r * α / (D * d) = 0 := by
    have h1' : d ≠ 0 := h1
    have h2' : D ≠ 0 := h2
    field_simp [h1', h2']; rw [hD_eq]; ring
  linear_combination hzero

/-- **Repaired Lemma 4.4 (Matrix Inverse)**:
`(anTrigEta a b c m)⁻¹ = anTrigInvEta a b c m`. -/
theorem anTrigEta_inv_eq {a b c : ℂ} {m : Fin n → ℂ} (hm : ∀ i, m i ≠ 0)
    (h1 : b * anTrigParamSum m + c ≠ 0)
    (h2 : a * anTrigParamSum m ^ 2 + 3 * b * anTrigParamSum m + c ≠ 0) :
    (anTrigEta a b c m)⁻¹ = anTrigInvEta a b c m :=
  Matrix.inv_eq_right_inv (anTrigEta_mul_anTrigInvEta hm h1 h2)

end AnTrigMetric

end Papers.arxiv_2407_20349
