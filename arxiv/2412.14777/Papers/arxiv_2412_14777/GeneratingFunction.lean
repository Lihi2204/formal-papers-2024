module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiaki Itoh, "Narayana numbers in
   "explicit sufficient invariants for an interacting particle system ( by Itoh, Mallows, and
   Shepp)"", arXiv:2412.14777 (v1), https://arxiv.org/abs/2412.14777v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Martingale.Basic
public import Papers.arxiv_2412_14777.TreeEnumeration

import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Generating Function of the Martingale Invariants and the Fundamental Equation

Formalizes Section 3 of Yoshiaki Itoh, *"Narayana numbers in 'explicit sufficient invariants
for an interacting particle system (by Itoh, Mallows, and Shepp)'"* (`arXiv:2412.14777v1`).

## Main declarations

* `Papers.arxiv_2412_14777.mallowsKernel`,
  `Papers.arxiv_2412_14777.hasSum_mallows_key_identity`,
  `Papers.arxiv_2412_14777.tsum_mallows_key_identity`,
  `Papers.arxiv_2412_14777.mallows_key_identity_of_planeTreeGenFun_change_of_variables`:
  the right-hand side radical kernel $x v + \frac{1 - v}{2}\bigl(1 - \sqrt{1 +
  \frac{4 x v}{(1 - v)^2}}\bigr)$ and the **key identity** (`main.tex`, Eq. (4))
  for all $|v| < 1/4$ and $0 \le x \le 1$, together with its derivation from the plane-tree
  generating function change of variables $w = v(1 - x), s = -x / (1 - x)$ of Section 4.
* `Papers.arxiv_2412_14777.narayanaInvariantTerm`,
  `Papers.arxiv_2412_14777.narayanaInvariantGenFun`,
  `Papers.arxiv_2412_14777.narayanaInvariantProcess`,
  `Papers.arxiv_2412_14777.abs_narayanaInvariantGenFun_le`,
  `Papers.arxiv_2412_14777.martingale_narayanaInvariantProcess`:
  the generating function $Z_u(t) = \sum_{n \ge 2} \frac{u^n}{n} Y_n(t)$ (`main.tex`, Eq. (5)),
  its uniform domination by a convergent Catalan-Narayana majorant for
  $|u| < 1/4$, and proof that $Z_u(t)$ is a bounded martingale when the degree-$n$ polynomial
  invariants $Y_n(t)$ are martingales (`main.tex`, line 175).
* `Papers.arxiv_2412_14777.narayanaInitialValue`,
  `Papers.arxiv_2412_14777.narayanaInvariantGenFun_eq_mallowsKernel_of_add_pos`,
  `Papers.arxiv_2412_14777.narayanaInvariantGenFun_initial_eq`:
  the initial value formula $Z_u(0)$ (`main.tex`, Eq. (7)) obtained by substituting
  $v = u(X_1(0) + X_2(0))$ and $x = X_1(0) / (X_1(0) + X_2(0))$ into Eq. (`\ref{mallows}`).
* `Papers.arxiv_2412_14777.IsNormalizedGraphDeathState.narayanaInvariantGenFun_eq_mallowsKernel`,
  `Papers.arxiv_2412_14777.integral_narayanaInvariantGenFun_deathState_eq_setIntegral_Icc`:
  pointwise evaluation of $Z_u(X(\tau))$ on any normalized death state of $S_2$ via
  $X_1^i(\tau) X_2^{n-i}(\tau) = X_1^i(\tau) (1 - X_1(\tau))^{n-i}$, and the integral formula for
  $E Z_u(\tau)$ with respect to the death-state law $\mu(dx) = P(X_1(\tau) \in dx)$ (`main.tex`,
  Eq. (6)).
* `Papers.arxiv_2412_14777.integral_narayanaInvariantGenFun_eq_initial`,
  `Papers.arxiv_2412_14777.fundamental_equation_deathState_law`,
  `Papers.arxiv_2412_14777.nonvacuous_fundamental_equation_starGraphS2`:
  the **fundamental equation** $E Z_u(\tau) = Z_u(0)$ (`main.tex`, Eq. (8))
  and its explicit integral form determining the limiting death-state distribution $\mu$.
-/

public section

namespace Papers.arxiv_2412_14777

open Finset Filter MeasureTheory
open scoped ENNReal Nat Topology
open PaperLib

noncomputable section

/-! ### Key identity (`\label{mallows}`, Eq. 4) -/

/-- The radical kernel on the right-hand side of the key identity Eq. (4) (`\label{mallows}`,
`main.tex`, lines 168–169 and 178–179):
$$K(v, x) = x v + \frac{1 - v}{2}\left(1 - \sqrt{1 + \frac{4 x v}{(1 - v)^2}}\right).$$ -/
def mallowsKernel (v x : ℝ) : ℝ :=
  x * v + (1 - v) / 2 * (1 - Real.sqrt (1 + 4 * x * v / (1 - v) ^ 2))

/-- Definitional expansion of `mallowsKernel`. -/
theorem mallowsKernel_def (v x : ℝ) :
    mallowsKernel v x =
      x * v + (1 - v) / 2 * (1 - Real.sqrt (1 + 4 * x * v / (1 - v) ^ 2)) := by
  unfold mallowsKernel
  rfl

@[simp]
theorem mallowsKernel_zero_left (x : ℝ) : mallowsKernel 0 x = 0 := by
  simp [mallowsKernel_def]

@[simp]
theorem mallowsKernel_zero_right (v : ℝ) : mallowsKernel v 0 = 0 := by
  simp [mallowsKernel_def]

theorem mallowsKernel_one_right {v : ℝ} (hv : |v| < 1 / 4) :
    mallowsKernel v 1 = 0 := by
  rw [mallowsKernel_def]
  have h1v_pos : 0 < 1 - v := by
    have := (abs_lt.mp hv).2
    linarith
  have h1v_ne : 1 - v ≠ 0 := h1v_pos.ne'
  have h1p_pos : 0 ≤ 1 + v := by
    have := (abs_lt.mp hv).1
    linarith
  have hrad : 1 + 4 * 1 * v / (1 - v) ^ 2 = ((1 + v) / (1 - v)) ^ 2 := by
    field_simp [h1v_ne]
    ring
  rw [hrad, Real.sqrt_sq (div_nonneg h1p_pos h1v_pos.le)]
  field_simp [h1v_ne]
  ring

/-- On the valid domain $|v| < 1/4$ and $0 \le x \le 1$, the denominator $(1 - v)^2$ is nonzero
and the radicand $1 + \frac{4 x v}{(1 - v)^2}$ of `mallowsKernel v x` is strictly positive. -/
theorem mallowsKernel_radicand_pos {v x : ℝ} (hv : |v| < 1 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 < 1 + 4 * x * v / (1 - v) ^ 2 := by
  have h1v_pos : 0 < 1 - v := by linarith [(abs_lt.mp hv).2]
  have h1p_pos : 0 < 1 + v := by linarith [(abs_lt.mp hv).1]
  have h1v_ne : (1 - v) ^ 2 ≠ 0 := pow_ne_zero 2 h1v_pos.ne'
  have hnum_eq : (1 - v) ^ 2 + 4 * x * v = x * (1 + v) ^ 2 + (1 - x) * (1 - v) ^ 2 := by
    ring
  have hnum_pos : 0 < (1 - v) ^ 2 + 4 * x * v := by
    rw [hnum_eq]
    rcases eq_or_lt_of_le hx0 with rfl | hx_pos
    · nlinarith [sq_pos_of_pos h1v_pos]
    · have h1 : 0 < x * (1 + v) ^ 2 := mul_pos hx_pos (sq_pos_of_pos h1p_pos)
      have h2 : 0 ≤ (1 - x) * (1 - v) ^ 2 := mul_nonneg (sub_nonneg.mpr hx1) (sq_nonneg _)
      linarith
  have heq : 1 + 4 * x * v / (1 - v) ^ 2 = ((1 - v) ^ 2 + 4 * x * v) / (1 - v) ^ 2 := by
    field_simp [h1v_ne]
  rw [heq]
  exact div_pos hnum_pos (sq_pos_of_pos h1v_pos)

/-- For $|v| < 1/4$, the Mallows radical kernel $x \mapsto K(v, x)$ is continuous on $[0, 1]$,
where $(1 - v)^2 \ne 0$ and the radicand is strictly positive (`main.tex`, Eq. (4)). -/
theorem continuousOn_mallowsKernel_right {v : ℝ} (hv : |v| < 1 / 4) :
    ContinuousOn (mallowsKernel v) (Set.Icc 0 1) := by
  have h1v_ne : (1 - v) ^ 2 ≠ 0 := by
    have h : 1 - v ≠ 0 := by linarith [(abs_lt.mp hv).2]
    exact pow_ne_zero 2 h
  have hfn : mallowsKernel v =
      fun x : ℝ ↦ x * v + (1 - v) / 2 * (1 - Real.sqrt (1 + 4 * x * v / (1 - v) ^ 2)) :=
    funext (mallowsKernel_def v)
  have hrad : ContinuousOn (fun x : ℝ ↦ 1 + 4 * x * v / (1 - v) ^ 2) (Set.Icc 0 1) :=
    continuousOn_const.add
      (((continuousOn_const.mul continuousOn_id).mul continuousOn_const).div₀
        continuousOn_const fun _ _ ↦ h1v_ne)
  have hsqrt :
      ContinuousOn (fun x : ℝ ↦ Real.sqrt (1 + 4 * x * v / (1 - v) ^ 2)) (Set.Icc 0 1) :=
    hrad.sqrt
  rw [hfn]
  exact (continuousOn_id.mul continuousOn_const).add
    (continuousOn_const.mul (continuousOn_const.sub hsqrt))

/-- For $|v| < 1/4$ and any measure $\mu$ supported a.e. on $[0, 1]$, `mallowsKernel v` is
a.e.-strongly measurable with respect to $\mu$. -/
theorem aestronglyMeasurable_mallowsKernel_right {v : ℝ} (hv : |v| < 1 / 4)
    {μ : Measure ℝ} (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1) :
    AEStronglyMeasurable (mallowsKernel v) μ := by
  have hres : AEStronglyMeasurable (mallowsKernel v) (μ.restrict (Set.Icc (0 : ℝ) 1)) :=
    (continuousOn_mallowsKernel_right hv).aestronglyMeasurable measurableSet_Icc
  rwa [Measure.restrict_eq_self_of_ae_mem hμ] at hres

/-- **The Key Identity** (`main.tex`, Eq. (4), lines 164–170), `HasSum` form:
for $|v| < 1/4$ and $0 \le x \le 1$,
$$\sum_{n=2}^\infty \frac{v^n}{n} \sum_{i=1}^{n-1} \binom{n}{i} \binom{n - 2}{i - 1}
(-1)^i x^i (1 - x)^{n - i} = x v + \frac{1 - v}{2}\left(1 -
\sqrt{1 + \frac{4 x v}{(1 - v)^2}}\right).$$ -/
theorem hasSum_mallows_key_identity {v x : ℝ} (hv : |v| < 1 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    HasSum
      (fun m : ℕ ↦ (v ^ (m + 2) / ((m + 2 : ℕ) : ℝ)) *
        ∑ i ∈ Icc 1 (m + 1),
          ((m + 2).choose i : ℝ) * (m.choose (i - 1) : ℝ) * (-1 : ℝ) ^ i *
            x ^ i * (1 - x) ^ (m + 2 - i))
      (mallowsKernel v x) := by
  have hx_sub : 0 ≤ 1 - x := by linarith
  have hab : |-v * x| + |v * (1 - x)| < 1 / 4 := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hx0, abs_of_nonneg hx_sub]
    calc |v| * x + |v| * (1 - x) = |v| := by ring
      _ < 1 / 4 := hv
  have h := hasSum_bivariate_planeTreeNarayana hab
  have h1v_pos : 0 < 1 - v := by
    have := (abs_lt.mp hv).2
    linarith
  have h1v_ne : 1 - v ≠ 0 := h1v_pos.ne'
  have hrhs : (1 + -v * x - v * (1 - x) -
      Real.sqrt (1 - 2 * (-v * x + v * (1 - x)) + (-v * x - v * (1 - x)) ^ 2)) / 2 - (-v * x) =
      mallowsKernel v x := by
    rw [mallowsKernel_def]
    have hdisc : 1 - 2 * (-v * x + v * (1 - x)) + (-v * x - v * (1 - x)) ^ 2 =
        (1 - v) ^ 2 * (1 + 4 * x * v / (1 - v) ^ 2) := by
      field_simp [h1v_ne]
      ring
    rw [hdisc, Real.sqrt_mul (sq_nonneg (1 - v)), Real.sqrt_sq h1v_pos.le]
    ring
  rw [hrhs] at h
  refine HasSum.congr_fun h fun m ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rcases mem_Icc.mp hi with ⟨hi1, _⟩
  have him : i ≤ m + 2 := by have := (mem_Icc.mp hi).2; omega
  have hm2_ne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hid : ((m + 2).choose i : ℝ) * (m.choose (i - 1) : ℝ) =
      ((m + 2 : ℕ) : ℝ) * (Nat.narayanaNumber (m + 1) i : ℝ) := by
    have hnat := choose_mul_choose_sub_two_eq_mul_narayanaNumber (n := m + 2) (by omega) hi1
    rw [show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega] at hnat
    exact_mod_cast hnat
  have hnar : planeTreeNarayana (m + 2) i =
      1 / ((m + 2 : ℕ) : ℝ) * ((m + 2).choose i : ℝ) * (m.choose (i - 1) : ℝ) := by
    rw [planeTreeNarayana_eq_narayanaNumber (by omega) hi1,
      show m + 2 - 1 = m + 1 by omega, mul_assoc, hid]
    field_simp [hm2_ne]
  rw [hnar]
  have hpow : (-v * x) ^ i * (v * (1 - x)) ^ (m + 2 - i) =
      v ^ (m + 2) * (-1 : ℝ) ^ i * x ^ i * (1 - x) ^ (m + 2 - i) := by
    rw [show -v * x = v * (-1 * x) by ring, mul_pow, mul_pow, mul_pow]
    calc v ^ i * ((-1 : ℝ) ^ i * x ^ i) * (v ^ (m + 2 - i) * (1 - x) ^ (m + 2 - i))
        = (v ^ i * v ^ (m + 2 - i)) * (-1 : ℝ) ^ i * x ^ i * (1 - x) ^ (m + 2 - i) := by ring
      _ = v ^ (m + 2) * (-1 : ℝ) ^ i * x ^ i * (1 - x) ^ (m + 2 - i) := by
          rw [← pow_add, Nat.add_sub_of_le him]
  calc v ^ (m + 2) / ((m + 2 : ℕ) : ℝ) *
        (((m + 2).choose i : ℝ) * (m.choose (i - 1) : ℝ) * (-1 : ℝ) ^ i *
          x ^ i * (1 - x) ^ (m + 2 - i))
      = 1 / ((m + 2 : ℕ) : ℝ) * ((m + 2).choose i : ℝ) * (m.choose (i - 1) : ℝ) *
        (v ^ (m + 2) * (-1 : ℝ) ^ i * x ^ i * (1 - x) ^ (m + 2 - i)) := by ring
    _ = 1 / ((m + 2 : ℕ) : ℝ) * ((m + 2).choose i : ℝ) * (m.choose (i - 1) : ℝ) *
        (-v * x) ^ i * (v * (1 - x)) ^ (m + 2 - i) := by rw [← hpow]; ring

/-- **The Key Identity** (`main.tex`, Eq. (4), lines 164–170), `tsum` form:
for $|v| < 1/4$ and $0 \le x \le 1$,
$$\sum_{n=2}^\infty \frac{v^n}{n} \sum_{i=1}^{n-1} \binom{n}{i} \binom{n - 2}{i - 1}
(-1)^i x^i (1 - x)^{n - i} = x v + \frac{1 - v}{2}\left(1 -
\sqrt{1 + \frac{4 x v}{(1 - v)^2}}\right).$$ -/
theorem tsum_mallows_key_identity {v x : ℝ} (hv : |v| < 1 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (∑' m : ℕ, (v ^ (m + 2) / ((m + 2 : ℕ) : ℝ)) *
      ∑ i ∈ Icc 1 (m + 1),
        ((m + 2).choose i : ℝ) * (m.choose (i - 1) : ℝ) * (-1 : ℝ) ^ i *
          x ^ i * (1 - x) ^ (m + 2 - i)) =
      x * v + (1 - v) / 2 * (1 - Real.sqrt (1 + 4 * x * v / (1 - v) ^ 2)) := by
  rw [← mallowsKernel_def]
  exact (hasSum_mallows_key_identity hv hx0 hx1).tsum_eq

/-- Derivation of the key identity Eq. (4) directly from the plane-tree
generating function identity $G(s, w)_{\text{series}} = G(s, w)_{\text{quad}}$ of Section 4 via
the change of variables $w = v(1 - x)$ and $s = -x / (1 - x)$ (`main.tex`, lines 200–203 and
246–249). -/
theorem mallows_key_identity_of_planeTreeGenFun_change_of_variables {v x : ℝ}
    (hv : |v| < 1 / 4) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    let w := v * (1 - x)
    let s := -x / (1 - x)
    (∑' m : ℕ, (v ^ (m + 2) / ((m + 2 : ℕ) : ℝ)) *
      ∑ i ∈ Icc 1 (m + 1),
        ((m + 2).choose i : ℝ) * (m.choose (i - 1) : ℝ) * (-1 : ℝ) ^ i *
          x ^ i * (1 - x) ^ (m + 2 - i)) =
      planeTreeGenFunSeries s w - w * s ∧
    planeTreeGenFunSeries s w - w * s = planeTreeGenFunQuad s w - w * s ∧
    planeTreeGenFunQuad s w - w * s = mallowsKernel v x := by
  intro w s
  rcases planeTreeGenFun_change_of_variables hv hx0 hx1 with ⟨habs, hser, hquad⟩
  refine ⟨hser.symm, ?_, ?_⟩
  · rw [planeTreeGenFunSeries_eq_quad habs]
  · rw [hquad, mallowsKernel_def]

/-! ### Generating function $Z_u(t)$ of the martingale invariants (`\label{zmartingale}`, Eq. 5) -/

/-- The degree-$(m + 2)$ summand $\frac{u^{m+2}}{m+2} Y_{m+2}(X)$ of the invariant generating
function $Z_u$ (`main.tex`, Eq. (5), line 173). -/
def narayanaInvariantTerm (u : ℝ) (m : ℕ) (x : Fin 3 → ℝ) : ℝ :=
  (u ^ (m + 2) / ((m + 2 : ℕ) : ℝ)) * MvPolynomial.eval x (narayanaMartingalePoly (m + 2))

/-- Definitional expansion of `narayanaInvariantTerm`. -/
theorem narayanaInvariantTerm_def (u : ℝ) (m : ℕ) (x : Fin 3 → ℝ) :
    narayanaInvariantTerm u m x =
      (u ^ (m + 2) / ((m + 2 : ℕ) : ℝ)) *
        MvPolynomial.eval x (narayanaMartingalePoly (m + 2)) := by
  unfold narayanaInvariantTerm
  rfl

/-- Expansion of `narayanaInvariantTerm u m x` in terms of `planeTreeNarayana (m + 2) i`. -/
theorem narayanaInvariantTerm_eq_sum_planeTreeNarayana (u : ℝ) (m : ℕ) (x : Fin 3 → ℝ) :
    narayanaInvariantTerm u m x =
      ∑ i ∈ Icc 1 (m + 1),
        planeTreeNarayana (m + 2) i * (-u * x 1) ^ i * (u * x 2) ^ (m + 2 - i) := by
  rw [narayanaInvariantTerm_def, show u ^ (m + 2) / ((m + 2 : ℕ) : ℝ) =
    u ^ (m + 2) * (1 / ((m + 2 : ℕ) : ℝ)) by ring, mul_assoc,
    inv_mul_eval_narayanaMartingalePoly_eq_sum_planeTreeNarayana,
    show m + 2 - 1 = m + 1 by omega, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m + 2 := by have := (mem_Icc.mp hi).2; omega
  have hpow : (-u * x 1) ^ i * (u * x 2) ^ (m + 2 - i) =
      u ^ (m + 2) * (-1 : ℝ) ^ i * x 1 ^ i * x 2 ^ (m + 2 - i) := by
    rw [show -u * x 1 = u * (-1 * x 1) by ring, mul_pow, mul_pow, mul_pow]
    calc u ^ i * ((-1 : ℝ) ^ i * x 1 ^ i) * (u ^ (m + 2 - i) * x 2 ^ (m + 2 - i))
        = (u ^ i * u ^ (m + 2 - i)) * (-1 : ℝ) ^ i * x 1 ^ i * x 2 ^ (m + 2 - i) := by ring
      _ = u ^ (m + 2) * (-1 : ℝ) ^ i * x 1 ^ i * x 2 ^ (m + 2 - i) := by
          rw [← pow_add, Nat.add_sub_of_le him]
  calc u ^ (m + 2) * (planeTreeNarayana (m + 2) i * (-1 : ℝ) ^ i * x 1 ^ i * x 2 ^ (m + 2 - i))
      = planeTreeNarayana (m + 2) i * (u ^ (m + 2) * (-1 : ℝ) ^ i * x 1 ^ i * x 2 ^ (m + 2 - i)) :=
        by ring
    _ = planeTreeNarayana (m + 2) i * ((-u * x 1) ^ i * (u * x 2) ^ (m + 2 - i)) := by
        rw [← hpow]
    _ = _ := by ring

/-- The generating function $Z_u(X) = \sum_{n \ge 2} \frac{u^n}{n} Y_n(X)$ evaluated at a state
vector $X : \mathrm{Fin}\ 3 \to \mathbb{R}$ (`main.tex`, Eq. (5),
lines 171–174). -/
def narayanaInvariantGenFun (u : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑' m : ℕ, narayanaInvariantTerm u m x

/-- Definitional expansion of `narayanaInvariantGenFun`. -/
theorem narayanaInvariantGenFun_def (u : ℝ) (x : Fin 3 → ℝ) :
    narayanaInvariantGenFun u x = ∑' m : ℕ, narayanaInvariantTerm u m x := by
  unfold narayanaInvariantGenFun
  rfl

/-- The stochastic process $Z_u(t, \omega) = \sum_{n \ge 2} \frac{u^n}{n} Y_n(X(t, \omega))$
associated with a state trajectory $X : \iota \to \Omega \to \mathrm{Fin}\ 3 \to \mathbb{R}$
(`main.tex`, Eq. (5), lines 171–175). -/
def narayanaInvariantProcess {ι Ω : Type*} (u : ℝ) (X : ι → Ω → Fin 3 → ℝ) (t : ι) (ω : Ω) : ℝ :=
  narayanaInvariantGenFun u (X t ω)

/-- Definitional expansion of `narayanaInvariantProcess`. -/
theorem narayanaInvariantProcess_def {ι Ω : Type*} (u : ℝ) (X : ι → Ω → Fin 3 → ℝ)
    (t : ι) (ω : Ω) :
    narayanaInvariantProcess u X t ω = narayanaInvariantGenFun u (X t ω) := by
  unfold narayanaInvariantProcess
  rfl

/-- Deterministic majorant term $B_m(u) = \sum_{i=1}^{m+1} G_{m+2, i} (|u|/2)^i (|u|/2)^{m+2-i}$
dominating $|\frac{u^{m+2}}{m+2} Y_{m+2}(X)|$ uniformly on all states with $|X_1| + |X_2| \le 1$. -/
def narayanaMajorantTerm (u : ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ Icc 1 (m + 1), planeTreeNarayana (m + 2) i * (|u| / 2) ^ i * (|u| / 2) ^ (m + 2 - i)

/-- Definitional expansion of `narayanaMajorantTerm`. -/
theorem narayanaMajorantTerm_def (u : ℝ) (m : ℕ) :
    narayanaMajorantTerm u m =
      ∑ i ∈ Icc 1 (m + 1),
        planeTreeNarayana (m + 2) i * (|u| / 2) ^ i * (|u| / 2) ^ (m + 2 - i) := by
  unfold narayanaMajorantTerm
  rfl

theorem narayanaMajorantTerm_nonneg (u : ℝ) (m : ℕ) : 0 ≤ narayanaMajorantTerm u m := by
  rw [narayanaMajorantTerm_def]
  refine sum_nonneg fun i _ ↦ ?_
  have := planeTreeNarayana_nonneg (m + 2) i
  positivity

/-- For $|u| < 1/4$, the majorant series $\sum_{m=0}^\infty B_m(u)$ converges to
$\frac{1 - \sqrt{1 - 2|u|}}{2} - \frac{|u|}{2}$. -/
theorem hasSum_narayanaMajorantTerm {u : ℝ} (hu : |u| < 1 / 4) :
    HasSum (narayanaMajorantTerm u) ((1 - Real.sqrt (1 - 2 * |u|)) / 2 - |u| / 2) := by
  have hab : |(|u| / 2)| + |(|u| / 2)| < 1 / 4 := by
    have : 0 ≤ |u| / 2 := by positivity
    rw [abs_of_nonneg this]
    linarith
  have h := hasSum_bivariate_planeTreeNarayana hab
  have hrhs : (1 + |u| / 2 - |u| / 2 -
      Real.sqrt (1 - 2 * (|u| / 2 + |u| / 2) + (|u| / 2 - |u| / 2) ^ 2)) / 2 - |u| / 2 =
      (1 - Real.sqrt (1 - 2 * |u|)) / 2 - |u| / 2 := by
    have hrad : 1 - 2 * (|u| / 2 + |u| / 2) + (|u| / 2 - |u| / 2) ^ 2 = 1 - 2 * |u| := by ring
    rw [hrad]
    ring
  rw [hrhs] at h
  exact h

theorem summable_narayanaMajorantTerm {u : ℝ} (hu : |u| < 1 / 4) :
    Summable (narayanaMajorantTerm u) :=
  (hasSum_narayanaMajorantTerm hu).summable

/-- Uniform termwise bound: whenever $|x_1| + |x_2| \le 1$,
$|\frac{u^{m+2}}{m+2} Y_{m+2}(x)| \le \text{narayanaMajorantTerm } u\ m$. -/
theorem abs_narayanaInvariantTerm_le_majorant (u : ℝ) (m : ℕ) {x : Fin 3 → ℝ}
    (hx : |x 1| + |x 2| ≤ 1) :
    |narayanaInvariantTerm u m x| ≤ narayanaMajorantTerm u m := by
  rw [narayanaInvariantTerm_eq_sum_planeTreeNarayana, narayanaMajorantTerm_def]
  have htri : |∑ i ∈ Icc 1 (m + 1),
      planeTreeNarayana (m + 2) i * (-u * x 1) ^ i * (u * x 2) ^ (m + 2 - i)| ≤
      ∑ i ∈ Icc 1 (m + 1),
        planeTreeNarayana (m + 2) i * |u * x 1| ^ i * |u * x 2| ^ (m + 2 - i) := by
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun i _ ↦ ?_))
    have hnonneg := planeTreeNarayana_nonneg (m + 2) i
    rw [abs_mul, abs_mul, abs_of_nonneg hnonneg, abs_pow, abs_pow,
      show |-u * x 1| = |u * x 1| by rw [neg_mul, abs_neg]]
  refine htri.trans ?_
  rw [sum_planeTreeNarayana_mul_pow_eq_sum_catalan m |u * x 1| |u * x 2|,
    sum_planeTreeNarayana_mul_pow_eq_sum_catalan m (|u| / 2) (|u| / 2)]
  refine sum_le_sum fun d _ ↦ ?_
  have hsum_le : |u * x 1| + |u * x 2| ≤ |u| / 2 + |u| / 2 := by
    rw [abs_mul, abs_mul]
    calc |u| * |x 1| + |u| * |x 2| = |u| * (|x 1| + |x 2|) := by ring
      _ ≤ |u| * 1 := mul_le_mul_of_nonneg_left hx (abs_nonneg u)
      _ = |u| / 2 + |u| / 2 := by ring
  have hprod_le : |u * x 1| * |u * x 2| ≤ (|u| / 2) * (|u| / 2) := by
    have hamgm : 4 * (|u * x 1| * |u * x 2|) ≤ (|u * x 1| + |u * x 2|) ^ 2 := by
      have : 0 ≤ (|u * x 1| - |u * x 2|) ^ 2 := sq_nonneg _
      linarith
    have hsq_le : (|u * x 1| + |u * x 2|) ^ 2 ≤ |u| ^ 2 := by
      have h0 : 0 ≤ |u * x 1| + |u * x 2| := add_nonneg (abs_nonneg _) (abs_nonneg _)
      have h1 : |u * x 1| + |u * x 2| ≤ |u| := by linarith
      nlinarith
    linarith
  have hpow1 : (|u * x 1| * |u * x 2|) ^ (d + 1) ≤ ((|u| / 2) * (|u| / 2)) ^ (d + 1) :=
    pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hprod_le (d + 1)
  have hpow2 : (|u * x 1| + |u * x 2|) ^ (m - 2 * d) ≤ (|u| / 2 + |u| / 2) ^ (m - 2 * d) :=
    pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) hsum_le (m - 2 * d)
  have hcat_nonneg : 0 ≤ (catalan d : ℝ) * (m.choose (2 * d) : ℝ) := by positivity
  calc (catalan d : ℝ) * (m.choose (2 * d) : ℝ) * (|u * x 1| * |u * x 2|) ^ (d + 1) *
        (|u * x 1| + |u * x 2|) ^ (m - 2 * d)
      = ((catalan d : ℝ) * (m.choose (2 * d) : ℝ)) *
        ((|u * x 1| * |u * x 2|) ^ (d + 1) * (|u * x 1| + |u * x 2|) ^ (m - 2 * d)) := by ring
    _ ≤ ((catalan d : ℝ) * (m.choose (2 * d) : ℝ)) *
        (((|u| / 2) * (|u| / 2)) ^ (d + 1) * (|u| / 2 + |u| / 2) ^ (m - 2 * d)) := by
        refine mul_le_mul_of_nonneg_left ?_ hcat_nonneg
        exact mul_le_mul hpow1 hpow2 (pow_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) _)
          (pow_nonneg (by positivity) _)
    _ = _ := by ring

theorem summable_narayanaInvariantTerm {u : ℝ} (hu : |u| < 1 / 4) {x : Fin 3 → ℝ}
    (hx : |x 1| + |x 2| ≤ 1) :
    Summable (fun m : ℕ ↦ narayanaInvariantTerm u m x) :=
  Summable.of_norm_bounded (summable_narayanaMajorantTerm hu) fun m ↦
    by simpa [Real.norm_eq_abs] using abs_narayanaInvariantTerm_le_majorant u m hx

/-- **Uniform boundedness of $Z_u$** (`main.tex`, line 175):
for $|u| < 1/4$ and any state $x : \mathrm{Fin}\ 3 \to \mathbb{R}$ with $|x_1| + |x_2| \le 1$,
$|Z_u(x)| \le \frac{1 - \sqrt{1 - 2|u|}}{2} - \frac{|u|}{2}$. -/
theorem abs_narayanaInvariantGenFun_le {u : ℝ} (hu : |u| < 1 / 4) {x : Fin 3 → ℝ}
    (hx : |x 1| + |x 2| ≤ 1) :
    |narayanaInvariantGenFun u x| ≤ (1 - Real.sqrt (1 - 2 * |u|)) / 2 - |u| / 2 := by
  rw [narayanaInvariantGenFun_def, ← Real.norm_eq_abs]
  have hsum := summable_narayanaInvariantTerm hu hx
  have hmaj := hasSum_narayanaMajorantTerm hu
  rw [← hmaj.tsum_eq]
  exact (norm_tsum_le_tsum_norm hsum.norm).trans
    ((Summable.tsum_le_tsum (fun m ↦ by
      simpa [Real.norm_eq_abs] using abs_narayanaInvariantTerm_le_majorant u m hx)
      hsum.norm hmaj.summable))

/-- **Martingale property of the generating function $Z_u(t)$** (`main.tex`, line 175:
"$Z_u(t)$ is also a bounded martingale for $|v| < 1/4$"):
if each polynomial process $t \mapsto Y_{m+2}(X(t, \omega))$ ($m \in \mathbb{N}$) is a
`MeasureTheory.Martingale` with respect to a filtration $\mathcal{F}$ on a finite measure space
$(\Omega, P)$ and $|X_1(t, \omega)| + |X_2(t, \omega)| \le 1$ everywhere, then for $|u| < 1/4$,
$Z_u(t) = \sum_{n \ge 2} \frac{u^n}{n} Y_n(t)$ is a uniformly bounded `MeasureTheory.Martingale`. -/
theorem martingale_narayanaInvariantProcess {ι Ω : Type*} [Preorder ι]
    {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    (ℱ : Filtration ι m0) {u : ℝ} (hu : |u| < 1 / 4)
    (X : ι → Ω → Fin 3 → ℝ)
    (hbdd : ∀ t ω, |X t ω 1| + |X t ω 2| ≤ 1)
    (hmart : ∀ m : ℕ,
      Martingale (fun t ω ↦ MvPolynomial.eval (X t ω) (narayanaMartingalePoly (m + 2))) ℱ P) :
    Martingale (narayanaInvariantProcess u X) ℱ P ∧
      ∀ t ω, |narayanaInvariantProcess u X t ω| ≤
        (1 - Real.sqrt (1 - 2 * |u|)) / 2 - |u| / 2 := by
  have hterm_mart : ∀ m : ℕ, Martingale (fun t ω ↦ narayanaInvariantTerm u m (X t ω)) ℱ P :=
    fun m ↦ (hmart m).smul (u ^ (m + 2) / ((m + 2 : ℕ) : ℝ))
  have hadp : StronglyAdapted ℱ (narayanaInvariantProcess u X) := by
    intro t
    have hsum : ∀ ω : Ω, Summable (fun m : ℕ ↦ narayanaInvariantTerm u m (X t ω)) :=
      fun ω ↦ summable_narayanaInvariantTerm hu (hbdd t ω)
    have hmeas_partial : ∀ N : ℕ,
        StronglyMeasurable[ℱ t] (fun ω : Ω ↦ ∑ m ∈ range N, narayanaInvariantTerm u m (X t ω)) :=
      fun N ↦ Finset.stronglyMeasurable_fun_sum (range N) fun m _ ↦
        (hterm_mart m).stronglyMeasurable t
    have htendsto : Tendsto (fun (N : ℕ) (ω : Ω) ↦ ∑ m ∈ range N, narayanaInvariantTerm u m (X t ω))
        atTop (𝓝 (narayanaInvariantProcess u X t)) := by
      rw [tendsto_pi_nhds]
      intro ω
      exact (hsum ω).hasSum.tendsto_sum_nat
    exact @stronglyMeasurable_of_tendsto Ω ℝ ℕ (ℱ t) _ _ atTop _ _ _ _ hmeas_partial htendsto
  have hint : ∀ t : ι, Integrable (narayanaInvariantProcess u X t) P := by
    intro t
    refine Integrable.mono' (integrable_const ((1 - Real.sqrt (1 - 2 * |u|)) / 2 - |u| / 2))
      ((hadp t).mono (ℱ.le t)).aestronglyMeasurable ?_
    exact Eventually.of_forall fun ω ↦ by
      simpa [Real.norm_eq_abs, narayanaInvariantProcess_def] using
        abs_narayanaInvariantGenFun_le hu (hbdd t ω)
  have hset : ∀ t₁ t₂ : ι, t₁ ≤ t₂ → ∀ s : Set Ω, MeasurableSet[ℱ t₁] s →
      ∫ ω in s, narayanaInvariantProcess u X t₁ ω ∂P =
        ∫ ω in s, narayanaInvariantProcess u X t₂ ω ∂P := by
    intro t₁ t₂ hle s hs
    have hhasSum : ∀ t : ι,
        HasSum (fun m : ℕ ↦ ∫ ω in s, narayanaInvariantTerm u m (X t ω) ∂P)
          (∫ ω in s, narayanaInvariantProcess u X t ω ∂P) := by
      intro t
      refine hasSum_integral_of_dominated_convergence (fun m _ ↦ narayanaMajorantTerm u m)
        (fun m ↦ ((hterm_mart m).integrable t).aestronglyMeasurable.restrict)
        (fun m ↦ Eventually.of_forall fun ω ↦ by
          simpa [Real.norm_eq_abs] using abs_narayanaInvariantTerm_le_majorant u m (hbdd t ω))
        (Eventually.of_forall fun _ ↦ summable_narayanaMajorantTerm hu)
        (integrable_const _)
        (Eventually.of_forall fun ω ↦
          (summable_narayanaInvariantTerm hu (hbdd t ω)).hasSum)
    rw [← (hhasSum t₁).tsum_eq, ← (hhasSum t₂).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    exact (hterm_mart m).setIntegral_eq hle hs
  have hsub : Submartingale (narayanaInvariantProcess u X) ℱ P :=
    submartingale_of_setIntegral_le hadp hint fun t₁ t₂ hle s hs ↦ (hset t₁ t₂ hle s hs).le
  have hsub_neg : Submartingale (-narayanaInvariantProcess u X) ℱ P :=
    submartingale_of_setIntegral_le hadp.neg (fun t ↦ (hint t).neg) fun t₁ t₂ hle s hs ↦ by
      simp only [Pi.neg_apply, integral_neg, neg_le_neg_iff, (hset t₁ t₂ hle s hs).ge]
  have hsup : Supermartingale (narayanaInvariantProcess u X) ℱ P := by
    simpa only [neg_neg] using hsub_neg.neg
  refine ⟨martingale_iff.mpr ⟨hsup, hsub⟩, fun t ω ↦ ?_⟩
  exact abs_narayanaInvariantGenFun_le hu (hbdd t ω)

/-! ### Initial value formula $Z_u(0)$ (`\label{zero}`, Eq. 7) -/

/-- The closed-form initial value expression for $Z_u(0)$ (`main.tex`, Eq. (7),
lines 184–185):
$$Z_u(0) = u X_1(0) + \frac{1 - u(X_1(0) + X_2(0))}{2}\left(1 -
\sqrt{1 + \frac{4 u X_1(0)}{(1 - u(X_1(0) + X_2(0)))^2}}\right).$$ -/
def narayanaInitialValue (u : ℝ) (x0 : Fin 3 → ℝ) : ℝ :=
  u * x0 1 + (1 - u * (x0 1 + x0 2)) / 2 *
    (1 - Real.sqrt (1 + 4 * u * x0 1 / (1 - u * (x0 1 + x0 2)) ^ 2))

/-- Definitional expansion of `narayanaInitialValue`. -/
theorem narayanaInitialValue_def (u : ℝ) (x0 : Fin 3 → ℝ) :
    narayanaInitialValue u x0 =
      u * x0 1 + (1 - u * (x0 1 + x0 2)) / 2 *
        (1 - Real.sqrt (1 + 4 * u * x0 1 / (1 - u * (x0 1 + x0 2)) ^ 2)) := by
  unfold narayanaInitialValue
  rfl

/-- Substitution lemma (`main.tex`, lines 181–185):
when $X_1(0) \ge 0$, $X_2(0) \ge 0$, $X_1(0) + X_2(0) > 0$, and $|u(X_1(0) + X_2(0))| < 1/4$,
substituting $v = u(X_1(0) + X_2(0))$ and $x = X_1(0) / (X_1(0) + X_2(0))$ into
`mallowsKernel v x` gives `narayanaInitialValue u x0`. -/
theorem mallowsKernel_subst_initial {u : ℝ} {x0 : Fin 3 → ℝ}
    (hx1 : 0 ≤ x0 1) (hx2 : 0 ≤ x0 2) (hpos : 0 < x0 1 + x0 2)
    (hv : |u * (x0 1 + x0 2)| < 1 / 4) :
    1 - u * (x0 1 + x0 2) ≠ 0 ∧
      0 < 1 + 4 * u * x0 1 / (1 - u * (x0 1 + x0 2)) ^ 2 ∧
      mallowsKernel (u * (x0 1 + x0 2)) (x0 1 / (x0 1 + x0 2)) =
        narayanaInitialValue u x0 := by
  have h1v_ne : 1 - u * (x0 1 + x0 2) ≠ 0 := by linarith [(abs_lt.mp hv).2]
  have hx01 : 0 ≤ x0 1 / (x0 1 + x0 2) := div_nonneg hx1 hpos.le
  have hx11 : x0 1 / (x0 1 + x0 2) ≤ 1 := (div_le_one hpos).mpr (by linarith)
  have hrad := mallowsKernel_radicand_pos hv hx01 hx11
  have hne : x0 1 + x0 2 ≠ 0 := hpos.ne'
  have h1 : x0 1 / (x0 1 + x0 2) * (u * (x0 1 + x0 2)) = u * x0 1 := by
    field_simp [hne]
  have h2 : 4 * (x0 1 / (x0 1 + x0 2)) * (u * (x0 1 + x0 2)) = 4 * u * x0 1 := by
    field_simp [hne]
  refine ⟨h1v_ne, ?_, ?_⟩
  · rwa [h2] at hrad
  · rw [mallowsKernel_def, narayanaInitialValue_def, h1, h2]

/-- **Derivation of $Z_u(0)$ by the substitution $v = u(X_1(0) + X_2(0))$,
$x = X_1(0) / (X_1(0) + X_2(0))$ into Eq. (`\ref{mallows}`)** (`main.tex`, Eq. (7),
lines 181–186) when $X_1(0) + X_2(0) > 0$. -/
theorem narayanaInvariantGenFun_eq_mallowsKernel_of_add_pos {u : ℝ} {x0 : Fin 3 → ℝ}
    (hx1 : 0 ≤ x0 1) (hx2 : 0 ≤ x0 2) (hpos : 0 < x0 1 + x0 2)
    (hv : |u * (x0 1 + x0 2)| < 1 / 4) :
    narayanaInvariantGenFun u x0 =
      mallowsKernel (u * (x0 1 + x0 2)) (x0 1 / (x0 1 + x0 2)) ∧
    mallowsKernel (u * (x0 1 + x0 2)) (x0 1 / (x0 1 + x0 2)) =
      narayanaInitialValue u x0 := by
  refine ⟨?_, (mallowsKernel_subst_initial hx1 hx2 hpos hv).2.2⟩
  rw [narayanaInvariantGenFun_def]
  set S := x0 1 + x0 2
  have hS_ne : S ≠ 0 := hpos.ne'
  have hx_nonneg : 0 ≤ x0 1 / S := div_nonneg hx1 hpos.le
  have hx_le_one : x0 1 / S ≤ 1 := (div_le_one hpos).mpr (by simp only [S]; linarith)
  have hkey := hasSum_mallows_key_identity hv hx_nonneg hx_le_one
  rw [← hkey.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  rw [narayanaInvariantTerm_def, eval_narayanaMartingalePoly, mul_sum, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m + 2 := by have := (mem_Icc.mp hi).2; omega
  have hsub : 1 - x0 1 / S = x0 2 / S := by
    rw [one_sub_div hS_ne]
    simp only [S, add_sub_cancel_left]
  have hpow : (u * S) ^ (m + 2) * (x0 1 / S) ^ i * (1 - x0 1 / S) ^ (m + 2 - i) =
      u ^ (m + 2) * x0 1 ^ i * x0 2 ^ (m + 2 - i) := by
    rw [hsub, mul_pow, div_pow, div_pow]
    have hSpow : S ^ (m + 2) = S ^ i * S ^ (m + 2 - i) := by
      rw [← pow_add, Nat.add_sub_of_le him]
    have hSi : S ^ i ≠ 0 := pow_ne_zero i hS_ne
    have hSmi : S ^ (m + 2 - i) ≠ 0 := pow_ne_zero (m + 2 - i) hS_ne
    rw [hSpow]
    field_simp [hSi, hSmi]
  calc u ^ (m + 2) / ((m + 2 : ℕ) : ℝ) *
        (((m + 2).choose i : ℝ) * ((m + 2 - 2).choose (i - 1) : ℝ) * (-1 : ℝ) ^ i *
          x0 1 ^ i * x0 2 ^ (m + 2 - i))
      = (1 / ((m + 2 : ℕ) : ℝ)) * ((m + 2).choose i : ℝ) * (m.choose (i - 1) : ℝ) *
        (-1 : ℝ) ^ i * (u ^ (m + 2) * x0 1 ^ i * x0 2 ^ (m + 2 - i)) := by
        rw [show m + 2 - 2 = m by omega]; ring
    _ = ((u * S) ^ (m + 2) / ((m + 2 : ℕ) : ℝ)) *
        (((m + 2).choose i : ℝ) * (m.choose (i - 1) : ℝ) * (-1 : ℝ) ^ i *
          (x0 1 / S) ^ i * (1 - x0 1 / S) ^ (m + 2 - i)) := by
        rw [← hpow]; ring

/-- **Initial value formula Eq. (7)** (`main.tex`, lines 181–186):
for any initial state $X(0)$ with $X_1(0) \ge 0, X_2(0) \ge 0$ and $|u(X_1(0) + X_2(0))| < 1/4$,
$$Z_u(X(0)) = u X_1(0) + \frac{1 - u(X_1(0) + X_2(0))}{2}\left(1 -
\sqrt{1 + \frac{4 u X_1(0)}{(1 - u(X_1(0) + X_2(0)))^2}}\right).$$ -/
theorem narayanaInvariantGenFun_initial_eq {u : ℝ} {x0 : Fin 3 → ℝ}
    (hx1 : 0 ≤ x0 1) (hx2 : 0 ≤ x0 2) (hv : |u * (x0 1 + x0 2)| < 1 / 4) :
    narayanaInvariantGenFun u x0 = narayanaInitialValue u x0 := by
  rcases eq_or_lt_of_le (add_nonneg hx1 hx2) with hzero | hpos
  · have hx1_0 : x0 1 = 0 := by linarith
    have hx2_0 : x0 2 = 0 := by linarith
    rw [narayanaInvariantGenFun_def, narayanaInitialValue_def, hx1_0, hx2_0]
    simp only [add_zero, mul_zero, zero_div, Real.sqrt_one, sub_self]
    have hzero_term : ∀ m : ℕ, narayanaInvariantTerm u m x0 = 0 := fun m ↦ by
      rw [narayanaInvariantTerm_def, eval_narayanaMartingalePoly, hx1_0]
      simp only [mul_eq_zero]
      right
      refine sum_eq_zero fun i hi ↦ ?_
      have hi0 : i ≠ 0 := by have := (mem_Icc.mp hi).1; omega
      simp [zero_pow hi0]
    simp [hzero_term]
  · rcases narayanaInvariantGenFun_eq_mallowsKernel_of_add_pos hx1 hx2 hpos hv with ⟨h1, h2⟩
    exact h1.trans h2

/-! ### Death-state evaluation $Z_u(X(\tau))$ and integral $E Z_u(\tau)$ (`\label{tau}`, Eq. 6) -/

/-- In any normalized death state $X$ of the star graph $S_2$, the degree-$n$ Narayana polynomial
$Y_n(X)$ reduces to a univariate polynomial in $X_1$ via
$X_1^i X_2^{n-i} = X_1^i (1 - X_1)^{n-i}$ (`main.tex`, line 176). -/
theorem IsNormalizedGraphDeathState.eval_narayanaMartingalePoly_eq
    {X : Fin 3 → ℝ} (hX : IsNormalizedGraphDeathState starGraphS2 X) (n : ℕ) :
    MvPolynomial.eval X (narayanaMartingalePoly n) =
      ∑ i ∈ Icc 1 (n - 1),
        (n.choose i : ℝ) * ((n - 2).choose (i - 1) : ℝ) * (-1 : ℝ) ^ i *
          X 1 ^ i * (1 - X 1) ^ (n - i) := by
  rw [eval_narayanaMartingalePoly]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi1 : 1 ≤ i := (mem_Icc.mp hi).1
  rw [mul_assoc (_ * (-1 : ℝ) ^ i), hX.leaf_monomial_eq hi1, ← mul_assoc]

/-- **Pointwise death-state evaluation of $Z_u(X(\tau))$ on $S_2$** (`main.tex`, lines 176–179):
for any normalized death state $X$ of $S_2$ and $|u| < 1/4$,
$$Z_u(X) = X_1 u + \frac{1 - u}{2}\left(1 - \sqrt{1 + \frac{4 X_1 u}{(1 - u)^2}}\right).$$ -/
theorem IsNormalizedGraphDeathState.narayanaInvariantGenFun_eq_mallowsKernel
    {X : Fin 3 → ℝ} (hX : IsNormalizedGraphDeathState starGraphS2 X)
    {u : ℝ} (hu : |u| < 1 / 4) :
    narayanaInvariantGenFun u X = mallowsKernel u (X 1) := by
  rw [narayanaInvariantGenFun_def, mallowsKernel_def,
    ← tsum_mallows_key_identity hu (hX.nonneg 1) (hX.le_one 1)]
  refine tsum_congr fun m ↦ ?_
  rw [narayanaInvariantTerm_def, hX.eval_narayanaMartingalePoly_eq (m + 2),
    show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega]

/-- **Death-state integral formula Eq. (6)** (`main.tex`, lines 176–180 and 196):
if $X_\tau : \Omega \to \mathrm{Fin}\ 3 \to \mathbb{R}$ is a.e. a normalized death state of $S_2$
under a measure $P$ with $X_1(\tau) = (X_\tau \cdot 1)$ a.e.-measurable, and
$\mu = P \circ X_1(\tau)^{-1} = \text{Measure.map } (\text{fun } \omega \mapsto X_\tau\ \omega\ 1)\
P$, then for $|u| < 1/4$,
$$\int Z_u(X_\tau(\omega))\, dP(\omega) =
\int_{x \in [0, 1]} \left(x u + \frac{1 - u}{2}\left(1 -
\sqrt{1 + \frac{4 x u}{(1 - u)^2}}\right)\right) d\mu(x).$$ -/
theorem integral_narayanaInvariantGenFun_deathState_eq_setIntegral_Icc
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X_tau : Ω → Fin 3 → ℝ}
    (hmeas : AEMeasurable (fun ω : Ω ↦ X_tau ω 1) P)
    (hdeath : ∀ᵐ ω ∂P, IsNormalizedGraphDeathState starGraphS2 (X_tau ω))
    {u : ℝ} (hu : |u| < 1 / 4) :
    let μ : Measure ℝ := Measure.map (fun ω : Ω ↦ X_tau ω 1) P
    (∫ ω, narayanaInvariantGenFun u (X_tau ω) ∂P) =
      ∫ x in Set.Icc (0 : ℝ) 1,
        (x * u + (1 - u) / 2 * (1 - Real.sqrt (1 + 4 * x * u / (1 - u) ^ 2))) ∂μ := by
  intro μ
  have hae_eq : (fun ω : Ω ↦ narayanaInvariantGenFun u (X_tau ω)) =ᵐ[P]
      (fun ω : Ω ↦ mallowsKernel u (X_tau ω 1)) := by
    filter_upwards [hdeath] with ω hω
    exact hω.narayanaInvariantGenFun_eq_mallowsKernel hu
  rw [integral_congr_ae hae_eq]
  have hae_Icc : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1 := by
    refine (ae_map_iff hmeas measurableSet_Icc).mpr ?_
    filter_upwards [hdeath] with ω hω
    exact ⟨hω.nonneg 1, hω.le_one 1⟩
  have hmeas_kernel : AEStronglyMeasurable (mallowsKernel u) μ :=
    aestronglyMeasurable_mallowsKernel_right hu hae_Icc
  have hmap : (∫ ω, mallowsKernel u (X_tau ω 1) ∂P) = ∫ x, mallowsKernel u x ∂μ :=
    (integral_map hmeas hmeas_kernel).symm
  rw [hmap]
  have hset : (∫ x in Set.Icc (0 : ℝ) 1, mallowsKernel u x ∂μ) = ∫ x, mallowsKernel u x ∂μ := by
    refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
    filter_upwards [hae_Icc] with x hx hnot
    exact False.elim (hnot hx)
  rw [← hset]
  rfl

/-! ### The Fundamental Equation $E Z_u(\tau) = Z_u(0)$ (`\label{fundamental}`, Eq. 8) -/

/-- **Fundamental Equation $E Z_u(\tau) = Z_u(0)$** (`main.tex`, Eq. (8),
lines 159 and 187–193):
if on a probability space $(\Omega, P)$ a terminal state $X_\tau : \Omega \to \mathrm{Fin}\ 3 \to
\mathbb{R}$ satisfies $|X_\tau(\omega)_1| + |X_\tau(\omega)_2| \le 1$ a.e. and the polynomial
martingale invariants satisfy $E[Y_n(X_\tau)] = Y_n(X(0))$ for every $n \ge 2$, then for
$|u| < 1/4$,
$$E[Z_u(X_\tau)] = Z_u(X(0)).$$ -/
theorem integral_narayanaInvariantGenFun_eq_initial
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X_tau : Ω → Fin 3 → ℝ} {x0 : Fin 3 → ℝ}
    (hbdd : ∀ᵐ ω ∂P, |X_tau ω 1| + |X_tau ω 2| ≤ 1)
    (hmeas : ∀ m : ℕ,
      AEStronglyMeasurable
        (fun ω : Ω ↦ MvPolynomial.eval (X_tau ω) (narayanaMartingalePoly (m + 2))) P)
    (hmart_tau : ∀ m : ℕ,
      (∫ ω, MvPolynomial.eval (X_tau ω) (narayanaMartingalePoly (m + 2)) ∂P) =
        MvPolynomial.eval x0 (narayanaMartingalePoly (m + 2)))
    {u : ℝ} (hu : |u| < 1 / 4) :
    (∫ ω, narayanaInvariantGenFun u (X_tau ω) ∂P) = narayanaInvariantGenFun u x0 := by
  have hhasSum : HasSum (fun m : ℕ ↦ ∫ ω, narayanaInvariantTerm u m (X_tau ω) ∂P)
      (∫ ω, narayanaInvariantGenFun u (X_tau ω) ∂P) := by
    refine hasSum_integral_of_dominated_convergence (fun m _ ↦ narayanaMajorantTerm u m)
      (fun m ↦ (hmeas m).const_smul (u ^ (m + 2) / ((m + 2 : ℕ) : ℝ)))
      (fun m ↦ ?_)
      (Eventually.of_forall fun _ ↦ summable_narayanaMajorantTerm hu)
      (integrable_const _)
      ?_
    · filter_upwards [hbdd] with ω hω
      simpa [Real.norm_eq_abs] using abs_narayanaInvariantTerm_le_majorant u m hω
    · filter_upwards [hbdd] with ω hω
      exact (summable_narayanaInvariantTerm hu hω).hasSum
  rw [← hhasSum.tsum_eq, narayanaInvariantGenFun_def]
  refine tsum_congr fun m ↦ ?_
  rw [narayanaInvariantTerm_def]
  simp_rw [narayanaInvariantTerm_def]
  rw [integral_const_mul, hmart_tau m]

/-- **Combined Fundamental Equation for the Death-State Law $\mu(dx) = P(X_1(\tau) \in dx)$**
(`main.tex`, Eq. (6)–(8), lines 176–197):
for any initial state $X(0) = x_0$ with $x_0(1) \ge 0, x_0(2) \ge 0, x_0(1) + x_0(2) \le 1$, any
terminal state $X_\tau$ on a probability space $(\Omega, P)$ that is a.e. a normalized death state
of $S_2$ with $X_1(\tau)$ a.e.-measurable and satisfies $E[Y_n(X_\tau)] = Y_n(X(0))$ for all
$n \ge 2$, and any $|u| < 1/4$, the pushforward distribution
$\mu = \text{Measure.map } (\text{fun } \omega \mapsto X_\tau\ \omega\ 1)\ P$ satisfies
$$\int_{x \in [0, 1]} \left(x u + \frac{1 - u}{2}\left(1 -
\sqrt{1 + \frac{4 x u}{(1 - u)^2}}\right)\right) d\mu(x) =
u X_1(0) + \frac{1 - u(X_1(0) + X_2(0))}{2}\left(1 -
\sqrt{1 + \frac{4 u X_1(0)}{(1 - u(X_1(0) + X_2(0)))^2}}\right).$$ -/
theorem fundamental_equation_deathState_law
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X_tau : Ω → Fin 3 → ℝ} {x0 : Fin 3 → ℝ}
    (hx1 : 0 ≤ x0 1) (hx2 : 0 ≤ x0 2) (hx12 : x0 1 + x0 2 ≤ 1)
    (hmeas1 : AEMeasurable (fun ω : Ω ↦ X_tau ω 1) P)
    (hmeas2 : AEMeasurable (fun ω : Ω ↦ X_tau ω 2) P)
    (hdeath : ∀ᵐ ω ∂P, IsNormalizedGraphDeathState starGraphS2 (X_tau ω))
    (hmart_tau : ∀ m : ℕ,
      (∫ ω, MvPolynomial.eval (X_tau ω) (narayanaMartingalePoly (m + 2)) ∂P) =
        MvPolynomial.eval x0 (narayanaMartingalePoly (m + 2)))
    {u : ℝ} (hu : |u| < 1 / 4) :
    let μ : Measure ℝ := Measure.map (fun ω : Ω ↦ X_tau ω 1) P
    (∫ x in Set.Icc (0 : ℝ) 1,
      (x * u + (1 - u) / 2 * (1 - Real.sqrt (1 + 4 * x * u / (1 - u) ^ 2))) ∂μ) =
      u * x0 1 + (1 - u * (x0 1 + x0 2)) / 2 *
        (1 - Real.sqrt (1 + 4 * u * x0 1 / (1 - u * (x0 1 + x0 2)) ^ 2)) := by
  intro μ
  have hbdd : ∀ᵐ ω ∂P, |X_tau ω 1| + |X_tau ω 2| ≤ 1 := by
    filter_upwards [hdeath] with ω hω
    rw [abs_of_nonneg (hω.nonneg 1), abs_of_nonneg (hω.nonneg 2)]
    have hsum := hω.sum_eq_one
    rw [Fin.sum_univ_three] at hsum
    have h0 := hω.nonneg 0
    linarith
  have hmeas_poly : ∀ m : ℕ,
      AEStronglyMeasurable
        (fun ω : Ω ↦ MvPolynomial.eval (X_tau ω) (narayanaMartingalePoly (m + 2))) P := by
    intro m
    simp_rw [eval_narayanaMartingalePoly]
    refine Finset.aestronglyMeasurable_fun_sum (Icc 1 (m + 2 - 1)) fun i _ ↦ ?_
    exact (((hmeas1.pow_const i).const_mul _).mul
      (hmeas2.pow_const (m + 2 - i))).aestronglyMeasurable
  have hv : |u * (x0 1 + x0 2)| < 1 / 4 := by
    rw [abs_mul, abs_of_nonneg (add_nonneg hx1 hx2)]
    calc |u| * (x0 1 + x0 2) ≤ |u| * 1 := mul_le_mul_of_nonneg_left hx12 (abs_nonneg u)
      _ < 1 / 4 := by linarith
  rw [← integral_narayanaInvariantGenFun_deathState_eq_setIntegral_Icc hmeas1 hdeath hu,
    integral_narayanaInvariantGenFun_eq_initial hbdd hmeas_poly hmart_tau hu,
    narayanaInvariantGenFun_initial_eq hx1 hx2 hv, narayanaInitialValue_def]

/-- **Non-vacuity witness for the star graph $S_2$ death-state and fundamental equation**:
exhibits a genuine non-boundary diffusing regime on `Bool` with fair Bernoulli probability measure
$P = \mathrm{Ber}(1/2)$, initial non-death state $x_0 = (1/2, 1/2, 0)$ ($0 < x_0(0)$), non-trivial
terminal death state $X_\tau(\mathrm{true}) = (0, 1, 0)$, $X_\tau(\mathrm{false}) = (1, 0, 0)$, and
$u = 1/8$, satisfying every hypothesis (`AEMeasurable`, `hdeath`, `hmart_tau`) and both forms of
the fundamental equation (`main.tex`, Eq. (6)–(8)). -/
theorem nonvacuous_fundamental_equation_starGraphS2 :
    ∃ (x0 : Fin 3 → ℝ) (P : Measure Bool) (_ : IsProbabilityMeasure P)
      (X_tau : Bool → Fin 3 → ℝ) (u : ℝ),
      (∀ i : Fin 3, 0 ≤ x0 i) ∧ (∑ i : Fin 3, x0 i = 1) ∧
      0 < x0 0 ∧ 0 < x0 1 ∧ ¬ IsNormalizedGraphDeathState starGraphS2 x0 ∧
      X_tau true ≠ X_tau false ∧
      0 < P {true} ∧ 0 < P {false} ∧
      AEMeasurable (fun ω : Bool ↦ X_tau ω 1) P ∧
      AEMeasurable (fun ω : Bool ↦ X_tau ω 2) P ∧
      (∀ᵐ ω ∂P, IsNormalizedGraphDeathState starGraphS2 (X_tau ω)) ∧
      (∀ m : ℕ,
        (∫ ω, MvPolynomial.eval (X_tau ω) (narayanaMartingalePoly (m + 2)) ∂P) =
          MvPolynomial.eval x0 (narayanaMartingalePoly (m + 2))) ∧
      |u| < 1 / 4 ∧ u ≠ 0 ∧
      (∫ ω, narayanaInvariantGenFun u (X_tau ω) ∂P) = narayanaInvariantGenFun u x0 ∧
      (∫ x in Set.Icc (0 : ℝ) 1,
        (x * u + (1 - u) / 2 * (1 - Real.sqrt (1 + 4 * x * u / (1 - u) ^ 2)))
          ∂(Measure.map (fun ω : Bool ↦ X_tau ω 1) P)) =
        u * x0 1 + (1 - u * (x0 1 + x0 2)) / 2 *
          (1 - Real.sqrt (1 + 4 * u * x0 1 / (1 - u * (x0 1 + x0 2)) ^ 2)) := by
  let x0 : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
  let B : PMF Bool := PMF.ofFintype (fun _ : Bool ↦ (2⁻¹ : ℝ≥0∞)) (by
    rw [Fintype.sum_bool]
    exact ENNReal.inv_two_add_inv_two)
  let P : Measure Bool := B.toMeasure
  let X_tau : Bool → Fin 3 → ℝ := fun b ↦ cond b ![0, 1, 0] ![1, 0, 0]
  have hx0_nonneg : ∀ i : Fin 3, 0 ≤ x0 i := fun i ↦ by fin_cases i <;> norm_num [x0]
  have hx0_sum : ∑ i : Fin 3, x0 i = 1 := by
    rw [Fin.sum_univ_three]
    norm_num [x0]
  have hnot_death : ¬ IsNormalizedGraphDeathState starGraphS2 x0 := by
    intro hnot
    exact (isGraphDeathState_iff _ _).mp hnot.isDeathState (i := 0) (j := 1)
      (by norm_num [x0]) (by norm_num [x0]) (by decide) starGraphS2_adj_zero_one
  have hX_ne : X_tau true ≠ X_tau false := by
    intro heq
    have h1 := congrFun heq 1
    norm_num [X_tau] at h1
  have hP_true : 0 < P {true} := by
    rw [show P {true} = B true from
      B.toMeasure_apply_singleton true (measurableSet_singleton true)]
    change (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞)
    exact ENNReal.inv_pos.mpr (by simp)
  have hP_false : 0 < P {false} := by
    rw [show P {false} = B false from
      B.toMeasure_apply_singleton false (measurableSet_singleton false)]
    change (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞)
    exact ENNReal.inv_pos.mpr (by simp)
  have hmeas1 : AEMeasurable (fun ω : Bool ↦ X_tau ω 1) P :=
    continuous_of_discreteTopology.aemeasurable
  have hmeas2 : AEMeasurable (fun ω : Bool ↦ X_tau ω 2) P :=
    continuous_of_discreteTopology.aemeasurable
  have hdeath : ∀ᵐ ω ∂P, IsNormalizedGraphDeathState starGraphS2 (X_tau ω) := by
    refine Eventually.of_forall fun ω ↦ ?_
    refine ⟨fun i ↦ by cases ω <;> fin_cases i <;> norm_num [X_tau], ?_, ?_⟩
    · rw [Fin.sum_univ_three]
      cases ω <;> norm_num [X_tau]
    · rw [isGraphDeathState_iff]
      intro i j hi hj hne hadj
      rw [starGraphS2_adj_iff] at hadj
      cases ω
      · rcases hadj.2 with rfl | rfl
        · fin_cases j
          · exact False.elim (hne rfl)
          · norm_num [X_tau] at hj
          · norm_num [X_tau] at hj
        · fin_cases i
          · exact False.elim (hne rfl)
          · norm_num [X_tau] at hi
          · norm_num [X_tau] at hi
      · have h0 : X_tau true 0 = 0 := by norm_num [X_tau]
        rcases hadj.2 with rfl | rfl <;> linarith
  have heval_zero : ∀ (m : ℕ) {x : Fin 3 → ℝ}, x 2 = 0 →
      MvPolynomial.eval x (narayanaMartingalePoly (m + 2)) = 0 := by
    intro m x hx2
    rw [eval_narayanaMartingalePoly]
    refine sum_eq_zero fun i hi ↦ ?_
    have hle : i ≤ m + 2 - 1 := (mem_Icc.mp hi).2
    have hpow0 : m + 2 - i ≠ 0 := by omega
    rw [hx2, zero_pow hpow0, mul_zero]
  have hmart_tau : ∀ m : ℕ,
      (∫ ω, MvPolynomial.eval (X_tau ω) (narayanaMartingalePoly (m + 2)) ∂P) =
        MvPolynomial.eval x0 (narayanaMartingalePoly (m + 2)) := by
    intro m
    have hfun : (fun ω : Bool ↦ MvPolynomial.eval (X_tau ω) (narayanaMartingalePoly (m + 2))) =
        fun _ ↦ 0 := by
      funext ω
      exact heval_zero m (by cases ω <;> norm_num [X_tau])
    rw [hfun, integral_zero, heval_zero m (by norm_num [x0])]
  have hbdd : ∀ᵐ ω ∂P, |X_tau ω 1| + |X_tau ω 2| ≤ 1 := by
    refine Eventually.of_forall fun ω ↦ ?_
    cases ω <;> norm_num [X_tau]
  have hmeas_poly : ∀ m : ℕ,
      AEStronglyMeasurable
        (fun ω : Bool ↦ MvPolynomial.eval (X_tau ω) (narayanaMartingalePoly (m + 2))) P :=
    fun _ ↦ continuous_of_discreteTopology.aestronglyMeasurable
  have hZ_eq : (∫ ω, narayanaInvariantGenFun (1 / 8 : ℝ) (X_tau ω) ∂P) =
      narayanaInvariantGenFun (1 / 8 : ℝ) x0 :=
    integral_narayanaInvariantGenFun_eq_initial hbdd hmeas_poly hmart_tau (by norm_num)
  have hlaw_eq :
      (∫ x in Set.Icc (0 : ℝ) 1,
        (x * (1 / 8 : ℝ) + (1 - (1 / 8 : ℝ)) / 2 *
          (1 - Real.sqrt (1 + 4 * x * (1 / 8 : ℝ) / (1 - (1 / 8 : ℝ)) ^ 2)))
          ∂(Measure.map (fun ω : Bool ↦ X_tau ω 1) P)) =
        (1 / 8 : ℝ) * x0 1 + (1 - (1 / 8 : ℝ) * (x0 1 + x0 2)) / 2 *
          (1 - Real.sqrt (1 + 4 * (1 / 8 : ℝ) * x0 1 /
            (1 - (1 / 8 : ℝ) * (x0 1 + x0 2)) ^ 2)) :=
    fundamental_equation_deathState_law (P := P) (X_tau := X_tau) (x0 := x0)
      (hx0_nonneg 1) (hx0_nonneg 2) (by norm_num [x0])
      hmeas1 hmeas2 hdeath hmart_tau (by norm_num)
  exact ⟨x0, P, inferInstance, X_tau, (1 / 8 : ℝ),
    hx0_nonneg, hx0_sum, by norm_num [x0], by norm_num [x0], hnot_death,
    hX_ne, hP_true, hP_false, hmeas1, hmeas2, hdeath, hmart_tau,
    by norm_num, by norm_num, hZ_eq, hlaw_eq⟩

end

end Papers.arxiv_2412_14777
