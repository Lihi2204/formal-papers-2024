module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Angot,
   "An elementary Tauberian proof of the Prime Number Theorem", arXiv:2404.13019 (v1),
   https://arxiv.org/abs/2404.13019. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2404_13019.SlowDecrease
public import Papers.arxiv_2404_13019.ZetaReal

/-!
# Slow Decrease of Chebyshev's Function, Power-Dilation Oscillations, and Ordered-Pair Asymptotics

This module formalizes the elementary slow-decrease and ordered-pair asymptotic infrastructure for
Chebyshev's second function $\psi$ from Section 3 of Philippe Angot, *An elementary Tauberian
proof of the Prime Number Theorem* (`arXiv:2404.13019v1`), without appealing to the Prime Number
Theorem:

1. Elementary uniform and pointwise slow decrease of $x \mapsto \psi(x) / x$ proved solely from
   monotonicity of $\psi$ and Chebyshev's linear upper bound $\psi(x) \le C x$ (Lemma 3).
2. Exact power-dilation characterization of `Papers.arxiv_2404_13019.IsSlowlyDecreasingAtTop`
   for compositions $x \mapsto u(e^x)$ and a dyadic exponential staircase counterexample showing
   that slow decrease of $v \mapsto F(v) / v$ for a monotone linearly bounded function $F$ does not
   in general imply slow decrease of $x \mapsto e^{-x} F(e^x)$.
3. Ordered-pair filter `Papers.arxiv_2404_13019.atTopOrderedPair` ($y \ge x \to +\infty$) and
   the general implication from $F(x) \sim x$ to $F(y) - F(x) = (y - x) + o(y)$ (Corollary 1).

## Main declarations

* **Elementary slow decrease of $x \mapsto \psi(x) / x$**:
  * `Papers.arxiv_2404_13019.psi_div_sub_psi_div`: exact algebraic decomposition of
    $\psi(y) / y - \psi(x) / x$ for nonzero $x, y$.
  * `Papers.arxiv_2404_13019.exists_neg_mul_one_sub_div_le_psi_div_sub`: elementary lower bound
    $-C (1 - x / y) \le \psi(y) / y - \psi(x) / x$ for $1 \le x \le y$.
  * `Papers.arxiv_2404_13019.isUniformlySlowlyDecreasingAtTop_psi_div_self`,
    `Papers.arxiv_2404_13019.isSlowlyDecreasingAtTop_psi_div_self`,
    `Papers.arxiv_2404_13019.tendsto_slowDecreaseLiminf_psi_div_self`: uniform and pointwise slow
    decrease of $x \mapsto \psi(x) / x$ with right-hand limit $0$.
* **Power-dilation characterization and exponential composition counterexample**:
  * `Papers.arxiv_2404_13019.powerSlowDecreaseLiminf`,
    `Papers.arxiv_2404_13019.powerSlowDecreaseLiminf_def`,
    `Papers.arxiv_2404_13019.powerSlowDecreaseLiminf_one`: lower limit in `EReal` of
    $u(v^\lambda) - u(v)$ as $v \to +\infty$.
  * `Papers.arxiv_2404_13019.slowDecreaseLiminf_comp_exp`,
    `Papers.arxiv_2404_13019.isSlowlyDecreasingAtTop_comp_exp_iff`: identity
    `slowDecreaseLiminf (u ∘ Real.exp) = powerSlowDecreaseLiminf u` and the resulting
    characterization of `IsSlowlyDecreasingAtTop (fun x ↦ u (Real.exp x))`.
  * `Papers.arxiv_2404_13019.exists_monotone_linear_bdd_div_self_sdi_not_comp_exp_sdi`:
    monotone function $F : \mathbb{R} \to \mathbb{R}$ vanishing on $(-\infty, 1]$ with
    $0 \le F(v) \le v$ on $[1, +\infty)$ and convergent Laplace transform on $(1, +\infty)$ such
    that $v \mapsto F(v) / v$ is uniformly slowly decreasing while `slowDecreaseLiminf` of
    $x \mapsto e^{-x} F(e^x)$ tends to $-1$ as $\lambda \to 1^+$.
* **Ordered-pair filter and transfer from $F(x) \sim x$**:
  * `Papers.arxiv_2404_13019.atTopOrderedPair`,
    `Papers.arxiv_2404_13019.atTopOrderedPair_def`,
    `Papers.arxiv_2404_13019.eventually_atTopOrderedPair`,
    `Papers.arxiv_2404_13019.instNeBotAtTopOrderedPair`: filter of pairs
    $(x, y) \in \mathbb{R}^2$ with $y \ge x \to +\infty$ and its quantifier characterization.
  * `Papers.arxiv_2404_13019.tendsto_sub_sub_div_of_isEquivalent_id`,
    `Papers.arxiv_2404_13019.isLittleO_sub_sub_of_isEquivalent_id`: general transfer from
    $F(x) \sim x$ to $F(y) - F(x) - (y - x) = o(y)$ along `atTopOrderedPair`.

## Source correspondence

References to Philippe Angot, `arXiv:2404.13019v1` (`crmath_pnt_psd.tex`, Section 3):
* Lemma 3 (Eqs. (32)–(33)):
  `Papers.arxiv_2404_13019.psi_div_sub_psi_div`,
  `Papers.arxiv_2404_13019.exists_neg_mul_one_sub_div_le_psi_div_sub`,
  `Papers.arxiv_2404_13019.isUniformlySlowlyDecreasingAtTop_psi_div_self`,
  `Papers.arxiv_2404_13019.isSlowlyDecreasingAtTop_psi_div_self`,
  `Papers.arxiv_2404_13019.tendsto_slowDecreaseLiminf_psi_div_self`.
* Section 3, line 986 (precomposition of a slowly decreasing function with `Real.exp`):
  `Papers.arxiv_2404_13019.powerSlowDecreaseLiminf`,
  `Papers.arxiv_2404_13019.powerSlowDecreaseLiminf_def`,
  `Papers.arxiv_2404_13019.powerSlowDecreaseLiminf_one`,
  `Papers.arxiv_2404_13019.slowDecreaseLiminf_comp_exp`,
  `Papers.arxiv_2404_13019.isSlowlyDecreasingAtTop_comp_exp_iff`,
  `Papers.arxiv_2404_13019.exists_monotone_linear_bdd_div_self_sdi_not_comp_exp_sdi`.
* Corollary 1:
  `Papers.arxiv_2404_13019.atTopOrderedPair`,
  `Papers.arxiv_2404_13019.atTopOrderedPair_def`,
  `Papers.arxiv_2404_13019.eventually_atTopOrderedPair`,
  `Papers.arxiv_2404_13019.instNeBotAtTopOrderedPair`,
  `Papers.arxiv_2404_13019.tendsto_sub_sub_div_of_isEquivalent_id`,
  `Papers.arxiv_2404_13019.isLittleO_sub_sub_of_isEquivalent_id`.

## Formalization notes

* In `crmath_pnt_psd.tex` (`arXiv:2404.13019v1`), Section 3, line 986 states that
  $\varphi : x \mapsto e^{-x} \alpha(x) = e^{-x} \psi(e^x)$ is slowly decreasing as
  $v \mapsto \psi(v) / v$ because the exponential $x \mapsto e^x$ is increasing. Under the
  multiplicative dilation $x \mapsto \lambda x$ in
  `Papers.arxiv_2404_13019.IsSlowlyDecreasingAtTop`, precomposing $u$ with `Real.exp` converts
  linear dilation $v \mapsto \lambda v$ into power dilation $v \mapsto v^\lambda$
  (`Papers.arxiv_2404_13019.slowDecreaseLiminf_comp_exp`,
  `Papers.arxiv_2404_13019.isSlowlyDecreasingAtTop_comp_exp_iff`), so monotonicity of `Real.exp`
  does not in general preserve slow decrease: a dyadic exponential staircase $F$ satisfies
  `Monotone F`, $0 \le F(v) \le v$ for $v \ge 1$, and `IsUniformlySlowlyDecreasingAtTop` for
  $v \mapsto F(v) / v$, yet `slowDecreaseLiminf` of $x \mapsto e^{-x} F(e^x)$ converges along
  `𝓝[>] 1` to $-1 < 0$
  (`Papers.arxiv_2404_13019.exists_monotone_linear_bdd_div_self_sdi_not_comp_exp_sdi`).
-/

public section

namespace Papers.arxiv_2404_13019

open Asymptotics Filter MeasureTheory Set
open scoped Topology

/-! ### Elementary slow decrease of `x ↦ ψ(x) / x` -/

/-- Exact algebraic decomposition of $\psi(y) / y - \psi(x) / x$ for nonzero real numbers $x$ and
$y$ into a drift term $-((y - x) / y) (\psi(x) / x)$ and an increment term
$(1 / y) (\psi(y) - \psi(x))$. -/
theorem psi_div_sub_psi_div {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Chebyshev.psi y / y - Chebyshev.psi x / x =
      -((y - x) / y) * (Chebyshev.psi x / x) + (1 / y) * (Chebyshev.psi y - Chebyshev.psi x) := by
  have h_alg : ∀ a b : ℝ, b / y - a / x = -((y - x) / y) * (a / x) + (1 / y) * (b - a) := by
    intro a b
    field_simp [hx, hy]
    ring
  exact h_alg (Chebyshev.psi x) (Chebyshev.psi y)

/-- Elementary lower bound on ratios of Chebyshev's second function: there exists $C > 0$ such that
$-C (1 - x / y) \le \psi(y) / y - \psi(x) / x$ whenever $1 \le x \le y$. -/
theorem exists_neg_mul_one_sub_div_le_psi_div_sub :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 1 ≤ x → x ≤ y →
      -(C * (1 - x / y)) ≤ Chebyshev.psi y / y - Chebyshev.psi x / x := by
  obtain ⟨C, hC_pos, hC⟩ := exists_pos_psi_le_mul_self
  refine ⟨C, hC_pos, fun x y hx hxy ↦ ?_⟩
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hy_pos : 0 < y := hx_pos.trans_le hxy
  rw [psi_div_sub_psi_div hx_pos.ne' hy_pos.ne']
  have hratio_eq : (y - x) / y = 1 - x / y := by
    rw [sub_div, div_self hy_pos.ne']
  have hratio_nonneg : 0 ≤ 1 - x / y := by
    rw [← hratio_eq]
    exact div_nonneg (sub_nonneg.mpr hxy) hy_pos.le
  have hpsi_le : Chebyshev.psi x / x ≤ C := (div_le_iff₀ hx_pos).mpr (hC x hx)
  have hterm₁ : ((y - x) / y) * (Chebyshev.psi x / x) ≤ C * (1 - x / y) := by
    rw [hratio_eq, mul_comm C]
    exact mul_le_mul_of_nonneg_left hpsi_le hratio_nonneg
  have hterm₂ : 0 ≤ (1 / y) * (Chebyshev.psi y - Chebyshev.psi x) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (Chebyshev.psi_mono hxy))
  linarith

/-- Elementary uniform slow decrease of $x \mapsto \psi(x) / x$ at $+\infty$, proved solely from
monotonicity of $\psi$ and Chebyshev's linear upper bound. -/
theorem isUniformlySlowlyDecreasingAtTop_psi_div_self :
    IsUniformlySlowlyDecreasingAtTop (fun x : ℝ ↦ Chebyshev.psi x / x) :=
  isUniformlySlowlyDecreasingAtTop_div_self_of_monotoneOn
    (Chebyshev.psi_mono.monotoneOn _) exists_pos_psi_le_mul_self

/-- Elementary slow decrease of $x \mapsto \psi(x) / x$ at $+\infty$, proved solely from
monotonicity of $\psi$ and Chebyshev's linear upper bound. -/
theorem isSlowlyDecreasingAtTop_psi_div_self :
    IsSlowlyDecreasingAtTop (fun x : ℝ ↦ Chebyshev.psi x / x) :=
  isUniformlySlowlyDecreasingAtTop_psi_div_self.isSlowlyDecreasingAtTop

/-- As $\lambda \to 1^+$, the slow-decrease lower limit of $x \mapsto \psi(x) / x$ converges to
$0$. -/
theorem tendsto_slowDecreaseLiminf_psi_div_self :
    Filter.Tendsto (slowDecreaseLiminf (fun x : ℝ ↦ Chebyshev.psi x / x))
      (𝓝[>] 1) (𝓝 0) :=
  tendsto_slowDecreaseLiminf_div_self_of_monotoneOn
    (Chebyshev.psi_mono.monotoneOn _) exists_pos_psi_le_mul_self

/-! ### Power-dilation characterization of `IsSlowlyDecreasingAtTop (u ∘ Real.exp)` -/

/-- For `u : ℝ → ℝ` and exponent `lam : ℝ`, the lower limit in `EReal` of `u (v ^ lam) - u v` as
`v → +∞`. -/
noncomputable def powerSlowDecreaseLiminf (u : ℝ → ℝ) (lam : ℝ) : EReal :=
  Filter.liminf (fun v : ℝ ↦ ((u (v ^ lam) - u v : ℝ) : EReal)) Filter.atTop

/-- Definitional expansion of `powerSlowDecreaseLiminf`. -/
theorem powerSlowDecreaseLiminf_def (u : ℝ → ℝ) (lam : ℝ) :
    powerSlowDecreaseLiminf u lam =
      Filter.liminf (fun v : ℝ ↦ ((u (v ^ lam) - u v : ℝ) : EReal)) Filter.atTop := by rfl

/-- Evaluating `powerSlowDecreaseLiminf u` at `lam = 1` gives `0`. -/
@[simp, grind =]
theorem powerSlowDecreaseLiminf_one (u : ℝ → ℝ) : powerSlowDecreaseLiminf u 1 = 0 := by
  rw [powerSlowDecreaseLiminf_def]
  have hev :
      (fun v : ℝ ↦ ((u (v ^ (1 : ℝ)) - u v : ℝ) : EReal)) =ᶠ[Filter.atTop] fun _ : ℝ ↦ 0 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with v _
    simp [Real.rpow_one]
  rw [Filter.liminf_congr hev, Filter.liminf_const]

/-- Pushforward of `Filter.atTop` along `Real.exp` equals `Filter.atTop` on `ℝ`. -/
private lemma map_exp_atTop_eq : Filter.map Real.exp Filter.atTop = Filter.atTop := by
  refine le_antisymm Real.tendsto_exp_atTop (fun s hs ↦ ?_)
  rw [Filter.mem_map, Filter.mem_atTop_sets] at hs
  obtain ⟨A, hA⟩ := hs
  rw [Filter.mem_atTop_sets]
  refine ⟨max (Real.exp A) 1, fun v hv ↦ ?_⟩
  have hv_pos : 0 < v := zero_lt_one.trans_le ((le_max_right _ _).trans hv)
  have hlog : A ≤ Real.log v := by
    rw [← Real.log_exp A]
    exact Real.log_le_log (Real.exp_pos A) ((le_max_left _ _).trans hv)
  simpa only [Set.mem_preimage, Real.exp_log hv_pos] using hA (Real.log v) hlog

/-- Precomposing `u` with `Real.exp` transforms `slowDecreaseLiminf` into
`powerSlowDecreaseLiminf`. -/
theorem slowDecreaseLiminf_comp_exp (u : ℝ → ℝ) (lam : ℝ) :
    slowDecreaseLiminf (fun x : ℝ ↦ u (Real.exp x)) lam = powerSlowDecreaseLiminf u lam := by
  rw [slowDecreaseLiminf_def, powerSlowDecreaseLiminf_def]
  let g : ℝ → EReal := fun v : ℝ ↦ ((u (v ^ lam) - u v : ℝ) : EReal)
  have hcomp :
      (fun x : ℝ ↦ ((u (Real.exp (lam * x)) - u (Real.exp x) : ℝ) : EReal)) = g ∘ Real.exp := by
    ext x
    simp only [g, Function.comp_apply, ← Real.exp_mul, mul_comm x lam]
  rw [hcomp]
  change Filter.liminf id (Filter.map (g ∘ Real.exp) Filter.atTop) = Filter.liminf g Filter.atTop
  rw [← Filter.map_map, map_exp_atTop_eq]
  rfl

/-- `x ↦ u (Real.exp x)` is slowly decreasing at `+∞` if and only if `powerSlowDecreaseLiminf u`
converges in `EReal` along `𝓝[>] 1` to a nonnegative limit `L ≥ 0`. -/
theorem isSlowlyDecreasingAtTop_comp_exp_iff {u : ℝ → ℝ} :
    IsSlowlyDecreasingAtTop (fun x : ℝ ↦ u (Real.exp x)) ↔
      ∃ L : EReal, 0 ≤ L ∧ Filter.Tendsto (powerSlowDecreaseLiminf u) (𝓝[>] 1) (𝓝 L) := by
  rw [isSlowlyDecreasingAtTop_iff,
    show slowDecreaseLiminf (fun x : ℝ ↦ u (Real.exp x)) = powerSlowDecreaseLiminf u from
      funext (slowDecreaseLiminf_comp_exp u)]

/-! ### Dyadic exponential staircase counterexample -/

section DyadicCounterexample

/-- Dyadic exponential staircase jumping from $e^{2^m}$ to $e^{2^{m+1}}$ at $v = e^{2^{m+1}}$. -/
private noncomputable def dyadicExpStaircase (v : ℝ) : ℝ :=
  if v < Real.exp 1 then 0 else Real.exp (((2 ^ Nat.log 2 ⌊Real.log v⌋₊ : ℕ) : ℝ))

private lemma dyadicExpStaircase_mono : Monotone dyadicExpStaircase := by
  intro v₁ v₂ hv
  by_cases h₁ : v₁ < Real.exp 1 <;> by_cases h₂ : v₂ < Real.exp 1
  · simp [dyadicExpStaircase, h₁, h₂]
  · simp only [dyadicExpStaircase, h₁, h₂, ↓reduceIte]
    exact (Real.exp_pos _).le
  · exfalso
    exact h₁ (hv.trans_lt h₂)
  · simp only [dyadicExpStaircase, h₁, h₂, ↓reduceIte]
    have hv₁_ge : Real.exp 1 ≤ v₁ := not_lt.mp h₁
    have hlog : Real.log v₁ ≤ Real.log v₂ :=
      Real.log_le_log ((Real.exp_pos 1).trans_le hv₁_ge) hv
    have hpow : 2 ^ Nat.log 2 ⌊Real.log v₁⌋₊ ≤ 2 ^ Nat.log 2 ⌊Real.log v₂⌋₊ :=
      Nat.pow_le_pow_right two_pos (Nat.log_mono_right (Nat.floor_mono hlog))
    exact Real.exp_le_exp.mpr (Nat.cast_le.mpr hpow)

private lemma dyadicExpStaircase_eq_zero_of_le_one {v : ℝ} (hv : v ≤ 1) :
    dyadicExpStaircase v = 0 := by
  have hlt : v < Real.exp 1 := hv.trans_lt (Real.one_lt_exp_iff.mpr zero_lt_one)
  simp [dyadicExpStaircase, hlt]

private lemma dyadicExpStaircase_nonneg (v : ℝ) : 0 ≤ dyadicExpStaircase v := by
  by_cases h : v < Real.exp 1
  · simp [dyadicExpStaircase, h]
  · simp only [dyadicExpStaircase, h, ↓reduceIte]
    exact (Real.exp_pos _).le

private lemma dyadicExpStaircase_le_self {v : ℝ} (hv : 1 ≤ v) : dyadicExpStaircase v ≤ v := by
  by_cases hlt : v < Real.exp 1
  · simp only [dyadicExpStaircase, hlt, ↓reduceIte]
    linarith
  · simp only [dyadicExpStaircase, hlt, ↓reduceIte]
    have hv_exp : Real.exp 1 ≤ v := not_lt.mp hlt
    have hv_pos : 0 < v := zero_lt_one.trans_le hv
    have hlog_ge_one : 1 ≤ Real.log v := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hv_exp
    have hfloor_pos : ⌊Real.log v⌋₊ ≠ 0 := by
      have h1 : 1 ≤ ⌊Real.log v⌋₊ := (Nat.one_le_floor_iff _).mpr hlog_ge_one
      omega
    have hpow_le : 2 ^ Nat.log 2 ⌊Real.log v⌋₊ ≤ ⌊Real.log v⌋₊ :=
      Nat.pow_log_le_self 2 hfloor_pos
    have hcast_le : ((2 ^ Nat.log 2 ⌊Real.log v⌋₊ : ℕ) : ℝ) ≤ Real.log v :=
      (Nat.cast_le.mpr hpow_le).trans (Nat.floor_le (by linarith))
    exact (Real.exp_le_exp.mpr hcast_le).trans_eq (Real.exp_log hv_pos)

private lemma dyadicRatio_nonneg (x : ℝ) :
    0 ≤ Real.exp (-x) * dyadicExpStaircase (Real.exp x) :=
  mul_nonneg (Real.exp_pos _).le (dyadicExpStaircase_nonneg _)

private lemma dyadicRatio_le_one {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) * dyadicExpStaircase (Real.exp x) ≤ 1 := by
  calc Real.exp (-x) * dyadicExpStaircase (Real.exp x)
      ≤ Real.exp (-x) * Real.exp x :=
        mul_le_mul_of_nonneg_left (dyadicExpStaircase_le_self (Real.one_le_exp hx))
          (Real.exp_pos _).le
    _ = Real.exp (-x + x) := (Real.exp_add (-x) x).symm
    _ = 1 := by simp

private lemma dyadicExpStaircase_exp_two_pow (m : ℕ) :
    dyadicExpStaircase (Real.exp (((2 ^ m : ℕ) : ℝ))) = Real.exp (((2 ^ m : ℕ) : ℝ)) := by
  have hm_ge_one : (1 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have hnot_lt : ¬ Real.exp (((2 ^ m : ℕ) : ℝ)) < Real.exp 1 :=
    not_lt.mpr (Real.exp_le_exp.mpr hm_ge_one)
  simp only [dyadicExpStaircase, hnot_lt, ↓reduceIte, Real.log_exp, Nat.floor_natCast,
    Nat.log_pow one_lt_two]

private lemma dyadicExpStaircase_exp_mul_two_pow {lam : ℝ} (hlam₁ : 1 < lam) (hlam₂ : lam < 2)
    (m : ℕ) :
    dyadicExpStaircase (Real.exp (lam * ((2 ^ m : ℕ) : ℝ))) = Real.exp (((2 ^ m : ℕ) : ℝ)) := by
  have hxm_ge_one' : (1 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  set xm : ℝ := ((2 ^ m : ℕ) : ℝ)
  have hxm_ge_one : 1 ≤ xm := hxm_ge_one'
  have hprod_ge_one : 1 ≤ lam * xm := by nlinarith
  have hnot_lt : ¬ Real.exp (lam * xm) < Real.exp 1 :=
    not_lt.mpr (Real.exp_le_exp.mpr hprod_ge_one)
  simp only [dyadicExpStaircase, hnot_lt, ↓reduceIte, Real.log_exp]
  have hfloor_ge : 2 ^ m ≤ ⌊lam * xm⌋₊ :=
    Nat.le_floor (by simpa [xm] using le_mul_of_one_le_left (by positivity : 0 ≤ xm) hlam₁.le)
  have hfloor_lt : ⌊lam * xm⌋₊ < 2 ^ (m + 1) := by
    have hlt_real : (⌊lam * xm⌋₊ : ℝ) < ((2 ^ (m + 1) : ℕ) : ℝ) := by
      calc (⌊lam * xm⌋₊ : ℝ)
          ≤ lam * xm := Nat.floor_le (by positivity)
        _ < 2 * xm := mul_lt_mul_of_pos_right hlam₂ (by positivity)
        _ = ((2 ^ (m + 1) : ℕ) : ℝ) := by simp [xm, pow_succ, mul_comm]
    exact Nat.cast_lt.mp hlt_real
  have hlog_ge : m ≤ Nat.log 2 ⌊lam * xm⌋₊ := by
    simpa only [Nat.log_pow one_lt_two] using Nat.log_mono_right (b := 2) hfloor_ge
  have hlog_le : Nat.log 2 ⌊lam * xm⌋₊ ≤ m := by
    by_contra! hgt
    have hfloor_ne : ⌊lam * xm⌋₊ ≠ 0 := by
      have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
    have hpow_le : 2 ^ (m + 1) ≤ ⌊lam * xm⌋₊ :=
      (Nat.pow_le_pow_right two_pos hgt).trans (Nat.pow_log_le_self 2 hfloor_ne)
    omega
  rw [le_antisymm hlog_le hlog_ge]

private lemma slowDecreaseLiminf_dyadicRatio_eq_neg_one {lam : ℝ} (hlam₁ : 1 < lam)
    (hlam₂ : lam < 2) :
    slowDecreaseLiminf (fun x ↦ Real.exp (-x) * dyadicExpStaircase (Real.exp x)) lam =
      (-1 : EReal) := by
  let φ : ℝ → ℝ := fun x ↦ Real.exp (-x) * dyadicExpStaircase (Real.exp x)
  change slowDecreaseLiminf φ lam = (-1 : EReal)
  rw [slowDecreaseLiminf_def]
  refine le_antisymm ?_ ?_
  · let seq : ℕ → ℝ := fun m ↦ ((2 ^ m : ℕ) : ℝ)
    have hseq_top : Tendsto seq atTop atTop :=
      tendsto_atTop_mono (fun m ↦ by dsimp only [seq]; exact_mod_cast m.lt_two_pow_self.le)
        tendsto_natCast_atTop_atTop
    have hsubseq_lim :
        Tendsto (fun m : ℕ ↦ ((φ (lam * seq m) - φ (seq m) : ℝ) : EReal))
          atTop (𝓝 (-1 : EReal)) := by
      have hreal_lim : Tendsto (fun m : ℕ ↦ φ (lam * seq m) - φ (seq m)) atTop (𝓝 (-1 : ℝ)) := by
        have hexp_lim :
            Tendsto (fun m : ℕ ↦ Real.exp (-(lam - 1) * seq m) - 1) atTop (𝓝 (-1 : ℝ)) := by
          have hpos_top : Tendsto (fun m : ℕ ↦ Real.exp ((lam - 1) * seq m)) atTop atTop :=
            (Real.tendsto_exp_atTop.comp
              (Tendsto.const_mul_atTop (by linarith : 0 < lam - 1) hseq_top)).congr
              fun _ ↦ rfl
          have hinv_zero : Tendsto (fun m : ℕ ↦ Real.exp (-(lam - 1) * seq m)) atTop (𝓝 0) :=
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hpos_top).congr fun m ↦ by
              rw [one_div, ← Real.exp_neg, neg_mul]
          simpa only [zero_sub] using hinv_zero.sub (tendsto_const_nhds (x := (1 : ℝ)))
        refine hexp_lim.congr fun m ↦ ?_
        have hφ_xm : φ (seq m) = 1 := by
          dsimp only [φ, seq]
          rw [dyadicExpStaircase_exp_two_pow, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
        have hφ_lam : φ (lam * seq m) = Real.exp (-(lam - 1) * seq m) := by
          dsimp only [φ, seq]
          rw [dyadicExpStaircase_exp_mul_two_pow hlam₁ hlam₂, ← Real.exp_add]
          congr 1; ring
        rw [hφ_lam, hφ_xm]
      exact continuous_coe_real_ereal.continuousAt.tendsto.comp hreal_lim
    calc Filter.liminf (fun x : ℝ ↦ ((φ (lam * x) - φ x : ℝ) : EReal)) atTop
        ≤ Filter.liminf (fun m : ℕ ↦ ((φ (lam * seq m) - φ (seq m) : ℝ) : EReal)) atTop := by
          have hmap :
              Filter.liminf (fun m : ℕ ↦ ((φ (lam * seq m) - φ (seq m) : ℝ) : EReal)) atTop =
                Filter.liminf (fun x : ℝ ↦ ((φ (lam * x) - φ x : ℝ) : EReal))
                  (Filter.map seq atTop) := rfl
          rw [hmap]
          exact Filter.liminf_le_liminf_of_le hseq_top
      _ = (-1 : EReal) := hsubseq_lim.liminf_eq
  · refine Filter.le_liminf_of_le (h := ?_)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have hlo : -1 ≤ φ (lam * x) - φ x := by
      linarith [dyadicRatio_nonneg (lam * x), dyadicRatio_le_one hx]
    exact EReal.coe_le_coe_iff.mpr hlo

/-- Counterexample showing that slow decrease of $v \mapsto F(v) / v$ for a monotone, nonnegative,
linearly bounded function $F$ with convergent Laplace transform on $(1, +\infty)$ does not imply
slow decrease of $x \mapsto e^{-x} F(e^x)$ at $+\infty$. -/
theorem exists_monotone_linear_bdd_div_self_sdi_not_comp_exp_sdi :
    ∃ F : ℝ → ℝ,
      Monotone F ∧
      (∀ v ≤ 1, F v = 0) ∧
      (∀ v, 0 ≤ F v) ∧
      (∀ v ≥ 1, F v ≤ v) ∧
      MeasureTheory.LocallyIntegrableOn (fun x ↦ F (Real.exp x))
        (Set.Ici 0) MeasureTheory.volume ∧
      (∀ s > 1, MeasureTheory.IntegrableOn
        (fun x ↦ F (Real.exp x) * Real.exp (-s * x)) (Set.Ioi 0) MeasureTheory.volume) ∧
      IsUniformlySlowlyDecreasingAtTop (fun v ↦ F v / v) ∧
      IsSlowlyDecreasingAtTop (fun v ↦ F v / v) ∧
      Filter.Tendsto (slowDecreaseLiminf (fun x ↦ Real.exp (-x) * F (Real.exp x)))
        (𝓝[>] 1) (𝓝 (-1 : EReal)) ∧
      ¬ IsSlowlyDecreasingAtTop (fun x ↦ Real.exp (-x) * F (Real.exp x)) := by
  have hunif :
      IsUniformlySlowlyDecreasingAtTop (fun v ↦ dyadicExpStaircase v / v) :=
    isUniformlySlowlyDecreasingAtTop_div_self_of_monotoneOn
      (dyadicExpStaircase_mono.monotoneOn _)
      ⟨1, zero_lt_one, fun v hv ↦ by simpa only [one_mul] using dyadicExpStaircase_le_self hv⟩
  have hlim_neg_one :
      Tendsto (slowDecreaseLiminf (fun x ↦ Real.exp (-x) * dyadicExpStaircase (Real.exp x)))
        (𝓝[>] 1) (𝓝 (-1 : EReal)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_lt_two] with lam hlam
    exact (slowDecreaseLiminf_dyadicRatio_eq_neg_one hlam.1 hlam.2).symm
  refine ⟨dyadicExpStaircase, dyadicExpStaircase_mono,
    fun _ hv ↦ dyadicExpStaircase_eq_zero_of_le_one hv,
    dyadicExpStaircase_nonneg,
    fun _ hv ↦ dyadicExpStaircase_le_self hv,
    (dyadicExpStaircase_mono.comp Real.exp_monotone).locallyIntegrable.locallyIntegrableOn _,
    fun s hs ↦ ?_,
    hunif,
    hunif.isSlowlyDecreasingAtTop,
    hlim_neg_one,
    fun hsdi ↦ ?_⟩
  · have hdom : IntegrableOn (fun x : ℝ ↦ Real.exp (-(s - 1) * x)) (Set.Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (by linarith : -(s - 1) < 0) 0
    refine hdom.mono'
      ((dyadicExpStaircase_mono.comp Real.exp_monotone).measurable.mul
        (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (dyadicExpStaircase_nonneg _) (Real.exp_pos _).le)]
    calc dyadicExpStaircase (Real.exp x) * Real.exp (-s * x)
        ≤ Real.exp x * Real.exp (-s * x) :=
          mul_le_mul_of_nonneg_right
            (dyadicExpStaircase_le_self (Real.one_le_exp hx.out.le)) (Real.exp_pos _).le
      _ = Real.exp (x + -s * x) := (Real.exp_add x (-s * x)).symm
      _ = Real.exp (-(s - 1) * x) := by congr 1; ring
  · obtain ⟨L, hL, hT⟩ := isSlowlyDecreasingAtTop_iff.mp hsdi
    have hEq : L = (-1 : EReal) := tendsto_nhds_unique hT hlim_neg_one
    rw [hEq] at hL
    exact not_le_of_gt (by norm_num : (-1 : EReal) < 0) hL

end DyadicCounterexample

/-! ### Ordered-pair filter at infinity and general difference asymptotics -/

/-- Filter on `ℝ × ℝ` representing ordered pairs `(x, y)` with `x ≤ y` and `x, y → +∞`. -/
def atTopOrderedPair : Filter (ℝ × ℝ) :=
  (Filter.atTop ×ˢ Filter.atTop) ⊓ Filter.principal {p : ℝ × ℝ | p.1 ≤ p.2}

/-- Definitional expansion of `atTopOrderedPair`. -/
theorem atTopOrderedPair_def :
    atTopOrderedPair =
      (Filter.atTop ×ˢ Filter.atTop) ⊓ Filter.principal {p : ℝ × ℝ | p.1 ≤ p.2} := by rfl

/-- A predicate `P : ℝ × ℝ → Prop` holds eventually along `atTopOrderedPair` if and only if there
exists a threshold `X : ℝ` such that `P (x, y)` holds for all `x, y : ℝ` with `X ≤ x` and
`x ≤ y`. -/
theorem eventually_atTopOrderedPair {P : ℝ × ℝ → Prop} :
    (∀ᶠ p : ℝ × ℝ in atTopOrderedPair, P p) ↔
      ∃ X : ℝ, ∀ x y : ℝ, X ≤ x → x ≤ y → P (x, y) := by
  rw [atTopOrderedPair_def, Filter.eventually_inf_principal]
  change {p : ℝ × ℝ | p ∈ {q : ℝ × ℝ | q.1 ≤ q.2} → P p} ∈ Filter.atTop ×ˢ Filter.atTop ↔ _
  rw [Filter.mem_prod_same_iff]
  constructor
  · rintro ⟨t, ht, hsub⟩
    obtain ⟨X, hX⟩ := eventually_atTop.mp ht
    exact ⟨X, fun x y hx hxy ↦ hsub ⟨hX x hx, hX y (hx.trans hxy)⟩ hxy⟩
  · rintro ⟨X, hX⟩
    exact ⟨Set.Ici X, Ici_mem_atTop X, fun ⟨x, y⟩ ⟨hx, _⟩ hxy ↦ hX x y hx hxy⟩

/-- `atTopOrderedPair` is a nontrivial filter. -/
instance instNeBotAtTopOrderedPair : Filter.NeBot atTopOrderedPair :=
  ⟨fun hbot ↦ by
    have hfalse : ∀ᶠ _ : ℝ × ℝ in atTopOrderedPair, False := by simp [hbot]
    obtain ⟨X, hX⟩ := eventually_atTopOrderedPair.mp hfalse
    exact hX X X le_rfl le_rfl⟩

/-- If `F : ℝ → ℝ` satisfies `F(x) ~ x` as `x → +∞`, then `(F(y) - F(x) - (y - x)) / y → 0`
along `atTopOrderedPair`. -/
theorem tendsto_sub_sub_div_of_isEquivalent_id {F : ℝ → ℝ} (hF : F ~[Filter.atTop] id) :
    Filter.Tendsto (fun p : ℝ × ℝ ↦ (F p.2 - F p.1 - (p.2 - p.1)) / p.2)
      atTopOrderedPair (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ho : ∀ᶠ x : ℝ in Filter.atTop, ‖F x - x‖ ≤ (ε / 3) * ‖x‖ :=
    hF.isLittleO.def (by positivity : 0 < ε / 3)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp ho
  refine eventually_atTopOrderedPair.mpr ⟨max X₀ 1, fun x y hx hxy ↦ ?_⟩
  have hx_ge_one : 1 ≤ x := (le_max_right X₀ 1).trans hx
  have hy_pos : 0 < y := (zero_lt_one.trans_le hx_ge_one).trans_le hxy
  have hx_err : |F x - x| ≤ (ε / 3) * x := by
    simpa only [Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans_le hx_ge_one)] using
      hX₀ x ((le_max_left X₀ 1).trans hx)
  have hy_err : |F y - y| ≤ (ε / 3) * y := by
    simpa only [Real.norm_eq_abs, abs_of_pos hy_pos] using
      hX₀ y (((le_max_left X₀ 1).trans hx).trans hxy)
  have hnum_le : |F y - F x - (y - x)| ≤ (2 * ε / 3) * y := by
    calc |F y - F x - (y - x)|
        = |(F y - y) - (F x - x)| := by ring_nf
      _ ≤ |F y - y| + |F x - x| := abs_sub _ _
      _ ≤ (ε / 3) * y + (ε / 3) * x := add_le_add hy_err hx_err
      _ ≤ (ε / 3) * y + (ε / 3) * y := by gcongr
      _ = (2 * ε / 3) * y := by ring
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hy_pos]
  calc |F y - F x - (y - x)| / y
      ≤ ((2 * ε / 3) * y) / y := div_le_div_of_nonneg_right hnum_le hy_pos.le
    _ = 2 * ε / 3 := mul_div_cancel_right₀ _ hy_pos.ne'
    _ < ε := by linarith

/-- If `F : ℝ → ℝ` satisfies `F(x) ~ x` as `x → +∞`, then `F(y) - F(x) - (y - x) = o(y)` along
`atTopOrderedPair`. -/
theorem isLittleO_sub_sub_of_isEquivalent_id {F : ℝ → ℝ} (hF : F ~[Filter.atTop] id) :
    (fun p : ℝ × ℝ ↦ F p.2 - F p.1 - (p.2 - p.1)) =o[atTopOrderedPair] Prod.snd := by
  refine (isLittleO_iff_tendsto' ?_).mpr (tendsto_sub_sub_div_of_isEquivalent_id hF)
  refine eventually_atTopOrderedPair.mpr ⟨1, fun x y hx hxy hy0 ↦ ?_⟩
  exfalso
  linarith

end Papers.arxiv_2404_13019

end
