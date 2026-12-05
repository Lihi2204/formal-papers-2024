module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "First Order Linear
   Proportional Difference Equation with Integration Factor the $(s,t)$-Pantograph Function",
   arXiv:2405.11332, https://arxiv.org/abs/2405.11332. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.Basic
public import PaperLib.Analysis.QCalculus.QRolle
public import PaperLib.Analysis.QCalculus.QBinomial
public import PaperLib.Analysis.QCalculus.QExponential
public import PaperLib.NumberTheory.FibonacciPolynomial.Fibonomial
public import PaperLib.NumberTheory.QSeries.RamanujanGeneralTheta

import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Core Definitions for $(s,t)$-Calculus and Proportional Difference Equations

This module defines the fundamental operators and special functions used throughout
`arXiv:2405.11332` on top of the canonical `PaperLib` carriers
`LucasSequence.fibConst`, `LucasSequence.fibConstConj`, `LucasSequence.fibRatio`,
`LinearRecurrence.lucasU`, `LucasSequence.fibFactorial`, `QCalculus.qDeriv`,
`QCalculus.jacksonIntegral`, and `QCalculus.jacksonIntegralInterval`:

* The $(s,t)$-derivative `stDeriv` ($\mathbf{D}_{s,t}$) and general $(p,q)$-derivative `pqDeriv`.
* The $q$-periodic kernel predicate `IsQPeriodic` ($\mathbb{P}_{s,t}$).
* The $(s,t)$-integral `stIntegralFromZero` and `stIntegral` ($\int_a^b f(x)\,d_{s,t}x$),
  together with the Fundamental Theorem of $(s,t)$-Calculus and $(s,t)$-integration by parts.
* The deformed $(s,t)$-exponential `stExp`, `stExpPhi`, `stExpPhiConj`, `stExpProd`, the
  $(s,t)$-pantograph function `stPantograph`, and Ramanujan's partial theta function
  `partialTheta`.
* Symbolic $(s,t)$-powers `symPowAt` / `symPow`, $(s,t)$-compositions `stComp` / `stCompAB`,
  and the substitution integral `stSubstMono` / `stSubstSeries`.
* The scaling operator `scaleOp` ($T_u$) and its commutation law with `stDeriv`.
-/

namespace Papers.arxiv_2405_11332

public section

open Filter Topology
open scoped BigOperators

/-! ### Generalized Fibonacci numbers and factorials -/

/-- The $n$-th generalized Fibonacci polynomial $\{n\}_{s,t} = U_n(s, -t)$ over $\mathbb{C}$. -/
noncomputable def stNum (s t : ℂ) (n : ℕ) : ℂ :=
  LinearRecurrence.lucasU s (-t) n

/-- The $(s,t)$-factorial (fibotorial) $\{n\}_{s,t}! = \prod_{k=1}^n \{k\}_{s,t}$ over
$\mathbb{C}$. -/
noncomputable def stFact (s t : ℂ) (n : ℕ) : ℂ :=
  LucasSequence.fibFactorial s t n

theorem stNum_def (s t : ℂ) (n : ℕ) :
    stNum s t n = LinearRecurrence.lucasU s (-t) n := by rfl

theorem stFact_def (s t : ℂ) (n : ℕ) :
    stFact s t n = LucasSequence.fibFactorial s t n := by rfl

@[simp] theorem stNum_zero (s t : ℂ) : stNum s t 0 = 0 := by
  simp [stNum_def]

@[simp] theorem stNum_one (s t : ℂ) : stNum s t 1 = 1 := by
  simp [stNum_def]

theorem stNum_add_two (s t : ℂ) (n : ℕ) :
    stNum s t (n + 2) = s * stNum s t (n + 1) + t * stNum s t n := by
  rw [stNum_def, stNum_def, stNum_def, LinearRecurrence.lucasU_add_two]
  ring

@[simp] theorem stFact_zero (s t : ℂ) : stFact s t 0 = 1 := by
  rw [stFact_def]; exact LucasSequence.fibFactorial_zero s t

@[simp] theorem stFact_one (s t : ℂ) : stFact s t 1 = 1 := by
  rw [stFact_def]; exact LucasSequence.fibFactorial_one s t

theorem stFact_succ (s t : ℂ) (n : ℕ) :
    stFact s t (n + 1) = stFact s t n * stNum s t (n + 1) := by
  rw [stFact_def, stFact_def, stNum_def]
  exact LucasSequence.fibFactorial_succ s t n

/-- Binet formula for $\{n\}_{s,t}$ when $s^2 + 4 t \ne 0$:
$\{n\}_{s,t} = (\varphi_{s,t}^n - \varphi'_{s,t}{}^n) / (\varphi_{s,t} - \varphi'_{s,t})$. -/
theorem stNum_eq_binet {s t : ℂ} (hdisc : s ^ 2 + 4 * t ≠ 0) (n : ℕ) :
    stNum s t n =
      (LucasSequence.fibConst s t ^ n - LucasSequence.fibConstConj s t ^ n) /
        (LucasSequence.fibConst s t - LucasSequence.fibConstConj s t) := by
  rw [stNum_def]
  have h := LucasSequence.genFib_natCast hdisc n
  rw [LucasSequence.genFib_def, Complex.cpow_natCast, Complex.cpow_natCast] at h
  exact h.symm

/-- Relation $\{n+1\}_{s,t} = \varphi_{s,t}^n [n+1]_q$ with $q = \varphi'_{s,t} / \varphi_{s,t}$. -/
theorem stNum_succ_eq_pow_mul_qInt {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (n : ℕ) :
    stNum s t (n + 1) =
      LucasSequence.fibConst s t ^ n * QAnalogue.qInt (LucasSequence.fibRatio s t) (n + 1) := by
  rw [stNum_def]
  exact LucasSequence.lucasU_succ_eq_pow_mul_qInt hφ hdisc n

/-- Nonvanishing of $\{n\}_{s,t}$ for $n \ge 1$ under real parameters $s > 0$, $s^2 + 4 t > 0$. -/
theorem stNum_ne_zero_of_real {s t : ℝ} (hs : 0 < s) (hdisc : 0 < s ^ 2 + 4 * t)
    {n : ℕ} (hn : 1 ≤ n) : stNum (s : ℂ) t n ≠ 0 := by
  rw [stNum_def]
  exact LucasSequence.lucasU_ne_zero_of_real hs hdisc hn

/-- Nonvanishing of $\{n\}_{s,t}!$ under real parameters $s > 0$, $s^2 + 4 t > 0$. -/
theorem stFact_ne_zero_of_real {s t : ℝ} (hs : 0 < s) (hdisc : 0 < s ^ 2 + 4 * t) (n : ℕ) :
    stFact (s : ℂ) t n ≠ 0 := by
  rw [stFact_def]
  exact LucasSequence.fibFactorial_ne_zero_of_real hs hdisc n

/-- Factorization $\{n\}_{s,t}! = \varphi_{s,t}^{\binom{n}{2}} [n]_q!$ (Section 2.2). -/
theorem stFact_eq_pow_mul_qFactorial {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (n : ℕ) :
    stFact s t n =
      LucasSequence.fibConst s t ^ (n.choose 2) *
        QAnalogue.qFactorial (LucasSequence.fibRatio s t) n := by
  induction n with
  | zero => simp [QAnalogue.qFactorial_zero]
  | succ n ih =>
    rw [stFact_succ, ih, stNum_succ_eq_pow_mul_qInt hφ hdisc n,
      QAnalogue.qFactorial_succ, Nat.choose_succ_succ n 1, Nat.choose_one_right, pow_add]
    ring

/-- Representation $\{n\}_{s,t}! = \varphi_{s,t}^{\binom{n}{2}} (q;q)_n / (1 - q)^n$
(Section 2.2). -/
theorem stFact_eq_pow_mul_qPochhammer_div {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (n : ℕ) :
    stFact s t n =
      LucasSequence.fibConst s t ^ (n.choose 2) *
        (TauCeti.qPochhammer (LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n /
          (1 - LucasSequence.fibRatio s t) ^ n) := by
  have hq1 : LucasSequence.fibRatio s t ≠ 1 := LucasSequence.fibRatio_ne_one hφ hdisc
  have h1q : (1 - LucasSequence.fibRatio s t) ^ n ≠ 0 :=
    pow_ne_zero n (sub_ne_zero.mpr hq1.symm)
  rw [stFact_eq_pow_mul_qFactorial hφ hdisc n,
    QCalculus.qPochhammer_self_eq_one_sub_pow_mul_qFactorial, mul_div_cancel_left₀ _ h1q]

/-- Geometric sum identity $\sum_{k=0}^{n-1} \varphi_{s,t}^k \varphi'_{s,t}{}^{n-1-k} = \{n\}_{s,t}$
for $s^2 + 4 t \ne 0$. -/
theorem sum_fibConst_pow_mul_fibConstConj_pow {s t : ℂ} (hdisc : s ^ 2 + 4 * t ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range n,
        LucasSequence.fibConst s t ^ k * LucasSequence.fibConstConj s t ^ (n - 1 - k) =
      stNum s t n := by
  rw [stNum_eq_binet hdisc n]
  have hsub : LucasSequence.fibConst s t - LucasSequence.fibConstConj s t ≠ 0 :=
    LucasSequence.fibConst_sub_fibConstConj_ne_zero hdisc
  rw [eq_div_iff hsub]
  cases n with
  | zero => simp
  | succ m =>
    have hgeom := geom_sum₂_mul (LucasSequence.fibConst s t)
      (LucasSequence.fibConstConj s t) (m + 1)
    have hcomm : ∑ i ∈ Finset.range (m + 1),
        LucasSequence.fibConst s t ^ i * LucasSequence.fibConstConj s t ^ (m - i) =
      ∑ i ∈ Finset.range (m + 1),
        LucasSequence.fibConst s t ^ i * LucasSequence.fibConstConj s t ^ (m + 1 - 1 - i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    rw [← hcomm]
    simpa [Nat.add_sub_cancel] using hgeom

/-! ### The $(s,t)$-derivative and $(p,q)$-derivative -/

/-- The $(s,t)$-derivative $(\mathbf{D}_{s,t} f)(x) = (D_q f)(\varphi_{s,t} x)$ with
$q = \varphi'_{s,t} / \varphi_{s,t}$ (Section 2.3). -/
noncomputable def stDeriv (s t : ℂ) (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  QCalculus.qDeriv (LucasSequence.fibRatio s t) f (LucasSequence.fibConst s t * x)

/-- The $(p,q)$-derivative $(D_{p,q} f)(x) = (f(p x) - f(q x)) / ((p - q) x)$ for $x \ne 0$ and
$f'(0)$ at $x = 0$ (Section 4.4). -/
noncomputable def pqDeriv (p q : ℂ) (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  by classical exact if x = 0 then deriv f 0 else (f (p * x) - f (q * x)) / ((p - q) * x)

theorem stDeriv_def (s t : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    stDeriv s t f x =
      QCalculus.qDeriv (LucasSequence.fibRatio s t) f (LucasSequence.fibConst s t * x) := by rfl

theorem pqDeriv_def (p q : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    pqDeriv p q f x =
      (by classical
        exact if x = 0 then deriv f 0 else (f (p * x) - f (q * x)) / ((p - q) * x)) := by
  rfl

@[simp] theorem stDeriv_zero (s t : ℂ) (f : ℂ → ℂ) :
    stDeriv s t f 0 = deriv f 0 := by
  simp [stDeriv_def]

@[simp] theorem pqDeriv_zero (p q : ℂ) (f : ℂ → ℂ) :
    pqDeriv p q f 0 = deriv f 0 := by
  classical simp [pqDeriv_def]

theorem pqDeriv_of_ne_zero {p q : ℂ} {f : ℂ → ℂ} {x : ℂ} (hx : x ≠ 0) :
    pqDeriv p q f x = (f (p * x) - f (q * x)) / ((p - q) * x) := by
  classical simp [pqDeriv_def, hx]

/-- Explicit difference quotient formula for $\mathbf{D}_{s,t} f(x)$ at $x \ne 0$ when
$\varphi_{s,t} \ne 0$. -/
theorem stDeriv_of_ne_zero {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (f : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0) :
    stDeriv s t f x =
      (f (LucasSequence.fibConst s t * x) - f (LucasSequence.fibConstConj s t * x)) /
        ((LucasSequence.fibConst s t - LucasSequence.fibConstConj s t) * x) := by
  rw [stDeriv_def, QCalculus.qDeriv_of_ne_zero (mul_ne_zero hφ hx)]
  have hmul : LucasSequence.fibRatio s t * (LucasSequence.fibConst s t * x) =
      LucasSequence.fibConstConj s t * x := by
    rw [LucasSequence.fibRatio_def]
    field_simp [hφ]
  have hden : (1 - LucasSequence.fibRatio s t) * (LucasSequence.fibConst s t * x) =
      (LucasSequence.fibConst s t - LucasSequence.fibConstConj s t) * x := by
    rw [LucasSequence.fibRatio_def]
    field_simp [hφ]
  rw [hmul, hden]

/-- Equivalence between `stDeriv` and `pqDeriv` at $(\varphi_{s,t}, \varphi'_{s,t})$. -/
theorem stDeriv_eq_pqDeriv {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (f : ℂ → ℂ) (x : ℂ) :
    stDeriv s t f x =
      pqDeriv (LucasSequence.fibConst s t) (LucasSequence.fibConstConj s t) f x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [stDeriv_of_ne_zero hφ f hx, pqDeriv_of_ne_zero hx]

@[simp] theorem stDeriv_const (s t c : ℂ) (x : ℂ) :
    stDeriv s t (fun _ ↦ c) x = 0 := by
  simp [stDeriv_def]

theorem stDeriv_id {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (x : ℂ) :
    stDeriv s t id x = 1 :=
  QCalculus.qDeriv_id (LucasSequence.fibRatio_ne_one hφ hdisc) (LucasSequence.fibConst s t * x)

theorem stDeriv_add {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (f g : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0) :
    stDeriv s t (fun r ↦ f r + g r) x = stDeriv s t f x + stDeriv s t g x :=
  QCalculus.qDeriv_add _ f g (mul_ne_zero hφ hx)

theorem stDeriv_sub {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (f g : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0) :
    stDeriv s t (fun r ↦ f r - g r) x = stDeriv s t f x - stDeriv s t g x :=
  QCalculus.qDeriv_sub _ f g (mul_ne_zero hφ hx)

theorem stDeriv_neg {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (f : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0) :
    stDeriv s t (fun r ↦ -f r) x = -stDeriv s t f x :=
  QCalculus.qDeriv_neg _ f (mul_ne_zero hφ hx)

theorem stDeriv_const_mul {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (c : ℂ) (f : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0) :
    stDeriv s t (fun r ↦ c * f r) x = c * stDeriv s t f x :=
  QCalculus.qDeriv_const_mul _ c f (mul_ne_zero hφ hx)

theorem stDeriv_mul_const {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (c : ℂ) (f : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0) :
    stDeriv s t (fun r ↦ f r * c) x = stDeriv s t f x * c :=
  QCalculus.qDeriv_mul_const _ c f (mul_ne_zero hφ hx)

theorem stDeriv_fun_sum {ι : Type*} (S : Finset ι) {s t : ℂ}
    (hφ : LucasSequence.fibConst s t ≠ 0) (f : ι → ℂ → ℂ) {x : ℂ} (hx : x ≠ 0) :
    stDeriv s t (fun r ↦ ∑ i ∈ S, f i r) x = ∑ i ∈ S, stDeriv s t (f i) x :=
  QCalculus.qDeriv_fun_sum S _ f (mul_ne_zero hφ hx)

/-- First $(s,t)$-product rule:
$\mathbf{D}_{s,t}(fg)(x) = f(\varphi_{s,t} x) \mathbf{D}_{s,t} g(x) +
\mathbf{D}_{s,t} f(x) g(\varphi'_{s,t} x)$. -/
theorem stDeriv_mul {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (f g : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0) :
    stDeriv s t (fun r ↦ f r * g r) x =
      f (LucasSequence.fibConst s t * x) * stDeriv s t g x +
        stDeriv s t f x * g (LucasSequence.fibConstConj s t * x) := by
  have h := QCalculus.qDeriv_mul' (LucasSequence.fibRatio s t) f g (mul_ne_zero hφ hx)
  have hmul : LucasSequence.fibRatio s t * (LucasSequence.fibConst s t * x) =
      LucasSequence.fibConstConj s t * x := by
    rw [LucasSequence.fibRatio_def]; field_simp [hφ]
  rw [stDeriv_def, h, hmul, stDeriv_def, stDeriv_def]

/-- Second $(s,t)$-product rule:
$\mathbf{D}_{s,t}(fg)(x) = \mathbf{D}_{s,t} f(x) g(\varphi_{s,t} x) +
f(\varphi'_{s,t} x) \mathbf{D}_{s,t} g(x)$. -/
theorem stDeriv_mul' {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (f g : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0) :
    stDeriv s t (fun r ↦ f r * g r) x =
      stDeriv s t f x * g (LucasSequence.fibConst s t * x) +
        f (LucasSequence.fibConstConj s t * x) * stDeriv s t g x := by
  have h := QCalculus.qDeriv_mul (LucasSequence.fibRatio s t) f g (mul_ne_zero hφ hx)
  have hmul : LucasSequence.fibRatio s t * (LucasSequence.fibConst s t * x) =
      LucasSequence.fibConstConj s t * x := by
    rw [LucasSequence.fibRatio_def]; field_simp [hφ]
  rw [stDeriv_def, h, hmul, stDeriv_def, stDeriv_def]

/-- Power rule $\mathbf{D}_{s,t}(x^n) = \{n\}_{s,t} x^{n-1}$. -/
theorem stDeriv_pow {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (n : ℕ) (x : ℂ) :
    stDeriv s t (fun r ↦ r ^ n) x = stNum s t n * x ^ (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [stDeriv_def, QCalculus.qDeriv_pow (LucasSequence.fibRatio_ne_one hφ hdisc) (m + 1),
      stNum_succ_eq_pow_mul_qInt hφ hdisc m]
    simp only [Nat.add_sub_cancel, mul_pow]
    ring

/-- Scaling rule $\mathbf{D}_{s,t}(f(c \cdot))(x) = c (\mathbf{D}_{s,t} f)(c x)$ for $x \ne 0$. -/
theorem stDeriv_comp_mul_left {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (c : ℂ) (f : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0) :
    stDeriv s t (fun r ↦ f (c * r)) x = c * stDeriv s t f (c * x) := by
  have h := QCalculus.qDeriv_comp_mul_left (LucasSequence.fibRatio s t) c f (mul_ne_zero hφ hx)
  rw [stDeriv_def, h, stDeriv_def]
  have hcomm : c * (LucasSequence.fibConst s t * x) = LucasSequence.fibConst s t * (c * x) := by
    ring
  rw [hcomm]

/-- Term-by-term $(s,t)$-differentiation of a summable series at $x \ne 0$. -/
theorem stDeriv_tsum {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (f : ℕ → ℂ → ℂ) {x : ℂ} (hx : x ≠ 0)
    (h1 : Summable fun n ↦ f n (LucasSequence.fibConst s t * x))
    (h2 : Summable fun n ↦ f n (LucasSequence.fibConstConj s t * x)) :
    stDeriv s t (fun r ↦ ∑' n : ℕ, f n r) x = ∑' n : ℕ, stDeriv s t (f n) x := by
  rw [stDeriv_of_ne_zero hφ _ hx, ← h1.tsum_sub h2, ← tsum_div_const]
  refine tsum_congr fun n ↦ ?_
  rw [stDeriv_of_ne_zero hφ _ hx]

/-! ### Scaling operator $T_u$ and $q$-periodic functions $\mathbb{P}_{s,t}$ -/

/-- The scaling operator $(T_u f)(x) = f(u x)$ (Section 4.3). -/
def scaleOp (u : ℂ) (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  f (u * x)

theorem scaleOp_def (u : ℂ) (f : ℂ → ℂ) (x : ℂ) : scaleOp u f x = f (u * x) := by rfl

@[simp] theorem scaleOp_apply (u : ℂ) (f : ℂ → ℂ) (x : ℂ) : scaleOp u f x = f (u * x) := by rfl

/-- Composition law $T_u (T_v y) = T_{uv} y$ (Section 4.3). -/
theorem scaleOp_comp (u v : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    scaleOp u (scaleOp v f) x = scaleOp (u * v) f x := by
  simp only [scaleOp_def]
  congr 1
  ring

/-- Commutation relation $(\mathbf{D}_{s,t} T_u y)(x) = u (T_u \mathbf{D}_{s,t} y)(x)$
for $x \ne 0$ (Section 4.3). -/
theorem stDeriv_scaleOp {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (u : ℂ) (f : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0) :
    stDeriv s t (scaleOp u f) x = u * scaleOp u (stDeriv s t f) x := by
  have hfun : scaleOp u f = fun r ↦ f (u * r) := funext fun r ↦ scaleOp_def u f r
  rw [hfun, scaleOp_def]
  exact stDeriv_comp_mul_left hφ u f hx

/-- A function $f : \mathbb{C} \to \mathbb{C}$ is $q$-periodic ($f \in \mathbb{P}_{s,t}$) if
$f(\varphi_{s,t} x) = f(\varphi'_{s,t} x)$ for all $x \in \mathbb{C}$ (Section 2.3). -/
def IsQPeriodic (s t : ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ x : ℂ, f (LucasSequence.fibConst s t * x) = f (LucasSequence.fibConstConj s t * x)

theorem isQPeriodic_def (s t : ℂ) (f : ℂ → ℂ) :
    IsQPeriodic s t f ↔
      ∀ x : ℂ, f (LucasSequence.fibConst s t * x) = f (LucasSequence.fibConstConj s t * x) :=
  Iff.rfl

theorem isQPeriodic_const (s t c : ℂ) : IsQPeriodic s t (fun _ ↦ c) := fun _ ↦ rfl

/-- Any $q$-periodic function lies in the kernel of $\mathbf{D}_{s,t}$ on $\mathbb{C} \setminus
\{0\}$. -/
theorem stDeriv_eq_zero_of_isQPeriodic {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    {f : ℂ → ℂ} (hf : IsQPeriodic s t f) {x : ℂ} (hx : x ≠ 0) :
    stDeriv s t f x = 0 := by
  rw [stDeriv_of_ne_zero hφ f hx, hf x, sub_self, zero_div]

/-- A function $f$ satisfying $f(y) = f(q y)$ for all $y$ is in $\mathbb{P}_{s,t}$. -/
theorem isQPeriodic_of_mul_fibRatio {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    {f : ℂ → ℂ} (hf : ∀ y : ℂ, f y = f (LucasSequence.fibRatio s t * y)) :
    IsQPeriodic s t f := by
  intro x
  have hmul : LucasSequence.fibRatio s t * (LucasSequence.fibConst s t * x) =
      LucasSequence.fibConstConj s t * x := by
    rw [LucasSequence.fibRatio_def]; field_simp [hφ]
  rw [hf (LucasSequence.fibConst s t * x), hmul]

/-! ### The $(s,t)$-integral, FTC, and integration by parts -/

/-- The definite $(s,t)$-integral from $0$ to $a$:
$\int_0^a f(x)\,d_{s,t}x = (1 - q) a \sum_{n=0}^\infty q^n f(a q^n / \varphi_{s,t})
= \int_0^a f(x / \varphi_{s,t})\,d_q x$ (Section 2.3). -/
noncomputable def stIntegralFromZero (s t : ℂ) (f : ℂ → ℂ) (a : ℂ) : ℂ :=
  QCalculus.jacksonIntegral (LucasSequence.fibRatio s t)
    (fun r ↦ f (r / LucasSequence.fibConst s t)) a

/-- The definite $(s,t)$-integral on $[a, b]_q$:
$\int_a^b f(x)\,d_{s,t}x = \int_0^b f(x)\,d_{s,t}x - \int_0^a f(x)\,d_{s,t}x$ (Eq. (6)). -/
noncomputable def stIntegral (s t : ℂ) (f : ℂ → ℂ) (a b : ℂ) : ℂ :=
  QCalculus.jacksonIntegralInterval (LucasSequence.fibRatio s t)
    (fun r ↦ f (r / LucasSequence.fibConst s t)) a b

/-- Predicate asserting that $F$ is an $(s,t)$-antiderivative of $f$ on $I$. -/
def IsIndefiniteSTIntegral (s t : ℂ) (f F : ℂ → ℂ) (I : Set ℂ) : Prop :=
  ∀ x ∈ I, stDeriv s t F x = f x

theorem stIntegralFromZero_def (s t : ℂ) (f : ℂ → ℂ) (a : ℂ) :
    stIntegralFromZero s t f a =
      QCalculus.jacksonIntegral (LucasSequence.fibRatio s t)
        (fun r ↦ f (r / LucasSequence.fibConst s t)) a := by rfl

theorem stIntegral_def (s t : ℂ) (f : ℂ → ℂ) (a b : ℂ) :
    stIntegral s t f a b =
      stIntegralFromZero s t f b - stIntegralFromZero s t f a := by
  exact QCalculus.jacksonIntegralInterval_def _ _ a b

theorem isIndefiniteSTIntegral_def (s t : ℂ) (f F : ℂ → ℂ) (I : Set ℂ) :
    IsIndefiniteSTIntegral s t f F I ↔ ∀ x ∈ I, stDeriv s t F x = f x := Iff.rfl

@[simp] theorem stIntegralFromZero_zero (s t : ℂ) (f : ℂ → ℂ) :
    stIntegralFromZero s t f 0 = 0 := by
  rw [stIntegralFromZero_def]
  exact QCalculus.jacksonIntegral_zero_right _ _

@[simp] theorem stIntegral_zero_left (s t : ℂ) (f : ℂ → ℂ) (b : ℂ) :
    stIntegral s t f 0 b = stIntegralFromZero s t f b := by
  rw [stIntegral_def, stIntegralFromZero_zero, sub_zero]

@[simp] theorem stIntegral_same (s t : ℂ) (f : ℂ → ℂ) (a : ℂ) :
    stIntegral s t f a a = 0 := by
  rw [stIntegral_def, sub_self]

theorem stIntegralFromZero_const_mul (s t c : ℂ) (f : ℂ → ℂ) (a : ℂ) :
    stIntegralFromZero s t (fun r ↦ c * f r) a = c * stIntegralFromZero s t f a := by
  rw [stIntegralFromZero_def, stIntegralFromZero_def]
  exact QCalculus.jacksonIntegral_const_mul _ c (fun r ↦ f (r / LucasSequence.fibConst s t)) a

theorem stIntegral_const_mul (s t c : ℂ) (f : ℂ → ℂ) (a b : ℂ) :
    stIntegral s t (fun r ↦ c * f r) a b = c * stIntegral s t f a b := by
  rw [stIntegral_def, stIntegral_def, stIntegralFromZero_const_mul,
    stIntegralFromZero_const_mul, mul_sub]

theorem stIntegralFromZero_add (s t : ℂ) (f g : ℂ → ℂ) (a : ℂ)
    (hf : Summable fun n : ℕ ↦
      LucasSequence.fibRatio s t ^ n *
        f (a * LucasSequence.fibRatio s t ^ n / LucasSequence.fibConst s t))
    (hg : Summable fun n : ℕ ↦
      LucasSequence.fibRatio s t ^ n *
        g (a * LucasSequence.fibRatio s t ^ n / LucasSequence.fibConst s t)) :
    stIntegralFromZero s t (fun r ↦ f r + g r) a =
      stIntegralFromZero s t f a + stIntegralFromZero s t g a := by
  simp only [stIntegralFromZero_def, QCalculus.jacksonIntegral_def, mul_add]
  rw [← mul_add, hf.tsum_add hg]

theorem stIntegral_add (s t : ℂ) (f g : ℂ → ℂ) (a b : ℂ)
    (hfa : Summable fun n : ℕ ↦
      LucasSequence.fibRatio s t ^ n *
        f (a * LucasSequence.fibRatio s t ^ n / LucasSequence.fibConst s t))
    (hga : Summable fun n : ℕ ↦
      LucasSequence.fibRatio s t ^ n *
        g (a * LucasSequence.fibRatio s t ^ n / LucasSequence.fibConst s t))
    (hfb : Summable fun n : ℕ ↦
      LucasSequence.fibRatio s t ^ n *
        f (b * LucasSequence.fibRatio s t ^ n / LucasSequence.fibConst s t))
    (hgb : Summable fun n : ℕ ↦
      LucasSequence.fibRatio s t ^ n *
        g (b * LucasSequence.fibRatio s t ^ n / LucasSequence.fibConst s t)) :
    stIntegral s t (fun r ↦ f r + g r) a b =
      stIntegral s t f a b + stIntegral s t g a b := by
  rw [stIntegral_def, stIntegral_def, stIntegral_def,
    stIntegralFromZero_add s t f g b hfb hgb, stIntegralFromZero_add s t f g a hfa hga]
  ring

/-- Differentiation of the $(s,t)$-integral:
$\mathbf{D}_{s,t}\left(\int_\eta^x f(r)\,d_{s,t}r\right) = f(x)$ at $x \ne 0$. -/
theorem stDeriv_stIntegral {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (f : ℂ → ℂ) (η : ℂ) {x : ℂ} (hx : x ≠ 0)
    (hs : Summable fun n : ℕ ↦
      LucasSequence.fibRatio s t ^ n * f (x * LucasSequence.fibRatio s t ^ n)) :
    stDeriv s t (fun r ↦ stIntegral s t f η r) x = f x := by
  have hconst : (fun r ↦ stIntegral s t f η r) =
      fun r ↦ stIntegralFromZero s t f r - stIntegralFromZero s t f η := by
    ext r; exact stIntegral_def s t f η r
  rw [hconst, stDeriv_sub hφ _ _ hx, stDeriv_const, sub_zero, stDeriv_def]
  have hs' : Summable fun n : ℕ ↦
      LucasSequence.fibRatio s t ^ n *
        f (LucasSequence.fibConst s t * x * LucasSequence.fibRatio s t ^ n /
          LucasSequence.fibConst s t) := by
    refine hs.congr fun n ↦ ?_
    congr 1; congr 1
    field_simp [hφ]
  have hfun : stIntegralFromZero s t f =
      QCalculus.jacksonIntegral (LucasSequence.fibRatio s t)
        (fun r ↦ f (r / LucasSequence.fibConst s t)) :=
    funext fun r ↦ stIntegralFromZero_def s t f r
  rw [hfun]
  have h := QCalculus.qDeriv_jacksonIntegral (LucasSequence.fibRatio_ne_one hφ hdisc)
    (fun r ↦ f (r / LucasSequence.fibConst s t)) (mul_ne_zero hφ hx) hs'
  simpa [mul_div_cancel_left₀ _ hφ] using h

/-- Fundamental Theorem of $(s,t)$-Calculus from $0$ to $b$:
$\int_0^b (\mathbf{D}_{s,t} f)(x)\,d_{s,t}x = f(b) - f(0)$ for $|q| < 1$ and $f$ continuous
at $0$. -/
theorem stIntegralFromZero_stDeriv {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hq : ‖LucasSequence.fibRatio s t‖ < 1) {f : ℂ → ℂ} (hf0 : ContinuousAt f 0) (b : ℂ)
    (hs : Summable fun n : ℕ ↦
      LucasSequence.fibRatio s t ^ n *
        stDeriv s t f (b * LucasSequence.fibRatio s t ^ n / LucasSequence.fibConst s t)) :
    stIntegralFromZero s t (stDeriv s t f) b = f b - f 0 := by
  have harg : ∀ n : ℕ,
      stDeriv s t f (b * LucasSequence.fibRatio s t ^ n / LucasSequence.fibConst s t) =
        QCalculus.qDeriv (LucasSequence.fibRatio s t) f (b * LucasSequence.fibRatio s t ^ n) := by
    intro n
    rw [stDeriv_def, mul_div_cancel₀ _ hφ]
  have hs' : Summable fun n : ℕ ↦
      LucasSequence.fibRatio s t ^ n *
        QCalculus.qDeriv (LucasSequence.fibRatio s t) f (b * LucasSequence.fibRatio s t ^ n) :=
    hs.congr fun n ↦ by rw [harg n]
  have hsum := QCalculus.hasSum_qDeriv_of_tendsto hs'
    (hf0.tendsto.comp (by
      simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq)))
  have htsum := hsum.tsum_eq
  rw [tsum_mul_left] at htsum
  rw [stIntegralFromZero_def, QCalculus.jacksonIntegral_def]
  calc (1 - LucasSequence.fibRatio s t) * b *
        ∑' n : ℕ, LucasSequence.fibRatio s t ^ n *
          stDeriv s t f (b * LucasSequence.fibRatio s t ^ n / LucasSequence.fibConst s t)
      = (1 - LucasSequence.fibRatio s t) * b *
        ∑' n : ℕ, LucasSequence.fibRatio s t ^ n *
          QCalculus.qDeriv (LucasSequence.fibRatio s t) f
            (b * LucasSequence.fibRatio s t ^ n) := by
          congr 1; exact tsum_congr fun n ↦ by rw [harg n]
    _ = f b - f 0 := htsum

/-- Fundamental Theorem of $(s,t)$-Calculus on $[a, b]_q$ (Eq. (7), Section 2.3):
$\int_a^b (\mathbf{D}_{s,t} f)(x)\,d_{s,t}x = f(b) - f(a)$. -/
theorem stIntegral_stDeriv {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hq : ‖LucasSequence.fibRatio s t‖ < 1) {f : ℂ → ℂ} (hf0 : ContinuousAt f 0) (a b : ℂ)
    (hsa : Summable fun n : ℕ ↦
      LucasSequence.fibRatio s t ^ n *
        stDeriv s t f (a * LucasSequence.fibRatio s t ^ n / LucasSequence.fibConst s t))
    (hsb : Summable fun n : ℕ ↦
      LucasSequence.fibRatio s t ^ n *
        stDeriv s t f (b * LucasSequence.fibRatio s t ^ n / LucasSequence.fibConst s t)) :
    stIntegral s t (stDeriv s t f) a b = f b - f a := by
  rw [stIntegral_def, stIntegralFromZero_stDeriv hφ hq hf0 b hsb,
    stIntegralFromZero_stDeriv hφ hq hf0 a hsa]
  ring

/-- The $(s,t)$-integration by parts formula (Eq. (8), Section 2.3):
$\int_a^b (\mathbf{D}_{s,t} f)(x) g(\varphi'_{s,t} x)\,d_{s,t}x =
f(b) g(b) - f(a) g(a) - \int_a^b f(\varphi_{s,t} x) (\mathbf{D}_{s,t} g)(x)\,d_{s,t}x$. -/
theorem stIntegral_mul_stDeriv {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hq : ‖LucasSequence.fibRatio s t‖ < 1) (hq0 : LucasSequence.fibRatio s t ≠ 0)
    {f g : ℂ → ℂ} (hf0 : ContinuousAt f 0) (hg0 : ContinuousAt g 0)
    (a b : ℂ)
    (h1a : Summable fun n : ℕ ↦
      LucasSequence.fibRatio s t ^ n *
        (stDeriv s t f (a * LucasSequence.fibRatio s t ^ n / LucasSequence.fibConst s t) *
          g (LucasSequence.fibConstConj s t *
            (a * LucasSequence.fibRatio s t ^ n / LucasSequence.fibConst s t))))
    (h2a : Summable fun n : ℕ ↦
      LucasSequence.fibRatio s t ^ n *
        (f (LucasSequence.fibConst s t *
            (a * LucasSequence.fibRatio s t ^ n / LucasSequence.fibConst s t)) *
          stDeriv s t g (a * LucasSequence.fibRatio s t ^ n / LucasSequence.fibConst s t)))
    (h1b : Summable fun n : ℕ ↦
      LucasSequence.fibRatio s t ^ n *
        (stDeriv s t f (b * LucasSequence.fibRatio s t ^ n / LucasSequence.fibConst s t) *
          g (LucasSequence.fibConstConj s t *
            (b * LucasSequence.fibRatio s t ^ n / LucasSequence.fibConst s t))))
    (h2b : Summable fun n : ℕ ↦
      LucasSequence.fibRatio s t ^ n *
        (f (LucasSequence.fibConst s t *
            (b * LucasSequence.fibRatio s t ^ n / LucasSequence.fibConst s t)) *
          stDeriv s t g (b * LucasSequence.fibRatio s t ^ n / LucasSequence.fibConst s t))) :
    stIntegral s t (fun x ↦ stDeriv s t f x * g (LucasSequence.fibConstConj s t * x)) a b =
      f b * g b - f a * g a -
        stIntegral s t (fun x ↦ f (LucasSequence.fibConst s t * x) * stDeriv s t g x) a b := by
  have hprod : ∀ c : ℂ,
      (Summable fun n : ℕ ↦
        LucasSequence.fibRatio s t ^ n *
          (stDeriv s t f (c * LucasSequence.fibRatio s t ^ n / LucasSequence.fibConst s t) *
            g (LucasSequence.fibConstConj s t *
              (c * LucasSequence.fibRatio s t ^ n / LucasSequence.fibConst s t)))) →
      (Summable fun n : ℕ ↦
        LucasSequence.fibRatio s t ^ n *
          (f (LucasSequence.fibConst s t *
              (c * LucasSequence.fibRatio s t ^ n / LucasSequence.fibConst s t)) *
            stDeriv s t g (c * LucasSequence.fibRatio s t ^ n / LucasSequence.fibConst s t))) →
      stIntegralFromZero s t
          (fun x ↦ stDeriv s t f x * g (LucasSequence.fibConstConj s t * x)) c +
        stIntegralFromZero s t
          (fun x ↦ f (LucasSequence.fibConst s t * x) * stDeriv s t g x) c =
        f c * g c - f 0 * g 0 := by
    intro c h1c h2c
    by_cases hc : c = 0
    · subst hc; simp
    · have hpoint : ∀ n : ℕ,
          stDeriv s t (fun r ↦ f r * g r)
              (c * LucasSequence.fibRatio s t ^ n / LucasSequence.fibConst s t) =
            f (LucasSequence.fibConst s t *
                (c * LucasSequence.fibRatio s t ^ n / LucasSequence.fibConst s t)) *
              stDeriv s t g (c * LucasSequence.fibRatio s t ^ n / LucasSequence.fibConst s t) +
            stDeriv s t f (c * LucasSequence.fibRatio s t ^ n / LucasSequence.fibConst s t) *
              g (LucasSequence.fibConstConj s t *
                (c * LucasSequence.fibRatio s t ^ n / LucasSequence.fibConst s t)) := by
        intro n
        have hne : c * LucasSequence.fibRatio s t ^ n / LucasSequence.fibConst s t ≠ 0 :=
          div_ne_zero (mul_ne_zero hc (pow_ne_zero n hq0)) hφ
        exact stDeriv_mul hφ f g hne
      have hsc : Summable fun n : ℕ ↦
          LucasSequence.fibRatio s t ^ n *
            stDeriv s t (fun r ↦ f r * g r)
              (c * LucasSequence.fibRatio s t ^ n / LucasSequence.fibConst s t) := by
        refine (h2c.add h1c).congr fun n ↦ ?_
        rw [hpoint n, mul_add]
      have hftc : stIntegralFromZero s t (stDeriv s t (fun r ↦ f r * g r)) c =
          f c * g c - f 0 * g 0 :=
        stIntegralFromZero_stDeriv hφ hq (hf0.mul hg0) c hsc
      rw [← stIntegralFromZero_add s t
        (fun x ↦ stDeriv s t f x * g (LucasSequence.fibConstConj s t * x))
        (fun x ↦ f (LucasSequence.fibConst s t * x) * stDeriv s t g x) c h1c h2c]
      refine Eq.trans ?_ hftc
      simp only [stIntegralFromZero_def, QCalculus.jacksonIntegral_def]
      congr 1
      refine tsum_congr fun n ↦ ?_
      rw [hpoint n]; ring
  have hb := hprod b h1b h2b
  have ha := hprod a h1a h2a
  rw [stIntegral_def, stIntegral_def]
  apply eq_sub_of_add_eq
  calc (stIntegralFromZero s t
          (fun x ↦ stDeriv s t f x * g (LucasSequence.fibConstConj s t * x)) b -
        stIntegralFromZero s t
          (fun x ↦ stDeriv s t f x * g (LucasSequence.fibConstConj s t * x)) a) +
      (stIntegralFromZero s t
          (fun x ↦ f (LucasSequence.fibConst s t * x) * stDeriv s t g x) b -
        stIntegralFromZero s t
          (fun x ↦ f (LucasSequence.fibConst s t * x) * stDeriv s t g x) a)
      = (stIntegralFromZero s t
          (fun x ↦ stDeriv s t f x * g (LucasSequence.fibConstConj s t * x)) b +
        stIntegralFromZero s t
          (fun x ↦ f (LucasSequence.fibConst s t * x) * stDeriv s t g x) b) -
        (stIntegralFromZero s t
          (fun x ↦ stDeriv s t f x * g (LucasSequence.fibConstConj s t * x)) a +
        stIntegralFromZero s t
          (fun x ↦ f (LucasSequence.fibConst s t * x) * stDeriv s t g x) a) := by ring
    _ = (f b * g b - f 0 * g 0) - (f a * g a - f 0 * g 0) := by rw [hb, ha]
    _ = f b * g b - f a * g a := by ring

/-- Explicit $(s,t)$-integral of monomials:
$\int_0^b x^n\,d_{s,t}x = b^{n+1} / \{n+1\}_{s,t}$. -/
theorem stIntegralFromZero_pow {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1) (n : ℕ) (b : ℂ) :
    stIntegralFromZero s t (fun r ↦ r ^ n) b = b ^ (n + 1) / stNum s t (n + 1) := by
  have hq1 : LucasSequence.fibRatio s t ≠ 1 := LucasSequence.fibRatio_ne_one hφ hdisc
  have hnorm : ‖LucasSequence.fibRatio s t ^ (n + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero n)
  rw [stIntegralFromZero_def, QCalculus.jacksonIntegral_def]
  have hterm : ∀ k : ℕ,
      LucasSequence.fibRatio s t ^ k *
          (b * LucasSequence.fibRatio s t ^ k / LucasSequence.fibConst s t) ^ n =
        (b / LucasSequence.fibConst s t) ^ n * (LucasSequence.fibRatio s t ^ (n + 1)) ^ k := by
    intro k
    rw [mul_div_right_comm, mul_pow, ← pow_mul, ← pow_mul]
    have hexp : k + k * n = (n + 1) * k := by ring
    calc LucasSequence.fibRatio s t ^ k *
          ((b / LucasSequence.fibConst s t) ^ n * LucasSequence.fibRatio s t ^ (k * n))
        = (b / LucasSequence.fibConst s t) ^ n *
          (LucasSequence.fibRatio s t ^ k * LucasSequence.fibRatio s t ^ (k * n)) := by ring
      _ = (b / LucasSequence.fibConst s t) ^ n * LucasSequence.fibRatio s t ^ (k + k * n) := by
          rw [pow_add]
      _ = (b / LucasSequence.fibConst s t) ^ n * LucasSequence.fibRatio s t ^ ((n + 1) * k) := by
          rw [hexp]
  simp_rw [hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hnorm]
  rw [stNum_succ_eq_pow_mul_qInt hφ hdisc n, QCalculus.qInt_eq_one_sub_pow_div hq1, div_pow]
  have h1q : 1 - LucasSequence.fibRatio s t ≠ 0 := sub_ne_zero.mpr hq1.symm
  have h1qn : 1 - LucasSequence.fibRatio s t ^ (n + 1) ≠ 0 := by
    intro heq
    have h1 : ‖LucasSequence.fibRatio s t ^ (n + 1)‖ = 1 := by
      rw [← sub_eq_zero.mp heq]; simp
    linarith
  field_simp [hφ, h1q, h1qn]
  ring

/-- Definite $(s,t)$-integral of monomials on $[a, b]_q$:
$\int_a^b x^n\,d_{s,t}x = (b^{n+1} - a^{n+1}) / \{n+1\}_{s,t}$. -/
theorem stIntegral_pow {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1) (n : ℕ) (a b : ℂ) :
    stIntegral s t (fun r ↦ r ^ n) a b = (b ^ (n + 1) - a ^ (n + 1)) / stNum s t (n + 1) := by
  rw [stIntegral_def, stIntegralFromZero_pow hφ hdisc hq n b,
    stIntegralFromZero_pow hφ hdisc hq n a, sub_div]

/-! ### Deformed $(s,t)$-exponentials, pantograph function, and partial theta function -/

/-- The $(1, u)$-deformed power $(a \oplus b)_{1,u}^n = \prod_{k=0}^{n-1} (a + b u^k)$
(Eq. (12), Section 2.5). -/
def stDeformedPow (a b u : ℂ) (n : ℕ) : ℂ :=
  ∏ k ∈ Finset.range n, (a + b * u ^ k)

/-- The $(\varphi_{s,t}, \varphi'_{s,t})$-deformed power
$(\alpha \oplus \beta)_{\varphi, \varphi'}^n =
\prod_{k=0}^{n-1} (\alpha \varphi_{s,t}^k + \beta \varphi'_{s,t}{}^k)$
(Eq. (11), Section 2.4). -/
noncomputable def stFibBinomPow (s t α β : ℂ) (n : ℕ) : ℂ :=
  ∏ k ∈ Finset.range n,
    (α * LucasSequence.fibConst s t ^ k + β * LucasSequence.fibConstConj s t ^ k)

theorem stDeformedPow_def (a b u : ℂ) (n : ℕ) :
    stDeformedPow a b u n = ∏ k ∈ Finset.range n, (a + b * u ^ k) := by rfl

theorem stFibBinomPow_def (s t α β : ℂ) (n : ℕ) :
    stFibBinomPow s t α β n =
      ∏ k ∈ Finset.range n,
        (α * LucasSequence.fibConst s t ^ k + β * LucasSequence.fibConstConj s t ^ k) := by rfl

@[simp] theorem stDeformedPow_zero (a b u : ℂ) : stDeformedPow a b u 0 = 1 := by
  simp [stDeformedPow_def]

@[simp] theorem stDeformedPow_one (a b u : ℂ) : stDeformedPow a b u 1 = a + b := by
  simp [stDeformedPow_def]

theorem stDeformedPow_succ (a b u : ℂ) (n : ℕ) :
    stDeformedPow a b u (n + 1) = stDeformedPow a b u n * (a + b * u ^ n) := by
  simp [stDeformedPow_def, Finset.prod_range_succ]

@[simp] theorem stFibBinomPow_zero (s t α β : ℂ) : stFibBinomPow s t α β 0 = 1 := by
  simp [stFibBinomPow_def]

theorem stFibBinomPow_succ (s t α β : ℂ) (n : ℕ) :
    stFibBinomPow s t α β (n + 1) =
      stFibBinomPow s t α β n *
        (α * LucasSequence.fibConst s t ^ n + β * LucasSequence.fibConstConj s t ^ n) := by
  simp [stFibBinomPow_def, Finset.prod_range_succ]

/-- The deformed $(s,t)$-exponential function
$\exp_{s,t}(z, u) = \sum_{n=0}^\infty u^{\binom{n}{2}} \frac{z^n}{\{n\}_{s,t}!}$
(Section 2.4; for $u = 0$, $0^{\binom{n}{2}}$ gives $1 + z$). -/
noncomputable def stExp (s t z u : ℂ) : ℂ :=
  ∑' n : ℕ, u ^ (n.choose 2) * z ^ n / stFact s t n

/-- First $(s,t)$-exponential $\mathrm{Exp}_{s,t}(z) = \exp_{s,t}(z, \varphi_{s,t})$. -/
noncomputable def stExpPhi (s t z : ℂ) : ℂ :=
  stExp s t z (LucasSequence.fibConst s t)

/-- Second $(s,t)$-exponential $\mathrm{Exp}'_{s,t}(z) = \exp_{s,t}(z, \varphi'_{s,t})$. -/
noncomputable def stExpPhiConj (s t z : ℂ) : ℂ :=
  stExp s t z (LucasSequence.fibConstConj s t)

/-- Product $(s,t)$-exponential
$\exp_{s,t}((\alpha \oplus \beta)_{\varphi,\varphi'} z) =
\sum_{n=0}^\infty (\alpha \oplus \beta)_{\varphi,\varphi'}^n \frac{z^n}{\{n\}_{s,t}!}$
(Eq. (10), Section 2.4). -/
noncomputable def stExpProd (s t α β z : ℂ) : ℂ :=
  ∑' n : ℕ, stFibBinomPow s t α β n * z ^ n / stFact s t n

/-- The $(1,u)$-deformed $(s,t)$-pantograph function
$\mathrm{E}_{s,t}(a, b; z, u) =
\sum_{n=0}^\infty (a \oplus b)_{1,u}^n \frac{z^n}{\{n\}_{s,t}!}$ (Eq. (11), Section 2.5). -/
noncomputable def stPantograph (s t a b z u : ℂ) : ℂ :=
  ∑' n : ℕ, stDeformedPow a b u n * z ^ n / stFact s t n

/-- Ramanujan's partial theta function
$\Theta_0(x, y) = \sum_{n=0}^\infty y^{\binom{n}{2}} x^n$ (Section 2.5). -/
noncomputable def partialTheta (x y : ℂ) : ℂ :=
  ∑' n : ℕ, y ^ (n.choose 2) * x ^ n

theorem stExp_def (s t z u : ℂ) :
    stExp s t z u = ∑' n : ℕ, u ^ (n.choose 2) * z ^ n / stFact s t n := by rfl

theorem stExpPhi_def (s t z : ℂ) :
    stExpPhi s t z = stExp s t z (LucasSequence.fibConst s t) := by rfl

theorem stExpPhiConj_def (s t z : ℂ) :
    stExpPhiConj s t z = stExp s t z (LucasSequence.fibConstConj s t) := by rfl

theorem stExpProd_def (s t α β z : ℂ) :
    stExpProd s t α β z = ∑' n : ℕ, stFibBinomPow s t α β n * z ^ n / stFact s t n := by rfl

theorem stPantograph_def (s t a b z u : ℂ) :
    stPantograph s t a b z u = ∑' n : ℕ, stDeformedPow a b u n * z ^ n / stFact s t n := by rfl

theorem partialTheta_def (x y : ℂ) :
    partialTheta x y = ∑' n : ℕ, y ^ (n.choose 2) * x ^ n := by rfl

@[simp] theorem stExp_zero_arg (s t u : ℂ) : stExp s t 0 u = 1 := by
  rw [stExp_def, tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

@[simp] theorem stExpPhi_zero (s t : ℂ) : stExpPhi s t 0 = 1 :=
  stExp_zero_arg s t (LucasSequence.fibConst s t)

@[simp] theorem stExpPhiConj_zero (s t : ℂ) : stExpPhiConj s t 0 = 1 :=
  stExp_zero_arg s t (LucasSequence.fibConstConj s t)

@[simp] theorem stExpProd_zero (s t α β : ℂ) : stExpProd s t α β 0 = 1 := by
  rw [stExpProd_def, tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

@[simp] theorem stPantograph_zero_arg (s t a b u : ℂ) : stPantograph s t a b 0 u = 1 := by
  rw [stPantograph_def, tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

@[simp] theorem partialTheta_zero_left (y : ℂ) : partialTheta 0 y = 1 := by
  rw [partialTheta_def, tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

/-! ### Symbolic $(s,t)$-powers, deformed compositions, and substitution integrals -/

/-- The $k$-th symbolic $(s,t)$-power $f^{[k]}(x)$ anchored at $\eta$:
$f^{[0]}(x) = 1$ and $f^{[k+1]}(x) = \{k+1\}_{s,t} \int_\eta^x f^{[k]}(r) (\mathbf{D}_{s,t} f)(r)\,
d_{s,t} r$ (Section 3, Eq. (12)). -/
noncomputable def symPowAt (s t η : ℂ) (f : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0, _ => 1
  | k + 1, x =>
    stNum s t (k + 1) * stIntegral s t (fun r ↦ symPowAt s t η f k r * stDeriv s t f r) η x

/-- The $k$-th symbolic $(s,t)$-power $f^{[k]}(x)$ anchored at $0$. -/
noncomputable def symPow (s t : ℂ) (f : ℂ → ℂ) (k : ℕ) (x : ℂ) : ℂ :=
  symPowAt s t 0 f k x

@[simp] theorem symPowAt_zero (s t η : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    symPowAt s t η f 0 x = 1 := by rfl

theorem symPowAt_succ (s t η : ℂ) (f : ℂ → ℂ) (k : ℕ) (x : ℂ) :
    symPowAt s t η f (k + 1) x =
      stNum s t (k + 1) *
        stIntegral s t (fun r ↦ symPowAt s t η f k r * stDeriv s t f r) η x := by rfl

theorem symPow_def (s t : ℂ) (f : ℂ → ℂ) (k : ℕ) (x : ℂ) :
    symPow s t f k x = symPowAt s t 0 f k x := by rfl

@[simp] theorem symPow_zero (s t : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    symPow s t f 0 x = 1 := by rfl

@[simp] theorem symPowAt_self (s t η : ℂ) (f : ℂ → ℂ) (k : ℕ) :
    symPowAt s t η f (k + 1) η = 0 := by
  simp [symPowAt_succ]

/-- The $u$-deformed $(s,t)$-composition $g_{s,t}[f, u](x)$ anchored at $\eta$
(Definition 1, Eq. (13)). -/
noncomputable def stCompAt (s t η u : ℂ) (g : ℕ → ℂ) (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  ∑' n : ℕ, u ^ (n.choose 2) * g n * symPowAt s t η f n x / stFact s t n

/-- The $u$-deformed $(s,t)$-composition $g_{s,t}[f, u](x)$ anchored at $0$. -/
noncomputable def stComp (s t u : ℂ) (g : ℕ → ℂ) (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  stCompAt s t 0 u g f x

/-- The $(1,u)$-deformed $(s,t)$-composition $g_{s,t}[a,b; f, u](x)$ anchored at $\eta$
(Definition 2, Eq. (14)). -/
noncomputable def stCompABAt (s t η a b u : ℂ) (g : ℕ → ℂ) (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  ∑' n : ℕ, stDeformedPow a b u n * g n * symPowAt s t η f n x / stFact s t n

/-- The $(1,u)$-deformed $(s,t)$-composition $g_{s,t}[a,b; f, u](x)$ anchored at $0$. -/
noncomputable def stCompAB (s t a b u : ℂ) (g : ℕ → ℂ) (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  stCompABAt s t 0 a b u g f x

/-- The $(s,t)$-pantograph composition $\mathrm{E}_{s,t}[a,b; f(x), u]$ anchored at $\eta$. -/
noncomputable def stPantographCompAt (s t η a b u : ℂ) (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  stCompABAt s t η a b u (fun _ ↦ 1) f x

/-- The $(s,t)$-exponential composition $\exp_{s,t}[f(x), u]$ anchored at $\eta$. -/
noncomputable def stExpCompAt (s t η u : ℂ) (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  stCompAt s t η u (fun _ ↦ 1) f x

theorem stCompAt_def (s t η u : ℂ) (g : ℕ → ℂ) (f : ℂ → ℂ) (x : ℂ) :
    stCompAt s t η u g f x =
      ∑' n : ℕ, u ^ (n.choose 2) * g n * symPowAt s t η f n x / stFact s t n := by rfl

theorem stComp_def (s t u : ℂ) (g : ℕ → ℂ) (f : ℂ → ℂ) (x : ℂ) :
    stComp s t u g f x = stCompAt s t 0 u g f x := by rfl

theorem stCompABAt_def (s t η a b u : ℂ) (g : ℕ → ℂ) (f : ℂ → ℂ) (x : ℂ) :
    stCompABAt s t η a b u g f x =
      ∑' n : ℕ, stDeformedPow a b u n * g n * symPowAt s t η f n x / stFact s t n := by rfl

theorem stCompAB_def (s t a b u : ℂ) (g : ℕ → ℂ) (f : ℂ → ℂ) (x : ℂ) :
    stCompAB s t a b u g f x = stCompABAt s t 0 a b u g f x := by rfl

theorem stPantographCompAt_def (s t η a b u : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    stPantographCompAt s t η a b u f x = stCompABAt s t η a b u (fun _ ↦ 1) f x := by rfl

theorem stExpCompAt_def (s t η u : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    stExpCompAt s t η u f x = stCompAt s t η u (fun _ ↦ 1) f x := by rfl

@[simp] theorem stPantographCompAt_self (s t η a b u : ℂ) (f : ℂ → ℂ) :
    stPantographCompAt s t η a b u f η = 1 := by
  rw [stPantographCompAt_def, stCompABAt_def, tsum_eq_single 0]
  · simp
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp

@[simp] theorem stExpCompAt_self (s t η u : ℂ) (f : ℂ → ℂ) :
    stExpCompAt s t η u f η = 1 := by
  rw [stExpCompAt_def, stCompAt_def, tsum_eq_single 0]
  · simp
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp

/-- The monomial substitution integral $\sqint_{f(a)}^{f(b)} x^n\,d_{s,t}x =
(f^{[n+1]}(b) - f^{[n+1]}(a)) / \{n+1\}_{s,t}$ (Definition 3, Section 3). -/
noncomputable def stSubstMono (s t η : ℂ) (f : ℂ → ℂ) (a b : ℂ) (n : ℕ) : ℂ :=
  (symPowAt s t η f (n + 1) b - symPowAt s t η f (n + 1) a) / stNum s t (n + 1)

/-- The series substitution integral $\sqint_{f(a)}^{f(b)} g(x, u)\,d_{s,t}x$ (Section 3). -/
noncomputable def stSubstSeries (s t η u : ℂ) (g : ℕ → ℂ) (f : ℂ → ℂ) (a b : ℂ) : ℂ :=
  ∑' n : ℕ, u ^ (n.choose 2) * g n / stFact s t n * stSubstMono s t η f a b n

theorem stSubstMono_def (s t η : ℂ) (f : ℂ → ℂ) (a b : ℂ) (n : ℕ) :
    stSubstMono s t η f a b n =
      (symPowAt s t η f (n + 1) b - symPowAt s t η f (n + 1) a) / stNum s t (n + 1) := by rfl

theorem stSubstSeries_def (s t η u : ℂ) (g : ℕ → ℂ) (f : ℂ → ℂ) (a b : ℂ) :
    stSubstSeries s t η u g f a b =
      ∑' n : ℕ, u ^ (n.choose 2) * g n / stFact s t n * stSubstMono s t η f a b n := by rfl

end

end Papers.arxiv_2405_11332

public section

namespace QCalculus

open Filter Finset
open scoped Topology

section QAddPowRing

variable {R : Type*} [CommRing R]

/-- Finite $q$-Pochhammer factorization $(1 - y)_q^n = (y; q)_n$ over a commutative ring `R`. -/
theorem qAddPow_one_neg_eq_qPochhammer (q y : R) (n : ℕ) :
    qAddPow q 1 (-y) n = TauCeti.qPochhammer y q n := by
  rw [qAddPow_def, qPochhammer_eq_sum_qBinom]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_pow, mul_one, neg_eq_neg_one_mul y, mul_pow]
  ring

/-- Self-cancellation $(x - x)_q^n = 0$ for $1 \le n$ over a commutative ring `R`. -/
theorem qAddPow_self_neg (q x : R) {n : ℕ} (hn : 1 ≤ n) :
    qAddPow q x (-x) n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hscale : qAddPow q (x * 1) (x * (-1)) (1 + m) = x ^ (1 + m) * qAddPow q 1 (-1) (1 + m) :=
    qAddPow_mul_scale q x 1 (-1) (1 + m)
  rw [mul_one, mul_neg_one] at hscale
  rw [hscale, qAddPow_one_neg_eq_qPochhammer, add_comm 1 m, TauCeti.qPochhammer_one_left_succ,
    mul_zero]

end QAddPowRing

section QAddPowField

variable {K : Type*} [Field K]

/-- Homogeneous $q$-Pochhammer factorization $(x + y)_q^n = x^n (-y / x; q)_n$ for $x \ne 0$. -/
theorem qAddPow_eq_pow_mul_qPochhammer (q : K) {x : K} (hx : x ≠ 0) (y : K) (n : ℕ) :
    qAddPow q x y n = x ^ n * TauCeti.qPochhammer (-y / x) q n := by
  have hscale := qAddPow_mul_scale q x 1 (y / x) n
  rw [mul_one, mul_div_cancel₀ y hx] at hscale
  have hpoch := qAddPow_one_neg_eq_qPochhammer q (-y / x) n
  rw [show -(-y / x) = y / x by ring] at hpoch
  rw [hscale, hpoch]

end QAddPowField

section QExpDefs

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Jackson's little $q$-exponential series $e_q(z) = \sum_{n = 0}^\infty \frac{z^n}{[n]_q!}$. -/
noncomputable def littleQExp (q z : 𝕜) : 𝕜 :=
  ∑' n : ℕ, z ^ n / QAnalogue.qFactorial q n

/-- Jackson's big $q$-exponential series
$E_q(z) = \sum_{n = 0}^\infty \frac{q^{\binom{n}{2}} z^n}{[n]_q!}$. -/
noncomputable def bigQExp (q z : 𝕜) : 𝕜 :=
  ∑' n : ℕ, q ^ (n.choose 2) * z ^ n / QAnalogue.qFactorial q n

/-- Explicit infinite-series unfolding of `QCalculus.littleQExp`. -/
theorem littleQExp_def (q z : 𝕜) :
    littleQExp q z = ∑' n : ℕ, z ^ n / QAnalogue.qFactorial q n := by rfl

/-- Explicit infinite-series unfolding of `QCalculus.bigQExp`. -/
theorem bigQExp_def (q z : 𝕜) :
    bigQExp q z = ∑' n : ℕ, q ^ (n.choose 2) * z ^ n / QAnalogue.qFactorial q n := by rfl

/-- At $z = 0$, $e_q(0) = 1$. -/
@[simp]
theorem littleQExp_zero_right (q : 𝕜) : littleQExp q 0 = 1 := by
  rw [littleQExp_def, tsum_eq_single 0]
  · simp
  · intro n hn
    rw [zero_pow hn, zero_div]

/-- At $z = 0$, $E_q(0) = 1$. -/
@[simp]
theorem bigQExp_zero_right (q : 𝕜) : bigQExp q 0 = 1 := by
  rw [bigQExp_def, tsum_eq_single 0]
  · simp
  · intro n hn
    rw [zero_pow hn, mul_zero, zero_div]

private lemma littleQExp_term_eq_qPochhammer {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) (n : ℕ) :
    z ^ n / QAnalogue.qFactorial q n =
      ((1 - q) * z) ^ n / TauCeti.qPochhammer q q n := by
  have h1q : (1 - q) ^ n ≠ 0 :=
    pow_ne_zero n (sub_ne_zero.mpr fun h ↦ by simp [← h] at hq)
  rw [qPochhammer_self_eq_one_sub_pow_mul_qFactorial, mul_pow,
    mul_div_mul_left _ _ h1q]

private lemma bigQExp_term_eq_euler {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) (n : ℕ) :
    q ^ (n.choose 2) * z ^ n / QAnalogue.qFactorial q n =
      (-1 : 𝕜) ^ n * q ^ (n.choose 2) * (-((1 - q) * z)) ^ n / TauCeti.qPochhammer q q n := by
  have h1q : (1 - q) ^ n ≠ 0 :=
    pow_ne_zero n (sub_ne_zero.mpr fun h ↦ by simp [← h] at hq)
  have hneg : (-1 : 𝕜) ^ n * (-((1 - q) * z)) ^ n = (1 - q) ^ n * z ^ n := by
    rw [neg_eq_neg_one_mul ((1 - q) * z), mul_pow, mul_pow, ← mul_assoc ((-1 : 𝕜) ^ n),
      ← pow_add (-1 : 𝕜) n n, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [qPochhammer_self_eq_one_sub_pow_mul_qFactorial,
    show (-1 : 𝕜) ^ n * q ^ n.choose 2 * (-((1 - q) * z)) ^ n =
      ((-1 : 𝕜) ^ n * (-((1 - q) * z)) ^ n) * q ^ n.choose 2 by ring,
    hneg, mul_assoc ((1 - q) ^ n), mul_comm (z ^ n),
    mul_div_mul_left _ _ h1q]

end QExpDefs

section QExpCompleteNormedField

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Absolute summability of the series for `QCalculus.littleQExp q z`. -/
theorem summable_norm_littleQExp_term {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖(1 - q) * z‖ < 1) :
    Summable fun n : ℕ ↦ ‖z ^ n / QAnalogue.qFactorial q n‖ := by
  refine (summable_norm_qBinomial_term (0 : 𝕜) hq hz).congr fun n ↦ ?_
  rw [TauCeti.qPochhammer_zero_left, one_div_mul_eq_div, littleQExp_term_eq_qPochhammer hq]

private lemma hasSum_littleQExp {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖(1 - q) * z‖ < 1) :
    HasSum (fun n : ℕ ↦ z ^ n / QAnalogue.qFactorial q n)
      (TauCeti.qPochhammerInf ((1 - q) * z) q)⁻¹ := by
  have h := hasSum_inv_qPochhammer_mul_pow hq hz
  rw [one_div] at h
  exact h.congr_fun fun n ↦ littleQExp_term_eq_qPochhammer hq z n

private lemma littleQExp_eq_inv_qPochhammerInf {q z : 𝕜} (hq : ‖q‖ < 1)
    (hz : ‖(1 - q) * z‖ < 1) :
    littleQExp q z = (TauCeti.qPochhammerInf ((1 - q) * z) q)⁻¹ :=
  (hasSum_littleQExp hq hz).tsum_eq

private lemma summable_norm_bigQExp_term {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    Summable fun n : ℕ ↦ ‖q ^ (n.choose 2) * z ^ n / QAnalogue.qFactorial q n‖ := by
  refine (summable_norm_euler_qPochhammerInf hq (-((1 - q) * z))).congr fun n ↦ ?_
  rw [bigQExp_term_eq_euler hq z n]

private lemma hasSum_bigQExp {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    HasSum (fun n : ℕ ↦ q ^ (n.choose 2) * z ^ n / QAnalogue.qFactorial q n)
      (TauCeti.qPochhammerInf (-((1 - q) * z)) q) :=
  (hasSum_euler_qPochhammerInf hq (-((1 - q) * z))).congr_fun fun n ↦
    bigQExp_term_eq_euler hq z n

private lemma bigQExp_eq_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    bigQExp q z = TauCeti.qPochhammerInf (-((1 - q) * z)) q :=
  (hasSum_bigQExp hq z).tsum_eq

/-- Reciprocal identity $e_q(z) E_q(-z) = 1$. -/
theorem littleQExp_mul_bigQExp_neg {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖(1 - q) * z‖ < 1) :
    littleQExp q z * bigQExp q (-z) = 1 := by
  rw [littleQExp_eq_inv_qPochhammerInf hq hz, bigQExp_eq_qPochhammerInf hq (-z), mul_neg, neg_neg]
  exact inv_mul_cancel₀ (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hz)

/-- Cauchy-product generating function of `QCalculus.qAddPow`. -/
theorem hasSum_qAddPow_div_qFactorial {q t x y : 𝕜} (hq : ‖q‖ < 1)
    (htx : ‖(1 - q) * (t * x)‖ < 1) :
    HasSum (fun n : ℕ ↦ qAddPow q x y n * t ^ n / QAnalogue.qFactorial q n)
      (littleQExp q (t * x) * bigQExp q (t * y)) := by
  have hcauchy := hasSum_sum_range_mul_of_summable_norm
    (summable_norm_bigQExp_term hq (t * y)) (summable_norm_littleQExp_term hq htx)
  rw [← bigQExp_def, ← littleQExp_def, mul_comm (bigQExp q (t * y))] at hcauchy
  refine hcauchy.congr_fun fun n ↦ ?_
  rw [qAddPow_def, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hfk := qFactorial_ne_zero_of_norm_lt_one hq k
  have hfnk := qFactorial_ne_zero_of_norm_lt_one hq (n - k)
  have hfn := qFactorial_ne_zero_of_norm_lt_one hq n
  have hbinom := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q hkn
  have htpow : t ^ (n - k) * t ^ k = t ^ n := by rw [← pow_add, Nat.sub_add_cancel hkn]
  rw [mul_pow t y k, mul_pow t x (n - k)]
  field_simp [hfk, hfnk, hfn]
  rw [← hbinom, ← htpow]
  ring

end QExpCompleteNormedField

section QExpQDeriv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

private lemma hasDerivAt_power_series_zero {c : ℕ → 𝕜} {R : ℝ} (hR : 0 < R)
    (hs : Summable fun n : ℕ ↦ ‖c n‖ * R ^ n) :
    HasDerivAt (fun z : 𝕜 ↦ ∑' n : ℕ, c n * z ^ n) (c 1) 0 := by
  have hs_shift : Summable fun m : ℕ ↦ ‖c (m + 2)‖ * R ^ m := by
    refine (((summable_nat_add_iff 2).mpr hs).div_const (R ^ 2)).congr fun m ↦ ?_
    rw [pow_add R m 2, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero 2 hR.ne')]
  let M : ℝ := ∑' m : ℕ, ‖c (m + 2)‖ * R ^ m
  have hM : 0 ≤ M := tsum_nonneg fun _ ↦ by positivity
  have hf0 : (∑' n : ℕ, c n * (0 : 𝕜) ^ n) = c 0 := by
    rw [tsum_eq_single 0]
    · simp
    · intro n hn; rw [zero_pow hn, mul_zero]
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
  filter_upwards [Metric.ball_mem_nhds (0 : 𝕜) (lt_min hR (by positivity : 0 < ε / (M + 1)))]
    with z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hzR : ‖z‖ ≤ R := (hz.trans_le (min_le_left _ _)).le
  have hzε : M * ‖z‖ ≤ ε := by
    have hlt := (lt_div_iff₀ (show (0 : ℝ) < M + 1 by linarith)).mp (hz.trans_le (min_le_right _ _))
    nlinarith [norm_nonneg z]
  have hsz_norm : Summable fun n : ℕ ↦ ‖c n * z ^ n‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hs
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzR n) (norm_nonneg _)
  have hsz : Summable fun n : ℕ ↦ c n * z ^ n := hsz_norm.of_norm
  have hsz1 : Summable fun n : ℕ ↦ c (n + 1) * z ^ (n + 1) := (summable_nat_add_iff 1).mpr hsz
  have htail_norm : Summable fun m : ℕ ↦ ‖c (m + 2) * z ^ m‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hs_shift
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzR m) (norm_nonneg _)
  simp only [zero_add, smul_eq_mul, hf0]
  rw [hsz.tsum_eq_zero_add, hsz1.tsum_eq_zero_add]
  simp only [pow_zero, mul_one, zero_add, pow_one]
  have hsub : c 0 + (c 1 * z + ∑' m : ℕ, c (m + 2) * z ^ (m + 2)) - c 0 - z * c 1 =
      z ^ 2 * ∑' m : ℕ, c (m + 2) * z ^ m := by
    rw [← tsum_mul_left]
    have hcongr : (∑' m : ℕ, c (m + 2) * z ^ (m + 2)) =
        ∑' m : ℕ, z ^ 2 * (c (m + 2) * z ^ m) :=
      tsum_congr fun m ↦ by rw [pow_add z m 2]; ring
    rw [hcongr]; ring
  rw [hsub, norm_mul, norm_pow]
  calc
    ‖z‖ ^ 2 * ‖∑' m : ℕ, c (m + 2) * z ^ m‖
        ≤ ‖z‖ ^ 2 * ∑' m : ℕ, ‖c (m + 2) * z ^ m‖ :=
          mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm htail_norm) (sq_nonneg ‖z‖)
    _ ≤ ‖z‖ ^ 2 * M := by
          refine mul_le_mul_of_nonneg_left (htail_norm.tsum_le_tsum (fun m ↦ ?_) hs_shift)
            (sq_nonneg ‖z‖)
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzR m) (norm_nonneg _)
    _ = (M * ‖z‖) * ‖z‖ := by ring
    _ ≤ ε * ‖z‖ := mul_le_mul_of_nonneg_right hzε (norm_nonneg z)

/-- The Fréchet derivative of `QCalculus.littleQExp q` at $0$ is $1$. -/
theorem hasDerivAt_littleQExp_zero {q : 𝕜} (hq : ‖q‖ < 1) :
    HasDerivAt (littleQExp q) 1 0 := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hq
  obtain ⟨u, hu⟩ := NormedField.exists_one_lt_norm 𝕜
  have hu_pos : 0 < ‖u‖ := zero_lt_one.trans hu
  have hu_ne : u ≠ 0 := norm_pos_iff.mp hu_pos
  let z₀ : 𝕜 := ((1 - q) * u)⁻¹
  have hz0_ne : z₀ ≠ 0 := inv_ne_zero (mul_ne_zero h1q hu_ne)
  have hR : 0 < ‖z₀‖ := norm_pos_iff.mpr hz0_ne
  have hz0_lt : ‖(1 - q) * z₀‖ < 1 := by
    have hmul : (1 - q) * z₀ = u⁻¹ := by
      dsimp only [z₀]
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ h1q, one_mul]
    rw [hmul, norm_inv]
    exact inv_lt_one_of_one_lt₀ hu
  have hs : Summable fun n : ℕ ↦ ‖(QAnalogue.qFactorial q n)⁻¹‖ * ‖z₀‖ ^ n := by
    refine (summable_norm_littleQExp_term hq hz0_lt).congr fun n ↦ ?_
    rw [div_eq_mul_inv, norm_mul, norm_pow, mul_comm]
  have hd := hasDerivAt_power_series_zero (c := fun n ↦ (QAnalogue.qFactorial q n)⁻¹) hR hs
  simp only [QAnalogue.qFactorial_one_right, inv_one] at hd
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
  rw [littleQExp_def]
  exact tsum_congr fun n ↦ by rw [div_eq_mul_inv, mul_comm]

/-- The Fréchet derivative of `QCalculus.bigQExp q` at $0$ is $1$. -/
theorem hasDerivAt_bigQExp_zero {q : 𝕜} (hq : ‖q‖ < 1) :
    HasDerivAt (bigQExp q) 1 0 := by
  obtain ⟨z₀, hz0⟩ := NormedField.exists_one_lt_norm 𝕜
  have hR : 0 < ‖z₀‖ := zero_lt_one.trans hz0
  have hs : Summable fun n : ℕ ↦ ‖q ^ (n.choose 2) / QAnalogue.qFactorial q n‖ * ‖z₀‖ ^ n := by
    refine (summable_norm_bigQExp_term hq z₀).congr fun n ↦ ?_
    rw [norm_div, norm_mul, norm_pow, norm_pow, norm_div, norm_pow, ← div_mul_eq_mul_div]
  have hd := hasDerivAt_power_series_zero (c := fun n ↦ q ^ (n.choose 2) / QAnalogue.qFactorial q n)
    hR hs
  have hc1 : q ^ (Nat.choose 1 2) / QAnalogue.qFactorial q 1 = 1 := by simp
  rw [hc1] at hd
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
  rw [bigQExp_def]
  exact tsum_congr fun n ↦ by rw [div_mul_eq_mul_div]

/-- Jackson $q$-derivative eigenfunction law $D_q e_q(z) = e_q(z)$. -/
theorem qDeriv_littleQExp {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖(1 - q) * z‖ < 1) :
    qDeriv q (littleQExp q) z = littleQExp q z := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [qDeriv_zero, (hasDerivAt_littleQExp_zero hq).deriv, littleQExp_zero_right]
  · have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hq
    have hqz : ‖(1 - q) * (q * z)‖ < 1 := by
      rw [show (1 - q) * (q * z) = q * ((1 - q) * z) by ring, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hq.le).trans_lt hz
    have hw_ne : TauCeti.qPochhammerInf ((1 - q) * z) q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hz
    have hqw_ne : TauCeti.qPochhammerInf ((1 - q) * (q * z)) q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hqz
    have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq ((1 - q) * z)
    rw [show (1 - q) * z * q = (1 - q) * (q * z) by ring] at hshift
    rw [qDeriv_of_ne_zero hz0, littleQExp_eq_inv_qPochhammerInf hq hz,
      littleQExp_eq_inv_qPochhammerInf hq hqz]
    have h1w : 1 - (1 - q) * z ≠ 0 := left_ne_zero_of_mul (hshift ▸ hw_ne)
    rw [hshift]
    field_simp [hz0, h1q, h1w, hqw_ne]
    ring

/-- Jackson $q$-derivative shift law $D_q E_q(z) = E_q(q z)$. -/
theorem qDeriv_bigQExp {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    qDeriv q (bigQExp q) z = bigQExp q (q * z) := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [qDeriv_zero, (hasDerivAt_bigQExp_zero hq).deriv, mul_zero, bigQExp_zero_right]
  · have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hq
    have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq (-((1 - q) * z))
    rw [show -((1 - q) * z) * q = -((1 - q) * (q * z)) by ring] at hshift
    rw [qDeriv_of_ne_zero hz0, bigQExp_eq_qPochhammerInf hq z,
      bigQExp_eq_qPochhammerInf hq (q * z), hshift]
    field_simp [hz0, h1q]
    ring

end QExpQDeriv

end QCalculus

end
