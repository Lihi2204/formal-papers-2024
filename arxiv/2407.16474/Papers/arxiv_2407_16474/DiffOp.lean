module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ulrich Abel, Ana Maria Acu, Margareta Heilmann, Ioan Raşa,
"Asymptotic properties for a general class of Szász-Mirakjan-Durrmeyer operators",
arXiv:2407.16474 (v1), https://arxiv.org/abs/2407.16474.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Pointwise Higher Derivatives, Peano Taylor Expansion, and $\mathcal{D}_j^{2k}$

This module provides the pointwise higher-differentiability predicate `HasIteratedDerivAt`,
Peano's Taylor theorem with little-o remainder on `taylorWithinEval`, and the differential
operators $\mathcal{D}_j^2$ (`diffOp2`) and $\mathcal{D}_j^{2k}$ (`diffOp2Pow`) used to express
the coefficients of the asymptotic expansions of the general Szász--Mirakjan--Durrmeyer operators
$S_{n,j}$.

## Main declarations

- **Pointwise iterated differentiability**:
  - `Papers.arxiv_2407_16474.HasIteratedDerivAt`,
  `Papers.arxiv_2407_16474.hasIteratedDerivAt_def`,
    `Papers.arxiv_2407_16474.hasIteratedDerivAt_zero`,
    `Papers.arxiv_2407_16474.hasIteratedDerivAt_one`,
    `Papers.arxiv_2407_16474.HasIteratedDerivAt.of_le`,
    `Papers.arxiv_2407_16474.HasIteratedDerivAt.eventually`,
    `Papers.arxiv_2407_16474.HasIteratedDerivAt.differentiableAt_iteratedDeriv`,
    `Papers.arxiv_2407_16474.HasIteratedDerivAt.continuousAt`,
    `Papers.arxiv_2407_16474.HasIteratedDerivAt.deriv_iff`,
    `Papers.arxiv_2407_16474.HasIteratedDerivAt.congr_eventuallyEq`,
    `Papers.arxiv_2407_16474.ContDiffAt.hasIteratedDerivAt`.
  - Closure and exact pointwise Leibniz/power rules:
    `Papers.arxiv_2407_16474.HasIteratedDerivAt.add`,
    `Papers.arxiv_2407_16474.HasIteratedDerivAt.sub`,
    `Papers.arxiv_2407_16474.HasIteratedDerivAt.neg`,
    `Papers.arxiv_2407_16474.HasIteratedDerivAt.const_mul`,
    `Papers.arxiv_2407_16474.HasIteratedDerivAt.mul`,
    `Papers.arxiv_2407_16474.HasIteratedDerivAt.zpow`,
    `Papers.arxiv_2407_16474.hasIteratedDerivAt_zpow`,
    `Papers.arxiv_2407_16474.HasIteratedDerivAt.iteratedDeriv_mul`,
    `Papers.arxiv_2407_16474.iteratedDeriv_zpow_of_ne_zero`.
- **Peano's Taylor theorem**:
  - `Papers.arxiv_2407_16474.HasIteratedDerivAt.taylor_isLittleO`,
    `Papers.arxiv_2407_16474.HasIteratedDerivAt.taylor_isLittleO_of_continuousAt`.
- **Differential operators $\mathcal{D}_j^2$ and $\mathcal{D}_j^{2k}$**:
  - `Papers.arxiv_2407_16474.diffOp2`, `Papers.arxiv_2407_16474.diffOp2_def`,
    `Papers.arxiv_2407_16474.diffOp2Pow`, `Papers.arxiv_2407_16474.diffOp2Pow_def`,
    `Papers.arxiv_2407_16474.diffOp2Pow_zero`, `Papers.arxiv_2407_16474.diffOp2Pow_one`,
    `Papers.arxiv_2407_16474.diffOp2Pow_eq_sum`.
  - Commutation and iteration: `Papers.arxiv_2407_16474.deriv_diffOp2`,
    `Papers.arxiv_2407_16474.diffOp2Pow_eq_iterate`,
    `Papers.arxiv_2407_16474.deriv_diffOp2Pow`,
    `Papers.arxiv_2407_16474.iteratedDeriv_diffOp2Pow`,
    `Papers.arxiv_2407_16474.iteratedDeriv_diffOp2Pow_eq_sum`.
  - Linearity and monomial identities: `Papers.arxiv_2407_16474.diffOp2_const`,
    `Papers.arxiv_2407_16474.diffOp2_const_mul`, `Papers.arxiv_2407_16474.diffOp2_neg`,
    `Papers.arxiv_2407_16474.diffOp2Pow_const`, `Papers.arxiv_2407_16474.diffOp2Pow_const_mul`,
    `Papers.arxiv_2407_16474.diffOp2Pow_neg`, `Papers.arxiv_2407_16474.diffOp2Pow_zpow`,
    `Papers.arxiv_2407_16474.diffOp2Pow_monomial`,
    `Papers.arxiv_2407_16474.diffOp2Pow_pow_self`,
    `Papers.arxiv_2407_16474.diffOp2Pow_pow_self_nat`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2407.16474v1`):
- Lines 246–264: `diffOp2`, `diffOp2Pow`,
  `diffOp2Pow_zero`, `diffOp2Pow_one`, `diffOp2Pow_eq_iterate`.
- Lines 926–930 (remark following `\label{theorem-asymptotic expansion}`):
  `diffOp2Pow_pow_self`, `diffOp2Pow_pow_self_nat`.
- Lines 955–958 (class $H^{(k)}(x)$ in `\label{Lemma-Sikkema}`) and line 907:
  `HasIteratedDerivAt`, `HasIteratedDerivAt.taylor_isLittleO`,
  `HasIteratedDerivAt.taylor_isLittleO_of_continuousAt`.
- Lines 1070–1075 and 1121–1265: `diffOp2Pow_eq_sum`, `iteratedDeriv_diffOp2Pow`,
  `iteratedDeriv_diffOp2Pow_eq_sum`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_16474

open scoped Topology Nat
open Filter Set

/-! ### Pointwise iterated differentiability -/

/-- Exact pointwise existence of the `n`-th derivative of `f : ℝ → ℝ` at `x : ℝ`:
`HasIteratedDerivAt 0 f x` is `True`, and `HasIteratedDerivAt (n + 1) f x` asserts that
`HasIteratedDerivAt n f` holds in a neighborhood of `x` and `iteratedDeriv n f` is
differentiable at `x`. -/
def HasIteratedDerivAt : ℕ → (ℝ → ℝ) → ℝ → Prop
  | 0, _, _ => True
  | n + 1, f, x =>
    (∀ᶠ y in 𝓝 x, HasIteratedDerivAt n f y) ∧ DifferentiableAt ℝ (iteratedDeriv n f) x

/-- Definitional unfolding of `HasIteratedDerivAt`. -/
theorem hasIteratedDerivAt_def (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    HasIteratedDerivAt n f x ↔
      match n with
      | 0 => True
      | m + 1 =>
        (∀ᶠ y in 𝓝 x, HasIteratedDerivAt m f y) ∧ DifferentiableAt ℝ (iteratedDeriv m f) x := by
  cases n <;> rfl

/-- Zeroth-order pointwise iterated differentiability holds unconditionally. -/
@[simp]
theorem hasIteratedDerivAt_zero (f : ℝ → ℝ) (x : ℝ) : HasIteratedDerivAt 0 f x :=
  trivial

/-- Characterization of `HasIteratedDerivAt (n + 1) f x`. -/
theorem hasIteratedDerivAt_succ (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    HasIteratedDerivAt (n + 1) f x ↔
      (∀ᶠ y in 𝓝 x, HasIteratedDerivAt n f y) ∧ DifferentiableAt ℝ (iteratedDeriv n f) x :=
  Iff.rfl

/-- First-order pointwise iterated differentiability coincides with `DifferentiableAt ℝ f x`. -/
@[simp, grind =]
theorem hasIteratedDerivAt_one (f : ℝ → ℝ) (x : ℝ) :
    HasIteratedDerivAt 1 f x ↔ DifferentiableAt ℝ f x := by
  simp [hasIteratedDerivAt_succ]

/-- Monotonicity of `HasIteratedDerivAt` in the derivative order. -/
theorem HasIteratedDerivAt.of_le {m n : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (h : HasIteratedDerivAt n f x) (hmn : m ≤ n) : HasIteratedDerivAt m f x := by
  induction n generalizing m x with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hmn
    trivial
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hm
    · exact h
    · exact ih h.1.self_of_nhds (Nat.lt_succ_iff.mp hm)

/-- `HasIteratedDerivAt (n + 1) f x` propagates `HasIteratedDerivAt n f` to a neighborhood of
`x`. -/
theorem HasIteratedDerivAt.eventually {n : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (h : HasIteratedDerivAt (n + 1) f x) : ∀ᶠ y in 𝓝 x, HasIteratedDerivAt n f y :=
  h.1

/-- `HasIteratedDerivAt n f x` propagates any strictly lower order `m < n` to a neighborhood of
`x`. -/
theorem HasIteratedDerivAt.eventually_of_lt {m n : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (h : HasIteratedDerivAt n f x) (hm : m < n) : ∀ᶠ y in 𝓝 x, HasIteratedDerivAt m f y :=
  (h.of_le hm).eventually

/-- If `HasIteratedDerivAt n f x` and `m < n`, then `iteratedDeriv m f` is differentiable at `x`. -/
theorem HasIteratedDerivAt.differentiableAt_iteratedDeriv {m n : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (h : HasIteratedDerivAt n f x) (hm : m < n) :
    DifferentiableAt ℝ (_root_.iteratedDeriv m f) x :=
  (h.of_le hm).2

/-- If `HasIteratedDerivAt n f x` and `1 ≤ n`, then `f` is differentiable at `x`. -/
theorem HasIteratedDerivAt.differentiableAt {n : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (h : HasIteratedDerivAt n f x) (hn : 1 ≤ n) : DifferentiableAt ℝ f x :=
  (hasIteratedDerivAt_one f x).mp (h.of_le hn)

/-- If `HasIteratedDerivAt n f x` and `1 ≤ n`, then `f` is continuous at `x`. -/
theorem HasIteratedDerivAt.continuousAt {n : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (h : HasIteratedDerivAt n f x) (hn : 1 ≤ n) : ContinuousAt f x :=
  (h.differentiableAt hn).continuousAt

/-- `HasIteratedDerivAt` depends only on the germ of `f` in `𝓝 x`. -/
theorem HasIteratedDerivAt.congr_eventuallyEq {n : ℕ} {f g : ℝ → ℝ} {x : ℝ}
    (hf : HasIteratedDerivAt n f x) (hfg : f =ᶠ[𝓝 x] g) : HasIteratedDerivAt n g x := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · filter_upwards [hf.1, eventually_eventuallyEq_nhds.mpr hfg] with y hy hyfg
      exact ih hy hyfg
    · exact hf.2.congr_of_eventuallyEq (hfg.iteratedDeriv n).symm

/-- Every `ContDiffAt ℝ n f x` function satisfies `HasIteratedDerivAt n f x`. -/
theorem ContDiffAt.hasIteratedDerivAt {n : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (h : ContDiffAt ℝ n f x) : HasIteratedDerivAt n f x := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · filter_upwards [h.eventually (by simp)] with y hy
      exact ih (hy.of_le (by norm_cast; omega))
    · rw [iteratedDeriv_eq_equiv_comp, LinearIsometryEquiv.comp_differentiableAt_iff]
      exact h.differentiableAt_iteratedFDeriv (m := n) (by norm_cast; omega)

/-- For `1 ≤ n`, `HasIteratedDerivAt (n + 1) f x` holds if and only if `f` is differentiable in
a neighborhood of `x` and `HasIteratedDerivAt n (deriv f) x`. (At `n = 0`, `HasIteratedDerivAt 1`
only asserts `DifferentiableAt ℝ f x`, which does not imply differentiability on a neighborhood.) -/
theorem HasIteratedDerivAt.deriv_iff {n : ℕ} {f : ℝ → ℝ} {x : ℝ} (hn : 1 ≤ n) :
    HasIteratedDerivAt (n + 1) f x ↔
      (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) ∧ HasIteratedDerivAt n (_root_.deriv f) x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m generalizing x with
  | zero =>
    simp [hasIteratedDerivAt_succ, iteratedDeriv_one]
  | succ m ih =>
    rw [hasIteratedDerivAt_succ, hasIteratedDerivAt_succ (m + 1) (_root_.deriv f) x,
      ← iteratedDeriv_succ']
    constructor
    · rintro ⟨hev, hdiff⟩
      have hev' : ∀ᶠ y in 𝓝 x,
          (∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z) ∧
            HasIteratedDerivAt (m + 1) (_root_.deriv f) y :=
        hev.mono fun y hy ↦ ih.mp hy
      refine ⟨(hev'.mono fun y hy ↦ hy.1.self_of_nhds),
        ⟨hev'.mono fun y hy ↦ hy.2, hdiff⟩⟩
    · rintro ⟨hfd, hev_df, hdiff⟩
      refine ⟨?_, hdiff⟩
      filter_upwards [eventually_eventually_nhds.mpr hfd, hev_df] with y hyf hydf
      exact ih.mpr ⟨hyf, hydf⟩

/-- Differentiating once lowers the order of `HasIteratedDerivAt` by one (for all `n : ℕ`). -/
theorem HasIteratedDerivAt.deriv {n : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (h : HasIteratedDerivAt (n + 1) f x) : HasIteratedDerivAt n (_root_.deriv f) x := by
  cases n with
  | zero => trivial
  | succ n => exact ((HasIteratedDerivAt.deriv_iff (Nat.succ_pos n)).mp h).2

/-- Lifting `HasIteratedDerivAt n (deriv f) x` together with neighborhood differentiability of `f`
to `HasIteratedDerivAt (n + 1) f x` (for all `n : ℕ`). -/
theorem HasIteratedDerivAt.of_deriv {n : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (h : HasIteratedDerivAt n (_root_.deriv f) x) :
    HasIteratedDerivAt (n + 1) f x := by
  cases n with
  | zero => exact (hasIteratedDerivAt_one f x).mpr hd.self_of_nhds
  | succ n => exact (HasIteratedDerivAt.deriv_iff (Nat.succ_pos n)).mpr ⟨hd, h⟩

/-- If `HasIteratedDerivAt (m + n) f x`, then `iteratedDeriv m f` satisfies
`HasIteratedDerivAt n (iteratedDeriv m f) x`. -/
theorem HasIteratedDerivAt.iteratedDeriv {m n : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (h : HasIteratedDerivAt (m + n) f x) :
    HasIteratedDerivAt n (_root_.iteratedDeriv m f) x := by
  induction m generalizing f with
  | zero => simpa using h
  | succ m ih =>
    rw [iteratedDeriv_succ']
    have h' : HasIteratedDerivAt ((m + n) + 1) f x := by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
    exact ih h'.deriv

private theorem hasIteratedDerivAt_add_and_eq {n : ℕ} {f g : ℝ → ℝ} {x : ℝ}
    (hf : HasIteratedDerivAt n f x) (hg : HasIteratedDerivAt n g x) :
    HasIteratedDerivAt n (fun t ↦ f t + g t) x ∧
      iteratedDeriv n (fun t ↦ f t + g t) x = iteratedDeriv n f x + iteratedDeriv n g x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hev : ∀ᶠ y in 𝓝 x, HasIteratedDerivAt n (fun t ↦ f t + g t) y ∧
        iteratedDeriv n (fun t ↦ f t + g t) y = iteratedDeriv n f y + iteratedDeriv n g y := by
      filter_upwards [hf.1, hg.1] with y hyf hyg
      exact ih hyf hyg
    have heq : iteratedDeriv n (fun t ↦ f t + g t) =ᶠ[𝓝 x]
        fun y ↦ iteratedDeriv n f y + iteratedDeriv n g y :=
      hev.mono fun y hy ↦ hy.2
    refine ⟨⟨hev.mono fun y hy ↦ hy.1, (hf.2.fun_add hg.2).congr_of_eventuallyEq heq⟩, ?_⟩
    rw [iteratedDeriv_succ, heq.deriv_eq, deriv_fun_add hf.2 hg.2,
      ← iteratedDeriv_succ, ← iteratedDeriv_succ]

/-- Sum rule for `HasIteratedDerivAt` (pointwise addition). -/
theorem HasIteratedDerivAt.fun_add {n : ℕ} {f g : ℝ → ℝ} {x : ℝ}
    (hf : HasIteratedDerivAt n f x) (hg : HasIteratedDerivAt n g x) :
    HasIteratedDerivAt n (fun t ↦ f t + g t) x :=
  (hasIteratedDerivAt_add_and_eq hf hg).1

/-- Sum rule for `HasIteratedDerivAt`. -/
theorem HasIteratedDerivAt.add {n : ℕ} {f g : ℝ → ℝ} {x : ℝ}
    (hf : HasIteratedDerivAt n f x) (hg : HasIteratedDerivAt n g x) :
    HasIteratedDerivAt n (f + g) x :=
  hf.fun_add hg

/-- Linearity of `iteratedDeriv` under `HasIteratedDerivAt` (pointwise addition). -/
theorem HasIteratedDerivAt.iteratedDeriv_fun_add {n : ℕ} {f g : ℝ → ℝ} {x : ℝ}
    (hf : HasIteratedDerivAt n f x) (hg : HasIteratedDerivAt n g x) :
    _root_.iteratedDeriv n (fun t ↦ f t + g t) x =
      _root_.iteratedDeriv n f x + _root_.iteratedDeriv n g x :=
  (hasIteratedDerivAt_add_and_eq hf hg).2

/-- Linearity of `iteratedDeriv` under `HasIteratedDerivAt`. -/
theorem HasIteratedDerivAt.iteratedDeriv_add {n : ℕ} {f g : ℝ → ℝ} {x : ℝ}
    (hf : HasIteratedDerivAt n f x) (hg : HasIteratedDerivAt n g x) :
    _root_.iteratedDeriv n (f + g) x =
      _root_.iteratedDeriv n f x + _root_.iteratedDeriv n g x :=
  hf.iteratedDeriv_fun_add hg

/-- Negation rule for `HasIteratedDerivAt` (pointwise negation). -/
theorem HasIteratedDerivAt.fun_neg {n : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : HasIteratedDerivAt n f x) : HasIteratedDerivAt n (fun t ↦ -f t) x := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    refine ⟨hf.1.mono fun y hy ↦ ih hy, ?_⟩
    have heq : _root_.iteratedDeriv n (fun t ↦ -f t) = fun y ↦ -_root_.iteratedDeriv n f y := by
      ext y; exact iteratedDeriv_fun_neg n f y
    rw [heq]
    exact hf.2.fun_neg

/-- Negation rule for `HasIteratedDerivAt`. -/
theorem HasIteratedDerivAt.neg {n : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : HasIteratedDerivAt n f x) : HasIteratedDerivAt n (-f) x :=
  hf.fun_neg

/-- Difference rule for `HasIteratedDerivAt` (pointwise subtraction). -/
theorem HasIteratedDerivAt.fun_sub {n : ℕ} {f g : ℝ → ℝ} {x : ℝ}
    (hf : HasIteratedDerivAt n f x) (hg : HasIteratedDerivAt n g x) :
    HasIteratedDerivAt n (fun t ↦ f t - g t) x := by
  simpa only [sub_eq_add_neg] using hf.fun_add hg.fun_neg

/-- Difference rule for `HasIteratedDerivAt`. -/
theorem HasIteratedDerivAt.sub {n : ℕ} {f g : ℝ → ℝ} {x : ℝ}
    (hf : HasIteratedDerivAt n f x) (hg : HasIteratedDerivAt n g x) :
    HasIteratedDerivAt n (f - g) x :=
  hf.fun_sub hg

/-- Linearity of `iteratedDeriv` under subtraction with `HasIteratedDerivAt`. -/
theorem HasIteratedDerivAt.iteratedDeriv_fun_sub {n : ℕ} {f g : ℝ → ℝ} {x : ℝ}
    (hf : HasIteratedDerivAt n f x) (hg : HasIteratedDerivAt n g x) :
    _root_.iteratedDeriv n (fun t ↦ f t - g t) x =
      _root_.iteratedDeriv n f x - _root_.iteratedDeriv n g x := by
  simp only [sub_eq_add_neg, hf.iteratedDeriv_fun_add hg.fun_neg, iteratedDeriv_fun_neg]

/-- Linearity of `iteratedDeriv` under subtraction with `HasIteratedDerivAt`. -/
theorem HasIteratedDerivAt.iteratedDeriv_sub {n : ℕ} {f g : ℝ → ℝ} {x : ℝ}
    (hf : HasIteratedDerivAt n f x) (hg : HasIteratedDerivAt n g x) :
    _root_.iteratedDeriv n (f - g) x =
      _root_.iteratedDeriv n f x - _root_.iteratedDeriv n g x :=
  hf.iteratedDeriv_fun_sub hg

/-- Constant scalar multiplication rule for `HasIteratedDerivAt`. -/
theorem HasIteratedDerivAt.const_mul {n : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : HasIteratedDerivAt n f x) (c : ℝ) : HasIteratedDerivAt n (fun t ↦ c * f t) x := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    refine ⟨hf.1.mono fun y hy ↦ ih hy, ?_⟩
    have heq : _root_.iteratedDeriv n (fun t ↦ c * f t) =
        fun y ↦ c * _root_.iteratedDeriv n f y := by
      ext y; exact iteratedDeriv_const_mul_field c f
    rw [heq]
    exact hf.2.const_mul c

/-- Constant functions have `HasIteratedDerivAt` of every order. -/
theorem hasIteratedDerivAt_const (n : ℕ) (c x : ℝ) : HasIteratedDerivAt n (fun _ ↦ c) x :=
  ContDiffAt.hasIteratedDerivAt (contDiffAt_const (n := (n : WithTop ℕ∞)))

/-- The identity function has `HasIteratedDerivAt` of every order. -/
theorem hasIteratedDerivAt_id (n : ℕ) (x : ℝ) : HasIteratedDerivAt n id x :=
  ContDiffAt.hasIteratedDerivAt (contDiffAt_id (n := (n : WithTop ℕ∞)))

/-- Natural-number powers `t ↦ t ^ m` have `HasIteratedDerivAt` of every order. -/
theorem hasIteratedDerivAt_pow (n m : ℕ) (x : ℝ) :
    HasIteratedDerivAt n (fun t : ℝ ↦ t ^ m) x :=
  ContDiffAt.hasIteratedDerivAt ((contDiffAt_id (n := (n : WithTop ℕ∞))).pow m)

/-- Finite sums preserve `HasIteratedDerivAt`. -/
theorem HasIteratedDerivAt.fun_sum {ι : Type*} {s : Finset ι} {F : ι → ℝ → ℝ} {n : ℕ} {x : ℝ}
    (hF : ∀ i ∈ s, HasIteratedDerivAt n (F i) x) :
    HasIteratedDerivAt n (fun t ↦ ∑ i ∈ s, F i t) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasIteratedDerivAt_const n 0 x
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self i s)).fun_add
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

/-- `iteratedDeriv` commutes with finite sums under `HasIteratedDerivAt`. -/
theorem HasIteratedDerivAt.iteratedDeriv_fun_sum {ι : Type*} {s : Finset ι} {F : ι → ℝ → ℝ}
    {n : ℕ} {x : ℝ} (hF : ∀ i ∈ s, HasIteratedDerivAt n (F i) x) :
    _root_.iteratedDeriv n (fun t ↦ ∑ i ∈ s, F i t) x =
      ∑ i ∈ s, _root_.iteratedDeriv n (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hiF : HasIteratedDerivAt n (F i) x := hF i (Finset.mem_insert_self i s)
    have hsF : ∀ j ∈ s, HasIteratedDerivAt n (F j) x :=
      fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)
    rw [hiF.iteratedDeriv_fun_add (HasIteratedDerivAt.fun_sum hsF), ih hsF]

private theorem hasIteratedDerivAt_mul_and_leibniz :
    ∀ (n : ℕ) (f g : ℝ → ℝ) (x : ℝ),
      HasIteratedDerivAt n f x → HasIteratedDerivAt n g x →
        HasIteratedDerivAt n (f * g) x ∧
          iteratedDeriv n (f * g) x = ∑ i ∈ Finset.range (n + 1),
            (n.choose i : ℝ) * iteratedDeriv i f x * iteratedDeriv (n - i) g x
  | 0, f, g, x, _, _ => by simp
  | 1, f, g, x, hf, hg => by
    have hfd : DifferentiableAt ℝ f x := hf.differentiableAt (le_refl 1)
    have hgd : DifferentiableAt ℝ g x := hg.differentiableAt (le_refl 1)
    refine ⟨(hasIteratedDerivAt_one (f * g) x).mpr (hfd.mul hgd), ?_⟩
    rw [iteratedDeriv_one, deriv_mul hfd hgd, Finset.sum_range_succ, Finset.sum_range_one]
    simp [iteratedDeriv_one]
    ring
  | n + 2, f, g, x, hf, hg => by
    obtain ⟨hfd, hf'⟩ := (HasIteratedDerivAt.deriv_iff (Nat.le_add_left 1 n)).mp hf
    obtain ⟨hgd, hg'⟩ := (HasIteratedDerivAt.deriv_iff (Nat.le_add_left 1 n)).mp hg
    have hfm : HasIteratedDerivAt (n + 1) f x := hf.of_le (Nat.le_succ (n + 1))
    have hgm : HasIteratedDerivAt (n + 1) g x := hg.of_le (Nat.le_succ (n + 1))
    obtain ⟨ih1, ih1_eq⟩ := hasIteratedDerivAt_mul_and_leibniz (n + 1) (deriv f) g x hf' hgm
    obtain ⟨ih2, ih2_eq⟩ := hasIteratedDerivAt_mul_and_leibniz (n + 1) f (deriv g) x hfm hg'
    have hmul_diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (f * g) y := by
      filter_upwards [hfd, hgd] with y hyf hyg
      exact hyf.mul hyg
    have hderiv_eq : deriv (f * g) =ᶠ[𝓝 x] deriv f * g + f * deriv g := by
      filter_upwards [hfd, hgd] with y hyf hyg
      exact deriv_mul hyf hyg
    refine ⟨HasIteratedDerivAt.of_deriv hmul_diff ((ih1.add ih2).congr_eventuallyEq hderiv_eq.symm),
      ?_⟩
    rw [iteratedDeriv_succ', hderiv_eq.iteratedDeriv_eq (n + 1), ih1.iteratedDeriv_add ih2,
      ih1_eq, ih2_eq]
    have hsum1 : ∑ i ∈ Finset.range (n + 2), ((n + 1).choose i : ℝ) *
        iteratedDeriv i (deriv f) x * iteratedDeriv (n + 1 - i) g x =
        ∑ i ∈ Finset.range (n + 2), ((n + 1).choose i : ℝ) *
          iteratedDeriv (i + 1) f x * iteratedDeriv (n + 1 - i) g x :=
      Finset.sum_congr rfl fun i _ ↦ by rw [← iteratedDeriv_succ']
    have hsum2 : ∑ i ∈ Finset.range (n + 2), ((n + 1).choose i : ℝ) *
        iteratedDeriv i f x * iteratedDeriv (n + 1 - i) (deriv g) x =
        ∑ i ∈ Finset.range (n + 2), ((n + 1).choose i : ℝ) *
          iteratedDeriv i f x * iteratedDeriv (n + 2 - i) g x :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hi' : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [← iteratedDeriv_succ', show n + 1 - i + 1 = n + 2 - i by omega]
    rw [hsum1, hsum2, Finset.sum_range_succ' (fun i ↦ ((n + 2).choose i : ℝ) *
      iteratedDeriv i f x * iteratedDeriv (n + 2 - i) g x) (n + 2)]
    have hrhs : ∑ i ∈ Finset.range (n + 2), ((n + 2).choose (i + 1) : ℝ) *
        iteratedDeriv (i + 1) f x * iteratedDeriv (n + 2 - (i + 1)) g x =
        ∑ i ∈ Finset.range (n + 2), ((n + 1).choose i : ℝ) *
          iteratedDeriv (i + 1) f x * iteratedDeriv (n + 1 - i) g x +
        ∑ i ∈ Finset.range (n + 2), ((n + 1).choose (i + 1) : ℝ) *
          iteratedDeriv (i + 1) f x * iteratedDeriv (n + 1 - i) g x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add, show n + 2 - (i + 1) = n + 1 - i by omega]
      ring
    have htail : ∑ i ∈ Finset.range (n + 2), ((n + 1).choose (i + 1) : ℝ) *
        iteratedDeriv (i + 1) f x * iteratedDeriv (n + 1 - i) g x +
        ((n + 2).choose 0 : ℝ) * iteratedDeriv 0 f x * iteratedDeriv (n + 2 - 0) g x =
        ∑ i ∈ Finset.range (n + 2), ((n + 1).choose i : ℝ) *
          iteratedDeriv i f x * iteratedDeriv (n + 2 - i) g x := by
      rw [Finset.sum_range_succ (fun i ↦ ((n + 1).choose (i + 1) : ℝ) *
        iteratedDeriv (i + 1) f x * iteratedDeriv (n + 1 - i) g x) (n + 1)]
      rw [show (n + 1).choose (n + 1 + 1) = 0 from Nat.choose_eq_zero_of_lt (by omega)]
      simp only [Nat.cast_zero, zero_mul, add_zero, Nat.choose_zero_right, Nat.cast_one,
        one_mul, Nat.sub_zero]
      rw [Finset.sum_range_succ' (fun i ↦ ((n + 1).choose i : ℝ) * iteratedDeriv i f x *
        iteratedDeriv (n + 2 - i) g x) (n + 1)]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
      refine congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [show n + 2 - (i + 1) = n + 1 - i by omega]
    linarith [hrhs, htail]

/-- Product rule for `HasIteratedDerivAt`. -/
theorem HasIteratedDerivAt.mul {n : ℕ} {f g : ℝ → ℝ} {x : ℝ}
    (hf : HasIteratedDerivAt n f x) (hg : HasIteratedDerivAt n g x) :
    HasIteratedDerivAt n (f * g) x :=
  (hasIteratedDerivAt_mul_and_leibniz n f g x hf hg).1

/-- Product rule for `HasIteratedDerivAt` (pointwise product). -/
theorem HasIteratedDerivAt.fun_mul {n : ℕ} {f g : ℝ → ℝ} {x : ℝ}
    (hf : HasIteratedDerivAt n f x) (hg : HasIteratedDerivAt n g x) :
    HasIteratedDerivAt n (fun t ↦ f t * g t) x :=
  hf.mul hg

/-- Exact pointwise Leibniz rule for `iteratedDeriv n (f * g) x` under `HasIteratedDerivAt`,
without assuming `ContDiffAt`. -/
theorem HasIteratedDerivAt.iteratedDeriv_mul {n : ℕ} {f g : ℝ → ℝ} {x : ℝ}
    (hf : HasIteratedDerivAt n f x) (hg : HasIteratedDerivAt n g x) :
    _root_.iteratedDeriv n (f * g) x = ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * _root_.iteratedDeriv i f x * _root_.iteratedDeriv (n - i) g x :=
  (hasIteratedDerivAt_mul_and_leibniz n f g x hf hg).2

/-- Exact pointwise Leibniz rule for `iteratedDeriv n (fun t ↦ f t * g t) x` under
`HasIteratedDerivAt`, without assuming `ContDiffAt`. -/
theorem HasIteratedDerivAt.iteratedDeriv_fun_mul {n : ℕ} {f g : ℝ → ℝ} {x : ℝ}
    (hf : HasIteratedDerivAt n f x) (hg : HasIteratedDerivAt n g x) :
    _root_.iteratedDeriv n (fun t ↦ f t * g t) x = ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * _root_.iteratedDeriv i f x * _root_.iteratedDeriv (n - i) g x :=
  hf.iteratedDeriv_mul hg

/-- Integer powers `t ↦ t ^ m` satisfy `HasIteratedDerivAt` of every order at `x ≠ 0`. -/
theorem hasIteratedDerivAt_zpow (n : ℕ) (m : ℤ) {x : ℝ} (hx : x ≠ 0) :
    HasIteratedDerivAt n (fun t : ℝ ↦ t ^ m) x := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    refine ⟨(isOpen_ne.eventually_mem hx).mono fun y hy ↦ ih hy, ?_⟩
    have heq : iteratedDeriv n (fun t : ℝ ↦ t ^ m) =
        fun t : ℝ ↦ (∏ i ∈ Finset.range n, ((m : ℝ) - i)) * t ^ (m - n) := by
      ext t
      rw [iteratedDeriv_eq_iterate, iter_deriv_zpow]
    rw [heq]
    exact (differentiableAt_zpow.mpr (Or.inl hx)).const_mul _

/-- Composition of `HasIteratedDerivAt` with integer power `· ^ m` when `f x ≠ 0`. -/
theorem HasIteratedDerivAt.zpow {n : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : HasIteratedDerivAt n f x) (hx : f x ≠ 0) (m : ℤ) :
    HasIteratedDerivAt n (fun t ↦ f t ^ m) x := by
  induction n generalizing m with
  | zero => trivial
  | succ n ih =>
    cases n with
    | zero =>
      exact (hasIteratedDerivAt_one _ x).mpr
        ((hf.differentiableAt (le_refl 1)).zpow (Or.inl hx))
    | succ n =>
      obtain ⟨hfd, hf'⟩ := (HasIteratedDerivAt.deriv_iff (Nat.le_add_left 1 n)).mp hf
      have hne : ∀ᶠ y in 𝓝 x, f y ≠ 0 :=
        (hf.continuousAt (by omega)).eventually_ne hx
      have hdiff_pow : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun t ↦ f t ^ m) y := by
        filter_upwards [hfd, hne] with y hyf hyne
        exact hyf.zpow (Or.inl hyne)
      have hderiv_eq :
          _root_.deriv (fun t ↦ f t ^ m) =ᶠ[𝓝 x]
            fun t ↦ (m : ℝ) * (f t ^ (m - 1) * _root_.deriv f t) := by
        filter_upwards [hfd, hne] with y hyf hyne
        have h1 : HasDerivAt (fun t ↦ t ^ m) ((m : ℝ) * f y ^ (m - 1)) (f y) :=
          hasDerivAt_zpow m (f y) (Or.inl hyne)
        exact (h1.comp y hyf.hasDerivAt).deriv.trans (by ring)
      have ih_sub : HasIteratedDerivAt (n + 1) (fun t ↦ f t ^ (m - 1)) x :=
        ih (hf.of_le (Nat.le_succ (n + 1))) (m - 1)
      exact HasIteratedDerivAt.of_deriv hdiff_pow
        (((ih_sub.fun_mul hf').const_mul (m : ℝ)).congr_eventuallyEq hderiv_eq.symm)

/-- Iterated derivative of `t ↦ t ^ m` (`m : ℤ`) at `x ≠ 0` in terms of `descPochhammer`. -/
theorem iteratedDeriv_zpow_of_ne_zero (k : ℕ) (m : ℤ) {x : ℝ} (hx : x ≠ 0) :
    iteratedDeriv k (fun t : ℝ ↦ t ^ m) x =
      (descPochhammer ℝ k).eval (m : ℝ) * x ^ (m - (k : ℤ)) := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    have hev : (deriv fun t : ℝ ↦ t ^ m) =ᶠ[𝓝 x] fun t : ℝ ↦ (m : ℝ) * t ^ (m - 1) :=
      (isOpen_ne.eventually_mem hx).mono fun t ht ↦ (hasDerivAt_zpow m t (Or.inl ht)).deriv
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq k, iteratedDeriv_const_mul_field, ih (m - 1),
      descPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
    push_cast
    rw [sub_sub, add_comm (1 : ℤ) (k : ℤ), mul_assoc]

/-! ### Peano's Taylor theorem -/

private theorem taylor_isLittleO_aux :
    ∀ (n : ℕ) (f : ℝ → ℝ) (x : ℝ),
      1 ≤ n → HasIteratedDerivAt n f x →
        (fun t ↦ f t - taylorWithinEval f n Set.univ x t) =o[𝓝 x] fun t ↦ (t - x) ^ n
  | 0, _, _, hn, _ => absurd hn (by omega)
  | 1, f, x, _, hf => by
    have hfd : DifferentiableAt ℝ f x := hf.differentiableAt (le_refl 1)
    have hlo : (fun t ↦ f t - f x - (t - x) • deriv f x) =o[𝓝 x] fun t ↦ t - x :=
      hfd.hasDerivAt.isLittleO
    simpa [taylor_within_apply, Finset.sum_range_succ, iteratedDeriv_one, smul_eq_mul,
      sub_sub, add_comm, mul_comm] using hlo
  | n + 2, f, x, _, hf => by
    obtain ⟨hfd, hf'⟩ := (HasIteratedDerivAt.deriv_iff (Nat.le_add_left 1 n)).mp hf
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hfd
    have hconv : Convex ℝ (Metric.ball x r) := convex_ball x r
    have hx_mem : x ∈ Metric.ball x r := Metric.mem_ball_self hr
    have hnhds : 𝓝[Metric.ball x r] x = 𝓝 x :=
      nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds x hr)
    have hderiv : ∀ y ∈ Metric.ball x r,
        HasDerivWithinAt (fun t ↦ f t - taylorWithinEval f (n + 2) Set.univ x t)
          (deriv f y - taylorWithinEval (deriv f) (n + 1) Set.univ x y)
          (Metric.ball x r) y := by
      intro y hy
      have h1 : HasDerivWithinAt f (deriv f y) (Metric.ball x r) y :=
        (hball (Metric.mem_ball.mp hy)).hasDerivAt.hasDerivWithinAt
      have h2 : HasDerivWithinAt (taylorWithinEval f (n + 2) Set.univ x)
          (taylorWithinEval (deriv f) (n + 1) Set.univ x y) (Metric.ball x r) y := by
        have h2' := (hasDerivAt_taylorWithinEval_succ (x₀ := x) (x := y)
          (s := Set.univ) f (n + 1)).hasDerivWithinAt (s := Metric.ball x r)
        rwa [derivWithin_univ] at h2'
      exact h1.sub h2
    have hih : (fun y ↦ deriv f y - taylorWithinEval (deriv f) (n + 1) Set.univ x y) =o[
        𝓝[Metric.ball x r] x] fun y ↦ (y - x) ^ (n + 1) := by
      rw [hnhds]
      exact taylor_isLittleO_aux (n + 1) (deriv f) x (Nat.le_add_left 1 n) hf'
    have hres := hconv.isLittleO_pow_succ_real hx_mem hderiv hih
    rw [hnhds] at hres
    simpa [taylorWithinEval_self] using hres

/-- **Peano's Taylor theorem** for `1 ≤ n` under pointwise `HasIteratedDerivAt n f x`. -/
theorem HasIteratedDerivAt.taylor_isLittleO {n : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (h : HasIteratedDerivAt n f x) (hn : 1 ≤ n) :
    (fun t ↦ f t - taylorWithinEval f n Set.univ x t) =o[𝓝 x] fun t ↦ (t - x) ^ n :=
  taylor_isLittleO_aux n f x hn h

/-- **Peano's Taylor theorem** for all `n : ℕ` (including `n = 0`) when `f` is continuous at `x`
and satisfies `HasIteratedDerivAt n f x`. -/
theorem HasIteratedDerivAt.taylor_isLittleO_of_continuousAt {n : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (h : HasIteratedDerivAt n f x) (hc : ContinuousAt f x) :
    (fun t ↦ f t - taylorWithinEval f n Set.univ x t) =o[𝓝 x] fun t ↦ (t - x) ^ n := by
  cases n with
  | zero =>
    simp only [taylor_within_zero_eval, pow_zero, Asymptotics.isLittleO_one_iff]
    rw [tendsto_sub_nhds_zero_iff]
    exact hc
  | succ n =>
    exact h.taylor_isLittleO (Nat.succ_pos n)

/-! ### Differential operators $\mathcal{D}_j^2$ and $\mathcal{D}_j^{2k}$ -/

/-- The second-order differential operator $\mathcal{D}_j^2 = (1 - j) D + e_1 D^2$. -/
noncomputable def diffOp2 (j : ℤ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 - (j : ℝ)) * deriv f x + x * deriv (deriv f) x

/-- Definitional unfolding of `diffOp2`. -/
theorem diffOp2_def (j : ℤ) (f : ℝ → ℝ) (x : ℝ) :
    diffOp2 j f x = (1 - (j : ℝ)) * deriv f x + x * deriv (deriv f) x :=
  rfl

/-- `diffOp2` annihilates constant functions. -/
@[simp]
theorem diffOp2_const (j : ℤ) (c x : ℝ) : diffOp2 j (fun _ ↦ c) x = 0 := by
  simp [diffOp2]

/-- `diffOp2` commutes with scalar multiplication. -/
@[simp]
theorem diffOp2_const_mul (j : ℤ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    diffOp2 j (fun t ↦ c * f t) x = c * diffOp2 j f x := by
  simp only [diffOp2]
  have h1 : deriv (fun t ↦ c * f t) x = c * deriv f x := deriv_const_mul_field c
  have h2 : deriv (deriv fun t ↦ c * f t) x = c * deriv (deriv f) x := by
    have hfun : (deriv fun t ↦ c * f t) = fun t ↦ c * deriv f t := by
      ext t; exact deriv_const_mul_field c
    rw [hfun, deriv_const_mul_field]
  rw [h1, h2]
  ring

/-- `diffOp2` commutes with negation. -/
@[simp]
theorem diffOp2_neg (j : ℤ) (f : ℝ → ℝ) (x : ℝ) : diffOp2 j (-f) x = -diffOp2 j f x := by
  change diffOp2 j (fun t ↦ -f t) x = -diffOp2 j f x
  simpa using diffOp2_const_mul j (-1) f x

/-- `diffOp2 j f x` depends only on the germ of `f` in `𝓝 x`. -/
theorem diffOp2_congr_eventuallyEq {j : ℤ} {f g : ℝ → ℝ} {x : ℝ} (hfg : f =ᶠ[𝓝 x] g) :
    diffOp2 j f x = diffOp2 j g x := by
  simp only [diffOp2]
  rw [hfg.deriv_eq, hfg.deriv.deriv_eq]

/-- Differentiation commutes with `diffOp2` up to shifting `j` to `j - 1` when
`HasIteratedDerivAt 3 f x`. -/
theorem deriv_diffOp2 {j : ℤ} {f : ℝ → ℝ} {x : ℝ} (hf : HasIteratedDerivAt 3 f x) :
    deriv (diffOp2 j f) x = diffOp2 (j - 1) (deriv f) x := by
  have h1 : DifferentiableAt ℝ (deriv f) x := by
    simpa [iteratedDeriv_one] using hf.differentiableAt_iteratedDeriv (m := 1) (by omega)
  have h2 : DifferentiableAt ℝ (deriv (deriv f)) x := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using
      hf.differentiableAt_iteratedDeriv (m := 2) (by omega)
  have hd1 : HasDerivAt (fun t ↦ (1 - (j : ℝ)) * deriv f t)
      ((1 - (j : ℝ)) * deriv (deriv f) x) x :=
    h1.hasDerivAt.const_mul (1 - (j : ℝ))
  have hd2 : HasDerivAt (fun t ↦ t * deriv (deriv f) t)
      (1 * deriv (deriv f) x + x * deriv (deriv (deriv f)) x) x :=
    (hasDerivAt_id x).mul h2.hasDerivAt
  have hd : HasDerivAt (diffOp2 j f)
      ((1 - (j : ℝ)) * deriv (deriv f) x +
        (1 * deriv (deriv f) x + x * deriv (deriv (deriv f)) x)) x :=
    hd1.add hd2
  rw [hd.deriv, diffOp2_def]
  push_cast
  ring

/-- The $2k$-th-order differential operator
$\mathcal{D}_j^{2k} = e_j D^k (e_{k-j} D^k)$ for $k \ge 1$, and $\mathcal{D}_j^0 = \mathrm{id}$. -/
noncomputable def diffOp2Pow (j : ℤ) (k : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if k = 0 then f x
  else x ^ j * iteratedDeriv k (fun t ↦ t ^ ((k : ℤ) - j) * iteratedDeriv k f t) x

/-- Definitional unfolding of `diffOp2Pow`. -/
theorem diffOp2Pow_def (j : ℤ) (k : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    diffOp2Pow j k f x =
      if k = 0 then f x
      else x ^ j * iteratedDeriv k (fun t ↦ t ^ ((k : ℤ) - j) * iteratedDeriv k f t) x :=
  rfl

/-- `diffOp2Pow j 0` is the identity operator. -/
@[simp, grind =]
theorem diffOp2Pow_zero (j : ℤ) (f : ℝ → ℝ) (x : ℝ) : diffOp2Pow j 0 f x = f x := by
  simp [diffOp2Pow]

/-- `diffOp2Pow j 1` coincides with `diffOp2 j` at `x ≠ 0` when `deriv f` is differentiable at
`x`. -/
theorem diffOp2Pow_one {j : ℤ} {f : ℝ → ℝ} {x : ℝ} (hx : x ≠ 0)
    (hf : DifferentiableAt ℝ (deriv f) x) : diffOp2Pow j 1 f x = diffOp2 j f x := by
  simp only [diffOp2Pow, one_ne_zero, ↓reduceIte, iteratedDeriv_one, Nat.cast_one]
  have hz : HasDerivAt (fun t : ℝ ↦ t ^ ((1 : ℤ) - j))
      ((((1 : ℤ) - j : ℤ) : ℝ) * x ^ ((1 : ℤ) - j - 1)) x :=
    hasDerivAt_zpow ((1 : ℤ) - j) x (Or.inl hx)
  have hmul : HasDerivAt (fun t : ℝ ↦ t ^ ((1 : ℤ) - j) * deriv f t)
      ((((1 : ℤ) - j : ℤ) : ℝ) * x ^ ((1 : ℤ) - j - 1) * deriv f x +
        x ^ ((1 : ℤ) - j) * deriv (deriv f) x) x :=
    hz.mul hf.hasDerivAt
  rw [hmul.deriv, diffOp2_def]
  have h1 : x ^ j * x ^ ((1 : ℤ) - j - 1) = 1 := by
    rw [← zpow_add₀ hx]
    simp
  have h2 : x ^ j * x ^ ((1 : ℤ) - j) = x := by
    rw [← zpow_add₀ hx]
    simp
  calc
    x ^ j * ((((1 : ℤ) - j : ℤ) : ℝ) * x ^ ((1 : ℤ) - j - 1) * deriv f x +
        x ^ ((1 : ℤ) - j) * deriv (deriv f) x)
      = (1 - (j : ℝ)) * (x ^ j * x ^ ((1 : ℤ) - j - 1)) * deriv f x +
          (x ^ j * x ^ ((1 : ℤ) - j)) * deriv (deriv f) x := by push_cast; ring
    _ = (1 - (j : ℝ)) * deriv f x + x * deriv (deriv f) x := by rw [h1, h2, mul_one]

/-- `diffOp2Pow j k f x` depends only on the germ of `f` in `𝓝 x`. -/
theorem diffOp2Pow_congr_eventuallyEq {j : ℤ} {k : ℕ} {f g : ℝ → ℝ} {x : ℝ}
    (hfg : f =ᶠ[𝓝 x] g) : diffOp2Pow j k f x = diffOp2Pow j k g x := by
  by_cases hk : k = 0
  · subst hk
    simp only [diffOp2Pow_zero]
    exact hfg.eq_of_nhds
  · simp only [diffOp2Pow, hk, ↓reduceIte]
    congr 1
    refine Filter.EventuallyEq.iteratedDeriv_eq k ?_
    filter_upwards [hfg.iteratedDeriv k] with t ht
    rw [ht]

/-- Leibniz expansion of `diffOp2Pow j k f x` at `x ≠ 0` under `HasIteratedDerivAt (2 * k) f x`. -/
theorem diffOp2Pow_eq_sum {j : ℤ} {k : ℕ} {f : ℝ → ℝ} {x : ℝ} (hx : x ≠ 0)
    (hf : HasIteratedDerivAt (2 * k) f x) :
    diffOp2Pow j k f x =
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * (descPochhammer ℝ (k - i)).eval ((k : ℝ) - j) *
          x ^ i * iteratedDeriv (k + i) f x := by
  by_cases hk : k = 0
  · subst hk
    simp
  · simp only [diffOp2Pow, hk, ↓reduceIte]
    have hpow : HasIteratedDerivAt k (fun t : ℝ ↦ t ^ ((k : ℤ) - j)) x :=
      hasIteratedDerivAt_zpow k ((k : ℤ) - j) hx
    have hfk : HasIteratedDerivAt k (iteratedDeriv k f) x :=
      (hf.of_le (show k + k ≤ 2 * k by omega)).iteratedDeriv
    rw [hpow.iteratedDeriv_fun_mul hfk, Finset.mul_sum]
    rw [← Finset.sum_range_reflect (fun i ↦
      (k.choose i : ℝ) * (descPochhammer ℝ (k - i)).eval ((k : ℝ) - j) *
        x ^ i * iteratedDeriv (k + i) f x) (k + 1)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub : k + 1 - 1 - i = k - i := by omega
    rw [hsub, Nat.choose_symm hik, iteratedDeriv_zpow_of_ne_zero i ((k : ℤ) - j) hx]
    have hderiv_shift :
        iteratedDeriv (k - i) (iteratedDeriv k f) x = iteratedDeriv (k + (k - i)) f x := by
      rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
        ← Function.iterate_add_apply, Nat.add_comm]
    rw [hderiv_shift]
    have hz : x ^ j * x ^ ((k : ℤ) - j - (i : ℤ)) = x ^ (k - i) := by
      rw [← zpow_add₀ hx,
        show j + ((k : ℤ) - j - (i : ℤ)) = ((k - i : ℕ) : ℤ) by omega, zpow_natCast]
    have hdp : descPochhammer ℝ i = descPochhammer ℝ (k - (k - i)) := by
      rw [Nat.sub_sub_self hik]
    calc
      x ^ j * ((k.choose i : ℝ) *
          ((descPochhammer ℝ i).eval (((k : ℤ) - j : ℤ) : ℝ) *
            x ^ ((k : ℤ) - j - (i : ℤ))) *
          iteratedDeriv (k + (k - i)) f x)
        = (k.choose i : ℝ) * (descPochhammer ℝ i).eval ((k : ℝ) - j) *
            (x ^ j * x ^ ((k : ℤ) - j - (i : ℤ))) *
            iteratedDeriv (k + (k - i)) f x := by push_cast; ring
      _ = (k.choose i : ℝ) * (descPochhammer ℝ (k - (k - i))).eval ((k : ℝ) - j) *
            x ^ (k - i) * iteratedDeriv (k + (k - i)) f x := by
        rw [hz, ← hdp]

/-- `diffOp2Pow j k f` inherits `HasIteratedDerivAt m` at `x ≠ 0` from
`HasIteratedDerivAt (2 * k + m) f x`. -/
theorem HasIteratedDerivAt.diffOp2Pow {j : ℤ} {k m : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : HasIteratedDerivAt (2 * k + m) f x) (hx : x ≠ 0) :
    HasIteratedDerivAt m (Papers.arxiv_2407_16474.diffOp2Pow j k f) x := by
  by_cases hm : m = 0
  · subst hm; trivial
  · by_cases hk : k = 0
    · subst hk
      rw [show Papers.arxiv_2407_16474.diffOp2Pow j 0 f = f from
        funext fun _ ↦ diffOp2Pow_zero _ _ _]
      rwa [Nat.mul_zero, Nat.zero_add] at hf
    · have hev : ∀ᶠ t in 𝓝 x, t ≠ 0 ∧ HasIteratedDerivAt (2 * k) f t := by
        have hm1 : 2 * k < 2 * k + m := by omega
        exact (isOpen_ne.eventually_mem hx).and (hf.eventually_of_lt hm1)
      have heq : Papers.arxiv_2407_16474.diffOp2Pow j k f =ᶠ[𝓝 x]
          fun t ↦ ∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) * (descPochhammer ℝ (k - i)).eval ((k : ℝ) - j) *
              t ^ i * _root_.iteratedDeriv (k + i) f t :=
        hev.mono fun t ⟨ht0, htf⟩ ↦ diffOp2Pow_eq_sum ht0 htf
      refine HasIteratedDerivAt.congr_eventuallyEq ?_ heq.symm
      refine HasIteratedDerivAt.fun_sum fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hfi : HasIteratedDerivAt m (_root_.iteratedDeriv (k + i) f) x :=
        (hf.of_le (show (k + i) + m ≤ 2 * k + m by omega)).iteratedDeriv
      have hti : HasIteratedDerivAt m (fun t : ℝ ↦ t ^ i) x := hasIteratedDerivAt_pow m i x
      simpa only [← mul_assoc] using
        ((hti.fun_mul hfi).const_mul ((descPochhammer ℝ (k - i)).eval ((k : ℝ) - j))).const_mul
          (k.choose i : ℝ)

private theorem diffOp2_zpow_mul {j : ℤ} {u : ℝ → ℝ} {x : ℝ} (hx : x ≠ 0)
    (hu : HasIteratedDerivAt 2 u x) :
    diffOp2 j (fun t ↦ t ^ j * u t) x =
      x ^ j * ((1 + (j : ℝ)) * iteratedDeriv 1 u x + x * iteratedDeriv 2 u x) := by
  have hpj : HasIteratedDerivAt 2 (fun t : ℝ ↦ t ^ j) x := hasIteratedDerivAt_zpow 2 j hx
  have hF1 : iteratedDeriv 1 (fun t ↦ t ^ j * u t) x =
      x ^ j * iteratedDeriv 1 u x + (j : ℝ) * x ^ (j - 1) * u x := by
    rw [(hpj.of_le (by omega)).iteratedDeriv_fun_mul (hu.of_le (by omega)),
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [iteratedDeriv_zpow_of_ne_zero _ j hx]
  have hF2 : iteratedDeriv 2 (fun t ↦ t ^ j * u t) x =
      x ^ j * iteratedDeriv 2 u x + 2 * (j : ℝ) * x ^ (j - 1) * iteratedDeriv 1 u x +
        (j : ℝ) * ((j : ℝ) - 1) * x ^ (j - 2) * u x := by
    rw [hpj.iteratedDeriv_fun_mul hu, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, iteratedDeriv_zpow_of_ne_zero 0 j hx,
      iteratedDeriv_zpow_of_ne_zero 1 j hx, iteratedDeriv_zpow_of_ne_zero 2 j hx]
    simp only [descPochhammer_zero, descPochhammer_one, descPochhammer_succ_eval,
      Polynomial.eval_one, Polynomial.eval_X, Nat.cast_zero, Nat.cast_one, sub_zero,
      iteratedDeriv_zero, Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
      Nat.sub_self, Nat.reduceSub, Nat.cast_ofNat]
    ring
  have hz1 : x * x ^ (j - 2) = x ^ (j - 1) := by
    rw [show x * x ^ (j - 2) = x ^ (1 : ℤ) * x ^ (j - 2) by rw [zpow_one],
      ← zpow_add₀ hx, show (1 : ℤ) + (j - 2) = j - 1 by omega]
  have hz2 : x * x ^ (j - 1) = x ^ j := by
    rw [show x * x ^ (j - 1) = x ^ (1 : ℤ) * x ^ (j - 1) by rw [zpow_one],
      ← zpow_add₀ hx, show (1 : ℤ) + (j - 1) = j by omega]
  rw [diffOp2_def, ← iteratedDeriv_one, ← iteratedDeriv_succ (n := 1), hF1, hF2]
  calc
    (1 - (j : ℝ)) * (x ^ j * iteratedDeriv 1 u x + (j : ℝ) * x ^ (j - 1) * u x) +
        x * (x ^ j * iteratedDeriv 2 u x + 2 * (j : ℝ) * x ^ (j - 1) * iteratedDeriv 1 u x +
          (j : ℝ) * ((j : ℝ) - 1) * x ^ (j - 2) * u x)
      = ((1 - (j : ℝ)) * (j : ℝ) * x ^ (j - 1) +
          (j : ℝ) * ((j : ℝ) - 1) * (x * x ^ (j - 2))) * u x +
        ((1 - (j : ℝ)) * x ^ j + 2 * (j : ℝ) * (x * x ^ (j - 1))) * iteratedDeriv 1 u x +
        (x * x ^ j) * iteratedDeriv 2 u x := by ring
    _ = x ^ j * ((1 + (j : ℝ)) * iteratedDeriv 1 u x + x * iteratedDeriv 2 u x) := by
        rw [hz1, hz2]
        ring

private theorem iteratedDeriv_id_mul {k : ℕ} {h : ℝ → ℝ} {x : ℝ}
    (hh : HasIteratedDerivAt (k + 1) h x) :
    iteratedDeriv (k + 1) (fun t ↦ t * h t) x =
      x * iteratedDeriv (k + 1) h x + ((k : ℝ) + 1) * iteratedDeriv k h x := by
  have hid : HasIteratedDerivAt (k + 1) (fun t : ℝ ↦ t) x := hasIteratedDerivAt_id (k + 1) x
  rw [hid.iteratedDeriv_fun_mul hh,
    Finset.sum_range_succ' (fun i ↦ ((k + 1).choose i : ℝ) *
      iteratedDeriv i (fun t : ℝ ↦ t) x * iteratedDeriv (k + 1 - i) h x) (k + 1),
    Finset.sum_range_succ' (fun i ↦ ((k + 1).choose (i + 1) : ℝ) *
      iteratedDeriv (i + 1) (fun t : ℝ ↦ t) x * iteratedDeriv (k + 1 - (i + 1)) h x) k]
  have hzero :
      ∑ i ∈ Finset.range k, ((k + 1).choose (i + 2) : ℝ) *
          iteratedDeriv (i + 2) (fun t : ℝ ↦ t) x * iteratedDeriv (k + 1 - (i + 2)) h x = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [iteratedDeriv_fun_id]
  rw [hzero, zero_add, Nat.zero_add]
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, Nat.cast_add,
    iteratedDeriv_fun_id, one_ne_zero, ↓reduceIte, Nat.sub_zero, Nat.add_sub_cancel,
    one_mul, mul_one]
  ring

/-- One application of `diffOp2 j` to `diffOp2Pow j k f` yields `diffOp2Pow j (k + 1) f` at
`x ≠ 0` under `HasIteratedDerivAt (2 * k + 2) f x`. -/
theorem diffOp2_diffOp2Pow {j : ℤ} {k : ℕ} {f : ℝ → ℝ} {x : ℝ} (hx : x ≠ 0)
    (hf : HasIteratedDerivAt (2 * k + 2) f x) :
    diffOp2 j (diffOp2Pow j k f) x = diffOp2Pow j (k + 1) f x := by
  by_cases hk : k = 0
  · subst hk
    have hfd : DifferentiableAt ℝ (deriv f) x := by
      simpa [iteratedDeriv_one] using hf.differentiableAt_iteratedDeriv (m := 1) (by omega)
    rw [show diffOp2Pow j 0 f = f from funext fun _ ↦ diffOp2Pow_zero _ _ _, diffOp2Pow_one hx hfd]
  · set g : ℝ → ℝ := fun t ↦ t ^ ((k : ℤ) - j) * iteratedDeriv k f t
    set u : ℝ → ℝ := iteratedDeriv k g
    have hg_reg : HasIteratedDerivAt (k + 2) g x :=
      (hasIteratedDerivAt_zpow (k + 2) ((k : ℤ) - j) hx).fun_mul
        (hf.of_le (show k + (k + 2) ≤ 2 * k + 2 by omega)).iteratedDeriv
    have hu_reg : HasIteratedDerivAt 2 u x := by simpa [u] using hg_reg.iteratedDeriv
    have hF_eq : diffOp2Pow j k f =ᶠ[𝓝 x] fun t ↦ t ^ j * u t :=
      Eventually.of_forall fun t ↦ by simp [diffOp2Pow, hk, u, g]
    have hu1 : iteratedDeriv 1 u x = iteratedDeriv (k + 1) g x := by
      dsimp only [u]
      rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
        ← Function.iterate_add_apply, Nat.add_comm]
    have hu2 : iteratedDeriv 2 u x = iteratedDeriv (k + 2) g x := by
      dsimp only [u]
      rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
        ← Function.iterate_add_apply, Nat.add_comm]
    rw [diffOp2_congr_eventuallyEq hF_eq, diffOp2_zpow_mul hx hu_reg, hu1, hu2]
    simp only [diffOp2Pow, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_add,
      Nat.cast_one]
    congr 1
    have hev_fk : ∀ᶠ t in 𝓝 x, t ≠ 0 ∧ DifferentiableAt ℝ (iteratedDeriv k f) t :=
      (isOpen_ne.eventually_mem hx).and
        ((hf.eventually_of_lt (m := k + 2) (by omega)).mono fun t ht ↦
          ht.differentiableAt_iteratedDeriv (by omega))
    have hrel : (fun t ↦ t ^ ((k : ℤ) + 1 - j) * iteratedDeriv (k + 1) f t) =ᶠ[𝓝 x]
        fun t ↦ t * deriv g t - ((k : ℝ) - j) * g t := by
      filter_upwards [hev_fk] with t ⟨ht0, htfk⟩
      have hgd : HasDerivAt g
          ((((k : ℤ) - j : ℤ) : ℝ) * t ^ ((k : ℤ) - j - 1) * iteratedDeriv k f t +
            t ^ ((k : ℤ) - j) * deriv (iteratedDeriv k f) t) t :=
        (hasDerivAt_zpow ((k : ℤ) - j) t (Or.inl ht0)).mul htfk.hasDerivAt
      have htp1 : t * t ^ ((k : ℤ) - j - 1) = t ^ ((k : ℤ) - j) := by
        rw [show t * t ^ ((k : ℤ) - j - 1) = t ^ (1 : ℤ) * t ^ ((k : ℤ) - j - 1) by rw [zpow_one],
          ← zpow_add₀ ht0, show (1 : ℤ) + ((k : ℤ) - j - 1) = (k : ℤ) - j by omega]
      have htp2 : t * t ^ ((k : ℤ) - j) = t ^ ((k : ℤ) + 1 - j) := by
        rw [show t * t ^ ((k : ℤ) - j) = t ^ (1 : ℤ) * t ^ ((k : ℤ) - j) by rw [zpow_one],
          ← zpow_add₀ ht0, show (1 : ℤ) + ((k : ℤ) - j) = (k : ℤ) + 1 - j by omega]
      rw [hgd.deriv, ← iteratedDeriv_succ]
      push_cast
      calc
        t ^ ((k : ℤ) + 1 - j) * iteratedDeriv (k + 1) f t
          = (t * t ^ ((k : ℤ) - j)) * iteratedDeriv (k + 1) f t := by rw [htp2]
        _ = t * (((k : ℝ) - j) * t ^ ((k : ℤ) - j - 1) * iteratedDeriv k f t +
              t ^ ((k : ℤ) - j) * iteratedDeriv (k + 1) f t) -
            ((k : ℝ) - j) * ((t * t ^ ((k : ℤ) - j - 1)) * iteratedDeriv k f t) := by ring
        _ = t * (((k : ℝ) - j) * t ^ ((k : ℤ) - j - 1) * iteratedDeriv k f t +
              t ^ ((k : ℤ) - j) * iteratedDeriv (k + 1) f t) -
            ((k : ℝ) - j) * g t := by rw [htp1]
    have hprod_reg : HasIteratedDerivAt (k + 1) (fun t ↦ t * deriv g t) x :=
      (hasIteratedDerivAt_id (k + 1) x).fun_mul hg_reg.deriv
    have hcg_reg : HasIteratedDerivAt (k + 1) (fun t ↦ ((k : ℝ) - j) * g t) x :=
      (hg_reg.of_le (by omega)).const_mul _
    rw [hrel.iteratedDeriv_eq (k + 1), hprod_reg.iteratedDeriv_fun_sub hcg_reg,
      iteratedDeriv_const_mul_field, iteratedDeriv_id_mul hg_reg.deriv,
      ← iteratedDeriv_succ', ← iteratedDeriv_succ']
    ring

/-- Iteration identity $\mathcal{D}_j^{2k} f(x) = (\mathcal{D}_j^2)^k f(x)$ at `x ≠ 0` under
`HasIteratedDerivAt (2 * k) f x`. -/
theorem diffOp2Pow_eq_iterate {j : ℤ} {k : ℕ} {f : ℝ → ℝ} {x : ℝ} (hx : x ≠ 0)
    (hf : HasIteratedDerivAt (2 * k) f x) :
    diffOp2Pow j k f x = (diffOp2 j)^[k] f x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hev : ∀ᶠ t in 𝓝 x, t ≠ 0 ∧ HasIteratedDerivAt (2 * k) f t :=
      (isOpen_ne.eventually_mem hx).and (hf.eventually_of_lt (by omega))
    have heq : diffOp2Pow j k f =ᶠ[𝓝 x] (diffOp2 j)^[k] f :=
      hev.mono fun t ⟨ht0, htf⟩ ↦ ih ht0 htf
    rw [Function.iterate_succ_apply', ← diffOp2_congr_eventuallyEq heq, diffOp2_diffOp2Pow hx hf]

/-- Differentiation commutes with `diffOp2Pow` up to shifting `j` to `j - 1` at `x ≠ 0` under
`HasIteratedDerivAt (2 * k + 1) f x`. -/
theorem deriv_diffOp2Pow {j : ℤ} {k : ℕ} {f : ℝ → ℝ} {x : ℝ} (hx : x ≠ 0)
    (hf : HasIteratedDerivAt (2 * k + 1) f x) :
    deriv (diffOp2Pow j k f) x = diffOp2Pow (j - 1) k (deriv f) x := by
  induction k generalizing j f x with
  | zero =>
    rw [show diffOp2Pow j 0 f = f from funext fun _ ↦ diffOp2Pow_zero _ _ _,
      diffOp2Pow_zero]
  | succ k ih =>
    have hev2 : ∀ᶠ t in 𝓝 x, t ≠ 0 ∧ HasIteratedDerivAt (2 * k + 2) f t :=
      (isOpen_ne.eventually_mem hx).and (hf.eventually_of_lt (by omega))
    have heq1 : diffOp2Pow j (k + 1) f =ᶠ[𝓝 x] diffOp2 j (diffOp2Pow j k f) :=
      hev2.mono fun t ⟨ht0, htf⟩ ↦ (diffOp2_diffOp2Pow ht0 htf).symm
    rw [heq1.deriv_eq]
    have hreg : HasIteratedDerivAt 3 (diffOp2Pow j k f) x :=
      (hf.of_le (show 2 * k + 3 ≤ 2 * (k + 1) + 1 by omega)).diffOp2Pow hx
    rw [deriv_diffOp2 hreg]
    have hev1 : ∀ᶠ t in 𝓝 x, t ≠ 0 ∧ HasIteratedDerivAt (2 * k + 1) f t :=
      (isOpen_ne.eventually_mem hx).and (hf.eventually_of_lt (by omega))
    have heq2 : deriv (diffOp2Pow j k f) =ᶠ[𝓝 x] diffOp2Pow (j - 1) k (deriv f) :=
      hev1.mono fun t ⟨ht0, htf⟩ ↦ ih ht0 htf
    rw [diffOp2_congr_eventuallyEq heq2]
    exact diffOp2_diffOp2Pow hx hf.deriv

/-- Higher differentiation commutes with `diffOp2Pow` up to shifting `j` to `j - m` at `x ≠ 0`
under `HasIteratedDerivAt (2 * k + m) f x`. -/
theorem iteratedDeriv_diffOp2Pow {j : ℤ} {k m : ℕ} {f : ℝ → ℝ} {x : ℝ} (hx : x ≠ 0)
    (hf : HasIteratedDerivAt (2 * k + m) f x) :
    iteratedDeriv m (diffOp2Pow j k f) x = diffOp2Pow (j - m) k (iteratedDeriv m f) x := by
  induction m generalizing j f x with
  | zero => simp
  | succ m ih =>
    have hev : ∀ᶠ t in 𝓝 x, t ≠ 0 ∧ HasIteratedDerivAt (2 * k + m) f t :=
      (isOpen_ne.eventually_mem hx).and (hf.eventually_of_lt (by omega))
    have heq : iteratedDeriv m (diffOp2Pow j k f) =ᶠ[𝓝 x]
        diffOp2Pow (j - m) k (iteratedDeriv m f) :=
      hev.mono fun t ⟨ht0, htf⟩ ↦ ih ht0 htf
    rw [iteratedDeriv_succ, heq.deriv_eq]
    have hfm : HasIteratedDerivAt (2 * k + 1) (iteratedDeriv m f) x :=
      (hf.of_le (show m + (2 * k + 1) ≤ 2 * k + (m + 1) by omega)).iteratedDeriv
    rw [deriv_diffOp2Pow hx hfm, ← iteratedDeriv_succ]
    congr 1
    push_cast
    ring

/-- Explicit Leibniz expansion of `iteratedDeriv m (diffOp2Pow j k f) x` at `x ≠ 0` under
`HasIteratedDerivAt (2 * k + m) f x`. -/
theorem iteratedDeriv_diffOp2Pow_eq_sum {j : ℤ} {k m : ℕ} {f : ℝ → ℝ} {x : ℝ} (hx : x ≠ 0)
    (hf : HasIteratedDerivAt (2 * k + m) f x) :
    iteratedDeriv m (diffOp2Pow j k f) x =
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * (descPochhammer ℝ (k - i)).eval ((k : ℝ) + m - j) *
          x ^ i * iteratedDeriv (k + m + i) f x := by
  have hfm : HasIteratedDerivAt (2 * k) (iteratedDeriv m f) x :=
    (hf.of_le (show m + 2 * k ≤ 2 * k + m by omega)).iteratedDeriv
  rw [iteratedDeriv_diffOp2Pow hx hf, diffOp2Pow_eq_sum hx hfm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hshift : iteratedDeriv (k + i) (iteratedDeriv m f) x = iteratedDeriv (k + m + i) f x := by
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
      ← Function.iterate_add_apply, show k + i + m = k + m + i by omega]
  rw [hshift]
  push_cast
  ring_nf

/-! ### Monomial identities -/

/-- Action of `diffOp2Pow j k` on integer power monomials `t ↦ t ^ r` at `x ≠ 0`. -/
theorem diffOp2Pow_zpow {j r : ℤ} {k : ℕ} {x : ℝ} (hx : x ≠ 0) :
    diffOp2Pow j k (fun t : ℝ ↦ t ^ r) x =
      (descPochhammer ℝ k).eval (r : ℝ) * (descPochhammer ℝ k).eval ((r : ℝ) - j) *
        x ^ (r - (k : ℤ)) := by
  by_cases hk : k = 0
  · subst hk
    simp
  · simp only [diffOp2Pow, hk, ↓reduceIte]
    have heq : (fun t : ℝ ↦ t ^ ((k : ℤ) - j) * iteratedDeriv k (fun s : ℝ ↦ s ^ r) t) =ᶠ[𝓝 x]
        fun t : ℝ ↦ (descPochhammer ℝ k).eval (r : ℝ) * t ^ (r - j) := by
      filter_upwards [isOpen_ne.eventually_mem hx] with t ht
      rw [iteratedDeriv_zpow_of_ne_zero k r ht]
      have hz : t ^ ((k : ℤ) - j) * t ^ (r - (k : ℤ)) = t ^ (r - j) := by
        rw [← zpow_add₀ ht, show (k : ℤ) - j + (r - (k : ℤ)) = r - j by omega]
      rw [mul_left_comm, hz]
    rw [heq.iteratedDeriv_eq k, iteratedDeriv_const_mul_field,
      iteratedDeriv_zpow_of_ne_zero k (r - j) hx]
    have hz' : x ^ j * x ^ (r - j - (k : ℤ)) = x ^ (r - (k : ℤ)) := by
      rw [← zpow_add₀ hx, show j + (r - j - (k : ℤ)) = r - (k : ℤ) by omega]
    push_cast
    calc
      x ^ j * ((descPochhammer ℝ k).eval (r : ℝ) *
          ((descPochhammer ℝ k).eval ((r : ℝ) - j) * x ^ (r - j - (k : ℤ))))
        = (descPochhammer ℝ k).eval (r : ℝ) * (descPochhammer ℝ k).eval ((r : ℝ) - j) *
            (x ^ j * x ^ (r - j - (k : ℤ))) := by ring
      _ = (descPochhammer ℝ k).eval (r : ℝ) * (descPochhammer ℝ k).eval ((r : ℝ) - j) *
            x ^ (r - (k : ℤ)) := by rw [hz']

/-- Action of `diffOp2Pow j k` on natural-number power monomials `t ↦ t ^ r` at `x ≠ 0`. -/
theorem diffOp2Pow_monomial {j : ℤ} {k r : ℕ} {x : ℝ} (hx : x ≠ 0) :
    diffOp2Pow j k (fun t : ℝ ↦ t ^ r) x =
      (descPochhammer ℝ k).eval (r : ℝ) * (descPochhammer ℝ k).eval ((r : ℝ) - j) *
        x ^ ((r : ℤ) - k) := by
  simpa only [zpow_natCast, Int.cast_natCast] using diffOp2Pow_zpow (j := j) (r := (r : ℤ)) hx

/-- For `1 ≤ k`, `diffOp2Pow j k` annihilates constant functions everywhere. -/
theorem diffOp2Pow_const {j : ℤ} {k : ℕ} (hk : 1 ≤ k) (c x : ℝ) :
    diffOp2Pow j k (fun _ ↦ c) x = 0 := by
  have hk0 : k ≠ 0 := by omega
  simp only [diffOp2Pow, hk0, ↓reduceIte]
  have hfun : (fun t : ℝ ↦ t ^ ((k : ℤ) - j) * iteratedDeriv k (fun _ ↦ c) t) = 0 := by
    ext t
    simp [iteratedDeriv_const, hk0]
  rw [hfun, iteratedDeriv_const_zero, mul_zero]

/-- `diffOp2Pow` commutes with constant scalar multiplication. -/
@[simp]
theorem diffOp2Pow_const_mul (j : ℤ) (k : ℕ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    diffOp2Pow j k (fun t ↦ c * f t) x = c * diffOp2Pow j k f x := by
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [diffOp2Pow, hk, ↓reduceIte]
    have hfun : (fun t : ℝ ↦ t ^ ((k : ℤ) - j) * iteratedDeriv k (fun s ↦ c * f s) t) =
        fun t : ℝ ↦ c * (t ^ ((k : ℤ) - j) * iteratedDeriv k f t) := by
      ext t
      rw [iteratedDeriv_const_mul_field]
      ring
    rw [hfun, iteratedDeriv_const_mul_field]
    ring

/-- `diffOp2Pow` commutes with negation. -/
@[simp]
theorem diffOp2Pow_neg (j : ℤ) (k : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    diffOp2Pow j k (-f) x = -diffOp2Pow j k f x := by
  change diffOp2Pow j k (fun t ↦ -f t) x = -diffOp2Pow j k f x
  simpa using diffOp2Pow_const_mul j k (-1) f x

/-- For `1 ≤ k` and `x ≠ 0`, `diffOp2Pow j k` annihilates `t ↦ t ^ j` (`j : ℤ`). -/
theorem diffOp2Pow_pow_self {j : ℤ} {k : ℕ} {x : ℝ} (hk : 1 ≤ k) (hx : x ≠ 0) :
    diffOp2Pow j k (fun t : ℝ ↦ t ^ j) x = 0 := by
  rw [diffOp2Pow_zpow hx, sub_self, descPochhammer_ne_zero_eval_zero ℝ (by omega)]
  ring

/-- For `1 ≤ k` and `x ≠ 0`, `diffOp2Pow (j : ℤ) k` annihilates `t ↦ t ^ j` (`j : ℕ`). -/
theorem diffOp2Pow_pow_self_nat {j : ℕ} {k : ℕ} {x : ℝ} (hk : 1 ≤ k) (hx : x ≠ 0) :
    diffOp2Pow (j : ℤ) k (fun t : ℝ ↦ t ^ j) x = 0 := by
  simpa only [zpow_natCast] using diffOp2Pow_pow_self (j := (j : ℤ)) hk hx

end Papers.arxiv_2407_16474
