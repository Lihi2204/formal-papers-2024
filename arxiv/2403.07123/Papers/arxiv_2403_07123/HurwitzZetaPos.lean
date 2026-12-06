module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mümün Can, Levent Kargın, Mehmet Cenkci,
   Ayhan Dil, "On certain harmonic zeta functions", arXiv:2403.07123,
   https://arxiv.org/abs/2403.07123. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2403_07123.Defs

import PaperLib.NumberTheory.LSeries.HurwitzIdentities.Multiplication
import PaperLib.NumberTheory.LSeries.HurwitzZetaZero
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Positive-Real Hurwitz Zeta, Stieltjes Constants, and $\Gamma(s)\zeta(s)$ Expansions

This module develops the analytic API for `hurwitzZetaPos`, `hurwitzZetaReg`,
`stieltjesConst`, `laurentCoeffAtOne`, `gammaMulZeta`, `gammaZetaLogDeriv`, and
`invGammaDerivAtOne` defined in `Papers.arxiv-2403.07123.Defs`:

- Shift recurrences, holomorphicity on $\mathbb{C} \setminus \{1\}$ and $\mathbb{C}$,
  Dirichlet series, non-positive integer values via Bernoulli polynomials, and multiplication
  identities for `hurwitzZetaPos` and `hurwitzZetaReg`.
- Shift recurrence for `stieltjesConst`, evaluation $\gamma(0, a) = -\psi(a)$ via dominated
  convergence on the Laplace representation, global Taylor/Laurent series of `hurwitzZetaPos`,
  and general Laurent-coefficient calculus for `laurentCoeffAtOne`.
- Functional-equation consistency, holomorphicity away from $\{1, 0\} \cup \{1 - 2j : j \ge 1\}$,
  vanishing at $-2m$ ($m \ge 1$), and explicit Laurent expansions at $s = 0$, $s = 1 - 2j$, and
  $s = 1$ for `gammaMulZeta` and `gammaZetaLogDeriv`, plus Taylor series for $1/\Gamma(s)$ at
  $s = 1$.

## Source correspondence (`C_H_Zeta.tex`)

- Laurent expansions of $\zeta(s, a)$ and $\psi(s)\zeta(s)$: L173–175, L895–907.
- Multiplication laws and residues/Laurent coefficients of $\zeta_{A(k)}$ via
  $\gamma(0, a) = -\psi(a)$ and $\Gamma(s)\zeta(s)$: Proposition `prop-raabe` (L340),
  L778–801, L819–834, L869–932, L984–1135.
-/

public section

open Complex Real Filter MeasureTheory Finset
open scoped Topology

namespace Papers.arxiv_2403_07123

/-! ### Private Algebraic and Calculus Helpers -/

private lemma isPreconnected_compl_one : IsPreconnected ({(1 : ℂ)}ᶜ : Set ℂ) :=
  (isConnected_compl_singleton_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num) 1).isPreconnected

private lemma coe_add_one_unitAddCircle (a : ℝ) :
    ((a + 1 : ℝ) : UnitAddCircle) = (a : UnitAddCircle) := by
  simp

private lemma mem_Ioc_sub_ceil_pred {a : ℝ} (ha : 0 < a) :
    a - ((⌈a⌉₊ - 1 : ℕ) : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := by
  have hpos : 1 ≤ ⌈a⌉₊ := Nat.ceil_pos.mpr ha
  have hlt : ((⌈a⌉₊ - 1 : ℕ) : ℝ) < a := Nat.lt_ceil.mp (by omega)
  have hle : a ≤ ((⌈a⌉₊ - 1 : ℕ) : ℝ) + 1 := by
    have h1 : a ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil a
    have h2 : (⌈a⌉₊ : ℝ) = ((⌈a⌉₊ - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel hpos).symm
    linarith
  exact ⟨sub_pos.mpr hlt, sub_le_iff_le_add'.mpr hle⟩

private lemma realBernoulliEval_add_one (k : ℕ) (u : ℝ) :
    realBernoulliEval k (u + 1) = realBernoulliEval k u + (k : ℝ) * u ^ (k - 1) := by
  rw [realBernoulliEval_def, realBernoulliEval_def]
  have hcomp := congrArg (Polynomial.map (algebraMap ℚ ℝ)) (Polynomial.bernoulli_comp_one_add_X k)
  rw [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_add, Polynomial.map_one,
    Polynomial.map_X, nsmul_eq_mul, Polynomial.map_mul, Polynomial.map_natCast,
    Polynomial.map_pow, Polynomial.map_X] at hcomp
  simpa [Polynomial.eval_comp, add_comm (1 : ℝ) u] using congrArg (Polynomial.eval u) hcomp

private lemma realBernoulliEval_add_nat (k n : ℕ) (u : ℝ) :
    realBernoulliEval k (u + n) =
      realBernoulliEval k u + (k : ℝ) * ∑ j ∈ Finset.range n, (u + j) ^ (k - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, realBernoulliEval_add_one, ih, Finset.sum_range_succ]
    ring

private lemma realBernoulliEval_eq_complex_map (k : ℕ) (u : ℝ) :
    (realBernoulliEval k u : ℂ) =
      ((Polynomial.bernoulli k).map (algebraMap ℚ ℂ)).eval (u : ℂ) := by
  rw [realBernoulliEval_def, Polynomial.eval_map, Polynomial.eval_map,
    ← Complex.ofRealHom_eq_coe, Polynomial.hom_eval₂, Complex.ofRealHom_eq_coe]
  congr 1

private lemma analyticAt_hasFPowerSeriesAt_ofScalars {f : ℂ → ℂ} {c : ℂ} (hf : AnalyticAt ℂ f c) :
    HasFPowerSeriesAt f
      (FormalMultilinearSeries.ofScalars ℂ
        fun m ↦ iteratedDeriv m f c / (m.factorial : ℂ)) c := by
  obtain ⟨q, r, hq⟩ := hf
  have hq_eq : q =
      FormalMultilinearSeries.ofScalars ℂ fun m ↦ iteratedDeriv m f c / (m.factorial : ℂ) := by
    funext n
    refine ContinuousMultilinearMap.ext fun v ↦ ?_
    have hsmul : q n v = (∏ i : Fin n, v i) • q n (fun _ ↦ (1 : ℂ)) := by
      simp
    have hfac := hq.factorial_smul (1 : ℂ) n
    rw [← iteratedDeriv_eq_iteratedFDeriv] at hfac
    have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hq1 : q n (fun _ ↦ (1 : ℂ)) = iteratedDeriv n f c / (n.factorial : ℂ) := by
      rw [nsmul_eq_mul] at hfac
      exact eq_div_of_mul_eq hfac_ne (by rw [mul_comm]; exact hfac)
    simp only [hsmul, hq1, smul_eq_mul, FormalMultilinearSeries.ofScalars, smul_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn]
    ring
  exact ⟨r, hq_eq ▸ hq⟩

private lemma iteratedDeriv_dslope_self {f : ℂ → ℂ} {c : ℂ} (hf : AnalyticAt ℂ f c) (m : ℕ) :
    iteratedDeriv m (dslope f c) c = iteratedDeriv (m + 1) f c / ((m : ℂ) + 1) := by
  have hd : AnalyticAt ℂ (dslope f c) c := hf.dslope c
  have hrel : (fun z : ℂ ↦ (z - c) * dslope f c z) = fun z : ℂ ↦ f z - f c := by
    ext z; simpa [smul_eq_mul] using sub_smul_dslope f c z
  have h1 : iteratedDeriv (m + 1) (fun z : ℂ ↦ (z - c) * dslope f c z) c =
      iteratedDeriv (m + 1) f c := by
    rw [hrel, iteratedDeriv_fun_sub hf.contDiffAt contDiffAt_const, iteratedDeriv_const]
    simp
  have hshift : iteratedDeriv (m + 1) (fun z : ℂ ↦ (z - c) * dslope f c z) c =
      iteratedDeriv (m + 1) (fun w : ℂ ↦ w * dslope f c (w + c)) 0 := by
    have hs := congrFun (iteratedDeriv_comp_sub_const (m + 1)
      (fun w : ℂ ↦ w * dslope f c (w + c)) c) c
    simpa [sub_add_cancel] using hs
  have hmul : iteratedDeriv (m + 1) (fun w : ℂ ↦ w * dslope f c (w + c)) 0 =
      ((m : ℂ) + 1) * iteratedDeriv m (dslope f c) c := by
    have hdc : ContDiffAt ℂ (m + 1) (fun w : ℂ ↦ dslope f c (w + c)) 0 := by
      have hc : ContDiffAt ℂ (m + 1) (dslope f c) (0 + c) := by simpa using hd.contDiffAt
      exact hc.comp 0 (contDiffAt_id.add contDiffAt_const)
    rw [iteratedDeriv_fun_mul (f := fun w : ℂ ↦ w) contDiffAt_id hdc, Finset.sum_eq_single 1]
    · have hcomp : iteratedDeriv m (fun w : ℂ ↦ dslope f c (w + c)) 0 =
          iteratedDeriv m (dslope f c) c := by
        have := congrFun (iteratedDeriv_comp_add_const m (dslope f c) c) 0
        simpa using this
      simp only [Nat.choose_one_right, iteratedDeriv_fun_id_zero, ↓reduceIte, mul_one,
        Nat.add_sub_cancel, hcomp, Nat.cast_add, Nat.cast_one]
    · intro i _ hi
      simp [iteratedDeriv_fun_id_zero, hi]
    · intro hnot
      have h1_mem : 1 ∈ Finset.range (m + 1 + 1) := Finset.mem_range.mpr (by omega)
      exact absurd h1_mem hnot
  have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  rw [hshift, hmul] at h1
  exact eq_div_of_mul_eq hm1 (by rw [mul_comm]; exact h1)

/-! ### 1. Positive-Real Hurwitz Zeta `hurwitzZetaPos` and Regularization `hurwitzZetaReg` -/

/-- One-step shift relation $\zeta(s, a + 1) = \zeta(s, a) - a^{-s}$ for $a > 0$ and all
$s \in \mathbb{C}$. -/
theorem hurwitzZetaPos_add_one {a : ℝ} (ha : 0 < a) (s : ℂ) :
    hurwitzZetaPos (a + 1) s = hurwitzZetaPos a s - (a : ℂ) ^ (-s) := by
  have hpos : 1 ≤ ⌈a⌉₊ := Nat.ceil_pos.mpr ha
  have hceil : ⌈a + 1⌉₊ - 1 = (⌈a⌉₊ - 1) + 1 := by rw [Nat.ceil_add_one ha.le]; omega
  rw [hurwitzZetaPos_def, hurwitzZetaPos_def, coe_add_one_unitAddCircle, hceil,
    Finset.sum_range_succ']
  have hcongr : ∑ k ∈ Finset.range (⌈a⌉₊ - 1),
        (((a + 1 - ((k + 1 : ℕ) : ℝ) - 1 : ℝ) : ℂ)) ^ (-s) =
      ∑ k ∈ Finset.range (⌈a⌉₊ - 1), (((a - (k : ℝ) - 1 : ℝ) : ℂ)) ^ (-s) :=
    Finset.sum_congr rfl fun k _ ↦ by congr 2; push_cast; ring
  rw [hcongr, show (((a + 1 - ((0 : ℕ) : ℝ) - 1 : ℝ) : ℂ)) ^ (-s) = (a : ℂ) ^ (-s) by
    congr 2; simp]
  ring

/-- Natural-number shift relation $\zeta(s, a + n) = \zeta(s, a) - \sum_{k=0}^{n-1} (a + k)^{-s}$
for $a > 0$, $n \in \mathbb{N}$, and all $s \in \mathbb{C}$. -/
theorem hurwitzZetaPos_add_nat {a : ℝ} (ha : 0 < a) (n : ℕ) (s : ℂ) :
    hurwitzZetaPos (a + n) s =
      hurwitzZetaPos a s - ∑ k ∈ Finset.range n, ((a : ℂ) + k) ^ (-s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have han : 0 < a + n := by positivity
    rw [Nat.cast_succ, ← add_assoc, hurwitzZetaPos_add_one han s, ih, Finset.sum_range_succ]
    push_cast; ring

/-- One-step shift relation for the regularized Hurwitz zeta function:
$\zeta_{\mathrm{reg}}(s, a + 1) = \zeta_{\mathrm{reg}}(s, a) - a^{-s}$ for all $s \in \mathbb{C}$.
-/
theorem hurwitzZetaReg_add_one {a : ℝ} (ha : 0 < a) (s : ℂ) :
    hurwitzZetaReg (a + 1) s = hurwitzZetaReg a s - (a : ℂ) ^ (-s) := by
  have hpos : 1 ≤ ⌈a⌉₊ := Nat.ceil_pos.mpr ha
  have hceil : ⌈a + 1⌉₊ - 1 = (⌈a⌉₊ - 1) + 1 := by rw [Nat.ceil_add_one ha.le]; omega
  rw [hurwitzZetaReg_def, hurwitzZetaReg_def, coe_add_one_unitAddCircle, hceil,
    Finset.sum_range_succ']
  have hcongr : ∑ k ∈ Finset.range (⌈a⌉₊ - 1),
        (((a + 1 - ((k + 1 : ℕ) : ℝ) - 1 : ℝ) : ℂ)) ^ (-s) =
      ∑ k ∈ Finset.range (⌈a⌉₊ - 1), (((a - (k : ℝ) - 1 : ℝ) : ℂ)) ^ (-s) :=
    Finset.sum_congr rfl fun k _ ↦ by congr 2; push_cast; ring
  rw [hcongr, show (((a + 1 - ((0 : ℕ) : ℝ) - 1 : ℝ) : ℂ)) ^ (-s) = (a : ℂ) ^ (-s) by
    congr 2; simp]
  ring

/-- Natural-number shift relation for the regularized Hurwitz zeta function:
$\zeta_{\mathrm{reg}}(s, a + n) = \zeta_{\mathrm{reg}}(s, a) - \sum_{k=0}^{n-1} (a + k)^{-s}$
for all $s \in \mathbb{C}$. -/
theorem hurwitzZetaReg_add_nat {a : ℝ} (ha : 0 < a) (n : ℕ) (s : ℂ) :
    hurwitzZetaReg (a + n) s =
      hurwitzZetaReg a s - ∑ k ∈ Finset.range n, ((a : ℂ) + k) ^ (-s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have han : 0 < a + n := by positivity
    rw [Nat.cast_succ, ← add_assoc, hurwitzZetaReg_add_one han s, ih, Finset.sum_range_succ]
    push_cast; ring

/-- For $a > 0$, `hurwitzZetaPos a` is complex differentiable at every $s \neq 1$. -/
@[fun_prop]
theorem differentiableAt_hurwitzZetaPos {a : ℝ} (_ha : 0 < a) {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (hurwitzZetaPos a) s := by
  have hsum : DifferentiableAt ℂ (fun z : ℂ ↦
      ∑ k ∈ Finset.range (⌈a⌉₊ - 1), (((a - (k : ℝ) - 1 : ℝ) : ℂ)) ^ (-z)) s := by
    refine DifferentiableAt.fun_sum fun k hk ↦ ?_
    have hk1_lt : ((k + 1 : ℕ) : ℝ) < a :=
      Nat.lt_ceil.mp (by have := Finset.mem_range.mp hk; omega)
    have hpos : 0 < a - (k : ℝ) - 1 := by push_cast at hk1_lt; linarith
    exact differentiable_id.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hpos.ne')) s
  rw [show hurwitzZetaPos a = fun z : ℂ ↦ HurwitzZeta.hurwitzZeta (a : UnitAddCircle) z -
      ∑ k ∈ Finset.range (⌈a⌉₊ - 1), (((a - (k : ℝ) - 1 : ℝ) : ℂ)) ^ (-z) from
    funext (hurwitzZetaPos_def a)]
  exact (HurwitzZeta.differentiableAt_hurwitzZeta (a : UnitAddCircle) hs).sub hsum

/-- For $a > 0$, `hurwitzZetaPos a` is complex analytic on $\mathbb{C} \setminus \{1\}$. -/
theorem analyticOnNhd_hurwitzZetaPos {a : ℝ} (ha : 0 < a) :
    AnalyticOnNhd ℂ (hurwitzZetaPos a) {1}ᶜ :=
  DifferentiableOn.analyticOnNhd
    (fun _ hs ↦ (differentiableAt_hurwitzZetaPos ha hs).differentiableWithinAt)
    isOpen_compl_singleton

/-- For $a > 0$, the regularized Hurwitz zeta function `hurwitzZetaReg a` is entire. -/
@[fun_prop]
theorem differentiable_hurwitzZetaReg {a : ℝ} (_ha : 0 < a) :
    Differentiable ℂ (hurwitzZetaReg a) := by
  have heq : hurwitzZetaReg a = fun s : ℂ ↦
      (HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s - HurwitzZeta.hurwitzZeta 0 s) -
        (∑ k ∈ Finset.range (⌈a⌉₊ - 1), (((a - (k : ℝ) - 1 : ℝ) : ℂ)) ^ (-s)) +
        riemannZeta₀ s := by
    ext s; rw [hurwitzZetaReg_def, HurwitzZeta.hurwitzZeta_zero]
  rw [heq]
  refine ((HurwitzZeta.differentiable_hurwitzZeta_sub_hurwitzZeta (a : UnitAddCircle) 0).sub
    fun s ↦ DifferentiableAt.fun_sum fun k hk ↦ ?_).add differentiable_riemannZeta₀
  have hk1_lt : ((k + 1 : ℕ) : ℝ) < a := Nat.lt_ceil.mp (by have := Finset.mem_range.mp hk; omega)
  have hpos : 0 < a - (k : ℝ) - 1 := by push_cast at hk1_lt; linarith
  exact differentiable_id.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hpos.ne')) s

/-- For $a > 0$, `hurwitzZetaReg a` is complex analytic on all of $\mathbb{C}$. -/
theorem analyticOnNhd_hurwitzZetaReg {a : ℝ} (ha : 0 < a) :
    AnalyticOnNhd ℂ (hurwitzZetaReg a) Set.univ :=
  analyticOnNhd_univ_iff_differentiable.mpr (differentiable_hurwitzZetaReg ha)

/-- Dirichlet series representation of `hurwitzZetaPos a s` for $a > 0$ and $\mathrm{Re}(s) > 1$
written with $(n + a)^{-s}$. -/
theorem hasSum_hurwitzZetaPos {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ ((n : ℂ) + a) ^ (-s)) (hurwitzZetaPos a s) := by
  set m : ℕ := ⌈a⌉₊ - 1
  set b : ℝ := a - (m : ℝ)
  have hb_mem : b ∈ Set.Ioc (0 : ℝ) 1 := mem_Ioc_sub_ceil_pred ha
  have hab : a = b + (m : ℝ) := by simp [b]
  have hbase := (HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ⟨hb_mem.1.le, hb_mem.2⟩ hs).congr_fun
    fun n ↦ by rw [one_div, ← Complex.cpow_neg]
  rw [← hurwitzZetaPos_eq_of_mem_Ioc hb_mem s] at hbase
  have hshift := (hasSum_nat_add_iff' m).mpr hbase
  have hcongr_lhs : (fun n : ℕ ↦ (((n + m : ℕ) : ℂ) + (b : ℂ)) ^ (-s)) =
      fun n : ℕ ↦ ((n : ℂ) + (a : ℂ)) ^ (-s) := by
    ext n; congr 1; rw [hab]; push_cast; ring
  have hcongr_rhs : ∑ k ∈ Finset.range m, ((k : ℂ) + (b : ℂ)) ^ (-s) =
      ∑ k ∈ Finset.range m, ((b : ℂ) + k) ^ (-s) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [add_comm]
  rw [hcongr_lhs, hcongr_rhs] at hshift
  have hrel := hurwitzZetaPos_add_nat hb_mem.1 m s
  rw [← hab] at hrel
  rwa [hrel]

/-- Dirichlet series representation of `hurwitzZetaPos a s` for $a > 0$ and $\mathrm{Re}(s) > 1$
written with $1 / (n + a)^s$. -/
theorem hasSum_one_div_hurwitzZetaPos {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℂ) + a) ^ s) (hurwitzZetaPos a s) :=
  (hasSum_hurwitzZetaPos ha hs).congr_fun fun n ↦ by rw [Complex.cpow_neg, one_div]

/-- Special value at zero: $\zeta(0, a) = \frac{1}{2} - a$ for all $a > 0$. -/
theorem hurwitzZetaPos_zero {a : ℝ} (ha : 0 < a) :
    hurwitzZetaPos a 0 = 1 / 2 - (a : ℂ) := by
  set n : ℕ := ⌈a⌉₊ - 1
  set b : ℝ := a - (n : ℝ)
  have hb : b ∈ Set.Ioc (0 : ℝ) 1 := mem_Ioc_sub_ceil_pred ha
  rw [show a = b + (n : ℝ) by simp [b], hurwitzZetaPos_add_nat hb.1 n 0,
    hurwitzZetaPos_eq_of_mem_Ioc hb 0, HurwitzZeta.hurwitzZeta_zero_eq hb]
  simp only [neg_zero, Complex.cpow_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, Complex.ofReal_add, Complex.ofReal_natCast]
  ring

/-- Special values at non-positive integers: for $a > 0$ and $m \in \mathbb{N}$,
$\zeta(-m, a) = -\frac{B_{m+1}(a)}{m + 1}$. -/
theorem hurwitzZetaPos_neg_nat {a : ℝ} (ha : 0 < a) (m : ℕ) :
    hurwitzZetaPos a (-(m : ℂ)) = -(1 : ℂ) / (m + 1) * (realBernoulliEval (m + 1) a : ℂ) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp only [CharP.cast_eq_zero, neg_zero, zero_add]
    rw [hurwitzZetaPos_zero ha, realBernoulliEval_def, Polynomial.bernoulli_one,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, map_inv₀, map_ofNat]
    push_cast; ring
  · set n : ℕ := ⌈a⌉₊ - 1
    set b : ℝ := a - (n : ℝ)
    have hb : b ∈ Set.Ioc (0 : ℝ) 1 := mem_Ioc_sub_ceil_pred ha
    rw [show a = b + (n : ℝ) by simp [b], hurwitzZetaPos_add_nat hb.1 n (-(m : ℂ)),
      hurwitzZetaPos_eq_of_mem_Ioc hb (-(m : ℂ)),
      HurwitzZeta.hurwitzZeta_neg_nat hm ⟨hb.1.le, hb.2⟩,
      ← realBernoulliEval_eq_complex_map, realBernoulliEval_add_nat]
    have hpow : ∑ k ∈ Finset.range n, ((b : ℂ) + k) ^ (-(-(m : ℂ))) =
        ∑ k ∈ Finset.range n, ((b : ℂ) + k) ^ m :=
      Finset.sum_congr rfl fun k _ ↦ by rw [neg_neg, Complex.cpow_natCast]
    have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    rw [hpow, Nat.add_sub_cancel]
    push_cast; field_simp [hm1]; ring

/-- Half-shift specialization: $\zeta(s, 1/2) = (2^s - 1)\zeta(s)$ for all $s \neq 1$. -/
theorem hurwitzZetaPos_half {s : ℂ} (hs : s ≠ 1) :
    hurwitzZetaPos (1 / 2) s = ((2 : ℂ) ^ s - 1) * riemannZeta s := by
  rw [hurwitzZetaPos_eq_of_mem_Ioc ⟨by norm_num, by norm_num⟩, HurwitzZeta.hurwitzZeta_half hs]

/-- Distribution identity: $\sum_{a=1}^k \zeta(s, a / k) = k^s \zeta(s)$ for $k \ge 1$ and
$s \neq 1$. -/
theorem hurwitzZetaPos_sum_nat_div {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : s ≠ 1) :
    ∑ a ∈ Finset.Icc 1 k, hurwitzZetaPos ((a : ℝ) / k) s = (k : ℂ) ^ s * riemannZeta s := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hcongr : ∑ a ∈ Finset.Icc 1 k, hurwitzZetaPos ((a : ℝ) / k) s =
      ∑ a ∈ Finset.Icc 1 k, HurwitzZeta.hurwitzZeta (((a : ℝ) / k : ℝ) : UnitAddCircle) s := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mem_Icc] at ha
    exact hurwitzZetaPos_eq_of_mem_Ioc
      ⟨div_pos (by exact_mod_cast ha.1) hk_pos,
        (div_le_one hk_pos).mpr (by exact_mod_cast ha.2)⟩ s
  rw [hcongr]
  exact HurwitzZeta.hurwitzZeta_sum_Icc_div_nat hk hs

/-- Duplication identity for `hurwitzZetaPos`: for all $x > 0$ and $s \neq 1$,
$\zeta(s, x) + \zeta(s, x + 1/2) = 2^s \zeta(s, 2 x)$. -/
theorem hurwitzZetaPos_add_half {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : s ≠ 1) :
    hurwitzZetaPos x s + hurwitzZetaPos (x + 1 / 2) s =
      (2 : ℂ) ^ s * hurwitzZetaPos (2 * x) s := by
  have hx12 : 0 < x + 1 / 2 := by positivity
  have hx2 : 0 < 2 * x := by positivity
  have hre : ∀ z : ℂ, 1 < z.re →
      hurwitzZetaPos x z + hurwitzZetaPos (x + 1 / 2) z =
        (2 : ℂ) ^ z * hurwitzZetaPos (2 * x) z := by
    intro z hz
    have h2z := (hasSum_hurwitzZetaPos hx2 hz).mul_left ((2 : ℂ) ^ z)
    have heven := (hasSum_hurwitzZetaPos hx hz).congr_fun
      (g := fun j : ℕ ↦ (2 : ℂ) ^ z * (((2 * j : ℕ) : ℂ) + ((2 * x : ℝ) : ℂ)) ^ (-z))
      fun j ↦ by
        have hy : 0 ≤ (j : ℝ) + x := by positivity
        have heq : (((2 * j : ℕ) : ℂ) + ((2 * x : ℝ) : ℂ)) =
            (((2 : ℝ) * ((j : ℝ) + x) : ℝ) : ℂ) := by push_cast; ring
        rw [heq, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by norm_num) hy (-z),
          Complex.ofReal_ofNat, ← mul_assoc, ← Complex.cpow_add _ _ two_ne_zero, add_neg_cancel,
          Complex.cpow_zero, one_mul]
        push_cast; rfl
    have hodd := (hasSum_hurwitzZetaPos hx12 hz).congr_fun
      (g := fun j : ℕ ↦ (2 : ℂ) ^ z * (((2 * j + 1 : ℕ) : ℂ) + ((2 * x : ℝ) : ℂ)) ^ (-z))
      fun j ↦ by
        have hy : 0 ≤ (j : ℝ) + (x + 1 / 2) := by positivity
        have heq : (((2 * j + 1 : ℕ) : ℂ) + ((2 * x : ℝ) : ℂ)) =
            (((2 : ℝ) * ((j : ℝ) + (x + 1 / 2)) : ℝ) : ℂ) := by push_cast; ring
        rw [heq, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by norm_num) hy (-z),
          Complex.ofReal_ofNat, ← mul_assoc, ← Complex.cpow_add _ _ two_ne_zero, add_neg_cancel,
          Complex.cpow_zero, one_mul]
        push_cast; rfl
    exact (heven.even_add_odd hodd).unique h2z
  have hLHS : AnalyticOnNhd ℂ (fun z : ℂ ↦ hurwitzZetaPos x z + hurwitzZetaPos (x + 1 / 2) z)
      {1}ᶜ := (analyticOnNhd_hurwitzZetaPos hx).add (analyticOnNhd_hurwitzZetaPos hx12)
  have hRHS : AnalyticOnNhd ℂ (fun z : ℂ ↦ (2 : ℂ) ^ z * hurwitzZetaPos (2 * x) z) {1}ᶜ := by
    have hpow : AnalyticOnNhd ℂ (fun z : ℂ ↦ (2 : ℂ) ^ z) {1}ᶜ :=
      DifferentiableOn.analyticOnNhd
        (fun z _ ↦ (differentiable_id.const_cpow (Or.inl two_ne_zero) z).differentiableWithinAt)
        isOpen_compl_singleton
    exact hpow.mul (analyticOnNhd_hurwitzZetaPos hx2)
  have hev : (fun z : ℂ ↦ hurwitzZetaPos x z + hurwitzZetaPos (x + 1 / 2) z) =ᶠ[𝓝 (2 : ℂ)]
      (fun z : ℂ ↦ (2 : ℂ) ^ z * hurwitzZetaPos (2 * x) z) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simp : (1 : ℝ) < (2 : ℂ).re)] with z hz
    exact hre z hz
  exact hLHS.eqOn_of_preconnected_of_eventuallyEq hRHS isPreconnected_compl_one
    (by norm_num : (2 : ℂ) ∈ ({(1 : ℂ)}ᶜ : Set ℂ)) hev hs

/-! ### 2. Generalized Stieltjes Constants and General Laurent Expansions at $s = 1$ -/

/-- Shift recurrence for generalized Stieltjes constants: for $a > 0$ and $m \in \mathbb{N}$,
$\gamma(m, a + 1) = \gamma(m, a) - \frac{\log^m a}{a}$. -/
theorem stieltjesConst_add_one {m : ℕ} {a : ℝ} (ha : 0 < a) :
    stieltjesConst m (a + 1) = stieltjesConst m a - ((Real.log a) ^ m / a : ℝ) := by
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hfun : hurwitzZetaReg (a + 1) =
      fun s : ℂ ↦ hurwitzZetaReg a s - Complex.exp (-Complex.log (a : ℂ) * s) := by
    ext s; rw [hurwitzZetaReg_add_one ha s, Complex.cpow_def_of_ne_zero ha_ne]; ring_nf
  have hdiff_pow : ContDiffAt ℂ m (fun s : ℂ ↦ Complex.exp (-Complex.log (a : ℂ) * s)) 1 :=
    (Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt
  have hdiff_reg : ContDiffAt ℂ m (hurwitzZetaReg a) 1 :=
    (analyticOnNhd_hurwitzZetaReg ha (1 : ℂ) (Set.mem_univ _)).contDiffAt
  rw [stieltjesConst_def, stieltjesConst_def, hfun, iteratedDeriv_fun_sub hdiff_reg hdiff_pow,
    congrFun (iteratedDeriv_cexp_const_mul m (-Complex.log (a : ℂ))) 1, mul_one, Complex.exp_neg,
    Complex.exp_log ha_ne, neg_eq_neg_one_mul (Complex.log (a : ℂ)), mul_pow,
    ← Complex.ofReal_log ha.le]
  have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc (-1 : ℂ) ^ m *
        (iteratedDeriv m (hurwitzZetaReg a) 1 -
          (-1 : ℂ) ^ m * (Real.log a : ℂ) ^ m * (a : ℂ)⁻¹)
      = (-1 : ℂ) ^ m * iteratedDeriv m (hurwitzZetaReg a) 1 -
          ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * ((Real.log a : ℂ) ^ m * (a : ℂ)⁻¹) := by ring
    _ = (-1 : ℂ) ^ m * iteratedDeriv m (hurwitzZetaReg a) 1 - ((Real.log a) ^ m / a : ℝ) := by
          rw [hsign, one_mul, ← div_eq_mul_inv]; push_cast; rfl

private lemma hasSum_geometric_exp_neg_real {t : ℝ} (ht : 0 < t) :
    HasSum (fun k : ℕ ↦ Real.exp (-(k : ℝ) * t)) ((1 - Real.exp (-t))⁻¹) := by
  have hlt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  refine (hasSum_geometric_of_lt_one (Real.exp_pos (-t)).le hlt).congr_fun fun k ↦ ?_
  rw [← Real.exp_nat_mul]; ring_nf

private lemma ofReal_nat_add_cpow_neg {b s : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    ((n : ℂ) + (b : ℂ)) ^ (-(s : ℂ)) = ((((n : ℝ) + b) ^ (-s) : ℝ) : ℂ) := by
  have hpos : 0 ≤ (n : ℝ) + b := by linarith
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, ← Complex.ofReal_neg,
    ← Complex.ofReal_cpow hpos]

private lemma hurwitzZetaPos_sub_riemannZeta_ofReal {a s : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    (hs : 1 < s) :
    hurwitzZetaPos a (s : ℂ) - riemannZeta (s : ℂ) =
      (((Real.Gamma s)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ),
          t ^ (s - 1) * (Real.exp (-a * t) - Real.exp (-t)) / (1 - Real.exp (-t)) : ℝ) : ℂ) := by
  have hsC : 1 < (s : ℂ).re := by simpa using hs
  have hs0 : 0 < s := by linarith
  have hzeta_sum : HasSum (fun n : ℕ ↦ ((n : ℝ) + a) ^ (-s)) (hurwitzZetaPos a (s : ℂ)).re :=
    (Complex.hasSum_re (hasSum_hurwitzZetaPos ha.1 hsC)).congr_fun fun n ↦ by
      rw [ofReal_nat_add_cpow_neg ha.1.le n, Complex.ofReal_re]
  have hriem_sum : HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-s)) (riemannZeta (s : ℂ)).re := by
    have hc := Complex.hasSum_re (hasSum_hurwitzZetaPos zero_lt_one hsC)
    rw [hurwitzZetaPos_one] at hc
    exact hc.congr_fun fun n ↦ by
      simpa using congrArg Complex.re (ofReal_nat_add_cpow_neg zero_le_one n).symm
  have hdiff_sum : HasSum (fun n : ℕ ↦ ((n : ℝ) + a) ^ (-s) - ((n : ℝ) + 1) ^ (-s))
      ((hurwitzZetaPos a (s : ℂ)).re - (riemannZeta (s : ℂ)).re) :=
    hzeta_sum.sub hriem_sum
  have hint_pos :
      (∫ t in Set.Ioi (0 : ℝ),
          t ^ (s - 1) * (Real.exp (-a * t) - Real.exp (-t)) / (1 - Real.exp (-t))) =
        Real.Gamma s * ((hurwitzZetaPos a (s : ℂ)).re - (riemannZeta (s : ℂ)).re) := by
    let g : ℕ → ℝ → ℝ := fun n t ↦
      t ^ (s - 1) * (Real.exp (-((n + a) * t)) - Real.exp (-((n + 1) * t)))
    have hg_nn (n : ℕ) {t : ℝ} (ht : 0 < t) : 0 ≤ g n t :=
      mul_nonneg (Real.rpow_nonneg ht.le _)
        (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [ha.2])))
    have hpoint (t : ℝ) (ht : t ∈ Set.Ioi (0 : ℝ)) :
        ENNReal.ofReal (t ^ (s - 1) * (Real.exp (-a * t) - Real.exp (-t)) /
          (1 - Real.exp (-t))) = ∑' n : ℕ, ENNReal.ofReal (g n t) := by
      have hsum : HasSum (fun n : ℕ ↦ g n t)
          (t ^ (s - 1) * (Real.exp (-a * t) - Real.exp (-t)) / (1 - Real.exp (-t))) := by
        have hg := (hasSum_geometric_exp_neg_real ht).mul_left
          (t ^ (s - 1) * (Real.exp (-a * t) - Real.exp (-t)))
        rw [← div_eq_mul_inv] at hg
        refine hg.congr_fun fun n ↦ ?_
        dsimp only [g]
        rw [mul_assoc, sub_mul, mul_sub, ← Real.exp_add, ← Real.exp_add,
          show -(((n : ℝ) + a) * t) = -a * t + -(n : ℝ) * t by ring,
          show -(((n : ℝ) + 1) * t) = -t + -(n : ℝ) * t by ring]; ring
      rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hg_nn n ht) hsum.summable]
    have hterm (n : ℕ) : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g n t) =
        ENNReal.ofReal (Real.Gamma s * (((n : ℝ) + a) ^ (-s) - ((n : ℝ) + 1) ^ (-s))) := by
      have hna : 0 < (n : ℝ) + a := by linarith [ha.1]
      have hn1 : 0 < (n : ℝ) + 1 := by positivity
      have hint1 := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hs0 hna
      have hint2 := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hs0 hn1
      have hint_g : IntegrableOn (g n) (Set.Ioi 0) :=
        (hint1.sub hint2).congr_fun (fun t _ ↦ by dsimp [g]; ring) measurableSet_Ioi
      have hval1 : ∫ t in Set.Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-(((n : ℝ) + a) * t)) =
          Real.Gamma s * ((n : ℝ) + a) ^ (-s) := by
        rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hs0 hna, one_div, Real.inv_rpow hna.le,
          ← Real.rpow_neg hna.le, mul_comm]
      have hval2 : ∫ t in Set.Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-(((n : ℝ) + 1) * t)) =
          Real.Gamma s * ((n : ℝ) + 1) ^ (-s) := by
        rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hs0 hn1, one_div, Real.inv_rpow hn1.le,
          ← Real.rpow_neg hn1.le, mul_comm]
      have hval_g : ∫ t in Set.Ioi (0 : ℝ), g n t =
          Real.Gamma s * (((n : ℝ) + a) ^ (-s) - ((n : ℝ) + 1) ^ (-s)) := by
        have hcongr : ∫ t in Set.Ioi (0 : ℝ), g n t =
            ∫ t in Set.Ioi (0 : ℝ),
              (t ^ (s - 1) * Real.exp (-(((n : ℝ) + a) * t)) -
                t ^ (s - 1) * Real.exp (-(((n : ℝ) + 1) * t))) :=
          setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp [g]; ring
        rw [hcongr, integral_sub hint1 hint2, hval1, hval2, mul_sub]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_g
        ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ hg_nn n ht), hval_g]
    have hlint : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal
          (t ^ (s - 1) * (Real.exp (-a * t) - Real.exp (-t)) / (1 - Real.exp (-t))) =
        ENNReal.ofReal (Real.Gamma s *
          ((hurwitzZetaPos a (s : ℂ)).re - (riemannZeta (s : ℂ)).re)) := by
      rw [setLIntegral_congr_fun measurableSet_Ioi hpoint,
        lintegral_tsum fun n ↦
          (by fun_prop : Measurable fun t ↦ ENNReal.ofReal (g n t)).aemeasurable]
      simp_rw [hterm]
      have hsum_scaled := hdiff_sum.mul_left (Real.Gamma s)
      have hnn_term (n : ℕ) :
          0 ≤ Real.Gamma s * (((n : ℝ) + a) ^ (-s) - ((n : ℝ) + 1) ^ (-s)) := by
        have hna : 0 < (n : ℝ) + a := by linarith [ha.1]
        exact mul_nonneg (Real.Gamma_pos_of_pos hs0).le
          (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hna (by linarith [ha.2]) (by linarith)))
      rw [← ENNReal.ofReal_tsum_of_nonneg hnn_term hsum_scaled.summable, hsum_scaled.tsum_eq]
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun t : ℝ ↦
        t ^ (s - 1) * (Real.exp (-a * t) - Real.exp (-t)) / (1 - Real.exp (-t)) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ by
        have h1 : 0 < 1 - Real.exp (-t) :=
          sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
        have h2 : Real.exp (-t) ≤ Real.exp (-a * t) := Real.exp_le_exp.mpr (by nlinarith [ha.2])
        exact div_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (sub_nonneg.mpr h2)) h1.le
    have hnonneg_sum :
        0 ≤ Real.Gamma s * ((hurwitzZetaPos a (s : ℂ)).re - (riemannZeta (s : ℂ)).re) := by
      have hterm_nn (n : ℕ) : 0 ≤ ((n : ℝ) + a) ^ (-s) - ((n : ℝ) + 1) ^ (-s) := by
        have hna : 0 < (n : ℝ) + a := by linarith [ha.1]
        exact sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hna (by linarith [ha.2]) (by linarith))
      exact mul_nonneg (Real.Gamma_pos_of_pos hs0).le (hdiff_sum.nonneg hterm_nn)
    rw [integral_eq_lintegral_of_nonneg_ae hnn (Measurable.aestronglyMeasurable (by fun_prop)),
      hlint, ENNReal.toReal_ofReal hnonneg_sum]
  have him1 : (hurwitzZetaPos a (s : ℂ)).im = 0 := by
    have hc := (Complex.hasSum_im (hasSum_hurwitzZetaPos ha.1 hsC)).congr_fun fun n ↦ by
      rw [ofReal_nat_add_cpow_neg ha.1.le n, Complex.ofReal_im]
    exact (hasSum_zero.unique hc).symm
  have him2 : (riemannZeta (s : ℂ)).im = 0 := by
    have hc := Complex.hasSum_im (hasSum_hurwitzZetaPos zero_lt_one hsC)
    rw [hurwitzZetaPos_one] at hc
    have hc' := hc.congr_fun fun n ↦ by
      simpa using congrArg Complex.im (ofReal_nat_add_cpow_neg zero_le_one n).symm
    exact (hasSum_zero.unique hc').symm
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.ofReal_re]
    rw [hint_pos, inv_mul_cancel_left₀ (Real.Gamma_pos_of_pos hs0).ne']
  · simp [him1, him2]

private lemma stieltjesConst_zero_eq_neg_digamma_of_mem_Ioc {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1) :
    stieltjesConst 0 a = -Complex.digamma (a : ℂ) := by
  let μ := volume.restrict (Set.Ioi (0 : ℝ))
  let K : ℝ → ℝ := fun t ↦ (Real.exp (-a * t) - Real.exp (-t)) / (1 - Real.exp (-t))
  let bound : ℝ → ℝ := fun t ↦
    (1 + t) * ((Real.exp (-a * t) - Real.exp (-t)) / (1 - Real.exp (-t)))
  have hK_int : IntegrableOn K (Set.Ioi 0) := by
    simpa [K, neg_one_mul] using
      Real.integrableOn_exp_sub_exp_div_one_sub_exp_Ioi ha.1 zero_lt_one
  have htK_int : IntegrableOn (fun t : ℝ ↦ t * K t) (Set.Ioi 0) := by
    refine ((Real.integrableOn_pow_mul_exp_div_one_sub_exp_Ioi le_rfl ha.1).sub
      (Real.integrableOn_pow_mul_exp_div_one_sub_exp_Ioi le_rfl zero_lt_one)).congr_fun
      (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [K, pow_one, neg_one_mul, Pi.sub_apply]; ring
  have hbound_int : Integrable bound μ :=
    (hK_int.add htK_int).congr_fun (fun t _ ↦ by dsimp [bound]; ring) measurableSet_Ioi
  have hF_meas : ∀ᶠ s in 𝓝[>] (1 : ℝ),
      AEStronglyMeasurable (fun t : ℝ ↦ t ^ (s - 1) * K t) μ :=
    Eventually.of_forall fun _ ↦ Measurable.aestronglyMeasurable (by fun_prop)
  have h_bound : ∀ᶠ s in 𝓝[>] (1 : ℝ), ∀ᵐ t ∂μ, ‖t ^ (s - 1) * K t‖ ≤ bound t := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hK_nn : 0 ≤ K t := by
      have h1 : 0 < 1 - Real.exp (-t) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
      exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [ha.2]))) h1.le
    have hpow_le : t ^ (s - 1) ≤ 1 + t := by
      rcases le_total t 1 with ht1 | ht1
      · have hle : t ^ (s - 1) ≤ 1 := Real.rpow_le_one ht.le ht1 (by linarith [hs.1])
        linarith
      · have hle : t ^ (s - 1) ≤ t ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le ht1 (by linarith [hs.2])
        rw [Real.rpow_one] at hle; linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) hK_nn)]
    exact mul_le_mul_of_nonneg_right hpow_le hK_nn
  have h_lim : ∀ᵐ t ∂μ,
      Tendsto (fun s : ℝ ↦ t ^ (s - 1) * K t) (𝓝[>] (1 : ℝ)) (𝓝 (K t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have ht_pow : Tendsto (fun s : ℝ ↦ t ^ (s - 1)) (𝓝 (1 : ℝ)) (𝓝 (t ^ ((1 : ℝ) - 1))) :=
      (continuousAt_const.rpow (continuousAt_id.sub continuousAt_const) (Or.inl ht.ne')).tendsto
    rw [sub_self, Real.rpow_zero] at ht_pow
    simpa using (ht_pow.mono_left nhdsWithin_le_nhds).mul_const (K t)
  have hdct := MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound hF_meas
    h_bound hbound_int h_lim
  have hK_val : ∫ t in Set.Ioi (0 : ℝ), K t = Real.digamma 1 - Real.digamma a := by
    calc ∫ t in Set.Ioi (0 : ℝ), K t
        = ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-a * t) - Real.exp (-1 * t)) / (1 - Real.exp (-t)) :=
          setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp [K]
      _ = Real.digamma 1 - Real.digamma a :=
          (Real.digamma_sub_digamma_eq_integral ha.1 zero_lt_one).symm
  rw [hK_val] at hdct
  have hgamma_lim : Tendsto (fun s : ℝ ↦ (Real.Gamma s)⁻¹) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    have hc : ContinuousAt (fun s : ℝ ↦ (Real.Gamma s)⁻¹) 1 :=
      (Real.differentiableAt_Gamma fun m hm ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.inv₀
        (by rw [Real.Gamma_one]; exact one_ne_zero)
    simpa [Real.Gamma_one] using hc.continuousWithinAt.tendsto
  have hdiff_lim : Tendsto (fun s : ℝ ↦ hurwitzZetaPos a (s : ℂ) - riemannZeta (s : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 (((Real.digamma 1 - Real.digamma a : ℝ) : ℂ))) := by
    have hcomp := (Complex.continuous_ofReal.tendsto (Real.digamma 1 - Real.digamma a)).comp
      (by simpa [one_mul] using hgamma_lim.mul hdct)
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    rw [Function.comp_apply, hurwitzZetaPos_sub_riemannZeta_ofReal ha hs]
    congr 1; congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp only [K]; ring
  have hreg_lim : Tendsto (fun s : ℝ ↦ hurwitzZetaReg a (s : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 (hurwitzZetaReg a 1)) := by
    have hc := (differentiable_hurwitzZetaReg ha.1 1).continuousAt.tendsto.comp
      (Complex.continuous_ofReal.tendsto (1 : ℝ))
    simpa [Function.comp_def] using hc.mono_left nhdsWithin_le_nhds
  have hzeta0_lim : Tendsto (fun s : ℝ ↦ riemannZeta₀ (s : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 (Real.eulerMascheroniConstant : ℂ)) := by
    have hc := (differentiable_riemannZeta₀ 1).continuousAt.tendsto.comp
      (Complex.continuous_ofReal.tendsto (1 : ℝ))
    simp only [Function.comp_def, riemannZeta₀_one] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have hreg_lim2 : Tendsto (fun s : ℝ ↦ hurwitzZetaReg a (s : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 (-Complex.digamma (a : ℂ))) := by
    have hsum := hdiff_lim.add hzeta0_lim
    have heq_lim : ((Real.digamma 1 - Real.digamma a : ℝ) : ℂ) +
        (Real.eulerMascheroniConstant : ℂ) = -Complex.digamma (a : ℂ) := by
      rw [Real.digamma_one, Complex.digamma_ofReal]; push_cast; ring
    rw [heq_lim] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    have h1 : (s : ℂ) ≠ 1 := by exact_mod_cast hs.ne'
    rw [hurwitzZetaReg_eq_sub_inv h1, riemannZeta_eq_inv_sub_add h1]; ring
  simpa [stieltjesConst_def] using tendsto_nhds_unique hreg_lim hreg_lim2

/-- Explicit evaluation of the zeroth generalized Stieltjes constant:
$\gamma(0, a) = -\psi(a)$ for all $a > 0$. -/
theorem stieltjesConst_zero_eq_neg_digamma {a : ℝ} (ha : 0 < a) :
    stieltjesConst 0 a = -Complex.digamma (a : ℂ) := by
  set n : ℕ := ⌈a⌉₊ - 1
  set b : ℝ := a - (n : ℝ)
  have hb : b ∈ Set.Ioc (0 : ℝ) 1 := mem_Ioc_sub_ceil_pred ha
  have hrec : ∀ k : ℕ, stieltjesConst 0 (b + k) = -Complex.digamma ((b + k : ℝ) : ℂ) := by
    intro k
    induction k with
    | zero => simpa using stieltjesConst_zero_eq_neg_digamma_of_mem_Ioc hb
    | succ k ih =>
      have hbk : 0 < b + k := by linarith [hb.1, Nat.cast_nonneg (α := ℝ) k]
      have hneg : ∀ m : ℕ, ((b + k : ℝ) : ℂ) ≠ -(m : ℂ) := fun m hm ↦ by
        have := congrArg Complex.re hm
        simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at this
        linarith [Nat.cast_nonneg (α := ℝ) m]
      rw [Nat.cast_succ, ← add_assoc, stieltjesConst_add_one hbk, ih,
        show (((b + k + 1 : ℝ) : ℂ)) = ((b + k : ℝ) : ℂ) + 1 by push_cast; rfl,
        Complex.digamma_apply_add_one _ hneg]
      simp only [pow_zero, one_div]; push_cast; ring
  rw [show a = b + (n : ℝ) by simp [b]]
  exact hrec n

/-- Power series expansion of `hurwitzZetaReg a` around $s = 1$ with coefficients
$(-1)^m \gamma(m, a) / m!$. -/
theorem hurwitzZetaReg_hasFPowerSeriesAt_one {a : ℝ} (ha : 0 < a) :
    HasFPowerSeriesAt (hurwitzZetaReg a)
      (FormalMultilinearSeries.ofScalars ℂ
        fun m ↦ (-1 : ℂ) ^ m * stieltjesConst m a / (m.factorial : ℂ)) 1 := by
  have h := analyticAt_hasFPowerSeriesAt_ofScalars
    (analyticOnNhd_hurwitzZetaReg ha (1 : ℂ) (Set.mem_univ _))
  convert h using 2
  ext m
  have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [stieltjesConst_def, ← mul_assoc, hsign, one_mul]

/-- Global Laurent expansion around $s = 1$ of $\zeta(s, a) - (s - 1)^{-1}$ for $a > 0$ and all
$s \neq 1$. -/
theorem hasSum_hurwitzZetaPos_sub_inv_laurent {a : ℝ} (ha : 0 < a) (s : ℂ) (hs : s ≠ 1) :
    HasSum
      (fun m : ℕ ↦ (-1 : ℂ) ^ m * stieltjesConst m a / (m.factorial : ℂ) * (s - 1) ^ m)
      (hurwitzZetaPos a s - (s - 1)⁻¹) := by
  have h := Complex.hasSum_taylorSeries_of_entire (differentiable_hurwitzZetaReg ha) 1 s
  rw [hurwitzZetaReg_eq_sub_inv hs] at h
  refine h.congr_fun fun m ↦ ?_
  have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [stieltjesConst_def, smul_eq_mul, smul_eq_mul, ← mul_assoc, hsign, one_mul, div_eq_mul_inv]
  ring

/-- Extraction of `laurentCoeffAtOne` from an analytic remainder on a punctured neighborhood of
$s = 1$. -/
theorem laurentCoeffAtOne_eq_of_analyticAt {f h : ℂ → ℂ} {c₂ c₁ : ℂ} (m : ℕ)
    (hh : AnalyticAt ℂ h 1)
    (hev : (fun z : ℂ ↦ f z - c₂ / (z - 1) ^ 2 - c₁ / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h) :
    laurentCoeffAtOne f c₂ c₁ m = (-1 : ℂ) ^ m * iteratedDeriv m h 1 := by
  have hlim_eq : limUnder (𝓝[≠] (1 : ℂ)) (fun z : ℂ ↦ f z - c₂ / (z - 1) ^ 2 - c₁ / (z - 1)) =
      h 1 :=
    (hh.continuousAt.continuousWithinAt.tendsto.congr' hev.symm).limUnder_eq
  have hev_nhds : (fun s : ℂ ↦ if s = 1 then
        limUnder (𝓝[≠] (1 : ℂ)) (fun z ↦ f z - c₂ / (z - 1) ^ 2 - c₁ / (z - 1))
      else f s - c₂ / (s - 1) ^ 2 - c₁ / (s - 1)) =ᶠ[𝓝 (1 : ℂ)] h := by
    filter_upwards [eventually_nhdsWithin_iff.mp hev] with z hz
    rcases eq_or_ne z 1 with rfl | hz1
    · simp [hlim_eq]
    · simp [hz1, hz hz1]
  rw [laurentCoeffAtOne_def, hev_nhds.iteratedDeriv_eq m]

/-- `laurentCoeffAtOne` of `hurwitzZetaPos a` with polar parts $(0, 1)$ recovers
`stieltjesConst m a`. -/
theorem laurentCoeffAtOne_hurwitzZetaPos {a : ℝ} (ha : 0 < a) (m : ℕ) :
    laurentCoeffAtOne (hurwitzZetaPos a) 0 1 m = stieltjesConst m a := by
  have hh : AnalyticAt ℂ (hurwitzZetaReg a) 1 :=
    analyticOnNhd_hurwitzZetaReg ha (1 : ℂ) (Set.mem_univ _)
  have hev : (fun z : ℂ ↦ hurwitzZetaPos a z - 0 / (z - 1) ^ 2 - 1 / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)]
      hurwitzZetaReg a := by
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 1)
    simp [hurwitzZetaReg_eq_sub_inv hz, one_div]
  rw [laurentCoeffAtOne_eq_of_analyticAt m hh hev, stieltjesConst_def]

/-- Regularity closure of the Laurent decomposition at $s = 1$ under pointwise addition. -/
theorem exists_analyticAt_laurent_add {f g : ℂ → ℂ} {c₂ c₁ d₂ d₁ : ℂ}
    (hf : ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z ↦ f z - c₂ / (z - 1) ^ 2 - c₁ / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h)
    (hg : ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z ↦ g z - d₂ / (z - 1) ^ 2 - d₁ / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z ↦ (f z + g z) - (c₂ + d₂) / (z - 1) ^ 2 - (c₁ + d₁) / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)]
        h := by
  obtain ⟨h₁, hh₁, hev₁⟩ := hf
  obtain ⟨h₂, hh₂, hev₂⟩ := hg
  refine ⟨fun z ↦ h₁ z + h₂ z, hh₁.add hh₂, ?_⟩
  filter_upwards [hev₁, hev₂] with z hz₁ hz₂
  rw [← hz₁, ← hz₂]; ring

/-- Regularity closure of the Laurent decomposition at $s = 1$ under scalar multiplication. -/
theorem exists_analyticAt_laurent_const_mul {f : ℂ → ℂ} {c₂ c₁ : ℂ} (α : ℂ)
    (hf : ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z ↦ f z - c₂ / (z - 1) ^ 2 - c₁ / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z ↦ α * f z - (α * c₂) / (z - 1) ^ 2 - (α * c₁) / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h := by
  obtain ⟨h, hh, hev⟩ := hf
  refine ⟨fun z ↦ α * h z, analyticAt_const.mul hh, ?_⟩
  filter_upwards [hev] with z hz
  rw [← hz]; ring

/-- Regularity closure of the Laurent decomposition at $s = 1$ under subtraction. -/
theorem exists_analyticAt_laurent_sub {f g : ℂ → ℂ} {c₂ c₁ d₂ d₁ : ℂ}
    (hf : ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z ↦ f z - c₂ / (z - 1) ^ 2 - c₁ / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h)
    (hg : ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z ↦ g z - d₂ / (z - 1) ^ 2 - d₁ / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z ↦ (f z - g z) - (c₂ - d₂) / (z - 1) ^ 2 - (c₁ - d₁) / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)]
        h := by
  simpa [sub_eq_add_neg, neg_mul] using
    exists_analyticAt_laurent_add hf (exists_analyticAt_laurent_const_mul (-1) hg)

/-- Additivity of `laurentCoeffAtOne` for functions regular modulo polar terms at $s = 1$. -/
theorem laurentCoeffAtOne_add {f g : ℂ → ℂ} {c₂ c₁ d₂ d₁ : ℂ} (m : ℕ)
    (hf : ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z ↦ f z - c₂ / (z - 1) ^ 2 - c₁ / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h)
    (hg : ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z ↦ g z - d₂ / (z - 1) ^ 2 - d₁ / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h) :
    laurentCoeffAtOne (fun z ↦ f z + g z) (c₂ + d₂) (c₁ + d₁) m =
      laurentCoeffAtOne f c₂ c₁ m + laurentCoeffAtOne g d₂ d₁ m := by
  obtain ⟨h₁, hh₁, hev₁⟩ := hf
  obtain ⟨h₂, hh₂, hev₂⟩ := hg
  have hsum : AnalyticAt ℂ (fun z ↦ h₁ z + h₂ z) 1 := hh₁.add hh₂
  have hev_sum :
      (fun z ↦ (f z + g z) - (c₂ + d₂) / (z - 1) ^ 2 - (c₁ + d₁) / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)]
        (fun z ↦ h₁ z + h₂ z) := by
    filter_upwards [hev₁, hev₂] with z hz₁ hz₂
    rw [← hz₁, ← hz₂]; ring
  rw [laurentCoeffAtOne_eq_of_analyticAt m hsum hev_sum,
    laurentCoeffAtOne_eq_of_analyticAt m hh₁ hev₁,
    laurentCoeffAtOne_eq_of_analyticAt m hh₂ hev₂,
    iteratedDeriv_fun_add hh₁.contDiffAt hh₂.contDiffAt, mul_add]

/-- Constant-multiple linearity of `laurentCoeffAtOne`. -/
theorem laurentCoeffAtOne_const_mul {f : ℂ → ℂ} {c₂ c₁ : ℂ} (α : ℂ) (m : ℕ)
    (hf : ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z ↦ f z - c₂ / (z - 1) ^ 2 - c₁ / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h) :
    laurentCoeffAtOne (fun z ↦ α * f z) (α * c₂) (α * c₁) m =
      α * laurentCoeffAtOne f c₂ c₁ m := by
  obtain ⟨h, hh, hev⟩ := hf
  have hmul : AnalyticAt ℂ (fun z ↦ α * h z) 1 := analyticAt_const.mul hh
  have hev_mul :
      (fun z ↦ α * f z - (α * c₂) / (z - 1) ^ 2 - (α * c₁) / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)]
        (fun z ↦ α * h z) := by
    filter_upwards [hev] with z hz
    rw [← hz]; ring
  rw [laurentCoeffAtOne_eq_of_analyticAt m hmul hev_mul,
    laurentCoeffAtOne_eq_of_analyticAt m hh hev, iteratedDeriv_const_mul_field]
  ring

/-- Subtraction linearity of `laurentCoeffAtOne`. -/
theorem laurentCoeffAtOne_sub {f g : ℂ → ℂ} {c₂ c₁ d₂ d₁ : ℂ} (m : ℕ)
    (hf : ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z ↦ f z - c₂ / (z - 1) ^ 2 - c₁ / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h)
    (hg : ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z ↦ g z - d₂ / (z - 1) ^ 2 - d₁ / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h) :
    laurentCoeffAtOne (fun z ↦ f z - g z) (c₂ - d₂) (c₁ - d₁) m =
      laurentCoeffAtOne f c₂ c₁ m - laurentCoeffAtOne g d₂ d₁ m := by
  have hneg := exists_analyticAt_laurent_const_mul (-1) hg
  have hadd := laurentCoeffAtOne_add m hf hneg
  rw [laurentCoeffAtOne_const_mul (-1) m hg] at hadd
  convert hadd using 1 <;> ring_nf

private lemma cpow_mul_laurent_decomp {f : ℂ → ℂ} {k c₂ c₁ : ℂ} (hk : k ≠ 0)
    (hf : ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z ↦ f z - c₂ / (z - 1) ^ 2 - c₁ / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h) :
    ∃ h_new : ℂ → ℂ, AnalyticAt ℂ h_new 1 ∧
      (fun z ↦ k ^ z * f z - (k * c₂) / (z - 1) ^ 2 -
        (k * (c₁ + c₂ * Complex.log k)) / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h_new ∧
      ∀ m : ℕ, (-1 : ℂ) ^ m * iteratedDeriv m h_new 1 =
        (-1 : ℂ) ^ m * (k * c₂ * Complex.log k ^ (m + 2) / (((m : ℂ) + 1) * ((m : ℂ) + 2)) +
          k * c₁ * Complex.log k ^ (m + 1) / ((m : ℂ) + 1)) +
        k * ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) * (-1 : ℂ) ^ (m - j) *
          Complex.log k ^ (m - j) * laurentCoeffAtOne f c₂ c₁ j := by
  obtain ⟨h, hh, hev⟩ := hf
  set L : ℂ := Complex.log k
  let φ : ℂ → ℂ := fun z ↦ Complex.exp (L * (z - 1))
  let g₁ : ℂ → ℂ := dslope φ 1
  let g₂ : ℂ → ℂ := dslope g₁ 1
  have hφ_an : AnalyticAt ℂ φ 1 := by
    have : φ = fun z : ℂ ↦ Complex.exp (L * (z - 1)) := rfl
    fun_prop
  have hg₁_an : AnalyticAt ℂ g₁ 1 := hφ_an.dslope 1
  have hg₂_an : AnalyticAt ℂ g₂ 1 := hg₁_an.dslope 1
  have hφ_deriv (n : ℕ) : iteratedDeriv n φ 1 = L ^ n := by
    have hcomp := congrFun (iteratedDeriv_comp_sub_const n (fun w : ℂ ↦ Complex.exp (L * w)) 1) 1
    simp only [sub_self] at hcomp
    change iteratedDeriv n φ 1 = _
    rw [show φ = fun z : ℂ ↦ Complex.exp (L * (z - 1)) from rfl, hcomp,
      congrFun (iteratedDeriv_cexp_const_mul n L) 0, mul_zero, Complex.exp_zero, mul_one]
  have hg₁_deriv (n : ℕ) : iteratedDeriv n g₁ 1 = L ^ (n + 1) / ((n : ℂ) + 1) := by
    rw [show g₁ = dslope φ 1 from rfl, iteratedDeriv_dslope_self hφ_an n, hφ_deriv]
  have hg₂_deriv (n : ℕ) :
      iteratedDeriv n g₂ 1 = L ^ (n + 2) / (((n : ℂ) + 1) * ((n : ℂ) + 2)) := by
    rw [show g₂ = dslope g₁ 1 from rfl, iteratedDeriv_dslope_self hg₁_an n, hg₁_deriv (n + 1),
      div_div]
    congr 1; push_cast; ring
  let h_new : ℂ → ℂ := fun z ↦ k * c₂ * g₂ z + k * c₁ * g₁ z + k * (h z * φ z)
  have hh_new_an : AnalyticAt ℂ h_new 1 :=
    ((analyticAt_const.mul hg₂_an).add (analyticAt_const.mul hg₁_an)).add
      (analyticAt_const.mul (hh.mul hφ_an))
  have hev_new : (fun z : ℂ ↦ k ^ z * f z - (k * c₂) / (z - 1) ^ 2 -
        (k * (c₁ + c₂ * L)) / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h_new := by
    filter_upwards [hev, self_mem_nhdsWithin] with z hz (hz1 : z ≠ 1)
    have hzw : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hk_pow : k ^ z = k * φ z := by
      rw [Complex.cpow_def_of_ne_zero hk, show L * z = L + L * (z - 1) by dsimp [L]; ring,
        Complex.exp_add, Complex.exp_log hk]
    have hg₁_rel : (z - 1) * g₁ z = φ z - 1 := by
      simpa [g₁, φ, smul_eq_mul] using sub_smul_dslope φ 1 z
    have hg₂_rel : (z - 1) ^ 2 * g₂ z = φ z - 1 - L * (z - 1) := by
      have hg₁_one : g₁ 1 = L := by simpa using hg₁_deriv 0
      have hg₂' : (z - 1) * g₂ z = g₁ z - L := by
        simpa [g₂, hg₁_one, smul_eq_mul] using sub_smul_dslope g₁ 1 z
      calc (z - 1) ^ 2 * g₂ z = (z - 1) * ((z - 1) * g₂ z) := by ring
        _ = (z - 1) * (g₁ z - L) := by rw [hg₂']
        _ = φ z - 1 - L * (z - 1) := by rw [mul_sub, hg₁_rel]; ring
    have hf_eq : f z = h z + c₂ / (z - 1) ^ 2 + c₁ / (z - 1) := by linear_combination hz
    rw [hk_pow, hf_eq]
    have hsplit₁ : (φ z - 1) / (z - 1) = g₁ z := by rw [← hg₁_rel]; field_simp [hzw]
    have hsplit₂ : (φ z - 1 - L * (z - 1)) / (z - 1) ^ 2 = g₂ z := by
      rw [← hg₂_rel]; field_simp [hzw]
    calc k * φ z * (h z + c₂ / (z - 1) ^ 2 + c₁ / (z - 1)) - k * c₂ / (z - 1) ^ 2 -
          k * (c₁ + c₂ * L) / (z - 1)
        = k * c₂ * ((φ z - 1 - L * (z - 1)) / (z - 1) ^ 2) +
            k * c₁ * ((φ z - 1) / (z - 1)) + k * (h z * φ z) := by field_simp [hzw]; ring
      _ = h_new z := by rw [hsplit₁, hsplit₂]
  refine ⟨h_new, hh_new_an, hev_new, fun m ↦ ?_⟩
  have hderiv_new : iteratedDeriv m h_new 1 =
      k * c₂ * (L ^ (m + 2) / (((m : ℂ) + 1) * ((m : ℂ) + 2))) +
      k * c₁ * (L ^ (m + 1) / ((m : ℂ) + 1)) +
      k * ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) * iteratedDeriv j h 1 * L ^ (m - j) := by
    have ha2 : ContDiffAt ℂ m (fun z ↦ k * c₂ * g₂ z) 1 :=
      (analyticAt_const.mul hg₂_an).contDiffAt
    have ha1 : ContDiffAt ℂ m (fun z ↦ k * c₁ * g₁ z) 1 :=
      (analyticAt_const.mul hg₁_an).contDiffAt
    have ha0 : ContDiffAt ℂ m (fun z ↦ k * (h z * φ z)) 1 :=
      (analyticAt_const.mul (hh.mul hφ_an)).contDiffAt
    rw [show h_new = fun z ↦ k * c₂ * g₂ z + k * c₁ * g₁ z + k * (h z * φ z) from rfl,
      iteratedDeriv_fun_add (ha2.add ha1) ha0, iteratedDeriv_fun_add ha2 ha1,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
      hg₂_deriv m, hg₁_deriv m, iteratedDeriv_fun_mul hh.contDiffAt hφ_an.contDiffAt]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hφ_deriv (m - j)]
  rw [hderiv_new, mul_add, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  have hsum_eq :
      ∑ j ∈ Finset.range (m + 1),
        (-1 : ℂ) ^ m * (k * ((m.choose j : ℂ) * iteratedDeriv j h 1 * L ^ (m - j))) =
      ∑ j ∈ Finset.range (m + 1),
        k * ((m.choose j : ℂ) * (-1 : ℂ) ^ (m - j) * L ^ (m - j) *
          laurentCoeffAtOne f c₂ c₁ j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hpow : (-1 : ℂ) ^ m = (-1 : ℂ) ^ (m - j) * (-1 : ℂ) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    rw [laurentCoeffAtOne_eq_of_analyticAt j hh hev, hpow]; ring
  rw [hsum_eq, ← Finset.mul_sum]; ring

/-- Regularity closure of the Laurent decomposition at $s = 1$ under multiplication by $k^z$. -/
theorem exists_analyticAt_laurent_cpow_mul {f : ℂ → ℂ} {k c₂ c₁ : ℂ} (hk : k ≠ 0)
    (hf : ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z ↦ f z - c₂ / (z - 1) ^ 2 - c₁ / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z ↦ k ^ z * f z - (k * c₂) / (z - 1) ^ 2 -
        (k * (c₁ + c₂ * Complex.log k)) / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h :=
  let ⟨h_new, hh, hev, _⟩ := cpow_mul_laurent_decomp hk hf
  ⟨h_new, hh, hev⟩

/-- Laurent-coefficient transformation under multiplication by $k^s$ ($k \neq 0$) at $s = 1$. -/
theorem laurentCoeffAtOne_cpow_mul {f : ℂ → ℂ} {k c₂ c₁ : ℂ} (hk : k ≠ 0) (m : ℕ)
    (hf : ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z ↦ f z - c₂ / (z - 1) ^ 2 - c₁ / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h) :
    laurentCoeffAtOne (fun z ↦ k ^ z * f z) (k * c₂) (k * (c₁ + c₂ * Complex.log k)) m =
      (-1 : ℂ) ^ m * (k * c₂ * Complex.log k ^ (m + 2) / (((m : ℂ) + 1) * ((m : ℂ) + 2)) +
        k * c₁ * Complex.log k ^ (m + 1) / ((m : ℂ) + 1)) +
      k * ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) * (-1 : ℂ) ^ (m - j) *
        Complex.log k ^ (m - j) * laurentCoeffAtOne f c₂ c₁ j := by
  obtain ⟨h_new, hh, hev, hcoeff⟩ := cpow_mul_laurent_decomp hk hf
  rw [laurentCoeffAtOne_eq_of_analyticAt m hh hev, hcoeff m]

/-- Specialization of `laurentCoeffAtOne_cpow_mul` to positive real bases $k > 0$. -/
theorem laurentCoeffAtOne_ofReal_cpow_mul {f : ℂ → ℂ} {k : ℝ} (hk : 0 < k) {c₂ c₁ : ℂ} (m : ℕ)
    (hf : ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z ↦ f z - c₂ / (z - 1) ^ 2 - c₁ / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h) :
    laurentCoeffAtOne (fun z ↦ (k : ℂ) ^ z * f z) ((k : ℂ) * c₂)
        ((k : ℂ) * (c₁ + c₂ * (Real.log k : ℂ))) m =
      (-1 : ℂ) ^ m *
        ((k : ℂ) * c₂ * (Real.log k : ℂ) ^ (m + 2) / (((m : ℂ) + 1) * ((m : ℂ) + 2)) +
          (k : ℂ) * c₁ * (Real.log k : ℂ) ^ (m + 1) / ((m : ℂ) + 1)) +
      (k : ℂ) * ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) * (-1 : ℂ) ^ (m - j) *
        (Real.log k : ℂ) ^ (m - j) * laurentCoeffAtOne f c₂ c₁ j := by
  have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  simpa [Complex.ofReal_log hk.le] using laurentCoeffAtOne_cpow_mul hk_ne m hf

/-! ### 3. Properties and Laurent Expansions of `gammaMulZeta`, `gammaZetaLogDeriv`,
and `invGammaDerivAtOne` -/

private lemma cos_pi_mul_div_two_ne_zero_of_re_nonpos {s : ℂ} (hsre : s.re ≤ 0)
    (hsneg : ∀ n : ℕ, s ≠ -(n : ℂ)) :
    Complex.cos ((Real.pi : ℂ) * s / 2) ≠ 0 := by
  intro hcos
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs_int : s = (2 * k + 1 : ℤ) := by
    have hmul : (Real.pi : ℂ) * s = (Real.pi : ℂ) * ((2 * k + 1 : ℤ) : ℂ) := by
      push_cast; linear_combination 2 * hk
    exact mul_left_cancel₀ hpi hmul
  have hk_nonpos : 2 * k + 1 ≤ 0 := by
    have := congrArg Complex.re hs_int
    simp only [Complex.intCast_re] at this
    exact_mod_cast (this ▸ hsre : ((2 * k + 1 : ℤ) : ℝ) ≤ 0)
  lift -(2 * k + 1) to ℕ using (by omega) with n hn
  apply hsneg n
  rw [hs_int]
  exact_mod_cast (by omega : 2 * k + 1 = -(n : ℤ))

/-- Outside the poles $s = 1$ and $s \in -\mathbb{N}$, `gammaMulZeta s` agrees with
$\Gamma(s)\zeta(s)$. -/
theorem gammaMulZeta_eq_Gamma_mul_riemannZeta {s : ℂ} (hs1 : s ≠ 1)
    (hsneg : ∀ n : ℕ, s ≠ -(n : ℂ)) :
    gammaMulZeta s = Complex.Gamma s * riemannZeta s := by
  rw [gammaMulZeta_def]
  split_ifs with hsre
  · rfl
  · have hcos : Complex.cos ((Real.pi : ℂ) * s / 2) ≠ 0 :=
      cos_pi_mul_div_two_ne_zero_of_re_nonpos (le_of_not_gt hsre) hsneg
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    rw [riemannZeta_one_sub hsneg hs1]
    have hpow : (2 * (Real.pi : ℂ)) ^ s * (2 * (Real.pi : ℂ)) ^ (-s) = 1 := by
      rw [← Complex.cpow_add _ _ h2pi, add_neg_cancel, Complex.cpow_zero]
    calc (2 * (Real.pi : ℂ)) ^ s *
          (2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s *
            Complex.cos ((Real.pi : ℂ) * s / 2) * riemannZeta s) /
          (2 * Complex.cos ((Real.pi : ℂ) * s / 2))
        = ((2 * (Real.pi : ℂ)) ^ s * (2 * (Real.pi : ℂ)) ^ (-s)) *
            (Complex.Gamma s * riemannZeta s) *
            ((2 * Complex.cos ((Real.pi : ℂ) * s / 2)) /
              (2 * Complex.cos ((Real.pi : ℂ) * s / 2))) := by ring
      _ = Complex.Gamma s * riemannZeta s := by
            rw [hpow, div_self (mul_ne_zero two_ne_zero hcos), one_mul, mul_one]

private lemma eventually_ne_one_and_ne_neg_nat {s : ℂ} (hs1 : s ≠ 1)
    (hsneg : ∀ n : ℕ, s ≠ -(n : ℂ)) :
    ∀ᶠ z in 𝓝 s, z ≠ 1 ∧ ∀ n : ℕ, z ≠ -(n : ℂ) := by
  let S : Set ℂ := {1} ∪ ((Finset.range (⌈‖s‖⌉₊ + 2)).image (fun n : ℕ ↦ -(n : ℂ)) : Finset ℂ)
  have hS_closed : IsClosed S := isClosed_singleton.union (Finset.finite_toSet _).isClosed
  have hs_not_S : s ∉ S := by
    simp only [S, Set.mem_union, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_image,
      Finset.mem_range]
    rintro (rfl | ⟨n, _, hn⟩)
    · exact hs1 rfl
    · exact hsneg n hn.symm
  filter_upwards [inter_mem (Metric.ball_mem_nhds s one_pos)
    (hS_closed.isOpen_compl.mem_nhds hs_not_S)] with z ⟨hz_ball, hz_not_S⟩
  refine ⟨fun h1 ↦ hz_not_S (Or.inl h1), fun n hzn ↦ ?_⟩
  have hnorm_n : (n : ℝ) ≤ ‖s‖ + 1 := by
    have h1 : ‖z - s‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz_ball
    have h2 : ‖z‖ ≤ ‖s‖ + 1 := by
      have := norm_add_le (z - s) s; rw [sub_add_cancel] at this; linarith
    simpa [hzn] using h2
  have hn_lt : n < ⌈‖s‖⌉₊ + 2 := by
    have := Nat.le_ceil ‖s‖
    exact_mod_cast (by push_cast; linarith : (n : ℝ) < ((⌈‖s‖⌉₊ + 2 : ℕ) : ℝ))
  exact hz_not_S (Or.inr (Finset.mem_coe.mpr
    (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn_lt, hzn.symm⟩)))

/-- `gammaMulZeta` is analytic away from $s = 1$, $s = 0$, and $s = -(2j + 1)$
($j \in \mathbb{N}$). -/
theorem analyticAt_gammaMulZeta {s : ℂ} (hs1 : s ≠ 1) (hs0 : s ≠ 0)
    (hsodd : ∀ j : ℕ, s ≠ -((2 * j + 1 : ℕ) : ℂ)) :
    AnalyticAt ℂ gammaMulZeta s := by
  by_cases hsneg : ∀ n : ℕ, s ≠ -(n : ℂ)
  · have hev : gammaMulZeta =ᶠ[𝓝 s] fun z : ℂ ↦ Complex.Gamma z * riemannZeta z := by
      filter_upwards [eventually_ne_one_and_ne_neg_nat hs1 hsneg] with z ⟨hz1, hzneg⟩
      exact gammaMulZeta_eq_Gamma_mul_riemannZeta hz1 hzneg
    exact ((Complex.analyticAt_Gamma hsneg).mul
      (analyticOn_riemannZeta s (Set.mem_compl_singleton_iff.mpr hs1))).congr hev.symm
  · push Not at hsneg
    obtain ⟨n, rfl⟩ := hsneg
    have hn_ne : n ≠ 0 := fun h ↦ hs0 (by simp [h])
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have hm : 1 ≤ m := by omega
      have hre_neg : (-((2 * m : ℕ) : ℂ)).re < 0 := by simp; omega
      have hev : gammaMulZeta =ᶠ[𝓝 (-((2 * m : ℕ) : ℂ))]
          fun z : ℂ ↦ (2 * (Real.pi : ℂ)) ^ z * riemannZeta (1 - z) /
            (2 * Complex.cos ((Real.pi : ℂ) * z / 2)) := by
        filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hre_neg]
          with z (hz : z.re < 0)
        rw [gammaMulZeta_def]
        split_ifs with hlt
        · exact absurd hlt (not_lt.mpr hz.le)
        · rfl
      have h2pi_slit : (2 * (Real.pi : ℂ)) ∈ Complex.slitPlane := by
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
        exact Complex.ofReal_mem_slitPlane.mpr (mul_pos two_pos Real.pi_pos)
      have hpow : AnalyticAt ℂ (fun z : ℂ ↦ (2 * (Real.pi : ℂ)) ^ z) (-((2 * m : ℕ) : ℂ)) :=
        analyticAt_const.cpow analyticAt_id h2pi_slit
      have h1z : 1 - (-((2 * m : ℕ) : ℂ)) ≠ 1 := fun h ↦ by
        have := congrArg Complex.re h
        simp only [sub_re, one_re, neg_re, Complex.natCast_re] at this
        push_cast at this
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      have hzeta : AnalyticAt ℂ (fun z : ℂ ↦ riemannZeta (1 - z)) (-((2 * m : ℕ) : ℂ)) :=
        (analyticOn_riemannZeta _ h1z).comp (analyticAt_const.sub analyticAt_id)
      have hcos_an : AnalyticAt ℂ (fun z : ℂ ↦ 2 * Complex.cos ((Real.pi : ℂ) * z / 2))
          (-((2 * m : ℕ) : ℂ)) := by fun_prop
      have hcos_ne : 2 * Complex.cos ((Real.pi : ℂ) * (-((2 * m : ℕ) : ℂ)) / 2) ≠ 0 := by
        have harg : (Real.pi : ℂ) * (-((2 * m : ℕ) : ℂ)) / 2 = -((m : ℂ) * Real.pi) := by
          push_cast; ring
        rw [harg, Complex.cos_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
          ← Complex.ofReal_cos, Real.cos_nat_mul_pi]
        have hpow_ne : ((-1 : ℝ) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
        exact mul_ne_zero two_ne_zero (by exact_mod_cast hpow_ne)
      exact ((hpow.mul hzeta).div hcos_an hcos_ne).congr hev.symm
    · exact absurd rfl (hsodd m)

private lemma analyticAt_digamma_one : AnalyticAt ℂ Complex.digamma 1 := by
  simpa [funext Complex.polygamma_zero] using
    Complex.analyticAt_polygamma 0 (z := (1 : ℂ)) fun k hk ↦ by
      have := congrArg Complex.re hk
      simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) k]

/-- `gammaZetaLogDeriv` is analytic away from $s = 1$, $s = 0$, and $s = -(2j + 1)$
($j \in \mathbb{N}$). -/
theorem analyticAt_gammaZetaLogDeriv {s : ℂ} (hs1 : s ≠ 1) (hs0 : s ≠ 0)
    (hsodd : ∀ j : ℕ, s ≠ -((2 * j + 1 : ℕ) : ℂ)) :
    AnalyticAt ℂ gammaZetaLogDeriv s := by
  rw [show gammaZetaLogDeriv = fun z : ℂ ↦ (Complex.Gamma z)⁻¹ * deriv gammaMulZeta z from
    funext gammaZetaLogDeriv_def]
  exact (Complex.differentiable_one_div_Gamma.analyticAt s).mul
    (analyticAt_gammaMulZeta hs1 hs0 hsodd).deriv

/-- Explicit identity `gammaZetaLogDeriv s = ψ(s) ζ(s) + ζ'(s)` away from $s = 1$ and
$-\mathbb{N}$. -/
theorem gammaZetaLogDeriv_eq {s : ℂ} (hs1 : s ≠ 1) (hsneg : ∀ n : ℕ, s ≠ -(n : ℂ)) :
    gammaZetaLogDeriv s = Complex.digamma s * riemannZeta s + deriv riemannZeta s := by
  have hev : gammaMulZeta =ᶠ[𝓝 s] fun z : ℂ ↦ Complex.Gamma z * riemannZeta z := by
    filter_upwards [eventually_ne_one_and_ne_neg_nat hs1 hsneg] with z ⟨hz1, hzneg⟩
    exact gammaMulZeta_eq_Gamma_mul_riemannZeta hz1 hzneg
  rw [gammaZetaLogDeriv_def, hev.deriv_eq,
    deriv_fun_mul (Complex.differentiableAt_Gamma s hsneg) (differentiableAt_riemannZeta hs1),
    mul_add, Complex.digamma_def, logDeriv_apply,
    inv_mul_cancel_left₀ (Complex.Gamma_ne_zero hsneg)]
  ring

/-- Vanishing at negative even integers: `gammaZetaLogDeriv (-2 * m) = 0` for $m \ge 1$. -/
theorem gammaZetaLogDeriv_neg_two_mul {m : ℕ} (_hm : 1 ≤ m) :
    gammaZetaLogDeriv (-2 * (m : ℂ)) = 0 := by
  rw [gammaZetaLogDeriv_def, show (-2 * (m : ℂ)) = -((2 * m : ℕ) : ℂ) by push_cast; ring,
    Complex.Gamma_neg_nat_eq_zero, inv_zero, zero_mul]

/-- Regularity decomposition of `gammaZetaLogDeriv` at $s = 0$:
`gammaZetaLogDeriv s - (1 / 2) / s` agrees on `𝓝[≠] 0` with an analytic function at $0$ whose
value at $0$ is $\gamma / 2$. -/
theorem exists_analyticAt_gammaZetaLogDeriv_zero :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧
      (fun s : ℂ ↦ gammaZetaLogDeriv s - (1 / 2 : ℂ) / s) =ᶠ[𝓝[≠] (0 : ℂ)] h ∧
      h 0 = (Real.eulerMascheroniConstant : ℂ) / 2 := by
  let h : ℂ → ℂ := fun s ↦
    Complex.digamma (s + 1) * riemannZeta s + deriv riemannZeta s - dslope riemannZeta 0 s
  have hdig1 : AnalyticAt ℂ (fun s : ℂ ↦ Complex.digamma (s + 1)) 0 :=
    analyticAt_digamma_one.fun_comp_of_eq (by fun_prop) (by ring)
  have hzeta0 : AnalyticAt ℂ riemannZeta 0 :=
    analyticOn_riemannZeta 0 (Set.mem_compl_singleton_iff.mpr (by norm_num))
  have hh_an : AnalyticAt ℂ h 0 :=
    ((hdig1.mul hzeta0).add hzeta0.deriv).sub (hzeta0.dslope 0)
  have hev_ball : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ Metric.ball (0 : ℂ) (1 / 2) \ {0} :=
    inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (by norm_num)))
      self_mem_nhdsWithin
  have hev : (fun s : ℂ ↦ gammaZetaLogDeriv s - (1 / 2 : ℂ) / s) =ᶠ[𝓝[≠] (0 : ℂ)] h := by
    filter_upwards [hev_ball] with s ⟨hs_ball, hs0⟩
    have hnorm : ‖s‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hs_ball
    have hs1 : s ≠ 1 := fun h1 ↦ by rw [h1, norm_one] at hnorm; norm_num at hnorm
    have hsneg : ∀ n : ℕ, s ≠ -(n : ℂ) := fun n hn ↦ by
      rcases eq_or_ne n 0 with rfl | hn0
      · exact hs0 (by simpa using hn)
      · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn0
        have : (n : ℝ) = ‖s‖ := by simp [hn]
        linarith
    have hdig := Complex.digamma_apply_add_one s hsneg
    have hds : dslope riemannZeta 0 s = (riemannZeta s + 1 / 2) / s := by
      rw [dslope_of_ne _ hs0, slope_def_field, sub_zero, riemannZeta_zero]; ring
    rw [gammaZetaLogDeriv_eq hs1 hsneg]
    dsimp only [h]
    rw [hds, show Complex.digamma s = Complex.digamma (s + 1) - s⁻¹ by linear_combination -hdig]
    field_simp [hs0]; ring
  refine ⟨h, hh_an, hev, ?_⟩
  dsimp only [h]; rw [zero_add, Complex.digamma_one, riemannZeta_zero, dslope_same]; ring

/-- Punctured limit of `gammaZetaLogDeriv s - (1 / 2) / s` as $s \to 0$. -/
theorem tendsto_gammaZetaLogDeriv_zero :
    Tendsto (fun s : ℂ ↦ gammaZetaLogDeriv s - (1 / 2 : ℂ) / s) (𝓝[≠] (0 : ℂ))
      (𝓝 ((Real.eulerMascheroniConstant : ℂ) / 2)) := by
  obtain ⟨h, hh_an, hev, hval⟩ := exists_analyticAt_gammaZetaLogDeriv_zero
  exact (hval ▸ hh_an.continuousAt.continuousWithinAt.tendsto).congr' hev.symm

/-- Regularity decomposition of `gammaZetaLogDeriv` at $s = 1 - 2j$ ($j \ge 1$):
`gammaZetaLogDeriv s + ζ(1 - 2j) / (s - (1 - 2j))` agrees on `𝓝[≠] (1 - 2j)` with an analytic
function at $1 - 2j$ whose value there is `Complex.digamma (2 * j) * riemannZeta (1 - 2 * j)`. -/
theorem exists_analyticAt_gammaZetaLogDeriv_one_sub_two_mul {j : ℕ} (hj : 1 ≤ j) :
    let s₀ : ℂ := 1 - 2 * (j : ℂ)
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h s₀ ∧
      (fun s : ℂ ↦ gammaZetaLogDeriv s + riemannZeta s₀ / (s - s₀)) =ᶠ[𝓝[≠] s₀] h ∧
      h s₀ = Complex.digamma (2 * j) * riemannZeta s₀ := by
  intro s₀
  let R : ℂ → ℂ := fun s ↦ ∑ k ∈ Finset.range (2 * j - 1), (s + (k : ℂ))⁻¹
  let h : ℂ → ℂ := fun s ↦
    (Complex.digamma (s + ((2 * j : ℕ) : ℂ)) - R s) * riemannZeta s +
      (deriv riemannZeta s - dslope riemannZeta s₀ s)
  have hs₀_eq : s₀ = -((2 * j - 1 : ℕ) : ℂ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * j)]; push_cast; ring
  have hs₀_1 : s₀ ≠ 1 := fun h1 ↦ by
    have := congrArg Complex.re h1
    simp only [s₀, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero] at this
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  have hs₀_2j : s₀ + ((2 * j : ℕ) : ℂ) = 1 := by dsimp [s₀]; push_cast; ring
  have hdig_an : AnalyticAt ℂ (fun s : ℂ ↦ Complex.digamma (s + ((2 * j : ℕ) : ℂ))) s₀ :=
    analyticAt_digamma_one.fun_comp_of_eq (by fun_prop) hs₀_2j
  have hR_an : AnalyticAt ℂ R s₀ := by
    refine Finset.analyticAt_fun_sum _ fun k hk ↦ ?_
    have hne : s₀ + (k : ℂ) ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0
      simp only [hs₀_eq, Complex.add_re, Complex.neg_re, Complex.natCast_re,
        Complex.zero_re] at this
      have : (k : ℝ) < ((2 * j - 1 : ℕ) : ℝ) := by exact_mod_cast Finset.mem_range.mp hk
      linarith
    exact (analyticAt_id.add analyticAt_const).inv hne
  have hzeta_an : AnalyticAt ℂ riemannZeta s₀ :=
    analyticOn_riemannZeta s₀ (Set.mem_compl_singleton_iff.mpr hs₀_1)
  have hh_an : AnalyticAt ℂ h s₀ :=
    ((hdig_an.sub hR_an).mul hzeta_an).add (hzeta_an.deriv.sub (hzeta_an.dslope s₀))
  have hev_ball : ∀ᶠ s in 𝓝[≠] s₀, s ∈ Metric.ball s₀ (1 / 2) \ {s₀} :=
    inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds s₀ (by norm_num))) self_mem_nhdsWithin
  have hev : (fun s : ℂ ↦ gammaZetaLogDeriv s + riemannZeta s₀ / (s - s₀)) =ᶠ[𝓝[≠] s₀] h := by
    filter_upwards [hev_ball] with s ⟨hs_ball, hss₀⟩
    have hnorm : ‖s - s₀‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hs_ball
    have hs1 : s ≠ 1 := fun h1 ↦ by
      have hre1 : (1 - s₀).re ≤ ‖s - s₀‖ := by rw [← h1]; exact Complex.re_le_norm (s - s₀)
      have hre_s₀ : (1 - s₀).re = 2 * (j : ℝ) := by
        simp only [s₀, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat,
          Complex.im_ofNat, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
        ring
      have : (1 : ℝ) ≤ j := by exact_mod_cast hj
      linarith
    have hsneg : ∀ n : ℕ, s ≠ -(n : ℂ) := fun n hn ↦ by
      have hne_n : n ≠ 2 * j - 1 := fun heq ↦ hss₀ (by simp [hn, hs₀_eq, heq])
      have hnorm_eq : ‖s - s₀‖ = |((2 * j - 1 : ℕ) : ℝ) - (n : ℝ)| := by
        rw [hn, hs₀_eq, show -(n : ℂ) - -((2 * j - 1 : ℕ) : ℂ) =
            ((((2 * j - 1 : ℕ) : ℝ) - (n : ℝ) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs]
      have hge1 : (1 : ℝ) ≤ |((2 * j - 1 : ℕ) : ℝ) - (n : ℝ)| := by
        rcases lt_or_gt_of_ne hne_n with hlt | hgt
        · have : (n : ℝ) + 1 ≤ ((2 * j - 1 : ℕ) : ℝ) := by exact_mod_cast hlt
          linarith [le_abs_self (((2 * j - 1 : ℕ) : ℝ) - (n : ℝ))]
        · have : ((2 * j - 1 : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hgt
          linarith [neg_le_abs (((2 * j - 1 : ℕ) : ℝ) - (n : ℝ))]
      linarith
    have hdig := Complex.digamma_apply_add_nat hsneg (2 * j)
    have hsplit_range : Finset.range (2 * j) = insert (2 * j - 1) (Finset.range (2 * j - 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert]; omega
    rw [hsplit_range, Finset.sum_insert (Finset.notMem_range_self),
      show s + ((2 * j - 1 : ℕ) : ℂ) = s - s₀ by rw [hs₀_eq]; ring] at hdig
    have hds : dslope riemannZeta s₀ s = (riemannZeta s - riemannZeta s₀) / (s - s₀) := by
      rw [dslope_of_ne _ hss₀, slope_def_field, div_eq_mul_inv]
    rw [gammaZetaLogDeriv_eq hs1 hsneg]
    dsimp only [h, R]
    rw [hds, show Complex.digamma s =
      Complex.digamma (s + ((2 * j : ℕ) : ℂ)) -
        ∑ k ∈ Finset.range (2 * j - 1), (s + (k : ℂ))⁻¹ - (s - s₀)⁻¹ by
      linear_combination -hdig]
    field_simp [sub_ne_zero.mpr hss₀]; ring
  refine ⟨h, hh_an, hev, ?_⟩
  have hR_val : R s₀ = -(harmonic (2 * j - 1) : ℂ) := by
    dsimp only [R]
    rw [hs₀_eq, harmonic, ← Finset.sum_range_reflect]
    push_cast
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < 2 * j - 1 := Finset.mem_range.mp hk
    have hcast : -((2 * j - 1 : ℕ) : ℂ) + ((2 * j - 1 - 1 - k : ℕ) : ℂ) = -((k : ℂ) + 1) := by
      have h1 : 2 * j - 1 - 1 - k = 2 * j - (k + 2) := by omega
      rw [h1, Nat.cast_sub (by omega : 1 ≤ 2 * j), Nat.cast_sub (by omega : k + 2 ≤ 2 * j)]
      push_cast; ring
    rw [hcast, inv_neg]
  have hdig2j :
      Complex.digamma (2 * j) = (harmonic (2 * j - 1) : ℂ) - Real.eulerMascheroniConstant := by
    have h2j : (2 * j : ℂ) = ((2 * j - 1 : ℕ) : ℂ) + 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * j)]; push_cast; ring
    rw [h2j, Complex.digamma_nat_add_one]
  dsimp only [h]
  rw [hs₀_2j, Complex.digamma_one, hR_val, dslope_same, sub_self, add_zero, hdig2j]
  ring

/-- Punctured limit of `gammaZetaLogDeriv s + ζ(1 - 2j) / (s - (1 - 2j))` as $s \to 1 - 2j$
($j \ge 1$). -/
theorem tendsto_gammaZetaLogDeriv_one_sub_two_mul {j : ℕ} (hj : 1 ≤ j) :
    let s₀ : ℂ := 1 - 2 * (j : ℂ)
    Tendsto (fun s : ℂ ↦ gammaZetaLogDeriv s + riemannZeta s₀ / (s - s₀)) (𝓝[≠] s₀)
      (𝓝 (Complex.digamma (2 * j) * riemannZeta s₀)) := by
  obtain ⟨h, hh_an, hev, hval⟩ := exists_analyticAt_gammaZetaLogDeriv_one_sub_two_mul hj
  exact (hval ▸ hh_an.continuousAt.continuousWithinAt.tendsto).congr' hev.symm

/-- Regularity decomposition of $\psi(s)\zeta(s)$ at $s = 1$ matching `C_H_Zeta.tex` L895–902:
$\psi(s)\zeta(s) - \frac{\psi(1)}{s - 1}$ agrees on `𝓝[≠] 1` with an analytic function at $1$
whose $m$-th derivative at $1$ is
$\frac{\psi^{(m+1)}(1)}{m + 1} + \sum_{v=0}^m \binom{m}{v}(-1)^{m-v}\gamma(m - v)\psi^{(v)}(1)$.
-/
theorem exists_analyticAt_digamma_mul_riemannZeta_one :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun s : ℂ ↦ Complex.digamma s * riemannZeta s - Complex.digamma 1 / (s - 1)) =ᶠ[
        𝓝[≠] (1 : ℂ)] h ∧
      ∀ m : ℕ, iteratedDeriv m h 1 =
        Complex.polygamma (m + 1) 1 / ((m : ℂ) + 1) +
          ∑ v ∈ Finset.range (m + 1), (m.choose v : ℂ) * (-1 : ℂ) ^ (m - v) *
            stieltjesConst (m - v) 1 * Complex.polygamma v 1 := by
  let h : ℂ → ℂ := fun s ↦ dslope Complex.digamma 1 s + Complex.digamma s * riemannZeta₀ s
  have hdig1 : AnalyticAt ℂ Complex.digamma 1 := analyticAt_digamma_one
  have hzeta0_an : AnalyticAt ℂ riemannZeta₀ 1 := differentiable_riemannZeta₀.analyticAt 1
  have hh_an : AnalyticAt ℂ h 1 := (hdig1.dslope 1).add (hdig1.mul hzeta0_an)
  have hev : (fun s : ℂ ↦ Complex.digamma s * riemannZeta s - Complex.digamma 1 / (s - 1)) =ᶠ[
        𝓝[≠] (1 : ℂ)] h := by
    filter_upwards [self_mem_nhdsWithin] with s (hs1 : s ≠ 1)
    have hds :
        dslope Complex.digamma 1 s = (Complex.digamma s - Complex.digamma 1) / (s - 1) := by
      rw [dslope_of_ne _ hs1, slope_def_field, div_eq_mul_inv]
    dsimp only [h]; rw [riemannZeta_eq_inv_sub_add hs1, hds]; ring
  refine ⟨h, hh_an, hev, fun m ↦ ?_⟩
  have hds_m : iteratedDeriv m (dslope Complex.digamma 1) 1 =
      Complex.polygamma (m + 1) 1 / ((m : ℂ) + 1) := by
    rw [iteratedDeriv_dslope_self hdig1 m, Complex.polygamma_def]
  have hmul_m : iteratedDeriv m (fun s ↦ Complex.digamma s * riemannZeta₀ s) 1 =
      ∑ v ∈ Finset.range (m + 1), (m.choose v : ℂ) * (-1 : ℂ) ^ (m - v) *
        stieltjesConst (m - v) 1 * Complex.polygamma v 1 := by
    rw [iteratedDeriv_fun_mul hdig1.contDiffAt hzeta0_an.contDiffAt]
    have hreg_eq : riemannZeta₀ = hurwitzZetaReg 1 := (funext hurwitzZetaReg_one).symm
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hsign : (-1 : ℂ) ^ (m - v) * (-1 : ℂ) ^ (m - v) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [← Complex.polygamma_def, hreg_eq, stieltjesConst_def]
    calc (m.choose v : ℂ) * Complex.polygamma v 1 * iteratedDeriv (m - v) (hurwitzZetaReg 1) 1
        = (m.choose v : ℂ) * Complex.polygamma v 1 *
            (((-1 : ℂ) ^ (m - v) * (-1 : ℂ) ^ (m - v)) *
              iteratedDeriv (m - v) (hurwitzZetaReg 1) 1) := by rw [hsign, one_mul]
      _ = (m.choose v : ℂ) * (-1 : ℂ) ^ (m - v) *
            ((-1 : ℂ) ^ (m - v) * iteratedDeriv (m - v) (hurwitzZetaReg 1) 1) *
            Complex.polygamma v 1 := by ring
  rw [show h = fun s ↦ dslope Complex.digamma 1 s + Complex.digamma s * riemannZeta₀ s from rfl,
    iteratedDeriv_fun_add (f := dslope Complex.digamma 1)
      (g := fun s ↦ Complex.digamma s * riemannZeta₀ s)
      (hdig1.dslope 1).contDiffAt (hdig1.mul hzeta0_an).contDiffAt,
    hds_m, hmul_m]

/-- Regularity decomposition of `gammaZetaLogDeriv` at $s = 1$:
`gammaZetaLogDeriv s + (s - 1)⁻¹ ^ 2 - Complex.digamma 1 / (s - 1)` agrees on `𝓝[≠] 1` with an
analytic function at $1$ whose $m$-th derivative at $1$ is
$\frac{\psi^{(m+1)}(1)}{m+1} + \sum_{v=0}^m \binom{m}{v}(-1)^{m-v}\gamma(m-v)\psi^{(v)}(1)
+ (-1)^{m+1}\gamma(m+1)$. -/
theorem exists_analyticAt_gammaZetaLogDeriv_one :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun s : ℂ ↦ gammaZetaLogDeriv s + (s - 1)⁻¹ ^ 2 - Complex.digamma 1 / (s - 1)) =ᶠ[𝓝[≠]
        (1 : ℂ)] h ∧
      ∀ m : ℕ, iteratedDeriv m h 1 =
        Complex.polygamma (m + 1) 1 / ((m : ℂ) + 1) +
          (∑ v ∈ Finset.range (m + 1), (m.choose v : ℂ) * (-1 : ℂ) ^ (m - v) *
            stieltjesConst (m - v) 1 * Complex.polygamma v 1) +
          (-1 : ℂ) ^ (m + 1) * stieltjesConst (m + 1) 1 := by
  obtain ⟨h₀, hh₀_an, hev₀, hder₀⟩ := exists_analyticAt_digamma_mul_riemannZeta_one
  let h : ℂ → ℂ := fun s ↦ h₀ s + deriv riemannZeta₀ s
  have hzeta0_der_an : AnalyticAt ℂ (deriv riemannZeta₀) 1 :=
    (differentiable_riemannZeta₀.analyticAt 1).deriv
  have hev_ball : ∀ᶠ s in 𝓝[≠] (1 : ℂ), s ∈ Metric.ball (1 : ℂ) 1 \ {1} :=
    inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds (1 : ℂ) one_pos)) self_mem_nhdsWithin
  have hev :
      (fun s : ℂ ↦ gammaZetaLogDeriv s + (s - 1)⁻¹ ^ 2 - Complex.digamma 1 / (s - 1)) =ᶠ[
        𝓝[≠] (1 : ℂ)] h := by
    filter_upwards [hev₀, hev_ball] with s hzs ⟨hs_ball, hs1⟩
    have hsre : 0 < s.re := by
      have h1 : ‖s - 1‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hs_ball
      have h2 := Complex.abs_re_le_norm (s - 1)
      rw [Complex.sub_re, Complex.one_re] at h2
      linarith [(abs_lt.mp (h2.trans_lt h1)).1]
    have hsneg : ∀ n : ℕ, s ≠ -(n : ℂ) := fun n hn ↦ by
      have := congrArg Complex.re hn
      simp only [Complex.neg_re, Complex.natCast_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [gammaZetaLogDeriv_eq hs1 hsneg, deriv_riemannZeta_eq_neg_inv_sub_sq_add hs1]
    dsimp only [h]; rw [← hzs]; ring
  refine ⟨h, hh₀_an.add hzeta0_der_an, hev, fun m ↦ ?_⟩
  have hzeta0_m : iteratedDeriv m (deriv riemannZeta₀) 1 =
      (-1 : ℂ) ^ (m + 1) * stieltjesConst (m + 1) 1 := by
    have hreg_eq : riemannZeta₀ = hurwitzZetaReg 1 := (funext hurwitzZetaReg_one).symm
    rw [← iteratedDeriv_succ', hreg_eq, stieltjesConst_def]
    have hsign : (-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ (m + 1) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [← mul_assoc, hsign, one_mul]
  rw [show h = fun s ↦ h₀ s + deriv riemannZeta₀ s from rfl,
    iteratedDeriv_fun_add hh₀_an.contDiffAt hzeta0_der_an.contDiffAt, hder₀ m, hzeta0_m]

/-- Explicit `laurentCoeffAtOne` formula for `gammaZetaLogDeriv` at $s = 1$ with polar parts
$(-1, \psi(1))$. -/
theorem laurentCoeffAtOne_gammaZetaLogDeriv (m : ℕ) :
    laurentCoeffAtOne gammaZetaLogDeriv (-1) (Complex.digamma 1) m =
      (-1 : ℂ) ^ m *
        (Complex.polygamma (m + 1) 1 / ((m : ℂ) + 1) +
          (∑ v ∈ Finset.range (m + 1), (m.choose v : ℂ) * (-1 : ℂ) ^ (m - v) *
            stieltjesConst (m - v) 1 * Complex.polygamma v 1) +
          (-1 : ℂ) ^ (m + 1) * stieltjesConst (m + 1) 1) := by
  obtain ⟨h, hh_an, hev, hder⟩ := exists_analyticAt_gammaZetaLogDeriv_one
  have hev' :
      (fun z : ℂ ↦ gammaZetaLogDeriv z - (-1 : ℂ) / (z - 1) ^ 2 - Complex.digamma 1 / (z - 1)) =ᶠ[
        𝓝[≠] (1 : ℂ)] h := by
    filter_upwards [hev] with z hz; rw [← hz, inv_pow]; ring
  rw [laurentCoeffAtOne_eq_of_analyticAt m hh_an hev', hder m]

/-- Base value $g_0 = 1 / \Gamma(1) = 1$. -/
@[simp]
theorem invGammaDerivAtOne_zero : invGammaDerivAtOne 0 = 1 := by
  simp [invGammaDerivAtOne_def]

/-- First derivative $g_1 = \left.\frac{d}{ds}\frac{1}{\Gamma(s)}\right|_{s=1} = \gamma$. -/
@[simp]
theorem invGammaDerivAtOne_one : invGammaDerivAtOne 1 = (Real.eulerMascheroniConstant : ℂ) := by
  have h1 : ∀ n : ℕ, (1 : ℂ) ≠ -(n : ℂ) := fun n hn ↦ by
    have := congrArg Complex.re hn
    simp only [Complex.one_re, Complex.neg_re, Complex.natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [invGammaDerivAtOne_def, iteratedDeriv_one,
    deriv_fun_inv'' (Complex.differentiableAt_Gamma 1 h1)
      (by rw [Complex.Gamma_one]; exact one_ne_zero),
    Complex.hasDerivAt_Gamma_one.deriv, Complex.Gamma_one]
  simp

/-- Power series expansion of $1 / \Gamma(s)$ around $s = 1$ with Taylor coefficients
$g_m / m!$. -/
theorem invGammaDerivAtOne_hasFPowerSeriesAt :
    HasFPowerSeriesAt (fun s : ℂ ↦ (Complex.Gamma s)⁻¹)
      (FormalMultilinearSeries.ofScalars ℂ
        fun m ↦ invGammaDerivAtOne m / (m.factorial : ℂ)) 1 := by
  have h := analyticAt_hasFPowerSeriesAt_ofScalars
    (Complex.differentiable_one_div_Gamma.analyticAt 1)
  convert h using 2
  ext m
  rw [invGammaDerivAtOne_def]

/-- Global Taylor expansion of $1 / \Gamma(s)$ around $s = 1$. -/
theorem hasSum_inv_Gamma_taylor (s : ℂ) :
    HasSum (fun m : ℕ ↦ invGammaDerivAtOne m / (m.factorial : ℂ) * (s - 1) ^ m)
      (Complex.Gamma s)⁻¹ := by
  have h := Complex.hasSum_taylorSeries_of_entire Complex.differentiable_one_div_Gamma 1 s
  refine h.congr_fun fun m ↦ ?_
  rw [invGammaDerivAtOne_def, smul_eq_mul, smul_eq_mul, div_eq_mul_inv]
  ring

/-- Bridge between iterated derivatives of `Complex.digamma` and `Complex.polygamma`. -/
theorem iteratedDeriv_digamma_eq_polygamma (m : ℕ) (z : ℂ) :
    iteratedDeriv m Complex.digamma z = Complex.polygamma m z :=
  (Complex.polygamma_def m z).symm

end Papers.arxiv_2403_07123
