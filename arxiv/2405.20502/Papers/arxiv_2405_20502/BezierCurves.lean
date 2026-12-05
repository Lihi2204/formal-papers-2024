module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Serry, Haocheng Chang, Jun Liu,
   "Reach-Avoid Control Synthesis for a Quadrotor UAV with Formal Safety Guarantees",
   arXiv:2405.20502 (v1), https://arxiv.org/abs/2405.20502. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Convex.Combination

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Bézier Curves and Bernstein Polynomials

This module formalizes Section II-D (Bézier curves) of Mohamed Serry, Haocheng Chang, and Jun Liu,
*"Reach-Avoid Control Synthesis for a Quadrotor UAV with Formal Safety Guarantees"*,
arXiv:2405.20502v1, under standard Lean axioms:

1. **Bernstein basis polynomials**: standard binomial definition `bernsteinBasis`, non-negativity
   on $[0, 1]$, partition of unity `sum_bernsteinBasis`, endpoint values at $0$ and $1$, together
   with the printed factorial formula `bernsteinBasisPrinted` and its $N = 2$ counterexample
   `bernsteinBasisPrinted_counterexample`.
2. **Single-segment Bézier curves**: `bezierCurve`, endpoint interpolation `bezierCurve_zero` and
   `bezierCurve_end`, convex-hull containment `bezierCurve_mem_convexHull`, smoothness
   `contDiff_bezierCurve`, and explicit first through fourth derivative Bézier control-point
   identities.

## Main declarations

- `bernsteinBasis`, `bernsteinBasisPrinted`, `bernsteinBasisPrinted_counterexample`,
  `sum_bernsteinBasis`
- `bezierCurve`, `bezierCurve_zero`, `bezierCurve_end`, `bezierCurve_mem_convexHull`,
  `contDiff_bezierCurve`
- `hasDerivAt_bezierCurve_succ`, `hasDerivAt_bezierCurve`, `hasDerivAt_bezierCurve_deriv1`,
  `hasDerivAt_bezierCurve_deriv2`, `hasDerivAt_bezierCurve_deriv3`

## Source correspondence

- Section II-D (`\label{sec:BezierCurveDef}`, lines 327–355): Bernstein basis polynomials, Bézier
  curves, endpoint interpolation, convex-hull containment, and 1st–4th derivative formulas.

## Formalization Notes

- In Section II-D (line 335 of `arXiv:2405.20502v1`), the Bernstein basis polynomial is printed as
  $\mathfrak{b}_{i,N}(\bar{t}) := \frac{i!}{(N-i)!}\bar{t}^i(1-\bar{t})^{N-i}$ instead of
  $\binom{N}{i}\bar{t}^i(1-\bar{t})^{N-i} = \frac{N!}{i!(N-i)!}\bar{t}^i(1-\bar{t})^{N-i}$. For
  $N = 2$, the printed formula fails both endpoint interpolation and partition of unity
  (`bernsteinBasisPrinted_counterexample`). All Bézier curve theorems use `bernsteinBasis`.
-/

public section

namespace Papers.arxiv_2405_20502

open Set

section BezierCurves

variable {n : Type*}

/-- The standard degree-$N$ Bernstein basis polynomial
$\mathfrak{b}_{i,N}(\bar{t}) = \binom{N}{i} \bar{t}^i (1 - \bar{t})^{N - i}$. -/
def bernsteinBasis (N i : ℕ) (t : ℝ) : ℝ :=
  (Nat.choose N i : ℝ) * t ^ i * (1 - t) ^ (N - i)

theorem bernsteinBasis_def (N i : ℕ) (t : ℝ) :
    bernsteinBasis N i t = (Nat.choose N i : ℝ) * t ^ i * (1 - t) ^ (N - i) := by rfl

/-- The formula printed on line 335 of `arXiv:2405.20502v1`:
$\frac{i!}{(N-i)!}\bar{t}^i(1-\bar{t})^{N-i}$, omitting $N!$ and inverting $i!$. -/
noncomputable def bernsteinBasisPrinted (N i : ℕ) (t : ℝ) : ℝ :=
  ((Nat.factorial i : ℝ) / (Nat.factorial (N - i) : ℝ)) * t ^ i * (1 - t) ^ (N - i)

theorem bernsteinBasisPrinted_def (N i : ℕ) (t : ℝ) :
    bernsteinBasisPrinted N i t =
      ((Nat.factorial i : ℝ) / (Nat.factorial (N - i) : ℝ)) * t ^ i * (1 - t) ^ (N - i) := by rfl

/-- Counterexample for $N = 2$ showing that `bernsteinBasisPrinted` does not satisfy partition of
unity $\sum_{i=0}^N \mathfrak{b}_{i,N}(\bar{t}) = 1$ at $\bar{t} = 1/2$ or endpoint interpolation
$\mathfrak{b}_{0,N}(0) = 1$, $\mathfrak{b}_{N,N}(1) = 1$. -/
theorem bernsteinBasisPrinted_counterexample :
    (∑ i ∈ Finset.range 3, bernsteinBasisPrinted 2 i (1 / 2)) ≠ 1 ∧
      bernsteinBasisPrinted 2 0 0 ≠ 1 ∧
      bernsteinBasisPrinted 2 2 1 ≠ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [bernsteinBasisPrinted_def, Finset.sum_range_succ, Nat.factorial]; norm_num
  · simp [bernsteinBasisPrinted_def, Nat.factorial]
  · simp [bernsteinBasisPrinted_def, Nat.factorial]

/-- Smoothness of each Bernstein basis polynomial on $\mathbb{R}$. -/
theorem contDiff_bernsteinBasis (N i : ℕ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (bernsteinBasis N i) := by
  have hfun : bernsteinBasis N i = fun t : ℝ ↦ (Nat.choose N i : ℝ) * t ^ i * (1 - t) ^ (N - i) :=
    funext (bernsteinBasis_def N i)
  rw [hfun]
  fun_prop

/-- Non-negativity of the Bernstein basis polynomials on $[0, 1]$. -/
theorem bernsteinBasis_nonneg {N i : ℕ} {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    0 ≤ bernsteinBasis N i t := by
  rw [bernsteinBasis_def]
  have h1 : 0 ≤ (Nat.choose N i : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ t ^ i := pow_nonneg ht.1 i
  have h3 : 0 ≤ (1 - t) ^ (N - i) := pow_nonneg (sub_nonneg.mpr ht.2) (N - i)
  positivity

/-- Partition of unity for the Bernstein basis polynomials:
$\sum_{i=0}^N \mathfrak{b}_{i,N}(\bar{t}) = 1$ for all $\bar{t} \in \mathbb{R}$. -/
theorem sum_bernsteinBasis (N : ℕ) (t : ℝ) :
    ∑ i ∈ Finset.range (N + 1), bernsteinBasis N i t = 1 := by
  have hbinom := add_pow t (1 - t) N
  rw [add_sub_cancel, one_pow] at hbinom
  rw [hbinom]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [bernsteinBasis_def]; ring

@[simp] theorem bernsteinBasis_at_zero (N i : ℕ) :
    bernsteinBasis N i 0 = if i = 0 then 1 else 0 := by
  rw [bernsteinBasis_def]
  rcases eq_or_ne i 0 with rfl | hi
  · simp
  · simp [zero_pow hi, hi]

@[simp] theorem bernsteinBasis_at_one (N : ℕ) {i : ℕ} (hi : i ≤ N) :
    bernsteinBasis N i 1 = if i = N then 1 else 0 := by
  rw [bernsteinBasis_def]
  rcases eq_or_lt_of_le hi with rfl | hlt
  · simp
  · have hsub : N - i ≠ 0 := Nat.sub_ne_zero_of_lt hlt
    simp [zero_pow hsub, hlt.ne]

/-- An $n$-dimensional degree-$N$ Bézier curve on $[0, T]$ with control points
$c_0, \ldots, c_N \in \mathbb{R}^n$:
$\mathfrak{B}(t) = \sum_{i=0}^N \mathfrak{b}_{i,N}(t / T) c_i$. -/
noncomputable def bezierCurve (N : ℕ) (T : ℝ) (c : ℕ → n → ℝ) (t : ℝ) : n → ℝ :=
  ∑ i ∈ Finset.range (N + 1), bernsteinBasis N i (t / T) • c i

theorem bezierCurve_def (N : ℕ) (T : ℝ) (c : ℕ → n → ℝ) (t : ℝ) :
    bezierCurve N T c t = ∑ i ∈ Finset.range (N + 1), bernsteinBasis N i (t / T) • c i := by rfl

@[simp, grind =] theorem bezierCurve_apply (N : ℕ) (T : ℝ) (c : ℕ → n → ℝ) (t : ℝ) (j : n) :
    bezierCurve N T c t j = ∑ i ∈ Finset.range (N + 1), bernsteinBasis N i (t / T) * c i j := by
  simp [bezierCurve_def, Finset.sum_apply]

/-- Smoothness of a Bézier curve of arbitrary order on $\mathbb{R}$. -/
theorem contDiff_bezierCurve [Fintype n] (N : ℕ) (T : ℝ) (c : ℕ → n → ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (bezierCurve N T c) := by
  rw [contDiff_pi]
  intro j
  have hfun : (fun t ↦ bezierCurve N T c t j) =
      fun t ↦ ∑ i ∈ Finset.range (N + 1), bernsteinBasis N i (t / T) * c i j :=
    funext fun t ↦ bezierCurve_apply N T c t j
  rw [hfun]
  refine ContDiff.sum fun i _ ↦ ?_
  exact ((contDiff_bernsteinBasis N i).comp (contDiff_id.div_const T)).mul contDiff_const

/-- Initial endpoint interpolation of a Bézier curve: $\mathfrak{B}(0) = \mathfrak{c}^0$. -/
@[simp] theorem bezierCurve_zero (N : ℕ) (T : ℝ) (c : ℕ → n → ℝ) :
    bezierCurve N T c 0 = c 0 := by simp [bezierCurve_def]

/-- Terminal endpoint interpolation of a Bézier curve: $\mathfrak{B}(T) = \mathfrak{c}^N$
for $T \neq 0$. -/
theorem bezierCurve_end (N : ℕ) {T : ℝ} (hT : T ≠ 0) (c : ℕ → n → ℝ) :
    bezierCurve N T c T = c N := by
  rw [bezierCurve_def, div_self hT]
  have hcongr :
      ∑ i ∈ Finset.range (N + 1), bernsteinBasis N i 1 • c i =
        ∑ i ∈ Finset.range (N + 1), (if i = N then (1 : ℝ) else 0) • c i :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [bernsteinBasis_at_one N (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  rw [hcongr]; simp

/-- Convex-hull containment of a Bézier curve: for $T > 0$ and $t \in [0, T]$,
$\mathfrak{B}(t) \in \mathrm{conv}(\mathfrak{c}^0, \ldots, \mathfrak{c}^N)$. -/
theorem bezierCurve_mem_convexHull (N : ℕ) {T : ℝ} (hT : 0 < T) (c : ℕ → n → ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    bezierCurve N T c t ∈ convexHull ℝ (c '' ↑(Finset.range (N + 1))) := by
  have htbar : t / T ∈ Set.Icc 0 1 := ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩
  rw [bezierCurve_def]
  have hcm : (Finset.range (N + 1)).centerMass (fun i ↦ bernsteinBasis N i (t / T)) c =
      ∑ i ∈ Finset.range (N + 1), bernsteinBasis N i (t / T) • c i := by
    simp [Finset.centerMass, sum_bernsteinBasis]
  rw [← hcm]
  exact (Finset.range (N + 1)).centerMass_mem_convexHull
    (fun i _ ↦ bernsteinBasis_nonneg htbar)
    (by rw [sum_bernsteinBasis]; exact zero_lt_one)
    (fun i hi ↦ Set.mem_image_of_mem c hi)

private lemma hasDerivAt_bernsteinBasis (M i : ℕ) (s : ℝ) :
    HasDerivAt (bernsteinBasis M i)
      ((Nat.choose M i : ℝ) * ((i : ℝ) * s ^ (i - 1)) * (1 - s) ^ (M - i) -
        (Nat.choose M i : ℝ) * s ^ i * (((M - i : ℕ) : ℝ) * (1 - s) ^ (M - i - 1))) s := by
  have hfun : bernsteinBasis M i = fun x : ℝ ↦ (Nat.choose M i : ℝ) * x ^ i * (1 - x) ^ (M - i) :=
    funext (bernsteinBasis_def M i)
  rw [hfun]
  have h1 : HasDerivAt (fun x : ℝ ↦ (Nat.choose M i : ℝ) * x ^ i)
      ((Nat.choose M i : ℝ) * ((i : ℝ) * s ^ (i - 1))) s :=
    (hasDerivAt_pow i s).const_mul (Nat.choose M i : ℝ)
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (M - i))
      (-(((M - i : ℕ) : ℝ) * (1 - s) ^ (M - i - 1))) s := by
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := by
      simpa using (hasDerivAt_id' s).const_sub (1 : ℝ)
    exact ((hasDerivAt_pow (M - i) (1 - s)).comp s hsub).congr_deriv (by ring)
  exact (h1.mul h2).congr_deriv (by ring)

/-- Master single-step derivative theorem for a degree-$(N+1)$ Bézier curve:
$\frac{d}{dt}\mathfrak{B}_{N+1}(t; c) =
\mathfrak{B}_N\left(t; i \mapsto \frac{N+1}{T}(c_{i+1} - c_i)\right)$. -/
theorem hasDerivAt_bezierCurve_succ (N : ℕ) (T : ℝ) (c : ℕ → n → ℝ) (t : ℝ) :
    HasDerivAt (bezierCurve (N + 1) T c)
      (bezierCurve N T (fun i ↦ ((N + 1 : ℝ) / T) • (c (i + 1) - c i)) t) t := by
  rw [hasDerivAt_pi]
  intro j
  have hcurve : (fun u ↦ bezierCurve (N + 1) T c u j) =
      fun u ↦ ∑ i ∈ Finset.range (N + 2), bernsteinBasis (N + 1) i (u / T) * c i j :=
    funext fun u ↦ bezierCurve_apply (N + 1) T c u j
  rw [hcurve, bezierCurve_apply]
  set s : ℝ := t / T
  have hdiv : HasDerivAt (fun u : ℝ ↦ u / T) (1 / T) t := (hasDerivAt_id' t).div_const T
  have hterm : ∀ i ∈ Finset.range (N + 2),
      HasDerivAt (fun u : ℝ ↦ bernsteinBasis (N + 1) i (u / T) * c i j)
        (((Nat.choose (N + 1) i : ℝ) * ((i : ℝ) * s ^ (i - 1)) * (1 - s) ^ (N + 1 - i) -
          (Nat.choose (N + 1) i : ℝ) * s ^ i *
            (((N + 1 - i : ℕ) : ℝ) * (1 - s) ^ (N + 1 - i - 1))) * (1 / T) * c i j) t := by
    intro i _
    have hc : HasDerivAt (fun u : ℝ ↦ bernsteinBasis (N + 1) i (u / T))
        (((Nat.choose (N + 1) i : ℝ) * ((i : ℝ) * s ^ (i - 1)) * (1 - s) ^ (N + 1 - i) -
          (Nat.choose (N + 1) i : ℝ) * s ^ i *
            (((N + 1 - i : ℕ) : ℝ) * (1 - s) ^ (N + 1 - i - 1))) * (1 / T)) t := by
      simpa only [Function.comp_def] using (hasDerivAt_bernsteinBasis (N + 1) i s).comp t hdiv
    exact hc.mul_const (c i j)
  refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
  have hsplit :
      (∑ i ∈ Finset.range (N + 2),
        (((Nat.choose (N + 1) i : ℝ) * ((i : ℝ) * s ^ (i - 1)) * (1 - s) ^ (N + 1 - i) -
          (Nat.choose (N + 1) i : ℝ) * s ^ i *
            (((N + 1 - i : ℕ) : ℝ) * (1 - s) ^ (N + 1 - i - 1))) * (1 / T) * c i j)) =
      (∑ i ∈ Finset.range (N + 2),
        (Nat.choose (N + 1) i : ℝ) * ((i : ℝ) * s ^ (i - 1)) * (1 - s) ^ (N + 1 - i) *
          (1 / T) * c i j) -
      (∑ i ∈ Finset.range (N + 2),
        (Nat.choose (N + 1) i : ℝ) * s ^ i *
          (((N + 1 - i : ℕ) : ℝ) * (1 - s) ^ (N + 1 - i - 1)) * (1 / T) * c i j) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit]
  have hsum1 :
      (∑ i ∈ Finset.range (N + 2),
        (Nat.choose (N + 1) i : ℝ) * ((i : ℝ) * s ^ (i - 1)) * (1 - s) ^ (N + 1 - i) *
          (1 / T) * c i j) =
      ∑ i ∈ Finset.range (N + 1),
        (N + 1 : ℝ) * bernsteinBasis N i s * (1 / T) * c (i + 1) j := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hch : (Nat.choose (N + 1) (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) =
        ((N + 1 : ℕ) : ℝ) * (Nat.choose N i : ℝ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq N i).symm
    have hpow_i : i + 1 - 1 = i := by omega
    rw [hpow_i]
    simp only [Nat.succ_sub_succ_eq_sub, bernsteinBasis_def]
    calc (Nat.choose (N + 1) (i + 1) : ℝ) * (((i + 1 : ℕ) : ℝ) * s ^ i) *
          (1 - s) ^ (N - i) * (1 / T) * c (i + 1) j
        = ((Nat.choose (N + 1) (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ)) *
            s ^ i * (1 - s) ^ (N - i) * (1 / T) * c (i + 1) j := by ring
      _ = ((N + 1 : ℕ) : ℝ) * (Nat.choose N i : ℝ) *
            s ^ i * (1 - s) ^ (N - i) * (1 / T) * c (i + 1) j := by rw [hch]
      _ = (N + 1 : ℝ) * ((Nat.choose N i : ℝ) * s ^ i * (1 - s) ^ (N - i)) *
            (1 / T) * c (i + 1) j := by push_cast; ring
  have hsum2 :
      (∑ i ∈ Finset.range (N + 2),
        (Nat.choose (N + 1) i : ℝ) * s ^ i *
          (((N + 1 - i : ℕ) : ℝ) * (1 - s) ^ (N + 1 - i - 1)) * (1 / T) * c i j) =
      ∑ i ∈ Finset.range (N + 1),
        (N + 1 : ℝ) * bernsteinBasis N i s * (1 / T) * c i j := by
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hch : (Nat.choose (N + 1) i : ℝ) * ((N + 1 - i : ℕ) : ℝ) =
        ((N + 1 : ℕ) : ℝ) * (Nat.choose N i : ℝ) := by
      have hnat := (Nat.choose_mul_succ_eq N i).symm
      rw [Nat.mul_comm (N.choose i) (N + 1)] at hnat
      exact_mod_cast hnat
    have hpow : N + 1 - i - 1 = N - i := by omega
    rw [hpow, bernsteinBasis_def]
    calc (Nat.choose (N + 1) i : ℝ) * s ^ i *
          (((N + 1 - i : ℕ) : ℝ) * (1 - s) ^ (N - i)) * (1 / T) * c i j
        = ((Nat.choose (N + 1) i : ℝ) * ((N + 1 - i : ℕ) : ℝ)) *
            s ^ i * (1 - s) ^ (N - i) * (1 / T) * c i j := by ring
      _ = ((N + 1 : ℕ) : ℝ) * (Nat.choose N i : ℝ) *
            s ^ i * (1 - s) ^ (N - i) * (1 / T) * c i j := by rw [hch]
      _ = (N + 1 : ℝ) * ((Nat.choose N i : ℝ) * s ^ i * (1 - s) ^ (N - i)) *
            (1 / T) * c i j := by push_cast; ring
  rw [hsum1, hsum2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, s]; ring

/-- First derivative of a degree-$N$ Bézier curve ($N \ge 1$):
$\dot{\mathfrak{B}}(t) = \sum_{i=0}^{N-1} \frac{N}{T}(\mathfrak{c}^{i+1} - \mathfrak{c}^i)
\mathfrak{b}_{i, N-1}(t / T)$. -/
theorem hasDerivAt_bezierCurve {N : ℕ} (hN : 1 ≤ N) (T : ℝ) (c : ℕ → n → ℝ) (t : ℝ) :
    HasDerivAt (bezierCurve N T c)
      (∑ i ∈ Finset.range N,
        (((N : ℝ) / T) * bernsteinBasis (N - 1) i (t / T)) • (c (i + 1) - c i)) t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  convert hasDerivAt_bezierCurve_succ k T c t using 1
  simp only [bezierCurve_def, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, mul_comm]

/-- Second derivative of a degree-$N$ Bézier curve ($N \ge 2$):
$\ddot{\mathfrak{B}}(t) = \sum_{i=0}^{N-2} \frac{N(N-1)}{T^2}
(\mathfrak{c}^{i+2} - 2\mathfrak{c}^{i+1} + \mathfrak{c}^i)
\mathfrak{b}_{i, N-2}(t / T)$. -/
theorem hasDerivAt_bezierCurve_deriv1 {N : ℕ} (hN : 2 ≤ N) (T : ℝ) (c : ℕ → n → ℝ) (t : ℝ) :
    HasDerivAt
      (fun s ↦ ∑ i ∈ Finset.range N,
        (((N : ℝ) / T) * bernsteinBasis (N - 1) i (s / T)) • (c (i + 1) - c i))
      (∑ i ∈ Finset.range (N - 1),
        (((N : ℝ) * ((N : ℝ) - 1) / T ^ 2) * bernsteinBasis (N - 2) i (t / T)) •
          (c (i + 2) - (2 : ℝ) • c (i + 1) + c i)) t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  let c1 : ℕ → n → ℝ := fun i ↦ ((k + 2 : ℕ) / T : ℝ) • (c (i + 1) - c i)
  have hsub1 : k + 2 - 1 = k + 1 := by omega
  have hfun : (fun s ↦ ∑ i ∈ Finset.range (k + 2),
      ((((k + 2 : ℕ) : ℝ) / T) * bernsteinBasis (k + 2 - 1) i (s / T)) • (c (i + 1) - c i)) =
      bezierCurve (k + 1) T c1 := by
    ext s j; rw [hsub1]
    simp only [bezierCurve_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, c1]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hfun]
  convert hasDerivAt_bezierCurve_succ k T c1 t using 1
  ext j; rw [hsub1]
  simp only [bezierCurve_apply, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
    smul_eq_mul, c1, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast; ring

/-- Third derivative of a degree-$N$ Bézier curve ($N \ge 3$):
$\dddot{\mathfrak{B}}(t) = \sum_{i=0}^{N-3} \frac{N(N-1)(N-2)}{T^3}
(\mathfrak{c}^{i+3} - 3\mathfrak{c}^{i+2} + 3\mathfrak{c}^{i+1} - \mathfrak{c}^i)
\mathfrak{b}_{i, N-3}(t / T)$. -/
theorem hasDerivAt_bezierCurve_deriv2 {N : ℕ} (hN : 3 ≤ N) (T : ℝ) (c : ℕ → n → ℝ) (t : ℝ) :
    HasDerivAt
      (fun s ↦ ∑ i ∈ Finset.range (N - 1),
        (((N : ℝ) * ((N : ℝ) - 1) / T ^ 2) * bernsteinBasis (N - 2) i (s / T)) •
          (c (i + 2) - (2 : ℝ) • c (i + 1) + c i))
      (∑ i ∈ Finset.range (N - 2),
        (((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) / T ^ 3) *
          bernsteinBasis (N - 3) i (t / T)) •
          (c (i + 3) - (3 : ℝ) • c (i + 2) + (3 : ℝ) • c (i + 1) - c i)) t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  let c2 : ℕ → n → ℝ := fun i ↦
    (((k + 3 : ℕ) : ℝ) * (((k + 3 : ℕ) : ℝ) - 1) / T ^ 2) •
      (c (i + 2) - (2 : ℝ) • c (i + 1) + c i)
  have hsub1 : k + 3 - 1 = k + 2 := by omega
  have hsub2 : k + 3 - 2 = k + 1 := by omega
  have hfun : (fun s ↦ ∑ i ∈ Finset.range (k + 3 - 1),
      ((((k + 3 : ℕ) : ℝ) * (((k + 3 : ℕ) : ℝ) - 1) / T ^ 2) *
        bernsteinBasis (k + 3 - 2) i (s / T)) •
        (c (i + 2) - (2 : ℝ) • c (i + 1) + c i)) =
      bezierCurve (k + 1) T c2 := by
    ext s j; rw [hsub1, hsub2]
    simp only [bezierCurve_apply, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
      smul_eq_mul, c2]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hfun]
  convert hasDerivAt_bezierCurve_succ k T c2 t using 1
  ext j; rw [hsub2]
  simp only [bezierCurve_apply, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
    smul_eq_mul, c2, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hidx1 : i + 1 + 2 = i + 3 := by omega
  have hidx2 : i + 1 + 1 = i + 2 := by omega
  rw [hidx1, hidx2]; push_cast; ring

/-- Fourth derivative of a degree-$N$ Bézier curve ($N \ge 4$):
$\ddddot{\mathfrak{B}}(t) = \sum_{i=0}^{N-4} \frac{N(N-1)(N-2)(N-3)}{T^4}
(\mathfrak{c}^{i+4} - 4\mathfrak{c}^{i+3} + 6\mathfrak{c}^{i+2} - 4\mathfrak{c}^{i+1} +
\mathfrak{c}^i) \mathfrak{b}_{i, N-4}(t / T)$. -/
theorem hasDerivAt_bezierCurve_deriv3 {N : ℕ} (hN : 4 ≤ N) (T : ℝ) (c : ℕ → n → ℝ) (t : ℝ) :
    HasDerivAt
      (fun s ↦ ∑ i ∈ Finset.range (N - 2),
        (((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) / T ^ 3) *
          bernsteinBasis (N - 3) i (s / T)) •
          (c (i + 3) - (3 : ℝ) • c (i + 2) + (3 : ℝ) • c (i + 1) - c i))
      (∑ i ∈ Finset.range (N - 3),
        (((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3) / T ^ 4) *
          bernsteinBasis (N - 4) i (t / T)) •
          (c (i + 4) - (4 : ℝ) • c (i + 3) + (6 : ℝ) • c (i + 2) -
            (4 : ℝ) • c (i + 1) + c i)) t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  let c3 : ℕ → n → ℝ := fun i ↦
    (((k + 4 : ℕ) : ℝ) * (((k + 4 : ℕ) : ℝ) - 1) * (((k + 4 : ℕ) : ℝ) - 2) / T ^ 3) •
      (c (i + 3) - (3 : ℝ) • c (i + 2) + (3 : ℝ) • c (i + 1) - c i)
  have hsub2 : k + 4 - 2 = k + 2 := by omega
  have hsub3 : k + 4 - 3 = k + 1 := by omega
  have hfun : (fun s ↦ ∑ i ∈ Finset.range (k + 4 - 2),
      ((((k + 4 : ℕ) : ℝ) * (((k + 4 : ℕ) : ℝ) - 1) * (((k + 4 : ℕ) : ℝ) - 2) / T ^ 3) *
        bernsteinBasis (k + 4 - 3) i (s / T)) •
        (c (i + 3) - (3 : ℝ) • c (i + 2) + (3 : ℝ) • c (i + 1) - c i)) =
      bezierCurve (k + 1) T c3 := by
    ext s j; rw [hsub2, hsub3]
    simp only [bezierCurve_apply, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
      smul_eq_mul, c3]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hfun]
  convert hasDerivAt_bezierCurve_succ k T c3 t using 1
  ext j; rw [hsub3]
  simp only [bezierCurve_apply, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
    smul_eq_mul, c3, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hidx1 : i + 1 + 3 = i + 4 := by omega
  have hidx2 : i + 1 + 2 = i + 3 := by omega
  have hidx3 : i + 1 + 1 = i + 2 := by omega
  rw [hidx1, hidx2, hidx3]; push_cast; ring

end BezierCurves

end Papers.arxiv_2405_20502
