module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi Gu, Zhengchun Zhou, Pingzhi Fan, Avik
   Ranjan Adhikary, Zilong Liu, "Oversampled Low Ambiguity Zone Sequences for Channel Estimation
   over Doubly Selective Channels", arXiv:2409.17707 (v1), https://arxiv.org/abs/2409.17707v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import PaperLib.LinearAlgebra.Matrix.Spark
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Periodic Correlation, Ambiguity Functions, and Oversampled Ambiguity Zones

This module formalizes the sequence algebra, periodic correlation and ambiguity functions,
integrated sidelobe level (ISL) metrics, zero/low correlation and ambiguity zone predicates, and
the oversampled ambiguity function (O-AF) with its structural properties from Sections II, II.A,
II.B, and IV.A of Zhi Gu, Zhengchun Zhou, Pingzhi Fan, Avik Ranjan Adhikary, and Zilong Liu,
*Oversampled Low Ambiguity Zone Sequences for Channel Estimation over Doubly Selective Channels*
(`arXiv:2409.17707v1`).

## Main declarations

* `Papers.arxiv_2409_17707.cyclicIdx`, `cyclicShiftEquiv`, `cyclicShift`, `cyclicLeftShift`:
  modular index $\lfloor n \rfloor_N \in \mathrm{Fin}\,N$ and right/left cyclic shift operators
  $S^\tau(\mathbf{a})$ and $S^{-\tau}(\mathbf{a})$.
* `Papers.arxiv_2409_17707.zetaPow`, `fourierMatrix`, `fourierMatrix_conjTranspose_mul_self`:
  fractional root-of-unity power $\zeta_N^x = e^{2\pi i x / N}$ and the $N \times N$ unitary
  Fourier matrix $\mathbf{F}_N$ satisfying $\mathbf{F}_N^\mathrm{H} \mathbf{F}_N = \mathbf{I}_N$.
* `Papers.arxiv_2409_17707.hadamardVec`, `elemDivVec`, `seqMean`, `complexPhase`, `unitPhase`,
  `seqInner`, `seqEnergy`, `IsUnimodular`, `dopplerVec`: elementwise sequence operations, inner
  product $\langle \mathbf{a}, \mathbf{b} \rangle$, energy, unimodularity, and Doppler steering
  vector $\mathbf{f} = [1, \zeta_N^f, \ldots, \zeta_N^{f(N-1)}]^\mathrm{T}$.
* `Papers.arxiv_2409_17707.pccf`, `pacf`, `pcaf`, `paaf`: periodic cross/auto-correlation
  functions $\phi_{\mathbf{a},\mathbf{b}}(\tau)$, $\phi_{\mathbf{a}}(\tau)$ and periodic
  cross/auto-ambiguity functions $AF_{\mathbf{a},\mathbf{b}}(\tau, f)$, $AF_{\mathbf{a}}(\tau, f)$.
* `Papers.arxiv_2409_17707.islCorr`, `islAF`, `IsZCZ`, `IsZAZ`, `IsLCZ`, `IsLAZ`: integrated
  sidelobe levels $\mathrm{ISL}_\phi(\mathbf{a}; Z)$ and
  $\mathrm{ISL}_{AF}(\mathbf{a}; Z \times F_r)$ and the corresponding zero/low zone predicates.
* `Papers.arxiv_2409_17707.opcaf`, `opaaf`: oversampled periodic cross/auto-ambiguity functions
  $\widetilde{AF}_{\mathbf{a},\mathbf{b}}(\tau, f)$ and $\widetilde{AF}_{\mathbf{a}}(\tau, f)$ for
  integer delay $\tau \in \mathbb{Z}$ and continuous Doppler shift $f \in \mathbb{R}$.
* `Papers.arxiv_2409_17707.sum_paaf_norm_sq`, `IsUnimodular.sum_paaf_norm_sq`,
  `integral_opaaf_norm_sq`, `IsUnimodular.integral_opaaf_norm_sq`,
  `sum_integral_opaaf_norm_sq`, `IsUnimodular.sum_integral_opaaf_norm_sq`: discrete and continuous
  constant-volume identities $\sum_{\tau=0}^{N-1}\sum_{f=0}^{N-1} |AF_{\mathbf{a}}(\tau, f)|^2 =
  N^3$ and $\sum_{\tau=0}^{N-1} \int_0^N |\widetilde{AF}_{\mathbf{a}}(\tau, f)|^2\,\mathrm{d}f =
  N^3$ for unimodular sequences.
* `Papers.arxiv_2409_17707.IsUnimodular.opaaf_zero_left_eq`,
  `IsUnimodular.norm_opaaf_zero_left`, `erratum_remark3_zero_delay_signed_counterexample`:
  Dirichlet-kernel evaluation of $\widetilde{AF}_{\mathbf{a}}(0, f)$ for unimodular sequences,
  the corrected magnitude identity $|\widetilde{AF}_{\mathbf{a}}(0, f)| =
  |\sin(f\pi)/\sin(f\pi/N)|$, and a counterexample to the unguarded signed ratio at $N = 2$,
  $f = 3/2$.
* `Papers.arxiv_2409_17707.delayZone`, `islOAF`, `IsOZAZ`, `IsOLAZ`, `IsOZAZ.isZCZ`,
  `IsUnimodular.not_isOZAZ`, `IsUnimodular.islOAF_pos`:
  oversampled ISL functional $\mathrm{ISL}_{\widetilde{AF}}(\mathbf{a}; Z \times F_r)$,
  oversampled zero/low ambiguity zone predicates, implication to ZCZ for $F_r > 0$, and
  unimodular impossibility of nontrivial O-ZAZ ($Z \ge 1, F_r > 0$).

## Source correspondence

* Section II, Notations (lines 397--421): `cyclicIdx`, `cyclicShift`, `cyclicLeftShift`,
  `zetaPow`, `fourierMatrix`, `hadamardVec`, `elemDivVec`, `seqMean`, `complexPhase`,
  `unitPhase`, `seqInner`, `seqEnergy`, `IsUnimodular`.
* Section II, Equations (1)--(2):
  `pccf`, `pacf`, `pccf_eq_seqInner`, `pcaf`, `paaf`, `pcaf_eq_seqInner`.
* Section II.A, Definitions 1--3: `islCorr`, `islAF`, `IsZCZ`, `IsZAZ`, `IsLCZ`,
  `IsLAZ`.
* Section IV.A, Definition 4: `opcaf`, `opaaf`, `opcaf_eq_seqInner`.
* Section IV.A, Remark 3 (lines 696--705): `opcaf_intCast`, `opaaf_intCast`,
  `opcaf_add_mul_length`, `opaaf_add_mul_length`, `sum_paaf_norm_sq`,
  `IsUnimodular.sum_paaf_norm_sq`, `sum_integral_opaaf_norm_sq`,
  `IsUnimodular.sum_integral_opaaf_norm_sq`, `IsUnimodular.opaaf_zero_left_eq`,
  `IsUnimodular.norm_opaaf_zero_left`.
* Section IV.A, Definitions 5--6: `delayZone`, `islOAF`, `IsOZAZ`, `IsOLAZ`.

## Formalization notes

* In Section IV.A, Remark 3, bullet 4 (line 703), the paper writes
  $|\widetilde{AF}_{\mathbf{a}}(0, f)| = \frac{\sin(f\pi)}{\sin(f\pi/N)}$ without absolute value
  bars on the right-hand side. While the left-hand side is a modulus and therefore nonnegative,
  the ratio $\frac{\sin(f\pi)}{\sin(f\pi/N)}$ can be strictly negative (for instance when $N = 2$
  and $f = 3/2$, where $\sin(3\pi/2)/\sin(3\pi/4) = -\sqrt{2} < 0$; see
  `erratum_remark3_zero_delay_signed_counterexample`). The sharp identity valid for all
  $f \in \mathbb{R}$ with $\sin(f\pi/N) \neq 0$ is
  $|\widetilde{AF}_{\mathbf{a}}(0, f)| = \left|\frac{\sin(f\pi)}{\sin(f\pi/N)}\right|$
  (`IsUnimodular.norm_opaaf_zero_left`), which reduces to the unbarred formula whenever the ratio
  is nonnegative (`IsUnimodular.norm_opaaf_zero_left_of_nonneg`).

All proofs in this module are complete and verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2409_17707

open scoped BigOperators Matrix

/-! ### Section II: Modular Indexing and Cyclic Shifts -/

/-- The modular reduction $\lfloor n \rfloor_N = n \bmod N$ of an integer index $n \in \mathbb{Z}$
into $\mathrm{Fin}\,N$ for a positive sequence length $N$. -/
@[expose] def cyclicIdx (N : ℕ) [NeZero N] (n : ℤ) : Fin N :=
  ⟨(n : ZMod N).val, by exact ZMod.val_lt (n : ZMod N)⟩

/-- Definitional unfolding of `cyclicIdx`. -/
theorem cyclicIdx_def (N : ℕ) [NeZero N] (n : ℤ) :
    cyclicIdx N n = ⟨(n : ZMod N).val, ZMod.val_lt (n : ZMod N)⟩ := by rfl

/-- The underlying natural number of `cyclicIdx N n` is `(n : ZMod N).val`. -/
theorem val_cyclicIdx (N : ℕ) [NeZero N] (n : ℤ) :
    (cyclicIdx N n : ℕ) = (n : ZMod N).val := by rfl

/-- Casting `cyclicIdx N n` to `ZMod N` recovers `(n : ZMod N)`. -/
@[simp]
theorem zmod_cast_cyclicIdx (N : ℕ) [NeZero N] (n : ℤ) :
    ((cyclicIdx N n : ℕ) : ZMod N) = (n : ZMod N) :=
  ZMod.natCast_zmod_val (n : ZMod N)

/-- Two integers have the same modular index in `Fin N` if and only if they are equal in
`ZMod N`. -/
theorem cyclicIdx_eq_iff (N : ℕ) [NeZero N] (m n : ℤ) :
    cyclicIdx N m = cyclicIdx N n ↔ (m : ZMod N) = (n : ZMod N) := by
  rw [Fin.ext_iff, val_cyclicIdx, val_cyclicIdx, (ZMod.val_injective N).eq_iff]

/-- Modular reduction of a natural number $k < N$ cast to $\mathbb{Z}$ yields
$\langle k, hk \rangle$. -/
@[simp]
theorem cyclicIdx_natCast_of_lt {N : ℕ} [NeZero N] {k : ℕ} (hk : k < N) :
    cyclicIdx N (k : ℤ) = ⟨k, hk⟩ := by
  ext
  simp [cyclicIdx, ZMod.val_natCast, Nat.mod_eq_of_lt hk]

/-- Modular reduction of a `Fin N` element cast to $\mathbb{Z}$ is the identity. -/
theorem cyclicIdx_fin {N : ℕ} [NeZero N] (k : Fin N) :
    cyclicIdx N (k : ℤ) = k :=
  cyclicIdx_natCast_of_lt k.isLt

/-- Modular reduction at $0$ is $0 \in \mathrm{Fin}\,N$. -/
@[simp]
theorem cyclicIdx_zero (N : ℕ) [NeZero N] :
    cyclicIdx N 0 = ⟨0, Nat.pos_of_neZero N⟩ := by
  ext; simp [cyclicIdx]

/-- Adding an integer multiple $k N$ leaves the modular index $\lfloor n \rfloor_N$ invariant. -/
@[simp]
theorem cyclicIdx_add_mul_right (N : ℕ) [NeZero N] (n k : ℤ) :
    cyclicIdx N (n + k * (N : ℤ)) = cyclicIdx N n := by
  rw [cyclicIdx_eq_iff]; push_cast; simp

/-- Adding an integer multiple $N k$ leaves the modular index $\lfloor n \rfloor_N$ invariant. -/
@[simp]
theorem cyclicIdx_add_mul_left (N : ℕ) [NeZero N] (n k : ℤ) :
    cyclicIdx N (n + (N : ℤ) * k) = cyclicIdx N n := by
  rw [mul_comm (N : ℤ) k]; exact cyclicIdx_add_mul_right N n k

/-- Periodic invariance $\lfloor n + N \rfloor_N = \lfloor n \rfloor_N$. -/
@[simp]
theorem cyclicIdx_add_nat (N : ℕ) [NeZero N] (n : ℤ) :
    cyclicIdx N (n + (N : ℤ)) = cyclicIdx N n := by
  simpa using cyclicIdx_add_mul_right N n 1

/-- Periodic invariance $\lfloor n - N \rfloor_N = \lfloor n \rfloor_N$. -/
@[simp]
theorem cyclicIdx_sub_nat (N : ℕ) [NeZero N] (n : ℤ) :
    cyclicIdx N (n - (N : ℤ)) = cyclicIdx N n := by
  simpa [sub_eq_add_neg] using cyclicIdx_add_mul_right N n (-1)

/-- Modular reduction absorbs an inner `cyclicIdx` on the left of an addition. -/
@[simp]
theorem cyclicIdx_coe_add (N : ℕ) [NeZero N] (a b : ℤ) :
    cyclicIdx N ((cyclicIdx N a : ℤ) + b) = cyclicIdx N (a + b) := by
  rw [cyclicIdx_eq_iff]; push_cast; rw [zmod_cast_cyclicIdx]

/-- Modular reduction absorbs an inner `cyclicIdx` on the left of a subtraction. -/
@[simp]
theorem cyclicIdx_coe_sub (N : ℕ) [NeZero N] (a b : ℤ) :
    cyclicIdx N ((cyclicIdx N a : ℤ) - b) = cyclicIdx N (a - b) := by
  rw [cyclicIdx_eq_iff]; push_cast; rw [zmod_cast_cyclicIdx]

/-- Modular reduction absorbs an inner `cyclicIdx` on the right of an addition. -/
@[simp]
theorem cyclicIdx_add_coe (N : ℕ) [NeZero N] (a b : ℤ) :
    cyclicIdx N (a + (cyclicIdx N b : ℤ)) = cyclicIdx N (a + b) := by
  rw [cyclicIdx_eq_iff]; push_cast; rw [zmod_cast_cyclicIdx]

/-- Modular reduction absorbs an inner `cyclicIdx` on the right of a subtraction. -/
@[simp]
theorem cyclicIdx_sub_coe (N : ℕ) [NeZero N] (a b : ℤ) :
    cyclicIdx N (a - (cyclicIdx N b : ℤ)) = cyclicIdx N (a - b) := by
  rw [cyclicIdx_eq_iff]; push_cast; rw [zmod_cast_cyclicIdx]

/-- The permutation of $\mathrm{Fin}\,N$ given by modular translation
$k \mapsto \lfloor k + \tau \rfloor_N$, with inverse $k \mapsto \lfloor k - \tau \rfloor_N$. -/
def cyclicShiftEquiv (N : ℕ) [NeZero N] (τ : ℤ) : Fin N ≃ Fin N where
  toFun k := cyclicIdx N ((k : ℤ) + τ)
  invFun k := cyclicIdx N ((k : ℤ) - τ)
  left_inv k := by simp
  right_inv k := by simp

/-- Evaluation of `cyclicShiftEquiv` on an index $k \in \mathrm{Fin}\,N$. -/
@[simp, grind =]
theorem cyclicShiftEquiv_apply (N : ℕ) [NeZero N] (τ : ℤ) (k : Fin N) :
    cyclicShiftEquiv N τ k = cyclicIdx N ((k : ℤ) + τ) := by rfl

/-- Evaluation of `(cyclicShiftEquiv N τ).symm` on an index $k \in \mathrm{Fin}\,N$. -/
@[simp, grind =]
theorem cyclicShiftEquiv_symm_apply (N : ℕ) [NeZero N] (τ : ℤ) (k : Fin N) :
    (cyclicShiftEquiv N τ).symm k = cyclicIdx N ((k : ℤ) - τ) := by rfl

/-- Right cyclic shift operator $S^\tau(\mathbf{a})$ on a length-$N$ complex sequence, defined by
$[S^\tau(\mathbf{a})]_k = a[\lfloor k - \tau \rfloor_N]$. -/
def cyclicShift {N : ℕ} [NeZero N] (τ : ℤ) (a : Fin N → ℂ) : Fin N → ℂ :=
  fun k ↦ a (cyclicIdx N ((k : ℤ) - τ))

/-- Definitional unfolding of `cyclicShift`. -/
theorem cyclicShift_def {N : ℕ} [NeZero N] (τ : ℤ) (a : Fin N → ℂ) :
    cyclicShift τ a = fun k : Fin N ↦ a (cyclicIdx N ((k : ℤ) - τ)) := by rfl

/-- Componentwise evaluation of `cyclicShift`. -/
@[simp, grind =]
theorem cyclicShift_apply {N : ℕ} [NeZero N] (τ : ℤ) (a : Fin N → ℂ) (k : Fin N) :
    cyclicShift τ a k = a (cyclicIdx N ((k : ℤ) - τ)) := by rfl

/-- Left cyclic shift operator $S^{-\tau}(\mathbf{a})$ on a length-$N$ complex sequence, defined by
$[S^{-\tau}(\mathbf{a})]_k = a[\lfloor k + \tau \rfloor_N]$. -/
def cyclicLeftShift {N : ℕ} [NeZero N] (τ : ℤ) (a : Fin N → ℂ) : Fin N → ℂ :=
  fun k ↦ a (cyclicIdx N ((k : ℤ) + τ))

/-- Definitional unfolding of `cyclicLeftShift`. -/
theorem cyclicLeftShift_def {N : ℕ} [NeZero N] (τ : ℤ) (a : Fin N → ℂ) :
    cyclicLeftShift τ a = fun k : Fin N ↦ a (cyclicIdx N ((k : ℤ) + τ)) := by rfl

/-- Componentwise evaluation of `cyclicLeftShift`. -/
@[simp, grind =]
theorem cyclicLeftShift_apply {N : ℕ} [NeZero N] (τ : ℤ) (a : Fin N → ℂ) (k : Fin N) :
    cyclicLeftShift τ a k = a (cyclicIdx N ((k : ℤ) + τ)) := by rfl

/-- The left cyclic shift by $\tau$ coincides with the right cyclic shift by $-\tau$. -/
theorem cyclicLeftShift_eq_cyclicShift_neg {N : ℕ} [NeZero N] (τ : ℤ) (a : Fin N → ℂ) :
    cyclicLeftShift τ a = cyclicShift (-τ) a := by
  ext k; simp [sub_neg_eq_add]

/-- The right cyclic shift by $-\tau$ coincides with the left cyclic shift by $\tau$. -/
theorem cyclicShift_neg_eq_cyclicLeftShift {N : ℕ} [NeZero N] (τ : ℤ) (a : Fin N → ℂ) :
    cyclicShift (-τ) a = cyclicLeftShift τ a :=
  (cyclicLeftShift_eq_cyclicShift_neg τ a).symm

/-- Shifting by $0$ positions acts as the identity on sequences. -/
@[simp]
theorem cyclicShift_zero {N : ℕ} [NeZero N] (a : Fin N → ℂ) : cyclicShift 0 a = a := by
  ext k; simp

/-- Left-shifting by $0$ positions acts as the identity on sequences. -/
@[simp]
theorem cyclicLeftShift_zero {N : ℕ} [NeZero N] (a : Fin N → ℂ) : cyclicLeftShift 0 a = a := by
  ext k; simp

/-- Group-action law $S^{\tau_1 + \tau_2}(\mathbf{a}) = S^{\tau_1}(S^{\tau_2}(\mathbf{a}))$ for
cyclic shifts. -/
theorem cyclicShift_add {N : ℕ} [NeZero N] (τ₁ τ₂ : ℤ) (a : Fin N → ℂ) :
    cyclicShift (τ₁ + τ₂) a = cyclicShift τ₁ (cyclicShift τ₂ a) := by
  ext k
  simp only [cyclicShift_apply, cyclicIdx_coe_sub]
  congr 2
  ring

/-! ### Section II: Roots of Unity and the Unitary Fourier Matrix -/

/-- The fractional $N$-th root-of-unity power $\zeta_N^x = \exp(2\pi i x / N)$ for
$x \in \mathbb{R}$. -/
noncomputable def zetaPow (N : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x / (N : ℝ)))

/-- Definitional unfolding of `zetaPow`. -/
theorem zetaPow_def (N : ℕ) (x : ℝ) :
    zetaPow N x = Complex.exp (2 * Real.pi * Complex.I * (x / (N : ℝ))) := by rfl

/-- At $x = 0$, $\zeta_N^0 = 1$. -/
@[simp]
theorem zetaPow_zero (N : ℕ) : zetaPow N 0 = 1 := by simp [zetaPow]

/-- Multiplicative law $\zeta_N^{x + y} = \zeta_N^x \zeta_N^y$. -/
theorem zetaPow_add (N : ℕ) (x y : ℝ) :
    zetaPow N (x + y) = zetaPow N x * zetaPow N y := by
  unfold zetaPow; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- Division law $\zeta_N^{x - y} = \zeta_N^x / \zeta_N^y$. -/
theorem zetaPow_sub (N : ℕ) (x y : ℝ) :
    zetaPow N (x - y) = zetaPow N x / zetaPow N y := by
  unfold zetaPow; rw [← Complex.exp_sub]; congr 1; push_cast; ring

/-- Inversion law $\zeta_N^{-x} = (\zeta_N^x)^{-1}$. -/
theorem zetaPow_neg (N : ℕ) (x : ℝ) :
    zetaPow N (-x) = (zetaPow N x)⁻¹ := by
  unfold zetaPow; rw [← Complex.exp_neg]; congr 1; push_cast; ring

/-- Natural number power law $\zeta_N^{x k} = (\zeta_N^x)^k$. -/
theorem zetaPow_mul_natCast (N : ℕ) (x : ℝ) (k : ℕ) :
    zetaPow N (x * (k : ℝ)) = (zetaPow N x) ^ k := by
  unfold zetaPow; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- The complex conjugate of $\zeta_N^x$ is $\zeta_N^{-x}$. -/
@[simp]
theorem star_zetaPow (N : ℕ) (x : ℝ) :
    star (zetaPow N x) = zetaPow N (-x) := by
  unfold zetaPow
  change (starRingEnd ℂ) (Complex.exp (2 * Real.pi * Complex.I * ((x : ℂ) / ((N : ℝ) : ℂ)))) = _
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_natCast,
    Complex.ofReal_neg, Complex.ofReal_natCast]
  ring

/-- Every root-of-unity power $\zeta_N^x$ has unit modulus $\|\zeta_N^x\| = 1$. -/
@[simp]
theorem norm_zetaPow (N : ℕ) (x : ℝ) : ‖zetaPow N x‖ = 1 := by
  unfold zetaPow
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((x : ℂ) / ((N : ℝ) : ℂ)) =
      ((2 * Real.pi * (x / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * (x / (N : ℝ)))

/-- At any integer multiple $m N$ of a positive length $N$, $\zeta_N^{m N} = 1$. -/
@[simp]
theorem zetaPow_nat (N : ℕ) [NeZero N] (m : ℤ) :
    zetaPow N ((m : ℝ) * (N : ℝ)) = 1 := by
  unfold zetaPow
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hm : 2 * (Real.pi : ℂ) * Complex.I * ((((m : ℝ) * (N : ℝ) : ℝ) : ℂ) / ((N : ℝ) : ℂ)) =
      (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; field_simp [hN]
  rw [hm]
  exact Complex.exp_int_mul_two_pi_mul_I m

/-- Periodic invariance $\zeta_N^{x + m N} = \zeta_N^x$ for any integer $m \in \mathbb{Z}$. -/
@[simp]
theorem zetaPow_add_int_mul_nat (N : ℕ) [NeZero N] (x : ℝ) (m : ℤ) :
    zetaPow N (x + (m : ℝ) * (N : ℝ)) = zetaPow N x := by
  rw [zetaPow_add, zetaPow_nat, mul_one]

/-- Character orthogonality on $\mathrm{Fin}\,N$: for $k, j \in \mathrm{Fin}\,N$,
$\sum_{f=0}^{N-1} \zeta_N^{f(k - j)} = N \delta_{k,j}$. -/
theorem sum_zetaPow_sub (N : ℕ) [NeZero N] (k j : Fin N) :
    (∑ f : Fin N, zetaPow N ((f : ℝ) * ((k : ℝ) - (j : ℝ)))) =
      if k = j then (N : ℂ) else 0 := by
  split_ifs with hkj
  · subst hkj; simp
  · have hsum :
        (∑ f : Fin N, zetaPow N ((f : ℝ) * ((k : ℝ) - (j : ℝ)))) =
          ∑ f ∈ Finset.range N, (zetaPow N ((k : ℝ) - (j : ℝ))) ^ f := by
      rw [Fin.sum_univ_eq_sum_range (fun f : ℕ ↦ zetaPow N ((f : ℝ) * ((k : ℝ) - (j : ℝ))))]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [mul_comm (f : ℝ) ((k : ℝ) - (j : ℝ)), zetaPow_mul_natCast]
    rw [hsum]
    set r := zetaPow N ((k : ℝ) - (j : ℝ))
    have hrN : r ^ N = 1 := by
      dsimp [r]
      rw [← zetaPow_mul_natCast]
      have hcast :
          ((k : ℝ) - (j : ℝ)) * (N : ℝ) = (((k : ℤ) - (j : ℤ) : ℤ) : ℝ) * (N : ℝ) := by
        push_cast; ring
      rw [hcast, zetaPow_nat]
    have hr1 : r - 1 ≠ 0 := by
      intro hsub
      have hr : r = 1 := sub_eq_zero.mp hsub
      dsimp [r, zetaPow] at hr
      rw [Complex.exp_eq_one_iff] at hr
      rcases hr with ⟨m, hm⟩
      have hpi : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv := mul_left_cancel₀ hpi (hm.trans (mul_comm _ _))
      have hdivR : ((k : ℝ) - (j : ℝ)) / (N : ℝ) = (m : ℝ) := by exact_mod_cast hdiv
      have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      have hmulR : (k : ℝ) - (j : ℝ) = (m : ℝ) * (N : ℝ) := (div_eq_iff hN).mp hdivR
      have hmulZ : (k : ℤ) - (j : ℤ) = m * (N : ℤ) := by exact_mod_cast hmulR
      have hkZ : (k : ℤ) = (j : ℤ) + m * (N : ℤ) := sub_eq_iff_eq_add'.mp hmulZ
      have hk_eq : k = j := by
        calc
          k = cyclicIdx N (k : ℤ) := (cyclicIdx_fin k).symm
          _ = cyclicIdx N ((j : ℤ) + m * (N : ℤ)) := by rw [hkZ]
          _ = cyclicIdx N (j : ℤ) := cyclicIdx_add_mul_right N (j : ℤ) m
          _ = j := cyclicIdx_fin j
      exact hkj hk_eq
    apply mul_right_cancel₀ hr1
    rw [geom_sum_mul, hrN, sub_self, zero_mul]

/-- The unitary $N \times N$ discrete Fourier transform matrix
$\mathbf{F}_N = \mathrm{dftMatrix}\,N$ with entries
$[\mathbf{F}_N]_{i,j} = \frac{1}{\sqrt{N}} \zeta_N^{-i j}$ for $0$-indexed
$i, j \in \mathrm{Fin}\,N$. -/
noncomputable def fourierMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.dftMatrix N

/-- Definitional unfolding of `fourierMatrix` in terms of `Matrix.dftMatrix`. -/
theorem fourierMatrix_def (N : ℕ) :
    fourierMatrix N = Matrix.dftMatrix N := by rfl

/-- Entrywise evaluation of `fourierMatrix`. -/
@[simp, grind =]
theorem fourierMatrix_apply (N : ℕ) (i j : Fin N) :
    fourierMatrix N i j =
      (1 / Real.sqrt N : ℂ) * zetaPow N (-((i : ℕ) : ℝ) * ((j : ℕ) : ℝ)) := by
  rw [fourierMatrix_def, Matrix.dftMatrix_apply, one_div, zetaPow_def]
  congr 2
  push_cast
  ring

/-- The Fourier matrix $\mathbf{F}_N$ is unitary:
$\mathbf{F}_N^\mathrm{H} \mathbf{F}_N = \mathbf{I}_N$. -/
theorem fourierMatrix_conjTranspose_mul_self (N : ℕ) [NeZero N] :
    (fourierMatrix N).conjTranspose * fourierMatrix N = 1 :=
  Matrix.dftMatrix_conjTranspose_mul_self N

/-! ### Section II: Sequence Operations, Inner Product, Energy, and Unimodularity -/

/-- Elementwise (Hadamard) product $\mathbf{a} \odot \mathbf{b}$ of two length-$N$ sequences,
defined by $[\mathbf{a} \odot \mathbf{b}]_k = a[k]\,b[k]$. -/
def hadamardVec {N : ℕ} (a b : Fin N → ℂ) : Fin N → ℂ := fun k ↦ a k * b k

/-- Definitional unfolding of `hadamardVec`. -/
theorem hadamardVec_def {N : ℕ} (a b : Fin N → ℂ) :
    hadamardVec a b = fun k : Fin N ↦ a k * b k := by rfl

/-- Componentwise evaluation of `hadamardVec`. -/
@[simp, grind =]
theorem hadamardVec_apply {N : ℕ} (a b : Fin N → ℂ) (k : Fin N) :
    hadamardVec a b k = a k * b k := by rfl

/-- Elementwise division $\mathbf{a} \oslash \mathbf{b}$ of two length-$N$ sequences, defined by
$[\mathbf{a} \oslash \mathbf{b}]_k = a[k] / b[k]$. -/
noncomputable def elemDivVec {N : ℕ} (a b : Fin N → ℂ) : Fin N → ℂ := fun k ↦ a k / b k

/-- Definitional unfolding of `elemDivVec`. -/
theorem elemDivVec_def {N : ℕ} (a b : Fin N → ℂ) :
    elemDivVec a b = fun k : Fin N ↦ a k / b k := by rfl

/-- Componentwise evaluation of `elemDivVec`. -/
@[simp, grind =]
theorem elemDivVec_apply {N : ℕ} (a b : Fin N → ℂ) (k : Fin N) :
    elemDivVec a b k = a k / b k := by rfl

/-- Arithmetic mean $\mathrm{mean}(\mathbf{a}) = (\sum_{k=0}^{N-1} a[k]) / N$ of a length-$N$
complex sequence. -/
noncomputable def seqMean {N : ℕ} (a : Fin N → ℂ) : ℂ :=
  (∑ k : Fin N, a k) / (N : ℂ)

/-- Definitional unfolding of `seqMean`. -/
theorem seqMean_def {N : ℕ} (a : Fin N → ℂ) :
    seqMean a = (∑ k : Fin N, a k) / (N : ℂ) := by rfl

/-- Principal phase $\varphi(z) = \mathrm{arg}(z) \in (-\pi, \pi]$ of a complex number
$z \in \mathbb{C}$. -/
noncomputable def complexPhase (z : ℂ) : ℝ := Complex.arg z

/-- Definitional unfolding of `complexPhase`. -/
theorem complexPhase_def (z : ℂ) : complexPhase z = Complex.arg z := by rfl

/-- Unit-modulus phase factor $\exp(i\,\varphi(z)) = \exp(i\,\mathrm{arg}(z))$ of a complex number
$z \in \mathbb{C}$. -/
noncomputable def unitPhase (z : ℂ) : ℂ :=
  Complex.exp (Complex.I * (Complex.arg z : ℂ))

/-- Definitional unfolding of `unitPhase`. -/
theorem unitPhase_def (z : ℂ) :
    unitPhase z = Complex.exp (Complex.I * (Complex.arg z : ℂ)) := by rfl

/-- The unit phase factor $\exp(i\,\varphi(z))$ always has modulus $1$. -/
@[simp]
theorem norm_unitPhase (z : ℂ) : ‖unitPhase z‖ = 1 := by
  unfold unitPhase
  rw [mul_comm Complex.I (Complex.arg z : ℂ)]
  exact Complex.norm_exp_ofReal_mul_I (Complex.arg z)

/-- The inner product $\langle \mathbf{a}, \mathbf{b} \rangle = \sum_{k=0}^{N-1} a[k]\,b^*[k]$
between two length-$N$ complex sequences. -/
def seqInner {N : ℕ} (a b : Fin N → ℂ) : ℂ :=
  ∑ k : Fin N, a k * star (b k)

/-- Definitional unfolding of `seqInner`. -/
theorem seqInner_def {N : ℕ} (a b : Fin N → ℂ) :
    seqInner a b = ∑ k : Fin N, a k * star (b k) := by rfl

/-- The energy $\|\mathbf{a}\|_2^2 = \sum_{k=0}^{N-1} |a[k]|^2$ of a length-$N$ complex sequence. -/
noncomputable def seqEnergy {N : ℕ} (a : Fin N → ℂ) : ℝ :=
  ∑ k : Fin N, ‖a k‖ ^ 2

/-- Definitional unfolding of `seqEnergy`. -/
theorem seqEnergy_def {N : ℕ} (a : Fin N → ℂ) :
    seqEnergy a = ∑ k : Fin N, ‖a k‖ ^ 2 := by rfl

/-- Sequence energy is always nonnegative. -/
theorem seqEnergy_nonneg {N : ℕ} (a : Fin N → ℂ) : 0 ≤ seqEnergy a :=
  Finset.sum_nonneg fun k _ ↦ sq_nonneg ‖a k‖

/-- Helper identity $z \, z^* = \|z\|^2$ in $\mathbb{C}$. -/
private theorem mul_star_self_eq_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  change z * (starRingEnd ℂ) z = _
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The self inner product $\langle \mathbf{a}, \mathbf{a} \rangle$ equals the sequence energy cast
to $\mathbb{C}$. -/
theorem seqInner_self_eq_seqEnergy {N : ℕ} (a : Fin N → ℂ) :
    seqInner a a = (seqEnergy a : ℂ) := by
  unfold seqInner seqEnergy
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ mul_star_self_eq_norm_sq (a k)

/-- A length-$N$ complex sequence $\mathbf{a}$ is unimodular if $|a[k]| = 1$ for every
$k \in \mathrm{Fin}\,N$. -/
def IsUnimodular {N : ℕ} (a : Fin N → ℂ) : Prop :=
  ∀ k : Fin N, ‖a k‖ = 1

/-- Definitional unfolding of `IsUnimodular`. -/
theorem isUnimodular_def {N : ℕ} (a : Fin N → ℂ) :
    IsUnimodular a = (∀ k : Fin N, ‖a k‖ = 1) := by rfl

/-- Characterization of `IsUnimodular` by pointwise unit norm. -/
@[simp, grind =]
theorem isUnimodular_iff {N : ℕ} (a : Fin N → ℂ) :
    IsUnimodular a ↔ ∀ k : Fin N, ‖a k‖ = 1 := Iff.rfl

/-- For a unimodular sequence $\mathbf{a}$, $a[k]\,a^*[k] = 1$ at every index $k$. -/
theorem IsUnimodular.mul_star_self {N : ℕ} {a : Fin N → ℂ} (ha : IsUnimodular a) (k : Fin N) :
    a k * star (a k) = 1 := by
  rw [mul_star_self_eq_norm_sq, ha k]; norm_num

/-- For a unimodular sequence $\mathbf{a}$, $a^*[k]\,a[k] = 1$ at every index $k$. -/
theorem IsUnimodular.star_mul_self {N : ℕ} {a : Fin N → ℂ} (ha : IsUnimodular a) (k : Fin N) :
    star (a k) * a k = 1 := by
  rw [mul_comm, ha.mul_star_self k]

/-- Every unimodular sequence of length $N$ has total energy $N$. -/
theorem IsUnimodular.seqEnergy_eq {N : ℕ} {a : Fin N → ℂ} (ha : IsUnimodular a) :
    seqEnergy a = (N : ℝ) := by
  unfold seqEnergy
  have h1 : ∀ k : Fin N, ‖a k‖ ^ 2 = (1 : ℝ) := fun k ↦ by rw [ha k, one_pow]
  simp [h1]

/-! ### Section II.A--B: Doppler Vector, PCCF, PACF, PCAF, PAAF, and ZCZ/ZAZ/LCZ/LAZ -/

/-- The Doppler steering vector $\mathbf{f} = [1, \zeta_N^f, \ldots, \zeta_N^{f(N-1)}]^\mathrm{T}$
associated with a normalized Doppler frequency shift $f \in \mathbb{R}$. -/
noncomputable def dopplerVec (N : ℕ) (f : ℝ) : Fin N → ℂ :=
  fun k ↦ zetaPow N (f * (k : ℝ))

/-- Definitional unfolding of `dopplerVec`. -/
theorem dopplerVec_def (N : ℕ) (f : ℝ) :
    dopplerVec N f = fun k : Fin N ↦ zetaPow N (f * (k : ℝ)) := by rfl

/-- Componentwise evaluation of `dopplerVec`. -/
@[simp, grind =]
theorem dopplerVec_apply (N : ℕ) (f : ℝ) (k : Fin N) :
    dopplerVec N f k = zetaPow N (f * (k : ℝ)) := by rfl

/-- Every Doppler steering vector $\mathbf{f}$ is unimodular. -/
theorem isUnimodular_dopplerVec (N : ℕ) (f : ℝ) :
    IsUnimodular (dopplerVec N f) := fun k ↦ by simp [dopplerVec]

/-- Elementwise division by a Doppler steering vector $\mathbf{f}(f)$ coincides with Hadamard
multiplication by the opposite Doppler steering vector $\mathbf{f}(-f)$. -/
theorem elemDivVec_dopplerVec {N : ℕ} (a : Fin N → ℂ) (f : ℝ) :
    elemDivVec a (dopplerVec N f) = hadamardVec a (dopplerVec N (-f)) := by
  ext k; simp [elemDivVec, hadamardVec, dopplerVec, div_eq_mul_inv, neg_mul, zetaPow_neg]

/-- Periodic cross-correlation function (PCCF)
$\phi_{\mathbf{a},\mathbf{b}}(\tau) = \sum_{k=0}^{N-1} a[k]\,b^*[\lfloor k + \tau \rfloor_N]$
between two length-$N$ sequences at integer delay shift $\tau \in \mathbb{Z}$. -/
def pccf {N : ℕ} [NeZero N] (a b : Fin N → ℂ) (τ : ℤ) : ℂ :=
  ∑ k : Fin N, a k * star (b (cyclicIdx N ((k : ℤ) + τ)))

/-- Definitional unfolding of `pccf`. -/
theorem pccf_def {N : ℕ} [NeZero N] (a b : Fin N → ℂ) (τ : ℤ) :
    pccf a b τ = ∑ k : Fin N, a k * star (b (cyclicIdx N ((k : ℤ) + τ))) := by rfl

/-- Periodic auto-correlation function (PACF)
$\phi_{\mathbf{a}}(\tau) = \phi_{\mathbf{a},\mathbf{a}}(\tau)$
of a length-$N$ sequence at integer delay shift $\tau \in \mathbb{Z}$. -/
def pacf {N : ℕ} [NeZero N] (a : Fin N → ℂ) (τ : ℤ) : ℂ := pccf a a τ

/-- Definitional unfolding of `pacf`. -/
theorem pacf_def {N : ℕ} [NeZero N] (a : Fin N → ℂ) (τ : ℤ) : pacf a τ = pccf a a τ := by rfl

/-- Inner-product representation $\phi_{\mathbf{a},\mathbf{b}}(\tau) =
\langle \mathbf{a}, S^{-\tau}(\mathbf{b}) \rangle$ of the periodic cross-correlation function. -/
theorem pccf_eq_seqInner {N : ℕ} [NeZero N] (a b : Fin N → ℂ) (τ : ℤ) :
    pccf a b τ = seqInner a (cyclicLeftShift τ b) := by rfl

/-- At zero delay $\tau = 0$, the periodic auto-correlation $\phi_{\mathbf{a}}(0)$ equals the
sequence energy $\|\mathbf{a}\|_2^2$. -/
theorem pacf_zero_eq_seqEnergy {N : ℕ} [NeZero N] (a : Fin N → ℂ) :
    pacf a 0 = (seqEnergy a : ℂ) := by
  unfold pacf pccf
  simp [← seqInner_self_eq_seqEnergy, seqInner]

/-- For a unimodular length-$N$ sequence $\mathbf{a}$, $\phi_{\mathbf{a}}(0) = N$. -/
theorem pacf_zero_of_isUnimodular {N : ℕ} [NeZero N] {a : Fin N → ℂ} (ha : IsUnimodular a) :
    pacf a 0 = (N : ℂ) := by
  rw [pacf_zero_eq_seqEnergy, ha.seqEnergy_eq, Complex.ofReal_natCast]

/-- Periodic invariance
$\phi_{\mathbf{a},\mathbf{b}}(\tau + k N) = \phi_{\mathbf{a},\mathbf{b}}(\tau)$
of the periodic cross-correlation function with respect to the delay shift $\tau$. -/
theorem pccf_add_mul_length {N : ℕ} [NeZero N] (a b : Fin N → ℂ) (τ k : ℤ) :
    pccf a b (τ + k * (N : ℤ)) = pccf a b τ := by
  unfold pccf
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← add_assoc, cyclicIdx_add_mul_right]

/-- Conjugate-symmetry $\phi_{\mathbf{a}}(-\tau) = \phi_{\mathbf{a}}(\tau)^*$ of the periodic
auto-correlation function. -/
theorem pacf_neg {N : ℕ} [NeZero N] (a : Fin N → ℂ) (τ : ℤ) :
    pacf a (-τ) = star (pacf a τ) := by
  unfold pacf pccf
  rw [star_sum,
    ← (cyclicShiftEquiv N τ).sum_comp
      (fun k : Fin N ↦ a k * star (a (cyclicIdx N ((k : ℤ) + -τ))))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [cyclicShiftEquiv_apply, cyclicIdx_coe_add, add_neg_cancel_right, cyclicIdx_fin,
    star_mul, star_star]

/-- Periodic cross-ambiguity function (PCAF)
$AF_{\mathbf{a},\mathbf{b}}(\tau, f) =
\sum_{k=0}^{N-1} a[k]\,b^*[\lfloor k + \tau \rfloor_N]\,\zeta_N^{f k}$
at integer delay shift $\tau \in \mathbb{Z}$ and integer Doppler shift $f \in \mathbb{Z}$. -/
noncomputable def pcaf {N : ℕ} [NeZero N] (a b : Fin N → ℂ) (τ f : ℤ) : ℂ :=
  ∑ k : Fin N, a k * star (b (cyclicIdx N ((k : ℤ) + τ))) * zetaPow N ((f : ℝ) * (k : ℝ))

/-- Definitional unfolding of `pcaf`. -/
theorem pcaf_def {N : ℕ} [NeZero N] (a b : Fin N → ℂ) (τ f : ℤ) :
    pcaf a b τ f =
      ∑ k : Fin N, a k * star (b (cyclicIdx N ((k : ℤ) + τ))) * zetaPow N ((f : ℝ) * (k : ℝ)) := by
  rfl

/-- Periodic auto-ambiguity function (PAAF)
$AF_{\mathbf{a}}(\tau, f) = AF_{\mathbf{a},\mathbf{a}}(\tau, f)$
at integer delay shift $\tau \in \mathbb{Z}$ and integer Doppler shift $f \in \mathbb{Z}$. -/
noncomputable def paaf {N : ℕ} [NeZero N] (a : Fin N → ℂ) (τ f : ℤ) : ℂ := pcaf a a τ f

/-- Definitional unfolding of `paaf`. -/
theorem paaf_def {N : ℕ} [NeZero N] (a : Fin N → ℂ) (τ f : ℤ) : paaf a τ f = pcaf a a τ f := by
  rfl

/-- Inner-product representation $AF_{\mathbf{a},\mathbf{b}}(\tau, f) =
\langle \mathbf{a} \odot \mathbf{f}, S^{-\tau}(\mathbf{b}) \rangle$ of the periodic
cross-ambiguity function. -/
theorem pcaf_eq_seqInner {N : ℕ} [NeZero N] (a b : Fin N → ℂ) (τ f : ℤ) :
    pcaf a b τ f = seqInner (hadamardVec a (dopplerVec N (f : ℝ))) (cyclicLeftShift τ b) := by
  unfold pcaf seqInner hadamardVec dopplerVec cyclicLeftShift
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- On the zero-Doppler slice $f = 0$, the periodic auto-ambiguity function reduces to the periodic
auto-correlation function: $AF_{\mathbf{a}}(\tau, 0) = \phi_{\mathbf{a}}(\tau)$. -/
@[simp]
theorem paaf_zero_right {N : ℕ} [NeZero N] (a : Fin N → ℂ) (τ : ℤ) :
    paaf a τ 0 = pacf a τ := by
  unfold paaf pcaf pacf pccf; simp

/-- The integrated sidelobe level of auto-correlation
$\mathrm{ISL}_\phi(\mathbf{a}; Z) = 2 \sum_{\tau=1}^Z |\phi_{\mathbf{a}}(\tau)|^2$
over a correlation zone width $Z \in \mathbb{N}$. -/
noncomputable def islCorr {N : ℕ} [NeZero N] (a : Fin N → ℂ) (Z : ℕ) : ℝ :=
  2 * ∑ τ ∈ Finset.Icc (1 : ℤ) (Z : ℤ), ‖pacf a τ‖ ^ 2

/-- Definitional unfolding of `islCorr`. -/
theorem islCorr_def {N : ℕ} [NeZero N] (a : Fin N → ℂ) (Z : ℕ) :
    islCorr a Z = 2 * ∑ τ ∈ Finset.Icc (1 : ℤ) (Z : ℤ), ‖pacf a τ‖ ^ 2 := by rfl

/-- The integrated sidelobe level of the discrete ambiguity function
$\mathrm{ISL}_{AF}(\mathbf{a}; Z \times F_r) =
2 \sum_{\tau=1}^Z \sum_{f=-F_r}^{F_r} |AF_{\mathbf{a}}(\tau, f)|^2$
over a discrete ambiguity zone of size $Z \times F_r$. -/
noncomputable def islAF {N : ℕ} [NeZero N] (a : Fin N → ℂ) (Z F_r : ℕ) : ℝ :=
  2 * ∑ τ ∈ Finset.Icc (1 : ℤ) (Z : ℤ),
    ∑ f ∈ Finset.Icc (-(F_r : ℤ)) (F_r : ℤ), ‖paaf a τ f‖ ^ 2

/-- Definitional unfolding of `islAF`. -/
theorem islAF_def {N : ℕ} [NeZero N] (a : Fin N → ℂ) (Z F_r : ℕ) :
    islAF a Z F_r =
      2 * ∑ τ ∈ Finset.Icc (1 : ℤ) (Z : ℤ),
        ∑ f ∈ Finset.Icc (-(F_r : ℤ)) (F_r : ℤ), ‖paaf a τ f‖ ^ 2 := by rfl

/-- A sequence $\mathbf{a}$ is a zero correlation zone (ZCZ) sequence of width $Z$ if
$\mathrm{ISL}_\phi(\mathbf{a}; Z) = 0$. -/
def IsZCZ {N : ℕ} [NeZero N] (a : Fin N → ℂ) (Z : ℕ) : Prop := islCorr a Z = 0

/-- Definitional unfolding of `IsZCZ`. -/
@[simp, grind =]
theorem isZCZ_iff {N : ℕ} [NeZero N] (a : Fin N → ℂ) (Z : ℕ) :
    IsZCZ a Z ↔ islCorr a Z = 0 := Iff.rfl

/-- A sequence $\mathbf{a}$ is a zero ambiguity zone (ZAZ) sequence of size $Z \times F_r$ if
$\mathrm{ISL}_{AF}(\mathbf{a}; Z \times F_r) = 0$. -/
def IsZAZ {N : ℕ} [NeZero N] (a : Fin N → ℂ) (Z F_r : ℕ) : Prop := islAF a Z F_r = 0

/-- Definitional unfolding of `IsZAZ`. -/
@[simp, grind =]
theorem isZAZ_iff {N : ℕ} [NeZero N] (a : Fin N → ℂ) (Z F_r : ℕ) :
    IsZAZ a Z F_r ↔ islAF a Z F_r = 0 := Iff.rfl

/-- A sequence $\mathbf{a}$ is a low correlation zone (LCZ) sequence of width $Z$ at threshold
$\varepsilon$ if $\mathrm{ISL}_\phi(\mathbf{a}; Z) < \varepsilon$. -/
def IsLCZ {N : ℕ} [NeZero N] (a : Fin N → ℂ) (Z : ℕ) (ε : ℝ) : Prop := islCorr a Z < ε

/-- Definitional unfolding of `IsLCZ`. -/
@[simp, grind =]
theorem isLCZ_iff {N : ℕ} [NeZero N] (a : Fin N → ℂ) (Z : ℕ) (ε : ℝ) :
    IsLCZ a Z ε ↔ islCorr a Z < ε := Iff.rfl

/-- A sequence $\mathbf{a}$ is a low ambiguity zone (LAZ) sequence of size $Z \times F_r$ at
threshold $\varepsilon$ if $\mathrm{ISL}_{AF}(\mathbf{a}; Z \times F_r) < \varepsilon$. -/
def IsLAZ {N : ℕ} [NeZero N] (a : Fin N → ℂ) (Z F_r : ℕ) (ε : ℝ) : Prop := islAF a Z F_r < ε

/-- Definitional unfolding of `IsLAZ`. -/
@[simp, grind =]
theorem isLAZ_iff {N : ℕ} [NeZero N] (a : Fin N → ℂ) (Z F_r : ℕ) (ε : ℝ) :
    IsLAZ a Z F_r ε ↔ islAF a Z F_r < ε := Iff.rfl

/-- The correlation ISL $\mathrm{ISL}_\phi(\mathbf{a}; Z)$ is always nonnegative. -/
theorem islCorr_nonneg {N : ℕ} [NeZero N] (a : Fin N → ℂ) (Z : ℕ) : 0 ≤ islCorr a Z :=
  mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The ambiguity ISL $\mathrm{ISL}_{AF}(\mathbf{a}; Z \times F_r)$ is always nonnegative. -/
theorem islAF_nonneg {N : ℕ} [NeZero N] (a : Fin N → ℂ) (Z F_r : ℕ) : 0 ≤ islAF a Z F_r :=
  mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- A sequence has a zero correlation zone of width $Z$ if and only if $\phi_{\mathbf{a}}(\tau) = 0$
for every integer delay $\tau \in [1, Z]$. -/
theorem isZCZ_iff_forall_pacf_eq_zero {N : ℕ} [NeZero N] (a : Fin N → ℂ) (Z : ℕ) :
    IsZCZ a Z ↔ ∀ τ ∈ Finset.Icc (1 : ℤ) (Z : ℤ), pacf a τ = 0 := by
  unfold IsZCZ islCorr
  rw [mul_eq_zero, or_iff_right (by norm_num : (2 : ℝ) ≠ 0),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp

/-- A sequence has a zero ambiguity zone of size $Z \times F_r$ if and only if
$AF_{\mathbf{a}}(\tau, f) = 0$ for all $\tau \in [1, Z]$ and $f \in [-F_r, F_r]$. -/
theorem isZAZ_iff_forall_paaf_eq_zero {N : ℕ} [NeZero N] (a : Fin N → ℂ) (Z F_r : ℕ) :
    IsZAZ a Z F_r ↔
      ∀ τ ∈ Finset.Icc (1 : ℤ) (Z : ℤ),
        ∀ f ∈ Finset.Icc (-(F_r : ℤ)) (F_r : ℤ), paaf a τ f = 0 := by
  unfold IsZAZ islAF
  rw [mul_eq_zero, or_iff_right (by norm_num : (2 : ℝ) ≠ 0),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine forall₂_congr fun τ _ ↦ ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp

/-- Every ZCZ sequence is an LCZ sequence for any positive threshold $\varepsilon > 0$. -/
theorem IsZCZ.isLCZ {N : ℕ} [NeZero N] {a : Fin N → ℂ} {Z : ℕ}
    (h : IsZCZ a Z) {ε : ℝ} (hε : 0 < ε) : IsLCZ a Z ε := by
  unfold IsLCZ; rwa [h]

/-- Every ZAZ sequence is an LAZ sequence for any positive threshold $\varepsilon > 0$. -/
theorem IsZAZ.isLAZ {N : ℕ} [NeZero N] {a : Fin N → ℂ} {Z F_r : ℕ}
    (h : IsZAZ a Z F_r) {ε : ℝ} (hε : 0 < ε) : IsLAZ a Z F_r ε := by
  unfold IsLAZ; rwa [h]

/-- Every ZAZ sequence of size $Z \times F_r$ is automatically a ZCZ sequence of width $Z$
(via the $f = 0$ Doppler slice). -/
theorem IsZAZ.isZCZ {N : ℕ} [NeZero N] {a : Fin N → ℂ} {Z F_r : ℕ}
    (h : IsZAZ a Z F_r) : IsZCZ a Z := by
  rw [isZCZ_iff_forall_pacf_eq_zero]
  rw [isZAZ_iff_forall_paaf_eq_zero] at h
  intro τ hτ
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(F_r : ℤ)) (F_r : ℤ) := by simp
  simpa using h τ hτ 0 h0

/-! ### Section IV.A: Oversampled Ambiguity Function (O-AF) and Remark 3 -/

/-- Oversampled periodic cross-ambiguity function (O-PCAF)
$\widetilde{AF}_{\mathbf{a},\mathbf{b}}(\tau, f) =
\sum_{k=0}^{N-1} a[k]\,b^*[\lfloor k + \tau \rfloor_N]\,\zeta_N^{f k}$
at integer delay shift $\tau \in \mathbb{Z}$ and continuous Doppler shift $f \in \mathbb{R}$. -/
noncomputable def opcaf {N : ℕ} [NeZero N] (a b : Fin N → ℂ) (τ : ℤ) (f : ℝ) : ℂ :=
  ∑ k : Fin N, a k * star (b (cyclicIdx N ((k : ℤ) + τ))) * zetaPow N (f * (k : ℝ))

/-- Definitional unfolding of `opcaf`. -/
theorem opcaf_def {N : ℕ} [NeZero N] (a b : Fin N → ℂ) (τ : ℤ) (f : ℝ) :
    opcaf a b τ f =
      ∑ k : Fin N, a k * star (b (cyclicIdx N ((k : ℤ) + τ))) * zetaPow N (f * (k : ℝ)) := by rfl

/-- Oversampled periodic auto-ambiguity function (O-PAAF)
$\widetilde{AF}_{\mathbf{a}}(\tau, f) = \widetilde{AF}_{\mathbf{a},\mathbf{a}}(\tau, f)$
at integer delay shift $\tau \in \mathbb{Z}$ and continuous Doppler shift $f \in \mathbb{R}$. -/
noncomputable def opaaf {N : ℕ} [NeZero N] (a : Fin N → ℂ) (τ : ℤ) (f : ℝ) : ℂ := opcaf a a τ f

/-- Definitional unfolding of `opaaf`. -/
theorem opaaf_def {N : ℕ} [NeZero N] (a : Fin N → ℂ) (τ : ℤ) (f : ℝ) :
    opaaf a τ f = opcaf a a τ f := by rfl

/-- Inner-product representation $\widetilde{AF}_{\mathbf{a},\mathbf{b}}(\tau, f) =
\langle \mathbf{a} \odot \mathbf{f}(f), S^{-\tau}(\mathbf{b}) \rangle$ of the oversampled periodic
cross-ambiguity function. -/
theorem opcaf_eq_seqInner {N : ℕ} [NeZero N] (a b : Fin N → ℂ) (τ : ℤ) (f : ℝ) :
    opcaf a b τ f = seqInner (hadamardVec a (dopplerVec N f)) (cyclicLeftShift τ b) := by
  unfold opcaf seqInner hadamardVec dopplerVec cyclicLeftShift
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Restricting the oversampled cross-ambiguity function
$\widetilde{AF}_{\mathbf{a},\mathbf{b}}(\tau, f)$ to an integer Doppler shift $f \in \mathbb{Z}$
recovers the traditional PCAF $AF_{\mathbf{a},\mathbf{b}}(\tau, f)$. -/
@[simp]
theorem opcaf_intCast {N : ℕ} [NeZero N] (a b : Fin N → ℂ) (τ f : ℤ) :
    opcaf a b τ (f : ℝ) = pcaf a b τ f := by rfl

/-- Restricting the oversampled auto-ambiguity function $\widetilde{AF}_{\mathbf{a}}(\tau, f)$ to
an integer Doppler shift $f \in \mathbb{Z}$ recovers the traditional PAAF
$AF_{\mathbf{a}}(\tau, f)$. -/
@[simp]
theorem opaaf_intCast {N : ℕ} [NeZero N] (a : Fin N → ℂ) (τ f : ℤ) :
    opaaf a τ (f : ℝ) = paaf a τ f := by rfl

/-- At zero Doppler shift $f = 0$, the oversampled auto-ambiguity function reduces to the periodic
auto-correlation function $\phi_{\mathbf{a}}(\tau)$. -/
@[simp]
theorem opaaf_zero_right {N : ℕ} [NeZero N] (a : Fin N → ℂ) (τ : ℤ) :
    opaaf a τ 0 = pacf a τ := by
  simpa using opaaf_intCast a τ 0

/-- Periodicity $\widetilde{AF}_{\mathbf{a},\mathbf{b}}(\tau + k N, f) =
\widetilde{AF}_{\mathbf{a},\mathbf{b}}(\tau, f)$ of the oversampled cross-ambiguity function with
respect to the integer delay shift $\tau$. -/
theorem opcaf_add_mul_length {N : ℕ} [NeZero N] (a b : Fin N → ℂ) (τ k : ℤ) (f : ℝ) :
    opcaf a b (τ + k * (N : ℤ)) f = opcaf a b τ f := by
  unfold opcaf
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← add_assoc, cyclicIdx_add_mul_right]

/-- Periodicity $\widetilde{AF}_{\mathbf{a}}(\tau + k N, f) = \widetilde{AF}_{\mathbf{a}}(\tau, f)$
of the oversampled auto-ambiguity function with respect to the integer delay shift $\tau$. -/
theorem opaaf_add_mul_length {N : ℕ} [NeZero N] (a : Fin N → ℂ) (τ k : ℤ) (f : ℝ) :
    opaaf a (τ + k * (N : ℤ)) f = opaaf a τ f :=
  opcaf_add_mul_length a a τ k f

/-- Expansion of $|\widetilde{AF}_{\mathbf{a}}(\tau, f)|^2$ in $\mathbb{C}$ as a double sum over
$k, j \in \mathrm{Fin}\,N$. -/
private theorem norm_sq_opaaf_eq_double_sum {N : ℕ} [NeZero N] (a : Fin N → ℂ) (τ : ℤ) (f : ℝ) :
    ((‖opaaf a τ f‖ ^ 2 : ℝ) : ℂ) =
      ∑ k : Fin N, ∑ j : Fin N,
        (a k * star (a (cyclicIdx N ((k : ℤ) + τ))) *
          (star (a j) * a (cyclicIdx N ((j : ℤ) + τ)))) *
            zetaPow N (f * ((k : ℝ) - (j : ℝ))) := by
  rw [← mul_star_self_eq_norm_sq]
  unfold opaaf opcaf
  rw [star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [star_mul, star_star, star_zetaPow]
  have hzeta :
      zetaPow N (f * (k : ℝ)) * zetaPow N (-(f * (j : ℝ))) =
        zetaPow N (f * ((k : ℝ) - (j : ℝ))) := by
    rw [← zetaPow_add]; congr 1; ring
  rw [← hzeta]
  ring

/-- Double sum of shifted squared norms over all delays $\tau \in \mathrm{Fin}\,N$ and indices
$k \in \mathrm{Fin}\,N$ equals the square of the sequence energy. -/
private theorem sum_delay_shifted_norm_sq {N : ℕ} [NeZero N] (a : Fin N → ℂ) :
    (∑ τ : Fin N, ∑ k : Fin N,
      ‖a k‖ ^ 2 * ‖a (cyclicIdx N ((k : ℤ) + (τ : ℤ)))‖ ^ 2) = seqEnergy a ^ 2 := by
  rw [Finset.sum_comm]
  have hinner :
      ∀ k : Fin N,
        (∑ τ : Fin N, ‖a k‖ ^ 2 * ‖a (cyclicIdx N ((k : ℤ) + (τ : ℤ)))‖ ^ 2) =
          ‖a k‖ ^ 2 * seqEnergy a := by
    intro k
    rw [← Finset.mul_sum]
    congr 1
    have hshift :
        (∑ τ : Fin N, ‖a (cyclicIdx N ((k : ℤ) + (τ : ℤ)))‖ ^ 2) =
          ∑ τ : Fin N, ‖a (cyclicShiftEquiv N (k : ℤ) τ)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [cyclicShiftEquiv_apply, add_comm (k : ℤ) (τ : ℤ)]
    rw [hshift, (cyclicShiftEquiv N (k : ℤ)).sum_comp (fun x : Fin N ↦ ‖a x‖ ^ 2)]
    rfl
  simp_rw [hinner]
  rw [← Finset.sum_mul, ← seqEnergy_def, ← sq]

/-- Discrete constant-volume identity for the periodic auto-ambiguity function:
$\sum_{\tau=0}^{N-1} \sum_{f=0}^{N-1} |AF_{\mathbf{a}}(\tau, f)|^2 = N \|\mathbf{a}\|_2^4$. -/
theorem sum_paaf_norm_sq {N : ℕ} [NeZero N] (a : Fin N → ℂ) :
    (∑ τ : Fin N, ∑ f : Fin N, ‖paaf a τ f‖ ^ 2) = (N : ℝ) * seqEnergy a ^ 2 := by
  have hdelay :
      ∀ τ : Fin N,
        (∑ f : Fin N, ‖paaf a (τ : ℤ) (f : ℤ)‖ ^ 2) =
          (N : ℝ) * ∑ k : Fin N, ‖a k‖ ^ 2 * ‖a (cyclicIdx N ((k : ℤ) + (τ : ℤ)))‖ ^ 2 := by
    intro τ
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    have hcast :
        (∑ f : Fin N, ((‖paaf a (τ : ℤ) (f : ℤ)‖ ^ 2 : ℝ) : ℂ)) =
          ∑ f : Fin N, ((‖opaaf a (τ : ℤ) (f : ℝ)‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      have hf : opaaf a (τ : ℤ) (f : ℝ) = paaf a (τ : ℤ) (f : ℤ) := by
        exact_mod_cast opaaf_intCast a (τ : ℤ) (f : ℤ)
      rw [hf]
    rw [hcast]
    simp_rw [norm_sq_opaaf_eq_double_sum]
    rw [Finset.sum_comm]
    have hswap :
        (∑ k : Fin N, ∑ f : Fin N, ∑ j : Fin N,
          (a k * star (a (cyclicIdx N ((k : ℤ) + (τ : ℤ)))) *
            (star (a j) * a (cyclicIdx N ((j : ℤ) + (τ : ℤ))))) *
              zetaPow N ((f : ℝ) * ((k : ℝ) - (j : ℝ)))) =
        ∑ k : Fin N, ∑ j : Fin N,
          (a k * star (a (cyclicIdx N ((k : ℤ) + (τ : ℤ)))) *
            (star (a j) * a (cyclicIdx N ((j : ℤ) + (τ : ℤ))))) *
              (∑ f : Fin N, zetaPow N ((f : ℝ) * ((k : ℝ) - (j : ℝ)))) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hswap]
    simp_rw [sum_zetaPow_sub]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hnorm_k := mul_star_self_eq_norm_sq (a k)
    have hnorm_shift := mul_star_self_eq_norm_sq (a (cyclicIdx N ((k : ℤ) + (τ : ℤ))))
    calc
      a k * star (a (cyclicIdx N ((k : ℤ) + (τ : ℤ)))) *
          (star (a k) * a (cyclicIdx N ((k : ℤ) + (τ : ℤ)))) * (N : ℂ) =
          (N : ℂ) * (a k * star (a k)) *
            (a (cyclicIdx N ((k : ℤ) + (τ : ℤ))) *
              star (a (cyclicIdx N ((k : ℤ) + (τ : ℤ))))) := by ring
      _ = (N : ℂ) * ((‖a k‖ : ℂ) ^ 2 *
            (‖a (cyclicIdx N ((k : ℤ) + (τ : ℤ)))‖ : ℂ) ^ 2) := by
          rw [hnorm_k, hnorm_shift]; push_cast; ring
  simp_rw [hdelay]
  rw [← Finset.mul_sum, sum_delay_shifted_norm_sq]

/-- For a unimodular sequence $\mathbf{a}$ of length $N$, the discrete periodic auto-ambiguity
function satisfies the constant-volume property
$\sum_{\tau=0}^{N-1} \sum_{f=0}^{N-1} |AF_{\mathbf{a}}(\tau, f)|^2 = N^3$. -/
theorem IsUnimodular.sum_paaf_norm_sq {N : ℕ} [NeZero N] {a : Fin N → ℂ} (ha : IsUnimodular a) :
    (∑ τ : Fin N, ∑ f : Fin N, ‖paaf a τ f‖ ^ 2) = (N : ℝ) ^ 3 := by
  rw [Papers.arxiv_2409_17707.sum_paaf_norm_sq, ha.seqEnergy_eq]; ring

/-- Continuity of the root-of-unity frequency map $f \mapsto \zeta_N^{f x}$. -/
private theorem continuous_zetaPow_mul (N : ℕ) (x : ℝ) :
    Continuous (fun f : ℝ ↦ zetaPow N (f * x)) := by
  unfold zetaPow; fun_prop

/-- Continuous character orthogonality on $[0, N]$: for $k, j \in \mathrm{Fin}\,N$,
$\int_0^N \zeta_N^{f(k - j)}\,\mathrm{d}f = N \delta_{k,j}$. -/
theorem integral_zetaPow_sub (N : ℕ) [NeZero N] (k j : Fin N) :
    (∫ f in (0 : ℝ)..(N : ℝ), zetaPow N (f * ((k : ℝ) - (j : ℝ)))) =
      if k = j then (N : ℂ) else 0 := by
  split_ifs with hkj
  · subst hkj; simp
  · set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * ((((k : ℝ) - (j : ℝ)) / (N : ℝ) : ℝ) : ℂ)
    have hkj_ne : (k : ℝ) - (j : ℝ) ≠ 0 := fun hsub ↦
      hkj (Fin.ext (by exact_mod_cast sub_eq_zero.mp hsub))
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hc_ne : c ≠ 0 := by
      dsimp [c]
      refine mul_ne_zero (by simp [Real.pi_ne_zero, Complex.I_ne_zero]) ?_
      exact_mod_cast div_ne_zero hkj_ne hN_ne
    have hfun :
        (fun f : ℝ ↦ zetaPow N (f * ((k : ℝ) - (j : ℝ)))) =
          fun f : ℝ ↦ Complex.exp (c * (f : ℂ)) := by
      ext f; unfold zetaPow; dsimp [c]; congr 1; push_cast; ring
    rw [hfun]
    have hderiv :
        ∀ f ∈ Set.uIcc (0 : ℝ) (N : ℝ),
          HasDerivAt (fun x : ℝ ↦ c⁻¹ * Complex.exp (c * (x : ℂ)))
            (Complex.exp (c * (f : ℂ))) f := by
      intro f _
      have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) ((1 : ℝ) : ℂ) f := (hasDerivAt_id f).ofReal_comp
      have h2 : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) (c * ((1 : ℝ) : ℂ)) f := h1.const_mul c
      have h3 : HasDerivAt (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)))
          (Complex.exp (c * (f : ℂ)) * (c * ((1 : ℝ) : ℂ))) f := h2.cexp
      have h4 : HasDerivAt (fun x : ℝ ↦ c⁻¹ * Complex.exp (c * (x : ℂ)))
          (c⁻¹ * (Complex.exp (c * (f : ℂ)) * (c * ((1 : ℝ) : ℂ)))) f := h3.const_mul c⁻¹
      convert h4 using 1
      push_cast
      calc
        Complex.exp (c * (f : ℂ)) = (c⁻¹ * c) * Complex.exp (c * (f : ℂ)) := by
          rw [inv_mul_cancel₀ hc_ne, one_mul]
        _ = c⁻¹ * (Complex.exp (c * (f : ℂ)) * (c * 1)) := by ring
    have hint : IntervalIntegrable (fun f : ℝ ↦ Complex.exp (c * (f : ℂ)))
        MeasureTheory.volume (0 : ℝ) (N : ℝ) :=
      (by fun_prop : Continuous (fun f : ℝ ↦ Complex.exp (c * (f : ℂ)))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexpN : Complex.exp (c * ((N : ℝ) : ℂ)) = 1 := by
      have hval : Complex.exp (c * ((N : ℝ) : ℂ)) =
          zetaPow N ((((k : ℤ) - (j : ℤ) : ℤ) : ℝ) * (N : ℝ)) := by
        unfold zetaPow; dsimp [c]; congr 1; push_cast; ring
      rw [hval, zetaPow_nat]
    have hexp0 : Complex.exp (c * ((0 : ℝ) : ℂ)) = 1 := by simp
    rw [hexpN, hexp0, sub_self]

/-- Single-delay continuous Doppler energy identity for the oversampled periodic auto-ambiguity
function:
$\int_0^N |\widetilde{AF}_{\mathbf{a}}(\tau, f)|^2\,\mathrm{d}f =
N \sum_{k=0}^{N-1} |a[k]|^2 |a[\lfloor k + \tau \rfloor_N]|^2$. -/
theorem integral_opaaf_norm_sq {N : ℕ} [NeZero N] (a : Fin N → ℂ) (τ : ℤ) :
    (∫ f in (0 : ℝ)..(N : ℝ), ‖opaaf a τ f‖ ^ 2) =
      (N : ℝ) * ∑ k : Fin N, ‖a k‖ ^ 2 * ‖a (cyclicIdx N ((k : ℤ) + τ))‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [norm_sq_opaaf_eq_double_sum]
  rw [intervalIntegral.integral_finsetSum fun k _ ↦
      (by unfold zetaPow; fun_prop : Continuous _).intervalIntegrable _ _]
  have hinner :
      ∀ k : Fin N,
        (∫ f in (0 : ℝ)..(N : ℝ), ∑ j : Fin N,
          (a k * star (a (cyclicIdx N ((k : ℤ) + τ))) *
            (star (a j) * a (cyclicIdx N ((j : ℤ) + τ)))) *
              zetaPow N (f * ((k : ℝ) - (j : ℝ)))) =
          ((N : ℝ) : ℂ) * (((‖a k‖ ^ 2 : ℝ) : ℂ) *
            ((‖a (cyclicIdx N ((k : ℤ) + τ))‖ ^ 2 : ℝ) : ℂ)) := fun k ↦ by
    rw [intervalIntegral.integral_finsetSum]
    · have hterm : ∀ j : Fin N,
          (∫ f in (0 : ℝ)..(N : ℝ), (a k * star (a (cyclicIdx N ((k : ℤ) + τ))) *
            (star (a j) * a (cyclicIdx N ((j : ℤ) + τ)))) *
              zetaPow N (f * ((k : ℝ) - (j : ℝ)))) =
            (a k * star (a (cyclicIdx N ((k : ℤ) + τ))) *
              (star (a j) * a (cyclicIdx N ((j : ℤ) + τ)))) *
                if k = j then (N : ℂ) else 0 := fun j ↦ by
        rw [intervalIntegral.integral_const_mul, integral_zetaPow_sub]
      simp_rw [hterm]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hk := mul_star_self_eq_norm_sq (a k)
      have hs := mul_star_self_eq_norm_sq (a (cyclicIdx N ((k : ℤ) + τ)))
      calc a k * star (a (cyclicIdx N ((k : ℤ) + τ))) *
            (star (a k) * a (cyclicIdx N ((k : ℤ) + τ))) * (N : ℂ)
          = (N : ℂ) * ((a k * star (a k)) *
              (a (cyclicIdx N ((k : ℤ) + τ)) * star (a (cyclicIdx N ((k : ℤ) + τ))))) := by ring
        _ = ((N : ℝ) : ℂ) * (((‖a k‖ ^ 2 : ℝ) : ℂ) *
              ((‖a (cyclicIdx N ((k : ℤ) + τ))‖ ^ 2 : ℝ) : ℂ)) := by rw [hk, hs]; push_cast; ring
    · intro j _
      exact ((continuous_zetaPow_mul N ((k : ℝ) - (j : ℝ))).const_mul _).intervalIntegrable _ _
  simp_rw [hinner, ← Finset.mul_sum]; push_cast; rfl

/-- For any unimodular length-$N$ sequence and integer delay $\tau \in \mathbb{Z}$,
$\int_0^N |\widetilde{AF}_{\mathbf{a}}(\tau, f)|^2\,\mathrm{d}f = N^2$. -/
theorem IsUnimodular.integral_opaaf_norm_sq {N : ℕ} [NeZero N] {a : Fin N → ℂ}
    (ha : IsUnimodular a) (τ : ℤ) :
    (∫ f in (0 : ℝ)..(N : ℝ), ‖opaaf a τ f‖ ^ 2) = (N : ℝ) ^ 2 := by
  rw [Papers.arxiv_2409_17707.integral_opaaf_norm_sq]
  simp_rw [(isUnimodular_iff a).mp ha, one_pow, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

/-- Continuous constant-volume identity for the oversampled periodic auto-ambiguity function:
$\sum_{\tau=0}^{N-1} \int_0^N |\widetilde{AF}_{\mathbf{a}}(\tau, f)|^2\,\mathrm{d}f =
N \|\mathbf{a}\|_2^4$. -/
theorem sum_integral_opaaf_norm_sq {N : ℕ} [NeZero N] (a : Fin N → ℂ) :
    (∑ τ : Fin N, ∫ f in (0 : ℝ)..(N : ℝ), ‖opaaf a τ f‖ ^ 2) =
      (N : ℝ) * seqEnergy a ^ 2 := by
  simp_rw [integral_opaaf_norm_sq]
  rw [← Finset.mul_sum, sum_delay_shifted_norm_sq]

/-- For a unimodular sequence $\mathbf{a}$ of length $N$, the oversampled periodic auto-ambiguity
function satisfies the constant-volume property
$\sum_{\tau=0}^{N-1} \int_0^N |\widetilde{AF}_{\mathbf{a}}(\tau, f)|^2\,\mathrm{d}f = N^3$. -/
theorem IsUnimodular.sum_integral_opaaf_norm_sq {N : ℕ} [NeZero N] {a : Fin N → ℂ}
    (ha : IsUnimodular a) :
    (∑ τ : Fin N, ∫ f in (0 : ℝ)..(N : ℝ), ‖opaaf a τ f‖ ^ 2) = (N : ℝ) ^ 3 := by
  rw [Papers.arxiv_2409_17707.sum_integral_opaaf_norm_sq, ha.seqEnergy_eq]; ring

/-! ### Section IV.A, Remark 3 Bullet 4: Zero-Delay Dirichlet Kernel Formula and Counterexample -/

/-- For any unimodular length-$N$ sequence $\mathbf{a}$, the zero-delay oversampled auto-ambiguity
function reduces to the character sum
$\widetilde{AF}_{\mathbf{a}}(0, f) = \sum_{k=0}^{N-1} \zeta_N^{f k}$. -/
theorem IsUnimodular.opaaf_zero_left_eq_sum {N : ℕ} [NeZero N] {a : Fin N → ℂ}
    (ha : IsUnimodular a) (f : ℝ) :
    opaaf a 0 f = ∑ k : Fin N, zetaPow N (f * (k : ℝ)) := by
  unfold opaaf opcaf
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [add_zero, cyclicIdx_fin, ha.mul_star_self k, one_mul]

/-- For any unimodular length-$N$ sequence $\mathbf{a}$,
$\widetilde{AF}_{\mathbf{a}}(0, 0) = N$. -/
theorem IsUnimodular.opaaf_zero_left_zero {N : ℕ} [NeZero N] {a : Fin N → ℂ}
    (ha : IsUnimodular a) :
    opaaf a 0 0 = (N : ℂ) := by
  rw [ha.opaaf_zero_left_eq_sum]; simp

/-- Half-angle factorization $\exp(2 i \alpha) - 1 = \exp(i \alpha)\,(2 i \sin \alpha)$ for
$\alpha \in \mathbb{R}$. -/
private theorem exp_two_mul_I_sub_one (α : ℝ) :
    Complex.exp (2 * (α : ℂ) * Complex.I) - 1 =
      Complex.exp ((α : ℂ) * Complex.I) * (2 * Complex.I * (Real.sin α : ℂ)) := by
  rw [Complex.ofReal_sin, Complex.sin]
  have hpos :
      Complex.exp ((α : ℂ) * Complex.I) * Complex.exp ((α : ℂ) * Complex.I) =
        Complex.exp (2 * (α : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hneg :
      Complex.exp ((α : ℂ) * Complex.I) * Complex.exp (-(α : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    have h0 : (α : ℂ) * Complex.I + -(α : ℂ) * Complex.I = 0 := by ring
    rw [h0, Complex.exp_zero]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc
    Complex.exp (2 * (α : ℂ) * Complex.I) - 1 =
        Complex.exp ((α : ℂ) * Complex.I) * Complex.exp ((α : ℂ) * Complex.I) -
          Complex.exp ((α : ℂ) * Complex.I) * Complex.exp (-(α : ℂ) * Complex.I) := by
        rw [hpos, hneg]
    _ = Complex.exp ((α : ℂ) * Complex.I) *
          (2 * Complex.I *
            ((Complex.exp (-(α : ℂ) * Complex.I) - Complex.exp ((α : ℂ) * Complex.I)) *
              Complex.I / 2)) := by
        linear_combination
          -Complex.exp ((α : ℂ) * Complex.I) *
            (Complex.exp (-(α : ℂ) * Complex.I) - Complex.exp ((α : ℂ) * Complex.I)) * hI

/-- Closed-form Dirichlet-kernel evaluation of the zero-delay oversampled auto-ambiguity function
for any unimodular sequence $\mathbf{a}$ when $\sin(f\pi/N) \neq 0$:
$$\widetilde{AF}_{\mathbf{a}}(0, f) =
e^{i \pi f (N - 1)/N} \frac{\sin(f\pi)}{\sin(f\pi/N)}.$$ -/
theorem IsUnimodular.opaaf_zero_left_eq {N : ℕ} [NeZero N] {a : Fin N → ℂ}
    (ha : IsUnimodular a) {f : ℝ} (hf : Real.sin (f * Real.pi / (N : ℝ)) ≠ 0) :
    opaaf a 0 f =
      Complex.exp (Complex.I * (Real.pi * f * ((N : ℝ) - 1) / (N : ℝ))) *
        ((Real.sin (f * Real.pi) / Real.sin (f * Real.pi / (N : ℝ)) : ℝ) : ℂ) := by
  rw [ha.opaaf_zero_left_eq_sum]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ zetaPow N (f * (k : ℝ)))]
  have hpow :
      (∑ k ∈ Finset.range N, zetaPow N (f * (k : ℝ))) =
        ∑ k ∈ Finset.range N, (zetaPow N f) ^ k :=
    Finset.sum_congr rfl fun k _ ↦ zetaPow_mul_natCast N f k
  rw [hpow]
  set θ : ℝ := f * Real.pi / (N : ℝ)
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hzeta_f : zetaPow N f = Complex.exp (2 * (θ : ℂ) * Complex.I) := by
    unfold zetaPow; dsimp [θ]; congr 1; push_cast; ring
  have hzeta_Nf : (zetaPow N f) ^ N = Complex.exp (2 * ((f * Real.pi : ℝ) : ℂ) * Complex.I) := by
    rw [← zetaPow_mul_natCast]; unfold zetaPow; congr 1
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    push_cast; field_simp [hNc]
  have hdenom_eq :
      zetaPow N f - 1 =
        Complex.exp ((θ : ℂ) * Complex.I) * (2 * Complex.I * (Real.sin θ : ℂ)) := by
    rw [hzeta_f, exp_two_mul_I_sub_one]
  have hnum_eq :
      (zetaPow N f) ^ N - 1 =
        Complex.exp (((f * Real.pi : ℝ) : ℂ) * Complex.I) *
          (2 * Complex.I * (Real.sin (f * Real.pi) : ℂ)) := by
    rw [hzeta_Nf, exp_two_mul_I_sub_one]
  have hsin_ne : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf
  have h2I_ne : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hdenom_ne : zetaPow N f - 1 ≠ 0 := by
    rw [hdenom_eq]
    exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero h2I_ne hsin_ne)
  apply mul_right_cancel₀ hdenom_ne
  rw [geom_sum_mul, hnum_eq, hdenom_eq]
  have hexp_split :
      Complex.exp (((f * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp
            (Complex.I * ((Real.pi : ℂ) * (f : ℂ) * (((N : ℝ) : ℂ) - 1) / ((N : ℝ) : ℂ))) *
          Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1; dsimp [θ]
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    push_cast; field_simp [hNc]; ring
  rw [hexp_split]
  have hdiv_cancel :
      ((Real.sin (f * Real.pi) / Real.sin θ : ℝ) : ℂ) * (Real.sin θ : ℂ) =
        (Real.sin (f * Real.pi) : ℂ) := by
    rw [Complex.ofReal_div]
    exact div_mul_cancel₀ _ hsin_ne
  rw [← hdiv_cancel]
  ring

/-- Sharp zero-delay magnitude formula for any unimodular length-$N$ sequence $\mathbf{a}$ when
$\sin(f\pi/N) \neq 0$:
$$|\widetilde{AF}_{\mathbf{a}}(0, f)| = \left|\frac{\sin(f\pi)}{\sin(f\pi/N)}\right|.$$ -/
theorem IsUnimodular.norm_opaaf_zero_left {N : ℕ} [NeZero N] {a : Fin N → ℂ}
    (ha : IsUnimodular a) {f : ℝ} (hf : Real.sin (f * Real.pi / (N : ℝ)) ≠ 0) :
    ‖opaaf a 0 f‖ = |Real.sin (f * Real.pi) / Real.sin (f * Real.pi / (N : ℝ))| := by
  rw [ha.opaaf_zero_left_eq hf, norm_mul]
  have hexp_norm :
      ‖Complex.exp
        (Complex.I * ((Real.pi : ℂ) * (f : ℂ) * (((N : ℝ) : ℂ) - 1) / ((N : ℝ) : ℂ)))‖ = 1 := by
    have hcast :
        Complex.I * ((Real.pi : ℂ) * (f : ℂ) * (((N : ℝ) : ℂ) - 1) / ((N : ℝ) : ℂ)) =
          ((Real.pi * f * ((N : ℝ) - 1) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hcast]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hexp_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- When the Dirichlet ratio $\sin(f\pi)/\sin(f\pi/N)$ is nonnegative, the zero-delay O-AF
magnitude satisfies $|\widetilde{AF}_{\mathbf{a}}(0, f)| = \frac{\sin(f\pi)}{\sin(f\pi/N)}$. -/
theorem IsUnimodular.norm_opaaf_zero_left_of_nonneg {N : ℕ} [NeZero N] {a : Fin N → ℂ}
    (ha : IsUnimodular a) {f : ℝ} (hf : Real.sin (f * Real.pi / (N : ℝ)) ≠ 0)
    (hpos : 0 ≤ Real.sin (f * Real.pi) / Real.sin (f * Real.pi / (N : ℝ))) :
    ‖opaaf a 0 f‖ = Real.sin (f * Real.pi) / Real.sin (f * Real.pi / (N : ℝ)) := by
  rw [ha.norm_opaaf_zero_left hf, abs_of_nonneg hpos]

/-- Counterexample showing that the unbarred zero-delay formula
$|\widetilde{AF}_{\mathbf{a}}(0, f)| = \frac{\sin(f\pi)}{\sin(f\pi/N)}$ in Remark 3 bullet 4 fails
without absolute value bars on the right-hand side: at $N = 2$ and $f = 3/2$, the ratio
$\sin(3\pi/2)/\sin(3\pi/4) = -\sqrt{2}$ is strictly negative whereas
$|\widetilde{AF}_{\mathbf{a}}(0, 3/2)| \ge 0$. -/
theorem erratum_remark3_zero_delay_signed_counterexample :
    ∃ a : Fin 2 → ℂ,
      IsUnimodular a ∧
      Real.sin ((3 / 2 : ℝ) * Real.pi / (2 : ℝ)) ≠ 0 ∧
      Real.sin ((3 / 2 : ℝ) * Real.pi) / Real.sin ((3 / 2 : ℝ) * Real.pi / (2 : ℝ)) < 0 ∧
      ‖opaaf a 0 (3 / 2 : ℝ)‖ ≠
        Real.sin ((3 / 2 : ℝ) * Real.pi) / Real.sin ((3 / 2 : ℝ) * Real.pi / (2 : ℝ)) := by
  let a : Fin 2 → ℂ := ![1, 1]
  have ha : IsUnimodular a := by
    rw [isUnimodular_iff]
    intro k
    fin_cases k <;> simp [a]
  have harg1 : (3 / 2 : ℝ) * Real.pi / (2 : ℝ) = Real.pi - Real.pi / 4 := by ring
  have hsin_denom : Real.sin ((3 / 2 : ℝ) * Real.pi / (2 : ℝ)) = Real.sqrt 2 / 2 := by
    rw [harg1, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hdenom_pos : 0 < Real.sin ((3 / 2 : ℝ) * Real.pi / (2 : ℝ)) := by
    rw [hsin_denom]; positivity
  have harg2 : (3 / 2 : ℝ) * Real.pi = Real.pi / 2 + Real.pi := by ring
  have hsin_num : Real.sin ((3 / 2 : ℝ) * Real.pi) = -1 := by
    rw [harg2, Real.sin_add_pi, Real.sin_pi_div_two]
  have hratio_neg :
      Real.sin ((3 / 2 : ℝ) * Real.pi) / Real.sin ((3 / 2 : ℝ) * Real.pi / (2 : ℝ)) < 0 :=
    div_neg_of_neg_of_pos (by linarith [hsin_num]) hdenom_pos
  refine ⟨a, ha, ne_of_gt hdenom_pos, hratio_neg, ?_⟩
  have hnorm_nonneg : 0 ≤ ‖opaaf a 0 (3 / 2 : ℝ)‖ := norm_nonneg _
  linarith

/-! ### Section IV.A: Oversampled ISL and O-ZAZ / O-LAZ Sequences -/

/-- The punctured integer delay zone $[-Z, Z] \setminus \{0\}$ of half-width $Z \in \mathbb{N}$
used in the oversampled ISL metric. -/
def delayZone (Z : ℕ) : Finset ℤ :=
  (Finset.Icc (-(Z : ℤ)) (Z : ℤ)).erase 0

/-- Membership in `delayZone Z` is equivalent to $-Z \le \tau \le Z$ and $\tau \neq 0$. -/
@[simp, grind =]
theorem mem_delayZone_iff {Z : ℕ} {τ : ℤ} :
    τ ∈ delayZone Z ↔ τ ≠ 0 ∧ -(Z : ℤ) ≤ τ ∧ τ ≤ (Z : ℤ) := by
  simp [delayZone]

/-- The integrated sidelobe level of the oversampled ambiguity function
$$\mathrm{ISL}_{\widetilde{AF}}(\mathbf{a}; Z \times F_r) =
\sum_{\substack{\tau = -Z \\ \tau \neq 0}}^Z \int_{-F_r}^{F_r}
|\widetilde{AF}_{\mathbf{a}}(\tau, f)|^2\,\mathrm{d}f$$
over an oversampled ambiguity zone of size $Z \times F_r$. -/
noncomputable def islOAF {N : ℕ} [NeZero N] (a : Fin N → ℂ) (Z : ℕ) (F_r : ℝ) : ℝ :=
  ∑ τ ∈ delayZone Z, ∫ f in (-F_r)..F_r, ‖opaaf a τ f‖ ^ 2

/-- Definitional unfolding of `islOAF`. -/
theorem islOAF_def {N : ℕ} [NeZero N] (a : Fin N → ℂ) (Z : ℕ) (F_r : ℝ) :
    islOAF a Z F_r = ∑ τ ∈ delayZone Z, ∫ f in (-F_r)..F_r, ‖opaaf a τ f‖ ^ 2 := by rfl

/-- A sequence $\mathbf{a}$ is an oversampled zero ambiguity zone (O-ZAZ) sequence of size
$Z \times F_r$ if $\mathrm{ISL}_{\widetilde{AF}}(\mathbf{a}; Z \times F_r) = 0$. -/
def IsOZAZ {N : ℕ} [NeZero N] (a : Fin N → ℂ) (Z : ℕ) (F_r : ℝ) : Prop :=
  islOAF a Z F_r = 0

/-- Definitional unfolding of `IsOZAZ`. -/
@[simp, grind =]
theorem isOZAZ_iff {N : ℕ} [NeZero N] (a : Fin N → ℂ) (Z : ℕ) (F_r : ℝ) :
    IsOZAZ a Z F_r ↔ islOAF a Z F_r = 0 := Iff.rfl

/-- A sequence $\mathbf{a}$ is an oversampled low ambiguity zone (O-LAZ) sequence of size
$Z \times F_r$ at threshold $\varepsilon > 0$ if
$\mathrm{ISL}_{\widetilde{AF}}(\mathbf{a}; Z \times F_r) < \varepsilon$. -/
def IsOLAZ {N : ℕ} [NeZero N] (a : Fin N → ℂ) (Z : ℕ) (F_r ε : ℝ) : Prop :=
  islOAF a Z F_r < ε

/-- Definitional unfolding of `IsOLAZ`. -/
@[simp, grind =]
theorem isOLAZ_iff {N : ℕ} [NeZero N] (a : Fin N → ℂ) (Z : ℕ) (F_r ε : ℝ) :
    IsOLAZ a Z F_r ε ↔ islOAF a Z F_r < ε := Iff.rfl

/-- For fixed sequences $\mathbf{a}, \mathbf{b}$ and delay shift $\tau \in \mathbb{Z}$, the
oversampled cross-ambiguity function $f \mapsto \widetilde{AF}_{\mathbf{a},\mathbf{b}}(\tau, f)$ is
continuous on $\mathbb{R}$. -/
theorem continuous_opcaf {N : ℕ} [NeZero N] (a b : Fin N → ℂ) (τ : ℤ) :
    Continuous (fun f : ℝ ↦ opcaf a b τ f) := by
  unfold opcaf zetaPow
  fun_prop

/-- For a fixed sequence $\mathbf{a}$ and delay shift $\tau \in \mathbb{Z}$, the oversampled
auto-ambiguity function $f \mapsto \widetilde{AF}_{\mathbf{a}}(\tau, f)$ is continuous on
$\mathbb{R}$. -/
theorem continuous_opaaf {N : ℕ} [NeZero N] (a : Fin N → ℂ) (τ : ℤ) :
    Continuous (fun f : ℝ ↦ opaaf a τ f) :=
  continuous_opcaf a a τ

/-- The squared magnitude $f \mapsto |\widetilde{AF}_{\mathbf{a}}(\tau, f)|^2$ is interval
integrable on any compact interval $[c, d] \subseteq \mathbb{R}$. -/
theorem intervalIntegrable_norm_opaaf_sq {N : ℕ} [NeZero N] (a : Fin N → ℂ) (τ : ℤ) (c d : ℝ) :
    IntervalIntegrable (fun f : ℝ ↦ ‖opaaf a τ f‖ ^ 2) MeasureTheory.volume c d :=
  (((continuous_opaaf a τ).norm).pow 2).intervalIntegrable c d

/-- Whenever $F_r \ge 0$, the oversampled integrated sidelobe level
$\mathrm{ISL}_{\widetilde{AF}}(\mathbf{a}; Z \times F_r)$ is nonnegative. -/
theorem islOAF_nonneg {N : ℕ} [NeZero N] (a : Fin N → ℂ) (Z : ℕ) {F_r : ℝ} (hF : 0 ≤ F_r) :
    0 ≤ islOAF a Z F_r := by
  unfold islOAF
  apply Finset.sum_nonneg
  intro τ _
  apply intervalIntegral.integral_nonneg (by linarith)
  intro f _
  exact sq_nonneg ‖opaaf a τ f‖

/-- Every O-ZAZ sequence of size $Z \times F_r$ is an O-LAZ sequence of size $Z \times F_r$ for any
positive threshold $\varepsilon > 0$. -/
theorem IsOZAZ.isOLAZ {N : ℕ} [NeZero N] {a : Fin N → ℂ} {Z : ℕ} {F_r : ℝ}
    (h : IsOZAZ a Z F_r) {ε : ℝ} (hε : 0 < ε) : IsOLAZ a Z F_r ε := by
  unfold IsOLAZ; rwa [h]

/-- If $\int_{-F_r}^{F_r} |\widetilde{AF}_{\mathbf{a}}(\tau, x)|^2\,\mathrm{d}x = 0$, then
$\widetilde{AF}_{\mathbf{a}}(\tau, f) = 0$ on $(-F_r, F_r)$. -/
private theorem opaaf_eq_zero_of_integral_eq_zero {N : ℕ} [NeZero N] {a : Fin N → ℂ} {τ : ℤ}
    {F_r : ℝ} (hint0 : (∫ x in (-F_r)..F_r, ‖opaaf a τ x‖ ^ 2) = 0)
    {f : ℝ} (hf : f ∈ Set.Ioo (-F_r) F_r) : opaaf a τ f = 0 := by
  by_contra hne
  rcases Metric.continuous_iff.mp ((continuous_opaaf a τ).norm.pow 2)
    f (‖opaaf a τ f‖ ^ 2 / 2) (by positivity) with ⟨δ, hδ, hball⟩
  set m : ℝ := min (f - (-F_r)) (F_r - f)
  set ε : ℝ := min (δ / 2) m
  have hm : 0 < m := lt_min (by linarith [hf.1]) (by linarith [hf.2])
  have hε : 0 < ε := lt_min (by linarith) hm
  have hlo : (∫ _ in (f - ε)..(f + ε), ‖opaaf a τ f‖ ^ 2 / 2) ≤
      ∫ x in (f - ε)..(f + ε), ‖opaaf a τ x‖ ^ 2 :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (intervalIntegrable_norm_opaaf_sq a τ (f - ε) (f + ε)) fun x hx ↦ by
      have hlt := hball x (by rw [Real.dist_eq, abs_lt]; constructor <;>
        linarith [hx.1, hx.2, min_le_left (δ / 2) m])
      dsimp only [Pi.pow_apply] at hlt
      rw [Real.dist_eq, abs_lt] at hlt; linarith
  have hsub : (∫ x in (f - ε)..(f + ε), ‖opaaf a τ x‖ ^ 2) ≤
      ∫ x in (-F_r)..F_r, ‖opaaf a τ x‖ ^ 2 :=
    intervalIntegral.integral_mono_interval
      (by linarith [min_le_right (δ / 2) m, min_le_left (f - (-F_r)) (F_r - f)])
      (by linarith)
      (by linarith [min_le_right (δ / 2) m, min_le_right (f - (-F_r)) (F_r - f)])
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (intervalIntegrable_norm_opaaf_sq a τ (-F_r) F_r)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlo
  have hpos : 0 < ((f + ε) - (f - ε)) * (‖opaaf a τ f‖ ^ 2 / 2) :=
    mul_pos (by linarith) (by positivity)
  linarith [hlo, hsub, hint0, hpos]

/-- Every O-ZAZ sequence of size $Z \times F_r$ with $F_r > 0$ is automatically a ZCZ sequence of
width $Z$ (formalizing the Appendix I implication from oversampled ISL to $\mathrm{CR}_1$). -/
theorem IsOZAZ.isZCZ {N : ℕ} [NeZero N] {a : Fin N → ℂ} {Z : ℕ} {F_r : ℝ}
    (hF : 0 < F_r) (h : IsOZAZ a Z F_r) : IsZCZ a Z := by
  rw [isZCZ_iff_forall_pacf_eq_zero]
  rw [isOZAZ_iff, islOAF_def, Finset.sum_eq_zero_iff_of_nonneg fun τ _ ↦
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _] at h
  intro τ hτ
  rw [Finset.mem_Icc] at hτ
  rw [← opaaf_zero_right]
  exact opaaf_eq_zero_of_integral_eq_zero
    (h τ (mem_delayZone_iff.mpr ⟨by omega, by omega, by omega⟩)) ⟨by linarith, hF⟩

/-- For any nontrivial delay zone $Z \ge 1$ and positive Doppler bandwidth $F_r > 0$, no unimodular
length-$N$ sequence can be an O-ZAZ sequence of size $Z \times F_r$. -/
theorem IsUnimodular.not_isOZAZ {N Z : ℕ} [NeZero N] {a : Fin N → ℂ}
    (ha : IsUnimodular a) (hZ : 1 ≤ Z) {F_r : ℝ} (hF : 0 < F_r) :
    ¬ IsOZAZ a Z F_r := by
  intro h
  rw [isOZAZ_iff, islOAF_def, Finset.sum_eq_zero_iff_of_nonneg fun τ _ ↦
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _] at h
  have hint0 := h 1 (mem_delayZone_iff.mpr ⟨one_ne_zero, by omega, by omega⟩)
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  let c : Fin N → ℂ := fun k ↦ a k * star (a (cyclicIdx N ((k : ℤ) + 1)))
  let P : Polynomial ℂ := ∑ k : Fin N, Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)
  have hP0 : P ≠ 0 := fun hP ↦ by
    have hcoeff : ∀ s : Finset (Fin N),
        (∑ k ∈ s, Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)).coeff 0 =
          ∑ k ∈ s, (Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)).coeff 0 := fun s ↦ by
      induction s using Finset.induction with
      | empty => simp | insert _ _ ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih,
          Finset.sum_insert ha]
    have hc0 : P.coeff 0 = c ⟨0, NeZero.pos N⟩ := by
      dsimp only [P]; rw [hcoeff Finset.univ]; simp only [Polynomial.coeff_C_mul_X_pow]
      refine (Finset.sum_eq_single (0 : Fin N) (fun k _ hk ↦ ?_)
        (fun h0 ↦ (h0 (Finset.mem_univ _)).elim)).trans (by simp)
      split_ifs with h0
      · exact (hk (Fin.ext h0.symm)).elim
      · rfl
    have hnorm : ‖c ⟨0, NeZero.pos N⟩‖ = 1 := by simp [c, (isUnimodular_iff a).mp ha]
    rw [hP, Polynomial.coeff_zero] at hc0; rw [← hc0, norm_zero] at hnorm; exact zero_ne_one hnorm
  have hdeg : P.natDegree < N :=
    lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦
      (Polynomial.natDegree_C_mul_X_pow_le (c k) k).trans (Nat.le_pred_of_lt k.isLt))
      (Nat.sub_lt (NeZero.pos N) Nat.one_pos)
  let δ : ℝ := min (F_r / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  let r : Fin N → ℂ := fun j ↦ zetaPow N (((j : ℝ) / (N : ℝ)) * δ)
  have hr_inj : Function.Injective r := fun i j hij ↦ by
    have hθ : ∀ k : Fin N, 2 * Real.pi * (((k : ℝ) / N * δ) / N) ∈ Set.Icc 0 Real.pi := fun k ↦ by
      have hkN : (k : ℝ) / N ≤ 1 := (div_le_one hN).mpr (Nat.cast_le.mpr k.isLt.le)
      have h1N : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (NeZero.pos N)
      have hfrac : (k : ℝ) / N * δ / N ≤ 1 / 2 := by
        rw [div_le_iff₀ hN]; nlinarith [min_le_right (F_r / 2) (1 / 2)]
      exact ⟨by positivity, by nlinarith [Real.pi_pos]⟩
    have hre : ∀ k : Fin N,
        (r k).re = Real.cos (2 * Real.pi * (((k : ℝ) / N * δ) / N)) := fun k ↦ by
      have hrk : r k =
          Complex.exp (((2 * Real.pi * (((k : ℝ) / N * δ) / N) : ℝ) : ℂ) * Complex.I) := by
        dsimp only [r, zetaPow]; congr 1; push_cast; ring
      rw [hrk, Complex.exp_ofReal_mul_I_re]
    have heq := Real.strictAntiOn_cos.injOn (hθ i) (hθ j) (by rw [← hre i, ← hre j, hij])
    exact Fin.ext (Nat.cast_injective (by
      field_simp [Real.pi_ne_zero, hδ.ne', hN.ne'] at heq; exact heq))
  have hsub : Finset.univ.image r ⊆ P.roots.toFinset := fun z hz ↦ by
    rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
    refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP0).mpr ?_)
    have hjN : (j : ℝ) / N < 1 := (div_lt_one hN).mpr (Nat.cast_lt.mpr j.isLt)
    have hmem : ((j : ℝ) / N * δ) ∈ Set.Ioo (-F_r) F_r :=
      ⟨by linarith [show 0 ≤ (j : ℝ) / N * δ by positivity],
        by nlinarith [min_le_left (F_r / 2) (1 / 2)]⟩
    have hev : ∀ s : Finset (Fin N),
        (∑ k ∈ s, Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)).eval (r j) =
          ∑ k ∈ s, (Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)).eval (r j) := fun s ↦ by
      induction s using Finset.induction with
      | empty => simp | insert _ _ ha ih => rw [Finset.sum_insert ha, Polynomial.eval_add, ih,
          Finset.sum_insert ha]
    dsimp only [P]; rw [Polynomial.IsRoot, hev Finset.univ]
    simpa [r, zetaPow_mul_natCast, opaaf_def, opcaf_def, c] using
      opaaf_eq_zero_of_integral_eq_zero hint0 hmem
  have hcard := (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
  rw [Finset.card_image_of_injective _ hr_inj, Finset.card_univ, Fintype.card_fin] at hcard; omega

/-- For any unimodular length-$N$ sequence, $Z \ge 1$, and $F_r > 0$, the oversampled ISL
$\mathrm{ISL}_{\widetilde{AF}}(\mathbf{a}; Z \times F_r)$ is strictly positive. -/
theorem IsUnimodular.islOAF_pos {N Z : ℕ} [NeZero N] {a : Fin N → ℂ}
    (ha : IsUnimodular a) (hZ : 1 ≤ Z) {F_r : ℝ} (hF : 0 < F_r) :
    0 < islOAF a Z F_r :=
  lt_of_le_of_ne (islOAF_nonneg a Z (le_of_lt hF)) (Ne.symm (ha.not_isOZAZ hZ hF))

/-- Non-degenerate joint witness for `IsUnimodular`, `IsOLAZ`, and `IsLAZ`: the non-constant
length-$2$ unimodular sequence $\mathbf{a} = [1, i]^\mathrm{T}$ satisfies `IsOLAZ a 1 (1/4) 5`
and `IsLAZ a 1 1 25`. -/
theorem isOLAZ_nondegenerate_witness :
    let a : Fin 2 → ℂ := ![1, Complex.I]
    IsUnimodular a ∧ IsOLAZ a 1 (1 / 4 : ℝ) 5 ∧ IsLAZ a 1 1 25 := by
  dsimp only
  set a : Fin 2 → ℂ := ![1, Complex.I]
  have ha : IsUnimodular a := by rw [isUnimodular_iff]; intro k; fin_cases k <;> simp [a]
  have hbound : ∀ (τ : ℤ) (f : ℝ), ‖opaaf a τ f‖ ≤ 2 := fun τ f ↦ by
    rw [opaaf_def, opcaf_def]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k : Fin 2, ‖a k * star (a (cyclicIdx 2 ((k : ℤ) + τ))) *
        zetaPow 2 (f * (k : ℝ))‖ = 1 := fun k ↦ by
      rw [norm_mul, norm_mul, norm_star, (isUnimodular_iff a).mp ha k,
        (isUnimodular_iff a).mp ha _, norm_zetaPow, mul_one, mul_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_num
  have h_olaz : IsOLAZ a 1 (1 / 4 : ℝ) 5 := by
    rw [isOLAZ_iff, islOAF_def]
    have hzone : delayZone 1 = {(-1 : ℤ), (1 : ℤ)} := by ext τ; simp [mem_delayZone_iff]; omega
    have hint_le : ∀ τ : ℤ, (∫ f in (-(1 / 4 : ℝ))..(1 / 4 : ℝ), ‖opaaf a τ f‖ ^ 2) ≤ 2 :=
      fun τ ↦ by
        have h1 := intervalIntegral.integral_mono_on (a := -(1 / 4 : ℝ)) (b := (1 / 4 : ℝ))
          (by norm_num) (intervalIntegrable_norm_opaaf_sq a τ _ _)
          (intervalIntegrable_const (c := (4 : ℝ)))
          fun f _ ↦ by nlinarith [norm_nonneg (opaaf a τ f), hbound τ f]
        rw [intervalIntegral.integral_const, smul_eq_mul] at h1; linarith
    rw [hzone, Finset.sum_pair (by decide : (-1 : ℤ) ≠ 1)]; linarith [hint_le (-1), hint_le 1]
  have h_laz : IsLAZ a 1 1 25 := by
    rw [isLAZ_iff, islAF_def]
    simp only [Nat.cast_one]
    have hIcc1 : Finset.Icc (1 : ℤ) 1 = {1} := by decide
    have hIcc_f : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
    have hpaaf : ∀ f : ℤ, ‖paaf a 1 f‖ ^ 2 ≤ 4 := fun f ↦ by
      rw [← opaaf_intCast]; nlinarith [norm_nonneg (opaaf a 1 (f : ℝ)), hbound 1 (f : ℝ)]
    rw [hIcc1, Finset.sum_singleton, hIcc_f, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    linarith [hpaaf (-1), hpaaf 0, hpaaf 1]
  exact ⟨ha, h_olaz, h_laz⟩

end Papers.arxiv_2409_17707
