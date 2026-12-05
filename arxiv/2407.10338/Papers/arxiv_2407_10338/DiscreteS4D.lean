module

/- Source paper provenance (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiazhong Mei and J. Nathan Kutz,
   "Long Sequence Decoder Network for Mobile Sensing", arXiv:2407.10338 (v1),
   https://arxiv.org/abs/2407.10338v1. Dedicated to the public domain under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   definitions, statements, and proofs formalized in Lean 4; no endorsement by the original
   authors is implied.
-/

public import PaperLib.Optimization.Control.Controllability.Basic
public import Papers.arxiv_2407_10338.ButterworthFilter
public import Papers.arxiv_2407_10338.StateSpace

/-!
# Discrete-Time S4D Convolution, Zero-Order Hold, Recurrence Equivalence, and `S4DLayer`

Formalization of the discrete-time diagonal state-space (S4D) layer mechanics from Section 2
(`2-method.tex`, `arXiv:2407.10338v1`) of Jiazhong Mei and J. Nathan Kutz, *Long Sequence Decoder
Network for Mobile Sensing*:

1. **Discrete causal convolution**: `MobileSensing.causalSeqConv` over general semirings/rings,
   strict temporal causality (`MobileSensing.causalSeqConv_causal`), linearity, and associativity
   (`MobileSensing.causalSeqConv_assoc`), plus modewise Vandermonde expansion on
   `MobileSensing.s4dDiscreteKernel`.
2. **Zero-order hold (ZOH) discretization and cutoff control**: `MobileSensing.zohPole` mapping
   continuous-time eigenvalues $a_n$ with $\mathrm{Re}(a_n) < 0$ and step size $\Delta > 0$ into
   the open unit disk ($\|\exp(\Delta a_n)\| < 1$), specialized to S4D-Lin, S4D-Inv, S4D-BW, and
   Butterworth poles, together with step-size cutoff control
   `MobileSensing.zohPole_butterworthPole_eq`.
3. **Conjugate symmetry and real-valued discrete kernels**: proof that conjugate-symmetric diagonal
   S4D parameters produce real discrete convolution kernels
   (`MobileSensing.s4dDiscreteKernel_im_eq_zero`, specialized to discretized S4D-BW via
   `MobileSensing.star_butterworthResidue`).
4. **Convolutional–recurrent equivalence**: exact equivalence between causal convolution with
   `MobileSensing.s4dDiscreteKernel` and the discrete linear recurrence `Matrix.controlTrajectory`
   (`MobileSensing.dotProduct_s4dRecurrentState_eq_causalSeqConv`).
5. **Authentic multi-feature `S4DLayer`**: `MobileSensing.S4DLayer` carrying genuine per-feature
   complex diagonal parameters `(aBar, B, C)` with both `applyFeature` (real causal convolution)
   and `recurrentOutput` (state-space rollout via `Matrix.controlTrajectory`), proved equal on the
   real part unconditionally and identically equal under conjugate symmetry, with canonical
   constructors `MobileSensing.S4DLayer.butterworthBW` and `MobileSensing.S4DLayer.s4dLin`.

## Main declarations

- `MobileSensing.causalSeqConv`, `MobileSensing.causalSeqConv_zero`,
  `MobileSensing.causalSeqConv_congr_le`, `MobileSensing.causalSeqConv_causal`,
  `MobileSensing.causalSeqConv_add_right`, `MobileSensing.causalSeqConv_sub_right`,
  `MobileSensing.causalSeqConv_smul_right`, `MobileSensing.causalSeqConv_assoc`,
  `MobileSensing.causalSeqConv_s4dDiscreteKernel`.
- `MobileSensing.zohPole`, `MobileSensing.norm_zohPole`, `MobileSensing.norm_zohPole_lt_one`,
  `MobileSensing.norm_zohPole_s4dLinDiag_lt_one`, `MobileSensing.norm_zohPole_s4dInvDiag_lt_one`,
  `MobileSensing.norm_zohPole_s4dBWPole_lt_one`,
  `MobileSensing.norm_zohPole_butterworthPole_lt_one`,
  `MobileSensing.zohPole_butterworthPole_eq`.
- `MobileSensing.s4dDiscreteKernel_im_eq_zero`, `MobileSensing.s4dDiscreteKernel_bw_im_eq_zero`.
- `MobileSensing.s4dRecurrentState`, `MobileSensing.dotProduct_s4dRecurrentState_eq_causalSeqConv`.
- `MobileSensing.S4DLayer`, `MobileSensing.S4DLayer.kernel`, `MobileSensing.S4DLayer.applyFeature`,
  `MobileSensing.S4DLayer.recurrentOutput`,
  `MobileSensing.S4DLayer.recurrentOutput_re_eq_applyFeature`,
  `MobileSensing.S4DLayer.recurrentOutput_eq_applyFeature`, `MobileSensing.S4DLayer.butterworthBW`,
  `MobileSensing.S4DLayer.s4dLin`, `MobileSensing.exists_s4dLayer_bw_witness`.

## Source correspondence

From `arXiv:2407.10338v1`:
- `2-method.tex`, Section 2.1 (`State Space Models and S4`, lines 18--26, 45--55): convolutional
  and recurrent equivalence (`s4dRecurrentState`, `dotProduct_s4dRecurrentState_eq_causalSeqConv`),
  independent per-feature SSMs (`S4DLayer`).
- `2-method.tex`, Section 2.2 (`S4D`, lines 59--74): `zohPole` for `s4dInvDiag` / `s4dLinDiag` and
  `S4DLayer.s4dLin`.
- `2-method.tex`, Section 2.3 (`Robust S4D and S4D-BW layer`, lines 139--150): discrete step-size
  cutoff control (`zohPole_butterworthPole_eq`), real discrete kernel under conjugate symmetry
  (`s4dDiscreteKernel_bw_im_eq_zero`), and `S4DLayer.butterworthBW`.

## Formalization Notes

None.
-/

@[expose] public section

namespace MobileSensing

open scoped Matrix

/-! ### 1. Discrete-Time Causal Sequence Convolution -/

section CausalConvolution

variable {R : Type*} [Semiring R]

/-- Discrete-time causal sequence convolution `∑ j ∈ Finset.range (t + 1), K j * u (t - j)`. -/
def causalSeqConv (K u : ℕ → R) (t : ℕ) : R :=
  ∑ j ∈ Finset.range (t + 1), K j * u (t - j)

theorem causalSeqConv_def (K u : ℕ → R) :
    causalSeqConv K u = fun t ↦ ∑ j ∈ Finset.range (t + 1), K j * u (t - j) := rfl

@[simp, grind =] theorem causalSeqConv_apply (K u : ℕ → R) (t : ℕ) :
    causalSeqConv K u t = ∑ j ∈ Finset.range (t + 1), K j * u (t - j) := rfl

/-- At `t = 0`, discrete causal convolution evaluates to `K 0 * u 0`. -/
theorem causalSeqConv_zero (K u : ℕ → R) : causalSeqConv K u 0 = K 0 * u 0 := by simp

/-- Congruence of `causalSeqConv` on indices `0..t`. -/
theorem causalSeqConv_congr_le {K₁ K₂ u₁ u₂ : ℕ → R} {t : ℕ}
    (hK : ∀ j ≤ t, K₁ j = K₂ j) (hu : ∀ j ≤ t, u₁ j = u₂ j) :
    causalSeqConv K₁ u₁ t = causalSeqConv K₂ u₂ t := by
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [hK j hjt, hu (t - j) (Nat.sub_le t j)]

/-- **Strict temporal causality**: agreeing on `0..t` gives identical outputs at step `t`. -/
theorem causalSeqConv_causal (K : ℕ → R) {u₁ u₂ : ℕ → R} {t : ℕ}
    (hu : ∀ j ≤ t, u₁ j = u₂ j) : causalSeqConv K u₁ t = causalSeqConv K u₂ t :=
  causalSeqConv_congr_le (fun _ _ ↦ rfl) hu

/-- Right additivity of discrete causal convolution. -/
theorem causalSeqConv_add_right (K u₁ u₂ : ℕ → R) (t : ℕ) :
    causalSeqConv K (u₁ + u₂) t = causalSeqConv K u₁ t + causalSeqConv K u₂ t := by
  simp [mul_add, Finset.sum_add_distrib]

/-- **Associativity of discrete causal convolution**: cascading `K₁` into `K₂` equals convolving
with `causalSeqConv K₂ K₁`. -/
theorem causalSeqConv_assoc (K₂ K₁ u : ℕ → R) (t : ℕ) :
    causalSeqConv K₂ (causalSeqConv K₁ u) t = causalSeqConv (causalSeqConv K₂ K₁) u t := by
  simp only [causalSeqConv_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro ⟨j, i⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    exact ⟨by omega, by omega⟩
  · rintro ⟨j₁, i₁⟩ _ ⟨j₂, i₂⟩ _ h
    simp only [Sigma.mk.inj_iff] at h
    have hj : j₁ = j₂ := eq_of_heq (by simpa using h.2)
    subst hj
    have hi : i₁ = i₂ := by omega
    subst hi
    rfl
  · rintro ⟨m, j⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_range] at hq
    refine ⟨⟨j, m - j⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; exact ⟨by omega, by omega⟩
    · simp [show j + (m - j) = m by omega]
  · intro ⟨j, i⟩ _
    rw [mul_assoc, show t - j - i = t - (j + i) by omega, show j + i - j = i by omega]

end CausalConvolution

section CausalConvolutionRing

/-- Right subtraction of discrete causal convolution over a ring. -/
theorem causalSeqConv_sub_right {R : Type*} [Ring R] (K u₁ u₂ : ℕ → R) (t : ℕ) :
    causalSeqConv K (u₁ - u₂) t = causalSeqConv K u₁ t - causalSeqConv K u₂ t := by
  simp [mul_sub, Finset.sum_sub_distrib]

/-- Right scalar multiplication of discrete causal convolution over a commutative semiring. -/
theorem causalSeqConv_smul_right {R : Type*} [CommSemiring R] (c : R) (K u : ℕ → R) (t : ℕ) :
    causalSeqConv K (c • u) t = c • causalSeqConv K u t := by
  simp only [causalSeqConv_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_left_comm]

/-- Modewise Vandermonde decomposition of causal convolution with a discrete S4D kernel. -/
theorem causalSeqConv_s4dDiscreteKernel {N : ℕ} (aBar B C : Fin N → ℂ) (u : ℕ → ℂ) (t : ℕ) :
    causalSeqConv (s4dDiscreteKernel aBar B C) u t =
      ∑ n : Fin N, C n * B n * ∑ j ∈ Finset.range (t + 1), (aBar n) ^ j * u (t - j) := by
  simp only [causalSeqConv_apply, s4dDiscreteKernel_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

end CausalConvolutionRing

/-! ### 2. Zero-Order Hold Discretization and Step-Size Cutoff Control -/

section ZOHDiscretization

/-- Zero-order hold (ZOH) discretized eigenvalue $\bar{a} = \exp(\Delta a)$. -/
noncomputable def zohPole (Δ : ℝ) (a : ℂ) : ℂ := Complex.exp ((Δ : ℂ) * a)

theorem zohPole_def (Δ : ℝ) (a : ℂ) : zohPole Δ a = Complex.exp ((Δ : ℂ) * a) := rfl

@[simp, grind =]
theorem zohPole_one (a : ℂ) : zohPole 1 a = Complex.exp a := by
  simp [zohPole_def]

/-- Exact modulus of a ZOH-discretized pole:
$\|\exp(\Delta a)\| = \exp(\Delta \mathrm{Re}\, a)$. -/
theorem norm_zohPole (Δ : ℝ) (a : ℂ) : ‖zohPole Δ a‖ = Real.exp (Δ * a.re) := by
  rw [zohPole_def, Complex.norm_exp, Complex.re_ofReal_mul]

/-- Any Hurwitz continuous pole ($\mathrm{Re}\, a < 0$) discretized with positive step size
$\Delta > 0$ lies strictly inside the discrete unit disk ($\|\bar{a}\| < 1$). -/
theorem norm_zohPole_lt_one {Δ : ℝ} (hΔ : 0 < Δ) {a : ℂ} (ha : a.re < 0) : ‖zohPole Δ a‖ < 1 := by
  rw [norm_zohPole, Real.exp_lt_one_iff]
  exact mul_neg_of_pos_of_neg hΔ ha

/-- ZOH-discretized S4D-Lin eigenvalues satisfy $\|\bar{a}_n\| < 1$ for every $\Delta > 0$. -/
theorem norm_zohPole_s4dLinDiag_lt_one {Δ : ℝ} (hΔ : 0 < Δ) (N : ℕ) (n : Fin N) :
    ‖zohPole Δ (s4dLinDiag N n)‖ < 1 :=
  norm_zohPole_lt_one hΔ (s4dLinDiag_re_neg N n)

/-- ZOH-discretized S4D-Inv eigenvalues satisfy $\|\bar{a}_n\| < 1$ for every $\Delta > 0$. -/
theorem norm_zohPole_s4dInvDiag_lt_one {Δ : ℝ} (hΔ : 0 < Δ) (N : ℕ) (n : Fin N) :
    ‖zohPole Δ (s4dInvDiag N n)‖ < 1 :=
  norm_zohPole_lt_one hΔ (s4dInvDiag_re_neg N n)

/-- ZOH-discretized unit-radius S4D-BW eigenvalues satisfy $\|\bar{a}_k\| < 1$ for every
$\Delta > 0$. -/
theorem norm_zohPole_s4dBWPole_lt_one {Δ : ℝ} (hΔ : 0 < Δ) (N : ℕ) (k : Fin N) :
    ‖zohPole Δ (s4dBWPole N k)‖ < 1 :=
  norm_zohPole_lt_one hΔ (s4dBWPole_re_neg N k)

/-- ZOH-discretized Butterworth eigenvalues satisfy $\|\bar{a}_k\| < 1$ for $\Delta > 0$ and
$\omega_c > 0$. -/
theorem norm_zohPole_butterworthPole_lt_one {Δ ωc : ℝ} (hΔ : 0 < Δ) (hωc : 0 < ωc) (N : ℕ)
    (k : Fin N) :
    ‖zohPole Δ (butterworthPole N ωc k)‖ < 1 :=
  norm_zohPole_lt_one hΔ (butterworthPole_re_neg N hωc k)

/-- **Step-size cutoff control**: scaling the ZOH discretization step $\Delta$ on the unit-radius
S4D-BW poles `s4dBWPole N k` produces the exact same discrete pole as unit-step ZOH discretization
with cutoff frequency $\omega_c = \Delta$. -/
theorem zohPole_butterworthPole_eq (Δ : ℝ) (N : ℕ) (k : Fin N) :
    zohPole Δ (butterworthPole N 1 k) = zohPole 1 (butterworthPole N Δ k) := by
  rw [zohPole_def, zohPole_one, butterworthPole_one, butterworthPole_def]

/-- Exact modulus of ZOH-discretized scaled Butterworth pole equals
$\exp(\Delta \omega_c \cos\theta_k)$. -/
theorem norm_zohPole_butterworthPole (Δ ωc : ℝ) (N : ℕ) (k : Fin N) :
    ‖zohPole Δ (butterworthPole N ωc k)‖ =
      Real.exp (Δ * ωc * Real.cos (s4dBWPoleAngle N k)) := by
  rw [norm_zohPole, butterworthPole_def, Complex.re_ofReal_mul, s4dBWPole_re_eq_cos, mul_assoc]

end ZOHDiscretization

/-! ### 3. Conjugate Symmetry and Real-Valued Discrete S4D Kernels -/

section RealKernel

/-- Under conjugate symmetry $a_{\bar{k}} = \overline{a_k}$ and
$C_{\bar{k}} B_{\bar{k}} = \overline{C_k B_k}$ under index reversal $k \mapsto N - 1 - k$, every
discrete S4D kernel lag `s4dDiscreteKernel aBar B C t` is strictly real (`im = 0`). -/
theorem s4dDiscreteKernel_im_eq_zero {N : ℕ} {aBar B C : Fin N → ℂ}
    (ha : ∀ k : Fin N, star (aBar k) = aBar k.rev)
    (hCB : ∀ k : Fin N, star (C k * B k) = C k.rev * B k.rev) (t : ℕ) :
    (s4dDiscreteKernel aBar B C t).im = 0 := by
  have hconj : star (s4dDiscreteKernel aBar B C t) = s4dDiscreteKernel aBar B C t := by
    rw [s4dDiscreteKernel_apply, star_sum]
    refine Finset.sum_bij (fun k _ ↦ k.rev) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.rev_injective h)
      (fun k _ ↦ ⟨k.rev, Finset.mem_univ _, Fin.rev_rev k⟩) fun k _ ↦ ?_
    rw [star_mul, hCB k, star_pow, ha k, mul_comm]
  have him := congrArg Complex.im hconj
  rw [Complex.star_def, Complex.conj_im] at him
  linarith

/-- Conjugate symmetry of ZOH-discretized Butterworth poles:
$\overline{\exp(\Delta s_k)} = \exp(\Delta s_{N - 1 - k})$. -/
theorem star_zohPole_butterworthPole (Δ ωc : ℝ) (N : ℕ) (k : Fin N) :
    star (zohPole Δ (butterworthPole N ωc k)) = zohPole Δ (butterworthPole N ωc k.rev) := by
  rw [zohPole_def, zohPole_def, Complex.star_def, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, ← Complex.star_def, star_butterworthPole]

/-- Every ZOH-discretized Butterworth S4D-BW filter ($\bar{a}_k = \exp(\Delta s_k)$,
$B_k = 1$, $C_k = c_k$) has strictly real discrete impulse response at every lag $t \in \mathbb{N}$.
-/
theorem s4dDiscreteKernel_bw_im_eq_zero (Δ ωc : ℝ) (N : ℕ) (t : ℕ) :
    (s4dDiscreteKernel (fun k ↦ zohPole Δ (butterworthPole N ωc k)) 1
      (butterworthResidue N ωc) t).im = 0 :=
  s4dDiscreteKernel_im_eq_zero (star_zohPole_butterworthPole Δ ωc N)
    (fun k ↦ by simp only [Pi.one_apply, mul_one, star_butterworthResidue]) t

end RealKernel

/-! ### 4. Convolutional-Recurrent Equivalence via `Matrix.controlTrajectory` -/

section RecurrenceEquivalence

/-- Discrete-time recurrent state vector $x_t \in \mathbb{C}^N$ of a diagonal S4D system driven
from zero initial state by a scalar input sequence $u : \mathbb{N} \to \mathbb{C}$, defined
directly via `Matrix.controlTrajectory`. -/
def s4dRecurrentState {N : ℕ} (aBar B : Fin N → ℂ) (u : ℕ → ℂ) : ℕ → Fin N → ℂ :=
  Matrix.controlTrajectory (Matrix.diagonal aBar) (Matrix.replicateCol (Fin 1) B) 0
    (fun k _ ↦ u k)

theorem s4dRecurrentState_def {N : ℕ} (aBar B : Fin N → ℂ) (u : ℕ → ℂ) :
    s4dRecurrentState aBar B u =
      Matrix.controlTrajectory (Matrix.diagonal aBar) (Matrix.replicateCol (Fin 1) B) 0
        (fun k _ ↦ u k) := rfl

@[simp, grind =] theorem s4dRecurrentState_zero {N : ℕ} (aBar B : Fin N → ℂ) (u : ℕ → ℂ) :
    s4dRecurrentState aBar B u 0 = 0 := rfl

theorem s4dRecurrentState_succ {N : ℕ} (aBar B : Fin N → ℂ) (u : ℕ → ℂ) (t : ℕ) :
    s4dRecurrentState aBar B u (t + 1) =
      (Matrix.diagonal aBar) *ᵥ s4dRecurrentState aBar B u t + u t • B := by
  rw [s4dRecurrentState_def, Matrix.controlTrajectory_succ]
  congr 1
  ext n
  simp [Matrix.mulVec_apply_eq_sum, Matrix.replicateCol_apply, mul_comm]

/-- **Convolutional-recurrent equivalence**: evaluating the linear observation `C ⬝ᵥ x_{t+1}` of
the diagonal state recurrence `s4dRecurrentState` agrees identically with causal convolution
`causalSeqConv (s4dDiscreteKernel aBar B C) u t` at every step `t : ℕ`. -/
theorem dotProduct_s4dRecurrentState_eq_causalSeqConv {N : ℕ} (aBar B C : Fin N → ℂ)
    (u : ℕ → ℂ) (t : ℕ) :
    dotProduct C (s4dRecurrentState aBar B u (t + 1)) =
      causalSeqConv (s4dDiscreteKernel aBar B C) u t := by
  have htraj : s4dRecurrentState aBar B u (t + 1) =
      ∑ k ∈ Finset.range (t + 1),
        u k • ((Matrix.diagonal aBar) ^ (t - k)).mulVec B := by
    rw [s4dRecurrentState_def, Matrix.controlTrajectory_eq_pow_add_sum, Matrix.mulVec_zero,
      zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkt : k < t + 1 := Finset.mem_range.mp hk
    rw [show t + 1 - 1 - k = t - k by omega, ← Matrix.mulVec_mulVec]
    ext n
    simp only [Matrix.mulVec_apply_eq_sum, Matrix.replicateCol_apply, Pi.smul_apply, smul_eq_mul,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [htraj, dotProduct_sum]
  have hterm : ∀ k ∈ Finset.range (t + 1),
      dotProduct C (u k • ((Matrix.diagonal aBar) ^ (t - k)).mulVec B) =
        s4dDiscreteKernel aBar B C (t - k) * u k := fun k _ ↦ by
    rw [dotProduct_smul, ← s4dDiscreteKernel_eq_dotProduct_diagonal_pow, smul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_range_reflect
    (fun j ↦ s4dDiscreteKernel aBar B C (t - j) * u j) (t + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.succ_sub_one, show t - (t - j) = j by omega]

end RecurrenceEquivalence

/-! ### 5. Multi-Feature Discrete `S4DLayer` -/

section S4DLayerSection

/-- Multi-feature single-channel discrete diagonal state-space (`S4D`) layer handling `inDim`
independent 1D features, each parameterized by discrete diagonal poles `aBar`, input vector `B`,
and output vector `C` of state dimension `stateDim`. -/
@[ext]
structure S4DLayer (inDim stateDim : ℕ) where
  /-- Discrete-time complex diagonal eigenvalues $\bar{\mathbf{a}}_h \in
  \mathbb{C}^{\text{stateDim}}$ per input feature $h$. -/
  aBar : Fin inDim → Fin stateDim → ℂ
  /-- Input projection vector $\mathbf{B}_h \in \mathbb{C}^{\text{stateDim}}$ per feature $h$. -/
  B : Fin inDim → Fin stateDim → ℂ
  /-- Output readout vector $\mathbf{C}_h \in \mathbb{C}^{\text{stateDim}}$ per feature $h$. -/
  C : Fin inDim → Fin stateDim → ℂ

namespace S4DLayer

section API

variable {inDim stateDim : ℕ} (layer : S4DLayer inDim stateDim)

/-- Real discrete convolution kernel `k ↦ Re (s4dDiscreteKernel (layer.aBar h) (layer.B h)
(layer.C h) k)` for feature `h`. -/
def kernel (h : Fin inDim) (k : ℕ) : ℝ :=
  (s4dDiscreteKernel (layer.aBar h) (layer.B h) (layer.C h) k).re

theorem kernel_def (h : Fin inDim) :
    layer.kernel h = fun k ↦ (s4dDiscreteKernel (layer.aBar h) (layer.B h) (layer.C h) k).re :=
  rfl

@[simp, grind =] theorem kernel_apply (h : Fin inDim) (k : ℕ) :
    layer.kernel h k = (s4dDiscreteKernel (layer.aBar h) (layer.B h) (layer.C h) k).re := rfl

/-- Convolutional application of `layer` on feature `h` at time `t`. -/
def applyFeature (u : ℕ → Fin inDim → ℝ) (t : ℕ) (h : Fin inDim) : ℝ :=
  causalSeqConv (layer.kernel h) (fun k ↦ u k h) t

theorem applyFeature_def (u : ℕ → Fin inDim → ℝ) (t : ℕ) (h : Fin inDim) :
    layer.applyFeature u t h = causalSeqConv (layer.kernel h) (fun k ↦ u k h) t := rfl

@[simp, grind =] theorem applyFeature_apply (u : ℕ → Fin inDim → ℝ) (t : ℕ) (h : Fin inDim) :
    layer.applyFeature u t h = causalSeqConv (layer.kernel h) (fun k ↦ u k h) t := rfl

/-- Complex state-space recurrent output `C_h ⬝ᵥ x_{t+1}` via `Matrix.controlTrajectory`. -/
def recurrentOutput (u : ℕ → Fin inDim → ℝ) (t : ℕ) (h : Fin inDim) : ℂ :=
  dotProduct (layer.C h)
    (s4dRecurrentState (layer.aBar h) (layer.B h) (fun k ↦ (u k h : ℂ)) (t + 1))

theorem recurrentOutput_def (u : ℕ → Fin inDim → ℝ) (t : ℕ) (h : Fin inDim) :
    layer.recurrentOutput u t h =
      dotProduct (layer.C h)
        (s4dRecurrentState (layer.aBar h) (layer.B h) (fun k ↦ (u k h : ℂ)) (t + 1)) := rfl

/-- The real part of `layer.recurrentOutput` unconditionally equals `layer.applyFeature`. -/
theorem recurrentOutput_re_eq_applyFeature (u : ℕ → Fin inDim → ℝ) (t : ℕ) (h : Fin inDim) :
    (layer.recurrentOutput u t h).re = layer.applyFeature u t h := by
  rw [recurrentOutput_def, dotProduct_s4dRecurrentState_eq_causalSeqConv, causalSeqConv_apply,
    Complex.re_sum, applyFeature_apply, causalSeqConv_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.ofReal_re, kernel_apply]

/-- When every lag of the discrete S4D kernel for feature `h` has zero imaginary part (e.g. under
conjugate symmetry), the complex recurrent output `layer.recurrentOutput` equals the coerced real
convolutional output `(layer.applyFeature u t h : ℂ)`. -/
theorem recurrentOutput_eq_applyFeature (u : ℕ → Fin inDim → ℝ) (t : ℕ) (h : Fin inDim)
    (him : ∀ k ≤ t, (s4dDiscreteKernel (layer.aBar h) (layer.B h) (layer.C h) k).im = 0) :
    layer.recurrentOutput u t h = (layer.applyFeature u t h : ℂ) := by
  have him_out : (layer.recurrentOutput u t h).im = 0 := by
    rw [recurrentOutput_def, dotProduct_s4dRecurrentState_eq_causalSeqConv, causalSeqConv_apply,
      Complex.im_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Complex.mul_im, Complex.ofReal_im, mul_zero, zero_add, him j hjt, zero_mul]
  exact Complex.ext (layer.recurrentOutput_re_eq_applyFeature u t h) him_out

end API

/-- Canonical ZOH-discretized S4D-BW low-pass layer parameterized per feature by step size `Δ h`
and cutoff `ωc h`. -/
noncomputable def butterworthBW (inDim N : ℕ) (Δ ωc : Fin inDim → ℝ) : S4DLayer inDim N where
  aBar h k := zohPole (Δ h) (butterworthPole N (ωc h) k)
  B _ _ := 1
  C h k := butterworthResidue N (ωc h) k

theorem butterworthBW_def (inDim N : ℕ) (Δ ωc : Fin inDim → ℝ) :
    butterworthBW inDim N Δ ωc =
      ⟨fun h k ↦ zohPole (Δ h) (butterworthPole N (ωc h) k),
        fun _ _ ↦ 1, fun h k ↦ butterworthResidue N (ωc h) k⟩ := rfl

/-- For `S4DLayer.butterworthBW`, the recurrent output equals the real convolutional output
identically (zero imaginary residual). -/
theorem recurrentOutput_butterworthBW_eq_applyFeature {inDim N : ℕ} (Δ ωc : Fin inDim → ℝ)
    (u : ℕ → Fin inDim → ℝ) (t : ℕ) (h : Fin inDim) :
    (butterworthBW inDim N Δ ωc).recurrentOutput u t h =
      ((butterworthBW inDim N Δ ωc).applyFeature u t h : ℂ) :=
  (butterworthBW inDim N Δ ωc).recurrentOutput_eq_applyFeature u t h fun k _ ↦
    s4dDiscreteKernel_bw_im_eq_zero (Δ h) (ωc h) N k

/-- Canonical ZOH-discretized S4D-Lin memorization layer with poles
`zohPole (Δ h) (s4dLinDiag N n)`. -/
noncomputable def s4dLin (inDim N : ℕ) (Δ : Fin inDim → ℝ) (B C : Fin inDim → Fin N → ℂ) :
    S4DLayer inDim N where
  aBar h n := zohPole (Δ h) (s4dLinDiag N n)
  B := B
  C := C

theorem s4dLin_def (inDim N : ℕ) (Δ : Fin inDim → ℝ) (B C : Fin inDim → Fin N → ℂ) :
    s4dLin inDim N Δ B C =
      ⟨fun h n ↦ zohPole (Δ h) (s4dLinDiag N n), B, C⟩ := rfl

end S4DLayer

/-- Non-vacuity witness for `S4DLayer.butterworthBW` (`N = 2`, `ωc = 1`, `Δ = 1/10`): strict unit
disk stability, real impulse response, and exact recurrent–convolutional agreement. -/
theorem exists_s4dLayer_bw_witness (u : ℕ → Fin 3 → ℝ) (t : ℕ) (h : Fin 3) :
    let layer := S4DLayer.butterworthBW 3 2 (fun _ ↦ 1 / 10) (fun _ ↦ 1)
    (∀ f k, ‖layer.aBar f k‖ < 1) ∧
    (∀ k, (s4dDiscreteKernel (layer.aBar h) (layer.B h) (layer.C h) k).im = 0) ∧
    layer.recurrentOutput u t h = (layer.applyFeature u t h : ℂ) := by
  dsimp only
  exact ⟨fun _ k ↦ norm_zohPole_butterworthPole_lt_one (by norm_num) one_pos 2 k,
    fun k ↦ s4dDiscreteKernel_bw_im_eq_zero (1 / 10) 1 2 k,
    S4DLayer.recurrentOutput_butterworthBW_eq_applyFeature _ _ u t h⟩

end S4DLayerSection

end MobileSensing
