module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola B. Kovachki, Samuel Lanthaler,
   Hrushikesh Mhaskar, "Data Complexity Estimates for Operator Learning", arXiv:2405.15992 (v2),
   https://arxiv.org/abs/2405.15992. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Pi
public import Papers.arxiv_2405_15992.MultiIndexCalculus
public import TauCeti.MeasureTheory.Function.L2Space
public import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Spatial $L^2$ Carriers and Real/Complex Fourier Modes for `arXiv:2405.15992v2`

This module defines the canonical spatial Hilbert spaces $L^2((0, 1)^d; \mathbb{R}^{d_c})$ and
$L^2((0, 1)^d; \mathbb{C}^{d_c})$ on the unit cube, together with:

* The tensorized real trigonometric orthonormal basis `trigBasis1D` / `trigMode` / `trigModeVecLp`
  used in Proposition 2.8 Case I (`AlphaHypercubes.lean`) and the non-vacuity input space;
* The complex Fourier exponential basis `complexMode` ($e^{2\pi i k \cdot x}$), its
  orthonormality in $L^2((0, 1)^d; \mathbb{C}^{d_c})$, complex Fourier coefficients
  `complexFourierCoeff`, conjugate-symmetry identities for real-valued spatial functions
  `complexFourierCoeff_ofReal_neg`, and the real-part Parseval projection `complexExpandReal`
  preserving exact $L^2$ norms for Hermitian-symmetric mode coefficients.

## Main declarations

* `Papers.«arxiv-2405.15992».cubeMeasure`,
  `Papers.«arxiv-2405.15992».SpatialL2`,
  `Papers.«arxiv-2405.15992».SpatialL2ℂ`
* `Papers.«arxiv-2405.15992».FourierModeIdx`,
  `Papers.«arxiv-2405.15992».card_fourierModeIdx`,
  `Papers.«arxiv-2405.15992».card_fourierModeIdx_le`
* `Papers.«arxiv-2405.15992».trigBasis1D`, `Papers.«arxiv-2405.15992».trigMode`,
  `Papers.«arxiv-2405.15992».trigModeLp`, `Papers.«arxiv-2405.15992».orthonormal_trigModeLp`,
  `Papers.«arxiv-2405.15992».trigModeVecLp`, `Papers.«arxiv-2405.15992».orthonormal_trigModeVec`,
  `Papers.«arxiv-2405.15992».fourierCoeff`
* `Papers.«arxiv-2405.15992».complexMode`,
  `Papers.«arxiv-2405.15992».complexModeVecLp`,
  `Papers.«arxiv-2405.15992».orthonormal_complexModeVec`,
  `Papers.«arxiv-2405.15992».realToComplexSpatialL2`,
  `Papers.«arxiv-2405.15992».complexFourierCoeff`,
  `Papers.«arxiv-2405.15992».complexFourierCoeff_neg`,
  `Papers.«arxiv-2405.15992».sum_complexFourierCoeff_sq_le`,
  `Papers.«arxiv-2405.15992».complexExpandReal`,
  `Papers.«arxiv-2405.15992».norm_sq_complexExpandReal`

## Source correspondence

* `paper.tex` (`arXiv:2405.15992v2`):
  - Section 3.0.1 (lines 480–490): complex spectral multipliers $\hat{P}_k \in \mathbb{C}^{d_c
    \times d_c}$ and Fourier biases $\hat{b}_k \in \mathbb{C}^{d_c}$ over $|k|_{\ell^\infty} <
    \kappa$.
  - Appendix D (lines 1288–1327): orthonormal 1-periodic trigonometric basis for $W^{s,p}(D)$.
  - Appendix E.4 (lines 2252–2274): Plancherel/Parseval bounds for spectral convolutions and
    Fourier biases.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_15992

open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal NNReal ContDiff Topology InnerProductSpace BigOperators

/-! ### 1. Cube Measure and Real/Complex Spatial $L^2$ Spaces -/

/-- Lebesgue measure restricted to the open unit cube $(0, 1)^d \subset \mathbb{R}^d$. -/
def cubeMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.restrict (unitOpenCube d)

theorem cubeMeasure_def (d : ℕ) : cubeMeasure d = volume.restrict (unitOpenCube d) := by rfl

instance instIsProbabilityMeasureCubeMeasure (d : ℕ) : IsProbabilityMeasure (cubeMeasure d) where
  measure_univ := by
    rw [cubeMeasure_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact volume_unitOpenCube d

/-- Vector-valued real spatial Hilbert space $L^2((0, 1)^d; \mathbb{R}^{d_c})$. -/
abbrev SpatialL2 (d dc : ℕ) : Type := Lp (EuclideanSpace ℝ (Fin dc)) 2 (cubeMeasure d)

/-- Vector-valued complex spatial Hilbert space $L^2((0, 1)^d; \mathbb{C}^{d_c})$. -/
abbrev SpatialL2ℂ (d dc : ℕ) : Type := Lp (EuclideanSpace ℂ (Fin dc)) 2 (cubeMeasure d)

private lemma cubeMeasure_map_ofLp (d : ℕ) :
    (cubeMeasure d).map (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm =
      Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) := by
  rw [cubeMeasure_def, ← Measure.restrict_pi_pi]
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin d))
  have hpre : (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      (Set.univ.pi fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1) =
      (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) := by ext x; simp [mem_unitOpenCube]
  rw [← hpre]
  exact (hmp.restrict_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)).map_eq

/-! ### 2. Bounded Wavenumber Index Set $|k|_{\ell^\infty} < \kappa$ -/

/-- Fourier wavenumber set $\{k \in \mathbb{Z}^d : |k|_{\ell^\infty} < \kappa\}$. -/
@[ext]
structure FourierModeIdx (d κ : ℕ) : Type where
  /-- Integer wavenumber vector $k \in \mathbb{Z}^d$. -/
  val : Fin d → ℤ
  /-- Sup-norm cut-off $|k_i| < \kappa$ for each coordinate $i$. -/
  bound : ∀ i : Fin d, |val i| < (κ : ℤ)

private lemma intAbsLtEquiv_zero {n : ℤ} (hn : |n| < ((0 : ℕ) : ℤ)) : False := by
  have h0 : (0 : ℤ) ≤ |n| := abs_nonneg n; simp at hn; omega

/-- Equivalence between integer wavenumbers $|n| < \kappa$ and `Fin (2 * κ - 1)`. -/
def intAbsLtEquiv : (κ : ℕ) → {n : ℤ // |n| < (κ : ℤ)} ≃ Fin (2 * κ - 1)
  | 0 => ⟨fun n ↦ False.elim (intAbsLtEquiv_zero n.2), fun m ↦ Fin.elim0 m,
      fun n ↦ False.elim (intAbsLtEquiv_zero n.2), fun m ↦ Fin.elim0 m⟩
  | κ' + 1 =>
    { toFun := fun n ↦ ⟨(n.1 + (κ' : ℤ)).toNat, by have hn := abs_lt.mp n.2; omega⟩
      invFun := fun m ↦ ⟨(m.1 : ℤ) - (κ' : ℤ), abs_lt.mpr ⟨by omega, by omega⟩⟩
      left_inv := fun n ↦ by ext; dsimp; have hn := abs_lt.mp n.2; omega
      right_inv := fun m ↦ by ext; dsimp; have hm := m.2; omega }

/-- Equivalence decomposing `FourierModeIdx d κ` into $d$ bounded integer coordinates. -/
def fourierModeEquiv (d κ : ℕ) :
    FourierModeIdx d κ ≃ (Fin d → {n : ℤ // |n| < (κ : ℤ)}) :=
  ⟨fun k i ↦ ⟨k.val i, k.bound i⟩, fun f ↦ ⟨fun i ↦ (f i).1, fun i ↦ (f i).2⟩,
   fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instFintypeFourierModeIdx (d κ : ℕ) : Fintype (FourierModeIdx d κ) :=
  let _ : Fintype {n : ℤ // |n| < (κ : ℤ)} := Fintype.ofEquiv _ (intAbsLtEquiv κ).symm
  Fintype.ofEquiv _ (fourierModeEquiv d κ).symm

instance instDecidableEqFourierModeIdx (d κ : ℕ) : DecidableEq (FourierModeIdx d κ) :=
  fun a b ↦ decidable_of_iff (a.val = b.val)
    ⟨fun h ↦ FourierModeIdx.ext h, fun h ↦ congrArg FourierModeIdx.val h⟩

instance instInvolutiveNegFourierModeIdx (d κ : ℕ) : InvolutiveNeg (FourierModeIdx d κ) where
  neg k := ⟨-k.val, fun i ↦ by simpa [Pi.neg_apply, abs_neg] using k.bound i⟩
  neg_neg k := by ext i; simp

@[simp]
theorem val_neg_fourierModeIdx {d κ : ℕ} (k : FourierModeIdx d κ) : (-k).val = -k.val := rfl

@[simp]
theorem neg_zero_fourierModeIdx {d κ : ℕ} (h : ∀ i : Fin d, |(0 : Fin d → ℤ) i| < (κ : ℤ)) :
    -(⟨0, h⟩ : FourierModeIdx d κ) = ⟨0, h⟩ := by
  ext i; exact neg_zero

theorem neg_eq_self_fourierModeIdx_iff {d κ : ℕ} (k : FourierModeIdx d κ) :
    -k = k ↔ k.val = 0 := by
  constructor
  · intro h; ext i
    have hi : -k.val i = k.val i := congrArg (fun m : FourierModeIdx d κ ↦ m.val i) h
    have hi' : k.val i = 0 := by omega
    exact hi'
  · intro h; ext i
    have hi : k.val i = 0 := congrArg (fun f : Fin d → ℤ ↦ f i) h
    simp [hi]

@[simp]
theorem card_fourierModeIdx (d κ : ℕ) : Fintype.card (FourierModeIdx d κ) = (2 * κ - 1) ^ d := by
  let _ : Fintype {n : ℤ // |n| < (κ : ℤ)} := Fintype.ofEquiv _ (intAbsLtEquiv κ).symm
  rw [Fintype.card_congr (fourierModeEquiv d κ), Fintype.card_fun, Fintype.card_fin,
    Fintype.card_congr (intAbsLtEquiv κ), Fintype.card_fin]

theorem card_fourierModeIdx_le (d κ : ℕ) : Fintype.card (FourierModeIdx d κ) ≤ (2 * κ) ^ d := by
  rw [card_fourierModeIdx]; exact Nat.pow_le_pow_left (Nat.sub_le _ _) d

/-! ### 3. Orthonormal Real Trigonometric Basis (for Proposition 2.8 Case I & Witnesses) -/

/-- Real $L^2((0, 1))$-orthonormal 1D trigonometric basis function:
`1` at `n = 0`, `√2 cos(2π n t)` for `n > 0`, and `√2 sin(2π (-n) t)` for `n < 0`. -/
@[expose] def trigBasis1D (n : ℤ) (t : ℝ) : ℝ :=
  if n = 0 then 1
  else if 0 < n then Real.sqrt 2 * Real.cos (2 * Real.pi * (n : ℝ) * t)
  else Real.sqrt 2 * Real.sin (2 * Real.pi * ((-n : ℤ) : ℝ) * t)

theorem trigBasis1D_zero : trigBasis1D 0 = fun _ ↦ 1 := by ext t; simp [trigBasis1D]

theorem trigBasis1D_pos {n : ℤ} (hn : 0 < n) (t : ℝ) :
    trigBasis1D n t = Real.sqrt 2 * Real.cos (2 * Real.pi * (n : ℝ) * t) := by
  simp [trigBasis1D, hn.ne', hn]

theorem trigBasis1D_neg {n : ℤ} (hn : n < 0) (t : ℝ) :
    trigBasis1D n t = Real.sqrt 2 * Real.sin (2 * Real.pi * ((-n : ℤ) : ℝ) * t) := by
  simp [trigBasis1D, hn.ne, not_lt.mpr hn.le]

theorem continuous_trigBasis1D (n : ℤ) : Continuous (trigBasis1D n) := by
  by_cases h0 : n = 0
  · subst h0; rw [trigBasis1D_zero]; exact continuous_const
  · by_cases hpos : 0 < n
    · rw [show trigBasis1D n = _ from funext (trigBasis1D_pos hpos)]; fun_prop
    · rw [show trigBasis1D n = _ from funext (trigBasis1D_neg (lt_of_le_of_ne (le_of_not_gt hpos)
        h0))]; fun_prop

theorem abs_trigBasis1D_le (n : ℤ) (t : ℝ) : |trigBasis1D n t| ≤ Real.sqrt 2 := by
  by_cases h0 : n = 0
  · subst h0; simp only [trigBasis1D_zero, abs_one]; exact Real.one_le_sqrt.mpr (by norm_num)
  · by_cases hpos : 0 < n
    · rw [trigBasis1D_pos hpos, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_cos_le_one _)
    · rw [trigBasis1D_neg (lt_of_le_of_ne (le_of_not_gt hpos) h0), abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg 2)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_sin_le_one _)

private lemma integral_cos_two_pi_int_mul (k : ℤ) :
    ∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * (k : ℝ) * t) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hc : 2 * Real.pi * (k : ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hk)
    rw [show (fun t : ℝ ↦ Real.cos (2 * Real.pi * (k : ℝ) * t)) =
        fun t ↦ Real.cos ((2 * Real.pi * (k : ℝ)) * t) from funext fun t ↦ by ring_nf,
      intervalIntegral.integral_comp_mul_left Real.cos hc, mul_zero, mul_one,
      integral_cos, Real.sin_zero, sub_zero,
      show 2 * Real.pi * (k : ℝ) = ((2 * k : ℤ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_int_mul_pi]
    simp [hk]

private lemma integral_sin_two_pi_int_mul (k : ℤ) :
    ∫ t in (0 : ℝ)..1, Real.sin (2 * Real.pi * (k : ℝ) * t) = 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hc : 2 * Real.pi * (k : ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hk)
    rw [show (fun t : ℝ ↦ Real.sin (2 * Real.pi * (k : ℝ) * t)) =
        fun t ↦ Real.sin ((2 * Real.pi * (k : ℝ)) * t) from funext fun t ↦ by ring_nf,
      intervalIntegral.integral_comp_mul_left Real.sin hc, mul_zero, mul_one,
      integral_sin, Real.cos_zero,
      show 2 * Real.pi * (k : ℝ) = 0 + (k : ℤ) * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.cos_zero]
    simp

private lemma intervalIntegrable_cos_two_pi (k : ℤ) :
    IntervalIntegrable (fun t : ℝ ↦ Real.cos (2 * Real.pi * (k : ℝ) * t)) volume 0 1 :=
  (Continuous.comp Real.continuous_cos (by fun_prop)).intervalIntegrable _ _

private lemma intervalIntegrable_sin_two_pi (k : ℤ) :
    IntervalIntegrable (fun t : ℝ ↦ Real.sin (2 * Real.pi * (k : ℝ) * t)) volume 0 1 :=
  (Continuous.comp Real.continuous_sin (by fun_prop)).intervalIntegrable _ _

private lemma integral_trigBasis1D_interval (n m : ℤ) :
    ∫ t in (0 : ℝ)..1, trigBasis1D n t * trigBasis1D m t = if n = m then 1 else 0 := by
  wlog hle : n ≤ m generalizing n m
  · have hc : (fun t ↦ trigBasis1D n t * trigBasis1D m t) =
        fun t ↦ trigBasis1D m t * trigBasis1D n t := funext fun t ↦ mul_comm _ _
    rw [hc, this m n (not_le.mp hle).le]; simp only [eq_comm]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have hint_cos : ∀ k l : ℤ,
      ∫ t in (0 : ℝ)..1,
          (Real.cos (2 * Real.pi * (k : ℝ) * t) + Real.cos (2 * Real.pi * (l : ℝ) * t)) =
        (if k = 0 then 1 else 0) + (if l = 0 then 1 else 0) := fun k l ↦ by
    rw [intervalIntegral.integral_add (intervalIntegrable_cos_two_pi _)
      (intervalIntegrable_cos_two_pi _), integral_cos_two_pi_int_mul, integral_cos_two_pi_int_mul]
  have hint_cos_sub : ∀ k l : ℤ,
      ∫ t in (0 : ℝ)..1,
          (Real.cos (2 * Real.pi * (k : ℝ) * t) - Real.cos (2 * Real.pi * (l : ℝ) * t)) =
        (if k = 0 then 1 else 0) - (if l = 0 then 1 else 0) := fun k l ↦ by
    rw [intervalIntegral.integral_sub (intervalIntegrable_cos_two_pi _)
      (intervalIntegrable_cos_two_pi _), integral_cos_two_pi_int_mul, integral_cos_two_pi_int_mul]
  have hint_sin : ∀ k l : ℤ,
      ∫ t in (0 : ℝ)..1,
          (Real.sin (2 * Real.pi * (k : ℝ) * t) + Real.sin (2 * Real.pi * (l : ℝ) * t)) = 0 :=
    fun k l ↦ by
    rw [intervalIntegral.integral_add (intervalIntegrable_sin_two_pi _)
      (intervalIntegrable_sin_two_pi _), integral_sin_two_pi_int_mul, integral_sin_two_pi_int_mul,
      add_zero]
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · rcases lt_trichotomy m 0 with hm | rfl | hm
    · have hfn : ∀ t : ℝ, trigBasis1D n t * trigBasis1D m t =
          Real.cos (2 * Real.pi * ((m - n : ℤ) : ℝ) * t) -
            Real.cos (2 * Real.pi * ((-n - m : ℤ) : ℝ) * t) := fun t ↦ by
        rw [trigBasis1D_neg hn, trigBasis1D_neg hm]
        set a := 2 * Real.pi * ((-n : ℤ) : ℝ) * t; set b := 2 * Real.pi * ((-m : ℤ) : ℝ) * t
        have := Real.two_mul_sin_mul_sin a b
        rw [show a - b = 2 * Real.pi * ((m - n : ℤ) : ℝ) * t by simp only [a, b]; push_cast; ring,
          show a + b = 2 * Real.pi * ((-n - m : ℤ) : ℝ) * t by
            simp only [a, b]; push_cast; ring] at this
        calc Real.sqrt 2 * Real.sin a * (Real.sqrt 2 * Real.sin b)
            = (Real.sqrt 2 * Real.sqrt 2) * (Real.sin a * Real.sin b) := by ring
          _ = 2 * Real.sin a * Real.sin b := by rw [hsq]; ring
          _ = _ := this
      simp_rw [hfn, hint_cos_sub]
      have hne : (-n - m : ℤ) ≠ 0 := by omega
      have hsub : m - n = 0 ↔ n = m := by omega
      simp [hne, hsub]
    · have hfn : ∀ t : ℝ, trigBasis1D n t * trigBasis1D 0 t =
          Real.sqrt 2 * Real.sin (2 * Real.pi * ((-n : ℤ) : ℝ) * t) := fun t ↦ by
        rw [trigBasis1D_neg hn, trigBasis1D_zero, mul_one]
      simp_rw [hfn, intervalIntegral.integral_const_mul, integral_sin_two_pi_int_mul, mul_zero]
      simp [hn.ne]
    · have hfn : ∀ t : ℝ, trigBasis1D n t * trigBasis1D m t =
          Real.sin (2 * Real.pi * ((-n - m : ℤ) : ℝ) * t) +
            Real.sin (2 * Real.pi * ((-n + m : ℤ) : ℝ) * t) := fun t ↦ by
        rw [trigBasis1D_neg hn, trigBasis1D_pos hm]
        set a := 2 * Real.pi * ((-n : ℤ) : ℝ) * t; set b := 2 * Real.pi * (m : ℝ) * t
        have := Real.two_mul_sin_mul_cos a b
        rw [show a - b = 2 * Real.pi * ((-n - m : ℤ) : ℝ) * t by simp only [a, b]; push_cast; ring,
          show a + b = 2 * Real.pi * ((-n + m : ℤ) : ℝ) * t by
            simp only [a, b]; push_cast; ring] at this
        calc Real.sqrt 2 * Real.sin a * (Real.sqrt 2 * Real.cos b)
            = (Real.sqrt 2 * Real.sqrt 2) * (Real.sin a * Real.cos b) := by ring
          _ = 2 * Real.sin a * Real.cos b := by rw [hsq]; ring
          _ = _ := this
      simp_rw [hfn, hint_sin]; have hne : n ≠ m := by omega
      simp [hne]
  · rcases lt_trichotomy m 0 with hm | rfl | hm
    · omega
    · simp [trigBasis1D_zero]
    · have hfn : ∀ t : ℝ, trigBasis1D 0 t * trigBasis1D m t =
          Real.sqrt 2 * Real.cos (2 * Real.pi * (m : ℝ) * t) := fun t ↦ by
        rw [trigBasis1D_zero, one_mul, trigBasis1D_pos hm]
      simp_rw [hfn, intervalIntegral.integral_const_mul, integral_cos_two_pi_int_mul]
      simp [hm.ne, hm.ne']
  · have hm : 0 < m := lt_of_lt_of_le hn hle
    have hfn : ∀ t : ℝ, trigBasis1D n t * trigBasis1D m t =
        Real.cos (2 * Real.pi * ((n - m : ℤ) : ℝ) * t) +
          Real.cos (2 * Real.pi * ((n + m : ℤ) : ℝ) * t) := fun t ↦ by
      rw [trigBasis1D_pos hn, trigBasis1D_pos hm]
      set a := 2 * Real.pi * (n : ℝ) * t; set b := 2 * Real.pi * (m : ℝ) * t
      have := Real.two_mul_cos_mul_cos a b
      rw [show a - b = 2 * Real.pi * ((n - m : ℤ) : ℝ) * t by simp only [a, b]; push_cast; ring,
        show a + b = 2 * Real.pi * ((n + m : ℤ) : ℝ) * t by
          simp only [a, b]; push_cast; ring] at this
      calc Real.sqrt 2 * Real.cos a * (Real.sqrt 2 * Real.cos b)
          = (Real.sqrt 2 * Real.sqrt 2) * (Real.cos a * Real.cos b) := by ring
        _ = 2 * Real.cos a * Real.cos b := by rw [hsq]; ring
        _ = _ := this
    simp_rw [hfn, hint_cos]
    have hne : n + m ≠ 0 := by omega
    have hsub : n - m = 0 ↔ n = m := by omega
    simp [hne, hsub]

private lemma integral_trigBasis1D_mul (n m : ℤ) :
    ∫ t in Set.Ioo (0 : ℝ) 1, trigBasis1D n t * trigBasis1D m t = if n = m then 1 else 0 := by
  have hi : ∫ t in Set.Ioo (0 : ℝ) 1, trigBasis1D n t * trigBasis1D m t =
      ∫ t in (0 : ℝ)..1, trigBasis1D n t * trigBasis1D m t := by
    rw [intervalIntegral.integral_of_le zero_le_one]; exact setIntegral_congr_set Ioo_ae_eq_Ioc
  rw [hi, integral_trigBasis1D_interval]

/-- Tensorized real orthonormal Fourier mode $e_k(x) = \prod_{i=1}^d e_{k_i}(x_i)$ on
$(0, 1)^d$. -/
@[expose] def trigMode {d : ℕ} (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, trigBasis1D (k i) (x i)

theorem trigMode_def {d : ℕ} (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    trigMode k x = ∏ i : Fin d, trigBasis1D (k i) (x i) := by rfl

theorem continuous_trigMode {d : ℕ} (k : Fin d → ℤ) : Continuous (trigMode k) := by
  rw [show trigMode k = fun x ↦ ∏ i : Fin d, trigBasis1D (k i) (x i) from funext (trigMode_def k)]
  exact continuous_finsetProd Finset.univ fun i _ ↦
    (continuous_trigBasis1D (k i)).comp (PiLp.continuous_apply 2 _ i)

theorem abs_trigMode_le {d : ℕ} (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    |trigMode k x| ≤ (Real.sqrt 2) ^ d := by
  rw [trigMode_def, Finset.abs_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦
    abs_trigBasis1D_le (k i) (x i)).trans_eq (by simp)

theorem memLp_trigMode (d : ℕ) (k : Fin d → ℤ) : MemLp (trigMode k) 2 (cubeMeasure d) :=
  MemLp.of_bound (continuous_trigMode k).aestronglyMeasurable ((Real.sqrt 2) ^ d)
    (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using abs_trigMode_le k x)

/-- `trigMode k` as an element of the scalar Hilbert space `Lp ℝ 2 (cubeMeasure d)`. -/
@[expose] def trigModeLp (d : ℕ) (k : Fin d → ℤ) : Lp ℝ 2 (cubeMeasure d) :=
  (memLp_trigMode d k).toLp (trigMode k)

theorem trigModeLp_def (d : ℕ) (k : Fin d → ℤ) :
    trigModeLp d k = (memLp_trigMode d k).toLp (trigMode k) := by rfl

theorem coeFn_trigModeLp (d : ℕ) (k : Fin d → ℤ) :
    trigModeLp d k =ᵐ[cubeMeasure d] trigMode k := (memLp_trigMode d k).coeFn_toLp

theorem integral_trigMode_mul {d : ℕ} (k k' : Fin d → ℤ) :
    ∫ x, trigMode k x * trigMode k' x ∂(cubeMeasure d) = if k = k' then 1 else 0 := by
  have hpi := cubeMeasure_map_ofLp d
  have hcont : Continuous (fun y : Fin d → ℝ ↦
      ∏ i : Fin d, trigBasis1D (k i) (y i) * trigBasis1D (k' i) (y i)) :=
    continuous_finsetProd Finset.univ fun i _ ↦
      ((continuous_trigBasis1D (k i)).comp (continuous_apply i)).mul
        ((continuous_trigBasis1D (k' i)).comp (continuous_apply i))
  have hint := @integral_map _ _ _ _ _ (cubeMeasure d) _ _
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm (MeasurableEquiv.measurable _).aemeasurable
    (fun y : Fin d → ℝ ↦ ∏ i : Fin d, trigBasis1D (k i) (y i) * trigBasis1D (k' i) (y i))
    hcont.aestronglyMeasurable
  have hprod : (fun x : EuclideanSpace ℝ (Fin d) ↦ trigMode k x * trigMode k' x) =
      fun x ↦ ∏ i : Fin d,
        trigBasis1D (k i) ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm x i) *
          trigBasis1D (k' i) ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm x i) := by
    ext x; simp [trigMode_def, Finset.prod_mul_distrib]
  have hfub : ∫ y : Fin d → ℝ,
      (∏ i : Fin d, trigBasis1D (k i) (y i) * trigBasis1D (k' i) (y i))
      ∂(Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) =
      ∏ i : Fin d, ∫ t in Set.Ioo (0 : ℝ) 1, trigBasis1D (k i) t * trigBasis1D (k' i) t :=
    integral_fintype_prod_eq_prod (fun i (t : ℝ) ↦ trigBasis1D (k i) t * trigBasis1D (k' i) t)
  rw [hprod, ← hint, hpi, hfub]; simp_rw [integral_trigBasis1D_mul]
  by_cases hkk' : k = k'
  · subst hkk'; simp
  · simp only [hkk', ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hkk'
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- Orthonormality of `{trigModeLp d k}` in `Lp ℝ 2 (cubeMeasure d)`. -/
theorem orthonormal_trigModeLp (d : ℕ) : Orthonormal ℝ (fun k : Fin d → ℤ ↦ trigModeLp d k) := by
  rw [orthonormal_iff_ite]; intro k k'
  rw [trigModeLp_def d k', L2.inner_toLp (trigModeLp d k) (memLp_trigMode d k')]
  have hae : ∫ x, ⟪(trigModeLp d k) x, trigMode k' x⟫_ℝ ∂(cubeMeasure d) =
      ∫ x, trigMode k x * trigMode k' x ∂(cubeMeasure d) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_trigModeLp d k] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hae, integral_trigMode_mul]

lemma trigModeSingle_memLp (d dc : ℕ) (j : Fin dc) (k : Fin d → ℤ) :
    MemLp (fun x ↦ EuclideanSpace.single j (trigMode k x)) 2 (cubeMeasure d) := by
  have hcomp : (fun x ↦ EuclideanSpace.single j (trigMode k x)) =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin dc ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin dc ↦ ℝ) j) ∘ trigMode k := by
    ext x i; simp [EuclideanSpace.single, PiLp.single_apply, ContinuousLinearMap.single_apply]
  rw [hcomp]; exact ContinuousLinearMap.comp_memLp' _ (memLp_trigMode d k)

/-- Vector-valued real trigonometric mode $e_k(x) e_j \in L^2((0, 1)^d; \mathbb{R}^{d_c})$. -/
@[expose] def trigModeVecLp (d dc : ℕ) (k : Fin d → ℤ) (j : Fin dc) : SpatialL2 d dc :=
  (trigModeSingle_memLp d dc j k).toLp (fun x ↦ EuclideanSpace.single j (trigMode k x))

theorem trigModeVecLp_def (d dc : ℕ) (k : Fin d → ℤ) (j : Fin dc) :
    trigModeVecLp d dc k j =
      (trigModeSingle_memLp d dc j k).toLp (fun x ↦ EuclideanSpace.single j (trigMode k x)) := by
  rfl

/-- Orthonormality of the vector-valued real trigonometric modes `(k, j) ↦ e_k e_j` in
`SpatialL2 d dc`. -/
theorem orthonormal_trigModeVec (d dc : ℕ) :
    Orthonormal ℝ (fun kj : (Fin d → ℤ) × Fin dc ↦ trigModeVecLp d dc kj.1 kj.2) := by
  rw [orthonormal_iff_ite]; rintro ⟨k, j⟩ ⟨k', j'⟩
  rw [trigModeVecLp_def d dc k' j', L2.inner_toLp _ (trigModeSingle_memLp d dc j' k')]
  have hae : ∫ x, ⟪(trigModeVecLp d dc k j) x,
        EuclideanSpace.single j' (trigMode k' x)⟫_ℝ ∂(cubeMeasure d) =
      ∫ x, ⟪EuclideanSpace.single j (trigMode k x),
        EuclideanSpace.single j' (trigMode k' x)⟫_ℝ ∂(cubeMeasure d) := by
    refine integral_congr_ae ?_
    filter_upwards [(trigModeSingle_memLp d dc j k).coeFn_toLp] with x hx
    rw [trigModeVecLp_def, hx]
  rw [hae]
  have hinner : ∀ x : EuclideanSpace ℝ (Fin d),
      ⟪EuclideanSpace.single j (trigMode k x), EuclideanSpace.single j' (trigMode k' x)⟫_ℝ =
        if j = j' then trigMode k x * trigMode k' x else 0 := fun x ↦ by
    rw [EuclideanSpace.inner_single_left, conj_trivial]
    by_cases hjj' : j = j' <;> simp [hjj', EuclideanSpace.single]
  simp_rw [hinner]
  by_cases hjj' : j = j'
  · subst hjj'; simp [integral_trigMode_mul]
  · simp [hjj']

/-- Real trigonometric Fourier coefficient $\hat{v}(k)_j = \int_{(0,1)^d} e_k(x) v(x)_j \, dx$
of `v : SpatialL2 d dc`. -/
@[expose] def fourierCoeff {d dc : ℕ} (v : SpatialL2 d dc) (k : Fin d → ℤ) (j : Fin dc) : ℝ :=
  ⟪trigModeVecLp d dc k j, v⟫_ℝ

theorem fourierCoeff_def {d dc : ℕ} (v : SpatialL2 d dc) (k : Fin d → ℤ) (j : Fin dc) :
    fourierCoeff v k j = ⟪trigModeVecLp d dc k j, v⟫_ℝ := by rfl

theorem fourierCoeff_zero {d dc : ℕ} (k : Fin d → ℤ) (j : Fin dc) :
    fourierCoeff (0 : SpatialL2 d dc) k j = 0 := by
  simp only [fourierCoeff_def, inner_zero_right]

/-- Constant-output spatial $L^2((0, 1)^d; \mathbb{R})$ function associated with a scalar $y \in
\mathbb{R}$, used for the scalar-functional subspace. -/
def constSpatialL2 (d : ℕ) (y : ℝ) : SpatialL2 d 1 :=
  MeasureTheory.Lp.const 2 (cubeMeasure d) (WithLp.toLp 2 (fun _ : Fin 1 ↦ y))

theorem constSpatialL2_def (d : ℕ) (y : ℝ) :
    constSpatialL2 d y =
      MeasureTheory.Lp.const 2 (cubeMeasure d) (WithLp.toLp 2 (fun _ : Fin 1 ↦ y)) := by
  rw [constSpatialL2]

theorem norm_constSpatialL2 (d : ℕ) (y : ℝ) : ‖constSpatialL2 d y‖ = |y| := by
  have hp : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  rw [constSpatialL2_def, MeasureTheory.Lp.norm_const (p := 2) (cubeMeasure d) _ hp]
  have h1 : (cubeMeasure d).real Set.univ = 1 := by simp [Measure.real, measure_univ]
  rw [h1, Real.one_rpow, mul_one, EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

theorem dist_constSpatialL2 (d : ℕ) (y z : ℝ) :
    dist (constSpatialL2 d y) (constSpatialL2 d z) = |y - z| := by
  rw [dist_eq_norm]
  have hsub : constSpatialL2 d y - constSpatialL2 d z = constSpatialL2 d (y - z) := by
    simp only [constSpatialL2_def, ← map_sub]; congr 1
  rw [hsub, norm_constSpatialL2]

theorem trigModeVecLp_zero_eq_constSpatialL2 (d : ℕ) :
    trigModeVecLp d 1 0 0 = constSpatialL2 d 1 := by
  rw [trigModeVecLp_def, constSpatialL2_def]
  ext1
  have h1 := (trigModeSingle_memLp d 1 0 0).coeFn_toLp
  have h2 := MeasureTheory.Lp.coeFn_const (p := 2) (cubeMeasure d)
    (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, hx2]
  ext i
  fin_cases i
  simp [trigMode_def, trigBasis1D_zero]

/-! ### 4. Orthonormal Complex Fourier Basis & Real-Valued Hermitian Expansions -/

/-- Complex 1D Fourier exponential $e^{2\pi i n t}$ on $\mathbb{R}$. -/
@[expose] def complexMode1D (n : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))

theorem complexMode1D_def (n : ℤ) (t : ℝ) :
    complexMode1D n t = Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) := by rfl

theorem continuous_complexMode1D (n : ℤ) : Continuous (complexMode1D n) := by
  rw [show complexMode1D n = fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))
    from funext (complexMode1D_def n)]
  fun_prop

theorem norm_complexMode1D (n : ℤ) (t : ℝ) : ‖complexMode1D n t‖ = 1 := by
  rw [complexMode1D_def,
    show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ) =
      ↑(2 * Real.pi * (n : ℝ) * t) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem star_complexMode1D (n : ℤ) (t : ℝ) : star (complexMode1D n t) = complexMode1D (-n) t := by
  rw [complexMode1D_def, complexMode1D_def, RCLike.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast, Int.cast_neg]
  ring

private lemma integral_complexMode1D_mul (n m : ℤ) :
    ∫ t in Set.Ioo (0 : ℝ) 1, star (complexMode1D n t) * complexMode1D m t =
      if n = m then (1 : ℂ) else 0 := by
  have hi : ∫ t in Set.Ioo (0 : ℝ) 1, star (complexMode1D n t) * complexMode1D m t =
      ∫ t in (0 : ℝ)..1, star (complexMode1D n t) * complexMode1D m t := by
    rw [intervalIntegral.integral_of_le zero_le_one]; exact setIntegral_congr_set Ioo_ae_eq_Ioc
  have hfn : (fun t : ℝ ↦ star (complexMode1D n t) * complexMode1D m t) =
      fun t : ℝ ↦ Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * ((m - n : ℤ) : ℂ)) * (t : ℂ)) :=
    by
    ext t
    rw [star_complexMode1D, complexMode1D_def, complexMode1D_def, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hi, hfn]
  by_cases hnm : n = m
  · subst hnm; simp
  · have hdiff : (m - n : ℤ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hnm)
    have hc : 2 * (Real.pi : ℂ) * Complex.I * ((m - n : ℤ) : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Int.cast_ne_zero.mpr hdiff
    rw [integral_exp_mul_complex hc, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero,
      Complex.exp_zero,
      show 2 * (Real.pi : ℂ) * Complex.I * ((m - n : ℤ) : ℂ) =
        ((m - n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, sub_self, zero_div]
    simp [hnm]

/-- Tensorized complex Fourier exponential $e_k(x) = \prod_{i=1}^d e^{2\pi i k_i x_i}$ on
$(0, 1)^d$. -/
@[expose] def complexMode {d : ℕ} (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∏ i : Fin d, complexMode1D (k i) (x i)

theorem complexMode_def {d : ℕ} (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    complexMode k x = ∏ i : Fin d, complexMode1D (k i) (x i) := by rfl

theorem continuous_complexMode {d : ℕ} (k : Fin d → ℤ) : Continuous (complexMode k) := by
  rw [show complexMode k = fun x ↦ ∏ i : Fin d, complexMode1D (k i) (x i) from
    funext (complexMode_def k)]
  exact continuous_finsetProd Finset.univ fun i _ ↦
    (continuous_complexMode1D (k i)).comp (PiLp.continuous_apply 2 _ i)

theorem norm_complexMode {d : ℕ} (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖complexMode k x‖ = 1 := by
  rw [complexMode_def, norm_prod]
  exact Finset.prod_eq_one fun i _ ↦ norm_complexMode1D (k i) (x i)

theorem star_complexMode {d : ℕ} (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    star (complexMode k x) = complexMode (-k) x := by
  rw [complexMode_def, complexMode_def, star_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [star_complexMode1D]; rfl

theorem complexMode_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : complexMode 0 x = 1 := by
  simp [complexMode_def, complexMode1D_def]

theorem memLp_complexMode (d : ℕ) (k : Fin d → ℤ) : MemLp (complexMode k) 2 (cubeMeasure d) :=
  MemLp.of_bound (continuous_complexMode k).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by rw [norm_complexMode])

theorem integral_complexMode_conj_mul {d : ℕ} (k k' : Fin d → ℤ) :
    ∫ x, star (complexMode k x) * complexMode k' x ∂(cubeMeasure d) =
      if k = k' then (1 : ℂ) else 0 := by
  have hpi := cubeMeasure_map_ofLp d
  have hcont : Continuous (fun y : Fin d → ℝ ↦
      ∏ i : Fin d, star (complexMode1D (k i) (y i)) * complexMode1D (k' i) (y i)) :=
    continuous_finsetProd Finset.univ fun i _ ↦
      ((continuous_star.comp (continuous_complexMode1D (k i))).comp (continuous_apply i)).mul
        ((continuous_complexMode1D (k' i)).comp (continuous_apply i))
  have hint := @integral_map _ _ _ _ _ (cubeMeasure d) _ _
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm (MeasurableEquiv.measurable _).aemeasurable
    (fun y : Fin d → ℝ ↦
      ∏ i : Fin d, star (complexMode1D (k i) (y i)) * complexMode1D (k' i) (y i))
    hcont.aestronglyMeasurable
  have hprod : (fun x : EuclideanSpace ℝ (Fin d) ↦ star (complexMode k x) * complexMode k' x) =
      fun x ↦ ∏ i : Fin d,
        star (complexMode1D (k i) ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm x i)) *
          complexMode1D (k' i) ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm x i) := by
    ext x; simp [complexMode_def, star_prod, Finset.prod_mul_distrib]
  have hfub : ∫ y : Fin d → ℝ,
      (∏ i : Fin d, star (complexMode1D (k i) (y i)) * complexMode1D (k' i) (y i))
      ∂(Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) =
      ∏ i : Fin d,
        ∫ t in Set.Ioo (0 : ℝ) 1, star (complexMode1D (k i) t) * complexMode1D (k' i) t :=
    integral_fintype_prod_eq_prod
      (fun i (t : ℝ) ↦ star (complexMode1D (k i) t) * complexMode1D (k' i) t)
  rw [hprod, ← hint, hpi, hfub]; simp_rw [integral_complexMode1D_mul]
  by_cases hkk' : k = k'
  · subst hkk'; simp
  · simp only [hkk', ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hkk'
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

lemma complexModeSingle_memLp (d dc : ℕ) (j : Fin dc) (k : Fin d → ℤ) :
    MemLp (fun x ↦ EuclideanSpace.single j (complexMode k x)) 2 (cubeMeasure d) := by
  have hcomp : (fun x ↦ EuclideanSpace.single j (complexMode k x)) =
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin dc ↦ ℂ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.single (R := ℂ) (φ := fun _ : Fin dc ↦ ℂ) j) ∘ complexMode k := by
    ext x i; simp [EuclideanSpace.single, PiLp.single_apply, ContinuousLinearMap.single_apply]
  rw [hcomp]; exact ContinuousLinearMap.comp_memLp' _ (memLp_complexMode d k)

/-- Vector-valued complex Fourier mode $e_k(x) e_j \in L^2((0, 1)^d; \mathbb{C}^{d_c})$. -/
@[expose] def complexModeVecLp (d dc : ℕ) (k : Fin d → ℤ) (j : Fin dc) : SpatialL2ℂ d dc :=
  (complexModeSingle_memLp d dc j k).toLp (fun x ↦ EuclideanSpace.single j (complexMode k x))

theorem complexModeVecLp_def (d dc : ℕ) (k : Fin d → ℤ) (j : Fin dc) :
    complexModeVecLp d dc k j =
      (complexModeSingle_memLp d dc j k).toLp
        (fun x ↦ EuclideanSpace.single j (complexMode k x)) := by rfl

/-- Orthonormality of the complex vector-valued Fourier modes `(k, j) ↦ e_k e_j` in
`SpatialL2ℂ d dc`. -/
theorem orthonormal_complexModeVec (d dc : ℕ) :
    Orthonormal ℂ (fun kj : (Fin d → ℤ) × Fin dc ↦ complexModeVecLp d dc kj.1 kj.2) := by
  rw [orthonormal_iff_ite]; rintro ⟨k, j⟩ ⟨k', j'⟩
  rw [complexModeVecLp_def d dc k' j', L2.inner_toLp _ (complexModeSingle_memLp d dc j' k')]
  have hae : ∫ x, ⟪(complexModeVecLp d dc k j) x,
        EuclideanSpace.single j' (complexMode k' x)⟫_ℂ ∂(cubeMeasure d) =
      ∫ x, ⟪EuclideanSpace.single j (complexMode k x),
        EuclideanSpace.single j' (complexMode k' x)⟫_ℂ ∂(cubeMeasure d) := by
    refine integral_congr_ae ?_
    filter_upwards [(complexModeSingle_memLp d dc j k).coeFn_toLp] with x hx
    rw [complexModeVecLp_def, hx]
  rw [hae]
  have hinner : ∀ x : EuclideanSpace ℝ (Fin d),
      ⟪EuclideanSpace.single j (complexMode k x),
        EuclideanSpace.single j' (complexMode k' x)⟫_ℂ =
        if j = j' then star (complexMode k x) * complexMode k' x else 0 := fun x ↦ by
    rw [EuclideanSpace.inner_single_left]
    by_cases hjj' : j = j' <;> simp [hjj', EuclideanSpace.single, RCLike.star_def]
  simp_rw [hinner]
  by_cases hjj' : j = j'
  · subst hjj'
    simpa [RCLike.star_def] using integral_complexMode_conj_mul k k'
  · simp [hjj']

/-- Pointwise isometric embedding $\mathbb{R}^{d_c} \hookrightarrow \mathbb{C}^{d_c}$. -/
@[expose] def ofRealVecCLM (dc : ℕ) :
    EuclideanSpace ℝ (Fin dc) →L[ℝ] EuclideanSpace ℂ (Fin dc) :=
  { toFun := fun v ↦ WithLp.toLp 2 (fun j : Fin dc ↦ (v j : ℂ))
    map_add' := fun u v ↦ by ext j; simp
    map_smul' := fun c v ↦ by ext j; simp
    cont := by
      have h : Continuous (fun v : EuclideanSpace ℝ (Fin dc) ↦
          WithLp.toLp 2 (fun j : Fin dc ↦ (v j : ℂ))) :=
        (PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun j ↦ Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ j))
      exact h }

lemma ofRealVecCLM_apply {dc : ℕ} (v : EuclideanSpace ℝ (Fin dc)) (j : Fin dc) :
    ofRealVecCLM dc v j = (v j : ℂ) := rfl

lemma norm_ofRealVecCLM {dc : ℕ} (v : EuclideanSpace ℝ (Fin dc)) :
    ‖ofRealVecCLM dc v‖ = ‖v‖ := by
  have hsq : ‖ofRealVecCLM dc v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ofRealVecCLM_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (ofRealVecCLM dc v), norm_nonneg v]

/-- Canonical $L^2$-isometric real embedding `SpatialL2 d dc →L[ℝ] SpatialL2ℂ d dc`. -/
@[expose] def realToComplexSpatialL2 (d dc : ℕ) : SpatialL2 d dc →L[ℝ] SpatialL2ℂ d dc :=
  (ofRealVecCLM dc).compLpL 2 (cubeMeasure d)

theorem realToComplexSpatialL2_coeFn {d dc : ℕ} (v : SpatialL2 d dc) :
    ∀ᵐ x ∂(cubeMeasure d), (realToComplexSpatialL2 d dc v) x = ofRealVecCLM dc (v x) :=
  ContinuousLinearMap.coeFn_compLp (ofRealVecCLM dc) v

theorem norm_realToComplexSpatialL2 {d dc : ℕ} (v : SpatialL2 d dc) :
    ‖realToComplexSpatialL2 d dc v‖ = ‖v‖ := by
  have hsq : ‖realToComplexSpatialL2 d dc v‖ ^ 2 = ‖v‖ ^ 2 := by
    have h1 : ‖realToComplexSpatialL2 d dc v‖ ^ 2 =
        (⟪realToComplexSpatialL2 d dc v, realToComplexSpatialL2 d dc v⟫_ℂ).re := by
      rw [inner_self_eq_norm_sq_to_K]
      change ‖realToComplexSpatialL2 d dc v‖ ^ 2 =
        (((‖realToComplexSpatialL2 d dc v‖ : ℂ) ^ 2)).re
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have h2 : ‖v‖ ^ 2 = ⟪v, v⟫_ℝ := (real_inner_self_eq_norm_sq v).symm
    rw [h1, h2, L2.inner_def, L2.inner_def]
    have h_eq : ∫ x, ⟪(realToComplexSpatialL2 d dc v) x, (realToComplexSpatialL2 d dc v) x⟫_ℂ
          ∂(cubeMeasure d) =
        Complex.ofRealCLM (∫ x, ⟪v x, v x⟫_ℝ ∂(cubeMeasure d)) := by
      rw [← Complex.ofRealCLM.integral_comp_comm (L2.integrable_inner v v)]
      refine integral_congr_ae ?_
      filter_upwards [realToComplexSpatialL2_coeFn v] with x hx
      rw [hx]
      change ⟪ofRealVecCLM dc (v x), ofRealVecCLM dc (v x)⟫_ℂ = (⟪v x, v x⟫_ℝ : ℂ)
      rw [inner_self_eq_norm_sq_to_K, norm_ofRealVecCLM]
      exact (Complex.ofReal_pow ‖v x‖ 2).symm.trans
        (congrArg ((↑) : ℝ → ℂ) (real_inner_self_eq_norm_sq (v x)).symm)
    rw [h_eq, Complex.ofRealCLM_apply, Complex.ofReal_re]
  nlinarith [norm_nonneg (realToComplexSpatialL2 d dc v), norm_nonneg v]

/-- Complex Fourier coefficient $\hat{v}(k)_j = \int_{(0,1)^d} e^{-2\pi i k \cdot x} v(x)_j \, dx$
of `v : SpatialL2 d dc`. -/
@[expose] def complexFourierCoeff {d dc : ℕ} (v : SpatialL2 d dc) (k : Fin d → ℤ)
    (j : Fin dc) : ℂ :=
  ⟪complexModeVecLp d dc k j, realToComplexSpatialL2 d dc v⟫_ℂ

theorem complexFourierCoeff_def {d dc : ℕ} (v : SpatialL2 d dc) (k : Fin d → ℤ) (j : Fin dc) :
    complexFourierCoeff v k j = ⟪complexModeVecLp d dc k j, realToComplexSpatialL2 d dc v⟫_ℂ := by
  rfl

theorem complexFourierCoeff_eq_integral {d dc : ℕ} (v : SpatialL2 d dc) (k : Fin d → ℤ)
    (j : Fin dc) :
    complexFourierCoeff v k j =
      ∫ x, star (complexMode k x) * (v x j : ℂ) ∂(cubeMeasure d) := by
  rw [complexFourierCoeff_def, complexModeVecLp_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(complexModeSingle_memLp d dc j k).coeFn_toLp,
    realToComplexSpatialL2_coeFn v] with x hx1 hx2
  rw [hx1, hx2, EuclideanSpace.inner_single_left, ofRealVecCLM_apply, RCLike.star_def]

theorem complexFourierCoeff_sub {d dc : ℕ} (v w : SpatialL2 d dc) (k : Fin d → ℤ)
    (j : Fin dc) :
    complexFourierCoeff (v - w) k j = complexFourierCoeff v k j - complexFourierCoeff w k j := by
  simp only [complexFourierCoeff_def, map_sub, inner_sub_right]

theorem complexFourierCoeff_zero {d dc : ℕ} (k : Fin d → ℤ) (j : Fin dc) :
    complexFourierCoeff (0 : SpatialL2 d dc) k j = 0 := by
  simp only [complexFourierCoeff_def, map_zero, inner_zero_right]

theorem complexFourierCoeff_neg {d dc : ℕ} (v : SpatialL2 d dc) (k : Fin d → ℤ) (j : Fin dc) :
    complexFourierCoeff v (-k) j = star (complexFourierCoeff v k j) := by
  rw [complexFourierCoeff_eq_integral, complexFourierCoeff_eq_integral]
  have hconj : star (∫ x, star (complexMode k x) * (v x j : ℂ) ∂(cubeMeasure d)) =
      ∫ x, star (star (complexMode k x) * (v x j : ℂ)) ∂(cubeMeasure d) :=
    (integral_conj (μ := cubeMeasure d)).symm
  rw [hconj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hstar : star (complexMode (-k) x) = complexMode k x := by
    rw [star_complexMode, neg_neg]
  dsimp only
  rw [hstar, star_mul, mul_comm, RCLike.star_def, starRingEnd_self_apply, Complex.conj_ofReal]

theorem complexFourierCoeff_zero_eq_inner_constSpatialL2 (d : ℕ) (v : SpatialL2 d 1) :
    (complexFourierCoeff v 0 0).re = ⟪constSpatialL2 d 1, v⟫_ℝ := by
  have hint_c : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (v x 0 : ℂ)) (cubeMeasure d) := by
    have hL2 := L2.integrable_inner (𝕜 := ℂ) (complexModeVecLp d 1 0 0)
      (realToComplexSpatialL2 d 1 v)
    refine hL2.congr ?_
    filter_upwards [(complexModeSingle_memLp d 1 0 0).coeFn_toLp,
      realToComplexSpatialL2_coeFn v] with x hx1 hx2
    rw [complexModeVecLp_def, hx1, hx2, EuclideanSpace.inner_single_left, ofRealVecCLM_apply]
    simp [complexMode_zero]
  have hre_eq : (complexFourierCoeff v 0 0).re = ∫ x, v x 0 ∂(cubeMeasure d) := by
    rw [complexFourierCoeff_eq_integral]
    have h1 : (fun x : EuclideanSpace ℝ (Fin d) ↦ star (complexMode 0 x) * (v x 0 : ℂ)) =
        fun x ↦ (v x 0 : ℂ) := by ext x; simp [complexMode_zero]
    rw [h1]
    change Complex.reCLM (∫ x, (v x 0 : ℂ) ∂(cubeMeasure d)) = _
    rw [← Complex.reCLM.integral_comp_comm hint_c]
    simp
  rw [hre_eq, constSpatialL2_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MeasureTheory.Lp.coeFn_const (p := 2) (cubeMeasure d)
    (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))] with x hx
  rw [hx, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct]

/-- Bessel's inequality for finitely many complex Fourier modes:
$\sum_{|k|_\infty < \kappa} \sum_{j=1}^{d_c} \|\hat{v}(k)_j\|^2 \le \|v\|_{L^2}^2$. -/
theorem sum_complexFourierCoeff_sq_le {d dc κ : ℕ} (v : SpatialL2 d dc) :
    ∑ k : FourierModeIdx d κ, ∑ j : Fin dc, ‖complexFourierCoeff v k.val j‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  let s : Finset ((Fin d → ℤ) × Fin dc) :=
    (Finset.univ : Finset (FourierModeIdx d κ)).image (fun k ↦ k.val) ×ˢ Finset.univ
  have hb := (orthonormal_complexModeVec d dc).sum_inner_products_le
    (x := realToComplexSpatialL2 d dc v) (s := s)
  have heq : ∑ kj ∈ s, ‖⟪complexModeVecLp d dc kj.1 kj.2, realToComplexSpatialL2 d dc v⟫_ℂ‖ ^ 2 =
      ∑ k : FourierModeIdx d κ, ∑ j : Fin dc, ‖complexFourierCoeff v k.val j‖ ^ 2 := by
    rw [Finset.sum_product, Finset.sum_image (fun a _ b _ h ↦ FourierModeIdx.ext h)]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [complexFourierCoeff_def]
  rw [heq, norm_realToComplexSpatialL2] at hb
  exact hb

/-- Complex finite Fourier expansion in `SpatialL2ℂ d dc`. -/
@[expose] def complexExpand {d dc κ : ℕ} (c : FourierModeIdx d κ → Fin dc → ℂ) :
    SpatialL2ℂ d dc :=
  ∑ k : FourierModeIdx d κ, ∑ j : Fin dc, c k j • complexModeVecLp d dc k.val j

theorem complexExpand_def {d dc κ : ℕ} (c : FourierModeIdx d κ → Fin dc → ℂ) :
    complexExpand c =
      ∑ k : FourierModeIdx d κ, ∑ j : Fin dc, c k j • complexModeVecLp d dc k.val j :=
  rfl

@[simp]
theorem complexExpand_zero {d dc κ : ℕ} :
    complexExpand (0 : FourierModeIdx d κ → Fin dc → ℂ) = 0 := by
  simp [complexExpand]

theorem complexExpand_sub {d dc κ : ℕ} (c₁ c₂ : FourierModeIdx d κ → Fin dc → ℂ) :
    complexExpand c₁ - complexExpand c₂ = complexExpand (c₁ - c₂) := by
  simp only [complexExpand, ← Finset.sum_sub_distrib, ← sub_smul]; rfl

theorem norm_sq_complexExpand {d dc κ : ℕ} (c : FourierModeIdx d κ → Fin dc → ℂ) :
    ‖complexExpand c‖ ^ 2 = ∑ k : FourierModeIdx d κ, ∑ j : Fin dc, ‖c k j‖ ^ 2 := by
  let s : Finset ((Fin d → ℤ) × Fin dc) :=
    (Finset.univ : Finset (FourierModeIdx d κ)).image (fun k ↦ k.val) ×ˢ Finset.univ
  let l : (Fin d → ℤ) × Fin dc → ℂ := fun kj ↦
    if hk : ∀ i : Fin d, |kj.1 i| < (κ : ℤ) then c ⟨kj.1, hk⟩ kj.2 else 0
  have hinj : Function.Injective (fun k : FourierModeIdx d κ ↦ k.val) :=
    fun _ _ h ↦ FourierModeIdx.ext h
  have hsum_eq : complexExpand c = ∑ kj ∈ s, l kj • complexModeVecLp d dc kj.1 kj.2 := by
    rw [complexExpand, Finset.sum_product, Finset.sum_image (fun a _ b _ h ↦ hinj h)]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [l, k.bound]
  have hre : ‖complexExpand c‖ ^ 2 = (⟪complexExpand c, complexExpand c⟫_ℂ).re := by
    rw [inner_self_eq_norm_sq_to_K]
    change ‖complexExpand c‖ ^ 2 = (((‖complexExpand c‖ : ℂ) ^ 2)).re
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hre, hsum_eq, (orthonormal_complexModeVec d dc).inner_sum l l s, Complex.re_sum,
    Finset.sum_product, Finset.sum_image (fun a _ b _ h ↦ hinj h)]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hl_eq : l (k.val, j) = c k j := by simp [l, k.bound]
  rw [hl_eq]
  change ((starRingEnd ℂ) (c k j) * c k j).re = ‖c k j‖ ^ 2
  rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Pointwise coordinate real-part projection $\mathbb{C}^{d_c} \to \mathbb{R}^{d_c}$. -/
@[expose] def reVecCLM (dc : ℕ) :
    EuclideanSpace ℂ (Fin dc) →L[ℝ] EuclideanSpace ℝ (Fin dc) :=
  { toFun := fun v ↦ WithLp.toLp 2 (fun j : Fin dc ↦ (v j).re)
    map_add' := fun u v ↦ by ext j; simp
    map_smul' := fun c v ↦ by ext j; simp
    cont := by
      have h : Continuous (fun v : EuclideanSpace ℂ (Fin dc) ↦
          WithLp.toLp 2 (fun j : Fin dc ↦ (v j).re)) :=
        (PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun j ↦ Complex.continuous_re.comp (PiLp.continuous_apply 2 _ j))
      exact h }

lemma reVecCLM_apply {dc : ℕ} (v : EuclideanSpace ℂ (Fin dc)) (j : Fin dc) :
    reVecCLM dc v j = (v j).re := rfl

lemma ofRealVecCLM_reVecCLM_of_im_zero {dc : ℕ} {v : EuclideanSpace ℂ (Fin dc)}
    (him : ∀ j : Fin dc, (v j).im = 0) :
    ofRealVecCLM dc (reVecCLM dc v) = v := by
  ext j; rw [ofRealVecCLM_apply, reVecCLM_apply]; exact Complex.ext rfl (him j).symm

/-- Real-part projection `SpatialL2ℂ d dc →L[ℝ] SpatialL2 d dc` mapping conjugate-symmetric
complex Fourier expansions isometrically into `SpatialL2 d dc`. -/
@[expose] def complexToRealSpatialL2 (d dc : ℕ) : SpatialL2ℂ d dc →L[ℝ] SpatialL2 d dc :=
  (reVecCLM dc).compLpL 2 (cubeMeasure d)

theorem complexToRealSpatialL2_coeFn {d dc : ℕ} (v : SpatialL2ℂ d dc) :
    ∀ᵐ x ∂(cubeMeasure d), (complexToRealSpatialL2 d dc v) x = reVecCLM dc (v x) :=
  ContinuousLinearMap.coeFn_compLp (reVecCLM dc) v

/-- Real-part finite Fourier expansion in `SpatialL2 d dc`. -/
@[expose] def complexExpandReal {d dc κ : ℕ} (c : FourierModeIdx d κ → Fin dc → ℂ) :
    SpatialL2 d dc :=
  complexToRealSpatialL2 d dc (complexExpand c)

theorem complexExpandReal_def {d dc κ : ℕ} (c : FourierModeIdx d κ → Fin dc → ℂ) :
    complexExpandReal c = complexToRealSpatialL2 d dc (complexExpand c) :=
  rfl

@[simp]
theorem complexExpandReal_zero {d dc κ : ℕ} :
    complexExpandReal (0 : FourierModeIdx d κ → Fin dc → ℂ) = 0 := by
  rw [complexExpandReal_def, complexExpand_zero, map_zero]

theorem complexExpandReal_sub {d dc κ : ℕ} (c₁ c₂ : FourierModeIdx d κ → Fin dc → ℂ) :
    complexExpandReal c₁ - complexExpandReal c₂ = complexExpandReal (c₁ - c₂) := by
  rw [complexExpandReal_def, complexExpandReal_def, complexExpandReal_def,
    ← map_sub, complexExpand_sub]

private lemma complexExpand_coeFn {d dc κ : ℕ} (c : FourierModeIdx d κ → Fin dc → ℂ) :
    ∀ᵐ x ∂(cubeMeasure d), (complexExpand c) x = WithLp.toLp 2 (fun j : Fin dc ↦
      ∑ k : FourierModeIdx d κ, c k j * complexMode k.val x) := by
  have hsum_ae : (complexExpand c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin dc)) =ᵐ[
      cubeMeasure d] fun x ↦ ∑ k : FourierModeIdx d κ, ∑ j : Fin dc,
        c k j • EuclideanSpace.single j (complexMode k.val x) := by
    have hstep : ∀ (s : Finset (FourierModeIdx d κ)),
        ((∑ k ∈ s, ∑ j : Fin dc, c k j • complexModeVecLp d dc k.val j : SpatialL2ℂ d dc) :
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin dc)) =ᵐ[cubeMeasure d]
        fun x ↦ ∑ k ∈ s, ∑ j : Fin dc,
          c k j • EuclideanSpace.single j (complexMode k.val x) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        filter_upwards [Lp.coeFn_zero (EuclideanSpace ℂ (Fin dc)) 2 (cubeMeasure d)] with x hx
        rw [Finset.sum_empty, hx]; simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        have hrow : ((∑ j : Fin dc, c a j • complexModeVecLp d dc a.val j : SpatialL2ℂ d dc) :
            EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin dc)) =ᵐ[cubeMeasure d]
            fun x ↦ ∑ j : Fin dc, c a j • EuclideanSpace.single j (complexMode a.val x) := by
          have hsub : ∀ (t : Finset (Fin dc)),
              ((∑ j ∈ t, c a j • complexModeVecLp d dc a.val j : SpatialL2ℂ d dc) :
                EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin dc)) =ᵐ[cubeMeasure d]
              fun x ↦ ∑ j ∈ t, c a j • EuclideanSpace.single j (complexMode a.val x) := by
            intro t
            induction t using Finset.induction_on with
            | empty =>
              filter_upwards [Lp.coeFn_zero (EuclideanSpace ℂ (Fin dc)) 2 (cubeMeasure d)]
                with x hx
              rw [Finset.sum_empty, hx]; simp
            | @insert j t hj iht =>
              rw [Finset.sum_insert hj]
              filter_upwards [Lp.coeFn_add (c a j • complexModeVecLp d dc a.val j)
                  (∑ j' ∈ t, c a j' • complexModeVecLp d dc a.val j'),
                Lp.coeFn_smul (c a j) (complexModeVecLp d dc a.val j),
                (complexModeSingle_memLp d dc j a.val).coeFn_toLp, iht] with x hadd hsm hm hti
              rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, complexModeVecLp_def, hm, hti,
                Finset.sum_insert hj]
          exact hsub Finset.univ
        filter_upwards [Lp.coeFn_add (∑ j : Fin dc, c a j • complexModeVecLp d dc a.val j)
            (∑ k ∈ s, ∑ j : Fin dc, c k j • complexModeVecLp d dc k.val j),
            hrow, ih] with x ha' hr hi
        rw [ha', Pi.add_apply, hr, hi, Finset.sum_insert ha]
    simpa [complexExpand] using hstep Finset.univ
  filter_upwards [hsum_ae] with x hx
  rw [hx]
  ext j
  simp only [EuclideanSpace.single]
  change (∑ k : FourierModeIdx d κ, ∑ y : Fin dc,
      c k y • (PiLp.single (2 : ℝ≥0∞) y (complexMode k.val x))).ofLp j =
    ∑ k : FourierModeIdx d κ, c k j * complexMode k.val x
  have hsum_apply : ∀ (s : Finset (FourierModeIdx d κ))
      (g : FourierModeIdx d κ → EuclideanSpace ℂ (Fin dc)),
      (∑ k ∈ s, g k).ofLp j = ∑ k ∈ s, (g k).ofLp j := fun s g ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hsum_apply2 : ∀ (t : Finset (Fin dc)) (g : Fin dc → EuclideanSpace ℂ (Fin dc)),
      (∑ y ∈ t, g y).ofLp j = ∑ y ∈ t, (g y).ofLp j := fun t g ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hsum_apply2, Finset.sum_eq_single j]
  · simp
  · intro y _ hy
    simp [hy.symm]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

theorem complexExpand_conj_eq_of_hermitian {d dc κ : ℕ}
    {c : FourierModeIdx d κ → Fin dc → ℂ} (hc : ∀ k j, c (-k) j = star (c k j)) :
    ∀ᵐ x ∂(cubeMeasure d), ∀ j : Fin dc, ((complexExpand c) x j).im = 0 := by
  filter_upwards [complexExpand_coeFn c] with x hx j
  rw [hx]
  set S : ℂ := ∑ k : FourierModeIdx d κ, c k j * complexMode k.val x
  have hstar_eq : star S = S := by
    have hreidx : ∑ k : FourierModeIdx d κ, star (c k j) * star (complexMode k.val x) =
        ∑ k : FourierModeIdx d κ, c (-k) j * complexMode (-k).val x := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hc k j, star_complexMode]; rfl
    calc star S
        = ∑ k : FourierModeIdx d κ, star (c k j * complexMode k.val x) := by
          simp only [S, star_sum]
      _ = ∑ k : FourierModeIdx d κ, star (complexMode k.val x) * star (c k j) := by
          refine Finset.sum_congr rfl fun k _ ↦ star_mul _ _
      _ = ∑ k : FourierModeIdx d κ, star (c k j) * star (complexMode k.val x) := by
          refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      _ = ∑ k : FourierModeIdx d κ, c (-k) j * complexMode (-k).val x := hreidx
      _ = S := by
          refine Fintype.sum_equiv
            ({ toFun := fun k ↦ -k, invFun := fun k ↦ -k,
               left_inv := neg_neg, right_inv := neg_neg } :
              FourierModeIdx d κ ≃ FourierModeIdx d κ) _ _ fun k ↦ rfl
  have him : (-S.im : ℝ) = S.im := by
    have h := congrArg Complex.im hstar_eq
    simpa [Complex.star_def, Complex.conj_im] using h
  linarith

theorem norm_sq_complexExpandReal {d dc κ : ℕ} {c : FourierModeIdx d κ → Fin dc → ℂ}
    (hc : ∀ k j, c (-k) j = star (c k j)) :
    ‖complexExpandReal c‖ ^ 2 = ∑ k : FourierModeIdx d κ, ∑ j : Fin dc, ‖c k j‖ ^ 2 := by
  have heq : realToComplexSpatialL2 d dc (complexExpandReal c) = complexExpand c := by
    ext1
    filter_upwards [realToComplexSpatialL2_coeFn (complexExpandReal c),
      complexToRealSpatialL2_coeFn (complexExpand c),
      complexExpand_conj_eq_of_hermitian hc] with x hr hc' him
    rw [hr, complexExpandReal, hc', ofRealVecCLM_reVecCLM_of_im_zero him]
  calc ‖complexExpandReal c‖ ^ 2
      = ‖realToComplexSpatialL2 d dc (complexExpandReal c)‖ ^ 2 := by
        rw [norm_realToComplexSpatialL2]
    _ = ‖complexExpand c‖ ^ 2 := by rw [heq]
    _ = ∑ k : FourierModeIdx d κ, ∑ j : Fin dc, ‖c k j‖ ^ 2 := norm_sq_complexExpand c

theorem complexExpandReal_singleton_zero {d : ℕ} (c : FourierModeIdx d 1 → Fin 1 → ℂ) :
    complexExpandReal c = constSpatialL2 d (c ⟨0, fun _ ↦ by norm_num⟩ 0).re := by
  let k0 : FourierModeIdx d 1 := ⟨0, fun _ ↦ by norm_num⟩
  have hk0 : ∀ k : FourierModeIdx d 1, k = k0 := fun k ↦ by
    ext i
    have hk_lt := k.bound i
    change |k.val i| < ((1 : ℕ) : ℤ) at hk_lt
    rw [abs_lt] at hk_lt
    change k.val i = 0
    omega
  have huniv : (Finset.univ : Finset (FourierModeIdx d 1)) = {k0} := by
    ext k; simp [hk0 k]
  ext1
  filter_upwards [complexToRealSpatialL2_coeFn (complexExpand c), complexExpand_coeFn c,
    MeasureTheory.Lp.coeFn_const (p := 2) (cubeMeasure d)
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ (c k0 0).re))] with x hr hce hconst
  rw [complexExpandReal, hr, hce, constSpatialL2_def, hconst]
  ext i; fin_cases i
  rw [reVecCLM_apply]
  change (∑ k : FourierModeIdx d 1, c k 0 * complexMode k.val x).re = (c k0 0).re
  rw [huniv, Finset.sum_singleton]
  simp [k0, complexMode_zero]

end Papers.arxiv_2405_15992
end

