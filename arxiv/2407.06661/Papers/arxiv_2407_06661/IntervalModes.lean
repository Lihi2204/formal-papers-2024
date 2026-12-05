module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaïs Ammari, Eric Bonnetier, Alessandro
   Duca, "Networks of sign-changing metamaterials: existence and spectral properties",
   arXiv:2407.06661 (v1), https://arxiv.org/abs/2407.06661. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2407_06661.IntervalLifts

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Fourier.SineSeries

/-!
# Complete Orthonormal Trigonometric Bases and Loop Parity Completeness

This module constructs the complete orthonormal trigonometric Hilbert bases of `EdgeL2 L`
(`L²(0, L)`, `0 < L`) corresponding to Dirichlet--Dirichlet integer sine modes,
Dirichlet--Neumann half-integer sine modes, and Neumann--Dirichlet half-integer cosine modes,
together with parity-split loop completeness on `(0, L)` around `L / 2` for Sections 5--7 of
Ammari--Bonnetier--Duca (`arXiv:2407.06661v1`).

## Main declarations

* Trigonometric Hilbert bases on `EdgeL2 L`:
  `Papers.arxiv_2407_06661.intervalSineHilbertBasis`,
  `Papers.arxiv_2407_06661.intervalHalfSineHilbertBasis`, and
  `Papers.arxiv_2407_06661.intervalHalfCosineHilbertBasis`.
* Loop parity completeness around `L / 2`:
  `Papers.arxiv_2407_06661.ae_eq_zero_of_odd_around_half_and_ortho_even_sin` and
  `Papers.arxiv_2407_06661.ae_eq_zero_of_even_around_half_and_ortho_odd_sin`.

## Source correspondence

* Section 5, Section 6, and Section 7.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_06661

open MeasureTheory Set Filter TopologicalSpace
open scoped RealInnerProductSpace ComplexConjugate

private lemma inner_toLp_Ioo {L : ℝ} (hL : 0 < L) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 L)))
    (hg : MemLp g 2 (volume.restrict (Ioo 0 L))) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ x in (0 : ℝ)..L, f x * g x := by
  rw [L2.inner_def, intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  rw [hfx, hgx, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma integrableOn_Ioc_of_memLp {a b : ℝ} {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioc a b))) :
    IntegrableOn g (Ioc a b) := by
  let _ : IsFiniteMeasure (volume.restrict (Ioc a b)) := isFiniteMeasure_restrict.2 (by simp)
  exact hg.integrable one_le_two

private lemma intervalIntegral_cos_int_mul_pi_div {L : ℝ} (hL : 0 < L) (m : ℤ) :
    ∫ x in (0 : ℝ)..L, Real.cos ((m : ℝ) * Real.pi * x / L) = if m = 0 then L else 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · simp only [hm, ↓reduceIte]
    set ω : ℝ := (m : ℝ) * Real.pi / L
    have hω : ω ≠ 0 := div_ne_zero (mul_ne_zero (Int.cast_ne_zero.2 hm) Real.pi_ne_zero) hL.ne'
    have hfun : (fun x : ℝ ↦ Real.cos ((m : ℝ) * Real.pi * x / L)) = fun x ↦ Real.cos (ω * x) := by
      ext x; congr 1; simp only [ω]; ring
    rw [hfun, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ Real.sin (ω * t) / ω)
      (fun x _ ↦ by
        have hd : HasDerivAt (fun t ↦ ω * t) (ω * 1) x := (hasDerivAt_id' x).const_mul ω
        exact ((hd.sin).div_const ω).congr_deriv (by field_simp [hω]))
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.cos (ω * x)).intervalIntegrable 0 L)]
    have hωL : ω * L = (m : ℝ) * Real.pi := by simp only [ω]; field_simp [hL.ne']
    rw [mul_zero, Real.sin_zero, zero_div, sub_zero, hωL, Real.sin_int_mul_pi, zero_div]

private lemma orthonormal_trig_of_prod {L : ℝ} (hL : 0 < L) (f : ℕ → ℝ → ℝ)
    (hf : ∀ k, Continuous (f k))
    (hortho : ∀ j k, ∫ x in (0 : ℝ)..L, (f j x * f k x -
      (1 / L) * Real.cos ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * x / L)) = 0) :
    Orthonormal ℝ (fun k ↦ (memLp_Ioo_of_continuous hL (hf k)).toLp (f k)) := by
  rw [orthonormal_iff_ite]; intro j k; rw [inner_toLp_Ioo hL]
  have hsplit : (fun x ↦ f j x * f k x) = fun x ↦
      (1 / L) * Real.cos ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * x / L) +
        (f j x * f k x -
          (1 / L) * Real.cos ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * x / L)) := by
    ext x; ring
  have hint1 : IntervalIntegrable
      (fun x ↦ (1 / L) * Real.cos ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * x / L))
      volume 0 L := (by fun_prop : Continuous _).intervalIntegrable 0 L
  have hint2 : IntervalIntegrable
      (fun x ↦ f j x * f k x -
        (1 / L) * Real.cos ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * x / L))
      volume 0 L := (((hf j).mul (hf k)).sub (by fun_prop : Continuous _)).intervalIntegrable 0 L
  rw [hsplit, intervalIntegral.integral_add hint1 hint2, hortho j k, add_zero,
    intervalIntegral.integral_const_mul, intervalIntegral_cos_int_mul_pi_div hL]
  have hsub : ((j : ℤ) - (k : ℤ) = 0) ↔ j = k := by omega
  simp only [hsub]; split_ifs <;> simp [hL.ne']

private lemma span_trig_orthogonal_eq_bot {L : ℝ} (hL : 0 < L)
    (b : ℕ → EdgeL2 L) (w : ℕ → ℝ → ℝ)
    (hb : ∀ k, ⇑(b k) =ᵐ[volume.restrict (Ioo 0 L)] fun x ↦ Real.sqrt (2 / L) * w k x)
    (hzero : ∀ f : EdgeL2 L,
      (∀ k, ∫ x in (0 : ℝ)..L, (f : ℝ → ℝ) x * w k x = 0) → f = 0) :
    (Submodule.span ℝ (Set.range b))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro f hf
  refine hzero f fun k ↦ ?_
  have h0 : ⟪b k, f⟫ = 0 := hf _ (Submodule.subset_span ⟨k, rfl⟩)
  rw [L2.inner_def] at h0
  have h1 : ∫ x in (0 : ℝ)..L, Real.sqrt (2 / L) * ((f : ℝ → ℝ) x * w k x) = 0 := by
    rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
    refine (integral_congr_ae ?_).trans h0
    filter_upwards [hb k] with x hx
    rw [RCLike.inner_apply, conj_trivial, hx]; ring
  rw [intervalIntegral.integral_const_mul] at h1
  exact (mul_eq_zero.1 h1).resolve_left (Real.sqrt_pos.2 (by positivity)).ne'

/-- The `k`-th `L²(0, L)`-normalized Dirichlet sine mode
`x ↦ √(2 / L) sin(((k + 1) π x) / L)`. -/
@[expose] def intervalSineFun (L : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 / L) * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * x / L)

@[simp, grind =] theorem intervalSineFun_apply (L : ℝ) (k : ℕ) (x : ℝ) :
    intervalSineFun L k x =
      Real.sqrt (2 / L) * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * x / L) := rfl

private lemma continuous_intervalSineFun (L : ℝ) (k : ℕ) : Continuous (intervalSineFun L k) := by
  unfold intervalSineFun; fun_prop

/-- The `k`-th normalized Dirichlet sine mode as a vector in `EdgeL2 L`. -/
def intervalSineL2 {L : ℝ} (hL : 0 < L) (k : ℕ) : EdgeL2 L :=
  (memLp_Ioo_of_continuous hL (continuous_intervalSineFun L k)).toLp (intervalSineFun L k)

theorem coeFn_intervalSineL2 {L : ℝ} (hL : 0 < L) (k : ℕ) :
    ⇑(intervalSineL2 hL k) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ Real.sqrt (2 / L) * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * x / L) :=
  (memLp_Ioo_of_continuous hL (continuous_intervalSineFun L k)).coeFn_toLp

private lemma orthonormal_intervalSineL2 {L : ℝ} (hL : 0 < L) :
    Orthonormal ℝ (intervalSineL2 hL) := by
  have hsq : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L := Real.mul_self_sqrt (by positivity)
  refine orthonormal_trig_of_prod hL (intervalSineFun L) (continuous_intervalSineFun L) fun j k ↦ ?_
  have hrem : ∀ x : ℝ, intervalSineFun L j x * intervalSineFun L k x -
      (1 / L) * Real.cos ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * x / L) =
      -((1 / L) * Real.cos ((((j : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ) * Real.pi * x / L)) := fun x ↦ by
    rw [intervalSineFun_apply, intervalSineFun_apply,
      show (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * x / L =
        (((j + 1 : ℕ) : ℝ) * Real.pi * x / L) - (((k + 1 : ℕ) : ℝ) * Real.pi * x / L) by
          push_cast; ring,
      show (((j : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ) * Real.pi * x / L =
        (((j + 1 : ℕ) : ℝ) * Real.pi * x / L) + (((k + 1 : ℕ) : ℝ) * Real.pi * x / L) by
          push_cast; ring, Real.cos_sub, Real.cos_add]
    linear_combination (Real.sin (((j + 1 : ℕ) : ℝ) * Real.pi * x / L) *
      Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * x / L)) * hsq
  simp_rw [hrem]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
    intervalIntegral_cos_int_mul_pi_div hL]
  simp [show (j : ℤ) + (k : ℤ) + 2 ≠ 0 by omega]

private lemma orthogonal_span_intervalSineL2_eq_bot {L : ℝ} (hL : 0 < L) :
    (Submodule.span ℝ (Set.range (intervalSineL2 hL)))ᗮ = ⊥ :=
  span_trig_orthogonal_eq_bot hL (intervalSineL2 hL)
    (fun k x ↦ Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * x / L)) (coeFn_intervalSineL2 hL)
    fun f horth ↦ by
      have hmem : MemLp (f : ℝ → ℝ) 2 (volume.restrict (Ioc 0 L)) := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact Lp.memLp f
      have hall : ∀ m : ℕ, 0 < m →
          ∫ x in (0 : ℝ)..L,
            (f : ℝ → ℝ) x * Real.sin ((m : ℝ) * Real.pi * (x - 0) / (L - 0)) = 0 := by
        intro m hm; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
        simpa only [sub_zero] using horth k
      have hae := TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero
        (integrableOn_Ioc_of_memLp hmem) hall
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hae
      exact Lp.ext (hae.trans (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 L))).symm)

/-- Complete orthonormal Dirichlet--Dirichlet sine Hilbert basis of `EdgeL2 L` (`0 < L`). -/
def intervalSineHilbertBasis {L : ℝ} (hL : 0 < L) : HilbertBasis ℕ ℝ (EdgeL2 L) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_intervalSineL2 hL)
    (orthogonal_span_intervalSineL2_eq_bot hL)

@[simp, grind =] theorem intervalSineHilbertBasis_apply {L : ℝ} (hL : 0 < L) (k : ℕ) :
    intervalSineHilbertBasis hL k = intervalSineL2 hL k :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (orthonormal_intervalSineL2 hL)
    (orthogonal_span_intervalSineL2_eq_bot hL)) k

/-- Almost-everywhere representative of `intervalSineHilbertBasis`. -/
theorem coeFn_intervalSineHilbertBasis {L : ℝ} (hL : 0 < L) (k : ℕ) :
    ⇑(intervalSineHilbertBasis hL k) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ Real.sqrt (2 / L) * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * x / L) := by
  rw [intervalSineHilbertBasis_apply]; exact coeFn_intervalSineL2 hL k

/-- Coordinate integral formula for `intervalSineHilbertBasis`. -/
theorem intervalSineHilbertBasis_repr_apply {L : ℝ} (hL : 0 < L) (f : EdgeL2 L) (k : ℕ) :
    (intervalSineHilbertBasis hL).repr f k =
      ∫ x in Ioo 0 L, Real.sqrt (2 / L) * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * x / L) *
        f x := by
  rw [HilbertBasis.repr_apply_apply, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_intervalSineHilbertBasis hL k] with x hx
  rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]

/-- The `k`-th `L²(0, L)`-normalized Dirichlet--Neumann half-integer sine mode
`x ↦ √(2 / L) sin(((2 k + 1) π x) / (2 L))`. -/
@[expose] def intervalHalfSineFun (L : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 / L) * Real.sin (((2 * k + 1 : ℕ) : ℝ) * Real.pi * x / (2 * L))

@[simp, grind =] theorem intervalHalfSineFun_apply (L : ℝ) (k : ℕ) (x : ℝ) :
    intervalHalfSineFun L k x =
      Real.sqrt (2 / L) * Real.sin (((2 * k + 1 : ℕ) : ℝ) * Real.pi * x / (2 * L)) := rfl

private lemma continuous_intervalHalfSineFun (L : ℝ) (k : ℕ) :
    Continuous (intervalHalfSineFun L k) := by
  unfold intervalHalfSineFun; fun_prop

/-- The `k`-th normalized Dirichlet--Neumann half-integer sine mode in `EdgeL2 L`. -/
def intervalHalfSineL2 {L : ℝ} (hL : 0 < L) (k : ℕ) : EdgeL2 L :=
  (memLp_Ioo_of_continuous hL (continuous_intervalHalfSineFun L k)).toLp (intervalHalfSineFun L k)

theorem coeFn_intervalHalfSineL2 {L : ℝ} (hL : 0 < L) (k : ℕ) :
    ⇑(intervalHalfSineL2 hL k) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ Real.sqrt (2 / L) * Real.sin (((2 * k + 1 : ℕ) : ℝ) * Real.pi * x / (2 * L)) :=
  (memLp_Ioo_of_continuous hL (continuous_intervalHalfSineFun L k)).coeFn_toLp

private lemma orthonormal_intervalHalfSineL2 {L : ℝ} (hL : 0 < L) :
    Orthonormal ℝ (intervalHalfSineL2 hL) := by
  have hsq : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L := Real.mul_self_sqrt (by positivity)
  have hrem : ∀ (jn kn : ℕ) (x : ℝ),
      intervalHalfSineFun L jn x * intervalHalfSineFun L kn x -
        (1 / L) * Real.cos ((((jn : ℤ) - (kn : ℤ) : ℤ) : ℝ) * Real.pi * x / L) =
      -((1 / L) * Real.cos ((((jn : ℤ) + (kn : ℤ) + 1 : ℤ) : ℝ) * Real.pi * x / L)) :=
    fun jn kn x ↦ by
      rw [intervalHalfSineFun_apply, intervalHalfSineFun_apply,
        show (((jn : ℤ) - (kn : ℤ) : ℤ) : ℝ) * Real.pi * x / L =
          (((2 * jn + 1 : ℕ) : ℝ) * Real.pi * x / (2 * L)) -
            (((2 * kn + 1 : ℕ) : ℝ) * Real.pi * x / (2 * L)) by push_cast; ring,
        show (((jn : ℤ) + (kn : ℤ) + 1 : ℤ) : ℝ) * Real.pi * x / L =
          (((2 * jn + 1 : ℕ) : ℝ) * Real.pi * x / (2 * L)) +
            (((2 * kn + 1 : ℕ) : ℝ) * Real.pi * x / (2 * L)) by push_cast; ring,
        Real.cos_sub, Real.cos_add]
      linear_combination (Real.sin (((2 * jn + 1 : ℕ) : ℝ) * Real.pi * x / (2 * L)) *
        Real.sin (((2 * kn + 1 : ℕ) : ℝ) * Real.pi * x / (2 * L))) * hsq
  refine orthonormal_trig_of_prod hL (intervalHalfSineFun L) (continuous_intervalHalfSineFun L)
    fun j k ↦ ?_
  simp_rw [hrem j k]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
    intervalIntegral_cos_int_mul_pi_div hL]
  have hne : (j : ℤ) + (k : ℤ) + 1 ≠ 0 := by omega
  simp [hne]

private lemma sin_nat_mul_pi_sub (m : ℕ) (θ : ℝ) :
    Real.sin ((m : ℝ) * Real.pi - θ) = -((-1 : ℝ) ^ m) * Real.sin θ := by
  rw [Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]; ring

private lemma ae_eq_zero_of_forall_integral_mul_halfSine_eq_zero {L : ℝ} (hL : 0 < L)
    {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Ioo 0 L)))
    (horth : ∀ k : ℕ,
      ∫ x in (0 : ℝ)..L, g x * Real.sin (((2 * k + 1 : ℕ) : ℝ) * Real.pi * x / (2 * L)) = 0) :
    g =ᵐ[volume.restrict (Ioo 0 L)] 0 := by
  classical
  let G : ℝ → ℝ := (Iic L).piecewise g (fun x ↦ g (2 * L - x))
  have hg_oc : MemLp g 2 (volume.restrict (Ioc 0 L)) := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hG_mem : MemLp G 2 (volume.restrict (Ioc 0 (2 * L))) := by
    have hset1 : Iic L ∩ Ioc 0 (2 * L) = Ioc 0 L := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      exact ⟨fun hx ↦ ⟨hx.2.1, hx.1⟩, fun hx ↦ ⟨hx.2, hx.1, by linarith [hx.2]⟩⟩
    have hset2 : (Iic L)ᶜ ∩ Ioc 0 (2 * L) = Ioc L (2 * L) := by
      ext x; simp only [mem_inter_iff, mem_compl_iff, mem_Iic, not_le, mem_Ioc]
      exact ⟨fun hx ↦ ⟨hx.1, hx.2.2⟩, fun hx ↦ ⟨hx.1, by linarith [hx.1], hx.2⟩⟩
    refine MemLp.piecewise measurableSet_Iic.nullMeasurableSet ?_ ?_
    · rw [Measure.restrict_restrict measurableSet_Iic, hset1]; exact hg_oc
    · rw [Measure.restrict_restrict measurableSet_Iic.compl, hset2]
      have hmp : MeasurePreserving (fun x ↦ 2 * L - x) (volume.restrict (Ioc L (2 * L)))
          (volume.restrict (Ico 0 L)) := by
        have h := ((volume : Measure ℝ).measurePreserving_sub_left (2 * L)).restrict_preimage
          (measurableSet_Ico (a := 0) (b := L))
        rwa [preimage_const_sub_Ico, sub_zero, show 2 * L - L = L by ring] at h
      have hg_co : MemLp g 2 (volume.restrict (Ico 0 L)) := by
        rwa [Measure.restrict_congr_set Ioo_ae_eq_Ico] at hg
      exact hg_co.comp_measurePreserving hmp
  have hgi : IntervalIntegrable g volume 0 L := by
    have hfin : IsFiniteMeasure (volume.restrict (Ioo 0 L)) := isFiniteMeasure_restrict.2 (by simp)
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).2 (hg.integrable one_le_two)
  have hG_orth : ∀ m : ℕ, 0 < m →
      ∫ x in (0 : ℝ)..(2 * L),
        G x * Real.sin ((m : ℝ) * Real.pi * (x - 0) / (2 * L - 0)) = 0 := by
    intro m _; simp only [sub_zero]
    set F : ℝ → ℝ := fun x ↦ Real.sin ((m : ℝ) * Real.pi * x / (2 * L))
    have hFc : Continuous F := by simp only [F]; fun_prop
    have hint1 : IntervalIntegrable (fun x ↦ g x * F x) volume 0 L :=
      hgi.mul_continuousOn hFc.continuousOn
    have hint2 : IntervalIntegrable (fun y ↦ g y * F (2 * L - y)) volume 0 L :=
      hgi.mul_continuousOn (hFc.comp (continuous_const.sub continuous_id)).continuousOn
    have hgi' : IntervalIntegrable (fun x ↦ g (2 * L - x)) volume L (2 * L) := by
      simpa [show 2 * L - L = L by ring, sub_self] using (hgi.comp_sub_left (2 * L)).symm
    have hintL : IntervalIntegrable (fun x ↦ G x * F x) volume 0 L := by
      refine hint1.congr_ae ?_; rw [uIoc_of_le hL.le]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hmem : x ∈ Iic L := hx.2; simp [G, Set.piecewise_eq_of_mem _ _ _ hmem]
    have hintR : IntervalIntegrable (fun x ↦ G x * F x) volume L (2 * L) := by
      refine (hgi'.mul_continuousOn hFc.continuousOn).congr_ae ?_; rw [uIoc_of_le (by linarith)]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hx_not : x ∉ Iic L := not_le.2 hx.1; simp [G, Set.piecewise_eq_of_notMem _ _ _ hx_not]
    have hleft : ∫ x in (0 : ℝ)..L, G x * F x = ∫ y in (0 : ℝ)..L, g y * F y := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx ↦ ?_)
      rw [uIoc_of_le hL.le] at hx
      have hmem : x ∈ Iic L := hx.2; simp [G, Set.piecewise_eq_of_mem _ _ _ hmem]
    have hright : ∫ x in L..(2 * L), G x * F x = ∫ y in (0 : ℝ)..L, g y * F (2 * L - y) := by
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun x ↦ g (2 * L - x) * F x) (a := 0) (b := L) (2 * L)
      simp only [sub_zero, show 2 * L - L = L by ring, sub_sub_cancel] at hsub; rw [hsub]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx ↦ ?_)
      rw [uIoc_of_le (by linarith)] at hx
      have hx_not : x ∉ Iic L := not_le.2 hx.1; simp [G, Set.piecewise_eq_of_notMem _ _ _ hx_not]
    rw [← intervalIntegral.integral_add_adjacent_intervals hintL hintR, hleft, hright,
      ← intervalIntegral.integral_add hint1 hint2]
    have hrefl : ∀ y : ℝ, F (2 * L - y) = -((-1 : ℝ) ^ m) * F y := fun y ↦ by
      simp only [F]
      have harg : (m : ℝ) * Real.pi * (2 * L - y) / (2 * L) =
          (m : ℝ) * Real.pi - (m : ℝ) * Real.pi * y / (2 * L) := by field_simp [hL.ne']
      rw [harg]; exact sin_nat_mul_pi_sub m _
    simp_rw [hrefl]
    rcases m.even_or_odd with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · simp [Even.neg_one_pow ⟨k, rfl⟩]
    · have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := Odd.neg_one_pow ⟨k, rfl⟩
      have htwo : (fun x : ℝ ↦ g x * F x + g x * (-(-1 : ℝ) * F x)) =
          fun x ↦ 2 * (g x * Real.sin (((2 * k + 1 : ℕ) : ℝ) * Real.pi * x / (2 * L))) := by
        ext x; simp only [F]; ring
      simp only [hpow]; rw [htwo, intervalIntegral.integral_const_mul, horth k, mul_zero]
  have hG_zero := ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Ioc_right (by linarith : L ≤ 2 * L))
    (TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero
      (integrableOn_Ioc_of_memLp hG_mem) hG_orth)
  have hg_oc_zero : g =ᵐ[volume.restrict (Ioc 0 L)] 0 := by
    filter_upwards [hG_zero, ae_restrict_mem measurableSet_Ioc] with x hx hmem
    have hmem' : x ∈ Iic L := hmem.2
    simpa [G, Set.piecewise_eq_of_mem _ _ _ hmem'] using hx
  rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hg_oc_zero

private lemma orthogonal_span_intervalHalfSineL2_eq_bot {L : ℝ} (hL : 0 < L) :
    (Submodule.span ℝ (Set.range (intervalHalfSineL2 hL)))ᗮ = ⊥ :=
  span_trig_orthogonal_eq_bot hL (intervalHalfSineL2 hL)
    (fun k x ↦ Real.sin (((2 * k + 1 : ℕ) : ℝ) * Real.pi * x / (2 * L)))
    (coeFn_intervalHalfSineL2 hL) fun f horth ↦
      Lp.ext ((ae_eq_zero_of_forall_integral_mul_halfSine_eq_zero hL (Lp.memLp f) horth).trans
        (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 L))).symm)

/-- Complete orthonormal Dirichlet--Neumann half-integer sine Hilbert basis of `EdgeL2 L`
(`0 < L`). -/
def intervalHalfSineHilbertBasis {L : ℝ} (hL : 0 < L) : HilbertBasis ℕ ℝ (EdgeL2 L) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_intervalHalfSineL2 hL)
    (orthogonal_span_intervalHalfSineL2_eq_bot hL)

@[simp, grind =] theorem intervalHalfSineHilbertBasis_apply {L : ℝ} (hL : 0 < L) (k : ℕ) :
    intervalHalfSineHilbertBasis hL k = intervalHalfSineL2 hL k :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (orthonormal_intervalHalfSineL2 hL)
    (orthogonal_span_intervalHalfSineL2_eq_bot hL)) k

/-- Almost-everywhere representative of `intervalHalfSineHilbertBasis`. -/
theorem coeFn_intervalHalfSineHilbertBasis {L : ℝ} (hL : 0 < L) (k : ℕ) :
    ⇑(intervalHalfSineHilbertBasis hL k) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ Real.sqrt (2 / L) * Real.sin (((2 * k + 1 : ℕ) : ℝ) * Real.pi * x / (2 * L)) := by
  rw [intervalHalfSineHilbertBasis_apply]; exact coeFn_intervalHalfSineL2 hL k

/-- Coordinate integral formula for `intervalHalfSineHilbertBasis`. -/
theorem intervalHalfSineHilbertBasis_repr_apply {L : ℝ} (hL : 0 < L) (f : EdgeL2 L) (k : ℕ) :
    (intervalHalfSineHilbertBasis hL).repr f k =
      ∫ x in Ioo 0 L,
        Real.sqrt (2 / L) * Real.sin (((2 * k + 1 : ℕ) : ℝ) * Real.pi * x / (2 * L)) * f x := by
  rw [HilbertBasis.repr_apply_apply, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_intervalHalfSineHilbertBasis hL k] with x hx
  rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]

/-- The `k`-th `L²(0, L)`-normalized Neumann--Dirichlet half-integer cosine mode
`x ↦ √(2 / L) cos(((2 k + 1) π x) / (2 L))`. -/
@[expose] def intervalHalfCosineFun (L : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 / L) * Real.cos (((2 * k + 1 : ℕ) : ℝ) * Real.pi * x / (2 * L))

@[simp, grind =] theorem intervalHalfCosineFun_apply (L : ℝ) (k : ℕ) (x : ℝ) :
    intervalHalfCosineFun L k x =
      Real.sqrt (2 / L) * Real.cos (((2 * k + 1 : ℕ) : ℝ) * Real.pi * x / (2 * L)) := rfl

private lemma continuous_intervalHalfCosineFun (L : ℝ) (k : ℕ) :
    Continuous (intervalHalfCosineFun L k) := by
  unfold intervalHalfCosineFun; fun_prop

/-- The `k`-th normalized Neumann--Dirichlet half-integer cosine mode in `EdgeL2 L`. -/
def intervalHalfCosineL2 {L : ℝ} (hL : 0 < L) (k : ℕ) : EdgeL2 L :=
  (memLp_Ioo_of_continuous hL (continuous_intervalHalfCosineFun L k)).toLp
    (intervalHalfCosineFun L k)

theorem coeFn_intervalHalfCosineL2 {L : ℝ} (hL : 0 < L) (k : ℕ) :
    ⇑(intervalHalfCosineL2 hL k) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ Real.sqrt (2 / L) * Real.cos (((2 * k + 1 : ℕ) : ℝ) * Real.pi * x / (2 * L)) :=
  (memLp_Ioo_of_continuous hL (continuous_intervalHalfCosineFun L k)).coeFn_toLp

private lemma orthonormal_intervalHalfCosineL2 {L : ℝ} (hL : 0 < L) :
    Orthonormal ℝ (intervalHalfCosineL2 hL) := by
  have hsq : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L := Real.mul_self_sqrt (by positivity)
  refine orthonormal_trig_of_prod hL (intervalHalfCosineFun L)
    (continuous_intervalHalfCosineFun L) fun j k ↦ ?_
  have hrem : ∀ x : ℝ, intervalHalfCosineFun L j x * intervalHalfCosineFun L k x -
      (1 / L) * Real.cos ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * x / L) =
      (1 / L) * Real.cos ((((j : ℤ) + (k : ℤ) + 1 : ℤ) : ℝ) * Real.pi * x / L) := fun x ↦ by
    rw [intervalHalfCosineFun_apply, intervalHalfCosineFun_apply,
      show (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * x / L =
        (((2 * j + 1 : ℕ) : ℝ) * Real.pi * x / (2 * L)) -
          (((2 * k + 1 : ℕ) : ℝ) * Real.pi * x / (2 * L)) by push_cast; ring,
      show (((j : ℤ) + (k : ℤ) + 1 : ℤ) : ℝ) * Real.pi * x / L =
        (((2 * j + 1 : ℕ) : ℝ) * Real.pi * x / (2 * L)) +
          (((2 * k + 1 : ℕ) : ℝ) * Real.pi * x / (2 * L)) by push_cast; ring,
      Real.cos_sub, Real.cos_add]
    linear_combination (Real.cos (((2 * j + 1 : ℕ) : ℝ) * Real.pi * x / (2 * L)) *
      Real.cos (((2 * k + 1 : ℕ) : ℝ) * Real.pi * x / (2 * L))) * hsq
  simp_rw [hrem]
  rw [intervalIntegral.integral_const_mul, intervalIntegral_cos_int_mul_pi_div hL]
  simp [show (j : ℤ) + (k : ℤ) + 1 ≠ 0 by omega]

private lemma orthogonal_span_intervalHalfCosineL2_eq_bot {L : ℝ} (hL : 0 < L) :
    (Submodule.span ℝ (Set.range (intervalHalfCosineL2 hL)))ᗮ = ⊥ :=
  span_trig_orthogonal_eq_bot hL (intervalHalfCosineL2 hL)
    (fun k x ↦ Real.cos (((2 * k + 1 : ℕ) : ℝ) * Real.pi * x / (2 * L)))
    (coeFn_intervalHalfCosineL2 hL) fun f hcos ↦ by
      have hmp : MeasurePreserving (fun y ↦ L - y) (volume.restrict (Ioo 0 L))
          (volume.restrict (Ioo 0 L)) := by
        have h := ((volume : Measure ℝ).measurePreserving_sub_left L).restrict_preimage
          (measurableSet_Ioo (a := 0) (b := L))
        rwa [preimage_const_sub_Ioo, sub_zero, sub_self] at h
      have hg_mem : MemLp (fun y ↦ (f : ℝ → ℝ) (L - y)) 2 (volume.restrict (Ioo 0 L)) :=
        (Lp.memLp f).comp_measurePreserving hmp
      have horth : ∀ k : ℕ,
          ∫ y in (0 : ℝ)..L,
            (f : ℝ → ℝ) (L - y) *
              Real.sin (((2 * k + 1 : ℕ) : ℝ) * Real.pi * y / (2 * L)) = 0 := by
        intro k
        have hsub := intervalIntegral.integral_comp_sub_left
          (fun y ↦ (f : ℝ → ℝ) y *
            Real.sin (((2 * k + 1 : ℕ) : ℝ) * Real.pi * (L - y) / (2 * L))) (a := 0) (b := L) L
        simp only [sub_self, sub_zero, sub_sub_cancel] at hsub; rw [hsub]
        have hfun : (fun x : ℝ ↦ (f : ℝ → ℝ) x *
              Real.sin (((2 * k + 1 : ℕ) : ℝ) * Real.pi * (L - x) / (2 * L))) =
            fun x ↦ (-1 : ℝ) ^ k *
              ((f : ℝ → ℝ) x * Real.cos (((2 * k + 1 : ℕ) : ℝ) * Real.pi * x / (2 * L))) := by
          ext x
          rw [show ((2 * k + 1 : ℕ) : ℝ) * Real.pi * (L - x) / (2 * L) =
            (k : ℝ) * Real.pi + (Real.pi / 2 - ((2 * k + 1 : ℕ) : ℝ) * Real.pi * x / (2 * L)) by
              push_cast; field_simp [hL.ne']; ring,
            Real.sin_add, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, Real.sin_pi_div_two_sub]
          ring
        rw [hfun, intervalIntegral.integral_const_mul, hcos k, mul_zero]
      have hg_zero := ae_eq_zero_of_forall_integral_mul_halfSine_eq_zero hL hg_mem horth
      have hf_zero : (f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)] 0 := by
        filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp hg_zero] with x hx
        simpa [Function.comp_apply, sub_sub_cancel] using hx
      exact Lp.ext (hf_zero.trans (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 L))).symm)

/-- Complete orthonormal Neumann--Dirichlet half-integer cosine Hilbert basis of `EdgeL2 L`
(`0 < L`). -/
def intervalHalfCosineHilbertBasis {L : ℝ} (hL : 0 < L) : HilbertBasis ℕ ℝ (EdgeL2 L) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_intervalHalfCosineL2 hL)
    (orthogonal_span_intervalHalfCosineL2_eq_bot hL)

@[simp, grind =] theorem intervalHalfCosineHilbertBasis_apply {L : ℝ} (hL : 0 < L) (k : ℕ) :
    intervalHalfCosineHilbertBasis hL k = intervalHalfCosineL2 hL k :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (orthonormal_intervalHalfCosineL2 hL)
    (orthogonal_span_intervalHalfCosineL2_eq_bot hL)) k

/-- Almost-everywhere representative of `intervalHalfCosineHilbertBasis`. -/
theorem coeFn_intervalHalfCosineHilbertBasis {L : ℝ} (hL : 0 < L) (k : ℕ) :
    ⇑(intervalHalfCosineHilbertBasis hL k) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ Real.sqrt (2 / L) * Real.cos (((2 * k + 1 : ℕ) : ℝ) * Real.pi * x / (2 * L)) := by
  rw [intervalHalfCosineHilbertBasis_apply]; exact coeFn_intervalHalfCosineL2 hL k

private lemma ae_eq_zero_of_parity_around_half {L : ℝ} {u : EdgeL2 L}
    (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hpar : ∀ᵐ x ∂volume.restrict (Ioo 0 L), u (L - x) = s * u x)
    (hzero : ∀ m : ℕ, 0 < m → (-1 : ℝ) ^ m = -s →
      ∫ x in Ioo 0 L, u x * Real.sin ((m : ℝ) * Real.pi * x / L) = 0) :
    u = 0 := by
  by_cases hL : 0 < L
  · have hmem : MemLp (u : ℝ → ℝ) 2 (volume.restrict (Ioc 0 L)) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact Lp.memLp u
    have hall : ∀ m : ℕ, 0 < m →
        ∫ x in (0 : ℝ)..L,
          (u : ℝ → ℝ) x * Real.sin ((m : ℝ) * Real.pi * (x - 0) / (L - 0)) = 0 := by
      intro m hm; simp only [sub_zero]
      by_cases hpow : (-1 : ℝ) ^ m = -s
      · rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
        exact hzero m hm hpow
      · have hpos_pow : (-1 : ℝ) ^ m = s := by
          rcases m.even_or_odd with he | ho <;> rcases hs with rfl | rfl
          · exact Even.neg_one_pow he
          · exfalso; apply hpow; rw [Even.neg_one_pow he]; norm_num
          · exfalso; apply hpow; rw [Odd.neg_one_pow ho]
          · exact Odd.neg_one_pow ho
        set I := ∫ x in (0 : ℝ)..L, (u : ℝ → ℝ) x * Real.sin ((m : ℝ) * Real.pi * x / L)
        have hsub := intervalIntegral.integral_comp_sub_left
          (fun x ↦ (u : ℝ → ℝ) x * Real.sin ((m : ℝ) * Real.pi * x / L)) (a := 0) (b := L) L
        simp only [sub_self, sub_zero] at hsub
        have hneg : I = -I := by
          calc I
              = ∫ y in (0 : ℝ)..L, (u : ℝ → ℝ) (L - y) *
                  Real.sin ((m : ℝ) * Real.pi * (L - y) / L) := hsub.symm
            _ = ∫ y in Ioo 0 L, (u : ℝ → ℝ) (L - y) *
                  Real.sin ((m : ℝ) * Real.pi * (L - y) / L) := by
                rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
            _ = ∫ y in Ioo 0 L, -((u : ℝ → ℝ) y * Real.sin ((m : ℝ) * Real.pi * y / L)) := by
                refine integral_congr_ae ?_
                filter_upwards [hpar] with y hy
                have harg : (m : ℝ) * Real.pi * (L - y) / L =
                    (m : ℝ) * Real.pi - (m : ℝ) * Real.pi * y / L := by field_simp [hL.ne']
                have hsin : Real.sin ((m : ℝ) * Real.pi * (L - y) / L) =
                    -((-1 : ℝ) ^ m) * Real.sin ((m : ℝ) * Real.pi * y / L) := by
                  rw [harg, sin_nat_mul_pi_sub m]
                rw [hy, hsin, hpos_pow]
                rcases hs with rfl | rfl <;> ring
            _ = -I := by
                rw [integral_neg, ← integral_Ioc_eq_integral_Ioo,
                  ← intervalIntegral.integral_of_le hL.le]
        linarith
    have hae := TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero
      (integrableOn_Ioc_of_memLp hmem) hall
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hae
    exact Lp.ext (hae.trans (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 L))).symm)
  · have hempty : Ioo 0 L = ∅ := Ioo_eq_empty hL
    apply Lp.ext; simp [hempty, EventuallyEq]

/-- Antisymmetric loop completeness on `(0, L)`: an `EdgeL2 L` function `u` satisfying
`u (L - x) = -u x` almost everywhere on `(0, L)` that is orthogonal to every even sine mode
`x ↦ sin(2 (k + 1) π x / L)` (`k : ℕ`) vanishes in `EdgeL2 L`. -/
theorem ae_eq_zero_of_odd_around_half_and_ortho_even_sin {L : ℝ} {u : EdgeL2 L}
    (hodd : ∀ᵐ x ∂volume.restrict (Ioo 0 L), u (L - x) = -u x)
    (horth : ∀ k : ℕ,
      ∫ x in Ioo 0 L, u x * Real.sin (2 * ((k + 1 : ℕ) : ℝ) * Real.pi * x / L) = 0) :
    u = 0 :=
  ae_eq_zero_of_parity_around_half (-1) (Or.inr rfl)
    (hodd.mono fun _ hx ↦ by linarith) fun m hm hpow ↦ by
      have hm_even : Even m := by
        rcases m.even_or_odd with he | ho
        · exact he
        · exfalso; rw [Odd.neg_one_pow ho] at hpow; norm_num at hpow
      obtain ⟨n, rfl⟩ := hm_even
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      simpa only [show ((k + 1 + (k + 1) : ℕ) : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) by
        push_cast; ring] using horth k

/-- Symmetric loop completeness on `(0, L)`: an `EdgeL2 L` function `u` satisfying
`u (L - x) = u x` almost everywhere on `(0, L)` that is orthogonal to every odd sine mode
`x ↦ sin((2 k + 1) π x / L)` (`k : ℕ`) vanishes in `EdgeL2 L`. -/
theorem ae_eq_zero_of_even_around_half_and_ortho_odd_sin {L : ℝ} {u : EdgeL2 L}
    (heven : ∀ᵐ x ∂volume.restrict (Ioo 0 L), u (L - x) = u x)
    (horth : ∀ k : ℕ,
      ∫ x in Ioo 0 L, u x * Real.sin (((2 * k + 1 : ℕ) : ℝ) * Real.pi * x / L) = 0) :
    u = 0 :=
  ae_eq_zero_of_parity_around_half 1 (Or.inl rfl)
    (heven.mono fun _ hx ↦ by linarith) fun m _ hpow ↦ by
      have hm_odd : Odd m := by
        rcases m.even_or_odd with he | ho
        · exfalso; rw [Even.neg_one_pow he] at hpow; norm_num at hpow
        · exact ho
      obtain ⟨k, rfl⟩ := hm_odd
      exact horth k

end Papers.arxiv_2407_06661
