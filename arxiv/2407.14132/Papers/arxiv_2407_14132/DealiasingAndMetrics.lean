module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rik Hoekstra, Daan Crommelin, Wouter
   Edeling, "Reduced Data-Driven Turbulence Closure for Capturing Long-Term Statistics",
   arXiv:2407.14132, https://arxiv.org/abs/2407.14132, DOI:
   https://doi.org/10.1016/j.compfluid.2024.106469. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14132.SpectralDiscretization
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import PaperLib.Statistics.Dependence.Correlation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Module

/-!
# Pseudospectral 3/2 Dealiasing, Classical RK4 Time Stepping, and Statistical Metrics

Formalization of the pseudospectral 3/2 dealiasing rule (Appendix B), classical fourth-order
Runge-Kutta time integration (Section 2.1), $90^\circ$ grid rotations for data augmentation
(Section 5.2.1), empirical Kolmogorov-Smirnov distance (Section 5.1.2), and sample Pearson
correlation (Sections 3.2 and 5.2) for reduced data-driven turbulence closures, verified under
standard Lean axioms.
-/

public section

open scoped BigOperators ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2407_14132

/-! ### 1. Pseudospectral 3/2 Dealiasing Rule (Appendix B) -/
section PseudospectralDealiasing

/-- Pointwise physical-space multiplication of two discrete 2D grid fields. -/
def GridField2D.mul {N : ℕ} (f g : GridField2D N) : GridField2D N :=
  ⟨fun x ↦ f.val x * g.val x⟩

/-- Definitional unfolding of `GridField2D.mul`. -/
theorem GridField2D.mul_def {N : ℕ} (f g : GridField2D N) :
    f.mul g = ⟨fun x ↦ f.val x * g.val x⟩ := by rfl

/-- Pointwise evaluation of `GridField2D.mul`. -/
@[simp] theorem GridField2D.mul_val {N : ℕ} (f g : GridField2D N) (x : ZMod N × ZMod N) :
    (f.mul g).val x = f.val x * g.val x := by rfl

/-- Commutativity of physical-space pointwise multiplication on `GridField2D`. -/
theorem GridField2D.mul_comm {N : ℕ} (f g : GridField2D N) : f.mul g = g.mul f := by
  ext x; exact _root_.mul_comm (f.val x) (g.val x)

/-- Associativity of physical-space pointwise multiplication on `GridField2D`. -/
theorem GridField2D.mul_assoc {N : ℕ} (f g h : GridField2D N) :
    (f.mul g).mul h = f.mul (g.mul h) := by
  ext x; exact _root_.mul_assoc (f.val x) (g.val x) (h.val x)

/-- Left distributivity of physical-space pointwise multiplication on `GridField2D`. -/
theorem GridField2D.mul_add {N : ℕ} (f g h : GridField2D N) :
    f.mul (g + h) = f.mul g + f.mul h := by
  ext x; exact _root_.mul_add (f.val x) (g.val x) (h.val x)

/-- Right distributivity of physical-space pointwise multiplication on `GridField2D`. -/
theorem GridField2D.add_mul {N : ℕ} (f g h : GridField2D N) :
    (f + g).mul h = f.mul h + g.mul h := by
  ext x; exact _root_.add_mul (f.val x) (g.val x) (h.val x)

/-- Scalar compatibility of physical-space pointwise multiplication on `GridField2D`. -/
theorem GridField2D.smul_mul {N : ℕ} (c : ℝ) (f g : GridField2D N) :
    (c • f).mul g = c • (f.mul g) := by
  ext x; simp [_root_.mul_assoc]

/-- Casting a centered integer mode back to `ZMod N` recovers the original residue class. -/
theorem intCast_centeredMode (N : ℕ) [NeZero N] (k : ZMod N) : (centeredMode N k : ZMod N) = k := by
  rw [centeredMode_def]; split_ifs
  · rw [Int.cast_natCast, ZMod.natCast_zmod_val k]
  · simp

/-- On an odd grid `N % 2 = 1`, every centered mode has absolute value at most `N / 2`. -/
theorem natAbs_centeredMode_le {N : ℕ} (hodd : N % 2 = 1) (k : ZMod N) :
    (centeredMode N k).natAbs ≤ N / 2 := by
  have : NeZero N := ⟨by omega⟩
  rw [centeredMode_def]; have hlt := ZMod.val_lt k; split_ifs <;> omega

/-- Casting an integer `z` with `z.natAbs ≤ M / 2` to `ZMod M` (for odd `M`) is inverted by
`centeredMode M`. -/
theorem centeredMode_intCast {M : ℕ} (hoddM : M % 2 = 1) {z : ℤ} (hz : z.natAbs ≤ M / 2) :
    centeredMode M (z : ZMod M) = z := by
  rcases le_or_gt 0 z with hnonneg | hneg
  · have hcast : (z : ZMod M) = (z.toNat : ZMod M) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnonneg]
    rw [hcast, centeredMode_natCast (by omega), Int.toNat_of_nonneg hnonneg]
  · have hpos : 0 ≤ -z := by omega
    have hnat : (-z).natAbs ≤ M / 2 := by simpa using hz
    have hcast : ((-z : ℤ) : ZMod M) = ((-z).toNat : ZMod M) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hpos]
    have hneg_eq : (z : ZMod M) = -((-z).toNat : ZMod M) := by
      rw [← hcast, Int.cast_neg, neg_neg]
    rw [hneg_eq, centeredMode_neg_of_odd hoddM, centeredMode_natCast (by omega),
      Int.toNat_of_nonneg hpos, neg_neg]

private lemma char2D_neg_mul_char2D {M : ℕ} [NeZero M] (k a x : ZMod M × ZMod M) :
    char2D M k (-x) * char2D M a x = char2D M (k - a) (-x) := by
  rw [char2D_apply, char2D_apply, char2D_apply, ← AddChar.map_add_eq_mul]
  congr 1; simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub]; ring

/-- Discrete 2D convolution theorem for pointwise multiplication on `GridField2D M`. -/
theorem dft2D_mul {M : ℕ} [NeZero M] (u v : GridField2D M) (k : ZMod M × ZMod M) :
    (M : ℂ) ^ 2 * dft2D (u.mul v) k =
      ∑ a : ZMod M × ZMod M, dft2D u a * dft2D v (k - a) := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [dft2D_apply]
  have hterm : ∀ x : ZMod M × ZMod M,
      char2D M k (-x) * (((u.mul v).val x : ℝ) : ℂ) =
        ((M : ℂ) ^ 2)⁻¹ * ∑ a : ZMod M × ZMod M,
          dft2D u a * (char2D M (k - a) (-x) * (v.val x : ℂ)) := fun x ↦ by
    rw [GridField2D.mul_val, Complex.ofReal_mul, ← invDft2D_dft2D u x, invDft2D_eq_sum]
    have hring : char2D M k (-x) *
          ((((M : ℂ) ^ 2)⁻¹ * ∑ a : ZMod M × ZMod M, char2D M a x * dft2D u a) * (v.val x : ℂ)) =
        ((M : ℂ) ^ 2)⁻¹ * ∑ a : ZMod M × ZMod M,
          dft2D u a * ((char2D M k (-x) * char2D M a x) * (v.val x : ℂ)) := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hring]
    refine congrArg (fun z : ℂ ↦ ((M : ℂ) ^ 2)⁻¹ * z) (Finset.sum_congr rfl fun a _ ↦ ?_)
    rw [char2D_neg_mul_char2D]
  simp_rw [hterm]; rw [Finset.mul_sum (R := ℂ)]
  have hcancel : ∀ x : ZMod M × ZMod M,
      (M : ℂ) ^ 2 * (((M : ℂ) ^ 2)⁻¹ *
        ∑ a : ZMod M × ZMod M, dft2D u a * (char2D M (k - a) (-x) * (v.val x : ℂ))) =
      ∑ a : ZMod M × ZMod M, dft2D u a * (char2D M (k - a) (-x) * (v.val x : ℂ)) := fun _ ↦ by
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hM), one_mul]
  simp_rw [hcancel]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [dft2D_apply v (k - a), Finset.mul_sum]

private lemma dft2D_invDft2D_re {M : ℕ} [NeZero M] {F : ZMod M × ZMod M → ℂ}
    (hF : ∀ k, F (-k) = star (F k)) (k : ZMod M × ZMod M) :
    dft2D (⟨fun x ↦ (invDft2D F x).re⟩ : GridField2D M) k = F k := by
  rw [dft2D_apply]
  have heq : (∑ x : ZMod M × ZMod M, char2D M k (-x) * ((invDft2D F x).re : ℂ)) =
      AddChar.dft (invDft2D F) (char2DEquiv M k) := by
    rw [AddChar.dft_apply, char2DEquiv_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [show ((invDft2D F x).re : ℂ) = invDft2D F x from
      Complex.ext rfl (invDft2D_im_eq_zero hF x).symm, smul_eq_mul]
  rw [heq, dft_invDft2D]

private noncomputable def zeroPadSpectrum {N M : ℕ} [NeZero N] (f : GridField2D N)
    (k : ZMod M × ZMod M) : ℂ :=
  if max (centeredMode M k.1).natAbs (centeredMode M k.2).natAbs ≤ N / 2 then
    dft2D f ((centeredMode M k.1 : ZMod N), (centeredMode M k.2 : ZMod N))
  else 0

private lemma zeroPadSpectrum_conj {N M : ℕ} [NeZero N] (_hoddN : N % 2 = 1) (hoddM : M % 2 = 1)
    (f : GridField2D N) (k : ZMod M × ZMod M) :
    zeroPadSpectrum f (-k) = star (zeroPadSpectrum f k) := by
  simp only [zeroPadSpectrum, Prod.fst_neg, Prod.snd_neg, centeredMode_neg_of_odd hoddM,
    Int.natAbs_neg]
  split_ifs with h
  · have hcast : (((-centeredMode M k.1 : ℤ) : ZMod N), ((-centeredMode M k.2 : ℤ) : ZMod N)) =
        -((centeredMode M k.1 : ZMod N), (centeredMode M k.2 : ZMod N)) := by
      ext <;> simp
    rw [hcast, dft2D_real_neg]
  · simp

/-- Zero-padding embedding from an `N × N` grid to an `M × M` grid (`N ≤ M`, both odd) that
preserves Fourier modes in `[-N/2, N/2]^2` and sets higher modes to zero. -/
noncomputable def zeroPad2D {N M : ℕ} [NeZero N] [NeZero M]
    (hoddN : N % 2 = 1) (hoddM : M % 2 = 1) (_hNM : N ≤ M) :
    GridField2D N →ₗ[ℝ] GridField2D M where
  toFun f := ⟨fun x ↦ (invDft2D (zeroPadSpectrum (M := M) f) x).re⟩
  map_add' f g := by
    have _ := hoddN; have _ := hoddM
    ext x; simp only [add_val, invDft2D_eq_sum]
    have hsp : ∀ k : ZMod M × ZMod M,
        zeroPadSpectrum (M := M) (f + g) k =
          zeroPadSpectrum (M := M) f k + zeroPadSpectrum (M := M) g k :=
      fun k ↦ by simp only [zeroPadSpectrum, dft2D_add]; split_ifs <;> ring
    simp_rw [hsp, mul_add, Finset.sum_add_distrib]
    rw [mul_add, Complex.add_re]
  map_smul' c f := by
    ext x; simp only [RingHom.id_apply, smul_val, invDft2D_eq_sum]
    rw [← Complex.re_ofReal_mul]; congr 1
    have hsp : ∀ k : ZMod M × ZMod M,
        zeroPadSpectrum (M := M) (c • f) k = (c : ℂ) * zeroPadSpectrum (M := M) f k :=
      fun k ↦ by simp only [zeroPadSpectrum, dft2D_smul]; split_ifs <;> ring
    simp_rw [hsp, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Fourier coefficients of `zeroPad2D f` agree with `dft2D f` inside `[-N/2, N/2]^2` and
vanish outside. -/
@[simp] theorem dft2D_zeroPad2D {N M : ℕ} [NeZero N] [NeZero M]
    (hoddN : N % 2 = 1) (hoddM : M % 2 = 1) (hNM : N ≤ M)
    (f : GridField2D N) (k : ZMod M × ZMod M) :
    dft2D (zeroPad2D hoddN hoddM hNM f) k =
      if max (centeredMode M k.1).natAbs (centeredMode M k.2).natAbs ≤ N / 2 then
        dft2D f ((centeredMode M k.1 : ZMod N), (centeredMode M k.2 : ZMod N))
      else 0 :=
  dft2D_invDft2D_re (zeroPadSpectrum_conj (M := M) hoddN hoddM f) k

private noncomputable def truncSpectrum {N M : ℕ} [NeZero M] (u : GridField2D M)
    (j : ZMod N × ZMod N) : ℂ :=
  dft2D u ((centeredMode N j.1 : ZMod M), (centeredMode N j.2 : ZMod M))

private lemma truncSpectrum_conj {N M : ℕ} [NeZero M] (hoddN : N % 2 = 1)
    (u : GridField2D M) (j : ZMod N × ZMod N) :
    truncSpectrum u (-j) = star (truncSpectrum u j) := by
  simp only [truncSpectrum, Prod.fst_neg, Prod.snd_neg]
  have hcast : ((centeredMode N (-j.1) : ZMod M), (centeredMode N (-j.2) : ZMod M)) =
      -((centeredMode N j.1 : ZMod M), (centeredMode N j.2 : ZMod M)) := by
    ext <;> simp [centeredMode_neg_of_odd hoddN]
  rw [hcast, dft2D_real_neg]

/-- Spectral truncation operator projecting an `M × M` grid field onto the lowest `N × N`
Fourier modes (`N ≤ M`, both odd). -/
noncomputable def spectralTrunc2D {N M : ℕ} [NeZero N] [NeZero M]
    (hoddN : N % 2 = 1) (_hoddM : M % 2 = 1) (_hNM : N ≤ M) :
    GridField2D M →ₗ[ℝ] GridField2D N where
  toFun u := ⟨fun x ↦ (invDft2D (truncSpectrum (N := N) u) x).re⟩
  map_add' u v := by
    have _ := hoddN
    ext x; simp only [add_val, invDft2D_eq_sum]
    have hsp : ∀ j : ZMod N × ZMod N,
        truncSpectrum (N := N) (u + v) j =
          truncSpectrum (N := N) u j + truncSpectrum (N := N) v j :=
      fun _ ↦ dft2D_add u v _
    simp_rw [hsp, mul_add, Finset.sum_add_distrib]
    rw [mul_add, Complex.add_re]
  map_smul' c u := by
    ext x; simp only [RingHom.id_apply, smul_val, invDft2D_eq_sum]
    rw [← Complex.re_ofReal_mul]; congr 1
    have hsp : ∀ j : ZMod N × ZMod N,
        truncSpectrum (N := N) (c • u) j = (c : ℂ) * truncSpectrum (N := N) u j :=
      fun _ ↦ dft2D_smul c u _
    simp_rw [hsp, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Fourier coefficients of `spectralTrunc2D u` extract the `[-N/2, N/2]^2` modes of `u`. -/
@[simp] theorem dft2D_spectralTrunc2D {N M : ℕ} [NeZero N] [NeZero M]
    (hoddN : N % 2 = 1) (hoddM : M % 2 = 1) (hNM : N ≤ M)
    (u : GridField2D M) (j : ZMod N × ZMod N) :
    dft2D (spectralTrunc2D hoddN hoddM hNM u) j =
      dft2D u ((centeredMode N j.1 : ZMod M), (centeredMode N j.2 : ZMod M)) :=
  dft2D_invDft2D_re (truncSpectrum_conj (N := N) hoddN u) j

/-- `spectralTrunc2D` is a left inverse to `zeroPad2D`. -/
theorem spectralTrunc2D_zeroPad2D {N M : ℕ} [NeZero N] [NeZero M]
    (hoddN : N % 2 = 1) (hoddM : M % 2 = 1) (hNM : N ≤ M) (f : GridField2D N) :
    spectralTrunc2D hoddN hoddM hNM (zeroPad2D hoddN hoddM hNM f) = f := by
  apply dft2D_injective; funext j
  have h1 : (centeredMode N j.1).natAbs ≤ M / 2 :=
    (natAbs_centeredMode_le hoddN j.1).trans (Nat.div_le_div_right hNM)
  have h2 : (centeredMode N j.2).natAbs ≤ M / 2 :=
    (natAbs_centeredMode_le hoddN j.2).trans (Nat.div_le_div_right hNM)
  have hmax : max (centeredMode M (centeredMode N j.1 : ZMod M)).natAbs
      (centeredMode M (centeredMode N j.2 : ZMod M)).natAbs ≤ N / 2 := by
    rw [centeredMode_intCast hoddM h1, centeredMode_intCast hoddM h2]
    exact max_le (natAbs_centeredMode_le hoddN j.1) (natAbs_centeredMode_le hoddN j.2)
  rw [dft2D_spectralTrunc2D, dft2D_zeroPad2D, ite_eq_left_iff.mpr fun h ↦ absurd hmax h]
  congr 1; ext <;> simp [centeredMode_intCast hoddM h1, centeredMode_intCast hoddM h2,
    intCast_centeredMode]

/-- Zero-padding a truncated field equals applying the sharp spectral cutoff `sharpFilter M (N/2)`
on the `M × M` grid. -/
theorem zeroPad2D_spectralTrunc2D_eq_sharpFilter {N M : ℕ} [NeZero N] [NeZero M]
    (hoddN : N % 2 = 1) (hoddM : M % 2 = 1) (hNM : N ≤ M) (u : GridField2D M) :
    zeroPad2D hoddN hoddM hNM (spectralTrunc2D hoddN hoddM hNM u) =
      sharpFilter M (N / 2) hoddM u := by
  apply dft2D_injective; funext k
  rw [dft2D_zeroPad2D, sharpFilter_def, dft2D_spectralFilter, sharpMask_apply]
  split_ifs with h
  · rw [dft2D_spectralTrunc2D, Complex.ofReal_one, one_mul]; congr 1
    have h1 := (max_le_iff.mp h).1; have h2 := (max_le_iff.mp h).2
    ext <;> simp [centeredMode_intCast hoddN h1, centeredMode_intCast hoddN h2,
      intCast_centeredMode]
  · simp

/-- Squared $L^2$ norm scaling of `zeroPad2D` between `N × N` and `M × M` grids. -/
theorem norm_sq_zeroPad2D {N M : ℕ} [NeZero N] [NeZero M]
    (hoddN : N % 2 = 1) (hoddM : M % 2 = 1) (hNM : N ≤ M) (f : GridField2D N) :
    ‖zeroPad2D hoddN hoddM hNM f‖ ^ 2 = ((N : ℝ) / (M : ℝ)) ^ 4 * ‖f‖ ^ 2 := by
  let embed : (ZMod N × ZMod N) → (ZMod M × ZMod M) :=
    fun j ↦ ((centeredMode N j.1 : ZMod M), (centeredMode N j.2 : ZMod M))
  have hinj : Function.Injective embed := by
    intro j₁ j₂ heq
    have h1 : (centeredMode N j₁.1).natAbs ≤ M / 2 :=
      (natAbs_centeredMode_le hoddN j₁.1).trans (Nat.div_le_div_right hNM)
    have h2 : (centeredMode N j₂.1).natAbs ≤ M / 2 :=
      (natAbs_centeredMode_le hoddN j₂.1).trans (Nat.div_le_div_right hNM)
    have h3 : (centeredMode N j₁.2).natAbs ≤ M / 2 :=
      (natAbs_centeredMode_le hoddN j₁.2).trans (Nat.div_le_div_right hNM)
    have h4 : (centeredMode N j₂.2).natAbs ≤ M / 2 :=
      (natAbs_centeredMode_le hoddN j₂.2).trans (Nat.div_le_div_right hNM)
    have hc1 := congrArg (fun p : ZMod M × ZMod M ↦ centeredMode M p.1) heq
    have hc2 := congrArg (fun p : ZMod M × ZMod M ↦ centeredMode M p.2) heq
    simp only [embed, centeredMode_intCast hoddM h1, centeredMode_intCast hoddM h2,
      centeredMode_intCast hoddM h3, centeredMode_intCast hoddM h4] at hc1 hc2
    ext
    · rw [← intCast_centeredMode N j₁.1, ← intCast_centeredMode N j₂.1, hc1]
    · rw [← intCast_centeredMode N j₁.2, ← intCast_centeredMode N j₂.2, hc2]
  have hsum : ∑ k : ZMod M × ZMod M, ‖dft2D (zeroPad2D hoddN hoddM hNM f) k‖ ^ 2 =
      ∑ j : ZMod N × ZMod N, ‖dft2D f j‖ ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image embed)) (fun k _ hk ↦ by
      have hnot : ¬ max (centeredMode M k.1).natAbs (centeredMode M k.2).natAbs ≤ N / 2 := by
        intro hle; refine hk (Finset.mem_image.mpr ⟨((centeredMode M k.1 : ZMod N),
          (centeredMode M k.2 : ZMod N)), Finset.mem_univ _, ?_⟩)
        ext <;> simp [embed, centeredMode_intCast hoddN (max_le_iff.mp hle).1,
          centeredMode_intCast hoddN (max_le_iff.mp hle).2, intCast_centeredMode]
      rw [dft2D_zeroPad2D, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]; simp)]
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hback : spectralTrunc2D hoddN hoddM hNM (zeroPad2D hoddN hoddM hNM f) = f :=
      spectralTrunc2D_zeroPad2D hoddN hoddM hNM f
    have hmode := congrFun (congrArg dft2D hback) j
    rw [dft2D_spectralTrunc2D] at hmode
    dsimp only [embed]; rw [hmode]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [norm_sq_eq_dft2D, norm_sq_eq_dft2D, hsum]
  field_simp [hN, hM]

/-- **Numerical dissipation of spectral truncation (Appendix B)**: truncating an `M × M` field
to `N × N` (`N ≤ M`) and discarding extended wavenumbers dissipates discrete $L^2$ energy, with
strict dissipation whenever `u` carries nonzero energy outside `[-N/2, N/2]^2`. -/
theorem norm_sq_spectralTrunc2D_le {N M : ℕ} [NeZero N] [NeZero M]
    (hoddN : N % 2 = 1) (hoddM : M % 2 = 1) (hNM : N ≤ M) (u : GridField2D M) :
    ((N : ℝ) / (M : ℝ)) ^ 4 * ‖spectralTrunc2D hoddN hoddM hNM u‖ ^ 2 ≤ ‖u‖ ^ 2 ∧
      ((∃ k : ZMod M × ZMod M,
          N / 2 < max (centeredMode M k.1).natAbs (centeredMode M k.2).natAbs ∧ dft2D u k ≠ 0) →
        ((N : ℝ) / (M : ℝ)) ^ 4 * ‖spectralTrunc2D hoddN hoddM hNM u‖ ^ 2 < ‖u‖ ^ 2) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  rw [← norm_sq_zeroPad2D hoddN hoddM hNM, zeroPad2D_spectralTrunc2D_eq_sharpFilter,
    norm_sq_eq_dft2D, norm_sq_eq_dft2D]
  have hterm : ∀ k : ZMod M × ZMod M,
      ‖dft2D (sharpFilter M (N / 2) hoddM u) k‖ ^ 2 ≤ ‖dft2D u k‖ ^ 2 := fun k ↦ by
    rw [sharpFilter_def, dft2D_spectralFilter, sharpMask_apply]
    split_ifs <;> simp
  refine ⟨mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm k) (by positivity), ?_⟩
  rintro ⟨k₀, hk₀_gt, hk₀_ne⟩
  refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum (fun k _ ↦ hterm k)
    ⟨k₀, Finset.mem_univ k₀, ?_⟩) (by positivity)
  rw [sharpFilter_def, dft2D_spectralFilter, sharpMask_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hk₀_gt)]
  simpa using sq_pos_of_pos (norm_pos_iff.mpr hk₀_ne)

/-- Pseudospectral dealiased multiplication (`dealiasedMul`): zero-pad `f, g` from `N × N` to
`M × M`, multiply pointwise on `GridField2D M`, and truncate back to `N × N`. -/
noncomputable def dealiasedMul {N M : ℕ} [NeZero N] [NeZero M]
    (hoddN : N % 2 = 1) (hoddM : M % 2 = 1) (hNM : N ≤ M)
    (f g : GridField2D N) : GridField2D N :=
  spectralTrunc2D hoddN hoddM hNM
    (GridField2D.mul (zeroPad2D hoddN hoddM hNM f) (zeroPad2D hoddN hoddM hNM g))

/-- **3/2-Rule Alias-Free Quadratic Convolution Theorem (Appendix B)**: when `f` and `g` are
supported on wavenumbers in `[-C, C]^2` with `C ≤ N / 2` and `N / 2 + 2 * C < M` (in particular
`3 * C < M` for `C = N / 2`), `(M : ℂ) ^ 2 * dft2D (dealiasedMul ... f g) k` equals the exact
non-periodic discrete convolution over `[-C, C]^2 × [-C, C]^2` with zero wrap-around aliasing. -/
theorem dealiasedMul_alias_free {N M C : ℕ} [NeZero N] [NeZero M]
    (hoddN : N % 2 = 1) (hoddM : M % 2 = 1) (hNM : N ≤ M)
    (hCN : C ≤ N / 2) (hM : N / 2 + 2 * C < M)
    {f g : GridField2D N}
    (hf : ∀ p : ZMod N × ZMod N,
      C < max (centeredMode N p.1).natAbs (centeredMode N p.2).natAbs → dft2D f p = 0)
    (hg : ∀ q : ZMod N × ZMod N,
      C < max (centeredMode N q.1).natAbs (centeredMode N q.2).natAbs → dft2D g q = 0)
    (k : ZMod N × ZMod N) :
    (M : ℂ) ^ 2 * dft2D (dealiasedMul hoddN hoddM hNM f g) k =
      ∑ p ∈ Finset.Icc (-C : ℤ) C ×ˢ Finset.Icc (-C : ℤ) C,
        if max (centeredMode N k.1 - p.1).natAbs (centeredMode N k.2 - p.2).natAbs ≤ C then
          dft2D f (p.1, p.2) * dft2D g (centeredMode N k.1 - p.1, centeredMode N k.2 - p.2)
        else 0 := by
  have hCM : C ≤ M / 2 := hCN.trans (Nat.div_le_div_right hNM)
  let fz := zeroPad2D hoddN hoddM hNM f
  let gz := zeroPad2D hoddN hoddM hNM g
  let kt : ZMod M × ZMod M := ((centeredMode N k.1 : ZMod M), (centeredMode N k.2 : ZMod M))
  rw [dealiasedMul, dft2D_spectralTrunc2D, dft2D_mul]
  let S : Finset (ℤ × ℤ) := Finset.Icc (-C : ℤ) C ×ˢ Finset.Icc (-C : ℤ) C
  let ι : ℤ × ℤ → ZMod M × ZMod M := fun p ↦ ((p.1 : ZMod M), (p.2 : ZMod M))
  have hι_mem : ∀ p ∈ S, p.1.natAbs ≤ C ∧ p.2.natAbs ≤ C := fun p hp ↦ by
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rcases Finset.mem_Icc.mp hp1 with ⟨h1a, h1b⟩
    rcases Finset.mem_Icc.mp hp2 with ⟨h2a, h2b⟩
    exact ⟨by omega, by omega⟩
  have hι_inj : Set.InjOn ι S := fun p₁ hp₁ p₂ hp₂ heq ↦ by
    have ha₁ := hι_mem p₁ hp₁; have ha₂ := hι_mem p₂ hp₂
    have hc1 := congrArg (fun a : ZMod M × ZMod M ↦ centeredMode M a.1) heq
    have hc2 := congrArg (fun a : ZMod M × ZMod M ↦ centeredMode M a.2) heq
    simp only [ι, centeredMode_intCast hoddM (ha₁.1.trans hCM),
      centeredMode_intCast hoddM (ha₂.1.trans hCM),
      centeredMode_intCast hoddM (ha₁.2.trans hCM),
      centeredMode_intCast hoddM (ha₂.2.trans hCM)] at hc1 hc2
    exact Prod.ext hc1 hc2
  have hsub : ∑ a : ZMod M × ZMod M, dft2D fz a * dft2D gz (kt - a) =
      ∑ a ∈ S.image ι, dft2D fz a * dft2D gz (kt - a) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_).symm
    by_cases hbox : max (centeredMode M a.1).natAbs (centeredMode M a.2).natAbs ≤ N / 2
    · have ha1 := (max_le_iff.mp hbox).1; have ha2 := (max_le_iff.mp hbox).2
      by_cases hCbox : max (centeredMode M a.1).natAbs (centeredMode M a.2).natAbs ≤ C
      · exfalso; refine ha (Finset.mem_image.mpr ⟨(centeredMode M a.1, centeredMode M a.2),
          Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_⟩)
        ext <;> simp [ι, intCast_centeredMode]
      · have hfz0 : dft2D fz a = 0 := by
          dsimp [fz]; rw [dft2D_zeroPad2D, ite_eq_left_iff.mpr fun h ↦ absurd hbox h]
          refine hf _ ?_; rw [centeredMode_intCast hoddN ha1, centeredMode_intCast hoddN ha2]
          exact not_le.mp hCbox
        rw [hfz0, zero_mul]
    · have hfz0 : dft2D fz a = 0 := by
        dsimp [fz]; rw [dft2D_zeroPad2D, ite_eq_right_iff.mpr fun h ↦ absurd h hbox]
      rw [hfz0, zero_mul]
  rw [hsub, Finset.sum_image hι_inj]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpC := hι_mem p hp
  have hfz_eq : dft2D fz (ι p) = dft2D f (p.1, p.2) := by
    dsimp [fz, ι]
    have hm1 : centeredMode M (p.1 : ZMod M) = p.1 :=
      centeredMode_intCast hoddM (hpC.1.trans hCM)
    have hm2 : centeredMode M (p.2 : ZMod M) = p.2 :=
      centeredMode_intCast hoddM (hpC.2.trans hCM)
    have hmax : max (centeredMode M (p.1 : ZMod M)).natAbs
        (centeredMode M (p.2 : ZMod M)).natAbs ≤ N / 2 := by
      rw [hm1, hm2]; exact max_le (hpC.1.trans hCN) (hpC.2.trans hCN)
    rw [dft2D_zeroPad2D, ite_eq_left_iff.mpr fun h ↦ absurd hmax h, hm1, hm2]
  rw [hfz_eq]
  let q₁ : ℤ := centeredMode N k.1 - p.1
  let q₂ : ℤ := centeredMode N k.2 - p.2
  have hdiff : kt - ι p = ((q₁ : ZMod M), (q₂ : ZMod M)) := by
    ext <;> simp [kt, ι, q₁, q₂, Int.cast_sub]
  rw [hdiff]
  split_ifs with hq
  · have hq1 : q₁.natAbs ≤ C := (max_le_iff.mp hq).1
    have hq2 : q₂.natAbs ≤ C := (max_le_iff.mp hq).2
    have hm1 : centeredMode M (q₁ : ZMod M) = q₁ := centeredMode_intCast hoddM (hq1.trans hCM)
    have hm2 : centeredMode M (q₂ : ZMod M) = q₂ := centeredMode_intCast hoddM (hq2.trans hCM)
    have hmax : max (centeredMode M (q₁ : ZMod M)).natAbs
        (centeredMode M (q₂ : ZMod M)).natAbs ≤ N / 2 := by
      rw [hm1, hm2]; exact max_le (hq1.trans hCN) (hq2.trans hCN)
    dsimp [gz]; rw [dft2D_zeroPad2D, ite_eq_left_iff.mpr fun h ↦ absurd hmax h, hm1, hm2]
    simp only [q₁, q₂, Int.cast_sub]
  · suffices hgz0 : dft2D gz ((q₁ : ZMod M), (q₂ : ZMod M)) = 0 by rw [hgz0, mul_zero]
    dsimp [gz]; rw [dft2D_zeroPad2D]; split_ifs with hbox
    · refine hg _ ?_; by_contra hle; push Not at hle
      have h1 := (max_le_iff.mp hbox).1; have h2 := (max_le_iff.mp hbox).2
      rw [centeredMode_intCast hoddN h1, centeredMode_intCast hoddN h2] at hle
      have hr1 := (max_le_iff.mp hle).1; have hr2 := (max_le_iff.mp hle).2
      have hno_wrap : ∀ (kᵢ : ZMod N) (pᵢ : ℤ), pᵢ.natAbs ≤ C →
          (centeredMode M ((centeredMode N kᵢ - pᵢ : ℤ) : ZMod M)).natAbs ≤ C →
          (centeredMode N kᵢ - pᵢ).natAbs ≤ C := fun kᵢ pᵢ hpᵢ hrᵢ ↦ by
        set d : ℤ := centeredMode N kᵢ - pᵢ
        set r : ℤ := centeredMode M (d : ZMod M)
        have hd_bd : d.natAbs ≤ N / 2 + C := by
          have hkᵢ := natAbs_centeredMode_le hoddN kᵢ; omega
        have hcast_eq : ((d - r : ℤ) : ZMod M) = 0 := by
          rw [Int.cast_sub, sub_eq_zero, intCast_centeredMode]
        obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (d - r) M).mp hcast_eq
        have hm0 : m = 0 := by
          by_contra hm_ne
          have habs : (M : ℤ) ≤ |d - r| := by
            rw [hm, abs_mul, Nat.abs_cast]
            exact le_mul_of_one_le_right (Nat.cast_nonneg M) (Int.one_le_abs hm_ne)
          have hbd_int : |d - r| ≤ (N / 2 : ℤ) + 2 * C := abs_le.mpr ⟨by omega, by omega⟩
          omega
        have hdr : d = r := by linarith [show d - r = 0 by rw [hm, hm0, mul_zero]]
        rwa [hdr]
      exact hq (max_le (hno_wrap k.1 p.1 hpC.1 hr1) (hno_wrap k.2 p.2 hpC.2 hr2))
    · rfl

/-- High-fidelity 3/2 dealiasing specialization (`N = 257`, `C = 128`, `M = 387`). -/
theorem dealiasedMul_alias_free_257_387
    {f g : GridField2D 257}
    (hf : ∀ p : ZMod 257 × ZMod 257,
      128 < max (centeredMode 257 p.1).natAbs (centeredMode 257 p.2).natAbs → dft2D f p = 0)
    (hg : ∀ q : ZMod 257 × ZMod 257,
      128 < max (centeredMode 257 q.1).natAbs (centeredMode 257 q.2).natAbs → dft2D g q = 0)
    (k : ZMod 257 × ZMod 257) :
    (387 : ℂ) ^ 2 *
        dft2D (dealiasedMul (N := 257) (M := 387) (by decide) (by decide) (by decide) f g) k =
      ∑ p ∈ Finset.Icc (-128 : ℤ) 128 ×ˢ Finset.Icc (-128 : ℤ) 128,
        if max (centeredMode 257 k.1 - p.1).natAbs (centeredMode 257 k.2 - p.2).natAbs ≤ 128 then
          dft2D f (p.1, p.2) * dft2D g (centeredMode 257 k.1 - p.1, centeredMode 257 k.2 - p.2)
        else 0 :=
  dealiasedMul_alias_free (N := 257) (M := 387) (C := 128)
    (by decide) (by decide) (by decide) (by decide) (by decide) hf hg k

/-- Low-fidelity 3/2 dealiasing specialization (`N = 65`, `C = 32`, `M = 99`). -/
theorem dealiasedMul_alias_free_65_99
    {f g : GridField2D 65}
    (hf : ∀ p : ZMod 65 × ZMod 65,
      32 < max (centeredMode 65 p.1).natAbs (centeredMode 65 p.2).natAbs → dft2D f p = 0)
    (hg : ∀ q : ZMod 65 × ZMod 65,
      32 < max (centeredMode 65 q.1).natAbs (centeredMode 65 q.2).natAbs → dft2D g q = 0)
    (k : ZMod 65 × ZMod 65) :
    (99 : ℂ) ^ 2 *
        dft2D (dealiasedMul (N := 65) (M := 99) (by decide) (by decide) (by decide) f g) k =
      ∑ p ∈ Finset.Icc (-32 : ℤ) 32 ×ˢ Finset.Icc (-32 : ℤ) 32,
        if max (centeredMode 65 k.1 - p.1).natAbs (centeredMode 65 k.2 - p.2).natAbs ≤ 32 then
          dft2D f (p.1, p.2) * dft2D g (centeredMode 65 k.1 - p.1, centeredMode 65 k.2 - p.2)
        else 0 :=
  dealiasedMul_alias_free (N := 65) (M := 99) (C := 32)
    (by decide) (by decide) (by decide) (by decide) (by decide) hf hg k

end PseudospectralDealiasing

/-! ### 2. Classical Fourth-Order Runge-Kutta Scheme (Section 2.1) -/
section ClassicalRK4

/-- The classical 4-stage, 4th-order explicit Runge-Kutta Butcher tableau (`c = (0, 1/2, 1/2, 1)`,
`b = (1/6, 1/3, 1/3, 1/6)`). -/
noncomputable def rk4Tableau : ButcherTableau 4 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 1, 0 => 1 / 2
    | 2, 1 => 1 / 2
    | 3, 2 => 1
    | _, _ => 0
  weights := fun i ↦
    match i.1 with
    | 0 => 1 / 6
    | 1 => 1 / 3
    | 2 => 1 / 3
    | _ => 1 / 6
  nodes := fun i ↦
    match i.1 with
    | 0 => 0
    | 1 => 1 / 2
    | 2 => 1 / 2
    | _ => 1

/-- Definitional unfolding of `rk4Tableau`. -/
theorem rk4Tableau_def :
    rk4Tableau = ⟨Matrix.of fun i j ↦
      match i.1, j.1 with | 1, 0 => 1 / 2 | 2, 1 => 1 / 2 | 3, 2 => 1 | _, _ => 0,
      fun i ↦ match i.1 with | 0 => 1 / 6 | 1 => 1 / 3 | 2 => 1 / 3 | _ => 1 / 6,
      fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | _ => 1⟩ := by rfl

/-- The classical 4-stage RK4 tableau is explicit. -/
theorem rk4Tableau_isExplicit : rk4Tableau.IsExplicit := by
  rw [ButcherTableau.isExplicit_iff]; intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [rk4Tableau]

/-- The classical 4-stage RK4 tableau is node-consistent (`c_i = ∑_j a_{ij}`). -/
theorem rk4Tableau_isNodeConsistent : rk4Tableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]; intro i; rw [Fin.sum_univ_four]
  fin_cases i <;> norm_num [rk4Tableau]

/-- The classical 4-stage RK4 tableau satisfies the order-1 Butcher condition (`∑_i b_i = 1`). -/
theorem rk4Tableau_isOrderOne : rk4Tableau.IsOrderOne := by
  rw [ButcherTableau.isOrderOne_iff, Fin.sum_univ_four]; norm_num [rk4Tableau]

/-- The classical 4-stage RK4 tableau satisfies the order-2 Butcher conditions. -/
theorem rk4Tableau_isOrderTwo : rk4Tableau.IsOrderTwo := by
  rw [ButcherTableau.isOrderTwo_iff, Fin.sum_univ_four]
  exact ⟨rk4Tableau_isOrderOne, by norm_num [rk4Tableau]⟩

/-- The classical 4-stage RK4 tableau satisfies the order-3 Butcher conditions. -/
theorem rk4Tableau_isOrderThree : rk4Tableau.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff, Fin.sum_univ_four]
  simp only [Fin.sum_univ_four]
  exact ⟨rk4Tableau_isOrderTwo, by norm_num [rk4Tableau], by norm_num [rk4Tableau]⟩

/-- All four classical 4th-order Butcher tree conditions hold for `rk4Tableau`. -/
theorem rk4Tableau_orderFour_conditions :
    (∑ i : Fin 4, rk4Tableau.weights i * rk4Tableau.nodes i ^ 3) = 1 / 4 ∧
      (∑ i : Fin 4, ∑ j : Fin 4,
        rk4Tableau.weights i * rk4Tableau.nodes i * rk4Tableau.matrix i j *
          rk4Tableau.nodes j) = 1 / 8 ∧
      (∑ i : Fin 4, ∑ j : Fin 4,
        rk4Tableau.weights i * rk4Tableau.matrix i j * rk4Tableau.nodes j ^ 2) = 1 / 12 ∧
      (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
        rk4Tableau.weights i * rk4Tableau.matrix i j * rk4Tableau.matrix j k *
          rk4Tableau.nodes k) = 1 / 24 := by
  simp only [Fin.sum_univ_four]; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [rk4Tableau]

/-- Explicit 4-stage RK4 stage tuple `(Y_0, Y_1, Y_2, Y_3)` on any real vector space `E`. -/
noncomputable def rk4StageTuple {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (h : ℝ) (y₀ : E) : Fin 4 → E :=
  let Y₀ := y₀
  let Y₁ := y₀ + (h / 2) • f Y₀
  let Y₂ := y₀ + (h / 2) • f Y₁
  let Y₃ := y₀ + h • f Y₂
  fun i ↦ match i.1 with | 0 => Y₀ | 1 => Y₁ | 2 => Y₂ | _ => Y₃

/-- Explicit 4-stage RK4 one-step update `y₀ + (h / 6) • (k₁ + 2 • k₂ + 2 • k₃ + k₄)`. -/
noncomputable def rk4Step {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (h : ℝ) (y₀ : E) : E :=
  let k₁ := f y₀
  let k₂ := f (y₀ + (h / 2) • k₁)
  let k₃ := f (y₀ + (h / 2) • k₂)
  let k₄ := f (y₀ + h • k₃)
  y₀ + (h / 6) • (k₁ + (2 : ℝ) • k₂ + (2 : ℝ) • k₃ + k₄)

/-- The explicit 4-stage tuple `rk4StageTuple f h y₀` solves the Butcher stage equation for
`rk4Tableau`. -/
theorem rk4StageTuple_isStageSolution {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (h : ℝ) (y₀ : E) :
    rk4Tableau.IsStageSolution f h y₀ (rk4StageTuple f h y₀) := by
  rw [ButcherTableau.isStageSolution_iff_forall]; intro i; rw [Fin.sum_univ_four]
  fin_cases i <;>
    (simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).1 = 3 from rfl, rk4Tableau, rk4StageTuple, Matrix.of_apply,
      zero_smul, add_zero, zero_add]; module)

/-- `rk4Step` agrees with the Butcher stage readout `rk4Tableau.stageOut` applied to
`rk4StageTuple`. -/
theorem rk4Step_eq_stageOut {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (h : ℝ) (y₀ : E) :
    rk4Step f h y₀ = rk4Tableau.stageOut f h y₀ (rk4StageTuple f h y₀) := by
  rw [ButcherTableau.stageOut_apply, Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).1 = 3 from rfl, rk4Tableau, rk4StageTuple, rk4Step]; module

/-- On any Banach space `E`, under the contraction step-size condition, `rk4Tableau.rkStep`
coincides with the explicit 4-stage recurrence `rk4Step`. -/
theorem rk4Tableau_rkStep_eq_rk4Step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} {L θ h : ℝ}
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hh : |h| * rk4Tableau.rowSumNorm * L ≤ θ) (y₀ : E) :
    rk4Tableau.rkStep hf hL hθ hh y₀ = rk4Step f h y₀ := by
  rw [rk4Step_eq_stageOut, ButcherTableau.rkStep_def,
    rk4Tableau.eq_stages_of_isStageSolution hf hL hθ hh (rk4StageTuple_isStageSolution f h y₀)]

end ClassicalRK4

/-! ### 3. 90-Degree Grid Rotations, KS-Distance, and Sample Pearson Correlation -/
section RotationsAndMetrics

/-- Index bijection on `ZMod N × ZMod N` implementing a $90^\circ$ counter-clockwise grid
rotation `(i, j) ↦ (-j, i)`. -/
def rot90Equiv (N : ℕ) : (ZMod N × ZMod N) ≃ (ZMod N × ZMod N) where
  toFun x := (-x.2, x.1)
  invFun x := (x.2, -x.1)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp

/-- Linear $90^\circ$ rotation operator on `GridField2D N` sending `(i, j) ↦ (-j, i)`
(used for rotational data augmentation in Section 5.2.1). -/
def rot90Grid {N : ℕ} : GridField2D N →ₗ[ℝ] GridField2D N where
  toFun f := ⟨fun x ↦ f.val (-x.2, x.1)⟩
  map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp

/-- Definitional evaluation of `rot90Grid`. -/
@[simp] theorem rot90Grid_apply {N : ℕ} (f : GridField2D N) (x : ZMod N × ZMod N) :
    (rot90Grid f).val x = f.val (-x.2, x.1) := by rfl

/-- Four applications of `rot90Grid` equal the identity operator on `GridField2D N`. -/
theorem rot90Grid_pow_four {N : ℕ} : (rot90Grid (N := N)) ^ 4 = 1 := by
  ext1 f; ext x
  change (rot90Grid (rot90Grid (rot90Grid (rot90Grid f)))).val x = f.val x
  simp [rot90Grid_apply]

/-- `rot90Grid` is an orthogonal isometry with respect to the discrete $L^2$ inner product. -/
theorem inner_rot90Grid {N : ℕ} [NeZero N] (f g : GridField2D N) :
    ⟪rot90Grid f, rot90Grid g⟫_ℝ = ⟪f, g⟫_ℝ := by
  simp only [inner_eq_gridAvg, rot90Grid_apply]
  congr 1
  exact Fintype.sum_equiv (rot90Equiv N)
    (fun x ↦ f.val (-x.2, x.1) * g.val (-x.2, x.1)) (fun y ↦ f.val y * g.val y) fun _ ↦ rfl

/-- Discrete 2D Fourier transform of a $90^\circ$-rotated field. -/
theorem dft2D_rot90Grid {N : ℕ} [NeZero N] (f : GridField2D N) (k : ZMod N × ZMod N) :
    dft2D (rot90Grid f) k = dft2D f (-k.2, k.1) := by
  simp only [dft2D_apply, rot90Grid_apply]
  refine Fintype.sum_equiv (rot90Equiv N) _ _ fun x ↦ ?_
  congr 1; simp only [char2D_apply, rot90Equiv, Equiv.coe_fn_mk, Prod.fst_neg, Prod.snd_neg]
  congr 1; ring

/-- `rot90Grid` commutes with `discreteLaplacian` on odd grids. -/
theorem discreteLaplacian_rot90Grid {N : ℕ} [NeZero N] (hodd : N % 2 = 1) (f : GridField2D N) :
    discreteLaplacian N hodd (rot90Grid f) = rot90Grid (discreteLaplacian N hodd f) := by
  apply dft2D_injective; funext k
  rw [dft2D_rot90Grid, discreteLaplacian_def, dft2D_spectralFilter, dft2D_spectralFilter,
    dft2D_rot90Grid, discreteLaplacianMask_apply, discreteLaplacianMask_apply,
    waveNumberNormSq_apply, waveNumberNormSq_apply, centeredMode_neg_of_odd hodd]
  push_cast; ring

/-- Kinetic energy $E = -\frac{1}{2}\langle \psi, \nabla^2 \psi \rangle$ and enstrophy
$Z = \frac{1}{2}\langle \omega, \omega \rangle$ are invariant under $90^\circ$ grid rotation. -/
theorem energy_enstrophy_rot90Grid {N : ℕ} [NeZero N] (hodd : N % 2 = 1) (ψ ω : GridField2D N) :
    -(1 / 2 : ℝ) * ⟪rot90Grid ψ, discreteLaplacian N hodd (rot90Grid ψ)⟫_ℝ =
        -(1 / 2 : ℝ) * ⟪ψ, discreteLaplacian N hodd ψ⟫_ℝ ∧
      (1 / 2 : ℝ) * ⟪rot90Grid ω, rot90Grid ω⟫_ℝ = (1 / 2 : ℝ) * ⟪ω, ω⟫_ℝ := by
  rw [discreteLaplacian_rot90Grid, inner_rot90Grid, inner_rot90Grid]; exact ⟨rfl, rfl⟩

/-- Empirical Kolmogorov-Smirnov distance between finite samples `x : Fin n → ℝ` and
`y : Fin m → ℝ` (Section 5.1.2). -/
noncomputable def empiricalKSDist {n m : ℕ} [NeZero n] [NeZero m]
    (x : Fin n → ℝ) (y : Fin m → ℝ) : ℝ :=
  ProbabilityTheory.kolmogorovSmirnovDist
    (TauCeti.Probability.empiricalMeasureOfFintype x : MeasureTheory.Measure ℝ)
    (TauCeti.Probability.empiricalMeasureOfFintype y : MeasureTheory.Measure ℝ)

/-- Supremum characterization of `empiricalKSDist` in terms of `empiricalCdfOfFintype`. -/
theorem empiricalKSDist_eq_sSup {n m : ℕ} [NeZero n] [NeZero m]
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    empiricalKSDist x y =
      sSup (Set.range fun t : ℝ ↦
        |ProbabilityTheory.empiricalCdfOfFintype x t -
          ProbabilityTheory.empiricalCdfOfFintype y t|) := by
  rfl

/-- Nonnegativity of `empiricalKSDist`. -/
theorem empiricalKSDist_nonneg {n m : ℕ} [NeZero n] [NeZero m]
    (x : Fin n → ℝ) (y : Fin m → ℝ) : 0 ≤ empiricalKSDist x y :=
  ProbabilityTheory.kolmogorovSmirnovDist_nonneg _ _

/-- Upper bound `empiricalKSDist x y ≤ 1`. -/
theorem empiricalKSDist_le_one {n m : ℕ} [NeZero n] [NeZero m]
    (x : Fin n → ℝ) (y : Fin m → ℝ) : empiricalKSDist x y ≤ 1 :=
  ProbabilityTheory.kolmogorovSmirnovDist_le_one _ _

/-- Symmetry of `empiricalKSDist`. -/
theorem empiricalKSDist_comm {n m : ℕ} [NeZero n] [NeZero m]
    (x : Fin n → ℝ) (y : Fin m → ℝ) : empiricalKSDist x y = empiricalKSDist y x :=
  ProbabilityTheory.kolmogorovSmirnovDist_comm _ _

/-- Triangle inequality for `empiricalKSDist`. -/
theorem empiricalKSDist_triangle {n m k : ℕ} [NeZero n] [NeZero m] [NeZero k]
    (x : Fin n → ℝ) (y : Fin m → ℝ) (z : Fin k → ℝ) :
    empiricalKSDist x z ≤ empiricalKSDist x y + empiricalKSDist y z :=
  ProbabilityTheory.kolmogorovSmirnovDist_triangle _ _ _

/-- Reflexivity `empiricalKSDist x x = 0`. -/
@[simp] theorem empiricalKSDist_self {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    empiricalKSDist x x = 0 :=
  ProbabilityTheory.kolmogorovSmirnovDist_self _

/-- Sample Pearson linear correlation coefficient on `Fin n` (`[NeZero n]`) induced by the
uniform empirical probability measure on `Fin n` (Sections 3.2 and 5.2). -/
noncomputable def samplePearsonCorr {n : ℕ} [NeZero n] (x y : Fin n → ℝ) : ℝ :=
  ProbabilityTheory.pearsonCorr x y
    (TauCeti.Probability.empiricalMeasureOfFintype (id : Fin n → Fin n) :
      MeasureTheory.Measure (Fin n))

private lemma memLp_fin_empirical {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    MeasureTheory.MemLp x 2
      (TauCeti.Probability.empiricalMeasureOfFintype (id : Fin n → Fin n) :
        MeasureTheory.Measure (Fin n)) := by
  let C : ℝ := ∑ i : Fin n, |x i|
  refine MeasureTheory.MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun i ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)

/-- Sample Pearson correlation has absolute value at most `1`. -/
theorem abs_samplePearsonCorr_le_one {n : ℕ} [NeZero n] (x y : Fin n → ℝ) :
    |samplePearsonCorr x y| ≤ 1 :=
  ProbabilityTheory.abs_pearsonCorr_le_one (memLp_fin_empirical x) (memLp_fin_empirical y)

/-- Sample Pearson correlation is symmetric in its two sample vectors. -/
theorem samplePearsonCorr_comm {n : ℕ} [NeZero n] (x y : Fin n → ℝ) :
    samplePearsonCorr x y = samplePearsonCorr y x :=
  ProbabilityTheory.pearsonCorr_comm x y _

/-- Invariance of sample Pearson correlation under strictly positive affine rescalings
(`x ↦ a * x + c`, `y ↦ b * y + d` with `0 < a, 0 < b`, as in `eq:cnn`). -/
theorem samplePearsonCorr_affine_pos {n : ℕ} [NeZero n] (x y : Fin n → ℝ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c d : ℝ) :
    samplePearsonCorr (fun i ↦ a * x i + c) (fun i ↦ b * y i + d) = samplePearsonCorr x y :=
  ProbabilityTheory.pearsonCorr_affine_pos
    (memLp_fin_empirical x) (memLp_fin_empirical y) ha hb c d

/-- A non-constant sample vector `x : Fin n → ℝ` has sample Pearson self-correlation `1`. -/
theorem samplePearsonCorr_self {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hnc : ∃ i j : Fin n, x i ≠ x j) :
    samplePearsonCorr x x = 1 := by
  let μ : MeasureTheory.Measure (Fin n) :=
    TauCeti.Probability.empiricalMeasureOfFintype (id : Fin n → Fin n)
  have hvar_pos : 0 < ProbabilityTheory.variance x μ := by
    refine lt_of_le_of_ne (ProbabilityTheory.variance_nonneg x μ) (fun h0 ↦ ?_)
    have hae := ProbabilityTheory.ae_eq_integral_of_variance_eq_zero
      (memLp_fin_empirical x) h0.symm
    have hall : ∀ i : Fin n, x i = ∫ j, x j ∂μ := fun i ↦ by
      by_contra hne
      have hsub : ({i} : Set (Fin n)) ⊆ {j : Fin n | x j ≠ ∫ k, x k ∂μ} :=
        Set.singleton_subset_iff.mpr hne
      have hmeas_zero : μ {i} = 0 :=
        MeasureTheory.measure_mono_null hsub (MeasureTheory.ae_iff.mp hae)
      rw [TauCeti.Probability.empiricalMeasureOfFintype_apply (MeasurableSet.singleton i),
        Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
          (fun h ↦ absurd (Finset.mem_univ i) h)] at hmeas_zero
      simp only [id_eq, Set.indicator_of_mem (Set.mem_singleton i), Pi.one_apply,
        mul_one] at hmeas_zero
      exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (Fintype.card (Fin n))) hmeas_zero
    rcases hnc with ⟨i, j, hij⟩
    exact hij ((hall i).trans (hall j).symm)
  exact ProbabilityTheory.pearsonCorr_self (memLp_fin_empirical x) hvar_pos

end RotationsAndMetrics

end Papers.arxiv_2407_14132
