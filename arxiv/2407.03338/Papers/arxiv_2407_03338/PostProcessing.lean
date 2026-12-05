module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adi Ditkowski, Anne Le Blanc, Chi-Wang Shu,
   "Error Inhibiting Methods for Finite Elements", arXiv:2407.03338 (v1),
   https://arxiv.org/abs/2407.03338v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.RectangularDFT
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Fourier.ZMod
public import Papers.arxiv_2407_03338.ConvergenceOrder
public import Papers.arxiv_2407_03338.Defs
public import Papers.arxiv_2407_03338.ModeEvolution
public import Papers.arxiv_2407_03338.PseudoFourier

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Monomial
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral and Local Interpolation Post-Processing (`arXiv:2407.03338v1`)

Periodic 1D and 2D spectral low-pass post-processing filters (`ZMod.dft` and `ZMod.dft2D`)
recovering sixth-order convergence at $c = -4/13$, the classical Savitzky–Golay local
least-squares filter (`n = 6, m = 5`) with its normal-equation and minimum-$\ell^2$-norm
optimality, the $12$-node $(7, 5)$ smooth-oscillatory filter matrix with its exact block
decomposition, and the first and second Dirichlet interpolation filters achieving seventh-order
accuracy for smooth solutions with $O(h^5)$ oscillatory error, for Adi Ditkowski, Anne Le Blanc,
and Chi-Wang Shu, *Error Inhibiting Methods for Finite Elements* (`arXiv:2407.03338v1`,
`16_05_2024.tex`, Appendix B, lines 2053–2252). All results are
proved under standard Lean axioms.

## Source correspondence

* `16_05_2024.tex` (`arXiv:2407.03338v1`, Appendix B):
  - Section B.1 (lines 2059–2072): `bfdGridZModEquiv`, `bfdSignedFreq`,
    `bfdSpectralLowPass1D`, `bfdSpectralLowPass1D_optimal_sixth_order`, `bfdSpectralLowPass2D`,
    `bfdSpectralLowPass2D_eq_iterated_lowPass1D`, `bfdSpectralLowPass2D_optimal_sixth_order`.
  - Section B.2.1 (lines 2176–2202, 2250): `sgWeights65`, `sgFilter65`,
    `sgWeights65_normal_eq`, `sgWeights65_min_norm`, `sgFilter65_exact_polynomial`,
    `sgWeights65_alternating_response`, `smoothOscFilterMatrix`, `smoothOsc_decomp_exists_unique`,
    `smoothOscFilterMatrix_spec`, `interpFilterFirst`, `interpFilterSecond`,
    `interpFilterSecond_error_le`, `interpFilterSecond_seventh_order_isBigO`,
    `interpFilterFirst_seventh_order_isBigO`.

## Formalization Notes

None.
-/

public section

open Asymptotics Filter Matrix Polynomial Set
open scoped BigOperators Nat Topology

namespace Papers.arxiv_2407_03338

/-! ### 1. 1D & 2D Periodic Spectral Low-Pass Post-Processing (`ZMod.dft` & `ZMod.dft2D`) -/

section SpectralPostProcessing

/-- Bijection between `ZMod (2 * N)` and the two-point periodic block grid `ZMod N × Fin 2`
ordered from left to right. -/
def bfdGridZModEquiv (N : ℕ) [NeZero N] : ZMod (2 * N) ≃ ZMod N × Fin 2 where
  toFun m := (((m.val / 2 : ℕ) : ZMod N), ⟨m.val % 2, Nat.mod_lt _ two_pos⟩)
  invFun p := ((2 * p.1.val + p.2.val : ℕ) : ZMod (2 * N))
  left_inv m := by
    have : NeZero (2 * N) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne N)⟩
    have hdiv : m.val / 2 < N := Nat.div_lt_of_lt_mul (ZMod.val_lt m)
    dsimp only; rw [ZMod.val_natCast_of_lt hdiv, Nat.div_add_mod, ZMod.natCast_zmod_val]
  right_inv p := by
    have : NeZero (2 * N) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne N)⟩
    have hlt : 2 * p.1.val + p.2.val < 2 * N := by have := p.1.val_lt; have := p.2.isLt; omega
    dsimp only; rw [ZMod.val_natCast_of_lt hlt]
    ext
    · rw [show (2 * p.1.val + p.2.val) / 2 = p.1.val by omega, ZMod.natCast_zmod_val]
    · simp [show (2 * p.1.val + p.2.val) % 2 = p.2.val by omega]

/-- Definitional formula for `bfdGridZModEquiv`. -/
theorem bfdGridZModEquiv_def (N : ℕ) [NeZero N] :
    (bfdGridZModEquiv N : ZMod (2 * N) → ZMod N × Fin 2) = fun m ↦
      (((m.val / 2 : ℕ) : ZMod N), ⟨m.val % 2, Nat.mod_lt _ two_pos⟩) := by rfl

/-- Pointwise evaluation formula for `bfdGridZModEquiv`. -/
@[simp, grind =]
theorem bfdGridZModEquiv_apply (N : ℕ) [NeZero N] (m : ZMod (2 * N)) :
    bfdGridZModEquiv N m =
      (((m.val / 2 : ℕ) : ZMod N), ⟨m.val % 2, Nat.mod_lt _ two_pos⟩) := by rfl

/-- Pointwise evaluation formula for `(bfdGridZModEquiv N).symm`. -/
@[simp, grind =]
theorem bfdGridZModEquiv_symm_apply (N : ℕ) [NeZero N] (p : ZMod N × Fin 2) :
    (bfdGridZModEquiv N).symm p = ((2 * p.1.val + p.2.val : ℕ) : ZMod (2 * N)) := by rfl

/-- Physical coordinate of `bfdGridZModEquiv N m` on the uniform `2N`-point periodic mesh. -/
theorem pseudoFourierNodeCoord_bfdGridZModEquiv (N : ℕ) [NeZero N] (m : ZMod (2 * N)) :
    pseudoFourierNodeCoord N (bfdGridZModEquiv N m) = bfdStep N * m.val / 2 + bfdStep N / 4 := by
  have : NeZero (2 * N) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne N)⟩
  have hdiv : m.val / 2 < N := Nat.div_lt_of_lt_mul (ZMod.val_lt m)
  rw [bfdGridZModEquiv_apply, pseudoFourierNodeCoord_apply, ZMod.val_natCast_of_lt hdiv]
  rcases Nat.mod_two_eq_zero_or_one m.val with hmod | hmod
  · have hmr : (m.val : ℝ) = 2 * ((m.val / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * (m.val / 2) = m.val).symm
    rw [show (⟨m.val % 2, Nat.mod_lt m.val two_pos⟩ : Fin 2) = 0 from Fin.ext hmod,
      bfdBlockNode_zero, bfdCellCenter_def, hmr]; ring
  · have hmr : (m.val : ℝ) = 2 * ((m.val / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : 2 * (m.val / 2) + 1 = m.val).symm
    rw [show (⟨m.val % 2, Nat.mod_lt m.val two_pos⟩ : Fin 2) = 1 from Fin.ext hmod,
      bfdBlockNode_one, bfdCellCenter_def, hmr]; ring

/-- Signed frequency representative in `(-M/2, M/2]` of a residue class `q : ZMod M`. -/
def bfdSignedFreq (M : ℕ) (q : ZMod M) : ℤ :=
  if 2 * q.val ≤ M then (q.val : ℤ) else (q.val : ℤ) - M

/-- Definitional formula for `bfdSignedFreq`. -/
theorem bfdSignedFreq_def (M : ℕ) (q : ZMod M) :
    bfdSignedFreq M q = if 2 * q.val ≤ M then (q.val : ℤ) else (q.val : ℤ) - M := by rfl

/-- Pointwise evaluation formula for `bfdSignedFreq`. -/
@[simp, grind =]
theorem bfdSignedFreq_apply (M : ℕ) (q : ZMod M) :
    bfdSignedFreq M q = if 2 * q.val ≤ M then (q.val : ℤ) else (q.val : ℤ) - M := by rfl

private noncomputable def maskMulLinear {ι : Type*} (M : ι → ℂ) : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) where
  toFun f q := M q * f q
  map_add' f g := by ext q; simp [mul_add]
  map_smul' c f := by ext q; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- One-dimensional periodic spectral low-pass filter on `ZMod N × Fin 2 → ℂ`, keeping only
discrete Fourier modes with signed frequency `|q| ≤ N / 2`. -/
noncomputable def bfdSpectralLowPass1D (N : ℕ) [NeZero N] :
    (ZMod N × Fin 2 → ℂ) →ₗ[ℂ] (ZMod N × Fin 2 → ℂ) :=
  let dftN := @ZMod.dft (2 * N) ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne N)⟩ ℂ _ _
  let M : ZMod (2 * N) → ℂ := fun q ↦ if |bfdSignedFreq (2 * N) q| ≤ (N / 2 : ℕ) then 1 else 0
  { toFun := fun u p ↦
      dftN.symm (fun q ↦ M q * dftN (fun m ↦ u (bfdGridZModEquiv N m)) q)
        ((bfdGridZModEquiv N).symm p)
    map_add' := fun u v ↦ by
      ext p
      exact congrFun (map_add (dftN.symm.toLinearMap.comp
          ((maskMulLinear M).comp dftN.toLinearMap))
        (fun m ↦ u (bfdGridZModEquiv N m)) (fun m ↦ v (bfdGridZModEquiv N m)))
        ((bfdGridZModEquiv N).symm p)
    map_smul' := fun c u ↦ by
      ext p
      exact congrFun (map_smul (dftN.symm.toLinearMap.comp
          ((maskMulLinear M).comp dftN.toLinearMap))
        c (fun m ↦ u (bfdGridZModEquiv N m))) ((bfdGridZModEquiv N).symm p) }

/-- Definitional formula for `bfdSpectralLowPass1D`. -/
theorem bfdSpectralLowPass1D_def (N : ℕ) [NeZero N] (u : ZMod N × Fin 2 → ℂ) :
    bfdSpectralLowPass1D N u = fun p ↦
      (@ZMod.dft (2 * N) ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne N)⟩ ℂ _ _).symm
        (fun q ↦ (if |bfdSignedFreq (2 * N) q| ≤ (N / 2 : ℕ) then (1 : ℂ) else 0) *
          (@ZMod.dft (2 * N) ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne N)⟩ ℂ _ _
            (fun m ↦ u (bfdGridZModEquiv N m))) q)
        ((bfdGridZModEquiv N).symm p) := by rfl

/-- Pointwise evaluation formula for `bfdSpectralLowPass1D`. -/
@[simp, grind =]
theorem bfdSpectralLowPass1D_apply (N : ℕ) [NeZero N] (u : ZMod N × Fin 2 → ℂ)
    (p : ZMod N × Fin 2) :
    bfdSpectralLowPass1D N u p =
      (@ZMod.dft (2 * N) ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne N)⟩ ℂ _ _).symm
        (fun q ↦ (if |bfdSignedFreq (2 * N) q| ≤ (N / 2 : ℕ) then (1 : ℂ) else 0) *
          (@ZMod.dft (2 * N) ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne N)⟩ ℂ _ _
            (fun m ↦ u (bfdGridZModEquiv N m))) q)
        ((bfdGridZModEquiv N).symm p) := by rfl

/-- Exact `2N`-point DFT of `pseudoFourierMode N k` ordered along `bfdGridZModEquiv N`. -/
theorem dft_pseudoFourierMode_grid (N : ℕ) [NeZero N] (k : ℤ) :
    @ZMod.dft (2 * N) ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne N)⟩ ℂ _ _
        (fun m ↦ pseudoFourierMode N k (bfdGridZModEquiv N m)) =
      Pi.single (k : ZMod (2 * N))
        (((2 * N : ℕ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (bfdStep N / 4 : ℂ)) /
          Real.sqrt (2 * Real.pi)) := by
  have : NeZero (2 * N) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne N)⟩
  let C : ℂ := ((2 * N : ℕ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (bfdStep N / 4 : ℂ)) /
    Real.sqrt (2 * Real.pi)
  have hinv : ZMod.dft.symm (Pi.single (k : ZMod (2 * N)) C) =
      fun m ↦ pseudoFourierMode N k (bfdGridZModEquiv N m) := by
    ext m
    rw [ZMod.invDFT_apply, smul_eq_mul, Finset.sum_eq_single (k : ZMod (2 * N))]
    · rw [Pi.single_eq_same, smul_eq_mul,
        show (k : ZMod (2 * N)) * m = (((m.val : ℤ) * k : ℤ) : ZMod (2 * N)) by
          conv_lhs => rw [← ZMod.natCast_zmod_val m]
          push_cast; ring,
        ZMod.stdAddChar_coe]
      have h2N : ((2 * N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (2 * N))
      have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      dsimp only [C]
      rw [pseudoFourierMode_apply, pseudoFourierRawMode_apply,
        pseudoFourierNodeCoord_bfdGridZModEquiv, bfdStep_def]
      rw [show ((2 * N : ℕ) : ℂ)⁻¹ *
          (Complex.exp (2 * ↑Real.pi * Complex.I * ↑((m.val : ℤ) * k) / ↑(2 * N)) *
            (↑(2 * N) * Complex.exp (Complex.I * ↑k * (↑(2 * Real.pi / ↑N) / 4)) /
              ↑(Real.sqrt (2 * Real.pi)))) =
          (Complex.exp (2 * ↑Real.pi * Complex.I * ↑((m.val : ℤ) * k) / ↑(2 * N)) *
            Complex.exp (Complex.I * ↑k * (↑(2 * Real.pi / ↑N) / 4))) /
            ↑(Real.sqrt (2 * Real.pi)) by field_simp [h2N],
        ← Complex.exp_add]
      congr 2; push_cast; field_simp [hNc]
    · intro q _ hq; rw [Pi.single_eq_of_ne hq, smul_zero]
    · intro hk; exact absurd (Finset.mem_univ _) hk
  rw [← hinv, ZMod.dft.apply_symm_apply]

private lemma zmod_intCast_val_of_nonneg {M : ℕ} {z : ℤ} (hz0 : 0 ≤ z) (hzM : z < M) :
    (z : ZMod M).val = z.toNat := by
  have hq : (z : ZMod M) = (z.toNat : ZMod M) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hz0]
  rw [hq, ZMod.val_natCast_of_lt (by omega)]

private lemma bfdSignedFreq_intCast_of_abs_le {N : ℕ} [NeZero N] {k : ℤ}
    (hk : |k| ≤ (N / 2 : ℤ)) :
    bfdSignedFreq (2 * N) (k : ZMod (2 * N)) = k := by
  have hN : 0 < N := NeZero.pos N
  obtain ⟨hk_lo, hk_hi⟩ := abs_le.mp hk
  rcases le_or_gt 0 k with hk0 | hk0
  · have hv := zmod_intCast_val_of_nonneg (M := 2 * N) hk0 (by omega)
    rw [bfdSignedFreq_apply, hv]; split_ifs <;> omega
  · have hcast : (k : ZMod (2 * N)) = ((k + ((2 * N : ℕ) : ℤ) : ℤ) : ZMod (2 * N)) := by
      rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]
    have hv := zmod_intCast_val_of_nonneg (M := 2 * N) (z := k + ((2 * N : ℕ) : ℤ))
      (by omega) (by omega)
    rw [hcast, bfdSignedFreq_apply, hv]; split_ifs <;> omega

private lemma abs_bfdSignedFreq_partner_gt {N : ℕ} {k : ℤ} (hk : 2 * |k| < N) :
    (N / 2 : ℕ) < |bfdSignedFreq (2 * N) (bfdPartnerFreq N k : ZMod (2 * N))| := by
  obtain ⟨hk_lo, hk_hi⟩ := abs_lt.mp (by omega : |k| < N)
  rcases lt_or_ge 0 k with hk0 | hk0
  · have hk2 : 2 * k < N := by rw [abs_of_pos hk0] at hk; exact hk
    have hp : (bfdPartnerFreq N k : ZMod (2 * N)) =
        ((k - (N : ℤ) + ((2 * N : ℕ) : ℤ) : ℤ) : ZMod (2 * N)) := by
      rw [bfdPartnerFreq_of_pos N hk0, Int.cast_add, Int.cast_natCast,
        ZMod.natCast_self, add_zero]
    have hv := zmod_intCast_val_of_nonneg (M := 2 * N) (z := k - (N : ℤ) + ((2 * N : ℕ) : ℤ))
      (by omega) (by omega)
    have hbf : bfdSignedFreq (2 * N) (bfdPartnerFreq N k : ZMod (2 * N)) = k - (N : ℤ) := by
      rw [hp, bfdSignedFreq_apply, hv]; split_ifs <;> omega
    rw [hbf, abs_of_neg (by omega)]; omega
  · have hk2 : 2 * (-k) < N := by rw [abs_of_nonpos hk0] at hk; exact hk
    have hp : (bfdPartnerFreq N k : ZMod (2 * N)) = ((k + (N : ℤ) : ℤ) : ZMod (2 * N)) := by
      rw [bfdPartnerFreq_of_nonpos N hk0]
    have hv := zmod_intCast_val_of_nonneg (M := 2 * N) (z := k + (N : ℤ)) (by omega) (by omega)
    have hbf : bfdSignedFreq (2 * N) (bfdPartnerFreq N k : ZMod (2 * N)) = k + (N : ℤ) := by
      rw [hp, bfdSignedFreq_apply, hv]; split_ifs <;> omega
    rw [hbf, abs_of_nonneg (by omega)]; omega

/-- The 1D spectral low-pass filter leaves every low-frequency Fourier mode (`|k| ≤ N / 2`)
invariant. -/
theorem bfdSpectralLowPass1D_pseudoFourierMode_of_le (N : ℕ) [NeZero N] {k : ℤ}
    (hk : |k| ≤ (N / 2 : ℤ)) :
    bfdSpectralLowPass1D N (pseudoFourierMode N k) = pseudoFourierMode N k := by
  have : NeZero (2 * N) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne N)⟩
  let C : ℂ := ((2 * N : ℕ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (bfdStep N / 4 : ℂ)) /
    Real.sqrt (2 * Real.pi)
  ext p; rw [bfdSpectralLowPass1D_apply, dft_pseudoFourierMode_grid]
  have hfreq : |bfdSignedFreq (2 * N) (k : ZMod (2 * N))| ≤ (N / 2 : ℕ) := by
    rw [bfdSignedFreq_intCast_of_abs_le hk]; omega
  have hsingle : (fun q : ZMod (2 * N) ↦
      (if |bfdSignedFreq (2 * N) q| ≤ (N / 2 : ℕ) then (1 : ℂ) else 0) *
        (Pi.single (k : ZMod (2 * N)) C : ZMod (2 * N) → ℂ) q) =
      ZMod.dft (fun m ↦ pseudoFourierMode N k (bfdGridZModEquiv N m)) := by
    rw [dft_pseudoFourierMode_grid]; ext q; by_cases hq : q = (k : ZMod (2 * N))
    · subst hq; rw [Pi.single_eq_same, ite_eq_left_iff.mpr (fun h ↦ absurd hfreq h), one_mul]
    · rw [Pi.single_eq_of_ne hq, mul_zero]
  rw [hsingle, ZMod.dft.symm_apply_apply, Equiv.apply_symm_apply]

/-- The 1D spectral low-pass filter annihilates the high-frequency partner mode
`bfdPartnerFreq N k` whenever `2 * |k| < N`. -/
theorem bfdSpectralLowPass1D_partner_eq_zero (N : ℕ) [NeZero N] {k : ℤ} (hk : 2 * |k| < N) :
    bfdSpectralLowPass1D N (pseudoFourierMode N (bfdPartnerFreq N k)) = 0 := by
  have : NeZero (2 * N) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne N)⟩
  let C : ℂ := ((2 * N : ℕ) : ℂ) *
    Complex.exp (Complex.I * (bfdPartnerFreq N k : ℂ) * (bfdStep N / 4 : ℂ)) /
    Real.sqrt (2 * Real.pi)
  ext p; rw [bfdSpectralLowPass1D_apply, dft_pseudoFourierMode_grid]
  have hgt := abs_bfdSignedFreq_partner_gt hk
  have hzero : (fun q : ZMod (2 * N) ↦
      (if |bfdSignedFreq (2 * N) q| ≤ (N / 2 : ℕ) then (1 : ℂ) else 0) *
        (Pi.single (bfdPartnerFreq N k : ZMod (2 * N)) C : ZMod (2 * N) → ℂ) q) = 0 := by
    ext q; by_cases hq : q = (bfdPartnerFreq N k : ZMod (2 * N))
    · subst hq; rw [Pi.zero_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hgt)),
        zero_mul]
    · rw [Pi.zero_apply, Pi.single_eq_of_ne hq, mul_zero]
  rw [hzero, map_zero, Pi.zero_apply, Pi.zero_apply]

private lemma norm_pseudoFourierMode_eq' (N : ℕ) (ω : ℤ) (p : ZMod N × Fin 2) :
    ‖pseudoFourierMode N ω p‖ = (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [pseudoFourierMode_apply, pseudoFourierRawMode_apply, norm_div,
    show Complex.I * (ω : ℂ) * (pseudoFourierNodeCoord N p : ℂ) =
      (((ω : ℝ) * pseudoFourierNodeCoord N p : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.sqrt_pos.mpr (by positivity)), one_div]

/-- Spectral low-pass post-processing recovers sixth-order `O(h^6)` convergence at `c = -4 / 13`
for the 1D semi-discrete periodic BFD heat solution. -/
theorem bfdSpectralLowPass1D_optimal_sixth_order (ω : ℤ) {t : ℝ} (ht : 0 < t) :
    (fun N : ℕ ↦ ‖bfdSpectralLowPass1D (N + 1) (pseudoFourierModeSol (N + 1) (-4 / 13) ω t) -
      Complex.exp (-((ω : ℝ) ^ 2 * t : ℂ)) • pseudoFourierMode (N + 1) ω‖)
      =O[atTop] (fun N ↦ bfdStep (N + 1) ^ 6) := by
  obtain ⟨_, A, B, hdecomp, hA, _⟩ := pseudoFourierModeSol_optimal_fifth_order_any ω ht
  obtain ⟨C, hC⟩ := (hA.comp_tendsto (tendsto_add_atTop_nat 1)).bound
  refine IsBigO.of_bound (max C 0 * (Real.sqrt (2 * Real.pi))⁻¹) ?_
  filter_upwards [hC, eventually_ge_atTop (2 * ω.natAbs)] with N hCN hN
  have hω_abs : |ω| = (ω.natAbs : ℤ) := (Int.natCast_natAbs ω).symm
  have hsol : pseudoFourierModeSol (N + 1) (-4 / 13) ω t =
      A (N + 1) • pseudoFourierMode (N + 1) ω +
        B (N + 1) • pseudoFourierMode (N + 1) (bfdPartnerFreq (N + 1) ω) := by
    ext p; exact congrFun (hdecomp (N + 1) (by omega)) p
  have hfilt : bfdSpectralLowPass1D (N + 1) (pseudoFourierModeSol (N + 1) (-4 / 13) ω t) =
      A (N + 1) • pseudoFourierMode (N + 1) ω := by
    rw [hsol, map_add, map_smul, map_smul,
      bfdSpectralLowPass1D_pseudoFourierMode_of_le (N + 1) (by omega),
      bfdSpectralLowPass1D_partner_eq_zero (N + 1) (by omega), smul_zero, add_zero]
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), pi_norm_le_iff_of_nonneg (by positivity)]
  intro p
  rw [hfilt, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← sub_mul,
    norm_mul, norm_pseudoFourierMode_eq' (N + 1) ω p]
  dsimp only [Function.comp_def] at hCN
  have hCN' := hCN.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))
  calc ‖A (N + 1) - Complex.exp (-((ω : ℝ) ^ 2 * t : ℂ))‖ * (Real.sqrt (2 * Real.pi))⁻¹
      ≤ (max C 0 * ‖bfdStep (N + 1) ^ 6‖) * (Real.sqrt (2 * Real.pi))⁻¹ :=
        mul_le_mul_of_nonneg_right hCN' (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = max C 0 * (Real.sqrt (2 * Real.pi))⁻¹ * ‖bfdStep (N + 1) ^ 6‖ := by ring

/-- Two-dimensional periodic spectral low-pass filter on
`(ZMod N × Fin 2) × (ZMod N × Fin 2) → ℂ`, zeroing every 2D Fourier mode `(q₁, q₂)` with
`|q₁| > N / 2` or `|q₂| > N / 2`. -/
noncomputable def bfdSpectralLowPass2D (N : ℕ) [NeZero N] :
    ((ZMod N × Fin 2) × (ZMod N × Fin 2) → ℂ) →ₗ[ℂ]
      ((ZMod N × Fin 2) × (ZMod N × Fin 2) → ℂ) :=
  let dft2N := @ZMod.dft2D (2 * N) (2 * N) ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne N)⟩
    ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne N)⟩ ℂ _ _
  let e2 := Equiv.prodCongr (bfdGridZModEquiv N) (bfdGridZModEquiv N)
  let M : ZMod (2 * N) × ZMod (2 * N) → ℂ := fun q ↦
    if |bfdSignedFreq (2 * N) q.1| ≤ (N / 2 : ℕ) ∧
      |bfdSignedFreq (2 * N) q.2| ≤ (N / 2 : ℕ) then 1 else 0
  { toFun := fun U p ↦ dft2N.symm (fun q ↦ M q * dft2N (fun m ↦ U (e2 m)) q) (e2.symm p)
    map_add' := fun U V ↦ by
      ext p
      exact congrFun (map_add (dft2N.symm.toLinearMap.comp
          ((maskMulLinear M).comp dft2N.toLinearMap))
        (fun m ↦ U (e2 m)) (fun m ↦ V (e2 m))) (e2.symm p)
    map_smul' := fun c U ↦ by
      ext p
      exact congrFun (map_smul (dft2N.symm.toLinearMap.comp
          ((maskMulLinear M).comp dft2N.toLinearMap))
        c (fun m ↦ U (e2 m))) (e2.symm p) }

/-- Definitional formula for `bfdSpectralLowPass2D`. -/
theorem bfdSpectralLowPass2D_def (N : ℕ) [NeZero N]
    (U : (ZMod N × Fin 2) × (ZMod N × Fin 2) → ℂ) :
    let e2 := Equiv.prodCongr (bfdGridZModEquiv N) (bfdGridZModEquiv N)
    bfdSpectralLowPass2D N U = fun p ↦
      (@ZMod.dft2D (2 * N) (2 * N) ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne N)⟩
        ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne N)⟩ ℂ _ _).symm
        (fun q ↦ (if |bfdSignedFreq (2 * N) q.1| ≤ (N / 2 : ℕ) ∧
            |bfdSignedFreq (2 * N) q.2| ≤ (N / 2 : ℕ) then (1 : ℂ) else 0) *
          (@ZMod.dft2D (2 * N) (2 * N) ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne N)⟩
            ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne N)⟩ ℂ _ _ (fun m ↦ U (e2 m))) q)
        (e2.symm p) := by rfl

/-- Pointwise evaluation formula for `bfdSpectralLowPass2D`. -/
@[simp, grind =]
theorem bfdSpectralLowPass2D_apply (N : ℕ) [NeZero N]
    (U : (ZMod N × Fin 2) × (ZMod N × Fin 2) → ℂ)
    (p : (ZMod N × Fin 2) × (ZMod N × Fin 2)) :
    bfdSpectralLowPass2D N U p =
      (@ZMod.dft2D (2 * N) (2 * N) ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne N)⟩
        ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne N)⟩ ℂ _ _).symm
        (fun q ↦ (if |bfdSignedFreq (2 * N) q.1| ≤ (N / 2 : ℕ) ∧
            |bfdSignedFreq (2 * N) q.2| ≤ (N / 2 : ℕ) then (1 : ℂ) else 0) *
          (@ZMod.dft2D (2 * N) (2 * N) ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne N)⟩
            ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne N)⟩ ℂ _ _
            (fun m ↦ U (Equiv.prodCongr (bfdGridZModEquiv N) (bfdGridZModEquiv N) m))) q)
        ((Equiv.prodCongr (bfdGridZModEquiv N) (bfdGridZModEquiv N)).symm p) := by
  rfl

/-- The 2D spectral low-pass filter equals applying `bfdSpectralLowPass1D` along rows and
columns. -/
theorem bfdSpectralLowPass2D_eq_iterated_lowPass1D (N : ℕ) [NeZero N]
    (U : (ZMod N × Fin 2) × (ZMod N × Fin 2) → ℂ) (p₁ p₂ : ZMod N × Fin 2) :
    bfdSpectralLowPass2D N U (p₁, p₂) =
      bfdSpectralLowPass1D N (fun x₁ ↦ bfdSpectralLowPass1D N (fun x₂ ↦ U (x₁, x₂)) p₂) p₁ := by
  have : NeZero (2 * N) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne N)⟩
  let e := bfdGridZModEquiv N
  let mask : ZMod (2 * N) → ℂ := fun q ↦ if |bfdSignedFreq (2 * N) q| ≤ (N / 2 : ℕ) then 1 else 0
  let V : ZMod (2 * N) × ZMod (2 * N) → ℂ := fun m ↦ U (e m.1, e m.2)
  let m₁ := e.symm p₁; let m₂ := e.symm p₂
  have hmask (q₁ q₂ : ZMod (2 * N)) :
      (if |bfdSignedFreq (2 * N) q₁| ≤ (N / 2 : ℕ) ∧
          |bfdSignedFreq (2 * N) q₂| ≤ (N / 2 : ℕ) then (1 : ℂ) else 0) =
        mask q₁ * mask q₂ := by
    dsimp only [mask]
    by_cases h1 : |bfdSignedFreq (2 * N) q₁| ≤ (N / 2 : ℕ) <;>
      by_cases h2 : |bfdSignedFreq (2 * N) q₂| ≤ (N / 2 : ℕ) <;>
      simp only [h1, h2, and_self, and_true, and_false, ite_true, ite_false, mul_one, mul_zero]
  have hdft_inner (q₁ : ZMod (2 * N)) :
      ZMod.dft (fun n₁ ↦ ZMod.dft.symm
        (fun q₂ ↦ mask q₂ * ZMod.dft (fun n₂ ↦ V (n₁, n₂)) q₂) m₂) q₁ =
      ((2 * N : ℕ) : ℂ)⁻¹ * ∑ q₂ : ZMod (2 * N),
        ZMod.stdAddChar (m₂ * q₂) * mask q₂ * ZMod.dft2D V (q₁, q₂) := by
    have hfun : (fun n₁ ↦ ZMod.dft.symm
        (fun q₂ ↦ mask q₂ * ZMod.dft (fun n₂ ↦ V (n₁, n₂)) q₂) m₂) =
        ((2 * N : ℕ) : ℂ)⁻¹ • ∑ q₂ : ZMod (2 * N),
          (ZMod.stdAddChar (m₂ * q₂) * mask q₂) •
            (fun n₁ ↦ ZMod.dft (fun n₂ ↦ V (n₁, n₂)) q₂) := by
      ext n₁; rw [ZMod.invDFT_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      congr 1; refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm q₂ m₂, ← mul_assoc]
    rw [hfun, map_smul, map_sum, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    congr 1; refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, ZMod.dft2D_eq_iterated_dft, mul_assoc]
  rw [bfdSpectralLowPass2D_apply, ZMod.dft2D_symm_apply, bfdSpectralLowPass1D_apply]
  dsimp only [Equiv.prodCongr_apply, Equiv.prodCongr_symm]; simp_rw [bfdSpectralLowPass1D_apply]
  change ((2 * N * (2 * N) : ℕ) : ℂ)⁻¹ • ∑ q : ZMod (2 * N) × ZMod (2 * N),
      (ZMod.stdAddChar (m₁ * q.1) * ZMod.stdAddChar (m₂ * q.2)) •
        ((if |bfdSignedFreq (2 * N) q.1| ≤ (N / 2 : ℕ) ∧
            |bfdSignedFreq (2 * N) q.2| ≤ (N / 2 : ℕ) then (1 : ℂ) else 0) * ZMod.dft2D V q) =
    ZMod.dft.symm (fun q₁ ↦ mask q₁ * ZMod.dft (fun n₁ ↦ ZMod.dft.symm
      (fun q₂ ↦ mask q₂ * ZMod.dft (fun n₂ ↦ V (n₁, n₂)) q₂) m₂) q₁) m₁
  rw [ZMod.invDFT_apply, smul_eq_mul, smul_eq_mul, Fintype.sum_prod_type]
  simp_rw [hdft_inner, smul_eq_mul, hmask]
  rw [show ((2 * N * (2 * N) : ℕ) : ℂ)⁻¹ = ((2 * N : ℕ) : ℂ)⁻¹ * ((2 * N : ℕ) : ℂ)⁻¹ by
    push_cast; ring, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
  rw [mul_comm q₁ m₁, Finset.mul_sum, Finset.mul_sum]; simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun q₂ _ ↦ by ring

/-- Separability of `bfdSpectralLowPass2D` on tensor-product grid functions. -/
theorem bfdSpectralLowPass2D_mul (N : ℕ) [NeZero N] (f g : ZMod N × Fin 2 → ℂ)
    (p : (ZMod N × Fin 2) × (ZMod N × Fin 2)) :
    bfdSpectralLowPass2D N (fun q ↦ f q.1 * g q.2) p =
      bfdSpectralLowPass1D N f p.1 * bfdSpectralLowPass1D N g p.2 := by
  rw [← Prod.eta p, bfdSpectralLowPass2D_eq_iterated_lowPass1D]
  have h1 : ∀ x₁, bfdSpectralLowPass1D N (fun x₂ ↦ f x₁ * g x₂) p.2 =
      bfdSpectralLowPass1D N g p.2 * f x₁ := fun x₁ ↦ by
    change bfdSpectralLowPass1D N (f x₁ • g) p.2 = _
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  simp_rw [h1]
  change bfdSpectralLowPass1D N (bfdSpectralLowPass1D N g p.2 • f) p.1 = _
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Spectral low-pass post-processing recovers sixth-order `O(h^6)` convergence at `c = -4 / 13`
for the 2D semi-discrete periodic BFD heat solution. -/
theorem bfdSpectralLowPass2D_optimal_sixth_order (ω₁ ω₂ : ℤ) {t : ℝ} (ht : 0 < t) :
    (fun N : ℕ ↦ ‖bfdSpectralLowPass2D (N + 1)
        (pseudoFourierModeSol2D (N + 1) (-4 / 13) ω₁ ω₂ t) -
      Complex.exp (-(((ω₁ : ℝ) ^ 2 + (ω₂ : ℝ) ^ 2) * t : ℂ)) •
        pseudoFourierMode2D (N + 1) ω₁ ω₂‖) =O[atTop] (fun N ↦ bfdStep (N + 1) ^ 6) := by
  let F₁ (N : ℕ) := bfdSpectralLowPass1D (N + 1) (pseudoFourierModeSol (N + 1) (-4 / 13) ω₁ t)
  let F₂ (N : ℕ) := bfdSpectralLowPass1D (N + 1) (pseudoFourierModeSol (N + 1) (-4 / 13) ω₂ t)
  let e₁ : ℂ := Complex.exp (-((ω₁ : ℝ) ^ 2 * t : ℂ))
  let e₂ : ℂ := Complex.exp (-((ω₂ : ℝ) ^ 2 * t : ℂ))
  have h1 := bfdSpectralLowPass1D_optimal_sixth_order ω₁ ht
  have h2 := bfdSpectralLowPass1D_optimal_sixth_order ω₂ ht
  have hE : ∀ (k : ℤ) (N : ℕ) (p : ZMod (N + 1) × Fin 2),
      ‖Complex.exp (-((k : ℝ) ^ 2 * t : ℂ)) * pseudoFourierMode (N + 1) k p‖ =
        Real.exp (-((k : ℝ) ^ 2 * t)) * (Real.sqrt (2 * Real.pi))⁻¹ := fun k N p ↦ by
    rw [norm_mul, norm_pseudoFourierMode_eq' (N + 1) k p,
      show -((k : ℝ) ^ 2 * t : ℂ) = ((-((k : ℝ) ^ 2 * t) : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h6_1 : (fun N : ℕ ↦ bfdStep (N + 1) ^ 6) =O[atTop] (fun _ ↦ (1 : ℝ)) := by
    refine IsBigO.of_bound ((2 * Real.pi) ^ 6) (Eventually.of_forall fun N ↦ ?_)
    rw [Real.norm_eq_abs, norm_one, mul_one, abs_pow,
      abs_of_pos (bfdStep_pos (Nat.succ_pos N)), bfdStep_def]
    exact pow_le_pow_left₀ (by positivity)
      (div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos N)) 6
  obtain ⟨C1, hC1⟩ := h1.bound; obtain ⟨C2, hC2⟩ := h2.bound
  obtain ⟨C2b, hC2b⟩ := (h2.trans h6_1).bound
  let K₁ : ℝ := Real.exp (-((ω₁ : ℝ) ^ 2 * t)) * (Real.sqrt (2 * Real.pi))⁻¹
  let K₂ : ℝ := max C2b 0 + Real.exp (-((ω₂ : ℝ) ^ 2 * t)) * (Real.sqrt (2 * Real.pi))⁻¹
  refine IsBigO.of_bound (K₂ * max C1 0 + K₁ * max C2 0) ?_
  filter_upwards [hC1, hC2, hC2b] with N h1N h2N h2bN
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1N h2N h2bN
  rw [norm_one, mul_one] at h2bN
  have h1N' := h1N.trans (mul_le_mul_of_nonneg_right (le_max_left C1 0) (norm_nonneg _))
  have h2N' := h2N.trans (mul_le_mul_of_nonneg_right (le_max_left C2 0) (norm_nonneg _))
  have hF2 : ‖F₂ N‖ ≤ K₂ := by
    have he : ‖e₂ • pseudoFourierMode (N + 1) ω₂‖ ≤
        Real.exp (-((ω₂ : ℝ) ^ 2 * t)) * (Real.sqrt (2 * Real.pi))⁻¹ :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun p ↦ by
        dsimp only [e₂, Pi.smul_apply, smul_eq_mul]; exact (hE ω₂ N p).le
    have htri : ‖F₂ N‖ ≤ ‖F₂ N - e₂ • pseudoFourierMode (N + 1) ω₂‖ +
        ‖e₂ • pseudoFourierMode (N + 1) ω₂‖ := by
      simpa [sub_add_cancel] using norm_add_le (F₂ N - e₂ • pseudoFourierMode (N + 1) ω₂)
        (e₂ • pseudoFourierMode (N + 1) ω₂)
    exact htri.trans (add_le_add (h2bN.trans (le_max_left C2b 0)) he)
  have he12 : e₁ * e₂ = Complex.exp (-(((ω₁ : ℝ) ^ 2 + (ω₂ : ℝ) ^ 2) * t : ℂ)) := by
    dsimp only [e₁, e₂]; rw [← Complex.exp_add]; congr 1; ring
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), pi_norm_le_iff_of_nonneg (by positivity)]
  intro p
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pseudoFourierModeSol2D_def,
    bfdSpectralLowPass2D_mul, pseudoFourierMode2D_apply, ← he12]
  have hrew : F₁ N p.1 * F₂ N p.2 -
      e₁ * e₂ * (pseudoFourierMode (N + 1) ω₁ p.1 * pseudoFourierMode (N + 1) ω₂ p.2) =
      (F₁ N p.1 - e₁ * pseudoFourierMode (N + 1) ω₁ p.1) * F₂ N p.2 +
      (e₁ * pseudoFourierMode (N + 1) ω₁ p.1) *
        (F₂ N p.2 - e₂ * pseudoFourierMode (N + 1) ω₂ p.2) := by ring
  change ‖F₁ N p.1 * F₂ N p.2 - _‖ ≤ _; rw [hrew]
  have hp1 := (norm_le_pi_norm (F₁ N - e₁ • pseudoFourierMode (N + 1) ω₁) p.1).trans h1N'
  have hp2 := (norm_le_pi_norm (F₂ N - e₂ • pseudoFourierMode (N + 1) ω₂) p.2).trans h2N'
  have hF2p : ‖F₂ N p.2‖ ≤ K₂ := (norm_le_pi_norm (F₂ N) p.2).trans hF2
  calc ‖(F₁ N p.1 - e₁ * pseudoFourierMode (N + 1) ω₁ p.1) * F₂ N p.2 +
        (e₁ * pseudoFourierMode (N + 1) ω₁ p.1) *
          (F₂ N p.2 - e₂ * pseudoFourierMode (N + 1) ω₂ p.2)‖
      ≤ ‖F₁ N p.1 - e₁ * pseudoFourierMode (N + 1) ω₁ p.1‖ * ‖F₂ N p.2‖ +
          ‖e₁ * pseudoFourierMode (N + 1) ω₁ p.1‖ *
            ‖F₂ N p.2 - e₂ * pseudoFourierMode (N + 1) ω₂ p.2‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ (max C1 0 * ‖bfdStep (N + 1) ^ 6‖) * K₂ +
          K₁ * (max C2 0 * ‖bfdStep (N + 1) ^ 6‖) := by
        dsimp only [e₁]; rw [hE ω₁ N p.1]
        exact add_le_add (mul_le_mul hp1 hF2p (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left hp2 (by positivity))
    _ = (K₂ * max C1 0 + K₁ * max C2 0) * ‖bfdStep (N + 1) ^ 6‖ := by ring

end SpectralPostProcessing

/-! ### 2. Savitzky–Golay Local Least-Squares Filter (`n = 6, m = 5`) -/

section SavitzkyGolay

/-- Exact integer numerator weights for the `11`-point (`m = 5`), degree-`6` Savitzky–Golay
smoothing filter (`sgWeights65 = sgWeights65Int / 2431`). -/
def sgWeights65Int : Fin 11 → ℤ :=
  ![-28, 161, -308, 28, 784, 1157, 784, 28, -308, 161, -28]

/-- Normalized Savitzky–Golay (`n = 6, m = 5`) filter weights summing to `1`. -/
noncomputable def sgWeights65 (k : Fin 11) : ℝ := (sgWeights65Int k : ℝ) / 2431

/-- Definitional formula for `sgWeights65`. -/
theorem sgWeights65_def :
    sgWeights65 = fun k : Fin 11 ↦ (sgWeights65Int k : ℝ) / 2431 := by rfl

/-- Pointwise evaluation formula for `sgWeights65`. -/
@[simp, grind =]
theorem sgWeights65_apply (k : Fin 11) : sgWeights65 k = (sgWeights65Int k : ℝ) / 2431 := by rfl

/-- Eleven-point Savitzky–Golay filter (`n = 6, m = 5`) evaluated at the center node. -/
noncomputable def sgFilter65 (w : Fin 11 → ℝ) : ℝ := ∑ k : Fin 11, sgWeights65 k * w k

/-- Definitional formula for `sgFilter65`. -/
theorem sgFilter65_def :
    sgFilter65 = fun w : Fin 11 → ℝ ↦ ∑ k : Fin 11, sgWeights65 k * w k := by rfl

/-- Pointwise evaluation formula for `sgFilter65`. -/
@[simp, grind =]
theorem sgFilter65_apply (w : Fin 11 → ℝ) :
    sgFilter65 w = ∑ k : Fin 11, sgWeights65 k * w k := by rfl

/-- Integer Vandermonde design matrix for the `n = 6, m = 5` Savitzky–Golay filter. -/
def sgDesignInt : Matrix (Fin 11) (Fin 7) ℤ :=
  Matrix.of fun i d ↦ ((i : ℤ) - 5) ^ (d : ℕ)

/-- Exact integer normal-equation solution vector (`437580 * u`) for `sgWeights65`. -/
def sgNormalInt : Fin 7 → ℤ := ![208260, 0, -73157, 0, 6160, 0, -143]

private lemma sg_normal_int :
    (sgDesignIntᵀ * sgDesignInt) *ᵥ sgNormalInt = 437580 • Pi.single 0 1 := by decide

private lemma sg_weights_int :
    sgDesignInt *ᵥ sgNormalInt = 180 • sgWeights65Int := by decide

/-- Normal-equation identity `(Vᵀ * V) *ᵥ u = e₀` and `sgWeights65 = V *ᵥ u` for the
`n = 6, m = 5` Savitzky–Golay Vandermonde design matrix `V`. -/
theorem sgWeights65_normal_eq :
    let V : Matrix (Fin 11) (Fin 7) ℝ := Matrix.of fun i d ↦ ((i : ℝ) - 5) ^ (d : ℕ)
    let u : Fin 7 → ℝ := fun d ↦ (sgNormalInt d : ℝ) / 437580
    (Vᵀ * V) *ᵥ u = Pi.single 0 1 ∧ sgWeights65 = V *ᵥ u := by
  intro V u
  have hcastV : V = sgDesignInt.map Int.cast := by ext i d; simp [V, sgDesignInt]
  constructor
  · ext d
    have hi := congrArg (fun f : Fin 7 → ℤ ↦ ((f d : ℤ) : ℝ) / 437580) sg_normal_int
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, nsmul_eq_mul, Int.cast_sum, Int.cast_mul,
      Int.cast_natCast, Matrix.mul_apply, Matrix.transpose_apply] at hi
    rw [Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num)] at hi
    have hpi : ((Pi.single 0 1 : Fin 7 → ℤ) d : ℝ) = (Pi.single 0 1 : Fin 7 → ℝ) d := by
      by_cases hd : d = 0 <;> simp [hd]
    rw [hpi] at hi; rw [← hi]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, hcastV,
      Matrix.map_apply, u, Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  · ext k
    have hi := congrArg (fun f : Fin 11 → ℤ ↦ ((f k : ℤ) : ℝ) / 437580) sg_weights_int
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, nsmul_eq_mul, Int.cast_sum, Int.cast_mul,
      Int.cast_natCast, Finset.sum_div] at hi
    rw [Matrix.mulVec, dotProduct, sgWeights65_apply]
    calc (sgWeights65Int k : ℝ) / 2431 = ((180 : ℝ) * (sgWeights65Int k : ℝ)) / 437580 := by ring
      _ = ∑ d : Fin 7, (sgDesignInt k d : ℝ) * (sgNormalInt d : ℝ) / 437580 := hi.symm
      _ = ∑ d : Fin 7, V k d * u d := Finset.sum_congr rfl fun d _ ↦ by
          rw [hcastV, Matrix.map_apply]; dsimp only [u]; ring

private lemma sgWeights65_moment (d : Fin 7) :
    ∑ k : Fin 11, sgWeights65 k * ((k : ℝ) - 5) ^ (d : ℕ) = if d = 0 then 1 else 0 := by
  let V : Matrix (Fin 11) (Fin 7) ℝ := Matrix.of fun i d ↦ ((i : ℝ) - 5) ^ (d : ℕ)
  obtain ⟨hnorm, hw⟩ := sgWeights65_normal_eq
  have hVt : Vᵀ *ᵥ sgWeights65 = Pi.single 0 1 := by rw [hw, mulVec_mulVec]; exact hnorm
  have hs : (Pi.single 0 1 : Fin 7 → ℝ) d = if d = 0 then 1 else 0 := by
    by_cases h : d = 0 <;> simp [h]
  simpa [mulVec, dotProduct, V, mul_comm, hs] using congrFun hVt d

/-- Minimum-$\ell^2$-norm optimality: `sgWeights65` uniquely minimizes `∑ k, w k ^ 2` among all
`11`-point weights reproducing degree-`≤ 6` evaluation at the center node. -/
theorem sgWeights65_min_norm (w : Fin 11 → ℝ)
    (hw : ∀ d : Fin 7, ∑ k : Fin 11, w k * ((k : ℝ) - 5) ^ (d : ℕ) = if d = 0 then 1 else 0) :
    ∑ k : Fin 11, sgWeights65 k ^ 2 ≤ ∑ k : Fin 11, w k ^ 2 ∧
      (∑ k : Fin 11, sgWeights65 k ^ 2 = ∑ k : Fin 11, w k ^ 2 ↔ w = sgWeights65) := by
  let V : Matrix (Fin 11) (Fin 7) ℝ := Matrix.of fun i d ↦ ((i : ℝ) - 5) ^ (d : ℕ)
  let u : Fin 7 → ℝ := fun d ↦ (sgNormalInt d : ℝ) / 437580
  obtain ⟨_, hwu⟩ := sgWeights65_normal_eq
  have horth : ∑ k : Fin 11, (w k - sgWeights65 k) * sgWeights65 k = 0 := by
    have hV : ∀ d : Fin 7, ∑ k : Fin 11, (w k - sgWeights65 k) * V k d = 0 := fun d ↦ by
      simp only [sub_mul, Finset.sum_sub_distrib, V, Matrix.of_apply, hw d,
        sgWeights65_moment d, sub_self]
    have hdot : ∑ k : Fin 11, (w k - sgWeights65 k) * (V *ᵥ u) k = 0 := by
      simp only [mulVec, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      rw [show ∑ k : Fin 11, (w k - sgWeights65 k) * (V k d * u d) =
          (∑ k : Fin 11, (w k - sgWeights65 k) * V k d) * u d from by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring, hV d, zero_mul]
    rwa [← hwu] at hdot
  have hpyth : ∑ k : Fin 11, w k ^ 2 =
      ∑ k : Fin 11, sgWeights65 k ^ 2 + ∑ k : Fin 11, (w k - sgWeights65 k) ^ 2 := by
    have h1 : ∀ k : Fin 11, w k ^ 2 = sgWeights65 k ^ 2 + (w k - sgWeights65 k) ^ 2 +
        2 * ((w k - sgWeights65 k) * sgWeights65 k) := fun k ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, horth, mul_zero, add_zero]
  have hnonneg : 0 ≤ ∑ k : Fin 11, (w k - sgWeights65 k) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  refine ⟨by linarith, ?_⟩
  rw [hpyth, left_eq_add,
    Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg (w k - sgWeights65 k))]
  exact ⟨fun hz ↦ funext fun k ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (hz k (Finset.mem_univ k))),
    fun hweq k _ ↦ by subst hweq; simp⟩

private lemma poly_eval_sum_range {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n) (x : ℝ) :
    p.eval x = ∑ d : Fin (n + 1), p.coeff d * x ^ (d : ℕ) := by
  have hsum : p = ∑ d : Fin (n + 1), Polynomial.C (p.coeff d) * Polynomial.X ^ (d : ℕ) := by
    rw [Fin.sum_univ_eq_sum_range (fun d : ℕ ↦ Polynomial.C (p.coeff d) * Polynomial.X ^ d)
      (n + 1)]
    exact Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)
  have h1 := congrArg (fun r : ℝ[X] ↦ r.eval x) hsum
  rw [h1, ← Polynomial.coe_evalRingHom x, map_sum]; simp

private lemma natDegree_comp_affine_le {p : ℝ[X]} {n : ℕ} (hp : p.natDegree ≤ n) (x₀ δ : ℝ) :
    (p.comp (Polynomial.C x₀ + Polynomial.C δ * Polynomial.X)).natDegree ≤ n := by
  refine Polynomial.natDegree_comp_le.trans ?_
  have hX : (Polynomial.C δ * Polynomial.X).natDegree ≤ 1 := by
    simpa using Polynomial.natDegree_C_mul_X_pow_le δ 1
  have hlin : (Polynomial.C x₀ + Polynomial.C δ * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (by simp [Polynomial.natDegree_C, hX])
  nlinarith

private lemma eval_comp_affine (p : ℝ[X]) (x₀ δ t : ℝ) :
    (p.comp (Polynomial.C x₀ + Polynomial.C δ * Polynomial.X)).eval t = p.eval (x₀ + t * δ) := by
  rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, mul_comm δ t]

/-- Exactness of the `n = 6, m = 5` Savitzky–Golay filter on polynomials of degree `≤ 6` over any
equispaced stencil `x₀ + (k - 5) * δ`. -/
theorem sgFilter65_exact_polynomial {p : ℝ[X]} (hp : p.natDegree ≤ 6) (x₀ δ : ℝ) :
    sgFilter65 (fun k ↦ p.eval (x₀ + ((k : ℝ) - 5) * δ)) = p.eval x₀ := by
  let q : ℝ[X] := p.comp (Polynomial.C x₀ + Polynomial.C δ * Polynomial.X)
  have hq_deg : q.natDegree ≤ 6 := natDegree_comp_affine_le hp x₀ δ
  have heval : ∀ k : Fin 11, p.eval (x₀ + ((k : ℝ) - 5) * δ) =
      ∑ d : Fin 7, q.coeff d * ((k : ℝ) - 5) ^ (d : ℕ) := fun k ↦ by
    rw [← eval_comp_affine p x₀ δ ((k : ℝ) - 5), poly_eval_sum_range hq_deg]
  have h0 : p.eval x₀ = q.coeff 0 := by
    rw [show x₀ = x₀ + 0 * δ by ring, ← eval_comp_affine p x₀ δ 0]
    change q.eval 0 = q.coeff 0
    rw [poly_eval_sum_range hq_deg, Finset.sum_eq_single (0 : Fin 7)]
    · simp
    · intro d _ hd; rw [zero_pow (Fin.val_ne_of_ne hd), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [sgFilter65_apply]; simp_rw [heval, Finset.mul_sum]
  rw [Finset.sum_comm, h0, Finset.sum_eq_single (0 : Fin 7)]
  · have hm0 : ∑ k : Fin 11, sgWeights65 k * ((k : ℝ) - 5) ^ (0 : ℕ) = 1 := by
      simpa using sgWeights65_moment 0
    rw [Fin.val_zero, show ∑ k : Fin 11, sgWeights65 k * (q.coeff 0 * ((k : ℝ) - 5) ^ 0) =
        (∑ k : Fin 11, sgWeights65 k * ((k : ℝ) - 5) ^ 0) * q.coeff 0 from by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring, hm0, one_mul]
  · intro d _ hd
    rw [show ∑ k : Fin 11, sgWeights65 k * (q.coeff d * ((k : ℝ) - 5) ^ (d : ℕ)) =
        q.coeff d * ∑ k : Fin 11, sgWeights65 k * ((k : ℝ) - 5) ^ (d : ℕ) from by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring,
      sgWeights65_moment d, ite_eq_right_iff.mpr (fun h ↦ absurd h hd), mul_zero]
  · intro h0'; exact absurd (Finset.mem_univ _) h0'

/-- Alternating high-frequency response of `sgWeights65`: the Nyquist mode `(-1)^k` is damped
by `-639 / 2431 ≠ 0`, explaining why Savitzky–Golay reduces error amplitude without annihilating
high-frequency oscillations. -/
theorem sgWeights65_alternating_response :
    ∑ k : Fin 11, sgWeights65 k * (-1 : ℝ) ^ (k : ℕ) = -639 / 2431 := by
  have hint : ∑ k : Fin 11, sgWeights65Int k * (-1 : ℤ) ^ (k : ℕ) = -639 := by decide
  have hcast := congrArg (fun z : ℤ ↦ (z : ℝ) / 2431) hint
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Finset.sum_div] at hcast
  rw [show (-639 / 2431 : ℝ) = -((639 : ℤ) : ℝ) / 2431 by norm_num, ← hcast]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [sgWeights65_apply]; ring

end SavitzkyGolay

/-! ### 3. 12-Node `(7, 5)` Smooth-Oscillatory Filter Matrix & Decomposition -/

section SmoothOscillatoryFilter

/-- Integer numerator matrix (`1024 * smoothOscFilterMatrix`) for the `12`-node `(7, 5)`
smooth-oscillatory interpolation filter. -/
def smoothOscFilterInt : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of
    ![![743, 1155, -1155, -1155, 2310, 462, -2310, 330, 1155, -385, -231, 105],
      ![105, 533, 735, -105, -630, 210, 462, -210, -195, 105, 35, -21],
      ![-21, 147, 617, 525, -210, -210, 210, 42, -105, 15, 21, -7],
      ![-7, -7, 175, 547, 490, -70, -210, 70, 77, -35, -13, 7],
      ![7, -21, -35, 245, 582, 350, -70, -70, 35, 7, -7, 1],
      ![1, 5, -25, -25, 250, 562, 350, -50, -75, 25, 11, -5],
      ![-5, 11, 25, -75, -50, 350, 562, 250, -25, -25, 5, 1],
      ![1, -7, 7, 35, -70, -70, 350, 582, 245, -35, -21, 7],
      ![7, -13, -35, 77, 70, -210, -70, 490, 547, 175, -7, -7],
      ![-7, 21, 15, -105, 42, 210, -210, -210, 525, 617, 147, -21],
      ![-21, 35, 105, -195, -210, 462, 210, -630, -105, 735, 533, 105],
      ![105, -231, -385, 1155, 330, -2310, 462, 2310, -1155, -1155, 1155, 743]]

/-- Integer `(7, 5)` smooth-oscillatory Vandermonde-type basis matrix `M₁₂` on `Fin 12`:
columns `0..6` are `m^d`, and columns `7..11` are `(-1)^m * m^(d - 7)`. -/
def smoothOscBasisInt : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun m d ↦
    if d.1 < 7 then (m.1 : ℤ) ^ d.1 else (-1 : ℤ) ^ m.1 * (m.1 : ℤ) ^ (d.1 - 7)

/-- Exact scaled integer inverse `46080 * M₁₂⁻¹` of `smoothOscBasisInt`. -/
def smoothOscInvInt : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of
    ![![33435, 51975, -51975, -51975, 103950, 20790, -103950, 14850, 51975, -17325, -10395, 4725],
      ![-49668, -31410, 174420, 43770, -291240, 24300, 272040, -79020, -131220, 55590, 25668,
        -13230],
      ![27323, 1537, -119575, 14755, 216590, -61430, -202670, 83270, 97255, -48955, -18923,
        10823],
      ![-7320, 2460, 34920, -14220, -66960, 31800, 64560, -34680, -31320, 18540, 6120, -3900],
      ![1025, -635, -5065, 3235, 10010, -6590, -9890, 6710, 4885, -3415, -965, 695],
      ![-72, 60, 360, -300, -720, 600, 720, -600, -360, 300, 72, -60],
      ![2, -2, -10, 10, 20, -20, -20, 20, 10, -10, -2, 2],
      ![12645, -51975, 51975, 51975, -103950, -20790,
        103950, -14850, -51975, 17325, 10395, -4725],
      ![-10620, 39090, -20820, -82170, 99240, 52500, -118440, 2220, 64020, -17190, -13380, 5550],
      ![3045, -10305, 1815, 29085, -26190, -26250, 40110, 4410, -24135, 5115, 5355, -2055],
      ![-360, 1140, 120, -3780, 2640, 4200, -5040, -1320, 3480, -540, -840, 300],
      ![15, -45, -15, 165, -90, -210, 210, 90, -165, 15, 45, -15]]

/-- `12 × 12` local `(7, 5)` smooth-oscillatory filter matrix projecting onto degree-`≤ 6`
polynomials while annihilating `(-1)^m * q(m)` for `deg q ≤ 4`. -/
noncomputable def smoothOscFilterMatrix : Matrix (Fin 12) (Fin 12) ℝ :=
  (1 / 1024 : ℝ) • smoothOscFilterInt.map Int.cast

/-- Definitional formula for `smoothOscFilterMatrix`. -/
theorem smoothOscFilterMatrix_def :
    smoothOscFilterMatrix = (1 / 1024 : ℝ) • smoothOscFilterInt.map Int.cast := by rfl

/-- Pointwise entry formula for `smoothOscFilterMatrix`. -/
@[simp, grind =]
theorem smoothOscFilterMatrix_apply (i j : Fin 12) :
    smoothOscFilterMatrix i j = (smoothOscFilterInt i j : ℝ) / 1024 := by
  simp [smoothOscFilterMatrix, div_eq_inv_mul]

private lemma smoothOsc_mul_inv_int :
    smoothOscBasisInt * smoothOscInvInt = 46080 • (1 : Matrix (Fin 12) (Fin 12) ℤ) := by decide

private lemma smoothOsc_inv_mul_int :
    smoothOscInvInt * smoothOscBasisInt = 46080 • (1 : Matrix (Fin 12) (Fin 12) ℤ) := by decide

private lemma smoothOsc_filter_mul_basis_int :
    smoothOscFilterInt * smoothOscBasisInt =
      Matrix.of (fun m d ↦ if d.1 < 7 then 1024 * smoothOscBasisInt m d else 0) := by decide

private lemma smoothOsc_filter_symm_int :
    Matrix.of (fun i j : Fin 12 ↦ smoothOscFilterInt i.rev j.rev) =
      smoothOscFilterInt := by decide

private lemma smoothOsc_row_l1_interior_int :
    (∑ j : Fin 12, |smoothOscFilterInt 5 j| = 1384) ∧
      (∑ j : Fin 12, |smoothOscFilterInt 6 j| = 1384) := by decide

private lemma smoothOsc_row_l1_le_int :
    ∀ i : Fin 12, ∑ j : Fin 12, |smoothOscFilterInt i j| ≤ 11496 := by decide

private lemma smoothOsc_x7_err_int :
    |(smoothOscFilterInt *ᵥ fun m : Fin 12 ↦ (m.1 : ℤ) ^ 7) 5 - 1024 * (5 : ℤ) ^ 7| = 403200 ∧
      |(smoothOscFilterInt *ᵥ fun m : Fin 12 ↦ (m.1 : ℤ) ^ 7) 0 - 1024 * (0 : ℤ) ^ 7| =
        13305600 := by decide

private lemma matrix_mul_int_div_eq_one {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) (c : ℕ)
    (hc : (c : ℝ) ≠ 0) (hab : A * B = c • (1 : Matrix (Fin n) (Fin n) ℤ)) :
    (A.map Int.cast : Matrix (Fin n) (Fin n) ℝ) * ((1 / (c : ℝ)) • B.map Int.cast) = 1 := by
  ext i j
  have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ ↦ ((M i j : ℤ) : ℝ) / (c : ℝ)) hab
  simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Matrix.smul_apply, nsmul_eq_mul,
    Int.cast_natCast, Matrix.one_apply] at hij
  have hlhs : ((A.map Int.cast : Matrix (Fin n) (Fin n) ℝ) *
      ((1 / (c : ℝ)) • (B.map Int.cast : Matrix (Fin n) (Fin n) ℝ))) i j =
      (∑ k : Fin n, (A i k : ℝ) * (B k j : ℝ)) / (c : ℝ) := by
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hlhs, Matrix.one_apply]
  by_cases h : i = j
  · simp only [h, ↓reduceIte, Int.cast_one] at hij ⊢; rw [hij, mul_one, div_self hc]
  · simp only [h, ↓reduceIte, Int.cast_zero] at hij ⊢; rw [hij, mul_zero, zero_div]

private lemma sum_fin_pow_coeff_eq {n : ℕ} (v : Fin n → ℝ) (d : Fin n) :
    (∑ b : Fin n, Polynomial.C (v b) * Polynomial.X ^ (b : ℕ)).coeff d.1 = v d := by
  rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single d]
  · simp [Polynomial.lcoeff_apply]
  · intro b _ hbd; simp [Polynomial.lcoeff_apply, Fin.val_ne_of_ne hbd.symm]
  · intro hd'; exact absurd (Finset.mem_univ _) hd'

private lemma natDegree_sum_fin_le {n : ℕ} (v : Fin (n + 1) → ℝ) :
    (∑ d : Fin (n + 1), Polynomial.C (v d) * Polynomial.X ^ (d : ℕ)).natDegree ≤ n := by
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  exact ⟨by omega, fun d _ ↦ (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)⟩

/-- Existence and uniqueness of the `(7, 5)` smooth-oscillatory decomposition on `12` nodes:
every `f : Fin 12 → ℝ` uniquely decomposes as `p(m) + (-1)^m q(m)` with `deg p ≤ 6`,
`deg q ≤ 4`. -/
theorem smoothOsc_decomp_exists_unique (f : Fin 12 → ℝ) :
    ∃! pq : ℝ[X] × ℝ[X], pq.1.natDegree ≤ 6 ∧ pq.2.natDegree ≤ 4 ∧
      ∀ m : Fin 12, f m = pq.1.eval (m : ℝ) + (-1 : ℝ) ^ (m : ℕ) * pq.2.eval (m : ℝ) := by
  let M : Matrix (Fin 12) (Fin 12) ℝ := smoothOscBasisInt.map Int.cast
  let Minv : Matrix (Fin 12) (Fin 12) ℝ := (1 / 46080 : ℝ) • smoothOscInvInt.map Int.cast
  have hM_mul : M * Minv = 1 := by
    simpa [M, Minv] using matrix_mul_int_div_eq_one smoothOscBasisInt smoothOscInvInt 46080
      (by norm_num) smoothOsc_mul_inv_int
  have hMinv_mul : Minv * M = 1 := by
    rw [show Minv * M = ((1 / 46080 : ℝ) • smoothOscInvInt.map Int.cast) * M from rfl,
      Matrix.smul_mul, ← Matrix.mul_smul]
    simpa [M] using matrix_mul_int_div_eq_one smoothOscInvInt smoothOscBasisInt 46080
      (by norm_num) smoothOsc_inv_mul_int
  have hMc_eval : ∀ (p q : ℝ[X]), p.natDegree ≤ 6 → q.natDegree ≤ 4 →
      let c : Fin 12 → ℝ := fun d ↦ if d.1 < 7 then p.coeff d.1 else q.coeff (d.1 - 7)
      ∀ m : Fin 12, p.eval (m : ℝ) + (-1 : ℝ) ^ (m : ℕ) * q.eval (m : ℝ) = (M *ᵥ c) m := by
    intro p q hp hq c m
    rw [poly_eval_sum_range hp, poly_eval_sum_range hq, Matrix.mulVec, dotProduct]
    have h12 : ∑ d : Fin 12, M m d * c d = ∑ d ∈ Finset.range 12,
        if d < 7 then p.coeff d * (m.1 : ℝ) ^ d
        else (-1 : ℝ) ^ m.1 * (q.coeff (d - 7) * (m.1 : ℝ) ^ (d - 7)) := by
      rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun d _ ↦ ?_
      dsimp only [M, c, Matrix.map_apply, smoothOscBasisInt, Matrix.of_apply]
      by_cases hd : d.1 < 7 <;> simp [hd] <;> ring
    have h7 := Fin.sum_univ_eq_sum_range (fun d : ℕ ↦ p.coeff d * (m.1 : ℝ) ^ d) 7
    have h5 := Fin.sum_univ_eq_sum_range (fun d : ℕ ↦ q.coeff d * (m.1 : ℝ) ^ d) 5
    have hsplit : (∑ d ∈ Finset.range (7 + 5), if d < 7 then p.coeff d * (m.1 : ℝ) ^ d
          else (-1 : ℝ) ^ m.1 * (q.coeff (d - 7) * (m.1 : ℝ) ^ (d - 7))) =
        (∑ d ∈ Finset.range 7, p.coeff d * (m.1 : ℝ) ^ d) +
          ∑ d ∈ Finset.range 5, (-1 : ℝ) ^ m.1 * (q.coeff d * (m.1 : ℝ) ^ d) := by
      rw [Finset.sum_range_add]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun d hd ↦ ?_)
        (Finset.sum_congr rfl fun d _ ↦ ?_)
      · exact ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hd) h
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), Nat.add_sub_cancel_left]
    rw [h12, h7, h5, Finset.mul_sum, ← hsplit]
  let c₀ : Fin 12 → ℝ := Minv *ᵥ f
  let p₀ : ℝ[X] := ∑ d : Fin 7, Polynomial.C (c₀ ⟨d.1, by omega⟩) * Polynomial.X ^ (d : ℕ)
  let q₀ : ℝ[X] := ∑ d : Fin 5, Polynomial.C (c₀ ⟨7 + d.1, by omega⟩) * Polynomial.X ^ (d : ℕ)
  have hp₀_deg : p₀.natDegree ≤ 6 := natDegree_sum_fin_le _
  have hq₀_deg : q₀.natDegree ≤ 4 := natDegree_sum_fin_le _
  have hp₀_coeff (d : Fin 7) : p₀.coeff d.1 = c₀ ⟨d.1, by omega⟩ := sum_fin_pow_coeff_eq _ d
  have hq₀_coeff (d : Fin 5) : q₀.coeff d.1 = c₀ ⟨7 + d.1, by omega⟩ := sum_fin_pow_coeff_eq _ d
  have hc₀_eq : (fun d : Fin 12 ↦ if d.1 < 7 then p₀.coeff d.1 else q₀.coeff (d.1 - 7)) = c₀ := by
    ext d; by_cases hd : d.1 < 7
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hd h)]; exact hp₀_coeff ⟨d.1, hd⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd), hq₀_coeff ⟨d.1 - 7, by omega⟩]
      congr 1; ext; dsimp; omega
  refine ⟨(p₀, q₀), ⟨hp₀_deg, hq₀_deg, fun m ↦ ?_⟩, ?_⟩
  · rw [hMc_eval p₀ q₀ hp₀_deg hq₀_deg m, hc₀_eq]
    have hMc : M *ᵥ c₀ = f := by dsimp only [c₀]; rw [mulVec_mulVec, hM_mul, one_mulVec]
    exact (congrFun hMc m).symm
  · rintro ⟨p, q⟩ ⟨hp, hq, heval⟩; dsimp only at hp hq heval
    let cp : Fin 12 → ℝ := fun d ↦ if d.1 < 7 then p.coeff d.1 else q.coeff (d.1 - 7)
    have hMcp : M *ᵥ cp = f := by ext m; rw [← hMc_eval p q hp hq m, ← heval m]
    have hcp_eq : cp = c₀ := by
      calc cp = (Minv * M) *ᵥ cp := by rw [hMinv_mul, one_mulVec]
        _ = Minv *ᵥ f := by rw [← mulVec_mulVec, hMcp]
    ext1 <;> ext n
    · rcases lt_or_ge n 7 with hn | hn
      · have h1 := congrFun hcp_eq ⟨n, by omega⟩
        dsimp [cp] at h1; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn h)] at h1
        exact h1.trans (hp₀_coeff ⟨n, hn⟩).symm
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p₀.natDegree < n)]
    · rcases lt_or_ge n 5 with hn | hn
      · have h1 := congrFun hcp_eq ⟨7 + n, by omega⟩
        dsimp [cp] at h1
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : ¬ (7 + n < 7)))] at h1
        simp only [Nat.add_sub_cancel_left] at h1; exact h1.trans (hq₀_coeff ⟨n, hn⟩).symm
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < n),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q₀.natDegree < n)]

/-- Exact reproduction of degree-`≤ 6` polynomials and annihilation of alternating degree-`≤ 4`
polynomial perturbations by `smoothOscFilterMatrix` on any equispaced stencil `x₀ + m * δ`. -/
theorem smoothOscFilterMatrix_spec {p q : ℝ[X]} (hp : p.natDegree ≤ 6) (hq : q.natDegree ≤ 4)
    (x₀ δ : ℝ) :
    (smoothOscFilterMatrix *ᵥ fun m : Fin 12 ↦
      p.eval (x₀ + (m : ℝ) * δ) + (-1 : ℝ) ^ (m : ℕ) * q.eval (x₀ + (m : ℝ) * δ)) =
      fun m : Fin 12 ↦ p.eval (x₀ + (m : ℝ) * δ) := by
  let p' : ℝ[X] := p.comp (Polynomial.C x₀ + Polynomial.C δ * Polynomial.X)
  let q' : ℝ[X] := q.comp (Polynomial.C x₀ + Polynomial.C δ * Polynomial.X)
  have hp'_deg : p'.natDegree ≤ 6 := natDegree_comp_affine_le hp x₀ δ
  have hq'_deg : q'.natDegree ≤ 4 := natDegree_comp_affine_le hq x₀ δ
  simp_rw [← eval_comp_affine p x₀ δ, ← eval_comp_affine q x₀ δ]
  change (smoothOscFilterMatrix *ᵥ fun m : Fin 12 ↦
    p'.eval (m : ℝ) + (-1 : ℝ) ^ (m : ℕ) * q'.eval (m : ℝ)) = fun m : Fin 12 ↦ p'.eval (m : ℝ)
  simp_rw [poly_eval_sum_range hp'_deg, poly_eval_sum_range hq'_deg]
  have hbasis : ∀ (d i : Fin 12),
      (smoothOscFilterMatrix *ᵥ fun m : Fin 12 ↦ (smoothOscBasisInt m d : ℝ)) i =
        if d.1 < 7 then (smoothOscBasisInt i d : ℝ) else 0 := fun d i ↦ by
    have h0 := congrArg (fun A : Matrix (Fin 12) (Fin 12) ℤ ↦ ((A i d : ℤ) : ℝ) / 1024)
      smoothOsc_filter_mul_basis_int
    simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Matrix.of_apply] at h0
    rw [Matrix.mulVec, dotProduct,
      show ∑ m : Fin 12, smoothOscFilterMatrix i m * (smoothOscBasisInt m d : ℝ) =
        (∑ m : Fin 12, (smoothOscFilterInt i m : ℝ) * (smoothOscBasisInt m d : ℝ)) / 1024 from by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun m _ ↦ by
            rw [smoothOscFilterMatrix_apply]; ring, h0]
    split_ifs with hd
    · push_cast; ring
    · simp
  ext i; rw [Matrix.mulVec, dotProduct]
  have hrow : ∀ m : Fin 12,
      (∑ d : Fin 7, p'.coeff d * (m : ℝ) ^ (d : ℕ)) +
        (-1 : ℝ) ^ (m : ℕ) * ∑ d : Fin 5, q'.coeff d * (m : ℝ) ^ (d : ℕ) =
      (∑ d : Fin 7, p'.coeff d * (smoothOscBasisInt m ⟨d.1, by omega⟩ : ℝ)) +
        ∑ d : Fin 5, q'.coeff d * (smoothOscBasisInt m ⟨7 + d.1, by omega⟩ : ℝ) := fun m ↦ by
    rw [Finset.mul_sum]; congr 1
    · exact Finset.sum_congr rfl fun d _ ↦ by simp [smoothOscBasisInt, d.isLt]
    · exact Finset.sum_congr rfl fun d _ ↦ by
        simp [smoothOscBasisInt, show ¬ (7 + d.1 < 7) by omega]; ring
  simp_rw [hrow, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  conv_lhs => arg 1; rw [Finset.sum_comm]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  have hp_sum : ∑ d : Fin 7, ∑ m : Fin 12,
      smoothOscFilterMatrix i m * (p'.coeff d * (smoothOscBasisInt m ⟨d.1, by omega⟩ : ℝ)) =
      ∑ d : Fin 7, p'.coeff d * (i : ℝ) ^ (d : ℕ) :=
    Finset.sum_congr rfl fun d _ ↦ by
      rw [show ∑ m : Fin 12, smoothOscFilterMatrix i m *
            (p'.coeff d * (smoothOscBasisInt m ⟨d.1, by omega⟩ : ℝ)) =
          p'.coeff d * (smoothOscFilterMatrix *ᵥ
            fun m : Fin 12 ↦ (smoothOscBasisInt m ⟨d.1, by omega⟩ : ℝ)) i from by
            rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ ↦ by ring,
        hbasis ⟨d.1, by omega⟩ i, ite_eq_left_iff.mpr (fun h ↦ absurd d.isLt h)]
      simp [smoothOscBasisInt, d.isLt]
  have hq_sum : ∑ d : Fin 5, ∑ m : Fin 12, smoothOscFilterMatrix i m *
      (q'.coeff d * (smoothOscBasisInt m ⟨7 + d.1, by omega⟩ : ℝ)) = 0 :=
    Finset.sum_eq_zero fun d _ ↦ by
      rw [show ∑ m : Fin 12, smoothOscFilterMatrix i m *
            (q'.coeff d * (smoothOscBasisInt m ⟨7 + d.1, by omega⟩ : ℝ)) =
          q'.coeff d * (smoothOscFilterMatrix *ᵥ
            fun m : Fin 12 ↦ (smoothOscBasisInt m ⟨7 + d.1, by omega⟩ : ℝ)) i from by
            rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ ↦ by ring,
        hbasis ⟨7 + d.1, by omega⟩ i,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by dsimp; omega)), mul_zero]
  rw [hp_sum, hq_sum, add_zero]

/-- Reflection symmetry of `smoothOscFilterMatrix`: reversing both node indices preserves
entries. -/
theorem smoothOscFilterMatrix_symm (i j : Fin 12) :
    smoothOscFilterMatrix i.rev j.rev = smoothOscFilterMatrix i j := by
  have h : smoothOscFilterInt i.rev j.rev = smoothOscFilterInt i j := by
    simpa [Matrix.of_apply] using congrFun (congrFun smoothOsc_filter_symm_int i) j
  simp only [smoothOscFilterMatrix_apply, h]

private lemma smoothOscFilterMatrix_row_l1_eq (i : Fin 12) :
    ∑ j : Fin 12, |smoothOscFilterMatrix i j| =
      ((∑ j : Fin 12, |smoothOscFilterInt i j| : ℤ) : ℝ) / 1024 := by
  rw [Int.cast_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smoothOscFilterMatrix_apply, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1024),
    ← Int.cast_abs]

/-- Exact $\ell^1$ row norms of the two symmetric interior rows `5` and `6` of
`smoothOscFilterMatrix`. -/
theorem smoothOscFilterMatrix_row_l1_interior :
    (∑ j : Fin 12, |smoothOscFilterMatrix 5 j| = 173 / 128) ∧
      (∑ j : Fin 12, |smoothOscFilterMatrix 6 j| = 173 / 128) := by
  rw [smoothOscFilterMatrix_row_l1_eq 5, smoothOscFilterMatrix_row_l1_eq 6,
    smoothOsc_row_l1_interior_int.1, smoothOsc_row_l1_interior_int.2]
  norm_num

/-- Global $\ell^1$ row-norm bound `≤ 1437 / 128` for all rows of `smoothOscFilterMatrix`. -/
theorem smoothOscFilterMatrix_row_l1_le (i : Fin 12) :
    ∑ j : Fin 12, |smoothOscFilterMatrix i j| ≤ 1437 / 128 := by
  have hle : ((∑ j : Fin 12, |smoothOscFilterInt i j| : ℤ) : ℝ) ≤ (11496 : ℝ) := by
    exact_mod_cast smoothOsc_row_l1_le_int i
  rw [smoothOscFilterMatrix_row_l1_eq]; linarith

/-- Exact degree-`7` truncation constants of `smoothOscFilterMatrix` at interior row `5` and
boundary row `0`. -/
theorem smoothOscFilterMatrix_x7_err :
    |(smoothOscFilterMatrix *ᵥ fun m : Fin 12 ↦ (m : ℝ) ^ 7) 5 - (5 : ℝ) ^ 7| = 1575 / 4 ∧
      |(smoothOscFilterMatrix *ᵥ fun m : Fin 12 ↦ (m : ℝ) ^ 7) 0 - 0 ^ 7| = 51975 / 4 := by
  have herr : ∀ (i : Fin 12),
      |(smoothOscFilterMatrix *ᵥ fun m : Fin 12 ↦ (m : ℝ) ^ 7) i - (i : ℝ) ^ 7| =
        (|((smoothOscFilterInt *ᵥ fun m : Fin 12 ↦ (m.1 : ℤ) ^ 7) i -
          1024 * (i.1 : ℤ) ^ 7)| : ℝ) / 1024 := fun i ↦ by
    rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
    have hmul : (∑ m : Fin 12, smoothOscFilterMatrix i m * (m : ℝ) ^ 7) - (i : ℝ) ^ 7 =
        (((∑ m : Fin 12, smoothOscFilterInt i m * (m.1 : ℤ) ^ 7 -
          1024 * (i.1 : ℤ) ^ 7 : ℤ) : ℝ)) / 1024 := by
      push_cast; rw [sub_div, Finset.sum_div, mul_div_cancel_left₀ _ (by norm_num)]
      congr 1; exact Finset.sum_congr rfl fun m _ ↦ by rw [smoothOscFilterMatrix_apply]; ring
    rw [hmul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1024), ← Int.cast_abs]; simp
  have h5 := congrArg (fun z : ℤ ↦ (z : ℝ) / 1024) smoothOsc_x7_err_int.1
  have h0 := congrArg (fun z : ℤ ↦ (z : ℝ) / 1024) smoothOsc_x7_err_int.2
  have h5' := herr 5; have h0' := herr 0
  rw [show ((5 : Fin 12) : ℝ) = 5 by norm_num, show ((5 : Fin 12).val : ℤ) = 5 by decide] at h5'
  rw [show ((0 : Fin 12) : ℝ) = 0 by norm_num, show ((0 : Fin 12).val : ℤ) = 0 by decide] at h0'
  rw [h5', h0']; norm_num at h5 h0 ⊢; exact ⟨h5, h0⟩

end SmoothOscillatoryFilter

/-! ### 4. First & Second Interpolation Filters and Seventh-Order Convergence -/

section InterpolationFilters

/-- First local `(7, 5)` blockwise interpolation filter on a `2N`-point grid, filtering disjoint
`12`-point blocks `12 * b .. 12 * b + 11` independently (leaving any trailing remainder block
unchanged when `6 ∤ N`). -/
noncomputable def interpFilterFirst (N : ℕ) (v : Fin (2 * N) → ℝ) (m : Fin (2 * N)) : ℝ :=
  if h : (m.1 / 12) * 12 + 12 ≤ 2 * N then
    ∑ k : Fin 12,
      smoothOscFilterMatrix ⟨m.1 % 12, Nat.mod_lt _ (by decide)⟩ k *
        v ⟨(m.1 / 12) * 12 + k.1, by omega⟩
  else v m

/-- Definitional formula for `interpFilterFirst`. -/
theorem interpFilterFirst_def (N : ℕ) (v : Fin (2 * N) → ℝ) :
    interpFilterFirst N v = fun m : Fin (2 * N) ↦
      if h : (m.1 / 12) * 12 + 12 ≤ 2 * N then
        ∑ k : Fin 12,
          smoothOscFilterMatrix ⟨m.1 % 12, Nat.mod_lt _ (by decide)⟩ k *
            v ⟨(m.1 / 12) * 12 + k.1, by omega⟩
      else v m := by rfl

/-- Pointwise evaluation formula for `interpFilterFirst`. -/
@[simp, grind =]
theorem interpFilterFirst_apply (N : ℕ) (v : Fin (2 * N) → ℝ) (m : Fin (2 * N)) :
    interpFilterFirst N v m =
      if h : (m.1 / 12) * 12 + 12 ≤ 2 * N then
        ∑ k : Fin 12,
          smoothOscFilterMatrix ⟨m.1 % 12, Nat.mod_lt _ (by decide)⟩ k *
            v ⟨(m.1 / 12) * 12 + k.1, by omega⟩
      else v m := by rfl

/-- Second local `(7, 5)` overlapping interpolation filter on a `2N`-point grid (`6 ≤ N`): the
first six nodes use nodes `0..11`, the last six nodes use nodes `2N - 12 .. 2N - 1`, and each
interior two-point cell `(p, p + 1)` uses the symmetric `12`-point stencil `[p - 5, p + 6]`
(`5` left + `2` cell + `5` right). -/
noncomputable def interpFilterSecond (N : ℕ) (v : Fin (2 * N) → ℝ) (m : Fin (2 * N)) : ℝ :=
  if hN : N < 6 then v m
  else if hm1 : m.1 < 6 then
    ∑ k : Fin 12, smoothOscFilterMatrix ⟨m.1, by omega⟩ k * v ⟨k.1, by omega⟩
  else if hm2 : 2 * N - 6 ≤ m.1 then
    ∑ k : Fin 12,
      smoothOscFilterMatrix ⟨m.1 - (2 * N - 12), by omega⟩ k * v ⟨2 * N - 12 + k.1, by omega⟩
  else
    ∑ k : Fin 12,
      smoothOscFilterMatrix ⟨m.1 % 2 + 5, by omega⟩ k * v ⟨2 * (m.1 / 2) - 5 + k.1, by omega⟩

/-- Definitional formula for `interpFilterSecond`. -/
theorem interpFilterSecond_def (N : ℕ) (v : Fin (2 * N) → ℝ) :
    interpFilterSecond N v = fun m : Fin (2 * N) ↦
      if hN : N < 6 then v m
      else if hm1 : m.1 < 6 then
        ∑ k : Fin 12, smoothOscFilterMatrix ⟨m.1, by omega⟩ k * v ⟨k.1, by omega⟩
      else if hm2 : 2 * N - 6 ≤ m.1 then
        ∑ k : Fin 12,
          smoothOscFilterMatrix ⟨m.1 - (2 * N - 12), by omega⟩ k * v ⟨2 * N - 12 + k.1, by omega⟩
      else
        ∑ k : Fin 12,
          smoothOscFilterMatrix ⟨m.1 % 2 + 5, by omega⟩ k *
            v ⟨2 * (m.1 / 2) - 5 + k.1, by omega⟩ := by rfl

/-- Pointwise evaluation formula for `interpFilterSecond`. -/
@[simp, grind =]
theorem interpFilterSecond_apply (N : ℕ) (v : Fin (2 * N) → ℝ) (m : Fin (2 * N)) :
    interpFilterSecond N v m =
      if hN : N < 6 then v m
      else if hm1 : m.1 < 6 then
        ∑ k : Fin 12, smoothOscFilterMatrix ⟨m.1, by omega⟩ k * v ⟨k.1, by omega⟩
      else if hm2 : 2 * N - 6 ≤ m.1 then
        ∑ k : Fin 12,
          smoothOscFilterMatrix ⟨m.1 - (2 * N - 12), by omega⟩ k * v ⟨2 * N - 12 + k.1, by omega⟩
      else
        ∑ k : Fin 12,
          smoothOscFilterMatrix ⟨m.1 % 2 + 5, by omega⟩ k *
            v ⟨2 * (m.1 / 2) - 5 + k.1, by omega⟩ := by rfl

private lemma smoothOsc_window_exact {p q : ℝ[X]} (hp : p.natDegree ≤ 6) (hq : q.natDegree ≤ 4)
    (x₀ δ : ℝ) (s : ℕ) (i : Fin 12) :
    ∑ k : Fin 12, smoothOscFilterMatrix i k *
        (p.eval (x₀ + ((s + k.1 : ℕ) : ℝ) * δ) +
          (-1 : ℝ) ^ (s + k.1) * q.eval (x₀ + ((s + k.1 : ℕ) : ℝ) * δ)) =
      p.eval (x₀ + ((s + i.1 : ℕ) : ℝ) * δ) := by
  let q' : ℝ[X] := Polynomial.C ((-1 : ℝ) ^ s) * q
  have hq' : q'.natDegree ≤ 4 := (Polynomial.natDegree_mul_le).trans
    (by simp only [Polynomial.natDegree_C, zero_add]; exact hq)
  have hspec := congrFun (smoothOscFilterMatrix_spec hp hq' (x₀ + (s : ℝ) * δ) δ) i
  rw [Matrix.mulVec, dotProduct] at hspec
  have hcoord : ∀ j : Fin 12, x₀ + ((s + j.1 : ℕ) : ℝ) * δ = (x₀ + (s : ℝ) * δ) + (j : ℝ) * δ :=
    fun j ↦ by push_cast; ring
  simp_rw [hcoord]
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hspec
  have hqval : (-1 : ℝ) ^ (s + k.1) * q.eval ((x₀ + (s : ℝ) * δ) + (k : ℝ) * δ) =
      (-1 : ℝ) ^ (k : ℕ) * q'.eval ((x₀ + (s : ℝ) * δ) + (k : ℝ) * δ) := by
    dsimp only [q']; rw [Polynomial.eval_mul, Polynomial.eval_C, pow_add]; ring
  rw [hqval]

/-- Exactness of `interpFilterFirst` (`6 ∣ N`) on degree-`≤ 6` polynomials plus alternating
degree-`≤ 4` polynomial perturbations on any equispaced `2N`-point grid. -/
theorem interpFilterFirst_exact {N : ℕ} (hN : 6 ∣ N) {p q : ℝ[X]} (hp : p.natDegree ≤ 6)
    (hq : q.natDegree ≤ 4) (x₀ δ : ℝ) :
    interpFilterFirst N (fun m : Fin (2 * N) ↦
        p.eval (x₀ + (m : ℝ) * δ) + (-1 : ℝ) ^ (m : ℕ) * q.eval (x₀ + (m : ℝ) * δ)) =
      fun m : Fin (2 * N) ↦ p.eval (x₀ + (m : ℝ) * δ) := by
  ext m; rw [interpFilterFirst_apply]; split_ifs with hm_lt
  · simpa [show (m.1 / 12) * 12 + m.1 % 12 = m.1 by omega] using
      smoothOsc_window_exact hp hq x₀ δ ((m.1 / 12) * 12) ⟨m.1 % 12, Nat.mod_lt _ (by decide)⟩
  · obtain ⟨t, _⟩ := hN; have hm' : m.1 < 12 * t := by omega
    exact absurd (by have := Nat.div_lt_of_lt_mul hm'; omega) hm_lt

/-- Exactness of `interpFilterSecond` (`6 ≤ N`) on degree-`≤ 6` polynomials plus alternating
degree-`≤ 4` polynomial perturbations on any equispaced `2N`-point grid. -/
theorem interpFilterSecond_exact {N : ℕ} (hN : 6 ≤ N) {p q : ℝ[X]} (hp : p.natDegree ≤ 6)
    (hq : q.natDegree ≤ 4) (x₀ δ : ℝ) :
    interpFilterSecond N (fun m : Fin (2 * N) ↦
        p.eval (x₀ + (m : ℝ) * δ) + (-1 : ℝ) ^ (m : ℕ) * q.eval (x₀ + (m : ℝ) * δ)) =
      fun m : Fin (2 * N) ↦ p.eval (x₀ + (m : ℝ) * δ) := by
  ext m; rw [interpFilterSecond_apply]; split_ifs with hn6 hm1 hm2
  · omega
  · simpa using smoothOsc_window_exact hp hq x₀ δ 0 ⟨m.1, by omega⟩
  · simpa [show 2 * N - 12 + (m.1 - (2 * N - 12)) = m.1 by omega] using
      smoothOsc_window_exact hp hq x₀ δ (2 * N - 12) ⟨m.1 - (2 * N - 12), by omega⟩
  · simpa [show 2 * (m.1 / 2) - 5 + (m.1 % 2 + 5) = m.1 by omega] using
      smoothOsc_window_exact hp hq x₀ δ (2 * (m.1 / 2) - 5) ⟨m.1 % 2 + 5, by omega⟩

private noncomputable def taylorPoly (f : ℝ → ℝ) (n : ℕ) (x₀ : ℝ) : ℝ[X] :=
  ∑ d ∈ Finset.range (n + 1),
    Polynomial.C ((d ! : ℝ)⁻¹ * iteratedDeriv d f x₀) * (Polynomial.X - Polynomial.C x₀) ^ d

private lemma taylorPoly_natDegree_le (f : ℝ → ℝ) (n : ℕ) (x₀ : ℝ) :
    (taylorPoly f n x₀).natDegree ≤ n := by
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]; refine ⟨Nat.zero_le n, fun d hd ↦ ?_⟩
  rw [Finset.mem_range] at hd
  have h1 : (Polynomial.X - Polynomial.C x₀).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  refine (Polynomial.natDegree_mul_le).trans ?_
  simp only [Polynomial.natDegree_C, zero_add]
  exact (Polynomial.natDegree_pow_le).trans (by nlinarith)

private lemma taylorPoly_eval (f : ℝ → ℝ) (n : ℕ) (x₀ x : ℝ) :
    (taylorPoly f n x₀).eval x =
      ∑ d ∈ Finset.range (n + 1), ((d ! : ℝ)⁻¹ * (x - x₀) ^ d) * iteratedDeriv d f x₀ := by
  rw [taylorPoly, ← Polynomial.coe_evalRingHom x, map_sum]
  exact Finset.sum_congr rfl fun d _ ↦ by simp [mul_assoc, mul_comm]

private lemma exists_taylorPoly_lagrange_uIcc {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ (n + 1) f)
    (x₀ x : ℝ) : ∃ ξ ∈ uIcc x₀ x,
      f x - (taylorPoly f n x₀).eval x =
        iteratedDeriv (n + 1) f ξ * (x - x₀) ^ (n + 1) / (n + 1)! := by
  by_cases hx : x₀ = x
  · subst hx; refine ⟨x₀, left_mem_uIcc, ?_⟩
    rw [taylorPoly_eval, Finset.sum_eq_single 0] <;> simp +contextual [zero_pow]
  · obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hx hf.contDiffOn
    have htay : taylorWithinEval f n (uIcc x₀ x) x₀ x = (taylorPoly f n x₀).eval x := by
      rw [taylor_within_apply, taylorPoly_eval]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : (k : WithTop ℕ∞) ≤ (n + 1 : ℕ) :=
        by exact_mod_cast le_of_lt (Finset.mem_range.mp hk)
      rw [smul_eq_mul, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx)
        (hf.of_le hk_le).contDiffAt left_mem_uIcc]
    exact ⟨ξ, Ioo_subset_Icc_self hξ, by linarith⟩

private lemma taylorPoly_lagrange_bound {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ (n + 1) f)
    {a b xm xk R h M : ℝ} (hxm : xm ∈ Icc a b) (hxk : xk ∈ Icc a b)
    (hdx : |xk - xm| ≤ R * (h / 2)) (hM : ∀ y ∈ Icc a b, |iteratedDeriv (n + 1) f y| ≤ M) :
    |f xk - (taylorPoly f n xm).eval xk| ≤ M * (R * (h / 2)) ^ (n + 1) / (n + 1)! := by
  obtain ⟨ξ, hξ, hrem⟩ := exists_taylorPoly_lagrange_uIcc hf xm xk
  have hfac : |((n + 1)! : ℝ)| = ((n + 1)! : ℝ) :=
    abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos (n + 1)))
  rw [hrem, abs_div, abs_mul, hfac]
  have hMb := hM ξ (uIcc_subset_Icc hxm hxk hξ)
  have hpow : |(xk - xm) ^ (n + 1)| ≤ (R * (h / 2)) ^ (n + 1) := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hdx (n + 1)
  exact div_le_div_of_nonneg_right
    (mul_le_mul hMb hpow (abs_nonneg _) ((abs_nonneg _).trans hMb)) (Nat.cast_nonneg _)

private lemma smoothOsc_window_error_le {u g : ℝ → ℝ} (hu : ContDiff ℝ 7 u) (hg : ContDiff ℝ 2 g)
    {a b x₀ h M₇ M₂ : ℝ} (hh : 0 ≤ h)
    (hM₇ : ∀ y ∈ Icc a b, |iteratedDeriv 7 u y| ≤ M₇)
    (hM₂ : ∀ y ∈ Icc a b, |iteratedDeriv 2 g y| ≤ M₂)
    {s : ℕ} {i : Fin 12} {R L₁ : ℝ} (hR : ∀ k : Fin 12, |(k : ℝ) - (i : ℝ)| ≤ R)
    (hL₁ : ∑ k : Fin 12, |smoothOscFilterMatrix i k| ≤ L₁)
    (hs_mem : ∀ k : Fin 12, x₀ + ((s + k.1 : ℕ) : ℝ) * (h / 2) ∈ Icc a b) :
    |∑ k : Fin 12, smoothOscFilterMatrix i k *
        (u (x₀ + ((s + k.1 : ℕ) : ℝ) * (h / 2)) +
          (-1 : ℝ) ^ (s + k.1) * h ^ 5 * g (x₀ + ((s + k.1 : ℕ) : ℝ) * (h / 2))) -
        u (x₀ + ((s + i.1 : ℕ) : ℝ) * (h / 2))| ≤
      L₁ * (M₇ * (R * (h / 2)) ^ 7 / 5040 + h ^ 5 * M₂ * (R * (h / 2)) ^ 2 / 2) := by
  let xm : ℝ := x₀ + ((s + i.1 : ℕ) : ℝ) * (h / 2)
  let p : ℝ[X] := taylorPoly u 6 xm
  let q : ℝ[X] := Polynomial.C (h ^ 5) * taylorPoly g 1 xm
  have hp : p.natDegree ≤ 6 := taylorPoly_natDegree_le u 6 xm
  have hq : q.natDegree ≤ 4 := (Polynomial.natDegree_mul_le).trans
    (by simp only [Polynomial.natDegree_C, zero_add]
        exact (taylorPoly_natDegree_le g 1 xm).trans (by decide))
  have hpxm : p.eval xm = u xm := by
    obtain ⟨_, _, hrem⟩ := exists_taylorPoly_lagrange_uIcc (n := 6) hu xm xm
    simp only [sub_self, zero_pow (by decide : 6 + 1 ≠ 0), mul_zero, zero_div] at hrem; linarith
  have hexact := smoothOsc_window_exact hp hq x₀ (h / 2) s i
  change _ = p.eval xm at hexact; rw [hpxm] at hexact
  have hsub : (∑ k : Fin 12, smoothOscFilterMatrix i k *
        (u (x₀ + ((s + k.1 : ℕ) : ℝ) * (h / 2)) +
          (-1 : ℝ) ^ (s + k.1) * h ^ 5 * g (x₀ + ((s + k.1 : ℕ) : ℝ) * (h / 2)))) - u xm =
      ∑ k : Fin 12, smoothOscFilterMatrix i k *
        ((u (x₀ + ((s + k.1 : ℕ) : ℝ) * (h / 2)) -
            p.eval (x₀ + ((s + k.1 : ℕ) : ℝ) * (h / 2))) +
          (-1 : ℝ) ^ (s + k.1) * h ^ 5 *
            (g (x₀ + ((s + k.1 : ℕ) : ℝ) * (h / 2)) -
              (taylorPoly g 1 xm).eval (x₀ + ((s + k.1 : ℕ) : ℝ) * (h / 2)))) := by
    conv_lhs => rw [← hexact]
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [q]; rw [Polynomial.eval_mul, Polynomial.eval_C]; ring
  rw [hsub]
  have h6f : ((6 + 1 : ℕ)! : ℝ) = 5040 := by norm_num
  have h1f : ((1 + 1 : ℕ)! : ℝ) = 2 := by norm_num
  have hterm : ∀ k : Fin 12,
      |(u (x₀ + ((s + k.1 : ℕ) : ℝ) * (h / 2)) -
          p.eval (x₀ + ((s + k.1 : ℕ) : ℝ) * (h / 2))) +
        (-1 : ℝ) ^ (s + k.1) * h ^ 5 *
          (g (x₀ + ((s + k.1 : ℕ) : ℝ) * (h / 2)) -
            (taylorPoly g 1 xm).eval (x₀ + ((s + k.1 : ℕ) : ℝ) * (h / 2)))| ≤
      M₇ * (R * (h / 2)) ^ 7 / 5040 + h ^ 5 * M₂ * (R * (h / 2)) ^ 2 / 2 := fun k ↦ by
    let xk : ℝ := x₀ + ((s + k.1 : ℕ) : ℝ) * (h / 2)
    have hdx : |xk - xm| ≤ R * (h / 2) := by
      have hdiff : xk - xm = ((k : ℝ) - (i : ℝ)) * (h / 2) := by dsimp [xk, xm]; push_cast; ring
      rw [hdiff, abs_mul, abs_of_nonneg (div_nonneg hh (by norm_num))]
      exact mul_le_mul_of_nonneg_right (hR k) (div_nonneg hh (by norm_num))
    have hu_bd : |u xk - p.eval xk| ≤ M₇ * (R * (h / 2)) ^ 7 / 5040 := by
      simpa only [xk, xm, p, h6f] using taylorPoly_lagrange_bound hu (hs_mem i) (hs_mem k) hdx hM₇
    have hg_bd : |g xk - (taylorPoly g 1 xm).eval xk| ≤ M₂ * (R * (h / 2)) ^ 2 / 2 := by
      simpa only [xk, xm, h1f] using taylorPoly_lagrange_bound hg (hs_mem i) (hs_mem k) hdx hM₂
    have hosc : |(-1 : ℝ) ^ (s + k.1) * h ^ 5 * (g xk - (taylorPoly g 1 xm).eval xk)| ≤
        h ^ 5 * M₂ * (R * (h / 2)) ^ 2 / 2 := by
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (pow_nonneg hh 5)]
      exact (mul_le_mul_of_nonneg_left hg_bd (pow_nonneg hh 5)).trans (by ring_nf; rfl)
    exact (abs_add_le _ _).trans (add_le_add hu_bd hosc)
  calc |∑ k : Fin 12, smoothOscFilterMatrix i k * _|
      ≤ ∑ k : Fin 12, |smoothOscFilterMatrix i k * _| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin 12, |smoothOscFilterMatrix i k| * |_| :=
        Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
    _ ≤ (∑ k : Fin 12, |smoothOscFilterMatrix i k|) *
          (M₇ * (R * (h / 2)) ^ 7 / 5040 + h ^ 5 * M₂ * (R * (h / 2)) ^ 2 / 2) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hterm k) (abs_nonneg _)
    _ ≤ L₁ * (M₇ * (R * (h / 2)) ^ 7 / 5040 + h ^ 5 * M₂ * (R * (h / 2)) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right hL₁ ((abs_nonneg _).trans (hterm 0))

private lemma fin12_sub_interior_abs_le {i k : Fin 12} (hi : i = 5 ∨ i = 6) :
    |(k : ℝ) - (i : ℝ)| ≤ 6 := by
  have hk0 : (0 : ℝ) ≤ k.1 := Nat.cast_nonneg _
  have hk11 : (k.1 : ℝ) ≤ 11 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  rcases hi with rfl | rfl <;>
    [rw [show ((5 : Fin 12) : ℝ) = 5 by norm_num];
      rw [show ((6 : Fin 12) : ℝ) = 6 by norm_num]] <;>
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma fin12_sub_abs_le (i k : Fin 12) : |(k : ℝ) - (i : ℝ)| ≤ 11 := by
  have hk0 : (0 : ℝ) ≤ k.1 := Nat.cast_nonneg _
  have hk11 : (k.1 : ℝ) ≤ 11 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  have hi0 : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _
  have hi11 : (i.1 : ℝ) ≤ 11 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Explicit pointwise `O(h^7)` error bound for `interpFilterSecond` on interior nodes
`6 ≤ m < 2N - 6` with constant `(173 / 128)` and stencil radius `6 * (h / 2)`. -/
theorem interpFilterSecond_interior_error_le {N : ℕ} (hN : 6 ≤ N) {u g : ℝ → ℝ}
    (hu : ContDiff ℝ 7 u) (hg : ContDiff ℝ 2 g) {a b x₀ h M₇ M₂ : ℝ} (hh : 0 ≤ h)
    (hgrid : ∀ k : Fin (2 * N), x₀ + (k : ℝ) * (h / 2) ∈ Icc a b)
    (hM₇ : ∀ y ∈ Icc a b, |iteratedDeriv 7 u y| ≤ M₇)
    (hM₂ : ∀ y ∈ Icc a b, |iteratedDeriv 2 g y| ≤ M₂)
    {m : Fin (2 * N)} (hm1 : 6 ≤ m.1) (hm2 : m.1 < 2 * N - 6) :
    |interpFilterSecond N (fun k ↦ u (x₀ + (k : ℝ) * (h / 2)) +
        (-1 : ℝ) ^ (k : ℕ) * h ^ 5 * g (x₀ + (k : ℝ) * (h / 2))) m -
      u (x₀ + (m : ℝ) * (h / 2))| ≤
      (173 / 128) * (M₇ * (6 * (h / 2)) ^ 7 / 5040 + h ^ 5 * M₂ * (6 * (h / 2)) ^ 2 / 2) := by
  rw [interpFilterSecond_apply]; split_ifs
  · omega
  · omega
  · omega
  · let i : Fin 12 := ⟨m.1 % 2 + 5, by omega⟩
    have hi56 : i = 5 ∨ i = 6 := by
      rcases Nat.mod_two_eq_zero_or_one m.1 with hmod | hmod
      · left; ext; simp [i, hmod]
      · right; ext; simp [i, hmod]
    have hL₁ : ∑ j : Fin 12, |smoothOscFilterMatrix i j| ≤ 173 / 128 := by
      rcases hi56 with hi | hi <;> rw [hi]
      · exact smoothOscFilterMatrix_row_l1_interior.1.le
      · exact smoothOscFilterMatrix_row_l1_interior.2.le
    simpa [i, (by dsimp [i]; omega : 2 * (m.1 / 2) - 5 + i.1 = m.1)] using
      smoothOsc_window_error_le hu hg hh hM₇ hM₂
        (s := 2 * (m.1 / 2) - 5) (i := i) (R := 6) (L₁ := 173 / 128)
        (fun k ↦ fin12_sub_interior_abs_le hi56) hL₁
        (fun k ↦ hgrid ⟨2 * (m.1 / 2) - 5 + k.1, by omega⟩)

/-- Explicit global sup-norm `O(h^7)` error bound for `interpFilterSecond` (`6 ≤ N`). -/
theorem interpFilterSecond_error_le {N : ℕ} (hN : 6 ≤ N) {u g : ℝ → ℝ}
    (hu : ContDiff ℝ 7 u) (hg : ContDiff ℝ 2 g) {a b x₀ h M₇ M₂ : ℝ} (hh : 0 ≤ h)
    (hgrid : ∀ k : Fin (2 * N), x₀ + (k : ℝ) * (h / 2) ∈ Icc a b)
    (hM₇ : ∀ y ∈ Icc a b, |iteratedDeriv 7 u y| ≤ M₇)
    (hM₂ : ∀ y ∈ Icc a b, |iteratedDeriv 2 g y| ≤ M₂) :
    ‖interpFilterSecond N (fun k : Fin (2 * N) ↦ u (x₀ + (k : ℝ) * (h / 2)) +
        (-1 : ℝ) ^ (k : ℕ) * h ^ 5 * g (x₀ + (k : ℝ) * (h / 2))) -
      (fun k : Fin (2 * N) ↦ u (x₀ + (k : ℝ) * (h / 2)))‖ ≤
      (1437 / 128) * (M₇ * (11 * (h / 2)) ^ 7 / 5040 + h ^ 5 * M₂ * (11 * (h / 2)) ^ 2 / 2) := by
  have hM₇0 : 0 ≤ M₇ := (abs_nonneg _).trans (hM₇ _ (hgrid ⟨0, by omega⟩))
  have hM₂0 : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ _ (hgrid ⟨0, by omega⟩))
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro m; rw [Pi.sub_apply, Real.norm_eq_abs, interpFilterSecond_apply]; split_ifs
  · omega
  · simpa using smoothOsc_window_error_le hu hg hh hM₇ hM₂
      (s := 0) (i := ⟨m.1, by omega⟩) (R := 11) (L₁ := 1437 / 128)
      (fun k ↦ fin12_sub_abs_le _ k) (smoothOscFilterMatrix_row_l1_le _)
      (fun k ↦ by simpa using hgrid ⟨k.1, by omega⟩)
  · simpa [show 2 * N - 12 + (m.1 - (2 * N - 12)) = m.1 by omega] using
      smoothOsc_window_error_le hu hg hh hM₇ hM₂
        (s := 2 * N - 12) (i := ⟨m.1 - (2 * N - 12), by omega⟩) (R := 11) (L₁ := 1437 / 128)
        (fun k ↦ fin12_sub_abs_le _ k) (smoothOscFilterMatrix_row_l1_le _)
        (fun k ↦ hgrid ⟨2 * N - 12 + k.1, by omega⟩)
  · simpa [show 2 * (m.1 / 2) - 5 + (m.1 % 2 + 5) = m.1 by omega] using
      smoothOsc_window_error_le hu hg hh hM₇ hM₂
        (s := 2 * (m.1 / 2) - 5) (i := ⟨m.1 % 2 + 5, by omega⟩) (R := 11) (L₁ := 1437 / 128)
        (fun k ↦ fin12_sub_abs_le _ k) (smoothOscFilterMatrix_row_l1_le _)
        (fun k ↦ hgrid ⟨2 * (m.1 / 2) - 5 + k.1, by omega⟩)

/-- Explicit global sup-norm `O(h^7)` error bound for `interpFilterFirst` (`0 < N`, `6 ∣ N`). -/
theorem interpFilterFirst_error_le {N : ℕ} (hN0 : 0 < N) (hN : 6 ∣ N) {u g : ℝ → ℝ}
    (hu : ContDiff ℝ 7 u) (hg : ContDiff ℝ 2 g) {a b x₀ h M₇ M₂ : ℝ} (hh : 0 ≤ h)
    (hgrid : ∀ k : Fin (2 * N), x₀ + (k : ℝ) * (h / 2) ∈ Icc a b)
    (hM₇ : ∀ y ∈ Icc a b, |iteratedDeriv 7 u y| ≤ M₇)
    (hM₂ : ∀ y ∈ Icc a b, |iteratedDeriv 2 g y| ≤ M₂) :
    ‖interpFilterFirst N (fun k : Fin (2 * N) ↦ u (x₀ + (k : ℝ) * (h / 2)) +
        (-1 : ℝ) ^ (k : ℕ) * h ^ 5 * g (x₀ + (k : ℝ) * (h / 2))) -
      (fun k : Fin (2 * N) ↦ u (x₀ + (k : ℝ) * (h / 2)))‖ ≤
      (1437 / 128) * (M₇ * (11 * (h / 2)) ^ 7 / 5040 + h ^ 5 * M₂ * (11 * (h / 2)) ^ 2 / 2) := by
  have hM₇0 : 0 ≤ M₇ := (abs_nonneg _).trans (hM₇ _ (hgrid ⟨0, by omega⟩))
  have hM₂0 : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ _ (hgrid ⟨0, by omega⟩))
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro m; rw [Pi.sub_apply, Real.norm_eq_abs, interpFilterFirst_apply]; split_ifs with hm_lt
  · simpa [show (m.1 / 12) * 12 + m.1 % 12 = m.1 by omega] using
      smoothOsc_window_error_le hu hg hh hM₇ hM₂
        (s := (m.1 / 12) * 12) (i := ⟨m.1 % 12, Nat.mod_lt _ (by decide)⟩)
        (R := 11) (L₁ := 1437 / 128) (fun k ↦ fin12_sub_abs_le _ k)
        (smoothOscFilterMatrix_row_l1_le _) (fun k ↦ hgrid ⟨(m.1 / 12) * 12 + k.1, by omega⟩)
  · obtain ⟨t, _⟩ := hN; have hm' : m.1 < 12 * t := by omega
    exact absurd (by have := Nat.div_lt_of_lt_mul hm'; omega) hm_lt

/-- Physical coordinate of the `m`-th node on the `2N`-point Dirichlet block grid on `[0, π]`. -/
noncomputable def dirichletGridNodeCoord (N : ℕ) (m : ℕ) : ℝ :=
  dirichletStep N * (m : ℝ) / 2 + dirichletStep N / 4

/-- Definitional formula for `dirichletGridNodeCoord`. -/
theorem dirichletGridNodeCoord_def (N m : ℕ) :
    dirichletGridNodeCoord N m = dirichletStep N * (m : ℝ) / 2 + dirichletStep N / 4 := by rfl

/-- Pointwise evaluation formula for `dirichletGridNodeCoord`. -/
@[simp, grind =]
theorem dirichletGridNodeCoord_apply (N m : ℕ) :
    dirichletGridNodeCoord N m = dirichletStep N * (m : ℝ) / 2 + dirichletStep N / 4 := by rfl

/-- Identification of `dirichletGridNodeCoord N (2 * j + s.1)` with `bfdBlockNode`. -/
theorem dirichletGridNodeCoord_eq_bfdBlockNode (N j : ℕ) (s : Fin 2) :
    dirichletGridNodeCoord N (2 * j + s.1) = bfdBlockNode (dirichletStep N) j s := by
  fin_cases s <;> simp [dirichletGridNodeCoord_apply, bfdBlockNode_zero, bfdBlockNode_one,
    bfdCellCenter_def] <;> ring

private lemma dirichletGridNodeCoord_mem_Icc {N : ℕ} (k : Fin (2 * N)) :
    dirichletGridNodeCoord N k.1 ∈ Icc 0 Real.pi := by
  have hk_eq : k.1 = 2 * (k.1 / 2) + (⟨k.1 % 2, Nat.mod_lt _ two_pos⟩ : Fin 2).1 := by
    dsimp; omega
  have hmem := bfdBlockNode_dirichlet_mem_Ioo (Nat.div_lt_of_lt_mul k.isLt)
    ⟨k.1 % 2, Nat.mod_lt _ two_pos⟩
  rw [hk_eq, dirichletGridNodeCoord_eq_bfdBlockNode]; exact ⟨hmem.1.le, hmem.2.le⟩

private lemma interp_seventh_order_isBigO (idx : ℕ → ℕ)
    (F : ∀ N, (Fin (2 * N) → ℝ) → Fin (2 * N) → ℝ) (hidx_pos : ∀ N, 0 < idx N)
    (hbound : ∀ (N : ℕ) (u g : ℝ → ℝ), ContDiff ℝ 7 u → ContDiff ℝ 2 g → ∀ (M₇ M₂ : ℝ),
      (∀ k : Fin (2 * idx N),
        dirichletStep (idx N) / 4 + (k : ℝ) * (dirichletStep (idx N) / 2) ∈ Icc 0 Real.pi) →
      (∀ y ∈ Icc 0 Real.pi, |iteratedDeriv 7 u y| ≤ M₇) →
      (∀ y ∈ Icc 0 Real.pi, |iteratedDeriv 2 g y| ≤ M₂) →
      ‖F (idx N) (fun k : Fin (2 * idx N) ↦
          u (dirichletStep (idx N) / 4 + (k : ℝ) * (dirichletStep (idx N) / 2)) +
            (-1 : ℝ) ^ (k : ℕ) * dirichletStep (idx N) ^ 5 *
              g (dirichletStep (idx N) / 4 + (k : ℝ) * (dirichletStep (idx N) / 2))) -
        (fun k : Fin (2 * idx N) ↦
          u (dirichletStep (idx N) / 4 + (k : ℝ) * (dirichletStep (idx N) / 2)))‖ ≤
        (1437 / 128) * (M₇ * (11 * (dirichletStep (idx N) / 2)) ^ 7 / 5040 +
          dirichletStep (idx N) ^ 5 * M₂ * (11 * (dirichletStep (idx N) / 2)) ^ 2 / 2))
    {u g : ℝ → ℝ} (hu : ContDiff ℝ 7 u) (hg : ContDiff ℝ 2 g) :
    (fun N : ℕ ↦ ‖F (idx N) (fun m : Fin (2 * idx N) ↦
        u (dirichletGridNodeCoord (idx N) m.1) +
          (-1 : ℝ) ^ (m : ℕ) * dirichletStep (idx N) ^ 5 *
            g (dirichletGridNodeCoord (idx N) m.1)) -
      (fun m : Fin (2 * idx N) ↦ u (dirichletGridNodeCoord (idx N) m.1))‖)
      =O[atTop] (fun N ↦ dirichletStep (idx N) ^ 7) := by
  obtain ⟨M₇, hM₇⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 Real.pi)
    (hu.continuous_iteratedDeriv 7 le_rfl).continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 Real.pi)
    (hg.continuous_iteratedDeriv 2 le_rfl).continuousOn
  let C : ℝ := (1437 / 128) * (M₇ * (11 / 2) ^ 7 / 5040 + M₂ * (11 / 2) ^ 2 / 2)
  refine IsBigO.of_bound C (Eventually.of_forall fun N ↦ ?_)
  have hcoord : ∀ k : Fin (2 * idx N), dirichletGridNodeCoord (idx N) k.1 =
      dirichletStep (idx N) / 4 + (k : ℝ) * (dirichletStep (idx N) / 2) := fun k ↦ by
    rw [dirichletGridNodeCoord_apply]; ring
  have herr := hbound N u g hu hg M₇ M₂ (fun k ↦ hcoord k ▸ dirichletGridNodeCoord_mem_Icc k)
    (fun y hy ↦ by simpa [Real.norm_eq_abs] using hM₇ y hy)
    (fun y hy ↦ by simpa [Real.norm_eq_abs] using hM₂ y hy)
  simp_rw [hcoord]; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs,
    abs_pow, abs_of_pos (dirichletStep_pos (hidx_pos N))]
  exact herr.trans_eq (by dsimp only [C]; ring)

/-- Seventh-order `O(h^7)` post-processed convergence of `interpFilterSecond` on `[0, π]` for a
`C^7` smooth solution `u` corrupted by an `O(h^5)` alternating error `(-1)^m h^5 g`. -/
theorem interpFilterSecond_seventh_order_isBigO {u g : ℝ → ℝ} (hu : ContDiff ℝ 7 u)
    (hg : ContDiff ℝ 2 g) :
    (fun N : ℕ ↦ ‖interpFilterSecond (N + 6) (fun m : Fin (2 * (N + 6)) ↦
        u (dirichletGridNodeCoord (N + 6) m.1) +
          (-1 : ℝ) ^ (m : ℕ) * dirichletStep (N + 6) ^ 5 *
            g (dirichletGridNodeCoord (N + 6) m.1)) -
      (fun m : Fin (2 * (N + 6)) ↦ u (dirichletGridNodeCoord (N + 6) m.1))‖)
      =O[atTop] (fun N ↦ dirichletStep (N + 6) ^ 7) :=
  interp_seventh_order_isBigO (fun N ↦ N + 6) interpFilterSecond (fun N ↦ by omega)
    (fun _ _ _ hu hg _ _ hg' hM₇ hM₂ ↦ interpFilterSecond_error_le (by omega) hu hg
      (dirichletStep_pos (by omega)).le hg' hM₇ hM₂) hu hg

/-- Seventh-order `O(h^7)` post-processed convergence of `interpFilterFirst` on `[0, π]` along
meshes of `6 * (N + 1)` cells for a `C^7` smooth solution `u` corrupted by `(-1)^m h^5 g`. -/
theorem interpFilterFirst_seventh_order_isBigO {u g : ℝ → ℝ} (hu : ContDiff ℝ 7 u)
    (hg : ContDiff ℝ 2 g) :
    (fun N : ℕ ↦ ‖interpFilterFirst (6 * (N + 1)) (fun m : Fin (2 * (6 * (N + 1))) ↦
        u (dirichletGridNodeCoord (6 * (N + 1)) m.1) +
          (-1 : ℝ) ^ (m : ℕ) * dirichletStep (6 * (N + 1)) ^ 5 *
            g (dirichletGridNodeCoord (6 * (N + 1)) m.1)) -
      (fun m : Fin (2 * (6 * (N + 1))) ↦ u (dirichletGridNodeCoord (6 * (N + 1)) m.1))‖)
      =O[atTop] (fun N ↦ dirichletStep (6 * (N + 1)) ^ 7) :=
  interp_seventh_order_isBigO (fun N ↦ 6 * (N + 1)) interpFilterFirst (fun N ↦ by omega)
    (fun _ _ _ hu hg _ _ hg' hM₇ hM₂ ↦ interpFilterFirst_error_le (by omega) (dvd_mul_right 6 _)
      hu hg (dirichletStep_pos (by omega)).le hg' hM₇ hM₂) hu hg

end InterpolationFilters

end Papers.arxiv_2407_03338
