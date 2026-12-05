module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda E. Diegel, Cheng Wang, Steven M.
   Wise, "Convergence Analysis of a Preconditioned Steepest Descent Solver for the Cahn-Hilliard
   Equation with Logarithmic Potential", arXiv:2401.16316 (v1),
   https://arxiv.org/abs/2401.16316v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Operators
public import Papers.arxiv_2401_16316.ContinuousCH
public import Papers.arxiv_2401_16316.ContinuousCHRegularity
public import Papers.arxiv_2401_16316.FourierProjection
public import Papers.arxiv_2401_16316.GridSpaces
public import Papers.arxiv_2401_16316.InverseInequality
public import Papers.arxiv_2401_16316.TorusSpaces
public import Papers.arxiv_2401_16316.TorusSobolev
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import PaperLib.Analysis.Fourier.ProductTorus
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Fourier Quadrature, Exact Parseval Identities, Mass Conservation, and Temporal Differences

Exact aliasing-free spectral quadrature between the trigonometric polynomial space
$\mathcal{B}^K(\Omega)$ (`fourierModeBox K`) and the 2D staggered cell-centered grid of
resolution $N = 2K + 1$, establishing:
- Exact mode bijection `symModeLift` between `Fin 2 → ZMod (2 * K + 1)` and `fourierModeBox K`.
- Exact evaluation of `gridDFT (gridSample (fourierProjOfL2 K d u))` via `torusCosCoeff u` and
  `torusSinCoeff u`.
- Exact discrete $L^2$, $H_h^1$, and $H_h^{-1}$ Parseval identities for
  $\mathcal{P}_h \mathcal{P}_N$ and spectral eigenvalue comparisons against `periodicFreqSq 1`.
- Mass conservation (2.13) for $\Phi_N = \mathcal{P}_N \Phi$ and $\mathcal{P}_h \Phi_N$.
- Uniform-in-$K$ temporal finite-difference bounds (2.21) for $\Phi_N^t - \Phi_N^s$ in
  $H_h^{-1}$, $\ell^2$, and $H_h^1$.

## Main declarations

- `Papers.arxiv_2401_16316.symModeLift`: symmetric mode lift `Fin 2 → ZMod (2 * K + 1)` to
  `fourierModeBox K`.
- `Papers.arxiv_2401_16316.gridHalfPhase` and
  `Papers.arxiv_2401_16316.gridDFT_gridSample_fourierProjOfL2`: exact DFT evaluation of
  cell-centered samples of Fourier truncations.
- `Papers.arxiv_2401_16316.l2Norm_sq_gridSample_fourierProjOfL2`,
  `Papers.arxiv_2401_16316.gradNorm_sq_gridSample_fourierProjOfL2_eq`, and
  `Papers.arxiv_2401_16316.hMinusOneNorm_sq_gridSample_fourierProjOfL2`: exact spectral Parseval
  identities on $\mathcal{P}_h \mathcal{B}^K$.
- `Papers.arxiv_2401_16316.fourierProj_gridMean_eq_init`: discrete mass conservation (2.13).
- `Papers.arxiv_2401_16316.temporal_diff_proj_bounds`: temporal difference bounds (2.21).

## Source correspondence

- `psd_final.tex` (arXiv:2401.16316v1), Section 2.3:
  `\label{mass conserv-1}` (Equation (2.13)) and `\label{CH_LOG-convergence-3}` (Equation (2.21)).

## Formalization notes

None in the statements and results formalized in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_16316

open MeasureTheory Set Filter Complex
open scoped BigOperators InnerProductSpace

/-! ### 1. Linearity of `fourierProj` and Symmetric Mode Bijection for $N = 2K + 1$ -/

lemma fourierProj_eq (K m : ℕ) {k : ℕ} (u : TorusCk k) :
    fourierProj K m u = fourierProjOfL2 K m (TorusCk.toPeriodicL2 u) :=
  TorusCk.ext fun z ↦ fourierProj_apply K m u z

lemma fourierProj_add (K m : ℕ) {k : ℕ} (u v : TorusCk k) :
    fourierProj K m (u + v) = fourierProj K m u + fourierProj K m v := by
  rw [fourierProj_eq, fourierProj_eq, fourierProj_eq, map_add, map_add]

lemma fourierProj_sub (K m : ℕ) {k : ℕ} (u v : TorusCk k) :
    fourierProj K m (u - v) = fourierProj K m u - fourierProj K m v := by
  rw [fourierProj_eq, fourierProj_eq, fourierProj_eq, map_sub, map_sub]

lemma fourierProj_smul (K m : ℕ) {k : ℕ} (c : ℝ) (u : TorusCk k) :
    fourierProj K m (c • u) = c • fourierProj K m u := by
  rw [fourierProj_eq, fourierProj_eq, map_smul, map_smul]

/-- Symmetric integer mode representative `Fin 2 → ℤ` of `mod : Fin 2 → ZMod (2 * K + 1)`. -/
def symModeLift (K : ℕ) (mod : Fin 2 → ZMod (2 * K + 1)) : Fin 2 → ℤ :=
  fun i ↦ symRep (2 * K + 1) (mod i)

@[simp]
lemma symModeLift_apply (K : ℕ) (mod : Fin 2 → ZMod (2 * K + 1)) (i : Fin 2) :
    symModeLift K mod i = symRep (2 * K + 1) (mod i) := by
  unfold symModeLift; rfl

@[simp]
lemma symModeLift_zero (K : ℕ) : symModeLift K 0 = 0 := by
  ext i; simp [symModeLift]

@[simp]
lemma symModeLift_eq_zero_iff (K : ℕ) (mod : Fin 2 → ZMod (2 * K + 1)) :
    symModeLift K mod = 0 ↔ mod = 0 := by
  constructor
  · intro h
    ext i
    have hi := congrFun h i
    rw [symModeLift_apply, Pi.zero_apply, symRep_eq_zero_iff] at hi
    exact hi
  · rintro rfl; exact symModeLift_zero K

lemma symRep_intCast_of_abs_le {K : ℕ} {x : ℤ} (hx : |x| ≤ K) :
    symRep (2 * K + 1) (x : ZMod (2 * K + 1)) = x := by
  have hdiv2 : (2 * K + 1) / 2 = K := by omega
  have hx' : -(K : ℤ) ≤ x ∧ x ≤ (K : ℤ) := abs_le.mp hx
  rw [symRep_apply, hdiv2]
  by_cases hnonneg : 0 ≤ x
  · have hm : x.toNat ≤ K := by omega
    have hx_eq : (x : ZMod (2 * K + 1)) = ((x.toNat : ℕ) : ZMod (2 * K + 1)) := by
      have hzn : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hnonneg
      conv_lhs => rw [← hzn, Int.cast_natCast]
    have hval : (x : ZMod (2 * K + 1)).val = x.toNat := by
      rw [hx_eq]
      exact ZMod.val_natCast_of_lt (by omega : x.toNat < 2 * K + 1)
    split_ifs <;> omega
  · have hneg : x < 0 := by omega
    let r : ℕ := (2 * K + 1) - (-x).toNat
    have hr_lo : K + 1 ≤ r := by omega
    have hr_hi : r < 2 * K + 1 := by omega
    have hx_eq : (x : ZMod (2 * K + 1)) = (r : ZMod (2 * K + 1)) := by
      have hzr : (r : ℤ) = x + ((2 * K + 1 : ℕ) : ℤ) := by omega
      have hcast : ((r : ℕ) : ZMod (2 * K + 1)) = ((x + ((2 * K + 1 : ℕ) : ℤ) : ℤ) :
          ZMod (2 * K + 1)) := by
        rw [← Int.cast_natCast, hzr]
      rw [hcast, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]
    have hval : (x : ZMod (2 * K + 1)).val = r := by
      rw [hx_eq]
      exact ZMod.val_natCast_of_lt hr_hi
    split_ifs <;> omega

lemma mem_fourierModeBox_symModeLift (K : ℕ) (mod : Fin 2 → ZMod (2 * K + 1)) :
    symModeLift K mod ∈ fourierModeBox K := by
  rw [mem_fourierModeBox_iff]
  have habs : ∀ z : ZMod (2 * K + 1), |symRep (2 * K + 1) z| ≤ K := fun z ↦ by
    have hle := abs_symRep_le (N := 2 * K + 1) z
    have hcast : |(symRep (2 * K + 1) z : ℝ)| ≤ (K : ℝ) + 1 / 2 := by
      have hN : (((2 * K + 1 : ℕ) : ℝ) / 2) = (K : ℝ) + 1 / 2 := by push_cast; ring
      exact hle.trans_eq hN
    have hz_lt : (|symRep (2 * K + 1) z| : ℤ) < (K : ℤ) + 1 := by
      have hr : ((|symRep (2 * K + 1) z| : ℤ) : ℝ) < ((K : ℤ) + 1 : ℝ) := by
        rw [Int.cast_abs]
        push_cast
        linarith
      exact_mod_cast hr
    omega
  exact ⟨habs (mod 0), habs (mod 1)⟩

lemma symModeLift_cast_of_mem {K : ℕ} {k : Fin 2 → ℤ} (hk : k ∈ fourierModeBox K) :
    symModeLift K (fun i ↦ (k i : ZMod (2 * K + 1))) = k := by
  rw [mem_fourierModeBox_iff] at hk
  ext i
  fin_cases i
  · exact symRep_intCast_of_abs_le hk.1
  · exact symRep_intCast_of_abs_le hk.2

lemma cast_symModeLift (K : ℕ) (mod : Fin 2 → ZMod (2 * K + 1)) :
    (fun i ↦ (symModeLift K mod i : ZMod (2 * K + 1))) = mod := by
  ext i
  exact zmodCast_symRep (mod i)

lemma cast_eq_iff_eq_symModeLift {K : ℕ} {n : Fin 2 → ℤ} (hn : n ∈ fourierModeBox K)
    (mod : Fin 2 → ZMod (2 * K + 1)) :
    (fun i ↦ (n i : ZMod (2 * K + 1))) = mod ↔ n = symModeLift K mod := by
  constructor
  · intro h
    rw [← h, symModeLift_cast_of_mem hn]
  · rintro rfl
    exact cast_symModeLift K mod

lemma sum_fourierModeBox_eq_sum_zmod {M : Type*} [AddCommMonoid M] (K : ℕ)
    (f : (Fin 2 → ℤ) → M) :
    ∑ k ∈ fourierModeBox K, f k =
      ∑ mod : Fin 2 → ZMod (2 * K + 1), f (symModeLift K mod) := by
  refine Finset.sum_bij' (fun k _ ↦ fun i ↦ (k i : ZMod (2 * K + 1)))
    (fun mod _ ↦ symModeLift K mod) ?_ ?_ ?_ ?_ ?_
  · intro k _; exact Finset.mem_univ _
  · intro mod _; exact mem_fourierModeBox_symModeLift K mod
  · intro k hk; exact symModeLift_cast_of_mem hk
  · intro mod _; exact cast_symModeLift K mod
  · intro k hk; rw [symModeLift_cast_of_mem hk]

/-! ### 2. Exact Quadrature of `gridDFT` on $\mathcal{P}_h \mathcal{P}_N$ -/

private lemma sum_zmod_stdAddChar (N : ℕ) [NeZero N] (a : ZMod N) :
    ∑ i : ZMod N, ZMod.stdAddChar (a * i) = if a = 0 then (N : ℂ) else 0 := by
  split_ifs with ha
  · subst ha
    simp [ZMod.card]
  · let S : ℂ := ∑ i : ZMod N, ZMod.stdAddChar (a * i)
    have hshift : ZMod.stdAddChar a * S = S := by
      dsimp only [S]
      rw [Finset.mul_sum]
      have h1 : ∀ i : ZMod N, ZMod.stdAddChar a * ZMod.stdAddChar (a * i) =
          ZMod.stdAddChar (a * (i + 1)) := fun i ↦ by
        rw [← AddChar.map_add_eq_mul]
        congr 1; ring
      simp_rw [h1]
      exact Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl
    have hne : ZMod.stdAddChar a ≠ 1 := by
      intro heq
      apply ha
      apply ZMod.injective_stdAddChar
      simpa only [AddChar.map_zero_eq_one] using heq
    have hprod : (ZMod.stdAddChar a - 1) * S = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hne)

/-- Half-cell phase factor $\exp(-\pi i (k_0 + k_1) / N)$ arising from the cell-centered grid
coordinates $p_j = (j - 1/2)/N$. -/
def gridHalfPhase (N : ℕ) (k : Fin 2 → ℤ) : ℂ :=
  Complex.exp (((-Real.pi * ((k 0 : ℝ) + (k 1 : ℝ)) / (N : ℝ) : ℝ) : ℂ) * Complex.I)

lemma gridHalfPhase_zero (N : ℕ) : gridHalfPhase N 0 = 1 := by
  unfold gridHalfPhase
  simp

lemma norm_gridHalfPhase (N : ℕ) (k : Fin 2 → ℤ) : ‖gridHalfPhase N k‖ = 1 := by
  unfold gridHalfPhase
  exact Complex.norm_exp_ofReal_mul_I _

private lemma mFourier_gridPoint_eq {N : ℕ} [NeZero N] (n : Fin 2 → ℤ) (p : GridIdx N) :
    UnitAddTorus.mFourier n (gridPoint N p) =
      gridHalfPhase N n *
        ZMod.stdAddChar ((n 0 : ZMod N) * p.1) *
        ZMod.stdAddChar ((n 1 : ZMod N) * p.2) := by
  have hpt : gridPoint N p =
      fun i : Fin 2 ↦ (((((match i with | 0 => p.1 | 1 => p.2).val : ℝ) - 1 / 2) /
        (N : ℝ) : ℝ) : UnitAddCircle) := by
    ext i
    fin_cases i
    · dsimp; rw [gridPoint_zero, gridCoord_def]
    · dsimp; rw [gridPoint_one, gridCoord_def]
  rw [hpt, TauCeti.UnitAddTorus.mFourier_coe_apply, Fin.sum_univ_two]
  have hcast0 : ZMod.stdAddChar ((n 0 : ZMod N) * p.1) =
      Complex.exp (2 * Real.pi * Complex.I * (n 0 : ℂ) * (p.1.val : ℂ) / (N : ℂ)) := by
    have hcoe : ((n 0 * (p.1.val : ℤ) : ℤ) : ZMod N) = (n 0 : ZMod N) * p.1 := by
      push_cast; simp
    rw [← hcoe, ZMod.stdAddChar_coe]
    congr 1; push_cast; ring
  have hcast1 : ZMod.stdAddChar ((n 1 : ZMod N) * p.2) =
      Complex.exp (2 * Real.pi * Complex.I * (n 1 : ℂ) * (p.2.val : ℂ) / (N : ℂ)) := by
    have hcoe : ((n 1 * (p.2.val : ℤ) : ℤ) : ZMod N) = (n 1 : ZMod N) * p.2 := by
      push_cast; simp
    rw [← hcoe, ZMod.stdAddChar_coe]
    congr 1; push_cast; ring
  rw [hcast0, hcast1, gridHalfPhase, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  push_cast
  field_simp [hN]
  ring

private lemma sum_gridIdx_stdAddChar_mul_mFourier {K : ℕ} {n : Fin 2 → ℤ}
    (hn : n ∈ fourierModeBox K) (mod : Fin 2 → ZMod (2 * K + 1)) :
    (∑ p : GridIdx (2 * K + 1),
        ZMod.stdAddChar (-(mod 0 * p.1)) * ZMod.stdAddChar (-(mod 1 * p.2)) *
          UnitAddTorus.mFourier n (gridPoint (2 * K + 1) p)) =
      if n = symModeLift K mod then
        ((2 * K + 1 : ℕ) : ℂ) ^ 2 * gridHalfPhase (2 * K + 1) (symModeLift K mod)
      else 0 := by
  let N := 2 * K + 1
  have hterm : ∀ p : GridIdx N,
      ZMod.stdAddChar (-(mod 0 * p.1)) * ZMod.stdAddChar (-(mod 1 * p.2)) *
          UnitAddTorus.mFourier n (gridPoint N p) =
        gridHalfPhase N n *
          (ZMod.stdAddChar (((n 0 : ZMod N) - mod 0) * p.1) *
            ZMod.stdAddChar (((n 1 : ZMod N) - mod 1) * p.2)) := fun p ↦ by
    rw [mFourier_gridPoint_eq]
    have h0 : ZMod.stdAddChar (-(mod 0 * p.1)) * ZMod.stdAddChar ((n 0 : ZMod N) * p.1) =
        ZMod.stdAddChar (((n 0 : ZMod N) - mod 0) * p.1) := by
      rw [← AddChar.map_add_eq_mul]; congr 1; ring
    have h1 : ZMod.stdAddChar (-(mod 1 * p.2)) * ZMod.stdAddChar ((n 1 : ZMod N) * p.2) =
        ZMod.stdAddChar (((n 1 : ZMod N) - mod 1) * p.2) := by
      rw [← AddChar.map_add_eq_mul]; congr 1; ring
    calc ZMod.stdAddChar (-(mod 0 * p.1)) * ZMod.stdAddChar (-(mod 1 * p.2)) *
          (gridHalfPhase N n * ZMod.stdAddChar ((n 0 : ZMod N) * p.1) *
            ZMod.stdAddChar ((n 1 : ZMod N) * p.2))
        = gridHalfPhase N n *
            ((ZMod.stdAddChar (-(mod 0 * p.1)) * ZMod.stdAddChar ((n 0 : ZMod N) * p.1)) *
            (ZMod.stdAddChar (-(mod 1 * p.2)) * ZMod.stdAddChar ((n 1 : ZMod N) * p.2))) := by
          ring
      _ = _ := by rw [h0, h1]
  rw [Finset.sum_congr rfl fun p _ ↦ hterm p, ← Finset.mul_sum, Fintype.sum_prod_type]
  have hfactor :
      (∑ x : ZMod N, ∑ y : ZMod N,
        ZMod.stdAddChar (((n 0 : ZMod N) - mod 0) * x) *
          ZMod.stdAddChar (((n 1 : ZMod N) - mod 1) * y)) =
        (∑ x : ZMod N, ZMod.stdAddChar (((n 0 : ZMod N) - mod 0) * x)) *
          (∑ y : ZMod N, ZMod.stdAddChar (((n 1 : ZMod N) - mod 1) * y)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hfactor, sum_zmod_stdAddChar, sum_zmod_stdAddChar]
  have heq_iff : (n 0 : ZMod N) - mod 0 = 0 ∧ (n 1 : ZMod N) - mod 1 = 0 ↔
      n = symModeLift K mod := by
    rw [sub_eq_zero, sub_eq_zero, ← cast_eq_iff_eq_symModeLift hn mod]
    constructor
    · intro h; ext i; fin_cases i <;> [exact h.1; exact h.2]
    · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
  by_cases h : n = symModeLift K mod
  · obtain ⟨h0, h1⟩ := heq_iff.mpr h
    subst h
    simp only [h0, h1, ↓reduceIte]
    ring
  · have hnot : ¬((n 0 : ZMod N) - mod 0 = 0 ∧ (n 1 : ZMod N) - mod 1 = 0) :=
      fun hc ↦ h (heq_iff.mp hc)
    rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc h)]
    by_cases h0 : (n 0 : ZMod N) - mod 0 = 0
    · have h1 : (n 1 : ZMod N) - mod 1 ≠ 0 := fun hc ↦ hnot ⟨h0, hc⟩
      simp [h0, h1]
    · simp [h0]

/-- Exact quadrature identity for the 2D discrete Fourier transform of
`gridSample (fourierProjOfL2 K d u)` at `N = 2 * K + 1`. -/
theorem gridDFT_gridSample_fourierProjOfL2 (K d : ℕ)
    (u : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1))
    (mod : Fin 2 → ZMod (2 * K + 1)) :
    gridDFT (gridSample (N := 2 * K + 1) (fourierProjOfL2 K d u)) mod =
      ((2 * K + 1 : ℕ) : ℂ) ^ 2 * gridHalfPhase (2 * K + 1) (symModeLift K mod) *
        (((UnitAddTorus.torusCosCoeff u (symModeLift K mod) : ℝ) : ℂ) +
          ((UnitAddTorus.torusSinCoeff u (symModeLift K mod) : ℝ) : ℂ) * Complex.I) := by
  let N := 2 * K + 1
  let c : (Fin 2 → ℤ) → ℂ := fun n ↦
    ((UnitAddTorus.torusCosCoeff u n : ℝ) : ℂ) +
      ((UnitAddTorus.torusSinCoeff u n : ℝ) : ℂ) * Complex.I
  rw [gridDFT_eq_sum_gridIdx]
  have hval : ∀ p : GridIdx N,
      ((gridSample (N := N) (fourierProjOfL2 K d u) p : ℝ) : ℂ) =
        ∑ n ∈ fourierModeBox K, c n * UnitAddTorus.mFourier n (gridPoint N p) := fun p ↦ by
    rw [gridSample_apply]
    exact fourierProjOfL2_coe_complex K d u (gridPoint N p)
  simp_rw [hval, Finset.mul_sum, mul_left_comm _ (c _)]
  rw [Finset.sum_comm]
  have hterm : ∀ n ∈ fourierModeBox K,
      ∑ p : GridIdx N, c n * (ZMod.stdAddChar (-(mod 0 * p.1)) *
          ZMod.stdAddChar (-(mod 1 * p.2)) * UnitAddTorus.mFourier n (gridPoint N p)) =
        c n * (if n = symModeLift K mod then
          (N : ℂ) ^ 2 * gridHalfPhase N (symModeLift K mod) else 0) := fun n hn ↦ by
    rw [← Finset.mul_sum, sum_gridIdx_stdAddChar_mul_mFourier hn mod]
  rw [Finset.sum_congr rfl hterm]
  have hmem := mem_fourierModeBox_symModeLift K mod
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', hmem, ↓reduceIte]
  dsimp only [c, N]
  ring

theorem norm_sq_gridDFT_gridSample_fourierProjOfL2 (K d : ℕ)
    (u : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1))
    (mod : Fin 2 → ZMod (2 * K + 1)) :
    ‖gridDFT (gridSample (N := 2 * K + 1) (fourierProjOfL2 K d u)) mod‖ ^ 2 =
      ((2 * K + 1 : ℕ) : ℝ) ^ 4 *
        (UnitAddTorus.torusCosCoeff u (symModeLift K mod) ^ 2 +
          UnitAddTorus.torusSinCoeff u (symModeLift K mod) ^ 2) := by
  rw [gridDFT_gridSample_fourierProjOfL2, norm_mul, norm_mul, norm_pow, Complex.norm_natCast,
    norm_gridHalfPhase, mul_one, mul_pow, ← pow_mul]
  have hc : ‖((UnitAddTorus.torusCosCoeff u (symModeLift K mod) : ℝ) : ℂ) +
      ((UnitAddTorus.torusSinCoeff u (symModeLift K mod) : ℝ) : ℂ) * Complex.I‖ ^ 2 =
      UnitAddTorus.torusCosCoeff u (symModeLift K mod) ^ 2 +
        UnitAddTorus.torusSinCoeff u (symModeLift K mod) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [sq]
  rw [hc]

/-! ### 3. Discrete Parseval Identities, Eigenvalue Comparisons, and Mean Identity -/

theorem l2Norm_sq_gridSample_fourierProjOfL2 (K d : ℕ)
    (u : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1)) :
    (l2Norm (gridSample (N := 2 * K + 1) (fourierProjOfL2 K d u))) ^ 2 =
      ∑ k ∈ fourierModeBox K,
        (UnitAddTorus.torusCosCoeff u k ^ 2 + UnitAddTorus.torusSinCoeff u k ^ 2) := by
  rw [l2Norm_sq_eq_sum_norm_gridDFT]
  simp_rw [norm_sq_gridDFT_gridSample_fourierProjOfL2, ← Finset.mul_sum]
  have hN : ((2 * K + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 4 hN), one_mul]
  exact (sum_fourierModeBox_eq_sum_zmod K (fun k ↦
    UnitAddTorus.torusCosCoeff u k ^ 2 + UnitAddTorus.torusSinCoeff u k ^ 2)).symm

theorem l2Norm_gridSample_fourierProjOfL2_le (K d : ℕ)
    (u : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1)) :
    l2Norm (gridSample (N := 2 * K + 1) (fourierProjOfL2 K d u)) ≤ ‖u‖ := by
  have hhs := UnitAddTorus.hasSum_norm_sq_periodicBoxMeasure zero_lt_one u
  have hle : (l2Norm (gridSample (N := 2 * K + 1) (fourierProjOfL2 K d u))) ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [l2Norm_sq_gridSample_fourierProjOfL2]
    have hsub := hhs.summable.sum_le_tsum (fourierModeBox K) fun k _ ↦ by
      rw [one_pow, one_mul]; exact add_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [hhs.tsum_eq] at hsub
    simpa only [one_pow, one_mul] using hsub
  nlinarith [l2Norm_nonneg (gridSample (N := 2 * K + 1) (fourierProjOfL2 K d u)), norm_nonneg u]

theorem laplacianEigenval_le_periodicFreqSq (K : ℕ) (mod : Fin 2 → ZMod (2 * K + 1)) :
    laplacianEigenval (2 * K + 1) mod ≤ UnitAddTorus.periodicFreqSq 1 (symModeLift K mod) := by
  let N := 2 * K + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  have h1d : ∀ z : ZMod N,
      4 * (N : ℝ) ^ 2 * (Real.sin (Real.pi * (symRep N z : ℝ) / N)) ^ 2 ≤
        (2 * Real.pi * (symRep N z : ℝ) / 1) ^ 2 := fun z ↦ by
    have hsin : |Real.sin (Real.pi * (symRep N z : ℝ) / N)| ≤
        |Real.pi * (symRep N z : ℝ) / N| :=
      Real.abs_sin_le_abs
    have hsq : (Real.sin (Real.pi * (symRep N z : ℝ) / N)) ^ 2 ≤
        (Real.pi * (symRep N z : ℝ) / N) ^ 2 := by
      rw [← sq_abs (Real.sin _), ← sq_abs (Real.pi * _ / N)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    have hmul := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 4 * (N : ℝ) ^ 2 by positivity)
    refine hmul.trans_eq ?_
    field_simp [hN_pos.ne']
    ring
  rw [laplacianEigenval_apply, UnitAddTorus.periodicFreqSq_def, Fin.sum_univ_two]
  have h0 := h1d (mod 0)
  have h1 := h1d (mod 1)
  simp only [symModeLift_apply]
  linarith

theorem four_div_pi_sq_mul_periodicFreqSq_le_laplacianEigenval (K : ℕ)
    (mod : Fin 2 → ZMod (2 * K + 1)) :
    (4 / Real.pi ^ 2) * UnitAddTorus.periodicFreqSq 1 (symModeLift K mod) ≤
      laplacianEigenval (2 * K + 1) mod := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have heq : (4 / Real.pi ^ 2) * UnitAddTorus.periodicFreqSq 1 (symModeLift K mod) =
      16 * ((symRep (2 * K + 1) (mod 0) : ℝ) ^ 2 +
        (symRep (2 * K + 1) (mod 1) : ℝ) ^ 2) := by
    rw [UnitAddTorus.periodicFreqSq_def, Fin.sum_univ_two, symModeLift_apply, symModeLift_apply]
    field_simp [hpi]
    ring
  rw [heq]
  exact sixteen_mul_sq_symRep_le_laplacianEigenval mod

theorem gradNorm_sq_gridSample_fourierProjOfL2_eq (K d : ℕ)
    (u : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1)) :
    (gradNorm (gridSample (N := 2 * K + 1) (fourierProjOfL2 K d u))) ^ 2 =
      ∑ mod : Fin 2 → ZMod (2 * K + 1),
        laplacianEigenval (2 * K + 1) mod *
          (UnitAddTorus.torusCosCoeff u (symModeLift K mod) ^ 2 +
            UnitAddTorus.torusSinCoeff u (symModeLift K mod) ^ 2) := by
  rw [gradNorm_sq_eq_sum_norm_gridDFT]
  simp_rw [norm_sq_gridDFT_gridSample_fourierProjOfL2]
  have hmul : ∀ mod : Fin 2 → ZMod (2 * K + 1),
      laplacianEigenval (2 * K + 1) mod * (((2 * K + 1 : ℕ) : ℝ) ^ 4 *
          (UnitAddTorus.torusCosCoeff u (symModeLift K mod) ^ 2 +
            UnitAddTorus.torusSinCoeff u (symModeLift K mod) ^ 2)) =
        ((2 * K + 1 : ℕ) : ℝ) ^ 4 * (laplacianEigenval (2 * K + 1) mod *
          (UnitAddTorus.torusCosCoeff u (symModeLift K mod) ^ 2 +
            UnitAddTorus.torusSinCoeff u (symModeLift K mod) ^ 2)) := fun _ ↦ by ring
  simp_rw [hmul, ← Finset.mul_sum, ← mul_assoc]
  have hN : ((2 * K + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [inv_mul_cancel₀ (pow_ne_zero 4 hN), one_mul]

theorem gradNorm_gridSample_fourierProjOfL2_le (K d : ℕ)
    (u : UnitAddTorus.PeriodicSobolev 2 1 1) :
    gradNorm (gridSample (N := 2 * K + 1) (fourierProjOfL2 K d u.val)) ≤ ‖u‖ := by
  have hsq : (gradNorm (gridSample (N := 2 * K + 1) (fourierProjOfL2 K d u.val))) ^ 2 ≤
      ‖u‖ ^ 2 := by
    rw [gradNorm_sq_gridSample_fourierProjOfL2_eq]
    have hle1 : ∑ mod : Fin 2 → ZMod (2 * K + 1),
          laplacianEigenval (2 * K + 1) mod *
            (UnitAddTorus.torusCosCoeff u.val (symModeLift K mod) ^ 2 +
              UnitAddTorus.torusSinCoeff u.val (symModeLift K mod) ^ 2) ≤
        ∑ mod : Fin 2 → ZMod (2 * K + 1),
          UnitAddTorus.periodicFreqSq 1 (symModeLift K mod) *
            (UnitAddTorus.torusCosCoeff u.val (symModeLift K mod) ^ 2 +
              UnitAddTorus.torusSinCoeff u.val (symModeLift K mod) ^ 2) :=
      Finset.sum_le_sum fun mod _ ↦ mul_le_mul_of_nonneg_right
        (laplacianEigenval_le_periodicFreqSq K mod) (by positivity)
    rw [← sum_fourierModeBox_eq_sum_zmod K (fun k ↦ UnitAddTorus.periodicFreqSq 1 k *
      (UnitAddTorus.torusCosCoeff u.val k ^ 2 + UnitAddTorus.torusSinCoeff u.val k ^ 2))] at hle1
    have hhs := UnitAddTorus.hasSum_periodicGradEnergy u
    have hsub := hhs.summable.sum_le_tsum (fourierModeBox K) fun k _ ↦ by
      rw [one_pow, one_mul]
      exact mul_nonneg (UnitAddTorus.periodicFreqSq_nonneg 1 k) (by positivity)
    rw [hhs.tsum_eq] at hsub
    have hge : UnitAddTorus.periodicGradEnergy 2 1 u ≤ ‖u‖ ^ 2 := by
      rw [UnitAddTorus.norm_sq_one_eq_L2_add_periodicGradEnergy u]
      exact le_add_of_nonneg_left (sq_nonneg _)
    have hsub' : ∑ k ∈ fourierModeBox K, UnitAddTorus.periodicFreqSq 1 k *
        (UnitAddTorus.torusCosCoeff u.val k ^ 2 + UnitAddTorus.torusSinCoeff u.val k ^ 2) ≤
        UnitAddTorus.periodicGradEnergy 2 1 u := by
      simpa only [one_pow, one_mul] using hsub
    exact hle1.trans (hsub'.trans hge)
  nlinarith [gradNorm_nonneg (gridSample (N := 2 * K + 1) (fourierProjOfL2 K d u.val)),
    norm_nonneg u]

theorem gridMean_gridSample_fourierProjOfL2 (K d : ℕ)
    (u : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1)) :
    gridMean (gridSample (N := 2 * K + 1) (fourierProjOfL2 K d u)) =
      UnitAddTorus.torusCosCoeff u 0 := by
  let f := gridSample (N := 2 * K + 1) (fourierProjOfL2 K d u)
  have hdft0 := gridDFT_eq_sum_gridIdx f 0
  simp only [Pi.zero_apply, zero_mul, neg_zero, AddChar.map_zero_eq_one, one_mul] at hdft0
  have hN : ((2 * K + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmeanC : ((gridMean f : ℝ) : ℂ) = (((2 * K + 1 : ℕ) : ℂ) ^ 2)⁻¹ * gridDFT f 0 := by
    rw [gridMean_def, cellInner_def, meshSize_eq, inv_pow]
    simp only [mul_one]
    push_cast
    rw [hdft0]
  rw [gridDFT_gridSample_fourierProjOfL2 K d u 0, symModeLift_zero, gridHalfPhase_zero,
    UnitAddTorus.torusSinCoeff_zero] at hmeanC
  simp only [mul_one, Complex.ofReal_zero, zero_mul, add_zero] at hmeanC
  have hC : ((gridMean f : ℝ) : ℂ) = ((UnitAddTorus.torusCosCoeff u 0 : ℝ) : ℂ) := by
    rw [hmeanC]
    field_simp [hN]
  exact Complex.ofReal_injective hC

lemma torusCosCoeff_toPeriodicL2_zero {k : ℕ} (v : TorusCk k) :
    UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 v) 0 =
      ∫ z : UnitAddTorus (Fin 2), v z := by
  rw [UnitAddTorus.torusCosCoeff_zero, integral_congr_ae (TorusCk.toPeriodicL2_ae v)]

theorem gridMean_gridSample_fourierProj (K d : ℕ) {k : ℕ} (v : TorusCk k) :
    gridMean (gridSample (N := 2 * K + 1) (fourierProj K d v)) =
      ∫ z : UnitAddTorus (Fin 2), v z := by
  rw [fourierProj_eq, gridMean_gridSample_fourierProjOfL2, torusCosCoeff_toPeriodicL2_zero]

theorem hMinusOneNorm_sq_gridSample_fourierProjOfL2 (K d : ℕ)
    (u : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1))
    (h0 : UnitAddTorus.torusCosCoeff u 0 = 0) :
    ∃ hmean : gridMean (gridSample (N := 2 * K + 1) (fourierProjOfL2 K d u)) = 0,
      (hMinusOneNorm ⟨gridSample (N := 2 * K + 1) (fourierProjOfL2 K d u),
        (mem_meanZeroGrid_iff _).mpr hmean⟩) ^ 2 =
        ∑ mod ∈ Finset.univ.erase (0 : Fin 2 → ZMod (2 * K + 1)),
          (laplacianEigenval (2 * K + 1) mod)⁻¹ *
            (UnitAddTorus.torusCosCoeff u (symModeLift K mod) ^ 2 +
              UnitAddTorus.torusSinCoeff u (symModeLift K mod) ^ 2) := by
  have hmean : gridMean (gridSample (N := 2 * K + 1) (fourierProjOfL2 K d u)) = 0 := by
    rw [gridMean_gridSample_fourierProjOfL2, h0]
  refine ⟨hmean, ?_⟩
  rw [hMinusOneNorm_sq_eq_sum_norm_gridDFT]
  simp_rw [norm_sq_gridDFT_gridSample_fourierProjOfL2]
  have hsum : ∑ mod : Fin 2 → ZMod (2 * K + 1),
      (if mod = 0 then (0 : ℝ) else (laplacianEigenval (2 * K + 1) mod)⁻¹) *
        (((2 * K + 1 : ℕ) : ℝ) ^ 4 *
          (UnitAddTorus.torusCosCoeff u (symModeLift K mod) ^ 2 +
            UnitAddTorus.torusSinCoeff u (symModeLift K mod) ^ 2)) =
      ((2 * K + 1 : ℕ) : ℝ) ^ 4 *
        ∑ mod ∈ Finset.univ.erase (0 : Fin 2 → ZMod (2 * K + 1)),
          (laplacianEigenval (2 * K + 1) mod)⁻¹ *
            (UnitAddTorus.torusCosCoeff u (symModeLift K mod) ^ 2 +
              UnitAddTorus.torusSinCoeff u (symModeLift K mod) ^ 2) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 2 → ZMod (2 * K + 1)))]
    simp only [↓reduceIte, zero_mul, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun mod hm ↦ ?_
    have hm0 : mod ≠ 0 := (Finset.mem_erase.mp hm).1
    rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hm0)]
    ring
  rw [hsum, ← mul_assoc]
  have hN : ((2 * K + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [inv_mul_cancel₀ (pow_ne_zero 4 hN), one_mul]

/-! ### 4. Mass Conservation (2.13) and Temporal Finite-Difference Bounds (2.21) -/

private lemma lowerL_Phi_t_ae_eq {T : ℝ} (hT : 0 < T) {Φ Φ_t : ℝ → TorusCk 2}
    (hR : InRegularityClass T Φ)
    (hd : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ Φ Φ_t 1) :
    ∃ (B₆ M₁ : ℝ) (Φ_t_cont Φ_tt : ℝ → TorusCk 0),
      0 ≤ B₆ ∧ 0 ≤ M₁ ∧
      (∀ t ∈ Icc 0 T,
        ∃ hmem : UnitAddTorus.MemPeriodicSobolev 1 6 (TorusCk.toPeriodicL2 (Φ t)),
          ‖(⟨TorusCk.toPeriodicL2 (Φ t), hmem⟩ : UnitAddTorus.PeriodicSobolev 2 1 6)‖ ≤ B₆ ∧
          ∃ w : TorusCk 4, (∀ z, w z = Φ t z) ∧
            ‖w‖ ≤ ‖(periodicSobolevToTorusCk (k := 4) (m := 6) (by omega))‖ * B₆) ∧
      ContinuousOn Φ_t_cont (Icc 0 T) ∧
      (fun t ↦ TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ_t t)) =ᵐ[volume.restrict (Ioo 0 T)]
        Φ_t_cont ∧
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
        (fun t ↦ TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ t)) Φ_t_cont 1 ∧
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
        (fun t ↦ TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ_t t)) Φ_tt 1 ∧
      IntegrableOn (fun t ↦ ‖Φ_tt t‖ ^ 2) (Ioo 0 T) ∧
      (∀ t ∈ Icc 0 T,
        ∃ hmem : UnitAddTorus.MemPeriodicSobolev 1 1 (TorusCk.toPeriodicL2 (Φ_t_cont t)),
          ‖(⟨TorusCk.toPeriodicL2 (Φ_t_cont t), hmem⟩ :
            UnitAddTorus.PeriodicSobolev 2 1 1)‖ ≤ M₁) := by
  obtain ⟨⟨B₆, hB₆, hreg6⟩, ⟨Φ'_t, Φ_t_cont, M₁, hM₁, hd1', hcont_t, hae', ⟨Φ_tt, hd2', hint2⟩,
      hreg1⟩⟩ := regularity_consequences hT hR
  have hae_d : Φ_t =ᵐ[volume.restrict (Ioo 0 T)] Φ'_t := hd.ae_eq hd1'
  have hae_mid :
      (fun t ↦ TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ_t t)) =ᵐ[volume.restrict (Ioo 0 T)]
        fun t ↦ TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ'_t t) :=
    hae_d.mono fun _ ht ↦ by dsimp only; rw [ht]
  have hae_low : (fun t ↦ TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ_t t))
      =ᵐ[volume.restrict (Ioo 0 T)] Φ_t_cont :=
    hae_mid.trans hae'
  have hd_low : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ t)) Φ_t_cont 1 :=
    (hd1'.clm_comp (TorusCk.toLowerL (by omega : 0 ≤ 2))).congr_ae_deriv hae'
  have hd2_low : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ_t t)) Φ_tt 1 :=
    hd2'.congr_ae hae_mid.symm
  exact ⟨B₆, M₁, Φ_t_cont, Φ_tt, hB₆, hM₁, hreg6, hcont_t, hae_low, hd_low, hd2_low,
    hint2, hreg1⟩

private lemma integral_Φ_t_cont_eq_zero {θ₀ ε T ε₀ : ℝ} (hT : 0 < T) (hε₀ : 0 < ε₀)
    {Φ Φ_t : ℝ → TorusCk 2} {Φ_t_cont : ℝ → TorusCk 0}
    (hΦ_cont : ContinuousOn Φ (Icc 0 T)) (hsep : HasStrictSeparation T ε₀ Φ)
    (hΦ_t_cont : ContinuousOn Φ_t_cont (Icc 0 T))
    (hae : (fun t ↦ TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ_t t)) =ᵐ[volume.restrict (Ioo 0 T)]
      Φ_t_cont)
    (hpde : SatisfiesCHPDE θ₀ ε T Φ Φ_t)
    {r : ℝ} (hr : r ∈ Icc 0 T) (w : TorusCk 4) (hw_eq : ∀ z, w z = Φ r z) :
    ∫ z : UnitAddTorus (Fin 2), Φ_t_cont r z = 0 := by
  obtain ⟨hw, hpde_r⟩ := continuousCH_pde_everywhere hT hε₀ hΦ_cont hsep hΦ_t_cont hae hpde
    hr w hw_eq
  let μ : TorusCk 2 := continuousChemPotentialCk (k := 2) θ₀ ε w hw
  have heq : (fun z : UnitAddTorus (Fin 2) ↦ Φ_t_cont r z) =
      fun z ↦ TorusCk.partialDerivL 0 (TorusCk.partialDerivL 0 μ) z +
        TorusCk.partialDerivL 1 (TorusCk.partialDerivL 1 μ) z := by
    funext z
    rw [hpde_r z, TorusCk.laplacianL_apply]
  have hi0 : Integrable (fun z ↦ TorusCk.partialDerivL 0 (TorusCk.partialDerivL 0 μ) z) volume :=
    (TorusCk.partialDerivL 0 (TorusCk.partialDerivL 0 μ)).continuous.integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hi1 : Integrable (fun z ↦ TorusCk.partialDerivL 1 (TorusCk.partialDerivL 1 μ) z) volume :=
    (TorusCk.partialDerivL 1 (TorusCk.partialDerivL 1 μ)).continuous.integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [heq, integral_add hi0 hi1, TorusCk.integral_partialDerivL_eq_zero,
    TorusCk.integral_partialDerivL_eq_zero, add_zero]

private lemma fourierCoeff_diff_eq_integral {T : ℝ} (_hT : 0 < T) {Φ : ℝ → TorusCk 2}
    {Φ_t_cont : ℝ → TorusCk 0} (hΦ_cont : ContinuousOn Φ (Icc 0 T))
    (hΦ_t_cont : ContinuousOn Φ_t_cont (Icc 0 T))
    (hd_low : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ t)) Φ_t_cont 1)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (k : Fin 2 → ℤ) :
    UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (Φ t - Φ s)) k =
      ∫ r in s..t, UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (Φ_t_cont r)) k ∧
    UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (Φ t - Φ s)) k =
      ∫ r in s..t, UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (Φ_t_cont r)) k := by
  let Lc : TorusCk 0 →L[ℝ] ℝ :=
    (UnitAddTorus.PeriodicSobolev.cosCoeffCLM (d := 2) (L := 1) (m := 0) k).comp
      (TorusCk.toPeriodicSobolev (m := 0))
  let Ls : TorusCk 0 →L[ℝ] ℝ :=
    (UnitAddTorus.PeriodicSobolev.sinCoeffCLM (d := 2) (L := 1) (m := 0) k).comp
      (TorusCk.toPeriodicSobolev (m := 0))
  have hΦ0_cont : ContinuousOn (fun r ↦ TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ r)) (Icc 0 T) :=
    (TorusCk.toLowerL (by omega : 0 ≤ 2)).continuous.comp_continuousOn hΦ_cont
  have hLc_int : IntegrableOn (fun r ↦ Lc (Φ_t_cont r)) (Ioo 0 T) :=
    ((Lc.continuous.comp_continuousOn hΦ_t_cont).integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hLs_int : IntegrableOn (fun r ↦ Ls (Φ_t_cont r)) (Ioo 0 T) :=
    ((Ls.continuous.comp_continuousOn hΦ_t_cont).integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hc_eq := (hd_low.clm_comp Lc).integral_eq_sub hLc_int
    (Lc.continuous.comp_continuousOn hΦ0_cont) EventuallyEq.rfl hs ht
  have hs_eq := (hd_low.clm_comp Ls).integral_eq_sub hLs_int
    (Ls.continuous.comp_continuousOn hΦ0_cont) EventuallyEq.rfl hs ht
  have hLc_sub : Lc (TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ t)) -
      Lc (TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ s)) =
      UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (Φ t - Φ s)) k := by
    rw [← map_sub Lc, ← map_sub (TorusCk.toLowerL (by omega : 0 ≤ 2))]
    simp [Lc, TorusCk.toPeriodicL2_toLowerL]
  have hLs_sub : Ls (TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ t)) -
      Ls (TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ s)) =
      UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (Φ t - Φ s)) k := by
    rw [← map_sub Ls, ← map_sub (TorusCk.toLowerL (by omega : 0 ≤ 2))]
    simp [Ls, TorusCk.toPeriodicL2_toLowerL]
  refine ⟨?_, ?_⟩
  · simpa only [Lc, ContinuousLinearMap.comp_apply,
      UnitAddTorus.PeriodicSobolev.cosCoeffCLM_apply, TorusCk.toPeriodicSobolev_val] using
      hLc_sub.symm.trans hc_eq.symm
  · simpa only [Ls, ContinuousLinearMap.comp_apply,
      UnitAddTorus.PeriodicSobolev.sinCoeffCLM_apply, TorusCk.toPeriodicSobolev_val] using
      hLs_sub.symm.trans hs_eq.symm

/-- Exact mass conservation (Equation (2.13)): along a regular Cahn--Hilliard solution $\Phi$,
both the spatial integral $\int_\Omega \Phi(t)$ and the grid mean
$\overline{\mathcal{P}_h \Phi_N(t)}$ are constant in time for $t \in [0, T]$. -/
theorem fourierProj_gridMean_eq_init {θ₀ ε T ε₀ : ℝ} (hT : 0 < T) (hε₀ : 0 < ε₀)
    {Φ Φ_t : ℝ → TorusCk 2} (hR : InRegularityClass T Φ) (hsep : HasStrictSeparation T ε₀ Φ)
    (hd : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ Φ Φ_t 1)
    (hpde : SatisfiesCHPDE θ₀ ε T Φ Φ_t) (K d : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ z : UnitAddTorus (Fin 2), Φ t z = ∫ z : UnitAddTorus (Fin 2), Φ 0 z ∧
      gridMean (gridSample (N := 2 * K + 1) (fourierProj K d (Φ t))) =
        ∫ z : UnitAddTorus (Fin 2), Φ 0 z := by
  obtain ⟨_, _, Φ_t_cont, _, _, _, hreg6, hcont_t, hae_low, hd_low, _, _, _⟩ :=
    lowerL_Phi_t_ae_eq hT hR hd
  have hΦ_cont : ContinuousOn Φ (Icc 0 T) := ((inRegularityClass_iff T Φ).mp hR).1
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hfdiff := (fourierCoeff_diff_eq_integral hT hΦ_cont hcont_t hd_low h0_mem ht 0).1
  have hint0 : ∫ r in (0 : ℝ)..t,
      UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (Φ_t_cont r)) 0 = 0 := by
    have hpt : ∀ r ∈ uIcc 0 t,
        UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (Φ_t_cont r)) 0 = 0 := fun r hr ↦ by
      rw [uIcc_of_le ht.1] at hr
      have hrT : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans ht.2⟩
      obtain ⟨_, _, w, hw_eq, _⟩ := hreg6 r hrT
      rw [torusCosCoeff_toPeriodicL2_zero]
      exact integral_Φ_t_cont_eq_zero hT hε₀ hΦ_cont hsep hcont_t hae_low hpde hrT w hw_eq
    rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_zero]
  rw [hint0, torusCosCoeff_toPeriodicL2_zero] at hfdiff
  have hsub_int : ∫ z : UnitAddTorus (Fin 2), (Φ t - Φ 0) z =
      (∫ z : UnitAddTorus (Fin 2), Φ t z) - ∫ z : UnitAddTorus (Fin 2), Φ 0 z := by
    have hi1 : Integrable (fun z ↦ Φ t z) volume :=
      (Φ t).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hi2 : Integrable (fun z ↦ Φ 0 z) volume :=
      (Φ 0).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    simp_rw [TorusCk.coe_sub]
    exact integral_sub hi1 hi2
  have heq_int : ∫ z : UnitAddTorus (Fin 2), Φ t z = ∫ z : UnitAddTorus (Fin 2), Φ 0 z :=
    sub_eq_zero.mp (hsub_int.symm.trans hfdiff)
  refine ⟨heq_int, ?_⟩
  rw [gridMean_gridSample_fourierProj, heq_int]

private lemma intervalIntegrable_fun_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | @insert k t hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_fun_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k t hk ih =>
    have hk_int : IntervalIntegrable (f k) volume a b := hf k (Finset.mem_insert_self k t)
    have ht_int : IntervalIntegrable (fun x ↦ ∑ i ∈ t, f i x) volume a b :=
      intervalIntegrable_fun_sum t f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hk]
    rw [intervalIntegral.integral_add hk_int ht_int,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma intervalIntegral_sq_le {s t : ℝ} (hst : s ≤ t) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc s t)) :
    (∫ r in s..t, f r) ^ 2 ≤ (t - s) * ∫ r in s..t, f r ^ 2 := by
  let S1 : ℝ := ∫ r in s..t, f r
  let S2 : ℝ := ∫ r in s..t, f r ^ 2
  have hquad : 0 ≤ ∫ r in s..t, ((t - s) * f r - S1) ^ 2 :=
    intervalIntegral.integral_nonneg hst fun _ _ ↦ sq_nonneg _
  have h1 : IntervalIntegrable f volume s t := hf.intervalIntegrable_of_Icc hst
  have h2 : IntervalIntegrable (fun r ↦ f r ^ 2) volume s t :=
    (hf.pow 2).intervalIntegrable_of_Icc hst
  have hA : IntervalIntegrable (fun r ↦ (t - s) ^ 2 * f r ^ 2) volume s t := h2.const_mul _
  have hB : IntervalIntegrable (fun r ↦ 2 * (t - s) * S1 * f r) volume s t := h1.const_mul _
  have h_exp : (fun r ↦ ((t - s) * f r - S1) ^ 2) =
      fun r ↦ ((t - s) ^ 2 * f r ^ 2 - 2 * (t - s) * S1 * f r) + S1 ^ 2 := by
    funext r; ring
  rw [h_exp, intervalIntegral.integral_add (hA.sub hB) intervalIntegrable_const,
    intervalIntegral.integral_sub hA hB, intervalIntegral.integral_const_mul ((t - s) ^ 2),
    intervalIntegral.integral_const_mul (2 * (t - s) * S1),
    intervalIntegral.integral_const, smul_eq_mul] at hquad
  change 0 ≤ (t - s) ^ 2 * S2 - 2 * (t - s) * S1 * S1 + (t - s) * S1 ^ 2 at hquad
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp
  · have hpos : 0 < t - s := sub_pos.mpr hlt
    nlinarith

/-- Uniform-in-$K$ temporal finite-difference bounds (Equation (2.21)):
there exist $C_4, C_5, C_6 \ge 0$ depending only on the regular solution $\Phi$ such that for
all $K, d \in \mathbb{N}$ ($N = 2K+1$) and $0 \le s \le t \le T$, the grid sample difference
$\Phi_N^t - \Phi_N^s$ is mean-zero and bounded by $C_4(t-s)$, $C_5(t-s)$, $C_6(t-s)$ in
$H_h^{-1}$, $\ell^2$, and $H_h^1$ respectively. -/
theorem temporal_diff_proj_bounds {θ₀ ε T ε₀ : ℝ} (hT : 0 < T) (hε₀ : 0 < ε₀)
    {Φ Φ_t : ℝ → TorusCk 2} (hR : InRegularityClass T Φ) (hsep : HasStrictSeparation T ε₀ Φ)
    (hd : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ Φ Φ_t 1)
    (hpde : SatisfiesCHPDE θ₀ ε T Φ Φ_t) :
    ∃ (C₄ C₅ C₆ : ℝ), 0 ≤ C₄ ∧ 0 ≤ C₅ ∧ 0 ≤ C₆ ∧
      ∀ (K d : ℕ) {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ T →
        let diff := gridSample (N := 2 * K + 1) (fourierProj K d (Φ t)) -
          gridSample (N := 2 * K + 1) (fourierProj K d (Φ s))
        ∃ hmean : gridMean diff = 0,
          hMinusOneNorm ⟨diff, (mem_meanZeroGrid_iff _).mpr hmean⟩ ≤ C₄ * (t - s) ∧
          l2Norm diff ≤ C₅ * (t - s) ∧
          gradNorm diff ≤ C₆ * (t - s) := by
  obtain ⟨_, M₁, Φ_t_cont, _, _, hM₁, _, hcont_t, _, hd_low, _, _, hreg1⟩ :=
    lowerL_Phi_t_ae_eq hT hR hd
  have hΦ_cont : ContinuousOn Φ (Icc 0 T) := ((inRegularityClass_iff T Φ).mp hR).1
  refine ⟨M₁ / 16, M₁ / 4, M₁, by positivity, by positivity, hM₁,
    fun K d s t hs hst ht ↦ ?_⟩
  have hs_mem : s ∈ Icc 0 T := ⟨hs, hst.trans ht⟩
  have ht_mem : t ∈ Icc 0 T := ⟨hs.trans hst, ht⟩
  have hcons_t := fourierProj_gridMean_eq_init hT hε₀ hR hsep hd hpde K d ht_mem
  have hcons_s := fourierProj_gridMean_eq_init hT hε₀ hR hsep hd hpde K d hs_mem
  have hdiff_eq : gridSample (N := 2 * K + 1) (fourierProj K d (Φ t)) -
      gridSample (N := 2 * K + 1) (fourierProj K d (Φ s)) =
      gridSample (N := 2 * K + 1) (fourierProj K d (Φ t - Φ s)) := by
    ext p
    simp only [Pi.sub_apply, gridSample_apply, fourierProj_sub, TorusCk.coe_sub]
  have hmean : gridMean (gridSample (N := 2 * K + 1) (fourierProj K d (Φ t)) -
      gridSample (N := 2 * K + 1) (fourierProj K d (Φ s))) = 0 := by
    rw [gridMean_sub, hcons_t.2, hcons_s.2, sub_self]
  let Lc (k : Fin 2 → ℤ) : TorusCk 0 →L[ℝ] ℝ :=
    (UnitAddTorus.PeriodicSobolev.cosCoeffCLM (d := 2) (L := 1) (m := 0) k).comp
      (TorusCk.toPeriodicSobolev (m := 0))
  let Ls (k : Fin 2 → ℤ) : TorusCk 0 →L[ℝ] ℝ :=
    (UnitAddTorus.PeriodicSobolev.sinCoeffCLM (d := 2) (L := 1) (m := 0) k).comp
      (TorusCk.toPeriodicSobolev (m := 0))
  have hgrad_bd : gradNorm (gridSample (N := 2 * K + 1) (fourierProj K d (Φ t - Φ s))) ≤
      M₁ * (t - s) := by
    have hsq : (gradNorm (gridSample (N := 2 * K + 1) (fourierProj K d (Φ t - Φ s)))) ^ 2 ≤
        (M₁ * (t - s)) ^ 2 := by
      rw [fourierProj_eq, gradNorm_sq_gridSample_fourierProjOfL2_eq]
      have hle1 : ∑ mod : Fin 2 → ZMod (2 * K + 1),
            laplacianEigenval (2 * K + 1) mod *
              (UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (Φ t - Φ s))
                  (symModeLift K mod) ^ 2 +
                UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (Φ t - Φ s))
                  (symModeLift K mod) ^ 2) ≤
          ∑ mod : Fin 2 → ZMod (2 * K + 1),
            (1 + UnitAddTorus.periodicFreqSq 1 (symModeLift K mod)) *
              (UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (Φ t - Φ s))
                  (symModeLift K mod) ^ 2 +
                UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (Φ t - Φ s))
                  (symModeLift K mod) ^ 2) := by
        refine Finset.sum_le_sum fun mod _ ↦ mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact (laplacianEigenval_le_periodicFreqSq K mod).trans (by linarith)
      rw [← sum_fourierModeBox_eq_sum_zmod K (fun k ↦ (1 + UnitAddTorus.periodicFreqSq 1 k) *
        (UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (Φ t - Φ s)) k ^ 2 +
          UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (Φ t - Φ s)) k ^ 2))] at hle1
      have hcont_sub := hcont_t.mono (Icc_subset_Icc hs ht)
      have hcs_mode : ∀ k : Fin 2 → ℤ,
          UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (Φ t - Φ s)) k ^ 2 +
            UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (Φ t - Φ s)) k ^ 2 ≤
          (t - s) * ∫ r in s..t,
            (UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (Φ_t_cont r)) k ^ 2 +
              UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (Φ_t_cont r)) k ^ 2) := fun k ↦ by
        obtain ⟨hc_eq, hs_eq⟩ :=
          fourierCoeff_diff_eq_integral hT hΦ_cont hcont_t hd_low hs_mem ht_mem k
        have hcc : ContinuousOn
            (fun r ↦ UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (Φ_t_cont r)) k) (Icc s t) :=
          ((Lc k).continuous.comp_continuousOn hcont_sub).congr fun r _ ↦ by simp [Lc]
        have hsc : ContinuousOn
            (fun r ↦ UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (Φ_t_cont r)) k) (Icc s t) :=
          ((Ls k).continuous.comp_continuousOn hcont_sub).congr fun r _ ↦ by simp [Ls]
        have h1 := intervalIntegral_sq_le hst hcc
        have h2 := intervalIntegral_sq_le hst hsc
        rw [← hc_eq] at h1
        rw [← hs_eq] at h2
        have hint_add : ∫ r in s..t,
            (UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (Φ_t_cont r)) k ^ 2 +
              UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (Φ_t_cont r)) k ^ 2) =
            (∫ r in s..t,
              UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (Φ_t_cont r)) k ^ 2) +
            (∫ r in s..t,
              UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (Φ_t_cont r)) k ^ 2) :=
          intervalIntegral.integral_add ((hcc.pow 2).intervalIntegrable_of_Icc hst)
            ((hsc.pow 2).intervalIntegrable_of_Icc hst)
        rw [hint_add]
        linarith
      have hint_term : ∀ k ∈ fourierModeBox K,
          IntervalIntegrable (fun r ↦ (1 + UnitAddTorus.periodicFreqSq 1 k) *
            (UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (Φ_t_cont r)) k ^ 2 +
              UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (Φ_t_cont r)) k ^ 2))
            volume s t := fun k _ ↦ by
        have hcc : ContinuousOn
            (fun r ↦ UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (Φ_t_cont r)) k) (Icc s t) :=
          ((Lc k).continuous.comp_continuousOn hcont_sub).congr fun r _ ↦ by simp [Lc]
        have hsc : ContinuousOn
            (fun r ↦ UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (Φ_t_cont r)) k) (Icc s t) :=
          ((Ls k).continuous.comp_continuousOn hcont_sub).congr fun r _ ↦ by simp [Ls]
        exact (continuousOn_const.mul ((hcc.pow 2).add (hsc.pow 2))).intervalIntegrable_of_Icc hst
      have hts_nn : 0 ≤ t - s := sub_nonneg.mpr hst
      have hle2 : ∑ k ∈ fourierModeBox K, (1 + UnitAddTorus.periodicFreqSq 1 k) *
            (UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (Φ t - Φ s)) k ^ 2 +
              UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (Φ t - Φ s)) k ^ 2) ≤
          (t - s) * ∫ r in s..t, ∑ k ∈ fourierModeBox K, (1 + UnitAddTorus.periodicFreqSq 1 k) *
            (UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (Φ_t_cont r)) k ^ 2 +
              UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (Φ_t_cont r)) k ^ 2) := by
        have hsum1 : ∑ k ∈ fourierModeBox K, (1 + UnitAddTorus.periodicFreqSq 1 k) *
              (UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (Φ t - Φ s)) k ^ 2 +
                UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (Φ t - Φ s)) k ^ 2) ≤
            ∑ k ∈ fourierModeBox K, (t - s) * ((1 + UnitAddTorus.periodicFreqSq 1 k) *
              ∫ r in s..t,
                (UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (Φ_t_cont r)) k ^ 2 +
                  UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (Φ_t_cont r)) k ^ 2)) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hpos : 0 ≤ 1 + UnitAddTorus.periodicFreqSq 1 k :=
            (UnitAddTorus.one_le_one_add_periodicFreqSq 1 k |> le_trans zero_le_one)
          have hmul := mul_le_mul_of_nonneg_left (hcs_mode k) hpos
          linarith
        refine hsum1.trans_eq ?_
        rw [← Finset.mul_sum]
        congr 1
        simp_rw [← intervalIntegral.integral_const_mul]
        exact (intervalIntegral_fun_sum (fourierModeBox K) (fun k r ↦
          (1 + UnitAddTorus.periodicFreqSq 1 k) *
            (UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (Φ_t_cont r)) k ^ 2 +
              UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (Φ_t_cont r)) k ^ 2))
          hint_term).symm
      have hpt_r : ∀ r ∈ Icc s t,
          ∑ k ∈ fourierModeBox K, (1 + UnitAddTorus.periodicFreqSq 1 k) *
            (UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (Φ_t_cont r)) k ^ 2 +
              UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (Φ_t_cont r)) k ^ 2) ≤
            M₁ ^ 2 := fun r hr ↦ by
        obtain ⟨hmem, hbd⟩ := hreg1 r ⟨hs.trans hr.1, hr.2.trans ht⟩
        let P : UnitAddTorus.PeriodicSobolev 2 1 1 := ⟨TorusCk.toPeriodicL2 (Φ_t_cont r), hmem⟩
        have hhs := UnitAddTorus.PeriodicSobolev.hasSum_norm_sq P
        have hs1 := hhs.summable.sum_le_tsum (fourierModeBox K) fun k _ ↦ by
          rw [one_pow, one_mul]
          exact mul_nonneg (UnitAddTorus.one_add_periodicFreqSq_pow_pos 1 1 k).le (by positivity)
        rw [hhs.tsum_eq] at hs1
        have hs2 : ‖P‖ ^ 2 ≤ M₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbd 2
        simpa only [one_pow, pow_one, one_mul, P] using hs1.trans hs2
      have hint_tot : IntervalIntegrable (fun r ↦ ∑ k ∈ fourierModeBox K,
          (1 + UnitAddTorus.periodicFreqSq 1 k) *
            (UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (Φ_t_cont r)) k ^ 2 +
              UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (Φ_t_cont r)) k ^ 2))
          volume s t :=
        intervalIntegrable_fun_sum (fourierModeBox K) _ hint_term
      have hint_bd := intervalIntegral.integral_mono_on hst hint_tot intervalIntegrable_const hpt_r
      rw [intervalIntegral.integral_const, smul_eq_mul] at hint_bd
      calc _ ≤ _ := hle1
        _ ≤ _ := hle2
        _ ≤ (t - s) * ((t - s) * M₁ ^ 2) := mul_le_mul_of_nonneg_left hint_bd hts_nn
        _ = (M₁ * (t - s)) ^ 2 := by ring
    have hrhs_nn : 0 ≤ M₁ * (t - s) := mul_nonneg hM₁ (sub_nonneg.mpr hst)
    nlinarith [gradNorm_nonneg (gridSample (N := 2 * K + 1) (fourierProj K d (Φ t - Φ s)))]
  rw [hdiff_eq] at hmean ⊢
  let uMZ : MeanZeroGrid (2 * K + 1) :=
    ⟨gridSample (N := 2 * K + 1) (fourierProj K d (Φ t - Φ s)), (mem_meanZeroGrid_iff _).mpr hmean⟩
  have hl2 : l2Norm uMZ.1 ≤ (M₁ / 4) * (t - s) := by
    calc l2Norm uMZ.1 ≤ (1 / 4 : ℝ) * gradNorm uMZ.1 := discretePoincare_l2_le_gradNorm uMZ
      _ ≤ (1 / 4 : ℝ) * (M₁ * (t - s)) := mul_le_mul_of_nonneg_left hgrad_bd (by norm_num)
      _ = (M₁ / 4) * (t - s) := by ring
  have hh1 : hMinusOneNorm uMZ ≤ (M₁ / 16) * (t - s) := by
    calc hMinusOneNorm uMZ ≤ (1 / 16 : ℝ) * gradNorm uMZ.1 := hMinusOneNorm_le_gradNorm uMZ
      _ ≤ (1 / 16 : ℝ) * (M₁ * (t - s)) := mul_le_mul_of_nonneg_left hgrad_bd (by norm_num)
      _ = (M₁ / 16) * (t - s) := by ring
  exact ⟨hmean, hh1, hl2, hgrad_bd⟩

end Papers.arxiv_2401_16316
