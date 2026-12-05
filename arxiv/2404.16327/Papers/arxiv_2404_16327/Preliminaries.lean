module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Du, Yi Jiang, "Generalized Step-Chirp
   Sequences With Flexible Bandwidth", arXiv:2404.16327 (v1), https://arxiv.org/abs/2404.16327v1,
   DOI: https://doi.org/10.1109/ISIT57864.2024.10619148. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2404_16327.Defs
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Preliminaries: Roots of Unity, Real Modular Arithmetic, and DFT Codebook Beam Sweeping

This module formalizes Section I notations and Section II-A (DFT codebook-based beam sweeping) of
Cheng Du and Yi Jiang, *Generalized Step-Chirp Sequences With Flexible Bandwidth*
(`arXiv:2404.16327v1`), reusing canonical `InformationTheory.sequenceEnergy` and
`InformationTheory.envelopePower` under standard Lean axioms.

## Main declarations

* Section I (`omegaNExp_*`, `RealModEq.*`, `modIco_*`, `isModIco_*`): root-of-unity algebra,
  periodicity, real modular congruence, and canonical $[s, t)$-interval reduction.
* Section II-A (`radiatedPower_eq_envelopePower`, `radiatedPower_add_two`,
  `radiatedPower_dftCodeword_*`, `tendsto_dftCodeword_half_power_*`, `iUnion_Icc_dftDirection`):
  ULA power spectrum, Dirichlet-kernel closed form, maximum beamforming gain $N$, half-power
  beamwidth limit $4 / \pi^2$, and contiguous DFT codebook coverage of $[-1, 1]$.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_16327

open scoped BigOperators
open PaperLib.InformationTheory

/-! ### Section I: Roots of Unity and Real Modular Arithmetic -/

@[simp, grind =]
theorem omegaNExp_zero (N : ℕ) : omegaNExp N 0 = 1 := by
  simp [omegaNExp_def]

@[simp, grind =]
theorem omegaNExp_one (N : ℕ) : omegaNExp N 1 = omegaN N := by
  rw [omegaNExp_def, omegaN_def]
  congr 1
  push_cast
  ring

@[simp, grind =]
theorem norm_omegaNExp (N : ℕ) (x : ℝ) : ‖omegaNExp N x‖ = 1 := by
  rw [omegaNExp_def]
  have h : Complex.I * (2 * (Real.pi : ℂ) * (x : ℂ) / ((N : ℝ) : ℂ)) =
      ((2 * Real.pi * x / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x / (N : ℝ))

@[simp, grind =]
theorem norm_omegaN (N : ℕ) : ‖omegaN N‖ = 1 := by
  rw [← omegaNExp_one, norm_omegaNExp]

theorem omegaNExp_add (N : ℕ) (x y : ℝ) :
    omegaNExp N (x + y) = omegaNExp N x * omegaNExp N y := by
  simp only [omegaNExp_def, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem omegaNExp_sub (N : ℕ) (x y : ℝ) :
    omegaNExp N (x - y) = omegaNExp N x / omegaNExp N y := by
  simp only [omegaNExp_def, ← Complex.exp_sub]
  congr 1
  push_cast
  ring

theorem omegaNExp_neg (N : ℕ) (x : ℝ) :
    omegaNExp N (-x) = (omegaNExp N x)⁻¹ := by
  simp only [omegaNExp_def, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

@[simp, grind =]
theorem star_omegaNExp (N : ℕ) (x : ℝ) :
    starRingEnd ℂ (omegaNExp N x) = omegaNExp N (-x) := by
  rw [omegaNExp_def, omegaNExp_def, ← Complex.exp_conj]
  congr 1
  have h1 : Complex.I * (2 * (Real.pi : ℂ) * (x : ℂ) / ((N : ℝ) : ℂ)) =
      Complex.I * ((2 * Real.pi * x / (N : ℝ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h1, map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

theorem omegaN_pow_eq_omegaNExp (N k : ℕ) :
    omegaN N ^ k = omegaNExp N (k : ℝ) := by
  rw [← omegaNExp_one, omegaNExp_def, omegaNExp_def, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem omegaNExp_int_mul_self {N : ℕ} (hN : 0 < N) (z : ℤ) :
    omegaNExp N ((z : ℝ) * (N : ℝ)) = 1 := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [omegaNExp_def]
  have harg : Complex.I * (2 * (Real.pi : ℂ) * (((z : ℝ) * (N : ℝ) : ℝ) : ℂ) / ((N : ℝ) : ℂ)) =
      (z : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    calc
      Complex.I * (2 * (Real.pi : ℂ) * ((z : ℂ) * (N : ℂ)) / (N : ℂ)) =
          Complex.I * (2 * (Real.pi : ℂ) * (z : ℂ)) * (N : ℂ) / (N : ℂ) := by ring
      _ = Complex.I * (2 * (Real.pi : ℂ) * (z : ℂ)) :=
          mul_div_cancel_right₀ (Complex.I * (2 * (Real.pi : ℂ) * (z : ℂ))) hNC
      _ = (z : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [harg]
  exact Complex.exp_int_mul_two_pi_mul_I z

theorem omegaNExp_natCast_self {N : ℕ} (hN : 0 < N) :
    omegaNExp N (N : ℝ) = 1 := by
  simpa using omegaNExp_int_mul_self hN 1

theorem omegaN_pow_N {N : ℕ} (hN : 0 < N) : omegaN N ^ N = 1 := by
  rw [omegaN_pow_eq_omegaNExp, omegaNExp_natCast_self hN]

theorem omegaNExp_add_int_mul_self {N : ℕ} (hN : 0 < N) (x : ℝ) (z : ℤ) :
    omegaNExp N (x + (z : ℝ) * (N : ℝ)) = omegaNExp N x := by
  rw [omegaNExp_add, omegaNExp_int_mul_self hN z, mul_one]

@[refl]
theorem RealModEq.refl (s x : ℝ) : RealModEq s x x :=
  (realModEq_def s x x).mpr ⟨0, by simp⟩

@[symm]
theorem RealModEq.symm {s x y : ℝ} (h : RealModEq s x y) : RealModEq s y x := by
  rcases (realModEq_def s x y).mp h with ⟨z, hz⟩
  rw [realModEq_def]
  refine ⟨-z, ?_⟩
  push_cast
  linarith

@[trans]
theorem RealModEq.trans {s x y w : ℝ} (h1 : RealModEq s x y) (h2 : RealModEq s y w) :
    RealModEq s x w := by
  rcases (realModEq_def s x y).mp h1 with ⟨z₁, hz₁⟩
  rcases (realModEq_def s y w).mp h2 with ⟨z₂, hz₂⟩
  rw [realModEq_def]
  refine ⟨z₁ + z₂, ?_⟩
  push_cast
  linarith

theorem RealModEq.add {s x₁ y₁ x₂ y₂ : ℝ} (h1 : RealModEq s x₁ y₁) (h2 : RealModEq s x₂ y₂) :
    RealModEq s (x₁ + x₂) (y₁ + y₂) := by
  rcases (realModEq_def s x₁ y₁).mp h1 with ⟨z₁, hz₁⟩
  rcases (realModEq_def s x₂ y₂).mp h2 with ⟨z₂, hz₂⟩
  rw [realModEq_def]
  refine ⟨z₁ + z₂, ?_⟩
  push_cast
  linarith

theorem RealModEq.sub {s x₁ y₁ x₂ y₂ : ℝ} (h1 : RealModEq s x₁ y₁) (h2 : RealModEq s x₂ y₂) :
    RealModEq s (x₁ - x₂) (y₁ - y₂) := by
  rcases (realModEq_def s x₁ y₁).mp h1 with ⟨z₁, hz₁⟩
  rcases (realModEq_def s x₂ y₂).mp h2 with ⟨z₂, hz₂⟩
  rw [realModEq_def]
  refine ⟨z₁ - z₂, ?_⟩
  push_cast
  linarith

theorem RealModEq.mul_left {s x y : ℝ} (c : ℝ) (h : RealModEq s x y) :
    RealModEq (c * s) (c * x) (c * y) := by
  rcases (realModEq_def s x y).mp h with ⟨z, hz⟩
  rw [realModEq_def]
  refine ⟨z, ?_⟩
  calc
    c * x - c * y = c * (x - y) := by ring
    _ = c * ((z : ℝ) * s) := by rw [hz]
    _ = (z : ℝ) * (c * s) := by ring

theorem RealModEq.mul_right {s x y : ℝ} (c : ℝ) (h : RealModEq s x y) :
    RealModEq (s * c) (x * c) (y * c) := by
  rcases (realModEq_def s x y).mp h with ⟨z, hz⟩
  rw [realModEq_def]
  refine ⟨z, ?_⟩
  calc
    x * c - y * c = (x - y) * c := by ring
    _ = (z : ℝ) * s * c := by rw [hz]
    _ = (z : ℝ) * (s * c) := by ring

theorem omegaNExp_eq_of_realModEq {N : ℕ} (hN : 0 < N) {x y : ℝ}
    (h : RealModEq (N : ℝ) x y) : omegaNExp N x = omegaNExp N y := by
  rcases (realModEq_def (N : ℝ) x y).mp h with ⟨z, hz⟩
  have hx : x = y + (z : ℝ) * (N : ℝ) := by linarith
  rw [hx, omegaNExp_add_int_mul_self hN]

theorem modIco_mem_Ico {s t : ℝ} (hst : s < t) (x : ℝ) :
    modIco s t x ∈ Set.Ico s t := by
  have hts : 0 < t - s := sub_pos.mpr hst
  have hle : (⌊(x - s) / (t - s)⌋ : ℝ) * (t - s) ≤ x - s := by
    rw [← le_div_iff₀ hts]
    exact Int.floor_le ((x - s) / (t - s))
  have hlt : x - s < ((⌊(x - s) / (t - s)⌋ : ℝ) + 1) * (t - s) := by
    rw [← div_lt_iff₀ hts]
    exact Int.lt_floor_add_one ((x - s) / (t - s))
  rw [modIco_def]
  exact ⟨by linarith, by linarith⟩

theorem isModIco_modIco {s t : ℝ} (hst : s < t) (x : ℝ) :
    IsModIco s t x (modIco s t x) := by
  rw [isModIco_def]
  refine ⟨modIco_mem_Ico hst x, ⌊(x - s) / (t - s)⌋, ?_⟩
  have habs : |s - t| = t - s := by
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hst)]
  rw [habs, modIco_def]
  ring

theorem realModEq_modIco (s t x : ℝ) :
    RealModEq (t - s) x (modIco s t x) := by
  rw [realModEq_def]
  refine ⟨⌊(x - s) / (t - s)⌋, ?_⟩
  rw [modIco_def]
  ring

theorem isModIco_iff_eq_modIco {s t x y : ℝ} (hst : s < t) :
    IsModIco s t x y ↔ y = modIco s t x := by
  constructor
  · intro h
    rcases (isModIco_def s t x y).mp h with ⟨⟨hys, hyt⟩, z, hz⟩
    have hts : 0 < t - s := sub_pos.mpr hst
    have habs : |s - t| = t - s := by
      rw [abs_sub_comm, abs_of_pos hts]
    rw [habs] at hz
    have hdiv : (x - s) / (t - s) = (z : ℝ) + (y - s) / (t - s) := by
      have h1 : x - s = (z : ℝ) * (t - s) + (y - s) := by linarith
      rw [h1, add_div, mul_div_cancel_right₀ (z : ℝ) hts.ne']
    have hfloor : ⌊(x - s) / (t - s)⌋ = z := by
      rw [Int.floor_eq_iff, hdiv]
      refine ⟨?_, ?_⟩
      · have h0 : 0 ≤ (y - s) / (t - s) := div_nonneg (sub_nonneg.mpr hys) hts.le
        linarith
      · have h1 : (y - s) / (t - s) < 1 := (div_lt_one hts).mpr (by linarith)
        linarith
    rw [modIco_def, hfloor]
    linarith
  · rintro rfl
    exact isModIco_modIco hst x

theorem isModIco_zero_iff {s x y : ℝ} (hs : 0 < s) :
    IsModIco 0 s x y ↔ y ∈ Set.Ico 0 s ∧ RealModEq s x y := by
  have habs : |(0 : ℝ) - s| = s := by
    rw [zero_sub, abs_neg, abs_of_pos hs]
  simp only [isModIco_def, realModEq_def, habs]

/-- If $x \in [s, t)$, then the canonical interval reduction `modIco s t x` equals $x$. -/
theorem modIco_eq_self {s t x : ℝ} (hx : x ∈ Set.Ico s t) : modIco s t x = x := by
  have hst : s < t := lt_of_le_of_lt hx.1 hx.2
  exact ((isModIco_iff_eq_modIco hst).mp ((isModIco_def s t x x).mpr ⟨hx, 0, by simp⟩)).symm

/-! ### Section II-A: DFT Codebook-Based Beam Sweeping -/

/-- A constant-modulus sequence of length $N > 0$ has unit $\ell^2$ energy
$\sum_{n=0}^{N-1} |a_n|^2 = 1$. -/
theorem IsConstantModulus.sequenceEnergy_eq_one {N : ℕ} (hN : 0 < N) {a : Fin N → ℂ}
    (ha : IsConstantModulus a) : sequenceEnergy a = 1 := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [sequenceEnergy_def]
  have hterm : ∀ n : Fin N, ‖a n‖ ^ 2 = 1 / (N : ℝ) := by
    intro n
    rw [(isConstantModulus_def a).mp ha n, div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one_div_cancel hNR]

theorem radiatedPower_nonneg {N : ℕ} (a : Fin N → ℂ) (u : ℝ) :
    0 ≤ radiatedPower a u := by
  rw [radiatedPower_def]
  exact sq_nonneg _

/-- The ULA radiated power spectrum $y(u)$ equals the canonical `InformationTheory.envelopePower`
evaluated at $t = -u / 2$. -/
theorem radiatedPower_eq_envelopePower {N : ℕ} (a : Fin N → ℂ) (u : ℝ) :
    radiatedPower a u = envelopePower a (-u / 2) := by
  rw [radiatedPower_def, envelopePower_eq_norm_sq, multicarrierSignal_apply]
  congr 2
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 2
  push_cast
  ring

/-- The ULA radiated power spectrum is $2$-periodic in the directional cosine $u$:
$y(u + 2) = y(u)$. -/
theorem radiatedPower_add_two {N : ℕ} (a : Fin N → ℂ) (u : ℝ) :
    radiatedPower a (u + 2) = radiatedPower a u := by
  rw [radiatedPower_eq_envelopePower, radiatedPower_eq_envelopePower]
  have h : -(u + 2) / 2 = -u / 2 + ((-1 : ℤ) : ℝ) := by
    push_cast
    ring
  rw [h, envelopePower_add_intCast]

private theorem norm_exp_I_mul_pi_mul_real (x y : ℝ) :
    ‖Complex.exp (Complex.I * Real.pi * (x : ℂ) * (y : ℂ))‖ = 1 := by
  have h : Complex.I * (Real.pi : ℂ) * (x : ℂ) * (y : ℂ) =
      ((Real.pi * x * y : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (Real.pi * x * y)

private theorem norm_exp_neg_I_mul_pi_mul_real (x y : ℝ) :
    ‖Complex.exp (-Complex.I * Real.pi * (x : ℂ) * (y : ℂ))‖ = 1 := by
  have h : -Complex.I * (Real.pi : ℂ) * (x : ℂ) * (y : ℂ) =
      ((-Real.pi * x * y : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (-Real.pi * x * y)

theorem isConstantModulus_dftCodeword (N : ℕ) (u₀ : ℝ) :
    IsConstantModulus (dftCodeword N u₀) := by
  rw [isConstantModulus_def]
  intro n
  rw [dftCodeword_def, norm_mul, norm_exp_I_mul_pi_mul_real, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg (N : ℝ)))]

theorem sequenceEnergy_dftCodeword {N : ℕ} (hN : 0 < N) (u₀ : ℝ) :
    sequenceEnergy (dftCodeword N u₀) = 1 :=
  (isConstantModulus_dftCodeword N u₀).sequenceEnergy_eq_one hN

/-- The radiated power of the DFT codeword $\mathbf{d}(u_0)$ at direction $u$ is
$\frac{1}{N} \left|\sum_{n=0}^{N-1} e^{-j \pi n (u - u_0)}\right|^2$. -/
theorem radiatedPower_dftCodeword_eq {N : ℕ} (hN : 0 < N) (u₀ u : ℝ) :
    radiatedPower (dftCodeword N u₀) u =
      (1 / (N : ℝ)) *
        ‖∑ n : Fin N, Complex.exp (-Complex.I * Real.pi * (n.1 : ℝ) * ((u - u₀ : ℝ) : ℂ))‖ ^ 2 := by
  rw [radiatedPower_def]
  have hsum :
      (∑ n : Fin N,
        dftCodeword N u₀ n * Complex.exp (-Complex.I * Real.pi * (n.1 : ℝ) * (u : ℂ))) =
      ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
        ∑ n : Fin N, Complex.exp (-Complex.I * Real.pi * (n.1 : ℝ) * ((u - u₀ : ℝ) : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [dftCodeword_def, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := (Nat.cast_pos.mpr hN).le
  rw [hsum, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
    Real.sq_sqrt hN_nonneg]

/-- At the pointing direction $u = u_0$ ($\Delta u = 0$), the DFT codeword achieves beamforming
gain $N$. -/
@[simp, grind =]
theorem radiatedPower_dftCodeword_self (N : ℕ) (u₀ : ℝ) :
    radiatedPower (dftCodeword N u₀) u₀ = (N : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [radiatedPower_def]
  · have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    rw [radiatedPower_dftCodeword_eq hN u₀ u₀, sub_self]
    have hsum :
        (∑ n : Fin N, Complex.exp (-Complex.I * Real.pi * (n.1 : ℝ) * ((0 : ℝ) : ℂ))) =
          (N : ℂ) := by
      simp
    rw [hsum, Complex.norm_natCast]
    field_simp [hNR]

/-- At any periodic alias $u = u_0 + 2k$ ($k \in \mathbb{Z}$, including the boundary case
$u = 1, u_0 = -1$ where $\Delta u = 2$), the DFT codeword radiated power also equals $N$. -/
theorem radiatedPower_dftCodeword_of_even_sub (N : ℕ) (u₀ : ℝ) (k : ℤ) :
    radiatedPower (dftCodeword N u₀) (u₀ + 2 * (k : ℝ)) = (N : ℝ) := by
  rw [radiatedPower_eq_envelopePower]
  have h : -(u₀ + 2 * (k : ℝ)) / 2 = -u₀ / 2 + ((-k : ℤ) : ℝ) := by
    push_cast
    ring
  rw [h, envelopePower_add_intCast, ← radiatedPower_eq_envelopePower,
    radiatedPower_dftCodeword_self]

/-- The radiated power of a DFT codeword $\mathbf{d}(u_0)$ at any direction $u$ is bounded above by
the maximum beamforming gain $N$. -/
theorem radiatedPower_dftCodeword_le (N : ℕ) (u₀ u : ℝ) :
    radiatedPower (dftCodeword N u₀) u ≤ (N : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [radiatedPower_def]
  · have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [radiatedPower_dftCodeword_eq hN u₀ u]
    have hnorm :
        ‖∑ n : Fin N, Complex.exp (-Complex.I * Real.pi * (n.1 : ℝ) * ((u - u₀ : ℝ) : ℂ))‖ ≤
          (N : ℝ) := by
      calc
        ‖∑ n : Fin N, Complex.exp (-Complex.I * Real.pi * (n.1 : ℝ) * ((u - u₀ : ℝ) : ℂ))‖ ≤
            ∑ n : Fin N, ‖Complex.exp (-Complex.I * Real.pi * (n.1 : ℝ) * ((u - u₀ : ℝ) : ℂ))‖ :=
          norm_sum_le _ _
        _ = ∑ _n : Fin N, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          exact norm_exp_neg_I_mul_pi_mul_real (n.1 : ℝ) (u - u₀)
        _ = (N : ℝ) := by simp
    have hsq :
        ‖∑ n : Fin N, Complex.exp (-Complex.I * Real.pi * (n.1 : ℝ) * ((u - u₀ : ℝ) : ℂ))‖ ^ 2 ≤
          (N : ℝ) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hNR]; exact hnorm)
    calc
      (1 / (N : ℝ)) *
          ‖∑ n : Fin N, Complex.exp (-Complex.I * Real.pi * (n.1 : ℝ) * ((u - u₀ : ℝ) : ℂ))‖ ^ 2 ≤
          (1 / (N : ℝ)) * (N : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (N : ℝ) := by field_simp [hNR.ne']

private theorem norm_sq_exp_neg_two_mul_I_sub_one (α : ℝ) :
    ‖Complex.exp (-Complex.I * (2 * (α : ℂ))) - 1‖ ^ 2 = 4 * Real.sin α ^ 2 := by
  have harg : -Complex.I * (2 * (α : ℂ)) = ((-(2 * α) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re,
    Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero,
    Real.cos_neg, Real.sin_neg]
  have hpyth : Real.cos (2 * α) ^ 2 + Real.sin (2 * α) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (2 * α)
  have hcos2 : Real.cos (2 * α) = 1 - 2 * Real.sin α ^ 2 := by
    rw [Real.cos_two_mul, Real.cos_sq']
    ring
  linarith

/-- Dirichlet-kernel closed-form expression for the radiated power of a DFT codeword
$\mathbf{d}(u_0)$ whenever $\sin\left(\frac{\pi}{2}(u - u_0)\right) \neq 0$. -/
theorem radiatedPower_dftCodeword_of_sin_ne_zero {N : ℕ} (hN : 0 < N) {u₀ u : ℝ}
    (hsin : Real.sin (Real.pi / 2 * (u - u₀)) ≠ 0) :
    radiatedPower (dftCodeword N u₀) u =
      (Real.sin (Real.pi * (N : ℝ) / 2 * (u - u₀)) /
        (Real.sqrt (N : ℝ) * Real.sin (Real.pi / 2 * (u - u₀)))) ^ 2 := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [radiatedPower_dftCodeword_eq hN u₀ u]
  set θ : ℝ := Real.pi / 2 * (u - u₀)
  set z : ℂ := Complex.exp (-Complex.I * (2 * (θ : ℂ)))
  have hterm :
      (∑ n : Fin N, Complex.exp (-Complex.I * Real.pi * (n.1 : ℝ) * ((u - u₀ : ℝ) : ℂ))) =
        ∑ n ∈ Finset.range N, z ^ n := by
    rw [Fin.sum_univ_eq_sum_range
      (fun k : ℕ ↦ Complex.exp (-Complex.I * Real.pi * (k : ℝ) * ((u - u₀ : ℝ) : ℂ)))]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [z, θ, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hgeom : (∑ n ∈ Finset.range N, z ^ n) * (z - 1) = z ^ N - 1 :=
    geom_sum_mul z N
  have hnorm_geom :
      ‖∑ n ∈ Finset.range N, z ^ n‖ ^ 2 * ‖z - 1‖ ^ 2 = ‖z ^ N - 1‖ ^ 2 := by
    rw [← mul_pow, ← norm_mul, hgeom]
  have hz1 : ‖z - 1‖ ^ 2 = 4 * Real.sin θ ^ 2 :=
    norm_sq_exp_neg_two_mul_I_sub_one θ
  have hzN : z ^ N =
      Complex.exp (-Complex.I * (2 * ((Real.pi * (N : ℝ) / 2 * (u - u₀) : ℝ) : ℂ))) := by
    simp only [z, θ, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hzN1 : ‖z ^ N - 1‖ ^ 2 = 4 * Real.sin (Real.pi * (N : ℝ) / 2 * (u - u₀)) ^ 2 := by
    rw [hzN]
    exact norm_sq_exp_neg_two_mul_I_sub_one (Real.pi * (N : ℝ) / 2 * (u - u₀))
  rw [hterm]
  rw [hz1, hzN1] at hnorm_geom
  have hsq_sqrt : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
  have hsin_sq_ne : Real.sin θ ^ 2 ≠ 0 := pow_ne_zero 2 hsin
  have hsum_sq :
      ‖∑ n ∈ Finset.range N, z ^ n‖ ^ 2 =
        Real.sin (Real.pi * (N : ℝ) / 2 * (u - u₀)) ^ 2 / Real.sin θ ^ 2 := by
    rw [eq_div_iff hsin_sq_ne]
    linarith
  rw [hsum_sq, div_pow, mul_pow, hsq_sqrt]
  field_simp [hNR, hsin_sq_ne]

/-- Dirichlet-kernel closed-form expression for the radiated power of a DFT codeword
$\mathbf{d}(u_0)$ for all $\Delta u = u - u_0 \neq 0$ with $|\Delta u| < 2$ (in particular, for
every $u \in [-1, 1]$ and $u_0 \in (-1, 1)$ with $u \neq u_0$, such as any $u_0 \in \mathcal{T}$).
-/
theorem radiatedPower_dftCodeword_of_abs_sub_lt_two {N : ℕ} (hN : 0 < N) {u₀ u : ℝ}
    (hne : u - u₀ ≠ 0) (hlt : |u - u₀| < 2) :
    radiatedPower (dftCodeword N u₀) u =
      (Real.sin (Real.pi * (N : ℝ) / 2 * (u - u₀)) /
        (Real.sqrt (N : ℝ) * Real.sin (Real.pi / 2 * (u - u₀)))) ^ 2 := by
  refine radiatedPower_dftCodeword_of_sin_ne_zero hN ?_
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases abs_lt.mp hlt with ⟨h1, h2⟩
  rcases lt_trichotomy (u - u₀) 0 with hneg | hzero | hpos
  · have harg_pos : 0 < -(Real.pi / 2 * (u - u₀)) := by nlinarith
    have harg_lt : -(Real.pi / 2 * (u - u₀)) < Real.pi := by nlinarith
    have hsin_pos : 0 < Real.sin (-(Real.pi / 2 * (u - u₀))) :=
      Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt
    rw [Real.sin_neg] at hsin_pos
    linarith
  · exact False.elim (hne hzero)
  · have harg_pos : 0 < Real.pi / 2 * (u - u₀) := by nlinarith
    have harg_lt : Real.pi / 2 * (u - u₀) < Real.pi := by nlinarith
    exact (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt).ne'

/-- At $u = u_0 + 1 / N$, the normalized radiated power ratio $y(u_0 + 1 / N) / y(u_0)$ equals
$\left(\frac{1}{N \sin(\pi / (2N))}\right)^2$ for all $N \ge 1$. -/
theorem radiatedPower_dftCodeword_add_inv_div_self {N : ℕ} (hN : 1 ≤ N) (u₀ : ℝ) :
    radiatedPower (dftCodeword N u₀) (u₀ + 1 / (N : ℝ)) /
        radiatedPower (dftCodeword N u₀) u₀ =
      (1 / ((N : ℝ) * Real.sin (Real.pi / (2 * (N : ℝ))))) ^ 2 := by
  have hN_pos : 0 < N := hN
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hNR : (N : ℝ) ≠ 0 := hNR_pos.ne'
  have hNR_ge : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have harg_pos : 0 < Real.pi / (2 * (N : ℝ)) := by positivity
  have harg_lt : Real.pi / (2 * (N : ℝ)) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hsin_ne : Real.sin (Real.pi / 2 * (u₀ + 1 / (N : ℝ) - u₀)) ≠ 0 := by
    have h1 : Real.pi / 2 * (u₀ + 1 / (N : ℝ) - u₀) = Real.pi / (2 * (N : ℝ)) := by ring
    rw [h1]
    exact (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt).ne'
  rw [radiatedPower_dftCodeword_of_sin_ne_zero hN_pos hsin_ne,
    radiatedPower_dftCodeword_self]
  have htop : Real.pi * (N : ℝ) / 2 * (u₀ + 1 / (N : ℝ) - u₀) = Real.pi / 2 := by
    field_simp [hNR]
    ring
  have hbot : Real.pi / 2 * (u₀ + 1 / (N : ℝ) - u₀) = Real.pi / (2 * (N : ℝ)) := by ring
  rw [htop, hbot, Real.sin_pi_div_two]
  have hsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNR_pos.le
  rw [div_pow, mul_pow, hsq, one_pow, div_pow, one_pow, mul_pow]
  ring

/-- At $u = u_0 - 1 / N$, the normalized radiated power ratio $y(u_0 - 1 / N) / y(u_0)$ equals
$\left(\frac{1}{N \sin(\pi / (2N))}\right)^2$ for all $N \ge 1$. -/
theorem radiatedPower_dftCodeword_sub_inv_div_self {N : ℕ} (hN : 1 ≤ N) (u₀ : ℝ) :
    radiatedPower (dftCodeword N u₀) (u₀ - 1 / (N : ℝ)) /
        radiatedPower (dftCodeword N u₀) u₀ =
      (1 / ((N : ℝ) * Real.sin (Real.pi / (2 * (N : ℝ))))) ^ 2 := by
  have hN_pos : 0 < N := hN
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hNR : (N : ℝ) ≠ 0 := hNR_pos.ne'
  have hNR_ge : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have harg_pos : 0 < Real.pi / (2 * (N : ℝ)) := by positivity
  have harg_lt : Real.pi / (2 * (N : ℝ)) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hsin_ne : Real.sin (Real.pi / 2 * (u₀ - 1 / (N : ℝ) - u₀)) ≠ 0 := by
    have h1 : Real.pi / 2 * (u₀ - 1 / (N : ℝ) - u₀) = -(Real.pi / (2 * (N : ℝ))) := by ring
    rw [h1, Real.sin_neg, neg_ne_zero]
    exact (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt).ne'
  rw [radiatedPower_dftCodeword_of_sin_ne_zero hN_pos hsin_ne,
    radiatedPower_dftCodeword_self]
  have htop : Real.pi * (N : ℝ) / 2 * (u₀ - 1 / (N : ℝ) - u₀) = -(Real.pi / 2) := by
    field_simp [hNR]
    ring
  have hbot : Real.pi / 2 * (u₀ - 1 / (N : ℝ) - u₀) = -(Real.pi / (2 * (N : ℝ))) := by ring
  rw [htop, hbot, Real.sin_neg, Real.sin_pi_div_two, Real.sin_neg]
  have hsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNR_pos.le
  rw [div_pow, mul_pow, hsq, neg_sq, one_pow, neg_sq, div_pow, one_pow, mul_pow]
  ring

private theorem tendsto_inv_mul_sin_pi_div_two_nat :
    Filter.Tendsto
      (fun N : ℕ ↦ (1 / ((N : ℝ) * Real.sin (Real.pi / (2 * (N : ℝ))))) ^ 2)
      Filter.atTop (nhds (4 / Real.pi ^ 2)) := by
  have hderiv : HasDerivAt Real.sin 1 0 := by
    simpa using Real.hasDerivAt_sin 0
  have hslope :
      Filter.Tendsto (fun x : ℝ ↦ x⁻¹ * Real.sin x) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    simpa [sub_zero] using hderiv.tendsto_slope_zero
  have harg_zero :
      Filter.Tendsto (fun N : ℕ ↦ Real.pi / (2 * (N : ℝ))) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun N : ℕ ↦ (2 : ℝ) * (N : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop h1
  have harg_nhdsWithin :
      Filter.Tendsto (fun N : ℕ ↦ Real.pi / (2 * (N : ℝ))) Filter.atTop
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨harg_zero, ?_⟩
    filter_upwards [Filter.eventually_gt_atTop 0] with N hN
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    positivity
  have hcomp :
      Filter.Tendsto
        (fun N : ℕ ↦ (Real.pi / (2 * (N : ℝ)))⁻¹ * Real.sin (Real.pi / (2 * (N : ℝ))))
        Filter.atTop (nhds 1) :=
    hslope.comp harg_nhdsWithin
  have hmul :
      Filter.Tendsto
        (fun N : ℕ ↦ (Real.pi / 2) *
          ((Real.pi / (2 * (N : ℝ)))⁻¹ * Real.sin (Real.pi / (2 * (N : ℝ)))))
        Filter.atTop (nhds ((Real.pi / 2) * 1)) :=
    tendsto_const_nhds.mul hcomp
  have hNsin :
      Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * Real.sin (Real.pi / (2 * (N : ℝ))))
        Filter.atTop (nhds (Real.pi / 2)) := by
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with N hN
    have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hNR, hpi]
  have hdiv :
      Filter.Tendsto (fun N : ℕ ↦ 1 / ((N : ℝ) * Real.sin (Real.pi / (2 * (N : ℝ)))))
        Filter.atTop (nhds (1 / (Real.pi / 2))) :=
    tendsto_const_nhds.div hNsin (by positivity)
  have hsq :
      Filter.Tendsto (fun N : ℕ ↦ (1 / ((N : ℝ) * Real.sin (Real.pi / (2 * (N : ℝ))))) ^ 2)
        Filter.atTop (nhds ((1 / (Real.pi / 2)) ^ 2)) :=
    hdiv.pow 2
  have htarget : (1 / (Real.pi / 2)) ^ 2 = 4 / Real.pi ^ 2 := by ring
  rwa [htarget] at hsq

/-- Asymptotic half-power beamwidth limit at $u = u_0 + 1 / N$:
$\lim_{N \to \infty} \frac{y(u_0 + 1/N)}{y(u_0)} = \frac{4}{\pi^2}$. -/
theorem tendsto_dftCodeword_half_power_pos (u₀ : ℝ) :
    Filter.Tendsto
      (fun N : ℕ ↦
        radiatedPower (dftCodeword N u₀) (u₀ + 1 / (N : ℝ)) /
          radiatedPower (dftCodeword N u₀) u₀)
      Filter.atTop (nhds (4 / Real.pi ^ 2)) := by
  refine tendsto_inv_mul_sin_pi_div_two_nat.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  exact (radiatedPower_dftCodeword_add_inv_div_self hN u₀).symm

/-- Asymptotic half-power beamwidth limit at $u = u_0 - 1 / N$:
$\lim_{N \to \infty} \frac{y(u_0 - 1/N)}{y(u_0)} = \frac{4}{\pi^2}$. -/
theorem tendsto_dftCodeword_half_power_neg (u₀ : ℝ) :
    Filter.Tendsto
      (fun N : ℕ ↦
        radiatedPower (dftCodeword N u₀) (u₀ - 1 / (N : ℝ)) /
          radiatedPower (dftCodeword N u₀) u₀)
      Filter.atTop (nhds (4 / Real.pi ^ 2)) := by
  refine tendsto_inv_mul_sin_pi_div_two_nat.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  exact (radiatedPower_dftCodeword_sub_inv_div_self hN u₀).symm

theorem dftDirection_injective (N : ℕ) : Function.Injective (dftDirection N) := by
  intro i j hij
  have hN : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [dftDirection_def, dftDirection_def] at hij
  have h1 : (2 * (i.1 : ℝ) + 1) / (N : ℝ) = (2 * (j.1 : ℝ) + 1) / (N : ℝ) := by linarith
  have h2 : 2 * (i.1 : ℝ) + 1 = 2 * (j.1 : ℝ) + 1 := (div_left_inj₀ hNR).mp h1
  have h3 : (i.1 : ℝ) = (j.1 : ℝ) := by linarith
  exact Fin.ext (Nat.cast_injective h3)

@[simp, grind =]
theorem card_dftDirectionSet (N : ℕ) : (dftDirectionSet N).card = N := by
  rw [dftDirectionSet_def, Finset.card_image_of_injective _ (dftDirection_injective N),
    Finset.card_univ, Fintype.card_fin]

theorem dftDirection_mem_Ioo (N : ℕ) (i : Fin N) :
    dftDirection N i ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hN : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hi_nonneg : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg i.1
  have hi_le : (i.1 : ℝ) + 1 ≤ (N : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt i.2
  rw [Set.mem_Ioo, dftDirection_def]
  constructor
  · have hpos : 0 < (2 * (i.1 : ℝ) + 1) / (N : ℝ) := by positivity
    linarith
  · have hlt : (2 * (i.1 : ℝ) + 1) / (N : ℝ) < 2 := by
      rw [div_lt_iff₀ hNR]
      linarith
    linarith

/-- The $N$ half-power coverage intervals $\left[u_0 - \frac{1}{N}, u_0 + \frac{1}{N}\right]$ for
$u_0 \in \mathcal{T}$ cover the entire directional-cosine domain $[-1, 1]$. -/
theorem iUnion_Icc_dftDirection {N : ℕ} (hN : 0 < N) :
    (⋃ i : Fin N, Set.Icc (dftDirection N i - 1 / (N : ℝ)) (dftDirection N i + 1 / (N : ℝ))) =
      Set.Icc (-1 : ℝ) 1 := by
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNR : (N : ℝ) ≠ 0 := hNR_pos.ne'
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN.ne'
  ext x
  simp only [Set.mem_iUnion, Set.mem_Icc]
  constructor
  · rintro ⟨i, hleft, hright⟩
    have hi0 : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg i.1
    have hiN : (i.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.2
    have hL : -1 ≤ dftDirection N i - 1 / (N : ℝ) := by
      have h1 : dftDirection N i - 1 / (N : ℝ) = 2 * (i.1 : ℝ) / (N : ℝ) - 1 := by
        rw [dftDirection_def]; ring
      have h2 : 0 ≤ 2 * (i.1 : ℝ) / (N : ℝ) := by positivity
      linarith
    have hR : dftDirection N i + 1 / (N : ℝ) ≤ 1 := by
      have h1 : dftDirection N i + 1 / (N : ℝ) = 2 * ((i.1 : ℝ) + 1) / (N : ℝ) - 1 := by
        rw [dftDirection_def]; ring
      have h2 : 2 * ((i.1 : ℝ) + 1) / (N : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hNR_pos]; linarith
      linarith
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx1, hx2⟩
    rcases eq_or_lt_of_le hx2 with rfl | hlt
    · refine ⟨⟨N - 1, Nat.sub_lt hN zero_lt_one⟩, ?_, ?_⟩
      · rw [dftDirection_def]
        dsimp
        rw [Nat.cast_sub hN1, Nat.cast_one]
        have h1 : (2 * ((N : ℝ) - 1) + 1) / (N : ℝ) - 1 - 1 / (N : ℝ) = 1 - 2 / (N : ℝ) := by
          field_simp [hNR]; ring
        rw [h1]
        have h2 : 0 ≤ 2 / (N : ℝ) := by positivity
        linarith
      · rw [dftDirection_def]
        dsimp
        rw [Nat.cast_sub hN1, Nat.cast_one]
        have h1 : (2 * ((N : ℝ) - 1) + 1) / (N : ℝ) - 1 + 1 / (N : ℝ) = 1 := by
          field_simp [hNR]; ring
        linarith
    · set y : ℝ := (x + 1) / 2 * (N : ℝ)
      have hx_nonneg : 0 ≤ x + 1 := by linarith
      have hy0 : 0 ≤ y := by dsimp [y]; positivity
      have hyN : y < (N : ℝ) := by
        dsimp [y]
        calc
          (x + 1) / 2 * (N : ℝ) < (1 + 1) / 2 * (N : ℝ) := by gcongr
          _ = (N : ℝ) := by ring
      have hfloor_nonneg : 0 ≤ ⌊y⌋ := Int.floor_nonneg.mpr hy0
      have hfloor_lt : ⌊y⌋ < (N : ℤ) := Int.floor_lt.mpr hyN
      have htoNat_lt : ⌊y⌋.toNat < N := by omega
      have hcast_toNat : ((⌊y⌋.toNat : ℕ) : ℝ) = (⌊y⌋ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hfloor_nonneg
      refine ⟨⟨⌊y⌋.toNat, htoNat_lt⟩, ?_, ?_⟩
      · have hle : (⌊y⌋ : ℝ) ≤ y := Int.floor_le y
        rw [dftDirection_def]
        dsimp
        rw [hcast_toNat]
        have h1 : (2 * (⌊y⌋ : ℝ) + 1) / (N : ℝ) - 1 - 1 / (N : ℝ) =
            2 * (⌊y⌋ : ℝ) / (N : ℝ) - 1 := by ring
        rw [h1]
        have h2 : 2 * (⌊y⌋ : ℝ) / (N : ℝ) ≤ 2 * y / (N : ℝ) := by gcongr
        have h3 : 2 * y / (N : ℝ) = x + 1 := by dsimp [y]; field_simp [hNR]
        linarith
      · have hlt' : y < (⌊y⌋ : ℝ) + 1 := Int.lt_floor_add_one y
        rw [dftDirection_def]
        dsimp
        rw [hcast_toNat]
        have h1 : (2 * (⌊y⌋ : ℝ) + 1) / (N : ℝ) - 1 + 1 / (N : ℝ) =
            2 * ((⌊y⌋ : ℝ) + 1) / (N : ℝ) - 1 := by ring
        rw [h1]
        have h2 : 2 * y / (N : ℝ) < 2 * ((⌊y⌋ : ℝ) + 1) / (N : ℝ) := by gcongr
        have h3 : 2 * y / (N : ℝ) = x + 1 := by dsimp [y]; field_simp [hNR]
        linarith

end Papers.arxiv_2404_16327
