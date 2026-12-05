module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared C Bronski, Vera Mikyoung Hur, Sarah E
   Simpson, "Bounds on unstable spectrum for dispersive Hamiltonian PDEs", arXiv:2410.19113 (v1),
   https://arxiv.org/abs/2410.19113. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.WienerAlgebra
public import TauCeti.MeasureTheory.Function.Lp.Multiplication
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

import TauCeti.Analysis.Fourier.AddCircle

/-!
# Floquet–Bloch Quasiperiodic Operators, Gershgorin Disks, and Conjugation Symmetry

This module develops the periodic Hilbert-space carrier `Lp ℂ 2 (AddCircle.haarAddCircle (T := T))`,
Floquet–Bloch wavenumbers and quasiperiodic waves, Wiener-algebra multiplication operators,
unbounded dispersive modal operators, Gershgorin disk localization, and Floquet complex-conjugation
symmetry for the linearized quasiperiodic eigenvalue problems studied by Bronski, Hur, and Simpson
(`arXiv:2410.19113v1`), proved under standard Lean axioms.

## Main declarations

* `neg_conj_mem_closedBall_imag_iff`, `re_eq_zero_of_isolated_near_imag`,
  `re_eq_zero_of_isolated_near_imag_strict`, `re_eq_zero_of_unique_in_neg_conj_symm`,
  `re_eq_zero_of_unique_in_closedBall_imag`: Hamiltonian reflection (`z ↦ -conj z`) disk invariance
  and isolation principles forcing isolated near-imaginary eigenvalues onto the imaginary axis.
* `CircleL2`, `floquetWaveNumber`, `blochWave`, `potentialComplex`, `fourierCoeffCLM`,
  `circleL2_ext_fourierCoeff`, `potentialL1Norm`, `reducedPotentialL1Norm`, `potentialMulCLM`:
  Floquet wavenumbers, Bloch quasiperiodic waves and boundary conditions, real periodic potentials
  in the Wiener algebra, self-adjointness of `L²` potential multiplication, Fourier convolution
  matrix representation, and `ℓ¹`–`ℓ^∞` modal bounds.
* `generalGershgorinCenter`, `generalGershgorinRadius`, `generalGershgorinDisk`, `gershgorinCenter`,
  `gershgorinDisk`, `bbmGershgorinCenter`, `bbmGershgorinRadius`, `bbmGershgorinDisk`,
  `generalDispersiveHomotopy`, `dispersiveHamiltonianHomotopy`, `dispersiveHamiltonianOp`,
  `bbmHomotopy`, `bbmOperator`: unified and specialized Gershgorin disks and unbounded modal
  operators on circle `L²`.
* `HasModalEigenvalue`, `mem_iUnion_generalGershgorinDisk_of_hasModalEigenvalue`,
  `mem_iUnion_gershgorinDisk_of_hasModalEigenvalue`,
  `mem_iUnion_gershgorinDisk_reduced_of_hasModalEigenvalue`,
  `mem_iUnion_bbmGershgorinDisk_of_hasModalEigenvalue`: Gershgorin localization of modal eigenvalues
  along `τ ∈ [0, 1]`.
* `hasModalEigenvalue_conj_neg_floquet_iff`, `hasModalEigenvalue_conj_zero_floquet_iff`,
  `hasModalEigenvalue_conj_half_floquet_iff`: Floquet complex-conjugation intertwining (`μ ↦ -μ`
  via `k ↦ -k`, `μ = 0`, and antiperiodic `μ = 1 / 2` via `k ↦ -1 - k`) for odd symbols.

## Source correspondence

* `main.tex`, Section 1 (lines 84, 103–112):
  `re_eq_zero_of_isolated_near_imag`, `re_eq_zero_of_isolated_near_imag_strict`,
  `re_eq_zero_of_unique_in_neg_conj_symm`, `re_eq_zero_of_unique_in_closedBall_imag`,
  `hasModalEigenvalue_conj_zero_floquet_iff`, `hasModalEigenvalue_conj_half_floquet_iff`.
* `main.tex`, Section 2, eqs. (2.1)–(2.8) & Theorem 2.1 Part 1
  (lines 131–193): `floquetWaveNumber`, `blochWave`, `blochWave_add_period`,
  `blochWave_period_zero`, `potentialComplex`, `potentialL1Norm`, `reducedPotentialL1Norm`,
  `potentialMulCLM`, `gershgorinCenter`, `gershgorinDisk`, `dispersiveHamiltonianHomotopy`,
  `dispersiveHamiltonianOp`, `mem_iUnion_gershgorinDisk_of_hasModalEigenvalue`,
  `mem_iUnion_gershgorinDisk_reduced_of_hasModalEigenvalue`.
* `main.tex`, Section 3.1 (line 397) & Section 3.3, eqs.
  (3.10)–(3.11) (lines 560–578): `hasModalEigenvalue_conj_neg_floquet_iff`, `bbmGershgorinCenter`,
  `bbmGershgorinRadius`, `bbmGershgorinDisk`, `bbmHomotopy`, `bbmOperator`,
  `mem_iUnion_bbmGershgorinDisk_of_hasModalEigenvalue`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal ComplexConjugate InnerProductSpace InnerProduct

namespace Papers.arxiv_2410_19113

/-! ## Section 1: Hamiltonian Reflection Symmetry and Spectral Isolation Principles -/

section IsolationPrinciples

private theorem neg_conj_eq_self_iff_re_eq_zero (z : ℂ) : -starRingEnd ℂ z = z ↔ z.re = 0 := by
  rw [Complex.ext_iff]
  simp only [Complex.neg_re, Complex.conj_re, Complex.neg_im, Complex.conj_im, neg_neg, and_true]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private theorem norm_neg_conj_sub_imag (z : ℂ) (α : ℝ) :
    ‖-starRingEnd ℂ z - Complex.I * (α : ℂ)‖ = ‖z - Complex.I * (α : ℂ)‖ := by
  have h : -starRingEnd ℂ z - Complex.I * (α : ℂ) =
      -(starRingEnd ℂ (z - Complex.I * (α : ℂ))) := by
    simp only [map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
  rw [h, norm_neg, Complex.norm_conj]

/-- A closed disk in `ℂ` centered on the imaginary axis is invariant under `z ↦ -conj z`. -/
theorem neg_conj_mem_closedBall_imag_iff (z : ℂ) (γ₀ r : ℝ) :
    -starRingEnd ℂ z ∈ Metric.closedBall (Complex.I * (γ₀ : ℂ)) r ↔
      z ∈ Metric.closedBall (Complex.I * (γ₀ : ℂ)) r := by
  simp only [Metric.mem_closedBall, dist_eq_norm, norm_neg_conj_sub_imag]

/-- **Hamiltonian spectral isolation principle (open ball / non-strict separation).**
If `S ⊆ ℂ` is closed under reflection across the imaginary axis (`w ↦ -conj w`), `z ∈ S` lies
strictly within `ε` of an imaginary point `i α`, and every other point `z' ∈ S` lies at distance
at least `2 ε` from `z`, then `z` is purely imaginary (`z.re = 0`). -/
theorem re_eq_zero_of_isolated_near_imag {S : Set ℂ} (hS : ∀ w ∈ S, -starRingEnd ℂ w ∈ S)
    {z : ℂ} (hz : z ∈ S) {α ε : ℝ} (hnear : ‖z - Complex.I * (α : ℂ)‖ < ε)
    (hiso : ∀ z' ∈ S, z' ≠ z → 2 * ε ≤ ‖z - z'‖) : z.re = 0 := by
  rw [← neg_conj_eq_self_iff_re_eq_zero]
  by_contra hne
  have hsep := hiso (-starRingEnd ℂ z) (hS z hz) hne
  have htri : ‖z - (-starRingEnd ℂ z)‖ ≤ 2 * ‖z - Complex.I * (α : ℂ)‖ := by
    calc ‖z - (-starRingEnd ℂ z)‖
        = ‖(z - Complex.I * (α : ℂ)) - (-starRingEnd ℂ z - Complex.I * (α : ℂ))‖ := by
          congr 1; ring
      _ ≤ ‖z - Complex.I * (α : ℂ)‖ + ‖-starRingEnd ℂ z - Complex.I * (α : ℂ)‖ := norm_sub_le _ _
      _ = 2 * ‖z - Complex.I * (α : ℂ)‖ := by rw [norm_neg_conj_sub_imag]; ring
  linarith

/-- **Hamiltonian spectral isolation principle (closed ball / strict separation).**
If `S ⊆ ℂ` is closed under `w ↦ -conj w`, `‖z - i α‖ ≤ ε` for `z ∈ S`, and every `z' ∈ S`
distinct from `z` satisfies `2 ε < ‖z - z'‖`, then `z.re = 0`. -/
theorem re_eq_zero_of_isolated_near_imag_strict {S : Set ℂ} (hS : ∀ w ∈ S, -starRingEnd ℂ w ∈ S)
    {z : ℂ} (hz : z ∈ S) {α ε : ℝ} (hnear : ‖z - Complex.I * (α : ℂ)‖ ≤ ε)
    (hiso : ∀ z' ∈ S, z' ≠ z → 2 * ε < ‖z - z'‖) : z.re = 0 := by
  rw [← neg_conj_eq_self_iff_re_eq_zero]
  by_contra hne
  have hsep := hiso (-starRingEnd ℂ z) (hS z hz) hne
  have htri : ‖z - (-starRingEnd ℂ z)‖ ≤ 2 * ‖z - Complex.I * (α : ℂ)‖ := by
    calc ‖z - (-starRingEnd ℂ z)‖
        = ‖(z - Complex.I * (α : ℂ)) - (-starRingEnd ℂ z - Complex.I * (α : ℂ))‖ := by
          congr 1; ring
      _ ≤ ‖z - Complex.I * (α : ℂ)‖ + ‖-starRingEnd ℂ z - Complex.I * (α : ℂ)‖ := norm_sub_le _ _
      _ = 2 * ‖z - Complex.I * (α : ℂ)‖ := by rw [norm_neg_conj_sub_imag]; ring
  linarith

/-- **Symmetry-uniqueness reality principle.**
If both `S` and `D` are invariant under `w ↦ -conj w` and `S ∩ D` contains `z` as its unique
element, then `z` lies on the imaginary axis (`z.re = 0`). -/
theorem re_eq_zero_of_unique_in_neg_conj_symm {S D : Set ℂ}
    (hS : ∀ w ∈ S, -starRingEnd ℂ w ∈ S) (hD : ∀ w ∈ D, -starRingEnd ℂ w ∈ D)
    {z : ℂ} (hz : z ∈ S ∩ D) (huniq : ∀ z' ∈ S ∩ D, z' = z) : z.re = 0 :=
  (neg_conj_eq_self_iff_re_eq_zero z).mp (huniq (-starRingEnd ℂ z) ⟨hS z hz.1, hD z hz.2⟩)

/-- If `z` is the unique point of a `(-conj)`-symmetric set `S` inside a closed disk centered on
the imaginary axis, then `z.re = 0`. -/
theorem re_eq_zero_of_unique_in_closedBall_imag {S : Set ℂ}
    (hS : ∀ w ∈ S, -starRingEnd ℂ w ∈ S) (γ₀ r : ℝ) {z : ℂ}
    (hz : z ∈ S ∩ Metric.closedBall (Complex.I * (γ₀ : ℂ)) r)
    (huniq : ∀ z' ∈ S ∩ Metric.closedBall (Complex.I * (γ₀ : ℂ)) r, z' = z) : z.re = 0 :=
  re_eq_zero_of_unique_in_neg_conj_symm hS
    (fun w hw ↦ (neg_conj_mem_closedBall_imag_iff w γ₀ r).mpr hw) hz huniq

end IsolationPrinciples

/-! ## Section 2: Floquet Wavenumbers, Bloch Lift, and Real Periodic Potentials -/

/-- The periodic Hilbert space $L^2(\mathbb{R}/T\mathbb{Z}, \mathbb{C})$ with normalized Haar
measure. -/
abbrev CircleL2 (T : ℝ) [Fact (0 < T)] : Type := Lp ℂ 2 (AddCircle.haarAddCircle (T := T))

section FloquetAndBloch

/-- The `k`-th Floquet wavenumber `(2π / T) (k + μ)` for period `T` and Floquet exponent `μ`. -/
def floquetWaveNumber (T μ : ℝ) (k : ℤ) : ℝ := 2 * Real.pi / T * ((k : ℝ) + μ)

/-- Definitional formula for `floquetWaveNumber`. -/
theorem floquetWaveNumber_def (T μ : ℝ) (k : ℤ) :
    floquetWaveNumber T μ k = 2 * Real.pi / T * ((k : ℝ) + μ) := by rfl

/-- At `μ = 0` and `k = 0`, the Floquet wavenumber vanishes. -/
@[simp] theorem floquetWaveNumber_zero_zero (T : ℝ) : floquetWaveNumber T 0 0 = 0 := by
  simp [floquetWaveNumber]

/-- Shifting the integer mode index `k` by `m` shifts `floquetWaveNumber` by `(2π / T) m`. -/
theorem floquetWaveNumber_add_int (T μ : ℝ) (k m : ℤ) :
    floquetWaveNumber T μ (k + m) = floquetWaveNumber T μ k + 2 * Real.pi / T * (m : ℝ) := by
  simp only [floquetWaveNumber, Int.cast_add]; ring

/-- Incrementing `k` by `1` increases `floquetWaveNumber` by `2π / T`. -/
theorem floquetWaveNumber_succ (T μ : ℝ) (k : ℤ) :
    floquetWaveNumber T μ (k + 1) = floquetWaveNumber T μ k + 2 * Real.pi / T := by
  simpa using floquetWaveNumber_add_int T μ k 1

/-- Mode-shifted antisymmetry of `floquetWaveNumber` whenever `μ + μ' = -n`. -/
theorem floquetWaveNumber_sub_of_add_eq_neg (T : ℝ) {μ μ' : ℝ} (n : ℤ)
    (hμ : μ + μ' = -(n : ℝ)) (k : ℤ) :
    floquetWaveNumber T μ' k = -floquetWaveNumber T μ (n - k) := by
  have hμ' : μ' = -(n : ℝ) - μ := eq_sub_of_add_eq' hμ
  simp only [floquetWaveNumber_def, hμ', Int.cast_sub]; ring

/-- Negating both the Floquet exponent `μ` and the mode index `k` negates `floquetWaveNumber`. -/
@[simp] theorem floquetWaveNumber_neg (T μ : ℝ) (k : ℤ) :
    floquetWaveNumber T (-μ) (-k) = -floquetWaveNumber T μ k := by
  simp only [floquetWaveNumber_def, Int.cast_neg]; ring

/-- At `μ = 0`, `floquetWaveNumber` is odd in the mode index `k`. -/
@[simp] theorem floquetWaveNumber_neg_zero (T : ℝ) (k : ℤ) :
    floquetWaveNumber T 0 (-k) = -floquetWaveNumber T 0 k := by
  simp only [floquetWaveNumber, Int.cast_neg, add_zero]; ring

/-- At `μ = 1 / 2`, the mode involution `k ↦ -1 - k` negates `floquetWaveNumber`. -/
theorem floquetWaveNumber_half_sub (T : ℝ) (k : ℤ) :
    floquetWaveNumber T (1 / 2) (-1 - k) = -floquetWaveNumber T (1 / 2) k := by
  simp only [floquetWaveNumber_def, Int.cast_sub, Int.cast_neg, Int.cast_one]; ring

/-- For `T > 0`, `k ↦ floquetWaveNumber T μ k` is strictly increasing. -/
theorem floquetWaveNumber_strictMono {T : ℝ} (hT : 0 < T) (μ : ℝ) :
    StrictMono (floquetWaveNumber T μ) := fun _ _ hk ↦
  mul_lt_mul_of_pos_left (add_lt_add_iff_right μ |>.mpr (Int.cast_lt.mpr hk)) (by positivity)

/-- For `T > 0`, `k ↦ floquetWaveNumber T μ k` is injective. -/
theorem floquetWaveNumber_injective {T : ℝ} (hT : 0 < T) (μ : ℝ) :
    Function.Injective (floquetWaveNumber T μ) := (floquetWaveNumber_strictMono hT μ).injective

/-- For `T > 0` and `μ ∈ (-1/2, 1/2]`, `floquetWaveNumber T μ k = 0 ↔ k = 0 ∧ μ = 0`. -/
theorem floquetWaveNumber_eq_zero_iff {T : ℝ} (hT : 0 < T) {μ : ℝ}
    (hμ : μ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)) (k : ℤ) :
    floquetWaveNumber T μ k = 0 ↔ k = 0 ∧ μ = 0 := by
  have hfac : 2 * Real.pi / T ≠ 0 := by positivity
  rw [floquetWaveNumber_def, mul_eq_zero, or_iff_right hfac]
  refine ⟨fun hkμ ↦ ?_, fun ⟨hk, hμ0⟩ ↦ by simp [hk, hμ0]⟩
  have hk0 : k = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
    have hμ_abs : |μ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hμ.1], hμ.2⟩
    have hμ_eq : (k : ℝ) = -μ := eq_neg_of_add_eq_zero_left hkμ
    rw [hμ_eq, abs_neg] at h1; linarith
  exact ⟨hk0, by simpa [hk0] using hkμ⟩

/-- For `T > 0`, `|floquetWaveNumber T μ k| → +∞` along the cofinite filter on `ℤ`. -/
theorem tendsto_abs_floquetWaveNumber_cofinite {T : ℝ} (hT : 0 < T) (μ : ℝ) :
    Tendsto (fun k : ℤ ↦ |floquetWaveNumber T μ k|) cofinite atTop := by
  rw [Filter.tendsto_atTop]; intro M
  have hfac : 0 < 2 * Real.pi / T := by positivity
  let R : ℝ := max 0 (M / (2 * Real.pi / T)) + |μ| + 1
  have hfin : {k : ℤ | |(k : ℝ)| ≤ R}.Finite := by
    obtain ⟨N, hN⟩ := exists_nat_gt R
    refine (Finset.Icc (-(N : ℤ)) N).finite_toSet.subset fun k hk ↦ ?_
    rw [Finset.mem_coe, Finset.mem_Icc]
    have hlt : |(k : ℝ)| < (N : ℝ) := lt_of_le_of_lt hk hN
    rw [abs_lt] at hlt
    exact ⟨(Int.cast_lt.mp (by simpa using hlt.1)).le, (Int.cast_lt.mp hlt.2).le⟩
  filter_upwards [hfin.compl_mem_cofinite] with k hk
  have hkR : max 0 (M / (2 * Real.pi / T)) + |μ| + 1 < |(k : ℝ)| := not_le.mp hk
  have htri : |(k : ℝ)| - |μ| ≤ |(k : ℝ) + μ| := by
    simpa using abs_sub_abs_le_abs_sub (k : ℝ) (-μ)
  have hpos : M / (2 * Real.pi / T) ≤ |(k : ℝ) + μ| := by
    linarith [le_max_right 0 (M / (2 * Real.pi / T))]
  rw [floquetWaveNumber_def, abs_mul, abs_of_pos hfac]
  have hmul := mul_le_mul_of_nonneg_left hpos hfac.le
  rwa [mul_div_cancel₀ M hfac.ne'] at hmul

/-- Bloch quasiperiodic wave `x ↦ exp(2πiμx / T) u(x mod T)` on `ℝ` from `u : AddCircle T → ℂ`. -/
def blochWave (T μ : ℝ) (u : AddCircle T → ℂ) (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * μ * x / T) * u (x : AddCircle T)

/-- Definitional formula for `blochWave`. -/
theorem blochWave_def (T μ : ℝ) (u : AddCircle T → ℂ) (x : ℝ) :
    blochWave T μ u x =
      Complex.exp (2 * Real.pi * Complex.I * μ * x / T) * u (x : AddCircle T) := by rfl

/-- Evaluating `blochWave T μ u` at `x = 0` recovers `u 0`. -/
@[simp] theorem blochWave_zero_right (T μ : ℝ) (u : AddCircle T → ℂ) :
    blochWave T μ u 0 = u 0 := by simp [blochWave]

/-- **Floquet–Bloch shift identity:** translating `x` by `T > 0` multiplies by `exp(2πiμ)`. -/
theorem blochWave_add_period {T : ℝ} (hT : 0 < T) (μ : ℝ) (u : AddCircle T → ℂ) (x : ℝ) :
    blochWave T μ u (x + T) = Complex.exp (2 * Real.pi * Complex.I * μ) * blochWave T μ u x := by
  have hT0 : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (μ : ℂ) * ((x + T : ℝ) : ℂ) / (T : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (μ : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (μ : ℂ) * (x : ℂ) / (T : ℂ) := by
    push_cast; field_simp [hT0]; ring
  rw [blochWave_def, blochWave_def, hexp, Complex.exp_add, mul_assoc]; congr 2; simp

/-- **Floquet quasiperiodic boundary condition** at `x = T` and `x = 0`: `v(T) = exp(2πiμ) v(0)`. -/
theorem blochWave_period_zero {T : ℝ} (hT : 0 < T) (μ : ℝ) (u : AddCircle T → ℂ) :
    blochWave T μ u T = Complex.exp (2 * Real.pi * Complex.I * μ) * blochWave T μ u 0 := by
  simpa using blochWave_add_period hT μ u 0

/-- The Bloch lift of `fourier k` is the plane wave `exp(i · floquetWaveNumber T μ k · x)`. -/
theorem blochWave_fourier {T : ℝ} (hT : 0 < T) (μ : ℝ) (k : ℤ) (x : ℝ) :
    blochWave T μ (fourier (T := T) k) x =
      Complex.exp (Complex.I * (floquetWaveNumber T μ k : ℂ) * (x : ℂ)) := by
  have hT0 : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  rw [blochWave_def, fourier_coe_apply, ← Complex.exp_add, floquetWaveNumber_def]
  congr 1; push_cast; field_simp [hT0]; ring

end FloquetAndBloch

section PeriodicPotentials

variable {T : ℝ}

/-- Complex-valued continuous lift `x ↦ (Q x : ℂ)` of a real potential `Q : C(AddCircle T, ℝ)`. -/
def potentialComplex (Q : C(AddCircle T, ℝ)) : C(AddCircle T, ℂ) :=
  ⟨fun x ↦ (Q x : ℂ), Complex.continuous_ofReal.comp Q.continuous⟩

/-- Definitional formula for `potentialComplex`. -/
theorem potentialComplex_def (Q : C(AddCircle T, ℝ)) :
    potentialComplex Q = ⟨fun x ↦ (Q x : ℂ), Complex.continuous_ofReal.comp Q.continuous⟩ := by rfl

/-- Pointwise evaluation of `potentialComplex Q`. -/
@[simp] theorem potentialComplex_apply (Q : C(AddCircle T, ℝ)) (x : AddCircle T) :
    potentialComplex Q x = (Q x : ℂ) := by rfl

/-- The complex lift of the zero potential is `0`. -/
@[simp] theorem potentialComplex_zero : potentialComplex (0 : C(AddCircle T, ℝ)) = 0 := by
  ext x; simp

/-- Because `Q` is real-valued, `potentialComplex Q` is fixed under pointwise conjugation `star`. -/
@[simp] theorem star_potentialComplex (Q : C(AddCircle T, ℝ)) :
    star (potentialComplex Q) = potentialComplex Q := by ext x; simp

section WithPeriodPos

variable [Fact (0 < T)]

/-- Continuous linear functional `u ↦ fourierCoeff u k` extracting the `k`-th Fourier coefficient
on `CircleL2 T`. -/
def fourierCoeffCLM (k : ℤ) : CircleL2 T →L[ℂ] ℂ :=
  (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 k).comp
    fourierBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap

/-- Definitional formula for `fourierCoeffCLM`. -/
theorem fourierCoeffCLM_def (k : ℤ) :
    fourierCoeffCLM (T := T) k =
      (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 k).comp
        fourierBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap := by rfl

/-- Pointwise evaluation of `fourierCoeffCLM k` on `CircleL2 T`. -/
@[simp]
theorem fourierCoeffCLM_apply (k : ℤ) (u : CircleL2 T) :
    fourierCoeffCLM k u = fourierCoeff u k := fourierBasis_repr u k

/-- Two elements of `CircleL2 T` are equal whenever all of their Fourier coefficients agree. -/
theorem circleL2_ext_fourierCoeff {u v : CircleL2 T}
    (h : ∀ k : ℤ, fourierCoeff u k = fourierCoeff v k) : u = v :=
  fourierBasis.repr.injective <| lp.ext <| funext fun k ↦ by
    rw [fourierBasis_repr, fourierBasis_repr, h k]

/-- **Conjugate symmetry of Fourier coefficients** for real `Q`: `Q̂_{-m} = conj(Q̂_m)`. -/
theorem fourierCoeff_potentialComplex_neg (Q : C(AddCircle T, ℝ)) (m : ℤ) :
    fourierCoeff (potentialComplex Q : AddCircle T → ℂ) (-m) =
      starRingEnd ℂ (fourierCoeff (potentialComplex Q : AddCircle T → ℂ) m) := by
  rw [fourierCoeff, fourierCoeff, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [neg_neg, smul_eq_mul, map_mul, potentialComplex_apply, Complex.conj_ofReal,
    ← fourier_neg]

/-- The Fourier coefficient moduli of a real periodic potential are even: `‖Q̂_{-m}‖ = ‖Q̂_m‖`. -/
@[simp] theorem norm_fourierCoeff_potentialComplex_neg (Q : C(AddCircle T, ℝ)) (m : ℤ) :
    ‖fourierCoeff (potentialComplex Q : AddCircle T → ℂ) (-m)‖ =
      ‖fourierCoeff (potentialComplex Q : AddCircle T → ℂ) m‖ := by
  rw [fourierCoeff_potentialComplex_neg, Complex.norm_conj]

/-- The zero-th Fourier coefficient of `potentialComplex Q` equals the circle integral of `Q`. -/
theorem fourierCoeff_potentialComplex_zero_eq_integral (Q : C(AddCircle T, ℝ)) :
    fourierCoeff (potentialComplex Q : AddCircle T → ℂ) 0 =
      ((∫ x, Q x ∂AddCircle.haarAddCircle : ℝ) : ℂ) := by
  rw [fourierCoeff]
  simp only [neg_zero, fourier_zero, one_smul, potentialComplex_apply]; exact integral_ofReal

/-- The zero-th Fourier coefficient of a real periodic potential has zero imaginary part. -/
@[simp] theorem im_fourierCoeff_potentialComplex_zero (Q : C(AddCircle T, ℝ)) :
    (fourierCoeff (potentialComplex Q : AddCircle T → ℂ) 0).im = 0 := by
  rw [fourierCoeff_potentialComplex_zero_eq_integral, Complex.ofReal_im]

/-- `fourierCoeff (potentialComplex Q) 0 = 0` if and only if `Q` has zero mean on `AddCircle T`. -/
theorem fourierCoeff_potentialComplex_zero_eq_zero_iff (Q : C(AddCircle T, ℝ)) :
    fourierCoeff (potentialComplex Q : AddCircle T → ℂ) 0 = 0 ↔
      ∫ x, Q x ∂AddCircle.haarAddCircle = 0 := by
  rw [fourierCoeff_potentialComplex_zero_eq_integral, Complex.ofReal_eq_zero]

/-- Full Wiener `ℓ¹` Fourier norm `∑_{k ∈ ℤ} ‖Q̂_k‖` of a real periodic potential `Q`. -/
def potentialL1Norm (Q : C(AddCircle T, ℝ)) : ℝ :=
  AddCircle.wienerNorm (potentialComplex Q : AddCircle T → ℂ)

/-- Definitional equation for `potentialL1Norm`. -/
theorem potentialL1Norm_def (Q : C(AddCircle T, ℝ)) :
    potentialL1Norm Q = AddCircle.wienerNorm (potentialComplex Q : AddCircle T → ℂ) := by rfl

/-- Reduced Wiener `ℓ¹` Fourier norm `∑_{k ≠ 0} ‖Q̂_k‖` of a real periodic potential `Q`. -/
def reducedPotentialL1Norm (Q : C(AddCircle T, ℝ)) : ℝ :=
  ∑' k : {k : ℤ // k ≠ 0}, ‖fourierCoeff (potentialComplex Q : AddCircle T → ℂ) k.1‖

/-- Definitional equation for `reducedPotentialL1Norm`. -/
theorem reducedPotentialL1Norm_def (Q : C(AddCircle T, ℝ)) :
    reducedPotentialL1Norm Q =
      ∑' k : {k : ℤ // k ≠ 0}, ‖fourierCoeff (potentialComplex Q : AddCircle T → ℂ) k.1‖ := by rfl

/-- `potentialL1Norm Q` is always nonnegative. -/
theorem potentialL1Norm_nonneg (Q : C(AddCircle T, ℝ)) : 0 ≤ potentialL1Norm Q := by
  rw [potentialL1Norm_def, AddCircle.wienerNorm_def]; exact tsum_nonneg fun _ ↦ norm_nonneg _

/-- `reducedPotentialL1Norm Q` is always nonnegative. -/
theorem reducedPotentialL1Norm_nonneg (Q : C(AddCircle T, ℝ)) : 0 ≤ reducedPotentialL1Norm Q := by
  rw [reducedPotentialL1Norm_def]; exact tsum_nonneg fun _ ↦ norm_nonneg _

/-- `potentialL1Norm 0 = 0`. -/
@[simp] theorem potentialL1Norm_zero : potentialL1Norm (0 : C(AddCircle T, ℝ)) = 0 := by
  rw [potentialL1Norm_def, AddCircle.wienerNorm_def]; simp [fourierCoeff]

/-- `reducedPotentialL1Norm 0 = 0`. -/
@[simp] theorem reducedPotentialL1Norm_zero :
    reducedPotentialL1Norm (0 : C(AddCircle T, ℝ)) = 0 := by
  rw [reducedPotentialL1Norm_def]; simp [fourierCoeff]

/-- Decomposition `potentialL1Norm Q = ‖Q̂_0‖ + reducedPotentialL1Norm Q` in the Wiener algebra. -/
theorem potentialL1Norm_eq_norm_zero_add_reduced {Q : C(AddCircle T, ℝ)}
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ)) :
    potentialL1Norm Q =
      ‖fourierCoeff (potentialComplex Q : AddCircle T → ℂ) 0‖ + reducedPotentialL1Norm Q := by
  rw [potentialL1Norm_def, AddCircle.wienerNorm_def, reducedPotentialL1Norm_def]
  have hf : Summable fun k : ℤ ↦ ‖fourierCoeff (potentialComplex Q : AddCircle T → ℂ) k‖ :=
    (AddCircle.hasAbsSummableFourier_iff _).mp hQ
  have hsub : (∑' k : {k : ℤ // k ≠ 0}, ‖fourierCoeff (potentialComplex Q : AddCircle T → ℂ) k.1‖) =
      ∑' k : ℤ, ({k : ℤ | k ≠ 0}).indicator
        (fun k ↦ ‖fourierCoeff (potentialComplex Q : AddCircle T → ℂ) k‖) k :=
    tsum_subtype {k : ℤ | k ≠ 0} (fun k ↦ ‖fourierCoeff (potentialComplex Q : AddCircle T → ℂ) k‖)
  rw [hf.tsum_eq_add_tsum_ite 0, hsub]; congr 1
  refine tsum_congr fun k ↦ ?_
  by_cases hk : k = 0 <;> simp [Set.indicator, hk]

/-- `reducedPotentialL1Norm Q ≤ potentialL1Norm Q` when `Q` lies in the Wiener algebra. -/
theorem reducedPotentialL1Norm_le_potentialL1Norm {Q : C(AddCircle T, ℝ)}
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ)) :
    reducedPotentialL1Norm Q ≤ potentialL1Norm Q := by
  rw [potentialL1Norm_eq_norm_zero_add_reduced hQ]
  linarith [norm_nonneg (fourierCoeff (potentialComplex Q : AddCircle T → ℂ) 0)]

/-- When `∫ Q = 0`, `reducedPotentialL1Norm Q` agrees with `potentialL1Norm Q` unconditionally. -/
theorem reducedPotentialL1Norm_eq_potentialL1Norm_of_zero_mean (Q : C(AddCircle T, ℝ))
    (hmean : ∫ x, Q x ∂AddCircle.haarAddCircle = 0) :
    reducedPotentialL1Norm Q = potentialL1Norm Q := by
  have hsub : (∑' k : {k : ℤ // k ≠ 0}, ‖fourierCoeff (potentialComplex Q : AddCircle T → ℂ) k.1‖) =
      ∑' k : ℤ, ({k : ℤ | k ≠ 0}).indicator
        (fun k ↦ ‖fourierCoeff (potentialComplex Q : AddCircle T → ℂ) k‖) k :=
    tsum_subtype {k : ℤ | k ≠ 0} (fun k ↦ ‖fourierCoeff (potentialComplex Q : AddCircle T → ℂ) k‖)
  rw [reducedPotentialL1Norm_def, potentialL1Norm_def, AddCircle.wienerNorm_def, hsub]
  have h0 : ‖fourierCoeff (potentialComplex Q : AddCircle T → ℂ) 0‖ = 0 := by
    rwa [norm_eq_zero, fourierCoeff_potentialComplex_zero_eq_zero_iff]
  refine tsum_congr fun k ↦ ?_
  by_cases hk : k = 0 <;> simp [Set.indicator, hk, h0]

/-- Bounded multiplication operator `u ↦ Q · u` on `CircleL2 T` induced by a continuous real
periodic potential `Q : C(AddCircle T, ℝ)`. -/
def potentialMulCLM (Q : C(AddCircle T, ℝ)) : CircleL2 T →L[ℂ] CircleL2 T :=
  Lp.multiplicationOperator (ContinuousMap.toLp ∞ AddCircle.haarAddCircle ℂ (potentialComplex Q))

/-- Definitional formula for `potentialMulCLM`. -/
theorem potentialMulCLM_def (Q : C(AddCircle T, ℝ)) :
    potentialMulCLM Q = Lp.multiplicationOperator
      (ContinuousMap.toLp ∞ AddCircle.haarAddCircle ℂ (potentialComplex Q)) := by rfl

/-- Almost-everywhere pointwise action of `potentialMulCLM Q` on `u : CircleL2 T`. -/
theorem potentialMulCLM_ae (Q : C(AddCircle T, ℝ)) (u : CircleL2 T) :
    (potentialMulCLM Q u : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun x ↦ (Q x : ℂ) * u x := by
  filter_upwards [Lp.multiplicationOperator_ae
    (ContinuousMap.toLp ∞ AddCircle.haarAddCircle ℂ (potentialComplex Q)) u,
    ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) AddCircle.haarAddCircle (potentialComplex Q)]
    with x hmul hcoe
  rw [potentialMulCLM_def]
  simp only [hmul, hcoe, potentialComplex_apply, smul_eq_mul]

/-- Multiplication by the zero potential is the zero operator on `CircleL2 T`. -/
@[simp]
theorem potentialMulCLM_zero : potentialMulCLM (0 : C(AddCircle T, ℝ)) = 0 := by
  rw [potentialMulCLM_def, potentialComplex_zero, map_zero, Lp.multiplicationOperator_zero]

/-- **Self-adjointness of real potential multiplication:** because `Q` is real-valued,
`potentialMulCLM Q` is self-adjoint on `CircleL2 T`. -/
theorem isSelfAdjoint_potentialMulCLM (Q : C(AddCircle T, ℝ)) :
    IsSelfAdjoint (potentialMulCLM Q) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', potentialMulCLM_def,
    Lp.adjoint_multiplicationOperator]
  congr 1
  apply Lp.ext
  filter_upwards [Lp.coeFn_star
    (ContinuousMap.toLp ∞ AddCircle.haarAddCircle ℂ (potentialComplex Q)),
    ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) AddCircle.haarAddCircle (potentialComplex Q)]
    with x hstar hcoe
  rw [hstar, Pi.star_apply, hcoe, potentialComplex_apply, RCLike.star_def, Complex.conj_ofReal]

/-- Hilbert-space adjoint equation `(potentialMulCLM Q)† = potentialMulCLM Q`. -/
@[simp]
theorem adjoint_potentialMulCLM (Q : C(AddCircle T, ℝ)) :
    (potentialMulCLM Q)† = potentialMulCLM Q :=
  isSelfAdjoint_potentialMulCLM Q

/-- Action of `potentialMulCLM Q` on a Fourier basis mode shifts Fourier coefficients by `m`. -/
theorem fourierCoeff_potentialMulCLM_fourierBasis (Q : C(AddCircle T, ℝ)) (m k : ℤ) :
    fourierCoeff (potentialMulCLM Q (fourierBasis m)) k =
      fourierCoeff (potentialComplex Q : AddCircle T → ℂ) (k - m) := by
  rw [potentialMulCLM_def, Lp.multiplicationOperator_apply, TauCeti.fourierCoeff_smul_fourierBasis]
  exact congrFun (fourierCoeff_congr_ae
    (ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) AddCircle.haarAddCircle (potentialComplex Q)))
    (k - m)

/-- Every `L²` circle function has Fourier coefficients tending to `0` at infinity (`cofinite`). -/
theorem tendsto_fourierCoeff_cofinite (u : CircleL2 T) :
    Tendsto (fun k : ℤ ↦ fourierCoeff u k) cofinite (𝓝 0) := by
  have hsq : Summable fun k : ℤ ↦ ‖fourierCoeff u k‖ ^ 2 := (hasSum_sq_fourierCoeff u).summable
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq.tendsto_cofinite_zero
  simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- The Fourier coefficient norms `k ↦ ‖fourierCoeff u k‖` of any `u : CircleL2 T` are bounded
above by `‖u‖`. -/
theorem norm_fourierCoeff_le_norm (u : CircleL2 T) (k : ℤ) :
    ‖fourierCoeff u k‖ ≤ ‖u‖ := by
  rw [← fourierBasis_repr]
  exact (lp.norm_apply_le_norm (by norm_num) (fourierBasis.repr u) k).trans_eq
    (fourierBasis.repr.norm_map u)

/-- The family `k ↦ ‖fourierCoeff u k‖` is `BddAbove` for every `u : CircleL2 T`. -/
theorem bddAbove_range_norm_fourierCoeff (u : CircleL2 T) :
    BddAbove (Set.range fun k : ℤ ↦ ‖fourierCoeff u k‖) :=
  ⟨‖u‖, by rintro _ ⟨k, rfl⟩; exact norm_fourierCoeff_le_norm u k⟩

/-- Nonnegativity of `⨆ ℓ : ℤ, ‖fourierCoeff u ℓ‖`. -/
theorem ciSup_norm_fourierCoeff_nonneg (u : CircleL2 T) :
    0 ≤ ⨆ ℓ : ℤ, ‖fourierCoeff u ℓ‖ :=
  (norm_nonneg (fourierCoeff u 0)).trans (le_ciSup (bddAbove_range_norm_fourierCoeff u) 0)

/-- Summability of the discrete Fourier convolution `ℓ ↦ Q̂_{k - ℓ} û_ℓ` for `Q` in the Wiener
algebra and `u ∈ L²`. -/
theorem summable_fourierCoeff_potential_mul_sub {Q : C(AddCircle T, ℝ)}
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    (u : CircleL2 T) (k : ℤ) :
    Summable fun ℓ : ℤ ↦
      fourierCoeff (potentialComplex Q : AddCircle T → ℂ) (k - ℓ) * fourierCoeff u ℓ := by
  have hQ' : Summable fun ℓ : ℤ ↦ ‖fourierCoeff (potentialComplex Q : AddCircle T → ℂ) (k - ℓ)‖ :=
    (Equiv.subLeft k).summable_iff.mpr ((AddCircle.hasAbsSummableFourier_iff _).mp hQ)
  refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ℓ ↦ ?_)
    (hQ'.mul_right ‖u‖)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_fourierCoeff_le_norm u ℓ) (norm_nonneg _)

/-- **Fourier convolution identity for potential multiplication:** for any continuous real
periodic potential `Q` and `u ∈ CircleL2 T`, the `k`-th Fourier coefficient of `Q · u` is
`∑_{ℓ ∈ ℤ} Q̂_{k - ℓ} û_ℓ` (converging unconditionally as the image of the `L²` Fourier series). -/
theorem fourierCoeff_potentialMulCLM (Q : C(AddCircle T, ℝ)) (u : CircleL2 T) (k : ℤ) :
    fourierCoeff (potentialMulCLM Q u) k =
      ∑' ℓ : ℤ, fourierCoeff (potentialComplex Q : AddCircle T → ℂ) (k - ℓ) * fourierCoeff u ℓ := by
  have hmap := (hasSum_fourier_series_L2 u).mapL ((fourierCoeffCLM k).comp (potentialMulCLM Q))
  have hterm (ℓ : ℤ) :
      ((fourierCoeffCLM k).comp (potentialMulCLM Q))
          (fourierCoeff u ℓ • fourierLp (T := T) 2 ℓ) =
        fourierCoeff (potentialComplex Q : AddCircle T → ℂ) (k - ℓ) * fourierCoeff u ℓ := by
    rw [map_smul, ContinuousLinearMap.comp_apply, fourierCoeffCLM_apply, ← coe_fourierBasis,
      fourierCoeff_potentialMulCLM_fourierBasis, smul_eq_mul, mul_comm]
  simp only [hterm, ContinuousLinearMap.comp_apply, fourierCoeffCLM_apply] at hmap
  exact hmap.tsum_eq.symm

/-- **`ℓ¹`–`ℓ^∞` Fourier coefficient estimate:**
`‖fourierCoeff (potentialMulCLM Q u) k‖ ≤ potentialL1Norm Q * ⨆ ℓ : ℤ, ‖fourierCoeff u ℓ‖`. -/
theorem norm_fourierCoeff_potentialMulCLM_le {Q : C(AddCircle T, ℝ)}
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    (u : CircleL2 T) (k : ℤ) :
    ‖fourierCoeff (potentialMulCLM Q u) k‖ ≤
      potentialL1Norm Q * ⨆ ℓ : ℤ, ‖fourierCoeff u ℓ‖ := by
  rw [fourierCoeff_potentialMulCLM Q u k]
  have hsum := summable_fourierCoeff_potential_mul_sub hQ u k
  have hQ_sub : Summable fun ℓ : ℤ ↦
      ‖fourierCoeff (potentialComplex Q : AddCircle T → ℂ) (k - ℓ)‖ :=
    (Equiv.subLeft k).summable_iff.mpr ((AddCircle.hasAbsSummableFourier_iff _).mp hQ)
  set M := ⨆ ℓ : ℤ, ‖fourierCoeff u ℓ‖
  have hb := bddAbove_range_norm_fourierCoeff u
  have htsum :
      (∑' ℓ : ℤ, ‖fourierCoeff (potentialComplex Q : AddCircle T → ℂ) (k - ℓ)‖) =
        ∑' m : ℤ, ‖fourierCoeff (potentialComplex Q : AddCircle T → ℂ) m‖ :=
    (Equiv.subLeft k).tsum_eq
      (fun m ↦ ‖fourierCoeff (potentialComplex Q : AddCircle T → ℂ) m‖)
  calc
    ‖∑' ℓ : ℤ, fourierCoeff (potentialComplex Q : AddCircle T → ℂ) (k - ℓ) * fourierCoeff u ℓ‖
      ≤ ∑' ℓ : ℤ, ‖fourierCoeff (potentialComplex Q : AddCircle T → ℂ) (k - ℓ) *
          fourierCoeff u ℓ‖ := norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' ℓ : ℤ, ‖fourierCoeff (potentialComplex Q : AddCircle T → ℂ) (k - ℓ)‖ * M :=
      Summable.tsum_le_tsum (fun ℓ ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (le_ciSup hb ℓ) (norm_nonneg _))
        hsum.norm (hQ_sub.mul_right M)
    _ = (∑' ℓ : ℤ, ‖fourierCoeff (potentialComplex Q : AddCircle T → ℂ) (k - ℓ)‖) * M :=
      tsum_mul_right
    _ = potentialL1Norm Q * M := by
      rw [potentialL1Norm_def, AddCircle.wienerNorm_def, htsum]

end WithPeriodPos

end PeriodicPotentials

/-! ## Section 3: General & Specialized Gershgorin Disks and Unbounded Modal Operators -/

section GershgorinDisks

/-- Center `i γ(floquetWaveNumber T μ k)` of the `k`-th unified Gershgorin disk. -/
def generalGershgorinCenter (γ : ℝ → ℝ) (T μ : ℝ) (k : ℤ) : ℂ :=
  Complex.I * (γ (floquetWaveNumber T μ k) : ℂ)

/-- Definitional formula for `generalGershgorinCenter`. -/
theorem generalGershgorinCenter_def (γ : ℝ → ℝ) (T μ : ℝ) (k : ℤ) :
    generalGershgorinCenter γ T μ k = Complex.I * (γ (floquetWaveNumber T μ k) : ℂ) := by rfl

/-- Real part of `generalGershgorinCenter γ T μ k` vanishes. -/
@[simp] theorem re_generalGershgorinCenter (γ : ℝ → ℝ) (T μ : ℝ) (k : ℤ) :
    (generalGershgorinCenter γ T μ k).re = 0 := by simp [generalGershgorinCenter]

/-- Imaginary part of `generalGershgorinCenter γ T μ k`. -/
@[simp] theorem im_generalGershgorinCenter (γ : ℝ → ℝ) (T μ : ℝ) (k : ℤ) :
    (generalGershgorinCenter γ T μ k).im = γ (floquetWaveNumber T μ k) := by
  simp [generalGershgorinCenter]

/-- Radius `|β(floquetWaveNumber T μ k)| · qNorm` of the `k`-th unified Gershgorin disk. -/
def generalGershgorinRadius (β : ℝ → ℝ) (T μ qNorm : ℝ) (k : ℤ) : ℝ :=
  |β (floquetWaveNumber T μ k)| * qNorm

/-- Definitional formula for `generalGershgorinRadius`. -/
theorem generalGershgorinRadius_def (β : ℝ → ℝ) (T μ qNorm : ℝ) (k : ℤ) :
    generalGershgorinRadius β T μ qNorm k = |β (floquetWaveNumber T μ k)| * qNorm := by rfl

/-- Nonnegativity of `generalGershgorinRadius` for `0 ≤ qNorm`. -/
theorem generalGershgorinRadius_nonneg (β : ℝ → ℝ) (T μ : ℝ) {qNorm : ℝ} (hq : 0 ≤ qNorm) (k : ℤ) :
    0 ≤ generalGershgorinRadius β T μ qNorm k := by
  rw [generalGershgorinRadius_def]; exact mul_nonneg (abs_nonneg _) hq

/-- Unified `k`-th closed Gershgorin disk `closedBall (i γ(ξ_k)) (|β(ξ_k)| qNorm)`. -/
def generalGershgorinDisk (γ β : ℝ → ℝ) (T μ qNorm : ℝ) (k : ℤ) : Set ℂ :=
  Metric.closedBall (generalGershgorinCenter γ T μ k) (generalGershgorinRadius β T μ qNorm k)

/-- Definitional formula for `generalGershgorinDisk`. -/
theorem generalGershgorinDisk_def (γ β : ℝ → ℝ) (T μ qNorm : ℝ) (k : ℤ) :
    generalGershgorinDisk γ β T μ qNorm k =
      Metric.closedBall (generalGershgorinCenter γ T μ k)
        (generalGershgorinRadius β T μ qNorm k) := by rfl

/-- Membership characterization for `generalGershgorinDisk`. -/
@[simp] theorem mem_generalGershgorinDisk_iff (γ β : ℝ → ℝ) (T μ qNorm : ℝ) (k : ℤ) (z : ℂ) :
    z ∈ generalGershgorinDisk γ β T μ qNorm k ↔
      ‖z - Complex.I * (γ (floquetWaveNumber T μ k) : ℂ)‖ ≤
        |β (floquetWaveNumber T μ k)| * qNorm := by
  simp [generalGershgorinDisk, generalGershgorinCenter, generalGershgorinRadius, dist_eq_norm]

/-- Each unified Gershgorin disk is invariant under Hamiltonian reflection `z ↦ -conj z`. -/
theorem neg_conj_mem_generalGershgorinDisk_iff (γ β : ℝ → ℝ) (T μ qNorm : ℝ) (k : ℤ) (z : ℂ) :
    -starRingEnd ℂ z ∈ generalGershgorinDisk γ β T μ qNorm k ↔
      z ∈ generalGershgorinDisk γ β T μ qNorm k := by
  rw [generalGershgorinDisk_def, generalGershgorinCenter_def]
  exact neg_conj_mem_closedBall_imag_iff z (γ (floquetWaveNumber T μ k))
    (generalGershgorinRadius β T μ qNorm k)

/-- Monotonicity of `generalGershgorinDisk` with respect to the potential norm `qNorm`. -/
theorem generalGershgorinDisk_mono (γ β : ℝ → ℝ) (T μ : ℝ) {q₁ q₂ : ℝ} (hq : q₁ ≤ q₂) (k : ℤ) :
    generalGershgorinDisk γ β T μ q₁ k ⊆ generalGershgorinDisk γ β T μ q₂ k := by
  rw [generalGershgorinDisk_def, generalGershgorinDisk_def, generalGershgorinRadius_def,
    generalGershgorinRadius_def]
  exact Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_left hq (abs_nonneg _))

/-- A point `z : ℂ` outside all unified Gershgorin disks (`qNorm ≥ 0`) avoids every center. -/
theorem ne_generalGershgorinCenter_of_notMem_iUnion
    {γ β : ℝ → ℝ} {T μ qNorm : ℝ} (hq : 0 ≤ qNorm) {z : ℂ}
    (hz : z ∉ ⋃ k : ℤ, generalGershgorinDisk γ β T μ qNorm k) (k : ℤ) :
    z ≠ generalGershgorinCenter γ T μ k := fun heq ↦
  hz <| Set.mem_iUnion.mpr ⟨k, by
    rw [heq, generalGershgorinDisk_def]
    exact Metric.mem_closedBall_self (generalGershgorinRadius_nonneg β T μ hq k)⟩

/-- Center `i ω(ξ_k) + i c ξ_k` of the `k`-th Gershgorin disk for `i ω(-i ∂_x) + c ∂_x + ∂_x Q`. -/
def gershgorinCenter (ω : ℝ → ℝ) (c T μ : ℝ) (k : ℤ) : ℂ :=
  Complex.I * (ω (floquetWaveNumber T μ k) : ℂ) +
    Complex.I * (c : ℂ) * (floquetWaveNumber T μ k : ℂ)

/-- Definitional formula for `gershgorinCenter`. -/
theorem gershgorinCenter_def (ω : ℝ → ℝ) (c T μ : ℝ) (k : ℤ) :
    gershgorinCenter ω c T μ k =
      Complex.I * (ω (floquetWaveNumber T μ k) : ℂ) +
        Complex.I * (c : ℂ) * (floquetWaveNumber T μ k : ℂ) := by rfl

/-- Identification of `gershgorinCenter` with `generalGershgorinCenter (fun ξ ↦ ω ξ + c * ξ)`. -/
theorem gershgorinCenter_eq_generalGershgorinCenter (ω : ℝ → ℝ) (c T μ : ℝ) (k : ℤ) :
    gershgorinCenter ω c T μ k = generalGershgorinCenter (fun ξ ↦ ω ξ + c * ξ) T μ k := by
  simp only [gershgorinCenter, generalGershgorinCenter, Complex.ofReal_add, Complex.ofReal_mul]
  ring

/-- Radius `|floquetWaveNumber T μ k| · qNorm` of the `k`-th dispersive Gershgorin disk. -/
def gershgorinRadius (T μ qNorm : ℝ) (k : ℤ) : ℝ := |floquetWaveNumber T μ k| * qNorm

/-- Definitional formula for `gershgorinRadius`. -/
theorem gershgorinRadius_def (T μ qNorm : ℝ) (k : ℤ) :
    gershgorinRadius T μ qNorm k = |floquetWaveNumber T μ k| * qNorm := by rfl

/-- Closed `k`-th Gershgorin disk for `i ω(-i ∂_x) + c ∂_x + ∂_x Q`. -/
def gershgorinDisk (ω : ℝ → ℝ) (c T μ qNorm : ℝ) (k : ℤ) : Set ℂ :=
  Metric.closedBall (gershgorinCenter ω c T μ k) (gershgorinRadius T μ qNorm k)

/-- Definitional formula for `gershgorinDisk`. -/
theorem gershgorinDisk_def (ω : ℝ → ℝ) (c T μ qNorm : ℝ) (k : ℤ) :
    gershgorinDisk ω c T μ qNorm k =
      Metric.closedBall (gershgorinCenter ω c T μ k) (gershgorinRadius T μ qNorm k) := by rfl

/-- Membership characterization for `gershgorinDisk`. -/
@[simp] theorem mem_gershgorinDisk_iff (ω : ℝ → ℝ) (c T μ qNorm : ℝ) (k : ℤ) (z : ℂ) :
    z ∈ gershgorinDisk ω c T μ qNorm k ↔
      ‖z - gershgorinCenter ω c T μ k‖ ≤ |floquetWaveNumber T μ k| * qNorm := by
  simp [gershgorinDisk, gershgorinRadius, dist_eq_norm]

/-- `gershgorinDisk` specializes `generalGershgorinDisk` to `γ ξ = ω ξ + c * ξ` and `β = id`. -/
theorem gershgorinDisk_eq_generalGershgorinDisk (ω : ℝ → ℝ) (c T μ qNorm : ℝ) (k : ℤ) :
    gershgorinDisk ω c T μ qNorm k =
      generalGershgorinDisk (fun ξ ↦ ω ξ + c * ξ) id T μ qNorm k := by
  rw [gershgorinDisk_def, generalGershgorinDisk_def, gershgorinCenter_eq_generalGershgorinCenter,
    gershgorinRadius_def, generalGershgorinRadius_def, id_eq]

/-- Center `i c ξ_k` of the `k`-th BBM Gershgorin disk. -/
def bbmGershgorinCenter (c T μ : ℝ) (k : ℤ) : ℂ :=
  Complex.I * (c : ℂ) * (floquetWaveNumber T μ k : ℂ)

/-- Definitional formula for `bbmGershgorinCenter`. -/
theorem bbmGershgorinCenter_def (c T μ : ℝ) (k : ℤ) :
    bbmGershgorinCenter c T μ k = Complex.I * (c : ℂ) * (floquetWaveNumber T μ k : ℂ) := by rfl

/-- Radius `(|ξ_k| / (1 + ξ_k²)) · qNorm` of the `k`-th BBM Gershgorin disk. -/
def bbmGershgorinRadius (T μ qNorm : ℝ) (k : ℤ) : ℝ :=
  (|floquetWaveNumber T μ k| / (1 + floquetWaveNumber T μ k ^ 2)) * qNorm

/-- Definitional formula for `bbmGershgorinRadius`. -/
theorem bbmGershgorinRadius_def (T μ qNorm : ℝ) (k : ℤ) :
    bbmGershgorinRadius T μ qNorm k =
      (|floquetWaveNumber T μ k| / (1 + floquetWaveNumber T μ k ^ 2)) * qNorm := by rfl

/-- Closed `k`-th Gershgorin disk for the linearized BBM operator `c ∂_x + (1 - ∂_x²)⁻¹ ∂_x Q`. -/
def bbmGershgorinDisk (c T μ qNorm : ℝ) (k : ℤ) : Set ℂ :=
  Metric.closedBall (bbmGershgorinCenter c T μ k) (bbmGershgorinRadius T μ qNorm k)

/-- Definitional formula for `bbmGershgorinDisk`. -/
theorem bbmGershgorinDisk_def (c T μ qNorm : ℝ) (k : ℤ) :
    bbmGershgorinDisk c T μ qNorm k =
      Metric.closedBall (bbmGershgorinCenter c T μ k) (bbmGershgorinRadius T μ qNorm k) := by rfl

/-- Membership characterization for `bbmGershgorinDisk`. -/
@[simp] theorem mem_bbmGershgorinDisk_iff (c T μ qNorm : ℝ) (k : ℤ) (z : ℂ) :
    z ∈ bbmGershgorinDisk c T μ qNorm k ↔
      ‖z - bbmGershgorinCenter c T μ k‖ ≤
        (|floquetWaveNumber T μ k| / (1 + floquetWaveNumber T μ k ^ 2)) * qNorm := by
  simp [bbmGershgorinDisk, bbmGershgorinRadius, dist_eq_norm]

/-- `bbmGershgorinDisk` specializes `generalGershgorinDisk` to `γ ξ = c * ξ` and
`β ξ = ξ / (1 + ξ ^ 2)`. -/
theorem bbmGershgorinDisk_eq_generalGershgorinDisk (c T μ qNorm : ℝ) (k : ℤ) :
    bbmGershgorinDisk c T μ qNorm k =
      generalGershgorinDisk (fun ξ ↦ c * ξ) (fun ξ ↦ ξ / (1 + ξ ^ 2)) T μ qNorm k := by
  rw [bbmGershgorinDisk_def, generalGershgorinDisk_def]; congr 1
  · simp only [bbmGershgorinCenter_def, generalGershgorinCenter_def, Complex.ofReal_mul]; ring
  · simp only [bbmGershgorinRadius_def, generalGershgorinRadius_def, abs_div]
    rw [abs_of_pos (by positivity : 0 < 1 + floquetWaveNumber T μ k ^ 2)]

end GershgorinDisks

section UnboundedModalOperators

variable {T : ℝ} [Fact (0 < T)]

/-- Modal output `k`-th Fourier coefficient `i γ(ξ_k) û_k + τ i β(ξ_k) (Q u)ˆ_k` of `A_τ u`. -/
def generalModalCoeff (γ β : ℝ → ℝ) (Q : C(AddCircle T, ℝ)) (μ τ : ℝ)
    (u : CircleL2 T) (k : ℤ) : ℂ :=
  Complex.I * (γ (floquetWaveNumber T μ k) : ℂ) * fourierCoeff u k +
    (τ : ℂ) * Complex.I * (β (floquetWaveNumber T μ k) : ℂ) * fourierCoeff (potentialMulCLM Q u) k

/-- Definitional formula for `generalModalCoeff`. -/
theorem generalModalCoeff_def (γ β : ℝ → ℝ) (Q : C(AddCircle T, ℝ)) (μ τ : ℝ)
    (u : CircleL2 T) (k : ℤ) :
    generalModalCoeff γ β Q μ τ u k =
      Complex.I * (γ (floquetWaveNumber T μ k) : ℂ) * fourierCoeff u k +
        (τ : ℂ) * Complex.I * (β (floquetWaveNumber T μ k) : ℂ) *
          fourierCoeff (potentialMulCLM Q u) k := by rfl

private theorem generalModalCoeff_zero (γ β : ℝ → ℝ) (Q : C(AddCircle T, ℝ)) (μ τ : ℝ) (k : ℤ) :
    generalModalCoeff γ β Q μ τ (0 : CircleL2 T) k = 0 := by
  rw [generalModalCoeff_def, map_zero, ← fourierCoeffCLM_apply k 0, map_zero]; simp

private theorem generalModalCoeff_add (γ β : ℝ → ℝ) (Q : C(AddCircle T, ℝ)) (μ τ : ℝ)
    (u v : CircleL2 T) (k : ℤ) :
    generalModalCoeff γ β Q μ τ (u + v) k =
      generalModalCoeff γ β Q μ τ u k + generalModalCoeff γ β Q μ τ v k := by
  simp only [generalModalCoeff_def, ← fourierCoeffCLM_apply, map_add]; ring

private theorem generalModalCoeff_smul (γ β : ℝ → ℝ) (Q : C(AddCircle T, ℝ)) (μ τ : ℝ)
    (a : ℂ) (u : CircleL2 T) (k : ℤ) :
    generalModalCoeff γ β Q μ τ (a • u) k = a * generalModalCoeff γ β Q μ τ u k := by
  simp only [generalModalCoeff_def, ← fourierCoeffCLM_apply, map_smul, smul_eq_mul]; ring

/-- Domain submodule `{u ∈ CircleL2 T | (generalModalCoeff γ β Q μ τ u k)_k ∈ ℓ²(ℤ)}`. -/
def generalDispersiveDomain (γ β : ℝ → ℝ) (Q : C(AddCircle T, ℝ)) (μ τ : ℝ) :
    Submodule ℂ (CircleL2 T) where
  carrier := {u : CircleL2 T | Memℓp (generalModalCoeff γ β Q μ τ u) 2}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, show generalModalCoeff γ β Q μ τ 0 = 0 from
      funext (generalModalCoeff_zero γ β Q μ τ)]
    exact zero_memℓp
  add_mem' {u v} hu hv := by
    change Memℓp (generalModalCoeff γ β Q μ τ (u + v)) 2
    convert hu.add hv using 1; ext k; exact generalModalCoeff_add γ β Q μ τ u v k
  smul_mem' a {u} hu := by
    change Memℓp (generalModalCoeff γ β Q μ τ (a • u)) 2
    convert hu.const_smul a using 1; ext k; exact generalModalCoeff_smul γ β Q μ τ a u k

/-- Membership characterization for `generalDispersiveDomain`. -/
@[simp] theorem mem_generalDispersiveDomain_iff (γ β : ℝ → ℝ) (Q : C(AddCircle T, ℝ)) (μ τ : ℝ)
    (u : CircleL2 T) :
    u ∈ generalDispersiveDomain γ β Q μ τ ↔ Memℓp (generalModalCoeff γ β Q μ τ u) 2 := by rfl

/-- Unified unbounded quasiperiodic dispersive homotopy operator `A_τ` (`τ ∈ ℝ`) on `CircleL2 T`. -/
def generalDispersiveHomotopy (γ β : ℝ → ℝ) (Q : C(AddCircle T, ℝ)) (μ τ : ℝ) :
    CircleL2 T →ₗ.[ℂ] CircleL2 T where
  domain := generalDispersiveDomain γ β Q μ τ
  toFun :=
    { toFun u := (fourierBasis (T := T)).repr.symm ⟨generalModalCoeff γ β Q μ τ u.1, u.2⟩
      map_add' u v := by
        rw [← map_add]; congr 1; ext k; exact generalModalCoeff_add γ β Q μ τ u.1 v.1 k
      map_smul' a u := by
        rw [RingHom.id_apply, ← map_smul]; congr 1; ext k
        exact generalModalCoeff_smul γ β Q μ τ a u.1 k }

/-- Domain of `generalDispersiveHomotopy` equals `generalDispersiveDomain`. -/
@[simp] theorem domain_generalDispersiveHomotopy (γ β : ℝ → ℝ) (Q : C(AddCircle T, ℝ)) (μ τ : ℝ) :
    (generalDispersiveHomotopy γ β Q μ τ).domain = generalDispersiveDomain γ β Q μ τ := by rfl

/-- Membership characterization for `(generalDispersiveHomotopy γ β Q μ τ).domain`. -/
theorem mem_domain_generalDispersiveHomotopy_iff (γ β : ℝ → ℝ) (Q : C(AddCircle T, ℝ))
    (μ τ : ℝ) (u : CircleL2 T) :
    u ∈ (generalDispersiveHomotopy γ β Q μ τ).domain ↔
      Memℓp (generalModalCoeff γ β Q μ τ u) 2 := by rfl

/-- **Modal evaluation formula** for `generalDispersiveHomotopy`. -/
@[simp] theorem fourierCoeff_generalDispersiveHomotopy (γ β : ℝ → ℝ) (Q : C(AddCircle T, ℝ))
    (μ τ : ℝ) (u : (generalDispersiveHomotopy γ β Q μ τ).domain) (k : ℤ) :
    fourierCoeff (generalDispersiveHomotopy γ β Q μ τ u) k =
      generalModalCoeff γ β Q μ τ (u : CircleL2 T) k := by
  rw [← fourierBasis_repr]
  change (fourierBasis (T := T)).repr
    ((fourierBasis (T := T)).repr.symm ⟨generalModalCoeff γ β Q μ τ u.1, u.2⟩) k = _
  rw [LinearIsometryEquiv.apply_symm_apply]

/-- At `τ = 0`, every Fourier basis vector `fourierBasis k₀` lies in `(A_0).domain`. -/
theorem fourierBasis_mem_domain_generalDispersiveHomotopy_zero (γ β : ℝ → ℝ)
    (Q : C(AddCircle T, ℝ)) (μ : ℝ) (k₀ : ℤ) :
    fourierBasis (T := T) k₀ ∈ (generalDispersiveHomotopy γ β Q μ 0).domain := by
  rw [mem_domain_generalDispersiveHomotopy_iff]
  refine memℓp_gen (summable_of_ne_finset_zero (s := {k₀}) fun k hk ↦ ?_)
  have hne : k ≠ k₀ := fun h ↦ hk (Finset.mem_singleton.mpr h)
  rw [generalModalCoeff_def, ← fourierBasis_repr, HilbertBasis.repr_self]; simp [hne]

/-- At `τ = 0`, `fourierBasis k₀` is an eigenfunction with eigenvalue `i γ(ξ_{k₀})`. -/
theorem generalDispersiveHomotopy_zero_fourierBasis (γ β : ℝ → ℝ)
    (Q : C(AddCircle T, ℝ)) (μ : ℝ) (k₀ : ℤ) :
    generalDispersiveHomotopy γ β Q μ 0
      ⟨fourierBasis (T := T) k₀,
        fourierBasis_mem_domain_generalDispersiveHomotopy_zero γ β Q μ k₀⟩ =
      generalGershgorinCenter γ T μ k₀ • fourierBasis (T := T) k₀ := by
  apply circleL2_ext_fourierCoeff; intro k
  rw [fourierCoeff_generalDispersiveHomotopy, ← fourierCoeffCLM_apply k (_ • _), map_smul,
    smul_eq_mul, fourierCoeffCLM_apply, generalModalCoeff_def, ← fourierBasis_repr,
    HilbertBasis.repr_self]
  by_cases hk : k = k₀ <;> simp [hk, generalGershgorinCenter_def]

/-- When `Q = 0`, every `fourierBasis k₀` belongs to `(generalDispersiveHomotopy γ β 0 μ τ).domain`.
-/
theorem fourierBasis_mem_domain_generalDispersiveHomotopy_zero_potential (γ β : ℝ → ℝ)
    (μ τ : ℝ) (k₀ : ℤ) :
    fourierBasis (T := T) k₀ ∈ (generalDispersiveHomotopy γ β 0 μ τ).domain := by
  have heq : generalModalCoeff γ β 0 μ τ (fourierBasis (T := T) k₀) =
      generalModalCoeff γ β 0 μ 0 (fourierBasis (T := T) k₀) := by
    ext k
    rw [generalModalCoeff_def, generalModalCoeff_def, potentialMulCLM_zero, zero_apply,
      ← fourierCoeffCLM_apply k 0, map_zero]; simp
  rw [mem_domain_generalDispersiveHomotopy_iff, heq]
  exact fourierBasis_mem_domain_generalDispersiveHomotopy_zero γ β 0 μ k₀

/-- When `Q = 0`, `fourierBasis k₀` is an eigenfunction of `generalDispersiveHomotopy γ β 0 μ τ`
with eigenvalue `generalGershgorinCenter γ T μ k₀`. -/
theorem generalDispersiveHomotopy_zero_potential_fourierBasis (γ β : ℝ → ℝ)
    (μ τ : ℝ) (k₀ : ℤ) :
    generalDispersiveHomotopy γ β 0 μ τ
      ⟨fourierBasis (T := T) k₀,
        fourierBasis_mem_domain_generalDispersiveHomotopy_zero_potential γ β μ τ k₀⟩ =
      generalGershgorinCenter γ T μ k₀ • fourierBasis (T := T) k₀ := by
  apply circleL2_ext_fourierCoeff; intro k
  rw [fourierCoeff_generalDispersiveHomotopy, ← fourierCoeffCLM_apply k (_ • _), map_smul,
    smul_eq_mul, fourierCoeffCLM_apply, generalModalCoeff_def, potentialMulCLM_zero,
    zero_apply, ← fourierCoeffCLM_apply k 0, map_zero, mul_zero, add_zero,
    ← fourierBasis_repr, HilbertBasis.repr_self]
  by_cases hk : k = k₀ <;> simp [hk, generalGershgorinCenter_def]

/-- Homotopy family `i ω(-i ∂_x) + c ∂_x + τ ∂_x Q(x)` (`τ ∈ [0, 1]`) on `CircleL2 T`. -/
def dispersiveHamiltonianHomotopy (ω : ℝ → ℝ) (c : ℝ) (Q : C(AddCircle T, ℝ)) (μ τ : ℝ) :
    CircleL2 T →ₗ.[ℂ] CircleL2 T :=
  generalDispersiveHomotopy (fun ξ ↦ ω ξ + c * ξ) id Q μ τ

/-- Definitional formula for `dispersiveHamiltonianHomotopy`. -/
theorem dispersiveHamiltonianHomotopy_def (ω : ℝ → ℝ) (c : ℝ) (Q : C(AddCircle T, ℝ)) (μ τ : ℝ) :
    dispersiveHamiltonianHomotopy ω c Q μ τ =
      generalDispersiveHomotopy (fun ξ ↦ ω ξ + c * ξ) id Q μ τ := by rfl

/-- Full linearized dispersive Hamiltonian operator `i ω(-i ∂_x) + c ∂_x + ∂_x Q(x)` (`τ = 1`). -/
def dispersiveHamiltonianOp (ω : ℝ → ℝ) (c : ℝ) (Q : C(AddCircle T, ℝ)) (μ : ℝ) :
    CircleL2 T →ₗ.[ℂ] CircleL2 T := dispersiveHamiltonianHomotopy ω c Q μ 1

/-- Definitional formula for `dispersiveHamiltonianOp`. -/
theorem dispersiveHamiltonianOp_def (ω : ℝ → ℝ) (c : ℝ) (Q : C(AddCircle T, ℝ)) (μ : ℝ) :
    dispersiveHamiltonianOp ω c Q μ = dispersiveHamiltonianHomotopy ω c Q μ 1 := by rfl

/-- Modal evaluation formula for `dispersiveHamiltonianOp`. -/
@[simp] theorem fourierCoeff_dispersiveHamiltonianOp (ω : ℝ → ℝ) (c : ℝ) (Q : C(AddCircle T, ℝ))
    (μ : ℝ) (u : (dispersiveHamiltonianOp ω c Q μ).domain) (k : ℤ) :
    fourierCoeff (dispersiveHamiltonianOp ω c Q μ u) k =
      gershgorinCenter ω c T μ k * fourierCoeff (u : CircleL2 T) k +
        Complex.I * (floquetWaveNumber T μ k : ℂ) *
          fourierCoeff (potentialMulCLM Q (u : CircleL2 T)) k := by
  have hu : (u : CircleL2 T) ∈
      (generalDispersiveHomotopy (fun ξ ↦ ω ξ + c * ξ) id Q μ 1).domain := by
    rw [← dispersiveHamiltonianHomotopy_def, ← dispersiveHamiltonianOp_def]; exact u.2
  have heq : dispersiveHamiltonianOp ω c Q μ u =
      generalDispersiveHomotopy (fun ξ ↦ ω ξ + c * ξ) id Q μ 1 ⟨u.1, hu⟩ := rfl
  rw [heq, fourierCoeff_generalDispersiveHomotopy, generalModalCoeff_def,
    gershgorinCenter_eq_generalGershgorinCenter, generalGershgorinCenter_def]; simp

/-- Homotopy family `c ∂_x + τ (1 - ∂_x²)⁻¹ ∂_x Q(x)` for linearized BBM on `CircleL2 T`. -/
def bbmHomotopy (c : ℝ) (Q : C(AddCircle T, ℝ)) (μ τ : ℝ) : CircleL2 T →ₗ.[ℂ] CircleL2 T :=
  generalDispersiveHomotopy (fun ξ ↦ c * ξ) (fun ξ ↦ ξ / (1 + ξ ^ 2)) Q μ τ

/-- Definitional formula for `bbmHomotopy`. -/
theorem bbmHomotopy_def (c : ℝ) (Q : C(AddCircle T, ℝ)) (μ τ : ℝ) :
    bbmHomotopy c Q μ τ =
      generalDispersiveHomotopy (fun ξ ↦ c * ξ) (fun ξ ↦ ξ / (1 + ξ ^ 2)) Q μ τ := by rfl

/-- Full linearized BBM operator `c ∂_x + (1 - ∂_x²)⁻¹ ∂_x Q(x)` (`τ = 1`) on `CircleL2 T`. -/
def bbmOperator (c : ℝ) (Q : C(AddCircle T, ℝ)) (μ : ℝ) : CircleL2 T →ₗ.[ℂ] CircleL2 T :=
  bbmHomotopy c Q μ 1

/-- Definitional formula for `bbmOperator`. -/
theorem bbmOperator_def (c : ℝ) (Q : C(AddCircle T, ℝ)) (μ : ℝ) :
    bbmOperator c Q μ = bbmHomotopy c Q μ 1 := by rfl

/-- Modal evaluation formula for `bbmOperator`. -/
@[simp] theorem fourierCoeff_bbmOperator (c : ℝ) (Q : C(AddCircle T, ℝ)) (μ : ℝ)
    (u : (bbmOperator c Q μ).domain) (k : ℤ) :
    fourierCoeff (bbmOperator c Q μ u) k =
      bbmGershgorinCenter c T μ k * fourierCoeff (u : CircleL2 T) k +
        Complex.I * ((floquetWaveNumber T μ k / (1 + floquetWaveNumber T μ k ^ 2) : ℝ) : ℂ) *
          fourierCoeff (potentialMulCLM Q (u : CircleL2 T)) k := by
  have hu : (u : CircleL2 T) ∈
      (generalDispersiveHomotopy (fun ξ ↦ c * ξ) (fun ξ ↦ ξ / (1 + ξ ^ 2)) Q μ 1).domain := by
    rw [← bbmHomotopy_def, ← bbmOperator_def]; exact u.2
  have heq : bbmOperator c Q μ u =
      generalDispersiveHomotopy (fun ξ ↦ c * ξ) (fun ξ ↦ ξ / (1 + ξ ^ 2)) Q μ 1 ⟨u.1, hu⟩ := rfl
  rw [heq, fourierCoeff_generalDispersiveHomotopy, generalModalCoeff_def, bbmGershgorinCenter_def]
  simp [mul_assoc]

end UnboundedModalOperators

/-! ## Section 4: Modal Eigenvalues and Gershgorin Disk Localization -/

section GershgorinLocalization

/-- `z : ℂ` is an eigenvalue of a partial linear map `A : E →ₗ.[ℂ] E` if there exists a nonzero
vector `u` in `A.domain` such that `A u = z • u`. -/
def HasModalEigenvalue {E : Type*} [AddCommGroup E] [Module ℂ E]
    (A : E →ₗ.[ℂ] E) (z : ℂ) : Prop :=
  ∃ u : A.domain, (u : E) ≠ 0 ∧ A u = z • (u : E)

/-- Unfolding characterization of `HasModalEigenvalue`. -/
@[simp]
theorem hasModalEigenvalue_iff {E : Type*} [AddCommGroup E] [Module ℂ E]
    (A : E →ₗ.[ℂ] E) (z : ℂ) :
    HasModalEigenvalue A z ↔ ∃ u : A.domain, (u : E) ≠ 0 ∧ A u = z • (u : E) := by rfl

/-- Every eigenvalue of a partial linear map belongs to its `LinearPMap.spectrum`. -/
theorem HasModalEigenvalue.mem_spectrum {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [Module ℂ E] {A : E →ₗ.[ℂ] E} {z : ℂ} (hz : HasModalEigenvalue A z) :
    z ∈ A.spectrum := by
  rw [LinearPMap.mem_spectrum_iff]
  intro hres
  obtain ⟨u, hu0, hAu⟩ := hz
  exact hu0 (congrArg Subtype.val (LinearPMap.eq_zero_of_apply_eq_smul hres u hAu))

variable {T : ℝ} [Fact (0 < T)]

/-- Any nonzero `u ∈ CircleL2 T` attains its positive maximum Fourier-coefficient modulus at some
integer mode `k₀ : ℤ`. -/
theorem exists_max_norm_fourierCoeff {u : CircleL2 T} (hu : u ≠ 0) :
    ∃ k₀ : ℤ, 0 < ‖fourierCoeff u k₀‖ ∧
      ∀ ℓ : ℤ, ‖fourierCoeff u ℓ‖ ≤ ‖fourierCoeff u k₀‖ := by
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℤ, fourierCoeff u k₁ ≠ 0 := by
    by_contra hzero; push Not at hzero
    exact hu (circleL2_ext_fourierCoeff fun k ↦ by
      rw [hzero k, ← fourierCoeffCLM_apply, map_zero])
  set δ := ‖fourierCoeff u k₁‖
  have hδ : 0 < δ := norm_pos_iff.mpr hk₁
  have hlim : Tendsto (fun k : ℤ ↦ ‖fourierCoeff u k‖) cofinite (𝓝 0) := by
    simpa using (tendsto_fourierCoeff_cofinite u).norm
  have hev := hlim.eventually (gt_mem_nhds hδ)
  rw [eventually_cofinite] at hev
  have hfin : {k : ℤ | δ ≤ ‖fourierCoeff u k‖}.Finite := hev.subset fun _ hk ↦ not_lt.mpr hk
  classical
  let S : Finset ℤ := hfin.toFinset
  have hk₁S : k₁ ∈ S := hfin.mem_toFinset.mpr (show δ ≤ ‖fourierCoeff u k₁‖ from le_rfl)
  obtain ⟨k₀, _, hk₀max⟩ := S.exists_max_image (fun k ↦ ‖fourierCoeff u k‖) ⟨k₁, hk₁S⟩
  refine ⟨k₀, hδ.trans_le (hk₀max k₁ hk₁S), fun ℓ ↦ ?_⟩
  by_cases hℓ : δ ≤ ‖fourierCoeff u ℓ‖
  · exact hk₀max ℓ (hfin.mem_toFinset.mpr hℓ)
  · exact (le_of_not_ge hℓ).trans (hk₀max k₁ hk₁S)

/-- **Unified Gershgorin Localization Theorem.**
For any `Q : C(AddCircle T, ℝ)` with absolutely summable Fourier series and any homotopy parameter
`τ ∈ [0, 1]`, every eigenvalue `z` of `generalDispersiveHomotopy γ β Q μ τ` lies in the union
`⋃ k : ℤ, generalGershgorinDisk γ β T μ (potentialL1Norm Q) k`. -/
theorem mem_iUnion_generalGershgorinDisk_of_hasModalEigenvalue
    {γ β : ℝ → ℝ} {Q : C(AddCircle T, ℝ)}
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    {μ τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {z : ℂ}
    (hz : HasModalEigenvalue (generalDispersiveHomotopy γ β Q μ τ) z) :
    z ∈ ⋃ k : ℤ, generalGershgorinDisk γ β T μ (potentialL1Norm Q) k := by
  obtain ⟨u, hu_ne, hAu⟩ := hz
  obtain ⟨k₀, hk₀_pos, hk₀_max⟩ := exists_max_norm_fourierCoeff hu_ne
  refine Set.mem_iUnion.mpr ⟨k₀, ?_⟩
  rw [mem_generalGershgorinDisk_iff]
  have hmode : generalModalCoeff γ β Q μ τ (u : CircleL2 T) k₀ =
      z * fourierCoeff (u : CircleL2 T) k₀ := by
    have hc := congrArg (fun w : CircleL2 T ↦ fourierCoeff w k₀) hAu
    rwa [fourierCoeff_generalDispersiveHomotopy, ← fourierCoeffCLM_apply k₀ (z • _), map_smul,
      smul_eq_mul, fourierCoeffCLM_apply] at hc
  have hdiff : (z - Complex.I * (γ (floquetWaveNumber T μ k₀) : ℂ)) *
      fourierCoeff (u : CircleL2 T) k₀ =
      (τ : ℂ) * Complex.I * (β (floquetWaveNumber T μ k₀) : ℂ) *
        fourierCoeff (potentialMulCLM Q (u : CircleL2 T)) k₀ := by
    rw [generalModalCoeff_def] at hmode; linear_combination -hmode
  have hnorm_eq := congrArg norm hdiff
  simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at hnorm_eq
  have hτ_le : |τ| ≤ 1 := abs_le.mpr ⟨by linarith [hτ.1], hτ.2⟩
  have hsup_le : (⨆ ℓ : ℤ, ‖fourierCoeff (u : CircleL2 T) ℓ‖) ≤
      ‖fourierCoeff (u : CircleL2 T) k₀‖ := ciSup_le hk₀_max
  have hconv := norm_fourierCoeff_potentialMulCLM_le hQ (u : CircleL2 T) k₀
  have hprod : |τ| * |β (floquetWaveNumber T μ k₀)| *
      ‖fourierCoeff (potentialMulCLM Q (u : CircleL2 T)) k₀‖ ≤
      (|β (floquetWaveNumber T μ k₀)| * potentialL1Norm Q) *
        ‖fourierCoeff (u : CircleL2 T) k₀‖ := by
    calc
      |τ| * |β (floquetWaveNumber T μ k₀)| *
          ‖fourierCoeff (potentialMulCLM Q (u : CircleL2 T)) k₀‖
        ≤ 1 * |β (floquetWaveNumber T μ k₀)| *
            (potentialL1Norm Q * ⨆ ℓ : ℤ, ‖fourierCoeff (u : CircleL2 T) ℓ‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hτ_le (abs_nonneg _)) hconv
            (norm_nonneg _) (by positivity)
      _ ≤ 1 * |β (floquetWaveNumber T μ k₀)| *
            (potentialL1Norm Q * ‖fourierCoeff (u : CircleL2 T) k₀‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsup_le (potentialL1Norm_nonneg Q)) (by positivity)
      _ = (|β (floquetWaveNumber T μ k₀)| * potentialL1Norm Q) *
            ‖fourierCoeff (u : CircleL2 T) k₀‖ := by ring
  rw [← hnorm_eq] at hprod
  exact le_of_mul_le_mul_right hprod hk₀_pos

/-- Gershgorin localization for `dispersiveHamiltonianHomotopy ω c Q μ τ` (`τ ∈ [0, 1]`). -/
theorem mem_iUnion_gershgorinDisk_of_hasModalEigenvalue_homotopy
    {ω : ℝ → ℝ} {c : ℝ} {Q : C(AddCircle T, ℝ)}
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    {μ τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {z : ℂ}
    (hz : HasModalEigenvalue (dispersiveHamiltonianHomotopy ω c Q μ τ) z) :
    z ∈ ⋃ k : ℤ, gershgorinDisk ω c T μ (potentialL1Norm Q) k := by
  simp_rw [gershgorinDisk_eq_generalGershgorinDisk]
  rw [dispersiveHamiltonianHomotopy_def] at hz
  exact mem_iUnion_generalGershgorinDisk_of_hasModalEigenvalue hQ hτ hz

/-- Gershgorin localization for `dispersiveHamiltonianOp ω c Q μ`. -/
theorem mem_iUnion_gershgorinDisk_of_hasModalEigenvalue
    {ω : ℝ → ℝ} {c : ℝ} {Q : C(AddCircle T, ℝ)}
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    {μ : ℝ} {z : ℂ} (hz : HasModalEigenvalue (dispersiveHamiltonianOp ω c Q μ) z) :
    z ∈ ⋃ k : ℤ, gershgorinDisk ω c T μ (potentialL1Norm Q) k := by
  rw [dispersiveHamiltonianOp_def] at hz
  exact mem_iUnion_gershgorinDisk_of_hasModalEigenvalue_homotopy hQ ⟨zero_le_one, le_rfl⟩ hz

/-- **Gershgorin localization for zero-mean potentials** in terms of `reducedPotentialL1Norm Q`. -/
theorem mem_iUnion_gershgorinDisk_reduced_of_hasModalEigenvalue
    {ω : ℝ → ℝ} {c : ℝ} {Q : C(AddCircle T, ℝ)}
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    (hmean : ∫ x, Q x ∂AddCircle.haarAddCircle = 0)
    {μ : ℝ} {z : ℂ} (hz : HasModalEigenvalue (dispersiveHamiltonianOp ω c Q μ) z) :
    z ∈ ⋃ k : ℤ, gershgorinDisk ω c T μ (reducedPotentialL1Norm Q) k := by
  rw [reducedPotentialL1Norm_eq_potentialL1Norm_of_zero_mean Q hmean]
  exact mem_iUnion_gershgorinDisk_of_hasModalEigenvalue hQ hz

/-- Gershgorin localization for `bbmHomotopy c Q μ τ` (`τ ∈ [0, 1]`). -/
theorem mem_iUnion_bbmGershgorinDisk_of_hasModalEigenvalue_homotopy
    {c : ℝ} {Q : C(AddCircle T, ℝ)}
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    {μ τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {z : ℂ}
    (hz : HasModalEigenvalue (bbmHomotopy c Q μ τ) z) :
    z ∈ ⋃ k : ℤ, bbmGershgorinDisk c T μ (potentialL1Norm Q) k := by
  simp_rw [bbmGershgorinDisk_eq_generalGershgorinDisk]
  rw [bbmHomotopy_def] at hz
  exact mem_iUnion_generalGershgorinDisk_of_hasModalEigenvalue hQ hτ hz

/-- Gershgorin localization for the linearized BBM operator `bbmOperator c Q μ`. -/
theorem mem_iUnion_bbmGershgorinDisk_of_hasModalEigenvalue
    {c : ℝ} {Q : C(AddCircle T, ℝ)}
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    {μ : ℝ} {z : ℂ} (hz : HasModalEigenvalue (bbmOperator c Q μ) z) :
    z ∈ ⋃ k : ℤ, bbmGershgorinDisk c T μ (potentialL1Norm Q) k := by
  rw [bbmOperator_def] at hz
  exact mem_iUnion_bbmGershgorinDisk_of_hasModalEigenvalue_homotopy hQ ⟨zero_le_one, le_rfl⟩ hz

end GershgorinLocalization

/-! ## Section 5: Floquet Complex-Conjugation Intertwining and Eigenvalue Symmetry -/

section FloquetConjugationSymmetry

variable {T : ℝ} [Fact (0 < T)]

/-- Anti-unitary mode-shifted conjugation `u ↦ fourierLp ∞ n • star u` on `CircleL2 T`, whose
`k`-th Fourier coefficient is `conj (fourierCoeff u (n - k))`. -/
private def conjModeShift (n : ℤ) (u : CircleL2 T) : CircleL2 T :=
  fourierLp (T := T) ∞ n • star u

private theorem fourierCoeff_conjModeShift (n : ℤ) (u : CircleL2 T) (k : ℤ) :
    fourierCoeff (conjModeShift n u) k = starRingEnd ℂ (fourierCoeff u (n - k)) := by
  rw [conjModeShift, TauCeti.fourierCoeff_fourierLp_smul,
    congrFun (fourierCoeff_congr_ae (Lp.coeFn_star u)) (k - n)]
  change fourierCoeff (fun x ↦ star ((u : AddCircle T → ℂ) x)) (k - n) = _
  rw [TauCeti.fourierCoeff_star, neg_sub, RCLike.star_def]

private theorem conjModeShift_zero_left (u : CircleL2 T) : conjModeShift (T := T) 0 u = star u :=
  TauCeti.fourierLp_zero_smul (star u)

private theorem conjModeShift_involutive (n : ℤ) (u : CircleL2 T) :
    conjModeShift n (conjModeShift n u) = u := by
  apply circleL2_ext_fourierCoeff; intro k
  rw [fourierCoeff_conjModeShift, fourierCoeff_conjModeShift, RingHomCompTriple.comp_apply,
    RingHom.id_apply, sub_sub_cancel]

private theorem conjModeShift_smul (n : ℤ) (z : ℂ) (u : CircleL2 T) :
    conjModeShift n (z • u) = starRingEnd ℂ z • conjModeShift n u := by
  apply circleL2_ext_fourierCoeff; intro k
  rw [fourierCoeff_conjModeShift, ← fourierCoeffCLM_apply (n - k) (z • u), map_smul, smul_eq_mul,
    fourierCoeffCLM_apply, map_mul, ← fourierCoeffCLM_apply k (_ • _), map_smul, smul_eq_mul,
    fourierCoeffCLM_apply, fourierCoeff_conjModeShift]

private theorem conjModeShift_eq_zero_iff (n : ℤ) (u : CircleL2 T) :
    conjModeShift n u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← conjModeShift_involutive n u, h]; simp [conjModeShift]
  · subst h; simp [conjModeShift]

private theorem potentialMulCLM_conjModeShift (Q : C(AddCircle T, ℝ)) (n : ℤ) (u : CircleL2 T) :
    potentialMulCLM Q (conjModeShift n u) = conjModeShift n (potentialMulCLM Q u) := by
  dsimp only [conjModeShift]; apply Lp.ext
  filter_upwards [potentialMulCLM_ae Q (fourierLp (T := T) ∞ n • star u),
    TauCeti.coeFn_fourierLp_smul n (star u), Lp.coeFn_star u,
    TauCeti.coeFn_fourierLp_smul n (star (potentialMulCLM Q u)),
    Lp.coeFn_star (potentialMulCLM Q u), potentialMulCLM_ae Q u]
    with x hQ1 hf1 hsu hf2 hsQ hQ2
  rw [hQ1, hf1, hsu, hf2, hsQ, Pi.star_apply, Pi.star_apply, hQ2]
  simp only [RCLike.star_def, map_mul, Complex.conj_ofReal]; ring

private theorem generalModalCoeff_conjModeShift
    {γ β : ℝ → ℝ} (hγ : Function.Odd γ) (hβ : Function.Odd β)
    (Q : C(AddCircle T, ℝ)) {μ μ' : ℝ} (n : ℤ) (hμ : μ + μ' = -(n : ℝ)) (τ : ℝ)
    (u : CircleL2 T) (k : ℤ) :
    generalModalCoeff γ β Q μ' τ (conjModeShift n u) k =
      starRingEnd ℂ (generalModalCoeff γ β Q μ τ u (n - k)) := by
  have hξ := floquetWaveNumber_sub_of_add_eq_neg T n hμ k
  rw [generalModalCoeff_def, generalModalCoeff_def, hξ, hγ (floquetWaveNumber T μ (n - k)),
    hβ (floquetWaveNumber T μ (n - k)), potentialMulCLM_conjModeShift, fourierCoeff_conjModeShift,
    fourierCoeff_conjModeShift]
  simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]; ring

private theorem conjModeShift_mem_domain_generalDispersiveHomotopy
    {γ β : ℝ → ℝ} (hγ : Function.Odd γ) (hβ : Function.Odd β)
    (Q : C(AddCircle T, ℝ)) {μ μ' : ℝ} (n : ℤ) (hμ : μ + μ' = -(n : ℝ)) (τ : ℝ)
    {u : CircleL2 T} (hu : u ∈ (generalDispersiveHomotopy γ β Q μ τ).domain) :
    conjModeShift n u ∈ (generalDispersiveHomotopy γ β Q μ' τ).domain := by
  rw [mem_domain_generalDispersiveHomotopy_iff] at hu ⊢
  have heq : (fun k : ℤ ↦
      ‖generalModalCoeff γ β Q μ' τ (conjModeShift n u) k‖ ^ (2 : ℝ≥0∞).toReal) =
      fun k : ℤ ↦ ‖generalModalCoeff γ β Q μ τ u (n - k)‖ ^ (2 : ℝ≥0∞).toReal := by
    ext k; rw [generalModalCoeff_conjModeShift hγ hβ Q n hμ τ u k, Complex.norm_conj]
  exact memℓp_gen (heq ▸ (Equiv.subLeft n).summable_iff.mpr (hu.summable (by norm_num)))

private theorem generalDispersiveHomotopy_conjModeShift
    {γ β : ℝ → ℝ} (hγ : Function.Odd γ) (hβ : Function.Odd β)
    (Q : C(AddCircle T, ℝ)) {μ μ' : ℝ} (n : ℤ) (hμ : μ + μ' = -(n : ℝ)) (τ : ℝ)
    (u : (generalDispersiveHomotopy γ β Q μ τ).domain) :
    generalDispersiveHomotopy γ β Q μ' τ
      ⟨conjModeShift n (u : CircleL2 T),
        conjModeShift_mem_domain_generalDispersiveHomotopy hγ hβ Q n hμ τ u.2⟩ =
      conjModeShift n (generalDispersiveHomotopy γ β Q μ τ u) := by
  apply circleL2_ext_fourierCoeff; intro k
  rw [fourierCoeff_generalDispersiveHomotopy,
    generalModalCoeff_conjModeShift hγ hβ Q n hμ τ (u : CircleL2 T) k,
    fourierCoeff_conjModeShift, fourierCoeff_generalDispersiveHomotopy]

/-- Pointwise conjugation `star` maps `(A_{μ, τ}).domain` into `(A_{-μ, τ}).domain` for odd `γ, β`.
-/
theorem star_mem_domain_generalDispersiveHomotopy_neg
    {γ β : ℝ → ℝ} (hγ : Function.Odd γ) (hβ : Function.Odd β) (Q : C(AddCircle T, ℝ)) (μ τ : ℝ)
    {u : CircleL2 T} (hu : u ∈ (generalDispersiveHomotopy γ β Q μ τ).domain) :
    star u ∈ (generalDispersiveHomotopy γ β Q (-μ) τ).domain := by
  rw [← conjModeShift_zero_left]
  exact conjModeShift_mem_domain_generalDispersiveHomotopy hγ hβ Q 0 (by simp) τ hu

/-- **Floquet conjugation intertwining:** for odd `γ, β`, `star` intertwines `A_{μ, τ}` with
`A_{-μ, τ}`. -/
theorem generalDispersiveHomotopy_neg_star
    {γ β : ℝ → ℝ} (hγ : Function.Odd γ) (hβ : Function.Odd β) (Q : C(AddCircle T, ℝ)) (μ τ : ℝ)
    (u : (generalDispersiveHomotopy γ β Q μ τ).domain) :
    generalDispersiveHomotopy γ β Q (-μ) τ
      ⟨star (u : CircleL2 T), star_mem_domain_generalDispersiveHomotopy_neg hγ hβ Q μ τ u.2⟩ =
      star (generalDispersiveHomotopy γ β Q μ τ u) := by
  simpa only [conjModeShift_zero_left] using
    generalDispersiveHomotopy_conjModeShift hγ hβ Q 0 (μ := μ) (μ' := -μ) (by simp) τ u

/-- **Unified Floquet complex-conjugation eigenvalue symmetry** when `μ + μ' = -n`. -/
theorem hasModalEigenvalue_conj_of_add_eq_neg
    {γ β : ℝ → ℝ} (hγ : Function.Odd γ) (hβ : Function.Odd β)
    (Q : C(AddCircle T, ℝ)) {μ μ' : ℝ} (n : ℤ) (hμ : μ + μ' = -(n : ℝ)) (τ : ℝ) (z : ℂ) :
    HasModalEigenvalue (generalDispersiveHomotopy γ β Q μ' τ) (starRingEnd ℂ z) ↔
      HasModalEigenvalue (generalDispersiveHomotopy γ β Q μ τ) z := by
  have hforward : ∀ {μ₁ μ₂ : ℝ}, μ₁ + μ₂ = -(n : ℝ) → ∀ w : ℂ,
      HasModalEigenvalue (generalDispersiveHomotopy γ β Q μ₁ τ) w →
        HasModalEigenvalue (generalDispersiveHomotopy γ β Q μ₂ τ) (starRingEnd ℂ w) := by
    intro μ₁ μ₂ h₁₂ w ⟨u, hu_ne, hAu⟩
    refine ⟨⟨conjModeShift n (u : CircleL2 T),
        conjModeShift_mem_domain_generalDispersiveHomotopy hγ hβ Q n h₁₂ τ u.2⟩,
      (conjModeShift_eq_zero_iff n (u : CircleL2 T)).not.mpr hu_ne, ?_⟩
    rw [generalDispersiveHomotopy_conjModeShift hγ hβ Q n h₁₂ τ u, hAu, conjModeShift_smul]
  exact ⟨fun h ↦ by simpa using hforward (add_comm μ μ' ▸ hμ) (starRingEnd ℂ z) h,
    hforward hμ z⟩

/-- **Floquet conjugation symmetry (`μ ↦ -μ`):** for odd `γ, β`, `conj z` is an eigenvalue at `-μ`
iff `z` is an eigenvalue at `μ`. -/
theorem hasModalEigenvalue_conj_neg_floquet_iff
    {γ β : ℝ → ℝ} (hγ : Function.Odd γ) (hβ : Function.Odd β) (Q : C(AddCircle T, ℝ)) (μ τ : ℝ)
    (z : ℂ) :
    HasModalEigenvalue (generalDispersiveHomotopy γ β Q (-μ) τ) (starRingEnd ℂ z) ↔
      HasModalEigenvalue (generalDispersiveHomotopy γ β Q μ τ) z :=
  hasModalEigenvalue_conj_of_add_eq_neg hγ hβ Q 0 (by simp) τ z

/-- **Periodic conjugation symmetry (`μ = 0`):** eigenvalues at `μ = 0` are closed under `conj`. -/
theorem hasModalEigenvalue_conj_zero_floquet_iff
    {γ β : ℝ → ℝ} (hγ : Function.Odd γ) (hβ : Function.Odd β) (Q : C(AddCircle T, ℝ)) (τ : ℝ)
    (z : ℂ) :
    HasModalEigenvalue (generalDispersiveHomotopy γ β Q 0 τ) (starRingEnd ℂ z) ↔
      HasModalEigenvalue (generalDispersiveHomotopy γ β Q 0 τ) z := by
  simpa using hasModalEigenvalue_conj_neg_floquet_iff hγ hβ Q 0 τ z

/-- **Antiperiodic conjugation symmetry (`μ = 1 / 2`):** eigenvalues at `μ = 1 / 2` are closed
under `conj` via `k ↦ -1 - k`. -/
theorem hasModalEigenvalue_conj_half_floquet_iff
    {γ β : ℝ → ℝ} (hγ : Function.Odd γ) (hβ : Function.Odd β) (Q : C(AddCircle T, ℝ)) (τ : ℝ)
    (z : ℂ) :
    HasModalEigenvalue (generalDispersiveHomotopy γ β Q (1 / 2) τ) (starRingEnd ℂ z) ↔
      HasModalEigenvalue (generalDispersiveHomotopy γ β Q (1 / 2) τ) z :=
  hasModalEigenvalue_conj_of_add_eq_neg hγ hβ Q (-1) (by norm_num) τ z

/-- Floquet conjugation symmetry (`μ ↦ -μ`) for `dispersiveHamiltonianOp ω c Q μ` when `ω` is odd.
-/
theorem hasModalEigenvalue_dispersiveHamiltonianOp_conj_neg_floquet_iff
    {ω : ℝ → ℝ} (hω : Function.Odd ω) (c : ℝ) (Q : C(AddCircle T, ℝ)) (μ : ℝ) (z : ℂ) :
    HasModalEigenvalue (dispersiveHamiltonianOp ω c Q (-μ)) (starRingEnd ℂ z) ↔
      HasModalEigenvalue (dispersiveHamiltonianOp ω c Q μ) z := by
  have hγ : Function.Odd (fun ξ : ℝ ↦ ω ξ + c * ξ) := fun ξ ↦ by dsimp; rw [hω ξ]; ring
  have hβ : Function.Odd (id : ℝ → ℝ) := fun _ ↦ rfl
  rw [dispersiveHamiltonianOp_def, dispersiveHamiltonianHomotopy_def,
    dispersiveHamiltonianOp_def, dispersiveHamiltonianHomotopy_def]
  exact hasModalEigenvalue_conj_neg_floquet_iff hγ hβ Q μ 1 z

/-- Floquet conjugation symmetry (`μ ↦ -μ`) for the linearized BBM operator `bbmOperator c Q μ`. -/
theorem hasModalEigenvalue_bbmOperator_conj_neg_floquet_iff
    (c : ℝ) (Q : C(AddCircle T, ℝ)) (μ : ℝ) (z : ℂ) :
    HasModalEigenvalue (bbmOperator c Q (-μ)) (starRingEnd ℂ z) ↔
      HasModalEigenvalue (bbmOperator c Q μ) z := by
  rw [bbmOperator_def, bbmHomotopy_def, bbmOperator_def, bbmHomotopy_def]
  exact hasModalEigenvalue_conj_neg_floquet_iff
    (fun ξ ↦ by ring) (fun ξ ↦ by simp [neg_div]) Q μ 1 z

end FloquetConjugationSymmetry

end Papers.arxiv_2410_19113
