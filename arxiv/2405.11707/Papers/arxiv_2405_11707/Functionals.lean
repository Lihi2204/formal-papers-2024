module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang-kun Shao, Nan-jing Huang, Donal
   O'Regan, "Blowup time and blowup rate for a pseudo-parabolic equation with singular
   potential", arXiv:2405.11707, https://arxiv.org/abs/2405.11707. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Analysis.Sobolev.Embedding
public import TauCeti.Analysis.Sobolev.Poincare.W1p0

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Functionals, Best Sobolev Constant, and Mountain Pass Level

This module sets up the variational framework on the homogeneous Sobolev space $H_0^1(\Omega)$
(`TauCeti.W1p0 volume Ω 2`) for a nonempty bounded open domain $\Omega \subset \mathbb{R}^n$
($n > 2$), singular potential exponent $s \in [0, 2]$, and subcritical nonlinearity exponent
$p \in (2, 2n/(n-2))$.

## Main declarations

* `Papers.«arxiv-2405.11707».H10`: the Sobolev space $H_0^1(\Omega) = W_0^{1,2}(\Omega)$.
* `Papers.«arxiv-2405.11707».gradNorm`, `Papers.«arxiv-2405.11707».lpNorm`,
  `Papers.«arxiv-2405.11707».weightedL2Integral`: the $L^2(\Omega)$ gradient norm, $L^p(\Omega)$
  norm, and singular-weight integral $\int_\Omega |x|^{-s}\varphi(x)^2\,dx$.
* `Papers.«arxiv-2405.11707».energyJ`, `Papers.«arxiv-2405.11707».nehariI`,
  `Papers.«arxiv-2405.11707».nehariManifold`: the energy functional $J$, Nehari functional $I$,
  and Nehari manifold $\mathcal{N}$.
* `Papers.«arxiv-2405.11707».sobolevConst`, `Papers.«arxiv-2405.11707».mountainPassLevel`: the
  best Sobolev embedding constant $C_* > 0$ and mountain pass level $d$.
* `Papers.«arxiv-2405.11707».mountainPassLevel_eq`: characterization
  $d = \frac{p-2}{2p} C_*^{-2p/(p-2)}$.

## Source correspondence

* `main.tex`: Section 2, Eqs. (2.1)–(2.3).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_11707

open MeasureTheory Set TopologicalSpace Filter
open scoped Distributions ENNReal NNReal InnerProductSpace Topology

section SpaceAndNorms

variable {n : ℕ}

/-- The ambient $n$-dimensional Euclidean space $\mathbb{R}^n$. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The Sobolev space $H_0^1(\Omega) = W_0^{1,2}(\Omega)$ on an open set
$\Omega \subset \mathbb{R}^n$. -/
abbrev H10 {n : ℕ} (Ω : Opens (Space n)) := TauCeti.W1p0 volume Ω 2

/-- Scoped normed-group instance on $H_0^1(\Omega)$ from `Submodule.normedAddCommGroup`. -/
scoped instance instNormedAddCommGroupH10 (Ω : Opens (Space n)) :
    NormedAddCommGroup (H10 Ω) := Submodule.normedAddCommGroup _

/-- Scoped normed-space instance on $H_0^1(\Omega)$ from `Submodule.normedSpace`. -/
scoped instance instNormedSpaceH10 (Ω : Opens (Space n)) :
    NormedSpace ℝ (H10 Ω) := Submodule.normedSpace _

/-- The $L^2(\Omega)$ norm $\|\nabla \varphi\|_2$ of the weak gradient of
$\varphi \in H_0^1(\Omega)$. -/
@[expose] def gradNorm {Ω : Opens (Space n)} (φ : H10 Ω) : ℝ :=
  ‖TauCeti.W1p.gradient (φ : TauCeti.W1p volume Ω 2)‖

/-- The $L^q(\Omega)$ norm $\|\varphi\|_q$ of $\varphi \in H_0^1(\Omega)$ for real $q \ge 1$. -/
@[expose] def lpNorm {Ω : Opens (Space n)} (q : ℝ) (φ : H10 Ω) : ℝ :=
  (eLpNorm (TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) : Space n → ℝ)
    (ENNReal.ofReal q) (volume.restrict Ω)).toReal

/-- The singular-weight $L^2$ integral $\int_\Omega \frac{\varphi(x)^2}{\|x\|^s}\,dx$. -/
@[expose] def weightedL2Integral {Ω : Opens (Space n)} (s : ℝ) (φ : H10 Ω) : ℝ :=
  ∫ x in Ω, (‖x‖ ^ s)⁻¹ * (TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x) ^ 2

@[simp]
theorem gradNorm_nonneg {Ω : Opens (Space n)} (φ : H10 Ω) : 0 ≤ gradNorm φ :=
  norm_nonneg _

@[simp]
theorem gradNorm_zero {Ω : Opens (Space n)} : gradNorm (0 : H10 Ω) = 0 := by
  rw [gradNorm, Submodule.coe_zero, ← TauCeti.W1p.gradientL_apply, map_zero, norm_zero]

@[simp]
theorem gradNorm_smul {Ω : Opens (Space n)} (c : ℝ) (φ : H10 Ω) :
    gradNorm (c • φ) = |c| * gradNorm φ := by
  have h : TauCeti.W1p.gradient ((c • φ : H10 Ω) : TauCeti.W1p volume Ω 2) =
      c • TauCeti.W1p.gradient (φ : TauCeti.W1p volume Ω 2) := by
    simp only [← TauCeti.W1p.gradientL_apply, Submodule.coe_smul, map_smul]
  rw [gradNorm, h, norm_smul, Real.norm_eq_abs, gradNorm]

@[simp]
theorem lpNorm_nonneg {Ω : Opens (Space n)} (q : ℝ) (φ : H10 Ω) : 0 ≤ lpNorm q φ :=
  ENNReal.toReal_nonneg

@[simp]
theorem lpNorm_zero {Ω : Opens (Space n)} (q : ℝ) : lpNorm q (0 : H10 Ω) = 0 := by
  rw [lpNorm, Submodule.coe_zero, ← TauCeti.W1p.valueL_apply, map_zero,
    eLpNorm_congr_ae (Lp.coeFn_zero _ _ _), eLpNorm_zero, ENNReal.toReal_zero]

@[simp]
theorem lpNorm_smul {Ω : Opens (Space n)} (q c : ℝ) (φ : H10 Ω) :
    lpNorm q (c • φ) = |c| * lpNorm q φ := by
  have h : (TauCeti.W1p.value ((c • φ : H10 Ω) : TauCeti.W1p volume Ω 2) : Space n → ℝ) =ᵐ[
      volume.restrict Ω] c • (TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) : Space n → ℝ) := by
    have hv : TauCeti.W1p.value ((c • φ : H10 Ω) : TauCeti.W1p volume Ω 2) =
        c • TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) := by
      simp only [← TauCeti.W1p.valueL_apply, Submodule.coe_smul, map_smul]
    rw [hv]
    exact Lp.coeFn_smul _ _
  rw [lpNorm, eLpNorm_congr_ae h, eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
    ENNReal.toReal_ofReal (abs_nonneg c), lpNorm]

@[simp]
theorem weightedL2Integral_nonneg {Ω : Opens (Space n)} (s : ℝ) (φ : H10 Ω) :
    0 ≤ weightedL2Integral s φ := by
  refine setIntegral_nonneg Ω.isOpen.measurableSet fun x _ ↦ ?_
  positivity

@[simp]
theorem weightedL2Integral_zero {Ω : Opens (Space n)} (s : ℝ) :
    weightedL2Integral s (0 : H10 Ω) = 0 := by
  rw [weightedL2Integral, Submodule.coe_zero, ← TauCeti.W1p.valueL_apply, map_zero]
  refine MeasureTheory.integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (Space n)))] with x hx
  rw [hx]
  simp

@[simp]
theorem weightedL2Integral_smul {Ω : Opens (Space n)} (s c : ℝ) (φ : H10 Ω) :
    weightedL2Integral s (c • φ) = c ^ 2 * weightedL2Integral s φ := by
  have hv : TauCeti.W1p.value ((c • φ : H10 Ω) : TauCeti.W1p volume Ω 2) =
      c • TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) := by
    simp only [← TauCeti.W1p.valueL_apply, Submodule.coe_smul, map_smul]
  rw [weightedL2Integral, weightedL2Integral, ← integral_const_mul]
  refine MeasureTheory.integral_congr_ae ?_
  have hae : (TauCeti.W1p.value ((c • φ : H10 Ω) : TauCeti.W1p volume Ω 2) : Space n → ℝ) =ᵐ[
      volume.restrict Ω] c • (TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) : Space n → ℝ) := by
    rw [hv]; exact Lp.coeFn_smul _ _
  exact hae.mono fun x hx ↦ by simp only [hx, Pi.smul_apply, smul_eq_mul]; ring

/-- On a bounded open domain in positive dimension, vanishing gradient forces a function in
$H_0^1(\Omega)$ to vanish. -/
theorem eq_zero_of_gradNorm_eq_zero (hn : 0 < n) {Ω : Opens (Space n)}
    (hΩ : Bornology.IsBounded (Ω : Set (Space n))) {φ : H10 Ω} (hφ : gradNorm φ = 0) :
    φ = 0 := by
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨R, hR⟩ := hΩ.subset_ball (0 : Space (m + 1))
    have hpoinc := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball hR φ.property
    rw [show ‖TauCeti.W1p.gradient (φ : TauCeti.W1p volume Ω 2)‖ = gradNorm φ from rfl,
      hφ, mul_zero] at hpoinc
    have hval0 : TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) = 0 :=
      norm_le_zero_iff.1 hpoinc
    have hzero : TauCeti.W1p.value ((0 : H10 Ω) : TauCeti.W1p volume Ω 2) = 0 := by
      simp only [← TauCeti.W1p.valueL_apply, Submodule.coe_zero, map_zero]
    exact Subtype.ext (TauCeti.W1p.ext_value (hval0.trans hzero.symm))

/-- The energy functional
$J(\varphi) = \frac{1}{2}\|\nabla\varphi\|_2^2 - \frac{1}{p}\|\varphi\|_p^p$
for $\varphi \in H_0^1(\Omega)$. -/
@[expose] def energyJ {Ω : Opens (Space n)} (p : ℝ) (φ : H10 Ω) : ℝ :=
  (1 / 2 : ℝ) * gradNorm φ ^ 2 - (1 / p) * lpNorm p φ ^ p

/-- The Nehari functional $I(\varphi) = \|\nabla\varphi\|_2^2 - \|\varphi\|_p^p$
for $\varphi \in H_0^1(\Omega)$. -/
@[expose] def nehariI {Ω : Opens (Space n)} (p : ℝ) (φ : H10 Ω) : ℝ :=
  gradNorm φ ^ 2 - lpNorm p φ ^ p

/-- The Nehari manifold
$\mathcal{N} = \{\varphi \in H_0^1(\Omega) \setminus \{0\} \mid I(\varphi) = 0\}$. -/
@[expose] def nehariManifold (Ω : Opens (Space n)) (p : ℝ) : Set (H10 Ω) :=
  {φ : H10 Ω | φ ≠ 0 ∧ nehariI p φ = 0}

@[simp]
theorem energyJ_zero {Ω : Opens (Space n)} {p : ℝ} (hp : 0 < p) :
    energyJ p (0 : H10 Ω) = 0 := by
  simp [energyJ, Real.zero_rpow hp.ne']

@[simp]
theorem nehariI_zero {Ω : Opens (Space n)} {p : ℝ} (hp : 0 < p) :
    nehariI p (0 : H10 Ω) = 0 := by
  simp [nehariI, Real.zero_rpow hp.ne']

theorem energyJ_smul {Ω : Opens (Space n)} {p c : ℝ} (hc : 0 ≤ c) (φ : H10 Ω) :
    energyJ p (c • φ) =
      (1 / 2 : ℝ) * c ^ 2 * gradNorm φ ^ 2 - (1 / p) * c ^ p * lpNorm p φ ^ p := by
  simp only [energyJ, gradNorm_smul, lpNorm_smul, abs_of_nonneg hc,
    Real.mul_rpow hc (lpNorm_nonneg p φ)]
  ring

theorem nehariI_smul {Ω : Opens (Space n)} {p c : ℝ} (hc : 0 ≤ c) (φ : H10 Ω) :
    nehariI p (c • φ) = c ^ 2 * gradNorm φ ^ 2 - c ^ p * lpNorm p φ ^ p := by
  simp only [nehariI, gradNorm_smul, lpNorm_smul, abs_of_nonneg hc,
    Real.mul_rpow hc (lpNorm_nonneg p φ)]
  ring

theorem energyJ_eq_of_mem_nehariManifold {Ω : Opens (Space n)} {p : ℝ} (hp : p ≠ 0)
    {φ : H10 Ω} (hφ : φ ∈ nehariManifold Ω p) :
    energyJ p φ = (p - 2) / (2 * p) * lpNorm p φ ^ p := by
  have hI : gradNorm φ ^ 2 = lpNorm p φ ^ p := sub_eq_zero.1 hφ.2
  rw [energyJ, hI]
  field_simp

/-- The best Sobolev constant $C_* = \inf \{C \ge 0 \mid \forall \varphi \in H_0^1(\Omega),
\|\varphi\|_p \le C \|\nabla\varphi\|_2\}$. -/
@[expose] def sobolevConst (Ω : Opens (Space n)) (p : ℝ) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ φ : H10 Ω, lpNorm p φ ≤ C * gradNorm φ}

/-- The mountain pass level $d = \inf_{\varphi \in \mathcal{N}} J(\varphi)$. -/
@[expose] def mountainPassLevel (Ω : Opens (Space n)) (p : ℝ) : ℝ :=
  sInf (energyJ p '' nehariManifold Ω p)

end SpaceAndNorms

section SobolevAndMountainPass

variable {n : ℕ} {Ω : Opens (Space n)} {p : ℝ}

private lemma exists_sobolev_upper_bound (hn : 2 < n)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    (hp_gt : 2 < p) (hp_lt : p < 2 * (n : ℝ) / ((n : ℝ) - 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : H10 Ω, lpNorm p φ ≤ C * gradNorm φ := by
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (2 : ℝ) < (n : ℝ) := Nat.cast_lt.2 hn
    linarith
  have hp0 : 0 < p := by linarith
  have hfin : Module.finrank ℝ (Space n) = n := finrank_euclideanSpace_fin
  have h2n : (2 : ℝ≥0∞) < (Module.finrank ℝ (Space n) : ℝ≥0∞) := by
    rw [hfin]
    exact_mod_cast hn
  let q : ℝ≥0 := ⟨p, hp0.le⟩
  have hq_eq : (q : ℝ) = p := rfl
  have hofReal : ENNReal.ofReal p = (q : ℝ≥0∞) := by
    rw [← hq_eq, ENNReal.ofReal_coe_nnreal]
  have hpq : ((2 : ℝ≥0∞).toReal)⁻¹ - (Module.finrank ℝ (Space n) : ℝ)⁻¹ ≤ (q : ℝ)⁻¹ := by
    rw [hfin, hq_eq, ENNReal.toReal_ofNat]
    have h1 : p * ((n : ℝ) - 2) ≤ 2 * (n : ℝ) := ((lt_div_iff₀ hn2).1 hp_lt).le
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    rw [inv_sub_inv two_ne_zero hn0.ne', ← one_div, div_le_div_iff₀ (by positivity) hp0]
    nlinarith
  let C₀ : ℝ :=
    (eLpNormLESNormFDerivOfLeConst ℝ volume (Ω : Set (Space n)) (2 : ℝ≥0∞).toNNReal q : ℝ)
  refine ⟨C₀, NNReal.coe_nonneg _, fun φ ↦ ?_⟩
  have hest := TauCeti.W1p.eLpNorm_value_le_mul_enorm_gradient_of_isBounded
    (mu := volume) (Omega := Ω) (p := 2) h2n hpq hΩ_bdd φ.property
  rw [lpNorm, gradNorm, hofReal]
  have hfin_rhs :
      (eLpNormLESNormFDerivOfLeConst ℝ volume (Ω : Set (Space n)) (2 : ℝ≥0∞).toNNReal q : ℝ≥0∞) *
        ‖TauCeti.W1p.gradient (φ : TauCeti.W1p volume Ω 2)‖ₑ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top eNorm_ne_top
  have hreal := ENNReal.toReal_mono hfin_rhs hest
  rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm] at hreal

private lemma exists_nonzero_test_h10 (hn : 2 < n)
    (hΩ_ne : (Ω : Set (Space n)).Nonempty)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    (hp_gt : 2 < p) (hp_lt : p < 2 * (n : ℝ) / ((n : ℝ) - 2)) :
    ∃ φ : H10 Ω, φ ≠ 0 ∧ 0 < gradNorm φ ∧ 0 < lpNorm p φ := by
  have hn0 : 0 < n := by omega
  obtain ⟨φ, hφ_val⟩ := TauCeti.W1p0.exists_value_ne_zero (mu := volume) (Omega := Ω) (p := 2) hΩ_ne
  have hφ_ne : φ ≠ 0 := by
    intro h0
    subst h0
    apply hφ_val
    rw [Submodule.coe_zero, ← TauCeti.W1p.valueL_apply, map_zero]
  have hgrad_pos : 0 < gradNorm φ :=
    lt_of_le_of_ne (gradNorm_nonneg φ) fun h0 ↦
      hφ_ne (eq_zero_of_gradNorm_eq_zero hn0 hΩ_bdd h0.symm)
  have hp0 : 0 < p := by linarith
  have hlp_pos : 0 < lpNorm p φ := by
    rw [lpNorm, ENNReal.toReal_pos_iff]
    refine ⟨pos_iff_ne_zero.2 fun h0 ↦ ?_, ?_⟩
    · have hae : (TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) : Space n → ℝ) =ᵐ[
          volume.restrict Ω] 0 :=
        (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.2 hp0).ne').1 h0
      apply hφ_val
      apply Lp.ext
      filter_upwards [hae, Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (Space n)))] with x hx hz
      rw [hx, hz]
    · have hfin : (2 : ℝ≥0∞) < (Module.finrank ℝ (Space n) : ℝ≥0∞) := by
        rw [finrank_euclideanSpace_fin]; exact_mod_cast hn
      let q : ℝ≥0 := ⟨p, hp0.le⟩
      have hq : ((2 : ℝ≥0∞).toReal)⁻¹ - (Module.finrank ℝ (Space n) : ℝ)⁻¹ ≤ (q : ℝ)⁻¹ := by
        have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
          have : (2 : ℝ) < (n : ℝ) := Nat.cast_lt.2 hn; linarith
        rw [finrank_euclideanSpace_fin, ENNReal.toReal_ofNat]
        have h1 : p * ((n : ℝ) - 2) ≤ 2 * (n : ℝ) := ((lt_div_iff₀ hn2).1 hp_lt).le
        have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
        have hq_eq : (q : ℝ) = p := rfl
        rw [inv_sub_inv two_ne_zero hn_pos.ne', hq_eq, ← one_div,
          div_le_div_iff₀ (by positivity) hp0]
        nlinarith
      have hest := TauCeti.W1p.eLpNorm_value_le_mul_enorm_gradient_of_isBounded
        (mu := volume) (Omega := Ω) (p := 2) hfin hq hΩ_bdd φ.property
      have hofReal : ENNReal.ofReal p = (q : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal]; rfl
      rw [hofReal]
      exact lt_of_le_of_lt hest (by finiteness)
  exact ⟨φ, hφ_ne, hgrad_pos, hlp_pos⟩

/-- The best Sobolev constant $C_*$ is strictly positive (Eq. (2.3)). -/
theorem sobolevConst_pos (hn : 2 < n)
    (hΩ_ne : (Ω : Set (Space n)).Nonempty)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    (hp_gt : 2 < p) (hp_lt : p < 2 * (n : ℝ) / ((n : ℝ) - 2)) :
    0 < sobolevConst Ω p := by
  obtain ⟨φ₀, _, hgrad₀, hlp₀⟩ := exists_nonzero_test_h10 hn hΩ_ne hΩ_bdd hp_gt hp_lt
  obtain ⟨C₀, hC₀_nonneg, hC₀⟩ := exists_sobolev_upper_bound hn hΩ_bdd hp_gt hp_lt
  have hne : {C : ℝ | 0 ≤ C ∧ ∀ φ : H10 Ω, lpNorm p φ ≤ C * gradNorm φ}.Nonempty :=
    ⟨C₀, hC₀_nonneg, hC₀⟩
  refine lt_of_lt_of_le (div_pos hlp₀ hgrad₀) (le_csInf hne fun C hC ↦ ?_)
  exact (div_le_iff₀ hgrad₀).2 (hC.2 φ₀)

/-- Every $\varphi \in H_0^1(\Omega)$ satisfies $\|\varphi\|_p \le C_* \|\nabla\varphi\|_2$
(Eq. (2.3)). -/
theorem lpNorm_le_sobolevConst_mul_gradNorm (hn : 2 < n)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    (hp_gt : 2 < p) (hp_lt : p < 2 * (n : ℝ) / ((n : ℝ) - 2))
    (φ : H10 Ω) :
    lpNorm p φ ≤ sobolevConst Ω p * gradNorm φ := by
  have hn0 : 0 < n := by omega
  rcases eq_or_lt_of_le (gradNorm_nonneg φ) with h0 | hpos
  · have hφ0 : φ = 0 := eq_zero_of_gradNorm_eq_zero hn0 hΩ_bdd h0.symm
    simp [hφ0]
  · obtain ⟨C₀, hC₀_nonneg, hC₀⟩ := exists_sobolev_upper_bound hn hΩ_bdd hp_gt hp_lt
    have hne : {C : ℝ | 0 ≤ C ∧ ∀ ψ : H10 Ω, lpNorm p ψ ≤ C * gradNorm ψ}.Nonempty :=
      ⟨C₀, hC₀_nonneg, hC₀⟩
    rw [← div_le_iff₀ hpos]
    exact le_csInf hne fun C hC ↦ (div_le_iff₀ hpos).2 (hC.2 φ)

/-- The mountain pass level $d = \inf_{\varphi \in \mathcal{N}} J(\varphi)$ satisfies
$d = \frac{p-2}{2p} C_*^{-2p/(p-2)}$ (Eq. (2.2)). -/
theorem mountainPassLevel_eq (hn : 2 < n)
    (hΩ_ne : (Ω : Set (Space n)).Nonempty)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    (hp_gt : 2 < p) (hp_lt : p < 2 * (n : ℝ) / ((n : ℝ) - 2)) :
    mountainPassLevel Ω p =
      (p - 2) / (2 * p) * sobolevConst Ω p ^ (-(2 * p / (p - 2))) := by
  have hn0 : 0 < n := by omega
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hC_pos : 0 < sobolevConst Ω p := sobolevConst_pos hn hΩ_ne hΩ_bdd hp_gt hp_lt
  let C_star := sobolevConst Ω p
  let target := (p - 2) / (2 * p) * C_star ^ (-(2 * p / (p - 2)))
  have hlower : ∀ φ ∈ nehariManifold Ω p, target ≤ energyJ p φ := by
    intro φ hφ
    have hI : gradNorm φ ^ 2 = lpNorm p φ ^ p := sub_eq_zero.1 hφ.2
    have hgrad_pos : 0 < gradNorm φ :=
      lt_of_le_of_ne (gradNorm_nonneg φ) fun h0 ↦
        hφ.1 (eq_zero_of_gradNorm_eq_zero hn0 hΩ_bdd h0.symm)
    have hlp_pos : 0 < lpNorm p φ := by
      by_contra hle
      have h0 : lpNorm p φ = 0 := le_antisymm (not_lt.1 hle) (lpNorm_nonneg p φ)
      rw [h0, Real.zero_rpow hp0.ne'] at hI
      exact hgrad_pos.ne' (sq_eq_zero_iff.1 hI)
    have hsob : lpNorm p φ ≤ C_star * gradNorm φ :=
      lpNorm_le_sobolevConst_mul_gradNorm hn hΩ_bdd hp_gt hp_lt φ
    have hsob_sq : lpNorm p φ ^ 2 ≤ C_star ^ 2 * lpNorm p φ ^ p := by
      calc lpNorm p φ ^ 2 ≤ (C_star * gradNorm φ) ^ 2 := by gcongr
        _ = C_star ^ 2 * gradNorm φ ^ 2 := by ring
        _ = C_star ^ 2 * lpNorm p φ ^ p := by rw [hI]
    have hpow_ge : C_star ^ (-2 : ℝ) ≤ lpNorm p φ ^ (p - 2) := by
      have h1 : lpNorm p φ ^ (2 : ℝ) ≤ C_star ^ (2 : ℝ) * lpNorm p φ ^ p := by
        simpa [Real.rpow_natCast] using hsob_sq
      have h2 : C_star ^ (-2 : ℝ) * lpNorm p φ ^ (2 : ℝ) ≤ lpNorm p φ ^ p := by
        rw [Real.rpow_neg hC_pos.le, inv_mul_le_iff₀ (by positivity)]
        exact h1
      have h3 : lpNorm p φ ^ p = lpNorm p φ ^ (p - 2) * lpNorm p φ ^ (2 : ℝ) := by
        rw [← Real.rpow_add hlp_pos]
        ring_nf
      rw [h3] at h2
      exact le_of_mul_le_mul_right h2 (Real.rpow_pos_of_pos hlp_pos 2)
    have hlp_p_ge : C_star ^ (-(2 * p / (p - 2))) ≤ lpNorm p φ ^ p := by
      have hexp : -(2 * p / (p - 2)) = (-2 : ℝ) * (p / (p - 2)) := by ring
      have hp_exp : lpNorm p φ ^ p = (lpNorm p φ ^ (p - 2)) ^ (p / (p - 2)) := by
        rw [← Real.rpow_mul hlp_pos.le]
        congr 1
        field_simp
      rw [hexp, Real.rpow_mul hC_pos.le, hp_exp]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hC_pos.le _) hpow_ge (by positivity)
    rw [energyJ_eq_of_mem_nehariManifold hp0.ne' hφ]
    exact mul_le_mul_of_nonneg_left hlp_p_ge (by positivity)
  have hne_nehari : (energyJ p '' nehariManifold Ω p).Nonempty := by
    obtain ⟨φ₀, hφ₀_ne, hgrad₀, hlp₀⟩ := exists_nonzero_test_h10 hn hΩ_ne hΩ_bdd hp_gt hp_lt
    let lam : ℝ := (gradNorm φ₀ ^ 2 / lpNorm p φ₀ ^ p) ^ ((p - 2)⁻¹)
    have hlam_pos : 0 < lam :=
      Real.rpow_pos_of_pos (div_pos (sq_pos_of_pos hgrad₀) (Real.rpow_pos_of_pos hlp₀ p)) _
    have hmem : lam • φ₀ ∈ nehariManifold Ω p := by
      refine ⟨smul_ne_zero hlam_pos.ne' hφ₀_ne, ?_⟩
      rw [nehariI_smul hlam_pos.le]
      have hlam_p : lam ^ p = lam ^ (2 : ℝ) * lam ^ (p - 2) := by
        rw [← Real.rpow_add hlam_pos]
        ring_nf
      have hlam_p2 : lam ^ (p - 2) = gradNorm φ₀ ^ 2 / lpNorm p φ₀ ^ p := by
        dsimp [lam]
        rw [← Real.rpow_mul (div_nonneg (sq_nonneg _) (Real.rpow_nonneg hlp₀.le _)),
          inv_mul_cancel₀ hp2.ne', Real.rpow_one]
      have hlam_sq : (lam : ℝ) ^ (2 : ℕ) = lam ^ (2 : ℝ) := (Real.rpow_natCast lam 2).symm
      rw [hlam_sq, hlam_p, hlam_p2]
      have hlp_ne : lpNorm p φ₀ ^ p ≠ 0 := (Real.rpow_pos_of_pos hlp₀ p).ne'
      field_simp [hlp_ne]
      ring
    exact ⟨energyJ p (lam • φ₀), mem_image_of_mem _ hmem⟩
  refine le_antisymm ?_ (le_csInf hne_nehari (by rintro _ ⟨φ, hφ, rfl⟩; exact hlower φ hφ))
  refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
  have hy_pos : 0 < y := lt_of_le_of_lt (by positivity) hy
  let C' : ℝ := ((2 * p / (p - 2)) * y) ^ (-((p - 2) / (2 * p)))
  have hC'_pos : 0 < C' := Real.rpow_pos_of_pos (by positivity) _
  have hC'_lt : C' < C_star := by
    have h1 : C_star ^ (-(2 * p / (p - 2))) < (2 * p / (p - 2)) * y := by
      have : (p - 2) / (2 * p) * C_star ^ (-(2 * p / (p - 2))) < y := hy
      calc C_star ^ (-(2 * p / (p - 2)))
          = (2 * p / (p - 2)) * ((p - 2) / (2 * p) * C_star ^ (-(2 * p / (p - 2)))) := by
              field_simp
        _ < (2 * p / (p - 2)) * y := mul_lt_mul_of_pos_left this (by positivity)
    calc C' = ((2 * p / (p - 2)) * y) ^ (-((p - 2) / (2 * p))) := rfl
      _ < (C_star ^ (-(2 * p / (p - 2)))) ^ (-((p - 2) / (2 * p))) :=
          Real.rpow_lt_rpow_of_neg (Real.rpow_pos_of_pos hC_pos _) h1
            (neg_lt_zero.2 (div_pos hp2 (by positivity)))
      _ = C_star := by
          rw [← Real.rpow_mul hC_pos.le]
          have : -(2 * p / (p - 2)) * -((p - 2) / (2 * p)) = 1 := by field_simp
          rw [this, Real.rpow_one]
  have hex_φ : ∃ φ : H10 Ω, C' * gradNorm φ < lpNorm p φ := by
    by_contra hall
    push Not at hall
    have hle : C_star ≤ C' := csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hC'_pos.le, hall⟩
    exact not_lt_of_ge hle hC'_lt
  obtain ⟨φ, hφ_big⟩ := hex_φ
  have hlp_pos : 0 < lpNorm p φ :=
    lt_of_le_of_lt (mul_nonneg hC'_pos.le (gradNorm_nonneg φ)) hφ_big
  have hφ_ne : φ ≠ 0 := fun h0 ↦ by simp [h0] at hlp_pos
  have hgrad_pos : 0 < gradNorm φ :=
    lt_of_le_of_ne (gradNorm_nonneg φ) fun h0 ↦
      hφ_ne (eq_zero_of_gradNorm_eq_zero hn0 hΩ_bdd h0.symm)
  let lam : ℝ := (gradNorm φ ^ 2 / lpNorm p φ ^ p) ^ ((p - 2)⁻¹)
  have hlam_pos : 0 < lam :=
    Real.rpow_pos_of_pos (div_pos (sq_pos_of_pos hgrad_pos) (Real.rpow_pos_of_pos hlp_pos p)) _
  have hmem : lam • φ ∈ nehariManifold Ω p := by
    refine ⟨smul_ne_zero hlam_pos.ne' hφ_ne, ?_⟩
    rw [nehariI_smul hlam_pos.le]
    have hlam_p : lam ^ p = lam ^ (2 : ℝ) * lam ^ (p - 2) := by
      rw [← Real.rpow_add hlam_pos]; ring_nf
    have hlam_p2 : lam ^ (p - 2) = gradNorm φ ^ 2 / lpNorm p φ ^ p := by
      dsimp [lam]
      rw [← Real.rpow_mul (div_nonneg (sq_nonneg _) (Real.rpow_nonneg hlp_pos.le _)),
        inv_mul_cancel₀ hp2.ne', Real.rpow_one]
    have hlam_sq : (lam : ℝ) ^ (2 : ℕ) = lam ^ (2 : ℝ) := (Real.rpow_natCast lam 2).symm
    rw [hlam_sq, hlam_p, hlam_p2]
    have hlp_ne : lpNorm p φ ^ p ≠ 0 := (Real.rpow_pos_of_pos hlp_pos p).ne'
    field_simp [hlp_ne]
    ring
  have hJ_lt : energyJ p (lam • φ) < y := by
    rw [energyJ_eq_of_mem_nehariManifold hp0.ne' hmem, lpNorm_smul, abs_of_nonneg hlam_pos.le,
      Real.mul_rpow hlam_pos.le hlp_pos.le]
    have hlam_p : lam ^ p = (gradNorm φ ^ 2 / lpNorm p φ ^ p) ^ (p / (p - 2)) := by
      dsimp [lam]
      rw [← Real.rpow_mul (div_nonneg (sq_nonneg _) (Real.rpow_nonneg hlp_pos.le _)),
        inv_mul_eq_div]
    rw [hlam_p]
    have hratio : gradNorm φ / lpNorm p φ < C'⁻¹ := by
      rw [div_lt_iff₀ hlp_pos, inv_mul_eq_div, lt_div_iff₀ hC'_pos, mul_comm]
      exact hφ_big
    have hcomb : (gradNorm φ ^ 2 / lpNorm p φ ^ p) ^ (p / (p - 2)) * lpNorm p φ ^ p =
        (gradNorm φ / lpNorm p φ) ^ (2 * p / (p - 2)) := by
      have hsplit : lpNorm p φ ^ p = (lpNorm p φ ^ (p - 2)) ^ (p / (p - 2)) := by
        rw [← Real.rpow_mul hlp_pos.le]
        congr 1
        field_simp
      conv_lhs =>
        arg 2
        rw [hsplit]
      rw [← Real.mul_rpow (div_nonneg (sq_nonneg _) (Real.rpow_nonneg hlp_pos.le _))
          (Real.rpow_nonneg hlp_pos.le _)]
      have hbase2 : gradNorm φ ^ 2 / lpNorm p φ ^ p * lpNorm p φ ^ (p - 2) =
          (gradNorm φ / lpNorm p φ) ^ 2 := by
        have hlp_p : lpNorm p φ ^ p = lpNorm p φ ^ (2 : ℝ) * lpNorm p φ ^ (p - 2) := by
          rw [← Real.rpow_add hlp_pos]; ring_nf
        have hlp2_ne : lpNorm p φ ^ (p - 2) ≠ 0 := (Real.rpow_pos_of_pos hlp_pos _).ne'
        rw [hlp_p, Real.rpow_two, div_pow]
        field_simp [hlp2_ne, hlp_pos.ne']
      rw [hbase2,
        show (gradNorm φ / lpNorm p φ) ^ (2 : ℕ) = (gradNorm φ / lpNorm p φ) ^ (2 : ℝ) from
          (Real.rpow_natCast _ 2).symm,
        ← Real.rpow_mul (div_nonneg (gradNorm_nonneg φ) hlp_pos.le)]
      ring_nf
    rw [hcomb]
    have hpow_lt : (gradNorm φ / lpNorm p φ) ^ (2 * p / (p - 2)) <
        (C'⁻¹) ^ (2 * p / (p - 2)) :=
      Real.rpow_lt_rpow (div_nonneg (gradNorm_nonneg φ) hlp_pos.le) hratio (by positivity)
    have hC'_pow : (C'⁻¹) ^ (2 * p / (p - 2)) = (2 * p / (p - 2)) * y := by
      dsimp [C']
      rw [← Real.rpow_neg (by positivity), neg_neg, ← Real.rpow_mul (by positivity)]
      have : (p - 2) / (2 * p) * (2 * p / (p - 2)) = 1 := by field_simp
      rw [this, Real.rpow_one]
    calc (p - 2) / (2 * p) * (gradNorm φ / lpNorm p φ) ^ (2 * p / (p - 2))
        < (p - 2) / (2 * p) * ((2 * p / (p - 2)) * y) := by
          rw [← hC'_pow]
          exact mul_lt_mul_of_pos_left hpow_lt (by positivity)
      _ = y := by field_simp
  exact (csInf_le ⟨target, by rintro _ ⟨φ, hφ, rfl⟩; exact hlower φ hφ⟩
    (mem_image_of_mem _ hmem)).trans hJ_lt.le

end SobolevAndMountainPass

end Papers.arxiv_2405_11707
