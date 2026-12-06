module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Fernández, María Medina, Angela
   Pistoia, "Blowing-up solutions to competitive critical systems in dimension 3",
   arXiv:2411.07951, https://arxiv.org/abs/2411.07951, DOI: https://doi.org/10.4171/rmi/1597.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07951.PremoselliVetois

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Exact Ansatz Constants, Radial Ball Integrals, and Self-Interaction Asymptotics

Defines the exact interaction constants `\mathtt{c}_1, \mathtt{c}_2, \tilde{\mathtt{c}}_1,
\tilde{\mathtt{c}}_2`, the reduced profile `g(t) = -\mathtt{c}_1 t + \mathtt{c}_2 t^{3/2}`, and
the critical scaling location `t_\star`, and proves the exact Euclidean bubble integrals, the
logarithmic polar ball expansion `\eqref{E.conclussionEEmain}`, and the sharp `O(δ_β²)`
multi-bubble self-interaction expansions required by Propositions `\ref{P.expansion2}` and
`\ref{P.reduction3}` for Fernández–Medina–Pistoia (*Blowing-up solutions to competitive critical
systems in dimension 3*, `arXiv:2411.07951`).

## Main declarations

* `Papers.arxiv_2411_07951.c1Const`, `c2Const`, `tildeC1Const`, `tildeC2Const`, `gProfile`,
  `tStar`:
  asymptotic coefficients, reduced profile `g`, and critical scaling root `t_\star`.
* `sphereVol_three`, `integral_U_pow_five_eq`, `five_mul_integral_U_pow_four_mul_Z0`,
  `integral_ball_one_add_norm_sq_neg_three_halves_eq`,
  `integral_ball_one_add_norm_sq_neg_three_halves`:
  exact 3D Beta/polar integrals and `\eqref{E.conclussionEEmain}`.
* `half_sum_offDiag_Utj_five_mul_Utj_sub_le`:
  sharp `O(δ_β²)` off-diagonal pairwise bubble interaction expansion.

## Source correspondence

* `FMP-2025-09-17.tex` (`arXiv:2411.07951`):
  * Proposition `\ref{P.expansion2}` & Remark `\ref{R.tstar}` (L1281–1352):
    `c1Const`, `c2Const`, `gProfile`, `tStar`, `half_sum_offDiag_Utj_five_mul_Utj_sub_le`.
  * Proposition `\ref{P.reduction3}` (L1650–1660):
    `tildeC1Const`, `tildeC2Const`.

## Formalization Notes

None in this module (see `CoupledAnsatzIntegrals.lean`, `ReductionM3.lean`, and `README.md`
(`## Formalization Notes`) for Proposition `\ref{P.reduction3}`).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module Real Set TopologicalSpace Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_07951

/-! ### 1. Exact Constants, Reduced Profile `g`, and Critical Point `t_\star` -/

/-- Coefficient `\mathtt{c}_1 = √6 π k ∑_{j=2}^k (1 - cos(2π(j - 1)/k))^{-1/2}` (L1288). -/
def c1Const (k : ℕ) : ℝ :=
  Real.sqrt 6 * Real.pi * (k : ℝ) *
    ∑ j ∈ Finset.Icc 2 k,
      (1 - Real.cos (2 * Real.pi * ((j : ℝ) - 1) / (k : ℝ))) ^ (-(1 / 2 : ℝ))

/-- Unfolding lemma for `c1Const`. -/
theorem c1Const_def (k : ℕ) :
    c1Const k =
      Real.sqrt 6 * Real.pi * (k : ℝ) *
        ∑ j ∈ Finset.Icc 2 k,
          (1 - Real.cos (2 * Real.pi * ((j : ℝ) - 1) / (k : ℝ))) ^ (-(1 / 2 : ℝ)) := by rfl

/-- Coefficient `\mathtt{c}_2 = √6 π k` (L1288). -/
def c2Const (k : ℕ) : ℝ :=
  Real.sqrt 6 * Real.pi * (k : ℝ)

/-- Unfolding lemma for `c2Const`. -/
theorem c2Const_def (k : ℕ) :
    c2Const k = Real.sqrt 6 * Real.pi * (k : ℝ) := by rfl

/-- Coefficient `\tilde{\mathtt{c}}_1 = √6 π k ∑_{j=2}^k (1 - cos(2π(j - 1)/k))^{-1/2}` (L1657). -/
def tildeC1Const (k : ℕ) : ℝ :=
  Real.sqrt 6 * Real.pi * (k : ℝ) *
    ∑ j ∈ Finset.Icc 2 k,
      (1 - Real.cos (2 * Real.pi * ((j : ℝ) - 1) / (k : ℝ))) ^ (-(1 / 2 : ℝ))

/-- Unfolding lemma for `tildeC1Const`. -/
theorem tildeC1Const_def (k : ℕ) :
    tildeC1Const k =
      Real.sqrt 6 * Real.pi * (k : ℝ) *
        ∑ j ∈ Finset.Icc 2 k,
          (1 - Real.cos (2 * Real.pi * ((j : ℝ) - 1) / (k : ℝ))) ^ (-(1 / 2 : ℝ)) := by rfl

/-- Equality `\tilde{\mathtt{c}}_1 = \mathtt{c}_1`. -/
theorem tildeC1Const_eq_c1Const (k : ℕ) : tildeC1Const k = c1Const k := by rfl

/-- Coefficient `\tilde{\mathtt{c}}_2 = \frac{3}{2} √6 π k` (L1657). -/
def tildeC2Const (k : ℕ) : ℝ :=
  (3 / 2 : ℝ) * Real.sqrt 6 * Real.pi * (k : ℝ)

/-- Unfolding lemma for `tildeC2Const`. -/
theorem tildeC2Const_def (k : ℕ) :
    tildeC2Const k = (3 / 2 : ℝ) * Real.sqrt 6 * Real.pi * (k : ℝ) := by rfl

/-- Relation `\tilde{\mathtt{c}}_2 = \frac{3}{2} \mathtt{c}_2`. -/
theorem tildeC2Const_eq (k : ℕ) : tildeC2Const k = (3 / 2 : ℝ) * c2Const k := by
  rw [tildeC2Const_def, c2Const_def]; ring

/-- Reduced energy profile `g(t) = -\mathtt{c}_1 t + \mathtt{c}_2 t^{3/2}` (Remark `\ref{R.tstar}`,
L1344). -/
def gProfile (k : ℕ) (t : ℝ) : ℝ :=
  -c1Const k * t + c2Const k * t ^ (3 / 2 : ℝ)

/-- Unfolding lemma for `gProfile`. -/
theorem gProfile_def (k : ℕ) (t : ℝ) :
    gProfile k t = -c1Const k * t + c2Const k * t ^ (3 / 2 : ℝ) := by rfl

/-- Critical scaling root `t_\star = (2 \mathtt{c}_1 / (3 \mathtt{c}_2))²` (`\eqref{E.tstar}`,
L1348). -/
def tStar (k : ℕ) : ℝ :=
  (2 * c1Const k / (3 * c2Const k)) ^ 2

/-- Unfolding lemma for `tStar`. -/
theorem tStar_def (k : ℕ) :
    tStar k = (2 * c1Const k / (3 * c2Const k)) ^ 2 := by rfl

/-- Equivalence `c1Const k = √6 π k ∑_{j ∈ univ.erase 0} (1 - cos(2πj/k))^{-1/2}`. -/
theorem c1Const_eq_sum_erase_zero (k : ℕ) [NeZero k] :
    c1Const k =
      Real.sqrt 6 * Real.pi * (k : ℝ) *
        ∑ j ∈ Finset.univ.erase (0 : Fin k),
          (1 - Real.cos (2 * Real.pi * (j : ℕ) / (k : ℝ))) ^ (-(1 / 2 : ℝ)) := by
  rw [c1Const_def]
  congr 1
  symm
  refine Finset.sum_bij (fun (j : Fin k) _ ↦ (j : ℕ) + 1) ?_ ?_ ?_ ?_
  · intro j hj
    have hj0 : (j : ℕ) ≠ 0 := fun h ↦
      (Finset.mem_erase.mp hj).1 (Fin.ext (by simpa using h))
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j₁ _ j₂ _ h
    exact Fin.ext (by omega)
  · intro m hm
    obtain ⟨hm2, hmk⟩ := Finset.mem_Icc.mp hm
    refine ⟨⟨m - 1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, by dsimp; omega⟩
    intro h0
    have := congrArg Fin.val h0
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod] at this
    omega
  · intro j _; push_cast; ring_nf

private lemma one_sub_cos_pos_of_Ioo {θ : ℝ} (h0 : 0 < θ) (h2pi : θ < 2 * Real.pi) :
    0 < 1 - Real.cos θ := by
  suffices Real.cos θ < 1 by linarith
  rcases le_or_gt θ Real.pi with hle | hgt
  · rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h0.le, hle⟩ h0
  · have hsub : 2 * Real.pi - θ ∈ Ioo 0 Real.pi := ⟨by linarith, by linarith⟩
    have hcos_eq : Real.cos θ = Real.cos (2 * Real.pi - θ) := by
      rw [← Real.cos_neg (2 * Real.pi - θ), neg_sub]
      simpa only [sub_eq_add_neg] using (Real.cos_sub_two_pi θ).symm
    rw [hcos_eq, ← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hsub.1.le, hsub.2.le⟩ hsub.1

/-- Strict positivity `0 < c1Const k` for `2 ≤ k`. -/
theorem c1Const_pos {k : ℕ} (hk : 2 ≤ k) : 0 < c1Const k := by
  rw [c1Const_def]
  have hk_pos : (0 : ℝ) < k := by positivity
  have hne : (Finset.Icc 2 k).Nonempty := ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩
  refine mul_pos (by positivity) (Finset.sum_pos (fun j hj ↦ ?_) hne)
  obtain ⟨hj2, hjk⟩ := Finset.mem_Icc.mp hj
  have hj1_pos : (0 : ℝ) < (j : ℝ) - 1 := by
    have : (2 : ℝ) ≤ j := by exact_mod_cast hj2
    linarith
  have hj1_lt : (j : ℝ) - 1 < k := by
    have : (j : ℝ) ≤ k := by exact_mod_cast hjk
    linarith
  have hθ0 : 0 < 2 * Real.pi * ((j : ℝ) - 1) / (k : ℝ) := by positivity
  have hθ2 : 2 * Real.pi * ((j : ℝ) - 1) / (k : ℝ) < 2 * Real.pi := by
    rw [div_lt_iff₀ hk_pos]; nlinarith [Real.pi_pos]
  exact Real.rpow_pos_of_pos (one_sub_cos_pos_of_Ioo hθ0 hθ2) _

/-- Strict positivity `0 < c2Const k` for `2 ≤ k`. -/
theorem c2Const_pos {k : ℕ} (hk : 2 ≤ k) : 0 < c2Const k := by
  rw [c2Const_def]; positivity

/-- Strict positivity `0 < tildeC1Const k` for `2 ≤ k`. -/
theorem tildeC1Const_pos {k : ℕ} (hk : 2 ≤ k) : 0 < tildeC1Const k := by
  rw [tildeC1Const_eq_c1Const]; exact c1Const_pos hk

/-- Strict positivity `0 < tildeC2Const k` for `2 ≤ k`. -/
theorem tildeC2Const_pos {k : ℕ} (hk : 2 ≤ k) : 0 < tildeC2Const k := by
  rw [tildeC2Const_eq]; exact mul_pos (by norm_num) (c2Const_pos hk)

/-- Strict positivity `0 < tStar k` for `2 ≤ k`. -/
theorem tStar_pos {k : ℕ} (hk : 2 ≤ k) : 0 < tStar k := by
  rw [tStar_def]; exact sq_pos_of_pos (div_pos (mul_pos two_pos (c1Const_pos hk))
    (mul_pos (by norm_num) (c2Const_pos hk)))

/-- Exact square root `√(tStar k) = 2 * c1Const k / (3 * c2Const k)` for `2 ≤ k`. -/
theorem sqrt_tStar {k : ℕ} (hk : 2 ≤ k) :
    Real.sqrt (tStar k) = 2 * c1Const k / (3 * c2Const k) := by
  have hc1 := c1Const_pos hk; have hc2 := c2Const_pos hk
  rw [tStar_def, Real.sqrt_sq (by positivity)]

/-- Equality `tStar k = (tildeC1Const k / tildeC2Const k) ^ 2` for `2 ≤ k`. -/
theorem tStar_eq_sq_tilde_div {k : ℕ} (hk : 2 ≤ k) :
    tStar k = (tildeC1Const k / tildeC2Const k) ^ 2 := by
  have hc2 := (c2Const_pos hk).ne'
  rw [tStar_def, tildeC1Const_eq_c1Const, tildeC2Const_eq]
  congr 1; field_simp [hc2]

/-! ### 2. Exact Euclidean Integrals and Polar Ball Asymptotic -/

/-- Exact surface area `sphereVol 3 = 4 * π`. -/
theorem sphereVol_three : sphereVol 3 = 4 * Real.pi := by
  rw [sphereVol_def, Measure.real_def, TauCeti.toSphere_volume_apply_univ,
    finrank_euclideanSpace_fin, ENNReal.toReal_ofReal (by positivity)]
  have hpow : Real.pi ^ (1 / 2 + 1 : ℝ) = Real.pi * Real.sqrt Real.pi := by
    rw [add_comm, Real.rpow_add Real.pi_pos, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [show ((3 : ℕ) : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq, hpow]
  field_simp [Real.sqrt_pos.mpr Real.pi_pos]; ring

private lemma roundSphereVolume_two_ai : TauCeti.roundSphereVolume 2 = 4 * Real.pi := by
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma 2]
  have hpow : Real.pi ^ (1 / 2 + 1 : ℝ) = Real.pi * Real.sqrt Real.pi := by
    rw [add_comm, Real.rpow_add Real.pi_pos, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [show (((2 : ℕ) : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq, hpow]
  field_simp [Real.sqrt_pos.mpr Real.pi_pos]; ring

private lemma integral_one_add_norm_sq_neg_ai {τ : ℝ} (hτ : 3 / 2 < τ) :
    ∫ x : EuclideanSpace ℝ (Fin 3), (1 + ‖x‖ ^ 2) ^ (-τ) =
      2 * Real.pi * ProbabilityTheory.beta (3 / 2) (τ - 3 / 2) := by
  have h := TauCeti.integral_norm_rpow_mul_one_add_rpow_neg (n := 3) (θ := 0) (q := 2) (τ := τ)
    (by omega) two_pos (by norm_num) (by norm_num; linarith)
  simp only [Real.rpow_zero, one_mul, Real.rpow_two] at h
  rw [h, show ((3 : ℕ) : ℝ) + 0 = 3 by norm_num, roundSphereVolume_two_ai]; ring

/-- Integrability of `(1 + ‖x‖²)^{-τ}` on `ℝ³` for `3 / 2 < τ`. -/
theorem integrable_one_add_norm_sq_neg_ai {τ : ℝ} (hτ : 3 / 2 < τ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ (1 + ‖x‖ ^ 2) ^ (-τ)) := by
  have h := TauCeti.integrable_norm_rpow_mul_one_add_rpow_neg (n := 3) (θ := 0) (q := 2) (τ := τ)
    (by omega) two_pos (by norm_num) (by norm_num; linarith)
  simpa only [Real.rpow_zero, one_mul, Real.rpow_two] using h

/-- Exact value `∫_{ℝ³} U(y)⁵ dy = 4 * 3^{1/4} * π`. -/
theorem integral_U_pow_five_eq :
    ∫ y : EuclideanSpace ℝ (Fin 3), U y ^ 5 = 4 * (3 : ℝ) ^ (1 / 4 : ℝ) * Real.pi := by
  have hpt : ∀ y : EuclideanSpace ℝ (Fin 3),
      U y ^ 5 = (3 : ℝ) ^ (5 / 4 : ℝ) * (1 + ‖y‖ ^ 2) ^ (-(5 / 2 : ℝ)) := fun y ↦ by
    rw [U_def, mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ (1 / 4 : ℝ)) 5,
      ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast ((1 + ‖y‖ ^ 2) ^ (-(1 / 2 : ℝ))) 5,
      ← Real.rpow_mul (by positivity)]; norm_num
  have h3 : (3 : ℝ) ^ (5 / 4 : ℝ) = 3 * (3 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
  have hb : ProbabilityTheory.beta (3 / 2) ((5 / 2 : ℝ) - 3 / 2) = 2 / 3 := by
    rw [show (5 / 2 : ℝ) - 3 / 2 = 1 by norm_num,
      ProbabilityTheory.beta_one_right (by norm_num)]; norm_num
  simp_rw [hpt]
  rw [integral_const_mul, integral_one_add_norm_sq_neg_ai (by norm_num), hb, h3]
  ring

/-- Exact value `5 * ∫_{ℝ³} U(y)⁴ Z^{(0)}(y) dy = 2 * 3^{1/4} * π`. -/
theorem five_mul_integral_U_pow_four_mul_Z0 :
    5 * ∫ y : EuclideanSpace ℝ (Fin 3), U y ^ 4 * Z0 y =
      2 * (3 : ℝ) ^ (1 / 4 : ℝ) * Real.pi := by
  rw [← integral_const_mul]
  have hpt : ∀ y : EuclideanSpace ℝ (Fin 3),
      5 * (U y ^ 4 * Z0 y) = (15 * (3 : ℝ) ^ (1 / 4 : ℝ) / 2) *
        ((1 + ‖y‖ ^ 2) ^ (-(5 / 2 : ℝ)) - 2 * (1 + ‖y‖ ^ 2) ^ (-(7 / 2 : ℝ))) := fun y ↦ by
    have hb : 0 < 1 + ‖y‖ ^ 2 := by positivity
    have h34 : ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 3 := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num)]; norm_num
    have hp4 : ((1 + ‖y‖ ^ 2) ^ (-(1 / 2 : ℝ))) ^ 4 = ((1 + ‖y‖ ^ 2) ^ 2)⁻¹ := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hb.le,
        show -(1 / 2 : ℝ) * (4 : ℕ) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hb.le, Real.rpow_natCast]
    have hp52 : (1 + ‖y‖ ^ 2) ^ (-(5 / 2 : ℝ)) =
        ((1 + ‖y‖ ^ 2) * (1 + ‖y‖ ^ 2) ^ (3 / 2 : ℝ))⁻¹ := by
      rw [Real.rpow_neg hb.le, show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num,
        Real.rpow_add hb, Real.rpow_one]
    have hp72 : (1 + ‖y‖ ^ 2) ^ (-(7 / 2 : ℝ)) =
        ((1 + ‖y‖ ^ 2) ^ 2 * (1 + ‖y‖ ^ 2) ^ (3 / 2 : ℝ))⁻¹ := by
      rw [Real.rpow_neg hb.le, show (7 / 2 : ℝ) = ((2 : ℕ) : ℝ) + 3 / 2 by norm_num,
        Real.rpow_add hb, Real.rpow_natCast]
    have hd32 : (1 + ‖y‖ ^ 2) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
    rw [U_def, Z0_def, mul_pow, h34, hp4, hp52, hp72]
    field_simp [hb.ne', hd32]; ring
  simp_rw [hpt, integral_const_mul]
  have hi5 := integrable_one_add_norm_sq_neg_ai (τ := 5 / 2) (by norm_num)
  have hi7 := integrable_one_add_norm_sq_neg_ai (τ := 7 / 2) (by norm_num)
  have hb5 : ProbabilityTheory.beta (3 / 2) ((5 / 2 : ℝ) - 3 / 2) = 2 / 3 := by
    rw [show (5 / 2 : ℝ) - 3 / 2 = 1 by norm_num,
      ProbabilityTheory.beta_one_right (by norm_num)]; norm_num
  have hb7 : ProbabilityTheory.beta (3 / 2) ((7 / 2 : ℝ) - 3 / 2) = 4 / 15 := by
    rw [show (7 / 2 : ℝ) - 3 / 2 = 1 + 1 by norm_num, ProbabilityTheory.beta_comm,
      ProbabilityTheory.beta_add_one_left (by norm_num) (by norm_num), ProbabilityTheory.beta_comm,
      ProbabilityTheory.beta_one_right (by norm_num)]; norm_num
  rw [integral_sub hi5 (hi7.const_mul 2), integral_const_mul,
    integral_one_add_norm_sq_neg_ai (by norm_num),
    integral_one_add_norm_sq_neg_ai (by norm_num), hb5, hb7]
  ring

private lemma hasDerivAt_polarAntideriv (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.log (x + Real.sqrt (1 + x ^ 2)) - x / Real.sqrt (1 + x ^ 2))
      (r ^ 2 * (1 + r ^ 2) ^ (-(3 / 2 : ℝ))) r := by
  let s := Real.sqrt (1 + r ^ 2)
  have h1r2 : 0 < 1 + r ^ 2 := by positivity
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1r2
  have hs_sq : s ^ 2 = 1 + r ^ 2 := Real.sq_sqrt h1r2.le
  have hrs_pos : 0 < r + s := by
    have habs : |r| < s := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg r) (by linarith)
    linarith [neg_abs_le r]
  have hd_quad : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * r) r := by
    have h0 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (0 + 2 * r ^ (2 - 1)) r :=
      (hasDerivAt_const r (1 : ℝ)).add (hasDerivAt_pow 2 r)
    exact h0.congr_deriv (by ring)
  have hd_sqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2)) (r / s) r := by
    have h0 := (Real.hasDerivAt_sqrt h1r2.ne').comp r hd_quad
    exact h0.congr_deriv (by change 1 / (2 * s) * (2 * r) = r / s; field_simp [hs_pos.ne'])
  have hd_log : HasDerivAt (fun x : ℝ ↦ Real.log (x + Real.sqrt (1 + x ^ 2))) (1 / s) r := by
    have h_sum : HasDerivAt (fun x : ℝ ↦ x + Real.sqrt (1 + x ^ 2)) (1 + r / s) r :=
      (hasDerivAt_id' r).add hd_sqrt
    have h0 := h_sum.log hrs_pos.ne'
    refine h0.congr_deriv ?_
    change (1 + r / s) / (r + s) = 1 / s
    field_simp [hs_pos.ne', hrs_pos.ne']; ring
  have hd_rat : HasDerivAt (fun x : ℝ ↦ x / Real.sqrt (1 + x ^ 2)) (1 / s ^ 3) r := by
    have h0 : HasDerivAt (fun x : ℝ ↦ x / Real.sqrt (1 + x ^ 2))
        ((1 * s - r * (r / s)) / s ^ 2) r := (hasDerivAt_id' r).div hd_sqrt hs_pos.ne'
    exact h0.congr_deriv (by field_simp [hs_pos.ne']; linarith [hs_sq])
  have hs3 : s ^ 3 = (1 + r ^ 2) ^ (3 / 2 : ℝ) := by
    dsimp only [s]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul h1r2.le]; norm_num
  refine (hd_log.sub hd_rat).congr_deriv ?_
  rw [Real.rpow_neg h1r2.le, ← hs3]
  field_simp [hs_pos.ne']
  linear_combination hs_sq

/-- Exact polar ball integral for `0 ≤ R`:
`∫_{B(0, R)} (1 + ‖y‖²)^{-3/2} dy = 4π (log(R + √(1 + R²)) - R / √(1 + R²))`. -/
theorem integral_ball_one_add_norm_sq_neg_three_halves_eq {R : ℝ} (hR : 0 ≤ R) :
    ∫ y in ball (0 : EuclideanSpace ℝ (Fin 3)) R, (1 + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ)) =
      4 * Real.pi * (Real.log (R + Real.sqrt (1 + R ^ 2)) - R / Real.sqrt (1 + R ^ 2)) := by
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · simp
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin 3) ↦ (1 + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ))) :=
    (continuous_const.add (continuous_norm.pow 2)).rpow_const fun y ↦
      Or.inl (by positivity : (0 : ℝ) < 1 + ‖y‖ ^ 2).ne'
  have hint_on : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 3) ↦ (1 + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ)))
      (ball 0 R) volume := by
    refine (integrableOn_const (C := 1) (hs := measure_ball_lt_top.ne)).mono'
      hcont.aestronglyMeasurable.restrict (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖y‖]) (by norm_num)
  have hnn : ∀ y : EuclideanSpace ℝ (Fin 3), 0 ≤ (1 + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ)) :=
    fun _ ↦ by positivity
  let g : ℝ → ℝ≥0∞ :=
    (Iio R).indicator fun r ↦ ENNReal.ofReal ((1 + r ^ 2) ^ (-(3 / 2 : ℝ)))
  have hg_meas : Measurable g :=
    (((continuous_const.add (continuous_id.pow 2)).rpow_const fun r ↦
      Or.inl (by positivity : (0 : ℝ) < 1 + r ^ 2).ne').measurable.ennreal_ofReal).indicator
        measurableSet_Iio
  have h_ind : (∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin 3)) R,
      ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ)))) =
      ∫⁻ y : EuclideanSpace ℝ (Fin 3), g ‖y - 0‖ := by
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun y ↦ ?_
    simp only [g, sub_zero, Metric.mem_ball, dist_zero_right, mem_Iio, indicator]
  have h_rad : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * g r =
      ∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ 2 * (1 + r ^ 2) ^ (-(3 / 2 : ℝ))) := by
    have h_eq_fn : ∀ r ∈ Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * g r =
        (Ioo (0 : ℝ) R).indicator
          (fun r ↦ ENNReal.ofReal (r ^ 2 * (1 + r ^ 2) ^ (-(3 / 2 : ℝ)))) r := fun r hr ↦ by
      have hr0 : 0 < r := hr
      dsimp only [g]
      by_cases hrR : r < R
      · rw [indicator_of_mem (s := Iio R) hrR, indicator_of_mem (s := Ioo 0 R) ⟨hr0, hrR⟩,
          ENNReal.ofReal_mul (sq_nonneg r)]
      · rw [indicator_of_notMem (s := Iio R) hrR, mul_zero,
          indicator_of_notMem (s := Ioo 0 R) (fun h ↦ hrR h.2)]
    rw [setLIntegral_congr_fun measurableSet_Ioi h_eq_fn,
      setLIntegral_indicator measurableSet_Ioo,
      show Ioo (0 : ℝ) R ∩ Ioi 0 = Ioo 0 R from inter_eq_left.mpr Ioo_subset_Ioi_self]
  have h_1d_cont : Continuous (fun r : ℝ ↦ r ^ 2 * (1 + r ^ 2) ^ (-(3 / 2 : ℝ))) :=
    (continuous_id.pow 2).mul ((continuous_const.add (continuous_id.pow 2)).rpow_const
      fun r ↦ Or.inl (by positivity : (0 : ℝ) < 1 + r ^ 2).ne')
  have h_1d_int : IntegrableOn (fun r : ℝ ↦ r ^ 2 * (1 + r ^ 2) ^ (-(3 / 2 : ℝ))) (Ioo 0 R) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp
      (h_1d_cont.intervalIntegrable 0 R)).mono_set Ioo_subset_Ioc_self
  have h_ftc : ∫ r in Ioo (0 : ℝ) R, r ^ 2 * (1 + r ^ 2) ^ (-(3 / 2 : ℝ)) =
      Real.log (R + Real.sqrt (1 + R ^ 2)) - R / Real.sqrt (1 + R ^ 2) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ hasDerivAt_polarAntideriv r) (h_1d_cont.intervalIntegrable 0 R)
    simpa only [zero_add, add_zero, zero_pow two_ne_zero, Real.sqrt_one, Real.log_one, zero_div,
      sub_zero] using h
  have hF_nn : 0 ≤ Real.log (R + Real.sqrt (1 + R ^ 2)) - R / Real.sqrt (1 + R ^ 2) := by
    rw [← h_ftc]
    exact setIntegral_nonneg measurableSet_Ioo fun r _ ↦ by positivity
  have h_lin := lintegral_radial_fin_ofReal 3 (by omega) 0 g hg_meas
  rw [show (3 - 1 : ℕ) = 2 from rfl, sphereVol_three, h_rad,
    ← ofReal_integral_eq_lintegral_ofReal h_1d_int (ae_of_all _ fun r ↦ by positivity),
    h_ftc, ← ENNReal.ofReal_mul (by positivity)] at h_lin
  have h_lhs := ofReal_integral_eq_lintegral_ofReal hint_on (ae_of_all _ hnn)
  rw [h_ind, h_lin] at h_lhs
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn)
    (mul_nonneg (by positivity) hF_nn)).mp h_lhs

/-- Logarithmic expansion `\eqref{E.conclussionEEmain}` for `1 ≤ R`:
`|∫_{B(0, R)} (1 + ‖y‖²)^{-3/2} dy - 4π (log(2R) - 1)| ≤ 3π / R²`. -/
theorem integral_ball_one_add_norm_sq_neg_three_halves {R : ℝ} (hR : 1 ≤ R) :
    |(∫ y in ball (0 : EuclideanSpace ℝ (Fin 3)) R, (1 + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ))) -
        4 * Real.pi * (Real.log (2 * R) - 1)| ≤
      3 * Real.pi / R ^ 2 := by
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  rw [integral_ball_one_add_norm_sq_neg_three_halves_eq hR_pos.le]
  let s := Real.sqrt (1 + R ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_gt : R < s := by
    dsimp only [s]; conv_lhs => rw [← Real.sqrt_sq hR_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg R) (by linarith)
  have hs_sq : s ^ 2 = 1 + R ^ 2 := Real.sq_sqrt (by positivity)
  have hs_diff : s - R = 1 / (s + R) := by
    field_simp [(by positivity : 0 < s + R).ne']; linear_combination hs_sq
  have hs_diff_le : s - R ≤ 1 / (2 * R) := by
    rw [hs_diff]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have h_rat_nn : 0 ≤ (s - R) / s := div_nonneg (by linarith) hs_pos.le
  have h_rat_le : (s - R) / s ≤ 1 / (2 * R ^ 2) := by
    calc (s - R) / s ≤ (1 / (2 * R)) / R :=
          div_le_div₀ (by positivity) hs_diff_le hR_pos hs_gt.le
      _ = 1 / (2 * R ^ 2) := by field_simp [hR_pos.ne']
  have h_quot : (R + s) / (2 * R) = 1 + (s - R) / (2 * R) := by field_simp [hR_pos.ne']; ring
  have h_log_eq : Real.log (R + s) - Real.log (2 * R) = Real.log ((R + s) / (2 * R)) :=
    (Real.log_div (by positivity) (by positivity)).symm
  have h_log_nn : 0 ≤ Real.log ((R + s) / (2 * R)) :=
    Real.log_nonneg
      (by rw [h_quot]; linarith [div_pos (sub_pos.mpr hs_gt) (by positivity : 0 < 2 * R)])
  have h_log_le : Real.log ((R + s) / (2 * R)) ≤ 1 / (4 * R ^ 2) := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < (R + s) / (2 * R) by positivity)
    calc Real.log ((R + s) / (2 * R))
        ≤ (R + s) / (2 * R) - 1 := h1
      _ = (s - R) / (2 * R) := by rw [h_quot]; ring
      _ ≤ (1 / (2 * R)) / (2 * R) := div_le_div_of_nonneg_right hs_diff_le (by positivity)
      _ = 1 / (4 * R ^ 2) := by field_simp [hR_pos.ne']; ring
  have h_rew : 4 * Real.pi * (Real.log (R + s) - R / s) - 4 * Real.pi * (Real.log (2 * R) - 1) =
      4 * Real.pi * (Real.log ((R + s) / (2 * R)) + (s - R) / s) := by
    have h1 : 1 - R / s = (s - R) / s := by field_simp [hs_pos.ne']
    rw [← mul_sub, show Real.log (R + s) - R / s - (Real.log (2 * R) - 1) =
      (Real.log (R + s) - Real.log (2 * R)) + (1 - R / s) by ring, h_log_eq, h1]
  dsimp only [s] at h_rew h_log_nn h_log_le h_rat_nn h_rat_le
  rw [h_rew, abs_of_nonneg (mul_nonneg (by positivity) (add_nonneg h_log_nn h_rat_nn))]
  calc 4 * Real.pi * (Real.log ((R + Real.sqrt (1 + R ^ 2)) / (2 * R)) +
          (Real.sqrt (1 + R ^ 2) - R) / Real.sqrt (1 + R ^ 2))
      ≤ 4 * Real.pi * (1 / (4 * R ^ 2) + 1 / (2 * R ^ 2)) := by gcongr
    _ = 3 * Real.pi / R ^ 2 := by ring

/-! ### 3. Rescaled Pairwise Bubble Integrals and `O(δ_β²)` Self-Interactions -/

private lemma inv_sqrt_eps_add_norm_sub_le {ε r₀ : ℝ} (hε : 0 < ε) (hr₀ : 0 < r₀) (hεr : ε ≤ r₀)
    {v y : EuclideanSpace ℝ (Fin 3)} (hv : 2 * r₀ ≤ ‖v‖)
    (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (r₀ / ε)) :
    |(ε ^ 2 + ‖v + ε • y‖ ^ 2) ^ (-(1 / 2 : ℝ)) - ‖v‖⁻¹| ≤
      (2 * ε / r₀ ^ 2) * (1 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ) := by
  have hy_lt : ‖y‖ < r₀ / ε := by simpa only [Metric.mem_ball, dist_zero_right] using hy
  have hεy : ε * ‖y‖ < r₀ := (lt_div_iff₀' hε).mp hy_lt
  have hv_pos : 0 < ‖v‖ := by linarith
  have hvy_ge : r₀ ≤ ‖v + ε • y‖ := by
    have htr : ‖v‖ ≤ ‖v + ε • y‖ + ‖ε • y‖ := by
      simpa only [add_sub_cancel_right] using norm_add_le (v + ε • y) (-(ε • y)) |>
        fun h ↦ by simpa only [norm_neg, add_neg_cancel_right] using h
    rw [norm_smul, Real.norm_of_nonneg hε.le] at htr; linarith
  let A := Real.sqrt (ε ^ 2 + ‖v + ε • y‖ ^ 2)
  have hA_ge : r₀ ≤ A := by
    dsimp only [A]; rw [← Real.sqrt_sq hr₀.le]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])
  have hA_pos : 0 < A := hr₀.trans_le hA_ge
  have hA_inv : (ε ^ 2 + ‖v + ε • y‖ ^ 2) ^ (-(1 / 2 : ℝ)) = A⁻¹ := by
    dsimp only [A]; rw [Real.sqrt_eq_rpow, Real.rpow_neg (by positivity)]
  have hA_sq : A ^ 2 = ε ^ 2 + ‖v + ε • y‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hdiff_sq : |‖v‖ ^ 2 - A ^ 2| ≤ ε * ‖v‖ * (1 + 3 * ‖y‖) := by
    rw [hA_sq, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hε.le, real_inner_smul_right,
      show ‖v‖ ^ 2 - (ε ^ 2 + (‖v‖ ^ 2 + 2 * (ε * ⟪v, y⟫_ℝ) + (ε * ‖y‖) ^ 2)) =
        -(ε ^ 2 + 2 * ε * ⟪v, y⟫_ℝ + ε * (ε * ‖y‖) * ‖y‖) by ring, abs_neg]
    have hcs : |⟪v, y⟫_ℝ| ≤ ‖v‖ * ‖y‖ := abs_real_inner_le_norm v y
    have h1 : |ε ^ 2 + 2 * ε * ⟪v, y⟫_ℝ + ε * (ε * ‖y‖) * ‖y‖| ≤
        ε ^ 2 + 2 * ε * |⟪v, y⟫_ℝ| + ε * (ε * ‖y‖) * ‖y‖ :=
      calc |ε ^ 2 + 2 * ε * ⟪v, y⟫_ℝ + ε * (ε * ‖y‖) * ‖y‖|
          ≤ |ε ^ 2 + 2 * ε * ⟪v, y⟫_ℝ| + |ε * (ε * ‖y‖) * ‖y‖| := abs_add_le _ _
        _ ≤ (|ε ^ 2| + |2 * ε * ⟪v, y⟫_ℝ|) + |ε * (ε * ‖y‖) * ‖y‖| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ = ε ^ 2 + 2 * ε * |⟪v, y⟫_ℝ| + ε * (ε * ‖y‖) * ‖y‖ := by
            rw [abs_of_pos (sq_pos_of_pos hε), abs_mul, abs_of_pos (by positivity : 0 < 2 * ε),
              abs_of_nonneg (by positivity : 0 ≤ ε * (ε * ‖y‖) * ‖y‖)]
    have hε2 : ε ^ 2 ≤ ε * ‖v‖ := by nlinarith
    have hεy_v : ε * (ε * ‖y‖) * ‖y‖ ≤ ε * ‖v‖ * ‖y‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hεy.le.trans (by linarith)) hε.le) (norm_nonneg y)
    have h2v : 2 * ε * |⟪v, y⟫_ℝ| ≤ 2 * ε * ‖v‖ * ‖y‖ := by nlinarith
    linarith
  have h_id : A⁻¹ - ‖v‖⁻¹ = (‖v‖ ^ 2 - A ^ 2) / (A * ‖v‖ * (A + ‖v‖)) := by
    field_simp [hA_pos.ne', hv_pos.ne']; ring
  have h_13 : 1 + 3 * ‖y‖ ≤ 6 * (1 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have hsq : (1 + 3 * ‖y‖) ^ 2 ≤ (6 * Real.sqrt (1 + ‖y‖ ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg (‖y‖ - 1), norm_nonneg y]
    exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by positivity))
  rw [hA_inv, h_id, abs_div, abs_of_pos (by positivity : 0 < A * ‖v‖ * (A + ‖v‖))]
  calc |‖v‖ ^ 2 - A ^ 2| / (A * ‖v‖ * (A + ‖v‖))
      ≤ (ε * ‖v‖ * (1 + 3 * ‖y‖)) / (r₀ * ‖v‖ * (3 * r₀)) :=
        div_le_div₀ (by positivity) hdiff_sq (by positivity)
          (mul_le_mul (mul_le_mul_of_nonneg_right hA_ge hv_pos.le) (by linarith)
            (by positivity) (by positivity))
    _ = (ε / (3 * r₀ ^ 2)) * (1 + 3 * ‖y‖) := by field_simp [hr₀.ne', hv_pos.ne']
    _ ≤ (2 * ε / r₀ ^ 2) * (1 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ) := by
        calc (ε / (3 * r₀ ^ 2)) * (1 + 3 * ‖y‖)
            ≤ (ε / (3 * r₀ ^ 2)) * (6 * (1 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left h_13 (by positivity)
          _ = (2 * ε / r₀ ^ 2) * (1 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ) := by ring

/-- Rescaled local ball expansion for a fast-decaying profile `W` against a separated bubble. -/
theorem integral_ball_rescaled_bubble_sub_le {W : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hW_meas : Measurable W) {M_W : ℝ} (hMW : 0 < M_W)
    (hW_bd : ∀ y, |W y| ≤ M_W * (1 + ‖y‖ ^ 2) ^ (-(5 / 2 : ℝ))) :
    ∃ K > 0, ∀ {ε r₀ : ℝ}, 0 < ε → 0 < r₀ → ε ≤ r₀ → r₀ ≤ 1 →
      ∀ {ξ₁ ξ₂ : EuclideanSpace ℝ (Fin 3)}, 2 * r₀ ≤ ‖ξ₁ - ξ₂‖ →
      |(∫ x in ball ξ₁ r₀,
          ε ^ (-(5 / 2 : ℝ)) * W (ε⁻¹ • (x - ξ₁)) * bubble ε ξ₂ x) -
        ε * (3 : ℝ) ^ (1 / 4 : ℝ) / ‖ξ₁ - ξ₂‖ * ∫ y, W y| ≤
        (K / r₀ ^ 2) * ε ^ 2 := by
  let I2 : ℝ := ∫ y : EuclideanSpace ℝ (Fin 3), (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)
  have hI2_nn : 0 ≤ I2 := integral_nonneg fun _ ↦ by positivity
  have hi2 := integrable_one_add_norm_sq_neg_ai (τ := 2) (by norm_num)
  have hi52 := integrable_one_add_norm_sq_neg_ai (τ := 5 / 2) (by norm_num)
  have hW_int : Integrable W volume := hi52.const_mul M_W |>.mono' hW_meas.aestronglyMeasurable
    (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hW_bd y)
  refine ⟨(3 : ℝ) ^ (1 / 4 : ℝ) * (2 * M_W * I2 + M_W * I2) + 1, by positivity,
    fun {ε r₀} hε hr₀ hεr hr₀1 {ξ₁ ξ₂} hsep ↦ ?_⟩
  let v := ξ₁ - ξ₂
  have hv : 2 * r₀ ≤ ‖v‖ := hsep
  have hv_pos : 0 < ‖v‖ := by linarith
  have h_chg : ∫ x in ball ξ₁ r₀,
      ε ^ (-(5 / 2 : ℝ)) * W (ε⁻¹ • (x - ξ₁)) * bubble ε ξ₂ x =
      (3 : ℝ) ^ (1 / 4 : ℝ) * ε *
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin 3)) (r₀ / ε),
          W y * (ε ^ 2 + ‖v + ε • y‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
    let f : EuclideanSpace ℝ (Fin 3) → ℝ :=
      (ball ξ₁ r₀).indicator fun x ↦ ε ^ (-(5 / 2 : ℝ)) * W (ε⁻¹ • (x - ξ₁)) * bubble ε ξ₂ x
    let g_ind : EuclideanSpace ℝ (Fin 3) → ℝ :=
      (ball (0 : EuclideanSpace ℝ (Fin 3)) (r₀ / ε)).indicator
        fun y ↦ ε ^ (-2 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ) *
          (W y * (ε ^ 2 + ‖v + ε • y‖ ^ 2) ^ (-(1 / 2 : ℝ)))
    have h_ind_eq : ∀ y : EuclideanSpace ℝ (Fin 3), f (ε • y + ξ₁) = g_ind y := fun y ↦ by
      have hmem : ε • y + ξ₁ ∈ ball ξ₁ r₀ ↔ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (r₀ / ε) := by
        simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, sub_zero, norm_smul,
          Real.norm_of_nonneg hε.le, lt_div_iff₀' hε]
      dsimp only [g_ind]
      by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (r₀ / ε)
      · rw [show f (ε • y + ξ₁) = _ from indicator_of_mem (hmem.mpr hy) _, indicator_of_mem hy]
        have hsmul : ε⁻¹ • ((ε • y + ξ₁) - ξ₁) = y := by
          rw [add_sub_cancel_right, inv_smul_smul₀ hε.ne']
        have hsub : (ε • y + ξ₁) - ξ₂ = v + ε • y := by dsimp only [v]; abel
        have hexp : ε ^ (-(5 / 2 : ℝ)) * Real.sqrt ε = ε ^ (-2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hε]; norm_num
        rw [hsmul, bubble_eq_sqrt_div hε, hsub, ← hexp]; ring
      · rw [show f (ε • y + ξ₁) = 0 from indicator_of_notMem (mt hmem.mp hy) _,
          indicator_of_notMem hy]
    have h_cv := TauCeti.integral_comp_inv_smul_sub hε ξ₁ g_ind
    have h_lhs_f : ∫ x in ball ξ₁ r₀,
        ε ^ (-(5 / 2 : ℝ)) * W (ε⁻¹ • (x - ξ₁)) * bubble ε ξ₂ x =
        ∫ x, g_ind (ε⁻¹ • (x - ξ₁)) := by
      rw [← integral_indicator measurableSet_ball]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have hx : x = ε • (ε⁻¹ • (x - ξ₁)) + ξ₁ := by rw [smul_inv_smul₀ hε.ne', sub_add_cancel]
      exact (congrArg f hx).trans (h_ind_eq (ε⁻¹ • (x - ξ₁)))
    rw [h_lhs_f, h_cv]; dsimp only [g_ind]
    rw [integral_indicator measurableSet_ball, integral_const_mul, ← mul_assoc, Nat.cast_ofNat]
    have hexp2 : ε ^ (3 : ℝ) * (ε ^ (-2 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ)) =
        (3 : ℝ) ^ (1 / 4 : ℝ) * ε := by
      rw [← mul_assoc, ← Real.rpow_add hε, show (3 : ℝ) + -2 = 1 by norm_num, Real.rpow_one,
        mul_comm]
    rw [hexp2]
  rw [h_chg]
  have hint_ball1 : IntegrableOn
      (fun y ↦ W y * (ε ^ 2 + ‖v + ε • y‖ ^ 2) ^ (-(1 / 2 : ℝ)))
      (ball 0 (r₀ / ε)) volume := by
    have hm_ker : Measurable
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ (ε ^ 2 + ‖v + ε • y‖ ^ 2) ^ (-(1 / 2 : ℝ))) :=
      (measurable_const.add
        ((measurable_const.add (measurable_id.const_smul ε)).norm.pow_const 2)).pow_const _
    refine ((hW_int.abs.const_mul (ε⁻¹)).integrableOn).mono'
      (hW_meas.mul hm_ker).aestronglyMeasurable.restrict
      (ae_of_all _ fun y ↦ ?_)
    have hrp_pos : 0 < (ε ^ 2 + ‖v + ε • y‖ ^ 2) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_pos_of_pos (by positivity) _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hrp_pos]
    have hden : ε ≤ Real.sqrt (ε ^ 2 + ‖v + ε • y‖ ^ 2) := by
      conv_lhs => rw [← Real.sqrt_sq hε.le]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖v + ε • y‖])
    have hinv : (ε ^ 2 + ‖v + ε • y‖ ^ 2) ^ (-(1 / 2 : ℝ)) ≤ ε⁻¹ := by
      rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]; exact inv_anti₀ hε hden
    calc |W y| * (ε ^ 2 + ‖v + ε • y‖ ^ 2) ^ (-(1 / 2 : ℝ))
        ≤ |W y| * ε⁻¹ := mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
      _ = ε⁻¹ * |W y| := mul_comm _ _
  have h_split : (3 : ℝ) ^ (1 / 4 : ℝ) * ε *
        (∫ y in ball (0 : EuclideanSpace ℝ (Fin 3)) (r₀ / ε),
          W y * (ε ^ 2 + ‖v + ε • y‖ ^ 2) ^ (-(1 / 2 : ℝ))) -
      ε * (3 : ℝ) ^ (1 / 4 : ℝ) / ‖v‖ * ∫ y, W y =
      (3 : ℝ) ^ (1 / 4 : ℝ) * ε *
        ((∫ y in ball (0 : EuclideanSpace ℝ (Fin 3)) (r₀ / ε),
            W y * ((ε ^ 2 + ‖v + ε • y‖ ^ 2) ^ (-(1 / 2 : ℝ)) - ‖v‖⁻¹)) -
          ‖v‖⁻¹ * ∫ y in (ball (0 : EuclideanSpace ℝ (Fin 3)) (r₀ / ε))ᶜ, W y) := by
    have hfull := integral_add_compl (s := ball (0 : EuclideanSpace ℝ (Fin 3)) (r₀ / ε))
      measurableSet_ball hW_int
    have hsub_int := integral_sub hint_ball1 ((hW_int.mul_const ‖v‖⁻¹).integrableOn)
    simp_rw [← mul_sub] at hsub_int
    rw [hsub_int, integral_mul_const, ← hfull]; ring
  rw [h_split, abs_mul, abs_of_pos (by positivity : 0 < (3 : ℝ) ^ (1 / 4 : ℝ) * ε)]
  have h_in_err : |∫ y in ball (0 : EuclideanSpace ℝ (Fin 3)) (r₀ / ε),
      W y * ((ε ^ 2 + ‖v + ε • y‖ ^ 2) ^ (-(1 / 2 : ℝ)) - ‖v‖⁻¹)| ≤
      (2 * M_W * I2 / r₀ ^ 2) * ε := by
    refine abs_integral_le_integral_abs.trans ?_
    have hmono : ∫ y in ball (0 : EuclideanSpace ℝ (Fin 3)) (r₀ / ε),
        |W y * ((ε ^ 2 + ‖v + ε • y‖ ^ 2) ^ (-(1 / 2 : ℝ)) - ‖v‖⁻¹)| ≤
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin 3)) (r₀ / ε),
          (2 * M_W * ε / r₀ ^ 2) * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
        (hi2.const_mul _).integrableOn ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      rw [abs_mul]
      have h1 := hW_bd y
      have h2 := inv_sqrt_eps_add_norm_sub_le hε hr₀ hεr hv hy
      have hexp : (1 + ‖y‖ ^ 2) ^ (-(5 / 2 : ℝ)) * (1 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ) =
          (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) := by
        rw [← Real.rpow_add (by positivity)]; norm_num
      calc |W y| * |(ε ^ 2 + ‖v + ε • y‖ ^ 2) ^ (-(1 / 2 : ℝ)) - ‖v‖⁻¹|
          ≤ (M_W * (1 + ‖y‖ ^ 2) ^ (-(5 / 2 : ℝ))) *
              ((2 * ε / r₀ ^ 2) * (1 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ)) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = (2 * M_W * ε / r₀ ^ 2) *
              ((1 + ‖y‖ ^ 2) ^ (-(5 / 2 : ℝ)) * (1 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ)) := by ring
        _ = (2 * M_W * ε / r₀ ^ 2) * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) := by rw [hexp]
    refine hmono.trans ?_
    rw [integral_const_mul]
    have hle_all := setIntegral_le_integral (s := ball 0 (r₀ / ε)) hi2
      (ae_of_all _ fun _ ↦ by positivity)
    calc (2 * M_W * ε / r₀ ^ 2) * ∫ y in ball 0 (r₀ / ε), (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)
        ≤ (2 * M_W * ε / r₀ ^ 2) * I2 :=
          mul_le_mul_of_nonneg_left hle_all (by positivity)
      _ = (2 * M_W * I2 / r₀ ^ 2) * ε := by ring
  have h_out_err : |‖v‖⁻¹ * ∫ y in (ball (0 : EuclideanSpace ℝ (Fin 3)) (r₀ / ε))ᶜ, W y| ≤
      (M_W * I2 / r₀ ^ 2) * ε := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hv_pos)]
    have hinv_v : ‖v‖⁻¹ ≤ (2 * r₀)⁻¹ := inv_anti₀ (by positivity) hv
    have htail : |∫ y in (ball (0 : EuclideanSpace ℝ (Fin 3)) (r₀ / ε))ᶜ, W y| ≤
        (M_W * I2 / r₀) * ε := by
      refine abs_integral_le_integral_abs.trans ?_
      have hmono : ∫ y in (ball (0 : EuclideanSpace ℝ (Fin 3)) (r₀ / ε))ᶜ, |W y| ≤
          ∫ y in (ball (0 : EuclideanSpace ℝ (Fin 3)) (r₀ / ε))ᶜ,
            (M_W * ε / r₀) * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
          (hi2.const_mul _).integrableOn ?_
        filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
        have hy_ge : r₀ / ε ≤ ‖y‖ := by
          simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hy
        have h1y : r₀ / ε ≤ (1 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          exact hy_ge.trans ((Real.sqrt_sq (norm_nonneg y)).symm.trans_le
            (Real.sqrt_le_sqrt (by linarith)))
        have hinv_y : (1 + ‖y‖ ^ 2) ^ (-(1 / 2 : ℝ)) ≤ ε / r₀ :=
          (Real.rpow_neg (by positivity) _).trans_le
            ((inv_anti₀ (div_pos hr₀ hε) h1y).trans_eq (inv_div r₀ ε))
        have hexp : (1 + ‖y‖ ^ 2) ^ (-(5 / 2 : ℝ)) =
            (1 + ‖y‖ ^ 2) ^ (-(1 / 2 : ℝ)) * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) := by
          rw [← Real.rpow_add (by positivity)]; norm_num
        calc |W y| ≤ M_W * (1 + ‖y‖ ^ 2) ^ (-(5 / 2 : ℝ)) := hW_bd y
          _ = M_W * ((1 + ‖y‖ ^ 2) ^ (-(1 / 2 : ℝ)) * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)) := by rw [hexp]
          _ ≤ M_W * ((ε / r₀) * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)) := by gcongr
          _ = (M_W * ε / r₀) * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) := by ring
      refine hmono.trans ?_
      rw [integral_const_mul]
      have hle_all := setIntegral_le_integral (s := (ball 0 (r₀ / ε))ᶜ) hi2
        (ae_of_all _ fun _ ↦ by positivity)
      calc (M_W * ε / r₀) * ∫ y in (ball 0 (r₀ / ε))ᶜ, (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)
          ≤ (M_W * ε / r₀) * I2 := mul_le_mul_of_nonneg_left hle_all (by positivity)
        _ = (M_W * I2 / r₀) * ε := by ring
    calc ‖v‖⁻¹ * |∫ y in (ball (0 : EuclideanSpace ℝ (Fin 3)) (r₀ / ε))ᶜ, W y|
        ≤ (2 * r₀)⁻¹ * ((M_W * I2 / r₀) * ε) := by gcongr
      _ = (M_W * I2 / (2 * r₀ ^ 2)) * ε := by field_simp [hr₀.ne']
      _ ≤ (M_W * I2 / r₀ ^ 2) * ε :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (mul_nonneg hMW.le hI2_nn) (by positivity)
              (by nlinarith [sq_pos_of_pos hr₀])) hε.le
  have hsum := (abs_sub _ _).trans (add_le_add h_in_err h_out_err)
  calc (3 : ℝ) ^ (1 / 4 : ℝ) * ε *
          |(∫ y in ball 0 (r₀ / ε), W y * ((ε ^ 2 + ‖v + ε • y‖ ^ 2) ^ (-(1 / 2 : ℝ)) - ‖v‖⁻¹)) -
            ‖v‖⁻¹ * ∫ y in (ball 0 (r₀ / ε))ᶜ, W y|
      ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * ε *
          ((2 * M_W * I2 / r₀ ^ 2) * ε + (M_W * I2 / r₀ ^ 2) * ε) := by gcongr
    _ = ((3 : ℝ) ^ (1 / 4 : ℝ) * (2 * M_W * I2 + M_W * I2) / r₀ ^ 2) * ε ^ 2 := by ring
    _ ≤ (((3 : ℝ) ^ (1 / 4 : ℝ) * (2 * M_W * I2 + M_W * I2) + 1) / r₀ ^ 2) * ε ^ 2 :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith) (sq_nonneg r₀)) (sq_nonneg ε)

/-- Inverse inter-vertex distance expansion `‖ξ_{t,0} - ξ_{t,j}‖⁻¹` up to `O((t δ_β)²)`. -/
theorem inv_norm_xi_zero_sub_sub_le {k : ℕ} [NeZero k] (hk : 2 ≤ k) {t β : ℝ}
    (htδ : |t * deltaBeta β| ≤ 1 / 2) {j : Fin k} (hj : j ≠ 0) :
    |‖xi k t β 0 - xi k t β j‖⁻¹ -
        (Real.sqrt 2)⁻¹ * (1 - Real.cos (2 * Real.pi * (j : ℕ) / (k : ℝ))) ^ (-(1 / 2 : ℝ))| ≤
      (k : ℝ) * (t * deltaBeta β) ^ 2 := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hsq_le : t ^ 2 * deltaBeta β ^ 2 ≤ 1 / 4 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) htδ 2; rw [sq_abs, mul_pow] at h1; linarith
  have hj_pos : (0 : ℝ) < Real.pi * (j : ℕ) / k := by
    have : 0 < (j : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj); positivity
  have hj_lt : Real.pi * (j : ℕ) / k < Real.pi := by
    have hlt : ((j : ℕ) : ℝ) < k := by exact_mod_cast j.isLt
    rw [mul_div_assoc]
    exact mul_lt_of_lt_one_right Real.pi_pos ((div_lt_one hk_pos).mpr hlt)
  have hsin_pos : 0 < Real.sin (Real.pi * (j : ℕ) / k) :=
    Real.sin_pos_of_pos_of_lt_pi hj_pos hj_lt
  have hcos_eq : 1 - Real.cos (2 * Real.pi * (j : ℕ) / k) =
      2 * Real.sin (Real.pi * (j : ℕ) / k) ^ 2 := by
    rw [show 2 * Real.pi * (j : ℕ) / (k : ℝ) = 2 * (Real.pi * (j : ℕ) / k) by ring,
      Real.cos_two_mul, Real.cos_sq']; ring
  have hrpow : (1 - Real.cos (2 * Real.pi * (j : ℕ) / (k : ℝ))) ^ (-(1 / 2 : ℝ)) =
      (Real.sqrt 2 * Real.sin (Real.pi * (j : ℕ) / k))⁻¹ := by
    rw [hcos_eq, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul two_pos.le, Real.sqrt_sq hsin_pos.le]
  let R := Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2)
  have hR_ge : Real.sqrt 3 / 2 ≤ R := by
    dsimp only [R]
    rw [show Real.sqrt 3 / 2 = Real.sqrt (3 / 4) by
      rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) hR_ge
  have hR_le1 : R ≤ 1 := by
    dsimp only [R]; conv_rhs => rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t, sq_nonneg (deltaBeta β)])
  have hdist := xi_dist_eq (by omega) (by linarith) j (t := t) (β := β)
  rw [hdist, abs_of_pos hsin_pos, hrpow]
  have h2sin_ge : 2 * Real.sin (Real.pi * (j : ℕ) / k) ≥ 2 / (k : ℝ) := by
    have hge := xi_dist_ge_two_sqrt_three_div htδ hj.symm
    rw [hdist, abs_of_pos hsin_pos] at hge
    have hR1 : 2 * R * Real.sin (Real.pi * (j : ℕ) / k) ≤ 2 * Real.sin (Real.pi * (j : ℕ) / k) :=
      mul_le_mul_of_nonneg_right (by linarith) hsin_pos.le
    have h3 : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    calc 2 / (k : ℝ) ≤ 2 * Real.sqrt 3 / (k : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hk_pos.le
      _ ≤ 2 * R * Real.sin (Real.pi * (j : ℕ) / k) := hge
      _ ≤ 2 * Real.sin (Real.pi * (j : ℕ) / k) := hR1
  have h_id : (2 * R * Real.sin (Real.pi * (j : ℕ) / k))⁻¹ -
      (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * Real.sin (Real.pi * (j : ℕ) / k))⁻¹ =
      (2 * Real.sin (Real.pi * (j : ℕ) / k))⁻¹ * ((1 - R ^ 2) / (R * (1 + R))) := by
    have h_s2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * Real.sin (Real.pi * (j : ℕ) / k))⁻¹ =
        (2 * Real.sin (Real.pi * (j : ℕ) / k))⁻¹ := by
      rw [← mul_inv, ← mul_assoc, Real.mul_self_sqrt two_pos.le]
    rw [h_s2]; field_simp [hR_pos.ne', hsin_pos.ne']; ring
  have hR_sq : 1 - R ^ 2 = (t * deltaBeta β) ^ 2 := by
    dsimp only [R]; rw [Real.sq_sqrt (by linarith), mul_pow]; ring
  rw [h_id, hR_sq, abs_of_nonneg (by positivity)]
  have hden_R : 1 ≤ R * (1 + R) := by
    have h3 : (3 / 2 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith
  calc (2 * Real.sin (Real.pi * (j : ℕ) / k))⁻¹ * ((t * deltaBeta β) ^ 2 / (R * (1 + R)))
      ≤ (2 / (k : ℝ))⁻¹ * ((t * deltaBeta β) ^ 2 / 1) :=
        mul_le_mul (inv_anti₀ (by positivity) h2sin_ge)
          (div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_one hden_R)
          (by positivity) (by positivity)
    _ = ((k : ℝ) / 2) * (t * deltaBeta β) ^ 2 := by field_simp [hk_pos.ne']
    _ ≤ (k : ℝ) * (t * deltaBeta β) ^ 2 := by nlinarith [sq_nonneg (t * deltaBeta β)]

/-- Integrability of `(1 + ‖ε⁻¹ • (x - ξ)‖²)^{-5/2}` on `ℝ³` for `ε > 0`. -/
theorem integrable_one_add_inv_smul_sub_sq_neg_five_halves {ε : ℝ} (hε : 0 < ε)
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (1 + ‖ε⁻¹ • (x - ξ)‖ ^ 2) ^ (-(5 / 2 : ℝ))) volume := by
  have hi2 := integrable_one_add_norm_sq_neg_ai (τ := 2) (by norm_num)
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (1 + ‖ε⁻¹ • (x - ξ)‖ ^ 2) ^ (-(5 / 2 : ℝ))) :=
    (measurable_const.add
      (((measurable_id.sub measurable_const).const_smul ε⁻¹).norm.pow_const 2)).pow_const _
  let Rb : ℝ := max 1 (2 * ‖ξ‖)
  have h_in : IntegrableOn
      (fun x ↦ (1 + ‖ε⁻¹ • (x - ξ)‖ ^ 2) ^ (-(5 / 2 : ℝ))) (ball ξ Rb) volume := by
    refine (integrableOn_const (C := 1) (hs := measure_ball_lt_top.ne)).mono'
      hm.aestronglyMeasurable.restrict (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖ε⁻¹ • (x - ξ)‖])
      (by norm_num)
  have h_out : IntegrableOn
      (fun x ↦ (1 + ‖ε⁻¹ • (x - ξ)‖ ^ 2) ^ (-(5 / 2 : ℝ))) ((ball ξ Rb)ᶜ) volume := by
    refine ((hi2.const_mul (16 * ε ^ 4)).integrableOn).mono'
      hm.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
    rw [Real.norm_of_nonneg (by positivity)]
    have hx_ge : Rb ≤ ‖x - ξ‖ := by
      simpa only [mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt] using hx
    have hx1 : 1 ≤ ‖x - ξ‖ := (le_max_left 1 (2 * ‖ξ‖)).trans hx_ge
    have hxξ : 2 * ‖ξ‖ ≤ ‖x - ξ‖ := (le_max_right 1 (2 * ‖ξ‖)).trans hx_ge
    have hx_le : ‖x‖ ≤ (3 / 2 : ℝ) * ‖x - ξ‖ := by
      have htr : ‖x‖ ≤ ‖x - ξ‖ + ‖ξ‖ := by
        simpa only [sub_add_cancel] using norm_add_le (x - ξ) ξ
      linarith
    have h1x2 : 1 + ‖x‖ ^ 2 ≤ 4 * ‖x - ξ‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg x) hx_le 2
      have h1_sq := pow_le_pow_left₀ zero_le_one hx1 2
      nlinarith
    have hsmul_sq : ‖x - ξ‖ ^ 2 ≤ ε ^ 2 * (1 + ‖ε⁻¹ • (x - ξ)‖ ^ 2) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le), mul_pow, inv_pow]
      have hmul : ε ^ 2 * (ε ^ 2)⁻¹ * ‖x - ξ‖ ^ 2 = ‖x - ξ‖ ^ 2 := by
        field_simp [hε.ne']
      nlinarith [sq_nonneg ε]
    have h_base : (4 * ε ^ 2)⁻¹ * (1 + ‖x‖ ^ 2) ≤ 1 + ‖ε⁻¹ • (x - ξ)‖ ^ 2 := by
      rw [inv_mul_le_iff₀ (by positivity)]
      nlinarith
    have h_le2 : (1 + ‖ε⁻¹ • (x - ξ)‖ ^ 2) ^ (-(5 / 2 : ℝ)) ≤
        (1 + ‖ε⁻¹ • (x - ξ)‖ ^ 2) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖ε⁻¹ • (x - ξ)‖]) (by norm_num)
    have h_inv2 : (1 + ‖ε⁻¹ • (x - ξ)‖ ^ 2) ^ (-2 : ℝ) ≤
        16 * ε ^ 4 * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
      have hsq := pow_le_pow_left₀ (by positivity) h_base 2
      have hinv := inv_anti₀ (by positivity) hsq
      calc ((1 + ‖ε⁻¹ • (x - ξ)‖ ^ 2) ^ 2)⁻¹
          ≤ (((4 * ε ^ 2)⁻¹ * (1 + ‖x‖ ^ 2)) ^ 2)⁻¹ := hinv
        _ = 16 * ε ^ 4 * ((1 + ‖x‖ ^ 2) ^ 2)⁻¹ := by field_simp [hε.ne']; ring
    exact h_le2.trans h_inv2
  exact integrableOn_univ.mp (by rw [← Set.union_compl_self (ball ξ Rb)]; exact h_in.union h_out)

private lemma bubble_five_mul_bubble_compl_le :
    ∃ K_b > 0, ∀ {ε r₀ : ℝ}, 0 < ε → 0 < r₀ → ε ≤ r₀ →
      ∀ {ξ₁ ξ₂ : EuclideanSpace ℝ (Fin 3)}, 2 * r₀ ≤ ‖ξ₁ - ξ₂‖ →
      Integrable (fun x ↦ bubble ε ξ₁ x ^ 5 * bubble ε ξ₂ x) volume ∧
      ∫ x in (ball ξ₁ r₀)ᶜ, bubble ε ξ₁ x ^ 5 * bubble ε ξ₂ x ≤
        (K_b / r₀ ^ 2) * ε ^ 2 := by
  let I2 : ℝ := ∫ y : EuclideanSpace ℝ (Fin 3), (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)
  have hi2 := integrable_one_add_norm_sq_neg_ai (τ := 2) (by norm_num)
  have hI2_nn : 0 ≤ I2 := integral_nonneg fun _ ↦ by positivity
  refine ⟨2 * Real.pi * (3 : ℝ) ^ (3 / 2 : ℝ) + (3 : ℝ) ^ (3 / 2 : ℝ) * I2 + 1, by positivity,
    fun {ε r₀} hε hr₀ hεr {ξ₁ ξ₂} hsep ↦ ?_⟩
  have hbub_r (ξ x : EuclideanSpace ℝ (Fin 3)) (hx : r₀ ≤ ‖x - ξ‖) :
      bubble ε ξ x ≤ (3 : ℝ) ^ (1 / 4 : ℝ) / r₀ * Real.sqrt ε := by
    rw [bubble_eq_sqrt_div hε, Real.rpow_neg (by positivity)]
    have hrpow : r₀ ≤ (ε ^ 2 + ‖x - ξ‖ ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq hr₀.le]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])
    calc (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt ε * ((ε ^ 2 + ‖x - ξ‖ ^ 2) ^ (1 / 2 : ℝ))⁻¹
        ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt ε * r₀⁻¹ := by gcongr
      _ = _ := by ring
  have hint_pair : Integrable (fun x ↦ bubble ε ξ₁ x ^ 5 * bubble ε ξ₂ x) volume := by
    have _ : (Sobolev.sobolevDualExp 3).HolderConjugate
        (ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)) :=
      Sobolev.holderConjugate_sobolevDualExp (by omega : 3 ≤ 3)
    have h5 : MemLp (fun x ↦ bubble ε ξ₁ x ^ 5) (Sobolev.sobolevDualExp 3) volume :=
      (memLp_dual_of_five_memLp_six (memLp_bubble hε ξ₁) (memLp_bubble hε ξ₁)
        (memLp_bubble hε ξ₁) (memLp_bubble hε ξ₁) (memLp_bubble hε ξ₁)).ae_eq
        (ae_of_all _ fun _ ↦ by ring)
    have h1 : MemLp (bubble ε ξ₂) (ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)) volume := by
      rw [Sobolev.ofReal_sobolevConjugate_three_two]; exact memLp_bubble hε ξ₂
    exact memLp_one_iff_integrable.mp ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 h5 h1)
  refine ⟨hint_pair, ?_⟩
  have hdisj : Disjoint (ball ξ₁ r₀) (ball ξ₂ r₀) := by
    refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    have h1 : ‖x - ξ₁‖ < r₀ := Metric.mem_ball.mp hx1
    have h2 : ‖x - ξ₂‖ < r₀ := Metric.mem_ball.mp hx2
    have htr : ‖ξ₁ - ξ₂‖ ≤ ‖x - ξ₂‖ + ‖x - ξ₁‖ := by
      simpa only [sub_sub_sub_cancel_left] using norm_sub_le (x - ξ₂) (x - ξ₁)
    linarith
  have hcov : (ball ξ₁ r₀)ᶜ = ball ξ₂ r₀ ∪ ((ball ξ₁ r₀)ᶜ \ ball ξ₂ r₀) := by
    ext x; simp only [mem_compl_iff, mem_union, Set.mem_sdiff]
    exact ⟨fun hx ↦ by by_cases h2 : x ∈ ball ξ₂ r₀; exacts [Or.inl h2, Or.inr ⟨hx, h2⟩],
      by rintro (h2 | ⟨hx, _⟩); exacts [Set.disjoint_right.mp hdisj h2, hx]⟩
  rw [hcov, setIntegral_union disjoint_sdiff_self_right
    (measurableSet_ball.compl.diff measurableSet_ball)
    hint_pair.integrableOn hint_pair.integrableOn]
  have h3pow : ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 5 * (3 : ℝ) ^ (1 / 4 : ℝ) = (3 : ℝ) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    norm_num
  have hεpow : Real.sqrt ε ^ 5 * Real.sqrt ε = ε ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 5, ← Real.rpow_mul hε.le, ← Real.rpow_add hε,
      show (1 / 2 : ℝ) * (5 : ℕ) + 1 / 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h_ball2 : ∫ x in ball ξ₂ r₀, bubble ε ξ₁ x ^ 5 * bubble ε ξ₂ x ≤
      (2 * Real.pi * (3 : ℝ) ^ (3 / 2 : ℝ) / r₀ ^ 2) * ε ^ 2 := by
    have h_rad_inv : ∫⁻ x in ball ξ₂ r₀, ENNReal.ofReal ‖x - ξ₂‖⁻¹ ≤
        ENNReal.ofReal (2 * Real.pi * r₀ ^ 2) := by
      let g : ℝ → ℝ≥0∞ := (Ioo 0 r₀).indicator fun r ↦ ENNReal.ofReal r⁻¹
      have hg_m : Measurable g := (measurable_id.inv.ennreal_ofReal).indicator measurableSet_Ioo
      have h_le : (∫⁻ x in ball ξ₂ r₀, ENNReal.ofReal ‖x - ξ₂‖⁻¹) ≤ ∫⁻ x, g ‖x - ξ₂‖ := by
        rw [← lintegral_indicator measurableSet_ball]
        have hsub : ∀ᵐ x : EuclideanSpace ℝ (Fin 3) ∂volume, x ≠ ξ₂ :=
          ae_iff.mpr (by simp [measure_singleton])
        refine lintegral_mono_ae (hsub.mono fun x hx ↦ ?_)
        have hpos : 0 < ‖x - ξ₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
        dsimp only [g]
        by_cases hxr : x ∈ ball ξ₂ r₀
        · rw [indicator_of_mem hxr,
            indicator_of_mem (s := Ioo 0 r₀) ⟨hpos, Metric.mem_ball.mp hxr⟩]
        · rw [indicator_of_notMem hxr]; exact bot_le
      refine h_le.trans ?_
      rw [lintegral_radial_fin_ofReal 3 (by omega) ξ₂ g hg_m, sphereVol_three,
        show (3 - 1 : ℕ) = 2 from rfl]
      have h_1d : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * g r =
          ∫⁻ r in Ioo (0 : ℝ) r₀, ENNReal.ofReal (r ^ (1 : ℝ)) := by
        have hcon : ∀ r ∈ Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * g r =
            (Ioo (0 : ℝ) r₀).indicator (fun r ↦ ENNReal.ofReal (r ^ (1 : ℝ))) r := fun r hr ↦ by
          have hr_pos : 0 < r := hr
          dsimp only [g]
          by_cases hlt : r < r₀
          · rw [indicator_of_mem (s := Ioo 0 r₀) ⟨hr_pos, hlt⟩,
              indicator_of_mem (s := Ioo 0 r₀) ⟨hr_pos, hlt⟩,
              ← ENNReal.ofReal_mul (sq_nonneg r), Real.rpow_one]
            congr 1; field_simp [hr_pos.ne']
          · rw [indicator_of_notMem (s := Ioo 0 r₀) (fun h ↦ hlt h.2), mul_zero,
              indicator_of_notMem (s := Ioo 0 r₀) (fun h ↦ hlt h.2)]
        rw [setLIntegral_congr_fun measurableSet_Ioi hcon,
          setLIntegral_indicator measurableSet_Ioo,
          show Ioo (0 : ℝ) r₀ ∩ Ioi 0 = Ioo 0 r₀ from inter_eq_left.mpr Ioo_subset_Ioi_self]
      rw [h_1d]
      have h_rpow_le := lintegral_Ioo_rpow_of_neg_one_lt (s := 1) (by norm_num) le_rfl hr₀.le
      calc ENNReal.ofReal (4 * Real.pi) * ∫⁻ r in Ioo (0 : ℝ) r₀, ENNReal.ofReal (r ^ (1 : ℝ))
          ≤ ENNReal.ofReal (4 * Real.pi) *
              ENNReal.ofReal (r₀ ^ ((1 : ℝ) + 1) / ((1 : ℝ) + 1)) := by
            gcongr
        _ = ENNReal.ofReal (2 * Real.pi * r₀ ^ 2) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    have hnn : ∀ x, 0 ≤ bubble ε ξ₁ x ^ 5 * bubble ε ξ₂ x := fun _ ↦
      mul_nonneg (pow_nonneg (bubble_nonneg hε.le _ _) 5) (bubble_nonneg hε.le _ _)
    have h_e3 : ∫ x in ball ξ₂ r₀, bubble ε ξ₁ x ^ 5 * bubble ε ξ₂ x ≤
        (3 : ℝ) ^ (3 / 2 : ℝ) / r₀ ^ 5 * (2 * Real.pi * r₀ ^ 2) * ε ^ 3 := by
      rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
        ofReal_integral_eq_lintegral_ofReal hint_pair.integrableOn (ae_of_all _ hnn)]
      have hpt_ball2 : ∀ x ∈ ball ξ₂ r₀, x ≠ ξ₂ →
          bubble ε ξ₁ x ^ 5 * bubble ε ξ₂ x ≤
            ((3 : ℝ) ^ (3 / 2 : ℝ) / r₀ ^ 5 * ε ^ 3) * ‖x - ξ₂‖⁻¹ := fun x hx hne ↦ by
        have hx2 : ‖x - ξ₂‖ < r₀ := Metric.mem_ball.mp hx
        have hx1 : r₀ ≤ ‖x - ξ₁‖ := by
          have htr : ‖ξ₁ - ξ₂‖ ≤ ‖x - ξ₂‖ + ‖x - ξ₁‖ := by
            simpa only [sub_sub_sub_cancel_left] using norm_sub_le (x - ξ₂) (x - ξ₁)
          linarith
        have h1 := pow_le_pow_left₀ (bubble_nonneg hε.le _ _) (hbub_r ξ₁ x hx1) 5
        have hx_pos : 0 < ‖x - ξ₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        have h2 : bubble ε ξ₂ x ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt ε * ‖x - ξ₂‖⁻¹ := by
          rw [bubble_eq_sqrt_div hε, Real.rpow_neg (by positivity)]
          have hle : ‖x - ξ₂‖ ≤ (ε ^ 2 + ‖x - ξ₂‖ ^ 2) ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow]; conv_lhs => rw [← Real.sqrt_sq hx_pos.le]
            exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
          gcongr
        calc bubble ε ξ₁ x ^ 5 * bubble ε ξ₂ x
            ≤ ((3 : ℝ) ^ (1 / 4 : ℝ) / r₀ * Real.sqrt ε) ^ 5 *
                ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt ε * ‖x - ξ₂‖⁻¹) :=
              mul_le_mul h1 h2 (bubble_nonneg hε.le _ _) (by positivity)
          _ = ((3 : ℝ) ^ (3 / 2 : ℝ) / r₀ ^ 5 * ε ^ 3) * ‖x - ξ₂‖⁻¹ := by
              rw [mul_pow, div_pow, ← h3pow, ← hεpow]; ring
      have hae : ∀ᵐ x ∂volume.restrict (ball ξ₂ r₀),
          ENNReal.ofReal (bubble ε ξ₁ x ^ 5 * bubble ε ξ₂ x) ≤
            ENNReal.ofReal ((3 : ℝ) ^ (3 / 2 : ℝ) / r₀ ^ 5 * ε ^ 3) *
              ENNReal.ofReal ‖x - ξ₂‖⁻¹ := by
        have hne_ae : ∀ᵐ x ∂volume.restrict (ball ξ₂ r₀), x ≠ ξ₂ :=
          ae_restrict_of_ae (ae_iff.mpr (by simp [measure_singleton]))
        filter_upwards [ae_restrict_mem measurableSet_ball, hne_ae] with x hx hne
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hpt_ball2 x hx hne)
      calc ∫⁻ x in ball ξ₂ r₀, ENNReal.ofReal (bubble ε ξ₁ x ^ 5 * bubble ε ξ₂ x)
          ≤ ∫⁻ x in ball ξ₂ r₀,
              ENNReal.ofReal ((3 : ℝ) ^ (3 / 2 : ℝ) / r₀ ^ 5 * ε ^ 3) *
                ENNReal.ofReal ‖x - ξ₂‖⁻¹ := lintegral_mono_ae hae
        _ = ENNReal.ofReal ((3 : ℝ) ^ (3 / 2 : ℝ) / r₀ ^ 5 * ε ^ 3) *
              ∫⁻ x in ball ξ₂ r₀, ENNReal.ofReal ‖x - ξ₂‖⁻¹ := lintegral_const_mul _
              (continuous_id.sub continuous_const).norm.measurable.inv.ennreal_ofReal
        _ ≤ ENNReal.ofReal ((3 : ℝ) ^ (3 / 2 : ℝ) / r₀ ^ 5 * ε ^ 3) *
              ENNReal.ofReal (2 * Real.pi * r₀ ^ 2) := by gcongr
        _ = ENNReal.ofReal ((3 : ℝ) ^ (3 / 2 : ℝ) / r₀ ^ 5 * (2 * Real.pi * r₀ ^ 2) * ε ^ 3) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    refine h_e3.trans ?_
    have hε3_le : ε ^ 3 ≤ r₀ * ε ^ 2 := by nlinarith [sq_nonneg ε]
    calc (3 : ℝ) ^ (3 / 2 : ℝ) / r₀ ^ 5 * (2 * Real.pi * r₀ ^ 2) * ε ^ 3
        ≤ (3 : ℝ) ^ (3 / 2 : ℝ) / r₀ ^ 5 * (2 * Real.pi * r₀ ^ 2) * (r₀ * ε ^ 2) :=
          mul_le_mul_of_nonneg_left hε3_le (by positivity)
      _ = (2 * Real.pi * (3 : ℝ) ^ (3 / 2 : ℝ) / r₀ ^ 2) * ε ^ 2 := by
          field_simp [hr₀.ne']
  have h_far : ∫ x in (ball ξ₁ r₀)ᶜ \ ball ξ₂ r₀, bubble ε ξ₁ x ^ 5 * bubble ε ξ₂ x ≤
      ((3 : ℝ) ^ (3 / 2 : ℝ) * I2 / r₀ ^ 2) * ε ^ 2 := by
    have hint_u5 : Integrable (fun x ↦ bubble ε ξ₁ x ^ 5) volume := by
      have h_eq : (fun x ↦ bubble ε ξ₁ x ^ 5) =
          fun x ↦ (ε ^ (-(5 / 2 : ℝ)) * (3 : ℝ) ^ (5 / 4 : ℝ)) *
            (1 + ‖ε⁻¹ • (x - ξ₁)‖ ^ 2) ^ (-(5 / 2 : ℝ)) := funext fun x ↦ by
        rw [bubble_def, U_def, mul_pow, mul_pow, ← Real.rpow_natCast (ε ^ (-(1 / 2 : ℝ))) 5,
          ← Real.rpow_mul hε.le, ← Real.rpow_natCast ((3 : ℝ) ^ (1 / 4 : ℝ)) 5,
          ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((1 + ‖ε⁻¹ • (x - ξ₁)‖ ^ 2) ^ (-(1 / 2 : ℝ))) 5,
          ← Real.rpow_mul (by positivity)]; norm_num; ring
      rw [h_eq]
      exact (integrable_one_add_inv_smul_sub_sq_neg_five_halves hε ξ₁).const_mul _
    have h_u5_tail : ∫ x in (ball ξ₁ r₀)ᶜ, bubble ε ξ₁ x ^ 5 ≤
        Real.sqrt ε * (((3 : ℝ) ^ (5 / 4 : ℝ) * I2 / r₀) * ε) := by
      have h_chg_tail : ∫ x in (ball ξ₁ r₀)ᶜ, bubble ε ξ₁ x ^ 5 =
          Real.sqrt ε * ∫ y in (ball (0 : EuclideanSpace ℝ (Fin 3)) (r₀ / ε))ᶜ, U y ^ 5 := by
        rw [← integral_indicator measurableSet_ball.compl,
          ← integral_indicator measurableSet_ball.compl, ← integral_const_mul]
        have h_cv := TauCeti.integral_comp_inv_smul_sub hε ξ₁
          (fun y ↦ ((ball (0 : EuclideanSpace ℝ (Fin 3)) (r₀ / ε))ᶜ).indicator (fun y ↦ U y ^ 5) y)
        have h_eq : (fun x ↦ ((ball ξ₁ r₀)ᶜ).indicator (fun x ↦ bubble ε ξ₁ x ^ 5) x) =
            fun x ↦ ε ^ (-(5 / 2 : ℝ)) *
              ((ball (0 : EuclideanSpace ℝ (Fin 3)) (r₀ / ε))ᶜ).indicator
                (fun y ↦ U y ^ 5) (ε⁻¹ • (x - ξ₁)) := by
          ext x
          have hmem : x ∈ (ball ξ₁ r₀)ᶜ ↔
              ε⁻¹ • (x - ξ₁) ∈ (ball (0 : EuclideanSpace ℝ (Fin 3)) (r₀ / ε))ᶜ := by
            simp only [mem_compl_iff, Metric.mem_ball, dist_eq_norm, sub_zero, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr hε.le), inv_mul_lt_iff₀' hε,
              div_mul_cancel₀ _ hε.ne']
          by_cases hx : x ∈ (ball ξ₁ r₀)ᶜ
          · rw [indicator_of_mem hx, indicator_of_mem (hmem.mp hx), bubble_def, mul_pow,
              ← Real.rpow_natCast (ε ^ (-(1 / 2 : ℝ))) 5, ← Real.rpow_mul hε.le]; norm_num
          · rw [indicator_of_notMem hx, indicator_of_notMem (mt hmem.mpr hx), mul_zero]
        rw [h_eq, integral_const_mul, h_cv, Nat.cast_ofNat, ← mul_assoc,
          show ε ^ (-(5 / 2 : ℝ)) * ε ^ (3 : ℝ) = Real.sqrt ε by
            rw [← Real.rpow_add hε, Real.sqrt_eq_rpow]; norm_num,
          integral_const_mul]
      rw [h_chg_tail]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg ε)
      have h_mono : ∫ y in (ball (0 : EuclideanSpace ℝ (Fin 3)) (r₀ / ε))ᶜ, U y ^ 5 ≤
          ∫ y in (ball (0 : EuclideanSpace ℝ (Fin 3)) (r₀ / ε))ᶜ,
            ((3 : ℝ) ^ (5 / 4 : ℝ) * ε / r₀) * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun y ↦ pow_nonneg (U_nonneg y) 5)
          (hi2.const_mul _).integrableOn ?_
        filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
        have hy_ge : r₀ / ε ≤ ‖y‖ := by
          simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hy
        have h1y : (r₀ / ε) ^ 2 ≤ 1 + ‖y‖ ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hy_ge 2; linarith
        have hinv : (1 + ‖y‖ ^ 2) ^ (-(1 / 2 : ℝ)) ≤ ε / r₀ := by
          rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
          have hsq : r₀ / ε ≤ Real.sqrt (1 + ‖y‖ ^ 2) := by
            rw [← Real.sqrt_sq (by positivity : 0 ≤ r₀ / ε)]; exact Real.sqrt_le_sqrt h1y
          exact (inv_anti₀ (by positivity) hsq).trans_eq (inv_div r₀ ε)
        have h_u5 : U y ^ 5 = (3 : ℝ) ^ (5 / 4 : ℝ) *
            ((1 + ‖y‖ ^ 2) ^ (-(1 / 2 : ℝ)) * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)) := by
          rw [U_def, mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ (1 / 4 : ℝ)) 5,
            ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast ((1 + ‖y‖ ^ 2) ^ (-(1 / 2 : ℝ))) 5,
            ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]; norm_num
        calc U y ^ 5
            = (3 : ℝ) ^ (5 / 4 : ℝ) *
                ((1 + ‖y‖ ^ 2) ^ (-(1 / 2 : ℝ)) * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)) := h_u5
          _ ≤ (3 : ℝ) ^ (5 / 4 : ℝ) * ((ε / r₀) * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)) := by gcongr
          _ = ((3 : ℝ) ^ (5 / 4 : ℝ) * ε / r₀) * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) := by ring
      refine h_mono.trans ?_
      rw [integral_const_mul]
      have hle_all := setIntegral_le_integral (s := (ball 0 (r₀ / ε))ᶜ) hi2
        (ae_of_all _ fun _ ↦ by positivity)
      calc ((3 : ℝ) ^ (5 / 4 : ℝ) * ε / r₀) * ∫ y in (ball 0 (r₀ / ε))ᶜ, (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)
          ≤ ((3 : ℝ) ^ (5 / 4 : ℝ) * ε / r₀) * I2 :=
            mul_le_mul_of_nonneg_left hle_all (by positivity)
        _ = ((3 : ℝ) ^ (5 / 4 : ℝ) * I2 / r₀) * ε := by ring
    have h_pt_far : ∫ x in (ball ξ₁ r₀)ᶜ \ ball ξ₂ r₀, bubble ε ξ₁ x ^ 5 * bubble ε ξ₂ x ≤
        ((3 : ℝ) ^ (1 / 4 : ℝ) / r₀ * Real.sqrt ε) *
          ∫ x in (ball ξ₁ r₀)ᶜ, bubble ε ξ₁ x ^ 5 := by
      have h1 : ∫ x in (ball ξ₁ r₀)ᶜ \ ball ξ₂ r₀, bubble ε ξ₁ x ^ 5 * bubble ε ξ₂ x ≤
          ∫ x in (ball ξ₁ r₀)ᶜ \ ball ξ₂ r₀,
            ((3 : ℝ) ^ (1 / 4 : ℝ) / r₀ * Real.sqrt ε) * bubble ε ξ₁ x ^ 5 := by
        refine integral_mono_of_nonneg
          (ae_of_all _ fun _ ↦ mul_nonneg (pow_nonneg (bubble_nonneg hε.le _ _) 5)
            (bubble_nonneg hε.le _ _))
          (hint_u5.const_mul _).integrableOn ?_
        filter_upwards [ae_restrict_mem (measurableSet_ball.compl.diff measurableSet_ball)]
          with x hx
        have hx2 : r₀ ≤ ‖x - ξ₂‖ := by
          simpa only [Metric.mem_ball, dist_eq_norm, not_lt] using hx.2
        calc bubble ε ξ₁ x ^ 5 * bubble ε ξ₂ x
            ≤ bubble ε ξ₁ x ^ 5 * ((3 : ℝ) ^ (1 / 4 : ℝ) / r₀ * Real.sqrt ε) :=
              mul_le_mul_of_nonneg_left (hbub_r ξ₂ x hx2) (pow_nonneg (bubble_nonneg hε.le _ _) 5)
          _ = _ := mul_comm _ _
      refine h1.trans ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hint_u5.integrableOn
          (ae_of_all _ fun _ ↦ pow_nonneg (bubble_nonneg hε.le _ _) 5)
          (Eventually.of_forall fun _ hx ↦ hx.1))
        (by positivity)
    refine h_pt_far.trans ?_
    have h3_add : (3 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (5 / 4 : ℝ) = (3 : ℝ) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    have hsq_e : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
    calc ((3 : ℝ) ^ (1 / 4 : ℝ) / r₀ * Real.sqrt ε) * ∫ x in (ball ξ₁ r₀)ᶜ, bubble ε ξ₁ x ^ 5
        ≤ ((3 : ℝ) ^ (1 / 4 : ℝ) / r₀ * Real.sqrt ε) *
            (Real.sqrt ε * (((3 : ℝ) ^ (5 / 4 : ℝ) * I2 / r₀) * ε)) :=
          mul_le_mul_of_nonneg_left h_u5_tail (by positivity)
      _ = ((3 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (5 / 4 : ℝ)) * I2 / r₀ ^ 2 *
            ((Real.sqrt ε * Real.sqrt ε) * ε) := by ring
      _ = ((3 : ℝ) ^ (3 / 2 : ℝ) * I2 / r₀ ^ 2) * ε ^ 2 := by rw [h3_add, hsq_e]; ring
  calc (∫ x in ball ξ₂ r₀, bubble ε ξ₁ x ^ 5 * bubble ε ξ₂ x) +
          ∫ x in (ball ξ₁ r₀)ᶜ \ ball ξ₂ r₀, bubble ε ξ₁ x ^ 5 * bubble ε ξ₂ x
      ≤ (2 * Real.pi * (3 : ℝ) ^ (3 / 2 : ℝ) / r₀ ^ 2) * ε ^ 2 +
          ((3 : ℝ) ^ (3 / 2 : ℝ) * I2 / r₀ ^ 2) * ε ^ 2 := add_le_add h_ball2 h_far
    _ ≤ ((2 * Real.pi * (3 : ℝ) ^ (3 / 2 : ℝ) + (3 : ℝ) ^ (3 / 2 : ℝ) * I2 + 1) / r₀ ^ 2) *
          ε ^ 2 := by
        have hsum_eq : (2 * Real.pi * (3 : ℝ) ^ (3 / 2 : ℝ) / r₀ ^ 2) * ε ^ 2 +
            ((3 : ℝ) ^ (3 / 2 : ℝ) * I2 / r₀ ^ 2) * ε ^ 2 =
            ((2 * Real.pi * (3 : ℝ) ^ (3 / 2 : ℝ) + (3 : ℝ) ^ (3 / 2 : ℝ) * I2) / r₀ ^ 2) *
              ε ^ 2 := by ring
        rw [hsum_eq]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith) (sq_nonneg r₀)) (sq_nonneg ε)

/-- Complement tail bound `O(ε²)` for a rescaled profile `W` against a separated bubble. -/
theorem integral_compl_rescaled_bubble_abs_le {W : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hW_meas : Measurable W) {M_W : ℝ} (hMW : 0 < M_W)
    (hW_bd : ∀ y, |W y| ≤ M_W * (1 + ‖y‖ ^ 2) ^ (-(5 / 2 : ℝ))) :
    ∃ K_c > 0, ∀ {ε r₀ : ℝ}, 0 < ε → 0 < r₀ → ε ≤ r₀ →
      ∀ {ξ₁ ξ₂ : EuclideanSpace ℝ (Fin 3)}, 2 * r₀ ≤ ‖ξ₁ - ξ₂‖ →
      Integrable (fun x ↦ ε ^ (-(5 / 2 : ℝ)) * W (ε⁻¹ • (x - ξ₁)) * bubble ε ξ₂ x) volume ∧
      ∫ x in (ball ξ₁ r₀)ᶜ, |ε ^ (-(5 / 2 : ℝ)) * W (ε⁻¹ • (x - ξ₁))| * bubble ε ξ₂ x ≤
        (K_c / r₀ ^ 2) * ε ^ 2 := by
  obtain ⟨K_b, hKb, hcompl⟩ := bubble_five_mul_bubble_compl_le
  let cW : ℝ := M_W * (3 : ℝ) ^ (-(5 / 4 : ℝ))
  have hcW : 0 < cW := by dsimp only [cW]; positivity
  refine ⟨cW * K_b, mul_pos hcW hKb, fun {ε r₀} hε hr₀ hεr {ξ₁ ξ₂} hsep ↦ ?_⟩
  obtain ⟨hint_b, hbd_b⟩ := hcompl hε hr₀ hεr hsep
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 3),
      |ε ^ (-(5 / 2 : ℝ)) * W (ε⁻¹ • (x - ξ₁))| * bubble ε ξ₂ x ≤
        cW * (bubble ε ξ₁ x ^ 5 * bubble ε ξ₂ x) := fun x ↦ by
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hε _)]
    have hU5 : (1 + ‖ε⁻¹ • (x - ξ₁)‖ ^ 2) ^ (-(5 / 2 : ℝ)) =
        (3 : ℝ) ^ (-(5 / 4 : ℝ)) * U (ε⁻¹ • (x - ξ₁)) ^ 5 := by
      rw [U_def, mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ (1 / 4 : ℝ)) 5,
        ← Real.rpow_mul (by norm_num), ← mul_assoc, ← Real.rpow_add (by norm_num),
        show -(5 / 4 : ℝ) + 1 / 4 * (5 : ℕ) = 0 by norm_num, Real.rpow_zero, one_mul,
        ← Real.rpow_natCast ((1 + ‖ε⁻¹ • (x - ξ₁)‖ ^ 2) ^ (-(1 / 2 : ℝ))) 5,
        ← Real.rpow_mul (by positivity)]; norm_num
    have hb5 : ε ^ (-(5 / 2 : ℝ)) * U (ε⁻¹ • (x - ξ₁)) ^ 5 = bubble ε ξ₁ x ^ 5 := by
      rw [bubble_def, mul_pow, ← Real.rpow_natCast (ε ^ (-(1 / 2 : ℝ))) 5,
        ← Real.rpow_mul hε.le]; norm_num
    calc ε ^ (-(5 / 2 : ℝ)) * |W (ε⁻¹ • (x - ξ₁))| * bubble ε ξ₂ x
        ≤ ε ^ (-(5 / 2 : ℝ)) * (M_W * (1 + ‖ε⁻¹ • (x - ξ₁)‖ ^ 2) ^ (-(5 / 2 : ℝ))) *
            bubble ε ξ₂ x :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hW_bd _) (by positivity)) (bubble_nonneg hε.le _ _)
      _ = cW * ((ε ^ (-(5 / 2 : ℝ)) * U (ε⁻¹ • (x - ξ₁)) ^ 5) * bubble ε ξ₂ x) := by
          rw [hU5]; dsimp only [cW]; ring
      _ = cW * (bubble ε ξ₁ x ^ 5 * bubble ε ξ₂ x) := by rw [hb5]
  have hm : Measurable (fun x ↦ ε ^ (-(5 / 2 : ℝ)) * W (ε⁻¹ • (x - ξ₁)) * bubble ε ξ₂ x) := by
    have hb_m : Measurable (bubble ε ξ₂) := by
      have : bubble ε ξ₂ = fun x ↦ ε ^ (-(1 / 2 : ℝ)) * U (ε⁻¹ • (x - ξ₂)) :=
        funext (bubble_def ε ξ₂)
      rw [this]; exact measurable_const.mul ((contDiff_U.continuous.measurable).comp (by fun_prop))
    exact (measurable_const.mul (hW_meas.comp (by fun_prop))).mul hb_m
  have hint_W : Integrable (fun x ↦ ε ^ (-(5 / 2 : ℝ)) * W (ε⁻¹ • (x - ξ₁)) * bubble ε ξ₂ x)
      volume :=
    (hint_b.const_mul cW).mono' hm.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bubble_nonneg hε.le _ _)]; exact hpt x)
  refine ⟨hint_W, ?_⟩
  have hmono : ∫ x in (ball ξ₁ r₀)ᶜ, |ε ^ (-(5 / 2 : ℝ)) * W (ε⁻¹ • (x - ξ₁))| * bubble ε ξ₂ x ≤
      ∫ x in (ball ξ₁ r₀)ᶜ, cW * (bubble ε ξ₁ x ^ 5 * bubble ε ξ₂ x) :=
    integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ mul_nonneg (abs_nonneg _) (bubble_nonneg hε.le _ _))
      (hint_b.const_mul cW).integrableOn (ae_of_all _ hpt)
  refine hmono.trans ?_
  rw [integral_const_mul]
  calc cW * ∫ x in (ball ξ₁ r₀)ᶜ, bubble ε ξ₁ x ^ 5 * bubble ε ξ₂ x
      ≤ cW * ((K_b / r₀ ^ 2) * ε ^ 2) := mul_le_mul_of_nonneg_left hbd_b hcW.le
    _ = (cW * K_b / r₀ ^ 2) * ε ^ 2 := by ring

private lemma integral_univ_rescaled_bubble_sub_le {W : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hW_meas : Measurable W) {M_W : ℝ} (hMW : 0 < M_W)
    (hW_bd : ∀ y, |W y| ≤ M_W * (1 + ‖y‖ ^ 2) ^ (-(5 / 2 : ℝ))) :
    ∃ K > 0, ∀ {ε r₀ : ℝ}, 0 < ε → 0 < r₀ → ε ≤ r₀ → r₀ ≤ 1 →
      ∀ {ξ₁ ξ₂ : EuclideanSpace ℝ (Fin 3)}, 2 * r₀ ≤ ‖ξ₁ - ξ₂‖ →
      |(∫ x : EuclideanSpace ℝ (Fin 3),
          ε ^ (-(5 / 2 : ℝ)) * W (ε⁻¹ • (x - ξ₁)) * bubble ε ξ₂ x) -
        ε * (3 : ℝ) ^ (1 / 4 : ℝ) / ‖ξ₁ - ξ₂‖ * ∫ y, W y| ≤
        (K / r₀ ^ 2) * ε ^ 2 := by
  obtain ⟨K_in, hKin, hin⟩ := integral_ball_rescaled_bubble_sub_le hW_meas hMW hW_bd
  obtain ⟨K_c, hKc, hcompl⟩ := integral_compl_rescaled_bubble_abs_le hW_meas hMW hW_bd
  refine ⟨K_in + K_c, add_pos hKin hKc, fun {ε r₀} hε hr₀ hεr hr₀1 {ξ₁ ξ₂} hsep ↦ ?_⟩
  obtain ⟨hint_W, hbd_c⟩ := hcompl hε hr₀ hεr hsep
  have hsplit := (integral_add_compl (s := ball ξ₁ r₀) measurableSet_ball hint_W).symm
  have hc_abs : |∫ x in (ball ξ₁ r₀)ᶜ, ε ^ (-(5 / 2 : ℝ)) * W (ε⁻¹ • (x - ξ₁)) * bubble ε ξ₂ x| ≤
      (K_c / r₀ ^ 2) * ε ^ 2 := by
    refine abs_integral_le_integral_abs.trans ?_
    have heq : (fun x ↦ |ε ^ (-(5 / 2 : ℝ)) * W (ε⁻¹ • (x - ξ₁)) * bubble ε ξ₂ x|) =
        fun x ↦ |ε ^ (-(5 / 2 : ℝ)) * W (ε⁻¹ • (x - ξ₁))| * bubble ε ξ₂ x :=
      funext fun x ↦ by rw [abs_mul, abs_of_nonneg (bubble_nonneg hε.le _ _)]
    rw [heq]; exact hbd_c
  rw [hsplit, show (∫ x in ball ξ₁ r₀, ε ^ (-(5 / 2 : ℝ)) * W (ε⁻¹ • (x - ξ₁)) * bubble ε ξ₂ x) +
        (∫ x in (ball ξ₁ r₀)ᶜ, ε ^ (-(5 / 2 : ℝ)) * W (ε⁻¹ • (x - ξ₁)) * bubble ε ξ₂ x) -
      ε * (3 : ℝ) ^ (1 / 4 : ℝ) / ‖ξ₁ - ξ₂‖ * ∫ y, W y =
      ((∫ x in ball ξ₁ r₀, ε ^ (-(5 / 2 : ℝ)) * W (ε⁻¹ • (x - ξ₁)) * bubble ε ξ₂ x) -
        ε * (3 : ℝ) ^ (1 / 4 : ℝ) / ‖ξ₁ - ξ₂‖ * ∫ y, W y) +
      ∫ x in (ball ξ₁ r₀)ᶜ, ε ^ (-(5 / 2 : ℝ)) * W (ε⁻¹ • (x - ξ₁)) * bubble ε ξ₂ x by ring]
  calc |((∫ x in ball ξ₁ r₀, ε ^ (-(5 / 2 : ℝ)) * W (ε⁻¹ • (x - ξ₁)) * bubble ε ξ₂ x) -
          ε * (3 : ℝ) ^ (1 / 4 : ℝ) / ‖ξ₁ - ξ₂‖ * ∫ y, W y) +
        ∫ x in (ball ξ₁ r₀)ᶜ, ε ^ (-(5 / 2 : ℝ)) * W (ε⁻¹ • (x - ξ₁)) * bubble ε ξ₂ x|
      ≤ (K_in / r₀ ^ 2) * ε ^ 2 + (K_c / r₀ ^ 2) * ε ^ 2 :=
        (abs_add_le _ _).trans (add_le_add (hin hε hr₀ hεr hr₀1 hsep) hc_abs)
    _ = ((K_in + K_c) / r₀ ^ 2) * ε ^ 2 := by ring

/-- Vertex separation and inclusion `ball (ξ_{t,0}, (2k)⁻¹) ⊆ Ω₁` when `|t δ_β| ≤ 1/2`. -/
theorem sep_and_ball_subset_Omega1 {k : ℕ} [NeZero k] (hk : 2 ≤ k) {t β : ℝ}
    (htδ : |t * deltaBeta β| ≤ 1 / 2) :
    (∀ j : Fin k, j ≠ 0 → 2 * (2 * (k : ℝ))⁻¹ ≤ ‖xi k t β 0 - xi k t β j‖) ∧
    ball (xi k t β 0) (2 * (k : ℝ))⁻¹ ⊆ Omega1 k t β := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hsep : ∀ j : Fin k, j ≠ 0 → 2 * (2 * (k : ℝ))⁻¹ ≤ ‖xi k t β 0 - xi k t β j‖ :=
    fun j hj ↦ by
      have hge := xi_dist_ge_two_sqrt_three_div htδ hj.symm
      have h3 : (1 : ℝ) ≤ Real.sqrt 3 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      calc 2 * (2 * (k : ℝ))⁻¹ = 1 / (k : ℝ) := by field_simp [hk_pos.ne']
        _ ≤ 2 * Real.sqrt 3 / (k : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hk_pos.le
        _ ≤ ‖xi k t β 0 - xi k t β j‖ := hge
  refine ⟨hsep, fun x hx ↦ mem_Omega1_iff.mpr fun j hj ↦ ?_⟩
  have hx0 : ‖x - xi k t β 0‖ < (2 * (k : ℝ))⁻¹ := Metric.mem_ball.mp hx
  have htr : ‖xi k t β 0 - xi k t β j‖ ≤ ‖x - xi k t β 0‖ + ‖x - xi k t β j‖ := by
    have h0 := norm_sub_le (xi k t β 0 - x) (xi k t β j - x)
    rw [sub_sub_sub_cancel_right, norm_sub_rev (xi k t β 0) x,
      norm_sub_rev (xi k t β j) x] at h0
    exact h0
  linarith [hsep j hj]

/-- Threshold `β₀ < -√2` ensuring `b δ_β ≤ (2k)⁻¹` for `β ≤ β₀`. -/
theorem exists_beta_small_eps {k : ℕ} (hk : 2 ≤ k) {b : ℝ} (hb : 0 < b) :
    ∃ β₀ < -Real.sqrt 2, ∀ {β : ℝ}, β ≤ β₀ →
      β < -Real.sqrt 2 ∧ b * deltaBeta β ≤ (2 * (k : ℝ))⁻¹ := by
  have hlim := tendsto_deltaBeta_atBot.eventually
    (Iio_mem_nhds (show (0 : ℝ) < (2 * (k : ℝ))⁻¹ / b by positivity))
  rw [Filter.eventually_atBot] at hlim
  obtain ⟨B₁, hB₁⟩ := hlim
  refine ⟨min B₁ (-Real.sqrt 2 - 1),
    lt_of_le_of_lt (min_le_right _ _) (by linarith), fun {β} hβ ↦ ?_⟩
  have hβ_lt : β < -Real.sqrt 2 :=
    lt_of_le_of_lt (hβ.trans (min_le_right _ _)) (by linarith)
  have hlt : deltaBeta β < (2 * (k : ℝ))⁻¹ / b := hB₁ β (hβ.trans (min_le_left _ _))
  exact ⟨hβ_lt, (lt_div_iff₀' hb).mp hlt |>.le⟩

/-- Sharp off-diagonal pairwise bubble expansion (`\ref{P.expansion2}`, L1300–1301):
`\frac{1}{2} ∑_{j ≠ i} ∫_{ℝ³} U_{t,j}⁵ U_{t,i} dx = \mathtt{c}_1 t δ_β + O(δ_β²)` uniformly on
`t ∈ [a, b]`. -/
theorem half_sum_offDiag_Utj_five_mul_Utj_sub_le (k : ℕ) (hk : 2 ≤ k)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ β₀ < -Real.sqrt 2, ∃ C > 0, ∀ {β : ℝ}, β ≤ β₀ → ∀ {t : ℝ}, t ∈ Icc a b →
      |(1 / 2 : ℝ) *
          (∑ j : Fin k, ∑ i ∈ Finset.univ.erase j, ∫ x, Utj k t β j x ^ 5 * Utj k t β i x) -
        c1Const k * t * deltaBeta β| ≤ C * deltaBeta β ^ 2 := by
  let _ : NeZero k := ⟨by omega⟩
  have hb : 0 < b := ha.trans hab
  have hk_pos : (0 : ℝ) < k := by positivity
  let r₀ : ℝ := (2 * (k : ℝ))⁻¹
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; positivity
  have hr₀_le_half : r₀ ≤ 1 / 2 := by
    dsimp only [r₀]; rw [← one_div]
    have hk2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
    exact one_div_le_one_div_of_le two_pos (by linarith)
  obtain ⟨β₀, hβ₀_lt, hβ₀⟩ := exists_beta_small_eps hk hb
  have hW_meas : Measurable (fun y : EuclideanSpace ℝ (Fin 3) ↦ U y ^ 5) :=
    (contDiff_U.continuous.measurable).pow_const 5
  have hW_bd : ∀ y : EuclideanSpace ℝ (Fin 3),
      |U y ^ 5| ≤ (3 : ℝ) ^ (5 / 4 : ℝ) * (1 + ‖y‖ ^ 2) ^ (-(5 / 2 : ℝ)) := fun y ↦ by
    rw [abs_of_pos (pow_pos (U_pos y) 5), U_def, mul_pow,
      ← Real.rpow_natCast ((3 : ℝ) ^ (1 / 4 : ℝ)) 5, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast ((1 + ‖y‖ ^ 2) ^ (-(1 / 2 : ℝ))) 5,
      ← Real.rpow_mul (by positivity)]; norm_num
  obtain ⟨K_u, hKu, huniv⟩ :=
    integral_univ_rescaled_bubble_sub_le hW_meas (by positivity) hW_bd
  let C_pair : ℝ := K_u / r₀ ^ 2 * b ^ 2 + 4 * Real.sqrt 3 * Real.pi * (k : ℝ) * b ^ 3
  refine ⟨β₀, hβ₀_lt, (k : ℝ) ^ 2 * C_pair + 1, by dsimp only [C_pair]; positivity,
    fun {β} hβ_le {t} ht ↦ ?_⟩
  obtain ⟨hβ, hbδ⟩ := hβ₀ hβ_le
  have ht0 : 0 < t := ha.trans_le ht.1
  have hδ0 : 0 < deltaBeta β := deltaBeta_pos hβ
  let ε : ℝ := t * deltaBeta β
  have hε_pos : 0 < ε := mul_pos ht0 hδ0
  have hε_r₀ : ε ≤ r₀ := (mul_le_mul_of_nonneg_right ht.2 hδ0.le).trans hbδ
  have htδ_half : |t * deltaBeta β| ≤ 1 / 2 := by
    rw [abs_of_pos hε_pos]; exact hε_r₀.trans hr₀_le_half
  obtain ⟨hsep, _⟩ := sep_and_ball_subset_Omega1 hk htδ_half
  have h_rot_sum :
      (∑ j : Fin k, ∑ i ∈ Finset.univ.erase j, ∫ x, Utj k t β j x ^ 5 * Utj k t β i x) =
      (k : ℝ) * ∑ l ∈ Finset.univ.erase (0 : Fin k), ∫ x, Utj k t β 0 x ^ 5 * Utj k t β l x := by
    let aStep : Fin k := ⟨1 % k, Nat.mod_lt 1 (by omega)⟩
    have h_one_step : ∀ j₁ j₂ : Fin k,
        (∫ x, Utj k t β j₁ x ^ 5 * Utj k t β j₂ x) =
          ∫ x, Utj k t β (j₁ - aStep) x ^ 5 * Utj k t β (j₂ - aStep) x := fun j₁ j₂ ↦ by
      let R1 := rot (2 * Real.pi / k)
      rw [← R1.measurePreserving.integral_comp R1.toHomeomorph.measurableEmbedding
        (fun x ↦ Utj k t β j₁ x ^ 5 * Utj k t β j₂ x)]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only [Function.comp_apply, R1]
        rw [Utj_rot_eq (by omega), Utj_rot_eq (by omega)])
    have h_iter : ∀ (m : ℕ) (j₁ j₂ : Fin k),
        (∫ x, Utj k t β j₁ x ^ 5 * Utj k t β j₂ x) =
          ∫ x, Utj k t β (j₁ - m • aStep) x ^ 5 * Utj k t β (j₂ - m • aStep) x := by
      intro m; induction m with
      | zero => intro j₁ j₂; simp
      | succ m ih =>
        intro j₁ j₂
        rw [ih j₁ j₂, h_one_step]
        simp only [succ_nsmul, sub_sub]
    have hj_eq : ∀ j : Fin k,
        (∑ i ∈ Finset.univ.erase j, ∫ x, Utj k t β j x ^ 5 * Utj k t β i x) =
          ∑ l ∈ Finset.univ.erase (0 : Fin k), ∫ x, Utj k t β 0 x ^ 5 * Utj k t β l x := fun j ↦ by
      refine Finset.sum_bij (fun i _ ↦ i - j) ?_ ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (Finset.mem_erase.mp hi).1, Finset.mem_univ _⟩
      · intro i₁ _ i₂ _ h; exact sub_left_inj.mp h
      · intro l hl
        exact ⟨l + j, Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp hl).1 (by simpa using congrArg (· - j) h),
            Finset.mem_univ _⟩, add_sub_cancel_right l j⟩
      · intro i _
        have h_smul_val : ∀ m : ℕ, (m • aStep).val = m % k := fun m ↦ by
          induction m with
          | zero => simp
          | succ m ih =>
            rw [succ_nsmul, Fin.val_add, ih]
            simp only [aStep, Nat.mod_eq_of_lt (by omega : 1 < k), Nat.mod_add_mod]
        have hja : j.val • aStep = j :=
          Fin.ext ((h_smul_val j.val).trans (Nat.mod_eq_of_lt j.isLt))
        simpa only [hja, sub_self] using h_iter j.val j i
    rw [Finset.sum_congr rfl fun j _ ↦ hj_eq j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have h3_mul : (3 : ℝ) ^ (1 / 4 : ℝ) * (4 * (3 : ℝ) ^ (1 / 4 : ℝ) * Real.pi) =
      4 * Real.sqrt 3 * Real.pi := by
    have : (3 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt 3 := by
      rw [← Real.rpow_add (by norm_num), Real.sqrt_eq_rpow]; norm_num
    linear_combination 4 * Real.pi * this
  have h_each : ∀ l ∈ Finset.univ.erase (0 : Fin k),
      |(∫ x, Utj k t β 0 x ^ 5 * Utj k t β l x) -
        4 * Real.sqrt 3 * Real.pi * ε * (Real.sqrt 2)⁻¹ *
          (1 - Real.cos (2 * Real.pi * (l : ℕ) / (k : ℝ))) ^ (-(1 / 2 : ℝ))| ≤
        C_pair * deltaBeta β ^ 2 := fun l hl ↦ by
    have hl0 : l ≠ 0 := (Finset.mem_erase.mp hl).1
    have h_u := huniv hε_pos hr₀_pos hε_r₀ (hr₀_le_half.trans (by norm_num)) (hsep l hl0)
    have h_lhs_eq : (∫ x, ε ^ (-(5 / 2 : ℝ)) * U (ε⁻¹ • (x - xi k t β 0)) ^ 5 *
        bubble ε (xi k t β l) x) = ∫ x, Utj k t β 0 x ^ 5 * Utj k t β l x :=
      integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only
        have h0 : Utj k t β 0 x = bubble ε (xi k t β 0) x := Utj_def k t β 0 x
        have hl' : Utj k t β l x = bubble ε (xi k t β l) x := Utj_def k t β l x
        rw [h0, hl', bubble_def ε (xi k t β 0), mul_pow,
          ← Real.rpow_natCast (ε ^ (-(1 / 2 : ℝ))) 5, ← Real.rpow_mul hε_pos.le]
        norm_num)
    rw [h_lhs_eq, integral_U_pow_five_eq,
      show ε * (3 : ℝ) ^ (1 / 4 : ℝ) / ‖xi k t β 0 - xi k t β l‖ *
          (4 * (3 : ℝ) ^ (1 / 4 : ℝ) * Real.pi) =
        4 * Real.sqrt 3 * Real.pi * ε * ‖xi k t β 0 - xi k t β l‖⁻¹ by
        rw [div_eq_mul_inv]; linear_combination ε * ‖xi k t β 0 - xi k t β l‖⁻¹ * h3_mul] at h_u
    have h_inv := inv_norm_xi_zero_sub_sub_le hk htδ_half hl0
    have h_eps_le : ε ≤ b * deltaBeta β := mul_le_mul_of_nonneg_right ht.2 hδ0.le
    have h_eps2 : ε ^ 2 ≤ b ^ 2 * deltaBeta β ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hε_pos.le h_eps_le 2
    have h_eps3 : ε * (t * deltaBeta β) ^ 2 ≤ b ^ 3 * deltaBeta β ^ 3 := by
      have h_eq3 : ε * (t * deltaBeta β) ^ 2 = ε ^ 3 := by dsimp only [ε]; ring
      rw [h_eq3, ← mul_pow]; exact pow_le_pow_left₀ hε_pos.le h_eps_le 3
    have hδ3_le : deltaBeta β ^ 3 ≤ deltaBeta β ^ 2 := by
      have hδ1 : deltaBeta β ≤ 1 :=
        (deltaBeta_lt_exp_neg_two hβ).le.trans (Real.exp_le_one_iff.mpr (by norm_num))
      nlinarith [sq_nonneg (deltaBeta β)]
    have h_2 : |4 * Real.sqrt 3 * Real.pi * ε * ‖xi k t β 0 - xi k t β l‖⁻¹ -
        4 * Real.sqrt 3 * Real.pi * ε * (Real.sqrt 2)⁻¹ *
          (1 - Real.cos (2 * Real.pi * (l : ℕ) / (k : ℝ))) ^ (-(1 / 2 : ℝ))| ≤
        4 * Real.sqrt 3 * Real.pi * (k : ℝ) * b ^ 3 * deltaBeta β ^ 2 := by
      rw [show 4 * Real.sqrt 3 * Real.pi * ε * (Real.sqrt 2)⁻¹ *
            (1 - Real.cos (2 * Real.pi * (l : ℕ) / (k : ℝ))) ^ (-(1 / 2 : ℝ)) =
          4 * Real.sqrt 3 * Real.pi * ε *
            ((Real.sqrt 2)⁻¹ *
              (1 - Real.cos (2 * Real.pi * (l : ℕ) / (k : ℝ))) ^ (-(1 / 2 : ℝ))) by ring,
        ← mul_sub, abs_mul, abs_of_pos (by positivity)]
      calc 4 * Real.sqrt 3 * Real.pi * ε *
              |‖xi k t β 0 - xi k t β l‖⁻¹ -
                (Real.sqrt 2)⁻¹ *
                  (1 - Real.cos (2 * Real.pi * (l : ℕ) / (k : ℝ))) ^ (-(1 / 2 : ℝ))|
          ≤ 4 * Real.sqrt 3 * Real.pi * ε * ((k : ℝ) * (t * deltaBeta β) ^ 2) :=
            mul_le_mul_of_nonneg_left h_inv (by positivity)
        _ = 4 * Real.sqrt 3 * Real.pi * (k : ℝ) * (ε * (t * deltaBeta β) ^ 2) := by ring
        _ ≤ 4 * Real.sqrt 3 * Real.pi * (k : ℝ) * (b ^ 3 * deltaBeta β ^ 3) :=
            mul_le_mul_of_nonneg_left h_eps3 (by positivity)
        _ ≤ 4 * Real.sqrt 3 * Real.pi * (k : ℝ) * (b ^ 3 * deltaBeta β ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hδ3_le (by positivity)) (by positivity)
        _ = 4 * Real.sqrt 3 * Real.pi * (k : ℝ) * b ^ 3 * deltaBeta β ^ 2 := by ring
    calc |(∫ x, Utj k t β 0 x ^ 5 * Utj k t β l x) -
            4 * Real.sqrt 3 * Real.pi * ε * (Real.sqrt 2)⁻¹ *
              (1 - Real.cos (2 * Real.pi * (l : ℕ) / (k : ℝ))) ^ (-(1 / 2 : ℝ))|
        ≤ (K_u / r₀ ^ 2) * ε ^ 2 +
            4 * Real.sqrt 3 * Real.pi * (k : ℝ) * b ^ 3 * deltaBeta β ^ 2 :=
          (abs_sub_le _ _ _).trans (add_le_add h_u h_2)
      _ ≤ (K_u / r₀ ^ 2) * (b ^ 2 * deltaBeta β ^ 2) +
            4 * Real.sqrt 3 * Real.pi * (k : ℝ) * b ^ 3 * deltaBeta β ^ 2 := by gcongr
      _ = C_pair * deltaBeta β ^ 2 := by dsimp only [C_pair]; ring
  have hc1_rew : c1Const k * t * deltaBeta β =
      (1 / 2 : ℝ) * (k : ℝ) *
        ∑ l ∈ Finset.univ.erase (0 : Fin k),
          4 * Real.sqrt 3 * Real.pi * ε * (Real.sqrt 2)⁻¹ *
            (1 - Real.cos (2 * Real.pi * (l : ℕ) / (k : ℝ))) ^ (-(1 / 2 : ℝ)) := by
    have hs6 : 2 * Real.sqrt 3 * (Real.sqrt 2)⁻¹ = Real.sqrt 6 :=
      calc 2 * Real.sqrt 3 * (Real.sqrt 2)⁻¹
          = (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt 3 * (Real.sqrt 2)⁻¹ := by
              rw [Real.mul_self_sqrt two_pos.le]
        _ = Real.sqrt 2 * Real.sqrt 3 * (Real.sqrt 2 * (Real.sqrt 2)⁻¹) := by ring
        _ = Real.sqrt 6 := by
              rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr two_pos).ne', mul_one,
                ← Real.sqrt_mul two_pos.le]
              norm_num
    rw [c1Const_eq_sum_erase_zero, ← hs6]
    dsimp only [ε]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [h_rot_sum, hc1_rew, ← mul_assoc, ← mul_sub, ← Finset.sum_sub_distrib,
    abs_mul, abs_of_pos (by positivity : 0 < (1 / 2 : ℝ) * k)]
  have hsum_bd : |∑ l ∈ Finset.univ.erase (0 : Fin k),
        ((∫ x, Utj k t β 0 x ^ 5 * Utj k t β l x) -
          4 * Real.sqrt 3 * Real.pi * ε * (Real.sqrt 2)⁻¹ *
            (1 - Real.cos (2 * Real.pi * (l : ℕ) / (k : ℝ))) ^ (-(1 / 2 : ℝ)))| ≤
      (k : ℝ) * (C_pair * deltaBeta β ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun l hl ↦ h_each l hl).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by dsimp only [C_pair]; positivity)
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
  calc (1 / 2 : ℝ) * (k : ℝ) * |∑ l ∈ Finset.univ.erase (0 : Fin k),
          ((∫ x, Utj k t β 0 x ^ 5 * Utj k t β l x) -
            4 * Real.sqrt 3 * Real.pi * ε * (Real.sqrt 2)⁻¹ *
              (1 - Real.cos (2 * Real.pi * (l : ℕ) / (k : ℝ))) ^ (-(1 / 2 : ℝ)))|
      ≤ (1 / 2 : ℝ) * (k : ℝ) * ((k : ℝ) * (C_pair * deltaBeta β ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum_bd (by positivity)
    _ ≤ ((k : ℝ) ^ 2 * C_pair + 1) * deltaBeta β ^ 2 := by
        nlinarith [sq_nonneg (deltaBeta β), show 0 ≤ (k : ℝ) ^ 2 * C_pair by
          dsimp only [C_pair]; positivity]

end Papers.arxiv_2411_07951
