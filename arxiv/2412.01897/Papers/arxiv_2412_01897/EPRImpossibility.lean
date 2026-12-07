module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Gallego, "Hilbert space separability
   and the Einstein-Podolsky-Rosen state", arXiv:2412.01897 (v1),
   https://arxiv.org/abs/2412.01897. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01897.Defs

import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Impossibility of the Einstein-Podolsky-Rosen State in Halvorson-Type Tensor Representations

This module formalizes Section 2 (`main.tex:122-230`) of `arXiv:2412.01897v1`, using standard
Lean axioms:

* **Lemma 3 (`main.tex:125, 147-182`)**: all four faithful formulations of directional eigenvector
  exclusion (one-parameter-family ray exclusion from a simultaneous position eigenbasis under the
  convention of `main.tex:125, 151, 164`, ray exclusion from a single position eigenbasis with
  `a ≠ 0`, single momentum-operator exclusion from a simultaneous position eigenbasis with
  `b ≠ 0`, and single-operator irrationality exclusion for `Irrational (a * b / (2 * π))`),
  together with non-parallel directional generalizations (`sin (θ' - θ) ≠ 0`).
* **Single-operator sharpness and antiparallel counterexample (`main.tex:147-149, 182`)**:
  single-operator hypothesis-sharpness remarks on Halvorson's `positionWeyl` and `momentumWeyl`
  for the `b ≠ 0` and `a ≠ 0` guards (`sharpness_positionWeyl_zero_momentum_param`,
  `sharpness_momentumWeyl_zero_position_param`), together with an explicit compiling
  counterexample on `positionWeyl` showing why `sin (θ' - θ) ≠ 0` (excluding antiparallel
  `θ' = θ + π`) is necessary in `main.tex:182` (`counterexample_antiparallel_angles`).
* **Theorem 2 (`thm:epr`, `main.tex:138-141, 184-227`)**: explicit WLOG phase-shift reduction to
  `x = p = 0`, product-operator eigenvalue identity Eq. (2) (`main.tex:186`), orthogonal-direction
  CCR braiding implication Eq. (3) (`main.tex:195`), product-basis `HasSum` expansion Eq. (4)
  (`main.tex:206`), countable-`K_A` projection step, and the main EPR impossibility theorems for
  both `θ : ℝ` and `θ ∈ Set.Icc 0 (2 * Real.pi)` (as well as the symmetric `W_B` version).
* **Intended-domain non-vacuity and sharpness (`main.tex:66, 123, 138`)**: concrete bipartite
  Halvorson instantiation, local `Q_A, P_B` joint unit eigenstate on
  `positionWeyl ⊗ momentumWeyl`, and rotated non-bipartite realization of simultaneous `x_1 + x_2`
  and `p_1 - p_2` dispersion-free eigenstates on `ℓ²(ℝ) ⊗ ℓ²(ℝ)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.01897v1`):
* `main.tex:125, 147-181`: `no_momentum_ray_eigenvector_of_simultaneous_position_basis`,
  `no_momentum_ray_eigenvector_of_position_basis`,
  `no_momentum_eigenvector_of_simultaneous_position_basis`,
  `no_momentum_eigenvector_of_position_basis_irrational`,
  `sharpness_positionWeyl_zero_momentum_param`, `sharpness_momentumWeyl_zero_position_param`.
* `main.tex:182`: `no_ray_eigenvector_of_angle_basis`,
  `no_ray_eigenvector_of_scaled_angle_basis`,
  `no_angle_eigenvector_of_simultaneous_angle_basis`,
  `no_angle_eigenvector_of_angle_basis_irrational`,
  `counterexample_antiparallel_angles`.
* `main.tex:185`: `phaseShiftWeyl`, `isEPRStateAt_phaseShiftWeyl_left`.
* `main.tex:186-226`: `epr_combined_product_eigenvalue`, `epr_combined_eigenvalue`,
  `weyl_orthogonal_matrix_coeff_eq`, `epr_productBasis_hasSum`, `epr_countable_support_step`,
  `no_epr_state_zero`.
* `main.tex:138-141`: `no_epr_state_of_hasEigenvectorBasis`, `no_epr_state`,
  `no_epr_state_right_of_hasEigenvectorBasis`, `no_epr_state_right`.
* `main.tex:66, 123`: `halvorson_bipartite_no_epr_state`,
  `halvorson_position_momentum_no_epr_state`, `halvorson_momentum_bipartite_no_epr_state`,
  `exists_local_position_momentum_joint_eigenstate`, `exists_nonbipartite_epr_state`.

## Formalization Notes

* `main.tex:182` states "for any different angle `θ'`" after mentioning "non-parallel directions",
  omitting the non-collinearity guard `sin (θ' - θ) ≠ 0` (`θ' ≠ θ + π`), witnessed here by
  `counterexample_antiparallel_angles`.
-/

public section
noncomputable section

namespace Papers.arxiv_2412_01897

open InnerProductSpace
open scoped InnerProductSpace ComplexConjugate

/-! ### Symplectic Transformations and Phase Shifts of Weyl Representations -/

section WeylTransforms

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma norm_exp_I_mul (t : ℝ) : ‖Complex.exp (Complex.I * t)‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I t

private lemma smul_mem_unitary {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    {c : ℂ} (hc : ‖c‖ = 1) : c • U ∈ unitary (H →L[ℂ] H) := by
  rw [Unitary.mem_iff] at hU ⊢
  have hcc : star c * c = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hc, Complex.ofReal_one, one_pow]
  have hcc' : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hc, Complex.ofReal_one, one_pow]
  refine ⟨?_, ?_⟩
  · rw [star_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hcc, hU.1, one_smul]
  · rw [star_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hcc', hU.2, one_smul]

/-- Area-preserving linear symplectic change of coordinates on a Weyl representation:
given `u, v : ℝ × ℝ` with `u.1 * v.2 - u.2 * v.1 = 1`,
`(a, b) ↦ W (a * u.1 + b * v.1, a * u.2 + b * v.2)` is again a unitary Weyl CCR representation. -/
def symplecticTransformWeyl (W : WeylRepresentation H) (u v : ℝ × ℝ)
    (hdet : u.1 * v.2 - u.2 * v.1 = 1) : WeylRepresentation H where
  toFun p := W (p.1 * u.1 + p.2 * v.1, p.1 * u.2 + p.2 * v.2)
  unitary_toFun a b := W.mem_unitary _ _
  ccr a₁ a₂ b₁ b₂ := by
    rw [W.ccr_apply]
    have hform : (a₁ * u.1 + a₂ * v.1) * (b₁ * u.2 + b₂ * v.2) -
        (a₁ * u.2 + a₂ * v.2) * (b₁ * u.1 + b₂ * v.1) = a₁ * b₂ - a₂ * b₁ := by
      linear_combination (a₁ * b₂ - a₂ * b₁) * hdet
    have hform_c : (((a₁ * u.1 + a₂ * v.1 : ℝ) : ℂ) * (b₁ * u.2 + b₂ * v.2 : ℝ) -
        (a₁ * u.2 + a₂ * v.2 : ℝ) * (b₁ * u.1 + b₂ * v.1 : ℝ)) = (a₁ : ℂ) * b₂ - a₂ * b₁ := by
      exact_mod_cast hform
    have hadd₁ :
        (a₁ * u.1 + a₂ * v.1) + (b₁ * u.1 + b₂ * v.1) = (a₁ + b₁) * u.1 + (a₂ + b₂) * v.1 := by
      ring
    have hadd₂ :
        (a₁ * u.2 + a₂ * v.2) + (b₁ * u.2 + b₂ * v.2) = (a₁ + b₁) * u.2 + (a₂ + b₂) * v.2 := by
      ring
    rw [hform_c, hadd₁, hadd₂]

theorem symplecticTransformWeyl_def (W : WeylRepresentation H) (u v : ℝ × ℝ)
    (hdet : u.1 * v.2 - u.2 * v.1 = 1) :
    ⇑(symplecticTransformWeyl W u v hdet) =
      fun p : ℝ × ℝ ↦ W (p.1 * u.1 + p.2 * v.1, p.1 * u.2 + p.2 * v.2) := by
  rw [← WeylRepresentation.toFun_eq_coe]; rfl

@[simp]
theorem symplecticTransformWeyl_apply (W : WeylRepresentation H) (u v : ℝ × ℝ)
    (hdet : u.1 * v.2 - u.2 * v.1 = 1) (p : ℝ × ℝ) :
    symplecticTransformWeyl W u v hdet p =
      W (p.1 * u.1 + p.2 * v.1, p.1 * u.2 + p.2 * v.2) :=
  congrFun (symplecticTransformWeyl_def W u v hdet) p

/-- Phase-shifted Weyl representation `W' (a, b) = exp (-I * (a * x + b * p)) • W (a, b)`,
preserving unitarity, the CCRs, and all eigenvector bases while shifting `(x, p)` eigenvalues to
`(0, 0)`. -/
def phaseShiftWeyl (W : WeylRepresentation H) (x p : ℝ) : WeylRepresentation H where
  toFun q := Complex.exp (-(Complex.I * ((q.1 : ℂ) * x + (q.2 : ℂ) * p))) • W q
  unitary_toFun a b := by
    refine smul_mem_unitary (W.mem_unitary a b) ?_
    have hnorm : ‖Complex.exp (-(Complex.I * ((a : ℂ) * x + (b : ℂ) * p)))‖ =
        ‖Complex.exp (Complex.I * (-(a * x + b * p) : ℝ))‖ := by
      congr 2; push_cast; ring
    rw [hnorm]; exact norm_exp_I_mul _
  ccr a₁ a₂ b₁ b₂ := by
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, W.ccr_apply]
    congr 1
    rw [← mul_assoc, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring

theorem phaseShiftWeyl_def (W : WeylRepresentation H) (x p : ℝ) :
    ⇑(phaseShiftWeyl W x p) = fun q : ℝ × ℝ ↦
      Complex.exp (-(Complex.I * ((q.1 : ℂ) * x + (q.2 : ℂ) * p))) • W q := by
  rw [← WeylRepresentation.toFun_eq_coe]; rfl

@[simp]
theorem phaseShiftWeyl_apply (W : WeylRepresentation H) (x p : ℝ) (q : ℝ × ℝ) :
    phaseShiftWeyl W x p q =
      Complex.exp (-(Complex.I * ((q.1 : ℂ) * x + (q.2 : ℂ) * p))) • W q :=
  congrFun (phaseShiftWeyl_def W x p) q

/-- Point-reflected Weyl representation `negWeyl W (a, b) = W (-a, -b)`. -/
def negWeyl (W : WeylRepresentation H) : WeylRepresentation H :=
  symplecticTransformWeyl W (-1, 0) (0, -1) (by ring)

@[simp]
theorem negWeyl_apply (W : WeylRepresentation H) (q : ℝ × ℝ) :
    negWeyl W q = W (-q.1, -q.2) := by
  rw [negWeyl, symplecticTransformWeyl_apply]; congr 1; ext <;> ring

theorem negWeyl_def (W : WeylRepresentation H) :
    ⇑(negWeyl W) = fun q : ℝ × ℝ ↦ W (-q.1, -q.2) :=
  funext (negWeyl_apply W)

omit [CompleteSpace H] in
private lemma hasEigenvectorBasis_smul_iff {T : H →L[ℂ] H} {c : ℂ} (hc : c ≠ 0) :
    HasEigenvectorBasis (c • T) ↔ HasEigenvectorBasis T := by
  simp only [hasEigenvectorBasis_iff]
  refine ⟨fun ⟨s, ho, hd, he⟩ ↦ ⟨s, ho, hd, fun v hv ↦ ?_⟩,
    fun ⟨s, ho, hd, he⟩ ↦ ⟨s, ho, hd, fun v hv ↦ ?_⟩⟩
  · obtain ⟨μ, hμ⟩ := he v hv
    refine ⟨c⁻¹ * μ, ?_⟩
    have hsm : T v = c⁻¹ • ((c • T) v) := by
      rw [smul_apply, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [hsm, hμ, smul_smul]
  · obtain ⟨μ, hμ⟩ := he v hv
    exact ⟨c * μ, by rw [smul_apply, hμ, smul_smul]⟩

/-- Phase shifting a Weyl representation preserves `HasEigenvectorBasis` at every point `(a, b)`. -/
theorem hasEigenvectorBasis_phaseShiftWeyl (W : WeylRepresentation H) (x p : ℝ) (q : ℝ × ℝ) :
    HasEigenvectorBasis (phaseShiftWeyl W x p q) ↔ HasEigenvectorBasis (W q) := by
  rw [phaseShiftWeyl_apply]; exact hasEigenvectorBasis_smul_iff (Complex.exp_ne_zero _)

end WeylTransforms

/-! ### Directional Eigenvector Exclusion (Lemma 3 and Non-Parallel Generalizations) -/

section LemmaThree

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Generalized non-parallel ray exclusion with arbitrary nonzero scale `r ≠ 0`: if
`W (r * cos θ, r * sin θ)` admits an eigenvector Hilbert basis and `sin (θ' - θ) ≠ 0`, then no
nonzero vector is a simultaneous eigenvector of the ray
`fun r' : ℝ ↦ W (r' * cos θ', r' * sin θ')`. -/
theorem no_ray_eigenvector_of_scaled_angle_basis (W : WeylRepresentation H) {r θ θ' : ℝ}
    (hr : r ≠ 0) (hbasis : HasEigenvectorBasis (W (r * Real.cos θ, r * Real.sin θ)))
    (hsin : Real.sin (θ' - θ) ≠ 0) :
    ∀ ψ : H, ψ ≠ 0 →
      ¬ (∀ r' : ℝ, ∃ μ : ℂ, W (r' * Real.cos θ', r' * Real.sin θ') ψ = μ • ψ) := by
  let c : ℝ := (r * Real.sin (θ' - θ))⁻¹
  let u : ℝ × ℝ := (r * Real.cos θ, r * Real.sin θ)
  let v : ℝ × ℝ := (c * Real.cos θ', c * Real.sin θ')
  have hdet : u.1 * v.2 - u.2 * v.1 = 1 := by
    have hsub : Real.cos θ * Real.sin θ' - Real.sin θ * Real.cos θ' = Real.sin (θ' - θ) := by
      rw [Real.sin_sub]; ring
    calc u.1 * v.2 - u.2 * v.1
        = (r * (Real.cos θ * Real.sin θ' - Real.sin θ * Real.cos θ')) * c := by
          simp only [u, v]; ring
      _ = (r * Real.sin (θ' - θ)) * (r * Real.sin (θ' - θ))⁻¹ := by rw [hsub]
      _ = 1 := mul_inv_cancel₀ (mul_ne_zero hr hsin)
  let W' : WeylRepresentation H := symplecticTransformWeyl W u v hdet
  have hbasis' : HasEigenvectorBasis (W' (Real.cos 0, Real.sin 0)) := by
    simpa [W', u, Real.cos_zero, Real.sin_zero] using hbasis
  have hsin' : Real.sin (Real.pi / 2 - 0) ≠ 0 := by simp
  intro ψ hψ hsim
  refine W'.no_simultaneous_eigenvector_of_hasEigenvectorBasis hbasis' hsin' ψ hψ fun s ↦ ?_
  have hs : W' (s * Real.cos (Real.pi / 2), s * Real.sin (Real.pi / 2)) =
      W ((s * c) * Real.cos θ', (s * c) * Real.sin θ') := by
    simp only [W', symplecticTransformWeyl_apply, Real.cos_pi_div_two, Real.sin_pi_div_two,
      mul_zero, zero_mul, zero_add, mul_one, v]; ring_nf
  rw [hs]; exact hsim (s * c)

/-- Single-operator position-basis ray exclusion: if a position Weyl operator `W (a, 0)` with
`a ≠ 0` admits an eigenvector Hilbert basis, then no nonzero vector is a simultaneous eigenvector
of the momentum Weyl family `fun b : ℝ ↦ W (0, b)`. -/
theorem no_momentum_ray_eigenvector_of_position_basis (W : WeylRepresentation H) {a : ℝ}
    (ha : a ≠ 0) (hbasis : HasEigenvectorBasis (W (a, 0))) :
    ∀ ψ : H, ψ ≠ 0 → ¬ (∀ b : ℝ, ∃ μ : ℂ, W (0, b) ψ = μ • ψ) := by
  have hbasis' : HasEigenvectorBasis (W (a * Real.cos 0, a * Real.sin 0)) := by
    simpa [Real.cos_zero, Real.sin_zero] using hbasis
  have hsin : Real.sin (Real.pi / 2 - 0) ≠ 0 := by simp
  intro ψ hψ hsim
  refine no_ray_eigenvector_of_scaled_angle_basis W ha hbasis' hsin ψ hψ fun r' ↦ ?_
  simpa [Real.cos_pi_div_two, Real.sin_pi_div_two] using hsim r'

/-- Simultaneous position-basis ray exclusion: if the one-parameter position Weyl family
`fun a : ℝ ↦ W (a, 0)` admits a simultaneous eigenvector Hilbert basis, then no nonzero vector is
a simultaneous eigenvector of the one-parameter momentum Weyl family `fun b : ℝ ↦ W (0, b)`. -/
theorem no_momentum_ray_eigenvector_of_simultaneous_position_basis (W : WeylRepresentation H)
    (hbasis : HasSimultaneousEigenvectorBasis (fun a : ℝ ↦ W (a, 0))) :
    ∀ ψ : H, ψ ≠ 0 → ¬ (∀ b : ℝ, ∃ μ : ℂ, W (0, b) ψ = μ • ψ) :=
  no_momentum_ray_eigenvector_of_position_basis W one_ne_zero (hbasis.hasEigenvectorBasis 1)

/-- Single-momentum-operator exclusion from a simultaneous position basis: if
`fun a : ℝ ↦ W (a, 0)` admits a simultaneous eigenvector Hilbert basis, then for every `b ≠ 0`,
`W (0, b)` admits no nonzero eigenvectors. -/
theorem no_momentum_eigenvector_of_simultaneous_position_basis (W : WeylRepresentation H)
    (hbasis : HasSimultaneousEigenvectorBasis (fun a : ℝ ↦ W (a, 0))) {b : ℝ} (hb : b ≠ 0) :
    ∀ (ψ : H) (μ : ℂ), ψ ≠ 0 → W (0, b) ψ ≠ μ • ψ := by
  have hbasis' :
      HasSimultaneousEigenvectorBasis (fun r : ℝ ↦ W (r * Real.cos 0, r * Real.sin 0)) := by
    simpa [Real.cos_zero, Real.sin_zero] using hbasis
  have hsin : Real.sin (Real.pi / 2 - 0) ≠ 0 := by simp
  simpa [Real.cos_pi_div_two, Real.sin_pi_div_two] using
    W.no_eigenvector_of_hasSimultaneousEigenvectorBasis hbasis' hsin hb

/-- Irrational-parameter position-momentum eigenvector exclusion: if a single `W (a, 0)` admits an
eigenvector Hilbert basis and `a * b / (2 * π)` is irrational, then `W (0, b)` admits no nonzero
eigenvectors. -/
theorem no_momentum_eigenvector_of_position_basis_irrational (W : WeylRepresentation H) {a b : ℝ}
    (hbasis : HasEigenvectorBasis (W (a, 0))) (hirr : Irrational (a * b / (2 * Real.pi))) :
    ∀ (ψ : H) (μ : ℂ), ψ ≠ 0 → W (0, b) ψ ≠ μ • ψ := by
  have hbraid :
      W (a, 0) * W (0, b) = Complex.exp (Complex.I * ((a : ℂ) * b)) • (W (0, b) * W (a, 0)) := by
    simpa using W.mul_apply_comm a 0 0 b
  have hζ : ∀ k : ℕ, 0 < k → (Complex.exp (Complex.I * ((a : ℂ) * b))) ^ k ≠ 1 := by
    intro k hk hpow
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at hpow
    obtain ⟨n, hn⟩ := hpow
    have him := congrArg Complex.im hn
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
      Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im, Complex.ofReal_re, one_mul,
      zero_add, Complex.intCast_im, Complex.intCast_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat] at him
    have him' : (k : ℝ) * (a * b) = (n : ℝ) * (2 * Real.pi) := by linear_combination him
    have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity [Real.pi_pos]
    have hrat : a * b / (2 * Real.pi) = ((n : ℤ) : ℝ) / ((k : ℤ) : ℝ) := by
      rw [div_eq_div_iff hpi_ne (by exact_mod_cast hk.ne')]; push_cast; linarith
    exact hirr.ne_rational n k hrat
  exact ContinuousLinearMap.no_eigenvector_of_braiding
    (W.mem_unitary a 0) (W.mem_unitary 0 b) hbraid hζ hbasis

/-- Non-parallel directional ray exclusion: if `W (cos θ, sin θ)` admits an eigenvector Hilbert
basis and `sin (θ' - θ) ≠ 0`, then no nonzero vector is a simultaneous eigenvector of the ray
`fun r' : ℝ ↦ W (r' * cos θ', r' * sin θ')`. -/
theorem no_ray_eigenvector_of_angle_basis (W : WeylRepresentation H) {θ θ' : ℝ}
    (hbasis : HasEigenvectorBasis (W (Real.cos θ, Real.sin θ)))
    (hsin : Real.sin (θ' - θ) ≠ 0) :
    ∀ ψ : H, ψ ≠ 0 →
      ¬ (∀ r' : ℝ, ∃ μ : ℂ, W (r' * Real.cos θ', r' * Real.sin θ') ψ = μ • ψ) :=
  W.no_simultaneous_eigenvector_of_hasEigenvectorBasis hbasis hsin

/-- Non-parallel simultaneous directional exclusion: if `fun r : ℝ ↦ W (r * cos θ, r * sin θ)`
admits a simultaneous eigenvector Hilbert basis, `sin (θ' - θ) ≠ 0`, and `r' ≠ 0`, then
`W (r' * cos θ', r' * sin θ')` admits no nonzero eigenvectors. -/
theorem no_angle_eigenvector_of_simultaneous_angle_basis (W : WeylRepresentation H)
    {θ θ' r' : ℝ}
    (hbasis : HasSimultaneousEigenvectorBasis (fun r : ℝ ↦ W (r * Real.cos θ, r * Real.sin θ)))
    (hsin : Real.sin (θ' - θ) ≠ 0) (hr' : r' ≠ 0) :
    ∀ (ψ : H) (μ : ℂ), ψ ≠ 0 → W (r' * Real.cos θ', r' * Real.sin θ') ψ ≠ μ • ψ :=
  W.no_eigenvector_of_hasSimultaneousEigenvectorBasis hbasis hsin hr'

/-- Non-parallel irrational directional exclusion: if `W (cos θ, sin θ)` admits an eigenvector
Hilbert basis and `sin (θ' - θ) / (2 * π)` is irrational, then `W (cos θ', sin θ')` admits no
nonzero eigenvectors. -/
theorem no_angle_eigenvector_of_angle_basis_irrational (W : WeylRepresentation H) {θ θ' : ℝ}
    (hbasis : HasEigenvectorBasis (W (Real.cos θ, Real.sin θ)))
    (hirr : Irrational (Real.sin (θ' - θ) / (2 * Real.pi))) :
    ∀ (ψ : H) (μ : ℂ), ψ ≠ 0 → W (Real.cos θ', Real.sin θ') ψ ≠ μ • ψ :=
  W.no_eigenvector_of_hasEigenvectorBasis_of_irrational hbasis hirr

end LemmaThree

/-! ### Single-Operator Sharpness Remarks and Antiparallel Counterexample -/

section SharpnessAndCounterexamples

private lemma norm_lp_single_two_one (x : ℝ) :
    ‖(lp.single 2 x (1 : ℂ) : lp (fun _ : ℝ ↦ ℂ) 2)‖ = 1 := by
  rw [lp.norm_single (by norm_num), norm_one]

private lemma lp_single_two_one_ne_zero (x : ℝ) :
    (lp.single 2 x (1 : ℂ) : lp (fun _ : ℝ ↦ ℂ) 2) ≠ 0 := by
  intro h0; have hn := norm_lp_single_two_one x; rw [h0, norm_zero] at hn; norm_num at hn

/-- Single-operator hypothesis-sharpness remark for `b ≠ 0` in
`no_momentum_eigenvector_of_simultaneous_position_basis`: on `lp (fun _ : ℝ ↦ ℂ) 2` with
Halvorson's `positionWeyl`, `fun a : ℝ ↦ positionWeyl (a, 0)` admits a simultaneous eigenvector
Hilbert basis (so every `positionWeyl (a, 0)` admits an eigenvector basis), while at `b = 0` the
identity operator `positionWeyl (0, 0) = 1` admits unit eigenvectors. -/
theorem sharpness_positionWeyl_zero_momentum_param :
    HasSimultaneousEigenvectorBasis (fun a : ℝ ↦ positionWeyl (a, 0)) ∧
      (∀ a : ℝ, HasEigenvectorBasis (positionWeyl (a, 0))) ∧
      ∃ ψ : lp (fun _ : ℝ ↦ ℂ) 2,
        ψ ≠ 0 ∧ ‖ψ‖ = 1 ∧ positionWeyl (0, 0) ψ = (1 : ℂ) • ψ := by
  refine ⟨positionWeyl_hasSimultaneousEigenvectorBasis,
    fun a ↦ positionWeyl_hasSimultaneousEigenvectorBasis.hasEigenvectorBasis a,
    lp.single 2 (0 : ℝ) (1 : ℂ), lp_single_two_one_ne_zero 0, norm_lp_single_two_one 0, ?_⟩
  rw [positionWeyl.apply_zero_zero, one_apply_eq_self, one_smul]

/-- Single-operator hypothesis-sharpness remark for `a ≠ 0` in
`no_momentum_ray_eigenvector_of_position_basis`: on `lp (fun _ : ℝ ↦ ℂ) 2` with Halvorson's
`momentumWeyl`, `momentumWeyl (0, 0)` admits an eigenvector Hilbert basis while every
`momentumWeyl (0, b)` (including `b = 1`) admits unit eigenvectors. -/
theorem sharpness_momentumWeyl_zero_position_param :
    HasEigenvectorBasis (momentumWeyl (0, 0)) ∧
      ∀ b : ℝ, ∃ ψ : lp (fun _ : ℝ ↦ ℂ) 2,
        ψ ≠ 0 ∧ ‖ψ‖ = 1 ∧ momentumWeyl (0, b) ψ = (1 : ℂ) • ψ := by
  refine ⟨momentumWeyl_hasSimultaneousEigenvectorBasis.hasEigenvectorBasis 0, fun b ↦ ?_⟩
  refine ⟨lp.single 2 (0 : ℝ) (1 : ℂ),
    lp_single_two_one_ne_zero 0, norm_lp_single_two_one 0, ?_⟩
  rw [momentumWeyl_apply_single]; simp

/-- Counterexample showing the necessity of the non-collinearity guard `sin (θ' - θ) ≠ 0` in
directional eigenvector exclusion: for the distinct antiparallel angles `θ = 0` and `θ' = π` in
`[0, 2π]`, `positionWeyl (cos 0, sin 0)` admits an eigenvector Hilbert basis, yet the antiparallel
operator `positionWeyl (cos π, sin π) = positionWeyl (-1, 0)` still admits unit eigenvectors. -/
theorem counterexample_antiparallel_angles :
    (0 : ℝ) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧
      Real.pi ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧
      (0 : ℝ) ≠ Real.pi ∧
      HasEigenvectorBasis (positionWeyl (Real.cos 0, Real.sin 0)) ∧
      ∃ ψ : lp (fun _ : ℝ ↦ ℂ) 2,
        ψ ≠ 0 ∧ ‖ψ‖ = 1 ∧ positionWeyl (Real.cos Real.pi, Real.sin Real.pi) ψ = (1 : ℂ) • ψ := by
  refine ⟨⟨le_rfl, by positivity⟩, ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩,
    Real.pi_ne_zero.symm, ?_,
    lp.single 2 (0 : ℝ) (1 : ℂ), lp_single_two_one_ne_zero 0, norm_lp_single_two_one 0, ?_⟩
  · simpa [Real.cos_zero, Real.sin_zero] using
      positionWeyl_hasSimultaneousEigenvectorBasis.hasEigenvectorBasis 1
  · rw [Real.cos_pi, Real.sin_pi, positionWeyl_apply_single]; simp

end SharpnessAndCounterexamples

/-! ### Impossibility of the EPR State (Theorem 2) -/

section TheoremTwo

variable {H_A H_B : Type*}
  [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
  [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]

/-- WLOG phase-shift reduction to `x = p = 0`: `ψ` is an EPR state at `(x, p)` for `(W_A, W_B)`
if and only if `ψ` is an EPR state at `(0, 0)` for `(phaseShiftWeyl W_A x p, W_B)`. -/
theorem isEPRStateAt_phaseShiftWeyl_left (W_A : WeylRepresentation H_A)
    (W_B : WeylRepresentation H_B) (x p : ℝ) (ψ : HilbertTensorProduct ℂ H_A H_B) :
    IsEPRStateAt W_A W_B x p ψ ↔ IsEPRStateAt (phaseShiftWeyl W_A x p) W_B 0 0 ψ := by
  have hsmul_iff (c : ℂ) (hc : c ≠ 0) (v : HilbertTensorProduct ℂ H_A H_B) :
      v = c • ψ ↔ c⁻¹ • v = ψ :=
    ⟨fun h ↦ by rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul],
     fun h ↦ by rw [← h, smul_smul, mul_inv_cancel₀ hc, one_smul]⟩
  simp only [isEPRStateAt_iff, phaseShiftWeyl_apply, HilbertTensorProduct.map_smul_left,
    smul_apply, Complex.ofReal_zero, mul_zero, zero_mul, add_zero, zero_add, Complex.exp_zero,
    one_smul, Complex.exp_neg]
  refine and_congr_right fun _ ↦ and_congr (forall_congr' fun a ↦ ?_) (forall_congr' fun b ↦ ?_)
  · rw [mul_assoc Complex.I (a : ℂ) (x : ℂ)]
    exact hsmul_iff _ (Complex.exp_ne_zero _) _
  · rw [mul_assoc Complex.I (b : ℂ) (p : ℂ)]
    exact hsmul_iff _ (Complex.exp_ne_zero _) _

/-- Combined tensor-product eigenvalue identity on an EPR state for `(W_A(a,0) W_A(0,b))` and
`(W_B(a,0) W_B(0,-b))`. -/
theorem epr_combined_product_eigenvalue {W_A : WeylRepresentation H_A}
    {W_B : WeylRepresentation H_B} {x p : ℝ} {ψ : HilbertTensorProduct ℂ H_A H_B}
    (hψ : IsEPRStateAt W_A W_B x p ψ) (a b : ℝ) :
    HilbertTensorProduct.map (W_A (a, 0) * W_A (0, b)) (W_B (a, 0) * W_B (0, -b)) ψ =
      Complex.exp (Complex.I * ((a : ℂ) * x + (b : ℂ) * p)) • ψ := by
  rcases isEPRStateAt_iff.mp hψ with ⟨_, hpos, hmom⟩
  rw [HilbertTensorProduct.map_mul, mul_apply_eq_comp,
    hmom b, map_smul, hpos a, smul_smul, ← Complex.exp_add]
  congr 2; ring

/-- Simplified combined EPR eigenvalue identity `(W_A (a, b) ⊗ W_B (a, -b)) ψ = e^{i(ax+bp)} ψ`,
where the opposite CCR phases `e^{iab/2}` and `e^{-iab/2}` cancel identically. -/
theorem epr_combined_eigenvalue {W_A : WeylRepresentation H_A}
    {W_B : WeylRepresentation H_B} {x p : ℝ} {ψ : HilbertTensorProduct ℂ H_A H_B}
    (hψ : IsEPRStateAt W_A W_B x p ψ) (a b : ℝ) :
    HilbertTensorProduct.map (W_A (a, b)) (W_B (a, -b)) ψ =
      Complex.exp (Complex.I * ((a : ℂ) * x + (b : ℂ) * p)) • ψ := by
  have hprod := epr_combined_product_eigenvalue hψ a b
  rw [W_A.mul_apply_fst_zero a b, W_B.mul_apply_fst_zero a (-b),
    HilbertTensorProduct.map_smul_left, HilbertTensorProduct.map_smul_right,
    smul_apply, smul_apply, smul_smul, ← Complex.exp_add] at hprod
  have hzero :
      Complex.I * ((a : ℂ) * b) / 2 + Complex.I * ((a : ℂ) * (-b : ℝ)) / 2 = 0 := by
    push_cast; ring
  rwa [hzero, Complex.exp_zero, one_smul] at hprod

/-- Orthogonal-direction CCR matrix-element phase identity: if `u` and `v` are eigenvectors of
`W (cos θ, sin θ)` with eigenvalues `α` and `β`, and `⟪u, W (-r * sin θ, r * cos θ) v⟫_ℂ ≠ 0`,
then `exp (I * r) = α * β⁻¹`. -/
theorem weyl_orthogonal_matrix_coeff_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (W : WeylRepresentation H) (θ r : ℝ) {u v : H} (hu0 : u ≠ 0)
    {α β : ℂ} (hu : W (Real.cos θ, Real.sin θ) u = α • u)
    (hv : W (Real.cos θ, Real.sin θ) v = β • v)
    (hinner : ⟪u, W (-r * Real.sin θ, r * Real.cos θ) v⟫_ℂ ≠ 0) :
    Complex.exp (Complex.I * r) = α * β⁻¹ := by
  let U : H →L[ℂ] H := W (Real.cos θ, Real.sin θ)
  let V : H →L[ℂ] H := W (-r * Real.sin θ, r * Real.cos θ)
  have hU_mem : U ∈ unitary (H →L[ℂ] H) := W.mem_unitary (Real.cos θ) (Real.sin θ)
  have hv0 : v ≠ 0 := fun h0 ↦ hinner (by simp [h0])
  have hα_norm : ‖α‖ = 1 := by
    have hnorm : ‖u‖ = ‖U u‖ := (ContinuousLinearMap.norm_map_of_mem_unitary hU_mem u).symm
    rw [hu, norm_smul] at hnorm
    exact mul_right_cancel₀ (norm_pos_iff.mpr hu0).ne' (by linarith)
  have hβ_norm : ‖β‖ = 1 := by
    have hnorm : ‖v‖ = ‖U v‖ := (ContinuousLinearMap.norm_map_of_mem_unitary hU_mem v).symm
    rw [hv, norm_smul] at hnorm
    exact mul_right_cancel₀ (norm_pos_iff.mpr hv0).ne' (by linarith)
  have hβ_ne : β ≠ 0 := by intro h0; rw [h0, norm_zero] at hβ_norm; norm_num at hβ_norm
  have hα_mul : conj α * α = 1 := by
    rw [Complex.conj_mul', hα_norm, Complex.ofReal_one, one_pow]
  have hbraid : U * V = Complex.exp (Complex.I * r) • (V * U) := by
    have hcomm := W.mul_apply_comm (Real.cos θ) (Real.sin θ) (-r * Real.sin θ) (r * Real.cos θ)
    have htrig : Real.cos θ * (r * Real.cos θ) - Real.sin θ * (-r * Real.sin θ) = r := by
      linear_combination r * Real.cos_sq_add_sin_sq θ
    have htrig' : ((Real.cos θ : ℂ) * (r * Real.cos θ : ℝ) -
        (Real.sin θ : ℂ) * (-r * Real.sin θ : ℝ)) = (r : ℂ) := by exact_mod_cast htrig
    change W (Real.cos θ, Real.sin θ) * W (-r * Real.sin θ, r * Real.cos θ) =
      Complex.exp (Complex.I * r) •
        (W (-r * Real.sin θ, r * Real.cos θ) * W (Real.cos θ, Real.sin θ))
    rw [hcomm, htrig']
  have hUVv : U (V v) = (Complex.exp (Complex.I * r) * β) • V v := by
    calc U (V v) = (U * V) v := rfl
      _ = (Complex.exp (Complex.I * r) • (V * U)) v := by rw [hbraid]
      _ = Complex.exp (Complex.I * r) • V (β • v) := by rw [← hv]; rfl
      _ = (Complex.exp (Complex.I * r) * β) • V v := by rw [map_smul, smul_smul]
  have hinner_eq :
      ⟪u, V v⟫_ℂ = (conj α * (Complex.exp (Complex.I * r) * β)) * ⟪u, V v⟫_ℂ := by
    calc ⟪u, V v⟫_ℂ = ⟪U u, U (V v)⟫_ℂ :=
          (ContinuousLinearMap.inner_map_map_of_mem_unitary hU_mem u (V v)).symm
      _ = ⟪α • u, (Complex.exp (Complex.I * r) * β) • V v⟫_ℂ := by rw [hu, hUVv]
      _ = (conj α * (Complex.exp (Complex.I * r) * β)) * ⟪u, V v⟫_ℂ := by
          rw [inner_smul_left, inner_smul_right]; ring
  have hmul_one : conj α * (Complex.exp (Complex.I * r) * β) = 1 := by
    have hzero : (1 - conj α * (Complex.exp (Complex.I * r) * β)) * ⟪u, V v⟫_ℂ = 0 := by
      linear_combination hinner_eq
    exact (mul_eq_zero.mp hzero).elim (fun h0 ↦ (sub_eq_zero.mp h0).symm)
      (fun h0 ↦ absurd h0 hinner)
  have heq : Complex.exp (Complex.I * r) * β = α := by
    linear_combination α * hmul_one - (Complex.exp (Complex.I * r) * β) * hα_mul
  rw [← heq, mul_assoc, mul_inv_cancel₀ hβ_ne, mul_one]

/-- Product-basis `HasSum` matrix-element expansion of an EPR state at `x = p = 0` with respect to
arbitrary Hilbert bases `b_A` of `H_A` and `b_B` of `H_B`. -/
theorem epr_productBasis_hasSum {ι_A ι_B : Type*}
    (b_A : HilbertBasis ι_A ℂ H_A) (b_B : HilbertBasis ι_B ℂ H_B)
    (W_A : WeylRepresentation H_A) (W_B : WeylRepresentation H_B)
    {ψ : HilbertTensorProduct ℂ H_A H_B} (hψ : IsEPRStateAt W_A W_B 0 0 ψ)
    (ν : ι_A) (ρ : ι_B) (a b : ℝ) :
    HasSum
      (fun ij : ι_A × ι_B ↦
        ⟪tmulH ℂ (b_A ij.1) (b_B ij.2), ψ⟫_ℂ *
          (⟪b_A ν, W_A (a, b) (b_A ij.1)⟫_ℂ * ⟪b_B ρ, W_B (a, -b) (b_B ij.2)⟫_ℂ))
      ⟪tmulH ℂ (b_A ν) (b_B ρ), ψ⟫_ℂ := by
  let bProd := b_A.hilbertTensorProduct b_B
  let M : HilbertTensorProduct ℂ H_A H_B →L[ℂ] HilbertTensorProduct ℂ H_A H_B :=
    HilbertTensorProduct.map (W_A (a, b)) (W_B (a, -b))
  let φ : HilbertTensorProduct ℂ H_A H_B →L[ℂ] ℂ :=
    (innerSL ℂ (tmulH ℂ (b_A ν) (b_B ρ))).comp M
  have hMψ : M ψ = ψ := by simpa [M] using epr_combined_eigenvalue hψ a b
  have hhas : HasSum (fun ij : ι_A × ι_B ↦ φ (bProd.repr ψ ij • bProd ij)) (φ ψ) :=
    φ.hasSum (bProd.hasSum_repr ψ)
  have hφψ : φ ψ = ⟪tmulH ℂ (b_A ν) (b_B ρ), ψ⟫_ℂ := by
    simp [φ, ContinuousLinearMap.comp_apply, innerSL_apply_apply, hMψ]
  rw [hφψ] at hhas
  refine hhas.congr_fun fun ij ↦ ?_
  rw [map_smul, smul_eq_mul, bProd.repr_apply_apply, HilbertBasis.hilbertTensorProduct_apply']
  congr 1
  simp only [φ, M, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    HilbertTensorProduct.map_tmulH, inner_tmulH]

/-- Countable-projection step on the first tensor factor: for any EPR state `ψ` at `x = p = 0`,
the projected support `K_A = {i | ∃ j, ⟪b_A i ⊗ b_B j, ψ⟫_ℂ ≠ 0}` is countable, nonempty, and
closed under nonvanishing matrix elements of every `W_A (a, b)`. -/
theorem epr_countable_support_step {ι_A ι_B : Type*}
    (b_A : HilbertBasis ι_A ℂ H_A) (b_B : HilbertBasis ι_B ℂ H_B)
    (W_A : WeylRepresentation H_A) (W_B : WeylRepresentation H_B)
    {ψ : HilbertTensorProduct ℂ H_A H_B} (hψ : IsEPRStateAt W_A W_B 0 0 ψ) :
    let K_A : Set ι_A := {i : ι_A | ∃ j : ι_B, ⟪tmulH ℂ (b_A i) (b_B j), ψ⟫_ℂ ≠ 0}
    K_A.Countable ∧ K_A.Nonempty ∧
      ∀ ν ∈ K_A, ∀ a b : ℝ, ∃ l ∈ K_A, ⟪b_A ν, W_A (a, b) (b_A l)⟫_ℂ ≠ 0 := by
  intro K_A
  let bProd := b_A.hilbertTensorProduct b_B
  let K : Set (ι_A × ι_B) := {ij : ι_A × ι_B | ⟪bProd ij, ψ⟫_ℂ ≠ 0}
  have hK_count : K.Countable := by
    have hsum : Summable (fun ij : ι_A × ι_B ↦ ‖⟪bProd ij, ψ⟫_ℂ‖ ^ 2) :=
      (bProd.orthonormal.summable_norm_apply_sq (innerSL ℂ ψ)).congr fun ij ↦ by
        rw [innerSL_apply_apply, norm_inner_symm]
    let g : ι_A × ι_B → NNReal := fun ij ↦ ⟨‖⟪bProd ij, ψ⟫_ℂ‖ ^ 2, sq_nonneg _⟩
    have hg_sum : Summable g := NNReal.summable_coe.mp hsum
    refine hg_sum.countable_support_nnreal.mono fun ij hij ↦ ?_
    rw [Set.mem_ofPred_eq] at hij
    rw [Function.mem_support, ne_eq, ← NNReal.coe_inj, NNReal.coe_zero]
    change ‖⟪bProd ij, ψ⟫_ℂ‖ ^ 2 ≠ 0
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hij)
  have hK_eq : K_A = Prod.fst '' K := by
    ext i
    simp only [K_A, K, bProd, Set.mem_ofPred_eq, Set.mem_image, Prod.exists, exists_and_right,
      exists_eq_right, HilbertBasis.hilbertTensorProduct_apply]
  have hψ_ne : ψ ≠ 0 := (isEPRStateAt_iff.mp hψ).1
  have hK_ne : K.Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have hzero : ∀ ij : ι_A × ι_B, ⟪bProd ij, ψ⟫_ℂ = 0 := fun ij ↦ by
      by_contra hne; exact Set.notMem_empty ij (h_empty ▸ hne)
    have hparseval := bProd.tsum_norm_sq_inner ψ
    simp only [hzero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      tsum_zero] at hparseval
    exact hψ_ne (norm_eq_zero.mp (by nlinarith [norm_nonneg ψ]))
  refine ⟨hK_eq ▸ hK_count.image Prod.fst, hK_eq ▸ hK_ne.image Prod.fst, ?_⟩
  rintro ν ⟨ρ, hνρ⟩ a b
  have hhas := epr_productBasis_hasSum b_A b_B W_A W_B hψ ν ρ a b
  have hex : ∃ ij : ι_A × ι_B,
      ⟪tmulH ℂ (b_A ij.1) (b_B ij.2), ψ⟫_ℂ *
        (⟪b_A ν, W_A (a, b) (b_A ij.1)⟫_ℂ * ⟪b_B ρ, W_B (a, -b) (b_B ij.2)⟫_ℂ) ≠ 0 := by
    by_contra h_all
    push Not at h_all
    exact hνρ (HasSum.unique (hhas.congr_fun fun ij ↦ (h_all ij).symm) hasSum_zero)
  obtain ⟨⟨l, m⟩, hlm⟩ := hex
  exact ⟨l, ⟨m, left_ne_zero_of_mul hlm⟩, left_ne_zero_of_mul (right_ne_zero_of_mul hlm)⟩

private lemma exp_I_mul_injOn_Ioo :
    Set.InjOn (fun t : ℝ ↦ Complex.exp (Complex.I * t)) (Set.Ioo (0 : ℝ) 1) := by
  intro t₁ ht₁ t₂ ht₂ heq
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have him := congrArg Complex.im hn
  simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im,
    Complex.ofReal_re, one_mul, zero_add, Complex.add_im, Complex.intCast_im,
    Complex.mul_re, Complex.intCast_re, sub_zero, Complex.re_ofNat, Complex.im_ofNat] at him
  have him' : t₁ = t₂ + (n : ℝ) * (2 * Real.pi) := by linear_combination him
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hn_zero : n = 0 := by
    by_contra hne
    rcases Int.lt_or_lt_of_ne hne with hn_neg | hn_pos
    · have hle : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn_neg
      nlinarith [ht₁.1, ht₂.2]
    · have hge : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
      nlinarith [ht₁.2, ht₂.1]
  rw [hn_zero, Int.cast_zero, zero_mul, add_zero] at him'
  exact him'

/-- Zero-eigenvalue EPR impossibility: if `W_A (cos θ, sin θ)` admits an eigenvector Hilbert
basis, then there is no EPR state at `x = p = 0` for `(W_A, W_B)`. -/
theorem no_epr_state_zero {W_A : WeylRepresentation H_A} {W_B : WeylRepresentation H_B} {θ : ℝ}
    (hbasis : HasEigenvectorBasis (W_A (Real.cos θ, Real.sin θ)))
    (ψ : HilbertTensorProduct ℂ H_A H_B) :
    ¬ IsEPRStateAt W_A W_B 0 0 ψ := by
  intro hψ
  obtain ⟨s, b_A, _, hbA_eig⟩ := hbasis.exists_hilbertBasis
  obtain ⟨w, b_B, _⟩ := exists_hilbertBasis ℂ H_B
  let α : s → ℂ := fun i ↦ Classical.choose (hbA_eig i)
  have hα : ∀ i : s, W_A (Real.cos θ, Real.sin θ) (b_A i) = α i • b_A i :=
    fun i ↦ Classical.choose_spec (hbA_eig i)
  obtain ⟨hKA_count, ⟨ν, hν⟩, hstep⟩ := epr_countable_support_step b_A b_B W_A W_B hψ
  let K_A : Set s := {i : s | ∃ j : w, ⟪tmulH ℂ (b_A i) (b_B j), ψ⟫_ℂ ≠ 0}
  let f : s → ℂ := fun l ↦ α ν * (α l)⁻¹
  have hS_count : (f '' K_A).Countable := hKA_count.image f
  have h_in_S : ∀ r ∈ Set.Ioo (0 : ℝ) 1, Complex.exp (Complex.I * r) ∈ f '' K_A := by
    intro r _hr
    obtain ⟨l, hl_KA, hmat⟩ := hstep ν hν (-r * Real.sin θ) (r * Real.cos θ)
    exact ⟨l, hl_KA,
      (weyl_orthogonal_matrix_coeff_eq W_A θ r (b_A.orthonormal.ne_zero ν) (hα ν) (hα l) hmat).symm⟩
  have hIoo_count : (Set.Ioo (0 : ℝ) 1).Countable :=
    Set.countable_of_injective_of_countable_image exp_I_mul_injOn_Ioo
      (hS_count.mono fun _ ⟨r, hr, hrz⟩ ↦ hrz ▸ h_in_S r hr)
  have hIoo_uncount : ¬ (Set.Ioo (0 : ℝ) 1).Countable := by
    rw [Cardinal.Real.Ioo_countable_iff]; norm_num
  exact hIoo_uncount hIoo_count

/-- **Impossibility of the EPR state (arbitrary angle)**: if for some `θ : ℝ`, the operator
`W_A (cos θ, sin θ)` admits an eigenvector Hilbert basis in `H_A`, then no vector in
`HilbertTensorProduct ℂ H_A H_B` is an EPR state for `(W_A, W_B)`. -/
theorem no_epr_state_of_hasEigenvectorBasis {W_A : WeylRepresentation H_A}
    {W_B : WeylRepresentation H_B} {θ : ℝ}
    (hbasis : HasEigenvectorBasis (W_A (Real.cos θ, Real.sin θ)))
    (ψ : HilbertTensorProduct ℂ H_A H_B) :
    ¬ IsEPRState W_A W_B ψ := by
  intro hψ
  obtain ⟨x, p, hxp⟩ := isEPRState_iff.mp hψ
  rw [isEPRStateAt_phaseShiftWeyl_left] at hxp
  exact no_epr_state_zero
    ((hasEigenvectorBasis_phaseShiftWeyl W_A x p (Real.cos θ, Real.sin θ)).mpr hbasis) ψ hxp

/-- **Impossibility of the EPR state**: if for some `θ ∈ [0, 2π]`, the operator
`W_A (cos θ, sin θ)` admits an eigenvector Hilbert basis in `H_A`, then there exists no EPR state
in `HilbertTensorProduct ℂ H_A H_B`. -/
theorem no_epr_state {W_A : WeylRepresentation H_A} {W_B : WeylRepresentation H_B}
    (h : ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      HasEigenvectorBasis (W_A (Real.cos θ, Real.sin θ))) :
    ¬ ∃ ψ : HilbertTensorProduct ℂ H_A H_B, IsEPRState W_A W_B ψ := by
  rintro ⟨ψ, hψ⟩
  obtain ⟨θ, _, hbasis⟩ := h
  exact no_epr_state_of_hasEigenvectorBasis hbasis ψ hψ

private def swapH (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] :
    HilbertTensorProduct ℂ E F →L[ℂ] HilbertTensorProduct ℂ F E :=
  (TensorProduct.commIsometry ℂ E F).toContinuousLinearEquiv.toContinuousLinearMap.completion

private lemma swapH_tmulH {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (x : E) (y : F) :
    swapH E F (tmulH ℂ x y) = tmulH ℂ y x := by
  rw [swapH, tmulH_def, ContinuousLinearMap.completion_apply_coe]
  simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    TensorProduct.commIsometry_apply, TensorProduct.comm_tmul, ← tmulH_def]

private lemma swapH_swapH {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (ψ : HilbertTensorProduct ℂ E F) :
    swapH F E (swapH E F ψ) = ψ := by
  have hcomp :
      (swapH F E).comp (swapH E F) = ContinuousLinearMap.id ℂ (HilbertTensorProduct ℂ E F) :=
    HilbertTensorProduct.ext fun x y ↦ by simp [ContinuousLinearMap.comp_apply, swapH_tmulH]
  exact DFunLike.congr_fun hcomp ψ

private lemma swapH_map {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (f : E →L[ℂ] E) (g : F →L[ℂ] F) (ψ : HilbertTensorProduct ℂ E F) :
    swapH E F (HilbertTensorProduct.map f g ψ) =
      HilbertTensorProduct.map g f (swapH E F ψ) := by
  have hcomp : (swapH E F).comp (HilbertTensorProduct.map f g) =
      (HilbertTensorProduct.map g f).comp (swapH E F) :=
    HilbertTensorProduct.ext fun x y ↦ by simp [ContinuousLinearMap.comp_apply, swapH_tmulH]
  exact DFunLike.congr_fun hcomp ψ

/-- Symmetric second-party EPR impossibility (arbitrary angle): if `W_B (cos θ, sin θ)` admits an
eigenvector Hilbert basis in `H_B`, then no vector in `HilbertTensorProduct ℂ H_A H_B` is an EPR
state for `(W_A, W_B)`. -/
theorem no_epr_state_right_of_hasEigenvectorBasis {W_A : WeylRepresentation H_A}
    {W_B : WeylRepresentation H_B} {θ : ℝ}
    (hbasis : HasEigenvectorBasis (W_B (Real.cos θ, Real.sin θ)))
    (ψ : HilbertTensorProduct ℂ H_A H_B) :
    ¬ IsEPRState W_A W_B ψ := by
  intro hψ
  obtain ⟨x, p, hxp⟩ := isEPRState_iff.mp hψ
  rcases isEPRStateAt_iff.mp hxp with ⟨hψ_ne, hpos, hmom⟩
  have hswap_ne : swapH H_A H_B ψ ≠ 0 := fun h0 ↦ hψ_ne <| by
    rw [← swapH_swapH ψ, h0, map_zero]
  have hswap_epr :
      IsEPRStateAt (negWeyl W_B) (negWeyl W_A) (-x) p (swapH H_A H_B ψ) := by
    rw [isEPRStateAt_iff]
    refine ⟨hswap_ne, fun a ↦ ?_, fun b ↦ ?_⟩
    · simp only [negWeyl_apply, neg_zero]
      rw [← swapH_map (W_A (-a, 0)) (W_B (-a, 0)) ψ, hpos (-a), map_smul]
      congr 2; push_cast; ring
    · simp only [negWeyl_apply, neg_zero, neg_neg]
      rw [← swapH_map (W_A (0, b)) (W_B (0, -b)) ψ, hmom b, map_smul]
  have hbasis' :
      HasEigenvectorBasis (negWeyl W_B (Real.cos (θ + Real.pi), Real.sin (θ + Real.pi))) := by
    simpa [negWeyl_apply, Real.cos_add_pi, Real.sin_add_pi] using hbasis
  exact no_epr_state_of_hasEigenvectorBasis hbasis' (swapH H_A H_B ψ)
    (isEPRState_iff.mpr ⟨-x, p, hswap_epr⟩)

/-- Symmetric second-party EPR impossibility: if for some `θ ∈ [0, 2π]`, the operator
`W_B (cos θ, sin θ)` admits an eigenvector Hilbert basis in `H_B`, then there exists no EPR state
in `HilbertTensorProduct ℂ H_A H_B`. -/
theorem no_epr_state_right {W_A : WeylRepresentation H_A} {W_B : WeylRepresentation H_B}
    (h : ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      HasEigenvectorBasis (W_B (Real.cos θ, Real.sin θ))) :
    ¬ ∃ ψ : HilbertTensorProduct ℂ H_A H_B, IsEPRState W_A W_B ψ := by
  rintro ⟨ψ, hψ⟩
  obtain ⟨θ, _, hbasis⟩ := h
  exact no_epr_state_right_of_hasEigenvectorBasis hbasis ψ hψ

end TheoremTwo

/-! ### Intended-Domain Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete intended-domain non-vacuity witness for bipartite EPR impossibility: in the tensor
product of Halvorson's position representation `positionWeyl` on `lp (fun _ : ℝ ↦ ℂ) 2` with an
arbitrary second Weyl representation `W_B` on `H_B`, the eigenvector-basis hypothesis holds at
`θ = 0` and no EPR state exists. -/
theorem halvorson_bipartite_no_epr_state {H_B : Type*}
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]
    (W_B : WeylRepresentation H_B) :
    (∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        HasEigenvectorBasis (positionWeyl (Real.cos θ, Real.sin θ))) ∧
      ¬ ∃ ψ : HilbertTensorProduct ℂ (lp (fun _ : ℝ ↦ ℂ) 2) H_B,
        IsEPRState positionWeyl W_B ψ := by
  have hhyp : ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      HasEigenvectorBasis (positionWeyl (Real.cos θ, Real.sin θ)) :=
    ⟨0, ⟨le_rfl, by positivity⟩, by
      simpa [Real.cos_zero, Real.sin_zero] using
        positionWeyl_hasSimultaneousEigenvectorBasis.hasEigenvectorBasis 1⟩
  exact ⟨hhyp, no_epr_state hhyp⟩

/-- Bipartite EPR impossibility specialized to Halvorson's position representation on the first
factor and momentum representation on the second factor
(`lp (fun _ : ℝ ↦ ℂ) 2 ⊗ lp (fun _ : ℝ ↦ ℂ) 2`). -/
theorem halvorson_position_momentum_no_epr_state :
    ¬ ∃ ψ : HilbertTensorProduct ℂ (lp (fun _ : ℝ ↦ ℂ) 2) (lp (fun _ : ℝ ↦ ℂ) 2),
      IsEPRState positionWeyl momentumWeyl ψ :=
  (halvorson_bipartite_no_epr_state momentumWeyl).2

/-- Concrete non-vacuity witness for Halvorson's momentum representation (`θ = π / 2`): no EPR
state exists in `momentumWeyl ⊗ W_B`. -/
theorem halvorson_momentum_bipartite_no_epr_state {H_B : Type*}
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]
    (W_B : WeylRepresentation H_B) :
    (∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        HasEigenvectorBasis (momentumWeyl (Real.cos θ, Real.sin θ))) ∧
      ¬ ∃ ψ : HilbertTensorProduct ℂ (lp (fun _ : ℝ ↦ ℂ) 2) H_B,
        IsEPRState momentumWeyl W_B ψ := by
  have hhyp : ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      HasEigenvectorBasis (momentumWeyl (Real.cos θ, Real.sin θ)) :=
    ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, by
      simpa [Real.cos_pi_div_two, Real.sin_pi_div_two] using
        momentumWeyl_hasSimultaneousEigenvectorBasis.hasEigenvectorBasis 1⟩
  exact ⟨hhyp, no_epr_state hhyp⟩

/-- Sharpness witness contrasting local vs. global EPR correlations: in the tensor product of
Halvorson's `positionWeyl` on A and `momentumWeyl` on B, for any `x, p : ℝ`, the pure tensor
`ψ = tmulH ℂ (lp.single 2 x 1) (lp.single 2 p 1)` is a unit simultaneous eigenvector of local
position `(W_A(a, 0) ⊗ 1)` and local momentum `(1 ⊗ W_B(0, b))`, even though no EPR state for
`(Q_A + Q_B, P_A - P_B)` exists in the same Hilbert space. -/
theorem exists_local_position_momentum_joint_eigenstate (x p : ℝ) :
    ∃ ψ : HilbertTensorProduct ℂ (lp (fun _ : ℝ ↦ ℂ) 2) (lp (fun _ : ℝ ↦ ℂ) 2),
      ψ ≠ 0 ∧ ‖ψ‖ = 1 ∧
        (∀ a : ℝ,
          HilbertTensorProduct.map (positionWeyl (a, 0))
              (ContinuousLinearMap.id ℂ (lp (fun _ : ℝ ↦ ℂ) 2)) ψ =
            Complex.exp (Complex.I * (a : ℂ) * (x : ℂ)) • ψ) ∧
        (∀ b : ℝ,
          HilbertTensorProduct.map
              (ContinuousLinearMap.id ℂ (lp (fun _ : ℝ ↦ ℂ) 2)) (momentumWeyl (0, b)) ψ =
            Complex.exp (Complex.I * (b : ℂ) * (p : ℂ)) • ψ) := by
  let ψ : HilbertTensorProduct ℂ (lp (fun _ : ℝ ↦ ℂ) 2) (lp (fun _ : ℝ ↦ ℂ) 2) :=
    tmulH ℂ (lp.single 2 x (1 : ℂ)) (lp.single 2 p (1 : ℂ))
  have hnorm : ‖ψ‖ = 1 := by
    rw [norm_tmulH, norm_lp_single_two_one x, norm_lp_single_two_one p, mul_one]
  refine ⟨ψ, fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm, hnorm,
    fun a ↦ ?_, fun b ↦ ?_⟩
  · rw [HilbertTensorProduct.map_tmulH, positionWeyl_apply_single,
      ContinuousLinearMap.id_apply, add_zero, tmulH_smul_left]
    congr 2; push_cast; ring
  · rw [HilbertTensorProduct.map_tmulH, ContinuousLinearMap.id_apply,
      momentumWeyl_apply_single, sub_zero, tmulH_smul_right]
    congr 2; push_cast; ring

private def nonbipartiteWeyl {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (W₁ : WeylRepresentation H₁) (W₂ : WeylRepresentation H₂) (ε : ℝ) (hε : ε ^ 2 = 1) :
    WeylRepresentation (HilbertTensorProduct ℂ H₁ H₂) where
  toFun q := HilbertTensorProduct.map (W₁ (q.1 / 2, q.2)) (W₂ (ε * q.1, ε * (q.2 / 2)))
  unitary_toFun a b :=
    HilbertTensorProduct.unitary_map (W₁.mem_unitary _ _) (W₂.mem_unitary _ _)
  ccr a₁ a₂ b₁ b₂ := by
    rw [← HilbertTensorProduct.map_mul, W₁.ccr_apply, W₂.ccr_apply,
      HilbertTensorProduct.map_smul_left, HilbertTensorProduct.map_smul_right, smul_smul,
      ← Complex.exp_add]
    have hsum₁ : a₁ / 2 + b₁ / 2 = (a₁ + b₁) / 2 := by ring
    have hsum₂ : ε * a₁ + ε * b₁ = ε * (a₁ + b₁) := by ring
    have hsum₃ : ε * (a₂ / 2) + ε * (b₂ / 2) = ε * ((a₂ + b₂) / 2) := by ring
    have hphase : ((a₁ / 2) * b₂ - a₂ * (b₁ / 2)) +
        ((ε * a₁) * (ε * (b₂ / 2)) - (ε * (a₂ / 2)) * (ε * b₁)) = a₁ * b₂ - a₂ * b₁ := by
      linear_combination ((a₁ * b₂ - a₂ * b₁) / 2) * hε
    have hphase_c : (((a₁ / 2 : ℝ) : ℂ) * b₂ - a₂ * (b₁ / 2 : ℝ)) / 2 +
        (((ε * a₁ : ℝ) : ℂ) * (ε * (b₂ / 2) : ℝ) - (ε * (a₂ / 2) : ℝ) * (ε * b₁ : ℝ)) / 2 =
        ((a₁ : ℂ) * b₂ - (a₂ : ℂ) * b₁) / 2 := by
      have hc : (((a₁ / 2 : ℝ) : ℂ) * b₂ - a₂ * (b₁ / 2 : ℝ)) +
          (((ε * a₁ : ℝ) : ℂ) * (ε * (b₂ / 2) : ℝ) - (ε * (a₂ / 2) : ℝ) * (ε * b₁ : ℝ)) =
          (a₁ : ℂ) * b₂ - (a₂ : ℂ) * b₁ := by exact_mod_cast hphase
      linear_combination hc / 2
    rw [hsum₁, hsum₂, hsum₃]
    congr 2
    linear_combination Complex.I * hphase_c

private lemma nonbipartiteWeyl_apply {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (W₁ : WeylRepresentation H₁) (W₂ : WeylRepresentation H₂) (ε : ℝ) (hε : ε ^ 2 = 1)
    (a b : ℝ) :
    nonbipartiteWeyl W₁ W₂ ε hε (a, b) =
      HilbertTensorProduct.map (W₁ (a / 2, b)) (W₂ (ε * a, ε * (b / 2))) := by
  rw [← WeylRepresentation.toFun_eq_coe]; rfl

private lemma nonbipartiteWeyl_comm {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (W₁ : WeylRepresentation H₁) (W₂ : WeylRepresentation H₂) (a₁ b₁ a₂ b₂ : ℝ) :
    nonbipartiteWeyl W₁ W₂ 1 (by norm_num) (a₁, b₁) *
        nonbipartiteWeyl W₁ W₂ (-1) (by norm_num) (a₂, b₂) =
      nonbipartiteWeyl W₁ W₂ (-1) (by norm_num) (a₂, b₂) *
        nonbipartiteWeyl W₁ W₂ 1 (by norm_num) (a₁, b₁) := by
  rw [nonbipartiteWeyl_apply, nonbipartiteWeyl_apply, ← HilbertTensorProduct.map_mul,
    ← HilbertTensorProduct.map_mul,
    W₁.mul_apply_comm (a₁ / 2) b₁ (a₂ / 2) b₂,
    W₂.mul_apply_comm (1 * a₁) (1 * (b₁ / 2)) (-1 * a₂) (-1 * (b₂ / 2)),
    HilbertTensorProduct.map_smul_left, HilbertTensorProduct.map_smul_right, smul_smul,
    ← Complex.exp_add]
  have hzero : Complex.I * (((a₁ / 2 : ℝ) : ℂ) * b₂ - b₁ * (a₂ / 2 : ℝ)) +
      Complex.I * (((1 * a₁ : ℝ) : ℂ) * (-1 * (b₂ / 2) : ℝ) -
        (1 * (b₁ / 2) : ℝ) * (-1 * a₂ : ℝ)) = 0 := by push_cast; ring
  rw [hzero, Complex.exp_zero, one_smul]

/-- Non-bipartite rotated realization of the EPR relations on `ℓ²(ℝ) ⊗ ℓ²(ℝ)`: when the tensor
factorization splits along `(X_+, P_+) ⊗ (X_-, P_-)` instead of `A ⊗ B`, there exist commuting
local Weyl representations `U_A, U_B` on `ℓ²(ℝ) ⊗ ℓ²(ℝ)` admitting an exact simultaneous unit
eigenstate of `U_A (a, 0) * U_B (a, 0)` and `U_A (0, b) * U_B (0, -b)`, demonstrating that the
bipartite tensor-product factorization assumption in `no_epr_state` is essential. -/
theorem exists_nonbipartite_epr_state (x p : ℝ) :
    ∃ (U_A U_B : WeylRepresentation
        (HilbertTensorProduct ℂ (lp (fun _ : ℝ ↦ ℂ) 2) (lp (fun _ : ℝ ↦ ℂ) 2)))
      (ψ : HilbertTensorProduct ℂ (lp (fun _ : ℝ ↦ ℂ) 2) (lp (fun _ : ℝ ↦ ℂ) 2)),
      (∀ a₁ b₁ a₂ b₂ : ℝ, U_A (a₁, b₁) * U_B (a₂, b₂) = U_B (a₂, b₂) * U_A (a₁, b₁)) ∧
      ψ ≠ 0 ∧ ‖ψ‖ = 1 ∧
      (∀ a : ℝ,
        (U_A (a, 0) * U_B (a, 0)) ψ =
          Complex.exp (Complex.I * (a : ℂ) * (x : ℂ)) • ψ) ∧
      (∀ b : ℝ,
        (U_A (0, b) * U_B (0, -b)) ψ =
          Complex.exp (Complex.I * (b : ℂ) * (p : ℂ)) • ψ) := by
  let U_A := nonbipartiteWeyl positionWeyl momentumWeyl 1 (by norm_num)
  let U_B := nonbipartiteWeyl positionWeyl momentumWeyl (-1) (by norm_num)
  let ψ : HilbertTensorProduct ℂ (lp (fun _ : ℝ ↦ ℂ) 2) (lp (fun _ : ℝ ↦ ℂ) 2) :=
    tmulH ℂ (lp.single 2 x (1 : ℂ)) (lp.single 2 p (1 : ℂ))
  have hnorm : ‖ψ‖ = 1 := by
    rw [norm_tmulH, norm_lp_single_two_one x, norm_lp_single_two_one p, mul_one]
  refine ⟨U_A, U_B, ψ, nonbipartiteWeyl_comm positionWeyl momentumWeyl,
    fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm, hnorm, ?_, ?_⟩
  · intro a
    rw [nonbipartiteWeyl_apply, nonbipartiteWeyl_apply, ← HilbertTensorProduct.map_mul,
      positionWeyl.ccr_apply, momentumWeyl.ccr_apply]
    have harg₁ : Complex.I * (((a / 2 : ℝ) : ℂ) * (0 : ℝ) - (0 : ℝ) * (a / 2 : ℝ)) / 2 = 0 := by
      push_cast; ring
    have harg₂ : Complex.I * (((1 * a : ℝ) : ℂ) * (-1 * (0 / 2) : ℝ) -
        (1 * (0 / 2) : ℝ) * (-1 * a : ℝ)) / 2 = 0 := by push_cast; ring
    have ha₂ : a / 2 + a / 2 = a := by ring
    have h0₁ : 1 * a + -1 * a = 0 := by ring
    have h0₂ : 1 * ((0 : ℝ) / 2) + -1 * (0 / 2) = 0 := by ring
    rw [harg₁, harg₂, Complex.exp_zero, one_smul, one_smul, add_zero, ha₂, h0₁, h0₂,
      momentumWeyl.apply_zero_zero, HilbertTensorProduct.map_tmulH, positionWeyl_apply_single,
      one_apply_eq_self, add_zero, tmulH_smul_left]
    congr 2; push_cast; ring
  · intro b
    rw [nonbipartiteWeyl_apply, nonbipartiteWeyl_apply, ← HilbertTensorProduct.map_mul,
      positionWeyl.ccr_apply, momentumWeyl.ccr_apply]
    have harg₁ : Complex.I * (((0 / 2 : ℝ) : ℂ) * (-b : ℝ) - (b : ℂ) * (0 / 2 : ℝ)) / 2 = 0 := by
      push_cast; ring
    have harg₂ : Complex.I * (((1 * (0 : ℝ) : ℝ) : ℂ) * (-1 * (-b / 2) : ℝ) -
        (1 * (b / 2) : ℝ) * (-1 * (0 : ℝ) : ℝ)) / 2 = 0 := by push_cast; ring
    have h0₁ : (0 : ℝ) / 2 + 0 / 2 = 0 := by ring
    have h0₂ : 1 * (0 : ℝ) + -1 * 0 = 0 := by ring
    have hb₂ : 1 * (b / 2) + -1 * (-b / 2) = b := by ring
    rw [harg₁, harg₂, Complex.exp_zero, one_smul, one_smul, h0₁, add_neg_cancel, h0₂, hb₂,
      positionWeyl.apply_zero_zero, HilbertTensorProduct.map_tmulH,
      one_apply_eq_self, momentumWeyl_apply_single, sub_zero, tmulH_smul_right]
    congr 2; push_cast; ring

end Witnesses

end Papers.arxiv_2412_01897
