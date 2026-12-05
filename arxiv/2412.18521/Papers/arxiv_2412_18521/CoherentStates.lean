module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romain Murenzi, Aidan Zlotak, Jean Pierre
   Gazeau, "Weyl-Heisenberg covariant quantization for the discrete torus", arXiv:2412.18521
   (v1), https://arxiv.org/abs/2412.18521v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_18521.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import TauCeti.Analysis.SpecialFunctions.BesselI

/-!
# Weyl–Heisenberg Coherent States, Gabor Transform, and Fiducial Vectors

Formalization of Section 3 (`arXiv:2412.18521v1`, lines 584–724) inside
`namespace Papers.arxiv_2412_18521`: `coherentState` and identity resolution, `transportOp`
and Moyal's identity, `gaborTransform`, Gabor isometry/inversion/reproducing properties,
`irreducible_weylOp`, `kernelCorr` and `reproducingKernel_eq_exp_mul_kernelCorr`, and all seven
fiducial vector families (constant, Kronecker, plane wave, periodized $\ell^1$, Gaussian via
`jacobiTheta₂` with `reproducingKernel_gaussianFiducial`, Dirichlet on `ZMod (2*j+1)`, and von
Mises via `Real.besselI`). Verified under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2412_18521

open scoped BigOperators InnerProductSpace ComplexConjugate

/-! ### Coherent State Family and Resolution of the Identity -/

/-- Coherent state $\psi_{(m, n)} = U(m, n)\psi$ on $L^2(\mathbb{Z}_d)$. -/
noncomputable def coherentState (d : ℕ) [NeZero d] (ψ : EuclideanSpace ℂ (ZMod d))
    (m n : ZMod d) : EuclideanSpace ℂ (ZMod d) := weylOp d m n ψ

/-- Definitional formula for `coherentState`. -/
theorem coherentState_def (d : ℕ) [NeZero d] (ψ : EuclideanSpace ℂ (ZMod d)) (m n : ZMod d) :
    coherentState d ψ m n = weylOp d m n ψ := rfl

section
variable {d : ℕ} [NeZero d]

/-- Pointwise evaluation of `coherentState`. -/
@[simp, grind =]
theorem coherentState_apply (ψ : EuclideanSpace ℂ (ZMod d)) (m n l : ZMod d) :
    coherentState d ψ m n l = halfPhase d m n * ZMod.stdAddChar (m * l) * ψ (l - n) :=
  weylOp_apply m n ψ l

/-- At `(0, 0)` the coherent state equals the fiducial vector `ψ`. -/
@[simp]
theorem coherentState_zero_zero (ψ : EuclideanSpace ℂ (ZMod d)) :
    coherentState d ψ 0 0 = ψ := by simp [coherentState_def]

/-- Coherent states preserve norm: $\|\psi_{(m,n)}\| = \|\psi\|$. -/
@[simp]
theorem norm_coherentState (ψ : EuclideanSpace ℂ (ZMod d)) (m n : ZMod d) :
    ‖coherentState d ψ m n‖ = ‖ψ‖ := norm_weylOp m n ψ

/-- Coherent-state displacement preserves inner products. -/
theorem inner_coherentState_coherentState (ψ φ : EuclideanSpace ℂ (ZMod d)) (m n : ZMod d) :
    ⟪coherentState d ψ m n, coherentState d φ m n⟫_ℂ = ⟪ψ, φ⟫_ℂ := inner_weylOp_weylOp m n ψ φ

/-- Schur orthogonality sum of Weyl matrix elements over $\mathbb{Z}_d \times \mathbb{Z}_d$. -/
theorem sum_inner_weylOp_mul_inner_weylOp (u v x y : EuclideanSpace ℂ (ZMod d)) :
    ∑ p : ZMod d × ZMod d, ⟪x, weylOp d p.1 p.2 u⟫_ℂ * ⟪weylOp d p.1 p.2 v, y⟫_ℂ =
      (d : ℂ) * ⟪v, u⟫_ℂ * ⟪x, y⟫_ℂ := by
  rw [Fintype.sum_prod_type]
  have hterm (m n : ZMod d) : ⟪x, weylOp d m n u⟫_ℂ * ⟪weylOp d m n v, y⟫_ℂ =
      ∑ l : ZMod d, ∑ l' : ZMod d, star (x l) * y l' * u (l - n) * star (v (l' - n)) *
        ZMod.stdAddChar ((l - l') * m) := by
    simp only [PiLp.inner_apply, weylOp_apply, RCLike.inner_apply, starRingEnd_apply]
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun l' _ ↦ ?_
    have hc : ZMod.stdAddChar (m * l) * star (ZMod.stdAddChar (m * l') : ℂ) =
        ZMod.stdAddChar ((l - l') * m) := by
      rw [star_stdAddChar, ← AddChar.map_add_eq_mul]; congr 1; ring
    simp only [star_mul']
    calc _ = star (x l) * y l' * u (l - n) * star (v (l' - n)) *
          (star (halfPhase d m n) * halfPhase d m n) *
          (ZMod.stdAddChar (m * l) * star (ZMod.stdAddChar (m * l') : ℂ)) := by ring
      _ = _ := by rw [star_halfPhase_mul, mul_one, hc]
  simp_rw [hterm]; rw [Finset.sum_comm]
  have hsum_m (n : ZMod d) : ∑ m : ZMod d, ∑ l : ZMod d, ∑ l' : ZMod d,
        star (x l) * y l' * u (l - n) * star (v (l' - n)) * ZMod.stdAddChar ((l - l') * m) =
      ∑ l : ZMod d, (d : ℂ) * (star (x l) * y l) * (star (v (l - n)) * u (l - n)) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_stdAddChar_mul]
    simp only [sub_eq_zero, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  simp_rw [hsum_m]; rw [Finset.sum_comm]
  have hsum_n (l : ZMod d) :
      ∑ n : ZMod d, (d : ℂ) * (star (x l) * y l) * (star (v (l - n)) * u (l - n)) =
        (d : ℂ) * ⟪v, u⟫_ℂ * (y l * star (x l)) := by
    rw [← Finset.mul_sum, Fintype.sum_equiv (Equiv.subLeft l) _
      (fun k : ZMod d ↦ u k * star (v k)) fun n ↦ by simp [Equiv.subLeft_apply, mul_comm]]
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply]; ring
  simp_rw [hsum_n, ← Finset.mul_sum, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply]

/-- Sum of rank-one coherent-state operators equals `d * ‖ψ‖ ^ 2` times the identity. -/
theorem sum_rankOne_coherentState_eq_smul (ψ : EuclideanSpace ℂ (ZMod d)) :
    ∑ p : ZMod d × ZMod d, (InnerProductSpace.rankOne ℂ (coherentState d ψ p.1 p.2)
          (coherentState d ψ p.1 p.2) :
          EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d)) =
      ((d : ℂ) * (‖ψ‖ : ℂ) ^ 2) • 1 := by
  ext1 y; apply ext_inner_left ℂ; intro x
  simp only [LinearMap.sum_apply, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
    inner_sum, inner_smul_right, LinearMap.smul_apply, one_apply_eq_self]
  have hs := sum_inner_weylOp_mul_inner_weylOp ψ ψ x y
  simp_rw [mul_comm ⟪x, weylOp d _ _ ψ⟫_ℂ ⟪weylOp d _ _ ψ, y⟫_ℂ] at hs
  have hn : ⟪ψ, ψ⟫_ℂ = ((‖ψ‖ : ℂ) ^ 2) := by rw [inner_self_eq_norm_sq_to_K]; rfl
  simpa [coherentState_def, hn, mul_assoc] using hs

/-- Resolution of the identity (Eq. 593): for `‖ψ‖ = 1`, `d⁻¹ • ∑ p, |ψ_p⟩⟨ψ_p| = 1`. -/
theorem sum_rankOne_coherentState_eq_one {ψ : EuclideanSpace ℂ (ZMod d)} (hψ : ‖ψ‖ = 1) :
    (d : ℂ)⁻¹ • ∑ p : ZMod d × ZMod d, (InnerProductSpace.rankOne ℂ (coherentState d ψ p.1 p.2)
          (coherentState d ψ p.1 p.2) :
          EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d)) = 1 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [sum_rankOne_coherentState_eq_smul, hψ, Complex.ofReal_one, one_pow, mul_one, smul_smul,
    inv_mul_cancel₀ hd, one_smul]

end

/-! ### Transported Density Operators and Moyal Identity -/

/-- Weyl-transported operator $\rho(m, n) = U(m, n) \rho U(m, n)^\dagger$. -/
noncomputable def transportOp (d : ℕ) [NeZero d]
    (ρ : EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d)) (m n : ZMod d) :
    EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d) :=
  weylOp d m n ∘ₗ ρ ∘ₗ (weylOp d m n).adjoint

/-- Definitional formula for `transportOp`. -/
theorem transportOp_def (d : ℕ) [NeZero d]
    (ρ : EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d)) (m n : ZMod d) :
    transportOp d ρ m n = weylOp d m n ∘ₗ ρ ∘ₗ (weylOp d m n).adjoint := rfl

section
variable {d : ℕ} [NeZero d]

/-- Pointwise evaluation of `transportOp`. -/
@[simp, grind =]
theorem transportOp_apply (ρ : EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d))
    (m n : ZMod d) (φ : EuclideanSpace ℂ (ZMod d)) :
    transportOp d ρ m n φ = weylOp d m n (ρ ((weylOp d m n).adjoint φ)) := rfl

/-- Transporting $|ψ\rangle\langle ψ|$ yields $|\psi_{(m,n)}\rangle\langle\psi_{(m,n)}|$. -/
theorem transportOp_rankOne (ψ : EuclideanSpace ℂ (ZMod d)) (m n : ZMod d) :
    transportOp d (InnerProductSpace.rankOne ℂ ψ ψ :
        EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d)) m n =
      (InnerProductSpace.rankOne ℂ (coherentState d ψ m n) (coherentState d ψ m n) :
        EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d)) := by
  ext1 φ; simp only [transportOp_apply, ContinuousLinearMap.coe_coe,
    InnerProductSpace.rankOne_apply, LinearMap.adjoint_inner_right, map_smul, coherentState_def]

/-- Conjugation by `weylOp d m n` preserves trace. -/
@[simp]
theorem trace_transportOp (ρ : EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d))
    (m n : ZMod d) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod d)) (transportOp d ρ m n) =
      LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod d)) ρ := by
  rw [transportOp_def, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← mul_assoc,
    LinearMap.trace_mul_cycle, weylOp_adjoint_mul, one_mul]

/-- Weyl transport preserves `LinearMap.IsPositive`. -/
theorem isPositive_transportOp {ρ : EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d)}
    (hρ : ρ.IsPositive) (m n : ZMod d) : (transportOp d ρ m n).IsPositive :=
  hρ.conj_adjoint (weylOp d m n)

/-- Weyl transport preserves `QuantumInformation.IsDensityOperator`. -/
theorem isDensityOperator_transportOp
    {ρ : EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d)}
    (hρ : QuantumInformation.IsDensityOperator ρ) (m n : ZMod d) :
    QuantumInformation.IsDensityOperator (transportOp d ρ m n) :=
  (QuantumInformation.isDensityOperator_iff _).mpr
    ⟨isPositive_transportOp hρ.isPositive m n, (trace_transportOp ρ m n).trans hρ.trace_eq_one⟩

/-- Phase-space sum of Weyl-transported operators equals `d * Tr(ρ)` times the identity. -/
theorem sum_transportOp_eq_smul_trace
    (ρ : EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d)) :
    ∑ p : ZMod d × ZMod d, transportOp d ρ p.1 p.2 =
      ((d : ℂ) * LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod d)) ρ) • 1 := by
  let e := EuclideanSpace.basisFun (ZMod d) ℂ
  ext1 y; apply ext_inner_left ℂ; intro x
  simp only [LinearMap.sum_apply, transportOp_apply, inner_sum, LinearMap.smul_apply,
    one_apply_eq_self, inner_smul_right]
  have hpoint (p : ZMod d × ZMod d) :
      ⟪x, weylOp d p.1 p.2 (ρ ((weylOp d p.1 p.2).adjoint y))⟫_ℂ = ∑ i : ZMod d, ∑ j : ZMod d,
        ⟪e i, ρ (e j)⟫_ℂ * (⟪x, weylOp d p.1 p.2 (e i)⟫_ℂ * ⟪weylOp d p.1 p.2 (e j), y⟫_ℂ) := by
    have hrow (j : ZMod d) : ⟪x, weylOp d p.1 p.2 (ρ (e j))⟫_ℂ =
        ∑ i : ZMod d, ⟪e i, ρ (e j)⟫_ℂ * ⟪x, weylOp d p.1 p.2 (e i)⟫_ℂ := by
      conv_lhs => rw [← e.sum_repr' (ρ (e j)), map_sum, inner_sum]
      simp only [map_smul, inner_smul_right, mul_comm]
    conv_lhs => rw [← e.sum_repr' ((weylOp d p.1 p.2).adjoint y), map_sum, map_sum, inner_sum]
    simp only [map_smul, inner_smul_right, hrow, LinearMap.adjoint_inner_right, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      ring
  simp_rw [hpoint]; rw [Finset.sum_comm]
  have hsum_i (i : ZMod d) : ∑ p : ZMod d × ZMod d, ∑ j : ZMod d,
        ⟪e i, ρ (e j)⟫_ℂ * (⟪x, weylOp d p.1 p.2 (e i)⟫_ℂ * ⟪weylOp d p.1 p.2 (e j), y⟫_ℂ) =
      (d : ℂ) * ⟪e i, ρ (e i)⟫_ℂ * ⟪x, y⟫_ℂ := by
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · rw [← Finset.mul_sum, sum_inner_weylOp_mul_inner_weylOp, ket_inner]; simp; ring
    · intro j _ hji
      rw [← Finset.mul_sum, sum_inner_weylOp_mul_inner_weylOp, ket_inner]; simp [hji]
    · exact fun hi ↦ absurd (Finset.mem_univ _) hi
  simp_rw [hsum_i, ← Finset.sum_mul]; rw [LinearMap.trace_eq_sum_inner ρ e, ← Finset.mul_sum]

/-- Resolution of the identity for any unit-trace operator: `d⁻¹ • ∑ p, ρ(p.1, p.2) = 1`. -/
theorem sum_transportOp_eq_one_of_trace
    {ρ : EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d)}
    (hρ : LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod d)) ρ = 1) :
    (d : ℂ)⁻¹ • ∑ p : ZMod d × ZMod d, transportOp d ρ p.1 p.2 = 1 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [sum_transportOp_eq_smul_trace, hρ, mul_one, smul_smul, inv_mul_cancel₀ hd, one_smul]

/-- Resolution of the identity for transported density operators (Eq. 598). -/
theorem sum_transportOp_eq_one
    {ρ : EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d)}
    (hρ : QuantumInformation.IsDensityOperator ρ) :
    (d : ℂ)⁻¹ • ∑ p : ZMod d × ZMod d, transportOp d ρ p.1 p.2 = 1 :=
  sum_transportOp_eq_one_of_trace hρ.trace_eq_one

/-- Linear resolution pairing for transported density operators (repaired Eq. 603). -/
theorem sum_inner_transportOp_eq
    {ρ : EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d)}
    (hρ : QuantumInformation.IsDensityOperator ρ) (φ φ' : EuclideanSpace ℂ (ZMod d)) :
    (d : ℂ)⁻¹ * ∑ p : ZMod d × ZMod d, ⟪φ, transportOp d ρ p.1 p.2 φ'⟫_ℂ = ⟪φ, φ'⟫_ℂ := by
  have h := congrArg (fun T : EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d) ↦
    ⟪φ, T φ'⟫_ℂ) (sum_transportOp_eq_one hρ)
  simpa only [LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_right, inner_sum,
    one_apply_eq_self] using h

/-- Moyal overlap identity: `d⁻¹ * ∑ p, ‖⟪φ, ψ_p⟫_ℂ‖ ^ 2 = ‖φ‖ ^ 2 * ‖ψ‖ ^ 2`. -/
theorem moyal_identity (φ ψ : EuclideanSpace ℂ (ZMod d)) :
    (d : ℝ)⁻¹ * ∑ p : ZMod d × ZMod d, ‖⟪φ, coherentState d ψ p.1 p.2⟫_ℂ‖ ^ 2 =
      ‖φ‖ ^ 2 * ‖ψ‖ ^ 2 := by
  have hs := congrArg Complex.re (sum_inner_weylOp_mul_inner_weylOp ψ ψ φ φ)
  have ht (p : ZMod d × ZMod d) : (⟪φ, weylOp d p.1 p.2 ψ⟫_ℂ * ⟪weylOp d p.1 p.2 ψ, φ⟫_ℂ).re =
      ‖⟪φ, coherentState d ψ p.1 p.2⟫_ℂ‖ ^ 2 := by
    rw [coherentState_def, ← inner_conj_symm (weylOp d p.1 p.2 ψ) φ, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [Complex.re_sum] at hs; simp_rw [ht] at hs
  rw [show ((d : ℂ) * ⟪ψ, ψ⟫_ℂ * ⟪φ, φ⟫_ℂ).re = (d : ℝ) * ‖ψ‖ ^ 2 * ‖φ‖ ^ 2 by
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    change ((d : ℂ) * ((‖ψ‖ : ℝ) : ℂ) ^ 2 * ((‖φ‖ : ℝ) : ℂ) ^ 2).re = _; norm_cast] at hs
  rw [hs]; field_simp [Nat.cast_ne_zero.mpr (NeZero.ne d)]

end

/-! ### Gabor Transform and Reproducing Kernel -/

/-- Gabor representation $\Phi(m, n) = \langle \psi_{(m, n)} \mid \phi \rangle$ (Eq. 621). -/
noncomputable def gaborTransform (d : ℕ) [NeZero d] (ψ φ : EuclideanSpace ℂ (ZMod d))
    (p : ZMod d × ZMod d) : ℂ := ⟪coherentState d ψ p.1 p.2, φ⟫_ℂ

/-- Definitional formula for `gaborTransform`. -/
theorem gaborTransform_def (d : ℕ) [NeZero d] (ψ φ : EuclideanSpace ℂ (ZMod d))
    (p : ZMod d × ZMod d) : gaborTransform d ψ φ p = ⟪coherentState d ψ p.1 p.2, φ⟫_ℂ := rfl

/-- Coherent-state reproducing kernel $K_\psi((m, n), (m', n'))$. -/
noncomputable def reproducingKernel (d : ℕ) [NeZero d] (ψ : EuclideanSpace ℂ (ZMod d))
    (p p' : ZMod d × ZMod d) : ℂ := ⟪coherentState d ψ p.1 p.2, coherentState d ψ p'.1 p'.2⟫_ℂ

/-- Definitional formula for `reproducingKernel`. -/
theorem reproducingKernel_def (d : ℕ) [NeZero d] (ψ : EuclideanSpace ℂ (ZMod d))
    (p p' : ZMod d × ZMod d) :
    reproducingKernel d ψ p p' = ⟪coherentState d ψ p.1 p.2, coherentState d ψ p'.1 p'.2⟫_ℂ := rfl

/-- Correlation factor $\Psi(m, n)$ in Eq. (656). -/
noncomputable def kernelCorr (d : ℕ) [NeZero d] (ψ : EuclideanSpace ℂ (ZMod d))
    (m n : ZMod d) : ℂ :=
  ∑ l : ZMod d, ZMod.stdAddChar (-(m * l)) * star (ψ (l - n)) * ψ l

/-- Definitional formula for `kernelCorr`. -/
theorem kernelCorr_def (d : ℕ) [NeZero d] (ψ : EuclideanSpace ℂ (ZMod d)) (m n : ZMod d) :
    kernelCorr d ψ m n = ∑ l : ZMod d, ZMod.stdAddChar (-(m * l)) * star (ψ (l - n)) * ψ l := rfl

section
variable {d : ℕ} [NeZero d]

/-- Pointwise evaluation of `gaborTransform`. -/
@[simp, grind =]
theorem gaborTransform_apply (ψ φ : EuclideanSpace ℂ (ZMod d)) (p : ZMod d × ZMod d) :
    gaborTransform d ψ φ p = ⟪coherentState d ψ p.1 p.2, φ⟫_ℂ := rfl

/-- Explicit sum formula (Eq. 611) for the Gabor transform. -/
theorem gaborTransform_eq_sum (ψ φ : EuclideanSpace ℂ (ZMod d)) (m n : ZMod d) :
    gaborTransform d ψ φ (m, n) =
      ∑ l : ZMod d,
        star (halfPhase d m n) * ZMod.stdAddChar (-(m * l)) * star (ψ (l - n)) * φ l := by
  simp only [gaborTransform_apply, PiLp.inner_apply, coherentState_apply, RCLike.inner_apply,
    starRingEnd_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; simp only [star_mul']; rw [star_stdAddChar]; ring

/-- Pointwise evaluation of `reproducingKernel`. -/
@[simp, grind =]
theorem reproducingKernel_apply (ψ : EuclideanSpace ℂ (ZMod d)) (p p' : ZMod d × ZMod d) :
    reproducingKernel d ψ p p' = ⟪coherentState d ψ p.1 p.2, coherentState d ψ p'.1 p'.2⟫_ℂ := rfl

/-- Diagonal value of the reproducing kernel for a unit vector `ψ`. -/
theorem reproducingKernel_self {ψ : EuclideanSpace ℂ (ZMod d)} (hψ : ‖ψ‖ = 1)
    (p : ZMod d × ZMod d) : reproducingKernel d ψ p p = 1 := by
  rw [reproducingKernel_apply, inner_coherentState_coherentState, inner_self_eq_norm_sq_to_K, hψ]
  simp

/-- Conjugate symmetry of the reproducing kernel. -/
theorem reproducingKernel_conj_symm (ψ : EuclideanSpace ℂ (ZMod d)) (p p' : ZMod d × ZMod d) :
    star (reproducingKernel d ψ p' p) = reproducingKernel d ψ p p' := inner_conj_symm _ _

/-- For a unit fiducial vector `ψ`, the Gabor transform scales squared $L^2$-norms by `d`:
`‖φ‖ ^ 2 = d⁻¹ * ∑ p, ‖gaborTransform d ψ φ p‖ ^ 2`. -/
theorem gaborTransform_isometry {ψ : EuclideanSpace ℂ (ZMod d)} (hψ : ‖ψ‖ = 1)
    (φ : EuclideanSpace ℂ (ZMod d)) :
    ‖φ‖ ^ 2 = (d : ℝ)⁻¹ * ∑ p : ZMod d × ZMod d, ‖gaborTransform d ψ φ p‖ ^ 2 := by
  have hm := moyal_identity φ ψ; rw [hψ, one_pow, mul_one] at hm; rw [← hm]
  refine congrArg ((d : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun p _ ↦ ?_)
  rw [gaborTransform_apply, norm_inner_symm]

/-- Reconstruction of any `φ ∈ L²(ℤ_d)` from its Gabor transform with respect to a unit fiducial
vector `ψ`. -/
theorem gaborTransform_inversion {ψ : EuclideanSpace ℂ (ZMod d)} (hψ : ‖ψ‖ = 1)
    (φ : EuclideanSpace ℂ (ZMod d)) :
    (d : ℂ)⁻¹ • ∑ p : ZMod d × ZMod d,
        gaborTransform d ψ φ p • coherentState d ψ p.1 p.2 = φ := by
  have h := congrArg (fun T : EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d) ↦ T φ)
    (sum_rankOne_coherentState_eq_one hψ)
  simpa only [LinearMap.smul_apply, LinearMap.sum_apply, ContinuousLinearMap.coe_coe,
    InnerProductSpace.rankOne_apply, gaborTransform_apply, one_apply_eq_self] using h

/-- Pointwise evaluation of the Gabor inversion formula. -/
theorem gaborTransform_inversion_apply {ψ : EuclideanSpace ℂ (ZMod d)} (hψ : ‖ψ‖ = 1)
    (φ : EuclideanSpace ℂ (ZMod d)) (l : ZMod d) :
    (d : ℂ)⁻¹ * ∑ p : ZMod d × ZMod d, gaborTransform d ψ φ p * coherentState d ψ p.1 p.2 l =
      φ l := by
  have h := congrArg (fun v : EuclideanSpace ℂ (ZMod d) ↦ v l) (gaborTransform_inversion hψ φ)
  simpa [PiLp.smul_apply, Finset.sum_apply, smul_eq_mul] using h

/-- Irreducibility of the Weyl displacement family on $L^2(\mathbb{Z}_d)$: any complex submodule
invariant under all `weylOp d m n` is either `⊥` or `⊤`. -/
theorem irreducible_weylOp (W : Submodule ℂ (EuclideanSpace ℂ (ZMod d)))
    (hW : ∀ m n : ZMod d, ∀ v ∈ W, weylOp d m n v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · refine Or.inr (eq_top_iff.mpr fun φ _ ↦ ?_)
    obtain ⟨ψ, hψW, hψ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    let ψ₁ : EuclideanSpace ℂ (ZMod d) := ((‖ψ‖ : ℂ)⁻¹) • ψ
    have hψ₁W : ψ₁ ∈ W := W.smul_mem _ hψW
    have hnorm : ‖ψ₁‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hψ0)]
    rw [← gaborTransform_inversion hnorm φ]
    exact W.smul_mem _ (W.sum_mem fun p _ ↦ W.smul_mem _ (hW p.1 p.2 ψ₁ hψ₁W))

/-- Reproducing-kernel identity for the Gabor transform with respect to a unit fiducial vector
`ψ`. -/
theorem gaborTransform_reproducing {ψ : EuclideanSpace ℂ (ZMod d)} (hψ : ‖ψ‖ = 1)
    (φ : EuclideanSpace ℂ (ZMod d)) (p : ZMod d × ZMod d) :
    gaborTransform d ψ φ p = (d : ℂ)⁻¹ *
        ∑ p' : ZMod d × ZMod d, reproducingKernel d ψ p p' * gaborTransform d ψ φ p' := by
  conv_lhs => rw [gaborTransform_apply, ← gaborTransform_inversion hψ φ]
  simp only [inner_smul_right, inner_sum, reproducingKernel_apply, gaborTransform_apply]
  congr 1; exact Finset.sum_congr rfl fun p' _ ↦ mul_comm _ _

/-- Factorization of `reproducingKernel` into `halfPhase`, `ZMod.stdAddChar`, and `kernelCorr`. -/
theorem reproducingKernel_eq_factor (ψ : EuclideanSpace ℂ (ZMod d)) (m n m' n' : ZMod d) :
    reproducingKernel d ψ (m, n) (m', n') =
      star (halfPhase d m n) * halfPhase d m' n' * ZMod.stdAddChar (-((m - m') * n')) *
        kernelCorr d ψ (m - m') (n - n') := by
  rw [reproducingKernel_apply, ← gaborTransform_apply, gaborTransform_eq_sum]
  simp only [coherentState_apply, kernelCorr_def, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight n') _ _ fun l ↦ ?_
  have hc : ZMod.stdAddChar (-((m - m') * n')) * ZMod.stdAddChar (-((m - m') * (l - n'))) =
      ZMod.stdAddChar (-(m * l)) * ZMod.stdAddChar (m' * l) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; congr 1; ring
  simp only [Equiv.subRight_apply, show l - n' - (n - n') = l - n by ring]
  rw [show star (halfPhase d m n) * ZMod.stdAddChar (-(m * l)) * star (ψ (l - n)) *
      (halfPhase d m' n' * ZMod.stdAddChar (m' * l) * ψ (l - n')) =
    star (halfPhase d m n) * halfPhase d m' n' * (ZMod.stdAddChar (-(m * l)) *
      ZMod.stdAddChar (m' * l)) * star (ψ (l - n)) * ψ (l - n') by ring, ← hc]; ring

end

/-! ### Fiducial Vector Examples (Section 3, L663–723) -/

private lemma stdAddChar_eq_cexp {d : ℕ} [NeZero d] (k : ℤ) : ZMod.stdAddChar (k : ZMod d) =
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (d : ℂ)) := by rw [ZMod.stdAddChar_coe]

private lemma star_halfPhase_mul_halfPhase {d : ℕ} (m n m' n' : ZMod d) :
    star (halfPhase d m n) * halfPhase d m' n' = Complex.exp (Complex.I * Real.pi *
      ((m.val : ℂ) * (n.val : ℂ) - (m'.val : ℂ) * (n'.val : ℂ)) / (d : ℂ)) := by
  have hs : star (halfPhase d m n) =
      Complex.exp (Complex.I * Real.pi * (m.val : ℂ) * (n.val : ℂ) / (d : ℂ)) := by
    change starRingEnd ℂ (halfPhase d m n) = _; rw [halfPhase_def, ← Complex.exp_conj]
    congr 1; simp [map_div₀, map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
  rw [hs, halfPhase_def, ← Complex.exp_add]; congr 1; ring

/-- Exponential factorization of the reproducing kernel $K_\psi((m, n), (m', n')) =
e^{i\pi (m(n - n') - (m - m')n') / d} \Psi(m - m', n - n')$. -/
theorem reproducingKernel_eq_exp_mul_kernelCorr {d : ℕ} [NeZero d]
    (ψ : EuclideanSpace ℂ (ZMod d)) (m n m' n' : ZMod d) :
    reproducingKernel d ψ (m, n) (m', n') =
      Complex.exp (Complex.I * Real.pi *
        ((m.val : ℂ) * ((n.val : ℂ) - n'.val) - ((m.val : ℂ) - m'.val) * n'.val) / (d : ℂ)) *
        kernelCorr d ψ (m - m') (n - n') := by
  rw [reproducingKernel_eq_factor, star_halfPhase_mul_halfPhase,
    show (-((m - m') * n') : ZMod d) =
      ((-(((m.val : ℤ) - m'.val) * n'.val) : ℤ) : ZMod d) from by
        push_cast; simp only [ZMod.natCast_zmod_val],
    stdAddChar_eq_cexp, ← Complex.exp_add]
  congr 1; congr 1; push_cast; ring

private lemma star_inv_sqrt_mul_self (d : ℕ) :
    star (Real.sqrt d : ℂ)⁻¹ * (Real.sqrt d : ℂ)⁻¹ = (d : ℂ)⁻¹ := by
  rw [show star (Real.sqrt d : ℂ)⁻¹ = (Real.sqrt d : ℂ)⁻¹ by simp [Complex.conj_ofReal],
    ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg d),
    Complex.ofReal_natCast]

/-- Constant fiducial vector $\phi(l) = 1/\sqrt{d}$ (Eq. 665). -/
noncomputable def constFiducial (d : ℕ) : EuclideanSpace ℂ (ZMod d) :=
  WithLp.toLp 2 fun _ ↦ (Real.sqrt d : ℂ)⁻¹

/-- Pointwise evaluation of `constFiducial`. -/
@[simp, grind =]
theorem constFiducial_apply (d : ℕ) (l : ZMod d) : constFiducial d l = (Real.sqrt d : ℂ)⁻¹ := rfl

/-- Kronecker fiducial vector $\phi_{k_0}(l) = \delta_{l, k_0}$ (Eq. 674). -/
noncomputable def kroneckerFiducial (d : ℕ) [NeZero d] (k₀ : ZMod d) :
    EuclideanSpace ℂ (ZMod d) := EuclideanSpace.basisFun (ZMod d) ℂ k₀

/-- Definitional formula for `kroneckerFiducial`. -/
theorem kroneckerFiducial_def (d : ℕ) [NeZero d] (k₀ : ZMod d) :
    kroneckerFiducial d k₀ = EuclideanSpace.basisFun (ZMod d) ℂ k₀ := rfl

/-- Discrete plane-wave fiducial vector $\phi_{k_0}(l) = d^{-1/2} e^{2\pi i k_0 l / d}$
(Eq. 683). -/
noncomputable def planeWaveFiducial (d : ℕ) [NeZero d] (k₀ : ZMod d) :
    EuclideanSpace ℂ (ZMod d) := fourierVec d k₀

/-- Definitional formula for `planeWaveFiducial`. -/
theorem planeWaveFiducial_def (d : ℕ) [NeZero d] (k₀ : ZMod d) :
    planeWaveFiducial d k₀ = fourierVec d k₀ := rfl

/-- Periodization of `g : ℤ → ℂ` onto `ZMod d` (Eq. 691). -/
noncomputable def periodizeSeq (d : ℕ) (g : ℤ → ℂ) : EuclideanSpace ℂ (ZMod d) :=
  WithLp.toLp 2 fun l ↦ ∑' m : ℤ, g ((l.val : ℤ) + m * (d : ℤ))

/-- Pointwise evaluation of `periodizeSeq`. -/
@[simp, grind =]
theorem periodizeSeq_apply (d : ℕ) (g : ℤ → ℂ) (l : ZMod d) :
    periodizeSeq d g l = ∑' m : ℤ, g ((l.val : ℤ) + m * (d : ℤ)) := rfl

/-- Periodicity of the integer shift series `x ↦ ∑' m : ℤ, g (x + m * d)`. -/
theorem periodizeSeq_periodic (d : ℕ) (g : ℤ → ℂ) (x : ℤ) :
    (∑' m : ℤ, g (x + (d : ℤ) + m * (d : ℤ))) = ∑' m : ℤ, g (x + m * (d : ℤ)) := by
  rw [← (Equiv.addRight (1 : ℤ)).tsum_eq fun m ↦ g (x + m * (d : ℤ))]
  exact tsum_congr fun m ↦ by change g (x + d + m * d) = g (x + (m + 1) * d); ring_nf

/-- Unnormalized discrete periodized Gaussian sequence using `jacobiTheta₂` (Eq. 696). -/
noncomputable def gaussianRaw (d : ℕ) (κ : ℝ) : EuclideanSpace ℂ (ZMod d) :=
  WithLp.toLp 2 fun l ↦ jacobiTheta₂ ((l.val : ℂ) / (d : ℂ)) (Complex.I / ((κ : ℂ) * (d : ℂ)))

/-- Pointwise evaluation of `gaussianRaw`. -/
@[simp, grind =]
theorem gaussianRaw_apply (d : ℕ) (κ : ℝ) (l : ZMod d) : gaussianRaw d κ l =
    jacobiTheta₂ ((l.val : ℂ) / (d : ℂ)) (Complex.I / ((κ : ℂ) * (d : ℂ))) := rfl

/-- $L^2$-normalized discrete periodized Gaussian fiducial vector (`‖gaussianFiducial d κ‖ = 1`
for `κ > 0`). -/
noncomputable def gaussianFiducial (d : ℕ) [NeZero d] (κ : ℝ) : EuclideanSpace ℂ (ZMod d) :=
  ((‖gaussianRaw d κ‖ : ℂ)⁻¹) • gaussianRaw d κ

/-- Gaussian sequence scaled by the paper's prefactor $\vartheta_3(0, 2i/(\kappa d))^{-1/2}$. -/
noncomputable def gaussianPaperScaled (d : ℕ) (κ : ℝ) : EuclideanSpace ℂ (ZMod d) :=
  ((Real.sqrt (jacobiTheta₂ 0 (2 * Complex.I / ((κ : ℂ) * (d : ℂ)))).re : ℂ)⁻¹) •
    gaussianRaw d κ

/-- Unnormalized discrete von Mises vector $\exp(\lambda \cos(2\pi l / d))$ (Eq. 721). -/
noncomputable def vonMisesRaw (d : ℕ) (lam : ℝ) : EuclideanSpace ℂ (ZMod d) :=
  WithLp.toLp 2 fun l ↦ (Real.exp (lam * Real.cos (2 * Real.pi * (l.val : ℝ) / (d : ℝ))) : ℂ)

/-- Pointwise evaluation of `vonMisesRaw`. -/
@[simp, grind =]
theorem vonMisesRaw_apply (d : ℕ) (lam : ℝ) (l : ZMod d) : vonMisesRaw d lam l =
    (Real.exp (lam * Real.cos (2 * Real.pi * (l.val : ℝ) / (d : ℝ))) : ℂ) := rfl

/-- The unnormalized von Mises vector is always nonzero (its `l = 0` entry is positive). -/
theorem vonMisesRaw_ne_zero {d : ℕ} (lam : ℝ) : vonMisesRaw d lam ≠ 0 := by
  intro h0; have hval : vonMisesRaw d lam 0 = 0 := by rw [h0]; rfl
  rw [vonMisesRaw_apply, Complex.ofReal_eq_zero] at hval; exact (Real.exp_pos _).ne' hval

/-- $L^2$-normalized discrete von Mises fiducial vector (`‖vonMisesFiducial d lam‖ = 1`). -/
noncomputable def vonMisesFiducial (d : ℕ) [NeZero d] (lam : ℝ) : EuclideanSpace ℂ (ZMod d) :=
  ((‖vonMisesRaw d lam‖ : ℂ)⁻¹) • vonMisesRaw d lam

/-- Von Mises vector scaled by the paper's prefactor $(d\,I_0(2\lambda))^{-1/2}$ (Eq. 721). -/
noncomputable def vonMisesPaperScaled (d : ℕ) (lam : ℝ) : EuclideanSpace ℂ (ZMod d) :=
  ((Real.sqrt ((d : ℝ) * Real.besselI 0 (2 * lam)) : ℂ)⁻¹) • vonMisesRaw d lam

/-- Pointwise evaluation of `vonMisesPaperScaled`. -/
@[simp, grind =]
theorem vonMisesPaperScaled_apply (d : ℕ) (lam : ℝ) (l : ZMod d) : vonMisesPaperScaled d lam l =
    ((Real.sqrt ((d : ℝ) * Real.besselI 0 (2 * lam)) : ℂ)⁻¹) *
      (Real.exp (lam * Real.cos (2 * Real.pi * (l.val : ℝ) / (d : ℝ))) : ℂ) := rfl

section
variable {d : ℕ} [NeZero d]

/-- The constant fiducial vector has unit norm. -/
@[simp]
theorem norm_constFiducial : ‖constFiducial d‖ = 1 := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, PiLp.norm_sq_eq_of_L2]
  simp only [constFiducial_apply, norm_inv, Complex.norm_real, Real.norm_of_nonneg
    (Real.sqrt_nonneg _), Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg d), mul_inv_cancel₀ hd]

/-- Reproducing kernel for the constant fiducial vector (Eq. 670 with corrected exponent sign). -/
theorem reproducingKernel_constFiducial (m n m' n' : ZMod d) :
    reproducingKernel d (constFiducial d) (m, n) (m', n') = if m = m' then
      Complex.exp (Complex.I * Real.pi * (m.val : ℂ) * ((n.val : ℂ) - (n'.val : ℂ)) / (d : ℂ))
      else 0 := by
  rw [reproducingKernel_eq_factor]
  have hcorr : kernelCorr d (constFiducial d) (m - m') (n - n') = if m = m' then 1 else 0 := by
    rw [kernelCorr_def, show (∑ l : ZMod d, ZMod.stdAddChar (-((m - m') * l)) *
        star (constFiducial d (l - (n - n'))) * constFiducial d l) =
      (d : ℂ)⁻¹ * ∑ l : ZMod d, ZMod.stdAddChar ((-(m - m')) * l) by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [constFiducial_apply, constFiducial_apply, mul_assoc, star_inv_sqrt_mul_self,
          mul_comm _ (d : ℂ)⁻¹, neg_mul], sum_stdAddChar_mul]
    by_cases hmm' : m = m'
    · subst hmm'; simp [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne d) : (d : ℂ) ≠ 0)]
    · simp [hmm', sub_ne_zero.mpr (Ne.symm hmm')]
  rw [hcorr]; by_cases hmm' : m = m'
  · subst hmm'; simp only [sub_self, zero_mul, neg_zero, AddChar.map_zero_eq_one, mul_one,
      ↓reduceIte, star_halfPhase_mul_halfPhase]; congr 2; ring
  · simp [hmm']

/-- Pointwise evaluation of `kroneckerFiducial`. -/
@[simp, grind =]
theorem kroneckerFiducial_apply (k₀ l : ZMod d) :
    kroneckerFiducial d k₀ l = if l = k₀ then 1 else 0 := by
  classical
  simp [kroneckerFiducial_def, EuclideanSpace.basisFun_apply, PiLp.single_apply]

/-- The Kronecker fiducial vector has unit norm. -/
@[simp]
theorem norm_kroneckerFiducial (k₀ : ZMod d) : ‖kroneckerFiducial d k₀‖ = 1 :=
  (EuclideanSpace.basisFun (ZMod d) ℂ).orthonormal.norm_eq_one k₀

/-- Reproducing kernel for the Kronecker fiducial vector in canonical phase form. -/
theorem reproducingKernel_kroneckerFiducial_eq_phase (k₀ m n m' n' : ZMod d) :
    reproducingKernel d (kroneckerFiducial d k₀) (m, n) (m', n') =
      if n = n' then star (halfPhase d m n) * halfPhase d m' n *
        ZMod.stdAddChar (-((m - m') * (k₀ + n))) else 0 := by
  rw [reproducingKernel_apply]; simp only [PiLp.inner_apply, coherentState_apply,
    RCLike.inner_apply, starRingEnd_apply, kroneckerFiducial_apply]
  by_cases hnn' : n = n'
  · subst hnn'; rw [Finset.sum_eq_single (k₀ + n)]
    · simp only [add_sub_cancel_right, ↓reduceIte, mul_one, star_mul', star_stdAddChar]
      rw [mul_mul_mul_comm, mul_comm (halfPhase d m' n), ← AddChar.map_add_eq_mul]; congr 2; ring
    · intro l _ hl; simp [show l - n ≠ k₀ from fun h ↦ hl (by rw [← h]; ring)]
    · exact fun hk ↦ absurd (Finset.mem_univ _) hk
  · simp only [hnn', ↓reduceIte]; refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases h1 : l - n' = k₀
    · simp [h1, show l - n ≠ k₀ from fun h ↦ hnn' (by linear_combination h1 - h)]
    · simp [h1]

/-- Reproducing kernel for the Kronecker fiducial vector (matching Eqs. 555 and 562 with
exact factor $2 k_0 + n$). -/
theorem reproducingKernel_kroneckerFiducial (k₀ m n m' n' : ZMod d) :
    reproducingKernel d (kroneckerFiducial d k₀) (m, n) (m', n') = if n = n' then
      Complex.exp (-Complex.I * Real.pi *
        (((m.val : ℂ) - m'.val) * (2 * (k₀.val : ℂ) + n.val)) / (d : ℂ)) else 0 := by
  rw [reproducingKernel_kroneckerFiducial_eq_phase]
  by_cases hnn' : n = n'
  · subst hnn'; simp only [↓reduceIte]
    have hz : (-((m - m') * (k₀ + n)) : ZMod d) =
        ((-(((m.val : ℤ) - m'.val) * ((k₀.val : ℤ) + n.val)) : ℤ) : ZMod d) := by
      push_cast; simp only [ZMod.natCast_zmod_val]
    rw [star_halfPhase_mul_halfPhase, hz, stdAddChar_eq_cexp, ← Complex.exp_add]
    congr 1; push_cast; ring
  · simp [hnn']

/-- Pointwise evaluation of `planeWaveFiducial`. -/
@[simp, grind =]
theorem planeWaveFiducial_apply (k₀ l : ZMod d) :
    planeWaveFiducial d k₀ l = (Real.sqrt d : ℂ)⁻¹ * ZMod.stdAddChar (k₀ * l) := rfl

/-- The plane-wave fiducial vector has unit norm. -/
@[simp]
theorem norm_planeWaveFiducial (k₀ : ZMod d) : ‖planeWaveFiducial d k₀‖ = 1 := by
  rw [planeWaveFiducial_def, ← fourierBasis_apply k₀]
  exact (fourierBasis d).orthonormal.norm_eq_one k₀

/-- Reproducing kernel for the plane-wave fiducial vector (Eq. 687). -/
theorem reproducingKernel_planeWaveFiducial (k₀ m n m' n' : ZMod d) :
    reproducingKernel d (planeWaveFiducial d k₀) (m, n) (m', n') =
      if m = m' then Complex.exp (-Complex.I * Real.pi *
        (((n'.val : ℂ) - n.val) * ((m.val : ℂ) + 2 * (k₀.val : ℂ))) / (d : ℂ)) else 0 := by
  rw [reproducingKernel_eq_factor]
  have hcorr : kernelCorr d (planeWaveFiducial d k₀) (m - m') (n - n') =
      if m = m' then ZMod.stdAddChar (k₀ * (n - n')) else 0 := by
    rw [kernelCorr_def, show (∑ l : ZMod d, ZMod.stdAddChar (-((m - m') * l)) *
        star (planeWaveFiducial d k₀ (l - (n - n'))) * planeWaveFiducial d k₀ l) =
      (d : ℂ)⁻¹ * ZMod.stdAddChar (k₀ * (n - n')) *
        ∑ l : ZMod d, ZMod.stdAddChar ((-(m - m')) * l) by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [planeWaveFiducial_apply, star_mul', star_stdAddChar]
        have hc : ZMod.stdAddChar (-((m - m') * l)) * ZMod.stdAddChar (-(k₀ * (l - (n - n')))) *
            ZMod.stdAddChar (k₀ * l) =
            ZMod.stdAddChar (k₀ * (n - n')) * ZMod.stdAddChar ((-(m - m')) * l) := by
          rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
          congr 1; ring
        rw [mul_assoc (d : ℂ)⁻¹, ← hc, ← star_inv_sqrt_mul_self d]; ring, sum_stdAddChar_mul]
    have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    by_cases hmm' : m = m'
    · subst hmm'; simp only [sub_self, neg_zero, ↓reduceIte]; field_simp [hd]
    · simp [hmm', sub_ne_zero.mpr (Ne.symm hmm')]
  rw [hcorr]; by_cases hmm' : m = m'
  · subst hmm'; simp only [sub_self, zero_mul, neg_zero, AddChar.map_zero_eq_one, mul_one,
      ↓reduceIte]
    have hz : (k₀ * (n - n') : ZMod d) =
        ((-((k₀.val : ℤ) * ((n'.val : ℤ) - n.val)) : ℤ) : ZMod d) := by
      push_cast; simp only [ZMod.natCast_zmod_val]; ring
    rw [star_halfPhase_mul_halfPhase, hz, stdAddChar_eq_cexp, ← Complex.exp_add]
    congr 1; push_cast; ring
  · simp [hmm']

/-- Any $\ell^1(\mathbb{Z})$ sequence `g` gives unconditionally convergent periodization sums. -/
theorem summable_periodize_shift {g : ℤ → ℂ} (hg : Summable g) (l : ZMod d) :
    Summable fun m : ℤ ↦ g ((l.val : ℤ) + m * (d : ℤ)) :=
  hg.comp_injective fun _ _ h ↦
    mul_right_cancel₀ (Int.natCast_ne_zero.mpr (NeZero.ne d)) (add_left_cancel h)

private lemma jacobiTheta₂_term_zero_imag {c κ : ℝ} (hκ : 0 < κ) (n : ℤ) :
    jacobiTheta₂_term n 0 ((c : ℂ) * Complex.I / ((κ : ℂ) * (d : ℂ))) =
      (Real.exp (-c * Real.pi * (n : ℝ) ^ 2 / (κ * (d : ℝ))) : ℂ) := by
  have hκd : (κ : ℂ) * (d : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hκ.ne') (Nat.cast_ne_zero.mpr (NeZero.ne d))
  rw [jacobiTheta₂_term, mul_zero, zero_add]
  have hexp : Real.pi * Complex.I * (n : ℂ) ^ 2 * ((c : ℂ) * Complex.I / ((κ : ℂ) * (d : ℂ))) =
      ((-c * Real.pi * (n : ℝ) ^ 2 / (κ * (d : ℝ)) : ℝ) : ℂ) := by
    push_cast; calc _ = (c * Real.pi * (n : ℂ) ^ 2 / ((κ : ℂ) * (d : ℂ))) *
        (Complex.I * Complex.I) := by ring
      _ = _ := by rw [Complex.I_mul_I, mul_neg_one]; field_simp [hκd]
  rw [hexp, ← Complex.ofReal_exp]

private lemma one_le_jacobiTheta₂_zero_imag_re {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    1 ≤ (jacobiTheta₂ 0 ((c : ℂ) * Complex.I / ((κ : ℂ) * (d : ℂ)))).re := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have him : 0 < ((c : ℂ) * Complex.I / ((κ : ℂ) * (d : ℂ))).im := by
    rw [show (c : ℂ) * Complex.I / ((κ : ℂ) * (d : ℂ)) =
      (((c / (κ * d)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.mul_I_im, Complex.ofReal_re]; positivity
  have hsumC := (summable_jacobiTheta₂_term_iff 0
    ((c : ℂ) * Complex.I / ((κ : ℂ) * (d : ℂ)))).mpr him
  simp_rw [jacobiTheta₂_term_zero_imag hκ] at hsumC
  rw [jacobiTheta₂, show (∑' n : ℤ, jacobiTheta₂_term n 0
      ((c : ℂ) * Complex.I / ((κ : ℂ) * (d : ℂ)))) =
    ((∑' n : ℤ, Real.exp (-c * Real.pi * (n : ℝ) ^ 2 / (κ * (d : ℝ))) : ℝ) : ℂ) by
      simp_rw [jacobiTheta₂_term_zero_imag hκ, Complex.ofReal_tsum], Complex.ofReal_re]
  simpa using (Complex.summable_ofReal.mp hsumC).le_tsum (0 : ℤ) fun n _ ↦ (Real.exp_pos _).le

/-- Series expansion of `gaussianRaw` matching the numerator of Eq. (696). -/
theorem gaussianRaw_eq_tsum {κ : ℝ} (hκ : 0 < κ) (l : ZMod d) :
    gaussianRaw d κ l =
      ∑' n : ℤ, Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (l.val : ℂ) / (d : ℂ)) *
        (Real.exp (-Real.pi * (n : ℝ) ^ 2 / (κ * (d : ℝ))) : ℂ) := by
  rw [gaussianRaw_apply, jacobiTheta₂]; refine tsum_congr fun n ↦ ?_
  have hterm := jacobiTheta₂_term_zero_imag (d := d) (c := 1) hκ n
  simp only [jacobiTheta₂_term, mul_zero, zero_add, Complex.ofReal_one, one_mul] at hterm
  rw [jacobiTheta₂_term, Complex.exp_add, hterm]
  refine congrArg₂ (· * ·) (congrArg Complex.exp (by ring))
    (congrArg _ (congrArg Real.exp (by ring)))

/-- At `κ > 0`, `gaussianRaw d κ` is nonzero (its `l = 0` entry is real and `≥ 1`). -/
theorem gaussianRaw_ne_zero {κ : ℝ} (hκ : 0 < κ) : gaussianRaw d κ ≠ 0 := by
  have h1 := one_le_jacobiTheta₂_zero_imag_re (d := d) one_pos hκ
  simp only [Complex.ofReal_one, one_mul] at h1
  intro h0; have h00 : gaussianRaw d κ 0 = 0 := by rw [h0]; rfl
  simp only [gaussianRaw_apply, ZMod.val_zero, Nat.cast_zero, zero_div] at h00
  linarith [show (jacobiTheta₂ 0 (Complex.I / ((κ : ℂ) * (d : ℂ)))).re = 0 by
    rw [h00, Complex.zero_re]]

/-- Unit-norm property of `gaussianFiducial` for `κ > 0`. -/
@[simp]
theorem norm_gaussianFiducial {κ : ℝ} (hκ : 0 < κ) : ‖gaussianFiducial d κ‖ = 1 := by
  rw [gaussianFiducial, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (gaussianRaw_ne_zero hκ))]

/-- Reproducing kernel of the $L^2$-normalized periodized Gaussian fiducial vector
`gaussianFiducial d κ` in terms of `kernelCorr d (gaussianRaw d κ)`. -/
theorem reproducingKernel_gaussianFiducial (κ : ℝ) (m n m' n' : ZMod d) :
    reproducingKernel d (gaussianFiducial d κ) (m, n) (m', n') =
      (((‖gaussianRaw d κ‖ ^ 2 : ℝ) : ℂ)⁻¹) *
        Complex.exp (Complex.I * Real.pi *
          ((m.val : ℂ) * ((n.val : ℂ) - n'.val) - ((m.val : ℂ) - m'.val) * n'.val) / (d : ℂ)) *
        kernelCorr d (gaussianRaw d κ) (m - m') (n - n') := by
  rw [reproducingKernel_eq_exp_mul_kernelCorr]
  have hcorr : kernelCorr d (gaussianFiducial d κ) (m - m') (n - n') =
      (((‖gaussianRaw d κ‖ ^ 2 : ℝ) : ℂ)⁻¹) *
        kernelCorr d (gaussianRaw d κ) (m - m') (n - n') := by
    simp only [kernelCorr_def, gaussianFiducial, PiLp.smul_apply, smul_eq_mul, star_mul',
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hconj : star ((‖gaussianRaw d κ‖ : ℂ)⁻¹) = (‖gaussianRaw d κ‖ : ℂ)⁻¹ := by
      simp [Complex.conj_ofReal]
    rw [hconj, Complex.ofReal_pow, sq, mul_inv]; ring
  rw [hcorr]; ring

/-- Relation between the paper's Eq. (696) scaled Gaussian vector and `gaussianFiducial`. -/
theorem gaussianPaperScaled_eq_smul_fiducial {κ : ℝ} (hκ : 0 < κ) :
    gaussianPaperScaled d κ =
      ((‖gaussianRaw d κ‖ /
        Real.sqrt (jacobiTheta₂ 0 (2 * Complex.I / ((κ : ℂ) * (d : ℂ)))).re : ℝ) : ℂ) •
        gaussianFiducial d κ := by
  have hne : ‖gaussianRaw d κ‖ ≠ 0 := norm_ne_zero_iff.mpr (gaussianRaw_ne_zero hκ)
  rw [gaussianPaperScaled, gaussianFiducial, smul_smul]; congr 1; push_cast; field_simp [hne]

/-- Norm of `gaussianPaperScaled` in terms of `‖gaussianRaw d κ‖` and
`jacobiTheta₂ 0 (2 * I / (κ * d))` (confirming `0 < θ₃.re` via `1 ≤ θ₃.re`). -/
theorem norm_gaussianPaperScaled {κ : ℝ} (hκ : 0 < κ) :
    ‖gaussianPaperScaled d κ‖ = ‖gaussianRaw d κ‖ /
      Real.sqrt (jacobiTheta₂ 0 (2 * Complex.I / ((κ : ℂ) * (d : ℂ)))).re := by
  have _ : 1 ≤ (jacobiTheta₂ 0 (2 * Complex.I / ((κ : ℂ) * (d : ℂ)))).re := by
    simpa using one_le_jacobiTheta₂_zero_imag_re (d := d) two_pos hκ
  rw [gaussianPaperScaled, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_mul_eq_div]

/-- Unit-norm property of `vonMisesFiducial`. -/
@[simp]
theorem norm_vonMisesFiducial (lam : ℝ) : ‖vonMisesFiducial d lam‖ = 1 := by
  rw [vonMisesFiducial, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (vonMisesRaw_ne_zero lam))]

/-- Relation between the paper's Eq. (721) Bessel-scaled vector and `vonMisesFiducial`. -/
theorem vonMisesPaperScaled_eq_smul_fiducial (lam : ℝ) : vonMisesPaperScaled d lam =
    ((‖vonMisesRaw d lam‖ / Real.sqrt ((d : ℝ) * Real.besselI 0 (2 * lam)) : ℝ) : ℂ) •
      vonMisesFiducial d lam := by
  have hne : ‖vonMisesRaw d lam‖ ≠ 0 := norm_ne_zero_iff.mpr (vonMisesRaw_ne_zero lam)
  rw [vonMisesPaperScaled, vonMisesFiducial, smul_smul]; congr 1; push_cast; field_simp [hne]

/-- Norm of `vonMisesPaperScaled` in terms of `‖vonMisesRaw d lam‖` and
`Real.besselI 0 (2 * lam)`. -/
theorem norm_vonMisesPaperScaled (lam : ℝ) : ‖vonMisesPaperScaled d lam‖ =
    ‖vonMisesRaw d lam‖ / Real.sqrt ((d : ℝ) * Real.besselI 0 (2 * lam)) := by
  rw [vonMisesPaperScaled, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_mul_eq_div]

end

/-- Discrete Dirichlet fiducial vector on `ZMod (2 * j + 1)` (Eq. 710). -/
noncomputable def dirichletRaw (j : ℕ) : EuclideanSpace ℂ (ZMod (2 * j + 1)) :=
  WithLp.toLp 2 fun l ↦ (Real.sqrt (((2 * j + 1 : ℕ) : ℝ) * ((2 * j + 1 : ℕ) : ℝ)) : ℂ)⁻¹ *
    ∑ m ∈ Finset.Icc (-(j : ℤ)) j, ZMod.stdAddChar ((m : ZMod (2 * j + 1)) * l)

/-- Pointwise evaluation of `dirichletRaw`. -/
@[simp, grind =]
theorem dirichletRaw_apply (j : ℕ) (l : ZMod (2 * j + 1)) : dirichletRaw j l =
    (Real.sqrt (((2 * j + 1 : ℕ) : ℝ) * ((2 * j + 1 : ℕ) : ℝ)) : ℂ)⁻¹ *
      ∑ m ∈ Finset.Icc (-(j : ℤ)) j, ZMod.stdAddChar ((m : ZMod (2 * j + 1)) * l) := rfl

/-- Orthogonality collapse of the symmetric Dirichlet sum: `dirichletRaw j` equals
`EuclideanSpace.basisFun (ZMod (2 * j + 1)) ℂ 0`. -/
theorem dirichletRaw_eq_basisFun (j : ℕ) :
    dirichletRaw j = EuclideanSpace.basisFun (ZMod (2 * j + 1)) ℂ 0 := by
  have hinj : Set.InjOn (Int.cast : ℤ → ZMod (2 * j + 1)) (Finset.Icc (-(j : ℤ)) j) := by
    intro a ha b hb hab; rw [Finset.coe_Icc, Set.mem_Icc] at ha hb
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) (2 * j + 1)).mp
      (by push_cast; exact sub_eq_zero.mpr hab) with ⟨q, hq⟩; push_cast at hq
    rcases lt_trichotomy q 0 with _ | rfl | _ <;> [nlinarith [ha.1, ha.2, hb.1, hb.2];
      (simp at hq; omega); nlinarith [ha.1, ha.2, hb.1, hb.2]]
  have himg := Finset.eq_univ_of_card (Finset.image (Int.cast : ℤ → ZMod (2 * j + 1))
    (Finset.Icc (-(j : ℤ)) j))
    (by rw [Finset.card_image_of_injOn hinj, Int.card_Icc, ZMod.card]; omega)
  ext l; rw [dirichletRaw_apply, Real.sqrt_mul_self (Nat.cast_nonneg _), show
    (∑ m ∈ Finset.Icc (-(j : ℤ)) j, ZMod.stdAddChar ((m : ZMod (2 * j + 1)) * l)) =
      ∑ m : ZMod (2 * j + 1), ZMod.stdAddChar (l * m) by
    rw [← himg, Finset.sum_image (fun a ha b hb hab ↦ hinj ha hb hab)]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [mul_comm l], sum_stdAddChar_mul]
  have hd : (((2 * j + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  classical
  simp only [EuclideanSpace.basisFun_apply, PiLp.single_apply]
  by_cases hl : l = 0
  · subst hl; simp only [↓reduceIte, Complex.ofReal_natCast]; exact inv_mul_cancel₀ hd
  · simp [hl]

/-- The discrete Dirichlet fiducial vector has unit norm. -/
@[simp]
theorem norm_dirichletRaw (j : ℕ) : ‖dirichletRaw j‖ = 1 := by
  rw [dirichletRaw_eq_basisFun]
  exact (EuclideanSpace.basisFun (ZMod (2 * j + 1)) ℂ).orthonormal.norm_eq_one 0

/-- For `l ≠ 0` in `ZMod (2 * j + 1)`, `sin (π * l.val / (2 * j + 1)) ≠ 0`. -/
theorem dirichlet_sin_denom_ne_zero {j : ℕ} {l : ZMod (2 * j + 1)} (hl : l ≠ 0) :
    Complex.sin (Real.pi * (l.val : ℂ) / ((2 * j + 1 : ℕ) : ℂ)) ≠ 0 := by
  intro h0; rcases Complex.sin_eq_zero_iff.mp h0 with ⟨k, hk⟩
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hd : (((2 * j + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heqC : (l.val : ℂ) = ((k * (2 * j + 1) : ℤ) : ℂ) := mul_left_cancel₀ hpi (by
    rw [← div_mul_cancel₀ (Real.pi * (l.val : ℂ)) hd, hk]; push_cast; ring)
  have heqZ : (l.val : ℤ) = k * (2 * j + 1) := by exact_mod_cast heqC
  have hpos : (0 : ℤ) < l.val :=
    Int.natCast_pos.mpr (Nat.pos_of_ne_zero fun hv ↦ hl ((ZMod.val_eq_zero l).mp hv))
  have hlt : (l.val : ℤ) < 2 * j + 1 := by exact_mod_cast ZMod.val_lt l
  rcases lt_trichotomy k 0 with _ | rfl | _ <;> [nlinarith; omega; nlinarith]

/-- Trigonometric ratio formula for `dirichletRaw` at `l ≠ 0` (Eq. 712). -/
theorem dirichletRaw_eq_sin_div {j : ℕ} {l : ZMod (2 * j + 1)} (hl : l ≠ 0) :
    dirichletRaw j l =
      (Real.sqrt (((2 * j + 1 : ℕ) : ℝ) * ((2 * j + 1 : ℕ) : ℝ)) : ℂ)⁻¹ *
        (Complex.sin (Real.pi * ((2 * j + 1 : ℕ) : ℂ) * (l.val : ℂ) / ((2 * j + 1 : ℕ) : ℂ)) /
          Complex.sin (Real.pi * (l.val : ℂ) / ((2 * j + 1 : ℕ) : ℂ))) := by
  have hd : (((2 * j + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnum : Complex.sin (Real.pi * ((2 * j + 1 : ℕ) : ℂ) * (l.val : ℂ) /
      ((2 * j + 1 : ℕ) : ℂ)) = 0 := by
    rw [show Real.pi * ((2 * j + 1 : ℕ) : ℂ) * (l.val : ℂ) / ((2 * j + 1 : ℕ) : ℂ) =
      ((l.val : ℤ) : ℂ) * Real.pi by simp only [Int.cast_natCast]; field_simp [hd],
      Complex.sin_eq_zero_iff]; exact ⟨(l.val : ℤ), rfl⟩
  rw [dirichletRaw_eq_basisFun, hnum, zero_div, mul_zero]
  classical
  simp [EuclideanSpace.basisFun_apply, hl]

/-- Reproducing kernel for the discrete Dirichlet fiducial vector (Eq. 716). -/
theorem reproducingKernel_dirichletRaw (j : ℕ) (m n m' n' : ZMod (2 * j + 1)) :
    reproducingKernel (2 * j + 1) (dirichletRaw j) (m, n) (m', n') = if n = n' then Complex.exp
      (-Complex.I * Real.pi * (((m.val : ℂ) - m'.val) * (n.val : ℂ)) / ((2 * j + 1 : ℕ) : ℂ))
      else 0 := by
  rw [dirichletRaw_eq_basisFun]
  simpa [kroneckerFiducial_def] using
    reproducingKernel_kroneckerFiducial (d := 2 * j + 1) 0 m n m' n'

end Papers.arxiv_2412_18521
