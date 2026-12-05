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

public import Papers.arxiv_2412_18521.PortraitAndWeights
import Mathlib.Analysis.PSeries

/-!
# Source Discrepancy Counterexamples on Canonical Carriers (`arXiv:2412.18521v1`)

Compiling Lean 4 counterexamples on genuine `Mathlib`/`TauCeti`/`PaperLib` carriers
(`EuclideanSpace ℂ (ZMod d)`, `ZMod d`, `ℝ × ZMod d × ZMod d`, `ℤ → ℂ`) documenting every
source discrepancy recorded in `README.md#formalization-notes`.

## Main declarations

* `paperGroupMul`, `erratum_intlaw_not_assoc`: non-associativity of the paper's multiplication law
  on $\mathbb{R} \times \mathbb{Z}_d \times \mathbb{Z}_d$ (Eq. 492) at $d = 2$.
* `erratum_weylOp_mul_not_naive`, `erratum_weylOp_adjoint_not_naive`,
  `erratum_ket_matrix_element_wrap`: modular wrap-around sign obstructions in naive composition
  (Eq. 538), naive adjoint (Eq. 530), and ket matrix elements (Eq. 562).
* `erratum_density_sq_sum_mixed`, `erratum_density_sq_sum_pure`: failure of the squared pairing
  formula (Eq. 603) for both mixed and pure density operators on $L^2(\mathbb{Z}_2)$.
* `erratum_constFiducial_kernel_sign`, `erratum_kroneckerFiducial_kernel_factor`: exponent sign
  in Eq. (670) and missing factor $2$ on $k_0$ in Eq. (679).
* `erratum_harmonic_l2_not_l1`, `erratum_gaussianPaperScaled_norm_ne_one`,
  `erratum_gaussian_kernel_diag`, `erratum_vonMisesPaperScaled_norm_ne_one`:
  $\ell^2(\mathbb{Z}) \not\subseteq \ell^1(\mathbb{Z})$ in Eq. (691), non-unit norms in Eqs. (696)
  and (721), and diagonal value of Eq. (700–701) on $\mathbb{Z}_3$.
* `erratum_quantKernel_wrap`, `erratum_quantOp_symmetry_wrap`, `erratum_transport_formula_trace`,
  `erratum_husimi_prefactor`: wrap-around signs in Eqs. (762, 768, 882), $U^\dagger \mathsf{M}
  U^\dagger$ typo in Eqs. (816–819), and missing $d^{-1}$ in Eq. (836).
* `erratum_momentum_conv_sign`, `erratum_position_kernel_prefactor`,
  `erratum_csWeight_position_prefactor`, `erratum_portraitKernel_prefactor`,
  `erratum_parity_momentum_order`: $e^d_{-k}$ vs $e^d_k$ in Eqs. (1008, 1139, 1143, 1296),
  missing $d^{-1/2}$ in Eqs. (1033, 1149–1150), extra $d^{-1}$ in Eqs. (1106–1107), and
  $\mathcal{F} g \mathcal{F}^{-1}$ vs $\mathcal{F}^{-1} g \mathcal{F}$ in Eqs. (1249–1251, 1285).
-/

@[expose] public section

namespace Papers.arxiv_2412_18521

open scoped BigOperators InnerProductSpace ComplexConjugate

private lemma exp_I_pi_mul_div_three_ne_exp_neg :
    Complex.exp (Complex.I * Real.pi / 3) ≠ Complex.exp (-Complex.I * Real.pi / 3) := by
  intro h
  have him := congrArg Complex.im h
  have h1 : (Complex.exp (Complex.I * Real.pi / 3)).im = Real.sin (Real.pi / 3) := by
    rw [show Complex.I * Real.pi / 3 = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im]
  have h2 : (Complex.exp (-Complex.I * Real.pi / 3)).im = Real.sin (-(Real.pi / 3)) := by
    rw [show -Complex.I * Real.pi / 3 = ((-(Real.pi / 3) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im]
  rw [h1, h2, Real.sin_neg, Real.sin_pi_div_three] at him
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-! ### Section 3 Errata Counterexamples -/

/-- The paper's multiplication law (Eq. 492) on $\mathbb{R} \times \mathbb{Z}_d \times
\mathbb{Z}_d$ using canonical `ZMod.val` representatives for the symplectic cocycle. -/
noncomputable def paperGroupMul (d : ℕ) (x y : ℝ × ZMod d × ZMod d) :
    ℝ × ZMod d × ZMod d :=
  (x.1 + y.1 + ((x.2.1.val : ℝ) * (y.2.2.val : ℝ) - (y.2.1.val : ℝ) * (x.2.2.val : ℝ)) / 2,
    x.2.1 + y.2.1, x.2.2 + y.2.2)

/-- Discrepancy 1 (Sec. 3, Eq. 492): `paperGroupMul 2` on $\mathbb{R} \times \mathbb{Z}_2 \times
\mathbb{Z}_2$ is not associative because the real central coordinate is not reduced modulo $d$. -/
theorem erratum_intlaw_not_assoc :
    ∃ x y z : ℝ × ZMod 2 × ZMod 2,
      paperGroupMul 2 (paperGroupMul 2 x y) z ≠ paperGroupMul 2 x (paperGroupMul 2 y z) := by
  refine ⟨(0, 1, 0), (0, 1, 0), (0, 0, 1), fun h ↦ ?_⟩
  have h1 := congrArg Prod.fst h
  have h20 : (1 : ZMod 2) + 1 = 0 := by decide
  have hv1 : ((1 : ZMod 2).val : ℝ) = 1 := by norm_num [ZMod.val_one]
  simp only [paperGroupMul, h20, add_zero, zero_add, ZMod.val_zero, Nat.cast_zero, hv1] at h1
  norm_num at h1

/-- Discrepancy 2a (Sec. 3, Eq. 538): naive Weyl composition without modular wrap-around signs
fails at $d = 2$ on `EuclideanSpace.basisFun (ZMod 2) ℂ 0`. -/
theorem erratum_weylOp_mul_not_naive :
    weylOp 2 1 1 * weylOp 2 0 1 ≠
      Complex.exp (Complex.I * Real.pi * ((1 : ℂ) * 1 - 0 * 1) / 2) • weylOp 2 (1 + 0) (1 + 1) := by
  intro h
  have hev := congrArg
    (fun T : EuclideanSpace ℂ (ZMod 2) →ₗ[ℂ] EuclideanSpace ℂ (ZMod 2) ↦
      T (EuclideanSpace.basisFun (ZMod 2) ℂ 0) 0) h
  have h20 : (1 : ZMod 2) + 1 = 0 := by decide
  have hsub1 : (0 : ZMod 2) - 1 = 1 := by decide
  simp only [mul_apply_eq_comp, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, weylOp_apply,
    halfPhase_def, h20, hsub1, ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one,
    mul_zero, zero_div, Complex.exp_zero, AddChar.map_zero_eq_one, mul_one, sub_self,
    sub_zero, add_zero, EuclideanSpace.basisFun_apply, PiLp.single_apply, ↓reduceIte] at hev
  have hexp : Complex.exp (Complex.I * Real.pi / 2) = Complex.I := by
    rw [show Complex.I * Real.pi / 2 = Real.pi / 2 * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I]
  have hexp2 : Complex.exp (-Complex.I * Real.pi / ((2 : ℕ) : ℂ)) = -Complex.I := by
    rw [show -Complex.I * Real.pi / ((2 : ℕ) : ℂ) = -(Real.pi / 2 * Complex.I) by
      push_cast; ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  rw [hexp, hexp2] at hev
  have him := congrArg Complex.im hev
  norm_num at him

/-- Discrepancy 2b (Sec. 3, Eq. 530): `(weylOp 3 1 1).adjoint ≠ weylOp 3 (-1) (-1)` due to the
wrap-around sign $(-1)^{3 + 1 + 1} = -1$. -/
theorem erratum_weylOp_adjoint_not_naive :
    (weylOp 3 1 1).adjoint ≠ weylOp 3 (-1) (-1) := by
  intro h
  rw [weylOp_adjoint_eq] at h
  have hne : (1 : ZMod 3) ≠ 0 ∧ (1 : ZMod 3) ≠ 0 := by decide
  rw [ite_eq_left hne] at h
  have hev := congrArg
    (fun T : EuclideanSpace ℂ (ZMod 3) →ₗ[ℂ] EuclideanSpace ℂ (ZMod 3) ↦
      T (EuclideanSpace.basisFun (ZMod 3) ℂ 1) 0) h
  simp only [LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, weylOp_apply, halfPhase_def,
    mul_zero, AddChar.map_zero_eq_one, zero_sub, neg_neg, EuclideanSpace.basisFun_apply,
    PiLp.single_apply, ↓reduceIte, mul_one, ZMod.val_one] at hev
  have hne0 : Complex.exp (-Complex.I * Real.pi *
      (((-1 : ZMod 3).val : ℂ)) * (((-1 : ZMod 3).val : ℂ)) / ((3 : ℕ) : ℂ)) ≠ 0 :=
    Complex.exp_ne_zero _
  have hsign : (-1 : ℂ) ^ (3 + 1 + 1) = 1 := mul_right_cancel₀ hne0 (by simpa using hev)
  norm_num at hsign

/-- Discrepancy 2c (Sec. 3, Eq. 562): ket-basis matrix elements of `weylOp` carry the modular
wrap-around sign `(-1) ^ m.val` when `d ≤ k'.val + n.val` (witnessed at $d = 2, m = 1, n = 1,
k = 0, k' = 1$). -/
theorem erratum_ket_matrix_element_wrap :
    ⟪EuclideanSpace.basisFun (ZMod 2) ℂ 0,
        weylOp 2 1 1 (EuclideanSpace.basisFun (ZMod 2) ℂ 1)⟫_ℂ ≠
      Complex.exp (Complex.I * Real.pi * ((1 : ZMod 2).val : ℂ) *
        (((0 : ZMod 2).val : ℂ) + ((1 : ZMod 2).val : ℂ)) / 2) := by
  rw [inner_basisFun_weylOp_basisFun]
  have hk : (0 : ZMod 2) = 1 + 1 := by decide
  have hw : 2 ≤ (1 : ZMod 2).val + (1 : ZMod 2).val := by decide
  rw [ite_eq_left hk, ite_eq_left hw]
  simp only [ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one, pow_one, zero_add,
    mul_one]
  have hexp : Complex.exp (Complex.I * Real.pi / ((2 : ℕ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  intro h
  have h1 : (-1 : ℂ) = 1 := mul_right_cancel₀ hexp (by simpa using h)
  norm_num at h1

/-- Discrepancy 3a (Sec. 3, Eq. 603): for the maximally mixed density operator
$\rho = \frac{1}{2} \mathbbm{1}_2$ on $L^2(\mathbb{Z}_2)$, the squared pairing sum gives
$\frac{1}{2} \neq 1 = \| |0\rangle \|^4$. -/
theorem erratum_density_sq_sum_mixed :
    let ρ : EuclideanSpace ℂ (ZMod 2) →ₗ[ℂ] EuclideanSpace ℂ (ZMod 2) := (2 : ℂ)⁻¹ • 1
    let φ := EuclideanSpace.basisFun (ZMod 2) ℂ 0
    QuantumInformation.IsDensityOperator ρ ∧ ‖φ‖ = 1 ∧
      (2 : ℝ)⁻¹ * ∑ p : ZMod 2 × ZMod 2, ‖⟪φ, transportOp 2 ρ p.1 p.2 φ⟫_ℂ‖ ^ 2 ≠
        ‖φ‖ ^ 2 * ‖φ‖ ^ 2 := by
  dsimp only
  have hdens : QuantumInformation.IsDensityOperator
      ((2 : ℂ)⁻¹ • (1 : EuclideanSpace ℂ (ZMod 2) →ₗ[ℂ] EuclideanSpace ℂ (ZMod 2))) := by
    rw [QuantumInformation.isDensityOperator_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x y
      simp only [LinearMap.smul_apply, one_apply_eq_self, inner_smul_left, inner_smul_right,
        map_inv₀, map_ofNat]
    · intro x
      rw [LinearMap.smul_apply, one_apply_eq_self, inner_smul_left, inner_self_eq_norm_sq_to_K, sq]
      simp only [map_inv₀, map_ofNat, RCLike.re_to_complex, Complex.mul_re, Complex.inv_re,
        Complex.re_ofNat, Complex.normSq_ofNat, Complex.inv_im, Complex.im_ofNat]
      norm_num
      exact mul_self_nonneg ‖x‖
    · rw [map_smul, LinearMap.trace_one, finrank_euclideanSpace, ZMod.card,
        smul_eq_mul, Nat.cast_ofNat, inv_mul_cancel₀ (by norm_num)]
  refine ⟨hdens, (EuclideanSpace.basisFun (ZMod 2) ℂ).orthonormal.norm_eq_one 0, ?_⟩
  have htr (p : ZMod 2 × ZMod 2) :
      transportOp 2 ((2 : ℂ)⁻¹ • (1 : EuclideanSpace ℂ (ZMod 2) →ₗ[ℂ] EuclideanSpace ℂ (ZMod 2)))
        p.1 p.2 = (2 : ℂ)⁻¹ • 1 := by
    rw [transportOp_def, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, smul_mul_assoc,
      one_mul, mul_smul_comm, weylOp_mul_adjoint]
  simp_rw [htr]
  simp only [LinearMap.smul_apply, one_apply_eq_self, inner_smul_right,
    (EuclideanSpace.basisFun (ZMod 2) ℂ).orthonormal.norm_eq_one 0, inner_self_eq_norm_sq_to_K,
    one_pow, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card,
    nsmul_eq_mul]
  norm_num

/-- Discrepancy 3b (Sec. 3, Eq. 603): even for the pure-state density operator
$\rho = |0\rangle\langle 0|$ and uniform state $|\phi\rangle = \frac{1}{\sqrt{2}}(|0\rangle +
|1\rangle)$ on $L^2(\mathbb{Z}_2)$, the squared pairing sum gives $\frac{1}{2} \neq 1$. -/
theorem erratum_density_sq_sum_pure :
    let ψ₀ := EuclideanSpace.basisFun (ZMod 2) ℂ 0
    let φ := constFiducial 2
    let ρ : EuclideanSpace ℂ (ZMod 2) →ₗ[ℂ] EuclideanSpace ℂ (ZMod 2) :=
      InnerProductSpace.rankOne ℂ ψ₀ ψ₀
    QuantumInformation.IsDensityOperator ρ ∧ ‖φ‖ = 1 ∧
      (2 : ℝ)⁻¹ * ∑ p : ZMod 2 × ZMod 2, ‖⟪φ, transportOp 2 ρ p.1 p.2 φ⟫_ℂ‖ ^ 2 ≠
        ‖φ‖ ^ 2 * ‖φ‖ ^ 2 := by
  dsimp only
  have hψ₀ : ‖EuclideanSpace.basisFun (ZMod 2) ℂ 0‖ = 1 :=
    (EuclideanSpace.basisFun (ZMod 2) ℂ).orthonormal.norm_eq_one 0
  have hφ : ‖constFiducial 2‖ = 1 := norm_constFiducial
  refine ⟨QuantumInformation.isDensityOperator_rankOne hψ₀, hφ, ?_⟩
  rw [hφ, one_pow, mul_one]
  have hterm (p : ZMod 2 × ZMod 2) :
      ‖⟪constFiducial 2,
        transportOp 2 (InnerProductSpace.rankOne ℂ (EuclideanSpace.basisFun (ZMod 2) ℂ 0)
          (EuclideanSpace.basisFun (ZMod 2) ℂ 0) :
          EuclideanSpace ℂ (ZMod 2) →ₗ[ℂ] EuclideanSpace ℂ (ZMod 2)) p.1 p.2
          (constFiducial 2)⟫_ℂ‖ ^ 2 = (4 : ℝ)⁻¹ := by
    rw [transportOp_rankOne, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
      inner_smul_right, norm_mul, norm_inner_symm, ← sq, coherentState_def, weylOp_basisFun,
      inner_smul_right, ← inner_conj_symm (constFiducial 2)]
    simp [PiLp.inner_apply, EuclideanSpace.basisFun_apply, constFiducial_apply,
      norm_halfPhase, (ZMod.stdAddChar (N := 2)).norm_apply,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  simp_rw [hterm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
  norm_num

/-- Discrepancy 4a (Sec. 3, Eq. 670): the reproducing kernel of the constant fiducial vector at
$d = 3$ has exponent $+i\pi m(n - n')/d$, not $-i\pi m(n - n')/d$. -/
theorem erratum_constFiducial_kernel_sign :
    reproducingKernel 3 (constFiducial 3) (1, 0) (1, 1) ≠
      Complex.exp (-Complex.I * Real.pi * ((1 : ZMod 3).val : ℂ) *
        (((0 : ZMod 3).val : ℂ) - ((1 : ZMod 3).val : ℂ)) / 3) := by
  rw [reproducingKernel_constFiducial]
  simp only [↓reduceIte, ZMod.val_one, ZMod.val_zero, Nat.cast_one, Nat.cast_zero]
  rw [show Complex.I * Real.pi * 1 * (0 - 1) / ((3 : ℕ) : ℂ) = -Complex.I * Real.pi / 3 by
    push_cast; ring,
    show -Complex.I * Real.pi * 1 * (0 - 1) / 3 = Complex.I * Real.pi / 3 by ring]
  exact exp_I_pi_mul_div_three_ne_exp_neg.symm

/-- Discrepancy 4b (Sec. 3, Eq. 679): the reproducing kernel of the Kronecker fiducial vector
$\phi_{k_0}$ at $d = 3, k_0 = 1, n = 0$ has phase factor $2 k_0 + n = 2$, not $k_0 + n = 1$. -/
theorem erratum_kroneckerFiducial_kernel_factor :
    reproducingKernel 3 (kroneckerFiducial 3 1) (1, 0) (0, 0) ≠
      Complex.exp (-Complex.I * Real.pi *
        (((1 : ZMod 3).val : ℂ) + ((0 : ZMod 3).val : ℂ)) *
        (((1 : ZMod 3).val : ℂ) - ((0 : ZMod 3).val : ℂ)) / 3) := by
  rw [reproducingKernel_kroneckerFiducial]
  simp only [↓reduceIte, ZMod.val_one, ZMod.val_zero, Nat.cast_one, Nat.cast_zero]
  rw [show -Complex.I * Real.pi * ((1 - 0) * (2 * 1 + 0)) / ((3 : ℕ) : ℂ) =
      -(2 * Real.pi / 3 * Complex.I) by push_cast; ring,
    show -Complex.I * Real.pi * (1 + 0) * (1 - 0) / 3 = -(Real.pi / 3 * Complex.I) by ring]
  intro h
  have hre := congrArg Complex.re h
  rw [Complex.exp_neg, Complex.exp_neg] at hre
  have he1 : Complex.exp (2 * Real.pi / 3 * Complex.I) =
      Real.cos (2 * Real.pi / 3) + Real.sin (2 * Real.pi / 3) * Complex.I := by
    rw [show (2 * Real.pi / 3 * Complex.I : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I]
  have he2 : Complex.exp (Real.pi / 3 * Complex.I) =
      Real.cos (Real.pi / 3) + Real.sin (Real.pi / 3) * Complex.I := by
    rw [show (Real.pi / 3 * Complex.I : ℂ) = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I]
  have hcos1 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; norm_num
  have hsin1 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  rw [he1, he2, hcos1, hsin1, Real.cos_pi_div_three, Real.sin_pi_div_three] at hre
  have hinv1 : ((-1 / 2 : ℝ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I)⁻¹ =
      (-1 / 2 : ℝ) - (Real.sqrt 3 / 2 : ℝ) * Complex.I := by
    apply inv_eq_of_mul_eq_one_right
    have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    calc ((-1 / 2 : ℝ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I) *
          ((-1 / 2 : ℝ) - (Real.sqrt 3 / 2 : ℝ) * Complex.I) =
        (1 / 4 : ℂ) - ((Real.sqrt 3 : ℂ) ^ 2 / 4) * (Complex.I * Complex.I) := by
          push_cast; ring
      _ = 1 := by rw [h3, Complex.I_mul_I]; norm_num
  have hinv2 : ((1 / 2 : ℝ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I)⁻¹ =
      (1 / 2 : ℝ) - (Real.sqrt 3 / 2 : ℝ) * Complex.I := by
    apply inv_eq_of_mul_eq_one_right
    have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    calc ((1 / 2 : ℝ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I) *
          ((1 / 2 : ℝ) - (Real.sqrt 3 / 2 : ℝ) * Complex.I) =
        (1 / 4 : ℂ) - ((Real.sqrt 3 : ℂ) ^ 2 / 4) * (Complex.I * Complex.I) := by
          push_cast; ring
      _ = 1 := by rw [h3, Complex.I_mul_I]; norm_num
  rw [hinv1, hinv2] at hre
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.I_im, mul_one] at hre
  norm_num at hre

private lemma jacobiTheta₂_zero_div_three (c : ℝ) (hc : 0 < c) :
    Summable (fun n : ℤ ↦ Real.exp (-c * Real.pi * (n : ℝ) ^ 2 / 3)) ∧
      jacobiTheta₂ 0 ((c : ℂ) * Complex.I / (((1 : ℝ) : ℂ) * (3 : ℕ))) =
        ((∑' n : ℤ, Real.exp (-c * Real.pi * (n : ℝ) ^ 2 / 3) : ℝ) : ℂ) := by
  have harg : (c : ℂ) * Complex.I / (((1 : ℝ) : ℂ) * (3 : ℕ)) =
      ((c / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have him : 0 < ((c : ℂ) * Complex.I / (((1 : ℝ) : ℂ) * (3 : ℕ))).im := by
    rw [harg, Complex.mul_I_im, Complex.ofReal_re]; positivity
  have hs := (summable_jacobiTheta₂_term_iff 0 _).mpr him
  have hterm : ∀ n : ℤ,
      jacobiTheta₂_term n 0 ((c : ℂ) * Complex.I / (((1 : ℝ) : ℂ) * (3 : ℕ))) =
        ((Real.exp (-c * Real.pi * (n : ℝ) ^ 2 / 3) : ℝ) : ℂ) := by
    intro n
    simp only [jacobiTheta₂_term, mul_zero, zero_add]
    have hexp : Real.pi * Complex.I * (n : ℂ) ^ 2 *
        ((c : ℂ) * Complex.I / (((1 : ℝ) : ℂ) * (3 : ℕ))) =
          ((-c * Real.pi * (n : ℝ) ^ 2 / 3 : ℝ) : ℂ) := by
      rw [harg]
      push_cast
      calc Real.pi * Complex.I * (n : ℂ) ^ 2 * ((c / 3 : ℂ) * Complex.I)
          = (Real.pi * (n : ℂ) ^ 2 * (c / 3 : ℂ)) * (Complex.I * Complex.I) := by ring
        _ = -c * Real.pi * (n : ℂ) ^ 2 / 3 := by rw [Complex.I_mul_I]; ring
    rw [hexp, ← Complex.ofReal_exp]
  have hsumR : Summable (fun n : ℤ ↦ Real.exp (-c * Real.pi * (n : ℝ) ^ 2 / 3)) := by
    have hr := Complex.reCLM.summable hs
    convert hr using 1; ext n
    simp only [Complex.reCLM_apply, hterm, Complex.ofReal_re]
  refine ⟨hsumR, ?_⟩
  rw [jacobiTheta₂]; simp_rw [hterm]; exact (Complex.ofReal_tsum _).symm

/-- Discrepancy 5 (Sec. 3, Eq. 691): on the non-degenerate torus $\mathbb{Z}_3$, the sequence
$g(m) = (|m| + 1)^{-1}$ lies in $\ell^2(\mathbb{Z})$ (`Summable (fun m : ℤ ↦ ‖g m‖ ^ 2)`), yet its
periodization series $\sum_{m \in \mathbb{Z}} g(l + 3 m)$ at $l = 0$ diverges (`¬ Summable`). -/
theorem erratum_harmonic_l2_not_l1 :
    let g : ℤ → ℂ := fun m ↦ (((m.natAbs + 1 : ℕ) : ℝ) : ℂ)⁻¹
    Summable (fun m : ℤ ↦ ‖g m‖ ^ 2) ∧
      ¬ Summable (fun m : ℤ ↦ g (((0 : ZMod 3).val : ℤ) + m * 3)) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · have hnat : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) := by
      have hp := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
      exact (summable_nat_add_iff 1).mpr hp
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨?_, ?_⟩
    · convert hnat using 1; ext n
      simp only [Int.natAbs_natCast, norm_inv, Complex.norm_real, Real.norm_natCast, inv_pow,
        one_div]
    · convert hnat using 1; ext n
      have habs : (-(n : ℤ)).natAbs + 1 = n + 1 := by omega
      simp only [habs, norm_inv, Complex.norm_real, Real.norm_natCast, inv_pow, one_div]
  · intro hsum
    have hre_sum : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n * 3 + 1 : ℕ) : ℝ)) := by
      have hre := Complex.reCLM.summable (hsum.comp_injective Nat.cast_injective)
      convert hre using 1; ext n
      have heq : (0 : ℤ) + (n : ℤ) * 3 = ((n * 3 : ℕ) : ℤ) := by push_cast; ring
      simp only [Function.comp_apply, ZMod.val_zero, CharP.cast_eq_zero, heq, Int.natAbs_natCast,
        ← Complex.ofReal_inv, Complex.reCLM_apply, Complex.ofReal_re, one_div]
    have hthird : Summable (fun n : ℕ ↦ (1 / 3 : ℝ) * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ))) := by
      refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hre_sum
      rw [show (1 / 3 : ℝ) * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) =
        (1 : ℝ) / (3 * ((n + 1 : ℕ) : ℝ)) from by ring]
      exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
    have hnat : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
      convert hthird.mul_left 3 using 1; ext n; ring
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp hnat)

/-- Discrepancy 6a (Sec. 3, Eq. 696): on $\mathbb{Z}_3$ at $\kappa = 1$, `gaussianPaperScaled 3 1`
does not have unit $L^2(\mathbb{Z}_3)$-norm because $\|g_1\|_{L^2(\mathbb{Z}_3)}^2 \ge
\vartheta_3(0, i/3)^2 > \vartheta_3(0, 2i/3)$. -/
theorem erratum_gaussianPaperScaled_norm_ne_one :
    ‖gaussianPaperScaled 3 1‖ ≠ 1 := by
  rw [norm_gaussianPaperScaled zero_lt_one]
  obtain ⟨hsum1, hθ1⟩ := jacobiTheta₂_zero_div_three 1 zero_lt_one
  simp only [Complex.ofReal_one, one_mul, neg_one_mul] at hsum1 hθ1
  obtain ⟨hsum2, hθ2⟩ := jacobiTheta₂_zero_div_three 2 two_pos
  simp only [Complex.ofReal_ofNat] at hθ2
  set S₁ := ∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2 / 3)
  set S₂ := ∑' n : ℤ, Real.exp (-2 * Real.pi * (n : ℝ) ^ 2 / 3)
  have hgt1 : 1 < S₁ := by
    have hsub : ∑ n ∈ ({0, 1} : Finset ℤ), Real.exp (-Real.pi * (n : ℝ) ^ 2 / 3) ≤ S₁ :=
      hsum1.sum_le_tsum ({0, 1} : Finset ℤ) fun n _ ↦ (Real.exp_pos _).le
    rw [Finset.sum_pair (by decide)] at hsub
    simp only [Int.cast_zero, Int.cast_one, one_pow, zero_pow (by norm_num : 2 ≠ 0), mul_zero,
      zero_div, Real.exp_zero, mul_one] at hsub
    linarith [Real.exp_pos (-Real.pi / 3)]
  have h1_le_S2 : 1 ≤ S₂ := by
    have hsub : ∑ n ∈ ({0} : Finset ℤ), Real.exp (-2 * Real.pi * (n : ℝ) ^ 2 / 3) ≤ S₂ :=
      hsum2.sum_le_tsum ({0} : Finset ℤ) fun n _ ↦ (Real.exp_pos _).le
    simpa using hsub
  have hS2_le_S1 : S₂ ≤ S₁ := by
    refine hsum2.tsum_le_tsum (fun n ↦ Real.exp_le_exp.mpr ?_) hsum1
    nlinarith [Real.pi_pos, sq_nonneg (n : ℝ)]
  have hraw_ge : S₁ ^ 2 ≤ ‖gaussianRaw 3 1‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have h0 : ‖(gaussianRaw 3 1).ofLp 0‖ ^ 2 ≤ ∑ l : ZMod 3, ‖(gaussianRaw 3 1).ofLp l‖ ^ 2 :=
      Finset.single_le_sum (f := fun l : ZMod 3 ↦ ‖(gaussianRaw 3 1).ofLp l‖ ^ 2)
        (fun l _ ↦ sq_nonneg _) (Finset.mem_univ (0 : ZMod 3))
    have h0_eq : ‖(gaussianRaw 3 1).ofLp 0‖ ^ 2 = S₁ ^ 2 := by
      change ‖jacobiTheta₂ _ _‖ ^ 2 = S₁ ^ 2
      simp only [ZMod.val_zero, Nat.cast_zero, zero_div, Complex.ofReal_one, one_mul]
      rw [hθ1, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hre2 : (jacobiTheta₂ 0 (2 * Complex.I / (((1 : ℝ) : ℂ) * (3 : ℕ)))).re = S₂ := by
    rw [hθ2, Complex.ofReal_re]
  rw [hre2]
  intro heq
  have hsq := congrArg (· ^ 2) heq
  rw [div_pow, Real.sq_sqrt (by linarith), one_pow, div_eq_one_iff_eq (by linarith)] at hsq
  nlinarith

/-- Discrepancy 6b (Sec. 3, Eqs. 700–701): on $\mathbb{Z}_3$ at $\kappa = 1$ and
$(m, n) = (m', n') = (0, 0)$ (where $m' - m = 0$ eliminates the unbound symbol $q'$), the displayed
Gaussian reproducing kernel evaluates to $3\sqrt{\vartheta_3(0, 2i/3)} \ge 3 > 1 = \|\phi\|^2$. -/
theorem erratum_gaussian_kernel_diag :
    reproducingKernel 3 (gaussianFiducial 3 1) (0, 0) (0, 0) ≠
      ((3 : ℂ) / (Real.sqrt (jacobiTheta₂ 0 (2 * Complex.I / (((1 : ℝ) : ℂ) * (3 : ℕ)))).re : ℂ)) *
        jacobiTheta₂ 0 (2 * Complex.I / (((1 : ℝ) : ℂ) * (3 : ℕ))) := by
  rw [reproducingKernel_self (norm_gaussianFiducial zero_lt_one) (0, 0)]
  obtain ⟨hsum2, hθ2⟩ := jacobiTheta₂_zero_div_three 2 two_pos
  simp only [Complex.ofReal_ofNat] at hθ2
  set S₂ := ∑' n : ℤ, Real.exp (-2 * Real.pi * (n : ℝ) ^ 2 / 3)
  have h1_le : 1 ≤ S₂ := by
    have hsub : ∑ n ∈ ({0} : Finset ℤ), Real.exp (-2 * Real.pi * (n : ℝ) ^ 2 / 3) ≤ S₂ :=
      hsum2.sum_le_tsum ({0} : Finset ℤ) fun n _ ↦ (Real.exp_pos _).le
    simpa using hsub
  have hsqrt_ge : 1 ≤ Real.sqrt S₂ := Real.one_le_sqrt.mpr h1_le
  have hprod : (Real.sqrt S₂)⁻¹ * S₂ = Real.sqrt S₂ :=
    (inv_mul_eq_iff_eq_mul₀ (by linarith : Real.sqrt S₂ ≠ 0)).mpr
      (Real.mul_self_sqrt (by linarith : 0 ≤ S₂)).symm
  intro heq
  have hre := congrArg Complex.re heq
  rw [hθ2, Complex.ofReal_re, show (3 : ℂ) / (Real.sqrt S₂ : ℂ) * (S₂ : ℂ) =
      ((3 * ((Real.sqrt S₂)⁻¹ * S₂) : ℝ) : ℂ) by push_cast; ring,
    Complex.one_re, Complex.ofReal_re, hprod] at hre
  linarith

/-- Discrepancy 7 (Sec. 3, Eq. 721): on $\mathbb{Z}_3$ at $\lambda = 1$, `vonMisesPaperScaled 3 1`
does not have unit $L^2(\mathbb{Z}_3)$-norm because $3 I_0(2) \le 7 < e^2 \le
\|\mathrm{vonMisesRaw}\;3\;1\|^2$. -/
theorem erratum_vonMisesPaperScaled_norm_ne_one :
    ‖vonMisesPaperScaled 3 1‖ ≠ 1 := by
  rw [norm_vonMisesPaperScaled 1]
  have hnorm_sq : Real.exp 2 ≤ ‖vonMisesRaw 3 1‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have h0 : ‖(vonMisesRaw 3 1).ofLp 0‖ ^ 2 ≤ ∑ l : ZMod 3, ‖(vonMisesRaw 3 1).ofLp l‖ ^ 2 :=
      Finset.single_le_sum (f := fun l : ZMod 3 ↦ ‖(vonMisesRaw 3 1).ofLp l‖ ^ 2)
        (fun l _ ↦ sq_nonneg _) (Finset.mem_univ (0 : ZMod 3))
    have h0_eq : ‖(vonMisesRaw 3 1).ofLp 0‖ = Real.exp 1 := by
      simp only [vonMisesRaw_apply, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero,
        mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp2 : (Real.exp 1) ^ 2 = Real.exp 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith [h0, show ‖(vonMisesRaw 3 1).ofLp 0‖ ^ 2 = Real.exp 2 by rw [h0_eq, hexp2]]
  have hbessel_pos : 0 < Real.besselI 0 2 := Real.besselI_zero_left_pos 2
  have hbessel_le : Real.besselI 0 2 ≤ 7 / 3 := by
    have hhas := Real.hasSum_besselI_natCast 0 2
    simp only [Nat.cast_zero, add_zero, show (2 : ℝ) / 2 = 1 by norm_num, one_pow] at hhas
    have hsplit := hhas.summable.sum_add_tsum_nat_add 2
    have htail : ∑' i : ℕ, (1 : ℝ) / ((i + 2).factorial * (i + 2).factorial) ≤
        ∑' i : ℕ, (1 / 4 : ℝ) ^ (i + 1) := by
      have hgeom : Summable (fun i : ℕ ↦ (1 / 4 : ℝ) ^ (i + 1)) :=
        (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
      refine Summable.tsum_le_tsum (fun i ↦ ?_) ((summable_nat_add_iff 2).mpr hhas.summable) hgeom
      have hfac4 : 4 ^ (i + 1) ≤ (i + 2).factorial * (i + 2).factorial := by
        induction i with
        | zero => norm_num [Nat.factorial]
        | succ k ih =>
          have hstep : 4 ≤ (k + 3) * (k + 3) := by nlinarith
          calc 4 ^ (k + 2) = 4 ^ (k + 1) * 4 := by ring
            _ ≤ ((k + 2).factorial * (k + 2).factorial) * ((k + 3) * (k + 3)) :=
              Nat.mul_le_mul ih hstep
            _ = (k + 3).factorial * (k + 3).factorial := by
              rw [Nat.factorial_succ (k + 2)]; ring
      have hfacR : ((4 : ℝ) ^ (i + 1)) ≤
          ((i + 2).factorial : ℝ) * ((i + 2).factorial : ℝ) := by
        exact_mod_cast hfac4
      rw [one_div_pow]
      exact one_div_le_one_div_of_le (by positivity) hfacR
    have hgeom_val : ∑' i : ℕ, (1 / 4 : ℝ) ^ (i + 1) = 1 / 3 := by
      have htot := tsum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
      rw [(summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
        (by norm_num)).tsum_eq_zero_add] at htot
      norm_num at htot ⊢
      linarith
    have hsum2 : ∑ i ∈ Finset.range 2, (1 : ℝ) / (i.factorial * i.factorial) = 2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      norm_num [Nat.factorial]
    rw [← hhas.tsum_eq, ← hsplit, hsum2]
    linarith
  have hexp2_gt : (109 / 15 : ℝ) ≤ Real.exp 2 := by
    have hs6 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 6
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hs6
    norm_num [Nat.factorial] at hs6
    linarith
  intro heq
  have hsq := congrArg (· ^ 2) heq
  simp only [Nat.cast_ofNat, mul_one] at hsq
  have h3pos : 0 < (3 : ℝ) * Real.besselI 0 2 := by positivity
  rw [div_pow, Real.sq_sqrt h3pos.le, one_pow, div_eq_one_iff_eq h3pos.ne'] at hsq
  linarith

/-! ### Section 4, Section 5, and Section 6 Errata Counterexamples -/

/-- Discrepancy 2d (Sec. 4.1, Eq. 762 & Sec. 4.2, Eq. 882): the integral kernel `quantKernel`
carries the modular wrap-around sign `(-1) ^ m.val` when `l.val < l'.val` (witnessed at
$d = 2, l = 0, l' = 1$ for $\mathfrak{w} = \mathbf{1}_{(1, 1)}$). -/
theorem erratum_quantKernel_wrap :
    let w : ZMod 2 × ZMod 2 → ℂ := fun p ↦ if p = (1, 1) then 1 else 0
    quantKernel 2 w 0 1 ≠
      (2 : ℂ)⁻¹ * ∑ m : ZMod 2, w (m, 0 - 1) *
        Complex.exp (Complex.I * Real.pi * (m.val : ℂ) *
          (((0 : ZMod 2).val : ℂ) + ((1 : ZMod 2).val : ℂ)) / 2) := by
  dsimp only
  rw [quantKernel_eq_wrap_exp]
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hsub : (0 : ZMod 2) - 1 = 1 := by decide
  have h01 : ¬ (((0 : ZMod 2), (1 : ZMod 2)) = (1, 1)) := by decide
  rw [huniv, Finset.sum_pair (by decide), Finset.sum_pair (by decide), hsub]
  simp only [h01, ↓reduceIte, zero_mul, one_mul, zero_add, ZMod.val_zero, ZMod.val_one,
    Nat.cast_zero, Nat.cast_one, pow_one]
  intro h
  have hexp : Complex.exp (Complex.I * Real.pi / ((2 : ℕ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have h1 : (2 : ℂ)⁻¹ * (-1 : ℂ) = (2 : ℂ)⁻¹ :=
    mul_right_cancel₀ hexp (by simpa [mul_assoc] using h)
  norm_num at h1

/-- Discrepancy 8 (Sec. 4.1, Eq. 768): under canonical $U(m, n)$, the naive symmetry condition
$\overline{\mathfrak{w}(-m, n)} = \mathfrak{w}(m, -n)$ holds for
$\mathfrak{w} = \mathbf{1}_{(1,1)} + \mathbf{1}_{(2,2)}$ on $\mathbb{Z}_3 \times \mathbb{Z}_3$,
yet $\mathsf{M}^{\mathfrak{w}}$ is not symmetric because $(-1)^{3 + 1 + 1} = -1$. -/
theorem erratum_quantOp_symmetry_wrap :
    let w : ZMod 3 × ZMod 3 → ℂ := fun p ↦ if p = (1, 1) ∨ p = (2, 2) then 1 else 0
    (∀ m n : ZMod 3, star (w (-m, n)) = w (m, -n)) ∧ ¬ (quantOp 3 w).IsSymmetric := by
  dsimp only
  refine ⟨fun m n ↦ ?_, fun hsym ↦ ?_⟩
  · fin_cases m <;> fin_cases n <;>
      first
      | (rw [ite_eq_left (by decide), ite_eq_left (by decide)]; simp)
      | (rw [ite_eq_right (by decide), ite_eq_right (by decide)]; simp)
  · rw [quantOp_isSymmetric_iff] at hsym
    have h11 := hsym 1 1
    have hne : (1 : ZMod 3) ≠ 0 ∧ (1 : ZMod 3) ≠ 0 := by decide
    have hneg1 : (-(1 : ZMod 3), -(1 : ZMod 3)) = ((2 : ZMod 3), (2 : ZMod 3)) := by decide
    rw [ite_eq_left hne, hneg1] at h11
    simp only [ZMod.val_one, or_true, true_or, ↓reduceIte, star_one, mul_one] at h11
    norm_num at h11

/-- Discrepancy 9 (Sec. 4.1, Eqs. 816–819): using $U^\dagger \mathsf{M}^{\mathfrak{w}}
U^\dagger$ in Eq. (816) gives $\frac{1}{3} \sum_{(p, q)} U^\dagger \mathsf{M}^{\mathfrak{w}}
U^\dagger$ trace $\frac{1}{3} \neq 3 = \mathrm{Tr}(\mathbbm{1}_3)$ at $d = 3$ for the normalized
weight $\mathfrak{w} = \mathbf{1}_{(0, 0)}$. -/
theorem erratum_transport_formula_trace :
    let w : ZMod 3 × ZMod 3 → ℂ := fun p ↦ if p = (0, 0) then 1 else 0
    w (0, 0) = 1 ∧
      (3 : ℂ)⁻¹ • ∑ p : ZMod 3 × ZMod 3, (weylOp 3 p.1 p.2).adjoint ∘ₗ quantOp 3 w ∘ₗ
          (weylOp 3 p.1 p.2).adjoint ≠ 1 ∧
      LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod 3))
          ((3 : ℂ)⁻¹ • ∑ p : ZMod 3 × ZMod 3, (weylOp 3 p.1 p.2).adjoint ∘ₗ quantOp 3 w ∘ₗ
            (weylOp 3 p.1 p.2).adjoint) ≠
        LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod 3))
          (1 : EuclideanSpace ℂ (ZMod 3) →ₗ[ℂ] EuclideanSpace ℂ (ZMod 3)) := by
  dsimp only
  have htr_ne : LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod 3))
        ((3 : ℂ)⁻¹ • ∑ p : ZMod 3 × ZMod 3, (weylOp 3 p.1 p.2).adjoint ∘ₗ
          quantOp 3 (fun p ↦ if p = (0, 0) then 1 else 0) ∘ₗ (weylOp 3 p.1 p.2).adjoint) ≠
      LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod 3))
        (1 : EuclideanSpace ℂ (ZMod 3) →ₗ[ℂ] EuclideanSpace ℂ (ZMod 3)) := by
    have hM : quantOp 3 (fun p : ZMod 3 × ZMod 3 ↦ if p = (0, 0) then (1 : ℂ) else 0) =
        (3 : ℂ)⁻¹ • 1 := by
      rw [quantOp_def, Finset.sum_eq_single ((0 : ZMod 3), 0)]
      · simp
      · intro p _ hp; simp [hp]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [hM, map_smul, map_sum, smul_eq_mul]
    have hdbl3 : ∀ x : ZMod 3, -x + -x = 0 ↔ x = 0 := by
      intro x; fin_cases x <;> rfl
    have hterm (p : ZMod 3 × ZMod 3) :
        LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod 3))
            ((weylOp 3 p.1 p.2).adjoint ∘ₗ
              ((3 : ℂ)⁻¹ • (1 : EuclideanSpace ℂ (ZMod 3) →ₗ[ℂ] EuclideanSpace ℂ (ZMod 3))) ∘ₗ
              (weylOp 3 p.1 p.2).adjoint) =
          (3 : ℂ)⁻¹ * (if (0 : ZMod 3) = p.1 ∧ (0 : ZMod 3) = p.2 then (3 : ℂ) else 0) := by
      simp only [LinearMap.comp_smul, LinearMap.smul_comp, map_smul, smul_eq_mul]
      congr 1
      by_cases hp0 : (0 : ZMod 3) = p.1 ∧ (0 : ZMod 3) = p.2
      · rcases hp0 with ⟨hp1, hp2⟩
        rw [ite_eq_left ⟨hp1, hp2⟩, ← hp1, ← hp2]
        rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, one_mul, weylOp_adjoint_eq]
        have h0 : ¬ ((0 : ZMod 3) ≠ 0 ∧ (0 : ZMod 3) ≠ 0) := by simp
        rw [ite_eq_right h0, one_smul, weylOp_mul_eq]
        simp [LinearMap.trace_one, finrank_euclideanSpace, ZMod.card]
      · rw [ite_eq_right hp0]
        rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, one_mul, weylOp_adjoint_eq]
        have hneq : ¬ (-p.1 + -p.1 = 0 ∧ -p.2 + -p.2 = 0) := by
          rintro ⟨h1, h2⟩
          exact hp0 ⟨((hdbl3 p.1).mp h1).symm, ((hdbl3 p.2).mp h2).symm⟩
        by_cases h : p.1 ≠ 0 ∧ p.2 ≠ 0
        · rw [ite_eq_left h, smul_mul_assoc, mul_smul_comm, smul_smul,
            map_smul, smul_eq_mul, weylOp_mul_eq, map_smul, smul_eq_mul, trace_weylOp,
            ite_eq_right hneq]
          simp
        · rw [ite_eq_right h, one_smul, weylOp_mul_eq, map_smul, smul_eq_mul, trace_weylOp,
            ite_eq_right hneq]
          simp
    simp_rw [hterm]
    rw [Finset.sum_eq_single ((0 : ZMod 3), (0 : ZMod 3))]
    · simp [LinearMap.trace_one, finrank_euclideanSpace, ZMod.card]
      norm_num
    · intro p _ hp
      rw [ite_eq_right]
      · ring
      · rintro ⟨h1, h2⟩
        exact hp (Prod.ext h1.symm h2.symm)
    · intro h0; exact absurd (Finset.mem_univ _) h0
  exact ⟨by simp, fun heq ↦ htr_ne (congrArg _ heq), htr_ne⟩

/-- Discrepancy 10 (Sec. 4.1, Eq. 836): the expectation value of
$A^{\mathfrak{w}_\phi}(0, 0) = \frac{1}{2}\mathsf{M}^{\mathfrak{w}_\phi}(0, 0)$ in state
$|0\rangle$ at $d = 2$ equals $\frac{1}{2} \neq 1 = |\langle U(0, 0)\phi \mid \psi \rangle|^2$.
-/
theorem erratum_husimi_prefactor :
    let φ := EuclideanSpace.basisFun (ZMod 2) ℂ 0
    ⟪φ, ((2 : ℂ)⁻¹ • transportQuantOp 2 (csWeight 2 φ) 0 0) φ⟫_ℂ ≠
      ((‖⟪weylOp 2 0 0 φ, φ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  dsimp only
  rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) from Nat.cast_ofNat.symm, husimi_eq_inner_transportQuantOp]
  simp [coherentState_zero_zero]

/-- Discrepancy 11a (Sec. 4.3, Eq. 1033): the diagonal position-only kernel has prefactor
$d^{-1/2}$ rather than $\sqrt{d}$ at $d = 2, h = 1$. -/
theorem erratum_position_kernel_prefactor :
    quantKernel 2
        (fun p ↦ (fun _ : ZMod 2 × ZMod 2 ↦ (1 : ℂ)) p *
          conjSymplecticDFT 2 (fun q : ZMod 2 × ZMod 2 ↦ (fun _ : ZMod 2 ↦ (1 : ℂ)) q.2) p) 0 0 ≠
      (Real.sqrt 2 : ℂ) * ∑ m : ZMod 2,
        ZMod.unitaryDFT 2 (WithLp.toLp 2 fun _ : ZMod 2 ↦ (1 : ℂ)) m *
          (1 : ℂ) * ZMod.stdAddChar (m * 0) := by
  rw [quantMap_position_kernel (fun _ : ZMod 2 × ZMod 2 ↦ (1 : ℂ)) (fun _ : ZMod 2 ↦ (1 : ℂ))]
  simp only [↓reduceIte, mul_one, mul_zero, AddChar.map_zero_eq_one]
  intro h
  have hsum : ∑ m : ZMod 2, ZMod.unitaryDFT 2 (WithLp.toLp 2 fun _ : ZMod 2 ↦ (1 : ℂ)) m =
      (Real.sqrt 2 : ℂ) := by
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from by decide,
      Finset.sum_pair (by decide), ZMod.unitaryDFT_apply, ZMod.unitaryDFT_apply,
      ZMod.dft_apply, ZMod.dft_apply]
    simp only [mul_zero, neg_zero, AddChar.map_zero_eq_one, smul_eq_mul,
      mul_one, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_ofNat]
    have h10 : ∑ j : ZMod 2, ZMod.stdAddChar (-j) = 0 := by
      rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from by decide,
        Finset.sum_pair (by decide)]
      have hchar : ZMod.stdAddChar (-(1 : ZMod 2)) = -1 := by
        rw [neg_eq_iff_add_eq_zero.mpr (by decide : (1 : ZMod 2) + 1 = 0),
          show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) from rfl, ZMod.stdAddChar_coe,
          show 2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / ((2 : ℕ) : ℂ) = Real.pi * Complex.I by
            push_cast; ring, Complex.exp_pi_mul_I]
      rw [neg_zero, AddChar.map_zero_eq_one, hchar]
      norm_num
    rw [h10, mul_zero, add_zero]
    have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    calc (Real.sqrt 2 : ℂ)⁻¹ * 2 =
        (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      _ = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)) * (Real.sqrt 2 : ℂ) := by ring
      _ = (Real.sqrt 2 : ℂ) := by rw [inv_mul_cancel₀ hs, one_mul]
  rw [hsum] at h
  simp only [Nat.cast_ofNat] at h
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hsq' : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ) = 1 := by
    have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    exact inv_mul_cancel₀ hs
  rw [hsq', hsq] at h
  norm_num at h

/-- Discrepancy 11b (Sec. 6.1, Eqs. 1149–1150 & Conclusion, Eq. 1300): omitting the $d^{-1/2}$
prefactor in coherent-state position quantization yields $\sqrt{2} \neq 1$ at $d = 2$ for
$h \equiv 1$, $\phi = |0\rangle$, $\psi = |0\rangle$. -/
theorem erratum_csWeight_position_prefactor :
    let φ := EuclideanSpace.basisFun (ZMod 2) ℂ 0
    let h : ZMod 2 → ℂ := fun _ ↦ 1
    quantMap 2 (csWeight 2 φ) (fun p ↦ h p.2) φ 0 ≠
      (∑ m : ZMod 2, ZMod.unitaryDFT 2 (WithLp.toLp 2 h) m *
        csWeight 2 φ (m, 0) * ZMod.stdAddChar (m * 0)) * φ 0 := by
  dsimp only
  have h1 : quantMap 2 (csWeight 2 (EuclideanSpace.basisFun (ZMod 2) ℂ 0)) (fun _ ↦ 1)
      (EuclideanSpace.basisFun (ZMod 2) ℂ 0) 0 = 1 := by
    rw [quantMap_one, csWeight_zero_zero,
      (EuclideanSpace.basisFun (ZMod 2) ℂ).orthonormal.norm_eq_one 0]
    simp [EuclideanSpace.basisFun_apply]
  rw [h1]
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hcs0 : csWeight 2 (EuclideanSpace.basisFun (ZMod 2) ℂ 0) (0, 0) = 1 := by
    rw [csWeight_zero_zero, (EuclideanSpace.basisFun (ZMod 2) ℂ).orthonormal.norm_eq_one 0,
      one_pow, Complex.ofReal_one]
  rw [huniv, Finset.sum_pair (by decide), ZMod.unitaryDFT_apply, ZMod.unitaryDFT_apply,
    ZMod.dft_apply, ZMod.dft_apply, hcs0]
  simp only [mul_zero, neg_zero, AddChar.map_zero_eq_one, smul_eq_mul, mul_one,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_ofNat,
    EuclideanSpace.basisFun_apply, PiLp.single_apply, ↓reduceIte]
  have h10 : ∑ j : ZMod 2, ZMod.stdAddChar (-j) = 0 := by
    rw [huniv, Finset.sum_pair (by decide)]
    have hchar : ZMod.stdAddChar (-(1 : ZMod 2)) = -1 := by
      rw [neg_eq_iff_add_eq_zero.mpr (by decide : (1 : ZMod 2) + 1 = 0),
        show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) from rfl, ZMod.stdAddChar_coe,
        show 2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / ((2 : ℕ) : ℂ) = Real.pi * Complex.I by
          push_cast; ring, Complex.exp_pi_mul_I]
    rw [neg_zero, AddChar.map_zero_eq_one, hchar]; norm_num
  rw [h10, mul_zero, zero_mul, add_zero]
  intro heq
  have hre := congrArg Complex.re heq
  simp only [← Complex.ofReal_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
    Complex.one_re, Complex.ofReal_re] at hre
  have hsq : (1 : ℝ) ^ 2 = ((Real.sqrt 2)⁻¹ * 2) ^ 2 := congrArg (· ^ 2) hre
  rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Discrepancy 14 (Sec. 4.2.3, Eqs. 1001, 1008; Sec. 6.1, Eqs. 1139, 1143; Conclusion, Eq. 1296):
for unit-norm fiducial $\phi = \mathrm{constFiducial}(3)$, coherent-state density weight
$\mathfrak{w} = \mathfrak{w}_\phi$, and momentum power $g(m) = m^1$ ($L = 1$), the cyclic
convolution expansion uses `fourierVec 3 k` ($e^3_k$) rather than `fourierVec 3 (-k)`. -/
theorem erratum_momentum_conv_sign :
    let φ := constFiducial 3
    let w := csWeight 3 φ
    let ψ := EuclideanSpace.basisFun (ZMod 3) ℂ 0
    ‖φ‖ = 1 ∧ w (0, 0) = 1 ∧ QuantumInformation.IsDensityOperator (quantOp 3 w) ∧
      quantMap 3 w (fun p ↦ (p.1.val : ℂ) ^ 1) ψ 1 ≠
        (Real.sqrt 3 : ℂ)⁻¹ * ∑ k : ZMod 3, (k.val : ℂ) ^ 1 *
          ZMod.cyclicConv (fun t ↦ w (0, t) * fourierVec 3 (-k) t)
            (WithLp.ofLp ψ) 1 := by
  intro φ w ψ
  have hφ : ‖φ‖ = 1 := norm_constFiducial
  have hw00 : w (0, 0) = 1 := by
    dsimp only [w, φ]
    rw [csWeight_zero_zero, norm_constFiducial, one_pow, Complex.ofReal_one]
  have hdens : QuantumInformation.IsDensityOperator (quantOp 3 w) :=
    isDensityOperator_quantOp_csWeight hφ
  refine ⟨hφ, hw00, hdens, ?_⟩
  have hw0 : ∀ t : ZMod 3, w (0, t) = 1 := fun t ↦ by
    dsimp only [w, φ]
    have hw_eq : weylOp 3 0 t (constFiducial 3) = constFiducial 3 := by
      ext l; simp [constFiducial_apply]
    rw [csWeight_apply, hw_eq, inner_self_eq_norm_sq_to_K, norm_constFiducial]
    simp
  rw [quantMap_momentum_pow_eq_sum_cyclicConv w 1 ψ 1]
  simp_rw [hw0, one_mul]
  dsimp only [ψ]
  have huniv3 : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  simp_rw [huniv3, Finset.sum_insert (by decide : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3))),
    Finset.sum_insert (by decide : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3))),
    Finset.sum_singleton, ZMod.cyclicConv_apply]
  simp only [pow_one, ZMod.val_zero, ZMod.val_one, show (2 : ZMod 3).val = 2 from rfl,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, fourierVec_apply,
    EuclideanSpace.basisFun_apply, PiLp.single_apply, mul_ite, mul_zero]
  simp_rw [huniv3, Finset.sum_insert (by decide : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3))),
    Finset.sum_insert (by decide : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3))),
    Finset.sum_singleton]
  have hs0 : ¬ ((1 : ZMod 3) - 0 = 0) := by decide
  have hs1 : (1 : ZMod 3) - 1 = 0 := by decide
  have hs2 : ¬ ((1 : ZMod 3) - 2 = 0) := by decide
  have hn1 : -(1 : ZMod 3) = 2 := by decide
  have hn2 : -(2 : ZMod 3) = 1 := by decide
  simp only [hs0, hs1, hs2, hn1, hn2, ↓reduceIte, zero_add, add_zero, mul_one]
  intro h
  have hs3 : (Real.sqrt 3 : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne')
  have hlin : ZMod.stdAddChar (1 : ZMod 3) + 2 * ZMod.stdAddChar (2 : ZMod 3) =
      ZMod.stdAddChar (2 : ZMod 3) + 2 * ZMod.stdAddChar (1 : ZMod 3) := by
    have h1 := mul_left_cancel₀ hs3 h
    exact mul_left_cancel₀ hs3 (by linear_combination h1)
  have hchar : ZMod.stdAddChar (1 : ZMod 3) = ZMod.stdAddChar (2 : ZMod 3) := by
    linear_combination -hlin
  have hc1 : ZMod.stdAddChar (1 : ZMod 3) =
      Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
    rw [show (1 : ZMod 3) = ((1 : ℤ) : ZMod 3) from rfl, ZMod.stdAddChar_coe]
    congr 1; push_cast; ring
  have hc2 : ZMod.stdAddChar (2 : ZMod 3) =
      Complex.exp (((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I) := by
    rw [show (2 : ZMod 3) = ((-1 : ℤ) : ZMod 3) from by decide, ZMod.stdAddChar_coe]
    congr 1; push_cast; ring
  have him := congrArg Complex.im hchar
  rw [hc1, hc2, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg,
    show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_three] at him
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]

/-- Discrepancy 12 (Sec. 5, Eqs. 1106–1107): for unit-norm $\phi = \mathrm{constFiducial}(3)$ and
coherent-state density weight $\mathfrak{w} = \mathfrak{w}_\phi$ ($\mathfrak{w}(0, 0) = 1$,
`IsDensityOperator (quantOp 3 w)`), `portraitKernel 3 w 0 0` equals $1 \neq 1/3$, witnessing the
extra $d^{-1}$ factor in Eq. (1107). -/
theorem erratum_portraitKernel_prefactor :
    let φ := constFiducial 3
    let w := csWeight 3 φ
    ‖φ‖ = 1 ∧ w (0, 0) = 1 ∧ QuantumInformation.IsDensityOperator (quantOp 3 w) ∧
      portraitKernel 3 w 0 0 ≠
        ((3 : ℂ) ^ 2)⁻¹ * ∑ p : ZMod 3 × ZMod 3,
          ((‖w p‖ ^ 2 : ℝ) : ℂ) * ZMod.stdAddChar ((0 : ZMod 3) * p.2 - p.1 * 0) := by
  intro φ w
  have hφ : ‖φ‖ = 1 := norm_constFiducial
  have hw00 : w (0, 0) = 1 := by
    dsimp only [w, φ]
    rw [csWeight_zero_zero, norm_constFiducial, one_pow, Complex.ofReal_one]
  have hdens : QuantumInformation.IsDensityOperator (quantOp 3 w) :=
    isDensityOperator_quantOp_csWeight hφ
  refine ⟨hφ, hw00, hdens, ?_⟩
  have hsym : (quantOp 3 w).IsSymmetric := hdens.1.isSymmetric
  have hsq : quantOp 3 w * quantOp 3 w = quantOp 3 w := by
    dsimp only [w]
    rw [quantOp_csWeight]
    ext ψ l
    simp [InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hφ]
  have hpk1 : portraitKernel 3 w 0 0 = 1 := by
    rw [portraitKernel_apply, transportQuantOp_def, weylOp_zero_zero, ← Module.End.mul_eq_comp,
      ← Module.End.mul_eq_comp, one_mul, LinearMap.adjoint_one, mul_one, hsq, trace_quantOp, hw00]
  have hsum_eq := portraitKernel_eq_sum_of_isSymmetric hsym 0 0
  rw [hpk1] at hsum_eq ⊢
  set S := ∑ p : ZMod 3 × ZMod 3,
    ((‖w p‖ ^ 2 : ℝ) : ℂ) * ZMod.stdAddChar ((0 : ZMod 3) * p.2 - p.1 * 0)
  have hS : S = 3 := by
    have h3 : (1 : ℂ) = ((3 : ℕ) : ℂ)⁻¹ * S := hsum_eq
    push_cast at h3
    linear_combination -3 * h3
  rw [hS]
  norm_num

/-- Discrepancy 13 (Sec. 6.2 & Conclusion, Eqs. 1249–1251, 1285): in odd dimension $d = 3$ (where
`quantOpOdd 3 (parityWeight 3) = parityOp 3` is self-adjoint), for the momentum observable
$g(m) = m$, both `quantMapOdd 3 (parityWeight 3)` and `quantMap 3 (parityWeight 3)` equal
$\mathcal{F}^{-1} g \mathcal{F} \neq \mathcal{F} g \mathcal{F}^{-1}$. -/
theorem erratum_parity_momentum_order :
    let g : ZMod 3 → ℂ := fun m ↦ (m.val : ℂ)
    let rhs :=
      (ZMod.unitaryDFT 3).toLinearMap ∘ₗ diagMulOp 3 g ∘ₗ (ZMod.unitaryDFT 3).symm.toLinearMap
    (quantOpOdd 3 (parityWeight 3)).IsSymmetric ∧
      quantMapOdd 3 (parityWeight 3) (fun p ↦ g p.1) ≠ rhs ∧
      quantMap 3 (parityWeight 3) (fun p ↦ g p.1) ≠ rhs := by
  intro g rhs
  have hsym : (quantOpOdd 3 (parityWeight 3)).IsSymmetric := by
    rw [quantOpOdd_isSymmetric_iff (by decide : Odd 3)]
    intro m n; simp
  have hne :
      (ZMod.unitaryDFT 3).symm.toLinearMap ∘ₗ diagMulOp 3 g ∘ₗ (ZMod.unitaryDFT 3).toLinearMap ≠
        rhs := by
    intro h
    have hev := congrArg
      (fun T : EuclideanSpace ℂ (ZMod 3) →ₗ[ℂ] EuclideanSpace ℂ (ZMod 3) ↦
        T (EuclideanSpace.basisFun (ZMod 3) ℂ 0) 1) h
    have huniv3 : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
    dsimp only [rhs, g] at hev
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
      ZMod.unitaryDFT_symm_apply, ZMod.invDFT_apply, ZMod.unitaryDFT_apply, diagMulOp_apply,
      ZMod.dft_apply, EuclideanSpace.basisFun_apply, PiLp.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero] at hev
    simp_rw [huniv3, Finset.sum_insert (by decide : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3))),
      Finset.sum_insert (by decide : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3))),
      Finset.sum_singleton] at hev
    have h10 : ¬ ((1 : ZMod 3) = 0) := by decide
    have h20 : ¬ ((2 : ZMod 3) = 0) := by decide
    have hn1 : -(1 : ZMod 3) = 2 := by decide
    have hn2 : -(2 : ZMod 3) = 1 := by decide
    simp only [h10, h20, hn1, hn2, ↓reduceIte, ZMod.val_zero, ZMod.val_one,
      show (2 : ZMod 3).val = 2 from rfl, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      neg_zero, AddChar.map_zero_eq_one, zero_mul, one_mul, mul_one, add_zero, zero_add] at hev
    have hs : (Real.sqrt 3 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
    have hlhs : (Real.sqrt 3 : ℂ) * ((3 : ℂ)⁻¹ * (ZMod.stdAddChar (1 : ZMod 3) *
          (Real.sqrt 3 : ℂ)⁻¹ + ZMod.stdAddChar (2 : ZMod 3) * (2 * (Real.sqrt 3 : ℂ)⁻¹))) =
        (3 : ℂ)⁻¹ * (ZMod.stdAddChar (1 : ZMod 3) + 2 * ZMod.stdAddChar (2 : ZMod 3)) := by
      calc (Real.sqrt 3 : ℂ) * ((3 : ℂ)⁻¹ * (ZMod.stdAddChar (1 : ZMod 3) *
            (Real.sqrt 3 : ℂ)⁻¹ + ZMod.stdAddChar (2 : ZMod 3) * (2 * (Real.sqrt 3 : ℂ)⁻¹)))
          = ((Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ)⁻¹) *
              ((3 : ℂ)⁻¹ * (ZMod.stdAddChar (1 : ZMod 3) + 2 * ZMod.stdAddChar (2 : ZMod 3))) := by
                ring
        _ = (3 : ℂ)⁻¹ * (ZMod.stdAddChar (1 : ZMod 3) + 2 * ZMod.stdAddChar (2 : ZMod 3)) := by
            rw [mul_inv_cancel₀ hs, one_mul]
    have hrhs : (Real.sqrt 3 : ℂ)⁻¹ * (ZMod.stdAddChar (2 : ZMod 3) * ((Real.sqrt 3 : ℂ) *
          (3 : ℂ)⁻¹) + ZMod.stdAddChar (1 : ZMod 3) * (2 * ((Real.sqrt 3 : ℂ) * (3 : ℂ)⁻¹))) =
        (3 : ℂ)⁻¹ * (ZMod.stdAddChar (2 : ZMod 3) + 2 * ZMod.stdAddChar (1 : ZMod 3)) := by
      calc (Real.sqrt 3 : ℂ)⁻¹ * (ZMod.stdAddChar (2 : ZMod 3) * ((Real.sqrt 3 : ℂ) *
            (3 : ℂ)⁻¹) + ZMod.stdAddChar (1 : ZMod 3) * (2 * ((Real.sqrt 3 : ℂ) * (3 : ℂ)⁻¹)))
          = ((Real.sqrt 3 : ℂ)⁻¹ * (Real.sqrt 3 : ℂ)) *
              ((3 : ℂ)⁻¹ * (ZMod.stdAddChar (2 : ZMod 3) + 2 * ZMod.stdAddChar (1 : ZMod 3))) := by
                ring
        _ = (3 : ℂ)⁻¹ * (ZMod.stdAddChar (2 : ZMod 3) + 2 * ZMod.stdAddChar (1 : ZMod 3)) := by
            rw [inv_mul_cancel₀ hs, one_mul]
    rw [hlhs, hrhs] at hev
    have hcan := mul_left_cancel₀ (by norm_num : (3 : ℂ)⁻¹ ≠ 0) hev
    have hchar : ZMod.stdAddChar (1 : ZMod 3) = ZMod.stdAddChar (2 : ZMod 3) := by
      linear_combination -hcan
    have hc1 : ZMod.stdAddChar (1 : ZMod 3) =
        Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
      rw [show (1 : ZMod 3) = ((1 : ℤ) : ZMod 3) from rfl, ZMod.stdAddChar_coe]
      congr 1; push_cast; ring
    have hc2 : ZMod.stdAddChar (2 : ZMod 3) =
        Complex.exp (((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I) := by
      rw [show (2 : ZMod 3) = ((-1 : ℤ) : ZMod 3) from by decide, ZMod.stdAddChar_coe]
      congr 1; push_cast; ring
    have him := congrArg Complex.im hchar
    rw [hc1, hc2, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three] at him
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  refine ⟨hsym, ?_, ?_⟩
  · rw [quantMapOdd_parityWeight_momentum_eq (by decide : Odd 3) g]; exact hne
  · rw [quantMap_parityWeight_momentum_eq g]; exact hne

end Papers.arxiv_2412_18521
