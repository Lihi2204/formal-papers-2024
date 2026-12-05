module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Yu. Osipenko, "Recovery of
   differential operators from a noisy Fourier transform", arXiv:2404.03917,
   https://arxiv.org/abs/2404.03917. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03917.Defs
public import Papers.arxiv_2404_03917.FractionalDerivativeL2
public import Papers.arxiv_2404_03917.GeneralizedLaplaceL2

import Papers.arxiv_2404_03917.FractionalDerivativeLp

/-!
# Distributional Differential Operators and Integer-Order Rewrites

Connection between the Fourier-multiplier operators $D^\alpha$ and $\Lambda_2$ and classical
distributional derivatives on $\mathcal{S}'(\mathbb{R}^d, \mathbb{C})$, plus the explicit
supremum form of `\eqref{eq1.1}` and the integer-order rewrites (`main.tex` lines 113–115, 191,
476–479, 720–726), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Supremum symmetry bound (`\eqref{eq1.1}`)**: `iSup_norm_opLambda_le_optimalRecoveryError`.
2. **Non-unitary Fourier transform of directional and coordinate derivatives**:
   `nonUnitaryFourierTD_lineDerivOp`, `iteratedCoordDeriv`,
   `nonUnitaryFourierTD_iteratedCoordDeriv`, and `nonUnitaryFourierTD_neg_laplacian`.
3. **Distributional identification of $\Lambda_2 = -\Delta$ and
   $D^{k e_j} = \partial^k / \partial t_j^k$**:
   `opLambda_two_two_eq_neg_laplacian`, `opLambda_nat_coord_eq_iteratedCoordDeriv`,
   `norm_opLambda_nat_coord_eq`, `corollary_2_integer_order_rewrite`, and
   `corollary_4_integer_order_rewrite`.

## Main declarations

- `Papers.arxiv_2404_03917.iSup_norm_opLambda_le_optimalRecoveryError`,
  `Papers.arxiv_2404_03917.nonUnitaryFourierTD_lineDerivOp`,
  `Papers.arxiv_2404_03917.iteratedCoordDeriv`,
  `Papers.arxiv_2404_03917.nonUnitaryFourierTD_iteratedCoordDeriv`,
  `Papers.arxiv_2404_03917.nonUnitaryFourierTD_neg_laplacian`,
  `Papers.arxiv_2404_03917.opLambda_two_two_eq_neg_laplacian`,
  `Papers.arxiv_2404_03917.opLambda_nat_coord_eq_iteratedCoordDeriv`,
  `Papers.arxiv_2404_03917.norm_opLambda_nat_coord_eq`,
  `Papers.arxiv_2404_03917.corollary_2_integer_order_rewrite`,
  `Papers.arxiv_2404_03917.corollary_4_integer_order_rewrite`.

## Source correspondence

- `main.tex` (`arXiv:2404.03917`, Section 2, `\eqref{eq1.1}`,
  lines 113–115): `iSup_norm_opLambda_le_optimalRecoveryError`.
- `main.tex` (`arXiv:2404.03917`, Section 3, line 191,
  $\Lambda_2 = -\Delta$): `nonUnitaryFourierTD_neg_laplacian`,
  `opLambda_two_two_eq_neg_laplacian`.
- `main.tex` (`arXiv:2404.03917`, Section 3, lines 476–479):
  `corollary_2_integer_order_rewrite`.
- `main.tex` (`arXiv:2404.03917`, Section 4, lines 720–726):
  `corollary_4_integer_order_rewrite`.

## Formalization Notes

None.
-/

public section

open MeasureTheory SchwartzMap FourierTransform LineDeriv Laplacian
open scoped ENNReal

namespace Papers.arxiv_2404_03917

/-! ### Explicit Supremum Symmetry Bound `\eqref{eq1.1}` -/

section SymmetrySupremum

/-- Explicit supremum formulation of `\eqref{eq1.1}` (`main.tex` lines 113–115):
$\sup_{x \in W_p,\ \|Fx\|_{L^p} \le \delta} \|\Lambda x\|_{L^2} \le E_p(\Lambda, D)$. -/
theorem iSup_norm_opLambda_le_optimalRecoveryError {d : ℕ}
    (φ ψ : EuclideanSpace ℝ (Fin d) → ℂ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (δ : ℝ) :
    (⨆ (x ∈ recoveryClass φ ψ p)
      (fx : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (_ : HasFourierRepLp p x fx) (_ : ‖fx‖ ≤ δ),
      ENNReal.ofReal ‖opLambda φ ψ p x‖) ≤
    optimalRecoveryError φ ψ p δ :=
  iSup₂_le fun _ hx ↦ iSup₂_le fun _ hfx ↦ iSup_le fun hfx_norm ↦
    norm_opLambda_le_optimalRecoveryError hx hfx hfx_norm

end SymmetrySupremum

/-! ### Distributional Derivatives under `nonUnitaryFourierTD` -/

section DistributionalFourier

private noncomputable def innerComplexCLM {d : ℕ} (m : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ ↦ (inner ℝ ξ m : ℂ)
      map_add' := fun x y ↦ by rw [inner_add_left, Complex.ofReal_add]
      map_smul' := fun r x ↦ by
        rw [inner_smul_left, RCLike.conj_to_real, Complex.ofReal_mul, RingHom.id_apply,
          Complex.real_smul] }

private lemma hasTemperateGrowth_inner_complex {d : ℕ} (m : EuclideanSpace ℝ (Fin d)) :
    (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (inner ℝ ξ m : ℂ)).HasTemperateGrowth :=
  (innerComplexCLM m).hasTemperateGrowth

private lemma hasTemperateGrowth_coord_complex {d : ℕ} (j : Fin d) :
    (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (ξ j : ℂ)).HasTemperateGrowth := by
  have heq : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (ξ j : ℂ)) =
      fun ξ : EuclideanSpace ℝ (Fin d) ↦ (inner ℝ ξ (EuclideanSpace.single j (1 : ℝ)) : ℂ) := by
    ext ξ
    rw [← EuclideanSpace.basisFun_apply, EuclideanSpace.inner_basisFun_real (Fin d) ξ j]
  rw [heq]
  exact hasTemperateGrowth_inner_complex (EuclideanSpace.single j (1 : ℝ))

/-- Non-unitary Fourier transform of a directional derivative on tempered distributions:
$F(\partial_m u)(\xi) = i \langle \xi, m \rangle (Fu)(\xi)$. -/
theorem nonUnitaryFourierTD_lineDerivOp (d : ℕ)
    (u : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (m : EuclideanSpace ℝ (Fin d)) :
    nonUnitaryFourierTD d (∂_{m} u) =
      TemperedDistribution.smulLeftCLM ℂ
        (fun ξ : EuclideanSpace ℝ (Fin d) ↦ Complex.I * (inner ℝ ξ m : ℂ))
        (nonUnitaryFourierTD d u) := by
  ext ψ
  have hinner_tg : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ inner ℝ ξ m).HasTemperateGrowth := by
    fun_prop
  have hmult_tg :
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦ Complex.I * (inner ℝ ξ m : ℂ)).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const Complex.I).mul (hasTemperateGrowth_inner_complex m)
  set S_inv : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.smulLeft
      (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero Real.two_pi_pos.ne'))
  have hschwartz_arg :
      -(∂_{m} (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ S_inv (𝓕 ψ))) =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ S_inv
        (𝓕 (SchwartzMap.smulLeftCLM ℂ
          (fun ξ : EuclideanSpace ℝ (Fin d) ↦ Complex.I * (inner ℝ ξ m : ℂ)) ψ)) := by
    rw [SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv (𝕜 := ℂ) m S_inv (𝓕 ψ),
      SchwartzMap.lineDerivOp_fourier_eq]
    have htg' : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ inner ℝ ξ (S_inv m)).HasTemperateGrowth := by
      fun_prop
    have hsmul_inner :
        SchwartzMap.smulLeftCLM ℂ (inner ℝ · (S_inv m)) ψ =
        (((2 * Real.pi)⁻¹ : ℝ) : ℂ) • SchwartzMap.smulLeftCLM ℂ (inner ℝ · m) ψ := by
      ext ξ
      rw [SchwartzMap.smulLeftCLM_apply_apply htg', smul_apply,
        SchwartzMap.smulLeftCLM_apply_apply hinner_tg]
      change inner ℝ ξ ((2 * Real.pi)⁻¹ • m) • ψ ξ =
        (((2 * Real.pi)⁻¹ : ℝ) : ℂ) • (inner ℝ ξ m • ψ ξ)
      rw [inner_smul_right, Complex.real_smul, Complex.real_smul, Complex.ofReal_mul, smul_eq_mul,
        mul_assoc]
    have hsmul_I :
        Complex.I • SchwartzMap.smulLeftCLM ℂ (inner ℝ · m) ψ =
        SchwartzMap.smulLeftCLM ℂ
          (fun ξ : EuclideanSpace ℝ (Fin d) ↦ Complex.I * (inner ℝ ξ m : ℂ)) ψ := by
      ext ξ
      rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hinner_tg,
        SchwartzMap.smulLeftCLM_apply_apply hmult_tg, Complex.real_smul, smul_eq_mul, smul_eq_mul,
        mul_assoc]
    rw [hsmul_inner, ← hsmul_I, smul_smul, FourierSMul.fourier_smul, map_smul,
      FourierSMul.fourier_smul, map_smul, ← neg_smul]
    congr 1
    push_cast
    field_simp [Real.two_pi_pos.ne']
  rw [nonUnitaryFourierTD_apply, TemperedDistribution.lineDerivOp_apply_apply,
    hschwartz_arg, TemperedDistribution.smulLeftCLM_apply_apply, nonUnitaryFourierTD_apply]

/-- Iterated partial derivative $\partial^k / \partial t_j^k$ on tempered distributions
$\mathcal{S}'(\mathbb{R}^d, \mathbb{C})$. -/
@[expose] noncomputable def iteratedCoordDeriv {d : ℕ} (j : Fin d) :
    ℕ → 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) → 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)
  | 0, u => u
  | k + 1, u => ∂_{EuclideanSpace.single j (1 : ℝ)} (iteratedCoordDeriv j k u)

@[simp]
theorem iteratedCoordDeriv_zero {d : ℕ} (j : Fin d) (u : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    iteratedCoordDeriv j 0 u = u :=
  rfl

@[simp]
theorem iteratedCoordDeriv_succ {d : ℕ} (j : Fin d) (k : ℕ)
    (u : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    iteratedCoordDeriv j (k + 1) u =
      ∂_{EuclideanSpace.single j (1 : ℝ)} (iteratedCoordDeriv j k u) :=
  rfl

private lemma hasTemperateGrowth_fracDiffSymbol_nat_coord {d : ℕ} (j : Fin d) (k : ℕ) :
    (fracDiffSymbol d (fun i ↦ if i = j then (k : ℝ) else 0)).HasTemperateGrowth := by
  have heq : fracDiffSymbol d (fun i ↦ if i = j then (k : ℝ) else 0) =
      fun ξ : EuclideanSpace ℝ (Fin d) ↦ (Complex.I * (ξ j : ℂ)) ^ k := by
    ext ξ
    rw [fracDiffSymbol_def, Finset.prod_eq_single j]
    · simp only [↓reduceIte, Complex.ofReal_natCast, Complex.cpow_natCast]
    · intro i _ hij; simp [hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [heq]
  exact ((Function.HasTemperateGrowth.const Complex.I).mul
    (hasTemperateGrowth_coord_complex j)).pow k

/-- Non-unitary Fourier transform of the $k$-th coordinate partial derivative:
$F(\partial^k u / \partial t_j^k) = (i \xi_j)^k F u$. -/
theorem nonUnitaryFourierTD_iteratedCoordDeriv {d : ℕ} (j : Fin d) (k : ℕ)
    (u : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    nonUnitaryFourierTD d (iteratedCoordDeriv j k u) =
      TemperedDistribution.smulLeftCLM ℂ
        (fracDiffSymbol d (fun i ↦ if i = j then (k : ℝ) else 0))
        (nonUnitaryFourierTD d u) := by
  induction k with
  | zero =>
    have h1 : fracDiffSymbol d (fun i ↦ if i = j then ((0 : ℕ) : ℝ) else 0) =
        fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℂ) := by
      ext ξ; simp [fracDiffSymbol_def]
    rw [iteratedCoordDeriv_zero, h1, TemperedDistribution.smulLeftCLM_const, one_smul]
  | succ k ih =>
    have hmult_tg :
        (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          Complex.I * (inner ℝ ξ (EuclideanSpace.single j (1 : ℝ)) : ℂ)).HasTemperateGrowth :=
      (Function.HasTemperateGrowth.const Complex.I).mul
        (hasTemperateGrowth_inner_complex (EuclideanSpace.single j (1 : ℝ)))
    rw [iteratedCoordDeriv_succ, nonUnitaryFourierTD_lineDerivOp, ih,
      TemperedDistribution.smulLeftCLM_smulLeftCLM_apply
        (hasTemperateGrowth_fracDiffSymbol_nat_coord j k) hmult_tg]
    refine congrArg
      (fun g ↦ TemperedDistribution.smulLeftCLM ℂ g (nonUnitaryFourierTD d u)) ?_
    ext ξ
    have hinner : inner ℝ ξ (EuclideanSpace.single j (1 : ℝ)) = ξ j := by
      rw [← EuclideanSpace.basisFun_apply]
      exact EuclideanSpace.inner_basisFun_real (Fin d) ξ j
    have hprod_k : fracDiffSymbol d (fun i ↦ if i = j then (k : ℝ) else 0) ξ =
        (Complex.I * (ξ j : ℂ)) ^ k := by
      rw [fracDiffSymbol_def, Finset.prod_eq_single j]
      · simp only [↓reduceIte, Complex.ofReal_natCast, Complex.cpow_natCast]
      · intro i _ hij; simp [hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hprod_succ : fracDiffSymbol d (fun i ↦ if i = j then ((k + 1 : ℕ) : ℝ) else 0) ξ =
        (Complex.I * (ξ j : ℂ)) ^ (k + 1) := by
      rw [fracDiffSymbol_def, Finset.prod_eq_single j]
      · simp only [↓reduceIte, Complex.ofReal_natCast, Complex.cpow_natCast]
      · intro i _ hij; simp [hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [Pi.mul_apply, hprod_k, hprod_succ, hinner, pow_succ]

/-- Distributional identity $-\Delta u = F^{-1}(\psi_2 \cdot F u)$ on
$\mathcal{S}'(\mathbb{R}^d, \mathbb{C})$. -/
theorem nonUnitaryFourierTD_neg_laplacian (d : ℕ)
    (u : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    nonUnitaryFourierTD d (-Δ u) =
      TemperedDistribution.smulLeftCLM ℂ (genLaplaceSymbol d 2 2)
        (nonUnitaryFourierTD d u) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hlap : -Δ u = ∑ j : Fin d, -(∂_{b j} (∂_{b j} u)) := by
    rw [TemperedDistribution.laplacian_eq_sum b u, Finset.sum_neg_distrib]
  rw [hlap, map_sum]
  have hterm : ∀ j : Fin d,
      nonUnitaryFourierTD d (-(∂_{b j} (∂_{b j} u))) =
        TemperedDistribution.smulLeftCLM ℂ
          (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ((ξ j ^ 2 : ℝ) : ℂ))
          (nonUnitaryFourierTD d u) := by
    intro j
    have hmult_tg :
        (fun ξ : EuclideanSpace ℝ (Fin d) ↦ Complex.I * (inner ℝ ξ (b j) : ℂ)).HasTemperateGrowth :=
      (Function.HasTemperateGrowth.const Complex.I).mul (hasTemperateGrowth_inner_complex (b j))
    rw [map_neg, nonUnitaryFourierTD_lineDerivOp, nonUnitaryFourierTD_lineDerivOp,
      TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hmult_tg hmult_tg,
      ← neg_apply, ← TemperedDistribution.smulLeftCLM_neg (hmult_tg.mul hmult_tg)]
    refine congrArg
      (fun g ↦ TemperedDistribution.smulLeftCLM ℂ g (nonUnitaryFourierTD d u)) ?_
    ext ξ
    have hj : inner ℝ ξ (b j) = ξ j := EuclideanSpace.inner_basisFun_real (Fin d) ξ j
    simp only [Pi.neg_apply, Pi.mul_apply, hj]
    calc
      -(Complex.I * (ξ j : ℂ) * (Complex.I * (ξ j : ℂ)))
          = -(Complex.I * Complex.I) * ((ξ j : ℂ) * (ξ j : ℂ)) := by ring
      _ = ((ξ j ^ 2 : ℝ) : ℂ) := by
            rw [Complex.I_mul_I, neg_neg, one_mul, sq, Complex.ofReal_mul]
  simp_rw [hterm]
  have htg_sq : ∀ j ∈ (Finset.univ : Finset (Fin d)),
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ((ξ j ^ 2 : ℝ) : ℂ)).HasTemperateGrowth := by
    intro j _
    have heq : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ((ξ j ^ 2 : ℝ) : ℂ)) =
        (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (ξ j : ℂ)) *
          (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (ξ j : ℂ)) := by
      ext ξ; simp [sq, Complex.ofReal_mul]
    rw [heq]
    exact (hasTemperateGrowth_coord_complex j).mul (hasTemperateGrowth_coord_complex j)
  rw [← sum_apply, ← TemperedDistribution.smulLeftCLM_sum htg_sq]
  refine congrArg
    (fun g ↦ TemperedDistribution.smulLeftCLM ℂ g (nonUnitaryFourierTD d u)) ?_
  ext ξ
  rw [genLaplaceSymbol_def, psiTheta_def]
  simp only [div_self (two_ne_zero (α := ℝ)), Real.rpow_one, Real.rpow_two, sq_abs,
    Complex.ofReal_sum]

end DistributionalFourier

/-! ### Operator Identifications $\Lambda_2 = -\Delta$ and $D^{k e_j}$ -/

section OperatorIdentifications

/-- **Identity $\Lambda_2 = -\Delta$ (`main.tex` line 191)**: for every admissible
distribution $x \in X_p$, the Fourier-multiplier operator $\Lambda_2 x = F^{-1}(\psi_2 F x)$
coincides in $\mathcal{S}'(\mathbb{R}^d, \mathbb{C})$ with $-\Delta x$. -/
theorem opLambda_two_two_eq_neg_laplacian {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℂ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    (hx : AdmissiblePoint φ (genLaplaceSymbol d 2 2) p x) :
    Lp.toTemperedDistribution (opLambda φ (genLaplaceSymbol d 2 2) p x) = -Δ x := by
  obtain ⟨fx, φfx, ψfx, hfx, hφ, hψ⟩ := hx
  apply (nonUnitaryFourierTD d).injective
  rw [opLambda_eq_of_hasFourierRepLp hfx hφ hψ,
    ← nonUnitaryFourierTD_symm_toTemperedDistribution_eq,
    LinearEquiv.apply_symm_apply, nonUnitaryFourierTD_neg_laplacian, hfx]
  ext u
  rw [Lp.toTemperedDistribution_apply, TemperedDistribution.smulLeftCLM_apply_apply,
    Lp.toTemperedDistribution_apply]
  have htg : (genLaplaceSymbol d 2 2).HasTemperateGrowth := by
    have heq : genLaplaceSymbol d 2 2 =
        fun ξ : EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin d, ((ξ j ^ 2 : ℝ) : ℂ) := by
      ext ξ
      rw [genLaplaceSymbol_def, psiTheta_def]
      simp only [div_self (two_ne_zero (α := ℝ)), Real.rpow_one, Real.rpow_two, sq_abs,
        Complex.ofReal_sum]
    rw [heq]
    refine Function.HasTemperateGrowth.sum fun j _ ↦ ?_
    have heq_j : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ((ξ j ^ 2 : ℝ) : ℂ)) =
        (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (ξ j : ℂ)) *
          (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (ξ j : ℂ)) := by
      ext ξ; simp [sq, Complex.ofReal_mul]
    rw [heq_j]
    exact (hasTemperateGrowth_coord_complex j).mul (hasTemperateGrowth_coord_complex j)
  refine integral_congr_ae ?_
  filter_upwards [hψ] with ξ hψξ
  simp only [hψξ, SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul]
  ring

/-- **Identity $D^{k e_j} = \partial^k / \partial t_j^k$ (`main.tex` lines 476–479, 720–726)**:
for every admissible distribution $x \in X_p$ and integer $k \in \mathbb{N}$, the Fourier-multiplier
derivative $D^{k e_j} x$ coincides in $\mathcal{S}'(\mathbb{R}^d, \mathbb{C})$ with the
distributional partial derivative $\partial^k x / \partial t_j^k$. -/
theorem opLambda_nat_coord_eq_iteratedCoordDeriv {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℂ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (j : Fin d) (k : ℕ) {x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    (hx : AdmissiblePoint φ (fracDiffSymbol d (fun i ↦ if i = j then (k : ℝ) else 0)) p x) :
    Lp.toTemperedDistribution
      (opLambda φ (fracDiffSymbol d (fun i ↦ if i = j then (k : ℝ) else 0)) p x) =
      iteratedCoordDeriv j k x := by
  obtain ⟨fx, φfx, ψfx, hfx, hφ, hψ⟩ := hx
  apply (nonUnitaryFourierTD d).injective
  rw [opLambda_eq_of_hasFourierRepLp hfx hφ hψ,
    ← nonUnitaryFourierTD_symm_toTemperedDistribution_eq,
    LinearEquiv.apply_symm_apply, nonUnitaryFourierTD_iteratedCoordDeriv, hfx]
  ext u
  rw [Lp.toTemperedDistribution_apply, TemperedDistribution.smulLeftCLM_apply_apply,
    Lp.toTemperedDistribution_apply]
  have htg := hasTemperateGrowth_fracDiffSymbol_nat_coord j k
  refine integral_congr_ae ?_
  filter_upwards [hψ] with ξ hψξ
  simp only [hψξ, SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul]
  ring

/-- For integer $k \in \mathbb{N}$ ($k \ge 1$), the $L^2$ norm of the coordinate derivative
$D^{k e_j} x$ equals the $L^2$ norm of the distributional partial derivative
$\partial^k x / \partial t_j^k$ (via its $L^2$ representative). -/
theorem norm_opLambda_nat_coord_eq {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℂ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (j : Fin d) (k : ℕ) {x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    (hx : AdmissiblePoint φ (fracDiffSymbol d (fun i ↦ if i = j then (k : ℝ) else 0)) p x)
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hg : Lp.toTemperedDistribution g = iteratedCoordDeriv j k x) :
    ‖opLambda φ (fracDiffSymbol d (fun i ↦ if i = j then (k : ℝ) else 0)) p x‖ = ‖g‖ := by
  have heq : Lp.toTemperedDistribution
      (opLambda φ (fracDiffSymbol d (fun i ↦ if i = j then (k : ℝ) else 0)) p x) =
      Lp.toTemperedDistribution g :=
    (opLambda_nat_coord_eq_iteratedCoordDeriv j k hx).trans hg.symm
  have hker :
      opLambda φ (fracDiffSymbol d (fun i ↦ if i = j then (k : ℝ) else 0)) p x - g ∈
        (MeasureTheory.Lp.toTemperedDistributionCLM ℂ
          (volume : Measure (EuclideanSpace ℝ (Fin d))) 2).ker := by
    rw [LinearMap.mem_ker]
    change Lp.toTemperedDistribution
      (opLambda φ (fracDiffSymbol d (fun i ↦ if i = j then (k : ℝ) else 0)) p x - g) = 0
    ext ψ
    have hint1 : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        ψ ξ • opLambda φ (fracDiffSymbol d (fun i ↦ if i = j then (k : ℝ) else 0)) p x ξ)
        volume :=
      (SchwartzMap.memLp ψ (2 : ℝ≥0∞).conjExponent volume).integrable_mul (Lp.memLp _)
    have hint2 : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ψ ξ • g ξ) volume :=
      (SchwartzMap.memLp ψ (2 : ℝ≥0∞).conjExponent volume).integrable_mul (Lp.memLp g)
    rw [Lp.toTemperedDistribution_apply, zero_apply,
      ← sub_eq_zero.mpr (congrArg (fun u ↦ u ψ) heq),
      Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply, ← integral_sub hint1 hint2]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub
      (opLambda φ (fracDiffSymbol d (fun i ↦ if i = j then (k : ℝ) else 0)) p x) g] with ξ hξ
    rw [hξ, Pi.sub_apply, smul_sub]
  rw [MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot, Submodule.mem_bot, sub_eq_zero] at hker
  rw [hker]

/-- **Integer-order rewrite of Corollary 2 (`main.tex` lines 476–479)**: for integer
$\nu = k \in \mathbb{N}$ ($k \ge 1$), the Sobolev constraint in `\eqref{Sl2a}` is expressed
directly via the $L^2$ norms of the distributional partial derivatives
$\partial^k x / \partial t_j^k$. -/
theorem corollary_2_integer_order_rewrite {d : ℕ} [NeZero d] {θ η : ℝ} {k : ℕ}
    (hη : 0 < η) (hηk : η < (k : ℝ)) (hθ : 0 < θ) (hθμ : θ ≤ 2 * (k : ℝ))
    {x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    (hx : AdmissiblePoint (genLaplaceSymbol d (2 * (k : ℝ)) (k : ℝ))
      (genLaplaceSymbol d θ η) 2 x)
    {fx : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hfx : HasFourierRepLp 2 x fx)
    {g : Fin d → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hg : ∀ j : Fin d, Lp.toTemperedDistribution (g j) = iteratedCoordDeriv j k x) :
    ‖opLambda (genLaplaceSymbol d (2 * (k : ℝ)) (k : ℝ)) (genLaplaceSymbol d θ η) 2 x‖ ≤
      sharpConstGenLaplaceL2 d θ η (2 * (k : ℝ)) (k : ℝ) * ‖fx‖ ^ (1 - η / (k : ℝ)) *
        (∑ j : Fin d, ‖g j‖ ^ 2) ^ (η / (2 * (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := hη.trans hηk
  have hadm_j : ∀ j : Fin d,
      AdmissiblePoint (genLaplaceSymbol d (2 * (k : ℝ)) (k : ℝ))
        (fracDiffSymbol d (fun i ↦ if i = j then (k : ℝ) else 0)) 2 x := by
    intro j
    obtain ⟨fx₀, φfx, _, hfx₀, hφ, _⟩ := hx
    have hmem_j : MemLp (fun ξ ↦
        fracDiffSymbol d (fun i ↦ if i = j then (k : ℝ) else 0) ξ * fx₀ ξ) 2 volume := by
      refine (Lp.memLp φfx).of_le_mul (c := 1)
        ((measurable_fracDiffSymbol d _).aestronglyMeasurable.mul (Lp.aestronglyMeasurable fx₀)) ?_
      filter_upwards [hφ] with ξ hφξ
      rw [one_mul, hφξ, norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hsq : ‖fracDiffSymbol d (fun i ↦ if i = j then (k : ℝ) else 0) ξ‖ ^ 2 ≤
          ‖genLaplaceSymbol d (2 * (k : ℝ)) (k : ℝ) ξ‖ ^ 2 := by
        rw [norm_genLaplaceSymbol]
        nth_rw 2 [sq]
        rw [← Real.rpow_add_of_nonneg
          (psiTheta_nonneg d (2 * (k : ℝ)) ξ) (by positivity) (by positivity),
          add_halves, ← sum_norm_sq_fracDiffSymbol_eq_psiTheta_pow hk_pos ξ]
        exact Finset.single_le_sum
          (f := fun i ↦ ‖fracDiffSymbol d (fun l ↦ if l = i then (k : ℝ) else 0) ξ‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    exact ⟨fx₀, φfx, hmem_j.toLp _, hfx₀, hφ, hmem_j.coeFn_toLp⟩
  have hsum :
      (∑ j : Fin d, ‖g j‖ ^ 2) =
      ∑ j : Fin d,
        ‖opLambda (genLaplaceSymbol d (2 * (k : ℝ)) (k : ℝ))
          (fracDiffSymbol d (fun i ↦ if i = j then (k : ℝ) else 0)) 2 x‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_opLambda_nat_coord_eq j k (hadm_j j) (hg j)]
  rw [hsum]
  exact norm_opLambda_genLaplace_le_sum_partial hη hηk hθ hθμ hx hfx

/-- **Integer-order rewrite of Corollary 4 (`main.tex` lines 720–726)**: for integer
$\nu = k \in \mathbb{N}$ ($k \ge 1$), the Sobolev constraint in `\eqref{Sl2aaa}` is expressed
directly via the $L^2$ norms of the distributional partial derivatives
$\partial^k x / \partial t_j^k$. -/
theorem corollary_4_integer_order_rewrite {d : ℕ} {α : Fin d → ℝ} {k : ℕ}
    (hα : ∀ j, 0 ≤ α j) (hα_pos : 0 < absAlpha α) (hαk : absAlpha α < (k : ℝ))
    {x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    (hx : AdmissiblePoint (genLaplaceSymbol d (2 * (k : ℝ)) (k : ℝ)) (fracDiffSymbol d α) 2 x)
    {fx : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hfx : HasFourierRepLp 2 x fx)
    {g : Fin d → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hg : ∀ j : Fin d, Lp.toTemperedDistribution (g j) = iteratedCoordDeriv j k x) :
    ‖opLambda (genLaplaceSymbol d (2 * (k : ℝ)) (k : ℝ)) (fracDiffSymbol d α) 2 x‖ ≤
      sharpConstFracDiffL2 d α (2 * (k : ℝ)) (k : ℝ) * ‖fx‖ ^ (1 - absAlpha α / (k : ℝ)) *
        (∑ j : Fin d, ‖g j‖ ^ 2) ^ (absAlpha α / (2 * (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_trans hα_pos hαk
  have hadm_j : ∀ j : Fin d,
      AdmissiblePoint (genLaplaceSymbol d (2 * (k : ℝ)) (k : ℝ))
        (fracDiffSymbol d (fun i ↦ if i = j then (k : ℝ) else 0)) 2 x := by
    intro j
    obtain ⟨fx₀, φfx, _, hfx₀, hφ, _⟩ := hx
    have hmem_j : MemLp (fun ξ ↦
        fracDiffSymbol d (fun i ↦ if i = j then (k : ℝ) else 0) ξ * fx₀ ξ) 2 volume := by
      refine (Lp.memLp φfx).of_le_mul (c := 1)
        ((measurable_fracDiffSymbol d _).aestronglyMeasurable.mul (Lp.aestronglyMeasurable fx₀)) ?_
      filter_upwards [hφ] with ξ hφξ
      rw [one_mul, hφξ, norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hsq : ‖fracDiffSymbol d (fun i ↦ if i = j then (k : ℝ) else 0) ξ‖ ^ 2 ≤
          ‖genLaplaceSymbol d (2 * (k : ℝ)) (k : ℝ) ξ‖ ^ 2 := by
        rw [norm_genLaplaceSymbol]
        nth_rw 2 [sq]
        rw [← Real.rpow_add_of_nonneg
          (psiTheta_nonneg d (2 * (k : ℝ)) ξ) (by positivity) (by positivity),
          add_halves, ← sum_norm_sq_fracDiffSymbol_eq_psiTheta_pow hk_pos ξ]
        exact Finset.single_le_sum
          (f := fun i ↦ ‖fracDiffSymbol d (fun l ↦ if l = i then (k : ℝ) else 0) ξ‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    exact ⟨fx₀, φfx, hmem_j.toLp _, hfx₀, hφ, hmem_j.coeFn_toLp⟩
  have hsum :
      (∑ j : Fin d, ‖g j‖ ^ 2) =
      ∑ j : Fin d,
        ‖opLambda (genLaplaceSymbol d (2 * (k : ℝ)) (k : ℝ))
          (fracDiffSymbol d (fun i ↦ if i = j then (k : ℝ) else 0)) 2 x‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_opLambda_nat_coord_eq j k (hadm_j j) (hg j)]
  rw [hsum]
  obtain ⟨_, _, _, h4, _⟩ :=
    corollary_4_fracDiff_L2_even (d := d) (α := α) (ν := (k : ℝ)) (δ := 1)
      hα hα_pos hαk zero_lt_one
  exact h4 x hx fx hfx

end OperatorIdentifications

end Papers.arxiv_2404_03917
