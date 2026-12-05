module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bochao Chen, Yixian Gao, Zhaosheng Feng,
   Huiying Liu, "Quasi-periodic response solutions of nonlinear plate models with nonlocal
   energy damping", arXiv:2401.02628 (v3), https://arxiv.org/abs/2401.02628. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2401_02628.NonlocalNonlinearity

/-!
# Full-Torus Spectral Operators, Instantaneous Energy, and Plate PDE Residual

This module formalizes the spectral differential operators on the full spatiotemporal
analytic-Sobolev space `BeamSpace` ($H^{\rho,s}$), the positive-strip Sobolev embedding
`angleSpaceOfPosStrip`, the full-torus instantaneous plate energy `energyAngleFull` and its
exact $\Pi_0 \oplus \Pi_0^\perp$ orthogonality decomposition, and the full-torus nonlinear
plate PDE operator `fullBeamTorusOp` from Section 2 (`\eqref{kirchhoff1}` and `\eqref{E:Func}`)
of Bochao Chen, Yixian Gao, Zhaosheng Feng, and Huiying Liu, *Quasi-periodic response solutions
of nonlinear plate models with nonlocal energy damping* (`arXiv:2401.02628v3`, `main.tex`
lines 188–289).

## Main declarations

- `angleSpaceOfPosStrip`, `coeff_angleSpaceOfPosStrip`
- `fourierMultSpace`, `coeff_fourierMultSpace`, `abs_freqPairing_le_norm_mul_bracket_full`,
  `omegaDerivSpace`, `coeff_omegaDerivSpace`, `omegaDerivSqSpace`, `coeff_omegaDerivSqSpace`,
  `partialSpace`, `coeff_partialSpace`, `spatialLapSpace`, `coeff_spatialLapSpace`,
  `spatialLapSpace_eq_sum_partialSpace`, `spatialBiharmSpace`, `coeff_spatialBiharmSpace`,
  `mulAngleSpace`, `coeff_mulAngleSpace`
- `energyAngleFull`, `energyAngleFull_def`, `energyAngleFull_toBeamSpace`,
  `energyAngleFull_angleLift`, `energyAngleFull_decomp`, `coeff_energyAngleFull_zero_re_nonneg`
- `fullBeamTorusOp`, `fullBeamTorusOp_def`, `spatialMeanProj_fullBeamTorusOp`,
  `spatialZeroMeanProj_fullBeamTorusOp`, `spatialZeroMeanProj_fullBeamTorusOp_decomp`,
  `fullBeamTorusOp_toBeamSpace`, `fullBeamTorusOp_toBeamSpace_eq_zero_iff`,
  `coeff_fullBeamTorusOp_zero_zero`
- `planarMode`, `unitSpatialMode`, `twoModeAngle`, `diophantineFreqWitness_fst`

## Source correspondence

From `arXiv:2401.02628v3` (`main.tex`, Section 2):
- Lines 188–195: full-torus rescaled plate equation `fullBeamTorusOp`
  with instantaneous energy `energyAngleFull`.
- Lines 274–289: abstract operator formulation `fullBeamTorusOp`, its
  projections `spatialMeanProj_fullBeamTorusOp` and `spatialZeroMeanProj_fullBeamTorusOp`, and
  its restriction to the fiberwise zero-spatial-mean subspace `fullBeamTorusOp_toBeamSpace`.
-/

public section

namespace Papers.arxiv_2401_02628

open Dynamics
open scoped ENNReal NNReal

/-! ### Part 1 — Smoothness of positive-strip angle functions -/

section SmoothAngleEmbedding

private lemma angleBracket_rpow_le_exp_of_pos {ν : ℕ} {ρ' q : ℝ} (hρ' : 0 < ρ') :
    ∃ C : ℝ, 0 < C ∧ ∀ k : Fin ν → ℤ,
      angleBracket k ^ q ≤ C * Real.exp (ρ' * (intL1Norm k : ℝ)) := by
  let m : ℕ := Nat.ceil (max 0 q)
  have hq_le_m : q ≤ (m : ℝ) := (le_max_right 0 q).trans (Nat.le_ceil _)
  let C : ℝ := max 1 ((Nat.factorial m : ℝ) / ρ' ^ m)
  refine ⟨C, zero_lt_one.trans_le (le_max_left 1 _), fun k ↦ ?_⟩
  have hbr_pow : angleBracket k ^ q ≤ angleBracket k ^ m := by
    calc angleBracket k ^ q
        ≤ angleBracket k ^ (m : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_angleBracket k) hq_le_m
      _ = angleBracket k ^ m := Real.rpow_natCast _ m
  by_cases hk : k = 0
  · subst hk
    simp only [angleBracket_zero, one_pow, intL1Norm_zero, CharP.cast_eq_zero, mul_zero,
      Real.exp_zero, mul_one] at hbr_pow ⊢
    exact hbr_pow.trans (le_max_left 1 _)
  · have hk_l1 : 1 ≤ intL1Norm k := by
      by_contra hlt; push Not at hlt; apply hk; ext i
      have hi : (k i).natAbs ≤ intL1Norm k :=
        Finset.single_le_sum (fun j _ ↦ Nat.zero_le (k j).natAbs) (Finset.mem_univ i)
      simp only [Pi.zero_apply]; omega
    have hbr : angleBracket k = (intL1Norm k : ℝ) := max_eq_right (by exact_mod_cast hk_l1)
    set x : ℝ := ρ' * (intL1Norm k : ℝ)
    have hx : 0 ≤ x := mul_nonneg hρ'.le (Nat.cast_nonneg _)
    have hsum_le : x ^ m / (Nat.factorial m : ℝ) ≤ Real.exp x := by
      have hterm : x ^ m / (Nat.factorial m : ℝ) ≤
          ∑ i ∈ Finset.range (m + 1), x ^ i / (Nat.factorial i : ℝ) :=
        Finset.single_le_sum
          (fun i _ ↦ div_nonneg (pow_nonneg hx i) (Nat.cast_nonneg _))
          (Finset.mem_range.mpr (Nat.lt_succ_self m))
      exact hterm.trans (Real.sum_le_exp_of_nonneg hx (m + 1))
    have hρm_pos : 0 < ρ' ^ m := pow_pos hρ' m
    have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hmono : (intL1Norm k : ℝ) ^ m ≤ ((Nat.factorial m : ℝ) / ρ' ^ m) * Real.exp x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hρm_pos]
      have hx_pow : (intL1Norm k : ℝ) ^ m * ρ' ^ m = x ^ m := by dsimp only [x]; ring
      rw [hx_pow]
      exact ((div_le_iff₀ hfac_pos).mp hsum_le).trans_eq (mul_comm _ _)
    refine hbr_pow.trans ?_
    rw [hbr]
    exact hmono.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) (Real.exp_nonneg _))

private lemma weighted_space_mul_norm_le {m c : ℂ} {w₁ w₂ C : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hC : 0 ≤ C) (hm : ‖m‖ * w₂ ≤ C * w₁) :
    ‖(m * c) * (w₂ : ℂ)‖ ≤ ‖(C : ℂ) * (c * (w₁ : ℂ))‖ := by
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw₂, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hC, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hw₁]
  calc (‖m‖ * ‖c‖) * w₂ = ‖c‖ * (‖m‖ * w₂) := by ring
    _ ≤ ‖c‖ * (C * w₁) := mul_le_mul_of_nonneg_left hm (norm_nonneg c)
    _ = C * (‖c‖ * w₁) := by ring

/-- Every analytic angle function $u_0 \in H^{\rho', s}_\varphi$ with $\rho' > 0$ belongs to
$H^{0, r}_\varphi$ for every Sobolev order $r \in \mathbb{R}$. -/
noncomputable def angleSpaceOfPosStrip {ν : ℕ} {ρ' s : ℝ} (hρ' : 0 < ρ')
    (u₀ : BeamAngleSpace ν ρ' s) (r : ℝ) : BeamAngleSpace ν 0 r where
  coeff := u₀.coeff
  conj_symm := u₀.conj_symm
  mem_weighted_l2 := by
    obtain ⟨C, hC, hbound⟩ := angleBracket_rpow_le_exp_of_pos (ν := ν) (q := r - s) hρ'
    refine (u₀.mem_weighted_l2.const_smul C).mono' fun k ↦ ?_
    have hw : ‖(1 : ℂ)‖ * angleWeight 0 r k ≤ C * angleWeight ρ' s k := by
      rw [norm_one, one_mul, angleWeight_def, angleWeight_def, zero_mul, Real.exp_zero, one_mul]
      have hsplit : angleBracket k ^ r = angleBracket k ^ (r - s) * angleBracket k ^ s := by
        rw [← Real.rpow_add (angleBracket_pos k), sub_add_cancel]
      rw [hsplit]
      calc angleBracket k ^ (r - s) * angleBracket k ^ s
          ≤ (C * Real.exp (ρ' * (intL1Norm k : ℝ))) * angleBracket k ^ s :=
            mul_le_mul_of_nonneg_right (hbound k) (Real.rpow_nonneg (angleBracket_pos k).le _)
        _ = C * (Real.exp (ρ' * (intL1Norm k : ℝ)) * angleBracket k ^ s) := by ring
    simpa [Complex.real_smul] using weighted_space_mul_norm_le
      (angleWeight_pos _ _ _).le (angleWeight_pos _ _ _).le hC.le hw

@[simp, grind =]
lemma coeff_angleSpaceOfPosStrip {ν : ℕ} {ρ' s : ℝ} (hρ' : 0 < ρ')
    (u₀ : BeamAngleSpace ν ρ' s) (r : ℝ) (k : Fin ν → ℤ) :
    (angleSpaceOfPosStrip hρ' u₀ r).coeff k = u₀.coeff k := by rfl

end SmoothAngleEmbedding

/-! ### Part 2 — Full-torus spectral differential operators on `BeamSpace` -/

section FullTorusOperators

variable {ν d : ℕ} {ρ s : ℝ}

private lemma spaceWeight_add_right_full (ρ s t : ℝ) (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    spaceWeight ρ (s + t) p = spatiotemporalBracket p.1 p.2 ^ t * spaceWeight ρ s p := by
  rw [spaceWeight_def, spaceWeight_def, Real.rpow_add (spatiotemporalBracket_pos p.1 p.2)]; ring

/-- Bounded diagonal Fourier multiplier on `BeamSpace` ($H^{\rho,s} \to H^{\rho',s'}$). -/
noncomputable def fourierMultSpace {ρ' s' : ℝ} (m : (Fin ν → ℤ) × (Fin d → ℤ) → ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hm_conj : ∀ (k : Fin ν → ℤ) (j : Fin d → ℤ), m (-k, -j) = star (m (k, j)))
    (hm_bound : ∀ (k : Fin ν → ℤ) (j : Fin d → ℤ),
      ‖m (k, j)‖ * spaceWeight ρ' s' (k, j) ≤ C * spaceWeight ρ s (k, j)) :
    BeamSpace ν d ρ s →L[ℝ] BeamSpace ν d ρ' s' :=
  LinearMap.mkContinuous
    ({ toFun := fun u ↦
        { coeff := fun p ↦ m p * u.coeff p
          conj_symm := fun k j ↦ by rw [hm_conj k j, u.conj_symm k j, star_mul', mul_comm]
          mem_weighted_l2 := (u.mem_weighted_l2.const_smul C).mono' fun ⟨k, j⟩ ↦ by
            simpa [Complex.real_smul] using weighted_space_mul_norm_le
              (spaceWeight_pos _ _ _).le (spaceWeight_pos _ _ _).le hC (hm_bound k j) }
       map_add' := fun u v ↦ by ext p; exact mul_add (m p) (u.coeff p) (v.coeff p)
       map_smul' := fun r u ↦ by ext p; simp; ring } :
      BeamSpace ν d ρ s →ₗ[ℝ] BeamSpace ν d ρ' s')
    C fun u ↦ by
      let u_lp := BeamSpace.toLpHom u
      calc ‖BeamSpace.toLpHom ⟨fun p ↦ m p * u.coeff p, _, _⟩‖
          ≤ ‖C • u_lp‖ := lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun ⟨k, j⟩ ↦
            weighted_space_mul_norm_le
              (spaceWeight_pos _ _ _).le (spaceWeight_pos _ _ _).le hC (hm_bound k j)
        _ = C * ‖u‖ := by
            rw [lp.norm_const_smul (by norm_num : (2 : ℝ≥0∞) ≠ 0) u_lp, Real.norm_of_nonneg hC]; rfl

@[simp, grind =]
lemma coeff_fourierMultSpace {ρ' s' : ℝ} (m : (Fin ν → ℤ) × (Fin d → ℤ) → ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hm_conj : ∀ (k : Fin ν → ℤ) (j : Fin d → ℤ), m (-k, -j) = star (m (k, j)))
    (hm_bound : ∀ (k : Fin ν → ℤ) (j : Fin d → ℤ),
      ‖m (k, j)‖ * spaceWeight ρ' s' (k, j) ≤ C * spaceWeight ρ s (k, j))
    (u : BeamSpace ν d ρ s) (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (fourierMultSpace m C hC hm_conj hm_bound u).coeff p = m p * u.coeff p := by rfl

lemma abs_freqPairing_le_norm_mul_bracket_full (ω : EuclideanSpace ℝ (Fin ν))
    (k : Fin ν → ℤ) (j : Fin d → ℤ) :
    |freqPairing k ω.ofLp| ≤ ‖ω‖ * spatiotemporalBracket k j := by
  have hl1 : |freqPairing k ω.ofLp| ≤ ‖ω‖ * (intL1Norm k : ℝ) := by
    rw [freqPairing_def, cast_intL1Norm, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hi_sq : (ω.ofLp i) ^ 2 ≤ ‖ω‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq ω]
      exact Finset.single_le_sum (fun l _ ↦ sq_nonneg (ω.ofLp l)) (Finset.mem_univ i)
    rw [abs_mul, mul_comm ‖ω‖]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr (abs_le_of_sq_le_sq' hi_sq (norm_nonneg ω)))
      (abs_nonneg _)
  exact hl1.trans (mul_le_mul_of_nonneg_left (intL1Norm_le_spatiotemporalBracket k j)
    (norm_nonneg ω))

/-- Directional angle derivative $\omega \cdot \nabla_\varphi : H^{\rho,s+1} \to H^{\rho,s}$. -/
noncomputable def omegaDerivSpace (ω : EuclideanSpace ℝ (Fin ν)) :
    BeamSpace ν d ρ (s + 1) →L[ℝ] BeamSpace ν d ρ s :=
  fourierMultSpace (fun p ↦ Complex.I * (freqPairing p.1 ω.ofLp : ℂ)) ‖ω‖ (norm_nonneg ω)
    (fun _ _ ↦ by simp) fun k j ↦ by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        spaceWeight_add_right_full ρ s 1 (k, j), Real.rpow_one]
      exact (mul_le_mul_of_nonneg_right (abs_freqPairing_le_norm_mul_bracket_full ω k j)
        (spaceWeight_pos ρ s (k, j)).le).trans_eq (by dsimp only; ring)

@[simp, grind =]
lemma coeff_omegaDerivSpace (ω : EuclideanSpace ℝ (Fin ν))
    (u : BeamSpace ν d ρ (s + 1)) (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (omegaDerivSpace ω u).coeff p = Complex.I * (freqPairing p.1 ω.ofLp : ℂ) * u.coeff p := by
  rfl

/-- Second directional angle derivative
$(\omega \cdot \nabla_\varphi)^2 : H^{\rho,s+2} \to H^{\rho,s}$. -/
noncomputable def omegaDerivSqSpace (ω : EuclideanSpace ℝ (Fin ν)) :
    BeamSpace ν d ρ (s + 2) →L[ℝ] BeamSpace ν d ρ s :=
  ((omegaDerivSpace (s := s) ω).comp (omegaDerivSpace (s := s + 1) ω)).comp
    (inclusionSpace le_rfl (by linarith))

@[simp, grind =]
lemma coeff_omegaDerivSqSpace (ω : EuclideanSpace ℝ (Fin ν))
    (u : BeamSpace ν d ρ (s + 2)) (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (omegaDerivSqSpace ω u).coeff p = -((freqPairing p.1 ω.ofLp ^ 2 : ℝ) : ℂ) * u.coeff p := by
  simp only [omegaDerivSqSpace, ContinuousLinearMap.comp_apply, coeff_omegaDerivSpace,
    coeff_inclusionSpace, Complex.ofReal_pow]
  calc Complex.I * (freqPairing p.1 ω.ofLp : ℂ) *
          (Complex.I * (freqPairing p.1 ω.ofLp : ℂ) * u.coeff p)
      = (Complex.I * Complex.I) * (freqPairing p.1 ω.ofLp : ℂ) ^ 2 * u.coeff p := by ring
    _ = -((freqPairing p.1 ω.ofLp : ℂ) ^ 2) * u.coeff p := by simp

/-- Spatial partial derivative $\partial_{x_i} : H^{\rho,s+1} \to H^{\rho,s}$. -/
noncomputable def partialSpace (i : Fin d) :
    BeamSpace ν d ρ (s + 1) →L[ℝ] BeamSpace ν d ρ s :=
  fourierMultSpace (fun p ↦ Complex.I * (p.2 i : ℂ)) 1 zero_le_one
    (fun _ _ ↦ by simp) fun k j ↦ by
      rw [one_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast,
        spaceWeight_add_right_full ρ s 1 (k, j), Real.rpow_one]
      have hcoord : |(j i : ℝ)| ≤ spatiotemporalBracket k j :=
        (abs_coord_le_spatialFreqNorm j i).trans (spatialFreqNorm_le_spatiotemporalBracket k j)
      exact mul_le_mul_of_nonneg_right hcoord (spaceWeight_pos ρ s (k, j)).le

@[simp, grind =]
lemma coeff_partialSpace (i : Fin d) (u : BeamSpace ν d ρ (s + 1))
    (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (partialSpace i u).coeff p = Complex.I * (p.2 i : ℂ) * u.coeff p := by rfl

/-- Spatial Laplacian $\Delta : H^{\rho,s+2} \to H^{\rho,s}$. -/
noncomputable def spatialLapSpace :
    BeamSpace ν d ρ (s + 2) →L[ℝ] BeamSpace ν d ρ s :=
  fourierMultSpace (fun p ↦ -((spatialFreqSq p.2 : ℝ) : ℂ)) 1 zero_le_one
    (fun _ _ ↦ by simp) fun k j ↦ by
      rw [one_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (spatialFreqSq_nonneg j),
        spaceWeight_add_right_full ρ s 2 (k, j), Real.rpow_two, ← sq_spatialFreqNorm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (spatialFreqNorm_nonneg j)
        (spatialFreqNorm_le_spatiotemporalBracket k j) 2) (spaceWeight_pos ρ s (k, j)).le

@[simp, grind =]
lemma coeff_spatialLapSpace (u : BeamSpace ν d ρ (s + 2)) (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (spatialLapSpace u).coeff p = -((spatialFreqSq p.2 : ℝ) : ℂ) * u.coeff p := by rfl

private lemma coeff_finset_sum_beamSpace {ι : Type*} (s_fin : Finset ι)
    (f : ι → BeamSpace ν d ρ s) (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (∑ i ∈ s_fin, f i).coeff p = ∑ i ∈ s_fin, (f i).coeff p := by
  classical
  induction s_fin using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, BeamSpace.coeff_add, ih]

/-- Identity $\Delta u = \sum_{i=1}^d \partial_{x_i}^2 u$ on `BeamSpace`. -/
lemma spatialLapSpace_eq_sum_partialSpace (u : BeamSpace ν d ρ (s + 2)) :
    spatialLapSpace u =
      ∑ i : Fin d, partialSpace (s := s) i (partialSpace (s := s + 1) i
        (inclusionSpace le_rfl (by linarith) u)) := by
  ext ⟨k, j⟩
  rw [coeff_finset_sum_beamSpace]
  simp only [coeff_spatialLapSpace, coeff_partialSpace, coeff_inclusionSpace, spatialFreqSq_def,
    Complex.ofReal_sum, Complex.ofReal_pow]
  rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc -((j i : ℂ) ^ 2 * u.coeff (k, j))
      = (Complex.I * Complex.I) * (j i : ℂ) * (j i : ℂ) * u.coeff (k, j) := by
          rw [Complex.I_mul_I]; ring
    _ = Complex.I * (j i : ℂ) * (Complex.I * (j i : ℂ) * u.coeff (k, j)) := by ring

/-- Spatial biharmonic operator $\Delta^2 : H^{\rho,s+4} \to H^{\rho,s}$. -/
noncomputable def spatialBiharmSpace :
    BeamSpace ν d ρ (s + 4) →L[ℝ] BeamSpace ν d ρ s :=
  ((spatialLapSpace (s := s)).comp (spatialLapSpace (s := s + 2))).comp
    (inclusionSpace le_rfl (by linarith))

@[simp, grind =]
lemma coeff_spatialBiharmSpace (u : BeamSpace ν d ρ (s + 4)) (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (spatialBiharmSpace u).coeff p = ((spatialFreqSq p.2 ^ 2 : ℝ) : ℂ) * u.coeff p := by
  simp only [spatialBiharmSpace, ContinuousLinearMap.comp_apply, coeff_spatialLapSpace,
    coeff_inclusionSpace, Complex.ofReal_pow]; ring

/-- Product of an angle-dependent coefficient $b(\varphi) \in H^{\rho,s}_\varphi$ with a full
space-time function $w(\varphi, x) \in H^{\rho,s}$, defined via the orthogonal splitting
$H^{\rho,s} = H^{\rho,s}_\varphi \oplus H^{\rho,s}_0$. -/
noncomputable def mulAngleSpace (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (b : BeamAngleSpace ν ρ s) (w : BeamSpace ν d ρ s) : BeamSpace ν d ρ s :=
  angleLift (mulAngle hρ hs b (spatialMeanProj w)) +
    (smulAngleZeroMean hρ hs b (spatialZeroMeanProj w)).toBeamSpace

lemma coeff_mulAngleSpace (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (b : BeamAngleSpace ν ρ s) (w : BeamSpace ν d ρ s)
    (k : Fin ν → ℤ) (j : Fin d → ℤ) :
    (mulAngleSpace hρ hs b w).coeff (k, j) =
      ∑' l : Fin ν → ℤ, b.coeff l * w.coeff (k - l, j) := by
  rw [mulAngleSpace, BeamSpace.coeff_add]
  by_cases hj : j = 0
  · subst hj
    change (angleLift (mulAngle hρ hs b (spatialMeanProj w))).coeff (k, 0) +
        (smulAngleZeroMean hρ hs b (spatialZeroMeanProj w)).coeff (k, 0) = _
    rw [coeff_angleLift_zero,
      (smulAngleZeroMean hρ hs b (spatialZeroMeanProj w)).zero_spatial_mean k, add_zero,
      coeff_mulAngle]
    simp_rw [coeff_spatialMeanProj]
    have heq : (fun l : Fin ν → ℤ ↦ b.coeff (k - l) * w.coeff (l, 0)) =
        (fun l : Fin ν → ℤ ↦ b.coeff l * w.coeff (k - l, 0)) ∘ (fun l ↦ k - l) := by
      ext l; simp [sub_sub_cancel]
    rw [heq]
    exact (Equiv.subLeft k).tsum_eq (fun l : Fin ν → ℤ ↦ b.coeff l * w.coeff (k - l, 0))
  · change (angleLift (mulAngle hρ hs b (spatialMeanProj w))).coeff (k, j) +
        (smulAngleZeroMean hρ hs b (spatialZeroMeanProj w)).coeff (k, j) = _
    rw [coeff_angleLift_of_ne_zero _ _ hj, zero_add, coeff_smulAngleZeroMean]
    simp_rw [coeff_spatialZeroMeanProj_of_ne_zero _ _ hj]
    have heq : (fun l : Fin ν → ℤ ↦ b.coeff (k - l) * w.coeff (l, j)) =
        (fun l : Fin ν → ℤ ↦ b.coeff l * w.coeff (k - l, j)) ∘ (fun l ↦ k - l) := by
      ext l; simp [sub_sub_cancel]
    rw [heq]
    exact (Equiv.subLeft k).tsum_eq (fun l : Fin ν → ℤ ↦ b.coeff l * w.coeff (k - l, j))

end FullTorusOperators

/-! ### Part 3 — Full-torus energy, orthogonal decomposition, and plate PDE operator -/

section FullTorusPDE

variable {ν d : ℕ} {ρ s : ℝ}

private lemma spatialMeanProj_inclusionSpace {ρ' s' : ℝ} (hρ_le : ρ' ≤ ρ) (hs_le : s' ≤ s)
    (u : BeamSpace ν d ρ s) :
    spatialMeanProj (inclusionSpace hρ_le hs_le u) =
      inclusionAngle hρ_le hs_le (spatialMeanProj u) :=
  rfl

private lemma spatialZeroMeanProj_inclusionSpace {ρ' s' : ℝ} (hρ_le : ρ' ≤ ρ) (hs_le : s' ≤ s)
    (u : BeamSpace ν d ρ s) :
    spatialZeroMeanProj (inclusionSpace hρ_le hs_le u) =
      inclusionZeroMean hρ_le hs_le (spatialZeroMeanProj u) :=
  rfl

private lemma inclusionSpace_angleLift {ρ' s' : ℝ} (hρ_le : ρ' ≤ ρ) (hs_le : s' ≤ s)
    (u₀ : BeamAngleSpace ν ρ s) :
    inclusionSpace hρ_le hs_le (angleLift (d := d) u₀) =
      angleLift (inclusionAngle hρ_le hs_le u₀) := by
  ext ⟨k, j⟩
  by_cases hj : j = 0 <;> simp [hj, coeff_angleLift_of_ne_zero]

private lemma inclusionSpace_toBeamSpace {ρ' s' : ℝ} (hρ_le : ρ' ≤ ρ) (hs_le : s' ≤ s)
    (v : BeamZeroMeanSpace ν d ρ s) :
    inclusionSpace hρ_le hs_le v.toBeamSpace = (inclusionZeroMean hρ_le hs_le v).toBeamSpace :=
  rfl

private lemma omegaDerivSpace_angleLift (ω : EuclideanSpace ℝ (Fin ν))
    (u₀ : BeamAngleSpace ν ρ (s + 1)) :
    omegaDerivSpace ω (angleLift (d := d) u₀) = angleLift (omegaDerivAngle ω u₀) := by
  ext ⟨k, j⟩
  by_cases hj : j = 0 <;> simp [hj, coeff_angleLift_of_ne_zero]

private lemma omegaDerivSpace_toBeamSpace (ω : EuclideanSpace ℝ (Fin ν))
    (v : BeamZeroMeanSpace ν d ρ (s + 1)) :
    omegaDerivSpace ω v.toBeamSpace = (omegaDerivZeroMean ω v).toBeamSpace := rfl

private lemma spatialLapSpace_angleLift (u₀ : BeamAngleSpace ν ρ (s + 2)) :
    spatialLapSpace (angleLift (d := d) u₀) = 0 := by
  ext ⟨k, j⟩
  by_cases hj : j = 0 <;> simp [hj, coeff_angleLift_of_ne_zero]

private lemma spatialLapSpace_toBeamSpace (v : BeamZeroMeanSpace ν d ρ (s + 2)) :
    spatialLapSpace v.toBeamSpace = (spatialLapZeroMean v).toBeamSpace := rfl

private lemma spatialInnerAngleFull_angleLift (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (a₀ b₀ : BeamAngleSpace ν ρ s) :
    spatialInnerAngleFull hρ hs (angleLift (d := d) a₀) (angleLift (d := d) b₀) =
      ((2 * Real.pi) ^ d : ℝ) • mulAngle hρ hs a₀ b₀ := by
  ext k
  rw [coeff_spatialInnerAngleFull, BeamAngleSpace.coeff_smul, coeff_mulAngle]
  have hinj : Function.Injective (fun l : Fin ν → ℤ ↦ (l, (0 : Fin d → ℤ))) :=
    fun _ _ h ↦ (Prod.mk.inj h).1
  have hsum : (∑' p : (Fin ν → ℤ) × (Fin d → ℤ),
      (angleLift (d := d) a₀).coeff (k - p.1, p.2) *
        (angleLift (d := d) b₀).coeff (p.1, -p.2)) =
      ∑' l : Fin ν → ℤ, a₀.coeff (k - l) * b₀.coeff l := by
    rw [← hinj.tsum_eq]
    · refine tsum_congr fun l ↦ ?_; simp
    · rintro ⟨l, j⟩ hmem
      simp only [Function.mem_support, ne_eq] at hmem
      refine Set.mem_range.mpr ⟨l, ?_⟩
      have hj : j = 0 := by
        by_contra hj_ne
        exact hmem (by simp [coeff_angleLift_of_ne_zero _ _ hj_ne])
      exact Prod.ext rfl hj.symm
  rw [hsum]; push_cast; rfl

private lemma spatialInnerAngleFull_angleLift_toBeamSpace (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (a₀ : BeamAngleSpace ν ρ s) (w : BeamZeroMeanSpace ν d ρ s) :
    spatialInnerAngleFull hρ hs (angleLift (d := d) a₀) w.toBeamSpace = 0 := by
  ext k
  rw [coeff_spatialInnerAngleFull, BeamAngleSpace.coeff_zero]
  have hzero : ∀ p : (Fin ν → ℤ) × (Fin d → ℤ),
      (angleLift (d := d) a₀).coeff (k - p.1, p.2) * w.coeff (p.1, -p.2) = 0 := by
    rintro ⟨l, j⟩
    by_cases hj : j = 0
    · subst hj; simp
    · simp [coeff_angleLift_of_ne_zero _ _ hj]
  have hsum0 : (∑' p : (Fin ν → ℤ) × (Fin d → ℤ),
      (angleLift (d := d) a₀).coeff (k - p.1, p.2) * w.toBeamSpace.coeff (p.1, -p.2)) = 0 := by
    simp only [BeamZeroMeanSpace.coeff_toBeamSpace]
    rw [tsum_congr hzero, tsum_zero]
  rw [hsum0, mul_zero]

private lemma spatialInnerAngleFull_toBeamSpace_angleLift (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (v : BeamZeroMeanSpace ν d ρ s) (b₀ : BeamAngleSpace ν ρ s) :
    spatialInnerAngleFull hρ hs v.toBeamSpace (angleLift (d := d) b₀) = 0 := by
  rw [spatialInnerAngleFull_symm, spatialInnerAngleFull_angleLift_toBeamSpace]

private lemma spatialMeanProj_mulAngleSpace (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (b : BeamAngleSpace ν ρ s) (w : BeamSpace ν d ρ s) :
    spatialMeanProj (mulAngleSpace hρ hs b w) = mulAngle hρ hs b (spatialMeanProj w) := by
  rw [mulAngleSpace, map_add, spatialMeanProj_angleLift, spatialMeanProj_toBeamSpace, add_zero]

private lemma spatialZeroMeanProj_mulAngleSpace (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (b : BeamAngleSpace ν ρ s) (w : BeamSpace ν d ρ s) :
    spatialZeroMeanProj (mulAngleSpace hρ hs b w) =
      smulAngleZeroMean hρ hs b (spatialZeroMeanProj w) := by
  rw [mulAngleSpace, map_add, spatialZeroMeanProj_toBeamSpace]
  have h0 : spatialZeroMeanProj (angleLift (d := d) (mulAngle hρ hs b (spatialMeanProj w))) =
      0 := by
    ext ⟨k, j⟩
    by_cases hj : j = 0 <;> simp [hj, coeff_spatialZeroMeanProj, coeff_angleLift_of_ne_zero]
  rw [h0, zero_add]

/-- Full-torus instantaneous plate energy
$b_{\mathrm{full}}(\varphi) = \lambda \int_{\mathbb{T}^d} |\Delta u|^2\,\mathrm{d}x +
\int_{\mathbb{T}^d} |(\omega \cdot \nabla_\varphi) u|^2\,\mathrm{d}x \in H^{\rho,s}_\varphi$
(`main.tex`, `\eqref{kirchhoff1}`, lines 191–192). -/
noncomputable def energyAngleFull {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (lam : ℝ) (ω : EuclideanSpace ℝ (Fin ν)) (u : BeamSpace ν d ρ (s + 2)) :
    BeamAngleSpace ν ρ s :=
  lam • spatialInnerAngleFull hρ hs (spatialLapSpace u) (spatialLapSpace u) +
    spatialInnerAngleFull hρ hs
      (omegaDerivSpace ω (inclusionSpace le_rfl (by linarith) u))
      (omegaDerivSpace ω (inclusionSpace le_rfl (by linarith) u))

/-- Definitional formula for `energyAngleFull`. -/
lemma energyAngleFull_def {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (lam : ℝ) (ω : EuclideanSpace ℝ (Fin ν)) (u : BeamSpace ν d ρ (s + 2)) :
    energyAngleFull hρ hs lam ω u =
      lam • spatialInnerAngleFull hρ hs (spatialLapSpace u) (spatialLapSpace u) +
        spatialInnerAngleFull hρ hs
          (omegaDerivSpace ω (inclusionSpace le_rfl (by linarith) u))
          (omegaDerivSpace ω (inclusionSpace le_rfl (by linarith) u)) := by rfl

/-- On zero-spatial-mean functions $v \in \widetilde{H}^{\rho, s+2}_0$, `energyAngleFull`
coincides with `energyAngle`. -/
theorem energyAngleFull_toBeamSpace (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (lam : ℝ) (ω : EuclideanSpace ℝ (Fin ν)) (v : BeamZeroMeanSpace ν d ρ (s + 2)) :
    energyAngleFull hρ hs lam ω v.toBeamSpace = energyAngle hρ hs lam ω v := by
  rw [energyAngleFull_def, energyAngle_def, energyInnerAngle_def, spatialInnerAngle_def,
    spatialInnerAngle_def, spatialLapSpace_toBeamSpace, inclusionSpace_toBeamSpace,
    omegaDerivSpace_toBeamSpace]

/-- On angle-only functions $\mathrm{angleLift}\,u_0$ ($u_0 \in H^{\rho, s+2}_\varphi$), the
spatial Laplacian vanishes and `energyAngleFull` reduces to
$(2\pi)^d \bigl((\omega \cdot \nabla_\varphi) u_0\bigr)^2$. -/
theorem energyAngleFull_angleLift (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (lam : ℝ) (ω : EuclideanSpace ℝ (Fin ν)) (u₀ : BeamAngleSpace ν ρ (s + 2)) :
    energyAngleFull hρ hs lam ω (angleLift (d := d) u₀) =
      ((2 * Real.pi) ^ d : ℝ) • mulAngle hρ hs
        (omegaDerivAngle ω (inclusionAngle le_rfl (by linarith) u₀))
        (omegaDerivAngle ω (inclusionAngle le_rfl (by linarith) u₀)) := by
  rw [energyAngleFull_def, spatialLapSpace_angleLift, spatialInnerAngleFull_zero_left, smul_zero,
    zero_add, inclusionSpace_angleLift, omegaDerivSpace_angleLift, spatialInnerAngleFull_angleLift]

/-- Exact $\Pi_0 \oplus \Pi_0^\perp$ orthogonality decomposition of `energyAngleFull`: since
spatial modes $j = 0$ and $j \ne 0$ are orthogonal in `spatialInnerAngleFull`,
$b_{\mathrm{full}}(u) = b(\Pi_0^\perp u) +
(2\pi)^d \bigl((\omega \cdot \nabla_\varphi)\Pi_0 u\bigr)^2$. -/
theorem energyAngleFull_decomp (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (lam : ℝ) (ω : EuclideanSpace ℝ (Fin ν)) (u : BeamSpace ν d ρ (s + 2)) :
    energyAngleFull hρ hs lam ω u =
      energyAngle hρ hs lam ω (spatialZeroMeanProj u) +
        ((2 * Real.pi) ^ d : ℝ) • mulAngle hρ hs
          (omegaDerivAngle ω (inclusionAngle le_rfl (by linarith) (spatialMeanProj u)))
          (omegaDerivAngle ω (inclusionAngle le_rfl (by linarith) (spatialMeanProj u))) := by
  conv_lhs => rw [← angleLift_spatialMeanProj_add_spatialZeroMeanProj u]
  rw [energyAngleFull_def, map_add, spatialLapSpace_angleLift, zero_add,
    spatialLapSpace_toBeamSpace, map_add, map_add, inclusionSpace_angleLift,
    inclusionSpace_toBeamSpace, omegaDerivSpace_angleLift, omegaDerivSpace_toBeamSpace,
    spatialInnerAngleFull_add_left, spatialInnerAngleFull_add_right,
    spatialInnerAngleFull_add_right, spatialInnerAngleFull_angleLift,
    spatialInnerAngleFull_angleLift_toBeamSpace, spatialInnerAngleFull_toBeamSpace_angleLift,
    add_zero, zero_add, ← spatialInnerAngle_def, ← spatialInnerAngle_def,
    add_left_comm, add_comm, ← energyInnerAngle_def, ← energyAngle_def]

/-- Nonnegativity of the zeroth angle Fourier mode of `energyAngleFull` when $\lambda \ge 0$. -/
theorem coeff_energyAngleFull_zero_re_nonneg (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    {lam : ℝ} (hlam : 0 ≤ lam) (ω : EuclideanSpace ℝ (Fin ν))
    (u : BeamSpace ν d ρ (s + 2)) :
    0 ≤ ((energyAngleFull hρ hs lam ω u).coeff 0).re := by
  rw [energyAngleFull_def, BeamAngleSpace.coeff_add, BeamAngleSpace.coeff_smul,
    Complex.add_re, Complex.re_ofReal_mul]
  exact add_nonneg (mul_nonneg hlam (coeff_spatialInnerAngleFull_zero_re_nonneg hρ hs _))
    (coeff_spatialInnerAngleFull_zero_re_nonneg hρ hs _)

/-- Full-torus rescaled nonlinear plate PDE residual (`\eqref{kirchhoff1}` / `\eqref{E:Func}`,
`main.tex` lines 188–289):
$(\omega \cdot \nabla_\varphi)^2 u + \lambda \Delta^2 u - \mu \Delta u +
\varepsilon (\omega \cdot \nabla_\varphi) u +
\varepsilon^{2p} \alpha b_{\mathrm{full}}(u) (\omega \cdot \nabla_\varphi) u -
\varepsilon^{2 - p} g \in H^{\rho, s}$. -/
noncomputable def fullBeamTorusOp {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (lam mu α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (g : BeamSpace ν d ρ s) (u : BeamSpace ν d ρ (s + 4)) : BeamSpace ν d ρ s :=
  omegaDerivSqSpace ω (inclusionSpace le_rfl (by linarith) u) +
    lam • spatialBiharmSpace u -
    mu • spatialLapSpace (inclusionSpace le_rfl (by linarith) u) +
    ε • omegaDerivSpace ω (inclusionSpace le_rfl (by linarith) u) +
    (ε ^ (2 * p) * α) • mulAngleSpace hρ hs
      (energyAngleFull hρ hs lam ω (inclusionSpace le_rfl (by linarith) u))
      (omegaDerivSpace ω (inclusionSpace le_rfl (by linarith) u)) -
    (ε ^ (2 - p)) • g

/-- Definitional formula for `fullBeamTorusOp`. -/
lemma fullBeamTorusOp_def (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (lam mu α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (g : BeamSpace ν d ρ s) (u : BeamSpace ν d ρ (s + 4)) :
    fullBeamTorusOp hρ hs lam mu α p ε ω g u =
      omegaDerivSqSpace ω (inclusionSpace le_rfl (by linarith) u) +
        lam • spatialBiharmSpace u -
        mu • spatialLapSpace (inclusionSpace le_rfl (by linarith) u) +
        ε • omegaDerivSpace ω (inclusionSpace le_rfl (by linarith) u) +
        (ε ^ (2 * p) * α) • mulAngleSpace hρ hs
          (energyAngleFull hρ hs lam ω (inclusionSpace le_rfl (by linarith) u))
          (omegaDerivSpace ω (inclusionSpace le_rfl (by linarith) u)) -
        (ε ^ (2 - p)) • g := by rfl

/-- Exact spatial-mean projection $\Pi_0(\mathcal{F}_{\mathrm{full}}(u))$ on
`BeamAngleSpace ν ρ s`. -/
theorem spatialMeanProj_fullBeamTorusOp (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (lam mu α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (g : BeamSpace ν d ρ s) (u : BeamSpace ν d ρ (s + 4)) :
    spatialMeanProj (fullBeamTorusOp hρ hs lam mu α p ε ω g u) =
      omegaDerivAngle ω (omegaDerivAngle (s := s + 1) ω
        (inclusionAngle le_rfl (by linarith) (spatialMeanProj u))) +
        ε • omegaDerivAngle ω (inclusionAngle le_rfl (by linarith) (spatialMeanProj u)) +
        (ε ^ (2 * p) * α) • mulAngle hρ hs
          (energyAngleFull hρ hs lam ω (inclusionSpace le_rfl (by linarith) u))
          (omegaDerivAngle ω (inclusionAngle le_rfl (by linarith) (spatialMeanProj u))) -
        (ε ^ (2 - p)) • spatialMeanProj g := by
  have hω2 : spatialMeanProj (omegaDerivSqSpace ω (inclusionSpace le_rfl (by linarith) u)) =
      omegaDerivAngle ω (omegaDerivAngle (s := s + 1) ω
        (inclusionAngle le_rfl (by linarith) (spatialMeanProj u))) := by
    ext k; simp only [coeff_spatialMeanProj, coeff_omegaDerivSqSpace, coeff_inclusionSpace,
      coeff_omegaDerivAngle, coeff_inclusionAngle, Complex.ofReal_pow]
    rw [show Complex.I * (freqPairing k ω.ofLp : ℂ) *
        (Complex.I * (freqPairing k ω.ofLp : ℂ) * u.coeff (k, 0)) =
        (Complex.I * Complex.I) * (freqPairing k ω.ofLp : ℂ) ^ 2 * u.coeff (k, 0) by ring,
      Complex.I_mul_I]
    ring
  have hbih : spatialMeanProj (spatialBiharmSpace u) = 0 := by ext k; simp
  have hlap : spatialMeanProj (spatialLapSpace (inclusionSpace le_rfl (by linarith) u)) = 0 := by
    ext k; simp
  have hω1 : spatialMeanProj (omegaDerivSpace ω (inclusionSpace le_rfl (by linarith) u)) =
      omegaDerivAngle ω (inclusionAngle le_rfl (by linarith) (spatialMeanProj u)) := by
    ext k; simp [coeff_omegaDerivAngle, coeff_inclusionAngle]
  rw [fullBeamTorusOp_def, map_sub, map_add, map_add, map_sub, map_add,
    map_smul, map_smul, map_smul, map_smul, map_smul,
    hω2, hbih, hlap, smul_zero, smul_zero, add_zero, sub_zero,
    spatialMeanProj_mulAngleSpace, hω1]

/-- Decomposed spatial-mean projection $\Pi_0(\mathcal{F}_{\mathrm{full}}(u))$ exhibiting the
split $b_{\mathrm{full}}(u) = b(\Pi_0^\perp u) +
(2\pi)^d ((\omega \cdot \nabla_\varphi) \Pi_0 u)^2$. -/
theorem spatialMeanProj_fullBeamTorusOp_decomp (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (lam mu α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (g : BeamSpace ν d ρ s) (u : BeamSpace ν d ρ (s + 4)) :
    spatialMeanProj (fullBeamTorusOp hρ hs lam mu α p ε ω g u) =
      omegaDerivAngle ω (omegaDerivAngle (s := s + 1) ω
        (inclusionAngle le_rfl (by linarith) (spatialMeanProj u))) +
        ε • omegaDerivAngle ω (inclusionAngle le_rfl (by linarith) (spatialMeanProj u)) +
        (ε ^ (2 * p) * α) • mulAngle hρ hs
          (energyAngle hρ hs lam ω
            (inclusionZeroMean le_rfl (by linarith) (spatialZeroMeanProj u)) +
            ((2 * Real.pi) ^ d : ℝ) • mulAngle hρ hs
              (omegaDerivAngle ω (inclusionAngle le_rfl (by linarith) (spatialMeanProj u)))
              (omegaDerivAngle ω (inclusionAngle le_rfl (by linarith) (spatialMeanProj u))))
          (omegaDerivAngle ω (inclusionAngle le_rfl (by linarith) (spatialMeanProj u))) -
        (ε ^ (2 - p)) • spatialMeanProj g := by
  rw [spatialMeanProj_fullBeamTorusOp, energyAngleFull_decomp, spatialZeroMeanProj_inclusionSpace,
    spatialMeanProj_inclusionSpace]
  have hincl : inclusionAngle (ρ' := ρ) (s' := s + 1) le_rfl (by linarith)
      (inclusionAngle (ρ' := ρ) (s' := s + 2) le_rfl (by linarith) (spatialMeanProj u)) =
      inclusionAngle le_rfl (by linarith) (spatialMeanProj u) := rfl
  rw [hincl]

/-- Exact fiberwise zero-spatial-mean projection $\Pi_0^\perp(\mathcal{F}_{\mathrm{full}}(u))$
on `BeamZeroMeanSpace ν d ρ s`. -/
theorem spatialZeroMeanProj_fullBeamTorusOp (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (lam mu α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (g : BeamSpace ν d ρ s) (u : BeamSpace ν d ρ (s + 4)) :
    spatialZeroMeanProj (fullBeamTorusOp hρ hs lam mu α p ε ω g u) =
      constBeamOp lam mu ε ω (spatialZeroMeanProj u) +
        (ε ^ (2 * p) * α) • smulAngleZeroMean hρ hs
          (energyAngleFull hρ hs lam ω (inclusionSpace le_rfl (by linarith) u))
          (omegaDerivZeroMean ω
            (inclusionZeroMean le_rfl (by linarith) (spatialZeroMeanProj u))) -
        (ε ^ (2 - p)) • spatialZeroMeanProj g := by
  have hω2 : spatialZeroMeanProj (omegaDerivSqSpace ω (inclusionSpace le_rfl (by linarith) u)) =
      omegaDerivSqZeroMean ω (inclusionZeroMean le_rfl (by linarith) (spatialZeroMeanProj u)) := by
    ext ⟨k, j⟩
    by_cases hj : j = 0 <;> simp [hj, coeff_spatialZeroMeanProj]
  have hbih : spatialZeroMeanProj (spatialBiharmSpace u) =
      spatialBiharmZeroMean (spatialZeroMeanProj u) := by
    ext ⟨k, j⟩
    by_cases hj : j = 0 <;> simp [hj, coeff_spatialZeroMeanProj]
  have hlap : spatialZeroMeanProj (spatialLapSpace (inclusionSpace le_rfl (by linarith) u)) =
      spatialLapZeroMean (inclusionZeroMean le_rfl (by linarith) (spatialZeroMeanProj u)) := by
    ext ⟨k, j⟩
    by_cases hj : j = 0 <;> simp [hj, coeff_spatialZeroMeanProj]
  have hω1 : spatialZeroMeanProj (omegaDerivSpace ω (inclusionSpace le_rfl (by linarith) u)) =
      omegaDerivZeroMean ω (inclusionZeroMean le_rfl (by linarith) (spatialZeroMeanProj u)) := by
    ext ⟨k, j⟩
    by_cases hj : j = 0 <;> simp [hj, coeff_spatialZeroMeanProj]
  rw [fullBeamTorusOp_def, map_sub, map_add, map_add, map_sub, map_add,
    map_smul, map_smul, map_smul, map_smul, map_smul,
    hω2, hbih, hlap, spatialZeroMeanProj_mulAngleSpace, hω1,
    constBeamOp_def lam mu ε ω (3 / 4), diagBeamOp_eq_sum]
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    mul_zero, zero_smul, add_zero]

/-- Decomposed fiberwise zero-spatial-mean projection
$\Pi_0^\perp(\mathcal{F}_{\mathrm{full}}(u)) =
\mathcal{F}(\varepsilon, \omega, \Pi_0^\perp u) +
\varepsilon^{2p} \alpha (2\pi)^d ((\omega \cdot \nabla_\varphi) \Pi_0 u)^2
(\omega \cdot \nabla_\varphi) \Pi_0^\perp u$. -/
theorem spatialZeroMeanProj_fullBeamTorusOp_decomp (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (lam mu α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (g : BeamSpace ν d ρ s) (u : BeamSpace ν d ρ (s + 4)) :
    spatialZeroMeanProj (fullBeamTorusOp hρ hs lam mu α p ε ω g u) =
      beamNonlinearOp hρ hs lam mu α p ε ω (spatialZeroMeanProj g) (spatialZeroMeanProj u) +
        (ε ^ (2 * p) * α * (2 * Real.pi) ^ d) • smulAngleZeroMean hρ hs
          (mulAngle hρ hs
            (omegaDerivAngle ω (inclusionAngle le_rfl (by linarith) (spatialMeanProj u)))
            (omegaDerivAngle ω (inclusionAngle le_rfl (by linarith) (spatialMeanProj u))))
          (omegaDerivZeroMean ω
            (inclusionZeroMean le_rfl (by linarith) (spatialZeroMeanProj u))) := by
  rw [spatialZeroMeanProj_fullBeamTorusOp, energyAngleFull_decomp,
    spatialZeroMeanProj_inclusionSpace, spatialMeanProj_inclusionSpace,
    smulAngleZeroMean_add_left, smulAngleZeroMean_smul_left,
    smul_add, smul_smul, beamNonlinearOp_def, beamNonlin_def]
  have hincl_u0 : inclusionAngle (ρ' := ρ) (s' := s + 1) le_rfl (by linarith)
      (inclusionAngle (ρ' := ρ) (s' := s + 2) le_rfl (by linarith) (spatialMeanProj u)) =
      inclusionAngle le_rfl (by linarith) (spatialMeanProj u) := rfl
  rw [hincl_u0]
  abel

/-- On fiberwise zero-spatial-mean forcing and displacement $g, v \in \widetilde{H}^{\rho, s}_0$,
`fullBeamTorusOp` restricts identically to `beamNonlinearOp`. -/
theorem fullBeamTorusOp_toBeamSpace (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (lam mu α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (g : BeamZeroMeanSpace ν d ρ s) (v : BeamZeroMeanSpace ν d ρ (s + 4)) :
    fullBeamTorusOp hρ hs lam mu α p ε ω g.toBeamSpace v.toBeamSpace =
      (beamNonlinearOp hρ hs lam mu α p ε ω g v).toBeamSpace := by
  rw [← angleLift_spatialMeanProj_add_spatialZeroMeanProj
    (fullBeamTorusOp hρ hs lam mu α p ε ω g.toBeamSpace v.toBeamSpace)]
  have hmean : spatialMeanProj
      (fullBeamTorusOp hρ hs lam mu α p ε ω g.toBeamSpace v.toBeamSpace) = 0 := by
    rw [spatialMeanProj_fullBeamTorusOp, spatialMeanProj_toBeamSpace, spatialMeanProj_toBeamSpace]
    have h0_1 : inclusionAngle (ρ' := ρ) (s' := s + 1) le_rfl (by linarith)
        (0 : BeamAngleSpace ν ρ (s + 4)) = 0 := by ext k; rfl
    have h0_2 : inclusionAngle (ρ' := ρ) (s' := (s + 1) + 1) le_rfl (by linarith)
        (0 : BeamAngleSpace ν ρ (s + 4)) = 0 := by ext k; rfl
    have hmul0 : ∀ a : BeamAngleSpace ν ρ s, mulAngle hρ hs a 0 = 0 := fun a ↦ by
      ext k; simp [coeff_mulAngle]
    rw [h0_1, h0_2, map_zero, map_zero, hmul0, smul_zero, smul_zero, smul_zero,
      add_zero, add_zero, sub_zero]
  have hzm : spatialZeroMeanProj
      (fullBeamTorusOp hρ hs lam mu α p ε ω g.toBeamSpace v.toBeamSpace) =
      beamNonlinearOp hρ hs lam mu α p ε ω g v := by
    rw [spatialZeroMeanProj_fullBeamTorusOp_decomp, spatialZeroMeanProj_toBeamSpace,
      spatialZeroMeanProj_toBeamSpace, spatialMeanProj_toBeamSpace]
    have h0_1 : inclusionAngle (ρ' := ρ) (s' := s + 1) le_rfl (by linarith)
        (0 : BeamAngleSpace ν ρ (s + 4)) = 0 := by ext k; rfl
    have hmul0 : ∀ a : BeamAngleSpace ν ρ s, mulAngle hρ hs a 0 = 0 := fun a ↦ by
      ext k; simp [coeff_mulAngle]
    have hsmul0 : ∀ w : BeamZeroMeanSpace ν d ρ s,
        smulAngleZeroMean hρ hs 0 w = 0 := fun w ↦ by
      ext q; simp [coeff_smulAngleZeroMean]
    rw [h0_1, map_zero, hmul0, hsmul0, smul_zero, add_zero]
  rw [hmean, hzm, map_zero, zero_add]

/-- Equivalence between `fullBeamTorusOp = 0` and `beamNonlinearOp = 0` on
`BeamZeroMeanSpace`. -/
theorem fullBeamTorusOp_toBeamSpace_eq_zero_iff (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (lam mu α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (g : BeamZeroMeanSpace ν d ρ s) (v : BeamZeroMeanSpace ν d ρ (s + 4)) :
    fullBeamTorusOp hρ hs lam mu α p ε ω g.toBeamSpace v.toBeamSpace = 0 ↔
      beamNonlinearOp hρ hs lam mu α p ε ω g v = 0 := by
  rw [fullBeamTorusOp_toBeamSpace]
  exact ⟨fun h ↦ BeamZeroMeanSpace.toBeamSpace.injective (by simpa using h), fun h ↦ by simp [h]⟩

/-- Exact `(0, 0)` Fourier mode identity for `fullBeamTorusOp`: all linear derivative symbols
vanish at `(0, 0)`, leaving only the `0`-th angle mode of
$\varepsilon^{2p} \alpha b_{\mathrm{full}}(u) (\omega \cdot \nabla_\varphi)(\Pi_0 u)$ minus
$\varepsilon^{2 - p} g_{0,0}$. -/
theorem coeff_fullBeamTorusOp_zero_zero (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (lam mu α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (g : BeamSpace ν d ρ s) (u : BeamSpace ν d ρ (s + 4)) :
    (fullBeamTorusOp hρ hs lam mu α p ε ω g u).coeff (0, 0) =
      ((ε ^ (2 * p) * α : ℝ) : ℂ) *
        (mulAngle hρ hs
          (energyAngleFull hρ hs lam ω (inclusionSpace le_rfl (by linarith) u))
          (omegaDerivAngle ω
            (inclusionAngle le_rfl (by linarith) (spatialMeanProj u)))).coeff 0 -
      ((ε ^ (2 - p) : ℝ) : ℂ) * g.coeff (0, 0) := by
  change (spatialMeanProj (fullBeamTorusOp hρ hs lam mu α p ε ω g u)).coeff 0 = _
  rw [spatialMeanProj_fullBeamTorusOp]
  simp [coeff_omegaDerivAngle, freqPairing_zero_left]

end FullTorusPDE

/-! ### Part 4 — Planar modes, two-mode angle profiles, and Diophantine witness coordinate -/

section ModeHelpers

/-- First-coordinate planar angle mode $(n, 0) \in \mathbb{Z}^2$. -/
@[expose] def planarMode (n : ℤ) : Fin 2 → ℤ := ![n, 0]

lemma planarMode_def (n : ℤ) : planarMode n = ![n, 0] := rfl

@[simp, grind =]
lemma planarMode_zero : planarMode 0 = 0 := by
  ext i; fin_cases i <;> rfl

@[simp, grind =]
lemma planarMode_neg (n : ℤ) : -planarMode n = planarMode (-n) := by
  ext i; fin_cases i <;> simp [planarMode]

lemma planarMode_sub (a b : ℤ) : planarMode a - planarMode b = planarMode (a - b) := by
  ext i; fin_cases i <;> simp [planarMode]

@[simp, grind =]
lemma planarMode_inj {a b : ℤ} : planarMode a = planarMode b ↔ a = b :=
  ⟨fun h ↦ by simpa [planarMode] using congrFun h 0, fun h ↦ h ▸ rfl⟩

lemma freqPairing_planarMode (n : ℤ) (ω : EuclideanSpace ℝ (Fin 2)) :
    freqPairing (planarMode n) ω.ofLp = (n : ℝ) * ω.ofLp 0 := by
  rw [freqPairing_def, Fin.sum_univ_two]
  simp [planarMode]

/-- One-dimensional spatial mode $(n) \in \mathbb{Z}^1$. -/
@[expose] def unitSpatialMode (n : ℤ) : Fin 1 → ℤ := ![n]

lemma unitSpatialMode_def (n : ℤ) : unitSpatialMode n = ![n] := rfl

@[simp, grind =]
lemma unitSpatialMode_zero : unitSpatialMode 0 = 0 := by
  ext i; fin_cases i; rfl

@[simp, grind =]
lemma unitSpatialMode_neg (n : ℤ) : -unitSpatialMode n = unitSpatialMode (-n) := by
  ext i; fin_cases i; simp [unitSpatialMode]

@[simp, grind =]
lemma unitSpatialMode_inj {a b : ℤ} : unitSpatialMode a = unitSpatialMode b ↔ a = b :=
  ⟨fun h ↦ by simpa [unitSpatialMode] using congrFun h 0, fun h ↦ h ▸ rfl⟩

lemma spatialFreqSq_unitSpatialMode (n : ℤ) :
    spatialFreqSq (unitSpatialMode n) = (n : ℝ) ^ 2 := by
  simp [spatialFreqSq_def, unitSpatialMode]

/-- Conjugate-symmetric two-mode planar angle function
$c e^{\mathrm{i} n \varphi_0} + \overline{c} e^{-\mathrm{i} n \varphi_0} \in H^{\rho, r}_\varphi$
for $n \ne 0$. -/
noncomputable def twoModeAngle {ρ r : ℝ} (n : ℤ) (hn : n ≠ 0) (c : ℂ) :
    BeamAngleSpace 2 ρ r where
  coeff k := if k = planarMode n then c else if k = planarMode (-n) then star c else 0
  conj_symm k := by
    have hne : planarMode (-n) ≠ planarMode n := by
      simp only [ne_eq, planarMode_inj]; omega
    by_cases hk1 : k = planarMode n
    · subst hk1; simp [hne]
    · by_cases hk2 : k = planarMode (-n)
      · subst hk2; simp [hne]
      · have hnk1 : -k ≠ planarMode n := fun h ↦ hk2 (by rw [← neg_neg k, h, planarMode_neg])
        have hnk2 : -k ≠ planarMode (-n) := fun h ↦
          hk1 (by rw [← neg_neg k, h, planarMode_neg, neg_neg])
        simp [hk1, hk2, hnk1, hnk2]
  mem_weighted_l2 := by
    classical
    refine memℓp_gen (summable_of_ne_finset_zero
      (s := {planarMode n, planarMode (-n)}) fun k hk ↦ ?_)
    have hk1 : k ≠ planarMode n := fun h ↦ hk (by simp [h])
    have hk2 : k ≠ planarMode (-n) := fun h ↦ hk (by simp [h])
    simp only [hk1, hk2, ↓reduceIte, zero_mul, norm_zero]
    exact Real.zero_rpow (by norm_num : (2 : ℝ≥0∞).toReal ≠ 0)

@[simp, grind =]
lemma coeff_twoModeAngle {ρ r : ℝ} (n : ℤ) (hn : n ≠ 0) (c : ℂ) (k : Fin 2 → ℤ) :
    (twoModeAngle (ρ := ρ) (r := r) n hn c).coeff k =
      if k = planarMode n then c else if k = planarMode (-n) then star c else 0 := by rfl

lemma coeff_twoModeAngle_pos {ρ r : ℝ} (n : ℤ) (hn : n ≠ 0) (c : ℂ) :
    (twoModeAngle (ρ := ρ) (r := r) n hn c).coeff (planarMode n) = c := by simp

lemma coeff_twoModeAngle_neg {ρ r : ℝ} (n : ℤ) (hn : n ≠ 0) (c : ℂ) :
    (twoModeAngle (ρ := ρ) (r := r) n hn c).coeff (planarMode (-n)) = star c := by
  have hne : planarMode (-n) ≠ planarMode n := by
    simp only [ne_eq, planarMode_inj]; omega
  simp [hne]

lemma coeff_twoModeAngle_zero {ρ r : ℝ} (n : ℤ) (hn : n ≠ 0) (c : ℂ) :
    (twoModeAngle (ρ := ρ) (r := r) n hn c).coeff 0 = 0 := by
  have h1 : (0 : Fin 2 → ℤ) ≠ planarMode n :=
    fun h ↦ hn (by simpa [planarMode] using (congrFun h 0).symm)
  have h2 : (0 : Fin 2 → ℤ) ≠ planarMode (-n) :=
    fun h ↦ hn (neg_eq_zero.mp (by simpa [planarMode] using (congrFun h 0).symm))
  simp [coeff_twoModeAngle, h1, h2]

/-- Exact $0$-th Fourier mode of the product of any `b : BeamAngleSpace 2 ρ s` with
`twoModeAngle n hn c`. -/
lemma coeff_mulAngle_twoModeAngle_right_zero {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (2 : ℝ) / 2 < s)
    (b : BeamAngleSpace 2 ρ s) (n : ℤ) (hn : n ≠ 0) (c : ℂ) :
    (mulAngle hρ hs b (twoModeAngle (ρ := ρ) (r := s) n hn c)).coeff 0 =
      b.coeff (planarMode (-n)) * c + b.coeff (planarMode n) * star c := by
  classical
  rw [coeff_mulAngle]
  have hne : planarMode n ≠ planarMode (-n) := by
    simp only [ne_eq, planarMode_inj]; omega
  have hsum : (∑' l : Fin 2 → ℤ,
      b.coeff (0 - l) * (twoModeAngle (ρ := ρ) (r := s) n hn c).coeff l) =
      ∑ l ∈ ({planarMode n, planarMode (-n)} : Finset (Fin 2 → ℤ)),
        b.coeff (0 - l) * (twoModeAngle (ρ := ρ) (r := s) n hn c).coeff l :=
    tsum_eq_sum fun l hl ↦ by
      have hl1 : l ≠ planarMode n := fun h ↦ hl (by simp [h])
      have hl2 : l ≠ planarMode (-n) := fun h ↦ hl (by simp [h])
      simp [hl1, hl2]
  rw [hsum, Finset.sum_pair hne]
  simp [hne.symm]

/-- Exact value $\omega_0 = \frac{1}{2}$ of the first coordinate of `diophantineFreqWitness`. -/
theorem diophantineFreqWitness_fst : diophantineFreqWitness.ofLp 0 = 1 / 2 := by
  simp [diophantineFreqWitness_def]

end ModeHelpers

end Papers.arxiv_2401_02628
