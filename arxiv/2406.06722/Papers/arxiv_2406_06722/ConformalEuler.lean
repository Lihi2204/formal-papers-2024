module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Locke, Dmitry E. Pelinovsky, "On
   smooth and peaked traveling waves in a local model for shallow water waves",
   arXiv:2406.06722, https://arxiv.org/abs/2406.06722. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06722.ConformalOperators

/-!
# Conformal Euler Equations, Conservation Laws, and Depth Constraint (Appendix A)

This module formalizes the conformal Euler equations of motion (`eq-motion`, eqs. 1180–1185), the
two-equation time-dependent Babenko system (`time-Bab-eq`, eqs. 1206–1210), the depth constraint
(`add-constraints-last`, eqs. 1214–1217), and the conservation laws for $M_1(\eta)$, $M_2(\xi,
\eta)$, $M_3(\xi, \eta)$, and the Hamiltonian variation identity (`conserved-mass`,
`conserved-mass-2`, `conserved-mass-3`, `conserved-Ham`) from Appendix A of Spencer Locke and
Dmitry E. Pelinovsky, *On smooth and peaked traveling waves in a local model for shallow water
waves* (`arXiv:2406.06722`).

## Main declarations

* `Papers.arxiv_2406_06722.conformalMul`, `Papers.arxiv_2406_06722.conformalXu`,
  `Papers.arxiv_2406_06722.conformalXt`: pointwise product in $H^1(\mathbb{T})$ and conformal
  coordinate derivatives $x_u = 1 + K_h \eta$ and
  $x_t = h'(t)(\partial_h T_h^{-1})\eta + T_h^{-1}\eta_t$.
* `Papers.arxiv_2406_06722.SatisfiesConformalEulerMotion`,
  `Papers.arxiv_2406_06722.SatisfiesConformalEulerSystem`,
  `Papers.arxiv_2406_06722.SatisfiesDepthConstraint`,
  `Papers.arxiv_2406_06722.timeBabEq_of_eulerMotion`: conformal Euler equations and reduction to
  the two-equation Babenko system.
* `Papers.arxiv_2406_06722.conformalMass1`, `Papers.arxiv_2406_06722.conformalMass2`,
  `Papers.arxiv_2406_06722.conformalMass3`, `Papers.arxiv_2406_06722.conformalHamiltonian`,
  `Papers.arxiv_2406_06722.depthConstraintVal`,
  `Papers.arxiv_2406_06722.conformalMass1_deriv_eq_zero`,
  `Papers.arxiv_2406_06722.conformalMass2_deriv_eq_zero`,
  `Papers.arxiv_2406_06722.conformalMass3_deriv_eq_zero`,
  `Papers.arxiv_2406_06722.hasDerivAt_conformalHamiltonian`,
  `Papers.arxiv_2406_06722.conformalHamiltonian_deriv_eq_zero_iff`: Appendix A conservation laws
  and Hamiltonian variation identity.

## Source correspondence

* `ToyModelBabenkoFin.tex` (`arXiv:2406.06722`, Appendix A).

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter Real TauCeti Topology

namespace Papers.arxiv_2406_06722

local instance instFactTwoPiPosConfEul : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### Conformal Coordinates, Products, and Pairing Helpers -/

/-- Pointwise Sobolev algebra multiplication in $H^1(\mathbb{T})$. -/
@[expose] def conformalMul (a b : CircleSobolev 1 ℂ) : CircleSobolev 1 ℂ :=
  sobolevMul (by norm_num : (1 / 2 : ℝ) < 1) a b

theorem conformalMul_def (a b : CircleSobolev 1 ℂ) :
    conformalMul a b = sobolevMul (by norm_num : (1 / 2 : ℝ) < 1) a b := rfl

theorem conformalMul_zero_left (b : CircleSobolev 1 ℂ) : conformalMul 0 b = 0 := by
  simp [conformalMul]

theorem conformalMul_zero_right (a : CircleSobolev 1 ℂ) : conformalMul a 0 = 0 := by
  simp [conformalMul]

/-- Commutativity of `conformalMul`. -/
theorem conformalMul_comm (a b : CircleSobolev 1 ℂ) : conformalMul a b = conformalMul b a :=
  sobolevMul_comm _ a b

/-- Multiplicative unit property for the constant mode $1 \in H^1(\mathbb{T})$. -/
theorem conformalMul_single_zero (a : CircleSobolev 1 ℂ) :
    conformalMul a (CircleSobolev.single 0 1) = a := by
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  rw [conformalMul, coeff_sobolevMul_apply, tsum_eq_single (0 : ℤ)]
  · simp [CircleSobolev.coeff_single]
  · intro m hm; simp [CircleSobolev.coeff_single, hm]

/-- `IsRealValued` is preserved under `CircleSobolev.inclusion`. -/
theorem isRealValued_incl_conf {s t : ℝ} (hst : t ≤ s) {a : CircleSobolev s ℂ}
    (ha : IsRealValued a) : IsRealValued (CircleSobolev.inclusion hst a) := fun n ↦ by
  simpa [CircleSobolev.coeff_inclusion] using ha n

/-- `IsRealValued` is preserved under `CircleSobolev.derivative`. -/
theorem isRealValued_deriv_conf {s t : ℝ} (hst : s + 1 ≤ t) {a : CircleSobolev t ℂ}
    (ha : IsRealValued a) : IsRealValued (CircleSobolev.derivative (2 * π) hst a) := fun n ↦ by
  simp only [CircleSobolev.coeff_derivative, smul_eq_mul, map_mul, map_div₀, Complex.conj_I,
    map_intCast, Complex.conj_ofReal, map_ofNat]
  rw [ha n]; push_cast; ring

/-- Real-valuedness of a Sobolev time derivative `a' = da/dt`. -/
theorem isRealValued_of_hasDerivAt {s : ℝ} {a : ℝ → CircleSobolev s ℂ}
    {a' : CircleSobolev s ℂ} {t : ℝ} (ha_real : ∀ τ, IsRealValued (a τ))
    (hd : HasDerivAt a a' t) : IsRealValued a' := by
  intro n
  let cNeg : CircleSobolev s ℂ →L[ℝ] ℂ :=
    (CircleSobolev.coeffCLM (s := s) (E := ℂ) (-n)).restrictScalars ℝ
  let cPos : CircleSobolev s ℂ →L[ℝ] ℂ :=
    (CircleSobolev.coeffCLM (s := s) (E := ℂ) n).restrictScalars ℝ
  have hcNeg_eq : (fun τ ↦ (a τ).coeff (-n)) = ⇑cNeg ∘ a :=
    funext fun τ ↦ (CircleSobolev.coeffCLM_apply (-n) (a τ)).symm
  have hcNeg_val : a'.coeff (-n) = cNeg a' := (CircleSobolev.coeffCLM_apply (-n) a').symm
  have h1 : HasDerivAt (fun τ ↦ (a τ).coeff (-n)) (a'.coeff (-n)) t := by
    rw [hcNeg_eq, hcNeg_val]
    exact cNeg.hasFDerivAt.comp_hasDerivAt t hd
  have h2 : HasDerivAt (fun τ ↦ starRingEnd ℂ ((a τ).coeff n))
      (starRingEnd ℂ (a'.coeff n)) t := by
    have hcPos_eq : (fun τ ↦ (a τ).coeff n) = ⇑cPos ∘ a :=
      funext fun τ ↦ (CircleSobolev.coeffCLM_apply n (a τ)).symm
    have hcPos_val : a'.coeff n = cPos a' := (CircleSobolev.coeffCLM_apply n a').symm
    have hpos : HasDerivAt (fun τ ↦ (a τ).coeff n) (a'.coeff n) t := by
      rw [hcPos_eq, hcPos_val]
      exact cPos.hasFDerivAt.comp_hasDerivAt t hd
    exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpos
  have heq : (fun τ ↦ (a τ).coeff (-n)) = fun τ ↦ starRingEnd ℂ ((a τ).coeff n) :=
    funext fun τ ↦ ha_real τ n
  rw [heq] at h1
  exact h1.unique h2

private lemma fpRe_zero_left (b : CircleSobolev (-0) ℂ) :
    (fourierPairing (0 : CircleSobolev 0 ℂ) b).re = 0 := by
  simp [fourierPairing_def]

private lemma fpRe_add_left (a₁ a₂ : CircleSobolev 0 ℂ) (b : CircleSobolev (-0) ℂ) :
    (fourierPairing (a₁ + a₂) b).re = (fourierPairing a₁ b).re + (fourierPairing a₂ b).re := by
  have heq : fourierPairing (a₁ + a₂) b = fourierPairing a₁ b + fourierPairing a₂ b := by
    simp only [fourierPairing_def, CircleSobolev.coeff_add, Pi.add_apply, add_mul,
      Summable.tsum_add (summable_coeff_mul_conj a₁ b) (summable_coeff_mul_conj a₂ b), mul_add]
  rw [heq, Complex.add_re]

private lemma fpRe_add_right (a : CircleSobolev 0 ℂ) (b₁ b₂ : CircleSobolev (-0) ℂ) :
    (fourierPairing a (b₁ + b₂)).re = (fourierPairing a b₁).re + (fourierPairing a b₂).re := by
  have heq : fourierPairing a (b₁ + b₂) = fourierPairing a b₁ + fourierPairing a b₂ := by
    simp only [fourierPairing_def, CircleSobolev.coeff_add, Pi.add_apply, map_add, mul_add,
      Summable.tsum_add (summable_coeff_mul_conj a b₁) (summable_coeff_mul_conj a b₂)]
  rw [heq, Complex.add_re]

private lemma fpRe_sub_left (a₁ a₂ : CircleSobolev 0 ℂ) (b : CircleSobolev (-0) ℂ) :
    (fourierPairing (a₁ - a₂) b).re = (fourierPairing a₁ b).re - (fourierPairing a₂ b).re := by
  have heq : fourierPairing (a₁ - a₂) b = fourierPairing a₁ b - fourierPairing a₂ b := by
    simp only [fourierPairing_def, CircleSobolev.coeff_sub, Pi.sub_apply, sub_mul,
      Summable.tsum_sub (summable_coeff_mul_conj a₁ b) (summable_coeff_mul_conj a₂ b), mul_sub]
  rw [heq, Complex.sub_re]

private lemma fpRe_sub_right (a : CircleSobolev 0 ℂ) (b₁ b₂ : CircleSobolev (-0) ℂ) :
    (fourierPairing a (b₁ - b₂)).re = (fourierPairing a b₁).re - (fourierPairing a b₂).re := by
  have heq : fourierPairing a (b₁ - b₂) = fourierPairing a b₁ - fourierPairing a b₂ := by
    simp only [fourierPairing_def, CircleSobolev.coeff_sub, Pi.sub_apply, map_sub, mul_sub,
      Summable.tsum_sub (summable_coeff_mul_conj a b₁) (summable_coeff_mul_conj a b₂)]
  rw [heq, Complex.sub_re]

private lemma fpRe_rsmul_left (r : ℝ) (a : CircleSobolev 0 ℂ) (b : CircleSobolev (-0) ℂ) :
    (fourierPairing (r • a) b).re = r * (fourierPairing a b).re := by
  have heq : fourierPairing (r • a) b = (r : ℂ) * fourierPairing a b := by
    simp only [fourierPairing_def, CircleSobolev.coeff_real_smul, Pi.smul_apply, Complex.real_smul]
    have hts : (∑' n : ℤ, (r : ℂ) * a.coeff n * starRingEnd ℂ (b.coeff n)) =
        (r : ℂ) * ∑' n : ℤ, a.coeff n * starRingEnd ℂ (b.coeff n) := by
      simp_rw [mul_assoc]
      exact Summable.tsum_mul_left (r : ℂ) (summable_coeff_mul_conj a b)
    rw [hts]; ring
  rw [heq, Complex.re_ofReal_mul]

private lemma fpRe_rsmul_right (r : ℝ) (a : CircleSobolev 0 ℂ) (b : CircleSobolev (-0) ℂ) :
    (fourierPairing a (r • b)).re = r * (fourierPairing a b).re := by
  have heq : fourierPairing a (r • b) = (r : ℂ) * fourierPairing a b := by
    simp only [fourierPairing_def, CircleSobolev.coeff_real_smul, Pi.smul_apply, Complex.real_smul,
      map_mul, Complex.conj_ofReal]
    have hts : (∑' n : ℤ, a.coeff n * ((r : ℂ) * starRingEnd ℂ (b.coeff n))) =
        (r : ℂ) * ∑' n : ℤ, a.coeff n * starRingEnd ℂ (b.coeff n) := by
      simp_rw [mul_left_comm (a.coeff _)]
      exact Summable.tsum_mul_left (r : ℂ) (summable_coeff_mul_conj a b)
    rw [hts]; ring
  rw [heq, Complex.re_ofReal_mul]

private lemma fpRe_neg_left (a : CircleSobolev 0 ℂ) (b : CircleSobolev (-0) ℂ) :
    (fourierPairing (-a) b).re = -(fourierPairing a b).re := by
  rw [← neg_one_smul ℝ a, fpRe_rsmul_left]; ring

private lemma fpRe_neg_right (a : CircleSobolev 0 ℂ) (b : CircleSobolev (-0) ℂ) :
    (fourierPairing a (-b)).re = -(fourierPairing a b).re := by
  rw [← neg_one_smul ℝ b, fpRe_rsmul_right]; ring

private def fpRe0 {s : ℝ} : CircleSobolev s ℂ →L[ℝ] CircleSobolev (-s) ℂ →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun a :=
        { toFun b := (fourierPairing a b).re
          map_add' b₁ b₂ := by
            simp only [fourierPairing_def, CircleSobolev.coeff_add, Pi.add_apply, map_add,
              mul_add, Summable.tsum_add (summable_coeff_mul_conj a b₁)
                (summable_coeff_mul_conj a b₂), Complex.add_re]
          map_smul' r b := by
            simp only [fourierPairing_def, CircleSobolev.coeff_real_smul, Pi.smul_apply,
              Complex.real_smul, map_mul, Complex.conj_ofReal, RingHom.id_apply, smul_eq_mul]
            have hts : (∑' n : ℤ, a.coeff n * ((r : ℂ) * starRingEnd ℂ (b.coeff n))) =
                (r : ℂ) * ∑' n : ℤ, a.coeff n * starRingEnd ℂ (b.coeff n) := by
              simp_rw [mul_left_comm (a.coeff _)]
              exact Summable.tsum_mul_left (r : ℂ) (summable_coeff_mul_conj a b)
            rw [hts, mul_left_comm, Complex.re_ofReal_mul] }
      map_add' a₁ a₂ := by
        ext b
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, fourierPairing_def,
          CircleSobolev.coeff_add, Pi.add_apply, add_mul,
          Summable.tsum_add (summable_coeff_mul_conj a₁ b) (summable_coeff_mul_conj a₂ b),
          mul_add, Complex.add_re]
      map_smul' r a := by
        ext b
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          smul_eq_mul, fourierPairing_def, CircleSobolev.coeff_real_smul, Pi.smul_apply,
          Complex.real_smul]
        have hts : (∑' n : ℤ, (r : ℂ) * a.coeff n * starRingEnd ℂ (b.coeff n)) =
            (r : ℂ) * ∑' n : ℤ, a.coeff n * starRingEnd ℂ (b.coeff n) := by
          simp_rw [mul_assoc]
          exact Summable.tsum_mul_left (r : ℂ) (summable_coeff_mul_conj a b)
        rw [hts, mul_left_comm, Complex.re_ofReal_mul] }
    (2 * π) fun a b ↦ (Complex.abs_re_le_norm _).trans (norm_fourierPairing_le a b)

@[simp] private lemma fpRe0_apply {s : ℝ} (a : CircleSobolev s ℂ) (b : CircleSobolev (-s) ℂ) :
    fpRe0 a b = (fourierPairing a b).re := rfl

private lemma hasDerivAt_fpRe0 {s : ℝ} {f : ℝ → CircleSobolev s ℂ} {g : ℝ → CircleSobolev (-s) ℂ}
    {f' : CircleSobolev s ℂ} {g' : CircleSobolev (-s) ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun τ ↦ (fourierPairing (f τ) (g τ)).re)
      ((fourierPairing f' (g t)).re + (fourierPairing (f t) g').re) t :=
  (fpRe0.hasFDerivAt.comp_hasDerivAt t hf).clm_apply hg

private lemma fpRe_symm11 (a b : CircleSobolev 1 ℂ) :
    (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) a)
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) b)).re =
      (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) b)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) a)).re := by
  have hsym := re_fourierPairing_symm
    (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) a)
    (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) b)
  have h1 : (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) a)
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) b)).re =
      (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) a)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) b))).re := by
    congr 1; simp only [fourierPairing_def, CircleSobolev.coeff_inclusion]
  have h2 : (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) b)
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) a)).re =
      (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) b)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) a))).re := by
    congr 1; simp only [fourierPairing_def, CircleSobolev.coeff_inclusion]
  rw [h1, h2, hsym]

private lemma fpRe_mul11_single_one (a b : CircleSobolev 1 ℂ) (ha : IsRealValued a) :
    (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (conformalMul a b))
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (CircleSobolev.single 0 1))).re =
      (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) a)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) b)).re := by
  have hm := fourierPairing_sobolevMul (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (0 : ℝ) ≤ 1) (CircleSobolev.single 0 1) a b ha
  rw [sobolevMul_comm _ (CircleSobolev.single 0 1) a, sobolevMul_comm _ b a] at hm
  have h1 : sobolevMul (by norm_num : (1 / 2 : ℝ) < 1) a (CircleSobolev.single 0 1) = a :=
    conformalMul_single_zero a
  rw [h1] at hm
  have hre := congrArg Complex.re hm
  rw [fpRe_symm11 a b]
  exact hre.symm

private lemma fpRe_mul11_left {a b c : CircleSobolev 1 ℂ} (hb : IsRealValued b) :
    (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) a)
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (conformalMul b c))).re =
      (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (conformalMul a b))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) c)).re := by
  have hm := fourierPairing_sobolevMul (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (0 : ℝ) ≤ 1) c b a hb
  rw [sobolevMul_comm _ c b] at hm
  exact congrArg Complex.re hm

private lemma fpRe_opTh_skew {h : ℝ} (a b : CircleSobolev 1 ℂ) :
    (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (opTh h a))
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) b)).re =
      -(fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) a)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (opTh h b))).re := by
  have hsk := congrArg Complex.re (opTh_fourierPairing_skew h
    (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) a)
    (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) b))
  rw [Complex.neg_re] at hsk
  convert hsk using 2 <;>
    simp only [fourierPairing_def, CircleSobolev.coeff_inclusion, coeff_opTh]

private lemma fpRe_opThInv_skew {h : ℝ} (a b : CircleSobolev 1 ℂ) :
    (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (opThInv h a))
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) b)).re =
      -(fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) a)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (opThInv h b))).re := by
  have hsk := congrArg Complex.re (opThInv_fourierPairing_skew h
    (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) a)
    (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) b))
  rw [Complex.neg_re] at hsk
  convert hsk using 2 <;>
    simp only [fourierPairing_def, CircleSobolev.coeff_inclusion, coeff_opThInv]

private lemma fpRe_opThInv_single_one (h : ℝ) (a : CircleSobolev 1 ℂ) :
    (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (opThInv h a))
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (CircleSobolev.single 0 1))).re =
      0 := by
  have hfp : fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (opThInv h a))
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (CircleSobolev.single 0 1)) = 0 := by
    rw [fourierPairing_def]
    have hsum : (∑' n : ℤ, (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
        (opThInv h a)).coeff n * starRingEnd ℂ ((CircleSobolev.inclusion
        (by norm_num : -(0 : ℝ) ≤ 1) (CircleSobolev.single 0 1)).coeff n)) = 0 := by
      rw [tsum_eq_single (0 : ℤ)]
      · simp [CircleSobolev.coeff_inclusion, coeff_opThInv]
      · intro m hm; simp [CircleSobolev.coeff_inclusion, CircleSobolev.coeff_single, hm]
    rw [hsum, mul_zero]
  rw [hfp, Complex.zero_re]

private lemma fpRe_opTh_single_one (h : ℝ) (a : CircleSobolev 1 ℂ) :
    (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (opTh h a))
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (CircleSobolev.single 0 1))).re =
      0 := by
  have hfp : fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (opTh h a))
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (CircleSobolev.single 0 1)) = 0 := by
    rw [fourierPairing_def]
    have hsum : (∑' n : ℤ, (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
        (opTh h a)).coeff n * starRingEnd ℂ ((CircleSobolev.inclusion
        (by norm_num : -(0 : ℝ) ≤ 1) (CircleSobolev.single 0 1)).coeff n)) = 0 := by
      rw [tsum_eq_single (0 : ℤ)]
      · simp [CircleSobolev.coeff_inclusion, coeff_opTh]
      · intro m hm; simp [CircleSobolev.coeff_inclusion, CircleSobolev.coeff_single, hm]
    rw [hsum, mul_zero]
  rw [hfp, Complex.zero_re]

private lemma re_fp_deriv_skew (a b : CircleSobolev 1 ℂ) :
    (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) a)
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
        (CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1) b))).re =
      -(fourierPairing
        (CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1) a)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) b)).re := by
  rw [fourierPairing_deriv_skew a b, Complex.neg_re]

/-- Conformal Jacobian $x_u = 1 + K_h \eta \in H^1(\mathbb{T})$ for $\eta \in H^2(\mathbb{T})$
(`appendix`, line 1166). -/
@[expose] def conformalXu (h : ℝ) (η : CircleSobolev 2 ℂ) : CircleSobolev 1 ℂ :=
  CircleSobolev.single 0 1 + opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) η

theorem conformalXu_def (h : ℝ) (η : CircleSobolev 2 ℂ) :
    conformalXu h η = CircleSobolev.single 0 1 + opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) η := rfl

/-- Conformal time velocity $x_t = h'(t)(\partial_h T_h^{-1})\eta + T_h^{-1}\eta_t \in
H^1(\mathbb{T})$ (`appendix`, lines 1231, 1267). -/
@[expose] def conformalXt (h h' : ℝ) (η : CircleSobolev 2 ℂ) (ηt : CircleSobolev 1 ℂ) :
    CircleSobolev 1 ℂ :=
  h' • opDhThInv h (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) η) + opThInv h ηt

theorem conformalXt_def (h h' : ℝ) (η : CircleSobolev 2 ℂ) (ηt : CircleSobolev 1 ℂ) :
    conformalXt h h' η ηt =
      h' • opDhThInv h (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) η) +
        opThInv h ηt := rfl

/-- `conformalXu` preserves real-valuedness. -/
theorem isRealValued_conformalXu (h : ℝ) {η : CircleSobolev 2 ℂ} (hη : IsRealValued η) :
    IsRealValued (conformalXu h η) := fun n ↦ by
  simp only [conformalXu, CircleSobolev.coeff_add, Pi.add_apply]
  have h1 : (CircleSobolev.single (s := 1) 0 (1 : ℂ)).coeff (-n) =
      starRingEnd ℂ ((CircleSobolev.single (s := 1) 0 (1 : ℂ)).coeff n) := by
    simp only [CircleSobolev.coeff_single, Pi.single_apply, neg_eq_zero]
    split_ifs <;> simp
  rw [h1, isRealValued_opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) hη n, map_add]

/-- `conformalXt` preserves real-valuedness. -/
theorem isRealValued_conformalXt (h h' : ℝ) {η : CircleSobolev 2 ℂ} {ηt : CircleSobolev 1 ℂ}
    (hη : IsRealValued η) (hηt : IsRealValued ηt) :
    IsRealValued (conformalXt h h' η ηt) := fun n ↦ by
  simp only [conformalXt, CircleSobolev.coeff_add, CircleSobolev.coeff_real_smul, Pi.add_apply,
    Pi.smul_apply, Complex.real_smul]
  rw [isRealValued_opDhThInv h (isRealValued_incl_conf _ hη) n,
    isRealValued_opThInv h hηt n, map_add, map_mul, Complex.conj_ofReal]

/-- First conserved quantity $M_1(\eta) = \mathrm{Re}\,\langle \eta, 1 + K_h \eta \rangle$
(`conserved-mass`, eq. 1197). -/
def conformalMass1 (h : ℝ) (η : CircleSobolev 2 ℂ) : ℝ :=
  (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) η)
    (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (conformalXu h η))).re

/-- Second conserved quantity $M_2(\xi, \eta) = \mathrm{Re}\,\langle \xi, 1 + K_h \eta \rangle$
(`conserved-mass-2`, eq. 1199). -/
def conformalMass2 (h : ℝ) (ξ η : CircleSobolev 2 ℂ) : ℝ :=
  (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) ξ)
    (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (conformalXu h η))).re

/-- Third conserved quantity $M_3(\xi, \eta) = \mathrm{Re}\,\langle \xi, \eta_u \rangle$
(`conserved-mass-3`, eq. 1200). -/
def conformalMass3 (ξ η : CircleSobolev 2 ℂ) : ℝ :=
  (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) ξ)
    (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
      (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) η))).re

/-- Conserved Hamiltonian energy
$H(\xi, \eta) = \mathrm{Re}[\langle \xi, T_h \xi_u \rangle - \langle \eta^2, 1 + K_h \eta
\rangle]$ (`conserved-Ham`, eq. 1222). -/
def conformalHamiltonian (h : ℝ) (ξ η : CircleSobolev 2 ℂ) : ℝ :=
  (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) ξ)
    (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
      (opTh h (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) ξ)))).re -
  (fourierPairing
    (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
      (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) η η))
    (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (conformalXu h η))).re

/-- Pairing expression in the depth constraint (`add-constraints-last`, eqs. 1214–1217). -/
def depthConstraintVal (h : ℝ) (ξt ηt : CircleSobolev 1 ℂ) (ξ η : CircleSobolev 2 ℂ) : ℝ :=
  let ξu := CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) ξ
  let ηu := CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) η
  let η₁ := CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) η
  (1 / 2 : ℝ) * (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) ξ)
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (opDhTh h ξu))).re +
    (fourierPairing
      (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
        (opThInv h (conformalMul ξt ηu - conformalMul ξu ηt + conformalMul η₁ ηu)))
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
        (opDhTh h (opThInv h η₁)))).re

/-! ### Conformal Euler Equations, Conservation Laws, and Hamiltonian Variation -/

/-- Conformal Euler equations of motion (`eq-motion`, eqs. 1180–1185) in $H^1(\mathbb{T})$ for
depth $h(t) \ne 0$, surface elevation $\eta$, velocity potential $\xi$, and Lagrange multiplier $f$
with zero mean. -/
def SatisfiesConformalEulerMotion (h : ℝ → ℝ) (ξ η : ℝ → CircleSobolev 2 ℂ)
    (f : ℝ → CircleSobolev 1 ℂ) : Prop :=
  ∀ t : ℝ, h t ≠ 0 ∧ IsRealValued (ξ t) ∧ IsRealValued (η t) ∧ IsRealValued (f t) ∧
    (f t).coeff 0 = 0 ∧
    ∃ (h' : ℝ) (ξt ηt : CircleSobolev 1 ℂ),
      HasDerivAt h h' t ∧
      HasDerivAt (fun s ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (ξ s)) ξt t ∧
      HasDerivAt (fun s ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η s)) ηt t ∧
      let xu := conformalXu (h t) (η t)
      let xt := conformalXt (h t) h' (η t) ηt
      let ξu := CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) (ξ t)
      let ηu := CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t)
      let η₁ := CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η t)
      conformalMul ηt xu - conformalMul ηu xt + opTh (h t) ξu = 0 ∧
      -conformalMul ξt xu + conformalMul ξu xt - conformalMul η₁ xu + f t = 0 ∧
      conformalMul ξt ηu - conformalMul ξu ηt + conformalMul η₁ ηu + opTh (h t) (f t) = 0

/-- Conformal two-equation time-dependent Babenko system (`time-Bab-eq`, eqs. 1206–1210) in
$H^1(\mathbb{T})$. -/
def SatisfiesConformalEulerSystem (h : ℝ → ℝ) (ξ η : ℝ → CircleSobolev 2 ℂ) : Prop :=
  ∀ t : ℝ, h t ≠ 0 ∧ IsRealValued (ξ t) ∧ IsRealValued (η t) ∧
    ∃ (h' : ℝ) (ξt ηt : CircleSobolev 1 ℂ),
      HasDerivAt h h' t ∧
      HasDerivAt (fun s ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (ξ s)) ξt t ∧
      HasDerivAt (fun s ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η s)) ηt t ∧
      let xu := conformalXu (h t) (η t)
      let xt := conformalXt (h t) h' (η t) ηt
      let ξu := CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) (ξ t)
      let ηu := CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t)
      let η₁ := CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η t)
      conformalMul ηt xu - conformalMul ηu xt + opTh (h t) ξu = 0 ∧
      conformalMul ξt xu - conformalMul ξu xt + conformalMul η₁ xu +
        opThInv (h t) (conformalMul ξt ηu - conformalMul ξu ηt + conformalMul η₁ ηu) = 0

/-- Additional depth-evolution constraint (`add-constraints-last`, eqs. 1214–1217). -/
def SatisfiesDepthConstraint (h : ℝ → ℝ) (ξ η : ℝ → CircleSobolev 2 ℂ) (t : ℝ) : Prop :=
  ∀ (h' : ℝ) (ξt ηt : CircleSobolev 1 ℂ),
    HasDerivAt h h' t →
    HasDerivAt (fun s ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (ξ s)) ξt t →
    HasDerivAt (fun s ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η s)) ηt t →
    depthConstraintVal (h t) ξt ηt (ξ t) (η t) = 0

/-- Reduction of the Lagrange-multiplier Euler equations (`eq-motion`, eqs. 1180–1185) to the
two-equation system (`time-Bab-eq`, eqs. 1206–1210). -/
theorem timeBabEq_of_eulerMotion {h : ℝ → ℝ} {ξ η : ℝ → CircleSobolev 2 ℂ}
    {f : ℝ → CircleSobolev 1 ℂ} (hm : SatisfiesConformalEulerMotion h ξ η f) :
    SatisfiesConformalEulerSystem h ξ η := by
  intro t
  obtain ⟨hh, hξr, hηr, _, hf0, h', ξt, ηt, hdh, hdξ, hdη, he1, he2, he3⟩ := hm t
  refine ⟨hh, hξr, hηr, h', ξt, ηt, hdh, hdξ, hdη, he1, ?_⟩
  have hf_eq : f t = conformalMul ξt (conformalXu (h t) (η t)) -
      conformalMul (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) (ξ t))
        (conformalXt (h t) h' (η t) ηt) +
      conformalMul (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η t))
        (conformalXu (h t) (η t)) := by
    calc f t = (-conformalMul ξt (conformalXu (h t) (η t)) +
          conformalMul (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) (ξ t))
            (conformalXt (h t) h' (η t) ηt) -
          conformalMul (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η t))
            (conformalXu (h t) (η t)) + f t) +
          (conformalMul ξt (conformalXu (h t) (η t)) -
          conformalMul (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) (ξ t))
            (conformalXt (h t) h' (η t) ηt) +
          conformalMul (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η t))
            (conformalXu (h t) (η t))) := by abel
      _ = 0 + _ := by rw [he2]
      _ = _ := zero_add _
  have hop_eq : opThInv (h t) (conformalMul ξt
      (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t)) -
      conformalMul (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) (ξ t)) ηt +
      conformalMul (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η t))
        (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t))) = -f t := by
    have h0 := congrArg (opThInv (h t)) he3
    rw [map_add, map_zero, opThInv_opTh hh] at h0
    have hpz : projZeroMean (f t) = f t := by
      refine CircleSobolev.ext (funext fun n ↦ ?_)
      rw [coeff_projZeroMean]; split_ifs with hn
      · subst hn; exact hf0.symm
      · rfl
    rw [hpz] at h0
    exact eq_neg_of_add_eq_zero_left h0
  rw [hop_eq, hf_eq]; abel

private lemma hasDerivAt_conformalXu0 {h : ℝ → ℝ} {h' t : ℝ} (hh : HasDerivAt h h' t)
    (hh₀ : h t ≠ 0) {η : ℝ → CircleSobolev 2 ℂ} {ηt : CircleSobolev 1 ℂ}
    (hdη : HasDerivAt (fun s ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η s)) ηt t) :
    HasDerivAt (fun s ↦ CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
        (conformalXu (h s) (η s)))
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
        (CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1)
          (conformalXt (h t) h' (η t) ηt))) t := by
  have hd_kh := hasDerivAt_opKh (by norm_num : (0 : ℝ) + 1 ≤ 1) hh hh₀ hdη
  have hfn : (fun s ↦ CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
      (conformalXu (h s) (η s))) =
      fun s ↦ CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0) (CircleSobolev.single 0 1) +
        CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
          (opKh (h s) (by norm_num : (0 : ℝ) + 1 ≤ 1)
            (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η s))) := by
    ext s n
    simp only [conformalXu, CircleSobolev.coeff_inclusion, CircleSobolev.coeff_add, Pi.add_apply,
      coeff_opKh, CircleSobolev.coeff_single]
  have hderiv_eq : CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
      (h' • opDhThInv (h t) (CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η t))) +
        opKh (h t) (by norm_num : (0 : ℝ) + 1 ≤ 1) ηt) =
      CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
        (CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1)
          (conformalXt (h t) h' (η t) ηt)) := by
    refine CircleSobolev.ext (funext fun n ↦ ?_)
    have h1 := congrArg (fun x : CircleSobolev 0 ℂ ↦ x.coeff n)
      (opKh_eq_opThInv_comp_derivative (h t) (by norm_num : (0 : ℝ) + 1 ≤ 1) ηt)
    simp only [conformalXt, CircleSobolev.coeff_inclusion, CircleSobolev.coeff_add,
      CircleSobolev.coeff_real_smul, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
      CircleSobolev.coeff_derivative, smul_eq_mul, coeff_opDhThInv, coeff_opKh, coeff_opThInv]
      at h1 ⊢
    rw [h1]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [hn, or_false, ↓reduceIte]; split_ifs <;> ring
  have hd_inc := ((CircleSobolev.inclusion (E := ℂ)
    (by norm_num : -(0 : ℝ) ≤ 0)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd_kh
  have hd_sum := (hasDerivAt_const t
    (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
      (CircleSobolev.single (s := 0) 0 1))).add hd_inc
  rw [hfn, ← hderiv_eq]
  refine hd_sum.congr_deriv ?_
  rw [zero_add]; rfl

private lemma hasDerivAt_incl0_of_incl1 {u : ℝ → CircleSobolev 2 ℂ} {ut : CircleSobolev 1 ℂ}
    {t : ℝ}
    (hu : HasDerivAt (fun s ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (u s)) ut t) :
    HasDerivAt (fun s ↦ CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (u s))
      (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ut) t := by
  have hfn : (fun s ↦ CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (u s)) =
      fun s ↦ CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (u s)) := by
    ext s n; simp [CircleSobolev.coeff_inclusion]
  rw [hfn]
  exact ((CircleSobolev.inclusion (E := ℂ)
    (by norm_num : (0 : ℝ) ≤ 1)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hu

private lemma fpRe_incl2_deriv1_skew (a : CircleSobolev 2 ℂ) (ha : IsRealValued a)
    (b : CircleSobolev 1 ℂ) :
    (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) a)
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
        (CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1) b))).re =
      -(fourierPairing
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (conformalMul
            (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) a) b))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
          (CircleSobolev.single 0 1))).re := by
  set a₁ := CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) a
  set au := CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) a
  have hsk := re_fp_deriv_skew a₁ b
  have heq_l : fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) a)
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
        (CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1) b)) =
      fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) a₁)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
          (CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1) b)) := by
    simp only [a₁, fourierPairing_def, CircleSobolev.coeff_inclusion]
  have heq_r : fourierPairing
      (CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1) a₁)
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) b) =
      fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) au)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) b) := by
    simp only [a₁, au, fourierPairing_def, CircleSobolev.coeff_inclusion,
      CircleSobolev.coeff_derivative]
  rw [heq_l, hsk, heq_r, fpRe_mul11_single_one au b (isRealValued_deriv_conf _ ha)]

private lemma conformalMass1_hasDerivAt {h : ℝ → ℝ} {ξ η : ℝ → CircleSobolev 2 ℂ}
    (hs : SatisfiesConformalEulerSystem h ξ η) (t : ℝ) :
    HasDerivAt (fun s ↦ conformalMass1 (h s) (η s)) 0 t := by
  obtain ⟨hh, _, hηr, h', ξt, ηt, hdh, _, hdη, he1, _⟩ := hs t
  have hηtr : IsRealValued ηt :=
    isRealValued_of_hasDerivAt (fun s ↦ isRealValued_incl_conf _ (hs s).2.2.1) hdη
  have hd_lhs := hasDerivAt_incl0_of_incl1 hdη
  have hd_rhs := hasDerivAt_conformalXu0 hdh hh hdη
  refine (hasDerivAt_fpRe0 hd_lhs hd_rhs).congr_deriv ?_
  set xu := conformalXu (h t) (η t)
  set xt := conformalXt (h t) h' (η t) ηt
  have h1 : (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ηt)
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) xu)).re =
      (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (conformalMul ηt xu))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
          (CircleSobolev.single 0 1))).re :=
    (fpRe_mul11_single_one ηt xu hηtr).symm
  have h2 := fpRe_incl2_deriv1_skew (η t) hηr xt
  have h3 : (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
      (conformalMul ηt xu -
        conformalMul (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t)) xt +
        opTh (h t) (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) (ξ t))))
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
        (CircleSobolev.single 0 1))).re = 0 := by
    rw [he1, map_zero, fpRe_zero_left]
  rw [map_add, map_sub, fpRe_add_left, fpRe_sub_left, fpRe_opTh_single_one, add_zero] at h3
  linarith

/-- Conservation of $M_1(\eta) = \mathrm{Re}\,\langle \eta, 1 + K_h \eta \rangle$ along
solutions of (`time-Bab-eq`, eq. 1197). -/
theorem conformalMass1_deriv_eq_zero {h : ℝ → ℝ} {ξ η : ℝ → CircleSobolev 2 ℂ}
    (hs : SatisfiesConformalEulerSystem h ξ η) (t : ℝ) :
    deriv (fun s ↦ conformalMass1 (h s) (η s)) t = 0 :=
  (conformalMass1_hasDerivAt hs t).deriv

private lemma conformalMass2_hasDerivAt {h : ℝ → ℝ} {ξ η : ℝ → CircleSobolev 2 ℂ}
    (hs : SatisfiesConformalEulerSystem h ξ η) (t : ℝ) :
    HasDerivAt (fun s ↦ conformalMass2 (h s) (ξ s) (η s)) (-conformalMass1 (h t) (η t)) t := by
  obtain ⟨hh, hξr, hηr, h', ξt, ηt, hdh, hdξ, hdη, _, he2⟩ := hs t
  have hξtr : IsRealValued ξt :=
    isRealValued_of_hasDerivAt (fun s ↦ isRealValued_incl_conf _ (hs s).2.1) hdξ
  have hd_lhs := hasDerivAt_incl0_of_incl1 hdξ
  have hd_rhs := hasDerivAt_conformalXu0 hdh hh hdη
  refine (hasDerivAt_fpRe0 hd_lhs hd_rhs).congr_deriv ?_
  set xu := conformalXu (h t) (η t)
  set xt := conformalXt (h t) h' (η t) ηt
  set η₁ := CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η t)
  have h1 : (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ξt)
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) xu)).re =
      (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (conformalMul ξt xu))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
          (CircleSobolev.single 0 1))).re :=
    (fpRe_mul11_single_one ξt xu hξtr).symm
  have h2 := fpRe_incl2_deriv1_skew (ξ t) hξr xt
  have hm1 : conformalMass1 (h t) (η t) =
      (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (conformalMul η₁ xu))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
          (CircleSobolev.single 0 1))).re := by
    rw [fpRe_mul11_single_one η₁ xu (isRealValued_incl_conf _ hηr)]
    dsimp [conformalMass1, η₁, xu]
    congr 1; simp only [fourierPairing_def, CircleSobolev.coeff_inclusion]
  have h3 : (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
      (conformalMul ξt xu -
        conformalMul (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) (ξ t)) xt +
        conformalMul η₁ xu +
        opThInv (h t) (conformalMul ξt
          (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t)) -
          conformalMul (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) (ξ t))
            ηt +
          conformalMul η₁
            (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t)))))
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
        (CircleSobolev.single 0 1))).re = 0 := by
    rw [he2, map_zero, fpRe_zero_left]
  rw [map_add, map_add, map_sub, fpRe_add_left, fpRe_add_left, fpRe_sub_left,
    fpRe_opThInv_single_one, add_zero] at h3
  linarith

/-- Evolution rate $\frac{d}{dt} M_2(\xi, \eta) = -M_1(\eta)$ along solutions of (`time-Bab-eq`).
When the zero-mean physical constraint $M_1(\eta) = 0$ holds, $M_2(\xi, \eta)$ is conserved
(`conserved-mass-2`, eq. 1199). -/
theorem conformalMass2_deriv_eq_zero {h : ℝ → ℝ} {ξ η : ℝ → CircleSobolev 2 ℂ}
    (hs : SatisfiesConformalEulerSystem h ξ η) (t : ℝ) (hm1 : conformalMass1 (h t) (η t) = 0) :
    deriv (fun s ↦ conformalMass2 (h s) (ξ s) (η s)) t = 0 := by
  have h0 := (conformalMass2_hasDerivAt hs t).deriv
  rw [hm1, neg_zero] at h0; exact h0

/-- Conservation of $M_3(\xi, \eta) = \mathrm{Re}\,\langle \xi, \eta_u \rangle$ along solutions
of the conformal Euler equations of motion (`eq-motion`, `conserved-mass-3`, eq. 1200). -/
theorem conformalMass3_deriv_eq_zero {h : ℝ → ℝ} {ξ η : ℝ → CircleSobolev 2 ℂ}
    {f : ℝ → CircleSobolev 1 ℂ} (hm : SatisfiesConformalEulerMotion h ξ η f) (t : ℝ) :
    deriv (fun s ↦ conformalMass3 (ξ s) (η s)) t = 0 := by
  obtain ⟨_, hξr, hηr, _, _, _, ξt, ηt, _, hdξ, hdη, _, _, he3⟩ := hm t
  have hξtr : IsRealValued ξt :=
    isRealValued_of_hasDerivAt (fun s ↦ isRealValued_incl_conf _ (hm s).2.1) hdξ
  have hd1 := hasDerivAt_incl0_of_incl1 hdξ
  have hd2 : HasDerivAt
      (fun s ↦ CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
        (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) (η s)))
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
        (CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1) ηt)) t := by
    have hfn : (fun s ↦ CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
        (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) (η s))) =
        fun s ↦ CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
          (CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1)
            (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η s))) := by
      ext s n; simp [CircleSobolev.coeff_derivative]
    rw [hfn]
    let compMap : CircleSobolev 1 ℂ →L[ℝ] CircleSobolev (-0) ℂ :=
      ((CircleSobolev.inclusion (E := ℂ) (by norm_num : -(0 : ℝ) ≤ 0)).comp
        (CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1))).restrictScalars ℝ
    exact compMap.hasFDerivAt.comp_hasDerivAt t hdη
  have hdm := hasDerivAt_fpRe0 hd1 hd2
  change HasDerivAt (fun s ↦ conformalMass3 (ξ s) (η s)) _ t at hdm
  rw [hdm.deriv]
  set ξu := CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) (ξ t)
  set ηu := CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t)
  set η₁ := CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η t)
  set ξ₁ := CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (ξ t)
  have h1 : (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ξt)
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) ηu)).re =
      (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (conformalMul ξt ηu))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
          (CircleSobolev.single 0 1))).re :=
    (fpRe_mul11_single_one ξt ηu hξtr).symm
  have h2 : (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (ξ t))
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
        (CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1) ηt))).re =
      -(fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (conformalMul ξu ηt))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
          (CircleSobolev.single 0 1))).re := by
    have hsk := re_fp_deriv_skew ξ₁ ηt
    have heq_l : fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (ξ t))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
          (CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1) ηt)) =
        fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ξ₁)
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
            (CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1) ηt)) := by
      simp only [ξ₁, fourierPairing_def, CircleSobolev.coeff_inclusion]
    have heq_r : fourierPairing
        (CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1) ξ₁)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) ηt) =
        fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ξu)
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) ηt) := by
      simp only [ξ₁, ξu, fourierPairing_def, CircleSobolev.coeff_inclusion,
        CircleSobolev.coeff_derivative]
    rw [heq_l, hsk, heq_r,
      fpRe_mul11_single_one ξu ηt (isRealValued_deriv_conf _ hξr)]
  have h3_self : (fourierPairing
      (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (conformalMul η₁ ηu))
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (CircleSobolev.single 0 1))).re =
      0 := by
    rw [fpRe_mul11_single_one η₁ ηu (isRealValued_incl_conf _ hηr)]
    have hrec := re_fourierPairing_deriv_self η₁
    have hsym := re_fourierPairing_symm
      (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) η₁)
      (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ηu)
    have h1eq : fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) η₁)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) ηu) =
        fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) η₁)
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
            (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ηu)) := by
      simp only [fourierPairing_def, CircleSobolev.coeff_inclusion]
    have h2eq : fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ηu)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) η₁)) =
        fourierPairing (CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1) η₁)
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) η₁) := by
      simp only [η₁, ηu, fourierPairing_def, CircleSobolev.coeff_inclusion,
        CircleSobolev.coeff_derivative]
    rw [h1eq, hsym, h2eq, hrec]
  have h3 : (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
      (conformalMul ξt ηu - conformalMul ξu ηt + conformalMul η₁ ηu + opTh (h t) (f t)))
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
        (CircleSobolev.single 0 1))).re = 0 := by
    rw [he3, map_zero, fpRe_zero_left]
  rw [map_add, map_add, map_sub, fpRe_add_left, fpRe_add_left, fpRe_sub_left,
    fpRe_opTh_single_one, h3_self, add_zero, add_zero] at h3
  linarith

/-- Hamiltonian variation identity (`conserved-Ham`, lines 1222–1233): along solutions of
(`time-Bab-eq`),
$\frac{d}{dt} H(\xi, \eta) = 2 h'(t) \cdot \mathrm{depthConstraintVal}(h(t), \xi_t, \eta_t, \xi,
\eta)$. -/
theorem hasDerivAt_conformalHamiltonian {h : ℝ → ℝ} {ξ η : ℝ → CircleSobolev 2 ℂ}
    (hs : SatisfiesConformalEulerSystem h ξ η) (t : ℝ) :
    ∃ (h' : ℝ) (ξt ηt : CircleSobolev 1 ℂ),
      HasDerivAt h h' t ∧
      HasDerivAt (fun s ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (ξ s)) ξt t ∧
      HasDerivAt (fun s ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η s)) ηt t ∧
      HasDerivAt (fun s ↦ conformalHamiltonian (h s) (ξ s) (η s))
        (2 * h' * depthConstraintVal (h t) ξt ηt (ξ t) (η t)) t := by
  obtain ⟨hh, hξr, hηr, h', ξt, ηt, hdh, hdξ, hdη, he1, he2⟩ := hs t
  have hξtr : IsRealValued ξt :=
    isRealValued_of_hasDerivAt (fun s ↦ isRealValued_incl_conf _ (hs s).2.1) hdξ
  have hηtr : IsRealValued ηt :=
    isRealValued_of_hasDerivAt (fun s ↦ isRealValued_incl_conf _ (hs s).2.2.1) hdη
  refine ⟨h', ξt, ηt, hdh, hdξ, hdη, ?_⟩
  set xu := conformalXu (h t) (η t)
  set xt := conformalXt (h t) h' (η t) ηt
  set ξu := CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) (ξ t)
  set ηu := CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t)
  set η₁ := CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η t)
  set ξ₁ := CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (ξ t)
  have hξur : IsRealValued ξu := isRealValued_deriv_conf _ hξr
  have hηur : IsRealValued ηu := isRealValued_deriv_conf _ hηr
  have hη₁r : IsRealValued η₁ := isRealValued_incl_conf _ hηr
  have hdξ0 := hasDerivAt_incl0_of_incl1 hdξ
  have hd_opThξ : HasDerivAt
      (fun s ↦ CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
        (opTh (h s) (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) (ξ s))))
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (h' • opDhTh (h t) ξu) +
        CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
          (CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1)
            (opTh (h t) ξt))) t := by
    let compMap : CircleSobolev 1 ℂ →L[ℝ] CircleSobolev (-0) ℂ :=
      ((CircleSobolev.inclusion (E := ℂ) (by norm_num : -(0 : ℝ) ≤ 0)).comp
        (CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1))).restrictScalars ℝ
    have hfn : (fun s ↦ CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
        (opTh (h s) (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) (ξ s)))) =
        fun s ↦ compMap (opTh (h s)
          (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (ξ s))) := by
      ext s n
      simp [compMap, CircleSobolev.coeff_inclusion, coeff_opTh, CircleSobolev.coeff_derivative]
      ring
    have hder_th := hasDerivAt_opTh hdh hh hdξ
    have hd_comp := compMap.hasFDerivAt.comp_hasDerivAt t hder_th
    rw [hfn]
    refine hd_comp.congr_deriv ?_
    refine CircleSobolev.ext (funext fun n ↦ ?_)
    change (compMap (h' • opDhTh (h t) ξ₁ + opTh (h t) ξt)).coeff n = _
    rw [map_add, ContinuousLinearMap.map_smul_of_tower]
    simp only [compMap, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.comp_apply, CircleSobolev.coeff_add, CircleSobolev.coeff_real_smul,
      Pi.add_apply, Pi.smul_apply, Complex.real_smul, CircleSobolev.coeff_inclusion,
      CircleSobolev.coeff_derivative, coeff_opDhTh, coeff_opTh, ξ₁, ξu]
    ring
  have hd_H1 := hasDerivAt_fpRe0 hdξ0 hd_opThξ
  let mulR : CircleSobolev 1 ℂ →L[ℝ] CircleSobolev 1 ℂ →L[ℝ] CircleSobolev 1 ℂ :=
    LinearMap.mkContinuous₂
      { toFun a :=
          { toFun b := conformalMul a b
            map_add' b₁ b₂ := map_add _ b₁ b₂
            map_smul' r b := by
              simp only [conformalMul, ContinuousLinearMap.map_smul_of_tower, RingHom.id_apply] }
        map_add' a₁ a₂ := by ext b; simp [conformalMul]
        map_smul' r a := by ext b; simp [conformalMul] }
      ‖sobolevMul (s := 1) (by norm_num : (1 / 2 : ℝ) < 1)‖ fun a b ↦ by
        have h1 := (sobolevMul (s := 1) (by norm_num : (1 / 2 : ℝ) < 1) a).le_opNorm b
        have h2 := (sobolevMul (s := 1) (by norm_num : (1 / 2 : ℝ) < 1)).le_opNorm a
        calc ‖conformalMul a b‖
            ≤ ‖sobolevMul (s := 1) (by norm_num : (1 / 2 : ℝ) < 1) a‖ * ‖b‖ := h1
          _ ≤ (‖sobolevMul (s := 1) (by norm_num : (1 / 2 : ℝ) < 1)‖ * ‖a‖) * ‖b‖ :=
              mul_le_mul_of_nonneg_right h2 (norm_nonneg b)
  have hd_etaSq : HasDerivAt
      (fun s ↦ CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
        (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) (η s) (η s)))
      (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ((2 : ℝ) • conformalMul η₁ ηt)) t := by
    have hfn : (fun s ↦ CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
        (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) (η s) (η s))) =
        fun s ↦ CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (mulR (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η s))
            (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η s))) := by
      ext s n
      simp only [mulR, LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
        CircleSobolev.coeff_inclusion, conformalMul, coeff_sobolevMul_apply]
    rw [hfn]
    have hbil := (mulR.hasFDerivAt.comp_hasDerivAt t hdη).clm_apply hdη
    have hinc := ((CircleSobolev.inclusion (E := ℂ)
      (by norm_num : (0 : ℝ) ≤ 1)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hbil
    refine hinc.congr_deriv ?_
    refine CircleSobolev.ext (funext fun n ↦ ?_)
    have hcomm : mulR ηt η₁ = mulR η₁ ηt := conformalMul_comm ηt η₁
    change ((CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1))
        (mulR ηt η₁ + mulR η₁ ηt)).coeff n = _
    rw [hcomm, ← two_smul ℝ (mulR η₁ ηt)]
    rfl
  have hd_xu := hasDerivAt_conformalXu0 hdh hh hdη
  have hd_H2 := hasDerivAt_fpRe0 hd_etaSq hd_xu
  have hd_H := hd_H1.sub hd_H2
  refine hd_H.congr_deriv ?_
  have hsym_H1 : (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (ξ t))
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
        (CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1) (opTh (h t) ξt)))).re =
      (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ξt)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (opTh (h t) ξu))).re := by
    have h1 : (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (ξ t))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
          (CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1)
            (opTh (h t) ξt)))).re =
        -(fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ξu)
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (opTh (h t) ξt))).re := by
      have hsk := re_fp_deriv_skew ξ₁ (opTh (h t) ξt)
      have hL : (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (ξ t))
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
            (CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1)
              (opTh (h t) ξt)))).re =
          (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ξ₁)
            (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
              (CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1)
                (opTh (h t) ξt)))).re := by
        congr 1; simp only [ξ₁, fourierPairing_def, CircleSobolev.coeff_inclusion]
      have hR : (fourierPairing
          (CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1) ξ₁)
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (opTh (h t) ξt))).re =
          (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ξu)
            (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (opTh (h t) ξt))).re := by
        congr 1
        simp only [ξ₁, ξu, fourierPairing_def, CircleSobolev.coeff_inclusion,
          CircleSobolev.coeff_derivative]
      rw [hL, hsk, hR]
    rw [h1, ← fpRe_opTh_skew ξu ξt, fpRe_symm11]
  have hd_eta2_xt : (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
        (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) (η t) (η t)))
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
        (CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1) xt))).re =
      -2 * h' * (fourierPairing
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (conformalMul η₁ ηu))
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
            (opDhThInv (h t) η₁))).re +
      2 * (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ηt)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
          (opThInv (h t) (conformalMul η₁ ηu)))).re := by
    have hsk := re_fp_deriv_skew (conformalMul η₁ η₁) xt
    have hder_sq : CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1)
          (conformalMul η₁ η₁) =
        CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ((2 : ℝ) • conformalMul η₁ ηu) := by
      have hd := derivative_sobolevMul (ht := (by norm_num : (1 / 2 : ℝ) < 1))
        (h := (by norm_num : (1 : ℝ) + 1 ≤ 2)) (η t) (η t)
      have heq_l : CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1)
            (conformalMul η₁ η₁) =
          CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
            (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2)
              (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) (η t) (η t))) := by
        refine CircleSobolev.ext (funext fun n ↦ ?_)
        simp only [CircleSobolev.coeff_derivative, CircleSobolev.coeff_inclusion, conformalMul,
          coeff_sobolevMul_apply, η₁]
      rw [heq_l, hd, sobolevMul_comm _ ηu η₁, two_smul ℝ]
      rfl
    have heq_l : (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
        (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) (η t) (η t)))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
          (CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1) xt))).re =
        (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (conformalMul η₁ η₁))
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
            (CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1) xt))).re := by
      congr 1; simp only [fourierPairing_def, CircleSobolev.coeff_inclusion, conformalMul, η₁,
        coeff_sobolevMul_apply]
    rw [heq_l, hsk, hder_sq]
    have hsm : (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          ((2 : ℝ) • conformalMul η₁ ηu))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) xt)).re =
        2 * (fourierPairing
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (conformalMul η₁ ηu))
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) xt)).re := by
      rw [ContinuousLinearMap.map_smul_of_tower, fpRe_rsmul_left]
    rw [hsm]
    dsimp [xt, conformalXt]
    rw [map_add, ContinuousLinearMap.map_smul_of_tower, fpRe_add_right, fpRe_rsmul_right]
    have hinv : (fourierPairing
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (conformalMul η₁ ηu))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (opThInv (h t) ηt))).re =
        -(fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ηt)
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
            (opThInv (h t) (conformalMul η₁ ηu)))).re := by
      rw [fpRe_symm11, fpRe_opThInv_skew]
    rw [hinv]; simp only [η₁]; ring
  have hp1_pair : (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ξt)
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (opTh (h t) ξu))).re =
      (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (conformalMul ξt ηu))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) xt)).re -
      (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (conformalMul ξt ηt))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) xu)).re := by
    have he1' : opTh (h t) ξu = conformalMul ηu xt - conformalMul ηt xu := by
      calc opTh (h t) ξu = (conformalMul ηt xu - conformalMul ηu xt + opTh (h t) ξu) +
            (conformalMul ηu xt - conformalMul ηt xu) := by abel
        _ = 0 + _ := by rw [he1]
        _ = _ := zero_add _
    rw [he1', map_sub, fpRe_sub_right, fpRe_mul11_left hηur, fpRe_mul11_left hηtr]
  have hp2_pair : (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ηt)
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
        (conformalMul η₁ xu + opThInv (h t) (conformalMul η₁ ηu)))).re =
      -(fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (conformalMul ξt ηt))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) xu)).re +
      (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (conformalMul ξu ηt))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) xt)).re +
      (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
        (conformalMul ξt ηu - conformalMul ξu ηt))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (opThInv (h t) ηt))).re := by
    have he2' : conformalMul η₁ xu + opThInv (h t) (conformalMul η₁ ηu) =
        -conformalMul ξt xu + conformalMul ξu xt -
          opThInv (h t) (conformalMul ξt ηu - conformalMul ξu ηt) := by
      have hsplit : opThInv (h t) (conformalMul ξt ηu - conformalMul ξu ηt + conformalMul η₁ ηu) =
          opThInv (h t) (conformalMul ξt ηu - conformalMul ξu ηt) +
            opThInv (h t) (conformalMul η₁ ηu) := map_add _ _ _
      rw [hsplit] at he2
      calc conformalMul η₁ xu + opThInv (h t) (conformalMul η₁ ηu)
          = (conformalMul ξt xu - conformalMul ξu xt + conformalMul η₁ xu +
              (opThInv (h t) (conformalMul ξt ηu - conformalMul ξu ηt) +
                opThInv (h t) (conformalMul η₁ ηu))) +
            (-conformalMul ξt xu + conformalMul ξu xt -
              opThInv (h t) (conformalMul ξt ηu - conformalMul ξu ηt)) := by abel
        _ = 0 + _ := by rw [he2]
        _ = _ := zero_add _
    rw [he2', map_sub, map_add, map_neg, fpRe_sub_right, fpRe_add_right, fpRe_neg_right,
      fpRe_mul11_left hξtr, conformalMul_comm ηt ξt, fpRe_mul11_left hξur, conformalMul_comm ηt ξu]
    have hsk : (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ηt)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
          (opThInv (h t) (conformalMul ξt ηu - conformalMul ξu ηt)))).re =
        -(fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
            (conformalMul ξt ηu - conformalMul ξu ηt))
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (opThInv (h t) ηt))).re := by
      rw [fpRe_symm11, fpRe_opThInv_skew]
    rw [hsk]; ring
  have hinv_comp : (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
      (conformalMul ξt ηu - conformalMul ξu ηt + conformalMul η₁ ηu))
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (opDhThInv (h t) η₁))).re =
      (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
        (opThInv (h t) (conformalMul ξt ηu - conformalMul ξu ηt + conformalMul η₁ ηu)))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
          (opDhTh (h t) (opThInv (h t) η₁)))).re := by
    rw [opDhThInv_eq_neg_comp hh, map_neg, fpRe_neg_right, fpRe_opThInv_skew]
  have h1_lhs : (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ξt)
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
        (opTh (h t) (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) (ξ t))))).re =
      (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ξt)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (opTh (h t) ξu))).re := rfl
  have h1_rhs : (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (ξ t))
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (h' • opDhTh (h t) ξu) +
        CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
          (CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1)
            (opTh (h t) ξt)))).re =
      h' * (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (ξ t))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (opDhTh (h t) ξu))).re +
      (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ξt)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (opTh (h t) ξu))).re := by
    rw [fpRe_add_right, ContinuousLinearMap.map_smul_of_tower, fpRe_rsmul_right, hsym_H1]
  have h2_lhs : (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
      ((2 : ℝ) • conformalMul η₁ ηt))
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) xu)).re =
      2 * (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ηt)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (conformalMul η₁ xu))).re := by
    rw [ContinuousLinearMap.map_smul_of_tower, fpRe_rsmul_left, conformalMul_comm η₁ ηt,
      ← fpRe_mul11_left hη₁r]
  have hxt_diff : (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
      (conformalMul ξt ηu - conformalMul ξu ηt))
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) xt)).re -
      (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
        (conformalMul ξt ηu - conformalMul ξu ηt))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (opThInv (h t) ηt))).re =
      h' * (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
        (conformalMul ξt ηu - conformalMul ξu ηt))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (opDhThInv (h t) η₁))).re := by
    rw [← fpRe_sub_right]
    have hsub_xt : CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) xt -
        CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (opThInv (h t) ηt) =
        h' • CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (opDhThInv (h t) η₁) := by
      dsimp [xt, conformalXt]
      rw [map_add, ContinuousLinearMap.map_smul_of_tower]; abel
    rw [hsub_xt, fpRe_rsmul_right]
  have hsplit_xu : (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ηt)
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
        (conformalMul η₁ xu + opThInv (h t) (conformalMul η₁ ηu)))).re =
      (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ηt)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (conformalMul η₁ xu))).re +
      (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ηt)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
          (opThInv (h t) (conformalMul η₁ ηu)))).re := by
    rw [map_add, fpRe_add_right]
  have hsplit_diff : (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
      (conformalMul ξt ηu - conformalMul ξu ηt))
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) xt)).re =
      (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (conformalMul ξt ηu))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) xt)).re -
      (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (conformalMul ξu ηt))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) xt)).re := by
    rw [map_sub, fpRe_sub_left]
  have hsplit_inv : (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
      (conformalMul ξt ηu - conformalMul ξu ηt + conformalMul η₁ ηu))
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (opDhThInv (h t) η₁))).re =
      (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
        (conformalMul ξt ηu - conformalMul ξu ηt))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (opDhThInv (h t) η₁))).re +
      (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (conformalMul η₁ ηu))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (opDhThInv (h t) η₁))).re := by
    rw [map_add, fpRe_add_left]
  have hdc_eq : depthConstraintVal (h t) ξt ηt (ξ t) (η t) =
      (1 / 2 : ℝ) * (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (ξ t))
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (opDhTh (h t) ξu))).re +
        (fourierPairing
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
            (opThInv (h t) (conformalMul ξt ηu - conformalMul ξu ηt + conformalMul η₁ ηu)))
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
            (opDhTh (h t) (opThInv (h t) η₁)))).re := by
    dsimp only [depthConstraintVal, ξu, ηu, η₁]
  have hgrp : 2 * (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ηt)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (conformalMul η₁ xu))).re +
      (-2 * h' * (fourierPairing
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (conformalMul η₁ ηu))
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (opDhThInv (h t) η₁))).re +
        2 * (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) ηt)
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
            (opThInv (h t) (conformalMul η₁ ηu)))).re) =
      2 * (-(fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
            (conformalMul ξt ηt))
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) xu)).re +
        (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
            (conformalMul ξu ηt))
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) xt)).re +
        (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
            (conformalMul ξt ηu - conformalMul ξu ηt))
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (opThInv (h t) ηt))).re) -
      2 * h' * (fourierPairing
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (conformalMul η₁ ηu))
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (opDhThInv (h t) η₁))).re := by
    rw [← hp2_pair, hsplit_xu]; ring
  have hdiff_2 : 2 * ((fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (conformalMul ξt ηu))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) xt)).re -
      (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (conformalMul ξu ηt))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) xt)).re -
      (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (conformalMul ξt ηu - conformalMul ξu ηt))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (opThInv (h t) ηt))).re) =
      2 * h' * (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (conformalMul ξt ηu - conformalMul ξu ηt))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (opDhThInv (h t) η₁))).re := by
    rw [← hsplit_diff, hxt_diff]; ring
  have h2_total : 2 * h' * (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (conformalMul ξt ηu - conformalMul ξu ηt))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (opDhThInv (h t) η₁))).re +
      2 * h' * (fourierPairing
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (conformalMul η₁ ηu))
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (opDhThInv (h t) η₁))).re =
      2 * h' * (fourierPairing
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (opThInv (h t) (conformalMul ξt ηu - conformalMul ξu ηt + conformalMul η₁ ηu)))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
          (opDhTh (h t) (opThInv (h t) η₁)))).re := by
    rw [← mul_add, ← hsplit_inv, hinv_comp]
  rw [h1_lhs, h1_rhs, h2_lhs, hd_eta2_xt, hdc_eq, hp1_pair, hgrp]
  linarith [hdiff_2, h2_total]

/-- Conservation of Hamiltonian energy $H(\xi, \eta)$ along solutions of (`time-Bab-eq`) under
the depth constraint (`add-constraints-last`, eqs. 1214–1233). Conversely, when $h'(t) \ne 0$,
$\frac{d}{dt} H(\xi, \eta) = 0$ implies the depth constraint. -/
theorem conformalHamiltonian_deriv_eq_zero_iff {h : ℝ → ℝ} {ξ η : ℝ → CircleSobolev 2 ℂ}
    (hs : SatisfiesConformalEulerSystem h ξ η) (t : ℝ) :
    (SatisfiesDepthConstraint h ξ η t →
      deriv (fun s ↦ conformalHamiltonian (h s) (ξ s) (η s)) t = 0) ∧
    (deriv h t ≠ 0 → deriv (fun s ↦ conformalHamiltonian (h s) (ξ s) (η s)) t = 0 →
      SatisfiesDepthConstraint h ξ η t) := by
  obtain ⟨h', ξt, ηt, hdh, hdξ, hdη, hdH⟩ := hasDerivAt_conformalHamiltonian hs t
  refine ⟨fun hc ↦ ?_, fun hne hder h'' ξt' ηt' hdh' hdξ' hdη' ↦ ?_⟩
  · rw [hdH.deriv, hc h' ξt ηt hdh hdξ hdη, mul_zero]
  · rw [hdH.deriv] at hder
    have hξ' : ξt' = ξt := hdξ'.unique hdξ
    have hη' : ηt' = ηt := hdη'.unique hdη
    rw [hξ', hη']
    have hne' : h' ≠ 0 := by rwa [← hdh.deriv]
    exact (mul_eq_zero.mp hder).resolve_left (mul_ne_zero two_ne_zero hne')

end Papers.arxiv_2406_06722
