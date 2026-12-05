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

public import PaperLib.Analysis.Sobolev.SharpStability.TalentiTangentModes
public import Papers.arxiv_2411_07951.SobolevCarriers

/-!
# Standard Yamabe Bubble, Scaled Bubbles, and Linearized Kernel Modes

Canonical Talenti bubble `U`, translated/dilated bubbles `U_{δ,ξ}`, and linearized Yamabe kernel
modes `Z^{(ℓ)}` (`ℓ = 0, 1, 2, 3`) and `Z^{(0)}_{δ,ξ}` in `\dot{H}^1(ℝ³)` for
Fernández–Medina–Pistoia (*Blowing-up solutions to competitive critical systems in dimension 3*,
`arXiv:2411.07951`).

## Main declarations

* `Papers.arxiv_2411_07951.U`, `U_D1p0`, `inner_U_D1p0`, `integral_U_pow_six_eq_norm_sq`,
  `integral_U_pow_six`:
  standard Yamabe bubble `U(x) = 3^{1/4} (1 + |x|²)^{-1/2}` and its weak Yamabe PDE identity.
* `bubble`, `bubbleD1p0`, `bubble_eq_sqrt_div`, `norm_bubbleD1p0`, `embVal_bubbleD1p0_ae`,
  `memLp_bubble`:
  scaled and translated Talenti bubbles `U_{δ,ξ}`.
* `Z0`, `Z0_D1p0`, `Ztrans`, `Ztrans_D1p0`, `Z0Bubble`, `Z0BubbleD1p0`:
  linearized Yamabe dilation and translation kernel modes in `\dot{H}^1(ℝ³)`.

## Source correspondence

* `FMP-2025-09-17.tex` (`arXiv:2411.07951`):
  * `\eqref{E.bubbleIntro}`, `\eqref{bub}`, `\eqref{E.bubble}`, `\eqref{E.bubbleDeltaXi}`:
    `U`, `bubble`, `U_D1p0`, `bubbleD1p0`.
  * `\eqref{E.kernelYamabe}`, `\eqref{E.Z}`:
    `Z0`, `Ztrans`, `Z0Bubble`, `Z0_D1p0`, `Ztrans_D1p0`, `Z0BubbleD1p0`.

## Formalization Notes

None in this module (shared bubble and kernel mode definitions; see `SymmetryAndProjections.lean`
and `Errata.lean` for `\eqref{E.Kk}`, `\ref{T.mainResultIntro}`, and `\ref{P.reduction3}`).
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Real Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_07951

private lemma one_lt_two_b : (1 : ℝ) < 2 := by norm_num

private lemma dim_three_gt_two_b : (2 : ℝ) < (3 : ℕ) := by norm_num

private lemma ofReal_two_eq : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num

private lemma fact_one_le_six_b :
    Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)) :=
  ⟨TauCeti.one_le_of_inv_add_eq_inv inv_sobolevConjugate_three⟩

private lemma ae_vol_of_top_b {P : EuclideanSpace ℝ (Fin 3) → Prop}
    (h : ∀ᵐ x ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
      (⊤ : Opens (EuclideanSpace ℝ (Fin 3)))), P x) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))), P x := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

private lemma setIntegral_top_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanSpace ℝ (Fin 3) → F) :
    ∫ x in (⊤ : Opens (EuclideanSpace ℝ (Fin 3))), f x = ∫ x, f x := by
  rw [Opens.coe_top, setIntegral_univ]

private def d1p0Cast {p q : ℝ≥0∞} (hpq : p = q) [hp : Fact (1 ≤ p)] [hq : Fact (1 ≤ q)] :
    TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ p ≃ₗᵢ[ℝ]
      TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ q := by
  subst hpq
  have : hp = hq := Subsingleton.elim _ _
  subst this
  exact LinearIsometryEquiv.refl ℝ _

private lemma d1p0Cast_apply_sobolevEmbeddingL {p q pstar : ℝ≥0∞} (hpq : p = q)
    [hp : Fact (1 ≤ p)] [hq : Fact (1 ≤ q)]
    (hexp_p : pstar⁻¹ + (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞)⁻¹ = p⁻¹)
    (hexp_q : pstar⁻¹ + (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞)⁻¹ = q⁻¹)
    (u : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ p) :
    TauCeti.D1p0.sobolevEmbeddingL hexp_q (d1p0Cast hpq u) =
      TauCeti.D1p0.sobolevEmbeddingL hexp_p u := by
  subst hpq
  have : hp = hq := Subsingleton.elim _ _
  subst this
  rfl

private lemma coe_d1p0Cast_apply {p q : ℝ≥0∞} (hpq : p = q)
    [hp : Fact (1 ≤ p)] [hq : Fact (1 ≤ q)]
    (u : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ p)
    (y : EuclideanSpace ℝ (Fin 3)) :
    ((d1p0Cast hpq u : Lp (EuclideanSpace ℝ (Fin 3)) q
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin 3))))) :
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) y =
    ((u : Lp (EuclideanSpace ℝ (Fin 3)) p
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin 3))))) :
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) y := by
  subst hpq
  have : hp = hq := Subsingleton.elim _ _
  subst this
  rfl

/-- Standard Yamabe bubble `U(x) = 3^{1/4} (1 + |x|²)^{-1/2}` on `ℝ³`. -/
def U (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (3 : ℝ) ^ (1 / 4 : ℝ) * (1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ))

/-- Unfolding lemma for `U`. -/
theorem U_def (x : EuclideanSpace ℝ (Fin 3)) :
    U x = (3 : ℝ) ^ (1 / 4 : ℝ) * (1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by rfl

/-- Exact scaling relation `U x = S_{3,2}^{-1/2} * TalentiProfile_{3,2}(x)`. -/
theorem U_eq_sharpSobolevConst_mul_talentiProfile (x : EuclideanSpace ℝ (Fin 3)) :
    U x = TauCeti.sharpSobolevConst 3 2 ^ (-(1 / 2 : ℝ)) * TauCeti.talentiProfile 2 x := by
  have hS : 0 < TauCeti.sharpSobolevConst 3 2 :=
    TauCeti.sharpSobolevConst_pos one_lt_two_b dim_three_gt_two_b
  have hκ : 0 < TauCeti.talentiNormConst 3 2 :=
    TauCeti.talentiNormConst_pos one_lt_two_b dim_three_gt_two_b
  have hrel := TauCeti.sharpSobolevConst_rpow_mul_normConst_rpow (n := 3) (p := 2)
    one_lt_two_b dim_three_gt_two_b
  have hsc : TauCeti.sobolevConjugate 3 2 = 6 := by
    rw [TauCeti.sobolevConjugate_def]; norm_num
  rw [hsc] at hrel
  norm_num at hrel
  have h4 : TauCeti.sharpSobolevConst 3 2 ^ 2 =
      (3 : ℝ)⁻¹ * TauCeti.talentiNormConst 3 2 ^ 4 := by
    have hκ6 : TauCeti.talentiNormConst 3 2 ^ 6 =
        TauCeti.talentiNormConst 3 2 ^ 2 * TauCeti.talentiNormConst 3 2 ^ 4 := by ring
    have hκ2_ne : TauCeti.talentiNormConst 3 2 ^ 2 ≠ 0 := (pow_ne_zero 2 hκ.ne')
    have hrel' : TauCeti.sharpSobolevConst 3 2 ^ 2 * TauCeti.talentiNormConst 3 2 ^ 2 =
        ((3 : ℝ)⁻¹ * TauCeti.talentiNormConst 3 2 ^ 4) * TauCeti.talentiNormConst 3 2 ^ 2 := by
      rw [hrel, hκ6]; ring
    exact mul_right_cancel₀ hκ2_ne hrel'
  have hSκ : TauCeti.sharpSobolevConst 3 2 ^ (-(1 / 2 : ℝ)) * TauCeti.talentiNormConst 3 2 =
      (3 : ℝ) ^ (1 / 4 : ℝ) := by
    have hpos_lhs : 0 < TauCeti.sharpSobolevConst 3 2 ^ (-(1 / 2 : ℝ)) *
        TauCeti.talentiNormConst 3 2 := by positivity
    rw [← Real.rpow_left_inj hpos_lhs.le (by positivity) (by norm_num : (4 : ℝ) ≠ 0)]
    have hS4 : (TauCeti.sharpSobolevConst 3 2 ^ (-(1 / 2 : ℝ))) ^ (4 : ℝ) =
        (TauCeti.sharpSobolevConst 3 2 ^ 2)⁻¹ := by
      rw [← Real.rpow_mul hS.le, show -(1 / 2 : ℝ) * 4 = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hS.le, Real.rpow_natCast]
    have hκ4 : TauCeti.talentiNormConst 3 2 ^ (4 : ℝ) = TauCeti.talentiNormConst 3 2 ^ (4 : ℕ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [Real.mul_rpow (Real.rpow_nonneg hS.le _) hκ.le, hS4, hκ4, h4,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), show (1 / 4 : ℝ) * 4 = 1 by norm_num,
      Real.rpow_one]
    have hκ4_pos : 0 < TauCeti.talentiNormConst 3 2 ^ 4 := pow_pos hκ 4
    field_simp [hκ4_pos.ne']
  rw [TauCeti.talentiProfile_def, TauCeti.talentiRaw_def, ← mul_assoc, hSκ, U_def]
  have hexp1 : ((2 : ℝ) / (2 - 1)) = 2 := by norm_num
  have hexp2 : -(((3 : ℕ) : ℝ) - 2) / 2 = -(1 / 2 : ℝ) := by norm_num
  rw [hexp1, hexp2, Real.rpow_two]

/-- Strict positivity `0 < U x`. -/
theorem U_pos (x : EuclideanSpace ℝ (Fin 3)) : 0 < U x := by
  rw [U_def]; positivity

/-- Nonnegativity `0 ≤ U x`. -/
theorem U_nonneg (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ U x := (U_pos x).le

/-- Upper bound `U x ≤ 3^{1/4}`. -/
theorem U_le (x : EuclideanSpace ℝ (Fin 3)) : U x ≤ (3 : ℝ) ^ (1 / 4 : ℝ) := by
  rw [U_def]
  exact mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖x‖]) (by norm_num))

/-- `U` is `C^∞`. -/
theorem contDiff_U : ContDiff ℝ (⊤ : ℕ∞) U := by
  have hbase : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 3) ↦ 1 + ‖x‖ ^ 2) :=
    contDiff_const.add (contDiff_id.norm_sq ℝ)
  exact contDiff_const.mul (contDiff_iff_contDiffAt.mpr fun x ↦
    (hbase.contDiffAt (x := x)).rpow_const_of_ne (by positivity))

/-- `U` lies in `L⁶(ℝ³)`. -/
theorem memLp_U : MemLp U 6 volume := by
  have h : U = fun x ↦ TauCeti.sharpSobolevConst 3 2 ^ (-(1 / 2 : ℝ)) *
      TauCeti.talentiProfile 2 x := funext U_eq_sharpSobolevConst_mul_talentiProfile
  have hm := (TauCeti.memLp_talentiProfile (n := 3) one_lt_two_b dim_three_gt_two_b).const_mul
    (TauCeti.sharpSobolevConst 3 2 ^ (-(1 / 2 : ℝ)))
  have hsc : TauCeti.sobolevConjugate 3 2 = 6 := by
    rw [TauCeti.sobolevConjugate_def]; norm_num
  rw [hsc, ENNReal.ofReal_ofNat] at hm
  rwa [h]

/-- `U` inside `\dot{H}^1(ℝ³)`. -/
def U_D1p0 : DotH1 :=
  let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal 2) :=
    ⟨TauCeti.one_le_ofReal_of_one_lt one_lt_two_b⟩
  TauCeti.sharpSobolevConst 3 2 ^ (-(1 / 2 : ℝ)) •
    d1p0Cast ofReal_two_eq (TauCeti.talentiProfileD1p0 3 2)

private lemma U_D1p0_eq :
    let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal 2) :=
      ⟨TauCeti.one_le_ofReal_of_one_lt one_lt_two_b⟩
    U_D1p0 = TauCeti.sharpSobolevConst 3 2 ^ (-(1 / 2 : ℝ)) •
      d1p0Cast ofReal_two_eq (TauCeti.talentiProfileD1p0 3 2) := by rfl

/-- `embVal U_D1p0 =ᵐ U`. -/
theorem embVal_U_D1p0_ae : embVal U_D1p0 =ᵐ[volume] U := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal 2) :=
    ⟨TauCeti.one_le_ofReal_of_one_lt one_lt_two_b⟩
  have h1 := embVal_smul_ae (TauCeti.sharpSobolevConst 3 2 ^ (-(1 / 2 : ℝ)))
    (d1p0Cast ofReal_two_eq (TauCeti.talentiProfileD1p0 3 2))
  have h2 := TauCeti.sobolevEmbeddingL_talentiProfileD1p0_ae (n := 3) (p := 2)
    one_lt_two_b dim_three_gt_two_b
  have heq : embVal (d1p0Cast ofReal_two_eq (TauCeti.talentiProfileD1p0 3 2)) =
      (TauCeti.D1p0.sobolevEmbeddingL
        (TauCeti.sobolevConjugate_inv_add_finrank_inv_of_pos two_pos dim_three_gt_two_b)
        (TauCeti.talentiProfileD1p0 3 2) : EuclideanSpace ℝ (Fin 3) → ℝ) := by
    rw [embVal_def, emb6_def, d1p0Cast_apply_sobolevEmbeddingL]
  filter_upwards [h1, h2] with x hx1 hx2
  rw [U_D1p0_eq, hx1, heq, hx2, U_eq_sharpSobolevConst_mul_talentiProfile]

/-- Weak Yamabe PDE for `U_D1p0`: `⟪U_D1p0, v⟫ = ∫ U⁵ * embVal v`. -/
theorem inner_U_D1p0 (v : DotH1) :
    ⟪U_D1p0, v⟫_ℝ = ∫ x : EuclideanSpace ℝ (Fin 3), U x ^ 5 * embVal v x := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal 2) :=
    ⟨TauCeti.one_le_ofReal_of_one_lt one_lt_two_b⟩
  have hS : 0 < TauCeti.sharpSobolevConst 3 2 :=
    TauCeti.sharpSobolevConst_pos one_lt_two_b dim_three_gt_two_b
  let v_r := (d1p0Cast ofReal_two_eq).symm v
  have hel := (TauCeti.talenti_eulerLagrange_d1p0 (n := 3) (p := 2)
    one_lt_two_b dim_three_gt_two_b v_r).2.2
  simp_rw [TauCeti.PDE.pLaplaceVec_two] at hel
  have hinner : ⟪d1p0Cast ofReal_two_eq (TauCeti.talentiProfileD1p0 3 2), v⟫_ℝ =
      ∫ y : EuclideanSpace ℝ (Fin 3),
        ⟪gradient (TauCeti.talentiProfile 2) y,
          ((v_r : Lp (EuclideanSpace ℝ (Fin 3)) (ENNReal.ofReal 2)
            ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
              (⊤ : Opens (EuclideanSpace ℝ (Fin 3))))) :
            EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) y⟫_ℝ := by
    rw [TauCeti.D1p0.inner_def, setIntegral_top_eq]
    refine integral_congr_ae
      ((TauCeti.coe_talentiProfileD1p0_ae (n := 3) (p := 2)
        one_lt_two_b dim_three_gt_two_b).mono fun y hy ↦ ?_)
    dsimp only
    have hv : v = d1p0Cast ofReal_two_eq v_r := (LinearIsometryEquiv.apply_symm_apply _ v).symm
    conv_lhs => rw [hv, coe_d1p0Cast_apply]
    rw [coe_d1p0Cast_apply ofReal_two_eq, hy]
  have hemb_vr : (TauCeti.D1p0.sobolevEmbeddingL
        (TauCeti.sobolevConjugate_inv_add_finrank_inv_of_pos two_pos dim_three_gt_two_b) v_r :
        EuclideanSpace ℝ (Fin 3) → ℝ) = embVal v := by
    rw [← d1p0Cast_apply_sobolevEmbeddingL ofReal_two_eq _ inv_sobolevConjugate_three]
    simp only [v_r, LinearIsometryEquiv.apply_symm_apply, embVal_def, emb6_def]
  have hsc : TauCeti.sobolevConjugate 3 2 = 6 := by
    rw [TauCeti.sobolevConjugate_def]; norm_num
  rw [U_D1p0_eq, real_inner_smul_left, hinner, hel, hemb_vr,
    ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [U_eq_sharpSobolevConst_mul_talentiProfile, mul_pow]
  have hS5 : TauCeti.sharpSobolevConst 3 2 ^ (-(1 / 2 : ℝ)) *
      TauCeti.sharpSobolevConst 3 2 ^ (-2 : ℝ) =
      (TauCeti.sharpSobolevConst 3 2 ^ (-(1 / 2 : ℝ))) ^ 5 := by
    rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul hS.le, ← Real.rpow_add hS]; norm_num
  have hT5 : TauCeti.talentiProfile 2 x ^ (TauCeti.sobolevConjugate 3 2 - 1) =
      TauCeti.talentiProfile 2 x ^ 5 := by
    rw [hsc, show (6 : ℝ) - 1 = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hT5]
  linear_combination hS5 * TauCeti.talentiProfile 2 x ^ 5 * embVal v x

/-- Exact energy `∫ U⁶ = ‖U_D1p0‖²`. -/
theorem integral_U_pow_six_eq_norm_sq :
    ∫ x : EuclideanSpace ℝ (Fin 3), U x ^ (6 : ℝ) = ‖U_D1p0‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_U_D1p0]
  refine integral_congr_ae (embVal_U_D1p0_ae.mono fun x hx ↦ ?_)
  dsimp only
  rw [hx, show (6 : ℝ) = (5 : ℕ) + 1 by norm_num, Real.rpow_add (U_pos x),
    Real.rpow_natCast, Real.rpow_one]

/-- Exact value `∫ U⁶ = S_{3,2}^{-3}`. -/
theorem integral_U_pow_six :
    ∫ x : EuclideanSpace ℝ (Fin 3), U x ^ (6 : ℝ) = TauCeti.sharpSobolevConst 3 2 ^ (-3 : ℝ) := by
  have hS : 0 < TauCeti.sharpSobolevConst 3 2 :=
    TauCeti.sharpSobolevConst_pos one_lt_two_b dim_three_gt_two_b
  have h1 := TauCeti.integral_talentiProfile_rpow_sobolevConjugate (n := 3) (p := 2)
    one_lt_two_b dim_three_gt_two_b
  have hsc : TauCeti.sobolevConjugate 3 2 = 6 := by
    rw [TauCeti.sobolevConjugate_def]; norm_num
  rw [hsc] at h1
  have hcongr : ∫ x : EuclideanSpace ℝ (Fin 3), U x ^ (6 : ℝ) =
      TauCeti.sharpSobolevConst 3 2 ^ (-3 : ℝ) *
        ∫ x : EuclideanSpace ℝ (Fin 3), TauCeti.talentiProfile 2 x ^ (6 : ℝ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [U_eq_sharpSobolevConst_mul_talentiProfile,
      Real.mul_rpow (Real.rpow_nonneg hS.le _)
        (TauCeti.talentiProfile_nonneg one_lt_two_b dim_three_gt_two_b x),
      ← Real.rpow_mul hS.le]
    norm_num
  rw [hcongr, h1, mul_one]

/-- Scaled and translated Talenti bubble `U_{δ,ξ}(x) = δ^{-1/2} U(δ⁻¹ • (x - ξ))`. -/
def bubble (delta : ℝ) (xi x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  delta ^ (-(1 / 2 : ℝ)) * U (delta⁻¹ • (x - xi))

/-- Unfolding lemma for `bubble`. -/
theorem bubble_def (delta : ℝ) (xi x : EuclideanSpace ℝ (Fin 3)) :
    bubble delta xi x = delta ^ (-(1 / 2 : ℝ)) * U (delta⁻¹ • (x - xi)) := by rfl

/-- Explicit rational formula `U_{δ,ξ}(x) = 3^{1/4} √δ / (δ² + |x - ξ|²)^{1/2}` for `δ > 0`. -/
theorem bubble_eq_sqrt_div {delta : ℝ} (hd : 0 < delta) (xi x : EuclideanSpace ℝ (Fin 3)) :
    bubble delta xi x =
      (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt delta *
        (delta ^ 2 + ‖x - xi‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
  have hpos : 0 < delta ^ 2 + ‖x - xi‖ ^ 2 := by positivity
  rw [bubble_def, U_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), mul_pow,
    show 1 + (delta⁻¹) ^ 2 * ‖x - xi‖ ^ 2 = (delta ^ 2 + ‖x - xi‖ ^ 2) * (delta ^ 2)⁻¹ by
      field_simp [hd.ne'],
    Real.mul_rpow hpos.le (inv_nonneg.mpr (sq_nonneg delta)), Real.sqrt_eq_rpow]
  have hpow : (delta ^ 2)⁻¹ ^ (-(1 / 2 : ℝ)) = delta := by
    rw [Real.inv_rpow (sq_nonneg delta), ← Real.rpow_natCast delta 2,
      ← Real.rpow_mul hd.le, show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num,
      Real.rpow_neg_one, inv_inv]
  have hds : delta ^ (-(1 / 2 : ℝ)) * delta = delta ^ (1 / 2 : ℝ) := by
    calc delta ^ (-(1 / 2 : ℝ)) * delta
        = delta ^ (-(1 / 2 : ℝ)) * delta ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = delta ^ (-(1 / 2 : ℝ) + 1) := (Real.rpow_add hd _ _).symm
      _ = delta ^ (1 / 2 : ℝ) := by norm_num
  rw [hpow]
  calc delta ^ (-(1 / 2 : ℝ)) * ((3 : ℝ) ^ (1 / 4 : ℝ) *
        ((delta ^ 2 + ‖x - xi‖ ^ 2) ^ (-(1 / 2 : ℝ)) * delta))
      = (3 : ℝ) ^ (1 / 4 : ℝ) * (delta ^ (-(1 / 2 : ℝ)) * delta) *
          (delta ^ 2 + ‖x - xi‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by ring
    _ = _ := by rw [hds]

/-- Strict positivity `0 < bubble delta xi x` for `delta > 0`. -/
theorem bubble_pos {delta : ℝ} (hd : 0 < delta) (xi x : EuclideanSpace ℝ (Fin 3)) :
    0 < bubble delta xi x := by
  rw [bubble_def]; exact mul_pos (Real.rpow_pos_of_pos hd _) (U_pos _)

/-- Nonnegativity `0 ≤ bubble delta xi x` for `0 ≤ delta`. -/
theorem bubble_nonneg {delta : ℝ} (hd : 0 ≤ delta) (xi x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ bubble delta xi x := by
  rw [bubble_def]; exact mul_nonneg (Real.rpow_nonneg hd _) (U_nonneg _)

/-- Scaled and translated Talenti bubble inside `\dot{H}^1(ℝ³)` for `delta > 0`. -/
def bubbleD1p0 (delta : ℝ) (xi : EuclideanSpace ℝ (Fin 3)) : DotH1 :=
  if hd : 0 < delta then
    TauCeti.D1p0.translate volume 2 (-xi) (TauCeti.D1p0.dilate volume 2 delta hd U_D1p0)
  else 0

/-- Unfolding lemma for `bubbleD1p0`. -/
theorem bubbleD1p0_def (delta : ℝ) (xi : EuclideanSpace ℝ (Fin 3)) :
    bubbleD1p0 delta xi =
      if hd : 0 < delta then
        TauCeti.D1p0.translate volume 2 (-xi) (TauCeti.D1p0.dilate volume 2 delta hd U_D1p0)
      else 0 := by rfl

/-- `bubbleD1p0` at `delta > 0`. -/
@[simp]
theorem bubbleD1p0_of_pos {delta : ℝ} (hd : 0 < delta) (xi : EuclideanSpace ℝ (Fin 3)) :
    bubbleD1p0 delta xi =
      TauCeti.D1p0.translate volume 2 (-xi) (TauCeti.D1p0.dilate volume 2 delta hd U_D1p0) := by
  rw [bubbleD1p0_def]; split_ifs; rfl

/-- Norm invariance `‖bubbleD1p0 delta xi‖ = ‖U_D1p0‖` for `delta > 0`. -/
theorem norm_bubbleD1p0 {delta : ℝ} (hd : 0 < delta) (xi : EuclideanSpace ℝ (Fin 3)) :
    ‖bubbleD1p0 delta xi‖ = ‖U_D1p0‖ := by
  rw [bubbleD1p0_of_pos hd, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]

/-- `embVal (bubbleD1p0 delta xi) =ᵐ bubble delta xi` for `delta > 0`. -/
theorem embVal_bubbleD1p0_ae {delta : ℝ} (hd : 0 < delta) (xi : EuclideanSpace ℝ (Fin 3)) :
    embVal (bubbleD1p0 delta xi) =ᵐ[volume] bubble delta xi := by
  let nu : Measure (EuclideanSpace ℝ (Fin 3)) :=
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)))
  have hnu_haar : nu.IsAddHaarMeasure := by
    dsimp [nu]; rw [Measure.restrict_univ]; infer_instance
  let _ := fact_one_le_six_b
  let psE := ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)
  have hsc : TauCeti.sobolevConjugate 3 2 = 6 := by
    rw [TauCeti.sobolevConjugate_def]; norm_num
  rw [embVal_def, emb6_def, bubbleD1p0_of_pos hd,
    TauCeti.D1p0.sobolevEmbeddingL_translate ENNReal.ofReal_ne_top inv_sobolevConjugate_three,
    TauCeti.D1p0.sobolevEmbeddingL_dilate ENNReal.ofReal_ne_top inv_sobolevConjugate_three hd]
  set fU : Lp ℝ psE nu := TauCeti.D1p0.sobolevEmbeddingL inv_sobolevConjugate_three U_D1p0
  have hfU_ae : (fU : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume] U := by
    dsimp only [fU]
    rw [← emb6_def, ← embVal_def]
    exact embVal_U_D1p0_ae
  have hdil : ⇑(nu.dilateLp psE delta hd fU) =ᵐ[volume]
      fun x ↦ delta ^ (-(1 / 2 : ℝ)) * U (delta⁻¹ • x) := by
    have h1 := ae_vol_of_top_b (Measure.coeFn_dilateLp (μ := nu) hd fU)
    have h2 : (fun x : EuclideanSpace ℝ (Fin 3) ↦ fU (delta⁻¹ • x)) =ᵐ[volume]
        fun x ↦ U (delta⁻¹ • x) :=
      (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hd.ne')).ae_eq_comp hfU_ae
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, finrank_euclideanSpace_fin, ENNReal.toReal_ofReal (by rw [hsc]; norm_num), hsc,
      show -(((3 : ℕ) : ℝ) / 6) = -(1 / 2 : ℝ) by norm_num, smul_eq_mul]
    exact congrArg (delta ^ (-(1 / 2 : ℝ)) * ·) hx2
  set fdil := nu.dilateLp psE delta hd fU
  have htr : ⇑(nu.translateLp psE (-xi) fdil) =ᵐ[volume] fun x ↦ fdil (x + -xi) :=
    ae_vol_of_top_b (Measure.coeFn_translateLp (mu := nu) (-xi) fdil)
  have hcomp := (measurePreserving_add_right volume (-xi)).quasiMeasurePreserving.ae_eq_comp hdil
  filter_upwards [htr, hcomp] with x hx1 hx2
  simp only [Function.comp_apply] at hx2
  rw [hx1, hx2, ← sub_eq_add_neg, bubble_def]

/-- `bubble delta xi` lies in `L⁶(ℝ³)` for `delta > 0`. -/
theorem memLp_bubble {delta : ℝ} (hd : 0 < delta) (xi : EuclideanSpace ℝ (Fin 3)) :
    MemLp (bubble delta xi) 6 volume :=
  (memLp_embVal (bubbleD1p0 delta xi)).ae_eq (embVal_bubbleD1p0_ae hd xi)

/-- Linearized Yamabe dilation kernel mode
`Z^{(0)}(x) = 3^{1/4}(|x|² - 1) / (2(1 + |x|²)^{3/2})`. -/
def Z0 (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (3 : ℝ) ^ (1 / 4 : ℝ) * (‖x‖ ^ 2 - 1) / (2 * (1 + ‖x‖ ^ 2) ^ (3 / 2 : ℝ))

/-- Unfolding lemma for `Z0`. -/
theorem Z0_def (x : EuclideanSpace ℝ (Fin 3)) :
    Z0 x = (3 : ℝ) ^ (1 / 4 : ℝ) * (‖x‖ ^ 2 - 1) / (2 * (1 + ‖x‖ ^ 2) ^ (3 / 2 : ℝ)) := by rfl

/-- Exact scaling relation `Z0 x = -S_{3,2}^{-1/2} * TalentiDilMode_{3,2}(x)`. -/
theorem Z0_eq_talentiDilMode (x : EuclideanSpace ℝ (Fin 3)) :
    Z0 x = -TauCeti.sharpSobolevConst 3 2 ^ (-(1 / 2 : ℝ)) * TauCeti.talentiDilMode 2 x := by
  have hS : 0 < TauCeti.sharpSobolevConst 3 2 :=
    TauCeti.sharpSobolevConst_pos one_lt_two_b dim_three_gt_two_b
  have hU := U_eq_sharpSobolevConst_mul_talentiProfile x
  rw [U_def, TauCeti.talentiProfile_def, TauCeti.talentiRaw_def] at hU
  have hbase : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hSκ : TauCeti.sharpSobolevConst 3 2 ^ (-(1 / 2 : ℝ)) * TauCeti.talentiNormConst 3 2 =
      (3 : ℝ) ^ (1 / 4 : ℝ) := by
    have h0 := U_eq_sharpSobolevConst_mul_talentiProfile (0 : EuclideanSpace ℝ (Fin 3))
    rw [U_def, TauCeti.talentiProfile_zero one_lt_two_b] at h0
    simpa only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.one_rpow, mul_one] using h0.symm
  rw [TauCeti.talentiDilMode_def, TauCeti.talentiProfile_def, TauCeti.talentiRaw_def,
    TauCeti.talentiRadialDeriv_def, show (2 : ℝ) / (2 - 1) = 2 by norm_num,
    show (1 : ℝ) / (2 - 1) = 1 by norm_num, show ((3 : ℕ) - 2 : ℝ) / (2 - 1) = 1 by norm_num,
    show -(((3 : ℕ) : ℝ) - 2) / 2 = -(1 / 2 : ℝ) by norm_num,
    show -((3 : ℕ) : ℝ) / 2 = -(3 / 2 : ℝ) by norm_num,
    Real.rpow_one, Real.rpow_two,
    show (1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ)) =
      (1 + ‖x‖ ^ 2) * (1 + ‖x‖ ^ 2) ^ (-(3 / 2 : ℝ)) by
      conv_lhs => rw [show -(1 / 2 : ℝ) = 1 + -(3 / 2 : ℝ) by norm_num]
      rw [Real.rpow_add hbase, Real.rpow_one]]
  rw [Z0_def, ← hSκ, Real.rpow_neg hbase.le]
  field_simp [hS.ne', hbase.ne']
  ring

/-- Pointwise bound `|Z0 x| ≤ (1 / 2) * U x`. -/
theorem abs_Z0_le_half_U (x : EuclideanSpace ℝ (Fin 3)) : |Z0 x| ≤ (1 / 2 : ℝ) * U x := by
  have hbase : 0 < 1 + ‖x‖ ^ 2 := by positivity
  rw [Z0_def, U_def, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ (1 / 4 : ℝ)),
    abs_of_pos (by positivity : (0 : ℝ) < 2 * (1 + ‖x‖ ^ 2) ^ (3 / 2 : ℝ))]
  have hnum : |‖x‖ ^ 2 - 1| ≤ 1 + ‖x‖ ^ 2 := abs_le.mpr ⟨by linarith [sq_nonneg ‖x‖], by linarith⟩
  have hpow : (1 + ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2) ^ (3 / 2 : ℝ) =
      (1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
    conv_lhs => lhs; rw [← Real.rpow_one (1 + ‖x‖ ^ 2)]
    rw [← Real.rpow_sub hbase]; norm_num
  calc (3 : ℝ) ^ (1 / 4 : ℝ) * |‖x‖ ^ 2 - 1| / (2 * (1 + ‖x‖ ^ 2) ^ (3 / 2 : ℝ))
      ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * (1 + ‖x‖ ^ 2) / (2 * (1 + ‖x‖ ^ 2) ^ (3 / 2 : ℝ)) := by gcongr
    _ = (1 / 2 : ℝ) * ((3 : ℝ) ^ (1 / 4 : ℝ) *
          ((1 + ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2) ^ (3 / 2 : ℝ))) := by ring
    _ = _ := by rw [hpow]

/-- Pointwise bound `|Z0 x| ≤ U x`. -/
theorem abs_Z0_le_U (x : EuclideanSpace ℝ (Fin 3)) : |Z0 x| ≤ U x :=
  (abs_Z0_le_half_U x).trans (by linarith [U_nonneg x])

/-- `Z0` inside `\dot{H}^1(ℝ³)`. -/
def Z0_D1p0 : DotH1 :=
  -(TauCeti.sharpSobolevConst 3 2 ^ (-(1 / 2 : ℝ))) • Sobolev.talentiDilModeD1p0 3 (by omega)

/-- Unfolding lemma for `Z0_D1p0`. -/
theorem Z0_D1p0_def :
    Z0_D1p0 = -(TauCeti.sharpSobolevConst 3 2 ^ (-(1 / 2 : ℝ))) •
      Sobolev.talentiDilModeD1p0 3 (by omega) := by rfl

/-- `embVal Z0_D1p0 =ᵐ Z0`. -/
theorem embVal_Z0_D1p0_ae : embVal Z0_D1p0 =ᵐ[volume] Z0 := by
  have h1 := embVal_smul_ae (-(TauCeti.sharpSobolevConst 3 2 ^ (-(1 / 2 : ℝ))))
    (Sobolev.talentiDilModeD1p0 3 (by omega))
  have h2 := Sobolev.sobolevEmbeddingL_talentiDilModeD1p0_ae 3 (by omega)
  filter_upwards [h1, h2] with x hx1 hx2
  rw [Z0_D1p0_def]
  change embVal (-(TauCeti.sharpSobolevConst 3 2 ^ (-(1 / 2 : ℝ))) •
    Sobolev.talentiDilModeD1p0 3 (by omega)) x = _ at hx1
  rw [hx1]
  have heq : embVal (Sobolev.talentiDilModeD1p0 3 (by omega)) x =
      TauCeti.talentiDilMode 2 x := by
    simpa only [embVal_def, emb6_def] using hx2
  rw [heq, Z0_eq_talentiDilMode, neg_mul]

/-- Linearized Yamabe translation kernel modes `Z^{(ℓ)}(x) = 3^{1/4} x_ℓ / (1 + |x|²)^{3/2}`. -/
def Ztrans (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (3 : ℝ) ^ (1 / 4 : ℝ) * x i / (1 + ‖x‖ ^ 2) ^ (3 / 2 : ℝ)

/-- Unfolding lemma for `Ztrans`. -/
theorem Ztrans_def (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    Ztrans i x = (3 : ℝ) ^ (1 / 4 : ℝ) * x i / (1 + ‖x‖ ^ 2) ^ (3 / 2 : ℝ) := by rfl

/-- Exact scaling relation `Ztrans i x = S_{3,2}^{-1/2} * TalentiTransMode_{3,2}(i, x)`. -/
theorem Ztrans_eq_talentiTransMode (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    Ztrans i x =
      TauCeti.sharpSobolevConst 3 2 ^ (-(1 / 2 : ℝ)) * TauCeti.talentiTransMode 2 i x := by
  have hSκ : TauCeti.sharpSobolevConst 3 2 ^ (-(1 / 2 : ℝ)) * TauCeti.talentiNormConst 3 2 =
      (3 : ℝ) ^ (1 / 4 : ℝ) := by
    have h0 := U_eq_sharpSobolevConst_mul_talentiProfile (0 : EuclideanSpace ℝ (Fin 3))
    rw [U_def, TauCeti.talentiProfile_zero one_lt_two_b] at h0
    simpa only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.one_rpow, mul_one] using h0.symm
  rw [Ztrans_def]
  by_cases hx : x = 0
  · subst hx; simp [TauCeti.talentiTransMode_zero one_lt_two_b]
  · have hbase : 0 < 1 + ‖x‖ ^ 2 := by positivity
    rw [TauCeti.talentiTransMode_def, TauCeti.talentiRadialDeriv_def,
      show (1 : ℝ) / (2 - 1) = 1 by norm_num, show (2 : ℝ) / (2 - 1) = 2 by norm_num,
      show ((3 : ℕ) - 2 : ℝ) / (2 - 1) = 1 by norm_num,
      show -((3 : ℕ) : ℝ) / 2 = -(3 / 2 : ℝ) by norm_num,
      Real.rpow_one, Real.rpow_two, Real.rpow_neg hbase.le]
    have hmul : ‖x‖ * (‖x‖⁻¹ * x i) = x i := by
      rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_mul]
    rw [← hSκ]
    linear_combination -(TauCeti.sharpSobolevConst 3 2 ^ (-(1 / 2 : ℝ)) *
      TauCeti.talentiNormConst 3 2 * ((1 + ‖x‖ ^ 2) ^ (3 / 2 : ℝ))⁻¹) * hmul

/-- Translation kernel mode `Z^{(i+1)}` inside `\dot{H}^1(ℝ³)`. -/
def Ztrans_D1p0 (i : Fin 3) : DotH1 :=
  (TauCeti.sharpSobolevConst 3 2 ^ (-(1 / 2 : ℝ))) • Sobolev.talentiTransModeD1p0 3 (by omega) i

/-- Unfolding lemma for `Ztrans_D1p0`. -/
theorem Ztrans_D1p0_def (i : Fin 3) :
    Ztrans_D1p0 i =
      (TauCeti.sharpSobolevConst 3 2 ^ (-(1 / 2 : ℝ))) •
        Sobolev.talentiTransModeD1p0 3 (by omega) i := by rfl

/-- `embVal (Ztrans_D1p0 i) =ᵐ Ztrans i`. -/
theorem embVal_Ztrans_D1p0_ae (i : Fin 3) : embVal (Ztrans_D1p0 i) =ᵐ[volume] Ztrans i := by
  have h1 := embVal_smul_ae (TauCeti.sharpSobolevConst 3 2 ^ (-(1 / 2 : ℝ)))
    (Sobolev.talentiTransModeD1p0 3 (by omega) i)
  have h2 := Sobolev.sobolevEmbeddingL_talentiTransModeD1p0_ae 3 (by omega) i
  filter_upwards [h1, h2] with x hx1 hx2
  rw [Ztrans_D1p0_def, hx1]
  have heq : embVal (Sobolev.talentiTransModeD1p0 3 (by omega) i) x =
      TauCeti.talentiTransMode 2 i x := by
    simpa only [embVal_def, emb6_def] using hx2
  rw [heq, Ztrans_eq_talentiTransMode]

/-- Scaled and translated dilation kernel mode `Z^{(0)}_{δ,ξ}(x) = δ^{-1/2} Z^{(0)}(δ⁻¹(x - ξ))`. -/
def Z0Bubble (delta : ℝ) (xi x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  delta ^ (-(1 / 2 : ℝ)) * Z0 (delta⁻¹ • (x - xi))

/-- Unfolding lemma for `Z0Bubble`. -/
theorem Z0Bubble_def (delta : ℝ) (xi x : EuclideanSpace ℝ (Fin 3)) :
    Z0Bubble delta xi x = delta ^ (-(1 / 2 : ℝ)) * Z0 (delta⁻¹ • (x - xi)) := by rfl

/-- Explicit rational formula for `Z0Bubble`. -/
theorem Z0Bubble_eq_sqrt_div {delta : ℝ} (hd : 0 < delta) (xi x : EuclideanSpace ℝ (Fin 3)) :
    Z0Bubble delta xi x =
      (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt delta * (‖x - xi‖ ^ 2 - delta ^ 2) /
        (2 * (delta ^ 2 + ‖x - xi‖ ^ 2) ^ (3 / 2 : ℝ)) := by
  have hpos : 0 < delta ^ 2 + ‖x - xi‖ ^ 2 := by positivity
  rw [Z0Bubble_def, Z0_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), mul_pow,
    show (delta⁻¹) ^ 2 * ‖x - xi‖ ^ 2 - 1 = (‖x - xi‖ ^ 2 - delta ^ 2) * (delta ^ 2)⁻¹ by
      field_simp [hd.ne'],
    show 1 + (delta⁻¹) ^ 2 * ‖x - xi‖ ^ 2 = (delta ^ 2 + ‖x - xi‖ ^ 2) * (delta ^ 2)⁻¹ by
      field_simp [hd.ne'],
    Real.mul_rpow hpos.le (inv_nonneg.mpr (sq_nonneg delta)), Real.sqrt_eq_rpow]
  have hpow : (delta ^ 2)⁻¹ ^ (3 / 2 : ℝ) = (delta ^ (3 : ℕ))⁻¹ := by
    rw [Real.inv_rpow (sq_nonneg delta), ← Real.rpow_natCast delta 2,
      ← Real.rpow_mul hd.le, show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have hds : delta ^ (-(1 / 2 : ℝ)) = delta ^ (1 / 2 : ℝ) * delta⁻¹ := by
    rw [← Real.rpow_neg_one delta, ← Real.rpow_add hd]; norm_num
  rw [hpow, hds]
  field_simp [hd.ne']

/-- Pointwise bound `|Z0Bubble delta xi x| ≤ (1 / 2) * bubble delta xi x` for `delta ≥ 0`. -/
theorem abs_Z0Bubble_le_half_bubble {delta : ℝ} (hd : 0 ≤ delta)
    (xi x : EuclideanSpace ℝ (Fin 3)) :
    |Z0Bubble delta xi x| ≤ (1 / 2 : ℝ) * bubble delta xi x := by
  rw [Z0Bubble_def, bubble_def, abs_mul, abs_of_nonneg (Real.rpow_nonneg hd _)]
  calc delta ^ (-(1 / 2 : ℝ)) * |Z0 (delta⁻¹ • (x - xi))|
      ≤ delta ^ (-(1 / 2 : ℝ)) * ((1 / 2 : ℝ) * U (delta⁻¹ • (x - xi))) :=
        mul_le_mul_of_nonneg_left (abs_Z0_le_half_U _) (Real.rpow_nonneg hd _)
    _ = _ := by ring

/-- Pointwise bound `|Z0Bubble delta xi x| ≤ bubble delta xi x` for `delta ≥ 0`. -/
theorem abs_Z0Bubble_le_bubble {delta : ℝ} (hd : 0 ≤ delta) (xi x : EuclideanSpace ℝ (Fin 3)) :
    |Z0Bubble delta xi x| ≤ bubble delta xi x :=
  (abs_Z0Bubble_le_half_bubble hd xi x).trans (by linarith [bubble_nonneg hd xi x])

/-- Scaled and translated dilation kernel mode `Z^{(0)}_{δ,ξ}` inside `\dot{H}^1(ℝ³)`. -/
def Z0BubbleD1p0 (delta : ℝ) (xi : EuclideanSpace ℝ (Fin 3)) : DotH1 :=
  if hd : 0 < delta then
    TauCeti.D1p0.translate volume 2 (-xi) (TauCeti.D1p0.dilate volume 2 delta hd Z0_D1p0)
  else 0

/-- Unfolding lemma for `Z0BubbleD1p0`. -/
theorem Z0BubbleD1p0_def (delta : ℝ) (xi : EuclideanSpace ℝ (Fin 3)) :
    Z0BubbleD1p0 delta xi =
      if hd : 0 < delta then
        TauCeti.D1p0.translate volume 2 (-xi) (TauCeti.D1p0.dilate volume 2 delta hd Z0_D1p0)
      else 0 := by rfl

/-- `Z0BubbleD1p0` at `delta > 0`. -/
@[simp]
theorem Z0BubbleD1p0_of_pos {delta : ℝ} (hd : 0 < delta) (xi : EuclideanSpace ℝ (Fin 3)) :
    Z0BubbleD1p0 delta xi =
      TauCeti.D1p0.translate volume 2 (-xi) (TauCeti.D1p0.dilate volume 2 delta hd Z0_D1p0) := by
  rw [Z0BubbleD1p0_def]; split_ifs; rfl

/-- Norm invariance `‖Z0BubbleD1p0 delta xi‖ = ‖Z0_D1p0‖` for `delta > 0`. -/
theorem norm_Z0BubbleD1p0 {delta : ℝ} (hd : 0 < delta) (xi : EuclideanSpace ℝ (Fin 3)) :
    ‖Z0BubbleD1p0 delta xi‖ = ‖Z0_D1p0‖ := by
  rw [Z0BubbleD1p0_of_pos hd, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]

/-- `embVal (Z0BubbleD1p0 delta xi) =ᵐ Z0Bubble delta xi` for `delta > 0`. -/
theorem embVal_Z0BubbleD1p0_ae {delta : ℝ} (hd : 0 < delta) (xi : EuclideanSpace ℝ (Fin 3)) :
    embVal (Z0BubbleD1p0 delta xi) =ᵐ[volume] Z0Bubble delta xi := by
  let nu : Measure (EuclideanSpace ℝ (Fin 3)) :=
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)))
  have hnu_haar : nu.IsAddHaarMeasure := by
    dsimp [nu]; rw [Measure.restrict_univ]; infer_instance
  let _ := fact_one_le_six_b
  let psE := ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)
  have hsc : TauCeti.sobolevConjugate 3 2 = 6 := by
    rw [TauCeti.sobolevConjugate_def]; norm_num
  rw [embVal_def, emb6_def, Z0BubbleD1p0_of_pos hd,
    TauCeti.D1p0.sobolevEmbeddingL_translate ENNReal.ofReal_ne_top inv_sobolevConjugate_three,
    TauCeti.D1p0.sobolevEmbeddingL_dilate ENNReal.ofReal_ne_top inv_sobolevConjugate_three hd]
  set fZ : Lp ℝ psE nu := TauCeti.D1p0.sobolevEmbeddingL inv_sobolevConjugate_three Z0_D1p0
  have hfZ_ae : (fZ : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume] Z0 := by
    dsimp only [fZ]
    rw [← emb6_def, ← embVal_def]
    exact embVal_Z0_D1p0_ae
  have hdil : ⇑(nu.dilateLp psE delta hd fZ) =ᵐ[volume]
      fun x ↦ delta ^ (-(1 / 2 : ℝ)) * Z0 (delta⁻¹ • x) := by
    have h1 := ae_vol_of_top_b (Measure.coeFn_dilateLp (μ := nu) hd fZ)
    have h2 : (fun x : EuclideanSpace ℝ (Fin 3) ↦ fZ (delta⁻¹ • x)) =ᵐ[volume]
        fun x ↦ Z0 (delta⁻¹ • x) :=
      (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hd.ne')).ae_eq_comp hfZ_ae
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, finrank_euclideanSpace_fin, ENNReal.toReal_ofReal (by rw [hsc]; norm_num), hsc,
      show -(((3 : ℕ) : ℝ) / 6) = -(1 / 2 : ℝ) by norm_num, smul_eq_mul]
    exact congrArg (delta ^ (-(1 / 2 : ℝ)) * ·) hx2
  set fdil := nu.dilateLp psE delta hd fZ
  have htr : ⇑(nu.translateLp psE (-xi) fdil) =ᵐ[volume] fun x ↦ fdil (x + -xi) :=
    ae_vol_of_top_b (Measure.coeFn_translateLp (mu := nu) (-xi) fdil)
  have hcomp := (measurePreserving_add_right volume (-xi)).quasiMeasurePreserving.ae_eq_comp hdil
  filter_upwards [htr, hcomp] with x hx1 hx2
  simp only [Function.comp_apply] at hx2
  rw [hx1, hx2, ← sub_eq_add_neg, Z0Bubble_def]

/-- `Z0Bubble delta xi` lies in `L⁶(ℝ³)` for `delta > 0`. -/
theorem memLp_Z0Bubble {delta : ℝ} (hd : 0 < delta) (xi : EuclideanSpace ℝ (Fin 3)) :
    MemLp (Z0Bubble delta xi) 6 volume :=
  (memLp_embVal (Z0BubbleD1p0 delta xi)).ae_eq (embVal_Z0BubbleD1p0_ae hd xi)

end Papers.arxiv_2411_07951
