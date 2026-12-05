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

public import Papers.arxiv_2406_06722.SobolevLinearOperator

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Shifted Energy Hilbert Space and Elliptic Regularity of $\mathcal{L}_\mu$

Constructs the equivalent shifted Sturm–Liouville energy Hilbert space `H1EnergySpace hc` on
$H^1_{\mathrm{per}}(\mathbb{T}; \mathbb{C})$ and establishes elliptic regularity and
surjectivity $\mathcal{L}_\mu : H^2_{\mathrm{per}}(\mathbb{T}) \to L^2(\mathbb{T})$ needed for
$C_0$-group generation of the linearized wave operator (`lin-model`, eq. 264; `theorem-2`,
line 888).

## Main declarations
- `H1EnergySpace`, `H1EnergySpace.toSobolevEquiv`, `H1EnergySpace.norm_sq_eq`,
  `H1EnergySpace.inner_eq`: equivalent shifted-energy Hilbert space on
  $H^1_{\mathrm{per}}(\mathbb{T})$.
- `exists_shiftedSlSobolevOp_eq_of_pairing`, `surjective_shiftedSlSobolevOp`,
  `injective_shiftedSlSobolevOp`: elliptic regularity, surjectivity, and injectivity of
  $\mathcal{L}_\mu = \mathcal{L}_{\mathrm{sob}} + \mu I : H^2_{\mathrm{per}}(\mathbb{T}) \to
  L^2(\mathbb{T})$.

## Source correspondence
- `ToyModelBabenkoFin.tex` (`arXiv:2406.06722`):
  - `lin-model` (eq. 264), `lin-operator` (eq. 637), and the energy-method well-posedness step in
    the proof of `theorem-2` (line 888).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2406_06722

open Set Filter MeasureTheory intervalIntegral TauCeti
open scoped Topology InnerProductSpace

local instance instFactTwoPiPosEn : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### Shifted Energy Hilbert Space -/

/-- Equivalent Hilbert space structure on $H^1_{\mathrm{per}}(\mathbb{T}; \mathbb{C})$ induced by
the shifted Sturm–Liouville energy inner product $\mathcal{B}_\mu(u, v)$. -/
@[ext]
structure H1EnergySpace {c : ℝ} (hc : c ∈ Ioo 1 cStar) where
  /-- Underlying element of `TauCeti.CircleSobolev 1 ℂ`. -/
  toSobolev : CircleSobolev 1 ℂ

namespace H1EnergySpace

variable {c : ℝ} {hc : c ∈ Ioo 1 cStar}

noncomputable instance instAddCommGroup : AddCommGroup (H1EnergySpace hc) where
  add u v := ⟨u.toSobolev + v.toSobolev⟩
  zero := ⟨0⟩
  neg u := ⟨-u.toSobolev⟩
  sub u v := ⟨u.toSobolev - v.toSobolev⟩
  nsmul n u := ⟨n • u.toSobolev⟩
  zsmul z u := ⟨z • u.toSobolev⟩
  add_assoc u v w := H1EnergySpace.ext (add_assoc u.toSobolev v.toSobolev w.toSobolev)
  zero_add u := H1EnergySpace.ext (zero_add u.toSobolev)
  add_zero u := H1EnergySpace.ext (add_zero u.toSobolev)
  neg_add_cancel u := H1EnergySpace.ext (neg_add_cancel u.toSobolev)
  add_comm u v := H1EnergySpace.ext (add_comm u.toSobolev v.toSobolev)
  sub_eq_add_neg u v := H1EnergySpace.ext (sub_eq_add_neg u.toSobolev v.toSobolev)
  nsmul_zero u := H1EnergySpace.ext (zero_nsmul u.toSobolev)
  nsmul_succ n u := H1EnergySpace.ext (succ_nsmul u.toSobolev n)
  zsmul_zero' u := H1EnergySpace.ext (zero_zsmul u.toSobolev)
  zsmul_succ' n u := H1EnergySpace.ext (SubNegMonoid.zsmul_succ' n u.toSobolev)
  zsmul_neg' n u := H1EnergySpace.ext (SubNegMonoid.zsmul_neg' n u.toSobolev)

noncomputable instance instModule : Module ℝ (H1EnergySpace hc) where
  smul r u := ⟨r • u.toSobolev⟩
  one_smul u := H1EnergySpace.ext (one_smul ℝ u.toSobolev)
  mul_smul r s u := H1EnergySpace.ext (mul_smul r s u.toSobolev)
  smul_zero r := H1EnergySpace.ext (smul_zero r)
  smul_add r u v := H1EnergySpace.ext (smul_add r u.toSobolev v.toSobolev)
  add_smul r s u := H1EnergySpace.ext (add_smul r s u.toSobolev)
  zero_smul u := H1EnergySpace.ext (zero_smul ℝ u.toSobolev)

@[simp] theorem toSobolev_zero : (0 : H1EnergySpace hc).toSobolev = 0 := rfl
@[simp] theorem toSobolev_add (u v : H1EnergySpace hc) :
    (u + v).toSobolev = u.toSobolev + v.toSobolev := rfl
@[simp] theorem toSobolev_sub (u v : H1EnergySpace hc) :
    (u - v).toSobolev = u.toSobolev - v.toSobolev := rfl
@[simp] theorem toSobolev_neg (u : H1EnergySpace hc) :
    (-u).toSobolev = -u.toSobolev := rfl
@[simp] theorem toSobolev_smul (r : ℝ) (u : H1EnergySpace hc) :
    (r • u).toSobolev = r • u.toSobolev := rfl

lemma pairing_add_left (u₁ u₂ v : CircleSobolev 1 ℂ) :
    slEnergyPairing hc (u₁ + u₂) v = slEnergyPairing hc u₁ v + slEnergyPairing hc u₂ v := by
  simp only [slEnergyPairing_def, map_add, smul_add, fourierPairing_add_left, Complex.add_re]
  ring

lemma pairing_smul_left (r : ℝ) (u v : CircleSobolev 1 ℂ) :
    slEnergyPairing hc (r • u) v = r * slEnergyPairing hc u v := by
  simp only [slEnergyPairing_def, ContinuousLinearMap.map_smul_of_tower,
    smul_comm (slShiftMu hc) r, ← smul_add, fourierPairing_smul_left, Complex.add_re,
    Complex.re_ofReal_mul]
  ring

lemma fourierCoeff_add_cont (F G : C(AddCircle (2 * Real.pi), ℂ)) (m : ℤ) :
    fourierCoeff (fun x ↦ F x + G x) m = fourierCoeff F m + fourierCoeff G m := by
  rw [fourierCoeff_eq_intervalIntegral _ m (-Real.pi),
    fourierCoeff_eq_intervalIntegral _ m (-Real.pi),
    fourierCoeff_eq_intervalIntegral _ m (-Real.pi),
    show -Real.pi + 2 * Real.pi = Real.pi by ring]
  simp only [Complex.real_smul, ← mul_add]
  congr 1
  have hF : IntervalIntegrable (fun x : ℝ ↦
      fourier (-m) (x : AddCircle (2 * Real.pi)) • F (x : AddCircle (2 * Real.pi)))
      volume (-Real.pi) Real.pi := by
    refine Continuous.intervalIntegrable ?_ _ _
    exact ((fourier (-m)).continuous.comp (AddCircle.continuous_mk' (2 * Real.pi))).smul
      (F.continuous.comp (AddCircle.continuous_mk' (2 * Real.pi)))
  have hG : IntervalIntegrable (fun x : ℝ ↦
      fourier (-m) (x : AddCircle (2 * Real.pi)) • G (x : AddCircle (2 * Real.pi)))
      volume (-Real.pi) Real.pi := by
    refine Continuous.intervalIntegrable ?_ _ _
    exact ((fourier (-m)).continuous.comp (AddCircle.continuous_mk' (2 * Real.pi))).smul
      (G.continuous.comp (AddCircle.continuous_mk' (2 * Real.pi)))
  rw [← intervalIntegral.integral_add hF hG]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [smul_add]

lemma pairing_symm (u v : CircleSobolev 1 ℂ) :
    slEnergyPairing hc u v = slEnergyPairing hc v u := by
  have hprops := smoothWave_sl_coeff_props hc
  have hsymm_op : ∀ {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi))
      (hsm : ContDiff ℝ (⊤ : ℕ∞) f) (a b : CircleSobolev 0 ℂ),
      (fourierPairing (smoothMulOp f hf hsm.continuous a)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0) b)).re =
        (fourierPairing (smoothMulOp f hf hsm.continuous b)
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0) a)).re :=
    fun {f} hf hsm a b ↦ by
      rw [fourierPairing_smoothMulOp_symm hf hsm a b,
        fourierPairing_zero_eq_inner a (b' := smoothMulOp f hf hsm.continuous b)
          fun n ↦ by simp [CircleSobolev.coeff_inclusion],
        fourierPairing_zero_eq_inner (smoothMulOp f hf hsm.continuous b) (b' := a)
          fun n ↦ by simp [CircleSobolev.coeff_inclusion]]
      have hpi : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
      rw [hpi, Complex.re_ofReal_mul, Complex.re_ofReal_mul, ← inner_conj_symm,
        Complex.conj_re]
  have hshift_per : Function.Periodic (fun x ↦ slCoeffQ (smoothWave c) x + slShiftMu hc)
      (2 * Real.pi) := fun x ↦ by simp [hprops.2.2.2.2.2.2.2.2.1 x]
  have hshift_sm : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ slCoeffQ (smoothWave c) x + slShiftMu hc) :=
    hprops.2.2.2.2.2.2.2.2.2.2.1.add contDiff_const
  let cShift : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨fun _ ↦ (slShiftMu hc : ℂ), continuous_const⟩
  have hq_sm_lift : ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ ↦
      liftPeriodicContinuous (slCoeffQ (smoothWave c)) hprops.2.2.2.2.2.2.2.2.1
        hprops.2.2.2.2.2.2.2.2.2.2.1.continuous (x : AddCircle (2 * Real.pi)) := by
    simpa [Function.comp_def] using
      Complex.ofRealCLM.contDiff.comp hprops.2.2.2.2.2.2.2.2.2.2.1
  have hc_sm_lift : ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ ↦ cShift (x : AddCircle (2 * Real.pi)) :=
    contDiff_const
  have hmul_shift : ∀ w : CircleSobolev 0 ℂ,
      smoothMulOp (slCoeffQ (smoothWave c)) hprops.2.2.2.2.2.2.2.2.1
        hprops.2.2.2.2.2.2.2.2.2.2.1.continuous w + slShiftMu hc • w =
      smoothMulOp (fun x ↦ slCoeffQ (smoothWave c) x + slShiftMu hc) hshift_per
        hshift_sm.continuous w := fun w ↦ by
    refine CircleSobolev.ext (funext fun n ↦ ?_)
    have hcoeff_sum : fourierCoeff (liftPeriodicContinuous
        (fun x ↦ slCoeffQ (smoothWave c) x + slShiftMu hc) hshift_per hshift_sm.continuous) =
        fourierCoeff (liftPeriodicContinuous (slCoeffQ (smoothWave c)) hprops.2.2.2.2.2.2.2.2.1
          hprops.2.2.2.2.2.2.2.2.2.2.1.continuous) + fourierCoeff cShift := funext fun m ↦ by
      rw [Pi.add_apply, ← fourierCoeff_add_cont]
      congr 1; ext x; induction x using QuotientAddGroup.induction_on with
      | H z =>
        change ((liftPeriodicContinuous (fun x ↦ slCoeffQ (smoothWave c) x + slShiftMu hc)
            hshift_per hshift_sm.continuous) (z : AddCircle (2 * Real.pi))) =
          ((liftPeriodicContinuous (slCoeffQ (smoothWave c)) hprops.2.2.2.2.2.2.2.2.1
            hprops.2.2.2.2.2.2.2.2.2.2.1.continuous) (z : AddCircle (2 * Real.pi))) +
            (slShiftMu hc : ℂ)
        rw [liftPeriodicContinuous_coe, liftPeriodicContinuous_coe]; push_cast; rfl
    have hsum_q := CircleSobolev.summable_weight_mul_norm_fourierCoeff_of_contDiff hq_sm_lift |0|
    have hsum_c := CircleSobolev.summable_weight_mul_norm_fourierCoeff_of_contDiff hc_sm_lift |0|
    simp only [smoothMulOp_def]
    rw [hcoeff_sum, CircleSobolev.mulFourierSeries_add hsum_q hsum_c]
    simp only [add_apply, CircleSobolev.coeff_add, Pi.add_apply]
    congr 1
    have hconst_fc : fourierCoeff cShift = Pi.single 0 (slShiftMu hc : ℂ) := fourierCoeff_const _
    rw [← Complex.coe_smul, CircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul,
      CircleSobolev.coeff_mulFourierSeries hsum_c, hconst_fc, tsum_eq_single 0]
    · simp [smul_eq_mul]
    · intro m hm; simp [hm]
  simp only [slEnergyPairing_def, Complex.add_re, hmul_shift]
  rw [hsymm_op hprops.2.2.2.1 hprops.2.2.2.2.2.1, hsymm_op hshift_per hshift_sm]

/-- Real inner-product space core on `H1EnergySpace hc`. -/
@[expose, instance_reducible]
noncomputable def innerCore (hc : c ∈ Ioo 1 cStar) :
    InnerProductSpace.Core ℝ (H1EnergySpace hc) where
  inner u v := slEnergyPairing hc u.toSobolev v.toSobolev
  conj_inner_symm u v := by simp [pairing_symm]
  re_inner_nonneg u := by
    obtain ⟨c₁, _, hc₁, _, hb⟩ := slEnergyPairing_bounds hc
    exact (mul_nonneg hc₁.le (sq_nonneg _)).trans (hb u.toSobolev).1
  add_left u₁ u₂ v := pairing_add_left u₁.toSobolev u₂.toSobolev v.toSobolev
  smul_left u v r := by simp [pairing_smul_left]
  definite u h := by
    obtain ⟨c₁, _, hc₁, _, hb⟩ := slEnergyPairing_bounds hc
    have hle := (hb u.toSobolev).1
    rw [h] at hle
    have hnorm0 : ‖u.toSobolev‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hle hc₁) (sq_nonneg _)
    exact H1EnergySpace.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))

noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (H1EnergySpace hc) :=
  (innerCore hc).toNormedAddCommGroup

noncomputable instance instInnerProductSpace :
    InnerProductSpace ℝ (H1EnergySpace hc) :=
  InnerProductSpace.ofCore (innerCore hc).toCore

theorem norm_sq_eq (u : H1EnergySpace hc) :
    ‖u‖ ^ 2 = slEnergyPairing hc u.toSobolev u.toSobolev := by
  rw [← real_inner_self_eq_norm_sq]; rfl

theorem inner_eq (u v : H1EnergySpace hc) :
    ⟪u, v⟫_ℝ = slEnergyPairing hc u.toSobolev v.toSobolev := rfl

/-- Bounded $\mathbb{R}$-linear homeomorphism `H1EnergySpace hc ≃L[ℝ] CircleSobolev 1 ℂ`. -/
@[expose] noncomputable def toSobolevEquiv (hc : c ∈ Ioo 1 cStar) :
    H1EnergySpace hc ≃L[ℝ] CircleSobolev 1 ℂ :=
  let hb_ex := slEnergyPairing_bounds hc
  let c₁ := hb_ex.choose
  let c₂ := hb_ex.choose_spec.choose
  let hc₁ : 0 < c₁ := hb_ex.choose_spec.choose_spec.1
  let hc₂ : 0 < c₂ := hb_ex.choose_spec.choose_spec.2.1
  let hb : ∀ u : CircleSobolev 1 ℂ,
      c₁ * ‖u‖ ^ 2 ≤ slEnergyPairing hc u u ∧ slEnergyPairing hc u u ≤ c₂ * ‖u‖ ^ 2 :=
    hb_ex.choose_spec.choose_spec.2.2
  have h1 : ∀ u : H1EnergySpace hc, ‖u.toSobolev‖ ≤ (Real.sqrt c₁)⁻¹ * ‖u‖ := fun u ↦ by
    rw [le_inv_mul_iff₀ (Real.sqrt_pos.mpr hc₁)]
    have hsq : (Real.sqrt c₁ * ‖u.toSobolev‖) ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc₁.le, norm_sq_eq]; exact (hb u.toSobolev).1
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have h2 : ∀ u : CircleSobolev 1 ℂ, ‖(⟨u⟩ : H1EnergySpace hc)‖ ≤ Real.sqrt c₂ * ‖u‖ := fun u ↦ by
    have hsq : ‖(⟨u⟩ : H1EnergySpace hc)‖ ^ 2 ≤ (Real.sqrt c₂ * ‖u‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc₂.le, norm_sq_eq]; exact (hb u).2
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  ContinuousLinearEquiv.equivOfInverse
    (({ toFun := H1EnergySpace.toSobolev
        map_add' _ _ := rfl
        map_smul' _ _ := rfl } : H1EnergySpace hc →ₗ[ℝ] CircleSobolev 1 ℂ).mkContinuous
      (Real.sqrt c₁)⁻¹ h1)
    (({ toFun := H1EnergySpace.mk
        map_add' _ _ := rfl
        map_smul' _ _ := rfl } : CircleSobolev 1 ℂ →ₗ[ℝ] H1EnergySpace hc).mkContinuous
      (Real.sqrt c₂) h2)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

noncomputable instance instCompleteSpace : CompleteSpace (H1EnergySpace hc) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let E := toSobolevEquiv hc
  have hcu : CauchySeq (fun n ↦ E (u n)) :=
    E.toContinuousLinearMap.uniformContinuous.comp_cauchySeq hu
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcu
  refine ⟨E.symm y, ?_⟩
  have hlim := (E.symm.continuous.tendsto y).comp hy
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using hlim

end H1EnergySpace

/-! ### Elliptic Regularity of $\mathcal{L}_\mu$ -/

private lemma fourierPairing_single_one (a : CircleSobolev 0 ℂ) (n : ℤ) :
    fourierPairing a (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
      (CircleSobolev.single n (1 : ℂ))) = (2 * Real.pi : ℂ) * a.coeff n := by
  rw [fourierPairing_def]; congr 1
  rw [tsum_eq_single n]
  · simp [CircleSobolev.coeff_single]
  · intro m hm; simp [CircleSobolev.coeff_single, hm]

private lemma fourierPairing_single_I (a : CircleSobolev 0 ℂ) (n : ℤ) :
    fourierPairing a (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
      (CircleSobolev.single n (-Complex.I))) = (2 * Real.pi : ℂ) * Complex.I * a.coeff n := by
  rw [fourierPairing_def]
  have h1 : (∑' m : ℤ, a.coeff m * starRingEnd ℂ
      ((CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
        (CircleSobolev.single n (-Complex.I))).coeff m)) =
      Complex.I * a.coeff n := by
    rw [tsum_eq_single n]
    · simp [CircleSobolev.coeff_single]; ring
    · intro m hm; simp [CircleSobolev.coeff_single, hm]
  rw [h1]; ring

/-- Elliptic regularity upgrade: any weak solution $u_1 \in H^1_{\mathrm{per}}(\mathbb{T})$ of
$\mathcal{B}_\mu(u_1, v) = \mathrm{Re}\,\langle f, v \rangle_{L^2}$ with $f \in L^2(\mathbb{T})$
lies in $H^2_{\mathrm{per}}(\mathbb{T})$ and solves $\mathcal{L}_\mu u_2 = f$. -/
theorem exists_shiftedSlSobolevOp_eq_of_pairing {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    (u₁ : H1EnergySpace hc) (f : CircleSobolev 0 ℂ)
    (hu₁_eq : ∀ v : H1EnergySpace hc, ⟪u₁, v⟫_ℝ =
      (fourierPairing f (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) v.toSobolev)).re) :
    ∃ u₂ : CircleSobolev 2 ℂ,
      CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u₂ = u₁.toSobolev ∧
        shiftedSlSobolevOp hc u₂ = f := by
  have hprops := smoothWave_sl_coeff_props hc
  obtain ⟨p_min, hp_min_pos, hp_low⟩ := hprops.2.2.2.2.2.2.1
  set d0 : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    CircleSobolev.derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num)
  set inc : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
  set inc0 : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev (-0) ℂ :=
    CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
  set mp0 : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    smoothMulOp (slCoeffP c (smoothWave c)) hprops.2.2.2.1 hprops.2.2.2.2.2.1.continuous
  set mq0 : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    smoothMulOp (slCoeffQ (smoothWave c)) hprops.2.2.2.2.2.2.2.2.1
      hprops.2.2.2.2.2.2.2.2.2.2.1.continuous
  set rhs0 : CircleSobolev 0 ℂ :=
    f - (mq0 (inc u₁.toSobolev) + slShiftMu hc • inc u₁.toSobolev)
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hcoeff_rel : ∀ n : ℤ,
      rhs0.coeff n = (2 * Real.pi * Complex.I * (n : ℂ) / (2 * Real.pi : ℝ)) •
        (-(mp0 (d0 u₁.toSobolev)).coeff n) := fun n ↦ by
    have htest1 := hu₁_eq ⟨CircleSobolev.single n (1 : ℂ)⟩
    have htestI := hu₁_eq ⟨CircleSobolev.single n (-Complex.I)⟩
    have hd_single : ∀ z : ℂ, d0 (CircleSobolev.single n z) =
        CircleSobolev.single n ((2 * Real.pi * Complex.I * (n : ℂ) / (2 * Real.pi : ℝ)) * z) :=
      fun z ↦ by rw [CircleSobolev.derivative_single]; rfl
    have h1_pair : ∀ z : ℂ,
        fourierPairing (mp0 (d0 u₁.toSobolev)) (inc0 (d0 (CircleSobolev.single n z))) =
        (2 * Real.pi : ℂ) * (-(2 * Real.pi * Complex.I * (n : ℂ) / (2 * Real.pi : ℝ)) *
          (mp0 (d0 u₁.toSobolev)).coeff n) * starRingEnd ℂ z := fun z ↦ by
      rw [hd_single, fourierPairing_def]
      have hsum : (∑' m : ℤ, (mp0 (d0 u₁.toSobolev)).coeff m *
          starRingEnd ℂ ((inc0 (CircleSobolev.single n
            ((2 * Real.pi * Complex.I * (n : ℂ) / (2 * Real.pi : ℝ)) * z))).coeff m)) =
          (mp0 (d0 u₁.toSobolev)).coeff n *
            starRingEnd ℂ ((2 * Real.pi * Complex.I * (n : ℂ) / (2 * Real.pi : ℝ)) * z) := by
        rw [tsum_eq_single n]
        · simp [inc0, CircleSobolev.coeff_single]
        · intro m hm; simp [inc0, CircleSobolev.coeff_single, hm]
      rw [hsum]
      have hfac : 2 * Real.pi * Complex.I * (n : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
          Complex.I * (n : ℂ) := by push_cast; field_simp [hpi]
      rw [hfac, map_mul, map_mul, Complex.conj_I, map_intCast]; ring
    have hinc_single_id : ∀ z : ℂ, inc (CircleSobolev.single n z) =
        CircleSobolev.single n z := fun _ ↦ CircleSobolev.inclusion_single _ _ _
    have hinc0_single : ∀ z : ℂ, inc0 (CircleSobolev.single n z) =
        CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (CircleSobolev.single n z) :=
      fun _ ↦ CircleSobolev.ext (funext fun m ↦ by simp [inc0])
    simp only [H1EnergySpace.inner_eq, slEnergyPairing_def] at htest1 htestI
    change _ at htest1 htestI
    rw [hinc_single_id, hinc0_single] at htest1 htestI
    rw [h1_pair] at htest1 htestI
    simp_rw [fourierPairing_single_one] at htest1
    simp_rw [fourierPairing_single_I] at htestI
    have hpi_c : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    have hre_mul : ∀ z : ℂ, ((2 * Real.pi : ℂ) * z).re = (2 * Real.pi) * z.re := fun z ↦ by
      rw [hpi_c, Complex.re_ofReal_mul]
    have hfac : 2 * Real.pi * Complex.I * (n : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
        Complex.I * (n : ℂ) := by push_cast; field_simp [hpi]
    have hpi_ne : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
    set A : ℂ := -(Complex.I * (n : ℂ)) * (mp0 (d0 u₁.toSobolev)).coeff n
    set B : ℂ := (mq0 (inc u₁.toSobolev) + slShiftMu hc • inc u₁.toSobolev).coeff n
    have htest1' : (2 * Real.pi) * A.re + (2 * Real.pi) * B.re =
        (2 * Real.pi) * (f.coeff n).re := by
      have h := htest1
      rw [hfac] at h
      simp only [map_one, mul_one, Complex.add_re, hre_mul] at h
      exact h
    have htestI' : (2 * Real.pi) * (Complex.I * A).re + (2 * Real.pi) * (Complex.I * B).re =
        (2 * Real.pi) * (Complex.I * f.coeff n).re := by
      have h := htestI
      rw [hfac] at h
      simp only [map_neg, Complex.conj_I, neg_neg, Complex.add_re] at h
      rw [show (2 * Real.pi : ℂ) * A * Complex.I = (2 * Real.pi : ℂ) * (Complex.I * A) by ring,
        mul_assoc (2 * Real.pi : ℂ) Complex.I _,
        mul_assoc (2 * Real.pi : ℂ) Complex.I (f.coeff n),
        hre_mul, hre_mul, hre_mul] at h
      exact h
    have hA_re : (f.coeff n - B).re = A.re := by
      rw [Complex.sub_re]
      exact (mul_left_cancel₀ hpi_ne (by linarith)).symm
    have hA_im : (f.coeff n - B).im = A.im := by
      simp only [Complex.I_mul_re] at htestI'
      rw [Complex.sub_im]
      exact (mul_left_cancel₀ hpi_ne (by linarith)).symm
    have hAB : f.coeff n - B = A := Complex.ext hA_re hA_im
    calc rhs0.coeff n = f.coeff n - B := by dsimp [rhs0, B]; simp
      _ = A := hAB
      _ = (2 * Real.pi * Complex.I * (n : ℂ) / (2 * Real.pi : ℝ)) •
            (-(mp0 (d0 u₁.toSobolev)).coeff n) := by
          simp only [smul_eq_mul, hfac]; dsimp [A]; ring
  obtain ⟨w₁, hw₁_inc, hw₁_der⟩ :=
    CircleSobolev.exists_inclusion_eq_and_derivative_eq (2 * Real.pi)
      (-(mp0 (d0 u₁.toSobolev))) rhs0 hcoeff_rel
  have hp_sm_lift : ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ ↦
      liftPeriodicContinuous (slCoeffP c (smoothWave c)) hprops.2.2.2.1
        hprops.2.2.2.2.2.1.continuous (x : AddCircle (2 * Real.pi)) := by
    simpa [Function.comp_def] using Complex.ofRealCLM.contDiff.comp hprops.2.2.2.2.2.1
  have hp_ne : ∀ x : AddCircle (2 * Real.pi),
      liftPeriodicContinuous (slCoeffP c (smoothWave c)) hprops.2.2.2.1
        hprops.2.2.2.2.2.1.continuous x ≠ 0 := fun x ↦ by
    induction x using QuotientAddGroup.induction_on with
    | H u =>
      simp only [liftPeriodicContinuous_coe, ne_eq, Complex.ofReal_eq_zero]
      linarith [hp_low u]
  let eqP1 := CircleSobolev.mulFourierSeriesEquiv (s := 1) (E := ℂ)
    (liftPeriodicContinuous (slCoeffP c (smoothWave c)) hprops.2.2.2.1
      hprops.2.2.2.2.2.1.continuous) hp_sm_lift hp_ne
  let eqP0 := CircleSobolev.mulFourierSeriesEquiv (s := 0) (E := ℂ)
    (liftPeriodicContinuous (slCoeffP c (smoothWave c)) hprops.2.2.2.1
      hprops.2.2.2.2.2.1.continuous) hp_sm_lift hp_ne
  set d₁ : CircleSobolev 1 ℂ :=
    eqP1.symm (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 0 + 1) (-w₁))
  have hd₁_inc : inc d₁ = d0 u₁.toSobolev := by
    apply eqP0.injective
    have h1 : eqP0 (inc d₁) = mp0 (inc d₁) := by
      rw [CircleSobolev.coe_mulFourierSeriesEquiv]; rfl
    have h2 : eqP0 (d0 u₁.toSobolev) = mp0 (d0 u₁.toSobolev) := by
      rw [CircleSobolev.coe_mulFourierSeriesEquiv]; rfl
    rw [h1, h2]
    dsimp only [mp0]
    rw [smoothMulOp_def, ← CircleSobolev.inclusion_mulFourierSeries
      (by norm_num : (0 : ℝ) ≤ 1)
      (CircleSobolev.summable_weight_mul_norm_fourierCoeff_of_contDiff hp_sm_lift |1|)
      (CircleSobolev.summable_weight_mul_norm_fourierCoeff_of_contDiff hp_sm_lift |0|)]
    have h3 : CircleSobolev.mulFourierSeries (fourierCoeff (liftPeriodicContinuous
        (slCoeffP c (smoothWave c)) hprops.2.2.2.1 hprops.2.2.2.2.2.1.continuous)) d₁ =
        eqP1 d₁ := by rw [CircleSobolev.coe_mulFourierSeriesEquiv]
    rw [h3]
    simp only [d₁, eqP1.apply_symm_apply, map_neg, CircleSobolev.inclusion_inclusion, hw₁_inc,
      neg_neg]
    rfl
  obtain ⟨u₂', hu₂'_inc, hu₂'_der⟩ :=
    CircleSobolev.exists_inclusion_eq_and_derivative_eq (2 * Real.pi) u₁.toSobolev d₁
      fun n ↦ by
        have h1 : (inc d₁).coeff n = (d0 u₁.toSobolev).coeff n :=
          congrArg (fun a ↦ a.coeff n) hd₁_inc
        simpa [inc, d0, CircleSobolev.coeff_inclusion, CircleSobolev.coeff_derivative] using h1
  set u₂ : CircleSobolev 2 ℂ := CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 1 + 1) u₂'
  have hu₂_inc : CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u₂ = u₁.toSobolev := by
    dsimp [u₂]; rw [CircleSobolev.inclusion_inclusion]; exact hu₂'_inc
  refine ⟨u₂, hu₂_inc, ?_⟩
  have hmp_u₂ : d0 (smoothMulOp (slCoeffP c (smoothWave c)) hprops.2.2.2.1
      hprops.2.2.2.2.2.1.continuous
      (CircleSobolev.derivative (2 * Real.pi) (show (1 : ℝ) + 1 ≤ 2 by norm_num) u₂)) =
      -rhs0 := by
    have hd_eq : CircleSobolev.derivative (2 * Real.pi) (show (1 : ℝ) + 1 ≤ 2 by norm_num) u₂ =
        d₁ := by
      dsimp [u₂]
      rw [CircleSobolev.derivative_inclusion]
      exact hu₂'_der
    rw [hd_eq]
    have h3 : smoothMulOp (slCoeffP c (smoothWave c)) hprops.2.2.2.1
        hprops.2.2.2.2.2.1.continuous d₁ = eqP1 d₁ := by
      rw [CircleSobolev.coe_mulFourierSeriesEquiv]; rfl
    rw [h3]
    simp only [d₁, eqP1.apply_symm_apply, map_neg, d0, CircleSobolev.derivative_inclusion,
      hw₁_der]
  simp only [shiftedSlSobolevOp_def, slSobolevOp_def] at hmp_u₂ ⊢
  dsimp only [d0] at hmp_u₂
  rw [hmp_u₂, neg_neg, show CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u₂ =
      inc u₁.toSobolev from by rw [← CircleSobolev.inclusion_inclusion
        (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2), hu₂_inc]]
  dsimp [rhs0]; abel

/-- Elliptic surjectivity of the shifted Sturm–Liouville operator
$\mathcal{L}_\mu : H^2_{\mathrm{per}}(\mathbb{T}) \to L^2(\mathbb{T})$. -/
theorem surjective_shiftedSlSobolevOp {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    Function.Surjective (shiftedSlSobolevOp hc) := fun f ↦ by
  let ℓ : StrongDual ℝ (H1EnergySpace hc) :=
    { toFun := fun v ↦ (fourierPairing f
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) v.toSobolev)).re
      map_add' := fun u v ↦ by
        simp only [H1EnergySpace.toSobolev_add, map_add, fourierPairing_add_right, Complex.add_re]
      map_smul' := fun r v ↦ by
        simp only [H1EnergySpace.toSobolev_smul, ContinuousLinearMap.map_smul_of_tower,
          fourierPairing_smul_right, Complex.re_ofReal_mul, RingHom.id_apply, smul_eq_mul]
      cont := by
        have hcont_v : Continuous (fun v : H1EnergySpace hc ↦ v.toSobolev) :=
          (H1EnergySpace.toSobolevEquiv hc).continuous
        have h1 : (fun v : H1EnergySpace hc ↦ (fourierPairing f
            (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) v.toSobolev)).re) =
            fun v ↦ (2 * Real.pi) * (inner ℂ
              (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) v.toSobolev) f).re :=
          funext fun v ↦ fourierPairing_re_eq_inner f v.toSobolev
        rw [h1]
        exact continuous_const.mul (Complex.continuous_re.comp
          (((CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)).continuous.comp hcont_v).inner
            continuous_const)) }
  set u₁ : H1EnergySpace hc := (InnerProductSpace.toDual ℝ (H1EnergySpace hc)).symm ℓ
  obtain ⟨u₂, _, hu₂⟩ := exists_shiftedSlSobolevOp_eq_of_pairing hc u₁ f fun v ↦ by
    rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ)]
    dsimp only [u₁]
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  exact ⟨u₂, hu₂⟩

/-- Injectivity of the shifted coercive Sturm–Liouville operator $\mathcal{L}_\mu$. -/
theorem injective_shiftedSlSobolevOp {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    Function.Injective (shiftedSlSobolevOp hc) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  obtain ⟨c₁, _, hc₁, _, hb⟩ := slEnergyPairing_bounds hc
  have hep : slEnergyPairing hc (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u)
      (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u) = 0 := by
    rw [slEnergyPairing_inclusion, hu, fourierPairing_zero_left, Complex.zero_re]
  have hle := (hb (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u)).1
  rw [hep] at hle
  have hnorm0 : ‖CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hle hc₁) (sq_nonneg _)
  have hinc0 : CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  exact CircleSobolev.ext (funext fun n ↦ by
    have h := congrArg (fun a : CircleSobolev 1 ℂ ↦ a.coeff n) hinc0
    simpa [CircleSobolev.coeff_inclusion] using h)

end Papers.arxiv_2406_06722
