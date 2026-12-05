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

public import «Papers».arxiv_2405_11707.BilinearFDeriv

/-!
# Nonlinear Potential Differentiation along Bochner Primitives in $H_0^1(\Omega)$

This module establishes the local directional bound and quadratic Taylor remainder bound on
$H_0^1(\Omega)$ for the semilinear potential $\varphi \mapsto \frac{1}{p}\|\varphi\|_p^p$
($2 < p < 2n/(n-2)$) and deduces the primitive integration identity
$$\int_0^t \int_\Omega |u(\tau)|^{p-2} u(\tau) u_t(\tau)\,dx\,d\tau =
\frac{1}{p}\|u(t)\|_p^p - \frac{1}{p}\|u_0\|_p^p.$$

## Main declarations

* `Papers.«arxiv-2405.11707».integral_nonlinearPairing_primitive`: primitive integration of the
  semilinear source pairing $(|u(\tau)|^{p-2}u(\tau), u_t(\tau))$.

## Source correspondence

* `main.tex`: Section 2, Lemma 2.1 (`\label{le1}`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_11707

open MeasureTheory Set TopologicalSpace Filter
open scoped Distributions ENNReal NNReal InnerProductSpace Topology

section NonlinearFDeriv

variable {n : ℕ} {Ω : Opens (Space n)}

private lemma gradNorm_le_norm' (φ : H10 Ω) : gradNorm φ ≤ ‖φ‖ :=
  TauCeti.W1p.norm_gradient_le (φ : TauCeti.W1p volume Ω 2)

private lemma value_add' (φ ψ : H10 Ω) :
    TauCeti.W1p.value ((φ + ψ : H10 Ω) : TauCeti.W1p volume Ω 2) =
      TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) +
        TauCeti.W1p.value (ψ : TauCeti.W1p volume Ω 2) := by
  simp only [← TauCeti.W1p.valueL_apply, Submodule.coe_add, map_add]

private lemma value_smul' (c : ℝ) (φ : H10 Ω) :
    TauCeti.W1p.value ((c • φ : H10 Ω) : TauCeti.W1p volume Ω 2) =
      c • TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) := by
  simp only [← TauCeti.W1p.valueL_apply, Submodule.coe_smul, map_smul]

private lemma young_pow_pred_mul {p : ℝ} (hp : 2 < p) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    A ^ (p - 1) * B ≤ ((p - 1) / p) * A ^ p + (1 / p) * B ^ p := by
  have hp0 : 0 < p := by linarith
  have hw1 : 0 ≤ (p - 1) / p := div_nonneg (by linarith) hp0.le
  have hw2 : 0 ≤ 1 / p := by positivity
  have hw_sum : (p - 1) / p + 1 / p = 1 := by field_simp; ring
  have hgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
    (Real.rpow_nonneg hA p) (Real.rpow_nonneg hB p) hw_sum
  have h1 : (A ^ p) ^ ((p - 1) / p) = A ^ (p - 1) := by
    rw [← Real.rpow_mul hA]; congr 1; field_simp
  have h2 : (B ^ p) ^ (1 / p) = B := by
    rw [← Real.rpow_mul hB, mul_one_div_cancel hp0.ne', Real.rpow_one]
  rwa [h1, h2] at hgm

private lemma young_pow_sub_two_mul_sq {p : ℝ} (hp : 2 < p) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    A ^ (p - 2) * B ^ (2 : ℝ) ≤ ((p - 2) / p) * A ^ p + (2 / p) * B ^ p := by
  have hp0 : 0 < p := by linarith
  have hw1 : 0 ≤ (p - 2) / p := by positivity
  have hw2 : 0 ≤ 2 / p := by positivity
  have hw_sum : (p - 2) / p + 2 / p = 1 := by field_simp; ring
  have hgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
    (Real.rpow_nonneg hA p) (Real.rpow_nonneg hB p) hw_sum
  have h1 : (A ^ p) ^ ((p - 2) / p) = A ^ (p - 2) := by
    rw [← Real.rpow_mul hA]; congr 1; field_simp
  have h2 : (B ^ p) ^ (2 / p) = B ^ (2 : ℝ) := by
    rw [← Real.rpow_mul hB]; congr 1; field_simp
  rwa [h1, h2] at hgm

private lemma eLpNorm_value_ne_top (hn : 2 < n)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    {p : ℝ} (hp_gt : 2 < p) (hp_lt : p < 2 * (n : ℝ) / ((n : ℝ) - 2)) (φ : H10 Ω) :
    eLpNorm (TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) : Space n → ℝ)
      (ENNReal.ofReal p) (volume.restrict Ω) ≠ ∞ := by
  have hp0 : 0 < p := by linarith
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (2 : ℝ) < (n : ℝ) := Nat.cast_lt.2 hn; linarith
  have hfin : (2 : ℝ≥0∞) < (Module.finrank ℝ (Space n) : ℝ≥0∞) := by
    rw [finrank_euclideanSpace_fin]; exact_mod_cast hn
  let q : ℝ≥0 := ⟨p, hp0.le⟩
  have hpq : ((2 : ℝ≥0∞).toReal)⁻¹ - (Module.finrank ℝ (Space n) : ℝ)⁻¹ ≤ (q : ℝ)⁻¹ := by
    rw [finrank_euclideanSpace_fin, ENNReal.toReal_ofNat]
    have h1 : p * ((n : ℝ) - 2) ≤ 2 * (n : ℝ) := ((lt_div_iff₀ hn2).1 hp_lt).le
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hq_eq : (q : ℝ) = p := rfl
    rw [inv_sub_inv two_ne_zero hn0.ne', hq_eq, ← one_div, div_le_div_iff₀ (by positivity) hp0]
    nlinarith
  have hest := TauCeti.W1p.eLpNorm_value_le_mul_enorm_gradient_of_isBounded
    (mu := volume) (Omega := Ω) (p := 2) hfin hpq hΩ_bdd φ.property
  have hofReal : ENNReal.ofReal p = (q : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]; rfl
  rw [hofReal]
  exact (lt_of_le_of_lt hest (by finiteness)).ne

private lemma integrableOn_abs_rpow_and_eq (hn : 2 < n)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    {p : ℝ} (hp_gt : 2 < p) (hp_lt : p < 2 * (n : ℝ) / ((n : ℝ) - 2)) (φ : H10 Ω) :
    IntegrableOn
        (fun x : Space n ↦ |TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x| ^ p)
        Ω volume ∧
      ∫ x in Ω, |TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x| ^ p = lpNorm p φ ^ p := by
  have hp0 : 0 < p := by linarith
  have htop := eLpNorm_value_ne_top hn hΩ_bdd hp_gt hp_lt φ
  have haes : AEStronglyMeasurable
      (TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) : Space n → ℝ) (volume.restrict Ω) :=
    Lp.aestronglyMeasurable _
  have hlint : ∫⁻ x in Ω, ENNReal.ofReal (|TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x| ^ p) =
      (eLpNorm (TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) : Space n → ℝ)
        (ENNReal.ofReal p) (volume.restrict Ω)) ^ p := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top haes, ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  have hint : IntegrableOn
      (fun x ↦ |TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x| ^ p) Ω volume := by
    refine ⟨(haes.aemeasurable.norm.pow_const p).aestronglyMeasurable, ?_⟩
    change ∫⁻ x in Ω, ‖|TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x| ^ p‖ₑ < ∞
    have heq2 : ∀ x, ‖|TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x| ^ p‖ₑ =
        ENNReal.ofReal (|TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x| ^ p) := fun x ↦
      Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _)
    simp_rw [heq2]
    rw [hlint]
    exact ENNReal.rpow_lt_top_of_nonneg hp0.le htop
  refine ⟨hint, ?_⟩
  rw [lpNorm]
  have htoReal : (eLpNorm (TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) : Space n → ℝ)
      (ENNReal.ofReal p) (volume.restrict Ω)).toReal ^ p =
      ((eLpNorm (TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) : Space n → ℝ)
        (ENNReal.ofReal p) (volume.restrict Ω)) ^ p).toReal := by
    simp [ENNReal.toReal_rpow]
  rw [htoReal, ← hlint,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x ↦ Real.rpow_nonneg (abs_nonneg _) _),
    ENNReal.toReal_ofReal (setIntegral_nonneg Ω.isOpen.measurableSet
      fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]

private lemma nonlinearPairing_integrableOn (hn : 2 < n)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    {p : ℝ} (hp_gt : 2 < p) (hp_lt : p < 2 * (n : ℝ) / ((n : ℝ) - 2)) (φ ψ : H10 Ω) :
    IntegrableOn
      (fun x : Space n ↦ |TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x| ^ (p - 2) *
        TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x *
        TauCeti.W1p.value (ψ : TauCeti.W1p volume Ω 2) x)
      Ω volume := by
  have hp0 : 0 < p := by linarith
  have hφ := (integrableOn_abs_rpow_and_eq hn hΩ_bdd hp_gt hp_lt φ).1
  have hψ := (integrableOn_abs_rpow_and_eq hn hΩ_bdd hp_gt hp_lt ψ).1
  have hdom : IntegrableOn
      (fun x : Space n ↦ ((p - 1) / p) * |TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x| ^ p +
        (1 / p) * |TauCeti.W1p.value (ψ : TauCeti.W1p volume Ω 2) x| ^ p) Ω volume :=
    (hφ.const_mul _).add (hψ.const_mul _)
  have haesφ : AEStronglyMeasurable
      (TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) : Space n → ℝ) (volume.restrict Ω) :=
    Lp.aestronglyMeasurable _
  have haesψ : AEStronglyMeasurable
      (TauCeti.W1p.value (ψ : TauCeti.W1p volume Ω 2) : Space n → ℝ) (volume.restrict Ω) :=
    Lp.aestronglyMeasurable _
  refine hdom.mono'
    (((haesφ.aemeasurable.norm.pow_const (p - 2)).mul haesφ.aemeasurable).mul
      haesψ.aemeasurable).aestronglyMeasurable ?_
  filter_upwards with x
  set a := TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x
  set b := TauCeti.W1p.value (ψ : TauCeti.W1p volume Ω 2) x
  rw [Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg a) _)]
  have hcomb : |a| ^ (p - 2) * |a| = |a| ^ (p - 1) := by
    rcases eq_or_ne |a| 0 with ha0 | ha_ne
    · simp [ha0, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
    · have ha_pos : 0 < |a| := lt_of_le_of_ne (abs_nonneg a) (Ne.symm ha_ne)
      calc |a| ^ (p - 2) * |a| = |a| ^ (p - 2) * |a| ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = |a| ^ (p - 2 + 1) := (Real.rpow_add ha_pos _ _).symm
        _ = |a| ^ (p - 1) := by ring_nf
  rw [hcomb]
  exact young_pow_pred_mul hp_gt (abs_nonneg a) (abs_nonneg b)

private lemma abs_nonlinearPairing_le_scaled (hn : 2 < n)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    {p : ℝ} (hp_gt : 2 < p) (hp_lt : p < 2 * (n : ℝ) / ((n : ℝ) - 2))
    (φ ψ : H10 Ω) {r : ℝ} (hr : 0 < r) :
    |nonlinearPairing p φ ψ| ≤
      ((p - 1) / p) * (r * lpNorm p φ ^ p) + (1 / p) * (r ^ (-(p - 1)) * lpNorm p ψ ^ p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hint_norm : IntegrableOn
      (fun x : Space n ↦ ‖|TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x| ^ (p - 2) *
        TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x *
        TauCeti.W1p.value (ψ : TauCeti.W1p volume Ω 2) x‖) Ω volume :=
    (nonlinearPairing_integrableOn hn hΩ_bdd hp_gt hp_lt φ ψ).norm
  obtain ⟨hφ_int, hφ_eq⟩ := integrableOn_abs_rpow_and_eq hn hΩ_bdd hp_gt hp_lt φ
  obtain ⟨hψ_int, hψ_eq⟩ := integrableOn_abs_rpow_and_eq hn hΩ_bdd hp_gt hp_lt ψ
  rw [← Real.norm_eq_abs]
  calc ‖nonlinearPairing p φ ψ‖
      ≤ ∫ x in Ω, ‖|TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x| ^ (p - 2) *
          TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x *
          TauCeti.W1p.value (ψ : TauCeti.W1p volume Ω 2) x‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ x in Ω, (((p - 1) / p) * (r * |TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x| ^ p) +
          (1 / p) * (r ^ (-(p - 1)) * |TauCeti.W1p.value (ψ : TauCeti.W1p volume Ω 2) x| ^ p)) := by
        refine setIntegral_mono_on hint_norm
          (((hφ_int.const_mul r).const_mul ((p - 1) / p)).add
            ((hψ_int.const_mul (r ^ (-(p - 1)))).const_mul (1 / p)))
          Ω.isOpen.measurableSet fun x _ ↦ ?_
        set a := TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x
        set b := TauCeti.W1p.value (ψ : TauCeti.W1p volume Ω 2) x
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg a) _)]
        have hcomb : |a| ^ (p - 2) * |a| = |a| ^ (p - 1) := by
          rcases eq_or_ne |a| 0 with ha0 | ha_ne
          · simp [ha0, Real.zero_rpow hp1.ne']
          · have ha_pos : 0 < |a| := lt_of_le_of_ne (abs_nonneg a) (Ne.symm ha_ne)
            calc |a| ^ (p - 2) * |a| = |a| ^ (p - 2) * |a| ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = |a| ^ (p - 2 + 1) := (Real.rpow_add ha_pos _ _).symm
              _ = |a| ^ (p - 1) := by ring_nf
        rw [hcomb]
        let t : ℝ := r ^ (1 / p)
        have ht_pos : 0 < t := Real.rpow_pos_of_pos hr _
        have htp : t ^ p = r := by
          dsimp [t]; rw [← Real.rpow_mul hr.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
        have hy := young_pow_pred_mul hp_gt
          (mul_nonneg ht_pos.le (abs_nonneg a))
          (mul_nonneg (Real.rpow_nonneg ht_pos.le (-(p - 1))) (abs_nonneg b))
        simp only [Real.mul_rpow ht_pos.le (abs_nonneg a),
          Real.mul_rpow (Real.rpow_nonneg ht_pos.le (-(p - 1))) (abs_nonneg b),
          ← Real.rpow_mul ht_pos.le] at hy
        have hscale_lhs : t ^ (p - 1) * |a| ^ (p - 1) * (t ^ (-(p - 1)) * |b|) =
            |a| ^ (p - 1) * |b| := by
          have h1 : t ^ (p - 1) * t ^ (-(p - 1)) = 1 := by
            rw [← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero]
          calc t ^ (p - 1) * |a| ^ (p - 1) * (t ^ (-(p - 1)) * |b|)
              = (t ^ (p - 1) * t ^ (-(p - 1))) * (|a| ^ (p - 1) * |b|) := by ring
            _ = |a| ^ (p - 1) * |b| := by rw [h1, one_mul]
        have hexp_lhs : t ^ p * |a| ^ p = r * |a| ^ p := by rw [htp]
        have hexp_rhs : t ^ (-(p - 1) * p) = r ^ (-(p - 1)) := by
          calc t ^ (-(p - 1) * p) = t ^ (p * (-(p - 1))) := by ring_nf
            _ = (t ^ p) ^ (-(p - 1)) := Real.rpow_mul ht_pos.le _ _
            _ = r ^ (-(p - 1)) := by rw [htp]
        rw [hscale_lhs, hexp_lhs, hexp_rhs] at hy
        exact hy
    _ = ((p - 1) / p) * (r * lpNorm p φ ^ p) + (1 / p) * (r ^ (-(p - 1)) * lpNorm p ψ ^ p) := by
        rw [integral_add ((hφ_int.const_mul r).const_mul ((p - 1) / p))
            ((hψ_int.const_mul (r ^ (-(p - 1)))).const_mul (1 / p)),
          integral_const_mul, integral_const_mul,
          integral_const_mul, integral_const_mul, hφ_eq, hψ_eq]

private lemma abs_nonlinearPairing_le (hn : 2 < n)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    {p : ℝ} (hp_gt : 2 < p) (hp_lt : p < 2 * (n : ℝ) / ((n : ℝ) - 2)) (φ ψ : H10 Ω) :
    |nonlinearPairing p φ ψ| ≤
      sobolevConst Ω p ^ p * ‖φ‖ ^ (p - 1) * ‖ψ‖ := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  let C_star := sobolevConst Ω p
  have hC_star_nonneg : 0 ≤ C_star := by
    dsimp [C_star, sobolevConst]; exact Real.sInf_nonneg fun C hC ↦ hC.1
  have hlp_le : ∀ u : H10 Ω, lpNorm p u ≤ C_star * ‖u‖ := fun u ↦
    (lpNorm_le_sobolevConst_mul_gradNorm hn hΩ_bdd hp_gt hp_lt u).trans
      (mul_le_mul_of_nonneg_left (gradNorm_le_norm' u) hC_star_nonneg)
  rcases eq_or_lt_of_le (lpNorm_nonneg p φ) with hφ0 | hφ_pos
  · have hφ_zero : lpNorm p φ = 0 := hφ0.symm
    have h0 : nonlinearPairing p φ ψ = 0 := by
      have hae : (TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) : Space n → ℝ) =ᵐ[
          volume.restrict Ω] 0 := by
        refine (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.2 hp0).ne').1 ?_
        have hne_top := eLpNorm_value_ne_top hn hΩ_bdd hp_gt hp_lt φ
        exact ((ENNReal.toReal_eq_zero_iff _).1 hφ_zero).resolve_right hne_top
      rw [nonlinearPairing]
      refine setIntegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [ae_restrict_iff' Ω.isOpen.measurableSet |>.1 hae] with x hx hmem
      simp [hx hmem, Real.zero_rpow (by linarith : p - 2 ≠ 0)]
    rw [h0, abs_zero]
    positivity
  · rcases eq_or_lt_of_le (lpNorm_nonneg p ψ) with hψ0 | hψ_pos
    · have hψ_zero : lpNorm p ψ = 0 := hψ0.symm
      have h0 : nonlinearPairing p φ ψ = 0 := by
        have hae : (TauCeti.W1p.value (ψ : TauCeti.W1p volume Ω 2) : Space n → ℝ) =ᵐ[
            volume.restrict Ω] 0 := by
          refine (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.2 hp0).ne').1 ?_
          have hne_top := eLpNorm_value_ne_top hn hΩ_bdd hp_gt hp_lt ψ
          exact ((ENNReal.toReal_eq_zero_iff _).1 hψ_zero).resolve_right hne_top
        rw [nonlinearPairing]
        refine setIntegral_eq_zero_of_ae_eq_zero ?_
        filter_upwards [ae_restrict_iff' Ω.isOpen.measurableSet |>.1 hae] with x hx hmem
        simp [hx hmem]
      rw [h0, abs_zero]
      positivity
    · have hb := abs_nonlinearPairing_le_scaled hn hΩ_bdd hp_gt hp_lt φ ψ
        (div_pos hψ_pos hφ_pos)
      have hdiv_pow : (lpNorm p ψ / lpNorm p φ) ^ (-(p - 1)) =
          (lpNorm p φ / lpNorm p ψ) ^ (p - 1) := by
        rw [Real.rpow_neg (div_nonneg hψ_pos.le hφ_pos.le),
          ← Real.inv_rpow (div_nonneg hψ_pos.le hφ_pos.le), inv_div]
      rw [hdiv_pow, Real.div_rpow hφ_pos.le hψ_pos.le] at hb
      have hsimp : ((p - 1) / p) * (lpNorm p ψ / lpNorm p φ * lpNorm p φ ^ p) +
          (1 / p) * (lpNorm p φ ^ (p - 1) / lpNorm p ψ ^ (p - 1) * lpNorm p ψ ^ p) =
          lpNorm p φ ^ (p - 1) * lpNorm p ψ := by
        have hφp : lpNorm p φ ^ p = lpNorm p φ ^ (p - 1) * lpNorm p φ := by
          calc lpNorm p φ ^ p = lpNorm p φ ^ (p - 1 + 1) := by ring_nf
            _ = lpNorm p φ ^ (p - 1) * lpNorm p φ ^ (1 : ℝ) := Real.rpow_add hφ_pos _ _
            _ = lpNorm p φ ^ (p - 1) * lpNorm p φ := by rw [Real.rpow_one]
        have hψp : lpNorm p ψ ^ p = lpNorm p ψ ^ (p - 1) * lpNorm p ψ := by
          calc lpNorm p ψ ^ p = lpNorm p ψ ^ (p - 1 + 1) := by ring_nf
            _ = lpNorm p ψ ^ (p - 1) * lpNorm p ψ ^ (1 : ℝ) := Real.rpow_add hψ_pos _ _
            _ = lpNorm p ψ ^ (p - 1) * lpNorm p ψ := by rw [Real.rpow_one]
        rw [hφp, hψp]
        have hφ_ne : lpNorm p φ ≠ 0 := hφ_pos.ne'
        have hψ1_ne : lpNorm p ψ ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hψ_pos _).ne'
        field_simp [hφ_ne, hψ1_ne]
        ring
      have hfinal : lpNorm p φ ^ (p - 1) * lpNorm p ψ ≤ C_star ^ p * ‖φ‖ ^ (p - 1) * ‖ψ‖ := by
        calc lpNorm p φ ^ (p - 1) * lpNorm p ψ
            ≤ (C_star * ‖φ‖) ^ (p - 1) * (C_star * ‖ψ‖) :=
              mul_le_mul (Real.rpow_le_rpow (lpNorm_nonneg p φ) (hlp_le φ) hp1.le)
                (hlp_le ψ) (lpNorm_nonneg p ψ) (by positivity)
          _ = C_star ^ (p - 1) * ‖φ‖ ^ (p - 1) * C_star * ‖ψ‖ := by
              rw [Real.mul_rpow hC_star_nonneg (norm_nonneg φ)]; ring
          _ = (C_star ^ (p - 1) * C_star) * ‖φ‖ ^ (p - 1) * ‖ψ‖ := by ring
          _ = C_star ^ p * ‖φ‖ ^ (p - 1) * ‖ψ‖ := by
              congr 2
              rcases eq_or_lt_of_le hC_star_nonneg with hC0 | hC_pos
              · simp [← hC0, Real.zero_rpow hp1.ne', Real.zero_rpow hp0.ne']
              · calc C_star ^ (p - 1) * C_star
                    = C_star ^ (p - 1) * C_star ^ (1 : ℝ) := by rw [Real.rpow_one]
                  _ = C_star ^ (p - 1 + 1) := (Real.rpow_add hC_pos _ _).symm
                  _ = C_star ^ p := by ring_nf
      linarith

private lemma lpNorm_add_rpow_eq (hn : 2 < n)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    {p : ℝ} (hp_gt : 2 < p) (hp_lt : p < 2 * (n : ℝ) / ((n : ℝ) - 2))
    (φ h : H10 Ω) :
    ∫ x in Ω, |TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x +
      TauCeti.W1p.value (h : TauCeti.W1p volume Ω 2) x| ^ p = lpNorm p (φ + h) ^ p := by
  obtain ⟨_, hφh_eq⟩ := integrableOn_abs_rpow_and_eq hn hΩ_bdd hp_gt hp_lt (φ + h)
  have hae_add : (TauCeti.W1p.value ((φ + h : H10 Ω) : TauCeti.W1p volume Ω 2) : Space n → ℝ)
      =ᵐ[volume.restrict Ω]
      (TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) : Space n → ℝ) +
      (TauCeti.W1p.value (h : TauCeti.W1p volume Ω 2) : Space n → ℝ) := by
    rw [value_add']; exact Lp.coeFn_add _ _
  refine (setIntegral_congr_ae Ω.isOpen.measurableSet ?_).trans hφh_eq
  filter_upwards [ae_restrict_iff' Ω.isOpen.measurableSet |>.1 hae_add] with x hx hmem
  exact congrArg (fun t : ℝ ↦ |t| ^ p) (hx hmem).symm

private lemma integral_sub_sub_eq {f₁ f₂ f₃ : Space n → ℝ}
    (h₁ : IntegrableOn f₁ Ω volume) (h₂ : IntegrableOn f₂ Ω volume)
    (h₃ : IntegrableOn f₃ Ω volume) :
    IntegrableOn (fun x ↦ f₁ x - f₂ x - f₃ x) Ω volume ∧
    (∫ x in Ω, f₁ x) - (∫ x in Ω, f₂ x) - (∫ x in Ω, f₃ x) =
      ∫ x in Ω, (f₁ x - f₂ x - f₃ x) :=
  ⟨(h₁.sub h₂).sub h₃,
    (congrArg (· - ∫ x in Ω, f₃ x) (integral_sub h₁ h₂).symm).trans
      (integral_sub (h₁.sub h₂) h₃).symm⟩

private lemma scalar_pow_mvt_young_bound {p s₀ : ℝ} (hp_gt : 2 < p) (hs₀_pos : 0 < s₀)
    (y d : ℝ) :
    |(1 / p) * |y + d| ^ p - (1 / p) * |y| ^ p - |y| ^ (p - 2) * y * d| ≤
      (p - 1) * (((p - 2) / p) * s₀ ^ p * (2 : ℝ) ^ p * (|y| ^ p + |d| ^ p) +
        (2 / p) * s₀ ^ (-(p * (p - 2) / 2)) * |d| ^ p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hmvt : |(1 / p) * |y + d| ^ p - (1 / p) * |y| ^ p - |y| ^ (p - 2) * y * d| ≤
      (p - 1) * ((|y| + |d|) ^ (p - 2) * d ^ 2) :=
    (scalar_pow_mvt_bounds hp_gt y d).2.trans_eq (mul_assoc _ _ _)
  have hy := young_pow_sub_two_mul_sq hp_gt
    (mul_nonneg hs₀_pos.le (by positivity : 0 ≤ |y| + |d|))
    (mul_nonneg (Real.rpow_nonneg hs₀_pos.le (-(p - 2) / 2)) (abs_nonneg d))
  simp only [Real.mul_rpow hs₀_pos.le (by positivity : 0 ≤ |y| + |d|),
    Real.mul_rpow (Real.rpow_nonneg hs₀_pos.le (-(p - 2) / 2)) (abs_nonneg d),
    ← Real.rpow_mul hs₀_pos.le] at hy
  have hscale_lhs : s₀ ^ (p - 2) * (|y| + |d|) ^ (p - 2) *
      (s₀ ^ (-(p - 2) / 2 * (2 : ℝ)) * |d| ^ (2 : ℝ)) =
      (|y| + |d|) ^ (p - 2) * d ^ 2 := by
    have htp : s₀ ^ (p - 2) * s₀ ^ (-(p - 2) / 2 * (2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hs₀_pos]
      have hexp : p - 2 + -(p - 2) / 2 * (2 : ℝ) = 0 := by ring
      rw [hexp, Real.rpow_zero]
    have hd2 : |d| ^ (2 : ℝ) = d ^ 2 := by rw [Real.rpow_two, sq_abs]
    calc s₀ ^ (p - 2) * (|y| + |d|) ^ (p - 2) *
          (s₀ ^ (-(p - 2) / 2 * (2 : ℝ)) * |d| ^ (2 : ℝ))
        = (s₀ ^ (p - 2) * s₀ ^ (-(p - 2) / 2 * (2 : ℝ))) *
            ((|y| + |d|) ^ (p - 2) * |d| ^ (2 : ℝ)) := by ring
      _ = (|y| + |d|) ^ (p - 2) * d ^ 2 := by rw [htp, one_mul, hd2]
  rw [hscale_lhs] at hy
  have hsum2 : (|y| + |d|) ^ p ≤ (2 : ℝ) ^ p * (|y| ^ p + |d| ^ p) := by
    calc (|y| + |d|) ^ p ≤ (2 * max |y| |d|) ^ p :=
          Real.rpow_le_rpow (by positivity)
            (by linarith [le_max_left |y| |d|, le_max_right |y| |d|]) hp0.le
      _ = (2 : ℝ) ^ p * max |y| |d| ^ p := Real.mul_rpow zero_le_two (by positivity)
      _ ≤ (2 : ℝ) ^ p * (|y| ^ p + |d| ^ p) := by
          gcongr
          rcases le_total |y| |d| with hab | hba
          · rw [max_eq_right hab]; linarith [Real.rpow_nonneg (abs_nonneg y) p]
          · rw [max_eq_left hba]; linarith [Real.rpow_nonneg (abs_nonneg d) p]
  have hexp_rhs : -(p - 2) / 2 * p = -(p * (p - 2) / 2) := by ring
  rw [hexp_rhs] at hy
  calc |(1 / p) * |y + d| ^ p - (1 / p) * |y| ^ p - |y| ^ (p - 2) * y * d|
      ≤ (p - 1) * ((|y| + |d|) ^ (p - 2) * d ^ 2) := hmvt
    _ ≤ (p - 1) * (((p - 2) / p) * (s₀ ^ p * (|y| + |d|) ^ p) +
          (2 / p) * (s₀ ^ (-(p * (p - 2) / 2)) * |d| ^ p)) :=
        mul_le_mul_of_nonneg_left hy hp1.le
    _ ≤ (p - 1) * (((p - 2) / p) * s₀ ^ p * (2 : ℝ) ^ p * (|y| ^ p + |d| ^ p) +
          (2 / p) * s₀ ^ (-(p * (p - 2) / 2)) * |d| ^ p) := by
        have h1 : ((p - 2) / p) * (s₀ ^ p * (|y| + |d|) ^ p) ≤
            ((p - 2) / p) * s₀ ^ p * (2 : ℝ) ^ p * (|y| ^ p + |d| ^ p) := by
          calc ((p - 2) / p) * (s₀ ^ p * (|y| + |d|) ^ p)
              ≤ ((p - 2) / p) * (s₀ ^ p * ((2 : ℝ) ^ p * (|y| ^ p + |d| ^ p))) := by
                  gcongr
            _ = ((p - 2) / p) * s₀ ^ p * (2 : ℝ) ^ p * (|y| ^ p + |d| ^ p) := by ring
        have h2 : (2 / p) * (s₀ ^ (-(p * (p - 2) / 2)) * |d| ^ p) =
            (2 / p) * s₀ ^ (-(p * (p - 2) / 2)) * |d| ^ p := by ring
        exact mul_le_mul_of_nonneg_left (by linarith [h1, h2]) hp1.le

private lemma integral_rem_bound_of_pointwise {p s₀ : ℝ} (hp_gt : 2 < p) (hs₀_pos : 0 < s₀)
    {f g : Space n → ℝ}
    (hf_int : IntegrableOn (fun x ↦ |f x| ^ p) Ω volume)
    (hg_int : IntegrableOn (fun x ↦ |g x| ^ p) Ω volume)
    (hrem_int : IntegrableOn (fun x ↦ (1 / p) * |f x + g x| ^ p - (1 / p) * |f x| ^ p -
      |f x| ^ (p - 2) * f x * g x) Ω volume) :
    ‖∫ x in Ω, ((1 / p) * |f x + g x| ^ p - (1 / p) * |f x| ^ p -
      |f x| ^ (p - 2) * f x * g x)‖ ≤
    (p - 1) * (((p - 2) / p) * s₀ ^ p * (2 : ℝ) ^ p *
        ((∫ x in Ω, |f x| ^ p) + (∫ x in Ω, |g x| ^ p)) +
      (2 / p) * s₀ ^ (-(p * (p - 2) / 2)) * (∫ x in Ω, |g x| ^ p)) := by
  let c₁ : ℝ := ((p - 2) / p) * s₀ ^ p * (2 : ℝ) ^ p
  let c₂ : ℝ := (2 / p) * s₀ ^ (-(p * (p - 2) / 2))
  calc ‖∫ x in Ω, ((1 / p) * |f x + g x| ^ p - (1 / p) * |f x| ^ p -
          |f x| ^ (p - 2) * f x * g x)‖
      ≤ ∫ x in Ω, ‖(1 / p) * |f x + g x| ^ p - (1 / p) * |f x| ^ p -
          |f x| ^ (p - 2) * f x * g x‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x in Ω, (p - 1) * (c₁ * (|f x| ^ p + |g x| ^ p) + c₂ * |g x| ^ p) := by
        refine setIntegral_mono_on hrem_int.norm
          ((((hf_int.add hg_int).const_mul c₁).add (hg_int.const_mul c₂)).const_mul (p - 1))
          Ω.isOpen.measurableSet fun x _ ↦ ?_
        rw [Real.norm_eq_abs]
        exact scalar_pow_mvt_young_bound hp_gt hs₀_pos (f x) (g x)
    _ = (p - 1) * (c₁ * ((∫ x in Ω, |f x| ^ p) + (∫ x in Ω, |g x| ^ p)) +
          c₂ * (∫ x in Ω, |g x| ^ p)) := by
        rw [integral_const_mul]
        congr 1
        have h1 : ∫ a in Ω, c₁ * (|f a| ^ p + |g a| ^ p) =
            c₁ * ((∫ x in Ω, |f x| ^ p) + (∫ x in Ω, |g x| ^ p)) :=
          (integral_const_mul c₁ (fun a ↦ |f a| ^ p + |g a| ^ p)).trans
            (congrArg (c₁ * ·) (integral_add hf_int hg_int))
        have h2 : ∫ a in Ω, c₂ * |g a| ^ p = c₂ * ∫ x in Ω, |g x| ^ p :=
          integral_const_mul c₂ (fun a ↦ |g a| ^ p)
        exact (integral_add ((hf_int.add hg_int).const_mul c₁) (hg_int.const_mul c₂)).trans
          (congrArg₂ (· + ·) h1 h2)

private lemma abstract_rem_integral_bound {p r₀ Eφ Eψ Eh L : ℝ}
    (hp_gt : 2 < p) (hr₀_pos : 0 < r₀)
    {f g : Space n → ℝ}
    (hf_int : IntegrableOn (fun x ↦ |f x| ^ p) Ω volume)
    (hψ_int : IntegrableOn (fun x ↦ |f x + g x| ^ p) Ω volume)
    (hg_int : IntegrableOn (fun x ↦ |g x| ^ p) Ω volume)
    (hlin_int : IntegrableOn (fun x ↦ |f x| ^ (p - 2) * f x * g x) Ω volume)
    (hf_eq : ∫ x in Ω, |f x| ^ p = Eφ)
    (hψ_eq : ∫ x in Ω, |f x + g x| ^ p = Eψ)
    (hg_eq : ∫ x in Ω, |g x| ^ p = Eh)
    (hlin_eq : ∫ x in Ω, |f x| ^ (p - 2) * f x * g x = L) :
    |(1 / p) * Eψ - (1 / p) * Eφ - L| ≤
    (p - 1) * (((p - 2) / p) * r₀ ^ (2 : ℝ) * (2 : ℝ) ^ p * (Eφ + Eh) +
      (2 / p) * (r₀ ^ (-(p - 2)) * Eh)) := by
  have hp0 : 0 < p := by linarith
  have hi1 : ∫ x in Ω, (1 / p) * |f x + g x| ^ p = (1 / p) * Eψ :=
    (integral_const_mul (1 / p) (fun x ↦ |f x + g x| ^ p)).trans (congrArg ((1 / p) * ·) hψ_eq)
  have hi2 : ∫ x in Ω, (1 / p) * |f x| ^ p = (1 / p) * Eφ :=
    (integral_const_mul (1 / p) (fun x ↦ |f x| ^ p)).trans (congrArg ((1 / p) * ·) hf_eq)
  obtain ⟨hint_rem, hsub_eq⟩ :=
    integral_sub_sub_eq (hψ_int.const_mul (1 / p)) (hf_int.const_mul (1 / p)) hlin_int
  have hdiff_eq : (1 / p) * Eψ - (1 / p) * Eφ - L =
      ∫ x in Ω, ((1 / p) * |f x + g x| ^ p - (1 / p) * |f x| ^ p -
        |f x| ^ (p - 2) * f x * g x) :=
    (congrArg₂ (· - ·) (congrArg₂ (· - ·) hi1.symm hi2.symm) hlin_eq.symm).trans hsub_eq
  let s₀ : ℝ := r₀ ^ (2 / p)
  have hs₀_pos : 0 < s₀ := Real.rpow_pos_of_pos hr₀_pos _
  have hs₀_p : s₀ ^ p = r₀ ^ (2 : ℝ) := by
    dsimp [s₀]
    rw [← Real.rpow_mul hr₀_pos.le, div_mul_cancel₀ _ hp0.ne']
  have hs₀_neg : s₀ ^ (-(p * (p - 2) / 2)) = r₀ ^ (-(p - 2)) := by
    dsimp [s₀]
    rw [← Real.rpow_mul hr₀_pos.le]; congr 1; field_simp
  have h1 : (p - 1) * (((p - 2) / p) * s₀ ^ p * (2 : ℝ) ^ p *
        ((∫ x in Ω, |f x| ^ p) + (∫ x in Ω, |g x| ^ p)) +
      (2 / p) * s₀ ^ (-(p * (p - 2) / 2)) * (∫ x in Ω, |g x| ^ p)) =
      (p - 1) * (((p - 2) / p) * r₀ ^ (2 : ℝ) * (2 : ℝ) ^ p * (Eφ + Eh) +
        (2 / p) * (r₀ ^ (-(p - 2)) * Eh)) := by
    rw [hf_eq, hg_eq, hs₀_p, hs₀_neg]
    ring
  rw [← Real.norm_eq_abs, hdiff_eq]
  exact (integral_rem_bound_of_pointwise hp_gt hs₀_pos hf_int hg_int hint_rem).trans_eq h1

private lemma scalar_rem_sobolev_alg {p C_star nφ nh lφ lh : ℝ}
    (hp_gt : 2 < p) (hC_nonneg : 0 ≤ C_star)
    (hnφ : 0 ≤ nφ) (hnh_pos : 0 < nh) (hnh1 : nh < 1)
    (hlφ_nonneg : 0 ≤ lφ) (hlh_nonneg : 0 ≤ lh)
    (hlφ_le : lφ ≤ C_star * nφ) (hlh_le : lh ≤ C_star * nh) :
    (p - 1) * (((p - 2) / p) * nh ^ (2 : ℝ) * (2 : ℝ) ^ p * (lφ ^ p + lh ^ p) +
      (2 / p) * (nh ^ (-(p - 2)) * lh ^ p)) ≤
    (p - 1) * (((p - 2) / p) *
        ((2 : ℝ) ^ p * C_star ^ p * (nφ + 1) ^ (p - 2) * ((nφ + 1) ^ (2 : ℝ) + 1)) +
      (2 / p) * C_star ^ p) * nh ^ (2 : ℝ) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hφ_b : lφ ^ p ≤ C_star ^ p * nφ ^ p :=
    (Real.rpow_le_rpow hlφ_nonneg hlφ_le hp0.le).trans_eq (Real.mul_rpow hC_nonneg hnφ)
  have hh_b : lh ^ p ≤ C_star ^ p * nh ^ p :=
    (Real.rpow_le_rpow hlh_nonneg hlh_le hp0.le).trans_eq (Real.mul_rpow hC_nonneg hnh_pos.le)
  have hterm2 : nh ^ (-(p - 2)) * lh ^ p ≤ C_star ^ p * nh ^ (2 : ℝ) := by
    calc nh ^ (-(p - 2)) * lh ^ p
        ≤ nh ^ (-(p - 2)) * (C_star ^ p * nh ^ p) :=
          mul_le_mul_of_nonneg_left hh_b (Real.rpow_nonneg hnh_pos.le _)
      _ = C_star ^ p * (nh ^ (-(p - 2)) * nh ^ p) := by ring
      _ = C_star ^ p * nh ^ (2 : ℝ) := by rw [← Real.rpow_add hnh_pos]; ring_nf
  have hφ1 : nφ ^ p ≤ (nφ + 1) ^ (p - 2) * (nφ + 1) ^ (2 : ℝ) := by
    rw [← Real.rpow_add (by positivity : 0 < nφ + 1)]
    have hexp : p - 2 + 2 = p := by ring
    rw [hexp]
    exact Real.rpow_le_rpow hnφ (by linarith) hp0.le
  have hh1_p : nh ^ p ≤ (nφ + 1) ^ (p - 2) * 1 := by
    have hh_le1 : nh ^ p ≤ 1 := Real.rpow_le_one hnh_pos.le hnh1.le hp0.le
    have h1_le : (1 : ℝ) ≤ (nφ + 1) ^ (p - 2) := Real.one_le_rpow (by linarith) hp2.le
    exact (hh_le1.trans_eq (mul_one (1 : ℝ)).symm).trans
      (mul_le_mul_of_nonneg_right h1_le zero_le_one)
  have h2p_bound : (2 : ℝ) ^ p * (lφ ^ p + lh ^ p) ≤
      (2 : ℝ) ^ p * C_star ^ p * (nφ + 1) ^ (p - 2) * ((nφ + 1) ^ (2 : ℝ) + 1) := by
    calc (2 : ℝ) ^ p * (lφ ^ p + lh ^ p)
        ≤ (2 : ℝ) ^ p * (C_star ^ p * nφ ^ p + C_star ^ p * nh ^ p) := by gcongr
      _ = (2 : ℝ) ^ p * C_star ^ p * (nφ ^ p + nh ^ p) := by ring
      _ ≤ (2 : ℝ) ^ p * C_star ^ p *
            ((nφ + 1) ^ (p - 2) * (nφ + 1) ^ (2 : ℝ) + (nφ + 1) ^ (p - 2) * 1) := by
          gcongr
      _ = (2 : ℝ) ^ p * C_star ^ p * (nφ + 1) ^ (p - 2) * ((nφ + 1) ^ (2 : ℝ) + 1) := by ring
  have h1_mul : ((p - 2) / p) * nh ^ (2 : ℝ) * ((2 : ℝ) ^ p * (lφ ^ p + lh ^ p)) ≤
      ((p - 2) / p) * ((2 : ℝ) ^ p * C_star ^ p * (nφ + 1) ^ (p - 2) *
        ((nφ + 1) ^ (2 : ℝ) + 1)) * nh ^ (2 : ℝ) := by
    have ha := mul_le_mul_of_nonneg_left h2p_bound
      (mul_nonneg (by positivity : 0 ≤ (p - 2) / p) (Real.rpow_nonneg hnh_pos.le (2 : ℝ)))
    calc ((p - 2) / p) * nh ^ (2 : ℝ) * ((2 : ℝ) ^ p * (lφ ^ p + lh ^ p))
        ≤ ((p - 2) / p) * nh ^ (2 : ℝ) *
            ((2 : ℝ) ^ p * C_star ^ p * (nφ + 1) ^ (p - 2) * ((nφ + 1) ^ (2 : ℝ) + 1)) := ha
      _ = ((p - 2) / p) * ((2 : ℝ) ^ p * C_star ^ p * (nφ + 1) ^ (p - 2) *
            ((nφ + 1) ^ (2 : ℝ) + 1)) * nh ^ (2 : ℝ) := by ring
  have h2_mul : (2 / p) * (nh ^ (-(p - 2)) * lh ^ p) ≤ (2 / p) * C_star ^ p * nh ^ (2 : ℝ) := by
    have hb' := mul_le_mul_of_nonneg_left hterm2 (by positivity : 0 ≤ 2 / p)
    calc (2 / p) * (nh ^ (-(p - 2)) * lh ^ p)
        ≤ (2 / p) * (C_star ^ p * nh ^ (2 : ℝ)) := hb'
      _ = (2 / p) * C_star ^ p * nh ^ (2 : ℝ) := by ring
  have houter := mul_le_mul_of_nonneg_left (add_le_add h1_mul h2_mul) hp1.le
  calc (p - 1) * (((p - 2) / p) * nh ^ (2 : ℝ) * (2 : ℝ) ^ p * (lφ ^ p + lh ^ p) +
        (2 / p) * (nh ^ (-(p - 2)) * lh ^ p))
      = (p - 1) * (((p - 2) / p) * nh ^ (2 : ℝ) * ((2 : ℝ) ^ p * (lφ ^ p + lh ^ p)) +
          (2 / p) * (nh ^ (-(p - 2)) * lh ^ p)) := by ring
    _ ≤ (p - 1) * (((p - 2) / p) *
            ((2 : ℝ) ^ p * C_star ^ p * (nφ + 1) ^ (p - 2) * ((nφ + 1) ^ (2 : ℝ) + 1)) *
            nh ^ (2 : ℝ) +
          (2 / p) * C_star ^ p * nh ^ (2 : ℝ)) := houter
    _ = (p - 1) * (((p - 2) / p) *
            ((2 : ℝ) ^ p * C_star ^ p * (nφ + 1) ^ (p - 2) * ((nφ + 1) ^ (2 : ℝ) + 1)) +
          (2 / p) * C_star ^ p) * nh ^ (2 : ℝ) := by ring

private lemma integrableOn_add_abs_rpow (hn : 2 < n)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    {p : ℝ} (hp_gt : 2 < p) (hp_lt : p < 2 * (n : ℝ) / ((n : ℝ) - 2))
    (φ h : H10 Ω) :
    IntegrableOn
      (fun x : Space n ↦ |TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x +
        TauCeti.W1p.value (h : TauCeti.W1p volume Ω 2) x| ^ p) Ω volume := by
  obtain ⟨hφh_int, _⟩ := integrableOn_abs_rpow_and_eq hn hΩ_bdd hp_gt hp_lt (φ + h)
  have hae_add : (TauCeti.W1p.value ((φ + h : H10 Ω) : TauCeti.W1p volume Ω 2) : Space n → ℝ)
      =ᵐ[volume.restrict Ω]
      (TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) : Space n → ℝ) +
      (TauCeti.W1p.value (h : TauCeti.W1p volume Ω 2) : Space n → ℝ) :=
    (congrArg (fun u : Lp ℝ 2 (volume.restrict Ω) ↦ (u : Space n → ℝ))
      (value_add' φ h)).eventuallyEq.trans (Lp.coeFn_add _ _)
  refine IntegrableOn.congr_fun_ae hφh_int ?_
  filter_upwards [hae_add] with x hx
  exact congrArg (fun t : ℝ ↦ |t| ^ p) hx

private lemma nonlinearEnergy_rem_le_of_norm_pos (hn : 2 < n)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    {p : ℝ} (hp_gt : 2 < p) (hp_lt : p < 2 * (n : ℝ) / ((n : ℝ) - 2))
    (φ h : H10 Ω) (hh_pos : 0 < ‖h‖) (hh1 : ‖h‖ < 1) :
    |(1 / p) * lpNorm p (φ + h) ^ p - (1 / p) * lpNorm p φ ^ p -
      nonlinearPairing p φ h| ≤
    (p - 1) * (((p - 2) / p) *
        ((2 : ℝ) ^ p * sobolevConst Ω p ^ p * (‖φ‖ + 1) ^ (p - 2) * ((‖φ‖ + 1) ^ (2 : ℝ) + 1)) +
      (2 / p) * sobolevConst Ω p ^ p) * ‖h‖ ^ (2 : ℝ) := by
  let C_star := sobolevConst Ω p
  have hC_star_nonneg : 0 ≤ C_star := by
    dsimp [C_star, sobolevConst]; exact Real.sInf_nonneg fun C hC ↦ hC.1
  have hlp_le : ∀ u : H10 Ω, lpNorm p u ≤ C_star * ‖u‖ := fun u ↦
    (lpNorm_le_sobolevConst_mul_gradNorm hn hΩ_bdd hp_gt hp_lt u).trans
      (mul_le_mul_of_nonneg_left (gradNorm_le_norm' u) hC_star_nonneg)
  obtain ⟨hφ_int, hφ_eq⟩ := integrableOn_abs_rpow_and_eq hn hΩ_bdd hp_gt hp_lt φ
  obtain ⟨hh_int, hh_eq⟩ := integrableOn_abs_rpow_and_eq hn hΩ_bdd hp_gt hp_lt h
  have hlin_int := nonlinearPairing_integrableOn hn hΩ_bdd hp_gt hp_lt φ h
  have hψ_int := integrableOn_add_abs_rpow hn hΩ_bdd hp_gt hp_lt φ h
  have h_int_bound := abstract_rem_integral_bound hp_gt hh_pos hφ_int hψ_int hh_int hlin_int
    hφ_eq (lpNorm_add_rpow_eq hn hΩ_bdd hp_gt hp_lt φ h) hh_eq rfl
  exact h_int_bound.trans (scalar_rem_sobolev_alg hp_gt hC_star_nonneg
    (norm_nonneg φ) hh_pos hh1 (lpNorm_nonneg p φ) (lpNorm_nonneg p h)
    (hlp_le φ) (hlp_le h))

private lemma nonlinearEnergy_rem_le (hn : 2 < n)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    {p : ℝ} (hp_gt : 2 < p) (hp_lt : p < 2 * (n : ℝ) / ((n : ℝ) - 2))
    (φ h : H10 Ω) (hh1 : ‖h‖ < 1) :
    |(1 / p) * lpNorm p (φ + h) ^ p - (1 / p) * lpNorm p φ ^ p -
      nonlinearPairing p φ h| ≤
    (p - 1) * (((p - 2) / p) *
        ((2 : ℝ) ^ p * sobolevConst Ω p ^ p * (‖φ‖ + 1) ^ (p - 2) * ((‖φ‖ + 1) ^ (2 : ℝ) + 1)) +
      (2 / p) * sobolevConst Ω p ^ p) * ‖h‖ ^ (2 : ℝ) := by
  rcases eq_or_lt_of_le (norm_nonneg h) with hh0 | hh_pos
  · have hh_eq0 : h = 0 := norm_eq_zero.1 hh0.symm
    have hadd0 : φ + h = φ := by rw [hh_eq0]; exact add_zero φ
    have hlin0 : nonlinearPairing p φ h = 0 := by
      rw [hh_eq0, nonlinearPairing]
      refine setIntegral_eq_zero_of_ae_eq_zero ?_
      have hae : (TauCeti.W1p.value ((0 : H10 Ω) : TauCeti.W1p volume Ω 2) : Space n → ℝ) =ᵐ[
          volume.restrict Ω] 0 := by
        simp only [← TauCeti.W1p.valueL_apply, Submodule.coe_zero, map_zero]
        exact Lp.coeFn_zero _ _ _
      filter_upwards [ae_restrict_iff' Ω.isOpen.measurableSet |>.1 hae] with x hx hmem
      have hx0 : TauCeti.W1p.value (0 : TauCeti.W1p volume Ω 2) x = 0 := by
        simpa only [Submodule.coe_zero, Pi.zero_apply] using hx hmem
      rw [Submodule.coe_zero, hx0, mul_zero]
    rw [hadd0, hlin0, ← hh0]
    simp [Real.zero_rpow two_ne_zero]
  · exact nonlinearEnergy_rem_le_of_norm_pos hn hΩ_bdd hp_gt hp_lt φ h hh_pos hh1

private lemma nonlinearPairing_add_right (hn : 2 < n)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    {p : ℝ} (hp_gt : 2 < p) (hp_lt : p < 2 * (n : ℝ) / ((n : ℝ) - 2))
    (φ ψ₁ ψ₂ : H10 Ω) :
    nonlinearPairing p φ (ψ₁ + ψ₂) = nonlinearPairing p φ ψ₁ + nonlinearPairing p φ ψ₂ := by
  rw [nonlinearPairing, nonlinearPairing, nonlinearPairing, ← integral_add
    (nonlinearPairing_integrableOn hn hΩ_bdd hp_gt hp_lt φ ψ₁)
    (nonlinearPairing_integrableOn hn hΩ_bdd hp_gt hp_lt φ ψ₂)]
  refine setIntegral_congr_ae Ω.isOpen.measurableSet ?_
  have hae : (TauCeti.W1p.value ((ψ₁ + ψ₂ : H10 Ω) : TauCeti.W1p volume Ω 2) : Space n → ℝ)
      =ᵐ[volume.restrict Ω]
      (TauCeti.W1p.value (ψ₁ : TauCeti.W1p volume Ω 2) : Space n → ℝ) +
      (TauCeti.W1p.value (ψ₂ : TauCeti.W1p volume Ω 2) : Space n → ℝ) := by
    rw [value_add']; exact Lp.coeFn_add _ _
  filter_upwards [ae_restrict_iff' Ω.isOpen.measurableSet |>.1 hae] with x hx hmem
  simp only [hx hmem, Pi.add_apply]; ring

private lemma nonlinearPairing_smul_right {p : ℝ} (φ : H10 Ω) (c : ℝ) (ψ : H10 Ω) :
    nonlinearPairing p φ (c • ψ) = c * nonlinearPairing p φ ψ := by
  rw [nonlinearPairing, nonlinearPairing, ← integral_const_mul]
  refine setIntegral_congr_ae Ω.isOpen.measurableSet ?_
  have hae : (TauCeti.W1p.value ((c • ψ : H10 Ω) : TauCeti.W1p volume Ω 2) : Space n → ℝ)
      =ᵐ[volume.restrict Ω]
      c • (TauCeti.W1p.value (ψ : TauCeti.W1p volume Ω 2) : Space n → ℝ) := by
    rw [value_smul']; exact Lp.coeFn_smul _ _
  filter_upwards [ae_restrict_iff' Ω.isOpen.measurableSet |>.1 hae] with x hx hmem
  simp only [hx hmem, Pi.smul_apply, smul_eq_mul]; ring

private lemma nonlinearPairing_locally_bounded (hn : 2 < n)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    {p : ℝ} (hp_gt : 2 < p) (hp_lt : p < 2 * (n : ℝ) / ((n : ℝ) - 2)) (R : ℝ≥0) :
    ∃ M : ℝ≥0, ∀ x ∈ Metric.closedBall (0 : H10 Ω) R, ∀ y : H10 Ω,
      |nonlinearPairing p x y| ≤ (M : ℝ) * ‖y‖ := by
  have hp1 : 0 < p - 1 := by linarith
  let C_star := sobolevConst Ω p
  have hC_star_nonneg : 0 ≤ C_star := by
    dsimp [C_star, sobolevConst]; exact Real.sInf_nonneg fun C hC ↦ hC.1
  refine ⟨⟨C_star ^ p * (R : ℝ) ^ (p - 1), by positivity⟩, fun x hx y ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hpow : ‖x‖ ^ (p - 1) ≤ (R : ℝ) ^ (p - 1) :=
    Real.rpow_le_rpow (norm_nonneg x) hx hp1.le
  calc |nonlinearPairing p x y|
      ≤ C_star ^ p * ‖x‖ ^ (p - 1) * ‖y‖ := abs_nonlinearPairing_le hn hΩ_bdd hp_gt hp_lt x y
    _ ≤ C_star ^ p * (R : ℝ) ^ (p - 1) * ‖y‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) (norm_nonneg y)

private lemma nonlinearEnergy_locally_quadratic (hn : 2 < n)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    {p : ℝ} (hp_gt : 2 < p) (hp_lt : p < 2 * (n : ℝ) / ((n : ℝ) - 2)) (R : ℝ≥0) :
    ∃ K : ℝ≥0, ∀ x ∈ Metric.closedBall (0 : H10 Ω) R, ∀ h : H10 Ω, ‖h‖ < 1 →
      |(1 / p) * lpNorm p (x + h) ^ p - (1 / p) * lpNorm p x ^ p - nonlinearPairing p x h| ≤
        (K : ℝ) * ‖h‖ ^ 2 := by
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  let C_star := sobolevConst Ω p
  have hC_star_nonneg : 0 ≤ C_star := by
    dsimp [C_star, sobolevConst]; exact Real.sInf_nonneg fun C hC ↦ hC.1
  refine ⟨⟨(p - 1) * (((p - 2) / p) *
        ((2 : ℝ) ^ p * C_star ^ p * ((R : ℝ) + 1) ^ (p - 2) * (((R : ℝ) + 1) ^ (2 : ℝ) + 1)) +
      (2 / p) * C_star ^ p), by positivity⟩, fun x hx h hh1 ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hrem := nonlinearEnergy_rem_le hn hΩ_bdd hp_gt hp_lt x h hh1
  have hsq : ‖h‖ ^ (2 : ℝ) = ‖h‖ ^ 2 := Real.rpow_two ‖h‖
  rw [hsq] at hrem
  have hmono1 : (‖x‖ + 1) ^ (p - 2) ≤ ((R : ℝ) + 1) ^ (p - 2) :=
    Real.rpow_le_rpow (by positivity) (by linarith) hp2.le
  have hmono2 : (‖x‖ + 1) ^ (2 : ℝ) ≤ ((R : ℝ) + 1) ^ (2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith) zero_le_two
  have hcoef : (p - 1) * (((p - 2) / p) *
        ((2 : ℝ) ^ p * C_star ^ p * (‖x‖ + 1) ^ (p - 2) * ((‖x‖ + 1) ^ (2 : ℝ) + 1)) +
      (2 / p) * C_star ^ p) ≤
      (p - 1) * (((p - 2) / p) *
        ((2 : ℝ) ^ p * C_star ^ p * ((R : ℝ) + 1) ^ (p - 2) * (((R : ℝ) + 1) ^ (2 : ℝ) + 1)) +
      (2 / p) * C_star ^ p) := by
    gcongr
  exact hrem.trans (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _))

/-- Primitive integration of the semilinear source pairing:
$$\int_0^t \int_\Omega |u(\tau)|^{p-2} u(\tau) u_t(\tau)\,dx\,d\tau =
\frac{1}{p}\|u(t)\|_p^p - \frac{1}{p}\|u_0\|_p^p.$$ -/
theorem integral_nonlinearPairing_primitive
    (hn : 2 < n) (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    {p : ℝ} (hp_gt : 2 < p) (hp_lt : p < 2 * (n : ℝ) / ((n : ℝ) - 2))
    {u₀ : H10 Ω} {u u_t : ℝ → H10 Ω} {t : ℝ} (ht : 0 ≤ t)
    (hut : IntervalIntegrable u_t volume 0 t)
    (hu_prim : ∀ τ ∈ Icc 0 t, u τ = u₀ + ∫ σ in (0 : ℝ)..τ, u_t σ) :
    ∫ τ in (0 : ℝ)..t, nonlinearPairing p (u τ) (u_t τ) =
      (1 / p) * lpNorm p (u t) ^ p - (1 / p) * lpNorm p u₀ ^ p :=
  integral_taylor2_comp_primitive (F := fun ψ : H10 Ω ↦ (1 / p) * lpNorm p ψ ^ p)
    ht hut hu_prim (nonlinearPairing_add_right hn hΩ_bdd hp_gt hp_lt)
    nonlinearPairing_smul_right
    (nonlinearPairing_locally_bounded hn hΩ_bdd hp_gt hp_lt)
    (nonlinearEnergy_locally_quadratic hn hΩ_bdd hp_gt hp_lt)

/-- Interval integrability of $\int_\Omega |u(\tau)|^{p-2} u(\tau) u_t(\tau)\,dx$ on $[0, t]$. -/
theorem intervalIntegrable_nonlinearPairing_primitive
    (hn : 2 < n) (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    {p : ℝ} (hp_gt : 2 < p) (hp_lt : p < 2 * (n : ℝ) / ((n : ℝ) - 2))
    {u₀ : H10 Ω} {u u_t : ℝ → H10 Ω} {t : ℝ} (ht : 0 ≤ t)
    (hut : IntervalIntegrable u_t volume 0 t)
    (hu_prim : ∀ τ ∈ Icc 0 t, u τ = u₀ + ∫ σ in (0 : ℝ)..τ, u_t σ) :
    IntervalIntegrable (fun τ ↦ nonlinearPairing p (u τ) (u_t τ)) volume 0 t :=
  intervalIntegrable_taylor2_comp_primitive
    (F := fun ψ : H10 Ω ↦ (1 / p) * lpNorm p ψ ^ p) ht hut hu_prim
    (nonlinearPairing_add_right hn hΩ_bdd hp_gt hp_lt)
    nonlinearPairing_smul_right
    (nonlinearPairing_locally_bounded hn hΩ_bdd hp_gt hp_lt)
    (nonlinearEnergy_locally_quadratic hn hΩ_bdd hp_gt hp_lt)

end NonlinearFDeriv

end Papers.arxiv_2405_11707
