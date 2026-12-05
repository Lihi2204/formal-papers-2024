module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: el Houcein el Abdalaoui, Michael Lin, "Mean
   ergodic theorems in $L^r(\mu)$ and $H^r(\mathbb T)$, $0<r<1$", arXiv:2401.00567,
   https://arxiv.org/abs/2401.00567. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00567.HardyCircleAux

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Dynamics.Ergodic.AddCircleAdd
import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic
import TauCeti.Probability.Distributions.Uniform.AddCircle

/-!
# Coboundedness of Cesàro Averages for $(1 - e^{it})^{-1} - 1$ (`arXiv:2401.00567`, §3)

Proves `cobounded_cesaroAvg_ae`: for every irrational rotation $\alpha$, the Cesàro averages
$M_n(T_\alpha)f$ of $f(t) = (1 - e^{it})^{-1} - 1$ have bounded subsequences almost everywhere on
$\mathbb{T}$ (specifically, $\liminf_{n\to\infty} |M_n(T_\alpha)f(t)| < \infty$ a.e. via
continued-fraction approximations and roots-of-unity cancellation).

## Main declarations
- `cobounded_cesaroAvg_ae`: along every irrational circle rotation $\alpha$, the sequence
  $n \mapsto \|M_n(T_\alpha)f(t)\|$ for $f(t) = (1 - e^{it})^{-1} - 1$ is cobounded a.e.

## Source correspondence
Supporting a.e. coboundedness bound for the Section 3 `Remark 1` / `Corollary \ref{MET}`
counterexample in `main.tex`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology

namespace Papers.arxiv_2401_00567

section CoboundedCesaroAvg

private lemma uCoord_coe_eq_of_mem_Ico {y : ℝ}
    (hy : y ∈ Set.Ico (-(1 / 2) : ℝ) (1 / 2)) :
    uCoord (y : UnitAddCircle) = y := by
  have h0 : ((uCoord (y : UnitAddCircle) - y : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, coe_uCoord, sub_self]
  rw [AddCircle.coe_eq_zero_iff] at h0
  obtain ⟨m, hm⟩ := h0
  rw [zsmul_eq_mul, mul_one] at hm
  have h1 := uCoord_mem (y : UnitAddCircle)
  have hm0 : m = 0 := by
    by_contra hne
    rcases Int.lt_or_lt_of_ne hne with hm1 | hm1
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
      linarith [h1.1, hy.2]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      linarith [h1.2, hy.1]
  subst hm0
  simp at hm
  linarith

private lemma four_mul_abs_uCoord_le_norm (s : UnitAddCircle) :
    4 * |uCoord s| ≤ ‖1 - (AddCircle.toCircle s : ℂ)‖ := by
  rw [norm_one_sub_toCircle_eq]
  have habs_pi : |Real.pi * uCoord s| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have h1 := uCoord_mem s
    have h2 : |uCoord s| ≤ 1 / 2 := abs_le.mpr ⟨h1.1, h1.2.le⟩
    nlinarith [Real.pi_pos]
  have hsin := Real.mul_abs_le_abs_sin habs_pi
  rw [abs_mul, abs_of_pos Real.pi_pos,
    show 2 / Real.pi * (Real.pi * |uCoord s|) = 2 * |uCoord s| by
      field_simp [Real.pi_pos.ne']] at hsin
  linarith

private lemma abs_uCoord_sub_coe_ge (s : UnitAddCircle) (y : ℝ) :
    |uCoord s| - |y| ≤ |uCoord (s + (y : UnitAddCircle))| := by
  have hus := uCoord_mem s
  have hus_abs : |uCoord s| ≤ 1 / 2 := abs_le.mpr ⟨hus.1, hus.2.le⟩
  by_cases hy : 1 / 2 ≤ |y|
  · linarith [abs_nonneg (uCoord (s + (y : UnitAddCircle)))]
  · push Not at hy
    have hy_lt := abs_lt.mp hy
    set v : ℝ := uCoord s + y
    have hv_coe : (v : UnitAddCircle) = s + (y : UnitAddCircle) := by
      rw [show v = uCoord s + y from rfl, AddCircle.coe_add, coe_uCoord]
    by_cases hv_lo : v < -(1 / 2)
    · have hm : v + 1 ∈ Set.Ico (-(1 / 2) : ℝ) (1 / 2) :=
        ⟨by linarith [hus.1, hy_lt.1], by linarith⟩
      have hcoe : ((v + 1 : ℝ) : UnitAddCircle) = s + (y : UnitAddCircle) := by
        rw [← hv_coe, AddCircle.coe_add, AddCircle.coe_period, add_zero]
      have heq : uCoord (s + (y : UnitAddCircle)) = v + 1 := by
        rw [← hcoe]; exact uCoord_coe_eq_of_mem_Ico hm
      have hy_neg : y < 0 := by
        have hv' : uCoord s + y < -(1 / 2) := hv_lo
        linarith [hus.1]
      rw [heq, abs_of_pos (by dsimp [v]; linarith [hus.1, hy_lt.1] : 0 < v + 1),
        abs_of_neg hy_neg]
      rcases le_total 0 (uCoord s) with hs0 | hs0
      · rw [abs_of_nonneg hs0]; dsimp [v]; linarith
      · rw [abs_of_nonpos hs0]; dsimp [v]; linarith [hus.1]
    · push Not at hv_lo
      by_cases hv_hi : 1 / 2 ≤ v
      · have hm : v - 1 ∈ Set.Ico (-(1 / 2) : ℝ) (1 / 2) :=
          ⟨by linarith, by linarith [hus.2, hy_lt.2]⟩
        have hcoe : ((v - 1 : ℝ) : UnitAddCircle) = s + (y : UnitAddCircle) := by
          rw [← hv_coe, AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
        have heq : uCoord (s + (y : UnitAddCircle)) = v - 1 := by
          rw [← hcoe]; exact uCoord_coe_eq_of_mem_Ico hm
        have hy_pos : 0 < y := by
          have hv' : 1 / 2 ≤ uCoord s + y := hv_hi
          linarith [hus.2]
        rw [heq, abs_of_neg (by dsimp [v]; linarith [hus.2, hy_lt.2] : v - 1 < 0),
          abs_of_pos hy_pos]
        rcases le_total 0 (uCoord s) with hs0 | hs0
        · rw [abs_of_nonneg hs0]; dsimp [v]; linarith [hus.2]
        · rw [abs_of_nonpos hs0]; dsimp [v]; linarith
      · push Not at hv_hi
        have heq : uCoord (s + (y : UnitAddCircle)) = v := by
          rw [← hv_coe]; exact uCoord_coe_eq_of_mem_Ico ⟨hv_lo, hv_hi⟩
        rw [heq]
        have htri := abs_add_le (uCoord s + y) (-y)
        rw [add_neg_cancel_right, abs_neg] at htri
        linarith

private lemma sum_roots_of_unity (q : ℕ) (p : ℤ) (hcop : IsCoprime p (q : ℤ))
    (hq : 1 ≤ q) (w : ℂ)
    (hw : ∀ k ∈ Finset.range q,
      (AddCircle.toCircle (((k : ℝ) * (p : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) : ℂ) * w ≠ 1) :
    1 - w ^ q ≠ 0 ∧
      ∑ k ∈ Finset.range q,
        (1 - (AddCircle.toCircle (((k : ℝ) * (p : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) : ℂ) * w)⁻¹ =
        (q : ℂ) / (1 - w ^ q) := by
  let ζ : ℂ := (AddCircle.toCircle (((p : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) : ℂ)
  have hζk : ∀ k : ℕ,
      (AddCircle.toCircle (((k : ℝ) * (p : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) : ℂ) =
        ζ ^ k := fun k ↦ by
    simp only [ζ, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hζq : ζ ^ q = 1 := by
    simp only [ζ, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, ← Complex.exp_nat_mul]
    have harg : (q : ℂ) * ((2 * Real.pi * ((p : ℝ) / (q : ℝ)) : ℝ) * Complex.I) =
        (p : ℤ) * (2 * ↑Real.pi * Complex.I) := by
      have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hq0]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  have hterm : ∀ k ∈ Finset.range q,
      (1 - w ^ q) * (1 - ζ ^ k * w)⁻¹ = ∑ j ∈ Finset.range q, (ζ ^ j) ^ k * w ^ j := by
    intro k hk
    have hne : 1 - ζ ^ k * w ≠ 0 := sub_ne_zero.mpr
      (by rw [← hζk k]; exact (hw k hk).symm)
    have hgeom : (1 - ζ ^ k * w) * ∑ j ∈ Finset.range q, (ζ ^ k * w) ^ j = 1 - w ^ q := by
      have hg := geom_sum_mul (ζ ^ k * w) q
      have hpow : (ζ ^ k * w) ^ q = w ^ q := by
        rw [mul_pow, pow_right_comm, hζq, one_pow, one_mul]
      calc (1 - ζ ^ k * w) * ∑ j ∈ Finset.range q, (ζ ^ k * w) ^ j
          = -((∑ j ∈ Finset.range q, (ζ ^ k * w) ^ j) * (ζ ^ k * w - 1)) := by ring
        _ = -((ζ ^ k * w) ^ q - 1) := by rw [hg]
        _ = 1 - w ^ q := by rw [hpow]; ring
    have hid : (1 - w ^ q) * (1 - ζ ^ k * w)⁻¹ = ∑ j ∈ Finset.range q, (ζ ^ k * w) ^ j :=
      ((eq_mul_inv_iff_mul_eq₀ hne).mpr (by rw [mul_comm, hgeom])).symm
    rw [hid]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, pow_right_comm]
  have hprod_id : (1 - w ^ q) * ∑ k ∈ Finset.range q,
      (1 - (AddCircle.toCircle (((k : ℝ) * (p : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) : ℂ) * w)⁻¹ =
        (q : ℂ) := by
    calc (1 - w ^ q) * ∑ k ∈ Finset.range q,
          (1 - (AddCircle.toCircle
            (((k : ℝ) * (p : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) : ℂ) * w)⁻¹
        = ∑ k ∈ Finset.range q, (1 - w ^ q) * (1 - ζ ^ k * w)⁻¹ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [hζk k]
      _ = ∑ k ∈ Finset.range q, ∑ j ∈ Finset.range q, (ζ ^ j) ^ k * w ^ j :=
          Finset.sum_congr rfl hterm
      _ = ∑ j ∈ Finset.range q, (∑ k ∈ Finset.range q, (ζ ^ j) ^ k) * w ^ j := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_mul]
      _ = (q : ℂ) := by
          rw [Finset.sum_eq_single 0]
          · simp
          · intro j hj hj0
            have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
            have hjq : j < q := Finset.mem_range.mp hj
            have hζj_ne : ζ ^ j ≠ 1 := by
              intro h1
              have hexp : Complex.exp (((2 * Real.pi * ((j : ℝ) * (p : ℝ) / (q : ℝ)) : ℝ) : ℂ) *
                  Complex.I) = 1 := by
                rw [← h1]
                dsimp only [ζ]
                rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, ← Complex.exp_nat_mul]
                congr 1; push_cast; ring
              rw [Complex.exp_eq_one_iff] at hexp
              obtain ⟨m, hm⟩ := hexp
              have him := congrArg Complex.im hm
              simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.I_im, mul_one,
                Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, sub_zero, Complex.intCast_im,
                Complex.intCast_re, Complex.re_ofNat, Complex.im_ofNat] at him
              have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              have hreq : (j : ℝ) * (p : ℝ) / (q : ℝ) = (m : ℝ) :=
                mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
              have hieq : (j : ℤ) * p = (q : ℤ) * m := by
                have : ((j : ℝ) * (p : ℝ)) = (q : ℝ) * (m : ℝ) := by
                  rw [mul_comm (q : ℝ) (m : ℝ)]; exact (div_eq_iff hq_ne).mp hreq
                exact_mod_cast this
              have hdvd : (q : ℤ) ∣ (j : ℤ) := hcop.symm.dvd_of_dvd_mul_right ⟨m, hieq⟩
              have hle := Int.le_of_dvd (Int.natCast_pos.mpr hj1) hdvd
              omega
            rw [geom_sum_eq hζj_ne, pow_right_comm, hζq, one_pow, sub_self, zero_div, zero_mul]
          · intro h0; exact absurd (Finset.mem_range.mpr hq) h0
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1wq : 1 - w ^ q ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hprod_id; exact hq_ne hprod_id.symm
  exact ⟨h1wq, eq_div_of_mul_eq h1wq (by rw [mul_comm, hprod_id])⟩

private lemma rational_orbit_data {q : ℕ} (p : ℤ) (hcop : IsCoprime p (q : ℤ))
    (hq4 : 4 ≤ q) {δ : ℝ} (hδ0 : 0 < δ) (hδ_le : δ ≤ 1 / 20) (s : UnitAddCircle)
    (hnot1 : ∀ k ∈ Finset.range q, δ / q ≤ uDist (s + ((k : ℝ) * (p : ℝ) / (q : ℝ) : ℝ))) :
    ∃ r_k : ℕ → ℕ, (∀ k, r_k k < q) ∧ Set.InjOn r_k (Finset.range q) ∧
      4 * δ ≤ ‖1 - (AddCircle.toCircle s : ℂ) ^ q‖ ∧
      (∀ k ∈ Finset.range q,
        ((min (r_k k) (q - 1 - r_k k) : ℕ) : ℝ) / q ≤
          |uCoord (s + ((k : ℝ) * (p : ℝ) / (q : ℝ) : ℝ))|) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  let u : ℝ := (AddCircle.equivIco (1 : ℝ) 0 s : ℝ)
  have hu_mem : u ∈ Set.Ico (0 : ℝ) 1 := by
    have h := (AddCircle.equivIco (1 : ℝ) 0 s).2; simpa using h
  have hu_coe : (u : UnitAddCircle) = s := AddCircle.coe_equivIco (a := 0) (y := s)
  let n₀ : ℤ := ⌊(q : ℝ) * u⌋
  let η : ℝ := u - (n₀ : ℝ) / (q : ℝ)
  have hη_lo : 0 ≤ η := by
    dsimp [η, n₀]; have := Int.floor_le ((q : ℝ) * u)
    rw [sub_nonneg, div_le_iff₀ hq_pos]; linarith
  have hη_hi : η < 1 / (q : ℝ) := by
    dsimp [η, n₀]; have := Int.lt_floor_add_one ((q : ℝ) * u)
    rw [sub_lt_iff_lt_add', ← add_div, lt_div_iff₀ hq_pos]; linarith
  let z_k : ℕ → ℤ := fun k ↦ n₀ + (k : ℤ) * p
  let r_k : ℕ → ℕ := fun k ↦ (z_k k % (q : ℤ)).toNat
  have hr_cast : ∀ k, (r_k k : ℤ) = z_k k % (q : ℤ) := fun k ↦
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hq_pos.ne'))
  have hr_lt : ∀ k, r_k k < q := fun k ↦ by
    have hlt := Int.emod_lt_of_pos (z_k k) (by exact_mod_cast hq_pos : (0 : ℤ) < q)
    have hr_eq := hr_cast k
    omega
  have hr_inj : Set.InjOn r_k (Finset.range q) := by
    intro k₁ hk₁ k₂ hk₂ heq
    have hm : (z_k k₁) % (q : ℤ) = (z_k k₂) % (q : ℤ) := by rw [← hr_cast k₁, ← hr_cast k₂, heq]
    have hdvd : (q : ℤ) ∣ ((k₁ : ℤ) - (k₂ : ℤ)) * p := by
      have hsub : z_k k₁ - z_k k₂ = ((k₁ : ℤ) - (k₂ : ℤ)) * p := by dsimp [z_k]; ring
      rw [← hsub]
      exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hm)
    have hdvd2 : (q : ℤ) ∣ (k₁ : ℤ) - (k₂ : ℤ) := hcop.symm.dvd_of_dvd_mul_right hdvd
    obtain ⟨t, ht⟩ := hdvd2
    have h1 := Finset.mem_range.mp hk₁; have h2 := Finset.mem_range.mp hk₂
    have ht0 : t = 0 := by nlinarith
    subst ht0; omega
  have hr_img : (Finset.range q).image r_k = Finset.range q :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun k _ ↦
      Finset.mem_range.mpr (hr_lt k)) (by rw [Finset.card_image_of_injOn hr_inj])
  let y_k : ℕ → ℝ := fun k ↦ (r_k k : ℝ) / (q : ℝ) + η
  have hy_mem : ∀ k, y_k k ∈ Set.Ico (0 : ℝ) 1 := fun k ↦ by
    have hr1 : (r_k k : ℝ) ≤ (q : ℝ) - 1 := by
      have h1 : ((r_k k + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast (hr_lt k)
      push_cast at h1; linarith
    refine ⟨by positivity, ?_⟩
    calc (r_k k : ℝ) / (q : ℝ) + η < ((q : ℝ) - 1) / (q : ℝ) + 1 / (q : ℝ) :=
          add_lt_add_of_le_of_lt (div_le_div_of_nonneg_right hr1 hq_pos.le) hη_hi
      _ = 1 := by field_simp [hq_pos.ne']; ring
  have hs_y : ∀ k : ℕ, s + ((k : ℝ) * (p : ℝ) / (q : ℝ) : ℝ) = (y_k k : UnitAddCircle) :=
    fun k ↦ by
      let d := z_k k / (q : ℤ)
      have hdiv : z_k k = (q : ℤ) * d + (r_k k : ℤ) := by
        rw [hr_cast k]; exact (Int.mul_ediv_add_emod (z_k k) q).symm
      have hreal : u + (k : ℝ) * (p : ℝ) / (q : ℝ) = y_k k + (d : ℝ) := by
        have hqR : (q : ℝ) ≠ 0 := hq_pos.ne'
        have hzR : (z_k k : ℝ) = (q : ℝ) * (d : ℝ) + (r_k k : ℝ) := by exact_mod_cast hdiv
        calc u + (k : ℝ) * (p : ℝ) / (q : ℝ)
            = η + (n₀ : ℝ) / (q : ℝ) + (k : ℝ) * (p : ℝ) / (q : ℝ) := by dsimp [η]; ring
          _ = η + (z_k k : ℝ) / (q : ℝ) := by dsimp [z_k]; push_cast; ring
          _ = y_k k + (d : ℝ) := by dsimp [y_k]; rw [hzR]; field_simp [hqR]; ring
      rw [← hu_coe, ← AddCircle.coe_add, hreal, AddCircle.coe_add, ← zsmul_one,
        AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
  have huCoord_y : ∀ k, uCoord (y_k k : UnitAddCircle) =
      if y_k k < 1 / 2 then y_k k else y_k k - 1 := fun k ↦ by
    split_ifs with hhalf
    · exact uCoord_coe_eq_of_mem_Ico ⟨by linarith [(hy_mem k).1], hhalf⟩
    · push Not at hhalf
      have hcoe : (y_k k : UnitAddCircle) = ((y_k k - 1 : ℝ) : UnitAddCircle) := by
        rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
      rw [hcoe]
      exact uCoord_coe_eq_of_mem_Ico ⟨by linarith, by linarith [(hy_mem k).2]⟩
  have hη_ge : δ / q ≤ η := by
    have h0 := hr_img.symm ▸ Finset.mem_range.mpr (by omega : 0 < q)
    obtain ⟨k₀, hk₀, hk₀_eq⟩ := Finset.mem_image.mp h0
    have hy0 : y_k k₀ = η := by simp [y_k, hk₀_eq]
    have hd := hnot1 k₀ hk₀
    rw [hs_y k₀, hy0] at hd
    have hle := uDist_coe_le η
    rw [abs_of_nonneg hη_lo] at hle
    exact hd.trans hle
  have hη_le : η ≤ (1 - δ) / q := by
    have hq1 := hr_img.symm ▸ Finset.mem_range.mpr (by omega : q - 1 < q)
    obtain ⟨k₁, hk₁, hk₁_eq⟩ := Finset.mem_image.mp hq1
    have hy1 : y_k k₁ = 1 - (1 / (q : ℝ) - η) := by
      dsimp [y_k]; rw [hk₁_eq, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
      field_simp [hq_pos.ne']; ring
    have hd := hnot1 k₁ hk₁
    rw [hs_y k₁, hy1] at hd
    have hcoe : ((1 - (1 / (q : ℝ) - η) : ℝ) : UnitAddCircle) =
        ((-(1 / (q : ℝ) - η) : ℝ) : UnitAddCircle) := by
      rw [AddCircle.coe_sub, AddCircle.coe_period, zero_sub, AddCircle.coe_neg]
    rw [hcoe] at hd
    have hle := uDist_coe_le (-(1 / (q : ℝ) - η))
    rw [abs_neg, abs_of_nonneg (by linarith)] at hle
    have h1 := hd.trans hle
    have hmul := mul_le_mul_of_nonneg_right h1 hq_pos.le
    rw [div_mul_cancel₀ _ hq_pos.ne', sub_mul, div_mul_cancel₀ _ hq_pos.ne'] at hmul
    rw [le_div_iff₀ hq_pos]; linarith
  have h1wq_norm : 4 * δ ≤ ‖1 - (AddCircle.toCircle s : ℂ) ^ q‖ := by
    have hw_exp : (AddCircle.toCircle s : ℂ) ^ q =
        (AddCircle.toCircle (((q : ℝ) * η : ℝ) : UnitAddCircle) : ℂ) := by
      have hw_eq : (AddCircle.toCircle s : ℂ) =
          Complex.exp ((2 * Real.pi * u : ℝ) * Complex.I) := by
        rw [← hu_coe, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]
      rw [hw_eq, ← Complex.exp_nat_mul, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]
      have hsplit : (q : ℂ) * ((2 * Real.pi * u : ℝ) * Complex.I) =
          (2 * Real.pi * ((q : ℝ) * η) : ℝ) * Complex.I +
          (n₀ : ℤ) * (2 * Real.pi * Complex.I) := by
        have hqR : (q : ℝ) ≠ 0 := hq_pos.ne'
        have hu_eq : (q : ℝ) * u = (q : ℝ) * η + (n₀ : ℝ) := by
          dsimp [η]; field_simp [hqR]; ring
        push_cast; rw [show (q : ℂ) * (2 * ↑Real.pi * ↑u * Complex.I) =
          2 * ↑Real.pi * ((q : ℝ) * u : ℝ) * Complex.I by push_cast; ring, hu_eq]
        push_cast; ring
      rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hqη_lo : δ ≤ (q : ℝ) * η := by rw [mul_comm, ← div_le_iff₀ hq_pos]; exact hη_ge
    have hqη_hi : (q : ℝ) * η ≤ 1 - δ := by rw [mul_comm, ← le_div_iff₀ hq_pos]; exact hη_le
    have hqη_abs : δ ≤ |uCoord (((q : ℝ) * η : ℝ) : UnitAddCircle)| := by
      by_cases hhalf : (q : ℝ) * η < 1 / 2
      · rw [uCoord_coe_eq_of_mem_Ico ⟨by linarith, hhalf⟩, abs_of_nonneg (by linarith)]
        exact hqη_lo
      · push Not at hhalf
        have hcoe : (((q : ℝ) * η : ℝ) : UnitAddCircle) =
            (((q : ℝ) * η - 1 : ℝ) : UnitAddCircle) := by
          rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
        rw [hcoe, uCoord_coe_eq_of_mem_Ico ⟨by linarith, by linarith⟩,
          abs_of_nonpos (by linarith)]
        linarith
    rw [hw_exp]
    exact (mul_le_mul_of_nonneg_left hqη_abs (by norm_num)).trans (four_mul_abs_uCoord_le_norm _)
  refine ⟨r_k, hr_lt, hr_inj, h1wq_norm, fun k _ ↦ ?_⟩
  rw [hs_y k, huCoord_y k]
  split_ifs with hhalf
  · have hlt : r_k k ≤ q - 1 - r_k k := by
      have : (r_k k : ℝ) / (q : ℝ) < 1 / 2 := by linarith
      have h2 : (2 : ℝ) * r_k k < q := by rw [div_lt_iff₀ hq_pos] at this; linarith
      have h2n : 2 * r_k k < q := by exact_mod_cast h2
      omega
    rw [min_eq_left hlt, abs_of_nonneg (hy_mem k).1]
    calc (r_k k : ℝ) / q ≤ (r_k k : ℝ) / q + η := le_add_of_nonneg_right hη_lo
      _ = y_k k := rfl
  · push Not at hhalf
    have hlt : q - 1 - r_k k ≤ r_k k := by
      have hy_lt : (r_k k : ℝ) / (q : ℝ) + 1 / (q : ℝ) > 1 / 2 := by linarith
      have h2 : (q : ℝ) < 2 * (r_k k : ℝ) + 2 := by
        rw [← add_div, gt_iff_lt, lt_div_iff₀ hq_pos] at hy_lt; linarith
      have h2n : q < 2 * r_k k + 2 := by exact_mod_cast h2
      omega
    rw [min_eq_right hlt, Nat.cast_sub (by have := hr_lt k; omega : r_k k ≤ q - 1),
      Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, abs_of_nonpos (by linarith [(hy_mem k).2]),
      neg_sub]
    dsimp [y_k]
    have hsub : 1 - ((r_k k : ℝ) / q + η) =
        ((q : ℝ) - 1 - r_k k) / q + (1 / q - η) := by field_simp [hq_pos.ne']; ring
    rw [hsub]; linarith

private lemma cobounded_good_bd {α : ℝ} (m : ℕ) (hq4 : 4 ≤ (α.convergent m).den)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ_le : δ ≤ 1 / 20) (s : UnitAddCircle)
    (hnot1 : ∀ k ∈ Finset.range (α.convergent m).den,
      δ / (α.convergent m).den ≤
        uDist (s + ((k : ℝ) * ((α.convergent m).num : ℝ) /
          ((α.convergent m).den : ℝ) : ℝ)))
    (hnot2 : ∀ k ∈ Finset.range (α.convergent m).den,
      δ / (α.convergent m).den ≤ uDist (s + ((k : ℝ) * α : ℝ))) :
    let fU : UnitAddCircle → ℂ := fun u ↦ (1 - (AddCircle.toCircle u : ℂ))⁻¹ - 1
    ‖(((α.convergent m).den : ℝ)⁻¹ : ℂ) *
      ∑ k ∈ Finset.range (α.convergent m).den, fU (s + ((k : ℝ) * α : ℝ))‖ ≤
      1 + (4 * δ)⁻¹ + (Real.pi / 2) / δ ^ 2 + Real.pi / 4 := by
  intro fU
  let q := (α.convergent m).den; let p := (α.convergent m).num
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hcop : IsCoprime p (q : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [p, q, Int.gcd] using (α.convergent m).reduced)
  let w : ℂ := (AddCircle.toCircle s : ℂ)
  have hw_ne : ∀ k ∈ Finset.range q,
      (AddCircle.toCircle (((k : ℝ) * (p : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) : ℂ) * w ≠ 1 := by
    intro k hk h1
    have hmul : (AddCircle.toCircle (((k : ℝ) * (p : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) : ℂ) * w =
        (AddCircle.toCircle (s + (((k : ℝ) * (p : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)) : ℂ) := by
      rw [AddCircle.toCircle_add, Circle.coe_mul, mul_comm]
    rw [hmul] at h1
    have hle := (four_mul_uDist_le_norm _).trans' (mul_le_mul_of_nonneg_left (hnot1 k hk)
      (by norm_num))
    rw [h1, sub_self, norm_zero] at hle
    linarith [show (0 : ℝ) < 4 * (δ / q) by positivity]
  obtain ⟨_, hsum_r⟩ := sum_roots_of_unity q p hcop (by omega) w hw_ne
  have hrat_sum : ∑ k ∈ Finset.range q,
      (1 - (AddCircle.toCircle (s + (((k : ℝ) * (p : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)) : ℂ))⁻¹ =
      (q : ℂ) / (1 - w ^ q) := by
    rw [← hsum_r]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [AddCircle.toCircle_add, Circle.coe_mul, mul_comm]
  obtain ⟨r_k, hr_lt, hr_inj, h1wq_norm, hj_bound⟩ :=
    rational_orbit_data p hcop hq4 hδ0 hδ_le s hnot1
  have herr_q : |α - (p : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2) := by
    have h1 := Real.abs_sub_convergent_le α m; rw [Rat.cast_def] at h1
    have hmono : (q : ℝ) ≤ ((α.convergent (m + 1)).den : ℝ) := by
      exact_mod_cast Real.monotone_den_convergent α (Nat.le_succ m)
    refine h1.trans ?_; rw [sq]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hmono hq_pos.le)
  have hdiff_term : ∀ k ∈ Finset.range q,
      ‖(1 - (AddCircle.toCircle (s + (((k : ℝ) * α : ℝ) : UnitAddCircle)) : ℂ))⁻¹ -
       (1 - (AddCircle.toCircle
         (s + (((k : ℝ) * (p : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)) : ℂ))⁻¹‖ ≤
        (2 * Real.pi / q) /
          (‖1 - (AddCircle.toCircle (s + (((k : ℝ) * α : ℝ) : UnitAddCircle)) : ℂ)‖ *
           ‖1 - (AddCircle.toCircle
             (s + (((k : ℝ) * (p : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)) : ℂ)‖) := by
    intro k hk
    let z₁ : ℂ := (AddCircle.toCircle (s + (((k : ℝ) * α : ℝ) : UnitAddCircle)) : ℂ)
    let z₂ : ℂ :=
      (AddCircle.toCircle (s + (((k : ℝ) * (p : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)) : ℂ)
    have hz₁_ne : 1 - z₁ ≠ 0 := fun h0 ↦ by
      have hle := (four_mul_uDist_le_norm _).trans' (mul_le_mul_of_nonneg_left (hnot2 k hk)
        (by norm_num))
      rw [show 1 - (AddCircle.toCircle (s + (((k : ℝ) * α : ℝ) : UnitAddCircle)) : ℂ) = 0 from h0,
        norm_zero] at hle
      linarith [show (0 : ℝ) < 4 * (δ / q) by positivity]
    have hz₂_ne : 1 - z₂ ≠ 0 := fun h0 ↦ by
      have hle := (four_mul_uDist_le_norm _).trans' (mul_le_mul_of_nonneg_left (hnot1 k hk)
        (by norm_num))
      rw [show 1 - (AddCircle.toCircle
          (s + (((k : ℝ) * (p : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)) : ℂ) = 0 from h0,
        norm_zero] at hle
      linarith [show (0 : ℝ) < 4 * (δ / q) by positivity]
    have hdiff_eq : (1 - z₁)⁻¹ - (1 - z₂)⁻¹ = (z₁ - z₂) / ((1 - z₁) * (1 - z₂)) := by
      field_simp [hz₁_ne, hz₂_ne]; ring
    have hshift : z₁ - z₂ = z₂ * ((AddCircle.toCircle (((k : ℝ) * (α - (p : ℝ) / (q : ℝ)) : ℝ) :
        UnitAddCircle) : ℂ) - 1) := by
      have hs_eq : (s + (((k : ℝ) * α : ℝ) : UnitAddCircle)) =
          (s + (((k : ℝ) * (p : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)) +
          (((k : ℝ) * (α - (p : ℝ) / (q : ℝ)) : ℝ) : UnitAddCircle) := by
        rw [add_assoc, ← AddCircle.coe_add]; congr 2; ring
      dsimp only [z₁, z₂]; rw [hs_eq, AddCircle.toCircle_add, Circle.coe_mul]; ring
    have hnum_le : ‖z₁ - z₂‖ ≤ 2 * Real.pi / q := by
      rw [hshift, norm_mul, show ‖z₂‖ = 1 from Circle.norm_coe _, one_mul, norm_sub_rev]
      refine (norm_one_sub_toCircle_le _).trans ?_
      refine (mul_le_mul_of_nonneg_left (uDist_coe_le _) (by positivity)).trans ?_
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
      have hkq : (k : ℝ) ≤ q := by exact_mod_cast (Finset.mem_range.mp hk).le
      calc 2 * Real.pi * ((k : ℝ) * |α - (p : ℝ) / (q : ℝ)|)
          ≤ 2 * Real.pi * ((q : ℝ) * (1 / ((q : ℝ) ^ 2))) := by gcongr
        _ = 2 * Real.pi / q := by field_simp [hq_pos.ne']
    rw [hdiff_eq, norm_div, norm_mul]
    exact div_le_div_of_nonneg_right hnum_le (by positivity)
  let j_k : ℕ → ℕ := fun k ↦ min (r_k k) (q - 1 - r_k k)
  have hdiff_bad : ∀ k ∈ Finset.range q,
      (q : ℝ)⁻¹ * ‖(1 - (AddCircle.toCircle (s + (((k : ℝ) * α : ℝ) : UnitAddCircle)) : ℂ))⁻¹ -
        (1 - (AddCircle.toCircle
          (s + (((k : ℝ) * (p : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)) : ℂ))⁻¹‖ ≤
        (Real.pi / 8) / δ ^ 2 := fun k hk ↦ by
    have hd1 : 4 * (δ / q) ≤
        ‖1 - (AddCircle.toCircle (s + (((k : ℝ) * α : ℝ) : UnitAddCircle)) : ℂ)‖ :=
      (mul_le_mul_of_nonneg_left (hnot2 k hk) (by norm_num)).trans (four_mul_uDist_le_norm _)
    have hd2 : 4 * (δ / q) ≤
        ‖1 - (AddCircle.toCircle
          (s + (((k : ℝ) * (p : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)) : ℂ)‖ :=
      (mul_le_mul_of_nonneg_left (hnot1 k hk) (by norm_num)).trans (four_mul_uDist_le_norm _)
    calc (q : ℝ)⁻¹ *
          ‖(1 - (AddCircle.toCircle (s + (((k : ℝ) * α : ℝ) : UnitAddCircle)) : ℂ))⁻¹ -
            (1 - (AddCircle.toCircle
              (s + (((k : ℝ) * (p : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)) : ℂ))⁻¹‖
        ≤ (q : ℝ)⁻¹ * ((2 * Real.pi / q) / ((4 * (δ / q)) * (4 * (δ / q)))) := by
          gcongr; exact (hdiff_term k hk).trans (div_le_div_of_nonneg_left (by positivity)
            (by positivity) (mul_le_mul hd1 hd2 (by positivity) (by positivity)))
      _ = (Real.pi / 8) / δ ^ 2 := by field_simp [hq_pos.ne', hδ0.ne']; ring
  have hdiff_good : ∀ k ∈ Finset.range q, 2 ≤ j_k k →
      (q : ℝ)⁻¹ * ‖(1 - (AddCircle.toCircle (s + (((k : ℝ) * α : ℝ) : UnitAddCircle)) : ℂ))⁻¹ -
        (1 - (AddCircle.toCircle
          (s + (((k : ℝ) * (p : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)) : ℂ))⁻¹‖ ≤
        (Real.pi / 8) * (((j_k k - 1 : ℕ) : ℝ) * (j_k k : ℝ))⁻¹ := fun k hk hj2 ↦ by
    have hd_rat : 4 * ((j_k k : ℝ) / q) ≤
        ‖1 - (AddCircle.toCircle
          (s + (((k : ℝ) * (p : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)) : ℂ)‖ :=
      (mul_le_mul_of_nonneg_left (hj_bound k hk) (by norm_num)).trans
        (four_mul_abs_uCoord_le_norm _)
    have hdist_alpha : ((j_k k - 1 : ℕ) : ℝ) / q ≤ |uCoord (s + ((k : ℝ) * α : ℝ))| := by
      have hstep : s + ((k : ℝ) * α : ℝ) =
          (s + ((k : ℝ) * (p : ℝ) / (q : ℝ) : ℝ)) +
          (((k : ℝ) * (α - (p : ℝ) / (q : ℝ)) : ℝ) : UnitAddCircle) := by
        rw [add_assoc, ← AddCircle.coe_add]; congr 2; ring
      have hk_err : |(k : ℝ) * (α - (p : ℝ) / (q : ℝ))| ≤ 1 / q := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
        have hkq : (k : ℝ) ≤ q := by exact_mod_cast (Finset.mem_range.mp hk).le
        calc (k : ℝ) * |α - (p : ℝ) / (q : ℝ)| ≤ (q : ℝ) * (1 / ((q : ℝ) ^ 2)) := by gcongr
          _ = 1 / q := by field_simp [hq_pos.ne']
      have h1 := abs_uCoord_sub_coe_ge (s + ((k : ℝ) * (p : ℝ) / (q : ℝ) : ℝ))
        ((k : ℝ) * (α - (p : ℝ) / (q : ℝ)))
      rw [← hstep] at h1
      have hjc : ((j_k k - 1 : ℕ) : ℝ) = (j_k k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ j_k k), Nat.cast_one]
      rw [hjc, sub_div]
      linarith [hj_bound k hk]
    have hd_alpha : 4 * (((j_k k - 1 : ℕ) : ℝ) / q) ≤
        ‖1 - (AddCircle.toCircle (s + (((k : ℝ) * α : ℝ) : UnitAddCircle)) : ℂ)‖ :=
      (mul_le_mul_of_nonneg_left hdist_alpha (by norm_num)).trans
        (four_mul_abs_uCoord_le_norm _)
    have hj_pos : (0 : ℝ) < j_k k := Nat.cast_pos.mpr (by omega)
    have hj1_pos : (0 : ℝ) < (j_k k - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    calc (q : ℝ)⁻¹ *
          ‖(1 - (AddCircle.toCircle (s + (((k : ℝ) * α : ℝ) : UnitAddCircle)) : ℂ))⁻¹ -
            (1 - (AddCircle.toCircle
              (s + (((k : ℝ) * (p : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)) : ℂ))⁻¹‖
        ≤ (q : ℝ)⁻¹ * ((2 * Real.pi / q) /
            ((4 * (((j_k k - 1 : ℕ) : ℝ) / q)) * (4 * ((j_k k : ℝ) / q)))) := by
          gcongr; exact (hdiff_term k hk).trans (div_le_div_of_nonneg_left (by positivity)
            (by positivity) (mul_le_mul hd_alpha hd_rat (by positivity) (by positivity)))
      _ = (Real.pi / 8) * (((j_k k - 1 : ℕ) : ℝ) * (j_k k : ℝ))⁻¹ := by
          field_simp [hq_pos.ne', hj_pos.ne', hj1_pos.ne']; ring
  let S_bad := (Finset.range q).filter fun k ↦ j_k k ≤ 1
  let S_lo := (Finset.range q).filter fun k ↦ 2 ≤ j_k k ∧ r_k k ≤ q - 1 - r_k k
  let S_hi := (Finset.range q).filter fun k ↦ 2 ≤ j_k k ∧ q - 1 - r_k k < r_k k
  have hS_cov : Finset.range q ⊆ S_bad ∪ (S_lo ∪ S_hi) := by
    intro k hk; simp only [S_bad, S_lo, S_hi, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : j_k k ≤ 1
    · exact Or.inl ⟨hk, h1⟩
    · push Not at h1
      rcases le_or_gt (r_k k) (q - 1 - r_k k) with hle | hgt
      · exact Or.inr (Or.inl ⟨hk, h1, hle⟩)
      · exact Or.inr (Or.inr ⟨hk, h1, hgt⟩)
  let dterm : ℕ → ℂ := fun k ↦
    (1 - (AddCircle.toCircle (s + (((k : ℝ) * α : ℝ) : UnitAddCircle)) : ℂ))⁻¹ -
    (1 - (AddCircle.toCircle
      (s + (((k : ℝ) * (p : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)) : ℂ))⁻¹
  have hbad_card : S_bad.card ≤ 4 := by
    have himg : ∀ k ∈ S_bad, r_k k ∈ ({0, 1, q - 2, q - 1} : Finset ℕ) := fun k hk ↦ by
      have hk_f := Finset.mem_filter.mp hk; have hlt := hr_lt k
      simp only [Finset.mem_insert, Finset.mem_singleton]; dsimp [j_k] at hk_f; omega
    have hcard4 : ({0, 1, q - 2, q - 1} : Finset ℕ).card ≤ 4 := by
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      exact (Finset.card_insert_le _ _).trans (by simp)
    exact (Finset.card_le_card_of_injOn r_k himg
      (hr_inj.mono (Finset.filter_subset _ _))).trans hcard4
  have hsum_bad : ∑ k ∈ S_bad, (q : ℝ)⁻¹ * ‖dterm k‖ ≤ (Real.pi / 2) / δ ^ 2 := by
    calc ∑ k ∈ S_bad, (q : ℝ)⁻¹ * ‖dterm k‖
        ≤ ∑ _k ∈ S_bad, (Real.pi / 8) / δ ^ 2 :=
          Finset.sum_le_sum fun k hk ↦ hdiff_bad k (Finset.filter_subset _ _ hk)
      _ = (S_bad.card : ℝ) * ((Real.pi / 8) / δ ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * ((Real.pi / 8) / δ ^ 2) := by gcongr; exact_mod_cast hbad_card
      _ = (Real.pi / 2) / δ ^ 2 := by ring
  have hsum_piece : ∀ (S : Finset ℕ) (g : ℕ → ℕ),
      S ⊆ Finset.range q → Set.InjOn g S →
      (∀ k ∈ S, 2 ≤ j_k k ∧ j_k k = g k ∧ g k ≤ q) →
      ∑ k ∈ S, (q : ℝ)⁻¹ * ‖dterm k‖ ≤ Real.pi / 8 := fun S g hSq hg_inj hg_prop ↦ by
    calc ∑ k ∈ S, (q : ℝ)⁻¹ * ‖dterm k‖
        ≤ ∑ k ∈ S, (Real.pi / 8) * (((g k - 1 : ℕ) : ℝ) * (g k : ℝ))⁻¹ := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          obtain ⟨h2, hjeq, _⟩ := hg_prop k hk
          simpa only [dterm, hjeq] using hdiff_good k (hSq hk) h2
      _ = (Real.pi / 8) * ∑ k ∈ S, (((g k - 1 : ℕ) : ℝ) * (g k : ℝ))⁻¹ := by rw [← Finset.mul_sum]
      _ = (Real.pi / 8) * ∑ j ∈ S.image g, (((j - 1 : ℕ) : ℝ) * (j : ℝ))⁻¹ := by
          rw [Finset.sum_image hg_inj]
      _ ≤ (Real.pi / 8) * ∑ j ∈ Finset.Ico 2 (q + 1), (((j - 1 : ℕ) : ℝ) * (j : ℝ))⁻¹ := by
          gcongr; intro j hj
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
          obtain ⟨h2, hjeq, hle⟩ := hg_prop k hk
          exact Finset.mem_Ico.mpr ⟨hjeq ▸ h2, Nat.lt_succ_of_le hle⟩
      _ ≤ Real.pi / 8 := by nlinarith [sum_inv_pred_mul_le q, Real.pi_pos]
  have hsum_lo : ∑ k ∈ S_lo, (q : ℝ)⁻¹ * ‖dterm k‖ ≤ Real.pi / 8 :=
    hsum_piece S_lo r_k (Finset.filter_subset _ _) (hr_inj.mono (Finset.filter_subset _ _))
      fun k hk ↦ let hf := Finset.mem_filter.mp hk
        ⟨hf.2.1, min_eq_left hf.2.2, (hr_lt k).le⟩
  have hsum_hi : ∑ k ∈ S_hi, (q : ℝ)⁻¹ * ‖dterm k‖ ≤ Real.pi / 8 :=
    hsum_piece S_hi (fun k ↦ q - 1 - r_k k) (Finset.filter_subset _ _)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        dsimp only at heq
        have := hr_lt k₁; have := hr_lt k₂
        exact hr_inj (Finset.filter_subset _ _ hk₁) (Finset.filter_subset _ _ hk₂) (by omega))
      fun k hk ↦ let hf := Finset.mem_filter.mp hk
        ⟨hf.2.1, min_eq_right hf.2.2.le, by omega⟩
  have hdecomp : ((q : ℝ)⁻¹ : ℂ) * ∑ k ∈ Finset.range q, fU (s + ((k : ℝ) * α : ℝ)) =
      ((q : ℝ)⁻¹ : ℂ) * ∑ k ∈ Finset.range q, dterm k + (1 - w ^ q)⁻¹ - 1 := by
    have hq_inv : ((q : ℝ)⁻¹ : ℂ) * (q : ℂ) = 1 := by
      have hqc : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; exact inv_mul_cancel₀ hqc
    have hid_sum : ∑ k ∈ Finset.range q, fU (s + ((k : ℝ) * α : ℝ)) =
        ∑ k ∈ Finset.range q, dterm k + (q : ℂ) / (1 - w ^ q) - (q : ℂ) := by
      simp only [fU, dterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one, ← hrat_sum]
      ring
    rw [hid_sum, mul_sub, mul_add, hq_inv, div_eq_mul_inv, ← mul_assoc, hq_inv, one_mul]
  have hnorm_sum_diff : ‖((q : ℝ)⁻¹ : ℂ) * ∑ k ∈ Finset.range q, dterm k‖ ≤
      (Real.pi / 2) / δ ^ 2 + Real.pi / 4 := by
    have hunion : ∀ A B : Finset ℕ,
        ∑ k ∈ A ∪ B, (q : ℝ)⁻¹ * ‖dterm k‖ ≤
          (∑ k ∈ A, (q : ℝ)⁻¹ * ‖dterm k‖) + (∑ k ∈ B, (q : ℝ)⁻¹ * ‖dterm k‖) := fun A B ↦ by
      have h := Finset.sum_union_inter (s₁ := A) (s₂ := B)
        (f := fun k ↦ (q : ℝ)⁻¹ * ‖dterm k‖)
      have h0 : 0 ≤ ∑ k ∈ A ∩ B, (q : ℝ)⁻¹ * ‖dterm k‖ :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      linarith
    calc ‖((q : ℝ)⁻¹ : ℂ) * ∑ k ∈ Finset.range q, dterm k‖
        = (q : ℝ)⁻¹ * ‖∑ k ∈ Finset.range q, dterm k‖ := by
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hq_pos.le]
      _ ≤ ∑ k ∈ Finset.range q, (q : ℝ)⁻¹ * ‖dterm k‖ := by
          rw [← Finset.mul_sum]; gcongr; exact norm_sum_le _ _
      _ ≤ ∑ k ∈ S_bad ∪ (S_lo ∪ S_hi), (q : ℝ)⁻¹ * ‖dterm k‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_cov fun _ _ _ ↦ by positivity
      _ ≤ (∑ k ∈ S_bad, (q : ℝ)⁻¹ * ‖dterm k‖) +
          ((∑ k ∈ S_lo, (q : ℝ)⁻¹ * ‖dterm k‖) + (∑ k ∈ S_hi, (q : ℝ)⁻¹ * ‖dterm k‖)) :=
          (hunion S_bad (S_lo ∪ S_hi)).trans (add_le_add le_rfl (hunion S_lo S_hi))
      _ ≤ (Real.pi / 2) / δ ^ 2 + (Real.pi / 8 + Real.pi / 8) := by gcongr
      _ = (Real.pi / 2) / δ ^ 2 + Real.pi / 4 := by ring
  have hnorm_inv : ‖(1 - w ^ q)⁻¹‖ ≤ (4 * δ)⁻¹ := by
    rw [norm_inv]; exact inv_anti₀ (by positivity) h1wq_norm
  rw [hdecomp]
  calc ‖((q : ℝ)⁻¹ : ℂ) * ∑ k ∈ Finset.range q, dterm k + (1 - w ^ q)⁻¹ - 1‖
      ≤ ‖((q : ℝ)⁻¹ : ℂ) * ∑ k ∈ Finset.range q, dterm k + (1 - w ^ q)⁻¹‖ + ‖(1 : ℂ)‖ :=
        norm_sub_le _ _
    _ ≤ ‖((q : ℝ)⁻¹ : ℂ) * ∑ k ∈ Finset.range q, dterm k‖ + ‖(1 - w ^ q)⁻¹‖ + 1 := by
        rw [norm_one]; gcongr; exact norm_add_le _ _
    _ ≤ ((Real.pi / 2) / δ ^ 2 + Real.pi / 4) + (4 * δ)⁻¹ + 1 := by gcongr
    _ = 1 + (4 * δ)⁻¹ + (Real.pi / 2) / δ ^ 2 + Real.pi / 4 := by ring

/-- Almost-everywhere coboundedness of Cesàro averages $M_n(T_\alpha)f$ for
$f(t) = (1 - e^{it})^{-1} - 1$ along every irrational rotation $\alpha$: for almost every
$t \in \mathbb{T}$, $\liminf_{n \to \infty} \|M_n(T_\alpha)f(t)\| < \infty$. -/
theorem cobounded_cesaroAvg_ae {α : ℝ} (hα : Irrational α) :
    let f : ℝ → ℂ := fun t ↦ (1 - Complex.exp ((t : ℂ) * Complex.I))⁻¹ - 1
    ∀ᵐ t : ℝ ∂circleMeasure,
      IsCoboundedUnder (fun x1 x2 ↦ x2 ≤ x1) atTop (fun n ↦ ‖cesaroAvg (circleRot α) n f t‖) := by
  intro f
  let fU : UnitAddCircle → ℂ := fun s ↦ (1 - (AddCircle.toCircle s : ℂ))⁻¹ - 1
  let δ_of : ℕ → ℝ := fun K ↦ 1 / (4 * ((K : ℝ) + 5))
  let badSet : ℕ → ℕ → Set UnitAddCircle := fun K m ↦
    let q := (α.convergent m).den; let p := (α.convergent m).num
    (⋃ k ∈ Finset.range q,
      {s : UnitAddCircle | uDist (s + ((k : ℝ) * (p : ℝ) / (q : ℝ) : ℝ)) < δ_of K / q}) ∪
    (⋃ k ∈ Finset.range q,
      {s : UnitAddCircle | uDist (s + ((k : ℝ) * α : ℝ)) < δ_of K / q})
  let badMeas : ℕ → ℕ → Set UnitAddCircle := fun K m ↦ toMeasurable volume (badSet K m)
  have hbad_sub : ∀ K m, badSet K m ⊆ badMeas K m := fun K m ↦
    subset_toMeasurable volume (badSet K m)
  have hbad_meas : ∀ K m, MeasurableSet (badMeas K m) := fun K m ↦
    measurableSet_toMeasurable volume (badSet K m)
  have hbad_vol : ∀ K m, volume (badMeas K m) ≤ ENNReal.ofReal (4 * δ_of K) := by
    intro K m
    rw [measure_toMeasurable (badSet K m)]
    let q := (α.convergent m).den; let p := (α.convergent m).num
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (α.convergent m).pos
    have hδ0 : 0 < δ_of K := by dsimp [δ_of]; positivity
    have hterm : ∀ c : ℝ,
        volume {s : UnitAddCircle | uDist (s + (c : UnitAddCircle)) < δ_of K / q} ≤
          ENNReal.ofReal (2 * (δ_of K / q)) := fun c ↦ by
      let B : Set UnitAddCircle := {s : UnitAddCircle | uDist s < δ_of K / q}
      let BM : Set UnitAddCircle := toMeasurable volume B
      have hmp := measurePreserving_add_right (volume : Measure UnitAddCircle) (c : UnitAddCircle)
      have hsub : {s : UnitAddCircle | uDist (s + (c : UnitAddCircle)) < δ_of K / q} ⊆
          (· + (c : UnitAddCircle)) ⁻¹' BM := fun s hs ↦ subset_toMeasurable volume B hs
      calc volume {s : UnitAddCircle | uDist (s + (c : UnitAddCircle)) < δ_of K / q}
          ≤ volume ((· + (c : UnitAddCircle)) ⁻¹' BM) := measure_mono hsub
        _ = volume BM :=
          hmp.measure_preimage (measurableSet_toMeasurable volume B).nullMeasurableSet
        _ = volume B := measure_toMeasurable B
        _ ≤ ENNReal.ofReal (2 * (δ_of K / q)) := volume_uDist_lt_le (δ_of K / q)
    have hq_mul : (q : ℝ≥0∞) * ENNReal.ofReal (2 * (δ_of K / q)) = ENNReal.ofReal (2 * δ_of K) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg q)]
      congr 1; field_simp [hq_pos.ne']
    calc volume (badSet K m)
        ≤ volume (⋃ k ∈ Finset.range q,
            {s : UnitAddCircle | uDist (s + ((k : ℝ) * (p : ℝ) / (q : ℝ) : ℝ)) < δ_of K / q}) +
          volume (⋃ k ∈ Finset.range q,
            {s : UnitAddCircle | uDist (s + ((k : ℝ) * α : ℝ)) < δ_of K / q}) :=
          measure_union_le _ _
      _ ≤ (∑ k ∈ Finset.range q, volume
            {s : UnitAddCircle | uDist (s + ((k : ℝ) * (p : ℝ) / (q : ℝ) : ℝ)) < δ_of K / q}) +
          (∑ k ∈ Finset.range q, volume
            {s : UnitAddCircle | uDist (s + ((k : ℝ) * α : ℝ)) < δ_of K / q}) :=
          add_le_add (measure_biUnion_finset_le _ _) (measure_biUnion_finset_le _ _)
      _ ≤ (∑ _k ∈ Finset.range q, ENNReal.ofReal (2 * (δ_of K / q))) +
          (∑ _k ∈ Finset.range q, ENNReal.ofReal (2 * (δ_of K / q))) :=
          add_le_add (Finset.sum_le_sum fun k _ ↦ hterm _) (Finset.sum_le_sum fun k _ ↦ hterm _)
      _ = ENNReal.ofReal (4 * δ_of K) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hq_mul]
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hgood_bd : ∀ K m, 4 ≤ (α.convergent m).den → ∀ s ∉ badSet K m,
      ‖(((α.convergent m).den : ℝ)⁻¹ : ℂ) * ∑ k ∈ Finset.range (α.convergent m).den,
        fU (s + ((k : ℝ) * α : ℝ))‖ ≤
        1 + (4 * δ_of K)⁻¹ + (Real.pi / 2) / (δ_of K) ^ 2 + Real.pi / 4 := by
    intro K m hq4 s hs
    have hδ0 : 0 < δ_of K := by dsimp [δ_of]; positivity
    have hδ_le : δ_of K ≤ 1 / 20 := by
      dsimp [δ_of]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hnot1 : ∀ k ∈ Finset.range (α.convergent m).den,
        δ_of K / (α.convergent m).den ≤
          uDist (s + ((k : ℝ) * ((α.convergent m).num : ℝ) /
            ((α.convergent m).den : ℝ) : ℝ)) := fun k hk ↦ by
      by_contra! hlt; apply hs; exact Or.inl (mem_biUnion hk hlt)
    have hnot2 : ∀ k ∈ Finset.range (α.convergent m).den,
        δ_of K / (α.convergent m).den ≤ uDist (s + ((k : ℝ) * α : ℝ)) := fun k hk ↦ by
      by_contra! hlt; apply hs; exact Or.inr (mem_biUnion hk hlt)
    exact cobounded_good_bd m hq4 hδ0 hδ_le s hnot1 hnot2
  let goodK : ℕ → Set UnitAddCircle := fun K ↦ ⋂ N : ℕ, ⋃ m ≥ N, (badMeas K m)ᶜ
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  have hgoodK_vol : ∀ K : ℕ, 1 - ENNReal.ofReal (4 * δ_of K) ≤ volume (goodK K) := by
    intro K
    let U : ℕ → Set UnitAddCircle := fun N ↦ ⋃ m ≥ N, (badMeas K m)ᶜ
    have hU_meas : ∀ N, MeasurableSet (U N) := fun N ↦
      MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦ (hbad_meas K m).compl
    rw [show goodK K = ⋂ N : ℕ, U N from rfl,
      MeasureTheory.measure_iInter_eq_iInf_measure_iInter_le
        (fun N ↦ (hU_meas N).nullMeasurableSet) ⟨0, measure_ne_top volume _⟩]
    refine le_iInf fun N ↦ ?_
    have hsub : (badMeas K N)ᶜ ⊆ ⋂ j ≤ N, U j := fun s hs ↦ mem_iInter₂.mpr fun j hj ↦
      mem_iUnion.mpr ⟨N, mem_iUnion.mpr ⟨hj, hs⟩⟩
    have hcomp : volume (badMeas K N)ᶜ = 1 - volume (badMeas K N) := by
      rw [measure_compl (hbad_meas K N) (measure_ne_top volume _), measure_univ]
    refine (tsub_le_tsub_left (hbad_vol K N) 1).trans ?_
    rw [← hcomp]; exact measure_mono hsub
  have hgood_ae : ∀ᵐ s : UnitAddCircle ∂volume,
      ∃ C : ℝ, ∃ᶠ n : ℕ in atTop,
        ‖((n : ℝ)⁻¹ : ℂ) * ∑ k ∈ Finset.range n, fU (s + ((k : ℝ) * α : ℝ))‖ ≤ C := by
    let G : Set UnitAddCircle := ⋃ K : ℕ, goodK K
    have hG_vol1 : volume G = 1 := by
      refine le_antisymm (measure_mono (subset_univ G) |>.trans_eq measure_univ) ?_
      have hlim : Tendsto (fun K : ℕ ↦ 1 - ENNReal.ofReal (4 * δ_of K)) atTop (nhds 1) := by
        have h4 : Tendsto (fun K : ℕ ↦ 4 * δ_of K) atTop (nhds 0) := by
          have : (fun K : ℕ ↦ 4 * δ_of K) = fun K : ℕ ↦ 1 / ((K : ℝ) + 5) := by
            ext K; dsimp [δ_of]; field_simp
          rw [this]
          exact tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h0 := ENNReal.tendsto_ofReal h4
        rw [ENNReal.ofReal_zero] at h0
        simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) h0
          (Or.inl ENNReal.one_ne_top)
      exact le_of_tendsto hlim (Eventually.of_forall fun K ↦
        (hgoodK_vol K).trans (measure_mono (subset_iUnion goodK K)))
    have hGc_null : volume Gᶜ = 0 := by
      have hG_meas : MeasurableSet G := MeasurableSet.iUnion fun K ↦
        MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun m ↦
          MeasurableSet.iUnion fun _ ↦ (hbad_meas K m).compl
      rw [measure_compl hG_meas (measure_ne_top volume _), measure_univ, hG_vol1, tsub_self]
    rw [ae_iff]; refine measure_mono_null (fun s hs ↦ ?_) hGc_null
    by_contra hsG
    rw [mem_compl_iff, not_not] at hsG
    obtain ⟨K, hK⟩ := mem_iUnion.mp hsG
    refine hs ⟨1 + (4 * δ_of K)⁻¹ + (Real.pi / 2) / (δ_of K) ^ 2 + Real.pi / 4,
      frequently_atTop.mpr fun N₀ ↦ ?_⟩
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
      ((Real.tendsto_den_convergent hα).eventually_ge_atTop (max 4 N₀))
    obtain ⟨m, hm⟩ := mem_iUnion.mp (mem_iInter.mp hK M₀)
    obtain ⟨hmM, hsm⟩ := mem_iUnion.mp hm
    have hq_ge := hM₀ m hmM
    have hsm' : s ∉ badSet K m := fun hb ↦ hsm (hbad_sub K m hb)
    exact ⟨(α.convergent m).den, (le_max_right 4 N₀).trans hq_ge,
      hgood_bd K m ((le_max_left 4 N₀).trans hq_ge) s hsm'⟩
  filter_upwards [ae_pullback_toU hgood_ae] with t ⟨C, hfreq⟩
  refine Filter.IsCoboundedUnder.of_frequently_le (a := C) (hfreq.mono fun n hn ↦ ?_)
  have heq : cesaroAvg (circleRot α) n f t =
      ((n : ℝ)⁻¹ : ℂ) * ∑ k ∈ Finset.range n,
        fU (toU t + (((k : ℝ) * α : ℝ) : UnitAddCircle)) := by
    simp only [cesaroAvg_apply, Complex.real_smul, koopman_iterate_apply,
      Complex.ofReal_inv, Complex.ofReal_natCast]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [f, fU]
    have hto : Complex.exp (((circleRot α)^[k] t : ℂ) * Complex.I) =
        (AddCircle.toCircle (toU t + (((k : ℝ) * α : ℝ) : UnitAddCircle)) : ℂ) := by
      rw [exp_circleRot_iterate α k t, ← toCircle_toU]; congr 1; rw [toU_def, toU_def]
      rw [add_div, show (k : ℝ) * (2 * Real.pi * α) / (2 * Real.pi) = (k : ℝ) * α by
        field_simp [Real.two_pi_pos.ne'], AddCircle.coe_add]
    rw [hto]
  rwa [heq]

end CoboundedCesaroAvg

end Papers.arxiv_2401_00567
