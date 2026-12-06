module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghua Li, Shengbo Zhao, "Omega Theorems
   for Logarithmic Derivatives of Zeta and L-functions Near the 1-line", arXiv:2404.17250,
   https://arxiv.org/abs/2404.17250. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17250.ApproxLogDeriv
public import Papers.arxiv_2404_17250.ZetaResonatorMoments

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeLogError
import PaperLib.NumberTheory.LFunctions.DirichletLogDeriv
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv

/-!
# Gaussian-Smoothed Prime Resonator and Contour Shift for `-L'/L` on `Re s = 3/4`

This module constructs the Gaussian-smoothed prime resonator `resPlus * resMinus * gaussFactor`
modulo `3` and proves the rectangular contour shift of `(-logDeriv χ.LFunction w) * resPlus *
resMinus * gaussFactor` from `Re w = 3/4` to `Re w = 2` under `χ.RiemannHypothesis`, using only
standard Lean axioms. These estimates support the counterexample in `ApproxLogDerivErratum` to
the literal unrestricted `O(log q)` conclusion of Lemma 2.2.

## Main declarations

- `gProd`, `vonMangoldt_mul_gProd_eq_iff`, `exists_prime_finset_sum_log_div_rpow_ge`: squarefree
  prime products and divergence of `∑_{p ≤ P} (log p) * p^(-3/4)`.
- `gaussFactor`, `integral_rpow_neg_mul_gaussFactor_two_eq`: Gaussian vertical contour weight and
  its shifted Mellin transform along `Re w = 2`.
- `resPlus`, `resMinus`, `charPlus`, `charMinus`, `contour_shift_integrals_eq`: Dirichlet
  resonator polynomials and the contour shift from `Re w = 3/4` to `Re w = 2`.

## Source correspondence

- `PNMLB.tex` (`arXiv:2404.17250v1`), Section 2, Lemma 2.2 (`\label{approximateL}`, lines 294–309).

## Formalization Notes

See `README.md#formalization-notes` §2 and `ApproxLogDerivErratum`.
-/

public section

open Complex Real Filter Set Finset MeasureTheory
open scoped Topology ArithmeticFunction LSeries.notation

namespace Papers.arxiv_2404_17250

/-! ### 1. Dirichlet Character Units, Squarefree Products, and Prime-Sum Divergence -/

theorem dirichletChar_norm_eq_one_and_mul_star {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {n : ℕ} (hn : n.Coprime q) :
    ‖χ n‖ = 1 ∧ χ n * star (χ n) = 1 := by
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime n q).mpr hn
  have hu_pow : (u : ZMod q) ^ Fintype.card (ZMod q)ˣ = 1 := by
    rw [← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
  have hχ_pow : (χ n) ^ Fintype.card (ZMod q)ˣ = 1 := by
    rw [← hu, ← map_pow, hu_pow, map_one]
  have hnorm_pow : ‖χ n‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
    rw [← norm_pow, hχ_pow, norm_one]
  have hnorm : ‖χ n‖ = 1 := by
    rcases le_or_gt ‖χ n‖ 1 with hle | hgt
    · by_contra hne
      have hlt : ‖χ n‖ < 1 := lt_of_le_of_ne hle hne
      have hpow_lt : ‖χ n‖ ^ Fintype.card (ZMod q)ˣ < 1 :=
        pow_lt_one₀ (norm_nonneg _) hlt Fintype.card_pos.ne'
      linarith
    · have hpow_gt : 1 < ‖χ n‖ ^ Fintype.card (ZMod q)ˣ :=
        one_lt_pow₀ hgt Fintype.card_pos.ne'
      linarith
  refine ⟨hnorm, ?_⟩
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow,
    Complex.ofReal_one]

/-- Squarefree product `∏ p ∈ U, p` of a finite set of primes. -/
@[expose] noncomputable def gProd (U : Finset ℕ) : ℕ :=
  ∏ p ∈ U, p

theorem gProd_def (U : Finset ℕ) : gProd U = ∏ p ∈ U, p :=
  rfl

theorem gProd_insert {p : ℕ} {U : Finset ℕ} (hp : p ∉ U) :
    gProd (insert p U) = p * gProd U :=
  Finset.prod_insert hp

theorem gProd_pos {S U : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hU : U ⊆ S) :
    0 < gProd U :=
  Finset.prod_pos fun p hp ↦ (hS p (hU hp)).pos

theorem gProd_coprime_three {S U : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ 3 < p) (hU : U ⊆ S) :
    (gProd U).Coprime 3 := by
  refine Nat.Coprime.prod_left fun p hp ↦ ?_
  obtain ⟨hp_pr, hp_gt⟩ := hS p (hU hp)
  exact (Nat.prime_three.coprime_iff_not_dvd.mpr fun hdvd ↦ by
    rcases (hp_pr.eq_one_or_self_of_dvd 3 hdvd) with h1 | h3 <;> omega).symm

private theorem mem_of_dvd_finset_prod {S U : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hU : U ⊆ S)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ ∏ r ∈ U, r) : p ∈ U := by
  induction U using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd (Nat.dvd_one.mp hdvd) hp.ne_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    have ha_pr := hS a (hU (Finset.mem_insert_self a s))
    rcases hp.dvd_mul.mp hdvd with hpa | hps
    · rcases ha_pr.eq_one_or_self_of_dvd p hpa with h1 | hEq
      · exact absurd h1 hp.ne_one
      · rw [hEq]; exact Finset.mem_insert_self a s
    · exact Finset.mem_insert_of_mem (ih ((Finset.subset_insert a s).trans hU) hps)

private theorem mem_of_dvd_gProd {S U : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hU : U ⊆ S)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ gProd U) : p ∈ U :=
  mem_of_dvd_finset_prod hS hU hp hdvd

theorem gProd_inj {S U V : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hU : U ⊆ S) (hV : V ⊆ S) (hEq : gProd U = gProd V) : U = V := by
  ext p
  constructor <;> intro hp
  · have hp_pr := hS p (hU hp)
    exact mem_of_dvd_gProd hS hV hp_pr (hEq ▸ Finset.dvd_prod_of_mem _ hp)
  · have hp_pr := hS p (hV hp)
    exact mem_of_dvd_gProd hS hU hp_pr (hEq.symm ▸ Finset.dvd_prod_of_mem _ hp)

theorem vonMangoldt_mul_gProd_eq_iff {S U V : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hU : U ⊆ S) (hV : V ⊆ S) {k : ℕ} (hk : Λ k ≠ 0) :
    k * gProd U = gProd V ↔ ∃ p ∈ S, p ∉ U ∧ k = p ∧ V = insert p U := by
  constructor
  · intro hEq
    have hk_pp : IsPrimePow k := by
      by_contra hnot
      exact hk (by simp [ArithmeticFunction.vonMangoldt_apply, hnot])
    obtain ⟨p, m, hp_pr, hm_pos, rfl⟩ := hk_pp
    have hp_pr' : p.Prime := hp_pr.nat_prime
    have hp_dvd : p ∣ gProd V := by
      refine dvd_trans ?_ ⟨gProd U, hEq.symm⟩
      exact dvd_pow_self p hm_pos.ne'
    have hpV : p ∈ V := mem_of_dvd_gProd hS hV hp_pr' hp_dvd
    have hpS : p ∈ S := hV hpV
    have hm1 : m = 1 := by
      by_contra hne
      have hm2 : 2 ≤ m := by omega
      have hpp_dvd : p * p ∣ gProd V := by
        refine dvd_trans ?_ ⟨gProd U, hEq.symm⟩
        rw [← sq]
        exact pow_dvd_pow p hm2
      have hprodV : gProd V = p * ∏ r ∈ V.erase p, r :=
        (Finset.mul_prod_erase V (fun r ↦ r) hpV).symm
      rw [hprodV] at hpp_dvd
      have hp_dvd_erase : p ∣ ∏ r ∈ V.erase p, r :=
        Nat.dvd_of_mul_dvd_mul_left hp_pr'.pos hpp_dvd
      have hp_mem_erase : p ∈ V.erase p :=
        mem_of_dvd_gProd hS ((Finset.erase_subset p V).trans hV) hp_pr' hp_dvd_erase
      exact (Finset.mem_erase.mp hp_mem_erase).1 rfl
    subst hm1
    simp only [pow_one] at hEq ⊢
    have hpU : p ∉ U := fun hp_in ↦ by
      have hprodU : gProd U = p * ∏ r ∈ U.erase p, r :=
        (Finset.mul_prod_erase U (fun r ↦ r) hp_in).symm
      have hprodV : gProd V = p * ∏ r ∈ V.erase p, r :=
        (Finset.mul_prod_erase V (fun r ↦ r) hpV).symm
      have hpp_dvd : p * p ∣ gProd V := by
        rw [← hEq, hprodU, ← mul_assoc]
        exact dvd_mul_right _ _
      rw [hprodV] at hpp_dvd
      have hp_dvd_erase : p ∣ ∏ r ∈ V.erase p, r :=
        Nat.dvd_of_mul_dvd_mul_left hp_pr'.pos hpp_dvd
      have hp_mem_erase : p ∈ V.erase p :=
        mem_of_dvd_gProd hS ((Finset.erase_subset p V).trans hV) hp_pr' hp_dvd_erase
      exact (Finset.mem_erase.mp hp_mem_erase).1 rfl
    have hprodV : gProd V = p * ∏ r ∈ V.erase p, r :=
      (Finset.mul_prod_erase V (fun r ↦ r) hpV).symm
    rw [hprodV] at hEq
    have hU_erase : gProd U = gProd (V.erase p) := Nat.eq_of_mul_eq_mul_left hp_pr'.pos hEq
    have hU_eq : U = V.erase p :=
      gProd_inj hS hU ((Finset.erase_subset p V).trans hV) hU_erase
    refine ⟨p, hpS, hpU, rfl, ?_⟩
    rw [hU_eq, Finset.insert_erase hpV]
  · rintro ⟨p, _, hpU, rfl, rfl⟩
    exact (gProd_insert hpU).symm

theorem exists_prime_finset_sum_log_div_rpow_ge (B : ℝ) :
    ∃ P : ℕ, 4 ≤ P ∧
      B ≤ ∑ p ∈ (Finset.Ioc 3 P).filter Nat.Prime,
        Real.log (p : ℝ) * (p : ℝ) ^ (-3 / 4 : ℝ) := by
  have hev_th : ∀ᶠ x : ℝ in atTop, (1 / 2 : ℝ) ≤ Chebyshev.theta x / x :=
    Chebyshev.tendsto_theta_div_self_atTop.eventually (le_mem_nhds (by norm_num))
  have ht_rpow : Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) - Chebyshev.theta 3 *
      x ^ (-3 / 4 : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul_atTop (by norm_num)
    have h2 : Tendsto (fun x : ℝ ↦ Chebyshev.theta 3 * x ^ (-3 / 4 : ℝ)) atTop (𝓝 0) := by
      have hneg : Tendsto (fun x : ℝ ↦ x ^ (-3 / 4 : ℝ)) atTop (𝓝 0) := by
        simpa only [show -(3 / 4 : ℝ) = -3 / 4 by norm_num] using
          tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)
      simpa only [mul_zero] using hneg.const_mul (Chebyshev.theta 3)
    simpa only [sub_eq_add_neg, add_zero] using h1.atTop_add (by simpa using h2.neg)
  have hev_big : ∀ᶠ x : ℝ in atTop,
      B ≤ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) - Chebyshev.theta 3 * x ^ (-3 / 4 : ℝ) :=
    ht_rpow.eventually (eventually_ge_atTop B)
  obtain ⟨U₀, hU₀⟩ := Filter.eventually_atTop.mp ((eventually_ge_atTop (4 : ℝ)).and
    (hev_th.and hev_big))
  set P : ℕ := max 4 (Nat.ceil U₀)
  have hP4 : 4 ≤ P := le_max_left _ _
  have hP_ge : U₀ ≤ (P : ℝ) :=
    (Nat.le_ceil U₀).trans (by exact_mod_cast le_max_right 4 (Nat.ceil U₀))
  obtain ⟨hP_4, hth_half, hB_le⟩ := hU₀ (P : ℝ) hP_ge
  have hP_pos : (0 : ℝ) < (P : ℝ) := by linarith
  have hth_ge : (P : ℝ) / 2 ≤ Chebyshev.theta (P : ℝ) := by
    have := (le_div_iff₀ hP_pos).mp hth_half
    linarith
  have hth_diff :
      Chebyshev.theta (P : ℝ) - Chebyshev.theta 3 =
        ∑ p ∈ (Finset.Ioc 3 P).filter Nat.Prime, Real.log (p : ℝ) := by
    rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc]
    simp only [Nat.floor_natCast, show ⌊(3 : ℝ)⌋₊ = 3 by norm_num]
    have hsplit : (Finset.Icc 0 P).filter Nat.Prime =
        (Finset.Icc 0 3).filter Nat.Prime ∪ (Finset.Ioc 3 P).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨_, hpP⟩, hpr⟩
        rcases le_or_gt p 3 with hp3 | hp3
        · exact Or.inl ⟨⟨Nat.zero_le p, hp3⟩, hpr⟩
        · exact Or.inr ⟨⟨hp3, hpP⟩, hpr⟩
      · rintro (⟨⟨_, hp3⟩, hpr⟩ | ⟨⟨_, hpP⟩, hpr⟩)
        · exact ⟨⟨Nat.zero_le p, hp3.trans (by omega : 3 ≤ P)⟩, hpr⟩
        · exact ⟨⟨Nat.zero_le p, hpP⟩, hpr⟩
    have hdisj : Disjoint ((Finset.Icc 0 3).filter Nat.Prime)
        ((Finset.Ioc 3 P).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp1 hp2
      omega
    rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
  refine ⟨P, hP4, ?_⟩
  calc B ≤ (1 / 2 : ℝ) * (P : ℝ) ^ (1 / 4 : ℝ) - Chebyshev.theta 3 * (P : ℝ) ^ (-3 / 4 : ℝ) :=
        hB_le
    _ = ((P : ℝ) / 2 - Chebyshev.theta 3) * (P : ℝ) ^ (-3 / 4 : ℝ) := by
        have h1 : (P : ℝ) ^ (1 / 4 : ℝ) = (P : ℝ) * (P : ℝ) ^ (-3 / 4 : ℝ) := by
          calc (P : ℝ) ^ (1 / 4 : ℝ) = (P : ℝ) ^ ((1 : ℝ) + (-3 / 4 : ℝ)) := by norm_num
            _ = (P : ℝ) ^ (1 : ℝ) * (P : ℝ) ^ (-3 / 4 : ℝ) := Real.rpow_add hP_pos 1 (-3 / 4)
            _ = (P : ℝ) * (P : ℝ) ^ (-3 / 4 : ℝ) := by rw [Real.rpow_one]
        rw [h1]; ring
    _ ≤ (Chebyshev.theta (P : ℝ) - Chebyshev.theta 3) * (P : ℝ) ^ (-3 / 4 : ℝ) := by
        gcongr
    _ = ∑ p ∈ (Finset.Ioc 3 P).filter Nat.Prime, Real.log (p : ℝ) * (P : ℝ) ^ (-3 / 4 : ℝ) := by
        rw [hth_diff, Finset.sum_mul]
    _ ≤ ∑ p ∈ (Finset.Ioc 3 P).filter Nat.Prime, Real.log (p : ℝ) * (p : ℝ) ^ (-3 / 4 : ℝ) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hp_mem := Finset.mem_filter.mp hp
        have hp_ioc := Finset.mem_Ioc.mp hp_mem.1
        have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
        have hp_leP : (p : ℝ) ≤ (P : ℝ) := by exact_mod_cast hp_ioc.2
        have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp_ge1
        have hrpow_le : (P : ℝ) ^ (-3 / 4 : ℝ) ≤ (p : ℝ) ^ (-3 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) hp_leP (by norm_num)
        exact mul_le_mul_of_nonneg_left hrpow_le hlog_nn

/-! ### 2. Gaussian Window Shifts and Contour Integrals -/

/-- Analytic Gaussian contour factor `exp ((w - 3/4)^2 / (2 T^2))`. -/
@[expose] noncomputable def gaussFactor (T : ℝ) (w : ℂ) : ℂ :=
  Complex.exp ((w - (3 / 4 : ℂ)) ^ 2 / (2 * (T : ℂ) ^ 2))

theorem differentiable_gaussFactor (T : ℝ) : Differentiable ℂ (gaussFactor T) := fun _w ↦
  DifferentiableAt.cexp (((differentiableAt_id.sub_const _).pow 2).div_const _)

theorem norm_gaussFactor_eq (T x y : ℝ) :
    ‖gaussFactor T ((x : ℂ) + (y : ℂ) * I)‖ =
      Real.exp (((x - 3 / 4) ^ 2 - y ^ 2) / (2 * T ^ 2)) := by
  dsimp only [gaussFactor]
  rw [Complex.norm_exp]
  congr 1
  have h1 : (((x : ℂ) + (y : ℂ) * I - (3 / 4 : ℂ)) ^ 2) / (2 * (T : ℂ) ^ 2) =
      ((((x - 3 / 4) ^ 2 - y ^ 2) / (2 * T ^ 2) : ℝ) : ℂ) +
        (((2 * (x - 3 / 4) * y) / (2 * T ^ 2) : ℝ) : ℂ) * I := by
    push_cast
    rw [div_mul_eq_mul_div, ← add_div]
    congr 1
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [h1]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im]
  ring

theorem norm_gaussFactor_le {T x y : ℝ} (hT : 1 ≤ T) (hx_lo : 3 / 4 ≤ x) (hx_hi : x ≤ 2) :
    ‖gaussFactor T ((x : ℂ) + (y : ℂ) * I)‖ ≤
      Real.exp 1 * Real.exp (-y ^ 2 / (2 * T ^ 2)) := by
  rw [norm_gaussFactor_eq]
  have hxsq : (x - 3 / 4) ^ 2 ≤ 2 * T ^ 2 := by nlinarith
  have hT_pos : 0 < 2 * T ^ 2 := by positivity
  have hsplit : ((x - 3 / 4) ^ 2 - y ^ 2) / (2 * T ^ 2) =
      (x - 3 / 4) ^ 2 / (2 * T ^ 2) + (-y ^ 2 / (2 * T ^ 2)) := by ring
  rw [hsplit, Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ((div_le_one hT_pos).mpr hxsq))
    (Real.exp_pos _).le

theorem gaussFactor_vertical_three_quarters (T y : ℝ) :
    gaussFactor T ((3 / 4 : ℂ) + (y : ℂ) * I) = (gaussianWindow (y / T) : ℂ) := by
  dsimp only [gaussFactor]
  rw [gaussianWindow_def, Complex.ofReal_exp]
  congr 1
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

theorem integrable_exp_neg_div_sq {T : ℝ} (hT : 0 < T) :
    Integrable (fun y : ℝ ↦ Real.exp (-y ^ 2 / (2 * T ^ 2))) := by
  have h1 : Integrable (fun y : ℝ ↦ Real.exp (-(1 / (2 * T ^ 2)) * y ^ 2)) :=
    integrable_exp_neg_mul_sq (by positivity)
  refine h1.congr (Filter.Eventually.of_forall fun y ↦ ?_)
  ring_nf

private theorem integral_vertical_eq_of_tendsto_horiz
    {f : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : DifferentiableOn ℂ f (Set.Icc a b ×ℂ Set.univ))
    (ha_int : Integrable (fun y : ℝ ↦ f ((a : ℂ) + (y : ℂ) * I)))
    (hb_int : Integrable (fun y : ℝ ↦ f ((b : ℂ) + (y : ℂ) * I)))
    (R : ℕ → ℝ) (hR_top : Tendsto R atTop atTop)
    (htop : Tendsto (fun k ↦ ∫ x in a..b, f ((x : ℂ) + (R k : ℂ) * I)) atTop (𝓝 0))
    (hbot : Tendsto (fun k ↦ ∫ x in a..b, f ((x : ℂ) + ((-R k : ℝ) : ℂ) * I)) atTop (𝓝 0)) :
    ∫ y : ℝ, f ((a : ℂ) + (y : ℂ) * I) = ∫ y : ℝ, f ((b : ℂ) + (y : ℂ) * I) := by
  have hrect : ∀ k : ℕ,
      (((∫ x in a..b, f ((x : ℂ) + ((-R k : ℝ) : ℂ) * I)) -
        ∫ x in a..b, f ((x : ℂ) + (R k : ℂ) * I)) +
          I • ∫ y in (-R k)..R k, f ((b : ℂ) + (y : ℂ) * I)) -
        I • ∫ y in (-R k)..R k, f ((a : ℂ) + (y : ℂ) * I) = 0 := fun k ↦ by
    set z : ℂ := (a : ℂ) + ((-R k : ℝ) : ℂ) * I
    set w : ℂ := (b : ℂ) + (R k : ℂ) * I
    have hz_re : z.re = a := by simp [z]
    have hz_im : z.im = -R k := by simp [z]
    have hw_re : w.re = b := by simp [w]
    have hw_im : w.im = R k := by simp [w]
    have hdiff : DifferentiableOn ℂ f (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) := by
      refine hf.mono fun u hu ↦ ?_
      rw [hz_re, hw_re, Set.uIcc_of_le hab] at hu
      exact ⟨(Complex.mem_reProdIm.mp hu).1, Set.mem_univ _⟩
    have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z w hdiff
    simpa only [hz_re, hz_im, hw_re, hw_im] using hc
  have hleft : Tendsto (fun k ↦ ∫ y in (-R k)..R k, f ((a : ℂ) + (y : ℂ) * I)) atTop
      (𝓝 (∫ y : ℝ, f ((a : ℂ) + (y : ℂ) * I))) :=
    MeasureTheory.intervalIntegral_tendsto_integral ha_int
      (tendsto_neg_atTop_atBot.comp hR_top) hR_top
  have hright : Tendsto (fun k ↦ ∫ y in (-R k)..R k, f ((b : ℂ) + (y : ℂ) * I)) atTop
      (𝓝 (∫ y : ℝ, f ((b : ℂ) + (y : ℂ) * I))) :=
    MeasureTheory.intervalIntegral_tendsto_integral hb_int
      (tendsto_neg_atTop_atBot.comp hR_top) hR_top
  have hlim : Tendsto (fun k ↦
      (((∫ x in a..b, f ((x : ℂ) + ((-R k : ℝ) : ℂ) * I)) -
        ∫ x in a..b, f ((x : ℂ) + (R k : ℂ) * I)) +
          I • ∫ y in (-R k)..R k, f ((b : ℂ) + (y : ℂ) * I)) -
        I • ∫ y in (-R k)..R k, f ((a : ℂ) + (y : ℂ) * I)) atTop
      (𝓝 (((0 - 0) + I • ∫ y : ℝ, f ((b : ℂ) + (y : ℂ) * I)) -
        I • ∫ y : ℝ, f ((a : ℂ) + (y : ℂ) * I))) :=
    (((hbot.sub htop).add (hright.const_smul I)).sub (hleft.const_smul I))
  have hzero : (((0 - 0) + I • ∫ y : ℝ, f ((b : ℂ) + (y : ℂ) * I)) -
      I • ∫ y : ℝ, f ((a : ℂ) + (y : ℂ) * I)) = 0 :=
    tendsto_nhds_unique hlim (by simpa only [hrect] using tendsto_const_nhds)
  simp only [sub_zero, zero_add, smul_eq_mul, sub_eq_zero] at hzero
  exact (mul_left_cancel₀ Complex.I_ne_zero hzero).symm

theorem integral_rpow_neg_im_mul_gaussianWindow (a : ℝ) (ha : 0 < a)
    {T : ℝ} (hT : 0 < T) :
    ∫ y : ℝ, (a : ℂ) ^ (-(y : ℂ) * I) * (gaussianWindow (y / T) : ℂ) =
      ((T * Real.sqrt (2 * Real.pi) * gaussianWindow (T * Real.log a) : ℝ) : ℂ) := by
  have hsmul := Measure.integral_comp_mul_left
    (fun y : ℝ ↦ (a : ℂ) ^ (-(y : ℂ) * I) * (gaussianWindow (y / T) : ℂ)) T
  rw [abs_of_pos (inv_pos.mpr hT), Complex.real_smul, Complex.ofReal_inv] at hsmul
  have hcongr :
      (∫ u : ℝ, (a : ℂ) ^ (-((T * u : ℝ) : ℂ) * I) * (gaussianWindow ((T * u) / T) : ℂ)) =
      ∫ u : ℝ, (gaussianWindow u : ℂ) *
        Complex.exp (-I * (u : ℂ) * ((T * Real.log a : ℝ) : ℂ)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    have hdiv : T * u / T = u := mul_div_cancel_left₀ u hT.ne'
    rw [hdiv, mul_comm _ (gaussianWindow u : ℂ)]
    congr 1
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr ha.ne'), ← Complex.ofReal_log ha.le]
    congr 1; push_cast; ring
  have hinv_eq : (T⁻¹ : ℂ) * ∫ y : ℝ, (a : ℂ) ^ (-(y : ℂ) * I) * (gaussianWindow (y / T) : ℂ) =
      ((Real.sqrt (2 * Real.pi) * gaussianWindow (T * Real.log a) : ℝ) : ℂ) := by
    calc (T⁻¹ : ℂ) * ∫ y : ℝ, (a : ℂ) ^ (-(y : ℂ) * I) * (gaussianWindow (y / T) : ℂ)
        = ∫ u : ℝ, (a : ℂ) ^ (-((T * u : ℝ) : ℂ) * I) *
            (gaussianWindow ((T * u) / T) : ℂ) := hsmul.symm
      _ = ∫ u : ℝ, (gaussianWindow u : ℂ) *
            Complex.exp (-I * (u : ℂ) * ((T * Real.log a : ℝ) : ℂ)) := hcongr
      _ = ((Real.sqrt (2 * Real.pi) * gaussianWindow (T * Real.log a) : ℝ) : ℂ) :=
            integral_gaussianWindow_fourier (T * Real.log a)
  calc ∫ y : ℝ, (a : ℂ) ^ (-(y : ℂ) * I) * (gaussianWindow (y / T) : ℂ)
      = (T : ℂ) * ((T⁻¹ : ℂ) *
          ∫ y : ℝ, (a : ℂ) ^ (-(y : ℂ) * I) * (gaussianWindow (y / T) : ℂ)) := by
        rw [← mul_assoc, mul_inv_cancel₀ (ofReal_ne_zero.mpr hT.ne'), one_mul]
    _ = (T : ℂ) * ((Real.sqrt (2 * Real.pi) * gaussianWindow (T * Real.log a) : ℝ) : ℂ) := by
        rw [hinv_eq]
    _ = ((T * Real.sqrt (2 * Real.pi) * gaussianWindow (T * Real.log a) : ℝ) : ℂ) := by
        push_cast; ring

theorem integrable_rpow_neg_mul_gaussFactor (a : ℝ) (ha : 0 < a) {T x : ℝ} (hT : 1 ≤ T)
    (hx_lo : 3 / 4 ≤ x) (hx_hi : x ≤ 2) :
    Integrable (fun y : ℝ ↦ (a : ℂ) ^ (-((x : ℂ) + (y : ℂ) * I)) *
      gaussFactor T ((x : ℂ) + (y : ℂ) * I)) := by
  have hT_pos : 0 < T := by linarith
  have hcont : Continuous (fun y : ℝ ↦ (a : ℂ) ^ (-((x : ℂ) + (y : ℂ) * I)) *
      gaussFactor T ((x : ℂ) + (y : ℂ) * I)) := by
    refine Continuous.mul ?_ ((differentiable_gaussFactor T).continuous.comp
      (continuous_const.add (continuous_ofReal.mul continuous_const)))
    exact continuous_const.cpow
      ((continuous_const.add (continuous_ofReal.mul continuous_const)).neg)
      (fun _ ↦ Or.inl (by simpa only [Complex.ofReal_re] using ha))
  refine ((integrable_exp_neg_div_sq hT_pos).const_mul (a ^ (-x) * Real.exp 1)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ha]
  simp only [neg_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero]
  have hgf := norm_gaussFactor_le hT hx_lo hx_hi (y := y)
  calc a ^ (-x) * ‖gaussFactor T ((x : ℂ) + (y : ℂ) * I)‖
      ≤ a ^ (-x) * (Real.exp 1 * Real.exp (-y ^ 2 / (2 * T ^ 2))) :=
        mul_le_mul_of_nonneg_left hgf (Real.rpow_nonneg ha.le _)
    _ = a ^ (-x) * Real.exp 1 * Real.exp (-y ^ 2 / (2 * T ^ 2)) := by ring

theorem integral_rpow_neg_mul_gaussFactor_two_eq (a : ℝ) (ha : 0 < a)
    {T : ℝ} (hT : 1 ≤ T) :
    ∫ y : ℝ, (a : ℂ) ^ (-((2 : ℂ) + (y : ℂ) * I)) *
        gaussFactor T ((2 : ℂ) + (y : ℂ) * I) =
      ((T * Real.sqrt (2 * Real.pi) * a ^ (-3 / 4 : ℝ) *
        gaussianWindow (T * Real.log a) : ℝ) : ℂ) := by
  have ha_ne : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hT_pos : 0 < T := by linarith
  set f : ℂ → ℂ := fun w ↦ (a : ℂ) ^ (-w) * gaussFactor T w
  have hf_diff : DifferentiableOn ℂ f (Set.Icc (3 / 4 : ℝ) 2 ×ℂ Set.univ) := fun w _ ↦
    ((DifferentiableAt.const_cpow differentiableAt_id.neg (Or.inl ha_ne)).mul
      (differentiable_gaussFactor T w)).differentiableWithinAt
  have ha_int : Integrable (fun y : ℝ ↦ f ((3 / 4 : ℂ) + (y : ℂ) * I)) := by
    simpa only [f, Complex.ofReal_div, Complex.ofReal_ofNat] using
      integrable_rpow_neg_mul_gaussFactor a ha hT le_rfl (by norm_num)
  have hb_int : Integrable (fun y : ℝ ↦ f ((2 : ℂ) + (y : ℂ) * I)) := by
    simpa only [f, Complex.ofReal_ofNat] using
      integrable_rpow_neg_mul_gaussFactor a ha hT (by norm_num) le_rfl
  set M_a : ℝ := max (a ^ (-3 / 4 : ℝ)) (a ^ (-2 : ℝ))
  have hM_nn : 0 ≤ M_a := le_trans (Real.rpow_nonneg ha.le _) (le_max_left _ _)
  have hhoriz_bd : ∀ s : ℝ,
      ‖∫ x in (3 / 4 : ℝ)..2, f ((x : ℂ) + (s : ℂ) * I)‖ ≤
        2 * (M_a * Real.exp 1 * Real.exp (-s ^ 2 / (2 * T ^ 2))) := fun s ↦ by
    have hbd : ∀ x ∈ Set.uIcc (3 / 4 : ℝ) 2,
        ‖f ((x : ℂ) + (s : ℂ) * I)‖ ≤ M_a * Real.exp 1 * Real.exp (-s ^ 2 / (2 * T ^ 2)) :=
      fun x hx ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at hx
        dsimp only [f]
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ha]
        simp only [neg_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero]
        have ha_le : a ^ (-x) ≤ M_a := by
          rcases le_or_gt a 1 with ha1 | ha1
          · exact (Real.rpow_le_rpow_of_exponent_ge ha ha1 (by linarith [hx.2])).trans
              (le_max_right _ _)
          · exact (Real.rpow_le_rpow_of_exponent_le ha1.le (by linarith [hx.1])).trans
              (le_max_left _ _)
        exact (mul_le_mul ha_le (norm_gaussFactor_le hT hx.1 hx.2) (norm_nonneg _)
          hM_nn).trans_eq (by ring)
    calc ‖∫ x in (3 / 4 : ℝ)..2, f ((x : ℂ) + (s : ℂ) * I)‖
        ≤ (M_a * Real.exp 1 * Real.exp (-s ^ 2 / (2 * T ^ 2))) * |2 - (3 / 4 : ℝ)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦
            hbd x (Set.uIoc_subset_uIcc hx)
      _ ≤ (M_a * Real.exp 1 * Real.exp (-s ^ 2 / (2 * T ^ 2))) * 2 := by
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 2 - 3 / 4)]
          exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = 2 * (M_a * Real.exp 1 * Real.exp (-s ^ 2 / (2 * T ^ 2))) := by ring
  have hexp_zero : Tendsto (fun k : ℕ ↦ 2 * (M_a * Real.exp 1 *
      Real.exp (-((k : ℝ) ^ 2) / (2 * T ^ 2)))) atTop (𝓝 0) := by
    have hk : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 / (2 * T ^ 2)) atTop atTop :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).atTop_div_const
        (by positivity)
    have hsq : Tendsto (fun k : ℕ ↦ -((k : ℝ) ^ 2) / (2 * T ^ 2)) atTop atBot := by
      simpa only [Function.comp_def, neg_div] using tendsto_neg_atTop_atBot.comp hk
    simpa only [Function.comp_def, mul_zero] using
      ((Real.tendsto_exp_atBot.comp hsq).const_mul (M_a * Real.exp 1)).const_mul 2
  have htop : Tendsto (fun k : ℕ ↦ ∫ x in (3 / 4 : ℝ)..2, f ((x : ℂ) + ((k : ℝ) : ℂ) * I))
      atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ hhoriz_bd (k : ℝ)) hexp_zero)
  have hbot : Tendsto (fun k : ℕ ↦ ∫ x in (3 / 4 : ℝ)..2,
      f ((x : ℂ) + ((-(k : ℝ) : ℝ) : ℂ) * I)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
        simpa only [neg_sq] using hhoriz_bd (-(k : ℝ))) hexp_zero)
  have hvert := integral_vertical_eq_of_tendsto_horiz (by norm_num : (3 / 4 : ℝ) ≤ 2) hf_diff
    (by simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using ha_int)
    (by simpa only [Complex.ofReal_ofNat] using hb_int)
    (fun k : ℕ ↦ (k : ℝ)) tendsto_natCast_atTop_atTop htop hbot
  have heval : ∫ y : ℝ, f (((3 / 4 : ℝ) : ℂ) + (y : ℂ) * I) =
      ((T * Real.sqrt (2 * Real.pi) * a ^ (-3 / 4 : ℝ) *
        gaussianWindow (T * Real.log a) : ℝ) : ℂ) := by
    have hcongr : (fun y : ℝ ↦ f (((3 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) =
        fun y : ℝ ↦ ((a ^ (-3 / 4 : ℝ) : ℝ) : ℂ) *
          ((a : ℂ) ^ (-(y : ℂ) * I) * (gaussianWindow (y / T) : ℂ)) := by
      ext y
      dsimp only [f]
      rw [show ((3 / 4 : ℝ) : ℂ) = (3 / 4 : ℂ) by push_cast; rfl,
        gaussFactor_vertical_three_quarters]
      have hcpow : (a : ℂ) ^ (-((3 / 4 : ℂ) + (y : ℂ) * I)) =
          ((a ^ (-3 / 4 : ℝ) : ℝ) : ℂ) * (a : ℂ) ^ (-(y : ℂ) * I) := by
        rw [Complex.cpow_def_of_ne_zero ha_ne, Complex.cpow_def_of_ne_zero ha_ne,
          Real.rpow_def_of_pos ha, Complex.ofReal_exp, ← Complex.exp_add,
          ← Complex.ofReal_log ha.le]
        congr 1; push_cast; ring
      rw [hcpow, mul_assoc]
    rw [hcongr, integral_const_mul, integral_rpow_neg_im_mul_gaussianWindow a ha hT_pos]
    push_cast; ring
  simpa only [f, Complex.ofReal_ofNat] using hvert.symm.trans heval

/-! ### 3. Resonator Polynomials and Contour Shift of `(-L'/L) * R₊ * R₋ * G_T` -/

/-- Forward Dirichlet resonator Euler factor `∏ p ∈ S, (1 + χ p * p ^ (3/4 - w))`. -/
@[expose] noncomputable def resPlus (S : Finset ℕ) (χ : DirichletCharacter ℂ 3) (w : ℂ) : ℂ :=
  ∏ p ∈ S, (1 + χ p * (p : ℂ) ^ ((3 / 4 : ℂ) - w))

/-- Conjugate Dirichlet resonator Euler factor `∏ p ∈ S, (1 + star (χ p) * p ^ (w - 3/4))`. -/
@[expose] noncomputable def resMinus (S : Finset ℕ) (χ : DirichletCharacter ℂ 3) (w : ℂ) : ℂ :=
  ∏ p ∈ S, (1 + star (χ p) * (p : ℂ) ^ (w - (3 / 4 : ℂ)))

/-- Product of `χ p` over primes `p ∈ U`. -/
@[expose] noncomputable def charPlus (χ : DirichletCharacter ℂ 3) (U : Finset ℕ) : ℂ :=
  ∏ p ∈ U, χ p

theorem charPlus_def (χ : DirichletCharacter ℂ 3) (U : Finset ℕ) :
    charPlus χ U = ∏ p ∈ U, χ p :=
  rfl

/-- Product of `star (χ p)` over primes `p ∈ V`. -/
@[expose] noncomputable def charMinus (χ : DirichletCharacter ℂ 3) (V : Finset ℕ) : ℂ :=
  ∏ p ∈ V, star (χ p)

theorem charMinus_def (χ : DirichletCharacter ℂ 3) (V : Finset ℕ) :
    charMinus χ V = ∏ p ∈ V, star (χ p) :=
  rfl

private theorem prod_natCast_cpow {S U : Finset ℕ} (_hS : ∀ p ∈ S, p.Prime)
    (hU : U ⊆ S) (z : ℂ) :
    ∏ p ∈ U, (p : ℂ) ^ z = (gProd U : ℂ) ^ z := by
  induction U using Finset.induction_on with
  | empty => simp [gProd]
  | @insert a s ha ih =>
    have hsS : s ⊆ S := (Finset.subset_insert a s).trans hU
    rw [Finset.prod_insert ha, ih hsS, gProd_insert ha, Nat.cast_mul,
      ← Complex.ofReal_natCast a, ← Complex.ofReal_natCast (gProd s),
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

theorem resPlus_eq_sum (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (χ : DirichletCharacter ℂ 3) (w : ℂ) :
    resPlus S χ w =
      ∑ U ∈ S.powerset, charPlus χ U * (gProd U : ℂ) ^ ((3 / 4 : ℂ) - w) := by
  rw [resPlus, Finset.prod_one_add]
  refine Finset.sum_congr rfl fun U hU ↦ ?_
  rw [Finset.prod_mul_distrib, charPlus, prod_natCast_cpow hS (Finset.mem_powerset.mp hU)]

theorem resMinus_eq_sum (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (χ : DirichletCharacter ℂ 3) (w : ℂ) :
    resMinus S χ w =
      ∑ V ∈ S.powerset, charMinus χ V * (gProd V : ℂ) ^ (w - (3 / 4 : ℂ)) := by
  rw [resMinus, Finset.prod_one_add]
  refine Finset.sum_congr rfl fun V hV ↦ ?_
  rw [Finset.prod_mul_distrib, charMinus, prod_natCast_cpow hS (Finset.mem_powerset.mp hV)]

theorem resMinus_three_quarters_eq_star (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (χ : DirichletCharacter ℂ 3) (y : ℝ) :
    resMinus S χ ((3 / 4 : ℂ) + (y : ℂ) * I) =
      star (resPlus S χ ((3 / 4 : ℂ) + (y : ℂ) * I)) := by
  dsimp only [resMinus, resPlus]
  rw [Complex.star_def, map_prod]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp_pos : 0 < p := (hS p hp).pos
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  rw [map_add, map_one, map_mul]
  congr 2
  rw [Complex.cpow_def_of_ne_zero hp_ne, Complex.cpow_def_of_ne_zero hp_ne, ← Complex.exp_conj,
    ← Complex.ofReal_natCast p, ← Complex.ofReal_log (Nat.cast_nonneg p)]
  congr 1
  simp only [map_mul, map_add, map_sub, Complex.conj_ofReal, Complex.conj_I]
  ring

theorem norm_resPlus_mul_resMinus_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (χ : DirichletCharacter ℂ 3) {x y : ℝ} (hx_lo : 3 / 4 ≤ x) (hx_hi : x ≤ 2) :
    ‖resPlus S χ ((x : ℂ) + (y : ℂ) * I) * resMinus S χ ((x : ℂ) + (y : ℂ) * I)‖ ≤
      ∏ p ∈ S, 2 * (1 + (p : ℝ) ^ (5 / 4 : ℝ)) := by
  rw [norm_mul, resPlus, resMinus, Complex.norm_prod, Complex.norm_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun p hp ↦ ?_
  have hp_pr := hS p hp
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.one_lt.le
  have h1 : ‖1 + χ p * (p : ℂ) ^ ((3 / 4 : ℂ) - ((x : ℂ) + (y : ℂ) * I))‖ ≤ 2 := by
    calc ‖1 + χ p * (p : ℂ) ^ ((3 / 4 : ℂ) - ((x : ℂ) + (y : ℂ) * I))‖
        ≤ ‖(1 : ℂ)‖ + ‖χ p‖ * ‖(p : ℂ) ^ ((3 / 4 : ℂ) - ((x : ℂ) + (y : ℂ) * I))‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ 1 + 1 * (p : ℝ) ^ (3 / 4 - x) := by
          rw [norm_one, Complex.norm_natCast_cpow_of_pos hp_pr.pos]
          simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero, show ((3 / 4 : ℂ)).re = 3 / 4 by norm_num]
          gcongr
          exact χ.norm_le_one p
      _ ≤ 1 + 1 := by
          gcongr; rw [one_mul]; exact Real.rpow_le_one_of_one_le_of_nonpos hp_ge1 (by linarith)
      _ = 2 := by norm_num
  have h2 : ‖1 + star (χ p) * (p : ℂ) ^ (((x : ℂ) + (y : ℂ) * I) - (3 / 4 : ℂ))‖ ≤
      1 + (p : ℝ) ^ (5 / 4 : ℝ) := by
    calc ‖1 + star (χ p) * (p : ℂ) ^ (((x : ℂ) + (y : ℂ) * I) - (3 / 4 : ℂ))‖
        ≤ ‖(1 : ℂ)‖ + ‖star (χ p)‖ * ‖(p : ℂ) ^ (((x : ℂ) + (y : ℂ) * I) - (3 / 4 : ℂ))‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ 1 + 1 * (p : ℝ) ^ (x - 3 / 4) := by
          rw [norm_one, Complex.norm_natCast_cpow_of_pos hp_pr.pos, norm_star]
          simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero, show ((3 / 4 : ℂ)).re = 3 / 4 by norm_num]
          gcongr
          exact χ.norm_le_one p
      _ ≤ 1 + (p : ℝ) ^ (5 / 4 : ℝ) := by
          rw [one_mul]
          have hr : (p : ℝ) ^ (x - 3 / 4) ≤ (p : ℝ) ^ (5 / 4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)
          linarith
  exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)

private theorem differentiable_finset_prod_complex {S : Finset ℕ}
    {g : ℕ → ℂ → ℂ} (hg : ∀ p ∈ S, Differentiable ℂ (g p)) :
    Differentiable ℂ (fun w ↦ ∏ p ∈ S, g p w) := by
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using differentiable_const (1 : ℂ)
  | @insert a s ha ih =>
    have hprod : (fun w ↦ ∏ p ∈ insert a s, g p w) =
        fun w ↦ g a w * ∏ p ∈ s, g p w := by
      ext w; exact Finset.prod_insert ha
    rw [hprod]
    exact (hg a (Finset.mem_insert_self a s)).mul
      (ih fun p hp ↦ hg p (Finset.mem_insert_of_mem hp))

theorem differentiable_resPlus (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (χ : DirichletCharacter ℂ 3) : Differentiable ℂ (resPlus S χ) := by
  refine differentiable_finset_prod_complex fun p hp ↦ ?_
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hS p hp).pos
  exact (differentiable_const _).add ((differentiable_const _).mul
    ((differentiable_const _).cpow ((differentiable_const _).sub differentiable_id)
      (fun _ ↦ Or.inl (by simp [hp_pos]))))

theorem differentiable_resMinus (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (χ : DirichletCharacter ℂ 3) : Differentiable ℂ (resMinus S χ) := by
  refine differentiable_finset_prod_complex fun p hp ↦ ?_
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hS p hp).pos
  exact (differentiable_const _).add ((differentiable_const _).mul
    ((differentiable_const _).cpow (differentiable_id.sub (differentiable_const _))
      (fun _ ↦ Or.inl (by simp [hp_pos]))))

theorem summable_vonMangoldt_div_rpow {c : ℝ} (hc : 1 < c) :
    Summable fun n : ℕ ↦ (Λ n : ℝ) / (n : ℝ) ^ c := by
  set eps : ℝ := (c - 1) / 2
  have heps : 0 < eps := by dsimp only [eps]; linarith
  refine ((Real.summable_one_div_nat_rpow.mpr (show 1 < 1 + eps by linarith)).mul_left
    (1 / eps)).of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [ArithmeticFunction.map_zero, CharP.cast_eq_zero, zero_div]; positivity
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlog_le : Real.log (n : ℝ) ≤ (1 / eps) * (n : ℝ) ^ eps := by
      have h1 : eps * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ eps) :=
        (Real.log_rpow hn_pos eps).symm
      have h2 : Real.log ((n : ℝ) ^ eps) ≤ (n : ℝ) ^ eps :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos eps)).trans (by linarith)
      rw [one_div, inv_mul_eq_div, le_div_iff₀' heps]; linarith
    calc (Λ n : ℝ) / (n : ℝ) ^ c
        ≤ Real.log (n : ℝ) / (n : ℝ) ^ c :=
          div_le_div_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log (by positivity)
      _ ≤ ((1 / eps) * (n : ℝ) ^ eps) / (n : ℝ) ^ c :=
          div_le_div_of_nonneg_right hlog_le (by positivity)
      _ = (1 / eps) * (1 / (n : ℝ) ^ (1 + eps)) := by
          rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos,
            one_div ((n : ℝ) ^ (1 + eps)), ← Real.rpow_neg hn_pos.le]
          congr 2; dsimp only [eps]; ring

theorem norm_lSeriesTerm_vonMangoldt_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    (y : ℝ) (k : ℕ) :
    ‖LSeries.term (fun m ↦ (χ ↑m : ℂ) * (Λ m : ℂ)) ((2 : ℂ) + (y : ℂ) * I) k‖ ≤
      Λ k / (k : ℝ) ^ (2 : ℝ) := by
  have hs_re : ((2 : ℂ) + (y : ℂ) * I).re = 2 := by simp
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [LSeries.term_zero, ArithmeticFunction.map_zero]
  · rw [LSeries.term_of_ne_zero hk.ne', norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Complex.norm_natCast_cpow_of_pos hk, hs_re]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one k))
      (by positivity)

theorem norm_neg_logDeriv_LFunction_at_two_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (y : ℝ) :
    ‖-logDeriv χ.LFunction ((2 : ℂ) + (y : ℂ) * I)‖ ≤
      ∑' n : ℕ, Λ n / (n : ℝ) ^ (2 : ℝ) := by
  have hs_re : ((2 : ℂ) + (y : ℂ) * I).re = 2 := by simp
  have hlog := χ.logDeriv_LFunction_eq_neg_LSeries (by rw [hs_re]; norm_num)
  rw [hlog, neg_neg]
  have hsumm_real : Summable fun n : ℕ ↦ Λ n / (n : ℝ) ^ (2 : ℝ) :=
    summable_vonMangoldt_div_rpow (by norm_num)
  have hsumm_cplx : Summable fun n : ℕ ↦
      LSeries.term (fun m ↦ (χ ↑m : ℂ) * (Λ m : ℂ)) ((2 : ℂ) + (y : ℂ) * I) n :=
    summable_norm_iff.mp (hsumm_real.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (norm_lSeriesTerm_vonMangoldt_le χ y))
  exact (norm_tsum_le_tsum_norm hsumm_cplx.norm).trans
    (hsumm_cplx.norm.tsum_le_tsum (norm_lSeriesTerm_vonMangoldt_le χ y) hsumm_real)

theorem contour_shift_integrals_eq
    {χ : DirichletCharacter ℂ 3} (hχ : χ ≠ 1) (hRH : χ.RiemannHypothesis)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {M T : ℝ} (hM_nn : 0 ≤ M) (hT : 1 ≤ T)
    (hbd_line : ∀ ξ : ℝ, ‖logDeriv χ.LFunction ((3 / 4 : ℂ) + (ξ : ℂ) * I)‖ ≤ M) :
    ∫ y : ℝ, (-logDeriv χ.LFunction ((3 / 4 : ℂ) + (y : ℂ) * I)) *
        resPlus S χ ((3 / 4 : ℂ) + (y : ℂ) * I) *
        resMinus S χ ((3 / 4 : ℂ) + (y : ℂ) * I) *
        gaussFactor T ((3 / 4 : ℂ) + (y : ℂ) * I) =
      ∫ y : ℝ, (-logDeriv χ.LFunction ((2 : ℂ) + (y : ℂ) * I)) *
        resPlus S χ ((2 : ℂ) + (y : ℂ) * I) *
        resMinus S χ ((2 : ℂ) + (y : ℂ) * I) *
        gaussFactor T ((2 : ℂ) + (y : ℂ) * I) := by
  have hT_pos : 0 < T := by linarith
  set f : ℂ → ℂ := fun w ↦
    (-logDeriv χ.LFunction w) * resPlus S χ w * resMinus S χ w * gaussFactor T w
  have hf_diff : DifferentiableOn ℂ f (Set.Icc (3 / 4 : ℝ) 2 ×ℂ Set.univ) := by
    intro w hw
    have hw_re : 1 / 2 < w.re := by linarith [(Complex.mem_reProdIm.mp hw).1.1]
    have hL_ne : χ.LFunction w ≠ 0 := hRH.LFunction_ne_zero_of_half_lt_re_of_ne_one hχ hw_re
    have hL_ana : AnalyticAt ℂ χ.LFunction w :=
      (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticAt
        (isOpen_univ.mem_nhds (Set.mem_univ _))
    have hlog_diff : DifferentiableAt ℂ (fun z ↦ -logDeriv χ.LFunction z) w :=
      (AnalyticAt.logDeriv hL_ana hL_ne).differentiableAt.neg
    exact (((hlog_diff.mul (differentiable_resPlus S hS χ w)).mul
      (differentiable_resMinus S hS χ w)).mul
      (differentiable_gaussFactor T w)).differentiableWithinAt
  set C_R : ℝ := ∏ p ∈ S, 2 * (1 + (p : ℝ) ^ (5 / 4 : ℝ))
  have hCR_nn : 0 ≤ C_R := Finset.prod_nonneg fun p _ ↦ by positivity
  have ha_cont : Continuous (fun y : ℝ ↦ f ((3 / 4 : ℂ) + (y : ℂ) * I)) :=
    hf_diff.continuousOn.comp_continuous
      (continuous_const.add (continuous_ofReal.mul continuous_const))
      (fun y ↦ ⟨⟨by simp, by simp; norm_num⟩, Set.mem_univ _⟩)
  have ha_int : Integrable (fun y : ℝ ↦ f ((3 / 4 : ℂ) + (y : ℂ) * I)) := by
    refine ((integrable_exp_neg_div_sq hT_pos).const_mul (M * C_R * Real.exp 1)).mono'
      ha_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [f]
    rw [norm_mul, norm_mul, norm_mul, mul_assoc ‖-logDeriv _ _‖,
      ← norm_mul (resPlus _ _ _) (resMinus _ _ _), norm_neg]
    have h1 := hbd_line y
    have h2 : ‖resPlus S χ ((3 / 4 : ℂ) + (y : ℂ) * I) *
        resMinus S χ ((3 / 4 : ℂ) + (y : ℂ) * I)‖ ≤ C_R := by
      simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using
        norm_resPlus_mul_resMinus_le S hS χ (x := 3 / 4) (y := y) le_rfl (by norm_num)
    have h3 : ‖gaussFactor T ((3 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
        Real.exp 1 * Real.exp (-y ^ 2 / (2 * T ^ 2)) := by
      simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using
        norm_gaussFactor_le hT (x := 3 / 4) (y := y) le_rfl (by norm_num)
    calc ‖logDeriv χ.LFunction ((3 / 4 : ℂ) + (y : ℂ) * I)‖ *
          ‖resPlus S χ ((3 / 4 : ℂ) + (y : ℂ) * I) *
            resMinus S χ ((3 / 4 : ℂ) + (y : ℂ) * I)‖ *
          ‖gaussFactor T ((3 / 4 : ℂ) + (y : ℂ) * I)‖
        ≤ M * C_R * (Real.exp 1 * Real.exp (-y ^ 2 / (2 * T ^ 2))) :=
          mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) hM_nn) h3 (norm_nonneg _) (by positivity)
      _ = M * C_R * Real.exp 1 * Real.exp (-y ^ 2 / (2 * T ^ 2)) := by ring
  have hb_cont : Continuous (fun y : ℝ ↦ f ((2 : ℂ) + (y : ℂ) * I)) :=
    hf_diff.continuousOn.comp_continuous
      (continuous_const.add (continuous_ofReal.mul continuous_const))
      (fun y ↦ ⟨⟨by simp; norm_num, by simp⟩, Set.mem_univ _⟩)
  set M₂ : ℝ := ∑' n : ℕ, Λ n / (n : ℝ) ^ (2 : ℝ)
  have hM₂_nn : 0 ≤ M₂ := tsum_nonneg fun _ ↦ by positivity
  have hb_int : Integrable (fun y : ℝ ↦ f ((2 : ℂ) + (y : ℂ) * I)) := by
    refine ((integrable_exp_neg_div_sq hT_pos).const_mul (M₂ * C_R * Real.exp 1)).mono'
      hb_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [f]
    rw [norm_mul, norm_mul, norm_mul, mul_assoc ‖-logDeriv _ _‖,
      ← norm_mul (resPlus _ _ _) (resMinus _ _ _)]
    have h1 := norm_neg_logDeriv_LFunction_at_two_le χ y
    have h2 : ‖resPlus S χ ((2 : ℂ) + (y : ℂ) * I) *
        resMinus S χ ((2 : ℂ) + (y : ℂ) * I)‖ ≤ C_R := by
      simpa only [Complex.ofReal_ofNat] using
        norm_resPlus_mul_resMinus_le S hS χ (x := 2) (y := y) (by norm_num) le_rfl
    have h3 : ‖gaussFactor T ((2 : ℂ) + (y : ℂ) * I)‖ ≤
        Real.exp 1 * Real.exp (-y ^ 2 / (2 * T ^ 2)) := by
      simpa only [Complex.ofReal_ofNat] using
        norm_gaussFactor_le hT (x := 2) (y := y) (by norm_num) le_rfl
    calc ‖-logDeriv χ.LFunction ((2 : ℂ) + (y : ℂ) * I)‖ *
          ‖resPlus S χ ((2 : ℂ) + (y : ℂ) * I) *
            resMinus S χ ((2 : ℂ) + (y : ℂ) * I)‖ *
          ‖gaussFactor T ((2 : ℂ) + (y : ℂ) * I)‖
        ≤ M₂ * C_R * (Real.exp 1 * Real.exp (-y ^ 2 / (2 * T ^ 2))) :=
          mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) hM₂_nn) h3 (norm_nonneg _) (by positivity)
      _ = M₂ * C_R * Real.exp 1 * Real.exp (-y ^ 2 / (2 * T ^ 2)) := by ring
  obtain ⟨C_h, hCh, hhoriz⟩ := DirichletCharacter.exists_horizontal_line_logDeriv_LFunction_le
  have hprim : χ.IsPrimitive := isPrimitive_of_ne_one_of_prime Nat.prime_three hχ
  have hR_ex : ∀ k : ℕ, ∃ Rk : ℝ, (k : ℝ) + 2 ≤ Rk ∧ Rk ≤ (k : ℝ) + 3 ∧
      ∀ σ : ℝ, (-1 : ℝ) ≤ σ → σ ≤ 2 →
        ‖logDeriv χ.LFunction ((σ : ℂ) + (Rk : ℂ) * I)‖ ≤
          C_h * (Real.log ((3 : ℝ) * ((k : ℝ) + 6))) ^ 2 ∧
        ‖logDeriv χ.LFunction ((σ : ℂ) + ((-Rk : ℝ) : ℂ) * I)‖ ≤
          C_h * (Real.log ((3 : ℝ) * ((k : ℝ) + 6))) ^ 2 := fun k ↦ by
    obtain ⟨Rk, hlo, hhi, _, hbd⟩ := hhoriz χ hprim hχ ((k : ℝ) + 2) (by linarith)
    refine ⟨Rk, hlo, by linarith, fun σ h1 h2 ↦ ?_⟩
    obtain ⟨hp, hm⟩ := hbd σ h1 h2
    have hlog_eq : ((3 : ℕ) : ℝ) * ((k : ℝ) + 2 + 4) = 3 * ((k : ℝ) + 6) := by norm_num; ring
    rw [hlog_eq] at hp hm
    refine ⟨hp, ?_⟩
    rwa [show (σ : ℂ) + ((-Rk : ℝ) : ℂ) * I = (σ : ℂ) - (Rk : ℂ) * I by push_cast; ring]
  choose R hR_lo hR_hi hR_bd using hR_ex
  have hR_top : Tendsto R atTop atTop :=
    tendsto_atTop_mono hR_lo (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hhoriz_term : ∀ (k : ℕ) (sg : Bool),
      ‖∫ x in (3 / 4 : ℝ)..2,
        f ((x : ℂ) + ((if sg then R k else -R k : ℝ) : ℂ) * I)‖ ≤
        2 * (C_h * C_R * Real.exp 1 * (Real.log (3 * ((k : ℝ) + 6))) ^ 2 *
          Real.exp (-((k : ℝ) + 2) ^ 2 / (2 * T ^ 2))) := fun k sg ↦ by
    set s : ℝ := if sg then R k else -R k
    have hs_sq : ((k : ℝ) + 2) ^ 2 ≤ s ^ 2 := by
      have hk2 : 0 ≤ (k : ℝ) + 2 := by positivity
      cases sg
      · simp only [s, Bool.false_eq_true, ↓reduceIte, neg_sq]; nlinarith [hR_lo k]
      · simp only [s, ↓reduceIte]; nlinarith [hR_lo k]
    have hbd_x : ∀ x ∈ Set.uIcc (3 / 4 : ℝ) 2,
        ‖f ((x : ℂ) + (s : ℂ) * I)‖ ≤
          C_h * C_R * Real.exp 1 * (Real.log (3 * ((k : ℝ) + 6))) ^ 2 *
            Real.exp (-((k : ℝ) + 2) ^ 2 / (2 * T ^ 2)) := fun x hx ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hx
      dsimp only [f]
      rw [norm_mul, norm_mul, norm_mul, mul_assoc ‖-logDeriv _ _‖,
        ← norm_mul (resPlus _ _ _) (resMinus _ _ _), norm_neg]
      have h1 : ‖logDeriv χ.LFunction ((x : ℂ) + (s : ℂ) * I)‖ ≤
          C_h * (Real.log (3 * ((k : ℝ) + 6))) ^ 2 := by
        cases sg
        · exact (hR_bd k x (by linarith [hx.1]) hx.2).2
        · exact (hR_bd k x (by linarith [hx.1]) hx.2).1
      have h2 : ‖resPlus S χ ((x : ℂ) + (s : ℂ) * I) *
          resMinus S χ ((x : ℂ) + (s : ℂ) * I)‖ ≤ C_R :=
        norm_resPlus_mul_resMinus_le S hS χ hx.1 hx.2
      have h3 : ‖gaussFactor T ((x : ℂ) + (s : ℂ) * I)‖ ≤
          Real.exp 1 * Real.exp (-((k : ℝ) + 2) ^ 2 / (2 * T ^ 2)) :=
        (norm_gaussFactor_le hT hx.1 hx.2 (y := s)).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (div_le_div_of_nonneg_right (by linarith [hs_sq]) (by positivity)))
            (Real.exp_pos 1).le)
      calc ‖logDeriv χ.LFunction ((x : ℂ) + (s : ℂ) * I)‖ *
            ‖resPlus S χ ((x : ℂ) + (s : ℂ) * I) *
              resMinus S χ ((x : ℂ) + (s : ℂ) * I)‖ *
            ‖gaussFactor T ((x : ℂ) + (s : ℂ) * I)‖
          ≤ (C_h * (Real.log (3 * ((k : ℝ) + 6))) ^ 2) * C_R *
              (Real.exp 1 * Real.exp (-((k : ℝ) + 2) ^ 2 / (2 * T ^ 2))) :=
            mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h3 (norm_nonneg _)
              (by positivity)
        _ = C_h * C_R * Real.exp 1 * (Real.log (3 * ((k : ℝ) + 6))) ^ 2 *
              Real.exp (-((k : ℝ) + 2) ^ 2 / (2 * T ^ 2)) := by ring
    calc ‖∫ x in (3 / 4 : ℝ)..2, f ((x : ℂ) + (s : ℂ) * I)‖
        ≤ (C_h * C_R * Real.exp 1 * (Real.log (3 * ((k : ℝ) + 6))) ^ 2 *
            Real.exp (-((k : ℝ) + 2) ^ 2 / (2 * T ^ 2))) * |2 - (3 / 4 : ℝ)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦
            hbd_x x (Set.uIoc_subset_uIcc hx)
      _ ≤ 2 * (C_h * C_R * Real.exp 1 * (Real.log (3 * ((k : ℝ) + 6))) ^ 2 *
            Real.exp (-((k : ℝ) + 2) ^ 2 / (2 * T ^ 2))) := by
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 2 - 3 / 4)]
          have : 0 ≤ C_h * C_R * Real.exp 1 * (Real.log (3 * ((k : ℝ) + 6))) ^ 2 *
              Real.exp (-((k : ℝ) + 2) ^ 2 / (2 * T ^ 2)) := by positivity
          linarith
  have hdecay : Tendsto (fun k : ℕ ↦ 2 * (C_h * C_R * Real.exp 1 *
      (Real.log (3 * ((k : ℝ) + 6))) ^ 2 * Real.exp (-((k : ℝ) + 2) ^ 2 / (2 * T ^ 2))))
      atTop (𝓝 0) := by
    have hev_dom : ∀ k : ℕ,
        (Real.log (3 * ((k : ℝ) + 6))) ^ 2 * Real.exp (-((k : ℝ) + 2) ^ 2 / (2 * T ^ 2)) ≤
          (36 * T ^ 2) * Real.exp (-((k : ℝ) + 2) ^ 2 / (4 * T ^ 2)) := fun k ↦ by
      have hk6_pos : (0 : ℝ) < 3 * ((k : ℝ) + 6) := by positivity
      have hk2_nn : 0 ≤ (k : ℝ) + 2 := by positivity
      have hlog_le : Real.log (3 * ((k : ℝ) + 6)) ≤ 3 * ((k : ℝ) + 2) := by
        have hlin : 3 * ((k : ℝ) + 6) ≤ Real.exp (3 * ((k : ℝ) + 2)) := by
          have hexp_ge : 1 + 3 * ((k : ℝ) + 2) + (3 * ((k : ℝ) + 2)) ^ 2 / 2 ≤
              Real.exp (3 * ((k : ℝ) + 2)) := by
            have h1 := Real.sum_le_exp_of_nonneg (x := 3 * ((k : ℝ) + 2)) (by positivity) 3
            simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
              Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
              Nat.factorial_two, Nat.cast_ofNat] using h1
          nlinarith
        exact (Real.log_le_log hk6_pos hlin).trans_eq (Real.log_exp _)
      have hsq_le : (Real.log (3 * ((k : ℝ) + 6))) ^ 2 ≤ 9 * ((k : ℝ) + 2) ^ 2 := by
        have := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_le 2
        linarith
      have hsplit : -((k : ℝ) + 2) ^ 2 / (2 * T ^ 2) =
          -((k : ℝ) + 2) ^ 2 / (4 * T ^ 2) + (-((k : ℝ) + 2) ^ 2 / (4 * T ^ 2)) := by ring
      rw [hsplit, Real.exp_add]
      have hhalf_le : 9 * ((k : ℝ) + 2) ^ 2 * Real.exp (-((k : ℝ) + 2) ^ 2 / (4 * T ^ 2)) ≤
          36 * T ^ 2 := by
        have hexp_inv : Real.exp (-((k : ℝ) + 2) ^ 2 / (4 * T ^ 2)) *
            (((k : ℝ) + 2) ^ 2 / (4 * T ^ 2)) ≤ 1 := by
          rw [neg_div, Real.exp_neg, mul_comm]
          exact div_le_one_of_le₀
            (by linarith [Real.add_one_le_exp (((k : ℝ) + 2) ^ 2 / (4 * T ^ 2))])
            (Real.exp_pos _).le
        have hid : 9 * ((k : ℝ) + 2) ^ 2 * Real.exp (-((k : ℝ) + 2) ^ 2 / (4 * T ^ 2)) =
            36 * T ^ 2 * (Real.exp (-((k : ℝ) + 2) ^ 2 / (4 * T ^ 2)) *
              (((k : ℝ) + 2) ^ 2 / (4 * T ^ 2))) := by
          field_simp [hT_pos.ne']; ring
        rw [hid]
        nlinarith [show (0 : ℝ) ≤ 36 * T ^ 2 by positivity]
      calc (Real.log (3 * ((k : ℝ) + 6))) ^ 2 *
            (Real.exp (-((k : ℝ) + 2) ^ 2 / (4 * T ^ 2)) *
              Real.exp (-((k : ℝ) + 2) ^ 2 / (4 * T ^ 2)))
          ≤ (9 * ((k : ℝ) + 2) ^ 2) *
              (Real.exp (-((k : ℝ) + 2) ^ 2 / (4 * T ^ 2)) *
                Real.exp (-((k : ℝ) + 2) ^ 2 / (4 * T ^ 2))) :=
            mul_le_mul_of_nonneg_right hsq_le (by positivity)
        _ = (9 * ((k : ℝ) + 2) ^ 2 * Real.exp (-((k : ℝ) + 2) ^ 2 / (4 * T ^ 2))) *
              Real.exp (-((k : ℝ) + 2) ^ 2 / (4 * T ^ 2)) := by ring
        _ ≤ (36 * T ^ 2) * Real.exp (-((k : ℝ) + 2) ^ 2 / (4 * T ^ 2)) := by gcongr
    have htail_zero : Tendsto (fun k : ℕ ↦
        (36 * T ^ 2) * Real.exp (-((k : ℝ) + 2) ^ 2 / (4 * T ^ 2))) atTop (𝓝 0) := by
      have hp : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2) ^ 2 / (4 * T ^ 2)) atTop atTop :=
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).atTop_div_const
            (by positivity)
      have hk : Tendsto (fun k : ℕ ↦ -((k : ℝ) + 2) ^ 2 / (4 * T ^ 2)) atTop atBot := by
        simpa only [Function.comp_def, neg_div] using tendsto_neg_atTop_atBot.comp hp
      simpa only [Function.comp_def, mul_zero] using
        (Real.tendsto_exp_atBot.comp hk).const_mul (36 * T ^ 2)
    have hmid_zero : Tendsto (fun k : ℕ ↦
        (Real.log (3 * ((k : ℝ) + 6))) ^ 2 *
          Real.exp (-((k : ℝ) + 2) ^ 2 / (2 * T ^ 2))) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ by positivity) hev_dom htail_zero
    have hfac : Tendsto (fun k : ℕ ↦ 2 * (C_h * C_R * Real.exp 1 *
        ((Real.log (3 * ((k : ℝ) + 6))) ^ 2 *
          Real.exp (-((k : ℝ) + 2) ^ 2 / (2 * T ^ 2))))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (hmid_zero.const_mul (C_h * C_R * Real.exp 1)).const_mul 2
    exact hfac.congr fun k ↦ by ring
  have htop : Tendsto (fun k ↦ ∫ x in (3 / 4 : ℝ)..2, f ((x : ℂ) + ((R k : ℝ) : ℂ) * I))
      atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
        simpa only [↓reduceIte] using hhoriz_term k true) hdecay)
  have hbot : Tendsto (fun k ↦ ∫ x in (3 / 4 : ℝ)..2, f ((x : ℂ) + ((-R k : ℝ) : ℂ) * I))
      atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
        simpa only [Bool.false_eq_true, ↓reduceIte] using hhoriz_term k false) hdecay)
  have hvert := integral_vertical_eq_of_tendsto_horiz (by norm_num : (3 / 4 : ℝ) ≤ 2) hf_diff
    (by simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using ha_int)
    (by simpa only [Complex.ofReal_ofNat] using hb_int) R hR_top htop hbot
  simpa only [f, Complex.ofReal_div, Complex.ofReal_ofNat] using hvert

end Papers.arxiv_2404_17250
