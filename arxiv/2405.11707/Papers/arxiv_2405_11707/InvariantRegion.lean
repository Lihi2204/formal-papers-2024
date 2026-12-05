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

public import «Papers».arxiv_2405_11707.EnergyIdentities

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Potential-Well Invariant Region Lower Bounds

This module formalizes the potential-well lower bounds for solutions with nonnegative subcritical
initial energy $0 \le J(u_0) < d$ and $I(u_0) < 0$: there exists $\theta_2 > \theta_1 :=
C_*^{-2/(p-2)}$ such that
$$\|u(t)\|_p \ge \theta_2, \quad \|\nabla u(t)\|_2 \ge \frac{\theta_2}{C_*}, \quad
\forall t \in [0, T),$$
with $\theta_2 / \theta_1 \ge \theta_0 :=
\left(\frac{p}{2} - p C_*^{2p/(p-2)} J(u_0)\right)^{1/(p-2)} > 1$.

## Main declarations

* `Papers.«arxiv-2405.11707».thetaOne`: the critical $L^p$ threshold $\theta_1 = C_*^{-2/(p-2)}$.
* `Papers.«arxiv-2405.11707».thetaZero`: the amplification ratio
  $\theta_0 = \left(\frac{p}{2} - p C_*^{2p/(p-2)} J(u_0)\right)^{1/(p-2)}$.
* `Papers.«arxiv-2405.11707».exists_thetaTwo_invariant_bounds`: existence of $\theta_2 > \theta_1$
  providing uniform lower bounds on $\|u(t)\|_p$ and $\|\nabla u(t)\|_2$ on $[0, T)$ together
  with $\theta_2 / \theta_1 \ge \theta_0 > 1$.

## Source correspondence

* `main.tex`: Lemma 2.2 (`\label{le2}`, `\label{9}`,
  `\label{theta0}`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_11707

open MeasureTheory Set TopologicalSpace Filter
open scoped Distributions ENNReal NNReal InnerProductSpace Topology

section Definitions

variable {n : ℕ}

/-- The critical $L^p$ threshold $\theta_1 := C_*^{-2/(p-2)}$ (`\label{le2}`). -/
def thetaOne (Ω : Opens (Space n)) (p : ℝ) : ℝ :=
  sobolevConst Ω p ^ (-(2 / (p - 2)))

/-- The potential-well ratio
$\theta_0 := \left(\frac{p}{2} - p C_*^{2p/(p-2)} J(u_0)\right)^{1/(p-2)}$ (`\label{theta0}`). -/
def thetaZero {Ω : Opens (Space n)} (p : ℝ) (u₀ : H10 Ω) : ℝ :=
  (p / 2 - p * sobolevConst Ω p ^ (2 * p / (p - 2)) * energyJ p u₀) ^ ((p - 2)⁻¹)

end Definitions

section AuxiliaryFunction

private def auxH (C p θ : ℝ) : ℝ :=
  (1 / (2 * C ^ 2)) * θ ^ 2 - (1 / p) * θ ^ p

private lemma auxH_continuous {C p : ℝ} (hp : 2 < p) : Continuous (auxH C p) := by
  have hp0 : 0 ≤ p := by linarith
  unfold auxH
  exact (continuous_const.mul (continuous_pow 2)).sub
    (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hp0))

private lemma auxH_thetaOne {C p : ℝ} (hC : 0 < C) (hp : 2 < p) :
    auxH C p (C ^ (-(2 / (p - 2)))) = (p - 2) / (2 * p) * C ^ (-(2 * p / (p - 2))) := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  dsimp [auxH]
  have hsq : (C ^ (-(2 / (p - 2)))) ^ 2 = C ^ (-(4 / (p - 2))) := by
    rw [show (C ^ (-(2 / (p - 2)))) ^ (2 : ℕ) = (C ^ (-(2 / (p - 2)))) ^ (2 : ℝ) from
      (Real.rpow_natCast _ 2).symm, ← Real.rpow_mul hC.le]
    ring_nf
  have hp_pow : (C ^ (-(2 / (p - 2)))) ^ p = C ^ (-(2 * p / (p - 2))) := by
    rw [← Real.rpow_mul hC.le]
    ring_nf
  have hcomb : (1 / (2 * C ^ 2)) * C ^ (-(4 / (p - 2))) = (1 / 2) * C ^ (-(2 * p / (p - 2))) := by
    have hC2 : (2 * C ^ 2)⁻¹ = (1 / 2 : ℝ) * C ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hC.le, Real.rpow_two]
      field_simp
    calc (1 / (2 * C ^ 2)) * C ^ (-(4 / (p - 2)))
        = (2 * C ^ 2)⁻¹ * C ^ (-(4 / (p - 2))) := by rw [one_div]
      _ = (1 / 2 : ℝ) * (C ^ (-2 : ℝ) * C ^ (-(4 / (p - 2)))) := by rw [hC2]; ring
      _ = (1 / 2 : ℝ) * C ^ (-2 + -(4 / (p - 2))) := by rw [← Real.rpow_add hC]
      _ = (1 / 2 : ℝ) * C ^ (-(2 * p / (p - 2))) := by
          congr 2
          field_simp
          ring
  rw [hsq, hp_pow, hcomb]
  field_simp

private lemma auxH_strictAntiOn {C p : ℝ} (hC : 0 < C) (hp : 2 < p) :
    StrictAntiOn (auxH C p) (Ici (C ^ (-(2 / (p - 2))))) := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  let θ₁ : ℝ := C ^ (-(2 / (p - 2)))
  have hθ₁_pos : 0 < θ₁ := Real.rpow_pos_of_pos hC _
  refine strictAntiOn_of_deriv_neg (convex_Ici θ₁) (auxH_continuous hp).continuousOn ?_
  intro x hx
  rw [interior_Ici] at hx
  have hx_pos : 0 < x := lt_trans hθ₁_pos hx
  have hderiv : HasDerivAt (auxH C p) ((1 / C ^ 2) * x - x ^ (p - 1)) x := by
    unfold auxH
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 / (2 * C ^ 2)) * t ^ 2)
        ((1 / (2 * C ^ 2)) * (2 * x)) x :=
      ((hasDerivAt_pow 2 x).const_mul (1 / (2 * C ^ 2))).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 / p) * t ^ p) ((1 / p) * (p * x ^ (p - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')).const_mul (1 / p)
    convert h1.sub h2 using 1
    field_simp
  rw [hderiv.deriv]
  have hpow : C ^ (-2 : ℝ) < x ^ (p - 2) := by
    have hθ₁_pow : θ₁ ^ (p - 2) = C ^ (-2 : ℝ) := by
      dsimp [θ₁]
      rw [← Real.rpow_mul hC.le]
      have : -(2 / (p - 2)) * (p - 2) = -2 := by field_simp
      rw [this]
    rw [← hθ₁_pow]
    exact Real.rpow_lt_rpow hθ₁_pos.le hx hp2
  have hC2 : C ^ (-2 : ℝ) = 1 / C ^ 2 := by
    rw [Real.rpow_neg hC.le, Real.rpow_two, one_div]
  rw [hC2] at hpow
  have hxp : x ^ (p - 1) = x * x ^ (p - 2) := by
    conv_lhs => rw [show p - 1 = 1 + (p - 2) by ring, Real.rpow_add hx_pos, Real.rpow_one]
  rw [hxp]
  nlinarith

end AuxiliaryFunction

section InvariantBounds

variable {n : ℕ} {Ω : Opens (Space n)}

/-- Potential-well invariant region lower bounds (Lemma 2.2, `\label{le2}`, `\label{9}`,
`\label{theta0}`): if $I(u_0) < 0$ and $0 \le J(u_0) < d$, there exists
$\theta_2 > \theta_1 := C_*^{-2/(p-2)}$ such that
$$\|u(t)\|_p \ge \theta_2, \quad \|\nabla u(t)\|_2 \ge \frac{\theta_2}{C_*}, \quad
\forall t \in [0, T),$$
and $\frac{\theta_2}{\theta_1} \ge \theta_0 > 1$. -/
theorem exists_thetaTwo_invariant_bounds
    (hn : 2 < n) (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    (hΩ_ne : (Ω : Set (Space n)).Nonempty)
    {s p T : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2)
    (hp_gt : 2 < p) (hp_lt : p < 2 * (n : ℝ) / ((n : ℝ) - 2))
    {u₀ : H10 Ω} {u u_t : ℝ → H10 Ω}
    (hu : IsWeakSolution s p T u₀ u u_t)
    (hI₀ : nehariI p u₀ < 0)
    (hJ₀_nonneg : 0 ≤ energyJ p u₀)
    (hJ₀_lt : energyJ p u₀ < mountainPassLevel Ω p) :
    ∃ θ₂ : ℝ, thetaOne Ω p < θ₂ ∧
      (∀ t ∈ Ico 0 T, θ₂ ≤ lpNorm p (u t) ∧ θ₂ / sobolevConst Ω p ≤ gradNorm (u t)) ∧
      thetaZero p u₀ ≤ θ₂ / thetaOne Ω p ∧ 1 < thetaZero p u₀ := by
  set C_star := sobolevConst Ω p
  have hC_pos : 0 < C_star := sobolevConst_pos hn hΩ_ne hΩ_bdd hp_gt hp_lt
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  set θ₁ := thetaOne Ω p
  have hθ₁_pos : 0 < θ₁ := Real.rpow_pos_of_pos hC_pos _
  have hd_eq : mountainPassLevel Ω p = ((p - 2) / (2 * p)) * C_star ^ (-(2 * p / (p - 2))) :=
    mountainPassLevel_eq hn hΩ_ne hΩ_bdd hp_gt hp_lt
  have hH_θ₁ : auxH C_star p θ₁ = mountainPassLevel Ω p :=
    (auxH_thetaOne hC_pos hp_gt).trans hd_eq.symm
  have hJ_ge_auxH : ∀ φ : H10 Ω, auxH C_star p (lpNorm p φ) ≤ energyJ p φ := by
    intro φ
    have h1 := lpNorm_le_sobolevConst_mul_gradNorm hn hΩ_bdd hp_gt hp_lt φ
    have h2 : lpNorm p φ ^ 2 ≤ C_star ^ 2 * gradNorm φ ^ 2 := by
      nlinarith [lpNorm_nonneg p φ, gradNorm_nonneg φ]
    have h3 : (1 / (2 * C_star ^ 2)) * lpNorm p φ ^ 2 ≤ (1 / 2) * gradNorm φ ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    dsimp [auxH, energyJ]
    linarith
  have hθ₁_lt_u₀ : θ₁ < lpNorm p u₀ := by
    have h1 : gradNorm u₀ ^ 2 < lpNorm p u₀ ^ p := by
      dsimp [nehariI] at hI₀; linarith
    have h2 : lpNorm p u₀ ^ 2 ≤ C_star ^ 2 * gradNorm u₀ ^ 2 := by
      have h := lpNorm_le_sobolevConst_mul_gradNorm hn hΩ_bdd hp_gt hp_lt u₀
      nlinarith [lpNorm_nonneg p u₀, gradNorm_nonneg u₀]
    have h3 : lpNorm p u₀ ^ 2 < C_star ^ 2 * lpNorm p u₀ ^ p := by
      nlinarith [sq_pos_of_pos hC_pos]
    have hu₀_pos : 0 < lpNorm p u₀ := by
      rcases eq_or_lt_of_le (lpNorm_nonneg p u₀) with h0 | hpos
      · rw [← h0, Real.zero_rpow hp0.ne'] at h1
        linarith [sq_nonneg (gradNorm u₀)]
      · exact hpos
    have hsplit : lpNorm p u₀ ^ p = lpNorm p u₀ ^ 2 * lpNorm p u₀ ^ (p - 2) := by
      calc lpNorm p u₀ ^ p = lpNorm p u₀ ^ (2 + (p - 2)) := by ring_nf
        _ = lpNorm p u₀ ^ (2 : ℝ) * lpNorm p u₀ ^ (p - 2) := Real.rpow_add hu₀_pos _ _
        _ = lpNorm p u₀ ^ 2 * lpNorm p u₀ ^ (p - 2) := by rw [Real.rpow_two]
    rw [hsplit] at h3
    have hC2_inv : C_star ^ (-2 : ℝ) < lpNorm p u₀ ^ (p - 2) := by
      rw [Real.rpow_neg hC_pos.le, Real.rpow_two]
      have hprod : 0 < C_star ^ 2 * lpNorm p u₀ ^ 2 := by positivity
      rw [inv_lt_iff_one_lt_mul₀ (sq_pos_of_pos hC_pos)]
      nlinarith [sq_pos_of_pos hu₀_pos]
    have hrpow := Real.rpow_lt_rpow (Real.rpow_nonneg hC_pos.le _) hC2_inv (inv_pos.2 hp2)
    have hlhs : (C_star ^ (-2 : ℝ)) ^ ((p - 2)⁻¹) = θ₁ := by
      dsimp [θ₁, thetaOne, C_star]
      rw [← Real.rpow_mul hC_pos.le]
      congr 1
      field_simp
    have hrhs : (lpNorm p u₀ ^ (p - 2)) ^ ((p - 2)⁻¹) = lpNorm p u₀ := by
      rw [← Real.rpow_mul hu₀_pos.le, mul_inv_cancel₀ hp2.ne', Real.rpow_one]
    rwa [hlhs, hrhs] at hrpow
  have hanti := auxH_strictAntiOn hC_pos hp_gt
  have hH_u₀_le : auxH C_star p (lpNorm p u₀) ≤ energyJ p u₀ := hJ_ge_auxH u₀
  have hIVT_mem : energyJ p u₀ ∈ Icc (auxH C_star p (lpNorm p u₀)) (auxH C_star p θ₁) :=
    ⟨hH_u₀_le, hH_θ₁.symm ▸ hJ₀_lt.le⟩
  obtain ⟨θ₂, hθ₂_mem, hθ₂_eq⟩ := intermediate_value_Icc' hθ₁_lt_u₀.le
    (auxH_continuous hp_gt).continuousOn hIVT_mem
  have hθ₁_lt_θ₂ : θ₁ < θ₂ := by
    refine lt_of_le_of_ne hθ₂_mem.1 ?_
    intro h_eq
    rw [← h_eq, hH_θ₁] at hθ₂_eq
    linarith
  have hθ₂_le_u₀ : θ₂ ≤ lpNorm p u₀ := hθ₂_mem.2
  have hbound_lp : ∀ t ∈ Ico 0 T, θ₂ ≤ lpNorm p (u t) := by
    intro t ht
    by_contra hlt
    push Not at hlt
    have ht_ne0 : t ≠ 0 := by
      intro h0
      subst h0
      rw [hu.2.1] at hlt
      linarith
    have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht_ne0)
    let f : ℝ → ℝ := fun τ ↦ lpNorm p (u τ)
    have hf_cont : ContinuousOn f (Icc 0 t) :=
      (continuous_lpNorm hn hΩ_bdd hp_gt hp_lt).comp_continuousOn
        (hu.continuousOn_Icc ⟨ht_pos, ht.2⟩)
    let y : ℝ := max θ₁ ((f t + θ₂) / 2)
    have hy_gt_ft : f t < y := lt_max_of_lt_right (by dsimp [f]; linarith)
    have hy_lt_θ₂ : y < θ₂ := max_lt hθ₁_lt_θ₂ (by dsimp [f]; linarith)
    have hy_le_f0 : y ≤ f 0 := by
      dsimp [f]
      rw [hu.2.1]
      linarith
    obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ :=
      intermediate_value_Icc' ht_pos.le hf_cont ⟨hy_gt_ft.le, hy_le_f0⟩
    have ht₁_ico : t₁ ∈ Ico 0 T := ⟨ht₁_mem.1, lt_of_le_of_lt ht₁_mem.2 ht.2⟩
    have hθ₁_le_y : θ₁ ≤ y := le_max_left _ _
    have hlt_anti : auxH C_star p θ₂ < auxH C_star p y :=
      hanti (by simpa [θ₁, thetaOne] using hθ₁_le_y)
        (by simpa [θ₁, thetaOne] using hθ₁_lt_θ₂.le) hy_lt_θ₂
    rw [← ht₁_eq] at hlt_anti
    have hcontra := hlt_anti.trans_le ((hJ_ge_auxH (u t₁)).trans
      (hu.energyJ_le_initial hn hΩ_bdd hs0 hs2 hp_gt hp_lt ht₁_ico))
    linarith
  have hbound_all : ∀ t ∈ Ico 0 T, θ₂ ≤ lpNorm p (u t) ∧ θ₂ / C_star ≤ gradNorm (u t) := by
    intro t ht
    refine ⟨hbound_lp t ht, ?_⟩
    rw [div_le_iff₀ hC_pos]
    calc θ₂ ≤ lpNorm p (u t) := hbound_lp t ht
      _ ≤ C_star * gradNorm (u t) := lpNorm_le_sobolevConst_mul_gradNorm hn hΩ_bdd hp_gt hp_lt (u t)
      _ = gradNorm (u t) * C_star := by ring
  let θ₃ : ℝ := θ₂ / θ₁
  have hθ₃_gt1 : 1 < θ₃ := (one_lt_div hθ₁_pos).2 hθ₁_lt_θ₂
  have hθ₂_prod : θ₂ = θ₁ * θ₃ := (mul_div_cancel₀ θ₂ hθ₁_pos.ne').symm
  have hC_pow_pos : 0 < C_star ^ (2 * p / (p - 2)) := Real.rpow_pos_of_pos hC_pos _
  have hC_pow_neg : C_star ^ (-(2 * p / (p - 2))) = (C_star ^ (2 * p / (p - 2)))⁻¹ :=
    Real.rpow_neg hC_pos.le _
  have hJ_formula : energyJ p u₀ =
      θ₃ ^ 2 * C_star ^ (-(2 * p / (p - 2))) * (1 / 2 - θ₃ ^ (p - 2) / p) := by
    rw [← hθ₂_eq, auxH, hθ₂_prod]
    have hθ₁_sq : θ₁ ^ 2 = C_star ^ (-(4 / (p - 2))) := by
      dsimp [θ₁, thetaOne, C_star]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hC_pos.le]
      congr 1; ring
    have hθ₁_p : θ₁ ^ p = C_star ^ (-(2 * p / (p - 2))) := by
      dsimp [θ₁, thetaOne, C_star]
      rw [← Real.rpow_mul hC_pos.le]
      congr 1; ring
    have hθ₃_p : θ₃ ^ p = θ₃ ^ 2 * θ₃ ^ (p - 2) := by
      have hθ₃_pos : 0 < θ₃ := by linarith
      calc θ₃ ^ p = θ₃ ^ (2 + (p - 2)) := by ring_nf
        _ = θ₃ ^ (2 : ℝ) * θ₃ ^ (p - 2) := Real.rpow_add hθ₃_pos _ _
        _ = θ₃ ^ 2 * θ₃ ^ (p - 2) := by rw [Real.rpow_two]
    have hC_rel : (1 / (2 * C_star ^ 2)) * C_star ^ (-(4 / (p - 2))) =
        (1 / 2) * C_star ^ (-(2 * p / (p - 2))) := by
      have hC2 : (2 * C_star ^ 2)⁻¹ = (1 / 2 : ℝ) * C_star ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hC_pos.le, Real.rpow_two]
        field_simp
      calc (1 / (2 * C_star ^ 2)) * C_star ^ (-(4 / (p - 2)))
          = (2 * C_star ^ 2)⁻¹ * C_star ^ (-(4 / (p - 2))) := by rw [one_div]
        _ = (1 / 2 : ℝ) * (C_star ^ (-2 : ℝ) * C_star ^ (-(4 / (p - 2)))) := by rw [hC2]; ring
        _ = (1 / 2 : ℝ) * C_star ^ (-2 + -(4 / (p - 2))) := by rw [← Real.rpow_add hC_pos]
        _ = (1 / 2 : ℝ) * C_star ^ (-(2 * p / (p - 2))) := by
            congr 2; field_simp; ring
    rw [mul_pow, Real.mul_rpow hθ₁_pos.le (by positivity : 0 ≤ θ₃), hθ₁_sq, hθ₁_p, hθ₃_p]
    calc (1 / (2 * C_star ^ 2)) * (C_star ^ (-(4 / (p - 2))) * θ₃ ^ 2) -
          (1 / p) * (C_star ^ (-(2 * p / (p - 2))) * (θ₃ ^ 2 * θ₃ ^ (p - 2)))
        = ((1 / (2 * C_star ^ 2)) * C_star ^ (-(4 / (p - 2)))) * θ₃ ^ 2 -
            (1 / p) * C_star ^ (-(2 * p / (p - 2))) * θ₃ ^ 2 * θ₃ ^ (p - 2) := by ring
      _ = (1 / 2) * C_star ^ (-(2 * p / (p - 2))) * θ₃ ^ 2 -
            (1 / p) * C_star ^ (-(2 * p / (p - 2))) * θ₃ ^ 2 * θ₃ ^ (p - 2) := by rw [hC_rel]
      _ = θ₃ ^ 2 * C_star ^ (-(2 * p / (p - 2))) * (1 / 2 - θ₃ ^ (p - 2) / p) := by ring
  have hscaled : C_star ^ (2 * p / (p - 2)) * energyJ p u₀ =
      θ₃ ^ 2 * (1 / 2 - θ₃ ^ (p - 2) / p) := by
    rw [hJ_formula, hC_pow_neg]
    calc C_star ^ (2 * p / (p - 2)) *
          (θ₃ ^ 2 * (C_star ^ (2 * p / (p - 2)))⁻¹ * (1 / 2 - θ₃ ^ (p - 2) / p))
        = (C_star ^ (2 * p / (p - 2)) * (C_star ^ (2 * p / (p - 2)))⁻¹) *
            (θ₃ ^ 2 * (1 / 2 - θ₃ ^ (p - 2) / p)) := by ring
      _ = θ₃ ^ 2 * (1 / 2 - θ₃ ^ (p - 2) / p) := by
          rw [mul_inv_cancel₀ hC_pow_pos.ne', one_mul]
  have hbracket_nonneg : 0 ≤ 1 / 2 - θ₃ ^ (p - 2) / p := by
    have hprod_nonneg : 0 ≤ θ₃ ^ 2 * (1 / 2 - θ₃ ^ (p - 2) / p) := by
      rw [← hscaled]
      exact mul_nonneg hC_pow_pos.le hJ₀_nonneg
    exact nonneg_of_mul_nonneg_right hprod_nonneg (sq_pos_of_pos (by linarith))
  have hbracket_le : 1 / 2 - θ₃ ^ (p - 2) / p ≤ C_star ^ (2 * p / (p - 2)) * energyJ p u₀ := by
    rw [hscaled]
    have hsq_ge1 : 1 ≤ θ₃ ^ 2 := by nlinarith
    nlinarith
  have hθ₃_pow_ge : p / 2 - p * C_star ^ (2 * p / (p - 2)) * energyJ p u₀ ≤ θ₃ ^ (p - 2) := by
    have hmul := mul_le_mul_of_nonneg_left hbracket_le hp0.le
    have h1 : p * (1 / 2 - θ₃ ^ (p - 2) / p) = p / 2 - θ₃ ^ (p - 2) := by
      field_simp [hp0.ne']
    rw [h1] at hmul
    linarith
  have hbase_gt1 : 1 < p / 2 - p * C_star ^ (2 * p / (p - 2)) * energyJ p u₀ := by
    have hlt_d := hJ₀_lt
    rw [hd_eq, hC_pow_neg] at hlt_d
    have hmul := mul_lt_mul_of_pos_left hlt_d (mul_pos hp0 hC_pow_pos)
    have hrhs_eq : p * C_star ^ (2 * p / (p - 2)) *
        (((p - 2) / (2 * p)) * (C_star ^ (2 * p / (p - 2)))⁻¹) = (p - 2) / 2 := by
      calc p * C_star ^ (2 * p / (p - 2)) *
            (((p - 2) / (2 * p)) * (C_star ^ (2 * p / (p - 2)))⁻¹)
          = (C_star ^ (2 * p / (p - 2)) * (C_star ^ (2 * p / (p - 2)))⁻¹) *
              (p * ((p - 2) / (2 * p))) := by ring
        _ = (p - 2) / 2 := by
            rw [mul_inv_cancel₀ hC_pow_pos.ne', one_mul]
            field_simp [hp0.ne']
    rw [hrhs_eq] at hmul
    linarith
  have hθ₀_gt1 : 1 < thetaZero p u₀ := by
    dsimp [thetaZero, C_star]
    exact Real.one_lt_rpow hbase_gt1 (inv_pos.2 hp2)
  have hθ₀_le_θ₃ : thetaZero p u₀ ≤ θ₃ := by
    have hr := Real.rpow_le_rpow (by linarith) hθ₃_pow_ge (inv_pos.2 hp2).le
    have hrhs : (θ₃ ^ (p - 2)) ^ ((p - 2)⁻¹) = θ₃ := by
      rw [← Real.rpow_mul (by linarith), mul_inv_cancel₀ hp2.ne', Real.rpow_one]
    rwa [hrhs] at hr
  exact ⟨θ₂, hθ₁_lt_θ₂, hbound_all, hθ₀_le_θ₃, hθ₀_gt1⟩

end InvariantBounds

end Papers.arxiv_2405_11707
