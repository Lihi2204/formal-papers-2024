module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuejian Li, John R. Singler, Xiaoming He,
   "Incremental data compression for PDE-constrained optimization with a data assimilation
   application", arXiv:2404.09323, https://arxiv.org/abs/2404.09323. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09323.NavierStokesSchemes

/-!
# Gradient Error Analysis for the Navier–Stokes Data Assimilation Problem

Formalization of the adjoint error identity, spacetime Grönwall stability (`\label{NSe8}`), and
Theorem `thm2` (`\label{thm2}`, `\label{NavierGraidentBound}`) from Section 4.2.2 (`\label{NGD}`)
of Xuejian Li, John R. Singler, and Xiaoming He, "Incremental data compression for PDE-constrained
optimization with a data assimilation application" (`arXiv:2404.09323`), built on
`Papers.arxiv_2404_09323.NavierStokesSchemes`.

## Main declarations

* `Papers.arxiv_2404_09323.NavierStokesPDE.nsMaxGradPowFour`, `nsHalfAlpha`, `nsMaxTimeStep`,
  `nsMaxTimeStep_pos`, `nsGrowthConst`, `nsGrowthConst_pos`, `nsMaxAdjointGradSq`,
  `nsGradErrorConst`, `nsGradErrorConst_pos`: explicit time-step threshold and stability constants.
* `Papers.arxiv_2404_09323.NavierStokesPDE.ns_adjoint_error_identity`,
  `ns_adjoint_step_energy_ineq`, `ns_adjoint_error_spacetime_bound`,
  `ns_pde_gradient_error_bound_explicit`, `ns_pde_gradient_error_bound`: discrete adjoint error
  identity, energy estimate, spacetime stability bound (`\label{NSe8}`), and Theorem `thm2`.

## Source correspondence

Section 4.2.2 (`\label{NGD}`) of `sn-article.tex`:
* `\label{NSe}`, `\label{NSt}`, `\label{NSe3}`: `ns_adjoint_error_identity`.
* `\label{NSe4}`, `\label{NSe5}`, `\label{NSe6}`: `ns_adjoint_step_energy_ineq`.
* `\label{NSe7}`, `\label{NSe8}`: `ns_adjoint_error_spacetime_bound` (absorbs the factor `2` in
  `\label{NSe7}` into `nsGradErrorConst`).
* `\label{thm2}`, `\label{NavierGraidentBound}`: `ns_pde_gradient_error_bound_explicit`,
  `ns_pde_gradient_error_bound`. Display `\label{NSApp}` prints `u_h^{*j}` for `u_{h,r}^{*j}` and
  `u_h^{*n} = 0` for `u_{h,r}^{*n} = 0`. See `NavierStokesWitness` for the concrete 2D witness.

## Formalization notes

* Uses `TauCeti.PDE.temamTrilinearForm` (the standard Temam skew-symmetric convective trilinear
  form, matching the un-skew-symmetrized form on weakly divergence-free fields) so that the
  skew-symmetry step `b(·, e_h^j, e_h^j) = 0` leading to eq. (44) holds unconditionally on
  `V_h^{div} ⊂ H¹₀(Ω)`.
-/

@[expose] public section

noncomputable section

open Bornology MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2404_09323.NavierStokesPDE

open TauCeti TauCeti.PDE

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Private inner-product, Young, Grönwall, and weak-form helpers -/
section Helpers
private lemma inner_sub_self_eq_half {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b : H) : ⟪a - b, a⟫_ℝ = (‖a‖ ^ 2 - ‖b‖ ^ 2) / 2 + ‖a - b‖ ^ 2 / 2 := by
  have hsq : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * ⟪a, b⟫_ℝ + ‖b‖ ^ 2 := norm_sub_sq_real a b
  have hcomm : ⟪b, a⟫_ℝ = ⟪a, b⟫_ℝ := real_inner_comm _ _
  rw [inner_sub_left, real_inner_self_eq_norm_sq]; linarith

private lemma inner_le_half_sum_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) : ⟪x, y⟫_ℝ ≤ (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
  have hsq := norm_sub_sq_real x y; have hnn : 0 ≤ ‖x - y‖ ^ 2 := sq_nonneg _; linarith

private lemma two_mul_quad_young {α a b : ℝ} (hα : 0 < α) :
    a * b ≤ α * a ^ 2 + (1 / (4 * α)) * b ^ 2 := by
  have hsq : 0 ≤ (Real.sqrt α * a - (1 / (2 * Real.sqrt α)) * b) ^ 2 := sq_nonneg _
  have hrw : (Real.sqrt α * a - (1 / (2 * Real.sqrt α)) * b) ^ 2 =
      α * a ^ 2 - a * b + (1 / (4 * α)) * b ^ 2 := by
    ring_nf; rw [Real.sq_sqrt hα.le, inv_pow, Real.sq_sqrt hα.le]; field_simp [hα.ne']
  linarith

private lemma fin_sum_sub_succ {n : ℕ} (a : Fin (n + 1) → ℝ) :
    ∑ j : Fin n, (a j.castSucc - a j.succ) = a 0 - a (Fin.last n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hih := ih (fun k ↦ a k.castSucc)
    simp only [Fin.castSucc_zero, ← Fin.succ_castSucc] at hih
    rw [hih, Fin.succ_last]; ring

private lemma backward_discrete_gronwall {n : ℕ} (a : Fin (n + 1) → ℝ) (d r : Fin n → ℝ)
    {αMax τ : ℝ} (hτ : 0 ≤ τ) (hα : 0 ≤ αMax) (hsmall : τ * αMax < 1)
    (ha_n : a (Fin.last n) = 0) (hd_nn : ∀ j, 0 ≤ d j) (hr_nn : ∀ j, 0 ≤ r j)
    (hstep : ∀ j : Fin n, a j.castSucc - a j.succ + d j ≤ τ * αMax * a j.castSucc + r j) :
    let C₃ : ℝ := αMax / (1 - τ * αMax)
    a 0 + ∑ j : Fin n, d j ≤ Real.exp (C₃ * ((n : ℝ) * τ)) * ∑ j : Fin n, r j := by
  intro C₃; let q : ℝ := (1 - τ * αMax)⁻¹
  have hden : 0 < 1 - τ * αMax := sub_pos.mpr hsmall
  have hq_pos : 0 < q := inv_pos.mpr hden
  have hq_ge1 : 1 ≤ q := (one_le_inv₀ hden).mpr (by nlinarith)
  let w : Fin (n + 1) → ℝ := fun k ↦ q ^ (k : ℕ) * a k
  have hweighted (j : Fin n) : w j.castSucc - w j.succ + d j ≤ q ^ n * r j := by
    have hs := hstep j
    have hS : (1 - τ * αMax) * (a j.castSucc + d j) ≤ a j.succ + r j := by
      nlinarith [mul_nonneg hτ hα, hd_nn j]
    have hm : a j.castSucc + d j ≤ q * (a j.succ + r j) := by
      have hm0 := mul_le_mul_of_nonneg_left hS hq_pos.le
      rwa [← mul_assoc, inv_mul_cancel₀ hden.ne', one_mul] at hm0
    have hmul_pow := mul_le_mul_of_nonneg_left
      (hm.trans_eq (mul_add q _ _)) (pow_nonneg hq_pos.le (j : ℕ))
    have hd_le : d j ≤ q ^ (j : ℕ) * d j := le_mul_of_one_le_left (hd_nn j) (one_le_pow₀ hq_ge1)
    have hr_le : q ^ (j : ℕ) * (q * r j) ≤ q ^ n * r j := by
      rw [← mul_assoc, ← pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq_ge1 j.2) (hr_nn j)
    have hw_c : w j.castSucc = q ^ (j : ℕ) * a j.castSucc := rfl
    have hw_s : w j.succ = q ^ (j : ℕ) * (q * a j.succ) := by
      dsimp only [w]; rw [Fin.val_succ, pow_succ]; ring
    linarith [le_mul_of_one_le_left (hd_nn j) hq_ge1]
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hweighted j
  rw [Finset.sum_add_distrib, fin_sum_sub_succ w, ← Finset.mul_sum] at hsum
  simp only [w, Fin.val_zero, pow_zero, one_mul, ha_n, mul_zero, sub_zero] at hsum
  have hq_exp : q ≤ Real.exp (C₃ * τ) := by
    rw [show q = C₃ * τ + 1 by dsimp only [q, C₃]; field_simp [hden.ne']; ring]
    exact Real.add_one_le_exp (C₃ * τ)
  have hqn_exp : q ^ n ≤ Real.exp (C₃ * ((n : ℝ) * τ)) :=
    (pow_le_pow_left₀ hq_pos.le hq_exp n).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; ring)
  exact hsum.trans (mul_le_mul_of_nonneg_right hqn_exp (Finset.sum_nonneg fun j _ ↦ hr_nn j))

private lemma adj_error_combine {L A B rA rB R : ℝ}
    (hL : L = A - B) (h1 : A = rA) (h2 : B = rB) (hR : rA - rB = R) : L = R := by linarith

private lemma step_energy_pre {τ a b1 t1 b2 t2 rhs d0 d1 d2 d3 lhs0 : ℝ}
    (hτ : 0 ≤ τ) (hid : a + b1 + t1 + b2 + t2 = rhs)
    (hlhs : lhs0 ≤ τ * a + τ * b1) (hrhs : τ * rhs ≤ d0)
    (ht1 : |t1| ≤ d1) (hb2 : |b2| ≤ d2) (ht2 : |t2| ≤ d3) :
    lhs0 ≤ d0 + τ * d1 + τ * d3 + τ * d2 := by
  have hτid : τ * a + τ * b1 + τ * t1 + τ * b2 + τ * t2 = τ * rhs := by
    calc τ * a + τ * b1 + τ * t1 + τ * b2 + τ * t2
        = τ * (a + b1 + t1 + b2 + t2) := by ring
      _ = τ * rhs := congrArg (τ * ·) hid
  have h1 := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans ht1) hτ
  have h2 := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hb2) hτ
  have h3 := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans ht2) hτ
  linarith

private lemma step_energy_arith {e0 e1 ediff eg e0_v diffNorm C₁ g1 g2 C₂ gA τ ν M_adj c4 αj : ℝ}
    (hτ : 0 < τ)
    (hid : (e0 ^ 2 - e1 ^ 2) / 2 + ediff ^ 2 / 2 + τ * (ν * (1 / 2 : ℝ) * eg ^ 2) ≤
      ((τ / 2) * e0_v ^ 2 + (τ / 2) * e0 ^ 2) +
        τ * ((ν * (1 / 2 : ℝ) / 6) * eg ^ 2 + (3 * C₁ ^ 2 / ν) * g1 ^ 2 * diffNorm ^ 2) +
        τ * ((ν * (1 / 2 : ℝ) / 6) * eg ^ 2 + (3 * C₁ ^ 2 / ν) * g2 ^ 2 * diffNorm ^ 2) +
        τ * ((ν * (1 / 2 : ℝ) / 6) * eg ^ 2 + (9 / ν) ^ 3 * (C₂ ^ 4 / 4) * gA ^ 4 * e0 ^ 2))
    (hdiff : M_adj * diffNorm ^ 2 + (1 / 2 : ℝ) * e0_v ^ 2 ≤
      max M_adj (1 / 2 : ℝ) * (diffNorm ^ 2 + e0_v ^ 2))
    (hM : M_adj = (3 * C₁ ^ 2 / ν) * (g1 ^ 2 + g2 ^ 2))
    (hc4 : c4 = 2 * max M_adj (1 / 2 : ℝ))
    (hαj : αj = 2 * ((9 / ν) ^ 3 * (C₂ ^ 4 / 4) * gA ^ 4 + 1 / 2)) :
    e0 ^ 2 - e1 ^ 2 + (ediff ^ 2 + ν * (1 / 2 : ℝ) * τ * eg ^ 2) ≤
      c4 * τ * (diffNorm ^ 2 + e0_v ^ 2) + αj * τ * e0 ^ 2 := by
  have h1 : ((τ / 2) * e0_v ^ 2 + (τ / 2) * e0 ^ 2) +
      τ * ((ν * (1 / 2 : ℝ) / 6) * eg ^ 2 + (3 * C₁ ^ 2 / ν) * g1 ^ 2 * diffNorm ^ 2) +
      τ * ((ν * (1 / 2 : ℝ) / 6) * eg ^ 2 + (3 * C₁ ^ 2 / ν) * g2 ^ 2 * diffNorm ^ 2) +
      τ * ((ν * (1 / 2 : ℝ) / 6) * eg ^ 2 + (9 / ν) ^ 3 * (C₂ ^ 4 / 4) * gA ^ 4 * e0 ^ 2) =
      τ * (ν * (1 / 2 : ℝ) / 2) * eg ^ 2 + τ * (M_adj * diffNorm ^ 2 + (1 / 2 : ℝ) * e0_v ^ 2) +
        τ * ((9 / ν) ^ 3 * (C₂ ^ 4 / 4) * gA ^ 4 + 1 / 2) * e0 ^ 2 := by rw [hM]; ring
  have hdiff_τ := mul_le_mul_of_nonneg_left hdiff hτ.le
  rw [hc4, hαj]; linarith

private lemma diff_diff_eq {E : Type*} [AddCommGroup E] (a b c d : E) :
    (a - b) - (c - d) = (a - c) - (b - d) := by abel

private lemma sub_cancel_left_diff {E : Type*} [AddCommGroup E] (h a b : E) :
    (h - a) - (h - b) = b - a := by abel

private lemma adj_id_arith {t tS tR vS vR vE ha1 ha2 bS hb1 hb2 hc1 hc2 hd1 hd2 : ℝ}
    (ht : tS - tR = t) (hv : vS - vR = vE) (ha : ha1 = ha2 - bS)
    (hb : hb1 = bS - hb2) (hc : hc1 - hc2 = 0) (hd : hd1 = hc2 - hd2) :
    t + vE + ha1 + hb1 + hd1 = (tS + vS + ha2 + hc1) - (tR + vR + hb2 + hd2) := by linarith

private lemma inner_le_half_sum_sq_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {τ n1 : ℝ} (hτ : 0 ≤ τ) (x y : H) (hn : ‖x‖ = n1) :
    τ * ⟪x, y⟫_ℝ ≤ (τ / 2) * n1 ^ 2 + (τ / 2) * ‖y‖ ^ 2 := by
  have h := mul_le_mul_of_nonneg_left (inner_le_half_sum_sq x y) hτ
  rw [hn] at h; linarith

private def valOf {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : SobolevH10Vec Ω) :
    VelocityL2 Ω := sobolevH10VecValueL u

private lemma valOf_sub {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u v : SobolevH10Vec Ω) : valOf (u - v) = valOf u - valOf v :=
  map_sub (sobolevH10VecValueL (Ω := Ω)) u v

private lemma valOf_neg {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : SobolevH10Vec Ω) : valOf (-u) = -valOf u :=
  map_neg (sobolevH10VecValueL (Ω := Ω)) u

private def gradOf {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : SobolevH10Vec Ω) :=
  sobolevH10VecGradL u

private lemma visc_sub1 {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ν : ℝ) (x y z : SobolevH10Vec Ω) :
    nsViscousForm Ω ν (x - y) z = nsViscousForm Ω ν x z - nsViscousForm Ω ν y z := by
  simp only [map_sub, LinearMap.sub_apply]

private lemma tri_sub_props {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3) :
    (∀ x a b z : SobolevH10Vec Ω, temamTrilinearForm hb hd1 hd3 x (a - b) z =
      temamTrilinearForm hb hd1 hd3 x a z - temamTrilinearForm hb hd1 hd3 x b z) ∧
    (∀ x w a b : SobolevH10Vec Ω, temamTrilinearForm hb hd1 hd3 x w (a - b) =
      temamTrilinearForm hb hd1 hd3 x w a - temamTrilinearForm hb hd1 hd3 x w b) ∧
    (∀ a b y z : SobolevH10Vec Ω, temamTrilinearForm hb hd1 hd3 (a - b) y z =
      temamTrilinearForm hb hd1 hd3 a y z - temamTrilinearForm hb hd1 hd3 b y z) := by
  refine ⟨fun x a b z ↦ ?_, fun x w a b ↦ ?_, fun a b y z ↦ ?_⟩ <;>
    simp only [map_sub, LinearMap.sub_apply]

private lemma last_diff_zero {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {n : ℕ} {V_h : Submodule ℝ (SobolevH10Vec Ω)}
    {uStar uStarR : Fin (n + 1) → V_h}
    (h1 : uStar (Fin.last n) = 0) (h2 : uStarR (Fin.last n) = 0) :
    (uStar (Fin.last n) : SobolevH10Vec Ω) - (uStarR (Fin.last n) : SobolevH10Vec Ω) = 0 :=
  (congrArg (· - (uStarR (Fin.last n) : SobolevH10Vec Ω))
    (congrArg Subtype.val (h1.trans h2.symm))).trans (sub_self _)

private lemma abs_adjoint_error_identity {E L : Type*}
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    (val : E → L) (visc : E → E → ℝ) (tri : E → E → E → ℝ)
    (τ : ℝ) (uS0 uR0 ej dS dR de uE uA du_sub du_rev : E) (hVal : L)
    (hval_time : val dS - val dR = val de)
    (hval_rhs : val uA - val uE = val du_rev)
    (hvisc : visc uS0 ej - visc uR0 ej = visc ej ej)
    (ha : tri ej du_sub uS0 = tri ej uE uS0 - tri ej uA uS0)
    (hb1 : tri ej uA ej = tri ej uA uS0 - tri ej uA uR0)
    (hc : tri uE ej uS0 - tri uE ej uR0 = 0)
    (hd : tri du_sub ej uR0 = tri uE ej uR0 - tri uA ej uR0)
    (hS : (1 / τ) * ⟪val dS, val ej⟫_ℝ + visc uS0 ej + tri ej uE uS0 + tri uE ej uS0 =
      ⟪hVal - val uE, val ej⟫_ℝ)
    (hR : (1 / τ) * ⟪val dR, val ej⟫_ℝ + visc uR0 ej + tri ej uA uR0 + tri uA ej uR0 =
      ⟪hVal - val uA, val ej⟫_ℝ) :
    (1 / τ) * ⟪val de, val ej⟫_ℝ + visc ej ej +
      tri ej du_sub uS0 + tri ej uA ej + tri du_sub ej uR0 = ⟪val du_rev, val ej⟫_ℝ := by
  have htime : (1 / τ) * ⟪val dS, val ej⟫_ℝ - (1 / τ) * ⟪val dR, val ej⟫_ℝ =
      (1 / τ) * ⟪val de, val ej⟫_ℝ := by
    rw [← mul_sub, ← inner_sub_left, hval_time]
  have hdiff_eq := adj_id_arith htime hvisc ha hb1 hc hd
  have hrhs : ⟪hVal - val uE, val ej⟫_ℝ - ⟪hVal - val uA, val ej⟫_ℝ = ⟪val du_rev, val ej⟫_ℝ := by
    rw [← inner_sub_left, sub_cancel_left_diff, hval_rhs]
  exact adj_error_combine hdiff_eq hS hR hrhs

private lemma abs_adjoint_step_energy_ineq {E L G : Type*}
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [NormedAddCommGroup G]
    (val : E → L) (grad : E → G) (visc : E → E → ℝ) (tri : E → E → E → ℝ)
    {ν τ : ℝ} (hν : 0 < ν) (hτ : 0 < τ) (C₁ C₂ du_norm_sq : ℝ)
    (ej ej1 ej_diff du uAE uS0 uR0 uA : E)
    (hval_diff : val ej_diff = val ej - val ej1)
    (hval_ae_norm : ‖val uAE‖ = ‖val du‖)
    (hkorn : ν * (1 / 2 : ℝ) * ‖grad ej‖ ^ 2 ≤ visc ej ej)
    (hb1_raw : |tri ej du uS0| ≤ C₁ * ‖grad ej‖ * ‖grad du‖ * ‖grad uS0‖)
    (hb2_raw : |tri du ej uR0| ≤ C₁ * ‖grad du‖ * ‖grad ej‖ * ‖grad uR0‖)
    (hb3 : |tri ej uA ej| ≤ (ν * (1 / 2 : ℝ) / 6) * ‖grad ej‖ ^ 2 +
      (9 / ν) ^ 3 * (C₂ ^ 4 / 4) * ‖grad uA‖ ^ 4 * ‖val ej‖ ^ 2)
    (hdu_sq : du_norm_sq = ‖grad du‖ ^ 2 + ‖val du‖ ^ 2)
    (hid : (1 / τ) * ⟪val ej_diff, val ej⟫_ℝ + visc ej ej +
      tri ej du uS0 + tri ej uA ej + tri du ej uR0 = ⟪val uAE, val ej⟫_ℝ) :
    let c4j := 2 * max ((3 * C₁ ^ 2 / ν) * (‖grad uS0‖ ^ 2 + ‖grad uR0‖ ^ 2)) (1 / 2)
    let αj := 2 * ((9 / ν) ^ 3 * (C₂ ^ 4 / 4) * ‖grad uA‖ ^ 4 + 1 / 2)
    ‖val ej‖ ^ 2 - ‖val ej1‖ ^ 2 + (‖val ej_diff‖ ^ 2 + ν * (1 / 2 : ℝ) * τ * ‖grad ej‖ ^ 2) ≤
      c4j * τ * du_norm_sq + αj * τ * ‖val ej‖ ^ 2 := by
  intro c4j αj
  have htime : τ * ((1 / τ) * ⟪val ej_diff, val ej⟫_ℝ) =
      (‖val ej‖ ^ 2 - ‖val ej1‖ ^ 2) / 2 + ‖val ej_diff‖ ^ 2 / 2 := by
    rw [← mul_assoc, mul_one_div_cancel hτ.ne', one_mul, hval_diff]
    exact inner_sub_self_eq_half (val ej) (val ej1)
  have hkorn_τ := mul_le_mul_of_nonneg_left hkorn hτ.le
  have hrhs_cs := inner_le_half_sum_sq_eq hτ.le (val uAE) (val ej) hval_ae_norm
  have htri_young (g : ℝ) : C₁ * ‖grad ej‖ * ‖grad du‖ * g ≤
      (ν * (1 / 2 : ℝ) / 6) * ‖grad ej‖ ^ 2 + (3 * C₁ ^ 2 / ν) * g ^ 2 * ‖grad du‖ ^ 2 := by
    have hy := two_mul_quad_young (a := ‖grad ej‖) (b := C₁ * ‖grad du‖ * g)
      (show 0 < ν * (1 / 2 : ℝ) / 6 by positivity)
    refine (le_of_eq (by ring)).trans (hy.trans_eq ?_); field_simp [hν.ne']; ring
  have hb1 := hb1_raw.trans (htri_young ‖grad uS0‖)
  have hb2 := hb2_raw.trans ((le_of_eq (by ring)).trans (htri_young ‖grad uR0‖))
  have hNSe4 := step_energy_pre hτ.le hid (add_le_add htime.symm.le hkorn_τ) hrhs_cs hb1 hb3 hb2
  let M_adj : ℝ := (3 * C₁ ^ 2 / ν) * (‖grad uS0‖ ^ 2 + ‖grad uR0‖ ^ 2)
  have hdiff_bound : M_adj * ‖grad du‖ ^ 2 + (1 / 2 : ℝ) * ‖val du‖ ^ 2 ≤
      max M_adj (1 / 2 : ℝ) * (‖grad du‖ ^ 2 + ‖val du‖ ^ 2) :=
    (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))).trans_eq (by ring)
  exact (step_energy_arith hτ hNSe4 hdiff_bound rfl rfl rfl).trans_eq
    (congrArg (fun t ↦ c4j * τ * t + αj * τ * ‖val ej‖ ^ 2) hdu_sq.symm)

end Helpers

/-! ### Adjoint Error Equation, Spacetime Bound (`\label{NSe8}`), and Theorem `thm2` -/

section GradientErrorAnalysis
variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}


/-- Discrete adjoint error identity (`\label{NSe}`, `\label{NSt}`, `\label{NSe3}`): subtracting
the compressed adjoint equation from the exact adjoint equation and testing against `e^j`. -/
theorem ns_adjoint_error_identity
    {hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))} {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {V_h : Submodule ℝ (SobolevH10Vec Ω)} {Q_h : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    {ν τ : ℝ} {n : ℕ} {uExact uApprox : Fin n → SobolevH10Vec Ω}
    {uHat : Fin n → VelocityL2 Ω} {uStar uStarR : Fin (n + 1) → V_h}
    (hStar : IsNSAdjointDivFreeTrajectory hb hd1 hd3 V_h Q_h ν τ uExact uHat uStar)
    (hStarR : IsNSAdjointDivFreeTrajectory hb hd1 hd3 V_h Q_h ν τ uApprox uHat uStarR) :
    let e : Fin (n + 1) → SobolevH10Vec Ω :=
      fun j ↦ (uStar j : SobolevH10Vec Ω) - (uStarR j : SobolevH10Vec Ω)
    e (Fin.last n) = 0 ∧ (∀ j : Fin n, e j.castSucc ∈ divFreeFESubspace V_h Q_h) ∧
      ∀ j : Fin n,
        (1 / τ) * ⟪sobolevH10VecValueL (e j.castSucc - e j.succ),
            sobolevH10VecValueL (e j.castSucc)⟫_ℝ +
          nsViscousForm Ω ν (e j.castSucc) (e j.castSucc) +
          temamTrilinearForm hb hd1 hd3 (e j.castSucc) (uExact j - uApprox j)
            (uStar j.castSucc : SobolevH10Vec Ω) +
          temamTrilinearForm hb hd1 hd3 (e j.castSucc) (uApprox j) (e j.castSucc) +
          temamTrilinearForm hb hd1 hd3 (uExact j - uApprox j) (e j.castSucc)
            (uStarR j.castSucc : SobolevH10Vec Ω) =
          ⟪sobolevH10VecValueL (uApprox j - uExact j),
            sobolevH10VecValueL (e j.castSucc)⟫_ℝ := by
  intro e
  have he_div (j : Fin n) : e j.castSucc ∈ divFreeFESubspace V_h Q_h :=
    (divFreeFESubspace V_h Q_h).sub_mem (hStar.2.1 j) (hStarR.2.1 j)
  refine ⟨last_diff_zero hStar.1 hStarR.1, he_div, fun j ↦ ?_⟩
  have htri := tri_sub_props hb hd1 hd3
  let uS0 : SobolevH10Vec Ω := uStar j.castSucc; let uS1 : SobolevH10Vec Ω := uStar j.succ
  let uR0 : SobolevH10Vec Ω := uStarR j.castSucc; let uR1 : SobolevH10Vec Ω := uStarR j.succ
  let ej : SobolevH10Vec Ω := e j.castSucc; let ej1 : SobolevH10Vec Ω := e j.succ
  exact abs_adjoint_error_identity (valOf (Ω := Ω)) (fun x y ↦ nsViscousForm Ω ν x y)
    (fun x y z ↦ temamTrilinearForm hb hd1 hd3 x y z) τ uS0 uR0 ej
    (uS0 - uS1) (uR0 - uR1) (ej - ej1) (uExact j) (uApprox j) (uExact j - uApprox j)
    (uApprox j - uExact j) (uHat j)
    ((valOf_sub _ _).symm.trans (congrArg valOf (diff_diff_eq uS0 uS1 uR0 uR1)))
    (valOf_sub _ _).symm (visc_sub1 ν uS0 uR0 ej).symm
    (htri.1 ej (uExact j) (uApprox j) uS0) (htri.2.1 ej (uApprox j) uS0 uR0)
    ((htri.2.1 (uExact j) ej uS0 uR0).symm.trans (temamTrilinearForm_self_eq_zero hb hd1 hd3 _ _))
    (htri.2.2 (uExact j) (uApprox j) ej uR0)
    (hStar.2.2 j ej (he_div j)) (hStarR.2.2 j ej (he_div j))


/-- Single-step energy inequality (`\label{NSe4}`, `\label{NSe5}`, `\label{NSe6}`) for the
adjoint error trajectory `e^j = u_h^{*j} - u_{h,r}^{*j}`. -/
theorem ns_adjoint_step_energy_ineq
    {hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))} {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {V_h : Submodule ℝ (SobolevH10Vec Ω)} {Q_h : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    {ν τ : ℝ} (hν : 0 < ν) (hτ : 0 < τ) {n : ℕ} {uExact uApprox : Fin n → SobolevH10Vec Ω}
    {uHat : Fin n → VelocityL2 Ω} {uStar uStarR : Fin (n + 1) → V_h}
    (hStar : IsNSAdjointDivFreeTrajectory hb hd1 hd3 V_h Q_h ν τ uExact uHat uStar)
    (hStarR : IsNSAdjointDivFreeTrajectory hb hd1 hd3 V_h Q_h ν τ uApprox uHat uStarR)
    (j : Fin n) :
    let e : Fin (n + 1) → SobolevH10Vec Ω :=
      fun k ↦ (uStar k : SobolevH10Vec Ω) - (uStarR k : SobolevH10Vec Ω)
    let C₁ := nsTrilinearConst₁ hb hd1 hd3
    let C₂ := nsTrilinearConst₂ hb hd1 hd3
    let c4j := 2 * max ((3 * C₁ ^ 2 / ν) *
      (‖sobolevH10VecGradL (uStar j.castSucc : SobolevH10Vec Ω)‖ ^ 2 +
        ‖sobolevH10VecGradL (uStarR j.castSucc : SobolevH10Vec Ω)‖ ^ 2)) (1 / 2)
    let αj := 2 * ((9 / ν) ^ 3 * (C₂ ^ 4 / 4) * ‖sobolevH10VecGradL (uApprox j)‖ ^ 4 + 1 / 2)
    ‖sobolevH10VecValueL (e j.castSucc)‖ ^ 2 - ‖sobolevH10VecValueL (e j.succ)‖ ^ 2 +
      (‖sobolevH10VecValueL (e j.castSucc - e j.succ)‖ ^ 2 +
        ν * (1 / 2 : ℝ) * τ * ‖sobolevH10VecGradL (e j.castSucc)‖ ^ 2) ≤
      c4j * τ * ‖uExact j - uApprox j‖ ^ 2 + αj * τ * ‖sobolevH10VecValueL (e j.castSucc)‖ ^ 2 := by
  intro e C₁ C₂ c4j αj
  let du : SobolevH10Vec Ω := uExact j - uApprox j
  let ej : SobolevH10Vec Ω := e j.castSucc; let ej1 : SobolevH10Vec Ω := e j.succ
  let uS0 : SobolevH10Vec Ω := uStar j.castSucc; let uR0 : SobolevH10Vec Ω := uStarR j.castSucc
  have hneg : valOf (uApprox j - uExact j) = -valOf du :=
    (congrArg valOf (neg_sub (uExact j) (uApprox j)).symm).trans (valOf_neg du)
  exact abs_adjoint_step_energy_ineq (valOf (Ω := Ω)) (gradOf (Ω := Ω))
    (fun x y ↦ nsViscousForm Ω ν x y) (fun x y z ↦ temamTrilinearForm hb hd1 hd3 x y z)
    hν hτ C₁ C₂ (‖du‖ ^ 2) ej ej1 (ej - ej1) du (uApprox j - uExact j) uS0 uR0 (uApprox j)
    (valOf_sub ej ej1) ((congrArg norm hneg).trans (norm_neg _))
    (nsViscousForm_korn_lower_bound hν.le ej)
    (abs_temamTrilinearForm_le_grad hb hd1 hd3 ej du uS0)
    (abs_temamTrilinearForm_le_grad hb hd1 hd3 du ej uR0)
    (ns_trilinear_young_self_bound hb hd1 hd3 hν ej (uApprox j))
    ((norm_sobolevH10Vec_sq_eq du).trans (add_comm _ _))
    ((ns_adjoint_error_identity hStar hStarR).2.2 j)


/-- Maximum fourth power of the velocity gradient norm over the compressed trajectory. -/
def nsMaxGradPowFour {n : ℕ} (uApprox : Fin n → SobolevH10Vec Ω) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.univ.sup' h fun j ↦ ‖sobolevH10VecGradL (uApprox j)‖ ^ 4
  else 0

private lemma nsMaxGradPowFour_nonneg {n : ℕ} (uApprox : Fin n → SobolevH10Vec Ω) :
    0 ≤ nsMaxGradPowFour uApprox := by
  dsimp only [nsMaxGradPowFour]; split_ifs with h
  · obtain ⟨j, hj⟩ := h
    exact (pow_nonneg (norm_nonneg (sobolevH10VecGradL (uApprox j))) 4).trans
      (Finset.le_sup' (fun k : Fin n ↦ ‖sobolevH10VecGradL (uApprox k)‖ ^ 4) hj)
  · exact le_rfl

private lemma norm_grad_pow_four_le_nsMaxGradPowFour {n : ℕ}
    (uApprox : Fin n → SobolevH10Vec Ω) (j : Fin n) :
    ‖sobolevH10VecGradL (uApprox j)‖ ^ 4 ≤ nsMaxGradPowFour uApprox := by
  dsimp only [nsMaxGradPowFour]; split_ifs with h
  · exact Finset.le_sup' (fun k : Fin n ↦ ‖sobolevH10VecGradL (uApprox k)‖ ^ 4)
      (Finset.mem_univ j)
  · exact absurd ⟨j, Finset.mem_univ j⟩ h


/-- Half the discrete Grönwall exponent weight `α_max / 2` depending solely on `(Ω, ν, uApprox)`. -/
def nsHalfAlpha (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (ν : ℝ) {n : ℕ} (uApprox : Fin n → SobolevH10Vec Ω) : ℝ :=
  (9 / ν) ^ 3 * (nsTrilinearConst₂ hb hd1 hd3 ^ 4 / 4) * nsMaxGradPowFour uApprox + 1 / 2

private lemma half_le_nsHalfAlpha (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) {ν : ℝ} (hν : 0 < ν) {n : ℕ}
    (uApprox : Fin n → SobolevH10Vec Ω) :
    (1 / 2 : ℝ) ≤ nsHalfAlpha hb hd1 hd3 ν uApprox := by
  dsimp only [nsHalfAlpha]
  have hC₂ := (nsTrilinearConst₂_pos hb hd1 hd3).le
  have hnn : 0 ≤ (9 / ν) ^ 3 * (nsTrilinearConst₂ hb hd1 hd3 ^ 4 / 4) *
      nsMaxGradPowFour uApprox :=
    mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg (by norm_num) hν.le) 3) (by positivity))
      (nsMaxGradPowFour_nonneg uApprox)
  linarith


/-- Explicit positive time-step threshold `τ_max = (2 α_{1/2})⁻¹` depending only on
`(Ω, ν, uApprox)`. -/
def nsMaxTimeStep (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (ν : ℝ) {n : ℕ} (uApprox : Fin n → SobolevH10Vec Ω) : ℝ :=
  (2 * nsHalfAlpha hb hd1 hd3 ν uApprox)⁻¹


/-- Explicit positive time-step threshold `τ_max = (2 α_{1/2})⁻¹` depending only on
`(Ω, ν, uApprox)`. -/
theorem nsMaxTimeStep_pos (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) {ν : ℝ} (hν : 0 < ν) {n : ℕ}
    (uApprox : Fin n → SobolevH10Vec Ω) :
    0 < nsMaxTimeStep hb hd1 hd3 ν uApprox :=
  inv_pos.mpr (by linarith [half_le_nsHalfAlpha hb hd1 hd3 hν uApprox])


/-- Explicit discrete Grönwall exponential growth constant `C₃` (`\label{NSe8}`). -/
def nsGrowthConst (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (ν τ : ℝ) {n : ℕ} (uApprox : Fin n → SobolevH10Vec Ω) : ℝ :=
  let αHalf := nsHalfAlpha hb hd1 hd3 ν uApprox
  (2 * αHalf) / (1 - 2 * τ * αHalf)


/-- Positivity of the discrete Grönwall exponential growth constant `C₃` (`\label{NSe8}`). -/
theorem nsGrowthConst_pos (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) {ν τ : ℝ} (hν : 0 < ν) {n : ℕ}
    (uApprox : Fin n → SobolevH10Vec Ω)
    (hτMax : τ < nsMaxTimeStep hb hd1 hd3 ν uApprox) :
    0 < nsGrowthConst hb hd1 hd3 ν τ uApprox := by
  have hα : 0 < 2 * nsHalfAlpha hb hd1 hd3 ν uApprox := by
    linarith [half_le_nsHalfAlpha hb hd1 hd3 hν uApprox]
  have hlt : 2 * τ * nsHalfAlpha hb hd1 hd3 ν uApprox < 1 := by
    have hmul : τ * (2 * nsHalfAlpha hb hd1 hd3 ν uApprox) < 1 := by
      rwa [nsMaxTimeStep, inv_eq_one_div, lt_div_iff₀ hα] at hτMax
    linarith
  exact div_pos hα (sub_pos.mpr hlt)


/-- Maximum squared adjoint gradient norm sum over time steps. -/
def nsMaxAdjointGradSq {n : ℕ} (uStar uStarR : Fin (n + 1) → SobolevH10Vec Ω) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.univ.sup' h fun j ↦
      ‖sobolevH10VecGradL (uStar j.castSucc)‖ ^ 2 + ‖sobolevH10VecGradL (uStarR j.castSucc)‖ ^ 2
  else 0

private lemma grad_sq_add_le_nsMaxAdjointGradSq {n : ℕ}
    (u1 u2 : Fin (n + 1) → SobolevH10Vec Ω) (j : Fin n) :
    ‖sobolevH10VecGradL (u1 j.castSucc)‖ ^ 2 + ‖sobolevH10VecGradL (u2 j.castSucc)‖ ^ 2 ≤
      nsMaxAdjointGradSq u1 u2 := by
  dsimp only [nsMaxAdjointGradSq]; split_ifs with h
  · exact Finset.le_sup' (fun k : Fin n ↦
      ‖sobolevH10VecGradL (u1 k.castSucc)‖ ^ 2 + ‖sobolevH10VecGradL (u2 k.castSucc)‖ ^ 2)
      (Finset.mem_univ j)
  · exact absurd ⟨j, Finset.mem_univ j⟩ h


/-- Explicit gradient-error prefactor `C₄ ≥ 1` (`\label{NSe6}`, `\label{NSe8}`). -/
def nsGradErrorConst (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (ν : ℝ) {n : ℕ}
    (uStar uStarR : Fin (n + 1) → SobolevH10Vec Ω) : ℝ :=
  2 * max ((3 * nsTrilinearConst₁ hb hd1 hd3 ^ 2 / ν) * nsMaxAdjointGradSq uStar uStarR) (1 / 2)


/-- Positivity of the gradient-error prefactor `C₄ ≥ 1` (`\label{NSe6}`, `\label{NSe8}`). -/
theorem nsGradErrorConst_pos (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (ν : ℝ) {n : ℕ}
    (uStar uStarR : Fin (n + 1) → SobolevH10Vec Ω) :
    0 < nsGradErrorConst hb hd1 hd3 ν uStar uStarR := by
  have hge : (1 : ℝ) ≤ nsGradErrorConst hb hd1 hd3 ν uStar uStarR := by
    dsimp only [nsGradErrorConst]
    linarith [le_max_right ((3 * nsTrilinearConst₁ hb hd1 hd3 ^ 2 / ν) *
      nsMaxAdjointGradSq uStar uStarR) (1 / 2 : ℝ)]
  linarith


private lemma c4j_le_nsGradErrorConst {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    {ν : ℝ} (hν : 0 < ν) {n : ℕ} (u1 u2 : Fin (n + 1) → SobolevH10Vec Ω) (j : Fin n) :
    2 * max ((3 * nsTrilinearConst₁ hb hd1 hd3 ^ 2 / ν) *
      (‖sobolevH10VecGradL (u1 j.castSucc)‖ ^ 2 + ‖sobolevH10VecGradL (u2 j.castSucc)‖ ^ 2))
      (1 / 2 : ℝ) ≤ nsGradErrorConst hb hd1 hd3 ν u1 u2 := by
  have hc1_nn : 0 ≤ 3 * nsTrilinearConst₁ hb hd1 hd3 ^ 2 / ν :=
    div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hν.le
  exact mul_le_mul_of_nonneg_left (max_le_max_right _
    (mul_le_mul_of_nonneg_left (grad_sq_add_le_nsMaxAdjointGradSq u1 u2 j) hc1_nn))
    (by norm_num)

private lemma alphaj_le_two_mul_nsHalfAlpha {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    {ν : ℝ} (hν : 0 < ν) {n : ℕ} (uApprox : Fin n → SobolevH10Vec Ω) (j : Fin n) :
    2 * ((9 / ν) ^ 3 * (nsTrilinearConst₂ hb hd1 hd3 ^ 4 / 4) *
      ‖sobolevH10VecGradL (uApprox j)‖ ^ 4 + 1 / 2) ≤
      2 * nsHalfAlpha hb hd1 hd3 ν uApprox := by
  have hc2_nn : 0 ≤ (9 / ν) ^ 3 * (nsTrilinearConst₂ hb hd1 hd3 ^ 4 / 4) :=
    mul_nonneg (pow_nonneg (div_nonneg (by norm_num) hν.le) 3)
      (div_nonneg (pow_nonneg (nsTrilinearConst₂_pos hb hd1 hd3).le 4) (by norm_num))
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (norm_grad_pow_four_le_nsMaxGradPowFour uApprox j) hc2_nn)
    le_rfl) (by norm_num)

private lemma ns_step_mono_real {lhs c4j C₄ αj αMax τ ht a0_sq : ℝ}
    (hτ : 0 ≤ τ) (hht : 0 ≤ ht) (ha0 : 0 ≤ a0_sq)
    (hs : lhs ≤ c4j * (τ * ht) + αj * (τ * a0_sq))
    (hc4 : c4j ≤ C₄) (hα : αj ≤ αMax) :
    lhs ≤ τ * αMax * a0_sq + C₄ * (τ * ht) := by
  have h1 := mul_le_mul_of_nonneg_right hc4 (mul_nonneg hτ hht)
  have h2 := mul_le_mul_of_nonneg_right hα (mul_nonneg hτ ha0)
  linarith

private lemma abs_explicit_grad_bound {e0Norm sumRest hs C₃ C₄ ε : ℝ}
    (hrest : 0 ≤ sumRest) (hC4 : 0 < C₄) (hhs : 0 ≤ hs) (hHS : hs ≤ ε)
    (hst : e0Norm ^ 2 + sumRest ≤ C₄ * Real.exp C₃ * (hs ^ 2)) :
    e0Norm ≤ Real.sqrt (C₄ * Real.exp C₃) * ε := by
  have he0_sq : e0Norm ^ 2 ≤ C₄ * Real.exp C₃ * hs ^ 2 := (le_add_of_nonneg_right hrest).trans hst
  have hcoef_nn : 0 ≤ C₄ * Real.exp C₃ := mul_nonneg hC4.le (Real.exp_pos _).le
  have hsqrt_le : e0Norm ≤ Real.sqrt (C₄ * Real.exp C₃) * hs := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hhs)
    rw [mul_pow, Real.sq_sqrt hcoef_nn]; exact he0_sq
  exact hsqrt_le.trans (mul_le_mul_of_nonneg_left hHS (Real.sqrt_nonneg _))


/-- **Spacetime adjoint stability estimate** (`\label{NSe8}`, Section 4.2.2):
when `0 < ν`, `0 < τ`, and `τ < nsMaxTimeStep hb hd1 hd3 ν uApprox`, the discrete
`L^\infty(L^2) ∩ L^2(H^1)` adjoint error is controlled by the `L^2(0, T; H^1(Ω))` forward
compression error. -/
theorem ns_adjoint_error_spacetime_bound
    {hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))} {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {V_h : Submodule ℝ (SobolevH10Vec Ω)} {Q_h : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    {ν τ : ℝ} (hν : 0 < ν) (hτ : 0 < τ) {n : ℕ} {uExact uApprox : Fin n → SobolevH10Vec Ω}
    (hτMax : τ < nsMaxTimeStep hb hd1 hd3 ν uApprox)
    {uHat : Fin n → VelocityL2 Ω} {uStar uStarR : Fin (n + 1) → V_h}
    (hStar : IsNSAdjointDivFreeTrajectory hb hd1 hd3 V_h Q_h ν τ uExact uHat uStar)
    (hStarR : IsNSAdjointDivFreeTrajectory hb hd1 hd3 V_h Q_h ν τ uApprox uHat uStarR) :
    let e : Fin (n + 1) → SobolevH10Vec Ω :=
      fun k ↦ (uStar k : SobolevH10Vec Ω) - (uStarR k : SobolevH10Vec Ω)
    let C₃ := nsGrowthConst hb hd1 hd3 ν τ uApprox
    let C₄ := nsGradErrorConst hb hd1 hd3 ν
      (fun k ↦ (uStar k : SobolevH10Vec Ω)) (fun k ↦ (uStarR k : SobolevH10Vec Ω))
    ‖sobolevH10VecValueL (e 0)‖ ^ 2 +
      ∑ j : Fin n, (‖sobolevH10VecValueL (e j.castSucc - e j.succ)‖ ^ 2 +
        ν * (1 / 2 : ℝ) * τ * ‖sobolevH10VecGradL (e j.castSucc)‖ ^ 2) ≤
      C₄ * Real.exp (C₃ * ((n : ℝ) * τ)) * ∑ j : Fin n, τ * ‖uExact j - uApprox j‖ ^ 2 := by
  intro e C₃ C₄
  let αMax : ℝ := 2 * nsHalfAlpha hb hd1 hd3 ν uApprox
  have hα_pos : 0 < αMax := by
    dsimp only [αMax]; linarith [half_le_nsHalfAlpha hb hd1 hd3 hν uApprox]
  have hsmall : τ * αMax < 1 := by
    have hmul := hτMax; rwa [nsMaxTimeStep, inv_eq_one_div, lt_div_iff₀ hα_pos] at hmul
  let a : Fin (n + 1) → ℝ := fun k ↦ ‖sobolevH10VecValueL (e k)‖ ^ 2
  let dVec : Fin n → ℝ := fun j ↦
    ‖sobolevH10VecValueL (e j.castSucc - e j.succ)‖ ^ 2 +
      ν * (1 / 2 : ℝ) * τ * ‖sobolevH10VecGradL (e j.castSucc)‖ ^ 2
  let rVec : Fin n → ℝ := fun j ↦ C₄ * (τ * ‖uExact j - uApprox j‖ ^ 2)
  have ha_n : a (Fin.last n) = 0 :=
    (congrArg (fun x : SobolevH10Vec Ω ↦ ‖valOf x‖ ^ 2)
      (last_diff_zero hStar.1 hStarR.1)).trans (by simp [valOf])
  have hstep (j : Fin n) :
      a j.castSucc - a j.succ + dVec j ≤ τ * αMax * a j.castSucc + rVec j := by
    have hs := ns_adjoint_step_energy_ineq hν hτ hStar hStarR j
    have hs' : a j.castSucc - a j.succ + dVec j ≤
        (2 * max ((3 * nsTrilinearConst₁ hb hd1 hd3 ^ 2 / ν) *
          (‖sobolevH10VecGradL (uStar j.castSucc : SobolevH10Vec Ω)‖ ^ 2 +
            ‖sobolevH10VecGradL (uStarR j.castSucc : SobolevH10Vec Ω)‖ ^ 2)) (1 / 2)) *
          (τ * ‖uExact j - uApprox j‖ ^ 2) +
        (2 * ((9 / ν) ^ 3 * (nsTrilinearConst₂ hb hd1 hd3 ^ 4 / 4) *
          ‖sobolevH10VecGradL (uApprox j)‖ ^ 4 + 1 / 2)) * (τ * a j.castSucc) :=
      hs.trans_eq (by ring)
    exact ns_step_mono_real hτ.le (sq_nonneg _) (sq_nonneg _) hs'
      (c4j_le_nsGradErrorConst hb hd1 hd3 hν
        (fun k ↦ (uStar k : SobolevH10Vec Ω)) (fun k ↦ (uStarR k : SobolevH10Vec Ω)) j)
      (alphaj_le_two_mul_nsHalfAlpha hb hd1 hd3 hν uApprox j)
  have hgron := backward_discrete_gronwall a dVec rVec hτ.le hα_pos.le hsmall ha_n
    (fun j ↦ by dsimp only [dVec]; positivity)
    (fun j ↦ mul_nonneg (nsGradErrorConst_pos hb hd1 hd3 ν _ _).le (mul_nonneg hτ.le (sq_nonneg _)))
    hstep
  have hC₃_eq : αMax / (1 - τ * αMax) = C₃ := by dsimp only [αMax, C₃, nsGrowthConst]; ring
  have hr_sum : ∑ j : Fin n, rVec j = C₄ * ∑ j : Fin n, τ * ‖uExact j - uApprox j‖ ^ 2 :=
    (Finset.mul_sum Finset.univ (fun j ↦ τ * ‖uExact j - uApprox j‖ ^ 2) C₄).symm
  exact hgron.trans_eq
    ((congrArg (fun x ↦ Real.exp (x * ((n : ℝ) * τ)) * ∑ j : Fin n, rVec j) hC₃_eq).trans
      ((congrArg (Real.exp (C₃ * ((n : ℝ) * τ)) * ·) hr_sum).trans
        ((mul_left_comm (Real.exp (C₃ * ((n : ℝ) * τ))) C₄ _).trans (mul_assoc _ _ _).symm)))


/-- **Theorem `thm2` (explicit constants)** (`\label{thm2}`, `\label{NavierGraidentBound}`):
given `0 < ν`, `0 < τ < nsMaxTimeStep`, and `H¹`-weighted Hilbert–Schmidt compression error `≤ ε`,
the discrete gradient error `ξ` satisfies
`‖ξ‖_{L²(Ω)} ≤ √(nsGradErrorConst * exp (nsGrowthConst * T)) * ε` with `T = n τ`. -/
theorem ns_pde_gradient_error_bound_explicit
    {hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))} {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {V_h : Submodule ℝ (SobolevH10Vec Ω)} {Q_h : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    {ν τ : ℝ} (hν : 0 < ν) (hτ : 0 < τ) {m n : ℕ}
    (φ : Module.Basis (Fin m) ℝ V_h) {uExactVec uApproxVec : Fin n → Fin m → ℝ}
    (hτMax : τ < nsMaxTimeStep hb hd1 hd3 ν
      (fun j ↦ (feExpand φ (uApproxVec j) : SobolevH10Vec Ω)))
    {u₀ : VelocityL2 Ω} {uHat : Fin n → VelocityL2 Ω} {uStar uStarR : Fin (n + 1) → V_h}
    (hStar : IsNSAdjointDivFreeTrajectory hb hd1 hd3 V_h Q_h ν τ
      (fun j ↦ (feExpand φ (uExactVec j) : SobolevH10Vec Ω)) uHat uStar)
    (hStarR : IsNSAdjointDivFreeTrajectory hb hd1 hd3 V_h Q_h ν τ
      (fun j ↦ (feExpand φ (uApproxVec j) : SobolevH10Vec Ω)) uHat uStarR)
    (γ : ℝ) {ε : ℝ}
    (hHS : (weightedMatrixOp (posDef_h1GramMatrix φ)
      (h1ScaledSnapshotMatrix τ uExactVec -
        h1ScaledSnapshotMatrix τ uApproxVec)).hilbertSchmidtNorm ≤ ε) :
    let C₃ := nsGrowthConst hb hd1 hd3 ν τ
      (fun j ↦ (feExpand φ (uApproxVec j) : SobolevH10Vec Ω))
    let C₄ := nsGradErrorConst hb hd1 hd3 ν
      (fun k ↦ (uStar k : SobolevH10Vec Ω)) (fun k ↦ (uStarR k : SobolevH10Vec Ω))
    ‖discreteNSGrad γ u₀ (uStarR 0 : SobolevH10Vec Ω) -
        discreteNSGrad γ u₀ (uStar 0 : SobolevH10Vec Ω)‖ ≤
      Real.sqrt (C₄ * Real.exp (C₃ * ((n : ℝ) * τ))) * ε := by
  intro C₃ C₄
  let e : Fin (n + 1) → SobolevH10Vec Ω :=
    fun k ↦ (uStar k : SobolevH10Vec Ω) - (uStarR k : SobolevH10Vec Ω)
  let hs := (weightedMatrixOp (posDef_h1GramMatrix φ)
    (h1ScaledSnapshotMatrix τ uExactVec - h1ScaledSnapshotMatrix τ uApproxVec)).hilbertSchmidtNorm
  have hst := ns_adjoint_error_spacetime_bound hν hτ hτMax hStar hStarR
  have hsum_nn : 0 ≤ ∑ j : Fin n, (‖sobolevH10VecValueL (e j.castSucc - e j.succ)‖ ^ 2 +
      ν * (1 / 2 : ℝ) * τ * ‖sobolevH10VecGradL (e j.castSucc)‖ ^ 2) :=
    Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg hν.le (by norm_num)) hτ.le) (sq_nonneg _))
  have hhs_sq : ∑ j : Fin n, τ * ‖(feExpand φ (uExactVec j) : SobolevH10Vec Ω) -
      (feExpand φ (uApproxVec j) : SobolevH10Vec Ω)‖ ^ 2 = hs ^ 2 :=
    sq_hilbertSchmidtNorm_h1ScaledSnapshotMatrix_sub φ hτ.le uExactVec uApproxVec
  have hst' := hst.trans_eq (congrArg (C₄ * Real.exp (C₃ * ((n : ℝ) * τ)) * ·) hhs_sq)
  have hgrad_eq : ‖discreteNSGrad γ u₀ (uStarR 0 : SobolevH10Vec Ω) -
      discreteNSGrad γ u₀ (uStar 0 : SobolevH10Vec Ω)‖ = ‖sobolevH10VecValueL (e 0)‖ :=
    congrArg norm (discreteNSGrad_sub_discreteNSGrad γ u₀ (uStar 0 : SobolevH10Vec Ω)
      (uStarR 0 : SobolevH10Vec Ω))
  exact hgrad_eq.trans_le (abs_explicit_grad_bound hsum_nn (nsGradErrorConst_pos hb hd1 hd3 ν _ _)
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) hHS hst')


/-- **Theorem 8 (existential constants)** (`\label{thm2}`, `\label{NavierGraidentBound}`):
for any `0 < ν` and compressed snapshot vectors `uApproxVec`, there exists `τ_max > 0` such that
for every `0 < τ < τ_max` there is `C₃ > 0` (independent of `uExactVec`, `uStar`, `uStarR`, `u₀`,
`γ`, `ε`), and for every pair of exact and compressed mixed adjoint trajectories there is `C₄ > 0`
(independent of `u₀`, `γ`, `ε`) such that whenever the `H¹`-weighted Hilbert–Schmidt compression
error is at most `ε`, the discrete gradient error `ξ` satisfies
`‖ξ‖_{L²(Ω)} ≤ √(C₄ * exp (C₃ * T)) * ε` with `T = n τ`. -/
theorem ns_pde_gradient_error_bound
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    {ν : ℝ} (hν : 0 < ν) {m n : ℕ}
    {V_h : Submodule ℝ (SobolevH10Vec Ω)} {Q_h : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    (φ : Module.Basis (Fin m) ℝ V_h) (uApproxVec : Fin n → Fin m → ℝ) :
    ∃ τ_max > 0, ∀ {τ : ℝ}, 0 < τ → τ < τ_max →
      ∃ C₃ > 0,
        ∀ {uExactVec : Fin n → Fin m → ℝ} {uHat : Fin n → VelocityL2 Ω}
          {uStar uStarR : Fin (n + 1) → V_h} {pStar pStarR : Fin n → Q_h},
          IsNSAdjointMixedTrajectory hb hd1 hd3 V_h Q_h ν τ
            (fun j ↦ (feExpand φ (uExactVec j) : SobolevH10Vec Ω)) uHat uStar pStar →
          IsNSAdjointMixedTrajectory hb hd1 hd3 V_h Q_h ν τ
            (fun j ↦ (feExpand φ (uApproxVec j) : SobolevH10Vec Ω)) uHat uStarR pStarR →
          ∃ C₄ > 0, ∀ {u₀ : VelocityL2 Ω} {γ ε : ℝ},
            (weightedMatrixOp (posDef_h1GramMatrix φ)
              (h1ScaledSnapshotMatrix τ uExactVec -
                h1ScaledSnapshotMatrix τ uApproxVec)).hilbertSchmidtNorm ≤ ε →
            ‖discreteNSGrad γ u₀ (uStarR 0 : SobolevH10Vec Ω) -
              discreteNSGrad γ u₀ (uStar 0 : SobolevH10Vec Ω)‖ ≤
              Real.sqrt (C₄ * Real.exp (C₃ * ((n : ℝ) * τ))) * ε :=
  let uApprox : Fin n → SobolevH10Vec Ω := fun j ↦ (feExpand φ (uApproxVec j) : SobolevH10Vec Ω)
  ⟨nsMaxTimeStep hb hd1 hd3 ν uApprox, nsMaxTimeStep_pos hb hd1 hd3 hν uApprox,
    fun {τ} hτ hτMax ↦
      ⟨nsGrowthConst hb hd1 hd3 ν τ uApprox,
        nsGrowthConst_pos hb hd1 hd3 hν uApprox hτMax,
        fun {uExactVec uHat uStar uStarR _ _} hAdjExact hAdjApprox ↦
          ⟨nsGradErrorConst hb hd1 hd3 ν
            (fun k ↦ (uStar k : SobolevH10Vec Ω)) (fun k ↦ (uStarR k : SobolevH10Vec Ω)),
            nsGradErrorConst_pos hb hd1 hd3 ν _ _,
            fun {u₀ γ ε} hHS ↦
              ns_pde_gradient_error_bound_explicit hν hτ φ hτMax
                (u₀ := u₀) (uExactVec := uExactVec) (uHat := uHat) (ε := ε)
                hAdjExact.to_divFree hAdjApprox.to_divFree γ hHS⟩⟩⟩
end GradientErrorAnalysis

end Papers.arxiv_2404_09323.NavierStokesPDE

end
