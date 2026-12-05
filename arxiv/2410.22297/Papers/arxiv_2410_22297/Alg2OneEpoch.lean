/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, Trang H. Tran, Lam M.
   Nguyen, "Shuffling Gradient-Based Methods for Nonconvex-Concave Minimax Optimization",
   arXiv:2410.22297, https://arxiv.org/abs/2410.22297. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22297.Alg2MultiEpoch

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Positivity

/-!
# Algorithm 2: Single-Epoch ($S = 1$) Full-Shuffling Convergence (Section 4(c) & Supp. Doc. C.4)

Formalizes the Cho–Lee–style potential function $\mathcal{V}_\lambda$, lower-level shuffling
drift and ascent inequalities, potential descent bounds, and $O(n\varepsilon^{-3})$ convergence
theorems for the **single-epoch ($S = 1$) full-shuffling variant** of **Algorithm 2** (`alg:SGM2`)
of Tran-Dinh, Tran, and Nguyen, *"Shuffling Gradient-Based Methods for Nonconvex-Concave Minimax
Optimization"* (`arXiv:2410.22297`, NeurIPS 2024, CC BY 4.0).

## Main declarations

- **Potential & real objectives (`\eqref{eq:SGM3_potential_func}`)**: `psiLowerReal`,
  `lagrangianReal`, `potentialV`, `potentialV_nonneg`, `potentialV_sub_eq`.
- **Properties of $\psi$ & $\mathcal{L}$ (`le:SGM3_key_properties_of_psi`,
  `le:SGM3_key_bounds_for_Phi_2b`)**: `psiLowerReal_quadratic_growth`, `psiLowerReal_prox_sub_le`,
  `lagrangianReal_upperStep_le`.
- **Shuffling estimator, drift & ascent (`le:SGM3_key_bounds_for_ut_2`, `le:GA_ut_shuffling`)**:
  `alg2GradUEst`, `alg2LowerDrift`, `alg2LowerDrift_le`, `alg2GradUEst_sub_gradUAvg_sq_le`,
  `alg2LowerShufflingEpoch_psi_descent_le`.
- **Potential descent & $S = 1$ convergence (`le:SGM3_bounding_V`,
  `le:SGM3_full_shuffling_V_bound1`, `th:SGM3_full_shuffling_convergence1`,
  `th:SGM2_full_shuffling_main_result3`)**: `potentialV_step_bound`,
  `potentialV_full_shuffling_bound`, `alg2OneEpoch_convergence_supp`, `alg2OneEpoch_convergence`,
  `alg2OneEpoch_kkt_complexity`.

## Source correspondence & formalization notes

`sections/SGM_main_paper_alg2.tex` (`as:A4`, `as:A5`, `th:SGM2_full_shuffling_main_result3`) and
`suppdocs/SGM_supp_docs_part5.tex` (`le:SGM3_key_properties_of_psi` through
`th:SGM3_full_shuffling_convergence1`). See `Papers/arxiv_2410_22297/README.md`
(`## Formalization Notes`) and `Papers/arxiv_2410_22297/Counterexamples.lean` for the
factor-of-4 discrepancy in `le:SGM3_key_properties_of_psi` and the $\hat{\eta} = 60\kappa^2\eta$
coupling.
-/

public section

noncomputable section

open Filter Metric Set Topology VariationalAnalysis
open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_22297

private lemma prefix_card {n i : ℕ} (hi : i ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < i).card = i := by
  have hbij : (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < i) =
      Finset.univ.image (Fin.castLE hi) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.isLt⟩
  rw [hbij, Finset.card_image_of_injective _ (Fin.castLE_injective hi), Finset.card_fin]

private lemma sum_val_le_half_sq (n : ℕ) : (∑ i : Fin n, (i : ℝ)) ≤ (n : ℝ) ^ 2 / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (i : ℝ)) n]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]; push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

private lemma sum_val_sq_le_third_cube (n : ℕ) :
    (∑ i : Fin n, (i : ℝ) ^ 2) ≤ (n : ℝ) ^ 3 / 3 := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (i : ℝ) ^ 2) n]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]; push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

private lemma norm_finset_sum_sq_le {α E : Type*} [NormedAddCommGroup E]
    (s : Finset α) (f : α → E) :
    ‖∑ j ∈ s, f j‖ ^ 2 ≤ (s.card : ℝ) * ∑ j ∈ s, ‖f j‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (sq_sum_le_card_mul_sum_sq (s := s) (f := fun j ↦ ‖f j‖))

private lemma norm_add3_sq_le {E : Type*} [NormedAddCommGroup E] (a b c : E) :
    ‖a + (b + c)‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have htri : ‖a + (b + c)‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_add_le a (b + c)).trans (by linarith [norm_add_le b c])
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]

/-- Subgradient quadratic lower bound for a $\mu$-strongly convex proper function
$g : E \to \overline{\mathbb{R}}$ with $\mathrm{dom}(g)$ non-`⊥`. -/
private lemma toReal_add_inner_add_half_le_of_mem_subdifferential {q : ℕ} {g : Euc q → EReal}
    {μ : ℝ} (hg_bot : ∀ u, g u ≠ ⊥) (hsc_g : IsStronglyConvexWith μ g)
    {x y gh : Euc q} (hgh : gh ∈ TauCeti.subdifferential (innerₗ (Euc q)) g x)
    (hy : g y ≠ ⊤) :
    (g x).toReal + ⟪gh, y - x⟫ + (μ / 2) * ‖y - x‖ ^ 2 ≤ (g y).toReal := by
  have hx : g x ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ (Euc q)) hgh
  have hsc := (isStronglyConvexWith_iff_strongConvexOn hg_bot).mp hsc_g
  let tSeq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  let φ : ℝ → ℝ := fun t ↦ (g x).toReal + ⟪gh, y - x⟫ + (1 - t) * (μ / 2 * ‖x - y‖ ^ 2)
  have ht_tend : Tendsto tSeq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hφ_tend : Tendsto (fun k : ℕ ↦ φ (tSeq k)) atTop
      (𝓝 ((g x).toReal + ⟪gh, y - x⟫ + (μ / 2) * ‖x - y‖ ^ 2)) := by
    have hc : Continuous φ := by dsimp only [φ]; fun_prop
    simpa only [Function.comp_def, φ, sub_zero, one_mul, mul_assoc] using
      hc.continuousAt.tendsto.comp ht_tend
  have hle_seq : ∀ k : ℕ, φ (tSeq k) ≤ (g y).toReal := fun k ↦ by
    set b : ℝ := tSeq k; set a : ℝ := 1 - b
    have hb_pos : 0 < b := by dsimp only [b, tSeq]; positivity
    have hb_lt1 : b < 1 := by
      dsimp only [b, tSeq]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have ha_nn : 0 ≤ a := by dsimp only [a]; linarith
    have hab : a + b = 1 := by dsimp only [a]; ring
    set z : Euc q := a • x + b • y
    have hz : g z ≠ ⊤ := hsc.1 hx hy ha_nn hb_pos.le hab
    have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ (Euc q)) hgh hz
    have hzx : z - x = b • (y - x) := by dsimp only [z, a]; module
    rw [innerₗ_apply_apply, hzx, real_inner_smul_left, real_inner_comm] at hsub
    have hconv := hsc.2 hx hy ha_nn hb_pos.le hab
    simp only [smul_eq_mul] at hconv
    have hmul_b : b * φ b ≤ b * (g y).toReal := by
      dsimp only [φ]
      have ha_eq : a * (g x).toReal = (1 - b) * (g x).toReal := rfl
      have hab_eq : a * b * (μ / 2 * ‖x - y‖ ^ 2) = b * ((1 - b) * (μ / 2 * ‖x - y‖ ^ 2)) := by
        dsimp only [a]; ring
      linarith
    exact le_of_mul_le_mul_left hmul_b hb_pos
  rw [norm_sub_rev y x]
  exact le_of_tendsto hφ_tend (Eventually.of_forall hle_seq)

namespace MinimaxProblem

variable {p q n : ℕ} (P : MinimaxProblem p q n)

/-! ### Potential function and real-valued objectives (`\eqref{eq:SGM3_potential_func}`) -/

/-- Real-valued lower-level minimization objective $\psi(w, u) := -\mathcal{H}(w, u) + h(u)$ on
$\mathrm{dom}(h)$. -/
def psiLowerReal (w : Euc p) (u : Euc q) : ℝ :=
  -P.HAvg w u + (P.h u).toReal

@[grind =]
theorem psiLowerReal_apply (w : Euc p) (u : Euc q) :
    P.psiLowerReal w u = -P.HAvg w u + (P.h u).toReal := by rfl

/-- Real-valued minimax Lagrangian $\mathcal{L}(w, u) := f(w) + \mathcal{H}(w, u) - h(u)$ on
$\mathrm{dom}(f) \times \mathrm{dom}(h)$. -/
def lagrangianReal (w : Euc p) (u : Euc q) : ℝ :=
  (P.f w).toReal + P.HAvg w u - (P.h u).toReal

@[grind =]
theorem lagrangianReal_apply (w : Euc p) (u : Euc q) :
    P.lagrangianReal w u = (P.f w).toReal + P.HAvg w u - (P.h u).toReal := by rfl

/-- **Potential function (`\eqref{eq:SGM3_potential_func}`)**:
$$\mathcal{V}_\lambda(w, u) := \lambda\bigl[\Psi_0(w) - \Psi_0^\star\bigr] + \Psi_0(w) -
  \mathcal{L}(w, u).$$ -/
def potentialV (lam psi0Star : ℝ) (w : Euc p) (u : Euc q) : ℝ :=
  lam * ((P.Phi0Real w + (P.f w).toReal) - psi0Star) +
    ((P.Phi0Real w + (P.f w).toReal) - P.lagrangianReal w u)

@[grind =]
theorem potentialV_apply (lam psi0Star : ℝ) (w : Euc p) (u : Euc q) :
    P.potentialV lam psi0Star w u =
      lam * ((P.Phi0Real w + (P.f w).toReal) - psi0Star) +
        ((P.Phi0Real w + (P.f w).toReal) - P.lagrangianReal w u) := by rfl

theorem psiLowerReal_u0Star_eq_neg_Phi0Real {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu μh : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hμh : IsStronglyConvexWith μh P.h) (hpos : 0 < μH + μh) (w : Euc p) :
    P.psiLowerReal w (P.u0Star w) = -P.Phi0Real w := by
  rw [psiLowerReal_apply, P.Phi0Real_eq hA0 hNC hμh hpos w]
  ring

/-- **Lemma C.8(a) (`le:SGM3_key_properties_of_psi`, `\eqref{eq:SGM3_key_properties_of_psi_p1}`,
sharp $\frac{\mu_\psi}{2}$ repair)**:
For any $u \in \mathrm{dom}(h)$ and $\mu_\psi := \mu_H + \mu_h > 0$,
$$\frac{\mu_\psi}{2}\|u - u_0^*(w)\|^2 \le \psi(w, u) - \psi(w, u_0^*(w)).$$ -/
theorem psiLowerReal_quadratic_growth {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu μh : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hμh : IsStronglyConvexWith μh P.h) (hpos : 0 < μH + μh)
    (w : Euc p) {u : Euc q} (hu : P.h u ≠ ⊤) :
    ((μH + μh) / 2) * ‖u - P.u0Star w‖ ^ 2 ≤
      P.psiLowerReal w u - P.psiLowerReal w (P.u0Star w) := by
  set uStar : Euc q := P.u0Star w
  have hmStar : gradUAvg gradU w uStar ∈ TauCeti.subdifferential (innerₗ (Euc q)) P.h uStar :=
    (P.isLowerArgmax_iff_gradU_mem_subdifferential hA0 w uStar).mp
      (P.isLowerArgmax_u0Star hA0 hNC hμh hpos w)
  have hh_lb := toReal_add_inner_add_half_le_of_mem_subdifferential P.hh.ne_bot hμh hmStar hu
  have hsc_H : StrongConvexOn univ μH (fun z ↦ -P.HAvg w z) :=
    UniformConcaveOn.neg (hNC.strongConcave_HAvg_u w)
  have hd_H : HasFDerivAt (fun z ↦ -P.HAvg w z) (innerSL ℝ (-gradUAvg gradU w uStar)) uStar :=
    (hA0.hasFDerivAt_HAvg_u P w uStar).neg.congr_fderiv (by ext; simp)
  have hH_lb := hsc_H.add_inner_add_half_le_of_hasFDerivAt (g := fun z ↦ -gradUAvg gradU w z)
    hd_H u
  change -P.HAvg w uStar + ⟪-gradUAvg gradU w uStar, u - uStar⟫ +
    (μH / 2) * ‖u - uStar‖ ^ 2 ≤ -P.HAvg w u at hH_lb
  rw [inner_neg_left] at hH_lb
  simp only [psiLowerReal_apply]
  linarith

/-- Nonnegativity of $\mathcal{V}_\lambda(w, u)$ (`SGM_supp_docs_part5.tex` line 38) for all
$(w, u) \in \mathrm{dom}(f) \times \mathrm{dom}(h)$ when $\lambda \ge 0$. -/
theorem potentialV_nonneg {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu μh lam psi0Star : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hμh : IsStronglyConvexWith μh P.h) (hpos : 0 < μH + μh)
    (hlam : 0 ≤ lam) (hPsi0_lb : ∀ z : Euc p, (psi0Star : EReal) ≤ P.Psi0 z)
    {w : Euc p} {u : Euc q} (hw : P.f w ≠ ⊤) (hu : P.h u ≠ ⊤) :
    0 ≤ P.potentialV lam psi0Star w u := by
  have h1 := P.psi0Star_le_Phi0Real_add_f hA0 hNC hμh hpos hPsi0_lb hw
  have h2 := P.psiLowerReal_quadratic_growth hA0 hNC hμh hpos w hu
  have h3 := P.psiLowerReal_u0Star_eq_neg_Phi0Real hA0 hNC hμh hpos w
  have hgap : 0 ≤ (P.Phi0Real w + (P.f w).toReal) - P.lagrangianReal w u := by
    rw [lagrangianReal_apply]
    have hnn : 0 ≤ ((μH + μh) / 2) * ‖u - P.u0Star w‖ ^ 2 := by positivity
    rw [psiLowerReal_apply] at h2
    linarith
  rw [potentialV_apply]
  exact add_nonneg (mul_nonneg hlam (sub_nonneg.mpr h1)) hgap

/-- Telescoping decomposition `\eqref{eq:SGM3_bound_V_proof1}` for $\mathcal{V}_\lambda$:
$$\mathcal{V}_\lambda(w_t, u_t) - \mathcal{V}_\lambda(w_{t-1}, u_{t-1}) =
  (\lambda + 1)[\Psi_0(w_t) - \Psi_0(w_{t-1})] +
  [\mathcal{L}(w_{t-1}, u_t) - \mathcal{L}(w_t, u_t)] +
  [\psi(w_{t-1}, u_t) - \psi(w_{t-1}, u_{t-1})].$$ -/
theorem potentialV_sub_eq (lam psi0Star : ℝ) (wNext wPrev : Euc p) (uNext uPrev : Euc q) :
    P.potentialV lam psi0Star wNext uNext - P.potentialV lam psi0Star wPrev uPrev =
      (lam + 1) * ((P.Phi0Real wNext + (P.f wNext).toReal) -
          (P.Phi0Real wPrev + (P.f wPrev).toReal)) +
        (P.lagrangianReal wPrev uNext - P.lagrangianReal wNext uNext) +
        (P.psiLowerReal wPrev uNext - P.psiLowerReal wPrev uPrev) := by
  simp only [potentialV_apply, lagrangianReal_apply, psiLowerReal_apply]
  ring

private lemma coercivity_neg_HAvg_u {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (w : Euc p) (u₁ u₂ : Euc q) :
    Lu * μH * ‖u₁ - u₂‖ ^ 2 + ‖(-gradUAvg gradU w u₁) - (-gradUAvg gradU w u₂)‖ ^ 2 ≤
      (Lu + μH) * ⟪(-gradUAvg gradU w u₁) - (-gradUAvg gradU w u₂), u₁ - u₂⟫ := by
  by_cases hsub : Subsingleton (Euc q)
  · rw [Subsingleton.elim u₁ u₂]; simp
  · have hnt : Nontrivial (Euc q) := not_subsingleton_iff_nontrivial.1 hsub
    have hsc : StrongConvexOn univ μH (fun u ↦ -P.HAvg w u) :=
      UniformConcaveOn.neg (hNC.strongConcave_HAvg_u w)
    have hsm := hNC.hasLipschitzGrad_neg_HAvg_u hA0 w
    have hμLu : μH ≤ Lu := hsc.le_of_hasLipschitzGrad hsm
    rcases hNC.muH_nonneg.eq_or_lt with hμ0 | hμpos
    · rw [← hμ0, mul_zero, zero_mul, zero_add, add_zero]
      rcases hNC.Lu_nonneg.eq_or_lt with hL0 | hLpos
      · have hlip := hsm.lipschitz u₁ u₂
        rw [← hL0, zero_mul, norm_le_zero_iff] at hlip
        rw [hlip, norm_zero, zero_pow two_ne_zero, inner_zero_left, mul_zero]
      · exact TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound hLpos
          (hA0.concave_HAvg_u P w).neg hsm.hasFDerivAt
          hsm.apply_le_add_inner_add_div_norm_sq u₁ u₂
    · have hLpos : 0 < Lu := lt_of_lt_of_le hμpos hμLu
      have hsum_pos : 0 < μH + Lu := add_pos hμpos hLpos
      have hnest := TauCeti.nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad
        hμpos hLpos hsc hsm u₁ u₂
      have hmul := mul_le_mul_of_nonneg_left hnest hsum_pos.le
      have hne : μH + Lu ≠ 0 := hsum_pos.ne'
      have hlhs : (μH + Lu) * (μH * Lu / (μH + μH - μH + Lu) * ‖u₁ - u₂‖ ^ 2 +
            1 / (μH + Lu) * ‖(-gradUAvg gradU w u₁) - (-gradUAvg gradU w u₂)‖ ^ 2) =
          Lu * μH * ‖u₁ - u₂‖ ^ 2 +
            ‖(-gradUAvg gradU w u₁) - (-gradUAvg gradU w u₂)‖ ^ 2 := by
        rw [show μH + μH - μH + Lu = μH + Lu by ring]; field_simp
      rw [show μH + μH - μH + Lu = μH + Lu by ring] at hlhs
      rwa [hlhs, add_comm μH Lu] at hmul

/-- **Lemma C.8(b) (`le:SGM3_key_properties_of_psi`, `\eqref{eq:SGM3_key_properties_of_psi_p2}`)**:
For $\widehat{u} := \mathrm{prox}_{\hat{\eta} h}(u_{\mathrm{prev}} + \hat{\eta}\nabla_u
\mathcal{H}(w, u_{\mathrm{prev}}))$ and $(L_u + \mu_H)\hat{\eta} \le 2$,
$$2(\mu_H + \mu_h)\bigl[\psi(w, \widehat{u}) - \psi(w, u_0^*(w))\bigr] \le
  \Bigl(1 - \frac{2 L_u \mu_H \hat{\eta}}{L_u + \mu_H}\Bigr)
  \|\widehat{\mathcal{G}}_{\hat{\eta}}(w, u_{\mathrm{prev}})\|^2.$$ -/
theorem psiLowerReal_prox_sub_le {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu μh : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hμh : IsStronglyConvexWith μh P.h) (hpos : 0 < μH + μh)
    {ηHat : ℝ≥0} (hηHat : 0 < ηHat) (hηHat_ub : (Lu + μH) * (ηHat : ℝ) ≤ 2)
    (w : Euc p) (uPrev : Euc q) :
    let uHat := P.alg2LowerGDStep gradU ηHat w uPrev
    2 * (μH + μh) * (P.psiLowerReal w uHat - P.psiLowerReal w (P.u0Star w)) ≤
      (1 - 2 * Lu * μH * (ηHat : ℝ) / (Lu + μH)) *
        ‖P.lowerGradMapping (gradUAvg gradU) ηHat w uPrev‖ ^ 2 := by
  intro uHat
  have hη_pos : (0 : ℝ) < (ηHat : ℝ) := NNReal.coe_pos.mpr hηHat
  have hη_ne : (ηHat : ℝ) ≠ 0 := hη_pos.ne'
  set uStar : Euc q := P.u0Star w
  have huStar_dom : P.h uStar ≠ ⊤ := P.h_u0Star_ne_top hA0 hNC hμh hpos w
  have hsub_h : (ηHat : ℝ)⁻¹ • (uPrev + (ηHat : ℝ) • gradUAvg gradU w uPrev - uHat) ∈
      TauCeti.subdifferential (innerₗ (Euc q)) P.h uHat := by
    dsimp only [uHat]; rw [alg2LowerGDStep_apply]
    exact smul_sub_proximalOp_mem_subdifferential P.hh.isProperPotential P.hh.convex_epigraph
      P.hh.lowerSemicontinuous hηHat _
  set gh : Euc q := (ηHat : ℝ)⁻¹ • (uPrev + (ηHat : ℝ) • gradUAvg gradU w uPrev - uHat)
  set gψ : Euc q := gh - gradUAvg gradU w uHat
  have hh_lb := toReal_add_inner_add_half_le_of_mem_subdifferential P.hh.ne_bot hμh hsub_h
    huStar_dom
  have hsc_H : StrongConvexOn univ μH (fun z ↦ -P.HAvg w z) :=
    UniformConcaveOn.neg (hNC.strongConcave_HAvg_u w)
  have hd_H : HasFDerivAt (fun z ↦ -P.HAvg w z) (innerSL ℝ (-gradUAvg gradU w uHat)) uHat :=
    (hA0.hasFDerivAt_HAvg_u P w uHat).neg.congr_fderiv (by ext; simp)
  have hH_lb := hsc_H.add_inner_add_half_le_of_hasFDerivAt (g := fun z ↦ -gradUAvg gradU w z)
    hd_H uStar
  change -P.HAvg w uHat + ⟪-gradUAvg gradU w uHat, uStar - uHat⟫ +
    (μH / 2) * ‖uStar - uHat‖ ^ 2 ≤ -P.HAvg w uStar at hH_lb
  have hin_eq : ⟪gh, uStar - uHat⟫ + ⟪-gradUAvg gradU w uHat, uStar - uHat⟫ =
      -⟪gψ, uHat - uStar⟫ := by
    rw [← inner_add_left, show gh + -gradUAvg gradU w uHat = gψ from sub_eq_add_neg _ _,
      show uStar - uHat = -(uHat - uStar) by abel, inner_neg_right]
  have hpsi_le : P.psiLowerReal w uHat - P.psiLowerReal w uStar ≤
      ⟪gψ, uHat - uStar⟫ - ((μH + μh) / 2) * ‖uHat - uStar‖ ^ 2 := by
    rw [norm_sub_rev uStar uHat] at hh_lb hH_lb
    simp only [psiLowerReal_apply]; linarith [hh_lb, hH_lb, hin_eq]
  have hpl : 2 * (μH + μh) * (P.psiLowerReal w uHat - P.psiLowerReal w uStar) ≤ ‖gψ‖ ^ 2 := by
    have hcs := real_inner_le_norm gψ (uHat - uStar)
    have hsq : 0 ≤ (‖gψ‖ - (μH + μh) * ‖uHat - uStar‖) ^ 2 := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_left (hpsi_le.trans (sub_le_sub_right hcs _))
      (show 0 ≤ 2 * (μH + μh) by positivity)
    nlinarith
  set dg : Euc q → Euc q := fun z ↦ -gradUAvg gradU w z
  have hgψ_eq : gψ = (ηHat : ℝ)⁻¹ • ((uPrev - uHat) - (ηHat : ℝ) • (dg uPrev - dg uHat)) := by
    dsimp only [gψ, gh, dg]
    rw [smul_sub, smul_add, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hη_ne, one_smul,
      one_smul]
    module
  have hstep_sq : ‖(uPrev - uHat) - (ηHat : ℝ) • (dg uPrev - dg uHat)‖ ^ 2 ≤
      (1 - 2 * Lu * μH * (ηHat : ℝ) / (Lu + μH)) * ‖uPrev - uHat‖ ^ 2 := by
    have hsq_exp : ‖(uPrev - uHat) - (ηHat : ℝ) • (dg uPrev - dg uHat)‖ ^ 2 =
        ‖uPrev - uHat‖ ^ 2 - 2 * (ηHat : ℝ) * ⟪dg uPrev - dg uHat, uPrev - uHat⟫ +
          (ηHat : ℝ) ^ 2 * ‖dg uPrev - dg uHat‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hη_pos.le, real_inner_smul_right,
        real_inner_comm, mul_pow]; ring
    rcases (add_nonneg hNC.Lu_nonneg hNC.muH_nonneg).eq_or_lt with hsum0 | hsum_pos
    · have hLu0 : Lu = 0 := by linarith [hNC.Lu_nonneg, hNC.muH_nonneg]
      have hμ0 : μH = 0 := by linarith [hNC.Lu_nonneg, hNC.muH_nonneg]
      have hlip := (hNC.hasLipschitzGrad_neg_HAvg_u hA0 w).lipschitz uPrev uHat
      rw [hLu0, zero_mul, norm_le_zero_iff] at hlip
      have hg0 : dg uPrev - dg uHat = 0 := hlip
      rw [hsq_exp, hg0, hLu0, hμ0]; simp
    · have hcoerc := P.coercivity_neg_HAvg_u hA0 hNC w uPrev uHat
      have hsum_ne : Lu + μH ≠ 0 := hsum_pos.ne'
      have hcoerc_div : (Lu * μH / (Lu + μH)) * ‖uPrev - uHat‖ ^ 2 +
          (1 / (Lu + μH)) * ‖dg uPrev - dg uHat‖ ^ 2 ≤ ⟪dg uPrev - dg uHat, uPrev - uHat⟫ := by
        have hmul := mul_le_mul_of_nonneg_left hcoerc (inv_nonneg.mpr hsum_pos.le)
        have hL : (Lu + μH)⁻¹ * (Lu * μH * ‖uPrev - uHat‖ ^ 2 + ‖dg uPrev - dg uHat‖ ^ 2) =
            (Lu * μH / (Lu + μH)) * ‖uPrev - uHat‖ ^ 2 +
              (1 / (Lu + μH)) * ‖dg uPrev - dg uHat‖ ^ 2 := by field_simp
        have hR : (Lu + μH)⁻¹ * ((Lu + μH) * ⟪dg uPrev - dg uHat, uPrev - uHat⟫) =
            ⟪dg uPrev - dg uHat, uPrev - uHat⟫ := by field_simp
        rwa [hL, hR] at hmul
      have h2η := mul_le_mul_of_nonneg_left hcoerc_div (show 0 ≤ 2 * (ηHat : ℝ) by positivity)
      have hcoeff_g : (ηHat : ℝ) ^ 2 - 2 * (ηHat : ℝ) * (1 / (Lu + μH)) ≤ 0 := by
        have hdiv : (ηHat : ℝ) * ((Lu + μH) * (ηHat : ℝ) - 2) / (Lu + μH) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos hη_pos.le (sub_nonpos.mpr hηHat_ub)) hsum_pos.le
        have hid : (ηHat : ℝ) * ((Lu + μH) * (ηHat : ℝ) - 2) / (Lu + μH) =
            (ηHat : ℝ) ^ 2 - 2 * (ηHat : ℝ) * (1 / (Lu + μH)) := by field_simp
        linarith
      have hg_nonpos : ((ηHat : ℝ) ^ 2 - 2 * (ηHat : ℝ) * (1 / (Lu + μH))) *
          ‖dg uPrev - dg uHat‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcoeff_g (sq_nonneg _)
      rw [hsq_exp]
      linarith [show 2 * (ηHat : ℝ) * (Lu * μH / (Lu + μH)) * ‖uPrev - uHat‖ ^ 2 =
        (2 * Lu * μH * (ηHat : ℝ) / (Lu + μH)) * ‖uPrev - uHat‖ ^ 2 by ring]
  have hmap_norm : (ηHat : ℝ)⁻¹ ^ 2 * ‖uPrev - uHat‖ ^ 2 =
      ‖P.lowerGradMapping (gradUAvg gradU) ηHat w uPrev‖ ^ 2 := by
    rw [lowerGradMapping_apply, ← alg2LowerGDStep_apply, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hη_pos.le), mul_pow]
  have hgψ_bd : ‖gψ‖ ^ 2 ≤ (1 - 2 * Lu * μH * (ηHat : ℝ) / (Lu + μH)) *
      ‖P.lowerGradMapping (gradUAvg gradU) ηHat w uPrev‖ ^ 2 := by
    rw [hgψ_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hη_pos.le), mul_pow]
    exact (mul_le_mul_of_nonneg_left hstep_sq (sq_nonneg _)).trans_eq
      (by rw [← hmap_norm]; ring)
  exact hpl.trans hgψ_bd

/-! ### Lagrangian upper-step bound (`le:SGM3_key_bounds_for_Phi_2b`) -/

/-- **Lemma C.9 (`le:SGM3_key_bounds_for_Phi_2b`, `\eqref{eq:SGM3_key_bounds_for_Phi_2b}`)**:
Under `AssumptionA3_NC` and `AssumptionA5`,
$$\mathcal{L}(\widetilde{w}_{t-1}, \widetilde{u}_t) \le \mathcal{L}(\widetilde{w}_t,
  \widetilde{u}_t) + \frac{\eta}{2}\|g_t - \nabla_w \mathcal{H}(\widetilde{w}_{t-1},
  \widetilde{u}_t)\|^2 + \frac{3 + (L_f + L_w)\eta}{2\eta}\|\widetilde{w}_t -
  \widetilde{w}_{t-1}\|^2.$$ -/
theorem lagrangianReal_upperStep_le {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu Lf : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hA5 : P.AssumptionA5 Lf)
    {η : ℝ≥0} (hη : 0 < η) (uNext : Euc q) (πHat : Equiv.Perm (Fin n))
    {wPrev : Euc p} (hwPrev : P.f wPrev ≠ ⊤) :
    let wNext := P.alg2UpperShufflingEpoch gradW η uNext πHat wPrev
    let gt := alg2GradWEst gradW η uNext πHat wPrev
    P.f wNext ≠ ⊤ ∧
      P.lagrangianReal wPrev uNext ≤ P.lagrangianReal wNext uNext +
        ((η : ℝ) / 2) * ‖gt - gradWAvg gradW wPrev uNext‖ ^ 2 +
        ((3 + (Lf + Lw) * (η : ℝ)) / (2 * (η : ℝ))) * ‖wNext - wPrev‖ ^ 2 := by
  intro wNext gt
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.mpr hη
  have hη_ne : (η : ℝ) ≠ 0 := hη_pos.ne'
  set wn : Euc p := alg2UpperShufflingInner gradW η uNext πHat wPrev ⟨n, Nat.lt_succ_self n⟩
  have hwNext_def : wNext = proximalOp P.f η wn :=
    P.alg2UpperShufflingEpoch_apply gradW η uNext πHat wPrev
  have hsub : (η : ℝ)⁻¹ • (wn - wNext) ∈ TauCeti.subdifferential (innerₗ (Euc p)) P.f wNext := by
    rw [hwNext_def]
    exact smul_sub_proximalOp_mem_subdifferential P.hf.isProperPotential P.hf.convex_epigraph
      P.hf.lowerSemicontinuous hη wn
  have hwNext_dom : P.f wNext ≠ ⊤ :=
    TauCeti.ne_top_of_mem_subdifferential (innerₗ (Euc p)) hsub
  refine ⟨hwNext_dom, ?_⟩
  have hf_ub := hA5.smooth wNext wPrev ((η : ℝ)⁻¹ • (wn - wNext)) hwNext_dom hwPrev hsub
  have hwn_eq : wn = wPrev - (η : ℝ) • gt :=
    alg2UpperShufflingInner_last_eq_sub_gradWEst gradW η uNext πHat wPrev
  have hin_f : ⟪(η : ℝ)⁻¹ • (wn - wNext), wPrev - wNext⟫ =
      ⟪gt, wNext - wPrev⟫ + (η : ℝ)⁻¹ * ‖wNext - wPrev‖ ^ 2 := by
    have hvec : (η : ℝ)⁻¹ • (wn - wNext) = -gt - (η : ℝ)⁻¹ • (wNext - wPrev) := by
      rw [hwn_eq, smul_sub, smul_sub, smul_smul, inv_mul_cancel₀ hη_ne, one_smul]; module
    rw [hvec, show wPrev - wNext = -(wNext - wPrev) by abel, inner_neg_right, inner_sub_left,
      inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  rw [hin_f, norm_sub_rev wPrev wNext] at hf_ub
  have hsm_H : TauCeti.HasLipschitzGrad Lw (fun w ↦ -P.HAvg w uNext)
      (fun w ↦ -gradWAvg gradW w uNext) := by
    refine ⟨hNC.Lw_nonneg, fun w ↦ (hA0.hasFDerivAt_HAvg_w P w uNext).neg.congr_fderiv
      (by ext; simp), fun w₁ w₂ ↦ ?_⟩
    rw [neg_sub_neg, norm_sub_rev]; exact hNC.gradWAvg_lipschitz_w w₁ w₂ uNext
  have hH_ub := hsm_H.apply_le_add_inner_add_div_norm_sq wPrev wNext
  change -P.HAvg wNext uNext ≤ -P.HAvg wPrev uNext +
    ⟪-gradWAvg gradW wPrev uNext, wNext - wPrev⟫ + (Lw / 2) * ‖wNext - wPrev‖ ^ 2 at hH_ub
  rw [inner_neg_left] at hH_ub
  have hyoung : ⟪gt - gradWAvg gradW wPrev uNext, wNext - wPrev⟫ ≤
      ((η : ℝ) / 2) * ‖gt - gradWAvg gradW wPrev uNext‖ ^ 2 +
        (1 / (2 * (η : ℝ))) * ‖wNext - wPrev‖ ^ 2 := by
    have hcs := real_inner_le_norm (gt - gradWAvg gradW wPrev uNext) (wNext - wPrev)
    have hsq : 0 ≤ ((η : ℝ) * ‖gt - gradWAvg gradW wPrev uNext‖ - ‖wNext - wPrev‖) ^ 2 /
        (2 * (η : ℝ)) := div_nonneg (sq_nonneg _) (by positivity)
    have hid : ((η : ℝ) * ‖gt - gradWAvg gradW wPrev uNext‖ - ‖wNext - wPrev‖) ^ 2 /
        (2 * (η : ℝ)) =
        ((η : ℝ) / 2) * ‖gt - gradWAvg gradW wPrev uNext‖ ^ 2 +
          (1 / (2 * (η : ℝ))) * ‖wNext - wPrev‖ ^ 2 -
          ‖gt - gradWAvg gradW wPrev uNext‖ * ‖wNext - wPrev‖ := by field_simp [hη_ne]; ring
    linarith
  have hin_diff : ⟪gt, wNext - wPrev⟫ - ⟪gradWAvg gradW wPrev uNext, wNext - wPrev⟫ =
      ⟪gt - gradWAvg gradW wPrev uNext, wNext - wPrev⟫ := (inner_sub_left _ _ _).symm
  have hcoeff : (η : ℝ)⁻¹ + Lf / 2 + Lw / 2 + 1 / (2 * (η : ℝ)) =
      (3 + (Lf + Lw) * (η : ℝ)) / (2 * (η : ℝ)) := by field_simp [hη_ne]; ring
  simp only [lagrangianReal_apply]
  have hcomb : (P.f wPrev).toReal + P.HAvg wPrev uNext - (P.h uNext).toReal ≤
      (P.f wNext).toReal + P.HAvg wNext uNext - (P.h uNext).toReal +
        ((η : ℝ) / 2) * ‖gt - gradWAvg gradW wPrev uNext‖ ^ 2 +
        ((η : ℝ)⁻¹ + Lf / 2 + Lw / 2 + 1 / (2 * (η : ℝ))) * ‖wNext - wPrev‖ ^ 2 := by
    linarith [hf_ub, hH_ub, hyoung, hin_diff]
  rwa [hcoeff] at hcomb

/-! ### Lower-level shuffling estimator $v_t$, drift $\hat{\Delta}_t$, and ascent bound -/

/-- Lower-level shuffling gradient estimator `\eqref{eq:SGM3_vt_quantity}`:
$$v_t := \frac{1}{n}\sum_{i=1}^n \nabla_u \mathcal{H}_{\pi(i)}(\widetilde{w}_{t-1},
  u_{i-1}^{(t)}).$$ -/
def alg2GradUEst (gradU : Fin n → Euc p → Euc q → Euc q) (ηHat : ℝ≥0)
    (wPrev : Euc p) (π : Equiv.Perm (Fin n)) (uStart : Euc q) : Euc q :=
  ((n : ℝ)⁻¹) • ∑ i : Fin n,
    gradU (π i) wPrev (alg2LowerShufflingInner gradU ηHat wPrev π uStart i.castSucc)

@[grind =]
theorem alg2GradUEst_apply (gradU : Fin n → Euc p → Euc q → Euc q) (ηHat : ℝ≥0)
    (wPrev : Euc p) (π : Equiv.Perm (Fin n)) (uStart : Euc q) :
    alg2GradUEst gradU ηHat wPrev π uStart =
      ((n : ℝ)⁻¹) • ∑ i : Fin n,
        gradU (π i) wPrev (alg2LowerShufflingInner gradU ηHat wPrev π uStart i.castSucc) := by rfl

theorem alg2LowerShufflingInner_last_eq_add_gradUEst
    (gradU : Fin n → Euc p → Euc q → Euc q) (ηHat : ℝ≥0)
    (wPrev : Euc p) (π : Equiv.Perm (Fin n)) (uStart : Euc q) :
    alg2LowerShufflingInner gradU ηHat wPrev π uStart ⟨n, Nat.lt_succ_self n⟩ =
      uStart + (ηHat : ℝ) • alg2GradUEst gradU ηHat wPrev π uStart := by
  rw [alg2LowerShufflingInner_eq_add_sum gradU ηHat wPrev π uStart n le_rfl, alg2GradUEst_apply]
  have hsum : (∑ j : Fin n, if (j : ℕ) < n then
        gradU (π j) wPrev (alg2LowerShufflingInner gradU ηHat wPrev π uStart j.castSucc)
      else 0) =
      ∑ j : Fin n,
        gradU (π j) wPrev (alg2LowerShufflingInner gradU ηHat wPrev π uStart j.castSucc) :=
    Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
  rw [hsum, div_eq_mul_inv, mul_smul]

/-- Lower-level inner drift `\eqref{eq:SGM3_key_bounds_for_ut_2}`:
$$\hat{\Delta}_t := \frac{1}{n}\sum_{i=0}^{n-1} \|u_i^{(t)} - u_0^{(t)}\|^2.$$ -/
def alg2LowerDrift (gradU : Fin n → Euc p → Euc q → Euc q) (ηHat : ℝ≥0)
    (wPrev : Euc p) (π : Equiv.Perm (Fin n)) (uStart : Euc q) : ℝ :=
  ((n : ℝ)⁻¹) * ∑ i : Fin n,
    ‖alg2LowerShufflingInner gradU ηHat wPrev π uStart i.castSucc - uStart‖ ^ 2

@[grind =]
theorem alg2LowerDrift_apply (gradU : Fin n → Euc p → Euc q → Euc q) (ηHat : ℝ≥0)
    (wPrev : Euc p) (π : Equiv.Perm (Fin n)) (uStart : Euc q) :
    alg2LowerDrift gradU ηHat wPrev π uStart =
      ((n : ℝ)⁻¹) * ∑ i : Fin n,
        ‖alg2LowerShufflingInner gradU ηHat wPrev π uStart i.castSucc - uStart‖ ^ 2 := by rfl

/-- **Lemma C.10 (`le:SGM3_key_bounds_for_ut_2`, `\eqref{eq:SGM3_key_bounds_for_ut_2}`)**:
Under $3 L_u^2 \hat{\eta}^2 \le 1$, the lower-level inner drift satisfies
$$\hat{\Delta}_t \le (3\Theta_u + 2)\hat{\eta}^2 \|\nabla_u \mathcal{H}(\widetilde{w}_{t-1},
  \widetilde{u}_{t-1})\|^2 + 3\hat{\eta}^2 \sigma_u^2.$$ -/
theorem alg2LowerDrift_le {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu : ℝ}
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    {ηHat : ℝ≥0} (hstep : 3 * Lu ^ 2 * (ηHat : ℝ) ^ 2 ≤ 1)
    (wPrev : Euc p) (π : Equiv.Perm (Fin n)) (uPrev : Euc q) :
    alg2LowerDrift gradU ηHat wPrev π uPrev ≤
      (3 * Θu + 2) * (ηHat : ℝ) ^ 2 * ‖gradUAvg gradU wPrev uPrev‖ ^ 2 +
        3 * (ηHat : ℝ) ^ 2 * σu ^ 2 := by
  set uInner := alg2LowerShufflingInner gradU ηHat wPrev π uPrev
  set gAvg : Euc q := gradUAvg gradU wPrev uPrev
  set ΔHat : ℝ := alg2LowerDrift gradU ηHat wPrev π uPrev
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr P.hn
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hΔ_nn : 0 ≤ ΔHat := by
    dsimp only [ΔHat]; rw [alg2LowerDrift_apply]
    exact mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hpoint : ∀ i : Fin n,
      ‖uInner i.castSucc - uPrev‖ ^ 2 ≤
        ((3 * (i : ℝ) * (ηHat : ℝ) ^ 2 / n ^ 2) * (n * Θu + i)) * ‖gAvg‖ ^ 2 +
          (3 * (i : ℝ) * (ηHat : ℝ) ^ 2 / n) * σu ^ 2 +
          (3 * (i : ℝ) * Lu ^ 2 * (ηHat : ℝ) ^ 2 / n) * ΔHat := by
    intro i
    have hin : (i : ℕ) ≤ n := Nat.le_of_lt i.isLt
    have hadd := alg2LowerShufflingInner_eq_add_sum gradU ηHat wPrev π uPrev (i : ℕ) hin
    have hcast : (⟨(i : ℕ), Nat.lt_succ_of_le hin⟩ : Fin (n + 1)) = i.castSucc := rfl
    rw [hcast] at hadd
    let s : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (i : ℕ)
    have hs_card : s.card = (i : ℕ) := prefix_card hin
    have hs_sum : (∑ j : Fin n, if (j : ℕ) < (i : ℕ) then
          gradU (π j) wPrev (uInner j.castSucc) else 0) =
        ∑ j ∈ s, gradU (π j) wPrev (uInner j.castSucc) := (Finset.sum_filter _ _).symm
    have hu_diff : uInner i.castSucc - uPrev =
        ((ηHat : ℝ) / n) • ∑ j ∈ s, gradU (π j) wPrev (uInner j.castSucc) := by
      dsimp only [uInner] at hs_sum ⊢
      rw [hadd, ← hs_sum, add_sub_cancel_left]
    rw [hu_diff, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (NNReal.coe_nonneg ηHat) hn_pos.le), mul_pow]
    have hdecomp : ∑ j ∈ s, gradU (π j) wPrev (uInner j.castSucc) =
        (∑ j ∈ s, (gradU (π j) wPrev uPrev - gAvg)) +
          ((i : ℝ) • gAvg +
            ∑ j ∈ s, (gradU (π j) wPrev (uInner j.castSucc) - gradU (π j) wPrev uPrev)) := by
      calc ∑ j ∈ s, gradU (π j) wPrev (uInner j.castSucc)
          = ∑ j ∈ s, ((gradU (π j) wPrev uPrev - gAvg) +
              (gAvg + (gradU (π j) wPrev (uInner j.castSucc) - gradU (π j) wPrev uPrev))) :=
            Finset.sum_congr rfl fun _ _ ↦ by abel
        _ = _ := by
            simp_rw [Finset.sum_add_distrib, Finset.sum_const, hs_card, Nat.cast_smul_eq_nsmul]
    have ht1 : ‖∑ j ∈ s, (gradU (π j) wPrev uPrev - gAvg)‖ ^ 2 ≤
        (i : ℝ) * n * (Θu * ‖gAvg‖ ^ 2 + σu ^ 2) := by
      have hcs := norm_finset_sum_sq_le s (fun j : Fin n ↦ gradU (π j) wPrev uPrev - gAvg)
      rw [hs_card] at hcs
      have hsum_all : ∑ j ∈ s, ‖gradU (π j) wPrev uPrev - gAvg‖ ^ 2 ≤
          ∑ k : Fin n, ‖gradU k wPrev uPrev - gAvg‖ ^ 2 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ sq_nonneg _).trans_eq
          (Equiv.sum_comp π fun k ↦ ‖gradU k wPrev uPrev - gAvg‖ ^ 2)
      have hvar : ∑ k : Fin n, ‖gradU k wPrev uPrev - gAvg‖ ^ 2 ≤
          (n : ℝ) * (Θu * ‖gAvg‖ ^ 2 + σu ^ 2) := by
        have hv := mul_le_mul_of_nonneg_left (hNC.variance_u wPrev uPrev) hn_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hn0, one_mul] at hv
      exact hcs.trans ((mul_le_mul_of_nonneg_left (hsum_all.trans hvar)
        (Nat.cast_nonneg _)).trans_eq (by ring))
    have ht2 : ‖(i : ℝ) • gAvg‖ ^ 2 = (i : ℝ) ^ 2 * ‖gAvg‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _), mul_pow]
    have ht3 : ‖∑ j ∈ s, (gradU (π j) wPrev (uInner j.castSucc) -
          gradU (π j) wPrev uPrev)‖ ^ 2 ≤ (i : ℝ) * n * Lu ^ 2 * ΔHat := by
      have hcs := norm_finset_sum_sq_le s
        (fun j : Fin n ↦ gradU (π j) wPrev (uInner j.castSucc) - gradU (π j) wPrev uPrev)
      rw [hs_card] at hcs
      have hsum_u : ∑ j ∈ s, ‖gradU (π j) wPrev (uInner j.castSucc) -
            gradU (π j) wPrev uPrev‖ ^ 2 ≤ (n : ℝ) * Lu ^ 2 * ΔHat := by
        calc ∑ j ∈ s, ‖gradU (π j) wPrev (uInner j.castSucc) -
                gradU (π j) wPrev uPrev‖ ^ 2
            ≤ ∑ j ∈ s, (Lu * ‖uInner j.castSucc - uPrev‖) ^ 2 := Finset.sum_le_sum fun j _ ↦
              pow_le_pow_left₀ (norm_nonneg _)
                (hNC.gradU_lipschitz_u (π j) wPrev (uInner j.castSucc) uPrev) 2
          _ ≤ ∑ j : Fin n, (Lu * ‖uInner j.castSucc - uPrev‖) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ sq_nonneg _
          _ = Lu ^ 2 * ∑ j : Fin n, ‖uInner j.castSucc - uPrev‖ ^ 2 := by
              simp_rw [mul_pow, ← Finset.mul_sum]
          _ = (n : ℝ) * Lu ^ 2 * ΔHat := by
              dsimp only [ΔHat, uInner]; rw [alg2LowerDrift_apply]; field_simp [hn0]
      exact hcs.trans ((mul_le_mul_of_nonneg_left hsum_u (Nat.cast_nonneg _)).trans_eq (by ring))
    have htri3 : ‖∑ j ∈ s, gradU (π j) wPrev (uInner j.castSucc)‖ ^ 2 ≤
        (3 * (i : ℝ) * (n * Θu + i)) * ‖gAvg‖ ^ 2 +
          3 * (i : ℝ) * n * σu ^ 2 + 3 * (i : ℝ) * n * Lu ^ 2 * ΔHat := by
      rw [hdecomp]; exact (norm_add3_sq_le _ _ _).trans (by linarith [ht1, ht2, ht3])
    have hmul := mul_le_mul_of_nonneg_left htri3 (sq_nonneg ((ηHat : ℝ) / n))
    have halg : ((ηHat : ℝ) / n) ^ 2 *
        ((3 * (i : ℝ) * (n * Θu + i)) * ‖gAvg‖ ^ 2 +
          3 * (i : ℝ) * n * σu ^ 2 + 3 * (i : ℝ) * n * Lu ^ 2 * ΔHat) =
        ((3 * (i : ℝ) * (ηHat : ℝ) ^ 2 / n ^ 2) * (n * Θu + i)) * ‖gAvg‖ ^ 2 +
          (3 * (i : ℝ) * (ηHat : ℝ) ^ 2 / n) * σu ^ 2 +
          (3 * (i : ℝ) * Lu ^ 2 * (ηHat : ℝ) ^ 2 / n) * ΔHat := by field_simp [hn0]
    exact hmul.trans_eq halg
  have hsum_pts := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpoint i
  have hsum_i := sum_val_le_half_sq n
  have hsum_i2 := sum_val_sq_le_third_cube n
  have hsum_rw : ∑ i : Fin n,
        (((3 * (i : ℝ) * (ηHat : ℝ) ^ 2 / n ^ 2) * (n * Θu + i)) * ‖gAvg‖ ^ 2 +
          (3 * (i : ℝ) * (ηHat : ℝ) ^ 2 / n) * σu ^ 2 +
          (3 * (i : ℝ) * Lu ^ 2 * (ηHat : ℝ) ^ 2 / n) * ΔHat) =
      ((3 * n * Θu * (∑ i : Fin n, (i : ℝ)) + 3 * (∑ i : Fin n, (i : ℝ) ^ 2)) *
          (ηHat : ℝ) ^ 2 / n ^ 2) * ‖gAvg‖ ^ 2 +
        (3 * (∑ i : Fin n, (i : ℝ)) * (ηHat : ℝ) ^ 2 / n) * σu ^ 2 +
        (3 * (∑ i : Fin n, (i : ℝ)) * Lu ^ 2 * (ηHat : ℝ) ^ 2 / n) * ΔHat := by
    have hdist : ∑ x : Fin n, 3 * (x : ℝ) * (ηHat : ℝ) ^ 2 / n ^ 2 * (n * Θu + x) =
        (3 * n * Θu * ∑ x : Fin n, (x : ℝ) + 3 * ∑ x : Fin n, (x : ℝ) ^ 2) *
          (ηHat : ℝ) ^ 2 / n ^ 2 := by
      have hterm : ∀ x : Fin n, 3 * (x : ℝ) * (ηHat : ℝ) ^ 2 / n ^ 2 * (n * Θu + x) =
          (3 * n * Θu * (ηHat : ℝ) ^ 2 / n ^ 2) * (x : ℝ) +
            (3 * (ηHat : ℝ) ^ 2 / n ^ 2) * (x : ℝ) ^ 2 := fun _ ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div]
    rw [hdist]
  rw [hsum_rw] at hsum_pts
  have havg_bd : ΔHat ≤ ((3 * Θu + 2) / 2 * (ηHat : ℝ) ^ 2) * ‖gAvg‖ ^ 2 +
      (3 / 2 * (ηHat : ℝ) ^ 2) * σu ^ 2 + (3 / 2 * Lu ^ 2 * (ηHat : ℝ) ^ 2) * ΔHat := by
    have hΔ_def : ΔHat = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖uInner i.castSucc - uPrev‖ ^ 2 := by
      dsimp only [ΔHat, uInner]; rw [alg2LowerDrift_apply]
    have h1 : ΔHat ≤
        (n : ℝ)⁻¹ *
          (((3 * n * Θu * ((n : ℝ) ^ 2 / 2) + 3 * ((n : ℝ) ^ 3 / 3)) *
              (ηHat : ℝ) ^ 2 / n ^ 2) * ‖gAvg‖ ^ 2 +
            (3 * ((n : ℝ) ^ 2 / 2) * (ηHat : ℝ) ^ 2 / n) * σu ^ 2 +
            (3 * ((n : ℝ) ^ 2 / 2) * Lu ^ 2 * (ηHat : ℝ) ^ 2 / n) * ΔHat) := by
      conv_lhs => rw [hΔ_def]
      refine mul_le_mul_of_nonneg_left (hsum_pts.trans ?_) (inv_nonneg.mpr hn_pos.le)
      have hΘ : 0 ≤ Θu := hNC.thetaU_nonneg; gcongr
    have hrhs_eq : (n : ℝ)⁻¹ *
          (((3 * n * Θu * ((n : ℝ) ^ 2 / 2) + 3 * ((n : ℝ) ^ 3 / 3)) *
              (ηHat : ℝ) ^ 2 / n ^ 2) * ‖gAvg‖ ^ 2 +
            (3 * ((n : ℝ) ^ 2 / 2) * (ηHat : ℝ) ^ 2 / n) * σu ^ 2 +
            (3 * ((n : ℝ) ^ 2 / 2) * Lu ^ 2 * (ηHat : ℝ) ^ 2 / n) * ΔHat) =
        ((3 * Θu + 2) / 2 * (ηHat : ℝ) ^ 2) * ‖gAvg‖ ^ 2 +
          (3 / 2 * (ηHat : ℝ) ^ 2) * σu ^ 2 + (3 / 2 * Lu ^ 2 * (ηHat : ℝ) ^ 2) * ΔHat := by
      field_simp [hn0]
    exact h1.trans_eq hrhs_eq
  have hhalf : (3 / 2 * Lu ^ 2 * (ηHat : ℝ) ^ 2) * ΔHat ≤ (1 / 2 : ℝ) * ΔHat :=
    mul_le_mul_of_nonneg_right (by linarith) hΔ_nn
  linarith

/-- **Lemma C.10 (`le:SGM3_key_bounds_for_ut_2`, `\eqref{eq:SGM3_key_bounds_for_ut_2b}`)**:
$\|v_t - \nabla_u \mathcal{H}(\widetilde{w}_{t-1}, \widetilde{u}_{t-1})\|^2 \le L_u^2
\hat{\Delta}_t$. -/
theorem alg2GradUEst_sub_gradUAvg_sq_le {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu : ℝ}
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (ηHat : ℝ≥0) (wPrev : Euc p) (π : Equiv.Perm (Fin n)) (uPrev : Euc q) :
    ‖alg2GradUEst gradU ηHat wPrev π uPrev - gradUAvg gradU wPrev uPrev‖ ^ 2 ≤
      Lu ^ 2 * alg2LowerDrift gradU ηHat wPrev π uPrev := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr P.hn
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  set uInner := alg2LowerShufflingInner gradU ηHat wPrev π uPrev
  have havg_perm : gradUAvg gradU wPrev uPrev =
      ((n : ℝ)⁻¹) • ∑ i : Fin n, gradU (π i) wPrev uPrev := by
    rw [gradUAvg_apply]; congr 1; exact (Equiv.sum_comp π fun k ↦ gradU k wPrev uPrev).symm
  have hdiff : alg2GradUEst gradU ηHat wPrev π uPrev - gradUAvg gradU wPrev uPrev =
      ((n : ℝ)⁻¹) • ∑ i : Fin n,
        (gradU (π i) wPrev (uInner i.castSucc) - gradU (π i) wPrev uPrev) := by
    rw [alg2GradUEst_apply, havg_perm, ← smul_sub, ← Finset.sum_sub_distrib]
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn_pos.le), mul_pow]
  have hcs := norm_finset_sum_sq_le (Finset.univ : Finset (Fin n))
    (fun i : Fin n ↦ gradU (π i) wPrev (uInner i.castSucc) - gradU (π i) wPrev uPrev)
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  have hsum_lip : ∑ i : Fin n, ‖gradU (π i) wPrev (uInner i.castSucc) -
        gradU (π i) wPrev uPrev‖ ^ 2 ≤
      Lu ^ 2 * ∑ i : Fin n, ‖uInner i.castSucc - uPrev‖ ^ 2 := by
    calc ∑ i : Fin n, ‖gradU (π i) wPrev (uInner i.castSucc) -
            gradU (π i) wPrev uPrev‖ ^ 2
        ≤ ∑ i : Fin n, (Lu * ‖uInner i.castSucc - uPrev‖) ^ 2 := Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (norm_nonneg _)
            (hNC.gradU_lipschitz_u (π i) wPrev (uInner i.castSucc) uPrev) 2
      _ = Lu ^ 2 * ∑ i : Fin n, ‖uInner i.castSucc - uPrev‖ ^ 2 := by
          simp_rw [mul_pow, ← Finset.mul_sum]
  have hcomb := mul_le_mul_of_nonneg_left
    (hcs.trans (mul_le_mul_of_nonneg_left hsum_lip hn_pos.le)) (sq_nonneg (n : ℝ)⁻¹)
  exact hcomb.trans_eq (by rw [alg2LowerDrift_apply]; dsimp only [uInner]; field_simp [hn0])

/-- **Lemma C.11 (`le:GA_ut_shuffling`, `\eqref{eq:GA_ut_shuffling_bound1}`)**:
One-epoch proximal descent inequality on $\psi(\widetilde{w}_{t-1}, \cdot)$ for the lower-level
shuffling ascent scheme:
$$\psi(\widetilde{w}_{t-1}, \widetilde{u}_t) \le \psi(\widetilde{w}_{t-1}, \widetilde{u}_{t-1}) -
  \frac{\hat{\eta}[1 + (\mu_h + \mu_H)\hat{\eta} - L_u\hat{\eta}]}{2}
    \|\widehat{\mathcal{G}}_{\hat{\eta}}(\widetilde{w}_{t-1}, \widetilde{u}_{t-1})\|^2 -
  \frac{1 - L_u\hat{\eta}}{2\hat{\eta}}\|\widetilde{u}_t - \widetilde{u}_{t-1}\|^2 +
  \frac{\hat{\eta}}{2(1 + \mu_h\hat{\eta})}\|v_t -
    \nabla_u\mathcal{H}(\widetilde{w}_{t-1}, \widetilde{u}_{t-1})\|^2.$$ -/
theorem alg2LowerShufflingEpoch_psi_descent_le {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu μh : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hμh : IsStronglyConvexWith μh P.h) (hμh0 : 0 ≤ μh)
    {ηHat : ℝ≥0} (hηHat : 0 < ηHat) (wPrev : Euc p) (π : Equiv.Perm (Fin n))
    {uPrev : Euc q} (huPrev : P.h uPrev ≠ ⊤) :
    let uNext := P.alg2LowerShufflingEpoch gradU ηHat wPrev π uPrev
    let vt := alg2GradUEst gradU ηHat wPrev π uPrev
    P.h uNext ≠ ⊤ ∧
      P.psiLowerReal wPrev uNext ≤ P.psiLowerReal wPrev uPrev -
        ((ηHat : ℝ) * (1 + (μh + μH) * (ηHat : ℝ) - Lu * (ηHat : ℝ)) / 2) *
          ‖P.lowerGradMapping (gradUAvg gradU) ηHat wPrev uPrev‖ ^ 2 -
        ((1 - Lu * (ηHat : ℝ)) / (2 * (ηHat : ℝ))) * ‖uNext - uPrev‖ ^ 2 +
        ((ηHat : ℝ) / (2 * (1 + μh * (ηHat : ℝ)))) * ‖vt - gradUAvg gradU wPrev uPrev‖ ^ 2 := by
  intro uNext vt
  have hη_pos : (0 : ℝ) < (ηHat : ℝ) := NNReal.coe_pos.mpr hηHat
  have hη_ne : (ηHat : ℝ) ≠ 0 := hη_pos.ne'
  have hden_pos : 0 < 1 + μh * (ηHat : ℝ) := by positivity
  have hden_ne : 1 + μh * (ηHat : ℝ) ≠ 0 := hden_pos.ne'
  set un : Euc q := alg2LowerShufflingInner gradU ηHat wPrev π uPrev ⟨n, Nat.lt_succ_self n⟩
  set gU : Euc q := gradUAvg gradU wPrev uPrev
  set uHat : Euc q := proximalOp P.h ηHat (uPrev + (ηHat : ℝ) • gU)
  set gMapU : Euc q := P.lowerGradMapping (gradUAvg gradU) ηHat wPrev uPrev
  have huNext_def : uNext = proximalOp P.h ηHat un :=
    P.alg2LowerShufflingEpoch_apply gradU ηHat wPrev π uPrev
  have hsub_next : (ηHat : ℝ)⁻¹ • (un - uNext) ∈
      TauCeti.subdifferential (innerₗ (Euc q)) P.h uNext := by
    rw [huNext_def]
    exact smul_sub_proximalOp_mem_subdifferential P.hh.isProperPotential P.hh.convex_epigraph
      P.hh.lowerSemicontinuous hηHat un
  have hsub_hat : (ηHat : ℝ)⁻¹ • (uPrev + (ηHat : ℝ) • gU - uHat) ∈
      TauCeti.subdifferential (innerₗ (Euc q)) P.h uHat :=
    smul_sub_proximalOp_mem_subdifferential P.hh.isProperPotential P.hh.convex_epigraph
      P.hh.lowerSemicontinuous hηHat _
  have huNext_dom : P.h uNext ≠ ⊤ :=
    TauCeti.ne_top_of_mem_subdifferential (innerₗ (Euc q)) hsub_next
  have huHat_dom : P.h uHat ≠ ⊤ :=
    TauCeti.ne_top_of_mem_subdifferential (innerₗ (Euc q)) hsub_hat
  refine ⟨huNext_dom, ?_⟩
  have hG_norm : ‖uHat - uPrev‖ ^ 2 = (ηHat : ℝ) ^ 2 * ‖gMapU‖ ^ 2 := by
    have hG_eq : uHat - uPrev = -((ηHat : ℝ) • gMapU) := by
      dsimp only [gMapU, uHat, gU]
      rw [lowerGradMapping_apply, smul_smul, mul_inv_cancel₀ hη_ne, one_smul]; abel
    rw [hG_eq, norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le, mul_pow]
  have hh1 := toReal_add_inner_add_half_le_of_mem_subdifferential P.hh.ne_bot hμh hsub_hat huPrev
  have hin1 : ⟪(ηHat : ℝ)⁻¹ • (uPrev + (ηHat : ℝ) • gU - uHat), uPrev - uHat⟫ =
      -⟪gU, uHat - uPrev⟫ + (ηHat : ℝ)⁻¹ * ‖uHat - uPrev‖ ^ 2 := by
    have hvec : (ηHat : ℝ)⁻¹ • (uPrev + (ηHat : ℝ) • gU - uHat) =
        gU - (ηHat : ℝ)⁻¹ • (uHat - uPrev) := by
      rw [show uPrev + (ηHat : ℝ) • gU - uHat = (ηHat : ℝ) • gU - (uHat - uPrev) by abel,
        smul_sub, smul_smul, inv_mul_cancel₀ hη_ne, one_smul]
    rw [hvec, show uPrev - uHat = -(uHat - uPrev) by abel, inner_neg_right, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
  rw [hin1, norm_sub_rev uPrev uHat] at hh1
  have hsm_H := hNC.hasLipschitzGrad_neg_HAvg_u hA0 wPrev
  have hH1 := hsm_H.apply_le_add_inner_add_div_norm_sq uPrev uHat
  change -P.HAvg wPrev uHat ≤ -P.HAvg wPrev uPrev + ⟪-gU, uHat - uPrev⟫ +
    (Lu / 2) * ‖uHat - uPrev‖ ^ 2 at hH1
  rw [inner_neg_left] at hH1
  have hpsi1 : P.psiLowerReal wPrev uHat ≤ P.psiLowerReal wPrev uPrev -
      ((2 + μh * (ηHat : ℝ) - Lu * (ηHat : ℝ)) / (2 * (ηHat : ℝ))) * ‖uHat - uPrev‖ ^ 2 := by
    have hcoeff1 : (ηHat : ℝ)⁻¹ + μh / 2 - Lu / 2 =
        (2 + μh * (ηHat : ℝ) - Lu * (ηHat : ℝ)) / (2 * (ηHat : ℝ)) := by field_simp [hη_ne]
    simp only [psiLowerReal_apply]
    linarith [hh1, hH1, show ((ηHat : ℝ)⁻¹ + μh / 2 - Lu / 2) * ‖uHat - uPrev‖ ^ 2 =
      ((2 + μh * (ηHat : ℝ) - Lu * (ηHat : ℝ)) / (2 * (ηHat : ℝ))) * ‖uHat - uPrev‖ ^ 2 by
        rw [hcoeff1]]
  have hun_eq : un = uPrev + (ηHat : ℝ) • vt :=
    alg2LowerShufflingInner_last_eq_add_gradUEst gradU ηHat wPrev π uPrev
  have hh2 := toReal_add_inner_add_half_le_of_mem_subdifferential P.hh.ne_bot hμh hsub_next
    huHat_dom
  have hin2 : ⟪(ηHat : ℝ)⁻¹ • (un - uNext), uHat - uNext⟫ =
      -⟪vt, uNext - uHat⟫ + (1 / (2 * (ηHat : ℝ))) *
        (‖uNext - uPrev‖ ^ 2 + ‖uNext - uHat‖ ^ 2 - ‖uHat - uPrev‖ ^ 2) := by
    have hvec : (ηHat : ℝ)⁻¹ • (un - uNext) = vt - (ηHat : ℝ)⁻¹ • (uNext - uPrev) := by
      rw [hun_eq, show uPrev + (ηHat : ℝ) • vt - uNext =
        (ηHat : ℝ) • vt - (uNext - uPrev) by abel,
        smul_sub, smul_smul, inv_mul_cancel₀ hη_ne, one_smul]
    have hpar : 2 * ⟪uNext - uPrev, uNext - uHat⟫ =
        ‖uNext - uPrev‖ ^ 2 + ‖uNext - uHat‖ ^ 2 - ‖uHat - uPrev‖ ^ 2 := by
      rw [show uHat - uPrev = (uNext - uPrev) - (uNext - uHat) by abel]
      generalize uNext - uPrev = a, uNext - uHat = b
      rw [norm_sub_sq_real]; ring
    rw [hvec, show uHat - uNext = -(uNext - uHat) by abel, inner_neg_right, inner_sub_left,
      real_inner_smul_left]
    have hpar2 : (ηHat : ℝ)⁻¹ * ⟪uNext - uPrev, uNext - uHat⟫ =
        (1 / (2 * (ηHat : ℝ))) *
          (‖uNext - uPrev‖ ^ 2 + ‖uNext - uHat‖ ^ 2 - ‖uHat - uPrev‖ ^ 2) := by
      rw [← hpar]; field_simp [hη_ne]
    linarith [hpar2]
  rw [hin2, norm_sub_rev uHat uNext] at hh2
  have hH2a := hsm_H.apply_le_add_inner_add_div_norm_sq uPrev uNext
  change -P.HAvg wPrev uNext ≤ -P.HAvg wPrev uPrev + ⟪-gU, uNext - uPrev⟫ +
    (Lu / 2) * ‖uNext - uPrev‖ ^ 2 at hH2a
  rw [inner_neg_left] at hH2a
  have hsc_H : StrongConvexOn univ μH (fun z ↦ -P.HAvg wPrev z) :=
    UniformConcaveOn.neg (hNC.strongConcave_HAvg_u wPrev)
  have hd_H : HasFDerivAt (fun z ↦ -P.HAvg wPrev z) (innerSL ℝ (-gU)) uPrev :=
    (hA0.hasFDerivAt_HAvg_u P wPrev uPrev).neg.congr_fderiv (by ext; simp [gU])
  have hH2b := hsc_H.add_inner_add_half_le_of_hasFDerivAt
    (g := fun z ↦ -gradUAvg gradU wPrev z) hd_H uHat
  change -P.HAvg wPrev uPrev + ⟪-gU, uHat - uPrev⟫ + (μH / 2) * ‖uHat - uPrev‖ ^ 2 ≤
    -P.HAvg wPrev uHat at hH2b
  rw [inner_neg_left] at hH2b
  have hyoung_v : ⟪vt - gU, uNext - uHat⟫ ≤
      ((ηHat : ℝ) / (2 * (1 + μh * (ηHat : ℝ)))) * ‖vt - gU‖ ^ 2 +
        ((1 + μh * (ηHat : ℝ)) / (2 * (ηHat : ℝ))) * ‖uNext - uHat‖ ^ 2 := by
    have hcs := real_inner_le_norm (vt - gU) (uNext - uHat)
    have hsq : 0 ≤ ((ηHat : ℝ) * ‖vt - gU‖ - (1 + μh * (ηHat : ℝ)) * ‖uNext - uHat‖) ^ 2 /
        (2 * (ηHat : ℝ) * (1 + μh * (ηHat : ℝ))) := div_nonneg (sq_nonneg _) (by positivity)
    have hid : ((ηHat : ℝ) * ‖vt - gU‖ - (1 + μh * (ηHat : ℝ)) * ‖uNext - uHat‖) ^ 2 /
        (2 * (ηHat : ℝ) * (1 + μh * (ηHat : ℝ))) =
        ((ηHat : ℝ) / (2 * (1 + μh * (ηHat : ℝ)))) * ‖vt - gU‖ ^ 2 +
          ((1 + μh * (ηHat : ℝ)) / (2 * (ηHat : ℝ))) * ‖uNext - uHat‖ ^ 2 -
          ‖vt - gU‖ * ‖uNext - uHat‖ := by field_simp [hη_ne, hden_ne]; ring
    linarith
  have hin_u : ⟪vt, uNext - uHat⟫ - ⟪gU, uNext - uPrev⟫ + ⟪gU, uHat - uPrev⟫ =
      ⟪vt - gU, uNext - uHat⟫ := by
    rw [inner_sub_left]
    have hsub_u : ⟪gU, uNext - uPrev⟫ - ⟪gU, uHat - uPrev⟫ = ⟪gU, uNext - uHat⟫ := by
      rw [← inner_sub_right]; congr 1; abel
    linarith
  have hpsi2 : P.psiLowerReal wPrev uNext ≤ P.psiLowerReal wPrev uHat +
      ((ηHat : ℝ) / (2 * (1 + μh * (ηHat : ℝ)))) * ‖vt - gU‖ ^ 2 -
      ((1 - Lu * (ηHat : ℝ)) / (2 * (ηHat : ℝ))) * ‖uNext - uPrev‖ ^ 2 +
      ((1 - μH * (ηHat : ℝ)) / (2 * (ηHat : ℝ))) * ‖uHat - uPrev‖ ^ 2 := by
    have hc_unext : (1 / (2 * (ηHat : ℝ)) - Lu / 2) * ‖uNext - uPrev‖ ^ 2 =
        ((1 - Lu * (ηHat : ℝ)) / (2 * (ηHat : ℝ))) * ‖uNext - uPrev‖ ^ 2 := by
      field_simp [hη_ne]
    have hc_uhat : (1 / (2 * (ηHat : ℝ)) - μH / 2) * ‖uHat - uPrev‖ ^ 2 =
        ((1 - μH * (ηHat : ℝ)) / (2 * (ηHat : ℝ))) * ‖uHat - uPrev‖ ^ 2 := by
      field_simp [hη_ne]
    have hc_mid : (1 / (2 * (ηHat : ℝ)) + μh / 2) * ‖uNext - uHat‖ ^ 2 =
        ((1 + μh * (ηHat : ℝ)) / (2 * (ηHat : ℝ))) * ‖uNext - uHat‖ ^ 2 := by
      field_simp [hη_ne]
    simp only [psiLowerReal_apply]
    linarith [hh2, hH2a, hH2b, hyoung_v, hin_u, hc_unext, hc_uhat, hc_mid]
  have hG_coeff : (((2 + μh * (ηHat : ℝ) - Lu * (ηHat : ℝ)) / (2 * (ηHat : ℝ))) -
        ((1 - μH * (ηHat : ℝ)) / (2 * (ηHat : ℝ)))) * ‖uHat - uPrev‖ ^ 2 =
      ((ηHat : ℝ) * (1 + (μh + μH) * (ηHat : ℝ) - Lu * (ηHat : ℝ)) / 2) * ‖gMapU‖ ^ 2 := by
    rw [hG_norm]; field_simp [hη_ne]; ring
  dsimp only [gU, gMapU] at hpsi1 hpsi2 hG_coeff
  linarith

/-! ### Potential descent bounds (`le:SGM3_bounding_V` & `le:SGM3_full_shuffling_V_bound1`) -/

/-- **Lemma C.12 (`le:SGM3_bounding_V`, `\eqref{eq:SGM3_bounding_V}`)**:
One-epoch difference bound on the potential $\mathcal{V}_\lambda(\widetilde{w}_t,
\widetilde{u}_t)$. -/
theorem potentialV_step_bound {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu μh Lf lam psi0Star : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hμh : IsStronglyConvexWith μh P.h) (hμh0 : 0 ≤ μh) (hpos : 0 < μH + μh)
    (hA5 : P.AssumptionA5 Lf) (hlam : -1 ≤ lam)
    {η ηHat : ℝ≥0} (hη : 0 < η) (hηHat : 0 < ηHat)
    (π : Equiv.Perm (Fin n)) (πHat : Equiv.Perm (Fin n))
    {wPrev : Euc p} {uPrev : Euc q} (hwPrev : P.f wPrev ≠ ⊤) (huPrev : P.h uPrev ≠ ⊤) :
    let LPhi0 : ℝ := (1 + Lu / (μH + μh)) * Lw
    let uNext := P.alg2LowerShufflingEpoch gradU ηHat wPrev π uPrev
    let wNext := P.alg2UpperShufflingEpoch gradW η uNext πHat wPrev
    let gt := alg2GradWEst gradW η uNext πHat wPrev
    let vt := alg2GradUEst gradU ηHat wPrev π uPrev
    P.f wNext ≠ ⊤ ∧ P.h uNext ≠ ⊤ ∧
      P.potentialV lam psi0Star wNext uNext - P.potentialV lam psi0Star wPrev uPrev ≤
        -((lam - 2 - ((1 + lam) * LPhi0 + Lw + Lf) * (η : ℝ)) / (2 * (η : ℝ))) *
            ‖wNext - wPrev‖ ^ 2 -
          ((1 - Lu * (ηHat : ℝ)) / (2 * (ηHat : ℝ))) * ‖uNext - uPrev‖ ^ 2 -
          ((lam + 1) * (η : ℝ) * (1 - 2 * LPhi0 * (η : ℝ)) / 2) *
            ‖P.gradMapping (P.gradPhi0 gradW) η wPrev‖ ^ 2 -
          ((ηHat : ℝ) * (1 + (μh + μH) * (ηHat : ℝ) - Lu * (ηHat : ℝ)) / 2) *
            ‖P.lowerGradMapping (gradUAvg gradU) ηHat wPrev uPrev‖ ^ 2 +
          ((lam + 1) * (η : ℝ) / 2) * ‖gt - P.gradPhi0 gradW wPrev‖ ^ 2 +
          ((η : ℝ) / 2) * ‖gt - gradWAvg gradW wPrev uNext‖ ^ 2 +
          ((ηHat : ℝ) / (2 * (1 + μh * (ηHat : ℝ)))) *
            ‖vt - gradUAvg gradU wPrev uPrev‖ ^ 2 := by
  intro LPhi0 uNext wNext gt vt
  obtain ⟨huNext_dom, hpsi⟩ := P.alg2LowerShufflingEpoch_psi_descent_le hA0 hNC hμh hμh0 hηHat
    wPrev π huPrev
  obtain ⟨hwNext_dom, hPsi0⟩ := P.alg2UpperShufflingEpoch_descent_le hA0 hNC hμh hpos hη uNext
    πHat hwPrev
  obtain ⟨_, hLag⟩ := P.lagrangianReal_upperStep_le hA0 hNC hA5 hη uNext πHat hwPrev
  refine ⟨hwNext_dom, huNext_dom, ?_⟩
  rw [P.potentialV_sub_eq lam psi0Star wNext wPrev uNext uPrev]
  have hη_ne : (η : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hη).ne'
  have hlam_nn : 0 ≤ lam + 1 := by linarith
  have hPsi_mul := mul_le_mul_of_nonneg_left
    (show (P.Phi0Real wNext + (P.f wNext).toReal) - (P.Phi0Real wPrev + (P.f wPrev).toReal) ≤
        -((1 - LPhi0 * (η : ℝ)) / (2 * (η : ℝ))) * ‖wNext - wPrev‖ ^ 2 -
          ((η : ℝ) * (1 - 2 * LPhi0 * (η : ℝ)) / 2) *
            ‖P.gradMapping (P.gradPhi0 gradW) η wPrev‖ ^ 2 +
          ((η : ℝ) / 2) * ‖gt - P.gradPhi0 gradW wPrev‖ ^ 2 by
      dsimp only [LPhi0, wNext, gt] at hPsi0 ⊢; linarith)
    hlam_nn
  have hLag_sub : P.lagrangianReal wPrev uNext - P.lagrangianReal wNext uNext ≤
      ((η : ℝ) / 2) * ‖gt - gradWAvg gradW wPrev uNext‖ ^ 2 +
        ((3 + (Lf + Lw) * (η : ℝ)) / (2 * (η : ℝ))) * ‖wNext - wPrev‖ ^ 2 := by
    dsimp only [wNext, gt] at hLag ⊢; linarith
  have hpsi_sub : P.psiLowerReal wPrev uNext - P.psiLowerReal wPrev uPrev ≤
      -((ηHat : ℝ) * (1 + (μh + μH) * (ηHat : ℝ) - Lu * (ηHat : ℝ)) / 2) *
          ‖P.lowerGradMapping (gradUAvg gradU) ηHat wPrev uPrev‖ ^ 2 -
        ((1 - Lu * (ηHat : ℝ)) / (2 * (ηHat : ℝ))) * ‖uNext - uPrev‖ ^ 2 +
        ((ηHat : ℝ) / (2 * (1 + μh * (ηHat : ℝ)))) *
          ‖vt - gradUAvg gradU wPrev uPrev‖ ^ 2 := by
    dsimp only [uNext, vt] at hpsi ⊢; linarith
  have hw_coeff : (lam + 1) * (-((1 - LPhi0 * (η : ℝ)) / (2 * (η : ℝ))) * ‖wNext - wPrev‖ ^ 2) +
      ((3 + (Lf + Lw) * (η : ℝ)) / (2 * (η : ℝ))) * ‖wNext - wPrev‖ ^ 2 =
      -((lam - 2 - ((1 + lam) * LPhi0 + Lw + Lf) * (η : ℝ)) / (2 * (η : ℝ))) *
        ‖wNext - wPrev‖ ^ 2 := by field_simp [hη_ne]; ring
  have hg_coeff : (lam + 1) * (-((η : ℝ) * (1 - 2 * LPhi0 * (η : ℝ)) / 2) *
        ‖P.gradMapping (P.gradPhi0 gradW) η wPrev‖ ^ 2) =
      -((lam + 1) * (η : ℝ) * (1 - 2 * LPhi0 * (η : ℝ)) / 2) *
        ‖P.gradMapping (P.gradPhi0 gradW) η wPrev‖ ^ 2 := by ring
  have hgt_coeff : (lam + 1) * (((η : ℝ) / 2) * ‖gt - P.gradPhi0 gradW wPrev‖ ^ 2) =
      ((lam + 1) * (η : ℝ) / 2) * ‖gt - P.gradPhi0 gradW wPrev‖ ^ 2 := by ring
  linarith

/-- **Lemma C.13 (`le:SGM3_full_shuffling_V_bound1`, `\eqref{eq:SGM3_full_shuffling_V_bound2}`,
with sharp $\frac{3 C_1 \eta}{\mu_\psi}$ and $1 - (L_u + 3 C_1 \eta)\hat{\eta}$ repairs)**:
Complete one-epoch potential descent bound under `AssumptionA3`, `AssumptionA4`, and
`AssumptionA5`. -/
theorem potentialV_full_shuffling_bound {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q}
    {μH Lw Lu Θw σw Θu σu μh Lf lam Λ₀ Λ₁ ΛHat₀ ΛHat₁ psi0Star : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hμh : IsStronglyConvexWith μh P.h) (hμh0 : 0 ≤ μh) (hpos : 0 < μH + μh)
    (hA5 : P.AssumptionA5 Lf) (hlam : -1 ≤ lam)
    {η ηHat : ℝ≥0} (hη : 0 < η) (hηHat : 0 < ηHat)
    (hLw_step : 3 * Lw ^ 2 * (η : ℝ) ^ 2 ≤ 1)
    (hLu_step : 3 * Lu ^ 2 * (ηHat : ℝ) ^ 2 ≤ 1)
    (hηHat_ub : (Lu + μH) * (ηHat : ℝ) ≤ 2)
    (hA3 : P.AssumptionA3 (P.gradPhi0 gradW) η Λ₀ Λ₁)
    (hA4 : P.AssumptionA4 (gradUAvg gradU) ηHat ΛHat₀ ΛHat₁)
    (hC2_nn : 0 ≤ 1 - (Lu - (μH + μh)) * (ηHat : ℝ) -
      ΛHat₀ * Lu ^ 2 * (3 * Θu + 2) * (ηHat : ℝ) ^ 2 / (1 + μh * (ηHat : ℝ)) -
      3 * (Lu ^ 2 * (lam + 1 + 4 * (lam + 2) * Lw ^ 2 * (η : ℝ) ^ 2)) *
        (η : ℝ) * (ηHat : ℝ))
    (π : Equiv.Perm (Fin n)) (πHat : Equiv.Perm (Fin n))
    {wPrev : Euc p} {uPrev : Euc q} (hwPrev : P.f wPrev ≠ ⊤) (huPrev : P.h uPrev ≠ ⊤) :
    let μψ : ℝ := μH + μh
    let LPhi0 : ℝ := (1 + Lu / μψ) * Lw
    let uNext := P.alg2LowerShufflingEpoch gradU ηHat wPrev π uPrev
    let wNext := P.alg2UpperShufflingEpoch gradW η uNext πHat wPrev
    let uHat := P.alg2LowerGDStep gradU ηHat wPrev uPrev
    let C₀ : ℝ := lam - 2 - ((1 + lam) * LPhi0 + Lw + Lf) * (η : ℝ)
    let C₁ : ℝ := Lu ^ 2 * (lam + 1 + 4 * (lam + 2) * Lw ^ 2 * (η : ℝ) ^ 2)
    let C₂ : ℝ := 1 - (Lu - μψ) * (ηHat : ℝ) -
      ΛHat₀ * Lu ^ 2 * (3 * Θu + 2) * (ηHat : ℝ) ^ 2 / (1 + μh * (ηHat : ℝ)) -
      3 * C₁ * (η : ℝ) * (ηHat : ℝ)
    let C₃ : ℝ := (lam + 1) * (1 - 2 * LPhi0 * (η : ℝ)) -
      2 * Λ₀ * (lam + 2) * Lw ^ 2 * (3 * Θw + 1) * (η : ℝ) ^ 2
    let C₄ : ℝ := (lam + 2) * Lw ^ 2 * (3 * σw ^ 2 + Λ₁ * (3 * Θw + 1))
    let C₅ : ℝ := (ΛHat₀ * 0 + ΛHat₁ * Lu ^ 2 * (3 * Θu + 2) + 3 * Lu ^ 2 * σu ^ 2) /
      (2 * (1 + μh * (ηHat : ℝ)))
    P.f wNext ≠ ⊤ ∧ P.h uNext ≠ ⊤ ∧
      P.potentialV lam psi0Star wNext uNext - P.potentialV lam psi0Star wPrev uPrev ≤
        -(C₀ / (2 * (η : ℝ))) * ‖wNext - wPrev‖ ^ 2 -
          ((1 - (Lu + 3 * C₁ * (η : ℝ)) * (ηHat : ℝ)) / (2 * (ηHat : ℝ))) *
            ‖uNext - uPrev‖ ^ 2 -
          (C₃ * (η : ℝ) / 2) * ‖P.gradMapping (P.gradPhi0 gradW) η wPrev‖ ^ 2 -
          (μψ * C₂ * (ηHat : ℝ) - 3 * C₁ * (η : ℝ) / μψ) *
            (P.psiLowerReal wPrev uHat - P.psiLowerReal wPrev (P.u0Star wPrev)) +
          C₄ * (η : ℝ) ^ 3 + C₅ * (ηHat : ℝ) ^ 3 := by
  intro μψ LPhi0 uNext wNext uHat C₀ C₁ C₂ C₃ C₄ C₅
  obtain ⟨hwNext, huNext, hV⟩ := P.potentialV_step_bound (psi0Star := psi0Star) hA0 hNC hμh
    hμh0 hpos hA5 hlam hη hηHat π πHat hwPrev huPrev
  refine ⟨hwNext, huNext, ?_⟩
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.mpr hη
  have hηHat_pos : (0 : ℝ) < (ηHat : ℝ) := NNReal.coe_pos.mpr hηHat
  have hηHat_ne : (ηHat : ℝ) ≠ 0 := hηHat_pos.ne'
  have hμψ_ne : μψ ≠ 0 := hpos.ne'
  have hLw0 := hNC.Lw_nonneg
  have hLu0 := hNC.Lu_nonneg
  have hμH0 := hNC.muH_nonneg
  have hΘw0 := hNC.thetaW_nonneg
  have hΘu0 := hNC.thetaU_nonneg
  have hdr_w := P.alg2UpperDrift_le hNC hLw_step uNext πHat wPrev
  have hgt_phi := (P.alg2GradWEst_sub_gradPhi0_sq_le hNC η uNext πHat wPrev).trans
    (add_le_add (mul_le_mul_of_nonneg_left hdr_w (sq_nonneg Lw)) le_rfl)
  have hgt_avg := (P.alg2GradWEst_sub_gradWAvg_sq_le hNC η uNext πHat wPrev).trans
    (mul_le_mul_of_nonneg_left hdr_w (sq_nonneg Lw))
  have hdr_u := P.alg2LowerDrift_le hNC hLu_step wPrev π uPrev
  have hvt_avg := (P.alg2GradUEst_sub_gradUAvg_sq_le hNC ηHat wPrev π uPrev).trans
    (mul_le_mul_of_nonneg_left hdr_u (sq_nonneg Lu))
  have hvt_A4 : ‖alg2GradUEst gradU ηHat wPrev π uPrev - gradUAvg gradU wPrev uPrev‖ ^ 2 ≤
      ΛHat₀ * Lu ^ 2 * (3 * Θu + 2) * (ηHat : ℝ) ^ 2 *
          ‖P.lowerGradMapping (gradUAvg gradU) ηHat wPrev uPrev‖ ^ 2 +
        (ΛHat₁ * Lu ^ 2 * (3 * Θu + 2) + 3 * Lu ^ 2 * σu ^ 2) * (ηHat : ℝ) ^ 2 := by
    have hbd := mul_le_mul_of_nonneg_left (hA4.bound wPrev uPrev hwPrev huPrev)
      (show 0 ≤ Lu ^ 2 * (3 * Θu + 2) * (ηHat : ℝ) ^ 2 by positivity)
    linarith
  have hlam1_nn : 0 ≤ lam + 1 := by linarith
  have hlam2_nn : 0 ≤ lam + 2 := by linarith
  have hw_err : ((lam + 1) * (η : ℝ) / 2) *
        ‖alg2GradWEst gradW η uNext πHat wPrev - P.gradPhi0 gradW wPrev‖ ^ 2 +
      ((η : ℝ) / 2) * ‖alg2GradWEst gradW η uNext πHat wPrev - gradWAvg gradW wPrev uNext‖ ^ 2 ≤
      (C₁ * (η : ℝ) / 2) * ‖uNext - P.u0Star wPrev‖ ^ 2 +
        (lam + 2) * Lw ^ 2 * (3 * Θw + 1) * (η : ℝ) ^ 3 * ‖P.gradPhi0 gradW wPrev‖ ^ 2 +
        3 * (lam + 2) * Lw ^ 2 * σw ^ 2 * (η : ℝ) ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_left hgt_phi (show 0 ≤ (lam + 1) * (η : ℝ) / 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hgt_avg (show 0 ≤ (η : ℝ) / 2 by positivity)
    dsimp only [C₁]
    linarith
  have hA3_mul : (lam + 2) * Lw ^ 2 * (3 * Θw + 1) * (η : ℝ) ^ 3 *
        ‖P.gradPhi0 gradW wPrev‖ ^ 2 ≤
      Λ₀ * (lam + 2) * Lw ^ 2 * (3 * Θw + 1) * (η : ℝ) ^ 3 *
          ‖P.gradMapping (P.gradPhi0 gradW) η wPrev‖ ^ 2 +
        Λ₁ * (lam + 2) * Lw ^ 2 * (3 * Θw + 1) * (η : ℝ) ^ 3 := by
    have hm := mul_le_mul_of_nonneg_left (hA3.bound wPrev hwPrev)
      (show 0 ≤ (lam + 2) * Lw ^ 2 * (3 * Θw + 1) * (η : ℝ) ^ 3 by positivity)
    linarith
  have hu_err : ((ηHat : ℝ) / (2 * (1 + μh * (ηHat : ℝ)))) *
        ‖alg2GradUEst gradU ηHat wPrev π uPrev - gradUAvg gradU wPrev uPrev‖ ^ 2 ≤
      ((ηHat : ℝ) * (ΛHat₀ * Lu ^ 2 * (3 * Θu + 2) * (ηHat : ℝ) ^ 2 /
          (1 + μh * (ηHat : ℝ))) / 2) *
          ‖P.lowerGradMapping (gradUAvg gradU) ηHat wPrev uPrev‖ ^ 2 +
        C₅ * (ηHat : ℝ) ^ 3 := by
    have hden_ne : 1 + μh * (ηHat : ℝ) ≠ 0 := by positivity
    have hm := mul_le_mul_of_nonneg_left hvt_A4
      (show 0 ≤ (ηHat : ℝ) / (2 * (1 + μh * (ηHat : ℝ))) by positivity)
    have hrhs : ((ηHat : ℝ) / (2 * (1 + μh * (ηHat : ℝ)))) *
        (ΛHat₀ * Lu ^ 2 * (3 * Θu + 2) * (ηHat : ℝ) ^ 2 *
            ‖P.lowerGradMapping (gradUAvg gradU) ηHat wPrev uPrev‖ ^ 2 +
          (ΛHat₁ * Lu ^ 2 * (3 * Θu + 2) + 3 * Lu ^ 2 * σu ^ 2) * (ηHat : ℝ) ^ 2) =
        ((ηHat : ℝ) * (ΛHat₀ * Lu ^ 2 * (3 * Θu + 2) * (ηHat : ℝ) ^ 2 /
            (1 + μh * (ηHat : ℝ))) / 2) *
            ‖P.lowerGradMapping (gradUAvg gradU) ηHat wPrev uPrev‖ ^ 2 +
          C₅ * (ηHat : ℝ) ^ 3 := by
      dsimp only [C₅]; field_simp [hden_ne]; ring
    exact hm.trans_eq hrhs
  have huHat_dom : P.h uHat ≠ ⊤ := by
    dsimp only [uHat]; rw [alg2LowerGDStep_apply]
    exact apply_proximalOp_ne_top P.hh.isProperPotential P.hh.convex_epigraph
      P.hh.lowerSemicontinuous hηHat _
  have hqg := P.psiLowerReal_quadratic_growth hA0 hNC hμh hpos wPrev huHat_dom
  have huHat_star : ‖uHat - P.u0Star wPrev‖ ^ 2 ≤
      (2 / μψ) * (P.psiLowerReal wPrev uHat - P.psiLowerReal wPrev (P.u0Star wPrev)) := by
    have hm := mul_le_mul_of_nonneg_left hqg (show 0 ≤ 2 / μψ by dsimp only [μψ]; positivity)
    have hL : (2 / μψ) * ((μH + μh) / 2 * ‖uHat - P.u0Star wPrev‖ ^ 2) =
        ‖uHat - P.u0Star wPrev‖ ^ 2 := by dsimp only [μψ] at hμψ_ne ⊢; field_simp [hμψ_ne]
    rwa [hL] at hm
  have huPrev_hat : ‖uPrev - uHat‖ ^ 2 =
      (ηHat : ℝ) ^ 2 * ‖P.lowerGradMapping (gradUAvg gradU) ηHat wPrev uPrev‖ ^ 2 := by
    dsimp only [uHat]
    rw [alg2LowerGDStep_apply]
    have heq : uPrev - proximalOp P.h ηHat (uPrev + (ηHat : ℝ) • gradUAvg gradU wPrev uPrev) =
        (ηHat : ℝ) • P.lowerGradMapping (gradUAvg gradU) ηHat wPrev uPrev := by
      rw [lowerGradMapping_apply, smul_smul, mul_inv_cancel₀ hηHat_ne, one_smul]
    rw [heq, norm_smul, Real.norm_of_nonneg hηHat_pos.le, mul_pow]
  have htri_u : ‖uNext - P.u0Star wPrev‖ ^ 2 ≤
      3 * ‖uNext - uPrev‖ ^ 2 +
        3 * (ηHat : ℝ) ^ 2 * ‖P.lowerGradMapping (gradUAvg gradU) ηHat wPrev uPrev‖ ^ 2 +
        (6 / μψ) * (P.psiLowerReal wPrev uHat - P.psiLowerReal wPrev (P.u0Star wPrev)) := by
    have hsplit : uNext - P.u0Star wPrev =
        (uNext - uPrev) + ((uPrev - uHat) + (uHat - P.u0Star wPrev)) := by abel
    have h3 := norm_add3_sq_le (uNext - uPrev) (uPrev - uHat) (uHat - P.u0Star wPrev)
    rw [← hsplit, huPrev_hat] at h3
    have h3_star := mul_le_mul_of_nonneg_left huHat_star (by norm_num : (0 : ℝ) ≤ 3)
    linarith [show 3 * ((2 / μψ) *
        (P.psiLowerReal wPrev uHat - P.psiLowerReal wPrev (P.u0Star wPrev))) =
      (6 / μψ) * (P.psiLowerReal wPrev uHat - P.psiLowerReal wPrev (P.u0Star wPrev)) by ring]
  have hC1_nn : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC1_mul := mul_le_mul_of_nonneg_left htri_u (show 0 ≤ C₁ * (η : ℝ) / 2 by positivity)
  have hpl_u := P.psiLowerReal_prox_sub_le hA0 hNC hμh hpos hηHat hηHat_ub wPrev uPrev
  have hpl_u2 : 2 * μψ * (P.psiLowerReal wPrev uHat - P.psiLowerReal wPrev (P.u0Star wPrev)) ≤
      ‖P.lowerGradMapping (gradUAvg gradU) ηHat wPrev uPrev‖ ^ 2 := by
    have hdrop : (1 - 2 * Lu * μH * (ηHat : ℝ) / (Lu + μH)) *
        ‖P.lowerGradMapping (gradUAvg gradU) ηHat wPrev uPrev‖ ^ 2 ≤
        1 * ‖P.lowerGradMapping (gradUAvg gradU) ηHat wPrev uPrev‖ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (sub_le_self 1 (by positivity)) (sq_nonneg _)
    dsimp only [μψ, uHat] at hpl_u ⊢
    linarith
  have hC2_nn' : 0 ≤ C₂ := hC2_nn
  have hC2_pl := mul_le_mul_of_nonneg_left hpl_u2 (show 0 ≤ C₂ * (ηHat : ℝ) / 2 by positivity)
  have halg_unext : -((1 - Lu * (ηHat : ℝ)) / (2 * (ηHat : ℝ))) * ‖uNext - uPrev‖ ^ 2 +
      (C₁ * (η : ℝ) / 2) * (3 * ‖uNext - uPrev‖ ^ 2) =
      -((1 - (Lu + 3 * C₁ * (η : ℝ)) * (ηHat : ℝ)) / (2 * (ηHat : ℝ))) *
        ‖uNext - uPrev‖ ^ 2 := by field_simp [hηHat_ne]; ring
  have halg_psi : (C₁ * (η : ℝ) / 2) *
      ((6 / μψ) * (P.psiLowerReal wPrev uHat - P.psiLowerReal wPrev (P.u0Star wPrev))) -
      (C₂ * (ηHat : ℝ) / 2) *
        (2 * μψ * (P.psiLowerReal wPrev uHat - P.psiLowerReal wPrev (P.u0Star wPrev))) =
      -(μψ * C₂ * (ηHat : ℝ) - 3 * C₁ * (η : ℝ) / μψ) *
        (P.psiLowerReal wPrev uHat - P.psiLowerReal wPrev (P.u0Star wPrev)) := by
    field_simp [hμψ_ne]; ring
  have halg_Ghat : -((ηHat : ℝ) * (1 + (μh + μH) * (ηHat : ℝ) - Lu * (ηHat : ℝ)) / 2) *
        ‖P.lowerGradMapping (gradUAvg gradU) ηHat wPrev uPrev‖ ^ 2 +
      ((ηHat : ℝ) * (ΛHat₀ * Lu ^ 2 * (3 * Θu + 2) * (ηHat : ℝ) ^ 2 /
          (1 + μh * (ηHat : ℝ))) / 2) *
        ‖P.lowerGradMapping (gradUAvg gradU) ηHat wPrev uPrev‖ ^ 2 +
      (C₁ * (η : ℝ) / 2) *
        (3 * (ηHat : ℝ) ^ 2 * ‖P.lowerGradMapping (gradUAvg gradU) ηHat wPrev uPrev‖ ^ 2) =
      -(C₂ * (ηHat : ℝ) / 2) *
        ‖P.lowerGradMapping (gradUAvg gradU) ηHat wPrev uPrev‖ ^ 2 := by
    dsimp only [C₂, μψ]; ring
  dsimp only [C₀, C₃, C₄, LPhi0, uNext, wNext] at hV hw_err hA3_mul hu_err hC1_mul
  dsimp only [C₀, C₃, C₄, LPhi0, uNext, wNext] at halg_unext halg_psi halg_Ghat ⊢
  linarith only [hV, hw_err, hA3_mul, hu_err, hC1_mul, hC2_pl, halg_unext, halg_psi, halg_Ghat]

/-! ### Single-epoch ($S = 1$) convergence (`th:SGM3_full_shuffling_convergence1`,
`th:SGM2_full_shuffling_main_result3`) -/

/-- **Theorem C.3 (`th:SGM3_full_shuffling_convergence1`,
`\eqref{SGM3_full_shuffling_convergence1_bound}`, with sharp $\hat{\eta} = 60\kappa^2 \eta$
coupling)**:
Explicit convergence bound for the **single-epoch ($S = 1$) full-shuffling variant** of
Algorithm 2. -/
theorem alg2OneEpoch_convergence_supp {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q}
    {μH Lw Lu Θw σw Θu σu μh Mh Lf Λ₀ Λ₁ ΛHat₀ ΛHat₁ psi0Star : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hA2 : P.AssumptionA2 μh Mh)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hpos : 0 < μH + μh) (hμLu : μH ≤ Lu)
    (hA5 : P.AssumptionA5 Lf)
    (hPsi0_lb : ∀ z : Euc p, (psi0Star : EReal) ≤ P.Psi0 z)
    {η ηHat : ℝ≥0} (hη : 0 < η)
    (hηHat_eq : (ηHat : ℝ) = 60 * (Lu / (μH + μh)) ^ 2 * (η : ℝ))
    (hLu_pos : 0 < Lu)
    (hA3 : P.AssumptionA3 (P.gradPhi0 gradW) η Λ₀ Λ₁)
    (hA4 : P.AssumptionA4 (gradUAvg gradU) ηHat ΛHat₀ ΛHat₁)
    (hη_1 : (4 * ((1 + Lu / (μH + μh)) * Lw) + Lw + Lf) * (η : ℝ) ≤ 1)
    (hη_2 : Real.sqrt (10 * Λ₀ * Lw ^ 2 * (3 * Θw + 1)) * (η : ℝ) ≤ 1)
    (hη_3 : 240 * (Lu / (μH + μh)) ^ 2 * Lu * (η : ℝ) ≤ 1)
    (hη_4 : 60 * (Lu / (μH + μh)) * Lu * (η : ℝ) ≤ 1)
    (hη_5 : 120 * Real.sqrt (ΛHat₀ * (3 * Θu + 2)) * (Lu / (μH + μh)) ^ 2 * Lu * (η : ℝ) ≤ 1)
    {init : Euc p × Euc q} (hw0 : P.f init.1 ≠ ⊤) (hu0 : P.h init.2 ≠ ⊤)
    (πLow : ℕ → Fin 1 → Equiv.Perm (Fin n))
    (πHats : ℕ → Equiv.Perm (Fin n)) (T : ℕ) :
    let Cw : ℝ := 5 * Lw ^ 2 * (Λ₁ * (3 * Θw + 1) + 3 * σw ^ 2)
    let Cu : ℝ := (Lu ^ 2 / 2) * (ΛHat₁ * (3 * Θu + 2) + 3 * σu ^ 2)
    let traj := P.alg2FullTrajectory gradW gradU η ηHat 1 init πLow πHats T
    ((T + 1 : ℕ) : ℝ)⁻¹ *
        ∑ t : Fin (T + 1), ‖P.gradMapping (P.gradPhi0 gradW) η (traj t).1‖ ^ 2 ≤
      (24 * ((P.Phi0Real init.1 + (P.f init.1).toReal) - psi0Star) +
          8 * ((P.Phi0Real init.1 + (P.f init.1).toReal) - P.lagrangianReal init.1 init.2)) /
        ((η : ℝ) * ((T + 1 : ℕ) : ℝ)) +
        8 * Cw * (η : ℝ) ^ 2 + 8 * Cu * (ηHat : ℝ) ^ 3 / (η : ℝ) := by
  intro Cw Cu traj
  set μψ : ℝ := μH + μh
  set κ : ℝ := Lu / μψ
  set LPhi0 : ℝ := (1 + κ) * Lw
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.mpr hη
  have hη_ne : (η : ℝ) ≠ 0 := hη_pos.ne'
  have hLw0 := hNC.Lw_nonneg; have hLf0 := hA5.Lf_nonneg; have hμh0 := hA2.mu_nonneg
  have hΘw0 := hNC.thetaW_nonneg; have hΘu0 := hNC.thetaU_nonneg
  have hΛ₀_nn : 0 ≤ Λ₀ := by linarith only [hA3.lambda0_ge_one]
  have hΛHat₀_nn : 0 ≤ ΛHat₀ := by linarith only [hA4.lambda0_ge_one]
  have hκ_pos : 0 < κ := div_pos hLu_pos hpos
  have hηHat_pos_coe : (0 : ℝ) < (ηHat : ℝ) := by rw [hηHat_eq]; positivity
  have hηHat : 0 < ηHat := NNReal.coe_pos.mp hηHat_pos_coe
  have hLw_le_LPhi : Lw ≤ LPhi0 := by dsimp only [LPhi0]; nlinarith [hκ_pos.le]
  have h5Lw : 5 * Lw * (η : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith only [hLw_le_LPhi, hLf0]) hη_pos.le).trans hη_1
  have h25Lw : 25 * Lw ^ 2 * (η : ℝ) ^ 2 ≤ 1 := by
    have hsq := pow_le_pow_left₀ (by positivity) h5Lw 2
    linarith only [hsq, show (5 * Lw * (η : ℝ)) ^ 2 = 25 * Lw ^ 2 * (η : ℝ) ^ 2 by ring]
  have hLw_step : 3 * Lw ^ 2 * (η : ℝ) ^ 2 ≤ 1 := by
    linarith only [h25Lw, sq_nonneg (Lw * (η : ℝ))]
  have hLu_ηHat_q : Lu * (ηHat : ℝ) ≤ 1 / 4 := by
    have h1 : 4 * (Lu * (ηHat : ℝ)) ≤ 1 := by
      rw [hηHat_eq]; dsimp only [κ, μψ] at hη_3 ⊢; linarith only [hη_3]
    linarith only [h1]
  have hLu_step : 3 * Lu ^ 2 * (ηHat : ℝ) ^ 2 ≤ 1 := by
    have hsq := pow_le_pow_left₀ (by positivity) hLu_ηHat_q 2
    linarith only [hsq, sq_nonneg (Lu * (ηHat : ℝ)),
      show (Lu * (ηHat : ℝ)) ^ 2 = Lu ^ 2 * (ηHat : ℝ) ^ 2 by ring]
  have hηHat_ub : (Lu + μH) * (ηHat : ℝ) ≤ 2 := by
    have h1 := mul_le_mul_of_nonneg_right (by linarith only [hμLu] : Lu + μH ≤ 2 * Lu)
      hηHat_pos_coe.le
    linarith only [h1, hLu_ηHat_q]
  set C₀ : ℝ := (3 : ℝ) - 2 - ((1 + (3 : ℝ)) * LPhi0 + Lw + Lf) * (η : ℝ)
  set C₁ : ℝ := Lu ^ 2 * ((3 : ℝ) + 1 + 4 * ((3 : ℝ) + 2) * Lw ^ 2 * (η : ℝ) ^ 2)
  set C₂ : ℝ := 1 - (Lu - μψ) * (ηHat : ℝ) -
    ΛHat₀ * Lu ^ 2 * (3 * Θu + 2) * (ηHat : ℝ) ^ 2 / (1 + μh * (ηHat : ℝ)) -
    3 * C₁ * (η : ℝ) * (ηHat : ℝ)
  set C₃ : ℝ := ((3 : ℝ) + 1) * (1 - 2 * LPhi0 * (η : ℝ)) -
    2 * Λ₀ * ((3 : ℝ) + 2) * Lw ^ 2 * (3 * Θw + 1) * (η : ℝ) ^ 2
  have hC₀_nn : 0 ≤ C₀ := by dsimp only [C₀, LPhi0, κ, μψ] at hη_1 ⊢; linarith only [hη_1]
  have hC₁_ub : C₁ ≤ 5 * Lu ^ 2 := by
    have h20 : 20 * Lw ^ 2 * (η : ℝ) ^ 2 ≤ 1 := by
      linarith only [h25Lw, sq_nonneg (Lw * (η : ℝ))]
    have hm := mul_le_mul_of_nonneg_left h20 (sq_nonneg Lu)
    dsimp only [C₁]; linarith only [hm]
  have hterm_u2 : ΛHat₀ * Lu ^ 2 * (3 * Θu + 2) * (ηHat : ℝ) ^ 2 / (1 + μh * (ηHat : ℝ)) ≤
      1 / 4 := by
    have hsq := pow_le_pow_left₀ (by positivity) hη_5 2
    have hnum : 4 * (ΛHat₀ * Lu ^ 2 * (3 * Θu + 2) * (ηHat : ℝ) ^ 2) ≤ 1 := by
      have hid : (120 * Real.sqrt (ΛHat₀ * (3 * Θu + 2)) * κ ^ 2 * Lu * (η : ℝ)) ^ 2 =
          4 * (ΛHat₀ * Lu ^ 2 * (3 * Θu + 2) * (60 * κ ^ 2 * (η : ℝ)) ^ 2) := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [hηHat_eq]; linarith only [hsq, hid]
    have hden1 : ΛHat₀ * Lu ^ 2 * (3 * Θu + 2) * (ηHat : ℝ) ^ 2 / (1 + μh * (ηHat : ℝ)) ≤
        ΛHat₀ * Lu ^ 2 * (3 * Θu + 2) * (ηHat : ℝ) ^ 2 / 1 :=
      div_le_div_of_nonneg_left (by positivity) zero_lt_one
        (by linarith only [mul_nonneg hμh0 hηHat_pos_coe.le])
    linarith only [hnum, hden1, div_one (ΛHat₀ * Lu ^ 2 * (3 * Θu + 2) * (ηHat : ℝ) ^ 2)]
  have hterm_c1 : 3 * C₁ * (η : ℝ) * (ηHat : ℝ) ≤ 1 / 4 := by
    have h1 : 3 * C₁ * (η : ℝ) * (ηHat : ℝ) ≤ 15 * Lu ^ 2 * (η : ℝ) * (ηHat : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only [hC₁_ub] : 3 * C₁ ≤ 15 * Lu ^ 2)
          hη_pos.le)
        hηHat_pos_coe.le
    have hsq := pow_le_pow_left₀ (by positivity) hη_4 2
    have hid : 4 * (15 * Lu ^ 2 * (η : ℝ) * (60 * κ ^ 2 * (η : ℝ))) =
        (60 * κ * Lu * (η : ℝ)) ^ 2 := by ring
    rw [hηHat_eq] at h1 ⊢; linarith only [h1, hsq, hid]
  have hC₂_lb : (1 : ℝ) / 4 ≤ C₂ := by
    have hsub := mul_le_mul_of_nonneg_right (by linarith only [hpos] : Lu - μψ ≤ Lu)
      hηHat_pos_coe.le
    dsimp only [C₂]; linarith only [hLu_ηHat_q, hterm_u2, hterm_c1, hsub]
  have hu_step_nn : 0 ≤ 1 - (Lu + 3 * C₁ * (η : ℝ)) * (ηHat : ℝ) := by
    linarith only [hLu_ηHat_q, hterm_c1]
  have hpsi_coeff_nn : 0 ≤ μψ * C₂ * (ηHat : ℝ) - 3 * C₁ * (η : ℝ) / μψ := by
    have hμψ_ne : μψ ≠ 0 := hpos.ne'
    have h1 : 15 * Lu ^ 2 * (η : ℝ) ≤ μψ ^ 2 * C₂ * (ηHat : ℝ) := by
      have hid : μψ ^ 2 * (1 / 4 : ℝ) * (60 * κ ^ 2 * (η : ℝ)) = 15 * Lu ^ 2 * (η : ℝ) := by
        dsimp only [κ]; field_simp [hμψ_ne]; ring
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hC₂_lb (sq_nonneg μψ)) hηHat_pos_coe.le
      rw [hηHat_eq] at hm ⊢; linarith only [hid, hm]
    have h2 : 3 * C₁ * (η : ℝ) ≤ 15 * Lu ^ 2 * (η : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hC₁_ub] : 3 * C₁ ≤ 15 * Lu ^ 2) hη_pos.le
    have hdiv := div_le_div_of_nonneg_right (h2.trans h1) hpos.le
    have hR : μψ ^ 2 * C₂ * (ηHat : ℝ) / μψ = μψ * C₂ * (ηHat : ℝ) := by field_simp [hμψ_ne]
    linarith only [hdiv, hR]
  have hC₃_lb : 1 ≤ C₃ := by
    have h4LPhi : 4 * LPhi0 * (η : ℝ) ≤ 1 := by
      dsimp only [LPhi0, κ, μψ] at hη_1 ⊢
      linarith only [hη_1, mul_nonneg hLw0 hη_pos.le, mul_nonneg hLf0 hη_pos.le]
    have h10 : 10 * Λ₀ * Lw ^ 2 * (3 * Θw + 1) * (η : ℝ) ^ 2 ≤ 1 := by
      have hsq := pow_le_pow_left₀ (by positivity) hη_2 2
      have hid : (Real.sqrt (10 * Λ₀ * Lw ^ 2 * (3 * Θw + 1)) * (η : ℝ)) ^ 2 =
          10 * Λ₀ * Lw ^ 2 * (3 * Θw + 1) * (η : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith only [hsq, hid]
    dsimp only [C₃]; linarith only [h4LPhi, h10]
  have hone_epoch : ∀ M : ℕ,
      let trM := P.alg2FullTrajectory gradW gradU η ηHat 1 init πLow πHats M
      P.f (trM (Fin.last M)).1 ≠ ⊤ ∧ P.h (trM (Fin.last M)).2 ≠ ⊤ ∧
        ((η : ℝ) / 8) * ∑ k : Fin M,
            ‖P.gradMapping (P.gradPhi0 gradW) η (trM k.castSucc).1‖ ^ 2 ≤
          P.potentialV 3 psi0Star init.1 init.2 -
            P.potentialV 3 psi0Star (trM (Fin.last M)).1 (trM (Fin.last M)).2 +
            (M : ℝ) * (Cw * (η : ℝ) ^ 3 + Cu * (ηHat : ℝ) ^ 3) := by
    intro M
    induction M with
    | zero =>
      simp only [alg2FullTrajectory_zero_step, Fin.sum_univ_zero, mul_zero, sub_self,
        Nat.cast_zero, zero_mul, add_zero]
      exact ⟨hw0, hu0, le_rfl⟩
    | succ M ih =>
      obtain ⟨hfM, hhM, hsumM⟩ := ih
      set trM := P.alg2FullTrajectory gradW gradU η ηHat 1 init πLow πHats M
      set prev := trM (Fin.last M)
      obtain ⟨hfNext, hhNext, hVstep⟩ := P.potentialV_full_shuffling_bound (lam := 3)
        (psi0Star := psi0Star) hA0 hNC hA2.strongConvex hμh0 hpos hA5 (by norm_num) hη hηHat
        hLw_step hLu_step hηHat_ub hA3 hA4 (by dsimp only [C₂, C₁, μψ] at hC₂_lb; linarith)
        (πLow M 0) (πHats M) hfM hhM
      have hlast : P.alg2FullTrajectory gradW gradU η ηHat 1 init πLow πHats (M + 1)
          (Fin.last (M + 1)) =
          (P.alg2UpperShufflingEpoch gradW η
            (P.alg2LowerShufflingEpoch gradU ηHat prev.1 (πLow M 0) prev.2) (πHats M) prev.1,
            P.alg2LowerShufflingEpoch gradU ηHat prev.1 (πLow M 0) prev.2) := by
        rw [P.alg2FullTrajectory_last_succ]; dsimp only; rw [P.alg2LowerShuffling_one]
      refine ⟨by rw [hlast]; exact hfNext, by rw [hlast]; exact hhNext, ?_⟩
      have hsum_eq : ∑ k : Fin (M + 1),
            ‖P.gradMapping (P.gradPhi0 gradW) η
              (P.alg2FullTrajectory gradW gradU η ηHat 1 init πLow πHats
                (M + 1) k.castSucc).1‖ ^ 2 =
          (∑ k : Fin M, ‖P.gradMapping (P.gradPhi0 gradW) η (trM k.castSucc).1‖ ^ 2) +
            ‖P.gradMapping (P.gradPhi0 gradW) η prev.1‖ ^ 2 := by
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [P.alg2FullTrajectory_castSucc]
        · rw [P.alg2FullTrajectory_castSucc]
      rw [hsum_eq, mul_add, hlast]
      set uNext := P.alg2LowerShufflingEpoch gradU ηHat prev.1 (πLow M 0) prev.2
      set wNext := P.alg2UpperShufflingEpoch gradW η uNext (πHats M) prev.1
      set uHat := P.alg2LowerGDStep gradU ηHat prev.1 prev.2
      have hdrop_w : 0 ≤ (C₀ / (2 * (η : ℝ))) * ‖wNext - prev.1‖ ^ 2 :=
        mul_nonneg (div_nonneg hC₀_nn (by positivity)) (sq_nonneg _)
      have hdrop_u : 0 ≤ ((1 - (Lu + 3 * C₁ * (η : ℝ)) * (ηHat : ℝ)) / (2 * (ηHat : ℝ))) *
          ‖uNext - prev.2‖ ^ 2 :=
        mul_nonneg (div_nonneg hu_step_nn (by positivity)) (sq_nonneg _)
      have huHat_dom : P.h uHat ≠ ⊤ := by
        dsimp only [uHat]; rw [alg2LowerGDStep_apply]
        exact apply_proximalOp_ne_top P.hh.isProperPotential P.hh.convex_epigraph
          P.hh.lowerSemicontinuous hηHat _
      have hpsi_diff_nn : 0 ≤ P.psiLowerReal prev.1 uHat -
          P.psiLowerReal prev.1 (P.u0Star prev.1) :=
        (by positivity : 0 ≤ ((μH + μh) / 2) * ‖uHat - P.u0Star prev.1‖ ^ 2).trans
          (P.psiLowerReal_quadratic_growth hA0 hNC hA2.strongConvex hpos prev.1 huHat_dom)
      have hdrop_psi : 0 ≤ (μψ * C₂ * (ηHat : ℝ) - 3 * C₁ * (η : ℝ) / μψ) *
          (P.psiLowerReal prev.1 uHat - P.psiLowerReal prev.1 (P.u0Star prev.1)) :=
        mul_nonneg hpsi_coeff_nn hpsi_diff_nn
      have hg_le : ((η : ℝ) / 8) * ‖P.gradMapping (P.gradPhi0 gradW) η prev.1‖ ^ 2 ≤
          (C₃ * (η : ℝ) / 2) * ‖P.gradMapping (P.gradPhi0 gradW) η prev.1‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hm := mul_le_mul_of_nonneg_right hC₃_lb (show 0 ≤ (η : ℝ) / 2 by positivity)
        linarith only [hη_pos, hm]
      have hC4_eq : ((3 : ℝ) + 2) * Lw ^ 2 * (3 * σw ^ 2 + Λ₁ * (3 * Θw + 1)) = Cw := by
        dsimp only [Cw]; ring
      have hC5_le : (ΛHat₀ * 0 + ΛHat₁ * Lu ^ 2 * (3 * Θu + 2) + 3 * Lu ^ 2 * σu ^ 2) /
          (2 * (1 + μh * (ηHat : ℝ))) ≤ Cu := by
        have hnum_nn : 0 ≤ ΛHat₁ * Lu ^ 2 * (3 * Θu + 2) + 3 * Lu ^ 2 * σu ^ 2 := by
          have := hA4.lambda1_nonneg; positivity
        rw [mul_zero, zero_add]
        calc (ΛHat₁ * Lu ^ 2 * (3 * Θu + 2) + 3 * Lu ^ 2 * σu ^ 2) /
                (2 * (1 + μh * (ηHat : ℝ)))
            ≤ (ΛHat₁ * Lu ^ 2 * (3 * Θu + 2) + 3 * Lu ^ 2 * σu ^ 2) / 2 :=
              div_le_div_of_nonneg_left hnum_nn zero_lt_two
                (by linarith [mul_nonneg hμh0 hηHat_pos_coe.le])
          _ = Cu := by dsimp only [Cu]; ring
      have hC5_mul := mul_le_mul_of_nonneg_right hC5_le
        (show 0 ≤ (ηHat : ℝ) ^ 3 by positivity)
      dsimp only [C₀, C₁, C₂, C₃, LPhi0, κ, μψ, uNext, wNext, uHat] at hVstep hdrop_w hdrop_u
      dsimp only [C₀, C₁, C₂, C₃, LPhi0, κ, μψ, uNext, wNext, uHat] at hdrop_psi hg_le
      push_cast
      have hC4_mul : ((3 : ℝ) + 2) * Lw ^ 2 * (3 * σw ^ 2 + Λ₁ * (3 * Θw + 1)) * (η : ℝ) ^ 3 =
          Cw * (η : ℝ) ^ 3 := by rw [hC4_eq]
      linarith only [hsumM, hVstep, hdrop_w, hdrop_u, hdrop_psi, hg_le, hC4_mul, hC5_mul]
  obtain ⟨hf_end, hh_end, hsum_T1⟩ := hone_epoch (T + 1)
  set endPt := P.alg2FullTrajectory gradW gradU η ηHat 1 init πLow πHats (T + 1)
    (Fin.last (T + 1))
  have hsum_cast : (∑ k : Fin (T + 1),
        ‖P.gradMapping (P.gradPhi0 gradW) η
          (P.alg2FullTrajectory gradW gradU η ηHat 1 init πLow πHats (T + 1) k.castSucc).1‖ ^ 2) =
      ∑ t : Fin (T + 1), ‖P.gradMapping (P.gradPhi0 gradW) η (traj t).1‖ ^ 2 :=
    Finset.sum_congr rfl fun t _ ↦ by rw [P.alg2FullTrajectory_castSucc]
  rw [hsum_cast] at hsum_T1
  have hV_end_nn := P.potentialV_nonneg (lam := 3) hA0 hNC hA2.strongConvex hpos (by norm_num)
    hPsi0_lb hf_end hh_end
  have hT1_pos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos T)
  have hT1_ne : ((T + 1 : ℕ) : ℝ) ≠ 0 := hT1_pos.ne'
  have hbound : ((η : ℝ) / 8) *
      ∑ t : Fin (T + 1), ‖P.gradMapping (P.gradPhi0 gradW) η (traj t).1‖ ^ 2 ≤
      P.potentialV 3 psi0Star init.1 init.2 +
        ((T + 1 : ℕ) : ℝ) * (Cw * (η : ℝ) ^ 3 + Cu * (ηHat : ℝ) ^ 3) := by
    linarith only [hsum_T1, hV_end_nn]
  have hmul := mul_le_mul_of_nonneg_left hbound
    (show 0 ≤ 8 / ((η : ℝ) * ((T + 1 : ℕ) : ℝ)) by positivity)
  have hL : (8 / ((η : ℝ) * ((T + 1 : ℕ) : ℝ))) *
      (((η : ℝ) / 8) * ∑ t : Fin (T + 1), ‖P.gradMapping (P.gradPhi0 gradW) η (traj t).1‖ ^ 2) =
      ((T + 1 : ℕ) : ℝ)⁻¹ *
        ∑ t : Fin (T + 1), ‖P.gradMapping (P.gradPhi0 gradW) η (traj t).1‖ ^ 2 := by
    field_simp [hη_ne, hT1_ne]
  have hR : (8 / ((η : ℝ) * ((T + 1 : ℕ) : ℝ))) *
      (P.potentialV 3 psi0Star init.1 init.2 +
        ((T + 1 : ℕ) : ℝ) * (Cw * (η : ℝ) ^ 3 + Cu * (ηHat : ℝ) ^ 3)) =
      (24 * ((P.Phi0Real init.1 + (P.f init.1).toReal) - psi0Star) +
          8 * ((P.Phi0Real init.1 + (P.f init.1).toReal) - P.lagrangianReal init.1 init.2)) /
        ((η : ℝ) * ((T + 1 : ℕ) : ℝ)) +
        8 * Cw * (η : ℝ) ^ 2 + 8 * Cu * (ηHat : ℝ) ^ 3 / (η : ℝ) := by
    rw [potentialV_apply]; field_simp [hη_ne, hT1_ne]; ring
  linarith only [hmul, hL, hR]

/-- **Theorem 4.4 (`th:SGM2_full_shuffling_main_result3`, $\varepsilon$-stationarity for
$S = 1$)**:
With $\eta = O(\varepsilon)$, $\hat{\eta} = 60\kappa^2 \eta$, $S = 1$, and
$T = O(\varepsilon^{-3})$, Algorithm 2 achieves
$\frac{1}{T+1}\sum_{t=0}^T \|\mathcal{G}_\eta(\widetilde{w}_t)\|^2 \le \varepsilon^2$ using
$O(n\varepsilon^{-3})$ evaluations of both $\nabla_w \mathcal{H}_i$ and $\nabla_u \mathcal{H}_i$.
-/
theorem alg2OneEpoch_convergence {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q}
    {μH Lw Lu Θw σw Θu σu μh Mh Lf Λ₀ Λ₁ ΛHat₀ ΛHat₁ psi0Star ε : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hA2 : P.AssumptionA2 μh Mh)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hpos : 0 < μH + μh) (hμLu : μH ≤ Lu)
    (hA5 : P.AssumptionA5 Lf)
    (hPsi0_lb : ∀ z : Euc p, (psi0Star : EReal) ≤ P.Psi0 z)
    {η ηHat : ℝ≥0} (hη : 0 < η) (_hε : 0 < ε)
    (hηHat_eq : (ηHat : ℝ) = 60 * (Lu / (μH + μh)) ^ 2 * (η : ℝ))
    (hLu_pos : 0 < Lu)
    (hA3 : P.AssumptionA3 (P.gradPhi0 gradW) η Λ₀ Λ₁)
    (hA4 : P.AssumptionA4 (gradUAvg gradU) ηHat ΛHat₀ ΛHat₁)
    (hη_1 : (4 * ((1 + Lu / (μH + μh)) * Lw) + Lw + Lf) * (η : ℝ) ≤ 1)
    (hη_2 : Real.sqrt (10 * Λ₀ * Lw ^ 2 * (3 * Θw + 1)) * (η : ℝ) ≤ 1)
    (hη_3 : 240 * (Lu / (μH + μh)) ^ 2 * Lu * (η : ℝ) ≤ 1)
    (hη_4 : 60 * (Lu / (μH + μh)) * Lu * (η : ℝ) ≤ 1)
    (hη_5 : 120 * Real.sqrt (ΛHat₀ * (3 * Θu + 2)) * (Lu / (μH + μh)) ^ 2 * Lu * (η : ℝ) ≤ 1)
    (h_var : 8 * (5 * Lw ^ 2 * (Λ₁ * (3 * Θw + 1) + 3 * σw ^ 2) +
        60 ^ 3 * (Lu / (μH + μh)) ^ 6 * ((Lu ^ 2 / 2) * (ΛHat₁ * (3 * Θu + 2) + 3 * σu ^ 2))) *
      (η : ℝ) ^ 2 ≤ ε ^ 2 / 2)
    {T : ℕ} {init : Euc p × Euc q} (hw0 : P.f init.1 ≠ ⊤) (hu0 : P.h init.2 ≠ ⊤)
    (hT_lb : 2 * (24 * ((P.Phi0Real init.1 + (P.f init.1).toReal) - psi0Star) +
        8 * ((P.Phi0Real init.1 + (P.f init.1).toReal) - P.lagrangianReal init.1 init.2)) ≤
      (η : ℝ) * ((T + 1 : ℕ) : ℝ) * ε ^ 2)
    (πLow : ℕ → Fin 1 → Equiv.Perm (Fin n))
    (πHats : ℕ → Equiv.Perm (Fin n)) :
    let traj := P.alg2FullTrajectory gradW gradU η ηHat 1 init πLow πHats T
    ((T + 1 : ℕ) : ℝ)⁻¹ *
      ∑ t : Fin (T + 1), ‖P.gradMapping (P.gradPhi0 gradW) η (traj t).1‖ ^ 2 ≤ ε ^ 2 := by
  intro traj
  have hsupp := P.alg2OneEpoch_convergence_supp hA0 hA2 hNC hpos hμLu hA5 hPsi0_lb hη hηHat_eq
    hLu_pos hA3 hA4 hη_1 hη_2 hη_3 hη_4 hη_5 hw0 hu0 πLow πHats T
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.mpr hη
  have hη_ne : (η : ℝ) ≠ 0 := hη_pos.ne'
  have hT1_pos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos T)
  have hterm1 : (24 * ((P.Phi0Real init.1 + (P.f init.1).toReal) - psi0Star) +
        8 * ((P.Phi0Real init.1 + (P.f init.1).toReal) - P.lagrangianReal init.1 init.2)) /
      ((η : ℝ) * ((T + 1 : ℕ) : ℝ)) ≤ ε ^ 2 / 2 := by
    rw [div_le_div_iff₀ (mul_pos hη_pos hT1_pos) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hCu_eq : 8 * ((Lu ^ 2 / 2) * (ΛHat₁ * (3 * Θu + 2) + 3 * σu ^ 2)) *
      (ηHat : ℝ) ^ 3 / (η : ℝ) =
      8 * (60 ^ 3 * (Lu / (μH + μh)) ^ 6 *
        ((Lu ^ 2 / 2) * (ΛHat₁ * (3 * Θu + 2) + 3 * σu ^ 2))) * (η : ℝ) ^ 2 := by
    rw [hηHat_eq]; field_simp [hη_ne]
  linarith only [hsupp, hterm1, hCu_eq, h_var]

/-- **Approximate-KKT reduction for Theorem 4.4 (`th:SGM2_full_shuffling_main_result3` +
`le:kkt_point`(b))**:
Selecting $\widehat{w}_T$ via Option 1 (`approxStationaryMin`) yields an
$((1 + L_{\Phi_0}\eta)\varepsilon)$-KKT point $(\overline{w}_T, \overline{u}_T)$ in
$O(n\varepsilon^{-3})$ gradient evaluations of both $\nabla_w \mathcal{H}_i$ and
$\nabla_u \mathcal{H}_i$. -/
theorem alg2OneEpoch_kkt_complexity {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q}
    {μH Lw Lu Θw σw Θu σu μh Mh Lf Λ₀ Λ₁ ΛHat₀ ΛHat₁ psi0Star ε : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hA2 : P.AssumptionA2 μh Mh)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hpos : 0 < μH + μh) (hμLu : μH ≤ Lu)
    (hA5 : P.AssumptionA5 Lf)
    (hPsi0_lb : ∀ z : Euc p, (psi0Star : EReal) ≤ P.Psi0 z)
    {η ηHat : ℝ≥0} (hη : 0 < η) (hε : 0 < ε)
    (hηHat_eq : (ηHat : ℝ) = 60 * (Lu / (μH + μh)) ^ 2 * (η : ℝ))
    (hLu_pos : 0 < Lu)
    (hA3 : P.AssumptionA3 (P.gradPhi0 gradW) η Λ₀ Λ₁)
    (hA4 : P.AssumptionA4 (gradUAvg gradU) ηHat ΛHat₀ ΛHat₁)
    (hη_1 : (4 * ((1 + Lu / (μH + μh)) * Lw) + Lw + Lf) * (η : ℝ) ≤ 1)
    (hη_2 : Real.sqrt (10 * Λ₀ * Lw ^ 2 * (3 * Θw + 1)) * (η : ℝ) ≤ 1)
    (hη_3 : 240 * (Lu / (μH + μh)) ^ 2 * Lu * (η : ℝ) ≤ 1)
    (hη_4 : 60 * (Lu / (μH + μh)) * Lu * (η : ℝ) ≤ 1)
    (hη_5 : 120 * Real.sqrt (ΛHat₀ * (3 * Θu + 2)) * (Lu / (μH + μh)) ^ 2 * Lu * (η : ℝ) ≤ 1)
    (h_var : 8 * (5 * Lw ^ 2 * (Λ₁ * (3 * Θw + 1) + 3 * σw ^ 2) +
        60 ^ 3 * (Lu / (μH + μh)) ^ 6 * ((Lu ^ 2 / 2) * (ΛHat₁ * (3 * Θu + 2) + 3 * σu ^ 2))) *
      (η : ℝ) ^ 2 ≤ ε ^ 2 / 2)
    {T : ℕ} {init : Euc p × Euc q} (hw0 : P.f init.1 ≠ ⊤) (hu0 : P.h init.2 ≠ ⊤)
    (hT_lb : 2 * (24 * ((P.Phi0Real init.1 + (P.f init.1).toReal) - psi0Star) +
        8 * ((P.Phi0Real init.1 + (P.f init.1).toReal) - P.lagrangianReal init.1 init.2)) ≤
      (η : ℝ) * ((T + 1 : ℕ) : ℝ) * ε ^ 2)
    (πLow : ℕ → Fin 1 → Equiv.Perm (Fin n))
    (πHats : ℕ → Equiv.Perm (Fin n)) :
    let LPhi0 : ℝ := (1 + Lu / (μH + μh)) * Lw
    let traj := P.alg2FullTrajectory gradW gradU η ηHat 1 init πLow πHats T
    let wSeq : ℕ → Euc p := fun t ↦ if ht : t < T + 1 then (traj ⟨t, ht⟩).1 else init.1
    let wHat := approxStationaryMin P (P.gradPhi0 gradW) η wSeq T
    let wBar := proximalOp P.f η (wHat - (η : ℝ) • P.gradPhi0 gradW wHat)
    let uBar := P.u0Star wBar
    P.IsEpsKKTPoint (gradWAvg gradW) (gradUAvg gradU) ((1 + LPhi0 * (η : ℝ)) * ε) wBar uBar := by
  intro LPhi0 traj wSeq wHat wBar uBar
  have hconv := P.alg2OneEpoch_convergence hA0 hA2 hNC hpos hμLu hA5 hPsi0_lb hη hε hηHat_eq
    hLu_pos hA3 hA4 hη_1 hη_2 hη_3 hη_4 hη_5 h_var hw0 hu0 hT_lb πLow πHats
  have hmin := norm_gradMapping_approxStationaryMin_le P (P.gradPhi0 gradW) η wSeq T
  have hsum_eq : (∑ t : Fin (T + 1), ‖P.gradMapping (P.gradPhi0 gradW) η (wSeq t)‖ ^ 2) =
      ∑ t : Fin (T + 1), ‖P.gradMapping (P.gradPhi0 gradW) η (traj t).1‖ ^ 2 :=
    Finset.sum_congr rfl fun t _ ↦ by
      dsimp only [wSeq]; split_ifs with ht <;> [rfl; exact absurd t.isLt ht]
  rw [hsum_eq] at hmin
  have hr : ‖P.gradMapping (P.gradPhi0 gradW) η wHat‖ ≤ ε :=
    (sq_le_sq₀ (norm_nonneg _) hε.le).mp (hmin.trans hconv)
  exact P.isEpsKKTPoint_of_norm_gradMapping_le_NC hA0 hNC hA2.strongConvex hpos
    (P.Phi0Real_hasLipschitzGrad hA0 hNC hA2.strongConvex hpos) hη hr

end MinimaxProblem

end Papers.arxiv_2410_22297
