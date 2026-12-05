module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuel Buttaci, Giuseppe Carlo Calafiore,
   "Aiding Global Convergence in Federated Learning via Local Perturbation and Mutual Similarity
   Information", arXiv:2410.05545 (v1), https://arxiv.org/abs/2410.05545. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_05545.FedProxIterates

/-!
# Strongly Convex FedProx Convergence Analysis (Lemma A.3 and Theorem 1)

Formalization of the strongly convex convergence analysis for baseline FedProx (full
participation) from Section 4.1 and Appendix A of Emanuel Buttaci and Giuseppe Carlo Calafiore,
*"Aiding Global Convergence in Federated Learning via Local Perturbation and Mutual Similarity
Information"* (`arXiv:2410.05545v1`), proved under standard Lean axioms.

## Main declarations
- `fedProx_kappa_le`: per-round contraction bound
  `(α + μ (1 - γ (α + μ))^E) / (α + μ) ≤ 1 - γ μ`.
- `lemma_fedprox_single_round_global_progress`: Lemma A.3, single-round squared distance
  contraction and drift bound.
- `theorem_convergence_fedprox_strongly_convex`: Theorem 1, convergence of strongly convex
  FedProx with constant step size `γ = (2 E (α + L))⁻¹`.
-/

public section

namespace Papers.arxiv_2410_05545

open scoped BigOperators RealInnerProductSpace
open MeasureTheory ProbabilityTheory Finset

section FedProxStronglyConvex

variable {D C : ℕ} {Ω Ξ : Type*}

/-- Contraction bound `(α + μ (1 - γ (α + μ))^E) / (α + μ) ≤ 1 - γ μ` (`analysis_fedprox.tex`,
Lemma A.3). -/
theorem fedProx_kappa_le {α μ γ : ℝ} {E : ℕ} (hα : 0 < α) (hμ : 0 < μ) (hE : 1 ≤ E)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / (α + μ)) :
    (α + μ * (1 - γ * (α + μ)) ^ E) / (α + μ) ≤ 1 - γ * μ := by
  have hαμ : 0 < α + μ := add_pos hα hμ
  have ha0 : 0 ≤ 1 - γ * (α + μ) := by
    have := mul_le_mul_of_nonneg_right hγ1 hαμ.le
    rw [one_div_mul_cancel hαμ.ne'] at this
    linarith
  have hpow := (pow_le_pow_of_le_one ha0
    (by linarith [mul_nonneg hγ0 hαμ.le]) hE).trans_eq (pow_one _)
  have hnum : α + μ * (1 - γ * (α + μ)) ^ E ≤ α + μ * (1 - γ * (α + μ)) := by
    linarith [mul_le_mul_of_nonneg_left hpow hμ.le]
  exact (div_le_div_of_nonneg_right hnum hαμ.le).trans_eq (by field_simp [hαμ.ne']; ring)

private theorem two_gamma_inner_le {γ : ℝ} (hγ0 : 0 < γ) (a b : EuclideanSpace ℝ (Fin D)) :
    2 * γ * ⟪a, b⟫ ≤ ‖a‖ ^ 2 + γ ^ 2 * ‖b‖ ^ 2 := by
  have h := mul_le_mul_of_nonneg_left (two_inner_le_inv_mul_norm_sq_add hγ0 a b) hγ0.le
  have hL : γ * (2 * ⟪a, b⟫) = 2 * γ * ⟪a, b⟫ := by ring
  have hR : γ * (γ⁻¹ * ‖a‖ ^ 2 + γ * ‖b‖ ^ 2) = ‖a‖ ^ 2 + γ ^ 2 * ‖b‖ ^ 2 := by
    field_simp [hγ0.ne']
  rw [hL, hR] at h
  exact h

private theorem fedProx_sc_algebraic_combine
    {α L μ γ u_sq dk_sq d0_sq dk_d0 dk_gbar d0_gbar gbar_sq S_g S_ws S_div S_dev Δ_bar
      S_fdiff Γ : ℝ} (hL0 : 0 ≤ L) (hγ0 : 0 ≤ γ) (h1_2L : 0 ≤ 1 - 2 * L * γ)
    (hΔ : 0 ≤ Δ_bar) (hΓ : 0 ≤ Γ) (hSdiv : 0 ≤ S_div) (hΓ_eq : S_g + S_ws = Γ)
    (hSws_eq : S_ws = S_fdiff - Δ_bar)
    (hexp : u_sq = (1 - α * γ) ^ 2 * dk_sq + (α * γ) ^ 2 * d0_sq +
      2 * (α * γ) * (1 - α * γ) * dk_d0 + (-2 * γ * (1 - α * γ) * dk_gbar) +
      (-2 * γ * (α * γ) * d0_gbar) + γ ^ 2 * gbar_sq)
    (ha1 : 2 * (α * γ) * (1 - α * γ) * dk_d0 ≤ (α * γ) * (1 - α * γ) * (dk_sq + d0_sq))
    (ha2 : -2 * γ * (1 - α * γ) * dk_gbar ≤
      (1 - α * γ) * (S_div + 2 * L * γ ^ 2 * S_g + 2 * γ * S_ws - μ * γ * dk_sq))
    (ha3 : -2 * γ * (α * γ) * d0_gbar ≤
      (α * γ) * (S_dev + 2 * L * γ ^ 2 * S_g + 2 * γ * S_ws - μ * γ * dk_sq))
    (ha42 : γ ^ 2 * gbar_sq ≤ 2 * L * γ ^ 2 * S_g)
    (hconv : 2 * γ * (1 - 2 * L * γ) * S_fdiff ≤
      (1 - 2 * L * γ) * S_div + 2 * L * γ ^ 2 * (1 - 2 * L * γ) * (Δ_bar + Γ)) :
    u_sq ≤ (1 - γ * (α + μ)) * dk_sq + (α * γ) * d0_sq + 6 * γ ^ 2 * L * Γ +
      (2 - α * γ) * S_div + (α * γ) * S_dev := by
  have h1_L : 0 ≤ 1 - L * γ := (add_nonneg h1_2L (mul_nonneg hL0 hγ0)).trans_eq (by ring)
  have halg : 4 * L * γ ^ 2 * S_g + 2 * γ * S_ws = -2 * γ * (1 - 2 * L * γ) * Δ_bar +
      4 * γ ^ 2 * L * Γ + 2 * γ * (1 - 2 * L * γ) * S_fdiff := by
    rw [eq_sub_of_add_eq hΓ_eq, hSws_eq]
    ring
  have hb1_id : -2 * γ * (1 - 2 * L * γ) * Δ_bar + 4 * γ ^ 2 * L * Γ +
      ((1 - 2 * L * γ) * S_div + 2 * L * γ ^ 2 * (1 - 2 * L * γ) * (Δ_bar + Γ)) =
      6 * γ ^ 2 * L * Γ + S_div - 2 * γ * (1 - 2 * L * γ) * (1 - L * γ) * Δ_bar -
        4 * L ^ 2 * γ ^ 3 * Γ - 2 * L * γ * S_div := by ring
  have hb1 : 4 * L * γ ^ 2 * S_g + 2 * γ * S_ws ≤ 6 * γ ^ 2 * L * Γ + S_div := by
    have hnn1 : 0 ≤ 2 * γ * (1 - 2 * L * γ) * (1 - L * γ) * Δ_bar := by positivity
    have hnn2 : 0 ≤ 4 * L ^ 2 * γ ^ 3 * Γ := by positivity
    have hnn3 : 0 ≤ 2 * L * γ * S_div := by positivity
    linarith
  have hcomb_id :
      ((1 - α * γ) ^ 2 * dk_sq + (α * γ) ^ 2 * d0_sq +
        (α * γ) * (1 - α * γ) * (dk_sq + d0_sq) +
        (1 - α * γ) * (S_div + 2 * L * γ ^ 2 * S_g + 2 * γ * S_ws - μ * γ * dk_sq) +
        (α * γ) * (S_dev + 2 * L * γ ^ 2 * S_g + 2 * γ * S_ws - μ * γ * dk_sq) +
        2 * L * γ ^ 2 * S_g) =
      (1 - γ * (α + μ)) * dk_sq + (α * γ) * d0_sq +
        (4 * L * γ ^ 2 * S_g + 2 * γ * S_ws) +
        (1 - α * γ) * S_div + (α * γ) * S_dev := by ring
  have hSdiv_id : (1 - α * γ) * S_div + S_div = (2 - α * γ) * S_div := by ring
  linarith

private theorem fedProx_strongly_convex_u_norm_sq_le {p : Fin C → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i : Fin C, p i = 1) {α L μ γ : ℝ} (hα : 0 < α) (hL : 0 < L) (hμ : 0 < μ)
    (hγ0 : 0 < γ) (hγL : γ ≤ 1 / (2 * L)) (hγαμ : γ ≤ 1 / (α + μ))
    {f : Fin C → EuclideanSpace ℝ (Fin D) → ℝ}
    (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradient (f i)))
    (hf_sc : ∀ i, StrongConvexOn Set.univ μ (f i)) (w0_r : EuclideanSpace ℝ (Fin D))
    (w_i : Fin C → EuclideanSpace ℝ (Fin D)) (wstar : EuclideanSpace ℝ (Fin D))
    (hmin_g : IsMinOn (globalObj p f) Set.univ wstar) (wstar_i : Fin C → EuclideanSpace ℝ (Fin D))
    (hmin_i : ∀ i, IsMinOn (f i) Set.univ (wstar_i i)) :
    let Γ := statisticalHeterogeneity p f wstar wstar_i
    let wbar := ∑ i : Fin C, p i • w_i i
    let u := (1 - α * γ) • (wbar - wstar) + (α * γ) • (w0_r - wstar) -
      γ • ∑ i : Fin C, p i • gradient (f i) (w_i i)
    ‖u‖ ^ 2 ≤ (1 - γ * (α + μ)) * ‖wbar - wstar‖ ^ 2 + (α * γ) * ‖w0_r - wstar‖ ^ 2 +
      6 * γ ^ 2 * L * Γ + (2 - α * γ) * ∑ i : Fin C, p i * ‖wbar - w_i i‖ ^ 2 +
      (α * γ) * ∑ i : Fin C, p i * ‖w0_r - w_i i‖ ^ 2 := by
  intro Γ wbar u
  set c := α * γ
  have hc0 : 0 ≤ c := mul_nonneg hα.le hγ0.le
  have h1c0 : 0 ≤ 1 - c := by
    have := mul_le_mul_of_nonneg_right hγαμ (add_pos hα hμ).le
    rw [one_div_mul_cancel (add_pos hα hμ).ne'] at this
    exact (add_nonneg (sub_nonneg.mpr this) (mul_nonneg hμ.le hγ0.le)).trans_eq
      (by simp [c]; ring)
  set dk := wbar - wstar
  set d0 := w0_r - wstar
  set gbar := ∑ i : Fin C, p i • gradient (f i) (w_i i)
  set S_g := ∑ i : Fin C, p i * (f i (w_i i) - f i (wstar_i i))
  set S_ws := ∑ i : Fin C, p i * (f i wstar - f i (w_i i))
  set S_div := ∑ i : Fin C, p i * ‖wbar - w_i i‖ ^ 2
  set S_dev := ∑ i : Fin C, p i * ‖w0_r - w_i i‖ ^ 2
  set Δ_bar := globalObj p f wbar - globalObj p f wstar
  set S_fdiff := ∑ i : Fin C, p i * (f i wbar - f i (w_i i))
  have hexp_u : ‖u‖ ^ 2 = (1 - c) ^ 2 * ‖dk‖ ^ 2 + c ^ 2 * ‖d0‖ ^ 2 + 2 * c * (1 - c) *
      ⟪dk, d0⟫ + (-2 * γ * (1 - c) * ⟪dk, gbar⟫) + (-2 * γ * c * ⟪d0, gbar⟫) +
      γ ^ 2 * ‖gbar‖ ^ 2 := by
    rw [show u = ((1 - c) • dk + c • d0) - γ • gbar from rfl, norm_sub_sq_real, norm_add_sq_real,
      norm_smul, norm_smul, norm_smul, inner_add_left, inner_smul_left, inner_smul_left,
      inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_right]
    simp only [Real.norm_eq_abs, conj_trivial, mul_pow, sq_abs]
    ring
  have ha1 : 2 * c * (1 - c) * ⟪dk, d0⟫ ≤ c * (1 - c) * (‖dk‖ ^ 2 + ‖d0‖ ^ 2) :=
    (by ring : 2 * c * (1 - c) * ⟪dk, d0⟫ = c * (1 - c) * (2 * ⟪dk, d0⟫)).le.trans
      (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖dk - d0‖, norm_sub_sq_real dk d0])
        (mul_nonneg hc0 h1c0))
  have h_dk_norm : ‖dk‖ ^ 2 ≤ ∑ i : Fin C, p i * ‖w_i i - wstar‖ ^ 2 := by
    rw [show dk = ∑ i : Fin C, p i • (w_i i - wstar) by
      simp only [dk, wbar, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul]]
    exact norm_sq_convex_sum_le Finset.univ p _ (fun i _ ↦ hp i) hsum
  have hgrad_sq : ∀ i : Fin C,
      ‖gradient (f i) (w_i i)‖ ^ 2 ≤ 2 * L * (f i (w_i i) - f i (wstar_i i)) := fun i ↦
    (hf_sm i).norm_grad_sq_le_two_mul_sub_of_isMin (hmin_i i) (w_i i)
  have h_anchor : ∀ wref, -2 * γ * ⟪wref - wstar, gbar⟫ ≤ ∑ i : Fin C, p i * ‖wref - w_i i‖ ^ 2 +
      2 * L * γ ^ 2 * S_g + 2 * γ * S_ws - μ * γ * ‖dk‖ ^ 2 := fun wref ↦ by
    have hterm : ∀ i : Fin C, -2 * γ * ⟪wref - wstar, gradient (f i) (w_i i)⟫ ≤
        ‖wref - w_i i‖ ^ 2 + 2 * L * γ ^ 2 * (f i (w_i i) - f i (wstar_i i)) +
          2 * γ * (f i wstar - f i (w_i i)) - μ * γ * ‖w_i i - wstar‖ ^ 2 := fun i ↦ by
      have hsplit : -2 * γ * ⟪wref - wstar, gradient (f i) (w_i i)⟫ =
          2 * γ * ⟪w_i i - wref, gradient (f i) (w_i i)⟫ +
            2 * γ * ⟪wstar - w_i i, gradient (f i) (w_i i)⟫ := by
        have hvec : -(wref - wstar) = (w_i i - wref) + (wstar - w_i i) := by abel
        rw [show -2 * γ * ⟪wref - wstar, gradient (f i) (w_i i)⟫ =
          2 * γ * ⟪-(wref - wstar), gradient (f i) (w_i i)⟫ by rw [inner_neg_left]; ring]
        rw [hvec, inner_add_left]
        ring
      have h1 := two_gamma_inner_le hγ0 (w_i i - wref) (gradient (f i) (w_i i))
      rw [norm_sub_rev (w_i i) wref] at h1
      have hgrad_m : γ ^ 2 * ‖gradient (f i) (w_i i)‖ ^ 2 ≤
          2 * L * γ ^ 2 * (f i (w_i i) - f i (wstar_i i)) :=
        (mul_le_mul_of_nonneg_left (hgrad_sq i) (sq_nonneg γ)).trans_eq (by ring)
      have hsc := strongConvexOn_tangent_le (differentiable_of_hasLipschitzGrad (hf_sm i))
        (hf_sc i) (w_i i) wstar
      rw [real_inner_comm, norm_sub_rev wstar (w_i i)] at hsc
      have hsc_m := mul_le_mul_of_nonneg_left hsc (by positivity : 0 ≤ 2 * γ)
      have hsc_lhs : 2 * γ * (f i (w_i i) + ⟪wstar - w_i i, gradient (f i) (w_i i)⟫ +
          μ / 2 * ‖w_i i - wstar‖ ^ 2) =
          2 * γ * f i (w_i i) + 2 * γ * ⟪wstar - w_i i, gradient (f i) (w_i i)⟫ +
            μ * γ * ‖w_i i - wstar‖ ^ 2 := by ring
      have hsc_rhs : 2 * γ * f i wstar - 2 * γ * f i (w_i i) =
          2 * γ * (f i wstar - f i (w_i i)) := by ring
      linarith
    have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
      mul_le_mul_of_nonneg_left (hterm i) (hp i)
    simp_rw [mul_sub (p _), mul_add (p _), Finset.sum_sub_distrib, Finset.sum_add_distrib]
      at hsum_le
    simp_rw [show ∀ i, p i * (-2 * γ * ⟪wref - wstar, gradient (f i) (w_i i)⟫) = (-2 * γ) *
        ⟪wref - wstar, p i • gradient (f i) (w_i i)⟫ from fun i ↦ by rw [inner_smul_right]; ring,
      ← Finset.mul_sum, ← inner_sum, mul_left_comm (p _) (2 * L * γ ^ 2),
      mul_left_comm (p _) (2 * γ), mul_left_comm (p _) (μ * γ), ← Finset.mul_sum] at hsum_le
    dsimp only [gbar, S_g, S_ws] at *
    linarith [mul_le_mul_of_nonneg_left h_dk_norm (mul_nonneg hμ.le hγ0.le)]
  have ha2 : -2 * γ * (1 - c) * ⟪dk, gbar⟫ ≤
      (1 - c) * (S_div + 2 * L * γ ^ 2 * S_g + 2 * γ * S_ws - μ * γ * ‖dk‖ ^ 2) :=
    (by ring : -2 * γ * (1 - c) * ⟪dk, gbar⟫ = (1 - c) * (-2 * γ * ⟪dk, gbar⟫)).le.trans
      (mul_le_mul_of_nonneg_left (h_anchor wbar) h1c0)
  have ha3 : -2 * γ * c * ⟪d0, gbar⟫ ≤
      c * (S_dev + 2 * L * γ ^ 2 * S_g + 2 * γ * S_ws - μ * γ * ‖dk‖ ^ 2) :=
    (by ring : -2 * γ * c * ⟪d0, gbar⟫ = c * (-2 * γ * ⟪d0, gbar⟫)).le.trans
      (mul_le_mul_of_nonneg_left (h_anchor w0_r) hc0)
  have ha42 : γ ^ 2 * ‖gbar‖ ^ 2 ≤ 2 * L * γ ^ 2 * S_g := by
    have hsm : ∑ i : Fin C, p i * ‖gradient (f i) (w_i i)‖ ^ 2 ≤ 2 * L * S_g := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        (mul_le_mul_of_nonneg_left (hgrad_sq i) (hp i)).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left ((norm_sq_convex_sum_le Finset.univ p _ (fun i _ ↦ hp i)
      hsum).trans hsm) (sq_nonneg γ)).trans_eq (by ring)
  have h1_2L0 : 0 ≤ 1 - 2 * L * γ := by
    have := mul_le_mul_of_nonneg_left hγL (by positivity : (0 : ℝ) ≤ 2 * L)
    rw [mul_one_div, div_self (by positivity : 2 * L ≠ 0)] at this
    exact sub_nonneg.mpr this
  have hΓ_eq : S_g + S_ws = Γ := by
    simp only [S_g, S_ws, Γ, statisticalHeterogeneity_def, globalObj_def, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hSws_eq : S_ws = S_fdiff - Δ_bar := by
    simp only [S_ws, Δ_bar, S_fdiff, globalObj_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hconv_term : 2 * γ * (1 - 2 * L * γ) * S_fdiff ≤
      (1 - 2 * L * γ) * S_div + 2 * L * γ ^ 2 * (1 - 2 * L * γ) * (Δ_bar + Γ) := by
    have hinner_f : ∀ i : Fin C, 2 * γ * (f i wbar - f i (w_i i)) ≤
        ‖wbar - w_i i‖ ^ 2 + 2 * L * γ ^ 2 * (f i wbar - f i (wstar_i i)) := fun i ↦ by
      have hc := convex_tangent_le_of_strongConvexOn hμ.le
        (differentiable_of_hasLipschitzGrad (hf_sm i)) (hf_sc i) wbar (w_i i)
      have hneg : ⟪gradient (f i) wbar, w_i i - wbar⟫ = -⟪gradient (f i) wbar, wbar - w_i i⟫ := by
        rw [← neg_sub wbar (w_i i), inner_neg_right]
      have hc_m := mul_le_mul_of_nonneg_left (by linarith :
        f i wbar - f i (w_i i) ≤ ⟪gradient (f i) wbar, wbar - w_i i⟫) (by positivity : 0 ≤ 2 * γ)
      have h1 := two_gamma_inner_le hγ0 (wbar - w_i i) (gradient (f i) wbar)
      rw [real_inner_comm] at h1
      have hgrad_m : γ ^ 2 * ‖gradient (f i) wbar‖ ^ 2 ≤
          2 * L * γ ^ 2 * (f i wbar - f i (wstar_i i)) :=
        (mul_le_mul_of_nonneg_left
          ((hf_sm i).norm_grad_sq_le_two_mul_sub_of_isMin (hmin_i i) wbar)
          (sq_nonneg γ)).trans_eq (by ring)
      linarith
    have hsum_f := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
      mul_le_mul_of_nonneg_left (hinner_f i) (hp i)
    simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm (p _) (2 * γ),
      mul_left_comm (p _) (2 * L * γ ^ 2), ← Finset.mul_sum, show ∑ i : Fin C,
        p i * (f i wbar - f i (wstar_i i)) = Δ_bar + Γ by
      simp only [Δ_bar, Γ, statisticalHeterogeneity_def, globalObj_def, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring] at hsum_f
    have hbase : 2 * γ * S_fdiff ≤ S_div + 2 * L * γ ^ 2 * (Δ_bar + Γ) := by
      dsimp only [S_fdiff, S_div] at *
      linarith
    exact (by ring : 2 * γ * (1 - 2 * L * γ) * S_fdiff =
      (1 - 2 * L * γ) * (2 * γ * S_fdiff)).le.trans
      ((mul_le_mul_of_nonneg_left hbase h1_2L0).trans_eq (by ring))
  exact fedProx_sc_algebraic_combine hL.le hγ0.le h1_2L0
    (sub_nonneg.mpr (hmin_g (Set.mem_univ wbar))) (statisticalHeterogeneity_nonneg hp wstar hmin_i)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i) (sq_nonneg _))
    hΓ_eq hSws_eq hexp_u ha1 ha2 ha3 ha42 hconv_term

private theorem fedProx_strongly_convex_step_le [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {α L μ G σ : ℝ} {γ : ℕ → ℝ} {E t k : ℕ}
    (hα : 0 < α) (hL : 0 < L) (hμ : 0 < μ) (hγ0 : 0 < γ t) (hγL : γ t ≤ 1 / (2 * L))
    (hγαμ : γ t ≤ 1 / (α + μ)) (hk : k < E) {p : Fin C → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i : Fin C, p i = 1) {f : Fin C → EuclideanSpace ℝ (Fin D) → ℝ}
    (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradient (f i)))
    (hf_sc : ∀ i, StrongConvexOn Set.univ μ (f i))
    (w0 : EuclideanSpace ℝ (Fin D))
    {g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)}
    (hg_meas : ∀ i, Measurable (Function.uncurry (g i)))
    {ξ : ℕ → ℕ → Fin C → Ω → Ξ} (hξ_meas : ∀ t' k' i, Measurable (ξ t' k' i))
    (hξ_indep : iIndepFun (fun idx : ℕ × ℕ × Fin C ↦ ξ idx.1 idx.2.1 idx.2.2) ℙ)
    (h_unbiased : ∀ i w, ∫ ω, g i w (ξ t k i ω) ∂ℙ = gradient (f i) w)
    (h_int_g : ∀ i w, Integrable (fun ω ↦ g i w (ξ t k i ω)) ℙ)
    (h_var : ∀ i w, ∫ ω, ‖g i w (ξ t k i ω) - gradient (f i) w‖ ^ 2 ∂ℙ ≤ σ ^ 2)
    (hg_L2 : ∀ t' k' i, (t' < t ∧ k' < E) ∨ (t' = t ∧ k' < E) → Integrable (fun ω ↦
      ‖g i (fedProxLocal p α γ E w0 g ξ t' k' i ω) (ξ t' k' i ω)‖ ^ 2) ℙ)
    (hG : ∀ m < E, ∀ i, ∫ ω,
      ‖g i (fedProxLocal p α γ E w0 g ξ t m i ω) (ξ t m i ω)‖ ^ 2 ∂ℙ ≤ G ^ 2) :
    let wstar := uniqueMinimizer hμ (strongConvexOn_globalObj hp hsum hf_sc)
    let wstar_i := fun i ↦ uniqueMinimizer hμ (hf_sc i)
    let Γ := statisticalHeterogeneity p f wstar wstar_i
    let S := weightSqSum p
    (∫ ω, ‖fedProxAvg p α γ E w0 g ξ t (k + 1) ω - wstar‖ ^ 2 ∂ℙ) ≤
      (1 - γ t * (α + μ)) * (∫ ω, ‖fedProxAvg p α γ E w0 g ξ t k ω - wstar‖ ^ 2 ∂ℙ) +
        (α * γ t) * (∫ ω, ‖fedProxAvg p α γ E w0 g ξ t 0 ω - wstar‖ ^ 2 ∂ℙ) +
        ((γ t) ^ 2 * σ ^ 2 * S + 6 * (γ t) ^ 2 * L * Γ + 8 * (γ t) ^ 2 * (E : ℝ) ^ 2 * G ^ 2) :=
  by
  intro wstar wstar_i Γ S
  let wbar := fedProxAvg p α γ E w0 g ξ t
  let wloc := fedProxLocal p α γ E w0 g ξ t k
  obtain ⟨hwbar_k_L2, hwbar_0_L2, _, hw_L2⟩ := fedProx_step_L2 hk hg_meas hξ_meas hg_L2
  let u := fun ω ↦ (1 - α * γ t) • (wbar k ω - wstar) + (α * γ t) • (wbar 0 ω - wstar) -
    γ t • ∑ i : Fin C, p i • gradient (f i) (wloc i ω)
  let e_noise := fun ω ↦
    ∑ i : Fin C, p i • (g i (wloc i ω) (ξ t k i ω) - gradient (f i) (wloc i ω))
  have hdecomp : ∀ ω, wbar (k + 1) ω - wstar = u ω - γ t • e_noise ω := fun ω ↦ by
    have he_s : e_noise ω = (∑ i : Fin C, p i • g i (wloc i ω) (ξ t k i ω)) -
        (∑ i : Fin C, p i • gradient (f i) (wloc i ω)) := by
      simp only [e_noise, smul_sub, Finset.sum_sub_distrib]
    dsimp only [wbar, wloc, u]
    rw [fedProxAvg_succ, he_s]
    module
  have hu_dep := ((((dependsOnlyOn_fedProxAvg p α γ E w0 hg_meas ξ t k).sub
    (dependsOnlyOn_const ξ (pastIndices C E t k) wstar)).const_smul (1 - α * γ t)).add
    ((((dependsOnlyOn_fedProxAvg p α γ E w0 hg_meas ξ t 0).mono
      (pastIndices_mono_round C E t t k le_rfl)).sub
      (dependsOnlyOn_const ξ (pastIndices C E t k) wstar)).const_smul (α * γ t))).sub
    ((DependsOnlyOn.finsetSum Finset.univ fun i _ ↦ ((dependsOnlyOn_fedProxLocal p α γ E w0
      hg_meas ξ t k i).comp (hf_sm i).continuous_grad.measurable).const_smul (p i)).const_smul
      (γ t))
  have hu_L2 := (((hwbar_k_L2.sub (memLp_const wstar)).const_smul (1 - α * γ t)).add
    ((hwbar_0_L2.sub (memLp_const wstar)).const_smul (α * γ t))).sub
    ((memLp_two_finsetSum Finset.univ fun i _ ↦
      (memLp_gradient_comp_of_hasLipschitzGrad (hf_sm i) (hw_L2 i)).const_smul (p i)).const_smul
      (γ t))
  obtain ⟨he_L2, hcross, hvar⟩ := fedProx_step_noise_ortho_and_var hf_sm hg_meas hξ_meas
    hξ_indep h_unbiased h_int_g h_var (fun i ↦ hg_L2 t k i (.inr ⟨rfl, hk⟩)) hw_L2 hu_dep hu_L2
  have hsq_exp : ∀ ω, ‖wbar (k + 1) ω - wstar‖ ^ 2 =
      ‖u ω‖ ^ 2 - 2 * γ t * ⟪u ω, e_noise ω⟫ + (γ t) ^ 2 * ‖e_noise ω‖ ^ 2 := fun ω ↦ by
    rw [hdecomp ω, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right, mul_pow, sq_abs]
    ring
  have hγ1_α : γ t ≤ 1 / α := hγαμ.trans (one_div_le_one_div_of_le hα (by linarith))
  obtain ⟨hdiv_int, hdev_int, hdiv_k, hdev_k⟩ := fedProx_weighted_div_dev_step_le hp hsum hk hα
    hγ0.le hγ1_α w0 hg_meas hξ_meas hg_L2 hG hwbar_k_L2 hwbar_0_L2 hw_L2
  have hu_pt : ∀ ω, ‖u ω‖ ^ 2 ≤ (1 - γ t * (α + μ)) * ‖wbar k ω - wstar‖ ^ 2 +
      (α * γ t) * ‖wbar 0 ω - wstar‖ ^ 2 + 6 * (γ t) ^ 2 * L * Γ +
      (2 - α * γ t) * ∑ i : Fin C, p i * ‖wbar k ω - wloc i ω‖ ^ 2 +
      (α * γ t) * ∑ i : Fin C, p i * ‖wloc i ω - wbar 0 ω‖ ^ 2 := fun ω ↦ by
    have hpt := fedProx_strongly_convex_u_norm_sq_le hp hsum hα hL hμ hγ0 hγL hγαμ hf_sm hf_sc
      (wbar 0 ω) (fun i ↦ wloc i ω) wstar
      (uniqueMinimizer_isMinOn hμ (strongConvexOn_globalObj hp hsum hf_sc))
      wstar_i (fun i ↦ uniqueMinimizer_isMinOn hμ (hf_sc i))
    dsimp only at hpt
    simp_rw [show ∑ i : Fin C, p i • wloc i ω = wbar k ω from (fedProxAvg_def ..).symm,
      fun i ↦ norm_sub_rev (wbar 0 ω) (wloc i ω)] at hpt
    exact hpt
  have hcomb := integral_sc_step_combine (integrable_norm_sq_of_memLp_two hu_L2)
    (integrable_inner_of_memLp_two hu_L2 he_L2) (integrable_norm_sq_of_memLp_two he_L2)
    (integrable_norm_sq_of_memLp_two (hwbar_k_L2.sub (memLp_const wstar)))
    (integrable_norm_sq_of_memLp_two (hwbar_0_L2.sub (memLp_const wstar)))
    hdiv_int hdev_int hcross hsq_exp hu_pt
  have hk2 : (k : ℝ) ^ 2 ≤ (E : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg k) (Nat.cast_le.mpr hk.le) 2
  have hdiv_sum : ∫ ω, ∑ i : Fin C, p i * ‖wbar k ω - wloc i ω‖ ^ 2 ∂ℙ ≤
      4 * (γ t) ^ 2 * (E : ℝ) ^ 2 * G ^ 2 :=
    hdiv_k.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hk2 (by positivity : 0 ≤ 4 * (γ t) ^ 2)) (sq_nonneg G))
  have hdev_sum : ∫ ω, ∑ i : Fin C, p i * ‖wloc i ω - wbar 0 ω‖ ^ 2 ∂ℙ ≤
      (γ t) ^ 2 * (E : ℝ) ^ 2 * G ^ 2 :=
    hdev_k.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hk2 (sq_nonneg (γ t))) (sq_nonneg G))
  have h2α_nn : 0 ≤ 2 - α * γ t := by
    have := mul_le_mul_of_nonneg_left hγ1_α hα.le
    rw [mul_one_div, div_self hα.ne'] at this
    linarith
  have h8 : (2 - α * γ t) * (4 * (γ t) ^ 2 * (E : ℝ) ^ 2 * G ^ 2) +
      (α * γ t) * ((γ t) ^ 2 * (E : ℝ) ^ 2 * G ^ 2) ≤ 8 * (γ t) ^ 2 * (E : ℝ) ^ 2 * G ^ 2 := by
    have : 0 ≤ (γ t) ^ 2 * (E : ℝ) ^ 2 * G ^ 2 := by positivity
    nlinarith [mul_nonneg hα.le hγ0.le]
  have hdiv_m := mul_le_mul_of_nonneg_left hdiv_sum h2α_nn
  have hdev_m := mul_le_mul_of_nonneg_left hdev_sum (mul_nonneg hα.le hγ0.le)
  have hvar_m : (γ t) ^ 2 * ∫ ω, ‖e_noise ω‖ ^ 2 ∂ℙ ≤ (γ t) ^ 2 * σ ^ 2 * S :=
    (mul_le_mul_of_nonneg_left hvar (sq_nonneg (γ t))).trans_eq (by ring)
  dsimp only [wbar, wloc, e_noise] at hcomb hdiv_m hdev_m hvar_m
  simp only [Pi.sub_apply] at hcomb
  linarith

/-- **Lemma A.3** (`analysis_fedprox.tex`, `lemma:single_round_global_progress`):
for `γ_t ≤ min (1 / (2 L)) (1 / (α + μ))` and `1 ≤ E`, one round of FedProx satisfies
`κ ≤ 1 - γ_t μ` and `𝔼‖w̄_{t+1, 0} - w⋆‖² ≤ κ 𝔼‖w̄_{t, 0} - w⋆‖² + A`. -/
theorem lemma_fedprox_single_round_global_progress [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {α L μ G σ : ℝ} {γ : ℕ → ℝ} {E t : ℕ} (hα : 0 < α)
    (hL : 0 < L) (hμ : 0 < μ) (hE : 1 ≤ E) (hγ0 : 0 < γ t)
    (hγ_le : γ t ≤ min (1 / (2 * L)) (1 / (α + μ))) {p : Fin C → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i : Fin C, p i = 1) {f : Fin C → EuclideanSpace ℝ (Fin D) → ℝ}
    (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradient (f i)))
    (hf_sc : ∀ i, StrongConvexOn Set.univ μ (f i))
    (w0 : EuclideanSpace ℝ (Fin D))
    {g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)}
    (hg_meas : ∀ i, Measurable (Function.uncurry (g i)))
    {ξ : ℕ → ℕ → Fin C → Ω → Ξ} (hξ_meas : ∀ t' k' i, Measurable (ξ t' k' i))
    (hξ_indep : iIndepFun (fun idx : ℕ × ℕ × Fin C ↦ ξ idx.1 idx.2.1 idx.2.2) ℙ)
    (h_unbiased : ∀ k < E, ∀ i w, ∫ ω, g i w (ξ t k i ω) ∂ℙ = gradient (f i) w)
    (h_int_g : ∀ k < E, ∀ i w, Integrable (fun ω ↦ g i w (ξ t k i ω)) ℙ)
    (h_var : ∀ k < E, ∀ i w, ∫ ω, ‖g i w (ξ t k i ω) - gradient (f i) w‖ ^ 2 ∂ℙ ≤ σ ^ 2)
    (hg_L2 : ∀ t' k' i, (t' < t ∧ k' < E) ∨ (t' = t ∧ k' < E) → Integrable (fun ω ↦
      ‖g i (fedProxLocal p α γ E w0 g ξ t' k' i ω) (ξ t' k' i ω)‖ ^ 2) ℙ)
    (hG : ∀ k < E, ∀ i, ∫ ω,
      ‖g i (fedProxLocal p α γ E w0 g ξ t k i ω) (ξ t k i ω)‖ ^ 2 ∂ℙ ≤ G ^ 2) :
    let wstar := uniqueMinimizer hμ (strongConvexOn_globalObj hp hsum hf_sc)
    let wstar_i := fun i ↦ uniqueMinimizer hμ (hf_sc i)
    let Γ := statisticalHeterogeneity p f wstar wstar_i
    let S := weightSqSum p
    let κ := (α + μ * (1 - γ t * (α + μ)) ^ E) / (α + μ)
    let A := (γ t) ^ 2 * (E : ℝ) * σ ^ 2 * S + 6 * (γ t) ^ 2 * L * (E : ℝ) * Γ +
      8 * (γ t) ^ 2 * (E : ℝ) ^ 3 * G ^ 2
    κ ≤ 1 - γ t * μ ∧ (∫ ω, ‖fedProxAvg p α γ E w0 g ξ (t + 1) 0 ω - wstar‖ ^ 2 ∂ℙ) ≤
      κ * (∫ ω, ‖fedProxAvg p α γ E w0 g ξ t 0 ω - wstar‖ ^ 2 ∂ℙ) + A := by
  intro wstar wstar_i Γ S κ A
  have hγL := hγ_le.trans (min_le_left _ _)
  have hγαμ := hγ_le.trans (min_le_right _ _)
  refine ⟨fedProx_kappa_le hα hμ hE hγ0.le hγαμ, ?_⟩
  let a := 1 - γ t * (α + μ)
  let b := α * γ t
  let c := (γ t) ^ 2 * σ ^ 2 * S + 6 * (γ t) ^ 2 * L * Γ + 8 * (γ t) ^ 2 * (E : ℝ) ^ 2 * G ^ 2
  have ha0 : 0 ≤ a := by
    have := mul_le_mul_of_nonneg_right hγαμ (add_pos hα hμ).le
    rw [one_div_mul_cancel (add_pos hα hμ).ne'] at this
    linarith
  have ha1 : a < 1 := by linarith [mul_pos hγ0 (add_pos hα hμ)]
  have hΓ_ge := statisticalHeterogeneity_nonneg hp wstar
    fun i ↦ uniqueMinimizer_isMinOn hμ (hf_sc i)
  have hc0 : 0 ≤ c := by
    have := weightSqSum_nonneg p
    positivity
  let D_seq : ℕ → ℝ := fun k ↦ ∫ ω, ‖fedProxAvg p α γ E w0 g ξ t k ω - wstar‖ ^ 2 ∂ℙ
  have hstep : ∀ k < E, D_seq (k + 1) ≤ a * D_seq k + b * D_seq 0 + c := fun k hk ↦
    fedProx_strongly_convex_step_le hα hL hμ hγ0 hγL hγαμ hk hp hsum hf_sm hf_sc w0
      hg_meas hξ_meas hξ_indep (h_unbiased k hk) (h_int_g k hk) (h_var k hk) hg_L2 hG
  have hlin := linear_recurrence_le_of_lt ha0 ha1 hc0 hstep
  have hcoeff : a ^ E + b * ((1 - a ^ E) / (1 - a)) = κ := by
    rw [show 1 - a = γ t * (α + μ) by dsimp only [a]; ring]
    dsimp only [b, κ]
    field_simp [hγ0.ne', (add_pos hα hμ).ne']
    ring
  have hlink : fedProxAvg p α γ E w0 g ξ (t + 1) 0 = fedProxAvg p α γ E w0 g ξ t E :=
    funext fun ω ↦ by rw [fedProxAvg_zero hsum, fedProxRoundInit_succ_eq_avg_end]
  rw [hcoeff, show c * (E : ℝ) = A by dsimp only [c, A]; ring] at hlin
  dsimp only [D_seq] at hlin
  rwa [hlink]

/-- **Theorem 1** (`main.tex`, `theorem:convergence_fedprox_strongly_convex`):
strongly convex FedProx convergence with constant step size `γ = (2 E (α + L))⁻¹`. -/
theorem theorem_convergence_fedprox_strongly_convex [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] (hD : 0 < D) {α L μ G σ : ℝ} (hα : 0 < α)
    (hL : 0 < L) (hμ : 0 < μ) {E : ℕ} (hE : 1 ≤ E) {p : Fin C → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i : Fin C, p i = 1) {f : Fin C → EuclideanSpace ℝ (Fin D) → ℝ}
    (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradient (f i)))
    (hf_sc : ∀ i, StrongConvexOn Set.univ μ (f i))
    (w0 : EuclideanSpace ℝ (Fin D))
    {g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)}
    (hg_meas : ∀ i, Measurable (Function.uncurry (g i)))
    {ξ : ℕ → ℕ → Fin C → Ω → Ξ} (hξ_meas : ∀ t' k' i, Measurable (ξ t' k' i))
    (hξ_indep : iIndepFun (fun idx : ℕ × ℕ × Fin C ↦ ξ idx.1 idx.2.1 idx.2.2) ℙ) (t : ℕ)
    (h_unbiased : ∀ t' < t, ∀ k' < E, ∀ i w, ∫ ω, g i w (ξ t' k' i ω) ∂ℙ = gradient (f i) w)
    (h_int_g : ∀ t' < t, ∀ k' < E, ∀ i w, Integrable (fun ω ↦ g i w (ξ t' k' i ω)) ℙ)
    (h_var : ∀ t' < t, ∀ k' < E, ∀ i w,
      ∫ ω, ‖g i w (ξ t' k' i ω) - gradient (f i) w‖ ^ 2 ∂ℙ ≤ σ ^ 2)
    (hg_L2 : ∀ t' < t, ∀ k' < E, ∀ i, Integrable (fun ω ↦ ‖g i (fedProxLocal p α
      (fun _ ↦ (2 * (E : ℝ) * (α + L))⁻¹) E w0 g ξ t' k' i ω) (ξ t' k' i ω)‖ ^ 2) ℙ)
    (hG : ∀ t' < t, ∀ k' < E, ∀ i, ∫ ω, ‖g i (fedProxLocal p α
      (fun _ ↦ (2 * (E : ℝ) * (α + L))⁻¹) E w0 g ξ t' k' i ω) (ξ t' k' i ω)‖ ^ 2 ∂ℙ ≤ G ^ 2) :
    let Lα := α + L
    let γ : ℕ → ℝ := fun _ ↦ (2 * (E : ℝ) * Lα)⁻¹
    let wstar := uniqueMinimizer hμ (strongConvexOn_globalObj hp hsum hf_sc)
    let wstar_i := fun i ↦ uniqueMinimizer hμ (hf_sc i)
    let Γ := statisticalHeterogeneity p f wstar wstar_i
    let S := weightSqSum p
    let Δ := globalObj p f w0 - globalObj p f wstar
    (∫ ω, globalObj p f (fedProxAvg p α γ E w0 g ξ t 0 ω) ∂ℙ) - globalObj p f wstar ≤
      (L * Δ / μ) * (1 - μ / (3 * (L + α))) ^ t +
        (L / Lα) * (S * σ ^ 2 / (4 * μ) + 3 * L * Γ / (2 * μ) + 2 * (E : ℝ) ^ 2 * G ^ 2 / μ) :=
  by
  intro Lα γ wstar wstar_i Γ S Δ
  have hf_glob_sm := hasLipschitzGrad_globalObj hp hsum hf_sm
  have hf_glob_sc := strongConvexOn_globalObj hp hsum hf_sc
  have hμL : μ ≤ L := mu_le_L_of_hasLipschitzGrad_of_strongConvexOn hD hf_glob_sm hf_glob_sc
  have hE_pos : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.mpr (by omega)
  have hE1 : (1 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE
  have hLα : 0 < Lα := add_pos hα hL
  have hγ0 : 0 < γ 0 := by dsimp only [γ]; positivity
  have hγL : γ 0 ≤ 1 / (2 * L) := by
    dsimp only [γ, Lα]
    rw [one_div]
    exact inv_anti₀ (by positivity) (by nlinarith)
  have hγαμ : γ 0 ≤ 1 / (α + μ) := by
    dsimp only [γ, Lα]
    rw [one_div]
    exact inv_anti₀ (add_pos hα hμ) (by nlinarith)
  let κ := (α + μ * (1 - γ 0 * (α + μ)) ^ E) / (α + μ)
  let A := (γ 0) ^ 2 * (E : ℝ) * σ ^ 2 * S + 6 * (γ 0) ^ 2 * L * (E : ℝ) * Γ +
    8 * (γ 0) ^ 2 * (E : ℝ) ^ 3 * G ^ 2
  have hκ_ge : 0 ≤ κ := by
    have ha0 : 0 ≤ 1 - γ 0 * (α + μ) := by
      have := mul_le_mul_of_nonneg_right hγαμ (add_pos hα hμ).le
      rw [one_div_mul_cancel (add_pos hα hμ).ne'] at this
      linarith
    have := pow_nonneg ha0 E
    dsimp only [κ]
    positivity
  have hκ_lt : κ < 1 := by linarith [fedProx_kappa_le hα hμ hE hγ0.le hγαμ, mul_pos hγ0 hμ]
  have hΓ_ge := statisticalHeterogeneity_nonneg hp wstar
    fun i ↦ uniqueMinimizer_isMinOn hμ (hf_sc i)
  have hS_ge := weightSqSum_nonneg p
  have hA_ge : 0 ≤ A := by dsimp only [A]; positivity
  let D_round := fun r ↦ ∫ ω, ‖fedProxAvg p α γ E w0 g ξ r 0 ω - wstar‖ ^ 2 ∂ℙ
  have hD_unroll : ∀ r ≤ t, D_round r ≤ κ ^ r * D_round 0 + A * ∑ m ∈ Finset.range r, κ ^ m := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have hr_lt : r < t := hr
      have hstep := (lemma_fedprox_single_round_global_progress (γ := γ) (t := r) hα hL hμ hE
        hγ0 (le_min hγL hγαμ) hp hsum hf_sm hf_sc w0 hg_meas hξ_meas hξ_indep
        (h_unbiased r hr_lt) (h_int_g r hr_lt) (h_var r hr_lt)
        (fun t' k' i h ↦ h.elim (fun ⟨ht', hk'⟩ ↦ hg_L2 t' (lt_trans ht' hr_lt) k' hk' i)
          fun ⟨ht_eq, hk'⟩ ↦ ht_eq ▸ hg_L2 r hr_lt k' hk' i)
        (fun k' hk' i ↦ hG r hr_lt k' hk' i)).2
      simp only [show γ r = γ 0 from rfl] at hstep
      rw [Finset.sum_range_succ']
      simp only [pow_zero, pow_succ', ← Finset.mul_sum]
      exact (hstep.trans (add_le_add (mul_le_mul_of_nonneg_left (ih hr_lt.le) hκ_ge)
        le_rfl)).trans_eq (by ring)
  have hsum_geom : ∑ m ∈ Finset.range t, κ ^ m ≤ 1 / (γ 0 * μ) := by
    rw [geom_sum_eq hκ_lt.ne t, show (κ ^ t - 1) / (κ - 1) = (1 - κ ^ t) / (1 - κ) by
      field_simp [sub_ne_zero.mpr hκ_lt.ne, sub_ne_zero.mpr hκ_lt.ne.symm]; ring]
    exact (div_le_div_of_nonneg_left (sub_nonneg.mpr (pow_le_one₀ hκ_ge hκ_lt.le))
      (mul_pos hγ0 hμ) (by linarith [fedProx_kappa_le hα hμ hE hγ0.le hγαμ])).trans
      (div_le_div_of_nonneg_right (by linarith [pow_nonneg hκ_ge t]) (mul_pos hγ0 hμ).le)
  have hDt : D_round t ≤ κ ^ t * D_round 0 + A / (γ 0 * μ) := by
    have h2 := mul_le_mul_of_nonneg_left hsum_geom hA_ge
    rw [mul_one_div] at h2
    linarith [hD_unroll t le_rfl]
  have hD0_le : D_round 0 ≤ 2 * Δ / μ := by
    rw [show D_round 0 = ‖w0 - wstar‖ ^ 2 by
      dsimp only [D_round]
      simp_rw [show ∀ ω, fedProxAvg p α γ E w0 g ξ 0 0 ω = w0 from fun _ ↦ by
        rw [fedProxAvg_zero hsum, fedProxRoundInit_zero]]
      rw [integral_const, probReal_univ, one_smul], le_div_iff₀ hμ]
    have hqg := hf_glob_sc.half_mul_norm_sub_sq_le_of_isMin
      (uniqueMinimizer_isMinOn hμ hf_glob_sc) w0
    change μ / 2 * ‖w0 - wstar‖ ^ 2 ≤ Δ at hqg
    linarith
  have hwbar_t_L2 := memLp_two_fedProxAvg hg_meas hξ_meas fun t' k' i h ↦
    h.elim (fun ⟨ht', hk'⟩ ↦ hg_L2 t' ht' k' hk' i) fun ⟨_, hk'⟩ ↦ absurd hk' (Nat.not_lt_zero _)
  have hint_obj := integrable_comp_of_hasLipschitzGrad hf_glob_sm hwbar_t_L2
  have hobj_le : (∫ ω, globalObj p f (fedProxAvg p α γ E w0 g ξ t 0 ω) ∂ℙ) -
      globalObj p f wstar ≤ (L / 2) * D_round t := by
    have hm := integral_mono (hint_obj.sub (integrable_const _))
      ((integrable_norm_sq_of_memLp_two (hwbar_t_L2.sub (memLp_const wstar))).const_mul (L / 2))
      fun ω ↦ hf_glob_sm.sub_le_half_mul_norm_sub_sq_of_isMin
        (uniqueMinimizer_isMinOn hμ hf_glob_sc) _
    simp only [Pi.sub_apply] at hm
    rwa [integral_sub hint_obj (integrable_const _), integral_const, probReal_univ, one_smul,
      integral_const_mul] at hm
  have hκ_exp : κ ≤ 1 - μ / (3 * (L + α)) := by
    set z := (α + μ) / (2 * Lα)
    have hz_le : z ≤ 1 / 2 := by
      dsimp only [z, Lα]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hpow := one_sub_div_pow_le_inv_add (z := z) (div_pos (add_pos hα hμ) (by positivity)) hE
      (by linarith)
    rw [show z / (E : ℝ) = γ 0 * (α + μ) by dsimp only [z, γ]; field_simp [hE_pos.ne', hLα.ne']]
      at hpow
    have hκ_step : κ ≤ (α + μ * (1 / (1 + z))) / (α + μ) :=
      div_le_div_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hpow hμ.le])
        (add_pos hα hμ).le
    have halg : (α + μ * (1 / (1 + z))) / (α + μ) = 1 - μ / (3 * α + 2 * L + μ) := by
      dsimp only [z, Lα]
      have : 1 + (α + μ) / (2 * (α + L)) ≠ 0 := by positivity
      have : 3 * α + 2 * L + μ ≠ 0 := by positivity
      field_simp [this, (add_pos hα hμ).ne', hLα.ne']
      ring
    have hfrac : μ / (3 * (L + α)) ≤ μ / (3 * α + 2 * L + μ) :=
      div_le_div_of_nonneg_left hμ.le (by positivity : 0 < 3 * α + 2 * L + μ) (by linarith)
    linarith
  have hΔ_nn : 0 ≤ Δ := sub_nonneg.mpr (uniqueMinimizer_isMinOn hμ hf_glob_sc (Set.mem_univ w0))
  have hterm1 : (L / 2) * (κ ^ t * D_round 0) ≤ (L * Δ / μ) * (1 - μ / (3 * (L + α))) ^ t := by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD0_le (pow_nonneg hκ_ge t))
      (by positivity : 0 ≤ L / 2)
    have h2 : (L / 2) * (κ ^ t * (2 * Δ / μ)) = (L * Δ / μ) * κ ^ t := by
      field_simp [hμ.ne']
    have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hκ_ge hκ_exp t)
      (by positivity : 0 ≤ L * Δ / μ)
    linarith
  have hterm2 : (L / 2) * (A / (γ 0 * μ)) =
      (L / Lα) * (S * σ ^ 2 / (4 * μ) + 3 * L * Γ / (2 * μ) + 2 * (E : ℝ) ^ 2 * G ^ 2 / μ) := by
    dsimp only [A, γ]
    field_simp [hE_pos.ne', hLα.ne', hμ.ne']
    ring
  have hDt_m := (mul_le_mul_of_nonneg_left hDt (by positivity : 0 ≤ L / 2)).trans_eq
    (by ring : (L / 2) * (κ ^ t * D_round 0 + A / (γ 0 * μ)) =
      (L / 2) * (κ ^ t * D_round 0) + (L / 2) * (A / (γ 0 * μ)))
  linarith

end FedProxStronglyConvex

end Papers.arxiv_2410_05545
