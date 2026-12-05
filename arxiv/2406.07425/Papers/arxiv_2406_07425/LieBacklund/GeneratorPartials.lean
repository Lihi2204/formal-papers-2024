module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marianna Euler, Norbert Euler, "On
   2nd-order fully-nonlinear equations with links to 3rd-order fully-nonlinear equations",
   arXiv:2406.07425 (v1), https://arxiv.org/abs/2406.07425v1, DOI:
   https://doi.org/10.46298/ocnmp.13765. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07425.LieBacklund.Jets

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Möbius-Rational Partials, Leading Coefficient ODE, and Inhomogeneous Drift Cancellation

This module provides the analytic partial-derivative computations and PDE cancellations used to
derive and verify the general third-order Lie-Bäcklund symmetry generator (`\label{LB-Gen3}`,
Proposition 1 item 2) of `arXiv:2406.07425v1` under standard Lean axioms:

- exact first-, second-, and third-order directional derivatives of
  `rationalSecondOrderRHS A B C` (`rationalSecondOrderRHS_partials`);
- integration of the leading $u_{xxx}$-coefficient determining equations on connected open product
  domains (`phi_eq_const_mul_rpow_div_cube`), yielding
  $\varphi = c_0 A^{3/2} / (u_{xx} + B)^3$;
- the inhomogeneous drift expression `chi0Expr`, its $C^3$ regularity (`chi0Expr_contDiffAt`), and
  exact algebraic cancellation of the $u_{xxx}^3$ and $u_{xxx}^2$ coefficients
  (`phi_chi0_eqD_cancel`).

## Main declarations

- `Papers.arxiv_2406_07425.rationalSecondOrderRHS_partials`
- `Papers.arxiv_2406_07425.phi_eq_const_mul_rpow_div_cube`
- `Papers.arxiv_2406_07425.chi0Expr`, `Papers.arxiv_2406_07425.chi0Expr_contDiffAt`,
  `Papers.arxiv_2406_07425.phi_chi0_eqD_cancel`

## Source correspondence

- `main.tex` (`arXiv:2406.07425v1`), Section 2, Proposition 1,
  item 2 (`\label{LB-Gen3}`, lines 470–498).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_07425

open Set Filter Topology

/-! ### Partials of `rationalSecondOrderRHS` -/

/-- Local $C^4$ regularity and exact directional derivatives of `rationalSecondOrderRHS A B C`
away from the denominator locus $u_2 + B(u_0, u_1) = 0$. -/
theorem rationalSecondOrderRHS_partials {A B C : ℝ → ℝ → ℝ} {u₀ u₁ u₂ : ℝ}
    (hA : ContDiffAt ℝ 4 (fun p : ℝ × ℝ ↦ A p.1 p.2) (u₀, u₁))
    (hB : ContDiffAt ℝ 4 (fun p : ℝ × ℝ ↦ B p.1 p.2) (u₀, u₁))
    (hC : ContDiffAt ℝ 4 (fun p : ℝ × ℝ ↦ C p.1 p.2) (u₀, u₁)) (hden : u₂ + B u₀ u₁ ≠ 0) :
    let F := rationalSecondOrderRHS A B C; let F₃ : ℝ × ℝ × ℝ → ℝ := fun p ↦ F p.1 p.2.1 p.2.2
    let p : ℝ × ℝ × ℝ := (u₀, u₁, u₂); let e₀ : ℝ × ℝ × ℝ := (1, 0, 0)
    let e₁ : ℝ × ℝ × ℝ := (0, 1, 0); let e₂ : ℝ × ℝ × ℝ := (0, 0, 1); let D := u₂ + B u₀ u₁
    ContDiffAt ℝ 4 F₃ p ∧
    dirDeriv F₃ e₂ p = A u₀ u₁ / D ^ 2 ∧
    dirDeriv F₃ e₁ p =
      (-partial2Ux A u₀ u₁ * D + A u₀ u₁ * partial2Ux B u₀ u₁) / D ^ 2 + partial2Ux C u₀ u₁ ∧
    dirDeriv (dirDeriv F₃ e₂) e₂ p = -2 * A u₀ u₁ / D ^ 3 ∧
    dirDeriv (dirDeriv F₃ e₀) e₂ p =
      (partial2U A u₀ u₁ * D - 2 * A u₀ u₁ * partial2U B u₀ u₁) / D ^ 3 ∧
    dirDeriv (dirDeriv F₃ e₁) e₂ p =
      (partial2Ux A u₀ u₁ * D - 2 * A u₀ u₁ * partial2Ux B u₀ u₁) / D ^ 3 ∧
    dirDeriv (dirDeriv (dirDeriv F₃ e₀) e₂) e₂ p =
      (-2 * partial2U A u₀ u₁ * D + 6 * A u₀ u₁ * partial2U B u₀ u₁) / D ^ 4 ∧
    dirDeriv (dirDeriv (dirDeriv F₃ e₁) e₂) e₂ p =
      (-2 * partial2Ux A u₀ u₁ * D + 6 * A u₀ u₁ * partial2Ux B u₀ u₁) / D ^ 4 := by
  intro F F₃ p e₀ e₁ e₂ D
  let π₁₂ : ℝ × ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1, q.2.1)
  have hπ : ContDiff ℝ 4 π₁₂ := by dsimp only [π₁₂]; fun_prop
  have hA₃ : ContDiffAt ℝ 4 (fun q : ℝ × ℝ × ℝ ↦ A q.1 q.2.1) p := by
    change ContDiffAt ℝ 4 ((fun q : ℝ × ℝ ↦ A q.1 q.2) ∘ π₁₂) p
    exact ContDiffAt.comp p hA hπ.contDiffAt
  have hB₃ : ContDiffAt ℝ 4 (fun q : ℝ × ℝ × ℝ ↦ B q.1 q.2.1) p := by
    change ContDiffAt ℝ 4 ((fun q : ℝ × ℝ ↦ B q.1 q.2) ∘ π₁₂) p
    exact ContDiffAt.comp p hB hπ.contDiffAt
  have hC₃ : ContDiffAt ℝ 4 (fun q : ℝ × ℝ × ℝ ↦ C q.1 q.2.1) p := by
    change ContDiffAt ℝ 4 ((fun q : ℝ × ℝ ↦ C q.1 q.2) ∘ π₁₂) p
    exact ContDiffAt.comp p hC hπ.contDiffAt
  have hden_fn : ContDiffAt ℝ 4 (fun q : ℝ × ℝ × ℝ ↦ q.2.2 + B q.1 q.2.1) p :=
    contDiffAt_snd.snd.add hB₃
  have hF₃ : ContDiffAt ℝ 4 F₃ p := by
    have heq : F₃ = fun q : ℝ × ℝ × ℝ ↦ -A q.1 q.2.1 / (q.2.2 + B q.1 q.2.1) + C q.1 q.2.1 := by
      ext q; exact rationalSecondOrderRHS_apply A B C q.1 q.2.1 q.2.2
    rw [heq]; exact (hA₃.neg.div hden_fn hden).add hC₃
  have hF2 : ContDiffAt ℝ 2 F₃ p := hF₃.of_le (by norm_num)
  have hd_e₂_c : ContDiffAt ℝ 3 (dirDeriv F₃ e₂) p := contDiffAt_dirDeriv hF₃ (by norm_num)
  have hd_e₂₂_c : ContDiffAt ℝ 2 (dirDeriv (dirDeriv F₃ e₂) e₂) p :=
    contDiffAt_dirDeriv hd_e₂_c (by norm_num)
  have hd_e₂_ev : dirDeriv F₃ e₂ =ᶠ[𝓝 p] fun q ↦ A q.1 q.2.1 / (q.2.2 + B q.1 q.2.1) ^ 2 := by
    filter_upwards [(hF₃.eventually (by norm_num)),
      hden_fn.continuousAt.eventually_ne hden] with q hFq hq_den
    rw [dirDeriv3_e₂ (hFq.differentiableAt (by norm_num))]
    have hd : HasDerivAt (fun w ↦ -A q.1 q.2.1 / (w + B q.1 q.2.1) + C q.1 q.2.1)
        (A q.1 q.2.1 / (q.2.2 + B q.1 q.2.1) ^ 2) q.2.2 := by
      convert ((((hasDerivAt_id q.2.2).add_const (B q.1 q.2.1)).inv hq_den).const_mul
        (-A q.1 q.2.1)).add_const (C q.1 q.2.1) using 1
      · ext w; simp [div_eq_mul_inv]
      · simp only [id_eq]; field_simp
    have hfn : (fun w ↦ F₃ (q.1, q.2.1, w)) =
        fun w ↦ -A q.1 q.2.1 / (w + B q.1 q.2.1) + C q.1 q.2.1 := by
      ext w; exact rationalSecondOrderRHS_apply A B C q.1 q.2.1 w
    rw [hfn, hd.deriv]
  have hd_e₂₂_ev : dirDeriv (dirDeriv F₃ e₂) e₂ =ᶠ[𝓝 p]
      fun q ↦ -2 * A q.1 q.2.1 / (q.2.2 + B q.1 q.2.1) ^ 3 := by
    filter_upwards [(hd_e₂_c.eventually (by norm_num)),
      hden_fn.continuousAt.eventually_ne hden, hd_e₂_ev.eventually_nhds] with q hdq hq_den heq
    rw [dirDeriv3_e₂ (hdq.differentiableAt (by norm_num))]
    have hfn : (fun w ↦ dirDeriv F₃ e₂ (q.1, q.2.1, w)) =ᶠ[𝓝 q.2.2]
        fun w ↦ A q.1 q.2.1 / (w + B q.1 q.2.1) ^ 2 :=
      ((continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)).tendsto).eventually
        heq
    have hd : HasDerivAt (fun w ↦ A q.1 q.2.1 / (w + B q.1 q.2.1) ^ 2)
        (-2 * A q.1 q.2.1 / (q.2.2 + B q.1 q.2.1) ^ 3) q.2.2 := by
      convert (((((hasDerivAt_id q.2.2).add_const (B q.1 q.2.1)).pow 2).inv
        (pow_ne_zero 2 hq_den)).const_mul (A q.1 q.2.1)) using 1
      · ext w; simp [div_eq_mul_inv]
      · simp only [Pi.pow_apply, id_eq]; field_simp; ring
    rw [hfn.deriv_eq, hd.deriv]
  obtain ⟨hA₀, hA₁⟩ := hasDerivAt_partial2_axes (hA.differentiableAt (by norm_num))
  obtain ⟨hB₀, hB₁⟩ := hasDerivAt_partial2_axes (hB.differentiableAt (by norm_num))
  have hC₁ := (hasDerivAt_partial2_axes (hC.differentiableAt (by norm_num))).2
  have hquot : ∀ {g h : ℝ → ℝ} {g' h' w₀ : ℝ} (k : ℕ),
      HasDerivAt g g' w₀ → HasDerivAt h h' w₀ → u₂ + h w₀ ≠ 0 →
      HasDerivAt (fun w ↦ g w / (u₂ + h w) ^ (k + 1))
        ((g' * (u₂ + h w₀) - (k + 1 : ℕ) * g w₀ * h') / (u₂ + h w₀) ^ (k + 2)) w₀ := by
    intro g h g' h' w₀ k hg hh hd
    convert hg.div ((hh.const_add u₂).pow (k + 1)) (pow_ne_zero (k + 1) hd) using 1
    simp only [Pi.pow_apply, Nat.add_sub_cancel]; rw [pow_succ]; field_simp; ring
  have hcomm_e22 : ∀ v : ℝ × ℝ × ℝ, dirDeriv (dirDeriv (dirDeriv F₃ v) e₂) e₂ p =
      dirDeriv (dirDeriv (dirDeriv F₃ e₂) e₂) v p := fun v ↦ by
    have h1 : dirDeriv (dirDeriv F₃ v) e₂ =ᶠ[𝓝 p] dirDeriv (dirDeriv F₃ e₂) v := by
      filter_upwards [hF2.eventually (by norm_num)] with q hq; exact dirDeriv_comm hq v e₂
    have ha : dirDeriv (dirDeriv (dirDeriv F₃ v) e₂) e₂ p =
        dirDeriv (dirDeriv (dirDeriv F₃ e₂) v) e₂ p := dirDeriv_congr_nhds h1
    exact ha.trans (dirDeriv_comm (hd_e₂_c.of_le (by norm_num)) v e₂)
  have hc0 : ContinuousAt (fun w ↦ (w, u₁, u₂)) u₀ := by fun_prop
  have hc1 : ContinuousAt (fun w ↦ (u₀, w, u₂)) u₁ := by fun_prop
  refine ⟨hF₃, hd_e₂_ev.eq_of_nhds, ?_, hd_e₂₂_ev.eq_of_nhds, ?_, ?_, ?_, ?_⟩
  · rw [dirDeriv3_e₁ (hF₃.differentiableAt (by norm_num))]
    have hfn : (fun w ↦ F₃ (u₀, w, u₂)) = fun w ↦ -A u₀ w / (u₂ + B u₀ w) + C u₀ w := by
      ext w; exact rationalSecondOrderRHS_apply A B C u₀ w u₂
    have hd : HasDerivAt (fun w ↦ -A u₀ w / (u₂ + B u₀ w) + C u₀ w)
        ((-partial2Ux A u₀ u₁ * D + A u₀ u₁ * partial2Ux B u₀ u₁) / D ^ 2 + partial2Ux C u₀ u₁)
        u₁ := by
      convert (hA₁.neg.div (hB₁.const_add u₂) hden).add hC₁ using 1
      simp only [Pi.neg_apply]; dsimp only [D]; field_simp; ring
    rw [hfn, hd.deriv]
  · have hev : (fun w ↦ dirDeriv F₃ e₂ (w, u₁, u₂)) =ᶠ[𝓝 u₀]
        fun w ↦ A w u₁ / (u₂ + B w u₁) ^ 2 := hd_e₂_ev.comp_tendsto hc0.tendsto
    rw [dirDeriv_comm hF2 e₀ e₂, dirDeriv3_e₀ (hd_e₂_c.differentiableAt (by norm_num)),
      hev.deriv_eq, (hquot 1 hA₀ hB₀ hden).deriv]; dsimp only [D]; norm_num
  · have hev : (fun w ↦ dirDeriv F₃ e₂ (u₀, w, u₂)) =ᶠ[𝓝 u₁]
        fun w ↦ A u₀ w / (u₂ + B u₀ w) ^ 2 := hd_e₂_ev.comp_tendsto hc1.tendsto
    rw [dirDeriv_comm hF2 e₁ e₂, dirDeriv3_e₁ (hd_e₂_c.differentiableAt (by norm_num)),
      hev.deriv_eq, (hquot 1 hA₁ hB₁ hden).deriv]; dsimp only [D]; norm_num
  · have hev : (fun w ↦ dirDeriv (dirDeriv F₃ e₂) e₂ (w, u₁, u₂)) =ᶠ[𝓝 u₀]
        fun w ↦ -2 * A w u₁ / (u₂ + B w u₁) ^ 3 := hd_e₂₂_ev.comp_tendsto hc0.tendsto
    rw [hcomm_e22 e₀, dirDeriv3_e₀ (hd_e₂₂_c.differentiableAt (by norm_num)),
      hev.deriv_eq, (hquot 2 (hA₀.const_mul (-2)) hB₀ hden).deriv]; dsimp only [D]; norm_num; ring
  · have hev : (fun w ↦ dirDeriv (dirDeriv F₃ e₂) e₂ (u₀, w, u₂)) =ᶠ[𝓝 u₁]
        fun w ↦ -2 * A u₀ w / (u₂ + B u₀ w) ^ 3 := hd_e₂₂_ev.comp_tendsto hc1.tendsto
    rw [hcomm_e22 e₁, dirDeriv3_e₁ (hd_e₂₂_c.differentiableAt (by norm_num)),
      hev.deriv_eq, (hquot 2 (hA₁.const_mul (-2)) hB₁ hden).deriv]; dsimp only [D]; norm_num; ring

/-! ### Leading coefficient $\varphi = c_0 A^{3/2} / (u_{xx} + B)^3$ -/

private lemma dirDeriv4_eq_zero_of_isOpen_prod {Iₓ I₀ I₁ I₂ : Set ℝ}
    (hIₓ : IsOpen Iₓ) (hI₀ : IsOpen I₀) (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂)
    (hcₓ : Iₓ.OrdConnected) (hc₀ : I₀.OrdConnected) (hc₁ : I₁.OrdConnected) (hc₂ : I₂.OrdConnected)
    (hneₓ : Iₓ.Nonempty) (hne₀ : I₀.Nonempty) (hne₁ : I₁.Nonempty) (hne₂ : I₂.Nonempty)
    {Φ : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hdx : ∀ x ∈ Iₓ, ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂, HasDerivAt (fun w ↦ Φ w u₀ u₁ u₂) 0 x)
    (hd₀ : ∀ x ∈ Iₓ, ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂, HasDerivAt (fun w ↦ Φ x w u₁ u₂) 0 u₀)
    (hd₁ : ∀ x ∈ Iₓ, ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂, HasDerivAt (fun w ↦ Φ x u₀ w u₂) 0 u₁)
    (hd₂ : ∀ x ∈ Iₓ, ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂, HasDerivAt (fun w ↦ Φ x u₀ u₁ w) 0 u₂) :
    ∃ c₀ : ℝ, ∀ x ∈ Iₓ, ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂, Φ x u₀ u₁ u₂ = c₀ := by
  obtain ⟨x₀, hx₀⟩ := hneₓ; obtain ⟨y₀, hy₀⟩ := hne₀
  obtain ⟨y₁, hy₁⟩ := hne₁; obtain ⟨y₂, hy₂⟩ := hne₂
  have step : ∀ {S : Set ℝ} (hS : IsOpen S) (hcS : S.OrdConnected) {y : ℝ} (hy : y ∈ S)
      {f : ℝ → ℝ}, (∀ w ∈ S, HasDerivAt f 0 w) → ∀ w ∈ S, f w = f y := by
    intro S hS hcS y hy f hfd
    obtain ⟨k, hk⟩ := hS.exists_is_const_of_deriv_eq_zero hcS.isPreconnected
      (fun w hw ↦ (hfd w hw).differentiableAt.differentiableWithinAt) (fun w hw ↦ (hfd w hw).deriv)
    exact fun w hw ↦ by rw [hk w hw, hk y hy]
  refine ⟨Φ x₀ y₀ y₁ y₂, fun x hx u₀ hu₀ u₁ hu₁ u₂ hu₂ ↦ ?_⟩
  rw [step hI₂ hc₂ hy₂ (hd₂ x hx u₀ hu₀ u₁ hu₁) u₂ hu₂,
    step hI₁ hc₁ hy₁ (fun w hw ↦ hd₁ x hx u₀ hu₀ w hw y₂ hy₂) u₁ hu₁,
    step hI₀ hc₀ hy₀ (fun w hw ↦ hd₀ x hx w hw y₁ hy₁ y₂ hy₂) u₀ hu₀,
    step hIₓ hcₓ hx₀ (fun w hw ↦ hdx w hw y₀ hy₀ y₁ hy₁ y₂ hy₂) x hx]

private lemma phi_quot_linear_pde_zero
    {A B C : ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ → ℝ → ℝ} {Φ₀ : ℝ → ℝ → ℝ → ℝ} {Iₓ I₀ I₁ I₂ : Set ℝ}
    (hIₓ : IsOpen Iₓ) (hI₀ : IsOpen I₀) (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂)
    (hA : ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ContDiffAt ℝ 4 (fun p : ℝ × ℝ ↦ A p.1 p.2) (u₀, u₁))
    (hB : ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ContDiffAt ℝ 4 (fun p : ℝ × ℝ ↦ B p.1 p.2) (u₀, u₁))
    (hC : ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ContDiffAt ℝ 4 (fun p : ℝ × ℝ ↦ C p.1 p.2) (u₀, u₁))
    (hA_pos : ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, 0 < A u₀ u₁)
    (hden : ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂, u₂ + B u₀ u₁ ≠ 0)
    (hφ_c : ∀ x ∈ Iₓ, ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂,
      ContDiffAt ℝ 2 (fun r : ℝ × ℝ × ℝ × ℝ ↦ φ r.1 r.2.1 r.2.2.1 r.2.2.2) (x, u₀, u₁, u₂))
    (hφ_form : ∀ x ∈ Iₓ, ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂,
      φ x u₀ u₁ u₂ = Φ₀ x u₀ u₁ * A u₀ u₁ ^ (3 / 2 : ℝ) / (u₂ + B u₀ u₁) ^ 3)
    (hΦ₀_da : ∀ x ∈ Iₓ, ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁,
      ContDiffAt ℝ 2 (fun s : ℝ × ℝ × ℝ ↦ Φ₀ s.1 s.2.1 s.2.2) (x, u₀, u₁))
    (hEqB : ∀ x ∈ Iₓ, ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂,
      let F₃ : ℝ × ℝ × ℝ → ℝ := fun p ↦ rationalSecondOrderRHS A B C p.1 p.2.1 p.2.2
      let φ₄ : ℝ × ℝ × ℝ × ℝ → ℝ := fun r ↦ φ r.1 r.2.1 r.2.2.1 r.2.2.2
      let p := (u₀, u₁, u₂); let r := (x, u₀, u₁, u₂)
      2 * dirDeriv F₃ (0, 0, 1) p * (dirDeriv φ₄ (1, 0, 0, 0) r +
          dirDeriv φ₄ (0, 1, 0, 0) r * u₁ + dirDeriv φ₄ (0, 0, 1, 0) r * u₂) =
        3 * (dirDeriv (dirDeriv F₃ (1, 0, 0)) (0, 0, 1) p * u₁ +
          dirDeriv (dirDeriv F₃ (0, 1, 0)) (0, 0, 1) p * u₂) * φ x u₀ u₁ u₂) :
    ∀ x ∈ Iₓ, ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂,
      deriv (fun w ↦ Φ₀ w u₀ u₁) x + deriv (fun w ↦ Φ₀ x w u₁) u₀ * u₁ +
        deriv (fun w ↦ Φ₀ x u₀ w) u₁ * u₂ = 0 := by
  intro x hx u₀ hu₀ u₁ hu₁ u₂ hu₂
  let φ₄ : ℝ × ℝ × ℝ × ℝ → ℝ := fun r ↦ φ r.1 r.2.1 r.2.2.1 r.2.2.2
  have hpd := rationalSecondOrderRHS_partials (hA u₀ hu₀ u₁ hu₁) (hB u₀ hu₀ u₁ hu₁)
    (hC u₀ hu₀ u₁ hu₁) (hden u₀ hu₀ u₁ hu₁ u₂ hu₂)
  have hD_ne := hden u₀ hu₀ u₁ hu₁ u₂ hu₂; have hA_p := hA_pos u₀ hu₀ u₁ hu₁
  have hφ_nhds : φ₄ =ᶠ[𝓝 (x, u₀, u₁, u₂)] fun r : ℝ × ℝ × ℝ × ℝ ↦
      Φ₀ r.1 r.2.1 r.2.2.1 * A r.2.1 r.2.2.1 ^ (3 / 2 : ℝ) /
        (r.2.2.2 + B r.2.1 r.2.2.1) ^ 3 :=
    Filter.Eventually.mono ((hIₓ.prod (hI₀.prod (hI₁.prod hI₂))).mem_nhds ⟨hx, hu₀, hu₁, hu₂⟩)
      fun r hr ↦ hφ_form r.1 hr.1 r.2.1 hr.2.1 r.2.2.1 hr.2.2.1 r.2.2.2 hr.2.2.2
  have hdφ_at := (hφ_c x hx u₀ hu₀ u₁ hu₁ u₂ hu₂).differentiableAt (by norm_num)
  have hΦ := (hΦ₀_da x hx u₀ hu₀ u₁ hu₁).differentiableAt (by norm_num)
  have hdΦ_x : HasDerivAt (fun w ↦ Φ₀ w u₀ u₁) (deriv (fun w ↦ Φ₀ w u₀ u₁) x) x := by
    simpa only [Function.comp_def, id_eq] using
      (hΦ.comp x ((hasDerivAt_id x).prodMk ((hasDerivAt_const x u₀).prodMk
        (hasDerivAt_const x u₁))).differentiableAt).hasDerivAt
  have hdΦ_0 : HasDerivAt (fun w ↦ Φ₀ x w u₁) (deriv (fun w ↦ Φ₀ x w u₁) u₀) u₀ := by
    simpa only [Function.comp_def, id_eq] using
      (hΦ.comp u₀ ((hasDerivAt_const u₀ x).prodMk ((hasDerivAt_id u₀).prodMk
        (hasDerivAt_const u₀ u₁))).differentiableAt).hasDerivAt
  have hdΦ_1 : HasDerivAt (fun w ↦ Φ₀ x u₀ w) (deriv (fun w ↦ Φ₀ x u₀ w) u₁) u₁ := by
    simpa only [Function.comp_def, id_eq] using
      (hΦ.comp u₁ ((hasDerivAt_const u₁ x).prodMk ((hasDerivAt_const u₁ u₀).prodMk
        (hasDerivAt_id u₁))).differentiableAt).hasDerivAt
  obtain ⟨hA_0, hA_1⟩ :=
    hasDerivAt_partial2_axes ((hA u₀ hu₀ u₁ hu₁).differentiableAt (by norm_num))
  obtain ⟨hB_0, hB_1⟩ :=
    hasDerivAt_partial2_axes ((hB u₀ hu₀ u₁ hu₁).differentiableAt (by norm_num))
  have hrp_half : A u₀ u₁ ^ (3 / 2 : ℝ) = A u₀ u₁ * A u₀ u₁ ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hA_p, Real.rpow_one]
  have hdx_val : dirDeriv φ₄ (1, 0, 0, 0) (x, u₀, u₁, u₂) =
      deriv (fun w ↦ Φ₀ w u₀ u₁) x * A u₀ u₁ ^ (3 / 2 : ℝ) / (u₂ + B u₀ u₁) ^ 3 := by
    have hev : (fun w ↦ φ₄ (w, u₀, u₁, u₂)) =ᶠ[𝓝 x]
        fun w ↦ Φ₀ w u₀ u₁ * A u₀ u₁ ^ (3 / 2 : ℝ) / (u₂ + B u₀ u₁) ^ 3 :=
      hφ_nhds.comp_tendsto (by fun_prop : ContinuousAt (fun w ↦ (w, u₀, u₁, u₂)) x).tendsto
    have h3 := ((hdΦ_x.mul_const (A u₀ u₁ ^ (3 / 2 : ℝ))).div_const
      ((u₂ + B u₀ u₁) ^ 3)).congr_of_eventuallyEq hev
    exact (dirDeriv4_hasDerivAt_0 hdφ_at).unique h3
  have hd0_val : dirDeriv φ₄ (0, 1, 0, 0) (x, u₀, u₁, u₂) =
      (deriv (fun w ↦ Φ₀ x w u₁) u₀ * A u₀ u₁ ^ (3 / 2 : ℝ) +
        Φ₀ x u₀ u₁ * ((3 / 2 : ℝ) * A u₀ u₁ ^ (1 / 2 : ℝ) * partial2U A u₀ u₁)) /
        (u₂ + B u₀ u₁) ^ 3 -
      3 * Φ₀ x u₀ u₁ * A u₀ u₁ ^ (3 / 2 : ℝ) * partial2U B u₀ u₁ / (u₂ + B u₀ u₁) ^ 4 := by
    have hev : (fun w ↦ φ₄ (x, w, u₁, u₂)) =ᶠ[𝓝 u₀]
        fun w ↦ Φ₀ x w u₁ * A w u₁ ^ (3 / 2 : ℝ) / (u₂ + B w u₁) ^ 3 :=
      hφ_nhds.comp_tendsto (by fun_prop : ContinuousAt (fun w ↦ (x, w, u₁, u₂)) u₀).tendsto
    have hdiv := ((hdΦ_0.fun_mul (hA_0.rpow_const (Or.inl hA_p.ne'))).div
      ((hB_0.const_add u₂).pow 3) (pow_ne_zero 3 hD_ne)).congr_of_eventuallyEq hev
    rw [(dirDeriv4_hasDerivAt_1 hdφ_at).unique hdiv]
    simp only [Nat.cast_ofNat]; norm_num; field_simp
  have hd1_val : dirDeriv φ₄ (0, 0, 1, 0) (x, u₀, u₁, u₂) =
      (deriv (fun w ↦ Φ₀ x u₀ w) u₁ * A u₀ u₁ ^ (3 / 2 : ℝ) +
        Φ₀ x u₀ u₁ * ((3 / 2 : ℝ) * A u₀ u₁ ^ (1 / 2 : ℝ) * partial2Ux A u₀ u₁)) /
        (u₂ + B u₀ u₁) ^ 3 -
      3 * Φ₀ x u₀ u₁ * A u₀ u₁ ^ (3 / 2 : ℝ) * partial2Ux B u₀ u₁ / (u₂ + B u₀ u₁) ^ 4 := by
    have hev : (fun w ↦ φ₄ (x, u₀, w, u₂)) =ᶠ[𝓝 u₁]
        fun w ↦ Φ₀ x u₀ w * A u₀ w ^ (3 / 2 : ℝ) / (u₂ + B u₀ w) ^ 3 :=
      hφ_nhds.comp_tendsto (by fun_prop : ContinuousAt (fun w ↦ (x, u₀, w, u₂)) u₁).tendsto
    have hdiv := ((hdΦ_1.fun_mul (hA_1.rpow_const (Or.inl hA_p.ne'))).div
      ((hB_1.const_add u₂).pow 3) (pow_ne_zero 3 hD_ne)).congr_of_eventuallyEq hev
    rw [(dirDeriv4_hasDerivAt_2 hdφ_at).unique hdiv]
    simp only [Nat.cast_ofNat]; norm_num; field_simp
  have hB_eq := hEqB x hx u₀ hu₀ u₁ hu₁ u₂ hu₂
  dsimp only [] at hB_eq hpd
  rw [hpd.2.1, hpd.2.2.2.2.1, hpd.2.2.2.2.2.1, hdx_val, hd0_val, hd1_val,
    hφ_form x hx u₀ hu₀ u₁ hu₁ u₂ hu₂] at hB_eq
  have h_cl := congrArg (fun t ↦ t * (u₂ + B u₀ u₁) ^ 6) hB_eq
  field_simp at h_cl
  have h_diff : A u₀ u₁ ^ (1 / 2 : ℝ) * (2 * A u₀ u₁ ^ 2 * (u₂ + B u₀ u₁) *
      (deriv (fun w ↦ Φ₀ w u₀ u₁) x + deriv (fun w ↦ Φ₀ x w u₁) u₀ * u₁ +
        deriv (fun w ↦ Φ₀ x u₀ w) u₁ * u₂)) = 0 := by
    have h_sub := sub_eq_zero.mpr h_cl
    rw [hrp_half] at h_sub
    calc A u₀ u₁ ^ (1 / 2 : ℝ) * (2 * A u₀ u₁ ^ 2 * (u₂ + B u₀ u₁) *
          (deriv (fun w ↦ Φ₀ w u₀ u₁) x + deriv (fun w ↦ Φ₀ x w u₁) u₀ * u₁ +
            deriv (fun w ↦ Φ₀ x u₀ w) u₁ * u₂))
        = A u₀ u₁ * (2 * (u₂ + B u₀ u₁) * deriv (fun w ↦ Φ₀ w u₀ u₁) x *
            (A u₀ u₁ * A u₀ u₁ ^ (1 / 2 : ℝ)) + ((u₂ + B u₀ u₁) *
              (2 * (A u₀ u₁ * A u₀ u₁ ^ (1 / 2 : ℝ)) * deriv (fun w ↦ Φ₀ x w u₁) u₀ +
                3 * Φ₀ x u₀ u₁ * A u₀ u₁ ^ (1 / 2 : ℝ) * partial2U A u₀ u₁) -
              2 * 3 * (A u₀ u₁ * A u₀ u₁ ^ (1 / 2 : ℝ)) * Φ₀ x u₀ u₁ * partial2U B u₀ u₁) * u₁ +
            u₂ * ((u₂ + B u₀ u₁) * (2 * (A u₀ u₁ * A u₀ u₁ ^ (1 / 2 : ℝ)) *
              deriv (fun w ↦ Φ₀ x u₀ w) u₁ + 3 * Φ₀ x u₀ u₁ * A u₀ u₁ ^ (1 / 2 : ℝ) *
              partial2Ux A u₀ u₁) - 2 * 3 * (A u₀ u₁ * A u₀ u₁ ^ (1 / 2 : ℝ)) *
              Φ₀ x u₀ u₁ * partial2Ux B u₀ u₁)) -
          3 * (A u₀ u₁ * A u₀ u₁ ^ (1 / 2 : ℝ)) * Φ₀ x u₀ u₁ *
            (u₁ * ((u₂ + B u₀ u₁) * partial2U A u₀ u₁ - 2 * A u₀ u₁ * partial2U B u₀ u₁) +
              u₂ * ((u₂ + B u₀ u₁) * partial2Ux A u₀ u₁ - 2 * A u₀ u₁ * partial2Ux B u₀ u₁)) := by
            ring
      _ = 0 := h_sub
  have hpre_ne : A u₀ u₁ ^ (1 / 2 : ℝ) * (2 * A u₀ u₁ ^ 2 * (u₂ + B u₀ u₁)) ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos hA_p _).ne'
      (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hA_p.ne')) hD_ne)
  have hmul : (A u₀ u₁ ^ (1 / 2 : ℝ) * (2 * A u₀ u₁ ^ 2 * (u₂ + B u₀ u₁))) *
      (deriv (fun w ↦ Φ₀ w u₀ u₁) x + deriv (fun w ↦ Φ₀ x w u₁) u₀ * u₁ +
        deriv (fun w ↦ Φ₀ x u₀ w) u₁ * u₂) = 0 := by
    simpa only [mul_assoc] using h_diff
  exact (mul_eq_zero.mp hmul).resolve_left hpre_ne

/-- Integrates the leading-order PDEs for $\varphi(x, u_0, u_1, u_2)$ on a connected open
product domain $I_x \times I_0 \times I_1 \times I_2$ to obtain
$\varphi(x, u_0, u_1, u_2) = c_0 A(u_0, u_1)^{3/2} / (u_2 + B(u_0, u_1))^3$. -/
theorem phi_eq_const_mul_rpow_div_cube
    {A B C : ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ → ℝ → ℝ} {Iₓ I₀ I₁ I₂ : Set ℝ}
    (hIₓ : IsOpen Iₓ) (hI₀ : IsOpen I₀) (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂)
    (hcₓ : Iₓ.OrdConnected) (hc₀ : I₀.OrdConnected) (hc₁ : I₁.OrdConnected) (hc₂ : I₂.OrdConnected)
    (hneₓ : Iₓ.Nonempty) (hne₀ : I₀.Nonempty) (hne₁ : I₁.Nonempty) (hne₂ : I₂.Nonempty)
    (hA : ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ContDiffAt ℝ 4 (fun p : ℝ × ℝ ↦ A p.1 p.2) (u₀, u₁))
    (hB : ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ContDiffAt ℝ 4 (fun p : ℝ × ℝ ↦ B p.1 p.2) (u₀, u₁))
    (hC : ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ContDiffAt ℝ 4 (fun p : ℝ × ℝ ↦ C p.1 p.2) (u₀, u₁))
    (hA_pos : ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, 0 < A u₀ u₁)
    (hden : ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂, u₂ + B u₀ u₁ ≠ 0)
    (hφ_c : ∀ x ∈ Iₓ, ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂,
      ContDiffAt ℝ 2 (fun r : ℝ × ℝ × ℝ × ℝ ↦ φ r.1 r.2.1 r.2.2.1 r.2.2.2) (x, u₀, u₁, u₂))
    (hEqA : ∀ x ∈ Iₓ, ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂,
      let F₃ : ℝ × ℝ × ℝ → ℝ := fun p ↦ rationalSecondOrderRHS A B C p.1 p.2.1 p.2.2
      let φ₄ : ℝ × ℝ × ℝ × ℝ → ℝ := fun r ↦ φ r.1 r.2.1 r.2.2.1 r.2.2.2
      2 * dirDeriv F₃ (0, 0, 1) (u₀, u₁, u₂) * dirDeriv φ₄ (0, 0, 0, 1) (x, u₀, u₁, u₂) =
        3 * dirDeriv (dirDeriv F₃ (0, 0, 1)) (0, 0, 1) (u₀, u₁, u₂) * φ x u₀ u₁ u₂)
    (hEqB : ∀ x ∈ Iₓ, ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂,
      let F₃ : ℝ × ℝ × ℝ → ℝ := fun p ↦ rationalSecondOrderRHS A B C p.1 p.2.1 p.2.2
      let φ₄ : ℝ × ℝ × ℝ × ℝ → ℝ := fun r ↦ φ r.1 r.2.1 r.2.2.1 r.2.2.2
      let p := (u₀, u₁, u₂); let r := (x, u₀, u₁, u₂)
      2 * dirDeriv F₃ (0, 0, 1) p * (dirDeriv φ₄ (1, 0, 0, 0) r +
          dirDeriv φ₄ (0, 1, 0, 0) r * u₁ + dirDeriv φ₄ (0, 0, 1, 0) r * u₂) =
        3 * (dirDeriv (dirDeriv F₃ (1, 0, 0)) (0, 0, 1) p * u₁ +
          dirDeriv (dirDeriv F₃ (0, 1, 0)) (0, 0, 1) p * u₂) * φ x u₀ u₁ u₂) :
    ∃ c₀ : ℝ, ∀ x ∈ Iₓ, ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂,
      φ x u₀ u₁ u₂ = c₀ * A u₀ u₁ ^ (3 / 2 : ℝ) / (u₂ + B u₀ u₁) ^ 3 := by
  let φ₄ : ℝ × ℝ × ℝ × ℝ → ℝ := fun r ↦ φ r.1 r.2.1 r.2.2.1 r.2.2.2
  have hφ_z : ∀ x ∈ Iₓ, ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂,
      dirDeriv φ₄ (0, 0, 0, 1) (x, u₀, u₁, u₂) = -3 * φ x u₀ u₁ u₂ / (u₂ + B u₀ u₁) := by
    intro x hx u₀ hu₀ u₁ hu₁ u₂ hu₂
    have hpd := rationalSecondOrderRHS_partials (hA u₀ hu₀ u₁ hu₁) (hB u₀ hu₀ u₁ hu₁)
      (hC u₀ hu₀ u₁ hu₁) (hden u₀ hu₀ u₁ hu₁ u₂ hu₂)
    have hD_ne := hden u₀ hu₀ u₁ hu₁ u₂ hu₂; have hA_ne := (hA_pos u₀ hu₀ u₁ hu₁).ne'
    have hA_eq := hEqA x hx u₀ hu₀ u₁ hu₁ u₂ hu₂
    dsimp only [] at hA_eq hpd; rw [hpd.2.1, hpd.2.2.2.1] at hA_eq
    have hmul : 2 * A u₀ u₁ * ((u₂ + B u₀ u₁) * dirDeriv φ₄ (0, 0, 0, 1) (x, u₀, u₁, u₂)) =
        2 * A u₀ u₁ * (-3 * φ x u₀ u₁ u₂) := by
      have := congrArg (fun t ↦ t * (u₂ + B u₀ u₁) ^ 3) hA_eq
      field_simp at this ⊢; linarith
    have h2 := mul_left_cancel₀ (mul_ne_zero two_ne_zero hA_ne) hmul
    field_simp; linarith
  let Φ : ℝ → ℝ → ℝ → ℝ → ℝ := fun x u₀ u₁ u₂ ↦
    φ x u₀ u₁ u₂ * (u₂ + B u₀ u₁) ^ 3 / A u₀ u₁ ^ (3 / 2 : ℝ)
  have hΦ₂ : ∀ x ∈ Iₓ, ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂,
      HasDerivAt (fun w ↦ Φ x u₀ u₁ w) 0 u₂ := fun x hx u₀ hu₀ u₁ hu₁ u₂ hu₂ ↦ by
    have hφd := dirDeriv4_hasDerivAt_3
      ((hφ_c x hx u₀ hu₀ u₁ hu₁ u₂ hu₂).differentiableAt (by norm_num))
    have hDd : HasDerivAt (fun w ↦ (w + B u₀ u₁) ^ 3) (3 * (u₂ + B u₀ u₁) ^ 2) u₂ := by
      have := ((hasDerivAt_id u₂).add_const (B u₀ u₁)).pow 3
      refine this.congr_deriv ?_; simp
    have hnum : HasDerivAt (fun w ↦ φ x u₀ u₁ w * (w + B u₀ u₁) ^ 3) 0 u₂ := by
      convert hφd.fun_mul hDd using 1
      rw [hφ_z x hx u₀ hu₀ u₁ hu₁ u₂ hu₂]
      have hD := hden u₀ hu₀ u₁ hu₁ u₂ hu₂; field_simp; ring
    exact (hnum.div_const (A u₀ u₁ ^ (3 / 2 : ℝ))).congr_deriv (by simp)
  let u₂₀ := hne₂.some; let hu₂₀ := hne₂.some_mem
  let Φ₀ : ℝ → ℝ → ℝ → ℝ := fun x u₀ u₁ ↦ Φ x u₀ u₁ u₂₀
  have hΦ_z : ∀ x ∈ Iₓ, ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂, Φ x u₀ u₁ u₂ = Φ₀ x u₀ u₁ := by
    intro x hx u₀ hu₀ u₁ hu₁ u₂ hu₂
    obtain ⟨k, hk⟩ := hI₂.exists_is_const_of_deriv_eq_zero hc₂.isPreconnected
      (fun w hw ↦ (hΦ₂ x hx u₀ hu₀ u₁ hu₁ w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hΦ₂ x hx u₀ hu₀ u₁ hu₁ w hw).deriv)
    exact (hk u₂ hu₂).trans (hk u₂₀ hu₂₀).symm
  have hφ_form : ∀ x ∈ Iₓ, ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂,
      φ x u₀ u₁ u₂ = Φ₀ x u₀ u₁ * A u₀ u₁ ^ (3 / 2 : ℝ) / (u₂ + B u₀ u₁) ^ 3 :=
    fun x hx u₀ hu₀ u₁ hu₁ u₂ hu₂ ↦ by
      have hD := hden u₀ hu₀ u₁ hu₁ u₂ hu₂
      have hA_ne := (Real.rpow_pos_of_pos (hA_pos u₀ hu₀ u₁ hu₁) (3 / 2 : ℝ)).ne'
      rw [← hΦ_z x hx u₀ hu₀ u₁ hu₁ u₂ hu₂]; dsimp only [Φ]; field_simp
  have hΦ₀_da : ∀ x ∈ Iₓ, ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁,
      ContDiffAt ℝ 2 (fun s : ℝ × ℝ × ℝ ↦ Φ₀ s.1 s.2.1 s.2.2) (x, u₀, u₁) := by
    intro x hx u₀ hu₀ u₁ hu₁
    let p2 : ℝ × ℝ × ℝ → ℝ × ℝ := fun s ↦ (s.2.1, s.2.2)
    let p4 : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ := fun s ↦ (s.1, s.2.1, s.2.2, u₂₀)
    have hA_c : ContDiffAt ℝ 2 (fun s : ℝ × ℝ × ℝ ↦ A s.2.1 s.2.2) (x, u₀, u₁) := by
      change ContDiffAt ℝ 2 ((fun q : ℝ × ℝ ↦ A q.1 q.2) ∘ p2) (x, u₀, u₁)
      exact ContDiffAt.comp (x, u₀, u₁)
        ((hA u₀ hu₀ u₁ hu₁).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4))
        (by fun_prop : ContDiff ℝ 2 p2).contDiffAt
    have hB_c : ContDiffAt ℝ 2 (fun s : ℝ × ℝ × ℝ ↦ B s.2.1 s.2.2) (x, u₀, u₁) := by
      change ContDiffAt ℝ 2 ((fun q : ℝ × ℝ ↦ B q.1 q.2) ∘ p2) (x, u₀, u₁)
      exact ContDiffAt.comp (x, u₀, u₁)
        ((hB u₀ hu₀ u₁ hu₁).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4))
        (by fun_prop : ContDiff ℝ 2 p2).contDiffAt
    have hφ_s : ContDiffAt ℝ 2 (fun s : ℝ × ℝ × ℝ ↦ φ₄ (s.1, s.2.1, s.2.2, u₂₀)) (x, u₀, u₁) := by
      change ContDiffAt ℝ 2 (φ₄ ∘ p4) (x, u₀, u₁)
      exact ContDiffAt.comp (x, u₀, u₁) (hφ_c x hx u₀ hu₀ u₁ hu₁ u₂₀ hu₂₀)
        (by fun_prop : ContDiff ℝ 2 p4).contDiffAt
    exact (hφ_s.mul ((contDiffAt_const.add hB_c).pow 3)).div
      (hA_c.rpow_const_of_ne (hA_pos u₀ hu₀ u₁ hu₁).ne')
      (Real.rpow_pos_of_pos (hA_pos u₀ hu₀ u₁ hu₁) (3 / 2 : ℝ)).ne'
  have hd_Φ₀ : ∀ x ∈ Iₓ, ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁,
      HasDerivAt (fun w ↦ Φ₀ w u₀ u₁) (deriv (fun w ↦ Φ₀ w u₀ u₁) x) x ∧
      HasDerivAt (fun w ↦ Φ₀ x w u₁) (deriv (fun w ↦ Φ₀ x w u₁) u₀) u₀ ∧
      HasDerivAt (fun w ↦ Φ₀ x u₀ w) (deriv (fun w ↦ Φ₀ x u₀ w) u₁) u₁ := fun x hx u₀ hu₀ u₁ hu₁ ↦
    let hΦ := (hΦ₀_da x hx u₀ hu₀ u₁ hu₁).differentiableAt (by norm_num)
    ⟨by simpa only [Function.comp_def, id_eq] using
        (hΦ.comp x ((hasDerivAt_id x).prodMk ((hasDerivAt_const x u₀).prodMk
          (hasDerivAt_const x u₁))).differentiableAt).hasDerivAt,
     by simpa only [Function.comp_def, id_eq] using
        (hΦ.comp u₀ ((hasDerivAt_const u₀ x).prodMk ((hasDerivAt_id u₀).prodMk
          (hasDerivAt_const u₀ u₁))).differentiableAt).hasDerivAt,
     by simpa only [Function.comp_def, id_eq] using
        (hΦ.comp u₁ ((hasDerivAt_const u₁ x).prodMk ((hasDerivAt_const u₁ u₀).prodMk
          (hasDerivAt_id u₁))).differentiableAt).hasDerivAt⟩
  have hΦ₀_eq := phi_quot_linear_pde_zero hIₓ hI₀ hI₁ hI₂ hA hB hC hA_pos hden
    hφ_c hφ_form hΦ₀_da hEqB
  have hdΦ₀_1 : ∀ x ∈ Iₓ, ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁,
      HasDerivAt (fun w ↦ Φ₀ x u₀ w) 0 u₁ := fun x hx u₀ hu₀ u₁ hu₁ ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hI₂ u₂₀ hu₂₀
    have hu₂' : u₂₀ + δ / 2 ∈ I₂ := hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith)
    have he1 := hΦ₀_eq x hx u₀ hu₀ u₁ hu₁ u₂₀ hu₂₀
    have he2 := hΦ₀_eq x hx u₀ hu₀ u₁ hu₁ (u₂₀ + δ / 2) hu₂'
    have hzero : deriv (fun w ↦ Φ₀ x u₀ w) u₁ = 0 :=
      (mul_eq_zero.mp (by linarith : deriv (fun w ↦ Φ₀ x u₀ w) u₁ * (δ / 2) = 0)).resolve_right
        (half_pos hδ).ne'
    exact hzero ▸ (hd_Φ₀ x hx u₀ hu₀ u₁ hu₁).2.2
  have hdΦ₀_0 : ∀ x ∈ Iₓ, ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁,
      HasDerivAt (fun w ↦ Φ₀ x w u₁) 0 u₀ := fun x hx u₀ hu₀ u₁ hu₁ ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hI₁ u₁ hu₁
    have hu₁' : u₁ + δ / 2 ∈ I₁ := hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith)
    have he1 := hΦ₀_eq x hx u₀ hu₀ u₁ hu₁ u₂₀ hu₂₀
    have he2 := hΦ₀_eq x hx u₀ hu₀ (u₁ + δ / 2) hu₁' u₂₀ hu₂₀
    have h10 : deriv (fun w ↦ Φ₀ x u₀ w) u₁ = 0 := (hdΦ₀_1 x hx u₀ hu₀ u₁ hu₁).deriv
    have h11 : deriv (fun w ↦ Φ₀ x u₀ w) (u₁ + δ / 2) = 0 := (hdΦ₀_1 x hx u₀ hu₀ _ hu₁').deriv
    have hΦ_const_u₁ : ∀ w₁ ∈ Iₓ, ∀ w₀ ∈ I₀, Φ₀ w₁ w₀ (u₁ + δ / 2) = Φ₀ w₁ w₀ u₁ :=
      fun w₁ hw₁ w₀ hw₀ ↦ by
        obtain ⟨k, hk⟩ := hI₁.exists_is_const_of_deriv_eq_zero hc₁.isPreconnected
          (fun t ht ↦ (hdΦ₀_1 w₁ hw₁ w₀ hw₀ t ht).differentiableAt.differentiableWithinAt)
          (fun t ht ↦ (hdΦ₀_1 w₁ hw₁ w₀ hw₀ t ht).deriv)
        exact (hk _ hu₁').trans (hk u₁ hu₁).symm
    have hΦ₀_x_eq : deriv (fun w ↦ Φ₀ w u₀ (u₁ + δ / 2)) x = deriv (fun w ↦ Φ₀ w u₀ u₁) x :=
      (Filter.eventuallyEq_of_mem (hIₓ.mem_nhds hx) fun w hw ↦ hΦ_const_u₁ w hw u₀ hu₀).deriv_eq
    have hΦ₀_0_eq : deriv (fun w ↦ Φ₀ x w (u₁ + δ / 2)) u₀ = deriv (fun w ↦ Φ₀ x w u₁) u₀ :=
      (Filter.eventuallyEq_of_mem (hI₀.mem_nhds hu₀) fun w hw ↦ hΦ_const_u₁ x hx w hw).deriv_eq
    rw [h10, zero_mul, add_zero] at he1
    rw [h11, zero_mul, add_zero, hΦ₀_x_eq, hΦ₀_0_eq] at he2
    have hzero : deriv (fun w ↦ Φ₀ x w u₁) u₀ = 0 :=
      (mul_eq_zero.mp (by linarith : deriv (fun w ↦ Φ₀ x w u₁) u₀ * (δ / 2) = 0)).resolve_right
        (half_pos hδ).ne'
    exact hzero ▸ (hd_Φ₀ x hx u₀ hu₀ u₁ hu₁).2.1
  have hdΦ₀_x : ∀ x ∈ Iₓ, ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁,
      HasDerivAt (fun w ↦ Φ₀ w u₀ u₁) 0 x := fun x hx u₀ hu₀ u₁ hu₁ ↦ by
    have he1 := hΦ₀_eq x hx u₀ hu₀ u₁ hu₁ u₂₀ hu₂₀
    rw [(hdΦ₀_0 x hx u₀ hu₀ u₁ hu₁).deriv, (hdΦ₀_1 x hx u₀ hu₀ u₁ hu₁).deriv] at he1
    have hzero : deriv (fun w ↦ Φ₀ w u₀ u₁) x = 0 := by linarith
    exact hzero ▸ (hd_Φ₀ x hx u₀ hu₀ u₁ hu₁).1
  obtain ⟨c, hc⟩ := dirDeriv4_eq_zero_of_isOpen_prod hIₓ hI₀ hI₁ hI₂ hcₓ hc₀ hc₁ hc₂
    hneₓ hne₀ hne₁ hne₂ (Φ := fun x u₀ u₁ _ ↦ Φ₀ x u₀ u₁)
    (fun x hx u₀ hu₀ u₁ hu₁ _ _ ↦ hdΦ₀_x x hx u₀ hu₀ u₁ hu₁)
    (fun x hx u₀ hu₀ u₁ hu₁ _ _ ↦ hdΦ₀_0 x hx u₀ hu₀ u₁ hu₁)
    (fun x hx u₀ hu₀ u₁ hu₁ _ _ ↦ hdΦ₀_1 x hx u₀ hu₀ u₁ hu₁)
    (fun x hx u₀ hu₀ u₁ hu₁ u₂ _ ↦ hasDerivAt_const u₂ (Φ₀ x u₀ u₁))
  exact ⟨c, fun x hx u₀ hu₀ u₁ hu₁ u₂ hu₂ ↦ by
    rw [hφ_form x hx u₀ hu₀ u₁ hu₁ u₂ hu₂, hc x hx u₀ hu₀ u₁ hu₁ u₂ hu₂]⟩

/-! ### Inhomogeneous drift `chi0Expr` and cancellation -/

/-- Explicit inhomogeneous drift term $\chi_0(c_0, A, B)$ in the general third-order
Lie-Bäcklund symmetry generator. -/
noncomputable def chi0Expr (c₀ : ℝ) (A B : ℝ → ℝ → ℝ) (u₀ u₁ u₂ : ℝ) : ℝ :=
  -c₀ * A u₀ u₁ ^ (3 / 2 : ℝ) / (u₂ + B u₀ u₁) ^ 3 *
      (B u₀ u₁ * partial2Ux B u₀ u₁ - u₁ * partial2U B u₀ u₁) +
    3 * c₀ * A u₀ u₁ ^ (1 / 2 : ℝ) / (2 * (u₂ + B u₀ u₁) ^ 2) *
      (B u₀ u₁ * partial2Ux A u₀ u₁ - u₁ * partial2U A u₀ u₁)

theorem chi0Expr_def (c₀ : ℝ) (A B : ℝ → ℝ → ℝ) :
    chi0Expr c₀ A B = fun u₀ u₁ u₂ ↦
      -c₀ * A u₀ u₁ ^ (3 / 2 : ℝ) / (u₂ + B u₀ u₁) ^ 3 *
          (B u₀ u₁ * partial2Ux B u₀ u₁ - u₁ * partial2U B u₀ u₁) +
        3 * c₀ * A u₀ u₁ ^ (1 / 2 : ℝ) / (2 * (u₂ + B u₀ u₁) ^ 2) *
          (B u₀ u₁ * partial2Ux A u₀ u₁ - u₁ * partial2U A u₀ u₁) := by
  rfl

@[simp]
theorem chi0Expr_apply (c₀ : ℝ) (A B : ℝ → ℝ → ℝ) (u₀ u₁ u₂ : ℝ) :
    chi0Expr c₀ A B u₀ u₁ u₂ =
      -c₀ * A u₀ u₁ ^ (3 / 2 : ℝ) / (u₂ + B u₀ u₁) ^ 3 *
          (B u₀ u₁ * partial2Ux B u₀ u₁ - u₁ * partial2U B u₀ u₁) +
        3 * c₀ * A u₀ u₁ ^ (1 / 2 : ℝ) / (2 * (u₂ + B u₀ u₁) ^ 2) *
          (B u₀ u₁ * partial2Ux A u₀ u₁ - u₁ * partial2U A u₀ u₁) := by
  rfl

/-- Local $C^3$ regularity of $(x, u_0, u_1, u_2) \mapsto \mathrm{chi0Expr}\, c_0\, A\, B\, u_0\,
u_1\, u_2$ when $A, B$ are $C^4$, $A > 0$, and $u_2 + B(u_0, u_1) \ne 0$. -/
theorem chi0Expr_contDiffAt {c₀ : ℝ} {A B : ℝ → ℝ → ℝ} {u₀ u₁ u₂ : ℝ}
    (hA : ContDiffAt ℝ 4 (fun p : ℝ × ℝ ↦ A p.1 p.2) (u₀, u₁))
    (hB : ContDiffAt ℝ 4 (fun p : ℝ × ℝ ↦ B p.1 p.2) (u₀, u₁))
    (hA_pos : 0 < A u₀ u₁) (hden : u₂ + B u₀ u₁ ≠ 0) (x : ℝ) :
    ContDiffAt ℝ 3 (fun s : ℝ × ℝ × ℝ × ℝ ↦ chi0Expr c₀ A B s.2.1 s.2.2.1 s.2.2.2)
      (x, u₀, u₁, u₂) := by
  let rx : ℝ × ℝ × ℝ × ℝ := (x, u₀, u₁, u₂)
  let p₂₄ : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ := fun s ↦ (s.2.1, s.2.2.1)
  have hp₂₄ : ContDiff ℝ 3 p₂₄ := by dsimp only [p₂₄]; fun_prop
  have hA₃ : ContDiffAt ℝ 3 (fun s : ℝ × ℝ × ℝ × ℝ ↦ A s.2.1 s.2.2.1) rx := by
    change ContDiffAt ℝ 3 ((fun q : ℝ × ℝ ↦ A q.1 q.2) ∘ p₂₄) rx
    exact ContDiffAt.comp rx (hA.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)) hp₂₄.contDiffAt
  have hB₃ : ContDiffAt ℝ 3 (fun s : ℝ × ℝ × ℝ × ℝ ↦ B s.2.1 s.2.2.1) rx := by
    change ContDiffAt ℝ 3 ((fun q : ℝ × ℝ ↦ B q.1 q.2) ∘ p₂₄) rx
    exact ContDiffAt.comp rx (hB.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)) hp₂₄.contDiffAt
  have hden₃ : ContDiffAt ℝ 3 (fun s : ℝ × ℝ × ℝ × ℝ ↦ s.2.2.2 + B s.2.1 s.2.2.1) rx :=
    contDiffAt_snd.snd.snd.add hB₃
  have hA_u : ContDiffAt ℝ 3 (fun s : ℝ × ℝ × ℝ × ℝ ↦ partial2U A s.2.1 s.2.2.1) rx := by
    change ContDiffAt ℝ 3 ((fun q : ℝ × ℝ ↦ partial2U A q.1 q.2) ∘ p₂₄) rx
    exact ContDiffAt.comp rx (contDiffAt_partial2U hA (by norm_num : (3 : WithTop ℕ∞) + 1 ≤ 4))
      hp₂₄.contDiffAt
  have hA_ux : ContDiffAt ℝ 3 (fun s : ℝ × ℝ × ℝ × ℝ ↦ partial2Ux A s.2.1 s.2.2.1) rx := by
    change ContDiffAt ℝ 3 ((fun q : ℝ × ℝ ↦ partial2Ux A q.1 q.2) ∘ p₂₄) rx
    exact ContDiffAt.comp rx (contDiffAt_partial2Ux hA (by norm_num : (3 : WithTop ℕ∞) + 1 ≤ 4))
      hp₂₄.contDiffAt
  have hB_u : ContDiffAt ℝ 3 (fun s : ℝ × ℝ × ℝ × ℝ ↦ partial2U B s.2.1 s.2.2.1) rx := by
    change ContDiffAt ℝ 3 ((fun q : ℝ × ℝ ↦ partial2U B q.1 q.2) ∘ p₂₄) rx
    exact ContDiffAt.comp rx (contDiffAt_partial2U hB (by norm_num : (3 : WithTop ℕ∞) + 1 ≤ 4))
      hp₂₄.contDiffAt
  have hB_ux : ContDiffAt ℝ 3 (fun s : ℝ × ℝ × ℝ × ℝ ↦ partial2Ux B s.2.1 s.2.2.1) rx := by
    change ContDiffAt ℝ 3 ((fun q : ℝ × ℝ ↦ partial2Ux B q.1 q.2) ∘ p₂₄) rx
    exact ContDiffAt.comp rx (contDiffAt_partial2Ux hB (by norm_num : (3 : WithTop ℕ∞) + 1 ≤ 4))
      hp₂₄.contDiffAt
  have hP : ContDiffAt ℝ 3
      (fun s : ℝ × ℝ × ℝ × ℝ ↦ B s.2.1 s.2.2.1 * partial2Ux B s.2.1 s.2.2.1 -
        s.2.2.1 * partial2U B s.2.1 s.2.2.1) rx :=
    (hB₃.mul hB_ux).sub (contDiffAt_snd.snd.fst.mul hB_u)
  have hQ : ContDiffAt ℝ 3
      (fun s : ℝ × ℝ × ℝ × ℝ ↦ B s.2.1 s.2.2.1 * partial2Ux A s.2.1 s.2.2.1 -
        s.2.2.1 * partial2U A s.2.1 s.2.2.1) rx :=
    (hB₃.mul hA_ux).sub (contDiffAt_snd.snd.fst.mul hA_u)
  have ht1 : ContDiffAt ℝ 3 (fun s : ℝ × ℝ × ℝ × ℝ ↦
      -c₀ * A s.2.1 s.2.2.1 ^ (3 / 2 : ℝ) / (s.2.2.2 + B s.2.1 s.2.2.1) ^ 3 *
        (B s.2.1 s.2.2.1 * partial2Ux B s.2.1 s.2.2.1 -
          s.2.2.1 * partial2U B s.2.1 s.2.2.1)) rx :=
    (((contDiffAt_const (c := -c₀)).mul
      (hA₃.rpow_const_of_ne (p := (3 / 2 : ℝ)) hA_pos.ne')).div
      (hden₃.pow 3) (pow_ne_zero 3 hden)).mul hP
  have ht2 : ContDiffAt ℝ 3 (fun s : ℝ × ℝ × ℝ × ℝ ↦
      3 * c₀ * A s.2.1 s.2.2.1 ^ (1 / 2 : ℝ) / (2 * (s.2.2.2 + B s.2.1 s.2.2.1) ^ 2) *
        (B s.2.1 s.2.2.1 * partial2Ux A s.2.1 s.2.2.1 -
          s.2.2.1 * partial2U A s.2.1 s.2.2.1)) rx :=
    (((contDiffAt_const (c := 3 * c₀)).mul
      (hA₃.rpow_const_of_ne (p := (1 / 2 : ℝ)) hA_pos.ne')).div
      ((contDiffAt_const (c := (2 : ℝ))).mul (hden₃.pow 2))
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 hden))).mul hQ
  change ContDiffAt ℝ 3 (fun s : ℝ × ℝ × ℝ × ℝ ↦
    -c₀ * A s.2.1 s.2.2.1 ^ (3 / 2 : ℝ) / (s.2.2.2 + B s.2.1 s.2.2.1) ^ 3 *
        (B s.2.1 s.2.2.1 * partial2Ux B s.2.1 s.2.2.1 - s.2.2.1 * partial2U B s.2.1 s.2.2.1) +
      3 * c₀ * A s.2.1 s.2.2.1 ^ (1 / 2 : ℝ) / (2 * (s.2.2.2 + B s.2.1 s.2.2.1) ^ 2) *
        (B s.2.1 s.2.2.1 * partial2Ux A s.2.1 s.2.2.1 - s.2.2.1 * partial2U A s.2.1 s.2.2.1)) rx
  exact ht1.add ht2

private lemma hasDerivAt_inv_add_pow {b d : ℝ} (k : ℕ) (hd : d + b ≠ 0) :
    HasDerivAt (fun w ↦ ((w + b) ^ (k + 1))⁻¹) (-(k + 1 : ℝ) / (d + b) ^ (k + 2)) d := by
  convert (((hasDerivAt_id d).add_const b).pow (k + 1)).inv
    (pow_ne_zero (k + 1) hd) using 1
  · ext w; simp only [Pi.inv_apply, Pi.pow_apply, id_eq]
  · simp only [Pi.pow_apply, id_eq, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [div_eq_div_iff (pow_ne_zero (k + 2) hd)
      (pow_ne_zero 2 (pow_ne_zero (k + 1) hd))]
    ring

private lemma chi0Expr_g2_derivs {c₀ : ℝ} {A B : ℝ → ℝ → ℝ} {x u₀ u₁ u₂ : ℝ}
    (hA : ContDiffAt ℝ 4 (fun p : ℝ × ℝ ↦ A p.1 p.2) (u₀, u₁))
    (hB : ContDiffAt ℝ 4 (fun p : ℝ × ℝ ↦ B p.1 p.2) (u₀, u₁))
    (hA_pos : 0 < A u₀ u₁) (hden : u₂ + B u₀ u₁ ≠ 0) :
    let χ₄ : ℝ × ℝ × ℝ × ℝ → ℝ := fun r ↦ chi0Expr c₀ A B r.2.1 r.2.2.1 r.2.2.2
    let rx : ℝ × ℝ × ℝ × ℝ := (x, u₀, u₁, u₂)
    let P := B u₀ u₁ * partial2Ux B u₀ u₁ - u₁ * partial2U B u₀ u₁
    let Q := B u₀ u₁ * partial2Ux A u₀ u₁ - u₁ * partial2U A u₀ u₁
    let D := u₂ + B u₀ u₁
    dirDeriv χ₄ (0, 0, 0, 1) rx =
      3 * c₀ * A u₀ u₁ ^ (3 / 2 : ℝ) / D ^ 4 * P -
        3 * c₀ * A u₀ u₁ ^ (1 / 2 : ℝ) / D ^ 3 * Q ∧
    dirDeriv (dirDeriv χ₄ (0, 0, 0, 1)) (0, 0, 0, 1) rx =
      -12 * c₀ * A u₀ u₁ ^ (3 / 2 : ℝ) / D ^ 5 * P +
        9 * c₀ * A u₀ u₁ ^ (1 / 2 : ℝ) / D ^ 4 * Q := by
  intro χ₄ rx P Q D
  let p₂₄ : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ := fun s ↦ (s.2.1, s.2.2.1)
  have hp₂₄ : ContDiff ℝ 4 p₂₄ := by dsimp only [p₂₄]; fun_prop
  have hB₄ : ContDiffAt ℝ 4 (fun s : ℝ × ℝ × ℝ × ℝ ↦ B s.2.1 s.2.2.1) rx := by
    change ContDiffAt ℝ 4 ((fun q : ℝ × ℝ ↦ B q.1 q.2) ∘ p₂₄) rx
    exact ContDiffAt.comp rx hB hp₂₄.contDiffAt
  have hden₄ : ContDiffAt ℝ 4 (fun s : ℝ × ℝ × ℝ × ℝ ↦ s.2.2.2 + B s.2.1 s.2.2.1) rx :=
    contDiffAt_snd.snd.snd.add hB₄
  have hχ₄_c := chi0Expr_contDiffAt (c₀ := c₀) hA hB hA_pos hden x
  let hP : ℝ × ℝ × ℝ × ℝ → ℝ := fun s ↦ B s.2.1 s.2.2.1 * partial2Ux B s.2.1 s.2.2.1 -
    s.2.2.1 * partial2U B s.2.1 s.2.2.1
  let hQ : ℝ × ℝ × ℝ × ℝ → ℝ := fun s ↦ B s.2.1 s.2.2.1 * partial2Ux A s.2.1 s.2.2.1 -
    s.2.2.1 * partial2U A s.2.1 s.2.2.1
  have hχ_g2_ev : dirDeriv χ₄ (0, 0, 0, 1) =ᶠ[𝓝 rx] fun s : ℝ × ℝ × ℝ × ℝ ↦
      3 * c₀ * A s.2.1 s.2.2.1 ^ (3 / 2 : ℝ) / (s.2.2.2 + B s.2.1 s.2.2.1) ^ 4 * hP s -
        3 * c₀ * A s.2.1 s.2.2.1 ^ (1 / 2 : ℝ) / (s.2.2.2 + B s.2.1 s.2.2.1) ^ 3 * hQ s := by
    filter_upwards [hχ₄_c.eventually (by norm_num),
      hden₄.continuousAt.eventually_ne hden] with s hχs hs_den
    have ht1 : HasDerivAt (fun w ↦ -c₀ * A s.2.1 s.2.2.1 ^ (3 / 2 : ℝ) /
          (w + B s.2.1 s.2.2.1) ^ 3 * hP s)
        (3 * c₀ * A s.2.1 s.2.2.1 ^ (3 / 2 : ℝ) / (s.2.2.2 + B s.2.1 s.2.2.1) ^ 4 * hP s)
        s.2.2.2 := by
      have hpow := hasDerivAt_inv_add_pow (b := B s.2.1 s.2.2.1) 2 hs_den
      convert (hpow.const_mul (-c₀ * A s.2.1 s.2.2.1 ^ (3 / 2 : ℝ))).mul_const (hP s) using 1
      · ext w; simp only [div_eq_mul_inv]
      · simp only [Nat.cast_ofNat]; ring
    have ht2 : HasDerivAt (fun w ↦ 3 * c₀ * A s.2.1 s.2.2.1 ^ (1 / 2 : ℝ) /
          (2 * (w + B s.2.1 s.2.2.1) ^ 2) * hQ s)
        (-3 * c₀ * A s.2.1 s.2.2.1 ^ (1 / 2 : ℝ) / (s.2.2.2 + B s.2.1 s.2.2.1) ^ 3 * hQ s)
        s.2.2.2 := by
      have hpow := hasDerivAt_inv_add_pow (b := B s.2.1 s.2.2.1) 1 hs_den
      convert (hpow.const_mul (3 * c₀ * A s.2.1 s.2.2.1 ^ (1 / 2 : ℝ) / 2)).mul_const (hQ s)
        using 1
      · ext w; simp only [div_eq_mul_inv, mul_inv]; ring
      · simp only [Nat.cast_one]; ring
    have hd_s := dirDeriv4_hasDerivAt_3 (hχs.differentiableAt (by norm_num))
    have hd_sum : HasDerivAt (fun w ↦ χ₄ (s.1, s.2.1, s.2.2.1, w))
        (3 * c₀ * A s.2.1 s.2.2.1 ^ (3 / 2 : ℝ) / (s.2.2.2 + B s.2.1 s.2.2.1) ^ 4 * hP s -
          3 * c₀ * A s.2.1 s.2.2.1 ^ (1 / 2 : ℝ) / (s.2.2.2 + B s.2.1 s.2.2.1) ^ 3 * hQ s)
        s.2.2.2 := by
      simpa only [χ₄, chi0Expr_apply, hP, hQ] using (ht1.fun_add ht2).congr_deriv (by ring)
    exact hd_s.unique hd_sum
  have hχ_g2_c := contDiffAt_dirDeriv (v := (0, 0, 0, 1)) hχ₄_c
    (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
  refine ⟨hχ_g2_ev.eq_of_nhds, ?_⟩
  have hev : (fun w ↦ dirDeriv χ₄ (0, 0, 0, 1) (x, u₀, u₁, w)) =ᶠ[𝓝 u₂]
      fun w ↦ 3 * c₀ * A u₀ u₁ ^ (3 / 2 : ℝ) / (w + B u₀ u₁) ^ 4 * P -
        3 * c₀ * A u₀ u₁ ^ (1 / 2 : ℝ) / (w + B u₀ u₁) ^ 3 * Q :=
    hχ_g2_ev.comp_tendsto (by fun_prop : ContinuousAt (fun w ↦ (x, u₀, u₁, w)) u₂).tendsto
  have ht1 : HasDerivAt (fun w ↦ 3 * c₀ * A u₀ u₁ ^ (3 / 2 : ℝ) / (w + B u₀ u₁) ^ 4 * P)
      (-12 * c₀ * A u₀ u₁ ^ (3 / 2 : ℝ) / D ^ 5 * P) u₂ := by
    have hpow := hasDerivAt_inv_add_pow (b := B u₀ u₁) 3 hden
    convert (hpow.const_mul (3 * c₀ * A u₀ u₁ ^ (3 / 2 : ℝ))).mul_const P using 1
    · ext w; simp only [div_eq_mul_inv]
    · simp only [Nat.cast_ofNat]; dsimp only [D]; ring
  have ht2 : HasDerivAt (fun w ↦ 3 * c₀ * A u₀ u₁ ^ (1 / 2 : ℝ) / (w + B u₀ u₁) ^ 3 * Q)
      (-9 * c₀ * A u₀ u₁ ^ (1 / 2 : ℝ) / D ^ 4 * Q) u₂ := by
    have hpow := hasDerivAt_inv_add_pow (b := B u₀ u₁) 2 hden
    convert (hpow.const_mul (3 * c₀ * A u₀ u₁ ^ (1 / 2 : ℝ))).mul_const Q using 1
    · ext w; simp only [div_eq_mul_inv]
    · simp only [Nat.cast_ofNat]; dsimp only [D]; ring
  have hres := (dirDeriv4_hasDerivAt_3 (hχ_g2_c.differentiableAt (by norm_num))).unique
    ((ht1.sub ht2).congr_of_eventuallyEq hev)
  rw [hres]; ring

private lemma rationalSecondOrderRHS_e222 {A B C : ℝ → ℝ → ℝ} {u₀ u₁ u₂ : ℝ}
    (hA : ContDiffAt ℝ 4 (fun p : ℝ × ℝ ↦ A p.1 p.2) (u₀, u₁))
    (hB : ContDiffAt ℝ 4 (fun p : ℝ × ℝ ↦ B p.1 p.2) (u₀, u₁))
    (hC : ContDiffAt ℝ 4 (fun p : ℝ × ℝ ↦ C p.1 p.2) (u₀, u₁)) (hden : u₂ + B u₀ u₁ ≠ 0) :
    let F₃ : ℝ × ℝ × ℝ → ℝ := fun p ↦ rationalSecondOrderRHS A B C p.1 p.2.1 p.2.2
    let p : ℝ × ℝ × ℝ := (u₀, u₁, u₂); let e₂ : ℝ × ℝ × ℝ := (0, 0, 1)
    dirDeriv (dirDeriv (dirDeriv F₃ e₂) e₂) e₂ p = 6 * A u₀ u₁ / (u₂ + B u₀ u₁) ^ 4 := by
  intro F₃ p e₂
  have hpd := rationalSecondOrderRHS_partials hA hB hC hden
  have hpd2 := contDiffAt_dirDeriv (v := e₂) hpd.1 (by norm_num : (3 : WithTop ℕ∞) + 1 ≤ 4)
  have hpd22 := contDiffAt_dirDeriv (v := e₂) hpd2 (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
  have hBcont : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ q.2.2 + B q.1 q.2.1) p :=
    (by fun_prop : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ q.2.2) p).add
      ((hB.differentiableAt (by norm_num)).continuousAt.comp_of_eq
        (by fun_prop : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ (q.1, q.2.1)) p) rfl)
  have hev2 : dirDeriv F₃ e₂ =ᶠ[𝓝 p] fun q ↦ A q.1 q.2.1 / (q.2.2 + B q.1 q.2.1) ^ 2 := by
    filter_upwards [(hpd.1.eventually (by norm_num)), hBcont.eventually_ne hden] with q hFq hq_den
    rw [dirDeriv3_e₂ (hFq.differentiableAt (by norm_num))]
    have hd : HasDerivAt (fun w ↦ F₃ (q.1, q.2.1, w))
        (A q.1 q.2.1 / (q.2.2 + B q.1 q.2.1) ^ 2) q.2.2 := by
      have h1 := (((hasDerivAt_id q.2.2).add_const (B q.1 q.2.1)).inv hq_den).const_mul
        (-A q.1 q.2.1) |>.add_const (C q.1 q.2.1)
      convert h1 using 1
      · ext w; simp [F₃, rationalSecondOrderRHS_apply, div_eq_mul_inv]
      · simp; field_simp
    exact hd.deriv
  have hev22 : dirDeriv (dirDeriv F₃ e₂) e₂ =ᶠ[𝓝 p]
      fun q ↦ -2 * A q.1 q.2.1 / (q.2.2 + B q.1 q.2.1) ^ 3 := by
    filter_upwards [hpd2.eventually (by norm_num), hev2.eventually_nhds,
      hBcont.eventually_ne hden] with q hq heq hq_den
    rw [dirDeriv3_e₂ (hq.differentiableAt (by norm_num))]
    have hf : (fun w ↦ dirDeriv F₃ e₂ (q.1, q.2.1, w)) =ᶠ[𝓝 q.2.2]
        fun w ↦ A q.1 q.2.1 / (w + B q.1 q.2.1) ^ 2 :=
      ((continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)).tendsto).eventually
        heq
    have hd : HasDerivAt (fun w ↦ A q.1 q.2.1 / (w + B q.1 q.2.1) ^ 2)
        (-2 * A q.1 q.2.1 / (q.2.2 + B q.1 q.2.1) ^ 3) q.2.2 := by
      convert ((((hasDerivAt_id q.2.2).add_const (B q.1 q.2.1)).pow 2).inv
        (pow_ne_zero 2 hq_den)).const_mul (A q.1 q.2.1) using 1
      · ext w; simp [div_eq_mul_inv]
      · simp; field_simp
    rw [hf.deriv_eq, hd.deriv]
  have hf222 : (fun w ↦ dirDeriv (dirDeriv F₃ e₂) e₂ (u₀, u₁, w)) =ᶠ[𝓝 u₂]
      fun w ↦ -2 * A u₀ u₁ / (w + B u₀ u₁) ^ 3 :=
    hev22.comp_tendsto (by fun_prop : ContinuousAt (fun w ↦ (u₀, u₁, w)) u₂).tendsto
  have hd : HasDerivAt (fun w ↦ -2 * A u₀ u₁ / (w + B u₀ u₁) ^ 3)
      (6 * A u₀ u₁ / (u₂ + B u₀ u₁) ^ 4) u₂ := by
    convert ((((hasDerivAt_id u₂).add_const (B u₀ u₁)).pow 3).inv
      (pow_ne_zero 3 hden)).const_mul (-2 * A u₀ u₁) using 1
    · ext w; simp [div_eq_mul_inv]
    · simp; field_simp; ring
  rw [dirDeriv3_e₂ (hpd22.differentiableAt (by norm_num)), hf222.deriv_eq, hd.deriv]

/-- Exact algebraic cancellation of the $u_{xxx}^3$ and $u_{xxx}^2$ coefficients in the
Lie-Bäcklund determining system for the canonical generator $(\varphi, \chi_0)$. -/
theorem phi_chi0_eqD_cancel {c₀ : ℝ} {A B C : ℝ → ℝ → ℝ} {u₀ u₁ u₂ : ℝ}
    (hA : ContDiffAt ℝ 4 (fun p : ℝ × ℝ ↦ A p.1 p.2) (u₀, u₁))
    (hB : ContDiffAt ℝ 4 (fun p : ℝ × ℝ ↦ B p.1 p.2) (u₀, u₁))
    (hC : ContDiffAt ℝ 4 (fun p : ℝ × ℝ ↦ C p.1 p.2) (u₀, u₁))
    (hA_pos : 0 < A u₀ u₁) (hden : u₂ + B u₀ u₁ ≠ 0) :
    let F₃ : ℝ × ℝ × ℝ → ℝ := fun p ↦ rationalSecondOrderRHS A B C p.1 p.2.1 p.2.2
    let p : ℝ × ℝ × ℝ := (u₀, u₁, u₂)
    let e₀ : ℝ × ℝ × ℝ := (1, 0, 0); let e₁ : ℝ × ℝ × ℝ := (0, 1, 0)
    let e₂ : ℝ × ℝ × ℝ := (0, 0, 1)
    let φ₄ : ℝ × ℝ × ℝ × ℝ → ℝ :=
      fun r ↦ c₀ * A r.2.1 r.2.2.1 ^ (3 / 2 : ℝ) / (r.2.2.2 + B r.2.1 r.2.2.1) ^ 3
    let χ₄ : ℝ × ℝ × ℝ × ℝ → ℝ := fun r ↦ chi0Expr c₀ A B r.2.1 r.2.2.1 r.2.2.2
    let gx : ℝ × ℝ × ℝ × ℝ := (1, 0, 0, 0); let g₀ : ℝ × ℝ × ℝ × ℝ := (0, 1, 0, 0)
    let g₁ : ℝ × ℝ × ℝ × ℝ := (0, 0, 1, 0); let g₂ : ℝ × ℝ × ℝ × ℝ := (0, 0, 0, 1)
    let Q₁ := 2 * dirDeriv (dirDeriv F₃ e₀) e₂ p * u₁ +
      2 * dirDeriv (dirDeriv F₃ e₁) e₂ p * u₂ + dirDeriv F₃ e₁ p
    let R₃ := 3 * dirDeriv (dirDeriv (dirDeriv F₃ e₀) e₂) e₂ p * u₁ +
      3 * dirDeriv (dirDeriv (dirDeriv F₃ e₁) e₂) e₂ p * u₂ + 3 * dirDeriv (dirDeriv F₃ e₁) e₂ p
    ∀ x : ℝ,
      let rx : ℝ × ℝ × ℝ × ℝ := (x, u₀, u₁, u₂)
      ContDiffAt ℝ 2 φ₄ rx ∧ ContDiffAt ℝ 2 χ₄ rx ∧
      dirDeriv φ₄ g₂ rx = -3 * c₀ * A u₀ u₁ ^ (3 / 2 : ℝ) / (u₂ + B u₀ u₁) ^ 4 ∧
      dirDeriv (dirDeriv φ₄ g₂) g₂ rx = 12 * c₀ * A u₀ u₁ ^ (3 / 2 : ℝ) / (u₂ + B u₀ u₁) ^ 5 ∧
      dirDeriv φ₄ g₂ rx * dirDeriv (dirDeriv F₃ e₂) e₂ p +
        φ₄ rx * dirDeriv (dirDeriv (dirDeriv F₃ e₂) e₂) e₂ p -
        dirDeriv F₃ e₂ p * dirDeriv (dirDeriv φ₄ g₂) g₂ rx = 0 ∧
      dirDeriv φ₄ g₂ rx * Q₁ + dirDeriv χ₄ g₂ rx * dirDeriv (dirDeriv F₃ e₂) e₂ p +
        φ₄ rx * R₃ - dirDeriv F₃ e₁ p * dirDeriv φ₄ g₂ rx -
        dirDeriv F₃ e₂ p * (2 * (dirDeriv (dirDeriv φ₄ g₂) gx rx +
          dirDeriv (dirDeriv φ₄ g₂) g₀ rx * u₁ + dirDeriv (dirDeriv φ₄ g₂) g₁ rx * u₂) +
          dirDeriv (dirDeriv χ₄ g₂) g₂ rx) = 0 := by
  intro F₃ p e₀ e₁ e₂ φ₄ χ₄ gx g₀ g₁ g₂ Q₁ R₃ x rx
  have hpd := rationalSecondOrderRHS_partials hA hB hC hden
  let D := u₂ + B u₀ u₁
  let p₂₄ : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ := fun s ↦ (s.2.1, s.2.2.1)
  have hp₂₄ : ContDiff ℝ 4 p₂₄ := by dsimp only [p₂₄]; fun_prop
  have hA₄ : ContDiffAt ℝ 4 (fun s : ℝ × ℝ × ℝ × ℝ ↦ A s.2.1 s.2.2.1) rx := by
    change ContDiffAt ℝ 4 ((fun q : ℝ × ℝ ↦ A q.1 q.2) ∘ p₂₄) rx
    exact ContDiffAt.comp rx hA hp₂₄.contDiffAt
  have hB₄ : ContDiffAt ℝ 4 (fun s : ℝ × ℝ × ℝ × ℝ ↦ B s.2.1 s.2.2.1) rx := by
    change ContDiffAt ℝ 4 ((fun q : ℝ × ℝ ↦ B q.1 q.2) ∘ p₂₄) rx
    exact ContDiffAt.comp rx hB hp₂₄.contDiffAt
  have hden₄ : ContDiffAt ℝ 4 (fun s : ℝ × ℝ × ℝ × ℝ ↦ s.2.2.2 + B s.2.1 s.2.2.1) rx :=
    contDiffAt_snd.snd.snd.add hB₄
  have hφ₄_c : ContDiffAt ℝ 4 φ₄ rx :=
    (contDiffAt_const.mul (hA₄.rpow_const_of_ne hA_pos.ne')).div (hden₄.pow 3)
      (pow_ne_zero 3 hden)
  have hχ₄_c := chi0Expr_contDiffAt (c₀ := c₀) hA hB hA_pos hden x
  have hφ_g2_ev : dirDeriv φ₄ g₂ =ᶠ[𝓝 rx] fun s : ℝ × ℝ × ℝ × ℝ ↦
      -3 * c₀ * A s.2.1 s.2.2.1 ^ (3 / 2 : ℝ) / (s.2.2.2 + B s.2.1 s.2.2.1) ^ 4 := by
    filter_upwards [hφ₄_c.eventually (by norm_num),
      hden₄.continuousAt.eventually_ne hden] with s hφs hs_den
    have hd_z : HasDerivAt (fun w ↦ φ₄ (s.1, s.2.1, s.2.2.1, w))
        (-3 * c₀ * A s.2.1 s.2.2.1 ^ (3 / 2 : ℝ) / (s.2.2.2 + B s.2.1 s.2.2.1) ^ 4) s.2.2.2 := by
      have hpow := (((hasDerivAt_id s.2.2.2).add_const (B s.2.1 s.2.2.1)).pow 3).inv
        (pow_ne_zero 3 hs_den)
      convert hpow.const_mul (c₀ * A s.2.1 s.2.2.1 ^ (3 / 2 : ℝ)) using 1
      · ext w; simp [φ₄, div_eq_mul_inv]
      · simp; field_simp
    exact (dirDeriv4_hasDerivAt_3 (hφs.differentiableAt (by norm_num))).unique hd_z
  have hφ_g2_c := contDiffAt_dirDeriv (v := g₂) hφ₄_c (by norm_num : (3 : WithTop ℕ∞) + 1 ≤ 4)
  have hφ_g22_val : dirDeriv (dirDeriv φ₄ g₂) g₂ rx =
      12 * c₀ * A u₀ u₁ ^ (3 / 2 : ℝ) / D ^ 5 := by
    have hev : (fun w ↦ dirDeriv φ₄ g₂ (x, u₀, u₁, w)) =ᶠ[𝓝 u₂]
        fun w ↦ -3 * c₀ * A u₀ u₁ ^ (3 / 2 : ℝ) / (w + B u₀ u₁) ^ 4 :=
      hφ_g2_ev.comp_tendsto (by fun_prop : ContinuousAt (fun w ↦ (x, u₀, u₁, w)) u₂).tendsto
    have hd_z : HasDerivAt (fun w ↦ -3 * c₀ * A u₀ u₁ ^ (3 / 2 : ℝ) / (w + B u₀ u₁) ^ 4)
        (12 * c₀ * A u₀ u₁ ^ (3 / 2 : ℝ) / D ^ 5) u₂ := by
      have hpow := (((hasDerivAt_id u₂).add_const (B u₀ u₁)).pow 4).inv (pow_ne_zero 4 hden)
      convert hpow.const_mul (-3 * c₀ * A u₀ u₁ ^ (3 / 2 : ℝ)) using 1
      · ext w; simp [div_eq_mul_inv]
      · simp [D]; field_simp; ring
    exact (dirDeriv4_hasDerivAt_3 (hφ_g2_c.differentiableAt (by norm_num))).unique
      (hd_z.congr_of_eventuallyEq hev)
  obtain ⟨hχ_g2_val, hχ_g22_val⟩ := chi0Expr_g2_derivs (c₀ := c₀) hA hB hA_pos hden
  obtain ⟨hA₀, hA₁⟩ := hasDerivAt_partial2_axes (hA.differentiableAt (by norm_num))
  obtain ⟨hB₀, hB₁⟩ := hasDerivAt_partial2_axes (hB.differentiableAt (by norm_num))
  have hφ_g2x : dirDeriv (dirDeriv φ₄ g₂) gx rx = 0 := by
    have hev : (fun w ↦ dirDeriv φ₄ g₂ (w, u₀, u₁, u₂)) =ᶠ[𝓝 x]
        fun _ ↦ -3 * c₀ * A u₀ u₁ ^ (3 / 2 : ℝ) / D ^ 4 :=
      hφ_g2_ev.comp_tendsto (by fun_prop : ContinuousAt (fun w ↦ (w, u₀, u₁, u₂)) x).tendsto
    have hd_c := (hasDerivAt_const x
      (-3 * c₀ * A u₀ u₁ ^ (3 / 2 : ℝ) / D ^ 4)).congr_of_eventuallyEq hev
    exact (dirDeriv4_hasDerivAt_0 (hφ_g2_c.differentiableAt (by norm_num))).unique hd_c
  have hφ_g20 : dirDeriv (dirDeriv φ₄ g₂) g₀ rx =
      (-9 / 2 * c₀ * A u₀ u₁ ^ (1 / 2 : ℝ) * partial2U A u₀ u₁) / D ^ 4 +
        12 * c₀ * A u₀ u₁ ^ (3 / 2 : ℝ) * partial2U B u₀ u₁ / D ^ 5 := by
    have hev : (fun w ↦ dirDeriv φ₄ g₂ (x, w, u₁, u₂)) =ᶠ[𝓝 u₀]
        fun w ↦ -3 * c₀ * A w u₁ ^ (3 / 2 : ℝ) / (u₂ + B w u₁) ^ 4 :=
      hφ_g2_ev.comp_tendsto (by fun_prop : ContinuousAt (fun w ↦ (x, w, u₁, u₂)) u₀).tendsto
    have hdiv := (((hA₀.rpow_const (Or.inl hA_pos.ne')).const_mul (-3 * c₀)).div
      ((hB₀.const_add u₂).pow 4) (pow_ne_zero 4 hden)).congr_of_eventuallyEq hev
    rw [(dirDeriv4_hasDerivAt_1 (hφ_g2_c.differentiableAt (by norm_num))).unique hdiv]
    simp only [Nat.cast_ofNat]; norm_num; dsimp only [D]; field_simp; ring
  have hφ_g21 : dirDeriv (dirDeriv φ₄ g₂) g₁ rx =
      (-9 / 2 * c₀ * A u₀ u₁ ^ (1 / 2 : ℝ) * partial2Ux A u₀ u₁) / D ^ 4 +
        12 * c₀ * A u₀ u₁ ^ (3 / 2 : ℝ) * partial2Ux B u₀ u₁ / D ^ 5 := by
    have hev : (fun w ↦ dirDeriv φ₄ g₂ (x, u₀, w, u₂)) =ᶠ[𝓝 u₁]
        fun w ↦ -3 * c₀ * A u₀ w ^ (3 / 2 : ℝ) / (u₂ + B u₀ w) ^ 4 :=
      hφ_g2_ev.comp_tendsto (by fun_prop : ContinuousAt (fun w ↦ (x, u₀, w, u₂)) u₁).tendsto
    have hdiv := (((hA₁.rpow_const (Or.inl hA_pos.ne')).const_mul (-3 * c₀)).div
      ((hB₁.const_add u₂).pow 4) (pow_ne_zero 4 hden)).congr_of_eventuallyEq hev
    rw [(dirDeriv4_hasDerivAt_2 (hφ_g2_c.differentiableAt (by norm_num))).unique hdiv]
    simp only [Nat.cast_ofNat]; norm_num; dsimp only [D]; field_simp; ring
  have hF3_222 := rationalSecondOrderRHS_e222 hA hB hC hden
  have hrp32 : A u₀ u₁ ^ (3 / 2 : ℝ) = A u₀ u₁ * A u₀ u₁ ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hA_pos, Real.rpow_one]
  refine ⟨hφ₄_c.of_le (by norm_num), hχ₄_c.of_le (by norm_num), hφ_g2_ev.eq_of_nhds,
    hφ_g22_val, ?_, ?_⟩
  · dsimp only [F₃, p, e₂, φ₄, rx] at hpd hφ_g2_ev hφ_g22_val hF3_222 ⊢
    rw [hpd.2.1, hpd.2.2.2.1, hF3_222, hφ_g2_ev.eq_of_nhds, hφ_g22_val]
    dsimp only [D]; field_simp; ring
  · dsimp only [F₃, p, e₀, e₁, e₂, φ₄, χ₄, rx, Q₁, R₃] at hpd hφ_g2_ev ⊢
    rw [hpd.2.1, hpd.2.2.1, hpd.2.2.2.1, hpd.2.2.2.2.1, hpd.2.2.2.2.2.1,
      hpd.2.2.2.2.2.2.1, hpd.2.2.2.2.2.2.2, hφ_g2_ev.eq_of_nhds, hχ_g2_val,
      hχ_g22_val, hφ_g2x, hφ_g20, hφ_g21]
    dsimp only [D]
    field_simp; rw [hrp32]; ring

end Papers.arxiv_2406_07425
