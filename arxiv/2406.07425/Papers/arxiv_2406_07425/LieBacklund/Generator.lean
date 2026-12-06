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

public import Papers.arxiv_2406_07425.LieBacklund.Schwarzian
public import Papers.arxiv_2406_07425.LieBacklund.GeneratorPartials

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# General Third-Order Lie-Bäcklund Generator and Subcase 1.3a Witness

This module completes Proposition 1 item 2 and the Subcase 1.3a
intended-domain verification of `arXiv:2406.07425v1` under standard
Lean axioms:

- **General generator form**: on any connected open product domain where $A, B, C \in C^4$,
  $A > 0$, and $u_{xx} + B \ne 0$, every $C^3$ Lie-Bäcklund symmetry generator $\eta$ of
  $u_t = -A/(u_{xx} + B) + C$ has the exact form `generalThirdOrderGenerator c₀ A B f₁ f₂`
  (`exists_generalThirdOrderGenerator_of_isLieBacklundSymmetryOn`);
- **Top-order cancellation**: substituting `generalThirdOrderGenerator c₀ A B f₁ f₂` into the
  Lie-Bäcklund invariance residual annihilates the coefficients of $u_{xxxxx}$, $u_{xxxx}^2$,
  $u_{xxxx}$, $u_{xxx}^3$, and $u_{xxx}^2$ (`generalThirdOrderGenerator_topOrder_cancel`);
- **Subcase 1.3a witness and non-vacuity**: `generalThirdOrderGenerator 2 A 0 f₁ 0` with
  $A(u, u_x) = u_x^2$ and $f_1(x, u, u_x) = 3 u_x^2$ is a genuine Lie-Bäcklund symmetry of
  $v_t = -v_x^2 / v_{xx}$ on $\{v_x > 0 \land v_{xx} \ne 0\}$
  (`isLieBacklundSymmetryOn_subcase13a_witness`), demonstrated explicitly on $v(x) = e^x$
  (`isLieBacklundSymmetryOn_subcase13a_exp_witness`).

## Main declarations

- `Papers.arxiv_2406_07425.exists_generalThirdOrderGenerator_of_isLieBacklundSymmetryOn`
- `Papers.arxiv_2406_07425.generalThirdOrderGenerator_topOrder_cancel`
- `Papers.arxiv_2406_07425.isLieBacklundSymmetryOn_subcase13a_witness`
- `Papers.arxiv_2406_07425.isLieBacklundSymmetryOn_subcase13a_exp_witness`

## Source correspondence

- `main.tex` (`arXiv:2406.07425v1`):
  - Section 2, Proposition 1, item 2 (`\label{LB-Gen3}`, lines 470–498);
  - Section 3, Subcase 1.3a (`\label{vt-2nd-case13}`, lines 730–760).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_07425

open Set Filter Topology

private lemma hasDerivAt_iteratedDeriv_gen {u : ℝ → ℝ} {n : ℕ} {m : WithTop ℕ∞}
    (hu : ContDiff ℝ m u) (hn : (n : WithTop ℕ∞) < m) (s : ℝ) :
    HasDerivAt (iteratedDeriv n u) (iteratedDeriv (n + 1) u s) s := by
  have h := (hu.differentiable_iteratedDeriv n hn).differentiableAt.hasDerivAt (x := s)
  rwa [← iteratedDeriv_succ] at h

private lemma hasDerivAt_inv_add_f1 {b c₁ c₂ d : ℝ} (hd : d + b ≠ 0) :
    HasDerivAt (fun t ↦ -c₁ / (t + b) + c₂) (c₁ / (d + b) ^ 2) d := by
  have hinv : HasDerivAt (fun t ↦ (t + b)⁻¹) (-1 / (d + b) ^ 2) d := by
    convert ((hasDerivAt_id d).add_const b).inv hd using 1
    · ext t; simp only [Pi.inv_apply, id_eq]
    · simp only [id_eq]
  convert (hinv.const_mul (-c₁)).add_const c₂ using 1
  · ext t; simp only [div_eq_mul_inv]
  · ring

private lemma residual_chi_ode_of_affine {c₀ : ℝ} {A B C : ℝ → ℝ → ℝ}
    {η : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {Iₓ I₀ I₁ I₂ : Set ℝ}
    (hIₓ : IsOpen Iₓ) (hI₀ : IsOpen I₀) (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂)
    (hA : ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ContDiffAt ℝ 4 (fun p : ℝ × ℝ ↦ A p.1 p.2) (u₀, u₁))
    (hB : ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ContDiffAt ℝ 4 (fun p : ℝ × ℝ ↦ B p.1 p.2) (u₀, u₁))
    (hC : ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ContDiffAt ℝ 4 (fun p : ℝ × ℝ ↦ C p.1 p.2) (u₀, u₁))
    (hA_pos : ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, 0 < A u₀ u₁)
    (hden : ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂, u₂ + B u₀ u₁ ≠ 0)
    (hc₀_form : ∀ x ∈ Iₓ, ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂,
      deriv (fun w ↦ η x u₀ u₁ u₂ w) 0 =
        c₀ * A u₀ u₁ ^ (3 / 2 : ℝ) / (u₂ + B u₀ u₁) ^ 3)
    (haff : ∀ x ∈ Iₓ, ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂,
      let φ := fun x u₀ u₁ u₂ ↦ deriv (fun w ↦ η x u₀ u₁ u₂ w) 0
      let χ := fun x u₀ u₁ u₂ ↦ η x u₀ u₁ u₂ 0
      let F₃ : ℝ × ℝ × ℝ → ℝ := fun p ↦ rationalSecondOrderRHS A B C p.1 p.2.1 p.2.2
      let e₀ : ℝ × ℝ × ℝ := (1, 0, 0); let e₁ : ℝ × ℝ × ℝ := (0, 1, 0)
      let e₂ : ℝ × ℝ × ℝ := (0, 0, 1)
      let φ₄ : ℝ × ℝ × ℝ × ℝ → ℝ := fun r ↦ φ r.1 r.2.1 r.2.2.1 r.2.2.2
      let χ₄ : ℝ × ℝ × ℝ × ℝ → ℝ := fun r ↦ χ r.1 r.2.1 r.2.2.1 r.2.2.2
      let gx : ℝ × ℝ × ℝ × ℝ := (1, 0, 0, 0); let g₀ : ℝ × ℝ × ℝ × ℝ := (0, 1, 0, 0)
      let g₁ : ℝ × ℝ × ℝ × ℝ := (0, 0, 1, 0); let g₂ : ℝ × ℝ × ℝ × ℝ := (0, 0, 0, 1)
      let p : ℝ × ℝ × ℝ := (u₀, u₁, u₂); let r : ℝ × ℝ × ℝ × ℝ := (x, u₀, u₁, u₂)
      ContDiffAt ℝ 2 φ₄ r ∧ ContDiffAt ℝ 3 χ₄ r ∧
      (∀ y₃ : ℝ, η x u₀ u₁ u₂ y₃ = φ x u₀ u₁ u₂ * y₃ + χ x u₀ u₁ u₂) ∧
      2 * dirDeriv F₃ e₂ p * dirDeriv φ₄ g₂ r =
        3 * dirDeriv (dirDeriv F₃ e₂) e₂ p * φ x u₀ u₁ u₂ ∧
      2 * dirDeriv F₃ e₂ p *
          (dirDeriv φ₄ gx r + dirDeriv φ₄ g₀ r * u₁ + dirDeriv φ₄ g₁ r * u₂) =
        3 * (dirDeriv (dirDeriv F₃ e₀) e₂ p * u₁ +
          dirDeriv (dirDeriv F₃ e₁) e₂ p * u₂) * φ x u₀ u₁ u₂ ∧
      dirDeriv φ₄ g₂ r * dirDeriv (dirDeriv F₃ e₂) e₂ p +
        φ x u₀ u₁ u₂ * dirDeriv (dirDeriv (dirDeriv F₃ e₂) e₂) e₂ p -
        dirDeriv F₃ e₂ p * dirDeriv (dirDeriv φ₄ g₂) g₂ r = 0 ∧
      ∃ Q₁ R₃ : ℝ,
        Q₁ = 2 * dirDeriv (dirDeriv F₃ e₀) e₂ p * u₁ +
          2 * dirDeriv (dirDeriv F₃ e₁) e₂ p * u₂ + dirDeriv F₃ e₁ p ∧
        R₃ = 3 * dirDeriv (dirDeriv (dirDeriv F₃ e₀) e₂) e₂ p * u₁ +
          3 * dirDeriv (dirDeriv (dirDeriv F₃ e₁) e₂) e₂ p * u₂ +
          3 * dirDeriv (dirDeriv F₃ e₁) e₂ p ∧
        dirDeriv φ₄ g₂ r * Q₁ + dirDeriv χ₄ g₂ r * dirDeriv (dirDeriv F₃ e₂) e₂ p +
          φ x u₀ u₁ u₂ * R₃ - dirDeriv F₃ e₁ p * dirDeriv φ₄ g₂ r -
          dirDeriv F₃ e₂ p * (2 * (dirDeriv (dirDeriv φ₄ g₂) gx r +
            dirDeriv (dirDeriv φ₄ g₂) g₀ r * u₁ + dirDeriv (dirDeriv φ₄ g₂) g₁ r * u₂) +
            dirDeriv (dirDeriv χ₄ g₂) g₂ r) = 0) :
    let R : ℝ → ℝ → ℝ → ℝ → ℝ := fun x u₀ u₁ u₂ ↦
      η x u₀ u₁ u₂ 0 - chi0Expr c₀ A B u₀ u₁ u₂
    let R₄ : ℝ × ℝ × ℝ × ℝ → ℝ := fun s ↦ R s.1 s.2.1 s.2.2.1 s.2.2.2
    ∀ x ∈ Iₓ, ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂,
      ContDiffAt ℝ 2 R₄ (x, u₀, u₁, u₂) ∧
      HasDerivAt (fun w ↦ (w + B u₀ u₁) ^ 2 * deriv (fun t ↦ R x u₀ u₁ t) w) 0 u₂ := by
  intro R R₄ x hx u₀ hu₀ u₁ hu₁ u₂ hu₂
  let φ : ℝ → ℝ → ℝ → ℝ → ℝ := fun x u₀ u₁ u₂ ↦ deriv (fun w ↦ η x u₀ u₁ u₂ w) 0
  let χ : ℝ → ℝ → ℝ → ℝ → ℝ := fun x u₀ u₁ u₂ ↦ η x u₀ u₁ u₂ 0
  let φ₀ : ℝ → ℝ → ℝ → ℝ → ℝ :=
    fun _ u₀ u₁ u₂ ↦ c₀ * A u₀ u₁ ^ (3 / 2 : ℝ) / (u₂ + B u₀ u₁) ^ 3
  let χ₀ : ℝ → ℝ → ℝ → ℝ → ℝ := fun _ u₀ u₁ u₂ ↦ chi0Expr c₀ A B u₀ u₁ u₂
  let g₂ : ℝ × ℝ × ℝ × ℝ := (0, 0, 0, 1)
  let φ₄ : ℝ × ℝ × ℝ × ℝ → ℝ := fun s ↦ φ s.1 s.2.1 s.2.2.1 s.2.2.2
  let φ₀₄ : ℝ × ℝ × ℝ × ℝ → ℝ := fun s ↦ φ₀ s.1 s.2.1 s.2.2.1 s.2.2.2
  let χ₄ : ℝ × ℝ × ℝ × ℝ → ℝ := fun s ↦ χ s.1 s.2.1 s.2.2.1 s.2.2.2
  let χ₀₄ : ℝ × ℝ × ℝ × ℝ → ℝ := fun s ↦ χ₀ s.1 s.2.1 s.2.2.1 s.2.2.2
  obtain ⟨_, hχ_c, _, _, _, _, Q₁, R₃, hQ₁, hR₃, hEqD⟩ := haff x hx u₀ hu₀ u₁ hu₁ u₂ hu₂
  have hcan := phi_chi0_eqD_cancel (c₀ := c₀) (hA u₀ hu₀ u₁ hu₁) (hB u₀ hu₀ u₁ hu₁)
    (hC u₀ hu₀ u₁ hu₁) (hA_pos u₀ hu₀ u₁ hu₁) (hden u₀ hu₀ u₁ hu₁ u₂ hu₂) x
  have hpd := rationalSecondOrderRHS_partials (hA u₀ hu₀ u₁ hu₁) (hB u₀ hu₀ u₁ hu₁)
    (hC u₀ hu₀ u₁ hu₁) (hden u₀ hu₀ u₁ hu₁ u₂ hu₂)
  have hbox : Iₓ ×ˢ I₀ ×ˢ I₁ ×ˢ I₂ ∈ 𝓝 (x, u₀, u₁, u₂) :=
    (hIₓ.prod (hI₀.prod (hI₁.prod hI₂))).mem_nhds ⟨hx, hu₀, hu₁, hu₂⟩
  have hφ_eq_nhds : φ₄ =ᶠ[𝓝 (x, u₀, u₁, u₂)] φ₀₄ :=
    Filter.Eventually.mono hbox fun s hs ↦
      hc₀_form s.1 hs.1 s.2.1 hs.2.1 s.2.2.1 hs.2.2.1 s.2.2.2 hs.2.2.2
  have hφ_g2 : dirDeriv φ₄ g₂ (x, u₀, u₁, u₂) = dirDeriv φ₀₄ g₂ (x, u₀, u₁, u₂) :=
    dirDeriv_congr_nhds hφ_eq_nhds
  have hφ_g2_ev : dirDeriv φ₄ g₂ =ᶠ[𝓝 (x, u₀, u₁, u₂)] dirDeriv φ₀₄ g₂ := by
    filter_upwards [hφ_eq_nhds.eventually_nhds] with s hs; exact dirDeriv_congr_nhds hs
  have hφ_g2_gv : ∀ gv : ℝ × ℝ × ℝ × ℝ,
      dirDeriv (dirDeriv φ₄ g₂) gv (x, u₀, u₁, u₂) =
        dirDeriv (dirDeriv φ₀₄ g₂) gv (x, u₀, u₁, u₂) := fun gv ↦
    dirDeriv_congr_nhds hφ_g2_ev
  have hR_c : ContDiffAt ℝ 2 R₄ (x, u₀, u₁, u₂) := (hχ_c.of_le (by norm_num)).sub hcan.2.1
  have hφ_pt : deriv (fun w ↦ η x u₀ u₁ u₂ w) 0 =
      c₀ * A u₀ u₁ ^ (3 / 2 : ℝ) / (u₂ + B u₀ u₁) ^ 3 :=
    hφ_eq_nhds.eq_of_nhds
  have hφ_g2' := hφ_g2
  have hφ_g2_gv' := hφ_g2_gv
  dsimp only [φ₄, φ, φ₀₄, φ₀, g₂] at hφ_g2' hφ_g2_gv'
  have hEqD' := hEqD; dsimp only [] at hEqD' hQ₁ hR₃
  rw [hQ₁, hR₃, hφ_pt, hφ_g2', hφ_g2_gv' (1, 0, 0, 0),
    hφ_g2_gv' (0, 1, 0, 0), hφ_g2_gv' (0, 0, 1, 0)] at hEqD'
  have hcanD := hcan.2.2.2.2.2
  dsimp only [] at hcanD
  let F₃ : ℝ × ℝ × ℝ → ℝ := fun p ↦ rationalSecondOrderRHS A B C p.1 p.2.1 p.2.2
  have hdiff_eq : dirDeriv R₄ g₂ (x, u₀, u₁, u₂) * dirDeriv (dirDeriv F₃ (0, 0, 1)) (0, 0, 1)
        (u₀, u₁, u₂) -
      dirDeriv F₃ (0, 0, 1) (u₀, u₁, u₂) *
        dirDeriv (dirDeriv R₄ g₂) g₂ (x, u₀, u₁, u₂) = 0 := by
    have h1 : dirDeriv R₄ g₂ (x, u₀, u₁, u₂) =
        dirDeriv χ₄ g₂ (x, u₀, u₁, u₂) - dirDeriv χ₀₄ g₂ (x, u₀, u₁, u₂) :=
      dirDeriv_sub (hχ_c.differentiableAt (by norm_num))
        (hcan.2.1.differentiableAt (by norm_num))
    have hR_g2_ev : dirDeriv R₄ g₂ =ᶠ[𝓝 (x, u₀, u₁, u₂)]
        fun s ↦ dirDeriv χ₄ g₂ s - dirDeriv χ₀₄ g₂ s := by
      filter_upwards [(hχ_c.eventually (by norm_num)),
        (hcan.2.1.eventually (by norm_num))] with s hs1 hs2
      exact dirDeriv_sub (hs1.differentiableAt (by norm_num))
        (hs2.differentiableAt (by norm_num))
    have h2 : dirDeriv (dirDeriv R₄ g₂) g₂ (x, u₀, u₁, u₂) =
        dirDeriv (dirDeriv χ₄ g₂) g₂ (x, u₀, u₁, u₂) -
          dirDeriv (dirDeriv χ₀₄ g₂) g₂ (x, u₀, u₁, u₂) := by
      have h_c1 := contDiffAt_dirDeriv (v := g₂) hχ_c (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 3)
      have h_c2 := contDiffAt_dirDeriv (v := g₂) hcan.2.1
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
      rw [dirDeriv_congr_nhds hR_g2_ev]
      exact dirDeriv_sub (h_c1.differentiableAt (by norm_num))
        (h_c2.differentiableAt (by norm_num))
    dsimp only [F₃]; dsimp only [χ₄, χ, χ₀₄, χ₀, g₂] at h1 h2
    rw [h1, h2]; linarith
  dsimp only [F₃] at hdiff_eq
  rw [hpd.2.1, hpd.2.2.2.1] at hdiff_eq
  have hD_ne := hden u₀ hu₀ u₁ hu₁ u₂ hu₂; have hA_p := hA_pos u₀ hu₀ u₁ hu₁
  have hlin_R : (u₂ + B u₀ u₁) * dirDeriv (dirDeriv R₄ g₂) g₂ (x, u₀, u₁, u₂) +
      2 * dirDeriv R₄ g₂ (x, u₀, u₁, u₂) = 0 := by
    have hcl : A u₀ u₁ * ((u₂ + B u₀ u₁) * dirDeriv (dirDeriv R₄ g₂) g₂ (x, u₀, u₁, u₂) +
        2 * dirDeriv R₄ g₂ (x, u₀, u₁, u₂)) = 0 := by
      have := congrArg (fun t ↦ t * (u₂ + B u₀ u₁) ^ 3) hdiff_eq
      field_simp at this; linarith
    exact (mul_eq_zero.mp hcl).resolve_left hA_p.ne'
  have hd_R1 : ∀ s ∈ Iₓ ×ˢ I₀ ×ˢ I₁ ×ˢ I₂,
      deriv (fun t ↦ R s.1 s.2.1 s.2.2.1 t) s.2.2.2 = dirDeriv R₄ g₂ s := by
    rintro ⟨sₓ, s₀, s₁, s₂⟩ hs
    have hs_c : ContDiffAt ℝ 2 R₄ (sₓ, s₀, s₁, s₂) :=
      ((haff sₓ hs.1 s₀ hs.2.1 s₁ hs.2.2.1 s₂ hs.2.2.2).2.1.of_le
        (by norm_num)).sub (phi_chi0_eqD_cancel (c₀ := c₀) (hA s₀ hs.2.1 s₁ hs.2.2.1)
        (hB s₀ hs.2.1 s₁ hs.2.2.1) (hC s₀ hs.2.1 s₁ hs.2.2.1)
        (hA_pos s₀ hs.2.1 s₁ hs.2.2.1) (hden s₀ hs.2.1 s₁ hs.2.2.1 s₂ hs.2.2.2)
        sₓ).2.1
    dsimp only [R₄] at hs_c
    have hd := (dirDeriv4_hasDerivAt_3 (hs_c.differentiableAt (by norm_num))).deriv
    dsimp only [R₄, g₂] at hd ⊢
    exact hd
  have hev_R1 : (fun t ↦ deriv (fun t' ↦ R x u₀ u₁ t') t) =ᶠ[𝓝 u₂]
      fun t ↦ dirDeriv R₄ g₂ (x, u₀, u₁, t) :=
    Filter.eventuallyEq_of_mem (hI₂.mem_nhds hu₂) fun t ht ↦
      hd_R1 (x, u₀, u₁, t) ⟨hx, hu₀, hu₁, ht⟩
  have hR1_c := contDiffAt_dirDeriv (v := g₂) hR_c (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hd_R1_z : HasDerivAt (fun t ↦ deriv (fun t' ↦ R x u₀ u₁ t') t)
      (dirDeriv (dirDeriv R₄ g₂) g₂ (x, u₀, u₁, u₂)) u₂ :=
    (dirDeriv4_hasDerivAt_3 (hR1_c.differentiableAt (by norm_num))).congr_of_eventuallyEq hev_R1
  have hD2 : HasDerivAt (fun w ↦ (w + B u₀ u₁) ^ 2) (2 * (u₂ + B u₀ u₁)) u₂ := by
    convert ((hasDerivAt_id u₂).add_const (B u₀ u₁)).fun_pow 2 using 1
    · dsimp
    · dsimp; norm_num
  refine ⟨hR_c, ?_⟩
  convert hD2.fun_mul hd_R1_z using 1
  rw [hd_R1 (x, u₀, u₁, u₂) ⟨hx, hu₀, hu₁, hu₂⟩]
  calc 0 = (u₂ + B u₀ u₁) * ((u₂ + B u₀ u₁) * dirDeriv (dirDeriv R₄ g₂) g₂ (x, u₀, u₁, u₂) +
        2 * dirDeriv R₄ g₂ (x, u₀, u₁, u₂)) := by rw [hlin_R, mul_zero]
    _ = 2 * (u₂ + B u₀ u₁) * dirDeriv R₄ g₂ (x, u₀, u₁, u₂) +
        (u₂ + B u₀ u₁) ^ 2 * dirDeriv (dirDeriv R₄ g₂) g₂ (x, u₀, u₁, u₂) := by ring

/-- **General third-order Lie-Bäcklund generator (`\label{LB-Gen3}`, Proposition 1 item 2)**:
for $F = \text{rationalSecondOrderRHS } A\,B\,C$ with $C^4$ coefficients, $A > 0$, and
$u_{xx} + B \ne 0$ on a connected open product $I_x \times I_0 \times I_1 \times I_2$, every $C^3$
Lie-Bäcklund symmetry generator $\eta$ has the exact form `generalThirdOrderGenerator c₀ A B f₁ f₂`
for some constant $c_0 \in \mathbb{R}$ and functions $f_1, f_2$ (with $c_0 \ne 0$ whenever
$\partial_{u_{xxx}}\eta \ne 0$). -/
theorem exists_generalThirdOrderGenerator_of_isLieBacklundSymmetryOn
    {A B C : ℝ → ℝ → ℝ} {η : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {Iₓ I₀ I₁ I₂ : Set ℝ}
    (hIₓ : IsOpen Iₓ) (hI₀ : IsOpen I₀) (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂)
    (hcₓ : Iₓ.OrdConnected) (hc₀ : I₀.OrdConnected) (hc₁ : I₁.OrdConnected) (hc₂ : I₂.OrdConnected)
    (hneₓ : Iₓ.Nonempty) (hne₀ : I₀.Nonempty) (hne₁ : I₁.Nonempty) (hne₂ : I₂.Nonempty)
    (hA : ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ContDiffAt ℝ 4 (fun p : ℝ × ℝ ↦ A p.1 p.2) (u₀, u₁))
    (hB : ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ContDiffAt ℝ 4 (fun p : ℝ × ℝ ↦ B p.1 p.2) (u₀, u₁))
    (hC : ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ContDiffAt ℝ 4 (fun p : ℝ × ℝ ↦ C p.1 p.2) (u₀, u₁))
    (hA_pos : ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, 0 < A u₀ u₁)
    (hden : ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂, u₂ + B u₀ u₁ ≠ 0)
    (hη : ∀ x ∈ Iₓ, ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂, ∀ u₃ : ℝ,
      ContDiffAt ℝ 3
        (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦ η q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) (x, u₀, u₁, u₂, u₃))
    (hsym : IsLieBacklundSymmetryOn (rationalSecondOrderRHS A B C) η (Iₓ ×ˢ I₀ ×ˢ I₁ ×ˢ I₂)) :
    ∃ (c₀ : ℝ) (f₁ f₂ : ℝ → ℝ → ℝ → ℝ),
      (∀ x ∈ Iₓ, ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂, ∀ u₃ : ℝ,
        η x u₀ u₁ u₂ u₃ = generalThirdOrderGenerator c₀ A B f₁ f₂ x u₀ u₁ u₂ u₃) ∧
      (∀ {x u₀ u₁ u₂ u₃ : ℝ}, x ∈ Iₓ → u₀ ∈ I₀ → u₁ ∈ I₁ → u₂ ∈ I₂ →
        deriv (fun w ↦ η x u₀ u₁ u₂ w) u₃ ≠ 0 → c₀ ≠ 0) := by
  let F := rationalSecondOrderRHS A B C
  have hF : ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂,
      ContDiffAt ℝ 4 (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (u₀, u₁, u₂) :=
    fun u₀ hu₀ u₁ hu₁ u₂ hu₂ ↦ (rationalSecondOrderRHS_partials (hA u₀ hu₀ u₁ hu₁)
      (hB u₀ hu₀ u₁ hu₁) (hC u₀ hu₀ u₁ hu₁) (hden u₀ hu₀ u₁ hu₁ u₂ hu₂)).1
  have hF₂ : ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂, partialUxx F u₀ u₁ u₂ ≠ 0 :=
    fun u₀ hu₀ u₁ hu₁ u₂ hu₂ ↦
      partialUxx_rationalSecondOrderRHS_ne_zero A B C u₀ u₁ u₂
        (hA_pos u₀ hu₀ u₁ hu₁).ne' (hden u₀ hu₀ u₁ hu₁ u₂ hu₂)
  have haff := isLieBacklundSymmetryOn_affine_structure hIₓ hI₀ hI₁ hI₂ hF hF₂ hη hsym
  dsimp only [F] at haff
  let φ : ℝ → ℝ → ℝ → ℝ → ℝ := fun x u₀ u₁ u₂ ↦ deriv (fun w ↦ η x u₀ u₁ u₂ w) 0
  let χ : ℝ → ℝ → ℝ → ℝ → ℝ := fun x u₀ u₁ u₂ ↦ η x u₀ u₁ u₂ 0
  obtain ⟨c₀, hc₀_form⟩ := phi_eq_const_mul_rpow_div_cube (φ := φ)
    hIₓ hI₀ hI₁ hI₂ hcₓ hc₀ hc₁ hc₂ hneₓ hne₀ hne₁ hne₂ hA hB hC hA_pos hden
    (fun x hx u₀ hu₀ u₁ hu₁ u₂ hu₂ ↦ (haff x hx u₀ hu₀ u₁ hu₁ u₂ hu₂).1)
    (fun x hx u₀ hu₀ u₁ hu₁ u₂ hu₂ ↦ (haff x hx u₀ hu₀ u₁ hu₁ u₂ hu₂).2.2.2.1)
    (fun x hx u₀ hu₀ u₁ hu₁ u₂ hu₂ ↦ (haff x hx u₀ hu₀ u₁ hu₁ u₂ hu₂).2.2.2.2.1)
  let R : ℝ → ℝ → ℝ → ℝ → ℝ := fun x u₀ u₁ u₂ ↦ χ x u₀ u₁ u₂ - chi0Expr c₀ A B u₀ u₁ u₂
  have hR_ode := residual_chi_ode_of_affine hIₓ hI₀ hI₁ hI₂ hA hB hC hA_pos hden hc₀_form haff
  let u₂₀ := hne₂.some; let hu₂₀ := hne₂.some_mem
  let f₁ : ℝ → ℝ → ℝ → ℝ := fun x u₀ u₁ ↦
    (u₂₀ + B u₀ u₁) ^ 2 * deriv (fun t ↦ R x u₀ u₁ t) u₂₀
  let f₂ : ℝ → ℝ → ℝ → ℝ := fun x u₀ u₁ ↦
    R x u₀ u₁ u₂₀ + f₁ x u₀ u₁ / (u₂₀ + B u₀ u₁)
  have hR_form : ∀ x ∈ Iₓ, ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂,
      R x u₀ u₁ u₂ = -f₁ x u₀ u₁ / (u₂ + B u₀ u₁) + f₂ x u₀ u₁ := by
    intro x hx u₀ hu₀ u₁ hu₁ u₂ hu₂
    have hR1_eq : ∀ w ∈ I₂, deriv (fun t ↦ R x u₀ u₁ t) w =
        f₁ x u₀ u₁ / (w + B u₀ u₁) ^ 2 := fun w hw ↦ by
      obtain ⟨k, hk⟩ := hI₂.exists_is_const_of_deriv_eq_zero hc₂.isPreconnected
        (fun t ht ↦ (hR_ode x hx u₀ hu₀ u₁ hu₁ t ht).2.differentiableAt.differentiableWithinAt)
        (fun t ht ↦ (hR_ode x hx u₀ hu₀ u₁ hu₁ t ht).2.deriv)
      have hcw := (hk w hw).trans (hk u₂₀ hu₂₀).symm
      have hD_w := hden u₀ hu₀ u₁ hu₁ w hw
      dsimp only [f₁] at hcw ⊢; field_simp; linarith
    have hG_deriv : ∀ w ∈ I₂,
        HasDerivAt (fun t ↦ R x u₀ u₁ t - (-f₁ x u₀ u₁ / (t + B u₀ u₁))) 0 w := fun w hw ↦ by
      have hD_w := hden u₀ hu₀ u₁ hu₁ w hw
      have hR_d : HasDerivAt (fun t ↦ R x u₀ u₁ t) (f₁ x u₀ u₁ / (w + B u₀ u₁) ^ 2) w := by
        have h2 := (dirDeriv4_hasDerivAt_3
          ((hR_ode x hx u₀ hu₀ u₁ hu₁ w hw).1.differentiableAt (by norm_num))).differentiableAt
        exact h2.hasDerivAt.congr_deriv (hR1_eq w hw)
      have hinv := hasDerivAt_inv_add_f1 (b := B u₀ u₁) (c₁ := f₁ x u₀ u₁) (c₂ := 0) hD_w
      have hinv' : HasDerivAt (fun t ↦ -f₁ x u₀ u₁ / (t + B u₀ u₁))
          (f₁ x u₀ u₁ / (w + B u₀ u₁) ^ 2) w := by
        simpa only [add_zero] using hinv
      convert hR_d.sub hinv' using 1; ring
    obtain ⟨k, hk⟩ := hI₂.exists_is_const_of_deriv_eq_zero hc₂.isPreconnected
      (fun t ht ↦ (hG_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hG_deriv t ht).deriv)
    have hkw := (hk u₂ hu₂).trans (hk u₂₀ hu₂₀).symm
    dsimp only [f₂] at hkw ⊢; simp only [neg_div] at hkw ⊢; linarith
  refine ⟨c₀, f₁, f₂, fun x hx u₀ hu₀ u₁ hu₁ u₂ hu₂ u₃ ↦ ?_,
    fun {x u₀ u₁ u₂ u₃} hx hu₀ hu₁ hu₂ hη₃ ↦ ?_⟩
  · have haff_x := (haff x hx u₀ hu₀ u₁ hu₁ u₂ hu₂).2.2.1 u₃
    have hφ_x := hc₀_form x hx u₀ hu₀ u₁ hu₁ u₂ hu₂
    have hR_x := hR_form x hx u₀ hu₀ u₁ hu₁ u₂ hu₂
    dsimp only [φ] at hφ_x; dsimp only [R, χ] at hR_x
    rw [haff_x, hφ_x,
      show η x u₀ u₁ u₂ 0 = chi0Expr c₀ A B u₀ u₁ u₂ +
        (η x u₀ u₁ u₂ 0 - chi0Expr c₀ A B u₀ u₁ u₂) by ring,
      hR_x, generalThirdOrderGenerator_def, chi0Expr_apply]
    ring
  · intro hc₀; apply hη₃
    have hfn : (fun w ↦ η x u₀ u₁ u₂ w) = fun _ ↦ χ x u₀ u₁ u₂ := by
      dsimp only [φ] at hc₀_form; dsimp only [χ]
      ext w; rw [(haff x hx u₀ hu₀ u₁ hu₁ u₂ hu₂).2.2.1 w,
        hc₀_form x hx u₀ hu₀ u₁ hu₁ u₂ hu₂, hc₀]; ring
    rw [hfn, deriv_const]

/-- **Top-order cancellation for the general third-order generator**: when $\eta$ has the form
`generalThirdOrderGenerator c₀ A B f₁ f₂` for $F = \text{rationalSecondOrderRHS } A\,B\,C$,
the coefficients of $u_{xxxxx}$, $u_{xxxx}^2$, $u_{xxxx}$, $u_{xxx}^3$, and $u_{xxx}^2$ in
`lieBacklundResidual F η` all vanish identically. -/
theorem generalThirdOrderGenerator_topOrder_cancel
    {c₀ : ℝ} {A B C : ℝ → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ → ℝ → ℝ} {x u₀ u₁ u₂ : ℝ}
    (hA : ContDiffAt ℝ 4 (fun p : ℝ × ℝ ↦ A p.1 p.2) (u₀, u₁))
    (hB : ContDiffAt ℝ 4 (fun p : ℝ × ℝ ↦ B p.1 p.2) (u₀, u₁))
    (hC : ContDiffAt ℝ 4 (fun p : ℝ × ℝ ↦ C p.1 p.2) (u₀, u₁))
    (hf₁ : ContDiffAt ℝ 3 (fun s : ℝ × ℝ × ℝ ↦ f₁ s.1 s.2.1 s.2.2) (x, u₀, u₁))
    (hf₂ : ContDiffAt ℝ 3 (fun s : ℝ × ℝ × ℝ ↦ f₂ s.1 s.2.1 s.2.2) (x, u₀, u₁))
    (hA_pos : 0 < A u₀ u₁) (hden : u₂ + B u₀ u₁ ≠ 0) :
    let F := rationalSecondOrderRHS A B C
    let η := generalThirdOrderGenerator c₀ A B f₁ f₂
    (∀ u₃ u₄ u₅ : ℝ, lieBacklundResidual F η (jetPoly5 x u₀ u₁ u₂ u₃ u₄ u₅) x =
      lieBacklundResidual F η (jetPoly5 x u₀ u₁ u₂ u₃ 0 0) x) ∧
    (∃ L₁ L₀ : ℝ, ∀ u₃ : ℝ,
      lieBacklundResidual F η (jetPoly5 x u₀ u₁ u₂ u₃ 0 0) x = L₁ * u₃ + L₀) := by
  intro F η
  let φ : ℝ → ℝ → ℝ → ℝ → ℝ := fun _ y₀ y₁ y₂ ↦ c₀ * A y₀ y₁ ^ (3 / 2 : ℝ) / (y₂ + B y₀ y₁) ^ 3
  let χ : ℝ → ℝ → ℝ → ℝ → ℝ :=
    fun z y₀ y₁ y₂ ↦ chi0Expr c₀ A B y₀ y₁ y₂ - f₁ z y₀ y₁ / (y₂ + B y₀ y₁) + f₂ z y₀ y₁
  let rx : ℝ × ℝ × ℝ × ℝ := (x, u₀, u₁, u₂)
  let φ₄ : ℝ × ℝ × ℝ × ℝ → ℝ := fun s ↦ φ s.1 s.2.1 s.2.2.1 s.2.2.2
  let χ₄ : ℝ × ℝ × ℝ × ℝ → ℝ := fun s ↦ χ s.1 s.2.1 s.2.2.1 s.2.2.2
  let χ₀₄ : ℝ × ℝ × ℝ × ℝ → ℝ := fun s ↦ chi0Expr c₀ A B s.2.1 s.2.2.1 s.2.2.2
  let g₂ : ℝ × ℝ × ℝ × ℝ := (0, 0, 0, 1)
  have hcan := phi_chi0_eqD_cancel (c₀ := c₀) hA hB hC hA_pos hden x
  have hpd := rationalSecondOrderRHS_partials hA hB hC hden
  let π₃ : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun s ↦ (s.1, s.2.1, s.2.2.1)
  let π₂ : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ := fun s ↦ (s.2.1, s.2.2.1)
  have hf₁₄ : ContDiffAt ℝ 3 (fun s : ℝ × ℝ × ℝ × ℝ ↦ f₁ s.1 s.2.1 s.2.2.1) rx := by
    change ContDiffAt ℝ 3 ((fun q : ℝ × ℝ × ℝ ↦ f₁ q.1 q.2.1 q.2.2) ∘ π₃) rx
    exact ContDiffAt.comp rx hf₁ (by fun_prop : ContDiff ℝ 3 π₃).contDiffAt
  have hf₂₄ : ContDiffAt ℝ 3 (fun s : ℝ × ℝ × ℝ × ℝ ↦ f₂ s.1 s.2.1 s.2.2.1) rx := by
    change ContDiffAt ℝ 3 ((fun q : ℝ × ℝ × ℝ ↦ f₂ q.1 q.2.1 q.2.2) ∘ π₃) rx
    exact ContDiffAt.comp rx hf₂ (by fun_prop : ContDiff ℝ 3 π₃).contDiffAt
  have hB₄ : ContDiffAt ℝ 4 (fun s : ℝ × ℝ × ℝ × ℝ ↦ B s.2.1 s.2.2.1) rx := by
    change ContDiffAt ℝ 4 ((fun q : ℝ × ℝ ↦ B q.1 q.2) ∘ π₂) rx
    exact ContDiffAt.comp rx hB (by fun_prop : ContDiff ℝ 4 π₂).contDiffAt
  have hA₃ : ContDiffAt ℝ 3 (fun s : ℝ × ℝ × ℝ × ℝ ↦ A s.2.1 s.2.2.1) rx := by
    change ContDiffAt ℝ 3 ((fun q : ℝ × ℝ ↦ A q.1 q.2) ∘ π₂) rx
    exact ContDiffAt.comp rx (hA.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4))
      (by fun_prop : ContDiff ℝ 3 π₂).contDiffAt
  have hden₄ : ContDiffAt ℝ 4 (fun s : ℝ × ℝ × ℝ × ℝ ↦ s.2.2.2 + B s.2.1 s.2.2.1) rx :=
    contDiffAt_snd.snd.snd.add hB₄
  have hR_c : ContDiffAt ℝ 3 (fun s : ℝ × ℝ × ℝ × ℝ ↦ -f₁ s.1 s.2.1 s.2.2.1 /
      (s.2.2.2 + B s.2.1 s.2.2.1) + f₂ s.1 s.2.1 s.2.2.1) rx :=
    (hf₁₄.neg.div (hden₄.of_le (by norm_num)) hden).add hf₂₄
  have hφ_c3 : ContDiffAt ℝ 3 φ₄ rx :=
    ((contDiffAt_const (c := c₀)).mul
      (hA₃.rpow_const_of_ne (p := (3 / 2 : ℝ)) hA_pos.ne')).div
      ((hden₄.of_le (by norm_num)).pow 3) (pow_ne_zero 3 hden)
  have hχ_c3 : ContDiffAt ℝ 3 χ₄ rx := by
    have hχ₀₃ : ContDiffAt ℝ 3 χ₀₄ rx := chi0Expr_contDiffAt (c₀ := c₀) hA hB hA_pos hden x
    convert hχ₀₃.add hR_c using 1; ext s; dsimp only [χ₄, χ, χ₀₄]; ring
  have hχ₄_c : ContDiffAt ℝ 2 χ₄ rx := hχ_c3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hη_aff : ∀ᶠ r : ℝ × ℝ × ℝ × ℝ in 𝓝 rx, ∀ y₃ : ℝ,
      η r.1 r.2.1 r.2.2.1 r.2.2.2 y₃ = φ r.1 r.2.1 r.2.2.1 r.2.2.2 * y₃ +
        χ r.1 r.2.1 r.2.2.1 r.2.2.2 := Eventually.of_forall fun r y₃ ↦ by
    dsimp only [η, φ, χ]
    rw [generalThirdOrderGenerator_def, chi0Expr_apply]; ring
  have hη_c : ∀ u₃ : ℝ, ContDiffAt ℝ 3
      (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦ η q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (x, u₀, u₁, u₂, u₃) := fun u₃ ↦ by
    let π₄ : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ := fun q ↦ (q.1, q.2.1, q.2.2.1, q.2.2.2.1)
    have hπ₄ : ContDiff ℝ 3 π₄ := by dsimp only [π₄]; fun_prop
    have hφ₅ : ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦ φ₄ (π₄ q)) (x, u₀, u₁, u₂, u₃) := by
      change ContDiffAt ℝ 3 (φ₄ ∘ π₄) (x, u₀, u₁, u₂, u₃)
      exact ContDiffAt.comp (x, u₀, u₁, u₂, u₃) hφ_c3 hπ₄.contDiffAt
    have hχ₅ : ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦ χ₄ (π₄ q)) (x, u₀, u₁, u₂, u₃) := by
      change ContDiffAt ℝ 3 (χ₄ ∘ π₄) (x, u₀, u₁, u₂, u₃)
      exact ContDiffAt.comp (x, u₀, u₁, u₂, u₃) hχ_c3 hπ₄.contDiffAt
    refine ((hφ₅.mul contDiffAt_snd.snd.snd.snd).add hχ₅).congr_of_eventuallyEq ?_
    filter_upwards [hπ₄.continuous.continuousAt.eventually hη_aff] with q hq
    have hq' := hq q.2.2.2.2; dsimp only [π₄] at hq'
    dsimp only [φ₄, χ₄, π₄]; exact hq'
  obtain ⟨h_f3, _, _, h_f3_gv⟩ := dirDeriv5_affine_coords hcan.1 hχ₄_c hη_aff
  refine ⟨fun u₃ u₄ u₅ ↦ ?_, ?_⟩
  · rw [lieBacklundResidual_jetPoly5_expand hpd.1 (hη_c u₃) u₄ u₅]
    have hη3_2 := (hη_c u₃).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
    have hq_aff : dirDeriv (dirDeriv (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦
        η q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) (0, 0, 0, 0, 1)) (0, 0, 0, 0, 1)
        (x, u₀, u₁, u₂, u₃) = 0 := by
      have hev : (fun w ↦ dirDeriv (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦
          η q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) (0, 0, 0, 0, 1) (x, u₀, u₁, u₂, w)) =
          fun _ ↦ φ x u₀ u₁ u₂ := by ext w; exact h_f3 w
      have hd_s := dirDeriv5_hasDerivAt_4 ((contDiffAt_dirDeriv (v := (0, 0, 0, 0, 1)) (hη_c u₃)
        (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).differentiableAt (by norm_num))
      have hd_c : HasDerivAt (fun w ↦ dirDeriv (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦
          η q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) (0, 0, 0, 0, 1) (x, u₀, u₁, u₂, w)) 0 u₃ := by
        rw [hev]; exact hasDerivAt_const _ _
      exact hd_s.unique hd_c
    have h0_gx : dirDeriv φ₄ (1, 0, 0, 0) rx = 0 :=
      (dirDeriv4_hasDerivAt_0 (hcan.1.differentiableAt (by norm_num))).unique
        (hasDerivAt_const x (φ x u₀ u₁ u₂))
    obtain ⟨hA₀, hA₁⟩ := hasDerivAt_partial2_axes (hA.differentiableAt (by norm_num))
    obtain ⟨hB₀, hB₁⟩ := hasDerivAt_partial2_axes (hB.differentiableAt (by norm_num))
    have h0_g0 : dirDeriv φ₄ (0, 1, 0, 0) rx =
        (3 / 2 * c₀ * A u₀ u₁ ^ (1 / 2 : ℝ) * partial2U A u₀ u₁) / (u₂ + B u₀ u₁) ^ 3 -
          3 * c₀ * A u₀ u₁ ^ (3 / 2 : ℝ) * partial2U B u₀ u₁ / (u₂ + B u₀ u₁) ^ 4 := by
      have hdiv := ((hA₀.rpow_const (p := (3 / 2 : ℝ)) (Or.inl hA_pos.ne')).const_mul c₀).fun_div
        (((hasDerivAt_const u₀ u₂).fun_add hB₀).fun_pow 3) (pow_ne_zero 3 hden)
      dsimp only [φ₄, φ, rx]
      rw [(dirDeriv4_hasDerivAt_1 (hcan.1.differentiableAt (by norm_num))).unique hdiv]
      simp only [Nat.cast_ofNat]; norm_num; field_simp
    have h0_g1 : dirDeriv φ₄ (0, 0, 1, 0) rx =
        (3 / 2 * c₀ * A u₀ u₁ ^ (1 / 2 : ℝ) * partial2Ux A u₀ u₁) / (u₂ + B u₀ u₁) ^ 3 -
          3 * c₀ * A u₀ u₁ ^ (3 / 2 : ℝ) * partial2Ux B u₀ u₁ / (u₂ + B u₀ u₁) ^ 4 := by
      have hdiv := ((hA₁.rpow_const (p := (3 / 2 : ℝ)) (Or.inl hA_pos.ne')).const_mul c₀).fun_div
        (((hasDerivAt_const u₁ u₂).fun_add hB₁).fun_pow 3) (pow_ne_zero 3 hden)
      dsimp only [φ₄, φ, rx]
      rw [(dirDeriv4_hasDerivAt_2 (hcan.1.differentiableAt (by norm_num))).unique hdiv]
      simp only [Nat.cast_ofNat]; norm_num; field_simp
    rw [hq_aff, mul_zero, zero_mul, zero_add]
    rw [dirDeriv_comm hη3_2 (1, 0, 0, 0, 0) (0, 0, 0, 0, 1),
      dirDeriv_comm hη3_2 (0, 1, 0, 0, 0) (0, 0, 0, 0, 1),
      dirDeriv_comm hη3_2 (0, 0, 1, 0, 0) (0, 0, 0, 0, 1),
      dirDeriv_comm hη3_2 (0, 0, 0, 1, 0) (0, 0, 0, 0, 1),
      h_f3 u₃, h_f3_gv u₃ (1, 0, 0, 0), h_f3_gv u₃ (0, 1, 0, 0),
      h_f3_gv u₃ (0, 0, 1, 0), h_f3_gv u₃ (0, 0, 0, 1)]
    have hc₁_zero : 3 * dirDeriv (dirDeriv (fun p ↦ F p.1 p.2.1 p.2.2) (0, 0, 1)) (0, 0, 1)
          (u₀, u₁, u₂) * φ x u₀ u₁ u₂ * u₃ +
        3 * (dirDeriv (dirDeriv (fun p ↦ F p.1 p.2.1 p.2.2) (1, 0, 0)) (0, 0, 1) (u₀, u₁, u₂) * u₁ +
          dirDeriv (dirDeriv (fun p ↦ F p.1 p.2.1 p.2.2) (0, 1, 0)) (0, 0, 1) (u₀, u₁, u₂) * u₂) *
          φ x u₀ u₁ u₂ -
        2 * dirDeriv (fun p ↦ F p.1 p.2.1 p.2.2) (0, 0, 1) (u₀, u₁, u₂) *
          (dirDeriv φ₄ (1, 0, 0, 0) rx + dirDeriv φ₄ (0, 1, 0, 0) rx * u₁ +
            dirDeriv φ₄ (0, 0, 1, 0) rx * u₂ + dirDeriv φ₄ g₂ rx * u₃) = 0 := by
      dsimp only [F] at hpd hcan ⊢
      rw [hpd.2.1, hpd.2.2.2.1, hpd.2.2.2.2.1, hpd.2.2.2.2.2.1, hcan.2.2.1, h0_gx, h0_g0, h0_g1]
      dsimp only [φ]
      have hrp : A u₀ u₁ ^ (3 / 2 : ℝ) = A u₀ u₁ * A u₀ u₁ ^ (1 / 2 : ℝ) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hA_pos, Real.rpow_one]
      field_simp; rw [hrp]; ring
    rw [hc₁_zero, zero_mul, zero_add]
  · obtain ⟨Q₁, R₃, L₁, L₀, hQ₁, hR₃, hpoly⟩ :=
      lieBacklundResidual_jetPoly5_zero45_affineU3 hpd.1 hη_c hcan.1 hχ₄_c hη_aff
    have hc2_zero : dirDeriv φ₄ g₂ rx * Q₁ + dirDeriv χ₄ g₂ rx *
          dirDeriv (dirDeriv (fun p ↦ F p.1 p.2.1 p.2.2) (0, 0, 1)) (0, 0, 1) (u₀, u₁, u₂) +
        φ x u₀ u₁ u₂ * R₃ - dirDeriv (fun p ↦ F p.1 p.2.1 p.2.2) (0, 0, 1) (u₀, u₁, u₂) *
          (2 * (dirDeriv (dirDeriv φ₄ g₂) (1, 0, 0, 0) rx +
            dirDeriv (dirDeriv φ₄ g₂) (0, 1, 0, 0) rx * u₁ +
            dirDeriv (dirDeriv φ₄ g₂) (0, 0, 1, 0) rx * u₂) +
            dirDeriv (dirDeriv χ₄ g₂) g₂ rx) -
        dirDeriv (fun p ↦ F p.1 p.2.1 p.2.2) (0, 1, 0) (u₀, u₁, u₂) * dirDeriv φ₄ g₂ rx = 0 := by
      have h_sum_deriv : ∀ w : ℝ, w + B u₀ u₁ ≠ 0 →
          ContDiffAt ℝ 2 χ₄ (x, u₀, u₁, w) → ContDiffAt ℝ 2 χ₀₄ (x, u₀, u₁, w) →
          dirDeriv χ₄ g₂ (x, u₀, u₁, w) =
            dirDeriv χ₀₄ g₂ (x, u₀, u₁, w) + f₁ x u₀ u₁ / (w + B u₀ u₁) ^ 2 :=
        fun w hdw hw1 hw2 ↦ by
          have hd_s := dirDeriv4_hasDerivAt_3 (hw1.differentiableAt (by norm_num))
          have hd_0 := dirDeriv4_hasDerivAt_3 (hw2.differentiableAt (by norm_num))
          have hd_inv := hasDerivAt_inv_add_f1 (b := B u₀ u₁) (c₁ := f₁ x u₀ u₁)
            (c₂ := f₂ x u₀ u₁) hdw
          have hd_sum : HasDerivAt (fun t ↦ χ₄ (x, u₀, u₁, t))
              (dirDeriv χ₀₄ g₂ (x, u₀, u₁, w) + f₁ x u₀ u₁ / (w + B u₀ u₁) ^ 2) w := by
            refine (hd_0.fun_add hd_inv).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
            dsimp only [χ₄, χ₀₄, χ]; ring
          exact hd_s.unique hd_sum
      have hR_g2 := h_sum_deriv u₂ hden hχ₄_c hcan.2.1
      have hR_g22 : dirDeriv (dirDeriv χ₄ g₂) g₂ rx =
          dirDeriv (dirDeriv χ₀₄ g₂) g₂ rx - 2 * f₁ x u₀ u₁ / (u₂ + B u₀ u₁) ^ 3 := by
        have hχg2_c := contDiffAt_dirDeriv (v := g₂) hχ₄_c (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
        have hχ₀g2_c := contDiffAt_dirDeriv (v := g₂) hcan.2.1
          (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
        have hev_χ : (fun w ↦ dirDeriv χ₄ g₂ (x, u₀, u₁, w)) =ᶠ[𝓝 u₂]
            fun w ↦ dirDeriv χ₀₄ g₂ (x, u₀, u₁, w) + f₁ x u₀ u₁ / (w + B u₀ u₁) ^ 2 := by
          filter_upwards [(by fun_prop : ContinuousAt (fun w ↦ (x, u₀, u₁, w)) u₂).eventually
            ((hχ₄_c.eventually (by norm_num)).and
              ((hcan.2.1.eventually (by norm_num)).and (hden₄.continuousAt.eventually_ne hden)))]
            with w ⟨h1, h2, hdw⟩
          exact h_sum_deriv w hdw h1 h2
        have hd_s := dirDeriv4_hasDerivAt_3 (hχg2_c.differentiableAt (by norm_num))
        have hd_0 := dirDeriv4_hasDerivAt_3 (hχ₀g2_c.differentiableAt (by norm_num))
        have hpow2 : HasDerivAt (fun w ↦ ((w + B u₀ u₁) ^ 2)⁻¹)
            (-2 / (u₂ + B u₀ u₁) ^ 3) u₂ := by
          convert (((hasDerivAt_id u₂).add_const (B u₀ u₁)).pow 2).inv
            (pow_ne_zero 2 hden) using 1
          · ext w; simp only [Pi.inv_apply, Pi.pow_apply, id_eq]
          · simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat]; norm_num
            rw [div_eq_div_iff (pow_ne_zero 3 hden) (pow_ne_zero 2 (pow_ne_zero 2 hden))]
            ring
        have hd_inv2 : HasDerivAt (fun w ↦ f₁ x u₀ u₁ / (w + B u₀ u₁) ^ 2)
            (-2 * f₁ x u₀ u₁ / (u₂ + B u₀ u₁) ^ 3) u₂ := by
          convert hpow2.const_mul (f₁ x u₀ u₁) using 1
          · ext w; simp only [div_eq_mul_inv]
          · ring
        have hd_diff := (hd_0.fun_add hd_inv2).congr_of_eventuallyEq hev_χ
        rw [hd_s.unique hd_diff]; ring
      have hcanD := hcan.2.2.2.2.2
      dsimp only [F, φ₄, φ, χ₀₄, rx, g₂] at hQ₁ hR₃ hcanD hpd hR_g2 hR_g22 ⊢
      rw [← hQ₁, ← hR₃] at hcanD
      rw [hR_g2, hR_g22]
      have hrem : f₁ x u₀ u₁ / (u₂ + B u₀ u₁) ^ 2 *
            dirDeriv (dirDeriv (fun p ↦ rationalSecondOrderRHS A B C p.1 p.2.1 p.2.2)
              (0, 0, 1)) (0, 0, 1) (u₀, u₁, u₂) +
          dirDeriv (fun p ↦ rationalSecondOrderRHS A B C p.1 p.2.1 p.2.2)
            (0, 0, 1) (u₀, u₁, u₂) * (2 * f₁ x u₀ u₁ / (u₂ + B u₀ u₁) ^ 3) = 0 := by
        rw [hpd.2.1, hpd.2.2.2.1]; ring
      linarith [hcanD, hrem]
    refine ⟨L₁, L₀, fun u₃ ↦ ?_⟩
    rw [hpoly u₃]
    have hc3_zero := hcan.2.2.2.2.1
    dsimp only [F, φ₄] at hc3_zero hc2_zero ⊢
    rw [hc3_zero, zero_mul, zero_add]
    have h2 : dirDeriv φ₄ g₂ rx * Q₁ + dirDeriv χ₄ g₂ rx *
          dirDeriv (dirDeriv (fun p ↦ F p.1 p.2.1 p.2.2) (0, 0, 1)) (0, 0, 1) (u₀, u₁, u₂) +
        φ x u₀ u₁ u₂ * R₃ - dirDeriv (fun p ↦ F p.1 p.2.1 p.2.2) (0, 1, 0) (u₀, u₁, u₂) *
          dirDeriv φ₄ g₂ rx - dirDeriv (fun p ↦ F p.1 p.2.1 p.2.2) (0, 0, 1) (u₀, u₁, u₂) *
          (2 * (dirDeriv (dirDeriv φ₄ g₂) (1, 0, 0, 0) rx +
            dirDeriv (dirDeriv φ₄ g₂) (0, 1, 0, 0) rx * u₁ +
            dirDeriv (dirDeriv φ₄ g₂) (0, 0, 1, 0) rx * u₂) +
            dirDeriv (dirDeriv χ₄ g₂) g₂ rx) = 0 := by linarith [hc2_zero]
    rw [h2, zero_mul, zero_add]

/-- **Subcase 1.3a intended-domain witness**: for $A(v, v_x) = v_x^2$,
$B = 0$, $C = 0$ (equation $v_t = -v_x^2 / v_{xx}$), the generator
`generalThirdOrderGenerator 2 A B (fun _ _ v₁ ↦ 3 * v₁ ^ 2) 0` defines a genuine third-order
Lie-Bäcklund symmetry on the open domain $\{v_x > 0 \land v_{xx} \ne 0\}$. -/
theorem isLieBacklundSymmetryOn_subcase13a_witness :
    let A : ℝ → ℝ → ℝ := fun _ u₁ ↦ u₁ ^ 2
    let f₁ : ℝ → ℝ → ℝ → ℝ := fun _ _ u₁ ↦ 3 * u₁ ^ 2
    IsLieBacklundSymmetryOn (rationalSecondOrderRHS A 0 0)
      (generalThirdOrderGenerator 2 A 0 f₁ 0) {p | 0 < p.2.2.1 ∧ p.2.2.2 ≠ 0} := by
  intro A f₁
  rw [isLieBacklundSymmetryOn_iff]
  intro v hv x hx
  simp only [Set.mem_ofPred_eq] at hx
  obtain ⟨hv1_pos, hv2_ne⟩ := hx
  let u₁f := deriv v; let u₂f := iteratedDeriv 2 v; let u₃f := iteratedDeriv 3 v
  let u₄f := iteratedDeriv 4 v; let u₅f := iteratedDeriv 5 v
  let u₁ := u₁f x; let u₂ := u₂f x; let u₃ := u₃f x; let u₄ := u₄f x; let u₅ := u₅f x
  have h1 : ∀ s : ℝ, HasDerivAt u₁f (u₂f s) s := fun s ↦ by
    simpa only [u₁f, u₂f, iteratedDeriv_one] using
      hasDerivAt_iteratedDeriv_gen hv (n := 1) (by norm_num) s
  have h2 : ∀ s : ℝ, HasDerivAt u₂f (u₃f s) s := fun s ↦
    hasDerivAt_iteratedDeriv_gen hv (n := 2) (by norm_num) s
  have h3 : ∀ s : ℝ, HasDerivAt u₃f (u₄f s) s := fun s ↦
    hasDerivAt_iteratedDeriv_gen hv (n := 3) (by norm_num) s
  have h4 : ∀ s : ℝ, HasDerivAt u₄f (u₅f s) s := fun s ↦
    hasDerivAt_iteratedDeriv_gen hv (n := 4) (by norm_num) s
  have hv1_pos_nhds : ∀ᶠ s in 𝓝 x, 0 < u₁f s := by
    have hc : Continuous u₁f := by
      change Continuous (deriv v); rw [← iteratedDeriv_one]
      exact hv.continuous_iteratedDeriv 1 (by norm_num)
    exact hc.continuousAt.eventually (isOpen_Ioi.mem_nhds hv1_pos)
  have hv2_ne_nhds : ∀ᶠ s in 𝓝 x, u₂f s ≠ 0 :=
    (hv.continuous_iteratedDeriv 2 (by norm_num)).continuousAt.eventually_ne hv2_ne
  let F₀ : ℝ → ℝ := fun s ↦ -(u₁f s) ^ 2 / u₂f s
  let G₁ : ℝ → ℝ := fun s ↦ -2 * u₁f s + u₁f s ^ 2 * u₃f s / u₂f s ^ 2
  let G₂ : ℝ → ℝ := fun s ↦
    (-2 * u₂f s ^ 4 + 2 * u₁f s * u₂f s ^ 2 * u₃f s + u₁f s ^ 2 * u₂f s * u₄f s -
      2 * u₁f s ^ 2 * u₃f s ^ 2) / u₂f s ^ 3
  have h0_d : ∀ a b : ℝ, partial2U (0 : ℝ → ℝ → ℝ) a b = 0 := fun a b ↦ by
    simp [partial2U_apply]
  have hF_eq : evalSecondOrder (rationalSecondOrderRHS A 0 0) v = F₀ := by
    ext s; simp [F₀, evalSecondOrder_apply, rationalSecondOrderRHS_apply, A, u₁f, u₂f]
  have hF₀_d : ∀ s : ℝ, u₂f s ≠ 0 → HasDerivAt F₀ (G₁ s) s := fun s hs2 ↦ by
    convert ((h1 s).fun_pow 2).neg.fun_div (h2 s) hs2 using 1
    dsimp only [G₁]; simp only [Nat.cast_ofNat]; norm_num; field_simp
  have hF₁_ev : deriv (evalSecondOrder (rationalSecondOrderRHS A 0 0) v) =ᶠ[𝓝 x] G₁ := by
    rw [hF_eq]; filter_upwards [hv2_ne_nhds] with s hs2; exact (hF₀_d s hs2).deriv
  have hG₁_d : ∀ s : ℝ, u₂f s ≠ 0 → HasDerivAt G₁ (G₂ s) s := fun s hs2 ↦ by
    have ht1 := (h1 s).const_mul (-2)
    have ht2 := (((h1 s).fun_pow 2).fun_mul (h3 s)).fun_div
      ((h2 s).fun_pow 2) (pow_ne_zero 2 hs2)
    dsimp only [G₁, G₂]
    convert ht1.fun_add ht2 using 1
    norm_num; field_simp; ring
  have hF₂_ev : iteratedDeriv 2 (evalSecondOrder (rationalSecondOrderRHS A 0 0) v) =ᶠ[𝓝 x] G₂ := by
    filter_upwards [hF₁_ev.eventually_nhds, hv2_ne_nhds] with s h1s hs2
    have h1s' : deriv (evalSecondOrder (rationalSecondOrderRHS A 0 0) v) =ᶠ[𝓝 s] G₁ := h1s
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1s'.deriv_eq, (hG₁_d s hs2).deriv]
  have hN₂_d : HasDerivAt (fun s ↦ -2 * u₂f s ^ 4 + 2 * u₁f s * u₂f s ^ 2 * u₃f s +
      u₁f s ^ 2 * u₂f s * u₄f s - 2 * u₁f s ^ 2 * u₃f s ^ 2)
      (-8 * u₂ ^ 3 * u₃ + (2 * u₂ ^ 3 * u₃ + 4 * u₁ * u₂ * u₃ ^ 2 + 2 * u₁ * u₂ ^ 2 * u₄) +
        (2 * u₁ * u₂ ^ 2 * u₄ + u₁ ^ 2 * u₃ * u₄ + u₁ ^ 2 * u₂ * u₅) -
        (4 * u₁ * u₂ * u₃ ^ 2 + 4 * u₁ ^ 2 * u₃ * u₄)) x := by
    have ha := ((h2 x).fun_pow 4).const_mul (-2)
    have hb := ((((h1 x).const_mul 2).fun_mul ((h2 x).fun_pow 2)).fun_mul (h3 x))
    have hc := ((((h1 x).fun_pow 2).fun_mul (h2 x)).fun_mul (h4 x))
    have hd := (((h1 x).fun_pow 2).const_mul 2).fun_mul ((h3 x).fun_pow 2)
    convert ((ha.fun_add hb).fun_add hc).fun_sub hd using 1
    simp only [Nat.cast_ofNat]; norm_num; ring
  have hG₂_d := hN₂_d.fun_div ((h2 x).fun_pow 3) (pow_ne_zero 3 hv2_ne)
  have hdF3_val : iteratedDeriv 3 (evalSecondOrder (rationalSecondOrderRHS A 0 0) v) x =
      (4 * u₁ * u₂ ^ 3 * u₄ - 6 * u₁ * u₂ ^ 2 * u₃ ^ 2 + u₁ ^ 2 * u₂ ^ 2 * u₅ -
        6 * u₁ ^ 2 * u₂ * u₃ * u₄ + 6 * u₁ ^ 2 * u₃ ^ 3) / u₂ ^ 4 := by
    rw [show iteratedDeriv 3 (evalSecondOrder (rationalSecondOrderRHS A 0 0) v) x =
        deriv (iteratedDeriv 2 (evalSecondOrder (rationalSecondOrderRHS A 0 0) v)) x from
      congrFun iteratedDeriv_succ x, hF₂_ev.deriv_eq]
    dsimp only [G₂]; rw [hG₂_d.deriv]
    simp only [Nat.cast_ofNat]; norm_num
    rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 3 hv2_ne)) (pow_ne_zero 4 hv2_ne)]
    ring
  let H₀ : ℝ → ℝ := fun s ↦ 2 * u₁f s ^ 3 * u₃f s / u₂f s ^ 3 - 3 * u₁f s ^ 2 / u₂f s
  let H₁ : ℝ → ℝ := fun s ↦
    (-6 * u₁f s * u₂f s ^ 4 + 9 * u₁f s ^ 2 * u₂f s ^ 2 * u₃f s +
      2 * u₁f s ^ 3 * u₂f s * u₄f s - 6 * u₁f s ^ 3 * u₃f s ^ 2) / u₂f s ^ 4
  have hη_ev : evalThirdOrder (generalThirdOrderGenerator 2 A 0 f₁ 0) v =ᶠ[𝓝 x] H₀ := by
    filter_upwards [hv1_pos_nhds] with s hs_pos
    have hs_pos' : 0 < deriv v s := hs_pos
    have hA_d : partial2U A (v s) (deriv v s) = 0 := by simp [partial2U_apply, A]
    have hrp32 : (deriv v s ^ 2) ^ (3 / 2 : ℝ) = deriv v s ^ 3 := by
      rw [← Real.rpow_natCast (deriv v s) 2, ← Real.rpow_mul hs_pos'.le]
      norm_num
    rw [evalThirdOrder_apply, generalThirdOrderGenerator_def]
    simp only [A, Pi.zero_apply, zero_mul, mul_zero, add_zero, sub_zero, hA_d,
      h0_d, hrp32, f₁]
    dsimp only [H₀, u₁f, u₂f, u₃f]
  have hH₀_d : ∀ s : ℝ, u₂f s ≠ 0 → HasDerivAt H₀ (H₁ s) s := fun s hs2 ↦ by
    have ht1 := ((((h1 s).fun_pow 3).const_mul 2).fun_mul (h3 s)).fun_div
      ((h2 s).fun_pow 3) (pow_ne_zero 3 hs2)
    have ht2 := (((h1 s).fun_pow 2).const_mul 3).fun_div (h2 s) hs2
    dsimp only [H₀, H₁]
    convert ht1.fun_sub ht2 using 1
    norm_num; field_simp; ring
  have hη₁_ev : deriv (evalThirdOrder (generalThirdOrderGenerator 2 A 0 f₁ 0) v) =ᶠ[𝓝 x] H₁ := by
    filter_upwards [hη_ev.eventually_nhds, hv2_ne_nhds] with s hηs hs2
    have hηs' : evalThirdOrder (generalThirdOrderGenerator 2 A 0 f₁ 0) v =ᶠ[𝓝 s] H₀ := hηs
    rw [hηs'.deriv_eq, (hH₀_d s hs2).deriv]
  have hNH_d : HasDerivAt (fun s ↦ -6 * u₁f s * u₂f s ^ 4 + 9 * u₁f s ^ 2 * u₂f s ^ 2 * u₃f s +
      2 * u₁f s ^ 3 * u₂f s * u₄f s - 6 * u₁f s ^ 3 * u₃f s ^ 2)
      (-6 * u₂ ^ 5 - 24 * u₁ * u₂ ^ 3 * u₃ +
        (18 * u₁ * u₂ ^ 3 * u₃ + 18 * u₁ ^ 2 * u₂ * u₃ ^ 2 + 9 * u₁ ^ 2 * u₂ ^ 2 * u₄) +
        (6 * u₁ ^ 2 * u₂ ^ 2 * u₄ + 2 * u₁ ^ 3 * u₃ * u₄ + 2 * u₁ ^ 3 * u₂ * u₅) -
        (18 * u₁ ^ 2 * u₂ * u₃ ^ 2 + 12 * u₁ ^ 3 * u₃ * u₄)) x := by
    have ha := ((h1 x).const_mul (-6)).fun_mul ((h2 x).fun_pow 4)
    have hb := ((((h1 x).fun_pow 2).const_mul 9).fun_mul ((h2 x).fun_pow 2)).fun_mul (h3 x)
    have hc := ((((h1 x).fun_pow 3).const_mul 2).fun_mul (h2 x)).fun_mul (h4 x)
    have hd := (((h1 x).fun_pow 3).const_mul 6).fun_mul ((h3 x).fun_pow 2)
    convert ((ha.fun_add hb).fun_add hc).fun_sub hd using 1
    simp only [Nat.cast_ofNat]; norm_num; ring
  have hH₁_d := hNH_d.fun_div ((h2 x).fun_pow 4) (pow_ne_zero 4 hv2_ne)
  have hdη2_val : iteratedDeriv 2 (evalThirdOrder (generalThirdOrderGenerator 2 A 0 f₁ 0) v) x =
      (-6 * u₂ ^ 6 + 18 * u₁ * u₂ ^ 4 * u₃ + 15 * u₁ ^ 2 * u₂ ^ 3 * u₄ -
        36 * u₁ ^ 2 * u₂ ^ 2 * u₃ ^ 2 + 2 * u₁ ^ 3 * u₂ ^ 2 * u₅ -
        18 * u₁ ^ 3 * u₂ * u₃ * u₄ + 24 * u₁ ^ 3 * u₃ ^ 3) / u₂ ^ 5 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hη₁_ev.deriv_eq]
    dsimp only [H₁]; rw [hH₁_d.deriv]
    simp only [Nat.cast_ofNat]; norm_num
    rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 4 hv2_ne)) (pow_ne_zero 5 hv2_ne)]
    ring
  have hrp32_x : (u₁ ^ 2) ^ (3 / 2 : ℝ) = u₁ ^ 3 := by
    dsimp only [u₁, u₁f]
    rw [← Real.rpow_natCast (deriv v x) 2, ← Real.rpow_mul hv1_pos.le]; norm_num
  have hη_u1_ev : (fun w ↦ generalThirdOrderGenerator 2 A 0 f₁ 0 x (v x) w u₂ u₃) =ᶠ[𝓝 u₁]
      fun w ↦ 2 * w ^ 3 * u₃ / u₂ ^ 3 - 3 * w ^ 2 / u₂ := by
    filter_upwards [isOpen_Ioi.mem_nhds hv1_pos] with w (hw : 0 < w)
    have hA_d : partial2U A (v x) w = 0 := by simp [partial2U_apply, A]
    have hrp : (w ^ 2) ^ (3 / 2 : ℝ) = w ^ 3 := by
      rw [← Real.rpow_natCast w 2, ← Real.rpow_mul hw.le]; norm_num
    rw [generalThirdOrderGenerator_def]
    simp only [A, Pi.zero_apply, zero_mul, mul_zero, add_zero, sub_zero, hA_d,
      h0_d, hrp, f₁]
  have hdη_0 : deriv (fun w ↦ generalThirdOrderGenerator 2 A 0 f₁ 0 x w u₁ u₂ u₃) (v x) = 0 := by
    have hfn : (fun w ↦ generalThirdOrderGenerator 2 A 0 f₁ 0 x w u₁ u₂ u₃) =
        fun _ ↦ 2 * u₁ ^ 3 * u₃ / u₂ ^ 3 - 3 * u₁ ^ 2 / u₂ := by
      ext w
      have hA_d : partial2U A w u₁ = 0 := by simp [partial2U_apply, A]
      rw [generalThirdOrderGenerator_def]
      simp only [A, Pi.zero_apply, zero_mul, mul_zero, add_zero, sub_zero, hA_d,
        h0_d, hrp32_x, f₁]
    rw [hfn, deriv_const]
  have hdη_1 : deriv (fun w ↦ generalThirdOrderGenerator 2 A 0 f₁ 0 x (v x) w u₂ u₃) u₁ =
      6 * u₁ ^ 2 * u₃ / u₂ ^ 3 - 6 * u₁ / u₂ := by
    rw [hη_u1_ev.deriv_eq]
    have hd : HasDerivAt (fun w ↦ 2 * w ^ 3 * u₃ / u₂ ^ 3 - 3 * w ^ 2 / u₂)
        (6 * u₁ ^ 2 * u₃ / u₂ ^ 3 - 6 * u₁ / u₂) u₁ := by
      convert (((((hasDerivAt_pow 3 u₁).const_mul 2).mul_const u₃).div_const (u₂ ^ 3)).fun_sub
        (((hasDerivAt_pow 2 u₁).const_mul 3).div_const u₂)) using 1
      norm_num; ring
    exact hd.deriv
  have hdη_2 : deriv (fun w ↦ generalThirdOrderGenerator 2 A 0 f₁ 0 x (v x) u₁ w u₃) u₂ =
      -6 * u₁ ^ 3 * u₃ / u₂ ^ 4 + 3 * u₁ ^ 2 / u₂ ^ 2 := by
    have hfn : (fun w ↦ generalThirdOrderGenerator 2 A 0 f₁ 0 x (v x) u₁ w u₃) =
        fun w ↦ 2 * u₁ ^ 3 * u₃ / w ^ 3 - 3 * u₁ ^ 2 / w := by
      ext w; have hA_d : partial2U A (v x) u₁ = 0 := by simp [partial2U_apply, A]
      rw [generalThirdOrderGenerator_def]
      simp only [A, Pi.zero_apply, zero_mul, mul_zero, zero_sub, add_zero, hA_d,
        h0_d, hrp32_x, f₁]
      ring
    have hd : HasDerivAt (fun w ↦ 2 * u₁ ^ 3 * u₃ / w ^ 3 - 3 * u₁ ^ 2 / w)
        (-6 * u₁ ^ 3 * u₃ / u₂ ^ 4 + 3 * u₁ ^ 2 / u₂ ^ 2) u₂ := by
      have h3 : HasDerivAt (fun w ↦ (w ^ 3)⁻¹) (-3 / u₂ ^ 4) u₂ := by
        convert (hasDerivAt_pow 3 u₂).inv (pow_ne_zero 3 hv2_ne) using 1
        norm_num
        rw [div_eq_div_iff (pow_ne_zero 4 hv2_ne) (pow_ne_zero 2 (pow_ne_zero 3 hv2_ne))]
        ring
      have h1' : HasDerivAt (fun w ↦ w⁻¹) (-1 / u₂ ^ 2) u₂ := by
        convert (hasDerivAt_id u₂).inv hv2_ne using 1
        · ext w; simp only [Pi.inv_apply, id_eq]
        · simp only [id_eq]
      convert (h3.const_mul (2 * u₁ ^ 3 * u₃)).fun_sub (h1'.const_mul (3 * u₁ ^ 2)) using 1
      · ext w; simp only [div_eq_mul_inv]
      · ring
    rw [hfn, hd.deriv]
  have hdη_3 : deriv (fun w ↦ generalThirdOrderGenerator 2 A 0 f₁ 0 x (v x) u₁ u₂ w) u₃ =
      2 * u₁ ^ 3 / u₂ ^ 3 := by
    have hfn : (fun w ↦ generalThirdOrderGenerator 2 A 0 f₁ 0 x (v x) u₁ u₂ w) =
        fun w ↦ 2 * u₁ ^ 3 / u₂ ^ 3 * w - 3 * u₁ ^ 2 / u₂ := by
      ext w; have hA_d : partial2U A (v x) u₁ = 0 := by simp [partial2U_apply, A]
      rw [generalThirdOrderGenerator_def]
      simp only [A, Pi.zero_apply, zero_mul, mul_zero, zero_sub, add_zero, hA_d,
        h0_d, hrp32_x, f₁]
      ring
    have hd : HasDerivAt (fun w ↦ 2 * u₁ ^ 3 / u₂ ^ 3 * w - 3 * u₁ ^ 2 / u₂)
        (2 * u₁ ^ 3 / u₂ ^ 3) u₃ := by
      convert ((hasDerivAt_id u₃).const_mul (2 * u₁ ^ 3 / u₂ ^ 3)).sub_const
        (3 * u₁ ^ 2 / u₂) using 1
      · ext w; simp only [id_eq]
      · ring
    rw [hfn, hd.deriv]
  have hpF0 : partialU (rationalSecondOrderRHS A 0 0) (v x) u₁ u₂ = 0 := by
    simp [partialU_apply, rationalSecondOrderRHS_apply, A]
  have hpF1 : partialUx (rationalSecondOrderRHS A 0 0) (v x) u₁ u₂ = -2 * u₁ / u₂ := by
    have hfn : (fun w ↦ rationalSecondOrderRHS A 0 0 (v x) w u₂) = fun w ↦ -(w ^ 2) / u₂ := by
      ext w; simp [rationalSecondOrderRHS_apply, A]
    have hd : HasDerivAt (fun w ↦ -(w ^ 2) / u₂) (-2 * u₁ / u₂) u₁ := by
      convert (hasDerivAt_pow 2 u₁).neg.div_const u₂ using 1; ring
    rw [partialUx_apply, hfn, hd.deriv]
  have hpF2 : partialUxx (rationalSecondOrderRHS A 0 0) (v x) u₁ u₂ = u₁ ^ 2 / u₂ ^ 2 := by
    have hfn : (fun w ↦ rationalSecondOrderRHS A 0 0 (v x) u₁ w) = fun w ↦ -(u₁ ^ 2) / w := by
      ext w; simp [rationalSecondOrderRHS_apply, A]
    have hd : HasDerivAt (fun w ↦ -(u₁ ^ 2) / w) (u₁ ^ 2 / u₂ ^ 2) u₂ := by
      have h1' : HasDerivAt (fun w ↦ w⁻¹) (-1 / u₂ ^ 2) u₂ := by
        convert (hasDerivAt_id u₂).inv hv2_ne using 1
        · ext w; simp only [Pi.inv_apply, id_eq]
        · simp only [id_eq]
      convert h1'.const_mul (-(u₁ ^ 2)) using 1
      · ext w; simp only [div_eq_mul_inv]
      · ring
    rw [partialUxx_apply, hfn, hd.deriv]
  rw [lieBacklundResidual_apply, dtAlongFlow3_def, frechetDeriv2_apply]
  change deriv (fun w ↦ generalThirdOrderGenerator 2 A 0 f₁ 0 x w u₁ u₂ u₃) (v x) *
        evalSecondOrder (rationalSecondOrderRHS A 0 0) v x +
      deriv (fun w ↦ generalThirdOrderGenerator 2 A 0 f₁ 0 x (v x) w u₂ u₃) u₁ *
        deriv (evalSecondOrder (rationalSecondOrderRHS A 0 0) v) x +
      deriv (fun w ↦ generalThirdOrderGenerator 2 A 0 f₁ 0 x (v x) u₁ w u₃) u₂ *
        iteratedDeriv 2 (evalSecondOrder (rationalSecondOrderRHS A 0 0) v) x +
      deriv (fun w ↦ generalThirdOrderGenerator 2 A 0 f₁ 0 x (v x) u₁ u₂ w) u₃ *
        iteratedDeriv 3 (evalSecondOrder (rationalSecondOrderRHS A 0 0) v) x -
    (partialU (rationalSecondOrderRHS A 0 0) (v x) u₁ u₂ *
        evalThirdOrder (generalThirdOrderGenerator 2 A 0 f₁ 0) v x +
      partialUx (rationalSecondOrderRHS A 0 0) (v x) u₁ u₂ *
        deriv (evalThirdOrder (generalThirdOrderGenerator 2 A 0 f₁ 0) v) x +
      partialUxx (rationalSecondOrderRHS A 0 0) (v x) u₁ u₂ *
        iteratedDeriv 2 (evalThirdOrder (generalThirdOrderGenerator 2 A 0 f₁ 0) v) x) = 0
  rw [hdη_0, zero_mul, zero_add, hdη_1, hdη_2, hdη_3, hpF0, zero_mul, zero_add, hpF1, hpF2]
  rw [hF₁_ev.eq_of_nhds, hF₂_ev.eq_of_nhds, hdF3_val, hη₁_ev.eq_of_nhds, hdη2_val]
  dsimp only [G₁, G₂, H₁, u₁, u₂, u₃, u₄, u₅, u₁f, u₂f, u₃f, u₄f, u₅f]
  field_simp [hv2_ne]; ring

/-- Non-vacuity witness on the Subcase 1.3a jet domain: the smooth exponential profile
$v(x) = e^x$ satisfies $v'(x) > 0$ and $v''(x) \ne 0$ for every $x \in \mathbb{R}$, and
therefore annihilates the Lie-Bäcklund residual of `generalThirdOrderGenerator 2 A 0 f₁ 0`. -/
theorem isLieBacklundSymmetryOn_subcase13a_exp_witness (x : ℝ) :
    let A : ℝ → ℝ → ℝ := fun _ u₁ ↦ u₁ ^ 2
    let f₁ : ℝ → ℝ → ℝ → ℝ := fun _ _ u₁ ↦ 3 * u₁ ^ 2
    (x, Real.exp x, deriv Real.exp x, iteratedDeriv 2 Real.exp x) ∈
        {p : ℝ × ℝ × ℝ × ℝ | 0 < p.2.2.1 ∧ p.2.2.2 ≠ 0} ∧
      lieBacklundResidual (rationalSecondOrderRHS A 0 0)
        (generalThirdOrderGenerator 2 A 0 f₁ 0) Real.exp x = 0 := by
  intro A f₁
  have h1 : deriv Real.exp x = Real.exp x := by simp [Real.deriv_exp]
  have h2 : iteratedDeriv 2 Real.exp x = Real.exp x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_exp, Real.deriv_exp]
  have hmem : (x, Real.exp x, deriv Real.exp x, iteratedDeriv 2 Real.exp x) ∈
      {p : ℝ × ℝ × ℝ × ℝ | 0 < p.2.2.1 ∧ p.2.2.2 ≠ 0} := by
    simp only [Set.mem_ofPred_eq, h1, h2]
    exact ⟨Real.exp_pos x, (Real.exp_pos x).ne'⟩
  refine ⟨hmem, ?_⟩
  exact ((isLieBacklundSymmetryOn_iff _ _ _).mp isLieBacklundSymmetryOn_subcase13a_witness)
    Real.exp Real.contDiff_exp x hmem

end Papers.arxiv_2406_07425
