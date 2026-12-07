module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marianna Euler, Norbert Euler, "On
   2nd-order fully-nonlinear equations with links to 3rd-order fully-nonlinear equations",
   arXiv:2406.07425 (v2), https://arxiv.org/abs/2406.07425v2, DOI:
   https://doi.org/10.46298/ocnmp.13765. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07425.LieBacklund.Jets
public import Mathlib.Analysis.Calculus.MeanValue

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Schwarzian Necessity and Rational-Affine Classification (Proposition 1, Item 1)

This module formalizes Proposition 1 item 1 of `arXiv:2406.07425v2` under standard Lean axioms:

- **Affine $u_{xxx}$-structure of third-order symmetries**: any $C^3$ Lie-Bäcklund symmetry
  generator $\eta(x, u, u_x, u_{xx}, u_{xxx})$ of a non-degenerate $C^4$ equation
  $u_t = F(u, u_x, u_{xx})$ ($\partial_{u_{xx}} F \ne 0$) is affine in $u_{xxx}$,
  $\eta = \varphi(x, u, u_x, u_{xx}) u_{xxx} + \chi(x, u, u_x, u_{xx})$, and satisfies the
  determining PDE system (`isLieBacklundSymmetryOn_affine_structure`);
- **Schwarzian necessity**: `schwarzianUxxExpr F = 0` holds identically wherever
  $\partial_{u_{xxx}}\eta \ne 0$ (`schwarzianUxxExpr_eq_zero_of_isLieBacklundSymmetryOn`);
- **Sufficiency and ODE classification**: both `rationalSecondOrderRHS A B C`
  (with non-degeneracy $\partial_{u_{xx}} F \ne 0$ when $A \ne 0$) and the singular affine family
  $\alpha(u, u_x) u_{xx} + \beta(u, u_x)$ satisfy `schwarzianUxxExpr F = 0`; conversely, any
  $C^3$ function $f$ on an open interval with $f' \ne 0$ and `Dynamics.schwarzian f = 0` is either
  affine ($f'' \equiv 0$) or Möbius (`eq_affine_or_moebius_of_schwarzian_eq_zero`).

## Main declarations

- `Papers.arxiv_2406_07425.dirDeriv5_affine`,
  `Papers.arxiv_2406_07425.dirDeriv5_affine_coords`,
  `Papers.arxiv_2406_07425.lieBacklundResidual_jetPoly5_zero45_affineU3`,
  `Papers.arxiv_2406_07425.isLieBacklundSymmetryOn_affine_structure`
- `Papers.arxiv_2406_07425.schwarzianUxxExpr_eq_zero_of_isLieBacklundSymmetryOn`,
  `Papers.arxiv_2406_07425.partialUxx_rationalSecondOrderRHS_ne_zero`,
  `Papers.arxiv_2406_07425.schwarzianUxxExpr_rationalSecondOrderRHS`,
  `Papers.arxiv_2406_07425.iteratedDeriv_two_affineUxx_eq_zero`,
  `Papers.arxiv_2406_07425.schwarzianUxxExpr_affineUxx`,
  `Papers.arxiv_2406_07425.eq_affine_or_moebius_of_schwarzian_eq_zero`

## Source correspondence

- `main.tex` (`arXiv:2406.07425v2`), Section 2, Proposition 1,
  item 1 (`\label{Prop-Gen-LB-3rd-order}`, lines 441–468).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_07425

open Set Filter Topology

/-! ### Polynomial coefficient helpers and affine $u_{xxx}$ jet calculus -/

private lemma quad_coeff_eq_zero {a b c : ℝ} (h : ∀ t : ℝ, a * t ^ 2 + b * t + c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h0 := h 0; have h1 := h 1; have hm1 := h (-1)
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma cubic_coeff_eq_zero {a b c d : ℝ}
    (h : ∀ t : ℝ, a * t ^ 3 + b * t ^ 2 + c * t + d = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have h0 := h 0; have h1 := h 1; have hm1 := h (-1); have h2 := h 2
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Directional derivatives of an affine-in-$u_3$ function
$(x, u_0, u_1, u_2, u_3) \mapsto \psi_4(x, u_0, u_1, u_2)\, u_3 + \psi_0(x, u_0, u_1, u_2)$. -/
theorem dirDeriv5_affine {ψ₄ ψ₀ : ℝ × ℝ × ℝ × ℝ → ℝ} {x u₀ u₁ u₂ u₃ : ℝ}
    (h4 : DifferentiableAt ℝ ψ₄ (x, u₀, u₁, u₂))
    (h0 : DifferentiableAt ℝ ψ₀ (x, u₀, u₁, u₂)) :
    let H : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun q ↦
      ψ₄ (q.1, q.2.1, q.2.2.1, q.2.2.2.1) * q.2.2.2.2 + ψ₀ (q.1, q.2.1, q.2.2.1, q.2.2.2.1)
    let q : ℝ × ℝ × ℝ × ℝ × ℝ := (x, u₀, u₁, u₂, u₃); let r : ℝ × ℝ × ℝ × ℝ := (x, u₀, u₁, u₂)
    dirDeriv H (1, 0, 0, 0, 0) q = dirDeriv ψ₄ (1, 0, 0, 0) r * u₃ + dirDeriv ψ₀ (1, 0, 0, 0) r ∧
    dirDeriv H (0, 1, 0, 0, 0) q = dirDeriv ψ₄ (0, 1, 0, 0) r * u₃ + dirDeriv ψ₀ (0, 1, 0, 0) r ∧
    dirDeriv H (0, 0, 1, 0, 0) q = dirDeriv ψ₄ (0, 0, 1, 0) r * u₃ + dirDeriv ψ₀ (0, 0, 1, 0) r ∧
    dirDeriv H (0, 0, 0, 1, 0) q = dirDeriv ψ₄ (0, 0, 0, 1) r * u₃ + dirDeriv ψ₀ (0, 0, 0, 1) r ∧
    dirDeriv H (0, 0, 0, 0, 1) q = ψ₄ r := by
  intro H q r
  let π : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ := fun s ↦ (s.1, s.2.1, s.2.2.1, s.2.2.2.1)
  have hH_diff : DifferentiableAt ℝ H q :=
    ((h4.comp q (by fun_prop : DifferentiableAt ℝ π q)).mul (by fun_prop)).add
      (h0.comp q (by fun_prop))
  have heval : ∀ v : ℝ × ℝ × ℝ × ℝ × ℝ,
      dirDeriv H v q = dirDeriv ψ₄ (π v) r * u₃ + ψ₄ r * v.2.2.2.2 + dirDeriv ψ₀ (π v) r := by
    intro v
    have hπ_line : HasDerivAt (fun t : ℝ ↦ r + t • π v) (π v) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) r).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const (π v))
    have hπ_eq : ∀ t : ℝ, π (q + t • v) = r + t • π v := fun t ↦ by ext <;> simp [π, q, r]
    have ht_of : ∀ (ψ : ℝ × ℝ × ℝ × ℝ → ℝ), DifferentiableAt ℝ ψ r →
        HasDerivAt (fun t : ℝ ↦ ψ (π (q + t • v))) (dirDeriv ψ (π v) r) 0 := fun ψ hψ ↦ by
      simp only [hπ_eq]
      have h' : HasFDerivAt ψ (fderiv ℝ ψ r) (r + (0 : ℝ) • π v) := by simpa using hψ.hasFDerivAt
      simpa only [dirDeriv_apply, Function.comp_def, zero_smul, add_zero] using
        h'.comp_hasDerivAt (0 : ℝ) hπ_line
    have h5_t : HasDerivAt (fun t : ℝ ↦ (q + t • v).2.2.2.2) v.2.2.2.2 0 := by
      simpa [q] using (hasDerivAt_const (0 : ℝ) u₃).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const _)
    have hH_t : HasDerivAt (fun t : ℝ ↦ H (q + t • v))
        (dirDeriv ψ₄ (π v) r * u₃ + ψ₄ r * v.2.2.2.2 + dirDeriv ψ₀ (π v) r) 0 := by
      simpa [H, π, q, r] using ((ht_of ψ₄ h4).fun_mul h5_t).fun_add (ht_of ψ₀ h0)
    have hH_line : HasDerivAt (fun t : ℝ ↦ H (q + t • v)) (dirDeriv H v q) 0 := by
      have hH' : HasFDerivAt H (fderiv ℝ H q) (q + (0 : ℝ) • v) := by
        simpa using hH_diff.hasFDerivAt
      have hline : HasDerivAt (fun t : ℝ ↦ q + t • v) v 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) q).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)
      simpa only [dirDeriv_apply, Function.comp_def, zero_smul, add_zero] using
        hH'.comp_hasDerivAt (0 : ℝ) hline
    exact hH_line.unique hH_t
  refine ⟨by rw [heval]; simp only [π, mul_zero, add_zero],
    by rw [heval]; simp only [π, mul_zero, add_zero],
    by rw [heval]; simp only [π, mul_zero, add_zero],
    by rw [heval]; simp only [π, mul_zero, add_zero], ?_⟩
  rw [heval]
  simp only [π, show ((0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) = 0 from rfl,
    dirDeriv_zero_dir, zero_mul, zero_add, mul_one, add_zero]

/-- Coordinate and mixed second-order directional derivatives of a generator
$\eta(x, u_0, u_1, u_2, y_3) = \varphi(x, u_0, u_1, u_2)\, y_3 + \chi(x, u_0, u_1, u_2)$
locally affine in $u_3$. -/
theorem dirDeriv5_affine_coords {η : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {φ χ : ℝ → ℝ → ℝ → ℝ → ℝ}
    {x u₀ u₁ u₂ : ℝ}
    (hφ : ContDiffAt ℝ 2 (fun r : ℝ × ℝ × ℝ × ℝ ↦ φ r.1 r.2.1 r.2.2.1 r.2.2.2) (x, u₀, u₁, u₂))
    (hχ : ContDiffAt ℝ 2 (fun r : ℝ × ℝ × ℝ × ℝ ↦ χ r.1 r.2.1 r.2.2.1 r.2.2.2) (x, u₀, u₁, u₂))
    (hη_aff : ∀ᶠ r : ℝ × ℝ × ℝ × ℝ in 𝓝 (x, u₀, u₁, u₂), ∀ y₃ : ℝ,
      η r.1 r.2.1 r.2.2.1 r.2.2.2 y₃ = φ r.1 r.2.1 r.2.2.1 r.2.2.2 * y₃ +
        χ r.1 r.2.1 r.2.2.1 r.2.2.2) :
    let η₅ : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun q ↦ η q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
    let φ₄ : ℝ × ℝ × ℝ × ℝ → ℝ := fun r ↦ φ r.1 r.2.1 r.2.2.1 r.2.2.2
    let χ₄ : ℝ × ℝ × ℝ × ℝ → ℝ := fun r ↦ χ r.1 r.2.1 r.2.2.1 r.2.2.2
    let r : ℝ × ℝ × ℝ × ℝ := (x, u₀, u₁, u₂)
    (∀ u₃ : ℝ, dirDeriv η₅ (0, 0, 0, 0, 1) (x, u₀, u₁, u₂, u₃) = φ x u₀ u₁ u₂) ∧
    (∀ (u₃ : ℝ) (gv : ℝ × ℝ × ℝ × ℝ),
      dirDeriv η₅ (gv.1, gv.2.1, gv.2.2.1, gv.2.2.2, 0) (x, u₀, u₁, u₂, u₃) =
        dirDeriv φ₄ gv r * u₃ + dirDeriv χ₄ gv r) ∧
    (∀ (u₃ : ℝ) (gv gw : ℝ × ℝ × ℝ × ℝ),
      dirDeriv (dirDeriv η₅ (gv.1, gv.2.1, gv.2.2.1, gv.2.2.2, 0))
        (gw.1, gw.2.1, gw.2.2.1, gw.2.2.2, 0) (x, u₀, u₁, u₂, u₃) =
        dirDeriv (dirDeriv φ₄ gv) gw r * u₃ + dirDeriv (dirDeriv χ₄ gv) gw r) ∧
    (∀ (u₃ : ℝ) (gv : ℝ × ℝ × ℝ × ℝ),
      dirDeriv (dirDeriv η₅ (0, 0, 0, 0, 1))
        (gv.1, gv.2.1, gv.2.2.1, gv.2.2.2, 0) (x, u₀, u₁, u₂, u₃) = dirDeriv φ₄ gv r) := by
  intro η₅ φ₄ χ₄ r
  let π : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ := fun s ↦ (s.1, s.2.1, s.2.2.1, s.2.2.2.1)
  let H₅ : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun q ↦ φ₄ (π q) * q.2.2.2.2 + χ₄ (π q)
  have hπ_cont : Continuous π := by dsimp only [π]; fun_prop
  have hη_eq_H : ∀ u₃ : ℝ, η₅ =ᶠ[𝓝 (x, u₀, u₁, u₂, u₃)] H₅ := fun u₃ ↦ by
    filter_upwards [hπ_cont.continuousAt.eventually hη_aff] with q hq; exact hq q.2.2.2.2
  have hlin4 : ∀ (gv : ℝ × ℝ × ℝ × ℝ) (ψ : ℝ × ℝ × ℝ × ℝ → ℝ) (s : ℝ × ℝ × ℝ × ℝ),
      dirDeriv ψ gv s = gv.1 * dirDeriv ψ (1, 0, 0, 0) s + gv.2.1 * dirDeriv ψ (0, 1, 0, 0) s +
        gv.2.2.1 * dirDeriv ψ (0, 0, 1, 0) s + gv.2.2.2 * dirDeriv ψ (0, 0, 0, 1) s :=
    fun gv ψ s ↦ by
      have hvec : gv = gv.1 • (1, 0, 0, 0) + gv.2.1 • (0, 1, 0, 0) +
          gv.2.2.1 • (0, 0, 1, 0) + gv.2.2.2 • (0, 0, 0, 1) := by ext <;> simp
      conv_lhs => rw [hvec]
      simp only [dirDeriv_add_dir, dirDeriv_smul_dir]
  have hlin5 : ∀ (gv : ℝ × ℝ × ℝ × ℝ) (ψ : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (s : ℝ × ℝ × ℝ × ℝ × ℝ),
      dirDeriv ψ (gv.1, gv.2.1, gv.2.2.1, gv.2.2.2, 0) s =
        gv.1 * dirDeriv ψ (1, 0, 0, 0, 0) s + gv.2.1 * dirDeriv ψ (0, 1, 0, 0, 0) s +
        gv.2.2.1 * dirDeriv ψ (0, 0, 1, 0, 0) s + gv.2.2.2 * dirDeriv ψ (0, 0, 0, 1, 0) s :=
    fun gv ψ s ↦ by
      have hvec : (gv.1, gv.2.1, gv.2.2.1, gv.2.2.2, (0 : ℝ)) =
          gv.1 • (1, 0, 0, 0, 0) + gv.2.1 • (0, 1, 0, 0, 0) + gv.2.2.1 • (0, 0, 1, 0, 0) +
          gv.2.2.2 • (0, 0, 0, 1, 0) := by ext <;> simp
      conv_lhs => rw [hvec]
      simp only [dirDeriv_add_dir, dirDeriv_smul_dir]
  have hev_r : ∀ᶠ s : ℝ × ℝ × ℝ × ℝ in 𝓝 r,
      DifferentiableAt ℝ φ₄ s ∧ DifferentiableAt ℝ χ₄ s := by
    filter_upwards [hφ.eventually (by norm_num), hχ.eventually (by norm_num)] with s h4 h0
    exact ⟨h4.differentiableAt (by norm_num), h0.differentiableAt (by norm_num)⟩
  have h1_nhds : ∀ (gv : ℝ × ℝ × ℝ × ℝ) (u₃ : ℝ),
      dirDeriv η₅ (gv.1, gv.2.1, gv.2.2.1, gv.2.2.2, 0) =ᶠ[𝓝 (x, u₀, u₁, u₂, u₃)]
        fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦ dirDeriv φ₄ gv (π q) * q.2.2.2.2 + dirDeriv χ₄ gv (π q) := by
    intro gv u₃
    filter_upwards [(hη_eq_H u₃).eventually_nhds,
      hπ_cont.continuousAt.eventually hev_r] with q hq hr
    have hfq : dirDeriv η₅ (gv.1, gv.2.1, gv.2.2.1, gv.2.2.2, 0) q =
        dirDeriv H₅ (gv.1, gv.2.1, gv.2.2.1, gv.2.2.2, 0) q := dirDeriv_congr_nhds hq
    have hd := dirDeriv5_affine hr.1 hr.2 (x := q.1) (u₀ := q.2.1) (u₁ := q.2.2.1)
      (u₂ := q.2.2.2.1) (u₃ := q.2.2.2.2)
    rw [hfq, hlin5 gv H₅ q, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hlin4 gv φ₄, hlin4 gv χ₄]
    dsimp only [π]; ring
  have hf3_nhds : ∀ u₃ : ℝ, dirDeriv η₅ (0, 0, 0, 0, 1) =ᶠ[𝓝 (x, u₀, u₁, u₂, u₃)]
      fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦ (0 : ℝ) * q.2.2.2.2 + φ₄ (π q) := fun u₃ ↦ by
    filter_upwards [(hη_eq_H u₃).eventually_nhds,
      hπ_cont.continuousAt.eventually hev_r] with q hq hr
    have hfq : dirDeriv η₅ (0, 0, 0, 0, 1) q = dirDeriv H₅ (0, 0, 0, 0, 1) q :=
      dirDeriv_congr_nhds hq
    rw [hfq, (dirDeriv5_affine hr.1 hr.2).2.2.2.2, zero_mul, zero_add]
  refine ⟨fun u₃ ↦ by simpa [π] using (hf3_nhds u₃).eq_of_nhds,
    fun u₃ gv ↦ (h1_nhds gv u₃).eq_of_nhds, ?_, ?_⟩
  · intro u₃ gv gw
    have hdφ := (contDiffAt_dirDeriv (v := gv) hφ
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
    have hdχ := (contDiffAt_dirDeriv (v := gv) hχ
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
    let G₅ : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun q ↦
      dirDeriv φ₄ gv (π q) * q.2.2.2.2 + dirDeriv χ₄ gv (π q)
    have hf_eq : dirDeriv (dirDeriv η₅ (gv.1, gv.2.1, gv.2.2.1, gv.2.2.2, 0))
        (gw.1, gw.2.1, gw.2.2.1, gw.2.2.2, 0) (x, u₀, u₁, u₂, u₃) =
        dirDeriv G₅ (gw.1, gw.2.1, gw.2.2.1, gw.2.2.2, 0) (x, u₀, u₁, u₂, u₃) :=
      dirDeriv_congr_nhds (h1_nhds gv u₃)
    have hd := dirDeriv5_affine hdφ hdχ (x := x) (u₀ := u₀) (u₁ := u₁) (u₂ := u₂) (u₃ := u₃)
    rw [hf_eq, hlin5 gw G₅, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1,
      hlin4 gw (dirDeriv φ₄ gv), hlin4 gw (dirDeriv χ₄ gv)]; ring
  · intro u₃ gv
    let Z₅ : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun q ↦ (0 : ℝ) * q.2.2.2.2 + φ₄ (π q)
    have hf_eq : dirDeriv (dirDeriv η₅ (0, 0, 0, 0, 1))
        (gv.1, gv.2.1, gv.2.2.1, gv.2.2.2, 0) (x, u₀, u₁, u₂, u₃) =
        dirDeriv Z₅ (gv.1, gv.2.1, gv.2.2.1, gv.2.2.2, 0) (x, u₀, u₁, u₂, u₃) :=
      dirDeriv_congr_nhds (hf3_nhds u₃)
    have hd := dirDeriv5_affine (differentiableAt_const (0 : ℝ))
      (hφ.differentiableAt (by norm_num)) (x := x) (u₀ := u₀) (u₁ := u₁) (u₂ := u₂) (u₃ := u₃)
    rw [hf_eq, hlin5 gv Z₅, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hlin4 gv φ₄]
    simp [dirDeriv_apply, φ₄, r]

/-- Cubic-in-$u_3$ expansion of `lieBacklundResidual F η (jetPoly5 x u₀ u₁ u₂ u₃ 0 0) x`
when $\eta$ is locally affine in $u_3$. -/
theorem lieBacklundResidual_jetPoly5_zero45_affineU3 {F : ℝ → ℝ → ℝ → ℝ}
    {η : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {φ χ : ℝ → ℝ → ℝ → ℝ → ℝ} {x u₀ u₁ u₂ : ℝ}
    (hF : ContDiffAt ℝ 4 (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (u₀, u₁, u₂))
    (hη : ∀ u₃ : ℝ, ContDiffAt ℝ 3
      (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦ η q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) (x, u₀, u₁, u₂, u₃))
    (hφ : ContDiffAt ℝ 2 (fun r : ℝ × ℝ × ℝ × ℝ ↦ φ r.1 r.2.1 r.2.2.1 r.2.2.2) (x, u₀, u₁, u₂))
    (hχ : ContDiffAt ℝ 2 (fun r : ℝ × ℝ × ℝ × ℝ ↦ χ r.1 r.2.1 r.2.2.1 r.2.2.2) (x, u₀, u₁, u₂))
    (hη_aff : ∀ᶠ r : ℝ × ℝ × ℝ × ℝ in 𝓝 (x, u₀, u₁, u₂), ∀ y₃ : ℝ,
      η r.1 r.2.1 r.2.2.1 r.2.2.2 y₃ = φ r.1 r.2.1 r.2.2.1 r.2.2.2 * y₃ +
        χ r.1 r.2.1 r.2.2.1 r.2.2.2) :
    let F₃ : ℝ × ℝ × ℝ → ℝ := fun p ↦ F p.1 p.2.1 p.2.2; let p : ℝ × ℝ × ℝ := (u₀, u₁, u₂)
    let e₀ : ℝ × ℝ × ℝ := (1, 0, 0); let e₁ : ℝ × ℝ × ℝ := (0, 1, 0)
    let e₂ : ℝ × ℝ × ℝ := (0, 0, 1)
    let φ₄ : ℝ × ℝ × ℝ × ℝ → ℝ := fun r ↦ φ r.1 r.2.1 r.2.2.1 r.2.2.2
    let χ₄ : ℝ × ℝ × ℝ × ℝ → ℝ := fun r ↦ χ r.1 r.2.1 r.2.2.1 r.2.2.2
    let r : ℝ × ℝ × ℝ × ℝ := (x, u₀, u₁, u₂)
    let gx : ℝ × ℝ × ℝ × ℝ := (1, 0, 0, 0); let g₀ : ℝ × ℝ × ℝ × ℝ := (0, 1, 0, 0)
    let g₁ : ℝ × ℝ × ℝ × ℝ := (0, 0, 1, 0); let g₂ : ℝ × ℝ × ℝ × ℝ := (0, 0, 0, 1)
    ∃ Q₁ R₃ L₁ L₀ : ℝ,
      Q₁ = 2 * dirDeriv (dirDeriv F₃ e₀) e₂ p * u₁ +
        2 * dirDeriv (dirDeriv F₃ e₁) e₂ p * u₂ + dirDeriv F₃ e₁ p ∧
      R₃ = 3 * dirDeriv (dirDeriv (dirDeriv F₃ e₀) e₂) e₂ p * u₁ +
        3 * dirDeriv (dirDeriv (dirDeriv F₃ e₁) e₂) e₂ p * u₂ +
        3 * dirDeriv (dirDeriv F₃ e₁) e₂ p ∧
      ∀ u₃ : ℝ, lieBacklundResidual F η (jetPoly5 x u₀ u₁ u₂ u₃ 0 0) x =
        (dirDeriv φ₄ g₂ r * dirDeriv (dirDeriv F₃ e₂) e₂ p +
            φ x u₀ u₁ u₂ * dirDeriv (dirDeriv (dirDeriv F₃ e₂) e₂) e₂ p -
            dirDeriv F₃ e₂ p * dirDeriv (dirDeriv φ₄ g₂) g₂ r) * u₃ ^ 3 +
          (dirDeriv φ₄ g₂ r * Q₁ + dirDeriv χ₄ g₂ r * dirDeriv (dirDeriv F₃ e₂) e₂ p +
            φ x u₀ u₁ u₂ * R₃ - dirDeriv F₃ e₁ p * dirDeriv φ₄ g₂ r -
            dirDeriv F₃ e₂ p * (2 * (dirDeriv (dirDeriv φ₄ g₂) gx r +
              dirDeriv (dirDeriv φ₄ g₂) g₀ r * u₁ + dirDeriv (dirDeriv φ₄ g₂) g₁ r * u₂) +
              dirDeriv (dirDeriv χ₄ g₂) g₂ r)) * u₃ ^ 2 + L₁ * u₃ + L₀ := by
  intro F₃ p e₀ e₁ e₂ φ₄ χ₄ r gx g₀ g₁ g₂
  obtain ⟨Q₁, Q₀, _, R₃, R₂, R₁, hQ₁, _, hR₃, hF_jets⟩ := evalSecondOrder_derivs_gen hF
  obtain ⟨h_f3, h1_aff, h2_aff, _⟩ := dirDeriv5_affine_coords hφ hχ hη_aff
  have hF_diff : DifferentiableAt ℝ F₃ p := hF.differentiableAt (by norm_num)
  let η₅ : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun q ↦ η q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
  let d2φ := fun (gv gw : ℝ × ℝ × ℝ × ℝ) ↦ dirDeriv (dirDeriv φ₄ gv) gw r
  let d2χ := fun (gv gw : ℝ × ℝ × ℝ × ℝ) ↦ dirDeriv (dirDeriv χ₄ gv) gw r
  let L₁ := dirDeriv φ₄ g₀ r * F u₀ u₁ u₂ +
    dirDeriv φ₄ g₁ r * (dirDeriv F₃ e₀ p * u₁ + dirDeriv F₃ e₁ p * u₂) +
    dirDeriv χ₄ g₁ r * dirDeriv F₃ e₂ p + dirDeriv φ₄ g₂ r * Q₀ + dirDeriv χ₄ g₂ r * Q₁ +
    φ x u₀ u₁ u₂ * R₂ - (dirDeriv F₃ e₀ p * φ x u₀ u₁ u₂ +
      dirDeriv F₃ e₁ p * (dirDeriv φ₄ gx r + dirDeriv φ₄ g₀ r * u₁ +
        dirDeriv φ₄ g₁ r * u₂ + dirDeriv χ₄ g₂ r) +
      dirDeriv F₃ e₂ p * ((d2φ gx gx + d2φ gx g₀ * u₁ + d2φ gx g₁ * u₂ + d2χ gx g₂) +
        (d2φ g₀ gx + d2φ g₀ g₀ * u₁ + d2φ g₀ g₁ * u₂ + d2χ g₀ g₂) * u₁ +
        (d2φ g₁ gx + d2φ g₁ g₀ * u₁ + d2φ g₁ g₁ * u₂ + d2χ g₁ g₂) * u₂ +
        (d2χ g₂ gx + d2χ g₂ g₀ * u₁ + d2χ g₂ g₁ * u₂) + dirDeriv φ₄ g₀ r * u₂ + dirDeriv χ₄ g₁ r))
  let L₀ := dirDeriv χ₄ g₀ r * F u₀ u₁ u₂ +
    dirDeriv χ₄ g₁ r * (dirDeriv F₃ e₀ p * u₁ + dirDeriv F₃ e₁ p * u₂) +
    dirDeriv χ₄ g₂ r * Q₀ + φ x u₀ u₁ u₂ * R₁ -
    (dirDeriv F₃ e₀ p * χ x u₀ u₁ u₂ +
      dirDeriv F₃ e₁ p * (dirDeriv χ₄ gx r + dirDeriv χ₄ g₀ r * u₁ + dirDeriv χ₄ g₁ r * u₂) +
      dirDeriv F₃ e₂ p * ((d2χ gx gx + d2χ gx g₀ * u₁ + d2χ gx g₁ * u₂) +
        (d2χ g₀ gx + d2χ g₀ g₀ * u₁ + d2χ g₀ g₁ * u₂) * u₁ +
        (d2χ g₁ gx + d2χ g₁ g₀ * u₁ + d2χ g₁ g₁ * u₂) * u₂ + dirDeriv χ₄ g₀ r * u₂))
  refine ⟨Q₁, R₃, L₁, L₀, hQ₁, hR₃, fun u₃ ↦ ?_⟩
  obtain ⟨S₀, hS₀, hη_jets⟩ := evalThirdOrder_derivs_gen (hη u₃)
  obtain ⟨hg0, hg1, hg2, hg3⟩ := hF_jets (jetPoly5 x u₀ u₁ u₂ u₃ 0 0) x
    (contDiff_jetPoly5 _ _ _ _ _ _ _) (jetPoly5_eval_self _ _ _ _ _ _ _)
    (deriv_jetPoly5_self _ _ _ _ _ _ _) (iteratedDeriv_two_jetPoly5_self _ _ _ _ _ _ _)
  obtain ⟨hψ0, hψ1, hψ2⟩ := hη_jets (jetPoly5 x u₀ u₁ u₂ u₃ 0 0)
    (contDiff_jetPoly5 _ _ _ _ _ _ _) (jetPoly5_eval_self _ _ _ _ _ _ _)
    (deriv_jetPoly5_self _ _ _ _ _ _ _) (iteratedDeriv_two_jetPoly5_self _ _ _ _ _ _ _)
    (iteratedDeriv_three_jetPoly5_self _ _ _ _ _ _ _)
  have hη_diff : DifferentiableAt ℝ η₅ (x, u₀, u₁, u₂, u₃) :=
    (hη u₃).differentiableAt (by norm_num)
  rw [lieBacklundResidual_apply, dtAlongFlow3_def, frechetDeriv2_apply]
  simp only [jetPoly5_eval_self, deriv_jetPoly5_self, iteratedDeriv_two_jetPoly5_self,
    iteratedDeriv_three_jetPoly5_self, iteratedDeriv_four_jetPoly5_self,
    iteratedDeriv_five_jetPoly5_self] at hg0 hg1 hg2 hg3 hψ0 hψ1 hψ2 ⊢
  rw [partialU_apply, partialUx_apply, partialUxx_apply,
    ← dirDeriv3_e₀ hF_diff, ← dirDeriv3_e₁ hF_diff, ← dirDeriv3_e₂ hF_diff,
    ← dirDeriv5_e₀ hη_diff, ← dirDeriv5_e₁ hη_diff, ← dirDeriv5_e₂ hη_diff,
    ← dirDeriv5_e₃ hη_diff, hg0, hg1, hg2, hg3, hψ0, hψ1, hψ2, hS₀,
    hη_aff.self_of_nhds u₃, h_f3 u₃]
  rw [h1_aff u₃ gx, h1_aff u₃ g₀, h1_aff u₃ g₁, h1_aff u₃ g₂,
    h2_aff u₃ gx gx, h2_aff u₃ gx g₀, h2_aff u₃ gx g₁, h2_aff u₃ gx g₂,
    h2_aff u₃ g₀ gx, h2_aff u₃ g₀ g₀, h2_aff u₃ g₀ g₁, h2_aff u₃ g₀ g₂,
    h2_aff u₃ g₁ gx, h2_aff u₃ g₁ g₀, h2_aff u₃ g₁ g₁, h2_aff u₃ g₁ g₂,
    h2_aff u₃ g₂ gx, h2_aff u₃ g₂ g₀, h2_aff u₃ g₂ g₁, h2_aff u₃ g₂ g₂]
  dsimp only [L₁, L₀, d2φ, d2χ]
  rw [dirDeriv_comm hφ g₂ gx, dirDeriv_comm hφ g₂ g₀, dirDeriv_comm hφ g₂ g₁]; ring

/-- Determining system for any $C^3$ Lie-Bäcklund symmetry generator
$\eta(x, u, u_x, u_{xx}, u_{xxx})$ of a non-degenerate $C^4$ equation
$u_t = F(u, u_x, u_{xx})$ ($\partial_{u_{xx}} F \ne 0$) on an open product domain:
$\eta$ is affine in $u_{xxx}$, $\eta = \varphi u_{xxx} + \chi$, and $(\varphi, \chi, F)$ satisfy
all determining PDEs from vanishing of the $u_{xxxx}^2$, $u_{xxxx}$, $u_{xxx}^3$, and
$u_{xxx}^2$ coefficients. -/
theorem isLieBacklundSymmetryOn_affine_structure {F : ℝ → ℝ → ℝ → ℝ}
    {η : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {Iₓ I₀ I₁ I₂ : Set ℝ}
    (hIₓ : IsOpen Iₓ) (hI₀ : IsOpen I₀) (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂)
    (hF : ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂,
      ContDiffAt ℝ 4 (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (u₀, u₁, u₂))
    (hF₂ : ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂, partialUxx F u₀ u₁ u₂ ≠ 0)
    (hη : ∀ x ∈ Iₓ, ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂, ∀ u₃ : ℝ,
      ContDiffAt ℝ 3
        (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦ η q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) (x, u₀, u₁, u₂, u₃))
    (hsym : IsLieBacklundSymmetryOn F η (Iₓ ×ˢ I₀ ×ˢ I₁ ×ˢ I₂)) :
    let φ : ℝ → ℝ → ℝ → ℝ → ℝ := fun x u₀ u₁ u₂ ↦ deriv (fun w ↦ η x u₀ u₁ u₂ w) 0
    let χ : ℝ → ℝ → ℝ → ℝ → ℝ := fun x u₀ u₁ u₂ ↦ η x u₀ u₁ u₂ 0
    let F₃ : ℝ × ℝ × ℝ → ℝ := fun p ↦ F p.1 p.2.1 p.2.2
    let e₀ : ℝ × ℝ × ℝ := (1, 0, 0); let e₁ : ℝ × ℝ × ℝ := (0, 1, 0)
    let e₂ : ℝ × ℝ × ℝ := (0, 0, 1)
    let φ₄ : ℝ × ℝ × ℝ × ℝ → ℝ := fun r ↦ φ r.1 r.2.1 r.2.2.1 r.2.2.2
    let χ₄ : ℝ × ℝ × ℝ × ℝ → ℝ := fun r ↦ χ r.1 r.2.1 r.2.2.1 r.2.2.2
    let gx : ℝ × ℝ × ℝ × ℝ := (1, 0, 0, 0); let g₀ : ℝ × ℝ × ℝ × ℝ := (0, 1, 0, 0)
    let g₁ : ℝ × ℝ × ℝ × ℝ := (0, 0, 1, 0); let g₂ : ℝ × ℝ × ℝ × ℝ := (0, 0, 0, 1)
    ∀ x ∈ Iₓ, ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂,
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
            dirDeriv (dirDeriv χ₄ g₂) g₂ r) = 0 := by
  intro φ χ F₃ e₀ e₁ e₂ φ₄ χ₄ gx g₀ g₁ g₂
  let η₅ : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun q ↦ η q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
  let ex : ℝ × ℝ × ℝ × ℝ × ℝ := (1, 0, 0, 0, 0); let f₀ : ℝ × ℝ × ℝ × ℝ × ℝ := (0, 1, 0, 0, 0)
  let f₁ : ℝ × ℝ × ℝ × ℝ × ℝ := (0, 0, 1, 0, 0); let f₂ : ℝ × ℝ × ℝ × ℝ × ℝ := (0, 0, 0, 1, 0)
  let f₃ : ℝ × ℝ × ℝ × ℝ × ℝ := (0, 0, 0, 0, 1)
  have hres : ∀ x ∈ Iₓ, ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂, ∀ u₃ u₄ u₅ : ℝ,
      lieBacklundResidual F η (jetPoly5 x u₀ u₁ u₂ u₃ u₄ u₅) x = 0 :=
    fun x hx u₀ hu₀ u₁ hu₁ u₂ hu₂ u₃ u₄ u₅ ↦
      ((isLieBacklundSymmetryOn_iff F η (Iₓ ×ˢ I₀ ×ˢ I₁ ×ˢ I₂)).mp hsym)
        (jetPoly5 x u₀ u₁ u₂ u₃ u₄ u₅) (contDiff_jetPoly5 x u₀ u₁ u₂ u₃ u₄ u₅) x
        (by simp [hx, hu₀, hu₁, hu₂])
  have haff_all : ∀ x ∈ Iₓ, ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂, ∀ y₃ : ℝ,
      η x u₀ u₁ u₂ y₃ = φ x u₀ u₁ u₂ * y₃ + χ x u₀ u₁ u₂ := fun x hx u₀ hu₀ u₁ hu₁ u₂ hu₂ ↦ by
    have hF2_ne : dirDeriv F₃ e₂ (u₀, u₁, u₂) ≠ 0 := by
      rw [dirDeriv3_e₂ ((hF u₀ hu₀ u₁ hu₁ u₂ hu₂).differentiableAt (by norm_num)),
        ← partialUxx_apply]
      exact hF₂ u₀ hu₀ u₁ hu₁ u₂ hu₂
    have hd33 : ∀ u₃ : ℝ, dirDeriv (dirDeriv η₅ f₃) f₃ (x, u₀, u₁, u₂, u₃) = 0 := fun u₃ ↦ by
      obtain ⟨h2, _, _⟩ := quad_coeff_eq_zero (fun u₄ ↦ by
        rw [← lieBacklundResidual_jetPoly5_expand (hF u₀ hu₀ u₁ hu₁ u₂ hu₂)
          (hη x hx u₀ hu₀ u₁ hu₁ u₂ hu₂ u₃) u₄ 0]
        exact hres x hx u₀ hu₀ u₁ hu₁ u₂ hu₂ u₃ u₄ 0)
      exact (mul_eq_zero.mp h2).resolve_left (neg_ne_zero.mpr hF2_ne)
    let g' : ℝ → ℝ := fun y₃ ↦ dirDeriv η₅ f₃ (x, u₀, u₁, u₂, y₃)
    have hg'_deriv : ∀ y₃ : ℝ, HasDerivAt g' 0 y₃ := fun y₃ ↦
      (dirDeriv5_hasDerivAt_4 ((contDiffAt_dirDeriv (v := f₃)
        (hη x hx u₀ hu₀ u₁ hu₁ u₂ hu₂ y₃) (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).differentiableAt
          (by norm_num))).congr_deriv (hd33 y₃)
    obtain ⟨c, hc⟩ := isOpen_univ.exists_is_const_of_deriv_eq_zero isPreconnected_univ
      (fun y₃ _ ↦ (hg'_deriv y₃).differentiableAt.differentiableWithinAt)
      (fun y₃ _ ↦ (hg'_deriv y₃).deriv)
    have hg'_eq : ∀ y₃ : ℝ, g' y₃ = φ x u₀ u₁ u₂ := fun y₃ ↦ by
      rw [hc y₃ trivial, ← hc 0 trivial]; dsimp only [g', f₃, φ]
      exact dirDeriv5_e₃ ((hη x hx u₀ hu₀ u₁ hu₁ u₂ hu₂ 0).differentiableAt (by norm_num))
    have hg_deriv : ∀ y₃ : ℝ, HasDerivAt (fun t ↦ η x u₀ u₁ u₂ t - φ x u₀ u₁ u₂ * t) 0 y₃ :=
      fun y₃ ↦ by
        have h1 := dirDeriv5_hasDerivAt_4
          ((hη x hx u₀ hu₀ u₁ hu₁ u₂ hu₂ y₃).differentiableAt (by norm_num))
        exact (h1.sub ((hasDerivAt_id y₃).const_mul (φ x u₀ u₁ u₂))).congr_deriv (by
          simp only [mul_one]
          change g' y₃ - φ x u₀ u₁ u₂ = 0
          rw [hg'_eq y₃, sub_self])
    obtain ⟨d, hd⟩ := isOpen_univ.exists_is_const_of_deriv_eq_zero isPreconnected_univ
      (fun y₃ _ ↦ (hg_deriv y₃).differentiableAt.differentiableWithinAt)
      (fun y₃ _ ↦ (hg_deriv y₃).deriv)
    intro y₃; have hy := hd y₃ trivial; rw [← hd 0 trivial] at hy; dsimp only [χ] at hy ⊢; linarith
  intro x hx u₀ hu₀ u₁ hu₁ u₂ hu₂ p r
  let ι : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ × ℝ := fun s ↦ (s.1, s.2.1, s.2.2.1, s.2.2.2, 0)
  have hι : ContDiff ℝ 3 ι := by fun_prop
  have hχ₄ : ContDiffAt ℝ 3 χ₄ r :=
    (hη x hx u₀ hu₀ u₁ hu₁ u₂ hu₂ 0).comp r (by exact hι.contDiffAt)
  have hbox : Iₓ ×ˢ I₀ ×ˢ I₁ ×ˢ I₂ ∈ 𝓝 r :=
    (hIₓ.prod (hI₀.prod (hI₁.prod hI₂))).mem_nhds ⟨hx, hu₀, hu₁, hu₂⟩
  have hφ₄ : ContDiffAt ℝ 2 φ₄ r := by
    have hev_eq : φ₄ =ᶠ[𝓝 r] (dirDeriv η₅ f₃) ∘ ι := by
      filter_upwards [hbox] with s hs
      dsimp only [φ₄, φ, Function.comp_def, ι, f₃]
      exact (dirDeriv5_e₃
        ((hη s.1 hs.1 s.2.1 hs.2.1 s.2.2.1 hs.2.2.1 s.2.2.2 hs.2.2.2 0).differentiableAt
          (by norm_num))).symm
    exact ((contDiffAt_dirDeriv (v := f₃) (hη x hx u₀ hu₀ u₁ hu₁ u₂ hu₂ 0)
      (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).comp r
      (hι.contDiffAt.of_le (by norm_num))).congr_of_eventuallyEq hev_eq
  have hη_aff : ∀ᶠ s : ℝ × ℝ × ℝ × ℝ in 𝓝 r, ∀ y₃ : ℝ,
      η s.1 s.2.1 s.2.2.1 s.2.2.2 y₃ = φ s.1 s.2.1 s.2.2.1 s.2.2.2 * y₃ +
        χ s.1 s.2.1 s.2.2.1 s.2.2.2 :=
    Filter.Eventually.mono hbox fun s hs ↦
      haff_all s.1 hs.1 s.2.1 hs.2.1 s.2.2.1 hs.2.2.1 s.2.2.2 hs.2.2.2
  obtain ⟨h_f3, _, _, h_f3_gv⟩ := dirDeriv5_affine_coords hφ₄ (hχ₄.of_le (by norm_num)) hη_aff
  have hu₄_lin : ∀ u₃ : ℝ,
      3 * dirDeriv (dirDeriv F₃ e₂) e₂ p * φ x u₀ u₁ u₂ * u₃ +
        3 * (dirDeriv (dirDeriv F₃ e₀) e₂ p * u₁ +
          dirDeriv (dirDeriv F₃ e₁) e₂ p * u₂) * φ x u₀ u₁ u₂ -
        2 * dirDeriv F₃ e₂ p *
          (dirDeriv φ₄ gx r + dirDeriv φ₄ g₀ r * u₁ +
            dirDeriv φ₄ g₁ r * u₂ + dirDeriv φ₄ g₂ r * u₃) = 0 := fun u₃ ↦ by
    obtain ⟨_, h1, _⟩ := quad_coeff_eq_zero (fun u₄ ↦ by
      rw [← lieBacklundResidual_jetPoly5_expand (hF u₀ hu₀ u₁ hu₁ u₂ hu₂)
        (hη x hx u₀ hu₀ u₁ hu₁ u₂ hu₂ u₃) u₄ 0]
      exact hres x hx u₀ hu₀ u₁ hu₁ u₂ hu₂ u₃ u₄ 0)
    have hη3_2 := (hη x hx u₀ hu₀ u₁ hu₁ u₂ hu₂ u₃).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
    rw [dirDeriv_comm hη3_2 ex f₃, dirDeriv_comm hη3_2 f₀ f₃,
      dirDeriv_comm hη3_2 f₁ f₃, dirDeriv_comm hη3_2 f₂ f₃,
      h_f3 u₃, h_f3_gv u₃ gx, h_f3_gv u₃ g₀, h_f3_gv u₃ g₁, h_f3_gv u₃ g₂] at h1
    exact h1
  have hlin1 := hu₄_lin 1; have hlin0 := hu₄_lin 0
  obtain ⟨Q₁, R₃, L₁, L₀, hQ₁, hR₃, hpoly3⟩ :=
    lieBacklundResidual_jetPoly5_zero45_affineU3 (hF u₀ hu₀ u₁ hu₁ u₂ hu₂)
      (hη x hx u₀ hu₀ u₁ hu₁ u₂ hu₂) hφ₄ (hχ₄.of_le (by norm_num)) hη_aff
  obtain ⟨hEqC, hEqD, _, _⟩ := cubic_coeff_eq_zero (fun u₃ ↦ by
    rw [← hpoly3 u₃]; exact hres x hx u₀ hu₀ u₁ hu₁ u₂ hu₂ u₃ 0 0)
  exact ⟨hφ₄, hχ₄, haff_all x hx u₀ hu₀ u₁ hu₁ u₂ hu₂, by linarith, by linarith, hEqC,
    ⟨Q₁, R₃, hQ₁, hR₃, hEqD⟩⟩

/-! ### Schwarzian necessity -/

/-- **Schwarzian necessity (`\label{SW-F}`, Proposition 1 item 1)**: if a second-order evolution
equation $u_t = F(u, u_x, u_{xx})$ with $F \in C^4$ and $\partial_{u_{xx}} F \ne 0$ admits a
genuinely third-order $C^3$ Lie-Bäcklund symmetry generator $\eta(x, u, u_x, u_{xx}, u_{xxx})$
($\partial_{u_{xxx}}\eta \ne 0$), then the Schwarzian derivative of $F$ with respect to $u_{xx}$
vanishes identically (`schwarzianUxxExpr F u₀ u₁ u₂ = 0`). -/
theorem schwarzianUxxExpr_eq_zero_of_isLieBacklundSymmetryOn
    {F : ℝ → ℝ → ℝ → ℝ} {η : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {Iₓ I₀ I₁ I₂ : Set ℝ}
    (hIₓ : IsOpen Iₓ) (hI₀ : IsOpen I₀) (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂)
    (hF : ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂,
      ContDiffAt ℝ 4 (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (u₀, u₁, u₂))
    (hF₂ : ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂, partialUxx F u₀ u₁ u₂ ≠ 0)
    (hη : ∀ x ∈ Iₓ, ∀ u₀ ∈ I₀, ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂, ∀ u₃ : ℝ,
      ContDiffAt ℝ 3
        (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦ η q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) (x, u₀, u₁, u₂, u₃))
    (hsym : IsLieBacklundSymmetryOn F η (Iₓ ×ˢ I₀ ×ˢ I₁ ×ˢ I₂))
    {x u₀ u₁ u₂ u₃ : ℝ} (hx : x ∈ Iₓ) (hu₀ : u₀ ∈ I₀) (hu₁ : u₁ ∈ I₁) (hu₂ : u₂ ∈ I₂)
    (hη₃ : deriv (fun w ↦ η x u₀ u₁ u₂ w) u₃ ≠ 0) :
    schwarzianUxxExpr F u₀ u₁ u₂ = 0 := by
  have haff := isLieBacklundSymmetryOn_affine_structure hIₓ hI₀ hI₁ hI₂ hF hF₂ hη hsym
  let φ : ℝ → ℝ → ℝ → ℝ → ℝ := fun x' y₀ y₁ y₂ ↦ deriv (fun w ↦ η x' y₀ y₁ y₂ w) 0
  let F₃ : ℝ × ℝ × ℝ → ℝ := fun p ↦ F p.1 p.2.1 p.2.2
  let φ₄ : ℝ × ℝ × ℝ × ℝ → ℝ := fun r ↦ φ r.1 r.2.1 r.2.2.1 r.2.2.2
  let e₂ : ℝ × ℝ × ℝ := (0, 0, 1); let g₂ : ℝ × ℝ × ℝ × ℝ := (0, 0, 0, 1)
  obtain ⟨hφ₄, _, hη_lin, hEqA, _, _, _⟩ := haff x hx u₀ hu₀ u₁ hu₁ u₂ hu₂
  have hφ_ne : φ x u₀ u₁ u₂ ≠ 0 := fun h0 ↦ hη₃ <| by
    have hfn : (fun w ↦ η x u₀ u₁ u₂ w) = fun _ ↦ η x u₀ u₁ u₂ 0 := by
      ext w; rw [hη_lin w]; dsimp only [φ] at h0 ⊢; rw [h0, zero_mul, zero_add]
    rw [hfn, deriv_const]
  let f : ℝ → ℝ := fun z ↦ F u₀ u₁ z
  have hf_d1 : ∀ z ∈ I₂, deriv f z = dirDeriv F₃ e₂ (u₀, u₁, z) := fun z hz ↦
    (dirDeriv3_e₂ ((hF u₀ hu₀ u₁ hu₁ z hz).differentiableAt (by norm_num))).symm
  have hf_d2 : ∀ z ∈ I₂, iteratedDeriv 2 f z = dirDeriv (dirDeriv F₃ e₂) e₂ (u₀, u₁, z) :=
    fun z hz ↦ by
      have hev : deriv f =ᶠ[𝓝 z] fun t ↦ dirDeriv F₃ e₂ (u₀, u₁, t) :=
        Filter.eventuallyEq_of_mem (hI₂.mem_nhds hz) hf_d1
      rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
      exact (dirDeriv3_hasDerivAt_2 ((contDiffAt_dirDeriv (hF u₀ hu₀ u₁ hu₁ z hz)
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 4)).differentiableAt one_ne_zero)).deriv
  have hf_d3 : iteratedDeriv 3 f u₂ = dirDeriv (dirDeriv (dirDeriv F₃ e₂) e₂) e₂ (u₀, u₁, u₂) := by
    have hev : iteratedDeriv 2 f =ᶠ[𝓝 u₂] fun t ↦ dirDeriv (dirDeriv F₃ e₂) e₂ (u₀, u₁, t) :=
      Filter.eventuallyEq_of_mem (hI₂.mem_nhds hu₂) hf_d2
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hev.deriv_eq]
    exact (dirDeriv3_hasDerivAt_2 ((contDiffAt_dirDeriv (contDiffAt_dirDeriv
      (hF u₀ hu₀ u₁ hu₁ u₂ hu₂) (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 4))
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero)).deriv
  have hEqA_ev : (fun z ↦ 2 * dirDeriv F₃ e₂ (u₀, u₁, z) * dirDeriv φ₄ g₂ (x, u₀, u₁, z)) =ᶠ[𝓝 u₂]
      (fun z ↦ 3 * dirDeriv (dirDeriv F₃ e₂) e₂ (u₀, u₁, z) * φ₄ (x, u₀, u₁, z)) :=
    Filter.eventuallyEq_of_mem (hI₂.mem_nhds hu₂) fun z hz ↦ (haff x hx u₀ hu₀ u₁ hu₁ z hz).2.2.2.1
  have hdiff_eq := hEqA_ev.deriv_eq
  have hd1 := dirDeriv3_hasDerivAt_2 ((contDiffAt_dirDeriv (v := e₂) (hF u₀ hu₀ u₁ hu₁ u₂ hu₂)
    (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 4)).differentiableAt one_ne_zero)
  have hd2 := dirDeriv3_hasDerivAt_2 ((contDiffAt_dirDeriv (v := e₂) (contDiffAt_dirDeriv (v := e₂)
    (hF u₀ hu₀ u₁ hu₁ u₂ hu₂) (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 4))
    (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero)
  have hp0 := dirDeriv4_hasDerivAt_3 (hφ₄.differentiableAt (by norm_num))
  have hp1 := dirDeriv4_hasDerivAt_3 ((contDiffAt_dirDeriv (v := g₂) hφ₄
    (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero)
  rw [(((hd1.const_mul 2).fun_mul hp1).deriv), (((hd2.const_mul 3).fun_mul hp0).deriv)] at hdiff_eq
  have hrel1 : φ x u₀ u₁ u₂ * dirDeriv (dirDeriv (dirDeriv F₃ e₂) e₂) e₂ (u₀, u₁, u₂) =
      dirDeriv (dirDeriv F₃ e₂) e₂ (u₀, u₁, u₂) * dirDeriv φ₄ g₂ (x, u₀, u₁, u₂) := by
    dsimp only [φ₄] at hdiff_eq; linarith
  have hrel2 : φ x u₀ u₁ u₂ *
      (2 * dirDeriv (dirDeriv (dirDeriv F₃ e₂) e₂) e₂ (u₀, u₁, u₂) * dirDeriv F₃ e₂ (u₀, u₁, u₂) -
        3 * dirDeriv (dirDeriv F₃ e₂) e₂ (u₀, u₁, u₂) ^ 2) = 0 := by
    calc φ x u₀ u₁ u₂ * (2 * dirDeriv (dirDeriv (dirDeriv F₃ e₂) e₂) e₂ (u₀, u₁, u₂) *
          dirDeriv F₃ e₂ (u₀, u₁, u₂) - 3 * dirDeriv (dirDeriv F₃ e₂) e₂ (u₀, u₁, u₂) ^ 2)
        = 2 * (φ x u₀ u₁ u₂ * dirDeriv (dirDeriv (dirDeriv F₃ e₂) e₂) e₂ (u₀, u₁, u₂)) *
            dirDeriv F₃ e₂ (u₀, u₁, u₂) -
          3 * dirDeriv (dirDeriv F₃ e₂) e₂ (u₀, u₁, u₂) ^ 2 * φ x u₀ u₁ u₂ := by ring
      _ = dirDeriv (dirDeriv F₃ e₂) e₂ (u₀, u₁, u₂) *
            (2 * dirDeriv F₃ e₂ (u₀, u₁, u₂) * dirDeriv φ₄ g₂ (x, u₀, u₁, u₂) -
              3 * dirDeriv (dirDeriv F₃ e₂) e₂ (u₀, u₁, u₂) * φ x u₀ u₁ u₂) := by
          rw [hrel1]; ring
      _ = 0 := by rw [hEqA, sub_self, mul_zero]
  have hS_num := (mul_eq_zero.mp hrel2).resolve_left hφ_ne
  have hd_ne : dirDeriv F₃ e₂ (u₀, u₁, u₂) ≠ 0 := by
    rw [← hf_d1 u₂ hu₂, ← partialUxx_apply]; exact hF₂ u₀ hu₀ u₁ hu₁ u₂ hu₂
  rw [schwarzianUxxExpr_def, hf_d1 u₂ hu₂, hf_d2 u₂ hu₂, hf_d3]
  change dirDeriv (dirDeriv (dirDeriv F₃ e₂) e₂) e₂ (u₀, u₁, u₂) *
      (dirDeriv F₃ e₂ (u₀, u₁, u₂))⁻¹ -
    (3 / 2 : ℝ) * (dirDeriv (dirDeriv F₃ e₂) e₂ (u₀, u₁, u₂)) ^ 2 *
      ((dirDeriv F₃ e₂ (u₀, u₁, u₂)) ^ 2)⁻¹ = 0
  field_simp; linarith

/-! ### Sufficiency and ODE classification for `schwarzianUxxExpr F = 0` -/

/-- Non-degeneracy of the Möbius-rational right-hand side `rationalSecondOrderRHS A B C`:
when $A(u_0, u_1) \ne 0$ and $u_2 + B(u_0, u_1) \ne 0$, the partial derivative
$\partial_{u_{xx}} F(u_0, u_1, u_2) = A(u_0, u_1) / (u_2 + B(u_0, u_1))^2$ is nonzero. -/
theorem partialUxx_rationalSecondOrderRHS_ne_zero (A B C : ℝ → ℝ → ℝ) (u₀ u₁ u₂ : ℝ)
    (hA : A u₀ u₁ ≠ 0) (hden : u₂ + B u₀ u₁ ≠ 0) :
    partialUxx (rationalSecondOrderRHS A B C) u₀ u₁ u₂ ≠ 0 := by
  have hd : HasDerivAt (fun w ↦ rationalSecondOrderRHS A B C u₀ u₁ w)
      (A u₀ u₁ / (u₂ + B u₀ u₁) ^ 2) u₂ := by
    convert ((((hasDerivAt_id u₂).add_const (B u₀ u₁)).inv hden).const_mul
      (-A u₀ u₁)).add_const (C u₀ u₁) using 1
    · ext w; simp [rationalSecondOrderRHS_apply, div_eq_mul_inv]
    · simp only [id_eq]; field_simp
  rw [partialUxx_apply, hd.deriv]
  exact div_ne_zero hA (pow_ne_zero 2 hden)

/-- The Möbius-rational second-order right-hand side
$F(u, u_x, u_{xx}) = -A(u, u_x) / (u_{xx} + B(u, u_x)) + C(u, u_x)$ has identically vanishing
Schwarzian derivative in $u_{xx}$ wherever $u_{xx} + B(u, u_x) \ne 0$ (regardless of whether
$A = 0$, while non-degeneracy $\partial_{u_{xx}} F \ne 0$ holds whenever $A \ne 0$). -/
theorem schwarzianUxxExpr_rationalSecondOrderRHS (A B C : ℝ → ℝ → ℝ) (u₀ u₁ u₂ : ℝ)
    (hden : u₂ + B u₀ u₁ ≠ 0) :
    schwarzianUxxExpr (rationalSecondOrderRHS A B C) u₀ u₁ u₂ = 0 := by
  rw [schwarzianUxxExpr_eq_schwarzian]
  have hopen : ∀ᶠ z in 𝓝 u₂, 1 * z + B u₀ u₁ ≠ 0 :=
    (by fun_prop : Continuous (fun z : ℝ ↦ 1 * z + B u₀ u₁)).continuousAt.eventually_ne
      (by simpa using hden)
  have hcongr : (fun z ↦ rationalSecondOrderRHS A B C u₀ u₁ z) =ᶠ[𝓝 u₂]
      (fun z ↦ (C u₀ u₁ * z + (C u₀ u₁ * B u₀ u₁ - A u₀ u₁)) / (1 * z + B u₀ u₁)) := by
    refine hopen.mono fun z hz ↦ ?_
    dsimp only; rw [rationalSecondOrderRHS_apply]
    have hz' : z + B u₀ u₁ ≠ 0 := by simpa using hz
    field_simp; ring
  rw [Dynamics.schwarzian_congr_nhds hcongr]
  exact Dynamics.schwarzian_moebius (by simpa using hden)

/-- The second $u_{xx}$-derivative of an affine function $u_{xx} \mapsto \alpha(u, u_x) u_{xx} +
\beta(u, u_x)$ vanishes identically. -/
theorem iteratedDeriv_two_affineUxx_eq_zero (α β : ℝ → ℝ → ℝ) (u₀ u₁ u₂ : ℝ) :
    iteratedDeriv 2 (fun z ↦ α u₀ u₁ * z + β u₀ u₁) u₂ = 0 := by
  have hd : deriv (fun z ↦ α u₀ u₁ * z + β u₀ u₁) = fun _ ↦ α u₀ u₁ := by
    ext z; simp
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd, deriv_const]

/-- The singular quasi-linear/semi-linear family
$F(u, u_x, u_{xx}) = \alpha(u, u_x) u_{xx} + \beta(u, u_x)$ has identically vanishing Schwarzian
derivative in $u_{xx}$. -/
theorem schwarzianUxxExpr_affineUxx (α β : ℝ → ℝ → ℝ) (u₀ u₁ u₂ : ℝ) :
    schwarzianUxxExpr (fun y₀ y₁ y₂ ↦ α y₀ y₁ * y₂ + β y₀ y₁) u₀ u₁ u₂ = 0 := by
  have h2 := iteratedDeriv_two_affineUxx_eq_zero α β u₀ u₁ u₂
  have h3 : iteratedDeriv 3 (fun z ↦ α u₀ u₁ * z + β u₀ u₁) u₂ = 0 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]
    have hev : iteratedDeriv 2 (fun z ↦ α u₀ u₁ * z + β u₀ u₁) = fun _ ↦ 0 := by
      ext z; exact iteratedDeriv_two_affineUxx_eq_zero α β u₀ u₁ z
    rw [hev, deriv_const]
  rw [schwarzianUxxExpr_def, h2, h3]; ring

/-- **Converse classification of vanishing Schwarzian derivative on an open interval**: if
$f : \mathbb{R} \to \mathbb{R}$ is $C^3$ on an open interval $I_2$ with $f'(u_2) \ne 0$ and
$S(f)(u_2) = 0$ for all $u_2 \in I_2$, then either $f'' \equiv 0$ on $I_2$ (the singular
affine/quasi-linear branch) or $f(u_2) = -a / (u_2 + b) + c$ for constants $a \ne 0, b, c$
(the Möbius branch). -/
theorem eq_affine_or_moebius_of_schwarzian_eq_zero {I₂ : Set ℝ}
    (hI₂ : IsOpen I₂) (hI₂_conn : I₂.OrdConnected) {f : ℝ → ℝ}
    (hf : ∀ u₂ ∈ I₂, ContDiffAt ℝ 3 f u₂) (hf' : ∀ u₂ ∈ I₂, deriv f u₂ ≠ 0)
    (hS : ∀ u₂ ∈ I₂, Dynamics.schwarzian f u₂ = 0) :
    (∀ u₂ ∈ I₂, iteratedDeriv 2 f u₂ = 0) ∨
      (∃ a b c : ℝ, a ≠ 0 ∧ ∀ u₂ ∈ I₂, u₂ + b ≠ 0 ∧ f u₂ = -a / (u₂ + b) + c) := by
  rcases I₂.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact Or.inl fun _ h ↦ False.elim h
  have hpre : IsPreconnected I₂ := hI₂_conn.isPreconnected
  have hdf2 : ∀ x ∈ I₂, ContDiffAt ℝ 2 (deriv f) x := fun x hx ↦ (hf x hx).derivWithin (by norm_num)
  have hddf1 : ∀ x ∈ I₂, ContDiffAt ℝ 1 (deriv (deriv f)) x :=
    fun x hx ↦ (hdf2 x hx).derivWithin (by norm_num)
  have hcont_f' : ContinuousOn (deriv f) I₂ := fun x hx ↦
    ((hdf2 x hx).differentiableAt (by norm_num)).continuousAt.continuousWithinAt
  let σ : ℝ := if 0 < deriv f x₀ then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hp_pos : ∀ x ∈ I₂, 0 < σ * deriv f x := fun x hx ↦ by
    dsimp only [σ]; split_ifs with hpos₀
    · rcases lt_trichotomy (deriv f x) 0 with hlt | heq | hgt
      · obtain ⟨z, hz, hzd⟩ :=
          hpre.intermediate_value₂ hx hx₀ hcont_f' continuousOn_const hlt.le hpos₀.le
        exact absurd hzd (hf' z hz)
      · exact absurd heq (hf' x hx)
      · simpa using hgt
    · have hneg₀ : deriv f x₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos₀) (hf' x₀ hx₀)
      rcases lt_trichotomy (deriv f x) 0 with hlt | heq | hgt
      · linarith
      · exact absurd heq (hf' x hx)
      · obtain ⟨z, hz, hzd⟩ :=
          hpre.intermediate_value₂ hx₀ hx hcont_f' continuousOn_const hneg₀.le hgt.le
        exact absurd hzd (hf' z hz)
  let p : ℝ → ℝ := fun x ↦ σ * deriv f x
  let g : ℝ → ℝ := fun x ↦ (Real.sqrt (p x))⁻¹
  have hp_d : ∀ x ∈ I₂, HasDerivAt p (σ * deriv (deriv f) x) x := fun x hx ↦
    ((hdf2 x hx).differentiableAt (by norm_num)).hasDerivAt.const_mul σ
  have hs_d : ∀ x ∈ I₂,
      HasDerivAt (fun y ↦ Real.sqrt (p y)) ((σ * deriv (deriv f) x) / (2 * Real.sqrt (p x))) x :=
    fun x hx ↦ (hp_d x hx).sqrt (hp_pos x hx).ne'
  have hg_d : ∀ x ∈ I₂, HasDerivAt g (-(σ * deriv (deriv f) x) / (2 * Real.sqrt (p x) ^ 3)) x :=
    fun x hx ↦ by
      convert (hs_d x hx).inv (Real.sqrt_pos.mpr (hp_pos x hx)).ne' using 1; field_simp
  let g₁ : ℝ → ℝ := fun x ↦ -(σ * deriv (deriv f) x) / (2 * Real.sqrt (p x) ^ 3)
  have hg₁_d : ∀ x ∈ I₂, HasDerivAt g₁ 0 x := fun x hx ↦ by
    have hpx := hp_pos x hx; have hs_ne := (Real.sqrt_pos.mpr hpx).ne'
    have hsq : Real.sqrt (p x) ^ 2 = p x := Real.sq_sqrt hpx.le
    have hnum := (((hddf1 x hx).differentiableAt (by norm_num)).hasDerivAt.const_mul σ).neg
    have hden : HasDerivAt (fun y ↦ 2 * Real.sqrt (p y) ^ 3)
        (2 * (3 * Real.sqrt (p x) ^ 2 * ((σ * deriv (deriv f) x) / (2 * Real.sqrt (p x))))) x := by
      convert ((hs_d x hx).pow 3).const_mul 2 using 1
    have hdiv := hnum.div hden (mul_ne_zero two_ne_zero (pow_ne_zero 3 hs_ne))
    have hSx := hS x hx
    rw [Dynamics.schwarzian_def] at hSx; simp only [iteratedDeriv_succ, iteratedDeriv_zero] at hSx
    have hf'x := hf' x hx
    have hS_alg : 2 * deriv (deriv (deriv f)) x * deriv f x - 3 * deriv (deriv f) x ^ 2 = 0 := by
      have := congrArg (fun t ↦ t * (2 * deriv f x ^ 2)) hSx; field_simp at this; linarith
    convert hdiv using 1
    dsimp only [Pi.neg_apply, Pi.div_apply]
    have h_id : (-(σ * deriv (deriv (deriv f)) x) * (2 * Real.sqrt (p x) ^ 3) -
        -(σ * deriv (deriv f) x) *
          (2 * (3 * Real.sqrt (p x) ^ 2 * ((σ * deriv (deriv f) x) / (2 * Real.sqrt (p x)))))) /
          (2 * Real.sqrt (p x) ^ 3) ^ 2 =
        -(σ ^ 2 * (2 * deriv (deriv (deriv f)) x * deriv f x - 3 * deriv (deriv f) x ^ 2)) /
          (4 * Real.sqrt (p x) ^ 5) := by
      have hpx_def : p x = σ * deriv f x := rfl; field_simp; rw [hsq, hpx_def]; ring
    rw [h_id, hS_alg, mul_zero, neg_zero, zero_div]
  obtain ⟨m, hm⟩ := hI₂.exists_is_const_of_deriv_eq_zero hpre
    (fun x hx ↦ (hg₁_d x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hg₁_d x hx).deriv)
  obtain ⟨k, hk⟩ := hI₂.exists_is_const_of_deriv_eq_zero hpre
    (fun x hx ↦ ((hg_d x hx).differentiableAt.sub
      ((hasDerivAt_id x).const_mul m).differentiableAt).differentiableWithinAt)
    (fun x hx ↦ by
      rw [((hg_d x hx).sub ((hasDerivAt_id x).const_mul m)).deriv, ← hm x hx]
      dsimp only [g₁, Pi.zero_apply]; ring)
  have hg_eq : ∀ x ∈ I₂, g x = m * x + k := fun x hx ↦ by
    have hkx := hk x hx; dsimp only [Pi.sub_apply, id_eq] at hkx; linarith
  have hp_from_g : ∀ x ∈ I₂, deriv f x = σ / g x ^ 2 := fun x hx ↦ by
    have hsq : Real.sqrt (p x) ^ 2 = p x := Real.sq_sqrt (hp_pos x hx).le
    dsimp only [g]; rw [inv_pow, div_inv_eq_mul, hsq]
    calc deriv f x = σ ^ 2 * deriv f x := by rw [hσ_sq, one_mul]
      _ = σ * p x := by simp only [p]; ring
  by_cases hm0 : m = 0
  · refine Or.inl fun u₂ hu₂ ↦ ?_
    have hderiv_ev : deriv f =ᶠ[𝓝 u₂] fun _ ↦ σ / k ^ 2 :=
      Filter.eventuallyEq_of_mem (hI₂.mem_nhds hu₂) fun x hx ↦ by
        rw [hp_from_g x hx, hg_eq x hx, hm0, zero_mul, zero_add]
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_ev.deriv_eq, deriv_const]
  · refine Or.inr ?_
    let b : ℝ := k / m; let a : ℝ := σ / m ^ 2
    have ha_ne : a ≠ 0 := div_ne_zero (by intro h0; rw [h0] at hσ_sq; norm_num at hσ_sq)
      (pow_ne_zero 2 hm0)
    have hden_ne : ∀ x ∈ I₂, x + b ≠ 0 := fun x hx ↦ by
      have hg_pos : 0 < g x := inv_pos.mpr (Real.sqrt_pos.mpr (hp_pos x hx))
      have hmxk : m * x + k ≠ 0 := by linarith [hg_eq x hx]
      rw [show x + b = (m * x + k) / m by simp only [b]; field_simp]; exact div_ne_zero hmxk hm0
    have hf'_moeb : ∀ x ∈ I₂, deriv f x = a / (x + b) ^ 2 := fun x hx ↦ by
      have hg_pos : 0 < g x := inv_pos.mpr (Real.sqrt_pos.mpr (hp_pos x hx))
      have hmxk : m * x + k ≠ 0 := by linarith [hg_eq x hx]
      rw [hp_from_g x hx, hg_eq x hx]; simp only [a, b]; field_simp
    obtain ⟨c, hc⟩ := hI₂.exists_is_const_of_deriv_eq_zero hpre
      (fun x hx ↦ (((hf x hx).differentiableAt (by norm_num)).sub
        ((differentiableAt_const (-a)).div ((differentiableAt_id).add (differentiableAt_const b))
          (hden_ne x hx))).differentiableWithinAt)
      (fun x hx ↦ by
        have h1 := ((hf x hx).differentiableAt (by norm_num)).hasDerivAt
        have h2 : HasDerivAt (fun y ↦ -a / (y + b)) (a / (x + b) ^ 2) x := by
          convert (((hasDerivAt_id x).add_const b).inv (hden_ne x hx)).const_mul (-a) using 1
          · ext y; simp [div_eq_mul_inv]
          · simp; ring
        exact (h1.sub h2).deriv.trans (sub_eq_zero.mpr (hf'_moeb x hx)))
    exact ⟨a, b, c, ha_ne, fun u₂ hu₂ ↦ by
      have hcu₂ := hc u₂ hu₂; dsimp only [Pi.sub_apply, Pi.div_apply, Pi.add_apply, id_eq] at hcu₂
      exact ⟨hden_ne u₂ hu₂, by linarith⟩⟩

end Papers.arxiv_2406_07425
