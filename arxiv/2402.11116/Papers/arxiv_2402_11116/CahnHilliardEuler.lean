module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Azeddine Zaidni, Philip J Morrison, Saad
   Benjelloun, "Thermodynamically consistent Cahn-Hilliard-Navier-Stokes equations using the
   metriplectic dynamics formalism", arXiv:2402.11116 (v1), https://arxiv.org/abs/2402.11116.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_11116.DiffuseInterfaceBracket
public import Papers.arxiv_2402_11116.GibbsNavierStokes

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Ideal Cahn–Hilliard–Euler Equations and `a = 1` Lie–Poisson Bracket

Section 3.2 (`\label{ssec:chnsPB}`, lines 1367–1407) of `arXiv:2402.11116v1` under standard Lean
axioms: tensor-product divergence and Hessian symmetry, expanded `a = 1` Lie–Poisson bracket
`\eqref{question}`, Hamiltonian vector field `cheHamiltonianField`, weak and compact smooth-domain
integration by parts, and the ideal `a = 1` CHE PDEs `\eqref{pvt1}`–`\eqref{pst1}`.

## Main declarations

- `Papers.arxiv_2402_11116.divTensor_outerProd_eq`,
  `Papers.arxiv_2402_11116.hessian_grad_inner_symm`,
  `Papers.arxiv_2402_11116.gradient_half_anisotropy_sq_comp_grad_eq`,
  `Papers.arxiv_2402_11116.capillary_div_grad_sub`
- `Papers.arxiv_2402_11116.chnsBracketDensity_one_eq_question`,
  `Papers.arxiv_2402_11116.chnsBracketFromDerivs_one_eq_question`,
  `Papers.arxiv_2402_11116.chnsPoissonBracket_one_chnsEntropy_right`
- `Papers.arxiv_2402_11116.cheHamiltonianField`, `Papers.arxiv_2402_11116.cheVelocityField`,
  `Papers.arxiv_2402_11116.cheTotalEntropyTimeDeriv`,
  `Papers.arxiv_2402_11116.l2Pairing_right_chnsChainRuleDeriv`,
  `Papers.arxiv_2402_11116.chnsBracketFromDerivs_eq_l2Pairing`,
  `Papers.arxiv_2402_11116.che_evolution_weak_eq`,
  `Papers.arxiv_2402_11116.che_evolution_weak_iff`,
  `Papers.arxiv_2402_11116.che_evolution_eq_of_isCompactSmoothDomain`
- `Papers.arxiv_2402_11116.che_momentum_decomp`,
  `Papers.arxiv_2402_11116.divTensor_smul_id_add_outerProd`,
  `Papers.arxiv_2402_11116.gradient_chnsLamF_half_anisotropy_sq_eq`,
  `Papers.arxiv_2402_11116.che_momentum_one_eq`,
  `Papers.arxiv_2402_11116.che_velocity_one_eq`, `Papers.arxiv_2402_11116.che_density_eq`,
  `Papers.arxiv_2402_11116.che_conc_eq`, `Papers.arxiv_2402_11116.che_totalEntropy_eq`,
  `Papers.arxiv_2402_11116.che_totalEntropy_one_eq`,
  `Papers.arxiv_2402_11116.chnsPoissonBracket_totalEntropy_observable_eq`
-/

public section

namespace Papers.arxiv_2402_11116

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped ContDiff Gradient RealInnerProductSpace BoundedContinuousFunction

noncomputable section

/-! ### 1. Tensor-Product Divergence and Hessian Symmetry Helpers -/

/-- Explicit tensor-product divergence identity `∇ · (u ⊗ v) = (∇ · u) v + (u · ∇) v`
(`main.tex:1385`). -/
theorem divTensor_outerProd_eq {u v : Space3 → Space3} {x : Space3}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    divTensor (fun y ↦ outerProd (u y) (v y)) x =
      TauCeti.PDE.divVec u x • v x + fderiv ℝ v x (u x) :=
  divTensor_outerProd hu hv

private lemma diffAt_div {f g : Space3 → ℝ} {x : Space3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hg0 : g x ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ f y / g y) x :=
  (hf.mul ((hasDerivAt_inv hg0).differentiableAt.comp x hg)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ div_eq_mul_inv _ _)

private noncomputable def dualInvChe : (Space3 →L[ℝ] ℝ) →L[ℝ] Space3 :=
  (InnerProductSpace.toDual ℝ Space3).symm.toContinuousLinearEquiv.toContinuousLinearMap

private lemma grad_eq_dualInvChe (c : Space3 → ℝ) (y : Space3) :
    ∇ c y = dualInvChe (fderiv ℝ c y) :=
  ext_inner_right ℝ fun _ ↦ by
    rw [inner_gradient_left]; exact (InnerProductSpace.toDual_symm_apply).symm

/-- Symmetry of the Hessian bilinear form of a `C²` scalar field. -/
theorem hessian_grad_inner_symm {c : Space3 → ℝ} {x : Space3} (hc : ContDiffAt ℝ 2 c x)
    (u w : Space3) : ⟪u, fderiv ℝ (∇ c) x w⟫ = ⟪w, fderiv ℝ (∇ c) x u⟫ := by
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ c) x :=
    (hc.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).differentiableAt one_ne_zero
  have hgrad_fd : fderiv ℝ (∇ c) x = dualInvChe.comp (fderiv ℝ (fderiv ℝ c) x) := by
    rw [show ∇ c = fun y ↦ dualInvChe (fderiv ℝ c y) from funext (grad_eq_dualInvChe c)]
    exact (dualInvChe.hasFDerivAt.comp x hfd_diff.hasFDerivAt).fderiv
  have heval (a b : Space3) : ⟪a, fderiv ℝ (∇ c) x b⟫ = fderiv ℝ (fderiv ℝ c) x b a := by
    rw [hgrad_fd, comp_apply, real_inner_comm]; exact InnerProductSpace.toDual_symm_apply
  rw [heval u w, heval w u, hc.isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2) w u]

/-- Gradient of `(1 / 2) Γ(∇c)²` expressed via the Hessian `D(∇c)` acting on `Γ(∇c) ∇Γ(∇c)`. -/
theorem gradient_half_anisotropy_sq_comp_grad_eq {Γ : Space3 → ℝ} (hΓ : IsAnisotropyFunction Γ)
    {c : Space3 → ℝ} {x : Space3} (hc : ContDiffAt ℝ 2 c x) :
    ∇ (fun y ↦ (1 / 2 : ℝ) * Γ (∇ c y) ^ 2) x =
      fderiv ℝ (∇ c) x (Γ (∇ c x) • ∇ Γ (∇ c x)) := by
  have hhalf_diff : DifferentiableAt ℝ (fun q ↦ (1 / 2 : ℝ) * Γ q ^ 2) (∇ c x) :=
    ((contDiff_const.mul ((isAnisotropyFunction_iff Γ).mp hΓ |>.2.1)).differentiable
      (by norm_num)) (∇ c x)
  have hgrad_diff : DifferentiableAt ℝ (∇ c) x := by
    rw [show ∇ c = fun y ↦ dualInvChe (fderiv ℝ c y) from funext (grad_eq_dualInvChe c)]
    exact dualInvChe.differentiableAt.comp x
      ((hc.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).differentiableAt one_ne_zero)
  apply ext_inner_right ℝ; intro w
  rw [inner_gradient_left]
  change fderiv ℝ ((fun q ↦ (1 / 2 : ℝ) * Γ q ^ 2) ∘ ∇ c) x w = _
  rw [(hhalf_diff.hasFDerivAt.comp x hgrad_diff.hasFDerivAt).fderiv, comp_apply,
    ← inner_gradient_left, hΓ.gradient_half_sq_eq, hessian_grad_inner_symm hc, real_inner_comm]

/-- Gradient of a scalar product `f * g` at a point of differentiability. -/
theorem gradient_mul_of_diff {f g : Space3 → ℝ} {x : Space3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ∇ (fun y ↦ f y * g y) x = g x • ∇ f x + f x • ∇ g x := by
  apply ext_inner_right ℝ; intro w; rw [inner_gradient_left]
  change fderiv ℝ (f * g) x w = _
  rw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_gradient_left,
    inner_gradient_left]; ring

/-- Gradient of a scalar difference `f - g` at a point of differentiability. -/
theorem gradient_sub_of_diff {f g : Space3 → ℝ} {x : Space3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ∇ (fun y ↦ f y - g y) x = ∇ f x - ∇ g x := by
  apply ext_inner_right ℝ; intro w; rw [inner_gradient_left]
  change fderiv ℝ (f - g) x w = _
  rw [(hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv, sub_apply, inner_sub_left,
    inner_gradient_left, inner_gradient_left]

/-- Exact cancellation `ρ ∇((c̃/ρ²) D) - c̃ ∇((1/ρ) D) = D ∇(c̃/ρ)`. -/
theorem capillary_div_grad_sub {ρ cTilde D : Space3 → ℝ} {x : Space3}
    (hρ : ρ x ≠ 0) (hρd : DifferentiableAt ℝ ρ x) (hcd : DifferentiableAt ℝ cTilde x)
    (hDd : DifferentiableAt ℝ D x) :
    ρ x • ∇ (fun y ↦ (cTilde y / ρ y ^ 2) * D y) x -
        cTilde x • ∇ (fun y ↦ (1 / ρ y) * D y) x = D x • ∇ (fun y ↦ cTilde y / ρ y) x := by
  have hc_d := diffAt_div hcd hρd hρ
  have hq_d : DifferentiableAt ℝ (fun y ↦ (1 / ρ y) * D y) x :=
    (diffAt_div (differentiableAt_const (1 : ℝ)) hρd hρ).mul hDd
  rw [show (fun y ↦ (cTilde y / ρ y ^ 2) * D y) = fun y ↦ (cTilde y / ρ y) * ((1 / ρ y) * D y)
      from funext fun y ↦ by ring, gradient_mul_of_diff hc_d hq_d, smul_add, smul_smul, smul_smul,
    mul_div_cancel₀ _ hρ, show ρ x * (1 / ρ x * D x) = D x by field_simp [hρ]]; abel

/-- Exact cancellation `ρ ∇(-(c̃/ρ²) D) + c̃ ∇((1/ρ) D) = -D ∇(c̃/ρ)`. -/
theorem capillary_div_grad_cancel {ρ cTilde D : Space3 → ℝ} {x : Space3}
    (hρ : ρ x ≠ 0) (hρd : DifferentiableAt ℝ ρ x) (hcd : DifferentiableAt ℝ cTilde x)
    (hDd : DifferentiableAt ℝ D x) :
    ρ x • ∇ (fun y ↦ -(cTilde y / ρ y ^ 2) * D y) x +
        cTilde x • ∇ (fun y ↦ (1 / ρ y) * D y) x = -(D x • ∇ (fun y ↦ cTilde y / ρ y) x) := by
  have hneg : ∇ (fun y ↦ -(cTilde y / ρ y ^ 2) * D y) x =
      -∇ (fun y ↦ (cTilde y / ρ y ^ 2) * D y) x := by
    rw [show (fun y ↦ -(cTilde y / ρ y ^ 2) * D y) = (-1 : ℝ) • fun y ↦ (cTilde y / ρ y ^ 2) * D y
        from funext fun y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring,
      gradient_const_smul, neg_one_smul]
  have h := capillary_div_grad_sub hρ hρd hcd hDd
  rw [hneg, smul_neg, show -(ρ x • ∇ (fun y ↦ cTilde y / ρ y ^ 2 * D y) x) +
      cTilde x • ∇ (fun y ↦ 1 / ρ y * D y) x =
      -(ρ x • ∇ (fun y ↦ cTilde y / ρ y ^ 2 * D y) x -
        cTilde x • ∇ (fun y ↦ 1 / ρ y * D y) x) by abel, h]

/-! ### 2. Expanded `a = 1` Lie–Poisson Bracket (`\eqref{question}`) -/

private lemma capillary_one_term_eq {lam_s : ℝ} {Γ : Space3 → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω)
    {ψHat : PhaseSpace} (hψ : SmoothPhaseFieldOn 3 Ω ψHat) (hρ : ∀ y ∈ Ω, 0 < ψHat.2.1 y)
    (hΓ : IsAnisotropyFunction Γ) (hΓ3 : ContDiff ℝ 3 (fun q ↦ Γ q ^ 2))
    {g₁ g₂ g₄ : Space3 → ℝ} {x : Space3} (hg₁ : DifferentiableAt ℝ g₁ x)
    (hg₂ : DifferentiableAt ℝ g₂ x) (hg₄ : ContDiffOn ℝ 2 g₄ Ω) (hx : x ∈ Ω) :
    ψHat.2.1 x • ∇ (fun y ↦ g₁ y - (1 / 2 : ℝ) * ψHat.2.1 y ^ ((1 : ℝ) - 1) * lam_s *
          Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y) ^ 2 * g₄ y -
          (ψHat.2.2.1 y / ψHat.2.1 y ^ 2) *
            TauCeti.PDE.divVec (chnsCapFlux 1 lam_s Γ ψHat g₄) y) x +
        (ψHat.2.2.2 x + (ψHat.2.1 x ^ (1 : ℝ) / 2) * lam_s *
          Γ (∇ (fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y) x) ^ 2) • ∇ g₄ x +
        ψHat.2.2.1 x • ∇ (fun y ↦ g₂ y + (1 / ψHat.2.1 y) *
          TauCeti.PDE.divVec (chnsCapFlux 1 lam_s Γ ψHat g₄) y) x =
      ψHat.2.1 x • ∇ g₁ x + ψHat.2.2.2 x • ∇ g₄ x + ψHat.2.2.1 x • ∇ g₂ x -
        lam_s • divTensor (fun y ↦ outerProd ((ψHat.2.1 y * g₄ y *
          Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y)) •
          ∇ Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y))
          (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y)) x := by
  rcases (smoothPhaseFieldOn_iff 3 Ω ψHat).mp hψ with ⟨_, hρ_cd, hc_cd, _⟩
  have hρne : ∀ y ∈ Ω, ψHat.2.1 y ≠ 0 := fun y hy ↦ (hρ y hy).ne'
  have hU := hΩ.mem_nhds hx
  let c : Space3 → ℝ := fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y
  let D : Space3 → ℝ := TauCeti.PDE.divVec (chnsCapFlux 1 lam_s Γ ψHat g₄)
  let uG : Space3 → Space3 := fun y ↦ (ψHat.2.1 y * g₄ y * Γ (∇ c y)) • ∇ Γ (∇ c y)
  have hc_cd3 : ContDiffOn ℝ 3 c Ω := hc_cd.div hρ_cd hρne
  have hgradc_d := ((contDiffOn_gradient (k := 2) hΩ hc_cd3).contDiffAt hU).differentiableAt
    (by norm_num)
  have huG_eq : uG = chnsCapFlux 1 1 Γ ψHat g₄ := funext fun y ↦ by
    simp only [uG, chnsCapFlux_apply, Real.rpow_one, mul_one]; exact congr_arg (· • _) (by ring)
  have huG_d : DifferentiableAt ℝ uG x := huG_eq ▸
    ((chnsCapFlux_contDiffOn (k := 2) (by norm_num) hΩ hρ_cd hc_cd hρ hΓ hΓ3 hg₄).contDiffAt
      hU).differentiableAt (by norm_num)
  have hD_d : DifferentiableAt ℝ D x :=
    ((contDiffOn_divVec (k := 1) hΩ (chnsCapFlux_contDiffOn (k := 2) (by norm_num) hΩ hρ_cd hc_cd
      hρ hΓ hΓ3 hg₄)).contDiffAt hU).differentiableAt one_ne_zero
  have hD_eq : D x = lam_s * TauCeti.PDE.divVec uG x := by
    rw [show D = TauCeti.PDE.divVec (fun y ↦ lam_s • uG y) from congr_arg _ (funext fun y ↦ by
        simp only [chnsCapFlux_apply, uG, Real.rpow_one, smul_smul]; exact congr_arg (· • _)
          (by ring)), divVec_const_smul_apply lam_s huG_d]
  have hρ_d := (hρ_cd.contDiffAt hU).differentiableAt (by norm_num)
  have hcT_d := (hc_cd.contDiffAt hU).differentiableAt (by norm_num)
  have hg4_d := (hg₄.contDiffAt hU).differentiableAt (by norm_num)
  have hhalf_d : DifferentiableAt ℝ (fun y ↦ (1 / 2 : ℝ) * Γ (∇ c y) ^ 2) x :=
    (((contDiff_const.mul ((isAnisotropyFunction_iff Γ).mp hΓ |>.2.1)).differentiable
      (by norm_num)) (∇ c x)).comp x hgradc_d
  have ht1_eq : (fun y ↦ (1 / 2 : ℝ) * ψHat.2.1 y ^ ((1 : ℝ) - 1) * lam_s * Γ (∇ c y) ^ 2 * g₄ y)
      = lam_s • fun y ↦ ((1 / 2 : ℝ) * Γ (∇ c y) ^ 2) * g₄ y := funext fun y ↦ by
    simp only [sub_self, Real.rpow_zero, mul_one, Pi.smul_apply, smul_eq_mul]; ring
  have ht1_d : DifferentiableAt ℝ (fun y ↦ (1 / 2 : ℝ) * ψHat.2.1 y ^ ((1 : ℝ) - 1) * lam_s *
      Γ (∇ c y) ^ 2 * g₄ y) x := ht1_eq ▸ (hhalf_d.mul hg4_d).const_smul lam_s
  have ht0_d : DifferentiableAt ℝ (fun y ↦ g₁ y - (1 / 2 : ℝ) * ψHat.2.1 y ^ ((1 : ℝ) - 1) *
      lam_s * Γ (∇ c y) ^ 2 * g₄ y) x := hg₁.sub ht1_d
  have ht2_d : DifferentiableAt ℝ (fun y ↦ (ψHat.2.2.1 y / ψHat.2.1 y ^ 2) * D y) x :=
    (diffAt_div hcT_d (hρ_d.pow 2) (pow_ne_zero 2 (hρne x hx))).mul hD_d
  have ht3_d : DifferentiableAt ℝ (fun y ↦ (1 / ψHat.2.1 y) * D y) x :=
    (diffAt_div (differentiableAt_const (1 : ℝ)) hρ_d (hρne x hx)).mul hD_d
  have hcan := capillary_div_grad_sub (hρne x hx) hρ_d hcT_d hD_d
  change ψHat.2.1 x • ∇ (fun y ↦ g₁ y - (1 / 2 : ℝ) * ψHat.2.1 y ^ ((1 : ℝ) - 1) * lam_s *
          Γ (∇ c y) ^ 2 * g₄ y - (ψHat.2.2.1 y / ψHat.2.1 y ^ 2) * D y) x +
        (ψHat.2.2.2 x + (ψHat.2.1 x ^ (1 : ℝ) / 2) * lam_s * Γ (∇ c x) ^ 2) • ∇ g₄ x +
        ψHat.2.2.1 x • ∇ (fun y ↦ g₂ y + (1 / ψHat.2.1 y) * D y) x =
      ψHat.2.1 x • ∇ g₁ x + ψHat.2.2.2 x • ∇ g₄ x + ψHat.2.2.1 x • ∇ g₂ x -
        lam_s • divTensor (fun y ↦ outerProd (uG y) (∇ c y)) x
  rw [gradient_sub_of_diff ht0_d ht2_d, gradient_sub_of_diff hg₁ ht1_d,
    show (fun y ↦ g₂ y + (1 / ψHat.2.1 y) * D y) = g₂ + fun y ↦ (1 / ψHat.2.1 y) * D y from rfl,
    gradient_add_of_diff hg₂ ht3_d, ht1_eq, gradient_const_smul,
    gradient_mul_of_diff hhalf_d hg4_d,
    gradient_half_anisotropy_sq_comp_grad_eq hΓ ((hc_cd3.of_le (by norm_num)).contDiffAt hU),
    divTensor_outerProd huG_d hgradc_d,
    show fderiv ℝ (∇ c) x (uG x) =
      (ψHat.2.1 x * g₄ x) • fderiv ℝ (∇ c) x (Γ (∇ c x) • ∇ Γ (∇ c x)) from by
      rw [show uG x = (ψHat.2.1 x * g₄ x) • (Γ (∇ c x) • ∇ Γ (∇ c x)) by simp [uG, smul_smul],
        ContinuousLinearMap.map_smul], Real.rpow_one]
  have hrear : ψHat.2.1 x • (∇ g₁ x - lam_s • (g₄ x • fderiv ℝ (∇ c) x (Γ (∇ c x) • ∇ Γ (∇ c x)) +
          ((1 / 2 : ℝ) * Γ (∇ c x) ^ 2) • ∇ g₄ x) -
          ∇ (fun y ↦ (ψHat.2.2.1 y / ψHat.2.1 y ^ 2) * D y) x) +
        (ψHat.2.2.2 x + ψHat.2.1 x / 2 * lam_s * Γ (∇ c x) ^ 2) • ∇ g₄ x +
        ψHat.2.2.1 x • (∇ g₂ x + ∇ (fun y ↦ (1 / ψHat.2.1 y) * D y) x) =
      ψHat.2.1 x • ∇ g₁ x + ψHat.2.2.2 x • ∇ g₄ x + ψHat.2.2.1 x • ∇ g₂ x -
        (ψHat.2.1 x • ∇ (fun y ↦ (ψHat.2.2.1 y / ψHat.2.1 y ^ 2) * D y) x -
          ψHat.2.2.1 x • ∇ (fun y ↦ (1 / ψHat.2.1 y) * D y) x) -
        lam_s • ((ψHat.2.1 x * g₄ x) • fderiv ℝ (∇ c) x (Γ (∇ c x) • ∇ Γ (∇ c x))) := by
    simp only [smul_sub, smul_add, add_smul, smul_smul]
    rw [show ψHat.2.1 x * (lam_s * ((1 / 2 : ℝ) * Γ (∇ c x) ^ 2)) =
          ψHat.2.1 x / 2 * lam_s * Γ (∇ c x) ^ 2 by ring,
      show ψHat.2.1 x * (lam_s * g₄ x) = lam_s * (ψHat.2.1 x * g₄ x) by ring]; abel
  rw [hrear, hcan, hD_eq, smul_add, smul_smul, smul_smul]; abel

/-- Expanded `a = 1` Lie–Poisson bracket integrand density matching `\eqref{question}`
(`main.tex:1369`–`1381`). -/
theorem chnsBracketDensity_one_eq_question {lam_s : ℝ} {Γ : Space3 → ℝ} {Ω : Set Space3}
    (hΩ : IsOpen Ω) {ψHat ξF ξG : PhaseSpace} (hψ : SmoothPhaseFieldOn 3 Ω ψHat)
    (hρ : ∀ y ∈ Ω, 0 < ψHat.2.1 y) (hΓ : IsAnisotropyFunction Γ)
    (hΓ3 : ContDiff ℝ 3 (fun q ↦ Γ q ^ 2)) (hξF : SmoothPhaseFieldOn 1 Ω ξF)
    (hξG : SmoothPhaseFieldOn 1 Ω ξG) (hF4 : ContDiffOn ℝ 2 ξF.2.2.2 Ω)
    (hG4 : ContDiffOn ℝ 2 ξG.2.2.2 Ω) {x : Space3} (hx : x ∈ Ω) :
    chnsBracketDensity 1 lam_s Γ ψHat ξF ξG x =
      -(⟪ψHat.1 x, fderiv ℝ ξG.1 x (ξF.1 x) - fderiv ℝ ξF.1 x (ξG.1 x)⟫ +
        ψHat.2.1 x * (⟪ξF.1 x, ∇ ξG.2.1 x⟫ - ⟪ξG.1 x, ∇ ξF.2.1 x⟫) -
        lam_s * (⟪ξF.1 x, divTensor (fun y ↦ outerProd ((ψHat.2.1 y * ξG.2.2.2 y *
            Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y)) •
            ∇ Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y))
            (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y)) x⟫ -
          ⟪ξG.1 x, divTensor (fun y ↦ outerProd ((ψHat.2.1 y * ξF.2.2.2 y *
            Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y)) •
            ∇ Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y))
            (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y)) x⟫) +
        ψHat.2.2.2 x * (⟪ξF.1 x, ∇ ξG.2.2.2 x⟫ - ⟪ξG.1 x, ∇ ξF.2.2.2 x⟫) +
        ψHat.2.2.1 x * (⟪ξF.1 x, ∇ ξG.2.2.1 x⟫ - ⟪ξG.1 x, ∇ ξF.2.2.1 x⟫)) := by
  rcases smoothPhaseFieldOn_one_differentiableAt hΩ hξF hx with ⟨_, hF2, hF3, _⟩
  rcases smoothPhaseFieldOn_one_differentiableAt hΩ hξG hx with ⟨_, hG2, hG3, _⟩
  have hG := congr_arg (fun v : Space3 ↦ ⟪ξF.1 x, v⟫)
    (capillary_one_term_eq (lam_s := lam_s) hΩ hψ hρ hΓ hΓ3 hG2 hG3 hG4 hx)
  have hF := congr_arg (fun v : Space3 ↦ ⟪ξG.1 x, v⟫)
    (capillary_one_term_eq (lam_s := lam_s) hΩ hψ hρ hΓ hΓ3 hF2 hF3 hF4 hx)
  simp only [inner_add_right, inner_sub_right, real_inner_smul_right] at hG hF
  rw [chnsBracketDensity_eq_expanded]; simp only [← chnsCapFlux_def]; linarith

/-- Expanded `a = 1` Lie–Poisson bracket integral matching `\eqref{question}`
(`main.tex:1369`–`1381`). -/
theorem chnsBracketFromDerivs_one_eq_question {lam_s : ℝ} {Γ : Space3 → ℝ} {Ω : Set Space3}
    (hΩ : IsOpen Ω) {ψHat ξF ξG : PhaseSpace} (hψ : SmoothPhaseFieldOn 3 Ω ψHat)
    (hρ : ∀ y ∈ Ω, 0 < ψHat.2.1 y) (hΓ : IsAnisotropyFunction Γ)
    (hΓ3 : ContDiff ℝ 3 (fun q ↦ Γ q ^ 2)) (hξF : SmoothPhaseFieldOn 1 Ω ξF)
    (hξG : SmoothPhaseFieldOn 1 Ω ξG) (hF4 : ContDiffOn ℝ 2 ξF.2.2.2 Ω)
    (hG4 : ContDiffOn ℝ 2 ξG.2.2.2 Ω) :
    chnsBracketFromDerivs 1 lam_s Γ Ω ψHat ξF ξG =
      -∫ x in Ω, (⟪ψHat.1 x, fderiv ℝ ξG.1 x (ξF.1 x) - fderiv ℝ ξF.1 x (ξG.1 x)⟫ +
        ψHat.2.1 x * (⟪ξF.1 x, ∇ ξG.2.1 x⟫ - ⟪ξG.1 x, ∇ ξF.2.1 x⟫) -
        lam_s * (⟪ξF.1 x, divTensor (fun y ↦ outerProd ((ψHat.2.1 y * ξG.2.2.2 y *
            Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y)) •
            ∇ Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y))
            (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y)) x⟫ -
          ⟪ξG.1 x, divTensor (fun y ↦ outerProd ((ψHat.2.1 y * ξF.2.2.2 y *
            Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y)) •
            ∇ Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y))
            (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y)) x⟫) +
        ψHat.2.2.2 x * (⟪ξF.1 x, ∇ ξG.2.2.2 x⟫ - ⟪ξG.1 x, ∇ ξF.2.2.2 x⟫) +
        ψHat.2.2.1 x * (⟪ξF.1 x, ∇ ξG.2.2.1 x⟫ - ⟪ξG.1 x, ∇ ξF.2.2.1 x⟫)) := by
  rw [chnsBracketFromDerivs_def, ← integral_neg]
  exact setIntegral_congr_fun hΩ.measurableSet fun x hx ↦
    chnsBracketDensity_one_eq_question hΩ hψ hρ hΓ hΓ3 hξF hξG hF4 hG4 hx

/-- Entropy Casimir invariance `{F̂, S^1}^1(ψ̂) = 0` for the `a = 1` bracket (`main.tex:1449`). -/
theorem chnsPoissonBracket_one_chnsEntropy_right {lam_s : ℝ} {Γ : Space3 → ℝ} {Ω : Set Space3}
    (hΩ : IsOpen Ω) {ψHat : PhaseSpace} (hψ : SmoothPhaseFieldOn 2 Ω ψHat)
    (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x) (hΓ : IsAnisotropyFunction Γ)
    (hσ_int : IntegrableOn ψHat.2.2.2 Ω volume)
    (hcap_int : IntegrableOn (chnsCapillaryDensity 1 lam_s Γ ψHat) Ω volume)
    {FHat : PhaseSpace → ℝ} {ξHatF : PhaseSpace} (hF : HasVariationalDerivOn Ω FHat ψHat ξHatF) :
    chnsPoissonBracket 1 lam_s Γ Ω FHat (chnsEntropy 1 lam_s Γ Ω) ψHat = 0 :=
  chnsPoissonBracket_chnsEntropy_right hΩ hψ hρ hΓ hσ_int hcap_int hF

/-! ### 3. Ideal CHE Hamiltonian Vector Field, Regularity, and Integration by Parts -/

/-- Ideal Cahn–Hilliard–Euler Hamiltonian vector field `∂_t ψ̂ = J^a(ψ̂) (δH^a / δψ̂)`. -/
def cheHamiltonianField (a lam_u lam_s : ℝ) (Γ : Space3 → ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (ψHat : PhaseSpace) : PhaseSpace :=
  chnsCoordPushforwardVariation a (-lam_s) Γ ψHat
    (geHamiltonianField (chnsCoordEquiv a lam_s Γ ψHat)
      (chnsChainRuleDeriv a lam_s Γ ψHat (chnsHamiltonianDeriv a lam_u Γ u ψHat)))

theorem cheHamiltonianField_def (a lam_u lam_s : ℝ) (Γ : Space3 → ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (ψHat : PhaseSpace) :
    cheHamiltonianField a lam_u lam_s Γ u ψHat =
      chnsCoordPushforwardVariation a (-lam_s) Γ ψHat
        (geHamiltonianField (chnsCoordEquiv a lam_s Γ ψHat)
          (chnsChainRuleDeriv a lam_s Γ ψHat (chnsHamiltonianDeriv a lam_u Γ u ψHat))) := by rfl

@[simp, grind =]
theorem cheHamiltonianField_fst (a lam_u lam_s : ℝ) (Γ : Space3 → ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (ψHat : PhaseSpace) (x : Space3) :
    (cheHamiltonianField a lam_u lam_s Γ u ψHat).1 x =
      (geHamiltonianField (chnsCoordEquiv a lam_s Γ ψHat)
        (chnsChainRuleDeriv a lam_s Γ ψHat (chnsHamiltonianDeriv a lam_u Γ u ψHat))).1 x := by
  rw [cheHamiltonianField_def, chnsCoordPushforwardVariation_apply]

@[simp, grind =]
theorem cheHamiltonianField_snd_fst (a lam_u lam_s : ℝ) (Γ : Space3 → ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (ψHat : PhaseSpace) (x : Space3) :
    (cheHamiltonianField a lam_u lam_s Γ u ψHat).2.1 x =
      (geHamiltonianField (chnsCoordEquiv a lam_s Γ ψHat)
        (chnsChainRuleDeriv a lam_s Γ ψHat (chnsHamiltonianDeriv a lam_u Γ u ψHat))).2.1 x := by
  rw [cheHamiltonianField_def, chnsCoordPushforwardVariation_apply]

@[simp, grind =]
theorem cheHamiltonianField_snd_snd_fst (a lam_u lam_s : ℝ) (Γ : Space3 → ℝ)
    (u : ℝ → ℝ → ℝ → ℝ) (ψHat : PhaseSpace) (x : Space3) :
    (cheHamiltonianField a lam_u lam_s Γ u ψHat).2.2.1 x =
      (geHamiltonianField (chnsCoordEquiv a lam_s Γ ψHat)
        (chnsChainRuleDeriv a lam_s Γ ψHat (chnsHamiltonianDeriv a lam_u Γ u ψHat))).2.2.1 x := by
  rw [cheHamiltonianField_def, chnsCoordPushforwardVariation_apply]

@[simp, grind =]
theorem cheHamiltonianField_snd_snd_snd (a lam_u lam_s : ℝ) (Γ : Space3 → ℝ)
    (u : ℝ → ℝ → ℝ → ℝ) (ψHat : PhaseSpace) (x : Space3) :
    (cheHamiltonianField a lam_u lam_s Γ u ψHat).2.2.2 x =
      (chnsCoordPushforwardVariation a (-lam_s) Γ ψHat
        (geHamiltonianField (chnsCoordEquiv a lam_s Γ ψHat)
          (chnsChainRuleDeriv a lam_s Γ ψHat (chnsHamiltonianDeriv a lam_u Γ u ψHat)))).2.2.2 x :=
  by rfl

/-- Velocity time-derivative field `∂_t v = ρ⁻¹ (∂_t m - (∂_t ρ) v)` for ideal CHE. -/
def cheVelocityField (a lam_u lam_s : ℝ) (Γ : Space3 → ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (ψHat : PhaseSpace) (x : Space3) : Space3 :=
  (1 / ψHat.2.1 x) • ((cheHamiltonianField a lam_u lam_s Γ u ψHat).1 x -
    (cheHamiltonianField a lam_u lam_s Γ u ψHat).2.1 x • ((1 / ψHat.2.1 x) • ψHat.1 x))

theorem cheVelocityField_def (a lam_u lam_s : ℝ) (Γ : Space3 → ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (ψHat : PhaseSpace) (x : Space3) :
    cheVelocityField a lam_u lam_s Γ u ψHat x =
      (1 / ψHat.2.1 x) • ((cheHamiltonianField a lam_u lam_s Γ u ψHat).1 x -
        (cheHamiltonianField a lam_u lam_s Γ u ψHat).2.1 x • ((1 / ψHat.2.1 x) • ψHat.1 x)) :=
  by rfl

@[simp, grind =]
theorem cheVelocityField_apply (a lam_u lam_s : ℝ) (Γ : Space3 → ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (ψHat : PhaseSpace) (x : Space3) :
    cheVelocityField a lam_u lam_s Γ u ψHat x =
      (1 / ψHat.2.1 x) • ((cheHamiltonianField a lam_u lam_s Γ u ψHat).1 x -
        (cheHamiltonianField a lam_u lam_s Γ u ψHat).2.1 x • ((1 / ψHat.2.1 x) • ψHat.1 x)) :=
  by rfl

/-- Time derivative of total entropy density `∂_t σ^a_Total` (`\eqref{pst1}`, `\eqref{pst0}`). -/
def cheTotalEntropyTimeDeriv (a lam_s : ℝ) (Γ : Space3 → ℝ) (ψHat ψHat_dot : PhaseSpace)
    (x : Space3) : ℝ :=
  (chnsCoordPushforwardVariation a lam_s Γ ψHat ψHat_dot).2.2.2 x

theorem cheTotalEntropyTimeDeriv_def (a lam_s : ℝ) (Γ : Space3 → ℝ) (ψHat ψHat_dot : PhaseSpace)
    (x : Space3) :
    cheTotalEntropyTimeDeriv a lam_s Γ ψHat ψHat_dot x =
      (chnsCoordPushforwardVariation a lam_s Γ ψHat ψHat_dot).2.2.2 x := by rfl

@[simp, grind =]
theorem cheTotalEntropyTimeDeriv_apply (a lam_s : ℝ) (Γ : Space3 → ℝ) (ψHat ψHat_dot : PhaseSpace)
    (x : Space3) :
    cheTotalEntropyTimeDeriv a lam_s Γ ψHat ψHat_dot x =
      (chnsCoordPushforwardVariation a lam_s Γ ψHat ψHat_dot).2.2.2 x := by rfl

/-- Inverse identity for `chnsCoordPushforwardVariation` under `λ_s ↦ -λ_s`. -/
theorem chnsCoordPushforwardVariation_neg_inv (a lam_s : ℝ) (Γ : Space3 → ℝ)
    (ψHat X : PhaseSpace) :
    chnsCoordPushforwardVariation a lam_s Γ ψHat
      (chnsCoordPushforwardVariation a (-lam_s) Γ ψHat X) = X := by
  rw [chnsCoordPushforwardVariation_apply, chnsCoordPushforwardVariation_apply]
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun _ ↦ by dsimp only; ring)))

/-- `C²` regularity of `chnsCoordEquiv a λ_s Γ ψHat` on open `Ω` from `C³` `ψHat` and `C³` `Γ²`. -/
theorem smoothPhaseFieldOn_chnsCoordEquiv {a lam_s : ℝ} {Γ : Space3 → ℝ} {Ω : Set Space3}
    (hΩ : IsOpen Ω) {ψHat : PhaseSpace} (hψ : SmoothPhaseFieldOn 3 Ω ψHat)
    (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x) (hΓ3 : ContDiff ℝ 3 (fun q ↦ Γ q ^ 2)) :
    SmoothPhaseFieldOn 2 Ω (chnsCoordEquiv a lam_s Γ ψHat) := by
  rcases (smoothPhaseFieldOn_iff 3 Ω ψHat).mp hψ with ⟨hm, hρc, hcc, hσc⟩
  have hρne : ∀ x ∈ Ω, ψHat.2.1 x ≠ 0 := fun x hx ↦ (hρ x hx).ne'
  rw [chnsCoordEquiv_apply, smoothPhaseFieldOn_iff]
  exact ⟨hm.of_le (by norm_num), hρc.of_le (by norm_num), hcc.of_le (by norm_num),
    (hσc.of_le (by norm_num)).add (((((hρc.of_le (by norm_num)).rpow_const_of_ne hρne).div_const
      2).mul contDiffOn_const).mul ((hΓ3.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).contDiffOn.comp
        (contDiffOn_gradient (k := 2) hΩ (hcc.div hρc hρne)) fun _ _ ↦ Set.mem_univ _))⟩

/-- Exact formula for `chnsChainRuleDeriv a λ_s Γ ψHat (chnsHamiltonianDeriv a λ_u Γ u ψHat)`. -/
theorem chnsChainRuleDeriv_chnsHamiltonianDeriv_eq {a lam_u lam_s : ℝ} {Γ : Space3 → ℝ}
    {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω) {ψHat : PhaseSpace}
    (hψ : SmoothPhaseFieldOn 2 Ω ψHat) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hu : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ) {x : Space3} (hx : x ∈ Ω) :
    let v : Space3 → Space3 := fun y ↦ (1 / ψHat.2.1 y) • ψHat.1 y
    let T : Space3 → ℝ := fun y ↦
      tempFromU u (ψHat.2.1 y) (ψHat.2.2.2 y / ψHat.2.1 y) (ψHat.2.2.1 y / ψHat.2.1 y)
    let ξG := chnsChainRuleDeriv a lam_s Γ ψHat (chnsHamiltonianDeriv a lam_u Γ u ψHat)
    ξG.1 x = v x ∧ ξG.2.2.2 x = T x ∧
      ξG.2.2.1 x = chnsChemPot a Γ (chnsLamF lam_u lam_s) T u ψHat x ∧
      ξG.2.1 x = modifiedGibbs u (v x) (ψHat.2.1 x) (ψHat.2.2.2 x / ψHat.2.1 x)
            (ψHat.2.2.1 x / ψHat.2.1 x) +
          (a / 2) * ψHat.2.1 x ^ (a - 1) * chnsLamF lam_u lam_s (T x) *
            Γ (∇ (fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y) x) ^ 2 +
          (ψHat.2.2.1 x / ψHat.2.1 x ^ 2) *
            TauCeti.PDE.divVec (chnsCapFlux a 1 Γ ψHat (fun y ↦ chnsLamF lam_u lam_s (T y))) x := by
  rcases (smoothPhaseFieldOn_iff 2 Ω ψHat).mp hψ with ⟨_, hρ_cd, hc_cd, _⟩
  have hΓ2 := (isAnisotropyFunction_iff Γ).mp hΓ |>.2.1
  have hT_cd := ((smoothPhaseFieldOn_iff 1 Ω _).mp (smoothPhaseFieldOn_geHamiltonianDeriv
    (smoothPhaseFieldOn_of_le (by norm_num) hψ) hρ hu)).2.2.2
  have hFu_d : DifferentiableAt ℝ (chnsCapFlux a lam_u Γ ψHat 1) x :=
    ((chnsCapFlux_contDiffOn (k := 1) (by norm_num) hΩ hρ_cd hc_cd hρ hΓ hΓ2
      (contDiffOn_const (c := (1 : ℝ)))).contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
  have hFs_d : DifferentiableAt ℝ
      (chnsCapFlux a lam_s Γ ψHat (geHamiltonianDeriv u ψHat).2.2.2) x :=
    ((chnsCapFlux_contDiffOn (k := 1) (by norm_num) hΩ hρ_cd hc_cd hρ hΓ hΓ2 hT_cd).contDiffAt
      (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
  have hdiv_sub : TauCeti.PDE.divVec (chnsCapFlux a 1 Γ ψHat
        (fun y ↦ chnsLamF lam_u lam_s ((geHamiltonianDeriv u ψHat).2.2.2 y))) x =
      TauCeti.PDE.divVec (chnsCapFlux a lam_u Γ ψHat 1) x -
        TauCeti.PDE.divVec (chnsCapFlux a lam_s Γ ψHat (geHamiltonianDeriv u ψHat).2.2.2) x := by
    have hF_sub : chnsCapFlux a 1 Γ ψHat
        (fun y ↦ chnsLamF lam_u lam_s ((geHamiltonianDeriv u ψHat).2.2.2 y)) =
        fun y ↦ chnsCapFlux a lam_u Γ ψHat 1 y +
          (-chnsCapFlux a lam_s Γ ψHat (geHamiltonianDeriv u ψHat).2.2.2 y) :=
      funext fun y ↦ by
        simp only [chnsCapFlux_apply, chnsLamF_apply, Pi.one_apply, ← neg_smul, ← add_smul]
        exact congr_arg (· • _) (by ring)
    have hFs_neg : DifferentiableAt ℝ
        (fun z ↦ -chnsCapFlux a lam_s Γ ψHat (geHamiltonianDeriv u ψHat).2.2.2 z) x := hFs_d.neg
    rw [hF_sub, TauCeti.PDE.divVec_add hFu_d hFs_neg, divVec_neg_fun]; ring
  have hcap_u : (fun y ↦ (ψHat.2.1 y ^ a * lam_u * Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y)) •
      ∇ Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y)) = chnsCapFlux a lam_u Γ ψHat 1 :=
    funext fun y ↦ by simp [chnsCapFlux_apply]
  have hcap_f : (fun y ↦ (ψHat.2.1 y ^ a * chnsLamF lam_u lam_s
        (tempFromU u (ψHat.2.1 y) (ψHat.2.2.2 y / ψHat.2.1 y) (ψHat.2.2.1 y / ψHat.2.1 y)) *
        Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y)) •
        ∇ Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y)) = chnsCapFlux a 1 Γ ψHat
      (fun y ↦ chnsLamF lam_u lam_s ((geHamiltonianDeriv u ψHat).2.2.2 y)) := funext fun y ↦ by
    simp only [chnsCapFlux_apply, geHamiltonianDeriv_snd_snd_snd, mul_one]
    exact congr_arg (· • _) (by ring)
  refine ⟨by rw [chnsChainRuleDeriv_apply, chnsHamiltonianDeriv_fst],
    by rw [chnsChainRuleDeriv_apply, chnsHamiltonianDeriv_snd_snd_snd], ?_, ?_⟩
  · rw [chnsChainRuleDeriv_eq_flux, chnsHamiltonianDeriv_eq_add, chnsChemPot_apply]
    simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, geHamiltonianDeriv_snd_snd_fst,
      chnsCapillaryDeriv_apply, add_zero]
    rw [hcap_u, hcap_f, hdiv_sub]; ring
  · rw [chnsChainRuleDeriv_eq_flux, chnsHamiltonianDeriv_eq_add]
    simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, geHamiltonianDeriv_snd_fst,
      chnsCapillaryDeriv_apply, Pi.zero_apply, add_zero]
    rw [hcap_u, show (chnsCapFlux a 1 Γ ψHat fun y ↦ chnsLamF lam_u lam_s
        (tempFromU u (ψHat.2.1 y) (ψHat.2.2.2 y / ψHat.2.1 y) (ψHat.2.2.1 y / ψHat.2.1 y))) =
        chnsCapFlux a 1 Γ ψHat (fun y ↦ chnsLamF lam_u lam_s
          ((geHamiltonianDeriv u ψHat).2.2.2 y)) from congr_arg _ (funext fun y ↦ by
        rw [geHamiltonianDeriv_snd_snd_snd]), hdiv_sub]
    simp only [geHamiltonianDeriv_snd_snd_snd, chnsLamF_apply]; ring

/-- `C¹` regularity of `chnsChainRuleDeriv a λ_s Γ ψHat (chnsHamiltonianDeriv a λ_u Γ u ψHat)`. -/
theorem smoothPhaseFieldOn_chnsChainRuleDeriv_chnsHamiltonianDeriv {a lam_u lam_s : ℝ}
    {Γ : Space3 → ℝ} {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω) {ψHat : PhaseSpace}
    (hψ : SmoothPhaseFieldOn 3 Ω ψHat) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hu : ContDiffOn ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ) (hΓ3 : ContDiff ℝ 3 (fun q ↦ Γ q ^ 2)) :
    SmoothPhaseFieldOn 1 Ω
      (chnsChainRuleDeriv a lam_s Γ ψHat (chnsHamiltonianDeriv a lam_u Γ u ψHat)) := by
  rcases (smoothPhaseFieldOn_iff 3 Ω ψHat).mp hψ with ⟨_, hρ_cd, hc_cd, _⟩
  have hψ2 := smoothPhaseFieldOn_of_le (by norm_num : (2 : ℕ∞ω) ≤ 3) hψ
  have hρne : ∀ x ∈ Ω, ψHat.2.1 x ≠ 0 := fun x hx ↦ (hρ x hx).ne'
  have hT2 := (contDiffOn_geHamiltonianDeriv_and_press hψ2 hρ hu).2.2.1
  rcases (smoothPhaseFieldOn_iff 1 Ω _).mp (smoothPhaseFieldOn_geHamiltonianDeriv
    (smoothPhaseFieldOn_of_le (by norm_num : (1 : ℕ∞ω) ≤ 3) hψ) hρ (hu.of_le (by norm_num))) with
    ⟨hge1, hge2, hge3, hge4⟩
  have hlam : ContDiffOn ℝ 2 (fun y ↦ chnsLamF lam_u lam_s ((geHamiltonianDeriv u ψHat).2.2.2 y))
      Ω := ((contDiffOn_const (c := lam_u)).sub (hT2.mul (contDiffOn_const (c := lam_s)))).congr
    fun _ _ ↦ by simp [chnsLamF_apply]
  have hdiv := contDiffOn_divVec (k := 1) hΩ (chnsCapFlux_contDiffOn (a := a) (lam_s := 1) (k := 2)
    (by norm_num) hΩ hρ_cd hc_cd hρ hΓ hΓ3 hlam)
  have hΓ_sq1 := (hΓ3.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)).contDiffOn.comp (contDiffOn_gradient
    (k := 1) hΩ ((hc_cd.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).div
      (hρ_cd.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)) hρne)) fun _ _ ↦ Set.mem_univ _
  have hρ1 := hρ_cd.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)
  have hc1 := hc_cd.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)
  have heq (x : Space3) (hx : x ∈ Ω) := chnsChainRuleDeriv_chnsHamiltonianDeriv_eq (a := a)
    (lam_u := lam_u) (lam_s := lam_s) hΩ hψ2 hρ (hu.of_le (by norm_num)) hΓ hx
  rw [smoothPhaseFieldOn_iff]
  refine ⟨hge1.congr fun x hx ↦ by rw [(heq x hx).1, geHamiltonianDeriv_fst],
    ((hge2.add ((((contDiffOn_const (c := a / 2)).mul (hρ1.rpow_const_of_ne hρne (p := a - 1))).mul
      (hlam.of_le (by norm_num))).mul hΓ_sq1)).add
      ((hc1.div (hρ1.pow 2) fun x hx ↦ pow_ne_zero 2 (hρne x hx)).mul hdiv)).congr fun x hx ↦ by
      rw [(heq x hx).2.2.2]
      simp only [Pi.div_apply, Function.comp_apply, geHamiltonianDeriv_snd_fst,
        geHamiltonianDeriv_snd_snd_snd]; rfl,
    (hge3.sub (((contDiffOn_const (c := (1 : ℝ))).div hρ1 hρne).mul hdiv)).congr fun x hx ↦ by
      rw [(heq x hx).2.2.1, chnsChemPot_apply]
      simp only [geHamiltonianDeriv_snd_snd_fst, geHamiltonianDeriv_snd_snd_snd]
      congr 2; exact congr_arg (fun F ↦ TauCeti.PDE.divVec F x) (funext fun y ↦ by
        simp only [chnsCapFlux_apply, mul_one]; exact congr_arg (· • _) (by ring)),
    hge4.congr fun x hx ↦ by rw [(heq x hx).2.1, geHamiltonianDeriv_snd_snd_snd]⟩

/-- Continuity of `chnsCoordPushforwardVariation` on open `Ω` for continuous `X` with `C¹` density
and concentration components. -/
theorem continuousPhaseFieldOn_chnsCoordPushforwardVariation {a lam_s : ℝ} {Γ : Space3 → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) {ψHat X : PhaseSpace} (hψ : SmoothPhaseFieldOn 2 Ω ψHat)
    (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x) (hΓ : IsAnisotropyFunction Γ)
    (hXc : ContinuousPhaseFieldOn Ω X) (hX2 : ContDiffOn ℝ 1 X.2.1 Ω)
    (hX3 : ContDiffOn ℝ 1 X.2.2.1 Ω) :
    ContinuousPhaseFieldOn Ω (chnsCoordPushforwardVariation a lam_s Γ ψHat X) := by
  rcases (smoothPhaseFieldOn_iff 2 Ω ψHat).mp hψ with ⟨_, hρ_cd, hc_cd, _⟩
  rcases (continuousPhaseFieldOn_iff Ω X).mp hXc with ⟨hX1, hX2c, hX3c, hX4c⟩
  have hρne : ∀ x ∈ Ω, ψHat.2.1 x ≠ 0 := fun x hx ↦ (hρ x hx).ne'
  have hρ1 := hρ_cd.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
  have hc1 := hc_cd.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
  have hΓ_sq := (isAnisotropyFunction_iff Γ).mp hΓ |>.2.1
  have hgradc := contDiffOn_gradient (k := 1) hΩ (hc_cd.div hρ_cd hρne)
  have hw_cd : ContDiffOn ℝ 1 (fun y ↦ X.2.2.1 y / ψHat.2.1 y -
      (ψHat.2.2.1 y / ψHat.2.1 y ^ 2) * X.2.1 y) Ω :=
    (hX3.div hρ1 hρne).sub ((hc1.div (hρ1.pow 2) fun x hx ↦ pow_ne_zero 2 (hρne x hx)).mul hX2)
  have hgradH := (contDiffOn_univ.mp (contDiffOn_gradient (k := 1) isOpen_univ
    ((contDiff_const (c := (1 / 2 : ℝ))).mul hΓ_sq).contDiffOn)).continuous
  rw [continuousPhaseFieldOn_iff, chnsCoordPushforwardVariation_apply]
  exact ⟨hX1, hX2c, hX3c, ((hX4c.add (((((continuousOn_const (c := a / 2)).mul
      (hρ1.rpow_const_of_ne hρne (p := a - 1)).continuousOn).mul
      (continuousOn_const (c := lam_s))).mul
      (hΓ_sq.continuous.comp_continuousOn hgradc.continuousOn)).mul hX2c)).add
      (((hρ1.rpow_const_of_ne hρne (p := a)).continuousOn.mul (continuousOn_const (c := lam_s))).mul
        ((hgradH.comp_continuousOn hgradc.continuousOn).inner
          (continuousOn_gradient_of_contDiffOn hΩ hw_cd)))).congr fun _ _ ↦ by
      simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, hΓ.gradient_half_sq_eq]; rfl⟩

private lemma geHamiltonianField_snd_contDiffOn {a lam_s : ℝ} {Γ : Space3 → ℝ} {Ω : Set Space3}
    (hΩ : IsOpen Ω) {ψHat ξG : PhaseSpace} (hψ : SmoothPhaseFieldOn 3 Ω ψHat)
    (hξG1 : ContDiffOn ℝ 2 ξG.1 Ω) :
    ContDiffOn ℝ 1 (geHamiltonianField (chnsCoordEquiv a lam_s Γ ψHat) ξG).2.1 Ω ∧
      ContDiffOn ℝ 1 (geHamiltonianField (chnsCoordEquiv a lam_s Γ ψHat) ξG).2.2.1 Ω := by
  rcases (smoothPhaseFieldOn_iff 3 Ω ψHat).mp hψ with ⟨_, hρ_cd, hc_cd, _⟩
  exact ⟨(contDiffOn_divVec (k := 1) hΩ ((hρ_cd.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).smul
      hξG1)).neg.congr fun x _ ↦ by
        simp only [geHamiltonianField_snd_fst, chnsCoordEquiv_apply]; rfl,
    (contDiffOn_divVec (k := 1) hΩ ((hc_cd.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).smul
      hξG1)).neg.congr fun x _ ↦ by
        simp only [geHamiltonianField_snd_snd_fst, chnsCoordEquiv_apply]; rfl⟩

private lemma chnsChainRuleDeriv_chnsHamiltonianDeriv_fst_cd2 {a lam_u lam_s : ℝ} {Γ : Space3 → ℝ}
    {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3} {ψHat : PhaseSpace}
    (hψ : SmoothPhaseFieldOn 3 Ω ψHat) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x) :
    ContDiffOn ℝ 2
      (chnsChainRuleDeriv a lam_s Γ ψHat (chnsHamiltonianDeriv a lam_u Γ u ψHat)).1 Ω := by
  rcases (smoothPhaseFieldOn_iff 3 Ω ψHat).mp hψ with ⟨hm_cd, hρ_cd, _, _⟩
  exact (((contDiffOn_const (c := (1 : ℝ))).div (hρ_cd.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3))
    fun x hx ↦ (hρ x hx).ne').smul (hm_cd.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3))).congr
    fun _ _ ↦ by simp only [chnsChainRuleDeriv_apply, chnsHamiltonianDeriv_fst]; rfl

/-- Continuity of `cheHamiltonianField` on open `Ω`. -/
theorem continuousPhaseFieldOn_cheHamiltonianField {a lam_u lam_s : ℝ} {Γ : Space3 → ℝ}
    {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω) {ψHat : PhaseSpace}
    (hψ : SmoothPhaseFieldOn 3 Ω ψHat) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hu : ContDiffOn ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ) (hΓ3 : ContDiff ℝ 3 (fun q ↦ Γ q ^ 2)) :
    ContinuousPhaseFieldOn Ω (cheHamiltonianField a lam_u lam_s Γ u ψHat) := by
  have hcoord := smoothPhaseFieldOn_chnsCoordEquiv (a := a) (lam_s := lam_s) hΩ hψ hρ hΓ3
  have hξG := smoothPhaseFieldOn_chnsChainRuleDeriv_chnsHamiltonianDeriv (a := a) (lam_u := lam_u)
    (lam_s := lam_s) hΩ hψ hρ hu hΓ hΓ3
  rcases geHamiltonianField_snd_contDiffOn (a := a) (lam_s := lam_s) (Γ := Γ) hΩ hψ
    (chnsChainRuleDeriv_chnsHamiltonianDeriv_fst_cd2 hψ hρ) with ⟨hX2, hX3⟩
  exact continuousPhaseFieldOn_chnsCoordPushforwardVariation hΩ
    (smoothPhaseFieldOn_of_le (by norm_num : (2 : ℕ∞ω) ≤ 3) hψ) hρ hΓ
    (continuousPhaseFieldOn_geHamiltonianField hΩ
      (smoothPhaseFieldOn_of_le (by norm_num : (1 : ℕ∞ω) ≤ 2) hcoord) hξG) hX2 hX3

private lemma l2Pairing_chnsChainRuleDeriv_pointwise {a lam_s : ℝ} {Γ : Space3 → ℝ}
    {ψHat X ξo : PhaseSpace} {x : Space3}
    (hρ : ψHat.2.1 x ≠ 0) (hρd : DifferentiableAt ℝ ψHat.2.1 x)
    (hcd : DifferentiableAt ℝ ψHat.2.2.1 x) (hX2d : DifferentiableAt ℝ X.2.1 x)
    (hX3d : DifferentiableAt ℝ X.2.2.1 x)
    (hFcap_d : DifferentiableAt ℝ (chnsCapFlux a lam_s Γ ψHat ξo.2.2.2) x) :
    let ch := chnsChainRuleDeriv a lam_s Γ ψHat ξo
    let pf := chnsCoordPushforwardVariation a (-lam_s) Γ ψHat X
    let w : Space3 → ℝ := fun y ↦
      X.2.2.1 y / ψHat.2.1 y - (ψHat.2.2.1 y / ψHat.2.1 y ^ 2) * X.2.1 y
    ⟪X.1 x, ch.1 x⟫ + X.2.1 x * ch.2.1 x + X.2.2.1 x * ch.2.2.1 x + X.2.2.2 x * ch.2.2.2 x =
      (⟪pf.1 x, ξo.1 x⟫ + pf.2.1 x * ξo.2.1 x + pf.2.2.1 x * ξo.2.2.1 x +
        pf.2.2.2 x * ξo.2.2.2 x) +
      TauCeti.PDE.divVec (fun y ↦ w y • chnsCapFlux a lam_s Γ ψHat ξo.2.2.2 y) x := by
  intro ch pf w
  have hw_d : DifferentiableAt ℝ w x :=
    (diffAt_div hX3d hρd hρ).sub ((diffAt_div hcd (hρd.pow 2) (pow_ne_zero 2 hρ)).mul hX2d)
  have hinner : ⟪∇ w x, chnsCapFlux a lam_s Γ ψHat ξo.2.2.2 x⟫ =
      ξo.2.2.2 x * ((ψHat.2.1 x ^ a * lam_s) *
        ⟪Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) x) •
          ∇ Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) x), ∇ w x⟫) := by
    rw [chnsCapFlux_apply, real_inner_comm, real_inner_smul_left, real_inner_smul_left]; ring
  dsimp only [ch, pf]; rw [chnsChainRuleDeriv_eq_flux, chnsCoordPushforwardVariation_apply]
  dsimp only; rw [TauCeti.PDE.divVec_smul_fun hw_d hFcap_d, hinner]; dsimp only [w]; ring

/-- Dual integration-by-parts identity moving `chnsChainRuleDeriv` from the right slot of
`l2Pairing` to `chnsCoordPushforwardVariation` with `-λ_s` on the left slot. -/
theorem l2Pairing_right_chnsChainRuleDeriv {a lam_s : ℝ} {Γ : Space3 → ℝ} {Ω : Set Space3}
    (hΩ : IsOpen Ω) {ψHat X ξo : PhaseSpace} (hψ : SmoothPhaseFieldOn 2 Ω ψHat)
    (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x) (hΓ : IsAnisotropyFunction Γ)
    (hXc : ContinuousPhaseFieldOn Ω X) (hX2 : ContDiffOn ℝ 1 X.2.1 Ω)
    (hX3 : ContDiffOn ℝ 1 X.2.2.1 Ω) (hξo : IsTestVariation Ω ξo) :
    l2Pairing Ω X (chnsChainRuleDeriv a lam_s Γ ψHat ξo) =
      l2Pairing Ω (chnsCoordPushforwardVariation a (-lam_s) Γ ψHat X) ξo := by
  rcases (smoothPhaseFieldOn_iff 2 Ω ψHat).mp hψ with ⟨_, hρ_cd, hc_cd, _⟩
  rcases (isTestVariation_iff Ω ξo).mp hξo with ⟨_, _, _, hd4, _⟩
  rcases testSupp_spec hξo with ⟨hK, hKc, hK_sub, hξo_zero⟩
  have hρne : ∀ x ∈ Ω, ψHat.2.1 x ≠ 0 := fun x hx ↦ (hρ x hx).ne'
  have hρ1 := hρ_cd.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
  have hc1 := hc_cd.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
  let w : Space3 → ℝ := fun y ↦ X.2.2.1 y / ψHat.2.1 y - (ψHat.2.2.1 y / ψHat.2.1 y ^ 2) * X.2.1 y
  have hw_cd : ContDiffOn ℝ 1 w Ω :=
    (hX3.div hρ1 hρne).sub ((hc1.div (hρ1.pow 2) fun x hx ↦ pow_ne_zero 2 (hρne x hx)).mul hX2)
  have hFcap_cd := chnsCapFlux_contDiffOn (a := a) (lam_s := lam_s) (k := 1) (by norm_num) hΩ
    hρ_cd hc_cd hρ hΓ ((isAnisotropyFunction_iff Γ).mp hΓ |>.2.1) ((hd4.of_le (by simp)).contDiffOn)
  rcases divVec_compact_support_integral_zero hΩ hK hKc hK_sub
      (G := fun y ↦ w y • chnsCapFlux a lam_s Γ ψHat ξo.2.2.2 y) (hw_cd.smul hFcap_cd)
      (fun x hx ↦ by simp [chnsCapFlux_apply, (hξo_zero x hx).2.2.2]) with ⟨hdiv_int, hdiv_zero⟩
  have hrhs_int := integrableOn_l2Pairing_integrand hΩ
    (continuousPhaseFieldOn_chnsCoordPushforwardVariation (a := a) (lam_s := -lam_s) hΩ hψ hρ hΓ
      hXc hX2 hX3) hξo
  rw [l2Pairing_def, l2Pairing_def, setIntegral_congr_fun hΩ.measurableSet fun x hx ↦
    l2Pairing_chnsChainRuleDeriv_pointwise (hρne x hx)
      ((hρ_cd.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num))
      ((hc_cd.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num))
      ((hX2.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero)
      ((hX3.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero)
      ((hFcap_cd.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero),
    integral_add hrhs_int hdiv_int, hdiv_zero, add_zero]

private lemma geBracketDensity_ibp_pointwise_che {ψ δψ ξH : PhaseSpace} {x : Space3}
    (hψ : DifferentiableAt ℝ ψ.1 x ∧ DifferentiableAt ℝ ψ.2.1 x ∧
      DifferentiableAt ℝ ψ.2.2.1 x ∧ DifferentiableAt ℝ ψ.2.2.2 x)
    (hδ : DifferentiableAt ℝ δψ.1 x ∧ DifferentiableAt ℝ δψ.2.1 x ∧
      DifferentiableAt ℝ δψ.2.2.1 x ∧ DifferentiableAt ℝ δψ.2.2.2 x)
    (hξ : DifferentiableAt ℝ ξH.1 x) :
    geBracketDensity ψ δψ ξH x =
      (⟪(geHamiltonianField ψ ξH).1 x, δψ.1 x⟫ + (geHamiltonianField ψ ξH).2.1 x * δψ.2.1 x +
        (geHamiltonianField ψ ξH).2.2.1 x * δψ.2.2.1 x +
        (geHamiltonianField ψ ξH).2.2.2 x * δψ.2.2.2 x) +
      TauCeti.PDE.divVec (fun y ↦ (⟪ψ.1 y, δψ.1 y⟫ + ψ.2.1 y * δψ.2.1 y +
        ψ.2.2.1 y * δψ.2.2.1 y + ψ.2.2.2 y * δψ.2.2.2 y) • ξH.1 y) x := by
  rcases hψ with ⟨hm, hρ, hc, hσ⟩; rcases hδ with ⟨hδm, hδρ, hδc, hδσ⟩
  let φ : Space3 → ℝ := fun y ↦
    ⟪ψ.1 y, δψ.1 y⟫ + ψ.2.1 y * δψ.2.1 y + ψ.2.2.1 y * δψ.2.2.1 y + ψ.2.2.2 y * δψ.2.2.2 y
  have hφ_fd := (show φ = (fun t ↦ ⟪ψ.1 t, δψ.1 t⟫) + ψ.2.1 * δψ.2.1 + ψ.2.2.1 * δψ.2.2.1 +
      ψ.2.2.2 * δψ.2.2.2 from funext fun _ ↦ rfl) ▸
    ((((hm.hasFDerivAt.inner ℝ hδm.hasFDerivAt).add (hρ.hasFDerivAt.mul hδρ.hasFDerivAt)).add
      (hc.hasFDerivAt.mul hδc.hasFDerivAt)).add (hσ.hasFDerivAt.mul hδσ.hasFDerivAt))
  have hinner_fd : ⟪ψ.1 x, fderiv ℝ ξH.1 x (δψ.1 x)⟫ =
      ⟪∑ j : Fin 3, ψ.1 x j • ∇ (fun y ↦ ξH.1 y j) x, δψ.1 x⟫ := by
    conv_lhs => rw [← sum_stdBasis3_smul (ψ.1 x)]
    rw [sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfd : HasFDerivAt (fun y ↦ ξH.1 y j) ((innerSL ℝ (stdBasis3 j)).comp (fderiv ℝ ξH.1 x))
        x := ((innerSL ℝ (stdBasis3 j)).hasFDerivAt.comp x hξ.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp)
    rw [real_inner_smul_left, real_inner_smul_left, inner_gradient_left, hfd.fderiv]; simp
  change geBracketDensity ψ δψ ξH x = _ + TauCeti.PDE.divVec (fun y ↦ φ y • ξH.1 y) x
  rw [geBracketDensity_apply, geHamiltonianField_fst, geHamiltonianField_snd_fst,
    geHamiltonianField_snd_snd_fst, geHamiltonianField_snd_snd_snd,
    TauCeti.PDE.divVec_smul_fun hφ_fd.differentiableAt hξ, inner_gradient_left, hφ_fd.fderiv,
    TauCeti.PDE.divVec_smul_fun hρ hξ, TauCeti.PDE.divVec_smul_fun hc hξ,
    TauCeti.PDE.divVec_smul_fun hσ hξ, divTensor_outerProd hξ hm, inner_sub_right, hinner_fd]
  simp only [add_apply, comp_apply, smul_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, smul_eq_mul, inner_neg_left, inner_add_left, real_inner_smul_left,
    ← inner_gradient_left, real_inner_comm (∇ _ x) (ξH.1 x), real_inner_comm (∇ _ x) (δψ.1 x), φ]
  ring

private lemma smoothPhaseFieldOn_chnsChainRuleDeriv_che {a lam_s : ℝ} {Γ : Space3 → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) {ψHat ξHat : PhaseSpace}
    (hψ : SmoothPhaseFieldOn 3 Ω ψHat) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hξ : SmoothPhaseFieldOn 1 Ω ξHat) (hξ4 : ContDiffOn ℝ 2 ξHat.2.2.2 Ω)
    (hΓ : IsAnisotropyFunction Γ) (hΓ3 : ContDiff ℝ 3 (fun q ↦ Γ q ^ 2)) :
    SmoothPhaseFieldOn 1 Ω (chnsChainRuleDeriv a lam_s Γ ψHat ξHat) := by
  rcases (smoothPhaseFieldOn_iff 3 Ω ψHat).mp hψ with ⟨_, hρ_cd, hc_cd, _⟩
  rcases (smoothPhaseFieldOn_iff 1 Ω ξHat).mp hξ with ⟨hξ1, hξ2, hξ3, hξ4_1⟩
  have hρne : ∀ x ∈ Ω, ψHat.2.1 x ≠ 0 := fun x hx ↦ (hρ x hx).ne'
  have hρ1 := hρ_cd.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)
  have hdiv := contDiffOn_divVec (k := 1) hΩ (chnsCapFlux_contDiffOn (k := 2) (a := a)
    (lam_s := lam_s) (by norm_num) hΩ hρ_cd hc_cd hρ hΓ hΓ3 hξ4)
  have hΓ_sq := (hΓ3.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)).contDiffOn.comp (contDiffOn_gradient
    (k := 1) hΩ ((hc_cd.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).div (hρ_cd.of_le (by norm_num :
    (2 : ℕ∞ω) ≤ 3)) hρne)) fun _ _ ↦ Set.mem_univ _
  rw [smoothPhaseFieldOn_iff, chnsChainRuleDeriv_eq_flux]
  exact ⟨hξ1, (hξ2.sub ((((contDiffOn_const.mul (hρ1.rpow_const_of_ne hρne (p := a - 1))).mul
      contDiffOn_const).mul hΓ_sq).mul hξ4_1)).sub
    (((hc_cd.of_le (by norm_num)).div (hρ1.pow 2) fun x hx ↦ pow_ne_zero 2 (hρne x hx)).mul hdiv),
    hξ3.add ((contDiffOn_const.div hρ1 hρne).mul hdiv), hξ4_1⟩

/-- Weak integration-by-parts identity for `chnsBracketFromDerivs` against a compactly supported
test variation `ξo`. -/
theorem chnsBracketFromDerivs_eq_l2Pairing {a lam_s : ℝ} {Γ : Space3 → ℝ} {Ω : Set Space3}
    (hΩ : IsOpen Ω) {ψHat ξG ξo : PhaseSpace} (hψ : SmoothPhaseFieldOn 3 Ω ψHat)
    (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x) (hΓ : IsAnisotropyFunction Γ)
    (hΓ3 : ContDiff ℝ 3 (fun q ↦ Γ q ^ 2)) (hξG : SmoothPhaseFieldOn 1 Ω ξG)
    (hξG1 : ContDiffOn ℝ 2 ξG.1 Ω) (hξo : IsTestVariation Ω ξo) :
    chnsBracketFromDerivs a lam_s Γ Ω ψHat ξo (chnsPullbackDeriv a lam_s Γ ψHat ξG) =
      l2Pairing Ω (chnsCoordPushforwardVariation a (-lam_s) Γ ψHat
        (geHamiltonianField (chnsCoordEquiv a lam_s Γ ψHat) ξG)) ξo := by
  let ψ := chnsCoordEquiv a lam_s Γ ψHat
  let δ := chnsChainRuleDeriv a lam_s Γ ψHat ξo
  let X := geHamiltonianField ψ ξG
  have hψ_cd1 := smoothPhaseFieldOn_of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
    (smoothPhaseFieldOn_chnsCoordEquiv (a := a) (lam_s := lam_s) hΩ hψ hρ hΓ3)
  rcases (isTestVariation_iff Ω ξo).mp hξo with ⟨hd1, hd2, hd3, hd4, _⟩
  have hδ_cd1 := smoothPhaseFieldOn_chnsChainRuleDeriv_che (a := a) (lam_s := lam_s) hΩ hψ hρ
    ((smoothPhaseFieldOn_iff 1 Ω ξo).mpr ⟨(hd1.of_le (by simp)).contDiffOn,
      (hd2.of_le (by simp)).contDiffOn, (hd3.of_le (by simp)).contDiffOn,
      (hd4.of_le (by simp)).contDiffOn⟩) ((hd4.of_le (by simp)).contDiffOn) hΓ hΓ3
  rcases testSupp_spec hξo with ⟨hK, hKc, hK_sub, hξo_zero⟩
  have hδ_zero : ∀ x ∉ testSupp ξo, δ.1 x = 0 ∧ δ.2.1 x = 0 ∧ δ.2.2.1 x = 0 ∧ δ.2.2.2 x = 0 := by
    intro x hx
    have hdiv0 : TauCeti.PDE.divVec (chnsCapFlux a lam_s Γ ψHat ξo.2.2.2) x = 0 := by
      rw [divVec_congr_eventuallyEq3 (eventually_of_mem (hKc.isOpen_compl.mem_nhds hx) fun y hy ↦ by
            simp [chnsCapFlux_apply, (hξo_zero y hy).2.2.2] :
            chnsCapFlux a lam_s Γ ψHat ξo.2.2.2 =ᶠ[𝓝 x] 0),
        TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin 3) ℝ)]; simp
    have hz := hξo_zero x hx; dsimp only [δ]; rw [chnsChainRuleDeriv_eq_flux]
    simp [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2, hdiv0]
  rcases (smoothPhaseFieldOn_iff 1 Ω ψ).mp hψ_cd1 with ⟨hψ1, hψ2', hψ3, hψ4⟩
  rcases (smoothPhaseFieldOn_iff 1 Ω δ).mp hδ_cd1 with ⟨hδ1, hδ2, hδ3, hδ4⟩
  rcases (smoothPhaseFieldOn_iff 1 Ω ξG).mp hξG with ⟨hξG1_1, _, _, _⟩
  let φ : Space3 → ℝ := fun y ↦
    ⟪ψ.1 y, δ.1 y⟫ + ψ.2.1 y * δ.2.1 y + ψ.2.2.1 y * δ.2.2.1 y + ψ.2.2.2 y * δ.2.2.2 y
  rcases divVec_compact_support_integral_zero hΩ hK hKc hK_sub (G := fun y ↦ φ y • ξG.1 y)
      (((((hψ1.inner ℝ hδ1).add (hψ2'.mul hδ2)).add (hψ3.mul hδ3)).add (hψ4.mul hδ4)).smul hξG1_1)
      (fun x hx ↦ by have hz := hδ_zero x hx; simp [φ, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2]) with
      ⟨hdiv_int, hdiv_zero⟩
  have hXc := continuousPhaseFieldOn_geHamiltonianField hΩ hψ_cd1 hξG
  rcases (continuousPhaseFieldOn_iff Ω X).mp hXc with ⟨hX1c, hX2c, hX3c, hX4c⟩
  have hXδ_int : IntegrableOn (fun x ↦
      ⟪X.1 x, δ.1 x⟫ + X.2.1 x * δ.2.1 x + X.2.2.1 x * δ.2.2.1 x + X.2.2.2 x * δ.2.2.2 x) Ω
      volume := integrableOn_of_compact_subset hΩ hK hKc hK_sub
    ((((hX1c.inner hδ1.continuousOn).add (hX2c.mul hδ2.continuousOn)).add
      (hX3c.mul hδ3.continuousOn)).add (hX4c.mul hδ4.continuousOn))
    fun x hx ↦ by have hz := hδ_zero x hx; simp [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2]
  rcases geHamiltonianField_snd_contDiffOn (a := a) (lam_s := lam_s) (Γ := Γ) hΩ hψ hξG1 with
    ⟨hX2, hX3⟩
  rw [chnsBracketFromDerivs_eq_geBracketFromDerivs, chnsChainRuleDeriv_chnsPullbackDeriv]
  exact (by rw [geBracketFromDerivs_def, setIntegral_congr_fun hΩ.measurableSet fun x hx ↦
        geBracketDensity_ibp_pointwise_che (smoothPhaseFieldOn_one_differentiableAt hΩ hψ_cd1 hx)
          (smoothPhaseFieldOn_one_differentiableAt hΩ hδ_cd1 hx)
          (smoothPhaseFieldOn_one_differentiableAt hΩ hξG hx).1,
      integral_add hXδ_int hdiv_int, hdiv_zero, add_zero, l2Pairing_def] :
      geBracketFromDerivs Ω ψ δ ξG = l2Pairing Ω X δ).trans
    (l2Pairing_right_chnsChainRuleDeriv hΩ (smoothPhaseFieldOn_of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)
      hψ) hρ hΓ hXc hX2 hX3 hξo)

/-- Weak evolution identity (`\eqref{fH2}`): `{o, H^a}^a(ψ̂) = ⟨cheHamiltonianField ..., ξo⟩`. -/
theorem che_evolution_weak_eq {a lam_u lam_s : ℝ} {Γ : Space3 → ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) {ψHat : PhaseSpace} (hψ : SmoothPhaseFieldOn 3 Ω ψHat)
    (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hu : ContDiffOn ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ) (hΓ3 : ContDiff ℝ 3 (fun q ↦ Γ q ^ 2))
    (he_int : IntegrableOn (fun x ↦
      energyDensity u (ψHat.1 x) (ψHat.2.1 x) (ψHat.2.2.1 x) (ψHat.2.2.2 x)) Ω volume)
    (hcap_int : IntegrableOn (chnsCapillaryDensity a lam_u Γ ψHat) Ω volume)
    {o : PhaseSpace → ℝ} {ξo : PhaseSpace} (ho : HasVariationalDerivOn Ω o ψHat ξo)
    (hto : IsTestVariation Ω ξo) :
    chnsPoissonBracket a lam_s Γ Ω o (chnsHamiltonian a lam_u Γ u Ω) ψHat =
      l2Pairing Ω (cheHamiltonianField a lam_u lam_s Γ u ψHat) ξo := by
  have hH := hasVariationalDerivOn_chnsHamiltonian (a := a) (lam_u := lam_u) hΩ
    (smoothPhaseFieldOn_of_le (by norm_num : (2 : ℕ∞ω) ≤ 3) hψ) hρ
    (hu.of_le (by norm_num)) hΓ he_int hcap_int
  rw [chnsPoissonBracket_eq_of_hasVariationalDerivOn hΩ ho hH,
    ← chnsPullbackDeriv_chnsChainRuleDeriv a lam_s Γ ψHat (chnsHamiltonianDeriv a lam_u Γ u ψHat)]
  exact chnsBracketFromDerivs_eq_l2Pairing hΩ hψ hρ hΓ hΓ3
    (smoothPhaseFieldOn_chnsChainRuleDeriv_chnsHamiltonianDeriv hΩ hψ hρ hu hΓ hΓ3)
    (chnsChainRuleDeriv_chnsHamiltonianDeriv_fst_cd2 hψ hρ) hto

private lemma hasVariationalDerivOn_l2Pairing_che {Ω : Set Space3} (hΩ : IsOpen Ω)
    {ψ δψ : PhaseSpace} (hψ : ContinuousPhaseFieldOn Ω ψ) (hδ : IsTestVariation Ω δψ) :
    HasVariationalDerivOn Ω (fun φ ↦ l2Pairing Ω φ δψ) ψ δψ := by
  rcases (isTestVariation_iff Ω δψ).mp hδ with ⟨hd1, hd2, hd3, hd4, _⟩
  rw [hasVariationalDerivOn_iff]
  refine ⟨(continuousPhaseFieldOn_iff Ω δψ).mpr ⟨hd1.continuous.continuousOn,
    hd2.continuous.continuousOn, hd3.continuous.continuousOn, hd4.continuous.continuousOn⟩,
    fun η hη ↦ ?_⟩
  rcases (isTestVariation_iff Ω η).mp hη with ⟨he1, he2, he3, he4, _⟩
  rw [show (fun ε : ℝ ↦ l2Pairing Ω (ψ + ε • η) δψ) =
      fun ε ↦ l2Pairing Ω ψ δψ + ε * l2Pairing Ω δψ η from funext fun ε ↦ by
    rw [l2Pairing_add_left hΩ hψ ((continuousPhaseFieldOn_iff Ω _).mpr
      ⟨he1.continuous.continuousOn.const_smul ε, he2.continuous.continuousOn.const_smul ε,
       he3.continuous.continuousOn.const_smul ε, he4.continuous.continuousOn.const_smul ε⟩) hδ,
      l2Pairing_smul_left, l2Pairing_comm Ω η δψ]]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (l2Pairing Ω δψ η)).const_add (l2Pairing Ω ψ δψ)

/-- Weak-to-strong equivalence (`\eqref{fH2}`): `⟨ψHat_t, ξo⟩ = {o, H^a}^a(ψ̂)` for all test
observables `(o, ξo)` on open `Ω` iff `ψHat_t = cheHamiltonianField ...` componentwise on `Ω`. -/
theorem che_evolution_weak_iff {a lam_u lam_s : ℝ} {Γ : Space3 → ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) {ψHat ψHat_t : PhaseSpace}
    (hψ : SmoothPhaseFieldOn 3 Ω ψHat) (hψt : ContinuousPhaseFieldOn Ω ψHat_t)
    (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hu : ContDiffOn ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ) (hΓ3 : ContDiff ℝ 3 (fun q ↦ Γ q ^ 2))
    (he_int : IntegrableOn (fun x ↦
      energyDensity u (ψHat.1 x) (ψHat.2.1 x) (ψHat.2.2.1 x) (ψHat.2.2.2 x)) Ω volume)
    (hcap_int : IntegrableOn (chnsCapillaryDensity a lam_u Γ ψHat) Ω volume) :
    (∀ (o : PhaseSpace → ℝ) (ξo : PhaseSpace),
        HasVariationalDerivOn Ω o ψHat ξo → IsTestVariation Ω ξo →
          l2Pairing Ω ψHat_t ξo =
            chnsPoissonBracket a lam_s Γ Ω o (chnsHamiltonian a lam_u Γ u Ω) ψHat) ↔
      ∀ x ∈ Ω, ψHat_t.1 x = (cheHamiltonianField a lam_u lam_s Γ u ψHat).1 x ∧
        ψHat_t.2.1 x = (cheHamiltonianField a lam_u lam_s Γ u ψHat).2.1 x ∧
        ψHat_t.2.2.1 x = (cheHamiltonianField a lam_u lam_s Γ u ψHat).2.2.1 x ∧
        ψHat_t.2.2.2 x = (cheHamiltonianField a lam_u lam_s Γ u ψHat).2.2.2 x := by
  rcases (smoothPhaseFieldOn_iff 3 Ω ψHat).mp hψ with ⟨hs1, hs2, hs3, hs4⟩
  rcases (continuousPhaseFieldOn_iff Ω ψHat_t).mp hψt with ⟨ht1, ht2, ht3, ht4⟩
  have hψc : ContinuousPhaseFieldOn Ω ψHat := (continuousPhaseFieldOn_iff Ω ψHat).mpr
    ⟨hs1.continuousOn, hs2.continuousOn, hs3.continuousOn, hs4.continuousOn⟩
  have hXc := continuousPhaseFieldOn_cheHamiltonianField (a := a) (lam_u := lam_u)
    (lam_s := lam_s) hΩ hψ hρ hu hΓ hΓ3
  rcases (continuousPhaseFieldOn_iff Ω _).mp hXc with ⟨hx1, hx2, hx3, hx4⟩
  constructor
  · intro hev
    have hz := eq_zero_on_of_l2Pairing_eq_zero hΩ ((continuousPhaseFieldOn_iff Ω _).mpr
        ⟨ht1.sub hx1, ht2.sub hx2, ht3.sub hx3, ht4.sub hx4⟩) fun δψ hδ ↦ by
      rw [l2Pairing_sub_left hΩ hψt hXc hδ,
        hev _ _ (hasVariationalDerivOn_l2Pairing_che hΩ hψc hδ) hδ,
        che_evolution_weak_eq hΩ hψ hρ hu hΓ hΓ3 he_int hcap_int
          (hasVariationalDerivOn_l2Pairing_che hΩ hψc hδ) hδ, sub_self]
    exact fun x hx ↦ let ⟨e1, e2, e3, e4⟩ := hz x hx
      ⟨sub_eq_zero.mp e1, sub_eq_zero.mp e2, sub_eq_zero.mp e3, sub_eq_zero.mp e4⟩
  · intro hpt o ξo ho hto
    rw [che_evolution_weak_eq hΩ hψ hρ hu hΓ hΓ3 he_int hcap_int ho hto]
    exact l2Pairing_congr_on hΩ (fun x hx ↦ (hpt x hx).1) (fun x hx ↦ (hpt x hx).2.1)
      (fun x hx ↦ (hpt x hx).2.2.1) (fun x hx ↦ (hpt x hx).2.2.2) ξo

/-- Gauss–Green smooth-boundary version of `\eqref{fH2}` on a compact smooth domain `Ω ⊆ W`
under no-penetration (`⟪v, n⟫ = 0`) and capillary Neumann (`⟪∇Γ(∇c), n⟫ = 0`) BCs. -/
theorem che_evolution_eq_of_isCompactSmoothDomain {a lam_u lam_s : ℝ} {Γ : Space3 → ℝ}
    {u : ℝ → ℝ → ℝ → ℝ} {Ω W : Set Space3} (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω)
    (hW : IsOpen W) (hsub : Ω ⊆ W) {ψHat ξo : PhaseSpace}
    (hψ : SmoothPhaseFieldOn 3 W ψHat) (hρ : ∀ x ∈ W, 0 < ψHat.2.1 x)
    (hu : ContDiffOn ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ) (hΓ3 : ContDiff ℝ 3 (fun q ↦ Γ q ^ 2))
    (hξo : SmoothPhaseFieldOn 1 W ξo) (hξo4 : ContDiffOn ℝ 2 ξo.2.2.2 W)
    (hbc_v : ∀ x ∈ frontier Ω,
      ⟪(1 / ψHat.2.1 x) • ψHat.1 x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫ = 0)
    (hbc_cap : ∀ x ∈ frontier Ω,
      ⟪∇ Γ (∇ (fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y) x),
        TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫ = 0) :
    chnsBracketFromDerivs a lam_s Γ Ω ψHat ξo (chnsHamiltonianDeriv a lam_u Γ u ψHat) =
      l2Pairing Ω (cheHamiltonianField a lam_u lam_s Γ u ψHat) ξo := by
  let ψ := chnsCoordEquiv a lam_s Γ ψHat
  let ξG := chnsChainRuleDeriv a lam_s Γ ψHat (chnsHamiltonianDeriv a lam_u Γ u ψHat)
  let X := geHamiltonianField ψ ξG
  rcases (smoothPhaseFieldOn_iff 3 W ψHat).mp hψ with ⟨_, hρ_cd, hc_cd, _⟩
  have hρne : ∀ x ∈ W, ψHat.2.1 x ≠ 0 := fun x hx ↦ (hρ x hx).ne'
  have hstep1 : chnsBracketFromDerivs a lam_s Γ Ω ψHat ξo (chnsHamiltonianDeriv a lam_u Γ u ψHat) =
      l2Pairing Ω X (chnsChainRuleDeriv a lam_s Γ ψHat ξo) := by
    rw [chnsBracketFromDerivs_eq_geBracketFromDerivs]
    exact geBracketFromDerivs_eq_l2Pairing_of_isCompactSmoothDomain hΩ hW hsub
      (smoothPhaseFieldOn_of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
        (smoothPhaseFieldOn_chnsCoordEquiv (a := a) (lam_s := lam_s) hW hψ hρ hΓ3))
      (smoothPhaseFieldOn_chnsChainRuleDeriv_che hW hψ hρ hξo hξo4 hΓ hΓ3)
      (smoothPhaseFieldOn_chnsChainRuleDeriv_chnsHamiltonianDeriv hW hψ hρ hu hΓ hΓ3)
      (fun x hx ↦ by
        simpa only [ξG, chnsChainRuleDeriv_apply, chnsHamiltonianDeriv_fst] using hbc_v x hx)
  rcases geHamiltonianField_snd_contDiffOn (a := a) (lam_s := lam_s) (Γ := Γ) hW hψ
    (chnsChainRuleDeriv_chnsHamiltonianDeriv_fst_cd2 hψ hρ) with ⟨hX2, hX3⟩
  have hρ1 := hρ_cd.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)
  have hc1 := hc_cd.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)
  let w : Space3 → ℝ := fun y ↦ X.2.2.1 y / ψHat.2.1 y - (ψHat.2.2.1 y / ψHat.2.1 y ^ 2) * X.2.1 y
  have hFcap_cd := chnsCapFlux_contDiffOn (a := a) (lam_s := lam_s) (k := 1) (by norm_num) hW
    (hρ_cd.of_le (by norm_num)) (hc_cd.of_le (by norm_num)) hρ hΓ
    ((isAnisotropyFunction_iff Γ).mp hΓ |>.2.1) (hξo4.of_le (by norm_num))
  have hG_cd : ContDiffOn ℝ 1 (fun y ↦ w y • chnsCapFlux a lam_s Γ ψHat ξo.2.2.2 y) W :=
    ((hX3.div hρ1 hρne).sub ((hc1.div (hρ1.pow 2) fun x hx ↦ pow_ne_zero 2 (hρne x hx)).mul
      hX2)).smul hFcap_cd
  have hsurf : ∫ x, ⟪w x • chnsCapFlux a lam_s Γ ψHat ξo.2.2.2 x,
      TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫ ∂TauCeti.PDE.surfaceMeasure Ω = 0 := by
    refine (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)).trans
      (integral_zero Space3 ℝ)
    by_cases hx : x ∈ frontier Ω
    · rw [chnsCapFlux_apply, real_inner_smul_left, real_inner_smul_left, hbc_cap x hx, mul_zero,
        mul_zero]
    · rw [TauCeti.PDE.boundaryOutwardUnitNormal_of_notMem_frontier (by rwa [hΩ.frontier_interior]),
        inner_zero_right]
  rcases (continuousPhaseFieldOn_iff W _).mp (continuousPhaseFieldOn_cheHamiltonianField (a := a)
    (lam_u := lam_u) (lam_s := lam_s) hW hψ hρ hu hΓ hΓ3) with ⟨hc1', hc2', hc3', hc4'⟩
  rcases (smoothPhaseFieldOn_iff 1 W ξo).mp hξo with ⟨ho1, ho2, ho3, ho4⟩
  have hpair_int : IntegrableOn (fun x ↦
      ⟪(cheHamiltonianField a lam_u lam_s Γ u ψHat).1 x, ξo.1 x⟫ +
      (cheHamiltonianField a lam_u lam_s Γ u ψHat).2.1 x * ξo.2.1 x +
      (cheHamiltonianField a lam_u lam_s Γ u ψHat).2.2.1 x * ξo.2.2.1 x +
      (cheHamiltonianField a lam_u lam_s Γ u ψHat).2.2.2 x * ξo.2.2.2 x) Ω volume :=
    (((((hc1'.inner ho1.continuousOn).add (hc2'.mul ho2.continuousOn)).add
      (hc3'.mul ho3.continuousOn)).add (hc4'.mul ho4.continuousOn)).mono hsub).integrableOn_compact
      hΩ.isCompact
  rw [hstep1, l2Pairing_def, l2Pairing_def, setIntegral_congr_fun hΩ.isClosed.measurableSet
    fun x hx ↦ l2Pairing_chnsChainRuleDeriv_pointwise (hρne x (hsub hx))
      ((hρ_cd.contDiffAt (hW.mem_nhds (hsub hx))).differentiableAt (by norm_num))
      ((hc_cd.contDiffAt (hW.mem_nhds (hsub hx))).differentiableAt (by norm_num))
      ((hX2.contDiffAt (hW.mem_nhds (hsub hx))).differentiableAt one_ne_zero)
      ((hX3.contDiffAt (hW.mem_nhds (hsub hx))).differentiableAt one_ne_zero)
      ((hFcap_cd.contDiffAt (hW.mem_nhds (hsub hx))).differentiableAt one_ne_zero)]
  simp only [← cheHamiltonianField_def]
  rw [integral_add hpair_int
      (((continuousOn_divVec_of_contDiffOn hW hG_cd).mono hsub).integrableOn_compact hΩ.isCompact),
    TauCeti.PDE.gaussGreen_outward (by omega : 2 ≤ 3) hΩ hW hsub hG_cd, hsurf, add_zero]

/-! ### 4. Momentum Decomposition and Ideal `a = 1` CHE PDEs (`\eqref{pvt1}`–`\eqref{pst1}`) -/

/-- General ideal CHE momentum decomposition for arbitrary exponent `a : ℝ` built directly on
`geHamiltonianField_momentum_eq`. -/
theorem che_momentum_decomp {a lam_u lam_s : ℝ} {Γ : Space3 → ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) {ψHat : PhaseSpace} (hψ : SmoothPhaseFieldOn 3 Ω ψHat)
    (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hu : ContDiffOn ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ) (hΓ3 : ContDiff ℝ 3 (fun q ↦ Γ q ^ 2))
    {x : Space3} (hx : x ∈ Ω) :
    let v : Space3 → Space3 := fun y ↦ (1 / ψHat.2.1 y) • ψHat.1 y
    let T : Space3 → ℝ := fun y ↦
      tempFromU u (ψHat.2.1 y) (ψHat.2.2.2 y / ψHat.2.1 y) (ψHat.2.2.1 y / ψHat.2.1 y)
    let c : Space3 → ℝ := fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y
    (cheHamiltonianField a lam_u lam_s Γ u ψHat).1 x =
      -(TauCeti.PDE.divVec (fun y ↦ ψHat.2.1 y • v y) x • v x +
        ψHat.2.1 x • fderiv ℝ v x (v x) +
        ∇ (fun y ↦ pressFromU u (ψHat.2.1 y) (ψHat.2.2.2 y / ψHat.2.1 y)
          (ψHat.2.2.1 y / ψHat.2.1 y)) x +
        ψHat.2.1 x • ∇ (fun y ↦ (a / 2) * ψHat.2.1 y ^ (a - 1) *
          chnsLamF lam_u lam_s (T y) * Γ (∇ c y) ^ 2) x +
        ((ψHat.2.1 x ^ a / 2) * lam_s * Γ (∇ c x) ^ 2) • ∇ T x +
        TauCeti.PDE.divVec (chnsCapFlux a 1 Γ ψHat
          (fun y ↦ chnsLamF lam_u lam_s (T y))) x • ∇ c x) := by
  intro v T c
  have hψ2 := smoothPhaseFieldOn_of_le (by norm_num : (2 : ℕ∞ω) ≤ 3) hψ
  have hψ1 := smoothPhaseFieldOn_of_le (by norm_num : (1 : ℕ∞ω) ≤ 3) hψ
  rcases (smoothPhaseFieldOn_iff 3 Ω ψHat).mp hψ with ⟨_, hρ_cd, hc_cd, _⟩
  have hρne : ∀ y ∈ Ω, ψHat.2.1 y ≠ 0 := fun y hy ↦ (hρ y hy).ne'
  have hU := hΩ.mem_nhds hx
  have hT_cd2 := (contDiffOn_geHamiltonianDeriv_and_press hψ2 hρ hu).2.2.1
  rcases smoothPhaseFieldOn_one_differentiableAt hΩ
    (smoothPhaseFieldOn_geHamiltonianDeriv hψ1 hρ (hu.of_le (by norm_num))) hx with
    ⟨_, hdg, hdμ, _⟩
  have hρd := (hρ_cd.contDiffAt hU).differentiableAt (by norm_num)
  have hcd := (hc_cd.contDiffAt hU).differentiableAt (by norm_num)
  have hlam_cd2 : ContDiffOn ℝ 2 (fun y ↦ chnsLamF lam_u lam_s (T y)) Ω :=
    ((contDiffOn_const (c := lam_u)).sub (hT_cd2.mul (contDiffOn_const (c := lam_s)))).congr
      fun _ _ ↦ by simp [T, chnsLamF_apply]
  let D := TauCeti.PDE.divVec (chnsCapFlux a 1 Γ ψHat (fun y ↦ chnsLamF lam_u lam_s (T y)))
  have hD_d := ((contDiffOn_divVec (k := 1) hΩ (chnsCapFlux_contDiffOn (a := a) (lam_s := 1)
    (k := 2) (by norm_num) hΩ hρ_cd hc_cd hρ hΓ hΓ3 hlam_cd2)).contDiffAt
    hU).differentiableAt one_ne_zero
  have hΓ_sq1 := (hΓ3.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)).contDiffOn.comp (contDiffOn_gradient
    (k := 1) hΩ ((hc_cd.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).div
      (hρ_cd.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)) hρne)) fun _ _ ↦ Set.mem_univ _
  have hΔg_d : DifferentiableAt ℝ (fun y ↦ (a / 2) * ψHat.2.1 y ^ (a - 1) *
      chnsLamF lam_u lam_s (T y) * Γ (∇ c y) ^ 2) x :=
    (((((contDiffOn_const.mul ((hρ_cd.of_le (by norm_num)).rpow_const_of_ne hρne (p := a - 1))).mul
      (hlam_cd2.of_le (by norm_num))).mul hΓ_sq1).contDiffAt hU).differentiableAt
        one_ne_zero).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hD2_d : DifferentiableAt ℝ (fun y ↦ (ψHat.2.2.1 y / ψHat.2.1 y ^ 2) * D y) x :=
    (diffAt_div hcd (hρd.pow 2) (pow_ne_zero 2 (hρne x hx))).mul hD_d
  have hD3_d : DifferentiableAt ℝ (fun y ↦ (1 / ψHat.2.1 y) * D y) x :=
    (diffAt_div (differentiableAt_const (1 : ℝ)) hρd (hρne x hx)).mul hD_d
  have hcr (y : Space3) (hy : y ∈ Ω) := chnsChainRuleDeriv_chnsHamiltonianDeriv_eq (a := a)
    (lam_u := lam_u) (lam_s := lam_s) hΩ hψ2 hρ (hu.of_le (by norm_num)) hΓ hy
  have hgrad_ξ2 : ∇ (chnsChainRuleDeriv a lam_s Γ ψHat
        (chnsHamiltonianDeriv a lam_u Γ u ψHat)).2.1 x =
      ∇ (geHamiltonianDeriv u ψHat).2.1 x +
        ∇ (fun y ↦ (a / 2) * ψHat.2.1 y ^ (a - 1) * chnsLamF lam_u lam_s (T y) * Γ (∇ c y) ^ 2) x +
        ∇ (fun y ↦ (ψHat.2.2.1 y / ψHat.2.1 y ^ 2) * D y) x := by
    have heq2 : (chnsChainRuleDeriv a lam_s Γ ψHat
        (chnsHamiltonianDeriv a lam_u Γ u ψHat)).2.1 =ᶠ[𝓝 x]
        ((geHamiltonianDeriv u ψHat).2.1 + fun y ↦ (a / 2) * ψHat.2.1 y ^ (a - 1) *
          chnsLamF lam_u lam_s (T y) * Γ (∇ c y) ^ 2) +
          fun y ↦ (ψHat.2.2.1 y / ψHat.2.1 y ^ 2) * D y := eventually_of_mem hU fun y hy ↦ by
      rw [(hcr y hy).2.2.2]; simp only [Pi.add_apply, geHamiltonianDeriv_snd_fst, D, T, c]
    rw [gradient_congr_eventuallyEq heq2, gradient_add_of_diff (hdg.add hΔg_d) hD2_d,
      gradient_add_of_diff hdg hΔg_d]
  have hgrad_ξ3 : ∇ (chnsChainRuleDeriv a lam_s Γ ψHat
        (chnsHamiltonianDeriv a lam_u Γ u ψHat)).2.2.1 x =
      ∇ (geHamiltonianDeriv u ψHat).2.2.1 x - ∇ (fun y ↦ (1 / ψHat.2.1 y) * D y) x := by
    have heq3 : (chnsChainRuleDeriv a lam_s Γ ψHat
        (chnsHamiltonianDeriv a lam_u Γ u ψHat)).2.2.1 =ᶠ[𝓝 x]
        fun y ↦ (geHamiltonianDeriv u ψHat).2.2.1 y - (1 / ψHat.2.1 y) * D y :=
      eventually_of_mem hU fun y hy ↦ by
        dsimp only; rw [(hcr y hy).2.2.1, chnsChemPot_apply, geHamiltonianDeriv_snd_snd_fst]
        congr 2; exact congr_arg (fun F ↦ TauCeti.PDE.divVec F y) (funext fun z ↦ by
          simp only [chnsCapFlux_apply, mul_one]; exact congr_arg (· • _) (by ring))
    rw [gradient_congr_eventuallyEq heq3, gradient_sub_of_diff hdμ hD3_d]
  have hge := geHamiltonianField_momentum_eq hΩ hψ1 hρ (hu.of_le (by norm_num)) hx
  have hv_eq : (geHamiltonianDeriv u ψHat).1 = v :=
    funext fun y ↦ geHamiltonianDeriv_fst u ψHat y
  have hT_eq : (geHamiltonianDeriv u ψHat).2.2.2 = T :=
    funext fun y ↦ geHamiltonianDeriv_snd_snd_snd u ψHat y
  have hcr1 : (chnsChainRuleDeriv a lam_s Γ ψHat (chnsHamiltonianDeriv a lam_u Γ u ψHat)).1 =
      (geHamiltonianDeriv u ψHat).1 := funext fun y ↦ by
    rw [chnsChainRuleDeriv_apply, chnsHamiltonianDeriv_fst, geHamiltonianDeriv_fst]
  have hcr4 : (chnsChainRuleDeriv a lam_s Γ ψHat (chnsHamiltonianDeriv a lam_u Γ u ψHat)).2.2.2 =
      (geHamiltonianDeriv u ψHat).2.2.2 := funext fun y ↦ by
    rw [chnsChainRuleDeriv_apply, chnsHamiltonianDeriv_snd_snd_snd, geHamiltonianDeriv_snd_snd_snd]
  have hdiff : (cheHamiltonianField a lam_u lam_s Γ u ψHat).1 x =
      (geHamiltonianField ψHat (geHamiltonianDeriv u ψHat)).1 x -
        (ψHat.2.1 x • ∇ (fun y ↦ (a / 2) * ψHat.2.1 y ^ (a - 1) *
            chnsLamF lam_u lam_s (T y) * Γ (∇ c y) ^ 2) x +
          ((ψHat.2.1 x ^ a / 2) * lam_s * Γ (∇ c x) ^ 2) • ∇ T x +
          D x • ∇ c x) := by
    rw [cheHamiltonianField_fst, geHamiltonianField_fst, geHamiltonianField_fst, hcr1, hcr4,
      hgrad_ξ2, hgrad_ξ3, hT_eq]
    simp only [chnsCoordEquiv_apply, smul_add, smul_sub, add_smul]
    rw [← capillary_div_grad_sub (hρne x hx) hρd hcd hD_d]
    simp only [T, c]; abel
  rw [hdiff, hge, hv_eq]; simp only [D, T, c, v]; abel

/-- Divergence of `q I + u ⊗ v` at a point of differentiability. -/
theorem divTensor_smul_id_add_outerProd {q : Space3 → ℝ} {u v : Space3 → Space3} {x : Space3}
    (hq : DifferentiableAt ℝ q x) (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    divTensor (fun y ↦ q y • ContinuousLinearMap.id ℝ Space3 + outerProd (u y) (v y)) x =
      ∇ q x + TauCeti.PDE.divVec u x • v x + fderiv ℝ v x (u x) := by
  have hqI : DifferentiableAt ℝ (fun y ↦ q y • ContinuousLinearMap.id ℝ Space3) x :=
    hq.smul (differentiableAt_const _)
  have hout : DifferentiableAt ℝ (fun y ↦ outerProd (u y) (v y)) x :=
    (((ContinuousLinearMap.smulRightL ℝ Space3 Space3).differentiableAt.comp x
      ((innerSL ℝ).differentiableAt.comp x hu)).clm_apply hv).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by
        simp only [outerProd_apply]; rfl)
  rw [divTensor_add hqI hout, divTensor_smul_id hq, divTensor_outerProd hu hv]; abel

/-- Gradient of `λ_f(T) Γ(∇c)² / 2` in ideal CHE momentum equations. -/
theorem gradient_chnsLamF_half_anisotropy_sq_eq {lam_u lam_s : ℝ} {Γ : Space3 → ℝ}
    {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω) {ψHat : PhaseSpace}
    (hψ : SmoothPhaseFieldOn 3 Ω ψHat) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hu : ContDiffOn ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ) {x : Space3} (hx : x ∈ Ω) :
    let T : Space3 → ℝ := fun y ↦
      tempFromU u (ψHat.2.1 y) (ψHat.2.2.2 y / ψHat.2.1 y) (ψHat.2.2.1 y / ψHat.2.1 y)
    let c : Space3 → ℝ := fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y
    ∇ (fun y ↦ chnsLamF lam_u lam_s (T y) * ((1 / 2 : ℝ) * Γ (∇ c y) ^ 2)) x =
      (-(1 / 2 * lam_s * Γ (∇ c x) ^ 2)) • ∇ T x +
        chnsLamF lam_u lam_s (T x) • fderiv ℝ (∇ c) x (Γ (∇ c x) • ∇ Γ (∇ c x)) := by
  intro T c
  have hψ2 := smoothPhaseFieldOn_of_le (by norm_num : (2 : ℕ∞ω) ≤ 3) hψ
  rcases (smoothPhaseFieldOn_iff 3 Ω ψHat).mp hψ with ⟨_, hρ_cd, hc_cd, _⟩
  have hρne : ∀ y ∈ Ω, ψHat.2.1 y ≠ 0 := fun y hy ↦ (hρ y hy).ne'
  have hU := hΩ.mem_nhds hx
  have hT_cd2 := (contDiffOn_geHamiltonianDeriv_and_press hψ2 hρ hu).2.2.1
  have hdT := (smoothPhaseFieldOn_one_differentiableAt hΩ (smoothPhaseFieldOn_geHamiltonianDeriv
    (smoothPhaseFieldOn_of_le (by norm_num) hψ) hρ (hu.of_le (by norm_num))) hx).2.2.2
  have hdT' : DifferentiableAt ℝ T x := hdT.congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ (geHamiltonianDeriv_snd_snd_snd u ψHat y).symm)
  have hc_cd3 : ContDiffOn ℝ 3 c Ω := hc_cd.div hρ_cd hρne
  have hgradc_d := ((contDiffOn_gradient (k := 2) hΩ hc_cd3).contDiffAt hU).differentiableAt
    (by norm_num)
  have hlam_cd2 : ContDiffOn ℝ 2 (fun y ↦ chnsLamF lam_u lam_s (T y)) Ω :=
    ((contDiffOn_const (c := lam_u)).sub (hT_cd2.mul (contDiffOn_const (c := lam_s)))).congr
      fun _ _ ↦ by simp [T, chnsLamF_apply]
  have hlam_d := (hlam_cd2.contDiffAt hU).differentiableAt (by norm_num)
  have hgrad_lam : ∇ (fun y ↦ chnsLamF lam_u lam_s (T y)) x = (-lam_s) • ∇ T x := by
    rw [show (fun y ↦ chnsLamF lam_u lam_s (T y)) = fun y ↦ lam_u - lam_s * T y from
        funext fun y ↦ by simp only [chnsLamF_apply]; ring,
      gradient_sub_of_diff (differentiableAt_const lam_u) (hdT'.const_mul lam_s),
      show ∇ (fun _ : Space3 ↦ lam_u) x = 0 from ext_inner_right ℝ fun _ ↦ by
        rw [inner_gradient_left]; simp, zero_sub,
      show (fun y ↦ lam_s * T y) = lam_s • T from rfl, gradient_const_smul, neg_smul]
  have hhalf_d : DifferentiableAt ℝ (fun y ↦ (1 / 2 : ℝ) * Γ (∇ c y) ^ 2) x :=
    (((contDiff_const.mul ((isAnisotropyFunction_iff Γ).mp hΓ |>.2.1)).differentiable
      (by norm_num)) (∇ c x)).comp x hgradc_d
  rw [gradient_mul_of_diff hlam_d hhalf_d, hgrad_lam,
    gradient_half_anisotropy_sq_comp_grad_eq hΓ ((hc_cd3.of_le (by norm_num)).contDiffAt hU),
    smul_smul]
  rw [show (1 / 2 : ℝ) * Γ (∇ c x) ^ 2 * -lam_s = -(1 / 2 * lam_s * Γ (∇ c x) ^ 2) by ring]

/-- Ideal CHE momentum equation for `a = 1`:
`∂_t m = -(∇ · (ρ v) v + ρ (v · ∇) v + ∇ · (p I + ρ λ_f Γ ξ ⊗ ∇c))`. -/
theorem che_momentum_one_eq {lam_u lam_s : ℝ} {Γ : Space3 → ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) {ψHat : PhaseSpace} (hψ : SmoothPhaseFieldOn 3 Ω ψHat)
    (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hu : ContDiffOn ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ) (hΓ3 : ContDiff ℝ 3 (fun q ↦ Γ q ^ 2))
    {x : Space3} (hx : x ∈ Ω) :
    let v : Space3 → Space3 := fun y ↦ (1 / ψHat.2.1 y) • ψHat.1 y
    let T : Space3 → ℝ := fun y ↦
      tempFromU u (ψHat.2.1 y) (ψHat.2.2.2 y / ψHat.2.1 y) (ψHat.2.2.1 y / ψHat.2.1 y)
    let p : Space3 → ℝ := fun y ↦
      pressFromU u (ψHat.2.1 y) (ψHat.2.2.2 y / ψHat.2.1 y) (ψHat.2.2.1 y / ψHat.2.1 y)
    let c : Space3 → ℝ := fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y
    (cheHamiltonianField 1 lam_u lam_s Γ u ψHat).1 x =
      -(TauCeti.PDE.divVec (fun y ↦ ψHat.2.1 y • v y) x • v x +
        ψHat.2.1 x • fderiv ℝ v x (v x) +
        divTensor (fun y ↦ p y • ContinuousLinearMap.id ℝ Space3 +
          outerProd ((ψHat.2.1 y * chnsLamF lam_u lam_s (T y) * Γ (∇ c y)) •
            ∇ Γ (∇ c y)) (∇ c y)) x) := by
  intro v T p c
  have hψ2 := smoothPhaseFieldOn_of_le (by norm_num : (2 : ℕ∞ω) ≤ 3) hψ
  rcases (smoothPhaseFieldOn_iff 3 Ω ψHat).mp hψ with ⟨_, hρ_cd, hc_cd, _⟩
  have hρne : ∀ y ∈ Ω, ψHat.2.1 y ≠ 0 := fun y hy ↦ (hρ y hy).ne'
  have hU := hΩ.mem_nhds hx
  rcases contDiffOn_geHamiltonianDeriv_and_press hψ2 hρ hu with ⟨_, _, hT_cd2, hp_cd2⟩
  have hpd := (hp_cd2.contDiffAt hU).differentiableAt (by norm_num)
  have hgradc_d : DifferentiableAt ℝ (∇ c) x :=
    ((contDiffOn_gradient (k := 2) hΩ (hc_cd.div hρ_cd hρne)).contDiffAt hU).differentiableAt
      (by norm_num)
  have hlam_cd2 : ContDiffOn ℝ 2 (fun y ↦ chnsLamF lam_u lam_s (T y)) Ω :=
    ((contDiffOn_const (c := lam_u)).sub (hT_cd2.mul (contDiffOn_const (c := lam_s)))).congr
      fun _ _ ↦ by simp [T, chnsLamF_apply]
  let uF : Space3 → Space3 := fun y ↦
    (ψHat.2.1 y * chnsLamF lam_u lam_s (T y) * Γ (∇ c y)) • ∇ Γ (∇ c y)
  have huF_eq : uF = chnsCapFlux 1 1 Γ ψHat (fun y ↦ chnsLamF lam_u lam_s (T y)) :=
    funext fun y ↦ by
      simp only [uF, chnsCapFlux_apply, Real.rpow_one, mul_one]
      exact congr_arg (· • _) (by ring)
  have huF_d : DifferentiableAt ℝ uF x := huF_eq ▸ ((chnsCapFlux_contDiffOn (k := 2) (by norm_num)
    hΩ hρ_cd hc_cd hρ hΓ hΓ3 hlam_cd2).contDiffAt hU).differentiableAt (by norm_num)
  have hdiv_rhs := divTensor_smul_id_add_outerProd hpd huF_d hgradc_d
  rw [show fderiv ℝ (∇ c) x (uF x) = (ψHat.2.1 x * chnsLamF lam_u lam_s (T x)) •
      fderiv ℝ (∇ c) x (Γ (∇ c x) • ∇ Γ (∇ c x)) from by
    rw [show uF x = (ψHat.2.1 x * chnsLamF lam_u lam_s (T x)) • (Γ (∇ c x) • ∇ Γ (∇ c x)) by
      simp [uF, smul_smul], ContinuousLinearMap.map_smul]] at hdiv_rhs
  rw [che_momentum_decomp (a := 1) hΩ hψ hρ hu hΓ hΓ3 hx]
  dsimp only [v, T, p, c]
  rw [show (fun y ↦ p y • ContinuousLinearMap.id ℝ Space3 + outerProd ((ψHat.2.1 y *
        chnsLamF lam_u lam_s (T y) * Γ (∇ c y)) • ∇ Γ (∇ c y)) (∇ c y)) =
      fun y ↦ p y • ContinuousLinearMap.id ℝ Space3 + outerProd (uF y) (∇ c y) from rfl,
    hdiv_rhs,
    show (fun y ↦ (1 / 2 : ℝ) * ψHat.2.1 y ^ ((1 : ℝ) - 1) * chnsLamF lam_u lam_s (T y) *
        Γ (∇ c y) ^ 2) = fun y ↦ chnsLamF lam_u lam_s (T y) * ((1 / 2 : ℝ) * Γ (∇ c y) ^ 2)
      from funext fun y ↦ by simp only [sub_self, Real.rpow_zero, mul_one]; ring,
    gradient_chnsLamF_half_anisotropy_sq_eq hΩ hψ hρ hu hΓ hx, Real.rpow_one]
  congr 1; simp only [smul_add, smul_smul, huF_eq]
  rw [show ψHat.2.1 x * -(1 / 2 * lam_s * Γ (∇ c x) ^ 2) =
    -(ψHat.2.1 x / 2 * lam_s * Γ (∇ c x) ^ 2) by ring, neg_smul]; abel

/-- Ideal CHE velocity equation for `a = 1` (`\eqref{pvt1}`, `main.tex:1389`–`1392`):
`∂_t v = -v · ∇v - (1/ρ) ∇ · (p I + ρ λ_f Γ ξ ⊗ ∇c)`. -/
theorem che_velocity_one_eq {lam_u lam_s : ℝ} {Γ : Space3 → ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) {ψHat : PhaseSpace} (hψ : SmoothPhaseFieldOn 3 Ω ψHat)
    (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hu : ContDiffOn ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ) (hΓ3 : ContDiff ℝ 3 (fun q ↦ Γ q ^ 2))
    {x : Space3} (hx : x ∈ Ω) :
    let v : Space3 → Space3 := fun y ↦ (1 / ψHat.2.1 y) • ψHat.1 y
    let T : Space3 → ℝ := fun y ↦
      tempFromU u (ψHat.2.1 y) (ψHat.2.2.2 y / ψHat.2.1 y) (ψHat.2.2.1 y / ψHat.2.1 y)
    let p : Space3 → ℝ := fun y ↦
      pressFromU u (ψHat.2.1 y) (ψHat.2.2.2 y / ψHat.2.1 y) (ψHat.2.2.1 y / ψHat.2.1 y)
    let c : Space3 → ℝ := fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y
    cheVelocityField 1 lam_u lam_s Γ u ψHat x =
      -fderiv ℝ v x (v x) - (1 / ψHat.2.1 x) • divTensor (fun y ↦
        p y • ContinuousLinearMap.id ℝ Space3 +
          outerProd ((ψHat.2.1 y * chnsLamF lam_u lam_s (T y) * Γ (∇ c y)) •
            ∇ Γ (∇ c y)) (∇ c y)) x := by
  intro v T p c
  rw [cheVelocityField_apply, che_momentum_one_eq hΩ hψ hρ hu hΓ hΓ3 hx,
    cheHamiltonianField_snd_fst, geHamiltonianField_snd_fst]
  simp only [chnsCoordEquiv_apply, chnsChainRuleDeriv_apply, chnsHamiltonianDeriv_fst]
  set S := divTensor (fun y ↦ p y • ContinuousLinearMap.id ℝ Space3 +
    outerProd ((ψHat.2.1 y * chnsLamF lam_u lam_s (T y) * Γ (∇ c y)) • ∇ Γ (∇ c y)) (∇ c y)) x
  rw [show -(TauCeti.PDE.divVec (fun y ↦ ψHat.2.1 y • v y) x • v x + ψHat.2.1 x • fderiv ℝ v x (v x)
        + S) - (-TauCeti.PDE.divVec (fun y ↦ ψHat.2.1 y • v y) x) • v x =
      -(ψHat.2.1 x • fderiv ℝ v x (v x) + S) from by rw [neg_smul, sub_neg_eq_add]; abel,
    smul_neg, smul_add, smul_smul, one_div_mul_cancel (hρ x hx).ne', one_smul]; abel

/-- Ideal CHE mass continuity equation for general `a` (`\eqref{prt1}`, `\eqref{prt0}`). -/
theorem che_density_eq {a lam_u lam_s : ℝ} {Γ : Space3 → ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) {ψHat : PhaseSpace} (hψ : SmoothPhaseFieldOn 1 Ω ψHat)
    (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x) {x : Space3} (hx : x ∈ Ω) :
    let v : Space3 → Space3 := fun y ↦ (1 / ψHat.2.1 y) • ψHat.1 y
    (cheHamiltonianField a lam_u lam_s Γ u ψHat).2.1 x =
      -⟪v x, ∇ ψHat.2.1 x⟫ - ψHat.2.1 x * TauCeti.PDE.divVec v x := by
  intro v; rcases smoothPhaseFieldOn_one_differentiableAt hΩ hψ hx with ⟨hm, hdρ, _, _⟩
  have hdv : DifferentiableAt ℝ v x :=
    (diffAt_div (differentiableAt_const (1 : ℝ)) hdρ (hρ x hx).ne').smul hm
  rw [cheHamiltonianField_snd_fst, geHamiltonianField_snd_fst]
  simp only [chnsCoordEquiv_apply, chnsChainRuleDeriv_apply, chnsHamiltonianDeriv_fst]
  rw [TauCeti.PDE.divVec_smul_fun hdρ hdv, real_inner_comm]; ring

/-- Ideal CHE concentration equation for general `a` (`\eqref{pct1}`, `\eqref{pct0}`). -/
theorem che_conc_eq {a lam_u lam_s : ℝ} {Γ : Space3 → ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) {ψHat : PhaseSpace} (hψ : SmoothPhaseFieldOn 1 Ω ψHat)
    (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x) {x : Space3} (hx : x ∈ Ω) :
    let v : Space3 → Space3 := fun y ↦ (1 / ψHat.2.1 y) • ψHat.1 y
    (cheHamiltonianField a lam_u lam_s Γ u ψHat).2.2.1 x =
      -⟪v x, ∇ ψHat.2.2.1 x⟫ - ψHat.2.2.1 x * TauCeti.PDE.divVec v x := by
  intro v; rcases smoothPhaseFieldOn_one_differentiableAt hΩ hψ hx with ⟨hm, hdρ, hdc, _⟩
  have hdv : DifferentiableAt ℝ v x :=
    (diffAt_div (differentiableAt_const (1 : ℝ)) hdρ (hρ x hx).ne').smul hm
  rw [cheHamiltonianField_snd_snd_fst, geHamiltonianField_snd_snd_fst]
  simp only [chnsCoordEquiv_apply, chnsChainRuleDeriv_apply, chnsHamiltonianDeriv_fst]
  rw [TauCeti.PDE.divVec_smul_fun hdc hdv, real_inner_comm]; ring

/-- Ideal CHE total-entropy advection equation for general `a` (`\eqref{pst1}`, `\eqref{pst0}`). -/
theorem che_totalEntropy_eq {a lam_u lam_s : ℝ} {Γ : Space3 → ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) {ψHat : PhaseSpace} (hψ : SmoothPhaseFieldOn 2 Ω ψHat)
    (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x) (hΓ : IsAnisotropyFunction Γ) {x : Space3} (hx : x ∈ Ω) :
    let v : Space3 → Space3 := fun y ↦ (1 / ψHat.2.1 y) • ψHat.1 y
    let σTot : Space3 → ℝ := chnsTotalEntropyDensity a lam_s Γ ψHat
    cheTotalEntropyTimeDeriv a lam_s Γ ψHat (cheHamiltonianField a lam_u lam_s Γ u ψHat) x =
      -⟪v x, ∇ σTot x⟫ - σTot x * TauCeti.PDE.divVec v x := by
  intro v σTot
  rcases (smoothPhaseFieldOn_iff 2 Ω ψHat).mp hψ with ⟨hm_cd, hρ_cd, hc_cd, hσ_cd⟩
  have hρne : ∀ y ∈ Ω, ψHat.2.1 y ≠ 0 := fun y hy ↦ (hρ y hy).ne'
  have hU := hΩ.mem_nhds hx
  have hdv : DifferentiableAt ℝ v x := (diffAt_div (differentiableAt_const (1 : ℝ))
    ((hρ_cd.contDiffAt hU).differentiableAt (by norm_num)) (hρne x hx)).smul
    ((hm_cd.contDiffAt hU).differentiableAt (by norm_num))
  have hσTot_d : DifferentiableAt ℝ σTot x := ((((hσ_cd.of_le (by norm_num)).add
    (((((hρ_cd.of_le (by norm_num)).rpow_const_of_ne hρne (p := a)).div_const 2).mul
      (contDiffOn_const (c := lam_s))).mul ((((isAnisotropyFunction_iff Γ).mp hΓ |>.2.1).of_le
        (by norm_num : (1 : ℕ∞ω) ≤ 2)).contDiffOn.comp (contDiffOn_gradient (k := 1) hΩ
          (hc_cd.div hρ_cd hρne)) fun _ _ ↦ Set.mem_univ _))).contDiffAt hU).differentiableAt
    one_ne_zero).congr_of_eventuallyEq (Eventually.of_forall (chnsTotalEntropyDensity_apply a lam_s
      Γ ψHat))
  rw [cheTotalEntropyTimeDeriv_apply, cheHamiltonianField_def,
    chnsCoordPushforwardVariation_neg_inv, geHamiltonianField_snd_snd_snd]
  simp only [chnsCoordEquiv_apply, chnsChainRuleDeriv_apply, chnsHamiltonianDeriv_fst]
  have hfn : (fun y ↦ (ψHat.2.2.2 y + (ψHat.2.1 y ^ a / 2) * lam_s *
      Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y) ^ 2) • v y) = fun y ↦ σTot y • v y :=
    funext fun y ↦ by simp only [σTot, chnsTotalEntropyDensity_apply]
  rw [hfn, TauCeti.PDE.divVec_smul_fun hσTot_d hdv, real_inner_comm]; ring

/-- Specialization of `che_totalEntropy_eq` to `a = 1` (`\eqref{pst1}`, `main.tex:1400`–`1403`). -/
theorem che_totalEntropy_one_eq {lam_u lam_s : ℝ} {Γ : Space3 → ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) {ψHat : PhaseSpace} (hψ : SmoothPhaseFieldOn 2 Ω ψHat)
    (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x) (hΓ : IsAnisotropyFunction Γ) {x : Space3} (hx : x ∈ Ω) :
    let v : Space3 → Space3 := fun y ↦ (1 / ψHat.2.1 y) • ψHat.1 y
    let σTot : Space3 → ℝ := chnsTotalEntropyDensity 1 lam_s Γ ψHat
    cheTotalEntropyTimeDeriv 1 lam_s Γ ψHat (cheHamiltonianField 1 lam_u lam_s Γ u ψHat) x =
      -⟪v x, ∇ σTot x⟫ - σTot x * TauCeti.PDE.divVec v x :=
  che_totalEntropy_eq hΩ hψ hρ hΓ hx

/-- Bracket evolution of a smoothed total-entropy observable `∫_Ω φ σ^a_Total` (`\eqref{pst1}`,
`\eqref{pst0}`, `main.tex:1400`–`1406`). -/
theorem chnsPoissonBracket_totalEntropy_observable_eq {a lam_u lam_s : ℝ} {Γ : Space3 → ℝ}
    {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω) {ψHat : PhaseSpace}
    (hψ : SmoothPhaseFieldOn 3 Ω ψHat) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hu : ContDiffOn ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ) (hΓ3 : ContDiff ℝ 3 (fun q ↦ Γ q ^ 2))
    (he_int : IntegrableOn (fun x ↦
      energyDensity u (ψHat.1 x) (ψHat.2.1 x) (ψHat.2.2.1 x) (ψHat.2.2.2 x)) Ω volume)
    (hcap_int : IntegrableOn (chnsCapillaryDensity a lam_u Γ ψHat) Ω volume)
    {φ : Space3 → ℝ} (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cs : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ Ω) :
    let v : Space3 → Space3 := fun y ↦ (1 / ψHat.2.1 y) • ψHat.1 y
    let σTot : Space3 → ℝ := chnsTotalEntropyDensity a lam_s Γ ψHat
    chnsPoissonBracket a lam_s Γ Ω
        (fun ψ' ↦ ∫ y in Ω, φ y * chnsTotalEntropyDensity a lam_s Γ ψ' y)
        (chnsHamiltonian a lam_u Γ u Ω) ψHat =
      ∫ x in Ω, φ x * (-⟪v x, ∇ σTot x⟫ - σTot x * TauCeti.PDE.divVec v x) := by
  intro v σTot
  have hψ2 := smoothPhaseFieldOn_of_le (by norm_num : (2 : ℕ∞ω) ≤ 3) hψ
  let ξφ : PhaseSpace := (0, 0, 0, φ)
  have hξφ_test : IsTestVariation Ω ξφ := (isTestVariation_iff Ω ξφ).mpr
    ⟨contDiff_const, contDiff_const, contDiff_const, hφ_cd, HasCompactSupport.zero,
     HasCompactSupport.zero, HasCompactSupport.zero, hφ_cs,
     by rw [show ξφ.1 = 0 from rfl, tsupport_zero]; exact Set.empty_subset _,
     by rw [show ξφ.2.1 = 0 from rfl, tsupport_zero]; exact Set.empty_subset _,
     by rw [show ξφ.2.2.1 = 0 from rfl, tsupport_zero]; exact Set.empty_subset _, hφ_sub⟩
  have hξφ_cont : ContinuousPhaseFieldOn Ω ξφ := (continuousPhaseFieldOn_iff Ω ξφ).mpr
    ⟨continuousOn_const, continuousOn_const, continuousOn_const, hφ_cd.continuous.continuousOn⟩
  have hi (b : BoundedPhaseSpace) : IntegrableOn (fun x ↦ b.2.2.2 x * φ x) Ω volume :=
    ((b.2.2.2.continuous.mul hφ_cd.continuous).integrable_of_hasCompactSupport
      hφ_cs.mul_left).integrableOn
  let L : BoundedPhaseSpace →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun b ↦ ∫ x in Ω, b.2.2.2 x * φ x
      map_add' := fun b₁ b₂ ↦ by
        rw [← integral_add (hi b₁) (hi b₂)]
        exact setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by
          simp only [Prod.snd_add, FunLike.coe_add, Pi.add_apply]; ring
      map_smul' := fun c b ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by
          simp only [Prod.smul_snd, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring }
    (∫ x in Ω, ‖φ x‖) fun b ↦ by
      have hφn : IntegrableOn (fun x ↦ ‖φ x‖) Ω volume :=
        (hφ_cd.continuous.norm.integrable_of_hasCompactSupport hφ_cs.norm).integrableOn
      calc ‖∫ x in Ω, b.2.2.2 x * φ x‖
          ≤ ∫ x in Ω, ‖b.2.2.2 x * φ x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x in Ω, ‖b‖ * ‖φ x‖ := setIntegral_mono_on (hi b).norm (hφn.const_mul ‖b‖)
            hΩ.measurableSet fun x _ ↦ by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((b.2.2.2.norm_coe_le_norm x).trans
                ((norm_snd_le b.2.2).trans ((norm_snd_le b.2).trans (norm_snd_le b))))
                (norm_nonneg _)
        _ = (∫ x in Ω, ‖φ x‖) * ‖b‖ := by rw [integral_const_mul, mul_comm]
  have hF_fd : HasFDerivAt (fun b : BoundedPhaseSpace ↦
      l2Pairing Ω (chnsCoordEquiv a lam_s Γ ψHat + boundedToPhaseSpace b) ξφ) L 0 := by
    rw [show (fun b : BoundedPhaseSpace ↦
        l2Pairing Ω (chnsCoordEquiv a lam_s Γ ψHat + boundedToPhaseSpace b) ξφ) =
        fun b ↦ l2Pairing Ω (chnsCoordEquiv a lam_s Γ ψHat) ξφ + L b from funext fun b ↦ by
      rw [l2Pairing_add_left hΩ (continuousPhaseFieldOn_chnsCoordEquiv hΩ hψ2 hρ hΓ)
        (by rw [continuousPhaseFieldOn_iff, boundedToPhaseSpace_apply]
            exact ⟨b.1.continuous.continuousOn, b.2.1.continuous.continuousOn,
              b.2.2.1.continuous.continuousOn, b.2.2.2.continuous.continuousOn⟩) hξφ_test]
      congr 1; simp [l2Pairing_def, boundedToPhaseSpace_apply, ξφ, L]]
    exact L.hasFDerivAt.const_add _
  have hO_vd : HasVariationalDerivOn Ω
      (fun ψ' ↦ ∫ y in Ω, φ y * chnsTotalEntropyDensity a lam_s Γ ψ' y) ψHat
      (chnsPullbackDeriv a lam_s Γ ψHat ξφ) := by
    have hcomp := hasVariationalDerivOn_comp_chnsCoordEquiv (F := fun φ' ↦ l2Pairing Ω φ' ξφ)
      (a := a) (lam_s := lam_s) hΩ hψ2 hρ hξφ_cont ((hφ_cd.of_le (by simp)).contDiffOn) hΓ hF_fd
      fun b _ ↦ by
        simp only [L, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, l2Pairing_def,
          boundedToPhaseSpace_apply, ξφ, Pi.zero_apply, inner_zero_left, zero_mul, zero_add]
        exact congr_arg (fun f : Space3 → ℝ ↦ ∫ x in Ω, f x) (funext fun _ ↦ mul_comm _ _)
    rwa [show (fun ψ' ↦ l2Pairing Ω (chnsCoordEquiv a lam_s Γ ψ') ξφ) =
        fun ψ' ↦ ∫ y in Ω, φ y * chnsTotalEntropyDensity a lam_s Γ ψ' y from funext fun ψ' ↦ by
      simp only [l2Pairing_def, chnsCoordEquiv_apply, chnsTotalEntropyDensity_apply, ξφ,
        Pi.zero_apply, inner_zero_right, mul_zero, zero_add]
      exact congr_arg (fun f : Space3 → ℝ ↦ ∫ y in Ω, f y) (funext fun _ ↦ mul_comm _ _)] at hcomp
  rw [chnsPoissonBracket_eq_of_hasVariationalDerivOn hΩ hO_vd
      (hasVariationalDerivOn_chnsHamiltonian hΩ hψ2 hρ (hu.of_le (by norm_num)) hΓ he_int hcap_int),
    chnsBracketFromDerivs_eq_geBracketFromDerivs, chnsChainRuleDeriv_chnsPullbackDeriv,
    geBracketFromDerivs_eq_l2Pairing hΩ (smoothPhaseFieldOn_of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
      (smoothPhaseFieldOn_chnsCoordEquiv hΩ hψ hρ hΓ3))
      (smoothPhaseFieldOn_chnsChainRuleDeriv_chnsHamiltonianDeriv hΩ hψ hρ hu hΓ hΓ3) hξφ_test,
    l2Pairing_def]
  refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
  have hte := che_totalEntropy_eq (a := a) (lam_u := lam_u) (lam_s := lam_s) (u := u) hΩ hψ2 hρ hΓ
    hx
  rw [cheTotalEntropyTimeDeriv_apply, cheHamiltonianField_def,
    chnsCoordPushforwardVariation_neg_inv] at hte
  simp only [ξφ, Pi.zero_apply, inner_zero_right, mul_zero, zero_add]; rw [hte, mul_comm]

end

end Papers.arxiv_2402_11116
