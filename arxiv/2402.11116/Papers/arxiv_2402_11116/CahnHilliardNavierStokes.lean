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
public import Papers.arxiv_2402_11116.GibbsNavierStokesBalance

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# CHNS Pseudodifferential Operator, Dissipative Metric, 4-Bracket, and Integration by Parts

Section 3.3 (`\label{ssec:chns4MB}`, lines 1463–1510) of `arXiv:2402.11116v1` under standard Lean
axioms: the operator `ℒ^a_{c̃}` (`chnsChemOp`), dissipative metric `Σ` (`\eqref{SiSI3}`) and the
`main.tex:1477` bilinearity discrepancy (`not_chnsSigma_main_1477_bilinear`), the CHNS metriplectic
4-bracket `\eqref{4BDICHNS}` (`chnsFourBracket`) with symmetries and Kulkarni–Nomizu bridges, and
the dissipative field `chnsDissipativeField` with weak and compact smooth-domain IBP.

## Main declarations

- `Papers.arxiv_2402_11116.chnsChemOp`, `Papers.arxiv_2402_11116.chnsChemOp_smul`,
  `Papers.arxiv_2402_11116.chnsChemOp_add`,
  `Papers.arxiv_2402_11116.chnsChemOp_chnsHamiltonianDeriv_eq_grad_chemPot`,
  `Papers.arxiv_2402_11116.chnsChemOp_chnsEntropyDeriv_eq_zero`
- `Papers.arxiv_2402_11116.chnsDissipationSigma`,
  `Papers.arxiv_2402_11116.not_chnsSigma_main_1477_bilinear`
- `Papers.arxiv_2402_11116.chnsFourBracket`,
  `Papers.arxiv_2402_11116.chnsFourBracket_eq_fluidKNFourBracket`,
  `Papers.arxiv_2402_11116.chnsDissipativeField`,
  `Papers.arxiv_2402_11116.chnsFourBracketFromDerivs_eq_l2Pairing`,
  `Papers.arxiv_2402_11116.chnsFourBracketFromDerivs_eq_l2Pairing_of_isCompactSmoothDomain`

## Source correspondence

- `main.tex` (`arXiv:2402.11116v1`), `\label{ssec:chns4MB}`
  (lines 1463–1510): `\eqref{SiSI3}`, `\eqref{4BDICHNS}`, and `\mathcal{L}^a_{\tilde{c}}`.

## Formalization Notes

- `main.tex:1477` prints `+ \nabla \mathcal{L}^a_{\tilde{c}}(F) \cdot \Lambda_3 \cdot
  \mathcal{L}^a_{\tilde{c}}(F)` with repeated `F` and an extraneous `\nabla`; the symmetric
  bilinear term matching `\eqref{4BDICHNS}` is `\mathcal{L}^a_{\tilde{c}}(F) \cdot \Lambda_3
  \cdot \mathcal{L}^a_{\tilde{c}}(G)`, separated by `not_chnsSigma_main_1477_bilinear`.
-/

public section

namespace Papers.arxiv_2402_11116

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped ContDiff Gradient RealInnerProductSpace

noncomputable section

/-! ### Private Calculus and Linear Algebra Helpers -/

private lemma inner_clm_comm_of_adjoint_eq {A : Space3 →L[ℝ] Space3} (hA : A.adjoint = A)
    (u w : Space3) : ⟪u, A w⟫ = ⟪w, A u⟫ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, hA, real_inner_comm]

private lemma gradient_const_apply (c : ℝ) (x : Space3) : ∇ (fun _ : Space3 ↦ c) x = 0 :=
  ext_inner_right ℝ fun _ ↦ by rw [inner_gradient_left]; simp

private lemma divVec_sub_apply {F G : Space3 → Space3} {x : Space3}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    TauCeti.PDE.divVec (fun y ↦ F y - G y) x = TauCeti.PDE.divVec F x - TauCeti.PDE.divVec G x := by
  rw [show (fun y ↦ F y - G y) = fun y ↦ F y + (-G) y from funext fun y ↦ sub_eq_add_neg _ _,
    TauCeti.PDE.divVec_add hF hG.neg, show (-G) = fun y ↦ -G y from rfl, divVec_neg_fun,
    sub_eq_add_neg]

private lemma tensorFromGrad3_phaseGrad6_eq {ξ : PhaseSpace} {x : Space3}
    (hξ : DifferentiableAt ℝ ξ.1 x) : tensorFromGrad3 (phaseGrad6 ξ x) = fderiv ℝ ξ.1 x := by
  apply ContinuousLinearMap.ext; intro h
  conv_rhs => rw [← sum_stdBasis3_smul (fderiv ℝ ξ.1 x h)]
  rw [tensorFromGrad3_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpg : phaseGrad6 ξ x ⟨i.1, by omega⟩ = ∇ (fun y ↦ ξ.1 y i) x := by
    fin_cases i <;> simp [phaseGrad6_zero, phaseGrad6_one, phaseGrad6_two]
  have hf : HasFDerivAt (fun y ↦ innerSL ℝ (stdBasis3 i) (ξ.1 y))
      ((innerSL ℝ (stdBasis3 i)).comp (fderiv ℝ ξ.1 x)) x :=
    (innerSL ℝ (stdBasis3 i)).hasFDerivAt.comp x hξ.hasFDerivAt
  rw [hpg, inner_gradient_left, show (fun y ↦ ξ.1 y i) = fun y ↦ innerSL ℝ (stdBasis3 i) (ξ.1 y)
    from funext fun y ↦ by simp [inner_stdBasis3_left], hf.fderiv, comp_apply, innerSL_apply_apply,
    inner_stdBasis3_left]

private lemma contDiffOn_adjoint_clm {k : WithTop ℕ∞} {Ω : Set Space3}
    {T : Space3 → Space3 →L[ℝ] Space3} (hT : ContDiffOn ℝ k T Ω) :
    ContDiffOn ℝ k (fun y ↦ (T y).adjoint) Ω := by
  let adjCLM : (Space3 →L[ℝ] Space3) →L[ℝ] (Space3 →L[ℝ] Space3) :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  exact adjCLM.contDiff.comp_contDiffOn hT

private lemma chnsChainRuleDeriv_eqOn_of_eqOn {a lam_s : ℝ} {Γ : Space3 → ℝ} {Ω : Set Space3}
    (hΩ : IsOpen Ω) (ψHat : PhaseSpace) {ξ₁ ξ₂ : PhaseSpace}
    (hξ : ∀ x ∈ Ω, ξ₁.1 x = ξ₂.1 x ∧ ξ₁.2.1 x = ξ₂.2.1 x ∧
      ξ₁.2.2.1 x = ξ₂.2.2.1 x ∧ ξ₁.2.2.2 x = ξ₂.2.2.2 x) :
    ∀ x ∈ Ω, (chnsChainRuleDeriv a lam_s Γ ψHat ξ₁).1 x = (chnsChainRuleDeriv a lam_s Γ ψHat ξ₂).1 x
      ∧ (chnsChainRuleDeriv a lam_s Γ ψHat ξ₁).2.1 x = (chnsChainRuleDeriv a lam_s Γ ψHat ξ₂).2.1 x
      ∧ (chnsChainRuleDeriv a lam_s Γ ψHat ξ₁).2.2.1 x =
          (chnsChainRuleDeriv a lam_s Γ ψHat ξ₂).2.2.1 x
      ∧ (chnsChainRuleDeriv a lam_s Γ ψHat ξ₁).2.2.2 x =
          (chnsChainRuleDeriv a lam_s Γ ψHat ξ₂).2.2.2 x := fun x hx ↦ by
  have hdiv := divVec_congr_eventuallyEq3 (F₁ := chnsCapFlux a lam_s Γ ψHat ξ₁.2.2.2)
    (F₂ := chnsCapFlux a lam_s Γ ψHat ξ₂.2.2.2) (eventually_of_mem (hΩ.mem_nhds hx)
      fun y hy ↦ by simp only [chnsCapFlux_apply, (hξ y hy).2.2.2])
  rcases hξ x hx with ⟨e1, e2, e3, e4⟩
  simp only [chnsChainRuleDeriv_eq_flux]; exact ⟨e1, by rw [e2, e4, hdiv], by rw [e3, hdiv], e4⟩

/-! ### 1. Pseudodifferential Operator `ℒ^a_{c̃}` (`main.tex:1482`) -/

/-- Pseudodifferential concentration operator
`ℒ^a_{c̃}(F) = ∇(F_{c̃} + (1 / ρ) ∇ · (ρ^a λ_s Γ ξ F_{σ^a}))` (`main.tex:1482`). -/
def chnsChemOp (a lam_s : ℝ) (Γ : Space3 → ℝ) (ψHat ξF : PhaseSpace) (x : Space3) : Space3 :=
  ∇ (fun y ↦ ξF.2.2.1 y + (1 / ψHat.2.1 y) *
    TauCeti.PDE.divVec (chnsCapFlux a lam_s Γ ψHat ξF.2.2.2) y) x

theorem chnsChemOp_def (a lam_s : ℝ) (Γ : Space3 → ℝ) (ψHat ξF : PhaseSpace) :
    chnsChemOp a lam_s Γ ψHat ξF = fun x ↦ ∇ (fun y ↦ ξF.2.2.1 y + (1 / ψHat.2.1 y) *
      TauCeti.PDE.divVec (chnsCapFlux a lam_s Γ ψHat ξF.2.2.2) y) x := by rfl

@[simp, grind =]
theorem chnsChemOp_apply (a lam_s : ℝ) (Γ : Space3 → ℝ) (ψHat ξF : PhaseSpace) (x : Space3) :
    chnsChemOp a lam_s Γ ψHat ξF x = ∇ (fun y ↦ ξF.2.2.1 y + (1 / ψHat.2.1 y) *
      TauCeti.PDE.divVec (chnsCapFlux a lam_s Γ ψHat ξF.2.2.2) y) x := by rfl

/-- Exact identification `ℒ^a_{c̃}(ξF) = ∇ (chnsChainRuleDeriv a λ_s Γ ψ̂ ξF)_{c̃}`. -/
theorem chnsChemOp_eq_grad_chainRuleDeriv (a lam_s : ℝ) (Γ : Space3 → ℝ)
    (ψHat ξF : PhaseSpace) (x : Space3) :
    chnsChemOp a lam_s Γ ψHat ξF x = ∇ (chnsChainRuleDeriv a lam_s Γ ψHat ξF).2.2.1 x := by
  rw [chnsChemOp_apply, chnsChainRuleDeriv_eq_flux]

/-- Scalar homogeneity `ℒ^a_{c̃}(c • ξF) = c • ℒ^a_{c̃}(ξF)` on open `Ω`. -/
theorem chnsChemOp_smul {a lam_s : ℝ} {Γ : Space3 → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω)
    (c : ℝ) {ψHat ξF : PhaseSpace} {x : Space3} (hx : x ∈ Ω) (hψ : SmoothPhaseFieldOn 2 Ω ψHat)
    (hρ : ∀ y ∈ Ω, 0 < ψHat.2.1 y) (hΓ : IsAnisotropyFunction Γ) (hξ4 : ContDiffOn ℝ 1 ξF.2.2.2 Ω) :
    chnsChemOp a lam_s Γ ψHat (c • ξF) x = c • chnsChemOp a lam_s Γ ψHat ξF x := by
  rcases (smoothPhaseFieldOn_iff 2 Ω ψHat).mp hψ with ⟨_, hρ_cd, hc_cd, _⟩
  have hF := chnsCapFlux_contDiffOn (k := 1) (a := a) (lam_s := lam_s) (by norm_num) hΩ hρ_cd
    hc_cd hρ hΓ ((isAnisotropyFunction_iff Γ).mp hΓ |>.2.1) hξ4
  have hfc : chnsCapFlux a lam_s Γ ψHat (c • ξF).2.2.2 =
      fun y ↦ c • chnsCapFlux a lam_s Γ ψHat ξF.2.2.2 y := funext fun y ↦ by
    simp only [chnsCapFlux_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, smul_smul]
    exact congr_arg (· • _) (by ring)
  rw [chnsChemOp_eq_grad_chainRuleDeriv, chnsChemOp_eq_grad_chainRuleDeriv, ← gradient_const_smul]
  refine gradient_congr_eventuallyEq (eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦ ?_)
  have hdiv := (congr_arg (fun F ↦ TauCeti.PDE.divVec F y) hfc).trans
    (divVec_const_smul_apply c ((hF.contDiffAt (hΩ.mem_nhds hy)).differentiableAt one_ne_zero))
  simp only [Pi.smul_apply, smul_eq_mul, chnsChainRuleDeriv_eq_flux]
  rw [hdiv]; simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring

/-- Additivity `ℒ^a_{c̃}(ξF + ξG) = ℒ^a_{c̃}(ξF) + ℒ^a_{c̃}(ξG)` on open `Ω`. -/
theorem chnsChemOp_add {a lam_s : ℝ} {Γ : Space3 → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω)
    {ψHat ξF ξG : PhaseSpace} {x : Space3} (hx : x ∈ Ω) (hψ : SmoothPhaseFieldOn 2 Ω ψHat)
    (hρ : ∀ y ∈ Ω, 0 < ψHat.2.1 y) (hΓ : IsAnisotropyFunction Γ)
    (hξF4 : ContDiffOn ℝ 1 ξF.2.2.2 Ω) (hξG4 : ContDiffOn ℝ 1 ξG.2.2.2 Ω)
    (hdiffF : DifferentiableAt ℝ (chnsChainRuleDeriv a lam_s Γ ψHat ξF).2.2.1 x)
    (hdiffG : DifferentiableAt ℝ (chnsChainRuleDeriv a lam_s Γ ψHat ξG).2.2.1 x) :
    chnsChemOp a lam_s Γ ψHat (ξF + ξG) x =
      chnsChemOp a lam_s Γ ψHat ξF x + chnsChemOp a lam_s Γ ψHat ξG x := by
  rcases (smoothPhaseFieldOn_iff 2 Ω ψHat).mp hψ with ⟨_, hρ_cd, hc_cd, _⟩
  have hΓ_sq := (isAnisotropyFunction_iff Γ).mp hΓ |>.2.1
  have hF := chnsCapFlux_contDiffOn (k := 1) (a := a) (lam_s := lam_s) (by norm_num) hΩ hρ_cd
    hc_cd hρ hΓ hΓ_sq hξF4
  have hG := chnsCapFlux_contDiffOn (k := 1) (a := a) (lam_s := lam_s) (by norm_num) hΩ hρ_cd
    hc_cd hρ hΓ hΓ_sq hξG4
  have hfc : chnsCapFlux a lam_s Γ ψHat (ξF + ξG).2.2.2 = fun y ↦
      chnsCapFlux a lam_s Γ ψHat ξF.2.2.2 y + chnsCapFlux a lam_s Γ ψHat ξG.2.2.2 y :=
    funext fun y ↦ by
      simp only [chnsCapFlux_apply, Prod.snd_add, Pi.add_apply, ← add_smul]
      exact congr_arg (· • _) (by ring)
  rw [chnsChemOp_eq_grad_chainRuleDeriv, chnsChemOp_eq_grad_chainRuleDeriv,
    chnsChemOp_eq_grad_chainRuleDeriv, ← gradient_add_of_diff hdiffF hdiffG]
  refine gradient_congr_eventuallyEq (eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦ ?_)
  have hdiv := (congr_arg (fun F ↦ TauCeti.PDE.divVec F y) hfc).trans
    (TauCeti.PDE.divVec_add ((hF.contDiffAt (hΩ.mem_nhds hy)).differentiableAt one_ne_zero)
      ((hG.contDiffAt (hΩ.mem_nhds hy)).differentiableAt one_ne_zero))
  simp only [Pi.add_apply, chnsChainRuleDeriv_eq_flux]
  rw [hdiv]; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring

/-- On open `Ω`, `(chnsChainRuleDeriv a λ_s Γ ψ̂ (δH^a / δψ̂))_{c̃} = μ^a_Γ` with
`λ_f(T) = λ_u - T λ_s`. -/
theorem chnsChainRuleDeriv_chnsHamiltonianDeriv_snd_snd_fst {a lam_u lam_s : ℝ} {Γ : Space3 → ℝ}
    {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω) {ψHat : PhaseSpace}
    (hψ : SmoothPhaseFieldOn 2 Ω ψHat) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hu : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ) :
    ∀ y ∈ Ω, (chnsChainRuleDeriv a lam_s Γ ψHat (chnsHamiltonianDeriv a lam_u Γ u ψHat)).2.2.1 y =
      chnsChemPot a Γ (chnsLamF lam_u lam_s)
        (chnsHamiltonianDeriv a lam_u Γ u ψHat).2.2.2 u ψHat y := by
  rcases (smoothPhaseFieldOn_iff 2 Ω ψHat).mp hψ with ⟨_, hρ_cd, hc_cd, _⟩
  have hΓ_sq := (isAnisotropyFunction_iff Γ).mp hΓ |>.2.1
  have hT_cd : ContDiffOn ℝ 1 (chnsHamiltonianDeriv a lam_u Γ u ψHat).2.2.2 Ω :=
    ((smoothPhaseFieldOn_iff 1 Ω _).mp (smoothPhaseFieldOn_geHamiltonianDeriv
      (smoothPhaseFieldOn_of_le (by norm_num) hψ) hρ hu)).2.2.2.congr fun x _ ↦ by
      rw [chnsHamiltonianDeriv_snd_snd_snd, geHamiltonianDeriv_snd_snd_snd]
  have hFu := chnsCapFlux_contDiffOn (k := 1) (a := a) (lam_s := lam_u) (by norm_num) hΩ hρ_cd
    hc_cd hρ hΓ hΓ_sq (contDiffOn_const (c := (1 : ℝ)))
  have hFs := chnsCapFlux_contDiffOn (k := 1) (a := a) (lam_s := lam_s) (by norm_num) hΩ hρ_cd
    hc_cd hρ hΓ hΓ_sq hT_cd
  have hflux_sub : (fun z ↦ (ψHat.2.1 z ^ a *
      chnsLamF lam_u lam_s ((chnsHamiltonianDeriv a lam_u Γ u ψHat).2.2.2 z) *
      Γ (∇ (fun w ↦ ψHat.2.2.1 w / ψHat.2.1 w) z)) •
      ∇ Γ (∇ (fun w ↦ ψHat.2.2.1 w / ψHat.2.1 w) z)) = fun z ↦ chnsCapFlux a lam_u Γ ψHat 1 z -
        chnsCapFlux a lam_s Γ ψHat (chnsHamiltonianDeriv a lam_u Γ u ψHat).2.2.2 z :=
    funext fun z ↦ by
      simp only [chnsCapFlux_apply, chnsLamF_apply, Pi.one_apply, ← sub_smul]
      exact congr_arg (· • _) (by ring)
  intro y hy
  have hdiv := (congr_arg (fun F ↦ TauCeti.PDE.divVec F y) hflux_sub).trans
    (divVec_sub_apply ((hFu.contDiffAt (hΩ.mem_nhds hy)).differentiableAt one_ne_zero)
      ((hFs.contDiffAt (hΩ.mem_nhds hy)).differentiableAt one_ne_zero))
  have hF1 : (fun z ↦ (ψHat.2.1 z ^ a * lam_u * Γ (∇ (fun w ↦ ψHat.2.2.1 w / ψHat.2.1 w) z)) •
      ∇ Γ (∇ (fun w ↦ ψHat.2.2.1 w / ψHat.2.1 w) z)) = chnsCapFlux a lam_u Γ ψHat 1 :=
    funext fun z ↦ by simp [chnsCapFlux_apply]
  rw [chnsChainRuleDeriv_eq_flux, chnsChemPot_apply, hdiv]; dsimp only
  rw [chnsHamiltonianDeriv_snd_snd_fst_eq_chnsChemPot, chnsChemPot_apply, hF1]; ring

/-- Hamiltonian evaluation `ℒ^a_{c̃}(H^a) = ∇ μ^a_Γ` on open `Ω` (`main.tex:1508`). -/
theorem chnsChemOp_chnsHamiltonianDeriv_eq_grad_chemPot {a lam_u lam_s : ℝ} {Γ : Space3 → ℝ}
    {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω) {ψHat : PhaseSpace}
    (hψ : SmoothPhaseFieldOn 2 Ω ψHat) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hu : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ) {x : Space3} (hx : x ∈ Ω) :
    chnsChemOp a lam_s Γ ψHat (chnsHamiltonianDeriv a lam_u Γ u ψHat) x =
      ∇ (chnsChemPot a Γ (chnsLamF lam_u lam_s)
        (chnsHamiltonianDeriv a lam_u Γ u ψHat).2.2.2 u ψHat) x := by
  rw [chnsChemOp_eq_grad_chainRuleDeriv]
  exact gradient_congr_eventuallyEq (eventually_of_mem (hΩ.mem_nhds hx)
    (chnsChainRuleDeriv_chnsHamiltonianDeriv_snd_snd_fst hΩ hψ hρ hu hΓ))

/-- Entropy nullity `ℒ^a_{c̃}(S^a) = 0` (`main.tex:1509`). -/
theorem chnsChemOp_chnsEntropyDeriv_eq_zero (a lam_s : ℝ) (Γ : Space3 → ℝ)
    (ψHat : PhaseSpace) (x : Space3) :
    chnsChemOp a lam_s Γ ψHat (chnsEntropyDeriv a lam_s Γ ψHat) x = 0 := by
  rw [chnsChemOp_eq_grad_chainRuleDeriv, chnsChainRuleDeriv_chnsEntropyDeriv]
  exact gradient_const_apply 0 x

/-! ### 2. Dissipative Metric `Σ` (`\eqref{SiSI3}`) and `main.tex:1477` Discrepancy -/

/-- Pointwise CHNS dissipative bilinear form `Σ(dF, dG)` (`\eqref{SiSI3}`, corrected to the
symmetric bilinear concentration pairing matching `\eqref{4BDICHNS}`). -/
def chnsDissipationSigma (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    (T : Space3 → ℝ) (a lam_s : ℝ) (Γ : Space3 → ℝ) (ψHat : PhaseSpace) (x : Space3)
    (ξF ξG : PhaseSpace) : ℝ :=
  (1 / T x) * (frobeniusInner (fderiv ℝ ξF.1 x) (viscousStress (η x) (ζ x) (fderiv ℝ ξG.1 x)) +
    (1 / T x) * ⟪∇ ξF.2.2.2 x, κ x (∇ ξG.2.2.2 x)⟫ +
    ⟪chnsChemOp a lam_s Γ ψHat ξF x, D x (chnsChemOp a lam_s Γ ψHat ξG x)⟫)

@[simp, grind =]
theorem chnsDissipationSigma_apply (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    (T : Space3 → ℝ) (a lam_s : ℝ) (Γ : Space3 → ℝ) (ψHat : PhaseSpace) (x : Space3)
    (ξF ξG : PhaseSpace) : chnsDissipationSigma η ζ κ D T a lam_s Γ ψHat x ξF ξG =
      (1 / T x) * (frobeniusInner (fderiv ℝ ξF.1 x) (viscousStress (η x) (ζ x) (fderiv ℝ ξG.1 x)) +
        (1 / T x) * ⟪∇ ξF.2.2.2 x, κ x (∇ ξG.2.2.2 x)⟫ +
        ⟪chnsChemOp a lam_s Γ ψHat ξF x, D x (chnsChemOp a lam_s Γ ψHat ξG x)⟫) := by rfl

/-- Pullback equivalence between `chnsDissipationSigma` and `gnsDissipationMetricForm`. -/
theorem chnsDissipationSigma_eq_gnsDissipationMetricForm (η ζ : Space3 → ℝ)
    (κ D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ) (a lam_s : ℝ) (Γ : Space3 → ℝ)
    (ψHat : PhaseSpace) {x : Space3} {ξF ξG : PhaseSpace}
    (hF : DifferentiableAt ℝ ξF.1 x) (hG : DifferentiableAt ℝ ξG.1 x) :
    chnsDissipationSigma η ζ κ D T a lam_s Γ ψHat x ξF ξG = gnsDissipationMetricForm η ζ κ D T x
      (phaseGrad6 (chnsChainRuleDeriv a lam_s Γ ψHat ξF) x)
      (phaseGrad6 (chnsChainRuleDeriv a lam_s Γ ψHat ξG) x) := by
  have h1 (ξ : PhaseSpace) : (chnsChainRuleDeriv a lam_s Γ ψHat ξ).1 = ξ.1 := by
    rw [chnsChainRuleDeriv_apply]
  have h4 (ξ : PhaseSpace) : (chnsChainRuleDeriv a lam_s Γ ψHat ξ).2.2.2 = ξ.2.2.2 := by
    rw [chnsChainRuleDeriv_apply]
  rw [chnsDissipationSigma_apply, gnsDissipationMetricForm_apply,
    tensorFromGrad3_phaseGrad6_eq ((h1 ξF).symm ▸ hF),
    tensorFromGrad3_phaseGrad6_eq ((h1 ξG).symm ▸ hG), phaseGrad6_four, phaseGrad6_five,
    phaseGrad6_four, phaseGrad6_five, chnsChemOp_eq_grad_chainRuleDeriv,
    chnsChemOp_eq_grad_chainRuleDeriv, h1, h1, h4, h4]

/-- Symmetry of `chnsDissipationSigma` for self-adjoint `κ x` and `D x`. -/
theorem chnsDissipationSigma_symm (η ζ : Space3 → ℝ) {κ D : Space3 → Space3 →L[ℝ] Space3}
    (T : Space3 → ℝ) (a lam_s : ℝ) (Γ : Space3 → ℝ) (ψHat : PhaseSpace) {x : Space3}
    (hκ : (κ x).adjoint = κ x) (hD : (D x).adjoint = D x) (ξF ξG : PhaseSpace) :
    chnsDissipationSigma η ζ κ D T a lam_s Γ ψHat x ξF ξG =
      chnsDissipationSigma η ζ κ D T a lam_s Γ ψHat x ξG ξF := by
  simp only [chnsDissipationSigma_apply, frobeniusInner_viscousStress_comm,
    inner_clm_comm_of_adjoint_eq hκ, inner_clm_comm_of_adjoint_eq hD]

/-- Diagonal nonnegativity `0 ≤ chnsDissipationSigma ... ξF ξF`. -/
theorem chnsDissipationSigma_self_nonneg {η ζ : Space3 → ℝ}
    {κ D : Space3 → Space3 →L[ℝ] Space3} {T : Space3 → ℝ} (a lam_s : ℝ) (Γ : Space3 → ℝ)
    (ψHat : PhaseSpace) {x : Space3} (hT : 0 < T x) (hη : 0 ≤ η x) (hζ : 0 ≤ ζ x)
    (hκ : ∀ u, 0 ≤ ⟪u, κ x u⟫) (hD : ∀ u, 0 ≤ ⟪u, D x u⟫) (ξF : PhaseSpace) :
    0 ≤ chnsDissipationSigma η ζ κ D T a lam_s Γ ψHat x ξF ξF :=
  mul_nonneg (one_div_nonneg.mpr hT.le) (add_nonneg (add_nonneg
    (frobeniusInner_viscousStress_nonneg hη hζ _)
    (mul_nonneg (one_div_nonneg.mpr hT.le) (hκ _))) (hD _))

/-- Source discrepancy in `\eqref{SiSI3}` (`main.tex:1477`): the printed `F`-only concentration
term `ℒ^a_{c̃}(F) · D · ℒ^a_{c̃}(F)` disagrees with the true symmetric bilinear term
`ℒ^a_{c̃}(F) · D · ℒ^a_{c̃}(G)` matching `\eqref{4BDICHNS}` (evaluating to `1 ≠ 0` at `ξG = 0`). -/
theorem not_chnsSigma_main_1477_bilinear :
    let ψHat : PhaseSpace := (0, fun _ ↦ 1, 0, 0)
    let ξF : PhaseSpace := (0, 0, fun y ↦ y 0, 0); let ξG : PhaseSpace := 0
    let Γ : Space3 → ℝ := fun p ↦ ‖p‖
    let D : Space3 → Space3 →L[ℝ] Space3 := fun _ ↦ ContinuousLinearMap.id ℝ Space3
    IsAnisotropyFunction Γ ∧ (∀ y : Space3, 0 < ψHat.2.1 y) ∧
      ⟪chnsChemOp 1 1 Γ ψHat ξF 0, D 0 (chnsChemOp 1 1 Γ ψHat ξF 0)⟫ = 1 ∧
      ⟪chnsChemOp 1 1 Γ ψHat ξF 0, D 0 (chnsChemOp 1 1 Γ ψHat ξG 0)⟫ = 0 ∧
      ⟪chnsChemOp 1 1 Γ ψHat ξF 0, D 0 (chnsChemOp 1 1 Γ ψHat ξF 0)⟫ ≠
        ⟪chnsChemOp 1 1 Γ ψHat ξF 0, D 0 (chnsChemOp 1 1 Γ ψHat ξG 0)⟫ := by
  intro ψHat ξF ξG Γ D
  have hdiv0 : ∀ y : Space3, TauCeti.PDE.divVec (0 : Space3 → Space3) y = 0 := fun y ↦ by
    rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin 3) ℝ)]; simp
  have hLF : chnsChemOp 1 1 Γ ψHat ξF 0 = stdBasis3 0 := by
    rw [chnsChemOp_apply, show chnsCapFlux 1 1 Γ ψHat ξF.2.2.2 = 0 from funext fun y ↦ by
      simp [chnsCapFlux_apply, ξF], show (fun y ↦ ξF.2.2.1 y + (1 / ψHat.2.1 y) *
        TauCeti.PDE.divVec (0 : Space3 → Space3) y) = fun y ↦ ⟪stdBasis3 0, y⟫ from
        funext fun y ↦ by simp [ξF, hdiv0 y, inner_stdBasis3_left]]
    exact ext_inner_right ℝ fun w ↦ by
      rw [inner_gradient_left]
      change (fderiv ℝ ⇑(innerSL ℝ (stdBasis3 0)) 0) w = ⟪stdBasis3 0, w⟫
      rw [ContinuousLinearMap.fderiv, innerSL_apply_apply]
  have hLG : chnsChemOp 1 1 Γ ψHat ξG 0 = 0 := by
    rw [chnsChemOp_apply, show chnsCapFlux 1 1 Γ ψHat ξG.2.2.2 = 0 from funext fun y ↦ by
      simp [chnsCapFlux_apply, ξG], show (fun y ↦ ξG.2.2.1 y + (1 / ψHat.2.1 y) *
        TauCeti.PDE.divVec (0 : Space3 → Space3) y) = fun _ ↦ (0 : ℝ) from
        funext fun y ↦ by simp [ξG, hdiv0 y]]
    exact gradient_const_apply 0 0
  have h1 : ⟪chnsChemOp 1 1 Γ ψHat ξF 0, D 0 (chnsChemOp 1 1 Γ ψHat ξF 0)⟫ = 1 := by
    rw [hLF]; dsimp only [D]
    rw [ContinuousLinearMap.id_apply, inner_stdBasis3_left, stdBasis3_apply]; simp
  have h0 : ⟪chnsChemOp 1 1 Γ ψHat ξF 0, D 0 (chnsChemOp 1 1 Γ ψHat ξG 0)⟫ = 0 := by
    rw [hLG]; simp [D]
  exact ⟨isAnisotropyFunction_norm, fun _ ↦ one_pos, h1, h0, by rw [h1, h0]; exact one_ne_zero⟩

/-! ### 3. CHNS Metriplectic 4-Bracket (`\eqref{4BDICHNS}`), Symmetries, and IBP -/

/-- Pointwise integrand density of the CHNS metriplectic 4-bracket (`\eqref{4BDICHNS}`). -/
def chnsFourBracketDensity (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    (T : Space3 → ℝ) (a lam_s : ℝ) (Γ : Space3 → ℝ) (ψHat : PhaseSpace) (x : Space3)
    (ξF ξK ξG ξN : PhaseSpace) : ℝ :=
  (1 / T x) * (frobeniusInner (ξK.2.2.2 x • fderiv ℝ ξF.1 x - ξF.2.2.2 x • fderiv ℝ ξK.1 x)
      (viscousStress (η x) (ζ x) (ξN.2.2.2 x • fderiv ℝ ξG.1 x - ξG.2.2.2 x • fderiv ℝ ξN.1 x)) +
    (1 / T x) * ⟪ξK.2.2.2 x • ∇ ξF.2.2.2 x - ξF.2.2.2 x • ∇ ξK.2.2.2 x,
      κ x (ξN.2.2.2 x • ∇ ξG.2.2.2 x - ξG.2.2.2 x • ∇ ξN.2.2.2 x)⟫ +
    ⟪ξK.2.2.2 x • chnsChemOp a lam_s Γ ψHat ξF x - ξF.2.2.2 x • chnsChemOp a lam_s Γ ψHat ξK x,
      D x (ξN.2.2.2 x • chnsChemOp a lam_s Γ ψHat ξG x -
        ξG.2.2.2 x • chnsChemOp a lam_s Γ ψHat ξN x)⟫)

theorem chnsFourBracketDensity_def (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    (T : Space3 → ℝ) (a lam_s : ℝ) (Γ : Space3 → ℝ) (ψHat : PhaseSpace) (x : Space3)
    (ξF ξK ξG ξN : PhaseSpace) :
    chnsFourBracketDensity η ζ κ D T a lam_s Γ ψHat x ξF ξK ξG ξN =
      (1 / T x) * (frobeniusInner (ξK.2.2.2 x • fderiv ℝ ξF.1 x - ξF.2.2.2 x • fderiv ℝ ξK.1 x)
          (viscousStress (η x) (ζ x)
            (ξN.2.2.2 x • fderiv ℝ ξG.1 x - ξG.2.2.2 x • fderiv ℝ ξN.1 x)) +
        (1 / T x) * ⟪ξK.2.2.2 x • ∇ ξF.2.2.2 x - ξF.2.2.2 x • ∇ ξK.2.2.2 x,
          κ x (ξN.2.2.2 x • ∇ ξG.2.2.2 x - ξG.2.2.2 x • ∇ ξN.2.2.2 x)⟫ +
        ⟪ξK.2.2.2 x • chnsChemOp a lam_s Γ ψHat ξF x - ξF.2.2.2 x • chnsChemOp a lam_s Γ ψHat ξK x,
          D x (ξN.2.2.2 x • chnsChemOp a lam_s Γ ψHat ξG x -
            ξG.2.2.2 x • chnsChemOp a lam_s Γ ψHat ξN x)⟫) := by rfl

/-- Unconditional pointwise equality between `chnsFourBracketDensity` and `gnsFourBracketDensity`
evaluated on `chnsChainRuleDeriv`. -/
theorem chnsFourBracketDensity_eq_gns (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    (T : Space3 → ℝ) (a lam_s : ℝ) (Γ : Space3 → ℝ) (ψHat : PhaseSpace) (x : Space3)
    (ξF ξK ξG ξN : PhaseSpace) :
    chnsFourBracketDensity η ζ κ D T a lam_s Γ ψHat x ξF ξK ξG ξN =
      gnsFourBracketDensity η ζ κ D T x
        (chnsChainRuleDeriv a lam_s Γ ψHat ξF) (chnsChainRuleDeriv a lam_s Γ ψHat ξK)
        (chnsChainRuleDeriv a lam_s Γ ψHat ξG) (chnsChainRuleDeriv a lam_s Γ ψHat ξN) := by
  have h1 (ξ : PhaseSpace) : (chnsChainRuleDeriv a lam_s Γ ψHat ξ).1 = ξ.1 := by
    rw [chnsChainRuleDeriv_apply]
  have h4 (ξ : PhaseSpace) : (chnsChainRuleDeriv a lam_s Γ ψHat ξ).2.2.2 = ξ.2.2.2 := by
    rw [chnsChainRuleDeriv_apply]
  rw [chnsFourBracketDensity_def, gnsFourBracketDensity_def]
  simp only [chnsChemOp_eq_grad_chainRuleDeriv, h1, h4]

/-- CHNS metriplectic 4-bracket evaluated on four variational derivative fields. -/
def chnsFourBracketFromDerivs (Ω : Set Space3) (η ζ : Space3 → ℝ)
    (κ D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ) (a lam_s : ℝ) (Γ : Space3 → ℝ)
    (ψHat ξF ξK ξG ξN : PhaseSpace) : ℝ :=
  ∫ x in Ω, chnsFourBracketDensity η ζ κ D T a lam_s Γ ψHat x ξF ξK ξG ξN

theorem chnsFourBracketFromDerivs_def (Ω : Set Space3) (η ζ : Space3 → ℝ)
    (κ D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ) (a lam_s : ℝ) (Γ : Space3 → ℝ)
    (ψHat ξF ξK ξG ξN : PhaseSpace) :
    chnsFourBracketFromDerivs Ω η ζ κ D T a lam_s Γ ψHat ξF ξK ξG ξN =
      ∫ x in Ω, chnsFourBracketDensity η ζ κ D T a lam_s Γ ψHat x ξF ξK ξG ξN := by rfl

/-- Integral rewrite of `chnsFourBracketFromDerivs` as `gnsFourBracketFromDerivs`. -/
theorem chnsFourBracketFromDerivs_eq_gns (Ω : Set Space3) (η ζ : Space3 → ℝ)
    (κ D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ) (a lam_s : ℝ) (Γ : Space3 → ℝ)
    (ψHat ξF ξK ξG ξN : PhaseSpace) :
    chnsFourBracketFromDerivs Ω η ζ κ D T a lam_s Γ ψHat ξF ξK ξG ξN =
      gnsFourBracketFromDerivs Ω η ζ κ D T
        (chnsChainRuleDeriv a lam_s Γ ψHat ξF) (chnsChainRuleDeriv a lam_s Γ ψHat ξK)
        (chnsChainRuleDeriv a lam_s Γ ψHat ξG) (chnsChainRuleDeriv a lam_s Γ ψHat ξN) := by
  rw [chnsFourBracketFromDerivs_def, gnsFourBracketFromDerivs_def]
  exact congr_arg (fun f : Space3 → ℝ ↦ ∫ x in Ω, f x)
    (funext fun x ↦ chnsFourBracketDensity_eq_gns η ζ κ D T a lam_s Γ ψHat x ξF ξK ξG ξN)

/-- CHNS metriplectic 4-bracket `(F, K; G, N)^a` (`\eqref{4BDICHNS}`). -/
def chnsFourBracket (Ω : Set Space3) (η ζ : Space3 → ℝ)
    (κ D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ) (a lam_s : ℝ) (Γ : Space3 → ℝ)
    (F K G N : PhaseSpace → ℝ) (ψHat : PhaseSpace) : ℝ :=
  chnsFourBracketFromDerivs Ω η ζ κ D T a lam_s Γ ψHat (variationalDeriv Ω F ψHat)
    (variationalDeriv Ω K ψHat) (variationalDeriv Ω G ψHat) (variationalDeriv Ω N ψHat)

theorem chnsFourBracket_def (Ω : Set Space3) (η ζ : Space3 → ℝ)
    (κ D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ) (a lam_s : ℝ) (Γ : Space3 → ℝ)
    (F K G N : PhaseSpace → ℝ) (ψHat : PhaseSpace) :
    chnsFourBracket Ω η ζ κ D T a lam_s Γ F K G N ψHat =
      chnsFourBracketFromDerivs Ω η ζ κ D T a lam_s Γ ψHat (variationalDeriv Ω F ψHat)
        (variationalDeriv Ω K ψHat) (variationalDeriv Ω G ψHat)
        (variationalDeriv Ω N ψHat) := by rfl

/-- Congruence of `chnsFourBracket` with `chnsFourBracketFromDerivs` under
`HasVariationalDerivOn` on open `Ω`. -/
theorem chnsFourBracket_eq_of_hasVariationalDerivOn {Ω : Set Space3} (hΩ : IsOpen Ω)
    (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ) (a lam_s : ℝ)
    (Γ : Space3 → ℝ) {F K G N : PhaseSpace → ℝ} {ψHat ξF ξK ξG ξN : PhaseSpace}
    (hF : HasVariationalDerivOn Ω F ψHat ξF) (hK : HasVariationalDerivOn Ω K ψHat ξK)
    (hG : HasVariationalDerivOn Ω G ψHat ξG) (hN : HasVariationalDerivOn Ω N ψHat ξN) :
    chnsFourBracket Ω η ζ κ D T a lam_s Γ F K G N ψHat =
      chnsFourBracketFromDerivs Ω η ζ κ D T a lam_s Γ ψHat ξF ξK ξG ξN := by
  rw [chnsFourBracket_def, chnsFourBracketFromDerivs_eq_gns, chnsFourBracketFromDerivs_eq_gns,
    gnsFourBracketFromDerivs_def, gnsFourBracketFromDerivs_def]
  have hFc := chnsChainRuleDeriv_eqOn_of_eqOn (a := a) (lam_s := lam_s) (Γ := Γ) hΩ ψHat
    (hF.variationalDeriv_eq_on hΩ)
  have hKc := chnsChainRuleDeriv_eqOn_of_eqOn (a := a) (lam_s := lam_s) (Γ := Γ) hΩ ψHat
    (hK.variationalDeriv_eq_on hΩ)
  have hGc := chnsChainRuleDeriv_eqOn_of_eqOn (a := a) (lam_s := lam_s) (Γ := Γ) hΩ ψHat
    (hG.variationalDeriv_eq_on hΩ)
  have hNc := chnsChainRuleDeriv_eqOn_of_eqOn (a := a) (lam_s := lam_s) (Γ := Γ) hΩ ψHat
    (hN.variationalDeriv_eq_on hΩ)
  refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
  have hnh := hΩ.mem_nhds hx
  simp only [gnsFourBracketDensity_def, (hFc x hx).2.2.2, (hKc x hx).2.2.2, (hGc x hx).2.2.2,
    (hNc x hx).2.2.2, Filter.EventuallyEq.fderiv_eq (eventually_of_mem hnh fun y hy ↦ (hFc y hy).1),
    Filter.EventuallyEq.fderiv_eq (eventually_of_mem hnh fun y hy ↦ (hKc y hy).1),
    Filter.EventuallyEq.fderiv_eq (eventually_of_mem hnh fun y hy ↦ (hGc y hy).1),
    Filter.EventuallyEq.fderiv_eq (eventually_of_mem hnh fun y hy ↦ (hNc y hy).1),
    gradient_congr_eventuallyEq (eventually_of_mem hnh fun y hy ↦ (hFc y hy).2.2.1),
    gradient_congr_eventuallyEq (eventually_of_mem hnh fun y hy ↦ (hKc y hy).2.2.1),
    gradient_congr_eventuallyEq (eventually_of_mem hnh fun y hy ↦ (hGc y hy).2.2.1),
    gradient_congr_eventuallyEq (eventually_of_mem hnh fun y hy ↦ (hNc y hy).2.2.1),
    gradient_congr_eventuallyEq (eventually_of_mem hnh fun y hy ↦ (hFc y hy).2.2.2),
    gradient_congr_eventuallyEq (eventually_of_mem hnh fun y hy ↦ (hKc y hy).2.2.2),
    gradient_congr_eventuallyEq (eventually_of_mem hnh fun y hy ↦ (hGc y hy).2.2.2),
    gradient_congr_eventuallyEq (eventually_of_mem hnh fun y hy ↦ (hNc y hy).2.2.2)]

/-- Kulkarni–Nomizu representation of `chnsFourBracket` as `weightedPointwiseKNBracket`. -/
theorem chnsFourBracket_eq_weightedPointwiseKNBracket (Ω : Set Space3) (η ζ : Space3 → ℝ)
    (κ D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ) (a lam_s : ℝ) (Γ : Space3 → ℝ)
    (F K G N : PhaseSpace → ℝ) (ψHat : PhaseSpace) :
    chnsFourBracket Ω η ζ κ D T a lam_s Γ F K G N ψHat = weightedPointwiseKNBracket Ω (fun _ ↦ 1)
      (fun x ξ₁ ξ₂ ↦ chnsDissipationSigma η ζ κ D T a lam_s Γ ψHat x ξ₁ ξ₂)
      (fun x ξ₁ ξ₂ ↦ gnsEntropyMetricForm (phaseVal6 ξ₁ x) (phaseVal6 ξ₂ x)) F K G N ψHat := by
  rw [chnsFourBracket_def, chnsFourBracketFromDerivs_def, weightedPointwiseKNBracket_def]
  refine congr_arg (fun f : Space3 → ℝ ↦ ∫ x in Ω, f x) (funext fun x ↦ ?_)
  simp only [chnsFourBracketDensity_def, chnsDissipationSigma_apply, gnsEntropyMetricForm_apply,
    phaseVal6_five, one_mul, viscousStress_sub, viscousStress_smul, frobeniusInner_sub_left,
    frobeniusInner_sub_right, frobeniusInner_smul_left, frobeniusInner_smul_right, map_sub,
    map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]; ring

/-- Bridge from `chnsFourBracket` to `fluidKNFourBracket` under `chnsCoordEquiv a λ_s Γ`. -/
theorem chnsFourBracket_eq_fluidKNFourBracket {Ω : Set Space3} (hΩ : IsOpen Ω)
    (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ) (a lam_s : ℝ)
    (Γ : Space3 → ℝ) {F K G N : PhaseSpace → ℝ} {ψHat ξF ξK ξG ξN : PhaseSpace}
    (hF : HasVariationalDerivOn Ω F (chnsCoordEquiv a lam_s Γ ψHat) ξF)
    (hK : HasVariationalDerivOn Ω K (chnsCoordEquiv a lam_s Γ ψHat) ξK)
    (hG : HasVariationalDerivOn Ω G (chnsCoordEquiv a lam_s Γ ψHat) ξG)
    (hN : HasVariationalDerivOn Ω N (chnsCoordEquiv a lam_s Γ ψHat) ξN)
    (hF' : HasVariationalDerivOn Ω (fun φ ↦ F (chnsCoordEquiv a lam_s Γ φ)) ψHat
      (chnsPullbackDeriv a lam_s Γ ψHat ξF))
    (hK' : HasVariationalDerivOn Ω (fun φ ↦ K (chnsCoordEquiv a lam_s Γ φ)) ψHat
      (chnsPullbackDeriv a lam_s Γ ψHat ξK))
    (hG' : HasVariationalDerivOn Ω (fun φ ↦ G (chnsCoordEquiv a lam_s Γ φ)) ψHat
      (chnsPullbackDeriv a lam_s Γ ψHat ξG))
    (hN' : HasVariationalDerivOn Ω (fun φ ↦ N (chnsCoordEquiv a lam_s Γ φ)) ψHat
      (chnsPullbackDeriv a lam_s Γ ψHat ξN))
    (hdF : ∀ x ∈ Ω, DifferentiableAt ℝ (variationalDeriv Ω F (chnsCoordEquiv a lam_s Γ ψHat)).1 x)
    (hdK : ∀ x ∈ Ω, DifferentiableAt ℝ (variationalDeriv Ω K (chnsCoordEquiv a lam_s Γ ψHat)).1 x)
    (hdG : ∀ x ∈ Ω, DifferentiableAt ℝ (variationalDeriv Ω G (chnsCoordEquiv a lam_s Γ ψHat)).1 x)
    (hdN : ∀ x ∈ Ω, DifferentiableAt ℝ (variationalDeriv Ω N (chnsCoordEquiv a lam_s Γ ψHat)).1 x) :
    chnsFourBracket Ω η ζ κ D T a lam_s Γ
        (fun φ ↦ F (chnsCoordEquiv a lam_s Γ φ)) (fun φ ↦ K (chnsCoordEquiv a lam_s Γ φ))
        (fun φ ↦ G (chnsCoordEquiv a lam_s Γ φ)) (fun φ ↦ N (chnsCoordEquiv a lam_s Γ φ)) ψHat =
      fluidKNFourBracket Ω (fun _ ↦ gnsEntropyMetricForm)
        (gnsDissipationMetricForm η ζ κ D T) F K G N (chnsCoordEquiv a lam_s Γ ψHat) := by
  rw [chnsFourBracket_eq_of_hasVariationalDerivOn hΩ η ζ κ D T a lam_s Γ hF' hK' hG' hN',
    chnsFourBracketFromDerivs_eq_gns, chnsChainRuleDeriv_chnsPullbackDeriv,
    chnsChainRuleDeriv_chnsPullbackDeriv, chnsChainRuleDeriv_chnsPullbackDeriv,
    chnsChainRuleDeriv_chnsPullbackDeriv,
    ← gnsFourBracket_eq_of_hasVariationalDerivOn hΩ η ζ κ D T hF hK hG hN,
    gnsFourBracket_eq_fluidKNFourBracket hΩ.measurableSet η ζ κ D T hdF hdK hdG hdN]

/-- First-pair antisymmetry `(F, K; G, N)^a = -(K, F; G, N)^a`. -/
theorem chnsFourBracket_antisymm_first (Ω : Set Space3) (η ζ : Space3 → ℝ)
    (κ D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ) (a lam_s : ℝ) (Γ : Space3 → ℝ)
    (F K G N : PhaseSpace → ℝ) (ψHat : PhaseSpace) :
    chnsFourBracket Ω η ζ κ D T a lam_s Γ F K G N ψHat =
      -chnsFourBracket Ω η ζ κ D T a lam_s Γ K F G N ψHat := by
  rw [chnsFourBracket_eq_weightedPointwiseKNBracket, chnsFourBracket_eq_weightedPointwiseKNBracket]
  exact weightedPointwiseKNBracket_antisymm_first Ω _ _ _ F K G N ψHat

/-- Second-pair antisymmetry `(F, K; G, N)^a = -(F, K; N, G)^a`. -/
theorem chnsFourBracket_antisymm_second (Ω : Set Space3) (η ζ : Space3 → ℝ)
    (κ D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ) (a lam_s : ℝ) (Γ : Space3 → ℝ)
    (F K G N : PhaseSpace → ℝ) (ψHat : PhaseSpace) :
    chnsFourBracket Ω η ζ κ D T a lam_s Γ F K G N ψHat =
      -chnsFourBracket Ω η ζ κ D T a lam_s Γ F K N G ψHat := by
  rw [chnsFourBracket_eq_weightedPointwiseKNBracket, chnsFourBracket_eq_weightedPointwiseKNBracket]
  exact weightedPointwiseKNBracket_antisymm_second Ω _ _ _ F K G N ψHat

/-- Pair-interchange symmetry `(F, K; G, N)^a = (G, N; F, K)^a` for self-adjoint `κ, D`. -/
theorem chnsFourBracket_swap_pairs {Ω : Set Space3} (hΩ : MeasurableSet Ω) (η ζ : Space3 → ℝ)
    {κ D : Space3 → Space3 →L[ℝ] Space3} (T : Space3 → ℝ) (a lam_s : ℝ) (Γ : Space3 → ℝ)
    (hκ : ∀ x ∈ Ω, (κ x).adjoint = κ x) (hD : ∀ x ∈ Ω, (D x).adjoint = D x)
    (F K G N : PhaseSpace → ℝ) (ψHat : PhaseSpace) :
    chnsFourBracket Ω η ζ κ D T a lam_s Γ F K G N ψHat =
      chnsFourBracket Ω η ζ κ D T a lam_s Γ G N F K ψHat := by
  rw [chnsFourBracket_eq_weightedPointwiseKNBracket, chnsFourBracket_eq_weightedPointwiseKNBracket]
  exact weightedPointwiseKNBracket_swap_pairs hΩ _
    (fun x hx ξ₁ ξ₂ ↦ chnsDissipationSigma_symm η ζ T a lam_s Γ ψHat (hκ x hx) (hD x hx) ξ₁ ξ₂)
    (fun _ _ _ _ ↦ by simp only [gnsEntropyMetricForm_apply]; ring) F K G N ψHat

/-- First Law degeneracy `(H^a, H^a; S^a, H^a)^a = 0`. -/
@[simp, grind =]
theorem chnsFourBracket_first_law (Ω : Set Space3) (η ζ : Space3 → ℝ)
    (κ D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ) (a lam_s : ℝ) (Γ : Space3 → ℝ)
    (H S : PhaseSpace → ℝ) (ψHat : PhaseSpace) :
    chnsFourBracket Ω η ζ κ D T a lam_s Γ H H S H ψHat = 0 := by
  linarith [chnsFourBracket_antisymm_first Ω η ζ κ D T a lam_s Γ H H S H ψHat]

/-- General Second Law nonnegativity `0 ≤ (S, H; S, H)^a`. -/
theorem chnsFourBracket_second_law_nonneg {Ω : Set Space3} (hΩ : MeasurableSet Ω)
    {η ζ : Space3 → ℝ} {κ D : Space3 → Space3 →L[ℝ] Space3} {T : Space3 → ℝ} (a lam_s : ℝ)
    (Γ : Space3 → ℝ) (hT : ∀ x ∈ Ω, 0 < T x) (hη : ∀ x ∈ Ω, 0 ≤ η x) (hζ : ∀ x ∈ Ω, 0 ≤ ζ x)
    (hκ : ∀ x ∈ Ω, ∀ u, 0 ≤ ⟪u, κ x u⟫) (hD : ∀ x ∈ Ω, ∀ u, 0 ≤ ⟪u, D x u⟫)
    (S H : PhaseSpace → ℝ) (ψHat : PhaseSpace) :
    0 ≤ chnsFourBracket Ω η ζ κ D T a lam_s Γ S H S H ψHat := by
  rw [chnsFourBracket_def, chnsFourBracketFromDerivs_def]
  refine setIntegral_nonneg hΩ fun x hx ↦ ?_
  rw [chnsFourBracketDensity_def]
  exact mul_nonneg (one_div_nonneg.mpr (hT x hx).le) (add_nonneg (add_nonneg
    (frobeniusInner_viscousStress_nonneg (hη x hx) (hζ x hx) _)
    (mul_nonneg (one_div_nonneg.mpr (hT x hx).le) (hκ x hx _))) (hD x hx _))

/-! ### 4. CHNS Dissipative Vector Field and Integration by Parts -/

/-- Dissipative CHNS vector field in `ψ̂ = (m, ρ, c̃, σ̂)` coordinates. -/
def chnsDissipativeField (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3) (a lam_s : ℝ)
    (Γ : Space3 → ℝ) (ψHat : PhaseSpace) (T : Space3 → ℝ) (v : Space3 → Space3) (μ : Space3 → ℝ) :
    PhaseSpace :=
  chnsCoordPushforwardVariation a (-lam_s) Γ ψHat (gnsDissipativeField η ζ κ D T v μ)

theorem chnsDissipativeField_def (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    (a lam_s : ℝ) (Γ : Space3 → ℝ) (ψHat : PhaseSpace) (T : Space3 → ℝ) (v : Space3 → Space3)
    (μ : Space3 → ℝ) : chnsDissipativeField η ζ κ D a lam_s Γ ψHat T v μ =
      chnsCoordPushforwardVariation a (-lam_s) Γ ψHat (gnsDissipativeField η ζ κ D T v μ) := by rfl

@[simp, grind =]
theorem chnsDissipativeField_fst (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    (a lam_s : ℝ) (Γ : Space3 → ℝ) (ψHat : PhaseSpace) (T : Space3 → ℝ) (v : Space3 → Space3)
    (μ : Space3 → ℝ) (x : Space3) : (chnsDissipativeField η ζ κ D a lam_s Γ ψHat T v μ).1 x =
      divTensor (fun y ↦ viscousStress (η y) (ζ y) (fderiv ℝ v y)) x := by
  rw [chnsDissipativeField_def, chnsCoordPushforwardVariation_apply]
  exact gnsDissipativeField_fst ..

@[simp, grind =]
theorem chnsDissipativeField_snd_fst (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    (a lam_s : ℝ) (Γ : Space3 → ℝ) (ψHat : PhaseSpace) (T : Space3 → ℝ) (v : Space3 → Space3)
    (μ : Space3 → ℝ) (x : Space3) :
    (chnsDissipativeField η ζ κ D a lam_s Γ ψHat T v μ).2.1 x = 0 := by
  rw [chnsDissipativeField_def, chnsCoordPushforwardVariation_apply]
  exact gnsDissipativeField_snd_fst ..

@[simp, grind =]
theorem chnsDissipativeField_snd_snd_fst (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    (a lam_s : ℝ) (Γ : Space3 → ℝ) (ψHat : PhaseSpace) (T : Space3 → ℝ) (v : Space3 → Space3)
    (μ : Space3 → ℝ) (x : Space3) : (chnsDissipativeField η ζ κ D a lam_s Γ ψHat T v μ).2.2.1 x =
      TauCeti.PDE.divVec (fun y ↦ D y (∇ μ y)) x := by
  rw [chnsDissipativeField_def, chnsCoordPushforwardVariation_apply]
  exact gnsDissipativeField_snd_snd_fst ..

@[simp, grind =]
theorem chnsDissipativeField_snd_snd_snd (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    (a lam_s : ℝ) (Γ : Space3 → ℝ) (ψHat : PhaseSpace) (T : Space3 → ℝ) (v : Space3 → Space3)
    (μ : Space3 → ℝ) (x : Space3) : (chnsDissipativeField η ζ κ D a lam_s Γ ψHat T v μ).2.2.2 x =
      (gnsDissipativeField η ζ κ D T v μ).2.2.2 x - (ψHat.2.1 x ^ a * lam_s) *
        ⟪Γ (∇ (fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y) x) •
            ∇ Γ (∇ (fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y) x),
          ∇ (fun y ↦ TauCeti.PDE.divVec (fun z ↦ D z (∇ μ z)) y / ψHat.2.1 y) x⟫ := by
  rw [chnsDissipativeField_def, chnsCoordPushforwardVariation_apply]; dsimp only
  simp only [gnsDissipativeField_snd_fst, gnsDissipativeField_snd_snd_fst, mul_zero, add_zero,
    sub_zero, mul_neg]; ring

/-- Continuity of `chnsDissipativeField` on open `Ω`. -/
theorem continuousPhaseFieldOn_chnsDissipativeField {Ω : Set Space3} (hΩ : IsOpen Ω)
    {η ζ : Space3 → ℝ} {κ D : Space3 → Space3 →L[ℝ] Space3} {a lam_s : ℝ} {Γ : Space3 → ℝ}
    {ψHat : PhaseSpace} {T : Space3 → ℝ} {v : Space3 → Space3} {μ : Space3 → ℝ}
    (hψ : SmoothPhaseFieldOn 2 Ω ψHat) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hΓ : IsAnisotropyFunction Γ) (hη : ContDiffOn ℝ 1 η Ω) (hζ : ContDiffOn ℝ 1 ζ Ω)
    (hκ : ContDiffOn ℝ 1 κ Ω) (hD : ContDiffOn ℝ 2 D Ω) (hT : ContDiffOn ℝ 2 T Ω)
    (hv : ContDiffOn ℝ 2 v Ω) (hμ : ContDiffOn ℝ 3 μ Ω) (hT0 : ∀ x ∈ Ω, T x ≠ 0) :
    ContinuousPhaseFieldOn Ω (chnsDissipativeField η ζ κ D a lam_s Γ ψHat T v μ) := by
  rcases (continuousPhaseFieldOn_iff Ω _).mp (continuousPhaseFieldOn_gnsDissipativeField hΩ hη hζ
    hκ (hD.of_le (by norm_num)) hT hv (hμ.of_le (by norm_num)) hT0) with ⟨h1, h2, h3, h4⟩
  rcases (smoothPhaseFieldOn_iff 2 Ω ψHat).mp hψ with ⟨_, hρ_cd, hc_cd, _⟩
  have hρne : ∀ x ∈ Ω, ψHat.2.1 x ≠ 0 := fun x hx ↦ (hρ x hx).ne'
  have hgrad_q := continuousOn_gradient_of_contDiffOn hΩ
    ((contDiffOn_divVec (k := 1) hΩ (hD.clm_apply (contDiffOn_gradient (k := 2) hΩ hμ))).div
      (hρ_cd.of_le (by norm_num)) hρne)
  have hgradH : Continuous (fun q ↦ ∇ (fun p ↦ (1 / 2 : ℝ) * Γ p ^ 2) q) :=
    (contDiffOn_univ.mp (contDiffOn_gradient (k := 1) isOpen_univ
      (contDiff_const.mul ((isAnisotropyFunction_iff Γ).mp hΓ |>.2.1)).contDiffOn) :
      ContDiff ℝ 1 _).continuous
  have hΓξ_cont : ContinuousOn (fun x ↦ Γ (∇ (fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y) x) •
      ∇ Γ (∇ (fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y) x)) Ω :=
    (hgradH.comp_continuousOn (contDiffOn_gradient (k := 1) hΩ
      (hc_cd.div hρ_cd hρne)).continuousOn).congr fun x _ ↦ (hΓ.gradient_half_sq_eq _).symm
  exact (continuousPhaseFieldOn_iff Ω _).mpr ⟨h1.congr fun x _ ↦ by simp,
    h2.congr fun x _ ↦ by simp, h3.congr fun x _ ↦ by simp,
    (h4.sub ((((hρ_cd.continuousOn.rpow_const fun x hx ↦ Or.inl (hρne x hx)).mul
      continuousOn_const).mul (hΓξ_cont.inner hgrad_q)))).congr fun x _ ↦
      chnsDissipativeField_snd_snd_snd η ζ κ D a lam_s Γ ψHat T v μ x⟩

private lemma chns_gns_ibp_pointwise (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    (T : Space3 → ℝ) (v : Space3 → Space3) (μ : Space3 → ℝ) (ξo : PhaseSpace) {x : Space3}
    (hT0 : T x ≠ 0) (hΛ : DifferentiableAt ℝ (fun y ↦ viscousStress (η y) (ζ y) (fderiv ℝ v y)) x)
    (hDμ : DifferentiableAt ℝ (fun y ↦ D y (∇ μ y)) x)
    (hκT : DifferentiableAt ℝ (fun y ↦ (1 / T y) • κ y (∇ T y)) x)
    (hξ1 : DifferentiableAt ℝ ξo.1 x) (hξ3 : DifferentiableAt ℝ ξo.2.2.1 x)
    (hξ4 : DifferentiableAt ℝ ξo.2.2.2 x) :
    gnsFourBracketDensity η ζ κ D T x ξo (v, 0, μ, T) (0, 0, 0, 1) (v, 0, μ, T) =
      (⟪(gnsDissipativeField η ζ κ D T v μ).1 x, ξo.1 x⟫ +
        (gnsDissipativeField η ζ κ D T v μ).2.1 x * ξo.2.1 x +
        (gnsDissipativeField η ζ κ D T v μ).2.2.1 x * ξo.2.2.1 x +
        (gnsDissipativeField η ζ κ D T v μ).2.2.2 x * ξo.2.2.2 x) -
      TauCeti.PDE.divVec (fun y ↦ (viscousStress (η y) (ζ y) (fderiv ℝ v y)).adjoint (ξo.1 y) +
        ξo.2.2.1 y • D y (∇ μ y) + (ξo.2.2.2 y / T y) • κ y (∇ T y)) x := by
  have hadj : DifferentiableAt ℝ
      (fun y ↦ (viscousStress (η y) (ζ y) (fderiv ℝ v y)).adjoint (ξo.1 y)) x := by
    let adjCLM : (Space3 →L[ℝ] Space3) →L[ℝ] (Space3 →L[ℝ] Space3) :=
      ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
    exact (adjCLM.differentiableAt.comp x hΛ).clm_apply hξ1
  have hD_smul : DifferentiableAt ℝ (fun y ↦ ξo.2.2.1 y • D y (∇ μ y)) x := hξ3.smul hDμ
  have hκ_smul : DifferentiableAt ℝ (fun y ↦ ξo.2.2.2 y • ((1 / T y) • κ y (∇ T y))) x :=
    hξ4.smul hκT
  have hsum1 : DifferentiableAt ℝ (fun y ↦
      (viscousStress (η y) (ζ y) (fderiv ℝ v y)).adjoint (ξo.1 y) +
        ξo.2.2.1 y • D y (∇ μ y)) x := hadj.add hD_smul
  have hflux_eq : (fun y ↦ (viscousStress (η y) (ζ y) (fderiv ℝ v y)).adjoint (ξo.1 y) +
      ξo.2.2.1 y • D y (∇ μ y) + (ξo.2.2.2 y / T y) • κ y (∇ T y)) = fun y ↦
        ((viscousStress (η y) (ζ y) (fderiv ℝ v y)).adjoint (ξo.1 y) +
          ξo.2.2.1 y • D y (∇ μ y)) + ξo.2.2.2 y • ((1 / T y) • κ y (∇ T y)) :=
    funext fun y ↦ by rw [smul_smul, mul_one_div]
  rw [hflux_eq, TauCeti.PDE.divVec_add hsum1 hκ_smul, TauCeti.PDE.divVec_add hadj hD_smul,
    divVec_adjoint_apply hΛ hξ1, TauCeti.PDE.divVec_smul_fun hξ3 hDμ,
    TauCeti.PDE.divVec_smul_fun hξ4 hκT, gnsFourBracketDensity_def, gnsDissipativeField_fst,
    gnsDissipativeField_snd_fst, gnsDissipativeField_snd_snd_fst,
    gnsDissipativeField_snd_snd_snd]; dsimp only
  change (1 / T x) * (frobeniusInner (T x • fderiv ℝ ξo.1 x - ξo.2.2.2 x • fderiv ℝ v x)
      (viscousStress (η x) (ζ x) (T x • fderiv ℝ (0 : Space3 → Space3) x - 1 • fderiv ℝ v x)) +
    (1 / T x) * ⟪T x • ∇ ξo.2.2.2 x - ξo.2.2.2 x • ∇ T x,
      κ x (T x • ∇ (fun _ : Space3 ↦ (1 : ℝ)) x - 1 • ∇ T x)⟫ +
    ⟪T x • ∇ ξo.2.2.1 x - ξo.2.2.2 x • ∇ μ x,
      D x (T x • ∇ (0 : Space3 → ℝ) x - 1 • ∇ μ x)⟫) = _
  rw [show fderiv ℝ (0 : Space3 → Space3) x = 0 by simp, gradient_const_apply 1 x,
    show ∇ (0 : Space3 → ℝ) x = 0 from gradient_const_apply 0 x]
  simp only [smul_zero, zero_sub, one_smul, frobeniusInner_sub_left, frobeniusInner_smul_left,
    (neg_one_smul ℝ (fderiv ℝ v x)).symm, viscousStress_smul, frobeniusInner_smul_right,
    map_neg, inner_neg_right, inner_sub_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (ξo.1 x)]
  field_simp [hT0]; ring

private lemma chns_dual_ibp_pointwise {a lam_s : ℝ} {Γ : Space3 → ℝ} (η ζ : Space3 → ℝ)
    (κ D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ) (v : Space3 → Space3) (μ : Space3 → ℝ)
    (ψHat ξo : PhaseSpace) {x : Space3}
    (hq : DifferentiableAt ℝ
      (fun y ↦ TauCeti.PDE.divVec (fun z ↦ D z (∇ μ z)) y / ψHat.2.1 y) x)
    (hFcap : DifferentiableAt ℝ (chnsCapFlux a lam_s Γ ψHat ξo.2.2.2) x) :
    let X := gnsDissipativeField η ζ κ D T v μ
    let Xc := chnsDissipativeField η ζ κ D a lam_s Γ ψHat T v μ
    let ξo' := chnsChainRuleDeriv a lam_s Γ ψHat ξo
    (⟪X.1 x, ξo'.1 x⟫ + X.2.1 x * ξo'.2.1 x + X.2.2.1 x * ξo'.2.2.1 x + X.2.2.2 x * ξo'.2.2.2 x) =
      (⟪Xc.1 x, ξo.1 x⟫ + Xc.2.1 x * ξo.2.1 x + Xc.2.2.1 x * ξo.2.2.1 x + Xc.2.2.2 x * ξo.2.2.2 x) +
      TauCeti.PDE.divVec (fun y ↦ (TauCeti.PDE.divVec (fun z ↦ D z (∇ μ z)) y / ψHat.2.1 y) •
        chnsCapFlux a lam_s Γ ψHat ξo.2.2.2 y) x := by
  intro X Xc ξo'
  have hinner : ⟪∇ (fun y ↦ TauCeti.PDE.divVec (fun z ↦ D z (∇ μ z)) y / ψHat.2.1 y) x,
      chnsCapFlux a lam_s Γ ψHat ξo.2.2.2 x⟫ = (ψHat.2.1 x ^ a * lam_s *
        ⟪Γ (∇ (fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y) x) •
            ∇ Γ (∇ (fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y) x),
          ∇ (fun y ↦ TauCeti.PDE.divVec (fun z ↦ D z (∇ μ z)) y / ψHat.2.1 y) x⟫) *
        ξo.2.2.2 x := by
    rw [chnsCapFlux_apply, real_inner_comm, real_inner_smul_left, real_inner_smul_left]; ring
  rw [TauCeti.PDE.divVec_smul_fun hq hFcap, hinner]; dsimp only [X, Xc, ξo']
  rw [chnsChainRuleDeriv_eq_flux, chnsDissipativeField_fst, chnsDissipativeField_snd_fst,
    chnsDissipativeField_snd_snd_fst, chnsDissipativeField_snd_snd_snd]; dsimp only
  rw [gnsDissipativeField_fst, gnsDissipativeField_snd_fst, gnsDissipativeField_snd_snd_fst]; ring

private lemma smoothPhaseFieldOn_chnsChainRuleDeriv_one {a lam_s : ℝ} {Γ : Space3 → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) {ψHat ξo : PhaseSpace}
    (hψ : SmoothPhaseFieldOn 3 Ω ψHat) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hΓ : IsAnisotropyFunction Γ) (hΓ3 : ContDiff ℝ 3 (fun q ↦ Γ q ^ 2))
    (hξ : SmoothPhaseFieldOn 1 Ω ξo) (hξ4 : ContDiffOn ℝ 2 ξo.2.2.2 Ω) :
    SmoothPhaseFieldOn 1 Ω (chnsChainRuleDeriv a lam_s Γ ψHat ξo) := by
  rcases (smoothPhaseFieldOn_iff 3 Ω ψHat).mp hψ with ⟨_, hρ_cd, hc_cd, _⟩
  rcases (smoothPhaseFieldOn_iff 1 Ω ξo).mp hξ with ⟨hξ1, hξ2, hξ3, hξ4_1⟩
  have hρne : ∀ x ∈ Ω, ψHat.2.1 x ≠ 0 := fun x hx ↦ (hρ x hx).ne'
  have hρ1 := hρ_cd.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)
  have hdiv := contDiffOn_divVec (k := 1) hΩ (chnsCapFlux_contDiffOn (k := 2) (a := a)
    (lam_s := lam_s) (by norm_num) hΩ hρ_cd hc_cd hρ hΓ hΓ3 hξ4)
  have hΓ_sq := (hΓ3.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)).contDiffOn.comp
    (contDiffOn_gradient (k := 1) hΩ ((hc_cd.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).div
      (hρ_cd.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)) hρne)) fun _ _ ↦ Set.mem_univ _
  rw [smoothPhaseFieldOn_iff, chnsChainRuleDeriv_eq_flux]
  refine ⟨hξ1, (hξ2.sub ((((contDiffOn_const.mul ((fun x hx ↦ ((hρ_cd x hx).rpow_const_of_ne
    (hρne x hx) (p := a - 1)).of_le (by norm_num)) : ContDiffOn ℝ 1 _ Ω)).mul
    contDiffOn_const).mul hΓ_sq).mul hξ4_1)).sub
    (((hc_cd.of_le (by norm_num)).div (hρ1.pow 2) fun x hx ↦ pow_ne_zero 2 (hρne x hx)).mul
      hdiv), hξ3.add ((contDiffOn_const.div hρ1 hρne).mul hdiv), hξ4_1⟩

private lemma chnsFourBracketDensity_congr_ξH {W : Set Space3} (hW : IsOpen W)
    (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ) (v : Space3 → Space3)
    (μ : Space3 → ℝ) (a lam_s : ℝ) (Γ : Space3 → ℝ) (ψHat ξo ξH : PhaseSpace)
    (hξH : ∀ x ∈ W, (chnsChainRuleDeriv a lam_s Γ ψHat ξH).1 x = v x ∧
      (chnsChainRuleDeriv a lam_s Γ ψHat ξH).2.2.1 x = μ x ∧
      (chnsChainRuleDeriv a lam_s Γ ψHat ξH).2.2.2 x = T x) {x : Space3} (hx : x ∈ W) :
    chnsFourBracketDensity η ζ κ D T a lam_s Γ ψHat x ξo ξH (chnsEntropyDeriv a lam_s Γ ψHat) ξH =
      gnsFourBracketDensity η ζ κ D T x (chnsChainRuleDeriv a lam_s Γ ψHat ξo)
        (v, 0, μ, T) (0, 0, 0, 1) (v, 0, μ, T) := by
  have hU := hW.mem_nhds hx
  rw [chnsFourBracketDensity_eq_gns, chnsChainRuleDeriv_chnsEntropyDeriv]
  simp only [gnsFourBracketDensity_def, (hξH x hx).2.2,
    Filter.EventuallyEq.fderiv_eq (eventually_of_mem hU fun y hy ↦ (hξH y hy).1),
    gradient_congr_eventuallyEq (eventually_of_mem hU fun y hy ↦ (hξH y hy).2.1),
    gradient_congr_eventuallyEq (eventually_of_mem hU fun y hy ↦ (hξH y hy).2.2)]

/-- Weak integration-by-parts identity for the CHNS 4-bracket on open `Ω` against a compactly
supported smooth test variation `ξo`. -/
theorem chnsFourBracketFromDerivs_eq_l2Pairing {Ω : Set Space3} (hΩ : IsOpen Ω)
    {η ζ : Space3 → ℝ} {κ D : Space3 → Space3 →L[ℝ] Space3} {a lam_s : ℝ} {Γ : Space3 → ℝ}
    {ψHat ξH ξo : PhaseSpace} {T : Space3 → ℝ} {v : Space3 → Space3} {μ : Space3 → ℝ}
    (hψ : SmoothPhaseFieldOn 3 Ω ψHat) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hΓ : IsAnisotropyFunction Γ) (hΓ3 : ContDiff ℝ 3 (fun q ↦ Γ q ^ 2))
    (hη : ContDiffOn ℝ 1 η Ω) (hζ : ContDiffOn ℝ 1 ζ Ω) (hκ : ContDiffOn ℝ 1 κ Ω)
    (hD : ContDiffOn ℝ 2 D Ω) (hT : ContDiffOn ℝ 2 T Ω) (hv : ContDiffOn ℝ 2 v Ω)
    (hμ : ContDiffOn ℝ 3 μ Ω) (hT0 : ∀ x ∈ Ω, T x ≠ 0) (hξo : IsTestVariation Ω ξo)
    (hξH : ∀ x ∈ Ω, (chnsChainRuleDeriv a lam_s Γ ψHat ξH).1 x = v x ∧
      (chnsChainRuleDeriv a lam_s Γ ψHat ξH).2.2.1 x = μ x ∧
      (chnsChainRuleDeriv a lam_s Γ ψHat ξH).2.2.2 x = T x) :
    chnsFourBracketFromDerivs Ω η ζ κ D T a lam_s Γ ψHat
        ξo ξH (chnsEntropyDeriv a lam_s Γ ψHat) ξH =
      l2Pairing Ω (chnsDissipativeField η ζ κ D a lam_s Γ ψHat T v μ) ξo := by
  have hψ2 := smoothPhaseFieldOn_of_le (by norm_num : (2 : ℕ∞ω) ≤ 3) hψ
  rcases (smoothPhaseFieldOn_iff 2 Ω ψHat).mp hψ2 with ⟨_, hρ_cd, hc_cd, _⟩
  rcases (isTestVariation_iff Ω ξo).mp hξo with ⟨hd1, hd2, hd3, hd4, _⟩
  rcases testSupp_spec hξo with ⟨hK, hKc, hK_sub, hξo_zero⟩
  have hρne : ∀ x ∈ Ω, ψHat.2.1 x ≠ 0 := fun x hx ↦ (hρ x hx).ne'
  rcases (smoothPhaseFieldOn_iff 1 Ω _).mp (smoothPhaseFieldOn_chnsChainRuleDeriv_one (a := a)
    (lam_s := lam_s) hΩ hψ hρ hΓ hΓ3 ((smoothPhaseFieldOn_iff 1 Ω ξo).mpr
      ⟨(hd1.of_le (by simp)).contDiffOn, (hd2.of_le (by simp)).contDiffOn,
       (hd3.of_le (by simp)).contDiffOn, (hd4.of_le (by simp)).contDiffOn⟩)
    (hd4.of_le (by simp)).contDiffOn) with ⟨hξ1', _, hξ3', hξ4'⟩
  have hΛ_cd := contDiffOn_viscousStress_of_contDiffOn hΩ hη hζ hv
  have hgradT_cd := contDiffOn_gradient_of_contDiffOn hΩ hT
  have hT1 : ContDiffOn ℝ 1 T Ω := hT.of_le (by norm_num)
  have hκT_cd : ContDiffOn ℝ 1 (fun y ↦ (1 / T y) • κ y (∇ T y)) Ω :=
    ((contDiffOn_const (c := (1 : ℝ))).div hT1 hT0).smul (hκ.clm_apply hgradT_cd)
  have hDμ_cd : ContDiffOn ℝ 1 (fun y ↦ D y (∇ μ y)) Ω :=
    (hD.of_le (by norm_num)).clm_apply
      (contDiffOn_gradient_of_contDiffOn hΩ (hμ.of_le (by norm_num)))
  have hq_cd : ContDiffOn ℝ 1 (fun y ↦ TauCeti.PDE.divVec (fun z ↦ D z (∇ μ z)) y / ψHat.2.1 y) Ω :=
    (contDiffOn_divVec (k := 1) hΩ (hD.clm_apply (contDiffOn_gradient (k := 2) hΩ hμ))).div
      (hρ_cd.of_le (by norm_num)) hρne
  have hFcap_cd := chnsCapFlux_contDiffOn (k := 1) (a := a) (lam_s := lam_s) (by norm_num) hΩ
    hρ_cd hc_cd hρ hΓ ((isAnisotropyFunction_iff Γ).mp hΓ |>.2.1) (hd4.of_le (by simp)).contDiffOn
  let ξo' := chnsChainRuleDeriv a lam_s Γ ψHat ξo
  let G1 : Space3 → Space3 := fun y ↦ (viscousStress (η y) (ζ y) (fderiv ℝ v y)).adjoint (ξo'.1 y) +
    ξo'.2.2.1 y • D y (∇ μ y) + (ξo'.2.2.2 y / T y) • κ y (∇ T y)
  let G2 : Space3 → Space3 := fun y ↦ (TauCeti.PDE.divVec (fun z ↦ D z (∇ μ z)) y / ψHat.2.1 y) •
    chnsCapFlux a lam_s Γ ψHat ξo.2.2.2 y
  have hG1_cd : ContDiffOn ℝ 1 G1 Ω := (((contDiffOn_adjoint_clm hΛ_cd).clm_apply hξ1').add
    (hξ3'.smul hDμ_cd)).add ((hξ4'.div hT1 hT0).smul (hκ.clm_apply hgradT_cd))
  have hG2_cd : ContDiffOn ℝ 1 G2 Ω := hq_cd.smul hFcap_cd
  have hG_zero : ∀ x ∉ testSupp ξo, G2 x - G1 x = 0 := fun x hx ↦ by
    have hFcap_ev : chnsCapFlux a lam_s Γ ψHat ξo.2.2.2 =ᶠ[𝓝 x] 0 :=
      (eventually_of_mem (hKc.isOpen_compl.mem_nhds hx) fun y hy ↦ (hξo_zero y hy).2.2.2).mono
        fun y hy ↦ by simp [chnsCapFlux_apply, hy]
    have hdiv0 : TauCeti.PDE.divVec (0 : Space3 → Space3) x = 0 := by
      rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin 3) ℝ)]; simp
    have h1 : ξo'.1 x = 0 := by
      dsimp only [ξo']; rw [chnsChainRuleDeriv_apply]; exact (hξo_zero x hx).1
    have h3 : ξo'.2.2.1 x = 0 := by
      dsimp only [ξo']; rw [chnsChainRuleDeriv_eq_flux]
      simp [(hξo_zero x hx).2.2.1, divVec_congr_eventuallyEq3 hFcap_ev, hdiv0]
    have h4 : ξo'.2.2.2 x = 0 := by
      dsimp only [ξo']; rw [chnsChainRuleDeriv_apply]; exact (hξo_zero x hx).2.2.2
    simp only [G1, G2, h1, h3, h4, chnsCapFlux_apply, (hξo_zero x hx).2.2.2, mul_zero, zero_smul,
      map_zero, zero_div, add_zero, sub_self, smul_zero]
  rcases divVec_compact_support_integral_zero hΩ hK hKc hK_sub (hG2_cd.sub hG1_cd) hG_zero with
    ⟨hdiv_int, hdiv_zero⟩
  have hXc_int := integrableOn_l2Pairing_integrand hΩ
    (continuousPhaseFieldOn_chnsDissipativeField (a := a) (lam_s := lam_s) hΩ hψ2 hρ hΓ hη hζ hκ
      hD hT hv hμ hT0) hξo
  have heq : ∀ x ∈ Ω, chnsFourBracketDensity η ζ κ D T a lam_s Γ ψHat x ξo ξH
        (chnsEntropyDeriv a lam_s Γ ψHat) ξH =
      (⟪(chnsDissipativeField η ζ κ D a lam_s Γ ψHat T v μ).1 x, ξo.1 x⟫ +
        (chnsDissipativeField η ζ κ D a lam_s Γ ψHat T v μ).2.1 x * ξo.2.1 x +
        (chnsDissipativeField η ζ κ D a lam_s Γ ψHat T v μ).2.2.1 x * ξo.2.2.1 x +
        (chnsDissipativeField η ζ κ D a lam_s Γ ψHat T v μ).2.2.2 x * ξo.2.2.2 x) +
      TauCeti.PDE.divVec (fun y ↦ G2 y - G1 y) x := fun x hx ↦ by
    have hU := hΩ.mem_nhds hx
    rw [chnsFourBracketDensity_congr_ξH hΩ η ζ κ D T v μ a lam_s Γ ψHat ξo ξH hξH hx,
      chns_gns_ibp_pointwise η ζ κ D T v μ ξo' (hT0 x hx)
        ((hΛ_cd.contDiffAt hU).differentiableAt one_ne_zero)
        ((hDμ_cd.contDiffAt hU).differentiableAt one_ne_zero)
        ((hκT_cd.contDiffAt hU).differentiableAt one_ne_zero)
        ((hξ1'.contDiffAt hU).differentiableAt one_ne_zero)
        ((hξ3'.contDiffAt hU).differentiableAt one_ne_zero)
        ((hξ4'.contDiffAt hU).differentiableAt one_ne_zero),
      chns_dual_ibp_pointwise η ζ κ D T v μ ψHat ξo
        ((hq_cd.contDiffAt hU).differentiableAt one_ne_zero)
        ((hFcap_cd.contDiffAt hU).differentiableAt one_ne_zero),
      divVec_sub_apply ((hG2_cd.contDiffAt hU).differentiableAt one_ne_zero)
        ((hG1_cd.contDiffAt hU).differentiableAt one_ne_zero)]
    dsimp only [G1, G2]; ring
  rw [chnsFourBracketFromDerivs_def, setIntegral_congr_fun hΩ.measurableSet heq,
    integral_add hXc_int hdiv_int, hdiv_zero, add_zero, l2Pairing_def]

/-- Smooth-boundary integration by parts for the CHNS 4-bracket on a compact smooth-boundary
domain `Ω ⊆ W` under zero dissipative fluxes and capillary Neumann condition
`⟪∇Γ(∇(c̃/ρ)), n⟫ = 0` on `frontier Ω`. -/
theorem chnsFourBracketFromDerivs_eq_l2Pairing_of_isCompactSmoothDomain
    {Ω W : Set Space3} (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω) (hW : IsOpen W) (hsub : Ω ⊆ W)
    {η ζ : Space3 → ℝ} {κ D : Space3 → Space3 →L[ℝ] Space3} {a lam_s : ℝ} {Γ : Space3 → ℝ}
    {ψHat ξH ξo : PhaseSpace} {T : Space3 → ℝ} {v : Space3 → Space3} {μ : Space3 → ℝ}
    (hψ : SmoothPhaseFieldOn 3 W ψHat) (hρ : ∀ x ∈ W, 0 < ψHat.2.1 x)
    (hΓ : IsAnisotropyFunction Γ) (hΓ3 : ContDiff ℝ 3 (fun q ↦ Γ q ^ 2))
    (hη : ContDiffOn ℝ 1 η W) (hζ : ContDiffOn ℝ 1 ζ W) (hκ : ContDiffOn ℝ 1 κ W)
    (hD : ContDiffOn ℝ 2 D W) (hT : ContDiffOn ℝ 2 T W) (hv : ContDiffOn ℝ 2 v W)
    (hμ : ContDiffOn ℝ 3 μ W) (hT0 : ∀ x ∈ W, T x ≠ 0) (hξo : SmoothPhaseFieldOn 1 W ξo)
    (hξo4 : ContDiffOn ℝ 2 ξo.2.2.2 W)
    (hξH : ∀ x ∈ W, (chnsChainRuleDeriv a lam_s Γ ψHat ξH).1 x = v x ∧
      (chnsChainRuleDeriv a lam_s Γ ψHat ξH).2.2.1 x = μ x ∧
      (chnsChainRuleDeriv a lam_s Γ ψHat ξH).2.2.2 x = T x)
    (hbc : ∀ x ∈ frontier Ω,
      viscousStress (η x) (ζ x) (fderiv ℝ v x) (TauCeti.PDE.boundaryOutwardUnitNormal Ω x) = 0 ∧
      ⟪D x (∇ μ x), TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫ = 0 ∧
      ⟪κ x (∇ T x), TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫ = 0 ∧
      ⟪∇ Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) x),
        TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫ = 0) :
    chnsFourBracketFromDerivs Ω η ζ κ D T a lam_s Γ ψHat
        ξo ξH (chnsEntropyDeriv a lam_s Γ ψHat) ξH =
      l2Pairing Ω (chnsDissipativeField η ζ κ D a lam_s Γ ψHat T v μ) ξo := by
  have hψ2 := smoothPhaseFieldOn_of_le (by norm_num : (2 : ℕ∞ω) ≤ 3) hψ
  rcases (smoothPhaseFieldOn_iff 2 W ψHat).mp hψ2 with ⟨_, hρ_cd, hc_cd, _⟩
  rcases (smoothPhaseFieldOn_iff 1 W ξo).mp hξo with ⟨hξ1, hξ2, hξ3, hξ4⟩
  have hρne : ∀ x ∈ W, ψHat.2.1 x ≠ 0 := fun x hx ↦ (hρ x hx).ne'
  have hstep1 : chnsFourBracketFromDerivs Ω η ζ κ D T a lam_s Γ ψHat ξo ξH
        (chnsEntropyDeriv a lam_s Γ ψHat) ξH =
      l2Pairing Ω (gnsDissipativeField η ζ κ D T v μ) (chnsChainRuleDeriv a lam_s Γ ψHat ξo) := by
    rw [chnsFourBracketFromDerivs_def, setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦
      chnsFourBracketDensity_congr_ξH hW η ζ κ D T v μ a lam_s Γ ψHat ξo ξH hξH (hsub hx),
      ← gnsFourBracketFromDerivs_def]
    exact gnsFourBracketFromDerivs_eq_l2Pairing_of_isCompactSmoothDomain hΩ hW hsub hη hζ hκ
      (hD.of_le (by norm_num)) hT hv (hμ.of_le (by norm_num)) hT0
      (smoothPhaseFieldOn_chnsChainRuleDeriv_one hW hψ hρ hΓ hΓ3 hξo hξo4) 0
      fun x hx ↦ ⟨(hbc x hx).1, (hbc x hx).2.1, (hbc x hx).2.2.1⟩
  have hq_cd : ContDiffOn ℝ 1 (fun y ↦ TauCeti.PDE.divVec (fun z ↦ D z (∇ μ z)) y / ψHat.2.1 y) W :=
    (contDiffOn_divVec (k := 1) hW (hD.clm_apply (contDiffOn_gradient (k := 2) hW hμ))).div
      (hρ_cd.of_le (by norm_num)) hρne
  have hFcap_cd := chnsCapFlux_contDiffOn (k := 1) (a := a) (lam_s := lam_s) (by norm_num) hW
    hρ_cd hc_cd hρ hΓ ((isAnisotropyFunction_iff Γ).mp hΓ |>.2.1) hξ4
  let G2 : Space3 → Space3 := fun y ↦ (TauCeti.PDE.divVec (fun z ↦ D z (∇ μ z)) y / ψHat.2.1 y) •
    chnsCapFlux a lam_s Γ ψHat ξo.2.2.2 y
  have hG2_cd : ContDiffOn ℝ 1 G2 W := hq_cd.smul hFcap_cd
  have hdiv2_zero : ∫ x in Ω, TauCeti.PDE.divVec G2 x = 0 := by
    rw [TauCeti.PDE.gaussGreen_outward (by omega : 2 ≤ 3) hΩ hW hsub hG2_cd,
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_), integral_zero]
    by_cases hx : x ∈ frontier Ω
    · simp only [G2, chnsCapFlux_apply, real_inner_smul_left, (hbc x hx).2.2.2, mul_zero]
    · have hx' : x ∉ frontier (interior Ω) := by rwa [hΩ.frontier_interior]
      rw [TauCeti.PDE.boundaryOutwardUnitNormal_of_notMem_frontier hx', inner_zero_right]
  rcases (continuousPhaseFieldOn_iff W _).mp (continuousPhaseFieldOn_chnsDissipativeField
    (a := a) (lam_s := lam_s) hW hψ2 hρ hΓ hη hζ hκ hD hT hv hμ hT0) with ⟨hc1, hc2, hc3, hc4⟩
  have hXc_int : IntegrableOn (fun x ↦
      ⟪(chnsDissipativeField η ζ κ D a lam_s Γ ψHat T v μ).1 x, ξo.1 x⟫ +
      (chnsDissipativeField η ζ κ D a lam_s Γ ψHat T v μ).2.1 x * ξo.2.1 x +
      (chnsDissipativeField η ζ κ D a lam_s Γ ψHat T v μ).2.2.1 x * ξo.2.2.1 x +
      (chnsDissipativeField η ζ κ D a lam_s Γ ψHat T v μ).2.2.2 x * ξo.2.2.2 x) Ω volume :=
    ((((hc1.inner hξ1.continuousOn).add (hc2.mul hξ2.continuousOn)).add
      (hc3.mul hξ3.continuousOn)).add
      (hc4.mul hξ4.continuousOn)).mono hsub |>.integrableOn_compact hΩ.isCompact
  have hdiv2_int : IntegrableOn (TauCeti.PDE.divVec G2) Ω volume :=
    ((continuousOn_divVec_of_contDiffOn hW hG2_cd).mono hsub).integrableOn_compact hΩ.isCompact
  rw [hstep1, l2Pairing_def, l2Pairing_def, setIntegral_congr_fun hΩ.isClosed.measurableSet
    fun x hx ↦ chns_dual_ibp_pointwise η ζ κ D T v μ ψHat ξo
      ((hq_cd.contDiffAt (hW.mem_nhds (hsub hx))).differentiableAt one_ne_zero)
      ((hFcap_cd.contDiffAt (hW.mem_nhds (hsub hx))).differentiableAt one_ne_zero),
    integral_add hXc_int hdiv2_int, hdiv2_zero, add_zero]

end

end Papers.arxiv_2402_11116
